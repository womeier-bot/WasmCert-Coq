(* Main struct runtime properties: canonical declarations, packed storage and
   concrete store allocation. No source type index is a heap address or ID. *)
From mathcomp Require Import ssreflect ssrbool ssrnat eqtype seq.
From Stdlib Require Import List NArith ZArith Lia.
From Wasm Require Import typing properties subtyping_properties gc_type_context gc_type_context_properties
  gc_declaration_typing gc_declaration_typing_properties gc_closed_runtime_properties
  gc_runtime_type_properties gc_function_subtyping_properties
  closed_typing_properties closed_operand_properties closed_source_translation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Host.
Context `{hfc : host_function_class} `{memory : BlockUpdateMemory}.

Lemma lookup_struct_type_kind types index fields :
  lookup_struct_type types index = Some fields ->
  exists declaration, lookup_N types index = Some declaration /\
    subtype_composite declaration = Comp_struct fields.
Proof.
  unfold lookup_struct_type.
  destruct (lookup_N types index) as [declaration|] eqn:Lookup; last discriminate.
  destruct (subtype_composite declaration) eqn:Kind; try discriminate.
  move => [<-]. exists declaration. auto.
Qed.

Lemma inst_struct_type_agreement s inst C index fields :
  inst_typing s inst = Some C ->
  lookup_struct_type C.(tc_types) index = Some fields ->
  exists id closed declaration,
    resolve_inst_type inst index = Some id /\
    expand_defined_type s.(s_types) id = Some declaration /\
    subtype_composite declaration = Comp_struct closed /\
    those (List.map (close_field_type inst.(inst_defined_types) 0) fields) = Some closed /\
    resolve_struct_type s inst index = Some (id, closed).
Proof.
  move => Instance Lookup.
  rewrite (inst_typing_source_types Instance) in Lookup.
  destruct (lookup_struct_type_kind Lookup) as [[final supers composite] [Entry Kind]].
  simpl in Kind. subst composite.
  destruct (inst_typing_declaration_expansion_agreement _ _ _ _ _ Instance Entry)
    as [id [declaration [Resolved [Closed Expanded]]]].
  unfold expand_inst_type in Expanded. rewrite Resolved in Expanded.
  unfold close_subtype, close_composite_type in Closed. simpl in Closed.
  destruct (_ && _) eqn:Valid; last discriminate.
  destruct (those0 (List.map (close_type_index (inst_defined_types inst) 0) supers))
    as [parents|] eqn:Parents; last discriminate.
  destruct (those0 (List.map (close_field_type (inst_defined_types inst) 0) fields))
    as [closed|] eqn:Fields; last discriminate.
  injection Closed as <-.
  exists id, closed, (Sub_type final parents (Comp_struct closed)).
  repeat split; try assumption.
  - by rewrite -those_those0.
  - by rewrite /resolve_struct_type Resolved Expanded.
Qed.

Lemma pack_field_value_total s storage value :
  closed_value_typing s value (closed_storage_value_type storage) ->
  exists packed, pack_field_value storage value = Some packed /\
    closed_value_typing s packed (closed_storage_value_type storage).
Proof.
  destruct storage as [type|packed]; move => Typed.
  - by exists value.
  - destruct value as [[n|n|n|n]|vector|ref];
      unfold closed_value_typing in Typed; simpl in Typed; try discriminate.
    + eexists. split; first reflexivity.
      by unfold closed_value_typing; simpl.
    + destruct (typeof_closed_ref s ref); simpl in Typed; by rewrite ?andbF in Typed.
Qed.

Lemma packed_struct_values s fields values :
  all2 (fun value field =>
    closed_value_typing s value (closed_storage_value_type field.(field_storage)))
    values fields ->
  exists packed,
    those (List.map (fun '(field, value) =>
      pack_field_value field.(field_storage) value) (List.combine fields values)) = Some packed /\
    all2 (fun value field =>
      closed_value_typing s value (closed_storage_value_type field.(field_storage)))
      packed fields.
Proof.
  move: values.
  induction fields as [|field fields IH]; move => [|value values] Typed;
    simpl in Typed; try discriminate.
  - by exists nil.
  - move/andP: Typed => [Head Tail].
    destruct (pack_field_value_total Head) as [packed [Packed Accepted]].
    destruct (IH _ Tail) as [rest [Rest RestTyped]].
    exists (packed :: rest). split.
    + rewrite -those_those0 /= Packed.
      by rewrite -those_those0 in Rest; rewrite Rest.
    + by rewrite /= Accepted RestTyped.
Qed.

Lemma alloc_struct_extension s id fields values later ref :
  alloc_struct s id fields values = Some (later, ref) ->
  store_extension s later.
Proof.
  unfold alloc_struct.
  destruct (_ == _); last discriminate.
  destruct (those _) as [packed|]; last discriminate.
  move => Equal. injection Equal as Store Ref. subst later.
  unfold upd_s_gc, store_extension; simpl.
  have Same := store_extension_same s.
  unfold store_extension in Same.
  apply/andP. split; first by move/andP: Same => [Same _].
  unfold component_extension.
  rewrite !length_is_size size_cat leq_addr /= take_size_cat; last reflexivity.
  exact (all2_gc_extension_same _).
Qed.

Lemma alloc_struct_total s id fields values :
  all2 (fun value field =>
    closed_value_typing s value (closed_storage_value_type field.(field_storage)))
    values fields ->
  exists later ref, alloc_struct s id fields values = Some (later, ref).
Proof.
  move => Typed.
  destruct (packed_struct_values Typed) as [packed [Packed Accepted]].
  have Length : List.length fields = List.length values.
  { have Equal := all2_size Typed. by rewrite -!length_is_size in Equal; symmetry. }
  unfold alloc_struct. rewrite Length eq_refl Packed.
  by do 2 eexists.
Qed.

Lemma closed_default_value_total s expected :
  closed_value_validb s.(s_types) expected ->
  (match expected with CV_ref false _ => false | _ => true end) ->
  exists value,
    closed_default_value s.(s_types) expected = Some value /\
    closed_value_typing s value expected.
Proof.
  move => Valid Defaultable.
  destruct expected as [number|vector|nullable heap].
  - eexists. split; first reflexivity.
    by destruct number.
  - destruct vector. by eexists.
  - destruct nullable; last discriminate.
    have Lower : exists ref, lower_closed_null (s_types s) heap = Some ref.
    { destruct heap as [abstract|[member|id]].
      - destruct abstract; simpl in Valid; try discriminate; by eexists.
      - discriminate.
      - simpl in Valid.
        unfold defined_type_validb in Valid.
        destruct (lookup_defined_type (s_types s) id) as [declaration|] eqn:Lookup;
          last discriminate.
        unfold lower_closed_null, defined_heap_kind, expand_defined_type.
        rewrite Lookup /=.
        destruct (expand_composite_type id (subtype_composite declaration)); simpl;
          eexists; reflexivity. }
    destruct Lower as [ref Lower].
    exists (VAL_ref ref). split; first by rewrite /closed_default_value Lower.
    exact (lower_closed_null_typed _ _ _ Lower).
Qed.

Lemma close_field_value_type names source closed :
  close_field_type names 0 source = Some closed ->
  close_value_type names 0 (storage_value_type source.(field_storage)) =
    Some (closed_storage_value_type closed.(field_storage)).
Proof.
  destruct source as [mut [value|packed]]; unfold close_field_type, close_storage_type;
    simpl.
  - destruct (close_value_type names 0 value) as [type|]; last discriminate.
    by move => [<-].
  - by move => [<-].
Qed.

Lemma close_field_defaultable names source closed :
  close_field_type names 0 source = Some closed ->
  default_val (storage_value_type source.(field_storage)) != None ->
  match closed_storage_value_type closed.(field_storage) with
  | CV_ref false _ => false
  | _ => true
  end.
Proof.
  destruct source as [mut [value|packed]]; unfold close_field_type, close_storage_type;
    simpl.
  - destruct value as [number|vector|[nullable heap]|]; simpl; try discriminate.
    + move => [<-] _. reflexivity.
    + move => [<-] _. reflexivity.
    + destruct (close_heap_type names 0 heap); last discriminate.
      move => [<-]. by destruct nullable.
  - by move => [<-].
Qed.

Lemma close_struct_field_operands names fields closed :
  those (List.map (close_field_type names 0) fields) = Some closed ->
  interpret_operand_results names (struct_field_types fields) =
    lift_closed_result_type
      (List.map (fun field => closed_storage_value_type field.(field_storage)) closed).
Proof.
  move: closed. induction fields as [|field fields IH]; move => closed Fields.
  - simpl in Fields. injection Fields as <-. reflexivity.
  - rewrite -those_those0 /= in Fields.
    destruct (close_field_type names 0 field) as [type|] eqn:Field; last discriminate.
    destruct (those0 (List.map (close_field_type names 0) fields))
      as [rest|] eqn:Rest; last discriminate.
    injection Fields as <-.
    unfold struct_field_types, interpret_operand_results, lift_closed_result_type in *.
    simpl. f_equal.
    + have Typed := close_field_value_type Field.
      have Operand := close_concrete_operand _ _ _ Typed.
      by rewrite /interpret_operand_type Operand.
    + apply IH. by rewrite -those_those0.
Qed.

Lemma expanded_struct_field_valid groups id declaration fields :
  canonical_registry_valid groups ->
  expand_defined_type groups id = Some declaration ->
  subtype_composite declaration = Comp_struct fields ->
  List.Forall (fun field =>
    closed_value_validb groups (closed_storage_value_type field.(field_storage)) = true) fields.
Proof.
  move => Registry Expanded Composite.
  destruct (registry_valid_expanded_declaration _ _ _ Registry Expanded) as [Valid _].
  rewrite Composite in Valid. inversion Valid; subst.
  eapply List.Forall_impl; last eassumption.
  move => field Storage. destruct field as [mut storage]; simpl in *.
  inversion Storage; subst; simpl; [|reflexivity].
  by apply closed_value_validb_correct.
Qed.

Lemma struct_defaults_typed s names fields closed :
  those (List.map (close_field_type names 0) fields) = Some closed ->
  struct_new_valid true fields ->
  List.Forall (fun field =>
    closed_value_validb (s_types s) (closed_storage_value_type field.(field_storage)) = true) closed ->
  exists values,
    those (List.map (fun field => closed_default_value (s_types s)
      (closed_storage_value_type field.(field_storage))) closed) = Some values /\
    all2 (fun value field => closed_value_typing s value
      (closed_storage_value_type field.(field_storage))) values closed.
Proof.
  move: closed. induction fields as [|field fields IH];
    move => closed Closed Defaultable Valid.
  - simpl in Closed. injection Closed as <-. by exists nil.
  - rewrite -those_those0 /= in Closed.
    destruct (close_field_type names 0 field) as [type|] eqn:Field; last discriminate.
    destruct (those0 (List.map (close_field_type names 0) fields))
      as [rest|] eqn:Rest; last discriminate.
    injection Closed as <-.
    inversion Valid as [|? ? Head Tail]; subst.
    move/andP: Defaultable => [Default RestDefault].
    destruct (closed_default_value_total Head (close_field_defaultable Field Default))
      as [value [Value Typed]].
    destruct (IH rest ltac:(by rewrite -those_those0) RestDefault Tail)
      as [values [Values RestTyped]].
    exists (value :: values). split.
    + rewrite -those_those0 /= Value. by rewrite -those_those0 in Values; rewrite Values.
    + by rewrite /= Typed RestTyped.
Qed.

Lemma closed_struct_operands s names fields closed values :
  those (List.map (close_field_type names 0) fields) = Some closed ->
  closed_operands_typing s values
    (interpret_operand_results names (struct_field_types fields)) =
  all2 (fun value field => closed_value_typing s value
    (closed_storage_value_type field.(field_storage))) values closed.
Proof.
  move => Closed.
  rewrite (close_struct_field_operands Closed) -lift_values_typing.
  clear Closed.
  unfold closed_values_typing.
  move: values. induction closed; move => [|value values]; simpl => //.
  by rewrite IHclosed.
Qed.

Lemma field_operand_acceptance s names value actual expected :
  field_operand_matches actual expected ->
  value_typing s names value actual ->
  value_typing s names value expected.
Proof.
  destruct actual as [an|av|[actual_nullable actual_heap]|],
    expected as [en|ev|[expected_nullable expected_heap]|];
    try (move => Matching Typed; by eapply value_typing_trans; eauto).
  unfold field_operand_matches; simpl.
  destruct (heap_type_eq_dec actual_heap expected_heap) as [Heap|];
    last discriminate.
  subst expected_heap.
  destruct actual_nullable, expected_nullable; simpl; try discriminate;
    try (move => _ Typed; exact Typed).
  move => _.
  unfold value_typing. simpl.
  destruct (close_heap_type names 0 actual_heap) as [heap|]; last discriminate.
  unfold closed_value_typing.
  destruct (typeof_closed_value s value) as [[number|vector|nullable principal]|];
    simpl; try discriminate; try by move => Typed.
  destruct nullable; simpl; rewrite ?andbF; try discriminate.
  exact (fun Typed => Typed).
Qed.

Lemma field_operands_acceptance s names values actual expected :
  all2 field_operand_matches actual expected ->
  closed_operands_typing s values (interpret_operand_results names actual) ->
  closed_operands_typing s values (interpret_operand_results names expected).
Proof.
  rewrite !interpret_results_acceptance.
  move: expected values. induction actual as [|type actual IH];
    move => [|expected_type expected] [|value values]; simpl; try discriminate;
    first by move => _ _.
  move/andP => [Match Matches] /andP [Typed Rest].
  apply/andP. split; [by eapply field_operand_acceptance; eauto|].
  by eapply IH; eauto.
Qed.

Lemma interp_struct_new_total s inst C default index fields values :
  store_typing s ->
  inst_typing s inst = Some C ->
  lookup_struct_type C.(tc_types) index = Some fields ->
  struct_new_valid default fields ->
  closed_operands_typing s values
    (interpret_operand_results inst.(inst_defined_types) (struct_new_inputs default fields)) ->
  exists later ref, interp_struct_new s inst default index values = Some (later, ref).
Proof.
  move => Store Instance Lookup Valid Values.
  destruct (inst_struct_type_agreement Instance Lookup)
    as [id [closed [declaration [Resolved [Expanded [Kind [Closed Runtime]]]]]]].
  unfold interp_struct_new. rewrite Runtime.
  destruct default.
  - destruct values; last discriminate.
    destruct (struct_defaults_typed Closed Valid
      (expanded_struct_field_valid (store_typing_canonical_registry _ Store) Expanded Kind))
      as [defaults [Defaults Typed]].
    rewrite eq_refl Defaults.
    exact (alloc_struct_total _ Typed).
  - rewrite /struct_new_inputs (closed_struct_operands s values Closed) in Values.
    exact (alloc_struct_total _ Values).
Qed.

Lemma interp_struct_new_extension s inst default index values later ref :
  interp_struct_new s inst default index values = Some (later, ref) ->
  store_extension s later.
Proof.
  unfold interp_struct_new.
  destruct (resolve_struct_type s inst index) as [[id fields]|]; last discriminate.
  destruct default.
  - destruct (_ == _); last discriminate.
    destruct (those _) as [defaults|]; last discriminate.
    apply alloc_struct_extension.
  - apply alloc_struct_extension.
Qed.

Lemma interp_struct_new_arity s inst default index values later ref id fields :
  resolve_struct_type s inst index = Some (id, fields) ->
  interp_struct_new s inst default index values = Some (later, ref) ->
  List.length values = if default then 0%nat else List.length fields.
Proof.
  move => Runtime Allocated.
  unfold interp_struct_new in Allocated. rewrite Runtime in Allocated.
  destruct default.
  - destruct (_ == _) eqn:Empty; last discriminate.
    by move/eqP: Empty => ->.
  - unfold alloc_struct in Allocated.
    destruct (_ == _) eqn:Length; last discriminate.
    by move/eqP: Length => <-.
Qed.

Lemma closed_frame_struct_agreement s frame C source ret labs index fields :
  closed_frame_typing s frame C ->
  close_t_context source = Some (upd_label (upd_return C ret) labs) ->
  lookup_struct_type source.(tc_types) index = Some fields ->
  exists actual id closed,
    inst_typing s frame.(f_inst) = Some actual /\
    lookup_struct_type actual.(tc_types) index = Some fields /\
    source.(tc_defined_types) = frame.(f_inst).(inst_defined_types) /\
    those (List.map (close_field_type frame.(f_inst).(inst_defined_types) 0) fields) =
      Some closed /\
    resolve_struct_type s frame.(f_inst) index = Some (id, closed).
Proof.
  move => Frame Context Lookup.
  destruct (closed_frame_source_context _ _ _ Frame)
    as [actual [Instance [InstanceTypes InstanceNames]]].
  destruct (closing_context_metadata _ _ Context) as [SourceTypes SourceNames].
  simpl in SourceTypes, SourceNames.
  rewrite -SourceTypes InstanceTypes in Lookup.
  destruct (inst_struct_type_agreement Instance Lookup)
    as [id [closed [declaration [Resolved [Expanded [Kind [Closed Runtime]]]]]]].
  exists actual, id, closed. repeat split; try assumption.
  by rewrite -SourceNames InstanceNames (inst_typing_defined_types Instance).
Qed.

Lemma alloc_struct_typed s id declaration fields values later ref :
  expand_defined_type s.(s_types) id = Some declaration ->
  subtype_composite declaration = Comp_struct fields ->
  all2 (fun value field => closed_value_typing s value
    (closed_storage_value_type field.(field_storage))) values fields ->
  alloc_struct s id fields values = Some (later, ref) ->
  exists object,
    later = upd_s_gc s (s_gc s ++ [::object]) /\
    ref = VAL_ref_gc (N.of_nat (List.length (s_gc s))) /\
    gcinst_typing later object /\
    closed_value_typing later (VAL_ref ref) (CV_ref false (CH_defined (CT_def id))).
Proof.
  move => Expanded Kind Typed Allocated.
  have Extension := alloc_struct_extension Allocated.
  destruct (packed_struct_values Typed) as [packed [Packed Accepted]].
  unfold alloc_struct in Allocated.
  destruct (_ == _); last discriminate.
  rewrite Packed in Allocated. injection Allocated as <- <-.
  pose object := Build_gcinst id (List.map field_mutability fields) packed.
  exists object. split; first reflexivity.
  split; first reflexivity. split.
  - unfold gcinst_typing, object. simpl.
    rewrite Expanded Kind eq_refl /=.
    apply Forall2_all2.
    eapply Forall2_all2_impl; last exact Accepted.
    move => value field Value.
    by eapply closed_value_typing_store_extension; eauto.
  - have Present : defined_type_validb (s_types s) id.
    { unfold expand_defined_type in Expanded.
      unfold defined_type_validb.
      destruct (lookup_defined_type (s_types s) id); [reflexivity|discriminate]. }
    unfold closed_value_typing, typeof_closed_value, typeof_closed_ref.
    simpl. unfold lookup_N. rewrite Nnat.Nat2N.id List.nth_error_app2;
      last reflexivity.
    rewrite Nat.sub_diag /= Present /=.
    exact (defined_type_matches_refl _ _).
Qed.

Lemma interp_struct_new_typed s inst C default index fields values later ref :
  store_typing s ->
  inst_typing s inst = Some C ->
  lookup_struct_type C.(tc_types) index = Some fields ->
  struct_new_valid default fields ->
  closed_operands_typing s values
    (interpret_operand_results inst.(inst_defined_types) (struct_new_inputs default fields)) ->
  interp_struct_new s inst default index values = Some (later, ref) ->
  exists id object,
    resolve_inst_type inst index = Some id /\
    later = upd_s_gc s (s_gc s ++ [::object]) /\
    ref = VAL_ref_gc (N.of_nat (List.length (s_gc s))) /\
    gcinst_typing later object /\
    closed_value_typing later (VAL_ref ref) (CV_ref false (CH_defined (CT_def id))).
Proof.
  move => Store Instance Lookup Valid Values Allocated.
  destruct (inst_struct_type_agreement Instance Lookup)
    as [id [closed [declaration [Resolved [Expanded [Kind [Closed Runtime]]]]]]].
  unfold interp_struct_new in Allocated. rewrite Runtime in Allocated.
  have FieldsTyped : exists operands,
      alloc_struct s id closed operands = Some (later, ref) /\
      all2 (fun value field => closed_value_typing s value
        (closed_storage_value_type field.(field_storage))) operands closed.
  { destruct default.
    - destruct values; last discriminate.
      destruct (struct_defaults_typed Closed Valid
        (expanded_struct_field_valid (store_typing_canonical_registry _ Store) Expanded Kind))
        as [defaults [Defaults Accepted]].
      rewrite eq_refl Defaults in Allocated.
      by exists defaults.
    - exists values. split; first exact Allocated.
      by rewrite /struct_new_inputs (closed_struct_operands s values Closed) in Values. }
  destruct FieldsTyped as [operands [Allocation Accepted]].
  destruct (alloc_struct_typed Expanded Kind Accepted Allocation)
    as [object [World [Ref [Object Result]]]].
  by exists id, object.
Qed.

Lemma resolved_reference_operand inst index id nullable :
  resolve_inst_type inst index = Some id ->
  interpret_operand_type inst.(inst_defined_types) (T_ref (Ref_type nullable (HT_type index))) =
    CO_value (CV_ref nullable (CH_defined (CT_def id))).
Proof.
  move => Resolved.
  have Bound : (index < N.of_nat (List.length (inst_defined_types inst)))%N.
  { have Length := nth_error_Some_length Resolved. unfold resolve_inst_type, lookup_N in Length.
    lia. }
  unfold interpret_operand_type, close_operand_type, close_value_type, close_heap_type.
  simpl.
  have Closed := close_type_index_prior _ 0 _ _ Bound Resolved.
  by rewrite Closed.
Qed.

End Host.
