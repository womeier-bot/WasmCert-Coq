(* Declared-principal contracts selectively ported from exact typed pin
   8c4269df627534987c31527af6b786b035b8a912. No typed WIP import. *)
From Wasm Require Import typing properties closed_typing_properties
  gc_declaration_typing gc_declaration_typing_properties gc_type_context
  gc_runtime_type_properties gc_type_context_properties.
From mathcomp Require Import ssreflect ssrbool seq.
From Stdlib Require Import List NArith Lia Bool.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Host.
Context `{ho : host}.

Lemma inst_typing_function_indices s inst C :
  inst_typing s inst = Some C ->
  tc_func_type_indices C = tc_func_type_indices inst.(inst_context) /\
  all2 (instance_function_index_view s inst.(inst_defined_types))
    inst.(inst_funcs) C.(tc_func_type_indices).
Proof.
  unfold inst_typing. move => Typed. remove_bools_options.
  by split.
Qed.

Theorem reference_function_declared_principal s inst C function_index type_index address :
  store_typing s ->
  inst_typing s inst = Some C ->
  lookup_N inst.(inst_funcs) function_index = Some address ->
  lookup_N C.(tc_func_type_indices) function_index = Some type_index ->
  exists id,
    resolve_inst_type inst type_index = Some id /\
    closed_value_typing s (VAL_ref (VAL_ref_func address))
      (CV_ref false (CH_defined (CT_def id))).
Proof.
  move => Store Instance Address TypeIndex.
  destruct (inst_typing_function_indices Instance) as [_ Indices].
  rewrite lookup_N_spec in Address.
  rewrite lookup_N_spec in TypeIndex.
  eapply all2_projection in Indices; [|exact Address|exact TypeIndex].
  unfold instance_function_index_view in Indices.
  destruct (lookup_func_defined_type s address) as [actual|] eqn:Actual;
    last discriminate.
  destruct (lookup_N (inst_defined_types inst) type_index) as [expected|] eqn:Expected;
    last discriminate.
  exists expected. split; first exact Expected.
  have Identities := inst_typing_identities Instance.
  apply source_type_identitiesb_correct in Identities.
  rewrite lookup_N_spec in Expected.
  destruct (Forall2_nth_impl' Identities Expected)
    as [declaration [_ [closed [_ ExpandedExpected]]]].
  have ValidExpected : defined_type_validb (s_types s) expected = true.
  { unfold expand_defined_type in ExpandedExpected.
    unfold defined_type_validb.
    destruct (lookup_defined_type (s_types s) expected); [reflexivity|discriminate]. }
  have ActualLookup := Actual.
  unfold lookup_func_defined_type in ActualLookup.
  destruct (lookup_N (s_funcs s) address) as [fi|] eqn:Function; last discriminate.
  destruct (store_typing_function_expansion_agreement _ _ _ Store Function)
    as [actual_id [signature [Identity [_ ExpandedActual]]]].
  rewrite Actual in Identity. injection Identity as <-.
  have ValidActual : defined_type_validb (s_types s) actual = true.
  { unfold expand_function_type, expand_defined_type in ExpandedActual.
    unfold defined_type_validb.
    destruct (lookup_defined_type (s_types s) actual); [reflexivity|discriminate]. }
  unfold closed_value_typing, typeof_closed_value, typeof_closed_ref.
  rewrite Actual /= ValidActual.
  rewrite ValidExpected /=.
  exact Indices.
Qed.

End Host.

Lemma close_context_function_indices source closed :
  close_t_context source = Some closed ->
  tc_func_type_indices closed = tc_func_type_indices source.
Proof.
  unfold close_t_context. move => Closed.
  by remove_bools_options.
Qed.

Lemma reference_function_source_expected_closing inst (source : t_context) index id nullable :
  source.(tc_defined_types) = inst.(inst_defined_types) ->
  resolve_inst_type inst index = Some id ->
  close_value_type source.(tc_defined_types) 0
    (T_ref (Ref_type nullable (HT_type index))) =
    Some (CV_ref nullable (CH_defined (CT_def id))).
Proof.
  move => Names Resolved.
  unfold resolve_inst_type in Resolved.
  rewrite lookup_N_spec in Resolved.
  have Bound : (index < N.of_nat (length (inst_defined_types inst)))%N.
  { have Size := nth_error_Some_length Resolved. lia. }
  unfold close_value_type, close_heap_type. simpl.
  rewrite Names (close_type_index_prior _ _ _ _ Bound Resolved).
  reflexivity.
Qed.

Section CheckedIdentity.
Context `{hfc : host_function_class} `{memory : BlockUpdateMemory}.

(* Suitable for a registered allocation preview: no store_typing premise. *)
Lemma reference_declared_principal_from_checked_identity s address actual expected :
  lookup_func_defined_type s address = Some actual ->
  defined_type_validb s.(s_types) actual = true ->
  defined_type_validb s.(s_types) expected = true ->
  defined_type_matches s.(s_types) actual expected = true ->
  closed_value_typing s (VAL_ref (VAL_ref_func address))
    (CV_ref false (CH_defined (CT_def expected))).
Proof.
  move => Actual ActualValid ExpectedValid Matches.
  unfold closed_value_typing, typeof_closed_value, typeof_closed_ref.
  by rewrite Actual /= ActualValid ExpectedValid Matches.
Qed.

Lemma reference_function_source_value_from_checked_identity s inst (source : t_context)
    address index actual expected :
  source.(tc_defined_types) = inst.(inst_defined_types) ->
  resolve_inst_type inst index = Some expected ->
  lookup_func_defined_type s address = Some actual ->
  defined_type_validb s.(s_types) actual = true ->
  defined_type_validb s.(s_types) expected = true ->
  defined_type_matches s.(s_types) actual expected = true ->
  value_typing s source.(tc_defined_types) (VAL_ref (VAL_ref_func address))
    (T_ref (Ref_type false (HT_type index))).
Proof.
  move => Names Resolved Actual ActualValid ExpectedValid Matches.
  unfold value_typing.
  rewrite (@reference_function_source_expected_closing inst source index expected false
    Names Resolved).
  by eapply reference_declared_principal_from_checked_identity; eauto.
Qed.

End CheckedIdentity.

Section SourcePrincipal.
Context `{ho : host}.

Theorem reference_function_source_principal s inst declared base source locals labels returns
    function_index type_index address :
  store_typing s ->
  inst_typing s inst = Some declared ->
  close_t_context declared = Some base ->
  close_t_context source = Some (upd_local_label_return base locals labels returns) ->
  lookup_N inst.(inst_funcs) function_index = Some address ->
  lookup_N source.(tc_func_type_indices) function_index = Some type_index ->
  value_typing s source.(tc_defined_types) (VAL_ref (VAL_ref_func address))
    (T_ref (Ref_type false (HT_type type_index))).
Proof.
  move => Store Instance Declared Source Address TypeIndex.
  have SourceIndices := close_context_function_indices Source.
  have DeclaredIndices := close_context_function_indices Declared.
  change (tc_func_type_indices base = tc_func_type_indices source) in SourceIndices.
  rewrite -SourceIndices DeclaredIndices in TypeIndex.
  destruct (reference_function_declared_principal Store Instance Address TypeIndex)
    as [id [Resolved Typed]].
  have Names := close_context_names _ _ Source.
  change (tc_defined_types base = tc_defined_types source) in Names.
  rewrite (close_context_names _ _ Declared) (inst_typing_names _ _ _ Instance) in Names.
  unfold value_typing.
  by rewrite (@reference_function_source_expected_closing inst source type_index id false
    (Logic.eq_sym Names) Resolved).
Qed.

End SourcePrincipal.

(* Source widening is justified by the indexed declaration's canonical
   expansion, not by treating every source HT_type index as a function. *)
Lemma source_function_reference_matches_abstract registry names types index signature
    actual_nullable expected_nullable :
  source_type_identitiesb registry names types names ->
  lookup_function_type types index = Some signature ->
  implb actual_nullable expected_nullable = true ->
  exists id,
    close_value_type names 0 (T_ref (Ref_type actual_nullable (HT_type index))) =
      Some (CV_ref actual_nullable (CH_defined (CT_def id))) /\
    closed_value_matchesb registry
      (CV_ref actual_nullable (CH_defined (CT_def id)))
      (CV_ref expected_nullable (CH_abstract HT_func)).
Proof.
  move => Identities Function Nullable.
  apply lookup_function_type_kind in Function as [declaration [Slot Composite]].
  apply source_type_identitiesb_correct in Identities.
  rewrite lookup_N_spec in Slot.
  destruct (Forall2_lookup Identities Slot)
    as [id [Name [closed [Closing Expanded]]]].
  have Identity : source_type_identityb registry names declaration id.
  { apply source_type_identityb_correct. by exists closed. }
  destruct (source_type_identity_function _ _ _ _ _ Composite Identity)
    as [function [Closed ExpandedFunction]].
  have Kind : defined_heap_kind registry id = Some HT_func.
  { unfold expand_function_type in ExpandedFunction.
    unfold defined_heap_kind.
    destruct (expand_defined_type registry id) as [entry|]; last discriminate.
    destruct (subtype_composite entry); try discriminate; reflexivity. }
  exists id. split.
  - have Bound : (index < N.of_nat (length names))%N.
    { have Size := nth_error_Some_length Name. lia. }
    unfold close_value_type, close_heap_type. simpl.
    by rewrite (close_type_index_prior _ _ _ _ Bound Name).
  - by rewrite /closed_value_matchesb /closed_heap_matchesb Nullable Kind.
Qed.
