(** Nonnegative s33 block indices: not the unsigned ordinary index codec. *)
From Stdlib Require Import List NArith ZArith Lia.
From parseque Require Import Parseque.
From Wasm Require Import binary_format_parser binary_format_printer
  binary_parser_combinator_properties binary_format_parser_properties
  leb128 leb128_properties leb128_printer_properties.
From Wasm Require Import datatypes binary_format_language_properties.
From Wasm Require Import gc_types gc_binary gc_binary_parser_properties.
From Wasm Require Export binary_format_source_leaf_properties.
From Wasm Require Import binary_format_declaration_properties.

Local Notation byte := Byte.byte.

Definition reference_type_encoding bs r :=
  exists abstract,
    abstract_reference_prefix bs abstract /\
    r = shared_reference_of_abstract abstract.

Lemma parse_reference_type_sound n :
  parser_sound (parse_reference_type (Toks := SizedList byte) (M := option) (n := n))
    reference_type_encoding.
Proof.
  unfold parse_reference_type.
  eapply parser_sound_map; [apply parse_gc_abstract_reference_sound|].
  intros bs abstract Encoding. exists abstract; auto.
Qed.

Definition source_value_type_encoding bs t :=
  match t with
  | T_num nt => bs = binary_of_number_type nt :: nil
  | T_vec vt => bs = binary_of_vector_type vt :: nil
  | T_ref r => declaration_reference_encoding bs r
  | T_bot => False
  end.

Lemma parse_value_type_sound n :
  parser_sound (parse_value_type (Toks := SizedList byte) (M := option) (n := n))
    source_value_type_encoding.
Proof.
  exact (parse_declaration_value_sound n).
Qed.

Theorem binary_of_block_index_roundtrip x :
  (x <= 4294967295)%N ->
  run (binary_of_block_type (datatypes.BT_id x))
    (fun _ => parse_block_typeidx) = Some x.
Proof.
  intro Range. apply (run_parser_complete _ block_index_encoding).
  - exact parse_block_typeidx_complete.
  - split; [apply encode_signed_sound |].
    split; [exact Range |].
    apply (encode_signed_length_bound 4).
    change (-17179869184 <= Z.of_N x < 17179869184)%Z.
    pose proof (N2Z.is_nonneg x). lia.
Qed.

Definition block_type_encoding bs bt :=
  match bt with
  | BT_id x => block_index_encoding bs x
  | BT_valtype None => bs = Byte.x40 :: nil
  | BT_valtype (Some t) =>
      source_value_type_encoding bs t
  end.

Theorem parse_block_type_sound n :
  parser_sound
    (parse_block_type (Toks := SizedList byte) (M := option) (n := n))
    block_type_encoding.
Proof.
  unfold parse_block_type. apply parser_sound_alt; [|apply parser_sound_alt].
  - eapply parser_sound_cmap; [apply parser_sound_exact_byte |].
    intros bs b [Bytes _]; exact Bytes.
  - eapply parser_sound_map; [apply parse_value_type_sound |].
    intros bs t H; exact H.
  - eapply parser_sound_map; [apply parse_block_typeidx_sound |].
    intros bs x H; exact H.
Qed.

Lemma abstract_reference_prefix_negative bs reference :
  abstract_reference_prefix bs reference ->
  exists first rest, bs = first :: rest /\ (64 <= Byte.to_N first < 128)%N.
Proof.
  unfold abstract_reference_prefix.
  intros Encoding.
  inversion Encoding as [b h rest Heap|b h rest Heap|b h rest Heap]; subst.
  - exists b, nil; split; [reflexivity|].
    destruct Heap; vm_compute; split; congruence.
  - exists Byte.x63, (b :: nil); split; [reflexivity|].
    change (64 <= 99 < 128)%N; lia.
  - exists Byte.x64, (b :: nil); split; [reflexivity|].
    change (64 <= 100 < 128)%N; lia.
Qed.

Lemma source_value_type_negative bs t :
  source_value_type_encoding bs t ->
  exists first rest, bs = first :: rest /\ (64 <= Byte.to_N first < 128)%N.
Proof.
  destruct t as [nt|vt|r|]; cbn; intros Encoding; [| | |contradiction].
  - subst bs. exists (binary_of_number_type nt), nil; split; [reflexivity|].
    destruct nt; vm_compute; split; congruence.
  - subst bs. destruct vt. exists Byte.x7b, nil; split; [reflexivity|].
    change (64 <= 123 < 128)%N; lia.
   - destruct (declaration_reference_head _ _ Encoding)
       as [first [rest [Bytes Bounds]]].
     exists first, rest; split; [exact Bytes|lia].
Qed.

Theorem parse_block_index_full_complete n :
  parser_complete
    (parse_block_type (Toks := SizedList byte) (M := option) (n := n))
    (fun bs bt => exists x, bt = BT_id x /\ block_index_encoding bs x).
Proof.
  unfold parse_block_type.
  eapply parser_complete_alt_right with
    (P := fun bs _ => bs = Byte.x40 :: nil).
  - eapply parser_sound_cmap; [apply parser_sound_exact_byte |].
    intros bs b [Bytes _]; exact Bytes.
  - eapply parser_complete_alt_right with
      (P := fun bs bt => exists t, bt = BT_valtype (Some t) /\
        source_value_type_encoding bs t).
    + eapply parser_sound_map; [apply parse_value_type_sound |].
      intros bs t Encoding. exists t; auto.
    + eapply parser_complete_map; [apply parse_block_typeidx_complete |].
      intros bs bt [x [Value Encoding]]. exists x; auto.
    + intros xs ys tail1 tail2 a b
        [t [Value TypeEncoding]] [x [Value' [Encoding _]]] Same.
      destruct (source_value_type_negative xs t TypeEncoding)
        as [first [rest [Bytes Negative]]].
      subst xs.
      eapply signed_nonnegative_disjoint_negative_byte.
      * exact Encoding.
      * apply N2Z.is_nonneg.
      * exact Negative.
      * symmetry; exact Same.
  - intros xs ys tail1 tail2 a b Bytes
      [x [Value [Encoding _]]] Same.
    subst xs.
    eapply (signed_nonnegative_disjoint_negative_byte _ _ Byte.x40 _ _).
    + exact Encoding.
    + apply N2Z.is_nonneg.
    + change (64 <= 64 < 128)%N; lia.
    + symmetry; exact Same.
Qed.

Theorem binary_of_block_type_id_roundtrip x :
  (x <= 4294967295)%N ->
  run (binary_of_block_type (BT_id x)) (fun _ => parse_block_type) =
    Some (BT_id x).
Proof.
  intro Range.
  apply (run_parser_complete _
    (fun bs bt => exists x, bt = BT_id x /\ block_index_encoding bs x)).
  - exact parse_block_index_full_complete.
  - exists x. split; [reflexivity |].
    split; [apply encode_signed_sound |].
    split; [exact Range |].
    apply (encode_signed_length_bound 4).
    change (-17179869184 <= Z.of_N x < 17179869184)%Z.
    pose proof (N2Z.is_nonneg x). lia.
Qed.
