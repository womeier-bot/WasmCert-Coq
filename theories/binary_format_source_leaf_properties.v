(* Shared source leaves, below both block and recursive declaration codecs. *)
From Stdlib Require Import List Strings.Byte NArith ZArith Lia.
From parseque Require Import Parseque.
From Wasm Require Import datatypes binary_format_parser binary_format_printer
  binary_parser_combinator_properties binary_parser_lookahead_properties
  binary_format_parser_properties
  binary_format_language_properties leb128 leb128_properties
  leb128_printer_properties.
Local Notation byte := Byte.byte.

Lemma signed_nonnegative_disjoint_negative_byte bs z b tail rest :
  signed_leb bs z -> (0 <= z)%Z ->
  (64 <= Byte.to_N b < 128)%N ->
  bs ++ rest = b :: tail -> False.
Proof.
  intros E Nonnegative Negative Bytes.
  inversion E; subst; simpl in Bytes; inversion Bytes; subst;
    pose proof (N2Z.is_nonneg (Byte.to_N b)); lia.
Qed.

Lemma fixed_instruction_complete {A} n opcode (be : A) :
  parser_complete
    (Combinators.cmap be
      (exact_byte (Toks := SizedList byte) (M := option) (n := n) opcode))
    (fun bytes value => bytes = opcode :: nil /\ value = be).
Proof.
  unfold Combinators.cmap.
  eapply parser_complete_map; [apply parser_complete_exact_byte |].
  intros bytes value [Bytes Value]; subst.
  exists opcode; auto.
Qed.

Ltac numeric_initial :=
  first [apply exact_byte_initial
        |apply parser_initial_cmap; numeric_initial
        |apply parser_initial_rand; numeric_initial
        |apply parser_initial_map; numeric_initial].

Lemma parse_number_type_sound n :
  parser_sound (parse_number_type (Toks := SizedList byte) (M := option) (n := n))
    (fun bs t => bs = binary_of_number_type t :: nil).
Proof.
  unfold parse_number_type.
  do 3 (apply parser_sound_alt; [shelve |]). Unshelve.
  all: eapply parser_sound_cmap; [apply parser_sound_exact_byte |].
  all: intros bs b [Bytes _]; subst; reflexivity.
Qed.

Lemma fixed_encoding_head {A} (opcode : byte) (expected : A) bytes value :
  bytes = opcode :: nil /\ value = expected ->
  exists tail, bytes = opcode :: tail.
Proof. intros [Bytes _]; now exists nil. Qed.

Ltac byte_type_dispatch opcode Complete Head :=
  first
    [exact Complete
    |apply parser_complete_alt_left; exact Complete
    |eapply parser_complete_alt_right_initial with (actual := opcode);
     [numeric_initial
     |discriminate
     |exact Head
     |byte_type_dispatch opcode Complete Head]].

Lemma parse_number_type_byte_complete n t :
  parser_complete
    (parse_number_type (Toks := SizedList byte) (M := option) (n := n))
    (fun bytes value => bytes = binary_of_number_type t :: nil /\ value = t).
Proof.
  destruct t; cbn [binary_of_number_type]; unfold parse_number_type;
    lazymatch goal with
    | |- parser_complete _ (fun bytes value =>
        bytes = ?opcode :: nil /\ value = ?ty) =>
      byte_type_dispatch opcode (fixed_instruction_complete n opcode ty)
        (fixed_encoding_head opcode ty)
    end.
Qed.

Theorem parse_number_type_complete n :
  parser_complete
    (parse_number_type (Toks := SizedList byte) (M := option) (n := n))
    (fun bytes t => bytes = binary_of_number_type t :: nil).
Proof.
  intros m bound input prefix suffix t Bytes Encoding.
  apply (parse_number_type_byte_complete n t
    m bound input prefix suffix t Bytes); auto.
Qed.

Definition block_index_encoding bs x :=
  signed_leb bs (Z.of_N x) /\
  (x <= 4294967295)%N /\ length bs <= 5.

Theorem parse_block_typeidx_sound n :
  parser_sound
    (parse_block_typeidx (Toks := SizedList byte) (M := option) (n := n))
    block_index_encoding.
Proof.
  unfold parse_block_typeidx.
  eapply parser_sound_guardM with
    (P := fun bs z => signed_leb bs z /\ length bs <= 5).
  - intros m bound input s Run.
    apply binary_format_parser_properties.assert_sized_option_correct in Run.
    destruct Run as [Run Width].
    destruct (parser_sound_extract parse_signed signed_leb parse_signed_sound
      n m bound input s Run) as [bs [Bytes Encoding]].
    exists bs; split; [exact Bytes |]. split; [exact Encoding |].
    pose proof (@Sized.sized _ _ _ input) as Lin.
    pose proof (@Sized.sized _ _ _ (Success.leftovers s)) as Lout.
    change (length (input_bytes input) = m) in Lin.
    change (length (output_bytes s) = Success.size s) in Lout.
    rewrite Bytes, length_app in Lin.
    apply N.leb_le in Width; lia.
  - intros bs z x [Encoding Width] E.
    destruct (andb (Z.leb 0 z) (Z.leb z 4294967295)) eqn:Range;
      [|discriminate].
    apply Bool.andb_true_iff in Range.
    destruct Range as [Lower Upper].
    apply Z.leb_le in Lower; apply Z.leb_le in Upper.
    inversion E; subst x.
    unfold block_index_encoding. rewrite Z2N.id by assumption.
    split; [exact Encoding |]. split; [lia |exact Width].
Qed.

Theorem parse_block_typeidx_complete n :
  parser_complete
    (parse_block_typeidx (Toks := SizedList byte) (M := option) (n := n))
    block_index_encoding.
Proof.
  unfold parse_block_typeidx.
  eapply parser_complete_guardM with
    (P := fun bs z => signed_leb bs z /\ length bs <= 5).
  - apply parser_complete_assert_sized.
    + eapply parser_complete_weaken.
      * apply parser_complete_extract; exact parse_signed_complete.
      * intros bs z [Encoding _]; exact Encoding.
    + intros bs z [_ Width]. apply N.leb_le; lia.
  - intros bs x [Encoding [Range Width]].
    exists (Z.of_N x). split.
    + auto.
    + assert (Lower : Z.leb 0 (Z.of_N x) = true)
        by (apply Z.leb_le; apply N2Z.is_nonneg).
      assert (Upper : Z.leb (Z.of_N x) 4294967295 = true)
        by (apply Z.leb_le; lia).
      now rewrite Lower, Upper, N2Z.id.
Qed.
