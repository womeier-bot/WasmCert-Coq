(** Laws for the public memory operations.
    Extracted and generalized from CertiRocq's Wasm backend. *)
From Stdlib Require Import List PeanoNat NArith ZArith Lia.
From Wasm Require Import operations type_preservation.
From mathcomp Require Import ssreflect ssrnat ssrbool eqtype seq.
From Stdlib Require Import NArith.BinNat.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Lemma bytes_takefill_length b n bs :
  length (bytes_takefill b n bs) = n.
Proof.
  unfold bytes_takefill. destruct (Nat.ltb (length bs) n) eqn:H.
  - apply Nat.ltb_lt in H. rewrite length_app repeat_length ssrnat.subnE. lia.
  - apply Nat.ltb_ge in H. rewrite length_firstn. lia.
Qed.

Section Memory.
Context `{memory : BlockUpdateMemory}.

Lemma load_length m addr off width bs :
  load m addr off width = Some bs ->
  length bs = N.to_nat width.
Proof.
  unfold load. destruct (_ <=? _)%N; last discriminate.
  unfold read_bytes. intro H. apply those_length in H.
  rewrite length_map length_is_size size_iota in H.
  rewrite nat_bin in H. symmetry. exact H.
Qed.

Local Lemma nth_error_iota start len i :
  (i < len)%coq_nat ->
  List.nth_error (iota start len) i = Some (start + i)%coq_nat.
Proof.
  revert start i. induction len; intros start i H; first lia.
  destruct i; simpl.
  - f_equal. lia.
  - rewrite IHlen; last lia. f_equal. lia.
Qed.

Local Lemma in_iota_bound start len i :
  List.In i (iota start len) -> Nat.le start i /\ Nat.lt i (Nat.add start len).
Proof.
  revert start. induction len; intros start H; simpl in H; first contradiction.
  destruct H as [<-|H]; first lia.
  apply IHlen in H. lia.
Qed.

(** A single pointwise lookup fact suffices for all higher-level read laws. *)
Lemma read_bytes_ext m m' addr len :
  (forall i, (i < len)%coq_nat ->
    mem_lookup (addr + N.of_nat i) m.(meminst_data) =
    mem_lookup (addr + N.of_nat i) m'.(meminst_data)) ->
  read_bytes m addr len = read_bytes m' addr len.
Proof.
  intro H. unfold read_bytes. f_equal. apply List.map_ext_in.
  intros i Hi. apply in_iota_bound in Hi. apply H. lia.
Qed.

Lemma write_bytes_read_bytes mt md addr bs md' :
  write_bytes md addr bs = Some md' ->
  read_bytes (Build_meminst mt md') addr (length bs) = Some bs.
Proof.
  intro Hw. unfold read_bytes. simpl.
  apply those_spec.
  - rewrite length_map. apply size_iota.
  - intros i b Hnth.
    have Hi : (i < length bs)%coq_nat.
    { apply List.nth_error_Some. congruence. }
    erewrite map_nth_error; last by apply nth_error_iota.
    simpl. do 2 f_equal.
    unfold write_bytes, write_bytes_gen in Hw.
    erewrite mem_update_gen_lookup; [|exact Hw|lia].
    unfold lookup_N. rewrite Nnat.Nat2N.id. by rewrite Hnth.
Qed.

(** Either ordering of disjoint half-open read/write intervals is allowed. *)
Lemma write_bytes_read_bytes_disjoint mt md addr bs md' a len :
  write_bytes md addr bs = Some md' ->
  ((a + N.of_nat len <= addr)%N \/
   (addr + N.of_nat (length bs) <= a)%N) ->
  read_bytes (Build_meminst mt md') a len =
  read_bytes (Build_meminst mt md) a len.
Proof.
  intros Hw Hdisj. apply read_bytes_ext. intros i Hi. simpl.
  unfold write_bytes, write_bytes_gen in Hw.
  destruct Hdisj.
  - eapply mem_update_gen_lookup_lt; eauto; lia.
  - eapply mem_update_gen_lookup_ge; eauto; lia.
Qed.

Lemma store_preserve_type_length m addr off bs width m' :
  store m addr off bs width = Some m' ->
  meminst_type m = meminst_type m' /\ mem_length m = mem_length m'.
Proof.
  unfold store. destruct (_ <=? _)%N; last discriminate.
  unfold write_bytes_meminst, write_bytes, write_bytes_gen.
  destruct (mem_update_gen _ _ _ _) eqn:Hw; last discriminate.
  intro H; injection H as <-. split; first reflexivity.
  unfold mem_length. simpl.
  exact (write_bytes_gen_preserve_length Hw).
Qed.

Lemma store_success m addr off bs width :
  (addr + off + N.of_nat width <= mem_length m)%N ->
  exists m', store m addr off bs width = Some m'.
Proof.
  intro Hbound. unfold store.
  have Hb : (addr + off + N.of_nat width <=? mem_length m)%N = true
    by apply N.leb_le.
  rewrite Hb. unfold write_bytes_meminst, write_bytes, write_bytes_gen.
  destruct (mem_update_gen _ _ _ _) eqn:Hw; first eauto.
  exfalso.
  have Hcan := @mem_update_gen_ib memory (addr + off)
    (N.of_nat (length (bytes_takefill #00 width bs)))
    (fun n => match lookup_N (bytes_takefill #00 width bs) n with
              | Some b => b | None => #00 end) m.(meminst_data).
  rewrite bytes_takefill_length in Hcan Hw.
  exact (Hcan Hbound Hw).
Qed.

Lemma store_load m addr off bs width m' :
  store m addr off bs width = Some m' ->
  load m' addr off (N.of_nat width) = Some (bytes_takefill #00 width bs).
Proof.
  intro Hstore.
  have [_ Hlength] := store_preserve_type_length Hstore.
  unfold store in Hstore.
  destruct (_ <=? _)%N eqn:Hbound; last discriminate.
  unfold write_bytes_meminst in Hstore.
  destruct (write_bytes _ _ _) eqn:Hw; last discriminate.
  injection Hstore as <-.
  unfold load. rewrite -Hlength.
  replace (addr + (off + N.of_nat width))%N
    with (addr + off + N.of_nat width)%N by lia.
  rewrite Hbound.
  have Hread := write_bytes_read_bytes (meminst_type m) Hw.
  rewrite bytes_takefill_length in Hread.
  rewrite nat_bin Nnat.Nat2N.id. exact Hread.
Qed.

Lemma store_load_disjoint m addr off bs width m' a read_off read_width :
  store m addr off bs width = Some m' ->
  ((a + read_off + read_width <= addr + off)%N \/
   (addr + off + N.of_nat width <= a + read_off)%N) ->
  load m' a read_off read_width = load m a read_off read_width.
Proof.
  intros Hstore Hdisj.
  have [_ Hlength] := store_preserve_type_length Hstore.
  unfold store, write_bytes_meminst in Hstore.
  destruct (_ <=? _)%N; last discriminate.
  destruct (write_bytes _ _ _) eqn:Hw; last discriminate.
  injection Hstore as <-.
  unfold load. rewrite -Hlength.
  destruct (_ <=? _)%N; last reflexivity.
  eapply write_bytes_read_bytes_disjoint; first exact Hw.
  rewrite bytes_takefill_length -N_nat_bin.
  destruct Hdisj; [left|right]; lia.
Qed.

Lemma store_offset_eq m addr off bs width :
  store m addr off bs width = store m (addr + off) 0%N bs width.
Proof. unfold store. now rewrite N.add_0_r. Qed.

(** Growth updates the minimum limit; it does not preserve the complete type. *)
Lemma mem_grow_effect m delta m' :
  mem_grow m delta = Some m' ->
  mem_length m' = (mem_length m + delta * page_size)%N /\
  meminst_type m' =
    Build_limits (mem_size m + delta)%N m.(meminst_type).(lim_max) /\
  memory.mem_grow (delta * page_size) m.(meminst_data) =
    Some m'.(meminst_data).
Proof.
  unfold mem_grow.
  destruct (_ <=? _)%N; last discriminate.
  destruct (memory.mem_grow _ _) eqn:Hg; last discriminate.
  destruct (lim_max _) as [maximum|].
  - destruct (_ <=? _)%N; last discriminate.
    intro H; injection H as <-. simpl.
    split; last auto. unfold mem_length. simpl.
    exact (memory.mem_grow_length Hg).
  - intro H; injection H as <-. simpl.
    split; last auto. unfold mem_length. simpl.
    exact (memory.mem_grow_length Hg).
Qed.

Lemma mem_grow_mem_size m delta m' :
  mem_grow m delta = Some m' ->
  mem_size m' = (mem_size m + delta)%N.
Proof.
  intro H. have [Hlen _] := mem_grow_effect H.
  unfold mem_size. rewrite Hlen N.div_add; first reflexivity.
  unfold page_size. discriminate.
Qed.

Lemma mem_grow_read_bytes m delta m' addr len :
  mem_grow m delta = Some m' ->
  (addr + N.of_nat len <= mem_length m)%N ->
  read_bytes m' addr len = read_bytes m addr len.
Proof.
  intros Hg Hbound. have [_ [_ Hdata]] := mem_grow_effect Hg.
  apply read_bytes_ext. intros i Hi.
  eapply memory.mem_grow_lookup; first (unfold mem_length in Hbound; lia).
  exact Hdata.
Qed.

Lemma mem_grow_load m delta m' addr off width :
  mem_grow m delta = Some m' ->
  (addr + off + width <= mem_length m)%N ->
  load m' addr off width = load m addr off width.
Proof.
  intros Hg Hbound. have [Hlen _] := mem_grow_effect Hg.
  unfold load.
  have Hb : (addr + (off + width) <=? mem_length m)%N = true
    by (apply N.leb_le; lia).
  have Hb' : (addr + (off + width) <=? mem_length m')%N = true
    by (apply N.leb_le; lia).
  rewrite Hb Hb'. eapply mem_grow_read_bytes; first exact Hg.
  rewrite -N_nat_bin. lia.
Qed.

End Memory.

(** Adapted from IrisWasm's [deserialise_bits], via CertiRocq. *)
Lemma deserialise_serialise v t :
  typeof_num v == t -> wasm_deserialise (serialise_num v) t = v.
Proof.
  intro Htv. unfold wasm_deserialise.
  destruct t; unfold serialise_num; destruct v; try by inversion Htv.
  - rewrite Memdata.decode_encode_int Z.mod_small.
    + by rewrite Wasm_int.Int32.repr_unsigned.
    + destruct i. simpl. replace (two_power_pos _)
        with Wasm_int.Int32.modulus; [lia|done].
  - rewrite Memdata.decode_encode_int Z.mod_small.
    + by rewrite Wasm_int.Int64.repr_unsigned.
    + destruct i. simpl. replace (two_power_pos _)
        with Wasm_int.Int64.modulus; [lia|done].
  - rewrite Memdata.decode_encode_int_4.
    by rewrite Wasm_float.FloatSize32.of_to_bits.
  - rewrite Memdata.decode_encode_int_8.
    by rewrite Wasm_float.FloatSize64.of_to_bits.
Qed.

Local Lemma int_of_bytes_bounds bs :
  (0 <= Memdata.int_of_bytes bs < 256 ^ Z.of_nat (length bs))%Z.
Proof.
  induction bs as [|b bs IH]; first (simpl; lia).
  simpl Memdata.int_of_bytes. simpl length.
  rewrite Nat2Z.inj_succ Z.pow_succ_r; last lia.
  have Hb := Integers.Byte.unsigned_range b.
  change (0 <= Integers.Byte.unsigned b < 256)%Z in Hb.
  nia.
Qed.

Lemma decode_int_bounds bs :
  (0 <= Memdata.decode_int bs < 256 ^ Z.of_nat (length bs))%Z.
Proof.
  unfold Memdata.decode_int.
  have H := int_of_bytes_bounds (Memdata.rev_if_be bs).
  now rewrite Memdata.rev_if_be_length in H.
Qed.
