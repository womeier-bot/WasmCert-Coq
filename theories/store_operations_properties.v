(** Lookup and noninterference laws for store operations.
    Extracted and generalized from CertiRocq's Wasm backend. *)
From Wasm Require Import operations properties.
From mathcomp Require Import ssreflect ssrnat ssrbool eqtype seq.
From Stdlib Require Import List NArith.BinNat Lia.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Store.
Context `{memory : BlockUpdateMemory} `{hfc : host_function_class}.

Lemma supdate_glob_s_get_same s s' addr v :
  supdate_glob_s s addr v = Some s' ->
  option_map g_val (lookup_N s'.(s_globals) addr) = Some v.
Proof.
  unfold supdate_glob_s.
  destruct (lookup_N _ _) as [g|]; last discriminate.
  intro H; injection H as <-. simpl.
  unfold lookup_N. rewrite nth_error_set_eq. reflexivity.
Qed.

(** Store addresses, not module-local indices, determine aliasing. *)
Lemma supdate_glob_s_get_other s s' addr other v :
  supdate_glob_s s addr v = Some s' ->
  addr <> other ->
  lookup_N s'.(s_globals) other = lookup_N s.(s_globals) other.
Proof.
  unfold supdate_glob_s.
  destruct (lookup_N _ _) as [g|] eqn:Hg; last discriminate.
  intros H Hne; injection H as <-. simpl. unfold lookup_N in *.
  apply nth_error_set_neq.
  - intro Heq. apply Hne. now apply Nnat.N2Nat.inj.
  - apply/ltP. apply List.nth_error_Some. congruence.
Qed.

Lemma supdate_glob_get_same s s' inst i v :
  supdate_glob s inst i v = Some s' ->
  sglob_val s' inst i = Some v.
Proof.
  unfold supdate_glob, sglob_ind.
  destruct (lookup_N _ _) as [addr|] eqn:Hi; last discriminate.
  simpl. intro H.
  unfold sglob_val, sglob, sglob_ind. rewrite Hi.
  exact (supdate_glob_s_get_same H).
Qed.

Lemma supdate_glob_get_other s s' inst i read_inst j addr other v :
  lookup_N inst.(inst_globals) i = Some addr ->
  lookup_N read_inst.(inst_globals) j = Some other ->
  addr <> other ->
  supdate_glob s inst i v = Some s' ->
  sglob_val s' read_inst j = sglob_val s read_inst j.
Proof.
  intros Hi Hj Hne H.
  unfold supdate_glob, sglob_ind in H. rewrite Hi in H. simpl in H.
  unfold sglob_val, sglob, sglob_ind. rewrite Hj.
  now rewrite (supdate_glob_s_get_other H Hne).
Qed.

Lemma supdate_glob_preserves_components s s' inst i v :
  supdate_glob s inst i v = Some s' ->
  s_funcs s' = s_funcs s /\ s_tables s' = s_tables s /\
  s_mems s' = s_mems s /\ s_elems s' = s_elems s /\
  s_datas s' = s_datas s.
Proof.
  unfold supdate_glob, sglob_ind, supdate_glob_s.
  destruct (lookup_N _ _); last discriminate. simpl.
  destruct (lookup_N _ _); last discriminate.
  intro H; injection H as <-. repeat split.
Qed.

Lemma supdate_glob_get_other_nodup s s' inst i j v :
  NoDup inst.(inst_globals) ->
  i <> j ->
  supdate_glob s inst i v = Some s' ->
  sglob_val s' inst j = sglob_val s inst j.
Proof.
  intros Hnodup Hne H.
  unfold supdate_glob, sglob_ind in H.
  destruct (lookup_N (inst_globals inst) i) as [addr|] eqn:Hi;
    last discriminate.
  destruct (lookup_N (inst_globals inst) j) as [other|] eqn:Hj.
  - eapply supdate_glob_get_other; [exact Hi|exact Hj| |].
    + intro Heq. subst other. apply Hne. apply Nnat.N2Nat.inj.
      have Huniq := (proj1 (List.NoDup_nth_error _) Hnodup).
      unfold lookup_N in Hi, Hj.
      apply Huniq; first (apply List.nth_error_Some; congruence).
      congruence.
    + unfold supdate_glob, sglob_ind. rewrite Hi. exact H.
  - unfold sglob_val, sglob, sglob_ind. now rewrite Hj.
Qed.

Lemma upd_s_mem_preserves_globals s mems inst i :
  sglob_val (upd_s_mem s mems) inst i = sglob_val s inst i.
Proof. reflexivity. Qed.

Lemma smem_grow_preserves_components s s' inst delta old_size :
  smem_grow s inst delta = Some (s', old_size) ->
  s_funcs s' = s_funcs s /\ s_tables s' = s_tables s /\
  s_globals s' = s_globals s /\ s_elems s' = s_elems s /\
  s_datas s' = s_datas s.
Proof.
  unfold smem_grow.
  destruct (lookup_N _ _); last discriminate.
  destruct (lookup_N _ _); last discriminate.
  destruct (mem_grow _ _); last discriminate.
  intro H; injection H as <- _. repeat split.
Qed.

Lemma selem_drop_get_same s s' inst i elem :
  selem s inst i = Some elem ->
  selem_drop s inst i = Some s' ->
  selem s' inst i =
    Some (Build_eleminst elem.(eleminst_type) [::]).
Proof.
  unfold selem, selem_drop.
  destruct (lookup_N (inst_elems inst) i) as [addr|] eqn:Hi; last discriminate.
  destruct (lookup_N (s_elems s) addr) as [old|] eqn:He; last discriminate.
  intros H H'; injection H as <-; injection H' as <-. simpl.
  unfold lookup_N. now rewrite nth_error_set_eq.
Qed.

Lemma selem_drop_get_other s s' inst i read_inst j addr other :
  lookup_N inst.(inst_elems) i = Some addr ->
  lookup_N read_inst.(inst_elems) j = Some other ->
  addr <> other ->
  selem_drop s inst i = Some s' ->
  selem s' read_inst j = selem s read_inst j.
Proof.
  intros Hi Hj Hne. unfold selem_drop. rewrite Hi.
  destruct (lookup_N (s_elems s) addr) eqn:He; last discriminate.
  intro H; injection H as <-. unfold selem. simpl. rewrite Hj.
  unfold lookup_N in *.
  apply nth_error_set_neq.
  - intro Heq. apply Hne. now apply Nnat.N2Nat.inj.
  - apply/ltP. apply List.nth_error_Some. congruence.
Qed.

Lemma selem_drop_preserves_components s s' inst i :
  selem_drop s inst i = Some s' ->
  s_funcs s' = s_funcs s /\ s_tables s' = s_tables s /\
  s_mems s' = s_mems s /\ s_globals s' = s_globals s /\
  s_datas s' = s_datas s.
Proof.
  unfold selem_drop.
  destruct (lookup_N _ _); last discriminate.
  destruct (lookup_N _ _); last discriminate.
  intro H; injection H as <-. repeat split.
Qed.

Lemma selem_drop_preserves_stab s s' inst i read_inst table :
  selem_drop s inst i = Some s' ->
  stab s' read_inst table = stab s read_inst table.
Proof.
  intro H. have [_ [Htabs _]] := selem_drop_preserves_components H.
  unfold stab, stab_ind. now rewrite Htabs.
Qed.

Lemma selem_drop_preserves_stab_elem s s' inst i read_inst table index :
  selem_drop s inst i = Some s' ->
  stab_elem s' read_inst table index = stab_elem s read_inst table index.
Proof.
  intro H. have [_ [Htabs _]] := selem_drop_preserves_components H.
  unfold stab_elem. now rewrite Htabs.
Qed.

Lemma stab_update_get_same s s' inst table index v tab :
  stab s inst table = Some tab ->
  stab_update s inst table index v = Some s' ->
  stab s' inst table =
    Some (Build_tableinst tab.(tableinst_type)
      (set_nth v tab.(tableinst_elem) (N.to_nat index) v)).
Proof.
  unfold stab, stab_ind, stab_update.
  destruct (lookup_N (inst_tables inst) table) as [addr|] eqn:Hi; last discriminate.
  destruct (lookup_N (s_tables s) addr) eqn:Ht; last discriminate.
  intro H; injection H as <-.
  destruct (_ <? _)%N; last discriminate.
  intro H; injection H as <-. simpl.
  unfold lookup_N. now rewrite nth_error_set_eq.
Qed.

Lemma stab_update_preserve_type_size s s' inst table index v tab tab' :
  stab s inst table = Some tab ->
  stab s' inst table = Some tab' ->
  stab_update s inst table index v = Some s' ->
  tableinst_type tab' = tableinst_type tab /\ tab_size tab' = tab_size tab.
Proof.
  unfold stab, stab_ind, stab_update.
  destruct (lookup_N (inst_tables inst) table) as [addr|] eqn:Hi; last discriminate.
  destruct (lookup_N (s_tables s) addr) eqn:Ht; last discriminate.
  intros Htab Htab' H. injection Htab as <-.
  destruct (_ <? _)%N eqn:Hbound; last discriminate.
  injection H as <-. simpl in Htab'.
  unfold lookup_N in Htab'. rewrite nth_error_set_eq in Htab'.
  injection Htab' as <-. simpl. split; first reflexivity.
  unfold tab_size. apply set_nth_length. apply/ltP.
  apply N.ltb_lt in Hbound. unfold tab_size in Hbound. lia.
Qed.

Lemma stab_update_elem_same s s' inst table index v :
  stab_update s inst table index v = Some s' ->
  stab_elem s' inst table index = Some v.
Proof.
  unfold stab_update.
  destruct (lookup_N (inst_tables inst) table) as [addr|] eqn:Hi; last discriminate.
  destruct (lookup_N (s_tables s) addr) eqn:Ht; last discriminate.
  destruct (_ <? _)%N; last discriminate.
  intro H; injection H as <-.
  unfold stab_elem, stab, stab_ind. simpl. rewrite Hi.
  unfold lookup_N. rewrite nth_error_set_eq. simpl.
  now rewrite nth_error_set_eq.
Qed.

Lemma stab_update_elem_other s s' inst table index other v :
  stab_update s inst table index v = Some s' ->
  index <> other ->
  stab_elem s' inst table other = stab_elem s inst table other.
Proof.
  unfold stab_update.
  destruct (lookup_N (inst_tables inst) table) as [addr|] eqn:Hi; last discriminate.
  destruct (lookup_N (s_tables s) addr) eqn:Ht; last discriminate.
  destruct (_ <? _)%N eqn:Hbound; last discriminate.
  intros H Hne; injection H as <-.
  unfold stab_elem, stab, stab_ind. simpl. rewrite Hi.
  unfold lookup_N in *. rewrite nth_error_set_eq Ht. simpl.
  apply nth_error_set_neq.
  - intro Heq. apply Hne. now apply Nnat.N2Nat.inj.
  - apply/ltP. apply N.ltb_lt in Hbound. unfold tab_size in Hbound. lia.
Qed.

Lemma stab_update_preserves_components s s' inst table index v :
  stab_update s inst table index v = Some s' ->
  s_funcs s' = s_funcs s /\ s_mems s' = s_mems s /\
  s_globals s' = s_globals s /\ s_elems s' = s_elems s /\
  s_datas s' = s_datas s.
Proof.
  unfold stab_update.
  destruct (lookup_N _ _); last discriminate.
  destruct (lookup_N _ _); last discriminate.
  destruct (_ <? _)%N; last discriminate.
  intro H; injection H as <-. repeat split.
Qed.

End Store.
