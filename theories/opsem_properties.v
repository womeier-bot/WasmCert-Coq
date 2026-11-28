(** Contextual closure of multi-step operational semantics.
    Extracted and generalized from CertiRocq's Wasm backend. *)
From Stdlib Require Import Relations.Relation_Operators.
From Wasm Require Import opsem properties.
From mathcomp Require Import ssreflect ssrbool seq.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Host.
Context `{ho : host}.

(** A single-step simulation lifts to reflexive transitive closure. *)
Local Lemma reduce_trans_map F :
  (forall x y, reduce_tuple x y -> reduce_tuple (F x) (F y)) ->
  forall x y, reduce_trans x y -> reduce_trans (F x) (F y).
Proof.
  intros HF x y H. induction H.
  - apply rt_step. now apply HF.
  - apply rt_refl.
  - eapply rt_trans; eassumption.
Qed.

Lemma reduce_trans_label es es' hs hs' s s' f f' k (lh : lholed k) :
  reduce_trans (hs, s, f, es) (hs', s', f', es') ->
  reduce_trans (hs, s, f, lfill lh es) (hs', s', f', lfill lh es').
Proof.
  apply (reduce_trans_map
    (F := fun '(hs, s, f, es) => (hs, s, f, lfill lh es))).
  intros [[[hs0 s0] f0] es0] [[[hs1 s1] f1] es1] H.
  simpl in *. eapply r_label; eauto.
Qed.

Lemma reduce_trans_frame es es' hs hs' s s' f f' n f0 :
  reduce_trans (hs, s, f, es) (hs', s', f', es') ->
  reduce_trans (hs, s, f0, [:: AI_frame n f es])
               (hs', s', f0, [:: AI_frame n f' es']).
Proof.
  apply (reduce_trans_map
    (F := fun '(hs, s, f, es) => (hs, s, f0, [:: AI_frame n f es]))).
  intros [[[hs0 s0] f1] es0] [[[hs1 s1] f2] es1] H.
  simpl in *. now apply r_frame.
Qed.

Lemma reduce_trans_app es es' hs hs' s s' f f' tail :
  reduce_trans (hs, s, f, es) (hs', s', f', es') ->
  reduce_trans (hs, s, f, es ++ tail) (hs', s', f', es' ++ tail).
Proof.
  exact (reduce_trans_label (LH_base [::] tail)).
Qed.

Lemma reduce_trans_const_app es es' hs hs' s s' f f' prefix :
  const_list prefix ->
  reduce_trans (hs, s, f, es) (hs', s', f', es') ->
  reduce_trans (hs, s, f, prefix ++ es) (hs', s', f', prefix ++ es').
Proof.
  intros Hconst Hred.
  apply const_es_exists in Hconst as [vs ->].
  have H := reduce_trans_label (LH_base vs [::]) Hred.
  simpl in H. by rewrite !cats0 in H.
Qed.

Lemma reduce_trans_label_arity es es' hs hs' s s' f f' n cont :
  reduce_trans (hs, s, f, es) (hs', s', f', es') ->
  reduce_trans (hs, s, f, [:: AI_label n cont es])
               (hs', s', f', [:: AI_label n cont es']).
Proof.
  intro Hred.
  have H := reduce_trans_label
    (LH_rec [::] n cont (LH_base [::] [::]) [::]) Hred.
  simpl in H. by rewrite !cats0 in H.
Qed.

End Host.
