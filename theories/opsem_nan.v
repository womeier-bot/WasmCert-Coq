(** The operational semantics with nondeterministic [NaN] results **)
(* The semantics [reduce_with] of [opsem] is parameterised by the results
   permitted for binary numeric operators. This file relates its
   instances: the deterministic one of [app_binop] ([reduce]) and the one
   that admits every result permitted by the specification
   ([reduce_legal], using [app_binop_legal] of [numerics_nan]). *)

From mathcomp Require Import ssreflect ssrfun ssrnat ssrbool eqtype seq.
From Stdlib Require Import Relations.Relation_Operators.
From Wasm Require Import numerics operations opsem numerics_nan.

(* see common.v *)
Set SsrOldRewriteGoalsOrder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Section Host.

Context `{ho: host}.

(** ** Monotonicity in the permitted results **)

Section Mono.

Variables R R' : binop -> value_num -> value_num -> value_num -> Prop.
Hypothesis sub : forall op v1 v2 v, R op v1 v2 v -> R' op v1 v2 v.

Lemma reduce_simple_with_mono es es' :
  reduce_simple_with R es es' -> reduce_simple_with R' es es'.
Proof. case => *; solve [econstructor; eauto]. Qed.

Lemma reduce_with_mono hs s f es hs' s' f' es' :
  reduce_with R hs s f es hs' s' f' es' -> reduce_with R' hs s f es hs' s' f' es'.
Proof.
  elim => *;
    first [ by apply: r_simple; apply: reduce_simple_with_mono
          | by eapply r_label; eauto
          | by apply: r_frame
          | solve [econstructor; eauto] ].
Qed.

Lemma reduce_tuple_with_mono c c' :
  reduce_tuple_with R c c' -> reduce_tuple_with R' c c'.
Proof. move: c c' => [[[hs s] f] es] [[[hs' s'] f'] es']. exact: reduce_with_mono. Qed.

Lemma reduce_trans_with_mono c c' :
  reduce_trans_with R c c' -> reduce_trans_with R' c c'.
Proof.
  elim => [x y H|x|x y z _ IH1 _ IH2].
  - apply: rt_step. exact: reduce_tuple_with_mono.
  - exact: rt_refl.
  - exact: rt_trans IH1 IH2.
Qed.

End Mono.

(** The deterministic semantics is the instance [app_binop_det]. **)
Lemma reduce_tuple_det c c' : reduce_tuple c c' <-> reduce_tuple_with app_binop_det c c'.
Proof. by []. Qed.

Lemma reduce_trans_det c c' : reduce_trans c c' <-> reduce_trans_with app_binop_det c c'.
Proof. by []. Qed.

(** ** The semantics with all permitted [NaN] results **)

Definition reduce_simple_legal := reduce_simple_with app_binop_legal.
Definition reduce_legal := reduce_with app_binop_legal.
Definition reduce_tuple_legal := reduce_tuple_with app_binop_legal.
Definition reduce_trans_legal := reduce_trans_with app_binop_legal.

(** Every deterministic execution is permitted. **)
Lemma reduce_simple_det_legal es es' :
  reduce_simple es es' -> reduce_simple_legal es es'.
Proof. apply: reduce_simple_with_mono => ????. exact: app_binop_deterministic. Qed.

Lemma reduce_det_legal hs s f es hs' s' f' es' :
  reduce hs s f es hs' s' f' es' -> reduce_legal hs s f es hs' s' f' es'.
Proof. apply: reduce_with_mono => ????. exact: app_binop_deterministic. Qed.

Lemma reduce_tuple_det_legal c c' : reduce_tuple c c' -> reduce_tuple_legal c c'.
Proof. apply: reduce_tuple_with_mono => ????. exact: app_binop_deterministic. Qed.

Lemma reduce_trans_det_legal c c' : reduce_trans c c' -> reduce_trans_legal c c'.
Proof. apply: reduce_trans_with_mono => ????. exact: app_binop_deterministic. Qed.

(** A policy that admits at most the permitted results (for example the
  results of a particular implementation) refines [reduce_legal]. **)
Lemma reduce_trans_policy_legal (R : binop -> value_num -> value_num -> value_num -> Prop) c c' :
  (forall op v1 v2 v, R op v1 v2 v -> app_binop_legal op v1 v2 v) ->
  reduce_trans_with R c c' -> reduce_trans_legal c c'.
Proof. move=> H. exact: reduce_trans_with_mono. Qed.

End Host.

(** ** Permitted results of [app_binop_legal] **)

(** A permitted result exists exactly when [app_binop] succeeds: the
  relation adds no trap and removes none. It has the type of the
  deterministic result and is equal to it, or both are [NaN]s of the same
  width. **)
Lemma app_binop_legal_cases op v1 v2 v :
  app_binop_legal op v1 v2 v ->
  exists w, app_binop op v1 v2 = Some w /\
    [\/ v = w,
        (exists c c', [/\ v = VAL_float32 c, w = VAL_float32 c',
                       Wasm_float.Float32.is_nan c & Wasm_float.Float32.is_nan c']) |
        (exists c c', [/\ v = VAL_float64 c, w = VAL_float64 c',
                       Wasm_float.Float64.is_nan c & Wasm_float.Float64.is_nan c'])].
Proof.
  rewrite /app_binop_legal.
  case: op => [iop|fop]; case: v1 => c1; case: v2 => c2; case: v => c L;
    try by (eexists; split; [exact L|apply: Or31; reflexivity]).
  - have [w [E C]] := Wasm_float_nan.Float32.binop_legal_cases L.
    exists (VAL_float32 w). split; first by rewrite /app_binop /= E.
    case: C => [->|[N N']]; first exact: Or31.
    apply: Or32. by exists c, w.
  - have [w [E C]] := Wasm_float_nan.Float64.binop_legal_cases L.
    exists (VAL_float64 w). split; first by rewrite /app_binop /= E.
    case: C => [->|[N N']]; first exact: Or31.
    apply: Or33. by exists c, w.
Qed.

Lemma app_binop_legal_typeof op v1 v2 v :
  app_binop_legal op v1 v2 v ->
  exists w, app_binop op v1 v2 = Some w /\ typeof_num v = typeof_num w.
Proof.
  move=> /app_binop_legal_cases [w [E C]]. exists w. split => //.
  by case: C => [->|[c [c' [-> -> _ _]]]|[c [c' [-> -> _ _]]]].
Qed.

Lemma app_binop_legal_failure op v1 v2 v :
  app_binop op v1 v2 = None -> ~ app_binop_legal op v1 v2 v.
Proof. move=> E /app_binop_legal_typeof [w [E' _]]. by rewrite E in E'. Qed.

(** ** The relation is nondeterministic **)

(** For example [0 / 0] in [f32] may produce the positive and the negative
  canonical [NaN], two different results. **)
Lemma reduce_simple_legal_choice `{ho: host} :
  let z := VAL_float32 (Wasm_float.Float32.pos_zero) in
  let op := BI_binop T_f32 (Binop_f BOF_div) in
  forall s : bool,
    reduce_simple_legal [:: $VN z; $VN z; AI_basic op]
      [:: $VN (VAL_float32 (Wasm_float.Float32.canonical_nan s))].
Proof.
  move=> z op s. apply: rs_binop_success => //=.
Qed.

Lemma canonical_nan32_sign_distinct :
  Wasm_float.Float32.canonical_nan true <> Wasm_float.Float32.canonical_nan false.
Proof. by []. Qed.
