(** Nondeterministic NaN results of the scalar float binary operators **)
(* Intended as a self-contained addition to WasmCert-Rocq: it only uses
   [numerics] and [operations] and changes none of their definitions. *)

From Wasm Require Import numerics operations.
From mathcomp Require Import ssreflect ssrfun ssrnat ssrbool eqtype seq.

(* see common.v *)
Set SsrOldRewriteGoalsOrder.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

(** The functions in [numerics] choose one [NaN] whenever the
  specification leaves the result open: [nans] returns a fixed canonical
  or arithmetic [NaN]. This file describes the full set of results that
  the specification permits, following
  https://webassembly.github.io/spec/core/exec/numerics.html#nan-propagation
  and the clauses of [fadd], [fsub], [fmul], [fdiv], [fmin] and [fmax].

  - If every [NaN] input is canonical (including when there is none), the
    result is a canonical [NaN] of either sign.
  - Otherwise the result is any arithmetic [NaN], of either sign.

  A non-[NaN] result is exactly the deterministic one, including the sign
  of zero. [fcopysign] and all other operations are unaffected: the
  specification transports [NaN] payloads and signs there exactly, so
  stores, reinterpretation, [neg], [abs] and [copysign] observe the
  chosen bits unchanged. The deterministic [numerics] instance is one
  member of each set ([*_deterministic] below). **)

Module Wasm_float_nan.

(** The signature of [Wasm_float.Make FS], so that the results below are
  stated about the existing [Wasm_float.Float32] and [Wasm_float.Float64]. **)
Module Type FloatOf (FS : Wasm_float.FloatSize).
  Include Wasm_float.Make FS.
End FloatOf.

Module Make (FS : Wasm_float.FloatSize) (F : FloatOf FS).

Import F.

(** Every [NaN] among [zs] is canonical. **)
Definition canonical_inputs (zs : seq T) : bool :=
  all (fun z => is_nan z ==> is_canonical z) zs.

(** [z] is one of the results of [nans zs] in the specification. **)
Definition nans_legal (zs : seq T) (z : T) : bool :=
  if canonical_inputs zs then is_canonical z else is_arithmetic z.

(** The cases in which each operator returns [nans] in the specification.
  Division of a nonzero number by zero is an infinity, not a [NaN]. **)
Definition fadd_nan (z1 z2 : T) : bool :=
  is_nan z1 || is_nan z2 || [&& is_infinity z1, is_infinity z2 & sign z1 != sign z2].
Definition fsub_nan (z1 z2 : T) : bool :=
  is_nan z1 || is_nan z2 || [&& is_infinity z1, is_infinity z2 & sign z1 == sign z2].
Definition fmul_nan (z1 z2 : T) : bool :=
  is_nan z1 || is_nan z2 || (is_infinity z1 && is_zero z2) || (is_infinity z2 && is_zero z1).
Definition fdiv_nan (z1 z2 : T) : bool :=
  is_nan z1 || is_nan z2 || (is_infinity z1 && is_infinity z2) || (is_zero z1 && is_zero z2).
Definition fminmax_nan (z1 z2 : T) : bool := is_nan z1 || is_nan z2.

(** [z] is a permitted result of [op z1 z2], where [op] is the
  deterministic operator and [nan] its [NaN] condition. **)
Definition legal (nan : T -> T -> bool) (op : T -> T -> T) (z1 z2 z : T) : bool :=
  if nan z1 z2 then nans_legal [:: z1; z2] z else eqb z (op z1 z2).

Definition fadd_legal := legal fadd_nan fadd.
Definition fsub_legal := legal fsub_nan fsub.
Definition fmul_legal := legal fmul_nan fmul.
Definition fdiv_legal := legal fdiv_nan fdiv.
Definition fmin_legal := legal fminmax_nan fmin.
Definition fmax_legal := legal fminmax_nan fmax.

Definition binop_legal (op : binop_f) (z1 z2 z : T) : bool :=
  match op with
  | BOF_add => fadd_legal z1 z2 z
  | BOF_sub => fsub_legal z1 z2 z
  | BOF_mul => fmul_legal z1 z2 z
  | BOF_div => fdiv_legal z1 z2 z
  | BOF_min => fmin_legal z1 z2 z
  | BOF_max => fmax_legal z1 z2 z
  | BOF_copysign => eqb z (fcopysign z1 z2)
  end.

(** ** Properties of [nans_legal] **)

Lemma eqbE z1 z2 : reflect (z1 = z2) (eqb z1 z2).
Proof. exact: eqbP. Qed.

Lemma canonical_is_nan z : is_canonical z -> is_nan z.
Proof. by case: z. Qed.

Lemma canonical_is_arithmetic z : is_canonical z -> is_arithmetic z.
Proof.
  case: z => // s pl ok. rewrite /is_canonical /is_arithmetic => /eqP ->.
  exact: canonical_pl_is_arithmetic.
Qed.

Lemma canonical_inputs_filter zs :
  all is_canonical (filter is_nan zs) = canonical_inputs zs.
Proof. by rewrite /canonical_inputs all_filter. Qed.

(** Every permitted result is a [NaN]. **)
Lemma nans_legal_is_nan zs z : nans_legal zs z -> is_nan z.
Proof.
  rewrite /nans_legal. case: (canonical_inputs zs); first exact: canonical_is_nan.
  exact: is_arithmetic_is_nan.
Qed.

(** A canonical [NaN] of either sign is always permitted. **)
Lemma nans_legal_canonical zs s : nans_legal zs (canonical_nan s).
Proof.
  have C : is_canonical (canonical_nan s) by rewrite /canonical_nan /is_canonical eqxx.
  rewrite /nans_legal. case: (canonical_inputs zs) => //. exact: canonical_is_arithmetic.
Qed.

(** If some input is a non-canonical [NaN], every arithmetic [NaN] is permitted. **)
Lemma nans_legal_arithmetic zs z :
  ~~ canonical_inputs zs -> is_arithmetic z -> nans_legal zs z.
Proof. rewrite /nans_legal. by case: (canonical_inputs zs). Qed.

(** The sign of a [NaN] result is never constrained. **)
Lemma nans_legal_set_sign zs s z : nans_legal zs (set_sign s z) = nans_legal zs z.
Proof. by case: z. Qed.

(** Only arithmetic [NaN]s are permitted: in particular no signaling one. **)
Lemma nans_legal_arithmetic_only zs z : nans_legal zs z -> is_arithmetic z.
Proof.
  rewrite /nans_legal. case: (canonical_inputs zs) => //. exact: canonical_is_arithmetic.
Qed.

(** Inputs that are not [NaN]s do not affect the permitted results. **)
Lemma canonical_inputs_cons z zs :
  ~~ is_nan z -> canonical_inputs (z :: zs) = canonical_inputs zs.
Proof. by rewrite /canonical_inputs /= => /negbTE ->. Qed.

(** The deterministic choice of [numerics] is permitted. **)
Lemma nans_deterministic zs : nans_legal zs (nans zs).
Proof.
  rewrite /nans canonical_inputs_filter /nans_legal.
  case: (canonical_inputs zs).
  - by rewrite /unspec_canonical_nan /canonical_nan /is_canonical eqxx.
  - exact: unspec_arithmetic_nan_pl_canonical.
Qed.

Lemma nans_deterministic_nil z1 z2 :
  ~~ is_nan z1 -> ~~ is_nan z2 -> nans_legal [:: z1; z2] (nans [::]).
Proof.
  move=> N1 N2. rewrite /nans_legal canonical_inputs_cons // canonical_inputs_cons //.
  exact: (nans_deterministic [::]).
Qed.

(** ** The deterministic operators are permitted **)

Lemma legal_nan (nan : T -> T -> bool) (op : T -> T -> T) z1 z2 z :
  nan z1 z2 -> legal nan op z1 z2 z = nans_legal [:: z1; z2] z.
Proof. by rewrite /legal => ->. Qed.

(** Outside of the [NaN] cases the result is determined. **)
Lemma legal_exact (nan : T -> T -> bool) (op : T -> T -> T) z1 z2 z :
  ~~ nan z1 z2 -> legal nan op z1 z2 z -> z = op z1 z2.
Proof. rewrite /legal => /negbTE ->. by move/eqbE. Qed.

Lemma legal_self (nan : T -> T -> bool) (op : T -> T -> T) z1 z2 : ~~ nan z1 z2 -> legal nan op z1 z2 (op z1 z2).
Proof. rewrite /legal => /negbTE ->. exact/eqbE. Qed.

(** The deterministic operators share their [NaN] operand case. **)
Lemma nan_operands (nan : T -> T -> bool) (op : T -> T -> T) z1 z2 :
  (is_nan z1 || is_nan z2 -> nan z1 z2 /\ op z1 z2 = nans [:: z1; z2]) ->
  (~~ is_nan z1 -> ~~ is_nan z2 -> legal nan op z1 z2 (op z1 z2)) ->
  legal nan op z1 z2 (op z1 z2).
Proof.
  move=> H K. case N: (is_nan z1 || is_nan z2).
  - have [D ->] := H N. rewrite legal_nan //. exact: nans_deterministic.
  - move: N => /norP [N1 N2]. exact: K.
Qed.

Ltac deterministic :=
  apply: nan_operands;
  [ by rewrite /fadd_nan /fsub_nan /fmul_nan /fdiv_nan /fminmax_nan
      /fadd /fsub /fmul /fdiv /fmin /fmax => ->
  | rewrite /legal; case: ifP => [|_ _ _]; last exact/eqbE;
    rewrite /fadd_nan /fsub_nan /fmul_nan /fdiv_nan /fminmax_nan
      /fadd /fsub /fmul /fdiv /fmin /fmax ].

Lemma fadd_deterministic z1 z2 : fadd_legal z1 z2 (fadd z1 z2).
Proof.
  rewrite /fadd_legal. deterministic. move=> + N1 N2.
  rewrite (negbTE N1) (negbTE N2) /= => /and3P [-> -> ->] /=. exact: nans_deterministic_nil.
Qed.

Lemma fsub_deterministic z1 z2 : fsub_legal z1 z2 (fsub z1 z2).
Proof.
  rewrite /fsub_legal. deterministic. move=> + N1 N2.
  rewrite (negbTE N1) (negbTE N2) /= => /and3P [-> -> ->] /=. exact: nans_deterministic_nil.
Qed.

Lemma fmul_deterministic z1 z2 : fmul_legal z1 z2 (fmul z1 z2).
Proof.
  rewrite /fmul_legal. deterministic. move=> + N1 N2.
  rewrite (negbTE N1) (negbTE N2) /=. case: (is_infinity z1 && is_zero z2) => /=; first by move=> _; exact: nans_deterministic_nil.
  move=> ->. exact: nans_deterministic_nil.
Qed.

Lemma fdiv_deterministic z1 z2 : fdiv_legal z1 z2 (fdiv z1 z2).
Proof.
  rewrite /fdiv_legal. deterministic. move=> + N1 N2.
  rewrite (negbTE N1) (negbTE N2) /=. case: (is_infinity z1 && is_infinity z2) => /=; first by move=> _; exact: nans_deterministic_nil.
  rewrite andbC => ->. exact: nans_deterministic.
Qed.

Lemma fmin_deterministic z1 z2 : fmin_legal z1 z2 (fmin z1 z2).
Proof. rewrite /fmin_legal. deterministic. move=> + N1 N2. by rewrite (negbTE N1) (negbTE N2). Qed.

Lemma fmax_deterministic z1 z2 : fmax_legal z1 z2 (fmax z1 z2).
Proof. rewrite /fmax_legal. deterministic. move=> + N1 N2. by rewrite (negbTE N1) (negbTE N2). Qed.

Lemma binop_deterministic op z1 z2 z :
  app_binop_f Tmixin op z1 z2 = Some z -> binop_legal op z1 z2 z.
Proof.
  case: op => [] [<-] /=.
  - exact: fadd_deterministic.
  - exact: fsub_deterministic.
  - exact: fmul_deterministic.
  - exact: fdiv_deterministic.
  - exact: fmin_deterministic.
  - exact: fmax_deterministic.
  - exact/eqbE.
Qed.

(** Every permitted result agrees with the deterministic one, or both are [NaN]s. **)
Lemma legal_cases (nan : T -> T -> bool) (op : T -> T -> T) z1 z2 z :
  legal nan op z1 z2 (op z1 z2) -> legal nan op z1 z2 z ->
  z = op z1 z2 \/ is_nan z /\ is_nan (op z1 z2).
Proof.
  rewrite /legal. case: (nan z1 z2) => [D L|_ /eqbE]; last by left.
  right. split; [exact: nans_legal_is_nan L|exact: nans_legal_is_nan D].
Qed.

Lemma binop_legal_cases op z1 z2 z :
  binop_legal op z1 z2 z ->
  exists w, app_binop_f Tmixin op z1 z2 = Some w /\ (z = w \/ is_nan z /\ is_nan w).
Proof.
  case: op => /= L; (eexists; split; first reflexivity).
  - exact: legal_cases (fadd_deterministic z1 z2) L.
  - exact: legal_cases (fsub_deterministic z1 z2) L.
  - exact: legal_cases (fmul_deterministic z1 z2) L.
  - exact: legal_cases (fdiv_deterministic z1 z2) L.
  - exact: legal_cases (fmin_deterministic z1 z2) L.
  - exact: legal_cases (fmax_deterministic z1 z2) L.
  - left. exact/eqbE.
Qed.

End Make.

Module Float32 := Make Wasm_float.FloatSize32 Wasm_float.Float32.
Module Float64 := Make Wasm_float.FloatSize64 Wasm_float.Float64.

End Wasm_float_nan.

(** ** Values **)

(** [v] is a permitted result of [app_binop op v1 v2]. Integer operators,
  [copysign] and ill-typed operands keep their deterministic result. **)
Definition app_binop_legal (op : binop) (v1 v2 v : value_num) : Prop :=
  match op, v1, v2, v with
  | Binop_f fop, VAL_float32 c1, VAL_float32 c2, VAL_float32 c =>
      Wasm_float_nan.Float32.binop_legal fop c1 c2 c
  | Binop_f fop, VAL_float64 c1, VAL_float64 c2, VAL_float64 c =>
      Wasm_float_nan.Float64.binop_legal fop c1 c2 c
  | _, _, _, _ => app_binop op v1 v2 = Some v
  end.

Lemma app_binop_deterministic op v1 v2 v :
  app_binop op v1 v2 = Some v -> app_binop_legal op v1 v2 v.
Proof.
  case: op => [iop|fop]; first by case: v1; case: v2; case: v.
  case: v1 => [||c1|c1]; case: v2 => [||c2|c2] //=; case: v => [x|x|x|x] //=;
    try (by case: (app_binop_f _ _ _ _));
    case E: (app_binop_f _ _ _ _) => [w|] //= [<-].
  - exact: Wasm_float_nan.Float32.binop_deterministic.
  - exact: Wasm_float_nan.Float64.binop_deterministic.
Qed.
