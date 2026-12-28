(** Unit tests for [numerics_nan], on raw IEEE bit patterns **)

From Wasm Require Import numerics operations.
From Wasm Require Import numerics_nan.
From compcert Require Integers Floats.
From mathcomp Require Import ssreflect ssrbool.
From Stdlib Require Import ZArith.
Open Scope Z_scope.

Module F32 := Wasm_float_nan.Float32.
Module F64 := Wasm_float_nan.Float64.

Definition b32 (z : Z) : f32 := Floats.Float32.of_bits (Integers.Int.repr z).
Definition b64 (z : Z) : f64 := Floats.Float.of_bits (Integers.Int64.repr z).

(** f32 patterns: positive and negative canonical [NaN]s, a quiet
  non-canonical [NaN], two signaling [NaN]s and some numbers. **)
Definition c32 := b32 0x7fc00000.
Definition nc32 := b32 0xffc00000.
Definition q32 := b32 0x7fc00001.
Definition qmax32 := b32 0xffffffff.
Definition s32 := b32 0x7f800001.
Definition s32' := b32 0x7fa00000.
Definition z32 := b32 0.
Definition nz32 := b32 0x80000000.
Definition one32 := b32 0x3f800000.
Definition mone32 := b32 0xbf800000.
Definition two32 := b32 0x40000000.
Definition three32 := b32 0x40400000.
Definition inf32 := b32 0x7f800000.
Definition ninf32 := b32 0xff800000.

(** Invalid operations without [NaN] operands: canonical [NaN]s of either sign only. **)
Lemma f32_div_zero_zero :
  [&& F32.fdiv_legal z32 z32 c32, F32.fdiv_legal z32 z32 nc32,
      ~~ F32.fdiv_legal z32 z32 q32, ~~ F32.fdiv_legal z32 z32 s32,
      ~~ F32.fdiv_legal z32 z32 z32 & ~~ F32.fdiv_legal z32 z32 inf32].
Proof. by vm_compute. Qed.

Lemma f32_invalid :
  [&& F32.fsub_legal inf32 inf32 nc32, ~~ F32.fsub_legal inf32 inf32 q32,
      F32.fadd_legal inf32 ninf32 c32, ~~ F32.fadd_legal inf32 ninf32 qmax32,
      F32.fmul_legal z32 ninf32 nc32, F32.fmul_legal inf32 nz32 c32,
      ~~ F32.fmul_legal inf32 z32 s32, F32.fdiv_legal inf32 ninf32 c32
    & ~~ F32.fdiv_legal inf32 inf32 q32].
Proof. by vm_compute. Qed.

(** A signaling operand permits any arithmetic [NaN], but never a signaling one. **)
Lemma f32_signaling_operand :
  [&& F32.fadd_legal s32 one32 q32, F32.fadd_legal s32 one32 c32,
      F32.fadd_legal one32 s32 nc32, F32.fmul_legal s32 one32 qmax32,
      ~~ F32.fadd_legal s32 one32 s32, ~~ F32.fadd_legal s32 one32 s32'
    & ~~ F32.fsub_legal one32 s32' s32'].
Proof. by vm_compute. Qed.

(** Canonical operands permit only canonical [NaN]s; one non-canonical
  operand among canonical ones permits every arithmetic [NaN]. **)
Lemma f32_canonical_operands :
  [&& F32.fadd_legal c32 one32 nc32, ~~ F32.fadd_legal c32 one32 q32,
      F32.fdiv_legal nc32 c32 c32, ~~ F32.fdiv_legal nc32 c32 qmax32,
      F32.fmul_legal c32 q32 qmax32, F32.fmul_legal q32 c32 nc32
    & ~~ F32.fmul_legal q32 c32 s32].
Proof. by vm_compute. Qed.

(** Other results are exact, including signed zeros and infinities. **)
Lemma f32_exact :
  [&& F32.fadd_legal one32 two32 three32, ~~ F32.fadd_legal one32 two32 c32,
      F32.fadd_legal nz32 nz32 nz32, ~~ F32.fadd_legal nz32 nz32 z32,
      F32.fadd_legal z32 nz32 z32, ~~ F32.fadd_legal z32 nz32 nz32,
      F32.fmul_legal mone32 z32 nz32, ~~ F32.fmul_legal mone32 z32 z32,
      F32.fdiv_legal one32 z32 inf32, F32.fdiv_legal mone32 z32 ninf32,
      ~~ F32.fdiv_legal one32 z32 c32 & F32.fsub_legal inf32 one32 inf32].
Proof. by vm_compute. Qed.

Lemma f32_minmax :
  [&& F32.fmin_legal s32 one32 c32, ~~ F32.fmin_legal s32 one32 one32,
      F32.fmin_legal z32 nz32 nz32, ~~ F32.fmin_legal z32 nz32 z32,
      F32.fmax_legal z32 nz32 z32 & ~~ F32.fmax_legal c32 c32 q32].
Proof. by vm_compute. Qed.

(** [copysign] keeps its operand's payload exactly. **)
Lemma f32_copysign :
  [&& F32.binop_legal BOF_copysign s32 mone32 (b32 0xff800001)
    & ~~ F32.binop_legal BOF_copysign s32 mone32 nc32].
Proof. by vm_compute. Qed.

(** f64 patterns. **)
Definition c64 := b64 0x7ff8000000000000.
Definition nc64 := b64 0xfff8000000000000.
Definition q64 := b64 0x7ff8000000000001.
Definition s64 := b64 0x7ff0000000000001.
Definition s64' := b64 0x7ff4000000000000.
Definition z64 := b64 0.
Definition nz64 := b64 0x8000000000000000.
Definition one64 := b64 0x3ff0000000000000.
Definition two64 := b64 0x4000000000000000.
Definition three64 := b64 0x4008000000000000.
Definition inf64 := b64 0x7ff0000000000000.
Definition ninf64 := b64 0xfff0000000000000.

Lemma f64_cases :
  [&& F64.fdiv_legal z64 z64 c64, F64.fdiv_legal z64 z64 nc64,
      ~~ F64.fdiv_legal z64 z64 q64, ~~ F64.fdiv_legal z64 z64 s64,
      F64.fsub_legal inf64 inf64 nc64, F64.fmul_legal inf64 nz64 c64,
      F64.fadd_legal s64 one64 q64, ~~ F64.fadd_legal s64 one64 s64,
      ~~ F64.fadd_legal s64' one64 s64', F64.fadd_legal c64 one64 nc64,
      ~~ F64.fadd_legal c64 one64 q64, F64.fmul_legal c64 q64 q64,
      F64.fadd_legal one64 two64 three64, ~~ F64.fadd_legal one64 two64 c64,
      F64.fadd_legal nz64 nz64 nz64, ~~ F64.fadd_legal nz64 nz64 z64
    & F64.fdiv_legal one64 z64 inf64].
Proof. by vm_compute. Qed.

(** On values: types must match, and integer operators stay deterministic. **)
Lemma values :
  app_binop_legal (Binop_f BOF_div) (VAL_float32 z32) (VAL_float32 z32) (VAL_float32 nc32) /\
  ~ app_binop_legal (Binop_f BOF_div) (VAL_float32 z32) (VAL_float32 z32) (VAL_float64 nc64) /\
  app_binop_legal (Binop_f BOF_sub) (VAL_float64 inf64) (VAL_float64 inf64) (VAL_float64 c64).
Proof. vm_compute. split; [reflexivity|split; [|reflexivity]]. by discriminate. Qed.

(** The deterministic instance is one member of each set. **)
Lemma deterministic_div :
  F32.fdiv_legal z32 z32 (Wasm_float.Float32.fdiv z32 z32).
Proof. exact: F32.fdiv_deterministic. Qed.
