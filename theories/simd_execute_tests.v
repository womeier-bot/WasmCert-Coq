From Stdlib Require Import List ZArith.
From Wasm Require Import simd_execute.
Import ListNotations SIMD_ops.Lane.
Local Open Scope Z_scope.

Example i32x4_add_wrap :
  lanes 4 (app_vbinop_str (174%N, []) (pack 4 [4294967295; 2; 2147483647; 0])
                                      (pack 4 [1; 3; 1; 7])) =
  [0; 5; 2147483648; 7].
Proof. vm_compute. reflexivity. Qed.

Example i16x8_q15_round_and_saturate :
  lanes 2 (app_vbinop_str (130%N, []) (pack 2 (repeat (-32768) 8))
                                      (pack 2 [-32768; 1; -2; 3; 4; 5; 6; 7])) =
  [32767; 65535; 2; 65533; 65532; 65531; 65530; 65529].
Proof. vm_compute. reflexivity. Qed.

Example i8x16_narrow_unsigned :
  lanes 1 (app_vbinop_str (102%N, []) (pack 2 [-1; 0; 1; 255; 256; 32767; -32768; -2])
                                      (pack 2 (repeat 42 8))) =
  [0; 0; 1; 255; 255; 255; 0; 0; 42; 42; 42; 42; 42; 42; 42; 42].
Proof. vm_compute. reflexivity. Qed.

Example i64x2_arithmetic_shift_modulo :
  lanes 8 (app_vshiftop_str 204%N (pack 8 [-4; 6]) (pack 4 [65])) =
  [0xfffffffffffffffe; 3].
Proof. vm_compute. reflexivity. Qed.

Example i32x4_bitmask :
  app_vtestop_str 164%N (pack 4 [-1; 0; 1; -2]) = pack 4 [9].
Proof. vm_compute. reflexivity. Qed.

Example v128_bitselect :
  lanes 4 (app_vternop_str 82%N (pack 4 [255; 0; 1; 2]) (pack 4 [0; 255; 2; 1])
                            (pack 4 [15; 15; 0; -1])) = [15; 240; 2; 2].
Proof. vm_compute. reflexivity. Qed.

Example f32x4_nearest_ties :
  lanes 4 (app_vunop_str 106%N (pack 4 [0xbf000000; 0x3fc00000; 0x40200000; 0x7f800001])) =
  [0x80000000; 0x40000000; 0x40000000; 0x7fc00000].
Proof. vm_compute. reflexivity. Qed.

Example f64x2_min_zero_nan :
  lanes 8 (app_vbinop_str (244%N, []) (pack 8 [0; 0x7ff0000000000001])
                                      (pack 8 [0x8000000000000000; 0])) =
  [0x8000000000000000; 0x7ff8000000000000].
Proof. vm_compute. reflexivity. Qed.

Example f64x2_pmin_zero_nan :
  lanes 8 (app_vbinop_str (246%N, []) (pack 8 [0; 0x7ff0000000000001])
                                      (pack 8 [0x8000000000000000; 0])) =
  [0; 0x7ff0000000000001].
Proof. vm_compute. reflexivity. Qed.

Example i32x4_trunc_sat_f64x2_s_zero :
  lanes 4 (app_vunop_str 252%N (pack 8 [0x7ff0000000000000; 0xfff0000000000000])) =
  [0x7fffffff; 0x80000000; 0; 0].
Proof. vm_compute. reflexivity. Qed.
