From Stdlib Require Import String List ZArith.
From compcert Require Floats common.Memdata.
From Wasm Require Import datatypes numerics simd.
Import ListNotations.

Module SIMD_ops.
Module Lane.
Local Open Scope Z_scope.

(* Widths are in bytes. Lane 0 starts at byte 0. Keep intermediates in Z;
   encoding takes the low bytes, wrapping each result independently. *)
Definition lanes w v :=
  let bs := decode_v128 v in
  map (fun i => Memdata.decode_int (firstn w (skipn (i*w) bs)))
      (seq 0 (16 / w)).
Definition pack w xs := encode_v128 (flat_map (Memdata.encode_int w) xs).
Definition zip (f : Z -> Z -> Z) xs ys :=
  map (fun xy => f (fst xy) (snd xy)) (combine xs ys).
Definition binary w f a b := pack w (zip f (lanes w a) (lanes w b)).
Definition unary w f v := pack w (map f (lanes w v)).
Definition bits w := 8 * Z.of_nat w.
Definition signed w x := if Z.testbit x (bits w - 1) then x - 2^bits w else x.
Definition read w (s : bool) := if s then signed w else @id Z.
Definition sat w (s : bool) x :=
  let limit := 2^(bits w - 1) in
  if s then Z.max (-limit) (Z.min (limit-1) x)
  else Z.max 0 (Z.min (2*limit-1) x).
Definition saturating w s f := binary w (fun x y =>
  sat w s (f (read w s x) (read w s y))).
Definition mask (p : bool) : Z := if p then -1 else 0.
Definition compare_lanes w s f := binary w (fun x y =>
  mask (f (read w s x) (read w s y))).
Definition average x y := (x+y+1)/2.
Definition q15mulr x y := sat 2 true ((signed 2 x * signed 2 y + 16384)/32768).
Definition popcnt8 x := fold_right (fun i n => if Z.testbit x (Z.of_nat i)
  then n+1 else n) 0 (seq 0 8).

(* Even unsigned narrowing reads signed wide inputs. *)
Definition narrow w s a b :=
  let wide := (2*w)%nat in
  pack w (map (fun x => sat w s (signed wide x)) (lanes wide a ++ lanes wide b)).
Definition half w s (high : bool) v :=
  let n := (8/w)%nat in
  let xs := lanes w v in
  map (read w s) (if high then skipn n xs else firstn n xs).
Definition extend w s h v := pack (2*w) (half w s h v).
Definition extmul w s h a b := pack (2*w) (zip Z.mul (half w s h a) (half w s h b)).
Fixpoint pairs (xs : list Z) :=
  match xs with
  | x :: y :: rest => (x+y) :: pairs rest
  | _ => []
  end.
Definition extadd w s v := pack (2*w) (pairs (map (read w s) (lanes w v))).
Definition dot a b := pack 4 (pairs (zip (fun x y => signed 2 x * signed 2 y)
                                        (lanes 2 a) (lanes 2 b))).
Definition lookup xs i := nth (Z.to_nat i) xs 0.
Definition shuffle args a b :=
  let xs := lanes 1 a ++ lanes 1 b in
  pack 1 (map (fun i => if N.ltb i 32 then lookup xs (Z.of_N i) else 0) args).
Definition swizzle a b := pack 1 (map (lookup (lanes 1 a)) (lanes 1 b)).
Definition andnot x y := Z.land x (Z.lnot y).
Definition select_bits a b c :=
  let x := Memdata.decode_int (decode_v128 a) in
  let y := Memdata.decode_int (decode_v128 b) in
  let m := Memdata.decode_int (decode_v128 c) in
  pack 16 [Z.lor (Z.land x m) (andnot y m)].

Definition shift w s f a b :=
  let k := Memdata.decode_int (decode_v128 b) mod bits w in
  unary w (fun x => f (read w s x) k) a.
Definition truth (p : bool) : Z := if p then 1 else 0.
Definition nonzero x := negb (Z.eqb x 0).
Definition all_true w a := truth (forallb nonzero (lanes w a)).
Definition bitmask w a := fold_right (fun x acc =>
  truth (Z.testbit x (bits w-1)) + 2*acc) 0 (lanes w a).

(* Use scalar arithmetic, choosing positive canonical NaNs when the scalar
   result leaves payload/sign unspecified. Sign operations and pseudo-min/max
   operate on the original bits, including signaling NaN payloads. *)
Definition f32_of x := Floats.Float32.of_bits (Integers.Int.repr x).
Definition f64_of x := Floats.Float.of_bits (Integers.Int64.repr x).
Definition bits32 x := if Wasm_float.Float32.is_nan x then 0x7fc00000
  else Integers.Int.unsigned (Floats.Float32.to_bits x).
Definition bits64 x := if Wasm_float.Float64.is_nan x then 0x7ff8000000000000
  else Integers.Int64.unsigned (Floats.Float.to_bits x).
Definition un32 f := unary 4 (fun x => bits32 (f (f32_of x))).
Definition un64 f := unary 8 (fun x => bits64 (f (f64_of x))).
Definition bin32 f := binary 4 (fun x y => bits32 (f (f32_of x) (f32_of y))).
Definition bin64 f := binary 8 (fun x y => bits64 (f (f64_of x) (f64_of y))).
Definition cmp32 f := binary 4 (fun x y => mask (f (f32_of x) (f32_of y))).
Definition cmp64 f := binary 8 (fun x y => mask (f (f64_of x) (f64_of y))).
Definition pseudo32 (f : f32 -> f32 -> bool) :=
  binary 4 (fun x y => if f (f32_of x) (f32_of y) then y else x).
Definition pseudo64 (f : f64 -> f64 -> bool) :=
  binary 8 (fun x y => if f (f64_of x) (f64_of y) then y else x).
Definition convert_low f a := pack 8 (map f (firstn 2 (lanes 4 a))).
Definition convert_zero f a := pack 4 (map f (lanes 8 a) ++ [0; 0]).
Definition trunc32 f x := Wasm_int.Int32.unsigned (f (f32_of x)).
Definition trunc64 f x := Wasm_int.Int32.unsigned (f (f64_of x)).
Definition convert32 f x := bits32 (f (Wasm_int.Int32.repr x)).
Definition convert64 f x := bits64 (f (Wasm_int.Int32.repr x)).

End Lane.
Import Lane Wasm_float.
Local Open Scope N_scope.

(* Dispatch on the subopcode following 0xfd. Only the indicated family of
   opcodes is emitted by the parser; defaults totalize the raw N interface. *)
Definition app_vunop_str (op : vunop) : string -> string :=
  match op with
  | 77 => unary 16 Z.lnot
  | 94 => convert_zero (fun x => bits32 (wasm_demote (f64_of x)))
  | 95 => convert_low (fun x => bits64 (wasm_promote (f32_of x)))
  | 96 => unary 1 (fun x => Z.abs (signed 1 x))
  | 97 => unary 1 Z.opp
  | 98 => unary 1 popcnt8
  | 103 => un32 (float_ceil f32m)
  | 104 => un32 (float_floor f32m)
  | 105 => un32 (float_trunc f32m)
  | 106 => un32 (float_nearest f32m)
  | 116 => un64 (float_ceil f64m)
  | 117 => un64 (float_floor f64m)
  | 122 => un64 (float_trunc f64m)
  | 124 => extadd 1 true
  | 125 => extadd 1 false
  | 126 => extadd 2 true
  | 127 => extadd 2 false
  | 128 => unary 2 (fun x => Z.abs (signed 2 x))
  | 129 => unary 2 Z.opp
  | 135 => extend 1 true false
  | 136 => extend 1 true true
  | 137 => extend 1 false false
  | 138 => extend 1 false true
  | 148 => un64 (float_nearest f64m)
  | 160 => unary 4 (fun x => Z.abs (signed 4 x))
  | 161 => unary 4 Z.opp
  | 167 => extend 2 true false
  | 168 => extend 2 true true
  | 169 => extend 2 false false
  | 170 => extend 2 false true
  | 192 => unary 8 (fun x => Z.abs (signed 8 x))
  | 193 => unary 8 Z.opp
  | 199 => extend 4 true false
  | 200 => extend 4 true true
  | 201 => extend 4 false false
  | 202 => extend 4 false true
  | 224 => unary 4 (fun x => Z.clearbit x 31)
  | 225 => unary 4 (Z.lxor (2^31)%Z)
  | 227 => un32 (float_sqrt f32m)
  | 236 => unary 8 (fun x => Z.clearbit x 63)
  | 237 => unary 8 (Z.lxor (2^63)%Z)
  | 239 => un64 (float_sqrt f64m)
  | 248 => unary 4 (trunc32 (float_si32_trunc_sat f32m))
  | 249 => unary 4 (trunc32 (float_ui32_trunc_sat f32m))
  | 250 => unary 4 (convert32 (float_convert_si32 f32m))
  | 251 => unary 4 (convert32 (float_convert_ui32 f32m))
  | 252 => convert_zero (trunc64 (float_si32_trunc_sat f64m))
  | 253 => convert_zero (trunc64 (float_ui32_trunc_sat f64m))
  | 254 => convert_low (convert64 (float_convert_si32 f64m))
  | 255 => convert_low (convert64 (float_convert_ui32 f64m))
  | _ => @id string
  end.

Definition app_vbinop_str (op : vbinop) : string -> string -> string :=
  match fst op with
  | 13 => shuffle (snd op)
  | 14 => swizzle
  | 35 => compare_lanes 1 false Z.eqb
  | 36 => compare_lanes 1 false (fun x y => negb (Z.eqb x y))
  | 37 => compare_lanes 1 true Z.ltb
  | 38 => compare_lanes 1 false Z.ltb
  | 39 => compare_lanes 1 true Z.gtb
  | 40 => compare_lanes 1 false Z.gtb
  | 41 => compare_lanes 1 true Z.leb
  | 42 => compare_lanes 1 false Z.leb
  | 43 => compare_lanes 1 true Z.geb
  | 44 => compare_lanes 1 false Z.geb
  | 45 => compare_lanes 2 false Z.eqb
  | 46 => compare_lanes 2 false (fun x y => negb (Z.eqb x y))
  | 47 => compare_lanes 2 true Z.ltb
  | 48 => compare_lanes 2 false Z.ltb
  | 49 => compare_lanes 2 true Z.gtb
  | 50 => compare_lanes 2 false Z.gtb
  | 51 => compare_lanes 2 true Z.leb
  | 52 => compare_lanes 2 false Z.leb
  | 53 => compare_lanes 2 true Z.geb
  | 54 => compare_lanes 2 false Z.geb
  | 55 => compare_lanes 4 false Z.eqb
  | 56 => compare_lanes 4 false (fun x y => negb (Z.eqb x y))
  | 57 => compare_lanes 4 true Z.ltb
  | 58 => compare_lanes 4 false Z.ltb
  | 59 => compare_lanes 4 true Z.gtb
  | 60 => compare_lanes 4 false Z.gtb
  | 61 => compare_lanes 4 true Z.leb
  | 62 => compare_lanes 4 false Z.leb
  | 63 => compare_lanes 4 true Z.geb
  | 64 => compare_lanes 4 false Z.geb
  | 65 => cmp32 (float_eq f32m)
  | 66 => cmp32 (float_ne f32m)
  | 67 => cmp32 (float_lt f32m)
  | 68 => cmp32 (float_gt f32m)
  | 69 => cmp32 (float_le f32m)
  | 70 => cmp32 (float_ge f32m)
  | 71 => cmp64 (float_eq f64m)
  | 72 => cmp64 (float_ne f64m)
  | 73 => cmp64 (float_lt f64m)
  | 74 => cmp64 (float_gt f64m)
  | 75 => cmp64 (float_le f64m)
  | 76 => cmp64 (float_ge f64m)
  | 78 => binary 1 Z.land
  | 79 => binary 1 andnot
  | 80 => binary 1 Z.lor
  | 81 => binary 1 Z.lxor
  | 101 => narrow 1 true
  | 102 => narrow 1 false
  | 110 => binary 1 Z.add
  | 111 => saturating 1 true Z.add
  | 112 => saturating 1 false Z.add
  | 113 => binary 1 Z.sub
  | 114 => saturating 1 true Z.sub
  | 115 => saturating 1 false Z.sub
  | 118 => saturating 1 true Z.min
  | 119 => saturating 1 false Z.min
  | 120 => saturating 1 true Z.max
  | 121 => saturating 1 false Z.max
  | 123 => binary 1 average
  | 130 => binary 2 q15mulr
  | 133 => narrow 2 true
  | 134 => narrow 2 false
  | 142 => binary 2 Z.add
  | 143 => saturating 2 true Z.add
  | 144 => saturating 2 false Z.add
  | 145 => binary 2 Z.sub
  | 146 => saturating 2 true Z.sub
  | 147 => saturating 2 false Z.sub
  | 149 => binary 2 Z.mul
  | 150 => saturating 2 true Z.min
  | 151 => saturating 2 false Z.min
  | 152 => saturating 2 true Z.max
  | 153 => saturating 2 false Z.max
  | 155 => binary 2 average
  | 156 => extmul 1 true false
  | 157 => extmul 1 true true
  | 158 => extmul 1 false false
  | 159 => extmul 1 false true
  | 174 => binary 4 Z.add
  | 177 => binary 4 Z.sub
  | 181 => binary 4 Z.mul
  | 182 => saturating 4 true Z.min
  | 183 => saturating 4 false Z.min
  | 184 => saturating 4 true Z.max
  | 185 => saturating 4 false Z.max
  | 186 => dot
  | 188 => extmul 2 true false
  | 189 => extmul 2 true true
  | 190 => extmul 2 false false
  | 191 => extmul 2 false true
  | 206 => binary 8 Z.add
  | 209 => binary 8 Z.sub
  | 213 => binary 8 Z.mul
  | 214 => compare_lanes 8 false Z.eqb
  | 215 => compare_lanes 8 false (fun x y => negb (Z.eqb x y))
  | 216 => compare_lanes 8 true Z.ltb
  | 217 => compare_lanes 8 true Z.gtb
  | 218 => compare_lanes 8 true Z.leb
  | 219 => compare_lanes 8 true Z.geb
  | 220 => extmul 4 true false
  | 221 => extmul 4 true true
  | 222 => extmul 4 false false
  | 223 => extmul 4 false true
  | 228 => bin32 (float_add f32m)
  | 229 => bin32 (float_sub f32m)
  | 230 => bin32 (float_mul f32m)
  | 231 => bin32 (float_div f32m)
  | 232 => bin32 (float_min f32m)
  | 233 => bin32 (float_max f32m)
  | 234 => pseudo32 (float_gt f32m)
  | 235 => pseudo32 (float_lt f32m)
  | 240 => bin64 (float_add f64m)
  | 241 => bin64 (float_sub f64m)
  | 242 => bin64 (float_mul f64m)
  | 243 => bin64 (float_div f64m)
  | 244 => bin64 (float_min f64m)
  | 245 => bin64 (float_max f64m)
  | 246 => pseudo64 (float_gt f64m)
  | 247 => pseudo64 (float_lt f64m)
  | _ => fun a _ => a
  end.

Definition app_vternop_str (op : vternop) : string -> string -> string -> string :=
  match op with
  | 82 => select_bits
  | _ => fun a _ _ => a
  end.

Definition app_vtestop_str (op : vtestop) (a : string) :=
  pack 4 [match op with
          | 83 => truth (existsb nonzero (lanes 1 a))
          | 99 => all_true 1 a
          | 100 => bitmask 1 a
          | 131 => all_true 2 a
          | 132 => bitmask 2 a
          | 163 => all_true 4 a
          | 164 => bitmask 4 a
          | 195 => all_true 8 a
          | 196 => bitmask 8 a
          | _ => 0%Z
          end].

Definition app_vshiftop_str (op : vshiftop) : string -> string -> string :=
  match op with
  | 107 => shift 1 false Z.shiftl
  | 108 => shift 1 true Z.shiftr
  | 109 => shift 1 false Z.shiftr
  | 139 => shift 2 false Z.shiftl
  | 140 => shift 2 true Z.shiftr
  | 141 => shift 2 false Z.shiftr
  | 171 => shift 4 false Z.shiftl
  | 172 => shift 4 true Z.shiftr
  | 173 => shift 4 false Z.shiftr
  | 203 => shift 8 false Z.shiftl
  | 204 => shift 8 true Z.shiftr
  | 205 => shift 8 false Z.shiftr
  | _ => fun a _ => a
  end.
End SIMD_ops.
Module Export simd_ops_export := SIMD_ops.
