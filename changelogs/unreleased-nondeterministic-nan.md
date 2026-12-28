# Unreleased: nondeterministic NaN results

## New Features
- `reduce_simple_with`, `reduce_with`, `reduce_tuple_with` and `reduce_trans_with` take a `binop_policy` specifying which results `rs_binop_success` permits. The default instance is `app_binop_det`. The failure rule `rs_binop_failure` still requires `app_binop op v1 v2 = None`.
- `reduce_simple` and `reduce` are notations for the deterministic instance `app_binop_det` (`app_binop op v1 v2 = Some v`); `reduce_tuple` and `reduce_trans` keep their definitions. Existing statements, proofs, the interpreter and extraction are unchanged.
- `numerics_nan`: the results that the specification permits for the NaNs of the scalar float operators add, sub, mul, div, min and max (`Wasm_float_nan`, `app_binop_legal`), with proofs that the deterministic results are permitted, that permitted NaNs are arithmetic, and that every permitted NaN of either sign is admitted. Unit tests on bit patterns are in `numerics_nan_tests`.
- `opsem_nan`: monotonicity of the semantics in the permitted results, the semantics `reduce_legal` (and its `simple`, `tuple`, `trans` variants) with all permitted NaN results, and the embedding of `reduce` and of any policy contained in `app_binop_legal`. The legal policy preserves which binary operations trap for fixed inputs. Later instructions can observe the chosen bits and take different branches.

## Limitations
- Unary operators (including `sqrt` and rounding), conversions and SIMD keep their deterministic NaN results.
- The metatheory (type preservation, progress, interpreter soundness) is stated for the deterministic instance.
