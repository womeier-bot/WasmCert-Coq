# Unreleased: nondeterministic NaN results

## New Features
- `reduce_simple_with`, `reduce_with`, `reduce_tuple_with` and `reduce_trans_with` take a `binop_policy` specifying which results `rs_binop_success` permits. The default instance is `app_binop_det`. The failure rule `rs_binop_failure` still requires `app_binop op v1 v2 = None`.
- `reduce_simple` and `reduce` are notations for the deterministic instance `app_binop_det` (`app_binop op v1 v2 = Some v`); `reduce_tuple` and `reduce_trans` keep their definitions. Existing statements, proofs, the interpreter and extraction are unchanged.
- `numerics_nan`: the results that the specification permits for the NaNs of the scalar float operators add, sub, mul, div, min and max (`Wasm_float_nan`, `app_binop_legal`), with proofs that the deterministic results are permitted, that permitted NaNs are arithmetic, and that every permitted NaN of either sign is admitted. Unit tests on bit patterns are in `numerics_nan_tests`.
- `opsem_nan`: monotonicity of the semantics in the permitted results, the semantics `reduce_legal` (and its `simple`, `tuple`, `trans` variants) with all permitted NaN results, and the embedding of `reduce` and of any policy contained in `app_binop_legal`. The legal policy preserves which binary operations trap for fixed inputs. Later instructions can observe the chosen bits and take different branches.

## Limitations
- Unary operators (including `sqrt` and rounding), conversions and SIMD keep their deterministic NaN results.
- The metatheory (type preservation, progress, interpreter soundness) is stated for the deterministic instance.

## Policy-generic metatheory
- `binop_policy_typed R` (results typed like the first operand) and `binop_policy_fn R` (a function computing `R` that fails exactly where `app_binop` fails), with deterministic instances `app_binop_det_typed` and `app_binop_det_fn` as class defaults.
- The reduction lemmas of `contexts` (`ctx_reduce`, `reduce_ctx`, `reduce_focus*`), type preservation (`t_preservation`, `store_extension_reduce`, …), the context interpreter (`run_one_step_ctx`, whose binary operator case computes `policy_fn`) and `t_progress_interp_ctx` hold for every such policy. Implicit arguments default to the deterministic instances, so existing statements and callers are unchanged except explicit `@` applications.
