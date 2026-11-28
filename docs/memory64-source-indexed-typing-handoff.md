# Remaining source indexed-reference contract

The closed-runtime bridge is published in `58b6a5d`. Its full build, forced
tests and safety/codec kernel checks passed. The separate strict handoff result
was **8 passes and 11 failures**. Representative positive fixtures decode
successfully and fail source validation before linking/instantiation; dependent
invokes then fail. The diagnostic formatter's fallback is not a parser result.

## Selective exact typed port

The follow-up selectively ports verified code from exact typed commit
`8c4269df627534987c31527af6b786b035b8a912`, not its unverified worktree:

- `tc_func_type_indices` preserves declared module-local function type slots.
- `instance_function_index_view` checks the actual function identity against
  the canonical expected declaration selected through instance names.
- Allocation, imported functions, store extension, context closing and
  relimiting preserve that invariant, without changing memory/table widths.
- Positive canonical `call_ref` and `return_call_ref` regressions and explicit
  source-slot retention checks exercise the extracted implementation.

Those positive calls require exact ancestor `9c7c772`'s indexed-call checker,
reflection, canonical-operand preservation and progress proofs. The bridge
baseline deliberately rejected source call instructions. These minimal
dependencies are being ported too; removing the positive tests is not a fix.
The follow-up is not publishable until default forced tests pass again.
Tail-call safety also retains the exact pin's explicit closed-result covariance
premise for `AI_return_invoke`; equality-only administrative typing cannot
justify a source tail call with covariant results.

`function_reference_principal_properties.v` adds these concrete proof contracts:

- `reference_function_declared_principal`: an actual function address has the
  non-null closed reference type selected by its preserved declaration slot.
- `reference_function_source_expected_closing`: that source reference closes
  through the executing instance's canonical names.
- `reference_function_source_principal`: the corresponding precise source
  `ref.func` result is accepted under the actual executing frame.
- `source_function_reference_matches_abstract`: indexed-to-`func` widening is
  justified by the declaration's canonical **function expansion**, with an
  explicit nullability implication.

## Exact missing checker/reflection contract

The next source-layer change must connect those facts to the production
checker, rather than change runtime identity handling again:

1. `BI_ref_func x` must obtain its precise non-null indexed result from
   `lookup_N C.(tc_func_type_indices) x`, retaining agreement with the declared
   source function context.
2. Source operand/stack matching must be **contextual**. Given checked source
   identities for `C.(tc_types)` in canonical `registry`/`names`, successful
   matching must imply closed operand subtyping after interpreting both sides
   in those same names. Checker reflection and `source_structural_entry` must
   transport that contract.
3. Handle indexed-to-abstract matching and canonical declaration aliases.
   The present context-free `instr_subtyping` and same-heap
   `reference_type_match` cannot justify these cases. Unconditionally treating
   arbitrary `HT_type` indices as `HT_func` would be unsound.
4. Keep immutable global expected-type covariance distinct from invariant
   **table declarations**. A non-null function value may still fit a nullable
   table element type through value matching.

Do not compare source indices across modules or substitute source indices for
runtime IDs. Do not import the typed worktree's red `extended_const` proof,
weaken the strict fixtures, or change text, relaxed SIMD or resource policy.
Any follow-up commit requires its own full exact-tree build, forced tests and
kernel checks; the separately failing feature handoff must remain disclosed.
