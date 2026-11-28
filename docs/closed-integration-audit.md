# CLOSED integration: six core assertion deltas

## Scope and baseline

The comparison is against committed `abe4854c7ea6ed1bec66ecf87b748c7780e00edc`.
Its recorded core+multi-memory profile is 54,853/54,853; the combined tree is
54,847/54,853. These **six failed assertions remain failures**, not excluded
commands or successes. The original root/profile fixtures and strict stage
oracle are unchanged. This report does not depend on indexed-call validation.

The baseline source explains each difference:
[`instantiation_func.v` at abe4854, lines 195, 209–211](https://github.com/womeier/WasmCert-Coq/blob/abe4854c7ea6ed1bec66ecf87b748c7780e00edc/theories/instantiation_func.v#L195-L211)
checks all global, element and data initializers in `c'`, whose globals are
only `igs` (imported globals). In all six modules `igs = []`, so `global.get 0`
fails validation as unknown. No initializer execution is reached.
This is a source-path comparison plus the recorded committed-tree audit,
not a claim that a second historical executable was rebuilt.

The CLOSED integration deliberately checks globals sequentially, exposing
only already-initialized predecessors, then checks elem/data initializers with
all initialized globals. Its runtime evaluator follows the same order. The
six modules now **parse, validate and instantiate**; the old `assert_invalid`
expectation therefore fails at validation acceptance, not at decoding, a crash,
table allocation, or a wrong runtime result.

## Exact commands and binaries

Command numbers below are 1-based runner command numbers, not line numbers.
Data is the official multi-memory replacement; elem/global are unchanged root
files. The named second module in each pair adds only a custom name section.

| File/source line | Command | Exact expectation | Combined stage |
|---|---:|---|---|
| `proposals/multi-memory/data.wast:85` | 10 | `assert_invalid`, `"unknown global"` | validation succeeds |
| `proposals/multi-memory/data.wast:89` | 11 | same, named global | validation succeeds |
| `elem.wast:170` | 15 | `assert_invalid`, `"unknown global"` | validation succeeds |
| `elem.wast:174` | 16 | same, named global | validation succeeds |
| `global.wast:351` | 77 | `assert_invalid`, `"unknown global"` | validation succeeds |
| `global.wast:355` | 78 | same, named global | validation succeeds |

Minimal semantic shapes:

```wat
(module (memory 1) (global i32 (i32.const 0))
  (data (global.get 0) "a"))
(module (table 1 funcref) (global i32 (i32.const 0))
  (elem (global.get 0) $f) (func $f))
(module (global i32 (i32.const 0)) (global i32 (global.get 0)))
```

Exact bytes, in table order (the six assertions' actual module contents,
including name sections, rather than just equivalent encodings):

```text
0061736d0100000005030100010606017f0041000b0b07010023000b0161
0061736d0100000005030100010606017f0041000b0b07010023000b0161000b046e616d65070401000167
0061736d01000000010401600000030201000404017000010606017f0041000b0907010023000b01000a040102000b000b046e616d65010401000166
0061736d01000000010401600000030201000404017000010606017f0041000b0907010023000b01000a040102000b0011046e616d65010401000166070401000167
0061736d01000000060b027f0041000b7f0023000b
0061736d01000000060b027f0041000b7f0023000b000b046e616d65070401000167
```

All six exact binaries independently pass
`wasm-tools 1.263.0 validate --features=wasm3`.

## Pinned final rules, not an oracle workaround

At final-spec pin `04931610158e1ae1c69a3abf49e73984c0d4ddaf`,
[`2.4-validation.modules.spectec:146–189`](https://github.com/WebAssembly/spec/blob/04931610158e1ae1c69a3abf49e73984c0d4ddaf/specification/wasm-3.0/2.4-validation.modules.spectec#L146-L189):

- `Globals_ok/cons` checks the next global under `C ++ {GLOBALS gt_1}`.
- `Module_ok` checks data/elem under full `C`, containing the defined globals.
- Tables are checked under `C'`, **before** defined globals; that boundary is
  not broadened by these changes.

Reinstating the baseline imported-only restriction would reject valid final
Wasm 3 modules, not repair closed storage or initialization semantics.
The six assertions are retained and reported as version mismatches.

## Runtime and rejection controls

`tests/extended_const_visibility_binary.py` supplies 14 independent production
byte tests:

- All six exact modules parse, validate and instantiate.
- A data offset obtained from a defined immutable global is **3**, and the
  exported load at that address returns byte **97**.
- An element offset obtained from a defined immutable global is **1**, and
  indirect invocation from that slot returns **42**.
- A later global initialized from its immutable predecessor returns **7**.
- Mutable predecessors in all three positions are rejected at **validation**.
- Self and forward global initializer references are rejected at **validation**.

These controls observe actual state/value transfer rather than merely a
successful validator return. They pass 14/14 on the combined executable.
No new test changes an existing assertion, masks a rejection stage, or counts
a crash as a pass.

## Selective indexed-call integration

Published `9c7c772d93e9b27f86605eebb8bf99923afd6fcc` is reused by inspected
patch, not by a branch merge. Only its nullable indexed validator/typing,
operand/caller closure lemmas, interpreter safety, preservation, reflection
and executable tests are imported; existing combined codecs, optional locals,
tail covariance and explicit tables are retained.

The active merge parents remain `abe4854` and exact `3687537`. No additional
parent or uncommitted owner state is imported. The fifth minimal probe now
validates and null-traps (2/2); the other four remain 0/2 each. The new exact
runtime regression count is 106/106 on this branch, not the owner's different
120-case suite. Full final-tail audit improves to 54/176 (16/51 direct,
21/72 indirect, 17/53 reference), with every binary command retained.
