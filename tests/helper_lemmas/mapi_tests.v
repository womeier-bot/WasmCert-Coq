From Wasm Require Import list_extra.
From Stdlib Require Import List.
Import ListNotations.

Example mapi_indices :
  mapi (fun i x => Nat.add i x) [10; 20; 30] = [10; 21; 32].
Proof. reflexivity. Qed.

Example mapi_lookup_missing :
  nth_error (mapi (fun i x => Nat.add i x) [10; 20; 30]) 3 = None.
Proof. rewrite nth_error_mapi. reflexivity. Qed.
