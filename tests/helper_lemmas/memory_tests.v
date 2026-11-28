From Wasm Require Import operations memory_operations_properties.
From Stdlib Require Import List NArith.BinNat Lia.

Section Memory.
Context `{memory : BlockUpdateMemory}.

(** Exercise the previously missing ordering: the write precedes the read. *)
Example store_below_read m m' addr bs width read_addr read_width :
  store m addr 0%N bs width = Some m' ->
  (addr + N.of_nat width <= read_addr)%N ->
  load m' read_addr 0%N read_width = load m read_addr 0%N read_width.
Proof.
  intros Hw Hdisj. eapply store_load_disjoint; first exact Hw.
  right. lia.
Qed.

Example arbitrary_growth m m' addr off width :
  mem_grow m 3 = Some m' ->
  (addr + off + width <= mem_length m)%N ->
  load m' addr off width = load m addr off width.
Proof. apply mem_grow_load. Qed.
End Memory.
