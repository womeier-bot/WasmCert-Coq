From Wasm Require Import operations store_operations_properties.
From Stdlib Require Import NArith.BinNat.

Section Aliasing.
Context `{memory : BlockUpdateMemory} `{hfc : host_function_class}.

(** Distinct source indices may alias; the update is visible through both. *)
Example global_update_alias s s' inst read_inst i j addr v :
  lookup_N inst.(inst_globals) i = Some addr ->
  lookup_N read_inst.(inst_globals) j = Some addr ->
  supdate_glob s inst i v = Some s' ->
  sglob_val s' read_inst j = Some v.
Proof.
  intros Hi Hj H.
  unfold supdate_glob, sglob_ind in H. rewrite Hi in H.
  unfold sglob_val, sglob, sglob_ind. rewrite Hj.
  exact (supdate_glob_s_get_same H).
Qed.
End Aliasing.
