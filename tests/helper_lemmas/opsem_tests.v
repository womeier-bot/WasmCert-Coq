From Wasm Require Import opsem opsem_properties.
From Stdlib Require Import List.
Import ListNotations.

Section Contexts.
Context `{ho : host}.

Example arbitrary_frame_arity hs hs' s s' f f' outer es es' :
  reduce_trans (hs, s, f, es) (hs', s', f', es') ->
  reduce_trans (hs, s, outer, [AI_frame 7 f es])
    (hs', s', outer, [AI_frame 7 f' es']).
Proof. apply reduce_trans_frame. Qed.

Example arbitrary_label_arity hs hs' s s' f f' es es' cont :
  reduce_trans (hs, s, f, es) (hs', s', f', es') ->
  reduce_trans (hs, s, f, [AI_label 7 cont es])
    (hs', s', f', [AI_label 7 cont es']).
Proof. apply reduce_trans_label_arity. Qed.
End Contexts.
