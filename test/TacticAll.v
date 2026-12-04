(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Tactic.All.

Theorem tactic_all_delivers
  : forall (A : Prop) (B : Prop) (_ : (fun (X : Prop) => X) A) (_ : B), A.
Proof.
  intros A B a b.
  rm &b.
  simpl in &a.
  mv &a c.
  lemma d : &A.
  {
    ipso &c.
  }
  extro &d.
  intro d.
  let proof e := &d.
  ipso &e.
Qed.
