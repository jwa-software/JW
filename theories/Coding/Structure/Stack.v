(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Types.Collection.List.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Former.Product.

Module Stack. (* Stack *)

(* [Stack] is the name programs give [List] when only its head is reached:
 * [push] puts an element there, [top] reads it and [pop] takes it off. Each
 * name below is an abbreviation of that list operation, so a law of the one
 * is a law of the other.
 *)
Abbreviation T := List.T.

Abbreviation Stack := T.

Abbreviation empty := List.Nil.

Abbreviation push := List.Cons.

Abbreviation top := List.head.

Abbreviation pop := List.pop.

Local Open Scope jw_product_scope.

Module pushing. (* pushing *)

(* pushing.retrieval *)
Theorem retrieval : forall {A : Type} (a : A) (s : Stack A), top (push a s) = Some a.
Proof.
  intros A a s.
  simpl in |- *.
  quod idem est.
Qed.

End pushing. (* pushing *)

Module popping. (* popping *)

Module inversion. (* popping.inversion *)

(* popping.inversion.pushing *)
Theorem pushing : forall {A : Type} (a : A) (s : Stack A), pop (push a s) = Some (a, s).
Proof.
  intros A a s.
  simpl in |- *.
  quod idem est.
Qed.

End inversion. (* popping.inversion *)

End popping. (* popping *)

End Stack. (* Stack *)

Abbreviation Stack := Stack.T.
