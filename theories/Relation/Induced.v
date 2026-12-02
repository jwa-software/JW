(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Relation.Irreflexive.
From JW Require Import Relation.Reflexive.
From JW Require Import Relation.Symmetric.
From JW Require Import Relation.Transitive.

Module Induced. (* Induced *)

(* [y] is below [x] under [Induced R f] exactly when [f y] is below [f x]
 * under [R].
 *)
(* [forall {A : Type} {B : Type}, (B -> B -> Prop) -> (A -> B) -> A -> A -> Prop] *)
Definition T :=
  fun {A : Type} {B : Type}
    (R : B -> B -> Prop) (f : A -> B) (y : A) (x : A) .
    (R (f y) (f x)).

Abbreviation Induced := T.

(* Induced.introduction *)
Theorem introduction
  : forall {A : Type} {B : Type} {R : B -> B -> Prop} {f : A -> B} {y : A} {x : A},
      R (f y) (f x) -> Induced R f y x.
Proof.
  intros A B R f y x h.
  ipso h.
Qed.

(* Induced.elimination *)
Theorem elimination
  : forall {A : Type} {B : Type} {R : B -> B -> Prop} {f : A -> B} {y : A} {x : A},
      Induced R f y x -> R (f y) (f x).
Proof.
  intros A B R f y x h.
  ipso h.
Qed.

(* Each property below passes from [R] to [Induced R f], since a law of
 * [Induced R f] at [x] and [y] is the law of [R] at [f x] and [f y].
 * Antisymmetry does not pass unless [f] is injective. They are theorems
 * rather than instances, as [WF.induced] is.
 *)

(* Induced.reflexivity *)
Theorem reflexivity
  : forall {A : Type} {B : Type} (R : B -> B -> Prop) (f : A -> B),
      Reflexive R -> Reflexive (Induced R f).
Proof.
  intros A B R f P.
  ipso {| Reflexive.reflexivity := fun (x : A) . Reflexive.reflexivity (f x) |}.
Qed.

(* Induced.irreflexivity *)
Theorem irreflexivity
  : forall {A : Type} {B : Type} (R : B -> B -> Prop) (f : A -> B),
      Irreflexive R -> Irreflexive (Induced R f).
Proof.
  intros A B R f P.
  ipso {| Irreflexive.irreflexivity := fun (x : A) . Irreflexive.irreflexivity (f x) |}.
Qed.

(* Induced.symmetry *)
Theorem symmetry
  : forall {A : Type} {B : Type} (R : B -> B -> Prop) (f : A -> B),
      Symmetric R -> Symmetric (Induced R f).
Proof.
  intros A B R f P.
  ipso {| Symmetric.symmetry :=
            fun (x : A) (y : A) (h : Induced R f x y) .
              Symmetric.symmetry (f x) (f y) (Induced.elimination h) |}.
Qed.

(* Induced.transitivity *)
Theorem transitivity
  : forall {A : Type} {B : Type} (R : B -> B -> Prop) (f : A -> B),
      Transitive R -> Transitive (Induced R f).
Proof.
  intros A B R f P.
  ipso {| Transitive.transitivity :=
            fun (x : A) (y : A) (z : A) (h : Induced R f x y) (k : Induced R f y z) .
              Transitive.transitivity (f x) (f y) (f z)
                (Induced.elimination h) (Induced.elimination k) |}.
Qed.

End Induced. (* Induced *)

(* The module holds the definition, this gives back the short spelling, as
 * every type in the tree is written.
 *)
Abbreviation Induced := Induced.T.
