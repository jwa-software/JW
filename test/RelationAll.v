(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Relation.All.

Definition relation_all_delivers
  : forall (A : Type) (R : A -> A -> Prop),
      Reflexive R -> Irreflexive R -> Symmetric R
      -> Antisymmetric R -> Transitive R -> Total R -> Trichotomous R
      -> Equivalence R -> Order.Partial.Strict R -> Order.Total.Strict R
      -> Order.Partial R -> Order.Total R -> ~ Falsum -> Verum
  := fun (A : Type) (R : A -> A -> Prop)
      (_ : Reflexive R) (_ : Irreflexive R) (_ : Symmetric R)
      (_ : Antisymmetric R) (_ : Transitive R) (_ : Total R) (_ : Trichotomous R)
      (_ : Equivalence R) (_ : Order.Partial.Strict R) (_ : Order.Total.Strict R)
      (_ : Order.Partial R) (_ : Order.Total R) (_ : ~ Falsum) . I.

Definition relation_all_delivers_well_founded
  : forall (A : Type) (R : A -> A -> Prop), WF R -> Verum
  := fun (A : Type) (R : A -> A -> Prop) (_ : WF R) . I.

Definition relation_all_delivers_accessibility
  : forall (A : Type) (R : A -> A -> Prop) (w : WF R) (x : A),
      Accessible R x
  := fun (A : Type) (R : A -> A -> Prop) (w : WF R) (x : A) .
      WF.accessibility x.

Definition relation_all_delivers_accessible_descend
  : forall (A : Type) (R : A -> A -> Prop) (x : A) (y : A),
      Accessible R x -> R y x -> Accessible R y
  := fun (A : Type) (R : A -> A -> Prop) (x : A) (y : A) . Accessible.descend.

Definition relation_all_delivers_well_founded_recursion
  : forall (A : Type) (R : A -> A -> Prop) (w : WF R) (x : A), Verum
  := fun (A : Type) (R : A -> A -> Prop) (w : WF R) .
      WF.recursion (fun (x : A) (_ : forall (y : A), R y x -> Verum) . I).

Definition relation_all_delivers_well_founded_induced_preservation
  : forall (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop),
      WF R -> WF (Induced R f)
  := fun (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop) .
      WF.induced.preservation R f.

Definition relation_all_delivers_induced_rules
  : forall (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop) (y : A) (x : A),
      (R (f y) (f x) -> Induced R f y x) /\ (Induced R f y x -> R (f y) (f x))
  := fun (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop) (y : A) (x : A) .
      conjoin Induced.introduction, Induced.elimination.

Definition relation_all_delivers_extensional
  : forall (A : Type) (R : A -> A -> Prop) (P : A -> Type) (step : Induction.Step R P),
      Induction.Step.Extensional step -> Verum
  := fun (A : Type) (R : A -> A -> Prop) (P : A -> Type) (step : Induction.Step R P)
      (_ : Induction.Step.Extensional step) . I.

Definition relation_all_delivers_accessible_recursion_independence
  : forall (A : Type) (R : A -> A -> Prop) (P : A -> Type) (step : Induction.Step R P),
      Induction.Step.Extensional step ->
      (forall (x : A) (a : Accessible R x) (b : Accessible R x),
        Accessible.recursion step x a = Accessible.recursion step x b)
  := fun (A : Type) (R : A -> A -> Prop) (P : A -> Type) (step : Induction.Step R P) .
      Accessible.recursion.independence.

Definition relation_all_delivers_well_founded_recursion_unfolding
  : forall (A : Type) (R : A -> A -> Prop) (P : A -> Type) (W : WF R)
      (step : Induction.Step R P),
      Induction.Step.Extensional step ->
      (forall (x : A),
        WF.recursion step x
        = step x (fun (y : A) (r : R y x) . WF.recursion step y))
  := fun (A : Type) (R : A -> A -> Prop) (P : A -> Type) (W : WF R)
      (step : Induction.Step R P) .
      WF.recursion.unfolding.

Definition relation_all_delivers_order_projections
  : forall (A : Type) (R : A -> A -> Prop) (t : Order.Total R) (x : A),
      R x x
  := fun (A : Type) (R : A -> A -> Prop) (t : Order.Total R) (x : A) .
      Reflexive.reflexivity x.

Definition relation_all_delivers_projections
  : forall (A : Type) (R : A -> A -> Prop) (e : Equivalence R) (x : A),
      R x x
  := fun (A : Type) (R : A -> A -> Prop) (e : Equivalence R) (x : A) .
      Reflexive.reflexivity x.

Definition relation_all_delivers_identity_instance
  : forall (A : Type) (x : A) (y : A), x = y -> y = x
  := fun (A : Type) (x : A) (y : A) . Symmetric.symmetry x y.

Definition relation_all_delivers_biconditional_instance
  : forall (P : Prop) (Q : Prop) (S : Prop),
      (P <-> Q) -> (Q <-> S) -> (P <-> S)
  := fun (P : Prop) (Q : Prop) (S : Prop) . Transitive.transitivity P Q S.

Definition relation_all_delivers_equivalence_reflexivity
  : forall (A : Type) (R : A -> A -> Prop) (e : Equivalence R) (x : A), R x x
  := fun (A : Type) (R : A -> A -> Prop) (e : Equivalence R) . Reflexive.reflexivity.

Definition relation_all_delivers_equivalence_symmetry
  : forall (A : Type) (R : A -> A -> Prop) (e : Equivalence R) (x : A) (y : A),
      R x y -> R y x
  := fun (A : Type) (R : A -> A -> Prop) (e : Equivalence R) . Symmetric.symmetry.

Definition relation_all_delivers_equivalence_transitivity
  : forall (A : Type) (R : A -> A -> Prop) (e : Equivalence R) (x : A) (y : A) (z : A),
      R x y -> R y z -> R x z
  := fun (A : Type) (R : A -> A -> Prop) (e : Equivalence R) . Transitive.transitivity.

Definition relation_all_delivers_closure
  : forall (A : Type) (R : A -> A -> Prop) (s : Order.Total.Strict R) (m : A) (n : A),
      (~ R m n <-> Closure.Reflexive R n m) /\ Order.Total (Closure.Reflexive R)
  := fun (A : Type) (R : A -> A -> Prop) (s : Order.Total.Strict R) (m : A) (n : A) .
      conjoin (Closure.Reflexive.negation m n), Closure_Reflexive_total_order.

Definition relation_all_delivers_induced_reflexivity
  : forall (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop),
      Reflexive R -> Reflexive (Induced R f)
  := fun (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop) .
      Induced.reflexivity R f.

Definition relation_all_delivers_induced_irreflexivity
  : forall (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop),
      Irreflexive R -> Irreflexive (Induced R f)
  := fun (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop) .
      Induced.irreflexivity R f.

Definition relation_all_delivers_induced_symmetry
  : forall (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop),
      Symmetric R -> Symmetric (Induced R f)
  := fun (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop) .
      Induced.symmetry R f.

Definition relation_all_delivers_induced_transitivity
  : forall (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop),
      Transitive R -> Transitive (Induced R f)
  := fun (A : Type) (B : Type) (f : A -> B) (R : B -> B -> Prop) .
      Induced.transitivity R f.
