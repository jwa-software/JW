(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.AbelianMonoid.
From JW Require Import Algebra.Monoid.
From JW Require Import Core.All.
From JW Require Import Core.Class.

Module Semiring. (* Semiring *)

Class T {A : Type}
        (add : A -> A -> A) (zero : A)
        (mul : A -> A -> A) (one  : A)
        : Prop :=
  { abelian_monoid
    :: AbelianMonoid add zero
  ; monoid
    :: Monoid mul one
  ; distributivity
    : forall (x : A) (y : A) (z : A),
      mul x (add y z) = add (mul x y) (mul x z)
    /\ mul (add y z) x = add (mul y x) (mul z x)
  ; annihilation
    : forall (x : A),
      mul zero x = zero /\ mul x zero = zero }.

Abbreviation Semiring := T.

(* expansion *)
Theorem expansion
  : forall {A : Type} {add : A -> A -> A} {zero : A} {mul : A -> A -> A} {one : A}
      {S : Semiring add zero mul one} (w : A) (x : A) (y : A) (z : A),
      mul (add w x) (add y z) = add (add (mul w y) (mul w z)) (add (mul x y) (mul x z)).
Proof.
  intros A add zero mul one S w x y z.
  match (distributivity (&add &y &z) &w &x) with | _ r end.
  match (distributivity &w &y &z) with | v _ end.
  match (distributivity &x &y &z) with | u _ end.
  leibniz &r, &v, &u in |- *.
  quod idem est.
Qed.

Module Homomorphism. (* Semiring.Homomorphism *)

(* [f] carries the sums, products and constants of one semiring to those of
 * another. As [Commutative] does, the class names the operations only and
 * holds no [Semiring] of either side.
 *)
Class T {A : Type} {B : Type}
        (add  : A -> A -> A) (zero  : A) (mul  : A -> A -> A) (one  : A)
        (add' : B -> B -> B) (zero' : B) (mul' : B -> B -> B) (one' : B)
        (f : A -> B)
        : Prop :=
  { additivity
    : (forall (x : A) (y : A), f (add x y) = add' (f x) (f y)) /\ f zero = zero'
  ; multiplicativity
    : (forall (x : A) (y : A), f (mul x y) = mul' (f x) (f y)) /\ f one = one' }.

Abbreviation Homomorphism := T.

(* identity *)
Theorem identity
  : forall {A : Type} {add : A -> A -> A} {zero : A} {mul : A -> A -> A} {one : A},
      Homomorphism add zero mul one add zero mul one (fun (x : A) . x).
Proof.
  intros A add zero mul one.
  divide et impera.
  - divide et impera.
    + intros x y.
      quod idem est.
    + quod idem est.
  - divide et impera.
    + intros x y.
      quod idem est.
    + quod idem est.
Qed.

(* composition *)
Theorem composition
  : forall {A : Type} {B : Type} {C : Type}
      {add   : A -> A -> A} {zero   : A} {mul   : A -> A -> A} {one   : A}
      {add'  : B -> B -> B} {zero'  : B} {mul'  : B -> B -> B} {one'  : B}
      {add'' : C -> C -> C} {zero'' : C} {mul'' : C -> C -> C} {one'' : C}
      {f : A -> B} {g : B -> C},
      Homomorphism add zero mul one add' zero' mul' one' f
      -> Homomorphism add' zero' mul' one' add'' zero'' mul'' one'' g
      -> Homomorphism add zero mul one add'' zero'' mul'' one'' (fun (x : A) . g (f x)).
Proof.
  intros A B C add zero mul one add' zero' mul' one' add'' zero'' mul'' one'' f g F G.
  match &F with | fa fm end.
  match &G with | ga gm end.
  match &fa with | fs fz end.
  match &fm with | fp fo end.
  match &ga with | gs gz end.
  match &gm with | gp go end.
  divide et impera.
  - divide et impera.
    + intros x y.
      leibniz (&fs &x &y), (&gs (&f &x) (&f &y)) in |- *.
      quod idem est.
    + leibniz &fz, &gz in |- *.
      quod idem est.
  - divide et impera.
    + intros x y.
      leibniz (&fp &x &y), (&gp (&f &x) (&f &y)) in |- *.
      quod idem est.
    + leibniz &fo, &go in |- *.
      quod idem est.
Qed.

End Homomorphism. (* Semiring.Homomorphism *)

Abbreviation Homomorphism := Homomorphism.T.

Module Positive. (* Semiring.Positive *)

(* A sum is [zero] only when both terms are, and a product only when a
 * factor is. A ring is never positive unless trivial: [add x (negate x)] is
 * [zero] for every [x].
 *)
Class T {A : Type}
        (add : A -> A -> A) (zero : A)
        (mul : A -> A -> A) (one  : A)
        : Prop :=
  { semiring
    :: Semiring add zero mul one
  ; conicality
    : forall (x : A) (y : A),
      add x y = zero -> x = zero /\ y = zero
  ; integrality
    : forall (x : A) (y : A),
      mul x y = zero -> x = zero \/ y = zero }.

Abbreviation Positive := T.

End Positive. (* Semiring.Positive *)

Abbreviation Positive := Positive.T.

End Semiring. (* Semiring *)

Abbreviation Semiring := Semiring.T.

(* A [::] field is an instance only where its module is imported;
 * these lines make each one an instance wherever this file is.
 *)
#[export] Existing Instance Semiring.abelian_monoid.
#[export] Existing Instance Semiring.monoid.
#[export] Existing Instance Semiring.Positive.semiring.
