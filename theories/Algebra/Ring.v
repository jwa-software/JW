(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.Group.
From JW Require Import Algebra.Idempotent.
From JW Require Import Algebra.Monoid.
From JW Require Import Core.All.

Module Ring. (* Ring *)

Module Semi. (* Ring.Semi *)

Class T {A : Type}
        (add : A -> A -> A) (zero : A)
        (mul : A -> A -> A) (one  : A)
        : Prop :=
  { abelian_monoid
    :: Monoid.Abelian add zero
  ; monoid
    :: Monoid mul one
  ; distributivity
    : forall (x : A) (y : A) (z : A),
      mul x (add y z) = add (mul x y) (mul x z)
    /\ mul (add y z) x = add (mul y x) (mul z x)
  ; annihilation
    : forall (x : A),
      mul zero x = zero /\ mul x zero = zero }.

Abbreviation Semi := T.

(* expansion *)
Theorem expansion
  : forall {A : Type} {add : A -> A -> A} {zero : A} {mul : A -> A -> A} {one : A}
      {S : Semi add zero mul one} (w : A) (x : A) (y : A) (z : A),
      mul (add w x) (add y z) = add (add (mul w y) (mul w z)) (add (mul x y) (mul x z)).
Proof.
  intros A add zero mul one S w x y z.
  match (distributivity (&add &y &z) &w &x) with | _ r end.
  match (distributivity &w &y &z) with | v _ end.
  match (distributivity &x &y &z) with | u _ end.
  leibniz &r, &v, &u in |- *.
  quod idem est.
Qed.

Module Homomorphism. (* Ring.Semi.Homomorphism *)

(* [f] carries the sums, products and constants of one semiring to those of
 * another. As [Commutative] does, the class names the operations only and
 * holds no [Ring.Semi] of either side.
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

End Homomorphism. (* Ring.Semi.Homomorphism *)

Abbreviation Homomorphism := Homomorphism.T.

Module Positive. (* Ring.Semi.Positive *)

(* A sum is [zero] only when both terms are, and a product only when a
 * factor is. A ring is never positive unless trivial: [add x (negate x)] is
 * [zero] for every [x].
 *)
Class T {A : Type}
        (add : A -> A -> A) (zero : A)
        (mul : A -> A -> A) (one  : A)
        : Prop :=
  { semiring
    :: Semi add zero mul one
  ; conicality
    : forall (x : A) (y : A),
      add x y = zero -> x = zero /\ y = zero
  ; integrality
    : forall (x : A) (y : A),
      mul x y = zero -> x = zero \/ y = zero }.

Abbreviation Positive := T.

End Positive. (* Ring.Semi.Positive *)

Abbreviation Positive := Positive.T.

Module Idempotent. (* Ring.Semi.Idempotent *)

(* A semiring whose sum is idempotent, [add x x = x]: [min] and [+], [max]
 * and [*], [or] and [and] on [Bool]. It is never a ring unless trivial: an
 * inverse [y] of [x] under [add] gives [x = add x (add x y) = add x y = zero].
 *)
Class T {A : Type}
        (add : A -> A -> A) (zero : A)
        (mul : A -> A -> A) (one  : A)
        : Prop :=
  { semiring
    :: Semi add zero mul one
  ; idempotent
    :: Idempotent add }.

Abbreviation Idempotent := T.

End Idempotent. (* Ring.Semi.Idempotent *)

Abbreviation Idempotent := Idempotent.T.

End Semi. (* Ring.Semi *)

Abbreviation Semi := Semi.T.

Class T {A : Type}
        (add : A -> A -> A) (zero : A) (negate : A -> A)
        (mul : A -> A -> A) (one : A)
        : Prop :=
  { abelian_group
    :: Group.Abelian add zero negate
  ; monoid
    :: Monoid mul one
  ; distributivity
    : forall (x : A) (y : A) (z : A),
      mul x (add y z) = add (mul x y) (mul x z)
    /\ mul (add y z) x = add (mul y x) (mul z x) }.

Abbreviation Ring := T.

(* The field of [Ring.Semi], so that every ring is an instance of it:
 * [mul zero x] is [mul (add zero zero) x], twice itself, and the only
 * value that is twice itself in a group is its identity.
 *)
(* annihilation *)
Theorem annihilation
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A),
      mul zero x = zero /\ mul x zero = zero.
Proof.
  intros A add zero negate mul one R x.
  match (Monoid.identity (op := &add) &zero) with | z _ end.
  match (distributivity &x &zero &zero) with | l r end.
  leibniz &z in l.
  leibniz &z in r.
  divide et impera.
  - ipso (Monoid.identity.criterion.idempotence (Identity.symmetry &r)).
  - ipso (Monoid.identity.criterion.idempotence (Identity.symmetry &l)).
Qed.

(* [x] is [mul one x], which is [mul zero x], which is [zero]. *)
(* triviality *)
Theorem triviality
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A),
      one = zero -> x = zero.
Proof.
  intros A add zero negate mul one R x h.
  match (Monoid.identity (op := &mul) &x) with | l _ end.
  leibniz <- &l, &h in |- *.
  match (annihilation &x) with | a _ end.
  ipso &a.
Qed.

Module multiplication. (* multiplication *)

Module left. (* multiplication.left *)

(* [add (mul x y) (mul (negate x) y)] is [mul zero y], so the second
 * summand is the inverse of the first.
 *)
(* multiplication.left.negation *)
Theorem negation
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A) (y : A),
      mul (negate x) y = negate (mul x y).
Proof.
  intros A add zero negate mul one R x y.
  lemma sum : &add (&mul &x &y) (&mul (&negate &x) &y) = &zero.
  {
    match (distributivity &y &x (&negate &x)) with | _ d end.
    match (Group.inverse (op := &add) &x) with | _ i end.
    match (annihilation &y) with | a _ end.
    leibniz <- &d, &i, &a in |- *.
    quod idem est.
  }
  ipso (Group.inversion.uniqueness.right &sum).
Qed.

End left. (* multiplication.left *)

Module right. (* multiplication.right *)

(* multiplication.right.negation *)
Theorem negation
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A) (y : A),
      mul x (negate y) = negate (mul x y).
Proof.
  intros A add zero negate mul one R x y.
  lemma sum : &add (&mul &x &y) (&mul &x (&negate &y)) = &zero.
  {
    match (distributivity &x &y (&negate &y)) with | d _ end.
    match (Group.inverse (op := &add) &y) with | _ i end.
    match (annihilation &x) with | _ a end.
    leibniz <- &d, &i, &a in |- *.
    quod idem est.
  }
  ipso (Group.inversion.uniqueness.right &sum).
Qed.

End right. (* multiplication.right *)

Module distributivity. (* multiplication.distributivity *)

Module over. (* multiplication.distributivity.over *)

(* Both sides in one law, as [distributivity] has them: each side needs the
 * negation law of the other.
 *)
(* multiplication.distributivity.over.difference *)
Theorem difference
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one}
      (x : A) (y : A) (z : A),
      mul x (add y (negate z)) = add (mul x y) (negate (mul x z))
      /\ mul (add y (negate z)) x = add (mul y x) (negate (mul z x)).
Proof.
  intros A add zero negate mul one R x y z.
  match (distributivity &x &y (&negate &z)) with | l r end.
  divide et impera.
  - leibniz &l, (multiplication.right.negation &x &z) in |- *.
    quod idem est.
  - leibniz &r, (multiplication.left.negation &z &x) in |- *.
    quod idem est.
Qed.

End over. (* multiplication.distributivity.over *)

End distributivity. (* multiplication.distributivity *)

Module negation. (* multiplication.negation *)

(* multiplication.negation.double *)
Theorem double
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A) (y : A),
      mul (negate x) (negate y) = mul x y.
Proof.
  intros A add zero negate mul one R x y.
  leibniz
    (multiplication.left.negation &x (&negate &y)),
    (multiplication.right.negation &x &y),
    (Group.inversion.involution (op := &add) (&mul &x &y))
    in |- *.
  quod idem est.
Qed.

(* multiplication.negation.identity *)
Theorem identity
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one},
      mul (negate one) (negate one) = one.
Proof.
  intros A add zero negate mul one R.
  leibniz (multiplication.negation.double &one &one) in |- *.
  match (Monoid.identity (op := &mul) &one) with | l _ end.
  ipso &l.
Qed.

End negation. (* multiplication.negation *)

End multiplication. (* multiplication *)

Module negation. (* negation *)

Module specification. (* negation.specification *)

(* negation.specification.left *)
Theorem left
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A),
      negate x = mul (negate one) x.
Proof.
  intros A add zero negate mul one R x.
  leibniz (multiplication.left.negation &one &x) in |- *.
  match (Monoid.identity (op := &mul) &x) with | l _ end.
  leibniz &l in |- *.
  quod idem est.
Qed.

(* negation.specification.right *)
Theorem right
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A),
      negate x = mul x (negate one).
Proof.
  intros A add zero negate mul one R x.
  leibniz (multiplication.right.negation &x &one) in |- *.
  match (Monoid.identity (op := &mul) &x) with | _ r end.
  leibniz &r in |- *.
  quod idem est.
Qed.

End specification. (* negation.specification *)

End negation. (* negation *)

End Ring. (* Ring *)

Abbreviation Ring := Ring.T.

#[export] Existing Instance Ring.Semi.abelian_monoid.
#[export] Existing Instance Ring.Semi.monoid.
#[export] Existing Instance Ring.Semi.Positive.semiring.
#[export] Existing Instance Ring.Semi.Idempotent.semiring.
#[export] Existing Instance Ring.Semi.Idempotent.idempotent.
#[export] Existing Instance Ring.abelian_group.
#[export] Existing Instance Ring.monoid.

Instance Ring_semiring
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A},
      Ring add zero negate mul one -> Ring.Semi add zero mul one :=
  fun {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
    {mul : A -> A -> A} {one : A} (R : Ring add zero negate mul one) .
    ({| Ring.Semi.abelian_monoid := AbelianGroup_abelian_monoid Ring.abelian_group
      ; Ring.Semi.monoid         := Ring.monoid
      ; Ring.Semi.distributivity := Ring.distributivity
      ; Ring.Semi.annihilation   := Ring.annihilation |}).
