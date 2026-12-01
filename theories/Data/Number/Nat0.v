(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.AbelianMonoid.
From JW Require Import Algebra.Cancellative.
From JW Require Import Algebra.Commutative.
From JW Require Import Algebra.Monoid.
From JW Require Import Algebra.Semigroup.
From JW Require Import Algebra.Semiring.
From JW Require Import Core.All.
From JW Require Import Data.Base.Bool.
From JW Require Import Data.Base.Comparison.
From JW Require Import Data.Comparable.
From JW Require Import Data.Discernible.
From JW Require Import Data.Number.Nat.
From JW Require Import Data.Number.Numeral.
From JW Require Import Data.Option.
From JW Require Import Data.Product.
From JW Require Import Dialect.ExFalso.
From JW Require Import Dialect.Simpl.
From JW Require Import Relation.Accessible.
From JW Require Import Relation.Antisymmetric.
From JW Require Import Relation.Descent.
From JW Require Import Relation.Order.PartialOrder.
From JW Require Import Relation.Reflexive.
From JW Require Import Relation.Transitive.
From JW Require Import Relation.WellFounded.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Tactics.Witness.

Local Unset Elimination Schemes.

Module Nat0. (* Nat0 *)

(* [Positive] wraps a [Nat], so an operation here reduces to the [Nat] one
 * plus the [Zero] cases.
 *)
Inductive T : Type :=
  | Zero     : T
  | Positive : Nat -> T.

Abbreviation Nat0 := T.

(* Short spellings for this module only: [Local] keeps them out of every
 * file that imports this one. [+ p] is a prefix, apart from the infix [+].
 *)
Local Notation "0" := Zero (only parsing).
Local Notation "+ p" := (Positive p)
  (at level 35, right associativity, only parsing).

(* [Nat0 -> Nat0 -> Nat0] *)
Definition add := fun (m : Nat0) (n : Nat0) .
  match m with
  | 0   => n
  | + p =>
      match n with
      | 0   => + p
      | + q => + (p + q)%n
      end
  end.

(* [Nat0 -> Nat0 -> Nat0] *)
Definition mul := fun (m : Nat0) (n : Nat0) .
  match m with
  | 0   => 0
  | + p =>
      match n with
      | 0   => 0
      | + q => + (p * q)%n
      end
  end.

Notation "m + n" := (add m n) (only parsing)
  : jw_nat0_scope.
Notation "m * n" := (mul m n) (only parsing)
  : jw_nat0_scope.

Local Open Scope jw_nat0_scope.

(* [Nat0 -> Nat0] *)
Definition inc := fun (n : Nat0) .
  match n with
  | 0   => + Nat.One
  | + p => + (Nat.inc p)
  end.

Notation "++ n" := (inc n) (only parsing)
  : jw_nat0_scope.

(* [Nat0 -> Nat0 -> Nat0] *)
Definition power := fun (m : Nat0) (n : Nat0) .
  match n with
  | 0   => + Nat.One
  | + q =>
      match m with
      | 0   => 0
      | + p => + (p ^ q)%n
      end
  end.

Notation "m ^ n" := (power m n) (only parsing)
  : jw_nat0_scope.

(* [Nat0 -> Nat0 -> Prop] *)
Definition LessThan := fun (m : Nat0) (n : Nat0) .
  forsome (k : Nat), m + (+ k) = n.

Notation "m < n" := (LessThan m n) (only parsing)
  : jw_nat0_scope.

(* [Nat0 -> Nat0 -> Prop] *)
Definition LessOrEqual := fun (m : Nat0) (n : Nat0) .
  m = n \/ m < n.

Notation "m <= n" := (LessOrEqual m n) (only parsing)
  : jw_nat0_scope.

(* The reversed spellings name no new relation: [m > n] is [n < m] with the
 * arguments the other way round, so no law is stated for them.
 *)
Notation "m > n" := (LessThan n m) (only parsing)
  : jw_nat0_scope.
Notation "m >= n" := (LessOrEqual n m) (only parsing)
  : jw_nat0_scope.

Notation "'(<)'" := LessThan (only parsing)
  : jw_nat0_scope.
Notation "'(<=)'" := LessOrEqual (only parsing)
  : jw_nat0_scope.

(* [Nat0 -> Nat0 -> Comparison] *)
Definition compare := fun (m : Nat0) (n : Nat0) .
  match m with
  | 0 =>
      match n with
      | 0   => Comparison.Eq
      | + _ => Comparison.Lt
      end
  | + p =>
      match n with
      | 0   => Comparison.Gt
      | + q => Nat.compare p q
      end
  end.

(* [Nat0 -> Nat0 -> Bool] *)
Abbreviation eq := (Comparable.eq compare).

(* [Nat0 -> Nat0 -> Bool] *)
Abbreviation le := (Comparable.le compare).

(* [Nat0 -> Nat0 -> Bool] *)
Abbreviation lt := (Comparable.lt compare).

(* [Nat0 -> Nat0 -> Bool] *)
Abbreviation ge := (Comparable.ge compare).

(* [Nat0 -> Nat0 -> Bool] *)
Abbreviation gt := (Comparable.gt compare).

(* [Nat0 -> Nat0 -> Nat0] *)
Abbreviation min := (Comparable.min compare).

(* [Nat0 -> Nat0 -> Nat0] *)
Abbreviation max := (Comparable.max compare).

(* [Nat0 -> Nat0 -> Bool] *)
Abbreviation equivalent := Discernible.equivalent.

(* [Nat0 -> Nat0 -> Bool] *)
Abbreviation discern := Discernible.discern.

(* [Nat0 -> Nat0 -> Nat0] *)
Definition saturating_sub := fun (m : Nat0) (n : Nat0) .
  match m with
  | 0   => 0
  | + p =>
      match n with
      | 0   => + p
      | + q =>
          match Nat.sub p q with
          | None   => 0
          | Some k => + k
          end
      end
  end.

(* [Nat0 -> Nat0 -> Option Nat0] *)
Definition sub := fun (m : Nat0) (n : Nat0) .
  match le n m with
  | true  => Some (saturating_sub m n)
  | false => None
  end.

Module convert. (* convert *)

Module into. (* convert.into *)

(* The conversion down to [Nat], which has no zero: [None] at [0]. *)
(* [Nat0 -> Option Nat] *)
Definition nat := fun (n : Nat0) .
  match n with
  | 0   => None
  | + p => Some p
  end.

(* [n] as a literal, in decimal. *)
(* [Nat0 -> Numeral.Unsigned] *)
Definition numeral := fun (n : Nat0) .
  match n with
  | 0   => Numeral.Unsigned.Decimal (Numeral.Decimal.Digits.Zero Numeral.Decimal.Digits.End)
  | + p => Nat.convert.into.numeral p
  end.

End into. (* convert.into *)

Module from. (* convert.from *)

(* The number a literal spells, in decimal or hexadecimal: what [Nat] reads,
 * and [0] where it reads none.
 *)
(* [Numeral.Unsigned -> Nat0] *)
Definition numeral := fun (u : Numeral.Unsigned) .
  match Nat.convert.from.numeral u with
  | Some p => + p
  | None   => 0
  end.

End from. (* convert.from *)

End convert. (* convert *)

(* Euclidean division of a positive by a positive, by walking the dividend
 * down: each step adds one to the remainder, and the quotient goes up when
 * the remainder reaches the divisor. The divisor is a [Nat], so it is never
 * zero. The result is the pair of quotient and remainder.
 *)
Local Open Scope jw_product_scope.

Module div. (* div *)

(* [Nat -> Nat -> Product Nat0 Nat0] *)
(* div.nat *)
Fixpoint nat (dividend : Nat) (divisor : Nat) : Product Nat0 Nat0 :=
  match dividend with
  | Nat.One =>
      match divisor with
      | Nat.One         => ((+ Nat.One), 0)
      | Nat.Successor _ => (0, (+ Nat.One))
      end
  | Nat.Successor dividend' =>
      match nat dividend' divisor with
      | (quotient, remainder) =>
          match eq (++ remainder) (+ divisor) with
          | true  => ((++ quotient), 0)
          | false => (quotient, (++ remainder))
          end
      end
  end.

End div. (* div *)

(* Zero is the one dividend [div.nat] cannot take, and it is handled here so
 * that [divide] and [modulo] are projections and nothing else.
 *)
(* [Nat0 -> Nat -> Product Nat0 Nat0] *)
Definition div := fun (n : Nat0) (divisor : Nat) .
  match n with
  | 0          => (0, 0)
  | + dividend => div.nat dividend divisor
  end.

(* [Nat0 -> Nat -> Nat0] *)
Definition divide := fun (n : Nat0) (divisor : Nat) . pi_1 (div n divisor).

(* [Nat0 -> Nat -> Nat0] *)
Definition modulo := fun (n : Nat0) (divisor : Nat) . pi_2 (div n divisor).

(* The levels are reserved in [Core.Notations]; only the meanings belong here.
 * Both are always written in parentheses, so the dot that ends the token is
 * never next to the one that ends a command or separates a binder.
 *)
Notation "m /. n" := (divide m n) (only parsing)
  : jw_nat0_scope.
Notation "m %. n" := (modulo m n) (only parsing)
  : jw_nat0_scope.

Local Close Scope jw_product_scope.

(* [d] divides [n] when some multiple of [d] is [n]. It is a partial order:
 * reflexive with [Positive Nat.One], transitive by multiplying the witnesses,
 * antisymmetric since [Nat.One] is the only unit.
 *)
(* [Nat0 -> Nat0 -> Prop] *)
Definition Divides := fun (d : Nat0) (n : Nat0) .
  forsome (k : Nat0), d * k = n.

(* [Nat0 -> Prop] *)
Definition Even := fun (n : Nat0) . Divides (+ (Nat.Successor Nat.One)) n.

(* [Nat0 -> Prop] *)
Definition Odd := fun (n : Nat0) .
  forsome (k : Nat0), (+ Nat.One) + ((+ (Nat.Successor Nat.One)) * k) = n.

(* [divides d n] decides [Divides d n]: zero divides zero alone, and a
 * positive [d] divides [n] when it leaves no remainder.
 *)
(* [Nat0 -> Nat0 -> Bool] *)
Definition divides := fun (d : Nat0) (n : Nat0) .
  match d with
  | 0   => eq n 0
  | + p => eq (n %. p) 0
  end.

(* [Nat0 -> Bool] *)
Definition is_even := fun (n : Nat0) . divides (+ (Nat.Successor Nat.One)) n.

(* [Nat0 -> Bool] *)
Definition is_odd := fun (n : Nat0) . eq (n %. (Nat.Successor Nat.One)) (+ Nat.One).

(* Euclid's algorithm with fuel, so that it is structural and evaluates: each
 * call strips a [Successor]. From [gcd] the second argument never exceeds the
 * fuel, so at fuel [One] it is [+ One], and [+ q] is the right answer there.
 *)
(* [Nat -> Nat0 -> Nat0 -> Nat0] *)
Fixpoint gcd_with_fuel (fuel : Nat) (a : Nat0) (b : Nat0) : Nat0 :=
  match b with
  | 0   => a
  | + q =>
      match fuel with
      | Nat.One          => + q
      | Nat.Successor f' => gcd_with_fuel f' (+ q) (a %. q)
      end
  end.

(* Greatest Common Divisor, [b]'s own magnitude serving as the fuel. *)
(* [Nat0 -> Nat0 -> Nat0] *)
Definition gcd := fun (a : Nat0) (b : Nat0) .
  match b with
  | 0   => a
  | + q => gcd_with_fuel q a (+ q)
  end.

(* [a] and [b] share no divisor but one. *)
(* [Nat0 -> Nat0 -> Prop] *)
Definition Coprime := fun (a : Nat0) (b : Nat0) . gcd a b = + Nat.One.

(* [Nat0 -> Nat0 -> Bool] *)
Definition coprime := fun (a : Nat0) (b : Nat0) . eq (gcd a b) (+ Nat.One).

(* [p] is above one and divisible by one and itself alone. *)
(* [Nat0 -> Prop] *)
Definition Prime := fun (p : Nat0) .
  (+ Nat.One) < p /\ forall (d : Nat0), Divides d p -> d = + Nat.One \/ d = p.

(* Trial division: whether one of the divisors [2] to [d + 1] divides [n]. *)
(* [Nat0 -> Nat -> Bool] *)
Fixpoint trial (n : Nat0) (d : Nat) : Bool :=
  match d with
  | Nat.One          => divides (+ (Nat.Successor Nat.One)) n
  | Nat.Successor d' => Bool.or (divides (+ (Nat.Successor d)) n) (trial n d')
  end.

(* [d + 2] is prime when none of [2] to [d + 1] divides it. *)
(* [Nat0 -> Bool] *)
Definition is_prime := fun (n : Nat0) .
  match n with
  | 0                                   => false
  | + Nat.One                           => false
  | + (Nat.Successor Nat.One)           => true
  | + (Nat.Successor (Nat.Successor d)) => Bool.negate (trial n d)
  end.

(* [n] has a divisor strictly between one and itself, which it names. *)
(* [Nat0 -> Prop] *)
Definition Composite := fun (n : Nat0) .
  forsome (d : Nat0), (+ Nat.One) < d /\ d < n /\ Divides d n.

(* [Nat0 -> Bool] *)
Definition is_composite := fun (n : Nat0) .
  match n with
  | 0                                   => false
  | + Nat.One                           => false
  | + (Nat.Successor Nat.One)           => false
  | + (Nat.Successor (Nat.Successor d)) => trial n d
  end.

(* The pair of Fibonacci numbers [p] and [p + 1], each step from the one
 * before, so that [p] steps compute both where the recurrence written out
 * would branch twice at every step.
 *)
(* [Nat -> Product Nat0 Nat0] *)
Fixpoint fibonacci_pair (p : Nat) : Product Nat0 Nat0 :=
  match p with
  | Nat.One          => (+ Nat.One, + Nat.One)%prod
  | Nat.Successor p' =>
      let r := fibonacci_pair p' in
      (Product.second r, Product.first r + Product.second r)%prod
  end.

(* The Fibonacci numbers, from [fibonacci 0 = 0] and [fibonacci 1 = 1]. *)
(* [Nat0 -> Nat0] *)
Definition fibonacci := fun (n : Nat0) .
  match n with
  | 0   => 0
  | + p => Product.first (fibonacci_pair p)
  end.

Module positive. (* positive *)

(* positive.injectivity *)
Theorem injectivity
  : forall {m : Nat} {n : Nat}, (+ m) = + n -> m = n.
Proof.
  intros m n e.
  congru (fun (x : Nat0) . match x with | 0 => m | + y => y end), e |- e'.
  simpl in e'.
  ipso e'.
Qed.

Module order. (* positive.order *)

(* positive.order.embedding *)
Lemma embedding
  : forall (m : Nat) (n : Nat),
      (+ m) < + n <-> (m < n)%n.
Proof.
  intros m n.
  divide et impera.
  - intro h.
    simpl ( _ < _ ) in h.
    match h with | k e end.
    simpl in e.
    let proof e' := positive.injectivity e.
    simpl ( _ < _ )%n in |- *.
    exists &k.
    ipso &e'.
  - intro h.
    simpl ( _ < _ )%n in h.
    match h with | k e end.
    simpl ( _ < _ ) in |- *.
    exists k.
    simpl in |- *.
    leibniz e in |- *.
    quod idem est.
Qed.

End order. (* positive.order *)

End positive. (* positive *)

Module increment. (* increment *)

(* increment.specification *)
Lemma specification : forall (n : Nat0), (++ n) = (+ Nat.One) + n.
Proof.
  intros n.
  match n with | | p end; simpl in |- *.
  - quod idem est.
  - simpl Nat.inc in |- *.
    quod idem est.
Qed.

(* increment.injectivity *)
Theorem injectivity : forall {m : Nat0} {n : Nat0}, (++ m) = ++ n -> m = n.
Proof.
  intros m n e.
  match &m with | | p end; match &n with | | q end; simpl in &e.
  - quod idem est.
  - simpl Nat.inc in &e.
    let proof e' := positive.injectivity &e.
    ex &e' quodlibet.
  - simpl Nat.inc in &e.
    let proof e' := positive.injectivity &e.
    ex &e' quodlibet.
  - simpl Nat.inc in &e.
    let proof e' := Nat.successor.injectivity (positive.injectivity &e).
    leibniz &e' in |- *.
    quod idem est.
Qed.

Module order. (* increment.order *)

(* increment.order.extensivity *)
Theorem extensivity : forall (n : Nat0), n < ++ n.
Proof.
  intros n.
  simpl ( _ < _ ) in |- *.
  exists Nat.One.
  match &n with | | p end; simpl in |- *.
  - quod idem est.
  - leibniz (Nat.addition.commutativity &p Nat.One) in |- *.
    simpl Nat.inc in |- *.
    simpl in |- *.
    quod idem est.
Qed.

(* increment.order.positivity *)
Theorem positivity : forall (n : Nat0), 0 < ++ n.
Proof.
  intros n.
  simpl ( _ < _ ) in |- *.
  match &n with | | p end.
  - exists Nat.One.
    simpl in |- *.
    quod idem est.
  - exists (Nat.inc &p).
    simpl in |- *.
    quod idem est.
Qed.

End order. (* increment.order *)

End increment. (* increment *)

Module addition. (* addition *)

(* addition.associativity *)
Theorem associativity
  : forall (l : Nat0) (m : Nat0) (n : Nat0),
    (l + m) + n = l + (m + n).
Proof.
  intros l m n.
  match l with
  |
  | l'
  end.
  - simpl in |- *.
    quod idem est.
  - match m with
    |
    | m'
    end.
    + simpl in |- *.
      quod idem est.
    + match n with
      |
      | n'
      end.
      * simpl in |- *.
        quod idem est.
      * simpl in |- *.
        leibniz (Nat.addition.associativity l' m' n') in |- *.
        quod idem est.
Qed.

(* addition.commutativity *)
Theorem commutativity
  : forall (m : Nat0) (n : Nat0), m + n = n + m.
Proof.
  intros m n.
  match m with | | m' end; match n with | | n' end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (Nat.addition.commutativity m' n') in |- *.
    quod idem est.
Qed.

(* addition.identity *)
Theorem identity
  : forall (n : Nat0), (0 + n = n) /\ (n + 0 = n).
Proof.
  intros n.
  divide et impera.
  - simpl in |- *.
    quod idem est.
  - leibniz (addition.commutativity n 0) in |- *.
    simpl in |- *.
    quod idem est.
Qed.

Module left. (* addition.left *)

(* addition.left.cancellation *)
Theorem cancellation
  : forall {n : Nat0} {m : Nat0} {k : Nat0},
      n + m = n + k -> m = k.
Proof.
  intros n m k.
  match n with | | n' end.
  - simpl in |- *.
    intro e.
    ipso e.
  - match m with | | m' end; match k with | | k' end.
    + intro e.
      quod idem est.
    + simpl in |- *.
      intro e.
      let proof e
        := symm (positive.injectivity e).
      leibniz
        (Nat.addition.commutativity n' k') in e.
      let proof h
        := Nat.addition.identity.absence k' n'.
      simpl (~ _) in h.
      modus ponens h, e |- falso.
      ex falso quodlibet.
    + simpl in |- *.
      intro e.
      let proof e
        := positive.injectivity e.
      leibniz
        (Nat.addition.commutativity n' m') in e.
      let proof h
        := Nat.addition.identity.absence m' n'.
      simpl (~ _) in h.
      modus ponens h, e |- falso.
      ex falso quodlibet.
    + simpl in |- *.
      intro e.
      let proof e
        := positive.injectivity e.
      let proof e
        := Nat.addition.left.cancellation e.
      leibniz e in |- *.
      quod idem est.
Qed.

(* addition.left.commutativity *)
Lemma commutativity
  : forall (l : Nat0) (m : Nat0) (n : Nat0),
      l + (m + n) = m + (l + n).
Proof.
  intros l m n.
  leibniz (addition.commutativity l (m + n)) in |- *.
  leibniz (addition.associativity m n l)     in |- *.
  leibniz (addition.commutativity n l)       in |- *.
  quod idem est.
Qed.

End left. (* addition.left *)

Module right. (* addition.right *)

(* addition.right.cancellation *)
Theorem cancellation
  : forall {m : Nat0} {k : Nat0} {n : Nat0},
      m + n = k + n -> m = k.
Proof.
  intros m k n e.
  leibniz (addition.commutativity m n) in e.
  leibniz (addition.commutativity k n) in e.
  ipso (addition.left.cancellation e).
Qed.

Module identity. (* addition.right.identity *)

(* addition.right.identity.absence *)
Lemma absence
  : forall (m : Nat0) (n : Nat), ~ (m + (+ n) = 0).
Proof.
  intros m n.
  simpl (~ _) in |- *.
  match m with | | m' end.
  - simpl in |- *.
    intro e.
    ex e quodlibet.
  - simpl in |- *.
    intro e.
    ex e quodlibet.
Qed.

End identity. (* addition.right.identity *)

Module order. (* addition.right.order *)

(* addition.right.order.extensivity *)
Theorem extensivity
  : forall (m : Nat0) (n : Nat0), n <= m + n.
Proof.
  intros m n.
  simpl ( _ <= _ ) in |- *.
  match m with
  |
  | m'
  end.
  - simpl in |- *.
    ipso (disjoin (refl n), _).
  - lemma facto : &n < (+ &m') + &n.
    {
      simpl ( _ < _ ) in |- *.
      exists m'.
      ipso (addition.commutativity n (+ m')).
    }
    ipso (disjoin _, facto).
Qed.

(* addition.right.order.positivity *)
Theorem positivity
  : forall (n : Nat0) (k : Nat), 0 < n + (+ k).
Proof.
  intros n k.
  simpl ( _ < _ ) in |- *.
  match n with
  |
  | n'
  end.
  - simpl in |- *.
    exists k.
    quod idem est.
  - simpl in |- *.
    exists (n' + k)%n.
    quod idem est.
Qed.

End order. (* addition.right.order *)

End right. (* addition.right *)

(* addition.cancellativity *)
Theorem cancellativity
  : forall (m : Nat0) (n : Nat0) (k : Nat0),
    (m + n = m + k -> n = k) /\ (m + n = k + n -> m = k).
Proof.
  intros m n k.
  divide et impera.
  - ipso (@addition.left.cancellation  m n k).
  - ipso (@addition.right.cancellation m k n).
Qed.

(* addition.interchange *)
Theorem interchange
  : forall (a : Nat0) (b : Nat0) (c : Nat0) (d : Nat0),
      (a + b) + (c + d) = (a + c) + (b + d).
Proof.
  intros a b c d.
  leibniz (addition.associativity a b (c + d)) in |- *.
  leibniz (addition.left.commutativity b c d)  in |- *.
  leibniz (addition.associativity a c (b + d)) in |- *.
  quod idem est.
Qed.

(* addition.conicality *)
Theorem conicality
  : forall (m : Nat0) (n : Nat0), m + n = 0 -> m = 0 /\ n = 0.
Proof.
  intros m n e.
  match m with | | m' end; match n with | | n' end; simpl in e.
  - divide et impera.
    + quod idem est.
    + quod idem est.
  - ex e quodlibet.
  - ex e quodlibet.
  - ex e quodlibet.
Qed.

Module order. (* addition.order *)

Module strict. (* addition.order.strict *)

(* "Strict" names the order preserved, not a direction: a strictly monotone
 * function carries [<] to [<] (equality excluded), a monotone one [<=] to
 * [<=].
 *)
(* addition.order.strict.monotonicity *)
Theorem monotonicity
  : forall (k : Nat0) (m : Nat0) (n : Nat0), m < n -> k + m < k + n.
Proof.
  intros k m n h.
  simpl ( _ < _ ) in h.
  match h with | d e end.
  simpl ( _ < _ ) in |- *.
  exists d.
  leibniz (addition.associativity k m (+ d)) in |- *.
  leibniz e in |- *.
  quod idem est.
Qed.

(* addition.order.strict.cancellation *)
Theorem cancellation
  : forall (k : Nat0) (m : Nat0) (n : Nat0), k + m < k + n -> m < n.
Proof.
  intros k m n h.
  simpl ( _ < _ ) in h.
  match h with | d e end.
  leibniz (addition.associativity k m (+ d)) in e.
  simpl ( _ < _ ) in |- *.
  exists d.
  ipso (addition.left.cancellation e).
Qed.

End strict. (* addition.order.strict *)

(* addition.order.monotonicity *)
Theorem monotonicity
  : forall (k : Nat0) (m : Nat0) (n : Nat0), m <= n -> k + m <= k + n.
Proof.
  intros k m n h.
  simpl ( _ <= _ ) in h.
  match h with | e | lt end.
  - leibniz e in |- *.
    simpl ( _ <= _ ) in |- *.
    ipso (disjoin (refl (k + n)), _).
  - simpl ( _ <= _ ) in |- *.
    ipso (disjoin _, (addition.order.strict.monotonicity k m n &lt)).
Qed.

End order. (* addition.order *)

End addition. (* addition *)

Module multiplication. (* multiplication *)

(* multiplication.commutativity *)
Theorem commutativity
  : forall (m : Nat0) (n : Nat0), m * n = n * m.
Proof.
  intros m n.
  match m with | | m' end; match n with | | n' end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (Nat.multiplication.commutativity m' n') in |- *.
    quod idem est.
Qed.

(* multiplication.associativity *)
Theorem associativity
  : forall (l : Nat0) (m : Nat0) (n : Nat0), (l * m) * n = l * (m * n).
Proof.
  intros l m n.
  match l with | | l' end.
  - simpl in |- *.
    quod idem est.
  - match m with | | m' end.
    + simpl in |- *.
      quod idem est.
    + match n with | | n' end.
      * simpl in |- *.
        quod idem est.
      * simpl in |- *.
        leibniz (Nat.multiplication.associativity l' m' n') in |- *.
        quod idem est.
Qed.

(* multiplication.annihilation *)
Theorem annihilation
  : forall (n : Nat0), (0 * n = 0) /\ (n * 0 = 0).
Proof.
  intros n.
  divide et impera.
  - simpl in |- *.
    quod idem est.
  - leibniz (multiplication.commutativity n 0) in |- *.
    simpl in |- *.
    quod idem est.
Qed.

(* multiplication.integrality *)
Theorem integrality
  : forall (m : Nat0) (n : Nat0), m * n = 0 -> m = 0 \/ n = 0.
Proof.
  intros m n e.
  match m with | | m' end.
  - ipso (disjoin (refl 0), _).
  - match n with | | n' end.
    + ipso (disjoin _, (refl 0)).
    + simpl in e.
      ex e quodlibet.
Qed.

Module left. (* multiplication.left *)

(* multiplication.left.identity *)
Lemma identity : forall (n : Nat0), (+ Nat.One) * n = n.
Proof.
  intros n.
  match n with | | n' end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
Qed.

Module distributivity. (* multiplication.left.distributivity *)

Module over. (* multiplication.left.distributivity.over *)

(* multiplication.left.distributivity.over.addition *)
Theorem addition
  : forall (l : Nat0) (m : Nat0) (n : Nat0),
      l * (m + n) = (l * m) + (l * n).
Proof.
  intros l m n.
  match l with
  |
  | l'
  end.
  - simpl in |- *.
    quod idem est.
  - match m with
    |
    | m'
    end.
    + simpl in |- *.
      quod idem est.
    + match n with
      |
      | n'
      end.
      * simpl in |- *.
        quod idem est.
      * simpl in |- *.
        leibniz (Nat
          .multiplication
          .left
          .distributivity.over.addition l' m' n') in |- *.
        quod idem est.
Qed.

End over. (* multiplication.left.distributivity.over *)

End distributivity. (* multiplication.left.distributivity *)

Module order. (* multiplication.left.order *)

Module strict. (* multiplication.left.order.strict *)

(* multiplication.left.order.strict.monotonicity *)
Theorem monotonicity
  : forall (k : Nat) (m : Nat0) (n : Nat0),
      m < n -> (+ k) * m < (+ k) * n.
Proof.
  intros k m n h.
  simpl ( _ < _ ) in h.
  match h with | d e end.
  symm in e.
  simpl ( _ < _ ) in |- *.
  exists (k * d)%n.
  match m with
  |
  | m'
  end.
  - simpl in e.
    leibniz e in |- *.
    simpl in |- *.
    quod idem est.
  - simpl in e.
    leibniz e in |- *.
    simpl in |- *.
    leibniz (Nat
      .multiplication
      .left
      .distributivity.over.addition k m' d) in |- *.
    quod idem est.
Qed.

End strict. (* multiplication.left.order.strict *)

End order. (* multiplication.left.order *)

End left. (* multiplication.left *)

Module right. (* multiplication.right *)

(* multiplication.right.identity *)
Lemma identity : forall (m : Nat0), m * (+ Nat.One) = m.
Proof.
  intros m.
  match m with | | m' end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (Nat.multiplication.commutativity m' Nat.One) in |- *.
    simpl in |- *.
    quod idem est.
Qed.

Module distributivity. (* multiplication.right.distributivity *)

Module over. (* multiplication.right.distributivity.over *)

(* multiplication.right.distributivity.over.addition *)
Theorem addition
  : forall (l : Nat0) (m : Nat0) (n : Nat0),
      (m + n) * l = (m * l) + (n * l).
Proof.
  intros l m n.
  leibniz (multiplication.commutativity (m + n) l) in |- *.
  leibniz (multiplication.left.distributivity.over.addition l m n) in |- *.
  leibniz (multiplication.commutativity l m) in |- *.
  leibniz (multiplication.commutativity l n) in |- *.
  quod idem est.
Qed.

End over. (* multiplication.right.distributivity.over *)

End distributivity. (* multiplication.right.distributivity *)

Module order. (* multiplication.right.order *)

(* multiplication.right.order.extensivity *)
Theorem extensivity
  : forall (k : Nat) (n : Nat0), n <= (+ k) * n.
Proof.
  intros k n.
  simpl ( _ <= _ ) in |- *.
  match n with
  |
  | p
  end.
  - simpl in |- *.
    ipso (disjoin (refl 0), _).
  - match k with
    |
    | k'
    end.
    + simpl in |- *.
      ipso (disjoin (refl (+ p)), _).
    + lemma facto
      : (+ &p) < (+ Nat.Successor &k') * (+ &p).
      {
        simpl ( _ < _ ) in |- *.
        exists (k' * p)%n.
        simpl in |- *.
        quod idem est.
      }
      ipso (disjoin _, facto).
Qed.

End order. (* multiplication.right.order *)

End right. (* multiplication.right *)

(* multiplication.identity *)
Theorem identity
  : forall (n : Nat0), ((+ Nat.One) * n = n) /\ (n * (+ Nat.One) = n).
Proof.
  intros n.
  divide et impera.
  - ipso (multiplication.left.identity  n).
  - ipso (multiplication.right.identity n).
Qed.

Module distributivity. (* multiplication.distributivity *)

Module over. (* multiplication.distributivity.over *)

(* multiplication.distributivity.over.addition *)
Theorem addition
  : forall (x : Nat0) (y : Nat0) (z : Nat0),
      (x * (y + z) = (x * y) + (x * z)) /\ ((y + z) * x = (y * x) + (z * x)).
Proof.
  intros x y z.
  divide et impera.
  - ipso (multiplication
            .left
            .distributivity.over.addition x y z).
  - ipso (multiplication
            .right
            .distributivity.over.addition x y z).
Qed.

End over. (* multiplication.distributivity.over *)

End distributivity. (* multiplication.distributivity *)

End multiplication. (* multiplication *)

Module power. (* power *)

Module exponent. (* power.exponent *)

(* power.exponent.absence *)
Lemma absence : forall (m : Nat0), m ^ 0 = + Nat.One.
Proof.
  intros m.
  simpl in |- *.
  quod idem est.
Qed.

(* power.exponent.addition *)
Theorem addition
  : forall (m : Nat0) (a : Nat0) (b : Nat0), m ^ a * m ^ b = m ^ (a + b).
Proof.
  intros m a b.
  match a with | | a' end; match b with | | b' end.
  - simpl in |- *.
    quod idem est.
  - match m with | | m' end; simpl in |- *; quod idem est.
  - match m with | | m' end.
    * simpl in |- *.
      quod idem est.
    * simpl in |- *.
      leibniz
        (Nat.multiplication.commutativity (m' ^ a')%n Nat.One) in |- *.
      simpl in |- *.
      quod idem est.
  - match m with | | m' end.
    * simpl in |- *.
      quod idem est.
    * simpl in |- *.
      leibniz
        (Nat.power.exponent.addition m' a' b') in |- *.
      quod idem est.
Qed.

(* power.exponent.multiplication *)
Theorem multiplication
  : forall (m : Nat0) (a : Nat0) (b : Nat0),
      (m ^ a) ^ b = m ^ (a * b).
Proof.
  intros m a b.
  match a with | | a' end; match b with | | b' end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz
      (Nat.power.annihilation b') in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - match m with
    |
    | m'
    end.
    * simpl in |- *.
      quod idem est.
    * simpl in |- *.
      leibniz
        (Nat.power.exponent.multiplication m' a' b') in |- *.
      quod idem est.
Qed.

End exponent. (* power.exponent *)

Module distributivity. (* power.distributivity *)

Module over. (* power.distributivity.over *)

(* power.distributivity.over.multiplication *)
Theorem multiplication
  : forall (m : Nat0) (n : Nat0) (a : Nat0),
      (m * n) ^ a = m ^ a * n ^ a.
Proof.
  intros m n a.
  match a with
  |
  | a'
  end.
  - simpl in |- *.
    quod idem est.
  - match m with
    |
    | m'
    end.
    + simpl in |- *.
      quod idem est.
    + match n with
      |
      | n'
      end.
      * simpl in |- *.
        quod idem est.
      * simpl in |- *.
        leibniz
          (Nat.power.distributivity.over.multiplication m' n' a') in |- *.
        quod idem est.
Qed.

End over. (* power.distributivity.over *)

End distributivity. (* power.distributivity *)

End power. (* power *)

Module order. (* order *)

Module strict. (* order.strict *)

(* order.strict.irreflexivity *)
Theorem irreflexivity : forall (n : Nat0), ~ (n < n).
Proof.
  intros n.
  simpl (~ _) in |- *.
  intro h.
  simpl ( _ < _ ) in h.
  match h with | k e end.
  match n with | | n' end; simpl in e.
  - ex e quodlibet.
  - let proof e
      := positive.injectivity e.
    leibniz
      (Nat.addition.commutativity n' k) in e.
    let proof i
      := Nat.addition.identity.absence k n'.
    simpl (~ _) in i.
    modus ponens i, e |- falso.
    ex falso quodlibet.
Qed.

(* order.strict.transitivity *)
Theorem transitivity
  : forall {l : Nat0} {m : Nat0} {n : Nat0}, l < m -> m < n -> l < n.
Proof.
  intros l m n h1 h2.
  simpl ( _ < _ ) in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  simpl ( _ < _ ) in |- *.
  exists (k1 + k2)%n.
  symm in e1, e2.
  leibniz e2, e1 in |- *.
  leibniz (addition.associativity l (+ k1) (+ k2)) in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* order.strict.distinction *)
Theorem distinction : forall {m : Nat0} {n : Nat0}, m < n -> ~ (m = n).
Proof.
  intros m n s.
  simpl (~ _) in |- *.
  intro e.
  leibniz &e in &s.
  ex (order.strict.irreflexivity &n &s) quodlibet.
Qed.

Module zero. (* order.strict.zero *)

(* order.strict.zero.accessibility *)
Lemma accessibility : Accessible (<) 0.
Proof.
  lemma below
  : forall (y : Nat0), (y < 0) -> Accessible (<) y.
  {
    intros y h.
    match h with | k e end.
    match y with
    |
    | q
    end; simpl in e; ex e quodlibet.
  }
  ipso (Accessible.introduction &below).
Defined.

End zero. (* order.strict.zero *)

(* Every [Accessible.introduction] below is built outright, never carried
 * along an equation that a lemma proves, and the proof ends in [Defined]:
 * a descent on [<] then reduces in Rocq, the facts about [<] it passes on
 * being only ever handed along, never taken apart.
 *)
(* order.strict.wellfoundedness *)
Theorem wellfoundedness : forall (n : Nat0), Accessible (<) n.
Proof.
  lemma empty : forall (z : Nat0) (y : Nat0), z < y -> y < (+ Nat.One) -> Falsum.
  {
    intros z y s h.
    simpl ( _ < _ ) in &s, &h.
    match &s with | k1 e1 end.
    match &h with | k2 e2 end.
    match &y with | | q end.
    - match &z with | | z' end; simpl in &e1; ex &e1 quodlibet.
    - simpl in &e2.
      let proof falso := positive.injectivity &e2.
      match &q with | | q' end; simpl in &falso; ex &falso quodlibet.
  }
  lemma narrowing
    : forall (z : Nat0) (y : Nat0) (p : Nat), z < y -> y < (+ Nat.Successor p) -> z < (+ p).
  {
    intros z y p s h.
    simpl ( _ < _ ) in &h.
    match &h with | k e end.
    match &y with | | q end.
    - simpl ( _ < _ ) in &s.
      match &s with | k' e' end.
      match &z with | | z' end; simpl in &e'; ex &e' quodlibet.
    - simpl in &e.
      let proof e := positive.injectivity &e.
      leibniz (Nat.addition.commutativity &q &k) in &e.
      match &k with | | k' end.
      + simpl in &e.
        let proof e := Nat.successor.injectivity &e.
        leibniz &e in &s.
        ipso &s.
      + simpl in &e.
        let proof e := Nat.successor.injectivity &e.
        lemma smaller : (+ &q) < (+ &p).
        {
          simpl ( _ < _ ) in |- *.
          exists &k'.
          simpl in |- *.
          leibniz (Nat.addition.commutativity &q &k') in |- *.
          leibniz &e in |- *.
          quod idem est.
        }
        ipso (order.strict.transitivity &s &smaller).
  }
  lemma below : forall (p : Nat) (y : Nat0), y < (+ p) -> Accessible (<) y.
  {
    intro p.
    match &p with | | p' by IH end per Nat.induction.
    - intros y h.
      ipso
        (Accessible.introduction
          (fun (z : Nat0) (s : z < &y) .
            match &empty z &y s &h return Accessible (<) z with end)).
    - intros y h.
      ipso
        (Accessible.introduction
          (fun (z : Nat0) (s : z < &y) . &IH z (&narrowing z &y &p' s &h))).
  }
  intros n.
  match &n with | | p end.
  - ipso order.strict.zero.accessibility.
  - ipso (Accessible.introduction (fun (z : Nat0) (s : z < (+ &p)) . &below &p z s)).
Defined.

End strict. (* order.strict *)

(* order.discreteness *)
Theorem discreteness
  : forall (m : Nat0) (n : Nat0),
      m < n + (+ Nat.One) <-> m <= n.
Proof.
  intros m n.
  divide et impera.
  - intro h.
    simpl ( _ < _ )  in h.
    simpl ( _ <= _ ) in |- *.
    match h with | k e end.
    match k with | | k' end.
    + ipso (disjoin (addition.right.cancellation e), _).
    + lemma facto : &m < &n.
      {
        simpl ( _ < _ ) in |- *.
        exists k'.
        let proof e : m + ((+ Nat.One) + (+ k')) = n + (+ Nat.One) := &e.
        leibniz
          -> (addition.commutativity (+ Nat.One) (+ k'))
          in e.
        leibniz
          <- (addition.associativity m (+ k') (+ Nat.One))
          in e.
        ipso (addition.right.cancellation e).
      }
      ipso (disjoin _, facto).
  - intro h.
    simpl ( _ <= _ ) in h.
    simpl ( _ < _ )  in |- *.
    match h with | e | lt end.
    + exists Nat.One.
      leibniz e in |- *.
      quod idem est.
    + simpl ( _ < _ ) in lt.
      match &lt with
      | k e
      end.
      exists (Nat.Successor k).
      lemma facto
      : &m + ((+ Nat.One) + (+ &k)) = &n + (+ Nat.One).
      {
        leibniz
          -> (addition.commutativity (+ Nat.One) (+ k))
          in |- *.
        leibniz
          <- (addition.associativity m (+ k) (+ Nat.One))
          in |- *.
        leibniz
          -> e
          in |- *.
        quod idem est.
      }
      ipso facto.
Qed.

(* Doubling keeps a strict order with one to spare: below [n + n] there is
 * room for the successor of [m + m].
 *)
(* order.doubling *)
Theorem doubling : forall (m : Nat0) (n : Nat0), m < n -> ++ (m + m) < n + n.
Proof.
  intros m n h.
  lemma raised : (++ &m) < &n + (+ Nat.One).
  {
    leibniz (increment.specification &m), (addition.commutativity &n (+ Nat.One)) in |- *.
    ipso (addition.order.strict.monotonicity (+ Nat.One) &m &n &h).
  }
  let proof step := modus aequans (order.discreteness (++ &m) &n), &raised.
  lemma split : ++ (&m + &m) = &m + (++ &m).
  {
    leibniz
      (increment.specification (&m + &m)),
      (increment.specification &m),
      <- (addition.associativity (+ Nat.One) &m &m)
      in |- *.
    ipso (addition.commutativity ((+ Nat.One) + &m) &m).
  }
  leibniz &split in |- *.
  let proof upper := addition.order.strict.monotonicity &n &m &n &h.
  leibniz (addition.commutativity &n &m) in &upper.
  simpl ( _ <= _ ) in &step.
  match &step with | same | smaller end.
  - leibniz &same in |- *.
    ipso &upper.
  - ipso
      (order.strict.transitivity
        (addition.order.strict.monotonicity &m (++ &m) &n &smaller)
        &upper).
Qed.

End order. (* order *)

Module comparison. (* comparison *)

(* comparison.antisymmetry *)
Theorem antisymmetry
  : forall (m : Nat0) (n : Nat0),
      compare m n = Comparison.transpose (compare n m).
Proof.
  intros m n.
  match m with | | m' end; match n with | | n' end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    ipso (Nat.comparison.antisymmetry m' n').
Qed.

Module strict. (* comparison.strict *)

(* comparison.strict.specification *)
Lemma specification
  : forall (m : Nat0) (n : Nat0), compare m n = Comparison.Lt <-> m < n.
Proof.
  intros m n.
  match m with | | m' end; match n with | | n' end; divide et impera.

  - simpl in |- *.
    intro e.
    ex e quodlibet.

  - intro h.
    let proof i := order.strict.irreflexivity 0.
    simpl (~ _) in i.
    modus ponens i, h |- f.
    ex f quodlibet.

  - intro e.
    simpl ( _ < _ ) in |- *.
    exists n'.
    simpl in |- *.
    quod idem est.

  - intro h.
    simpl in |- *.
    quod idem est.

  - simpl in |- *.
    intro e.
    ex e quodlibet.

  - intro h.
    simpl ( _ < _ ) in h.
    match h with | k e end.
    simpl in e.
    ex e quodlibet.

  - simpl in |- *.
    intro e.
    ipso (modus aequans
            (positive.order.embedding m' n'),
            (Nat.comparison.strict.forward.specification e)).

  - intro h.
    simpl in |- *.
    modus aequans (positive.order.embedding m' n'), h |- lt.
    let proof facto
      := Nat.comparison.strict.backward.specification &lt.
    ipso facto.
Qed.

End strict. (* comparison.strict *)

Module equality. (* comparison.equality *)

(* comparison.equality.specification *)
Lemma specification
  : forall (m : Nat0) (n : Nat0), (compare m n = Comparison.Eq) <-> m = n.
Proof.
  intros m n.
  divide et impera.
  - intro e.
    match m with | | m' end ; match n with | | n' end.
    + quod idem est.
    + simpl in e. ex e quodlibet.
    + simpl in e. ex e quodlibet.
    + simpl in e.
      leibniz
        -> (Nat.comparison.equality.forward.specification e)
        in |- *.
      quod idem est.
  - intro e.
    leibniz e in |- *.
    match n with
    |
    | n' end.
    + simpl in |- *.
      quod idem est.
    + simpl in |- *.
      ipso (Comparable.comparison.reflexivity n').
Qed.

End equality. (* comparison.equality *)

(* comparison.specification *)
Theorem specification
  : forall (m : Nat0) (n : Nat0),
      (compare m n = Comparison.Lt <-> m < n) /\ (compare m n = Comparison.Eq <-> m = n).
Proof.
  intros m n.
  divide et impera.
  - ipso (comparison.strict.specification
            m n).
  - ipso (comparison.equality.specification
            m n).
Qed.

End comparison. (* comparison *)

Instance comparable
  : Comparable compare (<) :=
  {| Comparable.transitivity  := @order.strict.transitivity
   ; Comparable.specification := comparison.specification
   ; Comparable.antisymmetry  := comparison.antisymmetry |}.

Module maximum. (* maximum *)

Module left. (* maximum.left *)

(* maximum.left.identity *)
Lemma identity : forall (n : Nat0), max 0 n = n.
Proof.
  intros n.
  simpl Comparable.max in |- *.
  match n with | | n' end; simpl in |- *; quod idem est.
Qed.

End left. (* maximum.left *)

Module right. (* maximum.right *)

(* maximum.right.identity *)
Lemma identity : forall (n : Nat0), max n 0 = n.
Proof.
  intros n.
  leibniz
    -> (Comparable.maximum.commutativity n 0)
    in |- *.
  ipso (maximum.left.identity n).
Qed.

End right. (* maximum.right *)

(* maximum.identity *)
Theorem identity
  : forall (n : Nat0), (max 0 n = n) /\ (max n 0 = n).
Proof.
  intros n.
  divide et impera.
  - ipso (maximum.left.identity  n).
  - ipso (maximum.right.identity n).
Qed.

End maximum. (* maximum *)

Module minimum. (* minimum *)

Module left. (* minimum.left *)

(* minimum.left.annihilation *)
Lemma annihilation : forall (n : Nat0), min 0 n = 0.
Proof.
  intros n.
  simpl Comparable.min in |- *.
  match n with | | n' end; simpl in |- *; quod idem est.
Qed.

Module distributivity. (* minimum.left.distributivity *)

(* minimum.left.distributivity.addition *)
Theorem addition
  : forall (k : Nat0) (m : Nat0) (n : Nat0),
      k + min m n = min (k + m) (k + n).
Proof.
  intros k m n.
  let proof spec
    := Comparable.minimum.specification.
  let proof totality
    := Comparable.order.totality m n.
  match &totality with
  | h
  | h
  end.
  -
    let proof s := spec m n.
    modus aequans s, h |- e1.
    leibniz e1 in |- *.

    modus aequans
      (Comparable.minimum.specification (k + m) (k + n)),
      (addition.order.monotonicity k m n h)
    |- e2.
    leibniz e2 in |- *.

    quod idem est.
  -
    let proof comm := Comparable.minimum.commutativity.
    leibniz (comm m n) in |- *.
    leibniz (comm (k + m) (k + n)) in |- *.

    modus aequans (spec n m), h |- e1.
    leibniz e1 in |- *.

    modus aequans
      (Comparable.minimum.specification (k + n) (k + m)),
      (addition.order.monotonicity k n m h)
    |- e2.
    leibniz e2 in |- *.

    quod idem est.
Qed.

End distributivity. (* minimum.left.distributivity *)

End left. (* minimum.left *)

Module right. (* minimum.right *)

(* minimum.right.annihilation *)
Lemma annihilation : forall (n : Nat0), min n 0 = 0.
Proof.
  intros n.
  leibniz (Comparable.minimum.commutativity n 0) in |- *.
  ipso (minimum.left.annihilation n).
Qed.

End right. (* minimum.right *)

(* minimum.annihilation *)
Theorem annihilation
  : forall (n : Nat0), (min 0 n = 0) /\ (min n 0 = 0).
Proof.
  intros n.
  divide et impera.
  - ipso (minimum.left.annihilation  n).
  - ipso (minimum.right.annihilation n).
Qed.

End minimum. (* minimum *)

Module subtraction. (* subtraction *)

Module saturating. (* subtraction.saturating *)

Module inversion. (* subtraction.saturating.inversion *)

(* subtraction.saturating.inversion.addition *)
Theorem addition
  : forall (m : Nat0) (n : Nat0), saturating_sub (m + n) n = m.
Proof.
  intros m n.
  match n with
  |
  | n'
  end
  ; match m with
  |
  | m'
  end.

  - simpl in |- *. quod idem est.

  - simpl in |- *. quod idem est.

  - simpl in |- *.
    leibniz (Nat
              .subtraction
              .truncation (Comparable.order.reflexivity n')) in |- *.
    simpl in |- *.
    quod idem est.

  - simpl in |- *.
    leibniz (Nat
              .subtraction
              .inversion.addition m' n') in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End inversion. (* subtraction.saturating.inversion *)

(* subtraction.saturating.truncation *)
Theorem truncation
  : forall {m : Nat0} {n : Nat0}, m <= n -> saturating_sub m n = 0.
Proof.
  intros m n h.
  simpl ( _ <= _ ) in h.
  match h with
  | e
  | lt
  end.

  -
    leibniz e in |- *.
    match n with
    |
    | n'
    end.
    + simpl in |- *.
      quod idem est.
    + simpl in |- *.
      leibniz (Nat.subtraction.truncation (Comparable.order.reflexivity n')) in |- *.
      simpl in |- *.
      quod idem est.

  -
    simpl ( _ < _ ) in lt.
    match &lt with
    | k e
    end.
    leibniz (symm e) in |- *.
    match m with
    |
    | m'
    end.
    + simpl in |- *. quod idem est.
    + simpl in |- *.
      leibniz (Nat
                .subtraction
                .truncation (disjoin
                              _,
                              (Nat.addition.order.extensivity m' k))) in |- *.
      simpl in |- *.
      quod idem est.
Qed.

(* subtraction.saturating.specification *)
Theorem specification
  : forall {m : Nat0} {n : Nat0},
      n <= m -> n + saturating_sub m n = m.
Proof.
  intros m n h.
  simpl ( _ <= _ ) in h.
  match h with
  | e
  | lt
  end.
  -
    leibniz e in |- *.
    leibniz (subtraction
              .saturating
              .truncation (Comparable.order.reflexivity m)) in |- *.
    match m with | | m' end; simpl in |- *; quod idem est.
  -
    simpl ( _ < _ ) in lt.
    match &lt with
    | k e
    end.
    leibniz (symm e) in |- *.
    leibniz (addition.commutativity n (+ k)) in |- *.
    leibniz (subtraction.saturating.inversion.addition (+ k) n) in |- *.
    leibniz (addition.commutativity n (+ k)) in |- *.
    quod idem est.
Qed.

Module right. (* subtraction.saturating.right *)

(* subtraction.saturating.right.identity *)
Theorem identity : forall (n : Nat0), saturating_sub n 0 = n.
Proof.
  intros n.
  match n with | | n' end; simpl in |- *; quod idem est.
Qed.

End right. (* subtraction.saturating.right *)

(* subtraction.saturating.cancellation *)
Theorem cancellation
  : forall (k : Nat0) (m : Nat0) (n : Nat0),
      saturating_sub (k + m) (k + n) = saturating_sub m n.
Proof.
  intros k m n.
  match k with | | k' end.
  - simpl in |- *. quod idem est.
  - match m with | | m' end; match n with | | n' end.
    + simpl in |- *.
      leibniz (Nat
                .subtraction
                .truncation
                  (Comparable.order.reflexivity k')) in |- *.
      simpl in |- *.
      quod idem est.
    + simpl in |- *.
      leibniz (Nat
                .subtraction
                .truncation
                  (disjoin _, (Nat.addition.order.extensivity k' n'))) in |- *.
      simpl in |- *.
      quod idem est.
    + simpl in |- *.
      leibniz (Nat
                .addition.commutativity k' m') in |- *.
      leibniz (Nat
                .subtraction
                .inversion.addition m' k') in |- *.
      simpl in |- *.
      quod idem est.
    + simpl in |- *.
      leibniz (Nat
                .subtraction
                .cancellation k' m' n') in |- *.
      quod idem est.
Qed.

End saturating. (* subtraction.saturating *)

(* subtraction.truncation *)
Theorem truncation
  : forall {m : Nat0} {n : Nat0}, m < n -> sub m n = None.
Proof.
  intros m n h.
  simpl sub in |- *.
  match (le n m) with | | end |- c.
  - modus aequans
      (Comparable.order.reflection n m),
      c
    |- order.
    simpl Comparable.LessOrEqual in order.
    match order with
    | e
    | lt
    end.
    + leibniz e in h.
      let proof i := order.strict.irreflexivity m.
      simpl (~ _) in i.
      modus ponens i, h |- falso.
      ex falso quodlibet.
    + let proof a := Comparable.order.strict.asymmetry m n h.
      simpl (~ _) in a.
      modus ponens a, &lt |- falso.
      ex falso quodlibet.
  - quod idem est.
Qed.

Module inversion. (* subtraction.inversion *)

(* subtraction.inversion.addition *)
Theorem addition
  : forall (m : Nat0) (n : Nat0), sub (m + n) n = Some m.
Proof.
  intros m n.
  simpl sub in |- *.
  leibniz (subtraction.saturating
            .inversion.addition m n) in |- *.
  modus aequans
    (Comparable.order.reflection n (m + n)),
    (addition.right.order.extensivity m n)
  |- e.
  leibniz e in |- *.
  simpl in |- *.
  quod idem est.
Qed.

End inversion. (* subtraction.inversion *)

(* subtraction.specification *)
Theorem specification
  : forall (m : Nat0) (n : Nat0) (k : Nat0),
      sub m n = Some k <-> n + k = m.
Proof.
  intros m n k.
  divide et impera.

  - intro e.
    symm in e.
    simpl sub in e.
    match (le n m) with | | end |- c.
    + let proof e' := Option.some.injectivity e.
      modus aequans
        (Comparable.order.reflection n m),
        c
      |- order.
      leibniz e' in |- *.
      ipso (subtraction.saturating.specification order).
    + ex e quodlibet.

  - intro e.
    symm in e.
    leibniz e in |- *.
    leibniz (addition.commutativity n k) in |- *.
    ipso (subtraction.inversion.addition k n).
Qed.

End subtraction. (* subtraction *)

Module division. (* division *)

Local Open Scope jw_product_scope.

Module nat. (* division.nat *)

(* division.nat.specification *)
Lemma specification
  : forall (p : Nat) (d : Nat),
      ((((+ p) /. d) * (+ d)) + ((+ p) %. d) = + p)
      /\ ((+ p) %. d) < + d.
Proof.
  intros p d.
  simpl divide, modulo, div in |- *.
  match p with | | p' by IH end per Nat.induction.
  - match d with | | d' end; divide et impera; simpl in |- *.
    * quod idem est.
    * simpl ( _ < _ ) in |- *.
      exists Nat.One.
      simpl in |- *.
      quod idem est.
    * quod idem est.
    * simpl ( _ < _ ) in |- *.
      exists d'.
      simpl in |- *.
      quod idem est.
  - match IH with | e lt end.
    simpl in |- *.
    match (div.nat p' d) with | q r end |- D.
    simpl in e.
    simpl in lt.
    match (eq (++ r) (+ d)) with | | end |- E; divide et impera; simpl in |- *.
    * modus aequans
        (Comparable.comparison.equality.reflection (++ r) (+ d)),
        E
      |- full.
      leibniz (increment.specification r) in full.
      leibniz (increment.specification q) in |- *.
      leibniz (multiplication
                  .right
                  .distributivity.over.addition (+ d) (+ Nat.One) q) in |- *.
      leibniz (multiplication
                  .left
                  .identity (+ d)) in |- *.
      leibniz (addition.commutativity
                (+ d)
                (q * (+ d)))
      in |- *.
      leibniz (addition.commutativity
                ((q * (+ d)) + (+ d))
                0)
      in |- *.
      simpl in |- *.
      leibniz (symm full) in e |- *.
      leibniz (addition.left.commutativity
                (q * ((+ Nat.One) + r))
                (+ Nat.One)
                r)
      in |- *.
      leibniz e in |- *.
      simpl in |- *.
      quod idem est.
    * simpl ( _ < _ ) in |- *.
      exists d.
      simpl in |- *.
      quod idem est.
    * leibniz (increment.specification r) in |- *.
      leibniz (addition.left.commutativity (q * (+ d)) (+ Nat.One) r) in |- *.
      leibniz e in |- *.
      simpl in |- *.
      quod idem est.
    * simpl ( _ < _ ) in lt.
      match &lt with | k ek end.
      leibniz (increment.specification r) in E.
      leibniz (addition.commutativity (+ Nat.One) r) in E.
      leibniz (increment.specification r) in |- *.
      leibniz (addition.commutativity (+ Nat.One) r) in |- *.
      match k with | | k' end.
      {
        modus aequans
          (Comparable.comparison.equality.reflection (r + (+ Nat.One)) (+ d)),
          ek
        |- full.
        leibniz full in E.
        ex E quodlibet.
      }
      {
        simpl ( _ < _ ) in |- *.
        exists k'.
        leibniz (addition.associativity r (+ Nat.One) (+ k')) in |- *.
        simpl in |- *.
        ipso ek.
      }
Qed.

Module dividend. (* division.nat.dividend *)

(* division.nat.dividend.reconstruction *)
Theorem reconstruction
  : forall (p : Nat) (d : Nat), (((+ p) /. d) * (+ d)) + ((+ p) %. d) = + p.
Proof.
  intros p d.
  match (division.nat.specification p d) with | h1 h2 end.
  ipso h1.
Qed.

End dividend. (* division.nat.dividend *)

Module remainder. (* division.nat.remainder *)

(* division.nat.remainder.boundedness *)
Theorem boundedness
  : forall (p : Nat) (d : Nat), ((+ p) %. d) < + d.
Proof.
  intros p d.
  match (division.nat.specification p d) with | h1 h2 end.
  ipso h2.
Qed.

End remainder. (* division.nat.remainder *)

Module quotient. (* division.nat.quotient *)

(* division.nat.quotient.positivity *)
Theorem positivity
  : forall (d : Nat) (g : Nat), Divides (+ g) (+ d) -> ~ ((+ d) /. g = 0).
Proof.
  intros d g h.
  simpl (~ _) in |- *.
  intro e.
  let proof reconstruction := division.nat.dividend.reconstruction d g.
  leibniz e in reconstruction.
  match (multiplication.annihilation (+ g)) with | annihilation _ end.
  leibniz &annihilation in reconstruction.
  match (addition.identity ((+ d) %. g)) with | identity _ end.
  leibniz &identity in reconstruction.
  let proof bound := division.nat.remainder.boundedness d g.
  leibniz reconstruction in bound.
  match h with | k hk end.
  match k with
  |
  | k'
  end.
  - match (multiplication.annihilation (+ g)) with | _ annihilation' end.
    leibniz annihilation' in hk.
    ex hk quodlibet.
  - match k' with
    |
    | k''
    end.
    +
      leibniz (multiplication.right.identity (+ g)) in hk.
      leibniz hk in bound.
      let proof irreflexivity
        := order.strict.irreflexivity (+ d).
      simpl (~ _) in irreflexivity.
      modus ponens irreflexivity, bound |- falso.
      ex falso quodlibet.
    +
      let proof hk
        : (+ &g) * ((+ Nat.One) + (+ &k'')) = (+ &d)
        := &hk.
      leibniz (multiplication
                  .left
                  .distributivity.over.addition (+ g) (+ Nat.One) (+ k'')) in hk.
      leibniz (multiplication
                  .right
                  .identity (+ g)) in hk.
      leibniz (addition
                  .commutativity
                  (+ g)
                  ((+ g) * (+ k''))) in hk.
      let proof extensivity
        := addition.right.order.extensivity ((+ g) * (+ k'')) (+ g).
      leibniz hk in extensivity.
      simpl ( _ <= _ ) in extensivity.
      match extensivity with
      | equal
      | less
      end.
      *
        leibniz equal in bound.
        let proof irreflexivity
          := order.strict.irreflexivity (+ d).
        simpl (~ _) in irreflexivity.
        modus ponens irreflexivity, bound |- falso.
        ex falso quodlibet.
      *
        let proof circular
          := order.strict.transitivity bound less.
        let proof irreflexivity
          := order.strict.irreflexivity (+ d).
        simpl (~ _) in irreflexivity.
        modus ponens irreflexivity, circular |- falso.
        ex falso quodlibet.
Qed.

End quotient. (* division.nat.quotient *)

End nat. (* division.nat *)

Local Close Scope jw_product_scope.

Module dividend. (* division.dividend *)

(* division.dividend.reconstruction *)
Theorem reconstruction
  : forall (n : Nat0) (d : Nat), ((n /. d) * (+ d)) + (n %. d) = n.
Proof.
  intros n d.
  match n with | | p end.
  - simpl divide, modulo, div in |- *.
    simpl in |- *.
    quod idem est.
  - ipso (division.nat.dividend.reconstruction p d).
Qed.

End dividend. (* division.dividend *)

Module quotient. (* division.quotient *)

(* division.quotient.boundedness *)
Theorem boundedness : forall (n : Nat0) (d : Nat), (n /. d) <= n.
Proof.
  intros n d.
  lemma scaled : (&n /. &d) <= (&n /. &d) * (+ &d).
  {
    leibniz (multiplication.commutativity (&n /. &d) (+ &d)) in |- *.
    ipso (multiplication.right.order.extensivity &d (&n /. &d)).
  }
  lemma padded : (&n /. &d) * (+ &d) <= ((&n /. &d) * (+ &d)) + (&n %. &d).
  {
    leibniz (addition.commutativity ((&n /. &d) * (+ &d)) (&n %. &d)) in |- *.
    ipso (addition.right.order.extensivity (&n %. &d) ((&n /. &d) * (+ &d))).
  }
  leibniz (division.dividend.reconstruction &n &d) in &padded.
  simpl ( _ <= _ ) in |- *.
  match &scaled with | same | below end.
  - leibniz &same in |- *.
    simpl ( _ <= _ ) in &padded.
    ipso &padded.
  - match &padded with | same | below' end.
    + leibniz &same in &below.
      ipso (disjoin _, &below).
    + ipso (disjoin _, (order.strict.transitivity &below &below')).
Qed.

End quotient. (* division.quotient *)

Module remainder. (* division.remainder *)

(* division.remainder.boundedness *)
Theorem boundedness : forall (n : Nat0) (d : Nat), (n %. d) < + d.
Proof.
  intros n d.
  match n with | | p end.
  - simpl ( _ < _ ) in |- *.
    exists d.
    simpl in |- *.
    quod idem est.
  - ipso (division.nat.remainder.boundedness p d).
Qed.

End remainder. (* division.remainder *)

(* division.specification *)
Theorem specification
  : forall (n : Nat0) (d : Nat),
      (((n /. d) * (+ d)) + (n %. d) = n)
      /\ (n %. d) < + d.
Proof.
  intros n d.
  divide et impera.
  - ipso (division.dividend.reconstruction n d).
  - ipso (division.remainder.boundedness n d).
Qed.

(* division.uniqueness *)
Theorem uniqueness
  : forall (n : Nat0) (d : Nat) (m : Nat0) (r : Nat0),
      ((m * (+ d)) + r = n /\ r < (+ d)) -> ((n /. d) = m) /\ ((n %. d) = r).
Proof.
  intros n d m r h.
  match h with | e b end.
  let proof recon
    := division.dividend.reconstruction n d.
  let proof bound
    := division.remainder.boundedness n d.
  lemma quotient : (n /. d) = m.
  {
    let proof t
      := Comparable.order.strict.trichotomy (n /. d) m.
    match t with
    | below
    | rest
    end.
    - simpl ( _ < _ ) in below.
      match below with | k hk end.
      symm in hk.
      leibniz hk in e.
      leibniz (multiplication.right.distributivity.over.addition
                  (+ d) (n /. d) (+ k)) in e.
      leibniz (addition.associativity
                  ((n /. d) * (+ d)) ((+ k) * (+ d)) r) in e.
      symm in recon.
      let proof chain
        := trans e, recon.
      let proof excess
        := addition.left.cancellation chain.
      symm in excess.
      leibniz excess in bound.
      leibniz (addition.commutativity ((+ k) * (+ d)) r) in bound.
      let proof reach
        := multiplication.right.order.extensivity k (+ d).
      let proof grow
        := addition.right.order.extensivity r ((+ k) * (+ d)).
      let proof span
        := Comparable.order.transitivity
              (+ d)
              ((+ k) * (+ d))
              (r + ((+ k) * (+ d)))
              reach
              grow.
      let proof i
        := order.strict.irreflexivity (+ d).
      simpl (~ _) in i.
      simpl Comparable.LessOrEqual in span.
      match span with
      | s1
      | s2
      end.
      +
        leibniz (symm s1) in bound.
        modus ponens i, bound |- falso.
        ex falso quodlibet.
      +
        let proof loop := order.strict.transitivity s2 bound.
        modus ponens i, loop |- falso.
        ex falso quodlibet.
    - match rest with
      | equal
      | above
      end.
      + ipso equal.
      + simpl ( _ < _ ) in above.
        match above with | k hk end.
        leibniz (symm hk) in recon.
        leibniz (multiplication.right.distributivity.over.addition
                    (+ d)
                    m
                    (+ k)) in recon.
        leibniz (addition.associativity
                    (m * (+ d))
                    ((+ k) * (+ d))
                    (n %. d)) in recon.
        let proof chain
          := trans recon, (symm e).
        let proof excess
          := addition.left.cancellation chain.
        leibniz (symm excess) in b.
        leibniz (addition.commutativity
                    ((+ k) * (+ d))
                    (n %. d)) in b.
        let proof reach
          := multiplication.right.order.extensivity k (+ d).
        let proof grow
          := addition.right.order.extensivity
                (n %. d)
                ((+ k) * (+ d)).
        let proof span
          := Comparable.order.transitivity
                (+ d)
                ((+ k) * (+ d))
                ((n %. d) + ((+ k) * (+ d)))
                reach
                grow.
        let proof i
          := order.strict.irreflexivity (+ d).
        simpl (~ _) in i.
        simpl Comparable.LessOrEqual in span.
        match span with
        | s1
        | s2
        end.
        * leibniz (symm s1) in b.
          modus ponens i, b |- falso.
          ex falso quodlibet.
        * let proof loop := order.strict.transitivity s2 b.
          modus ponens i, loop |- falso.
          ex falso quodlibet.
  }
  divide et impera.
  -
    ipso quotient.
  -
    leibniz quotient in recon.
    let proof chain := trans recon, (symm e).
    ipso (addition.left.cancellation chain).
Qed.

(* division.invariance *)
Theorem invariance
  : forall (n : Nat0) (d : Nat) (k : Nat),
      (((+ k) * n) /. (k * d)%n) = n /. d.
Proof.
  intros n d k.

  let proof recon
    := division.dividend.reconstruction n d.
  let proof bound
    := division.remainder.boundedness n d.

  lemma witness
  : (((n /. d) * (+ (k * d)%n)) + ((+ k) * (n %. d)) = (+ k) * n)
  /\ ((+ k) * (n %. d)) < (+ (k * d)%n).
  {
    divide et impera.
    -
      lemma facto
      : ((n /. d) * ((+ k) * (+ d))) + ((+ k) * (n %. d)) = (+ k) * n.
      {
        leibniz (multiplication.commutativity (n /. d) ((+ k) * (+ d))) in |- *.
        leibniz (multiplication.associativity (+ k) (+ d) (n /. d))     in |- *.
        leibniz (multiplication.commutativity (+ d) (n /. d))           in |- *.
        let proof dist
          := symm
                (multiplication.left.distributivity.over.addition
                    (+ k)
                    ((n /. d) * (+ d))
                    (n %. d)).
        leibniz dist, recon  in |- *.
        quod idem est.
      }
      ipso facto.
    -
      lemma facto
      : ((+ &k) * (&n %. &d)) < (+ &k) * (+ &d).
      {
        ipso (multiplication.left.order.strict.monotonicity
                k
                (n %. d)
                (+ d)
                bound).
      }
      ipso facto.
  }

  match (division.uniqueness
          ((+ k) * n)
          (k * d)%n
          (n /. d)
          ((+ k) * (n %. d))
          witness)
  with | facto _ end.
  ipso facto.
Qed.

(* division.exactness *)
Theorem exactness
  : forall (n : Nat0) (d : Nat), Divides (+ d) n -> (n /. d) * (+ d) = n.
Proof.
  intros n d h.
  simpl Divides in h.
  match h with | k hk end.

  lemma witness
  : ((k * (+ d)) + 0 = n) /\ 0 < (+ d).
  {
    divide et impera.
    - match (addition.identity (k * (+ d))) with | _ vanishing end.
      leibniz vanishing in |- *.
      leibniz (multiplication.commutativity k (+ d)) in |- *.
      ipso hk.
    - simpl ( _ < _ ) in |- *.
      exists d.
      simpl in |- *.
      quod idem est.
  }

  match (division.uniqueness n d k 0 witness) with | quotient _ end.
  leibniz quotient in |- *.
  leibniz (multiplication.commutativity k (+ d)) in |- *.
  ipso hk.
Qed.

(* division.iteration *)
Theorem iteration
  : forall (n : Nat0) (a : Nat) (b : Nat),
      ((n /. a) /. b) = (n /. (a * b)%n).
Proof.
  intros n a b.
  match (division.specification &n &a) with | e1 bound1 end.
  match (division.specification (&n /. &a) &b) with | e2 bound2 end.
  lemma product : (+ (&b * &a)%n) = (+ &b) * (+ &a).
  {
    simpl in |- *.
    quod idem est.
  }
  lemma reconstruction
    : (((&n /. &a) /. &b) * (+ (&a * &b)%n))
      + ((((&n /. &a) %. &b) * (+ &a)) + (&n %. &a))
      = &n.
  {
    leibniz (Nat.multiplication.commutativity &a &b), &product in |- *.
    leibniz <- (multiplication.associativity ((&n /. &a) /. &b) (+ &b) (+ &a)) in |- *.
    leibniz <- (addition.associativity
      ((((&n /. &a) /. &b) * (+ &b)) * (+ &a))
      (((&n /. &a) %. &b) * (+ &a))
      (&n %. &a)) in |- *.
    leibniz <- (multiplication.right.distributivity.over.addition
      (+ &a) (((&n /. &a) /. &b) * (+ &b)) ((&n /. &a) %. &b)) in |- *.
    leibniz &e2 in |- *.
    ipso &e1.
  }
  lemma bound
    : ((((&n /. &a) %. &b) * (+ &a)) + (&n %. &a)) < (+ (&a * &b)%n).
  {
    simpl ( _ < _ ) in &bound2.
    match &bound2 with | k ek end.
    lemma small : (&n %. &a) < (+ &k) * (+ &a).
    {
      let proof extension := multiplication.right.order.extensivity &k (+ &a).
      simpl ( _ <= _ ) in &extension.
      match &extension with | same | larger end.
      -
        leibniz <- &same in |- *.
        ipso &bound1.
      -
        ipso (order.strict.transitivity &bound1 &larger).
    }
    leibniz (Nat.multiplication.commutativity &a &b), &product in |- *.
    leibniz <- &ek in |- *.
    leibniz (multiplication.right.distributivity.over.addition
      (+ &a) ((&n /. &a) %. &b) (+ &k)) in |- *.
    ipso (addition.order.strict.monotonicity
      (((&n /. &a) %. &b) * (+ &a)) (&n %. &a) ((+ &k) * (+ &a)) &small).
  }
  match (division.uniqueness &n (&a * &b)%n ((&n /. &a) /. &b)
      ((((&n /. &a) %. &b) * (+ &a)) + (&n %. &a))
      (conjoin &reconstruction, &bound))
    with | quotient _ end.
  ipso (symm &quotient).
Qed.

End division. (* division *)

Module divide. (* divide *)

Module nat. (* divide.nat *)

(* [forall (d : Nat) (g : Nat), Divides (+ g) (+ d) -> Nat] *)
(* divide.nat.safe *)
Definition safe :=
  fun (d : Nat) (g : Nat) (h : Divides (+ g) (+ d)) .
    match (+ d) /. g as q
    with (* the Zero branch is never reachable *)
    | 0    => fun (n : ~ (0 = 0)) . match n (refl 0) return Nat with end
    | + q' => fun (_ : ~ ((+ q') = 0)) . q'
    end (division.nat.quotient.positivity d g h).

Module safe. (* divide.nat.safe *)

(* divide.nat.safe.specification *)
Theorem specification
  : forall (d : Nat) (g : Nat) (h : Divides (+ g) (+ d)),
      (+ (divide.nat.safe d g h)) = (+ d) /. g.
Proof.
  intros d g h.
  simpl divide.nat.safe in |- *.
  let n
    := division.nat.quotient.positivity d g h in |- *.
  let proof n
    := &n.
  extro &n.
  match ((+ d) /. g) with | | q' end.
  - intro n.
    modus ponens n, (refl 0) |- f.
    ex f quodlibet.
  - intro n.
    quod idem est.
Qed.

(* divide.nat.safe.congruence *)
Theorem congruence
  : forall (d1 : Nat) (g1 : Nat) (h1 : Divides (+ g1) (+ d1))
      (d2 : Nat) (g2 : Nat) (h2 : Divides (+ g2) (+ d2)),
      (+ d1) /. g1 = (+ d2) /. g2
      -> divide.nat.safe d1 g1 h1 = divide.nat.safe d2 g2 h2.
Proof.
  intros d1 g1 h1 d2 g2 h2 e.
  let proof s1 := divide.nat.safe.specification d1 g1 h1.
  let proof s2 := divide.nat.safe.specification d2 g2 h2.
  leibniz e in s1.
  symm in s2.
  let proof full := trans s1, s2.
  ipso (positive.injectivity full).
Qed.

End safe. (* divide.nat.safe *)

End nat. (* divide.nat *)

End divide. (* divide *)

Module modulo. (* modulo *)

(* modulo.homogeneity *)
Theorem homogeneity
  : forall (n : Nat0) (d : Nat) (k : Nat),
      (((+ k) * n) %. (k * d)%n) = (+ k) * (n %. d).
Proof.
  intros n d k.

  let proof recon
    := division.dividend.reconstruction n d.
  let proof bound
    := division.remainder.boundedness n d.

  lemma witness
  : (((n /. d) * (+ (k * d)%n)) + ((+ k) * (n %. d)) = (+ k) * n)
  /\ ((+ k) * (n %. d)) < (+ (k * d)%n).
  {
    divide et impera.
    - lemma facto
      : ((&n /. &d) * ((+ &k) * (+ &d))) + ((+ &k) * (&n %. &d)) = (+ &k) * &n.
      {
        leibniz (multiplication.commutativity (n /. d) ((+ k) * (+ d))) in |- *.
        leibniz (multiplication.associativity (+ k) (+ d) (n /. d))     in |- *.
        leibniz (multiplication.commutativity (+ d) (n /. d))           in |- *.
        let proof dist := symm (multiplication
                                  .left
                                  .distributivity.over.addition
                                    (+ k)
                                    ((n /. d) * (+ d))
                                    (n %. d)).
        leibniz dist  in |- *.
        leibniz recon in |- *.
        quod idem est.
      }
      ipso facto.
    - lemma facto
      : ((+ &k) * (&n %. &d)) < (+ &k) * (+ &d).
      {
        ipso (multiplication.left.order.strict.monotonicity k (n %. d) (+ d) bound).
      }
      ipso facto.
  }

  match (division.uniqueness
          ((+ k) * n)
          (k * d)%n
          (n /. d)
          ((+ k) * (n %. d))
          witness)
  with | _ facto end.
  ipso facto.
Qed.

(* modulo.identity *)
Theorem identity : forall (n : Nat0) (d : Nat), n < + d -> n %. d = n.
Proof.
  intros n d h.
  lemma witness : (0 * (+ &d)) + &n = &n /\ &n < + &d.
  {
    divide et impera.
    - simpl in |- *.
      quod idem est.
    - ipso &h.
  }
  match (division.uniqueness &n &d 0 &n &witness) with | _ facto end.
  ipso facto.
Qed.

Module sum. (* modulo.sum *)

Module left. (* modulo.sum.left *)

(* modulo.sum.left.absorption *)
Theorem absorption
  : forall (a : Nat0) (b : Nat0) (d : Nat), ((a %. d) + b) %. d = (a + b) %. d.
Proof.
  intros a b d.
  lemma witness
    : ((&a /. &d + (&a %. &d + &b) /. &d) * (+ &d)) + (&a %. &d + &b) %. &d = &a + &b
      /\ (&a %. &d + &b) %. &d < + &d.
  {
    divide et impera.
    - leibniz
        (multiplication.right.distributivity.over.addition
          (+ &d) (&a /. &d) ((&a %. &d + &b) /. &d)),
        (addition.associativity
          ((&a /. &d) * (+ &d)) (((&a %. &d + &b) /. &d) * (+ &d))
          ((&a %. &d + &b) %. &d)),
        (division.dividend.reconstruction (&a %. &d + &b) &d),
        <- (addition.associativity ((&a /. &d) * (+ &d)) (&a %. &d) &b),
        (division.dividend.reconstruction &a &d)
        in |- *.
      quod idem est.
    - ipso (division.remainder.boundedness (&a %. &d + &b) &d).
  }
  match (division.uniqueness
          (&a + &b) &d (&a /. &d + (&a %. &d + &b) /. &d) ((&a %. &d + &b) %. &d)
          &witness)
  with | _ facto end.
  ipso (symm &facto).
Qed.

End left. (* modulo.sum.left *)

Module right. (* modulo.sum.right *)

(* modulo.sum.right.absorption *)
Theorem absorption
  : forall (a : Nat0) (b : Nat0) (d : Nat), (a + (b %. d)) %. d = (a + b) %. d.
Proof.
  intros a b d.
  leibniz
    (addition.commutativity &a (&b %. &d)),
    (modulo.sum.left.absorption &b &a &d),
    (addition.commutativity &b &a)
    in |- *.
  quod idem est.
Qed.

End right. (* modulo.sum.right *)

End sum. (* modulo.sum *)

Module product. (* modulo.product *)

Module left. (* modulo.product.left *)

(* modulo.product.left.absorption *)
Theorem absorption
  : forall (a : Nat0) (b : Nat0) (d : Nat), ((a %. d) * b) %. d = (a * b) %. d.
Proof.
  intros a b d.
  lemma witness
    : ((&a /. &d * &b + (&a %. &d * &b) /. &d) * (+ &d)) + (&a %. &d * &b) %. &d = &a * &b
      /\ (&a %. &d * &b) %. &d < + &d.
  {
    divide et impera.
    - leibniz
        (multiplication.right.distributivity.over.addition
          (+ &d) (&a /. &d * &b) ((&a %. &d * &b) /. &d)),
        (addition.associativity
          ((&a /. &d * &b) * (+ &d)) (((&a %. &d * &b) /. &d) * (+ &d))
          ((&a %. &d * &b) %. &d)),
        (division.dividend.reconstruction (&a %. &d * &b) &d),
        (multiplication.associativity (&a /. &d) &b (+ &d)),
        (multiplication.commutativity &b (+ &d)),
        <- (multiplication.associativity (&a /. &d) (+ &d) &b),
        <- (multiplication.right.distributivity.over.addition
          &b ((&a /. &d) * (+ &d)) (&a %. &d)),
        (division.dividend.reconstruction &a &d)
        in |- *.
      quod idem est.
    - ipso (division.remainder.boundedness (&a %. &d * &b) &d).
  }
  match (division.uniqueness
          (&a * &b) &d (&a /. &d * &b + (&a %. &d * &b) /. &d) ((&a %. &d * &b) %. &d)
          &witness)
  with | _ facto end.
  ipso (symm &facto).
Qed.

End left. (* modulo.product.left *)

Module right. (* modulo.product.right *)

(* modulo.product.right.absorption *)
Theorem absorption
  : forall (a : Nat0) (b : Nat0) (d : Nat), (a * (b %. d)) %. d = (a * b) %. d.
Proof.
  intros a b d.
  leibniz
    (multiplication.commutativity &a (&b %. &d)),
    (modulo.product.left.absorption &b &a &d),
    (multiplication.commutativity &b &a)
    in |- *.
  quod idem est.
Qed.

End right. (* modulo.product.right *)

End product. (* modulo.product *)

End modulo. (* modulo *)

Module divisibility. (* divisibility *)

(* divisibility.reflexivity *)
Theorem reflexivity : forall (n : Nat0), Divides n n.
Proof.
  intros n.
  simpl Divides in |- *.
  exists (+ Nat.One).
  ipso (multiplication.right.identity n).
Qed.

(* divisibility.transitivity *)
Theorem transitivity
  : forall {l : Nat0} {m : Nat0} {n : Nat0},
      Divides l m -> Divides m n -> Divides l n.
Proof.
  intros l m n h1 h2.
  simpl Divides in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  simpl Divides in |- *.
  exists (k1 * k2).
  leibniz <- (multiplication.associativity l k1 k2) in |- *.
  leibniz -> e1 in |- *.
  ipso e2.
Qed.

(* divisibility.antisymmetry *)
Theorem antisymmetry
  : forall {m : Nat0} {n : Nat0}, Divides m n -> Divides n m -> m = n.
Proof.
  intros m n h1 h2.
  simpl Divides in h1, h2.
  match h1 with | k e1 end.
  match h2 with | j e2 end.
  match m with | | p end.
  - simpl in e1.
    ipso e1.
  - let proof e1' := symm e1.
    leibniz e1' in e2.
    match k with
    |
    | k'
    end.
    + simpl in e2.
      ex e2 quodlibet.
    + match j with
      |
      | j'
      end.
      * simpl in e2.
        ex e2 quodlibet.
      * simpl in e2.

        let proof e3
          := positive.injectivity e2.
        leibniz (Nat.multiplication.associativity p k' j') in e3.

        let proof c
          := Nat.multiplication.commutativity Nat.One p.
        simpl in c.

        let proof e4
          := trans e3, c.

        let proof e5
          := Nat.multiplication.left.cancellation e4.

        let proof f
          := Nat.multiplication.identity.factorization e5.
        match f with
        | ek ej
        end.

        leibniz ek in e1.
        leibniz (multiplication.right.identity (+ p)) in e1.

        ipso e1.
Qed.

(* divisibility.bottom *)
Theorem bottom : forall (n : Nat0), Divides (+ Nat.One) n.
Proof.
  intros n.
  simpl Divides in |- *.
  exists n.
  ipso (multiplication.left.identity n).
Qed.

(* divisibility.top *)
Theorem top : forall (n : Nat0), Divides n 0.
Proof.
  intros n.
  simpl Divides in |- *.
  exists 0.
  leibniz (multiplication.commutativity n 0) in |- *.
  simpl in |- *.
  quod idem est.
Qed.

Module addition. (* divisibility.addition *)

(* divisibility.addition.closure *)
Theorem closure
  : forall {d : Nat0} {m : Nat0} {n : Nat0},
      Divides d m -> Divides d n -> Divides d (m + n).
Proof.
  intros d m n h1 h2.
  simpl Divides in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  simpl Divides in |- *.
  exists (k1 + k2).
  leibniz (multiplication.left.distributivity.over.addition d k1 k2) in |- *.
  leibniz e1 in |- *.
  leibniz e2 in |- *.
  quod idem est.
Qed.

(* The quotients are what the subtraction happens on, so the witness is
 * [k2 - k1] and the work is showing that [k1] is not the larger.
 *)
(* divisibility.addition.cancellation *)
Theorem cancellation
  : forall {d : Nat0} {m : Nat0} {n : Nat0},
      Divides d m -> Divides d (m + n) -> Divides d n.
Proof.
  intros d m n h1 h2.
  simpl Divides in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  match d with
  |
  | c
  end.
  - match (multiplication.annihilation k1) with | z1 z2 end.
    leibniz z1 in e1.
    match (multiplication.annihilation k2) with | w1 w2 end.
    leibniz w1 in e2.
    leibniz <- e1 in e2.
    match (addition.identity n) with | i1 i2 end.
    leibniz i1 in e2.
    leibniz <- e2 in |- *.
    ipso (divisibility.top 0).
  - match (Comparable.order.totality k1 k2) with
    | le
    | ge
    end.
    + simpl Divides in |- *.
      exists (saturating_sub k2 k1).
      let proof s
        := subtraction.saturating.specification &le.
      let proof dist
        := multiplication
            .left
            .distributivity.over.addition
                (+ c) k1 (saturating_sub k2 k1).
      leibniz s, e1, e2 in dist.
      symm in dist.
      ipso (addition.left.cancellation dist).
    + simpl Comparable.LessOrEqual in ge.
      match &ge with
      | eq
      | lt
      end.
      * leibniz &eq in e2.
        leibniz &e1 in e2.
        match (addition.identity m) with | i1 i2 end.
        let proof e3
          := trans i2, e2.
        let proof e4
          := addition.left.cancellation e3.
        leibniz <- e4 in |- *.
        ipso (divisibility.top (+ c)).
      * let proof mono
          := multiplication
              .left
              .order.strict.monotonicity c k2 k1 &lt.
        leibniz e1, e2 in mono.
        simpl ( _ < _ ) in mono.
        match mono with | j ej end.
        leibniz (addition.associativity m n (+ j)) in ej.
        match (addition.identity m) with | i1 i2 end.
        symm in i2.
        let proof e3
          := trans ej, i2.
        let proof e4
          := addition.left.cancellation e3.
        let proof pos
          := addition.right.order.positivity n j.
        leibniz e4 in pos.
        ipso (Falsum.elimination
                (Divides (+ c) n)
                (order.strict.irreflexivity 0 pos)).
Qed.

End addition. (* divisibility.addition *)

Module multiplication. (* divisibility.multiplication *)

(* divisibility.multiplication.closure *)
Theorem closure
  : forall (d : Nat0) (m : Nat0) (n : Nat0),
      Divides d m -> Divides d (m * n).
Proof.
  intros d m n h.
  simpl Divides in h.
  match h with | k e end.
  simpl Divides in |- *.
  exists (k * n).
  leibniz <- (multiplication.associativity d k n) in |- *.
  leibniz e in |- *.
  quod idem est.
Qed.

End multiplication. (* divisibility.multiplication *)

(* divisibility.remainder *)
Theorem remainder
  : forall (n : Nat0) (d : Nat), Divides (+ d) n <-> n %. d = 0.
Proof.
  intros n d.
  divide et impera.
  - intro h.
    simpl Divides in h.
    match h with | k hk end.
    lemma witness
    : ((k * (+ d)) + 0 = n) /\ 0 < (+ d).
    {
      divide et impera.
      - match (addition.identity (k * (+ d))) with | _ vanishing end.
        leibniz vanishing in |- *.
        leibniz (multiplication.commutativity k (+ d)) in |- *.
        ipso hk.
      - simpl ( _ < _ ) in |- *.
        exists d.
        simpl in |- *.
        quod idem est.
    }
    match (division.uniqueness n d k 0 witness) with | _ rest end.
    ipso rest.
  - intro e.
    simpl Divides in |- *.
    exists (n /. d).
    let proof r := division.dividend.reconstruction n d.
    leibniz e in r.
    match (addition.identity ((n /. d) * (+ d))) with | _ vanishing end.
    leibniz vanishing in r.
    leibniz (multiplication.commutativity (+ d) (n /. d)) in |- *.
    ipso r.
Qed.

(* divisibility.reflection *)
Theorem reflection
  : forall (d : Nat0) (n : Nat0), divides d n = true <-> Divides d n.
Proof.
  intros d n.
  match d with | | p end; simpl divides in |- *.
  - divide et impera.
    + intro e.
      modus aequans (Comparable.comparison.equality.reflection n 0), e |- z.
      simpl Divides in |- *.
      exists 0.
      leibniz z in |- *.
      simpl in |- *.
      quod idem est.
    + intro h.
      simpl Divides in h.
      match h with | k hk end.
      simpl in hk.
      match (Comparable.comparison.equality.reflection n 0) with | _ back end.
      ipso (back (Identity.symmetry hk)).
  - ipso (Biconditional.transitivity
            (Comparable.comparison.equality.reflection (n %. p) 0)
            (Biconditional.symmetry (divisibility.remainder n p))).
Qed.

(* divisibility.bound *)
Theorem bound
  : forall (d : Nat0) (n : Nat), Divides d (+ n) -> d <= + n.
Proof.
  intros d n h.
  simpl Divides in h.
  match h with | k e end.
  match k with | | k' end.
  - match d with | | p end; simpl in e; ex e quodlibet.
  - leibniz <- e in |- *.
    leibniz (multiplication.commutativity d (+ k')) in |- *.
    ipso (multiplication.right.order.extensivity k' d).
Qed.

End divisibility. (* divisibility *)


Module gcd. (* gcd *)

Local Open Scope jw_product_scope.

(* gcd.zero *)
Theorem zero : forall (a : Nat0), gcd a 0 = a.
Proof.
  intros a.
  simpl in |- *.
  quod idem est.
Qed.

(* The two sides of [recurrence] run on different fuels, so it rests on
 * [sufficiency]: any fuel at least [b] gives the same answer.
 *)
Module fuel. (* gcd.fuel *)

(* gcd.fuel.zero *)
Lemma zero : forall (f : Nat) (a : Nat0), gcd_with_fuel f a 0 = a.
Proof.
  intros f a.
  match f with | | f' end; simpl in |- *; quod idem est.
Qed.

(* Fuel [One] is only ever reached with nothing left to divide. *)
(* gcd.fuel.exhaustion *)
Lemma exhaustion
  : forall (x : Nat0) (q : Nat), x < + q -> + q <= + Nat.One -> x = 0.
Proof.
  intros x q hx hq.
  lemma below : x < + Nat.One.
  {
    simpl LessOrEqual in &hq.
    match &hq with | e | l end.
    - leibniz <- &e in |- *.
      ipso &hx.
    - ipso (order.strict.transitivity &hx &l).
  }
  let proof d := modus aequans (order.discreteness &x 0), &below.
  simpl LessOrEqual in &d.
  match &d with | e | l end.
  - ipso &e.
  - simpl LessThan in &l.
    match &l with | k e end.
    match &x with | | x' end.
    + quod idem est.
    + simpl in &e.
      ex &e quodlibet.
Qed.

(* One step of Euclid keeps the second argument within the remaining fuel. *)
(* gcd.fuel.bound *)
Lemma bound
  : forall (x : Nat0) (q : Nat) (f : Nat),
      x < + q -> + q <= + (Nat.Successor f) -> x <= + f.
Proof.
  intros x q f hx hq.
  lemma below : x < + (Nat.Successor f).
  {
    simpl LessOrEqual in &hq.
    match &hq with | e | l end.
    - leibniz <- &e in |- *.
      ipso &hx.
    - ipso (order.strict.transitivity &hx &l).
  }
  lemma sum : (+ f) + (+ Nat.One) = + (Nat.Successor f).
  {
    leibniz (addition.commutativity (+ &f) (+ Nat.One)) in |- *.
    simpl in |- *.
    quod idem est.
  }
  leibniz <- &sum in &below.
  ipso (modus aequans (order.discreteness &x (+ &f)), &below).
Qed.

(* gcd.fuel.sufficiency *)
Lemma sufficiency
  : forall (f : Nat) (g : Nat) (a : Nat0) (b : Nat0),
      b <= + f -> b <= + g -> gcd_with_fuel f a b = gcd_with_fuel g a b.
Proof.
  intros f.
  match f with | | f' by IH end per Nat.induction.
  -
    intros g a b hf hg.
    match b with | | q end.
    +
      leibniz (fuel.zero Nat.One &a), (fuel.zero &g &a) in |- *.
      quod idem est.
    +
      lemma r : (&a %. &q) = 0.
      {
        ipso (fuel.exhaustion (&a %. &q) &q (division.remainder.boundedness &a &q) &hf).
      }
      match g with | | g' end.
      * quod idem est.
      * simpl in |- *.
        leibniz &r, (fuel.zero &g' (+ &q)) in |- *.
        quod idem est.
  -
    intros g a b hf hg.
    match b with | | q end.
    +
      leibniz (fuel.zero (Nat.Successor &f') &a), (fuel.zero &g &a) in |- *.
      quod idem est.
    +
      match g with | | g' end.
      *
        lemma r : (&a %. &q) = 0.
        {
          ipso (fuel.exhaustion (&a %. &q) &q (division.remainder.boundedness &a &q) &hg).
        }
        simpl in |- *.
        leibniz &r, (fuel.zero &f' (+ &q)) in |- *.
        quod idem est.
      *
        simpl in |- *.
        ipso (&IH &g' (+ &q) (&a %. &q)
                (fuel.bound (&a %. &q) &q &f' (division.remainder.boundedness &a &q) &hf)
                (fuel.bound (&a %. &q) &q &g' (division.remainder.boundedness &a &q) &hg)).
Qed.

End fuel. (* gcd.fuel *)

(* gcd.recurrence *)
Theorem recurrence
  : forall (a : Nat0) (q : Nat), gcd a (+ q) = gcd (+ q) ((a %. q)).
Proof.
  intros a q.
  match q with | | q' end.
  -
    lemma r : (&a %. Nat.One) = 0.
    {
      ipso (fuel.exhaustion (&a %. Nat.One) Nat.One
              (division.remainder.boundedness &a Nat.One)
              (disjoin (refl _), _)).
    }
    leibniz &r in |- *.
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    match (&a %. Nat.Successor &q') with | | r end |- E.
    +
      leibniz (fuel.zero &q' (+ Nat.Successor &q')), (zero (+ Nat.Successor &q')) in |- *.
      quod idem est.
    +
      simpl in |- *.
      let proof B := division.remainder.boundedness &a (Nat.Successor &q').
      leibniz &E in &B.
      ipso (fuel.sufficiency &q' &r (+ Nat.Successor &q') (+ &r)
              (fuel.bound (+ &r) (Nat.Successor &q') &q' &B
                (disjoin (refl _), _))
              (disjoin (refl _), _)).
Qed.

(* gcd.divisibility *)
Theorem divisibility
  : forall (b : Nat0) (a : Nat0),
      Divides (gcd a b) a /\ Divides (gcd a b) b.
Proof.
  intros b.
  lemma descent
  : Descent.Step
      (<)
      (fun (c : Nat0) . forall (a : Nat0), Divides (gcd a c) a /\ Divides (gcd a c) c).
  {
    intros c recurse a.
    match c with
    |
    | q
    end.
    + leibniz (gcd.zero a) in |- *.
      divide et impera.
      * ipso (divisibility.reflexivity a).
      * ipso (divisibility.top a).
    + leibniz (gcd.recurrence a q) in |- *.
      match (recurse
              ((a %. q))
              (division.remainder.boundedness a q) (+ q))
      with
      | d1 d2
      end.
      divide et impera.
      * match (division.specification a q)
        with
        | s1 s2
        end.
        let proof hm
          := divisibility.multiplication.closure
                (gcd (+ q) ((a %. q)))
                (+ q)
                ((a /. q))
                d1.
        leibniz (multiplication.commutativity (+ q) ((a /. q))) in hm.
        let proof ha
          := divisibility.addition.closure hm d2.
        leibniz s1 in ha.
        ipso ha.
      * ipso d1.
  }
  ipso (Accessible.recursion &descent &b (order.strict.wellfoundedness &b)).
Qed.

Module left. (* gcd.left *)

(* gcd.left.divisibility *)
Theorem divisibility
  : forall (a : Nat0) (b : Nat0), Divides (gcd a b) a.
Proof.
  intros a b.
  match (gcd.divisibility b a) with | h1 h2 end.
  ipso h1.
Qed.

Module distributivity. (* gcd.left.distributivity *)

(* gcd.left.distributivity.multiplication *)
Theorem multiplication
  : forall (k : Nat) (b : Nat0) (a : Nat0),
      (+ k) * gcd a b = gcd ((+ k) * a) ((+ k) * b).
Proof.
  intros k b.
  lemma descent
    : Descent.Step
        (<)
        (fun (c : Nat0) . forall (a : Nat0), (+ &k) * gcd a c = gcd ((+ &k) * a) ((+ &k) * c)).
  {
    intros c recurse a.
    match c with
    |
    | q
    end.
    + leibniz (gcd.zero a) in |- *.
      lemma facto
      : (+ &k) * &a = gcd ((+ &k) * &a) 0.
      {
        leibniz (gcd.zero ((+ k) * a)) in |- *.
        quod idem est.
      }
      ipso facto.
    + leibniz (gcd.recurrence a q) in |- *.
      lemma facto
      : (+ &k) * gcd (+ &q) (&a %. &q) = gcd ((+ &k) * &a) (+ (&k * &q)%n).
      {
        leibniz (gcd.recurrence ((+ k) * a) (k * q)%n) in |- *.
        leibniz (modulo.homogeneity a q k) in |- *.
        lemma facto
        : (+ &k) * gcd (+ &q) (&a %. &q)
        = gcd ((+ &k) * (+ &q)) ((+ &k) * (&a %. &q)).
        {
          ipso (recurse ((a %. q)) (division.remainder.boundedness a q) (+ q)).
        }
        ipso facto.
      }
      ipso facto.
  }
  ipso (Accessible.recursion &descent &b (order.strict.wellfoundedness &b)).
Qed.

End distributivity. (* gcd.left.distributivity *)

End left. (* gcd.left *)

Module right. (* gcd.right *)

(* gcd.right.divisibility *)
Theorem divisibility
  : forall (a : Nat0) (b : Nat0), Divides (gcd a b) b.
Proof.
  intros a b.
  match (gcd.divisibility b a) with | h1 h2 end.
  ipso h2.
Qed.

End right. (* gcd.right *)

(* gcd.universality *)
Theorem universality
  : forall (b : Nat0) (a : Nat0) (d : Nat0),
      Divides d a -> Divides d b -> Divides d (gcd a b).
Proof.
  intros b.
  lemma descent
    : Descent.Step
        (<)
        (fun (c : Nat0) . forall (a : Nat0) (d : Nat0), Divides d a -> Divides d c -> Divides d (gcd a c)).
  {
    intros c recurse a d h1 h2.
    match c with
    |
    | q
    end.
    + leibniz (gcd.zero a) in |- *.
      ipso h1.
    + leibniz (gcd.recurrence a q) in |- *.
      lemma remainder : Divides d (a %. q).
      {
        match (division.specification a q) with | s1 s2 end.
        leibniz (symm s1) in h1.
        let proof hm
          := divisibility.multiplication.closure
                d
                (+ q)
                ((a /. q))
                h2.
        leibniz (multiplication.commutativity (+ q) ((a /. q))) in hm.
        ipso (divisibility.addition.cancellation hm h1).
      }
      let proof below
        := recurse
            ((a %. q))
            (division.remainder.boundedness a q)
            (+ q)
            d
            h2.
      ipso (modus ponens below, remainder).
  }
  ipso (Accessible.recursion &descent &b (order.strict.wellfoundedness &b)).
Qed.

(* gcd.commutativity *)
Theorem commutativity
  : forall (a : Nat0) (b : Nat0), gcd a b = gcd b a.
Proof.
  intros a b.
  ipso (divisibility.antisymmetry
          (gcd.universality
            a b
            (gcd a b)
            (gcd
              .right.divisibility a b)
            (gcd
              .left.divisibility  a b))
          (gcd.universality
            b a
            (gcd b a)
            (gcd
              .right.divisibility b a)
            (gcd
              .left.divisibility  b a))).
Qed.

Module multiplication. (* gcd.multiplication *)

(* gcd.multiplication.cancellation *)
Theorem cancellation
  : forall (p : Nat0) (q : Nat0) (r : Nat0),
      Divides p (q * r) -> gcd p q = (+ Nat.One) -> Divides p r.
Proof.
  intros p q r h unity.
  match r with
  |
  | s
  end.
  - ipso (divisibility.top p).
  - lemma scaled
    : gcd ((+ s) * p) ((+ s) * q) = (+ s).
    {
      let proof dist
        := gcd.left.distributivity.multiplication s q p.
      leibniz unity in dist.
      leibniz (multiplication.right.identity (+ s)) in dist.
      symm in dist.
      ipso dist.
    }
    let proof hp
      := divisibility.multiplication.closure
            p p (+ s)
            (divisibility.reflexivity p).
    leibniz (multiplication.commutativity p (+ s)) in hp.
    leibniz (multiplication.commutativity q (+ s)) in h.
    let proof u
      := gcd.universality
            ((+ s) * q)
            ((+ s) * p)
            p hp h.
    leibniz scaled in u.
    ipso u.
Qed.

End multiplication. (* gcd.multiplication *)

(* [gcd] with its [+] taken off. [gcd a (+ q)] is never [0], so the [0] arm
 * is never taken; it answers [Nat.One], not [q], so that the arm reads the
 * same whatever the arguments, which [recurrence] needs.
 *)
(* [Nat0 -> Nat -> Nat] *)
(* gcd.nat *)
Definition nat := fun (a : Nat0) (q : Nat) .
  match gcd a (+ q) with
  | 0   => Nat.One
  | + g => g
  end.

Module nat. (* gcd.nat *)

(* gcd.nat.zero *)
Theorem zero
  : forall (a : Nat0) (q : Nat), (a %. q) = 0 -> gcd.nat a q = q.
Proof.
  intros a q e.
  simpl gcd.nat in |- *.
  leibniz (gcd.recurrence a q), e, (gcd.zero (+ q)) in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* gcd.nat.recurrence *)
Theorem recurrence
  : forall (a : Nat0) (q : Nat) (r : Nat),
      (a %. q) = + r -> gcd.nat a q = gcd.nat (+ q) r.
Proof.
  intros a q r e.
  simpl gcd.nat in |- *.
  leibniz (gcd.recurrence a q), e in |- *.
  quod idem est.
Qed.

(* gcd.nat.specification *)
Theorem specification
  : forall (q : Nat) (a : Nat0), gcd a (+ q) = + (gcd.nat a q).
Proof.
  intros q.
  lemma descent
  : Descent.Step
    (<)%n
    (fun (c : Nat) . forall (a : Nat0), gcd a (+ c) = + (gcd.nat a c)).
  {
    intros c recurse a.
    leibniz (gcd.recurrence a c) in |- *.
    match (a %. c) with
    |
    | r
    end |- e.
    + leibniz (gcd.zero (+ c)) in |- *.
      leibniz (gcd.nat.zero a c e) in |- *.
      quod idem est.
    + leibniz (gcd.nat.recurrence a c r e) in |- *.
      let proof b
        := division.remainder.boundedness a c.
      leibniz e in b.
      modus aequans
        (positive.order.embedding r c),
        b
      |- lt.
      ipso (recurse r &lt (+ c)).
  }
  ipso (Accessible.recursion &descent &q (WellFounded.accessibility &q)).
Qed.

Module left. (* gcd.nat.left *)

(* gcd.nat.left.divisibility *)
Theorem divisibility
  : forall (a : Nat0) (q : Nat), Divides (+ (gcd.nat a q)) a.
Proof.
  intros a q.
  let proof h := gcd.left.divisibility a (+ q).
  leibniz (gcd.nat.specification q a) in h.
  ipso h.
Qed.

Module distributivity. (* gcd.nat.left.distributivity *)

(* gcd.nat.left.distributivity.multiplication *)
Theorem multiplication
  : forall (k : Nat) (q : Nat) (a : Nat0),
      (k * gcd.nat a q)%n = gcd.nat ((+ k) * a) (k * q)%n.
Proof.
  intros k q a.
  let proof h
    := gcd.left.distributivity.multiplication k (+ q) a.
  leibniz (gcd.nat.specification q a) in h.
  let proof h
    : (+ k) * (+ (gcd.nat a q)) = gcd ((+ k) * a) (+ (k * q)%n)
    := &h.
  leibniz (gcd.nat.specification (k * q)%n ((+ k) * a)) in h.
  let proof h
    : (+ (k * gcd.nat a q)%n) = (+ (gcd.nat ((+ k) * a) (k * q)%n))
    := &h.
  ipso (positive.injectivity h).
Qed.

End distributivity. (* gcd.nat.left.distributivity *)

End left. (* gcd.nat.left *)

Module right. (* gcd.nat.right *)

(* gcd.nat.right.divisibility *)
Theorem divisibility
  : forall (a : Nat0) (q : Nat), Divides (+ (gcd.nat a q)) (+ q).
Proof.
  intros a q.
  let proof h := gcd.right.divisibility a (+ q).
  leibniz (gcd.nat.specification q a) in h.
  ipso h.
Qed.

(* gcd.nat.right.annihilation *)
Theorem annihilation
  : forall (a : Nat0), gcd.nat a Nat.One = Nat.One.
Proof.
  intro a.
  let proof down := gcd.nat.right.divisibility a Nat.One.
  let proof up := divisibility.bottom (+ (gcd.nat a Nat.One)).
  let proof e := divisibility.antisymmetry down up.
  ipso (positive.injectivity e).
Qed.

End right. (* gcd.nat.right *)

(* gcd.nat.divisibility *)
Theorem divisibility
  : forall (a : Nat0) (q : Nat),
      Divides (+ (gcd.nat a q)) a /\ Divides (+ (gcd.nat a q)) (+ q).
Proof.
  intros a q.
  divide et impera.
  - ipso (gcd.nat.left.divisibility  a q).
  - ipso (gcd.nat.right.divisibility a q).
Qed.

(* gcd.nat.exhaustiveness *)
Theorem exhaustiveness
  : forall (a : Nat0) (q : Nat),
      gcd.nat
        (a /. (gcd.nat a q))
        (divide.nat.safe
          q (gcd.nat a q)
          (gcd.nat.right.divisibility a q))
      = Nat.One.
Proof.
  intros a q.
  lemma top
  : (+ (gcd.nat a q)) * (a /. (gcd.nat a q)) = a.
  {
    let proof e
      := division.exactness
            a (gcd.nat a q)
            (gcd.nat.left.divisibility a q).
    leibniz (multiplication.commutativity
                (+ (gcd.nat a q))
                (a /. (gcd.nat a q))) in |- *.
    ipso e.
  }
  lemma bottom
  : (gcd.nat a q * divide.nat.safe q (gcd.nat a q) (gcd.nat.right.divisibility a q))%n
  = q.
  {
    let proof s
      := divide.nat.safe.specification
            q (gcd.nat a q)
            (gcd.nat.right.divisibility a q).
    let proof e
      := division.exactness
            (+ q) (gcd.nat a q)
            (gcd.nat.right.divisibility a q).
    leibniz (symm s) in e.
    let proof e
      := positive.injectivity e.
    leibniz
      (Nat.multiplication.commutativity
          (gcd.nat a q)
          (divide.nat.safe q (gcd.nat a q) (gcd.nat.right.divisibility a q))) in |- *.
    ipso e.
  }
  let proof dist
    := gcd.nat.left.distributivity.multiplication
          (gcd.nat a q)
          (divide.nat.safe q (gcd.nat a q) (gcd.nat.right.divisibility a q))
          (a /. (gcd.nat a q)).
  leibniz top, bottom    in dist.
  match (Nat
    .multiplication
    .identity (gcd.nat a q))
  with
  | _ unit
  end.
  let proof chain := trans dist, (symm unit).
  match (Nat
    .multiplication.cancellativity
        (gcd.nat a q)
        (gcd.nat
            (a /. (gcd.nat a q))
            (divide.nat.safe
                q (gcd.nat a q)
                (gcd.nat.right.divisibility a q)))
        Nat.One)
  with
  | cancel _
  end.
  ipso (cancel chain).
Qed.

End nat. (* gcd.nat *)

Local Close Scope jw_product_scope.

End gcd. (* gcd *)

Module coprimality. (* coprimality *)

(* coprimality.reflection *)
Theorem reflection
  : forall (a : Nat0) (b : Nat0), coprime a b = true <-> Coprime a b.
Proof.
  intros a b.
  simpl coprime, Coprime in |- *.
  ipso (Comparable.comparison.equality.reflection (gcd a b) (+ Nat.One)).
Qed.

End coprimality. (* coprimality *)

Module trial. (* trial *)

(* trial.specification *)
Theorem specification
  : forall (n : Nat0) (d : Nat),
      trial n d = true
      <-> forsome (e : Nat), (e <= d)%n /\ Divides (+ (Nat.Successor e)) n.
Proof.
  intros n d.
  match d with | | d' by IH end per Nat.induction.
  - simpl trial in |- *.
    divide et impera.
    + intro h.
      modus aequans (divisibility.reflection (+ (Nat.Successor Nat.One)) n), h |- dv.
      exists Nat.One.
      divide et impera.
      * ipso (disjoin (refl Nat.One), _).
      * ipso dv.
    + intro h.
      match h with | e he end.
      match he with | bounded dv end.
      simpl ( _ <= _ )%n in bounded.
      match bounded with | same | below end.
      * leibniz same in dv.
        match (divisibility.reflection (+ (Nat.Successor Nat.One)) n) with | _ back end.
        ipso (back dv).
      * simpl ( _ < _ )%n in below.
        match below with | k ek end.
        match e with | | e' end; simpl in ek; ex ek quodlibet.
  - simpl trial in |- *.
    divide et impera.
    + intro h.
      match (divides (+ (Nat.Successor (Nat.Successor d'))) n) with | | end |- D.
      * modus aequans
          (divisibility.reflection (+ (Nat.Successor (Nat.Successor d'))) n), D
        |- dv.
        exists (Nat.Successor d').
        divide et impera.
        -- ipso (disjoin (refl (Nat.Successor d')), _).
        -- ipso dv.
      * simpl in h.
        modus aequans IH, h |- w.
        match w with | e he end.
        match he with | bounded dv end.
        match (Nat.order.discreteness e d') with | _ back end.
        exists e.
        divide et impera.
        -- ipso (disjoin _, (back bounded)).
        -- ipso dv.
    + intro h.
      match h with | e he end.
      match he with | bounded dv end.
      simpl ( _ <= _ )%n in bounded.
      match bounded with | same | below end.
      * leibniz same in dv.
        match (divisibility.reflection (+ (Nat.Successor (Nat.Successor d'))) n) with
        | _ back
        end.
        leibniz (back dv) in |- *.
        simpl in |- *.
        quod idem est.
      * match (Nat.order.discreteness e d') with | forth _ end.
        match IH with | _ back end.
        lemma rest : trial n d' = true.
        {
          ipso (back (Exists.introduction e (conjoin (forth below), dv))).
        }
        match (divides (+ (Nat.Successor (Nat.Successor d'))) n) with | | end;
          simpl in |- *.
        -- quod idem est.
        -- ipso &rest.
Qed.

End trial. (* trial *)

Module compositeness. (* compositeness *)

(* compositeness.reflection *)
Theorem reflection : forall (n : Nat0), is_composite n = true <-> Composite n.
Proof.
  intros n.
  match n with | | p end.
  - simpl is_composite in |- *.
    divide et impera.
    + intro h.
      ex h quodlibet.
    + intro h.
      simpl Composite in h.
      match h with | k hk end.
      match hk with | _ rest end.
      match rest with | below _ end.
      simpl ( _ < _ ) in below.
      match below with | j ej end.
      match k with | | q end; simpl in ej; ex ej quodlibet.
  - match p with | | p' end.
    + simpl is_composite in |- *.
      divide et impera.
      * intro h.
        ex h quodlibet.
      * intro h.
        simpl Composite in h.
        match h with | k hk end.
        match hk with | above rest end.
        match rest with | below _ end.
        ex (order.strict.irreflexivity (+ Nat.One) (order.strict.transitivity above below))
          quodlibet.
    + match p' with | | d end.
      * simpl is_composite in |- *.
        divide et impera.
        -- intro h.
           ex h quodlibet.
        -- intro h.
           simpl Composite in h.
           match h with | k hk end.
           match hk with | above rest end.
           match rest with | below _ end.
           match k with | | q end.
           ++ simpl ( _ < _ ) in above.
              match above with | j ej end.
              simpl in ej.
              ex ej quodlibet.
           ++ match q with | | e end.
              ** ex (order.strict.irreflexivity (+ Nat.One) above) quodlibet.
              ** match (positive.order.embedding (Nat.Successor e) (Nat.Successor Nat.One)) with
                 | forth _
                 end.
                 let proof small := Nat.successor.order.monotonicity.inversion (forth below).
                 simpl ( _ < _ )%n in small.
                 match small with | j ej end.
                 match e with | | e' end; simpl in ej; ex ej quodlibet.
      * simpl is_composite in |- *.
        divide et impera.
        -- intro h.
           match (trial.specification (+ (Nat.Successor (Nat.Successor d))) d) with
           | forth _
           end.
           match (forth h) with | e he end.
           match he with | bounded dv end.
           simpl Composite in |- *.
           exists (+ (Nat.Successor e)).
           match (positive.order.embedding Nat.One (Nat.Successor e)) with | _ up end.
           match (positive.order.embedding
                    (Nat.Successor e)
                    (Nat.Successor (Nat.Successor d))) with
           | _ up'
           end.
           match (Nat.order.discreteness e d) with | _ back end.
           lemma above : (Nat.One < Nat.Successor e)%n.
           {
             simpl ( _ < _ )%n in |- *.
             exists e.
             simpl in |- *.
             quod idem est.
           }
           divide et impera.
           ++ ipso (up &above).
           ++ divide et impera.
              ** ipso (up' (Nat.successor.order.monotonicity (back bounded))).
              ** ipso dv.
        -- intro h.
           simpl Composite in h.
           match h with | k hk end.
           match hk with | above rest end.
           match rest with | below dv end.
           match k with | | q end.
           ++ simpl ( _ < _ ) in above.
              match above with | j ej end.
              simpl in ej.
              ex ej quodlibet.
           ++ match q with | | e end.
              ** ex (order.strict.irreflexivity (+ Nat.One) above) quodlibet.
              ** match (positive.order.embedding
                          (Nat.Successor e)
                          (Nat.Successor (Nat.Successor d))) with
                 | forth _
                 end.
                 let proof small := Nat.successor.order.monotonicity.inversion (forth below).
                 match (Nat.order.discreteness e d) with | down _ end.
                 match (trial.specification (+ (Nat.Successor (Nat.Successor d))) d) with
                 | _ back
                 end.
                 ipso (back (Exists.introduction e (conjoin (down small), dv))).
Qed.

End compositeness. (* compositeness *)

Module primality. (* primality *)

(* primality.reflection *)
Theorem reflection : forall (n : Nat0), is_prime n = true <-> Prime n.
Proof.
  intros n.
  match n with | | p end.
  - simpl is_prime in |- *.
    divide et impera.
    + intro h.
      ex h quodlibet.
    + intro h.
      simpl Prime in h.
      match h with | above _ end.
      simpl ( _ < _ ) in above.
      match above with | k e end.
      simpl in e.
      ex e quodlibet.
  - match p with | | p' end.
    + simpl is_prime in |- *.
      divide et impera.
      * intro h.
        ex h quodlibet.
      * intro h.
        simpl Prime in h.
        match h with | above _ end.
        ex (order.strict.irreflexivity (+ Nat.One) above) quodlibet.
    + match p' with | | d end.
      * simpl is_prime in |- *.
        divide et impera.
        -- intro h.
           simpl Prime in |- *.
           divide et impera.
           ++ simpl ( _ < _ ) in |- *.
              exists Nat.One.
              simpl in |- *.
              quod idem est.
           ++ intros k hk.
              match (divisibility.bound k (Nat.Successor Nat.One) hk) with | same | below end.
              ** ipso (disjoin _, same).
              ** match k with | | q end.
                 --- simpl Divides in hk.
                     match hk with | j ej end.
                     simpl in ej.
                     ex ej quodlibet.
                 --- match q with | | e end.
                     +++ ipso (disjoin (refl (+ Nat.One)), _).
                     +++ match (positive.order.embedding
                                  (Nat.Successor e)
                                  (Nat.Successor Nat.One)) with
                         | forth _
                         end.
                         let proof small := Nat.successor.order.monotonicity.inversion (forth below).
                         simpl ( _ < _ )%n in small.
                         match small with | j ej end.
                         match e with | | e' end; simpl in ej; ex ej quodlibet.
        -- intro h.
           quod idem est.
      * simpl is_prime in |- *.
        divide et impera.
        -- intro h.
           match (trial (+ (Nat.Successor (Nat.Successor d))) d) with | | end |- tried.
           ++ simpl in h.
              ex h quodlibet.
           ++ simpl Prime in |- *.
              divide et impera.
              ** simpl ( _ < _ ) in |- *.
                 exists (Nat.Successor d).
                 simpl in |- *.
                 quod idem est.
              ** intros k hk.
                 match (divisibility.bound k (Nat.Successor (Nat.Successor d)) hk) with
                 | same | below
                 end.
                 --- ipso (disjoin _, same).
                 --- match k with | | q end.
                     +++ simpl Divides in hk.
                         match hk with | j ej end.
                         simpl in ej.
                         ex ej quodlibet.
                     +++ match q with | | e end.
                         *** ipso (disjoin (refl (+ Nat.One)), _).
                         *** match (positive.order.embedding
                                      (Nat.Successor e)
                                      (Nat.Successor (Nat.Successor d))) with
                             | forth _
                             end.
                             let proof small :=
                               Nat.successor.order.monotonicity.inversion (forth below).
                             match (Nat.order.discreteness e d) with | down _ end.
                             match (trial.specification (+ (Nat.Successor (Nat.Successor d))) d)
                             with
                             | _ back
                             end.
                             let proof hit := back (Exists.introduction e (conjoin (down small), hk)).
                             leibniz tried in hit.
                             ex hit quodlibet.
        -- intro h.
           match (trial (+ (Nat.Successor (Nat.Successor d))) d) with | | end |- tried.
           ++ match (trial.specification (+ (Nat.Successor (Nat.Successor d))) d) with
              | forth _
              end.
              match (forth tried) with | e he end.
              match he with | bounded dv end.
              simpl Prime in h.
              match h with | _ only end.
              match (only (+ (Nat.Successor e)) dv) with | one | whole end.
              ** let proof one' := positive.injectivity one.
                 ex one' quodlibet.
              ** let proof whole' := Nat.successor.injectivity (positive.injectivity whole).
                 match (Nat.order.discreteness e d) with | _ up end.
                 let proof strict := up bounded.
                 leibniz whole' in strict.
                 ex (Nat.order.strict.irreflexivity (Nat.Successor d) strict) quodlibet.
           ++ simpl in |- *.
              quod idem est.
Qed.

(* primality.parity *)
Theorem parity
  : forall (p : Nat0), Prime p -> Even p -> p = + (Nat.Successor Nat.One).
Proof.
  intros p h ev.
  simpl Prime in h.
  match h with | _ only end.
  simpl Even in ev.
  match (only (+ (Nat.Successor Nat.One)) ev) with | one | whole end.
  - let proof one' := positive.injectivity one.
    ex one' quodlibet.
  - ipso (Identity.symmetry whole).
Qed.

(* primality.coprimality *)
Theorem coprimality
  : forall (p : Nat0) (n : Nat0), Prime p -> ~ (Divides p n) -> Coprime p n.
Proof.
  intros p n h free.
  simpl Prime in h.
  match h with | _ only end.
  simpl Coprime in |- *.
  match (only (gcd p n) (gcd.left.divisibility p n)) with | one | whole end.
  - ipso one.
  - let proof shared := gcd.right.divisibility p n.
    leibniz whole in shared.
    ex (free shared) quodlibet.
Qed.

(* primality.dichotomy *)
Theorem dichotomy
  : forall (n : Nat0), (+ Nat.One) < n -> Prime n \/ Composite n.
Proof.
  intros n above.
  match n with | | p end.
  - simpl ( _ < _ ) in above.
    match above with | j ej end.
    simpl in ej.
    ex ej quodlibet.
  - match p with | | p' end.
    + ex (order.strict.irreflexivity (+ Nat.One) above) quodlibet.
    + match p' with | | d end.
      * match (primality.reflection (+ (Nat.Successor Nat.One))) with | forth _ end.
        ipso (disjoin (forth (refl true)), _).
      * match (trial (+ (Nat.Successor (Nat.Successor d))) d) with | | end |- tried.
        -- match (compositeness.reflection (+ (Nat.Successor (Nat.Successor d)))) with
           | forth _
           end.
           ipso (disjoin _, (forth tried)).
        -- lemma prime : is_prime (+ (Nat.Successor (Nat.Successor d))) = true.
           {
             simpl is_prime in |- *.
             leibniz tried in |- *.
             simpl in |- *.
             quod idem est.
           }
           match (primality.reflection (+ (Nat.Successor (Nat.Successor d)))) with
           | forth _
           end.
           ipso (disjoin (forth &prime), _).
Qed.

End primality. (* primality *)


Module parity. (* parity *)

(* parity.totality *)
Theorem totality : forall (n : Nat0), Even n \/ Odd n.
Proof.
  intros n.
  match n with | | p end.
  - lemma side : Even 0.
    {
      simpl Even, Divides in |- *.
      exists 0.
      simpl in |- *.
      quod idem est.
    }
    ipso (disjoin &side, _).
  - match p with | | p' by IH end per Nat.induction.
    + lemma side : Odd (+ Nat.One).
      {
        simpl Odd in |- *.
        exists 0.
        simpl in |- *.
        quod idem est.
      }
      ipso (disjoin _, &side).
    + match IH with | even | odd end.
      * lemma side : Odd (+ Nat.Successor &p').
        {
          simpl Even, Divides in even.
          match even with | k e end.
          simpl Odd in |- *.
          exists k.
          leibniz e in |- *.
          simpl in |- *.
          quod idem est.
        }
        ipso (disjoin _, &side).
      * lemma side : Even (+ Nat.Successor &p').
        {
          simpl Odd in odd.
          match odd with | k e end.
          simpl Even in |- *.
          simpl Divides in |- *.
          exists ((+ Nat.One) + k).
          leibniz
            (multiplication.left.distributivity.over.addition
                (+ (Nat.Successor Nat.One))
                (+ Nat.One)
                k) in |- *.
          lemma facto
          : ((+ Nat.One) + (+ Nat.One)) + ((+ (Nat.Successor Nat.One)) * &k)
          = (+ (Nat.Successor &p')).
          {
            leibniz (addition.associativity
                        (+ Nat.One)
                        (+ Nat.One)
                        ((+ (Nat.Successor Nat.One)) * k)) in |- *.
            leibniz e in |- *.
            simpl in |- *.
            quod idem est.
          }
          ipso facto.
        }
        ipso (disjoin &side, _).
Qed.

Module even. (* parity.even *)

Module addition. (* parity.even.addition *)

(* parity.even.addition.closure *)
Theorem closure
  : forall {m : Nat0} {n : Nat0}, Even m -> Even n -> Even (m + n).
Proof.
  intros m n h1 h2.
  simpl Even in h1, h2 |- *.
  ipso (divisibility.addition.closure h1 h2).
Qed.

End addition. (* parity.even.addition *)

(* parity.even.reflection *)
Theorem reflection : forall (n : Nat0), is_even n = true <-> Even n.
Proof.
  intros n.
  simpl is_even, Even in |- *.
  ipso (divisibility.reflection (+ (Nat.Successor Nat.One)) n).
Qed.

End even. (* parity.even *)

Module odd. (* parity.odd *)

Module addition. (* parity.odd.addition *)

(* parity.odd.addition.evenness *)
Theorem evenness
  : forall {m : Nat0} {n : Nat0}, Odd m -> Odd n -> Even (m + n).
Proof.
  intros m n h1 h2.
  simpl Odd in h1, h2.
  simpl Even in |- *.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  simpl Divides in |- *.
  exists ((+ Nat.One) + (k1 + k2)).
  symm in e1, e2.
  leibniz e1, e2 in |- *.
  leibniz (multiplication.left.distributivity.over.addition
              (+ (Nat.Successor Nat.One))
              (+ Nat.One)
              (k1 + k2)) in |- *.
  leibniz (multiplication.left.distributivity.over.addition
              (+ (Nat.Successor Nat.One))
              k1
              k2) in |- *.
  lemma facto
  : ((+ Nat.One) + (+ Nat.One)) + (((+ (Nat.Successor Nat.One)) * &k1) + ((+ (Nat.Successor Nat.One)) * &k2))
  = ((+ Nat.One) + ((+ (Nat.Successor Nat.One)) * &k1)) + ((+ Nat.One) + ((+ (Nat.Successor Nat.One)) * &k2)).
  {
    leibniz (addition.interchange
                (+ Nat.One) ((+ (Nat.Successor Nat.One)) * k1)
                (+ Nat.One) ((+ (Nat.Successor Nat.One)) * k2)) in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

End addition. (* parity.odd.addition *)

(* parity.odd.reflection *)
Theorem reflection : forall (n : Nat0), is_odd n = true <-> Odd n.
Proof.
  intros n.
  simpl is_odd in |- *.
  divide et impera.
  - intro e.
    modus aequans
      (Comparable.comparison.equality.reflection (n %. (Nat.Successor Nat.One)) (+ Nat.One)),
      e
    |- r1.
    simpl Odd in |- *.
    exists (n /. (Nat.Successor Nat.One)).
    let proof r := division.dividend.reconstruction n (Nat.Successor Nat.One).
    leibniz r1 in r.
    leibniz (addition.commutativity
               (+ Nat.One)
               ((+ (Nat.Successor Nat.One)) * (n /. (Nat.Successor Nat.One)))) in |- *.
    leibniz (multiplication.commutativity
               (+ (Nat.Successor Nat.One))
               (n /. (Nat.Successor Nat.One))) in |- *.
    ipso r.
  - intro h.
    simpl Odd in h.
    match h with | k hk end.
    lemma witness
    : ((k * (+ (Nat.Successor Nat.One))) + (+ Nat.One) = n)
      /\ (+ Nat.One) < (+ (Nat.Successor Nat.One)).
    {
      divide et impera.
      - leibniz (multiplication.commutativity k (+ (Nat.Successor Nat.One))) in |- *.
        leibniz (addition.commutativity
                   ((+ (Nat.Successor Nat.One)) * k)
                   (+ Nat.One)) in |- *.
        ipso hk.
      - simpl ( _ < _ ) in |- *.
        exists Nat.One.
        simpl in |- *.
        quod idem est.
    }
    match (division.uniqueness n (Nat.Successor Nat.One) k (+ Nat.One) witness) with
    | _ rest
    end.
    match (Comparable.comparison.equality.reflection
             (n %. (Nat.Successor Nat.One))
             (+ Nat.One)) with
    | _ back
    end.
    ipso (back rest).
Qed.

End odd. (* parity.odd *)

(* parity.exclusion *)
Theorem exclusion : forall (n : Nat0), ~ (Even n /\ Odd n).
Proof.
  intros n.
  simpl (~ _) in |- *.
  intro h.
  match h with | he ho end.
  simpl Even in he.
  modus aequans (divisibility.remainder n (Nat.Successor Nat.One)), he |- zero.
  match (parity.odd.reflection n) with | _ back end.
  let proof o := back ho.
  simpl is_odd in o.
  modus aequans
    (Comparable.comparison.equality.reflection (n %. (Nat.Successor Nat.One)) (+ Nat.One)),
    o
  |- one.
  leibniz zero in one.
  ex one quodlibet.
Qed.

End parity. (* parity *)

Module fibonacci. (* fibonacci *)

(* fibonacci.zero *)
Theorem zero : fibonacci 0 = 0.
Proof.
  simpl fibonacci in |- *.
  quod idem est.
Qed.

(* fibonacci.one *)
Theorem one : fibonacci (+ Nat.One) = + Nat.One.
Proof.
  simpl in |- *.
  quod idem est.
Qed.

(* fibonacci.recurrence *)
Theorem recurrence
  : forall (n : Nat0), fibonacci (++ (++ n)) = fibonacci (++ n) + fibonacci n.
Proof.
  intros n.
  match n with | | p end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (addition.commutativity
               (Product.first (fibonacci_pair p))
               (Product.second (fibonacci_pair p))) in |- *.
    quod idem est.
Qed.

(* fibonacci.monotonicity *)
Theorem monotonicity : forall (n : Nat0), fibonacci n <= fibonacci (++ n).
Proof.
  intros n.
  match n with | | p end.
  - simpl in |- *.
    simpl ( _ <= _ ) in |- *.
    lemma below : 0 < + Nat.One.
    {
      simpl ( _ < _ ) in |- *.
      exists Nat.One.
      simpl in |- *.
      quod idem est.
    }
    ipso (disjoin _, &below).
  - simpl in |- *.
    match p with | | q end.
    + simpl in |- *.
      simpl ( _ <= _ ) in |- *.
      ipso (disjoin (refl (+ Nat.One)), _).
    + simpl in |- *.
      ipso (addition.right.order.extensivity
              (Product.first (fibonacci_pair q))
              (Product.second (fibonacci_pair q))).
Qed.

(* fibonacci.coprimality *)
Theorem coprimality : forall (n : Nat0), Coprime (fibonacci n) (fibonacci (++ n)).
Proof.
  intros n.
  simpl Coprime in |- *.
  lemma core
  : forall (p : Nat) (d : Nat0),
      Divides d (Product.first (fibonacci_pair p))
      -> Divides d (Product.second (fibonacci_pair p))
      -> Divides d (+ Nat.One).
  {
    intros p.
    match p with | | q by IH end per Nat.induction.
    - intros d h1 h2.
      ipso h1.
    - intros d h1 h2.
      simpl in h1, h2.
      leibniz (addition.commutativity
                 (Product.first (fibonacci_pair q))
                 (Product.second (fibonacci_pair q))) in h2.
      ipso (IH d (divisibility.addition.cancellation h1 h2) h1).
  }
  match n with | | p end.
  - simpl in |- *.
    quod idem est.
  - let proof g1 := gcd.left.divisibility (fibonacci (+ p)) (fibonacci (++ (+ p))).
    let proof g2 := gcd.right.divisibility (fibonacci (+ p)) (fibonacci (++ (+ p))).
    let proof unit := &core p (gcd (fibonacci (+ p)) (fibonacci (++ (+ p)))) g1 g2.
    ipso (divisibility.antisymmetry
            unit
            (divisibility.bottom (gcd (fibonacci (+ p)) (fibonacci (++ (+ p)))))).
Qed.

(* fibonacci.addition *)
Theorem addition
  : forall (m : Nat0) (n : Nat0),
      fibonacci (++ (m + n))
      = (fibonacci (++ m) * fibonacci (++ n)) + (fibonacci m * fibonacci n).
Proof.
  intros m n.
  match n with | | p end.
  - match (addition.identity m) with | _ vanishing end.
    leibniz vanishing in |- *.
    let proof f1 : fibonacci (++ 0) = + Nat.One := refl (+ Nat.One).
    leibniz f1 in |- *.
    leibniz fibonacci.zero in |- *.
    leibniz (multiplication.right.identity (fibonacci (++ m))) in |- *.
    match (multiplication.annihilation (fibonacci m)) with | _ none end.
    leibniz none in |- *.
    match (addition.identity (fibonacci (++ m))) with | _ vanishing' end.
    leibniz vanishing' in |- *.
    quod idem est.
  - lemma core
    : forall (q : Nat) (a : Nat0),
        fibonacci (++ (a + (+ q)))
        = (fibonacci (++ a) * fibonacci (++ (+ q))) + (fibonacci a * fibonacci (+ q)).
    {
      intros q.
      match q with | | q' by IH end per Nat.induction.
      - intro a.
        lemma shift : a + (+ Nat.One) = ++ a.
        {
          leibniz (addition.commutativity a (+ Nat.One)) in |- *.
          leibniz <- (increment.specification a) in |- *.
          quod idem est.
        }
        leibniz &shift in |- *.
        leibniz (fibonacci.recurrence a) in |- *.
        let proof f2 : fibonacci (++ (+ Nat.One)) = + Nat.One := refl (+ Nat.One).
        leibniz f2 in |- *.
        leibniz fibonacci.one in |- *.
        leibniz (multiplication.right.identity (fibonacci (++ a))) in |- *.
        leibniz (multiplication.right.identity (fibonacci a)) in |- *.
        quod idem est.
      - intro a.
        lemma shift : a + (+ (Nat.Successor q')) = (++ a) + (+ q').
        {
          let proof s : (+ (Nat.Successor q')) = (+ Nat.One) + (+ q')
            := increment.specification (+ q').
          leibniz s in |- *.
          leibniz <- (addition.associativity a (+ Nat.One) (+ q')) in |- *.
          leibniz (addition.commutativity a (+ Nat.One)) in |- *.
          leibniz <- (increment.specification a) in |- *.
          quod idem est.
        }
        leibniz &shift in |- *.
        leibniz (IH (++ a)) in |- *.
        leibniz (fibonacci.recurrence a) in |- *.
        let proof ea
          : fibonacci (++ (+ (Nat.Successor q')))
            = fibonacci (++ (+ q')) + fibonacci (+ q')
          := fibonacci.recurrence (+ q').
        let proof eb : fibonacci (+ (Nat.Successor q')) = fibonacci (++ (+ q'))
          := refl (fibonacci (++ (+ q'))).
        leibniz ea in |- *.
        leibniz eb in |- *.
        leibniz (multiplication.right.distributivity.over.addition
                   (fibonacci (++ (+ q'))) (fibonacci (++ a)) (fibonacci a)) in |- *.
        leibniz (multiplication.left.distributivity.over.addition
                   (fibonacci (++ a)) (fibonacci (++ (+ q'))) (fibonacci (+ q'))) in |- *.
        leibniz (addition.associativity
                   (fibonacci (++ a) * fibonacci (++ (+ q')))
                   (fibonacci a * fibonacci (++ (+ q')))
                   (fibonacci (++ a) * fibonacci (+ q'))) in |- *.
        leibniz (addition.associativity
                   (fibonacci (++ a) * fibonacci (++ (+ q')))
                   (fibonacci (++ a) * fibonacci (+ q'))
                   (fibonacci a * fibonacci (++ (+ q')))) in |- *.
        leibniz (addition.commutativity
                   (fibonacci a * fibonacci (++ (+ q')))
                   (fibonacci (++ a) * fibonacci (+ q'))) in |- *.
        quod idem est.
    }
    ipso (&core p m).
Qed.

(* fibonacci.divisibility *)
Theorem divisibility
  : forall (m : Nat0) (n : Nat0), Divides m n -> Divides (fibonacci m) (fibonacci n).
Proof.
  intros m n h.
  simpl Divides in h.
  match h with | k e end.
  leibniz <- e in |- *.
  lemma core : forall (c : Nat0) (j : Nat0), Divides (fibonacci (++ c)) (fibonacci ((++ c) * j)).
  {
    intros c j.
    match j with | | q end.
    - match (multiplication.annihilation (++ c)) with | _ none end.
      leibniz none in |- *.
      leibniz fibonacci.zero in |- *.
      ipso (divisibility.top (fibonacci (++ c))).
    - match q with | | q' by IH end per Nat.induction.
      + leibniz (multiplication.right.identity (++ c)) in |- *.
        ipso (divisibility.reflexivity (fibonacci (++ c))).
      + lemma index : (++ c) * (+ (Nat.Successor q')) = ++ (((++ c) * (+ q')) + c).
        {
          let proof s : (+ (Nat.Successor q')) = (+ Nat.One) + (+ q')
            := increment.specification (+ q').
          leibniz s in |- *.
          leibniz (addition.commutativity (+ Nat.One) (+ q')) in |- *.
          leibniz (multiplication.left.distributivity.over.addition (++ c) (+ q') (+ Nat.One))
            in |- *.
          leibniz (multiplication.right.identity (++ c)) in |- *.
          leibniz (increment.specification (((++ c) * (+ q')) + c)) in |- *.
          leibniz (increment.specification c) in |- *.
          leibniz (addition.left.commutativity (((+ Nat.One) + c) * (+ q')) (+ Nat.One) c)
            in |- *.
          quod idem est.
        }
        leibniz &index in |- *.
        leibniz (fibonacci.addition ((++ c) * (+ q')) c) in |- *.
        let proof d1
          := divisibility.multiplication.closure
               (fibonacci (++ c))
               (fibonacci (++ c))
               (fibonacci (++ ((++ c) * (+ q'))))
               (divisibility.reflexivity (fibonacci (++ c))).
        leibniz (multiplication.commutativity
                   (fibonacci (++ c))
                   (fibonacci (++ ((++ c) * (+ q'))))) in d1.
        let proof d2
          := divisibility.multiplication.closure
               (fibonacci (++ c))
               (fibonacci ((++ c) * (+ q')))
               (fibonacci c)
               IH.
        ipso (divisibility.addition.closure d1 d2).
  }
  match m with | | r end.
  - simpl in |- *.
    ipso (divisibility.reflexivity 0).
  - match r with | | r' end.
    + ipso (&core 0 k).
    + ipso (&core (+ r') k).
Qed.

Module distributivity. (* fibonacci.distributivity *)

Module over. (* fibonacci.distributivity.over *)

(* fibonacci.distributivity.over.gcd *)
Theorem gcd
  : forall (m : Nat0) (n : Nat0), fibonacci (gcd m n) = gcd (fibonacci m) (fibonacci n).
Proof.
  intros m n.
  lemma descent
  : Descent.Step
      (<)
      (fun (c : Nat0) .
         forall (a : Nat0) (d : Nat0),
           Divides d (fibonacci a)
           -> Divides d (fibonacci c)
           -> Divides d (fibonacci (gcd a c))).
  {
    intros c recurse a d da dc.
    match c with
    |
    | q
    end.
    - leibniz (gcd.zero a) in |- *.
      ipso da.
    - leibniz (gcd.recurrence a q) in |- *.
      lemma fb : Divides d (fibonacci ((a /. q) * (+ q))).
      {
        lemma multiple : Divides (+ q) ((a /. q) * (+ q)).
        {
          simpl Divides in |- *.
          exists (a /. q).
          leibniz (multiplication.commutativity (+ q) (a /. q)) in |- *.
          quod idem est.
        }
        ipso (divisibility.transitivity dc (fibonacci.divisibility (+ q) ((a /. q) * (+ q)) &multiple)).
      }
      lemma last
      : forall (r : Nat0),
          ((a /. q) * (+ q)) + (++ r) = a -> Divides d (fibonacci (++ r)).
      {
        intros r whole.
        lemma shift : ((a /. q) * (+ q)) + (++ r) = ++ (((a /. q) * (+ q)) + r).
        {
          leibniz (increment.specification r) in |- *.
          leibniz (increment.specification (((a /. q) * (+ q)) + r)) in |- *.
          leibniz (addition.left.commutativity ((a /. q) * (+ q)) (+ Nat.One) r) in |- *.
          quod idem est.
        }
        leibniz &shift in whole.
        leibniz <- whole in da.
        leibniz (fibonacci.addition ((a /. q) * (+ q)) r) in da.
        leibniz (addition.commutativity
                   (fibonacci (++ ((a /. q) * (+ q))) * fibonacci (++ r))
                   (fibonacci ((a /. q) * (+ q)) * fibonacci r)) in da.
        let proof dp
          := divisibility.multiplication.closure
               d (fibonacci ((a /. q) * (+ q))) (fibonacci r) &fb.
        let proof dq := divisibility.addition.cancellation dp da.
        lemma unity : gcd d (fibonacci (++ ((a /. q) * (+ q)))) = + Nat.One.
        {
          let proof g1
            := gcd.left.divisibility d (fibonacci (++ ((a /. q) * (+ q)))).
          let proof g2
            := gcd.right.divisibility d (fibonacci (++ ((a /. q) * (+ q)))).
          let proof g3 := divisibility.transitivity g1 &fb.
          let proof g4
            := gcd.universality
                 (fibonacci (++ ((a /. q) * (+ q))))
                 (fibonacci ((a /. q) * (+ q)))
                 (gcd d (fibonacci (++ ((a /. q) * (+ q)))))
                 g3 g2.
          let proof c1 := fibonacci.coprimality ((a /. q) * (+ q)).
          simpl Coprime in c1.
          leibniz c1 in g4.
          ipso (divisibility.antisymmetry
                  g4
                  (divisibility.bottom (gcd d (fibonacci (++ ((a /. q) * (+ q))))))).
        }
        ipso (gcd.multiplication.cancellation
                d (fibonacci (++ ((a /. q) * (+ q)))) (fibonacci (++ r)) dq &unity).
      }
      lemma dr : Divides d (fibonacci (a %. q)).
      {
        let proof whole := division.dividend.reconstruction a q.
        match (a %. q) with | | s end |- rest.
        - leibniz fibonacci.zero in |- *.
          ipso (divisibility.top d).
        - match s with | | s' end.
          + ipso (&last 0 whole).
          + ipso (&last (+ s') whole).
      }
      ipso (recurse (a %. q) (division.remainder.boundedness a q) (+ q) d dc &dr).
  }
  let proof below
    := Accessible.recursion &descent n (order.strict.wellfoundedness n)
         m
         (gcd (fibonacci m) (fibonacci n))
         (gcd.left.divisibility (fibonacci m) (fibonacci n))
         (gcd.right.divisibility (fibonacci m) (fibonacci n)).
  let proof above
    := gcd.universality
         (fibonacci n) (fibonacci m) (fibonacci (gcd m n))
         (fibonacci.divisibility (gcd m n) m (gcd.left.divisibility m n))
         (fibonacci.divisibility (gcd m n) n (gcd.right.divisibility m n)).
  ipso (divisibility.antisymmetry above below).
Qed.

End over. (* fibonacci.distributivity.over *)

End distributivity. (* fibonacci.distributivity *)

End fibonacci. (* fibonacci *)

Module narrowing. (* narrowing *)

Module nat. (* narrowing.nat *)

(* narrowing.nat.retraction *)
Theorem retraction
  : forall (p : Nat), convert.into.nat (+ p) = Some p.
Proof.
  intro p.
  simpl convert.into.nat in |- *.
  quod idem est.
Qed.

(* narrowing.nat.specification *)
Theorem specification
  : forall (n : Nat0) (p : Nat), convert.into.nat n = Some p <-> n = + p.
Proof.
  intros n p.
  divide et impera.
  - intro e.
    match n with | Zero | Positive q end.
    + simpl convert.into.nat in e.
      ex e quodlibet.
    + simpl convert.into.nat in e.
      let proof f := Option.some.injectivity e.
      leibniz f in |- *.
      quod idem est.
  - intro e.
    leibniz e in |- *.
    ipso (narrowing.nat.retraction p).
Qed.

(* narrowing.nat.failure *)
Theorem failure
  : forall (n : Nat0), convert.into.nat n = None <-> n = 0.
Proof.
  intro n.
  divide et impera.
  - intro e.
    match n with | Zero | Positive q end.
    + quod idem est.
    + simpl convert.into.nat in e.
      ex e quodlibet.
  - intro e.
    leibniz e in |- *.
    simpl convert.into.nat in |- *.
    quod idem est.
Qed.

End nat. (* narrowing.nat *)

End narrowing. (* narrowing *)

End Nat0. (* Nat0 *)

Abbreviation Nat0 := Nat0.T.

Export (notations) Nat0.

(* A number of the type is written in decimal or hexadecimal under its scope,
 * [3%n0] or [0x1F%n0], and a closed one prints in decimal. One of 5000 or
 * more stays the call [Nat0.convert.from.numeral] on its digits, not 5000 ctors,
 * until something computes it.
 *)
Number Notation Nat0.T Nat0.convert.from.numeral Nat0.convert.into.numeral (abstract after 5000)
  : jw_nat0_scope.

(* Where a [Nat0] is expected, a literal or a notation reads in this scope
 * without its [%n0].
 *)
Bind Scope jw_nat0_scope with Nat0.T.

(* A [Nat] stands wherever a [Nat0] is expected, read as its
 * [Positive], and the conversion is printed where it happened.
 *)
Coercion Nat0.Positive : Nat >-> Nat0.
Add Printing Coercion Nat0.Positive.

(* Declared inside [Module Nat0], whose proofs use it; an instance
 * declared there is dropped at the module's [End], so it is announced again
 * here.
 *)
Existing Instance Nat0.comparable.

Instance Nat0_less_than_well_founded
  : WellFounded (<)%n0 :=
  {| WellFounded.accessibility := Nat0.order.strict.wellfoundedness |}.

Instance Nat0_add_monoid
  : Monoid Nat0.add Nat0.Zero := {|
    Monoid.semigroup :=
      {| Semigroup.associativity := Nat0.addition.associativity |}
  ; Monoid.identity := Nat0.addition.identity
  |}.

Instance Nat0_add_cancellative
  : Cancellative Nat0.add := {|
    Cancellative.cancellativity := Nat0.addition.cancellativity
  |}.

Instance Nat0_mul_monoid
  : Monoid Nat0.mul Nat.One := {|
    Monoid.semigroup := {|
      Semigroup.associativity := Nat0.multiplication.associativity |}
  ; Monoid.identity := Nat0.multiplication.identity |}.

Instance Nat0_add_commutative
  : Commutative Nat0.add := {|
      Commutative.commutativity := Nat0.addition.commutativity
  |}.

Instance Nat0_add_abelian_monoid
  : AbelianMonoid Nat0.add Nat0.Zero :=
  {| AbelianMonoid.monoid      := Nat0_add_monoid
   ; AbelianMonoid.commutative := Nat0_add_commutative |}.

Instance Nat0_mul_commutative
  : Commutative Nat0.mul := {|
    Commutative.commutativity := Nat0.multiplication.commutativity
  |}.

Instance Nat0_min_semigroup
  : Semigroup Nat0.min :=
  {| Semigroup.associativity := Comparable.minimum.associativity |}.

Instance Nat0_max_monoid
  : Monoid Nat0.max Nat0.Zero :=
  {| Monoid.semigroup :=
      {| Semigroup.associativity := Comparable.maximum.associativity |}
   ; Monoid.identity := Nat0.maximum.identity |}.

Instance Nat0_min_commutative
  : Commutative Nat0.min :=
  {| Commutative.commutativity := Comparable.minimum.commutativity |}.

Instance Nat0_max_commutative
  : Commutative Nat0.max :=
  {| Commutative.commutativity := Comparable.maximum.commutativity |}.

Instance Nat0_semiring
  : Semiring Nat0.add Nat0.Zero Nat0.mul
      Nat.One :=
  {| Semiring.abelian_monoid := Nat0_add_abelian_monoid
   ; Semiring.monoid         := Nat0_mul_monoid
   ; Semiring.distributivity := Nat0.multiplication.distributivity.over.addition
   ; Semiring.annihilation   := Nat0.multiplication.annihilation |}.

Instance Nat0_positive_semiring
  : Semiring.Positive Nat0.add Nat0.Zero Nat0.mul
      Nat.One :=
  {| Semiring.Positive.semiring    := Nat0_semiring
   ; Semiring.Positive.conicality  := Nat0.addition.conicality
   ; Semiring.Positive.integrality := Nat0.multiplication.integrality |}.

Instance Nat0_divides_partial_order
  : PartialOrder Nat0.Divides :=
  {| PartialOrder.reflexivity :=
      {| Reflexive.reflexivity := Nat0.divisibility.reflexivity |}
   ; PartialOrder.antisymmetry :=
      {| Antisymmetric.antisymmetry := @Nat0.divisibility.antisymmetry |}
   ; PartialOrder.transitivity :=
      {| Transitive.transitivity := @Nat0.divisibility.transitivity |} |}.
