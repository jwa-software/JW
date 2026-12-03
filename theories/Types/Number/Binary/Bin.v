(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.Cancellative.
From JW Require Import Algebra.Commutative.
From JW Require Import Algebra.Group.
From JW Require Import Algebra.Monoid.
From JW Require Import Algebra.Ring.
From JW Require Import Algebra.Semi.Group.
From JW Require Import Core.All.
From JW Require Import Tactic.EX_FALSO_QUODLIBET.
From JW Require Import Tactic.SIMPL.
From JW Require Import Relation.Induced.
From JW Require Import Relation.WF.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Base.Comparison.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Literal.Literal.
From JW Require Import Types.Number.Integer.
From JW Require Import Types.Number.Nat.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Typeclass.Comparable.
From JW Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Module Bin. (* Bin *)

Module Signed. (* Bin.Signed *)

(* Both sign cases wrap a [Nat.Fast], so a nonzero value carries its magnitude in
 * binary and the arithmetic reduces to [Nat.Fast]'s, as [Integer]'s reduces to
 * [Nat]'s.
 *
 * Three cases rather than a sign beside a [Nat0.Fast]: [Nat.Fast] has no zero,
 * so zero has exactly one spelling here. A sign paired with a magnitude that
 * can itself be zero admits both [+ 0] and [- 0], and equality on this type
 * is structural.
 *)
Inductive T : Type :=
  | Negative : Nat.Fast -> T
  | Zero     : T
  | Positive : Nat.Fast -> T.

Abbreviation Signed := T.

(* The eliminator behind the [destruct] tactic, written out: no recursion,
 * since no constructor carries a [Signed].
 *)
(* Signed.induction *)
Definition induction
  : forall (P : Signed -> Prop),
      (forall (p : Nat.Fast), P (Negative p)) ->
      P Zero ->
      (forall (p : Nat.Fast), P (Positive p)) ->
      (forall (x : Signed), P x)
  := fun (P : Signed -> Prop)
      (negative : forall (p : Nat.Fast), P (Negative p))
      (zero : P Zero)
      (positive : forall (p : Nat.Fast), P (Positive p))
      (x : Signed) .
      match x with
      | Negative p => negative p
      | Zero       => zero
      | Positive p => positive p
      end.

(* Short spellings for this module only. [+ p] and [- p] are prefixes,
 * distinct from the infix [+] declared below.
 *)
Local Notation "0"   := Zero (only parsing).
Local Notation "+ p" := (Positive p) (at level 35, right associativity, only parsing).
Local Notation "- p" := (Negative p) (at level 35, right associativity, only parsing).

(* Signed.negate *)
(* [Signed -> Signed] *)
Definition negate := fun (x : Signed) .
  match x with
  | - p => + p
  | 0   => 0
  | + p => - p
  end.

(* Signed.abs *)
(* [Signed -> Nat0.Fast] *)
Definition abs := fun (x : Signed) .
  match x with
  | - p => Nat0.Fast.Positive p
  | 0   => Nat0.Fast.Zero
  | + p => Nat0.Fast.Positive p
  end.

(* The positive part, zero below it; [add] is written from it. *)
(* Signed.ramp *)
(* [Signed -> Nat0.Fast] *)
Definition ramp := fun (x : Signed) .
  match x with
  | - _ => Nat0.Fast.Zero
  | 0   => Nat0.Fast.Zero
  | + p => Nat0.Fast.Positive p
  end.

Module convert. (* Signed.convert *)

Module into. (* Signed.convert.into *)

Module nat0. (* Signed.convert.into.nat0 *)

(* The conversions down: [None] below zero for [Nat0.Fast], and at or below
 * it for [Nat.Fast], which has no zero to answer with.
 *)
(* Signed.convert.into.nat0.fast *)
(* [Signed -> Option Nat0.Fast] *)
Definition fast := fun (x : Signed) .
  match x with
  | - _ => None
  | 0   => Some Nat0.Fast.Zero
  | + p => Some (Nat0.Fast.Positive p)
  end.

End nat0. (* Signed.convert.into.nat0 *)

Module nat. (* Signed.convert.into.nat *)

(* Signed.convert.into.nat.fast *)
(* [Signed -> Option Nat.Fast] *)
Definition fast := fun (x : Signed) .
  match x with
  | - _ => None
  | 0   => None
  | + p => Some p
  end.

End nat. (* Signed.convert.into.nat *)

(* The bridge to the unary signed type, used to state the laws:
 * [Nat.Fast.convert.into.nat] is unary, so this is for proofs, not for computing.
 *)
(* Signed.convert.into.integer *)
(* [Signed -> Integer] *)
Definition integer := fun (x : Signed) .
  match x with
  | - p => Integer.Negative (Nat.Fast.convert.into.nat p)
  | 0   => Integer.Zero
  | + p => Integer.Positive (Nat.Fast.convert.into.nat p)
  end.

(* Zero prints as [0], not [-0]: [Literal.DEC.Signed] has only the two
 * signs, so one of them carries zero.
 *)
(* Signed.convert.into.numeral *)
(* [Signed -> Literal.Signed] *)
Definition numeral := fun (x : Signed) .
  match x with
  | - p =>
      Literal.Signed.DEC
        (Literal.DEC.Signed.Negative
          (Nat.Fast.convert.into.digits p Literal.DEC.Unsigned.End))
  | 0 =>
      Literal.Signed.DEC
        (Literal.DEC.Signed.Positive
          (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End))
  | + p =>
      Literal.Signed.DEC
        (Literal.DEC.Signed.Positive
          (Nat.Fast.convert.into.digits p Literal.DEC.Unsigned.End))
  end.

End into. (* Signed.convert.into *)

Module from. (* Signed.convert.from *)

Module nat. (* Signed.convert.from.nat *)

(* Signed.convert.from.nat.fast *)
(* [Nat.Fast -> Signed] *)
Definition fast := fun (p : Nat.Fast) . (+ p).

End nat. (* Signed.convert.from.nat *)

Module nat0. (* Signed.convert.from.nat0 *)

(* Signed.convert.from.nat0.fast *)
(* [Nat0.Fast -> Signed] *)
Definition fast := fun (n : Nat0.Fast) .
  match n return Signed with
  | Nat0.Fast.Zero       => 0
  | Nat0.Fast.Positive p => + p
  end.

End nat0. (* Signed.convert.from.nat0 *)

(* [Nat0.Fast] reads the magnitude, the sign is applied after. [- 0] reads as
 * zero, this type having one zero and [negate] sending it to itself.
 * Hexadecimal is refused there too, so a literal carries only [0] and [1].
 *)
(* Signed.convert.from.numeral *)
(* [Literal.Signed -> Option Signed] *)
Definition numeral := fun (s : Literal.Signed) .
  match s with
  | Literal.Signed.DEC (Literal.DEC.Signed.Positive d) =>
      Option.map convert.from.nat0.fast (Nat0.Fast.convert.from.digits Nat0.Fast.Zero d)
  | Literal.Signed.DEC (Literal.DEC.Signed.Negative d) =>
      Option.map (fun (n : Nat0.Fast) . negate (convert.from.nat0.fast n))
        (Nat0.Fast.convert.from.digits Nat0.Fast.Zero d)
  | Literal.Signed.HEX _ => None
  end.

End from. (* Signed.convert.from *)

End convert. (* Signed.convert *)

Module sub. (* Signed.sub *)

Module nat. (* Signed.sub.nat *)

(* [Nat.Fast.difference p q] forgets the magnitude when [p] is the smaller of the two,
 * reporting a bare [Less], so the size of a negative answer has to be fetched
 * from the other direction. Both directions are taken and whichever reports
 * [Greater] carries the magnitude; equal arguments report [Equal] both ways and fall
 * through to zero. Total, with no unreachable branch, at the price of walking
 * the bits twice.
 *)
(* Signed.sub.nat.fast *)
(* [Nat.Fast -> Nat.Fast -> Signed] *)
Definition fast := fun (p : Nat.Fast) (q : Nat.Fast) .
  match Nat.Fast.difference p q, Nat.Fast.difference q p with
  | Nat.Fast.Difference.Greater d, _ => + d
  | _, Nat.Fast.Difference.Greater d => - d
  | _, _                        => 0
  end.

End nat. (* Signed.sub.nat *)

Module nat0. (* Signed.sub.nat0 *)

(* Signed.sub.nat0.fast *)
(* [Nat0.Fast -> Nat0.Fast -> Signed] *)
Definition fast := fun (a : Nat0.Fast) (b : Nat0.Fast) .
  match a, b with
  | Nat0.Fast.Zero, Nat0.Fast.Zero             => 0
  | Nat0.Fast.Zero, Nat0.Fast.Positive q       => - q
  | Nat0.Fast.Positive p, Nat0.Fast.Zero       => + p
  | Nat0.Fast.Positive p, Nat0.Fast.Positive q => sub.nat.fast p q
  end.

End nat0. (* Signed.sub.nat0 *)

End sub. (* Signed.sub *)

(* Every value is [ramp x] less [ramp (negate x)], one of which is always
 * zero, so a sum is a single difference of two nonnegative numbers instead of
 * nine sign cases. [Integer.add] is written the same way over [Nat0].
 *)
(* Signed.add *)
(* [Signed -> Signed -> Signed] *)
Definition add := fun (x : Signed) (y : Signed) .
  sub.nat0.fast (ramp x + ramp y)%nat0_fast
                          (ramp (negate x) + ramp (negate y))%nat0_fast.

Notation "x + y" := (add x y) (only parsing)
  : jw_bin_signed_scope.

Local Open Scope jw_bin_signed_scope.

(* Signed.sub *)
(* [Signed -> Signed -> Signed] *)
Definition sub := fun (x : Signed) (y : Signed) . x + negate y.

Notation "x - y" := (sub x y) (only parsing)
  : jw_bin_signed_scope.

(* The magnitudes multiply in [Nat.Fast], and the sign is positive exactly when the
 * two signs agree.
 *)
(* Signed.mul *)
(* [Signed -> Signed -> Signed] *)
Definition mul := fun (x : Signed) (y : Signed) .
  match x with
  | - p =>
      match y with
      | - q => + (p * q)%nat_fast
      | 0   => 0
      | + q => - (p * q)%nat_fast
      end
  | 0 => 0
  | + p =>
      match y with
      | - q => - (p * q)%nat_fast
      | 0   => 0
      | + q => + (p * q)%nat_fast
      end
  end.

Notation "x * y" := (mul x y) (only parsing)
  : jw_bin_signed_scope.

(* The divisor is a [Nat.Fast], so it is never zero: the magnitude is divided and
 * the sign carried over, so the quotient rounds toward zero.
 *)
(* Signed.divide *)
(* [Signed -> Nat.Fast -> Signed] *)
Definition divide := fun (x : Signed) (d : Nat.Fast) .
  match x with
  | - p => negate (convert.from.nat0.fast (p /. d)%nat0_fast)
  | 0   => 0
  | + p => convert.from.nat0.fast (p /. d)%nat0_fast
  end.

Notation "x /. y" := (divide x y) (only parsing)
  : jw_bin_signed_scope.

(* The witness is a [Nat.Fast], so it is never zero and [<] is strict.
 *)
(* Signed.LessThan *)
(* [Signed -> Signed -> Prop] *)
Definition LessThan := fun (x : Signed) (y : Signed) .
  forsome (k : Nat.Fast), x + (+ k) = y.

Notation "x < y" := (LessThan x y) (only parsing)
  : jw_bin_signed_scope.

(* Signed.LessThanOrEqualTo *)
(* [Signed -> Signed -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : jw_bin_signed_scope.

(* The reversed spellings name no new relation: [x > y] is [y < x] with the
 * arguments the other way round, so no law is stated for them.
 *)
Notation "x > y" := (LessThan y x) (only parsing)
  : jw_bin_signed_scope.
Notation "x >= y" := (LessThanOrEqualTo y x) (only parsing)
  : jw_bin_signed_scope.

Notation "'(<)'" := LessThan (only parsing)
  : jw_bin_signed_scope.
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : jw_bin_signed_scope.

(* Between two negatives the order reverses, the larger magnitude being the
 * smaller number, so those two arguments reach [Nat.Fast.compare] the other way
 * round.
 *)
(* Signed.compare *)
(* [Signed -> Signed -> Comparison] *)
Definition compare := fun (x : Signed) (y : Signed) .
  match x with
  | - p =>
      match y with
      | - q => Nat.Fast.compare q p
      | 0   => Comparison.Less
      | + _ => Comparison.Less
      end
  | 0 =>
      match y with
      | - _ => Comparison.Greater
      | 0   => Comparison.Equal
      | + _ => Comparison.Less
      end
  | + p =>
      match y with
      | - _ => Comparison.Greater
      | 0   => Comparison.Greater
      | + q => Nat.Fast.compare p q
      end
  end.

(* [Signed -> Signed -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [Signed -> Signed -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [Signed -> Signed -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [Signed -> Signed -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [Signed -> Signed -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [Signed -> Signed -> Signed] *)
Abbreviation min := (Ordered.min compare).

(* [Signed -> Signed -> Signed] *)
Abbreviation max := (Ordered.max compare).

(* The laws state this type against [Integer] through [convert.into.integer].
 * The signed laws are proved there, so agreement carries them.
 *)
Module conversion. (* Signed.conversion *)

(* Signed.conversion.injectivity *)
Theorem injectivity
  : forall {x : Signed} {y : Signed},
      convert.into.integer x = convert.into.integer y -> x = y.
Proof.
  intros x y e.
  match &x with | p | | p end.
  -
    match &y with | q | | q end.
    +
      simpl convert.into.integer in &e.
      leibniz (Nat.Fast.conversion.injectivity
                (Integer.magnitude.negative.injectivity &e)) in |- *.
      quod idem est.
    +
      simpl convert.into.integer in &e.
      ex &e quodlibet.
    +
      simpl convert.into.integer in &e.
      ex &e quodlibet.
  -
    match &y with | q | | q end.
    +
      simpl convert.into.integer in &e.
      ex &e quodlibet.
    +
      quod idem est.
    +
      simpl convert.into.integer in &e.
      ex &e quodlibet.
  -
    match &y with | q | | q end.
    +
      simpl convert.into.integer in &e.
      ex &e quodlibet.
    +
      simpl convert.into.integer in &e.
      ex &e quodlibet.
    +
      simpl convert.into.integer in &e.
      leibniz (Nat.Fast.conversion.injectivity
                (Integer.magnitude.positive.injectivity &e)) in |- *.
      quod idem est.
Qed.

(* Signed.conversion.comparison *)
Theorem comparison
  : forall (x : Signed) (y : Signed),
      compare x y = Integer.compare (convert.into.integer x) (convert.into.integer y).
Proof.
  intros x y.
  match &x with | p | | p end.
  -
    match &y with | q | | q end.
    + ipso (Nat.Fast.conversion.comparison &q &p).
    + simpl in |- *.
      quod idem est.
    + simpl in |- *.
      quod idem est.
  -
    match &y with | q | | q end.
    + simpl in |- *.
      quod idem est.
    + simpl in |- *.
      quod idem est.
    + simpl in |- *.
      quod idem est.
  -
    match &y with | q | | q end.
    + simpl in |- *.
      quod idem est.
    + simpl in |- *.
      quod idem est.
    + ipso (Nat.Fast.conversion.comparison &p &q).
Qed.

Module comparison. (* Signed.conversion.comparison *)

(* Signed.conversion.comparison.equality *)
Theorem equality
  : forall (x : Signed) (y : Signed),
      equal_to x y = Integer.equal_to (convert.into.integer x) (convert.into.integer y).
Proof.
  intros x y.
  simpl Ordered.equal_to in |- *.
  leibniz (conversion.comparison &x &y) in |- *.
  quod idem est.
Qed.

End comparison. (* Signed.conversion.comparison *)

(* Signed.conversion.minimum *)
Theorem minimum
  : forall (x : Signed) (y : Signed),
      convert.into.integer (min x y)
      = Integer.min (convert.into.integer x) (convert.into.integer y).
Proof.
  intros x y.
  simpl Ordered.min in |- *.
  leibniz (conversion.comparison &x &y) in |- *.
  match (Integer.compare (convert.into.integer &x) (convert.into.integer &y)) with | | | end;
    quod idem est.
Qed.

(* Signed.conversion.maximum *)
Theorem maximum
  : forall (x : Signed) (y : Signed),
      convert.into.integer (max x y)
      = Integer.max (convert.into.integer x) (convert.into.integer y).
Proof.
  intros x y.
  simpl Ordered.max in |- *.
  leibniz (conversion.comparison &x &y) in |- *.
  match (Integer.compare (convert.into.integer &x) (convert.into.integer &y)) with | | | end;
    quod idem est.
Qed.

(* Of the nine pairs of [Nat.Fast.difference] outcomes, a [Greater] in the first answers alone.
 * Four of the remaining six cannot arise: [Less] facing [Less] or [Equal] either way
 * contradicts the order on [Nat], and [Equal] facing [Greater] would need [p + d] to
 * equal [p] in [Nat], which no [Nat.Fast] permits.
 *)
(* Signed.conversion.difference *)
Theorem difference
  : forall (p : Nat.Fast) (q : Nat.Fast),
      convert.into.integer (sub.nat.fast p q)
    = Integer.sub.nat (Nat.Fast.convert.into.nat p) (Nat.Fast.convert.into.nat q).
Proof.
  intros p q.
  simpl sub.nat.fast in |- *.
  let proof forward := Nat.Fast.conversion.difference &p &q.
  let proof backward := Nat.Fast.conversion.difference &q &p.
  extros &forward &backward.
  match (Nat.Fast.difference &p &q) with | | | d end.
  -
    intro forward.
    match (Nat.Fast.difference &q &p) with | | | d end.
    +
      intro backward.
      ex (Nat.order.strict.irreflexivity (Nat.Fast.convert.into.nat &p)
            (Nat.order.strict.transitivity &forward &backward)) quodlibet.
    +
      intro backward.
      leibniz &backward in &forward.
      ex (Nat.order.strict.irreflexivity (Nat.Fast.convert.into.nat &p) &forward) quodlibet.
    +
      intro backward.
      symm in |- *.
      ipso (modus aequans
              (Integer.difference.nat.negative.specification
                (Nat.Fast.convert.into.nat &p) (Nat.Fast.convert.into.nat &q) (Nat.Fast.convert.into.nat &d)), &backward).
  -
    intro forward.
    match (Nat.Fast.difference &q &p) with | | | d end.
    +
      intro backward.
      leibniz &forward in &backward.
      ex (Nat.order.strict.irreflexivity (Nat.Fast.convert.into.nat &q) &backward) quodlibet.
    +
      intro backward.
      symm in |- *.
      ipso (modus aequans
              (Integer.difference.nat.zero.specification
                (Nat.Fast.convert.into.nat &p) (Nat.Fast.convert.into.nat &q)), &forward).
    +
      intro backward.
      leibniz <- &forward in &backward.
      let proof below := Nat.addition.order.extensivity (Nat.Fast.convert.into.nat &p) (Nat.Fast.convert.into.nat &d).
      leibniz &backward in &below.
      ex (Nat.order.strict.irreflexivity (Nat.Fast.convert.into.nat &p) &below) quodlibet.
  -
    intros forward backward.
    symm in |- *.
    ipso (modus aequans
            (Integer.difference.nat.positive.specification
              (Nat.Fast.convert.into.nat &p) (Nat.Fast.convert.into.nat &q) (Nat.Fast.convert.into.nat &d)), &forward).
Qed.

(* Signed.conversion.negation *)
Theorem negation
  : forall (x : Signed),
      convert.into.integer (negate x) = Integer.negate (convert.into.integer x).
Proof.
  intro x.
  match &x with | p | | p end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
Qed.

(* Signed.conversion.embedding *)
Theorem embedding
  : forall (n : Nat0.Fast),
      convert.into.integer (convert.from.nat0.fast n)
      = Integer.convert.from.nat0 (Nat0.Fast.convert.into.nat0 n).
Proof.
  intro n.
  match &n with | | p end; simpl in |- *; quod idem est.
Qed.

Module difference. (* Signed.conversion.difference *)

(* [difference] with the zero cases added. *)
(* Signed.conversion.difference.extension *)
Theorem extension
  : forall (a : Nat0.Fast) (b : Nat0.Fast),
      convert.into.integer (sub.nat0.fast a b)
    = Integer.sub.nat0
        (Nat0.Fast.convert.into.nat0 a) (Nat0.Fast.convert.into.nat0 b).
Proof.
  intros a b.
  match &a with | | p end.
  - match &b with | | q end.
    + simpl in |- *.
      quod idem est.
    + simpl in |- *.
      quod idem est.
  - match &b with | | q end.
    + simpl in |- *.
      quod idem est.
    + ipso (conversion.difference &p &q).
Qed.

End difference. (* Signed.conversion.difference *)

(* Signed.conversion.addition *)
Theorem addition
  : forall (x : Signed) (y : Signed),
      convert.into.integer (x + y) = Integer.add (convert.into.integer x) (convert.into.integer y).
Proof.
  intros x y.
  (* [Integer.add]'s body is an application, not a match, so Rocq's [simpl]
   * leaves it folded.
   *)
  simpl add, Integer.add in |- *.
  match &x with | p | | p end.
  -
    match &y with | q | | q end.
    +
      simpl in |- *.
      leibniz (Nat.Fast.conversion.addition &p &q) in |- *.
      quod idem est.
    +
      simpl in |- *.
      quod idem est.
    +
      ipso (conversion.difference &q &p).
  -
    match &y with | q | | q end.
    + simpl in |- *.
      quod idem est.
    + simpl in |- *.
      quod idem est.
    + simpl in |- *.
      quod idem est.
  -
    match &y with | q | | q end.
    +
      ipso (conversion.difference &p &q).
    +
      simpl in |- *.
      quod idem est.
    +
      simpl in |- *.
      leibniz (Nat.Fast.conversion.addition &p &q) in |- *.
      quod idem est.
Qed.

(* Signed.conversion.subtraction *)
Theorem subtraction
  : forall (x : Signed) (y : Signed),
      convert.into.integer (x - y) = Integer.sub (convert.into.integer x) (convert.into.integer y).
Proof.
  intros x y.
  simpl sub in |- *.
  leibniz (conversion.addition &x (negate &y)), (conversion.negation &y) in |- *.
  simpl Integer.sub in |- *.
  quod idem est.
Qed.

(* Signed.conversion.order *)
Theorem order
  : forall (x : Signed) (y : Signed),
      LessThan x y <-> Integer.LessThan (convert.into.integer x) (convert.into.integer y).
Proof.
  intros x y.
  divide et impera.
  -
    intro h.
    simpl LessThan in &h.
    match &h with | k e end.
    simpl Integer.LessThan in |- *.
    exists (Nat.Fast.convert.into.nat &k).
    leibniz <- &e in |- *.
    leibniz (conversion.addition &x (Positive &k)) in |- *.
    simpl convert.into.integer in |- *.
    quod idem est.
  -
    intro h.
    simpl Integer.LessThan in &h.
    match &h with | j e end.
    simpl LessThan in |- *.
    exists (Nat.Fast.convert.from.nat &j).
    lemma f : convert.into.integer (&x + (+ Nat.Fast.convert.from.nat &j)) = convert.into.integer &y.
    {
      leibniz (conversion.addition &x (Positive (Nat.Fast.convert.from.nat &j))) in |- *.
      simpl convert.into.integer in |- *.
      leibniz (Nat.Fast.conversion.retraction &j) in |- *.
      ipso &e.
    }
    ipso (conversion.injectivity &f).
Qed.

Module reflexive. (* Signed.conversion.reflexive *)

(* Signed.conversion.reflexive.order *)
Theorem order
  : forall (x : Signed) (y : Signed),
      LessThanOrEqualTo x y
      <-> Integer.LessThanOrEqualTo (convert.into.integer x) (convert.into.integer y).
Proof.
  intros x y.
  simpl LessThanOrEqualTo, Integer.LessThanOrEqualTo in |- *.
  divide et impera.
  -
    intro h.
    match &h with | e | l end.
    + ipso (disjoin (congru convert.into.integer, &e), _).
    + ipso (disjoin _, (modus aequans (conversion.order &x &y), &l)).
  -
    intro h.
    match &h with | e | l end.
    + ipso (disjoin (conversion.injectivity &e), _).
    + ipso (disjoin _, (modus aequans (conversion.order &x &y), &l)).
Qed.

End reflexive. (* Signed.conversion.reflexive *)

(* Signed.conversion.multiplication *)
Theorem multiplication
  : forall (x : Signed) (y : Signed),
      convert.into.integer (x * y) = Integer.mul (convert.into.integer x) (convert.into.integer y).
Proof.
  intros x y.
  match &x with | p | | p end; match &y with | q | | q end; simpl in |- *.
  -
    leibniz (Nat.Fast.conversion.multiplication &p &q) in |- *.
    quod idem est.
  -
    quod idem est.
  -
    leibniz (Nat.Fast.conversion.multiplication &p &q) in |- *.
    quod idem est.
  -
    quod idem est.
  -
    quod idem est.
  -
    quod idem est.
  -
    leibniz (Nat.Fast.conversion.multiplication &p &q) in |- *.
    quod idem est.
  -
    quod idem est.
  -
    leibniz (Nat.Fast.conversion.multiplication &p &q) in |- *.
    quod idem est.
Qed.

(* Signed.conversion.division *)
Theorem division
  : forall (x : Signed) (d : Nat.Fast),
      convert.into.integer (x /. d) = (convert.into.integer x /. Nat.Fast.convert.into.nat d)%z.
Proof.
  intros x d.
  match &x with | p | | p end.
  -
    let proof c
      : Nat0.Fast.convert.into.nat0 (p /. &d)%nat0_fast
        = (Nat.Fast.convert.into.nat &p /. Nat.Fast.convert.into.nat &d)%n0
      := Nat0.Fast.conversion.division p &d.
    simpl divide in |- *.
    simpl convert.into.integer at 2 in |- *.
    simpl Integer.divide in |- *.
    leibniz (conversion.negation (convert.from.nat0.fast (p /. &d)%nat0_fast)),
      (conversion.embedding (p /. &d)%nat0_fast), &c in |- *.
    quod idem est.
  -
    simpl in |- *.
    quod idem est.
  -
    let proof c
      : Nat0.Fast.convert.into.nat0 (p /. &d)%nat0_fast
        = (Nat.Fast.convert.into.nat &p /. Nat.Fast.convert.into.nat &d)%n0
      := Nat0.Fast.conversion.division p &d.
    simpl divide in |- *.
    simpl convert.into.integer at 2 in |- *.
    simpl Integer.divide in |- *.
    leibniz (conversion.embedding (p /. &d)%nat0_fast), &c in |- *.
    quod idem est.
Qed.

(* Signed.conversion.ramp *)
Theorem ramp
  : forall (x : Signed), Nat0.Fast.convert.into.nat0 (ramp x) = Integer.ramp (convert.into.integer x).
Proof.
  intros x.
  match &x with | Negative p | Zero | Positive p end; simpl in |- *; quod idem est.
Qed.

(* Signed.conversion.magnitude *)
Theorem magnitude
  : forall (x : Signed), Nat0.Fast.convert.into.nat0 (abs x) = Integer.abs (convert.into.integer x).
Proof.
  intros x.
  match &x with | Negative p | Zero | Positive p end; simpl in |- *; quod idem est.
Qed.

(* The laws [mutatis mutandis] reads: from here on a statement of this type is
 * moved into [Integer] and proved by [Integer]'s laws.
 *)
#[global] Ltac2 Set MUTATIS_MUTANDIS.conversions as known :=
  fun () =>
    (constr:(@Bin.Signed.convert.into.integer), constr:(@Bin.Signed.conversion.injectivity))
    :: known ().

#[global] Ltac2 Set MUTATIS_MUTANDIS.laws as known :=
  fun () =>
    constr:(@Bin.Signed.conversion.negation)
    :: constr:(@Bin.Signed.conversion.embedding)
    :: constr:(@Bin.Signed.conversion.difference)
    :: constr:(@Bin.Signed.conversion.difference.extension)
    :: constr:(@Bin.Signed.conversion.addition)
    :: constr:(@Bin.Signed.conversion.subtraction)
    :: constr:(@Bin.Signed.conversion.multiplication)
    :: constr:(@Bin.Signed.conversion.division)
    :: constr:(@Bin.Signed.conversion.ramp)
    :: constr:(@Bin.Signed.conversion.magnitude)
    :: constr:(@Bin.Signed.conversion.comparison)
    :: constr:(@Bin.Signed.conversion.comparison.equality)
    :: constr:(@Bin.Signed.conversion.minimum)
    :: constr:(@Bin.Signed.conversion.maximum)
    :: constr:(@Bin.Signed.conversion.order)
    :: constr:(@Bin.Signed.conversion.reflexive.order)
    :: known ().

End conversion. (* Signed.conversion *)

(* The laws of [sub.nat0.fast], read through [convert.into.integer] as those
 * of [Integer.sub.nat0].
 *)
Module difference. (* Signed.difference *)

(* Two differences agree when their sides balance crosswise. *)
(* Signed.difference.invariance *)
Theorem invariance
  : forall {a : Nat0.Fast} {b : Nat0.Fast} {c : Nat0.Fast} {d : Nat0.Fast},
      (a + d = c + b)%nat0_fast ->
      sub.nat0.fast a b = sub.nat0.fast c d.
Proof.
  intros a b c d e.
  mutatis mutandis in &e |- *.
  ipso (Integer.difference.nat0.invariance &e).
Qed.

(* Signed.difference.additivity *)
Theorem additivity
  : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
      sub.nat0.fast a b + sub.nat0.fast c d
      = sub.nat0.fast (a + c)%nat0_fast (b + d)%nat0_fast.
Proof.
  intros a b c d.
  mutatis mutandis in |- *.
  ipso (Integer.difference.nat0.additivity _ _ _ _).
Qed.

(* The difference's positive part with [b] is its negative part with [a]. *)
(* Signed.difference.specification *)
Theorem specification
  : forall (a : Nat0.Fast) (b : Nat0.Fast),
      (ramp (sub.nat0.fast a b) + b
        = ramp (negate (sub.nat0.fast a b)) + a)%nat0_fast.
Proof.
  intros a b.
  mutatis mutandis in |- *.
  ipso (Integer.difference.nat0.specification _ _).
Qed.

(* Signed.difference.identity *)
Theorem identity : forall (a : Nat0.Fast), sub.nat0.fast a 0%nat0_fast = convert.from.nat0.fast a.
Proof.
  intro a.
  mutatis mutandis in |- *.
  ipso (Integer.difference.nat0.right.identity _).
Qed.

(* Signed.difference.negation *)
Theorem negation : forall (b : Nat0.Fast), sub.nat0.fast 0%nat0_fast b = negate (convert.from.nat0.fast b).
Proof.
  intro b.
  mutatis mutandis in |- *.
  ipso (Integer.difference.nat0.left.negation _).
Qed.

End difference. (* Signed.difference *)

Module narrowing. (* Signed.narrowing *)

Module nat0. (* Signed.narrowing.nat0 *)

Module fast. (* Signed.narrowing.nat0.fast *)

(* Signed.narrowing.nat0.fast.retraction *)
Theorem retraction : forall (n : Nat0.Fast), convert.into.nat0.fast (convert.from.nat0.fast n) = Some n.
Proof.
  intro n.
  match &n with | | p end; simpl in |- *; quod idem est.
Qed.

(* Signed.narrowing.nat0.fast.specification *)
Theorem specification : forall (x : Signed) (n : Nat0.Fast), convert.into.nat0.fast x = Some n <-> x = convert.from.nat0.fast n.
Proof.
  intros x n.
  divide et impera.
  - intro e.
    match &x with | p | | p end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      leibniz <- (Option.some.injectivity &e) in |- *.
      simpl in |- *.
      quod idem est.
    + simpl in &e.
      leibniz <- (Option.some.injectivity &e) in |- *.
      simpl in |- *.
      quod idem est.
  - intro e.
    leibniz &e in |- *.
    ipso (narrowing.nat0.fast.retraction &n).
Qed.

End fast. (* Signed.narrowing.nat0.fast *)

End nat0. (* Signed.narrowing.nat0 *)

End narrowing. (* Signed.narrowing *)

Module magnitude. (* Signed.magnitude *)

Module negative. (* Signed.magnitude.negative *)

(* Signed.magnitude.negative.injectivity *)
Lemma injectivity
  : forall {p : Nat.Fast} {q : Nat.Fast}, (- p) = - q -> p = q.
Proof.
  intros p q e.
  mutatis mutandis in &e |- *.
  ipso (Integer.magnitude.negative.injectivity &e).
Qed.

End negative. (* Signed.magnitude.negative *)

Module positive. (* Signed.magnitude.positive *)

(* Signed.magnitude.positive.injectivity *)
Lemma injectivity
  : forall {p : Nat.Fast} {q : Nat.Fast}, (+ p) = + q -> p = q.
Proof.
  intros p q e.
  mutatis mutandis in &e |- *.
  ipso (Integer.magnitude.positive.injectivity &e).
Qed.

End positive. (* Signed.magnitude.positive *)

(* Signed.magnitude.injectivity *)
Theorem injectivity
  : forall (p : Nat.Fast) (q : Nat.Fast),
      ((- p) = - q -> p = q) /\ ((+ p) = + q -> p = q).
Proof.
  intros p q.
  divide et impera.
  - intro e.
    mutatis mutandis in &e |- *.
    ipso (Integer.magnitude.negative.injectivity &e).
  - intro e.
    mutatis mutandis in &e |- *.
    ipso (Integer.magnitude.positive.injectivity &e).
Qed.

End magnitude. (* Signed.magnitude *)

Module embedding. (* Signed.embedding *)

(* Signed.embedding.injectivity *)
Theorem injectivity
  : forall {m : Nat0.Fast} {n : Nat0.Fast},
      convert.from.nat0.fast m = convert.from.nat0.fast n -> m = n.
Proof.
  intros m n e.
  mutatis mutandis in &e |- *.
  ipso (Integer.embedding.injectivity &e).
Qed.

End embedding. (* Signed.embedding *)

Module negation. (* Signed.negation *)

(* Signed.negation.involution *)
Theorem involution : forall (x : Signed), negate (negate x) = x.
Proof.
  intro x.
  mutatis mutandis in |- *.
  ipso (Integer.negation.involution _).
Qed.

(* Signed.negation.additivity *)
Theorem additivity
  : forall (x : Signed) (y : Signed),
      negate (x + y) = negate x + negate y.
Proof.
  intros x y.
  mutatis mutandis in |- *.
  ipso (Integer.negation.additivity _ _).
Qed.

End negation. (* Signed.negation *)

Module addition. (* Signed.addition *)

(* Signed.addition.associativity *)
Theorem associativity
  : forall (x : Signed) (y : Signed) (z : Signed),
      (x + y) + z = x + (y + z).
Proof.
  intros x y z.
  mutatis mutandis in |- *.
  ipso (Integer.addition.associativity _ _ _).
Qed.

(* Signed.addition.commutativity *)
Theorem commutativity
  : forall (x : Signed) (y : Signed), x + y = y + x.
Proof.
  intros x y.
  mutatis mutandis in |- *.
  ipso (Integer.addition.commutativity _ _).
Qed.

Module left. (* Signed.addition.left *)

(* Signed.addition.left.identity *)
Theorem identity : forall (x : Signed), 0 + x = x.
Proof.
  intro x.
  mutatis mutandis in |- *.
  ipso (Integer.addition.left.identity _).
Qed.

(* Signed.addition.left.inverse *)
Theorem inverse : forall (x : Signed), negate x + x = 0.
Proof.
  intro x.
  mutatis mutandis in |- *.
  ipso (Integer.addition.left.inverse _).
Qed.

(* Signed.addition.left.cancellation *)
Theorem cancellation
  : forall {x : Signed} {y : Signed} {z : Signed},
      x + y = x + z -> y = z.
Proof.
  intros x y z e.
  mutatis mutandis in &e |- *.
  ipso (Integer.addition.left.cancellation &e).
Qed.

End left. (* Signed.addition.left *)

Module right. (* Signed.addition.right *)

(* Signed.addition.right.identity *)
Theorem identity : forall (x : Signed), x + 0 = x.
Proof.
  intro x.
  mutatis mutandis in |- *.
  ipso (Integer.addition.right.identity _).
Qed.

(* Signed.addition.right.inverse *)
Theorem inverse : forall (x : Signed), x + negate x = 0.
Proof.
  intro x.
  mutatis mutandis in |- *.
  ipso (Integer.addition.right.inverse _).
Qed.

(* Signed.addition.right.cancellation *)
Theorem cancellation
  : forall {x : Signed} {y : Signed} {z : Signed},
      x + y = z + y -> x = z.
Proof.
  intros x y z e.
  mutatis mutandis in &e |- *.
  ipso (Integer.addition.right.cancellation &e).
Qed.

End right. (* Signed.addition.right *)

(* Signed.addition.identity *)
Theorem identity
  : forall (x : Signed), (0 + x = x) /\ (x + 0 = x).
Proof.
  intro x.
  divide et impera.
  - mutatis mutandis in |- *.
    ipso (Integer.addition.left.identity _).
  - mutatis mutandis in |- *.
    ipso (Integer.addition.right.identity _).
Qed.

(* Signed.addition.inverse *)
Theorem inverse
  : forall (x : Signed), (negate x + x = 0) /\ (x + negate x = 0).
Proof.
  intro x.
  divide et impera.
  - mutatis mutandis in |- *.
    ipso (Integer.addition.left.inverse _).
  - mutatis mutandis in |- *.
    ipso (Integer.addition.right.inverse _).
Qed.

(* Signed.addition.cancellativity *)
Theorem cancellativity
  : forall (x : Signed) (y : Signed) (z : Signed),
      (x + y = x + z -> y = z) /\ (x + y = z + y -> x = z).
Proof.
  intros x y z.
  divide et impera.
  - intro e.
    mutatis mutandis in &e |- *.
    ipso (Integer.addition.left.cancellation &e).
  - intro e.
    mutatis mutandis in &e |- *.
    ipso (Integer.addition.right.cancellation &e).
Qed.

Module inversion. (* Signed.addition.inversion *)

(* Signed.addition.inversion.subtraction *)
Theorem subtraction
  : forall (x : Signed) (y : Signed), (x - y) + y = x.
Proof.
  intros x y.
  mutatis mutandis in |- *.
  ipso (Integer.addition.inversion.subtraction _ _).
Qed.

End inversion. (* Signed.addition.inversion *)

Module order. (* Signed.addition.order *)

Module strict. (* Signed.addition.order.strict *)

(* Signed.addition.order.strict.monotonicity *)
Theorem monotonicity : forall (x : Signed) (y : Signed) (z : Signed), y < z -> x + y < x + z.
Proof.
  intros x y z h.
  mutatis mutandis in &h |- *.
  ipso (Integer.addition.order.strict.monotonicity _ _ _ &h).
Qed.

(* Signed.addition.order.strict.cancellation *)
Theorem cancellation : forall (x : Signed) (y : Signed) (z : Signed), x + y < x + z -> y < z.
Proof.
  intros x y z h.
  mutatis mutandis in &h |- *.
  ipso (Integer.addition.order.strict.cancellation _ _ _ &h).
Qed.

End strict. (* Signed.addition.order.strict *)

(* Signed.addition.order.monotonicity *)
Theorem monotonicity : forall (x : Signed) (y : Signed) (z : Signed), y <= z -> x + y <= x + z.
Proof.
  intros x y z h.
  mutatis mutandis in &h |- *.
  ipso (Integer.addition.order.monotonicity _ _ _ &h).
Qed.

Module mixed. (* Signed.addition.order.mixed *)

(* Signed.addition.order.mixed.monotonicity *)
Theorem monotonicity
  : forall (a : Signed) (b : Signed) (c : Signed) (d : Signed), a <= c -> b < d -> a + b < c + d.
Proof.
  intros a b c d h k.
  mutatis mutandis in &h, &k |- *.
  ipso (Integer.addition.order.mixed.monotonicity _ _ _ _ &h &k).
Qed.

End mixed. (* Signed.addition.order.mixed *)

(* Signed.addition.order.accumulation *)
Theorem accumulation
  : forall (a : Signed) (b : Signed) (c : Signed) (d : Signed), a <= c -> b <= d -> a + b <= c + d.
Proof.
  intros a b c d h k.
  mutatis mutandis in &h, &k |- *.
  ipso (Integer.addition.order.accumulation _ _ _ _ &h &k).
Qed.

End order. (* Signed.addition.order *)

End addition. (* Signed.addition *)

Module subtraction. (* Signed.subtraction *)

(* Signed.subtraction.specification *)
Theorem specification
  : forall (x : Signed) (y : Signed), x - y = x + negate y.
Proof.
  intros x y.
  mutatis mutandis in |- *.
  ipso (Integer.subtraction.specification _ _).
Qed.

Module inversion. (* Signed.subtraction.inversion *)

(* Signed.subtraction.inversion.addition *)
Theorem addition
  : forall (x : Signed) (y : Signed), (x + y) - y = x.
Proof.
  intros x y.
  mutatis mutandis in |- *.
  ipso (Integer.subtraction.inversion.addition _ _).
Qed.

End inversion. (* Signed.subtraction.inversion *)

Module right. (* Signed.subtraction.right *)

(* Signed.subtraction.right.identity *)
Theorem identity : forall (x : Signed), x - 0 = x.
Proof.
  intros x.
  mutatis mutandis in |- *.
  ipso (Integer.subtraction.right.identity _).
Qed.

End right. (* Signed.subtraction.right *)

End subtraction. (* Signed.subtraction *)

Module order. (* Signed.order *)

Module strict. (* Signed.order.strict *)

(* Signed.order.strict.irreflexivity *)
Theorem irreflexivity : forall (x : Signed), ~ (x < x).
Proof.
  intro x.
  mutatis mutandis in |- *.
  ipso (Integer.order.strict.irreflexivity _).
Qed.

(* Signed.order.strict.transitivity *)
Theorem transitivity
  : forall {x : Signed} {y : Signed} {z : Signed},
      x < y -> y < z -> x < z.
Proof.
  intros x y z h1 h2.
  mutatis mutandis in &h1, &h2 |- *.
  ipso (Integer.order.strict.transitivity &h1 &h2).
Qed.

End strict. (* Signed.order.strict *)

Module sign. (* Signed.order.sign *)

(* Signed.order.sign.negativity *)
Theorem negativity : forall (p : Nat.Fast), Bin.Signed.Negative p < 0.
Proof.
  intro p.
  mutatis mutandis in |- *.
  ipso (Integer.order.sign.negativity _).
Qed.

(* Signed.order.sign.positivity *)
Theorem positivity : forall (p : Nat.Fast), 0 < Bin.Signed.Positive p.
Proof.
  intro p.
  mutatis mutandis in |- *.
  ipso (Integer.order.sign.positivity _).
Qed.

End sign. (* Signed.order.sign *)

Module negation. (* Signed.order.negation *)

Module strict. (* Signed.order.negation.strict *)

(* Signed.order.negation.strict.reversal *)
Theorem reversal : forall (x : Signed) (y : Signed), x < y <-> negate y < negate x.
Proof.
  intros x y.
  let proof law :=
    Integer.order.negation.strict.reversal (convert.into.integer &x) (convert.into.integer &y).
  divide et impera.
  - intro h.
    mutatis mutandis in &h |- *.
    ipso (modus aequans &law, &h).
  - intro h.
    mutatis mutandis in &h |- *.
    ipso (modus aequans &law, &h).
Qed.

End strict. (* Signed.order.negation.strict *)

(* Signed.order.negation.reversal *)
Theorem reversal : forall (x : Signed) (y : Signed), x <= y -> negate y <= negate x.
Proof.
  intros x y h.
  mutatis mutandis in &h |- *.
  ipso (Integer.order.negation.reversal _ _ &h).
Qed.

End negation. (* Signed.order.negation *)

Module subtraction. (* Signed.order.subtraction *)

Module left. (* Signed.order.subtraction.left *)

(* Signed.order.subtraction.left.monotonicity *)
Theorem monotonicity : forall (x : Signed) (y : Signed) (z : Signed), y < z -> y - x < z - x.
Proof.
  intros x y z h.
  mutatis mutandis in &h |- *.
  ipso (Integer.order.subtraction.left.monotonicity _ _ _ &h).
Qed.

End left. (* Signed.order.subtraction.left *)

Module right. (* Signed.order.subtraction.right *)

(* Signed.order.subtraction.right.antitonicity *)
Theorem antitonicity : forall (x : Signed) (y : Signed) (z : Signed), y < z -> x - z < x - y.
Proof.
  intros x y z h.
  mutatis mutandis in &h |- *.
  ipso (Integer.order.subtraction.right.antitonicity _ _ _ &h).
Qed.

End right. (* Signed.order.subtraction.right *)

(* Signed.order.subtraction.positivity *)
Theorem positivity : forall (x : Signed) (y : Signed), x < y <-> 0 < y - x.
Proof.
  intros x y.
  let proof law :=
    Integer.order.subtraction.positivity (convert.into.integer &x) (convert.into.integer &y).
  divide et impera.
  - intro h.
    mutatis mutandis in &h |- *.
    ipso (modus aequans &law, &h).
  - intro h.
    mutatis mutandis in &h |- *.
    ipso (modus aequans &law, &h).
Qed.

End subtraction. (* Signed.order.subtraction *)

Module incrementation. (* Signed.order.incrementation *)

(* Signed.order.incrementation.extensivity *)
Theorem extensivity : forall (x : Signed), x < x + (+ Nat.Fast.Unity).
Proof.
  intro x.
  mutatis mutandis in |- *.
  ipso (Integer.order.incrementation.extensivity _).
Qed.

(* Signed.order.incrementation.specification *)
Theorem specification : forall (x : Signed) (y : Signed), x < y <-> x + (+ Nat.Fast.Unity) <= y.
Proof.
  intros x y.
  let proof law :=
    Integer.order.incrementation.specification (convert.into.integer &x) (convert.into.integer &y).
  divide et impera.
  - intro h.
    mutatis mutandis in &h |- *.
    ipso (modus aequans &law, &h).
  - intro h.
    mutatis mutandis in &h |- *.
    ipso (modus aequans &law, &h).
Qed.

(* Signed.order.incrementation.adjacency *)
Theorem adjacency : forall (x : Signed) (y : Signed), ~ (x < y /\ y < x + (+ Nat.Fast.Unity)).
Proof.
  intros x y.
  simpl (~ _) in |- *.
  intro h.
  match &h with | above below end.
  mutatis mutandis in &above, &below.
  ex (Integer.order.incrementation.adjacency
        (convert.into.integer &x) (convert.into.integer &y) (conjoin &above, &below))
    quodlibet.
Qed.

End incrementation. (* Signed.order.incrementation *)

Module decrementation. (* Signed.order.decrementation *)

(* Signed.order.decrementation.extensivity *)
Theorem extensivity : forall (x : Signed), x - (+ Nat.Fast.Unity) < x.
Proof.
  intro x.
  mutatis mutandis in |- *.
  ipso (Integer.order.decrementation.extensivity _).
Qed.

End decrementation. (* Signed.order.decrementation *)

(* Signed.order.discreteness *)
Theorem discreteness : forall (x : Signed) (y : Signed), x < y + (+ Nat.Fast.Unity) <-> x <= y.
Proof.
  intros x y.
  let proof law :=
    Integer.order.discreteness (convert.into.integer &x) (convert.into.integer &y).
  divide et impera.
  - intro h.
    mutatis mutandis in &h |- *.
    ipso (modus aequans &law, &h).
  - intro h.
    mutatis mutandis in &h |- *.
    ipso (modus aequans &law, &h).
Qed.

Module embedding. (* Signed.order.embedding *)

(* Signed.order.embedding.preservation *)
Theorem preservation
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      Nat0.Fast.LessThan m n <-> LessThan (convert.from.nat0.fast m) (convert.from.nat0.fast n).
Proof.
  intros m n.
  let proof law :=
    Integer.order.embedding.preservation
      (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &n).
  divide et impera.
  - intro h.
    mutatis mutandis in &h |- *.
    ipso (modus aequans &law, &h).
  - intro h.
    mutatis mutandis in &h |- *.
    ipso (modus aequans &law, &h).
Qed.

(* Signed.order.embedding.nonnegativity *)
Theorem nonnegativity : forall (n : Nat0.Fast), 0 <= convert.from.nat0.fast n.
Proof.
  intro n.
  mutatis mutandis in |- *.
  ipso (Integer.order.embedding.nonnegativity _).
Qed.

End embedding. (* Signed.order.embedding *)

End order. (* Signed.order *)

Module multiplication. (* Signed.multiplication *)

(* Signed.multiplication.commutativity *)
Theorem commutativity
  : forall (x : Signed) (y : Signed), x * y = y * x.
Proof.
  intros x y.
  mutatis mutandis in |- *.
  ipso (Integer.multiplication.commutativity _ _).
Qed.

(* Signed.multiplication.associativity *)
Theorem associativity
  : forall (x : Signed) (y : Signed) (z : Signed),
      (x * y) * z = x * (y * z).
Proof.
  intros x y z.
  mutatis mutandis in |- *.
  ipso (Integer.multiplication.associativity _ _ _).
Qed.

(* Signed.multiplication.identity *)
Theorem identity
  : forall (x : Signed), ((+ Nat.Fast.Unity) * x = x) /\ (x * (+ Nat.Fast.Unity) = x).
Proof.
  intro x.
  divide et impera.
  - mutatis mutandis in |- *.
    ipso (Integer.multiplication.left.identity _).
  - mutatis mutandis in |- *.
    ipso (Integer.multiplication.right.identity _).
Qed.

(* Signed.multiplication.annihilation *)
Theorem annihilation
  : forall (x : Signed), (0 * x = 0) /\ (x * 0 = 0).
Proof.
  intro x.
  divide et impera.
  - mutatis mutandis in |- *.
    ipso (Integer.multiplication.left.annihilation _).
  - mutatis mutandis in |- *.
    ipso (Integer.multiplication.right.annihilation _).
Qed.

Module distributivity. (* Signed.multiplication.distributivity *)

Module over. (* Signed.multiplication.distributivity.over *)

(* Signed.multiplication.distributivity.over.addition *)
Theorem addition
  : forall (x : Signed) (y : Signed) (z : Signed),
      (x * (y + z) = (x * y) + (x * z)) /\ ((y + z) * x = (y * x) + (z * x)).
Proof.
  intros x y z.
  divide et impera.
  - mutatis mutandis in |- *.
    ipso (Integer.multiplication.left.distributivity.over.addition _ _ _).
  - mutatis mutandis in |- *.
    ipso (Integer.multiplication.right.distributivity.over.addition _ _ _).
Qed.

End over. (* Signed.multiplication.distributivity.over *)

End distributivity. (* Signed.multiplication.distributivity *)

(* Signed.multiplication.cancellation *)
Theorem cancellation
  : forall (k : Signed) (x : Signed) (y : Signed),
      ~ (k = 0) -> k * x = k * y -> x = y.
Proof.
  intros k x y n e.
  mutatis mutandis in &n, &e |- *.
  ipso (Integer.multiplication.cancellation _ _ _ &n &e).
Qed.

(* Signed.multiplication.magnitude *)
Theorem magnitude
  : forall (x : Signed) (y : Signed),
      abs (x * y) = (abs x * abs y)%nat0_fast.
Proof.
  intros x y.
  mutatis mutandis in |- *.
  ipso (Integer.multiplication.magnitude _ _).
Qed.

Module left. (* Signed.multiplication.left *)

(* Signed.multiplication.left.negation *)
Theorem negation : forall (x : Signed) (y : Signed), negate x * y = negate (x * y).
Proof.
  intros x y.
  mutatis mutandis in |- *.
  ipso (Integer.multiplication.left.negation _ _).
Qed.

Module order. (* Signed.multiplication.left.order *)

Module strict. (* Signed.multiplication.left.order.strict *)

(* Signed.multiplication.left.order.strict.monotonicity *)
Theorem monotonicity
  : forall (k : Signed) (x : Signed) (y : Signed), 0 < k -> x < y -> k * x < k * y.
Proof.
  intros k x y hk h.
  mutatis mutandis in &hk, &h |- *.
  ipso (Integer.multiplication.left.order.strict.monotonicity _ _ _ &hk &h).
Qed.

(* Signed.multiplication.left.order.strict.reversal *)
Theorem reversal
  : forall (k : Signed) (x : Signed) (y : Signed), k < 0 -> x < y -> k * y < k * x.
Proof.
  intros k x y hk h.
  mutatis mutandis in &hk, &h |- *.
  ipso (Integer.multiplication.left.order.strict.reversal _ _ _ &hk &h).
Qed.

End strict. (* Signed.multiplication.left.order.strict *)

(* Signed.multiplication.left.order.monotonicity *)
Theorem monotonicity
  : forall (k : Signed) (x : Signed) (y : Signed), 0 <= k -> x <= y -> k * x <= k * y.
Proof.
  intros k x y hk h.
  mutatis mutandis in &hk, &h |- *.
  ipso (Integer.multiplication.left.order.monotonicity _ _ _ &hk &h).
Qed.

End order. (* Signed.multiplication.left.order *)

End left. (* Signed.multiplication.left *)

Module sign. (* Signed.multiplication.sign *)

(* Signed.multiplication.sign.positivity *)
Theorem positivity : forall (x : Signed) (y : Signed), 0 < x -> 0 < y -> 0 < x * y.
Proof.
  intros x y hx hy.
  mutatis mutandis in &hx, &hy |- *.
  ipso (Integer.multiplication.sign.positivity _ _ &hx &hy).
Qed.

Module negation. (* Signed.multiplication.sign.negation *)

(* Signed.multiplication.sign.negation.positivity *)
Theorem positivity : forall (x : Signed) (y : Signed), x < 0 -> y < 0 -> 0 < x * y.
Proof.
  intros x y hx hy.
  mutatis mutandis in &hx, &hy |- *.
  ipso (Integer.multiplication.sign.negation.positivity _ _ &hx &hy).
Qed.

End negation. (* Signed.multiplication.sign.negation *)

Module left. (* Signed.multiplication.sign.left *)

(* Signed.multiplication.sign.left.negativity *)
Theorem negativity : forall (x : Signed) (y : Signed), x < 0 -> 0 < y -> x * y < 0.
Proof.
  intros x y hx hy.
  mutatis mutandis in &hx, &hy |- *.
  ipso (Integer.multiplication.sign.left.negativity _ _ &hx &hy).
Qed.

End left. (* Signed.multiplication.sign.left *)

Module right. (* Signed.multiplication.sign.right *)

(* Signed.multiplication.sign.right.negativity *)
Theorem negativity : forall (x : Signed) (y : Signed), 0 < x -> y < 0 -> x * y < 0.
Proof.
  intros x y hx hy.
  mutatis mutandis in &hx, &hy |- *.
  ipso (Integer.multiplication.sign.right.negativity _ _ &hx &hy).
Qed.

End right. (* Signed.multiplication.sign.right *)

End sign. (* Signed.multiplication.sign *)

End multiplication. (* Signed.multiplication *)

Module division. (* Signed.division *)

(* Signed.division.magnitude *)
Theorem magnitude
  : forall (x : Signed) (d : Nat.Fast),
      abs (x /. d) = (abs x /. d)%nat0_fast.
Proof.
  intros x d.
  mutatis mutandis in |- *.
  ipso (Integer.division.magnitude _ _).
Qed.

(* Signed.division.invariance *)
Theorem invariance
  : forall (x : Signed) (d : Nat.Fast) (k : Nat.Fast),
      ((+ k) * x) /. (k * d)%nat_fast = x /. d.
Proof.
  intros x d k.
  mutatis mutandis in |- *.
  ipso (Integer.division.invariance _ _ _).
Qed.

End division. (* Signed.division *)

Module comparison. (* Signed.comparison *)

(* Signed.comparison.antisymmetry *)
Theorem antisymmetry
  : forall (x : Signed) (y : Signed),
      compare x y = Comparison.transpose (compare y x).
Proof.
  intros x y.
  mutatis mutandis in |- *.
  ipso (Integer.comparison.antisymmetry _ _).
Qed.

(* Signed.comparison.specification *)
Theorem specification
  : forall (x : Signed) (y : Signed),
      (compare x y = Comparison.Less <-> x < y) /\ (compare x y = Comparison.Equal <-> x = y).
Proof.
  intros x y.
  let proof s := Integer.comparison.specification (convert.into.integer &x) (convert.into.integer &y).
  match &s with | strict equality end.
  divide et impera.
  - divide et impera.
    + intro c.
      mutatis mutandis in &c |- *.
      ipso (modus aequans &strict, &c).
    + intro h.
      mutatis mutandis in &h |- *.
      ipso (modus aequans &strict, &h).
  - divide et impera.
    + intro c.
      mutatis mutandis in &c |- *.
      ipso (modus aequans &equality, &c).
    + intro e.
      mutatis mutandis in &e |- *.
      ipso (modus aequans &equality, &e).
Qed.

(* Signed.comparison.translation *)
Theorem translation
  : forall (z : Signed) (x : Signed) (y : Signed), compare (z + x) (z + y) = compare x y.
Proof.
  intros z x y.
  mutatis mutandis in |- *.
  ipso (Integer.comparison.translation _ _ _).
Qed.

(* Signed.comparison.negation *)
Theorem negation : forall (x : Signed) (y : Signed), compare (negate x) (negate y) = compare y x.
Proof.
  intros x y.
  mutatis mutandis in |- *.
  ipso (Integer.comparison.negation _ _).
Qed.

End comparison. (* Signed.comparison *)

Module minimum. (* Signed.minimum *)

Module left. (* Signed.minimum.left *)

Module distributivity. (* Signed.minimum.left.distributivity *)

(* Signed.minimum.left.distributivity.addition *)
Theorem addition : forall (z : Signed) (x : Signed) (y : Signed), z + min x y = min (z + x) (z + y).
Proof.
  intros z x y.
  mutatis mutandis in |- *.
  ipso (Integer.minimum.left.distributivity.addition _ _ _).
Qed.

End distributivity. (* Signed.minimum.left.distributivity *)

End left. (* Signed.minimum.left *)

(* Signed.minimum.duality *)
Theorem duality : forall (x : Signed) (y : Signed), negate (min x y) = max (negate x) (negate y).
Proof.
  intros x y.
  mutatis mutandis in |- *.
  ipso (Integer.minimum.duality _ _).
Qed.

End minimum. (* Signed.minimum *)

Module maximum. (* Signed.maximum *)

Module left. (* Signed.maximum.left *)

Module distributivity. (* Signed.maximum.left.distributivity *)

(* Signed.maximum.left.distributivity.addition *)
Theorem addition : forall (z : Signed) (x : Signed) (y : Signed), z + max x y = max (z + x) (z + y).
Proof.
  intros z x y.
  mutatis mutandis in |- *.
  ipso (Integer.maximum.left.distributivity.addition _ _ _).
Qed.

End distributivity. (* Signed.maximum.left.distributivity *)

End left. (* Signed.maximum.left *)

End maximum. (* Signed.maximum *)

End Signed. (* Bin.Signed *)

Abbreviation Signed := Signed.T.

End Bin. (* Bin *)

Export (notations) Bin.Signed.

(* What makes the minus of a negative literal parse. [Literal.Signed] lets
 * [convert.from.numeral] receive a sign, but puts none in the grammar: with
 * the prelude off nothing makes [-1011] a term, and without this line
 * [(-1011)%b_signed] is a syntax error at the [-]. Declared outside the
 * module, where it does not collide with the [Local] [- p] for [Negative].
 * A negative value still prints as [(-1011)%b_signed], from
 * [convert.into.numeral] below.
 *)
Notation "- x" := (Bin.Signed.negate x)
  (at level 35, right associativity, only parsing)
  : jw_bin_signed_scope.

(* A number of the type is written in binary digits under its scope,
 * [1011%b_signed] for eleven and [(-1011)%b_signed] for minus eleven, and a
 * closed one prints that way; a literal with any other digit is refused.
 *)
Number Notation Bin.Signed.T Bin.Signed.convert.from.numeral Bin.Signed.convert.into.numeral
  : jw_bin_signed_scope.

(* A [Nat.Fast] stands wherever a [Bin.Signed] is expected, read as its [Positive],
 * and a [Nat0.Fast] through [convert.from.nat0.fast]; both are printed where
 * they happened. The direct [Nat.Fast >-> Bin.Signed] and the indirect one through
 * [Nat0.Fast] give the same term, as [Nat]'s two paths into [Integer] do.
 *)
Coercion Bin.Signed.Positive : Nat.Fast >-> Bin.Signed.
Coercion Bin.Signed.convert.from.nat0.fast : Nat0.Fast >-> Bin.Signed.
Add Printing Coercion Bin.Signed.Positive.
Add Printing Coercion Bin.Signed.convert.from.nat0.fast.

(* [<] is not well founded on a signed type, there being no least value, so
 * the descent is on the magnitude: [abs] lands in [Nat0.Fast], where [<]
 * is well founded, and [Induced] pulls that back. [Integer] descends the same
 * way over [Nat0].
 *)
Instance Bin_Signed_magnitude_well_founded
  : WF (Induced (<)%nat0_fast Bin.Signed.abs) :=
  WF.induced.preservation (<)%nat0_fast Bin.Signed.abs
    Nat0_Fast_less_than_well_founded.

Instance Bin_Signed_ordered
  : Ordered Bin.Signed.compare (<)%b_signed :=
  {| Ordered.transitivity  := @Bin.Signed.order.strict.transitivity
   ; Ordered.specification := Bin.Signed.comparison.specification
   ; Ordered.antisymmetry  := Bin.Signed.comparison.antisymmetry |}.

Instance Bin_Signed_add_monoid
  : Monoid Bin.Signed.add Bin.Signed.Zero :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Bin.Signed.addition.associativity |}
   ; Monoid.identity := Bin.Signed.addition.identity |}.

Instance Bin_Signed_add_commutative : Commutative Bin.Signed.add :=
  {| Commutative.commutativity := Bin.Signed.addition.commutativity |}.

(* What the signed type buys over [Nat0.Fast]: every value has an inverse,
 * so the additive monoid becomes a group.
 *)
Instance Bin_Signed_add_group
  : Group Bin.Signed.add Bin.Signed.Zero Bin.Signed.negate :=
  {| Group.monoid  := Bin_Signed_add_monoid
   ; Group.inverse := Bin.Signed.addition.inverse |}.

Instance Bin_Signed_add_abelian_group
  : Group.Abelian Bin.Signed.add Bin.Signed.Zero Bin.Signed.negate :=
  {| Group.Abelian.group       := Bin_Signed_add_group
   ; Group.Abelian.commutative := Bin_Signed_add_commutative |}.

Instance Bin_Signed_mul_monoid
  : Monoid Bin.Signed.mul Nat.Fast.Unity :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Bin.Signed.multiplication.associativity |}
   ; Monoid.identity := Bin.Signed.multiplication.identity |}.

Instance Bin_Signed_mul_commutative : Commutative Bin.Signed.mul :=
  {| Commutative.commutativity := Bin.Signed.multiplication.commutativity |}.

Instance Bin_Signed_ring
  : Ring Bin.Signed.add Bin.Signed.Zero Bin.Signed.negate Bin.Signed.mul
      Nat.Fast.Unity :=
  {| Ring.abelian_group  := Bin_Signed_add_abelian_group
   ; Ring.monoid         := Bin_Signed_mul_monoid
   ; Ring.distributivity := Bin.Signed.multiplication.distributivity.over.addition |}.
