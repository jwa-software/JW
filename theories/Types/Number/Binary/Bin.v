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
  lemma embedding
    : forall (n : Nat0.Fast),
        convert.into.integer (convert.from.nat0.fast n)
        = Integer.convert.from.nat0 (Nat0.Fast.convert.into.nat0 n).
  {
    intro n.
    match n with | | q end.
    -
      simpl in |- *.
      quod idem est.
    -
      simpl in |- *.
      quod idem est.
  }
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
      (&embedding (p /. &d)%nat0_fast), &c in |- *.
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
    leibniz (&embedding (p /. &d)%nat0_fast), &c in |- *.
    quod idem est.
Qed.

(* Signed.conversion.ramp *)
Theorem ramp
  : forall (x : Signed), Nat0.Fast.convert.into.nat0 (ramp x) = Integer.ramp (convert.into.integer x).
Proof.
  intros x.
  match &x with | Negative p | Zero | Positive p end; simpl in |- *; quod idem est.
Qed.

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
  let proof f := congru Nat0.Fast.convert.into.nat0, &e.
  leibniz
    (Nat0.Fast.conversion.addition &a &d),
    (Nat0.Fast.conversion.addition &c &b)
    in &f.
  lemma facto
    : convert.into.integer (sub.nat0.fast &a &b) = convert.into.integer (sub.nat0.fast &c &d).
  {
    leibniz
      (conversion.difference.extension &a &b),
      (conversion.difference.extension &c &d)
      in |- *.
    ipso (Integer.difference.nat0.well_definedness &f).
  }
  ipso (conversion.injectivity &facto).
Qed.

(* Signed.difference.additivity *)
Theorem additivity
  : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
      sub.nat0.fast a b + sub.nat0.fast c d
      = sub.nat0.fast (a + c)%nat0_fast (b + d)%nat0_fast.
Proof.
  intros a b c d.
  lemma facto
    : convert.into.integer (sub.nat0.fast &a &b + sub.nat0.fast &c &d)
      = convert.into.integer
          (sub.nat0.fast (&a + &c)%nat0_fast (&b + &d)%nat0_fast).
  {
    leibniz
      (conversion.addition (sub.nat0.fast &a &b) (sub.nat0.fast &c &d)),
      (conversion.difference.extension &a &b),
      (conversion.difference.extension &c &d),
      (conversion.difference.extension (&a + &c)%nat0_fast (&b + &d)%nat0_fast),
      (Nat0.Fast.conversion.addition &a &c),
      (Nat0.Fast.conversion.addition &b &d)
      in |- *.
    ipso
      (Integer.difference.nat0.additivity
        (Nat0.Fast.convert.into.nat0 &a) (Nat0.Fast.convert.into.nat0 &b)
        (Nat0.Fast.convert.into.nat0 &c) (Nat0.Fast.convert.into.nat0 &d)).
  }
  ipso (conversion.injectivity &facto).
Qed.

(* The difference's positive part with [b] is its negative part with [a]. *)
(* Signed.difference.specification *)
Theorem specification
  : forall (a : Nat0.Fast) (b : Nat0.Fast),
      (ramp (sub.nat0.fast a b) + b
        = ramp (negate (sub.nat0.fast a b)) + a)%nat0_fast.
Proof.
  intros a b.
  lemma facto
    : Nat0.Fast.convert.into.nat0 (ramp (sub.nat0.fast &a &b) + &b)%nat0_fast
      = Nat0.Fast.convert.into.nat0
          (ramp (negate (sub.nat0.fast &a &b)) + &a)%nat0_fast.
  {
    leibniz
      (Nat0.Fast.conversion.addition (ramp (sub.nat0.fast &a &b)) &b),
      (Nat0.Fast.conversion.addition (ramp (negate (sub.nat0.fast &a &b))) &a),
      (conversion.ramp (sub.nat0.fast &a &b)),
      (conversion.ramp (negate (sub.nat0.fast &a &b))),
      (conversion.negation (sub.nat0.fast &a &b)),
      (conversion.difference.extension &a &b)
      in |- *.
    ipso
      (Integer.difference.nat0.specification (Nat0.Fast.convert.into.nat0 &a) (Nat0.Fast.convert.into.nat0 &b)).
  }
  ipso (Nat0.Fast.conversion.injectivity &facto).
Qed.

(* Signed.difference.identity *)
Theorem identity : forall (a : Nat0.Fast), sub.nat0.fast a 0%nat0_fast = convert.from.nat0.fast a.
Proof.
  intro a.
  match &a with | | p end; simpl in |- *; quod idem est.
Qed.

(* Signed.difference.negation *)
Theorem negation : forall (b : Nat0.Fast), sub.nat0.fast 0%nat0_fast b = negate (convert.from.nat0.fast b).
Proof.
  intro b.
  match &b with | | q end; simpl in |- *; quod idem est.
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
  congru (fun (x : Signed) . match x with | - r => r | 0 => p | + _ => p end), e |- e'.
  simpl in e'.
  ipso e'.
Qed.

End negative. (* Signed.magnitude.negative *)

Module positive. (* Signed.magnitude.positive *)

(* Signed.magnitude.positive.injectivity *)
Lemma injectivity
  : forall {p : Nat.Fast} {q : Nat.Fast}, (+ p) = + q -> p = q.
Proof.
  intros p q e.
  congru (fun (x : Signed) . match x with | - _ => p | 0 => p | + r => r end), e |- e'.
  simpl in e'.
  ipso e'.
Qed.

End positive. (* Signed.magnitude.positive *)

(* Signed.magnitude.injectivity *)
Theorem injectivity
  : forall (p : Nat.Fast) (q : Nat.Fast),
      ((- p) = - q -> p = q) /\ ((+ p) = + q -> p = q).
Proof.
  intros p q.
  divide et impera.
  - ipso (@magnitude.negative.injectivity p q).
  - ipso (@magnitude.positive.injectivity p q).
Qed.

End magnitude. (* Signed.magnitude *)

Module embedding. (* Signed.embedding *)

(* Signed.embedding.injectivity *)
Theorem injectivity
  : forall {m : Nat0.Fast} {n : Nat0.Fast},
      convert.from.nat0.fast m = convert.from.nat0.fast n -> m = n.
Proof.
  intros m n e.
  match &m with | | p end; match &n with | | q end.
  - quod idem est.
  - simpl in &e.
    ex &e quodlibet.
  - simpl in &e.
    ex &e quodlibet.
  - simpl in &e.
    let proof e' := magnitude.positive.injectivity &e.
    leibniz &e' in |- *.
    quod idem est.
Qed.

End embedding. (* Signed.embedding *)

Module negation. (* Signed.negation *)

(* Signed.negation.involution *)
Theorem involution : forall (x : Signed), negate (negate x) = x.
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

(* Signed.negation.additivity *)
Theorem additivity
  : forall (x : Signed) (y : Signed),
      negate (x + y) = negate x + negate y.
Proof.
  intros x y.
  lemma f : convert.into.integer (negate (&x + &y)) = convert.into.integer (negate &x + negate &y).
  {
    leibniz (conversion.negation (&x + &y)), (conversion.addition &x &y),
            (conversion.addition (negate &x) (negate &y)),
            (conversion.negation &x), (conversion.negation &y) in |- *.
    ipso (Integer.negation.additivity (convert.into.integer &x) (convert.into.integer &y)).
  }
  ipso (conversion.injectivity &f).
Qed.

End negation. (* Signed.negation *)

Module addition. (* Signed.addition *)

(* Signed.addition.associativity *)
Theorem associativity
  : forall (x : Signed) (y : Signed) (z : Signed),
      (x + y) + z = x + (y + z).
Proof.
  intros x y z.
  lemma f : convert.into.integer ((&x + &y) + &z) = convert.into.integer (&x + (&y + &z)).
  {
    leibniz (conversion.addition (&x + &y) &z), (conversion.addition &x &y),
            (conversion.addition &x (&y + &z)), (conversion.addition &y &z) in |- *.
    ipso (Integer.addition.associativity
            (convert.into.integer &x) (convert.into.integer &y) (convert.into.integer &z)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* Signed.addition.commutativity *)
Theorem commutativity
  : forall (x : Signed) (y : Signed), x + y = y + x.
Proof.
  intros x y.
  lemma f : convert.into.integer (&x + &y) = convert.into.integer (&y + &x).
  {
    leibniz (conversion.addition &x &y), (conversion.addition &y &x) in |- *.
    ipso (Integer.addition.commutativity (convert.into.integer &x) (convert.into.integer &y)).
  }
  ipso (conversion.injectivity &f).
Qed.

Module left. (* Signed.addition.left *)

(* Signed.addition.left.identity *)
Theorem identity : forall (x : Signed), 0 + x = x.
Proof.
  intro x.
  lemma f : convert.into.integer (0 + &x) = convert.into.integer &x.
  {
    leibniz (conversion.addition 0 &x) in |- *.
    ipso (Integer.addition.left.identity (convert.into.integer &x)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* Signed.addition.left.inverse *)
Theorem inverse : forall (x : Signed), negate x + x = 0.
Proof.
  intro x.
  lemma f : convert.into.integer (negate &x + &x) = convert.into.integer 0.
  {
    leibniz (conversion.addition (negate &x) &x), (conversion.negation &x) in |- *.
    ipso (Integer.addition.left.inverse (convert.into.integer &x)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* Signed.addition.left.cancellation *)
Theorem cancellation
  : forall {x : Signed} {y : Signed} {z : Signed},
      x + y = x + z -> y = z.
Proof.
  intros x y z e.
  let proof f := congru convert.into.integer, &e.
  leibniz (conversion.addition &x &y), (conversion.addition &x &z) in &f.
  ipso (conversion.injectivity
          (@Integer.addition.left.cancellation
            (convert.into.integer &x) (convert.into.integer &y) (convert.into.integer &z) &f)).
Qed.

End left. (* Signed.addition.left *)

Module right. (* Signed.addition.right *)

(* Signed.addition.right.identity *)
Theorem identity : forall (x : Signed), x + 0 = x.
Proof.
  intro x.
  lemma f : convert.into.integer (&x + 0) = convert.into.integer &x.
  {
    leibniz (conversion.addition &x 0) in |- *.
    ipso (Integer.addition.right.identity (convert.into.integer &x)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* Signed.addition.right.inverse *)
Theorem inverse : forall (x : Signed), x + negate x = 0.
Proof.
  intro x.
  lemma f : convert.into.integer (&x + negate &x) = convert.into.integer 0.
  {
    leibniz (conversion.addition &x (negate &x)), (conversion.negation &x) in |- *.
    ipso (Integer.addition.right.inverse (convert.into.integer &x)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* Signed.addition.right.cancellation *)
Theorem cancellation
  : forall {x : Signed} {y : Signed} {z : Signed},
      x + y = z + y -> x = z.
Proof.
  intros x y z e.
  let proof f := congru convert.into.integer, &e.
  leibniz (conversion.addition &x &y), (conversion.addition &z &y) in &f.
  ipso (conversion.injectivity
          (@Integer.addition.right.cancellation
            (convert.into.integer &x) (convert.into.integer &z) (convert.into.integer &y) &f)).
Qed.

End right. (* Signed.addition.right *)

(* Signed.addition.identity *)
Theorem identity
  : forall (x : Signed), (0 + x = x) /\ (x + 0 = x).
Proof.
  intro x.
  divide et impera.
  - ipso (addition.left.identity  &x).
  - ipso (addition.right.identity &x).
Qed.

(* Signed.addition.inverse *)
Theorem inverse
  : forall (x : Signed), (negate x + x = 0) /\ (x + negate x = 0).
Proof.
  intro x.
  divide et impera.
  - ipso (addition.left.inverse  &x).
  - ipso (addition.right.inverse &x).
Qed.

(* Signed.addition.cancellativity *)
Theorem cancellativity
  : forall (x : Signed) (y : Signed) (z : Signed),
      (x + y = x + z -> y = z) /\ (x + y = z + y -> x = z).
Proof.
  intros x y z.
  divide et impera.
  - ipso (@addition.left.cancellation  &x &y &z).
  - ipso (@addition.right.cancellation &x &y &z).
Qed.

Module inversion. (* Signed.addition.inversion *)

(* Signed.addition.inversion.subtraction *)
Theorem subtraction
  : forall (x : Signed) (y : Signed), (x - y) + y = x.
Proof.
  intros x y.
  let proof s : &x - &y = &x + negate &y := refl _.
  leibniz &s in |- *.
  leibniz (addition.associativity &x (negate &y) &y) in |- *.
  leibniz (addition.left.inverse &y) in |- *.
  ipso (addition.right.identity &x).
Qed.

End inversion. (* Signed.addition.inversion *)

Module order. (* Signed.addition.order *)

Module strict. (* Signed.addition.order.strict *)

(* Signed.addition.order.strict.monotonicity *)
Theorem monotonicity : forall (x : Signed) (y : Signed) (z : Signed), y < z -> x + y < x + z.
Proof.
  intros x y z h.
  let proof g := modus aequans (conversion.order &y &z), &h.
  let proof s :=
    Integer.addition.order.strict.monotonicity (convert.into.integer &x) (convert.into.integer &y) (convert.into.integer &z) &g.
  leibniz <- (conversion.addition &x &y), <- (conversion.addition &x &z) in &s.
  ipso (modus aequans (conversion.order (&x + &y) (&x + &z)), &s).
Qed.

(* Adding [negate x] to both sides takes [x] away again. *)
(* Signed.addition.order.strict.cancellation *)
Theorem cancellation : forall (x : Signed) (y : Signed) (z : Signed), x + y < x + z -> y < z.
Proof.
  intros x y z h.
  let proof s := addition.order.strict.monotonicity (negate &x) (&x + &y) (&x + &z) &h.
  leibniz
    <- (addition.associativity (negate &x) &x &y),
    <- (addition.associativity (negate &x) &x &z),
    (addition.left.inverse &x),
    (addition.left.identity &y),
    (addition.left.identity &z)
    in &s.
  ipso &s.
Qed.

End strict. (* Signed.addition.order.strict *)

(* Signed.addition.order.monotonicity *)
Theorem monotonicity : forall (x : Signed) (y : Signed) (z : Signed), y <= z -> x + y <= x + z.
Proof.
  intros x y z h.
  match &h with | e | smaller end.
  - leibniz &e in |- *.
    ipso (disjoin (refl (&x + &z)), _).
  - ipso (disjoin _, (addition.order.strict.monotonicity &x &y &z &smaller)).
Qed.

Module mixed. (* Signed.addition.order.mixed *)

(* [a + b < a + d], and [a + d] is [c + d] or below it. *)
(* Signed.addition.order.mixed.monotonicity *)
Theorem monotonicity
  : forall (a : Signed) (b : Signed) (c : Signed) (d : Signed), a <= c -> b < d -> a + b < c + d.
Proof.
  intros a b c d h k.
  let proof first := addition.order.strict.monotonicity &a &b &d &k.
  match &h with | e | smaller end.
  - leibniz <- &e in |- *.
    ipso &first.
  - let proof second := addition.order.strict.monotonicity &d &a &c &smaller.
    leibniz (addition.commutativity &d &a), (addition.commutativity &d &c) in &second.
    ipso (modus aequans (conversion.order (&a + &b) (&c + &d)),
          (Integer.order.strict.transitivity
            (modus aequans (conversion.order (&a + &b) (&a + &d)), &first)
            (modus aequans (conversion.order (&a + &d) (&c + &d)), &second))).
Qed.

End mixed. (* Signed.addition.order.mixed *)

(* Equal right summands leave the left ones' order; a smaller right one makes
 * the sum smaller by [addition.order.mixed.monotonicity].
 *)
(* Signed.addition.order.accumulation *)
Theorem accumulation
  : forall (a : Signed) (b : Signed) (c : Signed) (d : Signed), a <= c -> b <= d -> a + b <= c + d.
Proof.
  intros a b c d h k.
  match &k with | e | smaller end.
  - leibniz &e in |- *.
    let proof s := addition.order.monotonicity &d &a &c &h.
    leibniz (addition.commutativity &d &a), (addition.commutativity &d &c) in &s.
    ipso &s.
  - ipso (disjoin _, (addition.order.mixed.monotonicity &a &b &c &d &h &smaller)).
Qed.

End order. (* Signed.addition.order *)

End addition. (* Signed.addition *)

Module subtraction. (* Signed.subtraction *)

(* Signed.subtraction.specification *)
Theorem specification
  : forall (x : Signed) (y : Signed), x - y = x + negate y.
Proof.
  intros x y.
  ipso (refl _).
Qed.

Module inversion. (* Signed.subtraction.inversion *)

(* Signed.subtraction.inversion.addition *)
Theorem addition
  : forall (x : Signed) (y : Signed), (x + y) - y = x.
Proof.
  intros x y.
  leibniz (subtraction.specification (&x + &y) &y) in |- *.
  leibniz (addition.associativity &x &y (negate &y)) in |- *.
  leibniz (addition.right.inverse &y) in |- *.
  ipso (addition.right.identity &x).
Qed.

End inversion. (* Signed.subtraction.inversion *)

Module right. (* Signed.subtraction.right *)

(* [x - 0] is [x + negate 0]; reading it through [addition.inversion]
 * instead needs no fact about [negate 0].
 *)
(* Signed.subtraction.right.identity *)
Theorem identity : forall (x : Signed), x - 0 = x.
Proof.
  intros x.
  leibniz <- (addition.right.identity (&x - 0)) in |- *.
  ipso (addition.inversion.subtraction &x 0).
Qed.

End right. (* Signed.subtraction.right *)

(* Signed.subtraction.anticommutativity *)
Theorem anticommutativity : forall (x : Signed) (y : Signed), negate (x - y) = y - x.
Proof.
  intros x y.
  leibniz
    (subtraction.specification &x &y),
    (subtraction.specification &y &x),
    (negation.additivity &x (negate &y)),
    (negation.involution &y),
    (addition.commutativity (negate &x) &y)
    in |- *.
  quod idem est.
Qed.

End subtraction. (* Signed.subtraction *)

Module order. (* Signed.order *)

Module strict. (* Signed.order.strict *)

(* Signed.order.strict.irreflexivity *)
Theorem irreflexivity : forall (x : Signed), ~ (x < x).
Proof.
  simpl (~ _) in |- *.
  intro x.
  intro h.
  ex (Integer.order.strict.irreflexivity (convert.into.integer &x)
        (modus aequans (conversion.order &x &x), &h)) quodlibet.
Qed.

(* Signed.order.strict.transitivity *)
Theorem transitivity
  : forall {x : Signed} {y : Signed} {z : Signed},
      x < y -> y < z -> x < z.
Proof.
  intros x y z h1 h2.
  ipso (modus aequans (conversion.order &x &z),
        (Integer.order.strict.transitivity
          (modus aequans (conversion.order &x &y), &h1)
          (modus aequans (conversion.order &y &z), &h2))).
Qed.

End strict. (* Signed.order.strict *)

Module sign. (* Signed.order.sign *)

(* [Negative p] plus [+ p] is 0. *)
(* Signed.order.sign.negativity *)
Theorem negativity : forall (p : Nat.Fast), Bin.Signed.Negative p < 0.
Proof.
  intro p.
  simpl LessThan in |- *.
  exists &p.
  ipso (addition.left.inverse (Bin.Signed.Positive &p)).
Qed.

(* Signed.order.sign.positivity *)
Theorem positivity : forall (p : Nat.Fast), 0 < Bin.Signed.Positive p.
Proof.
  intro p.
  simpl LessThan in |- *.
  exists &p.
  simpl add in |- *.
  simpl in |- *.
  quod idem est.
Qed.

End sign. (* Signed.order.sign *)

Module negation. (* Signed.order.negation *)

Module strict. (* Signed.order.negation.strict *)

(* Adding [negate x + negate y] to both sides of [x < y] leaves
 * [negate y < negate x].
 *)
(* Signed.order.negation.strict.reversal *)
Theorem reversal : forall (x : Signed) (y : Signed), x < y <-> negate y < negate x.
Proof.
  intros x y.
  lemma forward : forall (a : Signed) (b : Signed), a < b -> negate b < negate a.
  {
    intros a b h.
    let proof s := addition.order.strict.monotonicity (negate &a + negate &b) &a &b &h.
    leibniz
      (addition.associativity (negate &a) (negate &b) &a),
      (addition.associativity (negate &a) (negate &b) &b),
      (addition.commutativity (negate &b) &a),
      <- (addition.associativity (negate &a) &a (negate &b)),
      (addition.left.inverse &a),
      (addition.left.inverse &b),
      (addition.left.identity (negate &b)),
      (addition.right.identity (negate &a))
      in &s.
    ipso &s.
  }
  divide et impera.
  - ipso (&forward &x &y).
  - intro h.
    let proof s := &forward (negate &y) (negate &x) &h.
    leibniz (negation.involution &x), (negation.involution &y) in &s.
    ipso &s.
Qed.

End strict. (* Signed.order.negation.strict *)

(* Equal sides stay equal, and a strict order reverses by
 * [order.negation.strict.reversal].
 *)
(* Signed.order.negation.reversal *)
Theorem reversal : forall (x : Signed) (y : Signed), x <= y -> negate y <= negate x.
Proof.
  intros x y h.
  match &h with | e | smaller end.
  - leibniz &e in |- *.
    ipso (disjoin (refl (negate &y)), _).
  - ipso (disjoin _, (modus aequans (order.negation.strict.reversal &x &y), &smaller)).
Qed.

End negation. (* Signed.order.negation *)

Module subtraction. (* Signed.order.subtraction *)

Module left. (* Signed.order.subtraction.left *)

(* Signed.order.subtraction.left.monotonicity *)
Theorem monotonicity : forall (x : Signed) (y : Signed) (z : Signed), y < z -> y - x < z - x.
Proof.
  intros x y z h.
  leibniz (subtraction.specification &y &x), (subtraction.specification &z &x) in |- *.
  leibniz (addition.commutativity &y (negate &x)), (addition.commutativity &z (negate &x)) in |- *.
  ipso (addition.order.strict.monotonicity (negate &x) &y &z &h).
Qed.

End left. (* Signed.order.subtraction.left *)

Module right. (* Signed.order.subtraction.right *)

(* Signed.order.subtraction.right.antitonicity *)
Theorem antitonicity : forall (x : Signed) (y : Signed) (z : Signed), y < z -> x - z < x - y.
Proof.
  intros x y z h.
  leibniz (subtraction.specification &x &z), (subtraction.specification &x &y) in |- *.
  ipso (addition.order.strict.monotonicity &x (negate &z) (negate &y)
          (modus aequans (order.negation.strict.reversal &y &z), &h)).
Qed.

End right. (* Signed.order.subtraction.right *)

(* Signed.order.subtraction.positivity *)
Theorem positivity : forall (x : Signed) (y : Signed), x < y <-> 0 < y - x.
Proof.
  intros x y.
  leibniz (subtraction.specification &y &x) in |- *.
  divide et impera.
  - intro h.
    let proof s := addition.order.strict.monotonicity (negate &x) &x &y &h.
    leibniz (addition.left.inverse &x), (addition.commutativity (negate &x) &y) in &s.
    ipso &s.
  - intro h.
    let proof s := addition.order.strict.monotonicity &x 0 (&y + negate &x) &h.
    leibniz
      (addition.right.identity &x),
      (addition.commutativity &y (negate &x)),
      <- (addition.associativity &x (negate &x) &y),
      (addition.right.inverse &x),
      (addition.left.identity &y)
      in &s.
    ipso &s.
Qed.

(* Signed.order.subtraction.nonnegativity *)
Theorem nonnegativity : forall (x : Signed) (y : Signed), x <= y <-> 0 <= y - x.
Proof.
  intros x y.
  divide et impera.
  - intro h.
    match &h with | same | less end.
    + leibniz &same, (subtraction.specification &y &y), (addition.right.inverse &y) in |- *.
      ipso (Closure.Reflexive.reflexivity 0).
    + ipso
        (Closure.Reflexive.inclusion _ _
          (modus aequans (order.subtraction.positivity &x &y), &less)).
  - intro h.
    match &h with | same | above end.
    + let proof r := addition.inversion.subtraction &y &x.
      leibniz <- &same, (addition.left.identity &x) in &r.
      leibniz &r in |- *.
      ipso (Closure.Reflexive.reflexivity &y).
    + ipso
        (Closure.Reflexive.inclusion _ _
          (modus aequans (order.subtraction.positivity &x &y), &above)).
Qed.

End subtraction. (* Signed.order.subtraction *)

Module incrementation. (* Signed.order.incrementation *)

(* Signed.order.incrementation.extensivity *)
Theorem extensivity : forall (x : Signed), x < x + (+ Nat.Fast.Unity).
Proof.
  intro x.
  simpl LessThan in |- *.
  exists Nat.Fast.Unity.
  quod idem est.
Qed.

(* A difference [k] is [1] or [1] plus another, read off
 * [Nat.Fast.convert.into.nat k]; [1] gives [x + 1 = y], [1 + j] gives
 * [(x + 1) + j = y].
 *)
(* Signed.order.incrementation.specification *)
Theorem specification : forall (x : Signed) (y : Signed), x < y <-> x + (+ Nat.Fast.Unity) <= y.
Proof.
  intros x y.
  divide et impera.
  - intro h.
    simpl LessThan in &h.
    match &h with | k e end.
    lemma split
      : k = Nat.Fast.Unity \/ forsome (j : Nat.Fast), k = (Nat.Fast.Unity + j)%nat_fast.
    {
      match (Nat.Fast.convert.into.nat &k) with | One | Successor n end |- t.
      - lemma f : Nat.Fast.convert.into.nat k = Nat.Fast.convert.into.nat Nat.Fast.Unity.
        {
          ipso &t.
        }
        ipso (disjoin (Nat.Fast.conversion.injectivity &f), _).
      - lemma f : Nat.Fast.convert.into.nat k = Nat.Fast.convert.into.nat (Nat.Fast.Unity + Nat.Fast.convert.from.nat n)%nat_fast.
        {
          leibniz
            (Nat.Fast.conversion.addition Nat.Fast.Unity (Nat.Fast.convert.from.nat &n)),
            (Nat.Fast.conversion.retraction &n)
            in |- *.
          ipso &t.
        }
        lemma witness : forsome (j : Nat.Fast), k = (Nat.Fast.Unity + j)%nat_fast.
        {
          exists (Nat.Fast.convert.from.nat &n).
          ipso (Nat.Fast.conversion.injectivity &f).
        }
        ipso (disjoin _, &witness).
    }
    match &split with | one | larger end.
    + leibniz &one in &e.
      ipso (disjoin &e, _).
    + match &larger with | j d end.
      leibniz &d in &e.
      lemma facto : (x + (+ Nat.Fast.Unity)) + (+ j) = y.
      {
        leibniz (addition.associativity &x (+ Nat.Fast.Unity) (+ &j)) in |- *.
        ipso &e.
      }
      lemma later : x + (+ Nat.Fast.Unity) < y.
      {
        simpl LessThan in |- *.
        exists &j.
        ipso &facto.
      }
      ipso (disjoin _, &later).
  - intro h.
    match &h with | e | later end.
    + leibniz <- &e in |- *.
      ipso (order.incrementation.extensivity &x).
    + ipso (order.strict.transitivity (order.incrementation.extensivity &x) &later).
Qed.

(* Signed.order.incrementation.adjacency *)
Theorem adjacency : forall (x : Signed) (y : Signed), ~ (x < y /\ y < x + (+ Nat.Fast.Unity)).
Proof.
  intros x y.
  simpl (~ _) in |- *.
  intro h.
  match &h with | above below end.
  match (modus aequans (order.incrementation.specification &x &y), &above) with | e | later end.
  - leibniz <- &e in &below.
    ipso (order.strict.irreflexivity (&x + (+ Nat.Fast.Unity)) &below).
  - ipso (order.strict.irreflexivity &y (order.strict.transitivity &below &later)).
Qed.

End incrementation. (* Signed.order.incrementation *)

Module decrementation. (* Signed.order.decrementation *)

(* Signed.order.decrementation.extensivity *)
Theorem extensivity : forall (x : Signed), x - (+ Nat.Fast.Unity) < x.
Proof.
  intro x.
  simpl LessThan in |- *.
  exists Nat.Fast.Unity.
  leibniz
    (subtraction.specification &x (+ Nat.Fast.Unity)),
    (addition.associativity &x (negate (+ Nat.Fast.Unity)) (+ Nat.Fast.Unity)),
    (addition.left.inverse (+ Nat.Fast.Unity)),
    (addition.right.identity &x)
    in |- *.
  quod idem est.
Qed.

End decrementation. (* Signed.order.decrementation *)

(* [x < y + 1] is [x + 1 <= y + 1], and [1] cancels from both sides. *)
(* Signed.order.discreteness *)
Theorem discreteness : forall (x : Signed) (y : Signed), x < y + (+ Nat.Fast.Unity) <-> x <= y.
Proof.
  intros x y.
  divide et impera.
  - intro h.
    match (modus aequans (order.incrementation.specification &x (&y + (+ Nat.Fast.Unity))), &h)
      with | e | smaller end.
    + ipso (disjoin (addition.right.cancellation &e), _).
    + leibniz
        (addition.commutativity &x (+ Nat.Fast.Unity)),
        (addition.commutativity &y (+ Nat.Fast.Unity))
        in &smaller.
      ipso (disjoin _, (addition.order.strict.cancellation (+ Nat.Fast.Unity) &x &y &smaller)).
  - intro h.
    match &h with | e | smaller end.
    + leibniz &e in |- *.
      ipso (order.incrementation.extensivity &y).
    + ipso (order.strict.transitivity &smaller (order.incrementation.extensivity &y)).
Qed.

Module embedding. (* Signed.order.embedding *)

(* Both orders are a positive difference added, and [convert.from.nat0.fast]
 * carries a sum with a positive [k] to the same sum, case by case.
 *)
(* Signed.order.embedding.preservation *)
Theorem preservation
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      Nat0.Fast.LessThan m n <-> LessThan (convert.from.nat0.fast m) (convert.from.nat0.fast n).
Proof.
  intros m n.
  lemma additivity
    : forall (a : Nat0.Fast) (k : Nat.Fast),
        convert.from.nat0.fast (a + Nat0.Fast.Positive k)%nat0_fast
        = convert.from.nat0.fast a + (+ k).
  {
    intros a k.
    match &a with | | p end; simpl add in |- *; simpl in |- *; quod idem est.
  }
  divide et impera.
  - intro h.
    simpl Nat0.Fast.LessThan in &h.
    match &h with | k e end.
    simpl LessThan in |- *.
    exists &k.
    leibniz <- (&additivity &m &k), &e in |- *.
    quod idem est.
  - intro h.
    simpl LessThan in &h.
    match &h with | k e end.
    simpl Nat0.Fast.LessThan in |- *.
    exists &k.
    leibniz <- (&additivity &m &k) in &e.
    ipso (embedding.injectivity &e).
Qed.

(* Signed.order.embedding.nonnegativity *)
Theorem nonnegativity : forall (n : Nat0.Fast), 0 <= convert.from.nat0.fast n.
Proof.
  intro n.
  match &n with | | p end.
  - ipso (disjoin (refl 0), _).
  - lemma facto : 0 < + p.
    {
      simpl LessThan in |- *.
      exists &p.
      simpl add in |- *.
      simpl in |- *.
      quod idem est.
    }
    ipso (disjoin _, &facto).
Qed.

End embedding. (* Signed.order.embedding *)

End order. (* Signed.order *)

Module multiplication. (* Signed.multiplication *)

(* Signed.multiplication.commutativity *)
Theorem commutativity
  : forall (x : Signed) (y : Signed), x * y = y * x.
Proof.
  intros x y.
  lemma f : convert.into.integer (&x * &y) = convert.into.integer (&y * &x).
  {
    leibniz (conversion.multiplication &x &y), (conversion.multiplication &y &x) in |- *.
    ipso (Integer.multiplication.commutativity (convert.into.integer &x) (convert.into.integer &y)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* Signed.multiplication.associativity *)
Theorem associativity
  : forall (x : Signed) (y : Signed) (z : Signed),
      (x * y) * z = x * (y * z).
Proof.
  intros x y z.
  lemma f : convert.into.integer ((&x * &y) * &z) = convert.into.integer (&x * (&y * &z)).
  {
    leibniz (conversion.multiplication (&x * &y) &z), (conversion.multiplication &x &y),
            (conversion.multiplication &x (&y * &z)), (conversion.multiplication &y &z)
      in |- *.
    ipso (Integer.multiplication.associativity
            (convert.into.integer &x) (convert.into.integer &y) (convert.into.integer &z)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* Signed.multiplication.identity *)
Theorem identity
  : forall (x : Signed), ((+ Nat.Fast.Unity) * x = x) /\ (x * (+ Nat.Fast.Unity) = x).
Proof.
  intro x.
  lemma one : convert.into.integer (+ Nat.Fast.Unity) = Nat.One.
  {
    simpl in |- *.
    quod idem est.
  }
  let proof i := Integer.multiplication.identity (convert.into.integer &x).
  match &i with | l r end.
  divide et impera.
  -
    lemma f : convert.into.integer ((+ Nat.Fast.Unity) * &x) = convert.into.integer &x.
    {
      leibniz (conversion.multiplication (+ Nat.Fast.Unity) &x), &one in |- *.
      ipso &l.
    }
    ipso (conversion.injectivity &f).
  -
    lemma f : convert.into.integer (&x * (+ Nat.Fast.Unity)) = convert.into.integer &x.
    {
      leibniz (conversion.multiplication &x (+ Nat.Fast.Unity)), &one in |- *.
      ipso &r.
    }
    ipso (conversion.injectivity &f).
Qed.

(* Signed.multiplication.annihilation *)
Theorem annihilation
  : forall (x : Signed), (0 * x = 0) /\ (x * 0 = 0).
Proof.
  intro x.
  divide et impera.
  -
    simpl in |- *.
    quod idem est.
  -
    match &x with | p | | p end; simpl in |- *; quod idem est.
Qed.

Module distributivity. (* Signed.multiplication.distributivity *)

Module over. (* Signed.multiplication.distributivity.over *)

(* Signed.multiplication.distributivity.over.addition *)
Theorem addition
  : forall (x : Signed) (y : Signed) (z : Signed),
      (x * (y + z) = (x * y) + (x * z)) /\ ((y + z) * x = (y * x) + (z * x)).
Proof.
  intros x y z.
  let proof d := Integer.multiplication.distributivity.over.addition
                  (convert.into.integer &x) (convert.into.integer &y) (convert.into.integer &z).
  match &d with | l r end.
  divide et impera.
  -
    lemma f : convert.into.integer (&x * (&y + &z)) = convert.into.integer ((&x * &y) + (&x * &z)).
    {
      leibniz (conversion.multiplication &x (&y + &z)), (conversion.addition &y &z),
              (conversion.addition (&x * &y) (&x * &z)),
              (conversion.multiplication &x &y), (conversion.multiplication &x &z) in |- *.
      ipso &l.
    }
    ipso (conversion.injectivity &f).
  -
    lemma f : convert.into.integer ((&y + &z) * &x) = convert.into.integer ((&y * &x) + (&z * &x)).
    {
      leibniz (conversion.multiplication (&y + &z) &x), (conversion.addition &y &z),
              (conversion.addition (&y * &x) (&z * &x)),
              (conversion.multiplication &y &x), (conversion.multiplication &z &x) in |- *.
      ipso &r.
    }
    ipso (conversion.injectivity &f).
Qed.

End over. (* Signed.multiplication.distributivity.over *)

End distributivity. (* Signed.multiplication.distributivity *)

(* Signed.multiplication.cancellation *)
Theorem cancellation
  : forall (k : Signed) (x : Signed) (y : Signed),
      ~ (k = 0) -> k * x = k * y -> x = y.
Proof.
  intros k x y n e.
  lemma m : ~ (convert.into.integer &k = Integer.Zero).
  {
    intro z.
    let proof z : convert.into.integer &k = convert.into.integer 0 := &z.
    ipso (&n (conversion.injectivity &z)).
  }
  let proof f := congru convert.into.integer, &e.
  leibniz (conversion.multiplication &k &x), (conversion.multiplication &k &y) in &f.
  ipso (conversion.injectivity
          (Integer.multiplication.cancellation (convert.into.integer &k) (convert.into.integer &x) (convert.into.integer &y)
            &m &f)).
Qed.

(* Signed.multiplication.magnitude *)
Theorem magnitude
  : forall (x : Signed) (y : Signed),
      abs (x * y) = (abs x * abs y)%nat0_fast.
Proof.
  intros x y.
  match &x with | p | | p end; match &y with | q | | q end; simpl in |- *; quod idem est.
Qed.

Module left. (* Signed.multiplication.left *)

(* Signed.multiplication.left.negation *)
Theorem negation : forall (x : Signed) (y : Signed), negate x * y = negate (x * y).
Proof.
  intros x y.
  lemma facto : convert.into.integer (negate x * y) = convert.into.integer (negate (x * y)).
  {
    leibniz
      (conversion.multiplication (negate &x) &y),
      (conversion.negation &x),
      (conversion.negation (&x * &y)),
      (conversion.multiplication &x &y)
      in |- *.
    ipso (Integer.multiplication.left.negation (convert.into.integer &x) (convert.into.integer &y)).
  }
  ipso (conversion.injectivity &facto).
Qed.

Module order. (* Signed.multiplication.left.order *)

Module strict. (* Signed.multiplication.left.order.strict *)

(* A positive [k] is [+ q], and [Integer]'s law takes [+ q] as
 * [+ (Nat.Fast.convert.into.nat q)].
 *)
(* Signed.multiplication.left.order.strict.monotonicity *)
Theorem monotonicity
  : forall (k : Signed) (x : Signed) (y : Signed), 0 < k -> x < y -> k * x < k * y.
Proof.
  intros k x y hk h.
  simpl LessThan in &hk.
  match &hk with | q e end.
  lemma positive : k = + q.
  {
    ipso &e.
  }
  leibniz &positive in |- *.
  let proof g := modus aequans (conversion.order &x &y), &h.
  lemma image : (convert.into.integer ((+ q) * x)%b_signed < convert.into.integer ((+ q) * y)%b_signed)%z.
  {
    leibniz (conversion.multiplication (+ &q) &x), (conversion.multiplication (+ &q) &y) in |- *.
    ipso (Integer.multiplication.left.order.strict.monotonicity
            (Nat.Fast.convert.into.nat &q) (convert.into.integer &x) (convert.into.integer &y) &g).
  }
  ipso (modus aequans (conversion.order ((+ &q) * &x) ((+ &q) * &y)), &image).
Qed.

(* [negate k] is positive, and [negate k * x] is [negate (k * x)]. *)
(* Signed.multiplication.left.order.strict.reversal *)
Theorem reversal
  : forall (k : Signed) (x : Signed) (y : Signed), k < 0 -> x < y -> k * y < k * x.
Proof.
  intros k x y hk h.
  lemma positive : 0 < negate k.
  {
    ipso (modus aequans (order.negation.strict.reversal &k 0), &hk).
  }
  let proof m := multiplication.left.order.strict.monotonicity (negate &k) &x &y &positive &h.
  leibniz (multiplication.left.negation &k &x), (multiplication.left.negation &k &y) in &m.
  ipso (modus aequans (order.negation.strict.reversal (&k * &y) (&k * &x)), &m).
Qed.

End strict. (* Signed.multiplication.left.order.strict *)

(* Signed.multiplication.left.order.monotonicity *)
Theorem monotonicity
  : forall (k : Signed) (x : Signed) (y : Signed), 0 <= k -> x <= y -> k * x <= k * y.
Proof.
  intros k x y hk h.
  match &hk with | zero | positive end.
  - leibniz <- &zero in |- *.
    match (multiplication.annihilation &x) with | zero_x _ end.
    match (multiplication.annihilation &y) with | zero_y _ end.
    leibniz &zero_x, &zero_y in |- *.
    ipso (disjoin (refl 0), _).
  - match &h with | e | smaller end.
    + leibniz &e in |- *.
      ipso (disjoin (refl (&k * &y)), _).
    + ipso (disjoin _,
              (multiplication.left.order.strict.monotonicity &k &x &y &positive &smaller)).
Qed.

End order. (* Signed.multiplication.left.order *)

End left. (* Signed.multiplication.left *)

Module sign. (* Signed.multiplication.sign *)

(* Each sign law multiplies an inequality by the first factor and rewrites
 * [x * 0] to [0].
 *)
(* Signed.multiplication.sign.positivity *)
Theorem positivity : forall (x : Signed) (y : Signed), 0 < x -> 0 < y -> 0 < x * y.
Proof.
  intros x y hx hy.
  let proof s := multiplication.left.order.strict.monotonicity &x 0 &y &hx &hy.
  match (multiplication.annihilation &x) with | _ zero end.
  leibniz &zero in &s.
  ipso &s.
Qed.

Module negation. (* Signed.multiplication.sign.negation *)

(* Signed.multiplication.sign.negation.positivity *)
Theorem positivity : forall (x : Signed) (y : Signed), x < 0 -> y < 0 -> 0 < x * y.
Proof.
  intros x y hx hy.
  let proof s := multiplication.left.order.strict.reversal &x &y 0 &hx &hy.
  match (multiplication.annihilation &x) with | _ zero end.
  leibniz &zero in &s.
  ipso &s.
Qed.

End negation. (* Signed.multiplication.sign.negation *)

Module left. (* Signed.multiplication.sign.left *)

(* Signed.multiplication.sign.left.negativity *)
Theorem negativity : forall (x : Signed) (y : Signed), x < 0 -> 0 < y -> x * y < 0.
Proof.
  intros x y hx hy.
  let proof s := multiplication.left.order.strict.reversal &x 0 &y &hx &hy.
  match (multiplication.annihilation &x) with | _ zero end.
  leibniz &zero in &s.
  ipso &s.
Qed.

End left. (* Signed.multiplication.sign.left *)

Module right. (* Signed.multiplication.sign.right *)

(* Signed.multiplication.sign.right.negativity *)
Theorem negativity : forall (x : Signed) (y : Signed), 0 < x -> y < 0 -> x * y < 0.
Proof.
  intros x y hx hy.
  let proof s := multiplication.left.order.strict.monotonicity &x &y 0 &hx &hy.
  match (multiplication.annihilation &x) with | _ zero end.
  leibniz &zero in &s.
  ipso &s.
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
  match &x with | p | | p end.
  -
    simpl divide, abs in |- *.
    match (p /. &d)%nat0_fast with | | k end;
      simpl convert.from.nat0.fast, negate in |- *; quod idem est.
  -
    simpl divide, abs in |- *.
    simpl Nat0.Fast.divide, Nat0.Fast.div in |- *.
    simpl in |- *.
    quod idem est.
  -
    simpl divide, abs in |- *.
    match (p /. &d)%nat0_fast with | | k end;
      simpl convert.from.nat0.fast in |- *; quod idem est.
Qed.

(* Signed.division.invariance *)
Theorem invariance
  : forall (x : Signed) (d : Nat.Fast) (k : Nat.Fast),
      ((+ k) * x) /. (k * d)%nat_fast = x /. d.
Proof.
  intros x d k.
  lemma positive : convert.into.integer (+ &k) = Nat.Fast.convert.into.nat &k.
  {
    simpl in |- *.
    quod idem est.
  }
  lemma f : convert.into.integer (((+ &k) * &x) /. (&k * &d)%nat_fast) = convert.into.integer (&x /. &d).
  {
    leibniz (conversion.division ((+ &k) * &x) (&k * &d)%nat_fast),
      (conversion.multiplication (+ &k) &x), (Nat.Fast.conversion.multiplication &k &d),
      (conversion.division &x &d), &positive in |- *.
    ipso (Integer.division.invariance (convert.into.integer &x) (Nat.Fast.convert.into.nat &d) (Nat.Fast.convert.into.nat &k)).
  }
  ipso (conversion.injectivity &f).
Qed.

End division. (* Signed.division *)

Module comparison. (* Signed.comparison *)

(* Signed.comparison.antisymmetry *)
Theorem antisymmetry
  : forall (x : Signed) (y : Signed),
      compare x y = Comparison.transpose (compare y x).
Proof.
  intros x y.
  leibniz (conversion.comparison &x &y), (conversion.comparison &y &x) in |- *.
  ipso (Integer.comparison.antisymmetry (convert.into.integer &x) (convert.into.integer &y)).
Qed.

(* Signed.comparison.specification *)
Theorem specification
  : forall (x : Signed) (y : Signed),
      (compare x y = Comparison.Less <-> x < y) /\ (compare x y = Comparison.Equal <-> x = y).
Proof.
  intros x y.
  leibniz (conversion.comparison &x &y) in |- *.
  let proof s := Integer.comparison.specification (convert.into.integer &x) (convert.into.integer &y).
  match &s with | strict equality end.
  divide et impera.
  -
    divide et impera.
    +
      intro c.
      ipso (modus aequans (conversion.order &x &y), (modus aequans &strict, &c)).
    +
      intro h.
      ipso (modus aequans &strict, (modus aequans (conversion.order &x &y), &h)).
  -
    divide et impera.
    +
      intro c.
      ipso (conversion.injectivity (modus aequans &equality, &c)).
    +
      intro e.
      ipso (modus aequans &equality, (congru convert.into.integer, &e)).
Qed.

(* Adding [z] on the left keeps each of the three answers: [<] by
 * [addition.order.strict.monotonicity], [=] by rewriting, [>] by the first
 * read backwards.
 *)
(* Signed.comparison.translation *)
Theorem translation
  : forall (z : Signed) (x : Signed) (y : Signed), compare (z + x) (z + y) = compare x y.
Proof.
  intros z x y.
  match (compare &x &y) with | | | end |- c.
  - match (comparison.specification &x &y) with | strict _ end.
    match (comparison.specification (&z + &x) (&z + &y)) with | shifted _ end.
    let proof smaller := modus aequans &strict, &c.
    ipso (modus aequans &shifted, (addition.order.strict.monotonicity &z &x &y &smaller)).
  - match (comparison.specification &x &y) with | _ equality end.
    leibniz (modus aequans &equality, &c) in |- *.
    match (comparison.specification (&z + &y) (&z + &y)) with | _ same end.
    ipso (modus aequans &same, (refl (&z + &y))).
  - lemma reversed : compare y x = Comparison.Less.
    {
      leibniz (comparison.antisymmetry &y &x), &c in |- *.
      simpl in |- *.
      quod idem est.
    }
    match (comparison.specification &y &x) with | strict_reversed _ end.
    match (comparison.specification (&z + &y) (&z + &x)) with | shifted_reversed _ end.
    let proof below :=
      modus aequans &shifted_reversed,
        (addition.order.strict.monotonicity &z &y &x (modus aequans &strict_reversed, &reversed)).
    leibniz (comparison.antisymmetry (&z + &x) (&z + &y)), &below in |- *.
    simpl in |- *.
    quod idem est.
Qed.

Module right. (* Signed.comparison.right *)

(* Signed.comparison.right.translation *)
Theorem translation
  : forall (x : Signed) (y : Signed) (z : Signed), compare (x + z) (y + z) = compare x y.
Proof.
  intros x y z.
  leibniz (addition.commutativity &x &z), (addition.commutativity &y &z) in |- *.
  ipso (comparison.translation &z &x &y).
Qed.

End right. (* Signed.comparison.right *)

(* Negation reverses each of the three answers, by
 * [order.negation.strict.reversal].
 *)
(* Signed.comparison.negation *)
Theorem negation : forall (x : Signed) (y : Signed), compare (negate x) (negate y) = compare y x.
Proof.
  intros x y.
  match (compare &y &x) with | | | end |- c.
  - match (comparison.specification &y &x) with | strict _ end.
    match (comparison.specification (negate &x) (negate &y)) with | negated _ end.
    let proof smaller := modus aequans &strict, &c.
    ipso (modus aequans &negated,
          (modus aequans (order.negation.strict.reversal &y &x), &smaller)).
  - match (comparison.specification &y &x) with | _ equality end.
    leibniz (modus aequans &equality, &c) in |- *.
    match (comparison.specification (negate &x) (negate &x)) with | _ same end.
    ipso (modus aequans &same, (refl (negate &x))).
  - lemma reversed : compare x y = Comparison.Less.
    {
      leibniz (comparison.antisymmetry &x &y), &c in |- *.
      simpl in |- *.
      quod idem est.
    }
    match (comparison.specification &x &y) with | strict_reversed _ end.
    match (comparison.specification (negate &y) (negate &x)) with | negated_reversed _ end.
    let proof below :=
      modus aequans &negated_reversed,
        (modus aequans (order.negation.strict.reversal &x &y),
          (modus aequans &strict_reversed, &reversed)).
    leibniz (comparison.antisymmetry (negate &x) (negate &y)), &below in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End comparison. (* Signed.comparison *)

Module minimum. (* Signed.minimum *)

Module left. (* Signed.minimum.left *)

Module distributivity. (* Signed.minimum.left.distributivity *)

(* Both sides choose by [compare x y], once [comparison.translation] takes
 * [z] out of the right side's comparison.
 *)
(* Signed.minimum.left.distributivity.addition *)
Theorem addition : forall (z : Signed) (x : Signed) (y : Signed), z + min x y = min (z + x) (z + y).
Proof.
  intros z x y.
  simpl Ordered.min in |- *.
  leibniz (comparison.translation &z &x &y) in |- *.
  match (compare &x &y) with | | | end; quod idem est.
Qed.

End distributivity. (* Signed.minimum.left.distributivity *)

End left. (* Signed.minimum.left *)

(* [negate] reverses [compare], so the smaller of two values turns into the
 * greater of their negations.
 *)
(* Signed.minimum.duality *)
Theorem duality : forall (x : Signed) (y : Signed), negate (min x y) = max (negate x) (negate y).
Proof.
  intros x y.
  simpl Ordered.min, Ordered.max in |- *.
  leibniz (comparison.negation &x &y), (comparison.antisymmetry &y &x) in |- *.
  match (compare &x &y) with | | | end |- c.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    match (comparison.specification &x &y) with | _ equality end.
    leibniz (modus aequans &equality, &c) in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
Qed.

End minimum. (* Signed.minimum *)

Module maximum. (* Signed.maximum *)

Module left. (* Signed.maximum.left *)

Module distributivity. (* Signed.maximum.left.distributivity *)

(* Signed.maximum.left.distributivity.addition *)
Theorem addition : forall (z : Signed) (x : Signed) (y : Signed), z + max x y = max (z + x) (z + y).
Proof.
  intros z x y.
  simpl Ordered.max in |- *.
  leibniz (comparison.translation &z &x &y) in |- *.
  match (compare &x &y) with | | | end; quod idem est.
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
