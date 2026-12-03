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
From JW Require Import Types.Number.Nat.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Typeclass.Comparable.
From JW Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Module Integer. (* Integer *)

Inductive T : Type :=
  | Negative : Nat -> T
  | Zero     : T
  | Positive : Nat -> T.

Abbreviation Integer := T.

(* The eliminator behind the [destruct] tactic, written out: no recursion,
 * since no constructor carries an [Integer].
 *)
(* induction *)
Definition induction
  : forall (P : Integer -> Prop),
      (forall (p : Nat), P (Negative p)) ->
      P Zero ->
      (forall (p : Nat), P (Positive p)) ->
      (forall (x : Integer), P x)
  := fun (P : Integer -> Prop)
      (negative : forall (p : Nat), P (Negative p))
      (zero : P Zero)
      (positive : forall (p : Nat), P (Positive p))
      (x : Integer) .
      match x with
      | Negative p => negative p
      | Zero       => zero
      | Positive p => positive p
      end.

(* Short spellings for this module only. [+ p] and [- p] are prefixes, apart
 * from the infix [+]; the constructors of [Nat0] keep their qualified names.
 *)
Local Notation "0"   := Zero (only parsing).
Local Notation "+ p" := (Positive p) (at level 35, right associativity, only parsing).
Local Notation "- p" := (Negative p) (at level 35, right associativity, only parsing).

(* negate *)
(* [Integer -> Integer] *)
Definition negate := fun (x : Integer) .
  match x with
  | - p => + p
  | 0   => 0
  | + p => - p
  end.

(* abs *)
(* [Integer -> Nat0] *)
Definition abs := fun (x : Integer) .
  match x with
  | - p => Nat0.Positive p
  | 0   => Nat0.Zero
  | + p => Nat0.Positive p
  end.

(* ramp *)
(* [Integer -> Nat0] *)
Definition ramp := fun (x : Integer) .
  match x with
  | - _ => Nat0.Zero
  | 0   => Nat0.Zero
  | + p => Nat0.Positive p
  end.

Module convert. (* convert *)

Module into. (* convert.into *)

(* The conversions down: [None] below [0] for [Nat0], and at or below
 * it for [Nat], where [ramp] answers [Nat0.Zero] instead.
 *)
(* convert.into.nat0 *)
(* [Integer -> Option Nat0] *)
Definition nat0 := fun (x : Integer) .
  match x with
  | - _ => None
  | 0   => Some Nat0.Zero
  | + p => Some (Nat0.Positive p)
  end.

(* convert.into.nat *)
(* [Integer -> Option Nat] *)
Definition nat := fun (x : Integer) .
  match x with
  | - _ => None
  | 0   => None
  | + p => Some p
  end.

(* [x] as a literal, in decimal; zero prints as [0], not [-0]. *)
(* convert.into.numeral *)
(* [Integer -> Literal.Signed] *)
Definition numeral := fun (x : Integer) .
  match x with
  | - p => Literal.Signed.DEC (Literal.DEC.Signed.Negative (Nat.convert.into.digits p))
  | 0 =>
      Literal.Signed.DEC
        (Literal.DEC.Signed.Positive
          (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End))
  | + p => Literal.Signed.DEC (Literal.DEC.Signed.Positive (Nat.convert.into.digits p))
  end.

End into. (* convert.into *)

Module from. (* convert.from *)

(* convert.from.nat *)
(* [Nat -> Integer] *)
Definition nat := fun (n : Nat) . (+ n).

(* convert.from.nat0 *)
(* [Nat0 -> Integer] *)
Definition nat0 := fun (n : Nat0) .
  match n return Integer with
  | Nat0.Zero       => 0
  | Nat0.Positive p => + p
  end.

Module numeral. (* convert.from.numeral *)

(* The magnitude [u] that [Nat] reads, negative when [negative] holds; [0]
 * where [Nat] reads none, so [-0] is zero.
 *)
(* convert.from.numeral.unsigned *)
(* [Bool -> Literal.Unsigned -> Integer] *)
Definition unsigned := fun (negative : Bool) (u : Literal.Unsigned) .
  match Nat.convert.from.numeral u, negative with
  | None,   _     => 0
  | Some p, false => + p
  | Some p, true  => - p
  end.

End numeral. (* convert.from.numeral *)

(* The number a signed literal spells, in decimal or hexadecimal. *)
(* convert.from.numeral *)
(* [Literal.Signed -> Integer] *)
Definition numeral := fun (s : Literal.Signed) .
  match s with
  | Literal.Signed.DEC (Literal.DEC.Signed.Positive d) =>
      convert.from.numeral.unsigned false (Literal.Unsigned.DEC d)
  | Literal.Signed.DEC (Literal.DEC.Signed.Negative d) =>
      convert.from.numeral.unsigned true (Literal.Unsigned.DEC d)
  | Literal.Signed.HEX (Literal.HEX.Signed.Positive h) =>
      convert.from.numeral.unsigned false (Literal.Unsigned.HEX h)
  | Literal.Signed.HEX (Literal.HEX.Signed.Negative h) =>
      convert.from.numeral.unsigned true (Literal.Unsigned.HEX h)
  end.

End from. (* convert.from *)

End convert. (* convert *)

Module sub. (* sub *)

(* sub.nat *)
(* [Nat -> Nat -> Integer] *)
Fixpoint nat (p : Nat) (q : Nat) : Integer :=
  match p, q with
  | Nat.One, Nat.One                   => 0
  | Nat.One, Nat.Successor q'          => - q'
  | Nat.Successor p', Nat.One          => + p'
  | Nat.Successor p', Nat.Successor q' => nat p' q'
  end.

(* sub.nat0 *)
(* [Nat0 -> Nat0 -> Integer] *)
Definition nat0 := fun (a : Nat0) (b : Nat0) .
  match a, b with
  | Nat0.Zero, Nat0.Zero             => 0
  | Nat0.Zero, Nat0.Positive q       => - q
  | Nat0.Positive p, Nat0.Zero       => + p
  | Nat0.Positive p, Nat0.Positive q => sub.nat p q
  end.

End sub. (* sub *)

(* add *)
(* [Integer -> Integer -> Integer] *)
Definition add := fun (m : Integer) (n : Integer) .
  sub.nat0 (ramp m + ramp n)%n0
                          (ramp (negate m) + ramp (negate n))%n0.

Notation "m + n" := (add m n) (only parsing)
  : jw_integer_scope.

Local Open Scope jw_integer_scope.

(* sub *)
(* [Integer -> Integer -> Integer] *)
Definition sub := fun (m : Integer) (n : Integer) . m + negate n.

Notation "m - n" := (sub m n) (only parsing)
  : jw_integer_scope.

(* mul *)
(* [Integer -> Integer -> Integer] *)
Definition mul := fun (m : Integer) (n : Integer) .
  match m with
  | - p =>
      match n with
      | - q => + (p * q)%n
      | 0   => 0
      | + q => - (p * q)%n
      end
  | 0 => 0
  | + p =>
      match n with
      | - q => - (p * q)%n
      | 0   => 0
      | + q => + (p * q)%n
      end
  end.

Notation "m * n" := (mul m n) (only parsing)
  : jw_integer_scope.

(* The divisor is a [Nat], so it is never zero and no case is missing: the
 * magnitude is divided and the sign carried over.
 *)
(* divide *)
(* [Integer -> Nat -> Integer] *)
Definition divide := fun (x : Integer) (d : Nat) .
  match x with
  | - p => negate (convert.from.nat0 (p /. d)%n0)
  | 0   => 0
  | + p => convert.from.nat0 (p /. d)%n0
  end.

(* Written in parentheses, as [Nat0]'s is, so the dot that ends the token
 * never sits beside the one that ends a command. There is no [%.]: a
 * remainder on this type needs a sign convention, and none is chosen.
 *)
Notation "m /. n" := (divide m n) (only parsing)
  : jw_integer_scope.

(* LessThan *)
(* [Integer -> Integer -> Prop] *)
Definition LessThan := fun (m : Integer) (n : Integer) .
  forsome (k : Nat), m + (+ k) = n.

Notation "m < n" := (LessThan m n) (only parsing)
  : jw_integer_scope.

(* LessThanOrEqualTo *)
(* [Integer -> Integer -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "m <= n" := (LessThanOrEqualTo m n) (only parsing)
  : jw_integer_scope.

(* The reversed spellings name no new relation: [m > n] is [n < m] with the
 * arguments the other way round, so no law is stated for them.
 *)
Notation "m > n" := (LessThan n m) (only parsing)
  : jw_integer_scope.
Notation "m >= n" := (LessThanOrEqualTo n m) (only parsing)
  : jw_integer_scope.

Notation "'(<)'" := LessThan (only parsing)
  : jw_integer_scope.
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : jw_integer_scope.

(* compare *)
(* [Integer -> Integer -> Comparison] *)
Definition compare := fun (m : Integer) (n : Integer) .
  match m with
  | - p =>
      match n with
      | - q => Nat.compare q p
      | 0   => Comparison.Less
      | + _ => Comparison.Less
      end
  | 0 =>
      match n with
      | - _ => Comparison.Greater
      | 0   => Comparison.Equal
      | + _ => Comparison.Less
      end
  | + p =>
      match n with
      | - _ => Comparison.Greater
      | 0   => Comparison.Greater
      | + q => Nat.compare p q
      end
  end.

(* [Integer -> Integer -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [Integer -> Integer -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [Integer -> Integer -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [Integer -> Integer -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [Integer -> Integer -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [Integer -> Integer -> Integer] *)
Abbreviation min := (Ordered.min compare).

(* [Integer -> Integer -> Integer] *)
Abbreviation max := (Ordered.max compare).

(* Divides *)
(* [Integer -> Integer -> Prop] *)
Definition Divides := fun (d : Integer) (n : Integer) . forsome (k : Integer), d * k = n.

(* Even *)
(* [Integer -> Prop] *)
Definition Even := fun (n : Integer) . Divides (+ (Nat.Successor Nat.One)) n.

(* Odd *)
(* [Integer -> Prop] *)
Definition Odd := fun (n : Integer) .
  forsome (k : Integer), ((+ (Nat.Successor Nat.One)) * k) + (+ Nat.One) = n.

(* Divisibility and parity do not see the sign, so the deciders ask [Nat0]
 * about the magnitudes.
 *)
(* divides *)
(* [Integer -> Integer -> Bool] *)
Definition divides := fun (d : Integer) (n : Integer) . Nat0.divides (abs d) (abs n).

Module test. (* test *)

(* test.even *)
(* [Integer -> Bool] *)
Definition even := fun (n : Integer) . Nat0.test.even (abs n).

(* test.odd *)
(* [Integer -> Bool] *)
Definition odd := fun (n : Integer) . Nat0.test.odd (abs n).

End test. (* test *)

(* Coprime *)
(* [Integer -> Integer -> Prop] *)
Definition Coprime := fun (a : Integer) (b : Integer) .
  Nat0.gcd (abs a) (abs b) = Nat0.Positive Nat.One.

(* coprime *)
(* [Integer -> Integer -> Bool] *)
Definition coprime := fun (a : Integer) (b : Integer) . Nat0.coprime (abs a) (abs b).

Module magnitude. (* magnitude *)

Module negative. (* magnitude.negative *)

(* magnitude.negative.injectivity *)
Lemma injectivity
  : forall {p : Nat} {q : Nat}, (- p) = - q -> p = q.
Proof.
  intros p q e.
  congru (fun (x : Integer) . match x with | - r => r | 0 => p | + _ => p end), e |- e'.
  simpl in e'.
  ipso e'.
Qed.

End negative. (* magnitude.negative *)

Module positive. (* magnitude.positive *)

(* magnitude.positive.injectivity *)
Lemma injectivity
  : forall {p : Nat} {q : Nat}, (+ p) = + q -> p = q.
Proof.
  intros p q e.
  congru (fun (x : Integer) . match x with | - _ => p | 0 => p | + r => r end), e |- e'.
  simpl in e'.
  ipso e'.
Qed.

End positive. (* magnitude.positive *)

(* magnitude.injectivity *)
Theorem injectivity
  : forall (p : Nat) (q : Nat),
      (- p = - q -> p = q) /\ (+ p = + q -> p = q).
Proof.
  intros p q.
  divide et impera.
  - ipso (@magnitude.negative.injectivity p q).
  - ipso (@magnitude.positive.injectivity p q).
Qed.

End magnitude. (* magnitude *)

Module embedding. (* embedding *)

(* embedding.injectivity *)
Theorem injectivity
  : forall {m : Nat0} {n : Nat0},
      convert.from.nat0 m = convert.from.nat0 n -> m = n.
Proof.
  intros m n e.
  match m with | | p end; match n with | | q end.
  - quod idem est.
  - simpl in e.
    ex e quodlibet.
  - simpl in e.
    ex e quodlibet.
  - simpl in e.
    let proof e' := magnitude.positive.injectivity e.
    leibniz e' in |- *.
    quod idem est.
Qed.

End embedding. (* embedding *)

Module difference. (* difference *)

Module nat. (* difference.nat *)

(* difference.nat.reflexivity *)
Lemma reflexivity : forall (n : Nat), sub.nat n n = 0.
Proof.
  intros n.
  match n with | | n' by IH end per Nat.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    ipso IH.
Qed.

Module left. (* difference.nat.left *)

Module inversion. (* difference.nat.left.inversion *)

(* difference.nat.left.inversion.addition *)
Lemma addition
  : forall (k : Nat) (p : Nat), sub.nat (k + p)%n p = + k.
Proof.
  intros k p.
  match p with | | p' by IH end per Nat.induction.
  - leibniz (Nat.addition.commutativity k Nat.One) in |- *.
    simpl in |- *.
    quod idem est.
  - leibniz (Nat.addition.commutativity k (Nat.Successor p')) in |- *.
    simpl in |- *.
    leibniz (Nat.addition.commutativity p' k) in |- *.
    ipso IH.
Qed.

End inversion. (* difference.nat.left.inversion *)

End left. (* difference.nat.left *)

Module right. (* difference.nat.right *)

Module inversion. (* difference.nat.right.inversion *)

(* difference.nat.right.inversion.addition *)
Lemma addition
  : forall (k : Nat) (p : Nat), sub.nat p (k + p)%n = - k.
Proof.
  intros k p.
  match p with | | p' by IH end per Nat.induction.
  - leibniz (Nat.addition.commutativity k Nat.One) in |- *.
    simpl in |- *.
    quod idem est.
  - leibniz (Nat.addition.commutativity k (Nat.Successor p')) in |- *.
    simpl in |- *.
    leibniz (Nat.addition.commutativity p' k) in |- *.
    ipso IH.
Qed.

End inversion. (* difference.nat.right.inversion *)

End right. (* difference.nat.right *)

(* difference.nat.invariance *)
Lemma invariance
  : forall {p : Nat} {q : Nat} {r : Nat} {s : Nat},
      (p + s)%n = (r + q)%n -> sub.nat p q = sub.nat r s.
Proof.
  intros p q r s h.
  let proof t := Nat.order.strict.trichotomy p q.
  match t with | lt | rest end.
  - simpl ( _ < _ )%n in lt.
    match &lt with | k e end.
    symm in e.
    leibniz e in h |- *.
    leibniz (Nat.addition.commutativity p k) in |- *.
    leibniz (difference.nat.right.inversion.addition k p) in |- *.
    leibniz (Nat.addition.left.commutativity r p k) in h.
    let proof e'' := Nat.addition.left.cancellation h.
    leibniz e'' in |- *.
    leibniz (Nat.addition.commutativity r k) in |- *.
    leibniz (difference.nat.right.inversion.addition k r) in |- *.
    quod idem est.
  - match rest with | eq | gt end.
    + leibniz &eq in h |- *.
      leibniz (difference.nat.reflexivity q) in |- *.
      leibniz (Nat.addition.commutativity r q) in h.
      let proof e := Nat.addition.left.cancellation h.
      leibniz e in |- *.
      leibniz (difference.nat.reflexivity r) in |- *.
      quod idem est.
    + simpl ( _ < _ )%n in gt.
      match &gt with | k e end.
      symm in e.
      leibniz e in h |- *.
      leibniz (Nat.addition.commutativity q k) in |- *.
      leibniz (difference.nat.left.inversion.addition k q) in |- *.
      leibniz (Nat.addition.associativity q k s) in h.
      leibniz (Nat.addition.commutativity r q) in h.
      let proof e'' := Nat.addition.left.cancellation h.
      symm in e''.
      leibniz e'' in |- *.
      leibniz (difference.nat.left.inversion.addition k s) in |- *.
      quod idem est.
Qed.

(* difference.nat.negation *)
Lemma negation
  : forall (p : Nat) (q : Nat), negate (sub.nat p q) = sub.nat q p.
Proof.
  intros p q.
  let proof t := Nat.order.strict.trichotomy p q.
  match t with | lt | rest end.
  - simpl ( _ < _ )%n in lt.
    match &lt with | k e end.
    symm in e.
    leibniz e in |- *.
    leibniz (Nat.addition.commutativity p k) in |- *.
    leibniz (difference.nat.right.inversion.addition k p) in |- *.
    leibniz (difference.nat.left.inversion.addition  k p) in |- *.
    simpl in |- *.
    quod idem est.
  - match rest with | eq | gt end.
    + leibniz &eq in |- *.
      leibniz (difference.nat.reflexivity q) in |- *.
      simpl in |- *.
      quod idem est.
    + simpl ( _ < _ )%n in gt.
      match &gt with | k e end.
      symm in e.
      leibniz e in |- *.
      leibniz (Nat.addition.commutativity q k) in |- *.
      leibniz (difference.nat.left.inversion.addition  k q) in |- *.
      leibniz (difference.nat.right.inversion.addition k q) in |- *.
      simpl in |- *.
      quod idem est.
Qed.

(* difference.nat.specification *)
Lemma specification
  : forall (p : Nat) (q : Nat),
      (ramp (sub.nat p q) + q)%n0
    = (ramp (negate (sub.nat p q)) + p)%n0.
Proof.
  intros p q.
  let proof t := Nat.order.strict.trichotomy p q.
  match t with | lt | rest end.
  - simpl ( _ < _ )%n in lt.
    match &lt with | k e end.
    symm in e.
    leibniz e in |- *.
    leibniz (Nat.addition.commutativity p k) in |- *.
    leibniz (difference.nat.right.inversion.addition k p) in |- *.
    simpl in |- *.
    quod idem est.
  - match rest with | eq | gt end.
    + leibniz &eq in |- *.
      leibniz (difference.nat.reflexivity q) in |- *.
      simpl in |- *.
      quod idem est.
    + simpl ( _ < _ )%n in gt.
      match &gt with | k e end.
      symm in e.
      leibniz e in |- *.
      leibniz (Nat.addition.commutativity q k) in |- *.
      leibniz (difference.nat.left.inversion.addition k q) in |- *.
      simpl in |- *.
      quod idem est.
Qed.

Module negative. (* difference.nat.negative *)

(* difference.nat.negative.specification *)
Lemma specification
  : forall (p : Nat) (q : Nat) (k : Nat), sub.nat p q = - k <-> (p + k)%n = q.
Proof.
  intros p q k.
  divide et impera.
  - intro e.
    let proof s := difference.nat.specification p q.
    leibniz e in s.
    simpl in s.
    let proof e' := Nat0.positive.injectivity s.
    leibniz (Nat.addition.commutativity p k) in |- *.
    ipso e'.
  - intro e.
    symm in e.
    leibniz e in |- *.
    leibniz (Nat.addition.commutativity p k) in |- *.
    ipso (difference.nat.right.inversion.addition k p).
Qed.

End negative. (* difference.nat.negative *)

Module zero. (* difference.nat.zero *)

(* difference.nat.zero.specification *)
Lemma specification
  : forall (p : Nat) (q : Nat), sub.nat p q = 0 <-> p = q.
Proof.
  intros p q.
  divide et impera.
  - intro e.
    let proof s := difference.nat.specification p q.
    leibniz e in s.
    simpl in s.
    let proof e' := Nat0.positive.injectivity s.
    ipso e'.
  - intro e.
    leibniz e in |- *.
    ipso (difference.nat.reflexivity q).
Qed.

End zero. (* difference.nat.zero *)

Module positive. (* difference.nat.positive *)

(* difference.nat.positive.specification *)
Lemma specification
  : forall (p : Nat) (q : Nat) (k : Nat), sub.nat p q = + k <-> (q + k)%n = p.
Proof.
  intros p q k.
  divide et impera.
  - intro e.
    let proof s := difference.nat.specification p q.
    leibniz e in s.
    simpl in s.
    let proof e' := Nat0.positive.injectivity s.
    leibniz (Nat.addition.commutativity q k) in |- *.
    ipso e'.
  - intro e.
    symm in e.
    leibniz e in |- *.
    leibniz (Nat.addition.commutativity q k) in |- *.
    ipso (difference.nat.left.inversion.addition k q).
Qed.

End positive. (* difference.nat.positive *)

(* difference.nat.scaling *)
Lemma scaling
  : forall (k : Nat) (p : Nat) (q : Nat),
      (+ k) * sub.nat p q = sub.nat (k * p)%n (k * q)%n.
Proof.
  intros k p q.
  let proof t := Nat.order.strict.trichotomy p q.
  match t with | lt | rest end.
  - simpl ( _ < _ )%n in lt.
    match &lt with | j e end.
    symm in e.
    leibniz e in |- *.
    leibniz (Nat.addition.commutativity p j) in |- *.
    leibniz (difference.nat.right.inversion.addition j p) in |- *.
    simpl in |- *.
    leibniz (Nat.multiplication.left.distributivity.over.addition k j p) in |- *.
    leibniz (difference.nat.right.inversion.addition
              (k * j)%n (k * p)%n) in |- *.
    quod idem est.
  - match rest with | eq | gt end.
    + leibniz &eq in |- *.
      leibniz (difference.nat.reflexivity q) in |- *.
      leibniz (difference.nat.reflexivity (k * q)%n) in |- *.
      simpl in |- *.
      quod idem est.
    + simpl ( _ < _ )%n in gt.
      match &gt with | j e end.
      symm in e.
      leibniz e in |- *.
      leibniz (Nat.addition.commutativity q j) in |- *.
      leibniz (difference.nat.left.inversion.addition j q) in |- *.
      simpl in |- *.
      leibniz (Nat.multiplication.left.distributivity.over.addition k j q) in |- *.
      leibniz (difference.nat.left.inversion.addition
                (k * j)%n (k * q)%n) in |- *.
      quod idem est.
Qed.

End nat. (* difference.nat *)

Module nat0. (* difference.nat0 *)

(* difference.nat0.canonicity *)
Lemma canonicity
  : forall (x : Integer), sub.nat0 (ramp x) (ramp (negate x)) = x.
Proof.
  intros x.
  match x with | p | | p end; simpl in |- *; quod idem est.
Qed.

(* difference.nat0.reflexivity *)
Lemma reflexivity
  : forall (n : Nat0), sub.nat0 n n = 0.
Proof.
  intros n.
  match n with | | p end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    ipso (difference.nat.reflexivity p).
Qed.

Module left. (* difference.nat0.left *)

Module inversion. (* difference.nat0.left.inversion *)

(* difference.nat0.left.inversion.addition *)
Lemma addition
  : forall (k : Nat) (a : Nat0),
      sub.nat0 (k + a)%n0 a = + k.
Proof.
  intros k a.
  match a with | | q end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    ipso (difference.nat.left.inversion.addition k q).
Qed.

End inversion. (* difference.nat0.left.inversion *)

(* difference.nat0.left.negation *)
Theorem negation : forall (b : Nat0), sub.nat0 Nat0.Zero b = negate (convert.from.nat0 b).
Proof.
  intro b.
  match &b with | | q end; simpl in |- *; quod idem est.
Qed.

End left. (* difference.nat0.left *)

Module right. (* difference.nat0.right *)

Module inversion. (* difference.nat0.right.inversion *)

(* difference.nat0.right.inversion.addition *)
Lemma addition
  : forall (k : Nat) (a : Nat0),
      sub.nat0 a (k + a)%n0 = - k.
Proof.
  intros k a.
  match a with | | q end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    ipso (difference.nat.right.inversion.addition k q).
Qed.

End inversion. (* difference.nat0.right.inversion *)

(* difference.nat0.right.identity *)
Theorem identity : forall (a : Nat0), sub.nat0 a Nat0.Zero = convert.from.nat0 a.
Proof.
  intro a.
  match &a with | | p end; simpl in |- *; quod idem est.
Qed.

End right. (* difference.nat0.right *)

(* difference.nat0.specification *)
Theorem specification
  : forall (a : Nat0) (b : Nat0),
      (ramp (sub.nat0 a b) + b)%n0
      = (ramp (negate (sub.nat0 a b)) + a)%n0.
Proof.
  intros a b.
  match a with | | p end; match b with | | q end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    ipso (difference.nat.specification p q).
Qed.

(* difference.nat0.invariance *)
Theorem invariance
  : forall {a : Nat0} {b : Nat0} {c : Nat0} {d : Nat0},
      (a + d)%n0 = (c + b)%n0 ->
      sub.nat0 a b = sub.nat0 c d.
Proof.
  intros a b c d h.
  match a with | | p end; match b with | | q end.
  - simpl in h.
    leibniz (Nat0.addition.commutativity c Nat0.Zero) in h.
    simpl in h.
    leibniz h in |- *.
    leibniz (difference.nat0.reflexivity c) in |- *.
    simpl in |- *.
    quod idem est.
  - simpl in h.
    leibniz h in |- *.
    leibniz (Nat0.addition.commutativity c q) in |- *.
    leibniz (difference.nat0.right.inversion.addition q c) in |- *.
    simpl in |- *.
    quod idem est.
  - leibniz (Nat0.addition.commutativity c Nat0.Zero) in h.
    let proof h : (p + d)%n0 = c := &h.
    symm in h.
    leibniz h in |- *.
    leibniz (difference.nat0.left.inversion.addition p d) in |- *.
    simpl in |- *.
    quod idem est.
  - match c with | | r end; match d with | | s end.
    + simpl in h.
      let proof e := Nat0.positive.injectivity h.
      leibniz e in |- *.
      simpl in |- *.
      leibniz (difference.nat.reflexivity q) in |- *.
      quod idem est.
    + simpl in h.
      let proof e := Nat0.positive.injectivity h.
      symm in e.
      leibniz e in |- *.
      simpl in |- *.
      leibniz (Nat.addition.commutativity p s) in |- *.
      leibniz (difference.nat.right.inversion.addition s p) in |- *.
      quod idem est.
    + simpl in h.
      let proof e := Nat0.positive.injectivity h.
      leibniz e in |- *.
      simpl in |- *.
      leibniz (difference.nat.left.inversion.addition r q) in |- *.
      quod idem est.
    + simpl in h.
      let proof e := Nat0.positive.injectivity h.
      simpl in |- *.
      ipso (difference.nat.invariance e).
Qed.

(* difference.nat0.negation *)
Lemma negation
  : forall (a : Nat0) (b : Nat0),
      negate (sub.nat0 a b) = sub.nat0 b a.
Proof.
  intros a b.
  match a with | | p end; match b with | | q end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    ipso (difference.nat.negation p q).
Qed.

(* difference.nat0.additivity *)
Theorem additivity
  : forall (a : Nat0) (b : Nat0) (c : Nat0) (d : Nat0),
      (sub.nat0 a b) + (sub.nat0 c d)
    = sub.nat0 (a + c)%n0 (b + d)%n0.
Proof.
  intros a b c d.
  simpl add in |- *.
  lemma facto
    : (ramp (sub.nat0 &a &b) + ramp (sub.nat0 &c &d)
      + (&b + &d))%n0
      = (&a + &c
        + (ramp (negate (sub.nat0 &a &b))
            + ramp (negate (sub.nat0 &c &d))))%n0.
  {
    leibniz (Nat0.addition.interchange
              (ramp (sub.nat0 a b))
              (ramp (sub.nat0 c d))
              b d) in |- *.
    leibniz (difference.nat0.specification a b) in |- *.
    leibniz (difference.nat0.specification c d) in |- *.
    leibniz (Nat0.addition.interchange
              (ramp (negate (sub.nat0 a b))) a
              (ramp (negate (sub.nat0 c d))) c) in |- *.
    leibniz (Nat0.addition.commutativity
              (ramp (negate (sub.nat0 a b))
                + ramp (negate (sub.nat0 c d)))%n0
              (a + c)%n0) in |- *.
    quod idem est.
  }
  ipso (@difference.nat0.invariance
          (ramp (sub.nat0 a b) + ramp (sub.nat0 c d))%n0
          (ramp (negate (sub.nat0 a b))
            + ramp (negate (sub.nat0 c d)))%n0
          (a + c)%n0
          (b + d)%n0
          facto).
Qed.

(* difference.nat0.scaling *)
Lemma scaling
  : forall (k : Nat) (a : Nat0) (b : Nat0),
      (+ k) * sub.nat0 a b
      = sub.nat0
          (k * a)%n0
          (k * b)%n0.
Proof.
  intros k a b.
  match a with | | p end; match b with | | q end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - lemma facto
      : (+ &k) * sub.nat &p &q = sub.nat (&k * &p)%n (&k * &q)%n.
    {
      ipso (difference.nat.scaling k p q).
    }
    let proof facto
      : (+ &k) * sub.nat0 p q
        = sub.nat (&k * &p)%n (&k * &q)%n
      := facto.
    ipso facto.
Qed.

End nat0. (* difference.nat0 *)

End difference. (* difference *)

Module ramp. (* ramp *)

(* ramp.scaling *)
Lemma scaling
  : forall (k : Nat) (x : Integer),
      ramp ((+ k) * x) = (k * ramp x)%n0.
Proof.
  intros k x.
  match x with | x' | | x' end; simpl in |- *; quod idem est.
Qed.

End ramp. (* ramp *)

Module negation. (* negation *)

(* negation.involution *)
Theorem involution : forall (x : Integer), negate (negate x) = x.
Proof.
  intros x.
  match x with | p | | n end; simpl in |- *; quod idem est.
Qed.

(* negation.additivity *)
Theorem additivity
  : forall (m : Integer) (n : Integer), negate (m + n) = negate m + negate n.
Proof.
  intros m n.
  simpl add in |- *.
  leibniz (difference.nat0.negation
            (ramp m + ramp n)%n0
            (ramp (negate m) + ramp (negate n))%n0) in |- *.
  leibniz (negation.involution m) in |- *.
  leibniz (negation.involution n) in |- *.
  quod idem est.
Qed.

End negation. (* negation *)

Module addition. (* addition *)

(* addition.associativity *)
Theorem associativity
  : forall (l : Integer) (m : Integer) (n : Integer),
      (l + m) + n = l + (m + n).
Proof.
  intros l m n.
  let proof el := symm (difference.nat0.canonicity l).
  let proof em := symm (difference.nat0.canonicity m).
  let proof en := symm (difference.nat0.canonicity n).
  leibniz el in |- *.
  leibniz em in |- *.
  leibniz en in |- *.
  leibniz (difference.nat0.additivity
            (ramp l)
            (ramp (negate l))
            (ramp m)
            (ramp (negate m))) in |- *.
  leibniz (difference.nat0.additivity
            (ramp l + ramp m)%n0
            (ramp (negate l) + ramp (negate m))%n0
            (ramp n)
            (ramp (negate n))) in |- *.
  leibniz (difference.nat0.additivity
            (ramp m)
            (ramp (negate m))
            (ramp n)
            (ramp (negate n))) in |- *.
  leibniz (difference.nat0.additivity
            (ramp l)
            (ramp (negate l))
            (ramp m + ramp n)%n0
            (ramp (negate m) + ramp (negate n))%n0) in |- *.
  leibniz (Nat0.addition.associativity
            (ramp l)
            (ramp m)
            (ramp n)) in |- *.
  leibniz (Nat0.addition.associativity
            (ramp (negate l))
            (ramp (negate m))
            (ramp (negate n))) in |- *.
  quod idem est.
Qed.

(* addition.commutativity *)
Theorem commutativity
  : forall (m : Integer) (n : Integer), m + n = n + m.
Proof.
  intros m n.
  simpl add in |- *.
  leibniz (Nat0.addition.commutativity
            (ramp m)
            (ramp n)) in |- *.
  leibniz (Nat0.addition.commutativity
            (ramp (negate m))
            (ramp (negate n))) in |- *.
  quod idem est.
Qed.

Module left. (* addition.left *)

(* addition.left.identity *)
Theorem identity : forall (n : Integer), 0 + n = n.
Proof.
  intros n.
  match n with | n' | | n' end; simpl add in |- *; simpl in |- *; quod idem est.
Qed.

(* addition.left.commutativity *)
Lemma commutativity
  : forall (l : Integer) (m : Integer) (n : Integer), l + (m + n) = m + (l + n).
Proof.
  intros l m n.
  leibniz (addition.commutativity l (m + n)) in |- *.
  leibniz (addition.associativity m n l)     in |- *.
  leibniz (addition.commutativity n l)       in |- *.
  quod idem est.
Qed.

(* addition.left.inverse *)
Theorem inverse : forall (n : Integer), negate n + n = 0.
Proof.
  intros n.
  match n with | p | | p end.
  - simpl add in |- *.
    simpl in |- *.
    ipso (difference.nat.reflexivity p).
  - simpl add in |- *.
    simpl in |- *.
    quod idem est.
  - simpl add in |- *.
    simpl in |- *.
    ipso (difference.nat.reflexivity p).
Qed.

(* addition.left.cancellation *)
Theorem cancellation
  : forall {k : Integer} {m : Integer} {n : Integer}, k + m = k + n -> m = n.
Proof.
  intros k m n h.
  congru (add (negate k)), h |- h'.
  leibniz <- (addition.associativity (negate k) k m)
          in h'.
  leibniz <- (addition.associativity (negate k) k n)
          in h'.
  leibniz (addition.left.inverse k)  in h'.
  leibniz (addition.left.identity m) in h'.
  leibniz (addition.left.identity n) in h'.
  ipso h'.
Qed.

End left. (* addition.left *)

Module right. (* addition.right *)

(* addition.right.identity *)
Theorem identity : forall (n : Integer), n + 0 = n.
Proof.
  intros n.
  leibniz (addition.commutativity n 0) in |- *.
  ipso (addition.left.identity n).
Qed.

(* addition.right.inverse *)
Theorem inverse : forall (n : Integer), n + negate n = 0.
Proof.
  intros n.
  leibniz (addition.commutativity n (negate n)) in |- *.
  ipso (addition.left.inverse n).
Qed.

(* addition.right.cancellation *)
Theorem cancellation
  : forall {m : Integer} {n : Integer} {k : Integer}, m + k = n + k -> m = n.
Proof.
  intros m n k h.
  leibniz (addition.commutativity m k) in h.
  leibniz (addition.commutativity n k) in h.
  ipso (addition.left.cancellation h).
Qed.

End right. (* addition.right *)

(* addition.interchange *)
Theorem interchange
  : forall (a : Integer) (b : Integer) (c : Integer) (d : Integer),
      (a + b) + (c + d) = (a + c) + (b + d).
Proof.
  intros a b c d.
  leibniz (addition.associativity a b (c + d)) in |- *.
  leibniz (addition.left.commutativity b c d)  in |- *.
  leibniz (addition.associativity a c (b + d)) in |- *.
  quod idem est.
Qed.

(* addition.identity *)
Theorem identity
  : forall (n : Integer), (0 + n = n) /\ (n + 0 = n).
Proof.
  intros n.
  divide et impera.
  - ipso (addition.left.identity  n).
  - ipso (addition.right.identity n).
Qed.

(* addition.inverse *)
Theorem inverse
  : forall (n : Integer), (negate n + n = 0) /\ (n + negate n = 0).
Proof.
  intros n.
  divide et impera.
  - ipso (addition.left.inverse  n).
  - ipso (addition.right.inverse n).
Qed.

(* addition.cancellativity *)
Theorem cancellativity
  : forall (m : Integer) (n : Integer) (k : Integer),
    (m + n = m + k -> n = k) /\ (m + n = k + n -> m = k).
Proof.
  intros m n k.
  divide et impera.
  - ipso (@addition.left.cancellation  m n k).
  - ipso (@addition.right.cancellation m k n).
Qed.

Module inversion. (* addition.inversion *)

(* addition.inversion.subtraction *)
Theorem subtraction
  : forall (m : Integer) (n : Integer), (m - n) + n = m.
Proof.
  intros m n.
  let proof s : &m - &n = &m + negate &n := refl _.
  leibniz &s in |- *.
  leibniz (addition.associativity &m (negate &n) &n) in |- *.
  leibniz (addition.left.inverse &n) in |- *.
  ipso (addition.right.identity &m).
Qed.

End inversion. (* addition.inversion *)

Module order. (* addition.order *)

Module strict. (* addition.order.strict *)

(* addition.order.strict.monotonicity *)
Theorem monotonicity
  : forall (k : Integer) (m : Integer) (n : Integer),
      m < n -> k + m < k + n.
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

(* Adding [negate x] to both sides takes [x] away again. *)
(* addition.order.strict.cancellation *)
Theorem cancellation : forall (x : Integer) (y : Integer) (z : Integer), x + y < x + z -> y < z.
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

End strict. (* addition.order.strict *)

(* addition.order.monotonicity *)
Theorem monotonicity : forall (x : Integer) (y : Integer) (z : Integer), y <= z -> x + y <= x + z.
Proof.
  intros x y z h.
  match &h with | e | smaller end.
  - leibniz &e in |- *.
    ipso (disjoin (refl (&x + &z)), _).
  - ipso (disjoin _, (addition.order.strict.monotonicity &x &y &z &smaller)).
Qed.

Module mixed. (* addition.order.mixed *)

(* [a + b] is [a + d] less a gap, and [a + d] is [c + d] less another, so the
 * two gaps added are the gap of [a + b] below [c + d].
 *)
(* addition.order.mixed.monotonicity *)
Theorem monotonicity
  : forall (a : Integer) (b : Integer) (c : Integer) (d : Integer),
      a <= c -> b < d -> a + b < c + d.
Proof.
  intros a b c d h k.
  let proof first := addition.order.strict.monotonicity &a &b &d &k.
  match &h with | e | smaller end.
  - leibniz <- &e in |- *.
    ipso &first.
  - simpl ( _ < _ ) in &smaller, &first |- *.
    match &smaller with | p ep end.
    match &first with | q eq end.
    exists (&q + &p)%n.
    lemma facto : (&a + &b) + ((+ &q) + (+ &p)) = &c + &d.
    {
      leibniz
        <- (addition.associativity (&a + &b) (+ &q) (+ &p)),
        &eq,
        (addition.associativity &a &d (+ &p)),
        (addition.commutativity &d (+ &p)),
        <- (addition.associativity &a (+ &p) &d),
        &ep
        in |- *.
      quod idem est.
    }
    ipso facto.
Qed.

End mixed. (* addition.order.mixed *)

(* Equal right summands leave the left ones' order; a smaller right one makes
 * the sum smaller by [addition.order.mixed.monotonicity].
 *)
(* addition.order.accumulation *)
Theorem accumulation
  : forall (a : Integer) (b : Integer) (c : Integer) (d : Integer),
      a <= c -> b <= d -> a + b <= c + d.
Proof.
  intros a b c d h k.
  match &k with | e | smaller end.
  - leibniz &e in |- *.
    let proof s := addition.order.monotonicity &d &a &c &h.
    leibniz (addition.commutativity &d &a), (addition.commutativity &d &c) in &s.
    ipso &s.
  - ipso (disjoin _, (addition.order.mixed.monotonicity &a &b &c &d &h &smaller)).
Qed.

End order. (* addition.order *)

End addition. (* addition *)

Module subtraction. (* subtraction *)

(* subtraction.specification *)
Theorem specification
  : forall (m : Integer) (n : Integer), m - n = m + negate n.
Proof.
  intros m n.
  ipso (refl _).
Qed.

Module inversion. (* subtraction.inversion *)

(* subtraction.inversion.addition *)
Theorem addition
  : forall (m : Integer) (n : Integer), (m + n) - n = m.
Proof.
  intros m n.
  simpl sub in |- *.
  leibniz (addition.associativity m n (negate n)) in |- *.
  leibniz (addition.right.inverse n) in |- *.
  ipso (addition.right.identity m).
Qed.

End inversion. (* subtraction.inversion *)

Module right. (* subtraction.right *)

(* [n - 0] is [n + negate 0]; reading it through [addition.inversion]
 * instead needs no fact about [negate 0].
 *)
(* subtraction.right.identity *)
Theorem identity : forall (n : Integer), n - 0 = n.
Proof.
  intros n.
  leibniz <- (addition.right.identity (&n - 0)) in |- *.
  ipso (addition.inversion.subtraction &n 0).
Qed.

End right. (* subtraction.right *)

End subtraction. (* subtraction *)

Module order. (* order *)

Module strict. (* order.strict *)

(* order.strict.irreflexivity *)
Theorem irreflexivity : forall (n : Integer), ~ (n < n).
Proof.
  intros n.
  simpl (~ _) in |- *.
  intro h.
  simpl ( _ < _ ) in h.
  match h with | k e end.
  let proof e' := trans e, (symm (addition.right.identity n)).
  let proof f := addition.left.cancellation e'.
  ex f quodlibet.
Qed.

(* order.strict.transitivity *)
Theorem transitivity
  : forall {l : Integer} {m : Integer} {n : Integer},
      l < m -> m < n -> l < n.
Proof.
  intros l m n h1 h2.
  simpl ( _ < _ ) in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  simpl ( _ < _ ) in |- *.
  exists (k1 + k2)%n.
  lemma facto : &l + ((+ &k1) + (+ &k2)) = &n.
  {
    leibniz <- (addition.associativity l (+ k1) (+ k2)) in |- *.
    leibniz e1 in |- *.
    ipso e2.
  }
  ipso facto.
Qed.

End strict. (* order.strict *)

Module sign. (* order.sign *)

(* [- p] plus [+ p] is 0. *)
(* order.sign.negativity *)
Theorem negativity : forall (p : Nat), - p < 0.
Proof.
  intro p.
  simpl ( _ < _ ) in |- *.
  exists &p.
  ipso (addition.left.inverse (+ &p)).
Qed.

(* order.sign.positivity *)
Theorem positivity : forall (p : Nat), 0 < + p.
Proof.
  intro p.
  simpl ( _ < _ ) in |- *.
  exists &p.
  simpl add in |- *.
  simpl in |- *.
  quod idem est.
Qed.

End sign. (* order.sign *)

Module negation. (* order.negation *)

Module strict. (* order.negation.strict *)

(* Adding [negate x + negate y] to both sides of [x < y] leaves
 * [negate y < negate x].
 *)
(* order.negation.strict.reversal *)
Theorem reversal : forall (x : Integer) (y : Integer), x < y <-> negate y < negate x.
Proof.
  intros x y.
  lemma forward : forall (a : Integer) (b : Integer), a < b -> negate b < negate a.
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

End strict. (* order.negation.strict *)

(* Equal sides stay equal, and a strict order reverses by
 * [order.negation.strict.reversal].
 *)
(* order.negation.reversal *)
Theorem reversal : forall (x : Integer) (y : Integer), x <= y -> negate y <= negate x.
Proof.
  intros x y h.
  match &h with | e | smaller end.
  - leibniz &e in |- *.
    ipso (disjoin (refl (negate &y)), _).
  - ipso (disjoin _, (modus aequans (order.negation.strict.reversal &x &y), &smaller)).
Qed.

End negation. (* order.negation *)

Module subtraction. (* order.subtraction *)

Module left. (* order.subtraction.left *)

(* order.subtraction.left.monotonicity *)
Theorem monotonicity : forall (x : Integer) (y : Integer) (z : Integer), y < z -> y - x < z - x.
Proof.
  intros x y z h.
  leibniz (subtraction.specification &y &x), (subtraction.specification &z &x) in |- *.
  leibniz (addition.commutativity &y (negate &x)), (addition.commutativity &z (negate &x)) in |- *.
  ipso (addition.order.strict.monotonicity (negate &x) &y &z &h).
Qed.

End left. (* order.subtraction.left *)

Module right. (* order.subtraction.right *)

(* order.subtraction.right.antitonicity *)
Theorem antitonicity : forall (x : Integer) (y : Integer) (z : Integer), y < z -> x - z < x - y.
Proof.
  intros x y z h.
  leibniz (subtraction.specification &x &z), (subtraction.specification &x &y) in |- *.
  ipso (addition.order.strict.monotonicity &x (negate &z) (negate &y)
          (modus aequans (order.negation.strict.reversal &y &z), &h)).
Qed.

End right. (* order.subtraction.right *)

(* order.subtraction.positivity *)
Theorem positivity : forall (x : Integer) (y : Integer), x < y <-> 0 < y - x.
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

End subtraction. (* order.subtraction *)

Module incrementation. (* order.incrementation *)

(* order.incrementation.extensivity *)
Theorem extensivity : forall (x : Integer), x < x + (+ Nat.One).
Proof.
  intro x.
  simpl ( _ < _ ) in |- *.
  exists Nat.One.
  quod idem est.
Qed.

(* A difference [k] is [1] or the successor of another, [j]; [1] gives
 * [x + 1 = y], the successor gives [(x + 1) + j = y].
 *)
(* order.incrementation.specification *)
Theorem specification : forall (x : Integer) (y : Integer), x < y <-> x + (+ Nat.One) <= y.
Proof.
  intros x y.
  divide et impera.
  - intro h.
    simpl ( _ < _ ) in &h.
    match &h with | k e end.
    match &k with | One | Successor j end.
    + ipso (disjoin &e, _).
    + lemma facto : (&x + (+ Nat.One)) + (+ &j) = &y.
      {
        leibniz (addition.associativity &x (+ Nat.One) (+ &j)) in |- *.
        ipso &e.
      }
      lemma later : &x + (+ Nat.One) < &y.
      {
        simpl ( _ < _ ) in |- *.
        exists &j.
        ipso facto.
      }
      ipso (disjoin _, &later).
  - intro h.
    match &h with | e | later end.
    + leibniz <- &e in |- *.
      ipso (order.incrementation.extensivity &x).
    + ipso (order.strict.transitivity (order.incrementation.extensivity &x) &later).
Qed.

(* order.incrementation.adjacency *)
Theorem adjacency : forall (x : Integer) (y : Integer), ~ (x < y /\ y < x + (+ Nat.One)).
Proof.
  intros x y.
  simpl (~ _) in |- *.
  intro h.
  match &h with | above below end.
  match (modus aequans (order.incrementation.specification &x &y), &above) with | e | later end.
  - leibniz <- &e in &below.
    ipso (order.strict.irreflexivity (&x + (+ Nat.One)) &below).
  - ipso (order.strict.irreflexivity &y (order.strict.transitivity &below &later)).
Qed.

End incrementation. (* order.incrementation *)

Module decrementation. (* order.decrementation *)

(* order.decrementation.extensivity *)
Theorem extensivity : forall (x : Integer), x - (+ Nat.One) < x.
Proof.
  intro x.
  simpl ( _ < _ ) in |- *.
  exists Nat.One.
  leibniz
    (subtraction.specification &x (+ Nat.One)),
    (addition.associativity &x (negate (+ Nat.One)) (+ Nat.One)),
    (addition.left.inverse (+ Nat.One)),
    (addition.right.identity &x)
    in |- *.
  quod idem est.
Qed.

End decrementation. (* order.decrementation *)

(* [x < y + 1] is [x + 1 <= y + 1], and [1] cancels from both sides. *)
(* order.discreteness *)
Theorem discreteness : forall (x : Integer) (y : Integer), x < y + (+ Nat.One) <-> x <= y.
Proof.
  intros x y.
  divide et impera.
  - intro h.
    match (modus aequans (order.incrementation.specification &x (&y + (+ Nat.One))), &h)
      with | e | smaller end.
    + ipso (disjoin (addition.right.cancellation &e), _).
    + leibniz
        (addition.commutativity &x (+ Nat.One)),
        (addition.commutativity &y (+ Nat.One))
        in &smaller.
      ipso (disjoin _, (addition.order.strict.cancellation (+ Nat.One) &x &y &smaller)).
  - intro h.
    match &h with | e | smaller end.
    + leibniz &e in |- *.
      ipso (order.incrementation.extensivity &y).
    + ipso (order.strict.transitivity &smaller (order.incrementation.extensivity &y)).
Qed.

Module embedding. (* order.embedding *)

(* Both orders are a positive difference added, and [convert.from.nat0]
 * carries a sum with a positive [k] to the same sum, case by case.
 *)
(* order.embedding.preservation *)
Theorem preservation
  : forall (m : Nat0) (n : Nat0),
      Nat0.LessThan m n <-> LessThan (convert.from.nat0 m) (convert.from.nat0 n).
Proof.
  intros m n.
  lemma additivity
    : forall (a : Nat0) (k : Nat),
        convert.from.nat0 (a + Nat0.Positive k)%n0 = convert.from.nat0 a + (+ k).
  {
    intros a k.
    match &a with | | p end; simpl add in |- *; simpl in |- *; quod idem est.
  }
  divide et impera.
  - intro h.
    simpl Nat0.LessThan in &h.
    match &h with | k e end.
    simpl LessThan in |- *.
    exists &k.
    leibniz <- (&additivity &m &k), &e in |- *.
    quod idem est.
  - intro h.
    simpl LessThan in &h.
    match &h with | k e end.
    simpl Nat0.LessThan in |- *.
    exists &k.
    leibniz <- (&additivity &m &k) in &e.
    ipso (embedding.injectivity &e).
Qed.

(* order.embedding.nonnegativity *)
Theorem nonnegativity : forall (n : Nat0), 0 <= convert.from.nat0 n.
Proof.
  intro n.
  match &n with | | p end.
  - ipso (disjoin (refl 0), _).
  - ipso (disjoin _, (order.sign.positivity &p)).
Qed.

End embedding. (* order.embedding *)

End order. (* order *)

Module multiplication. (* multiplication *)

(* multiplication.commutativity *)
Theorem commutativity
  : forall (m : Integer) (n : Integer), m * n = n * m.
Proof.
  intros m n.
  match m with | m' | | m' end; match n with | n' | | n' end.
  - simpl in |- *.
    leibniz (Nat.multiplication.commutativity m' n') in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (Nat.multiplication.commutativity m' n') in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (Nat.multiplication.commutativity m' n') in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (Nat.multiplication.commutativity m' n') in |- *.
    quod idem est.
Qed.

(* multiplication.associativity *)
Theorem associativity
  : forall (l : Integer) (m : Integer) (n : Integer), (l * m) * n = l * (m * n).
Proof.
  intros l m n.
  match l with | l' | | l' end.
  - match m with | m' | | m' end.
    + match n with | n' | | n' end.
      *
        simpl in |- *.
        leibniz (Nat.multiplication.associativity l' m' n') in |- *.
        quod idem est.
      *
        simpl in |- *.
        quod idem est.
      *
        simpl in |- *.
        leibniz (Nat.multiplication.associativity l' m' n') in |- *.
        quod idem est.
    + simpl in |- *. quod idem est.
    + match n with | n' | | n' end.
      *
        simpl in |- *.
        leibniz (Nat.multiplication.associativity l' m' n') in |- *.
        quod idem est.
      *
        simpl in |- *. quod idem est.
      *
        simpl in |- *.
        leibniz (Nat.multiplication.associativity l' m' n') in |- *.
        quod idem est.
  - simpl in |- *. quod idem est.
  - match m with | m' | | m' end.
    + match n with | n' | | n' end.
      *
        simpl in |- *.
        leibniz (Nat.multiplication.associativity l' m' n') in |- *.
        quod idem est.
      *
        simpl in |- *. quod idem est.
      *
        simpl in |- *.
        leibniz (Nat.multiplication.associativity l' m' n') in |- *.
        quod idem est.
    + simpl in |- *. quod idem est.
    + match n with | n' | | n' end.
      *
        simpl in |- *.
        leibniz (Nat.multiplication.associativity l' m' n') in |- *.
        quod idem est.
      *
        simpl in |- *. quod idem est.
      *
        simpl in |- *.
        leibniz (Nat.multiplication.associativity l' m' n') in |- *.
        quod idem est.
Qed.

Module left. (* multiplication.left *)

(* multiplication.left.identity *)
Theorem identity : forall (n : Integer), (+ Nat.One) * n = n.
Proof.
  intros n.
  match n with | n' | | n' end; simpl in |- *; quod idem est.
Qed.

(* multiplication.left.annihilation *)
Theorem annihilation : forall (n : Integer), 0 * n = 0.
Proof.
  intros n.
  simpl in |- *.
  quod idem est.
Qed.

(* Negating a factor negates the product: the signs say so under every pair
 * of constructors.
 *)
(* multiplication.left.negation *)
Theorem negation
  : forall (m : Integer) (n : Integer), negate m * n = negate (m * n).
Proof.
  intros m n.
  match m with | m' | | m' end.
  - match n with | n' | | n' end; simpl in |- *; quod idem est.
  - simpl in |- *. quod idem est.
  - match n with | n' | | n' end; simpl in |- *; quod idem est.
Qed.

Module positive. (* multiplication.left.positive *)

Module distributivity. (* multiplication.left.positive.distributivity *)

Module over. (* multiplication.left.positive.distributivity.over *)

(* The positive case, which the general one below reduces to. It takes the
 * negation law from [left] rather than from [right]: [right.negation] is
 * proved from this module's own [negation], so reaching for it here would
 * make the two side modules need each other.
 *)
(* multiplication.left.positive.distributivity.over.addition *)
Lemma addition
  : forall (k : Nat) (m : Integer) (n : Integer),
      (+ k) * (m + n) = ((+ k) * m) + ((+ k) * n).
Proof.
  intros k m n.
  simpl add in |- *.
  leibniz (difference.nat0.scaling k
            (ramp m + ramp n)%n0
            (ramp (negate m) + ramp (negate n))%n0) in |- *.
  leibniz (Nat0.multiplication.left.distributivity.over.addition
            k
            (ramp m)
            (ramp n)) in |- *.
  leibniz (Nat0.multiplication.left.distributivity.over.addition
            k
            (ramp (negate m))
            (ramp (negate n))) in |- *.
  leibniz (ramp.scaling k m) in |- *.
  leibniz (ramp.scaling k n) in |- *.
  let proof nm := trans
                (trans
                  (multiplication.commutativity (+ k) (negate m)),
                  (multiplication.left.negation m (+ k))),
                (congru negate, (multiplication.commutativity m (+ k))).
  let proof nn := trans
                (trans
                  (multiplication.commutativity (+ k) (negate n)),
                  (multiplication.left.negation n (+ k))),
                (congru negate, (multiplication.commutativity n (+ k))).
  leibniz <- nm in |- *.
  leibniz <- nn in |- *.
  leibniz (ramp.scaling k (negate m)) in |- *.
  leibniz (ramp.scaling k (negate n)) in |- *.
  quod idem est.
Qed.

End over. (* multiplication.left.positive.distributivity.over *)

End distributivity. (* multiplication.left.positive.distributivity *)

End positive. (* multiplication.left.positive *)

Module distributivity. (* multiplication.left.distributivity *)

Module over. (* multiplication.left.distributivity.over *)

(* multiplication.left.distributivity.over.addition *)
Theorem addition
  : forall (l : Integer) (m : Integer) (n : Integer),
      l * (m + n) = (l * m) + (l * n).
Proof.
  intros l m n.
  match l with | p | | p end.
  - lemma facto
      : negate (+ &p) * (&m + &n) = (negate (+ &p) * &m) + (negate (+ &p) * &n).
    {
      leibniz -> (multiplication.left.negation (+ p) (m + n))
              in |- *.
      leibniz -> (multiplication.left.negation (+ p) m)
              in |- *.
      leibniz -> (multiplication.left.negation (+ p) n)
              in |- *.
      leibniz <- (negation.additivity ((+ p) * m) ((+ p) * n))
              in |- *.
      leibniz -> (multiplication.left.positive.distributivity.over.addition p m n)
              in |- *.
      quod idem est.
    }
    ipso facto.
  - simpl in |- *.
    leibniz (addition.left.identity 0) in |- *.
    quod idem est.
  - ipso (multiplication.left.positive.distributivity.over.addition p m n).
Qed.

End over. (* multiplication.left.distributivity.over *)

End distributivity. (* multiplication.left.distributivity *)

Module order. (* multiplication.left.order *)

Module strict. (* multiplication.left.order.strict *)

(* A positive [k] is [+ p], and [+ p] times the gap [d] is the gap [p * d]. *)
(* multiplication.left.order.strict.monotonicity *)
Theorem monotonicity
  : forall (k : Integer) (m : Integer) (n : Integer), 0 < k -> m < n -> k * m < k * n.
Proof.
  intros k m n hk h.
  simpl ( _ < _ ) in &hk.
  match &hk with | p positive end.
  leibniz <- &positive in |- *.
  simpl ( _ < _ ) in &h.
  match &h with | d e end.
  simpl ( _ < _ ) in |- *.
  exists (&p * &d)%n.
  lemma facto : ((+ &p) * &m) + ((+ &p) * (+ &d)) = (+ &p) * &n.
  {
    leibniz <- (multiplication.left.distributivity.over.addition (+ &p) &m (+ &d)) in |- *.
    leibniz &e in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* [negate k] is positive, and [negate k * m] is [negate (k * m)]. *)
(* multiplication.left.order.strict.reversal *)
Theorem reversal
  : forall (k : Integer) (m : Integer) (n : Integer), k < 0 -> m < n -> k * n < k * m.
Proof.
  intros k m n hk h.
  lemma positive : 0 < negate k.
  {
    ipso (modus aequans (order.negation.strict.reversal &k 0), &hk).
  }
  let proof s := multiplication.left.order.strict.monotonicity (negate &k) &m &n &positive &h.
  leibniz (multiplication.left.negation &k &m), (multiplication.left.negation &k &n) in &s.
  ipso (modus aequans (order.negation.strict.reversal (&k * &n) (&k * &m)), &s).
Qed.

End strict. (* multiplication.left.order.strict *)

(* multiplication.left.order.monotonicity *)
Theorem monotonicity
  : forall (k : Integer) (m : Integer) (n : Integer), 0 <= k -> m <= n -> k * m <= k * n.
Proof.
  intros k m n hk h.
  match &hk with | zero | positive end.
  - leibniz <- &zero in |- *.
    leibniz (multiplication.left.annihilation &m), (multiplication.left.annihilation &n) in |- *.
    ipso (disjoin (refl 0), _).
  - match &h with | e | smaller end.
    + leibniz &e in |- *.
      ipso (disjoin (refl (&k * &n)), _).
    + ipso (disjoin _,
              (multiplication.left.order.strict.monotonicity &k &m &n &positive &smaller)).
Qed.

End order. (* multiplication.left.order *)

End left. (* multiplication.left *)

Module right. (* multiplication.right *)

(* multiplication.right.identity *)
Theorem identity : forall (n : Integer), n * (+ Nat.One) = n.
Proof.
  intros n.
  leibniz (multiplication.commutativity n (+ Nat.One)) in |- *.
  ipso (multiplication.left.identity n).
Qed.

(* multiplication.right.annihilation *)
Theorem annihilation : forall (n : Integer), n * 0 = 0.
Proof.
  intros n.
  leibniz (multiplication.commutativity n 0) in |- *.
  ipso (multiplication.left.annihilation n).
Qed.

(* multiplication.right.negation *)
Theorem negation
  : forall (m : Integer) (n : Integer), m * negate n = negate (m * n).
Proof.
  intros m n.
  leibniz (multiplication.commutativity m (negate n)) in |- *.
  leibniz (multiplication.left.negation n m) in |- *.
  leibniz (multiplication.commutativity n m) in |- *.
  quod idem est.
Qed.

Module distributivity. (* multiplication.right.distributivity *)

Module over. (* multiplication.right.distributivity.over *)

(* multiplication.right.distributivity.over.addition *)
Theorem addition
  : forall (l : Integer) (m : Integer) (n : Integer),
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

End right. (* multiplication.right *)

(* multiplication.identity *)
Theorem identity
  : forall (n : Integer), ((+ Nat.One) * n = n) /\ (n * (+ Nat.One) = n).
Proof.
  intros n.
  divide et impera.
  - ipso (multiplication.left.identity  n).
  - ipso (multiplication.right.identity n).
Qed.

(* multiplication.annihilation *)
Theorem annihilation
  : forall (n : Integer), (0 * n = 0) /\ (n * 0 = 0).
Proof.
  intro n.
  divide et impera.
  - ipso (multiplication.left.annihilation &n).
  - ipso (multiplication.right.annihilation &n).
Qed.

Module distributivity. (* multiplication.distributivity *)

Module over. (* multiplication.distributivity.over *)

(* multiplication.distributivity.over.addition *)
Theorem addition
  : forall (x : Integer) (y : Integer) (z : Integer),
      (x * (y + z) = (x * y) + (x * z))
    /\ ((y + z) * x = (y * x) + (z * x)).
Proof.
  intros x y z.
  divide et impera.
  - ipso (multiplication.left.distributivity.over.addition  x y z).
  - ipso (multiplication.right.distributivity.over.addition x y z).
Qed.

End over. (* multiplication.distributivity.over *)

End distributivity. (* multiplication.distributivity *)

(* multiplication.interchange *)
Theorem interchange
  : forall (a : Integer) (b : Integer) (c : Integer) (d : Integer),
      (a * b) * (c * d) = (a * c) * (b * d).
Proof.
  intros a b c d.
  leibniz (multiplication.associativity a b (c * d)) in |- *.
  let proof inner := symm (multiplication.associativity b c d).
  leibniz inner in |- *.
  leibniz (multiplication.commutativity b c) in |- *.
  leibniz (multiplication.associativity c b d) in |- *.
  let proof outer := symm (multiplication.associativity a c (b * d)).
  leibniz outer in |- *.
  quod idem est.
Qed.

(* multiplication.cancellation *)
Theorem cancellation
  : forall (k : Integer) (m : Integer) (n : Integer),
      ~ (k = 0) -> k * m = k * n -> m = n.
Proof.
  intros k m n nonzero e.
  match k with | p | | p end.
  - match m with | a | | a end; match n with | b | | b end; simpl in e.
    + match (Nat.multiplication.cancellativity p a b) with | cancel _ end.
      leibniz (cancel (magnitude.positive.injectivity e)) in |- *.
      quod idem est.
    + ex e quodlibet.
    + ex e quodlibet.
    + ex e quodlibet.
    + quod idem est.
    + ex e quodlibet.
    + ex e quodlibet.
    + ex e quodlibet.
    + match (Nat.multiplication.cancellativity p a b) with | cancel _ end.
      leibniz (cancel (magnitude.negative.injectivity e)) in |- *.
      quod idem est.
  - simpl (~ _) in nonzero.
    modus ponens nonzero, (refl 0) |- f.
    ex f quodlibet.
  - match m with | a | | a end; match n with | b | | b end; simpl in e.
    + match (Nat.multiplication.cancellativity p a b) with | cancel _ end.
      leibniz (cancel (magnitude.negative.injectivity e)) in |- *.
      quod idem est.
    + ex e quodlibet.
    + ex e quodlibet.
    + ex e quodlibet.
    + quod idem est.
    + ex e quodlibet.
    + ex e quodlibet.
    + ex e quodlibet.
    + match (Nat.multiplication.cancellativity p a b) with | cancel _ end.
      leibniz (cancel (magnitude.positive.injectivity e)) in |- *.
      quod idem est.
Qed.

(* multiplication.magnitude *)
Theorem magnitude
  : forall (m : Integer) (n : Integer),
      abs (m * n) = (abs m * abs n)%n0.
Proof.
  intros m n.
  match m with | m' | | m' end; match n with | n' | | n' end; simpl in |- *; quod idem est.
Qed.

Module positive. (* multiplication.positive *)

(* multiplication.positive.homomorphism *)
Theorem homomorphism
  : forall (m : Nat) (n : Nat),
      (+ m) * (+ n) = + (m * n)%n.
Proof.
  intros m n.
  simpl mul in |- *.
  quod idem est.
Qed.

End positive. (* multiplication.positive *)

Module sign. (* multiplication.sign *)

(* Each sign law multiplies an inequality by the first factor and rewrites
 * [x * 0] to [0].
 *)
(* multiplication.sign.positivity *)
Theorem positivity : forall (x : Integer) (y : Integer), 0 < x -> 0 < y -> 0 < x * y.
Proof.
  intros x y hx hy.
  let proof s := multiplication.left.order.strict.monotonicity &x 0 &y &hx &hy.
  leibniz (multiplication.right.annihilation &x) in &s.
  ipso &s.
Qed.

Module negation. (* multiplication.sign.negation *)

(* multiplication.sign.negation.positivity *)
Theorem positivity : forall (x : Integer) (y : Integer), x < 0 -> y < 0 -> 0 < x * y.
Proof.
  intros x y hx hy.
  let proof s := multiplication.left.order.strict.reversal &x &y 0 &hx &hy.
  leibniz (multiplication.right.annihilation &x) in &s.
  ipso &s.
Qed.

End negation. (* multiplication.sign.negation *)

Module left. (* multiplication.sign.left *)

(* multiplication.sign.left.negativity *)
Theorem negativity : forall (x : Integer) (y : Integer), x < 0 -> 0 < y -> x * y < 0.
Proof.
  intros x y hx hy.
  let proof s := multiplication.left.order.strict.reversal &x 0 &y &hx &hy.
  leibniz (multiplication.right.annihilation &x) in &s.
  ipso &s.
Qed.

End left. (* multiplication.sign.left *)

Module right. (* multiplication.sign.right *)

(* multiplication.sign.right.negativity *)
Theorem negativity : forall (x : Integer) (y : Integer), 0 < x -> y < 0 -> x * y < 0.
Proof.
  intros x y hx hy.
  let proof s := multiplication.left.order.strict.monotonicity &x &y 0 &hx &hy.
  leibniz (multiplication.right.annihilation &x) in &s.
  ipso &s.
Qed.

End right. (* multiplication.sign.right *)

End sign. (* multiplication.sign *)

End multiplication. (* multiplication *)

Module comparison. (* comparison *)

(* comparison.antisymmetry *)
Theorem antisymmetry
  : forall (m : Integer) (n : Integer), compare m n = Comparison.transpose (compare n m).
Proof.
  intros m n.
  match m with | m' | | m' end; match n with | n' | | n' end.
  - simpl in |- *.
    ipso (Nat.comparison.antisymmetry n' m').
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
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
  : forall (m : Integer) (n : Integer), compare m n = Comparison.Less <-> m < n.
Proof.
  intros m n.
  simpl ( _ < _ ) in |- *.
  simpl add in |- *.
  match m with | m' | | m' end; match n with | n' | | n' end; divide et impera; simpl in |- *.
  - intro c.
    let proof lt := Nat.comparison.strict.forward.specification c.
    simpl ( _ < _ )%n in lt.
    match &lt with | k e end.
    exists k.
    leibniz (Nat.addition.commutativity n' k) in e.
    ipso (modus aequans (difference.nat.negative.specification k m' n'), e).
  - intro h.
    match h with | k e end.
    modus aequans (difference.nat.negative.specification k m' n'), e |- e'.
    lemma smaller : (&n' < &m')%n.
    {
      simpl ( _ < _ )%n in |- *.
      exists k.
      leibniz (Nat.addition.commutativity n' k) in |- *.
      ipso e'.
    }
    ipso (@Nat.comparison.strict.backward.specification n' m' &smaller).
  - intro c.
    exists m'.
    ipso (difference.nat.reflexivity m').
  - intro h.
    quod idem est.
  - intro c.
    exists (n' + m')%n.
    ipso (difference.nat.left.inversion.addition n' m').
  - intro h.
    quod idem est.
  - intro c.
    ex c quodlibet.
  - intro h.
    match h with | k e end.
    ex e quodlibet.
  - intro c.
    ex c quodlibet.
  - intro h.
    match h with | k e end.
    ex e quodlibet.
  - intro c.
    exists n'.
    quod idem est.
  - intro h.
    quod idem est.
  - intro c.
    ex c quodlibet.
  - intro h.
    match h with | k e end.
    ex e quodlibet.
  - intro c.
    ex c quodlibet.
  - intro h.
    match h with | k e end.
    ex e quodlibet.
  - intro c.
    let proof lt := Nat.comparison.strict.forward.specification c.
    simpl ( _ < _ )%n in lt.
    match &lt with | k e end.
    exists k.
    leibniz e in |- *.
    quod idem est.
  - intro h.
    match h with | k e end.
    let proof e' := magnitude.positive.injectivity e.
    lemma smaller : (&m' < &n')%n.
    {
      simpl ( _ < _ )%n in |- *.
      exists k.
      ipso e'.
    }
    ipso (@Nat.comparison.strict.backward.specification m' n' &smaller).
Qed.

End strict. (* comparison.strict *)

Module equality. (* comparison.equality *)

(* comparison.equality.specification *)
Lemma specification
  : forall (m : Integer) (n : Integer), compare m n = Comparison.Equal <-> m = n.
Proof.
  intros m n.
  match m with | m' | | m' end; match n with | n' | | n' end; divide et impera; simpl in |- *.
  - intro c.
    let proof e := Nat.comparison.equality.forward.specification c.
    leibniz e in |- *.
    quod idem est.
  - intro e.
    let proof e' := magnitude.negative.injectivity e.
    leibniz e' in |- *.
    ipso (Ordered.comparison.reflexivity n').
  - intro c.
    ex c quodlibet.
  - intro e.
    ex e quodlibet.
  - intro c.
    ex c quodlibet.
  - intro e.
    ex e quodlibet.
  - intro c.
    ex c quodlibet.
  - intro e.
    ex e quodlibet.
  - intro c.
    quod idem est.
  - intro e.
    quod idem est.
  - intro c.
    ex c quodlibet.
  - intro e.
    ex e quodlibet.
  - intro c.
    ex c quodlibet.
  - intro e.
    ex e quodlibet.
  - intro c.
    ex c quodlibet.
  - intro e.
    ex e quodlibet.
  - intro c.
    let proof e := Nat.comparison.equality.forward.specification c.
    leibniz e in |- *.
    quod idem est.
  - intro e.
    let proof e' := magnitude.positive.injectivity e.
    leibniz e' in |- *.
    ipso (Ordered.comparison.reflexivity n').
Qed.

End equality. (* comparison.equality *)

(* comparison.specification *)
Theorem specification
  : forall (m : Integer) (n : Integer),
      (compare m n = Comparison.Less <-> m < n) /\ (compare m n = Comparison.Equal <-> m = n).
Proof.
  intros m n.
  divide et impera.
  - ipso (comparison.strict.specification m n).
  - ipso (comparison.equality.specification m n).
Qed.

(* Adding [z] on the left keeps each of the three answers: [<] by
 * [addition.order.strict.monotonicity], [=] by rewriting, [>] by the first
 * read backwards.
 *)
(* comparison.translation *)
Theorem translation
  : forall (z : Integer) (x : Integer) (y : Integer), compare (z + x) (z + y) = compare x y.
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

(* Negation reverses each of the three answers, by
 * [order.negation.strict.reversal].
 *)
(* comparison.negation *)
Theorem negation : forall (x : Integer) (y : Integer), compare (negate x) (negate y) = compare y x.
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

End comparison. (* comparison *)

Module minimum. (* minimum *)

Module left. (* minimum.left *)

Module distributivity. (* minimum.left.distributivity *)

(* Both sides choose by [compare x y], once [comparison.translation] takes
 * [z] out of the right side's comparison.
 *)
(* minimum.left.distributivity.addition *)
Theorem addition
  : forall (z : Integer) (x : Integer) (y : Integer), z + min x y = min (z + x) (z + y).
Proof.
  intros z x y.
  simpl Ordered.min in |- *.
  leibniz (comparison.translation &z &x &y) in |- *.
  match (compare &x &y) with | | | end; quod idem est.
Qed.

End distributivity. (* minimum.left.distributivity *)

End left. (* minimum.left *)

(* [negate] reverses [compare], so the smaller of two values turns into the
 * greater of their negations.
 *)
(* minimum.duality *)
Theorem duality : forall (x : Integer) (y : Integer), negate (min x y) = max (negate x) (negate y).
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

End minimum. (* minimum *)

Module maximum. (* maximum *)

Module left. (* maximum.left *)

Module distributivity. (* maximum.left.distributivity *)

(* maximum.left.distributivity.addition *)
Theorem addition
  : forall (z : Integer) (x : Integer) (y : Integer), z + max x y = max (z + x) (z + y).
Proof.
  intros z x y.
  simpl Ordered.max in |- *.
  leibniz (comparison.translation &z &x &y) in |- *.
  match (compare &x &y) with | | | end; quod idem est.
Qed.

End distributivity. (* maximum.left.distributivity *)

End left. (* maximum.left *)

End maximum. (* maximum *)

Module division. (* division *)

(* division.magnitude *)
Theorem magnitude
  : forall (x : Integer) (d : Nat),
      abs (x /. d) = (abs x /. d)%n0.
Proof.
  intros x d.
  match x with | p | | p end.
  - simpl divide, abs in |- *.
    match (p /. d)%n0 with | | k end;
      simpl convert.from.nat0, negate in |- *; quod idem est.
  - simpl divide, abs in |- *.
    simpl Nat0.divide, Nat0.div in |- *.
    simpl in |- *.
    quod idem est.
  - simpl divide, abs in |- *.
    match (p /. d)%n0 with | | k end;
      simpl convert.from.nat0 in |- *; quod idem est.
Qed.

(* division.exactness *)
Theorem exactness
  : forall (x : Integer) (d : Nat),
      Nat0.Divides d (abs x)
      -> (x /. d) * (+ d) = x.
Proof.
  intros x d h.
  match x with | x' | | x' end.
  - simpl divide in |- *.
    let proof e := Nat0.division.exactness
                  x' d h.
    match (x' /. d)%n0 with | | m end.
    + simpl in e.
      ex e quodlibet.
    + simpl in |- *.
      leibniz (Nat0.positive.injectivity e) in |- *.
      quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl divide in |- *.
    let proof e := Nat0.division.exactness
                  x' d h.
    match (x' /. d)%n0 with | | m end.
    + simpl in e.
      ex e quodlibet.
    + simpl in |- *.
      leibniz (Nat0.positive.injectivity e) in |- *.
      quod idem est.
Qed.

(* division.exhaustiveness *)
Theorem exhaustiveness
  : forall (x : Integer) (d : Nat),
      Nat0.gcd.nat
        (abs (x /. (Nat0.gcd.nat (abs x) d)))
        (Nat0.divide.nat.exact
          d (Nat0.gcd.nat (abs x) d)
          (Nat0.gcd.nat.right.divisibility (abs x) d))
      = Nat.One.
Proof.
  intros x d.
  leibniz (division.magnitude x (Nat0.gcd.nat (abs x) d)) in |- *.
  ipso (Nat0.gcd.nat.exhaustiveness (abs x) d).
Qed.

(* division.invariance *)
Theorem invariance
  : forall (x : Integer) (d : Nat) (k : Nat),
      ((+ k) * x) /. (k * d)%n = x /. d.
Proof.
  intros x d k.
  match x with | p | | p end.
  - lemma facto : (- (&k * &p)%n) /. (&k * &d)%n = (- &p) /. &d.
    {
      simpl divide in |- *.
      let proof h := Nat0.division.invariance
                    p d k.
      let proof h
        : ((k * p)%n /. (k * d)%n)%n0
          = (p /. d)%n0
        := &h.
      leibniz h in |- *.
      quod idem est.
    }
    ipso facto.
  - simpl in |- *.
    quod idem est.
  - lemma facto : (+ (&k * &p)%n) /. (&k * &d)%n = (+ &p) /. &d.
    {
      simpl divide in |- *.
      let proof h := Nat0.division.invariance
                    p d k.
      let proof h
        : ((k * p)%n /. (k * d)%n)%n0
          = (p /. d)%n0
        := &h.
      leibniz h in |- *.
      quod idem est.
    }
    ipso facto.
Qed.

End division. (* division *)

Module divisibility. (* divisibility *)

(* divisibility.reflexivity *)
Theorem reflexivity : forall (n : Integer), Divides n n.
Proof.
  intros n.
  simpl Divides in |- *.
  exists (+ Nat.One).
  ipso (multiplication.right.identity n).
Qed.

(* divisibility.transitivity *)
Theorem transitivity
  : forall {l : Integer} {m : Integer} {n : Integer},
      Divides l m -> Divides m n -> Divides l n.
Proof.
  intros l m n h1 h2.
  simpl Divides in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  simpl Divides in |- *.
  exists (k1 * k2).
  leibniz <- (multiplication.associativity l k1 k2)
          in |- *.
  leibniz -> e1
          in |- *.
  ipso e2.
Qed.

Module addition. (* divisibility.addition *)

(* divisibility.addition.closure *)
Theorem closure
  : forall {d : Integer} {m : Integer} {n : Integer},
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

End addition. (* divisibility.addition *)

Module multiplication. (* divisibility.multiplication *)

(* divisibility.multiplication.closure *)
Theorem closure
  : forall (d : Integer) (m : Integer) (n : Integer), Divides d m -> Divides d (m * n).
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

(* divisibility.magnitude *)
Theorem magnitude
  : forall (d : Integer) (n : Integer), Divides d n <-> Nat0.Divides (abs d) (abs n).
Proof.
  intros d n.
  divide et impera.
  - intro h.
    simpl Divides in h.
    match h with | k hk end.
    simpl Nat0.Divides in |- *.
    exists (abs k).
    leibniz <- hk in |- *.
    ipso (multiplication.magnitude d k).
  - intro h.
    match d with | p | | p end.
    + let proof x : (n /. p) * (+ p) = n := division.exactness n p h.
      let proof flip : (- p) * (n /. p) = negate ((+ p) * (n /. p))
        := multiplication.left.negation (+ p) (n /. p).
      simpl Divides in |- *.
      exists (negate (n /. p)).
      leibniz (multiplication.right.negation (- p) (n /. p)) in |- *.
      leibniz flip in |- *.
      leibniz (negation.involution ((+ p) * (n /. p))) in |- *.
      leibniz (multiplication.commutativity (+ p) (n /. p)) in |- *.
      ipso x.
    + simpl Nat0.Divides in h.
      match h with | k hk end.
      match n with | q | | q end.
      * simpl in hk.
        ex hk quodlibet.
      * simpl Divides in |- *.
        exists 0.
        simpl in |- *.
        quod idem est.
      * simpl in hk.
        ex hk quodlibet.
    + let proof x : (n /. p) * (+ p) = n := division.exactness n p h.
      simpl Divides in |- *.
      exists (n /. p).
      leibniz (multiplication.commutativity (+ p) (n /. p)) in |- *.
      ipso x.
Qed.

(* divisibility.reflection *)
Theorem reflection
  : forall (d : Integer) (n : Integer), divides d n = true <-> Divides d n.
Proof.
  intros d n.
  simpl divides in |- *.
  ipso (Biconditional.transitivity
          (Nat0.divisibility.reflection (abs d) (abs n))
          (Biconditional.symmetry (divisibility.magnitude d n))).
Qed.

End divisibility. (* divisibility *)

Module parity. (* parity *)

(* parity.totality *)
Theorem totality : forall (n : Integer), Even n \/ Odd n.
Proof.
  intros n.
  match n with | p | | p end.
  - match p with | | p' by IH end per Nat.induction.
    + lemma side : Odd (- Nat.One).
      {
        simpl Odd in |- *.
        exists (- Nat.One).
        simpl add in |- *.
        simpl in |- *.
        quod idem est.
      }
      ipso (disjoin _, &side).
    + match IH with | ev | od end.
      * lemma side : Odd (- (Nat.Successor &p')).
        {
          simpl Even, Divides in ev.
          match ev with | k e end.
          simpl Odd in |- *.
          exists (k + (- Nat.One)).
          leibniz (multiplication.left.distributivity.over.addition (+ (Nat.Successor Nat.One)) k (- Nat.One))
            in |- *.
          lemma facto
            : (((+ (Nat.Successor Nat.One)) * &k) + (- (Nat.Successor Nat.One))) + (+ Nat.One)
              = (- (Nat.Successor &p')).
          {
            leibniz e in |- *.
            leibniz (addition.associativity (- p') (- (Nat.Successor Nat.One)) (+ Nat.One))
              in |- *.
            lemma facto : (- &p') + (- Nat.One) = (- (Nat.Successor &p')).
            {
              simpl add in |- *.
              simpl in |- *.
              leibniz (Nat.addition.commutativity p' Nat.One) in |- *.
              simpl in |- *.
              quod idem est.
            }
            ipso facto.
          }
          ipso facto.
        }
        ipso (disjoin _, &side).
      * lemma side : Even (- (Nat.Successor &p')).
        {
          simpl Odd in od.
          match od with | k e end.
          simpl Even, Divides in |- *.
          exists k.
          congru (fun (x : Integer) . x + (- Nat.One)), e |- e'.
          let proof e'
            : (((+ (Nat.Successor Nat.One)) * k) + (+ Nat.One)) + (- Nat.One) = (- p') + (- Nat.One)
            := e'.
          leibniz (addition.associativity ((+ (Nat.Successor Nat.One)) * k) (+ Nat.One) (- Nat.One))
            in e'.
          let proof e'
            : ((+ (Nat.Successor Nat.One)) * k) + 0 = (- p') + (- Nat.One)
            := &e'.
          leibniz (addition.right.identity ((+ (Nat.Successor Nat.One)) * k)) in e'.
          leibniz e' in |- *.
          simpl add in |- *.
          simpl in |- *.
          leibniz (Nat.addition.commutativity p' Nat.One) in |- *.
          simpl in |- *.
          quod idem est.
        }
        ipso (disjoin &side, _).
  - lemma side : Even 0.
    {
      simpl Even in |- *.
      simpl Divides in |- *.
      exists 0.
      simpl in |- *.
      quod idem est.
    }
    ipso (disjoin &side, _).
  - match p with | | p' by IH end per Nat.induction.
    + lemma side : Odd (+ Nat.One).
      {
        simpl Odd, add in |- *.
        exists 0.
        simpl in |- *.
        quod idem est.
      }
      ipso (disjoin _, &side).
    + match IH with | ev | od end.
      * lemma side : Odd (+ (Nat.Successor &p')).
        {
          simpl Even, Divides in ev.
          match ev with | k e end.
          simpl Odd in |- *.
          exists k.
          leibniz e in |- *.
          simpl add in |- *.
          simpl in |- *.
          leibniz (Nat.addition.commutativity p' Nat.One) in |- *.
          simpl in |- *.
          quod idem est.
        }
        ipso (disjoin _, &side).
      * lemma side : Even (+ (Nat.Successor &p')).
        {
          simpl Odd in od.
          match od with | k e end.
          simpl Even, Divides in |- *.
          exists (k + (+ Nat.One)).
          leibniz (multiplication.left.distributivity.over.addition
                    (+ (Nat.Successor Nat.One)) k (+ Nat.One)) in |- *.
          lemma facto
            : ((+ (Nat.Successor Nat.One)) * &k) + ((+ Nat.One) + (+ Nat.One))
              = (+ (Nat.Successor &p')).
          {
            leibniz <- (addition.associativity
                          ((+ (Nat.Successor Nat.One)) * k)
                          (+ Nat.One)
                          (+ Nat.One)) in |- *.
            leibniz e in |- *.
            simpl add in |- *.
            simpl in |- *.
            leibniz (Nat.addition.commutativity p' Nat.One) in |- *.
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
  : forall {m : Integer} {n : Integer}, Even m -> Even n -> Even (m + n).
Proof.
  intros m n h1 h2.
  simpl Even in h1.
  simpl Even in h2.
  simpl Even in |- *.
  ipso (divisibility.addition.closure h1 h2).
Qed.

End addition. (* parity.even.addition *)

(* parity.even.magnitude *)
Theorem magnitude : forall (n : Integer), Even n <-> Nat0.Even (abs n).
Proof.
  intros n.
  simpl Even, Nat0.Even in |- *.
  ipso (divisibility.magnitude (+ (Nat.Successor Nat.One)) n).
Qed.

(* parity.even.reflection *)
Theorem reflection : forall (n : Integer), test.even n = true <-> Even n.
Proof.
  intros n.
  simpl test.even in |- *.
  ipso (Biconditional.transitivity
          (Nat0.parity.even.reflection (abs n))
          (Biconditional.symmetry (parity.even.magnitude n))).
Qed.

End even. (* parity.even *)

(* parity.exclusion *)
Theorem exclusion : forall (n : Integer), ~ (Even n /\ Odd n).
Proof.
  intros n.
  simpl (~ _) in |- *.
  intro h.
  match h with | he ho end.
  simpl Even, Divides in he.
  match he with | k ek end.
  simpl Odd in ho.
  match ho with | j ej end.
  lemma unit : (+ (Nat.Successor Nat.One)) * (k + negate j) = (+ Nat.One).
  {
    leibniz (multiplication.left.distributivity.over.addition
               (+ (Nat.Successor Nat.One)) k (negate j)) in |- *.
    leibniz (multiplication.right.negation (+ (Nat.Successor Nat.One)) j) in |- *.
    leibniz ek in |- *.
    leibniz <- ej in |- *.
    leibniz (addition.commutativity ((+ (Nat.Successor Nat.One)) * j) (+ Nat.One)) in |- *.
    leibniz (addition.associativity
               (+ Nat.One)
               ((+ (Nat.Successor Nat.One)) * j)
               (negate ((+ (Nat.Successor Nat.One)) * j))) in |- *.
    match (addition.inverse ((+ (Nat.Successor Nat.One)) * j)) with | _ cancel end.
    leibniz cancel in |- *.
    match (addition.identity (+ Nat.One)) with | _ vanishing end.
    leibniz vanishing in |- *.
    quod idem est.
  }
  lemma m'
  : Nat0.mul (abs (+ (Nat.Successor Nat.One))) (abs (add k (negate j))) = abs (+ Nat.One).
  {
    leibniz <- (multiplication.magnitude (+ (Nat.Successor Nat.One)) (k + negate j)) in |- *.
    leibniz &unit in |- *.
    quod idem est.
  }
  lemma ev : Nat0.Even (Nat0.Positive Nat.One).
  {
    simpl Nat0.Even, Nat0.Divides in |- *.
    exists (abs (add k (negate j))).
    ipso m'.
  }
  lemma od : Nat0.Odd (Nat0.Positive Nat.One).
  {
    simpl Nat0.Odd in |- *.
    exists Nat0.Zero.
    simpl in |- *.
    quod idem est.
  }
  ipso (Nat0.parity.exclusion (Nat0.Positive Nat.One) (conjoin &ev, &od)).
Qed.

Module odd. (* parity.odd *)

Module addition. (* parity.odd.addition *)

(* parity.odd.addition.evenness *)
Theorem evenness
  : forall {m : Integer} {n : Integer}, Odd m -> Odd n -> Even (m + n).
Proof.
  intros m n h1 h2.
  simpl Odd in h1, h2.
  match h1 with | k1 e1 end.
  match h2 with | k2 e2 end.
  simpl Even, Divides in |- *.
  exists ((k1 + k2) + (+ Nat.One)).
  symm in e1, e2.
  leibniz e1 in |- *.
  leibniz e2 in |- *.
  leibniz (multiplication.left.distributivity.over.addition
            (+ (Nat.Successor Nat.One)) (k1 + k2) (+ Nat.One)) in |- *.
  leibniz (multiplication.left.distributivity.over.addition
            (+ (Nat.Successor Nat.One)) k1 k2) in |- *.
  lemma facto
    : (((+ (Nat.Successor Nat.One)) * &k1) + ((+ (Nat.Successor Nat.One)) * &k2))
        + ((+ Nat.One) + (+ Nat.One))
      = (((+ (Nat.Successor Nat.One)) * &k1) + (+ Nat.One))
        + (((+ (Nat.Successor Nat.One)) * &k2) + (+ Nat.One)).
  {
    leibniz (addition.interchange
              ((+ (Nat.Successor Nat.One)) * k1) (+ Nat.One)
              ((+ (Nat.Successor Nat.One)) * k2) (+ Nat.One)) in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

End addition. (* parity.odd.addition *)

(* Each side excludes the other's even case, so totality on the far side
 * decides it.
 *)
(* parity.odd.magnitude *)
Theorem magnitude : forall (n : Integer), Odd n <-> Nat0.Odd (abs n).
Proof.
  intros n.
  divide et impera.
  - intro h.
    match (Nat0.parity.totality (abs n)) with | ev | od end.
    + match (parity.even.magnitude n) with | _ back end.
      ex (parity.exclusion n (conjoin (back ev), h)) quodlibet.
    + ipso od.
  - intro h.
    match (parity.totality n) with | ev | od end.
    + match (parity.even.magnitude n) with | forth _ end.
      ex (Nat0.parity.exclusion (abs n) (conjoin (forth ev), h)) quodlibet.
    + ipso od.
Qed.

(* parity.odd.reflection *)
Theorem reflection : forall (n : Integer), test.odd n = true <-> Odd n.
Proof.
  intros n.
  simpl test.odd in |- *.
  ipso (Biconditional.transitivity
          (Nat0.parity.odd.reflection (abs n))
          (Biconditional.symmetry (parity.odd.magnitude n))).
Qed.

End odd. (* parity.odd *)

End parity. (* parity *)

Module coprimality. (* coprimality *)

(* coprimality.reflection *)
Theorem reflection
  : forall (a : Integer) (b : Integer), coprime a b = true <-> Coprime a b.
Proof.
  intros a b.
  simpl coprime, Coprime in |- *.
  ipso (Nat0.coprimality.reflection (abs a) (abs b)).
Qed.

End coprimality. (* coprimality *)

Module narrowing. (* narrowing *)

Module nat0. (* narrowing.nat0 *)

(* narrowing.nat0.retraction *)
Theorem retraction
  : forall (n : Nat0), convert.into.nat0 (convert.from.nat0 n) = Some n.
Proof.
  intro n.
  match n with | Zero | Positive p end.
  - simpl convert.from.nat0, convert.into.nat0 in |- *.
    quod idem est.
  - simpl convert.from.nat0, convert.into.nat0 in |- *.
    quod idem est.
Qed.

(* narrowing.nat0.specification *)
Theorem specification
  : forall (x : Integer) (n : Nat0),
      convert.into.nat0 x = Some n <-> x = convert.from.nat0 n.
Proof.
  intros x n.
  divide et impera.
  - intro e.
    match x with | Negative p | Zero | Positive p end.
    + simpl convert.into.nat0 in e.
      ex e quodlibet.
    + simpl convert.into.nat0 in e.
      let proof f := Option.some.injectivity e.
      leibniz <- f in |- *.
      simpl convert.from.nat0 in |- *.
      quod idem est.
    + simpl convert.into.nat0 in e.
      let proof f := Option.some.injectivity e.
      leibniz <- f in |- *.
      simpl convert.from.nat0 in |- *.
      quod idem est.
  - intro e.
    leibniz e in |- *.
    ipso (narrowing.nat0.retraction n).
Qed.

(* narrowing.nat0.failure *)
Theorem failure
  : forall (x : Integer), convert.into.nat0 x = None <-> x < 0.
Proof.
  intro x.
  divide et impera.
  - intro e.
    match x with | Negative p | Zero | Positive p end.
    + simpl ( _ < _ ) in |- *.
      exists p.
      ipso (addition.left.inverse (+ p)).
    + simpl convert.into.nat0 in e.
      ex e quodlibet.
    + simpl convert.into.nat0 in e.
      ex e quodlibet.
  - intro h.
    match x with | Negative p | Zero | Positive p end.
    + simpl convert.into.nat0 in |- *.
      quod idem est.
    + ex (order.strict.irreflexivity 0 h) quodlibet.
    + lemma above : 0 < + p.
      {
        simpl ( _ < _ ) in |- *.
        exists p.
        ipso (addition.left.identity (+ p)).
      }
      ex (order.strict.irreflexivity 0 (order.strict.transitivity above h)) quodlibet.
Qed.

End nat0. (* narrowing.nat0 *)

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
  : forall (x : Integer) (p : Nat), convert.into.nat x = Some p <-> x = + p.
Proof.
  intros x p.
  divide et impera.
  - intro e.
    match x with | Negative q | Zero | Positive q end.
    + simpl convert.into.nat in e.
      ex e quodlibet.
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
  : forall (x : Integer), convert.into.nat x = None <-> x <= 0.
Proof.
  intro x.
  divide et impera.
  - intro e.
    simpl ( _ <= _ ) in |- *.
    match x with | Negative p | Zero | Positive p end.
    + lemma below : - p < 0.
      {
        simpl ( _ < _ ) in |- *.
        exists p.
        ipso (addition.left.inverse (+ p)).
      }
      ipso (disjoin _, below).
    + ipso (disjoin (refl 0), _).
    + simpl convert.into.nat in e.
      ex e quodlibet.
  - intro h.
    simpl ( _ <= _ ) in h.
    match h with | e | lt end.
    + leibniz e in |- *.
      simpl convert.into.nat in |- *.
      quod idem est.
    + match x with | Negative p | Zero | Positive p end.
      * simpl convert.into.nat in |- *.
        quod idem est.
      * simpl convert.into.nat in |- *.
        quod idem est.
      * lemma above : 0 < + p.
        {
          simpl ( _ < _ ) in |- *.
          exists p.
          ipso (addition.left.identity (+ p)).
        }
        ex (order.strict.irreflexivity 0 (order.strict.transitivity above &lt)) quodlibet.
Qed.

End nat. (* narrowing.nat *)

End narrowing. (* narrowing *)

End Integer. (* Integer *)

Abbreviation Integer := Integer.T.

Export (notations) Integer.

(* What makes the minus of a negative literal parse, as for [Bin.Signed]:
 * [Literal.Signed] lets [convert.from.numeral] receive a sign but puts none
 * in the grammar.
 *)
Notation "- x" := (Integer.negate x)
  (at level 35, right associativity, only parsing)
  : jw_integer_scope.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [3%z], [(-3)%z] or [0x1F%z], and a closed one prints in decimal.
 * One of 5000 or more stays the call [Integer.convert.from.numeral] on its
 * digits, until something computes it.
 *)
Number Notation Integer.T Integer.convert.from.numeral Integer.convert.into.numeral (abstract after 5000)
  : jw_integer_scope.

Bind Scope jw_integer_scope with Integer.T.

Coercion Integer.Positive : Nat >-> Integer.
Coercion Integer.convert.from.nat0 : Nat0 >-> Integer.
Add Printing Coercion Integer.Positive.
Add Printing Coercion Integer.convert.from.nat0.

Instance Integer_magnitude_well_founded
  : WF (Induced (<)%n0 Integer.abs) :=
  WF.induced.preservation (<)%n0 Integer.abs
    Nat0_less_than_well_founded.

Instance Integer_ordered
  : Ordered Integer.compare (<)%z :=
  {| Ordered.transitivity  := @Integer.order.strict.transitivity
   ; Ordered.specification := Integer.comparison.specification
   ; Ordered.antisymmetry  := Integer.comparison.antisymmetry |}.

Instance Integer_add_monoid : Monoid Integer.add Integer.Zero :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Integer.addition.associativity |}
   ; Monoid.identity := Integer.addition.identity |}.

Instance Integer_add_commutative : Commutative Integer.add :=
  {| Commutative.commutativity := Integer.addition.commutativity |}.

Instance Integer_mul_monoid : Monoid Integer.mul Nat.One :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Integer.multiplication.associativity |}
   ; Monoid.identity := Integer.multiplication.identity |}.

Instance Integer_mul_commutative : Commutative Integer.mul :=
  {| Commutative.commutativity := Integer.multiplication.commutativity |}.

Instance Integer_add_group
  : Group Integer.add Integer.Zero Integer.negate :=
  {| Group.monoid  := Integer_add_monoid
   ; Group.inverse := Integer.addition.inverse |}.

Instance Integer_add_abelian_group
  : Group.Abelian Integer.add Integer.Zero Integer.negate :=
  {| Group.Abelian.group       := Integer_add_group
   ; Group.Abelian.commutative := Integer_add_commutative |}.

Instance Integer_ring
  : Ring Integer.add Integer.Zero Integer.negate Integer.mul
      Nat.One :=
  {| Ring.abelian_group  := Integer_add_abelian_group
   ; Ring.monoid         := Integer_mul_monoid
   ; Ring.distributivity := Integer.multiplication.distributivity.over.addition |}.
