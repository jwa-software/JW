(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.Commutative.
From JW Require Import Algebra.Group.
From JW Require Import Algebra.Idempotent.
From JW Require Import Algebra.Monoid.
From JW Require Import Algebra.Ring.
From JW Require Import Algebra.Semi.Group.
From JW Require Import Core.All.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Former.Product.
From JW Require Import Types.Literal.Literal.
From JW Require Import Types.Number.Nat.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Typeclass.Comparable.

Local Unset Elimination Schemes.

(* A bit is a binary digit, a datum, where a [Bool] is a truth value; the two
 * are separate types so that neither stands where the other is meant, and
 * [convert.from.bool] and [convert.into.bool] cross between them.
 *)

Module Bit. (* Bit *)

(* [Zero] first, by value; an [if] would therefore take [Zero] as its [then]
 * branch, so a branch on a bit goes through [convert.into.bool].
 *)
Inductive T : Type :=
  | Zero : T
  | One  : T.

Abbreviation Bit := T.

(* flip *)
(* [Bit -> Bit] *)
Definition flip := fun (b : Bit) .
  match b with
  | Zero => One
  | One  => Zero
  end.

Notation "~. b" := (flip b) (only parsing)
  : jw_bit_scope.

(* and *)
(* [Bit -> Bit -> Bit] *)
Definition and := fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => Zero
  | One  => b2
  end.

Notation "b1 &. b2" := (and b1 b2) (only parsing)
  : jw_bit_scope.

(* or *)
(* [Bit -> Bit -> Bit] *)
Definition or := fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => b2
  | One  => One
  end.

Notation "b1 |. b2" := (or b1 b2) (only parsing)
  : jw_bit_scope.

(* xor *)
(* [Bit -> Bit -> Bit] *)
Definition xor := fun (b1 : Bit) (b2 : Bit) .
  match b1 with
  | Zero => b2
  | One  => flip b2
  end.

Notation "b1 ^. b2" := (xor b1 b2) (only parsing)
  : jw_bit_scope.

Module convert. (* convert *)

Module into. (* convert.into *)

(* convert.into.bool *)
(* [Bit -> Bool] *)
Definition bool := fun (b : Bit) .
  match b with
  | Zero => false
  | One  => true
  end.

(* convert.into.nat0 *)
(* [Bit -> Nat0] *)
Definition nat0 := fun (b : Bit) .
  match b with
  | Zero => 0%n0
  | One  => 1%n0
  end.

Module nat0. (* convert.into.nat0 *)

(* convert.into.nat0.fast *)
(* [Bit -> Nat0.Fast] *)
Definition fast := fun (b : Bit) .
  match b with
  | Zero => 0%nat0_fast
  | One  => 1%nat0_fast
  end.

End nat0. (* convert.into.nat0 *)

(* convert.into.numeral *)
(* [Bit -> Literal.Unsigned] *)
Definition numeral := fun (b : Bit) .
  match b with
  | Zero => Literal.Unsigned.DEC (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End)
  | One  => Literal.Unsigned.DEC (Literal.DEC.Unsigned.One Literal.DEC.Unsigned.End)
  end.

End into. (* convert.into *)

Module from. (* convert.from *)

(* convert.from.bool *)
(* [Bool -> Bit] *)
Definition bool := fun (b : Bool) .
  match b with
  | true  => One
  | false => Zero
  end.

(* The literals [0] and [1], one decimal digit each; any other is refused. *)
(* convert.from.numeral *)
(* [Literal.Unsigned -> Option Bit] *)
Definition numeral := fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End) =>
      Some Zero
  | Literal.Unsigned.DEC (Literal.DEC.Unsigned.One Literal.DEC.Unsigned.End) =>
      Some One
  | _ => None
  end.

End from. (* convert.from *)

End convert. (* convert *)

Module add. (* add *)

Module with'. (* add.with' *)

(* The carry out and the sum of [carried + a + b], the carry first on both
 * sides.
 *)
(* add.with'.carry *)
(* [Bit -> Bit -> Bit -> Product Bit Bit] *)
Definition carry := fun (carried : Bit) (a : Bit) (b : Bit) .
  (or (and a b) (and carried (xor a b)), xor (xor a b) carried)%prod.

End with'. (* add.with' *)

End add. (* add *)

Module sub. (* sub *)

Module with'. (* sub.with' *)

(* The borrow out and the difference of [a - b - borrowed], the borrow first
 * on both sides, as for [add.with'.carry].
 *)
(* sub.with'.borrow *)
(* [Bit -> Bit -> Bit -> Product Bit Bit] *)
Definition borrow := fun (borrowed : Bit) (a : Bit) (b : Bit) .
  (or (and (flip a) b) (and borrowed (flip (xor a b))), xor (xor a b) borrowed)%prod.

End with'. (* sub.with' *)

End sub. (* sub *)

(* equal_to *)
(* [Bit -> Bit -> Bool] *)
Definition equal_to := fun (b1 : Bit) (b2 : Bit) .
  match b1, b2 with
  | Zero, Zero => true
  | One,  One  => true
  | _,    _    => false
  end.

Local Open Scope jw_bit_scope.

Module distinctness. (* distinctness *)

(* distinctness.forward *)
Theorem forward : ~ (Zero = One).
Proof.
  simpl (~ _) in |- *.
  intro e.
  ex e quodlibet.
Qed.

(* distinctness.backward *)
Theorem backward : ~ (One = Zero).
Proof.
  simpl (~ _) in |- *.
  intro e.
  ex e quodlibet.
Qed.

End distinctness. (* distinctness *)

(* distinctness *)
Theorem distinctness : ~ (Zero = One) /\ ~ (One = Zero).
Proof.
  divide et impera.
  - ipso distinctness.forward.
  - ipso distinctness.backward.
Qed.

Module flipping. (* flipping *)

(* flipping.involution *)
Theorem involution : forall (b : Bit), ~. ~. b = b.
Proof.
  intros b.
  match b with | Zero | One end; simpl in |- *; quod idem est.
Qed.

End flipping. (* flipping *)

Module conjunction. (* conjunction *)

(* conjunction.associativity *)
Theorem associativity
  : forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      (b1 &. b2) &. b3 = b1 &. (b2 &. b3).
Proof.
  intros b1 b2 b3.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    match b3 with | Zero | One end;
    simpl in |- *;
    quod idem est.
Qed.

(* conjunction.commutativity *)
Theorem commutativity
  : forall (b1 : Bit) (b2 : Bit), b1 &. b2 = b2 &. b1.
Proof.
  intros b1 b2.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    simpl in |- *;
    quod idem est.
Qed.

(* conjunction.identity *)
Theorem identity
  : forall (b : Bit), (One &. b = b) /\ (b &. One = b).
Proof.
  intros b.
  divide et impera.
  - simpl in |- *.
    quod idem est.
  - leibniz (conjunction.commutativity b One) in |- *.
    simpl in |- *.
    quod idem est.
Qed.

(* conjunction.idempotence *)
Theorem idempotence : forall (b : Bit), b &. b = b.
Proof.
  intros b.
  match b with | Zero | One end; simpl in |- *; quod idem est.
Qed.

Module left. (* conjunction.left *)

Module distributivity. (* conjunction.left.distributivity *)

Module over. (* conjunction.left.distributivity.over *)

(* conjunction.left.distributivity.over.sejunction *)
Theorem sejunction
  : forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      b1 &. (b2 ^. b3) = (b1 &. b2) ^. (b1 &. b3).
Proof.
  intros b1 b2 b3.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    match b3 with | Zero | One end;
    simpl in |- *;
    quod idem est.
Qed.

End over. (* conjunction.left.distributivity.over *)

End distributivity. (* conjunction.left.distributivity *)

End left. (* conjunction.left *)

Module right. (* conjunction.right *)

Module distributivity. (* conjunction.right.distributivity *)

Module over. (* conjunction.right.distributivity.over *)

(* conjunction.right.distributivity.over.sejunction *)
Theorem sejunction
  : forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      (b2 ^. b3) &. b1 = (b2 &. b1) ^. (b3 &. b1).
Proof.
  intros b1 b2 b3.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    match b3 with | Zero | One end;
    simpl in |- *;
    quod idem est.
Qed.

End over. (* conjunction.right.distributivity.over *)

End distributivity. (* conjunction.right.distributivity *)

End right. (* conjunction.right *)

Module distributivity. (* conjunction.distributivity *)

Module over. (* conjunction.distributivity.over *)

(* conjunction.distributivity.over.sejunction *)
Theorem sejunction
  : forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      (b1 &. (b2 ^. b3) = (b1 &. b2) ^. (b1 &. b3))
    /\ ((b2 ^. b3) &. b1 = (b2 &. b1) ^. (b3 &. b1)).
Proof.
  intros b1 b2 b3.
  divide et impera.
  - ipso (conjunction.left.distributivity.over.sejunction  b1 b2 b3).
  - ipso (conjunction.right.distributivity.over.sejunction b1 b2 b3).
Qed.

End over. (* conjunction.distributivity.over *)

End distributivity. (* conjunction.distributivity *)

End conjunction. (* conjunction *)

Module disjunction. (* disjunction *)

(* disjunction.associativity *)
Theorem associativity
  : forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      (b1 |. b2) |. b3 = b1 |. (b2 |. b3).
Proof.
  intros b1 b2 b3.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    match b3 with | Zero | One end;
    simpl in |- *;
    quod idem est.
Qed.

(* disjunction.commutativity *)
Theorem commutativity
  : forall (b1 : Bit) (b2 : Bit), b1 |. b2 = b2 |. b1.
Proof.
  intros b1 b2.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    simpl in |- *;
    quod idem est.
Qed.

(* disjunction.identity *)
Theorem identity
  : forall (b : Bit), (Zero |. b = b) /\ (b |. Zero = b).
Proof.
  intros b.
  divide et impera.
  - simpl in |- *.
    quod idem est.
  - leibniz (disjunction.commutativity b Zero) in |- *.
    simpl in |- *.
    quod idem est.
Qed.

(* disjunction.idempotence *)
Theorem idempotence : forall (b : Bit), b |. b = b.
Proof.
  intros b.
  match b with | Zero | One end; simpl in |- *; quod idem est.
Qed.

End disjunction. (* disjunction *)

Module sejunction. (* sejunction *)

(* sejunction.associativity *)
Theorem associativity
  : forall (b1 : Bit) (b2 : Bit) (b3 : Bit),
      (b1 ^. b2) ^. b3 = b1 ^. (b2 ^. b3).
Proof.
  intros b1 b2 b3.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    match b3 with | Zero | One end;
    simpl in |- *;
    quod idem est.
Qed.

(* sejunction.commutativity *)
Theorem commutativity
  : forall (b1 : Bit) (b2 : Bit), b1 ^. b2 = b2 ^. b1.
Proof.
  intros b1 b2.
  match b1 with | Zero | One end;
    match b2 with | Zero | One end;
    simpl in |- *;
    quod idem est.
Qed.

(* sejunction.identity *)
Theorem identity
  : forall (b : Bit), (Zero ^. b = b) /\ (b ^. Zero = b).
Proof.
  intros b.
  divide et impera.
  - simpl in |- *.
    quod idem est.
  - leibniz (sejunction.commutativity b Zero) in |- *.
    simpl in |- *.
    quod idem est.
Qed.

(* sejunction.irreflexivity *)
Theorem irreflexivity : forall (b : Bit), b ^. b = Zero.
Proof.
  intros b.
  match b with | Zero | One end; simpl in |- *; quod idem est.
Qed.

(* sejunction.inverse *)
Theorem inverse
  : forall (b : Bit), (b ^. b = Zero) /\ (b ^. b = Zero).
Proof.
  intros b.
  divide et impera; ipso (sejunction.irreflexivity b).
Qed.

End sejunction. (* sejunction *)

Module conversion. (* conversion *)

(* conversion.retraction *)
Theorem retraction
  : forall (b : Bool), convert.into.bool (convert.from.bool b) = b.
Proof.
  intros b.
  match b with | true | false end; simpl in |- *; quod idem est.
Qed.

(* conversion.section *)
Theorem section
  : forall (b : Bit), convert.from.bool (convert.into.bool b) = b.
Proof.
  intros b.
  match b with | Zero | One end; simpl in |- *; quod idem est.
Qed.

(* conversion.carry *)
Theorem carry
  : forall (carry : Bit) (a : Bit) (b : Bit),
      (convert.into.nat0 carry + convert.into.nat0 a + convert.into.nat0 b
        = 2 * convert.into.nat0 (pi_1 (add.with'.carry carry a b))%prod
          + convert.into.nat0 (pi_2 (add.with'.carry carry a b))%prod)%n0.
Proof.
  intros carry a b.
  match &carry with | Zero | One end;
    match &a with | Zero | One end;
    match &b with | Zero | One end;
    simpl in |- *;
    quod idem est.
Qed.

Module carry. (* conversion.carry *)

(* An adder of [n + 1] places from one of [n]. If the carry out of [a + b]
 * plus [x] plus [y] is [m * o + s], then [carry] plus [x] and [y] with [a]
 * and [b] appended below is [(2 * m) * o] plus [s] with the sum bit
 * appended below.
 *)
(* conversion.carry.propagation *)
Theorem propagation
  : forall (carry : Bit) (a : Bit) (b : Bit)
      (x : Nat0) (y : Nat0) (m : Nat0) (o : Nat0) (s : Nat0),
      (convert.into.nat0 (pi_1 (add.with'.carry carry a b))%prod + x + y = m * o + s)%n0 ->
      (convert.into.nat0 carry + (2 * x + convert.into.nat0 a) + (2 * y + convert.into.nat0 b)
        = (2 * m) * o + (2 * s + convert.into.nat0 (pi_2 (add.with'.carry carry a b))%prod))%n0.
Proof.
  intros carry a b x y m o s h.
  leibniz
    (Nat0.addition.left.commutativity (convert.into.nat0 &carry) (2 * &x)%n0 (convert.into.nat0 &a)),
    (Nat0.addition.interchange
      (2 * &x)%n0 (convert.into.nat0 &carry + convert.into.nat0 &a)%n0 (2 * &y)%n0 (convert.into.nat0 &b)),
    (conversion.carry &carry &a &b),
    <- (Nat0.addition.associativity
      (2 * &x + 2 * &y)%n0
      (2 * convert.into.nat0 (pi_1 (add.with'.carry &carry &a &b))%prod)%n0
      (convert.into.nat0 (pi_2 (add.with'.carry &carry &a &b))%prod)),
    <- (Nat0.multiplication.left.distributivity.over.addition 2%n0 &x &y),
    <- (Nat0.multiplication.left.distributivity.over.addition
      2%n0 (&x + &y)%n0 (convert.into.nat0 (pi_1 (add.with'.carry &carry &a &b))%prod)),
    (Nat0.addition.commutativity
      (&x + &y)%n0 (convert.into.nat0 (pi_1 (add.with'.carry &carry &a &b))%prod)),
    <- (Nat0.addition.associativity
      (convert.into.nat0 (pi_1 (add.with'.carry &carry &a &b))%prod) &x &y),
    &h,
    (Nat0.multiplication.left.distributivity.over.addition 2%n0 (&m * &o)%n0 &s),
    (Nat0.addition.associativity
      (2 * (&m * &o))%n0 (2 * &s)%n0
      (convert.into.nat0 (pi_2 (add.with'.carry &carry &a &b))%prod)),
    <- (Nat0.multiplication.associativity 2%n0 &m &o)
    in |- *.
  quod idem est.
Qed.

(* [a + b] is the carry out plus the sum bit, except when [a] and [b] agree
 * and the sum bit differs from them.
 *)
(* conversion.carry.conservation *)
Theorem conservation
  : forall (carry : Bit) (a : Bit) (b : Bit),
      and (flip (xor a b)) (xor (pi_2 (add.with'.carry carry a b))%prod a) = Zero ->
      (convert.into.nat0 a + convert.into.nat0 b
        = convert.into.nat0 (pi_1 (add.with'.carry carry a b))%prod
          + convert.into.nat0 (pi_2 (add.with'.carry carry a b))%prod)%n0.
Proof.
  intros carry a b h.
  match &carry with | Zero | One end;
    match &a with | Zero | One end;
    match &b with | Zero | One end;
    simpl in &h.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - ex &h quodlibet.
  - ex &h quodlibet.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
Qed.

End carry. (* conversion.carry *)

(* conversion.borrow *)
Theorem borrow
  : forall (borrow : Bit) (a : Bit) (b : Bit),
      (convert.into.nat0 a + 2 * convert.into.nat0 (pi_1 (sub.with'.borrow borrow a b))%prod
        = convert.into.nat0 b + convert.into.nat0 borrow
          + convert.into.nat0 (pi_2 (sub.with'.borrow borrow a b))%prod)%n0.
Proof.
  intros borrow a b.
  match &borrow with | Zero | One end;
    match &a with | Zero | One end;
    match &b with | Zero | One end;
    simpl in |- *;
    quod idem est.
Qed.

Module borrow. (* conversion.borrow *)

(* [conversion.carry.propagation] for a subtractor. If [x] plus [m * o] is
 * [y] plus the borrow out of [a - b] plus [s], then [x] with [a] appended
 * below plus [(2 * m) * o] is [y] with [b] appended below plus [borrow]
 * plus [s] with the difference bit appended below.
 *)
(* conversion.borrow.propagation *)
Theorem propagation
  : forall (borrow : Bit) (a : Bit) (b : Bit)
      (x : Nat0) (y : Nat0) (m : Nat0) (o : Nat0) (s : Nat0),
      (x + m * o = y + convert.into.nat0 (pi_1 (sub.with'.borrow borrow a b))%prod + s)%n0 ->
      (2 * x + convert.into.nat0 a + (2 * m) * o
        = 2 * y + convert.into.nat0 b + convert.into.nat0 borrow
          + (2 * s + convert.into.nat0 (pi_2 (sub.with'.borrow borrow a b))%prod))%n0.
Proof.
  intros borrow a b x y m o s h.
  leibniz
    (Nat0.multiplication.associativity 2%n0 &m &o),
    (Nat0.addition.associativity (2 * &x)%n0 (convert.into.nat0 &a) (2 * (&m * &o))%n0),
    (Nat0.addition.commutativity (convert.into.nat0 &a) (2 * (&m * &o))%n0),
    <- (Nat0.addition.associativity (2 * &x)%n0 (2 * (&m * &o))%n0 (convert.into.nat0 &a)),
    <- (Nat0.multiplication.left.distributivity.over.addition 2%n0 &x (&m * &o)%n0),
    &h,
    (Nat0.multiplication.left.distributivity.over.addition
      2%n0 (&y + convert.into.nat0 (pi_1 (sub.with'.borrow &borrow &a &b))%prod)%n0 &s),
    (Nat0.multiplication.left.distributivity.over.addition
      2%n0 &y (convert.into.nat0 (pi_1 (sub.with'.borrow &borrow &a &b))%prod)),
    (Nat0.addition.associativity
      (2 * &y)%n0
      (2 * convert.into.nat0 (pi_1 (sub.with'.borrow &borrow &a &b))%prod)%n0
      (2 * &s)%n0),
    (Nat0.addition.commutativity
      (2 * convert.into.nat0 (pi_1 (sub.with'.borrow &borrow &a &b))%prod)%n0 (2 * &s)%n0),
    <- (Nat0.addition.associativity
      (2 * &y)%n0 (2 * &s)%n0
      (2 * convert.into.nat0 (pi_1 (sub.with'.borrow &borrow &a &b))%prod)%n0),
    (Nat0.addition.associativity
      (2 * &y + 2 * &s)%n0
      (2 * convert.into.nat0 (pi_1 (sub.with'.borrow &borrow &a &b))%prod)%n0
      (convert.into.nat0 &a)),
    (Nat0.addition.commutativity
      (2 * convert.into.nat0 (pi_1 (sub.with'.borrow &borrow &a &b))%prod)%n0 (convert.into.nat0 &a)),
    (conversion.borrow &borrow &a &b),
    (Nat0.addition.interchange
      (2 * &y)%n0 (2 * &s)%n0 (convert.into.nat0 &b + convert.into.nat0 &borrow)%n0
      (convert.into.nat0 (pi_2 (sub.with'.borrow &borrow &a &b))%prod)),
    <- (Nat0.addition.associativity (2 * &y)%n0 (convert.into.nat0 &b) (convert.into.nat0 &borrow))
    in |- *.
  quod idem est.
Qed.

End borrow. (* conversion.borrow *)

(* conversion.injectivity *)
Theorem injectivity
  : forall {a : Bit} {b : Bit}, convert.into.nat0 a = convert.into.nat0 b -> a = b.
Proof.
  intros a b e.
  match &a with | Zero | One end;
    match &b with | Zero | One end;
    simpl in &e.
  - quod idem est.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - quod idem est.
Qed.

(* conversion.boundedness *)
Theorem boundedness : forall (b : Bit), (convert.into.nat0 b < 2)%n0.
Proof.
  intros b.
  simpl Nat0.LessThan in |- *.
  match &b with | Zero | One end.
  - exists (Nat.Successor Nat.One).
    simpl in |- *.
    quod idem est.
  - exists Nat.One.
    simpl in |- *.
    quod idem est.
Qed.

Module boundedness. (* conversion.boundedness *)

(* A bit appended below a number less than [m] gives one less than
 * [2 * m].
 *)
(* conversion.boundedness.propagation *)
Theorem propagation
  : forall (h : Nat0) (m : Nat0) (b : Bit),
      (h < m -> 2 * h + convert.into.nat0 b < 2 * m)%n0.
Proof.
  intros h m b e.
  simpl Nat0.LessThan in &e.
  match &e with | k ek end.
  lemma bound : (convert.into.nat0 &b < 2 * Nat0.Positive &k)%n0.
  {
    simpl Nat0.LessThan in |- *.
    match &b with | Zero | One end.
    - exists (2 * &k)%n.
      simpl in |- *.
      quod idem est.
    - match &k with | One | Successor k' end.
      + exists Nat.One.
        simpl in |- *.
        quod idem est.
      + exists (&k' + Nat.Successor &k')%n.
        simpl in |- *.
        quod idem est.
  }
  leibniz
    <- &ek,
    (Nat0.multiplication.left.distributivity.over.addition
      2%n0 &h (Nat0.Positive &k))
    in |- *.
  ipso
    (Nat0.addition.order.strict.monotonicity
      (2 * &h)%n0 (convert.into.nat0 &b) (2 * Nat0.Positive &k)%n0 &bound).
Qed.

End boundedness. (* conversion.boundedness *)

(* conversion.halving *)
Theorem halving
  : forall (h : Nat0) (b : Bit),
      (((2 * h + convert.into.nat0 b) /. 2) = h /\ ((2 * h + convert.into.nat0 b) %. 2) = convert.into.nat0 b)%n0.
Proof.
  intros h b.
  lemma witness
    : (&h * 2 + convert.into.nat0 &b = 2 * &h + convert.into.nat0 &b /\ convert.into.nat0 &b < 2)%n0.
  {
    divide et impera.
    - leibniz (Nat0.multiplication.commutativity &h 2%n0) in |- *.
      quod idem est.
    - ipso (conversion.boundedness &b).
  }
  ipso
    (Nat0.division.uniqueness
      (2 * &h + convert.into.nat0 &b)%n0 2%n &h (convert.into.nat0 &b) &witness).
Qed.

Module halving. (* conversion.halving *)

(* conversion.halving.injectivity *)
Theorem injectivity
  : forall {h : Nat0} {k : Nat0} {a : Bit} {b : Bit},
      (2 * h + convert.into.nat0 a = 2 * k + convert.into.nat0 b)%n0 -> h = k /\ a = b.
Proof.
  intros h k a b e.
  match (conversion.halving &h &a) with | qa ra end.
  match (conversion.halving &k &b) with | qb rb end.
  divide et impera.
  - leibniz <- &qa, <- &qb, &e in |- *.
    quod idem est.
  - lemma facto : convert.into.nat0 &a = convert.into.nat0 &b.
    {
      leibniz <- &ra, <- &rb, &e in |- *.
      quod idem est.
    }
    ipso (conversion.injectivity &facto).
Qed.

End halving. (* conversion.halving *)

(* The laws above for the value in [Nat0.Fast], where [10] is two in binary
 * digits. Each is proved by reading both sides in [Nat0] through
 * [Nat0.Fast.convert.into.nat0], on variables only, so no large number is built.
 *)
Module binary. (* conversion.binary *)

(* conversion.binary.base *)
Lemma base : Nat0.Fast.convert.into.nat0 10%nat0_fast = 2%n0.
Proof.
  simpl in |- *.
  quod idem est.
Qed.

(* conversion.binary.agreement *)
Theorem agreement
  : forall (b : Bit), Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast b) = convert.into.nat0 b.
Proof.
  intros b.
  match &b with | Zero | One end; simpl in |- *; quod idem est.
Qed.

(* conversion.binary.injectivity *)
Theorem injectivity
  : forall {a : Bit} {b : Bit}, convert.into.nat0.fast a = convert.into.nat0.fast b -> a = b.
Proof.
  intros a b e.
  match &a with | Zero | One end;
    match &b with | Zero | One end;
    simpl in &e.
  - quod idem est.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - quod idem est.
Qed.

(* conversion.binary.carry *)
Theorem carry
  : forall (carry : Bit) (a : Bit) (b : Bit),
      (convert.into.nat0.fast carry + convert.into.nat0.fast a + convert.into.nat0.fast b
        = 10 * convert.into.nat0.fast (pi_1 (add.with'.carry carry a b))%prod
          + convert.into.nat0.fast (pi_2 (add.with'.carry carry a b))%prod)%nat0_fast.
Proof.
  intros carry a b.
  lemma facto
    : Nat0.Fast.convert.into.nat0
        (convert.into.nat0.fast &carry + convert.into.nat0.fast &a + convert.into.nat0.fast &b)%nat0_fast
      = Nat0.Fast.convert.into.nat0
          (10 * convert.into.nat0.fast (pi_1 (add.with'.carry &carry &a &b))%prod
            + convert.into.nat0.fast (pi_2 (add.with'.carry &carry &a &b))%prod)%nat0_fast.
  {
    leibniz
      (Nat0.Fast.conversion.addition
        (convert.into.nat0.fast &carry + convert.into.nat0.fast &a)%nat0_fast (convert.into.nat0.fast &b)),
      (Nat0.Fast.conversion.addition (convert.into.nat0.fast &carry) (convert.into.nat0.fast &a)),
      (Nat0.Fast.conversion.addition
        (10 * convert.into.nat0.fast (pi_1 (add.with'.carry &carry &a &b))%prod)%nat0_fast
        (convert.into.nat0.fast (pi_2 (add.with'.carry &carry &a &b))%prod)),
      (Nat0.Fast.conversion.multiplication
        10%nat0_fast (convert.into.nat0.fast (pi_1 (add.with'.carry &carry &a &b))%prod)),
      conversion.binary.base,
      (conversion.binary.agreement &carry),
      (conversion.binary.agreement &a),
      (conversion.binary.agreement &b),
      (conversion.binary.agreement (pi_1 (add.with'.carry &carry &a &b))%prod),
      (conversion.binary.agreement (pi_2 (add.with'.carry &carry &a &b))%prod)
      in |- *.
    ipso (conversion.carry &carry &a &b).
  }
  ipso (Nat0.Fast.conversion.injectivity &facto).
Qed.

Module carry. (* conversion.binary.carry *)

(* [conversion.carry.propagation] for the value in [Nat0.Fast]. *)
(* conversion.binary.carry.propagation *)
Theorem propagation
  : forall (carry : Bit) (a : Bit) (b : Bit)
      (x : Nat0.Fast) (y : Nat0.Fast) (m : Nat0.Fast) (o : Nat0.Fast)
      (s : Nat0.Fast),
      (convert.into.nat0.fast (pi_1 (add.with'.carry carry a b))%prod + x + y
        = m * o + s)%nat0_fast ->
      (convert.into.nat0.fast carry + (10 * x + convert.into.nat0.fast a) + (10 * y + convert.into.nat0.fast b)
        = (10 * m) * o
          + (10 * s + convert.into.nat0.fast (pi_2 (add.with'.carry carry a b))%prod))%nat0_fast.
Proof.
  intros carry a b x y m o s h.
  let proof g := congru Nat0.Fast.convert.into.nat0, &h.
  leibniz
    (Nat0.Fast.conversion.addition
      (convert.into.nat0.fast (pi_1 (add.with'.carry &carry &a &b))%prod + &x)%nat0_fast &y),
    (Nat0.Fast.conversion.addition
      (convert.into.nat0.fast (pi_1 (add.with'.carry &carry &a &b))%prod) &x),
    (Nat0.Fast.conversion.addition (&m * &o)%nat0_fast &s),
    (Nat0.Fast.conversion.multiplication &m &o),
    (conversion.binary.agreement (pi_1 (add.with'.carry &carry &a &b))%prod)
    in &g.
  lemma facto
    : Nat0.Fast.convert.into.nat0
        (convert.into.nat0.fast &carry + (10 * &x + convert.into.nat0.fast &a)
          + (10 * &y + convert.into.nat0.fast &b))%nat0_fast
      = Nat0.Fast.convert.into.nat0
          ((10 * &m) * &o
            + (10 * &s
              + convert.into.nat0.fast (pi_2 (add.with'.carry &carry &a &b))%prod))%nat0_fast.
  {
    leibniz
      (Nat0.Fast.conversion.addition
        (convert.into.nat0.fast &carry + (10 * &x + convert.into.nat0.fast &a))%nat0_fast
        (10 * &y + convert.into.nat0.fast &b)%nat0_fast),
      (Nat0.Fast.conversion.addition
        (convert.into.nat0.fast &carry) (10 * &x + convert.into.nat0.fast &a)%nat0_fast),
      (Nat0.Fast.conversion.addition (10 * &x)%nat0_fast (convert.into.nat0.fast &a)),
      (Nat0.Fast.conversion.addition (10 * &y)%nat0_fast (convert.into.nat0.fast &b)),
      (Nat0.Fast.conversion.multiplication 10%nat0_fast &x),
      (Nat0.Fast.conversion.multiplication 10%nat0_fast &y),
      (Nat0.Fast.conversion.addition
        ((10 * &m) * &o)%nat0_fast
        (10 * &s + convert.into.nat0.fast (pi_2 (add.with'.carry &carry &a &b))%prod)%nat0_fast),
      (Nat0.Fast.conversion.multiplication (10 * &m)%nat0_fast &o),
      (Nat0.Fast.conversion.multiplication 10%nat0_fast &m),
      (Nat0.Fast.conversion.addition
        (10 * &s)%nat0_fast (convert.into.nat0.fast (pi_2 (add.with'.carry &carry &a &b))%prod)),
      (Nat0.Fast.conversion.multiplication 10%nat0_fast &s),
      conversion.binary.base,
      (conversion.binary.agreement &carry),
      (conversion.binary.agreement &a),
      (conversion.binary.agreement &b),
      (conversion.binary.agreement (pi_2 (add.with'.carry &carry &a &b))%prod)
      in |- *.
    ipso
      (conversion.carry.propagation &carry &a &b
        (Nat0.Fast.convert.into.nat0 &x) (Nat0.Fast.convert.into.nat0 &y) (Nat0.Fast.convert.into.nat0 &m)
        (Nat0.Fast.convert.into.nat0 &o) (Nat0.Fast.convert.into.nat0 &s) &g).
  }
  ipso (Nat0.Fast.conversion.injectivity &facto).
Qed.

(* [conversion.carry.conservation] for the value in [Nat0.Fast]. *)
(* conversion.binary.carry.conservation *)
Theorem conservation
  : forall (carry : Bit) (a : Bit) (b : Bit),
      and (flip (xor a b)) (xor (pi_2 (add.with'.carry carry a b))%prod a) = Zero ->
      (convert.into.nat0.fast a + convert.into.nat0.fast b
        = convert.into.nat0.fast (pi_1 (add.with'.carry carry a b))%prod
          + convert.into.nat0.fast (pi_2 (add.with'.carry carry a b))%prod)%nat0_fast.
Proof.
  intros carry a b h.
  lemma facto
    : Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &a + convert.into.nat0.fast &b)%nat0_fast
      = Nat0.Fast.convert.into.nat0
          (convert.into.nat0.fast (pi_1 (add.with'.carry &carry &a &b))%prod
            + convert.into.nat0.fast (pi_2 (add.with'.carry &carry &a &b))%prod)%nat0_fast.
  {
    leibniz
      (Nat0.Fast.conversion.addition (convert.into.nat0.fast &a) (convert.into.nat0.fast &b)),
      (Nat0.Fast.conversion.addition
        (convert.into.nat0.fast (pi_1 (add.with'.carry &carry &a &b))%prod)
        (convert.into.nat0.fast (pi_2 (add.with'.carry &carry &a &b))%prod)),
      (conversion.binary.agreement &a),
      (conversion.binary.agreement &b),
      (conversion.binary.agreement (pi_1 (add.with'.carry &carry &a &b))%prod),
      (conversion.binary.agreement (pi_2 (add.with'.carry &carry &a &b))%prod)
      in |- *.
    ipso (conversion.carry.conservation &carry &a &b &h).
  }
  ipso (Nat0.Fast.conversion.injectivity &facto).
Qed.

End carry. (* conversion.binary.carry *)

(* conversion.binary.borrow *)
Theorem borrow
  : forall (borrow : Bit) (a : Bit) (b : Bit),
      (convert.into.nat0.fast a + 10 * convert.into.nat0.fast (pi_1 (sub.with'.borrow borrow a b))%prod
        = convert.into.nat0.fast b + convert.into.nat0.fast borrow
          + convert.into.nat0.fast (pi_2 (sub.with'.borrow borrow a b))%prod)%nat0_fast.
Proof.
  intros borrow a b.
  lemma facto
    : Nat0.Fast.convert.into.nat0
        (convert.into.nat0.fast &a
          + 10 * convert.into.nat0.fast (pi_1 (sub.with'.borrow &borrow &a &b))%prod)%nat0_fast
      = Nat0.Fast.convert.into.nat0
          (convert.into.nat0.fast &b + convert.into.nat0.fast &borrow
            + convert.into.nat0.fast (pi_2 (sub.with'.borrow &borrow &a &b))%prod)%nat0_fast.
  {
    leibniz
      (Nat0.Fast.conversion.addition
        (convert.into.nat0.fast &a)
        (10 * convert.into.nat0.fast (pi_1 (sub.with'.borrow &borrow &a &b))%prod)%nat0_fast),
      (Nat0.Fast.conversion.multiplication
        10%nat0_fast (convert.into.nat0.fast (pi_1 (sub.with'.borrow &borrow &a &b))%prod)),
      (Nat0.Fast.conversion.addition
        (convert.into.nat0.fast &b + convert.into.nat0.fast &borrow)%nat0_fast
        (convert.into.nat0.fast (pi_2 (sub.with'.borrow &borrow &a &b))%prod)),
      (Nat0.Fast.conversion.addition (convert.into.nat0.fast &b) (convert.into.nat0.fast &borrow)),
      conversion.binary.base,
      (conversion.binary.agreement &a),
      (conversion.binary.agreement &b),
      (conversion.binary.agreement &borrow),
      (conversion.binary.agreement (pi_1 (sub.with'.borrow &borrow &a &b))%prod),
      (conversion.binary.agreement (pi_2 (sub.with'.borrow &borrow &a &b))%prod)
      in |- *.
    ipso (conversion.borrow &borrow &a &b).
  }
  ipso (Nat0.Fast.conversion.injectivity &facto).
Qed.

Module borrow. (* conversion.binary.borrow *)

(* [conversion.borrow.propagation] for the value in [Nat0.Fast]. *)
(* conversion.binary.borrow.propagation *)
Theorem propagation
  : forall (borrow : Bit) (a : Bit) (b : Bit)
      (x : Nat0.Fast) (y : Nat0.Fast) (m : Nat0.Fast) (o : Nat0.Fast)
      (s : Nat0.Fast),
      (x + m * o
        = y + convert.into.nat0.fast (pi_1 (sub.with'.borrow borrow a b))%prod + s)%nat0_fast ->
      (10 * x + convert.into.nat0.fast a + (10 * m) * o
        = 10 * y + convert.into.nat0.fast b + convert.into.nat0.fast borrow
          + (10 * s
            + convert.into.nat0.fast (pi_2 (sub.with'.borrow borrow a b))%prod))%nat0_fast.
Proof.
  intros borrow a b x y m o s h.
  let proof g := congru Nat0.Fast.convert.into.nat0, &h.
  leibniz
    (Nat0.Fast.conversion.addition &x (&m * &o)%nat0_fast),
    (Nat0.Fast.conversion.multiplication &m &o),
    (Nat0.Fast.conversion.addition
      (&y + convert.into.nat0.fast (pi_1 (sub.with'.borrow &borrow &a &b))%prod)%nat0_fast &s),
    (Nat0.Fast.conversion.addition
      &y (convert.into.nat0.fast (pi_1 (sub.with'.borrow &borrow &a &b))%prod)),
    (conversion.binary.agreement (pi_1 (sub.with'.borrow &borrow &a &b))%prod)
    in &g.
  lemma facto
    : Nat0.Fast.convert.into.nat0
        (10 * &x + convert.into.nat0.fast &a + (10 * &m) * &o)%nat0_fast
      = Nat0.Fast.convert.into.nat0
          (10 * &y + convert.into.nat0.fast &b + convert.into.nat0.fast &borrow
            + (10 * &s
              + convert.into.nat0.fast (pi_2 (sub.with'.borrow &borrow &a &b))%prod))%nat0_fast.
  {
    leibniz
      (Nat0.Fast.conversion.addition
        (10 * &x + convert.into.nat0.fast &a)%nat0_fast ((10 * &m) * &o)%nat0_fast),
      (Nat0.Fast.conversion.addition (10 * &x)%nat0_fast (convert.into.nat0.fast &a)),
      (Nat0.Fast.conversion.multiplication 10%nat0_fast &x),
      (Nat0.Fast.conversion.multiplication (10 * &m)%nat0_fast &o),
      (Nat0.Fast.conversion.multiplication 10%nat0_fast &m),
      (Nat0.Fast.conversion.addition
        (10 * &y + convert.into.nat0.fast &b + convert.into.nat0.fast &borrow)%nat0_fast
        (10 * &s
          + convert.into.nat0.fast (pi_2 (sub.with'.borrow &borrow &a &b))%prod)%nat0_fast),
      (Nat0.Fast.conversion.addition
        (10 * &y + convert.into.nat0.fast &b)%nat0_fast (convert.into.nat0.fast &borrow)),
      (Nat0.Fast.conversion.addition (10 * &y)%nat0_fast (convert.into.nat0.fast &b)),
      (Nat0.Fast.conversion.multiplication 10%nat0_fast &y),
      (Nat0.Fast.conversion.addition
        (10 * &s)%nat0_fast
        (convert.into.nat0.fast (pi_2 (sub.with'.borrow &borrow &a &b))%prod)),
      (Nat0.Fast.conversion.multiplication 10%nat0_fast &s),
      conversion.binary.base,
      (conversion.binary.agreement &a),
      (conversion.binary.agreement &b),
      (conversion.binary.agreement &borrow),
      (conversion.binary.agreement (pi_2 (sub.with'.borrow &borrow &a &b))%prod)
      in |- *.
    ipso
      (conversion.borrow.propagation &borrow &a &b
        (Nat0.Fast.convert.into.nat0 &x) (Nat0.Fast.convert.into.nat0 &y) (Nat0.Fast.convert.into.nat0 &m)
        (Nat0.Fast.convert.into.nat0 &o) (Nat0.Fast.convert.into.nat0 &s) &g).
  }
  ipso (Nat0.Fast.conversion.injectivity &facto).
Qed.

End borrow. (* conversion.binary.borrow *)

(* conversion.binary.boundedness *)
Theorem boundedness : forall (b : Bit), (convert.into.nat0.fast b < 10)%nat0_fast.
Proof.
  intros b.
  lemma facto
    : (Nat0.Fast.convert.into.nat0 (convert.into.nat0.fast &b) < Nat0.Fast.convert.into.nat0 10%nat0_fast)%n0.
  {
    leibniz conversion.binary.base, (conversion.binary.agreement &b) in |- *.
    ipso (conversion.boundedness &b).
  }
  ipso
    (modus aequans
      (Nat0.Fast.conversion.order (convert.into.nat0.fast &b) 10%nat0_fast), &facto).
Qed.

Module boundedness. (* conversion.binary.boundedness *)

(* [conversion.boundedness.propagation] for the value in [Nat0.Fast]. *)
(* conversion.binary.boundedness.propagation *)
Theorem propagation
  : forall (h : Nat0.Fast) (m : Nat0.Fast) (b : Bit),
      (h < m -> 10 * h + convert.into.nat0.fast b < 10 * m)%nat0_fast.
Proof.
  intros h m b e.
  let proof f := modus aequans (Nat0.Fast.conversion.order &h &m), &e.
  lemma facto
    : (Nat0.Fast.convert.into.nat0 (10 * &h + convert.into.nat0.fast &b)%nat0_fast
        < Nat0.Fast.convert.into.nat0 (10 * &m)%nat0_fast)%n0.
  {
    leibniz
      (Nat0.Fast.conversion.addition (10 * &h)%nat0_fast (convert.into.nat0.fast &b)),
      (Nat0.Fast.conversion.multiplication 10%nat0_fast &h),
      (Nat0.Fast.conversion.multiplication 10%nat0_fast &m),
      conversion.binary.base,
      (conversion.binary.agreement &b)
      in |- *.
    ipso
      (conversion.boundedness.propagation
        (Nat0.Fast.convert.into.nat0 &h) (Nat0.Fast.convert.into.nat0 &m) &b &f).
  }
  ipso
    (modus aequans
      (Nat0.Fast.conversion.order
        (10 * &h + convert.into.nat0.fast &b)%nat0_fast (10 * &m)%nat0_fast),
      &facto).
Qed.

Module lower. (* conversion.binary.boundedness.lower *)

(* A bit appended below a number at least [m] gives one at least [2 * m]. *)
(* conversion.binary.boundedness.lower.propagation *)
Theorem propagation
  : forall (h : Nat0.Fast) (m : Nat0.Fast) (b : Bit),
      (m <= h -> 10 * m <= 10 * h + convert.into.nat0.fast b)%nat0_fast.
Proof.
  intros h m b e.
  lemma doubled
    : (2 * Nat0.Fast.convert.into.nat0 &m <= 2 * Nat0.Fast.convert.into.nat0 &h + convert.into.nat0 &b)%n0.
  {
    lemma padded
      : (2 * Nat0.Fast.convert.into.nat0 &h <= 2 * Nat0.Fast.convert.into.nat0 &h + convert.into.nat0 &b)%n0.
    {
      leibniz
        (Nat0.addition.commutativity (2 * Nat0.Fast.convert.into.nat0 &h)%n0 (convert.into.nat0 &b))
        in |- *.
      ipso
        (Nat0.addition.right.order.extensivity (convert.into.nat0 &b) (2 * Nat0.Fast.convert.into.nat0 &h)%n0).
    }
    match &e with | same | smaller end.
    - leibniz &same in |- *.
      ipso &padded.
    - let proof below := modus aequans (Nat0.Fast.conversion.order &m &h), &smaller.
      let proof twice
        := Nat0.multiplication.left.order.strict.monotonicity
            2%n (Nat0.Fast.convert.into.nat0 &m) (Nat0.Fast.convert.into.nat0 &h) &below.
      simpl Nat0.LessThanOrEqualTo in |- *.
      match &padded with | same | above end.
      + leibniz <- &same in |- *.
        ipso (disjoin _, &twice).
      + ipso (disjoin _, (Nat0.order.strict.transitivity &twice &above)).
  }
  leibniz
    <- (conversion.binary.agreement &b),
    <- conversion.binary.base,
    <- (Nat0.Fast.conversion.multiplication 10%nat0_fast &m),
    <- (Nat0.Fast.conversion.multiplication 10%nat0_fast &h),
    <- (Nat0.Fast.conversion.addition (10 * &h)%nat0_fast (convert.into.nat0.fast &b))
    in &doubled.
  simpl Nat0.Fast.LessThanOrEqualTo in |- *.
  match &doubled with | same | smaller end.
  - ipso (disjoin (Nat0.Fast.conversion.injectivity &same), _).
  - ipso
      (disjoin _,
        (modus aequans
          (Nat0.Fast.conversion.order
            (10 * &m)%nat0_fast (10 * &h + convert.into.nat0.fast &b)%nat0_fast),
          &smaller)).
Qed.

End lower. (* conversion.binary.boundedness.lower *)

End boundedness. (* conversion.binary.boundedness *)

(* [Nat0.Fast.halve] drops the bit appended last. *)
(* conversion.binary.halving *)
Theorem halving
  : forall (h : Nat0.Fast) (b : Bit),
      Nat0.Fast.halve (10 * h + convert.into.nat0.fast b)%nat0_fast = h.
Proof.
  intros h b.
  lemma facto
    : Nat0.Fast.convert.into.nat0 (Nat0.Fast.halve (10 * &h + convert.into.nat0.fast &b)%nat0_fast)
      = Nat0.Fast.convert.into.nat0 &h.
  {
    leibniz
      (Nat0.Fast.conversion.halving (10 * &h + convert.into.nat0.fast &b)%nat0_fast),
      (Nat0.Fast.conversion.addition (10 * &h)%nat0_fast (convert.into.nat0.fast &b)),
      (Nat0.Fast.conversion.multiplication 10%nat0_fast &h),
      conversion.binary.base,
      (conversion.binary.agreement &b)
      in |- *.
    match (conversion.halving (Nat0.Fast.convert.into.nat0 &h) &b) with | quotient _ end.
    ipso &quotient.
  }
  ipso (Nat0.Fast.conversion.injectivity &facto).
Qed.

Module halving. (* conversion.binary.halving *)

(* conversion.binary.halving.injectivity *)
Theorem injectivity
  : forall {h : Nat0.Fast} {k : Nat0.Fast} {a : Bit} {b : Bit},
      (10 * h + convert.into.nat0.fast a = 10 * k + convert.into.nat0.fast b)%nat0_fast ->
      h = k /\ a = b.
Proof.
  intros h k a b e.
  let proof f := congru Nat0.Fast.convert.into.nat0, &e.
  leibniz
    (Nat0.Fast.conversion.addition (10 * &h)%nat0_fast (convert.into.nat0.fast &a)),
    (Nat0.Fast.conversion.multiplication 10%nat0_fast &h),
    (Nat0.Fast.conversion.addition (10 * &k)%nat0_fast (convert.into.nat0.fast &b)),
    (Nat0.Fast.conversion.multiplication 10%nat0_fast &k),
    conversion.binary.base,
    (conversion.binary.agreement &a),
    (conversion.binary.agreement &b)
    in &f.
  match (conversion.halving.injectivity &f) with | values bits end.
  divide et impera.
  - ipso (Nat0.Fast.conversion.injectivity &values).
  - ipso &bits.
Qed.

End halving. (* conversion.binary.halving *)

Module appending. (* conversion.binary.appending *)

(* A bit [a] appended below [v], written as [c] times [p] plus [t], gives
 * [c] times [10 * p] plus [a] appended below [t]: the top part [c] keeps
 * its place while the rest grows by one bit.
 *)
(* conversion.binary.appending.propagation *)
Theorem propagation
  : forall (v : Nat0.Fast) (c : Nat0.Fast) (p : Nat0.Fast) (t : Nat0.Fast) (a : Bit),
      v = (c * p + t)%nat0_fast ->
      (10 * v + convert.into.nat0.fast a = c * (10 * p) + (10 * t + convert.into.nat0.fast a))%nat0_fast.
Proof.
  intros v c p t a e.
  match (Nat0.Fast.multiplication.distributivity.over.addition
          10%nat0_fast (&c * &p)%nat0_fast &t)
  with | spread _ end.
  leibniz
    &e,
    &spread,
    <- (Nat0.Fast.multiplication.associativity 10%nat0_fast &c &p),
    (Nat0.Fast.multiplication.commutativity 10%nat0_fast &c),
    (Nat0.Fast.multiplication.associativity &c 10%nat0_fast &p),
    (Nat0.Fast.addition.associativity
      (&c * (10 * &p))%nat0_fast (10 * &t)%nat0_fast (convert.into.nat0.fast &a))
    in |- *.
  quod idem est.
Qed.

End appending. (* conversion.binary.appending *)

End binary. (* conversion.binary *)

End conversion. (* conversion *)

Module equality. (* equality *)

(* equality.reflection *)
Theorem reflection
  : forall (b1 : Bit) (b2 : Bit), equal_to b1 b2 = true <-> b1 = b2.
Proof.
  intros b1 b2.
  match &b1 with | | end; match &b2 with | | end; simpl in |- *.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; quod idem est.
Qed.

(* Two bits [equal_to] finds different are a bit and its flip. *)
(* equality.refutation *)
Theorem refutation
  : forall (b1 : Bit) (b2 : Bit), equal_to b1 b2 = false <-> b2 = ~. b1.
Proof.
  intros b1 b2.
  match &b1 with | | end; match &b2 with | | end; simpl in |- *.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; ex &e quodlibet.
Qed.

End equality. (* equality *)

Instance Bit_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End Bit. (* Bit *)

Abbreviation Bit := Bit.T.

Existing Instance Bit.Bit_comparable.

Export (notations) Bit.

(* A bit is written [0%bit] or [1%bit], and a closed one prints the same way. *)
Number Notation Bit.T Bit.convert.from.numeral Bit.convert.into.numeral
  : jw_bit_scope.

Bind Scope jw_bit_scope with Bit.T.

Instance Bit_and_monoid
  : Monoid Bit.and 1%bit :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Bit.conjunction.associativity |}
   ; Monoid.identity := Bit.conjunction.identity |}.

Instance Bit_or_monoid
  : Monoid Bit.or 0%bit :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Bit.disjunction.associativity |}
   ; Monoid.identity := Bit.disjunction.identity |}.

Instance Bit_xor_monoid
  : Monoid Bit.xor 0%bit :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Bit.sejunction.associativity |}
   ; Monoid.identity := Bit.sejunction.identity |}.

Instance Bit_and_commutative
  : Commutative Bit.and :=
  {| Commutative.commutativity := Bit.conjunction.commutativity |}.

Instance Bit_or_commutative
  : Commutative Bit.or :=
  {| Commutative.commutativity := Bit.disjunction.commutativity |}.

Instance Bit_xor_commutative
  : Commutative Bit.xor :=
  {| Commutative.commutativity := Bit.sejunction.commutativity |}.

Instance Bit_and_idempotent
  : Idempotent Bit.and :=
  {| Idempotent.idempotence := Bit.conjunction.idempotence |}.

Instance Bit_or_idempotent
  : Idempotent Bit.or :=
  {| Idempotent.idempotence := Bit.disjunction.idempotence |}.

Instance Bit_xor_group
  : Group Bit.xor 0%bit (fun (b : Bit) . b) :=
  {| Group.monoid := Bit_xor_monoid
   ; Group.inverse := Bit.sejunction.inverse |}.

Instance Bit_xor_abelian_group
  : Group.Abelian Bit.xor 0%bit (fun (b : Bit) . b) :=
  {| Group.Abelian.group := Bit_xor_group
   ; Group.Abelian.commutative := Bit_xor_commutative |}.

Instance Bit_ring
  : Ring Bit.xor 0%bit (fun (b : Bit) . b) Bit.and 1%bit :=
  {| Ring.abelian_group := Bit_xor_abelian_group
   ; Ring.monoid := Bit_and_monoid
   ; Ring.distributivity := Bit.conjunction.distributivity.over.sejunction |}.
