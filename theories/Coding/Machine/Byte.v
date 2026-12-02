(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.AbelianGroup.
From JW Require Import Algebra.Commutative.
From JW Require Import Algebra.Group.
From JW Require Import Algebra.Idempotent.
From JW Require Import Algebra.Monoid.
From JW Require Import Algebra.Ring.
From JW Require Import Algebra.Semigroup.
From JW Require Import Coding.Machine.Bit.
From JW Require Import Core.All.
From JW Require Import Tactics.Modus.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Literal.Numeral.
From JW Require Import Types.Number.Nat.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Typeclass.Comparable.

Local Unset Elimination Schemes.

Module Byte. (* Byte *)

(* Eight bits, the MSB first, as a binary number is written. *)
Inductive T : Type :=
  | introduction : Bit -> Bit -> Bit -> Bit -> Bit -> Bit -> Bit -> Bit -> T.

Abbreviation Byte := T.

(* [Byte] *)
Definition Zero :=
  Byte.introduction
    0 0 0 0 0 0 0 0.

(* Bit by bit, the MSB first. *)
(* [Byte -> Byte -> Bool] *)
Definition equal_to := fun (x : Byte) (y : Byte) .
  match x, y with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0, Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0 =>
      (Bit.equal_to x7 y7 && (Bit.equal_to x6 y6 && (Bit.equal_to x5 y5
        && (Bit.equal_to x4 y4 && (Bit.equal_to x3 y3 && (Bit.equal_to x2 y2
        && (Bit.equal_to x1 y1 && Bit.equal_to x0 y0)))))))%bool
  end.

(* [Byte -> Byte] *)
Definition flip := fun (x : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      Byte.introduction
        (Bit.flip x7) (Bit.flip x6) (Bit.flip x5) (Bit.flip x4)
        (Bit.flip x3) (Bit.flip x2) (Bit.flip x1) (Bit.flip x0)
  end.

(* The spellings and levels are those of [jw_bit_scope]; [only parsing]
 * keeps goals printing the operations by name.
 *)
Notation "~. x" := (flip x) (only parsing)
  : jw_byte_scope.

(* [Byte -> Byte -> Byte] *)
Definition and := fun (x : Byte) (y : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      match y with
      | Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0 =>
          Byte.introduction
            (Bit.and x7 y7) (Bit.and x6 y6) (Bit.and x5 y5) (Bit.and x4 y4)
            (Bit.and x3 y3) (Bit.and x2 y2) (Bit.and x1 y1) (Bit.and x0 y0)
      end
  end.

Notation "x &. y" := (and x y) (only parsing)
  : jw_byte_scope.

(* [Byte -> Byte -> Byte] *)
Definition or := fun (x : Byte) (y : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      match y with
      | Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0 =>
          Byte.introduction
            (Bit.or x7 y7) (Bit.or x6 y6) (Bit.or x5 y5) (Bit.or x4 y4)
            (Bit.or x3 y3) (Bit.or x2 y2) (Bit.or x1 y1) (Bit.or x0 y0)
      end
  end.

Notation "x |. y" := (or x y) (only parsing)
  : jw_byte_scope.

(* [Byte -> Byte -> Byte] *)
Definition xor := fun (x : Byte) (y : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      match y with
      | Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0 =>
          Byte.introduction
            (Bit.xor x7 y7) (Bit.xor x6 y6) (Bit.xor x5 y5) (Bit.xor x4 y4)
            (Bit.xor x3 y3) (Bit.xor x2 y2) (Bit.xor x1 y1) (Bit.xor x0 y0)
      end
  end.

Notation "x ^. y" := (xor x y) (only parsing)
  : jw_byte_scope.

Module rotate. (* rotate *)

Module left. (* rotate.left *)

(* [k] places toward the most significant end, each bit leaving there coming
 * back at the other; one place first, then [k - 1].
 *)
(* rotate.left.nat *)
(* [Byte -> Nat -> Byte] *)
Fixpoint nat (x : Byte) (k : Nat) : Byte :=
  let y :=
    match x with
    | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
        Byte.introduction x6 x5 x4 x3 x2 x1 x0 x7
    end in
  match k with
  | Nat.One          => y
  | Nat.Successor k' => nat y k'
  end.

End left. (* rotate.left *)

Module right. (* rotate.right *)

(* [k] places toward the least significant end, each bit leaving there
 * coming back at the other; [k - 1] places first, then one, the reverse of
 * [rotate.left.nat], so that each undoes the other place by place.
 *)
(* rotate.right.nat *)
(* [Byte -> Nat -> Byte] *)
Fixpoint nat (x : Byte) (k : Nat) : Byte :=
  let y :=
    match k with
    | Nat.One          => x
    | Nat.Successor k' => nat x k'
    end in
  match y with
  | Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0 =>
      Byte.introduction y0 y7 y6 y5 y4 y3 y2 y1
  end.

End right. (* rotate.right *)

(* rotate.left *)
(* [Byte -> Nat0 -> Byte] *)
Definition left := fun (x : Byte) (k : Nat0) .
  match k with
  | Nat0.Zero       => x
  | Nat0.Positive n => left.nat x n
  end.

(* rotate.right *)
(* [Byte -> Nat0 -> Byte] *)
Definition right := fun (x : Byte) (k : Nat0) .
  match k with
  | Nat0.Zero       => x
  | Nat0.Positive n => right.nat x n
  end.

End rotate. (* rotate *)

Module shift. (* shift *)

Module left. (* shift.left *)

(* [k] places toward the most significant end, a [0] coming in at the
 * other, in the order of [rotate.left.nat].
 *)
(* shift.left.nat *)
(* [Byte -> Nat -> Byte] *)
Fixpoint nat (x : Byte) (k : Nat) : Byte :=
  let y :=
    match x with
    | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
        Byte.introduction x6 x5 x4 x3 x2 x1 x0 0
    end in
  match k with
  | Nat.One          => y
  | Nat.Successor k' => nat y k'
  end.

End left. (* shift.left *)

Module right. (* shift.right *)

(* [k] places toward the least significant end, a [0] coming in at
 * the other; one place first, then [k - 1], as [shift.left.nat].
 *)
(* shift.right.nat *)
(* [Byte -> Nat -> Byte] *)
Fixpoint nat (x : Byte) (k : Nat) : Byte :=
  let y :=
    match x with
    | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
        Byte.introduction 0 x7 x6 x5 x4 x3 x2 x1
    end in
  match k with
  | Nat.One          => y
  | Nat.Successor k' => nat y k'
  end.

End right. (* shift.right *)

(* shift.left *)
(* [Byte -> Nat0 -> Byte] *)
Definition left := fun (x : Byte) (k : Nat0) .
  match k with
  | Nat0.Zero       => x
  | Nat0.Positive n => left.nat x n
  end.

(* shift.right *)
(* [Byte -> Nat0 -> Byte] *)
Definition right := fun (x : Byte) (k : Nat0) .
  match k with
  | Nat0.Zero       => x
  | Nat0.Positive n => right.nat x n
  end.

End shift. (* shift *)

(* [x] with the four bits of a hexadecimal digit shifted in at the least
 * significant end, or [None] when that would push a 1 out at the other, so
 * that a literal past two significant digits is refused.
 *)
(* [Option Byte -> Bit -> Bit -> Bit -> Bit -> Option Byte] *)
Definition append_digit := fun (x : Option Byte) (d3 : Bit) (d2 : Bit) (d1 : Bit) (d0 : Bit) .
  match x with
  | Some (Byte.introduction 0 0 0 0 x3 x2 x1 x0) =>
      Some (Byte.introduction x3 x2 x1 x0 d3 d2 d1 d0)
  | _ => None
  end.

(* The hexadecimal digit of four bits, the most significant first, before
 * the digits [rest].
 *)
(* [Bit -> Bit -> Bit -> Bit -> Numeral.Hexadecimal.Digits -> Numeral.Hexadecimal.Digits] *)
Definition hexadecimal_digit :=
  fun (d3 : Bit) (d2 : Bit) (d1 : Bit) (d0 : Bit) (rest : Numeral.Hexadecimal.Digits) .
    match d3, d2, d1, d0 with
    | 0%bit, 0%bit, 0%bit, 0%bit => Numeral.Hexadecimal.Digits.Zero     rest
    | 0%bit, 0%bit, 0%bit, 1%bit => Numeral.Hexadecimal.Digits.One      rest
    | 0%bit, 0%bit, 1%bit, 0%bit => Numeral.Hexadecimal.Digits.Two      rest
    | 0%bit, 0%bit, 1%bit, 1%bit => Numeral.Hexadecimal.Digits.Three    rest
    | 0%bit, 1%bit, 0%bit, 0%bit => Numeral.Hexadecimal.Digits.Four     rest
    | 0%bit, 1%bit, 0%bit, 1%bit => Numeral.Hexadecimal.Digits.Five     rest
    | 0%bit, 1%bit, 1%bit, 0%bit => Numeral.Hexadecimal.Digits.Six      rest
    | 0%bit, 1%bit, 1%bit, 1%bit => Numeral.Hexadecimal.Digits.Seven    rest
    | 1%bit, 0%bit, 0%bit, 0%bit => Numeral.Hexadecimal.Digits.Eight    rest
    | 1%bit, 0%bit, 0%bit, 1%bit => Numeral.Hexadecimal.Digits.Nine     rest
    | 1%bit, 0%bit, 1%bit, 0%bit => Numeral.Hexadecimal.Digits.Ten      rest
    | 1%bit, 0%bit, 1%bit, 1%bit => Numeral.Hexadecimal.Digits.Eleven   rest
    | 1%bit, 1%bit, 0%bit, 0%bit => Numeral.Hexadecimal.Digits.Twelve   rest
    | 1%bit, 1%bit, 0%bit, 1%bit => Numeral.Hexadecimal.Digits.Thirteen rest
    | 1%bit, 1%bit, 1%bit, 0%bit => Numeral.Hexadecimal.Digits.Fourteen rest
    | 1%bit, 1%bit, 1%bit, 1%bit => Numeral.Hexadecimal.Digits.Fifteen  rest
    end.

Module convert. (* convert *)

Module into. (* convert.into *)

(* [x] as a literal of two hexadecimal digits. *)
(* [Byte -> Numeral.Unsigned] *)
Definition numeral := fun (x : Byte) .
  match x with
  | Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0 =>
      Numeral.Unsigned.Hexadecimal
        (hexadecimal_digit x7 x6 x5 x4
          (hexadecimal_digit x3 x2 x1 x0 Numeral.Hexadecimal.Digits.End))
  end.

End into. (* convert.into *)

Module from. (* convert.from *)

(* [x] with the hexadecimal digits [h] appended, most significant first. *)
(* [Option Byte -> Numeral.Hexadecimal.Digits -> Option Byte] *)
Fixpoint hexadecimal (x : Option Byte) (h : Numeral.Hexadecimal.Digits) : Option Byte :=
  match h with
  | Numeral.Hexadecimal.Digits.End         =>
      x
  | Numeral.Hexadecimal.Digits.Zero h'     =>
      hexadecimal (append_digit x 0 0 0 0) h'
  | Numeral.Hexadecimal.Digits.One h'      =>
      hexadecimal (append_digit x 0 0 0 1) h'
  | Numeral.Hexadecimal.Digits.Two h'      =>
      hexadecimal (append_digit x 0 0 1 0) h'
  | Numeral.Hexadecimal.Digits.Three h'    =>
      hexadecimal (append_digit x 0 0 1 1) h'
  | Numeral.Hexadecimal.Digits.Four h'     =>
      hexadecimal (append_digit x 0 1 0 0) h'
  | Numeral.Hexadecimal.Digits.Five h'     =>
      hexadecimal (append_digit x 0 1 0 1) h'
  | Numeral.Hexadecimal.Digits.Six h'      =>
      hexadecimal (append_digit x 0 1 1 0) h'
  | Numeral.Hexadecimal.Digits.Seven h'    =>
      hexadecimal (append_digit x 0 1 1 1) h'
  | Numeral.Hexadecimal.Digits.Eight h'    =>
      hexadecimal (append_digit x 1 0 0 0) h'
  | Numeral.Hexadecimal.Digits.Nine h'     =>
      hexadecimal (append_digit x 1 0 0 1) h'
  | Numeral.Hexadecimal.Digits.Ten h'      =>
      hexadecimal (append_digit x 1 0 1 0) h'
  | Numeral.Hexadecimal.Digits.Eleven h'   =>
      hexadecimal (append_digit x 1 0 1 1) h'
  | Numeral.Hexadecimal.Digits.Twelve h'   =>
      hexadecimal (append_digit x 1 1 0 0) h'
  | Numeral.Hexadecimal.Digits.Thirteen h' =>
      hexadecimal (append_digit x 1 1 0 1) h'
  | Numeral.Hexadecimal.Digits.Fourteen h' =>
      hexadecimal (append_digit x 1 1 1 0) h'
  | Numeral.Hexadecimal.Digits.Fifteen h'  =>
      hexadecimal (append_digit x 1 1 1 1) h'
  end.

(* A literal in hexadecimal, read as the bits it spells; a decimal one is
 * refused, since a byte is bits and not a number.
 *)
(* [Numeral.Unsigned -> Option Byte] *)
Definition numeral := fun (u : Numeral.Unsigned) .
  match u with
  | Numeral.Unsigned.Decimal _     => None
  | Numeral.Unsigned.Hexadecimal h => convert.from.hexadecimal (Some Zero) h
  end.

End from. (* convert.from *)

End convert. (* convert *)

Local Open Scope jw_byte_scope.

(* Eight equal fields make equal bytes; each law below is its [Bit]
 * counterpart taken field by field through this.
 *)
(* congruence *)
Lemma congruence
  : forall {a7 : Bit} {a6 : Bit} {a5 : Bit} {a4 : Bit}
      {a3 : Bit} {a2 : Bit} {a1 : Bit} {a0 : Bit}
      {b7 : Bit} {b6 : Bit} {b5 : Bit} {b4 : Bit}
      {b3 : Bit} {b2 : Bit} {b1 : Bit} {b0 : Bit},
      a7 = b7 -> a6 = b6 -> a5 = b5 -> a4 = b4 ->
      a3 = b3 -> a2 = b2 -> a1 = b1 -> a0 = b0 ->
      Byte.introduction a7 a6 a5 a4 a3 a2 a1 a0
        = Byte.introduction b7 b6 b5 b4 b3 b2 b1 b0.
Proof.
  intros a7 a6 a5 a4 a3 a2 a1 a0 b7 b6 b5 b4 b3 b2 b1 b0.
  intros e7 e6 e5 e4 e3 e2 e1 e0.
  leibniz &e7, &e6, &e5, &e4, &e3, &e2, &e1, &e0 in |- *.
  quod idem est.
Qed.

Module flipping. (* flipping *)

(* flipping.involution *)
Theorem involution : forall (x : Byte), ~. ~. x = x.
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.flipping.involution &x7) (Bit.flipping.involution &x6)
      (Bit.flipping.involution &x5) (Bit.flipping.involution &x4)
      (Bit.flipping.involution &x3) (Bit.flipping.involution &x2)
      (Bit.flipping.involution &x1) (Bit.flipping.involution &x0)).
Qed.

End flipping. (* flipping *)

Module conjunction. (* conjunction *)

(* conjunction.associativity *)
Theorem associativity
  : forall (x : Byte) (y : Byte) (z : Byte),
      (x &. y) &. z = x &. (y &. z).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.conjunction.associativity &x7 &y7 &z7)
      (Bit.conjunction.associativity &x6 &y6 &z6)
      (Bit.conjunction.associativity &x5 &y5 &z5)
      (Bit.conjunction.associativity &x4 &y4 &z4)
      (Bit.conjunction.associativity &x3 &y3 &z3)
      (Bit.conjunction.associativity &x2 &y2 &z2)
      (Bit.conjunction.associativity &x1 &y1 &z1)
      (Bit.conjunction.associativity &x0 &y0 &z0)).
Qed.

(* conjunction.commutativity *)
Theorem commutativity
  : forall (x : Byte) (y : Byte), x &. y = y &. x.
Proof.
  intros x y.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.conjunction.commutativity &x7 &y7)
      (Bit.conjunction.commutativity &x6 &y6)
      (Bit.conjunction.commutativity &x5 &y5)
      (Bit.conjunction.commutativity &x4 &y4)
      (Bit.conjunction.commutativity &x3 &y3)
      (Bit.conjunction.commutativity &x2 &y2)
      (Bit.conjunction.commutativity &x1 &y1)
      (Bit.conjunction.commutativity &x0 &y0)).
Qed.

(* conjunction.identity *)
Theorem identity
  : forall (x : Byte), (~. Zero &. x = x) /\ (x &. ~. Zero = x).
Proof.
  intros x.
  divide et impera.
  - match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    simpl in |- *.
    quod idem est.
  - leibniz (conjunction.commutativity &x (~. Zero)) in |- *.
    match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    simpl in |- *.
    quod idem est.
Qed.

(* conjunction.idempotence *)
Theorem idempotence : forall (x : Byte), x &. x = x.
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.conjunction.idempotence &x7)
      (Bit.conjunction.idempotence &x6)
      (Bit.conjunction.idempotence &x5)
      (Bit.conjunction.idempotence &x4)
      (Bit.conjunction.idempotence &x3)
      (Bit.conjunction.idempotence &x2)
      (Bit.conjunction.idempotence &x1)
      (Bit.conjunction.idempotence &x0)).
Qed.

Module left. (* conjunction.left *)

Module distributivity. (* conjunction.left.distributivity *)

Module over. (* conjunction.left.distributivity.over *)

(* conjunction.left.distributivity.over.sejunction *)
Theorem sejunction
  : forall (x : Byte) (y : Byte) (z : Byte),
      x &. (y ^. z) = (x &. y) ^. (x &. z).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.conjunction.left.distributivity.over.sejunction &x7 &y7 &z7)
      (Bit.conjunction.left.distributivity.over.sejunction &x6 &y6 &z6)
      (Bit.conjunction.left.distributivity.over.sejunction &x5 &y5 &z5)
      (Bit.conjunction.left.distributivity.over.sejunction &x4 &y4 &z4)
      (Bit.conjunction.left.distributivity.over.sejunction &x3 &y3 &z3)
      (Bit.conjunction.left.distributivity.over.sejunction &x2 &y2 &z2)
      (Bit.conjunction.left.distributivity.over.sejunction &x1 &y1 &z1)
      (Bit.conjunction.left.distributivity.over.sejunction &x0 &y0 &z0)).
Qed.

End over. (* conjunction.left.distributivity.over *)

End distributivity. (* conjunction.left.distributivity *)

End left. (* conjunction.left *)

Module right. (* conjunction.right *)

Module distributivity. (* conjunction.right.distributivity *)

Module over. (* conjunction.right.distributivity.over *)

(* conjunction.right.distributivity.over.sejunction *)
Theorem sejunction
  : forall (x : Byte) (y : Byte) (z : Byte),
      (y ^. z) &. x = (y &. x) ^. (z &. x).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.conjunction.right.distributivity.over.sejunction &x7 &y7 &z7)
      (Bit.conjunction.right.distributivity.over.sejunction &x6 &y6 &z6)
      (Bit.conjunction.right.distributivity.over.sejunction &x5 &y5 &z5)
      (Bit.conjunction.right.distributivity.over.sejunction &x4 &y4 &z4)
      (Bit.conjunction.right.distributivity.over.sejunction &x3 &y3 &z3)
      (Bit.conjunction.right.distributivity.over.sejunction &x2 &y2 &z2)
      (Bit.conjunction.right.distributivity.over.sejunction &x1 &y1 &z1)
      (Bit.conjunction.right.distributivity.over.sejunction &x0 &y0 &z0)).
Qed.

End over. (* conjunction.right.distributivity.over *)

End distributivity. (* conjunction.right.distributivity *)

End right. (* conjunction.right *)

Module distributivity. (* conjunction.distributivity *)

Module over. (* conjunction.distributivity.over *)

(* conjunction.distributivity.over.sejunction *)
Theorem sejunction
  : forall (x : Byte) (y : Byte) (z : Byte),
      (x &. (y ^. z) = (x &. y) ^. (x &. z))
    /\ ((y ^. z) &. x = (y &. x) ^. (z &. x)).
Proof.
  intros x y z.
  divide et impera.
  - ipso (conjunction.left.distributivity.over.sejunction  &x &y &z).
  - ipso (conjunction.right.distributivity.over.sejunction &x &y &z).
Qed.

End over. (* conjunction.distributivity.over *)

End distributivity. (* conjunction.distributivity *)

End conjunction. (* conjunction *)

Module disjunction. (* disjunction *)

(* disjunction.associativity *)
Theorem associativity
  : forall (x : Byte) (y : Byte) (z : Byte),
      (x |. y) |. z = x |. (y |. z).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.disjunction.associativity &x7 &y7 &z7)
      (Bit.disjunction.associativity &x6 &y6 &z6)
      (Bit.disjunction.associativity &x5 &y5 &z5)
      (Bit.disjunction.associativity &x4 &y4 &z4)
      (Bit.disjunction.associativity &x3 &y3 &z3)
      (Bit.disjunction.associativity &x2 &y2 &z2)
      (Bit.disjunction.associativity &x1 &y1 &z1)
      (Bit.disjunction.associativity &x0 &y0 &z0)).
Qed.

(* disjunction.commutativity *)
Theorem commutativity
  : forall (x : Byte) (y : Byte), x |. y = y |. x.
Proof.
  intros x y.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.disjunction.commutativity &x7 &y7)
      (Bit.disjunction.commutativity &x6 &y6)
      (Bit.disjunction.commutativity &x5 &y5)
      (Bit.disjunction.commutativity &x4 &y4)
      (Bit.disjunction.commutativity &x3 &y3)
      (Bit.disjunction.commutativity &x2 &y2)
      (Bit.disjunction.commutativity &x1 &y1)
      (Bit.disjunction.commutativity &x0 &y0)).
Qed.

(* disjunction.identity *)
Theorem identity
  : forall (x : Byte), (Zero |. x = x) /\ (x |. Zero = x).
Proof.
  intros x.
  divide et impera.
  - match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    simpl in |- *.
    quod idem est.
  - leibniz (disjunction.commutativity &x Zero) in |- *.
    match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    simpl in |- *.
    quod idem est.
Qed.

(* disjunction.idempotence *)
Theorem idempotence : forall (x : Byte), x |. x = x.
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.disjunction.idempotence &x7)
      (Bit.disjunction.idempotence &x6)
      (Bit.disjunction.idempotence &x5)
      (Bit.disjunction.idempotence &x4)
      (Bit.disjunction.idempotence &x3)
      (Bit.disjunction.idempotence &x2)
      (Bit.disjunction.idempotence &x1)
      (Bit.disjunction.idempotence &x0)).
Qed.

End disjunction. (* disjunction *)

Module sejunction. (* sejunction *)

(* sejunction.associativity *)
Theorem associativity
  : forall (x : Byte) (y : Byte) (z : Byte),
      (x ^. y) ^. z = x ^. (y ^. z).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.sejunction.associativity &x7 &y7 &z7)
      (Bit.sejunction.associativity &x6 &y6 &z6)
      (Bit.sejunction.associativity &x5 &y5 &z5)
      (Bit.sejunction.associativity &x4 &y4 &z4)
      (Bit.sejunction.associativity &x3 &y3 &z3)
      (Bit.sejunction.associativity &x2 &y2 &z2)
      (Bit.sejunction.associativity &x1 &y1 &z1)
      (Bit.sejunction.associativity &x0 &y0 &z0)).
Qed.

(* sejunction.commutativity *)
Theorem commutativity
  : forall (x : Byte) (y : Byte), x ^. y = y ^. x.
Proof.
  intros x y.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl in |- *.
  ipso
    (congruence
      (Bit.sejunction.commutativity &x7 &y7)
      (Bit.sejunction.commutativity &x6 &y6)
      (Bit.sejunction.commutativity &x5 &y5)
      (Bit.sejunction.commutativity &x4 &y4)
      (Bit.sejunction.commutativity &x3 &y3)
      (Bit.sejunction.commutativity &x2 &y2)
      (Bit.sejunction.commutativity &x1 &y1)
      (Bit.sejunction.commutativity &x0 &y0)).
Qed.

(* sejunction.identity *)
Theorem identity
  : forall (x : Byte), (Zero ^. x = x) /\ (x ^. Zero = x).
Proof.
  intros x.
  divide et impera.
  - match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    simpl in |- *.
    quod idem est.
  - leibniz (sejunction.commutativity &x Zero) in |- *.
    match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    simpl in |- *.
    quod idem est.
Qed.

(* sejunction.irreflexivity *)
Theorem irreflexivity : forall (x : Byte), x ^. x = Zero.
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  simpl Zero in |- *.
  simpl in |- *.
  ipso
    (congruence
      (Bit.sejunction.irreflexivity &x7) (Bit.sejunction.irreflexivity &x6)
      (Bit.sejunction.irreflexivity &x5) (Bit.sejunction.irreflexivity &x4)
      (Bit.sejunction.irreflexivity &x3) (Bit.sejunction.irreflexivity &x2)
      (Bit.sejunction.irreflexivity &x1) (Bit.sejunction.irreflexivity &x0)).
Qed.

(* sejunction.inverse *)
Theorem inverse
  : forall (x : Byte), (x ^. x = Zero) /\ (x ^. x = Zero).
Proof.
  intros x.
  divide et impera; ipso (sejunction.irreflexivity &x).
Qed.

End sejunction. (* sejunction *)

Module rotation. (* rotation *)

Module left. (* rotation.left *)

(* rotation.left.period *)
Theorem period : forall (x : Byte), rotate.left x 8%n0 = x.
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  simpl in |- *.
  quod idem est.
Qed.

(* rotation.left.inverse *)
Theorem inverse
  : forall (x : Byte) (k : Nat0), rotate.right (rotate.left x k) k = x.
Proof.
  intros x k.
  match &k with | Zero | Positive n end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    extro &x.
    match n with | One | Successor (n' by IH) end per Nat.induction.
    + intros x.
      match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
      simpl in |- *.
      quod idem est.
    + intros x.
      match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
      simpl in |- *.
      leibniz (&IH (Byte.introduction &x6 &x5 &x4 &x3 &x2 &x1 &x0 &x7)) in |- *.
      simpl in |- *.
      quod idem est.
Qed.

End left. (* rotation.left *)

Module right. (* rotation.right *)

(* rotation.right.period *)
Theorem period : forall (x : Byte), rotate.right x 8%n0 = x.
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  simpl in |- *.
  quod idem est.
Qed.

(* rotation.right.inverse *)
Theorem inverse
  : forall (x : Byte) (k : Nat0), rotate.left (rotate.right x k) k = x.
Proof.
  intros x k.
  match &k with | Zero | Positive n end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    match n with | One | Successor (n' by IH) end per Nat.induction.
    + match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
      simpl in |- *.
      quod idem est.
    + simpl in |- *.
      match (rotate.right.nat &x &n') with
      | introduction y7 y6 y5 y4 y3 y2 y1 y0
      end.
      ipso &IH.
Qed.

End right. (* rotation.right *)

End rotation. (* rotation *)

Module equality. (* equality *)

(* equality.reflection *)
Theorem reflection
  : forall (x : Byte) (y : Byte), equal_to x y = true <-> x = y.
Proof.
  intros x y.
  divide et impera.
  - intro e.
    match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
    match &y with | y7 y6 y5 y4 y3 y2 y1 y0 end.
    simpl in &e.
    modus aequans (Bool.conjunction.truth.specification _ _), &e |- s7.
    match &s7 with | e7 r7 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r7 |- s6.
    match &s6 with | e6 r6 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r6 |- s5.
    match &s5 with | e5 r5 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r5 |- s4.
    match &s4 with | e4 r4 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r4 |- s3.
    match &s3 with | e3 r3 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r3 |- s2.
    match &s2 with | e2 r2 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r2 |- s1.
    match &s1 with | e1 e0 end.
    leibniz
      (modus aequans (Bit.equality.reflection &x7 &y7), &e7),
      (modus aequans (Bit.equality.reflection &x6 &y6), &e6),
      (modus aequans (Bit.equality.reflection &x5 &y5), &e5),
      (modus aequans (Bit.equality.reflection &x4 &y4), &e4),
      (modus aequans (Bit.equality.reflection &x3 &y3), &e3),
      (modus aequans (Bit.equality.reflection &x2 &y2), &e2),
      (modus aequans (Bit.equality.reflection &x1 &y1), &e1),
      (modus aequans (Bit.equality.reflection &x0 &y0), &e0)
      in |- *.
    quod idem est.
  - intro e.
    leibniz <- &e in |- *.
    match &x with | x7 x6 x5 x4 x3 x2 x1 x0 end.
    simpl in |- *.
    leibniz
      (modus aequans (Bit.equality.reflection &x7 &x7), (Identity.reflexivity &x7)),
      (modus aequans (Bit.equality.reflection &x6 &x6), (Identity.reflexivity &x6)),
      (modus aequans (Bit.equality.reflection &x5 &x5), (Identity.reflexivity &x5)),
      (modus aequans (Bit.equality.reflection &x4 &x4), (Identity.reflexivity &x4)),
      (modus aequans (Bit.equality.reflection &x3 &x3), (Identity.reflexivity &x3)),
      (modus aequans (Bit.equality.reflection &x2 &x2), (Identity.reflexivity &x2)),
      (modus aequans (Bit.equality.reflection &x1 &x1), (Identity.reflexivity &x1)),
      (modus aequans (Bit.equality.reflection &x0 &x0), (Identity.reflexivity &x0))
      in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End equality. (* equality *)

Instance Byte_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End Byte. (* Byte *)

Abbreviation Byte := Byte.T.

Existing Instance Byte.Byte_comparable.

Export (notations) Byte.

(* A byte is written in hexadecimal under its scope, [0xFF%byte], and a
 * closed one prints the same way, in two digits.
 *)
Number Notation Byte.T Byte.convert.from.numeral Byte.convert.into.numeral
  : jw_byte_scope.

(* Where a [Byte] is expected, a literal or a notation reads in this scope
 * without its [%byte].
 *)
Bind Scope jw_byte_scope with Byte.T.

Instance Byte_and_monoid
  : Monoid Byte.and (Byte.flip Byte.Zero) :=
  {| Monoid.semigroup :=
      {| Semigroup.associativity := Byte.conjunction.associativity |}
   ; Monoid.identity := Byte.conjunction.identity |}.

Instance Byte_or_monoid
  : Monoid Byte.or Byte.Zero :=
  {| Monoid.semigroup :=
      {| Semigroup.associativity := Byte.disjunction.associativity |}
   ; Monoid.identity := Byte.disjunction.identity |}.

Instance Byte_xor_monoid
  : Monoid Byte.xor Byte.Zero :=
  {| Monoid.semigroup :=
      {| Semigroup.associativity := Byte.sejunction.associativity |}
   ; Monoid.identity := Byte.sejunction.identity |}.

Instance Byte_and_commutative
  : Commutative Byte.and :=
  {| Commutative.commutativity := Byte.conjunction.commutativity |}.

Instance Byte_or_commutative
  : Commutative Byte.or :=
  {| Commutative.commutativity := Byte.disjunction.commutativity |}.

Instance Byte_xor_commutative
  : Commutative Byte.xor :=
  {| Commutative.commutativity := Byte.sejunction.commutativity |}.

Instance Byte_and_idempotent
  : Idempotent Byte.and :=
  {| Idempotent.idempotence := Byte.conjunction.idempotence |}.

Instance Byte_or_idempotent
  : Idempotent Byte.or :=
  {| Idempotent.idempotence := Byte.disjunction.idempotence |}.

Instance Byte_xor_group
  : Group Byte.xor Byte.Zero (fun (x : Byte) . x) :=
  {| Group.monoid := Byte_xor_monoid
   ; Group.inverse := Byte.sejunction.inverse |}.

Instance Byte_xor_abelian_group
  : AbelianGroup Byte.xor Byte.Zero (fun (x : Byte) . x) :=
  {| AbelianGroup.group := Byte_xor_group
   ; AbelianGroup.commutative := Byte_xor_commutative |}.

Instance Byte_ring
  : Ring Byte.xor Byte.Zero (fun (x : Byte) . x) Byte.and (Byte.flip Byte.Zero) :=
  {| Ring.abelian_group := Byte_xor_abelian_group
   ; Ring.monoid := Byte_and_monoid
   ; Ring.distributivity := Byte.conjunction.distributivity.over.sejunction |}.
