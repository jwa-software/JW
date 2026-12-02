(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Coding.Machine.Bit.
From JW Require Import Coding.Machine.Byte.
From JW Require Import Coding.Machine.Endian.
From JW Require Import Core.All.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Collection.List.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Literal.Numeral.
From JW Require Import Types.Number.Nat.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Typeclass.Comparable.

Local Unset Elimination Schemes.

Module Word. (* Word *)

Module W16. (* Word.W16 *)

(* Sixteen bits as two bytes, the most significant first. A half word has
 * no byte order of its own; an order comes in only where it is laid out as
 * bytes, by [convert.into.bytes].
 *)
Inductive T : Type :=
  | introduction : Byte -> Byte -> T.

Abbreviation W16 := T.

(* The most significant byte. *)
(* [W16 -> Byte] *)
Definition high_byte := fun (x : W16) .
  match x with
  | Word.W16.introduction h _ => h
  end.

(* The least significant byte. *)
(* [W16 -> Byte] *)
Definition low_byte := fun (x : W16) .
  match x with
  | Word.W16.introduction _ l => l
  end.

(* [W16] *)
Definition Zero := Word.W16.introduction Byte.Zero Byte.Zero.

(* [W16 -> W16] *)
Definition flip := fun (x : W16) .
  Word.W16.introduction (Byte.flip (high_byte x)) (Byte.flip (low_byte x)).

(* The spellings and levels are those of [jw_bit_scope]; [only parsing]
 * keeps goals printing the operations by name.
 *)
Notation "~. x" := (flip x) (only parsing)
  : jw_w16_scope.

(* Byte by byte. *)
(* [W16 -> W16 -> W16] *)
Definition and := fun (x : W16) (y : W16) .
  Word.W16.introduction
    (Byte.and (high_byte x) (high_byte y)) (Byte.and (low_byte x) (low_byte y)).

Notation "x &. y" := (and x y) (only parsing)
  : jw_w16_scope.

(* [W16 -> W16 -> W16] *)
Definition or := fun (x : W16) (y : W16) .
  Word.W16.introduction
    (Byte.or (high_byte x) (high_byte y)) (Byte.or (low_byte x) (low_byte y)).

Notation "x |. y" := (or x y) (only parsing)
  : jw_w16_scope.

(* [W16 -> W16 -> W16] *)
Definition xor := fun (x : W16) (y : W16) .
  Word.W16.introduction
    (Byte.xor (high_byte x) (high_byte y)) (Byte.xor (low_byte x) (low_byte y)).

Notation "x ^. y" := (xor x y) (only parsing)
  : jw_w16_scope.

Module rotate. (* rotate *)

Module left. (* rotate.left *)

(* [k] places toward the most significant end, each bit leaving there coming
 * back at the other; one place first, then [k - 1]. The bit leaving the low
 * byte at its top enters the high byte at its bottom.
 *)
(* rotate.left.nat *)
(* [W16 -> Nat -> W16] *)
Fixpoint nat (x : W16) (k : Nat) : W16 :=
  let y :=
    match x with
    | Word.W16.introduction
        (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
        (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
        Word.W16.introduction
          (Byte.introduction x14 x13 x12 x11 x10 x9 x8 x7)
          (Byte.introduction x6 x5 x4 x3 x2 x1 x0 x15)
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
(* [W16 -> Nat -> W16] *)
Fixpoint nat (x : W16) (k : Nat) : W16 :=
  let y :=
    match k with
    | Nat.One          => x
    | Nat.Successor k' => nat x k'
    end in
  match y with
  | Word.W16.introduction
      (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
      (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      Word.W16.introduction
        (Byte.introduction y0 y15 y14 y13 y12 y11 y10 y9)
        (Byte.introduction y8 y7 y6 y5 y4 y3 y2 y1)
  end.

End right. (* rotate.right *)

(* rotate.left *)
(* [W16 -> Nat0 -> W16] *)
Definition left := fun (x : W16) (k : Nat0) .
  match k with
  | Nat0.Zero       => x
  | Nat0.Positive n => left.nat x n
  end.

(* rotate.right *)
(* [W16 -> Nat0 -> W16] *)
Definition right := fun (x : W16) (k : Nat0) .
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
(* [W16 -> Nat -> W16] *)
Fixpoint nat (x : W16) (k : Nat) : W16 :=
  let y :=
    match x with
    | Word.W16.introduction
        (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
        (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
        Word.W16.introduction
          (Byte.introduction x14 x13 x12 x11 x10 x9 x8 x7)
          (Byte.introduction x6 x5 x4 x3 x2 x1 x0 0)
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
(* [W16 -> Nat -> W16] *)
Fixpoint nat (x : W16) (k : Nat) : W16 :=
  let y :=
    match x with
    | Word.W16.introduction
        (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
        (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
        Word.W16.introduction
          (Byte.introduction 0 x15 x14 x13 x12 x11 x10 x9)
          (Byte.introduction x8 x7 x6 x5 x4 x3 x2 x1)
    end in
  match k with
  | Nat.One          => y
  | Nat.Successor k' => nat y k'
  end.

End right. (* shift.right *)

(* shift.left *)
(* [W16 -> Nat0 -> W16] *)
Definition left := fun (x : W16) (k : Nat0) .
  match k with
  | Nat0.Zero       => x
  | Nat0.Positive n => left.nat x n
  end.

(* shift.right *)
(* [W16 -> Nat0 -> W16] *)
Definition right := fun (x : W16) (k : Nat0) .
  match k with
  | Nat0.Zero       => x
  | Nat0.Positive n => right.nat x n
  end.

End shift. (* shift *)

(* [x] with the four bits of a hexadecimal digit shifted in at the least
 * significant end, or [None] when that would push a 1 out at the other, so
 * that a literal past four significant digits is refused.
 *)
(* [Option W16 -> Bit -> Bit -> Bit -> Bit -> Option W16] *)
Definition append_digit := fun (x : Option W16) (d3 : Bit) (d2 : Bit) (d1 : Bit) (d0 : Bit) .
  match x with
  | Some
      (Word.W16.introduction
        (Byte.introduction 0 0 0 0 x11 x10 x9 x8)
        (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0)) =>
      Some
        (Word.W16.introduction
          (Byte.introduction x11 x10 x9 x8 x7 x6 x5 x4)
          (Byte.introduction x3 x2 x1 x0 d3 d2 d1 d0))
  | _ => None
  end.

Module convert. (* convert *)

Module into. (* convert.into *)

(* The two bytes as the order [e] lays them out: the least significant first
 * when it is little-endian, the most significant first when it is big.
 *)
(* convert.into.bytes *)
(* [Endian -> W16 -> List Byte] *)
Definition bytes := fun (e : Endian) (x : W16) .
  match e with
  | Endian.Little => List.Cons (low_byte x) (List.Cons (high_byte x) List.Nil)
  | Endian.Big    => List.Cons (high_byte x) (List.Cons (low_byte x) List.Nil)
  end.

(* [x] as a literal of four hexadecimal digits, the high byte's first. *)
(* convert.into.numeral *)
(* [W16 -> Numeral.Unsigned] *)
Definition numeral := fun (x : W16) .
  match x with
  | Word.W16.introduction
      (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      Numeral.Unsigned.Hexadecimal
        (Byte.hexadecimal_digit x15 x14 x13 x12
          (Byte.hexadecimal_digit x11 x10 x9 x8
            (Byte.hexadecimal_digit x7 x6 x5 x4
              (Byte.hexadecimal_digit x3 x2 x1 x0 Numeral.Hexadecimal.Digits.End))))
  end.

End into. (* convert.into *)

Module from. (* convert.from *)

(* The half word the bytes of [l] spell in the order [e], or [None] for a
 * list of any length but two.
 *)
(* convert.from.bytes *)
(* [Endian -> List Byte -> Option W16] *)
Definition bytes := fun (e : Endian) (l : List Byte) .
  match e, l with
  | Endian.Little, List.Cons l0 (List.Cons h0 List.Nil) => Some (Word.W16.introduction h0 l0)
  | Endian.Big,    List.Cons h0 (List.Cons l0 List.Nil) => Some (Word.W16.introduction h0 l0)
  | _,             _                                    => None
  end.

(* [x] with the hexadecimal digits [h] appended, most significant first. *)
(* convert.from.hexadecimal *)
(* [Option W16 -> Numeral.Hexadecimal.Digits -> Option W16] *)
Fixpoint hexadecimal (x : Option W16) (h : Numeral.Hexadecimal.Digits) : Option W16 :=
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
 * refused, since a half word is bits and not a number.
 *)
(* convert.from.numeral *)
(* [Numeral.Unsigned -> Option W16] *)
Definition numeral := fun (u : Numeral.Unsigned) .
  match u with
  | Numeral.Unsigned.Decimal _     => None
  | Numeral.Unsigned.Hexadecimal h => convert.from.hexadecimal (Some Zero) h
  end.

End from. (* convert.from *)

End convert. (* convert *)

(* The same two bytes. *)
(* [W16 -> W16 -> Bool] *)
Definition equal_to := fun (x : W16) (y : W16) .
  (Byte.equal_to (high_byte x) (high_byte y) && Byte.equal_to (low_byte x) (low_byte y))%bool.

Local Open Scope jw_w16_scope.

(* Two equal bytes in each place make equal half words; each law below is
 * its [Byte] counterpart taken byte by byte through this.
 *)
(* congruence *)
Lemma congruence
  : forall {a1 : Byte} {a0 : Byte} {b1 : Byte} {b0 : Byte},
      a1 = b1 -> a0 = b0 -> Word.W16.introduction a1 a0 = Word.W16.introduction b1 b0.
Proof.
  intros a1 a0 b1 b0 e1 e0.
  leibniz &e1, &e0 in |- *.
  quod idem est.
Qed.

Module flipping. (* flipping *)

(* flipping.involution *)
Theorem involution : forall (x : W16), ~. ~. x = x.
Proof.
  intros x.
  match &x with | introduction x1 x0 end.
  ipso (congruence (Byte.flipping.involution &x1) (Byte.flipping.involution &x0)).
Qed.

End flipping. (* flipping *)

Module conjunction. (* conjunction *)

(* conjunction.associativity *)
Theorem associativity
  : forall (x : W16) (y : W16) (z : W16),
      (x &. y) &. z = x &. (y &. z).
Proof.
  intros x y z.
  match &x with | introduction x1 x0 end.
  match &y with | introduction y1 y0 end.
  match &z with | introduction z1 z0 end.
  ipso
    (congruence
      (Byte.conjunction.associativity &x1 &y1 &z1)
      (Byte.conjunction.associativity &x0 &y0 &z0)).
Qed.

(* conjunction.commutativity *)
Theorem commutativity
  : forall (x : W16) (y : W16), x &. y = y &. x.
Proof.
  intros x y.
  match &x with | introduction x1 x0 end.
  match &y with | introduction y1 y0 end.
  ipso
    (congruence
      (Byte.conjunction.commutativity &x1 &y1)
      (Byte.conjunction.commutativity &x0 &y0)).
Qed.

(* conjunction.identity *)
Theorem identity
  : forall (x : W16), (~. Zero &. x = x) /\ (x &. ~. Zero = x).
Proof.
  intros x.
  match &x with | introduction x1 x0 end.
  match (Byte.conjunction.identity &x1) with | left1 right1 end.
  match (Byte.conjunction.identity &x0) with | left0 right0 end.
  divide et impera.
  - ipso (congruence &left1 &left0).
  - ipso (congruence &right1 &right0).
Qed.

Module left. (* conjunction.left *)

Module distributivity. (* conjunction.left.distributivity *)

Module over. (* conjunction.left.distributivity.over *)

(* conjunction.left.distributivity.over.sejunction *)
Theorem sejunction
  : forall (x : W16) (y : W16) (z : W16),
      x &. (y ^. z) = (x &. y) ^. (x &. z).
Proof.
  intros x y z.
  match &x with | introduction x1 x0 end.
  match &y with | introduction y1 y0 end.
  match &z with | introduction z1 z0 end.
  ipso
    (congruence
      (Byte.conjunction.left.distributivity.over.sejunction &x1 &y1 &z1)
      (Byte.conjunction.left.distributivity.over.sejunction &x0 &y0 &z0)).
Qed.

End over. (* conjunction.left.distributivity.over *)

End distributivity. (* conjunction.left.distributivity *)

End left. (* conjunction.left *)

Module right. (* conjunction.right *)

Module distributivity. (* conjunction.right.distributivity *)

Module over. (* conjunction.right.distributivity.over *)

(* conjunction.right.distributivity.over.sejunction *)
Theorem sejunction
  : forall (x : W16) (y : W16) (z : W16),
      (y ^. z) &. x = (y &. x) ^. (z &. x).
Proof.
  intros x y z.
  match &x with | introduction x1 x0 end.
  match &y with | introduction y1 y0 end.
  match &z with | introduction z1 z0 end.
  ipso
    (congruence
      (Byte.conjunction.right.distributivity.over.sejunction &x1 &y1 &z1)
      (Byte.conjunction.right.distributivity.over.sejunction &x0 &y0 &z0)).
Qed.

End over. (* conjunction.right.distributivity.over *)

End distributivity. (* conjunction.right.distributivity *)

End right. (* conjunction.right *)

Module distributivity. (* conjunction.distributivity *)

Module over. (* conjunction.distributivity.over *)

(* conjunction.distributivity.over.sejunction *)
Theorem sejunction
  : forall (x : W16) (y : W16) (z : W16),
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
  : forall (x : W16) (y : W16) (z : W16),
      (x |. y) |. z = x |. (y |. z).
Proof.
  intros x y z.
  match &x with | introduction x1 x0 end.
  match &y with | introduction y1 y0 end.
  match &z with | introduction z1 z0 end.
  ipso
    (congruence
      (Byte.disjunction.associativity &x1 &y1 &z1)
      (Byte.disjunction.associativity &x0 &y0 &z0)).
Qed.

(* disjunction.commutativity *)
Theorem commutativity
  : forall (x : W16) (y : W16), x |. y = y |. x.
Proof.
  intros x y.
  match &x with | introduction x1 x0 end.
  match &y with | introduction y1 y0 end.
  ipso
    (congruence
      (Byte.disjunction.commutativity &x1 &y1)
      (Byte.disjunction.commutativity &x0 &y0)).
Qed.

(* disjunction.identity *)
Theorem identity
  : forall (x : W16), (Zero |. x = x) /\ (x |. Zero = x).
Proof.
  intros x.
  match &x with | introduction x1 x0 end.
  match (Byte.disjunction.identity &x1) with | left1 right1 end.
  match (Byte.disjunction.identity &x0) with | left0 right0 end.
  divide et impera.
  - ipso (congruence &left1 &left0).
  - ipso (congruence &right1 &right0).
Qed.

End disjunction. (* disjunction *)

Module sejunction. (* sejunction *)

(* sejunction.associativity *)
Theorem associativity
  : forall (x : W16) (y : W16) (z : W16),
      (x ^. y) ^. z = x ^. (y ^. z).
Proof.
  intros x y z.
  match &x with | introduction x1 x0 end.
  match &y with | introduction y1 y0 end.
  match &z with | introduction z1 z0 end.
  ipso
    (congruence
      (Byte.sejunction.associativity &x1 &y1 &z1)
      (Byte.sejunction.associativity &x0 &y0 &z0)).
Qed.

(* sejunction.commutativity *)
Theorem commutativity
  : forall (x : W16) (y : W16), x ^. y = y ^. x.
Proof.
  intros x y.
  match &x with | introduction x1 x0 end.
  match &y with | introduction y1 y0 end.
  ipso
    (congruence
      (Byte.sejunction.commutativity &x1 &y1)
      (Byte.sejunction.commutativity &x0 &y0)).
Qed.

(* sejunction.identity *)
Theorem identity
  : forall (x : W16), (Zero ^. x = x) /\ (x ^. Zero = x).
Proof.
  intros x.
  match &x with | introduction x1 x0 end.
  match (Byte.sejunction.identity &x1) with | left1 right1 end.
  match (Byte.sejunction.identity &x0) with | left0 right0 end.
  divide et impera.
  - ipso (congruence &left1 &left0).
  - ipso (congruence &right1 &right0).
Qed.

(* sejunction.irreflexivity *)
Theorem irreflexivity : forall (x : W16), x ^. x = Zero.
Proof.
  intros x.
  match &x with | introduction x1 x0 end.
  ipso
    (congruence
      (Byte.sejunction.irreflexivity &x1) (Byte.sejunction.irreflexivity &x0)).
Qed.

End sejunction. (* sejunction *)

Module rotation. (* rotation *)

Module left. (* rotation.left *)

(* rotation.left.period *)
Theorem period : forall (x : W16), rotate.left x 16%n0 = x.
Proof.
  intros x.
  match &x with | introduction b1 b0 end.
  match &b1 with | introduction p7 p6 p5 p4 p3 p2 p1 p0 end.
  match &b0 with | introduction q7 q6 q5 q4 q3 q2 q1 q0 end.
  simpl in |- *.
  quod idem est.
Qed.

(* rotation.left.inverse *)
Theorem inverse
  : forall (x : W16) (k : Nat0), rotate.right (rotate.left x k) k = x.
Proof.
  intros x k.
  match &k with | Zero | Positive n end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    extro &x.
    match n with | One | Successor (n' by IH) end per Nat.induction.
    + intros x.
      match &x with | introduction b1 b0 end.
      match &b1 with | introduction p7 p6 p5 p4 p3 p2 p1 p0 end.
      match &b0 with | introduction q7 q6 q5 q4 q3 q2 q1 q0 end.
      simpl in |- *.
      quod idem est.
    + intros x.
      match &x with | introduction b1 b0 end.
      match &b1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
      match &b0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
      simpl in |- *.
      leibniz
        (&IH
          (Word.W16.introduction
            (Byte.introduction &x14 &x13 &x12 &x11 &x10 &x9 &x8 &x7)
            (Byte.introduction &x6 &x5 &x4 &x3 &x2 &x1 &x0 &x15)))
        in |- *.
      simpl in |- *.
      quod idem est.
Qed.

End left. (* rotation.left *)

Module right. (* rotation.right *)

(* rotation.right.period *)
Theorem period : forall (x : W16), rotate.right x 16%n0 = x.
Proof.
  intros x.
  match &x with | introduction b1 b0 end.
  match &b1 with | introduction p7 p6 p5 p4 p3 p2 p1 p0 end.
  match &b0 with | introduction q7 q6 q5 q4 q3 q2 q1 q0 end.
  simpl in |- *.
  quod idem est.
Qed.

(* rotation.right.inverse *)
Theorem inverse
  : forall (x : W16) (k : Nat0), rotate.left (rotate.right x k) k = x.
Proof.
  intros x k.
  match &k with | Zero | Positive n end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    match n with | One | Successor (n' by IH) end per Nat.induction.
    + match &x with | introduction b1 b0 end.
      match &b1 with | introduction p7 p6 p5 p4 p3 p2 p1 p0 end.
      match &b0 with | introduction q7 q6 q5 q4 q3 q2 q1 q0 end.
      simpl in |- *.
      quod idem est.
    + simpl in |- *.
      match (rotate.right.nat &x &n') with | introduction b1 b0 end.
      match &b1 with | introduction p7 p6 p5 p4 p3 p2 p1 p0 end.
      match &b0 with | introduction q7 q6 q5 q4 q3 q2 q1 q0 end.
      ipso &IH.
Qed.

End right. (* rotation.right *)

End rotation. (* rotation *)

Module conversion. (* conversion *)

Module bytes. (* conversion.bytes *)

(* Laid out as bytes in either order and read back in the same order, a half
 * word comes back unchanged.
 *)
(* conversion.bytes.section *)
Theorem section
  : forall (e : Endian) (x : W16), convert.from.bytes e (convert.into.bytes e x) = Some x.
Proof.
  intros e x.
  match &x with | introduction x1 x0 end.
  match &e with | Little | Big end; simpl in |- *; quod idem est.
Qed.

End bytes. (* conversion.bytes *)

End conversion. (* conversion *)

Module equality. (* equality *)

(* equality.reflection *)
Theorem reflection
  : forall (x : W16) (y : W16), equal_to x y = true <-> x = y.
Proof.
  intros x y.
  divide et impera.
  - intro e.
    match &x with | introduction x1 x0 end.
    match &y with | introduction y1 y0 end.
    simpl equal_to, high_byte, low_byte in &e.
    modus aequans (Bool.conjunction.truth.specification _ _), &e |- s.
    match &s with | e1 e0 end.
    ipso
      (congruence
        (modus aequans (Byte.equality.reflection &x1 &y1), &e1)
        (modus aequans (Byte.equality.reflection &x0 &y0), &e0)).
  - intro e.
    leibniz <- &e in |- *.
    match &x with | introduction x1 x0 end.
    simpl equal_to, high_byte, low_byte in |- *.
    leibniz
      (modus aequans (Byte.equality.reflection &x1 &x1), (Identity.reflexivity &x1)),
      (modus aequans (Byte.equality.reflection &x0 &x0), (Identity.reflexivity &x0))
      in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End equality. (* equality *)

Instance W16_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End W16. (* Word.W16 *)

Abbreviation W16 := W16.T.

End Word. (* Word *)

Existing Instance Word.W16.W16_comparable.

Export (notations) Word.W16.

(* A half word is written in hexadecimal, most significant digit first, and
 * prints back the same way, in four digits: [0x1234%w16] has the high byte
 * [0x12] and the low byte [0x34].
 *)
Number Notation Word.W16.T Word.W16.convert.from.numeral Word.W16.convert.into.numeral
  : jw_w16_scope.

(* Where a [W16] is expected, a literal or a notation reads in this scope
 * without its [%w16].
 *)
Bind Scope jw_w16_scope with Word.W16.T.
