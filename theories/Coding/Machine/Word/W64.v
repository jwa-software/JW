(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Coding.Machine.Bit.
From JW Require Import Coding.Machine.Byte.
From JW Require Import Coding.Machine.Endian.
From JW Require Import Coding.Machine.Word.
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

Module W64. (* Word.W64 *)

(* Sixty-four bits as eight bytes, the most significant first. A double word
 * has no byte order of its own; an order comes in only where it is laid out
 * as bytes, by [convert.into.bytes].
 *)
Inductive T : Type :=
  | introduction : Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> T.

Abbreviation W64 := T.

(* The most significant byte; [byte6] to [byte0] follow down in
 * significance.
 *)
(* [W64 -> Byte] *)
Definition byte7 := fun (x : W64) .
  match x with
  | Word.W64.introduction b7 _ _ _ _ _ _ _ => b7
  end.

(* [W64 -> Byte] *)
Definition byte6 := fun (x : W64) .
  match x with
  | Word.W64.introduction _ b6 _ _ _ _ _ _ => b6
  end.

(* [W64 -> Byte] *)
Definition byte5 := fun (x : W64) .
  match x with
  | Word.W64.introduction _ _ b5 _ _ _ _ _ => b5
  end.

(* [W64 -> Byte] *)
Definition byte4 := fun (x : W64) .
  match x with
  | Word.W64.introduction _ _ _ b4 _ _ _ _ => b4
  end.

(* [W64 -> Byte] *)
Definition byte3 := fun (x : W64) .
  match x with
  | Word.W64.introduction _ _ _ _ b3 _ _ _ => b3
  end.

(* [W64 -> Byte] *)
Definition byte2 := fun (x : W64) .
  match x with
  | Word.W64.introduction _ _ _ _ _ b2 _ _ => b2
  end.

(* [W64 -> Byte] *)
Definition byte1 := fun (x : W64) .
  match x with
  | Word.W64.introduction _ _ _ _ _ _ b1 _ => b1
  end.

(* [W64 -> Byte] *)
Definition byte0 := fun (x : W64) .
  match x with
  | Word.W64.introduction _ _ _ _ _ _ _ b0 => b0
  end.

(* [W64] *)
Definition Zero :=
  Word.W64.introduction
    Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero.

(* [W64 -> W64] *)
Definition flip := fun (x : W64) .
  Word.W64.introduction
    (Byte.flip (byte7 x)) (Byte.flip (byte6 x)) (Byte.flip (byte5 x)) (Byte.flip (byte4 x))
    (Byte.flip (byte3 x)) (Byte.flip (byte2 x)) (Byte.flip (byte1 x)) (Byte.flip (byte0 x)).

(* The spellings and levels are those of [jw_bit_scope]; [only parsing]
 * keeps goals printing the operations by name.
 *)
Notation "~. x" := (flip x) (only parsing)
  : jw_w64_scope.

(* Byte by byte. *)
(* [W64 -> W64 -> W64] *)
Definition and := fun (x : W64) (y : W64) .
  Word.W64.introduction
    (Byte.and (byte7 x) (byte7 y)) (Byte.and (byte6 x) (byte6 y))
    (Byte.and (byte5 x) (byte5 y)) (Byte.and (byte4 x) (byte4 y))
    (Byte.and (byte3 x) (byte3 y)) (Byte.and (byte2 x) (byte2 y))
    (Byte.and (byte1 x) (byte1 y)) (Byte.and (byte0 x) (byte0 y)).

Notation "x &. y" := (and x y) (only parsing)
  : jw_w64_scope.

(* [W64 -> W64 -> W64] *)
Definition or := fun (x : W64) (y : W64) .
  Word.W64.introduction
    (Byte.or (byte7 x) (byte7 y)) (Byte.or (byte6 x) (byte6 y))
    (Byte.or (byte5 x) (byte5 y)) (Byte.or (byte4 x) (byte4 y))
    (Byte.or (byte3 x) (byte3 y)) (Byte.or (byte2 x) (byte2 y))
    (Byte.or (byte1 x) (byte1 y)) (Byte.or (byte0 x) (byte0 y)).

Notation "x |. y" := (or x y) (only parsing)
  : jw_w64_scope.

(* [W64 -> W64 -> W64] *)
Definition xor := fun (x : W64) (y : W64) .
  Word.W64.introduction
    (Byte.xor (byte7 x) (byte7 y)) (Byte.xor (byte6 x) (byte6 y))
    (Byte.xor (byte5 x) (byte5 y)) (Byte.xor (byte4 x) (byte4 y))
    (Byte.xor (byte3 x) (byte3 y)) (Byte.xor (byte2 x) (byte2 y))
    (Byte.xor (byte1 x) (byte1 y)) (Byte.xor (byte0 x) (byte0 y)).

Notation "x ^. y" := (xor x y) (only parsing)
  : jw_w64_scope.

Module rotate. (* rotate *)

Module left. (* rotate.left *)

(* [k] places toward the most significant end, each bit leaving there coming
 * back at the other; one place first, then [k - 1]. The bit leaving each
 * byte at its top enters the next byte up at its bottom. The step takes its
 * argument apart once, by one pattern: through [byte7] to [byte0] it would
 * do so eight times, and [simpl] would copy the previous step into each.
 *)
(* rotate.left.nat *)
(* [W64 -> Nat -> W64] *)
Fixpoint nat (x : W64) (k : Nat) : W64 :=
  let y :=
    match x with
    | Word.W64.introduction
        (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
        (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
        (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
        (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
        (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
        (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
        (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
        (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
        Word.W64.introduction
          (Byte.introduction x62 x61 x60 x59 x58 x57 x56 x55)
          (Byte.introduction x54 x53 x52 x51 x50 x49 x48 x47)
          (Byte.introduction x46 x45 x44 x43 x42 x41 x40 x39)
          (Byte.introduction x38 x37 x36 x35 x34 x33 x32 x31)
          (Byte.introduction x30 x29 x28 x27 x26 x25 x24 x23)
          (Byte.introduction x22 x21 x20 x19 x18 x17 x16 x15)
          (Byte.introduction x14 x13 x12 x11 x10 x9 x8 x7)
          (Byte.introduction x6 x5 x4 x3 x2 x1 x0 x63)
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
(* [W64 -> Nat -> W64] *)
Fixpoint nat (x : W64) (k : Nat) : W64 :=
  let y :=
    match k with
    | Nat.One          => x
    | Nat.Successor k' => nat x k'
    end in
  match y with
  | Word.W64.introduction
      (Byte.introduction y63 y62 y61 y60 y59 y58 y57 y56)
      (Byte.introduction y55 y54 y53 y52 y51 y50 y49 y48)
      (Byte.introduction y47 y46 y45 y44 y43 y42 y41 y40)
      (Byte.introduction y39 y38 y37 y36 y35 y34 y33 y32)
      (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
      (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
      (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
      (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      Word.W64.introduction
        (Byte.introduction y0 y63 y62 y61 y60 y59 y58 y57)
        (Byte.introduction y56 y55 y54 y53 y52 y51 y50 y49)
        (Byte.introduction y48 y47 y46 y45 y44 y43 y42 y41)
        (Byte.introduction y40 y39 y38 y37 y36 y35 y34 y33)
        (Byte.introduction y32 y31 y30 y29 y28 y27 y26 y25)
        (Byte.introduction y24 y23 y22 y21 y20 y19 y18 y17)
        (Byte.introduction y16 y15 y14 y13 y12 y11 y10 y9)
        (Byte.introduction y8 y7 y6 y5 y4 y3 y2 y1)
  end.

End right. (* rotate.right *)

(* rotate.left *)
(* [W64 -> Nat0 -> W64] *)
Definition left := fun (x : W64) (k : Nat0) .
  match k with
  | Nat0.Zero       => x
  | Nat0.Positive n => left.nat x n
  end.

(* rotate.right *)
(* [W64 -> Nat0 -> W64] *)
Definition right := fun (x : W64) (k : Nat0) .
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
(* [W64 -> Nat -> W64] *)
Fixpoint nat (x : W64) (k : Nat) : W64 :=
  let y :=
    match x with
    | Word.W64.introduction
        (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
        (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
        (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
        (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
        (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
        (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
        (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
        (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
        Word.W64.introduction
          (Byte.introduction x62 x61 x60 x59 x58 x57 x56 x55)
          (Byte.introduction x54 x53 x52 x51 x50 x49 x48 x47)
          (Byte.introduction x46 x45 x44 x43 x42 x41 x40 x39)
          (Byte.introduction x38 x37 x36 x35 x34 x33 x32 x31)
          (Byte.introduction x30 x29 x28 x27 x26 x25 x24 x23)
          (Byte.introduction x22 x21 x20 x19 x18 x17 x16 x15)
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
(* [W64 -> Nat -> W64] *)
Fixpoint nat (x : W64) (k : Nat) : W64 :=
  let y :=
    match x with
    | Word.W64.introduction
        (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
        (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
        (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
        (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
        (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
        (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
        (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
        (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
        Word.W64.introduction
          (Byte.introduction 0 x63 x62 x61 x60 x59 x58 x57)
          (Byte.introduction x56 x55 x54 x53 x52 x51 x50 x49)
          (Byte.introduction x48 x47 x46 x45 x44 x43 x42 x41)
          (Byte.introduction x40 x39 x38 x37 x36 x35 x34 x33)
          (Byte.introduction x32 x31 x30 x29 x28 x27 x26 x25)
          (Byte.introduction x24 x23 x22 x21 x20 x19 x18 x17)
          (Byte.introduction x16 x15 x14 x13 x12 x11 x10 x9)
          (Byte.introduction x8 x7 x6 x5 x4 x3 x2 x1)
    end in
  match k with
  | Nat.One          => y
  | Nat.Successor k' => nat y k'
  end.

End right. (* shift.right *)

(* shift.left *)
(* [W64 -> Nat0 -> W64] *)
Definition left := fun (x : W64) (k : Nat0) .
  match k with
  | Nat0.Zero       => x
  | Nat0.Positive n => left.nat x n
  end.

(* shift.right *)
(* [W64 -> Nat0 -> W64] *)
Definition right := fun (x : W64) (k : Nat0) .
  match k with
  | Nat0.Zero       => x
  | Nat0.Positive n => right.nat x n
  end.

End shift. (* shift *)

(* [x] with the four bits of a hexadecimal digit shifted in at the least
 * significant end, or [None] when that would push a 1 out at the other, so
 * that a literal past sixteen significant digits is refused.
 *)
(* [Option W64 -> Bit -> Bit -> Bit -> Bit -> Option W64] *)
Definition append_digit := fun (x : Option W64) (d3 : Bit) (d2 : Bit) (d1 : Bit) (d0 : Bit) .
  match x with
  | Some
      (Word.W64.introduction
        (Byte.introduction 0 0 0 0 x59 x58 x57 x56)
        (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
        (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
        (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
        (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
        (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
        (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
        (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0)) =>
      Some
        (Word.W64.introduction
          (Byte.introduction x59 x58 x57 x56 x55 x54 x53 x52)
          (Byte.introduction x51 x50 x49 x48 x47 x46 x45 x44)
          (Byte.introduction x43 x42 x41 x40 x39 x38 x37 x36)
          (Byte.introduction x35 x34 x33 x32 x31 x30 x29 x28)
          (Byte.introduction x27 x26 x25 x24 x23 x22 x21 x20)
          (Byte.introduction x19 x18 x17 x16 x15 x14 x13 x12)
          (Byte.introduction x11 x10 x9 x8 x7 x6 x5 x4)
          (Byte.introduction x3 x2 x1 x0 d3 d2 d1 d0))
  | _ => None
  end.

Module convert. (* convert *)

Module into. (* convert.into *)

(* The eight bytes as the order [e] lays them out: the least significant
 * first when it is little-endian, the most significant first when it is big.
 *)
(* convert.into.bytes *)
(* [Endian -> W64 -> List Byte] *)
Definition bytes := fun (e : Endian) (x : W64) .
  match e, x with
  | Endian.Little, Word.W64.introduction b7 b6 b5 b4 b3 b2 b1 b0 =>
      List.Cons b0 (List.Cons b1 (List.Cons b2 (List.Cons b3
        (List.Cons b4 (List.Cons b5 (List.Cons b6 (List.Cons b7 List.Nil)))))))
  | Endian.Big,    Word.W64.introduction b7 b6 b5 b4 b3 b2 b1 b0 =>
      List.Cons b7 (List.Cons b6 (List.Cons b5 (List.Cons b4
        (List.Cons b3 (List.Cons b2 (List.Cons b1 (List.Cons b0 List.Nil)))))))
  end.

(* [x] as a literal of sixteen hexadecimal digits, the most significant
 * byte's first.
 *)
(* convert.into.numeral *)
(* [W64 -> Numeral.Unsigned] *)
Definition numeral := fun (x : W64) .
  match x with
  | Word.W64.introduction
      (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
      (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
      (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
      (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
      (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
      (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
      (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      Numeral.Unsigned.Hexadecimal
        (Byte.hexadecimal_digit x63 x62 x61 x60
        (Byte.hexadecimal_digit x59 x58 x57 x56
        (Byte.hexadecimal_digit x55 x54 x53 x52
        (Byte.hexadecimal_digit x51 x50 x49 x48
        (Byte.hexadecimal_digit x47 x46 x45 x44
        (Byte.hexadecimal_digit x43 x42 x41 x40
        (Byte.hexadecimal_digit x39 x38 x37 x36
        (Byte.hexadecimal_digit x35 x34 x33 x32
        (Byte.hexadecimal_digit x31 x30 x29 x28
        (Byte.hexadecimal_digit x27 x26 x25 x24
        (Byte.hexadecimal_digit x23 x22 x21 x20
        (Byte.hexadecimal_digit x19 x18 x17 x16
        (Byte.hexadecimal_digit x15 x14 x13 x12
        (Byte.hexadecimal_digit x11 x10 x9 x8
        (Byte.hexadecimal_digit x7 x6 x5 x4
        (Byte.hexadecimal_digit x3 x2 x1 x0
          Numeral.Hexadecimal.Digits.End))))))))))))))))
  end.

End into. (* convert.into *)

Module from. (* convert.from *)

(* The double word the bytes of [l] spell in the order [e], or [None] for a
 * list of any length but eight.
 *)
(* convert.from.bytes *)
(* [Endian -> List Byte -> Option W64] *)
Definition bytes := fun (e : Endian) (l : List Byte) .
  match e, l with
  | Endian.Little,
      List.Cons b0 (List.Cons b1 (List.Cons b2 (List.Cons b3
        (List.Cons b4 (List.Cons b5 (List.Cons b6 (List.Cons b7 List.Nil))))))) =>
      Some (Word.W64.introduction b7 b6 b5 b4 b3 b2 b1 b0)
  | Endian.Big,
      List.Cons b7 (List.Cons b6 (List.Cons b5 (List.Cons b4
        (List.Cons b3 (List.Cons b2 (List.Cons b1 (List.Cons b0 List.Nil))))))) =>
      Some (Word.W64.introduction b7 b6 b5 b4 b3 b2 b1 b0)
  | _, _ =>
      None
  end.

(* [x] with the hexadecimal digits [h] appended, most significant first. *)
(* convert.from.hexadecimal *)
(* [Option W64 -> Numeral.Hexadecimal.Digits -> Option W64] *)
Fixpoint hexadecimal (x : Option W64) (h : Numeral.Hexadecimal.Digits) : Option W64 :=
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
 * refused, since a double word is bits and not a number.
 *)
(* convert.from.numeral *)
(* [Numeral.Unsigned -> Option W64] *)
Definition numeral := fun (u : Numeral.Unsigned) .
  match u with
  | Numeral.Unsigned.Decimal _     => None
  | Numeral.Unsigned.Hexadecimal h => convert.from.hexadecimal (Some Zero) h
  end.

End from. (* convert.from *)

End convert. (* convert *)

(* The same bytes in the same places. *)
(* [W64 -> W64 -> Bool] *)
Definition equal_to := fun (x : W64) (y : W64) .
  List.equal_to Byte.equal_to (convert.into.bytes Endian.Big x) (convert.into.bytes Endian.Big y).

Local Open Scope jw_w64_scope.

Module rotation. (* rotation *)

Module left. (* rotation.left *)

(* rotation.left.period *)
Theorem period : forall (x : W64), rotate.left x 64%n0 = x.
Proof.
  intros x.
  match &x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
  match &b6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
  match &b5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
  match &b4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
  match &b3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
  match &b2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
  match &b1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
  match &b0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  simpl in |- *.
  quod idem est.
Qed.

(* rotation.left.inverse *)
Theorem inverse
  : forall (x : W64) (k : Nat0), rotate.right (rotate.left x k) k = x.
Proof.
  intros x k.
  match &k with | Zero | Positive n end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    extro &x.
    match n with | One | Successor (n' by IH) end per Nat.induction.
    + intros x.
      match &x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
      match &b7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
      match &b6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
      match &b5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
      match &b4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
      match &b3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
      match &b2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
      match &b1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
      match &b0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
      simpl in |- *.
      quod idem est.
    + intros x.
      match &x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
      match &b7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
      match &b6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
      match &b5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
      match &b4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
      match &b3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
      match &b2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
      match &b1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
      match &b0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
      simpl in |- *.
      leibniz
        (&IH
          (Word.W64.introduction
            (Byte.introduction &x62 &x61 &x60 &x59 &x58 &x57 &x56 &x55)
            (Byte.introduction &x54 &x53 &x52 &x51 &x50 &x49 &x48 &x47)
            (Byte.introduction &x46 &x45 &x44 &x43 &x42 &x41 &x40 &x39)
            (Byte.introduction &x38 &x37 &x36 &x35 &x34 &x33 &x32 &x31)
            (Byte.introduction &x30 &x29 &x28 &x27 &x26 &x25 &x24 &x23)
            (Byte.introduction &x22 &x21 &x20 &x19 &x18 &x17 &x16 &x15)
            (Byte.introduction &x14 &x13 &x12 &x11 &x10 &x9 &x8 &x7)
            (Byte.introduction &x6 &x5 &x4 &x3 &x2 &x1 &x0 &x63)))
        in |- *.
      simpl in |- *.
      quod idem est.
Qed.

End left. (* rotation.left *)

Module right. (* rotation.right *)

(* rotation.right.period *)
Theorem period : forall (x : W64), rotate.right x 64%n0 = x.
Proof.
  intros x.
  match &x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
  match &b6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
  match &b5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
  match &b4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
  match &b3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
  match &b2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
  match &b1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
  match &b0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  simpl in |- *.
  quod idem est.
Qed.

(* rotation.right.inverse *)
Theorem inverse
  : forall (x : W64) (k : Nat0), rotate.left (rotate.right x k) k = x.
Proof.
  intros x k.
  match &k with | Zero | Positive n end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    match n with | One | Successor (n' by IH) end per Nat.induction.
    + match &x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
      match &b7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
      match &b6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
      match &b5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
      match &b4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
      match &b3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
      match &b2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
      match &b1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
      match &b0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
      simpl in |- *.
      quod idem est.
    + simpl in |- *.
      match (rotate.right.nat &x &n') with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
      match &b7 with | introduction x63 x62 x61 x60 x59 x58 x57 x56 end.
      match &b6 with | introduction x55 x54 x53 x52 x51 x50 x49 x48 end.
      match &b5 with | introduction x47 x46 x45 x44 x43 x42 x41 x40 end.
      match &b4 with | introduction x39 x38 x37 x36 x35 x34 x33 x32 end.
      match &b3 with | introduction x31 x30 x29 x28 x27 x26 x25 x24 end.
      match &b2 with | introduction x23 x22 x21 x20 x19 x18 x17 x16 end.
      match &b1 with | introduction x15 x14 x13 x12 x11 x10 x9 x8 end.
      match &b0 with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
      ipso &IH.
Qed.

End right. (* rotation.right *)

End rotation. (* rotation *)

(* [W64] as a [Word.Width]: its operations, each tied to the bytes by
 * computation, and its rotation laws above. [Word.Laws] gives the laws of
 * the operations from these.
 *)
Module Width <: Word.Width.

Definition T := T.
Definition bits := 64%n0.
Definition Zero := Zero.
Definition flip := flip.
Definition and := and.
Definition or := or.
Definition xor := xor.

Module rotate. (* Width.rotate *)

Definition left := rotate.left.
Definition right := rotate.right.

End rotate. (* Width.rotate *)

Module shift. (* Width.shift *)

Definition left := shift.left.
Definition right := shift.right.

End shift. (* Width.shift *)

Module convert. (* Width.convert *)

Module into. (* Width.convert.into *)

Definition bytes := convert.into.bytes.

End into. (* Width.convert.into *)

Module from. (* Width.convert.from *)

Definition bytes := convert.from.bytes.

End from. (* Width.convert.from *)

End convert. (* Width.convert *)

Definition equal_to := equal_to.

Module conversion. (* Width.conversion *)

Module bytes. (* Width.conversion.bytes *)

(* Width.conversion.bytes.section *)
Theorem section
  : forall (e : Endian) (x : T), convert.from.bytes e (convert.into.bytes e x) = Some x.
Proof.
  intros e x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &e with | Little | Big end; ipso (Identity.reflexivity _).
Qed.

End bytes. (* Width.conversion.bytes *)

(* Width.conversion.zero *)
Theorem zero
  : forall (e : Endian) (x : T),
      convert.into.bytes e Zero = List.map (fun (b : Byte) . Byte.Zero) (convert.into.bytes e x).
Proof.
  intros e x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &e with | Little | Big end; ipso (Identity.reflexivity _).
Qed.

(* Width.conversion.flipping *)
Theorem flipping
  : forall (e : Endian) (x : T),
      convert.into.bytes e (flip x) = List.map Byte.flip (convert.into.bytes e x).
Proof.
  intros e x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &e with | Little | Big end; ipso (Identity.reflexivity _).
Qed.

(* Width.conversion.conjunction *)
Theorem conjunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (and x y)
      = List.zip_with Byte.and (convert.into.bytes e x) (convert.into.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &e with | Little | Big end; ipso (Identity.reflexivity _).
Qed.

(* Width.conversion.disjunction *)
Theorem disjunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (or x y)
      = List.zip_with Byte.or (convert.into.bytes e x) (convert.into.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &e with | Little | Big end; ipso (Identity.reflexivity _).
Qed.

(* Width.conversion.sejunction *)
Theorem sejunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (xor x y)
      = List.zip_with Byte.xor (convert.into.bytes e x) (convert.into.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &e with | Little | Big end; ipso (Identity.reflexivity _).
Qed.

(* Width.conversion.equality *)
Theorem equality
  : forall (x : T) (y : T),
      equal_to x y
      = List.equal_to Byte.equal_to
          (convert.into.bytes Endian.Big x) (convert.into.bytes Endian.Big y).
Proof.
  intros x y.
  ipso (Identity.reflexivity (equal_to &x &y)).
Qed.

End conversion. (* Width.conversion *)

Module rotation. (* Width.rotation *)

Module left. (* Width.rotation.left *)

Definition period := Word.W64.rotation.left.period.
Definition inverse := Word.W64.rotation.left.inverse.

End left. (* Width.rotation.left *)

Module right. (* Width.rotation.right *)

Definition period := Word.W64.rotation.right.period.
Definition inverse := Word.W64.rotation.right.inverse.

End right. (* Width.rotation.right *)

End rotation. (* Width.rotation *)

End Width.

Include Word.Laws Width.

Instance W64_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End W64. (* Word.W64 *)

Abbreviation W64 := W64.T.

End Word. (* Word *)

Existing Instance Word.W64.W64_comparable.

Export (notations) Word.W64.

(* A double word is written in hexadecimal, most significant digit first,
 * and prints back the same way, in sixteen digits: [0x0123456789ABCDEF%w64]
 * has the most significant byte [0x01] and the least significant [0xEF].
 *)
Number Notation Word.W64.T Word.W64.convert.from.numeral Word.W64.convert.into.numeral
  : jw_w64_scope.

(* Where a [W64] is expected, a literal or a notation reads in this scope
 * without its [%w64].
 *)
Bind Scope jw_w64_scope with Word.W64.T.
