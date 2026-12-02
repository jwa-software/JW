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

(* The same eight bytes. *)
(* [W64 -> W64 -> Bool] *)
Definition equal_to := fun (x : W64) (y : W64) .
  (Byte.equal_to (byte7 x) (byte7 y)
   && (Byte.equal_to (byte6 x) (byte6 y)
   && (Byte.equal_to (byte5 x) (byte5 y)
   && (Byte.equal_to (byte4 x) (byte4 y)
   && (Byte.equal_to (byte3 x) (byte3 y)
   && (Byte.equal_to (byte2 x) (byte2 y)
   && (Byte.equal_to (byte1 x) (byte1 y)
   && Byte.equal_to (byte0 x) (byte0 y))))))))%bool.

Local Open Scope jw_w64_scope.

(* Equal bytes in each place make equal double words; each law below is its
 * [Byte] counterpart taken byte by byte through this.
 *)
(* congruence *)
Lemma congruence
  : forall {a7 : Byte} {a6 : Byte} {a5 : Byte} {a4 : Byte}
      {a3 : Byte} {a2 : Byte} {a1 : Byte} {a0 : Byte}
      {b7 : Byte} {b6 : Byte} {b5 : Byte} {b4 : Byte}
      {b3 : Byte} {b2 : Byte} {b1 : Byte} {b0 : Byte},
      a7 = b7 -> a6 = b6 -> a5 = b5 -> a4 = b4 ->
      a3 = b3 -> a2 = b2 -> a1 = b1 -> a0 = b0 ->
      Word.W64.introduction a7 a6 a5 a4 a3 a2 a1 a0
      = Word.W64.introduction b7 b6 b5 b4 b3 b2 b1 b0.
Proof.
  intros a7 a6 a5 a4 a3 a2 a1 a0 b7 b6 b5 b4 b3 b2 b1 b0 e7 e6 e5 e4 e3 e2 e1 e0.
  leibniz &e7, &e6, &e5, &e4, &e3, &e2, &e1, &e0 in |- *.
  quod idem est.
Qed.

Module flipping. (* flipping *)

(* flipping.involution *)
Theorem involution : forall (x : W64), ~. ~. x = x.
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  ipso
    (congruence
      (Byte.flipping.involution &x7) (Byte.flipping.involution &x6)
      (Byte.flipping.involution &x5) (Byte.flipping.involution &x4)
      (Byte.flipping.involution &x3) (Byte.flipping.involution &x2)
      (Byte.flipping.involution &x1) (Byte.flipping.involution &x0)).
Qed.

End flipping. (* flipping *)

Module conjunction. (* conjunction *)

(* conjunction.associativity *)
Theorem associativity
  : forall (x : W64) (y : W64) (z : W64),
      (x &. y) &. z = x &. (y &. z).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  ipso
    (congruence
      (Byte.conjunction.associativity &x7 &y7 &z7)
      (Byte.conjunction.associativity &x6 &y6 &z6)
      (Byte.conjunction.associativity &x5 &y5 &z5)
      (Byte.conjunction.associativity &x4 &y4 &z4)
      (Byte.conjunction.associativity &x3 &y3 &z3)
      (Byte.conjunction.associativity &x2 &y2 &z2)
      (Byte.conjunction.associativity &x1 &y1 &z1)
      (Byte.conjunction.associativity &x0 &y0 &z0)).
Qed.

(* conjunction.commutativity *)
Theorem commutativity
  : forall (x : W64) (y : W64), x &. y = y &. x.
Proof.
  intros x y.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  ipso
    (congruence
      (Byte.conjunction.commutativity &x7 &y7)
      (Byte.conjunction.commutativity &x6 &y6)
      (Byte.conjunction.commutativity &x5 &y5)
      (Byte.conjunction.commutativity &x4 &y4)
      (Byte.conjunction.commutativity &x3 &y3)
      (Byte.conjunction.commutativity &x2 &y2)
      (Byte.conjunction.commutativity &x1 &y1)
      (Byte.conjunction.commutativity &x0 &y0)).
Qed.

(* conjunction.identity *)
Theorem identity
  : forall (x : W64), (~. Zero &. x = x) /\ (x &. ~. Zero = x).
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match (Byte.conjunction.identity &x7) with | left7 right7 end.
  match (Byte.conjunction.identity &x6) with | left6 right6 end.
  match (Byte.conjunction.identity &x5) with | left5 right5 end.
  match (Byte.conjunction.identity &x4) with | left4 right4 end.
  match (Byte.conjunction.identity &x3) with | left3 right3 end.
  match (Byte.conjunction.identity &x2) with | left2 right2 end.
  match (Byte.conjunction.identity &x1) with | left1 right1 end.
  match (Byte.conjunction.identity &x0) with | left0 right0 end.
  divide et impera.
  - ipso (congruence &left7 &left6 &left5 &left4 &left3 &left2 &left1 &left0).
  - ipso (congruence &right7 &right6 &right5 &right4 &right3 &right2 &right1 &right0).
Qed.

Module left. (* conjunction.left *)

Module distributivity. (* conjunction.left.distributivity *)

Module over. (* conjunction.left.distributivity.over *)

(* conjunction.left.distributivity.over.sejunction *)
Theorem sejunction
  : forall (x : W64) (y : W64) (z : W64),
      x &. (y ^. z) = (x &. y) ^. (x &. z).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  ipso
    (congruence
      (Byte.conjunction.left.distributivity.over.sejunction &x7 &y7 &z7)
      (Byte.conjunction.left.distributivity.over.sejunction &x6 &y6 &z6)
      (Byte.conjunction.left.distributivity.over.sejunction &x5 &y5 &z5)
      (Byte.conjunction.left.distributivity.over.sejunction &x4 &y4 &z4)
      (Byte.conjunction.left.distributivity.over.sejunction &x3 &y3 &z3)
      (Byte.conjunction.left.distributivity.over.sejunction &x2 &y2 &z2)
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
  : forall (x : W64) (y : W64) (z : W64),
      (y ^. z) &. x = (y &. x) ^. (z &. x).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  ipso
    (congruence
      (Byte.conjunction.right.distributivity.over.sejunction &x7 &y7 &z7)
      (Byte.conjunction.right.distributivity.over.sejunction &x6 &y6 &z6)
      (Byte.conjunction.right.distributivity.over.sejunction &x5 &y5 &z5)
      (Byte.conjunction.right.distributivity.over.sejunction &x4 &y4 &z4)
      (Byte.conjunction.right.distributivity.over.sejunction &x3 &y3 &z3)
      (Byte.conjunction.right.distributivity.over.sejunction &x2 &y2 &z2)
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
  : forall (x : W64) (y : W64) (z : W64),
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
  : forall (x : W64) (y : W64) (z : W64),
      (x |. y) |. z = x |. (y |. z).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  ipso
    (congruence
      (Byte.disjunction.associativity &x7 &y7 &z7)
      (Byte.disjunction.associativity &x6 &y6 &z6)
      (Byte.disjunction.associativity &x5 &y5 &z5)
      (Byte.disjunction.associativity &x4 &y4 &z4)
      (Byte.disjunction.associativity &x3 &y3 &z3)
      (Byte.disjunction.associativity &x2 &y2 &z2)
      (Byte.disjunction.associativity &x1 &y1 &z1)
      (Byte.disjunction.associativity &x0 &y0 &z0)).
Qed.

(* disjunction.commutativity *)
Theorem commutativity
  : forall (x : W64) (y : W64), x |. y = y |. x.
Proof.
  intros x y.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  ipso
    (congruence
      (Byte.disjunction.commutativity &x7 &y7)
      (Byte.disjunction.commutativity &x6 &y6)
      (Byte.disjunction.commutativity &x5 &y5)
      (Byte.disjunction.commutativity &x4 &y4)
      (Byte.disjunction.commutativity &x3 &y3)
      (Byte.disjunction.commutativity &x2 &y2)
      (Byte.disjunction.commutativity &x1 &y1)
      (Byte.disjunction.commutativity &x0 &y0)).
Qed.

(* disjunction.identity *)
Theorem identity
  : forall (x : W64), (Zero |. x = x) /\ (x |. Zero = x).
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match (Byte.disjunction.identity &x7) with | left7 right7 end.
  match (Byte.disjunction.identity &x6) with | left6 right6 end.
  match (Byte.disjunction.identity &x5) with | left5 right5 end.
  match (Byte.disjunction.identity &x4) with | left4 right4 end.
  match (Byte.disjunction.identity &x3) with | left3 right3 end.
  match (Byte.disjunction.identity &x2) with | left2 right2 end.
  match (Byte.disjunction.identity &x1) with | left1 right1 end.
  match (Byte.disjunction.identity &x0) with | left0 right0 end.
  divide et impera.
  - ipso (congruence &left7 &left6 &left5 &left4 &left3 &left2 &left1 &left0).
  - ipso (congruence &right7 &right6 &right5 &right4 &right3 &right2 &right1 &right0).
Qed.

End disjunction. (* disjunction *)

Module sejunction. (* sejunction *)

(* sejunction.associativity *)
Theorem associativity
  : forall (x : W64) (y : W64) (z : W64),
      (x ^. y) ^. z = x ^. (y ^. z).
Proof.
  intros x y z.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z7 z6 z5 z4 z3 z2 z1 z0 end.
  ipso
    (congruence
      (Byte.sejunction.associativity &x7 &y7 &z7)
      (Byte.sejunction.associativity &x6 &y6 &z6)
      (Byte.sejunction.associativity &x5 &y5 &z5)
      (Byte.sejunction.associativity &x4 &y4 &z4)
      (Byte.sejunction.associativity &x3 &y3 &z3)
      (Byte.sejunction.associativity &x2 &y2 &z2)
      (Byte.sejunction.associativity &x1 &y1 &z1)
      (Byte.sejunction.associativity &x0 &y0 &z0)).
Qed.

(* sejunction.commutativity *)
Theorem commutativity
  : forall (x : W64) (y : W64), x ^. y = y ^. x.
Proof.
  intros x y.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  ipso
    (congruence
      (Byte.sejunction.commutativity &x7 &y7)
      (Byte.sejunction.commutativity &x6 &y6)
      (Byte.sejunction.commutativity &x5 &y5)
      (Byte.sejunction.commutativity &x4 &y4)
      (Byte.sejunction.commutativity &x3 &y3)
      (Byte.sejunction.commutativity &x2 &y2)
      (Byte.sejunction.commutativity &x1 &y1)
      (Byte.sejunction.commutativity &x0 &y0)).
Qed.

(* sejunction.identity *)
Theorem identity
  : forall (x : W64), (Zero ^. x = x) /\ (x ^. Zero = x).
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match (Byte.sejunction.identity &x7) with | left7 right7 end.
  match (Byte.sejunction.identity &x6) with | left6 right6 end.
  match (Byte.sejunction.identity &x5) with | left5 right5 end.
  match (Byte.sejunction.identity &x4) with | left4 right4 end.
  match (Byte.sejunction.identity &x3) with | left3 right3 end.
  match (Byte.sejunction.identity &x2) with | left2 right2 end.
  match (Byte.sejunction.identity &x1) with | left1 right1 end.
  match (Byte.sejunction.identity &x0) with | left0 right0 end.
  divide et impera.
  - ipso (congruence &left7 &left6 &left5 &left4 &left3 &left2 &left1 &left0).
  - ipso (congruence &right7 &right6 &right5 &right4 &right3 &right2 &right1 &right0).
Qed.

(* sejunction.irreflexivity *)
Theorem irreflexivity : forall (x : W64), x ^. x = Zero.
Proof.
  intros x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  ipso
    (congruence
      (Byte.sejunction.irreflexivity &x7) (Byte.sejunction.irreflexivity &x6)
      (Byte.sejunction.irreflexivity &x5) (Byte.sejunction.irreflexivity &x4)
      (Byte.sejunction.irreflexivity &x3) (Byte.sejunction.irreflexivity &x2)
      (Byte.sejunction.irreflexivity &x1) (Byte.sejunction.irreflexivity &x0)).
Qed.

End sejunction. (* sejunction *)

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

Module conversion. (* conversion *)

Module bytes. (* conversion.bytes *)

(* Laid out as bytes in either order and read back in the same order, a
 * double word comes back unchanged.
 *)
(* conversion.bytes.section *)
Theorem section
  : forall (e : Endian) (x : W64), convert.from.bytes e (convert.into.bytes e x) = Some x.
Proof.
  intros e x.
  match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &e with | Little | Big end; simpl in |- *; quod idem est.
Qed.

End bytes. (* conversion.bytes *)

End conversion. (* conversion *)

Module equality. (* equality *)

(* equality.reflection *)
Theorem reflection
  : forall (x : W64) (y : W64), equal_to x y = true <-> x = y.
Proof.
  intros x y.
  divide et impera.
  - intro e.
    match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    match &y with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
    simpl equal_to, byte7, byte6, byte5, byte4, byte3, byte2, byte1, byte0 in &e.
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
    ipso
      (congruence
        (modus aequans (Byte.equality.reflection &x7 &y7), &e7)
        (modus aequans (Byte.equality.reflection &x6 &y6), &e6)
        (modus aequans (Byte.equality.reflection &x5 &y5), &e5)
        (modus aequans (Byte.equality.reflection &x4 &y4), &e4)
        (modus aequans (Byte.equality.reflection &x3 &y3), &e3)
        (modus aequans (Byte.equality.reflection &x2 &y2), &e2)
        (modus aequans (Byte.equality.reflection &x1 &y1), &e1)
        (modus aequans (Byte.equality.reflection &x0 &y0), &e0)).
  - intro e.
    leibniz <- &e in |- *.
    match &x with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    simpl equal_to, byte7, byte6, byte5, byte4, byte3, byte2, byte1, byte0 in |- *.
    leibniz
      (modus aequans (Byte.equality.reflection &x7 &x7), (Identity.reflexivity &x7)),
      (modus aequans (Byte.equality.reflection &x6 &x6), (Identity.reflexivity &x6)),
      (modus aequans (Byte.equality.reflection &x5 &x5), (Identity.reflexivity &x5)),
      (modus aequans (Byte.equality.reflection &x4 &x4), (Identity.reflexivity &x4)),
      (modus aequans (Byte.equality.reflection &x3 &x3), (Identity.reflexivity &x3)),
      (modus aequans (Byte.equality.reflection &x2 &x2), (Identity.reflexivity &x2)),
      (modus aequans (Byte.equality.reflection &x1 &x1), (Identity.reflexivity &x1)),
      (modus aequans (Byte.equality.reflection &x0 &x0), (Identity.reflexivity &x0))
      in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End equality. (* equality *)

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
