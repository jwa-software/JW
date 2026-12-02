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

Module W128. (* Word.W128 *)

(* A hundred and twenty-eight bits as sixteen bytes, the most significant
 * first. A quad word has no byte order of its own; an order comes in only
 * where it is laid out as bytes, by [convert.into.bytes].
 *)
Inductive T : Type :=
  | introduction
      : Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> Byte ->
        Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> Byte -> T.

Abbreviation W128 := T.

(* The most significant byte; [byte14] to [byte0] follow down in
 * significance.
 *)
(* [W128 -> Byte] *)
Definition byte15 := fun (x : W128) .
  match x with
  | Word.W128.introduction b15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => b15
  end.

(* [W128 -> Byte] *)
Definition byte14 := fun (x : W128) .
  match x with
  | Word.W128.introduction _ b14 _ _ _ _ _ _ _ _ _ _ _ _ _ _ => b14
  end.

(* [W128 -> Byte] *)
Definition byte13 := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ b13 _ _ _ _ _ _ _ _ _ _ _ _ _ => b13
  end.

(* [W128 -> Byte] *)
Definition byte12 := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ b12 _ _ _ _ _ _ _ _ _ _ _ _ => b12
  end.

(* [W128 -> Byte] *)
Definition byte11 := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ b11 _ _ _ _ _ _ _ _ _ _ _ => b11
  end.

(* [W128 -> Byte] *)
Definition byte10 := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ b10 _ _ _ _ _ _ _ _ _ _ => b10
  end.

(* [W128 -> Byte] *)
Definition byte9 := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ b9 _ _ _ _ _ _ _ _ _ => b9
  end.

(* [W128 -> Byte] *)
Definition byte8 := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ b8 _ _ _ _ _ _ _ _ => b8
  end.

(* [W128 -> Byte] *)
Definition byte7 := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ b7 _ _ _ _ _ _ _ => b7
  end.

(* [W128 -> Byte] *)
Definition byte6 := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ b6 _ _ _ _ _ _ => b6
  end.

(* [W128 -> Byte] *)
Definition byte5 := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ _ b5 _ _ _ _ _ => b5
  end.

(* [W128 -> Byte] *)
Definition byte4 := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ _ _ b4 _ _ _ _ => b4
  end.

(* [W128 -> Byte] *)
Definition byte3 := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ _ _ _ b3 _ _ _ => b3
  end.

(* [W128 -> Byte] *)
Definition byte2 := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ _ _ _ _ b2 _ _ => b2
  end.

(* [W128 -> Byte] *)
Definition byte1 := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ _ _ _ _ _ b1 _ => b1
  end.

(* [W128 -> Byte] *)
Definition byte0 := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b0 => b0
  end.

(* [W128] *)
Definition Zero :=
  Word.W128.introduction
    Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero
    Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero.

(* [W128 -> W128] *)
Definition flip := fun (x : W128) .
  Word.W128.introduction
    (Byte.flip (byte15 x)) (Byte.flip (byte14 x)) (Byte.flip (byte13 x)) (Byte.flip (byte12 x))
    (Byte.flip (byte11 x)) (Byte.flip (byte10 x)) (Byte.flip (byte9 x))  (Byte.flip (byte8 x))
    (Byte.flip (byte7 x))  (Byte.flip (byte6 x))  (Byte.flip (byte5 x))  (Byte.flip (byte4 x))
    (Byte.flip (byte3 x))  (Byte.flip (byte2 x))  (Byte.flip (byte1 x))  (Byte.flip (byte0 x)).

(* The spellings and levels are those of [jw_bit_scope]; [only parsing]
 * keeps goals printing the operations by name.
 *)
Notation "~. x" := (flip x) (only parsing)
  : jw_w128_scope.

(* Byte by byte. *)
(* [W128 -> W128 -> W128] *)
Definition and := fun (x : W128) (y : W128) .
  Word.W128.introduction
    (Byte.and (byte15 x) (byte15 y)) (Byte.and (byte14 x) (byte14 y))
    (Byte.and (byte13 x) (byte13 y)) (Byte.and (byte12 x) (byte12 y))
    (Byte.and (byte11 x) (byte11 y)) (Byte.and (byte10 x) (byte10 y))
    (Byte.and (byte9 x) (byte9 y))   (Byte.and (byte8 x) (byte8 y))
    (Byte.and (byte7 x) (byte7 y))   (Byte.and (byte6 x) (byte6 y))
    (Byte.and (byte5 x) (byte5 y))   (Byte.and (byte4 x) (byte4 y))
    (Byte.and (byte3 x) (byte3 y))   (Byte.and (byte2 x) (byte2 y))
    (Byte.and (byte1 x) (byte1 y))   (Byte.and (byte0 x) (byte0 y)).

Notation "x &. y" := (and x y) (only parsing)
  : jw_w128_scope.

(* [W128 -> W128 -> W128] *)
Definition or := fun (x : W128) (y : W128) .
  Word.W128.introduction
    (Byte.or (byte15 x) (byte15 y)) (Byte.or (byte14 x) (byte14 y))
    (Byte.or (byte13 x) (byte13 y)) (Byte.or (byte12 x) (byte12 y))
    (Byte.or (byte11 x) (byte11 y)) (Byte.or (byte10 x) (byte10 y))
    (Byte.or (byte9 x) (byte9 y))   (Byte.or (byte8 x) (byte8 y))
    (Byte.or (byte7 x) (byte7 y))   (Byte.or (byte6 x) (byte6 y))
    (Byte.or (byte5 x) (byte5 y))   (Byte.or (byte4 x) (byte4 y))
    (Byte.or (byte3 x) (byte3 y))   (Byte.or (byte2 x) (byte2 y))
    (Byte.or (byte1 x) (byte1 y))   (Byte.or (byte0 x) (byte0 y)).

Notation "x |. y" := (or x y) (only parsing)
  : jw_w128_scope.

(* [W128 -> W128 -> W128] *)
Definition xor := fun (x : W128) (y : W128) .
  Word.W128.introduction
    (Byte.xor (byte15 x) (byte15 y)) (Byte.xor (byte14 x) (byte14 y))
    (Byte.xor (byte13 x) (byte13 y)) (Byte.xor (byte12 x) (byte12 y))
    (Byte.xor (byte11 x) (byte11 y)) (Byte.xor (byte10 x) (byte10 y))
    (Byte.xor (byte9 x) (byte9 y))   (Byte.xor (byte8 x) (byte8 y))
    (Byte.xor (byte7 x) (byte7 y))   (Byte.xor (byte6 x) (byte6 y))
    (Byte.xor (byte5 x) (byte5 y))   (Byte.xor (byte4 x) (byte4 y))
    (Byte.xor (byte3 x) (byte3 y))   (Byte.xor (byte2 x) (byte2 y))
    (Byte.xor (byte1 x) (byte1 y))   (Byte.xor (byte0 x) (byte0 y)).

Notation "x ^. y" := (xor x y) (only parsing)
  : jw_w128_scope.

Module rotate. (* rotate *)

Module left. (* rotate.left *)

(* [k] places toward the most significant end, each bit leaving there coming
 * back at the other; one place first, then [k - 1]. The bit leaving each
 * byte at its top enters the next byte up at its bottom. The step takes its
 * argument apart once, by one pattern: through [byte15] to [byte0] it would
 * do so sixteen times, and [simpl] would copy the previous step into each.
 *)
(* rotate.left.nat *)
(* [W128 -> Nat -> W128] *)
Fixpoint nat (x : W128) (k : Nat) : W128 :=
  let y :=
    match x with
    | Word.W128.introduction
        (Byte.introduction x127 x126 x125 x124 x123 x122 x121 x120)
        (Byte.introduction x119 x118 x117 x116 x115 x114 x113 x112)
        (Byte.introduction x111 x110 x109 x108 x107 x106 x105 x104)
        (Byte.introduction x103 x102 x101 x100 x99 x98 x97 x96)
        (Byte.introduction x95 x94 x93 x92 x91 x90 x89 x88)
        (Byte.introduction x87 x86 x85 x84 x83 x82 x81 x80)
        (Byte.introduction x79 x78 x77 x76 x75 x74 x73 x72)
        (Byte.introduction x71 x70 x69 x68 x67 x66 x65 x64)
        (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
        (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
        (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
        (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
        (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
        (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
        (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
        (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
        Word.W128.introduction
          (Byte.introduction x126 x125 x124 x123 x122 x121 x120 x119)
          (Byte.introduction x118 x117 x116 x115 x114 x113 x112 x111)
          (Byte.introduction x110 x109 x108 x107 x106 x105 x104 x103)
          (Byte.introduction x102 x101 x100 x99 x98 x97 x96 x95)
          (Byte.introduction x94 x93 x92 x91 x90 x89 x88 x87)
          (Byte.introduction x86 x85 x84 x83 x82 x81 x80 x79)
          (Byte.introduction x78 x77 x76 x75 x74 x73 x72 x71)
          (Byte.introduction x70 x69 x68 x67 x66 x65 x64 x63)
          (Byte.introduction x62 x61 x60 x59 x58 x57 x56 x55)
          (Byte.introduction x54 x53 x52 x51 x50 x49 x48 x47)
          (Byte.introduction x46 x45 x44 x43 x42 x41 x40 x39)
          (Byte.introduction x38 x37 x36 x35 x34 x33 x32 x31)
          (Byte.introduction x30 x29 x28 x27 x26 x25 x24 x23)
          (Byte.introduction x22 x21 x20 x19 x18 x17 x16 x15)
          (Byte.introduction x14 x13 x12 x11 x10 x9 x8 x7)
          (Byte.introduction x6 x5 x4 x3 x2 x1 x0 x127)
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
(* [W128 -> Nat -> W128] *)
Fixpoint nat (x : W128) (k : Nat) : W128 :=
  let y :=
    match k with
    | Nat.One          => x
    | Nat.Successor k' => nat x k'
    end in
  match y with
  | Word.W128.introduction
      (Byte.introduction y127 y126 y125 y124 y123 y122 y121 y120)
      (Byte.introduction y119 y118 y117 y116 y115 y114 y113 y112)
      (Byte.introduction y111 y110 y109 y108 y107 y106 y105 y104)
      (Byte.introduction y103 y102 y101 y100 y99 y98 y97 y96)
      (Byte.introduction y95 y94 y93 y92 y91 y90 y89 y88)
      (Byte.introduction y87 y86 y85 y84 y83 y82 y81 y80)
      (Byte.introduction y79 y78 y77 y76 y75 y74 y73 y72)
      (Byte.introduction y71 y70 y69 y68 y67 y66 y65 y64)
      (Byte.introduction y63 y62 y61 y60 y59 y58 y57 y56)
      (Byte.introduction y55 y54 y53 y52 y51 y50 y49 y48)
      (Byte.introduction y47 y46 y45 y44 y43 y42 y41 y40)
      (Byte.introduction y39 y38 y37 y36 y35 y34 y33 y32)
      (Byte.introduction y31 y30 y29 y28 y27 y26 y25 y24)
      (Byte.introduction y23 y22 y21 y20 y19 y18 y17 y16)
      (Byte.introduction y15 y14 y13 y12 y11 y10 y9 y8)
      (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      Word.W128.introduction
        (Byte.introduction y0 y127 y126 y125 y124 y123 y122 y121)
        (Byte.introduction y120 y119 y118 y117 y116 y115 y114 y113)
        (Byte.introduction y112 y111 y110 y109 y108 y107 y106 y105)
        (Byte.introduction y104 y103 y102 y101 y100 y99 y98 y97)
        (Byte.introduction y96 y95 y94 y93 y92 y91 y90 y89)
        (Byte.introduction y88 y87 y86 y85 y84 y83 y82 y81)
        (Byte.introduction y80 y79 y78 y77 y76 y75 y74 y73)
        (Byte.introduction y72 y71 y70 y69 y68 y67 y66 y65)
        (Byte.introduction y64 y63 y62 y61 y60 y59 y58 y57)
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
(* [W128 -> Nat0 -> W128] *)
Definition left := fun (x : W128) (k : Nat0) .
  match k with
  | Nat0.Zero       => x
  | Nat0.Positive n => left.nat x n
  end.

(* rotate.right *)
(* [W128 -> Nat0 -> W128] *)
Definition right := fun (x : W128) (k : Nat0) .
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
(* [W128 -> Nat -> W128] *)
Fixpoint nat (x : W128) (k : Nat) : W128 :=
  let y :=
    match x with
    | Word.W128.introduction
        (Byte.introduction x127 x126 x125 x124 x123 x122 x121 x120)
        (Byte.introduction x119 x118 x117 x116 x115 x114 x113 x112)
        (Byte.introduction x111 x110 x109 x108 x107 x106 x105 x104)
        (Byte.introduction x103 x102 x101 x100 x99 x98 x97 x96)
        (Byte.introduction x95 x94 x93 x92 x91 x90 x89 x88)
        (Byte.introduction x87 x86 x85 x84 x83 x82 x81 x80)
        (Byte.introduction x79 x78 x77 x76 x75 x74 x73 x72)
        (Byte.introduction x71 x70 x69 x68 x67 x66 x65 x64)
        (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
        (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
        (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
        (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
        (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
        (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
        (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
        (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
        Word.W128.introduction
          (Byte.introduction x126 x125 x124 x123 x122 x121 x120 x119)
          (Byte.introduction x118 x117 x116 x115 x114 x113 x112 x111)
          (Byte.introduction x110 x109 x108 x107 x106 x105 x104 x103)
          (Byte.introduction x102 x101 x100 x99 x98 x97 x96 x95)
          (Byte.introduction x94 x93 x92 x91 x90 x89 x88 x87)
          (Byte.introduction x86 x85 x84 x83 x82 x81 x80 x79)
          (Byte.introduction x78 x77 x76 x75 x74 x73 x72 x71)
          (Byte.introduction x70 x69 x68 x67 x66 x65 x64 x63)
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
(* [W128 -> Nat -> W128] *)
Fixpoint nat (x : W128) (k : Nat) : W128 :=
  let y :=
    match x with
    | Word.W128.introduction
        (Byte.introduction x127 x126 x125 x124 x123 x122 x121 x120)
        (Byte.introduction x119 x118 x117 x116 x115 x114 x113 x112)
        (Byte.introduction x111 x110 x109 x108 x107 x106 x105 x104)
        (Byte.introduction x103 x102 x101 x100 x99 x98 x97 x96)
        (Byte.introduction x95 x94 x93 x92 x91 x90 x89 x88)
        (Byte.introduction x87 x86 x85 x84 x83 x82 x81 x80)
        (Byte.introduction x79 x78 x77 x76 x75 x74 x73 x72)
        (Byte.introduction x71 x70 x69 x68 x67 x66 x65 x64)
        (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
        (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
        (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
        (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
        (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
        (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
        (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
        (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
        Word.W128.introduction
          (Byte.introduction 0 x127 x126 x125 x124 x123 x122 x121)
          (Byte.introduction x120 x119 x118 x117 x116 x115 x114 x113)
          (Byte.introduction x112 x111 x110 x109 x108 x107 x106 x105)
          (Byte.introduction x104 x103 x102 x101 x100 x99 x98 x97)
          (Byte.introduction x96 x95 x94 x93 x92 x91 x90 x89)
          (Byte.introduction x88 x87 x86 x85 x84 x83 x82 x81)
          (Byte.introduction x80 x79 x78 x77 x76 x75 x74 x73)
          (Byte.introduction x72 x71 x70 x69 x68 x67 x66 x65)
          (Byte.introduction x64 x63 x62 x61 x60 x59 x58 x57)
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
(* [W128 -> Nat0 -> W128] *)
Definition left := fun (x : W128) (k : Nat0) .
  match k with
  | Nat0.Zero       => x
  | Nat0.Positive n => left.nat x n
  end.

(* shift.right *)
(* [W128 -> Nat0 -> W128] *)
Definition right := fun (x : W128) (k : Nat0) .
  match k with
  | Nat0.Zero       => x
  | Nat0.Positive n => right.nat x n
  end.

End shift. (* shift *)

(* [x] with the four bits of a hexadecimal digit shifted in at the least
 * significant end, or [None] when that would push a 1 out at the other, so
 * that a literal past thirty-two significant digits is refused.
 *)
(* [Option W128 -> Bit -> Bit -> Bit -> Bit -> Option W128] *)
Definition append_digit := fun (x : Option W128) (d3 : Bit) (d2 : Bit) (d1 : Bit) (d0 : Bit) .
  match x with
  | Some
      (Word.W128.introduction
        (Byte.introduction 0 0 0 0 x123 x122 x121 x120)
        (Byte.introduction x119 x118 x117 x116 x115 x114 x113 x112)
        (Byte.introduction x111 x110 x109 x108 x107 x106 x105 x104)
        (Byte.introduction x103 x102 x101 x100 x99 x98 x97 x96)
        (Byte.introduction x95 x94 x93 x92 x91 x90 x89 x88)
        (Byte.introduction x87 x86 x85 x84 x83 x82 x81 x80)
        (Byte.introduction x79 x78 x77 x76 x75 x74 x73 x72)
        (Byte.introduction x71 x70 x69 x68 x67 x66 x65 x64)
        (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
        (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
        (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
        (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
        (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
        (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
        (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
        (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0)) =>
      Some
        (Word.W128.introduction
          (Byte.introduction x123 x122 x121 x120 x119 x118 x117 x116)
          (Byte.introduction x115 x114 x113 x112 x111 x110 x109 x108)
          (Byte.introduction x107 x106 x105 x104 x103 x102 x101 x100)
          (Byte.introduction x99 x98 x97 x96 x95 x94 x93 x92)
          (Byte.introduction x91 x90 x89 x88 x87 x86 x85 x84)
          (Byte.introduction x83 x82 x81 x80 x79 x78 x77 x76)
          (Byte.introduction x75 x74 x73 x72 x71 x70 x69 x68)
          (Byte.introduction x67 x66 x65 x64 x63 x62 x61 x60)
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

(* The sixteen bytes as the order [e] lays them out: the least significant
 * first when it is little-endian, the most significant first when it is big.
 *)
(* convert.into.bytes *)
(* [Endian -> W128 -> List Byte] *)
Definition bytes := fun (e : Endian) (x : W128) .
  match e, x with
  | Endian.Little,
      Word.W128.introduction b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0 =>
      List.Cons b0 (List.Cons b1 (List.Cons b2 (List.Cons b3
        (List.Cons b4 (List.Cons b5 (List.Cons b6 (List.Cons b7
          (List.Cons b8 (List.Cons b9 (List.Cons b10 (List.Cons b11
            (List.Cons b12 (List.Cons b13 (List.Cons b14 (List.Cons b15
              List.Nil)))))))))))))))
  | Endian.Big,
      Word.W128.introduction b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0 =>
      List.Cons b15 (List.Cons b14 (List.Cons b13 (List.Cons b12
        (List.Cons b11 (List.Cons b10 (List.Cons b9 (List.Cons b8
          (List.Cons b7 (List.Cons b6 (List.Cons b5 (List.Cons b4
            (List.Cons b3 (List.Cons b2 (List.Cons b1 (List.Cons b0
              List.Nil)))))))))))))))
  end.

(* [x] as a literal of thirty-two hexadecimal digits, the most significant
 * byte's first.
 *)
(* convert.into.numeral *)
(* [W128 -> Numeral.Unsigned] *)
Definition numeral := fun (x : W128) .
  match x with
  | Word.W128.introduction
      (Byte.introduction x127 x126 x125 x124 x123 x122 x121 x120)
      (Byte.introduction x119 x118 x117 x116 x115 x114 x113 x112)
      (Byte.introduction x111 x110 x109 x108 x107 x106 x105 x104)
      (Byte.introduction x103 x102 x101 x100 x99 x98 x97 x96)
      (Byte.introduction x95 x94 x93 x92 x91 x90 x89 x88)
      (Byte.introduction x87 x86 x85 x84 x83 x82 x81 x80)
      (Byte.introduction x79 x78 x77 x76 x75 x74 x73 x72)
      (Byte.introduction x71 x70 x69 x68 x67 x66 x65 x64)
      (Byte.introduction x63 x62 x61 x60 x59 x58 x57 x56)
      (Byte.introduction x55 x54 x53 x52 x51 x50 x49 x48)
      (Byte.introduction x47 x46 x45 x44 x43 x42 x41 x40)
      (Byte.introduction x39 x38 x37 x36 x35 x34 x33 x32)
      (Byte.introduction x31 x30 x29 x28 x27 x26 x25 x24)
      (Byte.introduction x23 x22 x21 x20 x19 x18 x17 x16)
      (Byte.introduction x15 x14 x13 x12 x11 x10 x9 x8)
      (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      Numeral.Unsigned.Hexadecimal
        (Byte.hexadecimal_digit x127 x126 x125 x124
        (Byte.hexadecimal_digit x123 x122 x121 x120
        (Byte.hexadecimal_digit x119 x118 x117 x116
        (Byte.hexadecimal_digit x115 x114 x113 x112
        (Byte.hexadecimal_digit x111 x110 x109 x108
        (Byte.hexadecimal_digit x107 x106 x105 x104
        (Byte.hexadecimal_digit x103 x102 x101 x100
        (Byte.hexadecimal_digit x99 x98 x97 x96
        (Byte.hexadecimal_digit x95 x94 x93 x92
        (Byte.hexadecimal_digit x91 x90 x89 x88
        (Byte.hexadecimal_digit x87 x86 x85 x84
        (Byte.hexadecimal_digit x83 x82 x81 x80
        (Byte.hexadecimal_digit x79 x78 x77 x76
        (Byte.hexadecimal_digit x75 x74 x73 x72
        (Byte.hexadecimal_digit x71 x70 x69 x68
        (Byte.hexadecimal_digit x67 x66 x65 x64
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
          Numeral.Hexadecimal.Digits.End))))))))))))))))))))))))))))))))
  end.

End into. (* convert.into *)

Module from. (* convert.from *)

(* The quad word the bytes of [l] spell in the order [e], or [None] for a
 * list of any length but sixteen.
 *)
(* convert.from.bytes *)
(* [Endian -> List Byte -> Option W128] *)
Definition bytes := fun (e : Endian) (l : List Byte) .
  match e, l with
  | Endian.Little,
      List.Cons b0 (List.Cons b1 (List.Cons b2 (List.Cons b3
        (List.Cons b4 (List.Cons b5 (List.Cons b6 (List.Cons b7
          (List.Cons b8 (List.Cons b9 (List.Cons b10 (List.Cons b11
            (List.Cons b12 (List.Cons b13 (List.Cons b14 (List.Cons b15
              List.Nil))))))))))))))) =>
      Some (Word.W128.introduction b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0)
  | Endian.Big,
      List.Cons b15 (List.Cons b14 (List.Cons b13 (List.Cons b12
        (List.Cons b11 (List.Cons b10 (List.Cons b9 (List.Cons b8
          (List.Cons b7 (List.Cons b6 (List.Cons b5 (List.Cons b4
            (List.Cons b3 (List.Cons b2 (List.Cons b1 (List.Cons b0
              List.Nil))))))))))))))) =>
      Some (Word.W128.introduction b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0)
  | _, _ =>
      None
  end.

(* [x] with the hexadecimal digits [h] appended, most significant first. *)
(* convert.from.hexadecimal *)
(* [Option W128 -> Numeral.Hexadecimal.Digits -> Option W128] *)
Fixpoint hexadecimal (x : Option W128) (h : Numeral.Hexadecimal.Digits) : Option W128 :=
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
 * refused, since a quad word is bits and not a number.
 *)
(* convert.from.numeral *)
(* [Numeral.Unsigned -> Option W128] *)
Definition numeral := fun (u : Numeral.Unsigned) .
  match u with
  | Numeral.Unsigned.Decimal _     => None
  | Numeral.Unsigned.Hexadecimal h => convert.from.hexadecimal (Some Zero) h
  end.

End from. (* convert.from *)

End convert. (* convert *)

(* The same sixteen bytes. *)
(* [W128 -> W128 -> Bool] *)
Definition equal_to := fun (x : W128) (y : W128) .
  (Byte.equal_to (byte15 x) (byte15 y)
   && (Byte.equal_to (byte14 x) (byte14 y)
   && (Byte.equal_to (byte13 x) (byte13 y)
   && (Byte.equal_to (byte12 x) (byte12 y)
   && (Byte.equal_to (byte11 x) (byte11 y)
   && (Byte.equal_to (byte10 x) (byte10 y)
   && (Byte.equal_to (byte9 x) (byte9 y)
   && (Byte.equal_to (byte8 x) (byte8 y)
   && (Byte.equal_to (byte7 x) (byte7 y)
   && (Byte.equal_to (byte6 x) (byte6 y)
   && (Byte.equal_to (byte5 x) (byte5 y)
   && (Byte.equal_to (byte4 x) (byte4 y)
   && (Byte.equal_to (byte3 x) (byte3 y)
   && (Byte.equal_to (byte2 x) (byte2 y)
   && (Byte.equal_to (byte1 x) (byte1 y)
   && Byte.equal_to (byte0 x) (byte0 y))))))))))))))))%bool.

Local Open Scope jw_w128_scope.

(* Equal bytes in each place make equal quad words; each law below is its
 * [Byte] counterpart taken byte by byte through this.
 *)
(* congruence *)
Lemma congruence
  : forall {a15 : Byte} {a14 : Byte} {a13 : Byte} {a12 : Byte}
      {a11 : Byte} {a10 : Byte} {a9 : Byte} {a8 : Byte}
      {a7 : Byte} {a6 : Byte} {a5 : Byte} {a4 : Byte}
      {a3 : Byte} {a2 : Byte} {a1 : Byte} {a0 : Byte}
      {b15 : Byte} {b14 : Byte} {b13 : Byte} {b12 : Byte}
      {b11 : Byte} {b10 : Byte} {b9 : Byte} {b8 : Byte}
      {b7 : Byte} {b6 : Byte} {b5 : Byte} {b4 : Byte}
      {b3 : Byte} {b2 : Byte} {b1 : Byte} {b0 : Byte},
      a15 = b15 -> a14 = b14 -> a13 = b13 -> a12 = b12 ->
      a11 = b11 -> a10 = b10 -> a9 = b9 -> a8 = b8 ->
      a7 = b7 -> a6 = b6 -> a5 = b5 -> a4 = b4 ->
      a3 = b3 -> a2 = b2 -> a1 = b1 -> a0 = b0 ->
      Word.W128.introduction a15 a14 a13 a12 a11 a10 a9 a8 a7 a6 a5 a4 a3 a2 a1 a0
      = Word.W128.introduction b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0.
Proof.
  intros a15 a14 a13 a12 a11 a10 a9 a8 a7 a6 a5 a4 a3 a2 a1 a0.
  intros b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0.
  intros e15 e14 e13 e12 e11 e10 e9 e8 e7 e6 e5 e4 e3 e2 e1 e0.
  leibniz &e15, &e14, &e13, &e12, &e11, &e10, &e9, &e8 in |- *.
  leibniz &e7, &e6, &e5, &e4, &e3, &e2, &e1, &e0 in |- *.
  quod idem est.
Qed.

Module flipping. (* flipping *)

(* flipping.involution *)
Theorem involution : forall (x : W128), ~. ~. x = x.
Proof.
  intros x.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  ipso
    (congruence
      (Byte.flipping.involution &x15) (Byte.flipping.involution &x14)
      (Byte.flipping.involution &x13) (Byte.flipping.involution &x12)
      (Byte.flipping.involution &x11) (Byte.flipping.involution &x10)
      (Byte.flipping.involution &x9)  (Byte.flipping.involution &x8)
      (Byte.flipping.involution &x7)  (Byte.flipping.involution &x6)
      (Byte.flipping.involution &x5)  (Byte.flipping.involution &x4)
      (Byte.flipping.involution &x3)  (Byte.flipping.involution &x2)
      (Byte.flipping.involution &x1)  (Byte.flipping.involution &x0)).
Qed.

End flipping. (* flipping *)

Module conjunction. (* conjunction *)

(* conjunction.associativity *)
Theorem associativity
  : forall (x : W128) (y : W128) (z : W128),
      (x &. y) &. z = x &. (y &. z).
Proof.
  intros x y z.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z15 z14 z13 z12 z11 z10 z9 z8 z7 z6 z5 z4 z3 z2 z1 z0 end.
  ipso
    (congruence
      (Byte.conjunction.associativity &x15 &y15 &z15)
      (Byte.conjunction.associativity &x14 &y14 &z14)
      (Byte.conjunction.associativity &x13 &y13 &z13)
      (Byte.conjunction.associativity &x12 &y12 &z12)
      (Byte.conjunction.associativity &x11 &y11 &z11)
      (Byte.conjunction.associativity &x10 &y10 &z10)
      (Byte.conjunction.associativity &x9 &y9 &z9)
      (Byte.conjunction.associativity &x8 &y8 &z8)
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
  : forall (x : W128) (y : W128), x &. y = y &. x.
Proof.
  intros x y.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 end.
  ipso
    (congruence
      (Byte.conjunction.commutativity &x15 &y15)
      (Byte.conjunction.commutativity &x14 &y14)
      (Byte.conjunction.commutativity &x13 &y13)
      (Byte.conjunction.commutativity &x12 &y12)
      (Byte.conjunction.commutativity &x11 &y11)
      (Byte.conjunction.commutativity &x10 &y10)
      (Byte.conjunction.commutativity &x9 &y9)
      (Byte.conjunction.commutativity &x8 &y8)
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
  : forall (x : W128), (~. Zero &. x = x) /\ (x &. ~. Zero = x).
Proof.
  intros x.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match (Byte.conjunction.identity &x15) with | left15 right15 end.
  match (Byte.conjunction.identity &x14) with | left14 right14 end.
  match (Byte.conjunction.identity &x13) with | left13 right13 end.
  match (Byte.conjunction.identity &x12) with | left12 right12 end.
  match (Byte.conjunction.identity &x11) with | left11 right11 end.
  match (Byte.conjunction.identity &x10) with | left10 right10 end.
  match (Byte.conjunction.identity &x9) with | left9 right9 end.
  match (Byte.conjunction.identity &x8) with | left8 right8 end.
  match (Byte.conjunction.identity &x7) with | left7 right7 end.
  match (Byte.conjunction.identity &x6) with | left6 right6 end.
  match (Byte.conjunction.identity &x5) with | left5 right5 end.
  match (Byte.conjunction.identity &x4) with | left4 right4 end.
  match (Byte.conjunction.identity &x3) with | left3 right3 end.
  match (Byte.conjunction.identity &x2) with | left2 right2 end.
  match (Byte.conjunction.identity &x1) with | left1 right1 end.
  match (Byte.conjunction.identity &x0) with | left0 right0 end.
  divide et impera.
  - ipso
      (congruence
        &left15 &left14 &left13 &left12 &left11 &left10 &left9 &left8
        &left7 &left6 &left5 &left4 &left3 &left2 &left1 &left0).
  - ipso
      (congruence
        &right15 &right14 &right13 &right12 &right11 &right10 &right9 &right8
        &right7 &right6 &right5 &right4 &right3 &right2 &right1 &right0).
Qed.

Module left. (* conjunction.left *)

Module distributivity. (* conjunction.left.distributivity *)

Module over. (* conjunction.left.distributivity.over *)

(* conjunction.left.distributivity.over.sejunction *)
Theorem sejunction
  : forall (x : W128) (y : W128) (z : W128),
      x &. (y ^. z) = (x &. y) ^. (x &. z).
Proof.
  intros x y z.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z15 z14 z13 z12 z11 z10 z9 z8 z7 z6 z5 z4 z3 z2 z1 z0 end.
  ipso
    (congruence
      (Byte.conjunction.left.distributivity.over.sejunction &x15 &y15 &z15)
      (Byte.conjunction.left.distributivity.over.sejunction &x14 &y14 &z14)
      (Byte.conjunction.left.distributivity.over.sejunction &x13 &y13 &z13)
      (Byte.conjunction.left.distributivity.over.sejunction &x12 &y12 &z12)
      (Byte.conjunction.left.distributivity.over.sejunction &x11 &y11 &z11)
      (Byte.conjunction.left.distributivity.over.sejunction &x10 &y10 &z10)
      (Byte.conjunction.left.distributivity.over.sejunction &x9 &y9 &z9)
      (Byte.conjunction.left.distributivity.over.sejunction &x8 &y8 &z8)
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
  : forall (x : W128) (y : W128) (z : W128),
      (y ^. z) &. x = (y &. x) ^. (z &. x).
Proof.
  intros x y z.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z15 z14 z13 z12 z11 z10 z9 z8 z7 z6 z5 z4 z3 z2 z1 z0 end.
  ipso
    (congruence
      (Byte.conjunction.right.distributivity.over.sejunction &x15 &y15 &z15)
      (Byte.conjunction.right.distributivity.over.sejunction &x14 &y14 &z14)
      (Byte.conjunction.right.distributivity.over.sejunction &x13 &y13 &z13)
      (Byte.conjunction.right.distributivity.over.sejunction &x12 &y12 &z12)
      (Byte.conjunction.right.distributivity.over.sejunction &x11 &y11 &z11)
      (Byte.conjunction.right.distributivity.over.sejunction &x10 &y10 &z10)
      (Byte.conjunction.right.distributivity.over.sejunction &x9 &y9 &z9)
      (Byte.conjunction.right.distributivity.over.sejunction &x8 &y8 &z8)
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
  : forall (x : W128) (y : W128) (z : W128),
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
  : forall (x : W128) (y : W128) (z : W128),
      (x |. y) |. z = x |. (y |. z).
Proof.
  intros x y z.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z15 z14 z13 z12 z11 z10 z9 z8 z7 z6 z5 z4 z3 z2 z1 z0 end.
  ipso
    (congruence
      (Byte.disjunction.associativity &x15 &y15 &z15)
      (Byte.disjunction.associativity &x14 &y14 &z14)
      (Byte.disjunction.associativity &x13 &y13 &z13)
      (Byte.disjunction.associativity &x12 &y12 &z12)
      (Byte.disjunction.associativity &x11 &y11 &z11)
      (Byte.disjunction.associativity &x10 &y10 &z10)
      (Byte.disjunction.associativity &x9 &y9 &z9)
      (Byte.disjunction.associativity &x8 &y8 &z8)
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
  : forall (x : W128) (y : W128), x |. y = y |. x.
Proof.
  intros x y.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 end.
  ipso
    (congruence
      (Byte.disjunction.commutativity &x15 &y15)
      (Byte.disjunction.commutativity &x14 &y14)
      (Byte.disjunction.commutativity &x13 &y13)
      (Byte.disjunction.commutativity &x12 &y12)
      (Byte.disjunction.commutativity &x11 &y11)
      (Byte.disjunction.commutativity &x10 &y10)
      (Byte.disjunction.commutativity &x9 &y9)
      (Byte.disjunction.commutativity &x8 &y8)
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
  : forall (x : W128), (Zero |. x = x) /\ (x |. Zero = x).
Proof.
  intros x.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match (Byte.disjunction.identity &x15) with | left15 right15 end.
  match (Byte.disjunction.identity &x14) with | left14 right14 end.
  match (Byte.disjunction.identity &x13) with | left13 right13 end.
  match (Byte.disjunction.identity &x12) with | left12 right12 end.
  match (Byte.disjunction.identity &x11) with | left11 right11 end.
  match (Byte.disjunction.identity &x10) with | left10 right10 end.
  match (Byte.disjunction.identity &x9) with | left9 right9 end.
  match (Byte.disjunction.identity &x8) with | left8 right8 end.
  match (Byte.disjunction.identity &x7) with | left7 right7 end.
  match (Byte.disjunction.identity &x6) with | left6 right6 end.
  match (Byte.disjunction.identity &x5) with | left5 right5 end.
  match (Byte.disjunction.identity &x4) with | left4 right4 end.
  match (Byte.disjunction.identity &x3) with | left3 right3 end.
  match (Byte.disjunction.identity &x2) with | left2 right2 end.
  match (Byte.disjunction.identity &x1) with | left1 right1 end.
  match (Byte.disjunction.identity &x0) with | left0 right0 end.
  divide et impera.
  - ipso
      (congruence
        &left15 &left14 &left13 &left12 &left11 &left10 &left9 &left8
        &left7 &left6 &left5 &left4 &left3 &left2 &left1 &left0).
  - ipso
      (congruence
        &right15 &right14 &right13 &right12 &right11 &right10 &right9 &right8
        &right7 &right6 &right5 &right4 &right3 &right2 &right1 &right0).
Qed.

End disjunction. (* disjunction *)

Module sejunction. (* sejunction *)

(* sejunction.associativity *)
Theorem associativity
  : forall (x : W128) (y : W128) (z : W128),
      (x ^. y) ^. z = x ^. (y ^. z).
Proof.
  intros x y z.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &z with | introduction z15 z14 z13 z12 z11 z10 z9 z8 z7 z6 z5 z4 z3 z2 z1 z0 end.
  ipso
    (congruence
      (Byte.sejunction.associativity &x15 &y15 &z15)
      (Byte.sejunction.associativity &x14 &y14 &z14)
      (Byte.sejunction.associativity &x13 &y13 &z13)
      (Byte.sejunction.associativity &x12 &y12 &z12)
      (Byte.sejunction.associativity &x11 &y11 &z11)
      (Byte.sejunction.associativity &x10 &y10 &z10)
      (Byte.sejunction.associativity &x9 &y9 &z9)
      (Byte.sejunction.associativity &x8 &y8 &z8)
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
  : forall (x : W128) (y : W128), x ^. y = y ^. x.
Proof.
  intros x y.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 end.
  ipso
    (congruence
      (Byte.sejunction.commutativity &x15 &y15)
      (Byte.sejunction.commutativity &x14 &y14)
      (Byte.sejunction.commutativity &x13 &y13)
      (Byte.sejunction.commutativity &x12 &y12)
      (Byte.sejunction.commutativity &x11 &y11)
      (Byte.sejunction.commutativity &x10 &y10)
      (Byte.sejunction.commutativity &x9 &y9)
      (Byte.sejunction.commutativity &x8 &y8)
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
  : forall (x : W128), (Zero ^. x = x) /\ (x ^. Zero = x).
Proof.
  intros x.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match (Byte.sejunction.identity &x15) with | left15 right15 end.
  match (Byte.sejunction.identity &x14) with | left14 right14 end.
  match (Byte.sejunction.identity &x13) with | left13 right13 end.
  match (Byte.sejunction.identity &x12) with | left12 right12 end.
  match (Byte.sejunction.identity &x11) with | left11 right11 end.
  match (Byte.sejunction.identity &x10) with | left10 right10 end.
  match (Byte.sejunction.identity &x9) with | left9 right9 end.
  match (Byte.sejunction.identity &x8) with | left8 right8 end.
  match (Byte.sejunction.identity &x7) with | left7 right7 end.
  match (Byte.sejunction.identity &x6) with | left6 right6 end.
  match (Byte.sejunction.identity &x5) with | left5 right5 end.
  match (Byte.sejunction.identity &x4) with | left4 right4 end.
  match (Byte.sejunction.identity &x3) with | left3 right3 end.
  match (Byte.sejunction.identity &x2) with | left2 right2 end.
  match (Byte.sejunction.identity &x1) with | left1 right1 end.
  match (Byte.sejunction.identity &x0) with | left0 right0 end.
  divide et impera.
  - ipso
      (congruence
        &left15 &left14 &left13 &left12 &left11 &left10 &left9 &left8
        &left7 &left6 &left5 &left4 &left3 &left2 &left1 &left0).
  - ipso
      (congruence
        &right15 &right14 &right13 &right12 &right11 &right10 &right9 &right8
        &right7 &right6 &right5 &right4 &right3 &right2 &right1 &right0).
Qed.

(* sejunction.irreflexivity *)
Theorem irreflexivity : forall (x : W128), x ^. x = Zero.
Proof.
  intros x.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  ipso
    (congruence
      (Byte.sejunction.irreflexivity &x15) (Byte.sejunction.irreflexivity &x14)
      (Byte.sejunction.irreflexivity &x13) (Byte.sejunction.irreflexivity &x12)
      (Byte.sejunction.irreflexivity &x11) (Byte.sejunction.irreflexivity &x10)
      (Byte.sejunction.irreflexivity &x9)  (Byte.sejunction.irreflexivity &x8)
      (Byte.sejunction.irreflexivity &x7)  (Byte.sejunction.irreflexivity &x6)
      (Byte.sejunction.irreflexivity &x5)  (Byte.sejunction.irreflexivity &x4)
      (Byte.sejunction.irreflexivity &x3)  (Byte.sejunction.irreflexivity &x2)
      (Byte.sejunction.irreflexivity &x1)  (Byte.sejunction.irreflexivity &x0)).
Qed.

End sejunction. (* sejunction *)

Module rotation. (* rotation *)

Module left. (* rotation.left *)

(* rotation.left.period *)
Theorem period : forall (x : W128), rotate.left x 128%n0 = x.
Proof.
  intros x.
  match &x with | introduction b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b15 with | introduction x127 x126 x125 x124 x123 x122 x121 x120 end.
  match &b14 with | introduction x119 x118 x117 x116 x115 x114 x113 x112 end.
  match &b13 with | introduction x111 x110 x109 x108 x107 x106 x105 x104 end.
  match &b12 with | introduction x103 x102 x101 x100 x99 x98 x97 x96 end.
  match &b11 with | introduction x95 x94 x93 x92 x91 x90 x89 x88 end.
  match &b10 with | introduction x87 x86 x85 x84 x83 x82 x81 x80 end.
  match &b9 with | introduction x79 x78 x77 x76 x75 x74 x73 x72 end.
  match &b8 with | introduction x71 x70 x69 x68 x67 x66 x65 x64 end.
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
  : forall (x : W128) (k : Nat0), rotate.right (rotate.left x k) k = x.
Proof.
  intros x k.
  match &k with | Zero | Positive n end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    extro &x.
    match n with | One | Successor (n' by IH) end per Nat.induction.
    + intros x.
      match &x with | introduction b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0 end.
      match &b15 with | introduction x127 x126 x125 x124 x123 x122 x121 x120 end.
      match &b14 with | introduction x119 x118 x117 x116 x115 x114 x113 x112 end.
      match &b13 with | introduction x111 x110 x109 x108 x107 x106 x105 x104 end.
      match &b12 with | introduction x103 x102 x101 x100 x99 x98 x97 x96 end.
      match &b11 with | introduction x95 x94 x93 x92 x91 x90 x89 x88 end.
      match &b10 with | introduction x87 x86 x85 x84 x83 x82 x81 x80 end.
      match &b9 with | introduction x79 x78 x77 x76 x75 x74 x73 x72 end.
      match &b8 with | introduction x71 x70 x69 x68 x67 x66 x65 x64 end.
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
      match &x with | introduction b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0 end.
      match &b15 with | introduction x127 x126 x125 x124 x123 x122 x121 x120 end.
      match &b14 with | introduction x119 x118 x117 x116 x115 x114 x113 x112 end.
      match &b13 with | introduction x111 x110 x109 x108 x107 x106 x105 x104 end.
      match &b12 with | introduction x103 x102 x101 x100 x99 x98 x97 x96 end.
      match &b11 with | introduction x95 x94 x93 x92 x91 x90 x89 x88 end.
      match &b10 with | introduction x87 x86 x85 x84 x83 x82 x81 x80 end.
      match &b9 with | introduction x79 x78 x77 x76 x75 x74 x73 x72 end.
      match &b8 with | introduction x71 x70 x69 x68 x67 x66 x65 x64 end.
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
          (Word.W128.introduction
            (Byte.introduction &x126 &x125 &x124 &x123 &x122 &x121 &x120 &x119)
            (Byte.introduction &x118 &x117 &x116 &x115 &x114 &x113 &x112 &x111)
            (Byte.introduction &x110 &x109 &x108 &x107 &x106 &x105 &x104 &x103)
            (Byte.introduction &x102 &x101 &x100 &x99 &x98 &x97 &x96 &x95)
            (Byte.introduction &x94 &x93 &x92 &x91 &x90 &x89 &x88 &x87)
            (Byte.introduction &x86 &x85 &x84 &x83 &x82 &x81 &x80 &x79)
            (Byte.introduction &x78 &x77 &x76 &x75 &x74 &x73 &x72 &x71)
            (Byte.introduction &x70 &x69 &x68 &x67 &x66 &x65 &x64 &x63)
            (Byte.introduction &x62 &x61 &x60 &x59 &x58 &x57 &x56 &x55)
            (Byte.introduction &x54 &x53 &x52 &x51 &x50 &x49 &x48 &x47)
            (Byte.introduction &x46 &x45 &x44 &x43 &x42 &x41 &x40 &x39)
            (Byte.introduction &x38 &x37 &x36 &x35 &x34 &x33 &x32 &x31)
            (Byte.introduction &x30 &x29 &x28 &x27 &x26 &x25 &x24 &x23)
            (Byte.introduction &x22 &x21 &x20 &x19 &x18 &x17 &x16 &x15)
            (Byte.introduction &x14 &x13 &x12 &x11 &x10 &x9 &x8 &x7)
            (Byte.introduction &x6 &x5 &x4 &x3 &x2 &x1 &x0 &x127)))
        in |- *.
      simpl in |- *.
      quod idem est.
Qed.

End left. (* rotation.left *)

Module right. (* rotation.right *)

(* rotation.right.period *)
Theorem period : forall (x : W128), rotate.right x 128%n0 = x.
Proof.
  intros x.
  match &x with | introduction b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b15 with | introduction x127 x126 x125 x124 x123 x122 x121 x120 end.
  match &b14 with | introduction x119 x118 x117 x116 x115 x114 x113 x112 end.
  match &b13 with | introduction x111 x110 x109 x108 x107 x106 x105 x104 end.
  match &b12 with | introduction x103 x102 x101 x100 x99 x98 x97 x96 end.
  match &b11 with | introduction x95 x94 x93 x92 x91 x90 x89 x88 end.
  match &b10 with | introduction x87 x86 x85 x84 x83 x82 x81 x80 end.
  match &b9 with | introduction x79 x78 x77 x76 x75 x74 x73 x72 end.
  match &b8 with | introduction x71 x70 x69 x68 x67 x66 x65 x64 end.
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
  : forall (x : W128) (k : Nat0), rotate.left (rotate.right x k) k = x.
Proof.
  intros x k.
  match &k with | Zero | Positive n end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    match n with | One | Successor (n' by IH) end per Nat.induction.
    + match &x with | introduction b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0 end.
      match &b15 with | introduction x127 x126 x125 x124 x123 x122 x121 x120 end.
      match &b14 with | introduction x119 x118 x117 x116 x115 x114 x113 x112 end.
      match &b13 with | introduction x111 x110 x109 x108 x107 x106 x105 x104 end.
      match &b12 with | introduction x103 x102 x101 x100 x99 x98 x97 x96 end.
      match &b11 with | introduction x95 x94 x93 x92 x91 x90 x89 x88 end.
      match &b10 with | introduction x87 x86 x85 x84 x83 x82 x81 x80 end.
      match &b9 with | introduction x79 x78 x77 x76 x75 x74 x73 x72 end.
      match &b8 with | introduction x71 x70 x69 x68 x67 x66 x65 x64 end.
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
      match (rotate.right.nat &x &n') with
      | introduction b15 b14 b13 b12 b11 b10 b9 b8 b7 b6 b5 b4 b3 b2 b1 b0 end.
      match &b15 with | introduction x127 x126 x125 x124 x123 x122 x121 x120 end.
      match &b14 with | introduction x119 x118 x117 x116 x115 x114 x113 x112 end.
      match &b13 with | introduction x111 x110 x109 x108 x107 x106 x105 x104 end.
      match &b12 with | introduction x103 x102 x101 x100 x99 x98 x97 x96 end.
      match &b11 with | introduction x95 x94 x93 x92 x91 x90 x89 x88 end.
      match &b10 with | introduction x87 x86 x85 x84 x83 x82 x81 x80 end.
      match &b9 with | introduction x79 x78 x77 x76 x75 x74 x73 x72 end.
      match &b8 with | introduction x71 x70 x69 x68 x67 x66 x65 x64 end.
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
 * quad word comes back unchanged.
 *)
(* conversion.bytes.section *)
Theorem section
  : forall (e : Endian) (x : W128), convert.from.bytes e (convert.into.bytes e x) = Some x.
Proof.
  intros e x.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &e with | Little | Big end; simpl in |- *; quod idem est.
Qed.

End bytes. (* conversion.bytes *)

End conversion. (* conversion *)

Module equality. (* equality *)

(* equality.reflection *)
Theorem reflection
  : forall (x : W128) (y : W128), equal_to x y = true <-> x = y.
Proof.
  intros x y.
  divide et impera.
  - intro e.
    match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
    match &y with | introduction y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 end.
    simpl equal_to, byte15, byte14, byte13, byte12, byte11, byte10, byte9, byte8 in &e.
    simpl byte7, byte6, byte5, byte4, byte3, byte2, byte1, byte0 in &e.
    modus aequans (Bool.conjunction.truth.specification _ _), &e |- s15.
    match &s15 with | e15 r15 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r15 |- s14.
    match &s14 with | e14 r14 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r14 |- s13.
    match &s13 with | e13 r13 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r13 |- s12.
    match &s12 with | e12 r12 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r12 |- s11.
    match &s11 with | e11 r11 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r11 |- s10.
    match &s10 with | e10 r10 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r10 |- s9.
    match &s9 with | e9 r9 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r9 |- s8.
    match &s8 with | e8 r8 end.
    modus aequans (Bool.conjunction.truth.specification _ _), &r8 |- s7.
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
        (modus aequans (Byte.equality.reflection &x15 &y15), &e15)
        (modus aequans (Byte.equality.reflection &x14 &y14), &e14)
        (modus aequans (Byte.equality.reflection &x13 &y13), &e13)
        (modus aequans (Byte.equality.reflection &x12 &y12), &e12)
        (modus aequans (Byte.equality.reflection &x11 &y11), &e11)
        (modus aequans (Byte.equality.reflection &x10 &y10), &e10)
        (modus aequans (Byte.equality.reflection &x9 &y9), &e9)
        (modus aequans (Byte.equality.reflection &x8 &y8), &e8)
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
    match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
    simpl equal_to, byte15, byte14, byte13, byte12, byte11, byte10, byte9, byte8 in |- *.
    simpl byte7, byte6, byte5, byte4, byte3, byte2, byte1, byte0 in |- *.
    leibniz
      (modus aequans (Byte.equality.reflection &x15 &x15), (Identity.reflexivity &x15)),
      (modus aequans (Byte.equality.reflection &x14 &x14), (Identity.reflexivity &x14)),
      (modus aequans (Byte.equality.reflection &x13 &x13), (Identity.reflexivity &x13)),
      (modus aequans (Byte.equality.reflection &x12 &x12), (Identity.reflexivity &x12)),
      (modus aequans (Byte.equality.reflection &x11 &x11), (Identity.reflexivity &x11)),
      (modus aequans (Byte.equality.reflection &x10 &x10), (Identity.reflexivity &x10)),
      (modus aequans (Byte.equality.reflection &x9 &x9), (Identity.reflexivity &x9)),
      (modus aequans (Byte.equality.reflection &x8 &x8), (Identity.reflexivity &x8))
      in |- *.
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

Instance W128_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End W128. (* Word.W128 *)

Abbreviation W128 := W128.T.

End Word. (* Word *)

Existing Instance Word.W128.W128_comparable.

Export (notations) Word.W128.

(* A quad word is written in hexadecimal, most significant digit first, and
 * prints back the same way, in thirty-two digits:
 * [0x000102030405060708090A0B0C0D0E0F%w128] has the most significant byte
 * [0x00] and the least significant [0x0F].
 *)
Number Notation Word.W128.T Word.W128.convert.from.numeral Word.W128.convert.into.numeral
  : jw_w128_scope.

(* Where a [W128] is expected, a literal or a notation reads in this scope
 * without its [%w128].
 *)
Bind Scope jw_w128_scope with Word.W128.T.
