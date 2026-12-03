(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Coding.Machine.Bit.
From JW Require Import Coding.Machine.Byte.
From JW Require Import Coding.Machine.Endian.
From JW Require Import Coding.Machine.Word.
From JW Require Import Core.All.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Collection.List.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Literal.Literal.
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

Module byte. (* byte *)

(* The most significant byte; [byte.fourteen] to [byte.zero] follow down in
 * significance.
 *)
(* byte.fifteen *)
(* [W128 -> Byte] *)
Definition fifteen := fun (x : W128) .
  match x with
  | Word.W128.introduction b15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => b15
  end.

(* byte.fourteen *)
(* [W128 -> Byte] *)
Definition fourteen := fun (x : W128) .
  match x with
  | Word.W128.introduction _ b14 _ _ _ _ _ _ _ _ _ _ _ _ _ _ => b14
  end.

(* byte.thirteen *)
(* [W128 -> Byte] *)
Definition thirteen := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ b13 _ _ _ _ _ _ _ _ _ _ _ _ _ => b13
  end.

(* byte.twelve *)
(* [W128 -> Byte] *)
Definition twelve := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ b12 _ _ _ _ _ _ _ _ _ _ _ _ => b12
  end.

(* byte.eleven *)
(* [W128 -> Byte] *)
Definition eleven := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ b11 _ _ _ _ _ _ _ _ _ _ _ => b11
  end.

(* byte.ten *)
(* [W128 -> Byte] *)
Definition ten := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ b10 _ _ _ _ _ _ _ _ _ _ => b10
  end.

(* byte.nine *)
(* [W128 -> Byte] *)
Definition nine := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ b9 _ _ _ _ _ _ _ _ _ => b9
  end.

(* byte.eight *)
(* [W128 -> Byte] *)
Definition eight := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ b8 _ _ _ _ _ _ _ _ => b8
  end.

(* byte.seven *)
(* [W128 -> Byte] *)
Definition seven := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ b7 _ _ _ _ _ _ _ => b7
  end.

(* byte.six *)
(* [W128 -> Byte] *)
Definition six := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ b6 _ _ _ _ _ _ => b6
  end.

(* byte.five *)
(* [W128 -> Byte] *)
Definition five := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ _ b5 _ _ _ _ _ => b5
  end.

(* byte.four *)
(* [W128 -> Byte] *)
Definition four := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ _ _ b4 _ _ _ _ => b4
  end.

(* byte.three *)
(* [W128 -> Byte] *)
Definition three := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ _ _ _ b3 _ _ _ => b3
  end.

(* byte.two *)
(* [W128 -> Byte] *)
Definition two := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ _ _ _ _ b2 _ _ => b2
  end.

(* byte.one *)
(* [W128 -> Byte] *)
Definition one := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ _ _ _ _ _ b1 _ => b1
  end.

(* byte.zero *)
(* [W128 -> Byte] *)
Definition zero := fun (x : W128) .
  match x with
  | Word.W128.introduction _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b0 => b0
  end.

End byte. (* byte *)

(* Zero *)
(* [W128] *)
Definition Zero :=
  Word.W128.introduction
    Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero
    Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero Byte.Zero.

(* flip *)
(* [W128 -> W128] *)
Definition flip := fun (x : W128) .
  Word.W128.introduction
    (Byte.flip (byte.fifteen x)) (Byte.flip (byte.fourteen x)) (Byte.flip (byte.thirteen x)) (Byte.flip (byte.twelve x))
    (Byte.flip (byte.eleven x)) (Byte.flip (byte.ten x)) (Byte.flip (byte.nine x)) (Byte.flip (byte.eight x))
    (Byte.flip (byte.seven x)) (Byte.flip (byte.six x)) (Byte.flip (byte.five x)) (Byte.flip (byte.four x))
    (Byte.flip (byte.three x)) (Byte.flip (byte.two x)) (Byte.flip (byte.one x)) (Byte.flip (byte.zero x)).

Notation "~. x" := (flip x) (only parsing)
  : jw_w128_scope.

(* Byte by byte. *)
(* and *)
(* [W128 -> W128 -> W128] *)
Definition and := fun (x : W128) (y : W128) .
  Word.W128.introduction
    (Byte.and (byte.fifteen x) (byte.fifteen y)) (Byte.and (byte.fourteen x) (byte.fourteen y))
    (Byte.and (byte.thirteen x) (byte.thirteen y)) (Byte.and (byte.twelve x) (byte.twelve y))
    (Byte.and (byte.eleven x) (byte.eleven y)) (Byte.and (byte.ten x) (byte.ten y))
    (Byte.and (byte.nine x) (byte.nine y)) (Byte.and (byte.eight x) (byte.eight y))
    (Byte.and (byte.seven x) (byte.seven y)) (Byte.and (byte.six x) (byte.six y))
    (Byte.and (byte.five x) (byte.five y)) (Byte.and (byte.four x) (byte.four y))
    (Byte.and (byte.three x) (byte.three y)) (Byte.and (byte.two x) (byte.two y))
    (Byte.and (byte.one x) (byte.one y)) (Byte.and (byte.zero x) (byte.zero y)).

Notation "x &. y" := (and x y) (only parsing)
  : jw_w128_scope.

(* or *)
(* [W128 -> W128 -> W128] *)
Definition or := fun (x : W128) (y : W128) .
  Word.W128.introduction
    (Byte.or (byte.fifteen x) (byte.fifteen y)) (Byte.or (byte.fourteen x) (byte.fourteen y))
    (Byte.or (byte.thirteen x) (byte.thirteen y)) (Byte.or (byte.twelve x) (byte.twelve y))
    (Byte.or (byte.eleven x) (byte.eleven y)) (Byte.or (byte.ten x) (byte.ten y))
    (Byte.or (byte.nine x) (byte.nine y)) (Byte.or (byte.eight x) (byte.eight y))
    (Byte.or (byte.seven x) (byte.seven y)) (Byte.or (byte.six x) (byte.six y))
    (Byte.or (byte.five x) (byte.five y)) (Byte.or (byte.four x) (byte.four y))
    (Byte.or (byte.three x) (byte.three y)) (Byte.or (byte.two x) (byte.two y))
    (Byte.or (byte.one x) (byte.one y)) (Byte.or (byte.zero x) (byte.zero y)).

Notation "x |. y" := (or x y) (only parsing)
  : jw_w128_scope.

(* xor *)
(* [W128 -> W128 -> W128] *)
Definition xor := fun (x : W128) (y : W128) .
  Word.W128.introduction
    (Byte.xor (byte.fifteen x) (byte.fifteen y)) (Byte.xor (byte.fourteen x) (byte.fourteen y))
    (Byte.xor (byte.thirteen x) (byte.thirteen y)) (Byte.xor (byte.twelve x) (byte.twelve y))
    (Byte.xor (byte.eleven x) (byte.eleven y)) (Byte.xor (byte.ten x) (byte.ten y))
    (Byte.xor (byte.nine x) (byte.nine y)) (Byte.xor (byte.eight x) (byte.eight y))
    (Byte.xor (byte.seven x) (byte.seven y)) (Byte.xor (byte.six x) (byte.six y))
    (Byte.xor (byte.five x) (byte.five y)) (Byte.xor (byte.four x) (byte.four y))
    (Byte.xor (byte.three x) (byte.three y)) (Byte.xor (byte.two x) (byte.two y))
    (Byte.xor (byte.one x) (byte.one y)) (Byte.xor (byte.zero x) (byte.zero y)).

Notation "x ^. y" := (xor x y) (only parsing)
  : jw_w128_scope.

Module rotate. (* rotate *)

Module left. (* rotate.left *)

(* [k] places toward the most significant end, each bit leaving there coming
 * back at the other; one place first, then [k - 1]. The bit leaving each
 * byte at its top enters the next byte up at its bottom. The step takes its
 * argument apart once, by one pattern: through [byte.fifteen] to [byte.zero] it would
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

Module append. (* append *)

(* [x] with the four bits of a hexadecimal digit shifted in at the least
 * significant end, or [None] when that would push a 1 out at the other, so
 * that a literal past thirty-two significant digits is refused.
 *)
(* append.digit *)
(* [Option W128 -> Bit -> Bit -> Bit -> Bit -> Option W128] *)
Definition digit := fun (x : Option W128) (d3 : Bit) (d2 : Bit) (d1 : Bit) (d0 : Bit) .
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

End append. (* append *)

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
(* [W128 -> Literal.Unsigned] *)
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
      Literal.Unsigned.HEX
        (Byte.digit.hex x127 x126 x125 x124
        (Byte.digit.hex x123 x122 x121 x120
        (Byte.digit.hex x119 x118 x117 x116
        (Byte.digit.hex x115 x114 x113 x112
        (Byte.digit.hex x111 x110 x109 x108
        (Byte.digit.hex x107 x106 x105 x104
        (Byte.digit.hex x103 x102 x101 x100
        (Byte.digit.hex x99 x98 x97 x96
        (Byte.digit.hex x95 x94 x93 x92
        (Byte.digit.hex x91 x90 x89 x88
        (Byte.digit.hex x87 x86 x85 x84
        (Byte.digit.hex x83 x82 x81 x80
        (Byte.digit.hex x79 x78 x77 x76
        (Byte.digit.hex x75 x74 x73 x72
        (Byte.digit.hex x71 x70 x69 x68
        (Byte.digit.hex x67 x66 x65 x64
        (Byte.digit.hex x63 x62 x61 x60
        (Byte.digit.hex x59 x58 x57 x56
        (Byte.digit.hex x55 x54 x53 x52
        (Byte.digit.hex x51 x50 x49 x48
        (Byte.digit.hex x47 x46 x45 x44
        (Byte.digit.hex x43 x42 x41 x40
        (Byte.digit.hex x39 x38 x37 x36
        (Byte.digit.hex x35 x34 x33 x32
        (Byte.digit.hex x31 x30 x29 x28
        (Byte.digit.hex x27 x26 x25 x24
        (Byte.digit.hex x23 x22 x21 x20
        (Byte.digit.hex x19 x18 x17 x16
        (Byte.digit.hex x15 x14 x13 x12
        (Byte.digit.hex x11 x10 x9 x8
        (Byte.digit.hex x7 x6 x5 x4
        (Byte.digit.hex x3 x2 x1 x0
          Literal.HEX.Unsigned.End))))))))))))))))))))))))))))))))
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
(* convert.from.hex *)
(* [Option W128 -> Literal.HEX.Unsigned -> Option W128] *)
Fixpoint hex (x : Option W128) (h : Literal.HEX.Unsigned) : Option W128 :=
  match h with
  | Literal.HEX.Unsigned.End         =>
      x
  | Literal.HEX.Unsigned.Zero h'     =>
      hex (append.digit x 0 0 0 0) h'
  | Literal.HEX.Unsigned.One h'      =>
      hex (append.digit x 0 0 0 1) h'
  | Literal.HEX.Unsigned.Two h'      =>
      hex (append.digit x 0 0 1 0) h'
  | Literal.HEX.Unsigned.Three h'    =>
      hex (append.digit x 0 0 1 1) h'
  | Literal.HEX.Unsigned.Four h'     =>
      hex (append.digit x 0 1 0 0) h'
  | Literal.HEX.Unsigned.Five h'     =>
      hex (append.digit x 0 1 0 1) h'
  | Literal.HEX.Unsigned.Six h'      =>
      hex (append.digit x 0 1 1 0) h'
  | Literal.HEX.Unsigned.Seven h'    =>
      hex (append.digit x 0 1 1 1) h'
  | Literal.HEX.Unsigned.Eight h'    =>
      hex (append.digit x 1 0 0 0) h'
  | Literal.HEX.Unsigned.Nine h'     =>
      hex (append.digit x 1 0 0 1) h'
  | Literal.HEX.Unsigned.Ten h'      =>
      hex (append.digit x 1 0 1 0) h'
  | Literal.HEX.Unsigned.Eleven h'   =>
      hex (append.digit x 1 0 1 1) h'
  | Literal.HEX.Unsigned.Twelve h'   =>
      hex (append.digit x 1 1 0 0) h'
  | Literal.HEX.Unsigned.Thirteen h' =>
      hex (append.digit x 1 1 0 1) h'
  | Literal.HEX.Unsigned.Fourteen h' =>
      hex (append.digit x 1 1 1 0) h'
  | Literal.HEX.Unsigned.Fifteen h'  =>
      hex (append.digit x 1 1 1 1) h'
  end.

(* A literal in hexadecimal, read as the bits it spells; a decimal one is
 * refused, since a quad word is bits and not a number.
 *)
(* convert.from.numeral *)
(* [Literal.Unsigned -> Option W128] *)
Definition numeral := fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC _     => None
  | Literal.Unsigned.HEX h => convert.from.hex (Some Zero) h
  end.

End from. (* convert.from *)

End convert. (* convert *)

(* The same bytes in the same places. *)
(* equal_to *)
(* [W128 -> W128 -> Bool] *)
Definition equal_to := fun (x : W128) (y : W128) .
  List.equal_to Byte.equal_to (convert.into.bytes Endian.Big x) (convert.into.bytes Endian.Big y).

Local Open Scope jw_w128_scope.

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

(* [W128] as a [Word.Width]: its operations, each tied to the bytes by
 * computation, and its rotation laws above. [Word.Laws] gives the laws of
 * the operations from these.
 *)
Module Width <: Word.Width.

(* Width.T *)
Definition T := T.
(* Width.bits *)
Definition bits := 128%n0.
(* Width.Zero *)
Definition Zero := Zero.
(* Width.flip *)
Definition flip := flip.
(* Width.and *)
Definition and := and.
(* Width.or *)
Definition or := or.
(* Width.xor *)
Definition xor := xor.

Module rotate. (* Width.rotate *)

(* Width.rotate.left *)
Definition left := rotate.left.
(* Width.rotate.right *)
Definition right := rotate.right.

End rotate. (* Width.rotate *)

Module shift. (* Width.shift *)

(* Width.shift.left *)
Definition left := shift.left.
(* Width.shift.right *)
Definition right := shift.right.

End shift. (* Width.shift *)

Module convert. (* Width.convert *)

Module into. (* Width.convert.into *)

(* Width.convert.into.bytes *)
Definition bytes := convert.into.bytes.

End into. (* Width.convert.into *)

Module from. (* Width.convert.from *)

(* Width.convert.from.bytes *)
Definition bytes := convert.from.bytes.

End from. (* Width.convert.from *)

End convert. (* Width.convert *)

(* Width.equal_to *)
Definition equal_to := equal_to.

Module conversion. (* Width.conversion *)

Module bytes. (* Width.conversion.bytes *)

(* Width.conversion.bytes.section *)
Theorem section
  : forall (e : Endian) (x : T), convert.from.bytes e (convert.into.bytes e x) = Some x.
Proof.
  intros e x.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &e with | Little | Big end; ipso (Identity.reflexivity _).
Qed.

(* Width.conversion.bytes.zero *)
Theorem zero
  : forall (e : Endian) (x : T),
      convert.into.bytes e Zero = List.map (fun (b : Byte) . Byte.Zero) (convert.into.bytes e x).
Proof.
  intros e x.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &e with | Little | Big end; ipso (Identity.reflexivity _).
Qed.

(* Width.conversion.bytes.flipping *)
Theorem flipping
  : forall (e : Endian) (x : T),
      convert.into.bytes e (flip x) = List.map Byte.flip (convert.into.bytes e x).
Proof.
  intros e x.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &e with | Little | Big end; ipso (Identity.reflexivity _).
Qed.

(* Width.conversion.bytes.conjunction *)
Theorem conjunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (and x y)
      = List.zip.with' Byte.and (convert.into.bytes e x) (convert.into.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &e with | Little | Big end; ipso (Identity.reflexivity _).
Qed.

(* Width.conversion.bytes.disjunction *)
Theorem disjunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (or x y)
      = List.zip.with' Byte.or (convert.into.bytes e x) (convert.into.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &e with | Little | Big end; ipso (Identity.reflexivity _).
Qed.

(* Width.conversion.bytes.sejunction *)
Theorem sejunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (xor x y)
      = List.zip.with' Byte.xor (convert.into.bytes e x) (convert.into.bytes e y).
Proof.
  intros e x y.
  match &x with | introduction x15 x14 x13 x12 x11 x10 x9 x8 x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction y15 y14 y13 y12 y11 y10 y9 y8 y7 y6 y5 y4 y3 y2 y1 y0 end.
  match &e with | Little | Big end; ipso (Identity.reflexivity _).
Qed.

(* Width.conversion.bytes.equality *)
Theorem equality
  : forall (x : T) (y : T),
      equal_to x y
      = List.equal_to Byte.equal_to
          (convert.into.bytes Endian.Big x) (convert.into.bytes Endian.Big y).
Proof.
  intros x y.
  ipso (Identity.reflexivity (equal_to &x &y)).
Qed.

End bytes. (* Width.conversion.bytes *)

End conversion. (* Width.conversion *)

Module rotation. (* Width.rotation *)

Module left. (* Width.rotation.left *)

(* Width.rotation.left.period *)
Definition period := Word.W128.rotation.left.period.
(* Width.rotation.left.inverse *)
Definition inverse := Word.W128.rotation.left.inverse.

End left. (* Width.rotation.left *)

Module right. (* Width.rotation.right *)

(* Width.rotation.right.period *)
Definition period := Word.W128.rotation.right.period.
(* Width.rotation.right.inverse *)
Definition inverse := Word.W128.rotation.right.inverse.

End right. (* Width.rotation.right *)

End rotation. (* Width.rotation *)

End Width.

Include Word.Laws Width.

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

Bind Scope jw_w128_scope with Word.W128.T.
