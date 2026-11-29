(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.AbelianGroup.
From JW Require Import Algebra.Commutative.
From JW Require Import Algebra.Group.
From JW Require Import Algebra.Monoid.
From JW Require Import Algebra.Ring.
From JW Require Import Algebra.Semigroup.
From JW Require Import Core.All.
From JW Require Import Data.Base.Comparison.
From JW Require Import Data.Comparable.
From JW Require Import Data.Discernible.
From JW Require Import Data.Machine.Bit.
From JW Require Import Data.Machine.Byte.
From JW Require Import Data.Machine.Modular.
From JW Require Import Data.Machine.Unsigned.
From JW Require Import Data.Number.Binary.SignedBin.
From JW Require Import Data.Number.Binary.Bin.
From JW Require Import Data.Number.Binary.Bin0.
From JW Require Import Data.Number.Nat.
From JW Require Import Data.Number.Nat0.
From JW Require Import Data.Number.Numeral.
From JW Require Import Data.Option.
From JW Require Import Data.Product.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.

Local Unset Elimination Schemes.

(* An unsigned integer of eight bits: a [Byte] read as a number from 0 to
 * 255 (2^8 - 1), its arithmetic wrapping modulo 256 (2^8). In this file
 * [100000000] is 2^8, written in binary digits.
 *)

Module UInt8. (* UInt8 *)

Inductive T : Type :=
  | introduction : Byte -> T.

Abbreviation UInt8 := T.

(* The number of values, 256 (2^8), the arithmetic wrapping modulo it. *)
(* [Bin] *)
Definition modulus := 100000000%b.

(* [UInt8] *)
Definition Zero := UInt8.introduction Byte.Zero.

(* [UInt8] *)
Definition One :=
  UInt8.introduction
    (Byte.introduction
      0 0 0 0 0 0 0 1).

(* The greatest value, 255: every bit set. *)
(* [UInt8] *)
Definition Max :=
  UInt8.introduction
    (Byte.introduction
      1 1 1 1 1 1 1 1).

(* [UInt8 -> Nat0 -> UInt8] *)
Definition shift_left := fun (x : UInt8) (k : Nat0) .
  match x with
  | UInt8.introduction b => UInt8.introduction (Byte.shift_left b k)
  end.

(* [UInt8 -> Nat0 -> UInt8] *)
Definition shift_right := fun (x : UInt8) (k : Nat0) .
  match x with
  | UInt8.introduction b => UInt8.introduction (Byte.shift_right b k)
  end.

(* [x] with [b] written after its lowest bit, the highest bit dropped. *)
(* [Bit -> UInt8 -> UInt8] *)
Definition append_bit := fun (b : Bit) (x : UInt8) .
  match x with
  | UInt8.introduction (Byte.introduction _ x6 x5 x4 x3 x2 x1 x0) =>
      UInt8.introduction (Byte.introduction x6 x5 x4 x3 x2 x1 x0 b)
  end.

(* The carry out and the sum of [carry + x + y], the carry rippling up from
 * the least significant place.
 *)
(* [Bit -> UInt8 -> UInt8 -> Product Bit UInt8] *)
Definition add_with_carry := fun (carry : Bit) (x : UInt8) (y : UInt8) .
  match x with
  | UInt8.introduction (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      match y with
      | UInt8.introduction (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
          let r0 := Bit.add_with_carry carry x0 y0 in
          let r1 := Bit.add_with_carry (pi_1 r0) x1 y1 in
          let r2 := Bit.add_with_carry (pi_1 r1) x2 y2 in
          let r3 := Bit.add_with_carry (pi_1 r2) x3 y3 in
          let r4 := Bit.add_with_carry (pi_1 r3) x4 y4 in
          let r5 := Bit.add_with_carry (pi_1 r4) x5 y5 in
          let r6 := Bit.add_with_carry (pi_1 r5) x6 y6 in
          let r7 := Bit.add_with_carry (pi_1 r6) x7 y7 in
          (pi_1 r7,
            UInt8.introduction
              (Byte.introduction
                (pi_2 r7) (pi_2 r6) (pi_2 r5) (pi_2 r4)
                (pi_2 r3) (pi_2 r2) (pi_2 r1) (pi_2 r0)))
      end
  end%prod.

(* [UInt8 -> UInt8 -> UInt8] *)
Definition add := fun (x : UInt8) (y : UInt8) . (pi_2 (add_with_carry 0 x y))%prod.

(* [only parsing] keeps goals printing the operations by name. *)
Notation "x + y" := (add x y) (only parsing)
  : jw_uint8_scope.

(* The borrow out and the difference of [x - y - borrow], the borrow
 * rippling up as the carry does in [add_with_carry].
 *)
(* [Bit -> UInt8 -> UInt8 -> Product Bit UInt8] *)
Definition sub_with_borrow := fun (borrow : Bit) (x : UInt8) (y : UInt8) .
  match x with
  | UInt8.introduction (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      match y with
      | UInt8.introduction (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
          let r0 := Bit.sub_with_borrow borrow x0 y0 in
          let r1 := Bit.sub_with_borrow (pi_1 r0) x1 y1 in
          let r2 := Bit.sub_with_borrow (pi_1 r1) x2 y2 in
          let r3 := Bit.sub_with_borrow (pi_1 r2) x3 y3 in
          let r4 := Bit.sub_with_borrow (pi_1 r3) x4 y4 in
          let r5 := Bit.sub_with_borrow (pi_1 r4) x5 y5 in
          let r6 := Bit.sub_with_borrow (pi_1 r5) x6 y6 in
          let r7 := Bit.sub_with_borrow (pi_1 r6) x7 y7 in
          (pi_1 r7,
            UInt8.introduction
              (Byte.introduction
                (pi_2 r7) (pi_2 r6) (pi_2 r5) (pi_2 r4)
                (pi_2 r3) (pi_2 r2) (pi_2 r1) (pi_2 r0)))
      end
  end%prod.

(* [UInt8 -> UInt8 -> UInt8] *)
Definition sub := fun (x : UInt8) (y : UInt8) . (pi_2 (sub_with_borrow 0 x y))%prod.

Notation "x - y" := (sub x y) (only parsing)
  : jw_uint8_scope.

(* The two's complement: [x] taken from [Zero], wrapping. *)
(* [UInt8 -> UInt8] *)
Definition negate := fun (x : UInt8) . sub Zero x.

Notation "- x" := (negate x)
  (at level 35, right associativity, only parsing)
  : jw_uint8_scope.

(* [y]'s bits from the most significant, each step doubling the product so
 * far and adding [x] for a 1, all modulo 256.
 *)
(* [UInt8 -> UInt8 -> UInt8] *)
Definition mul := fun (x : UInt8) (y : UInt8) .
  let step := fun (p : UInt8) (b : Bit) .
    add (shift_left p 1%n0)
      match b with
      | 0%bit => Zero
      | 1%bit => x
      end in
  match y with
  | UInt8.introduction (Byte.introduction y7 y6 y5 y4 y3 y2 y1 y0) =>
      step (step (step (step (step (step (step (step Zero y7) y6) y5) y4) y3) y2) y1) y0
  end.

Notation "x * y" := (mul x y) (only parsing)
  : jw_uint8_scope.

Module convert. (* convert *)

Module into. (* convert.into *)

(* [UInt8 -> Byte] *)
Definition byte := fun (x : UInt8) .
  match x with
  | UInt8.introduction b => b
  end.

(* The bits read as a number in base two, the most significant first; [10]
 * is two in binary digits.
 *)
(* [UInt8 -> Bin0] *)
Definition b0 := fun (x : UInt8) .
  match x with
  | UInt8.introduction (Byte.introduction x7 x6 x5 x4 x3 x2 x1 x0) =>
      (10 * (10 * (10 * (10 * (10 * (10 * (10 * Bit.convert.into.b0 x7
        + Bit.convert.into.b0 x6) + Bit.convert.into.b0 x5) + Bit.convert.into.b0 x4)
        + Bit.convert.into.b0 x3) + Bit.convert.into.b0 x2) + Bit.convert.into.b0 x1)
        + Bit.convert.into.b0 x0)%b0
  end.

(* The value as a [SignedBin], through [convert.into.b0]. *)
(* [UInt8 -> SignedBin] *)
Definition b_signed := fun (x : UInt8) . SignedBin.convert.from.b0 (convert.into.b0 x).

(* The value in [Nat0], through [convert.into.b0]; [Nat0] is unary, so it is
 * for stating and proving, and computing goes through [convert.into.b0].
 *)
(* [UInt8 -> Nat0] *)
Definition nat0 := fun (x : UInt8) . Bin0.convert.into.nat0 (convert.into.b0 x).

(* [x] as a literal, in decimal. *)
(* [UInt8 -> Numeral.Unsigned] *)
Definition numeral := fun (x : UInt8) .
  Numeral.Unsigned.Decimal (Bin0.convert.into.decimal (convert.into.b0 x)).

End into. (* convert.into *)

Module from. (* convert.from *)

(* [Byte -> UInt8] *)
Definition byte := fun (b : Byte) . UInt8.introduction b.

(* [p] modulo 256, its bits appended from the most significant. *)
(* [Bin -> UInt8] *)
Fixpoint b (p : Bin) : UInt8 :=
  match p with
  | Bin.One   => One
  | Bin.b0 p' => append_bit 0 (b p')
  | Bin.b1 p' => append_bit 1 (b p')
  end.

(* [Bin0 -> UInt8] *)
Definition b0 := fun (n : Bin0) .
  match n with
  | Bin0.Zero       => Zero
  | Bin0.Positive p => convert.from.b p
  end.

(* [Nat -> UInt8] *)
Definition nat := fun (n : Nat) . convert.from.b (Bin.convert.from.nat n).

(* [Nat0 -> UInt8] *)
Definition nat0 := fun (n : Nat0) . convert.from.b0 (Bin0.convert.from.nat0 n).

(* [z] modulo 256 (2^8), a negative [z] counted down from 256. *)
(* [SignedBin -> UInt8] *)
Definition b_signed := fun (z : SignedBin) .
  match z with
  | SignedBin.Negative p => negate (convert.from.b p)
  | SignedBin.Zero       => Zero
  | SignedBin.Positive p => convert.from.b p
  end.

(* A literal of 0 to 255, in decimal or hexadecimal, read in binary; any
 * larger is refused.
 *)
(* [Numeral.Unsigned -> Option UInt8] *)
Definition numeral := fun (u : Numeral.Unsigned) .
  let value :=
    match u with
    | Numeral.Unsigned.Decimal d     => Bin0.convert.from.decimal 0%b0 d
    | Numeral.Unsigned.Hexadecimal h => Bin0.convert.from.hexadecimal 0%b0 h
    end in
  match Bin0.compare value modulus with
  | Comparison.Lt => Some (convert.from.b0 value)
  | Comparison.Eq => None
  | Comparison.Gt => None
  end.

End from. (* convert.from *)

End convert. (* convert *)

(* From here to the end of the module a [UInt8] stands where a [Bin0] is
 * expected, read as its value; the conversion is printed.
 *)
Local Coercion convert.into.b0 : T >-> Bin0.
Add Printing Coercion convert.into.b0.

(* The flag and the wrapped product: the flag is set when the product of the
 * values is not below the modulus, as the high half of the full product is
 * then not zero.
 *)
(* [UInt8 -> UInt8 -> Product Bit UInt8] *)
Definition mul_with_overflow := fun (x : UInt8) (y : UInt8) .
  (match Bin0.compare (convert.into.b0 x * convert.into.b0 y)%b0
          (Bin0.Positive modulus) with
    | Comparison.Lt => 0%bit
    | Comparison.Eq => 1%bit
    | Comparison.Gt => 1%bit
    end,
    mul x y)%prod.

(* The quotient through [Bin0], [None] when [y] is zero. It is at most
 * [x], so it always fits.
 *)
(* [UInt8 -> UInt8 -> Option UInt8] *)
Definition divide := fun (x : UInt8) (y : UInt8) .
  match convert.into.b0 y with
  | Bin0.Zero       => None
  | Bin0.Positive d => Some (convert.from.b0 (x /. d)%b0)
  end.

Notation "x /. y" := (divide x y) (only parsing)
  : jw_uint8_scope.

(* The remainder through [Bin0], [None] when [y] is zero. *)
(* [UInt8 -> UInt8 -> Option UInt8] *)
Definition modulo := fun (x : UInt8) (y : UInt8) .
  match convert.into.b0 y with
  | Bin0.Zero       => None
  | Bin0.Positive d => Some (convert.from.b0 (x %. d)%b0)
  end.

Notation "x %. y" := (modulo x y) (only parsing)
  : jw_uint8_scope.

(* [UInt8 -> UInt8 -> Prop] *)
Definition LessThan := fun (x : UInt8) (y : UInt8) .
  (convert.into.b0 x < convert.into.b0 y)%b0.

Notation "x < y" := (LessThan x y) (only parsing)
  : jw_uint8_scope.

(* [UInt8 -> UInt8 -> Prop] *)
Definition LessOrEqual := fun (x : UInt8) (y : UInt8) . x = y \/ LessThan x y.

Notation "x <= y" := (LessOrEqual x y) (only parsing)
  : jw_uint8_scope.

Notation "x > y" := (LessThan y x) (only parsing)
  : jw_uint8_scope.
Notation "x >= y" := (LessOrEqual y x) (only parsing)
  : jw_uint8_scope.

Notation "'(<)'" := LessThan (only parsing)
  : jw_uint8_scope.
Notation "'(<=)'" := LessOrEqual (only parsing)
  : jw_uint8_scope.

(* [UInt8 -> UInt8 -> Comparison] *)
Definition compare := fun (x : UInt8) (y : UInt8) .
  Bin0.compare (convert.into.b0 x) (convert.into.b0 y).

(* [UInt8 -> UInt8 -> Bool] *)
Abbreviation eq := (Comparable.eq compare).

(* [UInt8 -> UInt8 -> Bool] *)
Abbreviation le := (Comparable.le compare).

(* [UInt8 -> UInt8 -> Bool] *)
Abbreviation lt := (Comparable.lt compare).

(* [UInt8 -> UInt8 -> Bool] *)
Abbreviation ge := (Comparable.ge compare).

(* [UInt8 -> UInt8 -> Bool] *)
Abbreviation gt := (Comparable.gt compare).

(* [UInt8 -> UInt8 -> UInt8] *)
Abbreviation min := (Comparable.min compare).

(* [UInt8 -> UInt8 -> UInt8] *)
Abbreviation max := (Comparable.max compare).

(* [UInt8 -> UInt8 -> Bool] *)
Abbreviation equivalent := Discernible.equivalent.

(* [UInt8 -> UInt8 -> Bool] *)
Abbreviation discern := Discernible.discern.

Local Open Scope jw_uint8_scope.

Module conversion. (* conversion *)

(* conversion.zero *)
Theorem zero : convert.into.b0 Zero = 0%b0.
Proof.
  simpl in |- *.
  quod idem est.
Qed.

(* conversion.one *)
Theorem one : convert.into.b0 One = 1%b0.
Proof.
  simpl in |- *.
  quod idem est.
Qed.

(* conversion.boundedness *)
Theorem boundedness : forall (x : UInt8), (x < modulus)%b0.
Proof.
  intros x.
  match &x with | introduction xb end.
  match &xb with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  simpl convert.into.b0 in |- *.
  ipso
    (Bit.conversion.binary.boundedness.propagation _ _ _
      (Bit.conversion.binary.boundedness.propagation _ _ _
        (Bit.conversion.binary.boundedness.propagation _ _ _
          (Bit.conversion.binary.boundedness.propagation _ _ _
            (Bit.conversion.binary.boundedness.propagation _ _ _
              (Bit.conversion.binary.boundedness.propagation _ _ _
                (Bit.conversion.binary.boundedness.propagation _ _ _
                  (Bit.conversion.binary.boundedness &x7)))))))).
Qed.

(* conversion.injectivity *)
Theorem injectivity
  : forall {x : UInt8} {y : UInt8}, convert.into.b0 x = convert.into.b0 y -> x = y.
Proof.
  intros x y e.
  match &x with | introduction xb end.
  match &xb with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction yb end.
  match &yb with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl convert.into.b0 in &e.
  match (Bit.conversion.binary.halving.injectivity &e) with | e1 b0 end.
  match (Bit.conversion.binary.halving.injectivity &e1) with | e2 b1 end.
  match (Bit.conversion.binary.halving.injectivity &e2) with | e3 b2 end.
  match (Bit.conversion.binary.halving.injectivity &e3) with | e4 b3 end.
  match (Bit.conversion.binary.halving.injectivity &e4) with | e5 b4 end.
  match (Bit.conversion.binary.halving.injectivity &e5) with | e6 b5 end.
  match (Bit.conversion.binary.halving.injectivity &e6) with | e7 b6 end.
  leibniz
    &b0, &b1, &b2, &b3, &b4, &b5, &b6, (Bit.conversion.binary.injectivity &e7)
    in |- *.
  quod idem est.
Qed.

(* The numbers are added place by place from the most significant, each
 * place one [Bit.conversion.binary.carry.propagation] around the places
 * above it.
 *)
(* conversion.carry *)
Theorem carry
  : forall (carry : Bit) (x : UInt8) (y : UInt8),
      (Bit.convert.into.b0 carry + x + y
        = modulus * Bit.convert.into.b0 (pi_1 (add_with_carry carry x y))%prod
          + (pi_2 (add_with_carry carry x y))%prod)%b0.
Proof.
  intros carry x y.
  match &x with | introduction xb end.
  match &xb with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction yb end.
  match &yb with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl convert.into.b0, add_with_carry in |- *.
  ipso
    (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
      (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
        (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
          (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
            (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
              (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
                (Bit.conversion.binary.carry.propagation _ _ _ _ _ _ _ _
                  (Bit.conversion.binary.carry _ &x7 &y7)))))))).
Qed.

(* conversion.borrow *)
Theorem borrow
  : forall (borrow : Bit) (x : UInt8) (y : UInt8),
      (x + modulus * Bit.convert.into.b0 (pi_1 (sub_with_borrow borrow x y))%prod
        = y + Bit.convert.into.b0 borrow
          + (pi_2 (sub_with_borrow borrow x y))%prod)%b0.
Proof.
  intros borrow x y.
  match &x with | introduction xb end.
  match &xb with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  match &y with | introduction yb end.
  match &yb with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl convert.into.b0, sub_with_borrow in |- *.
  ipso
    (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
      (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
        (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
          (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
            (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
              (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
                (Bit.conversion.binary.borrow.propagation _ _ _ _ _ _ _ _
                  (Bit.conversion.binary.borrow _ &x7 &y7)))))))).
Qed.

(* conversion.addition *)
Theorem addition
  : forall (x : UInt8) (y : UInt8),
      (convert.into.b0 (x + y)%uint8 = (x + y) %. modulus)%b0.
Proof.
  intros x y.
  lemma witness
    : (Bit.convert.into.b0 (pi_1 (add_with_carry 0 &x &y))%prod * modulus
        + convert.into.b0 (&x + &y)%uint8
        = convert.into.b0 &x + convert.into.b0 &y
      /\ convert.into.b0 (&x + &y)%uint8 < modulus)%b0.
  {
    divide et impera.
    - simpl add in |- *.
      leibniz
        (Bin0.multiplication.commutativity
          (Bit.convert.into.b0 (pi_1 (add_with_carry 0 &x &y))%prod)
          modulus),
        <- (conversion.carry 0 &x &y)
        in |- *.
      simpl in |- *.
      quod idem est.
    - ipso (conversion.boundedness (&x + &y)).
  }
  match (Bin0.division.uniqueness
          (convert.into.b0 &x + convert.into.b0 &y)%b0 modulus
          (Bit.convert.into.b0 (pi_1 (add_with_carry 0 &x &y))%prod)
          (convert.into.b0 (&x + &y)%uint8)
          &witness)
  with | _ facto end.
  ipso (symm &facto).
Qed.

(* conversion.subtraction *)
Theorem subtraction
  : forall (x : UInt8) (y : UInt8),
      ((sub x y + y) %. modulus = x)%b0.
Proof.
  intros x y.
  lemma witness
    : (Bit.convert.into.b0 (pi_1 (sub_with_borrow 0 &x &y))%prod * modulus
        + convert.into.b0 &x
        = convert.into.b0 (sub &x &y) + convert.into.b0 &y
      /\ convert.into.b0 &x < modulus)%b0.
  {
    divide et impera.
    - simpl sub in |- *.
      leibniz
        (Bin0.multiplication.commutativity
          (Bit.convert.into.b0 (pi_1 (sub_with_borrow 0 &x &y))%prod)
          modulus),
        (Bin0.addition.commutativity
          (modulus
            * Bit.convert.into.b0 (pi_1 (sub_with_borrow 0 &x &y))%prod)%b0
          (convert.into.b0 &x)),
        (conversion.borrow 0 &x &y),
        (Bin0.addition.commutativity
          (convert.into.b0 &y) (Bit.convert.into.b0 0))
        in |- *.
      simpl in |- *.
      leibniz
        (Bin0.addition.commutativity
          (convert.into.b0 &y)
          (convert.into.b0 (pi_2 (sub_with_borrow 0 &x &y))%prod))
        in |- *.
      quod idem est.
    - ipso (conversion.boundedness &x).
  }
  match (Bin0.division.uniqueness
          (convert.into.b0 (sub &x &y) + convert.into.b0 &y)%b0 modulus
          (Bit.convert.into.b0 (pi_1 (sub_with_borrow 0 &x &y))%prod)
          (convert.into.b0 &x)
          &witness)
  with | _ facto end.
  ipso facto.
Qed.

(* conversion.negation *)
Theorem negation
  : forall (x : UInt8),
      (((- x)%uint8 + x) %. modulus = 0)%b0.
Proof.
  intros x.
  simpl negate in |- *.
  leibniz (conversion.subtraction Zero &x), conversion.zero in |- *.
  quod idem est.
Qed.

(* The bits of [x] and then [b] read from the most significant: [b] goes in
 * below and the highest bit falls out, one
 * [Bit.conversion.binary.appending.propagation] per place.
 *)
(* conversion.appending *)
Theorem appending
  : forall (b : Bit) (x : UInt8),
      (convert.into.b0 (append_bit b x)
        = (10 * x + Bit.convert.into.b0 b) %. modulus)%b0.
Proof.
  intros b x.
  match &x with | introduction xb end.
  match &xb with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  lemma witness
    : (Bit.convert.into.b0 &x7 * modulus
        + convert.into.b0
            (append_bit &b
              (UInt8.introduction (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)))
        = 10
            * convert.into.b0
                (UInt8.introduction (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0))
          + Bit.convert.into.b0 &b
      /\ convert.into.b0
          (append_bit &b
            (UInt8.introduction (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)))
        < modulus)%b0.
  {
    divide et impera.
    - lemma top
        : (Bit.convert.into.b0 &x7 = Bit.convert.into.b0 &x7 * 1 + 0)%b0.
      {
        match (Bin0.addition.identity (Bit.convert.into.b0 &x7 * 1)%b0)
        with | _ sum end.
        match (Bin0.multiplication.identity (Bit.convert.into.b0 &x7))
        with | _ product end.
        leibniz &sum, &product in |- *.
        quod idem est.
      }
      simpl convert.into.b0, append_bit in |- *.
      ipso
        (symm
          (Bit.conversion.binary.appending.propagation _ _ _ _ &b
            (Bit.conversion.binary.appending.propagation _ _ _ _ &x0
              (Bit.conversion.binary.appending.propagation _ _ _ _ &x1
                (Bit.conversion.binary.appending.propagation _ _ _ _ &x2
                  (Bit.conversion.binary.appending.propagation _ _ _ _ &x3
                    (Bit.conversion.binary.appending.propagation _ _ _ _ &x4
                      (Bit.conversion.binary.appending.propagation _ _ _ _ &x5
                        (Bit.conversion.binary.appending.propagation _ _ _ _ &x6
                          &top))))))))).
    - ipso
        (conversion.boundedness
          (append_bit &b
            (UInt8.introduction (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0)))).
  }
  match (Bin0.division.uniqueness
          (10 * convert.into.b0
                  (UInt8.introduction (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0))
            + Bit.convert.into.b0 &b)%b0
          modulus
          (Bit.convert.into.b0 &x7)
          (convert.into.b0
            (append_bit &b
              (UInt8.introduction (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0))))
          &witness)
  with | _ facto end.
  ipso (symm &facto).
Qed.

(* conversion.reduction *)
Theorem reduction
  : forall (n : Bin0),
      convert.into.b0 (convert.from.b0 n) = (n %. modulus)%b0.
Proof.
  intros n.
  match &n with | Zero | Positive p end.
  - simpl convert.from.b0, Bin0.modulo, Bin0.div, Product.second in |- *.
    simpl in |- *.
    quod idem est.
  - simpl convert.from.b0 in |- *.
    match p with | One | b0 (p' by IH) | b1 (p' by IH) end per Bin.induction.
    + simpl Bin0.modulo, Bin0.div in |- *.
      simpl in |- *.
      quod idem est.
    + lemma unfolding
        : convert.from.b (Bin.b0 &p') = append_bit 0 (convert.from.b &p').
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz
        &unfolding,
        (conversion.appending 0 (convert.from.b &p')),
        &IH,
        <- (Bin0.modulo.sum.left.absorption
          (10 * (Bin0.Positive &p' %. modulus))%b0
          (Bit.convert.into.b0 0) modulus),
        (Bin0.modulo.product.right.absorption
          10%b0 (Bin0.Positive &p') modulus),
        (Bin0.modulo.sum.left.absorption
          (10 * Bin0.Positive &p')%b0
          (Bit.convert.into.b0 0) modulus)
        in |- *.
      simpl in |- *.
      quod idem est.
    + lemma unfolding
        : convert.from.b (Bin.b1 &p') = append_bit 1 (convert.from.b &p').
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz
        &unfolding,
        (conversion.appending 1 (convert.from.b &p')),
        &IH,
        <- (Bin0.modulo.sum.left.absorption
          (10 * (Bin0.Positive &p' %. modulus))%b0
          (Bit.convert.into.b0 1) modulus),
        (Bin0.modulo.product.right.absorption
          10%b0 (Bin0.Positive &p') modulus),
        (Bin0.modulo.sum.left.absorption
          (10 * Bin0.Positive &p')%b0
          (Bit.convert.into.b0 1) modulus)
        in |- *.
      simpl in |- *.
      simpl Bin.add in |- *.
      simpl in |- *.
      quod idem est.
Qed.

(* conversion.section *)
Theorem section : forall (x : UInt8), convert.from.b0 (convert.into.b0 x) = x.
Proof.
  intros x.
  lemma facto
    : convert.into.b0 (convert.from.b0 (convert.into.b0 &x)) = convert.into.b0 &x.
  {
    leibniz
      (conversion.reduction (convert.into.b0 &x)),
      (Bin0.modulo.identity
        (convert.into.b0 &x) modulus (conversion.boundedness &x))
      in |- *.
    quod idem est.
  }
  ipso (conversion.injectivity &facto).
Qed.

Module left. (* conversion.left *)

(* conversion.left.doubling *)
Lemma doubling
  : forall (x : UInt8),
      (convert.into.b0 (shift_left x 1%n0) = (10 * x) %. modulus)%b0.
Proof.
  intros x.
  lemma appended : shift_left &x 1%n0 = append_bit 0 &x.
  {
    match &x with | introduction xb end.
    match &xb with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
    simpl in |- *.
    quod idem est.
  }
  match (Bin0.addition.identity (10 * convert.into.b0 &x)%b0)
  with | _ sum end.
  leibniz &appended, (conversion.appending 0 &x) in |- *.
  simpl Bit.convert.into.b0 in |- *.
  leibniz &sum in |- *.
  quod idem est.
Qed.

(* conversion.left.shift *)
Theorem shift
  : forall (x : UInt8) (k : Nat0),
      (convert.into.b0 (shift_left x k) = Bin0.shift_left x k %. modulus)%b0.
Proof.
  intros x k.
  match &k with | Zero | Positive n end.
  - lemma unchanged : shift_left &x 0%n0 = &x.
    {
      match &x with | introduction xb end.
      simpl in |- *.
      quod idem est.
    }
    leibniz &unchanged in |- *.
    simpl Bin0.shift_left in |- *.
    leibniz
      (Bin0.modulo.identity
        (convert.into.b0 &x) modulus (conversion.boundedness &x))
      in |- *.
    quod idem est.
  - extro &x.
    match n with | One | Successor (n' by IH) end per Nat.induction.
    + intros x.
      leibniz
        (conversion.left.doubling &x),
        (Bin0.shift.left.doubling (convert.into.b0 &x))
        in |- *.
      quod idem est.
    + intros x.
      lemma unfolding
        : shift_left &x (Nat0.Positive (Nat.Successor &n'))
          = shift_left (shift_left &x 1%n0) (Nat0.Positive &n').
      {
        match &x with | introduction xb end.
        simpl in |- *.
        quod idem est.
      }
      leibniz
        &unfolding,
        (&IH (shift_left &x 1%n0)),
        (conversion.left.doubling &x),
        (Bin0.shift.left.multiplication
          ((10 * convert.into.b0 &x) %. modulus)%b0
          (Nat0.Positive &n')),
        (Bin0.modulo.product.left.absorption
          (10 * convert.into.b0 &x)%b0
          (Bin0.shift_left 1%b0 (Nat0.Positive &n'))
          modulus),
        <- (Bin0.shift.left.multiplication
          (10 * convert.into.b0 &x)%b0 (Nat0.Positive &n')),
        <- (Bin0.shift.left.successor (convert.into.b0 &x) &n')
        in |- *.
      quod idem est.
Qed.

End left. (* conversion.left *)

Module right. (* conversion.right *)

(* conversion.right.halving *)
Lemma halving
  : forall (x : UInt8),
      convert.into.b0 (shift_right x 1%n0) = Bin0.halve x.
Proof.
  intros x.
  match &x with | introduction xb end.
  match &xb with | introduction x7 x6 x5 x4 x3 x2 x1 x0 end.
  ipso
    (symm
      (Bit.conversion.binary.halving
        (convert.into.b0
          (shift_right
            (UInt8.introduction (Byte.introduction &x7 &x6 &x5 &x4 &x3 &x2 &x1 &x0))
            1%n0))
        &x0)).
Qed.

(* conversion.right.shift *)
Theorem shift
  : forall (x : UInt8) (k : Nat0),
      convert.into.b0 (shift_right x k) = Bin0.shift_right x k.
Proof.
  intros x k.
  match &k with | Zero | Positive n end.
  - lemma unchanged : shift_right &x 0%n0 = &x.
    {
      match &x with | introduction xb end.
      simpl in |- *.
      quod idem est.
    }
    leibniz &unchanged in |- *.
    simpl Bin0.shift_right in |- *.
    quod idem est.
  - extro &x.
    match n with | One | Successor (n' by IH) end per Nat.induction.
    + intros x.
      leibniz (conversion.right.halving &x) in |- *.
      simpl Bin0.shift_right in |- *.
      simpl Bin0.shift_right_nat in |- *.
      quod idem est.
    + intros x.
      lemma unfolding
        : shift_right &x (Nat0.Positive (Nat.Successor &n'))
          = shift_right (shift_right &x 1%n0) (Nat0.Positive &n').
      {
        match &x with | introduction xb end.
        simpl in |- *.
        quod idem est.
      }
      lemma step
        : Bin0.shift_right (convert.into.b0 &x) (Nat0.Positive (Nat.Successor &n'))
          = Bin0.shift_right
              (Bin0.halve (convert.into.b0 &x)) (Nat0.Positive &n').
      {
        ipso (Bin0.shift.right.successor (convert.into.b0 &x) (Nat0.Positive &n')).
      }
      leibniz
        &unfolding,
        (&IH (shift_right &x 1%n0)),
        (conversion.right.halving &x),
        &step
        in |- *.
      quod idem est.
Qed.

End right. (* conversion.right *)

Module multiplication. (* conversion.multiplication *)

(* One step of [mul]: the product so far doubled, plus [x] for a 1. *)
(* conversion.multiplication.step *)
Lemma step
  : forall (x : UInt8) (p : UInt8) (h : Bin0) (b : Bit),
      (convert.into.b0 p = (x * h) %. modulus)%b0 ->
      convert.into.b0
        (add (shift_left p 1%n0)
          match b with
          | 0%bit => Zero
          | 1%bit => x
          end)
      = ((x * (10 * h + Bit.convert.into.b0 b)) %. modulus)%b0.
Proof.
  intros x p h b e.
  lemma doubled
    : ((10 * convert.into.b0 &p) %. modulus
        = (10 * (convert.into.b0 &x * &h)) %. modulus)%b0.
  {
    leibniz
      &e,
      (Bin0.modulo.product.right.absorption
        10%b0 (convert.into.b0 &x * &h)%b0 modulus)
      in |- *.
    quod idem est.
  }
  lemma regrouped
    : (convert.into.b0 &x * (10 * &h) = 10 * (convert.into.b0 &x * &h))%b0.
  {
    leibniz
      <- (Bin0.multiplication.associativity (convert.into.b0 &x) 10%b0 &h),
      (Bin0.multiplication.commutativity (convert.into.b0 &x) 10%b0),
      (Bin0.multiplication.associativity 10%b0 (convert.into.b0 &x) &h)
      in |- *.
    quod idem est.
  }
  match &b with | Zero | One end.
  - lemma facto
      : convert.into.b0 (add (shift_left &p 1%n0) Zero)
        = ((convert.into.b0 &x * (10 * &h + Bit.convert.into.b0 0))
            %. modulus)%b0.
    {
      match (Bin0.addition.identity (10 * convert.into.b0 &p)%b0)
      with | _ right end.
      match (Bin0.addition.identity (10 * &h)%b0) with | _ right' end.
      leibniz
        (conversion.addition (shift_left &p 1%n0) Zero),
        (conversion.left.doubling &p),
        conversion.zero,
        (Bin0.modulo.sum.left.absorption
          (10 * convert.into.b0 &p)%b0 0%b0 modulus),
        &right,
        &doubled
        in |- *.
      simpl Bit.convert.into.b0 in |- *.
      leibniz &right', &regrouped in |- *.
      quod idem est.
    }
    ipso facto.
  - lemma facto
      : convert.into.b0 (add (shift_left &p 1%n0) &x)
        = ((convert.into.b0 &x * (10 * &h + Bit.convert.into.b0 1))
            %. modulus)%b0.
    {
      match (Bin0.multiplication.identity (convert.into.b0 &x)) with | _ right end.
      match (Bin0.multiplication.distributivity.over.addition
              (convert.into.b0 &x) (10 * &h)%b0 1%b0)
      with | spread _ end.
      leibniz
        (conversion.addition (shift_left &p 1%n0) &x),
        (conversion.left.doubling &p),
        &doubled,
        (Bin0.modulo.sum.left.absorption
          (10 * (convert.into.b0 &x * &h))%b0 (convert.into.b0 &x)
          modulus)
        in |- *.
      simpl Bit.convert.into.b0 in |- *.
      leibniz &spread, &right, &regrouped in |- *.
      quod idem est.
    }
    ipso facto.
Qed.

End multiplication. (* conversion.multiplication *)

(* conversion.multiplication *)
Theorem multiplication
  : forall (x : UInt8) (y : UInt8),
      (convert.into.b0 (x * y)%uint8 = (x * y) %. modulus)%b0.
Proof.
  intros x y.
  lemma base
    : (convert.into.b0 Zero
        = (convert.into.b0 &x * 0) %. modulus)%b0.
  {
    match (Bin0.multiplication.annihilation (convert.into.b0 &x)) with | _ right end.
    leibniz &right, conversion.zero in |- *.
    simpl Bin0.modulo, Bin0.div, Product.second in |- *.
    quod idem est.
  }
  match &y with | introduction yb end.
  match &yb with | introduction y7 y6 y5 y4 y3 y2 y1 y0 end.
  simpl mul in |- *.
  ipso
    (conversion.multiplication.step _ _ _ _
      (conversion.multiplication.step _ _ _ _
        (conversion.multiplication.step _ _ _ _
          (conversion.multiplication.step _ _ _ _
            (conversion.multiplication.step _ _ _ _
              (conversion.multiplication.step _ _ _ _
                (conversion.multiplication.step _ _ _ _
                  (conversion.multiplication.step _ _ _ _ &base)))))))).
Qed.

(* conversion.division *)
Theorem division
  : forall (x : UInt8) (y : UInt8) (d : Bin),
      convert.into.b0 y = Bin0.Positive d
      -> Option.map convert.into.b0 (x /. y)%uint8 = Some (x /. d)%b0.
Proof.
  intros x y d e.
  lemma below : ((x /. &d) < modulus)%b0.
  {
    match (Bin0.division.quotient.boundedness x &d) with | same | smaller end.
    - leibniz &same in |- *.
      ipso (conversion.boundedness &x).
    - ipso (Bin0.order.strict.transitivity &smaller (conversion.boundedness &x)).
  }
  simpl divide in |- *.
  leibniz &e in |- *.
  simpl Option.map in |- *.
  leibniz
    (conversion.reduction (x /. &d)%b0),
    (Bin0.modulo.identity (x /. &d)%b0 modulus &below)
    in |- *.
  quod idem est.
Qed.

(* conversion.modulo *)
Theorem modulo
  : forall (x : UInt8) (y : UInt8) (d : Bin),
      convert.into.b0 y = Bin0.Positive d
      -> Option.map convert.into.b0 (x %. y)%uint8 = Some (x %. d)%b0.
Proof.
  intros x y d e.
  lemma below : ((x %. &d) < modulus)%b0.
  {
    match (Bin0.division.specification x &d) with | _ smaller end.
    let proof bound := conversion.boundedness &y.
    leibniz &e in &bound.
    ipso (Bin0.order.strict.transitivity &smaller &bound).
  }
  simpl modulo in |- *.
  leibniz &e in |- *.
  simpl Option.map in |- *.
  leibniz
    (conversion.reduction (x %. &d)%b0),
    (Bin0.modulo.identity (x %. &d)%b0 modulus &below)
    in |- *.
  quod idem est.
Qed.

Module signed_bin. (* conversion.signed_bin *)

(* conversion.signed_bin.section *)
Theorem section : forall (x : UInt8), convert.from.b_signed (convert.into.b_signed x) = x.
Proof.
  intros x.
  lemma through
    : forall (n : Bin0), convert.from.b_signed (SignedBin.convert.from.b0 n) = convert.from.b0 n.
  {
    intros n.
    match &n with | Zero | Positive p end.
    - simpl SignedBin.convert.from.b0, convert.from.b_signed, convert.from.b0 in |- *.
      quod idem est.
    - simpl SignedBin.convert.from.b0, convert.from.b_signed, convert.from.b0 in |- *.
      quod idem est.
  }
  simpl convert.into.b_signed in |- *.
  leibniz (&through (convert.into.b0 &x)), (conversion.section &x) in |- *.
  quod idem est.
Qed.

End signed_bin. (* conversion.signed_bin *)

Module byte. (* conversion.byte *)

(* conversion.byte.retraction *)
Theorem retraction : forall (b : Byte), convert.into.byte (convert.from.byte b) = b.
Proof.
  intros b.
  simpl convert.into.byte, convert.from.byte in |- *.
  quod idem est.
Qed.

(* conversion.byte.section *)
Theorem section : forall (x : UInt8), convert.from.byte (convert.into.byte x) = x.
Proof.
  intros x.
  match &x with | introduction b end.
  simpl convert.into.byte, convert.from.byte in |- *.
  quod idem est.
Qed.

End byte. (* conversion.byte *)

End conversion. (* conversion *)

(* [UInt8] as a [Modular.Width]: its values are the residues modulo 256, and
 * the laws of addition, subtraction and multiplication are read through them.
 *)
Module Residue <: Modular.Width.

Definition T := T.
Definition Zero := Zero.
Definition One := One.

Module convert. (* Residue.convert *)

Module into. (* Residue.convert.into *)

Definition b0 := convert.into.b0.

End into. (* Residue.convert.into *)

End convert. (* Residue.convert *)

Definition add := add.
Definition sub := sub.
Definition negate := negate.
Definition mul := mul.
Definition modulus := modulus.

Module conversion. (* Residue.conversion *)

Definition zero := UInt8.conversion.zero.
Definition one := UInt8.conversion.one.
Definition boundedness := UInt8.conversion.boundedness.
Definition injectivity := @UInt8.conversion.injectivity.
Definition addition := UInt8.conversion.addition.
Definition subtraction := UInt8.conversion.subtraction.
Definition negation := UInt8.conversion.negation.
Definition multiplication := UInt8.conversion.multiplication.

End conversion. (* Residue.conversion *)

End Residue.

Include Modular.Laws Residue.

(* [UInt8] as an [Unsigned.Width]: its operations, the laws above, and its
 * modulus, 256. The facts about fixed values are closed computations,
 * checked by the kernel.
 *)
Module Width <: Unsigned.Width.

Definition T := T.
Definition Zero := Zero.
Definition One := One.
Definition Max := Max.

Module convert. (* Width.convert *)

Module into. (* Width.convert.into *)

Definition b0 := convert.into.b0.

End into. (* Width.convert.into *)

End convert. (* Width.convert *)

Definition add := add.
Definition sub := sub.
Definition LessThan := LessThan.
Definition LessOrEqual := LessOrEqual.
Definition add_with_carry := add_with_carry.
Definition sub_with_borrow := sub_with_borrow.
Definition compare := compare.
Definition mul := mul.
Definition mul_with_overflow := mul_with_overflow.
Definition modulus := modulus.

Module order. (* Width.order *)

Module strict. (* Width.order.strict *)

Theorem specification
  : forall (x : T) (y : T),
      LessThan x y <-> (convert.into.b0 x < convert.into.b0 y)%b0.
Proof.
  intros x y.
  divide et impera.
  - intro h.
    ipso &h.
  - intro h.
    ipso &h.
Qed.

End strict. (* Width.order.strict *)

Theorem specification : forall (x : T) (y : T), LessOrEqual x y <-> x = y \/ LessThan x y.
Proof.
  intros x y.
  divide et impera.
  - intro h.
    ipso &h.
  - intro h.
    ipso &h.
Qed.

End order. (* Width.order *)

Module conversion. (* Width.conversion *)

Definition zero := UInt8.conversion.zero.
Definition one := UInt8.conversion.one.
Definition boundedness := UInt8.conversion.boundedness.
Definition injectivity := @UInt8.conversion.injectivity.

Theorem comparison
  : forall (x : T) (y : T),
      compare x y = Bin0.compare (convert.into.b0 x) (convert.into.b0 y).
Proof.
  intros x y.
  ipso (refl (compare &x &y)).
Qed.

Definition multiplication := UInt8.conversion.multiplication.

End conversion. (* Width.conversion *)

Module flag. (* Width.flag *)

Module addition. (* Width.flag.addition *)

Theorem specification
  : forall (x : T) (y : T),
      (convert.into.b0 x + convert.into.b0 y
        = Bin0.Positive modulus
          * Bit.convert.into.b0 (pi_1 (add_with_carry 0 x y))%prod
          + convert.into.b0 (add x y))%b0.
Proof.
  intros x y.
  ipso (UInt8.conversion.carry 0 &x &y).
Qed.

End addition. (* Width.flag.addition *)

Module subtraction. (* Width.flag.subtraction *)

Theorem specification
  : forall (x : T) (y : T),
      (convert.into.b0 x
        + Bin0.Positive modulus
            * Bit.convert.into.b0 (pi_1 (sub_with_borrow 0 x y))%prod
        = convert.into.b0 y + convert.into.b0 (sub x y))%b0.
Proof.
  intros x y.
  let proof b
    : (convert.into.b0 &x
        + Bin0.Positive modulus
            * Bit.convert.into.b0 (pi_1 (sub_with_borrow 0 &x &y))%prod
      = (convert.into.b0 &y + 0) + convert.into.b0 (sub &x &y))%b0
    := UInt8.conversion.borrow 0 &x &y.
  match (Bin0.addition.identity (convert.into.b0 &y)) with | _ r end.
  leibniz &r in &b.
  ipso &b.
Qed.

End subtraction. (* Width.flag.subtraction *)

Module multiplication. (* Width.flag.multiplication *)

Theorem specification
  : forall (x : T) (y : T),
      mul_with_overflow x y
      = (match Bin0.compare (convert.into.b0 x * convert.into.b0 y)%b0
                (Bin0.Positive modulus) with
        | Comparison.Lt => 0%bit
        | Comparison.Eq => 1%bit
        | Comparison.Gt => 1%bit
        end,
        mul x y)%prod.
Proof.
  intros x y.
  ipso (refl (mul_with_overflow &x &y)).
Qed.

End multiplication. (* Width.flag.multiplication *)

End flag. (* Width.flag *)

Module maximum. (* Width.maximum *)

Theorem specification : (convert.into.b0 Max + 1 = Bin0.Positive modulus)%b0.
Proof.
  ipso (refl (Bin0.Positive modulus)).
Qed.

End maximum. (* Width.maximum *)

End Width.

Include Unsigned.Laws Width.

Instance comparable
  : Comparable compare (<) :=
  {| Comparable.transitivity := @order.strict.transitivity
   ; Comparable.specification := comparison.specification
   ; Comparable.antisymmetry := comparison.antisymmetry |}.

End UInt8. (* UInt8 *)

Abbreviation UInt8 := UInt8.T.

Export (notations) UInt8.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [200%uint8] or [0xFF%uint8], and a closed one prints in decimal.
 *)
Number Notation UInt8.T UInt8.convert.from.numeral UInt8.convert.into.numeral
  : jw_uint8_scope.

(* Where a [UInt8] is expected, a literal or a notation reads in this scope
 * without its [%uint8].
 *)
Bind Scope jw_uint8_scope with UInt8.T.

(* A [UInt8] stands wherever a [Bin0] is expected, read as its value,
 * and wherever a [Nat0] is, through that value; each conversion is printed
 * where it happened.
 *)
Coercion UInt8.convert.into.b0 : UInt8 >-> Bin0.
Add Printing Coercion UInt8.convert.into.b0.
Coercion UInt8.convert.into.nat0 : UInt8 >-> Nat0.
Add Printing Coercion UInt8.convert.into.nat0.

(* Declared inside [Module UInt8]; an instance declared there is dropped at
 * the module's [End], so it is announced again here.
 *)
Existing Instance UInt8.comparable.

Instance UInt8_add_monoid
  : Monoid UInt8.add UInt8.Zero :=
  {| Monoid.semigroup :=
      {| Semigroup.associativity := UInt8.addition.associativity |}
   ; Monoid.identity := UInt8.addition.identity |}.

Instance UInt8_mul_monoid
  : Monoid UInt8.mul UInt8.One :=
  {| Monoid.semigroup :=
      {| Semigroup.associativity := UInt8.multiplication.associativity |}
   ; Monoid.identity := UInt8.multiplication.identity |}.

Instance UInt8_add_commutative
  : Commutative UInt8.add :=
  {| Commutative.commutativity := UInt8.addition.commutativity |}.

Instance UInt8_mul_commutative
  : Commutative UInt8.mul :=
  {| Commutative.commutativity := UInt8.multiplication.commutativity |}.

Instance UInt8_add_group
  : Group UInt8.add UInt8.Zero UInt8.negate :=
  {| Group.monoid := UInt8_add_monoid
   ; Group.inverse := UInt8.addition.inverse |}.

Instance UInt8_add_abelian_group
  : AbelianGroup UInt8.add UInt8.Zero UInt8.negate :=
  {| AbelianGroup.group := UInt8_add_group
   ; AbelianGroup.commutative := UInt8_add_commutative |}.

Instance UInt8_ring
  : Ring UInt8.add UInt8.Zero UInt8.negate UInt8.mul UInt8.One :=
  {| Ring.abelian_group := UInt8_add_abelian_group
   ; Ring.monoid := UInt8_mul_monoid
   ; Ring.distributivity := UInt8.multiplication.distributivity.over.addition |}.
