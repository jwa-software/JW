(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Coding.Machine.Bit.
From JW Require Import Core.All.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Base.Comparison.
From JW Require Import Types.Former.Assert.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Number.Binary.Bin.
From JW Require Import Types.Number.Integer.
From JW Require Import Types.Number.Nat.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Number.Rational.
From JW Require Import Types.Typeclass.Ordered.

Import Nat.Fast.Bits.

Local Unset Elimination Schemes.

(* A binary floating-point number of IEEE 754: a sign bit, a biased exponent
 * field of [w] bits and a trailing significand field of [t] bits, read as
 * zero, an infinity, a NaN or a finite value [m * 2^e].
 *)

(* The ten classes of IEEE 754's [class] operation, in its order. *)
Module Classification. (* Classification *)

Inductive T : Type :=
  | SignalingNaN      : T
  | QuietNaN          : T
  | NegativeInfinity  : T
  | NegativeNormal    : T
  | NegativeSubnormal : T
  | NegativeZero      : T
  | PositiveZero      : T
  | PositiveSubnormal : T
  | PositiveNormal    : T
  | PositiveInfinity  : T.

Abbreviation Classification := T.

End Classification. (* Classification *)

Abbreviation Classification := Classification.T.

(* What a binary interchange format of IEEE 754 provides: the widths of its
 * fields, its precision, bias and exponent range, and its bits read as a
 * number below [modulus]. Each [Parameter] is a field that every format fills,
 * not an axiom.
 *)
Module Type Format.

(* Format.Bits *)
Parameter Inline Bits : Type.

Module width. (* Format.width *)

(* Format.width.exponent *)
Parameter Inline exponent : Nat.Fast.

Module significand. (* Format.width.significand *)

(* Format.width.significand.trailing *)
Parameter Inline trailing : Nat.Fast.

End significand. (* Format.width.significand *)

End width. (* Format.width *)

(* The number of significand bits, the leading one included. *)
(* Format.precision *)
Parameter Inline precision : Nat.Fast.

(* Format.bias *)
Parameter Inline bias : Nat.Fast.

Module exponent. (* Format.exponent *)

(* Format.exponent.maximum *)
Parameter Inline maximum : Bin.Signed.

(* Format.exponent.minimum *)
Parameter Inline minimum : Bin.Signed.

Module maximum. (* Format.exponent.maximum *)

(* Format.exponent.maximum.specification *)
Parameter specification : exponent.maximum = bias.

End maximum. (* Format.exponent.maximum *)

Module minimum. (* Format.exponent.minimum *)

(* Format.exponent.minimum.specification *)
Parameter specification : exponent.minimum = (1 - exponent.maximum)%b_signed.

End minimum. (* Format.exponent.minimum *)

End exponent. (* Format.exponent *)

Module convert. (* Format.convert *)

Module into. (* Format.convert.into *)

Module nat0. (* Format.convert.into.nat0 *)

(* Format.convert.into.nat0.fast *)
Parameter Inline fast : Bits -> Nat0.Fast.

End nat0. (* Format.convert.into.nat0 *)

End into. (* Format.convert.into *)

Module from. (* Format.convert.from *)

Module nat0. (* Format.convert.from.nat0 *)

(* Format.convert.from.nat0.fast *)
Parameter Inline fast : Nat0.Fast -> Bits.

End nat0. (* Format.convert.from.nat0 *)

End from. (* Format.convert.from *)

End convert. (* Format.convert *)

(* The number of bit patterns. *)
(* Format.modulus *)
Parameter Inline modulus : Nat.Fast.

Module precision. (* Format.precision *)

(* Format.precision.specification *)
Parameter specification : precision = (++ width.significand.trailing)%nat_fast.

End precision. (* Format.precision *)

Module bias. (* Format.bias *)

(* Twice one more than the bias is [2^w]. *)
(* Format.bias.specification *)
Parameter specification : (10 * (++ bias) = 10 ^ width.exponent)%nat_fast.

End bias. (* Format.bias *)

Module modulus. (* Format.modulus *)

(* A sign bit, [w] exponent bits and [t] trailing significand bits. *)
(* Format.modulus.specification *)
Parameter specification
  : modulus = (10 * 10 ^ width.exponent * 10 ^ width.significand.trailing)%nat_fast.

End modulus. (* Format.modulus *)

Module conversion. (* Format.conversion *)

(* Format.conversion.boundedness *)
Parameter boundedness
  : forall (x : Bits), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.

(* Format.conversion.reduction *)
Parameter reduction
  : forall (n : Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n %. modulus)%nat0_fast.

(* Format.conversion.section *)
Parameter section
  : forall (x : Bits), convert.from.nat0.fast (convert.into.nat0.fast x) = x.

End conversion. (* Format.conversion *)

End Format.

(* A number of a format [F]: its bits, read as IEEE 754 reads them, and the
 * laws of that reading.
 *)
Module Laws (F : Format).

Inductive T : Type :=
  | introduction : F.Bits -> T.

(* What the bits of a number stand for: zero or an infinity with its sign, a
 * NaN with its sign and payload, or a finite value [m * 2^e] with its sign,
 * [e] the exponent of the least significant bit of [m].
 *)
Module Representation. (* Laws.Representation *)

Module test. (* Laws.Representation.test *)

(* A payload is not zero and has at most [t] bits. *)
(* Laws.Representation.test.payload *)
(* [Nat0.Fast -> Bool] *)
Definition payload := fun (n : Nat0.Fast) .
  (Nat0.Fast.less_than 0%nat0_fast n
    && Nat0.Fast.less_than n (10 ^ F.width.significand.trailing)%nat_fast)%bool.

(* [m] has exactly [p] bits and [e] runs from [emin - (p - 1)] to
 * [emax - (p - 1)], [p - 1] being [t].
 *)
(* Laws.Representation.test.normal *)
(* [Nat0.Fast -> Bin.Signed -> Bool] *)
Definition normal := fun (m : Nat0.Fast) (e : Bin.Signed) .
  (Nat0.Fast.less_than_or_equal_to (10 ^ F.width.significand.trailing)%nat_fast m
    && Nat0.Fast.less_than m (10 ^ F.precision)%nat_fast
    && Bin.Signed.less_than_or_equal_to
      (F.exponent.minimum - F.width.significand.trailing)%b_signed e
    && Bin.Signed.less_than_or_equal_to
      e (F.exponent.maximum - F.width.significand.trailing)%b_signed)%bool.

(* [m] is positive with fewer than [p] bits and [e] is [emin - (p - 1)]. *)
(* Laws.Representation.test.subnormal *)
(* [Nat0.Fast -> Bin.Signed -> Bool] *)
Definition subnormal := fun (m : Nat0.Fast) (e : Bin.Signed) .
  (Nat0.Fast.less_than 0%nat0_fast m
    && Nat0.Fast.less_than m (10 ^ F.width.significand.trailing)%nat_fast
    && Bin.Signed.equal_to e (F.exponent.minimum - F.width.significand.trailing)%b_signed)%bool.

(* The leading bit of a payload of [t] bits is 1: twice the payload reaches
 * [2^t].
 *)
(* Laws.Representation.test.quiet *)
(* [Nat0.Fast -> Bool] *)
Definition quiet := fun (n : Nat0.Fast) .
  Nat0.Fast.less_than_or_equal_to (10 ^ F.width.significand.trailing)%nat_fast (10 * n)%nat0_fast.

End test. (* Laws.Representation.test *)

Inductive T : Type :=
  | Zero     : Bit -> T
  | Infinity : Bit -> T
  | NaN
    : forall (s : Bit) (payload : Nat0.Fast),
        Assert (Representation.test.payload payload) -> T
  | Finite
    : forall (s : Bit) (m : Nat0.Fast) (e : Bin.Signed),
        Assert (Representation.test.normal m e || Representation.test.subnormal m e)%bool -> T.

Abbreviation Representation := T.

End Representation. (* Laws.Representation *)

Abbreviation Representation := Representation.T.

Module field. (* Laws.field *)

(* The sign bit, the highest. *)
(* Laws.field.sign *)
(* [F.Bits -> Bit] *)
Local Definition sign := fun (x : F.Bits) .
  match ((F.convert.into.nat0.fast x /. (10 ^ F.width.significand.trailing)%nat_fast)
          /. (10 ^ F.width.exponent)%nat_fast)%nat0_fast with
  | Nat0.Fast.Zero       => 0%bit
  | Nat0.Fast.Positive _ => 1%bit
  end.

(* The biased exponent, the [w] bits below the sign bit. *)
(* Laws.field.exponent *)
(* [F.Bits -> Nat0.Fast] *)
Local Definition exponent := fun (x : F.Bits) .
  ((F.convert.into.nat0.fast x /. (10 ^ F.width.significand.trailing)%nat_fast)
    %. (10 ^ F.width.exponent)%nat_fast)%nat0_fast.

Module significand. (* Laws.field.significand *)

(* The [t] lowest bits. *)
(* Laws.field.significand.trailing *)
(* [F.Bits -> Nat0.Fast] *)
Local Definition trailing := fun (x : F.Bits) .
  (F.convert.into.nat0.fast x %. (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast.

End significand. (* Laws.field.significand *)

End field. (* Laws.field *)

(* The bits with the sign [s], the biased exponent [exponent] and the trailing
 * significand [trailing].
 *)
(* Laws.assemble *)
(* [Bit -> Nat0.Fast -> Nat0.Fast -> F.Bits] *)
Local Definition assemble := fun (s : Bit) (exponent : Nat0.Fast) (trailing : Nat0.Fast) .
  F.convert.from.nat0.fast
    ((Bit.convert.into.nat0.fast s * (10 ^ F.width.exponent)%nat_fast + exponent)
      * (10 ^ F.width.significand.trailing)%nat_fast
      + trailing)%nat0_fast.

(* The three fields read as IEEE 754 reads them; a biased exponent of all
 * ones, [bias :: 1], is an infinity or a NaN. The fields of a format always
 * pass the checks and never exceed all ones; the branches for the other case
 * answer a zero or an infinity of the same sign.
 *)
(* Laws.decode *)
(* [Bit -> Nat0.Fast -> Nat0.Fast -> Representation] *)
Local Definition decode := fun (s : Bit) (exponent : Nat0.Fast) (trailing : Nat0.Fast) .
  match exponent with
  | Nat0.Fast.Zero =>
      match trailing with
      | Nat0.Fast.Zero       => Representation.Zero s
      | Nat0.Fast.Positive _ =>
          Option.unwrap_or (Representation.Zero s)
            (Assert.guard
              (Representation.test.normal
                trailing (F.exponent.minimum - F.width.significand.trailing)%b_signed
                || Representation.test.subnormal
                  trailing (F.exponent.minimum - F.width.significand.trailing)%b_signed)%bool
              (Representation.Finite
                s trailing (F.exponent.minimum - F.width.significand.trailing)%b_signed))
      end
  | Nat0.Fast.Positive q =>
      match Nat.Fast.compare q (F.bias :: 1)%nat_fast with
      | Comparison.Less =>
          Option.unwrap_or (Representation.Zero s)
            (Assert.guard
              (Representation.test.normal
                (trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                (exponent - F.bias - F.width.significand.trailing)%b_signed
                || Representation.test.subnormal
                  (trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                  (exponent - F.bias - F.width.significand.trailing)%b_signed)%bool
              (Representation.Finite
                s
                (trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                (exponent - F.bias - F.width.significand.trailing)%b_signed))
      | Comparison.Equal   =>
          match trailing with
          | Nat0.Fast.Zero       => Representation.Infinity s
          | Nat0.Fast.Positive _ =>
              Option.unwrap_or (Representation.Infinity s)
                (Assert.guard (Representation.test.payload trailing)
                  (Representation.NaN s trailing))
          end
      | Comparison.Greater =>
          match trailing with
          | Nat0.Fast.Zero       => Representation.Infinity s
          | Nat0.Fast.Positive _ =>
              Option.unwrap_or (Representation.Infinity s)
                (Assert.guard (Representation.test.payload trailing)
                  (Representation.NaN s trailing))
          end
      end
  end.

Module convert. (* Laws.convert *)

Module into. (* Laws.convert.into *)

(* Laws.convert.into.bits *)
(* [T -> F.Bits] *)
Definition bits := fun (x : T) .
  match x with
  | Laws.introduction b => b
  end.

(* Laws.convert.into.representation *)
(* [T -> Representation] *)
Definition representation := fun (x : T) .
  decode
    (field.sign (convert.into.bits x))
    (field.exponent (convert.into.bits x))
    (field.significand.trailing (convert.into.bits x)).

(* The value of a zero or a finite number, [None] for an infinity or a NaN.
 * The value is unary inside, so this states laws and is not for computing.
 *)
(* Laws.convert.into.rational *)
(* [T -> Option Rational] *)
Definition rational := fun (x : T) .
  match convert.into.representation x with
  | Representation.Zero _         => Some Rational.Zero
  | Representation.Infinity _     => None
  | Representation.NaN _ _ _      => None
  | Representation.Finite s m e _ =>
      let magnitude :=
        match e with
        | Bin.Signed.Negative k =>
            Rational.make
              (Nat0.Fast.convert.into.nat0 m) (Nat.Fast.convert.into.nat (10 ^ k)%nat_fast)
        | Bin.Signed.Zero =>
            Rational.make (Nat0.Fast.convert.into.nat0 m) Nat.One
        | Bin.Signed.Positive k =>
            Rational.make (Nat0.Fast.convert.into.nat0 (m * (10 ^ k)%nat_fast)%nat0_fast) Nat.One
        end
      in
      match s with
      | Bit.Zero => Some magnitude
      | Bit.One  => Some (Rational.negate magnitude)
      end
  end.

End into. (* Laws.convert.into *)

Module from. (* Laws.convert.from *)

(* Laws.convert.from.bits *)
(* [F.Bits -> T] *)
Definition bits := fun (b : F.Bits) . Laws.introduction b.

(* A normal value keeps [m] less its leading bit and its biased exponent
 * [e + t + bias]; a subnormal one keeps [m] over an exponent field of 0.
 *)
(* Laws.convert.from.representation *)
(* [Representation -> T] *)
Definition representation := fun (r : Representation) .
  match r with
  | Representation.Zero s => convert.from.bits (assemble s 0%nat0_fast 0%nat0_fast)
  | Representation.Infinity s =>
      convert.from.bits (assemble s (F.bias :: 1)%nat_fast 0%nat0_fast)
  | Representation.NaN s payload _ =>
      convert.from.bits (assemble s (F.bias :: 1)%nat_fast payload)
  | Representation.Finite s m e _ =>
      match Representation.test.normal m e with
      | true =>
          convert.from.bits
            (assemble s
              (Option.unwrap_or 0%nat0_fast
                (Bin.Signed.convert.into.nat0.fast
                  (e + F.width.significand.trailing + F.bias)%b_signed))
              (Nat0.Fast.saturating_sub m (10 ^ F.width.significand.trailing)%nat_fast))
      | false => convert.from.bits (assemble s 0%nat0_fast m)
      end
  end.

End from. (* Laws.convert.from *)

End convert. (* Laws.convert *)

(* Laws.classify *)
(* [T -> Classification] *)
Definition classify := fun (x : T) .
  match convert.into.representation x with
  | Representation.Zero s =>
      match s with
      | Bit.Zero => Classification.PositiveZero
      | Bit.One  => Classification.NegativeZero
      end
  | Representation.Infinity s =>
      match s with
      | Bit.Zero => Classification.PositiveInfinity
      | Bit.One  => Classification.NegativeInfinity
      end
  | Representation.NaN _ payload _ =>
      match Representation.test.quiet payload with
      | true  => Classification.QuietNaN
      | false => Classification.SignalingNaN
      end
  | Representation.Finite s m e _ =>
      match Representation.test.normal m e, s with
      | true,  Bit.Zero => Classification.PositiveNormal
      | true,  Bit.One  => Classification.NegativeNormal
      | false, Bit.Zero => Classification.PositiveSubnormal
      | false, Bit.One  => Classification.NegativeSubnormal
      end
  end.

Module test. (* Laws.test *)

(* Laws.test.zero *)
(* [T -> Bool] *)
Definition zero := fun (x : T) .
  match classify x with
  | Classification.PositiveZero => true
  | Classification.NegativeZero => true
  | _                           => false
  end.

(* Laws.test.subnormal *)
(* [T -> Bool] *)
Definition subnormal := fun (x : T) .
  match classify x with
  | Classification.PositiveSubnormal => true
  | Classification.NegativeSubnormal => true
  | _                                => false
  end.

(* Laws.test.normal *)
(* [T -> Bool] *)
Definition normal := fun (x : T) .
  match classify x with
  | Classification.PositiveNormal => true
  | Classification.NegativeNormal => true
  | _                             => false
  end.

(* Zero, subnormal or normal. *)
(* Laws.test.finite *)
(* [T -> Bool] *)
Definition finite := fun (x : T) .
  match classify x with
  | Classification.PositiveZero      => true
  | Classification.NegativeZero      => true
  | Classification.PositiveSubnormal => true
  | Classification.NegativeSubnormal => true
  | Classification.PositiveNormal    => true
  | Classification.NegativeNormal    => true
  | _                                => false
  end.

(* Laws.test.infinite *)
(* [T -> Bool] *)
Definition infinite := fun (x : T) .
  match classify x with
  | Classification.PositiveInfinity => true
  | Classification.NegativeInfinity => true
  | _                               => false
  end.

(* Laws.test.nan *)
(* [T -> Bool] *)
Definition nan := fun (x : T) .
  match classify x with
  | Classification.SignalingNaN => true
  | Classification.QuietNaN     => true
  | _                           => false
  end.

Module nan. (* Laws.test.nan *)

(* Laws.test.nan.signaling *)
(* [T -> Bool] *)
Definition signaling := fun (x : T) .
  match classify x with
  | Classification.SignalingNaN => true
  | _                           => false
  end.

(* Laws.test.nan.quiet *)
(* [T -> Bool] *)
Definition quiet := fun (x : T) .
  match classify x with
  | Classification.QuietNaN => true
  | _                       => false
  end.

End nan. (* Laws.test.nan *)

Module sign. (* Laws.test.sign *)

(* The sign bit is 1, a NaN's included, as IEEE 754's isSignMinus reads it. *)
(* Laws.test.sign.minus *)
(* [T -> Bool] *)
Definition minus := fun (x : T) .
  match convert.into.representation x with
  | Representation.Zero s         => Bit.convert.into.bool s
  | Representation.Infinity s     => Bit.convert.into.bool s
  | Representation.NaN s _ _      => Bit.convert.into.bool s
  | Representation.Finite s _ _ _ => Bit.convert.into.bool s
  end.

End sign. (* Laws.test.sign *)

End test. (* Laws.test *)

Module zero. (* Laws.zero *)

(* Laws.zero.positive *)
(* [T] *)
Definition positive := convert.from.representation (Representation.Zero 0%bit).

(* Laws.zero.negative *)
(* [T] *)
Definition negative := convert.from.representation (Representation.Zero 1%bit).

End zero. (* Laws.zero *)

Module infinity. (* Laws.infinity *)

(* Laws.infinity.positive *)
(* [T] *)
Definition positive := convert.from.representation (Representation.Infinity 0%bit).

(* Laws.infinity.negative *)
(* [T] *)
Definition negative := convert.from.representation (Representation.Infinity 1%bit).

End infinity. (* Laws.infinity *)

Module nan. (* Laws.nan *)

(* The quiet NaN of sign 0 whose payload is its leading bit alone, [2^(t - 1)]. *)
(* Laws.nan.quiet *)
(* [T] *)
Definition quiet :=
  convert.from.bits
    (assemble 0%bit (F.bias :: 1)%nat_fast
      (Nat0.Fast.halve (10 ^ F.width.significand.trailing)%nat_fast)).

End nan. (* Laws.nan *)

(* Laws.doubling *)
Local Lemma doubling : forall (b : Nat.Fast), (b + b = b :: 0)%nat_fast.
Proof.
  intro b.
  lemma facto
    : Nat.Fast.convert.into.nat (&b + &b)%nat_fast = Nat.Fast.convert.into.nat (&b :: 0)%nat_fast.
  {
    leibniz (Nat.Fast.conversion.addition &b &b) in |- *.
    simpl in |- *.
    quod idem est.
  }
  ipso (Nat.Fast.conversion.injectivity &facto).
Qed.

Module precision. (* Laws.precision *)

(* Laws.precision.doubling *)
Local Lemma doubling
  : (10 ^ F.precision = (10 ^ F.width.significand.trailing) :: 0)%nat_fast.
Proof.
  leibniz F.precision.specification in |- *.
  lemma facto
    : Nat.Fast.convert.into.nat (10 ^ (++ F.width.significand.trailing))%nat_fast
      = Nat.Fast.convert.into.nat ((10 ^ F.width.significand.trailing) :: 0)%nat_fast.
  {
    lemma appended
      : Nat.Fast.convert.into.nat ((10 ^ F.width.significand.trailing) :: 0)%nat_fast
        = (Nat.Fast.convert.into.nat (10 ^ F.width.significand.trailing)%nat_fast
          + Nat.Fast.convert.into.nat (10 ^ F.width.significand.trailing)%nat_fast)%n.
    {
      simpl in |- *.
      quod idem est.
    }
    leibniz
      &appended,
      (Nat.Fast.conversion.exponentiation 10%nat_fast (++ F.width.significand.trailing)%nat_fast),
      (Nat.Fast.conversion.exponentiation 10%nat_fast F.width.significand.trailing),
      (Nat.Fast.conversion.successor F.width.significand.trailing)
      in |- *.
    simpl in |- *.
    quod idem est.
  }
  ipso (Nat.Fast.conversion.injectivity &facto).
Qed.

End precision. (* Laws.precision *)

Module assembly. (* Laws.assembly *)

(* Below [2^w] and [2^t] the fields are read back as they were written. *)
(* Laws.assembly.retraction *)
Local Lemma retraction
  : forall (s : Bit) (exponent : Nat0.Fast) (trailing : Nat0.Fast),
      (exponent < (10 ^ F.width.exponent)%nat_fast)%nat0_fast
      -> (trailing < (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
      -> field.sign (assemble s exponent trailing) = s
        /\ field.exponent (assemble s exponent trailing) = exponent
        /\ field.significand.trailing (assemble s exponent trailing) = trailing.
Proof.
  intros s exponent trailing h k.
  lemma twice
    : (Nat0.Fast.Positive (10 ^ F.width.exponent)%nat_fast
      < Nat0.Fast.Positive (10 * 10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists (10 ^ F.width.exponent)%nat_fast.
    simpl in |- *.
    leibniz (doubling (10 ^ F.width.exponent)%nat_fast) in |- *.
    quod idem est.
  }
  lemma high
    : (Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent
      < Nat0.Fast.Positive (10 * 10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    match &s with | | end.
    - simpl in |- *.
      ipso (Nat0.Fast.order.strict.transitivity &h &twice).
    - simpl in |- *.
      let proof sum :=
        Nat0.Fast.addition.order.strict.monotonicity
          (Nat0.Fast.Positive (10 ^ F.width.exponent)%nat_fast) &exponent
          (Nat0.Fast.Positive (10 ^ F.width.exponent)%nat_fast)
          (Nat0.Fast.Positive (10 ^ F.width.exponent)%nat_fast)
          (disjoin (refl (Nat0.Fast.Positive (10 ^ F.width.exponent)%nat_fast)), _) &h.
      simpl in &sum.
      leibniz (doubling (10 ^ F.width.exponent)%nat_fast) in &sum.
      ipso &sum.
  }
  lemma below
    : ((Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)
        * (10 ^ F.width.significand.trailing)%nat_fast
      + &trailing
      < F.modulus)%nat0_fast.
  {
    leibniz F.modulus.specification in |- *.
    leibniz
      (Nat.Fast.multiplication.commutativity
        (10 * 10 ^ F.width.exponent)%nat_fast (10 ^ F.width.significand.trailing)%nat_fast),
      (Nat0.Fast.multiplication.commutativity
        (Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)%nat0_fast
        (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast))
      in |- *.
    ipso
      (Nat0.Fast.order.positional.boundedness
        (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
        (Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)%nat0_fast
        (Nat0.Fast.Positive (10 * 10 ^ F.width.exponent)%nat_fast)
        &trailing &high &k).
  }
  let proof r :=
    F.conversion.reduction
      ((Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)
          * (10 ^ F.width.significand.trailing)%nat_fast
        + &trailing)%nat0_fast.
  leibniz
    (Nat0.Fast.modulo.identity
      ((Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)
          * (10 ^ F.width.significand.trailing)%nat_fast
        + &trailing)%nat0_fast
      F.modulus &below)
    in &r.
  simpl field.sign, field.exponent, field.significand.trailing, assemble in |- *.
  leibniz &r in |- *.
  match
    (Nat0.Fast.division.uniqueness
      ((Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)
          * (10 ^ F.width.significand.trailing)%nat_fast
        + &trailing)%nat0_fast
      (10 ^ F.width.significand.trailing)%nat_fast
      (Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)%nat0_fast
      &trailing
      (conjoin (refl _), &k))
    with | quotient remainder end.
  leibniz &quotient, &remainder in |- *.
  match
    (Nat0.Fast.division.uniqueness
      (Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)%nat0_fast
      (10 ^ F.width.exponent)%nat_fast
      (Bit.convert.into.nat0.fast &s)
      &exponent
      (conjoin (refl _), &h))
    with | high_quotient high_remainder end.
  leibniz &high_quotient, &high_remainder in |- *.
  match &s with | | end.
  - simpl in |- *.
    ipso (conjoin (refl 0%bit), (conjoin (refl &exponent), (refl &trailing))).
  - simpl in |- *.
    ipso (conjoin (refl 1%bit), (conjoin (refl &exponent), (refl &trailing))).
Qed.

(* The bits are below [2 * 2^w * 2^t], so what lies above the exponent field
 * is 0 or 1, the sign bit.
 *)
(* Laws.assembly.section *)
Local Lemma section
  : forall (x : F.Bits),
      assemble (field.sign x) (field.exponent x) (field.significand.trailing x) = x.
Proof.
  intro x.
  let proof bound := F.conversion.boundedness &x.
  leibniz F.modulus.specification in &bound.
  lemma narrow
    : ~ (Nat0.Fast.Positive 10%nat_fast
        <= (F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
          /. (10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    simpl (~ _) in |- *.
    intro h.
    let proof q :=
      modus aequans
        (Nat0.Fast.division.characterization
          (Nat0.Fast.Positive 10%nat_fast)
          (F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
          (10 ^ F.width.exponent)%nat_fast),
        &h.
    let proof n :=
      modus aequans
        (Nat0.Fast.division.characterization
          (Nat0.Fast.Positive 10%nat_fast * (10 ^ F.width.exponent)%nat_fast)%nat0_fast
          (F.convert.into.nat0.fast &x)
          (10 ^ F.width.significand.trailing)%nat_fast),
        &q.
    ex (Nat0.Fast.order.strict.irreflexivity
          (Nat0.Fast.Positive
            (10 * 10 ^ F.width.exponent * 10 ^ F.width.significand.trailing)%nat_fast)
          (Closure.Reflexive.left.absorption &n &bound))
      quodlibet.
  }
  lemma cases
    : ((F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
          /. (10 ^ F.width.exponent)%nat_fast = 0
      \/ (F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
          /. (10 ^ F.width.exponent)%nat_fast = Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
  {
    match
      (Ordered.order.strict.trichotomy
        ((F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
          /. (10 ^ F.width.exponent)%nat_fast)%nat0_fast
        (Nat0.Fast.Positive Nat.Fast.Unity))
      with | smaller | rest end.
    - ipso (disjoin (Nat0.Fast.order.discreteness _ &smaller), _).
    - match &rest with | same | greater end.
      + ipso (disjoin _, &same).
      + let proof g
          : (Nat0.Fast.Positive 10%nat_fast
            <= (F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
              /. (10 ^ F.width.exponent)%nat_fast)%nat0_fast
          := Nat0.Fast.order.succession _ _ &greater.
        ex (&narrow &g) quodlibet.
  }
  simpl assemble, field.sign, field.exponent, field.significand.trailing in |- *.
  lemma bit
    : Bit.convert.into.nat0.fast
        match
          ((F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
            /. (10 ^ F.width.exponent)%nat_fast)%nat0_fast
        with
        | Nat0.Fast.Zero       => 0%bit
        | Nat0.Fast.Positive _ => 1%bit
        end
      = ((F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
        /. (10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    match &cases with | zero | one end.
    - leibniz &zero in |- *.
      simpl in |- *.
      quod idem est.
    - leibniz &one in |- *.
      simpl in |- *.
      quod idem est.
  }
  leibniz &bit in |- *.
  match
    (Nat0.Fast.division.specification
      (F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
      (10 ^ F.width.exponent)%nat_fast)
    with | high _ end.
  leibniz &high in |- *.
  match
    (Nat0.Fast.division.specification
      (F.convert.into.nat0.fast &x) (10 ^ F.width.significand.trailing)%nat_fast)
    with | whole _ end.
  leibniz &whole in |- *.
  ipso (F.conversion.section &x).
Qed.

End assembly. (* Laws.assembly *)

(* The exponent [e] of a normal value and its biased exponent [e + t + bias]
 * meet the bounds at the same places.
 *)
Module biasing. (* Laws.biasing *)

(* Laws.biasing.translation *)
Local Lemma translation
  : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed),
      Bin.Signed.compare (x + z)%b_signed (y + z)%b_signed = Bin.Signed.compare x y.
Proof.
  intros x y z.
  leibniz
    (Bin.Signed.addition.commutativity &x &z), (Bin.Signed.addition.commutativity &y &z)
    in |- *.
  ipso (Bin.Signed.comparison.translation &z &x &y).
Qed.

(* Laws.biasing.minimum *)
Local Lemma minimum
  : forall (e : Bin.Signed),
      Bin.Signed.less_than_or_equal_to
        (F.exponent.minimum - F.width.significand.trailing)%b_signed e
      = Bin.Signed.less_than_or_equal_to
          1%b_signed (e + F.width.significand.trailing + F.bias)%b_signed.
Proof.
  intro e.
  simpl Ordered.less_than_or_equal_to in |- *.
  leibniz
    <- (biasing.translation
          (F.exponent.minimum - F.width.significand.trailing)%b_signed &e
          F.width.significand.trailing),
    <- (biasing.translation
          (F.exponent.minimum - F.width.significand.trailing
            + F.width.significand.trailing)%b_signed
          (&e + F.width.significand.trailing)%b_signed
          F.bias),
    (Bin.Signed.addition.inversion.subtraction F.exponent.minimum F.width.significand.trailing),
    F.exponent.minimum.specification,
    F.exponent.maximum.specification,
    (Bin.Signed.addition.inversion.subtraction 1%b_signed F.bias)
    in |- *.
  quod idem est.
Qed.

(* Laws.biasing.maximum *)
Local Lemma maximum
  : forall (e : Bin.Signed),
      Bin.Signed.less_than_or_equal_to
        e (F.exponent.maximum - F.width.significand.trailing)%b_signed
      = Bin.Signed.less_than_or_equal_to
          (e + F.width.significand.trailing + F.bias)%b_signed (F.bias :: 0)%nat_fast.
Proof.
  intro e.
  lemma twice
    : (Bin.Signed.Positive F.bias + Bin.Signed.Positive F.bias)%b_signed
      = Bin.Signed.Positive (F.bias :: 0)%nat_fast.
  {
    ipso (congru Bin.Signed.Positive, (doubling F.bias)).
  }
  simpl Ordered.less_than_or_equal_to in |- *.
  leibniz
    <- (biasing.translation
          &e (F.exponent.maximum - F.width.significand.trailing)%b_signed
          F.width.significand.trailing),
    <- (biasing.translation
          (&e + F.width.significand.trailing)%b_signed
          (F.exponent.maximum - F.width.significand.trailing
            + F.width.significand.trailing)%b_signed
          F.bias),
    (Bin.Signed.addition.inversion.subtraction F.exponent.maximum F.width.significand.trailing),
    F.exponent.maximum.specification,
    &twice
    in |- *.
  quod idem est.
Qed.

End biasing. (* Laws.biasing *)

Module conversion. (* Laws.conversion *)

Module bits. (* Laws.conversion.bits *)

(* Laws.conversion.bits.retraction *)
Theorem retraction : forall (b : F.Bits), convert.into.bits (convert.from.bits b) = b.
Proof.
  intro b.
  simpl in |- *.
  quod idem est.
Qed.

(* Laws.conversion.bits.section *)
Theorem section : forall (x : T), convert.from.bits (convert.into.bits x) = x.
Proof.
  intro x.
  match &x with | introduction b end.
  simpl in |- *.
  simpl convert.from.bits in |- *.
  quod idem est.
Qed.

End bits. (* Laws.conversion.bits *)

Module representation. (* Laws.conversion.representation *)

(* Laws.conversion.representation.reading *)
Local Lemma reading
  : forall (s : Bit) (exponent : Nat0.Fast) (trailing : Nat0.Fast),
      (exponent < (10 ^ F.width.exponent)%nat_fast)%nat0_fast
      -> (trailing < (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
      -> convert.into.representation (convert.from.bits (assemble s exponent trailing))
        = decode s exponent trailing.
Proof.
  intros s exponent trailing h k.
  match (assembly.retraction &s &exponent &trailing &h &k) with | sign rest end.
  match &rest with | biased low end.
  simpl convert.into.representation in |- *.
  leibniz
    (conversion.bits.retraction (assemble &s &exponent &trailing)), &sign, &biased, &low
    in |- *.
  quod idem est.
Qed.

(* Laws.conversion.representation.decoding *)
Local Lemma decoding
  : forall (s : Bit) (exponent : Nat0.Fast) (trailing : Nat0.Fast),
      (exponent < (10 ^ F.width.exponent)%nat_fast)%nat0_fast
      -> (trailing < (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
      -> convert.from.representation (decode s exponent trailing)
        = convert.from.bits (assemble s exponent trailing).
Proof.
  intros s exponent trailing h k.
  match &exponent with | | q end.
  - match &trailing with | | r end.
    + simpl in |- *.
      quod idem est.
    + lemma short
        : Representation.test.normal
            (Nat0.Fast.Positive &r) (F.exponent.minimum - F.width.significand.trailing)%b_signed
          = false.
      {
        simpl Representation.test.normal in |- *.
        leibniz
          (modus aequans
            (Ordered.order.refutation (compare := Nat0.Fast.compare)
              (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
              (Nat0.Fast.Positive &r)),
            &k)
          in |- *.
        simpl in |- *.
        quod idem est.
      }
      lemma sub
        : Representation.test.subnormal
            (Nat0.Fast.Positive &r) (F.exponent.minimum - F.width.significand.trailing)%b_signed
          = true.
      {
        simpl Representation.test.subnormal in |- *.
        leibniz
          (modus aequans
            (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
              (Nat0.Fast.Positive &r)
              (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)),
            &k),
          (modus aequans
            (Ordered.comparison.equality.reflection (compare := Bin.Signed.compare)
              (F.exponent.minimum - F.width.significand.trailing)%b_signed
              (F.exponent.minimum - F.width.significand.trailing)%b_signed),
            (refl (F.exponent.minimum - F.width.significand.trailing)%b_signed))
          in |- *.
        simpl in |- *.
        quod idem est.
      }
      lemma a
        : Assert
            (Representation.test.normal
              (Nat0.Fast.Positive &r) (F.exponent.minimum - F.width.significand.trailing)%b_signed
            || Representation.test.subnormal
              (Nat0.Fast.Positive &r)
              (F.exponent.minimum - F.width.significand.trailing)%b_signed)%bool.
      {
        leibniz &short, &sub in |- *.
        simpl in |- *.
        ipso I.
      }
      simpl decode in |- *.
      leibniz
        (Assert.guarding.evaluation _
          (Representation.Finite
            &s (Nat0.Fast.Positive &r) (F.exponent.minimum - F.width.significand.trailing)%b_signed)
          &a)
        in |- *.
      simpl Option.unwrap_or, convert.from.representation in |- *.
      leibniz &short in |- *.
      simpl in |- *.
      quod idem est.
  - match (Nat.Fast.compare &q (F.bias :: 1)%nat_fast) with | | | end |- c.
    + lemma above
        : (&trailing + (10 ^ F.width.significand.trailing)%nat_fast
          < (10 ^ F.precision)%nat_fast)%nat0_fast.
      {
        leibniz precision.doubling in |- *.
        let proof m :=
          Nat0.Fast.addition.order.strict.monotonicity
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) &trailing
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
            (disjoin (refl (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)), _)
            &k.
        leibniz
          (Nat0.Fast.addition.commutativity
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) &trailing)
          in &m.
        let proof sum
          : (&trailing + (10 ^ F.width.significand.trailing)%nat_fast
            < Nat0.Fast.Positive
              (10 ^ F.width.significand.trailing
                + 10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
          := &m.
        leibniz (doubling (10 ^ F.width.significand.trailing)%nat_fast) in &sum.
        ipso &sum.
      }
      let proof one
        : (1 <= Bin.Signed.Positive &q)%b_signed
        := modus aequans
          (Bin.Signed.order.increment.specification 0%b_signed (Bin.Signed.Positive &q)),
          (Bin.Signed.order.sign.positivity &q).
      let proof below
        : (Bin.Signed.Positive &q < Bin.Signed.Positive (F.bias :: 0)%nat_fast + 1)%b_signed
        := modus aequans
          (Ordered.comparison.strict.specification (compare := Bin.Signed.compare)
            (Bin.Signed.Positive &q) (Bin.Signed.Positive (F.bias :: 1)%nat_fast)),
          &c.
      let proof top
        : (Bin.Signed.Positive &q <= Bin.Signed.Positive (F.bias :: 0)%nat_fast)%b_signed
        := modus aequans
          (Bin.Signed.order.discreteness
            (Bin.Signed.Positive &q) (Bin.Signed.Positive (F.bias :: 0)%nat_fast)),
          &below.
      lemma normal
        : Representation.test.normal
            (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
            (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed
          = true.
      {
        simpl Representation.test.normal in |- *.
        leibniz
          (biasing.minimum
            (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed),
          (biasing.maximum
            (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed),
          (Bin.Signed.addition.inversion.subtraction
            (Bin.Signed.Positive &q - F.bias)%b_signed F.width.significand.trailing),
          (Bin.Signed.addition.inversion.subtraction (Bin.Signed.Positive &q) F.bias),
          (modus aequans
            (Ordered.order.reflection (compare := Nat0.Fast.compare)
              (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
              (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast),
            (Nat0.Fast.addition.right.order.extensivity
              &trailing (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast))),
          (modus aequans
            (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
              (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
              (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)),
            &above),
          (modus aequans
            (Ordered.order.reflection (compare := Bin.Signed.compare)
              1%b_signed (Bin.Signed.Positive &q)),
            &one),
          (modus aequans
            (Ordered.order.reflection (compare := Bin.Signed.compare)
              (Bin.Signed.Positive &q) (Bin.Signed.Positive (F.bias :: 0)%nat_fast)),
            &top)
          in |- *.
        simpl in |- *.
        quod idem est.
      }
      lemma a
        : Assert
            (Representation.test.normal
              (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
              (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed
            || Representation.test.subnormal
              (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
              (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed)%bool.
      {
        leibniz &normal in |- *.
        simpl in |- *.
        ipso I.
      }
      lemma facto
        : decode &s (Nat0.Fast.Positive &q) &trailing
          = Option.unwrap_or (Representation.Zero &s)
              (Assert.guard
                (Representation.test.normal
                  (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                  (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed
                || Representation.test.subnormal
                  (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                  (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed)%bool
                (Representation.Finite
                  &s
                  (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                  (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed)).
      {
        simpl decode in |- *.
        leibniz &c in |- *.
        ipso (refl _).
      }
      lemma back
        : convert.from.representation
            (Representation.Finite
              &s
              (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
              (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed
              &a)
          = convert.from.bits
              (assemble &s
                (Option.unwrap_or 0%nat0_fast
                  (Bin.Signed.convert.into.nat0.fast
                    (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing
                      + F.width.significand.trailing + F.bias)%b_signed))
                (Nat0.Fast.saturating_sub
                  (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                  (10 ^ F.width.significand.trailing)%nat_fast)).
      {
        simpl convert.from.representation in |- *.
        leibniz &normal in |- *.
        ipso (refl _).
      }
      leibniz
        &facto,
        (Assert.guarding.evaluation _
          (Representation.Finite
            &s
            (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
            (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed)
          &a)
        in |- *.
      simpl Option.unwrap_or in |- *.
      leibniz
        &back,
        (Bin.Signed.addition.inversion.subtraction
          (Bin.Signed.Positive &q - F.bias)%b_signed F.width.significand.trailing),
        (Bin.Signed.addition.inversion.subtraction (Bin.Signed.Positive &q) F.bias),
        (Nat0.Fast.subtraction.saturating.inversion.addition
          &trailing (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast))
        in |- *.
      simpl Bin.Signed.convert.into.nat0.fast, Option.unwrap_or in |- *.
      quod idem est.
    + let proof same
        := modus aequans
          (Ordered.comparison.equality.specification (compare := Nat.Fast.compare)
            &q (F.bias :: 1)%nat_fast),
          &c.
      match &trailing with | | r end.
      * lemma facto
          : decode &s (Nat0.Fast.Positive &q) 0%nat0_fast = Representation.Infinity &s.
        {
          simpl decode in |- *.
          leibniz &c in |- *.
          ipso (refl _).
        }
        leibniz &facto, &same in |- *.
        simpl convert.from.representation in |- *.
        quod idem est.
      * lemma payload : Representation.test.payload (Nat0.Fast.Positive &r) = true.
        {
          simpl Representation.test.payload in |- *.
          leibniz
            (modus aequans
              (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
                (Nat0.Fast.Positive &r)
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)),
              &k)
            in |- *.
          simpl in |- *.
          quod idem est.
        }
        lemma a : Assert (Representation.test.payload (Nat0.Fast.Positive &r)).
        {
          leibniz &payload in |- *.
          simpl in |- *.
          ipso I.
        }
        lemma facto
          : decode &s (Nat0.Fast.Positive &q) (Nat0.Fast.Positive &r)
            = Option.unwrap_or (Representation.Infinity &s)
                (Assert.guard (Representation.test.payload (Nat0.Fast.Positive &r))
                  (Representation.NaN &s (Nat0.Fast.Positive &r))).
        {
          simpl decode in |- *.
          leibniz &c in |- *.
          ipso (refl _).
        }
        leibniz
          &facto,
          (Assert.guarding.evaluation _ (Representation.NaN &s (Nat0.Fast.Positive &r)) &a),
          &same
          in |- *.
        simpl Option.unwrap_or, convert.from.representation in |- *.
        quod idem est.
    + lemma reversed : Nat.Fast.compare (F.bias :: 1)%nat_fast &q = Comparison.Less.
      {
        leibniz (Nat.Fast.comparison.antisymmetry (F.bias :: 1)%nat_fast &q), &c in |- *.
        simpl in |- *.
        quod idem est.
      }
      let proof above
        : (Nat0.Fast.Positive (F.bias :: 1)%nat_fast < Nat0.Fast.Positive &q)%nat0_fast
        := modus aequans
          (Ordered.comparison.strict.specification (compare := Nat0.Fast.compare)
            (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) (Nat0.Fast.Positive &q)),
          &reversed.
      let proof next
        : (Nat0.Fast.Positive (10 * (++ F.bias))%nat_fast <= Nat0.Fast.Positive &q)%nat0_fast
        := Nat0.Fast.order.succession _ _ &above.
      leibniz <- F.bias.specification in &h.
      ex (Nat0.Fast.order.strict.irreflexivity
            (Nat0.Fast.Positive (10 * (++ F.bias))%nat_fast)
            (Closure.Reflexive.left.absorption &next &h))
        quodlibet.
Qed.

(* Laws.conversion.representation.retraction *)
Theorem retraction
  : forall (r : Representation), convert.into.representation (convert.from.representation r) = r.
Proof.
  intro r.
  lemma zero_exponent : (0 < (10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists (10 ^ F.width.exponent)%nat_fast.
    simpl in |- *.
    quod idem est.
  }
  lemma zero_trailing : (0 < (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists (10 ^ F.width.significand.trailing)%nat_fast.
    simpl in |- *.
    quod idem est.
  }
  lemma all_ones
    : (Nat0.Fast.Positive (F.bias :: 1)%nat_fast < (10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    leibniz <- F.bias.specification in |- *.
    simpl Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    ipso (refl _).
  }
  match &r with | s | s | s payload a | s m e a end.
  - simpl convert.from.representation in |- *.
    leibniz
      (conversion.representation.reading
        &s 0%nat0_fast 0%nat0_fast &zero_exponent &zero_trailing)
      in |- *.
    simpl decode in |- *.
    quod idem est.
  - simpl convert.from.representation in |- *.
    leibniz
      (conversion.representation.reading
        &s (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) 0%nat0_fast &all_ones &zero_trailing)
      in |- *.
    simpl decode in |- *.
    leibniz
      (Ordered.comparison.reflexivity (compare := Nat.Fast.compare) (F.bias :: 1)%nat_fast)
      in |- *.
    ipso (refl _).
  - let proof t
      : (Nat0.Fast.less_than 0%nat0_fast &payload
        && Nat0.Fast.less_than &payload (10 ^ F.width.significand.trailing)%nat_fast)%bool
        = true
      := modus aequans (Assert.specification (Representation.test.payload &payload)), &a.
    modus aequans (Bool.conjunction.truth.specification _ _), &t |- parts.
    match &parts with | positive small end.
    let proof below
      := modus aequans
        (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
          &payload (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)),
        &small.
    match &payload with | | p end.
    + let proof f : false = true := &positive.
      ex &f quodlibet.
    + simpl convert.from.representation in |- *.
      leibniz
        (conversion.representation.reading
          &s (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) (Nat0.Fast.Positive &p)
          &all_ones &below)
        in |- *.
      lemma facto
        : decode &s (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) (Nat0.Fast.Positive &p)
          = Option.unwrap_or (Representation.Infinity &s)
              (Assert.guard (Representation.test.payload (Nat0.Fast.Positive &p))
                (Representation.NaN &s (Nat0.Fast.Positive &p))).
      {
        simpl decode in |- *.
        leibniz
          (Ordered.comparison.reflexivity (compare := Nat.Fast.compare) (F.bias :: 1)%nat_fast)
          in |- *.
        ipso (refl _).
      }
      leibniz
        &facto,
        (Assert.guarding.evaluation _ (Representation.NaN &s (Nat0.Fast.Positive &p)) &a)
        in |- *.
      simpl Option.unwrap_or in |- *.
      quod idem est.
  - lemma cases
      : Representation.test.normal &m &e = true \/ Representation.test.normal &m &e = false.
    {
      match (Representation.test.normal &m &e) with | | end.
      - ipso (disjoin (refl true), _).
      - ipso (disjoin _, (refl false)).
    }
    match &cases with | n | n end.
    + lemma back
        : convert.from.representation (Representation.Finite &s &m &e &a)
          = convert.from.bits
              (assemble &s
                (Option.unwrap_or 0%nat0_fast
                  (Bin.Signed.convert.into.nat0.fast
                    (&e + F.width.significand.trailing + F.bias)%b_signed))
                (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast)).
      {
        simpl convert.from.representation in |- *.
        leibniz &n in |- *.
        ipso (refl _).
      }
      let proof t := &n.
      simpl Representation.test.normal in &t.
      modus aequans (Bool.conjunction.truth.specification _ _), &t |- t1.
      match &t1 with | t2 upper end.
      modus aequans (Bool.conjunction.truth.specification _ _), &t2 |- t3.
      match &t3 with | t4 lower end.
      modus aequans (Bool.conjunction.truth.specification _ _), &t4 |- t5.
      match &t5 with | wide narrow end.
      leibniz (biasing.minimum &e) in &lower.
      leibniz (biasing.maximum &e) in &upper.
      let proof least
        := modus aequans
          (Ordered.order.reflection (compare := Nat0.Fast.compare)
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) &m),
          &wide.
      let proof most
        := modus aequans
          (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
            &m (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)),
          &narrow.
      let proof whole := Nat0.Fast.subtraction.saturating.specification &least.
      lemma rest
        : (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast
          < (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast.
      {
        leibniz
          precision.doubling,
          <- (doubling (10 ^ F.width.significand.trailing)%nat_fast),
          <- &whole
          in &most.
        let proof sum
          : ((10 ^ F.width.significand.trailing)%nat_fast
              + Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast
            < Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast
              + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
          := &most.
        match
          (Nat0.Fast.less_than_or_equal_to
            (10 ^ F.width.significand.trailing)%nat_fast
            (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast))
          with | | end |- f.
        - let proof g
            := modus aequans
              (Ordered.order.reflection (compare := Nat0.Fast.compare)
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast)),
              &f.
          let proof raised
            := Nat0.Fast.addition.order.monotonicity
              (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
              (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
              (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast)
              &g.
          ex (Nat0.Fast.order.strict.irreflexivity
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast
                  + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                (Closure.Reflexive.left.absorption &raised &sum))
            quodlibet.
        - ipso
            (modus aequans
              (Ordered.order.refutation (compare := Nat0.Fast.compare)
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast)),
              &f).
      }
      match ((&e + F.width.significand.trailing + F.bias)%b_signed) with | p | | q end |- y.
      * let proof f : false = true := &lower.
        ex &f quodlibet.
      * let proof f : false = true := &lower.
        ex &f quodlibet.
      * let proof top
          := modus aequans
            (Ordered.order.reflection (compare := Bin.Signed.compare)
              (Bin.Signed.Positive &q) (Bin.Signed.Positive (F.bias :: 0)%nat_fast)),
            &upper.
        let proof below
          : (Bin.Signed.Positive &q < Bin.Signed.Positive (F.bias :: 1)%nat_fast)%b_signed
          := modus aequans
            (Bin.Signed.order.discreteness
              (Bin.Signed.Positive &q) (Bin.Signed.Positive (F.bias :: 0)%nat_fast)),
            &top.
        let proof c
          : Nat.Fast.compare &q (F.bias :: 1)%nat_fast = Comparison.Less
          := modus aequans
            (Ordered.comparison.strict.specification (compare := Bin.Signed.compare)
              (Bin.Signed.Positive &q) (Bin.Signed.Positive (F.bias :: 1)%nat_fast)),
            &below.
        let proof below_all_ones
          : (Nat0.Fast.Positive &q < Nat0.Fast.Positive (F.bias :: 1)%nat_fast)%nat0_fast
          := modus aequans
            (Ordered.comparison.strict.specification (compare := Nat0.Fast.compare)
              (Nat0.Fast.Positive &q) (Nat0.Fast.Positive (F.bias :: 1)%nat_fast)),
            &c.
        let proof fits := Nat0.Fast.order.strict.transitivity &below_all_ones &all_ones.
        leibniz &back in |- *.
        simpl Bin.Signed.convert.into.nat0.fast, Option.unwrap_or in |- *.
        leibniz
          (conversion.representation.reading &s (Nat0.Fast.Positive &q) _ &fits &rest)
          in |- *.
        lemma facto
          : decode &s (Nat0.Fast.Positive &q)
              (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast)
            = Option.unwrap_or (Representation.Zero &s)
                (Assert.guard
                  (Representation.test.normal
                    (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast
                      + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                    (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed
                  || Representation.test.subnormal
                    (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast
                      + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                    (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed)%bool
                  (Representation.Finite
                    &s
                    (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast
                      + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                    (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed)).
        {
          simpl decode in |- *.
          leibniz &c in |- *.
          ipso (refl _).
        }
        leibniz
          &facto,
          (Nat0.Fast.addition.commutativity
            (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast)
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)),
          &whole,
          <- &y,
          (Bin.Signed.subtraction.inversion.addition
            (&e + F.width.significand.trailing)%b_signed F.bias),
          (Bin.Signed.subtraction.inversion.addition &e F.width.significand.trailing),
          (Assert.guarding.evaluation _ (Representation.Finite &s &m &e) &a)
          in |- *.
        simpl Option.unwrap_or in |- *.
        quod idem est.
    + lemma back
        : convert.from.representation (Representation.Finite &s &m &e &a)
          = convert.from.bits (assemble &s 0%nat0_fast &m).
      {
        simpl convert.from.representation in |- *.
        leibniz &n in |- *.
        ipso (refl _).
      }
      let proof either
        := modus aequans
          (Assert.specification
            (Representation.test.normal &m &e || Representation.test.subnormal &m &e)%bool),
          &a.
      leibniz &n in &either.
      let proof t : Representation.test.subnormal &m &e = true := &either.
      simpl Representation.test.subnormal in &t.
      modus aequans (Bool.conjunction.truth.specification _ _), &t |- t1.
      match &t1 with | t2 same end.
      modus aequans (Bool.conjunction.truth.specification _ _), &t2 |- t3.
      match &t3 with | positive small end.
      let proof exponent
        := modus aequans
          (Ordered.comparison.equality.reflection (compare := Bin.Signed.compare)
            &e (F.exponent.minimum - F.width.significand.trailing)%b_signed),
          &same.
      let proof below
        := modus aequans
          (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
            &m (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)),
          &small.
      match &m with | | p end.
      * let proof f : false = true := &positive.
        ex &f quodlibet.
      * leibniz
          &back,
          (conversion.representation.reading
            &s 0%nat0_fast (Nat0.Fast.Positive &p) &zero_exponent &below)
          in |- *.
        simpl decode in |- *.
        leibniz
          <- &exponent,
          (Assert.guarding.evaluation _ (Representation.Finite &s (Nat0.Fast.Positive &p) &e) &a)
          in |- *.
        simpl Option.unwrap_or in |- *.
        quod idem est.
Qed.

(* Laws.conversion.representation.section *)
Theorem section
  : forall (x : T), convert.from.representation (convert.into.representation x) = x.
Proof.
  intro x.
  match &x with | introduction b end.
  match
    (Nat0.Fast.division.specification
      (F.convert.into.nat0.fast &b /. (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
      (10 ^ F.width.exponent)%nat_fast)
    with | _ exponent end.
  match
    (Nat0.Fast.division.specification
      (F.convert.into.nat0.fast &b) (10 ^ F.width.significand.trailing)%nat_fast)
    with | _ trailing end.
  simpl convert.into.representation, convert.into.bits in |- *.
  leibniz
    (conversion.representation.decoding
      (field.sign &b) (field.exponent &b) (field.significand.trailing &b) &exponent &trailing),
    (assembly.section &b)
    in |- *.
  simpl convert.from.bits in |- *.
  quod idem est.
Qed.

End representation. (* Laws.conversion.representation *)

End conversion. (* Laws.conversion *)

(* Laws.dichotomy *)
Local Lemma dichotomy : forall (b : Bool), b = true \/ b = false.
Proof.
  intro b.
  match &b with | | end.
  - ipso (disjoin (refl true), _).
  - ipso (disjoin _, (refl false)).
Qed.

(* Each class names the representations it is read from. *)
Module classification. (* Laws.classification *)

Module zero. (* Laws.classification.zero *)

(* Laws.classification.zero.positive *)
Theorem positive
  : forall (x : T),
      classify x = Classification.PositiveZero
      <-> convert.into.representation x = Representation.Zero 0%bit.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end.
      *quod idem est.
      * ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; simpl in &h; ex &h quodlibet.
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro r.
    simpl classify in |- *.
    leibniz &r in |- *.
    ipso (refl _).
Qed.

(* Laws.classification.zero.negative *)
Theorem negative
  : forall (x : T),
      classify x = Classification.NegativeZero
      <-> convert.into.representation x = Representation.Zero 1%bit.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end.
      *ex &h quodlibet.
      * quod idem est.
    + match &s with | | end; ex &h quodlibet.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; simpl in &h; ex &h quodlibet.
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro r.
    simpl classify in |- *.
    leibniz &r in |- *.
    ipso (refl _).
Qed.

End zero. (* Laws.classification.zero *)

Module infinity. (* Laws.classification.infinity *)

(* Laws.classification.infinity.positive *)
Theorem positive
  : forall (x : T),
      classify x = Classification.PositiveInfinity
      <-> convert.into.representation x = Representation.Infinity 0%bit.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end.
      *quod idem est.
      * ex &h quodlibet.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; simpl in &h; ex &h quodlibet.
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro r.
    simpl classify in |- *.
    leibniz &r in |- *.
    ipso (refl _).
Qed.

(* Laws.classification.infinity.negative *)
Theorem negative
  : forall (x : T),
      classify x = Classification.NegativeInfinity
      <-> convert.into.representation x = Representation.Infinity 1%bit.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end.
      *ex &h quodlibet.
      * quod idem est.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; simpl in &h; ex &h quodlibet.
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro r.
    simpl classify in |- *.
    leibniz &r in |- *.
    ipso (refl _).
Qed.

End infinity. (* Laws.classification.infinity *)

Module nan. (* Laws.classification.nan *)

(* Laws.classification.nan.quiet *)
Theorem quiet
  : forall (x : T),
      classify x = Classification.QuietNaN
      <-> forsome (s : Bit) (p : Nat0.Fast) (a : Assert (Representation.test.payload p)),
            convert.into.representation x = Representation.NaN s p a
            /\ Representation.test.quiet p = true.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end.
      * exists &s, &p, &a.
        ipso (conjoin (refl (Representation.NaN &s &p &a)), &q).
      * leibniz &q in &h.
        simpl in &h.
        ex &h quodlibet.
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro w.
    match &w with | s w1 end.
    match &w1 with | p w2 end.
    match &w2 with | a w3 end.
    match &w3 with | r q end.
    lemma facto
      : classify &x
        = match Representation.test.quiet &p with
          | true  => Classification.QuietNaN
          | false => Classification.SignalingNaN
          end.
    {
      simpl classify in |- *.
      leibniz &r in |- *.
      ipso (refl _).
    }
    leibniz &facto, &q in |- *.
    ipso (refl _).
Qed.

(* Laws.classification.nan.signaling *)
Theorem signaling
  : forall (x : T),
      classify x = Classification.SignalingNaN
      <-> forsome (s : Bit) (p : Nat0.Fast) (a : Assert (Representation.test.payload p)),
            convert.into.representation x = Representation.NaN s p a
            /\ Representation.test.quiet p = false.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end.
      * leibniz &q in &h.
        simpl in &h.
        ex &h quodlibet.
      * exists &s, &p, &a.
        ipso (conjoin (refl (Representation.NaN &s &p &a)), &q).
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro w.
    match &w with | s w1 end.
    match &w1 with | p w2 end.
    match &w2 with | a w3 end.
    match &w3 with | r q end.
    lemma facto
      : classify &x
        = match Representation.test.quiet &p with
          | true  => Classification.QuietNaN
          | false => Classification.SignalingNaN
          end.
    {
      simpl classify in |- *.
      leibniz &r in |- *.
      ipso (refl _).
    }
    leibniz &facto, &q in |- *.
    ipso (refl _).
Qed.

End nan. (* Laws.classification.nan *)

Module normal. (* Laws.classification.normal *)

(* Laws.classification.normal.positive *)
Theorem positive
  : forall (x : T),
      classify x = Classification.PositiveNormal
      <-> forsome (m : Nat0.Fast) (e : Bin.Signed)
            (a : Assert (Representation.test.normal m e || Representation.test.subnormal m e)%bool),
            convert.into.representation x = Representation.Finite 0%bit m e a
            /\ Representation.test.normal m e = true.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; simpl in &h; ex &h quodlibet.
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end.
      * exists &m, &e, &a.
        ipso (conjoin (refl (Representation.Finite 0%bit &m &e &a)), &n).
      * ex &h quodlibet.
      * ex &h quodlibet.
      * ex &h quodlibet.
  - intro w.
    match &w with | m w1 end.
    match &w1 with | e w2 end.
    match &w2 with | a w3 end.
    match &w3 with | r n end.
    lemma facto
      : classify &x
        = match Representation.test.normal &m &e with
          | true  => Classification.PositiveNormal
          | false => Classification.PositiveSubnormal
          end.
    {
      simpl classify in |- *.
      leibniz &r in |- *.
      ipso (refl _).
    }
    leibniz &facto, &n in |- *.
    ipso (refl _).
Qed.

(* Laws.classification.normal.negative *)
Theorem negative
  : forall (x : T),
      classify x = Classification.NegativeNormal
      <-> forsome (m : Nat0.Fast) (e : Bin.Signed)
            (a : Assert (Representation.test.normal m e || Representation.test.subnormal m e)%bool),
            convert.into.representation x = Representation.Finite 1%bit m e a
            /\ Representation.test.normal m e = true.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; simpl in &h; ex &h quodlibet.
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end.
      * ex &h quodlibet.
      * exists &m, &e, &a.
        ipso (conjoin (refl (Representation.Finite 1%bit &m &e &a)), &n).
      * ex &h quodlibet.
      * ex &h quodlibet.
  - intro w.
    match &w with | m w1 end.
    match &w1 with | e w2 end.
    match &w2 with | a w3 end.
    match &w3 with | r n end.
    lemma facto
      : classify &x
        = match Representation.test.normal &m &e with
          | true  => Classification.NegativeNormal
          | false => Classification.NegativeSubnormal
          end.
    {
      simpl classify in |- *.
      leibniz &r in |- *.
      ipso (refl _).
    }
    leibniz &facto, &n in |- *.
    ipso (refl _).
Qed.

End normal. (* Laws.classification.normal *)

Module subnormal. (* Laws.classification.subnormal *)

(* Laws.classification.subnormal.positive *)
Theorem positive
  : forall (x : T),
      classify x = Classification.PositiveSubnormal
      <-> forsome (m : Nat0.Fast) (e : Bin.Signed)
            (a : Assert (Representation.test.normal m e || Representation.test.subnormal m e)%bool),
            convert.into.representation x = Representation.Finite 0%bit m e a
            /\ Representation.test.normal m e = false.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; simpl in &h; ex &h quodlibet.
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end.
      * ex &h quodlibet.
      * ex &h quodlibet.
      * exists &m, &e, &a.
        ipso (conjoin (refl (Representation.Finite 0%bit &m &e &a)), &n).
      * ex &h quodlibet.
  - intro w.
    match &w with | m w1 end.
    match &w1 with | e w2 end.
    match &w2 with | a w3 end.
    match &w3 with | r n end.
    lemma facto
      : classify &x
        = match Representation.test.normal &m &e with
          | true  => Classification.PositiveNormal
          | false => Classification.PositiveSubnormal
          end.
    {
      simpl classify in |- *.
      leibniz &r in |- *.
      ipso (refl _).
    }
    leibniz &facto, &n in |- *.
    ipso (refl _).
Qed.

(* Laws.classification.subnormal.negative *)
Theorem negative
  : forall (x : T),
      classify x = Classification.NegativeSubnormal
      <-> forsome (m : Nat0.Fast) (e : Bin.Signed)
            (a : Assert (Representation.test.normal m e || Representation.test.subnormal m e)%bool),
            convert.into.representation x = Representation.Finite 1%bit m e a
            /\ Representation.test.normal m e = false.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; simpl in &h; ex &h quodlibet.
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end.
      * ex &h quodlibet.
      * ex &h quodlibet.
      * ex &h quodlibet.
      * exists &m, &e, &a.
        ipso (conjoin (refl (Representation.Finite 1%bit &m &e &a)), &n).
  - intro w.
    match &w with | m w1 end.
    match &w1 with | e w2 end.
    match &w2 with | a w3 end.
    match &w3 with | r n end.
    lemma facto
      : classify &x
        = match Representation.test.normal &m &e with
          | true  => Classification.NegativeNormal
          | false => Classification.NegativeSubnormal
          end.
    {
      simpl classify in |- *.
      leibniz &r in |- *.
      ipso (refl _).
    }
    leibniz &facto, &n in |- *.
    ipso (refl _).
Qed.

End subnormal. (* Laws.classification.subnormal *)

End classification. (* Laws.classification *)

Module narrowing. (* Laws.narrowing *)

Module rational. (* Laws.narrowing.rational *)

(* Laws.narrowing.rational.failure *)
Theorem failure : forall (x : T), convert.into.rational x = None <-> test.finite x = false.
Proof.
  intro x.
  simpl convert.into.rational, test.finite, classify in |- *.
  match (convert.into.representation &x) with | s | s | s p a | s m e a end.
  - match &s with | | end; divide et impera; intro h; ex &h quodlibet.
  - match &s with | | end; divide et impera; intro h; quod idem est.
  - match (dichotomy (Representation.test.quiet &p)) with | q | q end;
      leibniz &q in |- *; simpl in |- *; divide et impera; intro h; quod idem est.
  - match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
      leibniz &n in |- *; match &s with | | end;
      divide et impera; intro h; ex &h quodlibet.
Qed.

End rational. (* Laws.narrowing.rational *)

End narrowing. (* Laws.narrowing *)

End Laws.
