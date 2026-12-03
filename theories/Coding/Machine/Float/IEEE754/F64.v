(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Coding.Machine.Float.IEEE754.
From JW Require Import Coding.Machine.Unsigned.U64.
From JW Require Import Core.All.
From JW Require Import Types.Number.Binary.Bin.
From JW Require Import Types.Number.Nat.
From JW Require Import Types.Number.Nat0.

Import Nat.Fast.Bits.

(* IEEE 754 binary64: a sign bit, 11 exponent bits and 52 trailing significand
 * bits, held in a [U64]. In this file the numbers are written in binary
 * digits: [1011] is 11, [110100] is 52, [110101] is 53 and [1111111111] is
 * 1023.
 *)

Module F64. (* F64 *)

(* binary64 as an [IEEE754.Format]. Its facts are closed computations, checked
 * by the kernel.
 *)
Module Format <: IEEE754.Format.

(* Format.Bits *)
(* [Type] *)
Definition Bits := U64.

Module width. (* Format.width *)

(* Format.width.exponent *)
(* [Nat.Fast] *)
Definition exponent := 1011%nat_fast.

Module significand. (* Format.width.significand *)

(* Format.width.significand.trailing *)
(* [Nat.Fast] *)
Definition trailing := 110100%nat_fast.

End significand. (* Format.width.significand *)

End width. (* Format.width *)

(* Format.precision *)
(* [Nat.Fast] *)
Definition precision := 110101%nat_fast.

(* Format.bias *)
(* [Nat.Fast] *)
Definition bias := 1111111111%nat_fast.

Module exponent. (* Format.exponent *)

(* Format.exponent.maximum *)
(* [Bin.Signed] *)
Definition maximum := 1111111111%b_signed.

(* Format.exponent.minimum *)
(* [Bin.Signed] *)
Definition minimum := (-1111111110)%b_signed.

Module maximum. (* Format.exponent.maximum *)

(* Format.exponent.maximum.specification *)
Theorem specification : exponent.maximum = bias.
Proof.
  ipso (refl exponent.maximum).
Qed.

End maximum. (* Format.exponent.maximum *)

Module minimum. (* Format.exponent.minimum *)

(* Format.exponent.minimum.specification *)
Theorem specification : exponent.minimum = (1 - exponent.maximum)%b_signed.
Proof.
  ipso (refl exponent.minimum).
Qed.

End minimum. (* Format.exponent.minimum *)

End exponent. (* Format.exponent *)

Module convert. (* Format.convert *)

Module into. (* Format.convert.into *)

Module nat0. (* Format.convert.into.nat0 *)

(* Format.convert.into.nat0.fast *)
(* [U64 -> Nat0.Fast] *)
Definition fast := U64.convert.into.nat0.fast.

End nat0. (* Format.convert.into.nat0 *)

End into. (* Format.convert.into *)

Module from. (* Format.convert.from *)

Module nat0. (* Format.convert.from.nat0 *)

(* Format.convert.from.nat0.fast *)
(* [Nat0.Fast -> U64] *)
Definition fast := U64.convert.from.nat0.fast.

End nat0. (* Format.convert.from.nat0 *)

End from. (* Format.convert.from *)

End convert. (* Format.convert *)

(* Format.modulus *)
(* [Nat.Fast] *)
Definition modulus := U64.modulus.

Module precision. (* Format.precision *)

(* Format.precision.specification *)
Theorem specification : precision = (++ width.significand.trailing)%nat_fast.
Proof.
  ipso (refl precision).
Qed.

End precision. (* Format.precision *)

Module bias. (* Format.bias *)

(* Format.bias.specification *)
Theorem specification : (10 * (++ bias) = 10 ^ width.exponent)%nat_fast.
Proof.
  ipso (refl (10 ^ width.exponent)%nat_fast).
Qed.

End bias. (* Format.bias *)

Module modulus. (* Format.modulus *)

(* Format.modulus.specification *)
Theorem specification
  : modulus = (10 * 10 ^ width.exponent * 10 ^ width.significand.trailing)%nat_fast.
Proof.
  ipso (refl modulus).
Qed.

End modulus. (* Format.modulus *)

Module conversion. (* Format.conversion *)

(* Format.conversion.boundedness *)
Definition boundedness := U64.conversion.boundedness.

(* Format.conversion.reduction *)
Definition reduction := U64.conversion.reduction.

(* Format.conversion.section *)
Definition section := U64.conversion.section.

End conversion. (* Format.conversion *)

End Format.

Include IEEE754.Laws Format.

Abbreviation F64 := T.

End F64. (* F64 *)

Abbreviation F64 := F64.T.
