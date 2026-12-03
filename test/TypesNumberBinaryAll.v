(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Guards [JW.Types.Number.Binary.All] by importing that umbrella and nothing
 * else, so anything it fails to re-export is a build failure here. What
 * [Types.Number.All] forwards from it is guarded separately in
 * [TypesNumberAll.v].
 *)
From JW Require Import Types.Number.Binary.All.

Import Nat.Fast.Bits.

Definition types_number_binary_all_delivers_types
  : Nat.Fast -> Nat0.Fast -> Bin.Signed -> Verum
  := fun (_ : Nat.Fast) (_ : Nat0.Fast) (_ : Bin.Signed) . I.

Definition types_number_binary_all_delivers_bin_signed_notation
  : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed),
      ((x + y) + z = x + (y + z))%b_signed
  := Bin.Signed.addition.associativity.

Definition types_number_binary_all_delivers_bin_signed_subtraction_notation
  : (11 - 1011)%b_signed = (-1000)%b_signed /\ ((1011 - 11) - 1)%b_signed = 111%b_signed
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition types_number_binary_all_delivers_bin_signed_distributivity
  : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%b_signed
  := Bin.Signed.multiplication.distributivity.over.addition.

Definition types_number_binary_all_delivers_bin_signed_literal
  : (1011 + 1)%b_signed = 1100%b_signed
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_bin_signed_literal_negative
  : ((-1011) + 1011)%b_signed = 0%b_signed
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_bin_signed_multiplication_computes
  : ((-11) * 101)%b_signed = (-1111)%b_signed
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_bin_signed_division_computes
  : ((-1011) /. 11%nat_fast)%b_signed = (-11)%b_signed
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_bin_signed_comparison
  : Bin.Signed.compare (-1011)%b_signed 1011%b_signed = Comparison.Less
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_bin_signed_maximum_computes
  : Bin.Signed.max (-1011)%b_signed 1011%b_signed = 1011%b_signed
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_bin_signed_minimum_computes
  : Bin.Signed.min (-1011)%b_signed 1011%b_signed = (-1011)%b_signed
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_narrowing_nat0_fast_retraction
  : forall (n : Nat0.Fast), Bin.Signed.convert.into.nat0.fast n = Some n
  := Bin.Signed.narrowing.nat0.fast.retraction.

Definition types_number_binary_all_delivers_narrowing_nat0_fast_specification
  : forall (x : Bin.Signed) (n : Nat0.Fast), Bin.Signed.convert.into.nat0.fast x = Some n <-> x = n
  := Bin.Signed.narrowing.nat0.fast.specification.

Definition types_number_binary_all_delivers_integer
  : Integer
  := Bin.Signed.convert.into.integer (-1011)%b_signed.

Definition types_number_binary_all_delivers_numeral
  : Literal.Signed
  := Bin.Signed.convert.into.numeral (-1011)%b_signed.

Definition types_number_binary_all_delivers_well_founded
  : forall (x : Bin.Signed), Accessible (Induced (<)%nat0_fast Bin.Signed.abs) x
  := fun (x : Bin.Signed) . WF.accessibility x.
