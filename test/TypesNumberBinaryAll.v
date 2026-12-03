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

Definition types_number_binary_all_delivers_bin_signed_subtraction_specification
  : forall (x : Bin.Signed) (y : Bin.Signed), (x - y)%b_signed = (x + Bin.Signed.negate y)%b_signed
  := Bin.Signed.subtraction.specification.

Definition types_number_binary_all_delivers_bin_signed_subtraction_inversion_addition
  : forall (x : Bin.Signed) (y : Bin.Signed), ((x + y) - y)%b_signed = x
  := Bin.Signed.subtraction.inversion.addition.

Definition types_number_binary_all_delivers_bin_signed_addition_inversion_subtraction
  : forall (x : Bin.Signed) (y : Bin.Signed), ((x - y) + y)%b_signed = x
  := Bin.Signed.addition.inversion.subtraction.

Definition types_number_binary_all_delivers_bin_signed_subtraction_right_identity
  : forall (x : Bin.Signed), (x - Bin.Signed.Zero)%b_signed = x
  := Bin.Signed.subtraction.right.identity.

Definition types_number_binary_all_delivers_bin_signed_involution
  : forall (x : Bin.Signed),
      Bin.Signed.negate (Bin.Signed.negate x) = x
  := Bin.Signed.negation.involution.

Definition types_number_binary_all_delivers_bin_signed_distributivity
  : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%b_signed
  := Bin.Signed.multiplication.distributivity.over.addition.

Definition types_number_binary_all_delivers_bin_signed_division_magnitude
  : forall (x : Bin.Signed) (d : Nat.Fast),
      Bin.Signed.abs (x /. d)%b_signed = (Bin.Signed.abs x /. d)%nat0_fast
  := Bin.Signed.division.magnitude.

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

Definition types_number_binary_all_delivers_difference_additivity
  : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
      (Bin.Signed.sub.nat0.fast a b + Bin.Signed.sub.nat0.fast c d
        = Bin.Signed.sub.nat0.fast (a + c)%nat0_fast (b + d)%nat0_fast)%b_signed
  := Bin.Signed.difference.additivity.

Definition types_number_binary_all_delivers_difference_invariance
  : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
      (a + d = c + b)%nat0_fast ->
      Bin.Signed.sub.nat0.fast a b = Bin.Signed.sub.nat0.fast c d
  := @Bin.Signed.difference.invariance.

Definition types_number_binary_all_delivers_difference_identity
  : forall (a : Nat0.Fast), Bin.Signed.sub.nat0.fast a 0%nat0_fast = a
  := Bin.Signed.difference.identity.

Definition types_number_binary_all_delivers_difference_negation
  : forall (b : Nat0.Fast), Bin.Signed.sub.nat0.fast 0%nat0_fast b = (- b)%b_signed
  := Bin.Signed.difference.negation.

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

Definition types_number_binary_all_delivers_bin_signed_addition_order_strict_monotonicity
  : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed), (y < z -> x + y < x + z)%b_signed
  := Bin.Signed.addition.order.strict.monotonicity.

Definition types_number_binary_all_delivers_bin_signed_addition_order_strict_cancellation
  : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed), (x + y < x + z -> y < z)%b_signed
  := Bin.Signed.addition.order.strict.cancellation.

Definition types_number_binary_all_delivers_bin_signed_addition_order_monotonicity
  : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed), (y <= z -> x + y <= x + z)%b_signed
  := Bin.Signed.addition.order.monotonicity.

Definition types_number_binary_all_delivers_bin_signed_addition_order_mixed_monotonicity
  : forall (a : Bin.Signed) (b : Bin.Signed) (c : Bin.Signed) (d : Bin.Signed), (a <= c -> b < d -> a + b < c + d)%b_signed
  := Bin.Signed.addition.order.mixed.monotonicity.

Definition types_number_binary_all_delivers_bin_signed_addition_order_accumulation
  : forall (a : Bin.Signed) (b : Bin.Signed) (c : Bin.Signed) (d : Bin.Signed), (a <= c -> b <= d -> a + b <= c + d)%b_signed
  := Bin.Signed.addition.order.accumulation.

Definition types_number_binary_all_delivers_bin_signed_order_sign_negativity
  : forall (p : Nat.Fast), (Bin.Signed.Negative p < 0)%b_signed
  := Bin.Signed.order.sign.negativity.

Definition types_number_binary_all_delivers_bin_signed_order_sign_positivity
  : forall (p : Nat.Fast), (0 < Bin.Signed.Positive p)%b_signed
  := Bin.Signed.order.sign.positivity.

Definition types_number_binary_all_delivers_bin_signed_order_negation_strict_reversal
  : forall (x : Bin.Signed) (y : Bin.Signed), (x < y <-> - y < - x)%b_signed
  := Bin.Signed.order.negation.strict.reversal.

Definition types_number_binary_all_delivers_bin_signed_order_negation_reversal
  : forall (x : Bin.Signed) (y : Bin.Signed), (x <= y -> - y <= - x)%b_signed
  := Bin.Signed.order.negation.reversal.

Definition types_number_binary_all_delivers_bin_signed_order_subtraction_left_monotonicity
  : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed), (y < z -> y - x < z - x)%b_signed
  := Bin.Signed.order.subtraction.left.monotonicity.

Definition types_number_binary_all_delivers_bin_signed_order_subtraction_right_antitonicity
  : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed), (y < z -> x - z < x - y)%b_signed
  := Bin.Signed.order.subtraction.right.antitonicity.

Definition types_number_binary_all_delivers_bin_signed_order_subtraction_positivity
  : forall (x : Bin.Signed) (y : Bin.Signed), (x < y <-> 0 < y - x)%b_signed
  := Bin.Signed.order.subtraction.positivity.

Definition types_number_binary_all_delivers_bin_signed_order_incrementation_extensivity
  : forall (x : Bin.Signed), (x < x + 1)%b_signed
  := Bin.Signed.order.incrementation.extensivity.

Definition types_number_binary_all_delivers_bin_signed_order_incrementation_specification
  : forall (x : Bin.Signed) (y : Bin.Signed), (x < y <-> x + 1 <= y)%b_signed
  := Bin.Signed.order.incrementation.specification.

Definition types_number_binary_all_delivers_bin_signed_order_incrementation_adjacency
  : forall (x : Bin.Signed) (y : Bin.Signed), (~ (x < y /\ y < x + 1))%b_signed
  := Bin.Signed.order.incrementation.adjacency.

Definition types_number_binary_all_delivers_bin_signed_order_decrementation_extensivity
  : forall (x : Bin.Signed), (x - 1 < x)%b_signed
  := Bin.Signed.order.decrementation.extensivity.

Definition types_number_binary_all_delivers_bin_signed_order_discreteness
  : forall (x : Bin.Signed) (y : Bin.Signed), (x < y + 1 <-> x <= y)%b_signed
  := Bin.Signed.order.discreteness.

Definition types_number_binary_all_delivers_bin_signed_order_embedding_preservation
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      (m < n)%nat0_fast <-> (Bin.Signed.convert.from.nat0.fast m < Bin.Signed.convert.from.nat0.fast n)%b_signed
  := Bin.Signed.order.embedding.preservation.

Definition types_number_binary_all_delivers_bin_signed_order_embedding_nonnegativity
  : forall (n : Nat0.Fast), (0 <= Bin.Signed.convert.from.nat0.fast n)%b_signed
  := Bin.Signed.order.embedding.nonnegativity.

Definition types_number_binary_all_delivers_bin_signed_multiplication_left_negation
  : forall (x : Bin.Signed) (y : Bin.Signed), (- x * y = - (x * y))%b_signed
  := Bin.Signed.multiplication.left.negation.

Definition types_number_binary_all_delivers_bin_signed_multiplication_left_order_strict_monotonicity
  : forall (k : Bin.Signed) (x : Bin.Signed) (y : Bin.Signed), (0 < k -> x < y -> k * x < k * y)%b_signed
  := Bin.Signed.multiplication.left.order.strict.monotonicity.

Definition types_number_binary_all_delivers_bin_signed_multiplication_left_order_strict_reversal
  : forall (k : Bin.Signed) (x : Bin.Signed) (y : Bin.Signed), (k < 0 -> x < y -> k * y < k * x)%b_signed
  := Bin.Signed.multiplication.left.order.strict.reversal.

Definition types_number_binary_all_delivers_bin_signed_multiplication_left_order_monotonicity
  : forall (k : Bin.Signed) (x : Bin.Signed) (y : Bin.Signed), (0 <= k -> x <= y -> k * x <= k * y)%b_signed
  := Bin.Signed.multiplication.left.order.monotonicity.

Definition types_number_binary_all_delivers_bin_signed_multiplication_sign_positivity
  : forall (x : Bin.Signed) (y : Bin.Signed), (0 < x -> 0 < y -> 0 < x * y)%b_signed
  := Bin.Signed.multiplication.sign.positivity.

Definition types_number_binary_all_delivers_bin_signed_multiplication_sign_negation_positivity
  : forall (x : Bin.Signed) (y : Bin.Signed), (x < 0 -> y < 0 -> 0 < x * y)%b_signed
  := Bin.Signed.multiplication.sign.negation.positivity.

Definition types_number_binary_all_delivers_bin_signed_multiplication_sign_left_negativity
  : forall (x : Bin.Signed) (y : Bin.Signed), (x < 0 -> 0 < y -> x * y < 0)%b_signed
  := Bin.Signed.multiplication.sign.left.negativity.

Definition types_number_binary_all_delivers_bin_signed_multiplication_sign_right_negativity
  : forall (x : Bin.Signed) (y : Bin.Signed), (0 < x -> y < 0 -> x * y < 0)%b_signed
  := Bin.Signed.multiplication.sign.right.negativity.

Definition types_number_binary_all_delivers_bin_signed_comparison_translation
  : forall (z : Bin.Signed) (x : Bin.Signed) (y : Bin.Signed), Bin.Signed.compare (z + x)%b_signed (z + y)%b_signed = Bin.Signed.compare x y
  := Bin.Signed.comparison.translation.

Definition types_number_binary_all_delivers_bin_signed_comparison_negation
  : forall (x : Bin.Signed) (y : Bin.Signed), Bin.Signed.compare (- x)%b_signed (- y)%b_signed = Bin.Signed.compare y x
  := Bin.Signed.comparison.negation.

Definition types_number_binary_all_delivers_bin_signed_minimum_left_distributivity_addition
  : forall (z : Bin.Signed) (x : Bin.Signed) (y : Bin.Signed),
      (z + Bin.Signed.min x y)%b_signed = Bin.Signed.min (z + x)%b_signed (z + y)%b_signed
  := Bin.Signed.minimum.left.distributivity.addition.

Definition types_number_binary_all_delivers_bin_signed_maximum_left_distributivity_addition
  : forall (z : Bin.Signed) (x : Bin.Signed) (y : Bin.Signed),
      (z + Bin.Signed.max x y)%b_signed = Bin.Signed.max (z + x)%b_signed (z + y)%b_signed
  := Bin.Signed.maximum.left.distributivity.addition.

Definition types_number_binary_all_delivers_bin_signed_minimum_duality
  : forall (x : Bin.Signed) (y : Bin.Signed), (- Bin.Signed.min x y)%b_signed = Bin.Signed.max (- x)%b_signed (- y)%b_signed
  := Bin.Signed.minimum.duality.
