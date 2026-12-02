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
  : Nat.Fast -> Nat0.Fast -> SignedBin -> Verum
  := fun (_ : Nat.Fast) (_ : Nat0.Fast) (_ : SignedBin) . I.

Definition types_number_binary_all_delivers_bin_notation
  : forall (a : Nat.Fast) (b : Nat.Fast), (a + b)%nat_fast = (b + a)%nat_fast
  := Nat.Fast.addition.commutativity.

Definition types_number_binary_all_delivers_bin0_notation
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      (m && n)%nat0_fast = (n && m)%nat0_fast
  := Nat0.Fast.conjunction.commutativity.

Definition types_number_binary_all_delivers_bin0_addition_conicality
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      (m + n)%nat0_fast = Nat0.Fast.Zero -> m = Nat0.Fast.Zero /\ n = Nat0.Fast.Zero
  := Nat0.Fast.addition.conicality.

Definition types_number_binary_all_delivers_bin0_multiplication_integrality
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      (m * n)%nat0_fast = Nat0.Fast.Zero -> m = Nat0.Fast.Zero \/ n = Nat0.Fast.Zero
  := Nat0.Fast.multiplication.integrality.

Definition types_number_binary_all_delivers_signed_bin_notation
  : forall (x : SignedBin) (y : SignedBin) (z : SignedBin),
      ((x + y) + z = x + (y + z))%b_signed
  := SignedBin.addition.associativity.

Definition types_number_binary_all_delivers_signed_bin_subtraction_notation
  : (11 - 1011)%b_signed = (-1000)%b_signed /\ ((1011 - 11) - 1)%b_signed = 111%b_signed
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition types_number_binary_all_delivers_signed_bin_subtraction_specification
  : forall (x : SignedBin) (y : SignedBin), (x - y)%b_signed = (x + SignedBin.negate y)%b_signed
  := SignedBin.subtraction.specification.

Definition types_number_binary_all_delivers_signed_bin_subtraction_inversion_addition
  : forall (x : SignedBin) (y : SignedBin), ((x + y) - y)%b_signed = x
  := SignedBin.subtraction.inversion.addition.

Definition types_number_binary_all_delivers_signed_bin_addition_inversion_subtraction
  : forall (x : SignedBin) (y : SignedBin), ((x - y) + y)%b_signed = x
  := SignedBin.addition.inversion.subtraction.

Definition types_number_binary_all_delivers_signed_bin_subtraction_right_identity
  : forall (x : SignedBin), (x - SignedBin.Zero)%b_signed = x
  := SignedBin.subtraction.right.identity.

Definition types_number_binary_all_delivers_signed_bin_involution
  : forall (x : SignedBin),
      SignedBin.negate (SignedBin.negate x) = x
  := SignedBin.negation.involution.

Definition types_number_binary_all_delivers_signed_bin_distributivity
  : forall (x : SignedBin) (y : SignedBin) (z : SignedBin),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%b_signed
  := SignedBin.multiplication.distributivity.over.addition.

Definition types_number_binary_all_delivers_bin0_division_specification
  : forall (n : Nat0.Fast) (d : Nat.Fast),
      ((n /. d) * d + (n %. d) = n /\ (n %. d) < d)%nat0_fast
  := Nat0.Fast.division.specification.

Definition types_number_binary_all_delivers_bin0_gcd_commutativity
  : forall (a : Nat0.Fast) (b : Nat0.Fast), Nat0.Fast.gcd a b = Nat0.Fast.gcd b a
  := Nat0.Fast.gcd.commutativity.

Definition types_number_binary_all_delivers_bin0_shift_quotient
  : forall (n : Nat0.Fast) (k : Nat.Fast),
      Nat0.Fast.shift_right n (Nat.Fast.convert.into.nat k) = (n /. (10 ^ k)%nat_fast)%nat0_fast
  := Nat0.Fast.shift.right.quotient.

Definition types_number_binary_all_delivers_signed_bin_division_magnitude
  : forall (x : SignedBin) (d : Nat.Fast),
      SignedBin.abs (x /. d)%b_signed = (SignedBin.abs x /. d)%nat0_fast
  := SignedBin.division.magnitude.

Definition types_number_binary_all_delivers_bin_literal
  : (1011 + 1)%nat_fast = 1100%nat_fast
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_bin0_literal
  : (1011 + 1)%nat0_fast = 1100%nat0_fast
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_bin_decimal_literal
  : 2024%nat_fast_decimal = 11111101000%nat_fast
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_bin_decimal_digits
  : Nat.Fast.convert.into.dec 11111101000%nat_fast
    = Literal.DEC.Unsigned.Two
        (Literal.DEC.Unsigned.Zero
          (Literal.DEC.Unsigned.Two
            (Literal.DEC.Unsigned.Four Literal.DEC.Unsigned.End)))
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_bin0_decimal_literal
  : 738944%nat0_fast_decimal = 10110100011010000000%nat0_fast
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_bin0_decimal_zero
  : 0%nat0_fast_decimal = 0%nat0_fast
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_signed_bin_literal
  : (1011 + 1)%b_signed = 1100%b_signed
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_signed_bin_literal_negative
  : ((-1011) + 1011)%b_signed = 0%b_signed
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_signed_bin_multiplication_computes
  : ((-11) * 101)%b_signed = (-1111)%b_signed
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_bin0_division_computes
  : (1011 /. 11%nat_fast)%nat0_fast = 11%nat0_fast
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_bin0_modulo_computes
  : (1011 %. 11%nat_fast)%nat0_fast = 10%nat0_fast
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_bin0_gcd_computes
  : Nat0.Fast.gcd 1100%nat0_fast 10010%nat0_fast = 110%nat0_fast
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_signed_bin_division_computes
  : ((-1011) /. 11%nat_fast)%b_signed = (-11)%b_signed
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_large_division_computes
  : (1111111111111111111111111111111111111111111111111111111111111111
      /. 100000000000000000000000000000001%nat_fast)%nat0_fast
    = 11111111111111111111111111111111%nat0_fast
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_large_gcd_computes
  : Nat0.Fast.gcd
      1111111111111111111111111111111111111111111111111111111111111111%nat0_fast
      100000000000000000000000000000001%nat0_fast
    = 100000000000000000000000000000001%nat0_fast
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_bin_comparison
  : Nat.Fast.compare (Nat.Fast.Unity :: 1)%nat_fast (Nat.Fast.Unity :: 0)%nat_fast = Comparison.Greater
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_signed_bin_comparison
  : SignedBin.compare (-1011)%b_signed 1011%b_signed = Comparison.Less
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_bin_maximum_computes
  : Nat.Fast.max (Nat.Fast.Unity :: 1)%nat_fast (Nat.Fast.Unity :: 0)%nat_fast = (Nat.Fast.Unity :: 1)%nat_fast
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_signed_bin_maximum_computes
  : SignedBin.max (-1011)%b_signed 1011%b_signed = 1011%b_signed
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_signed_bin_minimum_computes
  : SignedBin.min (-1011)%b_signed 1011%b_signed = (-1011)%b_signed
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_modulo_identity
  : forall (n : Nat0.Fast) (d : Nat.Fast),
      (n < Nat0.Fast.Positive d -> n %. d = n)%nat0_fast
  := Nat0.Fast.modulo.identity.

Definition types_number_binary_all_delivers_modulo_sum_absorption
  : forall (a : Nat0.Fast) (b : Nat0.Fast) (d : Nat.Fast),
      (((a %. d) + b) %. d = (a + b) %. d)%nat0_fast
  := Nat0.Fast.modulo.sum.left.absorption.

Definition types_number_binary_all_delivers_modulo_sum_invariance
  : forall (a : Nat0.Fast) (b : Nat0.Fast) (d : Nat.Fast),
      (b %. d = 0 -> (a + b) %. d = a %. d)%nat0_fast
  := Nat0.Fast.modulo.sum.right.invariance.

Definition types_number_binary_all_delivers_division_translation
  : forall (n : Nat0.Fast) (d : Nat.Fast),
      ((n + Nat0.Fast.Positive d) /. d = (n /. d) + 1)%nat0_fast
  := Nat0.Fast.division.translation.

Definition types_number_binary_all_delivers_division_succession_interior
  : forall (n : Nat0.Fast) (d : Nat.Fast),
      ((n %. d) + 1 < Nat0.Fast.Positive d
        -> ((n + 1) /. d = n /. d) /\ ((n + 1) %. d = (n %. d) + 1))%nat0_fast
  := Nat0.Fast.division.succession.interior.

Definition types_number_binary_all_delivers_division_succession_carry
  : forall (n : Nat0.Fast) (d : Nat.Fast),
      ((n %. d) + 1 = Nat0.Fast.Positive d
        -> ((n + 1) /. d = (n /. d) + 1) /\ ((n + 1) %. d = 0))%nat0_fast
  := Nat0.Fast.division.succession.carry.

Definition types_number_binary_all_delivers_modulo_nesting
  : forall (n : Nat0.Fast) (d : Nat.Fast) (k : Nat.Fast),
      ((n %. (d * k)%nat_fast) %. d = n %. d)%nat0_fast
  := Nat0.Fast.modulo.nesting.

Definition types_number_binary_all_delivers_order_succession
  : forall (m : Nat0.Fast) (n : Nat0.Fast), (m < n -> m + 1 <= n)%nat0_fast
  := Nat0.Fast.order.succession.

Definition types_number_binary_all_delivers_modulo_product_absorption
  : forall (a : Nat0.Fast) (b : Nat0.Fast) (d : Nat.Fast),
      (((a %. d) * b) %. d = (a * b) %. d)%nat0_fast
  := Nat0.Fast.modulo.product.left.absorption.

Definition types_number_binary_all_delivers_shift_left_multiplication
  : forall (n : Nat0.Fast) (k : Nat0),
      Nat0.Fast.shift_left n k = (n * Nat0.Fast.shift_left 1 k)%nat0_fast
  := Nat0.Fast.shift.left.multiplication.

Definition types_number_binary_all_delivers_decimal_reading_computes
  : Nat0.Fast.convert.from.dec 0%nat0_fast
      (Literal.DEC.Unsigned.Two
        (Literal.DEC.Unsigned.Five
          (Literal.DEC.Unsigned.Five Literal.DEC.Unsigned.End)))
    = 11111111%nat0_fast
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_decimal_printing_computes
  : Nat0.Fast.convert.into.dec 11111111%nat0_fast
    = Literal.DEC.Unsigned.Two
        (Literal.DEC.Unsigned.Five
          (Literal.DEC.Unsigned.Five Literal.DEC.Unsigned.End))
  := Identity.reflexivity _.

Definition types_number_binary_all_delivers_difference_additivity
  : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
      (SignedBin.b0_difference a b + SignedBin.b0_difference c d
        = SignedBin.b0_difference (a + c)%nat0_fast (b + d)%nat0_fast)%b_signed
  := SignedBin.difference.additivity.

Definition types_number_binary_all_delivers_difference_invariance
  : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
      (a + d = c + b)%nat0_fast ->
      SignedBin.b0_difference a b = SignedBin.b0_difference c d
  := @SignedBin.difference.invariance.

Definition types_number_binary_all_delivers_difference_identity
  : forall (a : Nat0.Fast), SignedBin.b0_difference a 0%nat0_fast = a
  := SignedBin.difference.identity.

Definition types_number_binary_all_delivers_difference_negation
  : forall (b : Nat0.Fast), SignedBin.b0_difference 0%nat0_fast b = (- b)%b_signed
  := SignedBin.difference.negation.

Definition types_number_binary_all_delivers_narrowing_bin0_retraction
  : forall (n : Nat0.Fast), SignedBin.convert.into.b0 n = Some n
  := SignedBin.narrowing.bin0.retraction.

Definition types_number_binary_all_delivers_narrowing_bin0_specification
  : forall (x : SignedBin) (n : Nat0.Fast), SignedBin.convert.into.b0 x = Some n <-> x = n
  := SignedBin.narrowing.bin0.specification.

Definition types_number_binary_all_delivers_addition_order_monotonicity
  : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (m <= n -> k + m <= k + n)%nat0_fast
  := Nat0.Fast.addition.order.monotonicity.

Definition types_number_binary_all_delivers_addition_order_cancellation
  : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (k + m <= k + n -> m <= n)%nat0_fast
  := Nat0.Fast.addition.order.cancellation.

Definition types_number_binary_all_delivers_order_discreteness
  : forall (n : Nat0.Fast), (n < 1 -> n = 0)%nat0_fast
  := Nat0.Fast.order.discreteness.

Definition types_number_binary_all_delivers_order_minimum
  : forall (n : Nat0.Fast), (0 <= n)%nat0_fast
  := Nat0.Fast.order.minimum.

Definition types_number_binary_all_delivers_addition_order_accumulation
  : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast), (a <= c -> b <= d -> a + b <= c + d)%nat0_fast
  := Nat0.Fast.addition.order.accumulation.

Definition types_number_binary_all_delivers_multiplication_left_order_monotonicity
  : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast), (m <= n -> k * m <= k * n)%nat0_fast
  := Nat0.Fast.multiplication.left.order.monotonicity.

Definition types_number_binary_all_delivers_order_positional_boundedness
  : forall (k : Nat0.Fast) (q : Nat0.Fast) (b : Nat0.Fast) (r : Nat0.Fast), (q < b -> r < k -> k * q + r < k * b)%nat0_fast
  := Nat0.Fast.order.positional.boundedness.

Definition types_number_binary_all_delivers_order_positional_monotonicity
  : forall (k : Nat0.Fast) (q1 : Nat0.Fast) (r1 : Nat0.Fast) (q2 : Nat0.Fast) (r2 : Nat0.Fast),
      (q1 < q2 -> r1 < k -> k * q1 + r1 < k * q2 + r2)%nat0_fast
  := Nat0.Fast.order.positional.monotonicity.

Definition types_number_binary_all_delivers_division_characterization
  : forall (m : Nat0.Fast) (n : Nat0.Fast) (d : Nat.Fast), (m * Nat0.Fast.Positive d <= n <-> m <= n /. d)%nat0_fast
  := Nat0.Fast.division.characterization.

(* The types the operations above take and return, named rather than merely
 * produced: a client who cannot write them cannot state anything about them.
 *)
Definition types_number_binary_all_delivers_bool
  : Bool
  := Nat.Fast.equal_to Nat.Fast.Unity Nat.Fast.Unity.

Definition types_number_binary_all_delivers_option
  : Option Nat.Fast
  := Nat.Fast.sub (Nat.Fast.Unity :: 0)%nat_fast Nat.Fast.Unity.

Definition types_number_binary_all_delivers_product
  : Product Nat0.Fast Nat0.Fast
  := Nat0.Fast.div 1011%nat0_fast 11%nat_fast.

Definition types_number_binary_all_delivers_nat
  : Nat
  := Nat.Fast.convert.into.nat Nat.Fast.Unity.

Definition types_number_binary_all_delivers_nat0
  : Nat0
  := Nat0.Fast.convert.into.nat0 1011%nat0_fast.

Definition types_number_binary_all_delivers_integer
  : Integer
  := SignedBin.convert.into.integer (-1011)%b_signed.

Definition types_number_binary_all_delivers_numeral
  : Literal.Signed
  := SignedBin.convert.into.numeral (-1011)%b_signed.

Definition types_number_binary_all_delivers_well_founded
  : forall (x : SignedBin), Accessible (Induced (<)%nat0_fast SignedBin.abs) x
  := fun (x : SignedBin) . WF.accessibility x.

Definition types_number_binary_all_delivers_signed_bin_addition_order_strict_monotonicity
  : forall (x : SignedBin) (y : SignedBin) (z : SignedBin), (y < z -> x + y < x + z)%b_signed
  := SignedBin.addition.order.strict.monotonicity.

Definition types_number_binary_all_delivers_signed_bin_addition_order_strict_cancellation
  : forall (x : SignedBin) (y : SignedBin) (z : SignedBin), (x + y < x + z -> y < z)%b_signed
  := SignedBin.addition.order.strict.cancellation.

Definition types_number_binary_all_delivers_signed_bin_addition_order_monotonicity
  : forall (x : SignedBin) (y : SignedBin) (z : SignedBin), (y <= z -> x + y <= x + z)%b_signed
  := SignedBin.addition.order.monotonicity.

Definition types_number_binary_all_delivers_signed_bin_addition_order_mixed_monotonicity
  : forall (a : SignedBin) (b : SignedBin) (c : SignedBin) (d : SignedBin), (a <= c -> b < d -> a + b < c + d)%b_signed
  := SignedBin.addition.order.mixed.monotonicity.

Definition types_number_binary_all_delivers_signed_bin_addition_order_accumulation
  : forall (a : SignedBin) (b : SignedBin) (c : SignedBin) (d : SignedBin), (a <= c -> b <= d -> a + b <= c + d)%b_signed
  := SignedBin.addition.order.accumulation.

Definition types_number_binary_all_delivers_signed_bin_order_sign_negativity
  : forall (p : Nat.Fast), (SignedBin.Negative p < 0)%b_signed
  := SignedBin.order.sign.negativity.

Definition types_number_binary_all_delivers_signed_bin_order_sign_positivity
  : forall (p : Nat.Fast), (0 < SignedBin.Positive p)%b_signed
  := SignedBin.order.sign.positivity.

Definition types_number_binary_all_delivers_signed_bin_order_negation_strict_reversal
  : forall (x : SignedBin) (y : SignedBin), (x < y <-> - y < - x)%b_signed
  := SignedBin.order.negation.strict.reversal.

Definition types_number_binary_all_delivers_signed_bin_order_negation_reversal
  : forall (x : SignedBin) (y : SignedBin), (x <= y -> - y <= - x)%b_signed
  := SignedBin.order.negation.reversal.

Definition types_number_binary_all_delivers_signed_bin_order_subtraction_left_monotonicity
  : forall (x : SignedBin) (y : SignedBin) (z : SignedBin), (y < z -> y - x < z - x)%b_signed
  := SignedBin.order.subtraction.left.monotonicity.

Definition types_number_binary_all_delivers_signed_bin_order_subtraction_right_antitonicity
  : forall (x : SignedBin) (y : SignedBin) (z : SignedBin), (y < z -> x - z < x - y)%b_signed
  := SignedBin.order.subtraction.right.antitonicity.

Definition types_number_binary_all_delivers_signed_bin_order_subtraction_positivity
  : forall (x : SignedBin) (y : SignedBin), (x < y <-> 0 < y - x)%b_signed
  := SignedBin.order.subtraction.positivity.

Definition types_number_binary_all_delivers_signed_bin_order_increment_extensivity
  : forall (x : SignedBin), (x < x + 1)%b_signed
  := SignedBin.order.increment.extensivity.

Definition types_number_binary_all_delivers_signed_bin_order_increment_specification
  : forall (x : SignedBin) (y : SignedBin), (x < y <-> x + 1 <= y)%b_signed
  := SignedBin.order.increment.specification.

Definition types_number_binary_all_delivers_signed_bin_order_increment_adjacency
  : forall (x : SignedBin) (y : SignedBin), (~ (x < y /\ y < x + 1))%b_signed
  := SignedBin.order.increment.adjacency.

Definition types_number_binary_all_delivers_signed_bin_order_decrement_extensivity
  : forall (x : SignedBin), (x - 1 < x)%b_signed
  := SignedBin.order.decrement.extensivity.

Definition types_number_binary_all_delivers_signed_bin_order_discreteness
  : forall (x : SignedBin) (y : SignedBin), (x < y + 1 <-> x <= y)%b_signed
  := SignedBin.order.discreteness.

Definition types_number_binary_all_delivers_signed_bin_order_embedding_preservation
  : forall (m : Nat0.Fast) (n : Nat0.Fast),
      (m < n)%nat0_fast <-> (SignedBin.convert.from.b0 m < SignedBin.convert.from.b0 n)%b_signed
  := SignedBin.order.embedding.preservation.

Definition types_number_binary_all_delivers_signed_bin_order_embedding_nonnegativity
  : forall (n : Nat0.Fast), (0 <= SignedBin.convert.from.b0 n)%b_signed
  := SignedBin.order.embedding.nonnegativity.

Definition types_number_binary_all_delivers_signed_bin_multiplication_left_negation
  : forall (x : SignedBin) (y : SignedBin), (- x * y = - (x * y))%b_signed
  := SignedBin.multiplication.left.negation.

Definition types_number_binary_all_delivers_signed_bin_multiplication_left_order_strict_monotonicity
  : forall (k : SignedBin) (x : SignedBin) (y : SignedBin), (0 < k -> x < y -> k * x < k * y)%b_signed
  := SignedBin.multiplication.left.order.strict.monotonicity.

Definition types_number_binary_all_delivers_signed_bin_multiplication_left_order_strict_reversal
  : forall (k : SignedBin) (x : SignedBin) (y : SignedBin), (k < 0 -> x < y -> k * y < k * x)%b_signed
  := SignedBin.multiplication.left.order.strict.reversal.

Definition types_number_binary_all_delivers_signed_bin_multiplication_left_order_monotonicity
  : forall (k : SignedBin) (x : SignedBin) (y : SignedBin), (0 <= k -> x <= y -> k * x <= k * y)%b_signed
  := SignedBin.multiplication.left.order.monotonicity.

Definition types_number_binary_all_delivers_signed_bin_multiplication_sign_positivity
  : forall (x : SignedBin) (y : SignedBin), (0 < x -> 0 < y -> 0 < x * y)%b_signed
  := SignedBin.multiplication.sign.positivity.

Definition types_number_binary_all_delivers_signed_bin_multiplication_sign_negation_positivity
  : forall (x : SignedBin) (y : SignedBin), (x < 0 -> y < 0 -> 0 < x * y)%b_signed
  := SignedBin.multiplication.sign.negation.positivity.

Definition types_number_binary_all_delivers_signed_bin_multiplication_sign_left_negativity
  : forall (x : SignedBin) (y : SignedBin), (x < 0 -> 0 < y -> x * y < 0)%b_signed
  := SignedBin.multiplication.sign.left.negativity.

Definition types_number_binary_all_delivers_signed_bin_multiplication_sign_right_negativity
  : forall (x : SignedBin) (y : SignedBin), (0 < x -> y < 0 -> x * y < 0)%b_signed
  := SignedBin.multiplication.sign.right.negativity.

Definition types_number_binary_all_delivers_signed_bin_comparison_translation
  : forall (z : SignedBin) (x : SignedBin) (y : SignedBin), SignedBin.compare (z + x)%b_signed (z + y)%b_signed = SignedBin.compare x y
  := SignedBin.comparison.translation.

Definition types_number_binary_all_delivers_signed_bin_comparison_negation
  : forall (x : SignedBin) (y : SignedBin), SignedBin.compare (- x)%b_signed (- y)%b_signed = SignedBin.compare y x
  := SignedBin.comparison.negation.

Definition types_number_binary_all_delivers_signed_bin_minimum_left_distributivity_addition
  : forall (z : SignedBin) (x : SignedBin) (y : SignedBin),
      (z + SignedBin.min x y)%b_signed = SignedBin.min (z + x)%b_signed (z + y)%b_signed
  := SignedBin.minimum.left.distributivity.addition.

Definition types_number_binary_all_delivers_signed_bin_maximum_left_distributivity_addition
  : forall (z : SignedBin) (x : SignedBin) (y : SignedBin),
      (z + SignedBin.max x y)%b_signed = SignedBin.max (z + x)%b_signed (z + y)%b_signed
  := SignedBin.maximum.left.distributivity.addition.

Definition types_number_binary_all_delivers_signed_bin_minimum_duality
  : forall (x : SignedBin) (y : SignedBin), (- SignedBin.min x y)%b_signed = SignedBin.max (- x)%b_signed (- y)%b_signed
  := SignedBin.minimum.duality.

Definition types_number_binary_all_delivers_bin0_dec_section
  : forall (n : Nat0.Fast), Nat0.Fast.convert.from.dec 0%nat0_fast (Nat0.Fast.convert.into.dec n) = n
  := Nat0.Fast.dec.section.

Definition types_number_binary_all_delivers_bin_dec_leading_positivity
  : forall (b : Nat.Fast),
      match Nat.Fast.convert.into.dec b with
      | Literal.DEC.Unsigned.End    => Falsum
      | Literal.DEC.Unsigned.Zero _ => Falsum
      | _                             => Verum
      end
  := Nat.Fast.dec.leading.positivity.

Definition types_number_binary_all_computes_bin0_dec_section
  : Nat0.Fast.convert.from.dec 0%nat0_fast (Nat0.Fast.convert.into.dec 1111101000%nat0_fast) = 1111101000%nat0_fast
  := Identity.reflexivity _.
