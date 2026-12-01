(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Data.Machine.All.

Definition data_machine_all_delivers_bit
  : Bit
  := 1.

Definition data_machine_all_delivers_bit_notation
  : forall (b1 : Bit) (b2 : Bit), (b1 &. b2)%bit = (b2 &. b1)%bit
  := Bit.conjunction.commutativity.

Definition data_machine_all_binds_bit_scope
  : forall (b : Bit), Bit.flip (~. b) = b
  := Bit.flipping.involution.

Definition data_machine_all_delivers_bit_conjunction_idempotence
  : forall (b : Bit), (b &. b)%bit = b
  := Bit.conjunction.idempotence.

Definition data_machine_all_delivers_bit_disjunction_idempotence
  : forall (b : Bit), (b |. b)%bit = b
  := Bit.disjunction.idempotence.

Definition data_machine_all_delivers_bit_distinctness
  : ~ (0%bit = 1%bit) /\ ~ (1%bit = 0%bit)
  := Bit.distinctness.

Definition data_machine_all_delivers_bit_conversion_retraction
  : forall (b : Bool), Bit.convert.into.bool (Bit.convert.from.bool b) = b
  := Bit.conversion.retraction.

Definition data_machine_all_delivers_bit_conversion_section
  : forall (b : Bit), Bit.convert.from.bool (Bit.convert.into.bool b) = b
  := Bit.conversion.section.

Definition data_machine_all_computes_bit_xor
  : (1 ^. 1)%bit = 0%bit
  := Identity.reflexivity 0%bit.

Definition data_machine_all_delivers_byte
  : Byte
  := Byte.Zero.

Definition data_machine_all_delivers_byte_notation
  : forall (x : Byte) (y : Byte), (x &. y)%byte = (y &. x)%byte
  := Byte.conjunction.commutativity.

Definition data_machine_all_binds_byte_scope
  : forall (x : Byte), Byte.flip (~. x) = x
  := Byte.flipping.involution.

Definition data_machine_all_delivers_byte_conjunction_idempotence
  : forall (x : Byte), (x &. x)%byte = x
  := Byte.conjunction.idempotence.

Definition data_machine_all_delivers_byte_disjunction_idempotence
  : forall (x : Byte), (x |. x)%byte = x
  := Byte.disjunction.idempotence.

Definition data_machine_all_delivers_byte_rotation_inverse
  : forall (x : Byte) (k : Nat0), Byte.rotate_right (Byte.rotate_left x k) k = x
  := Byte.rotation.left.inverse.

Definition data_machine_all_computes_byte_shift_right
  : Byte.shift_right (Byte.flip Byte.Zero) 3%n0
      = Byte.introduction
          0 0 0 1 1 1 1 1
  := Identity.reflexivity _.

Definition data_machine_all_computes_byte_rotate_left
  : Byte.rotate_left
      (Byte.introduction
        1 0 0 0 0 0 0 1)
      1%n0
      = Byte.introduction
          0 0 0 0 0 0 1 1
  := Identity.reflexivity _.

Definition data_machine_all_delivers_bit_carry
  : forall (carry : Bit) (a : Bit) (b : Bit),
      (Bit.convert.into.nat0 carry + Bit.convert.into.nat0 a + Bit.convert.into.nat0 b
        = 2 * Bit.convert.into.nat0 (pi_1 (Bit.add_with_carry carry a b))%prod
          + Bit.convert.into.nat0 (pi_2 (Bit.add_with_carry carry a b))%prod)%n0
  := Bit.conversion.carry.

Definition data_machine_all_delivers_bit_binary_carry
  : forall (carry : Bit) (a : Bit) (b : Bit),
      (Bit.convert.into.b0 carry + Bit.convert.into.b0 a + Bit.convert.into.b0 b
        = 10 * Bit.convert.into.b0 (pi_1 (Bit.add_with_carry carry a b))%prod
          + Bit.convert.into.b0 (pi_2 (Bit.add_with_carry carry a b))%prod)%b0
  := Bit.conversion.binary.carry.

Definition data_machine_all_delivers_u8
  : U8
  := U8.One.

Definition data_machine_all_computes_u8_modulus
  : U8.modulus = 100000000%b
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u8_carry
  : forall (carry : Bit) (x : U8) (y : U8),
      (Bit.convert.into.b0 carry + x + y
        = U8.modulus * Bit.convert.into.b0 (pi_1 (U8.add_with_carry carry x y))%prod
          + (pi_2 (U8.add_with_carry carry x y))%prod)%b0
  := U8.conversion.carry.

Definition data_machine_all_delivers_u8_addition
  : forall (x : U8) (y : U8),
      (U8.convert.into.b0 (x + y)%u8 = (x + y) %. U8.modulus)%b0
  := U8.conversion.addition.

Definition data_machine_all_delivers_u8_multiplication
  : forall (x : U8) (y : U8),
      (U8.convert.into.b0 (x * y)%u8 = (x * y) %. U8.modulus)%b0
  := U8.conversion.multiplication.

Definition data_machine_all_delivers_u8_negation
  : forall (x : U8),
      (((- x)%u8 + x) %. U8.modulus = 0)%b0
  := U8.conversion.negation.

Definition data_machine_all_delivers_u8_left_shift
  : forall (x : U8) (k : Nat0),
      (U8.convert.into.b0 (U8.shift_left x k)
        = Bin0.shift_left x k %. U8.modulus)%b0
  := U8.conversion.left.shift.

Definition data_machine_all_delivers_u8_right_shift
  : forall (x : U8) (k : Nat0),
      U8.convert.into.b0 (U8.shift_right x k) = Bin0.shift_right x k
  := U8.conversion.right.shift.

Definition data_machine_all_delivers_u8_section
  : forall (x : U8), U8.convert.from.b0 (U8.convert.into.b0 x) = x
  := U8.conversion.section.

Definition data_machine_all_computes_u8_value
  : U8.convert.into.b0 200%u8 = 11001000%b0
  := Identity.reflexivity _.

Definition data_machine_all_computes_u8_convert_into_b_signed
  : U8.convert.into.b_signed 200%u8 = 11001000%b_signed
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u8_distributivity
  : forall (x : U8) (y : U8) (z : U8),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%u8
  := U8.multiplication.distributivity.over.addition.

Definition data_machine_all_computes_u8_reduction
  : U8.convert.into.nat0 (U8.convert.from.nat0 300%n0) = 44%n0
  := Identity.reflexivity _.

Definition data_machine_all_computes_u8_multiplication
  : U8.convert.into.nat0 (20 * 13)%u8 = 4%n0
  := Identity.reflexivity _.

Definition data_machine_all_computes_u8_negation
  : (- U8.One = 255)%u8
  := Identity.reflexivity _.

Definition data_machine_all_computes_u8_carry_out
  : (pi_1 (U8.add_with_carry 0 255 1))%prod = 1%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_u8_comparison
  : U8.compare 0 1 = Comparison.Lt
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u8_division
  : forall (x : U8) (y : U8) (d : Bin),
      U8.convert.into.b0 y = Bin0.Positive d
      -> Option.map U8.convert.into.b0 (x /. y)%u8 = Some (x /. d)%b0
  := U8.conversion.division.

Definition data_machine_all_delivers_u8_modulo
  : forall (x : U8) (y : U8) (d : Bin),
      U8.convert.into.b0 y = Bin0.Positive d
      -> Option.map U8.convert.into.b0 (x %. y)%u8 = Some (x %. d)%b0
  := U8.conversion.modulo.

Definition data_machine_all_delivers_u8_signed_bin_section
  : forall (x : U8), U8.convert.from.b_signed (U8.convert.into.b_signed x) = x
  := U8.conversion.signed_bin.section.

Definition data_machine_all_computes_u8_division
  : (200 /. 7)%u8 = Some 28%u8
  := Identity.reflexivity _.

Definition data_machine_all_computes_u8_modulo
  : (200 %. 7)%u8 = Some 4%u8
  := Identity.reflexivity _.

Definition data_machine_all_computes_u8_division_by_zero
  : (200 /. 0)%u8 = None
  := Identity.reflexivity _.

Definition data_machine_all_computes_u8_convert_from_b_signed
  : U8.convert.from.b_signed (-1)%b_signed = 255%u8
  := Identity.reflexivity _.

Definition data_machine_all_reads_bit_literal
  : Bit.xor 1 1 = 0%bit
  := Identity.reflexivity _.

Fail Definition data_machine_all_refuses_bit_literal_two
  : Bit
  := 2%bit.

Definition data_machine_all_reads_byte_literal
  : 0xFF%byte = Byte.flip Byte.Zero
  := Identity.reflexivity _.

Definition data_machine_all_reads_byte_literal_zero
  : 0x0%byte = Byte.Zero
  := Identity.reflexivity _.

Definition data_machine_all_reads_byte_literal_leading_zeros
  : 0x00F0%byte = Byte.shift_left 0x0F 4%n0
  := Identity.reflexivity _.

Fail Definition data_machine_all_refuses_byte_literal_decimal
  : Byte
  := 200%byte.

Fail Definition data_machine_all_refuses_byte_literal_large
  : Byte
  := 0x1FF%byte.

Definition data_machine_all_reads_u8_literal
  : U8.convert.into.nat0 200%u8 = 200%n0
  := Identity.reflexivity _.

Definition data_machine_all_reads_u8_literal_hexadecimal
  : 0xFF%u8 = U8.introduction (Byte.flip Byte.Zero)
  := Identity.reflexivity _.

Definition data_machine_all_reads_u8_literal_arithmetic
  : (100 + 200 = 44)%u8
  := Identity.reflexivity _.

Fail Definition data_machine_all_refuses_u8_literal_large
  : U8
  := 256%u8.

Fail Definition data_machine_all_refuses_u8_literal_long
  : U8
  := 99999999999999999999%u8.

Definition data_machine_all_delivers_u8_byte_retraction
  : forall (b : Byte), U8.convert.into.byte (U8.convert.from.byte b) = b
  := U8.conversion.byte.retraction.

Definition data_machine_all_delivers_u8_byte_section
  : forall (x : U8), U8.convert.from.byte (U8.convert.into.byte x) = x
  := U8.conversion.byte.section.

Theorem data_machine_all_delivers_coercion_u8_to_bin0
  : forall (x : U8),
      Bin0.add x x = Bin0.add (U8.convert.into.b0 x) (U8.convert.into.b0 x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_u8_to_nat0
  : forall (x : U8), Nat0.add x x = Nat0.add (U8.convert.into.nat0 x) (U8.convert.into.nat0 x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_u8_to_integer
  : forall (x : U8),
      Integer.negate x = Integer.negate (Integer.convert.from.nat0 (U8.convert.into.nat0 x)).
Proof.
  intro x.
  quod idem est.
Qed.

Definition data_machine_all_delivers_i8
  : I8
  := I8.One.

Definition data_machine_all_computes_i8_modulus
  : I8.modulus = 100000000%b
  := Identity.reflexivity _.

Definition data_machine_all_delivers_i8_addition
  : forall (x : I8) (y : I8),
      (pi_1 (I8.add_with_overflow x y))%prod = 0%bit ->
      I8.convert.into.b_signed (x + y)%i8 = (x + y)%b_signed
  := I8.conversion.addition.

Definition data_machine_all_delivers_i8_section
  : forall (x : I8), I8.convert.from.b_signed (I8.convert.into.b_signed x) = x
  := I8.conversion.section.

Definition data_machine_all_delivers_i8_reinterpretation_section
  : forall (x : I8), I8.convert.from.b0 (I8.unsigned_value x) = x
  := I8.reinterpretation.section.

Definition data_machine_all_computes_i8_value
  : I8.convert.into.b_signed (-128)%i8 = (-10000000)%b_signed
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_convert_from_b_signed
  : I8.convert.from.b_signed 11001000%b_signed = (-56)%i8
  := Identity.reflexivity _.

Definition data_machine_all_delivers_i8_division_positive
  : forall (x : I8) (y : I8) (d : Bin),
      I8.convert.into.b_signed y = SignedBin.Positive d -> Option.map I8.convert.into.b_signed (x /. y)%i8 = Some (x /. d)%b_signed
  := I8.conversion.division.positive.

Definition data_machine_all_delivers_i8_division_negative
  : forall (x : I8) (y : I8) (d : Bin),
      I8.convert.into.b_signed y = SignedBin.Negative d
      -> ~ (I8.convert.into.b_signed x = (-10000000)%b_signed /\ d = Bin.One)
      -> Option.map I8.convert.into.b_signed (x /. y)%i8 = Some (SignedBin.negate (x /. d)%b_signed)
  := I8.conversion.division.negative.

Definition data_machine_all_delivers_i8_retraction_nonnegative
  : forall (n : Bin0),
      (n < 10000000)%b0
      -> I8.convert.into.b_signed (I8.convert.from.b_signed (SignedBin.convert.from.b0 n)) = SignedBin.convert.from.b0 n
  := I8.conversion.retraction.nonnegative.

Definition data_machine_all_delivers_i8_retraction_negative
  : forall (p : Bin),
      (p <= 10000000)%b0
      -> I8.convert.into.b_signed (I8.convert.from.b_signed (SignedBin.Negative p)) = SignedBin.Negative p
  := I8.conversion.retraction.negative.

Definition data_machine_all_computes_i8_division
  : ((-7) /. 2)%i8 = Some (-3)%i8
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_division_by_negative
  : (7 /. (-2))%i8 = Some (-3)%i8
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_division_overflow
  : ((-128) /. (-1))%i8 = Some (-128)%i8
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_division_by_zero
  : (100 /. 0)%i8 = None
  := Identity.reflexivity _.

Definition data_machine_all_delivers_i8_distributivity
  : forall (x : I8) (y : I8) (z : I8),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%i8
  := I8.multiplication.distributivity.over.addition.

Definition data_machine_all_reads_i8_literal_bounds
  : I8.convert.into.integer (-128)%i8 = (-128)%z /\ I8.convert.into.integer 127%i8 = 127%z
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_computes_i8_wrap
  : (127 + 1 = -128)%i8
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_overflow
  : (pi_1 (I8.add_with_overflow 127 1))%prod = 1%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_no_overflow
  : (pi_1 (I8.add_with_overflow 100 (-50)))%prod = 0%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_minimum
  : I8.Min = (-128)%i8
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_maximum
  : I8.Max = 127%i8
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_addition_clear
  : I8.add_with_overflow 100 27 = (0%bit, 127%i8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_addition_past_maximum
  : I8.add_with_overflow 127 1 = (1%bit, (-128)%i8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_addition_past_minimum
  : I8.add_with_overflow (-128) (-1) = (1%bit, 127%i8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_negation_minimum
  : (- (-128) = -128)%i8
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_subtraction_past_maximum
  : I8.sub_with_overflow (-128) 1 = (1%bit, 127%i8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_subtraction_past_minimum
  : I8.sub_with_overflow 0 (-128) = (1%bit, (-128)%i8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_subtraction_clear
  : I8.sub_with_overflow 100 27 = (0%bit, 73%i8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_delivers_i8_negation_minimum
  : (- I8.Min = I8.Min)%i8
  := I8.negation.minimum.

Definition data_machine_all_delivers_i8_wrapping_negation
  : forall (a : SignedBin), I8.convert.from.b_signed (SignedBin.negate a) = (- I8.convert.from.b_signed a)%i8
  := I8.wrapping.negation.

Definition data_machine_all_delivers_i8_wrapping_summation
  : forall (x : I8) (y : I8), (x + y)%i8 = I8.convert.from.b_signed (I8.convert.into.b_signed x + I8.convert.into.b_signed y)%b_signed
  := I8.wrapping.summation.

Definition data_machine_all_delivers_i8_wrapping_difference
  : forall (x : I8) (y : I8), (x - y)%i8 = I8.convert.from.b_signed (I8.convert.into.b_signed x - I8.convert.into.b_signed y)%b_signed
  := I8.wrapping.difference.

Definition data_machine_all_delivers_i8_wrapping_upper
  : forall (s : SignedBin),
      (1111111 < s /\ s < 110000000)%b_signed -> I8.convert.into.b_signed (I8.convert.from.b_signed s) = (s - 100000000)%b_signed
  := I8.wrapping.upper.

Definition data_machine_all_delivers_i8_wrapping_lower
  : forall (s : SignedBin),
      (s < (-10000000) /\ (-110000000) < s)%b_signed -> I8.convert.into.b_signed (I8.convert.from.b_signed s) = (s + 100000000)%b_signed
  := I8.wrapping.lower.

Definition data_machine_all_delivers_i8_negation_exactness
  : forall (x : I8), ~ (x = I8.Min) -> I8.convert.into.b_signed (- x)%i8 = SignedBin.negate (I8.convert.into.b_signed x)
  := I8.negation.exactness.

Definition data_machine_all_delivers_i8_increment_exactness
  : forall (x : I8), ~ (x = I8.Max) -> I8.convert.into.b_signed (x + I8.One)%i8 = (I8.convert.into.b_signed x + 1)%b_signed
  := I8.increment.exactness.

Definition data_machine_all_delivers_i8_decrement_exactness
  : forall (x : I8), ~ (x = I8.Min) -> I8.convert.into.b_signed (x - I8.One)%i8 = (I8.convert.into.b_signed x - 1)%b_signed
  := I8.decrement.exactness.

Definition data_machine_all_delivers_i8_overflow_addition_wrap
  : forall (x : I8) (y : I8),
      (pi_1 (I8.add_with_overflow x y))%prod = 1%bit
      -> I8.convert.into.b_signed (x + y)%i8 = (I8.convert.into.b_signed x + I8.convert.into.b_signed y - 100000000)%b_signed
        \/ I8.convert.into.b_signed (x + y)%i8 = (I8.convert.into.b_signed x + I8.convert.into.b_signed y + 100000000)%b_signed
  := I8.overflow.addition.wrap.

Definition data_machine_all_delivers_i8_overflow_addition_monotonicity
  : forall (x : I8) (y : I8) (z : I8),
      (pi_1 (I8.add_with_overflow x y))%prod = 0%bit
      -> (pi_1 (I8.add_with_overflow x z))%prod = 0%bit
      -> (y < z -> x + y < x + z)%i8
  := I8.overflow.addition.monotonicity.

Definition data_machine_all_delivers_i8_overflow_subtraction_specification
  : forall (x : I8) (y : I8),
      (pi_1 (I8.sub_with_overflow x y))%prod = 0%bit
      <-> ((-10000000) <= (I8.convert.into.b_signed x - I8.convert.into.b_signed y)
          /\ (I8.convert.into.b_signed x - I8.convert.into.b_signed y) <= 1111111)%b_signed
  := I8.overflow.subtraction.specification.

Definition data_machine_all_delivers_i8_overflow_subtraction_exactness
  : forall (x : I8) (y : I8),
      (pi_1 (I8.sub_with_overflow x y))%prod = 0%bit
      -> I8.convert.into.b_signed (x - y)%i8 = (I8.convert.into.b_signed x - I8.convert.into.b_signed y)%b_signed
  := I8.overflow.subtraction.exactness.

Definition data_machine_all_delivers_i8_overflow_subtraction_left_monotonicity
  : forall (x : I8) (y : I8) (z : I8),
      (pi_1 (I8.sub_with_overflow y x))%prod = 0%bit
      -> (pi_1 (I8.sub_with_overflow z x))%prod = 0%bit
      -> (y < z -> y - x < z - x)%i8
  := I8.overflow.subtraction.left.monotonicity.

Definition data_machine_all_delivers_i8_overflow_subtraction_right_antitonicity
  : forall (x : I8) (y : I8) (z : I8),
      (pi_1 (I8.sub_with_overflow x z))%prod = 0%bit
      -> (pi_1 (I8.sub_with_overflow x y))%prod = 0%bit
      -> (y < z -> x - z < x - y)%i8
  := I8.overflow.subtraction.right.antitonicity.

Definition data_machine_all_delivers_i8_negation_reversal
  : forall (x : I8) (y : I8),
      ~ (x = I8.Min) -> ~ (y = I8.Min) -> ((x < y <-> - y < - x)%i8)
  := I8.negation.reversal.

Definition data_machine_all_delivers_i8_increment_extensivity
  : forall (x : I8), ~ (x = I8.Max) -> (x < x + I8.One)%i8
  := I8.increment.extensivity.

Definition data_machine_all_delivers_i8_increment_specification
  : forall (x : I8) (y : I8), (x < y -> x + I8.One <= y)%i8
  := I8.increment.specification.

Definition data_machine_all_delivers_i8_increment_sufficiency
  : forall (x : I8) (y : I8), ~ (x = I8.Max) -> (x + I8.One <= y -> x < y)%i8
  := I8.increment.sufficiency.

Definition data_machine_all_delivers_i8_decrement_extensivity
  : forall (x : I8), ~ (x = I8.Min) -> (x - I8.One < x)%i8
  := I8.decrement.extensivity.

Definition data_machine_all_computes_i64_addition_past_maximum
  : I64.add_with_overflow 9223372036854775807 1
    = (1%bit, (-9223372036854775808)%i64)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_i64_addition_to_maximum
  : I64.add_with_overflow 9223372036854775806 1 = (0%bit, 9223372036854775807%i64)%prod
  := Identity.reflexivity _.

Definition data_machine_all_delivers_i16_bound_lower
  : forall (x : I16), (I16.Min <= x)%i16
  := I16.bound.lower.

Definition data_machine_all_delivers_i16_overflow_subtraction_exactness
  : forall (x : I16) (y : I16),
      (pi_1 (I16.sub_with_overflow x y))%prod = 0%bit
      -> I16.convert.into.b_signed (x - y)%i16 = (I16.convert.into.b_signed x - I16.convert.into.b_signed y)%b_signed
  := I16.overflow.subtraction.exactness.

Definition data_machine_all_delivers_i16_increment_specification
  : forall (x : I16) (y : I16), (x < y -> x + I16.One <= y)%i16
  := I16.increment.specification.

Definition data_machine_all_delivers_i32_bound_upper
  : forall (x : I32), (x <= I32.Max)%i32
  := I32.bound.upper.

Definition data_machine_all_delivers_i32_overflow_addition_monotonicity
  : forall (x : I32) (y : I32) (z : I32),
      (pi_1 (I32.add_with_overflow x y))%prod = 0%bit
      -> (pi_1 (I32.add_with_overflow x z))%prod = 0%bit
      -> (y < z -> x + y < x + z)%i32
  := I32.overflow.addition.monotonicity.

Definition data_machine_all_delivers_i32_negation_minimum
  : (- I32.Min = I32.Min)%i32
  := I32.negation.minimum.

Definition data_machine_all_delivers_i64_overflow_addition_specification
  : forall (x : I64) (y : I64),
      (pi_1 (I64.add_with_overflow x y))%prod = 0%bit
      <-> ((-1000000000000000000000000000000000000000000000000000000000000000)
            <= (I64.convert.into.b_signed x + I64.convert.into.b_signed y)
          /\ (I64.convert.into.b_signed x + I64.convert.into.b_signed y)
                <= 111111111111111111111111111111111111111111111111111111111111111)%b_signed
  := I64.overflow.addition.specification.

Definition data_machine_all_delivers_i64_negation_exactness
  : forall (x : I64), ~ (x = I64.Min) -> I64.convert.into.b_signed (- x)%i64 = SignedBin.negate (I64.convert.into.b_signed x)
  := I64.negation.exactness.

Definition data_machine_all_computes_u8_maximum
  : U8.Max = 255%u8
  := Identity.reflexivity _.

Definition data_machine_all_computes_u8_addition_past_maximum
  : U8.add_with_carry 0 200 100 = (1%bit, 44%u8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_u8_subtraction_below_zero
  : U8.sub_with_borrow 0 3 5 = (1%bit, 254%u8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u8_bound_range
  : forall (x : U8),
      (U8.convert.into.b0 x <= U8.convert.into.b0 U8.Max)%b0
  := U8.bound.range.

Definition data_machine_all_delivers_u8_bound_lower
  : forall (x : U8), (U8.Zero <= x)%u8
  := U8.bound.lower.

Definition data_machine_all_delivers_u8_bound_upper
  : forall (x : U8), (x <= U8.Max)%u8
  := U8.bound.upper.

Definition data_machine_all_delivers_u8_overflow_addition_specification
  : forall (x : U8) (y : U8),
      (pi_1 (U8.add_with_carry 0 x y))%prod = 0%bit
      <-> (U8.convert.into.b0 x + U8.convert.into.b0 y
          < Bin0.Positive U8.modulus)%b0
  := U8.overflow.addition.specification.

Definition data_machine_all_delivers_u8_overflow_addition_exactness
  : forall (x : U8) (y : U8),
      (pi_1 (U8.add_with_carry 0 x y))%prod = 0%bit
      -> (U8.convert.into.b0 (x + y)%u8
          = U8.convert.into.b0 x + U8.convert.into.b0 y)%b0
  := U8.overflow.addition.exactness.

Definition data_machine_all_delivers_u8_overflow_addition_monotonicity
  : forall (x : U8) (y : U8) (z : U8),
      (pi_1 (U8.add_with_carry 0 x y))%prod = 0%bit
      -> (pi_1 (U8.add_with_carry 0 x z))%prod = 0%bit
      -> (y < z -> x + y < x + z)%u8
  := U8.overflow.addition.monotonicity.

Definition data_machine_all_delivers_u8_overflow_subtraction_specification
  : forall (x : U8) (y : U8),
      (pi_1 (U8.sub_with_borrow 0 x y))%prod = 0%bit <-> (y <= x)%u8
  := U8.overflow.subtraction.specification.

Definition data_machine_all_delivers_u8_overflow_subtraction_exactness
  : forall (x : U8) (y : U8),
      (pi_1 (U8.sub_with_borrow 0 x y))%prod = 0%bit
      -> (U8.convert.into.b0 y + U8.convert.into.b0 (x - y)%u8
          = U8.convert.into.b0 x)%b0
  := U8.overflow.subtraction.exactness.

Definition data_machine_all_delivers_u8_increment_exactness
  : forall (x : U8),
      ~ (x = U8.Max)
      -> (U8.convert.into.b0 (x + U8.One)%u8 = U8.convert.into.b0 x + 1)%b0
  := U8.increment.exactness.

Definition data_machine_all_delivers_u8_increment_extensivity
  : forall (x : U8), ~ (x = U8.Max) -> (x < x + U8.One)%u8
  := U8.increment.extensivity.

Definition data_machine_all_delivers_u8_increment_specification
  : forall (x : U8) (y : U8), (x < y -> x + U8.One <= y)%u8
  := U8.increment.specification.

Definition data_machine_all_delivers_u8_increment_sufficiency
  : forall (x : U8) (y : U8), ~ (x = U8.Max) -> (x + U8.One <= y -> x < y)%u8
  := U8.increment.sufficiency.

Definition data_machine_all_delivers_u8_decrement_exactness
  : forall (x : U8),
      ~ (x = U8.Zero)
      -> (U8.convert.into.b0 (x - U8.One)%u8 + 1 = U8.convert.into.b0 x)%b0
  := U8.decrement.exactness.

Definition data_machine_all_delivers_u8_decrement_extensivity
  : forall (x : U8), ~ (x = U8.Zero) -> (x - U8.One < x)%u8
  := U8.decrement.extensivity.

Theorem data_machine_all_delivers_u8_increment_exactness_rewriting
  : forall (x : U8),
      ~ (x = U8.Max)
      -> (U8.convert.into.b0 (x + U8.One)%u8 + 0
          = U8.convert.into.b0 x + 1 + 0)%b0.
Proof.
  intros x h.
  leibniz (U8.increment.exactness &x &h) in |- *.
  quod idem est.
Qed.

Definition data_machine_all_computes_u16_maximum
  : U16.Max = 65535%u16
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u16_overflow_subtraction_specification
  : forall (x : U16) (y : U16),
      (pi_1 (U16.sub_with_borrow 0 x y))%prod = 0%bit <-> (y <= x)%u16
  := U16.overflow.subtraction.specification.

Definition data_machine_all_delivers_u16_increment_specification
  : forall (x : U16) (y : U16), (x < y -> x + U16.One <= y)%u16
  := U16.increment.specification.

Definition data_machine_all_computes_u32_maximum
  : U32.Max = 4294967295%u32
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u32_bound_upper
  : forall (x : U32), (x <= U32.Max)%u32
  := U32.bound.upper.

Definition data_machine_all_delivers_u32_overflow_addition_monotonicity
  : forall (x : U32) (y : U32) (z : U32),
      (pi_1 (U32.add_with_carry 0 x y))%prod = 0%bit
      -> (pi_1 (U32.add_with_carry 0 x z))%prod = 0%bit
      -> (y < z -> x + y < x + z)%u32
  := U32.overflow.addition.monotonicity.

Definition data_machine_all_computes_u64_maximum
  : U64.Max = 18446744073709551615%u64
  := Identity.reflexivity _.

Definition data_machine_all_computes_u64_addition_past_maximum
  : U64.add_with_carry 0 18446744073709551615 1 = (1%bit, 0%u64)%prod
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u64_overflow_addition_specification
  : forall (x : U64) (y : U64),
      (pi_1 (U64.add_with_carry 0 x y))%prod = 0%bit
      <-> (U64.convert.into.b0 x + U64.convert.into.b0 y
          < Bin0.Positive U64.modulus)%b0
  := U64.overflow.addition.specification.

Definition data_machine_all_delivers_u64_decrement_exactness
  : forall (x : U64),
      ~ (x = U64.Zero)
      -> (U64.convert.into.b0 (x - U64.One)%u64 + 1
          = U64.convert.into.b0 x)%b0
  := U64.decrement.exactness.

Definition data_machine_all_computes_u8_multiplication_past_maximum
  : U8.mul_with_overflow 16 16 = (1%bit, 0%u8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_u8_multiplication_to_maximum
  : U8.mul_with_overflow 15 17 = (0%bit, 255%u8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u8_overflow_multiplication_specification
  : forall (x : U8) (y : U8),
      (pi_1 (U8.mul_with_overflow x y))%prod = 0%bit
      <-> (U8.convert.into.b0 x * U8.convert.into.b0 y
          < Bin0.Positive U8.modulus)%b0
  := U8.overflow.multiplication.specification.

Definition data_machine_all_delivers_u8_overflow_multiplication_exactness
  : forall (x : U8) (y : U8),
      (pi_1 (U8.mul_with_overflow x y))%prod = 0%bit
      -> (U8.convert.into.b0 (x * y)%u8
          = U8.convert.into.b0 x * U8.convert.into.b0 y)%b0
  := U8.overflow.multiplication.exactness.

Definition data_machine_all_delivers_u8_overflow_multiplication_monotonicity
  : forall (x : U8) (y : U8) (z : U8),
      (pi_1 (U8.mul_with_overflow x y))%prod = 0%bit
      -> (pi_1 (U8.mul_with_overflow x z))%prod = 0%bit
      -> (U8.Zero < x -> y < z -> x * y < x * z)%u8
  := U8.overflow.multiplication.monotonicity.

Definition data_machine_all_delivers_u64_overflow_multiplication_exactness
  : forall (x : U64) (y : U64),
      (pi_1 (U64.mul_with_overflow x y))%prod = 0%bit
      -> (U64.convert.into.b0 (x * y)%u64
          = U64.convert.into.b0 x * U64.convert.into.b0 y)%b0
  := U64.overflow.multiplication.exactness.

Definition data_machine_all_computes_i8_multiplication_past_maximum
  : I8.mul_with_overflow 16 8 = (1%bit, (-128)%i8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_multiplication_to_minimum
  : I8.mul_with_overflow (-16) 8 = (0%bit, (-128)%i8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_multiplication_minimum_by_minus_one
  : I8.mul_with_overflow (-128) (-1) = (1%bit, (-128)%i8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_delivers_i8_overflow_multiplication_specification
  : forall (x : I8) (y : I8),
      (pi_1 (I8.mul_with_overflow x y))%prod = 0%bit
      <-> ((-10000000) <= I8.convert.into.b_signed x * I8.convert.into.b_signed y
          /\ I8.convert.into.b_signed x * I8.convert.into.b_signed y <= 1111111)%b_signed
  := I8.overflow.multiplication.specification.

Definition data_machine_all_delivers_i8_overflow_multiplication_exactness
  : forall (x : I8) (y : I8),
      (pi_1 (I8.mul_with_overflow x y))%prod = 0%bit
      -> I8.convert.into.b_signed (x * y)%i8 = (I8.convert.into.b_signed x * I8.convert.into.b_signed y)%b_signed
  := I8.overflow.multiplication.exactness.

Definition data_machine_all_delivers_i8_overflow_multiplication_monotonicity
  : forall (x : I8) (y : I8) (z : I8),
      (pi_1 (I8.mul_with_overflow x y))%prod = 0%bit
      -> (pi_1 (I8.mul_with_overflow x z))%prod = 0%bit
      -> (0 < I8.convert.into.b_signed x)%b_signed -> (y < z -> x * y < x * z)%i8
  := I8.overflow.multiplication.monotonicity.

Definition data_machine_all_delivers_i8_wrapping_multiplicativity
  : forall (a : SignedBin) (b : SignedBin), I8.convert.from.b_signed (a * b)%b_signed = (I8.convert.from.b_signed a * I8.convert.from.b_signed b)%i8
  := I8.wrapping.multiplicativity.

Definition data_machine_all_delivers_i64_overflow_multiplication_exactness
  : forall (x : I64) (y : I64),
      (pi_1 (I64.mul_with_overflow x y))%prod = 0%bit
      -> I64.convert.into.b_signed (x * y)%i64 = (I64.convert.into.b_signed x * I64.convert.into.b_signed y)%b_signed
  := I64.overflow.multiplication.exactness.

Definition data_machine_all_delivers_i8_bound_range
  : forall (x : I8), ((-10000000) <= I8.convert.into.b_signed x /\ I8.convert.into.b_signed x <= 1111111)%b_signed
  := I8.bound.range.

Definition data_machine_all_delivers_i8_bound_lower
  : forall (x : I8), (I8.Min <= x)%i8
  := I8.bound.lower.

Definition data_machine_all_delivers_i8_bound_upper
  : forall (x : I8), (x <= I8.Max)%i8
  := I8.bound.upper.

Definition data_machine_all_delivers_i8_negation_additivity
  : forall (x : I8) (y : I8), (- (x + y) = - x + - y)%i8
  := I8.negation.additivity.

Theorem data_machine_all_delivers_i8_negation_additivity_rewriting
  : forall (x : I8) (y : I8), (- (x + y) + y = - x + - y + y)%i8.
Proof.
  intros x y.
  leibniz (I8.negation.additivity &x &y) in |- *.
  quod idem est.
Qed.

Definition data_machine_all_delivers_i8_wrapping_additivity
  : forall (a : SignedBin) (b : SignedBin), I8.convert.from.b_signed (a + b)%b_signed = (I8.convert.from.b_signed a + I8.convert.from.b_signed b)%i8
  := I8.wrapping.additivity.

Definition data_machine_all_delivers_i8_sign_clear
  : forall (x : I8), I8.sign_bit x = 0%bit -> (0 <= I8.convert.into.b_signed x)%b_signed
  := I8.sign.clear.

Definition data_machine_all_delivers_i8_sign_set
  : forall (x : I8), I8.sign_bit x = 1%bit -> (I8.convert.into.b_signed x < 0)%b_signed
  := I8.sign.set.

Definition data_machine_all_delivers_i8_wrapping_retraction
  : forall (z : SignedBin), ((-10000000) <= z /\ z <= 1111111)%b_signed -> I8.convert.into.b_signed (I8.convert.from.b_signed z) = z
  := I8.wrapping.retraction.

Definition data_machine_all_delivers_i8_overflow_addition_specification
  : forall (x : I8) (y : I8),
      (pi_1 (I8.add_with_overflow x y))%prod = 0%bit
      <-> ((-10000000) <= (I8.convert.into.b_signed x + I8.convert.into.b_signed y)
          /\ (I8.convert.into.b_signed x + I8.convert.into.b_signed y) <= 1111111)%b_signed
  := I8.overflow.addition.specification.

Definition data_machine_all_computes_i8_multiplication
  : ((-3) * 5 = -15)%i8
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_negation
  : (- (-128) = -128)%i8
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_signed_comparison
  : I8.compare (-1) 1 = Comparison.Lt
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_arithmetic_shift
  : I8.shift_right (-4) 1%n0 = (-2)%i8 /\ I8.shift_right (-1) 3%n0 = (-1)%i8
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_reads_i8_literal_hexadecimal
  : 0x7F%i8 = 127%i8
  := Identity.reflexivity _.

Definition data_machine_all_computes_i8_convert_from_integer
  : I8.convert.from.integer 200 = (-56)%i8
  := Identity.reflexivity _.

Fail Definition data_machine_all_refuses_i8_literal_large
  : I8
  := 128%i8.

Fail Definition data_machine_all_refuses_i8_literal_small
  : I8
  := (-129)%i8.

Definition data_machine_all_delivers_i8_byte_retraction
  : forall (b : Byte), I8.convert.into.byte (I8.convert.from.byte b) = b
  := I8.conversion.byte.retraction.

Definition data_machine_all_delivers_i8_byte_section
  : forall (x : I8), I8.convert.from.byte (I8.convert.into.byte x) = x
  := I8.conversion.byte.section.

Theorem data_machine_all_delivers_coercion_i8_to_bin
  : forall (x : I8), SignedBin.negate x = SignedBin.negate (I8.convert.into.b_signed x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_i8_to_integer
  : forall (x : I8), Integer.negate x = Integer.negate (I8.convert.into.integer x).
Proof.
  intro x.
  quod idem est.
Qed.

Definition data_machine_all_computes_byte_reinterpretation
  : I8.convert.from.byte (U8.convert.into.byte 255) = (-1)%i8
  := Identity.reflexivity _.

Definition data_machine_all_delivers_hword
  : HWord
  := HWord.Zero Endian.Little.

Definition data_machine_all_delivers_hword_notation
  : forall (x : HWord) (y : HWord),
      HWord.endian x = Endian.Little ->
      HWord.endian y = Endian.Little ->
      (x &. y)%hword = (y &. x)%hword
  := HWord.conjunction.endian.little.commutativity.

Definition data_machine_all_binds_hword_scope
  : forall (x : HWord), HWord.flip (~. x) = x
  := HWord.flipping.involution.

Definition data_machine_all_delivers_hword_conversion
  : forall (x : HWord) (y : HWord),
      (x &. y)%hword = (x &. HWord.with_endian (HWord.endian x) y)%hword
  := HWord.conjunction.endian.conversion.

Definition data_machine_all_delivers_hword_endianness_identity
  : forall (x : HWord), HWord.with_endian (HWord.endian x) x = x
  := HWord.endianness.identity.

Definition data_machine_all_delivers_hword_rotation_inverse
  : forall (x : HWord) (k : Nat0), HWord.rotate_right (HWord.rotate_left x k) k = x
  := HWord.rotation.left.inverse.

Definition data_machine_all_reads_hword_literal_little_endian
  : 0x1234%hword = HWord.introduction Endian.Little 0x34%byte 0x12%byte
  := Identity.reflexivity _.

Definition data_machine_all_reads_hword_literal_little_endian_key
  : 0x1234%hword_little = 0x1234%hword
  := Identity.reflexivity _.

Definition data_machine_all_reads_hword_literal_big_endian
  : 0x1234%hword_big = HWord.introduction Endian.Big 0x12%byte 0x34%byte
  := Identity.reflexivity _.

Definition data_machine_all_computes_hword_with_endian
  : HWord.with_endian Endian.Big 0x1234 = 0x1234%hword_big
  := Identity.reflexivity _.

Definition data_machine_all_computes_hword_mixed_conjunction
  : (0x00FF &. 0x0F0F%hword_big)%hword = 0x000F%hword
  := Identity.reflexivity _.

Definition data_machine_all_computes_hword_and_big_endian
  : HWord.and_big_endian 0x00FF 0x0F0F = 0x000F%hword_big
  := Identity.reflexivity _.

Definition data_machine_all_computes_hword_shift_left
  : HWord.shift_left 0x0080 1%n0 = 0x0100%hword
  := Identity.reflexivity _.

Definition data_machine_all_computes_hword_shift_left_big_endian
  : HWord.shift_left 0x0080%hword_big 1%n0 = 0x0100%hword_big
  := Identity.reflexivity _.

Definition data_machine_all_computes_hword_rotate_left
  : HWord.rotate_left 0x8001 1%n0 = 0x0003%hword
  := Identity.reflexivity _.

Definition data_machine_all_computes_hword_convert_into_bytes
  : HWord.convert.into.bytes 0x1234 = (0x34%byte :: 0x12%byte :: [])%list
    /\ HWord.convert.into.bytes 0x1234%hword_big = (0x12%byte :: 0x34%byte :: [])%list
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_delivers_hword_bytes_section
  : forall (x : HWord), HWord.convert.from.bytes (HWord.endian x) (HWord.convert.into.bytes x) = Some x
  := HWord.conversion.bytes.section.

Fail Definition data_machine_all_refuses_hword_literal_decimal
  : HWord
  := 200%hword.

Fail Definition data_machine_all_refuses_hword_literal_large
  : HWord
  := 0x10000%hword.

Fail Definition data_machine_all_refuses_hword_literal_large_big_endian
  : HWord
  := 0x10000%hword_big.

Definition data_machine_all_delivers_u16
  : U16
  := U16.One.

Definition data_machine_all_computes_u16_modulus
  : U16.modulus = 10000000000000000%b
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u16_carry
  : forall (carry : Bit) (x : U16) (y : U16),
      (Bit.convert.into.b0 carry + x + y
        = U16.modulus * Bit.convert.into.b0 (pi_1 (U16.add_with_carry carry x y))%prod
          + (pi_2 (U16.add_with_carry carry x y))%prod)%b0
  := U16.conversion.carry.

Definition data_machine_all_delivers_u16_addition
  : forall (x : U16) (y : U16),
      (U16.convert.into.b0 (x + y)%u16 = (x + y) %. U16.modulus)%b0
  := U16.conversion.addition.

Definition data_machine_all_delivers_u16_multiplication
  : forall (x : U16) (y : U16),
      (U16.convert.into.b0 (x * y)%u16 = (x * y) %. U16.modulus)%b0
  := U16.conversion.multiplication.

Definition data_machine_all_delivers_u16_negation
  : forall (x : U16),
      (((- x)%u16 + x) %. U16.modulus = 0)%b0
  := U16.conversion.negation.

Definition data_machine_all_delivers_u16_left_shift
  : forall (x : U16) (k : Nat0),
      (U16.convert.into.b0 (U16.shift_left x k)
        = Bin0.shift_left x k %. U16.modulus)%b0
  := U16.conversion.left.shift.

Definition data_machine_all_delivers_u16_right_shift
  : forall (x : U16) (k : Nat0),
      U16.convert.into.b0 (U16.shift_right x k) = Bin0.shift_right x k
  := U16.conversion.right.shift.

Definition data_machine_all_delivers_u16_section
  : forall (x : U16), U16.convert.from.b0 (U16.convert.into.b0 x) = x
  := U16.conversion.section.

Definition data_machine_all_computes_u16_value
  : U16.convert.into.b0 50000%u16 = 1100001101010000%b0
  := Identity.reflexivity _.

Definition data_machine_all_computes_u16_convert_into_b_signed
  : U16.convert.into.b_signed 50000%u16 = 1100001101010000%b_signed
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u16_distributivity
  : forall (x : U16) (y : U16) (z : U16),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%u16
  := U16.multiplication.distributivity.over.addition.

Definition data_machine_all_computes_u16_reduction
  : U16.convert.from.b0 10001000101110000%b0 = 4464%u16
  := Identity.reflexivity _.

Definition data_machine_all_computes_u16_multiplication
  : (300 * 300 = 24464)%u16
  := Identity.reflexivity _.

Definition data_machine_all_computes_u16_negation
  : (- U16.One = 65535)%u16
  := Identity.reflexivity _.

Definition data_machine_all_computes_u16_carry_out
  : (pi_1 (U16.add_with_carry 0 65535 1))%prod = 1%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_u16_comparison
  : U16.compare 255 256 = Comparison.Lt
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u16_division
  : forall (x : U16) (y : U16) (d : Bin),
      U16.convert.into.b0 y = Bin0.Positive d
      -> Option.map U16.convert.into.b0 (x /. y)%u16 = Some (x /. d)%b0
  := U16.conversion.division.

Definition data_machine_all_delivers_u16_modulo
  : forall (x : U16) (y : U16) (d : Bin),
      U16.convert.into.b0 y = Bin0.Positive d
      -> Option.map U16.convert.into.b0 (x %. y)%u16 = Some (x %. d)%b0
  := U16.conversion.modulo.

Definition data_machine_all_delivers_u16_signed_bin_section
  : forall (x : U16), U16.convert.from.b_signed (U16.convert.into.b_signed x) = x
  := U16.conversion.signed_bin.section.

Definition data_machine_all_computes_u16_division
  : (60000 /. 7)%u16 = Some 8571%u16
  := Identity.reflexivity _.

Definition data_machine_all_computes_u16_modulo
  : (60000 %. 7)%u16 = Some 3%u16
  := Identity.reflexivity _.

Definition data_machine_all_computes_u16_division_by_zero
  : (60000 /. 0)%u16 = None
  := Identity.reflexivity _.

Definition data_machine_all_computes_u16_convert_from_b_signed
  : U16.convert.from.b_signed (-1)%b_signed = 65535%u16
  := Identity.reflexivity _.

Definition data_machine_all_reads_u16_literal_hexadecimal
  : 0xFFFF%u16 = U16.introduction (Byte.flip Byte.Zero) (Byte.flip Byte.Zero)
  := Identity.reflexivity _.

Definition data_machine_all_reads_u16_literal_arithmetic
  : (60000 + 10000 = 4464)%u16
  := Identity.reflexivity _.

Fail Definition data_machine_all_refuses_u16_literal_large
  : U16
  := 65536%u16.

Fail Definition data_machine_all_refuses_u16_literal_long
  : U16
  := 99999999999999999999%u16.

Definition data_machine_all_computes_u16_convert_into_hword
  : U16.convert.into.hword Endian.Little 0x1234 = 0x1234%hword
    /\ U16.convert.into.hword Endian.Big 0x1234 = 0x1234%hword_big
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_computes_u16_convert_from_hword
  : U16.convert.from.hword 0x1234%hword_big = 0x1234%u16
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u16_hword_retraction
  : forall (w : HWord), U16.convert.into.hword (HWord.endian w) (U16.convert.from.hword w) = w
  := U16.conversion.hword.retraction.

Definition data_machine_all_delivers_u16_hword_section
  : forall (e : Endian) (x : U16), U16.convert.from.hword (U16.convert.into.hword e x) = x
  := U16.conversion.hword.section.

Theorem data_machine_all_delivers_coercion_u16_to_bin0
  : forall (x : U16),
      Bin0.add x x = Bin0.add (U16.convert.into.b0 x) (U16.convert.into.b0 x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_u16_to_nat0
  : forall (x : U16), Nat0.add x x = Nat0.add (U16.convert.into.nat0 x) (U16.convert.into.nat0 x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_u16_to_integer
  : forall (x : U16),
      Integer.negate x = Integer.negate (Integer.convert.from.nat0 (U16.convert.into.nat0 x)).
Proof.
  intro x.
  quod idem est.
Qed.

Definition data_machine_all_delivers_i16
  : I16
  := I16.One.

Definition data_machine_all_computes_i16_modulus
  : I16.modulus = 10000000000000000%b
  := Identity.reflexivity _.

Definition data_machine_all_delivers_i16_addition
  : forall (x : I16) (y : I16),
      (pi_1 (I16.add_with_overflow x y))%prod = 0%bit ->
      I16.convert.into.b_signed (x + y)%i16 = (x + y)%b_signed
  := I16.conversion.addition.

Definition data_machine_all_delivers_i16_section
  : forall (x : I16), I16.convert.from.b_signed (I16.convert.into.b_signed x) = x
  := I16.conversion.section.

Definition data_machine_all_delivers_i16_reinterpretation_section
  : forall (x : I16), I16.convert.from.b0 (I16.unsigned_value x) = x
  := I16.reinterpretation.section.

Definition data_machine_all_computes_i16_value
  : I16.convert.into.b_signed (-1000)%i16 = (-1111101000)%b_signed
  := Identity.reflexivity _.

Definition data_machine_all_computes_i16_convert_from_b_signed
  : I16.convert.from.b_signed 1001110001000000%b_signed = (-25536)%i16
  := Identity.reflexivity _.

Definition data_machine_all_delivers_i16_division_positive
  : forall (x : I16) (y : I16) (d : Bin),
      I16.convert.into.b_signed y = SignedBin.Positive d -> Option.map I16.convert.into.b_signed (x /. y)%i16 = Some (x /. d)%b_signed
  := I16.conversion.division.positive.

Definition data_machine_all_delivers_i16_division_negative
  : forall (x : I16) (y : I16) (d : Bin),
      I16.convert.into.b_signed y = SignedBin.Negative d
      -> ~ (I16.convert.into.b_signed x = (-1000000000000000)%b_signed /\ d = Bin.One)
      -> Option.map I16.convert.into.b_signed (x /. y)%i16 = Some (SignedBin.negate (x /. d)%b_signed)
  := I16.conversion.division.negative.

Definition data_machine_all_delivers_i16_retraction_nonnegative
  : forall (n : Bin0),
      (n < 1000000000000000)%b0
      -> I16.convert.into.b_signed (I16.convert.from.b_signed (SignedBin.convert.from.b0 n)) = SignedBin.convert.from.b0 n
  := I16.conversion.retraction.nonnegative.

Definition data_machine_all_delivers_i16_retraction_negative
  : forall (p : Bin),
      (p <= 1000000000000000)%b0
      -> I16.convert.into.b_signed (I16.convert.from.b_signed (SignedBin.Negative p)) = SignedBin.Negative p
  := I16.conversion.retraction.negative.

Definition data_machine_all_computes_i16_division
  : ((-30000) /. 7)%i16 = Some (-4285)%i16
  := Identity.reflexivity _.

Definition data_machine_all_computes_i16_division_by_negative
  : (30000 /. (-7))%i16 = Some (-4285)%i16
  := Identity.reflexivity _.

Definition data_machine_all_computes_i16_division_overflow
  : ((-32768) /. (-1))%i16 = Some (-32768)%i16
  := Identity.reflexivity _.

Definition data_machine_all_computes_i16_division_by_zero
  : (1000 /. 0)%i16 = None
  := Identity.reflexivity _.

Definition data_machine_all_delivers_i16_distributivity
  : forall (x : I16) (y : I16) (z : I16),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%i16
  := I16.multiplication.distributivity.over.addition.

Definition data_machine_all_reads_i16_literal_bounds
  : I16.convert.into.b_signed (-32768)%i16 = (-1000000000000000)%b_signed
    /\ I16.convert.into.b_signed 32767%i16 = 111111111111111%b_signed
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_computes_i16_wrap
  : (32767 + 1 = -32768)%i16
  := Identity.reflexivity _.

Definition data_machine_all_computes_i16_overflow
  : (pi_1 (I16.add_with_overflow 32767 1))%prod = 1%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_i16_no_overflow
  : (pi_1 (I16.add_with_overflow 1000 (-500)))%prod = 0%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_i16_multiplication
  : ((-300) * 300 = -24464)%i16
  := Identity.reflexivity _.

Definition data_machine_all_computes_i16_negation
  : (- (-32768) = -32768)%i16
  := Identity.reflexivity _.

Definition data_machine_all_computes_i16_signed_comparison
  : I16.compare (-1) 1 = Comparison.Lt
  := Identity.reflexivity _.

Definition data_machine_all_computes_i16_arithmetic_shift
  : I16.shift_right (-4) 1%n0 = (-2)%i16 /\ I16.shift_right (-1) 15%n0 = (-1)%i16
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_reads_i16_literal_hexadecimal
  : 0x7FFF%i16 = 32767%i16
  := Identity.reflexivity _.

Definition data_machine_all_computes_i16_convert_from_integer
  : I16.convert.from.integer (-1000) = (-1000)%i16
  := Identity.reflexivity _.

Fail Definition data_machine_all_refuses_i16_literal_large
  : I16
  := 32768%i16.

Fail Definition data_machine_all_refuses_i16_literal_small
  : I16
  := (-32769)%i16.

Definition data_machine_all_delivers_i16_hword_retraction
  : forall (w : HWord), I16.convert.into.hword (HWord.endian w) (I16.convert.from.hword w) = w
  := I16.conversion.hword.retraction.

Definition data_machine_all_delivers_i16_hword_section
  : forall (e : Endian) (x : I16), I16.convert.from.hword (I16.convert.into.hword e x) = x
  := I16.conversion.hword.section.

Theorem data_machine_all_delivers_coercion_i16_to_bin
  : forall (x : I16), SignedBin.negate x = SignedBin.negate (I16.convert.into.b_signed x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_i16_to_integer
  : forall (x : I16), Integer.negate x = Integer.negate (I16.convert.into.integer x).
Proof.
  intro x.
  quod idem est.
Qed.

Definition data_machine_all_computes_hword_reinterpretation
  : I16.convert.from.hword (U16.convert.into.hword Endian.Big 65535) = (-1)%i16
  := Identity.reflexivity _.

Definition data_machine_all_delivers_word
  : Word
  := Word.Zero Endian.Little.

Definition data_machine_all_delivers_word_notation
  : forall (x : Word) (y : Word),
      Word.endian x = Endian.Big ->
      Word.endian y = Endian.Big ->
      (x |. y)%word = (y |. x)%word
  := Word.disjunction.endian.big.commutativity.

Definition data_machine_all_binds_word_scope
  : forall (x : Word), Word.flip (~. x) = x
  := Word.flipping.involution.

Definition data_machine_all_delivers_word_conversion
  : forall (x : Word) (y : Word),
      (x ^. y)%word = (x ^. Word.with_endian (Word.endian x) y)%word
  := Word.sejunction.endian.conversion.

Definition data_machine_all_delivers_word_endianness_absorption
  : forall (e : Endian) (f : Endian) (x : Word),
      Word.with_endian e (Word.with_endian f x) = Word.with_endian e x
  := Word.endianness.absorption.

Definition data_machine_all_delivers_word_rotation_inverse
  : forall (x : Word) (k : Nat0), Word.rotate_left (Word.rotate_right x k) k = x
  := Word.rotation.right.inverse.

Definition data_machine_all_reads_word_literal_little_endian
  : 0x12345678%word
    = Word.introduction Endian.Little 0x78%byte 0x56%byte 0x34%byte 0x12%byte
  := Identity.reflexivity _.

Definition data_machine_all_reads_word_literal_little_endian_key
  : 0x12345678%word_little = 0x12345678%word
  := Identity.reflexivity _.

Definition data_machine_all_reads_word_literal_big_endian
  : 0x12345678%word_big
    = Word.introduction Endian.Big 0x12%byte 0x34%byte 0x56%byte 0x78%byte
  := Identity.reflexivity _.

Definition data_machine_all_computes_word_with_endian
  : Word.with_endian Endian.Big 0x12345678 = 0x12345678%word_big
  := Identity.reflexivity _.

Definition data_machine_all_computes_word_mixed_conjunction
  : (0x0000FFFF &. 0x0F0F0F0F%word_big)%word = 0x00000F0F%word
  := Identity.reflexivity _.

Definition data_machine_all_computes_word_and_big_endian
  : Word.and_big_endian 0x0000FFFF 0x0F0F0F0F = 0x00000F0F%word_big
  := Identity.reflexivity _.

Definition data_machine_all_computes_word_shift_left
  : Word.shift_left 0x00808080 1%n0 = 0x01010100%word
  := Identity.reflexivity _.

Definition data_machine_all_computes_word_shift_right_big_endian
  : Word.shift_right 0x01010100%word_big 1%n0 = 0x00808080%word_big
  := Identity.reflexivity _.

Definition data_machine_all_computes_word_rotate_left
  : Word.rotate_left 0x80000001 1%n0 = 0x00000003%word
  := Identity.reflexivity _.

Definition data_machine_all_computes_word_convert_into_bytes
  : Word.convert.into.bytes 0x12345678 = (0x78%byte :: 0x56%byte :: 0x34%byte :: 0x12%byte :: [])%list
    /\ Word.convert.into.bytes 0x12345678%word_big
      = (0x12%byte :: 0x34%byte :: 0x56%byte :: 0x78%byte :: [])%list
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_delivers_word_bytes_section
  : forall (x : Word), Word.convert.from.bytes (Word.endian x) (Word.convert.into.bytes x) = Some x
  := Word.conversion.bytes.section.

Fail Definition data_machine_all_refuses_word_literal_decimal
  : Word
  := 200%word.

Fail Definition data_machine_all_refuses_word_literal_large
  : Word
  := 0x100000000%word.

Fail Definition data_machine_all_refuses_word_literal_large_big_endian
  : Word
  := 0x100000000%word_big.

Definition data_machine_all_delivers_u32
  : U32
  := U32.One.

Definition data_machine_all_computes_u32_modulus
  : U32.modulus = 100000000000000000000000000000000%b
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u32_carry
  : forall (carry : Bit) (x : U32) (y : U32),
      (Bit.convert.into.b0 carry + x + y
        = U32.modulus * Bit.convert.into.b0 (pi_1 (U32.add_with_carry carry x y))%prod
          + (pi_2 (U32.add_with_carry carry x y))%prod)%b0
  := U32.conversion.carry.

Definition data_machine_all_delivers_u32_addition
  : forall (x : U32) (y : U32),
      (U32.convert.into.b0 (x + y)%u32 = (x + y) %. U32.modulus)%b0
  := U32.conversion.addition.

Definition data_machine_all_delivers_u32_multiplication
  : forall (x : U32) (y : U32),
      (U32.convert.into.b0 (x * y)%u32 = (x * y) %. U32.modulus)%b0
  := U32.conversion.multiplication.

Definition data_machine_all_delivers_u32_negation
  : forall (x : U32),
      (((- x)%u32 + x) %. U32.modulus = 0)%b0
  := U32.conversion.negation.

Definition data_machine_all_delivers_u32_left_shift
  : forall (x : U32) (k : Nat0),
      (U32.convert.into.b0 (U32.shift_left x k)
        = Bin0.shift_left x k %. U32.modulus)%b0
  := U32.conversion.left.shift.

Definition data_machine_all_delivers_u32_right_shift
  : forall (x : U32) (k : Nat0),
      U32.convert.into.b0 (U32.shift_right x k) = Bin0.shift_right x k
  := U32.conversion.right.shift.

Definition data_machine_all_delivers_u32_section
  : forall (x : U32), U32.convert.from.b0 (U32.convert.into.b0 x) = x
  := U32.conversion.section.

Definition data_machine_all_computes_u32_value
  : U32.convert.into.b0 3000000000%u32 = 10110010110100000101111000000000%b0
  := Identity.reflexivity _.

Definition data_machine_all_computes_u32_convert_into_b_signed
  : U32.convert.into.b_signed 3000000000%u32 = 10110010110100000101111000000000%b_signed
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u32_distributivity
  : forall (x : U32) (y : U32) (z : U32),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%u32
  := U32.multiplication.distributivity.over.addition.

Definition data_machine_all_computes_u32_reduction
  : U32.convert.from.b0 100000000000000000001000101110000%b0 = 4464%u32
  := Identity.reflexivity _.

Definition data_machine_all_computes_u32_multiplication
  : (70000 * 70000 = 605032704)%u32
  := Identity.reflexivity _.

Definition data_machine_all_computes_u32_negation
  : (- U32.One = 4294967295)%u32
  := Identity.reflexivity _.

Definition data_machine_all_computes_u32_carry_out
  : (pi_1 (U32.add_with_carry 0 4294967295 1))%prod = 1%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_u32_comparison
  : U32.compare 65535 65536 = Comparison.Lt
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u32_division
  : forall (x : U32) (y : U32) (d : Bin),
      U32.convert.into.b0 y = Bin0.Positive d
      -> Option.map U32.convert.into.b0 (x /. y)%u32 = Some (x /. d)%b0
  := U32.conversion.division.

Definition data_machine_all_delivers_u32_modulo
  : forall (x : U32) (y : U32) (d : Bin),
      U32.convert.into.b0 y = Bin0.Positive d
      -> Option.map U32.convert.into.b0 (x %. y)%u32 = Some (x %. d)%b0
  := U32.conversion.modulo.

Definition data_machine_all_delivers_u32_signed_bin_section
  : forall (x : U32), U32.convert.from.b_signed (U32.convert.into.b_signed x) = x
  := U32.conversion.signed_bin.section.

Definition data_machine_all_computes_u32_division
  : (4000000000 /. 7)%u32 = Some 571428571%u32
  := Identity.reflexivity _.

Definition data_machine_all_computes_u32_modulo
  : (4000000000 %. 7)%u32 = Some 3%u32
  := Identity.reflexivity _.

Definition data_machine_all_computes_u32_division_by_zero
  : (4000000000 /. 0)%u32 = None
  := Identity.reflexivity _.

Definition data_machine_all_computes_u32_convert_from_b_signed
  : U32.convert.from.b_signed (-1)%b_signed = 4294967295%u32
  := Identity.reflexivity _.

Definition data_machine_all_reads_u32_literal_hexadecimal
  : 0xFFFFFFFF%u32
    = U32.introduction
        (Byte.flip Byte.Zero) (Byte.flip Byte.Zero) (Byte.flip Byte.Zero) (Byte.flip Byte.Zero)
  := Identity.reflexivity _.

Definition data_machine_all_reads_u32_literal_arithmetic
  : (4000000000 + 300000000 = 5032704)%u32
  := Identity.reflexivity _.

Fail Definition data_machine_all_refuses_u32_literal_large
  : U32
  := 4294967296%u32.

Fail Definition data_machine_all_refuses_u32_literal_long
  : U32
  := 99999999999999999999%u32.

Definition data_machine_all_computes_u32_convert_into_word
  : U32.convert.into.word Endian.Little 0x12345678 = 0x12345678%word
    /\ U32.convert.into.word Endian.Big 0x12345678 = 0x12345678%word_big
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_computes_u32_convert_from_word
  : U32.convert.from.word 0x12345678%word_big = 0x12345678%u32
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u32_word_retraction
  : forall (w : Word), U32.convert.into.word (Word.endian w) (U32.convert.from.word w) = w
  := U32.conversion.word.retraction.

Definition data_machine_all_delivers_u32_word_section
  : forall (e : Endian) (x : U32), U32.convert.from.word (U32.convert.into.word e x) = x
  := U32.conversion.word.section.

Theorem data_machine_all_delivers_coercion_u32_to_bin0
  : forall (x : U32),
      Bin0.add x x = Bin0.add (U32.convert.into.b0 x) (U32.convert.into.b0 x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_u32_to_nat0
  : forall (x : U32), Nat0.add x x = Nat0.add (U32.convert.into.nat0 x) (U32.convert.into.nat0 x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_u32_to_integer
  : forall (x : U32),
      Integer.negate x = Integer.negate (Integer.convert.from.nat0 (U32.convert.into.nat0 x)).
Proof.
  intro x.
  quod idem est.
Qed.

Definition data_machine_all_delivers_i32
  : I32
  := I32.One.

Definition data_machine_all_computes_i32_modulus
  : I32.modulus = 100000000000000000000000000000000%b
  := Identity.reflexivity _.

Definition data_machine_all_delivers_i32_addition
  : forall (x : I32) (y : I32),
      (pi_1 (I32.add_with_overflow x y))%prod = 0%bit ->
      I32.convert.into.b_signed (x + y)%i32 = (x + y)%b_signed
  := I32.conversion.addition.

Definition data_machine_all_delivers_i32_section
  : forall (x : I32), I32.convert.from.b_signed (I32.convert.into.b_signed x) = x
  := I32.conversion.section.

Definition data_machine_all_delivers_i32_reinterpretation_section
  : forall (x : I32), I32.convert.from.b0 (I32.unsigned_value x) = x
  := I32.reinterpretation.section.

Definition data_machine_all_computes_i32_value
  : I32.convert.into.b_signed (-1000000)%i32 = (-11110100001001000000)%b_signed
  := Identity.reflexivity _.

Definition data_machine_all_computes_i32_convert_from_b_signed
  : I32.convert.from.b_signed 10110010110100000101111000000000%b_signed = (-1294967296)%i32
  := Identity.reflexivity _.

Definition data_machine_all_delivers_i32_division_positive
  : forall (x : I32) (y : I32) (d : Bin),
      I32.convert.into.b_signed y = SignedBin.Positive d -> Option.map I32.convert.into.b_signed (x /. y)%i32 = Some (x /. d)%b_signed
  := I32.conversion.division.positive.

Definition data_machine_all_delivers_i32_division_negative
  : forall (x : I32) (y : I32) (d : Bin),
      I32.convert.into.b_signed y = SignedBin.Negative d
      -> ~ (I32.convert.into.b_signed x = (-10000000000000000000000000000000)%b_signed /\ d = Bin.One)
      -> Option.map I32.convert.into.b_signed (x /. y)%i32 = Some (SignedBin.negate (x /. d)%b_signed)
  := I32.conversion.division.negative.

Definition data_machine_all_delivers_i32_retraction_nonnegative
  : forall (n : Bin0),
      (n < 10000000000000000000000000000000)%b0
      -> I32.convert.into.b_signed (I32.convert.from.b_signed (SignedBin.convert.from.b0 n)) = SignedBin.convert.from.b0 n
  := I32.conversion.retraction.nonnegative.

Definition data_machine_all_delivers_i32_retraction_negative
  : forall (p : Bin),
      (p <= 10000000000000000000000000000000)%b0
      -> I32.convert.into.b_signed (I32.convert.from.b_signed (SignedBin.Negative p)) = SignedBin.Negative p
  := I32.conversion.retraction.negative.

Definition data_machine_all_computes_i32_division
  : ((-2000000000) /. 3)%i32 = Some (-666666666)%i32
  := Identity.reflexivity _.

Definition data_machine_all_computes_i32_division_by_negative
  : (2000000000 /. (-3))%i32 = Some (-666666666)%i32
  := Identity.reflexivity _.

Definition data_machine_all_computes_i32_division_overflow
  : ((-2147483648) /. (-1))%i32 = Some (-2147483648)%i32
  := Identity.reflexivity _.

Definition data_machine_all_computes_i32_division_by_zero
  : (1000 /. 0)%i32 = None
  := Identity.reflexivity _.

Definition data_machine_all_delivers_i32_distributivity
  : forall (x : I32) (y : I32) (z : I32),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%i32
  := I32.multiplication.distributivity.over.addition.

Definition data_machine_all_reads_i32_literal_bounds
  : I32.convert.into.b_signed (-2147483648)%i32 = (-10000000000000000000000000000000)%b_signed
    /\ I32.convert.into.b_signed 2147483647%i32 = 1111111111111111111111111111111%b_signed
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_computes_i32_wrap
  : (2147483647 + 1 = -2147483648)%i32
  := Identity.reflexivity _.

Definition data_machine_all_computes_i32_overflow
  : (pi_1 (I32.add_with_overflow 2147483647 1))%prod = 1%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_i32_no_overflow
  : (pi_1 (I32.add_with_overflow 1000000 (-500000)))%prod = 0%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_i32_multiplication
  : ((-70000) * 70000 = -605032704)%i32
  := Identity.reflexivity _.

Definition data_machine_all_computes_i32_negation
  : (- (-2147483648) = -2147483648)%i32
  := Identity.reflexivity _.

Definition data_machine_all_computes_i32_signed_comparison
  : I32.compare (-1) 1 = Comparison.Lt
  := Identity.reflexivity _.

Definition data_machine_all_computes_i32_arithmetic_shift
  : I32.shift_right (-4) 1%n0 = (-2)%i32 /\ I32.shift_right (-1) 31%n0 = (-1)%i32
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_reads_i32_literal_hexadecimal
  : 0x7FFFFFFF%i32 = 2147483647%i32
  := Identity.reflexivity _.

Definition data_machine_all_computes_i32_convert_from_integer
  : I32.convert.from.integer (-1000) = (-1000)%i32
  := Identity.reflexivity _.

Fail Definition data_machine_all_refuses_i32_literal_large
  : I32
  := 2147483648%i32.

Fail Definition data_machine_all_refuses_i32_literal_small
  : I32
  := (-2147483649)%i32.

Definition data_machine_all_delivers_i32_word_retraction
  : forall (w : Word), I32.convert.into.word (Word.endian w) (I32.convert.from.word w) = w
  := I32.conversion.word.retraction.

Definition data_machine_all_delivers_i32_word_section
  : forall (e : Endian) (x : I32), I32.convert.from.word (I32.convert.into.word e x) = x
  := I32.conversion.word.section.

Theorem data_machine_all_delivers_coercion_i32_to_bin
  : forall (x : I32), SignedBin.negate x = SignedBin.negate (I32.convert.into.b_signed x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_i32_to_integer
  : forall (x : I32), Integer.negate x = Integer.negate (I32.convert.into.integer x).
Proof.
  intro x.
  quod idem est.
Qed.

Definition data_machine_all_computes_word_reinterpretation
  : I32.convert.from.word (U32.convert.into.word Endian.Big 4294967295) = (-1)%i32
  := Identity.reflexivity _.

Definition data_machine_all_delivers_dword
  : DWord
  := DWord.Zero Endian.Big.

Definition data_machine_all_delivers_dword_notation
  : forall (x : DWord) (y : DWord),
      DWord.endian x = Endian.Little ->
      DWord.endian y = Endian.Little ->
      (x ^. y)%dword = (y ^. x)%dword
  := DWord.sejunction.endian.little.commutativity.

Definition data_machine_all_binds_dword_scope
  : forall (x : DWord), DWord.flip (~. x) = x
  := DWord.flipping.involution.

Definition data_machine_all_delivers_dword_conversion
  : forall (x : DWord) (y : DWord),
      (x &. y)%dword = (x &. DWord.with_endian (DWord.endian x) y)%dword
  := DWord.conjunction.endian.conversion.

Definition data_machine_all_delivers_dword_endianness_specification
  : forall (e : Endian) (x : DWord), DWord.endian (DWord.with_endian e x) = e
  := DWord.endianness.specification.

Definition data_machine_all_delivers_dword_rotation_inverse
  : forall (x : DWord) (k : Nat0), DWord.rotate_right (DWord.rotate_left x k) k = x
  := DWord.rotation.left.inverse.

Definition data_machine_all_reads_dword_literal_little_endian
  : 0x0123456789ABCDEF%dword
    = DWord.introduction Endian.Little
        0xEF%byte 0xCD%byte 0xAB%byte 0x89%byte 0x67%byte 0x45%byte 0x23%byte 0x01%byte
  := Identity.reflexivity _.

Definition data_machine_all_reads_dword_literal_big_endian
  : 0x0123456789ABCDEF%dword_big
    = DWord.introduction Endian.Big
        0x01%byte 0x23%byte 0x45%byte 0x67%byte 0x89%byte 0xAB%byte 0xCD%byte 0xEF%byte
  := Identity.reflexivity _.

Definition data_machine_all_computes_dword_with_endian
  : DWord.with_endian Endian.Big 0x0123456789ABCDEF = 0x0123456789ABCDEF%dword_big
  := Identity.reflexivity _.

Definition data_machine_all_computes_dword_mixed_conjunction
  : (0x00000000FFFFFFFF &. 0x0F0F0F0F0F0F0F0F%dword_big)%dword = 0x000000000F0F0F0F%dword
  := Identity.reflexivity _.

Definition data_machine_all_computes_dword_or_big_endian
  : DWord.or_big_endian 0x00000000000000F0 0x000000000000000F = 0x00000000000000FF%dword_big
  := Identity.reflexivity _.

Definition data_machine_all_computes_dword_shift_left
  : DWord.shift_left 0x0080808080808080 1%n0 = 0x0101010101010100%dword
  := Identity.reflexivity _.

Definition data_machine_all_computes_dword_rotate_right_big_endian
  : DWord.rotate_right 0x0000000000000001%dword_big 1%n0 = 0x8000000000000000%dword_big
  := Identity.reflexivity _.

Definition data_machine_all_computes_dword_convert_into_bytes_big_endian
  : DWord.convert.into.bytes 0x0123456789ABCDEF%dword_big
    = (0x01%byte :: 0x23%byte :: 0x45%byte :: 0x67%byte
        :: 0x89%byte :: 0xAB%byte :: 0xCD%byte :: 0xEF%byte :: [])%list
  := Identity.reflexivity _.

Definition data_machine_all_delivers_dword_bytes_section
  : forall (x : DWord), DWord.convert.from.bytes (DWord.endian x) (DWord.convert.into.bytes x) = Some x
  := DWord.conversion.bytes.section.

Fail Definition data_machine_all_refuses_dword_literal_decimal
  : DWord
  := 200%dword.

Fail Definition data_machine_all_refuses_dword_literal_large
  : DWord
  := 0x10000000000000000%dword.

Definition data_machine_all_delivers_u64
  : U64
  := U64.One.

Definition data_machine_all_computes_u64_modulus
  : U64.modulus = 10000000000000000000000000000000000000000000000000000000000000000%b
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u64_carry
  : forall (carry : Bit) (x : U64) (y : U64),
      (Bit.convert.into.b0 carry + x + y
        = U64.modulus * Bit.convert.into.b0 (pi_1 (U64.add_with_carry carry x y))%prod
          + (pi_2 (U64.add_with_carry carry x y))%prod)%b0
  := U64.conversion.carry.

Definition data_machine_all_delivers_u64_addition
  : forall (x : U64) (y : U64),
      (U64.convert.into.b0 (x + y)%u64 = (x + y) %. U64.modulus)%b0
  := U64.conversion.addition.

Definition data_machine_all_delivers_u64_multiplication
  : forall (x : U64) (y : U64),
      (U64.convert.into.b0 (x * y)%u64 = (x * y) %. U64.modulus)%b0
  := U64.conversion.multiplication.

Definition data_machine_all_delivers_u64_negation
  : forall (x : U64),
      (((- x)%u64 + x) %. U64.modulus = 0)%b0
  := U64.conversion.negation.

Definition data_machine_all_delivers_u64_left_shift
  : forall (x : U64) (k : Nat0),
      (U64.convert.into.b0 (U64.shift_left x k)
        = Bin0.shift_left x k %. U64.modulus)%b0
  := U64.conversion.left.shift.

Definition data_machine_all_delivers_u64_right_shift
  : forall (x : U64) (k : Nat0),
      U64.convert.into.b0 (U64.shift_right x k) = Bin0.shift_right x k
  := U64.conversion.right.shift.

Definition data_machine_all_delivers_u64_section
  : forall (x : U64), U64.convert.from.b0 (U64.convert.into.b0 x) = x
  := U64.conversion.section.

Definition data_machine_all_computes_u64_value
  : U64.convert.into.b0 10000000000000000000%u64
    = 1000101011000111001000110000010010001001111010000000000000000000%b0
  := Identity.reflexivity _.

Definition data_machine_all_computes_u64_convert_into_b_signed
  : U64.convert.into.b_signed 10000000000000000000%u64
    = 1000101011000111001000110000010010001001111010000000000000000000%b_signed
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u64_distributivity
  : forall (x : U64) (y : U64) (z : U64),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%u64
  := U64.multiplication.distributivity.over.addition.

Definition data_machine_all_computes_u64_reduction
  : U64.convert.from.b0
      10000000000000000000000000000000000000000000000000001000101110000%b0
    = 4464%u64
  := Identity.reflexivity _.

Definition data_machine_all_computes_u64_multiplication
  : (5000000000 * 5000000000 = 6553255926290448384)%u64
  := Identity.reflexivity _.

Definition data_machine_all_computes_u64_negation
  : (- U64.One = 18446744073709551615)%u64
  := Identity.reflexivity _.

Definition data_machine_all_computes_u64_carry_out
  : (pi_1 (U64.add_with_carry 0 18446744073709551615 1))%prod = 1%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_u64_comparison
  : U64.compare 4294967295 4294967296 = Comparison.Lt
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u64_division
  : forall (x : U64) (y : U64) (d : Bin),
      U64.convert.into.b0 y = Bin0.Positive d
      -> Option.map U64.convert.into.b0 (x /. y)%u64 = Some (x /. d)%b0
  := U64.conversion.division.

Definition data_machine_all_delivers_u64_modulo
  : forall (x : U64) (y : U64) (d : Bin),
      U64.convert.into.b0 y = Bin0.Positive d
      -> Option.map U64.convert.into.b0 (x %. y)%u64 = Some (x %. d)%b0
  := U64.conversion.modulo.

Definition data_machine_all_delivers_u64_signed_bin_section
  : forall (x : U64), U64.convert.from.b_signed (U64.convert.into.b_signed x) = x
  := U64.conversion.signed_bin.section.

Definition data_machine_all_computes_u64_division
  : (18446744073709551615 /. 4294967297)%u64 = Some 4294967295%u64
  := Identity.reflexivity _.

Definition data_machine_all_computes_u64_modulo
  : (18446744073709551615 %. 1000)%u64 = Some 615%u64
  := Identity.reflexivity _.

Definition data_machine_all_computes_u64_division_by_zero
  : (18446744073709551615 /. 0)%u64 = None
  := Identity.reflexivity _.

Definition data_machine_all_computes_u64_convert_from_b_signed
  : U64.convert.from.b_signed (-1)%b_signed = 18446744073709551615%u64
  := Identity.reflexivity _.

Definition data_machine_all_reads_u64_literal_hexadecimal
  : 0xFFFFFFFFFFFFFFFF%u64
    = U64.introduction
        (Byte.flip Byte.Zero) (Byte.flip Byte.Zero) (Byte.flip Byte.Zero) (Byte.flip Byte.Zero)
        (Byte.flip Byte.Zero) (Byte.flip Byte.Zero) (Byte.flip Byte.Zero) (Byte.flip Byte.Zero)
  := Identity.reflexivity _.

Definition data_machine_all_reads_u64_literal_arithmetic
  : (10000000000000000000 + 10000000000000000000 = 1553255926290448384)%u64
  := Identity.reflexivity _.

Fail Definition data_machine_all_refuses_u64_literal_large
  : U64
  := 18446744073709551616%u64.

Fail Definition data_machine_all_refuses_u64_literal_long
  : U64
  := 999999999999999999999999%u64.

Definition data_machine_all_computes_u64_convert_into_dword
  : U64.convert.into.dword Endian.Little 0x0123456789ABCDEF = 0x0123456789ABCDEF%dword
    /\ U64.convert.into.dword Endian.Big 0x0123456789ABCDEF = 0x0123456789ABCDEF%dword_big
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_computes_u64_convert_from_dword
  : U64.convert.from.dword 0x0123456789ABCDEF%dword_big = 0x0123456789ABCDEF%u64
  := Identity.reflexivity _.

Definition data_machine_all_delivers_u64_dword_retraction
  : forall (w : DWord), U64.convert.into.dword (DWord.endian w) (U64.convert.from.dword w) = w
  := U64.conversion.dword.retraction.

Definition data_machine_all_delivers_u64_dword_section
  : forall (e : Endian) (x : U64), U64.convert.from.dword (U64.convert.into.dword e x) = x
  := U64.conversion.dword.section.

Theorem data_machine_all_delivers_coercion_u64_to_bin0
  : forall (x : U64),
      Bin0.add x x = Bin0.add (U64.convert.into.b0 x) (U64.convert.into.b0 x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_u64_to_nat0
  : forall (x : U64), Nat0.add x x = Nat0.add (U64.convert.into.nat0 x) (U64.convert.into.nat0 x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_u64_to_integer
  : forall (x : U64),
      Integer.negate x = Integer.negate (Integer.convert.from.nat0 (U64.convert.into.nat0 x)).
Proof.
  intro x.
  quod idem est.
Qed.

Definition data_machine_all_delivers_i64
  : I64
  := I64.One.

Definition data_machine_all_computes_i64_modulus
  : I64.modulus = 10000000000000000000000000000000000000000000000000000000000000000%b
  := Identity.reflexivity _.

Definition data_machine_all_delivers_i64_addition
  : forall (x : I64) (y : I64),
      (pi_1 (I64.add_with_overflow x y))%prod = 0%bit ->
      I64.convert.into.b_signed (x + y)%i64 = (x + y)%b_signed
  := I64.conversion.addition.

Definition data_machine_all_delivers_i64_section
  : forall (x : I64), I64.convert.from.b_signed (I64.convert.into.b_signed x) = x
  := I64.conversion.section.

Definition data_machine_all_delivers_i64_reinterpretation_section
  : forall (x : I64), I64.convert.from.b0 (I64.unsigned_value x) = x
  := I64.reinterpretation.section.

Definition data_machine_all_computes_i64_value
  : I64.convert.into.b_signed (-1000000000000)%i64 = (-1110100011010100101001010001000000000000)%b_signed
  := Identity.reflexivity _.

Definition data_machine_all_computes_i64_convert_from_b_signed
  : I64.convert.from.b_signed 1000101011000111001000110000010010001001111010000000000000000000%b_signed
    = (-8446744073709551616)%i64
  := Identity.reflexivity _.

Definition data_machine_all_delivers_i64_division_positive
  : forall (x : I64) (y : I64) (d : Bin),
      I64.convert.into.b_signed y = SignedBin.Positive d -> Option.map I64.convert.into.b_signed (x /. y)%i64 = Some (x /. d)%b_signed
  := I64.conversion.division.positive.

Definition data_machine_all_delivers_i64_division_negative
  : forall (x : I64) (y : I64) (d : Bin),
      I64.convert.into.b_signed y = SignedBin.Negative d
      -> ~ (I64.convert.into.b_signed x = (-1000000000000000000000000000000000000000000000000000000000000000)%b_signed
            /\ d = Bin.One)
      -> Option.map I64.convert.into.b_signed (x /. y)%i64 = Some (SignedBin.negate (x /. d)%b_signed)
  := I64.conversion.division.negative.

Definition data_machine_all_delivers_i64_retraction_nonnegative
  : forall (n : Bin0),
      (n < 1000000000000000000000000000000000000000000000000000000000000000)%b0
      -> I64.convert.into.b_signed (I64.convert.from.b_signed (SignedBin.convert.from.b0 n)) = SignedBin.convert.from.b0 n
  := I64.conversion.retraction.nonnegative.

Definition data_machine_all_delivers_i64_retraction_negative
  : forall (p : Bin),
      (p <= 1000000000000000000000000000000000000000000000000000000000000000)%b0
      -> I64.convert.into.b_signed (I64.convert.from.b_signed (SignedBin.Negative p)) = SignedBin.Negative p
  := I64.conversion.retraction.negative.

Definition data_machine_all_computes_i64_division
  : ((-9000000000000000000) /. 7)%i64 = Some (-1285714285714285714)%i64
  := Identity.reflexivity _.

Definition data_machine_all_computes_i64_division_by_negative
  : (9000000000000000000 /. (-7))%i64 = Some (-1285714285714285714)%i64
  := Identity.reflexivity _.

Definition data_machine_all_computes_i64_division_overflow
  : ((-9223372036854775808) /. (-1))%i64 = Some (-9223372036854775808)%i64
  := Identity.reflexivity _.

Definition data_machine_all_computes_i64_division_by_zero
  : (1000 /. 0)%i64 = None
  := Identity.reflexivity _.

Definition data_machine_all_delivers_i64_distributivity
  : forall (x : I64) (y : I64) (z : I64),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%i64
  := I64.multiplication.distributivity.over.addition.

Definition data_machine_all_reads_i64_literal_bounds
  : I64.convert.into.b_signed (-9223372036854775808)%i64
      = (-1000000000000000000000000000000000000000000000000000000000000000)%b_signed
    /\ I64.convert.into.b_signed 9223372036854775807%i64
      = 111111111111111111111111111111111111111111111111111111111111111%b_signed
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_computes_i64_wrap
  : (9223372036854775807 + 1 = -9223372036854775808)%i64
  := Identity.reflexivity _.

Definition data_machine_all_computes_i64_overflow
  : (pi_1 (I64.add_with_overflow 9223372036854775807 1))%prod = 1%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_i64_no_overflow
  : (pi_1 (I64.add_with_overflow 1000000000000 (-500000000000)))%prod = 0%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_i64_multiplication
  : ((-5000000000) * 5000000000 = -6553255926290448384)%i64
  := Identity.reflexivity _.

Definition data_machine_all_computes_i64_negation
  : (- (-9223372036854775808) = -9223372036854775808)%i64
  := Identity.reflexivity _.

Definition data_machine_all_computes_i64_signed_comparison
  : I64.compare (-1) 1 = Comparison.Lt
  := Identity.reflexivity _.

Definition data_machine_all_computes_i64_arithmetic_shift
  : I64.shift_right (-4) 1%n0 = (-2)%i64 /\ I64.shift_right (-1) 63%n0 = (-1)%i64
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_reads_i64_literal_hexadecimal
  : 0x7FFFFFFFFFFFFFFF%i64 = 9223372036854775807%i64
  := Identity.reflexivity _.

Definition data_machine_all_computes_i64_convert_from_integer
  : I64.convert.from.integer (-1000) = (-1000)%i64
  := Identity.reflexivity _.

Fail Definition data_machine_all_refuses_i64_literal_large
  : I64
  := 9223372036854775808%i64.

Fail Definition data_machine_all_refuses_i64_literal_small
  : I64
  := (-9223372036854775809)%i64.

Definition data_machine_all_delivers_i64_dword_retraction
  : forall (w : DWord), I64.convert.into.dword (DWord.endian w) (I64.convert.from.dword w) = w
  := I64.conversion.dword.retraction.

Definition data_machine_all_delivers_i64_dword_section
  : forall (e : Endian) (x : I64), I64.convert.from.dword (I64.convert.into.dword e x) = x
  := I64.conversion.dword.section.

Theorem data_machine_all_delivers_coercion_i64_to_bin
  : forall (x : I64), SignedBin.negate x = SignedBin.negate (I64.convert.into.b_signed x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_i64_to_integer
  : forall (x : I64), Integer.negate x = Integer.negate (I64.convert.into.integer x).
Proof.
  intro x.
  quod idem est.
Qed.

Definition data_machine_all_computes_dword_reinterpretation
  : I64.convert.from.dword (U64.convert.into.dword Endian.Big 18446744073709551615) = (-1)%i64
  := Identity.reflexivity _.

Definition data_machine_all_delivers_qword
  : QWord
  := QWord.Zero Endian.Little.

Definition data_machine_all_delivers_qword_notation
  : forall (x : QWord) (y : QWord),
      QWord.endian x = Endian.Big ->
      QWord.endian y = Endian.Big ->
      (x |. y)%qword = (y |. x)%qword
  := QWord.disjunction.endian.big.commutativity.

Definition data_machine_all_binds_qword_scope
  : forall (x : QWord), QWord.flip (~. x) = x
  := QWord.flipping.involution.

Definition data_machine_all_delivers_qword_conversion
  : forall (x : QWord) (y : QWord),
      (x |. y)%qword = (x |. QWord.with_endian (QWord.endian x) y)%qword
  := QWord.disjunction.endian.conversion.

Definition data_machine_all_delivers_qword_endianness_identity
  : forall (x : QWord), QWord.with_endian (QWord.endian x) x = x
  := QWord.endianness.identity.

Definition data_machine_all_delivers_qword_rotation_inverse
  : forall (x : QWord) (k : Nat0), QWord.rotate_left (QWord.rotate_right x k) k = x
  := QWord.rotation.right.inverse.

Definition data_machine_all_reads_qword_literal_little_endian
  : 0x000102030405060708090A0B0C0D0E0F%qword
    = QWord.introduction Endian.Little
        0x0F%byte 0x0E%byte 0x0D%byte 0x0C%byte 0x0B%byte 0x0A%byte 0x09%byte 0x08%byte
        0x07%byte 0x06%byte 0x05%byte 0x04%byte 0x03%byte 0x02%byte 0x01%byte 0x00%byte
  := Identity.reflexivity _.

Definition data_machine_all_reads_qword_literal_big_endian
  : 0x000102030405060708090A0B0C0D0E0F%qword_big
    = QWord.introduction Endian.Big
        0x00%byte 0x01%byte 0x02%byte 0x03%byte 0x04%byte 0x05%byte 0x06%byte 0x07%byte
        0x08%byte 0x09%byte 0x0A%byte 0x0B%byte 0x0C%byte 0x0D%byte 0x0E%byte 0x0F%byte
  := Identity.reflexivity _.

Definition data_machine_all_computes_qword_with_endian
  : QWord.with_endian Endian.Big 0x000102030405060708090A0B0C0D0E0F
    = 0x000102030405060708090A0B0C0D0E0F%qword_big
  := Identity.reflexivity _.

Definition data_machine_all_computes_qword_mixed_sejunction
  : (0x0123456789ABCDEF0123456789ABCDEF ^. 0x0123456789ABCDEF0123456789ABCDEF%qword_big)%qword
    = 0x0%qword
  := Identity.reflexivity _.

Definition data_machine_all_computes_qword_xor_big_endian
  : QWord.xor_big_endian 0xFF 0xF0 = 0x0F%qword_big
  := Identity.reflexivity _.

Definition data_machine_all_computes_qword_shift_right
  : QWord.shift_right 0x80000000000000000000000000000000 127%n0 = 0x1%qword
  := Identity.reflexivity _.

Definition data_machine_all_computes_qword_rotate_left
  : QWord.rotate_left 0x80000000000000000000000000000001 1%n0 = 0x3%qword
  := Identity.reflexivity _.

Definition data_machine_all_delivers_qword_bytes_section
  : forall (x : QWord), QWord.convert.from.bytes (QWord.endian x) (QWord.convert.into.bytes x) = Some x
  := QWord.conversion.bytes.section.

Fail Definition data_machine_all_refuses_qword_literal_decimal
  : QWord
  := 200%qword.

Fail Definition data_machine_all_refuses_qword_literal_large
  : QWord
  := 0x100000000000000000000000000000000%qword.

Definition data_machine_all_delivers_u8_comparable
  : forall (x : U8) (y : U8), (x < y)%u8 \/ x = y \/ (y < x)%u8
  := Comparable.order.strict.trichotomy.

Definition data_machine_all_delivers_u16_comparable
  : forall (x : U16) (y : U16), (x < y)%u16 \/ x = y \/ (y < x)%u16
  := Comparable.order.strict.trichotomy.

Definition data_machine_all_delivers_u32_comparable
  : forall (x : U32) (y : U32), (x < y)%u32 \/ x = y \/ (y < x)%u32
  := Comparable.order.strict.trichotomy.

Definition data_machine_all_delivers_u64_comparable
  : forall (x : U64) (y : U64), (x < y)%u64 \/ x = y \/ (y < x)%u64
  := Comparable.order.strict.trichotomy.

Definition data_machine_all_delivers_i8_comparable
  : forall (x : I8) (y : I8), (x < y)%i8 \/ x = y \/ (y < x)%i8
  := Comparable.order.strict.trichotomy.

Definition data_machine_all_delivers_i16_comparable
  : forall (x : I16) (y : I16), (x < y)%i16 \/ x = y \/ (y < x)%i16
  := Comparable.order.strict.trichotomy.

Definition data_machine_all_delivers_i32_comparable
  : forall (x : I32) (y : I32), (x < y)%i32 \/ x = y \/ (y < x)%i32
  := Comparable.order.strict.trichotomy.

Definition data_machine_all_delivers_i64_comparable
  : forall (x : I64) (y : I64), (x < y)%i64 \/ x = y \/ (y < x)%i64
  := Comparable.order.strict.trichotomy.

Definition data_machine_all_computes_u8_subtraction
  : (3 - 5)%u8 = U8.negate 2%u8 /\ ((10 - 3) - 2)%u8 = 5%u8
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_delivers_u8_subtraction_specification
  : forall (x : U8) (y : U8), (x - y = x + (- y))%u8
  := U8.subtraction.specification.

Definition data_machine_all_delivers_u8_subtraction_inversion_addition
  : forall (x : U8) (y : U8), ((x + y) - y = x)%u8
  := U8.subtraction.inversion.addition.

Definition data_machine_all_delivers_u8_addition_inversion_subtraction
  : forall (x : U8) (y : U8), ((x - y) + y = x)%u8
  := U8.addition.inversion.subtraction.

Definition data_machine_all_delivers_u8_subtraction_right_identity
  : forall (x : U8), (x - U8.Zero = x)%u8
  := U8.subtraction.right.identity.

Definition data_machine_all_delivers_u8_subtraction_annihilation
  : forall (x : U8), (x - x = U8.Zero)%u8
  := U8.subtraction.annihilation.

Definition data_machine_all_computes_u16_subtraction
  : (3 - 5)%u16 = U16.negate 2%u16 /\ ((10 - 3) - 2)%u16 = 5%u16
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_delivers_u16_subtraction_specification
  : forall (x : U16) (y : U16), (x - y = x + (- y))%u16
  := U16.subtraction.specification.

Definition data_machine_all_delivers_u16_subtraction_inversion_addition
  : forall (x : U16) (y : U16), ((x + y) - y = x)%u16
  := U16.subtraction.inversion.addition.

Definition data_machine_all_delivers_u16_addition_inversion_subtraction
  : forall (x : U16) (y : U16), ((x - y) + y = x)%u16
  := U16.addition.inversion.subtraction.

Definition data_machine_all_delivers_u16_subtraction_right_identity
  : forall (x : U16), (x - U16.Zero = x)%u16
  := U16.subtraction.right.identity.

Definition data_machine_all_delivers_u16_subtraction_annihilation
  : forall (x : U16), (x - x = U16.Zero)%u16
  := U16.subtraction.annihilation.

Definition data_machine_all_computes_u32_subtraction
  : (3 - 5)%u32 = U32.negate 2%u32 /\ ((10 - 3) - 2)%u32 = 5%u32
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_delivers_u32_subtraction_specification
  : forall (x : U32) (y : U32), (x - y = x + (- y))%u32
  := U32.subtraction.specification.

Definition data_machine_all_delivers_u32_subtraction_inversion_addition
  : forall (x : U32) (y : U32), ((x + y) - y = x)%u32
  := U32.subtraction.inversion.addition.

Definition data_machine_all_delivers_u32_addition_inversion_subtraction
  : forall (x : U32) (y : U32), ((x - y) + y = x)%u32
  := U32.addition.inversion.subtraction.

Definition data_machine_all_delivers_u32_subtraction_right_identity
  : forall (x : U32), (x - U32.Zero = x)%u32
  := U32.subtraction.right.identity.

Definition data_machine_all_delivers_u32_subtraction_annihilation
  : forall (x : U32), (x - x = U32.Zero)%u32
  := U32.subtraction.annihilation.

Definition data_machine_all_computes_u64_subtraction
  : (3 - 5)%u64 = U64.negate 2%u64 /\ ((10 - 3) - 2)%u64 = 5%u64
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_delivers_u64_subtraction_specification
  : forall (x : U64) (y : U64), (x - y = x + (- y))%u64
  := U64.subtraction.specification.

Definition data_machine_all_delivers_u64_subtraction_inversion_addition
  : forall (x : U64) (y : U64), ((x + y) - y = x)%u64
  := U64.subtraction.inversion.addition.

Definition data_machine_all_delivers_u64_addition_inversion_subtraction
  : forall (x : U64) (y : U64), ((x - y) + y = x)%u64
  := U64.addition.inversion.subtraction.

Definition data_machine_all_delivers_u64_subtraction_right_identity
  : forall (x : U64), (x - U64.Zero = x)%u64
  := U64.subtraction.right.identity.

Definition data_machine_all_delivers_u64_subtraction_annihilation
  : forall (x : U64), (x - x = U64.Zero)%u64
  := U64.subtraction.annihilation.

Definition data_machine_all_computes_i8_subtraction
  : (3 - 5)%i8 = (-2)%i8 /\ ((10 - 3) - 2)%i8 = 5%i8
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_delivers_i8_subtraction_specification
  : forall (x : I8) (y : I8), (x - y = x + (- y))%i8
  := I8.subtraction.specification.

Definition data_machine_all_delivers_i8_subtraction_inversion_addition
  : forall (x : I8) (y : I8), ((x + y) - y = x)%i8
  := I8.subtraction.inversion.addition.

Definition data_machine_all_delivers_i8_addition_inversion_subtraction
  : forall (x : I8) (y : I8), ((x - y) + y = x)%i8
  := I8.addition.inversion.subtraction.

Definition data_machine_all_delivers_i8_subtraction_right_identity
  : forall (x : I8), (x - I8.Zero = x)%i8
  := I8.subtraction.right.identity.

Definition data_machine_all_delivers_i8_subtraction_annihilation
  : forall (x : I8), (x - x = I8.Zero)%i8
  := I8.subtraction.annihilation.

Definition data_machine_all_computes_i16_subtraction
  : (3 - 5)%i16 = (-2)%i16 /\ ((10 - 3) - 2)%i16 = 5%i16
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_delivers_i16_subtraction_specification
  : forall (x : I16) (y : I16), (x - y = x + (- y))%i16
  := I16.subtraction.specification.

Definition data_machine_all_delivers_i16_subtraction_inversion_addition
  : forall (x : I16) (y : I16), ((x + y) - y = x)%i16
  := I16.subtraction.inversion.addition.

Definition data_machine_all_delivers_i16_addition_inversion_subtraction
  : forall (x : I16) (y : I16), ((x - y) + y = x)%i16
  := I16.addition.inversion.subtraction.

Definition data_machine_all_delivers_i16_subtraction_right_identity
  : forall (x : I16), (x - I16.Zero = x)%i16
  := I16.subtraction.right.identity.

Definition data_machine_all_delivers_i16_subtraction_annihilation
  : forall (x : I16), (x - x = I16.Zero)%i16
  := I16.subtraction.annihilation.

Definition data_machine_all_computes_i32_subtraction
  : (3 - 5)%i32 = (-2)%i32 /\ ((10 - 3) - 2)%i32 = 5%i32
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_delivers_i32_subtraction_specification
  : forall (x : I32) (y : I32), (x - y = x + (- y))%i32
  := I32.subtraction.specification.

Definition data_machine_all_delivers_i32_subtraction_inversion_addition
  : forall (x : I32) (y : I32), ((x + y) - y = x)%i32
  := I32.subtraction.inversion.addition.

Definition data_machine_all_delivers_i32_addition_inversion_subtraction
  : forall (x : I32) (y : I32), ((x - y) + y = x)%i32
  := I32.addition.inversion.subtraction.

Definition data_machine_all_delivers_i32_subtraction_right_identity
  : forall (x : I32), (x - I32.Zero = x)%i32
  := I32.subtraction.right.identity.

Definition data_machine_all_delivers_i32_subtraction_annihilation
  : forall (x : I32), (x - x = I32.Zero)%i32
  := I32.subtraction.annihilation.

Definition data_machine_all_computes_i64_subtraction
  : (3 - 5)%i64 = (-2)%i64 /\ ((10 - 3) - 2)%i64 = 5%i64
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_delivers_i64_subtraction_specification
  : forall (x : I64) (y : I64), (x - y = x + (- y))%i64
  := I64.subtraction.specification.

Definition data_machine_all_delivers_i64_subtraction_inversion_addition
  : forall (x : I64) (y : I64), ((x + y) - y = x)%i64
  := I64.subtraction.inversion.addition.

Definition data_machine_all_delivers_i64_addition_inversion_subtraction
  : forall (x : I64) (y : I64), ((x - y) + y = x)%i64
  := I64.addition.inversion.subtraction.

Definition data_machine_all_delivers_i64_subtraction_right_identity
  : forall (x : I64), (x - I64.Zero = x)%i64
  := I64.subtraction.right.identity.

Definition data_machine_all_delivers_i64_subtraction_annihilation
  : forall (x : I64), (x - x = I64.Zero)%i64
  := I64.subtraction.annihilation.
