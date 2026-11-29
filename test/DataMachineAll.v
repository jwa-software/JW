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

Definition data_machine_all_delivers_uint8
  : UInt8
  := UInt8.One.

Definition data_machine_all_computes_uint8_modulus
  : UInt8.modulus = 100000000%b
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint8_carry
  : forall (carry : Bit) (x : UInt8) (y : UInt8),
      (Bit.convert.into.b0 carry + x + y
        = UInt8.modulus * Bit.convert.into.b0 (pi_1 (UInt8.add_with_carry carry x y))%prod
          + (pi_2 (UInt8.add_with_carry carry x y))%prod)%b0
  := UInt8.conversion.carry.

Definition data_machine_all_delivers_uint8_addition
  : forall (x : UInt8) (y : UInt8),
      (UInt8.convert.into.b0 (x + y)%uint8 = (x + y) %. UInt8.modulus)%b0
  := UInt8.conversion.addition.

Definition data_machine_all_delivers_uint8_multiplication
  : forall (x : UInt8) (y : UInt8),
      (UInt8.convert.into.b0 (x * y)%uint8 = (x * y) %. UInt8.modulus)%b0
  := UInt8.conversion.multiplication.

Definition data_machine_all_delivers_uint8_negation
  : forall (x : UInt8),
      (((- x)%uint8 + x) %. UInt8.modulus = 0)%b0
  := UInt8.conversion.negation.

Definition data_machine_all_delivers_uint8_left_shift
  : forall (x : UInt8) (k : Nat0),
      (UInt8.convert.into.b0 (UInt8.shift_left x k)
        = Bin0.shift_left x k %. UInt8.modulus)%b0
  := UInt8.conversion.left.shift.

Definition data_machine_all_delivers_uint8_right_shift
  : forall (x : UInt8) (k : Nat0),
      UInt8.convert.into.b0 (UInt8.shift_right x k) = Bin0.shift_right x k
  := UInt8.conversion.right.shift.

Definition data_machine_all_delivers_uint8_section
  : forall (x : UInt8), UInt8.convert.from.b0 (UInt8.convert.into.b0 x) = x
  := UInt8.conversion.section.

Definition data_machine_all_computes_uint8_value
  : UInt8.convert.into.b0 200%uint8 = 11001000%b0
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint8_convert_into_b_signed
  : UInt8.convert.into.b_signed 200%uint8 = 11001000%b_signed
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint8_distributivity
  : forall (x : UInt8) (y : UInt8) (z : UInt8),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%uint8
  := UInt8.multiplication.distributivity.over.addition.

Definition data_machine_all_computes_uint8_reduction
  : UInt8.convert.into.nat0 (UInt8.convert.from.nat0 300%n0) = 44%n0
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint8_multiplication
  : UInt8.convert.into.nat0 (20 * 13)%uint8 = 4%n0
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint8_negation
  : (- UInt8.One = 255)%uint8
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint8_carry_out
  : (pi_1 (UInt8.add_with_carry 0 255 1))%prod = 1%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint8_comparison
  : UInt8.compare 0 1 = Comparison.Lt
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint8_division
  : forall (x : UInt8) (y : UInt8) (d : Bin),
      UInt8.convert.into.b0 y = Bin0.Positive d
      -> Option.map UInt8.convert.into.b0 (x /. y)%uint8 = Some (x /. d)%b0
  := UInt8.conversion.division.

Definition data_machine_all_delivers_uint8_modulo
  : forall (x : UInt8) (y : UInt8) (d : Bin),
      UInt8.convert.into.b0 y = Bin0.Positive d
      -> Option.map UInt8.convert.into.b0 (x %. y)%uint8 = Some (x %. d)%b0
  := UInt8.conversion.modulo.

Definition data_machine_all_delivers_uint8_signed_bin_section
  : forall (x : UInt8), UInt8.convert.from.b_signed (UInt8.convert.into.b_signed x) = x
  := UInt8.conversion.signed_bin.section.

Definition data_machine_all_computes_uint8_division
  : (200 /. 7)%uint8 = Some 28%uint8
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint8_modulo
  : (200 %. 7)%uint8 = Some 4%uint8
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint8_division_by_zero
  : (200 /. 0)%uint8 = None
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint8_convert_from_b_signed
  : UInt8.convert.from.b_signed (-1)%b_signed = 255%uint8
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

Definition data_machine_all_reads_uint8_literal
  : UInt8.convert.into.nat0 200%uint8 = 200%n0
  := Identity.reflexivity _.

Definition data_machine_all_reads_uint8_literal_hexadecimal
  : 0xFF%uint8 = UInt8.introduction (Byte.flip Byte.Zero)
  := Identity.reflexivity _.

Definition data_machine_all_reads_uint8_literal_arithmetic
  : (100 + 200 = 44)%uint8
  := Identity.reflexivity _.

Fail Definition data_machine_all_refuses_uint8_literal_large
  : UInt8
  := 256%uint8.

Fail Definition data_machine_all_refuses_uint8_literal_long
  : UInt8
  := 99999999999999999999%uint8.

Definition data_machine_all_delivers_uint8_byte_retraction
  : forall (b : Byte), UInt8.convert.into.byte (UInt8.convert.from.byte b) = b
  := UInt8.conversion.byte.retraction.

Definition data_machine_all_delivers_uint8_byte_section
  : forall (x : UInt8), UInt8.convert.from.byte (UInt8.convert.into.byte x) = x
  := UInt8.conversion.byte.section.

Theorem data_machine_all_delivers_coercion_uint8_to_bin0
  : forall (x : UInt8),
      Bin0.add x x = Bin0.add (UInt8.convert.into.b0 x) (UInt8.convert.into.b0 x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_uint8_to_nat0
  : forall (x : UInt8), Nat0.add x x = Nat0.add (UInt8.convert.into.nat0 x) (UInt8.convert.into.nat0 x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_uint8_to_integer
  : forall (x : UInt8),
      Integer.negate x = Integer.negate (Integer.convert.from.nat0 (UInt8.convert.into.nat0 x)).
Proof.
  intro x.
  quod idem est.
Qed.

Definition data_machine_all_delivers_int8
  : Int8
  := Int8.One.

Definition data_machine_all_computes_int8_modulus
  : Int8.modulus = 100000000%b
  := Identity.reflexivity _.

Definition data_machine_all_delivers_int8_addition
  : forall (x : Int8) (y : Int8),
      (pi_1 (Int8.add_with_overflow x y))%prod = 0%bit ->
      Int8.convert.into.b_signed (x + y)%int8 = (x + y)%b_signed
  := Int8.conversion.addition.

Definition data_machine_all_delivers_int8_section
  : forall (x : Int8), Int8.convert.from.b_signed (Int8.convert.into.b_signed x) = x
  := Int8.conversion.section.

Definition data_machine_all_delivers_int8_reinterpretation_section
  : forall (x : Int8), Int8.convert.from.b0 (Int8.unsigned_value x) = x
  := Int8.reinterpretation.section.

Definition data_machine_all_computes_int8_value
  : Int8.convert.into.b_signed (-128)%int8 = (-10000000)%b_signed
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_convert_from_b_signed
  : Int8.convert.from.b_signed 11001000%b_signed = (-56)%int8
  := Identity.reflexivity _.

Definition data_machine_all_delivers_int8_division_positive
  : forall (x : Int8) (y : Int8) (d : Bin),
      Int8.convert.into.b_signed y = SignedBin.Positive d -> Option.map Int8.convert.into.b_signed (x /. y)%int8 = Some (x /. d)%b_signed
  := Int8.conversion.division.positive.

Definition data_machine_all_delivers_int8_division_negative
  : forall (x : Int8) (y : Int8) (d : Bin),
      Int8.convert.into.b_signed y = SignedBin.Negative d
      -> ~ (Int8.convert.into.b_signed x = (-10000000)%b_signed /\ d = Bin.One)
      -> Option.map Int8.convert.into.b_signed (x /. y)%int8 = Some (SignedBin.negate (x /. d)%b_signed)
  := Int8.conversion.division.negative.

Definition data_machine_all_delivers_int8_retraction_nonnegative
  : forall (n : Bin0),
      (n < 10000000)%b0
      -> Int8.convert.into.b_signed (Int8.convert.from.b_signed (SignedBin.convert.from.b0 n)) = SignedBin.convert.from.b0 n
  := Int8.conversion.retraction.nonnegative.

Definition data_machine_all_delivers_int8_retraction_negative
  : forall (p : Bin),
      (p <= 10000000)%b0
      -> Int8.convert.into.b_signed (Int8.convert.from.b_signed (SignedBin.Negative p)) = SignedBin.Negative p
  := Int8.conversion.retraction.negative.

Definition data_machine_all_computes_int8_division
  : ((-7) /. 2)%int8 = Some (-3)%int8
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_division_by_negative
  : (7 /. (-2))%int8 = Some (-3)%int8
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_division_overflow
  : ((-128) /. (-1))%int8 = Some (-128)%int8
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_division_by_zero
  : (100 /. 0)%int8 = None
  := Identity.reflexivity _.

Definition data_machine_all_delivers_int8_distributivity
  : forall (x : Int8) (y : Int8) (z : Int8),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%int8
  := Int8.multiplication.distributivity.over.addition.

Definition data_machine_all_reads_int8_literal_bounds
  : Int8.convert.into.integer (-128)%int8 = (-128)%z /\ Int8.convert.into.integer 127%int8 = 127%z
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_computes_int8_wrap
  : (127 + 1 = -128)%int8
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_overflow
  : (pi_1 (Int8.add_with_overflow 127 1))%prod = 1%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_no_overflow
  : (pi_1 (Int8.add_with_overflow 100 (-50)))%prod = 0%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_minimum
  : Int8.Min = (-128)%int8
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_maximum
  : Int8.Max = 127%int8
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_addition_clear
  : Int8.add_with_overflow 100 27 = (0%bit, 127%int8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_addition_past_maximum
  : Int8.add_with_overflow 127 1 = (1%bit, (-128)%int8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_addition_past_minimum
  : Int8.add_with_overflow (-128) (-1) = (1%bit, 127%int8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_negation_minimum
  : (- (-128) = -128)%int8
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_subtraction_past_maximum
  : Int8.sub_with_overflow (-128) 1 = (1%bit, 127%int8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_subtraction_past_minimum
  : Int8.sub_with_overflow 0 (-128) = (1%bit, (-128)%int8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_subtraction_clear
  : Int8.sub_with_overflow 100 27 = (0%bit, 73%int8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_delivers_int8_negation_minimum
  : (- Int8.Min = Int8.Min)%int8
  := Int8.negation.minimum.

Definition data_machine_all_delivers_int8_wrapping_negation
  : forall (a : SignedBin), Int8.convert.from.b_signed (SignedBin.negate a) = (- Int8.convert.from.b_signed a)%int8
  := Int8.wrapping.negation.

Definition data_machine_all_delivers_int8_wrapping_summation
  : forall (x : Int8) (y : Int8), (x + y)%int8 = Int8.convert.from.b_signed (Int8.convert.into.b_signed x + Int8.convert.into.b_signed y)%b_signed
  := Int8.wrapping.summation.

Definition data_machine_all_delivers_int8_wrapping_difference
  : forall (x : Int8) (y : Int8), (x - y)%int8 = Int8.convert.from.b_signed (Int8.convert.into.b_signed x - Int8.convert.into.b_signed y)%b_signed
  := Int8.wrapping.difference.

Definition data_machine_all_delivers_int8_wrapping_upper
  : forall (s : SignedBin),
      (1111111 < s /\ s < 110000000)%b_signed -> Int8.convert.into.b_signed (Int8.convert.from.b_signed s) = (s - 100000000)%b_signed
  := Int8.wrapping.upper.

Definition data_machine_all_delivers_int8_wrapping_lower
  : forall (s : SignedBin),
      (s < (-10000000) /\ (-110000000) < s)%b_signed -> Int8.convert.into.b_signed (Int8.convert.from.b_signed s) = (s + 100000000)%b_signed
  := Int8.wrapping.lower.

Definition data_machine_all_delivers_int8_negation_exactness
  : forall (x : Int8), ~ (x = Int8.Min) -> Int8.convert.into.b_signed (- x)%int8 = SignedBin.negate (Int8.convert.into.b_signed x)
  := Int8.negation.exactness.

Definition data_machine_all_delivers_int8_increment_exactness
  : forall (x : Int8), ~ (x = Int8.Max) -> Int8.convert.into.b_signed (x + Int8.One)%int8 = (Int8.convert.into.b_signed x + 1)%b_signed
  := Int8.increment.exactness.

Definition data_machine_all_delivers_int8_decrement_exactness
  : forall (x : Int8), ~ (x = Int8.Min) -> Int8.convert.into.b_signed (x - Int8.One)%int8 = (Int8.convert.into.b_signed x - 1)%b_signed
  := Int8.decrement.exactness.

Definition data_machine_all_delivers_int8_overflow_addition_wrap
  : forall (x : Int8) (y : Int8),
      (pi_1 (Int8.add_with_overflow x y))%prod = 1%bit
      -> Int8.convert.into.b_signed (x + y)%int8 = (Int8.convert.into.b_signed x + Int8.convert.into.b_signed y - 100000000)%b_signed
        \/ Int8.convert.into.b_signed (x + y)%int8 = (Int8.convert.into.b_signed x + Int8.convert.into.b_signed y + 100000000)%b_signed
  := Int8.overflow.addition.wrap.

Definition data_machine_all_delivers_int8_overflow_addition_monotonicity
  : forall (x : Int8) (y : Int8) (z : Int8),
      (pi_1 (Int8.add_with_overflow x y))%prod = 0%bit
      -> (pi_1 (Int8.add_with_overflow x z))%prod = 0%bit
      -> (y < z -> x + y < x + z)%int8
  := Int8.overflow.addition.monotonicity.

Definition data_machine_all_delivers_int8_overflow_subtraction_specification
  : forall (x : Int8) (y : Int8),
      (pi_1 (Int8.sub_with_overflow x y))%prod = 0%bit
      <-> ((-10000000) <= (Int8.convert.into.b_signed x - Int8.convert.into.b_signed y)
          /\ (Int8.convert.into.b_signed x - Int8.convert.into.b_signed y) <= 1111111)%b_signed
  := Int8.overflow.subtraction.specification.

Definition data_machine_all_delivers_int8_overflow_subtraction_exactness
  : forall (x : Int8) (y : Int8),
      (pi_1 (Int8.sub_with_overflow x y))%prod = 0%bit
      -> Int8.convert.into.b_signed (x - y)%int8 = (Int8.convert.into.b_signed x - Int8.convert.into.b_signed y)%b_signed
  := Int8.overflow.subtraction.exactness.

Definition data_machine_all_delivers_int8_overflow_subtraction_left_monotonicity
  : forall (x : Int8) (y : Int8) (z : Int8),
      (pi_1 (Int8.sub_with_overflow y x))%prod = 0%bit
      -> (pi_1 (Int8.sub_with_overflow z x))%prod = 0%bit
      -> (y < z -> y - x < z - x)%int8
  := Int8.overflow.subtraction.left.monotonicity.

Definition data_machine_all_delivers_int8_overflow_subtraction_right_antitonicity
  : forall (x : Int8) (y : Int8) (z : Int8),
      (pi_1 (Int8.sub_with_overflow x z))%prod = 0%bit
      -> (pi_1 (Int8.sub_with_overflow x y))%prod = 0%bit
      -> (y < z -> x - z < x - y)%int8
  := Int8.overflow.subtraction.right.antitonicity.

Definition data_machine_all_delivers_int8_negation_reversal
  : forall (x : Int8) (y : Int8),
      ~ (x = Int8.Min) -> ~ (y = Int8.Min) -> ((x < y <-> - y < - x)%int8)
  := Int8.negation.reversal.

Definition data_machine_all_delivers_int8_increment_extensivity
  : forall (x : Int8), ~ (x = Int8.Max) -> (x < x + Int8.One)%int8
  := Int8.increment.extensivity.

Definition data_machine_all_delivers_int8_increment_specification
  : forall (x : Int8) (y : Int8), (x < y -> x + Int8.One <= y)%int8
  := Int8.increment.specification.

Definition data_machine_all_delivers_int8_increment_sufficiency
  : forall (x : Int8) (y : Int8), ~ (x = Int8.Max) -> (x + Int8.One <= y -> x < y)%int8
  := Int8.increment.sufficiency.

Definition data_machine_all_delivers_int8_decrement_extensivity
  : forall (x : Int8), ~ (x = Int8.Min) -> (x - Int8.One < x)%int8
  := Int8.decrement.extensivity.

Definition data_machine_all_computes_int64_addition_past_maximum
  : Int64.add_with_overflow 9223372036854775807 1
    = (1%bit, (-9223372036854775808)%int64)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_int64_addition_to_maximum
  : Int64.add_with_overflow 9223372036854775806 1 = (0%bit, 9223372036854775807%int64)%prod
  := Identity.reflexivity _.

Definition data_machine_all_delivers_int16_bound_lower
  : forall (x : Int16), (Int16.Min <= x)%int16
  := Int16.bound.lower.

Definition data_machine_all_delivers_int16_overflow_subtraction_exactness
  : forall (x : Int16) (y : Int16),
      (pi_1 (Int16.sub_with_overflow x y))%prod = 0%bit
      -> Int16.convert.into.b_signed (x - y)%int16 = (Int16.convert.into.b_signed x - Int16.convert.into.b_signed y)%b_signed
  := Int16.overflow.subtraction.exactness.

Definition data_machine_all_delivers_int16_increment_specification
  : forall (x : Int16) (y : Int16), (x < y -> x + Int16.One <= y)%int16
  := Int16.increment.specification.

Definition data_machine_all_delivers_int32_bound_upper
  : forall (x : Int32), (x <= Int32.Max)%int32
  := Int32.bound.upper.

Definition data_machine_all_delivers_int32_overflow_addition_monotonicity
  : forall (x : Int32) (y : Int32) (z : Int32),
      (pi_1 (Int32.add_with_overflow x y))%prod = 0%bit
      -> (pi_1 (Int32.add_with_overflow x z))%prod = 0%bit
      -> (y < z -> x + y < x + z)%int32
  := Int32.overflow.addition.monotonicity.

Definition data_machine_all_delivers_int32_negation_minimum
  : (- Int32.Min = Int32.Min)%int32
  := Int32.negation.minimum.

Definition data_machine_all_delivers_int64_overflow_addition_specification
  : forall (x : Int64) (y : Int64),
      (pi_1 (Int64.add_with_overflow x y))%prod = 0%bit
      <-> ((-1000000000000000000000000000000000000000000000000000000000000000)
            <= (Int64.convert.into.b_signed x + Int64.convert.into.b_signed y)
          /\ (Int64.convert.into.b_signed x + Int64.convert.into.b_signed y)
                <= 111111111111111111111111111111111111111111111111111111111111111)%b_signed
  := Int64.overflow.addition.specification.

Definition data_machine_all_delivers_int64_negation_exactness
  : forall (x : Int64), ~ (x = Int64.Min) -> Int64.convert.into.b_signed (- x)%int64 = SignedBin.negate (Int64.convert.into.b_signed x)
  := Int64.negation.exactness.

Definition data_machine_all_computes_uint8_maximum
  : UInt8.Max = 255%uint8
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint8_addition_past_maximum
  : UInt8.add_with_carry 0 200 100 = (1%bit, 44%uint8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint8_subtraction_below_zero
  : UInt8.sub_with_borrow 0 3 5 = (1%bit, 254%uint8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint8_bound_range
  : forall (x : UInt8),
      (UInt8.convert.into.b0 x <= UInt8.convert.into.b0 UInt8.Max)%b0
  := UInt8.bound.range.

Definition data_machine_all_delivers_uint8_bound_lower
  : forall (x : UInt8), (UInt8.Zero <= x)%uint8
  := UInt8.bound.lower.

Definition data_machine_all_delivers_uint8_bound_upper
  : forall (x : UInt8), (x <= UInt8.Max)%uint8
  := UInt8.bound.upper.

Definition data_machine_all_delivers_uint8_overflow_addition_specification
  : forall (x : UInt8) (y : UInt8),
      (pi_1 (UInt8.add_with_carry 0 x y))%prod = 0%bit
      <-> (UInt8.convert.into.b0 x + UInt8.convert.into.b0 y
          < Bin0.Positive UInt8.modulus)%b0
  := UInt8.overflow.addition.specification.

Definition data_machine_all_delivers_uint8_overflow_addition_exactness
  : forall (x : UInt8) (y : UInt8),
      (pi_1 (UInt8.add_with_carry 0 x y))%prod = 0%bit
      -> (UInt8.convert.into.b0 (x + y)%uint8
          = UInt8.convert.into.b0 x + UInt8.convert.into.b0 y)%b0
  := UInt8.overflow.addition.exactness.

Definition data_machine_all_delivers_uint8_overflow_addition_monotonicity
  : forall (x : UInt8) (y : UInt8) (z : UInt8),
      (pi_1 (UInt8.add_with_carry 0 x y))%prod = 0%bit
      -> (pi_1 (UInt8.add_with_carry 0 x z))%prod = 0%bit
      -> (y < z -> x + y < x + z)%uint8
  := UInt8.overflow.addition.monotonicity.

Definition data_machine_all_delivers_uint8_overflow_subtraction_specification
  : forall (x : UInt8) (y : UInt8),
      (pi_1 (UInt8.sub_with_borrow 0 x y))%prod = 0%bit <-> (y <= x)%uint8
  := UInt8.overflow.subtraction.specification.

Definition data_machine_all_delivers_uint8_overflow_subtraction_exactness
  : forall (x : UInt8) (y : UInt8),
      (pi_1 (UInt8.sub_with_borrow 0 x y))%prod = 0%bit
      -> (UInt8.convert.into.b0 y + UInt8.convert.into.b0 (x - y)%uint8
          = UInt8.convert.into.b0 x)%b0
  := UInt8.overflow.subtraction.exactness.

Definition data_machine_all_delivers_uint8_increment_exactness
  : forall (x : UInt8),
      ~ (x = UInt8.Max)
      -> (UInt8.convert.into.b0 (x + UInt8.One)%uint8 = UInt8.convert.into.b0 x + 1)%b0
  := UInt8.increment.exactness.

Definition data_machine_all_delivers_uint8_increment_extensivity
  : forall (x : UInt8), ~ (x = UInt8.Max) -> (x < x + UInt8.One)%uint8
  := UInt8.increment.extensivity.

Definition data_machine_all_delivers_uint8_increment_specification
  : forall (x : UInt8) (y : UInt8), (x < y -> x + UInt8.One <= y)%uint8
  := UInt8.increment.specification.

Definition data_machine_all_delivers_uint8_increment_sufficiency
  : forall (x : UInt8) (y : UInt8), ~ (x = UInt8.Max) -> (x + UInt8.One <= y -> x < y)%uint8
  := UInt8.increment.sufficiency.

Definition data_machine_all_delivers_uint8_decrement_exactness
  : forall (x : UInt8),
      ~ (x = UInt8.Zero)
      -> (UInt8.convert.into.b0 (x - UInt8.One)%uint8 + 1 = UInt8.convert.into.b0 x)%b0
  := UInt8.decrement.exactness.

Definition data_machine_all_delivers_uint8_decrement_extensivity
  : forall (x : UInt8), ~ (x = UInt8.Zero) -> (x - UInt8.One < x)%uint8
  := UInt8.decrement.extensivity.

Theorem data_machine_all_delivers_uint8_increment_exactness_rewriting
  : forall (x : UInt8),
      ~ (x = UInt8.Max)
      -> (UInt8.convert.into.b0 (x + UInt8.One)%uint8 + 0
          = UInt8.convert.into.b0 x + 1 + 0)%b0.
Proof.
  intros x h.
  leibniz (UInt8.increment.exactness &x &h) in |- *.
  quod idem est.
Qed.

Definition data_machine_all_computes_uint16_maximum
  : UInt16.Max = 65535%uint16
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint16_overflow_subtraction_specification
  : forall (x : UInt16) (y : UInt16),
      (pi_1 (UInt16.sub_with_borrow 0 x y))%prod = 0%bit <-> (y <= x)%uint16
  := UInt16.overflow.subtraction.specification.

Definition data_machine_all_delivers_uint16_increment_specification
  : forall (x : UInt16) (y : UInt16), (x < y -> x + UInt16.One <= y)%uint16
  := UInt16.increment.specification.

Definition data_machine_all_computes_uint32_maximum
  : UInt32.Max = 4294967295%uint32
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint32_bound_upper
  : forall (x : UInt32), (x <= UInt32.Max)%uint32
  := UInt32.bound.upper.

Definition data_machine_all_delivers_uint32_overflow_addition_monotonicity
  : forall (x : UInt32) (y : UInt32) (z : UInt32),
      (pi_1 (UInt32.add_with_carry 0 x y))%prod = 0%bit
      -> (pi_1 (UInt32.add_with_carry 0 x z))%prod = 0%bit
      -> (y < z -> x + y < x + z)%uint32
  := UInt32.overflow.addition.monotonicity.

Definition data_machine_all_computes_uint64_maximum
  : UInt64.Max = 18446744073709551615%uint64
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint64_addition_past_maximum
  : UInt64.add_with_carry 0 18446744073709551615 1 = (1%bit, 0%uint64)%prod
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint64_overflow_addition_specification
  : forall (x : UInt64) (y : UInt64),
      (pi_1 (UInt64.add_with_carry 0 x y))%prod = 0%bit
      <-> (UInt64.convert.into.b0 x + UInt64.convert.into.b0 y
          < Bin0.Positive UInt64.modulus)%b0
  := UInt64.overflow.addition.specification.

Definition data_machine_all_delivers_uint64_decrement_exactness
  : forall (x : UInt64),
      ~ (x = UInt64.Zero)
      -> (UInt64.convert.into.b0 (x - UInt64.One)%uint64 + 1
          = UInt64.convert.into.b0 x)%b0
  := UInt64.decrement.exactness.

Definition data_machine_all_computes_uint8_multiplication_past_maximum
  : UInt8.mul_with_overflow 16 16 = (1%bit, 0%uint8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint8_multiplication_to_maximum
  : UInt8.mul_with_overflow 15 17 = (0%bit, 255%uint8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint8_overflow_multiplication_specification
  : forall (x : UInt8) (y : UInt8),
      (pi_1 (UInt8.mul_with_overflow x y))%prod = 0%bit
      <-> (UInt8.convert.into.b0 x * UInt8.convert.into.b0 y
          < Bin0.Positive UInt8.modulus)%b0
  := UInt8.overflow.multiplication.specification.

Definition data_machine_all_delivers_uint8_overflow_multiplication_exactness
  : forall (x : UInt8) (y : UInt8),
      (pi_1 (UInt8.mul_with_overflow x y))%prod = 0%bit
      -> (UInt8.convert.into.b0 (x * y)%uint8
          = UInt8.convert.into.b0 x * UInt8.convert.into.b0 y)%b0
  := UInt8.overflow.multiplication.exactness.

Definition data_machine_all_delivers_uint8_overflow_multiplication_monotonicity
  : forall (x : UInt8) (y : UInt8) (z : UInt8),
      (pi_1 (UInt8.mul_with_overflow x y))%prod = 0%bit
      -> (pi_1 (UInt8.mul_with_overflow x z))%prod = 0%bit
      -> (UInt8.Zero < x -> y < z -> x * y < x * z)%uint8
  := UInt8.overflow.multiplication.monotonicity.

Definition data_machine_all_delivers_uint64_overflow_multiplication_exactness
  : forall (x : UInt64) (y : UInt64),
      (pi_1 (UInt64.mul_with_overflow x y))%prod = 0%bit
      -> (UInt64.convert.into.b0 (x * y)%uint64
          = UInt64.convert.into.b0 x * UInt64.convert.into.b0 y)%b0
  := UInt64.overflow.multiplication.exactness.

Definition data_machine_all_computes_int8_multiplication_past_maximum
  : Int8.mul_with_overflow 16 8 = (1%bit, (-128)%int8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_multiplication_to_minimum
  : Int8.mul_with_overflow (-16) 8 = (0%bit, (-128)%int8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_multiplication_minimum_by_minus_one
  : Int8.mul_with_overflow (-128) (-1) = (1%bit, (-128)%int8)%prod
  := Identity.reflexivity _.

Definition data_machine_all_delivers_int8_overflow_multiplication_specification
  : forall (x : Int8) (y : Int8),
      (pi_1 (Int8.mul_with_overflow x y))%prod = 0%bit
      <-> ((-10000000) <= Int8.convert.into.b_signed x * Int8.convert.into.b_signed y
          /\ Int8.convert.into.b_signed x * Int8.convert.into.b_signed y <= 1111111)%b_signed
  := Int8.overflow.multiplication.specification.

Definition data_machine_all_delivers_int8_overflow_multiplication_exactness
  : forall (x : Int8) (y : Int8),
      (pi_1 (Int8.mul_with_overflow x y))%prod = 0%bit
      -> Int8.convert.into.b_signed (x * y)%int8 = (Int8.convert.into.b_signed x * Int8.convert.into.b_signed y)%b_signed
  := Int8.overflow.multiplication.exactness.

Definition data_machine_all_delivers_int8_overflow_multiplication_monotonicity
  : forall (x : Int8) (y : Int8) (z : Int8),
      (pi_1 (Int8.mul_with_overflow x y))%prod = 0%bit
      -> (pi_1 (Int8.mul_with_overflow x z))%prod = 0%bit
      -> (0 < Int8.convert.into.b_signed x)%b_signed -> (y < z -> x * y < x * z)%int8
  := Int8.overflow.multiplication.monotonicity.

Definition data_machine_all_delivers_int8_wrapping_multiplicativity
  : forall (a : SignedBin) (b : SignedBin), Int8.convert.from.b_signed (a * b)%b_signed = (Int8.convert.from.b_signed a * Int8.convert.from.b_signed b)%int8
  := Int8.wrapping.multiplicativity.

Definition data_machine_all_delivers_int64_overflow_multiplication_exactness
  : forall (x : Int64) (y : Int64),
      (pi_1 (Int64.mul_with_overflow x y))%prod = 0%bit
      -> Int64.convert.into.b_signed (x * y)%int64 = (Int64.convert.into.b_signed x * Int64.convert.into.b_signed y)%b_signed
  := Int64.overflow.multiplication.exactness.

Definition data_machine_all_delivers_int8_bound_range
  : forall (x : Int8), ((-10000000) <= Int8.convert.into.b_signed x /\ Int8.convert.into.b_signed x <= 1111111)%b_signed
  := Int8.bound.range.

Definition data_machine_all_delivers_int8_bound_lower
  : forall (x : Int8), (Int8.Min <= x)%int8
  := Int8.bound.lower.

Definition data_machine_all_delivers_int8_bound_upper
  : forall (x : Int8), (x <= Int8.Max)%int8
  := Int8.bound.upper.

Definition data_machine_all_delivers_int8_negation_additivity
  : forall (x : Int8) (y : Int8), (- (x + y) = - x + - y)%int8
  := Int8.negation.additivity.

Theorem data_machine_all_delivers_int8_negation_additivity_rewriting
  : forall (x : Int8) (y : Int8), (- (x + y) + y = - x + - y + y)%int8.
Proof.
  intros x y.
  leibniz (Int8.negation.additivity &x &y) in |- *.
  quod idem est.
Qed.

Definition data_machine_all_delivers_int8_wrapping_additivity
  : forall (a : SignedBin) (b : SignedBin), Int8.convert.from.b_signed (a + b)%b_signed = (Int8.convert.from.b_signed a + Int8.convert.from.b_signed b)%int8
  := Int8.wrapping.additivity.

Definition data_machine_all_delivers_int8_sign_clear
  : forall (x : Int8), Int8.sign_bit x = 0%bit -> (0 <= Int8.convert.into.b_signed x)%b_signed
  := Int8.sign.clear.

Definition data_machine_all_delivers_int8_sign_set
  : forall (x : Int8), Int8.sign_bit x = 1%bit -> (Int8.convert.into.b_signed x < 0)%b_signed
  := Int8.sign.set.

Definition data_machine_all_delivers_int8_wrapping_retraction
  : forall (z : SignedBin), ((-10000000) <= z /\ z <= 1111111)%b_signed -> Int8.convert.into.b_signed (Int8.convert.from.b_signed z) = z
  := Int8.wrapping.retraction.

Definition data_machine_all_delivers_int8_overflow_addition_specification
  : forall (x : Int8) (y : Int8),
      (pi_1 (Int8.add_with_overflow x y))%prod = 0%bit
      <-> ((-10000000) <= (Int8.convert.into.b_signed x + Int8.convert.into.b_signed y)
          /\ (Int8.convert.into.b_signed x + Int8.convert.into.b_signed y) <= 1111111)%b_signed
  := Int8.overflow.addition.specification.

Definition data_machine_all_computes_int8_multiplication
  : ((-3) * 5 = -15)%int8
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_negation
  : (- (-128) = -128)%int8
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_signed_comparison
  : Int8.compare (-1) 1 = Comparison.Lt
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_arithmetic_shift
  : Int8.shift_right (-4) 1%n0 = (-2)%int8 /\ Int8.shift_right (-1) 3%n0 = (-1)%int8
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_reads_int8_literal_hexadecimal
  : 0x7F%int8 = 127%int8
  := Identity.reflexivity _.

Definition data_machine_all_computes_int8_convert_from_integer
  : Int8.convert.from.integer 200 = (-56)%int8
  := Identity.reflexivity _.

Fail Definition data_machine_all_refuses_int8_literal_large
  : Int8
  := 128%int8.

Fail Definition data_machine_all_refuses_int8_literal_small
  : Int8
  := (-129)%int8.

Definition data_machine_all_delivers_int8_byte_retraction
  : forall (b : Byte), Int8.convert.into.byte (Int8.convert.from.byte b) = b
  := Int8.conversion.byte.retraction.

Definition data_machine_all_delivers_int8_byte_section
  : forall (x : Int8), Int8.convert.from.byte (Int8.convert.into.byte x) = x
  := Int8.conversion.byte.section.

Theorem data_machine_all_delivers_coercion_int8_to_bin
  : forall (x : Int8), SignedBin.negate x = SignedBin.negate (Int8.convert.into.b_signed x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_int8_to_integer
  : forall (x : Int8), Integer.negate x = Integer.negate (Int8.convert.into.integer x).
Proof.
  intro x.
  quod idem est.
Qed.

Definition data_machine_all_computes_byte_reinterpretation
  : Int8.convert.from.byte (UInt8.convert.into.byte 255) = (-1)%int8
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

Definition data_machine_all_delivers_uint16
  : UInt16
  := UInt16.One.

Definition data_machine_all_computes_uint16_modulus
  : UInt16.modulus = 10000000000000000%b
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint16_carry
  : forall (carry : Bit) (x : UInt16) (y : UInt16),
      (Bit.convert.into.b0 carry + x + y
        = UInt16.modulus * Bit.convert.into.b0 (pi_1 (UInt16.add_with_carry carry x y))%prod
          + (pi_2 (UInt16.add_with_carry carry x y))%prod)%b0
  := UInt16.conversion.carry.

Definition data_machine_all_delivers_uint16_addition
  : forall (x : UInt16) (y : UInt16),
      (UInt16.convert.into.b0 (x + y)%uint16 = (x + y) %. UInt16.modulus)%b0
  := UInt16.conversion.addition.

Definition data_machine_all_delivers_uint16_multiplication
  : forall (x : UInt16) (y : UInt16),
      (UInt16.convert.into.b0 (x * y)%uint16 = (x * y) %. UInt16.modulus)%b0
  := UInt16.conversion.multiplication.

Definition data_machine_all_delivers_uint16_negation
  : forall (x : UInt16),
      (((- x)%uint16 + x) %. UInt16.modulus = 0)%b0
  := UInt16.conversion.negation.

Definition data_machine_all_delivers_uint16_left_shift
  : forall (x : UInt16) (k : Nat0),
      (UInt16.convert.into.b0 (UInt16.shift_left x k)
        = Bin0.shift_left x k %. UInt16.modulus)%b0
  := UInt16.conversion.left.shift.

Definition data_machine_all_delivers_uint16_right_shift
  : forall (x : UInt16) (k : Nat0),
      UInt16.convert.into.b0 (UInt16.shift_right x k) = Bin0.shift_right x k
  := UInt16.conversion.right.shift.

Definition data_machine_all_delivers_uint16_section
  : forall (x : UInt16), UInt16.convert.from.b0 (UInt16.convert.into.b0 x) = x
  := UInt16.conversion.section.

Definition data_machine_all_computes_uint16_value
  : UInt16.convert.into.b0 50000%uint16 = 1100001101010000%b0
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint16_convert_into_b_signed
  : UInt16.convert.into.b_signed 50000%uint16 = 1100001101010000%b_signed
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint16_distributivity
  : forall (x : UInt16) (y : UInt16) (z : UInt16),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%uint16
  := UInt16.multiplication.distributivity.over.addition.

Definition data_machine_all_computes_uint16_reduction
  : UInt16.convert.from.b0 10001000101110000%b0 = 4464%uint16
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint16_multiplication
  : (300 * 300 = 24464)%uint16
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint16_negation
  : (- UInt16.One = 65535)%uint16
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint16_carry_out
  : (pi_1 (UInt16.add_with_carry 0 65535 1))%prod = 1%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint16_comparison
  : UInt16.compare 255 256 = Comparison.Lt
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint16_division
  : forall (x : UInt16) (y : UInt16) (d : Bin),
      UInt16.convert.into.b0 y = Bin0.Positive d
      -> Option.map UInt16.convert.into.b0 (x /. y)%uint16 = Some (x /. d)%b0
  := UInt16.conversion.division.

Definition data_machine_all_delivers_uint16_modulo
  : forall (x : UInt16) (y : UInt16) (d : Bin),
      UInt16.convert.into.b0 y = Bin0.Positive d
      -> Option.map UInt16.convert.into.b0 (x %. y)%uint16 = Some (x %. d)%b0
  := UInt16.conversion.modulo.

Definition data_machine_all_delivers_uint16_signed_bin_section
  : forall (x : UInt16), UInt16.convert.from.b_signed (UInt16.convert.into.b_signed x) = x
  := UInt16.conversion.signed_bin.section.

Definition data_machine_all_computes_uint16_division
  : (60000 /. 7)%uint16 = Some 8571%uint16
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint16_modulo
  : (60000 %. 7)%uint16 = Some 3%uint16
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint16_division_by_zero
  : (60000 /. 0)%uint16 = None
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint16_convert_from_b_signed
  : UInt16.convert.from.b_signed (-1)%b_signed = 65535%uint16
  := Identity.reflexivity _.

Definition data_machine_all_reads_uint16_literal_hexadecimal
  : 0xFFFF%uint16 = UInt16.introduction (Byte.flip Byte.Zero) (Byte.flip Byte.Zero)
  := Identity.reflexivity _.

Definition data_machine_all_reads_uint16_literal_arithmetic
  : (60000 + 10000 = 4464)%uint16
  := Identity.reflexivity _.

Fail Definition data_machine_all_refuses_uint16_literal_large
  : UInt16
  := 65536%uint16.

Fail Definition data_machine_all_refuses_uint16_literal_long
  : UInt16
  := 99999999999999999999%uint16.

Definition data_machine_all_computes_uint16_convert_into_hword
  : UInt16.convert.into.hword Endian.Little 0x1234 = 0x1234%hword
    /\ UInt16.convert.into.hword Endian.Big 0x1234 = 0x1234%hword_big
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_computes_uint16_convert_from_hword
  : UInt16.convert.from.hword 0x1234%hword_big = 0x1234%uint16
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint16_hword_retraction
  : forall (w : HWord), UInt16.convert.into.hword (HWord.endian w) (UInt16.convert.from.hword w) = w
  := UInt16.conversion.hword.retraction.

Definition data_machine_all_delivers_uint16_hword_section
  : forall (e : Endian) (x : UInt16), UInt16.convert.from.hword (UInt16.convert.into.hword e x) = x
  := UInt16.conversion.hword.section.

Theorem data_machine_all_delivers_coercion_uint16_to_bin0
  : forall (x : UInt16),
      Bin0.add x x = Bin0.add (UInt16.convert.into.b0 x) (UInt16.convert.into.b0 x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_uint16_to_nat0
  : forall (x : UInt16), Nat0.add x x = Nat0.add (UInt16.convert.into.nat0 x) (UInt16.convert.into.nat0 x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_uint16_to_integer
  : forall (x : UInt16),
      Integer.negate x = Integer.negate (Integer.convert.from.nat0 (UInt16.convert.into.nat0 x)).
Proof.
  intro x.
  quod idem est.
Qed.

Definition data_machine_all_delivers_int16
  : Int16
  := Int16.One.

Definition data_machine_all_computes_int16_modulus
  : Int16.modulus = 10000000000000000%b
  := Identity.reflexivity _.

Definition data_machine_all_delivers_int16_addition
  : forall (x : Int16) (y : Int16),
      (pi_1 (Int16.add_with_overflow x y))%prod = 0%bit ->
      Int16.convert.into.b_signed (x + y)%int16 = (x + y)%b_signed
  := Int16.conversion.addition.

Definition data_machine_all_delivers_int16_section
  : forall (x : Int16), Int16.convert.from.b_signed (Int16.convert.into.b_signed x) = x
  := Int16.conversion.section.

Definition data_machine_all_delivers_int16_reinterpretation_section
  : forall (x : Int16), Int16.convert.from.b0 (Int16.unsigned_value x) = x
  := Int16.reinterpretation.section.

Definition data_machine_all_computes_int16_value
  : Int16.convert.into.b_signed (-1000)%int16 = (-1111101000)%b_signed
  := Identity.reflexivity _.

Definition data_machine_all_computes_int16_convert_from_b_signed
  : Int16.convert.from.b_signed 1001110001000000%b_signed = (-25536)%int16
  := Identity.reflexivity _.

Definition data_machine_all_delivers_int16_division_positive
  : forall (x : Int16) (y : Int16) (d : Bin),
      Int16.convert.into.b_signed y = SignedBin.Positive d -> Option.map Int16.convert.into.b_signed (x /. y)%int16 = Some (x /. d)%b_signed
  := Int16.conversion.division.positive.

Definition data_machine_all_delivers_int16_division_negative
  : forall (x : Int16) (y : Int16) (d : Bin),
      Int16.convert.into.b_signed y = SignedBin.Negative d
      -> ~ (Int16.convert.into.b_signed x = (-1000000000000000)%b_signed /\ d = Bin.One)
      -> Option.map Int16.convert.into.b_signed (x /. y)%int16 = Some (SignedBin.negate (x /. d)%b_signed)
  := Int16.conversion.division.negative.

Definition data_machine_all_delivers_int16_retraction_nonnegative
  : forall (n : Bin0),
      (n < 1000000000000000)%b0
      -> Int16.convert.into.b_signed (Int16.convert.from.b_signed (SignedBin.convert.from.b0 n)) = SignedBin.convert.from.b0 n
  := Int16.conversion.retraction.nonnegative.

Definition data_machine_all_delivers_int16_retraction_negative
  : forall (p : Bin),
      (p <= 1000000000000000)%b0
      -> Int16.convert.into.b_signed (Int16.convert.from.b_signed (SignedBin.Negative p)) = SignedBin.Negative p
  := Int16.conversion.retraction.negative.

Definition data_machine_all_computes_int16_division
  : ((-30000) /. 7)%int16 = Some (-4285)%int16
  := Identity.reflexivity _.

Definition data_machine_all_computes_int16_division_by_negative
  : (30000 /. (-7))%int16 = Some (-4285)%int16
  := Identity.reflexivity _.

Definition data_machine_all_computes_int16_division_overflow
  : ((-32768) /. (-1))%int16 = Some (-32768)%int16
  := Identity.reflexivity _.

Definition data_machine_all_computes_int16_division_by_zero
  : (1000 /. 0)%int16 = None
  := Identity.reflexivity _.

Definition data_machine_all_delivers_int16_distributivity
  : forall (x : Int16) (y : Int16) (z : Int16),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%int16
  := Int16.multiplication.distributivity.over.addition.

Definition data_machine_all_reads_int16_literal_bounds
  : Int16.convert.into.b_signed (-32768)%int16 = (-1000000000000000)%b_signed
    /\ Int16.convert.into.b_signed 32767%int16 = 111111111111111%b_signed
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_computes_int16_wrap
  : (32767 + 1 = -32768)%int16
  := Identity.reflexivity _.

Definition data_machine_all_computes_int16_overflow
  : (pi_1 (Int16.add_with_overflow 32767 1))%prod = 1%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_int16_no_overflow
  : (pi_1 (Int16.add_with_overflow 1000 (-500)))%prod = 0%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_int16_multiplication
  : ((-300) * 300 = -24464)%int16
  := Identity.reflexivity _.

Definition data_machine_all_computes_int16_negation
  : (- (-32768) = -32768)%int16
  := Identity.reflexivity _.

Definition data_machine_all_computes_int16_signed_comparison
  : Int16.compare (-1) 1 = Comparison.Lt
  := Identity.reflexivity _.

Definition data_machine_all_computes_int16_arithmetic_shift
  : Int16.shift_right (-4) 1%n0 = (-2)%int16 /\ Int16.shift_right (-1) 15%n0 = (-1)%int16
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_reads_int16_literal_hexadecimal
  : 0x7FFF%int16 = 32767%int16
  := Identity.reflexivity _.

Definition data_machine_all_computes_int16_convert_from_integer
  : Int16.convert.from.integer (-1000) = (-1000)%int16
  := Identity.reflexivity _.

Fail Definition data_machine_all_refuses_int16_literal_large
  : Int16
  := 32768%int16.

Fail Definition data_machine_all_refuses_int16_literal_small
  : Int16
  := (-32769)%int16.

Definition data_machine_all_delivers_int16_hword_retraction
  : forall (w : HWord), Int16.convert.into.hword (HWord.endian w) (Int16.convert.from.hword w) = w
  := Int16.conversion.hword.retraction.

Definition data_machine_all_delivers_int16_hword_section
  : forall (e : Endian) (x : Int16), Int16.convert.from.hword (Int16.convert.into.hword e x) = x
  := Int16.conversion.hword.section.

Theorem data_machine_all_delivers_coercion_int16_to_bin
  : forall (x : Int16), SignedBin.negate x = SignedBin.negate (Int16.convert.into.b_signed x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_int16_to_integer
  : forall (x : Int16), Integer.negate x = Integer.negate (Int16.convert.into.integer x).
Proof.
  intro x.
  quod idem est.
Qed.

Definition data_machine_all_computes_hword_reinterpretation
  : Int16.convert.from.hword (UInt16.convert.into.hword Endian.Big 65535) = (-1)%int16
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

Definition data_machine_all_delivers_uint32
  : UInt32
  := UInt32.One.

Definition data_machine_all_computes_uint32_modulus
  : UInt32.modulus = 100000000000000000000000000000000%b
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint32_carry
  : forall (carry : Bit) (x : UInt32) (y : UInt32),
      (Bit.convert.into.b0 carry + x + y
        = UInt32.modulus * Bit.convert.into.b0 (pi_1 (UInt32.add_with_carry carry x y))%prod
          + (pi_2 (UInt32.add_with_carry carry x y))%prod)%b0
  := UInt32.conversion.carry.

Definition data_machine_all_delivers_uint32_addition
  : forall (x : UInt32) (y : UInt32),
      (UInt32.convert.into.b0 (x + y)%uint32 = (x + y) %. UInt32.modulus)%b0
  := UInt32.conversion.addition.

Definition data_machine_all_delivers_uint32_multiplication
  : forall (x : UInt32) (y : UInt32),
      (UInt32.convert.into.b0 (x * y)%uint32 = (x * y) %. UInt32.modulus)%b0
  := UInt32.conversion.multiplication.

Definition data_machine_all_delivers_uint32_negation
  : forall (x : UInt32),
      (((- x)%uint32 + x) %. UInt32.modulus = 0)%b0
  := UInt32.conversion.negation.

Definition data_machine_all_delivers_uint32_left_shift
  : forall (x : UInt32) (k : Nat0),
      (UInt32.convert.into.b0 (UInt32.shift_left x k)
        = Bin0.shift_left x k %. UInt32.modulus)%b0
  := UInt32.conversion.left.shift.

Definition data_machine_all_delivers_uint32_right_shift
  : forall (x : UInt32) (k : Nat0),
      UInt32.convert.into.b0 (UInt32.shift_right x k) = Bin0.shift_right x k
  := UInt32.conversion.right.shift.

Definition data_machine_all_delivers_uint32_section
  : forall (x : UInt32), UInt32.convert.from.b0 (UInt32.convert.into.b0 x) = x
  := UInt32.conversion.section.

Definition data_machine_all_computes_uint32_value
  : UInt32.convert.into.b0 3000000000%uint32 = 10110010110100000101111000000000%b0
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint32_convert_into_b_signed
  : UInt32.convert.into.b_signed 3000000000%uint32 = 10110010110100000101111000000000%b_signed
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint32_distributivity
  : forall (x : UInt32) (y : UInt32) (z : UInt32),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%uint32
  := UInt32.multiplication.distributivity.over.addition.

Definition data_machine_all_computes_uint32_reduction
  : UInt32.convert.from.b0 100000000000000000001000101110000%b0 = 4464%uint32
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint32_multiplication
  : (70000 * 70000 = 605032704)%uint32
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint32_negation
  : (- UInt32.One = 4294967295)%uint32
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint32_carry_out
  : (pi_1 (UInt32.add_with_carry 0 4294967295 1))%prod = 1%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint32_comparison
  : UInt32.compare 65535 65536 = Comparison.Lt
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint32_division
  : forall (x : UInt32) (y : UInt32) (d : Bin),
      UInt32.convert.into.b0 y = Bin0.Positive d
      -> Option.map UInt32.convert.into.b0 (x /. y)%uint32 = Some (x /. d)%b0
  := UInt32.conversion.division.

Definition data_machine_all_delivers_uint32_modulo
  : forall (x : UInt32) (y : UInt32) (d : Bin),
      UInt32.convert.into.b0 y = Bin0.Positive d
      -> Option.map UInt32.convert.into.b0 (x %. y)%uint32 = Some (x %. d)%b0
  := UInt32.conversion.modulo.

Definition data_machine_all_delivers_uint32_signed_bin_section
  : forall (x : UInt32), UInt32.convert.from.b_signed (UInt32.convert.into.b_signed x) = x
  := UInt32.conversion.signed_bin.section.

Definition data_machine_all_computes_uint32_division
  : (4000000000 /. 7)%uint32 = Some 571428571%uint32
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint32_modulo
  : (4000000000 %. 7)%uint32 = Some 3%uint32
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint32_division_by_zero
  : (4000000000 /. 0)%uint32 = None
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint32_convert_from_b_signed
  : UInt32.convert.from.b_signed (-1)%b_signed = 4294967295%uint32
  := Identity.reflexivity _.

Definition data_machine_all_reads_uint32_literal_hexadecimal
  : 0xFFFFFFFF%uint32
    = UInt32.introduction
        (Byte.flip Byte.Zero) (Byte.flip Byte.Zero) (Byte.flip Byte.Zero) (Byte.flip Byte.Zero)
  := Identity.reflexivity _.

Definition data_machine_all_reads_uint32_literal_arithmetic
  : (4000000000 + 300000000 = 5032704)%uint32
  := Identity.reflexivity _.

Fail Definition data_machine_all_refuses_uint32_literal_large
  : UInt32
  := 4294967296%uint32.

Fail Definition data_machine_all_refuses_uint32_literal_long
  : UInt32
  := 99999999999999999999%uint32.

Definition data_machine_all_computes_uint32_convert_into_word
  : UInt32.convert.into.word Endian.Little 0x12345678 = 0x12345678%word
    /\ UInt32.convert.into.word Endian.Big 0x12345678 = 0x12345678%word_big
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_computes_uint32_convert_from_word
  : UInt32.convert.from.word 0x12345678%word_big = 0x12345678%uint32
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint32_word_retraction
  : forall (w : Word), UInt32.convert.into.word (Word.endian w) (UInt32.convert.from.word w) = w
  := UInt32.conversion.word.retraction.

Definition data_machine_all_delivers_uint32_word_section
  : forall (e : Endian) (x : UInt32), UInt32.convert.from.word (UInt32.convert.into.word e x) = x
  := UInt32.conversion.word.section.

Theorem data_machine_all_delivers_coercion_uint32_to_bin0
  : forall (x : UInt32),
      Bin0.add x x = Bin0.add (UInt32.convert.into.b0 x) (UInt32.convert.into.b0 x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_uint32_to_nat0
  : forall (x : UInt32), Nat0.add x x = Nat0.add (UInt32.convert.into.nat0 x) (UInt32.convert.into.nat0 x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_uint32_to_integer
  : forall (x : UInt32),
      Integer.negate x = Integer.negate (Integer.convert.from.nat0 (UInt32.convert.into.nat0 x)).
Proof.
  intro x.
  quod idem est.
Qed.

Definition data_machine_all_delivers_int32
  : Int32
  := Int32.One.

Definition data_machine_all_computes_int32_modulus
  : Int32.modulus = 100000000000000000000000000000000%b
  := Identity.reflexivity _.

Definition data_machine_all_delivers_int32_addition
  : forall (x : Int32) (y : Int32),
      (pi_1 (Int32.add_with_overflow x y))%prod = 0%bit ->
      Int32.convert.into.b_signed (x + y)%int32 = (x + y)%b_signed
  := Int32.conversion.addition.

Definition data_machine_all_delivers_int32_section
  : forall (x : Int32), Int32.convert.from.b_signed (Int32.convert.into.b_signed x) = x
  := Int32.conversion.section.

Definition data_machine_all_delivers_int32_reinterpretation_section
  : forall (x : Int32), Int32.convert.from.b0 (Int32.unsigned_value x) = x
  := Int32.reinterpretation.section.

Definition data_machine_all_computes_int32_value
  : Int32.convert.into.b_signed (-1000000)%int32 = (-11110100001001000000)%b_signed
  := Identity.reflexivity _.

Definition data_machine_all_computes_int32_convert_from_b_signed
  : Int32.convert.from.b_signed 10110010110100000101111000000000%b_signed = (-1294967296)%int32
  := Identity.reflexivity _.

Definition data_machine_all_delivers_int32_division_positive
  : forall (x : Int32) (y : Int32) (d : Bin),
      Int32.convert.into.b_signed y = SignedBin.Positive d -> Option.map Int32.convert.into.b_signed (x /. y)%int32 = Some (x /. d)%b_signed
  := Int32.conversion.division.positive.

Definition data_machine_all_delivers_int32_division_negative
  : forall (x : Int32) (y : Int32) (d : Bin),
      Int32.convert.into.b_signed y = SignedBin.Negative d
      -> ~ (Int32.convert.into.b_signed x = (-10000000000000000000000000000000)%b_signed /\ d = Bin.One)
      -> Option.map Int32.convert.into.b_signed (x /. y)%int32 = Some (SignedBin.negate (x /. d)%b_signed)
  := Int32.conversion.division.negative.

Definition data_machine_all_delivers_int32_retraction_nonnegative
  : forall (n : Bin0),
      (n < 10000000000000000000000000000000)%b0
      -> Int32.convert.into.b_signed (Int32.convert.from.b_signed (SignedBin.convert.from.b0 n)) = SignedBin.convert.from.b0 n
  := Int32.conversion.retraction.nonnegative.

Definition data_machine_all_delivers_int32_retraction_negative
  : forall (p : Bin),
      (p <= 10000000000000000000000000000000)%b0
      -> Int32.convert.into.b_signed (Int32.convert.from.b_signed (SignedBin.Negative p)) = SignedBin.Negative p
  := Int32.conversion.retraction.negative.

Definition data_machine_all_computes_int32_division
  : ((-2000000000) /. 3)%int32 = Some (-666666666)%int32
  := Identity.reflexivity _.

Definition data_machine_all_computes_int32_division_by_negative
  : (2000000000 /. (-3))%int32 = Some (-666666666)%int32
  := Identity.reflexivity _.

Definition data_machine_all_computes_int32_division_overflow
  : ((-2147483648) /. (-1))%int32 = Some (-2147483648)%int32
  := Identity.reflexivity _.

Definition data_machine_all_computes_int32_division_by_zero
  : (1000 /. 0)%int32 = None
  := Identity.reflexivity _.

Definition data_machine_all_delivers_int32_distributivity
  : forall (x : Int32) (y : Int32) (z : Int32),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%int32
  := Int32.multiplication.distributivity.over.addition.

Definition data_machine_all_reads_int32_literal_bounds
  : Int32.convert.into.b_signed (-2147483648)%int32 = (-10000000000000000000000000000000)%b_signed
    /\ Int32.convert.into.b_signed 2147483647%int32 = 1111111111111111111111111111111%b_signed
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_computes_int32_wrap
  : (2147483647 + 1 = -2147483648)%int32
  := Identity.reflexivity _.

Definition data_machine_all_computes_int32_overflow
  : (pi_1 (Int32.add_with_overflow 2147483647 1))%prod = 1%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_int32_no_overflow
  : (pi_1 (Int32.add_with_overflow 1000000 (-500000)))%prod = 0%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_int32_multiplication
  : ((-70000) * 70000 = -605032704)%int32
  := Identity.reflexivity _.

Definition data_machine_all_computes_int32_negation
  : (- (-2147483648) = -2147483648)%int32
  := Identity.reflexivity _.

Definition data_machine_all_computes_int32_signed_comparison
  : Int32.compare (-1) 1 = Comparison.Lt
  := Identity.reflexivity _.

Definition data_machine_all_computes_int32_arithmetic_shift
  : Int32.shift_right (-4) 1%n0 = (-2)%int32 /\ Int32.shift_right (-1) 31%n0 = (-1)%int32
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_reads_int32_literal_hexadecimal
  : 0x7FFFFFFF%int32 = 2147483647%int32
  := Identity.reflexivity _.

Definition data_machine_all_computes_int32_convert_from_integer
  : Int32.convert.from.integer (-1000) = (-1000)%int32
  := Identity.reflexivity _.

Fail Definition data_machine_all_refuses_int32_literal_large
  : Int32
  := 2147483648%int32.

Fail Definition data_machine_all_refuses_int32_literal_small
  : Int32
  := (-2147483649)%int32.

Definition data_machine_all_delivers_int32_word_retraction
  : forall (w : Word), Int32.convert.into.word (Word.endian w) (Int32.convert.from.word w) = w
  := Int32.conversion.word.retraction.

Definition data_machine_all_delivers_int32_word_section
  : forall (e : Endian) (x : Int32), Int32.convert.from.word (Int32.convert.into.word e x) = x
  := Int32.conversion.word.section.

Theorem data_machine_all_delivers_coercion_int32_to_bin
  : forall (x : Int32), SignedBin.negate x = SignedBin.negate (Int32.convert.into.b_signed x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_int32_to_integer
  : forall (x : Int32), Integer.negate x = Integer.negate (Int32.convert.into.integer x).
Proof.
  intro x.
  quod idem est.
Qed.

Definition data_machine_all_computes_word_reinterpretation
  : Int32.convert.from.word (UInt32.convert.into.word Endian.Big 4294967295) = (-1)%int32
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

Definition data_machine_all_delivers_uint64
  : UInt64
  := UInt64.One.

Definition data_machine_all_computes_uint64_modulus
  : UInt64.modulus = 10000000000000000000000000000000000000000000000000000000000000000%b
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint64_carry
  : forall (carry : Bit) (x : UInt64) (y : UInt64),
      (Bit.convert.into.b0 carry + x + y
        = UInt64.modulus * Bit.convert.into.b0 (pi_1 (UInt64.add_with_carry carry x y))%prod
          + (pi_2 (UInt64.add_with_carry carry x y))%prod)%b0
  := UInt64.conversion.carry.

Definition data_machine_all_delivers_uint64_addition
  : forall (x : UInt64) (y : UInt64),
      (UInt64.convert.into.b0 (x + y)%uint64 = (x + y) %. UInt64.modulus)%b0
  := UInt64.conversion.addition.

Definition data_machine_all_delivers_uint64_multiplication
  : forall (x : UInt64) (y : UInt64),
      (UInt64.convert.into.b0 (x * y)%uint64 = (x * y) %. UInt64.modulus)%b0
  := UInt64.conversion.multiplication.

Definition data_machine_all_delivers_uint64_negation
  : forall (x : UInt64),
      (((- x)%uint64 + x) %. UInt64.modulus = 0)%b0
  := UInt64.conversion.negation.

Definition data_machine_all_delivers_uint64_left_shift
  : forall (x : UInt64) (k : Nat0),
      (UInt64.convert.into.b0 (UInt64.shift_left x k)
        = Bin0.shift_left x k %. UInt64.modulus)%b0
  := UInt64.conversion.left.shift.

Definition data_machine_all_delivers_uint64_right_shift
  : forall (x : UInt64) (k : Nat0),
      UInt64.convert.into.b0 (UInt64.shift_right x k) = Bin0.shift_right x k
  := UInt64.conversion.right.shift.

Definition data_machine_all_delivers_uint64_section
  : forall (x : UInt64), UInt64.convert.from.b0 (UInt64.convert.into.b0 x) = x
  := UInt64.conversion.section.

Definition data_machine_all_computes_uint64_value
  : UInt64.convert.into.b0 10000000000000000000%uint64
    = 1000101011000111001000110000010010001001111010000000000000000000%b0
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint64_convert_into_b_signed
  : UInt64.convert.into.b_signed 10000000000000000000%uint64
    = 1000101011000111001000110000010010001001111010000000000000000000%b_signed
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint64_distributivity
  : forall (x : UInt64) (y : UInt64) (z : UInt64),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%uint64
  := UInt64.multiplication.distributivity.over.addition.

Definition data_machine_all_computes_uint64_reduction
  : UInt64.convert.from.b0
      10000000000000000000000000000000000000000000000000001000101110000%b0
    = 4464%uint64
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint64_multiplication
  : (5000000000 * 5000000000 = 6553255926290448384)%uint64
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint64_negation
  : (- UInt64.One = 18446744073709551615)%uint64
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint64_carry_out
  : (pi_1 (UInt64.add_with_carry 0 18446744073709551615 1))%prod = 1%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint64_comparison
  : UInt64.compare 4294967295 4294967296 = Comparison.Lt
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint64_division
  : forall (x : UInt64) (y : UInt64) (d : Bin),
      UInt64.convert.into.b0 y = Bin0.Positive d
      -> Option.map UInt64.convert.into.b0 (x /. y)%uint64 = Some (x /. d)%b0
  := UInt64.conversion.division.

Definition data_machine_all_delivers_uint64_modulo
  : forall (x : UInt64) (y : UInt64) (d : Bin),
      UInt64.convert.into.b0 y = Bin0.Positive d
      -> Option.map UInt64.convert.into.b0 (x %. y)%uint64 = Some (x %. d)%b0
  := UInt64.conversion.modulo.

Definition data_machine_all_delivers_uint64_signed_bin_section
  : forall (x : UInt64), UInt64.convert.from.b_signed (UInt64.convert.into.b_signed x) = x
  := UInt64.conversion.signed_bin.section.

Definition data_machine_all_computes_uint64_division
  : (18446744073709551615 /. 4294967297)%uint64 = Some 4294967295%uint64
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint64_modulo
  : (18446744073709551615 %. 1000)%uint64 = Some 615%uint64
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint64_division_by_zero
  : (18446744073709551615 /. 0)%uint64 = None
  := Identity.reflexivity _.

Definition data_machine_all_computes_uint64_convert_from_b_signed
  : UInt64.convert.from.b_signed (-1)%b_signed = 18446744073709551615%uint64
  := Identity.reflexivity _.

Definition data_machine_all_reads_uint64_literal_hexadecimal
  : 0xFFFFFFFFFFFFFFFF%uint64
    = UInt64.introduction
        (Byte.flip Byte.Zero) (Byte.flip Byte.Zero) (Byte.flip Byte.Zero) (Byte.flip Byte.Zero)
        (Byte.flip Byte.Zero) (Byte.flip Byte.Zero) (Byte.flip Byte.Zero) (Byte.flip Byte.Zero)
  := Identity.reflexivity _.

Definition data_machine_all_reads_uint64_literal_arithmetic
  : (10000000000000000000 + 10000000000000000000 = 1553255926290448384)%uint64
  := Identity.reflexivity _.

Fail Definition data_machine_all_refuses_uint64_literal_large
  : UInt64
  := 18446744073709551616%uint64.

Fail Definition data_machine_all_refuses_uint64_literal_long
  : UInt64
  := 999999999999999999999999%uint64.

Definition data_machine_all_computes_uint64_convert_into_dword
  : UInt64.convert.into.dword Endian.Little 0x0123456789ABCDEF = 0x0123456789ABCDEF%dword
    /\ UInt64.convert.into.dword Endian.Big 0x0123456789ABCDEF = 0x0123456789ABCDEF%dword_big
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_computes_uint64_convert_from_dword
  : UInt64.convert.from.dword 0x0123456789ABCDEF%dword_big = 0x0123456789ABCDEF%uint64
  := Identity.reflexivity _.

Definition data_machine_all_delivers_uint64_dword_retraction
  : forall (w : DWord), UInt64.convert.into.dword (DWord.endian w) (UInt64.convert.from.dword w) = w
  := UInt64.conversion.dword.retraction.

Definition data_machine_all_delivers_uint64_dword_section
  : forall (e : Endian) (x : UInt64), UInt64.convert.from.dword (UInt64.convert.into.dword e x) = x
  := UInt64.conversion.dword.section.

Theorem data_machine_all_delivers_coercion_uint64_to_bin0
  : forall (x : UInt64),
      Bin0.add x x = Bin0.add (UInt64.convert.into.b0 x) (UInt64.convert.into.b0 x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_uint64_to_nat0
  : forall (x : UInt64), Nat0.add x x = Nat0.add (UInt64.convert.into.nat0 x) (UInt64.convert.into.nat0 x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_uint64_to_integer
  : forall (x : UInt64),
      Integer.negate x = Integer.negate (Integer.convert.from.nat0 (UInt64.convert.into.nat0 x)).
Proof.
  intro x.
  quod idem est.
Qed.

Definition data_machine_all_delivers_int64
  : Int64
  := Int64.One.

Definition data_machine_all_computes_int64_modulus
  : Int64.modulus = 10000000000000000000000000000000000000000000000000000000000000000%b
  := Identity.reflexivity _.

Definition data_machine_all_delivers_int64_addition
  : forall (x : Int64) (y : Int64),
      (pi_1 (Int64.add_with_overflow x y))%prod = 0%bit ->
      Int64.convert.into.b_signed (x + y)%int64 = (x + y)%b_signed
  := Int64.conversion.addition.

Definition data_machine_all_delivers_int64_section
  : forall (x : Int64), Int64.convert.from.b_signed (Int64.convert.into.b_signed x) = x
  := Int64.conversion.section.

Definition data_machine_all_delivers_int64_reinterpretation_section
  : forall (x : Int64), Int64.convert.from.b0 (Int64.unsigned_value x) = x
  := Int64.reinterpretation.section.

Definition data_machine_all_computes_int64_value
  : Int64.convert.into.b_signed (-1000000000000)%int64 = (-1110100011010100101001010001000000000000)%b_signed
  := Identity.reflexivity _.

Definition data_machine_all_computes_int64_convert_from_b_signed
  : Int64.convert.from.b_signed 1000101011000111001000110000010010001001111010000000000000000000%b_signed
    = (-8446744073709551616)%int64
  := Identity.reflexivity _.

Definition data_machine_all_delivers_int64_division_positive
  : forall (x : Int64) (y : Int64) (d : Bin),
      Int64.convert.into.b_signed y = SignedBin.Positive d -> Option.map Int64.convert.into.b_signed (x /. y)%int64 = Some (x /. d)%b_signed
  := Int64.conversion.division.positive.

Definition data_machine_all_delivers_int64_division_negative
  : forall (x : Int64) (y : Int64) (d : Bin),
      Int64.convert.into.b_signed y = SignedBin.Negative d
      -> ~ (Int64.convert.into.b_signed x = (-1000000000000000000000000000000000000000000000000000000000000000)%b_signed
            /\ d = Bin.One)
      -> Option.map Int64.convert.into.b_signed (x /. y)%int64 = Some (SignedBin.negate (x /. d)%b_signed)
  := Int64.conversion.division.negative.

Definition data_machine_all_delivers_int64_retraction_nonnegative
  : forall (n : Bin0),
      (n < 1000000000000000000000000000000000000000000000000000000000000000)%b0
      -> Int64.convert.into.b_signed (Int64.convert.from.b_signed (SignedBin.convert.from.b0 n)) = SignedBin.convert.from.b0 n
  := Int64.conversion.retraction.nonnegative.

Definition data_machine_all_delivers_int64_retraction_negative
  : forall (p : Bin),
      (p <= 1000000000000000000000000000000000000000000000000000000000000000)%b0
      -> Int64.convert.into.b_signed (Int64.convert.from.b_signed (SignedBin.Negative p)) = SignedBin.Negative p
  := Int64.conversion.retraction.negative.

Definition data_machine_all_computes_int64_division
  : ((-9000000000000000000) /. 7)%int64 = Some (-1285714285714285714)%int64
  := Identity.reflexivity _.

Definition data_machine_all_computes_int64_division_by_negative
  : (9000000000000000000 /. (-7))%int64 = Some (-1285714285714285714)%int64
  := Identity.reflexivity _.

Definition data_machine_all_computes_int64_division_overflow
  : ((-9223372036854775808) /. (-1))%int64 = Some (-9223372036854775808)%int64
  := Identity.reflexivity _.

Definition data_machine_all_computes_int64_division_by_zero
  : (1000 /. 0)%int64 = None
  := Identity.reflexivity _.

Definition data_machine_all_delivers_int64_distributivity
  : forall (x : Int64) (y : Int64) (z : Int64),
      (x * (y + z) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%int64
  := Int64.multiplication.distributivity.over.addition.

Definition data_machine_all_reads_int64_literal_bounds
  : Int64.convert.into.b_signed (-9223372036854775808)%int64
      = (-1000000000000000000000000000000000000000000000000000000000000000)%b_signed
    /\ Int64.convert.into.b_signed 9223372036854775807%int64
      = 111111111111111111111111111111111111111111111111111111111111111%b_signed
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_computes_int64_wrap
  : (9223372036854775807 + 1 = -9223372036854775808)%int64
  := Identity.reflexivity _.

Definition data_machine_all_computes_int64_overflow
  : (pi_1 (Int64.add_with_overflow 9223372036854775807 1))%prod = 1%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_int64_no_overflow
  : (pi_1 (Int64.add_with_overflow 1000000000000 (-500000000000)))%prod = 0%bit
  := Identity.reflexivity _.

Definition data_machine_all_computes_int64_multiplication
  : ((-5000000000) * 5000000000 = -6553255926290448384)%int64
  := Identity.reflexivity _.

Definition data_machine_all_computes_int64_negation
  : (- (-9223372036854775808) = -9223372036854775808)%int64
  := Identity.reflexivity _.

Definition data_machine_all_computes_int64_signed_comparison
  : Int64.compare (-1) 1 = Comparison.Lt
  := Identity.reflexivity _.

Definition data_machine_all_computes_int64_arithmetic_shift
  : Int64.shift_right (-4) 1%n0 = (-2)%int64 /\ Int64.shift_right (-1) 63%n0 = (-1)%int64
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_reads_int64_literal_hexadecimal
  : 0x7FFFFFFFFFFFFFFF%int64 = 9223372036854775807%int64
  := Identity.reflexivity _.

Definition data_machine_all_computes_int64_convert_from_integer
  : Int64.convert.from.integer (-1000) = (-1000)%int64
  := Identity.reflexivity _.

Fail Definition data_machine_all_refuses_int64_literal_large
  : Int64
  := 9223372036854775808%int64.

Fail Definition data_machine_all_refuses_int64_literal_small
  : Int64
  := (-9223372036854775809)%int64.

Definition data_machine_all_delivers_int64_dword_retraction
  : forall (w : DWord), Int64.convert.into.dword (DWord.endian w) (Int64.convert.from.dword w) = w
  := Int64.conversion.dword.retraction.

Definition data_machine_all_delivers_int64_dword_section
  : forall (e : Endian) (x : Int64), Int64.convert.from.dword (Int64.convert.into.dword e x) = x
  := Int64.conversion.dword.section.

Theorem data_machine_all_delivers_coercion_int64_to_bin
  : forall (x : Int64), SignedBin.negate x = SignedBin.negate (Int64.convert.into.b_signed x).
Proof.
  intro x.
  quod idem est.
Qed.

Theorem data_machine_all_delivers_coercion_int64_to_integer
  : forall (x : Int64), Integer.negate x = Integer.negate (Int64.convert.into.integer x).
Proof.
  intro x.
  quod idem est.
Qed.

Definition data_machine_all_computes_dword_reinterpretation
  : Int64.convert.from.dword (UInt64.convert.into.dword Endian.Big 18446744073709551615) = (-1)%int64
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

Definition data_machine_all_delivers_uint8_comparable
  : forall (x : UInt8) (y : UInt8), (x < y)%uint8 \/ x = y \/ (y < x)%uint8
  := Comparable.order.strict.trichotomy.

Definition data_machine_all_delivers_uint16_comparable
  : forall (x : UInt16) (y : UInt16), (x < y)%uint16 \/ x = y \/ (y < x)%uint16
  := Comparable.order.strict.trichotomy.

Definition data_machine_all_delivers_uint32_comparable
  : forall (x : UInt32) (y : UInt32), (x < y)%uint32 \/ x = y \/ (y < x)%uint32
  := Comparable.order.strict.trichotomy.

Definition data_machine_all_delivers_uint64_comparable
  : forall (x : UInt64) (y : UInt64), (x < y)%uint64 \/ x = y \/ (y < x)%uint64
  := Comparable.order.strict.trichotomy.

Definition data_machine_all_delivers_int8_comparable
  : forall (x : Int8) (y : Int8), (x < y)%int8 \/ x = y \/ (y < x)%int8
  := Comparable.order.strict.trichotomy.

Definition data_machine_all_delivers_int16_comparable
  : forall (x : Int16) (y : Int16), (x < y)%int16 \/ x = y \/ (y < x)%int16
  := Comparable.order.strict.trichotomy.

Definition data_machine_all_delivers_int32_comparable
  : forall (x : Int32) (y : Int32), (x < y)%int32 \/ x = y \/ (y < x)%int32
  := Comparable.order.strict.trichotomy.

Definition data_machine_all_delivers_int64_comparable
  : forall (x : Int64) (y : Int64), (x < y)%int64 \/ x = y \/ (y < x)%int64
  := Comparable.order.strict.trichotomy.

Definition data_machine_all_computes_uint8_subtraction
  : (3 - 5)%uint8 = UInt8.negate 2%uint8 /\ ((10 - 3) - 2)%uint8 = 5%uint8
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_delivers_uint8_subtraction_specification
  : forall (x : UInt8) (y : UInt8), (x - y = x + (- y))%uint8
  := UInt8.subtraction.specification.

Definition data_machine_all_delivers_uint8_subtraction_inversion_addition
  : forall (x : UInt8) (y : UInt8), ((x + y) - y = x)%uint8
  := UInt8.subtraction.inversion.addition.

Definition data_machine_all_delivers_uint8_addition_inversion_subtraction
  : forall (x : UInt8) (y : UInt8), ((x - y) + y = x)%uint8
  := UInt8.addition.inversion.subtraction.

Definition data_machine_all_delivers_uint8_subtraction_right_identity
  : forall (x : UInt8), (x - UInt8.Zero = x)%uint8
  := UInt8.subtraction.right.identity.

Definition data_machine_all_delivers_uint8_subtraction_annihilation
  : forall (x : UInt8), (x - x = UInt8.Zero)%uint8
  := UInt8.subtraction.annihilation.

Definition data_machine_all_computes_uint16_subtraction
  : (3 - 5)%uint16 = UInt16.negate 2%uint16 /\ ((10 - 3) - 2)%uint16 = 5%uint16
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_delivers_uint16_subtraction_specification
  : forall (x : UInt16) (y : UInt16), (x - y = x + (- y))%uint16
  := UInt16.subtraction.specification.

Definition data_machine_all_delivers_uint16_subtraction_inversion_addition
  : forall (x : UInt16) (y : UInt16), ((x + y) - y = x)%uint16
  := UInt16.subtraction.inversion.addition.

Definition data_machine_all_delivers_uint16_addition_inversion_subtraction
  : forall (x : UInt16) (y : UInt16), ((x - y) + y = x)%uint16
  := UInt16.addition.inversion.subtraction.

Definition data_machine_all_delivers_uint16_subtraction_right_identity
  : forall (x : UInt16), (x - UInt16.Zero = x)%uint16
  := UInt16.subtraction.right.identity.

Definition data_machine_all_delivers_uint16_subtraction_annihilation
  : forall (x : UInt16), (x - x = UInt16.Zero)%uint16
  := UInt16.subtraction.annihilation.

Definition data_machine_all_computes_uint32_subtraction
  : (3 - 5)%uint32 = UInt32.negate 2%uint32 /\ ((10 - 3) - 2)%uint32 = 5%uint32
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_delivers_uint32_subtraction_specification
  : forall (x : UInt32) (y : UInt32), (x - y = x + (- y))%uint32
  := UInt32.subtraction.specification.

Definition data_machine_all_delivers_uint32_subtraction_inversion_addition
  : forall (x : UInt32) (y : UInt32), ((x + y) - y = x)%uint32
  := UInt32.subtraction.inversion.addition.

Definition data_machine_all_delivers_uint32_addition_inversion_subtraction
  : forall (x : UInt32) (y : UInt32), ((x - y) + y = x)%uint32
  := UInt32.addition.inversion.subtraction.

Definition data_machine_all_delivers_uint32_subtraction_right_identity
  : forall (x : UInt32), (x - UInt32.Zero = x)%uint32
  := UInt32.subtraction.right.identity.

Definition data_machine_all_delivers_uint32_subtraction_annihilation
  : forall (x : UInt32), (x - x = UInt32.Zero)%uint32
  := UInt32.subtraction.annihilation.

Definition data_machine_all_computes_uint64_subtraction
  : (3 - 5)%uint64 = UInt64.negate 2%uint64 /\ ((10 - 3) - 2)%uint64 = 5%uint64
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_delivers_uint64_subtraction_specification
  : forall (x : UInt64) (y : UInt64), (x - y = x + (- y))%uint64
  := UInt64.subtraction.specification.

Definition data_machine_all_delivers_uint64_subtraction_inversion_addition
  : forall (x : UInt64) (y : UInt64), ((x + y) - y = x)%uint64
  := UInt64.subtraction.inversion.addition.

Definition data_machine_all_delivers_uint64_addition_inversion_subtraction
  : forall (x : UInt64) (y : UInt64), ((x - y) + y = x)%uint64
  := UInt64.addition.inversion.subtraction.

Definition data_machine_all_delivers_uint64_subtraction_right_identity
  : forall (x : UInt64), (x - UInt64.Zero = x)%uint64
  := UInt64.subtraction.right.identity.

Definition data_machine_all_delivers_uint64_subtraction_annihilation
  : forall (x : UInt64), (x - x = UInt64.Zero)%uint64
  := UInt64.subtraction.annihilation.

Definition data_machine_all_computes_int8_subtraction
  : (3 - 5)%int8 = (-2)%int8 /\ ((10 - 3) - 2)%int8 = 5%int8
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_delivers_int8_subtraction_specification
  : forall (x : Int8) (y : Int8), (x - y = x + (- y))%int8
  := Int8.subtraction.specification.

Definition data_machine_all_delivers_int8_subtraction_inversion_addition
  : forall (x : Int8) (y : Int8), ((x + y) - y = x)%int8
  := Int8.subtraction.inversion.addition.

Definition data_machine_all_delivers_int8_addition_inversion_subtraction
  : forall (x : Int8) (y : Int8), ((x - y) + y = x)%int8
  := Int8.addition.inversion.subtraction.

Definition data_machine_all_delivers_int8_subtraction_right_identity
  : forall (x : Int8), (x - Int8.Zero = x)%int8
  := Int8.subtraction.right.identity.

Definition data_machine_all_delivers_int8_subtraction_annihilation
  : forall (x : Int8), (x - x = Int8.Zero)%int8
  := Int8.subtraction.annihilation.

Definition data_machine_all_computes_int16_subtraction
  : (3 - 5)%int16 = (-2)%int16 /\ ((10 - 3) - 2)%int16 = 5%int16
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_delivers_int16_subtraction_specification
  : forall (x : Int16) (y : Int16), (x - y = x + (- y))%int16
  := Int16.subtraction.specification.

Definition data_machine_all_delivers_int16_subtraction_inversion_addition
  : forall (x : Int16) (y : Int16), ((x + y) - y = x)%int16
  := Int16.subtraction.inversion.addition.

Definition data_machine_all_delivers_int16_addition_inversion_subtraction
  : forall (x : Int16) (y : Int16), ((x - y) + y = x)%int16
  := Int16.addition.inversion.subtraction.

Definition data_machine_all_delivers_int16_subtraction_right_identity
  : forall (x : Int16), (x - Int16.Zero = x)%int16
  := Int16.subtraction.right.identity.

Definition data_machine_all_delivers_int16_subtraction_annihilation
  : forall (x : Int16), (x - x = Int16.Zero)%int16
  := Int16.subtraction.annihilation.

Definition data_machine_all_computes_int32_subtraction
  : (3 - 5)%int32 = (-2)%int32 /\ ((10 - 3) - 2)%int32 = 5%int32
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_delivers_int32_subtraction_specification
  : forall (x : Int32) (y : Int32), (x - y = x + (- y))%int32
  := Int32.subtraction.specification.

Definition data_machine_all_delivers_int32_subtraction_inversion_addition
  : forall (x : Int32) (y : Int32), ((x + y) - y = x)%int32
  := Int32.subtraction.inversion.addition.

Definition data_machine_all_delivers_int32_addition_inversion_subtraction
  : forall (x : Int32) (y : Int32), ((x - y) + y = x)%int32
  := Int32.addition.inversion.subtraction.

Definition data_machine_all_delivers_int32_subtraction_right_identity
  : forall (x : Int32), (x - Int32.Zero = x)%int32
  := Int32.subtraction.right.identity.

Definition data_machine_all_delivers_int32_subtraction_annihilation
  : forall (x : Int32), (x - x = Int32.Zero)%int32
  := Int32.subtraction.annihilation.

Definition data_machine_all_computes_int64_subtraction
  : (3 - 5)%int64 = (-2)%int64 /\ ((10 - 3) - 2)%int64 = 5%int64
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_machine_all_delivers_int64_subtraction_specification
  : forall (x : Int64) (y : Int64), (x - y = x + (- y))%int64
  := Int64.subtraction.specification.

Definition data_machine_all_delivers_int64_subtraction_inversion_addition
  : forall (x : Int64) (y : Int64), ((x + y) - y = x)%int64
  := Int64.subtraction.inversion.addition.

Definition data_machine_all_delivers_int64_addition_inversion_subtraction
  : forall (x : Int64) (y : Int64), ((x - y) + y = x)%int64
  := Int64.addition.inversion.subtraction.

Definition data_machine_all_delivers_int64_subtraction_right_identity
  : forall (x : Int64), (x - Int64.Zero = x)%int64
  := Int64.subtraction.right.identity.

Definition data_machine_all_delivers_int64_subtraction_annihilation
  : forall (x : Int64), (x - x = Int64.Zero)%int64
  := Int64.subtraction.annihilation.
