(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Umbrella for [JW.Coding.Machine]: re-exports the machine units, so a client
 * imports them with [From JW Require Import Coding.Machine.All].
 *
 * A machine unit is a value of fixed width, the shape a machine stores and
 * moves. [Bit] is one binary digit, [Byte] eight, [Word.W16] sixteen, [Word.W32]
 * thirty-two, [Word.W64] sixty-four, [Word.W128] a hundred and twenty-eight, [U8]
 * a [Byte] read as a number from 0 to 255, [I8] a [Byte] read in two's
 * complement, from -128 to 127, [U16] two [Byte]s read as a number from 0
 * to 65535, [I16] two [Byte]s read in two's complement, from -32768 to
 * 32767, [U32] four [Byte]s read as a number from 0 to 4294967295,
 * [I32] four [Byte]s read in two's complement, from -2147483648 to
 * 2147483647, [U64] eight [Byte]s read as a number from 0 to
 * 18446744073709551615, and [I64] eight [Byte]s read in two's complement,
 * from -9223372036854775808 to 9223372036854775807.
 *)
(* The modules below only [Import] [Core.All], so the open scope reaches a
 * client of this umbrella only from here.
 *)
From JW Require Export Core.All.

(* An umbrella exports every type the interfaces under it name: [Bool] for
 * [Bit.convert.from.bool] and [Bit.convert.into.bool], [Nat] and [Nat0] for the counts of the
 * shifts and rotations, [Bin], [Bin0] and [SignedBin] for the values,
 * [Nat0] and [Integer] for the values read in unary, [Product] for the
 * carry, the borrow and the overflow, [Comparison] for [compare], [Numeral]
 * and [Option] for the literals, [List] for the bytes of a word, [Endian]
 * for the order they are laid out in, [Ordered] for the instance each
 * integer's order is.
 *)
From JW Require Export Types.Base.Bool.
From JW Require Export Types.Base.Comparison.
From JW Require Export Types.Collection.List.
From JW Require Export Types.Former.Option.
From JW Require Export Types.Former.Product.
From JW Require Export Types.Literal.Numeral.
From JW Require Export Types.Number.Binary.Bin.
From JW Require Export Types.Number.Binary.Bin0.
From JW Require Export Types.Number.Binary.SignedBin.
From JW Require Export Types.Number.Integer.
From JW Require Export Types.Number.Nat.
From JW Require Export Types.Number.Nat0.
From JW Require Export Types.Typeclass.Ordered.

From JW Require Export Coding.Machine.Bit.
From JW Require Export Coding.Machine.Byte.
From JW Require Export Coding.Machine.Endian.
From JW Require Export Coding.Machine.Modular.
From JW Require Export Coding.Machine.Signed.
From JW Require Export Coding.Machine.Signed.I16.
From JW Require Export Coding.Machine.Signed.I32.
From JW Require Export Coding.Machine.Signed.I64.
From JW Require Export Coding.Machine.Signed.I8.
From JW Require Export Coding.Machine.Unsigned.
From JW Require Export Coding.Machine.Unsigned.U16.
From JW Require Export Coding.Machine.Unsigned.U32.
From JW Require Export Coding.Machine.Unsigned.U64.
From JW Require Export Coding.Machine.Unsigned.U8.
From JW Require Export Coding.Machine.Word.
From JW Require Export Coding.Machine.Word.ARM.
From JW Require Export Coding.Machine.Word.MIPS.
From JW Require Export Coding.Machine.Word.RISCV.
From JW Require Export Coding.Machine.Word.W128.
From JW Require Export Coding.Machine.Word.W16.
From JW Require Export Coding.Machine.Word.W32.
From JW Require Export Coding.Machine.Word.W64.
From JW Require Export Coding.Machine.Word.X86.
