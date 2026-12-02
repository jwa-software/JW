(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The extraction plugin ships with Rocq in [Corelib], apart from its
 * standard library, so loading it brings in nothing but the command.
 *)
From Corelib Require Extraction.
From JW Require Import Coding.All.
From JW Require Import Types.All.

(* Each name below is a module, and also the prefix of the abbreviation of
 * the same name inside it, as [Bool.Bool]; extraction warns of the two
 * readings and takes the module, which is the one meant.
 *)
Set Warnings "-extraction-ambiguous-name".

(* The files land beside this one in the build directory, which is where dune
 * looks for them; extraction warns that it chose that directory by default.
 *)
Set Warnings "-extraction-default-directory".

Extraction Language OCaml.

(* Five types become their OCaml counterparts. Each mapping is trusted: the
 * constructors are paired with the OCaml ones by position, in the order the
 * [Inductive] declares them, and nothing checks the pairing. [Option]
 * declares [None] first. A wrong order for [Option], [Product] or [List]
 * fails to compile, the arities differing; for [Bool] it would compile and
 * swap [true] and [false], and for [Result] it would compile wherever the
 * value and the error share a type, both of which [extraction_test.ml] would
 * catch. [Result] takes its value type first and its error type second, as
 * OCaml's [('a, 'e) result] does.
 *)
Extract Inductive JW.Types.Base.Bool.Bool.T       => "bool"   [ "true" "false" ].
Extract Inductive JW.Types.Former.Option.Option.T        => "option" [ "None" "Some" ].
Extract Inductive JW.Types.Former.Product.Product.T      => "( * )"  [ "(,)" ].
Extract Inductive JW.Types.Former.Result.Result.T        => "result" [ "Ok" "Error" ].
Extract Inductive JW.Types.Collection.List.List.T => "list"   [ "[]" "(::)" ].

(* Every module of [Types] and [Coding] that computes, into one file
 * [JW.ml]: the proofs are erased, so [Menge.Sorted.T] and [Map.Sorted.T]
 * become the [Tree.Avl.T] each holds.
 *)
Extraction "JW.ml"
  JW.Types.Base.Bool.Bool
  JW.Types.Base.Comparison.Comparison
  JW.Types.Base.Empty.Empty
  JW.Types.Base.Kleene3.Kleene3
  JW.Types.Base.Unit.Unit
  JW.Coding.Calendar.Month.Month
  JW.Coding.Calendar.Weekday.Weekday
  JW.Coding.Calendar.Gregorian.Date.Date
  JW.Coding.Calendar.Gregorian.IsoWeekDate.IsoWeekDate
  JW.Types.Typeclass.Comparable.Comparable
  JW.Types.Former.Coproduct.Coproduct
  JW.Types.Former.Option.Option
  JW.Types.Typeclass.Ordered.Ordered
  JW.Types.Derived.Power.Power
  JW.Types.Former.Product.Product
  JW.Types.Former.Result.Result
  JW.Types.Former.Sigma.Sigma
  JW.Types.Derived.Support.Support
  JW.Types.Number.Nat.Nat
  JW.Types.Number.Nat0.Nat0
  JW.Types.Number.Integer.Integer
  JW.Types.Number.Rational.Rational
  JW.Types.Literal.DEC.Literal.DEC
  JW.Types.Literal.HEX.Literal.HEX
  JW.Types.Literal.Literal.Literal
  JW.Types.Number.Binary.Bin.Bin
  JW.Types.Number.Binary.Bin0.Bin0
  JW.Types.Number.Binary.SignedBin.SignedBin
  JW.Coding.Machine.Bit.Bit
  JW.Coding.Machine.Byte.Byte
  JW.Coding.Machine.Endian.Endian
  JW.Coding.Machine.Word.W16.Word.W16
  JW.Coding.Machine.Word.W32.Word.W32
  JW.Coding.Machine.Word.W64.Word.W64
  JW.Coding.Machine.Word.W128.Word.W128
  JW.Coding.Machine.Unsigned.U8.U8
  JW.Coding.Machine.Unsigned.U16.U16
  JW.Coding.Machine.Unsigned.U32.U32
  JW.Coding.Machine.Unsigned.U64.U64
  JW.Coding.Machine.Signed.I8.I8
  JW.Coding.Machine.Signed.I16.I16
  JW.Coding.Machine.Signed.I32.I32
  JW.Coding.Machine.Signed.I64.I64
  JW.Types.Collection.List.List
  JW.Types.Collection.NonEmptyList.NonEmptyList
  JW.Types.Collection.Tree.Tree
  JW.Types.Collection.Menge.Menge
  JW.Types.Collection.Map.Map
  JW.Coding.Text.SourceByte.SourceByte
  JW.Coding.Text.Ascii.Ascii
  JW.Coding.Text.AsciiStr.AsciiStr
  JW.Coding.Text.Utf8.Utf8
  JW.Coding.Text.Utf8Str.Utf8Str
  JW.Coding.Serialization.Json.Json.
