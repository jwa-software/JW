(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The extraction plugin ships with Rocq in [Corelib], apart from its
 * standard library, so loading it brings in nothing but the command.
 *)
From Corelib Require Extraction.
From JW Require Import Data.All.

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
Extract Inductive JW.Data.Base.Bool.Bool.T       => "bool"   [ "true" "false" ].
Extract Inductive JW.Data.Former.Option.Option.T        => "option" [ "None" "Some" ].
Extract Inductive JW.Data.Former.Product.Product.T      => "( * )"  [ "(,)" ].
Extract Inductive JW.Data.Former.Result.Result.T        => "result" [ "Ok" "Error" ].
Extract Inductive JW.Data.Collection.List.List.T => "list"   [ "[]" "(::)" ].

(* Every module of [Data] that computes, into one file [JW.ml]: the proofs
 * are erased, so [Menge.Sorted.T] and [Map.Sorted.T] become the
 * [Tree.Avl.T] each holds.
 *)
Extraction "JW.ml"
  JW.Data.Base.Bool.Bool
  JW.Data.Base.Comparison.Comparison
  JW.Data.Base.Empty.Empty
  JW.Data.Base.Kleene3.Kleene3
  JW.Data.Base.Unit.Unit
  JW.Data.Calendar.Month.Month
  JW.Data.Calendar.Weekday.Weekday
  JW.Data.Calendar.Gregorian.Date.Date
  JW.Data.Calendar.Gregorian.IsoWeekDate.IsoWeekDate
  JW.Data.Typeclass.Comparable.Comparable
  JW.Data.Former.Coproduct.Coproduct
  JW.Data.Typeclass.Discernible.Discernible
  JW.Data.Former.Option.Option
  JW.Data.Derived.Power.Power
  JW.Data.Former.Product.Product
  JW.Data.Former.Result.Result
  JW.Data.Former.Sigma.Sigma
  JW.Data.Derived.Support.Support
  JW.Data.Number.Nat.Nat
  JW.Data.Number.Nat0.Nat0
  JW.Data.Number.Integer.Integer
  JW.Data.Number.Rational.Rational
  JW.Data.Literal.Numeral.Numeral
  JW.Data.Number.Binary.Bin.Bin
  JW.Data.Number.Binary.Bin0.Bin0
  JW.Data.Number.Binary.SignedBin.SignedBin
  JW.Data.Machine.Bit.Bit
  JW.Data.Machine.Byte.Byte
  JW.Data.Machine.Endian.Endian
  JW.Data.Machine.HWord.HWord
  JW.Data.Machine.Word.Word
  JW.Data.Machine.DWord.DWord
  JW.Data.Machine.QWord.QWord
  JW.Data.Machine.Unsigned.U8.U8
  JW.Data.Machine.Unsigned.U16.U16
  JW.Data.Machine.Unsigned.U32.U32
  JW.Data.Machine.Unsigned.U64.U64
  JW.Data.Machine.Signed.I8.I8
  JW.Data.Machine.Signed.I16.I16
  JW.Data.Machine.Signed.I32.I32
  JW.Data.Machine.Signed.I64.I64
  JW.Data.Collection.List.List
  JW.Data.Collection.NonEmptyList.NonEmptyList
  JW.Data.Collection.Tree.Tree
  JW.Data.Collection.Menge.Menge
  JW.Data.Collection.Map.Map
  JW.Data.Text.SourceByte.SourceByte
  JW.Data.Text.Ascii.Ascii
  JW.Data.Text.AsciiStr.AsciiStr
  JW.Data.Text.Utf8.Utf8
  JW.Data.Text.Utf8Str.Utf8Str
  JW.Data.Serialization.Json.Json.
