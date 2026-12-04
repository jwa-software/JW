(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* [Ascii] is a character of one byte, ASCII below 128 and Latin-1 above;
 * [Ascii.String] is a string of [Ascii] characters; [Utf8] is a Unicode
 * character, held as its UTF-8 bytes; [Utf8.String] is a string of [Utf8]
 * characters. A string literal arrives as the [Literal.Byte]s of its UTF-8
 * bytes.
 *)

From JW Require Export Core.All.

(* The types the text types name, so that a file that imports this umbrella
 * can write down what they take and return.
 *)
From JW Require Export Coding.Machine.Byte.
From JW Require Export Coding.Machine.Unsigned.U32.
From JW Require Export Coding.Machine.Unsigned.U8.
From JW Require Export Types.Base.Bool.
From JW Require Export Types.Base.Comparison.
From JW Require Export Types.Collection.List.
From JW Require Export Types.Former.Assert.
From JW Require Export Types.Former.Option.
From JW Require Export Types.Literal.Literal.
From JW Require Export Types.Number.Nat0.
From JW Require Export Types.Typeclass.Container.
From JW Require Export Types.Typeclass.Iterable.
From JW Require Export Types.Typeclass.Ordered.
From JW Require Export Types.Typeclass.Sized.

From JW Require Export Coding.Text.Ascii.
From JW Require Export Coding.Text.Utf8.
