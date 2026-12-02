(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* [SourceByte] is a byte of the source text, the form a string literal
 * arrives in; [Ascii] is a character of one byte, ASCII below 128 and Latin-1
 * above; [AsciiStr] is a string of [Ascii] characters; [Utf8] is a Unicode
 * character, held as its UTF-8 bytes; [Utf8Str] is a string of [Utf8]
 * characters.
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
From JW Require Export Types.Number.Nat0.
From JW Require Export Types.Typeclass.Ordered.

From JW Require Export Coding.Text.Ascii.
From JW Require Export Coding.Text.AsciiStr.
From JW Require Export Coding.Text.SourceByte.
From JW Require Export Coding.Text.Utf8.
From JW Require Export Coding.Text.Utf8Str.
