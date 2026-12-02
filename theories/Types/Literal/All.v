(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* [Literal] serves the parsing of number and string literals, and holds the
 * digits a number literal is read into before it becomes a number:
 * [Literal.DEC] in base ten, [Literal.HEX] in base sixteen, and
 * [Literal.Unsigned], [Literal.Signed] and [Literal.Fractional] for either.
 *)

From JW Require Export Core.All.

From JW Require Export Types.Base.Bool.
From JW Require Export Types.Typeclass.Comparable.

From JW Require Export Types.Literal.DEC.
From JW Require Export Types.Literal.HEX.
From JW Require Export Types.Literal.Literal.
