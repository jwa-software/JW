(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The digits a number literal is read into before it becomes a number:
 * [Literal.DEC] in base ten, [Literal.HEX] in base sixteen, and
 * [Literal.Unsigned], [Literal.Signed] and [Literal.Fractional] for either.
 *)

From Principia Require Export Core.All.

From Principia Require Export Types.Base.Bool.
From Principia Require Export Types.Typeclass.Comparable.

From Principia Require Export Types.Literal.DEC.
From Principia Require Export Types.Literal.HEX.
From Principia Require Export Types.Literal.Literal.
