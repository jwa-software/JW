(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Umbrella for [JW.Types.Literal]: re-exports what a literal is read into,
 * so a client imports it with [From JW Require Import Types.Literal.All].
 *
 * [Literal] serves the parsing of number and string literals, and holds the
 * digits a number literal is read into before it becomes a number:
 * [Literal.DEC] in base ten, [Literal.HEX] in base sixteen, and
 * [Literal.Unsigned], [Literal.Signed] and [Literal.Fractional] for either.
 *)
(* The modules below only [Import] [Core.All], so the open scope reaches a
 * client of this umbrella only from here.
 *)
From JW Require Export Core.All.

From JW Require Export Types.Base.Bool.
From JW Require Export Types.Typeclass.Comparable.

From JW Require Export Types.Literal.DEC.
From JW Require Export Types.Literal.HEX.
From JW Require Export Types.Literal.Literal.
