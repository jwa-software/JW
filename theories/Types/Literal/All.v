(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Umbrella for [JW.Data.Literal]: re-exports what a literal is read into,
 * so a client imports it with [From JW Require Import Data.Literal.All].
 *
 * [Literal] serves the parsing of number and string literals; [Numeral]
 * holds the digits a number literal is read into before it becomes a
 * number.
 *)
(* The modules below only [Import] [Core.All], so the open scope reaches a
 * client of this umbrella only from here.
 *)
From JW Require Export Core.All.

From JW Require Export Data.Base.Bool.
From JW Require Export Data.Typeclass.Discernible.

From JW Require Export Data.Literal.Literal.
From JW Require Export Data.Literal.Numeral.
