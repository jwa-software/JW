(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The tactics that apply the laws of [Core]: the rules of inference by name,
 * the laws of [=] as terms, witnesses, and the move of a statement along a
 * conversion.
 *)

(* [Require Export], not a plain [Require]: a tactic notation reaches a file
 * that requires this one only through [Import].
 *)
From JW Require Export Core.Tactic.CONGRU.
From JW Require Export Core.Tactic.DE_MORGAN.
From JW Require Export Core.Tactic.DNI.
From JW Require Export Core.Tactic.EXISTS.
From JW Require Export Core.Tactic.Join.All.
From JW Require Export Core.Tactic.MUTATIS_MUTANDIS.
From JW Require Export Core.Tactic.Modus.All.
From JW Require Export Core.Tactic.REFL.
From JW Require Export Core.Tactic.SYMM.
From JW Require Export Core.Tactic.Syllogism.All.
From JW Require Export Core.Tactic.TNR.
From JW Require Export Core.Tactic.TRANS.
