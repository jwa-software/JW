(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The tactics that apply the laws of [Core]: the rules of inference by name,
 * the laws of [=] as terms, and witnesses.
 *)

(* [Require Export], not a plain [Require]: a tactic notation reaches a file
 * that requires this one only through [Import].
 *)
From JW Require Export Tactic.CONGRU.
From JW Require Export Tactic.DE_MORGAN.
From JW Require Export Tactic.DNI.
From JW Require Export Tactic.EXISTS.
From JW Require Export Tactic.Join.All.
From JW Require Export Tactic.Modus.All.
From JW Require Export Tactic.REFL.
From JW Require Export Tactic.SYMM.
From JW Require Export Tactic.Syllogism.All.
From JW Require Export Tactic.TNR.
From JW Require Export Tactic.TRANS.
