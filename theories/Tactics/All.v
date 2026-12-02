(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The tactics that apply the laws of [Core]: the rules of inference by name,
 * the laws of [=] as terms, and witnesses.
 *)

(* [Require Export], not a plain [Require]: a tactic notation reaches a file
 * that requires this one only through [Import].
 *)
From JW Require Export Tactics.DeMorgan.
From JW Require Export Tactics.DoubleNegation.
From JW Require Export Tactics.Equation.
From JW Require Export Tactics.Join.
From JW Require Export Tactics.Modus.
From JW Require Export Tactics.Syllogism.
From JW Require Export Tactics.Witness.
