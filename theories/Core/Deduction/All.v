(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Umbrella for [JW.Core.Deduction]: re-exports every connective, so a client
 * imports them all with [From JW Require Import Core.Deduction.All].
 *)

(* [Require Export], not a plain [Require]: a notation reaches a client only
 * through [Import].
 *)
From JW Require Export Core.Deduction.Abjunction.
From JW Require Export Core.Deduction.Biconditional.
From JW Require Export Core.Deduction.Conditional.
From JW Require Export Core.Deduction.Conjunction.
From JW Require Export Core.Deduction.Disjunction.
From JW Require Export Core.Deduction.Exists.
From JW Require Export Core.Deduction.Falsum.
From JW Require Export Core.Deduction.Negation.
From JW Require Export Core.Deduction.Sejunction.
From JW Require Export Core.Deduction.Syllogism.
From JW Require Export Core.Deduction.Verum.

(* Each connective only [Import]s [Core.Notations], so the open scope reaches
 * a client of this umbrella only from here.
 *)
From JW Require Export Core.Notations.
