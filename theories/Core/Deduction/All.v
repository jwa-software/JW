(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The connectives, [Verum], [Falsum], [forsome] and the syllogisms. *)

(* [Require Export], not a plain [Require]: a notation reaches a file that
 * requires this one only through [Import].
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

From JW Require Export Core.Notations.
