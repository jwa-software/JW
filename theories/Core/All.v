(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Umbrella for [JW.Core]: re-exports every module of the layer, so a
 * client imports the whole layer with [From JW Require Import Core.All].
 *)

(* [Require Export], not a plain [Require]: a notation and an open scope reach
 * a client only through [Import], so qualified access would deliver nothing.
 *
 * [Dialect.All] is exported too, though it is a layer of its own: a file that
 * takes [Core] writes its proofs, and without the dialect it would fall back
 * to Rocq's default proof mode, where every built-in tactic is open again.
 *)
From JW Require Export Core.Deduction.All.
From JW Require Export Core.Identity.
From JW Require Export Core.Notations.
From JW Require Export Dialect.All.

(* Instance resolution looks up a hint database named [typeclass_instances],
 * and [class_tactics.ml] expects it to already exist rather than creating it.
 * [Corelib.Init.Notations] is where it normally comes from; with [-noinit]
 * this line is. Declaring a class with a substructure field is the first
 * thing that reaches for it.
 *)
Create HintDb typeclass_instances discriminated.
