(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Umbrella for [JW.Types]: re-exports every module of the layer, so a
 * client imports the whole layer with [From JW Require Import Types.All].
 *)

(* Without [Core.All] a client of this umbrella has no [->]. *)
From JW Require Export Algebra.All.
From JW Require Export Core.All.
From JW Require Export Relation.All.

(* [Export] so a client writes [Option A], not [Option.Option A]. *)
From JW Require Export Types.Base.All.
From JW Require Export Types.Collection.All.
From JW Require Export Types.Derived.All.
From JW Require Export Types.Former.All.
From JW Require Export Types.Literal.All.
From JW Require Export Types.Number.All.
From JW Require Export Types.Typeclass.All.
