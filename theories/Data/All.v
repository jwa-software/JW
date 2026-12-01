(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Umbrella for [JW.Data]: re-exports every module of the layer, so a
 * client imports the whole layer with [From JW Require Import Data.All].
 *)

(* Without [Core.All] a client of this umbrella has no [->]. *)
From JW Require Export Algebra.All.
From JW Require Export Core.All.
From JW Require Export Relation.All.

(* [Export] so a client writes [Option A], not [Option.Option A]. *)
From JW Require Export Data.Base.All.
From JW Require Export Data.Calendar.All.
From JW Require Export Data.Collection.All.
From JW Require Export Data.Derived.All.
From JW Require Export Data.Former.All.
From JW Require Export Data.Literal.All.
From JW Require Export Data.Machine.All.
From JW Require Export Data.Number.All.
From JW Require Export Data.Serialization.All.
From JW Require Export Data.Text.All.
From JW Require Export Data.Typeclass.All.
