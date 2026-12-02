(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The types and their theory: the base types, the type formers, the type
 * classes, the numbers, the collections, the literals, and the operations
 * derived from algebraic structures.
 *)

From JW Require Export Algebra.All.
From JW Require Export Core.All.
From JW Require Export Relation.All.

(* [Export] so a file that imports this one writes [Option A], not
 * [Option.Option A].
 *)
From JW Require Export Types.Base.All.
From JW Require Export Types.Collection.All.
From JW Require Export Types.Derived.All.
From JW Require Export Types.Former.All.
From JW Require Export Types.Literal.All.
From JW Require Export Types.Number.All.
From JW Require Export Types.Typeclass.All.
