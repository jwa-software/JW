(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Umbrella for [JW.Types.Former]: re-exports the type formers, so a client
 * imports them with [From JW Require Import Types.Former.All].
 *
 * A type former builds a type from other types: [Option A], [Product A B],
 * [Coproduct A B], [Result A E], [Assignment K V], the dependent [Sigma],
 * and [Assert b], the proposition a [Bool] reads as.
 *)
(* The modules below only [Import] [Core.All], so the open scope reaches a
 * client of this umbrella only from here.
 *)
From JW Require Export Core.All.

(* The types and classes the formers name: [Bool] for their tests, and the
 * classes they are instances of.
 *)
From JW Require Export Types.Base.Bool.
From JW Require Export Types.Typeclass.Comparable.
From JW Require Export Types.Typeclass.Functor.
From JW Require Export Types.Typeclass.Monad.

From JW Require Export Types.Former.Assert.
From JW Require Export Types.Former.Assignment.
From JW Require Export Types.Former.Coproduct.
From JW Require Export Types.Former.Option.
From JW Require Export Types.Former.Product.
From JW Require Export Types.Former.Result.
From JW Require Export Types.Former.Sigma.
