(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Umbrella for [JW.Data.Former]: re-exports the type formers, so a client
 * imports them with [From JW Require Import Data.Former.All].
 *
 * A type former builds a type from other types: [Option A], [Product A B],
 * [Coproduct A B], [Result A E], the dependent [Sigma], and [Assert b], the
 * proposition a [Bool] reads as.
 *)
(* The modules below only [Import] [Core.All], so the open scope reaches a
 * client of this umbrella only from here.
 *)
From JW Require Export Core.All.

(* The types and classes the formers name: [Bool] for their tests, and the
 * classes they are instances of.
 *)
From JW Require Export Data.Base.Bool.
From JW Require Export Data.Typeclass.Discernible.
From JW Require Export Data.Typeclass.Functor.
From JW Require Export Data.Typeclass.Monad.

From JW Require Export Data.Former.Assert.
From JW Require Export Data.Former.Coproduct.
From JW Require Export Data.Former.Option.
From JW Require Export Data.Former.Product.
From JW Require Export Data.Former.Result.
From JW Require Export Data.Former.Sigma.
