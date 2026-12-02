(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* A type former builds a type from other types: [Option A], [Product A B],
 * [Coproduct A B], [Result A E], [Assignment K V], the dependent [Sigma],
 * and [Assert b], the proposition a [Bool] reads as.
 *)

From JW Require Export Core.All.

(* The types and classes the formers name, so that a file that imports this
 * umbrella can write down what they take and return.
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
