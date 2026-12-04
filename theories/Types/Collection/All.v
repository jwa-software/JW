(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The collection types and the interfaces they answer to. *)

From JW Require Export Core.All.

(* The types the collections name, so that a file that imports this umbrella
 * can write down what they take and return. The classes of [Algebra] are
 * left to [Types.All].
 *)
From JW Require Export Types.Base.Bool.
From JW Require Export Types.Base.Comparison.
From JW Require Export Types.Derived.Support.
From JW Require Export Types.Former.Assert.
From JW Require Export Types.Former.Option.
From JW Require Export Types.Former.Product.
From JW Require Export Types.Number.Nat.
From JW Require Export Types.Number.Nat0.
From JW Require Export Types.Typeclass.Ordered.

(* The interfaces the collections answer to, which live with the other
 * type classes.
 *)
From JW Require Export Types.Typeclass.Container.
From JW Require Export Types.Typeclass.Functor.
From JW Require Export Types.Typeclass.Iterable.
From JW Require Export Types.Typeclass.Iterator.
From JW Require Export Types.Typeclass.Monad.
From JW Require Export Types.Typeclass.Sized.

From JW Require Export Types.Collection.Bag.
From JW Require Export Types.Collection.Graph.
From JW Require Export Types.Collection.Interval.
From JW Require Export Types.Collection.List.
From JW Require Export Types.Collection.Map.
From JW Require Export Types.Collection.Menge.
From JW Require Export Types.Collection.Range.
From JW Require Export Types.Collection.Tree.
