(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* [Ordered] and [Comparable] order and tell apart the values of a type;
 * [Container], [Functor], [Monad] and [Sized] describe a container;
 * [Iterator] and [Iterable] walk through one.
 *)

From JW Require Export Core.All.

(* The types the classes name: [Bool] and [Comparison] for their tests,
 * [Nat0] for [Sized.cardinality], [Assert] for the reflection laws, [Option]
 * and [Product] for [Iterator.next], [WF] and [Accessible] for [Iterator.wf],
 * and [Nat] for the fuel of [Iterator.fold.with'.fuel].
 *)
From JW Require Export Relation.Accessible.
From JW Require Export Relation.WF.
From JW Require Export Types.Base.Bool.
From JW Require Export Types.Base.Comparison.
From JW Require Export Types.Former.Assert.
From JW Require Export Types.Former.Option.
From JW Require Export Types.Former.Product.
From JW Require Export Types.Number.Nat.
From JW Require Export Types.Number.Nat0.

From JW Require Export Types.Typeclass.Comparable.
From JW Require Export Types.Typeclass.Container.
From JW Require Export Types.Typeclass.Functor.
From JW Require Export Types.Typeclass.Iterable.
From JW Require Export Types.Typeclass.Iterator.
From JW Require Export Types.Typeclass.Monad.
From JW Require Export Types.Typeclass.Ordered.
From JW Require Export Types.Typeclass.Sized.

