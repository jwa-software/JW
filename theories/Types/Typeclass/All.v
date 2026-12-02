(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* [Ordered] and [Comparable] order and tell apart the values of a type;
 * [Container], [Functor], [Monad] and [Sized] describe a container.
 *)

From JW Require Export Core.All.

(* The types the classes name: [Bool] and [Comparison] for their tests,
 * [Nat0] for [Sized.cardinality], and [Assert] for the reflection laws.
 *)
From JW Require Export Types.Base.Bool.
From JW Require Export Types.Base.Comparison.
From JW Require Export Types.Former.Assert.
From JW Require Export Types.Number.Nat0.

From JW Require Export Types.Typeclass.Comparable.
From JW Require Export Types.Typeclass.Container.
From JW Require Export Types.Typeclass.Functor.
From JW Require Export Types.Typeclass.Monad.
From JW Require Export Types.Typeclass.Ordered.
From JW Require Export Types.Typeclass.Sized.

