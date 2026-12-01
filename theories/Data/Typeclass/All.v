(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Umbrella for [JW.Data.Typeclass]: re-exports the type classes of [Data],
 * so a client imports them with [From JW Require Import Data.Typeclass.All].
 *
 * [Comparable] and [Discernible] order and tell apart the values of a type;
 * [Functor], [Monad], [Membership] and [Sized] describe a container.
 *)
(* The modules below only [Import] [Core.All], so the open scope reaches a
 * client of this umbrella only from here.
 *)
From JW Require Export Core.All.

(* The types the classes name: [Bool] and [Comparison] for their tests,
 * [Nat0] for [Sized.cardinality], and [Assert] for the reflection laws.
 *)
From JW Require Export Data.Base.Bool.
From JW Require Export Data.Base.Comparison.
From JW Require Export Data.Former.Assert.
From JW Require Export Data.Number.Nat0.

From JW Require Export Data.Typeclass.Comparable.
From JW Require Export Data.Typeclass.Discernible.
From JW Require Export Data.Typeclass.Functor.
From JW Require Export Data.Typeclass.Membership.
From JW Require Export Data.Typeclass.Monad.
From JW Require Export Data.Typeclass.Sized.

