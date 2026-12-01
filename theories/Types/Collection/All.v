(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Umbrella for [JW.Data.Collection]: re-exports every collection type and
 * every interface they answer to, so a client imports them with
 * [From JW Require Import Data.Collection.All].
 *)

(* The modules below only [Import] [Core.All], so the open scope reaches a
 * client of this umbrella only from here.
 *)
From JW Require Export Core.All.

(* An umbrella exports every type the interfaces under it name: [Nat0]
 * for the index [nth], [take] and [drop] count with, [Option] for what [nth]
 * returns, [Nat] for [NonEmptyList]'s length, [Bool] for the deciders,
 * [Assert] for the reflection laws that read a decider as a proposition,
 * [Comparison] for what [compare] returns, [Comparable] for the premise of
 * its laws, [Product] for the pairs that [pop], [zip], [unzip],
 * [partition], [split_at] and [Tree.Bst.pop_minimum] return, and [Support]
 * for the [Support.iverson] in the laws of [List.summation] and
 * [Map.Annotated]. The classes of [Algebra] those laws take are left to
 * [Data.All].
 *)
From JW Require Export Data.Base.Bool.
From JW Require Export Data.Base.Comparison.
From JW Require Export Data.Derived.Support.
From JW Require Export Data.Former.Assert.
From JW Require Export Data.Former.Option.
From JW Require Export Data.Former.Product.
From JW Require Export Data.Number.Nat.
From JW Require Export Data.Number.Nat0.
From JW Require Export Data.Typeclass.Comparable.

(* The interfaces the collections answer to, which live with the other
 * type classes.
 *)
From JW Require Export Data.Typeclass.Functor.
From JW Require Export Data.Typeclass.Membership.
From JW Require Export Data.Typeclass.Monad.
From JW Require Export Data.Typeclass.Sized.

From JW Require Export Data.Collection.List.
From JW Require Export Data.Collection.Map.
From JW Require Export Data.Collection.Menge.
From JW Require Export Data.Collection.NonEmptyList.
From JW Require Export Data.Collection.Tree.
