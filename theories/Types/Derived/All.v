(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Umbrella for [JW.Types.Derived]: re-exports the operations derived from an
 * algebraic structure, so a client imports them with
 * [From JW Require Import Types.Derived.All].
 *
 * [Power] combines an element with itself under an operation, a number of
 * times; [Support] tells a value of a semiring from [zero] and carries the
 * answer back into the semiring.
 *)
(* The modules below only [Import] [Core.All], so the open scope reaches a
 * client of this umbrella only from here.
 *)
From JW Require Export Core.All.

(* The classes and types the operations name: the algebraic classes their
 * laws take, the numbers that count a power, [List] for
 * [Power.n.replication], and [Bool] and [Discernible] for [Support.test],
 * with [Comparable], whose instance makes every ordered type discernible.
 *)
From JW Require Export Algebra.All.
From JW Require Export Types.Base.Bool.
From JW Require Export Types.Collection.List.
From JW Require Export Types.Number.Binary.Bin.
From JW Require Export Types.Number.Binary.Bin0.
From JW Require Export Types.Number.Nat.
From JW Require Export Types.Number.Nat0.
From JW Require Export Types.Typeclass.Comparable.
From JW Require Export Types.Typeclass.Discernible.

From JW Require Export Types.Derived.Power.
From JW Require Export Types.Derived.Support.
