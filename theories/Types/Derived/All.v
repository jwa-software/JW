(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* [Power] combines an element with itself under an operation, a number of
 * times; [Support] tells a value of a semiring from [zero] and carries the
 * answer back into the semiring.
 *)

From JW Require Export Core.All.

(* The classes and types the operations name: the algebraic classes their
 * laws take, the numbers that count a power, [List] for
 * [Power.n.replication], and [Bool] and [Comparable] for [Support.test],
 * with [Ordered], whose instance makes every ordered type comparable.
 *)
From JW Require Export Algebra.All.
From JW Require Export Types.Base.Bool.
From JW Require Export Types.Collection.List.
From JW Require Export Types.Number.Binary.Bin.
From JW Require Export Types.Number.Binary.Bin0.
From JW Require Export Types.Number.Nat.
From JW Require Export Types.Number.Nat0.
From JW Require Export Types.Typeclass.Comparable.
From JW Require Export Types.Typeclass.Ordered.

From JW Require Export Types.Derived.Power.
From JW Require Export Types.Derived.Support.
