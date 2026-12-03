(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The structures a program knows by name: [Tuple] and [Array] are
 * [List.Heterogeneous] and [List.Fixed], [Stack] is [List] reached at its
 * head, [Queue] and [Queue.DE] hold two lists each, and [Queue.Priority] is
 * [Tree.Heap].
 *)

From JW Require Export Core.All.

(* The types the structures name, so that a file that imports this umbrella
 * can write down what they take and return.
 *)
From JW Require Export Types.Base.Bool.
From JW Require Export Types.Base.Unit.
From JW Require Export Types.Collection.List.
From JW Require Export Types.Collection.Tree.
From JW Require Export Types.Former.Option.
From JW Require Export Types.Former.Product.
From JW Require Export Types.Number.Nat.
From JW Require Export Types.Number.Nat0.
From JW Require Export Types.Typeclass.Container.
From JW Require Export Types.Typeclass.Iterable.
From JW Require Export Types.Typeclass.Sized.

From JW Require Export Coding.Structure.Array.
From JW Require Export Coding.Structure.Queue.
From JW Require Export Coding.Structure.Stack.
From JW Require Export Coding.Structure.Tuple.
