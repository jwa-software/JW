(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* [Tuple] is a list whose every place has a type of its own; [Array] is a
 * list of a fixed length, every element of one type. Each is the name a
 * program knows for a type of [List]: [List.Heterogeneous] and [List.Fixed].
 *)

From JW Require Export Core.All.

(* The types the structures name, so that a file that imports this umbrella
 * can write down what they take and return.
 *)
From JW Require Export Types.Base.Bool.
From JW Require Export Types.Base.Unit.
From JW Require Export Types.Collection.List.
From JW Require Export Types.Former.Option.
From JW Require Export Types.Former.Product.
From JW Require Export Types.Number.Nat.
From JW Require Export Types.Number.Nat0.

From JW Require Export Coding.Structure.Array.
From JW Require Export Coding.Structure.Tuple.
