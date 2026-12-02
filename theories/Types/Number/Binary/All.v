(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* A binary number carries its digits, where the unary types carry their value
 * in units, so an operation costs a step per digit rather than per unit.
 * [Bin] is the positives, [Bin0] adds zero, [SignedBin] adds a sign.
 *)

From JW Require Export Core.All.

(* The types the binary number types name, so that a file that imports this
 * umbrella can write down what they take and return.
 *)
From JW Require Export Relation.Accessible.
From JW Require Export Relation.Induced.
From JW Require Export Relation.WF.
From JW Require Export Types.Base.Bool.
From JW Require Export Types.Base.Comparison.
From JW Require Export Types.Former.Option.
From JW Require Export Types.Former.Product.
From JW Require Export Types.Literal.Literal.
From JW Require Export Types.Number.Integer.
From JW Require Export Types.Number.Nat.
From JW Require Export Types.Number.Nat0.

From JW Require Export Types.Number.Binary.Bin.
From JW Require Export Types.Number.Binary.Bin0.
From JW Require Export Types.Number.Binary.SignedBin.
