(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The seven number types; the three binary ones arrive through their own
 * umbrella.
 *)

From JW Require Export Core.All.

(* The types the number types name, so that a file that imports this
 * umbrella can write down what they take and return.
 *)
From JW Require Export Relation.Accessible.
From JW Require Export Relation.Induced.
From JW Require Export Relation.WF.
From JW Require Export Types.Base.Bool.
From JW Require Export Types.Base.Comparison.
From JW Require Export Types.Former.Option.

From JW Require Export Types.Literal.Literal.
From JW Require Export Types.Number.Binary.All.
From JW Require Export Types.Number.Integer.
From JW Require Export Types.Number.Nat.
From JW Require Export Types.Number.Nat0.
From JW Require Export Types.Number.Rational.

(* A numeral with no [%] key is an [Integer] wherever no number type is
 * expected: [Nat], [Nat0] and [Integer] bind their scopes to themselves, and
 * this opens the integer one for a file that imports the umbrella. It opens
 * the scope's notations as well, so a bare [a + b] reads as [Integer.add].
 *)
Open Scope jw_integer_scope.
