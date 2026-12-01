(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Umbrella for [JW.Types.Number.Binary]: re-exports the three binary number
 * types, so a client imports them with
 * [From JW Require Import Types.Number.Binary.All].
 *
 * A binary number carries its digits, where the unary types carry their value
 * in units, so an operation costs a step per digit rather than per unit.
 * [Bin] is the positives, [Bin0] adds zero, [SignedBin] adds a sign.
 *)
(* The modules below only [Import] [Core.All], so the open scope reaches a
 * client of this umbrella only from here.
 *)
From JW Require Export Core.All.

(* An umbrella exports every type the interfaces under it name, so that a
 * client can write down what they take and return: [Comparison] for
 * [compare], [Bool] for [eq] and [append_bit], [Option] for [sub] and the
 * narrowings, [Nat], [Nat0] and [Integer] for the conversions, the
 * shift counts and the bit indices, [Numeral] for the literals, [Product]
 * for [div], and [Accessible], [Induced] and [WellFounded] for the descent
 * theorems and the instances.
 *)
From JW Require Export Relation.Accessible.
From JW Require Export Relation.Induced.
From JW Require Export Relation.WellFounded.
From JW Require Export Types.Base.Bool.
From JW Require Export Types.Base.Comparison.
From JW Require Export Types.Former.Option.
From JW Require Export Types.Former.Product.
From JW Require Export Types.Literal.Numeral.
From JW Require Export Types.Number.Integer.
From JW Require Export Types.Number.Nat.
From JW Require Export Types.Number.Nat0.

From JW Require Export Types.Number.Binary.Bin.
From JW Require Export Types.Number.Binary.Bin0.
From JW Require Export Types.Number.Binary.SignedBin.
