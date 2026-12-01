(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Umbrella for [JW.Coding.Serialization]: re-exports the formats a value is
 * written in as text and read back from, so a client imports them with
 * [From JW Require Import Coding.Serialization.All].
 *)
(* The modules below only [Import] [Core.All], so the open scope reaches a
 * client of this umbrella only from here.
 *)
From JW Require Export Core.All.

(* The types [Json] names: the text it is read from and written to, the
 * numbers of its values, the lists and pairs of its arrays and objects, the
 * [Result] of a reading with its [Json.Error], and [Map.Sorted] for the
 * members of an object.
 *)
From JW Require Export Coding.Text.Utf8.
From JW Require Export Coding.Text.Utf8Str.
From JW Require Export Types.Base.Bool.
From JW Require Export Types.Collection.List.
From JW Require Export Types.Collection.Map.
From JW Require Export Types.Former.Option.
From JW Require Export Types.Former.Product.
From JW Require Export Types.Former.Result.
From JW Require Export Types.Number.Binary.SignedBin.
From JW Require Export Types.Number.Nat0.
From JW Require Export Types.Typeclass.Discernible.

From JW Require Export Coding.Serialization.Json.
