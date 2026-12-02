(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The formats a value is written in as text and read back from. *)

From JW Require Export Core.All.

(* The types [Json] names, so that a file that imports this umbrella can
 * write down what [Json] takes and returns.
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
From JW Require Export Types.Typeclass.Comparable.

From JW Require Export Coding.Serialization.Json.
