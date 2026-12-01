(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Umbrella for [JW.Coding]: re-exports every module of the layer, so a
 * client imports the whole layer with [From JW Require Import Coding.All].
 *)

(* Every coding is a value of a type in [Types], so a client of this umbrella
 * gets that layer too.
 *)
From JW Require Export Types.All.

From JW Require Export Coding.Calendar.All.
From JW Require Export Coding.Machine.All.
From JW Require Export Coding.Serialization.All.
From JW Require Export Coding.Text.All.
