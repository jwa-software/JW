(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The encodings of values: numbers in fixed widths, characters in ASCII and
 * UTF-8, a day as a Gregorian or ISO week date, a value as JSON text, and the
 * structures a program knows by name, tuples and arrays.
 *)

(* Every coding is a value of a type in [Types], so a file that imports this
 * umbrella gets that layer too.
 *)
From JW Require Export Types.All.

From JW Require Export Coding.Calendar.All.
From JW Require Export Coding.Machine.All.
From JW Require Export Coding.Serialization.All.
From JW Require Export Coding.Structure.All.
From JW Require Export Coding.Text.All.
