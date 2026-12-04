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
From Principia Require Export Types.All.

From Principia Require Export Coding.Calendar.All.
From Principia Require Export Coding.Machine.All.
From Principia Require Export Coding.Serialization.All.
From Principia Require Export Coding.Structure.All.
From Principia Require Export Coding.Text.All.
