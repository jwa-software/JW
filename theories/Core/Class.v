(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Instance resolution looks up a hint database named [typeclass_instances],
 * and [class_tactics.ml] expects it to already exist rather than creating it.
 * [Corelib.Init.Notations] is where it normally comes from; with [-noinit]
 * this line is. Declaring a class with a substructure field is the first
 * thing that reaches for it.
 *)
Create HintDb typeclass_instances discriminated.
