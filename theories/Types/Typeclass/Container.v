(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.

Module Container. (* Container *)

(* A container: a type former [F] with what it is for an element to be in an
 * [F A], [Contains a c]. The relation is one function taken at every element
 * type at once, which is what makes it a fact about the container rather
 * than about what is stored in it.
 *
 * The class states no law of its own, for the reason [Sized] states none:
 * a relation alone constrains nothing, any [A -> F A -> Prop] filling it.
 * The laws arrive where a second operation is in view -- membership against
 * a join, against a map, against a count -- and belong to whichever class or
 * container carries that operation.
 *)
Class T (F : Type -> Type) : Type :=
  { Contains : forall {A : Type}, A -> F A -> Prop }.

Abbreviation Container := T.

End Container. (* Container *)

Abbreviation Container := Container.T.
