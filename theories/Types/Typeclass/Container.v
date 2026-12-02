(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.

Module Container. (* Container *)

(* [F] is a container when [Contains a c] states that [a] is in [c]. It
 * states no law: a law would tie membership to another operation, and so
 * belongs to the class of that operation.
 *)
Class T (F : Type -> Type) : Type :=
  { Contains : forall {A : Type}, A -> F A -> Prop }.

Abbreviation Container := T.

End Container. (* Container *)

Abbreviation Container := Container.T.
