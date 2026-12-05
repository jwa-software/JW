(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Container. (* Container *)

(* [C] is a container of elements of [A] when [Contains a c] states that [a]
 * is in [c]. It states no law: a law would tie membership to another
 * operation, and so belongs to the class of that operation.
 *)
(* Container.T *)
Class T (C : Type) (A : Type) : Type :=
  { Contains : A -> C -> Prop }.

Abbreviation Container := T.

End Container. (* Container *)

Abbreviation Container := Container.T.

(* [contains_member] and [belongs_to] are the same proposition with the
 * arguments swapped, so no law is stated for them.
 *)
Notation "c 'contains_member' a" := (Container.Contains a c)
  : principia_container_scope.

Notation "a 'belongs_to' c" := (Container.Contains a c) (only parsing)
  : principia_container_scope.

Notation "c 'does_not_contain_member' a" := (~ (Container.Contains a c))
  : principia_container_scope.

Notation "a 'does_not_belong_to' c" := (~ (Container.Contains a c)) (only parsing)
  : principia_container_scope.
