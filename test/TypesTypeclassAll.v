(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Guards [JW.Types.Typeclass.All] by importing that umbrella and nothing
 * else, so anything it fails to re-export is a build failure here.
 *)
From JW Require Import Types.Typeclass.All.

Definition types_typeclass_all_delivers_container_classes
  : forall (F : Type -> Type), Functor F -> Monad F -> Container F -> Sized F -> Verum
  := fun (F : Type -> Type) (_ : Functor F) (_ : Monad F) (_ : Container F) (_ : Sized F) . I.

Definition types_typeclass_all_delivers_order_classes
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop),
      Ordered compare lt -> Comparable A -> Verum
  := fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
       (_ : Ordered compare lt) (_ : Comparable A) . I.

Definition types_typeclass_all_delivers_comparison_reflection
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (m : A) (n : A),
      Ordered.equal_to compare m n = true <-> m = n
  := fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
       (C : Ordered compare lt) . Ordered.comparison.equality.reflection.

Definition types_typeclass_all_computes_nat0_equal_to
  : Ordered.equal_to Nat0.compare Nat0.Zero Nat0.Zero = true
  := Identity.reflexivity _.

Definition types_typeclass_all_delivers_bool_comparable
  : Bool
  := Comparable.equal_to true false.

Definition types_typeclass_all_delivers_container_membership_notation
  : forall (F : Type -> Type) (C : Container F) (A : Type) (a : A) (c : F A),
      (c contains_member a)%container <-> (a belongs_to c)%container
  := fun (F : Type -> Type) (C : Container F) (A : Type) (a : A) (c : F A) .
      Biconditional.reflexivity (Container.Contains a c).

Definition types_typeclass_all_delivers_container_non_membership_notation
  : forall (F : Type -> Type) (C : Container F) (A : Type) (a : A) (c : F A),
      (c does_not_contain_member a)%container <-> (a does_not_belong_to c)%container
  := fun (F : Type -> Type) (C : Container F) (A : Type) (a : A) (c : F A) .
      Biconditional.reflexivity (~ (Container.Contains a c)).
