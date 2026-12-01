(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Guards [JW.Types.Typeclass.All] by importing that umbrella and nothing
 * else, so anything it fails to re-export is a build failure here.
 *)
From JW Require Import Types.Typeclass.All.

Definition types_typeclass_all_delivers_container_classes
  : forall (F : Type -> Type), Functor F -> Monad F -> Membership F -> Sized F -> Verum
  := fun (F : Type -> Type) (_ : Functor F) (_ : Monad F) (_ : Membership F) (_ : Sized F) . I.

Definition types_typeclass_all_delivers_order_classes
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (test : A -> A -> Bool),
      Ordered compare lt -> Discernible test -> Verum
  := fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
       (test : A -> A -> Bool) (_ : Ordered compare lt) (_ : Discernible test) . I.

Definition types_typeclass_all_delivers_comparison_reflection
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Ordered compare lt) (m : A) (n : A),
      Ordered.eq compare m n = true <-> m = n
  := fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
       (C : Ordered compare lt) . Ordered.comparison.equality.reflection.

Definition types_typeclass_all_computes_nat0_eq
  : Ordered.eq Nat0.compare Nat0.Zero Nat0.Zero = true
  := Identity.reflexivity _.

Definition types_typeclass_all_delivers_bool_discernible
  : Bool
  := Discernible.equivalent true false.
