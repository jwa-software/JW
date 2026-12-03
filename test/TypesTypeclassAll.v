(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Guards [JW.Types.Typeclass.All] by importing that umbrella and nothing
 * else, so anything it fails to re-export is a build failure here.
 *)
From JW Require Import Types.Typeclass.All.

Definition types_typeclass_all_delivers_container_classes
  : forall (F : Type -> Type) (C : Type) (A : Type),
      Functor F -> Monad F -> Container C A -> Sized C -> Verum
  := fun (F : Type -> Type) (C : Type) (A : Type) (_ : Functor F) (_ : Monad F)
       (_ : Container C A) (_ : Sized C) . I.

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
  : forall (C : Type) (A : Type) (T : Container C A) (a : A) (c : C),
      (c contains_member a)%container <-> (a belongs_to c)%container
  := fun (C : Type) (A : Type) (T : Container C A) (a : A) (c : C) .
      Biconditional.reflexivity (Container.Contains a c).

Definition types_typeclass_all_delivers_container_non_membership_notation
  : forall (C : Type) (A : Type) (T : Container C A) (a : A) (c : C),
      (c does_not_contain_member a)%container <-> (a does_not_belong_to c)%container
  := fun (C : Type) (A : Type) (T : Container C A) (a : A) (c : C) .
      Biconditional.reflexivity (~ (Container.Contains a c)).

Definition types_typeclass_all_delivers_sized_test_empty
  : forall (C : Type) (S : Sized C), C -> Bool
  := fun (C : Type) (S : Sized C) . @Sized.test.empty C S.

Definition types_typeclass_all_delivers_sized_test_not_empty
  : forall (C : Type) (S : Sized C), C -> Bool
  := fun (C : Type) (S : Sized C) . @Sized.test.not.empty C S.

Definition types_typeclass_all_delivers_sized_emptiness_reflection
  : forall (C : Type) (S : Sized C) (x : C),
      Assert (Sized.test.empty x) <-> Sized.cardinality x = Nat0.Fast.Zero
  := fun (C : Type) (S : Sized C) . @Sized.emptiness.reflection C S.

Definition types_typeclass_all_delivers_sized_inhabitation_reflection
  : forall (C : Type) (S : Sized C) (x : C),
      Assert (Sized.test.not.empty x) <-> ~ (Sized.cardinality x = Nat0.Fast.Zero)
  := fun (C : Type) (S : Sized C) . @Sized.inhabitation.reflection C S.
