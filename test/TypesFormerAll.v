(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Guards [Principia.Types.Former.All] by importing that umbrella and nothing else,
 * so anything it fails to re-export is a build failure here.
 *)
From Principia Require Import Types.Former.All.

Definition types_former_all_delivers_types
  : forall (A : Type) (B : Type),
      Option A -> Product A B -> Coproduct A B -> Result A B -> Sigma A (fun (_ : A) . B)
      -> Verum
  := fun (A : Type) (B : Type) (_ : Option A) (_ : Product A B) (_ : Coproduct A B)
       (_ : Result A B) (_ : Sigma A (fun (_ : A) . B)) . I.

Definition types_former_all_delivers_assert
  : Assert true
  := I.

Definition types_former_all_computes_option_map
  : Option.map Bool.negate (Some true) = Some false
  := Identity.reflexivity _.

Definition types_former_all_computes_product_first
  : Product.first (true, false)%prod = true
  := Identity.reflexivity _.

Definition types_former_all_delivers_assignment
  : Assignment Bool Bool
  := [true := false]%assignment.

Definition types_former_all_computes_assignment_key_and_value
  : Assignment.key [true := false]%assignment = true
    /\ Assignment.value [true := false]%assignment = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition types_former_all_delivers_assignment_comparable
  : Comparable (Assignment Bool Bool)
  := _.

(* Storing [false] at [true] in the constant [true] changes that key and no
 * other.
 *)
Definition types_former_all_computes_assignment_mccarthy_store
  : Assignment.McCarthy.select
      (Assignment.McCarthy.store (fun (_ : Bool) . true) [true := false]) true = false
    /\ Assignment.McCarthy.select
         (Assignment.McCarthy.store (fun (_ : Bool) . true) [true := false]) false = true
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition types_former_all_delivers_assignment_mccarthy_inverse
  : forall (K : Type) (V : Type) (C : Comparable K) (f : K -> V) (k : K) (v : V),
      Assignment.McCarthy.select (Assignment.McCarthy.store f [k := v]) k = v
  := @Assignment.McCarthy.inverse.

Definition types_former_all_delivers_assignment_mccarthy_preservation
  : forall (K : Type) (V : Type) (C : Comparable K) (f : K -> V) (k : K) (v : V) (j : K),
      ~ (j = k) ->
      Assignment.McCarthy.select (Assignment.McCarthy.store f [k := v]) j
      = Assignment.McCarthy.select f j
  := @Assignment.McCarthy.preservation.

Definition types_former_all_delivers_assignment_mccarthy_absorption
  : forall (K : Type) (V : Type) (C : Comparable K) (f : K -> V) (k : K) (a : V) (b : V) (j : K),
      Assignment.McCarthy.select
        (Assignment.McCarthy.store (Assignment.McCarthy.store f [k := a]) [k := b]) j
      = Assignment.McCarthy.select (Assignment.McCarthy.store f [k := b]) j
  := @Assignment.McCarthy.absorption.

Definition types_former_all_delivers_assignment_mccarthy_commutativity
  : forall (K : Type) (V : Type) (C : Comparable K)
      (f : K -> V) (k1 : K) (v1 : V) (k2 : K) (v2 : V) (j : K),
      ~ (k1 = k2) ->
      Assignment.McCarthy.select
        (Assignment.McCarthy.store (Assignment.McCarthy.store f [k1 := v1]) [k2 := v2]) j
      = Assignment.McCarthy.select
          (Assignment.McCarthy.store (Assignment.McCarthy.store f [k2 := v2]) [k1 := v1]) j
  := @Assignment.McCarthy.commutativity.

Definition types_former_all_delivers_assignment_mccarthy_identity
  : forall (K : Type) (V : Type) (C : Comparable K) (f : K -> V) (k : K) (j : K),
      Assignment.McCarthy.select
        (Assignment.McCarthy.store f [k := Assignment.McCarthy.select f k]) j
      = Assignment.McCarthy.select f j
  := @Assignment.McCarthy.identity.

Definition types_former_all_delivers_coproduct
  : Coproduct Bool Bool
  := Coproduct.introduction_left true.

Definition types_former_all_computes_result_bind
  : Result.bind (@Result.Ok Bool Bool true) (fun (b : Bool) . Result.Ok (Bool.negate b))
    = Result.Ok false
  := Identity.reflexivity _.

Definition types_former_all_computes_sigma_witness
  : Sigma.witness (Sigma.introduction true I : Sigma Bool (fun (b : Bool) . Assert b)) = true
  := Identity.reflexivity _.

Definition types_former_all_delivers_option_functor
  : Option Bool
  := Functor.map Bool.negate (Some true).

Definition types_former_all_delivers_option_comparable
  : Bool
  := Comparable.equal_to (Some true) (Some true).
