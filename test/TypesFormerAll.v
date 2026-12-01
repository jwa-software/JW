(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Guards [JW.Types.Former.All] by importing that umbrella and nothing else,
 * so anything it fails to re-export is a build failure here.
 *)
From JW Require Import Types.Former.All.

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

Definition types_former_all_delivers_option_discernible
  : Bool
  := Discernible.equivalent (Some true) (Some true).
