(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Coding.Structure.All.

Definition coding_structure_all_delivers_tuple
  : Tuple (Nat0 :: Bool :: [])%list
  := (Nat0.Zero :: Bool.true :: [])%list_heterogeneous.

Definition coding_structure_all_delivers_tuple_is_the_heterogeneous_list
  : forall (types : List Type), Tuple types = List.Heterogeneous types
  := fun (types : List Type) . Identity.reflexivity (Tuple types).

Definition coding_structure_all_delivers_tuple_get
  : forall (types : List Type) (x : Tuple types) (i : Nat0),
      Option (Tuple.Element types i)
  := @Tuple.get.

Definition coding_structure_all_delivers_tuple_shared_law
  : forall (types1 : List Type) (types2 : List Type) (x : Tuple types1) (y : Tuple types2),
      Tuple.split (Tuple.concat x y) = Product.introduction x y
  := @Tuple.splitting.inversion.concatenation.

Definition coding_structure_all_delivers_tuple_projection
  : forall (A : Type) (types : List Type) (x : Tuple (A :: types)%list),
      Product.introduction (Tuple.first x) (Tuple.rest x) = x
  := @Tuple.projection.surjectivity.

Definition coding_structure_all_delivers_array
  : Array (Nat0.Positive (Nat.Successor Nat.One)) Nat0
  := Array.make (Nat0.Positive (Nat.Successor Nat.One)) Nat0.Zero.

Definition coding_structure_all_delivers_array_is_the_fixed_list
  : forall (n : Nat0) (A : Type), Array n A = List.Fixed n A
  := fun (n : Nat0) (A : Type) . Identity.reflexivity (Array n A).

Definition coding_structure_all_delivers_array_making
  : forall (n : Nat0) (A : Type) (a : A),
      Array.convert.into.list (Array.make n a) = List.replicate n a
  := @Array.making.conversion.

Definition coding_structure_all_delivers_array_setting_retrieval
  : forall (n : Nat0) (A : Type) (x : Array n A) (i : Nat0) (b : A),
      Array.get (Array.set x i b) i = Option.map (fun (_ : A) . b) (Array.get x i)
  := @Array.setting.retrieval.

Definition coding_structure_all_delivers_array_setting_independence
  : forall (n : Nat0) (A : Type) (x : Array n A) (i : Nat0) (j : Nat0) (b : A),
      ~ (i = j) -> Array.get (Array.set x i b) j = Array.get x j
  := @Array.setting.independence.

Definition coding_structure_all_delivers_array_shared_law
  : forall (n : Nat0) (A : Type) (x : Array n A),
      Array.convert.from.list n (Array.convert.into.list x) = Some x
  := @Array.conversion.list.retraction.
