(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Data.Collection.All.

Definition data_collection_all_delivers
  : forall (A : Type) (a : A), List A
  := fun (A : Type) (a : A) . (a :: [])%list.

Definition data_collection_all_delivers_operations
  : forall (A : Type) (l : List A), List A
  := fun (A : Type) (l : List A) . (l ++ List.Nil)%list.

Definition data_collection_all_delivers_sized
  : forall (A : Type) (l : List A), Nat0
  := fun (A : Type) (l : List A) . Sized.cardinality l.

Definition data_collection_all_delivers_membership
  : forall (A : Type) (a : A), Prop
  := fun (A : Type) (a : A) . Membership.Contains a (a :: [])%list.

Definition data_collection_all_delivers_non_empty_list
  : forall (A : Type) (a : A), NonEmptyList A
  := fun (A : Type) (a : A) . NonEmptyList.Cons a (NonEmptyList.One a).

Definition data_collection_all_delivers_non_empty_list_head
  : forall (A : Type) (x : NonEmptyList A), A
  := fun (A : Type) (x : NonEmptyList A) . NonEmptyList.head x.

Definition data_collection_all_delivers_non_empty_list_last
  : forall (A : Type) (x : NonEmptyList A), A
  := fun (A : Type) (x : NonEmptyList A) . NonEmptyList.last x.

Definition data_collection_all_delivers_non_empty_list_length
  : forall (A : Type) (x : NonEmptyList A), Nat
  := fun (A : Type) (x : NonEmptyList A) . NonEmptyList.length x.

Definition data_collection_all_delivers_non_empty_list_convert_into_list
  : forall (A : Type) (x : NonEmptyList A), List A
  := fun (A : Type) (x : NonEmptyList A) . NonEmptyList.convert.into.list x.

Definition data_collection_all_delivers_non_empty_list_notations
  : forall (A : Type) (a : A) (x : NonEmptyList A), NonEmptyList A
  := fun (A : Type) (a : A) (x : NonEmptyList A) .
      ((a :: x) ++ [a])%non_empty_list.

Definition data_collection_all_delivers_non_empty_list_sized
  : forall (A : Type) (x : NonEmptyList A), Nat0
  := fun (A : Type) (x : NonEmptyList A) . Sized.cardinality x.

Definition data_collection_all_delivers_non_empty_list_membership
  : forall (A : Type) (a : A), Prop
  := fun (A : Type) (a : A) . Membership.Contains a (NonEmptyList.One a).

Definition data_collection_all_delivers_non_empty_list_functor
  : forall (A : Type) (x : NonEmptyList A), NonEmptyList A
  := fun (A : Type) (x : NonEmptyList A) . Functor.map (fun (a : A) . a) x.

Definition data_collection_all_delivers_non_empty_list_extrema
  : forall (A : Type) (le : A -> A -> Bool) (x : NonEmptyList A), A
  := fun (A : Type) (le : A -> A -> Bool) (x : NonEmptyList A) .
      NonEmptyList.maximum_of le (NonEmptyList.One (NonEmptyList.minimum_of le x)).

Definition data_collection_all_delivers_non_empty_list_conversion
  : forall (A : Type) (le : A -> A -> Bool) (x : NonEmptyList A),
      List.maximum_of le (NonEmptyList.convert.into.list x)
      = Some (NonEmptyList.maximum_of le x)
  := @NonEmptyList.conversion.maximum.

Definition data_collection_all_delivers_list_indexing_left
  : forall (A : Type) (l1 : List A) (l2 : List A) (i : Nat0),
      (i < List.length l1)%n0 -> List.nth (l1 ++ l2)%list i = List.nth l1 i
  := @List.indexing.left.invariance.

Definition data_collection_all_delivers_list_indexing_right
  : forall (A : Type) (l1 : List A) (l2 : List A) (i : Nat0),
      List.nth (l1 ++ l2)%list (List.length l1 + i)%n0 = List.nth l2 i
  := @List.indexing.right.translation.

Definition data_collection_all_delivers_list_taking_identity
  : forall (A : Type) (l : List A), List.take (List.length l) l = l
  := @List.taking.identity.

Definition data_collection_all_delivers_list_dropping_identity
  : forall (A : Type) (l : List A), List.drop Nat0.Zero l = l
  := @List.dropping.identity.

Definition data_collection_all_delivers_list_cons_injectivity
  : forall (A : Type) (a : A) (b : A) (l : List A) (m : List A),
      (a :: l)%list = (b :: m)%list -> a = b /\ l = m
  := @List.cons.injectivity.

Definition data_collection_all_delivers_list_concatenation_suffix_transitivity
  : forall (A : Type) (l : List A) (m : List A) (r : List A),
      (forsome (p : List A), l = (p ++ m)%list) -> (forsome (q : List A), m = (q ++ r)%list) ->
      forsome (s : List A), l = (s ++ r)%list
  := @List.concatenation.suffix.transitivity.

Definition data_collection_all_delivers_list_concatenation_suffix_descent
  : forall (A : Type) (a : A) (l : List A) (b : A) (r : List A),
      (forsome (q : List A), (a :: l)%list = (q ++ b :: r)%list) ->
      forsome (q' : List A), l = (q' ++ r)%list
  := @List.concatenation.suffix.descent.

Definition data_collection_all_delivers_list_comparison_specification
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop),
      Comparable cmp lt ->
      forall (l : List A) (m : List A),
        (List.compare cmp l m = Comparison.Lt <-> List.LessThan cmp l m)
        /\ (List.compare cmp l m = Comparison.Eq <-> l = m)
  := @List.comparison.specification.

Definition data_collection_all_delivers_list_comparison_antisymmetry
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop),
      Comparable cmp lt ->
      forall (l : List A) (m : List A),
        List.compare cmp l m = Comparison.transpose (List.compare cmp m l)
  := @List.comparison.antisymmetry.

Definition data_collection_all_delivers_list_comparison_transitivity
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop),
      Comparable cmp lt ->
      forall (l : List A) (m : List A) (n : List A),
        List.LessThan cmp l m -> List.LessThan cmp m n -> List.LessThan cmp l n
  := @List.comparison.transitivity.

Definition data_collection_all_delivers_binary_tree
  : forall (A : Type) (a : A), BinaryTree A
  := fun (A : Type) (a : A) . BinaryTree.Node BinaryTree.Leaf a BinaryTree.Leaf.

Definition data_collection_all_delivers_binary_tree_induction
  : forall (A : Type) (P : BinaryTree A -> Prop),
      P BinaryTree.Leaf ->
      (forall (l : BinaryTree A), P l ->
        forall (a : A) (r : BinaryTree A), P r -> P (BinaryTree.Node l a r)) ->
      (forall (t : BinaryTree A), P t)
  := BinaryTree.induction.

Definition data_collection_all_computes_binary_tree_size
  : forall (A : Type) (a : A) (b : A) (c : A),
      BinaryTree.size
        (BinaryTree.Node
          (BinaryTree.Node BinaryTree.Leaf a BinaryTree.Leaf)
          b
          (BinaryTree.Node BinaryTree.Leaf c BinaryTree.Leaf))
      = 3%n0
  := fun (A : Type) (a : A) (b : A) (c : A) . Identity.reflexivity _.

Definition data_collection_all_computes_binary_tree_height
  : forall (A : Type) (a : A) (b : A) (c : A),
      BinaryTree.height
        (BinaryTree.Node
          (BinaryTree.Node BinaryTree.Leaf a BinaryTree.Leaf)
          b
          (BinaryTree.Node BinaryTree.Leaf c BinaryTree.Leaf))
      = 2%n0
  := fun (A : Type) (a : A) (b : A) (c : A) . Identity.reflexivity _.

Definition data_collection_all_computes_binary_tree_convert_into_list
  : forall (A : Type) (a : A) (b : A) (c : A),
      BinaryTree.convert.into.list
        (BinaryTree.Node
          (BinaryTree.Node BinaryTree.Leaf a BinaryTree.Leaf)
          b
          (BinaryTree.Node BinaryTree.Leaf c BinaryTree.Leaf))
      = (a :: b :: c :: [])%list
  := fun (A : Type) (a : A) (b : A) (c : A) . Identity.reflexivity _.

Definition data_collection_all_computes_binary_tree_mirror
  : forall (A : Type) (a : A) (b : A),
      BinaryTree.mirror
        (BinaryTree.Node (BinaryTree.Node BinaryTree.Leaf a BinaryTree.Leaf) b BinaryTree.Leaf)
      = BinaryTree.Node BinaryTree.Leaf b (BinaryTree.Node BinaryTree.Leaf a BinaryTree.Leaf)
  := fun (A : Type) (a : A) (b : A) . Identity.reflexivity _.

Definition data_collection_all_delivers_binary_tree_contains
  : forall (A : Type) (a : A) (t : BinaryTree A), Prop
  := fun (A : Type) (a : A) (t : BinaryTree A) . BinaryTree.Contains a t.

Definition data_collection_all_delivers_binary_tree_quantifiers
  : forall (A : Type) (P : A -> Prop) (t : BinaryTree A), Prop
  := fun (A : Type) (P : A -> Prop) (t : BinaryTree A) .
      BinaryTree.All P t /\ BinaryTree.Any P t.

Definition data_collection_all_delivers_binary_tree_sized
  : forall (A : Type) (t : BinaryTree A), Nat0
  := fun (A : Type) (t : BinaryTree A) . Sized.cardinality t.

Definition data_collection_all_delivers_binary_tree_membership
  : forall (A : Type) (a : A), Prop
  := fun (A : Type) (a : A) .
      Membership.Contains a (BinaryTree.Node BinaryTree.Leaf a BinaryTree.Leaf).

Definition data_collection_all_delivers_binary_tree_functor
  : forall (A : Type) (t : BinaryTree A), BinaryTree A
  := fun (A : Type) (t : BinaryTree A) . Functor.map (fun (a : A) . a) t.

Definition data_collection_all_delivers_binary_tree_mapping_identity
  : forall (A : Type) (t : BinaryTree A), BinaryTree.map (fun (a : A) . a) t = t
  := BinaryTree.mapping.identity.

Definition data_collection_all_delivers_binary_tree_mapping_composition
  : forall (A : Type) (B : Type) (C : Type) (f : A -> B) (g : B -> C)
      (t : BinaryTree A),
      BinaryTree.map g (BinaryTree.map f t) = BinaryTree.map (fun (a : A) . g (f a)) t
  := BinaryTree.mapping.composition.

Definition data_collection_all_delivers_binary_tree_mapping_preservation_size
  : forall (A : Type) (B : Type) (f : A -> B) (t : BinaryTree A),
      BinaryTree.size (BinaryTree.map f t) = BinaryTree.size t
  := @BinaryTree.mapping.preservation.size.

Definition data_collection_all_delivers_binary_tree_conversion_size
  : forall (A : Type) (t : BinaryTree A),
      List.length (BinaryTree.convert.into.list t) = BinaryTree.size t
  := @BinaryTree.conversion.size.

Definition data_collection_all_delivers_binary_tree_conversion_mapping
  : forall (A : Type) (B : Type) (f : A -> B) (t : BinaryTree A),
      BinaryTree.convert.into.list (BinaryTree.map f t) = List.map f (BinaryTree.convert.into.list t)
  := @BinaryTree.conversion.mapping.

Definition data_collection_all_delivers_binary_tree_height_bound
  : forall (A : Type) (t : BinaryTree A), (BinaryTree.height t <= BinaryTree.size t)%n0
  := @BinaryTree.height.bound.

Definition data_collection_all_delivers_binary_tree_mapping_preservation_height
  : forall (A : Type) (B : Type) (f : A -> B) (t : BinaryTree A),
      BinaryTree.height (BinaryTree.map f t) = BinaryTree.height t
  := @BinaryTree.mapping.preservation.height.

Definition data_collection_all_delivers_binary_tree_mapping_preservation_membership
  : forall (A : Type) (B : Type) (f : A -> B) (a : A) (t : BinaryTree A),
      BinaryTree.Contains a t -> BinaryTree.Contains (f a) (BinaryTree.map f t)
  := @BinaryTree.mapping.preservation.membership.

Definition data_collection_all_delivers_binary_tree_mirroring_involution
  : forall (A : Type) (t : BinaryTree A), BinaryTree.mirror (BinaryTree.mirror t) = t
  := @BinaryTree.mirroring.involution.

Definition data_collection_all_delivers_binary_tree_mirroring_preservation_size
  : forall (A : Type) (t : BinaryTree A),
      BinaryTree.size (BinaryTree.mirror t) = BinaryTree.size t
  := @BinaryTree.mirroring.preservation.size.

Definition data_collection_all_delivers_binary_tree_mirroring_preservation_height
  : forall (A : Type) (t : BinaryTree A),
      BinaryTree.height (BinaryTree.mirror t) = BinaryTree.height t
  := @BinaryTree.mirroring.preservation.height.

Definition data_collection_all_delivers_binary_tree_mirroring_preservation_membership
  : forall (A : Type) (a : A) (t : BinaryTree A),
      BinaryTree.Contains a (BinaryTree.mirror t) <-> BinaryTree.Contains a t
  := @BinaryTree.mirroring.preservation.membership.

Definition data_collection_all_delivers_binary_tree_conversion_mirroring
  : forall (A : Type) (t : BinaryTree A),
      BinaryTree.convert.into.list (BinaryTree.mirror t) = List.reverse (BinaryTree.convert.into.list t)
  := @BinaryTree.conversion.mirroring.

Definition data_collection_all_delivers_binary_tree_conversion_membership
  : forall (A : Type) (a : A) (t : BinaryTree A),
      BinaryTree.Contains a t <-> List.Contains a (BinaryTree.convert.into.list t)
  := @BinaryTree.conversion.membership.

Definition data_collection_all_delivers_binary_tree_conversion_all
  : forall (A : Type) (P : A -> Prop) (t : BinaryTree A),
      BinaryTree.All P t <-> List.All P (BinaryTree.convert.into.list t)
  := @BinaryTree.conversion.all.

Definition data_collection_all_delivers_binary_tree_conversion_any
  : forall (A : Type) (P : A -> Prop) (t : BinaryTree A),
      BinaryTree.Any P t <-> List.Any P (BinaryTree.convert.into.list t)
  := @BinaryTree.conversion.any.

Definition data_collection_all_delivers_binary_tree_quantification_all_specification
  : forall (A : Type) (P : A -> Prop) (t : BinaryTree A),
      BinaryTree.All P t <-> (forall (a : A), BinaryTree.Contains a t -> P a)
  := @BinaryTree.quantification.all.specification.

Definition data_collection_all_delivers_binary_tree_quantification_any_specification
  : forall (A : Type) (P : A -> Prop) (t : BinaryTree A),
      BinaryTree.Any P t <-> (forsome (a : A), BinaryTree.Contains a t /\ P a)
  := @BinaryTree.quantification.any.specification.

Definition data_collection_all_computes_binary_tree_all
  : BinaryTree.all (Nat0.le 2%n0)
      (BinaryTree.Node
        (BinaryTree.Node BinaryTree.Leaf 2%n0 BinaryTree.Leaf)
        5%n0
        (BinaryTree.Node BinaryTree.Leaf 8%n0 BinaryTree.Leaf))
    = true
    /\ BinaryTree.all (Nat0.le 3%n0)
        (BinaryTree.Node
          (BinaryTree.Node BinaryTree.Leaf 2%n0 BinaryTree.Leaf)
          5%n0
          (BinaryTree.Node BinaryTree.Leaf 8%n0 BinaryTree.Leaf))
      = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_collection_all_delivers_binary_tree_quantification_all_reflection
  : forall (A : Type) (p : A -> Bool) (t : BinaryTree A),
      Assert (BinaryTree.all p t) <-> BinaryTree.All (fun (a : A) . Assert (p a)) t
  := @BinaryTree.quantification.all.reflection.

Definition data_collection_all_delivers_bst_ordered
  : forall (A : Type) (lt : A -> A -> Prop) (t : BinaryTree A), Prop
  := fun (A : Type) (lt : A -> A -> Prop) (t : BinaryTree A) . BST.Ordered lt t.

Definition data_collection_all_computes_bst_contains
  : BST.contains Nat0.compare 8%n0
      (BinaryTree.Node
        (BinaryTree.Node BinaryTree.Leaf 2%n0 BinaryTree.Leaf)
        5%n0
        (BinaryTree.Node BinaryTree.Leaf 8%n0 BinaryTree.Leaf))
    = true
    /\ BST.contains Nat0.compare 3%n0
        (BinaryTree.Node
          (BinaryTree.Node BinaryTree.Leaf 2%n0 BinaryTree.Leaf)
          5%n0
          (BinaryTree.Node BinaryTree.Leaf 8%n0 BinaryTree.Leaf))
      = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_collection_all_delivers_bst_search_specification
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop),
      Comparable cmp lt ->
      forall (a : A) (t : BinaryTree A),
        BST.Ordered lt t -> (BST.contains cmp a t = true <-> BinaryTree.Contains a t)
  := @BST.search.specification.

Definition data_collection_all_computes_bst_is_ordered
  : BST.is_ordered Nat0.compare
      (BinaryTree.Node
        (BinaryTree.Node BinaryTree.Leaf 2%n0 BinaryTree.Leaf)
        5%n0
        (BinaryTree.Node BinaryTree.Leaf 8%n0 BinaryTree.Leaf))
    = true
    /\ BST.is_ordered Nat0.compare
        (BinaryTree.Node
          (BinaryTree.Node BinaryTree.Leaf 8%n0 BinaryTree.Leaf)
          5%n0
          (BinaryTree.Node BinaryTree.Leaf 2%n0 BinaryTree.Leaf))
      = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_collection_all_delivers_bst_order_reflection
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop),
      Comparable cmp lt ->
      forall (t : BinaryTree A), Assert (BST.is_ordered cmp t) <-> BST.Ordered lt t
  := @BST.order.reflection.

Definition data_collection_all_delivers_bst_order_sortedness
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop),
      Comparable cmp lt ->
      forall (t : BinaryTree A),
        BST.Ordered lt t -> List.Sorted (Comparable.lt cmp) (BinaryTree.convert.into.list t)
  := @BST.order.sortedness.

Definition data_collection_all_delivers_list_sortedness_concatenation
  : forall (A : Type) (le : A -> A -> Bool),
      (forall (a : A) (b : A) (c : A), le a b = true -> le b c = true -> le a c = true) ->
      forall (l : List A) (a : A) (m : List A),
        List.Sorted le l -> List.Sorted le m ->
        List.All (fun (b : A) . le b a = true) l -> List.All (fun (b : A) . le a b = true) m ->
        List.Sorted le (l ++ a :: m)%list
  := @List.sortedness.concatenation.

Definition data_collection_all_delivers_list_sortedness_mapping
  : forall (A : Type) (B : Type) (le : B -> B -> Bool) (f : A -> B) (l : List A),
      List.Sorted le (List.map f l) <-> List.Sorted (fun (a : A) (b : A) . le (f a) (f b)) l
  := @List.sortedness.mapping.

Definition data_collection_all_computes_list_fold_left
  : List.fold_left
      (fun (acc : List Nat0) (a : Nat0) . (a :: acc)%list) []%list (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    = (3%n0 :: 2%n0 :: 1%n0 :: [])%list
  := Identity.reflexivity _.

Definition data_collection_all_delivers_list_folding_right_composition_over_concatenation
  : forall (A : Type) (B : Type) (f : A -> B -> B) (z : B) (l1 : List A) (l2 : List A),
      List.fold_right f z (l1 ++ l2)%list = List.fold_right f (List.fold_right f z l2) l1
  := @List.folding.right.composition.over.concatenation.

Definition data_collection_all_delivers_list_folding_left_composition_over_concatenation
  : forall (A : Type) (B : Type) (f : B -> A -> B) (z : B) (l1 : List A) (l2 : List A),
      List.fold_left f z (l1 ++ l2)%list = List.fold_left f (List.fold_left f z l1) l2
  := @List.folding.left.composition.over.concatenation.

Definition data_collection_all_delivers_list_folding_left_reversal
  : forall (A : Type) (B : Type) (f : B -> A -> B) (z : B) (l : List A),
      List.fold_left f z l = List.fold_right (fun (a : A) (b : B) . f b a) z (List.reverse l)
  := @List.folding.left.reversal.

Definition data_collection_all_computes_bst_insert
  : BST.insert Nat0.compare 3%n0
      (BinaryTree.Node
        (BinaryTree.Node BinaryTree.Leaf 2%n0 BinaryTree.Leaf)
        5%n0
        (BinaryTree.Node BinaryTree.Leaf 8%n0 BinaryTree.Leaf))
    = BinaryTree.Node
        (BinaryTree.Node
          BinaryTree.Leaf
          2%n0
          (BinaryTree.Node BinaryTree.Leaf 3%n0 BinaryTree.Leaf))
        5%n0
        (BinaryTree.Node BinaryTree.Leaf 8%n0 BinaryTree.Leaf)
  := Identity.reflexivity _.

Definition data_collection_all_computes_bst_insert_present
  : BST.insert Nat0.compare 5%n0 (BinaryTree.Node BinaryTree.Leaf 5%n0 BinaryTree.Leaf)
    = BinaryTree.Node BinaryTree.Leaf 5%n0 BinaryTree.Leaf
  := Identity.reflexivity _.

Definition data_collection_all_computes_bst_insert_in_order
  : BinaryTree.convert.into.list
      (BST.insert Nat0.compare 3%n0
        (BST.insert Nat0.compare 8%n0 (BST.insert Nat0.compare 5%n0 BinaryTree.Leaf)))
    = (3%n0 :: 5%n0 :: 8%n0 :: [])%list
  := Identity.reflexivity _.

Definition data_collection_all_delivers_bst_insertion_all
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop),
      Comparable cmp lt ->
      forall (P : A -> Prop) (a : A) (t : BinaryTree A),
        BinaryTree.All P (BST.insert cmp a t) <-> P a /\ BinaryTree.All P t
  := @BST.insertion.all.

Definition data_collection_all_delivers_bst_insertion_membership
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop),
      Comparable cmp lt ->
      forall (a : A) (b : A) (t : BinaryTree A),
        BinaryTree.Contains b (BST.insert cmp a t) <-> b = a \/ BinaryTree.Contains b t
  := @BST.insertion.membership.

Definition data_collection_all_delivers_bst_insertion_preservation
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop),
      Comparable cmp lt ->
      forall (a : A) (t : BinaryTree A),
        BST.Ordered lt t -> BST.Ordered lt (BST.insert cmp a t)
  := @BST.insertion.preservation.

Definition data_collection_all_delivers_product
  : forall (A : Type) (l : List A), Option A
  := fun (A : Type) (l : List A) . Option.map Product.first (List.pop l).

Definition data_collection_all_delivers_binary_tree_quantification_all_monotonicity
  : forall (A : Type) (P : A -> Prop) (Q : A -> Prop) (t : BinaryTree A),
      (forall (a : A), P a -> Q a) -> BinaryTree.All P t -> BinaryTree.All Q t
  := @BinaryTree.quantification.all.monotonicity.

Definition data_collection_all_computes_bst_pop_minimum
  : BST.pop_minimum
      (BinaryTree.Node
        (BinaryTree.Node BinaryTree.Leaf 2%n0 BinaryTree.Leaf)
        5%n0
        (BinaryTree.Node BinaryTree.Leaf 8%n0 BinaryTree.Leaf))
    = Some
        (Product.introduction
          2%n0
          (BinaryTree.Node
            BinaryTree.Leaf
            5%n0
            (BinaryTree.Node BinaryTree.Leaf 8%n0 BinaryTree.Leaf)))
  := Identity.reflexivity _.

Definition data_collection_all_computes_bst_remove_root
  : BST.remove Nat0.compare 5%n0
      (BinaryTree.Node
        (BinaryTree.Node BinaryTree.Leaf 2%n0 BinaryTree.Leaf)
        5%n0
        (BinaryTree.Node BinaryTree.Leaf 8%n0 BinaryTree.Leaf))
    = BinaryTree.Node (BinaryTree.Node BinaryTree.Leaf 2%n0 BinaryTree.Leaf) 8%n0 BinaryTree.Leaf
  := Identity.reflexivity _.

Definition data_collection_all_computes_bst_remove_absent
  : BST.remove Nat0.compare 9%n0 (BinaryTree.Node BinaryTree.Leaf 5%n0 BinaryTree.Leaf)
    = BinaryTree.Node BinaryTree.Leaf 5%n0 BinaryTree.Leaf
  := Identity.reflexivity _.

Definition data_collection_all_computes_bst_remove_in_order
  : BinaryTree.convert.into.list
      (BST.remove Nat0.compare 5%n0
        (BST.insert Nat0.compare 3%n0
          (BST.insert Nat0.compare 8%n0 (BST.insert Nat0.compare 5%n0 BinaryTree.Leaf))))
    = (3%n0 :: 8%n0 :: [])%list
  := Identity.reflexivity _.

Definition data_collection_all_delivers_bst_extraction_absence_specification
  : forall (A : Type) (t : BinaryTree A), BST.pop_minimum t = None <-> t = BinaryTree.Leaf
  := @BST.extraction.absence.specification.

Definition data_collection_all_delivers_bst_extraction_membership
  : forall (A : Type) (t : BinaryTree A) (m : A) (rest : BinaryTree A),
      BST.pop_minimum t = Some (Product.introduction m rest) ->
      forall (b : A), BinaryTree.Contains b t <-> b = m \/ BinaryTree.Contains b rest
  := @BST.extraction.membership.

Definition data_collection_all_delivers_bst_extraction_minimality
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (t : BinaryTree A) (m : A) (rest : BinaryTree A),
        BST.Ordered lt t -> BST.pop_minimum t = Some (Product.introduction m rest) ->
        BinaryTree.All (fun (b : A) . lt m b) rest
  := @BST.extraction.minimality.

Definition data_collection_all_delivers_bst_extraction_preservation
  : forall (A : Type) (lt : A -> A -> Prop) (t : BinaryTree A) (m : A) (rest : BinaryTree A),
      BST.Ordered lt t -> BST.pop_minimum t = Some (Product.introduction m rest) ->
      BST.Ordered lt rest
  := @BST.extraction.preservation.

Definition data_collection_all_delivers_bst_joining_membership
  : forall (A : Type) (l : BinaryTree A) (r : BinaryTree A) (b : A),
      BinaryTree.Contains b (BST.join l r)
      <-> BinaryTree.Contains b l \/ BinaryTree.Contains b r
  := @BST.joining.membership.

Definition data_collection_all_delivers_bst_joining_preservation
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (b : A) (l : BinaryTree A) (r : BinaryTree A),
        BinaryTree.All (fun (x : A) . lt x b) l ->
        BinaryTree.All (fun (x : A) . lt b x) r ->
        BST.Ordered lt l -> BST.Ordered lt r -> BST.Ordered lt (BST.join l r)
  := @BST.joining.preservation.

Definition data_collection_all_delivers_bst_removal_membership
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop),
      Comparable cmp lt ->
      forall (a : A) (b : A) (t : BinaryTree A),
        BST.Ordered lt t ->
        (BinaryTree.Contains b (BST.remove cmp a t) <-> BinaryTree.Contains b t /\ ~ (b = a))
  := @BST.removal.membership.

Definition data_collection_all_delivers_bst_removal_preservation
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop),
      Comparable cmp lt ->
      forall (a : A) (t : BinaryTree A),
        BST.Ordered lt t -> BST.Ordered lt (BST.remove cmp a t)
  := @BST.removal.preservation.

Definition data_collection_all_delivers_avl
  : forall (A : Type) (a : A), AVL A
  := fun (A : Type) (a : A) . AVL.Node AVL.Leaf a AVL.Leaf 1%n0.

Definition data_collection_all_computes_avl_insert_single_rotation
  : AVL.insert Nat0.compare 3%n0
      (AVL.insert Nat0.compare 2%n0 (AVL.insert Nat0.compare 1%n0 AVL.Leaf))
    = AVL.Node
        (AVL.Node AVL.Leaf 1%n0 AVL.Leaf 1%n0)
        2%n0
        (AVL.Node AVL.Leaf 3%n0 AVL.Leaf 1%n0)
        2%n0
  := Identity.reflexivity _.

Definition data_collection_all_computes_avl_insert_double_rotation
  : AVL.insert Nat0.compare 2%n0
      (AVL.insert Nat0.compare 1%n0 (AVL.insert Nat0.compare 3%n0 AVL.Leaf))
    = AVL.Node
        (AVL.Node AVL.Leaf 1%n0 AVL.Leaf 1%n0)
        2%n0
        (AVL.Node AVL.Leaf 3%n0 AVL.Leaf 1%n0)
        2%n0
  := Identity.reflexivity _.

Definition data_collection_all_computes_avl_insert_sorted_height
  : AVL.height
      (AVL.insert Nat0.compare 7%n0
        (AVL.insert Nat0.compare 6%n0
          (AVL.insert Nat0.compare 5%n0
            (AVL.insert Nat0.compare 4%n0
              (AVL.insert Nat0.compare 3%n0
                (AVL.insert Nat0.compare 2%n0 (AVL.insert Nat0.compare 1%n0 AVL.Leaf)))))))
    = 3%n0
  := Identity.reflexivity _.

Definition data_collection_all_computes_avl_convert_into_tree
  : AVL.convert.into.tree (AVL.Node AVL.Leaf 5%n0 AVL.Leaf 1%n0)
    = BinaryTree.Node BinaryTree.Leaf 5%n0 BinaryTree.Leaf
  := Identity.reflexivity _.

Definition data_collection_all_delivers_avl_construction_measurement
  : forall (A : Type) (l : AVL A) (a : A) (r : AVL A),
      AVL.Measured l -> AVL.Measured r -> AVL.Measured (AVL.node l a r)
  := @AVL.construction.measurement.

Definition data_collection_all_delivers_avl_measurement_specification
  : forall (A : Type) (t : AVL A),
      AVL.Measured t -> AVL.height t = BinaryTree.height (AVL.convert.into.tree t)
  := @AVL.measurement.specification.

Definition data_collection_all_delivers_avl_rotation_right_measurement
  : forall (A : Type) (l : AVL A) (a : A) (r : AVL A),
      AVL.Measured l -> AVL.Measured r -> AVL.Measured (AVL.rotate.right l a r)
  := @AVL.rotation.right.measurement.

Definition data_collection_all_delivers_avl_rotation_right_balance
  : forall (A : Type) (l : AVL A) (a : A) (r : AVL A),
      AVL.Measured l -> AVL.Balanced l -> AVL.Balanced r ->
      AVL.height l = (++ (++ (AVL.height r)))%n0 -> AVL.Balanced (AVL.rotate.right l a r)
  := @AVL.rotation.right.balance.

Definition data_collection_all_delivers_avl_rotation_right_growth
  : forall (A : Type) (l : AVL A) (a : A) (r : AVL A),
      AVL.Measured l -> AVL.Balanced l -> AVL.height l = (++ (++ (AVL.height r)))%n0 ->
      AVL.height (AVL.rotate.right l a r) = AVL.height l
      \/ AVL.height (AVL.rotate.right l a r) = (++ (AVL.height l))%n0
  := @AVL.rotation.right.growth.

Definition data_collection_all_delivers_avl_rotation_left_measurement
  : forall (A : Type) (l : AVL A) (a : A) (r : AVL A),
      AVL.Measured l -> AVL.Measured r -> AVL.Measured (AVL.rotate.left l a r)
  := @AVL.rotation.left.measurement.

Definition data_collection_all_delivers_avl_rotation_left_balance
  : forall (A : Type) (l : AVL A) (a : A) (r : AVL A),
      AVL.Measured r -> AVL.Balanced l -> AVL.Balanced r ->
      AVL.height r = (++ (++ (AVL.height l)))%n0 -> AVL.Balanced (AVL.rotate.left l a r)
  := @AVL.rotation.left.balance.

Definition data_collection_all_delivers_avl_rotation_left_growth
  : forall (A : Type) (l : AVL A) (a : A) (r : AVL A),
      AVL.Measured r -> AVL.Balanced r -> AVL.height r = (++ (++ (AVL.height l)))%n0 ->
      AVL.height (AVL.rotate.left l a r) = AVL.height r
      \/ AVL.height (AVL.rotate.left l a r) = (++ (AVL.height r))%n0
  := @AVL.rotation.left.growth.

Definition data_collection_all_delivers_avl_balancing_measurement
  : forall (A : Type) (l : AVL A) (a : A) (r : AVL A),
      AVL.Measured l -> AVL.Measured r -> AVL.Measured (AVL.balance l a r)
  := @AVL.balancing.measurement.

Definition data_collection_all_delivers_avl_balancing_balance
  : forall (A : Type) (l : AVL A) (a : A) (r : AVL A),
      AVL.Measured l -> AVL.Measured r -> AVL.Balanced l -> AVL.Balanced r ->
      AVL.height l = AVL.height r
        \/ AVL.height l = (++ (AVL.height r))%n0
        \/ AVL.height r = (++ (AVL.height l))%n0
        \/ AVL.height l = (++ (++ (AVL.height r)))%n0
        \/ AVL.height r = (++ (++ (AVL.height l)))%n0 ->
      AVL.Balanced (AVL.balance l a r)
  := @AVL.balancing.balance.

Definition data_collection_all_delivers_avl_insertion_preservation_measurement
  : forall (A : Type) (cmp : A -> A -> Comparison) (a : A) (t : AVL A),
      AVL.Measured t -> AVL.Measured (AVL.insert cmp a t)
  := @AVL.insertion.preservation.measurement.

Definition data_collection_all_delivers_avl_insertion_preservation_balance
  : forall (A : Type) (cmp : A -> A -> Comparison) (a : A) (t : AVL A),
      AVL.Measured t -> AVL.Balanced t -> AVL.Balanced (AVL.insert cmp a t)
  := @AVL.insertion.preservation.balance.

Definition data_collection_all_delivers_avl_insertion_growth
  : forall (A : Type) (cmp : A -> A -> Comparison) (a : A) (t : AVL A),
      AVL.Measured t -> AVL.Balanced t ->
      AVL.height (AVL.insert cmp a t) = AVL.height t
      \/ AVL.height (AVL.insert cmp a t) = (++ (AVL.height t))%n0
  := @AVL.insertion.growth.

Definition data_collection_all_delivers_avl_ordered
  : forall (A : Type) (lt : A -> A -> Prop) (t : AVL A), Prop
  := fun (A : Type) (lt : A -> A -> Prop) (t : AVL A) . AVL.Ordered lt t.

Definition data_collection_all_computes_avl_contains
  : AVL.contains Nat0.compare 3%n0
      (AVL.insert Nat0.compare 3%n0
        (AVL.insert Nat0.compare 2%n0 (AVL.insert Nat0.compare 1%n0 AVL.Leaf)))
    = true
    /\ AVL.contains Nat0.compare 4%n0
        (AVL.insert Nat0.compare 3%n0
          (AVL.insert Nat0.compare 2%n0 (AVL.insert Nat0.compare 1%n0 AVL.Leaf)))
      = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_collection_all_computes_avl_insert_in_order
  : BinaryTree.convert.into.list
      (AVL.convert.into.tree
        (AVL.insert Nat0.compare 1%n0
          (AVL.insert Nat0.compare 3%n0 (AVL.insert Nat0.compare 2%n0 AVL.Leaf))))
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Definition data_collection_all_delivers_avl_search_specification
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop),
      Comparable cmp lt ->
      forall (a : A) (t : AVL A),
        AVL.Ordered lt t ->
        (AVL.contains cmp a t = true <-> BinaryTree.Contains a (AVL.convert.into.tree t))
  := @AVL.search.specification.

Definition data_collection_all_delivers_avl_rotation_right_membership
  : forall (A : Type) (l : AVL A) (a : A) (r : AVL A) (b : A),
      BinaryTree.Contains b (AVL.convert.into.tree (AVL.rotate.right l a r))
      <-> BinaryTree.Contains b (AVL.convert.into.tree (AVL.node l a r))
  := @AVL.rotation.right.membership.

Definition data_collection_all_delivers_avl_rotation_right_order
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : AVL A) (a : A) (r : AVL A),
        AVL.Ordered lt (AVL.node l a r) -> AVL.Ordered lt (AVL.rotate.right l a r)
  := @AVL.rotation.right.order.

Definition data_collection_all_delivers_avl_rotation_left_membership
  : forall (A : Type) (l : AVL A) (a : A) (r : AVL A) (b : A),
      BinaryTree.Contains b (AVL.convert.into.tree (AVL.rotate.left l a r))
      <-> BinaryTree.Contains b (AVL.convert.into.tree (AVL.node l a r))
  := @AVL.rotation.left.membership.

Definition data_collection_all_delivers_avl_rotation_left_order
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : AVL A) (a : A) (r : AVL A),
        AVL.Ordered lt (AVL.node l a r) -> AVL.Ordered lt (AVL.rotate.left l a r)
  := @AVL.rotation.left.order.

Definition data_collection_all_delivers_avl_balancing_membership
  : forall (A : Type) (l : AVL A) (a : A) (r : AVL A) (b : A),
      BinaryTree.Contains b (AVL.convert.into.tree (AVL.balance l a r))
      <-> BinaryTree.Contains b (AVL.convert.into.tree (AVL.node l a r))
  := @AVL.balancing.membership.

Definition data_collection_all_delivers_avl_balancing_order
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (l : AVL A) (a : A) (r : AVL A),
        AVL.Ordered lt (AVL.node l a r) -> AVL.Ordered lt (AVL.balance l a r)
  := @AVL.balancing.order.

Definition data_collection_all_delivers_avl_insertion_membership
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop),
      Comparable cmp lt ->
      forall (a : A) (b : A) (t : AVL A),
        BinaryTree.Contains b (AVL.convert.into.tree (AVL.insert cmp a t))
        <-> b = a \/ BinaryTree.Contains b (AVL.convert.into.tree t)
  := @AVL.insertion.membership.

Definition data_collection_all_delivers_avl_insertion_preservation_order
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop),
      Comparable cmp lt ->
      forall (a : A) (t : AVL A), AVL.Ordered lt t -> AVL.Ordered lt (AVL.insert cmp a t)
  := @AVL.insertion.preservation.order.

Definition data_collection_all_computes_avl_pop
  : AVL.pop
      (AVL.insert Nat0.compare 3%n0
        (AVL.insert Nat0.compare 2%n0 (AVL.insert Nat0.compare 1%n0 AVL.Leaf)))
    = Some
        (Product.introduction
          1%n0
          (AVL.Node AVL.Leaf 2%n0 (AVL.Node AVL.Leaf 3%n0 AVL.Leaf 1%n0) 2%n0))
  := Identity.reflexivity _.

Definition data_collection_all_computes_avl_remove_root
  : AVL.remove Nat0.compare 2%n0
      (AVL.insert Nat0.compare 3%n0
        (AVL.insert Nat0.compare 2%n0 (AVL.insert Nat0.compare 1%n0 AVL.Leaf)))
    = AVL.Node (AVL.Node AVL.Leaf 1%n0 AVL.Leaf 1%n0) 3%n0 AVL.Leaf 2%n0
  := Identity.reflexivity _.

Definition data_collection_all_computes_avl_remove_rotation
  : BinaryTree.convert.into.list
      (AVL.convert.into.tree
        (AVL.remove Nat0.compare 2%n0
          (AVL.remove Nat0.compare 3%n0
            (AVL.remove Nat0.compare 1%n0
              (AVL.insert Nat0.compare 7%n0
                (AVL.insert Nat0.compare 6%n0
                  (AVL.insert Nat0.compare 5%n0
                    (AVL.insert Nat0.compare 4%n0
                      (AVL.insert Nat0.compare 3%n0
                        (AVL.insert Nat0.compare 2%n0
                          (AVL.insert Nat0.compare 1%n0 AVL.Leaf)))))))))))
    = (4%n0 :: 5%n0 :: 6%n0 :: 7%n0 :: [])%list
    /\ AVL.height
        (AVL.remove Nat0.compare 2%n0
          (AVL.remove Nat0.compare 3%n0
            (AVL.remove Nat0.compare 1%n0
              (AVL.insert Nat0.compare 7%n0
                (AVL.insert Nat0.compare 6%n0
                  (AVL.insert Nat0.compare 5%n0
                    (AVL.insert Nat0.compare 4%n0
                      (AVL.insert Nat0.compare 3%n0
                        (AVL.insert Nat0.compare 2%n0
                          (AVL.insert Nat0.compare 1%n0 AVL.Leaf))))))))))
      = 3%n0
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_collection_all_delivers_avl_extraction_absence_specification
  : forall (A : Type) (t : AVL A), AVL.pop t = None <-> t = AVL.Leaf
  := @AVL.extraction.absence.specification.

Definition data_collection_all_delivers_avl_extraction_membership
  : forall (A : Type) (t : AVL A) (m : A) (rest : AVL A),
      AVL.pop t = Some (Product.introduction m rest) ->
      forall (b : A),
        BinaryTree.Contains b (AVL.convert.into.tree t) <-> b = m \/ BinaryTree.Contains b (AVL.convert.into.tree rest)
  := @AVL.extraction.membership.

Definition data_collection_all_delivers_avl_extraction_minimality
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (t : AVL A) (m : A) (rest : AVL A),
        AVL.Ordered lt t -> AVL.pop t = Some (Product.introduction m rest) ->
        BinaryTree.All (fun (b : A) . lt m b) (AVL.convert.into.tree rest)
  := @AVL.extraction.minimality.

Definition data_collection_all_delivers_avl_extraction_preservation_order
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (t : AVL A) (m : A) (rest : AVL A),
        AVL.Ordered lt t -> AVL.pop t = Some (Product.introduction m rest) ->
        AVL.Ordered lt rest
  := @AVL.extraction.preservation.order.

Definition data_collection_all_delivers_avl_extraction_preservation_measurement
  : forall (A : Type) (t : AVL A) (m : A) (rest : AVL A),
      AVL.Measured t -> AVL.pop t = Some (Product.introduction m rest) -> AVL.Measured rest
  := @AVL.extraction.preservation.measurement.

Definition data_collection_all_delivers_avl_extraction_preservation_balance
  : forall (A : Type) (t : AVL A) (m : A) (rest : AVL A),
      AVL.Measured t -> AVL.Balanced t -> AVL.pop t = Some (Product.introduction m rest) ->
      AVL.Balanced rest
  := @AVL.extraction.preservation.balance.

Definition data_collection_all_delivers_avl_extraction_shrinkage
  : forall (A : Type) (t : AVL A) (m : A) (rest : AVL A),
      AVL.Measured t -> AVL.Balanced t -> AVL.pop t = Some (Product.introduction m rest) ->
      AVL.height rest = AVL.height t \/ (++ (AVL.height rest))%n0 = AVL.height t
  := @AVL.extraction.shrinkage.

Definition data_collection_all_delivers_avl_joining_membership
  : forall (A : Type) (l : AVL A) (r : AVL A) (b : A),
      BinaryTree.Contains b (AVL.convert.into.tree (AVL.join l r))
      <-> BinaryTree.Contains b (AVL.convert.into.tree l) \/ BinaryTree.Contains b (AVL.convert.into.tree r)
  := @AVL.joining.membership.

Definition data_collection_all_delivers_avl_joining_preservation_order
  : forall (A : Type) (lt : A -> A -> Prop),
      (forall (x : A) (y : A) (z : A), lt x y -> lt y z -> lt x z) ->
      forall (b : A) (l : AVL A) (r : AVL A),
        BinaryTree.All (fun (x : A) . lt x b) (AVL.convert.into.tree l) ->
        BinaryTree.All (fun (x : A) . lt b x) (AVL.convert.into.tree r) ->
        AVL.Ordered lt l -> AVL.Ordered lt r -> AVL.Ordered lt (AVL.join l r)
  := @AVL.joining.preservation.order.

Definition data_collection_all_delivers_avl_joining_preservation_measurement
  : forall (A : Type) (l : AVL A) (r : AVL A),
      AVL.Measured l -> AVL.Measured r -> AVL.Measured (AVL.join l r)
  := @AVL.joining.preservation.measurement.

Definition data_collection_all_delivers_avl_joining_preservation_balance
  : forall (A : Type) (l : AVL A) (r : AVL A),
      AVL.Measured l -> AVL.Measured r -> AVL.Balanced l -> AVL.Balanced r ->
      AVL.height l = AVL.height r
        \/ AVL.height l = (++ (AVL.height r))%n0
        \/ AVL.height r = (++ (AVL.height l))%n0 ->
      AVL.Balanced (AVL.join l r)
  := @AVL.joining.preservation.balance.

Definition data_collection_all_delivers_avl_removal_membership
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop),
      Comparable cmp lt ->
      forall (a : A) (b : A) (t : AVL A),
        AVL.Ordered lt t ->
        (BinaryTree.Contains b (AVL.convert.into.tree (AVL.remove cmp a t))
          <-> BinaryTree.Contains b (AVL.convert.into.tree t) /\ ~ (b = a))
  := @AVL.removal.membership.

Definition data_collection_all_delivers_avl_removal_preservation_order
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop),
      Comparable cmp lt ->
      forall (a : A) (t : AVL A), AVL.Ordered lt t -> AVL.Ordered lt (AVL.remove cmp a t)
  := @AVL.removal.preservation.order.

Definition data_collection_all_delivers_avl_removal_preservation_measurement
  : forall (A : Type) (cmp : A -> A -> Comparison) (a : A) (t : AVL A),
      AVL.Measured t -> AVL.Measured (AVL.remove cmp a t)
  := @AVL.removal.preservation.measurement.

Definition data_collection_all_delivers_avl_removal_preservation_balance
  : forall (A : Type) (cmp : A -> A -> Comparison) (a : A) (t : AVL A),
      AVL.Measured t -> AVL.Balanced t -> AVL.Balanced (AVL.remove cmp a t)
  := @AVL.removal.preservation.balance.

Definition data_collection_all_delivers_avl_removal_shrinkage
  : forall (A : Type) (cmp : A -> A -> Comparison) (a : A) (t : AVL A),
      AVL.Measured t -> AVL.Balanced t ->
      AVL.height (AVL.remove cmp a t) = AVL.height t
      \/ (++ (AVL.height (AVL.remove cmp a t)))%n0 = AVL.height t
  := @AVL.removal.shrinkage.

Definition data_collection_all_computes_avl_is_valid
  : AVL.is_valid Nat0.compare
      (AVL.insert Nat0.compare 3%n0
        (AVL.insert Nat0.compare 2%n0 (AVL.insert Nat0.compare 1%n0 AVL.Leaf)))
    = true
    /\ AVL.is_measured (AVL.Node AVL.Leaf 1%n0 AVL.Leaf 7%n0) = false
    /\ AVL.is_balanced
        (AVL.Node
          (AVL.Node (AVL.Node AVL.Leaf 1%n0 AVL.Leaf 1%n0) 2%n0 AVL.Leaf 2%n0)
          3%n0
          AVL.Leaf
          3%n0)
      = false
    /\ AVL.is_ordered Nat0.compare
        (AVL.Node (AVL.Node AVL.Leaf 3%n0 AVL.Leaf 1%n0) 2%n0 AVL.Leaf 2%n0)
      = false
  := conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _),
        (conjoin (Identity.reflexivity _), (Identity.reflexivity _))).

Definition data_collection_all_delivers_avl_measurement_reflection
  : forall (A : Type) (t : AVL A), Assert (AVL.is_measured t) <-> AVL.Measured t
  := @AVL.measurement.reflection.

Definition data_collection_all_delivers_avl_equilibrium_reflection
  : forall (A : Type) (t : AVL A), Assert (AVL.is_balanced t) <-> AVL.Balanced t
  := @AVL.equilibrium.reflection.

Definition data_collection_all_delivers_avl_order_reflection
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop),
      Comparable cmp lt ->
      forall (t : AVL A), Assert (AVL.is_ordered cmp t) <-> AVL.Ordered lt t
  := @AVL.order.reflection.

Definition data_collection_all_delivers_avl_validity_reflection
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop),
      Comparable cmp lt ->
      forall (t : AVL A),
        Assert (AVL.is_valid cmp t) <-> AVL.Measured t /\ AVL.Balanced t /\ AVL.Ordered lt t
  := @AVL.validity.reflection.

Definition data_collection_all_delivers_avl_balancing_size
  : forall (A : Type) (l : AVL A) (a : A) (r : AVL A),
      BinaryTree.size (AVL.convert.into.tree (AVL.balance l a r))
      = BinaryTree.size (AVL.convert.into.tree (AVL.node l a r))
  := @AVL.balancing.size.

Definition data_collection_all_delivers_avl_joining_size
  : forall (A : Type) (l : AVL A) (r : AVL A),
      BinaryTree.size (AVL.convert.into.tree (AVL.join l r))
      = (BinaryTree.size (AVL.convert.into.tree l) + BinaryTree.size (AVL.convert.into.tree r))%n0
  := @AVL.joining.size.

Definition data_collection_all_delivers_avl_insertion_size_growth
  : forall (A : Type) (cmp : A -> A -> Comparison) (a : A) (t : AVL A),
      AVL.contains cmp a t = false ->
      BinaryTree.size (AVL.convert.into.tree (AVL.insert cmp a t))
      = (++ (BinaryTree.size (AVL.convert.into.tree t)))%n0
  := @AVL.insertion.size.growth.

Definition data_collection_all_delivers_avl_removal_size_shrinkage
  : forall (A : Type) (cmp : A -> A -> Comparison) (a : A) (t : AVL A),
      AVL.contains cmp a t = true ->
      (++ (BinaryTree.size (AVL.convert.into.tree (AVL.remove cmp a t))))%n0
      = BinaryTree.size (AVL.convert.into.tree t)
  := @AVL.removal.size.shrinkage.

Definition data_collection_all_computes_avl_insert_present_size
  : BinaryTree.size
      (AVL.convert.into.tree
        (AVL.insert Nat0.compare 1%n0 (AVL.insert Nat0.compare 1%n0 AVL.Leaf)))
    = 1%n0
  := Identity.reflexivity _.

Definition data_collection_all_computes_avl_map
  : AVL.map (fun (n : Nat0) . (n + 1)%n0)
      (AVL.insert Nat0.compare 2%n0 (AVL.insert Nat0.compare 1%n0 AVL.Leaf))
    = AVL.Node AVL.Leaf 2%n0 (AVL.Node AVL.Leaf 3%n0 AVL.Leaf 1%n0) 2%n0
  := Identity.reflexivity _.

Definition data_collection_all_delivers_avl_mapping_invariance_height
  : forall (A : Type) (B : Type) (f : A -> B) (t : AVL A),
      AVL.height (AVL.map f t) = AVL.height t
  := @AVL.mapping.invariance.height.

Definition data_collection_all_delivers_avl_mapping_commutation_construction
  : forall (A : Type) (B : Type) (f : A -> B) (l : AVL A) (a : A) (r : AVL A),
      AVL.map f (AVL.node l a r) = AVL.node (AVL.map f l) (f a) (AVL.map f r)
  := @AVL.mapping.commutation.construction.

Definition data_collection_all_delivers_avl_mapping_commutation_rotation_right
  : forall (A : Type) (B : Type) (f : A -> B) (l : AVL A) (a : A) (r : AVL A),
      AVL.map f (AVL.rotate.right l a r) = AVL.rotate.right (AVL.map f l) (f a) (AVL.map f r)
  := @AVL.mapping.commutation.rotation.right.

Definition data_collection_all_delivers_avl_mapping_commutation_rotation_left
  : forall (A : Type) (B : Type) (f : A -> B) (l : AVL A) (a : A) (r : AVL A),
      AVL.map f (AVL.rotate.left l a r) = AVL.rotate.left (AVL.map f l) (f a) (AVL.map f r)
  := @AVL.mapping.commutation.rotation.left.

Definition data_collection_all_delivers_avl_mapping_commutation_balancing
  : forall (A : Type) (B : Type) (f : A -> B) (l : AVL A) (a : A) (r : AVL A),
      AVL.map f (AVL.balance l a r) = AVL.balance (AVL.map f l) (f a) (AVL.map f r)
  := @AVL.mapping.commutation.balancing.

Definition data_collection_all_delivers_avl_mapping_commutation_extraction
  : forall (A : Type) (B : Type) (f : A -> B) (t : AVL A),
      AVL.pop (AVL.map f t) = Option.map (Product.bimap f (AVL.map f)) (AVL.pop t)
  := @AVL.mapping.commutation.extraction.

Definition data_collection_all_delivers_avl_mapping_commutation_joining
  : forall (A : Type) (B : Type) (f : A -> B) (l : AVL A) (r : AVL A),
      AVL.map f (AVL.join l r) = AVL.join (AVL.map f l) (AVL.map f r)
  := @AVL.mapping.commutation.joining.

Definition data_collection_all_delivers_avl_mapping_commutation_conversion_tree
  : forall (A : Type) (B : Type) (f : A -> B) (t : AVL A),
      AVL.convert.into.tree (AVL.map f t) = BinaryTree.map f (AVL.convert.into.tree t)
  := @AVL.mapping.commutation.conversion.tree.

Definition data_collection_all_delivers_avl_mapping_preservation_measurement
  : forall (A : Type) (B : Type) (f : A -> B) (t : AVL A),
      AVL.Measured t -> AVL.Measured (AVL.map f t)
  := @AVL.mapping.preservation.measurement.

Definition data_collection_all_delivers_avl_mapping_preservation_balance
  : forall (A : Type) (B : Type) (f : A -> B) (t : AVL A),
      AVL.Balanced t -> AVL.Balanced (AVL.map f t)
  := @AVL.mapping.preservation.balance.

Definition data_collection_all_delivers_avl_mapping_preservation_size
  : forall (A : Type) (B : Type) (f : A -> B) (t : AVL A),
      BinaryTree.size (AVL.convert.into.tree (AVL.map f t))
      = BinaryTree.size (AVL.convert.into.tree t)
  := @AVL.mapping.preservation.size.

Definition data_collection_all_delivers_avl_mapping_preservation_membership
  : forall (A : Type) (B : Type) (f : A -> B) (a : A) (t : AVL A),
      BinaryTree.Contains a (AVL.convert.into.tree t)
      -> BinaryTree.Contains (f a) (AVL.convert.into.tree (AVL.map f t))
  := @AVL.mapping.preservation.membership.

Definition data_collection_all_delivers_sorted_set
  : SortedSet Nat0.compare
  := SortedSet.empty Nat0.compare.

Definition data_collection_all_computes_sorted_set_convert_into_list
  : SortedSet.convert.into.list
      (SortedSet.insert 2%n0
        (SortedSet.insert 3%n0 (SortedSet.insert 1%n0 (SortedSet.empty Nat0.compare))))
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
  := Identity.reflexivity _.

Definition data_collection_all_computes_sorted_set_contains
  : SortedSet.contains 3%n0
      (SortedSet.insert 2%n0
        (SortedSet.insert 3%n0 (SortedSet.insert 1%n0 (SortedSet.empty Nat0.compare))))
    = true
    /\ SortedSet.contains 4%n0
        (SortedSet.insert 2%n0
          (SortedSet.insert 3%n0 (SortedSet.insert 1%n0 (SortedSet.empty Nat0.compare))))
      = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_collection_all_computes_sorted_set_insert_present
  : SortedSet.insert 1%n0 (SortedSet.insert 1%n0 (SortedSet.empty Nat0.compare))
    = SortedSet.insert 1%n0 (SortedSet.empty Nat0.compare)
  := SortedSet.conversion.injectivity
      (SortedSet.insert 1%n0 (SortedSet.insert 1%n0 (SortedSet.empty Nat0.compare)))
      (SortedSet.insert 1%n0 (SortedSet.empty Nat0.compare))
      (Identity.reflexivity _).

Definition data_collection_all_delivers_sorted_set_conversion_injectivity
  : forall (A : Type) (cmp : A -> A -> Comparison) (s1 : SortedSet cmp) (s2 : SortedSet cmp),
      SortedSet.convert.into.avl s1 = SortedSet.convert.into.avl s2 -> s1 = s2
  := @SortedSet.conversion.injectivity.

Definition data_collection_all_delivers_sorted_set_emptiness
  : forall (A : Type) (cmp : A -> A -> Comparison) (a : A),
      SortedSet.contains a (SortedSet.empty cmp) = false
  := @SortedSet.emptiness.

Definition data_collection_all_delivers_sorted_set_insertion_membership
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Comparable cmp lt) (a : A) (b : A) (s : SortedSet cmp),
      SortedSet.contains b (SortedSet.insert a s) = true
      <-> b = a \/ SortedSet.contains b s = true
  := @SortedSet.insertion.membership.

Definition data_collection_all_computes_sorted_set_remove
  : SortedSet.convert.into.list
      (SortedSet.remove 2%n0
        (SortedSet.insert 2%n0
          (SortedSet.insert 3%n0 (SortedSet.insert 1%n0 (SortedSet.empty Nat0.compare)))))
    = (1%n0 :: 3%n0 :: [])%list
    /\ SortedSet.size
        (SortedSet.remove 2%n0
          (SortedSet.insert 2%n0
            (SortedSet.insert 3%n0 (SortedSet.insert 1%n0 (SortedSet.empty Nat0.compare)))))
      = 2%n0
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_collection_all_delivers_sorted_set_removal_membership
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Comparable cmp lt) (a : A) (b : A) (s : SortedSet cmp),
      SortedSet.contains b (SortedSet.remove a s) = true
      <-> SortedSet.contains b s = true /\ ~ (b = a)
  := @SortedSet.removal.membership.

Definition data_collection_all_delivers_sorted_set_conversion_size
  : forall (A : Type) (cmp : A -> A -> Comparison) (s : SortedSet cmp),
      (|| SortedSet.convert.into.list s ||)%list = SortedSet.size s
  := @SortedSet.conversion.size.

Definition data_collection_all_delivers_sorted_set_insertion_size_growth
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Comparable cmp lt) (a : A) (s : SortedSet cmp),
      SortedSet.contains a s = false ->
      SortedSet.size (SortedSet.insert a s) = (++ (SortedSet.size s))%n0
  := @SortedSet.insertion.size.growth.

Definition data_collection_all_delivers_sorted_set_insertion_size_invariance
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Comparable cmp lt) (a : A) (s : SortedSet cmp),
      SortedSet.contains a s = true -> SortedSet.size (SortedSet.insert a s) = SortedSet.size s
  := @SortedSet.insertion.size.invariance.

Definition data_collection_all_delivers_sorted_set_removal_size_shrinkage
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Comparable cmp lt) (a : A) (s : SortedSet cmp),
      SortedSet.contains a s = true ->
      (++ (SortedSet.size (SortedSet.remove a s)))%n0 = SortedSet.size s
  := @SortedSet.removal.size.shrinkage.

Definition data_collection_all_delivers_sorted_set_removal_size_invariance
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Comparable cmp lt) (a : A) (s : SortedSet cmp),
      SortedSet.contains a s = false -> SortedSet.size (SortedSet.remove a s) = SortedSet.size s
  := @SortedSet.removal.size.invariance.

Definition data_collection_all_computes_sorted_set_convert_from_list_fold
  : SortedSet.convert.into.list
      (SortedSet.convert.from.list Nat0.compare (3%n0 :: 1%n0 :: 3%n0 :: 2%n0 :: [])%list)
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ SortedSet.fold
        (fun (acc : Nat0) (a : Nat0) . (acc + a)%n0) 0%n0
        (SortedSet.convert.from.list Nat0.compare (3%n0 :: 1%n0 :: 3%n0 :: 2%n0 :: [])%list)
      = 6%n0
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_collection_all_delivers_sorted_set_conversion_list_emptiness
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop) (C : Comparable cmp lt),
      @SortedSet.convert.from.list A cmp lt C []%list = SortedSet.empty cmp
  := @SortedSet.conversion.list.emptiness.

Definition data_collection_all_delivers_sorted_set_conversion_list_appending
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Comparable cmp lt) (l : List A) (a : A),
      SortedSet.convert.from.list cmp (List.append l a)
      = SortedSet.insert a (SortedSet.convert.from.list cmp l)
  := @SortedSet.conversion.list.appending.

Definition data_collection_all_delivers_sorted_set_conversion_list_membership
  : forall (A : Type) (cmp : A -> A -> Comparison) (lt : A -> A -> Prop)
      (C : Comparable cmp lt) (a : A) (l : List A),
      SortedSet.contains a (SortedSet.convert.from.list cmp l) = true <-> (l contains_member a)%list
  := @SortedSet.conversion.list.membership.

Definition data_collection_all_delivers_sorted_map
  : SortedMap Nat0.compare Bool
  := SortedMap.empty Nat0.compare.

Definition data_collection_all_computes_sorted_map_convert_into_list
  : SortedMap.convert.into.list
      (SortedMap.insert 2%n0 false
        (SortedMap.insert 3%n0 true
          (SortedMap.insert 1%n0 true (SortedMap.insert 2%n0 true (SortedMap.empty Nat0.compare)))))
    = (Product.introduction 1%n0 true
        :: Product.introduction 2%n0 false
        :: Product.introduction 3%n0 true
        :: [])%list
  := Identity.reflexivity _.

Definition data_collection_all_computes_sorted_map_find
  : SortedMap.find 2%n0
      (SortedMap.insert 2%n0 false
        (SortedMap.insert 3%n0 true
          (SortedMap.insert 1%n0 true (SortedMap.insert 2%n0 true (SortedMap.empty Nat0.compare)))))
    = Some false
    /\ SortedMap.find 4%n0
        (SortedMap.insert 2%n0 false
          (SortedMap.insert 3%n0 true
            (SortedMap.insert 1%n0 true
              (SortedMap.insert 2%n0 true (SortedMap.empty Nat0.compare)))))
      = None
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_collection_all_computes_sorted_map_contains
  : SortedMap.contains 3%n0
      (SortedMap.insert 2%n0 false
        (SortedMap.insert 3%n0 true
          (SortedMap.insert 1%n0 true (SortedMap.insert 2%n0 true (SortedMap.empty Nat0.compare)))))
    = true
    /\ SortedMap.contains 4%n0
        (SortedMap.insert 2%n0 false
          (SortedMap.insert 3%n0 true
            (SortedMap.insert 1%n0 true
              (SortedMap.insert 2%n0 true (SortedMap.empty Nat0.compare)))))
      = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_collection_all_computes_sorted_map_size
  : SortedMap.size
      (SortedMap.insert 2%n0 false
        (SortedMap.insert 3%n0 true
          (SortedMap.insert 1%n0 true (SortedMap.insert 2%n0 true (SortedMap.empty Nat0.compare)))))
    = 3%n0
  := Identity.reflexivity _.

Definition data_collection_all_computes_sorted_map_remove
  : SortedMap.convert.into.list
      (SortedMap.remove 2%n0
        (SortedMap.insert 3%n0 true
          (SortedMap.insert 1%n0 true (SortedMap.insert 2%n0 true (SortedMap.empty Nat0.compare)))))
    = (Product.introduction 1%n0 true :: Product.introduction 3%n0 true :: [])%list
    /\ SortedMap.find 2%n0
        (SortedMap.remove 2%n0
          (SortedMap.insert 3%n0 true
            (SortedMap.insert 1%n0 true
              (SortedMap.insert 2%n0 true (SortedMap.empty Nat0.compare)))))
      = None
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_collection_all_delivers_sorted_map_tree_insertion_projection
  : forall (K : Type) (V : Type) (cmp : K -> K -> Comparison) (lt : K -> K -> Prop),
      Comparable cmp lt ->
      forall (k : K) (v : V) (t : AVL (Product K V)),
        AVL.map Product.first (SortedMap.tree.insert cmp k v t)
        = AVL.insert cmp k (AVL.map Product.first t)
  := @SortedMap.tree.insertion.projection.

Definition data_collection_all_delivers_sorted_map_tree_insertion_validity
  : forall (K : Type) (V : Type) (cmp : K -> K -> Comparison) (lt : K -> K -> Prop),
      Comparable cmp lt ->
      forall (k : K) (v : V) (t : AVL (Product K V)),
        Assert (AVL.is_valid cmp (AVL.map Product.first t)) ->
        Assert (AVL.is_valid cmp (AVL.map Product.first (SortedMap.tree.insert cmp k v t)))
  := @SortedMap.tree.insertion.validity.

Definition data_collection_all_delivers_sorted_map_tree_removal_projection
  : forall (K : Type) (V : Type) (cmp : K -> K -> Comparison) (k : K) (t : AVL (Product K V)),
      AVL.map Product.first (SortedMap.tree.remove cmp k t)
      = AVL.remove cmp k (AVL.map Product.first t)
  := @SortedMap.tree.removal.projection.

Definition data_collection_all_delivers_sorted_map_tree_removal_validity
  : forall (K : Type) (V : Type) (cmp : K -> K -> Comparison) (lt : K -> K -> Prop),
      Comparable cmp lt ->
      forall (k : K) (t : AVL (Product K V)),
        Assert (AVL.is_valid cmp (AVL.map Product.first t)) ->
        Assert (AVL.is_valid cmp (AVL.map Product.first (SortedMap.tree.remove cmp k t)))
  := @SortedMap.tree.removal.validity.

Definition data_collection_all_delivers_sorted_map_tree_insertion_membership
  : forall (K : Type) (V : Type) (cmp : K -> K -> Comparison) (lt : K -> K -> Prop),
      Comparable cmp lt ->
      forall (k : K) (v : V) (t : AVL (Product K V)) (p : Product K V),
        AVL.Ordered lt (AVL.map Product.first t) ->
        (BinaryTree.Contains p (AVL.convert.into.tree (SortedMap.tree.insert cmp k v t))
          <-> p = Product.introduction k v
              \/ (BinaryTree.Contains p (AVL.convert.into.tree t) /\ ~ (Product.first p = k)))
  := @SortedMap.tree.insertion.membership.

Definition data_collection_all_delivers_sorted_map_tree_removal_membership
  : forall (K : Type) (V : Type) (cmp : K -> K -> Comparison) (lt : K -> K -> Prop),
      Comparable cmp lt ->
      forall (k : K) (t : AVL (Product K V)) (p : Product K V),
        AVL.Ordered lt (AVL.map Product.first t) ->
        (BinaryTree.Contains p (AVL.convert.into.tree (SortedMap.tree.remove cmp k t))
          <-> BinaryTree.Contains p (AVL.convert.into.tree t) /\ ~ (Product.first p = k))
  := @SortedMap.tree.removal.membership.

Definition data_collection_all_delivers_sorted_map_tree_search_specification
  : forall (K : Type) (V : Type) (cmp : K -> K -> Comparison) (lt : K -> K -> Prop),
      Comparable cmp lt ->
      forall (k : K) (v : V) (t : AVL (Product K V)),
        AVL.Ordered lt (AVL.map Product.first t) ->
        (SortedMap.tree.find cmp k t = Some v
          <-> BinaryTree.Contains (Product.introduction k v) (AVL.convert.into.tree t))
  := @SortedMap.tree.search.specification.

Definition data_collection_all_delivers_sorted_map_conversion_injectivity
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type)
      (m1 : SortedMap cmp V) (m2 : SortedMap cmp V),
      SortedMap.convert.into.avl m1 = SortedMap.convert.into.avl m2 -> m1 = m2
  := @SortedMap.conversion.injectivity.

Definition data_collection_all_delivers_sorted_map_conversion_size
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (m : SortedMap cmp V),
      (|| SortedMap.convert.into.list m ||)%list = SortedMap.size m
  := @SortedMap.conversion.size.

Definition data_collection_all_delivers_sorted_map_conversion_order
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Comparable cmp lt) (m : SortedMap cmp V),
      List.Sorted
        (fun (p : Product K V) (q : Product K V) .
          Comparable.lt cmp (Product.first p) (Product.first q))
        (SortedMap.convert.into.list m)
  := @SortedMap.conversion.order.

Definition data_collection_all_delivers_sorted_map_order
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Comparable cmp lt) (m : SortedMap cmp V),
      AVL.Ordered lt (AVL.map Product.first (SortedMap.convert.into.avl m))
  := @SortedMap.order.

Definition data_collection_all_delivers_sorted_map_emptiness
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (k : K),
      SortedMap.find k (@SortedMap.empty K cmp V) = None
  := @SortedMap.emptiness.

Definition data_collection_all_delivers_sorted_map_membership_projection
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (k : K) (m : SortedMap cmp V),
      SortedMap.contains k m
      = AVL.contains cmp k (AVL.map Product.first (SortedMap.convert.into.avl m))
  := @SortedMap.membership.projection.

Definition data_collection_all_delivers_sorted_map_membership_specification
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (k : K) (m : SortedMap cmp V),
      SortedMap.contains k m = true <-> (forsome (v : V), SortedMap.find k m = Some v)
  := @SortedMap.membership.specification.

Definition data_collection_all_delivers_sorted_map_insertion_retrieval
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Comparable cmp lt) (k : K) (v : V) (m : SortedMap cmp V),
      SortedMap.find k (SortedMap.insert k v m) = Some v
  := @SortedMap.insertion.retrieval.

Definition data_collection_all_delivers_sorted_map_insertion_independence
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Comparable cmp lt) (j : K) (k : K) (v : V) (m : SortedMap cmp V),
      ~ (j = k) -> SortedMap.find j (SortedMap.insert k v m) = SortedMap.find j m
  := @SortedMap.insertion.independence.

Definition data_collection_all_delivers_sorted_map_insertion_size_growth
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Comparable cmp lt) (k : K) (v : V) (m : SortedMap cmp V),
      SortedMap.contains k m = false ->
      SortedMap.size (SortedMap.insert k v m) = (++ (SortedMap.size m))%n0
  := @SortedMap.insertion.size.growth.

Definition data_collection_all_delivers_sorted_map_insertion_size_invariance
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Comparable cmp lt) (k : K) (v : V) (m : SortedMap cmp V),
      SortedMap.contains k m = true -> SortedMap.size (SortedMap.insert k v m) = SortedMap.size m
  := @SortedMap.insertion.size.invariance.

Definition data_collection_all_delivers_sorted_map_removal_absence
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Comparable cmp lt) (k : K) (m : SortedMap cmp V),
      SortedMap.find k (SortedMap.remove k m) = None
  := @SortedMap.removal.absence.

Definition data_collection_all_delivers_sorted_map_removal_independence
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Comparable cmp lt) (j : K) (k : K) (m : SortedMap cmp V),
      ~ (j = k) -> SortedMap.find j (SortedMap.remove k m) = SortedMap.find j m
  := @SortedMap.removal.independence.

Definition data_collection_all_delivers_sorted_map_removal_size_shrinkage
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Comparable cmp lt) (k : K) (m : SortedMap cmp V),
      SortedMap.contains k m = true ->
      (++ (SortedMap.size (SortedMap.remove k m)))%n0 = SortedMap.size m
  := @SortedMap.removal.size.shrinkage.

Definition data_collection_all_delivers_sorted_map_removal_size_invariance
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Comparable cmp lt) (k : K) (m : SortedMap cmp V),
      SortedMap.contains k m = false -> SortedMap.size (SortedMap.remove k m) = SortedMap.size m
  := @SortedMap.removal.size.invariance.

Definition data_collection_all_computes_sorted_map_convert_from_list
  : SortedMap.convert.into.list
      (SortedMap.convert.from.list Nat0.compare
        (Product.introduction 2%n0 true
          :: Product.introduction 1%n0 false
          :: Product.introduction 2%n0 false
          :: [])%list)
    = (Product.introduction 1%n0 false :: Product.introduction 2%n0 false :: [])%list
  := Identity.reflexivity _.

Definition data_collection_all_delivers_sorted_map_conversion_list_emptiness
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Comparable cmp lt),
      @SortedMap.convert.from.list K cmp V lt C []%list = SortedMap.empty cmp
  := @SortedMap.conversion.list.emptiness.

Definition data_collection_all_delivers_sorted_map_conversion_list_appending
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Comparable cmp lt) (l : List (Product K V)) (p : Product K V),
      SortedMap.convert.from.list cmp (List.append l p)
      = SortedMap.insert (Product.first p) (Product.second p) (SortedMap.convert.from.list cmp l)
  := @SortedMap.conversion.list.appending.

Definition data_collection_all_delivers_sorted_map_conversion_list_retrieval
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Comparable cmp lt) (l : List (Product K V)) (k : K) (v : V),
      SortedMap.find k (SortedMap.convert.from.list cmp (List.append l (Product.introduction k v)))
      = Some v
  := @SortedMap.conversion.list.retrieval.

Definition data_collection_all_delivers_sorted_map_conversion_list_independence
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Comparable cmp lt) (l : List (Product K V)) (p : Product K V) (j : K),
      ~ (j = Product.first p) ->
      SortedMap.find j (SortedMap.convert.from.list cmp (List.append l p))
      = SortedMap.find j (SortedMap.convert.from.list cmp l)
  := @SortedMap.conversion.list.independence.

Definition data_collection_all_computes_sorted_map_keys_values_fold
  : SortedMap.keys
      (SortedMap.insert 2%n0 false
        (SortedMap.insert 3%n0 true
          (SortedMap.insert 1%n0 true (SortedMap.insert 2%n0 true (SortedMap.empty Nat0.compare)))))
    = (1%n0 :: 2%n0 :: 3%n0 :: [])%list
    /\ SortedMap.values
        (SortedMap.insert 2%n0 false
          (SortedMap.insert 3%n0 true
            (SortedMap.insert 1%n0 true
              (SortedMap.insert 2%n0 true (SortedMap.empty Nat0.compare)))))
      = (true :: false :: true :: [])%list
    /\ SortedMap.fold
        (fun (acc : Nat0) (k : Nat0) (v : Bool) . (acc + k)%n0) 0%n0
        (SortedMap.insert 2%n0 false
          (SortedMap.insert 3%n0 true
            (SortedMap.insert 1%n0 true
              (SortedMap.insert 2%n0 true (SortedMap.empty Nat0.compare)))))
      = 6%n0
  := conjoin (Identity.reflexivity _), (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Definition data_collection_all_delivers_sorted_map_keys_order
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Comparable cmp lt) (m : SortedMap cmp V),
      List.Sorted (Comparable.lt cmp) (SortedMap.keys m)
  := @SortedMap.keys.order.

Definition data_collection_all_delivers_sorted_map_keys_length
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (m : SortedMap cmp V),
      (|| SortedMap.keys m ||)%list = SortedMap.size m
  := @SortedMap.keys.length.

Definition data_collection_all_delivers_sorted_map_keys_membership
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (lt : K -> K -> Prop)
      (C : Comparable cmp lt) (k : K) (m : SortedMap cmp V),
      SortedMap.contains k m = true <-> (SortedMap.keys m contains_member k)%list
  := @SortedMap.keys.membership.

Definition data_collection_all_delivers_sorted_map_values_length
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (m : SortedMap cmp V),
      (|| SortedMap.values m ||)%list = SortedMap.size m
  := @SortedMap.values.length.

Definition data_collection_all_computes_sorted_map_map
  : SortedMap.find 2%n0
      (SortedMap.map Bool.negate
        (SortedMap.insert 2%n0 false
          (SortedMap.insert 3%n0 true
            (SortedMap.insert 1%n0 true
              (SortedMap.insert 2%n0 true (SortedMap.empty Nat0.compare))))))
    = Some true
    /\ SortedMap.values
        (SortedMap.map Bool.negate
          (SortedMap.insert 2%n0 false
            (SortedMap.insert 3%n0 true
              (SortedMap.insert 1%n0 true
                (SortedMap.insert 2%n0 true (SortedMap.empty Nat0.compare))))))
      = (false :: true :: false :: [])%list
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_collection_all_delivers_avl_mapping_composition
  : forall (A : Type) (B : Type) (C : Type) (f : A -> B) (g : B -> C) (t : AVL A),
      AVL.map g (AVL.map f t) = AVL.map (fun (a : A) . g (f a)) t
  := @AVL.mapping.composition.

Definition data_collection_all_delivers_avl_mapping_extensionality
  : forall (A : Type) (B : Type) (f : A -> B) (g : A -> B) (t : AVL A),
      (forall (a : A), f a = g a) -> AVL.map f t = AVL.map g t
  := @AVL.mapping.extensionality.

Definition data_collection_all_delivers_sorted_map_tree_mapping_projection
  : forall (K : Type) (V : Type) (W : Type) (f : V -> W) (t : AVL (Product K V)),
      AVL.map Product.first (AVL.map (Product.map_second f) t) = AVL.map Product.first t
  := @SortedMap.tree.mapping.projection.

Definition data_collection_all_delivers_sorted_map_tree_mapping_validity
  : forall (K : Type) (V : Type) (W : Type) (cmp : K -> K -> Comparison) (f : V -> W)
      (t : AVL (Product K V)),
      Assert (AVL.is_valid cmp (AVL.map Product.first t)) ->
      Assert (AVL.is_valid cmp (AVL.map Product.first (AVL.map (Product.map_second f) t)))
  := @SortedMap.tree.mapping.validity.

Definition data_collection_all_delivers_sorted_map_mapping_search
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (W : Type)
      (f : V -> W) (k : K) (m : SortedMap cmp V),
      SortedMap.find k (SortedMap.map f m) = Option.map f (SortedMap.find k m)
  := @SortedMap.mapping.search.

Definition data_collection_all_delivers_sorted_map_mapping_keys
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (W : Type)
      (f : V -> W) (m : SortedMap cmp V),
      SortedMap.keys (SortedMap.map f m) = SortedMap.keys m
  := @SortedMap.mapping.keys.

Definition data_collection_all_delivers_sorted_map_mapping_values
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (W : Type)
      (f : V -> W) (m : SortedMap cmp V),
      SortedMap.values (SortedMap.map f m) = List.map f (SortedMap.values m)
  := @SortedMap.mapping.values.

Definition data_collection_all_delivers_sorted_map_mapping_size
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type) (W : Type)
      (f : V -> W) (m : SortedMap cmp V),
      SortedMap.size (SortedMap.map f m) = SortedMap.size m
  := @SortedMap.mapping.size.
