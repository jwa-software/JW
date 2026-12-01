(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Types.All.

Definition types_all_delivers_some
  : forall (A : Type) (B : Type) (f : A -> B) (a : A),
      ~ (true = false) -> Option.map f (Some a) = Some (f a)
  := fun (A : Type) (B : Type) (f : A -> B) (a : A) (_ : ~ (true = false)) .
      Identity.reflexivity (Some (f a)).

Definition types_all_delivers_none
  : forall (A : Type),
      Option.map (fun (a : A) . a) None = None
  := fun (A : Type) .
      Identity.reflexivity None.

Definition types_all_delivers_option_binding_left_identity
  : forall (A : Type) (B : Type) (a : A) (f : A -> Option B), Option.bind (Some a) f = f a
  := @Option.binding.left.identity.

Definition types_all_delivers_option_binding_right_identity
  : forall (A : Type) (o : Option A), Option.bind o (fun (a : A) . Some a) = o
  := @Option.binding.right.identity.

Definition types_all_delivers_option_binding_associativity
  : forall (A : Type) (B : Type) (C : Type) (o : Option A) (f : A -> Option B)
      (g : B -> Option C),
      Option.bind (Option.bind o f) g = Option.bind o (fun (a : A) . Option.bind (f a) g)
  := @Option.binding.associativity.

Definition types_all_computes_option_bind
  : Option.bind (Some true)
      (fun (b : Bool) . match b with | true => None | false => Some b end)
    = None
  := Identity.reflexivity _.

Definition types_all_computes_option_bind_of_a_value
  : Option.bind (Some false) (fun (b : Bool) . Some (Bool.negate b)) = Some true
  := Identity.reflexivity _.

Definition types_all_delivers_option_defaulting_retraction
  : forall (A : Type) (d : A) (a : A), Option.unwrap_or d (Some a) = a
  := @Option.defaulting.retraction.

Definition types_all_delivers_option_defaulting_fallback
  : forall (A : Type) (d : A), Option.unwrap_or d None = d
  := @Option.defaulting.fallback.

Definition types_all_delivers_option_unwrapping_retraction
  : forall (A : Type) (a : A) (h : ~ (Some a = None)), Option.unwrap (Some a) h = a
  := @Option.unwrapping.retraction.

Definition types_all_delivers_option_unwrapping_restoration
  : forall (A : Type) (o : Option A) (h : ~ (o = None)), Some (Option.unwrap o h) = o
  := @Option.unwrapping.restoration.

Definition types_all_delivers_option_unwrapping_irrelevance
  : forall (A : Type) (o : Option A) (h1 : ~ (o = None)) (h2 : ~ (o = None)),
      Option.unwrap o h1 = Option.unwrap o h2
  := @Option.unwrapping.irrelevance.

Definition types_all_delivers_option_classification_some_specification
  : forall (A : Type) (o : Option A),
      Option.is_some o = true <-> forsome (a : A), o = Some a
  := @Option.classification.some.specification.

Definition types_all_delivers_option_classification_none_specification
  : forall (A : Type) (o : Option A), Option.is_none o = true <-> o = None
  := @Option.classification.none.specification.

Definition types_all_computes_option_is_some
  : Option.is_some (Some true) = true /\ Option.is_some (@None Bool) = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition types_all_computes_option_is_none
  : Option.is_none (Some true) = false /\ Option.is_none (@None Bool) = true
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition types_all_delivers_option_unwrap_or_of_a_value
  : Option.unwrap_or false (Some true) = true
  := Identity.reflexivity true.

Theorem types_all_delivers_some_is_not_none
  : ~ (Some true = None).
Proof.
  simpl (~ _) in |- *.
  intro e.
  ex e quodlibet.
Qed.

Definition types_all_delivers_option_unwrap_of_a_value
  : Option.unwrap (Some true) types_all_delivers_some_is_not_none = true
  := Identity.reflexivity true.

Definition types_all_delivers_result_distinctness
  : forall (A : Type) (E : Type) (a : A) (e : E), ~ (Result.Ok a = Result.Error e)
  := @Result.distinctness.

Definition types_all_delivers_result_ok_injectivity
  : forall (A : Type) (E : Type) (a : A) (b : A), @Result.Ok A E a = Result.Ok b -> a = b
  := @Result.ok.injectivity.

Definition types_all_delivers_result_error_injectivity
  : forall (A : Type) (E : Type) (e : E) (f : E), @Result.Error A E e = Result.Error f -> e = f
  := @Result.error.injectivity.

Definition types_all_delivers_result_mapping_identity
  : forall (A : Type) (E : Type) (r : Result A E), Result.map (fun (a : A) . a) r = r
  := @Result.mapping.identity.

Definition types_all_delivers_result_mapping_composition
  : forall (A : Type) (B : Type) (C : Type) (E : Type) (f : A -> B) (g : B -> C)
      (r : Result A E),
      Result.map g (Result.map f r) = Result.map (fun (a : A) . g (f a)) r
  := @Result.mapping.composition.

Definition types_all_delivers_result_mapping_error_identity
  : forall (A : Type) (E : Type) (r : Result A E), Result.map_error (fun (e : E) . e) r = r
  := @Result.mapping.error.identity.

Definition types_all_delivers_result_mapping_error_composition
  : forall (A : Type) (E : Type) (F : Type) (G : Type) (f : E -> F) (g : F -> G)
      (r : Result A E),
      Result.map_error g (Result.map_error f r) = Result.map_error (fun (e : E) . g (f e)) r
  := @Result.mapping.error.composition.

Definition types_all_delivers_result_binding_left_identity
  : forall (A : Type) (B : Type) (E : Type) (a : A) (f : A -> Result B E),
      Result.bind (Result.Ok a) f = f a
  := @Result.binding.left.identity.

Definition types_all_delivers_result_binding_right_identity
  : forall (A : Type) (E : Type) (r : Result A E),
      Result.bind r (fun (a : A) . Result.Ok a) = r
  := @Result.binding.right.identity.

Definition types_all_delivers_result_binding_associativity
  : forall (A : Type) (B : Type) (C : Type) (E : Type) (r : Result A E)
      (f : A -> Result B E) (g : B -> Result C E),
      Result.bind (Result.bind r f) g = Result.bind r (fun (a : A) . Result.bind (f a) g)
  := @Result.binding.associativity.

Definition types_all_delivers_result_defaulting_retraction
  : forall (A : Type) (E : Type) (d : A) (a : A), Result.unwrap_or d (@Result.Ok A E a) = a
  := @Result.defaulting.retraction.

Definition types_all_delivers_result_defaulting_fallback
  : forall (A : Type) (E : Type) (d : A) (e : E), Result.unwrap_or d (@Result.Error A E e) = d
  := @Result.defaulting.fallback.

Definition types_all_delivers_result_classification_ok_specification
  : forall (A : Type) (E : Type) (r : Result A E),
      Result.is_ok r = true <-> forsome (a : A), r = Result.Ok a
  := @Result.classification.ok.specification.

Definition types_all_delivers_result_classification_error_specification
  : forall (A : Type) (E : Type) (r : Result A E),
      Result.is_error r = true <-> forsome (e : E), r = Result.Error e
  := @Result.classification.error.specification.

Definition types_all_delivers_result_conversion_option_retraction
  : forall (A : Type) (E : Type) (e : E) (o : Option A),
      Result.convert.into.option (Result.convert.from.option e o) = o
  := @Result.conversion.option.retraction.

Definition types_all_delivers_result_conversion_option_specification
  : forall (A : Type) (E : Type) (r : Result A E) (a : A),
      Result.convert.into.option r = Some a <-> r = Result.Ok a
  := @Result.conversion.option.specification.

Definition types_all_delivers_result_test_reflection
  : forall (A : Type) (E : Type) (tester : (A -> A -> Bool) * (E -> E -> Bool)),
      Discernible (Product.first tester) -> Discernible (Product.second tester) ->
      forall (r1 : Result A E) (r2 : Result A E), Result.test tester r1 r2 = true <-> r1 = r2
  := @Result.test.reflection.

Definition types_all_delivers_result_discernible
  : forall (A : Type) (E : Type) (ok_tester : A -> A -> Bool) (error_tester : E -> E -> Bool)
      (DA : Discernible ok_tester) (DE : Discernible error_tester)
      (a : Result A E) (b : Result A E),
      (Result.equivalent a b = true <-> a = b) /\ (Result.discern a b = true <-> ~ (a = b))
  := fun (A : Type) (E : Type) (ok_tester : A -> A -> Bool) (error_tester : E -> E -> Bool)
      (DA : Discernible ok_tester) (DE : Discernible error_tester)
      (a : Result A E) (b : Result A E) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_result_functor
  : Result Bool Nat0
  := Functor.map (F := fun (A : Type) . Result A Nat0) Bool.negate (Result.Ok true).

Definition types_all_delivers_result_monad
  : Result Bool Nat0
  := Monad.bind (F := fun (A : Type) . Result A Nat0) (Result.Ok true)
       (fun (b : Bool) . Monad.unit (Bool.negate b)).

Definition types_all_computes_result_map
  : Result.map Bool.negate (@Result.Ok Bool Nat0 true) = Result.Ok false
  := Identity.reflexivity _.

Definition types_all_computes_result_map_of_an_error
  : Result.map Bool.negate (@Result.Error Bool Nat0 Nat0.Zero) = Result.Error Nat0.Zero
  := Identity.reflexivity _.

Definition types_all_computes_result_map_error
  : Result.map_error Nat0.inc (@Result.Error Bool Nat0 Nat0.Zero)
    = Result.Error (Nat0.inc Nat0.Zero)
  := Identity.reflexivity _.

Definition types_all_computes_result_bind
  : Result.bind (@Result.Ok Bool Nat0 true)
      (fun (b : Bool) . match b with | true => Result.Error Nat0.Zero | false => Result.Ok b end)
    = Result.Error Nat0.Zero
  := Identity.reflexivity _.

Definition types_all_computes_result_bind_of_an_error
  : Result.bind (@Result.Error Bool Nat0 Nat0.Zero) (fun (b : Bool) . Result.Ok (Bool.negate b))
    = Result.Error Nat0.Zero
  := Identity.reflexivity _.

Definition types_all_computes_result_unwrap_or
  : Result.unwrap_or false (@Result.Error Bool Nat0 Nat0.Zero) = false
  := Identity.reflexivity _.

Definition types_all_computes_result_is_ok
  : Result.is_ok (@Result.Ok Bool Nat0 true) = true
  := Identity.reflexivity _.

Definition types_all_computes_result_is_error
  : Result.is_error (@Result.Ok Bool Nat0 true) = false
  := Identity.reflexivity _.

Definition types_all_computes_result_convert_into_option
  : Result.convert.into.option (@Result.Error Bool Nat0 Nat0.Zero) = None
  := Identity.reflexivity _.

Definition types_all_computes_result_convert_from_option
  : Result.convert.from.option Nat0.Zero (@None Bool) = @Result.Error Bool Nat0 Nat0.Zero
  := Identity.reflexivity _.

Definition types_all_computes_result_equivalent
  : Result.equivalent (@Result.Ok Bool Nat0 true) (Result.Error Nat0.Zero) = false
  := Identity.reflexivity _.

Definition types_all_delivers_product
  : Bool * Bool
  := (true , false)%prod.

Definition types_all_delivers_first
  : forall (A : Type) (a : A) (b : A), Product.first (a , b)%prod = a
  := fun (A : Type) (a : A) (b : A) . Identity.reflexivity a.

Definition types_all_delivers_projections
  : Bool * Bool
  := (pi_2 (true , false) , pi_1 (true , false))%prod.

Definition types_all_delivers_product_functor
  : Bool * Bool
  := Functor.map (fun (b : Bool) . b) (true , false)%prod.

Definition types_all_delivers_product_monoid
  : forall (p : Bool * Bool),
      Product.direct_product Bool.and Bool.or (true , false)%prod p = p
      /\ Product.direct_product Bool.and Bool.or p (true , false)%prod = p
  := Monoid.identity.

Definition types_all_delivers_coproduct
  : Bool + Bool
  := Coproduct.left true.

Definition types_all_delivers_copair
  : forall (A : Type) (B : Type) (f : A -> Bool) (g : B -> Bool) (b : B),
      Coproduct.copair f g (Coproduct.right b) = g b
  := fun (A : Type) (B : Type) (f : A -> Bool) (g : B -> Bool) (b : B) .
      Identity.reflexivity (g b).

Definition types_all_delivers_coproduct_functor
  : Bool + Bool
  := Functor.map (fun (b : Bool) . b) (Coproduct.right true).

Definition types_all_delivers_unit
  : forall (u : Unit), u = Unit.introduction
  := Unit.surjectivity.

Definition types_all_delivers_empty
  : Empty -> Bool
  := Empty.elimination Bool.

Definition types_all_delivers_nat
  : Nat
  := Nat.Successor Nat.One.

Definition types_all_delivers_zero
  : Nat0
  := Nat0.Zero.

Definition types_all_delivers_positive
  : Nat0
  := Nat0.Positive Nat.One.

Definition types_all_delivers_add
  : Nat0
  := Nat0.add (Nat0.Positive (Nat.add Nat.One Nat.One)) Nat0.Zero.

Definition types_all_delivers_instances
  : forall (x : Nat) (y : Nat) (z : Nat) (w : Nat0),
      Nat.add (Nat.add x y) z = Nat.add x (Nat.add y z)
  := fun (x : Nat) (y : Nat) (z : Nat) (_ : Nat0) .
      Semigroup.associativity x y z.

Definition types_all_delivers_monoid
  : forall (w : Nat0),
      Nat0.add Nat0.Zero w = w /\ Nat0.add w Nat0.Zero = w
  := Monoid.identity.

Definition types_all_delivers_cancellative
  : forall (x : Nat) (y : Nat) (z : Nat),
      (Nat.add x y = Nat.add x z -> y = z) /\ (Nat.add x y = Nat.add z y -> x = z)
  := Cancellative.cancellativity.

Definition types_all_delivers_cancellative_with_zero
  : forall (x : Nat0) (y : Nat0) (z : Nat0),
      (Nat0.add x y = Nat0.add x z -> y = z)
      /\ (Nat0.add x y = Nat0.add z y -> x = z)
  := Cancellative.cancellativity.

Definition types_all_delivers_nat_operations
  : Nat
  := (Nat.One + Nat.One * Nat.Successor Nat.One)%n.

Definition types_all_delivers_nat0_operations
  : Nat0
  := (Nat0.Zero + Nat0.Positive Nat.One * Nat0.Positive Nat.One)%n0.

Definition types_all_delivers_power
  : Nat
  := Nat.power (Nat.Successor Nat.One) Nat.One.

Definition types_all_delivers_power_notation
  : Nat
  := (Nat.Successor Nat.One ^ Nat.One)%n.

Definition types_all_delivers_nat0_power_notation
  : Nat0
  := (Nat0.Positive Nat.One ^ Nat0.Zero)%n0.

Definition types_all_delivers_sub
  : Option Nat
  := Nat.sub (Nat.Successor Nat.One) Nat.One.

Definition types_all_delivers_mul_monoid
  : forall (n : Nat), Nat.mul Nat.One n = n /\ Nat.mul n Nat.One = n
  := Monoid.identity.

Definition types_all_delivers_commutative
  : forall (p1 : Nat * Bool) (p2 : Nat * Bool),
      Product.direct_product Nat.mul Bool.xor p1 p2
      = Product.direct_product Nat.mul Bool.xor p2 p1
  := Commutative.commutativity.

Definition types_all_delivers_functor
  : Option Bool
  := Functor.map (fun (b : Bool) . b) (Some true).

Definition types_all_delivers_monad
  : Option Bool
  := Monad.bind (Some true) (fun (b : Bool) . Monad.unit (Bool.negate b)).

Definition types_all_computes_monad
  : Monad.bind (Some true) (fun (b : Bool) . Monad.unit (Bool.negate b)) = Some false
  := Identity.reflexivity _.

Definition types_all_delivers_bool_operations
  : Bool
  := ((true || false) && (! false ^^ true))%bool.

Definition types_all_delivers_bool_monoids
  : forall (b : Bool), Bool.and true b = b /\ Bool.and b true = b
  := Monoid.identity.

Definition types_all_delivers_bool_bridge
  : forall (b1 : Bool) (b2 : Bool),
      Assert (Bool.and b1 b2) <-> Assert b1 /\ Assert b2
  := Assert.conjunction.

Definition types_all_delivers_assert_uniqueness
  : forall (b : Bool) (p : Assert b) (q : Assert b), p = q
  := Assert.uniqueness.

Definition types_all_delivers_assert_guarding_evaluation
  : forall (X : Type) (b : Bool) (f : Assert b -> X) (p : Assert b),
      Assert.guard b f = Some (f p)
  := @Assert.guarding.evaluation.

Definition types_all_delivers_assert_guarding_inversion
  : forall (X : Type) (b : Bool) (f : Assert b -> X) (x : X),
      Assert.guard b f = Some x -> forsome (p : Assert b), f p = x
  := @Assert.guarding.inversion.

Definition types_all_computes_assert_guard
  : Assert.guard true (fun (_ : Assert true) . false) = Some false
    /\ Assert.guard false (fun (_ : Assert false) . false) = None
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition types_all_delivers_list
  : List Bool
  := (List.Cons true List.Nil ++ List.Cons false List.Nil)%list.

Definition types_all_delivers_list_monoid
  : forall (A : Type) (l : List A),
      (List.Nil ++ l)%list = l /\ (l ++ List.Nil)%list = l
  := fun (A : Type) . Monoid.identity.

Definition types_all_delivers_empty_list
  : List Bool
  := []%list.

Definition types_all_delivers_cons
  : List Bool
  := (true :: false :: [])%list.

Definition types_all_delivers_list_functor
  : List Bool
  := Functor.map (fun (b : Bool) . b) (List.Cons true List.Nil).

Definition types_all_delivers_contains
  : Prop
  := (List.Cons true List.Nil contains_member true)%list.

Definition types_all_delivers_belongs_to
  : Prop
  := (true belongs_to List.Cons true List.Nil)%list.

Definition types_all_delivers_does_not_contain_member
  : Prop
  := (List.Nil does_not_contain_member true)%list.

Definition types_all_delivers_does_not_belong_to
  : Prop
  := (true does_not_belong_to List.Nil)%list.

Definition types_all_delivers_nat_order
  : Prop
  := (Nat.One < Nat.Successor Nat.One)%n.

Definition types_all_delivers_nat0_order
  : Prop
  := (Nat0.Zero <= Nat0.Positive Nat.One)%n0.

Definition types_all_delivers_reversed_order
  : Prop
  := (Nat.Successor Nat.One > Nat.One)%n /\ (Nat0.Positive Nat.One >= Nat0.Zero)%n0.

Definition types_all_delivers_compare
  : Comparison
  := Nat.compare Nat.One (Nat.Successor Nat.One).

Definition types_all_delivers_eq
  : Bool
  := Nat0.eq Nat0.Zero Nat0.Zero.

Definition types_all_delivers_comparable_specifications
  : forall (m : Nat) (n : Nat),
      (Nat.compare m n = Comparison.Lt <-> Nat.LessThan m n)
    /\ (Nat.compare m n = Comparison.Gt <-> Nat.LessThan n m)
  := fun (m : Nat) (n : Nat) .
      conjoin
        (Comparable.comparison.strict.specification m n),
        (Comparable.comparison.strict.transposition.specification m n).

Definition types_all_delivers_comparable
  : forall (m : Nat) (n : Nat), Nat.LessThan m n \/ m = n \/ Nat.LessThan n m
  := Comparable.order.strict.trichotomy.

Definition types_all_delivers_comparable_strict_weakening
  : forall (m : Nat) (n : Nat), Nat.LessThan m n -> Comparable.LessOrEqual Nat.LessThan m n
  := Comparable.order.strict.weakening.

Definition types_all_delivers_comparable_strict_negation
  : forall (m : Nat) (n : Nat),
      ~ (Nat.LessThan m n) <-> Comparable.LessOrEqual Nat.LessThan n m
  := Comparable.order.strict.negation.

Definition types_all_delivers_comparable_refutation
  : forall (m : Nat) (n : Nat), Comparable.le Nat.compare m n = false <-> Nat.LessThan n m
  := Comparable.order.refutation.

Definition types_all_delivers_comparable_equality_refutation
  : forall (m : Nat) (n : Nat), Comparable.eq Nat.compare m n = false <-> ~ (m = n)
  := Comparable.comparison.equality.refutation.

Definition types_all_delivers_comparable_strict_reflection
  : forall (m : Nat) (n : Nat), Comparable.lt Nat.compare m n = true <-> Nat.LessThan m n
  := Comparable.order.strict.reflection.

Definition types_all_delivers_comparable_strict_refutation
  : forall (m : Nat) (n : Nat),
      Comparable.lt Nat.compare m n = false <-> Comparable.LessOrEqual Nat.LessThan n m
  := Comparable.order.strict.refutation.

Definition types_all_delivers_comparable_strict_complement
  : forall (m : Nat) (n : Nat),
      Comparable.lt Nat.compare m n = Bool.negate (Comparable.le Nat.compare n m)
  := Comparable.order.strict.complement.

Definition types_all_computes_comparable_lt
  : Nat0.lt (Nat0.Positive Nat.One) (Nat0.Positive (Nat.Successor Nat.One)) = true
  := Identity.reflexivity _.

Definition types_all_computes_comparable_lt_refusal
  : Nat0.lt Nat0.Zero Nat0.Zero = false
  := Identity.reflexivity _.

Definition types_all_delivers_comparable_mixed_left_transitivity
  : forall (l : Nat) (m : Nat) (n : Nat),
      Comparable.LessOrEqual Nat.LessThan l m -> Nat.LessThan m n -> Nat.LessThan l n
  := fun (l : Nat) (m : Nat) (n : Nat) . @Comparable.order.mixed.left.transitivity _ _ _ _ l m n.

Definition types_all_delivers_comparable_mixed_right_transitivity
  : forall (l : Nat) (m : Nat) (n : Nat),
      Nat.LessThan l m -> Comparable.LessOrEqual Nat.LessThan m n -> Nat.LessThan l n
  := fun (l : Nat) (m : Nat) (n : Nat) . @Comparable.order.mixed.right.transitivity _ _ _ _ l m n.

Definition types_all_delivers_comparable_min
  : forall (m : Nat0) (n : Nat0),
      Nat0.min m n = Nat0.min n m
  := Comparable.minimum.commutativity.

Definition types_all_delivers_total_order
  : forall (m : Nat) (n : Nat), Nat.LessOrEqual m n \/ Nat.LessOrEqual n m
  := Total.totality.

Definition types_all_delivers_strict_partial_order
  : forall (n : Nat0), ~ Nat0.LessThan n n
  := Irreflexive.irreflexivity.

Definition types_all_delivers_strict_total_order
  : forall (m : Integer) (n : Integer),
      Integer.LessThan m n \/ m = n \/ Integer.LessThan n m
  := Trichotomous.trichotomy.

Definition types_all_delivers_max_monoid
  : forall (n : Nat0),
      Nat0.max Nat0.Zero n = n /\ Nat0.max n Nat0.Zero = n
  := Monoid.identity.

Definition types_all_delivers_nat_max_monoid
  : forall (n : Nat), Nat.max Nat.One n = n /\ Nat.max n Nat.One = n
  := Monoid.identity.

Definition types_all_delivers_division
  : Nat0 * Nat0
  := (Nat0.divide (Nat0.Positive Nat.One) Nat.One
    , Nat0.modulo (Nat0.Positive Nat.One) Nat.One)%prod.

Definition types_all_delivers_nth
  : Option Bool
  := List.nth (List.Cons true List.Nil) Nat0.Zero.

Definition types_all_delivers_split_at
  : List Bool * List Bool
  := List.split_at (Nat0.Positive Nat.One) (List.Cons true (List.Cons false List.Nil)).

Definition types_all_delivers_replicate
  : List Bool
  := List.replicate (Nat0.Positive Nat.One) true.

Definition types_all_delivers_list_sum
  : Nat0
  := Nat0.add (List.sum (List.Cons (Nat0.Positive Nat.One) List.Nil))
                    (List.product List.Nil).

Definition types_all_delivers_count
  : Nat0
  := List.count (fun (b : Bool) . b) (List.Cons true List.Nil).

Definition types_all_delivers_sorting
  : forall (l : List Nat0),
      List.Sorted Nat0.le (List.insertion_sort Nat0.le l)
  := List.sorting.sortedness
      (fun (m : Nat0) (n : Nat0) .
          Biconditional.backward.elimination
            (Disjunction.congruence
              (Comparable.order.reflection m n) (Comparable.order.reflection n m))
            (Comparable.order.totality m n))
      (fun (a : Nat0) (b : Nat0) (c : Nat0)
          (h1 : Nat0.le a b = true) (h2 : Nat0.le b c = true) .
          Biconditional.backward.elimination
            (Comparable.order.reflection a c)
            (Comparable.order.transitivity a b c
              (Biconditional.forward.elimination (Comparable.order.reflection a b) h1)
              (Biconditional.forward.elimination (Comparable.order.reflection b c) h2))).

Definition types_all_delivers_integer
  : Integer
  := Integer.add (Integer.Negative Nat.One) (Integer.Positive Nat.One).

Definition types_all_delivers_integer_operations
  : Integer
  := (Integer.Zero + Integer.Negative Nat.One * Integer.Positive Nat.One)%z.

Definition types_all_delivers_integer_order
  : Prop
  := (Integer.Negative Nat.One < Integer.Zero)%z /\ (Integer.Positive Nat.One >= Integer.Zero)%z.

Definition types_all_delivers_integer_monoid
  : forall (x : Integer), Integer.add Integer.Zero x = x /\ Integer.add x Integer.Zero = x
  := Monoid.identity.

Definition types_all_delivers_integer_mul_monoid
  : forall (x : Integer),
      Integer.mul (Integer.Positive Nat.One) x = x /\ Integer.mul x (Integer.Positive Nat.One) = x
  := Monoid.identity.

Definition types_all_delivers_integer_cancellative
  : forall (x : Integer) (y : Integer) (z : Integer),
      (Integer.add x y = Integer.add x z -> y = z)
      /\ (Integer.add x y = Integer.add z y -> x = z)
  := Cancellative.cancellativity.

Definition types_all_delivers_integer_total_order
  : forall (m : Integer) (n : Integer), Integer.LessOrEqual m n \/ Integer.LessOrEqual n m
  := Total.totality.

Definition types_all_delivers_integer_embedding
  : Integer
  := Integer.convert.from.nat0 (Nat0.Positive Nat.One).

Definition types_all_delivers_integer_eq
  : Bool
  := Integer.eq (Integer.Negative Nat.One) (Integer.negate (Integer.Positive Nat.One)).

Definition types_all_delivers_range_from_zero
  : List Nat0
  := List.range_from_zero (Nat0.Positive Nat.One).

Definition types_all_delivers_range
  : List Nat0
  := List.range (Nat0.Positive Nat.One) (Nat0.Positive (Nat.Successor Nat.One)).

Definition types_all_delivers_range_inclusive
  : List Nat0
  := List.range_inclusive Nat0.Zero (Nat0.Positive Nat.One).

Definition types_all_delivers_extrema
  : Option Nat0 * Option Nat0
  := (List.maximum_of Nat0.le (List.Cons Nat0.Zero List.Nil)
    , List.minimum_of Nat0.le (List.Cons Nat0.Zero List.Nil))%prod.

Definition types_all_delivers_gauss
  : Nat0.mul (Nat0.Positive (Nat.Successor Nat.One))
      (List.sum (List.range_from_zero (Nat0.Positive (Nat.Successor Nat.One))))
    = Nat0.mul (Nat0.Positive Nat.One) (Nat0.Positive (Nat.Successor Nat.One))
  := List.range.from_zero.sum.closed_form Nat.One.

Definition types_all_delivers_divides
  : Prop
  := Nat0.Divides (Nat0.Positive Nat.One) Nat0.Zero.

Definition types_all_delivers_divides_partial_order
  : forall (m : Nat0) (n : Nat0),
      Nat0.Divides m n -> Nat0.Divides n m -> m = n
  := Antisymmetric.antisymmetry.

Definition types_all_delivers_parity
  : Prop
  := Nat0.Even Nat0.Zero /\ Integer.Odd (Integer.Negative Nat.One).

Definition types_all_delivers_semiring
  : forall (n : Nat0),
      Nat0.mul Nat0.Zero n = Nat0.Zero
      /\ Nat0.mul n Nat0.Zero = Nat0.Zero
  := Semiring.annihilation.

Definition types_all_delivers_bool_or_and_semiring
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      Bool.and b1 (Bool.or b2 b3) = Bool.or (Bool.and b1 b2) (Bool.and b1 b3)
      /\ Bool.and (Bool.or b2 b3) b1 = Bool.or (Bool.and b2 b1) (Bool.and b3 b1)
  := Semiring.distributivity.

Definition types_all_delivers_nat0_positive_semiring
  : forall (m : Nat0) (n : Nat0),
      Nat0.add m n = Nat0.Zero -> m = Nat0.Zero /\ n = Nat0.Zero
  := Semiring.Positive.conicality.

Definition types_all_delivers_bin0_positive_semiring
  : forall (m : Bin0) (n : Bin0),
      Bin0.mul m n = Bin0.Zero -> m = Bin0.Zero \/ n = Bin0.Zero
  := Semiring.Positive.integrality.

Definition types_all_delivers_bool_or_and_positive_semiring
  : forall (b1 : Bool) (b2 : Bool),
      Bool.or b1 b2 = false -> b1 = false /\ b2 = false
  := Semiring.Positive.conicality.

Definition types_all_delivers_comparable_min_idempotent
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (c : Comparable compare lt) (x : A),
      Comparable.min compare x x = x
  := fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (c : Comparable compare lt) .
      Idempotent.idempotence.

Definition types_all_delivers_comparable_max_idempotent
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (c : Comparable compare lt) (x : A),
      Comparable.max compare x x = x
  := fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (c : Comparable compare lt) .
      Idempotent.idempotence.

Definition types_all_delivers_nat_min_idempotent
  : forall (n : Nat), Nat.min n n = n
  := Idempotent.idempotence.

Definition types_all_delivers_nat0_max_idempotent
  : forall (n : Nat0), Nat0.max n n = n
  := Idempotent.idempotence.

Definition types_all_delivers_bin_min_idempotent
  : forall (p : Bin), Bin.min p p = p
  := Idempotent.idempotence.

Definition types_all_delivers_bin0_max_idempotent
  : forall (n : Bin0), Bin0.max n n = n
  := Idempotent.idempotence.

Definition types_all_delivers_integer_min_idempotent
  : forall (x : Integer), Integer.min x x = x
  := Idempotent.idempotence.

Definition types_all_delivers_bool_and_idempotent
  : forall (b : Bool), Bool.and b b = b
  := Idempotent.idempotence.

Definition types_all_delivers_bool_or_idempotent
  : forall (b : Bool), Bool.or b b = b
  := Idempotent.idempotence.

Definition types_all_delivers_bin0_and_idempotent
  : forall (n : Bin0), Bin0.and n n = n
  := Idempotent.idempotence.

Definition types_all_delivers_bin0_or_idempotent
  : forall (n : Bin0), Bin0.or n n = n
  := Idempotent.idempotence.

Definition types_all_delivers_kleene3_and_idempotent
  : forall (v : Kleene3), Kleene3.and v v = v
  := Idempotent.idempotence.

Definition types_all_delivers_kleene3_or_idempotent
  : forall (v : Kleene3), Kleene3.or v v = v
  := Idempotent.idempotence.

Definition types_all_computes_power_n
  : Power.n Nat.max 5%n 3%n = 3%n
  := Identity.reflexivity _.

Definition types_all_computes_power_n0
  : Power.n0 Nat0.add Nat0.Zero 3%n0 4%n0 = 12%n0
  := Identity.reflexivity _.

Definition types_all_computes_power_b
  : Power.b Bin.mul 10%b_decimal 2%b_decimal = 1024%b_decimal
  := Identity.reflexivity _.

Definition types_all_computes_power_b0
  : Power.b0 Bin0.add Bin0.Zero 1000000%b0_decimal 3%b0_decimal = 3000000%b0_decimal
  := Identity.reflexivity _.

Definition types_all_delivers_power_n0_exponent_addition
  : forall (x : Nat0) (a : Nat0) (b : Nat0),
      Nat0.mul (Power.n0 Nat0.mul (Nat0.Positive Nat.One) a x)
               (Power.n0 Nat0.mul (Nat0.Positive Nat.One) b x)
      = Power.n0 Nat0.mul (Nat0.Positive Nat.One) (a + b)%n0 x
  := Power.n0.exponent.addition.

Definition types_all_delivers_power_n0_exponent_multiplication
  : forall (x : Nat0) (a : Nat0) (b : Nat0),
      Power.n0 Nat0.add Nat0.Zero b (Power.n0 Nat0.add Nat0.Zero a x)
      = Power.n0 Nat0.add Nat0.Zero (a * b)%n0 x
  := Power.n0.exponent.multiplication.

Definition types_all_delivers_power_n0_identity
  : forall (k : Nat0), Power.n0 Bool.and true k true = true
  := Power.n0.identity.

Definition types_all_delivers_power_n0_distributivity
  : forall (x : Nat0) (y : Nat0) (a : Nat0),
      Power.n0 Nat0.add Nat0.Zero a (Nat0.add x y)
      = Nat0.add (Power.n0 Nat0.add Nat0.Zero a x) (Power.n0 Nat0.add Nat0.Zero a y)
  := Power.n0.distributivity.

Definition types_all_delivers_power_n0_idempotence
  : forall (x : Bool) (a : Nat0), ~ (a = Nat0.Zero) -> Power.n0 Bool.or false a x = x
  := Power.n0.idempotence.

Definition types_all_delivers_power_n0_replication
  : forall (x : Nat0) (a : Nat0),
      Power.n0 Nat0.add Nat0.Zero a x = List.fold_right Nat0.add Nat0.Zero (List.replicate a x)
  := Power.n0.replication.

Definition types_all_delivers_power_b_conversion
  : forall (x : Nat) (k : Bin), Power.b Nat.add k x = Power.n Nat.add (Bin.convert.into.nat k) x
  := Power.b.conversion.

Definition types_all_delivers_power_b0_conversion
  : forall (x : Nat0) (k : Bin0),
      Power.b0 Nat0.add Nat0.Zero k x = Power.n0 Nat0.add Nat0.Zero (Bin0.convert.into.nat0 k) x
  := Power.b0.conversion.

Definition types_all_delivers_power_n_specialization
  : forall (m : Nat) (k : Nat), Power.n Nat.mul k m = Nat.power m k
  := Power.n.specialization.

Definition types_all_delivers_power_n0_specialization
  : forall (m : Nat0) (k : Nat0), Power.n0 Nat0.mul (Nat0.Positive Nat.One) k m = Nat0.power m k
  := Power.n0.specialization.

Definition types_all_delivers_power_b_specialization
  : forall (m : Bin) (k : Bin), Power.b Bin.mul k m = Bin.power m k
  := Power.b.specialization.

Definition types_all_delivers_power_b0_specialization
  : forall (m : Bin0) (k : Bin0), Power.b0 Bin0.mul (Bin0.Positive Bin.One) k m = Bin0.power m k
  := Power.b0.specialization.

Definition types_all_delivers_power_n0_support
  : forall (x : Bool) (a : Nat0),
      Power.n0 Bool.or false a x
      = Power.n0 Bool.or false (Support.indicator Nat0.Zero (Nat0.Positive Nat.One) a) x
  := Power.n0.support.

Definition types_all_delivers_power_b_idempotence
  : forall (x : Bool) (k : Bin), Power.b Bool.or k x = x
  := Power.b.idempotence.

Definition types_all_delivers_power_b0_idempotence
  : forall (x : Bool) (a : Bin0), ~ (a = Bin0.Zero) -> Power.b0 Bool.or false a x = x
  := Power.b0.idempotence.

Definition types_all_delivers_power_b0_support
  : forall (x : Bool) (a : Bin0),
      Power.b0 Bool.or false a x
      = Power.b0 Bool.or false (Support.indicator Bin0.Zero (Bin0.Positive Bin.One) a) x
  := Power.b0.support.

Definition types_all_computes_support_test
  : Support.test Nat0.Zero 7%n0 = true
  := Identity.reflexivity _.

Definition types_all_computes_support_indicator
  : Support.indicator Nat0.Zero 1%n0 7%n0 = 1%n0
  := Identity.reflexivity _.

Definition types_all_computes_support_complement_indicator
  : Support.complement.indicator false true true = false
  := Identity.reflexivity _.

Definition types_all_delivers_support_test_reflection
  : forall (x : Nat0), Support.test Nat0.Zero x = true <-> ~ (x = Nat0.Zero)
  := Support.test.reflection Nat0.Zero.

Definition types_all_delivers_support_test_refutation
  : forall (x : Nat0), Support.test Nat0.Zero x = false <-> x = Nat0.Zero
  := Support.test.refutation Nat0.Zero.

Definition types_all_delivers_support_test_homomorphism
  : ~ (Nat0.Positive Nat.One = Nat0.Zero)
    -> Semiring.Homomorphism Nat0.add Nat0.Zero Nat0.mul (Nat0.Positive Nat.One)
         Bool.or false Bool.and true (Support.test Nat0.Zero)
  := Support.test.homomorphism.

Definition types_all_delivers_support_indicator_specification
  : forall (x : Nat0),
      Support.indicator Nat0.Zero (Nat0.Positive Nat.One) x = Nat0.Zero <-> x = Nat0.Zero
  := Support.indicator.specification.

Definition types_all_delivers_support_indicator_idempotence
  : forall (x : Nat0),
      Support.indicator Nat0.Zero (Nat0.Positive Nat.One)
        (Support.indicator Nat0.Zero (Nat0.Positive Nat.One) x)
      = Support.indicator Nat0.Zero (Nat0.Positive Nat.One) x
      /\ Nat0.mul (Support.indicator Nat0.Zero (Nat0.Positive Nat.One) x)
           (Support.indicator Nat0.Zero (Nat0.Positive Nat.One) x)
         = Support.indicator Nat0.Zero (Nat0.Positive Nat.One) x
  := Support.indicator.idempotence.

Definition types_all_delivers_support_indicator_complementarity
  : forall (b : Bool),
      Bool.or (Support.indicator false true b) (Support.complement.indicator false true b) = true
      /\ Bool.and (Support.indicator false true b) (Support.complement.indicator false true b)
         = false
  := Support.indicator.complementarity.

(* The support of the sum is the sum of the supports: [Support.test] is a
 * homomorphism, and [map.homomorphism] carries it through [sum].
 *)
Definition types_all_delivers_map_annotated_map_homomorphism
  : ~ (Nat0.Positive Nat.One = Nat0.Zero) ->
    forall (m : Map.Sorted Nat0.compare Nat0),
      Map.Annotated.sum Bool.or false (Map.Annotated.map (Support.test Nat0.Zero) m)
      = Support.test Nat0.Zero (Map.Annotated.sum Nat0.add Nat0.Zero m)
  := fun (n : ~ (Nat0.Positive Nat.One = Nat0.Zero)) (m : Map.Sorted Nat0.compare Nat0) .
      Map.Annotated.map.homomorphism (Support.test Nat0.Zero) m (Support.test.homomorphism n).

Definition types_all_delivers_group
  : forall (x : Integer),
      Integer.add (Integer.negate x) x = Integer.Zero
      /\ Integer.add x (Integer.negate x) = Integer.Zero
  := Group.inverse.

Definition types_all_delivers_ring
  : forall (x : Integer) (y : Integer) (z : Integer),
      Integer.mul x (Integer.add y z) = Integer.add (Integer.mul x y) (Integer.mul x z)
      /\ Integer.mul (Integer.add y z) x = Integer.add (Integer.mul y x) (Integer.mul z x)
  := Ring.distributivity.

Definition types_all_delivers_semiring_from_ring
  : forall (x : Integer),
      Integer.mul Integer.Zero x = Integer.Zero
      /\ Integer.mul x Integer.Zero = Integer.Zero
  := Semiring.annihilation.

Definition types_all_delivers_ring_negation
  : forall (x : Integer) (y : Integer),
      Integer.mul (Integer.negate x) y = Integer.negate (Integer.mul x y)
  := Ring.multiplication.left.negation.

Definition types_all_delivers_boolean_ring
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      Bool.and b1 (Bool.xor b2 b3) = Bool.xor (Bool.and b1 b2) (Bool.and b1 b3)
      /\ Bool.and (Bool.xor b2 b3) b1 = Bool.xor (Bool.and b2 b1) (Bool.and b3 b1)
  := Ring.distributivity.

Definition types_all_delivers_mul_cancellative
  : forall (x : Nat) (y : Nat) (z : Nat),
      (Nat.mul x y = Nat.mul x z -> y = z) /\ (Nat.mul x y = Nat.mul z y -> x = z)
  := Cancellative.cancellativity.

Definition types_all_delivers_functor_identity
  : forall (F : Type -> Type) (t : Functor F) (A : Type) (x : F A),
      Functor.map (fun (a : A) . a) x = x
  := fun (F : Type -> Type) (t : Functor F) . Functor.identity.

Definition types_all_delivers_functor_composition
  : forall (F : Type -> Type) (t : Functor F)
      (A : Type) (B : Type) (C : Type) (f : A -> B) (g : B -> C) (x : F A),
      Functor.map g (Functor.map f x) = Functor.map (fun (a : A) . g (f a)) x
  := fun (F : Type -> Type) (t : Functor F) . Functor.composition.

Definition types_all_delivers_monad_identity
  : forall (F : Type -> Type) (t : Monad F) (A : Type) (B : Type) (a : A) (f : A -> F B)
      (m : F A),
      Monad.bind (Monad.unit a) f = f a /\ Monad.bind m (fun (x : A) . Monad.unit x) = m
  := fun (F : Type -> Type) (t : Monad F) . Monad.identity.

Definition types_all_delivers_monad_associativity
  : forall (F : Type -> Type) (t : Monad F)
      (A : Type) (B : Type) (C : Type) (m : F A) (f : A -> F B) (g : B -> F C),
      Monad.bind (Monad.bind m f) g = Monad.bind m (fun (a : A) . Monad.bind (f a) g)
  := fun (F : Type -> Type) (t : Monad F) . Monad.associativity.

Definition types_all_delivers_comparable_transitivity
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (c : Comparable compare lt) (l : A) (m : A) (n : A),
      lt l m -> lt m n -> lt l n
  := fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (c : Comparable compare lt) .
      Comparable.transitivity.

Definition types_all_delivers_comparable_specification
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (c : Comparable compare lt) (m : A) (n : A),
      (compare m n = Comparison.Lt <-> lt m n) /\ (compare m n = Comparison.Eq <-> m = n)
  := fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (c : Comparable compare lt) .
      Comparable.specification.

Definition types_all_delivers_comparable_antisymmetry
  : forall (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (c : Comparable compare lt) (m : A) (n : A),
      compare m n = Comparison.transpose (compare n m)
  := fun (A : Type) (compare : A -> A -> Comparison) (lt : A -> A -> Prop)
      (c : Comparable compare lt) .
      Comparable.antisymmetry.

Definition types_all_delivers_comparable_strict_transposition
  : forall (m : Nat) (n : Nat),
      Comparable.gt Nat.compare m n = Comparable.lt Nat.compare n m
  := Comparable.order.strict.transposition.

Definition types_all_delivers_comparable_transposition
  : forall (m : Nat) (n : Nat),
      Comparable.ge Nat.compare m n = Comparable.le Nat.compare n m
  := Comparable.order.transposition.

Definition types_all_computes_comparable_gt
  : Nat0.gt (Nat0.Positive (Nat.Successor Nat.One)) (Nat0.Positive Nat.One) = true
  := Identity.reflexivity _.

Definition types_all_computes_comparable_gt_refusal
  : Nat0.gt Nat0.Zero Nat0.Zero = false
  := Identity.reflexivity _.

Definition types_all_computes_comparable_ge
  : Nat0.ge Nat0.Zero Nat0.Zero = true
  := Identity.reflexivity _.

Definition types_all_computes_comparable_ge_refusal
  : Nat0.ge Nat0.Zero (Nat0.Positive Nat.One) = false
  := Identity.reflexivity _.

Definition types_all_delivers_nat_tests
  : forall (m : Nat) (n : Nat), Nat.gt m n = Nat.lt n m /\ Nat.ge m n = Nat.le n m
  := fun (m : Nat) (n : Nat) .
      conjoin (Comparable.order.strict.transposition m n), (Comparable.order.transposition m n).

Definition types_all_delivers_nat0_tests
  : forall (m : Nat0) (n : Nat0), Nat0.gt m n = Nat0.lt n m /\ Nat0.ge m n = Nat0.le n m
  := fun (m : Nat0) (n : Nat0) .
      conjoin (Comparable.order.strict.transposition m n), (Comparable.order.transposition m n).

Definition types_all_delivers_integer_tests
  : forall (m : Integer) (n : Integer),
      Integer.gt m n = Integer.lt n m /\ Integer.ge m n = Integer.le n m
  := fun (m : Integer) (n : Integer) .
      conjoin (Comparable.order.strict.transposition m n), (Comparable.order.transposition m n).

Definition types_all_delivers_rational_tests
  : forall (m : Rational) (n : Rational),
      Rational.gt m n = Rational.lt n m /\ Rational.ge m n = Rational.le n m
  := fun (m : Rational) (n : Rational) .
      conjoin (Comparable.order.strict.transposition m n), (Comparable.order.transposition m n).

Definition types_all_delivers_bin_tests
  : forall (m : Bin) (n : Bin), Bin.gt m n = Bin.lt n m /\ Bin.ge m n = Bin.le n m
  := fun (m : Bin) (n : Bin) .
      conjoin (Comparable.order.strict.transposition m n), (Comparable.order.transposition m n).

Definition types_all_delivers_bin0_tests
  : forall (m : Bin0) (n : Bin0), Bin0.gt m n = Bin0.lt n m /\ Bin0.ge m n = Bin0.le n m
  := fun (m : Bin0) (n : Bin0) .
      conjoin (Comparable.order.strict.transposition m n), (Comparable.order.transposition m n).

Definition types_all_delivers_signed_bin_tests
  : forall (m : SignedBin) (n : SignedBin),
      SignedBin.gt m n = SignedBin.lt n m /\ SignedBin.ge m n = SignedBin.le n m
  := fun (m : SignedBin) (n : SignedBin) .
      conjoin (Comparable.order.strict.transposition m n), (Comparable.order.transposition m n).

Definition types_all_delivers_kleene3_tests
  : forall (m : Kleene3) (n : Kleene3),
      Kleene3.gt m n = Kleene3.lt n m /\ Kleene3.ge m n = Kleene3.le n m
  := fun (m : Kleene3) (n : Kleene3) .
      conjoin (Comparable.order.strict.transposition m n), (Comparable.order.transposition m n).

Definition types_all_delivers_rational_eq_min_max
  : forall (m : Rational) (n : Rational),
      (Rational.eq m n = true <-> m = n)
      /\ Rational.min m n = Rational.min n m /\ Rational.max m n = Rational.max n m
  := fun (m : Rational) (n : Rational) .
      conjoin (Comparable.comparison.equality.reflection m n),
        (conjoin (Comparable.minimum.commutativity m n), (Comparable.maximum.commutativity m n)).

Definition types_all_delivers_kleene3_eq_min_max
  : forall (m : Kleene3) (n : Kleene3),
      (Kleene3.eq m n = true <-> m = n)
      /\ Kleene3.min m n = Kleene3.min n m /\ Kleene3.max m n = Kleene3.max n m
  := fun (m : Kleene3) (n : Kleene3) .
      conjoin (Comparable.comparison.equality.reflection m n),
        (conjoin (Comparable.minimum.commutativity m n), (Comparable.maximum.commutativity m n)).

Definition types_all_delivers_discernible_equivalence_reflection
  : forall (A : Type) (test : A -> A -> Bool) (D : Discernible test) (a : A) (b : A),
      Discernible.equivalent a b = true <-> a = b
  := fun (A : Type) (test : A -> A -> Bool) (D : Discernible test) .
      Discernible.equivalence.reflection.

Definition types_all_delivers_discernible_equivalence_reflexivity
  : forall (A : Type) (test : A -> A -> Bool) (D : Discernible test) (a : A),
      Discernible.equivalent a a = true
  := fun (A : Type) (test : A -> A -> Bool) (D : Discernible test) .
      Discernible.equivalence.reflexivity.

Definition types_all_delivers_discernible_equivalence_refutation
  : forall (A : Type) (test : A -> A -> Bool) (D : Discernible test) (a : A) (b : A),
      Discernible.equivalent a b = false <-> ~ (a = b)
  := fun (A : Type) (test : A -> A -> Bool) (D : Discernible test) .
      Discernible.equivalence.refutation.

Definition types_all_delivers_discernible_equivalence_symmetry
  : forall (A : Type) (test : A -> A -> Bool) (D : Discernible test) (a : A) (b : A),
      Discernible.equivalent a b = Discernible.equivalent b a
  := fun (A : Type) (test : A -> A -> Bool) (D : Discernible test) .
      Discernible.equivalence.symmetry.

Definition types_all_delivers_discernible_discernment_complement
  : forall (A : Type) (test : A -> A -> Bool) (D : Discernible test) (a : A) (b : A),
      Discernible.discern a b = Bool.negate (Discernible.equivalent a b)
  := fun (A : Type) (test : A -> A -> Bool) (D : Discernible test) .
      Discernible.discernment.complement.

Definition types_all_delivers_discernible_discernment_reflection
  : forall (A : Type) (test : A -> A -> Bool) (D : Discernible test) (a : A) (b : A),
      Discernible.discern a b = true <-> ~ (a = b)
  := fun (A : Type) (test : A -> A -> Bool) (D : Discernible test) .
      Discernible.discernment.reflection.

Definition types_all_delivers_discernible_discernment_refutation
  : forall (A : Type) (test : A -> A -> Bool) (D : Discernible test) (a : A) (b : A),
      Discernible.discern a b = false <-> a = b
  := fun (A : Type) (test : A -> A -> Bool) (D : Discernible test) .
      Discernible.discernment.refutation.

Definition types_all_delivers_bool_conjunction_truth_specification
  : forall (b1 : Bool) (b2 : Bool), Bool.and b1 b2 = true <-> b1 = true /\ b2 = true
  := Bool.conjunction.truth.specification.

Definition types_all_delivers_list_test_local_reflection
  : forall (A : Type) (tester : A -> A -> Bool) (l : List A),
      List.All (fun (a : A) . forall (b : A), tester a b = true <-> a = b) l ->
      forall (m : List A), List.test tester l m = true <-> l = m
  := @List.test.local.reflection.

Definition types_all_delivers_product_test_local_reflection
  : forall (A : Type) (B : Type) (tester : (A -> A -> Bool) * (B -> B -> Bool)) (p : A * B),
      (forall (a : A),
        Product.first tester (Product.first p) a = true <-> Product.first p = a) ->
      (forall (b : B),
        Product.second tester (Product.second p) b = true <-> Product.second p = b) ->
      forall (q : A * B), Product.test tester p q = true <-> p = q
  := @Product.test.local.reflection.

Definition types_all_computes_equivalent_of_two_numbers
  : Nat0.equivalent Nat0.Zero Nat0.Zero = true
  := Identity.reflexivity _.

Definition types_all_computes_discern_of_two_numbers
  : Nat0.discern Nat0.Zero (Nat0.Positive Nat.One) = true
  := Identity.reflexivity _.

Definition types_all_computes_equivalent_with_its_tester
  : Discernible.equivalent (test := Nat0.eq) Nat0.Zero Nat0.Zero = true
  := Identity.reflexivity _.

Definition types_all_computes_equivalent_of_two_lists
  : List.equivalent (true :: false :: [])%list (true :: false :: [])%list = true
  := Identity.reflexivity _.

Definition types_all_computes_discern_of_two_lists_of_lists
  : List.discern ((true :: [])%list :: [])%list ((false :: [])%list :: [])%list = true
  := Identity.reflexivity _.

Definition types_all_computes_equivalent_of_two_pairs
  : Product.equivalent (true, Nat0.Zero)%prod (true, Nat0.Zero)%prod = true
  := Identity.reflexivity _.

Definition types_all_computes_equivalent_of_two_options
  : Option.equivalent (Some true) None = false
  := Identity.reflexivity _.

Definition types_all_delivers_bool_discernible
  : forall (a : Bool) (b : Bool),
      (Bool.equivalent a b = true <-> a = b) /\ (Bool.discern a b = true <-> ~ (a = b))
  := fun (a : Bool) (b : Bool) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_comparison_discernible
  : forall (a : Comparison) (b : Comparison),
      (Comparison.equivalent a b = true <-> a = b)
      /\ (Comparison.discern a b = true <-> ~ (a = b))
  := fun (a : Comparison) (b : Comparison) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_unit_discernible
  : forall (a : Unit) (b : Unit),
      (Unit.equivalent a b = true <-> a = b) /\ (Unit.discern a b = true <-> ~ (a = b))
  := fun (a : Unit) (b : Unit) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_empty_discernible
  : forall (a : Empty) (b : Empty),
      (Empty.equivalent a b = true <-> a = b) /\ (Empty.discern a b = true <-> ~ (a = b))
  := fun (a : Empty) (b : Empty) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_nat_discernible
  : forall (a : Nat) (b : Nat),
      (Nat.equivalent a b = true <-> a = b) /\ (Nat.discern a b = true <-> ~ (a = b))
  := fun (a : Nat) (b : Nat) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_nat0_discernible
  : forall (a : Nat0) (b : Nat0),
      (Nat0.equivalent a b = true <-> a = b) /\ (Nat0.discern a b = true <-> ~ (a = b))
  := fun (a : Nat0) (b : Nat0) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_integer_discernible
  : forall (a : Integer) (b : Integer),
      (Integer.equivalent a b = true <-> a = b) /\ (Integer.discern a b = true <-> ~ (a = b))
  := fun (a : Integer) (b : Integer) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_rational_discernible
  : forall (a : Rational) (b : Rational),
      (Rational.equivalent a b = true <-> a = b) /\ (Rational.discern a b = true <-> ~ (a = b))
  := fun (a : Rational) (b : Rational) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_bin_discernible
  : forall (a : Bin) (b : Bin),
      (Bin.equivalent a b = true <-> a = b) /\ (Bin.discern a b = true <-> ~ (a = b))
  := fun (a : Bin) (b : Bin) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_bin0_discernible
  : forall (a : Bin0) (b : Bin0),
      (Bin0.equivalent a b = true <-> a = b) /\ (Bin0.discern a b = true <-> ~ (a = b))
  := fun (a : Bin0) (b : Bin0) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_signed_bin_discernible
  : forall (a : SignedBin) (b : SignedBin),
      (SignedBin.equivalent a b = true <-> a = b) /\ (SignedBin.discern a b = true <-> ~ (a = b))
  := fun (a : SignedBin) (b : SignedBin) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_kleene3_discernible
  : forall (a : Kleene3) (b : Kleene3),
      (Kleene3.equivalent a b = true <-> a = b) /\ (Kleene3.discern a b = true <-> ~ (a = b))
  := fun (a : Kleene3) (b : Kleene3) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_list_discernible
  : forall (A : Type) (tester : A -> A -> Bool) (D : Discernible tester)
      (a : List A) (b : List A),
      (List.equivalent a b = true <-> a = b) /\ (List.discern a b = true <-> ~ (a = b))
  := fun (A : Type) (tester : A -> A -> Bool) (D : Discernible tester)
      (a : List A) (b : List A) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_computes_well_founded_recursion_on_the_length
  : @WellFounded.recursion _ _ (fun (_ : List Nat) . Nat0)
      (WellFounded.induced (<)%n0 (@List.length Nat) Nat0_less_than_well_founded)
      (fun (l : List Nat)
        (recurse : forall (y : List Nat), Induced (<)%n0 List.length y l -> Nat0) .
        match l as l0
          return (forall (y : List Nat), Induced (<)%n0 List.length y l0 -> Nat0) -> Nat0
        with
        | []%list =>
            fun (_ : forall (y : List Nat), Induced (<)%n0 List.length y []%list -> Nat0) .
              0%n0
        | (c :: l')%list =>
            fun (r : forall (y : List Nat), Induced (<)%n0 List.length y (c :: l')%list -> Nat0) .
              Nat0.inc (r l' (Nat0.increment.order.extensivity (List.length l')))
        end recurse)
      (Nat.One :: Nat.One :: Nat.One :: [])%list
    = 3%n0
  := Identity.reflexivity _.

Definition types_all_delivers_sigma_induction
  : forall (A : Type) (B : A -> Type) (P : Sigma A B -> Prop),
      (forall (a : A) (b : B a), P (Sigma.introduction a b)) ->
      forall (s : Sigma A B), P s
  := Sigma.induction.

Definition types_all_delivers_sigma_introduction_injectivity
  : forall (A : Type) (B : A -> Type) (a1 : A) (b1 : B a1) (a2 : A) (b2 : B a2),
      Sigma.introduction a1 b1 = Sigma.introduction a2 b2 -> a1 = a2
  := fun (A : Type) (B : A -> Type) (a1 : A) (b1 : B a1) (a2 : A) (b2 : B a2) .
      @Sigma.introduction.injectivity A B a1 b1 a2 b2.

Definition types_all_delivers_sigma_introduction_surjectivity
  : forall (A : Type) (B : A -> Type) (s : Sigma A B),
      s = Sigma.introduction (Sigma.witness s) (Sigma.evidence s)
  := fun (A : Type) (B : A -> Type) . @Sigma.introduction.surjectivity A B.

Definition types_all_computes_sigma_witness
  : Sigma.witness
      (@Sigma.introduction Nat0 (fun (n : Nat0) . n = n) 3%n0 (Identity.reflexivity _))
    = 3%n0
  := Identity.reflexivity _.

Definition types_all_delivers_non_empty_list_discernible
  : forall (A : Type) (tester : A -> A -> Bool) (D : Discernible tester)
      (a : NonEmptyList A) (b : NonEmptyList A),
      (NonEmptyList.equivalent a b = true <-> a = b)
      /\ (NonEmptyList.discern a b = true <-> ~ (a = b))
  := fun (A : Type) (tester : A -> A -> Bool) (D : Discernible tester)
      (a : NonEmptyList A) (b : NonEmptyList A) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_option_discernible
  : forall (A : Type) (tester : A -> A -> Bool) (D : Discernible tester)
      (a : Option A) (b : Option A),
      (Option.equivalent a b = true <-> a = b) /\ (Option.discern a b = true <-> ~ (a = b))
  := fun (A : Type) (tester : A -> A -> Bool) (D : Discernible tester)
      (a : Option A) (b : Option A) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_tree_binary_discernible
  : forall (A : Type) (tester : A -> A -> Bool) (D : Discernible tester)
      (a : Tree.Binary A) (b : Tree.Binary A),
      (Tree.Binary.equivalent a b = true <-> a = b)
      /\ (Tree.Binary.discern a b = true <-> ~ (a = b))
  := fun (A : Type) (tester : A -> A -> Bool) (D : Discernible tester)
      (a : Tree.Binary A) (b : Tree.Binary A) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_tree_avl_discernible
  : forall (A : Type) (tester : A -> A -> Bool) (D : Discernible tester)
      (a : Tree.Avl A) (b : Tree.Avl A),
      (Tree.Avl.equivalent a b = true <-> a = b) /\ (Tree.Avl.discern a b = true <-> ~ (a = b))
  := fun (A : Type) (tester : A -> A -> Bool) (D : Discernible tester)
      (a : Tree.Avl A) (b : Tree.Avl A) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_menge_sorted_discernible
  : forall (A : Type) (cmp : A -> A -> Comparison) (tester : A -> A -> Bool)
      (D : Discernible tester) (a : Menge.Sorted cmp) (b : Menge.Sorted cmp),
      (Menge.Sorted.equivalent a b = true <-> a = b)
      /\ (Menge.Sorted.discern a b = true <-> ~ (a = b))
  := fun (A : Type) (cmp : A -> A -> Comparison) (tester : A -> A -> Bool)
      (D : Discernible tester) (a : Menge.Sorted cmp) (b : Menge.Sorted cmp) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_map_sorted_discernible
  : forall (K : Type) (cmp : K -> K -> Comparison) (V : Type)
      (key_tester : K -> K -> Bool) (value_tester : V -> V -> Bool)
      (DK : Discernible key_tester) (DV : Discernible value_tester)
      (a : Map.Sorted cmp V) (b : Map.Sorted cmp V),
      (Map.Sorted.equivalent a b = true <-> a = b)
      /\ (Map.Sorted.discern a b = true <-> ~ (a = b))
  := fun (K : Type) (cmp : K -> K -> Comparison) (V : Type)
      (key_tester : K -> K -> Bool) (value_tester : V -> V -> Bool)
      (DK : Discernible key_tester) (DV : Discernible value_tester)
      (a : Map.Sorted cmp V) (b : Map.Sorted cmp V) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_computes_map_sorted_equivalent
  : Map.Sorted.equivalent
      (Map.Sorted.insert 2%n0 true (Map.Sorted.insert 1%n0 false (Map.Sorted.empty Nat0.compare)))
      (Map.Sorted.insert 2%n0 true (Map.Sorted.insert 1%n0 false (Map.Sorted.empty Nat0.compare)))
    = true
    /\ Map.Sorted.equivalent
        (Map.Sorted.insert 2%n0 true (Map.Sorted.insert 1%n0 false (Map.Sorted.empty Nat0.compare)))
        (Map.Sorted.insert 2%n0 false (Map.Sorted.insert 1%n0 false (Map.Sorted.empty Nat0.compare)))
      = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition types_all_delivers_product_discernible
  : forall (A : Type) (B : Type)
      (first_tester : A -> A -> Bool) (second_tester : B -> B -> Bool)
      (DA : Discernible first_tester) (DB : Discernible second_tester)
      (a : A * B) (b : A * B),
      (Product.equivalent a b = true <-> a = b) /\ (Product.discern a b = true <-> ~ (a = b))
  := fun (A : Type) (B : Type)
      (first_tester : A -> A -> Bool) (second_tester : B -> B -> Bool)
      (DA : Discernible first_tester) (DB : Discernible second_tester)
      (a : A * B) (b : A * B) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_coproduct_discernible
  : forall (A : Type) (B : Type)
      (left_tester : A -> A -> Bool) (right_tester : B -> B -> Bool)
      (DA : Discernible left_tester) (DB : Discernible right_tester)
      (a : Coproduct A B) (b : Coproduct A B),
      (Coproduct.equivalent a b = true <-> a = b)
      /\ (Coproduct.discern a b = true <-> ~ (a = b))
  := fun (A : Type) (B : Type)
      (left_tester : A -> A -> Bool) (right_tester : B -> B -> Bool)
      (DA : Discernible left_tester) (DB : Discernible right_tester)
      (a : Coproduct A B) (b : Coproduct A B) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_numeral_decimal_digits_induction
  : forall (P : Numeral.Decimal.Digits -> Prop),
      P Numeral.Decimal.Digits.End ->
      (forall (d : Numeral.Decimal.Digits), P d -> P (Numeral.Decimal.Digits.Zero d)) ->
      (forall (d : Numeral.Decimal.Digits), P d -> P (Numeral.Decimal.Digits.One d)) ->
      (forall (d : Numeral.Decimal.Digits), P d -> P (Numeral.Decimal.Digits.Two d)) ->
      (forall (d : Numeral.Decimal.Digits), P d -> P (Numeral.Decimal.Digits.Three d)) ->
      (forall (d : Numeral.Decimal.Digits), P d -> P (Numeral.Decimal.Digits.Four d)) ->
      (forall (d : Numeral.Decimal.Digits), P d -> P (Numeral.Decimal.Digits.Five d)) ->
      (forall (d : Numeral.Decimal.Digits), P d -> P (Numeral.Decimal.Digits.Six d)) ->
      (forall (d : Numeral.Decimal.Digits), P d -> P (Numeral.Decimal.Digits.Seven d)) ->
      (forall (d : Numeral.Decimal.Digits), P d -> P (Numeral.Decimal.Digits.Eight d)) ->
      (forall (d : Numeral.Decimal.Digits), P d -> P (Numeral.Decimal.Digits.Nine d)) ->
      (forall (d : Numeral.Decimal.Digits), P d)
  := Numeral.Decimal.Digits.induction.

Definition types_all_delivers_numeral_hexadecimal_digits_test_reflection
  : forall (d1 : Numeral.Hexadecimal.Digits) (d2 : Numeral.Hexadecimal.Digits),
      Numeral.Hexadecimal.Digits.test d1 d2 = true <-> d1 = d2
  := Numeral.Hexadecimal.Digits.test.reflection.

Definition types_all_computes_numeral_equivalent_of_one_number
  : Numeral.Unsigned.equivalent (Bin0.convert.into.numeral 111%b0) (Bin0.convert.into.numeral 111%b0) = true
  := Identity.reflexivity _.

Definition types_all_computes_numeral_discern_of_two_spellings
  : Numeral.Decimal.Digits.discern
      (Numeral.Decimal.Digits.Zero
        (Numeral.Decimal.Digits.Zero
          (Numeral.Decimal.Digits.Seven Numeral.Decimal.Digits.End)))
      (Numeral.Decimal.Digits.Seven Numeral.Decimal.Digits.End)
    = true
  := Identity.reflexivity _.

Definition types_all_delivers_numeral_decimal_digits_discernible
  : forall (a : Numeral.Decimal.Digits) (b : Numeral.Decimal.Digits),
      (Numeral.Decimal.Digits.equivalent a b = true <-> a = b)
      /\ (Numeral.Decimal.Digits.discern a b = true <-> ~ (a = b))
  := fun (a : Numeral.Decimal.Digits) (b : Numeral.Decimal.Digits) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_numeral_decimal_signed_discernible
  : forall (a : Numeral.Decimal.Signed) (b : Numeral.Decimal.Signed),
      (Numeral.Decimal.Signed.equivalent a b = true <-> a = b)
      /\ (Numeral.Decimal.Signed.discern a b = true <-> ~ (a = b))
  := fun (a : Numeral.Decimal.Signed) (b : Numeral.Decimal.Signed) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_numeral_decimal_fractional_discernible
  : forall (a : Numeral.Decimal.Fractional) (b : Numeral.Decimal.Fractional),
      (Numeral.Decimal.Fractional.equivalent a b = true <-> a = b)
      /\ (Numeral.Decimal.Fractional.discern a b = true <-> ~ (a = b))
  := fun (a : Numeral.Decimal.Fractional) (b : Numeral.Decimal.Fractional) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_numeral_hexadecimal_digits_discernible
  : forall (a : Numeral.Hexadecimal.Digits) (b : Numeral.Hexadecimal.Digits),
      (Numeral.Hexadecimal.Digits.equivalent a b = true <-> a = b)
      /\ (Numeral.Hexadecimal.Digits.discern a b = true <-> ~ (a = b))
  := fun (a : Numeral.Hexadecimal.Digits) (b : Numeral.Hexadecimal.Digits) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_numeral_hexadecimal_signed_discernible
  : forall (a : Numeral.Hexadecimal.Signed) (b : Numeral.Hexadecimal.Signed),
      (Numeral.Hexadecimal.Signed.equivalent a b = true <-> a = b)
      /\ (Numeral.Hexadecimal.Signed.discern a b = true <-> ~ (a = b))
  := fun (a : Numeral.Hexadecimal.Signed) (b : Numeral.Hexadecimal.Signed) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_numeral_hexadecimal_fractional_discernible
  : forall (a : Numeral.Hexadecimal.Fractional) (b : Numeral.Hexadecimal.Fractional),
      (Numeral.Hexadecimal.Fractional.equivalent a b = true <-> a = b)
      /\ (Numeral.Hexadecimal.Fractional.discern a b = true <-> ~ (a = b))
  := fun (a : Numeral.Hexadecimal.Fractional) (b : Numeral.Hexadecimal.Fractional) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_numeral_unsigned_discernible
  : forall (a : Numeral.Unsigned) (b : Numeral.Unsigned),
      (Numeral.Unsigned.equivalent a b = true <-> a = b)
      /\ (Numeral.Unsigned.discern a b = true <-> ~ (a = b))
  := fun (a : Numeral.Unsigned) (b : Numeral.Unsigned) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_numeral_signed_discernible
  : forall (a : Numeral.Signed) (b : Numeral.Signed),
      (Numeral.Signed.equivalent a b = true <-> a = b)
      /\ (Numeral.Signed.discern a b = true <-> ~ (a = b))
  := fun (a : Numeral.Signed) (b : Numeral.Signed) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).

Definition types_all_delivers_numeral_fractional_discernible
  : forall (a : Numeral.Fractional) (b : Numeral.Fractional),
      (Numeral.Fractional.equivalent a b = true <-> a = b)
      /\ (Numeral.Fractional.discern a b = true <-> ~ (a = b))
  := fun (a : Numeral.Fractional) (b : Numeral.Fractional) .
      conjoin (Discernible.equivalence.reflection a b), (Discernible.discernment.reflection a b).
