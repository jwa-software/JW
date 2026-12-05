(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* [Relation.Lattice] names the class and its notation, which the umbrella does
 * not export; the [Bool] instance under guard comes from the umbrella.
 *)
From Principia Require Import Relation.Lattice.
From Principia Require Import Types.Base.All.

Definition types_base_all_delivers_bool
  : Bool
  := true.

Definition types_base_all_delivers_bool_lattice
  : forall (a : Bool) (b : Bool), (Bool.and a b [= a /\ a [= Bool.or a b)%lattice
  := fun (a : Bool) (b : Bool) .
      conjoin (Lattice.meeting.left.intensivity a b), (Lattice.joining.left.extensivity a b).

Definition types_base_all_delivers_bool_lattice_order
  : (false [= true)%lattice /\ ~ (true [= false)%lattice
  := conjoin
      (fun (_ : false = true) . Identity.reflexivity true),
      (fun (h : (true [= false)%lattice) .
        Bool.distinctness.backward (h (Identity.reflexivity true))).

Definition types_base_all_delivers_bool_dichotomy
  : forall (b : Bool), b = true \/ b = false
  := Bool.dichotomy.

Definition types_base_all_delivers_bool_and_or_bounded_lattice
  : Lattice.Bounded Bool.LessThanOrEqualTo Bool.and Bool.or false true
  := _.

Definition types_base_all_delivers_bool_and_or_distributive_lattice
  : Lattice.Distributive Bool.LessThanOrEqualTo Bool.and Bool.or
  := _.

Definition types_base_all_delivers_bool_lattice_meeting_right_annihilation
  : forall (a : Bool), Lattice.Equivalent (Bool.and a false) false
  := Lattice.Bounded.Below.meeting.right.annihilation.

Definition types_base_all_delivers_bool_lattice_joining_right_annihilation
  : forall (a : Bool), Lattice.Equivalent (Bool.or a true) true
  := Lattice.Bounded.Above.joining.right.annihilation.

Definition types_base_all_delivers_bool_lattice_distributivity
  : forall (a : Bool) (b : Bool) (c : Bool),
      Lattice.Equivalent (Bool.and a (Bool.or b c)) (Bool.or (Bool.and a b) (Bool.and a c))
  := Lattice.Distributive.meeting.left.distributivity.over.joining.

Definition types_base_all_delivers_bool_conjunction_idempotence
  : forall (b : Bool), Bool.and b b = b
  := Bool.conjunction.idempotence.

Definition types_base_all_delivers_bool_disjunction_idempotence
  : forall (b : Bool), Bool.or b b = b
  := Bool.disjunction.idempotence.

Definition types_base_all_delivers_bool_conjunction_annihilation
  : forall (b : Bool), Bool.and false b = false /\ Bool.and b false = false
  := Bool.conjunction.annihilation.

Definition types_base_all_delivers_bool_conjunction_left_distributivity_over_disjunction
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      Bool.and b1 (Bool.or b2 b3) = Bool.or (Bool.and b1 b2) (Bool.and b1 b3)
  := Bool.conjunction.left.distributivity.over.disjunction.

Definition types_base_all_delivers_bool_conjunction_right_distributivity_over_disjunction
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      Bool.and (Bool.or b2 b3) b1 = Bool.or (Bool.and b2 b1) (Bool.and b3 b1)
  := Bool.conjunction.right.distributivity.over.disjunction.

Definition types_base_all_delivers_bool_conjunction_distributivity_over_disjunction
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      Bool.and b1 (Bool.or b2 b3) = Bool.or (Bool.and b1 b2) (Bool.and b1 b3)
      /\ Bool.and (Bool.or b2 b3) b1 = Bool.or (Bool.and b2 b1) (Bool.and b3 b1)
  := Bool.conjunction.distributivity.over.disjunction.

Definition types_base_all_delivers_bool_disjunction_conicality
  : forall (b1 : Bool) (b2 : Bool),
      Bool.or b1 b2 = false -> b1 = false /\ b2 = false
  := Bool.disjunction.conicality.

Definition types_base_all_delivers_bool_conjunction_integrality
  : forall (b1 : Bool) (b2 : Bool),
      Bool.and b1 b2 = false -> b1 = false \/ b2 = false
  := Bool.conjunction.integrality.

Definition types_base_all_delivers_comparison
  : Comparison
  := Comparison.Equal.

Definition types_base_all_delivers_kleene3
  : Kleene3
  := Kleene3.unknown.

Definition types_base_all_delivers_kleene3_without_excluded_middle
  : (Kleene3.unknown || ! Kleene3.unknown)%k3 = Kleene3.unknown
  := Identity.reflexivity Kleene3.unknown.

Definition types_base_all_delivers_kleene3_without_noncontradiction
  : (Kleene3.unknown && ! Kleene3.unknown)%k3 = Kleene3.unknown
  := Identity.reflexivity Kleene3.unknown.

Definition types_base_all_delivers_kleene3_de_morgan
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (! (v1 && v2))%k3 = (! v1 || ! v2)%k3
  := Kleene3.negation.De.Morgan.conjunction.

Definition types_base_all_delivers_kleene3_convert_from_bool
  : Kleene3.convert.from.bool true = Kleene3.true
  := Identity.reflexivity Kleene3.true.

Definition types_base_all_delivers_kleene3_implication_unknown
  : Kleene3.implies Kleene3.unknown Kleene3.unknown = Kleene3.unknown
  := Identity.reflexivity Kleene3.unknown.

Definition types_base_all_delivers_kleene3_conversion_exclusion
  : forall (b : Bool), ~ (Kleene3.convert.from.bool b = Kleene3.unknown)
  := Kleene3.conversion.exclusion.

Definition types_base_all_delivers_kleene3_compare
  : Kleene3.compare Kleene3.unknown Kleene3.true = Comparison.Less
  := Identity.reflexivity Comparison.Less.

Definition types_base_all_delivers_kleene3_truth_order
  : (Kleene3.false < Kleene3.true)%k3
  := I.

Definition types_base_all_delivers_kleene3_truth_strict_transitivity
  : forall (v1 : Kleene3) (v2 : Kleene3) (v3 : Kleene3),
      (v1 < v2)%k3 -> (v2 < v3)%k3 -> (v1 < v3)%k3
  := @Kleene3.truth.strict.transitivity.

Definition types_base_all_delivers_kleene3_truth_bottom
  : forall (v : Kleene3), (Kleene3.false <= v)%k3
  := Kleene3.truth.bottom.

Definition types_base_all_delivers_kleene3_truth_top
  : forall (v : Kleene3), (v <= Kleene3.true)%k3
  := Kleene3.truth.top.

Definition types_base_all_delivers_kleene3_min_max_bounded_lattice
  : Lattice.Bounded Kleene3.TruthLessThanOrEqualTo Kleene3.min Kleene3.max
      Kleene3.false Kleene3.true
  := _.

Definition types_base_all_delivers_kleene3_lattice_meeting_right_identity
  : forall (v : Kleene3), Lattice.Equivalent (Kleene3.min v Kleene3.true) v
  := Lattice.Bounded.Above.meeting.right.identity.

Definition types_base_all_delivers_kleene3_lattice_joining_right_identity
  : forall (v : Kleene3), Lattice.Equivalent (Kleene3.max v Kleene3.false) v
  := Lattice.Bounded.Below.joining.right.identity.

Definition types_base_all_delivers_kleene3_conjunction_minimum
  : forall (v1 : Kleene3) (v2 : Kleene3), (v1 && v2)%k3 = Kleene3.min v1 v2
  := Kleene3.conjunction.minimum.

Definition types_base_all_delivers_kleene3_disjunction_maximum
  : forall (v1 : Kleene3) (v2 : Kleene3), (v1 || v2)%k3 = Kleene3.max v1 v2
  := Kleene3.disjunction.maximum.

Definition types_base_all_delivers_kleene3_kleene_condition
  : forall (v1 : Kleene3) (v2 : Kleene3), (v1 && ! v1 <= v2 || ! v2)%k3
  := Kleene3.negation.Kleene.

Definition types_base_all_delivers_kleene3_information_bottom
  : forall (v : Kleene3), (Kleene3.unknown [= v)%k3
  := Kleene3.information.bottom.

Definition types_base_all_delivers_kleene3_information_incomparability
  : ~ ((Kleene3.true [= Kleene3.false)%k3) /\ ~ ((Kleene3.false [= Kleene3.true)%k3)
  := Kleene3.information.incomparability.

Definition types_base_all_delivers_kleene3_information_monotonicity_conjunction
  : forall (v1 : Kleene3) (v1' : Kleene3) (v2 : Kleene3) (v2' : Kleene3),
      (v1 [= v1')%k3 -> (v2 [= v2')%k3 -> (v1 && v2 [= v1' && v2')%k3
  := @Kleene3.information.monotonicity.conjunction.

Definition types_base_all_delivers_kleene3_information_monotonicity_implication
  : forall (v1 : Kleene3) (v1' : Kleene3) (v2 : Kleene3) (v2' : Kleene3),
      (v1 [= v1')%k3 -> (v2 [= v2')%k3 ->
      (Kleene3.implies v1 v2 [= Kleene3.implies v1' v2')%k3
  := @Kleene3.information.monotonicity.implication.

Definition types_base_all_delivers_kleene3_conjunction_truth_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 && v2)%k3 = Kleene3.true <-> v1 = Kleene3.true /\ v2 = Kleene3.true
  := Kleene3.conjunction.truth.specification.

Definition types_base_all_delivers_kleene3_conjunction_falsity_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 && v2)%k3 = Kleene3.false <-> v1 = Kleene3.false \/ v2 = Kleene3.false
  := Kleene3.conjunction.falsity.specification.

Definition types_base_all_delivers_kleene3_disjunction_truth_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 || v2)%k3 = Kleene3.true <-> v1 = Kleene3.true \/ v2 = Kleene3.true
  := Kleene3.disjunction.truth.specification.

Definition types_base_all_delivers_kleene3_disjunction_falsity_specification
  : forall (v1 : Kleene3) (v2 : Kleene3),
      (v1 || v2)%k3 = Kleene3.false <-> v1 = Kleene3.false /\ v2 = Kleene3.false
  := Kleene3.disjunction.falsity.specification.

Definition types_base_all_delivers_kleene3_negation_truth_specification
  : forall (v : Kleene3), (! v)%k3 = Kleene3.true <-> v = Kleene3.false
  := Kleene3.negation.truth.specification.

Definition types_base_all_delivers_kleene3_negation_falsity_specification
  : forall (v : Kleene3), (! v)%k3 = Kleene3.false <-> v = Kleene3.true
  := Kleene3.negation.falsity.specification.

Definition types_base_all_delivers_kleene3_negation_unknown_specification
  : forall (v : Kleene3), (! v)%k3 = Kleene3.unknown <-> v = Kleene3.unknown
  := Kleene3.negation.unknown.specification.

Definition types_base_all_delivers_kleene3_conversion_truth_specification
  : forall (b : Bool), Kleene3.convert.from.bool b = Kleene3.true <-> b = true
  := Kleene3.conversion.truth.specification.

Definition types_base_all_delivers_kleene3_conversion_falsity_specification
  : forall (b : Bool), Kleene3.convert.from.bool b = Kleene3.false <-> b = false
  := Kleene3.conversion.falsity.specification.

Definition types_base_all_delivers_kleene3_conversion_retraction
  : forall (b : Bool), Kleene3.convert.into.bool (Kleene3.convert.from.bool b) = Option.Some b
  := Kleene3.conversion.retraction.

Definition types_base_all_delivers_kleene3_conversion_inversion
  : forall (v : Kleene3) (b : Bool),
      Kleene3.convert.into.bool v = Option.Some b <-> v = Kleene3.convert.from.bool b
  := Kleene3.conversion.inversion.

Definition types_base_all_delivers_kleene3_conversion_unknown_specification
  : forall (v : Kleene3), Kleene3.convert.into.bool v = Option.None <-> v = Kleene3.unknown
  := Kleene3.conversion.unknown.specification.

Definition types_base_all_delivers_kleene3_test_truth_specification
  : forall (v : Kleene3), Kleene3.test.true v = true <-> v = Kleene3.true
  := Kleene3.testing.truth.specification.

Definition types_base_all_delivers_kleene3_test_falsity_specification
  : forall (v : Kleene3), Kleene3.test.not.false v = false <-> v = Kleene3.false
  := Kleene3.testing.falsity.specification.

Definition types_base_all_delivers_kleene3_test_weakening
  : forall (v : Kleene3), Kleene3.test.true v = true -> Kleene3.test.not.false v = true
  := Kleene3.testing.weakening.

Definition types_base_all_delivers_kleene3_test_absorption
  : forall (v : Kleene3),
      Bool.and (Kleene3.test.not.false v) (Kleene3.test.true v) = Kleene3.test.true v
  := Kleene3.testing.absorption.

Definition types_base_all_delivers_kleene3_test_truth_conversion
  : forall (b : Bool), Kleene3.test.true (Kleene3.convert.from.bool b) = b
  := Kleene3.testing.truth.conversion.

Definition types_base_all_delivers_kleene3_test_falsity_conversion
  : forall (b : Bool), Kleene3.test.not.false (Kleene3.convert.from.bool b) = b
  := Kleene3.testing.falsity.conversion.

Definition types_base_all_delivers_kleene3_test_truth_conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.true (v1 && v2)%k3 = Bool.and (Kleene3.test.true v1) (Kleene3.test.true v2)
  := Kleene3.testing.truth.conjunction.

Definition types_base_all_delivers_kleene3_test_truth_disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.true (v1 || v2)%k3 = Bool.or (Kleene3.test.true v1) (Kleene3.test.true v2)
  := Kleene3.testing.truth.disjunction.

Definition types_base_all_delivers_kleene3_test_falsity_conjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.not.false (v1 && v2)%k3
      = Bool.and (Kleene3.test.not.false v1) (Kleene3.test.not.false v2)
  := Kleene3.testing.falsity.conjunction.

Definition types_base_all_delivers_kleene3_test_falsity_disjunction
  : forall (v1 : Kleene3) (v2 : Kleene3),
      Kleene3.test.not.false (v1 || v2)%k3
      = Bool.or (Kleene3.test.not.false v1) (Kleene3.test.not.false v2)
  := Kleene3.testing.falsity.disjunction.

Definition types_base_all_delivers_kleene3_test_truth_negation
  : forall (v : Kleene3),
      Kleene3.test.true (! v)%k3 = Bool.negate (Kleene3.test.not.false v)
  := Kleene3.testing.truth.negation.

Definition types_base_all_delivers_kleene3_test_falsity_negation
  : forall (v : Kleene3),
      Kleene3.test.not.false (! v)%k3 = Bool.negate (Kleene3.test.true v)
  := Kleene3.testing.falsity.negation.

Definition types_base_all_computes_kleene3_convert_into_bool_unknown
  : Kleene3.convert.into.bool Kleene3.unknown = Option.None
  := Identity.reflexivity _.

Definition types_base_all_computes_kleene3_test_true_unknown
  : Kleene3.test.true Kleene3.unknown = false
  := Identity.reflexivity _.

Definition types_base_all_computes_kleene3_test_not_false_unknown
  : Kleene3.test.not.false Kleene3.unknown = true
  := Identity.reflexivity _.

Definition types_base_all_delivers_unit
  : Unit
  := Unit.introduction.

Definition types_base_all_delivers_empty
  : forall (A : Type), Empty -> A
  := fun (A : Type) . Empty.elimination A.
