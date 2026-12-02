(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* [Export], so a client that imports this file alone gets the open scope of
 * [Core.All] and every class the fields below hold.
 *)
From JW Require Export Core.All.
From JW Require Export Relation.Antisymmetric.
From JW Require Export Relation.Irreflexive.
From JW Require Export Relation.Reflexive.
From JW Require Export Relation.Total.
From JW Require Export Relation.Transitive.
From JW Require Export Relation.Trichotomous.

(* The four orders are read under [Order]: [Order.Partial R] is a partial
 * order, [Order.Total.Strict R] a strict total order. Inside [Module Order]
 * the name [Total] is [Order.Total], so the property of totality is written
 * [Relation.Total.Total].
 *)
Module Order. (* Order *)

Module Partial. (* Order.Partial *)

Class T {A : Type} (R : A -> A -> Prop) : Prop :=
  { reflexivity  :: Reflexive     R
  ; antisymmetry :: Antisymmetric R
  ; transitivity :: Transitive    R }.

Abbreviation Partial := T.

Module Strict. (* Order.Partial.Strict *)

Class T {A : Type} (R : A -> A -> Prop) : Prop :=
  { irreflexivity :: Irreflexive R
  ; transitivity  :: Transitive  R }.

Abbreviation Strict := T.

(* From [R x y] and [R y x], transitivity gives [R x x], which irreflexivity
 * refuses.
 *)
(* Order.Partial.Strict.asymmetry *)
Theorem asymmetry
  : forall {A : Type} {R : A -> A -> Prop} {S : Strict R} (x : A) (y : A),
      R x y -> ~ R y x.
Proof.
  intros A R S x y forward.
  simpl (~ _) in |- *.
  intro backward.
  ex (Irreflexive.irreflexivity &x (Transitive.transitivity &x &y &x &forward &backward))
    quodlibet.
Qed.

End Strict. (* Order.Partial.Strict *)

Abbreviation Strict := Strict.T.

End Partial. (* Order.Partial *)

Abbreviation Partial := Partial.T.

Module Total. (* Order.Total *)

Class T {A : Type} (R : A -> A -> Prop) : Prop :=
  { partial  :: Order.Partial        R
  ; totality :: Relation.Total.Total R }.

Abbreviation Total := T.

Module Strict. (* Order.Total.Strict *)

Class T {A : Type} (R : A -> A -> Prop) : Prop :=
  { partial    :: Order.Partial.Strict R
  ; trichotomy :: Trichotomous         R }.

Abbreviation Strict := T.

End Strict. (* Order.Total.Strict *)

Abbreviation Strict := Strict.T.

End Total. (* Order.Total *)

Abbreviation Total := Total.T.

End Order. (* Order *)

(* A [::] field is an instance only where its module is imported;
 * these lines make each one an instance wherever this file is.
 *)
#[export] Existing Instance Order.Partial.reflexivity.
#[export] Existing Instance Order.Partial.antisymmetry.
#[export] Existing Instance Order.Partial.transitivity.
#[export] Existing Instance Order.Partial.Strict.irreflexivity.
#[export] Existing Instance Order.Partial.Strict.transitivity.
#[export] Existing Instance Order.Total.partial.
#[export] Existing Instance Order.Total.totality.
#[export] Existing Instance Order.Total.Strict.partial.
#[export] Existing Instance Order.Total.Strict.trichotomy.
