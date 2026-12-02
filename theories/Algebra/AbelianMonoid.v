(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.Commutative.
From JW Require Import Algebra.Monoid.
From JW Require Import Core.All.

Module AbelianMonoid. (* AbelianMonoid *)

Class T {A : Type} (op : A -> A -> A) (identity : A) : Prop :=
  { monoid
    :: Monoid op identity
  ; commutative
    :: Commutative op }.

Abbreviation AbelianMonoid := T.

End AbelianMonoid. (* AbelianMonoid *)

Abbreviation AbelianMonoid := AbelianMonoid.T.

#[export] Existing Instance AbelianMonoid.monoid.
#[export] Existing Instance AbelianMonoid.commutative.
