(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* [Export], so a client that imports this file alone gets the four order
 * classes that the laws and instances below are stated in.
 *)
From JW Require Export Relation.Order.

Module Closure. (* Closure *)

Module Reflexive. (* Closure.Reflexive *)

(* [x] is below [y] under the reflexive closure of [R] when it is [y] or below
 * [y] under [R]: the strict order [<] gives [<=].
 *)
(* [forall {A : Type}, (A -> A -> Prop) -> A -> A -> Prop] *)
Definition T :=
  fun {A : Type} (R : A -> A -> Prop) (x : A) (y : A) .
    (x = y \/ R x y).

(* Inside [Module Closure] the name [Reflexive] is the closure; no law here
 * asks for the class of reflexive relations.
 *)
Abbreviation Reflexive := T.

(* Closure.Reflexive.reflexivity *)
Theorem reflexivity
  : forall {A : Type} {R : A -> A -> Prop} (x : A),
      Reflexive R x x.
Proof.
  intros A R x.
  ipso (disjoin (Identity.reflexivity &x), _).
Qed.

(* Closure.Reflexive.inclusion *)
Theorem inclusion
  : forall {A : Type} {R : A -> A -> Prop} (x : A) (y : A),
      R x y -> Reflexive R x y.
Proof.
  intros A R x y h.
  ipso (disjoin _, &h).
Qed.

(* Closure.Reflexive.transitivity *)
Theorem transitivity
  : forall {A : Type} {R : A -> A -> Prop} {Tr : Transitive R} (l : A) (m : A) (n : A),
      Reflexive R l m -> Reflexive R m n -> Reflexive R l n.
Proof.
  intros A R Tr l m n h1 h2.
  simpl T in h1, h2 |- *.
  match &h1 with | e1 | below1 end.
  - leibniz &e1 in |- *.
    ipso &h2.
  - match &h2 with | e2 | below2 end.
    + leibniz &e2 in &below1.
      ipso (disjoin _, &below1).
    + ipso (disjoin _, (Transitive.transitivity &l &m &n &below1 &below2)).
Qed.

Module left. (* Closure.Reflexive.left *)

(* The closure in the left premise is absorbed: [l <= m] and [m < n] give
 * [l < n].
 *)
(* Closure.Reflexive.left.absorption *)
Theorem absorption
  : forall {A : Type} {R : A -> A -> Prop} {Tr : Transitive R} {l : A} {m : A} {n : A},
      Reflexive R l m -> R m n -> R l n.
Proof.
  intros A R Tr l m n h k.
  simpl T in &h.
  match &h with | e | below end.
  - leibniz &e in |- *.
    ipso &k.
  - ipso (Transitive.transitivity &l &m &n &below &k).
Qed.

End left. (* Closure.Reflexive.left *)

Module right. (* Closure.Reflexive.right *)

(* The closure in the right premise is absorbed: [l < m] and [m <= n] give
 * [l < n].
 *)
(* Closure.Reflexive.right.absorption *)
Theorem absorption
  : forall {A : Type} {R : A -> A -> Prop} {Tr : Transitive R} {l : A} {m : A} {n : A},
      R l m -> Reflexive R m n -> R l n.
Proof.
  intros A R Tr l m n h k.
  simpl T in &k.
  match &k with | e | below end.
  - leibniz &e in &h.
    ipso &h.
  - ipso (Transitive.transitivity &l &m &n &h &below).
Qed.

End right. (* Closure.Reflexive.right *)

(* Of [R x y] and [R y x] asymmetry refuses the pair, so two bounds under the
 * closure leave only [x = y].
 *)
(* Closure.Reflexive.antisymmetry *)
Theorem antisymmetry
  : forall {A : Type} {R : A -> A -> Prop} {S : Order.Partial.Strict R} (m : A) (n : A),
      Reflexive R m n -> Reflexive R n m -> m = n.
Proof.
  intros A R S m n h1 h2.
  simpl T in h1, h2.
  match &h1 with | e1 | below1 end.
  - ipso &e1.
  - match &h2 with | e2 | below2 end.
    + ipso (Identity.symmetry &e2).
    + ex (Order.Partial.Strict.asymmetry &m &n &below1 &below2) quodlibet.
Qed.

(* Closure.Reflexive.totality *)
Theorem totality
  : forall {A : Type} {R : A -> A -> Prop} {Tc : Trichotomous R} (m : A) (n : A),
      Reflexive R m n \/ Reflexive R n m.
Proof.
  intros A R Tc m n.
  simpl T in |- *.
  match (Trichotomous.trichotomy &m &n) with | below | rest end.
  - ipso (disjoin (disjoin _, &below), _).
  - match &rest with | e | above end.
    + ipso (disjoin (disjoin &e, _), _).
    + ipso (disjoin _, (disjoin _, &above)).
Qed.

(* By trichotomy one of [R m n], [m = n] and [R n m] holds, so ruling out the
 * first leaves [n] below [m] under the closure; irreflexivity and asymmetry
 * give the converse.
 *)
(* Closure.Reflexive.negation *)
Theorem negation
  : forall {A : Type} {R : A -> A -> Prop} {S : Order.Total.Strict R} (m : A) (n : A),
      ~ R m n <-> Reflexive R n m.
Proof.
  intros A R S m n.
  simpl T in |- *.
  divide et impera.
  - intro h.
    match (Trichotomous.trichotomy &m &n) with | below | rest end.
    + ex (&h &below) quodlibet.
    + match &rest with | e | above end.
      * ipso (disjoin (Identity.symmetry &e), _).
      * ipso (disjoin _, &above).
  - intro h.
    simpl (~ _) in |- *.
    intro below.
    match &h with | e | above end.
    + leibniz &e in &below.
      ipso (Irreflexive.irreflexivity &m &below).
    + ipso (Order.Partial.Strict.asymmetry &m &n &below &above).
Qed.

End Reflexive. (* Closure.Reflexive *)

Abbreviation Reflexive := Reflexive.T.

End Closure. (* Closure *)

(* Outside [Module Closure], [Reflexive] is the class again, which the
 * instances below are built from.
 *)

Instance Closure_partial_order
  : forall {A : Type} {R : A -> A -> Prop} {S : Order.Partial.Strict R},
      Order.Partial (Closure.Reflexive R) :=
  fun {A : Type} {R : A -> A -> Prop} {S : Order.Partial.Strict R} .
    ({| Order.Partial.reflexivity :=
          {| Reflexive.reflexivity := Closure.Reflexive.reflexivity |}
      ; Order.Partial.antisymmetry :=
          {| Antisymmetric.antisymmetry := Closure.Reflexive.antisymmetry |}
      ; Order.Partial.transitivity :=
          {| Transitive.transitivity := Closure.Reflexive.transitivity |} |}).

Instance Closure_total_order
  : forall {A : Type} {R : A -> A -> Prop} {S : Order.Total.Strict R},
      Order.Total (Closure.Reflexive R) :=
  fun {A : Type} {R : A -> A -> Prop} {S : Order.Total.Strict R} .
    ({| Order.Total.partial := Closure_partial_order
      ; Order.Total.totality :=
          {| Total.totality := Closure.Reflexive.totality |} |}).
