(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Tactics.Witness.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Typeclass.Discernible.
From JW Require Import Types.Typeclass.Functor.
From JW Require Import Types.Typeclass.Monad.

Local Unset Elimination Schemes.

Module Option. (* Option *)

Inductive T (A : Type) : Type :=
  | None : T A
  | Some : A -> T A.

Arguments None {A}.
Arguments Some {A} a.

Abbreviation Option := T.

(* [forall {A : Type} {B : Type}, (A -> B) -> Option A -> Option B] *)
Definition map := fun {A : Type} {B : Type} (f : A -> B) (o : Option A) .
  match o return Option B with
  | None   => None
  | Some a => Some (f a)
  end.

(* The value handed on to [f], which may fail in turn; [None] stays [None]. *)
(* [forall {A : Type} {B : Type}, Option A -> (A -> Option B) -> Option B] *)
Definition bind := fun {A : Type} {B : Type} (o : Option A) (f : A -> Option B) .
  match o with
  | None   => None
  | Some a => f a
  end.

(* The value held, or [d] when there is none. *)
(* [forall {A : Type}, A -> Option A -> A] *)
Definition unwrap_or := fun {A : Type} (d : A) (o : Option A) .
  match o with
  | None   => d
  | Some a => a
  end.

(* The value held, given a proof that there is one: at [None] the proof
 * refutes [None = None], so no call reaches that branch and it answers by
 * eliminating [Falsum].
 *)
(* [forall {A : Type} (o : Option A), ~ (o = None) -> A] *)
Definition unwrap := fun {A : Type} (o : Option A) .
  match o as p return ~ (p = None) -> A with
  | None   => fun (h : ~ (None = None)) .
                match h (refl None) return A with end
  | Some a => fun (_ : ~ (Some a = None)) . a
  end.

(* [forall {A : Type}, Option A -> Bool] *)
Definition is_some := fun {A : Type} (o : Option A) .
  match o with
  | None   => false
  | Some _ => true
  end.

(* [forall {A : Type}, Option A -> Bool] *)
Definition is_none := fun {A : Type} (o : Option A) .
  match o with
  | None   => true
  | Some _ => false
  end.

(* Both hold nothing, or both hold values that [tester] passes. *)
(* [forall {A : Type}, (A -> A -> Bool) -> Option A -> Option A -> Bool] *)
Definition test := fun {A : Type} (tester : A -> A -> Bool) (o1 : Option A) (o2 : Option A) .
  match o1, o2 with
  | None,   None   => true
  | Some a, Some b => tester a b
  | _,      _      => false
  end.

(* [forall {A : Type}, Option A -> Option A -> Bool] *)
Abbreviation equivalent := Discernible.equivalent.

(* [forall {A : Type}, Option A -> Option A -> Bool] *)
Abbreviation discern := Discernible.discern.

Module some. (* some *)

(* some.injectivity *)
Theorem injectivity
  : forall {A : Type} {a : A} {b : A}, Some a = Some b -> a = b.
Proof.
  intros A a b e.
  let f := fun (o : Option A) . match o with | Some x => x | None => a end.
  congru f, e |- e'.
  simpl in e'.
  ipso e'.
Qed.

End some. (* some *)

Module mapping. (* mapping *)

(* mapping.identity *)
Theorem identity
  : forall {A : Type} (o : Option A), map (fun (a : A) . a) o = o.
Proof.
  intros A o.
  match o with | | a end; simpl map in |- *; quod idem est.
Qed.

(* mapping.composition *)
Theorem composition
  : forall {A : Type} {B : Type} {C : Type} (f : A -> B) (g : B -> C) (o : Option A),
      map g (map f o) = map (fun (a : A) . g (f a)) o.
Proof.
  intros A B C f g o.
  match o with | | a end; simpl in |- *; quod idem est.
Qed.

End mapping. (* mapping *)

Module binding. (* binding *)

Module left. (* binding.left *)

(* binding.left.identity *)
Theorem identity
  : forall {A : Type} {B : Type} (a : A) (f : A -> Option B), bind (Some a) f = f a.
Proof.
  intros A B a f.
  simpl bind in |- *.
  quod idem est.
Qed.

End left. (* binding.left *)

Module right. (* binding.right *)

(* binding.right.identity *)
Theorem identity
  : forall {A : Type} (o : Option A), bind o (fun (a : A) . Some a) = o.
Proof.
  intros A o.
  match o with | | a end; simpl bind in |- *; quod idem est.
Qed.

End right. (* binding.right *)

(* binding.associativity *)
Theorem associativity
  : forall {A : Type} {B : Type} {C : Type} (o : Option A) (f : A -> Option B)
      (g : B -> Option C),
      bind (bind o f) g = bind o (fun (a : A) . bind (f a) g).
Proof.
  intros A B C o f g.
  match o with | | a end; simpl in |- *; quod idem est.
Qed.

End binding. (* binding *)

Module defaulting. (* defaulting *)

(* defaulting.retraction *)
Theorem retraction
  : forall {A : Type} (d : A) (a : A), unwrap_or d (Some a) = a.
Proof.
  intros A d a.
  simpl unwrap_or in |- *.
  quod idem est.
Qed.

(* defaulting.fallback *)
Theorem fallback
  : forall {A : Type} (d : A), unwrap_or d None = d.
Proof.
  intros A d.
  simpl unwrap_or in |- *.
  quod idem est.
Qed.

End defaulting. (* defaulting *)

Module unwrapping. (* unwrapping *)

(* unwrapping.retraction *)
Theorem retraction
  : forall {A : Type} (a : A) (h : ~ (Some a = None)), unwrap (Some a) h = a.
Proof.
  intros A a h.
  simpl unwrap in |- *.
  quod idem est.
Qed.

(* unwrapping.restoration *)
Theorem restoration
  : forall {A : Type} (o : Option A) (h : ~ (o = None)), Some (unwrap o h) = o.
Proof.
  intros A o h.
  match o with | None | Some a end.
  - ex (h (refl None)) quodlibet.
  - simpl unwrap in |- *.
    quod idem est.
Qed.

(* The value does not depend on which proof of [~ (o = None)] is given. *)
(* unwrapping.irrelevance *)
Theorem irrelevance
  : forall {A : Type} (o : Option A) (h1 : ~ (o = None)) (h2 : ~ (o = None)),
      unwrap o h1 = unwrap o h2.
Proof.
  intros A o h1 h2.
  match o with | None | Some a end.
  - ex (h1 (refl None)) quodlibet.
  - simpl unwrap in |- *.
    quod idem est.
Qed.

End unwrapping. (* unwrapping *)

Module classification. (* classification *)

Module some. (* classification.some *)

(* classification.some.specification *)
Theorem specification
  : forall {A : Type} (o : Option A), is_some o = true <-> forsome (a : A), o = Some a.
Proof.
  intros A o.
  divide et impera.
  - intro h.
    match &o with | | a end.
    + simpl in &h.
      ex &h quodlibet.
    + exists &a.
      quod idem est.
  - intro h.
    match &h with | introduction a e end.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End some. (* classification.some *)

Module none. (* classification.none *)

(* classification.none.specification *)
Theorem specification
  : forall {A : Type} (o : Option A), is_none o = true <-> o = None.
Proof.
  intros A o.
  divide et impera.
  - intro h.
    match &o with | | a end.
    + quod idem est.
    + simpl in &h.
      ex &h quodlibet.
  - intro h.
    leibniz &h in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End none. (* classification.none *)

End classification. (* classification *)

Module test. (* test *)

(* test.reflection *)
Theorem reflection
  : forall {A : Type} (tester : A -> A -> Bool),
      Discernible tester ->
      forall (o1 : Option A) (o2 : Option A), test tester o1 o2 = true <-> o1 = o2.
Proof.
  intros A tester D o1 o2.
  match &o1 with | | a end; match &o2 with | | b end; simpl in |- *.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - let proof r : tester &a &b = true <-> &a = &b := Discernible.reflection &a &b.
    divide et impera.
    + intro e.
      leibniz (modus aequans &r, &e) in |- *.
      quod idem est.
    + intro e.
      ipso (modus aequans &r, (some.injectivity &e)).
Qed.

End test. (* test *)

(* An option tells its values apart when the values it holds do. *)
Instance discernible
  : forall {A : Type} {tester : A -> A -> Bool},
      Discernible tester -> Discernible (test tester) :=
  fun (A : Type) (tester : A -> A -> Bool) (D : Discernible tester) .
    ({| Discernible.reflection := test.reflection tester D |}).

End Option. (* Option *)

Abbreviation Option := Option.T.

Existing Instance Option.discernible.

(* [Some] and [None] stay reachable unprefixed. An abbreviation is the ctor
 * itself, so [Some a] still serves as a [match] pattern, the implicit [A]
 * survives, and both still print bare. It does not reserve the name: a
 * later file declaring its own [Some] rebinds this one, silently and with
 * no warning.
 *)
Abbreviation None := Option.None.
Abbreviation Some := Option.Some.

(* A parsing function of [Number Notation] or [String Notation] answers [None]
 * to refuse a literal. The plugin finds [Option] by this name and tells [Some]
 * from [None] by their arguments, not their order.
 *)
Register Option.T as core.option.type.

Instance Option_functor
  : Functor Option :=
  {| Functor.map         := fun (A : Type) (B : Type) . Option.map
   ; Functor.identity    := @Option.mapping.identity
   ; Functor.composition := @Option.mapping.composition |}.

Instance Option_monad
  : Monad Option :=
  {| Monad.unit          := fun (A : Type) (a : A) . Some a
   ; Monad.bind          := fun (A : Type) (B : Type) . Option.bind
   ; Monad.identity      :=
       fun (A : Type) (B : Type) (a : A) (f : A -> Option B) (o : Option A) .
         conjoin (Option.binding.left.identity a f), (Option.binding.right.identity o)
   ; Monad.associativity := @Option.binding.associativity |}.
