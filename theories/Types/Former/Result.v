(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Tactics.Witness.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Former.Product.
From JW Require Import Types.Typeclass.Discernible.
From JW Require Import Types.Typeclass.Functor.
From JW Require Import Types.Typeclass.Monad.

Local Unset Elimination Schemes.

Module Result. (* Result *)

(* The outcome of a computation that may fail: a value of [A], or an error of
 * [E] that says why there is none. [Ok] comes first, as in OCaml's
 * [('a, 'e) result].
 *)
Inductive T (A : Type) (E : Type) : Type :=
  | Ok    : A -> T A E
  | Error : E -> T A E.

Arguments Ok    {A} {E} a.
Arguments Error {A} {E} e.

Abbreviation Result := T.

(* [forall {A : Type} {B : Type} {E : Type}, (A -> B) -> Result A E -> Result B E] *)
Definition map := fun {A : Type} {B : Type} {E : Type} (f : A -> B) (r : Result A E) .
  match r return Result B E with
  | Result.Ok a    => Result.Ok (f a)
  | Result.Error e => Result.Error e
  end.

(* [forall {A : Type} {E : Type} {F : Type}, (E -> F) -> Result A E -> Result A F] *)
Definition map_error := fun {A : Type} {E : Type} {F : Type} (g : E -> F) (r : Result A E) .
  match r return Result A F with
  | Result.Ok a    => Result.Ok a
  | Result.Error e => Result.Error (g e)
  end.

(* The value handed on to [f], which may fail in turn; an error stays as it
 * is.
 *)
(* [forall {A : Type} {B : Type} {E : Type}, Result A E -> (A -> Result B E) -> Result B E] *)
Definition bind := fun {A : Type} {B : Type} {E : Type} (r : Result A E) (f : A -> Result B E) .
  match r with
  | Result.Ok a    => f a
  | Result.Error e => Result.Error e
  end.

(* The value held, or [d] when there is an error. *)
(* [forall {A : Type} {E : Type}, A -> Result A E -> A] *)
Definition unwrap_or := fun {A : Type} {E : Type} (d : A) (r : Result A E) .
  match r with
  | Result.Ok a    => a
  | Result.Error _ => d
  end.

(* [forall {A : Type} {E : Type}, Result A E -> Bool] *)
Definition is_ok := fun {A : Type} {E : Type} (r : Result A E) .
  match r with
  | Result.Ok _    => true
  | Result.Error _ => false
  end.

(* [forall {A : Type} {E : Type}, Result A E -> Bool] *)
Definition is_error := fun {A : Type} {E : Type} (r : Result A E) .
  match r with
  | Result.Ok _    => false
  | Result.Error _ => true
  end.

Module convert. (* convert *)

Module into. (* convert.into *)

(* The value held, or [None] for an error, which is dropped. *)
(* [forall {A : Type} {E : Type}, Result A E -> Option A] *)
Definition option := fun {A : Type} {E : Type} (r : Result A E) .
  match r with
  | Result.Ok a    => Some a
  | Result.Error _ => None
  end.

End into. (* convert.into *)

Module from. (* convert.from *)

(* The value held, or the error [e] when there is none. *)
(* [forall {A : Type} {E : Type}, E -> Option A -> Result A E] *)
Definition option := fun {A : Type} {E : Type} (e : E) (o : Option A) .
  match o with
  | Some a => Result.Ok a
  | None   => Result.Error e
  end.

End from. (* convert.from *)

End convert. (* convert *)

(* Both hold values that the first of [tester] passes, or both hold errors
 * that the second passes.
 *)
(* [forall {A : Type} {E : Type},
 *    (A -> A -> Bool) * (E -> E -> Bool) -> Result A E -> Result A E -> Bool]
 *)
Definition test := fun {A : Type} {E : Type}
                    (tester : (A -> A -> Bool) * (E -> E -> Bool))
                    (r1 : Result A E) (r2 : Result A E) .
  match r1, r2 with
  | Result.Ok a1,    Result.Ok a2    => Product.first tester a1 a2
  | Result.Error e1, Result.Error e2 => Product.second tester e1 e2
  | _,               _               => false
  end.

(* [forall {A : Type} {E : Type}, Result A E -> Result A E -> Bool] *)
Abbreviation equivalent := Discernible.equivalent.

(* [forall {A : Type} {E : Type}, Result A E -> Result A E -> Bool] *)
Abbreviation discern := Discernible.discern.

(* distinctness *)
Theorem distinctness
  : forall {A : Type} {E : Type} (a : A) (e : E), ~ (Result.Ok a = Result.Error e).
Proof.
  intros A E a e.
  simpl (~ _) in |- *.
  intro h.
  ex &h quodlibet.
Qed.

Module ok. (* ok *)

(* ok.injectivity *)
Theorem injectivity
  : forall {A : Type} {E : Type} {a : A} {b : A},
      @Result.Ok A E a = Result.Ok b -> a = b.
Proof.
  intros A E a b h.
  let f := fun (r : Result A E) . match r with | Result.Ok x => x | Result.Error _ => &a end.
  congru &f, &h |- h'.
  simpl &f in &h'.
  ipso &h'.
Qed.

End ok. (* ok *)

Module error. (* error *)

(* error.injectivity *)
Theorem injectivity
  : forall {A : Type} {E : Type} {e : E} {f : E},
      @Result.Error A E e = Result.Error f -> e = f.
Proof.
  intros A E e f h.
  let g := fun (r : Result A E) . match r with | Result.Ok _ => &e | Result.Error x => x end.
  congru &g, &h |- h'.
  simpl &g in &h'.
  ipso &h'.
Qed.

End error. (* error *)

Module mapping. (* mapping *)

(* mapping.identity *)
Theorem identity
  : forall {A : Type} {E : Type} (r : Result A E), map (fun (a : A) . a) r = r.
Proof.
  intros A E r.
  match &r with | a | e end; simpl map in |- *; quod idem est.
Qed.

(* mapping.composition *)
Theorem composition
  : forall {A : Type} {B : Type} {C : Type} {E : Type} (f : A -> B) (g : B -> C)
      (r : Result A E),
      map g (map f r) = map (fun (a : A) . g (f a)) r.
Proof.
  intros A B C E f g r.
  match &r with | a | e end; simpl in |- *; quod idem est.
Qed.

Module error. (* mapping.error *)

(* mapping.error.identity *)
Theorem identity
  : forall {A : Type} {E : Type} (r : Result A E), map_error (fun (e : E) . e) r = r.
Proof.
  intros A E r.
  match &r with | a | e end; simpl map_error in |- *; quod idem est.
Qed.

(* mapping.error.composition *)
Theorem composition
  : forall {A : Type} {E : Type} {F : Type} {G : Type} (f : E -> F) (g : F -> G)
      (r : Result A E),
      map_error g (map_error f r) = map_error (fun (e : E) . g (f e)) r.
Proof.
  intros A E F G f g r.
  match &r with | a | e end; simpl in |- *; quod idem est.
Qed.

End error. (* mapping.error *)

End mapping. (* mapping *)

Module binding. (* binding *)

Module left. (* binding.left *)

(* binding.left.identity *)
Theorem identity
  : forall {A : Type} {B : Type} {E : Type} (a : A) (f : A -> Result B E),
      bind (Result.Ok a) f = f a.
Proof.
  intros A B E a f.
  simpl bind in |- *.
  quod idem est.
Qed.

End left. (* binding.left *)

Module right. (* binding.right *)

(* binding.right.identity *)
Theorem identity
  : forall {A : Type} {E : Type} (r : Result A E), bind r (fun (a : A) . Result.Ok a) = r.
Proof.
  intros A E r.
  match &r with | a | e end; simpl bind in |- *; quod idem est.
Qed.

End right. (* binding.right *)

(* binding.associativity *)
Theorem associativity
  : forall {A : Type} {B : Type} {C : Type} {E : Type} (r : Result A E)
      (f : A -> Result B E) (g : B -> Result C E),
      bind (bind r f) g = bind r (fun (a : A) . bind (f a) g).
Proof.
  intros A B C E r f g.
  match &r with | a | e end; simpl in |- *; quod idem est.
Qed.

End binding. (* binding *)

Module defaulting. (* defaulting *)

(* defaulting.retraction *)
Theorem retraction
  : forall {A : Type} {E : Type} (d : A) (a : A), unwrap_or d (@Result.Ok A E a) = a.
Proof.
  intros A E d a.
  simpl unwrap_or in |- *.
  quod idem est.
Qed.

(* defaulting.fallback *)
Theorem fallback
  : forall {A : Type} {E : Type} (d : A) (e : E), unwrap_or d (@Result.Error A E e) = d.
Proof.
  intros A E d e.
  simpl unwrap_or in |- *.
  quod idem est.
Qed.

End defaulting. (* defaulting *)

Module classification. (* classification *)

Module ok. (* classification.ok *)

(* classification.ok.specification *)
Theorem specification
  : forall {A : Type} {E : Type} (r : Result A E),
      is_ok r = true <-> forsome (a : A), r = Result.Ok a.
Proof.
  intros A E r.
  divide et impera.
  - intro h.
    match &r with | a | e end.
    + exists &a.
      quod idem est.
    + simpl in &h.
      ex &h quodlibet.
  - intro h.
    match &h with | introduction a e end.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End ok. (* classification.ok *)

Module error. (* classification.error *)

(* classification.error.specification *)
Theorem specification
  : forall {A : Type} {E : Type} (r : Result A E),
      is_error r = true <-> forsome (e : E), r = Result.Error e.
Proof.
  intros A E r.
  divide et impera.
  - intro h.
    match &r with | a | e end.
    + simpl in &h.
      ex &h quodlibet.
    + exists &e.
      quod idem est.
  - intro h.
    match &h with | introduction e e' end.
    leibniz &e' in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End error. (* classification.error *)

End classification. (* classification *)

Module conversion. (* conversion *)

Module option. (* conversion.option *)

(* conversion.option.retraction *)
Theorem retraction
  : forall {A : Type} {E : Type} (e : E) (o : Option A), convert.into.option (convert.from.option e o) = o.
Proof.
  intros A E e o.
  match &o with | | a end; simpl in |- *; quod idem est.
Qed.

(* conversion.option.specification *)
Theorem specification
  : forall {A : Type} {E : Type} (r : Result A E) (a : A),
      convert.into.option r = Some a <-> r = Result.Ok a.
Proof.
  intros A E r a.
  divide et impera.
  - intro h.
    match &r with | b | e end.
    + simpl in &h.
      leibniz (Option.some.injectivity &h) in |- *.
      quod idem est.
    + simpl in &h.
      ex &h quodlibet.
  - intro h.
    leibniz &h in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End option. (* conversion.option *)

End conversion. (* conversion *)

Module test. (* test *)

(* test.reflection *)
Theorem reflection
  : forall {A : Type} {E : Type} (tester : (A -> A -> Bool) * (E -> E -> Bool)),
      Discernible (Product.first tester) -> Discernible (Product.second tester) ->
      forall (r1 : Result A E) (r2 : Result A E), test tester r1 r2 = true <-> r1 = r2.
Proof.
  intros A E tester.
  match &tester with | ok_tester error_tester end.
  simpl in |- *.
  intros DA DE r1 r2.
  match &r1 with | a1 | e1 end; match &r2 with | a2 | e2 end; simpl in |- *.
  - let proof h : ok_tester &a1 &a2 = true <-> &a1 = &a2 := Discernible.reflection &a1 &a2.
    divide et impera.
    + intro t.
      leibniz (modus aequans &h, &t) in |- *.
      quod idem est.
    + intro t.
      ipso (modus aequans &h, (ok.injectivity &t)).
  - divide et impera; intro t; ex &t quodlibet.
  - divide et impera; intro t; ex &t quodlibet.
  - let proof h : error_tester &e1 &e2 = true <-> &e1 = &e2 := Discernible.reflection &e1 &e2.
    divide et impera.
    + intro t.
      leibniz (modus aequans &h, &t) in |- *.
      quod idem est.
    + intro t.
      ipso (modus aequans &h, (error.injectivity &t)).
Qed.

End test. (* test *)

(* A result tells its values apart when its values and its errors do. The
 * instance names the pair of testers, so that resolution finds each tester
 * by its own instance.
 *)
Instance discernible
  : forall {A : Type} {E : Type} {ok_tester : A -> A -> Bool} {error_tester : E -> E -> Bool},
      Discernible ok_tester -> Discernible error_tester ->
      Discernible (test (ok_tester, error_tester)%prod) :=
  fun (A : Type) (E : Type) (ok_tester : A -> A -> Bool) (error_tester : E -> E -> Bool)
    (DA : Discernible ok_tester) (DE : Discernible error_tester) .
    ({| Discernible.reflection := test.reflection (ok_tester, error_tester)%prod DA DE |}).

End Result. (* Result *)

Abbreviation Result := Result.T.

Existing Instance Result.discernible.

Instance Result_functor
  : forall (E : Type), Functor (fun (A : Type) . Result A E) :=
  fun (E : Type) .
    ({| Functor.map         := fun (A : Type) (B : Type) . @Result.map A B E
      ; Functor.identity    := fun (A : Type) . @Result.mapping.identity A E
      ; Functor.composition :=
          fun (A : Type) (B : Type) (C : Type) . @Result.mapping.composition A B C E |}).

Instance Result_monad
  : forall (E : Type), Monad (fun (A : Type) . Result A E) :=
  fun (E : Type) .
    ({| Monad.unit          := fun (A : Type) (a : A) . @Result.Ok A E a
      ; Monad.bind          := fun (A : Type) (B : Type) . @Result.bind A B E
      ; Monad.identity      :=
          fun (A : Type) (B : Type) (a : A) (f : A -> Result B E) (r : Result A E) .
            conjoin (Result.binding.left.identity a f), (Result.binding.right.identity r)
      ; Monad.associativity :=
          fun (A : Type) (B : Type) (C : Type) . @Result.binding.associativity A B C E |}).
