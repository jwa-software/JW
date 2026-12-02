(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Export Types.Literal.DEC.
From JW Require Export Types.Literal.HEX.
From JW Require Import Core.All.
From JW Require Import Tactics.Modus.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Typeclass.Comparable.

(* The plugin behind [Number Notation] and [String Notation]: a file declaring
 * either command requires this one, which loads the plugin and so makes the
 * command exist.
 *)
Declare ML Module "rocq-runtime.plugins.number_string_notation".

Local Unset Elimination Schemes.

(* A number literal in either base. [Literal.Unsigned], [Literal.Signed] and
 * [Literal.Fractional] each hold a literal of [Literal.DEC] or of
 * [Literal.HEX], tagged [DEC] or [HEX]. The plugin behind [Number Notation]
 * reads a literal into one of them and hands it to the parsing function a
 * notation names.
 *)
Module Literal. (* Literal *)

Module Unsigned. (* Literal.Unsigned *)

Inductive T : Type :=
  | DEC     : Literal.DEC.Unsigned -> T
  | HEX : Literal.HEX.Unsigned -> T.

Abbreviation Unsigned := T.

(* The same base and the same digits. *)
(* [Unsigned -> Unsigned -> Bool] *)
Definition equal_to := fun (u1 : Unsigned) (u2 : Unsigned) .
  match u1, u2 with
  | Unsigned.DEC d1,     Unsigned.DEC d2     => Literal.DEC.Unsigned.equal_to d1 d2
  | Unsigned.HEX h1, Unsigned.HEX h2 => Literal.HEX.Unsigned.equal_to h1 h2
  | _,                       _                       => false
  end.

Module equality. (* equality *)

(* equality.reflection *)
Theorem reflection
  : forall (u1 : Unsigned) (u2 : Unsigned), equal_to u1 u2 = true <-> u1 = u2.
Proof.
  intros u1 u2.
  divide et impera.
  - intro e.
    match &u1 with | d1 | h1 end; match &u2 with | d2 | h2 end; simpl in &e.
    + leibniz (modus aequans (Literal.DEC.Unsigned.equality.reflection &d1 &d2), &e) in |- *.
      quod idem est.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + leibniz (modus aequans (Literal.HEX.Unsigned.equality.reflection &h1 &h2), &e) in |- *.
      quod idem est.
  - intro e.
    leibniz <- &e in |- *.
    rm &e.
    match &u1 with | d1 | h1 end; simpl in |- *.
    + ipso
        (modus aequans (Literal.DEC.Unsigned.equality.reflection &d1 &d1), (Identity.reflexivity &d1)).
    + ipso
        (modus aequans (Literal.HEX.Unsigned.equality.reflection &h1 &h1),
          (Identity.reflexivity &h1)).
Qed.

End equality. (* equality *)

Instance Unsigned_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End Unsigned. (* Literal.Unsigned *)

Abbreviation Unsigned := Unsigned.T.

Module Signed. (* Literal.Signed *)

Inductive T : Type :=
  | DEC     : Literal.DEC.Signed -> T
  | HEX : Literal.HEX.Signed -> T.

Abbreviation Signed := T.

(* The same base and the same signed digits. *)
(* [Signed -> Signed -> Bool] *)
Definition equal_to := fun (s1 : Signed) (s2 : Signed) .
  match s1, s2 with
  | Signed.DEC d1,     Signed.DEC d2     => Literal.DEC.Signed.equal_to d1 d2
  | Signed.HEX h1, Signed.HEX h2 => Literal.HEX.Signed.equal_to h1 h2
  | _,                     _                     => false
  end.

Module equality. (* equality *)

(* equality.reflection *)
Theorem reflection
  : forall (s1 : Signed) (s2 : Signed), equal_to s1 s2 = true <-> s1 = s2.
Proof.
  intros s1 s2.
  divide et impera.
  - intro e.
    match &s1 with | d1 | h1 end; match &s2 with | d2 | h2 end; simpl in &e.
    + leibniz (modus aequans (Literal.DEC.Signed.equality.reflection &d1 &d2), &e) in |- *.
      quod idem est.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + leibniz (modus aequans (Literal.HEX.Signed.equality.reflection &h1 &h2), &e) in |- *.
      quod idem est.
  - intro e.
    leibniz <- &e in |- *.
    rm &e.
    match &s1 with | d1 | h1 end; simpl in |- *.
    + ipso
        (modus aequans (Literal.DEC.Signed.equality.reflection &d1 &d1), (Identity.reflexivity &d1)).
    + ipso
        (modus aequans (Literal.HEX.Signed.equality.reflection &h1 &h1),
          (Identity.reflexivity &h1)).
Qed.

End equality. (* equality *)

Instance Signed_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End Signed. (* Literal.Signed *)

Abbreviation Signed := Signed.T.

Module Fractional. (* Literal.Fractional *)

Inductive T : Type :=
  | DEC     : Literal.DEC.Fractional -> T
  | HEX : Literal.HEX.Fractional -> T.

Abbreviation Fractional := T.

(* The same base and the same fractional parts. *)
(* [Fractional -> Fractional -> Bool] *)
Definition equal_to := fun (f1 : Fractional) (f2 : Fractional) .
  match f1, f2 with
  | Fractional.DEC d1,     Fractional.DEC d2     => Literal.DEC.Fractional.equal_to d1 d2
  | Fractional.HEX h1, Fractional.HEX h2 => Literal.HEX.Fractional.equal_to h1 h2
  | _,                         _                         => false
  end.

Module equality. (* equality *)

(* equality.reflection *)
Theorem reflection
  : forall (f1 : Fractional) (f2 : Fractional), equal_to f1 f2 = true <-> f1 = f2.
Proof.
  intros f1 f2.
  divide et impera.
  - intro e.
    match &f1 with | d1 | h1 end; match &f2 with | d2 | h2 end; simpl in &e.
    + leibniz (modus aequans (Literal.DEC.Fractional.equality.reflection &d1 &d2), &e) in |- *.
      quod idem est.
    + ex &e quodlibet.
    + ex &e quodlibet.
    + leibniz (modus aequans (Literal.HEX.Fractional.equality.reflection &h1 &h2), &e) in |- *.
      quod idem est.
  - intro e.
    leibniz <- &e in |- *.
    rm &e.
    match &f1 with | d1 | h1 end; simpl in |- *.
    + ipso
        (modus aequans (Literal.DEC.Fractional.equality.reflection &d1 &d1),
          (Identity.reflexivity &d1)).
    + ipso
        (modus aequans (Literal.HEX.Fractional.equality.reflection &h1 &h1),
          (Identity.reflexivity &h1)).
Qed.

End equality. (* equality *)

Instance Fractional_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End Fractional. (* Literal.Fractional *)

Abbreviation Fractional := Fractional.T.

End Literal. (* Literal *)

Existing Instance Literal.Unsigned.Unsigned_comparable.
Existing Instance Literal.Signed.Signed_comparable.
Existing Instance Literal.Fractional.Fractional_comparable.

Register Literal.Unsigned.T               as num.num_uint.type.
Register Literal.Signed.T                 as num.num_int.type.
Register Literal.Fractional.T             as num.number.type.
