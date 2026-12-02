(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Coding.Machine.Byte.
From JW Require Import Coding.Machine.Endian.
From JW Require Import Core.All.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Collection.List.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Typeclass.Comparable.

(* What a word of any width provides: its operations, its conversions to
 * and from bytes, and facts about them. Each [Parameter] is a field that
 * every width defines or proves, not an axiom. The operations are
 * [Inline]: a width that includes [Laws] gets laws stated with its own
 * operations, such as [Word.W32.and].
 *
 * Most facts tie an operation to the bytes: laid out as bytes, [and x y] is
 * [Byte.and] taken byte by byte, and so on. A width proves each of these by
 * computation alone, and [Laws] turns them and the laws of [Byte] into the
 * laws of the width.
 *)
Module Type Width.

Parameter Inline T : Type.

(* The number of bits, after which a rotation comes back. *)
Parameter Inline bits : Nat0.

Parameter Inline Zero : T.
Parameter Inline flip : T -> T.
Parameter Inline and : T -> T -> T.
Parameter Inline or : T -> T -> T.
Parameter Inline xor : T -> T -> T.

Module rotate. (* rotate *)

Parameter Inline left : T -> Nat0 -> T.
Parameter Inline right : T -> Nat0 -> T.

End rotate. (* rotate *)

Module shift. (* shift *)

Parameter Inline left : T -> Nat0 -> T.
Parameter Inline right : T -> Nat0 -> T.

End shift. (* shift *)

Module convert. (* convert *)

Module into. (* convert.into *)

Parameter Inline bytes : Endian -> T -> List Byte.

End into. (* convert.into *)

Module from. (* convert.from *)

Parameter Inline bytes : Endian -> List Byte -> Option T.

End from. (* convert.from *)

End convert. (* convert *)

Parameter Inline equal_to : T -> T -> Bool.

Module conversion. (* conversion *)

Module bytes. (* conversion.bytes *)

Parameter section
  : forall (e : Endian) (x : T), convert.from.bytes e (convert.into.bytes e x) = Some x.

End bytes. (* conversion.bytes *)

(* [Zero] is a zero byte in every place of a word, so it has as many as
 * [x], whichever word [x] is.
 *)
Parameter zero
  : forall (e : Endian) (x : T),
      convert.into.bytes e Zero = List.map (fun (b : Byte) . Byte.Zero) (convert.into.bytes e x).

Parameter flipping
  : forall (e : Endian) (x : T),
      convert.into.bytes e (flip x) = List.map Byte.flip (convert.into.bytes e x).

Parameter conjunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (and x y)
      = List.zip_with Byte.and (convert.into.bytes e x) (convert.into.bytes e y).

Parameter disjunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (or x y)
      = List.zip_with Byte.or (convert.into.bytes e x) (convert.into.bytes e y).

Parameter sejunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (xor x y)
      = List.zip_with Byte.xor (convert.into.bytes e x) (convert.into.bytes e y).

Parameter equality
  : forall (x : T) (y : T),
      equal_to x y
      = List.equal_to Byte.equal_to
          (convert.into.bytes Endian.Big x) (convert.into.bytes Endian.Big y).

End conversion. (* conversion *)

Module rotation. (* rotation *)

Module left. (* rotation.left *)

Parameter period : forall (x : T), rotate.left x bits = x.

Parameter inverse : forall (x : T) (k : Nat0), rotate.right (rotate.left x k) k = x.

End left. (* rotation.left *)

Module right. (* rotation.right *)

Parameter period : forall (x : T), rotate.right x bits = x.

Parameter inverse : forall (x : T) (k : Nat0), rotate.left (rotate.right x k) k = x.

End right. (* rotation.right *)

End rotation. (* rotation *)

End Width.

(* The laws of the bitwise operations, for every width. Each goes to the
 * bytes, where it is the law of [Byte] in every place, and comes back by
 * [conversion.bytes.injectivity].
 *)
Module Laws (W : Width).

(* [only parsing] keeps goals printing the operations by name; the scope is
 * bound to [W.T] here only, so an included law leaves the width's own scope
 * alone.
 *)
Local Notation "~. x" := (W.flip x) (only parsing)
  : jw_word_scope.
Local Notation "x &. y" := (W.and x y) (only parsing)
  : jw_word_scope.
Local Notation "x |. y" := (W.or x y) (only parsing)
  : jw_word_scope.
Local Notation "x ^. y" := (W.xor x y) (only parsing)
  : jw_word_scope.
#[local] Bind Scope jw_word_scope with W.T.
Local Open Scope jw_word_scope.

Module conversion. (* conversion *)

Module bytes. (* conversion.bytes *)

(* Laid out as bytes in either order and read back in the same order, a
 * word comes back unchanged.
 *)
(* conversion.bytes.section *)
Theorem section
  : forall (e : Endian) (x : W.T), W.convert.from.bytes e (W.convert.into.bytes e x) = Some x.
Proof.
  intros e x.
  ipso (W.conversion.bytes.section &e &x).
Qed.

(* Two words laid out alike are one word. *)
(* conversion.bytes.injectivity *)
Theorem injectivity
  : forall (e : Endian) (x : W.T) (y : W.T),
      W.convert.into.bytes e x = W.convert.into.bytes e y -> x = y.
Proof.
  intros e x y h.
  let proof sx := W.conversion.bytes.section &e &x.
  let proof sy := W.conversion.bytes.section &e &y.
  leibniz &h in &sx.
  leibniz &sy in &sx.
  ipso (symm (Option.some.injectivity &sx)).
Qed.

End bytes. (* conversion.bytes *)

(* conversion.zero *)
Theorem zero
  : forall (e : Endian) (x : W.T),
      W.convert.into.bytes e W.Zero
      = List.map (fun (b : Byte) . Byte.Zero) (W.convert.into.bytes e x).
Proof.
  intros e x.
  ipso (W.conversion.zero &e &x).
Qed.

(* conversion.flipping *)
Theorem flipping
  : forall (e : Endian) (x : W.T),
      W.convert.into.bytes e (~. x) = List.map Byte.flip (W.convert.into.bytes e x).
Proof.
  intros e x.
  ipso (W.conversion.flipping &e &x).
Qed.

(* conversion.conjunction *)
Theorem conjunction
  : forall (e : Endian) (x : W.T) (y : W.T),
      W.convert.into.bytes e (x &. y)
      = List.zip_with Byte.and (W.convert.into.bytes e x) (W.convert.into.bytes e y).
Proof.
  intros e x y.
  ipso (W.conversion.conjunction &e &x &y).
Qed.

(* conversion.disjunction *)
Theorem disjunction
  : forall (e : Endian) (x : W.T) (y : W.T),
      W.convert.into.bytes e (x |. y)
      = List.zip_with Byte.or (W.convert.into.bytes e x) (W.convert.into.bytes e y).
Proof.
  intros e x y.
  ipso (W.conversion.disjunction &e &x &y).
Qed.

(* conversion.sejunction *)
Theorem sejunction
  : forall (e : Endian) (x : W.T) (y : W.T),
      W.convert.into.bytes e (x ^. y)
      = List.zip_with Byte.xor (W.convert.into.bytes e x) (W.convert.into.bytes e y).
Proof.
  intros e x y.
  ipso (W.conversion.sejunction &e &x &y).
Qed.

(* conversion.equality *)
Theorem equality
  : forall (x : W.T) (y : W.T),
      W.equal_to x y
      = List.equal_to Byte.equal_to
          (W.convert.into.bytes Endian.Big x) (W.convert.into.bytes Endian.Big y).
Proof.
  intros x y.
  ipso (W.conversion.equality &x &y).
Qed.

End conversion. (* conversion *)

Module flipping. (* flipping *)

(* flipping.involution *)
Theorem involution : forall (x : W.T), ~. ~. x = x.
Proof.
  intros x.
  lemma bytes
    : W.convert.into.bytes Endian.Big (~. ~. &x) = W.convert.into.bytes Endian.Big &x.
  {
    leibniz
      (W.conversion.flipping Endian.Big (W.flip &x)),
      (W.conversion.flipping Endian.Big &x)
      in |- *.
    ipso
      (List.mapping.involution Byte.flip Byte.flipping.involution
        (W.convert.into.bytes Endian.Big &x)).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End flipping. (* flipping *)

Module conjunction. (* conjunction *)

(* conjunction.associativity *)
Theorem associativity
  : forall (x : W.T) (y : W.T) (z : W.T),
      (x &. y) &. z = x &. (y &. z).
Proof.
  intros x y z.
  lemma bytes
    : W.convert.into.bytes Endian.Big ((&x &. &y) &. &z)
      = W.convert.into.bytes Endian.Big (&x &. (&y &. &z)).
  {
    leibniz
      (W.conversion.conjunction Endian.Big (W.and &x &y) &z),
      (W.conversion.conjunction Endian.Big &x &y),
      (W.conversion.conjunction Endian.Big &x (W.and &y &z)),
      (W.conversion.conjunction Endian.Big &y &z)
      in |- *.
    ipso (List.zipping.associativity Byte.and Byte.conjunction.associativity _ _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* conjunction.commutativity *)
Theorem commutativity
  : forall (x : W.T) (y : W.T), x &. y = y &. x.
Proof.
  intros x y.
  lemma bytes
    : W.convert.into.bytes Endian.Big (&x &. &y) = W.convert.into.bytes Endian.Big (&y &. &x).
  {
    leibniz
      (W.conversion.conjunction Endian.Big &x &y),
      (W.conversion.conjunction Endian.Big &y &x)
      in |- *.
    ipso (List.zipping.commutativity Byte.and Byte.conjunction.commutativity _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* conjunction.identity *)
Theorem identity
  : forall (x : W.T), (~. W.Zero &. x = x) /\ (x &. ~. W.Zero = x).
Proof.
  intros x.
  lemma on_left : forall (a : Byte), Byte.and (Byte.flip Byte.Zero) a = a.
  {
    intros a.
    match (Byte.conjunction.identity &a) with | l r end.
    ipso &l.
  }
  lemma on_right : forall (a : Byte), Byte.and a (Byte.flip Byte.Zero) = a.
  {
    intros a.
    match (Byte.conjunction.identity &a) with | l r end.
    ipso &r.
  }
  divide et impera.
  - lemma bytes
      : W.convert.into.bytes Endian.Big (~. W.Zero &. &x) = W.convert.into.bytes Endian.Big &x.
    {
      leibniz
        (W.conversion.conjunction Endian.Big (W.flip W.Zero) &x),
        (W.conversion.flipping Endian.Big W.Zero),
        (W.conversion.zero Endian.Big &x),
        (List.mapping.composition
          (fun (b : Byte) . Byte.Zero) Byte.flip (W.convert.into.bytes Endian.Big &x))
        in |- *.
      ipso
        (List.zipping.left.identity Byte.and (fun (b : Byte) . Byte.flip Byte.Zero) &on_left
          (W.convert.into.bytes Endian.Big &x)).
    }
    ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
  - lemma bytes
      : W.convert.into.bytes Endian.Big (&x &. ~. W.Zero) = W.convert.into.bytes Endian.Big &x.
    {
      leibniz
        (W.conversion.conjunction Endian.Big &x (W.flip W.Zero)),
        (W.conversion.flipping Endian.Big W.Zero),
        (W.conversion.zero Endian.Big &x),
        (List.mapping.composition
          (fun (b : Byte) . Byte.Zero) Byte.flip (W.convert.into.bytes Endian.Big &x))
        in |- *.
      ipso
        (List.zipping.right.identity Byte.and (fun (b : Byte) . Byte.flip Byte.Zero) &on_right
          (W.convert.into.bytes Endian.Big &x)).
    }
    ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

Module left. (* conjunction.left *)

Module distributivity. (* conjunction.left.distributivity *)

Module over. (* conjunction.left.distributivity.over *)

(* conjunction.left.distributivity.over.sejunction *)
Theorem sejunction
  : forall (x : W.T) (y : W.T) (z : W.T),
      x &. (y ^. z) = (x &. y) ^. (x &. z).
Proof.
  intros x y z.
  lemma bytes
    : W.convert.into.bytes Endian.Big (&x &. (&y ^. &z))
      = W.convert.into.bytes Endian.Big ((&x &. &y) ^. (&x &. &z)).
  {
    leibniz
      (W.conversion.conjunction Endian.Big &x (W.xor &y &z)),
      (W.conversion.sejunction Endian.Big &y &z),
      (W.conversion.sejunction Endian.Big (W.and &x &y) (W.and &x &z)),
      (W.conversion.conjunction Endian.Big &x &y),
      (W.conversion.conjunction Endian.Big &x &z)
      in |- *.
    ipso
      (List.zipping.left.distributivity Byte.and Byte.xor
        Byte.conjunction.left.distributivity.over.sejunction _ _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End over. (* conjunction.left.distributivity.over *)

End distributivity. (* conjunction.left.distributivity *)

End left. (* conjunction.left *)

Module right. (* conjunction.right *)

Module distributivity. (* conjunction.right.distributivity *)

Module over. (* conjunction.right.distributivity.over *)

(* conjunction.right.distributivity.over.sejunction *)
Theorem sejunction
  : forall (x : W.T) (y : W.T) (z : W.T),
      (y ^. z) &. x = (y &. x) ^. (z &. x).
Proof.
  intros x y z.
  lemma bytes
    : W.convert.into.bytes Endian.Big ((&y ^. &z) &. &x)
      = W.convert.into.bytes Endian.Big ((&y &. &x) ^. (&z &. &x)).
  {
    leibniz
      (W.conversion.conjunction Endian.Big (W.xor &y &z) &x),
      (W.conversion.sejunction Endian.Big &y &z),
      (W.conversion.sejunction Endian.Big (W.and &y &x) (W.and &z &x)),
      (W.conversion.conjunction Endian.Big &y &x),
      (W.conversion.conjunction Endian.Big &z &x)
      in |- *.
    ipso
      (List.zipping.right.distributivity Byte.and Byte.xor
        Byte.conjunction.right.distributivity.over.sejunction _ _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End over. (* conjunction.right.distributivity.over *)

End distributivity. (* conjunction.right.distributivity *)

End right. (* conjunction.right *)

Module distributivity. (* conjunction.distributivity *)

Module over. (* conjunction.distributivity.over *)

(* conjunction.distributivity.over.sejunction *)
Theorem sejunction
  : forall (x : W.T) (y : W.T) (z : W.T),
      (x &. (y ^. z) = (x &. y) ^. (x &. z))
    /\ ((y ^. z) &. x = (y &. x) ^. (z &. x)).
Proof.
  intros x y z.
  divide et impera.
  - ipso (conjunction.left.distributivity.over.sejunction  &x &y &z).
  - ipso (conjunction.right.distributivity.over.sejunction &x &y &z).
Qed.

End over. (* conjunction.distributivity.over *)

End distributivity. (* conjunction.distributivity *)

End conjunction. (* conjunction *)

Module disjunction. (* disjunction *)

(* disjunction.associativity *)
Theorem associativity
  : forall (x : W.T) (y : W.T) (z : W.T),
      (x |. y) |. z = x |. (y |. z).
Proof.
  intros x y z.
  lemma bytes
    : W.convert.into.bytes Endian.Big ((&x |. &y) |. &z)
      = W.convert.into.bytes Endian.Big (&x |. (&y |. &z)).
  {
    leibniz
      (W.conversion.disjunction Endian.Big (W.or &x &y) &z),
      (W.conversion.disjunction Endian.Big &x &y),
      (W.conversion.disjunction Endian.Big &x (W.or &y &z)),
      (W.conversion.disjunction Endian.Big &y &z)
      in |- *.
    ipso (List.zipping.associativity Byte.or Byte.disjunction.associativity _ _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* disjunction.commutativity *)
Theorem commutativity
  : forall (x : W.T) (y : W.T), x |. y = y |. x.
Proof.
  intros x y.
  lemma bytes
    : W.convert.into.bytes Endian.Big (&x |. &y) = W.convert.into.bytes Endian.Big (&y |. &x).
  {
    leibniz
      (W.conversion.disjunction Endian.Big &x &y),
      (W.conversion.disjunction Endian.Big &y &x)
      in |- *.
    ipso (List.zipping.commutativity Byte.or Byte.disjunction.commutativity _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* disjunction.identity *)
Theorem identity
  : forall (x : W.T), (W.Zero |. x = x) /\ (x |. W.Zero = x).
Proof.
  intros x.
  lemma on_left : forall (a : Byte), Byte.or Byte.Zero a = a.
  {
    intros a.
    match (Byte.disjunction.identity &a) with | l r end.
    ipso &l.
  }
  lemma on_right : forall (a : Byte), Byte.or a Byte.Zero = a.
  {
    intros a.
    match (Byte.disjunction.identity &a) with | l r end.
    ipso &r.
  }
  divide et impera.
  - lemma bytes
      : W.convert.into.bytes Endian.Big (W.Zero |. &x) = W.convert.into.bytes Endian.Big &x.
    {
      leibniz
        (W.conversion.disjunction Endian.Big W.Zero &x),
        (W.conversion.zero Endian.Big &x)
        in |- *.
      ipso
        (List.zipping.left.identity Byte.or (fun (b : Byte) . Byte.Zero) &on_left
          (W.convert.into.bytes Endian.Big &x)).
    }
    ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
  - lemma bytes
      : W.convert.into.bytes Endian.Big (&x |. W.Zero) = W.convert.into.bytes Endian.Big &x.
    {
      leibniz
        (W.conversion.disjunction Endian.Big &x W.Zero),
        (W.conversion.zero Endian.Big &x)
        in |- *.
      ipso
        (List.zipping.right.identity Byte.or (fun (b : Byte) . Byte.Zero) &on_right
          (W.convert.into.bytes Endian.Big &x)).
    }
    ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End disjunction. (* disjunction *)

Module sejunction. (* sejunction *)

(* sejunction.associativity *)
Theorem associativity
  : forall (x : W.T) (y : W.T) (z : W.T),
      (x ^. y) ^. z = x ^. (y ^. z).
Proof.
  intros x y z.
  lemma bytes
    : W.convert.into.bytes Endian.Big ((&x ^. &y) ^. &z)
      = W.convert.into.bytes Endian.Big (&x ^. (&y ^. &z)).
  {
    leibniz
      (W.conversion.sejunction Endian.Big (W.xor &x &y) &z),
      (W.conversion.sejunction Endian.Big &x &y),
      (W.conversion.sejunction Endian.Big &x (W.xor &y &z)),
      (W.conversion.sejunction Endian.Big &y &z)
      in |- *.
    ipso (List.zipping.associativity Byte.xor Byte.sejunction.associativity _ _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* sejunction.commutativity *)
Theorem commutativity
  : forall (x : W.T) (y : W.T), x ^. y = y ^. x.
Proof.
  intros x y.
  lemma bytes
    : W.convert.into.bytes Endian.Big (&x ^. &y) = W.convert.into.bytes Endian.Big (&y ^. &x).
  {
    leibniz
      (W.conversion.sejunction Endian.Big &x &y),
      (W.conversion.sejunction Endian.Big &y &x)
      in |- *.
    ipso (List.zipping.commutativity Byte.xor Byte.sejunction.commutativity _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* sejunction.identity *)
Theorem identity
  : forall (x : W.T), (W.Zero ^. x = x) /\ (x ^. W.Zero = x).
Proof.
  intros x.
  lemma on_left : forall (a : Byte), Byte.xor Byte.Zero a = a.
  {
    intros a.
    match (Byte.sejunction.identity &a) with | l r end.
    ipso &l.
  }
  lemma on_right : forall (a : Byte), Byte.xor a Byte.Zero = a.
  {
    intros a.
    match (Byte.sejunction.identity &a) with | l r end.
    ipso &r.
  }
  divide et impera.
  - lemma bytes
      : W.convert.into.bytes Endian.Big (W.Zero ^. &x) = W.convert.into.bytes Endian.Big &x.
    {
      leibniz
        (W.conversion.sejunction Endian.Big W.Zero &x),
        (W.conversion.zero Endian.Big &x)
        in |- *.
      ipso
        (List.zipping.left.identity Byte.xor (fun (b : Byte) . Byte.Zero) &on_left
          (W.convert.into.bytes Endian.Big &x)).
    }
    ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
  - lemma bytes
      : W.convert.into.bytes Endian.Big (&x ^. W.Zero) = W.convert.into.bytes Endian.Big &x.
    {
      leibniz
        (W.conversion.sejunction Endian.Big &x W.Zero),
        (W.conversion.zero Endian.Big &x)
        in |- *.
      ipso
        (List.zipping.right.identity Byte.xor (fun (b : Byte) . Byte.Zero) &on_right
          (W.convert.into.bytes Endian.Big &x)).
    }
    ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* sejunction.irreflexivity *)
Theorem irreflexivity : forall (x : W.T), x ^. x = W.Zero.
Proof.
  intros x.
  lemma bytes
    : W.convert.into.bytes Endian.Big (&x ^. &x) = W.convert.into.bytes Endian.Big W.Zero.
  {
    leibniz
      (W.conversion.sejunction Endian.Big &x &x),
      (W.conversion.zero Endian.Big &x)
      in |- *.
    ipso
      (List.zipping.diagonal Byte.xor (fun (b : Byte) . Byte.Zero)
        Byte.sejunction.irreflexivity (W.convert.into.bytes Endian.Big &x)).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End sejunction. (* sejunction *)

Module equality. (* equality *)

(* equality.reflection *)
Theorem reflection
  : forall (x : W.T) (y : W.T), W.equal_to x y = true <-> x = y.
Proof.
  intros x y.
  leibniz (W.conversion.equality &x &y) in |- *.
  divide et impera.
  - intro e.
    let proof bytes
      : List.equal_to Byte.equal_to
          (W.convert.into.bytes Endian.Big &x) (W.convert.into.bytes Endian.Big &y) = true
        <-> W.convert.into.bytes Endian.Big &x = W.convert.into.bytes Endian.Big &y
      := List.equality.reflection
           (W.convert.into.bytes Endian.Big &x) (W.convert.into.bytes Endian.Big &y).
    ipso (conversion.bytes.injectivity Endian.Big _ _ (modus aequans &bytes, &e)).
  - intro e.
    leibniz <- &e in |- *.
    let proof bytes
      : List.equal_to Byte.equal_to
          (W.convert.into.bytes Endian.Big &x) (W.convert.into.bytes Endian.Big &x) = true
        <-> W.convert.into.bytes Endian.Big &x = W.convert.into.bytes Endian.Big &x
      := List.equality.reflection
           (W.convert.into.bytes Endian.Big &x) (W.convert.into.bytes Endian.Big &x).
    ipso (modus aequans &bytes, (Identity.reflexivity (W.convert.into.bytes Endian.Big &x))).
Qed.

End equality. (* equality *)

End Laws.
