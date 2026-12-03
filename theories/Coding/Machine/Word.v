(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Coding.Machine.Byte.
From JW Require Import Coding.Machine.Endian.
From JW Require Import Core.All.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Collection.List.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Typeclass.Comparable.

(* What a word of any width provides: its operations, its conversions to and
 * from bytes, and facts about them. Each [Parameter] is a field that every
 * width fills, not an axiom; they are [Inline], so the laws a width includes
 * are stated with its own operations, such as [Word.W32.and].
 *
 * Most facts say what an operation does to the bytes: [and x y] is [Byte.and]
 * byte by byte, and so on. A width proves them by computation, and [Laws]
 * turns them into the laws of the width.
 *)
Module Type Width.

Parameter Inline T : Type.

(* The number of bits, after which a rotation comes back. *)
Parameter Inline bits : Nat0.Fast.

Parameter Inline Zero : T.
Parameter Inline flip : T -> T.
Parameter Inline and : T -> T -> T.
Parameter Inline or : T -> T -> T.
Parameter Inline xor : T -> T -> T.

Module rotate. (* Width.rotate *)

Parameter Inline left : T -> Nat0.Fast -> T.
Parameter Inline right : T -> Nat0.Fast -> T.

End rotate. (* Width.rotate *)

Module shift. (* Width.shift *)

Parameter Inline left : T -> Nat0.Fast -> T.
Parameter Inline right : T -> Nat0.Fast -> T.

End shift. (* Width.shift *)

Module convert. (* Width.convert *)

Module into. (* Width.convert.into *)

Parameter Inline bytes : Endian -> T -> List Byte.

End into. (* Width.convert.into *)

Module from. (* Width.convert.from *)

Parameter Inline bytes : Endian -> List Byte -> Option T.

End from. (* Width.convert.from *)

End convert. (* Width.convert *)

Parameter Inline equal_to : T -> T -> Bool.

Module conversion. (* Width.conversion *)

Module bytes. (* Width.conversion.bytes *)

Parameter section
  : forall (e : Endian) (x : T), convert.from.bytes e (convert.into.bytes e x) = Some x.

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
      = List.zip.with' Byte.and (convert.into.bytes e x) (convert.into.bytes e y).

Parameter disjunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (or x y)
      = List.zip.with' Byte.or (convert.into.bytes e x) (convert.into.bytes e y).

Parameter sejunction
  : forall (e : Endian) (x : T) (y : T),
      convert.into.bytes e (xor x y)
      = List.zip.with' Byte.xor (convert.into.bytes e x) (convert.into.bytes e y).

Parameter equality
  : forall (x : T) (y : T),
      equal_to x y
      = List.equal_to Byte.equal_to
          (convert.into.bytes Endian.Big x) (convert.into.bytes Endian.Big y).

End bytes. (* Width.conversion.bytes *)

End conversion. (* Width.conversion *)

Module rotation. (* Width.rotation *)

Module left. (* Width.rotation.left *)

Parameter period : forall (x : T), rotate.left x bits = x.

Parameter inverse : forall (x : T) (k : Nat0.Fast), rotate.right (rotate.left x k) k = x.

End left. (* Width.rotation.left *)

Module right. (* Width.rotation.right *)

Parameter period : forall (x : T), rotate.right x bits = x.

Parameter inverse : forall (x : T) (k : Nat0.Fast), rotate.left (rotate.right x k) k = x.

End right. (* Width.rotation.right *)

End rotation. (* Width.rotation *)

End Width.

(* The laws of the bitwise operations, for every width, each proved from the
 * law of [Byte] in every byte.
 *)
Module Laws (W : Width).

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

Module conversion. (* Laws.conversion *)

Module bytes. (* Laws.conversion.bytes *)

(* Laid out as bytes in either order and read back in the same order, a
 * word comes back unchanged.
 *)
(* Laws.conversion.bytes.section *)
Theorem section
  : forall (e : Endian) (x : W.T), W.convert.from.bytes e (W.convert.into.bytes e x) = Some x.
Proof.
  intros e x.
  ipso (W.conversion.bytes.section &e &x).
Qed.

(* Two words laid out alike are one word. *)
(* Laws.conversion.bytes.injectivity *)
Theorem injectivity
  : forall (e : Endian) (x : W.T) (y : W.T),
      W.convert.into.bytes e x = W.convert.into.bytes e y -> x = y.
Proof.
  intros e x y h.
  let proof sx := W.conversion.bytes.section &e &x.
  let proof sy := W.conversion.bytes.section &e &y.
  leibniz &h in &sx.
  leibniz &sy in &sx.
  ipso (Option.some.injectivity &sx).
Qed.

(* Laws.conversion.bytes.zero *)
Theorem zero
  : forall (e : Endian) (x : W.T),
      W.convert.into.bytes e W.Zero
      = List.map (fun (b : Byte) . Byte.Zero) (W.convert.into.bytes e x).
Proof.
  intros e x.
  ipso (W.conversion.bytes.zero &e &x).
Qed.

(* Laws.conversion.bytes.flipping *)
Theorem flipping
  : forall (e : Endian) (x : W.T),
      W.convert.into.bytes e (~. x) = List.map Byte.flip (W.convert.into.bytes e x).
Proof.
  intros e x.
  ipso (W.conversion.bytes.flipping &e &x).
Qed.

(* Laws.conversion.bytes.conjunction *)
Theorem conjunction
  : forall (e : Endian) (x : W.T) (y : W.T),
      W.convert.into.bytes e (x &. y)
      = List.zip.with' Byte.and (W.convert.into.bytes e x) (W.convert.into.bytes e y).
Proof.
  intros e x y.
  ipso (W.conversion.bytes.conjunction &e &x &y).
Qed.

(* Laws.conversion.bytes.disjunction *)
Theorem disjunction
  : forall (e : Endian) (x : W.T) (y : W.T),
      W.convert.into.bytes e (x |. y)
      = List.zip.with' Byte.or (W.convert.into.bytes e x) (W.convert.into.bytes e y).
Proof.
  intros e x y.
  ipso (W.conversion.bytes.disjunction &e &x &y).
Qed.

(* Laws.conversion.bytes.sejunction *)
Theorem sejunction
  : forall (e : Endian) (x : W.T) (y : W.T),
      W.convert.into.bytes e (x ^. y)
      = List.zip.with' Byte.xor (W.convert.into.bytes e x) (W.convert.into.bytes e y).
Proof.
  intros e x y.
  ipso (W.conversion.bytes.sejunction &e &x &y).
Qed.

(* Laws.conversion.bytes.equality *)
Theorem equality
  : forall (x : W.T) (y : W.T),
      W.equal_to x y
      = List.equal_to Byte.equal_to
          (W.convert.into.bytes Endian.Big x) (W.convert.into.bytes Endian.Big y).
Proof.
  intros x y.
  ipso (W.conversion.bytes.equality &x &y).
Qed.

End bytes. (* Laws.conversion.bytes *)

End conversion. (* Laws.conversion *)

Module flipping. (* Laws.flipping *)

(* Laws.flipping.involution *)
Theorem involution : forall (x : W.T), ~. ~. x = x.
Proof.
  intros x.
  lemma bytes
    : W.convert.into.bytes Endian.Big (~. ~. &x) = W.convert.into.bytes Endian.Big &x.
  {
    leibniz
      (W.conversion.bytes.flipping Endian.Big (W.flip &x)),
      (W.conversion.bytes.flipping Endian.Big &x)
      in |- *.
    ipso
      (List.mapping.involution Byte.flip Byte.flipping.involution
        (W.convert.into.bytes Endian.Big &x)).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End flipping. (* Laws.flipping *)

Module conjunction. (* Laws.conjunction *)

(* Laws.conjunction.associativity *)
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
      (W.conversion.bytes.conjunction Endian.Big (W.and &x &y) &z),
      (W.conversion.bytes.conjunction Endian.Big &x &y),
      (W.conversion.bytes.conjunction Endian.Big &x (W.and &y &z)),
      (W.conversion.bytes.conjunction Endian.Big &y &z)
      in |- *.
    ipso (List.zipping.with'.associativity Byte.and Byte.conjunction.associativity _ _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Laws.conjunction.commutativity *)
Theorem commutativity
  : forall (x : W.T) (y : W.T), x &. y = y &. x.
Proof.
  intros x y.
  lemma bytes
    : W.convert.into.bytes Endian.Big (&x &. &y) = W.convert.into.bytes Endian.Big (&y &. &x).
  {
    leibniz
      (W.conversion.bytes.conjunction Endian.Big &x &y),
      (W.conversion.bytes.conjunction Endian.Big &y &x)
      in |- *.
    ipso (List.zipping.with'.commutativity Byte.and Byte.conjunction.commutativity _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Laws.conjunction.identity *)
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
        (W.conversion.bytes.conjunction Endian.Big (W.flip W.Zero) &x),
        (W.conversion.bytes.flipping Endian.Big W.Zero),
        (W.conversion.bytes.zero Endian.Big &x),
        (List.mapping.composition
          (fun (b : Byte) . Byte.Zero) Byte.flip (W.convert.into.bytes Endian.Big &x))
        in |- *.
      ipso
        (List.zipping.with'.left.identity Byte.and (fun (b : Byte) . Byte.flip Byte.Zero) &on_left
          (W.convert.into.bytes Endian.Big &x)).
    }
    ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
  - lemma bytes
      : W.convert.into.bytes Endian.Big (&x &. ~. W.Zero) = W.convert.into.bytes Endian.Big &x.
    {
      leibniz
        (W.conversion.bytes.conjunction Endian.Big &x (W.flip W.Zero)),
        (W.conversion.bytes.flipping Endian.Big W.Zero),
        (W.conversion.bytes.zero Endian.Big &x),
        (List.mapping.composition
          (fun (b : Byte) . Byte.Zero) Byte.flip (W.convert.into.bytes Endian.Big &x))
        in |- *.
      ipso
        (List.zipping.with'.right.identity Byte.and (fun (b : Byte) . Byte.flip Byte.Zero) &on_right
          (W.convert.into.bytes Endian.Big &x)).
    }
    ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

Module left. (* Laws.conjunction.left *)

Module distributivity. (* Laws.conjunction.left.distributivity *)

Module over. (* Laws.conjunction.left.distributivity.over *)

(* Laws.conjunction.left.distributivity.over.sejunction *)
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
      (W.conversion.bytes.conjunction Endian.Big &x (W.xor &y &z)),
      (W.conversion.bytes.sejunction Endian.Big &y &z),
      (W.conversion.bytes.sejunction Endian.Big (W.and &x &y) (W.and &x &z)),
      (W.conversion.bytes.conjunction Endian.Big &x &y),
      (W.conversion.bytes.conjunction Endian.Big &x &z)
      in |- *.
    ipso
      (List.zipping.with'.left.distributivity Byte.and Byte.xor
        Byte.conjunction.left.distributivity.over.sejunction _ _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End over. (* Laws.conjunction.left.distributivity.over *)

End distributivity. (* Laws.conjunction.left.distributivity *)

End left. (* Laws.conjunction.left *)

Module right. (* Laws.conjunction.right *)

Module distributivity. (* Laws.conjunction.right.distributivity *)

Module over. (* Laws.conjunction.right.distributivity.over *)

(* Laws.conjunction.right.distributivity.over.sejunction *)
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
      (W.conversion.bytes.conjunction Endian.Big (W.xor &y &z) &x),
      (W.conversion.bytes.sejunction Endian.Big &y &z),
      (W.conversion.bytes.sejunction Endian.Big (W.and &y &x) (W.and &z &x)),
      (W.conversion.bytes.conjunction Endian.Big &y &x),
      (W.conversion.bytes.conjunction Endian.Big &z &x)
      in |- *.
    ipso
      (List.zipping.with'.right.distributivity Byte.and Byte.xor
        Byte.conjunction.right.distributivity.over.sejunction _ _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End over. (* Laws.conjunction.right.distributivity.over *)

End distributivity. (* Laws.conjunction.right.distributivity *)

End right. (* Laws.conjunction.right *)

Module distributivity. (* Laws.conjunction.distributivity *)

Module over. (* Laws.conjunction.distributivity.over *)

(* Laws.conjunction.distributivity.over.sejunction *)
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

End over. (* Laws.conjunction.distributivity.over *)

End distributivity. (* Laws.conjunction.distributivity *)

End conjunction. (* Laws.conjunction *)

Module disjunction. (* Laws.disjunction *)

(* Laws.disjunction.associativity *)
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
      (W.conversion.bytes.disjunction Endian.Big (W.or &x &y) &z),
      (W.conversion.bytes.disjunction Endian.Big &x &y),
      (W.conversion.bytes.disjunction Endian.Big &x (W.or &y &z)),
      (W.conversion.bytes.disjunction Endian.Big &y &z)
      in |- *.
    ipso (List.zipping.with'.associativity Byte.or Byte.disjunction.associativity _ _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Laws.disjunction.commutativity *)
Theorem commutativity
  : forall (x : W.T) (y : W.T), x |. y = y |. x.
Proof.
  intros x y.
  lemma bytes
    : W.convert.into.bytes Endian.Big (&x |. &y) = W.convert.into.bytes Endian.Big (&y |. &x).
  {
    leibniz
      (W.conversion.bytes.disjunction Endian.Big &x &y),
      (W.conversion.bytes.disjunction Endian.Big &y &x)
      in |- *.
    ipso (List.zipping.with'.commutativity Byte.or Byte.disjunction.commutativity _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Laws.disjunction.identity *)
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
        (W.conversion.bytes.disjunction Endian.Big W.Zero &x),
        (W.conversion.bytes.zero Endian.Big &x)
        in |- *.
      ipso
        (List.zipping.with'.left.identity Byte.or (fun (b : Byte) . Byte.Zero) &on_left
          (W.convert.into.bytes Endian.Big &x)).
    }
    ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
  - lemma bytes
      : W.convert.into.bytes Endian.Big (&x |. W.Zero) = W.convert.into.bytes Endian.Big &x.
    {
      leibniz
        (W.conversion.bytes.disjunction Endian.Big &x W.Zero),
        (W.conversion.bytes.zero Endian.Big &x)
        in |- *.
      ipso
        (List.zipping.with'.right.identity Byte.or (fun (b : Byte) . Byte.Zero) &on_right
          (W.convert.into.bytes Endian.Big &x)).
    }
    ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End disjunction. (* Laws.disjunction *)

Module sejunction. (* Laws.sejunction *)

(* Laws.sejunction.associativity *)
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
      (W.conversion.bytes.sejunction Endian.Big (W.xor &x &y) &z),
      (W.conversion.bytes.sejunction Endian.Big &x &y),
      (W.conversion.bytes.sejunction Endian.Big &x (W.xor &y &z)),
      (W.conversion.bytes.sejunction Endian.Big &y &z)
      in |- *.
    ipso (List.zipping.with'.associativity Byte.xor Byte.sejunction.associativity _ _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Laws.sejunction.commutativity *)
Theorem commutativity
  : forall (x : W.T) (y : W.T), x ^. y = y ^. x.
Proof.
  intros x y.
  lemma bytes
    : W.convert.into.bytes Endian.Big (&x ^. &y) = W.convert.into.bytes Endian.Big (&y ^. &x).
  {
    leibniz
      (W.conversion.bytes.sejunction Endian.Big &x &y),
      (W.conversion.bytes.sejunction Endian.Big &y &x)
      in |- *.
    ipso (List.zipping.with'.commutativity Byte.xor Byte.sejunction.commutativity _ _).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Laws.sejunction.identity *)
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
        (W.conversion.bytes.sejunction Endian.Big W.Zero &x),
        (W.conversion.bytes.zero Endian.Big &x)
        in |- *.
      ipso
        (List.zipping.with'.left.identity Byte.xor (fun (b : Byte) . Byte.Zero) &on_left
          (W.convert.into.bytes Endian.Big &x)).
    }
    ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
  - lemma bytes
      : W.convert.into.bytes Endian.Big (&x ^. W.Zero) = W.convert.into.bytes Endian.Big &x.
    {
      leibniz
        (W.conversion.bytes.sejunction Endian.Big &x W.Zero),
        (W.conversion.bytes.zero Endian.Big &x)
        in |- *.
      ipso
        (List.zipping.with'.right.identity Byte.xor (fun (b : Byte) . Byte.Zero) &on_right
          (W.convert.into.bytes Endian.Big &x)).
    }
    ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

(* Laws.sejunction.irreflexivity *)
Theorem irreflexivity : forall (x : W.T), x ^. x = W.Zero.
Proof.
  intros x.
  lemma bytes
    : W.convert.into.bytes Endian.Big (&x ^. &x) = W.convert.into.bytes Endian.Big W.Zero.
  {
    leibniz
      (W.conversion.bytes.sejunction Endian.Big &x &x),
      (W.conversion.bytes.zero Endian.Big &x)
      in |- *.
    ipso
      (List.zipping.with'.diagonal Byte.xor (fun (b : Byte) . Byte.Zero)
        Byte.sejunction.irreflexivity (W.convert.into.bytes Endian.Big &x)).
  }
  ipso (conversion.bytes.injectivity Endian.Big _ _ &bytes).
Qed.

End sejunction. (* Laws.sejunction *)

Module equality. (* Laws.equality *)

(* Laws.equality.reflection *)
Theorem reflection
  : forall (x : W.T) (y : W.T), W.equal_to x y = true <-> x = y.
Proof.
  intros x y.
  leibniz (W.conversion.bytes.equality &x &y) in |- *.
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

End equality. (* Laws.equality *)

End Laws.
