(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.Monoid.
From JW Require Import Algebra.Semigroup.
From JW Require Import Coding.Machine.Bit.
From JW Require Import Coding.Machine.Byte.
From JW Require Import Coding.Text.Ascii.
From JW Require Import Coding.Text.SourceByte.
From JW Require Import Core.All.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Types.Base.Comparison.
From JW Require Import Types.Collection.List.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Literal.Literal.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Typeclass.Comparable.
From JW Require Import Types.Typeclass.Discernible.

Local Unset Elimination Schemes.

Module AsciiStr. (* AsciiStr *)

(* A string of [Ascii] characters, the first character first. *)
Inductive T : Type :=
  | introduction : List Ascii -> T.

Abbreviation AsciiStr := T.

Local Open Scope jw_list_scope.

(* Reads the UTF-8 bytes of a string literal as characters, one at a time, by
 * [Ascii.convert.from.source_bytes]:
 *
 *   Some cs   every character reads, from one byte or else from two
 *   None      otherwise
 *)
(* [List SourceByte -> Option (List Ascii)] *)
Fixpoint list_from_source_bytes (l : List SourceByte) : Option (List Ascii) :=
  match l with
  | [] => Some []
  | s :: rest =>
      match Ascii.convert.from.source_bytes (s :: []) with
      | Some c => Option.map (List.Cons c) (list_from_source_bytes rest)
      | None =>
          match rest with
          | [] => None
          | s2 :: rest' =>
              match Ascii.convert.from.source_bytes (s :: s2 :: []) with
              | Some c => Option.map (List.Cons c) (list_from_source_bytes rest')
              | None => None
              end
          end
      end
  end.

Module convert. (* convert *)

Module into. (* convert.into *)

(* [AsciiStr -> List Ascii] *)
Definition list := fun (s : AsciiStr) .
  match s with
  | AsciiStr.introduction l => l
  end.

(* The UTF-8 bytes of [s], each character's bytes by [Ascii.convert.into.source_bytes]. *)
(* [AsciiStr -> List SourceByte] *)
Definition source_bytes := fun (s : AsciiStr) .
  List.fold_right
    (fun (c : Ascii) (bytes : List SourceByte) . Ascii.convert.into.source_bytes c ++ bytes)
    []
    (convert.into.list s).

End into. (* convert.into *)

Module from. (* convert.from *)

(* [List Ascii -> AsciiStr] *)
Definition list := fun (l : List Ascii) . AsciiStr.introduction l.

(* [List SourceByte -> Option AsciiStr] *)
Definition source_bytes := fun (l : List SourceByte) .
  Option.map AsciiStr.introduction (list_from_source_bytes l).

End from. (* convert.from *)

End convert. (* convert *)

(* [AsciiStr] *)
Definition empty := AsciiStr.introduction [].

(* [AsciiStr -> AsciiStr -> AsciiStr] *)
Definition concat := fun (s : AsciiStr) (t : AsciiStr) .
  AsciiStr.introduction (convert.into.list s ++ convert.into.list t).

(* [only parsing] keeps goals printing the operation by name. *)
Notation "s ++ t" := (concat s t) (only parsing)
  : jw_ascii_str_scope.

(* [AsciiStr -> Nat0] *)
Definition length := fun (s : AsciiStr) . List.length (convert.into.list s).

(* Every character of [s] by [Ascii.to_upper]. *)
(* [AsciiStr -> AsciiStr] *)
Definition to_upper := fun (s : AsciiStr) .
  AsciiStr.introduction (List.map Ascii.to_upper (convert.into.list s)).

(* Every character of [s] by [Ascii.to_lower]. *)
(* [AsciiStr -> AsciiStr] *)
Definition to_lower := fun (s : AsciiStr) .
  AsciiStr.introduction (List.map Ascii.to_lower (convert.into.list s)).

(* The character at position [i], counting from 0, and [None] from [length s]
 * on.
 *)
(* [AsciiStr -> Nat0 -> Option Ascii] *)
Definition get := fun (s : AsciiStr) (i : Nat0) . List.nth (convert.into.list s) i.

(* The [len] characters of [s] from position [start], fewer where [s] ends
 * sooner.
 *)
(* [AsciiStr -> Nat0 -> Nat0 -> AsciiStr] *)
Definition substring := fun (s : AsciiStr) (start : Nat0) (len : Nat0) .
  AsciiStr.introduction (List.take len (List.drop start (convert.into.list s))).

(* Strings are ordered lexicographically by their characters' codes, a
 * proper prefix first.
 *)
(* [AsciiStr -> AsciiStr -> Comparison] *)
Definition compare := fun (s : AsciiStr) (t : AsciiStr) .
  List.compare Ascii.compare (convert.into.list s) (convert.into.list t).

(* [AsciiStr -> AsciiStr -> Prop] *)
Definition LessThan := fun (s : AsciiStr) (t : AsciiStr) .
  List.LessThan Ascii.compare (convert.into.list s) (convert.into.list t).

Notation "s < t" := (LessThan s t) (only parsing)
  : jw_ascii_str_scope.

(* [AsciiStr -> AsciiStr -> Prop] *)
Definition LessOrEqual := fun (s : AsciiStr) (t : AsciiStr) . s = t \/ LessThan s t.

Notation "s <= t" := (LessOrEqual s t) (only parsing)
  : jw_ascii_str_scope.

Notation "s > t" := (LessThan t s) (only parsing)
  : jw_ascii_str_scope.
Notation "s >= t" := (LessOrEqual t s) (only parsing)
  : jw_ascii_str_scope.

Notation "'(<)'" := LessThan (only parsing)
  : jw_ascii_str_scope.
Notation "'(<=)'" := LessOrEqual (only parsing)
  : jw_ascii_str_scope.

(* [AsciiStr -> AsciiStr -> Bool] *)
Abbreviation eq := (Comparable.eq compare).

(* [AsciiStr -> AsciiStr -> Bool] *)
Abbreviation le := (Comparable.le compare).

(* [AsciiStr -> AsciiStr -> Bool] *)
Abbreviation lt := (Comparable.lt compare).

(* [AsciiStr -> AsciiStr -> Bool] *)
Abbreviation ge := (Comparable.ge compare).

(* [AsciiStr -> AsciiStr -> Bool] *)
Abbreviation gt := (Comparable.gt compare).

(* [AsciiStr -> AsciiStr -> AsciiStr] *)
Abbreviation min := (Comparable.min compare).

(* [AsciiStr -> AsciiStr -> AsciiStr] *)
Abbreviation max := (Comparable.max compare).

(* [AsciiStr -> AsciiStr -> Bool] *)
Abbreviation equivalent := Discernible.equivalent.

(* [AsciiStr -> AsciiStr -> Bool] *)
Abbreviation discern := Discernible.discern.

Module conversion. (* conversion *)

Module list. (* conversion.list *)

(* [g (f a) = a]: [f] is a section of [g], [g] a retraction of [f]. Each law
 * below is named by what [convert.into.list] is:
 *
 *   retraction   convert.into.list (convert.from.list l) = l   convert.into.list is a retraction of convert.from.list
 *   section      convert.from.list (convert.into.list s) = s   convert.into.list is a section of convert.from.list
 *)
(* conversion.list.retraction *)
Theorem retraction : forall (l : List Ascii), convert.into.list (convert.from.list l) = l.
Proof.
  intros l.
  simpl convert.into.list, convert.from.list in |- *.
  quod idem est.
Qed.

(* conversion.list.section *)
Theorem section : forall (s : AsciiStr), convert.from.list (convert.into.list s) = s.
Proof.
  intros s.
  match &s with | introduction l end.
  simpl convert.into.list, convert.from.list in |- *.
  quod idem est.
Qed.

End list. (* conversion.list *)

Module source_bytes. (* conversion.source_bytes *)

(* A character's bytes, read off the front of a longer list, give that
 * character and leave the rest to be read.
 *)
(* conversion.source_bytes.prefix *)
Lemma prefix
  : forall (c : Ascii) (rest : List SourceByte),
      list_from_source_bytes (Ascii.convert.into.source_bytes c ++ rest)
      = Option.map (List.Cons c) (list_from_source_bytes rest).
Proof.
  intros c rest.
  match &c with | introduction b end.
  match &b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | Zero | One end.
  - simpl Ascii.convert.into.source_bytes in |- *.
    let x := SourceByte.convert.from.byte (Byte.introduction 0 &b6 &b5 &b4 &b3 &b2 &b1 &b0)
      in |- *.
    let proof hx
      : SourceByte.convert.into.byte &x = Byte.introduction 0 &b6 &b5 &b4 &b3 &b2 &b1 &b0
      := SourceByte.conversion.byte.retraction
          (Byte.introduction 0 &b6 &b5 &b4 &b3 &b2 &b1 &b0).
    let proof x := &x.
    simpl in |- *.
    leibniz &hx in |- *.
    simpl in |- *.
    quod idem est.
  - simpl Ascii.convert.into.source_bytes in |- *.
    let x1 :=
      SourceByte.convert.from.byte
        (Byte.introduction 1 1 0 0 0 0 1 &b6)
      in |- *.
    let x2 := SourceByte.convert.from.byte (Byte.introduction 1 0 &b5 &b4 &b3 &b2 &b1 &b0)
      in |- *.
    let proof hx1
      : SourceByte.convert.into.byte &x1
        = Byte.introduction 1 1 0 0 0 0 1 &b6
      := SourceByte.conversion.byte.retraction
          (Byte.introduction 1 1 0 0 0 0 1 &b6).
    let proof hx2
      : SourceByte.convert.into.byte &x2 = Byte.introduction 1 0 &b5 &b4 &b3 &b2 &b1 &b0
      := SourceByte.conversion.byte.retraction
          (Byte.introduction 1 0 &b5 &b4 &b3 &b2 &b1 &b0).
    let proof x1 := &x1.
    let proof x2 := &x2.
    simpl in |- *.
    leibniz &hx1, &hx2 in |- *.
    simpl in |- *.
    quod idem est.
Qed.

(* [convert.from.source_bytes (convert.into.source_bytes s) = Some s]: [convert.into.source_bytes] is a
 * section of [convert.from.source_bytes], so every string prints as a literal that
 * reads back.
 *)
(* conversion.source_bytes.section *)
Theorem section : forall (s : AsciiStr), convert.from.source_bytes (convert.into.source_bytes s) = Some s.
Proof.
  intros s.
  match &s with | introduction l end.
  lemma characters
    : forall (cs : List Ascii),
        list_from_source_bytes
          (List.fold_right
            (fun (c : Ascii) (bytes : List SourceByte) . Ascii.convert.into.source_bytes c ++ bytes)
            [] cs)
        = Some cs.
  {
    intros cs.
    match cs with | Nil | Cons c (cs' by IH) end per List.induction.
    - simpl in |- *.
      quod idem est.
    - lemma unfolding
        : List.fold_right
            (fun (c : Ascii) (bytes : List SourceByte) . Ascii.convert.into.source_bytes c ++ bytes)
            [] (&c :: &cs')
          = Ascii.convert.into.source_bytes &c
            ++ List.fold_right
                (fun (c : Ascii) (bytes : List SourceByte) . Ascii.convert.into.source_bytes c ++ bytes)
                [] &cs'.
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz
        &unfolding,
        (conversion.source_bytes.prefix &c
          (List.fold_right
            (fun (c : Ascii) (bytes : List SourceByte) . Ascii.convert.into.source_bytes c ++ bytes)
            [] &cs')),
        &IH
        in |- *.
      simpl in |- *.
      quod idem est.
  }
  simpl convert.from.source_bytes, convert.into.source_bytes, convert.into.list in |- *.
  leibniz (&characters &l) in |- *.
  simpl in |- *.
  quod idem est.
Qed.

End source_bytes. (* conversion.source_bytes *)

End conversion. (* conversion *)

Module concatenation. (* concatenation *)

(* concatenation.associativity *)
Theorem associativity
  : forall (s : AsciiStr) (t : AsciiStr) (u : AsciiStr), ((s ++ t) ++ u = s ++ (t ++ u))%a.
Proof.
  intros s t u.
  match &s with | introduction l1 end.
  match &t with | introduction l2 end.
  match &u with | introduction l3 end.
  simpl concat, convert.into.list in |- *.
  leibniz (List.concatenation.associativity &l1 &l2 &l3) in |- *.
  quod idem est.
Qed.

(* concatenation.identity *)
Theorem identity
  : forall (s : AsciiStr), ((empty ++ s = s) /\ (s ++ empty = s))%a.
Proof.
  intros s.
  match &s with | introduction l end.
  match (List.concatenation.identity &l) with | left right end.
  divide et impera.
  - simpl concat, convert.into.list, empty in |- *.
    leibniz &left in |- *.
    quod idem est.
  - simpl concat, convert.into.list, empty in |- *.
    leibniz &right in |- *.
    quod idem est.
Qed.

End concatenation. (* concatenation *)

Module length. (* length *)

Module additivity. (* length.additivity *)

Module over. (* length.additivity.over *)

(* length.additivity.over.concatenation *)
Theorem concatenation
  : forall (s : AsciiStr) (t : AsciiStr),
      length (s ++ t)%a = (length s + length t)%n0.
Proof.
  intros s t.
  match &s with | introduction l1 end.
  match &t with | introduction l2 end.
  simpl length, concat, convert.into.list in |- *.
  ipso (List.length.additivity.over.concatenation &l1 &l2).
Qed.

End over. (* length.additivity.over *)

End additivity. (* length.additivity *)

End length. (* length *)

Module uppercasing. (* uppercasing *)

Module preservation. (* uppercasing.preservation *)

(* uppercasing.preservation.length *)
Theorem length : forall (s : AsciiStr), length (to_upper s) = length s.
Proof.
  intros s.
  match &s with | introduction l end.
  simpl length, to_upper, convert.into.list in |- *.
  ipso (List.mapping.preservation.length Ascii.to_upper &l).
Qed.

End preservation. (* uppercasing.preservation *)

Module distributivity. (* uppercasing.distributivity *)

Module over. (* uppercasing.distributivity.over *)

(* uppercasing.distributivity.over.concatenation *)
Theorem concatenation
  : forall (s : AsciiStr) (t : AsciiStr), (to_upper (s ++ t) = to_upper s ++ to_upper t)%a.
Proof.
  intros s t.
  match &s with | introduction l1 end.
  match &t with | introduction l2 end.
  simpl to_upper, concat, convert.into.list in |- *.
  ipso
    (congru AsciiStr.introduction,
      (List.mapping.distributivity.over.concatenation Ascii.to_upper &l1 &l2)).
Qed.

End over. (* uppercasing.distributivity.over *)

End distributivity. (* uppercasing.distributivity *)

End uppercasing. (* uppercasing *)

Module lowercasing. (* lowercasing *)

Module preservation. (* lowercasing.preservation *)

(* lowercasing.preservation.length *)
Theorem length : forall (s : AsciiStr), length (to_lower s) = length s.
Proof.
  intros s.
  match &s with | introduction l end.
  simpl length, to_lower, convert.into.list in |- *.
  ipso (List.mapping.preservation.length Ascii.to_lower &l).
Qed.

End preservation. (* lowercasing.preservation *)

Module distributivity. (* lowercasing.distributivity *)

Module over. (* lowercasing.distributivity.over *)

(* lowercasing.distributivity.over.concatenation *)
Theorem concatenation
  : forall (s : AsciiStr) (t : AsciiStr), (to_lower (s ++ t) = to_lower s ++ to_lower t)%a.
Proof.
  intros s t.
  match &s with | introduction l1 end.
  match &t with | introduction l2 end.
  simpl to_lower, concat, convert.into.list in |- *.
  ipso
    (congru AsciiStr.introduction,
      (List.mapping.distributivity.over.concatenation Ascii.to_lower &l1 &l2)).
Qed.

End over. (* lowercasing.distributivity.over *)

End distributivity. (* lowercasing.distributivity *)

End lowercasing. (* lowercasing *)

Module indexing. (* indexing *)

(* indexing.specification *)
Theorem specification
  : forall (s : AsciiStr) (i : Nat0),
      (forsome (c : Ascii), get s i = Some c) <-> (i < length s)%n0.
Proof.
  intros s i.
  match &s with | introduction l end.
  simpl get, length, convert.into.list in |- *.
  ipso (List.indexing.specification &l &i).
Qed.

Module left. (* indexing.left *)

(* indexing.left.invariance *)
Theorem invariance
  : forall (s : AsciiStr) (t : AsciiStr) (i : Nat0),
      (i < length s)%n0 -> get (s ++ t)%a i = get s i.
Proof.
  intros s t i h.
  match &s with | introduction l1 end.
  match &t with | introduction l2 end.
  simpl length, convert.into.list in &h.
  simpl get, concat, convert.into.list in |- *.
  ipso (List.indexing.left.invariance &l1 &l2 &i &h).
Qed.

End left. (* indexing.left *)

Module right. (* indexing.right *)

(* indexing.right.translation *)
Theorem translation
  : forall (s : AsciiStr) (t : AsciiStr) (i : Nat0),
      get (s ++ t)%a (length s + i)%n0 = get t i.
Proof.
  intros s t i.
  match &s with | introduction l1 end.
  match &t with | introduction l2 end.
  simpl get, length, concat, convert.into.list in |- *.
  ipso (List.indexing.right.translation &l1 &l2 &i).
Qed.

End right. (* indexing.right *)

End indexing. (* indexing *)

Module substring. (* substring *)

(* substring.identity *)
Theorem identity : forall (s : AsciiStr), substring s Nat0.Zero (length s) = s.
Proof.
  intros s.
  match &s with | introduction l end.
  simpl substring, length, convert.into.list in |- *.
  leibniz (List.dropping.identity &l), (List.taking.identity &l) in |- *.
  quod idem est.
Qed.

(* substring.length *)
Theorem length
  : forall (s : AsciiStr) (start : Nat0) (len : Nat0),
      length (substring s start len) = Nat0.min len (Nat0.saturating_sub (length s) start).
Proof.
  intros s start len.
  match &s with | introduction l end.
  simpl length, substring, convert.into.list in |- *.
  leibniz
    (List.taking.length (List.drop &start &l) &len),
    (List.dropping.length &l &start)
    in |- *.
  quod idem est.
Qed.

End substring. (* substring *)

Module order. (* order *)

Module strict. (* order.strict *)

(* order.strict.transitivity *)
Theorem transitivity
  : forall {s : AsciiStr} {t : AsciiStr} {u : AsciiStr}, (s < t -> t < u -> s < u)%a.
Proof.
  intros s t u h1 h2.
  simpl LessThan in &h1, &h2 |- *.
  ipso
    (List.comparison.transitivity Ascii.comparable
      (convert.into.list &s) (convert.into.list &t) (convert.into.list &u) &h1 &h2).
Qed.

End strict. (* order.strict *)

End order. (* order *)

Module comparison. (* comparison *)

(* comparison.specification *)
Theorem specification
  : forall (s : AsciiStr) (t : AsciiStr),
      (compare s t = Comparison.Lt <-> (s < t)%a) /\ (compare s t = Comparison.Eq <-> s = t).
Proof.
  intros s t.
  match &s with | introduction l end.
  match &t with | introduction m end.
  simpl compare, LessThan, convert.into.list in |- *.
  let proof x := List.comparison.specification Ascii.comparable &l &m.
  match &x with | strict equality end.
  divide et impera.
  - ipso &strict.
  - divide et impera.
    + intro e.
      ipso (congru AsciiStr.introduction, (modus aequans &equality, &e)).
    + intro e.
      congru convert.into.list, &e |- e'.
      simpl in &e'.
      ipso (modus aequans &equality, &e').
Qed.

(* comparison.antisymmetry *)
Theorem antisymmetry
  : forall (s : AsciiStr) (t : AsciiStr), compare s t = Comparison.transpose (compare t s).
Proof.
  intros s t.
  simpl compare in |- *.
  ipso (List.comparison.antisymmetry Ascii.comparable (convert.into.list &s) (convert.into.list &t)).
Qed.

End comparison. (* comparison *)

Instance comparable
  : Comparable compare LessThan :=
  {| Comparable.transitivity := @order.strict.transitivity
   ; Comparable.specification := comparison.specification
   ; Comparable.antisymmetry := comparison.antisymmetry |}.

End AsciiStr. (* AsciiStr *)

Abbreviation AsciiStr := AsciiStr.T.

(* Makes [++] usable in every file that imports this one, as [(s ++ t)%a] or
 * under an opened [jw_ascii_str_scope].
 *)
Export (notations) AsciiStr.

(* A string is written as a string literal under its key, ["abc"%a], and a
 * closed one prints back so.
 *)
String Notation AsciiStr.T AsciiStr.convert.from.source_bytes AsciiStr.convert.into.source_bytes
  : jw_ascii_str_scope.

(* Where an [AsciiStr] is expected, a literal reads in this scope without its
 * [%a].
 *)
Bind Scope jw_ascii_str_scope with AsciiStr.T.

(* Declared inside [Module AsciiStr]; an instance declared there is dropped
 * at the module's [End], so it is announced again here.
 *)
Existing Instance AsciiStr.comparable.

Instance AsciiStr_concat_monoid
  : Monoid AsciiStr.concat AsciiStr.empty :=
  {| Monoid.semigroup :=
      {| Semigroup.associativity := AsciiStr.concatenation.associativity |}
   ; Monoid.identity := AsciiStr.concatenation.identity |}.
