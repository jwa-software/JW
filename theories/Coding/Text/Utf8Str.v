(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.Monoid.
From JW Require Import Algebra.Semigroup.
From JW Require Import Coding.Machine.Byte.
From JW Require Import Coding.Text.Ascii.
From JW Require Import Coding.Text.AsciiStr.
From JW Require Import Coding.Text.SourceByte.
From JW Require Import Coding.Text.Utf8.
From JW Require Import Core.All.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Types.Base.Comparison.
From JW Require Import Types.Collection.List.
From JW Require Import Types.Former.Assert.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Literal.Literal.
From JW Require Import Types.Literal.Numeral.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Typeclass.Comparable.
From JW Require Import Types.Typeclass.Discernible.

Local Unset Elimination Schemes.

Module Utf8Str. (* Utf8Str *)

(* A string of [Utf8] characters, the first character first. *)
Inductive T : Type :=
  | introduction : List Utf8 -> T.

Abbreviation Utf8Str := T.

Local Open Scope jw_list_scope.

(* Reads bytes as characters, one at a time, each from the fewest bytes
 * [Utf8.convert.from.bytes] reads one from:
 *
 *   Some cs   every character reads
 *   None      otherwise
 *
 * No character's bytes begin another's, so the fewest are the only ones.
 *)
(* [List Byte -> Option (List Utf8)] *)
Fixpoint list_from_bytes (l : List Byte) : Option (List Utf8) :=
  match l with
  | [] => Some []
  | x :: l1 =>
      match Utf8.convert.from.bytes (x :: []) with
      | Some c => Option.map (List.Cons c) (list_from_bytes l1)
      | None =>
          match l1 with
          | [] => None
          | y :: l2 =>
              match Utf8.convert.from.bytes (x :: y :: []) with
              | Some c => Option.map (List.Cons c) (list_from_bytes l2)
              | None =>
                  match l2 with
                  | [] => None
                  | z :: l3 =>
                      match Utf8.convert.from.bytes (x :: y :: z :: []) with
                      | Some c => Option.map (List.Cons c) (list_from_bytes l3)
                      | None =>
                          match l3 with
                          | [] => None
                          | w :: l4 =>
                              match Utf8.convert.from.bytes (x :: y :: z :: w :: []) with
                              | Some c => Option.map (List.Cons c) (list_from_bytes l4)
                              | None => None
                              end
                          end
                      end
                  end
              end
          end
      end
  end.

(* Every character by [Utf8.convert.into.ascii]: [Some] of them all, or [None] when one
 * is past U+00FF.
 *)
(* [List Utf8 -> Option (List Ascii)] *)
Fixpoint list_to_ascii (l : List Utf8) : Option (List Ascii) :=
  match l with
  | [] => Some []
  | c :: rest =>
      match Utf8.convert.into.ascii c with
      | Some a => Option.map (List.Cons a) (list_to_ascii rest)
      | None => None
      end
  end.

Module convert. (* convert *)

Module into. (* convert.into *)

(* [Utf8Str -> List Utf8] *)
Definition list := fun (s : Utf8Str) .
  match s with
  | Utf8Str.introduction l => l
  end.

(* The UTF-8 bytes of [s], each character's bytes in turn. *)
(* [Utf8Str -> List Byte] *)
Definition bytes := fun (s : Utf8Str) .
  List.fold_right (fun (c : Utf8) (bytes : List Byte) . Utf8.convert.into.bytes c ++ bytes) [] (convert.into.list s).

(* The UTF-8 bytes of [s], which are its own bytes. *)
(* [Utf8Str -> List SourceByte] *)
Definition source_bytes := fun (s : Utf8Str) .
  List.map SourceByte.convert.from.byte (convert.into.bytes s).

(* [Some] of the same characters as an [AsciiStr] when each is U+0000 to
 * U+00FF, [None] otherwise.
 *)
(* [Utf8Str -> Option AsciiStr] *)
Definition ascii_str := fun (s : Utf8Str) .
  Option.map AsciiStr.introduction (list_to_ascii (convert.into.list s)).

End into. (* convert.into *)

Module from. (* convert.from *)

(* [List Utf8 -> Utf8Str] *)
Definition list := fun (l : List Utf8) . Utf8Str.introduction l.

(* [List Byte -> Option Utf8Str] *)
Definition bytes := fun (l : List Byte) .
  Option.map Utf8Str.introduction (list_from_bytes l).

(* Reads the UTF-8 bytes of a string literal, by [convert.from.bytes]. *)
(* [List SourceByte -> Option Utf8Str] *)
Definition source_bytes := fun (l : List SourceByte) .
  convert.from.bytes (List.map SourceByte.convert.into.byte l).

(* Every character of [s] by [Utf8.convert.from.ascii], read as Latin-1. *)
(* [AsciiStr -> Utf8Str] *)
Definition ascii_str := fun (s : AsciiStr) .
  Utf8Str.introduction (List.map Utf8.convert.from.ascii (AsciiStr.convert.into.list s)).

(* The digits as the characters [0] to [9], the most significant first. *)
(* [Numeral.Decimal.Digits -> Utf8Str] *)
Definition decimal := fun (d : Numeral.Decimal.Digits) .
  Utf8Str.introduction
    ((fix go (d : Numeral.Decimal.Digits) : List Utf8 :=
        match d with
        | Numeral.Decimal.Digits.End      => []
        | Numeral.Decimal.Digits.Zero d'  => "0"%utf8c :: go d'
        | Numeral.Decimal.Digits.One d'   => "1"%utf8c :: go d'
        | Numeral.Decimal.Digits.Two d'   => "2"%utf8c :: go d'
        | Numeral.Decimal.Digits.Three d' => "3"%utf8c :: go d'
        | Numeral.Decimal.Digits.Four d'  => "4"%utf8c :: go d'
        | Numeral.Decimal.Digits.Five d'  => "5"%utf8c :: go d'
        | Numeral.Decimal.Digits.Six d'   => "6"%utf8c :: go d'
        | Numeral.Decimal.Digits.Seven d' => "7"%utf8c :: go d'
        | Numeral.Decimal.Digits.Eight d' => "8"%utf8c :: go d'
        | Numeral.Decimal.Digits.Nine d'  => "9"%utf8c :: go d'
        end) d).

End from. (* convert.from *)

End convert. (* convert *)

(* [Utf8Str] *)
Definition empty := Utf8Str.introduction [].

(* [Utf8Str -> Utf8Str -> Utf8Str] *)
Definition concat := fun (s : Utf8Str) (t : Utf8Str) .
  Utf8Str.introduction (convert.into.list s ++ convert.into.list t).

(* [only parsing] keeps goals printing the operation by name. *)
Notation "s ++ t" := (concat s t) (only parsing)
  : jw_utf8_str_scope.

(* The number of characters, which is not the number of bytes. *)
(* [Utf8Str -> Nat0] *)
Definition length := fun (s : Utf8Str) . List.length (convert.into.list s).

(* Every character of [s] by [Utf8.to_upper]. *)
(* [Utf8Str -> Utf8Str] *)
Definition to_upper := fun (s : Utf8Str) .
  Utf8Str.introduction (List.map Utf8.to_upper (convert.into.list s)).

(* Every character of [s] by [Utf8.to_lower]. *)
(* [Utf8Str -> Utf8Str] *)
Definition to_lower := fun (s : Utf8Str) .
  Utf8Str.introduction (List.map Utf8.to_lower (convert.into.list s)).

(* The character at position [i], counting characters from 0, and [None] from
 * [length s] on.
 *)
(* [Utf8Str -> Nat0 -> Option Utf8] *)
Definition get := fun (s : Utf8Str) (i : Nat0) . List.nth (convert.into.list s) i.

(* The [len] characters of [s] from position [start], both counted in
 * characters, fewer where [s] ends sooner.
 *)
(* [Utf8Str -> Nat0 -> Nat0 -> Utf8Str] *)
Definition substring := fun (s : Utf8Str) (start : Nat0) (len : Nat0) .
  Utf8Str.introduction (List.take len (List.drop start (convert.into.list s))).

(* Strings are ordered lexicographically by their characters' codes, a
 * proper prefix first.
 *)
(* [Utf8Str -> Utf8Str -> Comparison] *)
Definition compare := fun (s : Utf8Str) (t : Utf8Str) .
  List.compare Utf8.compare (convert.into.list s) (convert.into.list t).

(* [Utf8Str -> Utf8Str -> Prop] *)
Definition LessThan := fun (s : Utf8Str) (t : Utf8Str) .
  List.LessThan Utf8.compare (convert.into.list s) (convert.into.list t).

Notation "s < t" := (LessThan s t) (only parsing)
  : jw_utf8_str_scope.

(* [Utf8Str -> Utf8Str -> Prop] *)
Definition LessOrEqual := fun (s : Utf8Str) (t : Utf8Str) . s = t \/ LessThan s t.

Notation "s <= t" := (LessOrEqual s t) (only parsing)
  : jw_utf8_str_scope.

Notation "s > t" := (LessThan t s) (only parsing)
  : jw_utf8_str_scope.
Notation "s >= t" := (LessOrEqual t s) (only parsing)
  : jw_utf8_str_scope.

Notation "'(<)'" := LessThan (only parsing)
  : jw_utf8_str_scope.
Notation "'(<=)'" := LessOrEqual (only parsing)
  : jw_utf8_str_scope.

(* [Utf8Str -> Utf8Str -> Bool] *)
Abbreviation eq := (Comparable.eq compare).

(* [Utf8Str -> Utf8Str -> Bool] *)
Abbreviation le := (Comparable.le compare).

(* [Utf8Str -> Utf8Str -> Bool] *)
Abbreviation lt := (Comparable.lt compare).

(* [Utf8Str -> Utf8Str -> Bool] *)
Abbreviation ge := (Comparable.ge compare).

(* [Utf8Str -> Utf8Str -> Bool] *)
Abbreviation gt := (Comparable.gt compare).

(* [Utf8Str -> Utf8Str -> Utf8Str] *)
Abbreviation min := (Comparable.min compare).

(* [Utf8Str -> Utf8Str -> Utf8Str] *)
Abbreviation max := (Comparable.max compare).

(* [Utf8Str -> Utf8Str -> Bool] *)
Abbreviation equivalent := Discernible.equivalent.

(* [Utf8Str -> Utf8Str -> Bool] *)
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
Theorem retraction : forall (l : List Utf8), convert.into.list (convert.from.list l) = l.
Proof.
  intros l.
  simpl convert.into.list, convert.from.list in |- *.
  quod idem est.
Qed.

(* conversion.list.section *)
Theorem section : forall (s : Utf8Str), convert.from.list (convert.into.list s) = s.
Proof.
  intros s.
  match &s with | introduction l end.
  simpl convert.into.list, convert.from.list in |- *.
  quod idem est.
Qed.

End list. (* conversion.list *)

Module bytes. (* conversion.bytes *)

(* A character's bytes, read off the front of a longer list, give that
 * character and leave the rest to be read.
 *)
(* conversion.bytes.prefix *)
Lemma prefix
  : forall (c : Utf8) (rest : List Byte),
      list_from_bytes (Utf8.convert.into.bytes c ++ rest)
      = Option.map (List.Cons c) (list_from_bytes rest).
Proof.
  intros c rest.
  match &c with
  | OneByte x p | TwoBytes x y p | ThreeBytes x y z p | FourBytes x y z w p
  end.
  - let proof one
      : Assert.guard (Utf8.is_one_byte &x) (Utf8.OneByte &x) = Some (Utf8.OneByte &x &p)
      := Assert.guarding.evaluation (Utf8.is_one_byte &x) (Utf8.OneByte &x) &p.
    simpl in |- *.
    leibniz &one in |- *.
    simpl in |- *.
    quod idem est.
  (* The first byte, 110xxxxx, reads as no character on its own. *)
  - lemma one : Assert.guard (Utf8.is_one_byte &x) (Utf8.OneByte &x) = None.
    {
      match &x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
      match &b7 with | Zero | One end.
      - simpl in &p.
        ex &p quodlibet.
      - simpl in |- *.
        quod idem est.
    }
    let proof two
      : Assert.guard (Utf8.is_two_bytes &x &y) (Utf8.TwoBytes &x &y)
        = Some (Utf8.TwoBytes &x &y &p)
      := Assert.guarding.evaluation (Utf8.is_two_bytes &x &y) (Utf8.TwoBytes &x &y) &p.
    simpl in |- *.
    leibniz &one, &two in |- *.
    simpl in |- *.
    quod idem est.
  (* The first byte, 1110xxxx, reads as no character alone or with one more. *)
  - lemma one : Assert.guard (Utf8.is_one_byte &x) (Utf8.OneByte &x) = None.
    {
      match &x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
      match &b7 with | Zero | One end.
      - simpl in &p.
        ex &p quodlibet.
      - simpl in |- *.
        quod idem est.
    }
    lemma two : Assert.guard (Utf8.is_two_bytes &x &y) (Utf8.TwoBytes &x &y) = None.
    {
      match &x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
      match &b7 with | Zero | One end.
      - simpl in &p.
        ex &p quodlibet.
      - match &b6 with | Zero | One end.
        + simpl in &p.
          ex &p quodlibet.
        + match &b5 with | Zero | One end.
          * simpl in &p.
            ex &p quodlibet.
          * simpl in |- *.
            quod idem est.
    }
    let proof three
      : Assert.guard (Utf8.is_three_bytes &x &y &z) (Utf8.ThreeBytes &x &y &z)
        = Some (Utf8.ThreeBytes &x &y &z &p)
      := Assert.guarding.evaluation
        (Utf8.is_three_bytes &x &y &z) (Utf8.ThreeBytes &x &y &z) &p.
    simpl in |- *.
    leibniz &one, &two, &three in |- *.
    simpl in |- *.
    quod idem est.
  (* The first byte, 11110xxx, reads as no character alone or with one or two
   * more.
   *)
  - lemma one : Assert.guard (Utf8.is_one_byte &x) (Utf8.OneByte &x) = None.
    {
      match &x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
      match &b7 with | Zero | One end.
      - simpl in &p.
        ex &p quodlibet.
      - simpl in |- *.
        quod idem est.
    }
    lemma two : Assert.guard (Utf8.is_two_bytes &x &y) (Utf8.TwoBytes &x &y) = None.
    {
      match &x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
      match &b7 with | Zero | One end.
      - simpl in &p.
        ex &p quodlibet.
      - match &b6 with | Zero | One end.
        + simpl in &p.
          ex &p quodlibet.
        + match &b5 with | Zero | One end.
          * simpl in &p.
            ex &p quodlibet.
          * simpl in |- *.
            quod idem est.
    }
    lemma three
      : Assert.guard (Utf8.is_three_bytes &x &y &z) (Utf8.ThreeBytes &x &y &z) = None.
    {
      match &x with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
      match &b7 with | Zero | One end.
      - simpl in &p.
        ex &p quodlibet.
      - match &b6 with | Zero | One end.
        + simpl in &p.
          ex &p quodlibet.
        + match &b5 with | Zero | One end.
          * simpl in &p.
            ex &p quodlibet.
          * match &b4 with | Zero | One end.
            -- simpl in &p.
              ex &p quodlibet.
            -- simpl in |- *.
              quod idem est.
    }
    let proof four
      : Assert.guard (Utf8.is_four_bytes &x &y &z &w) (Utf8.FourBytes &x &y &z &w)
        = Some (Utf8.FourBytes &x &y &z &w &p)
      := Assert.guarding.evaluation
        (Utf8.is_four_bytes &x &y &z &w) (Utf8.FourBytes &x &y &z &w) &p.
    simpl in |- *.
    leibniz &one, &two, &three, &four in |- *.
    simpl in |- *.
    quod idem est.
Qed.

(* [convert.from.bytes (convert.into.bytes s) = Some s]: [convert.into.bytes] is a section of
 * [convert.from.bytes], so a string's bytes read back as that string.
 *)
(* conversion.bytes.section *)
Theorem section : forall (s : Utf8Str), convert.from.bytes (convert.into.bytes s) = Some s.
Proof.
  intros s.
  match &s with | introduction l end.
  lemma characters
    : forall (cs : List Utf8),
        list_from_bytes
          (List.fold_right (fun (c : Utf8) (bytes : List Byte) . Utf8.convert.into.bytes c ++ bytes) [] cs)
        = Some cs.
  {
    intros cs.
    match &cs with | Nil | Cons c (cs' by IH) end per List.induction.
    - simpl in |- *.
      quod idem est.
    - lemma unfolding
        : List.fold_right
            (fun (c : Utf8) (bytes : List Byte) . Utf8.convert.into.bytes c ++ bytes) [] (&c :: &cs')
          = Utf8.convert.into.bytes &c
            ++ List.fold_right
              (fun (c : Utf8) (bytes : List Byte) . Utf8.convert.into.bytes c ++ bytes) [] &cs'.
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz
        &unfolding,
        (conversion.bytes.prefix &c
          (List.fold_right
            (fun (c : Utf8) (bytes : List Byte) . Utf8.convert.into.bytes c ++ bytes) [] &cs')),
        &IH
        in |- *.
      simpl in |- *.
      quod idem est.
  }
  simpl convert.from.bytes, convert.into.bytes, convert.into.list in |- *.
  leibniz (&characters &l) in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* conversion.bytes.injectivity *)
Theorem injectivity : forall {s : Utf8Str} {t : Utf8Str}, convert.into.bytes s = convert.into.bytes t -> s = t.
Proof.
  intros s t e.
  congru convert.from.bytes, &e |- f.
  leibniz (conversion.bytes.section &s), (conversion.bytes.section &t) in &f.
  ipso (Option.some.injectivity &f).
Qed.

End bytes. (* conversion.bytes *)

Module source_bytes. (* conversion.source_bytes *)

(* [convert.from.source_bytes (convert.into.source_bytes s) = Some s]: [convert.into.source_bytes] is a
 * section of [convert.from.source_bytes], so every string prints as a literal that
 * reads back.
 *)
(* conversion.source_bytes.section *)
Theorem section : forall (s : Utf8Str), convert.from.source_bytes (convert.into.source_bytes s) = Some s.
Proof.
  intros s.
  simpl convert.from.source_bytes, convert.into.source_bytes in |- *.
  leibniz (SourceByte.conversion.bytes.retraction (convert.into.bytes &s)) in |- *.
  ipso (conversion.bytes.section &s).
Qed.

End source_bytes. (* conversion.source_bytes *)

Module ascii. (* conversion.ascii *)

(* [convert.into.ascii_str (convert.from.ascii_str s) = Some s]: [convert.into.ascii_str] is a
 * retraction of [convert.from.ascii_str], so every [AsciiStr] comes back from its
 * [Utf8Str] form.
 *)
(* conversion.ascii.retraction *)
Theorem retraction : forall (s : AsciiStr), convert.into.ascii_str (convert.from.ascii_str s) = Some s.
Proof.
  intros s.
  match &s with | introduction l end.
  lemma characters
    : forall (cs : List Ascii), list_to_ascii (List.map Utf8.convert.from.ascii cs) = Some cs.
  {
    intros cs.
    match &cs with | Nil | Cons a (cs' by IH) end per List.induction.
    - simpl in |- *.
      quod idem est.
    - simpl in |- *.
      leibniz (Utf8.conversion.ascii.retraction &a) in |- *.
      simpl in |- *.
      leibniz &IH in |- *.
      simpl in |- *.
      quod idem est.
  }
  simpl convert.into.ascii_str, convert.from.ascii_str, convert.into.list, AsciiStr.convert.into.list in |- *.
  leibniz (&characters &l) in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* [convert.into.ascii_str t = Some s] only for [t = convert.from.ascii_str s]: the strings
 * that read as [AsciiStr] are those [convert.from.ascii_str] gives.
 *)
(* conversion.ascii.inversion *)
Theorem inversion
  : forall (t : Utf8Str) (s : AsciiStr), convert.into.ascii_str t = Some s -> convert.from.ascii_str s = t.
Proof.
  intros t s h.
  match &t with | introduction l end.
  match &s with | introduction m end.
  lemma characters
    : forall (cs : List Utf8) (bs : List Ascii),
        list_to_ascii cs = Some bs -> List.map Utf8.convert.from.ascii bs = cs.
  {
    intros cs.
    match &cs with | Nil | Cons c (cs' by IH) end per List.induction.
    - intros bs k.
      simpl in &k.
      let proof e := Option.some.injectivity &k.
      leibniz <- &e in |- *.
      simpl in |- *.
      quod idem est.
    - intros bs k.
      simpl in &k.
      match (Utf8.convert.into.ascii &c) with | | a end |- ec.
      + ex &k quodlibet.
      + match (list_to_ascii &cs') with | | bs' end |- ek.
        * simpl in &k.
          ex &k quodlibet.
        (* The case split wrote [Some bs'] for [list_to_ascii cs'] in [IH]
         * too, so its premise is now met by reflexivity.
         *)
        * simpl in &k.
          let proof e := Option.some.injectivity &k.
          leibniz <- &e in |- *.
          simpl in |- *.
          leibniz
            (Utf8.conversion.ascii.inversion &c &a &ec),
            (&IH &bs' (refl _))
            in |- *.
          quod idem est.
  }
  simpl convert.into.ascii_str, convert.into.list in &h.
  match (list_to_ascii &l) with | | bs end |- e.
  - simpl in &h.
    ex &h quodlibet.
  - simpl in &h.
    let proof f := Option.some.injectivity &h.
    congru AsciiStr.convert.into.list, &f |- g.
    simpl AsciiStr.convert.into.list in &g.
    simpl convert.from.ascii_str, AsciiStr.convert.into.list in |- *.
    leibniz <- &g, <- (&characters &l &bs &e) in |- *.
    quod idem est.
Qed.

Module preservation. (* conversion.ascii.preservation *)

(* conversion.ascii.preservation.length *)
Theorem length : forall (s : AsciiStr), length (convert.from.ascii_str s) = AsciiStr.length s.
Proof.
  intros s.
  simpl length, convert.from.ascii_str, convert.into.list, AsciiStr.length in |- *.
  ipso (List.mapping.preservation.length Utf8.convert.from.ascii (AsciiStr.convert.into.list &s)).
Qed.

End preservation. (* conversion.ascii.preservation *)

End ascii. (* conversion.ascii *)

End conversion. (* conversion *)

Module concatenation. (* concatenation *)

(* concatenation.associativity *)
Theorem associativity
  : forall (s : Utf8Str) (t : Utf8Str) (u : Utf8Str), ((s ++ t) ++ u = s ++ (t ++ u))%utf8.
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
  : forall (s : Utf8Str), ((empty ++ s = s) /\ (s ++ empty = s))%utf8.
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
  : forall (s : Utf8Str) (t : Utf8Str),
      length (s ++ t)%utf8 = (length s + length t)%n0.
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
Theorem length : forall (s : Utf8Str), length (to_upper s) = length s.
Proof.
  intros s.
  match &s with | introduction l end.
  simpl length, to_upper, convert.into.list in |- *.
  ipso (List.mapping.preservation.length Utf8.to_upper &l).
Qed.

End preservation. (* uppercasing.preservation *)

Module distributivity. (* uppercasing.distributivity *)

Module over. (* uppercasing.distributivity.over *)

(* uppercasing.distributivity.over.concatenation *)
Theorem concatenation
  : forall (s : Utf8Str) (t : Utf8Str), (to_upper (s ++ t) = to_upper s ++ to_upper t)%utf8.
Proof.
  intros s t.
  match &s with | introduction l1 end.
  match &t with | introduction l2 end.
  simpl to_upper, concat, convert.into.list in |- *.
  ipso
    (congru Utf8Str.introduction,
      (List.mapping.distributivity.over.concatenation Utf8.to_upper &l1 &l2)).
Qed.

End over. (* uppercasing.distributivity.over *)

End distributivity. (* uppercasing.distributivity *)

End uppercasing. (* uppercasing *)

Module lowercasing. (* lowercasing *)

Module preservation. (* lowercasing.preservation *)

(* lowercasing.preservation.length *)
Theorem length : forall (s : Utf8Str), length (to_lower s) = length s.
Proof.
  intros s.
  match &s with | introduction l end.
  simpl length, to_lower, convert.into.list in |- *.
  ipso (List.mapping.preservation.length Utf8.to_lower &l).
Qed.

End preservation. (* lowercasing.preservation *)

Module distributivity. (* lowercasing.distributivity *)

Module over. (* lowercasing.distributivity.over *)

(* lowercasing.distributivity.over.concatenation *)
Theorem concatenation
  : forall (s : Utf8Str) (t : Utf8Str), (to_lower (s ++ t) = to_lower s ++ to_lower t)%utf8.
Proof.
  intros s t.
  match &s with | introduction l1 end.
  match &t with | introduction l2 end.
  simpl to_lower, concat, convert.into.list in |- *.
  ipso
    (congru Utf8Str.introduction,
      (List.mapping.distributivity.over.concatenation Utf8.to_lower &l1 &l2)).
Qed.

End over. (* lowercasing.distributivity.over *)

End distributivity. (* lowercasing.distributivity *)

End lowercasing. (* lowercasing *)

Module indexing. (* indexing *)

(* indexing.specification *)
Theorem specification
  : forall (s : Utf8Str) (i : Nat0),
      (forsome (c : Utf8), get s i = Some c) <-> (i < length s)%n0.
Proof.
  intros s i.
  match &s with | introduction l end.
  simpl get, length, convert.into.list in |- *.
  ipso (List.indexing.specification &l &i).
Qed.

Module left. (* indexing.left *)

(* indexing.left.invariance *)
Theorem invariance
  : forall (s : Utf8Str) (t : Utf8Str) (i : Nat0),
      (i < length s)%n0 -> get (s ++ t)%utf8 i = get s i.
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
  : forall (s : Utf8Str) (t : Utf8Str) (i : Nat0),
      get (s ++ t)%utf8 (length s + i)%n0 = get t i.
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
Theorem identity : forall (s : Utf8Str), substring s Nat0.Zero (length s) = s.
Proof.
  intros s.
  match &s with | introduction l end.
  simpl substring, length, convert.into.list in |- *.
  leibniz (List.dropping.identity &l), (List.taking.identity &l) in |- *.
  quod idem est.
Qed.

(* substring.length *)
Theorem length
  : forall (s : Utf8Str) (start : Nat0) (len : Nat0),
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
  : forall {s : Utf8Str} {t : Utf8Str} {u : Utf8Str}, (s < t -> t < u -> s < u)%utf8.
Proof.
  intros s t u h1 h2.
  simpl LessThan in &h1, &h2 |- *.
  ipso
    (List.comparison.transitivity Utf8.comparable
      (convert.into.list &s) (convert.into.list &t) (convert.into.list &u) &h1 &h2).
Qed.

End strict. (* order.strict *)

End order. (* order *)

Module comparison. (* comparison *)

(* comparison.specification *)
Theorem specification
  : forall (s : Utf8Str) (t : Utf8Str),
      (compare s t = Comparison.Lt <-> (s < t)%utf8) /\ (compare s t = Comparison.Eq <-> s = t).
Proof.
  intros s t.
  match &s with | introduction l end.
  match &t with | introduction m end.
  simpl compare, LessThan, convert.into.list in |- *.
  let proof x := List.comparison.specification Utf8.comparable &l &m.
  match &x with | strict equality end.
  divide et impera.
  - ipso &strict.
  - divide et impera.
    + intro e.
      ipso (congru Utf8Str.introduction, (modus aequans &equality, &e)).
    + intro e.
      congru convert.into.list, &e |- e'.
      simpl in &e'.
      ipso (modus aequans &equality, &e').
Qed.

(* comparison.antisymmetry *)
Theorem antisymmetry
  : forall (s : Utf8Str) (t : Utf8Str), compare s t = Comparison.transpose (compare t s).
Proof.
  intros s t.
  simpl compare in |- *.
  ipso (List.comparison.antisymmetry Utf8.comparable (convert.into.list &s) (convert.into.list &t)).
Qed.

End comparison. (* comparison *)

Instance comparable
  : Comparable compare LessThan :=
  {| Comparable.transitivity := @order.strict.transitivity
   ; Comparable.specification := comparison.specification
   ; Comparable.antisymmetry := comparison.antisymmetry |}.

End Utf8Str. (* Utf8Str *)

Abbreviation Utf8Str := Utf8Str.T.

(* Makes [++] usable in every file that imports this one, as [(s ++ t)%utf8] or
 * under an opened [jw_utf8_str_scope].
 *)
Export (notations) Utf8Str.

(* A string is written as a string literal under its key, ["abc"%utf8], and a
 * closed one prints back so.
 *)
String Notation Utf8Str.T Utf8Str.convert.from.source_bytes Utf8Str.convert.into.source_bytes
  : jw_utf8_str_scope.

(* Where a [Utf8Str] is expected, a literal reads in this scope without its
 * [%utf8].
 *)
Bind Scope jw_utf8_str_scope with Utf8Str.T.

(* Declared inside [Module Utf8Str]; an instance declared there is dropped
 * at the module's [End], so it is announced again here.
 *)
Existing Instance Utf8Str.comparable.

Instance Utf8Str_concat_monoid
  : Monoid Utf8Str.concat Utf8Str.empty :=
  {| Monoid.semigroup :=
      {| Semigroup.associativity := Utf8Str.concatenation.associativity |}
   ; Monoid.identity := Utf8Str.concatenation.identity |}.
