(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Coding.Machine.Bit.
From JW Require Import Coding.Machine.Byte.
From JW Require Import Coding.Machine.Unsigned.U8.
From JW Require Import Coding.Text.SourceByte.
From JW Require Import Core.All.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Base.Comparison.
From JW Require Import Types.Collection.List.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Literal.Literal.
From JW Require Import Types.Typeclass.Comparable.
From JW Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Module Ascii. (* Ascii *)

(* A character of one byte: codes 0 to 127 are ASCII, and 128 to 255 are
 * Latin-1, which maps them one to one onto U+0080 to U+00FF.
 *)
Inductive T : Type :=
  | introduction : Byte -> T.

Abbreviation Ascii := T.

Local Open Scope jw_list_scope.

Module convert. (* convert *)

Module into. (* convert.into *)

(* [Ascii -> Byte] *)
Definition byte := fun (c : Ascii) .
  match c with
  | Ascii.introduction b => b
  end.

(* The UTF-8 bytes of [c], as the table at [convert.from.source_bytes] lays them out. *)
(* [Ascii -> List SourceByte] *)
Definition source_bytes := fun (c : Ascii) .
  match c with
  | Ascii.introduction (Byte.introduction 0 b6 b5 b4 b3 b2 b1 b0) =>
      SourceByte.convert.from.byte (Byte.introduction 0 b6 b5 b4 b3 b2 b1 b0) :: []
  | Ascii.introduction (Byte.introduction 1 b6 b5 b4 b3 b2 b1 b0) =>
      SourceByte.convert.from.byte
        (Byte.introduction 1 1 0 0 0 0 1 b6)
      :: SourceByte.convert.from.byte (Byte.introduction 1 0 b5 b4 b3 b2 b1 b0)
      :: []
  end.

End into. (* convert.into *)

Module from. (* convert.from *)

(* [Byte -> Ascii] *)
Definition byte := fun (b : Byte) . Ascii.introduction b.

(* Reads the UTF-8 bytes of a string literal as one character:
 *
 *   Some c   the bytes spell exactly one character c, of code 0 to 255
 *   None     otherwise: no character, two or more, a code above 255, or bytes
 *            that are not UTF-8
 *
 * The code's bits, most significant first, and the UTF-8 bytes that spell it:
 *
 *   0 b6 b5 b4 b3 b2 b1 b0   one byte    0  b6 b5 b4 b3 b2 b1 b0
 *   1 b6 b5 b4 b3 b2 b1 b0   two bytes   1  1  0  0  0  0  1  b6
 *                                        1  0  b5 b4 b3 b2 b1 b0
 *)
(* [List SourceByte -> Option Ascii] *)
Definition source_bytes := fun (l : List SourceByte) .
  match l with
  | s :: [] =>
      match SourceByte.convert.into.byte s with
      | Byte.introduction 0 b6 b5 b4 b3 b2 b1 b0 =>
          Some (Ascii.introduction (Byte.introduction 0 b6 b5 b4 b3 b2 b1 b0))
      | _ => None
      end
  | s1 :: s2 :: [] =>
      match SourceByte.convert.into.byte s1, SourceByte.convert.into.byte s2 with
      | Byte.introduction 1 1 0  0  0  0  1  b6,
        Byte.introduction 1 0 b5 b4 b3 b2 b1 b0 =>
          Some (Ascii.introduction (Byte.introduction 1 b6 b5 b4 b3 b2 b1 b0))
      | _, _ => None
      end
  | _ => None
  end.

End from. (* convert.from *)

End convert. (* convert *)

(* The character's code, from 0 to 255, as an unsigned byte. *)
(* [Ascii -> U8] *)
Definition code := fun (c : Ascii) . U8.convert.from.byte (convert.into.byte c).

(* Characters are ordered by their codes. *)
(* [Ascii -> Ascii -> Prop] *)
Definition LessThan := fun (x : Ascii) (y : Ascii) . (code x < code y)%u8.

Notation "x < y" := (LessThan x y) (only parsing)
  : jw_ascii_scope.

(* [Ascii -> Ascii -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "x <= y" := (LessThanOrEqualTo x y) (only parsing)
  : jw_ascii_scope.

Notation "x > y" := (LessThan y x) (only parsing)
  : jw_ascii_scope.
Notation "x >= y" := (LessThanOrEqualTo y x) (only parsing)
  : jw_ascii_scope.

Notation "'(<)'" := LessThan (only parsing)
  : jw_ascii_scope.
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : jw_ascii_scope.

(* [Ascii -> Ascii -> Comparison] *)
Definition compare := fun (x : Ascii) (y : Ascii) . U8.compare (code x) (code y).

(* [Ascii -> Ascii -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [Ascii -> Ascii -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [Ascii -> Ascii -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [Ascii -> Ascii -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [Ascii -> Ascii -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [Ascii -> Ascii -> Ascii] *)
Abbreviation min := (Ordered.min compare).

(* [Ascii -> Ascii -> Ascii] *)
Abbreviation max := (Ordered.max compare).

(* The digits [0] to [9], codes 0x30 to 0x39. *)
(* [Ascii -> Bool] *)
Definition is_digit := fun (c : Ascii) .
  Bool.and
    (less_than_or_equal_to (convert.from.byte 0x30%byte) c)
    (less_than_or_equal_to c (convert.from.byte 0x39%byte)).

(* The upper case letters [A] to [Z], codes 0x41 to 0x5a. *)
(* [Ascii -> Bool] *)
Definition is_upper := fun (c : Ascii) .
  Bool.and
    (less_than_or_equal_to (convert.from.byte 0x41%byte) c)
    (less_than_or_equal_to c (convert.from.byte 0x5a%byte)).

(* The lower case letters [a] to [z], codes 0x61 to 0x7a. *)
(* [Ascii -> Bool] *)
Definition is_lower := fun (c : Ascii) .
  Bool.and
    (less_than_or_equal_to (convert.from.byte 0x61%byte) c)
    (less_than_or_equal_to c (convert.from.byte 0x7a%byte)).

(* The ASCII letters of either case; a Latin-1 letter is none of them. *)
(* [Ascii -> Bool] *)
Definition is_letter := fun (c : Ascii) . Bool.or (is_upper c) (is_lower c).

(* The space, code 0x20, and the controls tab, line feed, vertical tab, form
 * feed and carriage return, codes 0x09 to 0x0d.
 *)
(* [Ascii -> Bool] *)
Definition is_whitespace := fun (c : Ascii) .
  Bool.or
    (equal_to c (convert.from.byte 0x20%byte))
    (Bool.and
      (less_than_or_equal_to (convert.from.byte 0x09%byte) c)
      (less_than_or_equal_to c (convert.from.byte 0x0d%byte))).

(* A lower case letter turned upper case by clearing the bit 0x20 that tells
 * the two cases apart; any other character unchanged.
 *)
(* [Ascii -> Ascii] *)
Definition to_upper := fun (c : Ascii) .
  match is_lower c with
  | true  => convert.from.byte (Byte.and (convert.into.byte c) 0xdf%byte)
  | false => c
  end.

(* An upper case letter turned lower case by setting the bit 0x20; any other
 * character unchanged.
 *)
(* [Ascii -> Ascii] *)
Definition to_lower := fun (c : Ascii) .
  match is_upper c with
  | true  => convert.from.byte (Byte.or (convert.into.byte c) 0x20%byte)
  | false => c
  end.

Local Open Scope jw_ascii_scope.

Module conversion. (* conversion *)

Module byte. (* conversion.byte *)

(* [g (f a) = a]: [f] is a section of [g], [g] a retraction of [f]. Each law
 * below is named by what [convert.into.byte] is:
 *
 *   retraction   convert.into.byte (convert.from.byte b) = b   convert.into.byte is a retraction of convert.from.byte
 *   section      convert.from.byte (convert.into.byte c) = c   convert.into.byte is a section of convert.from.byte
 *)
(* conversion.byte.retraction *)
Theorem retraction : forall (b : Byte), convert.into.byte (convert.from.byte b) = b.
Proof.
  intros b.
  simpl convert.into.byte, convert.from.byte in |- *.
  quod idem est.
Qed.

(* conversion.byte.section *)
Theorem section : forall (c : Ascii), convert.from.byte (convert.into.byte c) = c.
Proof.
  intros c.
  match &c with | introduction b end.
  simpl convert.into.byte, convert.from.byte in |- *.
  quod idem est.
Qed.

End byte. (* conversion.byte *)

Module code. (* conversion.code *)

(* conversion.code.injectivity *)
Theorem injectivity : forall {x : Ascii} {y : Ascii}, code x = code y -> x = y.
Proof.
  intros x y e.
  simpl code in &e.
  congru U8.convert.into.byte, &e |- f.
  leibniz
    (U8.conversion.byte.retraction (convert.into.byte &x)),
    (U8.conversion.byte.retraction (convert.into.byte &y))
    in &f.
  congru convert.from.byte, &f |- g.
  leibniz (conversion.byte.section &x), (conversion.byte.section &y) in &g.
  ipso &g.
Qed.

End code. (* conversion.code *)

Module source_bytes. (* conversion.source_bytes *)

(* [convert.from.source_bytes (convert.into.source_bytes c) = Some c]: [convert.into.source_bytes] is a
 * section of [convert.from.source_bytes], so every character prints as a literal that
 * reads back.
 *)
(* conversion.source_bytes.section *)
Theorem section : forall (c : Ascii), convert.from.source_bytes (convert.into.source_bytes c) = Some c.
Proof.
  intros c.
  match &c with | introduction b end.
  match &b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | Zero | One end.
  - simpl convert.into.source_bytes, convert.from.source_bytes in |- *.
    leibniz
      (SourceByte.conversion.byte.retraction
        (Byte.introduction 0 &b6 &b5 &b4 &b3 &b2 &b1 &b0))
      in |- *.
    simpl in |- *.
    quod idem est.
  - simpl convert.into.source_bytes, convert.from.source_bytes in |- *.
    leibniz
      (SourceByte.conversion.byte.retraction
        (Byte.introduction 1 1 0 0 0 0 1 &b6)),
      (SourceByte.conversion.byte.retraction
        (Byte.introduction 1 0 &b5 &b4 &b3 &b2 &b1 &b0))
      in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End source_bytes. (* conversion.source_bytes *)

End conversion. (* conversion *)

Module order. (* order *)

Module strict. (* order.strict *)

(* order.strict.transitivity *)
Theorem transitivity
  : forall {x : Ascii} {y : Ascii} {z : Ascii}, x < y -> y < z -> x < z.
Proof.
  intros x y z h1 h2.
  simpl LessThan in &h1, &h2 |- *.
  ipso (U8.order.strict.transitivity &h1 &h2).
Qed.

End strict. (* order.strict *)

End order. (* order *)

Module comparison. (* comparison *)

(* comparison.specification *)
Theorem specification
  : forall (x : Ascii) (y : Ascii),
      (compare x y = Comparison.Lt <-> x < y) /\ (compare x y = Comparison.Eq <-> x = y).
Proof.
  intros x y.
  simpl compare, LessThan in |- *.
  let proof s := U8.comparison.specification (code &x) (code &y).
  match &s with | strict equality end.
  divide et impera.
  - ipso &strict.
  - divide et impera.
    + intro c.
      ipso (conversion.code.injectivity (modus aequans &equality, &c)).
    + intro e.
      ipso (modus aequans &equality, (congru code, &e)).
Qed.

(* comparison.antisymmetry *)
Theorem antisymmetry
  : forall (x : Ascii) (y : Ascii), compare x y = Comparison.transpose (compare y x).
Proof.
  intros x y.
  simpl compare in |- *.
  ipso (U8.comparison.antisymmetry (code &x) (code &y)).
Qed.

End comparison. (* comparison *)

Instance Ascii_ordered
  : Ordered compare (<) :=
  {| Ordered.transitivity := @order.strict.transitivity
   ; Ordered.specification := comparison.specification
   ; Ordered.antisymmetry := comparison.antisymmetry |}.

Module classification. (* classification *)

Module range. (* classification.range *)

(* The two comparisons a class makes, read as the two orders they decide. *)
(* classification.range.specification *)
Lemma specification
  : forall (low : Ascii) (high : Ascii) (c : Ascii),
      Bool.and (less_than_or_equal_to low c) (less_than_or_equal_to c high) = true
      <-> low <= c /\ c <= high.
Proof.
  intros low high c.
  let proof h := Ordered.order.reflection (compare := compare) (lt := LessThan) &c &high.
  simpl Bool.and in |- *.
  match (less_than_or_equal_to &low &c) with | | end |- el.
  - let proof l := Ordered.order.reflection (compare := compare) (lt := LessThan) &low &c.
    divide et impera.
    + intro e.
      divide et impera.
      * ipso (modus aequans &l, &el).
      * ipso (modus aequans &h, &e).
    + intro p.
      match &p with | _ q end.
      ipso (modus aequans &h, &q).
  - let proof l := Ordered.order.reflection (compare := compare) (lt := LessThan) &low &c.
    divide et impera.
    + intro e.
      ex e quodlibet.
    + intro p.
      match &p with | q _ end.
      let proof t := modus aequans &l, &q.
      leibniz &el in &t.
      ex t quodlibet.
Qed.

End range. (* classification.range *)

Module digit. (* classification.digit *)

(* classification.digit.specification *)
Theorem specification
  : forall (c : Ascii),
      is_digit c = true <-> convert.from.byte 0x30%byte <= c /\ c <= convert.from.byte 0x39%byte.
Proof.
  intros c.
  simpl is_digit in |- *.
  ipso (classification.range.specification (convert.from.byte 0x30%byte) (convert.from.byte 0x39%byte) &c).
Qed.

End digit. (* classification.digit *)

Module upper. (* classification.upper *)

(* classification.upper.specification *)
Theorem specification
  : forall (c : Ascii),
      is_upper c = true <-> convert.from.byte 0x41%byte <= c /\ c <= convert.from.byte 0x5a%byte.
Proof.
  intros c.
  simpl is_upper in |- *.
  ipso (classification.range.specification (convert.from.byte 0x41%byte) (convert.from.byte 0x5a%byte) &c).
Qed.

End upper. (* classification.upper *)

Module lower. (* classification.lower *)

(* classification.lower.specification *)
Theorem specification
  : forall (c : Ascii),
      is_lower c = true <-> convert.from.byte 0x61%byte <= c /\ c <= convert.from.byte 0x7a%byte.
Proof.
  intros c.
  simpl is_lower in |- *.
  ipso (classification.range.specification (convert.from.byte 0x61%byte) (convert.from.byte 0x7a%byte) &c).
Qed.

End lower. (* classification.lower *)

Module letter. (* classification.letter *)

(* classification.letter.specification *)
Theorem specification
  : forall (c : Ascii), is_letter c = true <-> is_upper c = true \/ is_lower c = true.
Proof.
  intros c.
  simpl is_letter in |- *.
  simpl Bool.or in |- *.
  match (is_upper &c) with | | end.
  - divide et impera.
    + intro e.
      ipso (disjoin e, _).
    + intro d.
      quod idem est.
  - divide et impera.
    + intro e.
      ipso (disjoin _, e).
    + intro d.
      match &d with | e | e end.
      * ex e quodlibet.
      * ipso &e.
Qed.

End letter. (* classification.letter *)

Module whitespace. (* classification.whitespace *)

(* classification.whitespace.specification *)
Theorem specification
  : forall (c : Ascii),
      is_whitespace c = true
      <-> c = convert.from.byte 0x20%byte \/ (convert.from.byte 0x09%byte <= c /\ c <= convert.from.byte 0x0d%byte).
Proof.
  intros c.
  let proof r :=
    classification.range.specification (convert.from.byte 0x09%byte) (convert.from.byte 0x0d%byte) &c.
  simpl is_whitespace in |- *.
  simpl Bool.or in |- *.
  match (equal_to &c (convert.from.byte 0x20%byte)) with | | end |- e.
  - let proof s :=
      Ordered.comparison.equality.reflection
        (compare := compare) (lt := LessThan) &c (convert.from.byte 0x20%byte).
    divide et impera.
    + intro t.
      ipso (disjoin (modus aequans &s, &e), _).
    + intro d.
      quod idem est.
  - let proof s :=
      Ordered.comparison.equality.reflection
        (compare := compare) (lt := LessThan) &c (convert.from.byte 0x20%byte).
    divide et impera.
    + intro t.
      ipso (disjoin _, (modus aequans &r, &t)).
    + intro d.
      match &d with | q | q end.
      * let proof t := modus aequans &s, &q.
        leibniz &e in &t.
        ex t quodlibet.
      * ipso (modus aequans &r, &q).
Qed.

End whitespace. (* classification.whitespace *)

(* No character is both upper and lower case. *)
(* classification.exclusion *)
Theorem exclusion : forall (c : Ascii), Bool.and (is_upper c) (is_lower c) = false.
Proof.
  intros c.
  match &c with | introduction b end.
  match &b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | Zero | One end;
    match &b6 with | Zero | One end;
    match &b5 with | Zero | One end;
    match &b4 with | Zero | One end;
    match &b3 with | Zero | One end;
    match &b2 with | Zero | One end;
    match &b1 with | Zero | One end;
    match &b0 with | Zero | One end;
    simpl is_upper, is_lower in |- *;
    simpl in |- *;
    quod idem est.
Qed.

End classification. (* classification *)

Module uppercasing. (* uppercasing *)

(* uppercasing.invariance *)
Theorem invariance : forall (c : Ascii), is_lower c = false -> to_upper c = c.
Proof.
  intros c h.
  simpl to_upper in |- *.
  leibniz &h in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* uppercasing.idempotence *)
Theorem idempotence : forall (c : Ascii), to_upper (to_upper c) = to_upper c.
Proof.
  intros c.
  match &c with | introduction b end.
  match &b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | Zero | One end;
    match &b6 with | Zero | One end;
    match &b5 with | Zero | One end;
    match &b4 with | Zero | One end;
    match &b3 with | Zero | One end;
    match &b2 with | Zero | One end;
    match &b1 with | Zero | One end;
    match &b0 with | Zero | One end;
    simpl to_upper, is_lower, convert.from.byte in |- *;
    simpl in |- *;
    quod idem est.
Qed.

(* Turning a character lower case first changes nothing [to_upper] makes of it. *)
(* uppercasing.absorption *)
Theorem absorption : forall (c : Ascii), to_upper (to_lower c) = to_upper c.
Proof.
  intros c.
  match &c with | introduction b end.
  match &b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | Zero | One end;
    match &b6 with | Zero | One end;
    match &b5 with | Zero | One end;
    match &b4 with | Zero | One end;
    match &b3 with | Zero | One end;
    match &b2 with | Zero | One end;
    match &b1 with | Zero | One end;
    match &b0 with | Zero | One end;
    simpl to_upper, to_lower, is_lower, is_upper, convert.from.byte in |- *;
    simpl in |- *;
    quod idem est.
Qed.

Module inversion. (* uppercasing.inversion *)

(* uppercasing.inversion.lowercasing *)
Theorem lowercasing : forall (c : Ascii), is_upper c = true -> to_upper (to_lower c) = c.
Proof.
  intros c h.
  let proof x := classification.exclusion &c.
  leibniz &h in &x.
  match (Bool.conjunction.identity (is_lower &c)) with | l _ end.
  leibniz &l in &x.
  leibniz (uppercasing.absorption &c) in |- *.
  ipso (uppercasing.invariance &c &x).
Qed.

End inversion. (* uppercasing.inversion *)

End uppercasing. (* uppercasing *)

Module lowercasing. (* lowercasing *)

(* lowercasing.invariance *)
Theorem invariance : forall (c : Ascii), is_upper c = false -> to_lower c = c.
Proof.
  intros c h.
  simpl to_lower in |- *.
  leibniz &h in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* lowercasing.idempotence *)
Theorem idempotence : forall (c : Ascii), to_lower (to_lower c) = to_lower c.
Proof.
  intros c.
  match &c with | introduction b end.
  match &b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | Zero | One end;
    match &b6 with | Zero | One end;
    match &b5 with | Zero | One end;
    match &b4 with | Zero | One end;
    match &b3 with | Zero | One end;
    match &b2 with | Zero | One end;
    match &b1 with | Zero | One end;
    match &b0 with | Zero | One end;
    simpl to_lower, is_upper, convert.from.byte in |- *;
    simpl in |- *;
    quod idem est.
Qed.

(* Turning a character upper case first changes nothing [to_lower] makes of it. *)
(* lowercasing.absorption *)
Theorem absorption : forall (c : Ascii), to_lower (to_upper c) = to_lower c.
Proof.
  intros c.
  match &c with | introduction b end.
  match &b with | introduction b7 b6 b5 b4 b3 b2 b1 b0 end.
  match &b7 with | Zero | One end;
    match &b6 with | Zero | One end;
    match &b5 with | Zero | One end;
    match &b4 with | Zero | One end;
    match &b3 with | Zero | One end;
    match &b2 with | Zero | One end;
    match &b1 with | Zero | One end;
    match &b0 with | Zero | One end;
    simpl to_lower, to_upper, is_upper, is_lower, convert.from.byte in |- *;
    simpl in |- *;
    quod idem est.
Qed.

Module inversion. (* lowercasing.inversion *)

(* lowercasing.inversion.uppercasing *)
Theorem uppercasing : forall (c : Ascii), is_lower c = true -> to_lower (to_upper c) = c.
Proof.
  intros c h.
  let proof x := classification.exclusion &c.
  leibniz &h in &x.
  match (Bool.conjunction.identity (is_upper &c)) with | _ r end.
  leibniz &r in &x.
  leibniz (lowercasing.absorption &c) in |- *.
  ipso (lowercasing.invariance &c &x).
Qed.

End inversion. (* lowercasing.inversion *)

End lowercasing. (* lowercasing *)

End Ascii. (* Ascii *)

Abbreviation Ascii := Ascii.T.

Export (notations) Ascii.

(* A character is written as a string of one character under its key,
 * ["A"%ac], and a closed one prints back so.
 *)
String Notation Ascii.T Ascii.convert.from.source_bytes Ascii.convert.into.source_bytes
  : jw_ascii_scope.

(* Where an [Ascii] is expected, a literal reads in this scope without its
 * [%ac].
 *)
Bind Scope jw_ascii_scope with Ascii.T.

(* Declared inside [Module Ascii], whose proofs use it; an instance declared
 * there is dropped at the module's [End], so it is announced again here.
 *)
Existing Instance Ascii.Ascii_ordered.
