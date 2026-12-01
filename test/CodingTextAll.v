(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Coding.Text.All.

Definition coding_text_all_delivers_source_byte
  : SourceByte
  := SourceByte.x41.

Definition coding_text_all_delivers_source_byte_conversion_retraction
  : forall (b : Byte), SourceByte.convert.into.byte (SourceByte.convert.from.byte b) = b
  := SourceByte.conversion.byte.retraction.

Definition coding_text_all_delivers_source_byte_conversion_section
  : forall (s : SourceByte), SourceByte.convert.from.byte (SourceByte.convert.into.byte s) = s
  := SourceByte.conversion.byte.section.

Definition coding_text_all_delivers_source_byte_bytes_retraction
  : forall (l : List Byte), List.map SourceByte.convert.into.byte (List.map SourceByte.convert.from.byte l) = l
  := SourceByte.conversion.bytes.retraction.

Definition coding_text_all_computes_source_byte_convert_into_byte
  : SourceByte.convert.into.byte SourceByte.x41 = 0x41%byte
  := Identity.reflexivity _.

Definition coding_text_all_computes_source_byte_convert_from_byte
  : SourceByte.convert.from.byte 0xc3%byte = SourceByte.xc3
  := Identity.reflexivity _.

Definition coding_text_all_computes_source_byte_ends
  : SourceByte.convert.into.byte SourceByte.x00 = Byte.Zero
    /\ SourceByte.convert.from.byte 0xff%byte = SourceByte.xff
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition coding_text_all_delivers_ascii
  : Ascii
  := "A"%ac.

Definition coding_text_all_delivers_ascii_conversion_retraction
  : forall (b : Byte), Ascii.convert.into.byte (Ascii.convert.from.byte b) = b
  := Ascii.conversion.byte.retraction.

Definition coding_text_all_delivers_ascii_conversion_section
  : forall (c : Ascii), Ascii.convert.from.byte (Ascii.convert.into.byte c) = c
  := Ascii.conversion.byte.section.

Definition coding_text_all_delivers_ascii_source_bytes_section
  : forall (c : Ascii), Ascii.convert.from.source_bytes (Ascii.convert.into.source_bytes c) = Some c
  := Ascii.conversion.source_bytes.section.

Definition coding_text_all_reads_ascii_literal
  : Ascii.convert.into.byte "A"%ac = 0x41%byte
  := Identity.reflexivity _.

Definition coding_text_all_binds_ascii_scope
  : Ascii.convert.into.byte "z" = 0x7a%byte
  := Identity.reflexivity _.

Definition coding_text_all_reads_ascii_literal_quote
  : Ascii.convert.into.byte """"%ac = 0x22%byte
  := Identity.reflexivity _.

Fail Definition coding_text_all_refuses_ascii_literal_empty
  : Ascii
  := ""%ac.

Fail Definition coding_text_all_refuses_ascii_literal_long
  : Ascii
  := "ab"%ac.

Definition coding_text_all_decodes_ascii_latin1
  : Ascii.convert.from.source_bytes (SourceByte.xc3 :: SourceByte.xa9 :: [])%list
    = Some (Ascii.convert.from.byte 0xe9%byte)
  := Identity.reflexivity _.

Definition coding_text_all_encodes_ascii_latin1
  : Ascii.convert.into.source_bytes (Ascii.convert.from.byte 0xe9%byte)
    = (SourceByte.xc3 :: SourceByte.xa9 :: [])%list
  := Identity.reflexivity _.

Definition coding_text_all_refuses_ascii_beyond_latin1
  : Ascii.convert.from.source_bytes (SourceByte.xe2 :: SourceByte.x82 :: SourceByte.xac :: [])%list
    = None
  := Identity.reflexivity _.

Definition coding_text_all_refuses_ascii_malformed
  : Ascii.convert.from.source_bytes (SourceByte.xc3 :: SourceByte.x41 :: [])%list = None
  := Identity.reflexivity _.

Definition coding_text_all_delivers_ascii_code_injectivity
  : forall (x : Ascii) (y : Ascii), Ascii.code x = Ascii.code y -> x = y
  := @Ascii.conversion.code.injectivity.

Definition coding_text_all_delivers_ascii_order_transitivity
  : forall (x : Ascii) (y : Ascii) (z : Ascii), (x < y)%ac -> (y < z)%ac -> (x < z)%ac
  := @Ascii.order.strict.transitivity.

Definition coding_text_all_delivers_ascii_comparison_specification
  : forall (x : Ascii) (y : Ascii),
      (Ascii.compare x y = Comparison.Lt <-> (x < y)%ac)
      /\ (Ascii.compare x y = Comparison.Eq <-> x = y)
  := Ascii.comparison.specification.

Definition coding_text_all_delivers_ascii_comparison_antisymmetry
  : forall (x : Ascii) (y : Ascii),
      Ascii.compare x y = Comparison.transpose (Ascii.compare y x)
  := Ascii.comparison.antisymmetry.

Definition coding_text_all_delivers_ascii_comparable
  : forall (x : Ascii) (y : Ascii), (x < y)%ac \/ x = y \/ (y < x)%ac
  := Comparable.order.strict.trichotomy.

Definition coding_text_all_computes_ascii_code
  : Ascii.code "A"%ac = U8.convert.from.byte 0x41%byte
  := Identity.reflexivity _.

Definition coding_text_all_computes_ascii_compare
  : Ascii.compare "A"%ac "a"%ac = Comparison.Lt
    /\ Ascii.compare "a"%ac "a"%ac = Comparison.Eq
    /\ Ascii.compare "b"%ac "a"%ac = Comparison.Gt
  := conjoin (Identity.reflexivity _), (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Definition coding_text_all_computes_ascii_min
  : Ascii.min "z"%ac "0"%ac = "0"%ac
  := Identity.reflexivity _.

Definition coding_text_all_delivers_ascii_digit_specification
  : forall (c : Ascii),
      Ascii.is_digit c = true
      <-> (Ascii.convert.from.byte 0x30%byte <= c /\ c <= Ascii.convert.from.byte 0x39%byte)%ac
  := Ascii.classification.digit.specification.

Definition coding_text_all_delivers_ascii_upper_specification
  : forall (c : Ascii),
      Ascii.is_upper c = true
      <-> (Ascii.convert.from.byte 0x41%byte <= c /\ c <= Ascii.convert.from.byte 0x5a%byte)%ac
  := Ascii.classification.upper.specification.

Definition coding_text_all_delivers_ascii_lower_specification
  : forall (c : Ascii),
      Ascii.is_lower c = true
      <-> (Ascii.convert.from.byte 0x61%byte <= c /\ c <= Ascii.convert.from.byte 0x7a%byte)%ac
  := Ascii.classification.lower.specification.

Definition coding_text_all_delivers_ascii_letter_specification
  : forall (c : Ascii),
      Ascii.is_letter c = true <-> Ascii.is_upper c = true \/ Ascii.is_lower c = true
  := Ascii.classification.letter.specification.

Definition coding_text_all_delivers_ascii_whitespace_specification
  : forall (c : Ascii),
      Ascii.is_whitespace c = true
      <-> c = Ascii.convert.from.byte 0x20%byte
          \/ (Ascii.convert.from.byte 0x09%byte <= c /\ c <= Ascii.convert.from.byte 0x0d%byte)%ac
  := Ascii.classification.whitespace.specification.

Definition coding_text_all_delivers_ascii_exclusion
  : forall (c : Ascii), Bool.and (Ascii.is_upper c) (Ascii.is_lower c) = false
  := Ascii.classification.exclusion.

Definition coding_text_all_delivers_ascii_uppercasing_invariance
  : forall (c : Ascii), Ascii.is_lower c = false -> Ascii.to_upper c = c
  := Ascii.uppercasing.invariance.

Definition coding_text_all_delivers_ascii_uppercasing_idempotence
  : forall (c : Ascii), Ascii.to_upper (Ascii.to_upper c) = Ascii.to_upper c
  := Ascii.uppercasing.idempotence.

Definition coding_text_all_delivers_ascii_uppercasing_absorption
  : forall (c : Ascii), Ascii.to_upper (Ascii.to_lower c) = Ascii.to_upper c
  := Ascii.uppercasing.absorption.

Definition coding_text_all_delivers_ascii_uppercasing_inversion
  : forall (c : Ascii), Ascii.is_upper c = true -> Ascii.to_upper (Ascii.to_lower c) = c
  := Ascii.uppercasing.inversion.lowercasing.

Definition coding_text_all_delivers_ascii_lowercasing_invariance
  : forall (c : Ascii), Ascii.is_upper c = false -> Ascii.to_lower c = c
  := Ascii.lowercasing.invariance.

Definition coding_text_all_delivers_ascii_lowercasing_idempotence
  : forall (c : Ascii), Ascii.to_lower (Ascii.to_lower c) = Ascii.to_lower c
  := Ascii.lowercasing.idempotence.

Definition coding_text_all_delivers_ascii_lowercasing_absorption
  : forall (c : Ascii), Ascii.to_lower (Ascii.to_upper c) = Ascii.to_lower c
  := Ascii.lowercasing.absorption.

Definition coding_text_all_delivers_ascii_lowercasing_inversion
  : forall (c : Ascii), Ascii.is_lower c = true -> Ascii.to_lower (Ascii.to_upper c) = c
  := Ascii.lowercasing.inversion.uppercasing.

Definition coding_text_all_computes_ascii_classes
  : Ascii.is_digit "7"%ac = true
    /\ Ascii.is_digit "a"%ac = false
    /\ Ascii.is_whitespace " "%ac = true
    /\ Ascii.is_whitespace (Ascii.convert.from.byte 0x0a%byte) = true
  := conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _),
        (conjoin (Identity.reflexivity _), (Identity.reflexivity _))).

Definition coding_text_all_computes_ascii_latin1_letter
  : Ascii.is_letter (Ascii.convert.from.byte 0xe9%byte) = false
    /\ Ascii.to_upper (Ascii.convert.from.byte 0xe9%byte) = Ascii.convert.from.byte 0xe9%byte
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition coding_text_all_computes_ascii_case
  : Ascii.to_upper "a"%ac = "A"%ac
    /\ Ascii.to_upper "A"%ac = "A"%ac
    /\ Ascii.to_upper "1"%ac = "1"%ac
    /\ Ascii.to_lower "Q"%ac = "q"%ac
  := conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _),
        (conjoin (Identity.reflexivity _), (Identity.reflexivity _))).

Definition coding_text_all_delivers_ascii_str
  : AsciiStr
  := "abc"%a.

Definition coding_text_all_delivers_ascii_str_conversion_retraction
  : forall (l : List Ascii), AsciiStr.convert.into.list (AsciiStr.convert.from.list l) = l
  := AsciiStr.conversion.list.retraction.

Definition coding_text_all_delivers_ascii_str_conversion_section
  : forall (s : AsciiStr), AsciiStr.convert.from.list (AsciiStr.convert.into.list s) = s
  := AsciiStr.conversion.list.section.

Definition coding_text_all_delivers_ascii_str_source_bytes_section
  : forall (s : AsciiStr), AsciiStr.convert.from.source_bytes (AsciiStr.convert.into.source_bytes s) = Some s
  := AsciiStr.conversion.source_bytes.section.

Definition coding_text_all_delivers_ascii_str_concatenation_associativity
  : forall (s : AsciiStr) (t : AsciiStr) (u : AsciiStr), ((s ++ t) ++ u = s ++ (t ++ u))%a
  := AsciiStr.concatenation.associativity.

Definition coding_text_all_delivers_ascii_str_concatenation_identity
  : forall (s : AsciiStr), ((AsciiStr.empty ++ s = s) /\ (s ++ AsciiStr.empty = s))%a
  := AsciiStr.concatenation.identity.

Definition coding_text_all_delivers_ascii_str_length_additivity
  : forall (s : AsciiStr) (t : AsciiStr),
      AsciiStr.length (s ++ t)%a = (AsciiStr.length s + AsciiStr.length t)%n0
  := AsciiStr.length.additivity.over.concatenation.

Definition coding_text_all_delivers_ascii_str_uppercasing_length
  : forall (s : AsciiStr), AsciiStr.length (AsciiStr.to_upper s) = AsciiStr.length s
  := AsciiStr.uppercasing.preservation.length.

Definition coding_text_all_delivers_ascii_str_uppercasing_distributivity
  : forall (s : AsciiStr) (t : AsciiStr),
      (AsciiStr.to_upper (s ++ t) = AsciiStr.to_upper s ++ AsciiStr.to_upper t)%a
  := AsciiStr.uppercasing.distributivity.over.concatenation.

Definition coding_text_all_delivers_ascii_str_lowercasing_length
  : forall (s : AsciiStr), AsciiStr.length (AsciiStr.to_lower s) = AsciiStr.length s
  := AsciiStr.lowercasing.preservation.length.

Definition coding_text_all_delivers_ascii_str_lowercasing_distributivity
  : forall (s : AsciiStr) (t : AsciiStr),
      (AsciiStr.to_lower (s ++ t) = AsciiStr.to_lower s ++ AsciiStr.to_lower t)%a
  := AsciiStr.lowercasing.distributivity.over.concatenation.

Definition coding_text_all_computes_ascii_str_case
  : AsciiStr.to_upper "Hello, World"%a = "HELLO, WORLD"%a
    /\ AsciiStr.to_lower "Hello, World"%a = "hello, world"%a
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition coding_text_all_delivers_ascii_str_indexing_specification
  : forall (s : AsciiStr) (i : Nat0),
      (forsome (c : Ascii), AsciiStr.get s i = Some c) <-> (i < AsciiStr.length s)%n0
  := AsciiStr.indexing.specification.

Definition coding_text_all_delivers_ascii_str_indexing_left
  : forall (s : AsciiStr) (t : AsciiStr) (i : Nat0),
      (i < AsciiStr.length s)%n0 -> AsciiStr.get (s ++ t)%a i = AsciiStr.get s i
  := AsciiStr.indexing.left.invariance.

Definition coding_text_all_delivers_ascii_str_indexing_right
  : forall (s : AsciiStr) (t : AsciiStr) (i : Nat0),
      AsciiStr.get (s ++ t)%a (AsciiStr.length s + i)%n0 = AsciiStr.get t i
  := AsciiStr.indexing.right.translation.

Definition coding_text_all_delivers_ascii_str_substring_identity
  : forall (s : AsciiStr), AsciiStr.substring s Nat0.Zero (AsciiStr.length s) = s
  := AsciiStr.substring.identity.

Definition coding_text_all_delivers_ascii_str_substring_length
  : forall (s : AsciiStr) (start : Nat0) (len : Nat0),
      AsciiStr.length (AsciiStr.substring s start len)
      = Nat0.min len (Nat0.saturating_sub (AsciiStr.length s) start)
  := AsciiStr.substring.length.

Definition coding_text_all_computes_ascii_str_get
  : AsciiStr.get "abc"%a 1%n0 = Some "b"%ac
    /\ AsciiStr.get "abc"%a 3%n0 = None
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition coding_text_all_delivers_ascii_str_order_transitivity
  : forall (s : AsciiStr) (t : AsciiStr) (u : AsciiStr), (s < t -> t < u -> s < u)%a
  := @AsciiStr.order.strict.transitivity.

Definition coding_text_all_delivers_ascii_str_comparison_specification
  : forall (s : AsciiStr) (t : AsciiStr),
      (AsciiStr.compare s t = Comparison.Lt <-> (s < t)%a)
      /\ (AsciiStr.compare s t = Comparison.Eq <-> s = t)
  := AsciiStr.comparison.specification.

Definition coding_text_all_delivers_ascii_str_comparison_antisymmetry
  : forall (s : AsciiStr) (t : AsciiStr),
      AsciiStr.compare s t = Comparison.transpose (AsciiStr.compare t s)
  := AsciiStr.comparison.antisymmetry.

Definition coding_text_all_delivers_ascii_str_comparable
  : forall (s : AsciiStr) (t : AsciiStr),
      AsciiStr.LessThan s t \/ s = t \/ AsciiStr.LessThan t s
  := Comparable.order.strict.trichotomy.

Definition coding_text_all_computes_ascii_str_compare
  : AsciiStr.compare "Apple"%a "apple"%a = Comparison.Lt
    /\ AsciiStr.compare "apple"%a "apply"%a = Comparison.Lt
    /\ AsciiStr.compare "app"%a "apple"%a = Comparison.Lt
    /\ AsciiStr.compare "apple"%a "apple"%a = Comparison.Eq
    /\ AsciiStr.compare "b"%a "apple"%a = Comparison.Gt
  := conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _),
        (conjoin (Identity.reflexivity _),
          (conjoin (Identity.reflexivity _), (Identity.reflexivity _)))).

Definition coding_text_all_computes_ascii_str_min
  : AsciiStr.min "pear"%a "peach"%a = "peach"%a
  := Identity.reflexivity _.

Definition coding_text_all_computes_ascii_str_substring
  : AsciiStr.substring "Hello, World"%a 7%n0 5%n0 = "World"%a
    /\ AsciiStr.substring "abc"%a 2%n0 5%n0 = "c"%a
    /\ AsciiStr.substring "abc"%a 5%n0 1%n0 = ""%a
  := conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Definition coding_text_all_reads_ascii_str_literal
  : AsciiStr.convert.into.list "ab"%a = ("a"%ac :: "b"%ac :: [])%list
  := Identity.reflexivity _.

Definition coding_text_all_reads_ascii_str_literal_empty
  : ""%a = AsciiStr.empty
  := Identity.reflexivity _.

Definition coding_text_all_reads_ascii_str_literal_quote
  : AsciiStr.convert.into.list "a""b"%a = ("a"%ac :: """"%ac :: "b"%ac :: [])%list
  := Identity.reflexivity _.

Definition coding_text_all_binds_ascii_str_scope
  : AsciiStr.length "four" = 4%n0
  := Identity.reflexivity _.

Definition coding_text_all_computes_ascii_str_concatenation
  : ("ab" ++ "c")%a = "abc"%a
  := Identity.reflexivity _.

Definition coding_text_all_decodes_ascii_str_latin1
  : AsciiStr.convert.from.source_bytes
      (SourceByte.x68 :: SourceByte.xc3 :: SourceByte.xa9 :: SourceByte.x21 :: [])%list
    = Some (AsciiStr.convert.from.list ("h"%ac :: Ascii.convert.from.byte 0xe9%byte :: "!"%ac :: [])%list)
  := Identity.reflexivity _.

Definition coding_text_all_encodes_ascii_str_latin1
  : AsciiStr.convert.into.source_bytes (AsciiStr.convert.from.list ("h"%ac :: Ascii.convert.from.byte 0xe9%byte :: [])%list)
    = (SourceByte.x68 :: SourceByte.xc3 :: SourceByte.xa9 :: [])%list
  := Identity.reflexivity _.

Definition coding_text_all_refuses_ascii_str_beyond_latin1
  : AsciiStr.convert.from.source_bytes
      (SourceByte.x61 :: SourceByte.xe2 :: SourceByte.x82 :: SourceByte.xac :: [])%list
    = None
  := Identity.reflexivity _.

Definition coding_text_all_refuses_ascii_str_truncated
  : AsciiStr.convert.from.source_bytes (SourceByte.x61 :: SourceByte.xc3 :: [])%list = None
  := Identity.reflexivity _.

Definition coding_text_all_delivers_utf8
  : Utf8
  := "A"%utf8c.

Definition coding_text_all_delivers_utf8_bytes_section
  : forall (c : Utf8), Utf8.convert.from.bytes (Utf8.convert.into.bytes c) = Some c
  := Utf8.conversion.bytes.section.

Definition coding_text_all_delivers_utf8_bytes_inversion
  : forall (l : List Byte) (c : Utf8), Utf8.convert.from.bytes l = Some c -> Utf8.convert.into.bytes c = l
  := Utf8.conversion.bytes.inversion.

Definition coding_text_all_delivers_utf8_bytes_injectivity
  : forall (c : Utf8) (d : Utf8), Utf8.convert.into.bytes c = Utf8.convert.into.bytes d -> c = d
  := @Utf8.conversion.bytes.injectivity.

Definition coding_text_all_delivers_utf8_source_bytes_section
  : forall (c : Utf8), Utf8.convert.from.source_bytes (Utf8.convert.into.source_bytes c) = Some c
  := Utf8.conversion.source_bytes.section.

Definition coding_text_all_reads_utf8_literal
  : Utf8.convert.into.bytes "A"%utf8c = (0x41%byte :: [])%list
  := Identity.reflexivity _.

Definition coding_text_all_binds_utf8_scope
  : Utf8.convert.into.bytes "z" = (0x7a%byte :: [])%list
  := Identity.reflexivity _.

Definition coding_text_all_reads_utf8_literal_quote
  : Utf8.convert.into.bytes """"%utf8c = (0x22%byte :: [])%list
  := Identity.reflexivity _.

Fail Definition coding_text_all_refuses_utf8_literal_empty
  : Utf8
  := ""%utf8c.

Fail Definition coding_text_all_refuses_utf8_literal_long
  : Utf8
  := "ab"%utf8c.

Fail Definition coding_text_all_refuses_utf8_overlong_value
  : Utf8
  := Utf8.TwoBytes 0xc0%byte 0x80%byte I.

Definition coding_text_all_decodes_utf8_two_bytes
  : Utf8.convert.from.bytes (0xc3%byte :: 0xa9%byte :: [])%list
    = Some (Utf8.TwoBytes 0xc3%byte 0xa9%byte I)
  := Identity.reflexivity _.

Definition coding_text_all_decodes_utf8_three_bytes
  : Utf8.convert.from.bytes (0xe2%byte :: 0x82%byte :: 0xac%byte :: [])%list
    = Some (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte I)
  := Identity.reflexivity _.

Definition coding_text_all_decodes_utf8_four_bytes
  : Utf8.convert.from.bytes (0xf0%byte :: 0x9f%byte :: 0x98%byte :: 0x80%byte :: [])%list
    = Some (Utf8.FourBytes 0xf0%byte 0x9f%byte 0x98%byte 0x80%byte I)
  := Identity.reflexivity _.

Definition coding_text_all_decodes_utf8_last
  : Utf8.convert.from.bytes (0xf4%byte :: 0x8f%byte :: 0xbf%byte :: 0xbf%byte :: [])%list
    = Some (Utf8.FourBytes 0xf4%byte 0x8f%byte 0xbf%byte 0xbf%byte I)
  := Identity.reflexivity _.

Definition coding_text_all_decodes_utf8_source_bytes
  : Utf8.convert.from.source_bytes (SourceByte.xe2 :: SourceByte.x82 :: SourceByte.xac :: [])%list
    = Some (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte I)
  := Identity.reflexivity _.

Definition coding_text_all_encodes_utf8_source_bytes
  : Utf8.convert.into.source_bytes (Utf8.TwoBytes 0xc3%byte 0xa9%byte I)
    = (SourceByte.xc3 :: SourceByte.xa9 :: [])%list
  := Identity.reflexivity _.

Definition coding_text_all_refuses_utf8_overlong_two_bytes
  : Utf8.convert.from.bytes (0xc0%byte :: 0x80%byte :: [])%list = None
  := Identity.reflexivity _.

Definition coding_text_all_refuses_utf8_overlong_three_bytes
  : Utf8.convert.from.bytes (0xe0%byte :: 0x9f%byte :: 0xbf%byte :: [])%list = None
  := Identity.reflexivity _.

Definition coding_text_all_refuses_utf8_overlong_four_bytes
  : Utf8.convert.from.bytes (0xf0%byte :: 0x8f%byte :: 0xbf%byte :: 0xbf%byte :: [])%list = None
  := Identity.reflexivity _.

Definition coding_text_all_refuses_utf8_surrogate
  : Utf8.convert.from.bytes (0xed%byte :: 0xa0%byte :: 0x80%byte :: [])%list = None
  := Identity.reflexivity _.

Definition coding_text_all_refuses_utf8_beyond_last
  : Utf8.convert.from.bytes (0xf4%byte :: 0x90%byte :: 0x80%byte :: 0x80%byte :: [])%list = None
  := Identity.reflexivity _.

Definition coding_text_all_refuses_utf8_malformed
  : Utf8.convert.from.bytes (0xff%byte :: [])%list = None
  := Identity.reflexivity _.

Definition coding_text_all_refuses_utf8_lone_tail
  : Utf8.convert.from.bytes (0x80%byte :: [])%list = None
  := Identity.reflexivity _.

Definition coding_text_all_refuses_utf8_truncated
  : Utf8.convert.from.bytes (0xe2%byte :: 0x82%byte :: [])%list = None
  := Identity.reflexivity _.

Definition coding_text_all_refuses_utf8_two_characters
  : Utf8.convert.from.bytes (0x41%byte :: 0x42%byte :: [])%list = None
  := Identity.reflexivity _.

Definition coding_text_all_delivers_utf8_str
  : Utf8Str
  := "abc"%utf8.

Definition coding_text_all_delivers_utf8_str_conversion_retraction
  : forall (l : List Utf8), Utf8Str.convert.into.list (Utf8Str.convert.from.list l) = l
  := Utf8Str.conversion.list.retraction.

Definition coding_text_all_delivers_utf8_str_conversion_section
  : forall (s : Utf8Str), Utf8Str.convert.from.list (Utf8Str.convert.into.list s) = s
  := Utf8Str.conversion.list.section.

Definition coding_text_all_delivers_utf8_str_bytes_section
  : forall (s : Utf8Str), Utf8Str.convert.from.bytes (Utf8Str.convert.into.bytes s) = Some s
  := Utf8Str.conversion.bytes.section.

Definition coding_text_all_delivers_utf8_str_bytes_injectivity
  : forall (s : Utf8Str) (t : Utf8Str), Utf8Str.convert.into.bytes s = Utf8Str.convert.into.bytes t -> s = t
  := @Utf8Str.conversion.bytes.injectivity.

Definition coding_text_all_delivers_utf8_str_source_bytes_section
  : forall (s : Utf8Str), Utf8Str.convert.from.source_bytes (Utf8Str.convert.into.source_bytes s) = Some s
  := Utf8Str.conversion.source_bytes.section.

Definition coding_text_all_delivers_utf8_str_concatenation_associativity
  : forall (s : Utf8Str) (t : Utf8Str) (u : Utf8Str), ((s ++ t) ++ u = s ++ (t ++ u))%utf8
  := Utf8Str.concatenation.associativity.

Definition coding_text_all_delivers_utf8_str_concatenation_identity
  : forall (s : Utf8Str), ((Utf8Str.empty ++ s = s) /\ (s ++ Utf8Str.empty = s))%utf8
  := Utf8Str.concatenation.identity.

Definition coding_text_all_delivers_utf8_str_length_additivity
  : forall (s : Utf8Str) (t : Utf8Str),
      Utf8Str.length (s ++ t)%utf8 = (Utf8Str.length s + Utf8Str.length t)%n0
  := Utf8Str.length.additivity.over.concatenation.

Definition coding_text_all_reads_utf8_str_literal
  : Utf8Str.convert.into.list "ab"%utf8 = ("a"%utf8c :: "b"%utf8c :: [])%list
  := Identity.reflexivity _.

Definition coding_text_all_reads_utf8_str_literal_empty
  : ""%utf8 = Utf8Str.empty
  := Identity.reflexivity _.

Definition coding_text_all_reads_utf8_str_literal_quote
  : Utf8Str.convert.into.list "a""b"%utf8 = ("a"%utf8c :: """"%utf8c :: "b"%utf8c :: [])%list
  := Identity.reflexivity _.

Definition coding_text_all_binds_utf8_str_scope
  : Utf8Str.length "four" = 4%n0
  := Identity.reflexivity _.

Definition coding_text_all_computes_utf8_str_concatenation
  : ("ab" ++ "c")%utf8 = "abc"%utf8
  := Identity.reflexivity _.

Definition coding_text_all_decodes_utf8_str
  : Utf8Str.convert.from.bytes
      (0x68%byte :: 0xc3%byte :: 0xa9%byte :: 0xe2%byte :: 0x82%byte :: 0xac%byte
        :: 0xf0%byte :: 0x9f%byte :: 0x98%byte :: 0x80%byte :: [])%list
    = Some
        (Utf8Str.convert.from.list
          ("h"%utf8c
            :: Utf8.TwoBytes 0xc3%byte 0xa9%byte I
            :: Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte I
            :: Utf8.FourBytes 0xf0%byte 0x9f%byte 0x98%byte 0x80%byte I
            :: [])%list)
  := Identity.reflexivity _.

Definition coding_text_all_computes_utf8_str_length
  : Option.map Utf8Str.length
      (Utf8Str.convert.from.bytes
        (0xc3%byte :: 0xa9%byte :: 0xe2%byte :: 0x82%byte :: 0xac%byte :: [])%list)
    = Some 2%n0
  := Identity.reflexivity _.

Definition coding_text_all_decodes_utf8_str_source_bytes
  : Utf8Str.convert.from.source_bytes (SourceByte.x68 :: SourceByte.xc3 :: SourceByte.xa9 :: [])%list
    = Some (Utf8Str.convert.from.list ("h"%utf8c :: Utf8.TwoBytes 0xc3%byte 0xa9%byte I :: [])%list)
  := Identity.reflexivity _.

Definition coding_text_all_encodes_utf8_str
  : Utf8Str.convert.into.bytes (Utf8Str.convert.from.list ("h"%utf8c :: Utf8.TwoBytes 0xc3%byte 0xa9%byte I :: [])%list)
    = (0x68%byte :: 0xc3%byte :: 0xa9%byte :: [])%list
  := Identity.reflexivity _.

Definition coding_text_all_refuses_utf8_str_truncated
  : Utf8Str.convert.from.bytes (0x61%byte :: 0xe2%byte :: 0x82%byte :: [])%list = None
  := Identity.reflexivity _.

Definition coding_text_all_refuses_utf8_str_surrogate
  : Utf8Str.convert.from.bytes (0x61%byte :: 0xed%byte :: 0xa0%byte :: 0x80%byte :: [])%list = None
  := Identity.reflexivity _.

Definition coding_text_all_refuses_utf8_str_overlong
  : Utf8Str.convert.from.bytes (0xc0%byte :: 0x80%byte :: 0x61%byte :: [])%list = None
  := Identity.reflexivity _.

Definition coding_text_all_delivers_utf8_ascii_retraction
  : forall (a : Ascii), Utf8.convert.into.ascii (Utf8.convert.from.ascii a) = Some a
  := Utf8.conversion.ascii.retraction.

Definition coding_text_all_delivers_utf8_ascii_inversion
  : forall (c : Utf8) (a : Ascii), Utf8.convert.into.ascii c = Some a -> Utf8.convert.from.ascii a = c
  := Utf8.conversion.ascii.inversion.

Definition coding_text_all_computes_utf8_convert_from_ascii
  : Utf8.convert.from.ascii "A"%ac = "A"%utf8c
    /\ Utf8.convert.from.ascii (Ascii.convert.from.byte 0xe9%byte) = Utf8.TwoBytes 0xc3%byte 0xa9%byte I
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition coding_text_all_computes_utf8_convert_into_ascii
  : Utf8.convert.into.ascii "A"%utf8c = Some "A"%ac
    /\ Utf8.convert.into.ascii (Utf8.TwoBytes 0xc3%byte 0xa9%byte I) = Some (Ascii.convert.from.byte 0xe9%byte)
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition coding_text_all_refuses_utf8_convert_into_ascii_beyond_latin1
  : Utf8.convert.into.ascii (Utf8.TwoBytes 0xc4%byte 0x80%byte I) = None
    /\ Utf8.convert.into.ascii (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte I) = None
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition coding_text_all_delivers_utf8_str_ascii_retraction
  : forall (s : AsciiStr), Utf8Str.convert.into.ascii_str (Utf8Str.convert.from.ascii_str s) = Some s
  := Utf8Str.conversion.ascii.retraction.

Definition coding_text_all_delivers_utf8_str_ascii_inversion
  : forall (t : Utf8Str) (s : AsciiStr),
      Utf8Str.convert.into.ascii_str t = Some s -> Utf8Str.convert.from.ascii_str s = t
  := Utf8Str.conversion.ascii.inversion.

Definition coding_text_all_delivers_utf8_str_ascii_length
  : forall (s : AsciiStr), Utf8Str.length (Utf8Str.convert.from.ascii_str s) = AsciiStr.length s
  := Utf8Str.conversion.ascii.preservation.length.

Definition coding_text_all_computes_utf8_str_convert_from_ascii_str
  : Utf8Str.convert.from.ascii_str "ab"%a = "ab"%utf8
    /\ Utf8Str.convert.from.ascii_str (AsciiStr.convert.from.list ("h"%ac :: Ascii.convert.from.byte 0xe9%byte :: [])%list)
      = Utf8Str.convert.from.list ("h"%utf8c :: Utf8.TwoBytes 0xc3%byte 0xa9%byte I :: [])%list
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition coding_text_all_computes_utf8_str_convert_into_ascii_str
  : Utf8Str.convert.into.ascii_str
      (Utf8Str.convert.from.list ("h"%utf8c :: Utf8.TwoBytes 0xc3%byte 0xa9%byte I :: [])%list)
    = Some (AsciiStr.convert.from.list ("h"%ac :: Ascii.convert.from.byte 0xe9%byte :: [])%list)
  := Identity.reflexivity _.

Definition coding_text_all_refuses_utf8_str_convert_into_ascii_str_beyond_latin1
  : Utf8Str.convert.into.ascii_str
      (Utf8Str.convert.from.list ("a"%utf8c :: Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte I :: [])%list)
    = None
  := Identity.reflexivity _.

Definition coding_text_all_delivers_utf8_code_encoding
  : forall (c : Utf8), Utf8.encode (Utf8.code c) = Utf8.convert.into.bytes c
  := Utf8.conversion.code.encoding.

Definition coding_text_all_delivers_utf8_code_decoding
  : forall (u : U32), ~ (Utf8.encode u = []%list) -> Utf8.decode (Utf8.encode u) = u
  := Utf8.conversion.code.decoding.

Definition coding_text_all_delivers_utf8_code_section
  : forall (c : Utf8), Utf8.convert.from.code (Utf8.code c) = Some c
  := Utf8.conversion.code.section.

Definition coding_text_all_delivers_utf8_code_inversion
  : forall (u : U32) (c : Utf8), Utf8.convert.from.code u = Some c -> Utf8.code c = u
  := Utf8.conversion.code.inversion.

Definition coding_text_all_delivers_utf8_code_injectivity
  : forall (c : Utf8) (d : Utf8), Utf8.code c = Utf8.code d -> c = d
  := @Utf8.conversion.code.injectivity.

Definition coding_text_all_computes_utf8_code
  : Utf8.code "A"%utf8c = 0x41%u32
    /\ Utf8.code (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte I) = 0x20ac%u32
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition coding_text_all_computes_utf8_code_last
  : Utf8.code (Utf8.FourBytes 0xf4%byte 0x8f%byte 0xbf%byte 0xbf%byte I) = 0x10ffff%u32
  := Identity.reflexivity _.

Definition coding_text_all_computes_utf8_convert_from_code
  : Utf8.convert.from.code 0x41%u32 = Some "A"%utf8c
    /\ Utf8.convert.from.code 0x20ac%u32 = Some (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte I)
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition coding_text_all_computes_utf8_code_round_trip_last
  : Option.map Utf8.code (Utf8.convert.from.code 0x10ffff%u32) = Some 0x10ffff%u32
  := Identity.reflexivity _.

Definition coding_text_all_refuses_utf8_convert_from_code_surrogate
  : Utf8.convert.from.code 0xd800%u32 = None /\ Utf8.convert.from.code 0xdfff%u32 = None
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition coding_text_all_refuses_utf8_convert_from_code_beyond_last
  : Utf8.convert.from.code 0x110000%u32 = None /\ Utf8.convert.from.code 0xffffffff%u32 = None
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition coding_text_all_delivers_utf8_order_transitivity
  : forall (x : Utf8) (y : Utf8) (z : Utf8), (x < y)%utf8c -> (y < z)%utf8c -> (x < z)%utf8c
  := @Utf8.order.strict.transitivity.

Definition coding_text_all_delivers_utf8_comparison_specification
  : forall (x : Utf8) (y : Utf8),
      (Utf8.compare x y = Comparison.Lt <-> (x < y)%utf8c)
      /\ (Utf8.compare x y = Comparison.Eq <-> x = y)
  := Utf8.comparison.specification.

Definition coding_text_all_delivers_utf8_comparison_antisymmetry
  : forall (x : Utf8) (y : Utf8), Utf8.compare x y = Comparison.transpose (Utf8.compare y x)
  := Utf8.comparison.antisymmetry.

Definition coding_text_all_delivers_utf8_comparable
  : forall (x : Utf8) (y : Utf8), (x < y)%utf8c \/ x = y \/ (y < x)%utf8c
  := Comparable.order.strict.trichotomy.

Definition coding_text_all_computes_utf8_compare
  : Utf8.compare "A"%utf8c "a"%utf8c = Comparison.Lt
    /\ Utf8.compare "a"%utf8c "a"%utf8c = Comparison.Eq
    /\ Utf8.compare (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte I) "a"%utf8c = Comparison.Gt
  := conjoin (Identity.reflexivity _), (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Definition coding_text_all_computes_utf8_min
  : Utf8.min "z"%utf8c "0"%utf8c = "0"%utf8c
  := Identity.reflexivity _.

Definition coding_text_all_delivers_utf8_digit_specification
  : forall (c : Utf8),
      Utf8.is_digit c = true
      <-> (Utf8.OneByte 0x30%byte I <= c /\ c <= Utf8.OneByte 0x39%byte I)%utf8c
  := Utf8.classification.digit.specification.

Definition coding_text_all_delivers_utf8_upper_specification
  : forall (c : Utf8),
      Utf8.is_upper c = true
      <-> (Utf8.OneByte 0x41%byte I <= c /\ c <= Utf8.OneByte 0x5a%byte I)%utf8c
  := Utf8.classification.upper.specification.

Definition coding_text_all_delivers_utf8_lower_specification
  : forall (c : Utf8),
      Utf8.is_lower c = true
      <-> (Utf8.OneByte 0x61%byte I <= c /\ c <= Utf8.OneByte 0x7a%byte I)%utf8c
  := Utf8.classification.lower.specification.

Definition coding_text_all_delivers_utf8_letter_specification
  : forall (c : Utf8),
      Utf8.is_letter c = true <-> Utf8.is_upper c = true \/ Utf8.is_lower c = true
  := Utf8.classification.letter.specification.

Definition coding_text_all_delivers_utf8_whitespace_specification
  : forall (c : Utf8),
      Utf8.is_whitespace c = true
      <-> c = Utf8.OneByte 0x20%byte I
        \/ (Utf8.OneByte 0x09%byte I <= c /\ c <= Utf8.OneByte 0x0d%byte I)%utf8c
  := Utf8.classification.whitespace.specification.

Definition coding_text_all_delivers_utf8_exclusion
  : forall (c : Utf8), Bool.and (Utf8.is_upper c) (Utf8.is_lower c) = false
  := Utf8.classification.exclusion.

Definition coding_text_all_delivers_utf8_ascii_classification_upper
  : forall (a : Ascii), Utf8.is_upper (Utf8.convert.from.ascii a) = Ascii.is_upper a
  := Utf8.conversion.ascii.classification.upper.

Definition coding_text_all_delivers_utf8_ascii_classification_lower
  : forall (a : Ascii), Utf8.is_lower (Utf8.convert.from.ascii a) = Ascii.is_lower a
  := Utf8.conversion.ascii.classification.lower.

Definition coding_text_all_delivers_utf8_ascii_uppercasing
  : forall (a : Ascii), Utf8.to_upper (Utf8.convert.from.ascii a) = Utf8.convert.from.ascii (Ascii.to_upper a)
  := Utf8.conversion.ascii.uppercasing.

Definition coding_text_all_delivers_utf8_ascii_lowercasing
  : forall (a : Ascii), Utf8.to_lower (Utf8.convert.from.ascii a) = Utf8.convert.from.ascii (Ascii.to_lower a)
  := Utf8.conversion.ascii.lowercasing.

Definition coding_text_all_delivers_utf8_uppercasing_invariance
  : forall (c : Utf8), Utf8.is_lower c = false -> Utf8.to_upper c = c
  := Utf8.uppercasing.invariance.

Definition coding_text_all_delivers_utf8_uppercasing_idempotence
  : forall (c : Utf8), Utf8.to_upper (Utf8.to_upper c) = Utf8.to_upper c
  := Utf8.uppercasing.idempotence.

Definition coding_text_all_delivers_utf8_uppercasing_absorption
  : forall (c : Utf8), Utf8.to_upper (Utf8.to_lower c) = Utf8.to_upper c
  := Utf8.uppercasing.absorption.

Definition coding_text_all_delivers_utf8_uppercasing_inversion
  : forall (c : Utf8), Utf8.is_upper c = true -> Utf8.to_upper (Utf8.to_lower c) = c
  := Utf8.uppercasing.inversion.lowercasing.

Definition coding_text_all_delivers_utf8_lowercasing_invariance
  : forall (c : Utf8), Utf8.is_upper c = false -> Utf8.to_lower c = c
  := Utf8.lowercasing.invariance.

Definition coding_text_all_delivers_utf8_lowercasing_idempotence
  : forall (c : Utf8), Utf8.to_lower (Utf8.to_lower c) = Utf8.to_lower c
  := Utf8.lowercasing.idempotence.

Definition coding_text_all_delivers_utf8_lowercasing_absorption
  : forall (c : Utf8), Utf8.to_lower (Utf8.to_upper c) = Utf8.to_lower c
  := Utf8.lowercasing.absorption.

Definition coding_text_all_delivers_utf8_lowercasing_inversion
  : forall (c : Utf8), Utf8.is_lower c = true -> Utf8.to_lower (Utf8.to_upper c) = c
  := Utf8.lowercasing.inversion.uppercasing.

Definition coding_text_all_computes_utf8_classes
  : Utf8.is_digit "7"%utf8c = true
    /\ Utf8.is_digit "a"%utf8c = false
    /\ Utf8.is_whitespace " "%utf8c = true
    /\ Utf8.is_letter (Utf8.TwoBytes 0xc3%byte 0xa9%byte I) = false
  := conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _),
        (conjoin (Identity.reflexivity _), (Identity.reflexivity _))).

Definition coding_text_all_computes_utf8_case
  : Utf8.to_upper "a"%utf8c = "A"%utf8c
    /\ Utf8.to_upper "1"%utf8c = "1"%utf8c
    /\ Utf8.to_lower "Q"%utf8c = "q"%utf8c
  := conjoin (Identity.reflexivity _), (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Definition coding_text_all_computes_utf8_case_beyond_ascii
  : Utf8.to_upper (Utf8.TwoBytes 0xc3%byte 0xa9%byte I) = Utf8.TwoBytes 0xc3%byte 0xa9%byte I
    /\ Utf8.to_lower (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte I)
      = Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte I
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition coding_text_all_delivers_utf8_str_uppercasing_length
  : forall (s : Utf8Str), Utf8Str.length (Utf8Str.to_upper s) = Utf8Str.length s
  := Utf8Str.uppercasing.preservation.length.

Definition coding_text_all_delivers_utf8_str_uppercasing_distributivity
  : forall (s : Utf8Str) (t : Utf8Str),
      (Utf8Str.to_upper (s ++ t) = Utf8Str.to_upper s ++ Utf8Str.to_upper t)%utf8
  := Utf8Str.uppercasing.distributivity.over.concatenation.

Definition coding_text_all_delivers_utf8_str_lowercasing_length
  : forall (s : Utf8Str), Utf8Str.length (Utf8Str.to_lower s) = Utf8Str.length s
  := Utf8Str.lowercasing.preservation.length.

Definition coding_text_all_delivers_utf8_str_lowercasing_distributivity
  : forall (s : Utf8Str) (t : Utf8Str),
      (Utf8Str.to_lower (s ++ t) = Utf8Str.to_lower s ++ Utf8Str.to_lower t)%utf8
  := Utf8Str.lowercasing.distributivity.over.concatenation.

Definition coding_text_all_computes_utf8_str_case
  : Utf8Str.to_upper "Hello, World"%utf8 = "HELLO, WORLD"%utf8
    /\ Utf8Str.to_lower "Hello, World"%utf8 = "hello, world"%utf8
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition coding_text_all_computes_utf8_str_case_beyond_ascii
  : Utf8Str.to_upper
      (Utf8Str.convert.from.list ("a"%utf8c :: Utf8.TwoBytes 0xc3%byte 0xa9%byte I :: [])%list)
    = Utf8Str.convert.from.list ("A"%utf8c :: Utf8.TwoBytes 0xc3%byte 0xa9%byte I :: [])%list
  := Identity.reflexivity _.

Definition coding_text_all_delivers_utf8_str_indexing_specification
  : forall (s : Utf8Str) (i : Nat0),
      (forsome (c : Utf8), Utf8Str.get s i = Some c) <-> (i < Utf8Str.length s)%n0
  := Utf8Str.indexing.specification.

Definition coding_text_all_delivers_utf8_str_indexing_left
  : forall (s : Utf8Str) (t : Utf8Str) (i : Nat0),
      (i < Utf8Str.length s)%n0 -> Utf8Str.get (s ++ t)%utf8 i = Utf8Str.get s i
  := Utf8Str.indexing.left.invariance.

Definition coding_text_all_delivers_utf8_str_indexing_right
  : forall (s : Utf8Str) (t : Utf8Str) (i : Nat0),
      Utf8Str.get (s ++ t)%utf8 (Utf8Str.length s + i)%n0 = Utf8Str.get t i
  := Utf8Str.indexing.right.translation.

Definition coding_text_all_delivers_utf8_str_substring_identity
  : forall (s : Utf8Str), Utf8Str.substring s Nat0.Zero (Utf8Str.length s) = s
  := Utf8Str.substring.identity.

Definition coding_text_all_delivers_utf8_str_substring_length
  : forall (s : Utf8Str) (start : Nat0) (len : Nat0),
      Utf8Str.length (Utf8Str.substring s start len)
      = Nat0.min len (Nat0.saturating_sub (Utf8Str.length s) start)
  := Utf8Str.substring.length.

Definition coding_text_all_computes_utf8_str_get
  : Utf8Str.get
      (Utf8Str.convert.from.list
        ("a"%utf8c :: Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte I :: "b"%utf8c :: [])%list)
      2%n0
    = Some "b"%utf8c
    /\ Utf8Str.get "abc"%utf8 3%n0 = None
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition coding_text_all_computes_utf8_str_substring
  : Utf8Str.substring "Hello, World"%utf8 7%n0 5%n0 = "World"%utf8
    /\ Utf8Str.substring
        (Utf8Str.convert.from.list
          ("a"%utf8c :: Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte I :: "b"%utf8c :: [])%list)
        1%n0 1%n0
      = Utf8Str.convert.from.list (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte I :: [])%list
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition coding_text_all_delivers_utf8_str_order_transitivity
  : forall (s : Utf8Str) (t : Utf8Str) (u : Utf8Str), (s < t -> t < u -> s < u)%utf8
  := @Utf8Str.order.strict.transitivity.

Definition coding_text_all_delivers_utf8_str_comparison_specification
  : forall (s : Utf8Str) (t : Utf8Str),
      (Utf8Str.compare s t = Comparison.Lt <-> (s < t)%utf8)
      /\ (Utf8Str.compare s t = Comparison.Eq <-> s = t)
  := Utf8Str.comparison.specification.

Definition coding_text_all_delivers_utf8_str_comparison_antisymmetry
  : forall (s : Utf8Str) (t : Utf8Str),
      Utf8Str.compare s t = Comparison.transpose (Utf8Str.compare t s)
  := Utf8Str.comparison.antisymmetry.

Definition coding_text_all_delivers_utf8_str_comparable
  : forall (s : Utf8Str) (t : Utf8Str), (s < t)%utf8 \/ s = t \/ (t < s)%utf8
  := Comparable.order.strict.trichotomy.

Definition coding_text_all_computes_utf8_str_compare
  : Utf8Str.compare "Apple"%utf8 "apple"%utf8 = Comparison.Lt
    /\ Utf8Str.compare "app"%utf8 "apple"%utf8 = Comparison.Lt
    /\ Utf8Str.compare "apple"%utf8 "apple"%utf8 = Comparison.Eq
    /\ Utf8Str.compare
        (Utf8Str.convert.from.list (Utf8.ThreeBytes 0xe2%byte 0x82%byte 0xac%byte I :: [])%list)
        "z"%utf8
      = Comparison.Gt
  := conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _),
        (conjoin (Identity.reflexivity _), (Identity.reflexivity _))).

Definition coding_text_all_computes_utf8_str_min
  : Utf8Str.min "pear"%utf8 "peach"%utf8 = "peach"%utf8
  := Identity.reflexivity _.
