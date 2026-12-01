(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Guards [JW.Coding.Serialization.All] by importing that umbrella and nothing
 * else, so anything it fails to re-export is a build failure here.
 *)
From JW Require Import Coding.Serialization.All.

Definition coding_serialization_all_delivers_json
  : Json
  := Json.Null.

Definition coding_serialization_all_computes_json_is_null
  : Json.is_null Json.Null = true
  := Identity.reflexivity _.

Definition coding_serialization_all_delivers_json_reading
  : Utf8Str -> Result Json (Product Json.Error Nat0)
  := Json.convert.from.utf8_str.

Definition coding_serialization_all_delivers_json_writing
  : Json -> Utf8Str
  := Json.convert.into.utf8_str.

Definition coding_serialization_all_computes_json_round_trip
  : Json.convert.from.utf8_str (Json.convert.into.utf8_str Json.Null) = Result.Ok Json.Null
  := Identity.reflexivity _.
