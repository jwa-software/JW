(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.

Local Unset Elimination Schemes.

Module JsonError. (* JsonError *)

(* Why a text is not read as JSON: it ends too soon, holds a character that
 * cannot stand where it does, an escape RFC 8259 does not define, a surrogate
 * without its pair or a control character inside a string, or goes on after
 * its value. [OutOfFuel] is a reader that stops before it is done.
 *)
Inductive T : Type :=
  | UnexpectedEnd       : T
  | UnexpectedCharacter : T
  | InvalidEscape       : T
  | LoneSurrogate       : T
  | ControlCharacter    : T
  | TrailingInput       : T
  | OutOfFuel           : T.

Abbreviation JsonError := T.

(* [forall (P : JsonError -> Prop),
 *    P UnexpectedEnd -> P UnexpectedCharacter -> P InvalidEscape -> P LoneSurrogate ->
 *    P ControlCharacter -> P TrailingInput -> P OutOfFuel -> forall (e : JsonError), P e]
 *)
Definition induction
  : forall (P : JsonError -> Prop),
      P UnexpectedEnd ->
      P UnexpectedCharacter ->
      P InvalidEscape ->
      P LoneSurrogate ->
      P ControlCharacter ->
      P TrailingInput ->
      P OutOfFuel ->
      forall (e : JsonError), P e
  := fun (P : JsonError -> Prop)
      (unexpected_end : P UnexpectedEnd)
      (unexpected_character : P UnexpectedCharacter)
      (invalid_escape : P InvalidEscape)
      (lone_surrogate : P LoneSurrogate)
      (control_character : P ControlCharacter)
      (trailing_input : P TrailingInput)
      (out_of_fuel : P OutOfFuel)
      (e : JsonError) .
      match e with
      | UnexpectedEnd       => unexpected_end
      | UnexpectedCharacter => unexpected_character
      | InvalidEscape       => invalid_escape
      | LoneSurrogate       => lone_surrogate
      | ControlCharacter    => control_character
      | TrailingInput       => trailing_input
      | OutOfFuel           => out_of_fuel
      end.

End JsonError. (* JsonError *)

Abbreviation JsonError := JsonError.T.
