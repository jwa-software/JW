(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Coding.Machine.Bit.
From JW Require Import Coding.Machine.Byte.
From JW Require Import Coding.Machine.Unsigned.U32.
From JW Require Import Coding.Text.Utf8.
From JW Require Import Core.All.
From JW Require Import Relation.Accessible.
From JW Require Import Relation.Induced.
From JW Require Import Relation.Induction.
From JW Require Import Relation.WF.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Tactics.Witness.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Collection.List.
From JW Require Import Types.Collection.Map.
From JW Require Import Types.Former.Coproduct.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Former.Product.
From JW Require Import Types.Former.Result.
From JW Require Import Types.Former.Sigma.
From JW Require Import Types.Literal.Literal.
From JW Require Import Types.Number.Binary.Bin.
From JW Require Import Types.Number.Binary.Bin0.
From JW Require Import Types.Number.Binary.SignedBin.
From JW Require Import Types.Number.Nat.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Typeclass.Comparable.
From JW Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Module Json. (* Json *)

(* A JSON value. A number [Number m x] is the exact decimal [m] times ten
 * to the power [x], so one value has several terms. An object lists its
 * members in order and may repeat a name.
 *)
Inductive T : Type :=
  | Null    : T
  | Boolean : Bool -> T
  | Number  : SignedBin -> SignedBin -> T
  | String  : Utf8.String -> T
  | Array   : List T -> T
  | Object  : List (Utf8.String * T) -> T.

Abbreviation Json := T.

Local Open Scope jw_list_scope.

(* The eliminator that [match ... per] takes, written out. An array's step
 * takes [P] of every element and an object's step [P] of every member's
 * value, each as one [List.All] stated right after the list.
 *)
Definition induction
  : forall (P : Json -> Prop),
      P Json.Null ->
      (forall (b : Bool), P (Json.Boolean b)) ->
      (forall (mantissa : SignedBin) (exponent : SignedBin),
        P (Json.Number mantissa exponent)) ->
      (forall (s : Utf8.String), P (Json.String s)) ->
      (forall (l : List Json), List.All P l -> P (Json.Array l)) ->
      (forall (l : List (Utf8.String * Json)),
        List.All (fun (p : Utf8.String * Json) . P (Product.second p)) l -> P (Json.Object l)) ->
      (forall (j : Json), P j)
  := fun (P : Json -> Prop) (null : P Json.Null)
      (boolean : forall (b : Bool), P (Json.Boolean b))
      (number : forall (mantissa : SignedBin) (exponent : SignedBin),
        P (Json.Number mantissa exponent))
      (string : forall (s : Utf8.String), P (Json.String s))
      (array : forall (l : List Json), List.All P l -> P (Json.Array l))
      (object : forall (l : List (Utf8.String * Json)),
        List.All (fun (p : Utf8.String * Json) . P (Product.second p)) l -> P (Json.Object l)) .
      fix go (j : Json) : P j :=
        match j with
        | Json.Null                     => null
        | Json.Boolean b                => boolean b
        | Json.Number mantissa exponent => number mantissa exponent
        | Json.String s                 => string s
        | Json.Array l                  =>
            array l
              ((fix all (l : List Json) : List.All P l :=
                  match l with
                  | []      => I
                  | a :: l' => Conjunction.introduction (go a) (all l')
                  end) l)
        | Json.Object l                 =>
            object l
              ((fix all (l : List (Utf8.String * Json))
                  : List.All (fun (p : Utf8.String * Json) . P (Product.second p)) l :=
                  match l with
                  | []      => I
                  | p :: l' =>
                      Conjunction.introduction
                        (match p as q return P (Product.second q) with
                          | Product.introduction _ v => go v
                          end)
                        (all l')
                  end) l)
        end.

(* [Json -> Bool] *)
Definition is_null := fun (j : Json) .
  match j with
  | Json.Null => true
  | _         => false
  end.

(* [Json -> Bool] *)
Definition is_boolean := fun (j : Json) .
  match j with
  | Json.Boolean _ => true
  | _              => false
  end.

(* [Json -> Bool] *)
Definition is_number := fun (j : Json) .
  match j with
  | Json.Number _ _ => true
  | _               => false
  end.

(* [Json -> Bool] *)
Definition is_string := fun (j : Json) .
  match j with
  | Json.String _ => true
  | _             => false
  end.

(* [Json -> Bool] *)
Definition is_array := fun (j : Json) .
  match j with
  | Json.Array _ => true
  | _            => false
  end.

(* [Json -> Bool] *)
Definition is_object := fun (j : Json) .
  match j with
  | Json.Object _ => true
  | _             => false
  end.

(* [Json -> Option Bool] *)
Definition boolean := fun (j : Json) .
  match j with
  | Json.Boolean b => Some b
  | _              => None
  end.

(* The mantissa first, the exponent of ten second. *)
(* [Json -> Option (SignedBin * SignedBin)] *)
Definition number := fun (j : Json) .
  match j with
  | Json.Number mantissa exponent => Some (mantissa, exponent)%prod
  | _                             => None
  end.

(* [Json -> Option Utf8.String] *)
Definition string := fun (j : Json) .
  match j with
  | Json.String s => Some s
  | _             => None
  end.

(* [Json -> Option (List Json)] *)
Definition array := fun (j : Json) .
  match j with
  | Json.Array l => Some l
  | _            => None
  end.

(* [Json -> Option (List (Utf8.String * Json))] *)
Definition object := fun (j : Json) .
  match j with
  | Json.Object l => Some l
  | _             => None
  end.

(* The value of the member named [name], [None] when no member has the name
 * or [j] is no object. The members are read from the right, so that of two
 * members with one name the later one stands.
 *)
(* [Utf8.String -> Json -> Option Json] *)
Definition member := fun (name : Utf8.String) (j : Json) .
  match j with
  | Json.Object l =>
      List.fold_right
        (fun (p : Utf8.String * Json) (later : Option Json) .
          match later with
          | Some _ => later
          | None   =>
              match Utf8.String.equal_to name (Product.first p) with
              | true  => Some (Product.second p)
              | false => None
              end
          end)
        None l
  | _             => None
  end.

(* One step of a path: the member of an object with a name, or the element
 * of an array at an index counted from 0.
 *)
Module Selector. (* Selector *)

Inductive T : Type :=
  | Name  : Utf8.String -> T
  | Index : Nat0 -> T.

Abbreviation Selector := T.

(* [forall (P : Selector -> Prop),
 *   (forall (name : Utf8.String), P (Name name)) -> (forall (index : Nat0), P (Index index)) ->
 *   forall (s : Selector), P s]
 *)
Definition induction
  : forall (P : Selector -> Prop),
      (forall (name : Utf8.String), P (Selector.Name name)) ->
      (forall (index : Nat0), P (Selector.Index index)) ->
      forall (s : Selector), P s
  := fun (P : Selector -> Prop)
      (by_name : forall (name : Utf8.String), P (Selector.Name name))
      (by_index : forall (index : Nat0), P (Selector.Index index))
      (s : Selector) .
      match s with
      | Selector.Name name   => by_name name
      | Selector.Index index => by_index index
      end.

End Selector. (* Selector *)

Abbreviation Selector := Selector.T.

(* A path from a value down to one of its parts, a selector per step. *)
Abbreviation Path := (List Selector).

(* The part one selector picks: a member by [member], an element by
 * [List.nth]; [None] when the value has no such part.
 *)
(* [Selector -> Json -> Option Json] *)
Definition child := fun (s : Selector) (j : Json) .
  match s with
  | Selector.Name name   => member name j
  | Selector.Index index =>
      match j with
      | Json.Array l => List.nth l index
      | _            => None
      end
  end.

(* The part a path picks, one [child] per step; [None] as soon as a step
 * finds nothing.
 *)
(* [Path -> Json -> Option Json] *)
Fixpoint select (p : Path) (j : Json) : Option Json :=
  match p with
  | []      => Some j
  | s :: p' =>
      match child s j with
      | Some k => select p' k
      | None   => None
      end
  end.

(* The same term, not the same value: a number in two forms differs from
 * itself, and so does an object from the same members in another order.
 *)
(* [Json -> Json -> Bool] *)
Fixpoint equal_to (j : Json) (k : Json) : Bool :=
  match j, k with
  | Json.Null,         Json.Null         => true
  | Json.Boolean b1,   Json.Boolean b2   => Bool.equal_to b1 b2
  | Json.Number m1 x1, Json.Number m2 x2 => (SignedBin.equal_to m1 m2 && SignedBin.equal_to x1 x2)%bool
  | Json.String s1,    Json.String s2    => Utf8.String.equal_to s1 s2
  | Json.Array l1,     Json.Array l2     => List.equal_to equal_to l1 l2
  | Json.Object l1,    Json.Object l2    =>
      List.equal_to (Product.equal_to (Utf8.String.equal_to, equal_to)%prod) l1 l2
  | _,                 _                 => false
  end.

Local Open Scope jw_bit_scope.

(* [c] as RFC 8259 asks a character of a string to be written: the quotation
 * mark, the reverse solidus and the control characters U+0000 to U+001F
 * escaped, the five that have a short form by it and the others as [\u00xx],
 * and every other character as it is.
 *)
(* [Utf8 -> Utf8.String] *)
Definition escape := fun (c : Utf8) .
  match c with
  | Utf8.OneByte (Byte.introduction 0 0 1 0 0 0 1 0) _ => "\"""%utf8
  | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) _ => "\\"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 0 0 0) _ => "\b"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 0 0 1) _ => "\t"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 0 1 0) _ => "\n"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 1 0 0) _ => "\f"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 1 0 1) _ => "\r"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 0 0 0) _ => "\u0000"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 0 0 1) _ => "\u0001"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 0 1 0) _ => "\u0002"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 0 1 1) _ => "\u0003"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 1 0 0) _ => "\u0004"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 1 0 1) _ => "\u0005"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 1 1 0) _ => "\u0006"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 1 1 1) _ => "\u0007"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 0 1 1) _ => "\u000b"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 1 1 0) _ => "\u000e"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 1 1 1) _ => "\u000f"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 0 0 0) _ => "\u0010"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 0 0 1) _ => "\u0011"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 0 1 0) _ => "\u0012"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 0 1 1) _ => "\u0013"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 1 0 0) _ => "\u0014"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 1 0 1) _ => "\u0015"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 1 1 0) _ => "\u0016"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 1 1 1) _ => "\u0017"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 0 0 0) _ => "\u0018"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 0 0 1) _ => "\u0019"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 0 1 0) _ => "\u001a"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 0 1 1) _ => "\u001b"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 1 0 0) _ => "\u001c"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 1 0 1) _ => "\u001d"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 1 1 0) _ => "\u001e"%utf8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 1 1 1) _ => "\u001f"%utf8
  | _ => Utf8.String.convert.from.list (c :: [])%list
  end.

(* [s] between quotation marks, each character as [escape] writes it. *)
(* [Utf8.String -> Utf8.String] *)
Definition quote := fun (s : Utf8.String) .
  ("""" ++
    List.fold_right (fun (c : Utf8) (rest : Utf8.String) . escape c ++ rest) Utf8.String.empty
      (Utf8.String.convert.into.list s)
    ++ """")%utf8.

(* The generator stands here, before the laws of reading that read its text
 * back; [convert.into] names it again once the readers are defined.
 *)
Module generator. (* generator *)

(* The JSON text of [j], with no whitespace: an array's elements and an
 * object's members in their order, a number as its mantissa followed, when
 * the exponent is not zero, by [e] and the exponent.
 *)
(* [Json -> Utf8.String] *)
Fixpoint utf8_string (j : Json) : Utf8.String :=
  let signed := fun (n : SignedBin) .
    match n with
    | SignedBin.Negative p => ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal p))%utf8
    | SignedBin.Zero       => "0"%utf8
    | SignedBin.Positive p => Utf8.String.convert.from.decimal (Bin.convert.into.decimal p)
    end in
  match j with
  | Json.Null           => "null"%utf8
  | Json.Boolean b      =>
      match b with
      | true  => "true"%utf8
      | false => "false"%utf8
      end
  | Json.Number m x     =>
      match x with
      | SignedBin.Zero => signed m
      | _              => (signed m ++ "e" ++ signed x)%utf8
      end
  | Json.String s       => quote s
  | Json.Array []       => "[]"%utf8
  | Json.Array (a :: l) =>
      ("[" ++ utf8_string a ++
        (fix others (l : List Json) : Utf8.String :=
          match l with
          | []      => "]"%utf8
          | b :: l' => ("," ++ utf8_string b ++ others l')%utf8
          end) l)%utf8
  | Json.Object []       => "{}"%utf8
  | Json.Object (p :: l) =>
      ("{" ++
        match p with
        | Product.introduction n v => (quote n ++ ":" ++ utf8_string v)%utf8
        end ++
        (fix others (l : List (Utf8.String * Json)) : Utf8.String :=
          match l with
          | []      => "}"%utf8
          | q :: l' =>
              ("," ++
                match q with
                | Product.introduction n v => (quote n ++ ":" ++ utf8_string v)%utf8
                end ++
                others l')%utf8
          end) l)%utf8
  end.

End generator. (* generator *)

(* The parser reads a list of characters and hands back what follows the part
 * it read, or a refusal: its reason and the rest of the list from the point it
 * stopped at. It tests a character it looks for by [is_byte], and reads the
 * words [null], [true] and [false] by [read_literal].
 *)

(* [c] is the character of the one byte [b]. A character of more bytes is
 * told apart by its constructor alone, whatever its bytes.
 *)
(* [Utf8 -> Byte -> Bool] *)
Definition is_byte := fun (c : Utf8) (b : Byte) .
  match c with
  | Utf8.OneByte x _ => Byte.equal_to x b
  | _                => false
  end.

(* [c] is a control character, U+0000 to U+001F, which a string of RFC 8259
 * holds only as an escape.
 *)
(* [Utf8 -> Bool] *)
Definition is_control := fun (c : Utf8) .
  match c with
  | Utf8.OneByte (Byte.introduction 0 0 0 _ _ _ _ _) _ => true
  | _                                                  => false
  end.

(* [c] is a space, a tab, a line feed or a carriage return, the whitespace
 * RFC 8259 allows between the parts of a text.
 *)
(* [Utf8 -> Bool] *)
Definition is_whitespace := fun (c : Utf8) .
  (is_byte c 0x20%byte || is_byte c 0x09%byte || is_byte c 0x0a%byte || is_byte c 0x0d%byte)%bool.

(* [l] without the whitespace at its front. *)
(* [List Utf8 -> List Utf8] *)
Fixpoint skip_whitespace (l : List Utf8) : List Utf8 :=
  match l with
  | []      => []
  | c :: l' =>
      match is_whitespace c with
      | true  => skip_whitespace l'
      | false => l
      end
  end.

Module Error. (* Error *)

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

Abbreviation Error := T.

(* [forall (P : Error -> Prop),
 *    P UnexpectedEnd -> P UnexpectedCharacter -> P InvalidEscape -> P LoneSurrogate ->
 *    P ControlCharacter -> P TrailingInput -> P OutOfFuel -> forall (e : Error), P e]
 *)
Definition induction
  : forall (P : Error -> Prop),
      P UnexpectedEnd ->
      P UnexpectedCharacter ->
      P InvalidEscape ->
      P LoneSurrogate ->
      P ControlCharacter ->
      P TrailingInput ->
      P OutOfFuel ->
      forall (e : Error), P e
  := fun (P : Error -> Prop)
      (unexpected_end : P UnexpectedEnd)
      (unexpected_character : P UnexpectedCharacter)
      (invalid_escape : P InvalidEscape)
      (lone_surrogate : P LoneSurrogate)
      (control_character : P ControlCharacter)
      (trailing_input : P TrailingInput)
      (out_of_fuel : P OutOfFuel)
      (e : Error) .
      match e with
      | UnexpectedEnd       => unexpected_end
      | UnexpectedCharacter => unexpected_character
      | InvalidEscape       => invalid_escape
      | LoneSurrogate       => lone_surrogate
      | ControlCharacter    => control_character
      | TrailingInput       => trailing_input
      | OutOfFuel           => out_of_fuel
      end.

End Error. (* Error *)

Abbreviation Error := Error.T.

(* What follows the characters of [w] at the front of [l], refused at the
 * first character of [l] that differs from [w], or at the end of [l].
 *)
(* [List Utf8 -> List Utf8 -> Result (List Utf8) (Error * List Utf8)] *)
Fixpoint read_literal (w : List Utf8) (l : List Utf8)
  : Result (List Utf8) (Error * List Utf8) :=
  match w with
  | []      => Result.Ok l
  | x :: w' =>
      match l with
      | []      => Result.Error (Error.UnexpectedEnd, [])%prod
      | c :: l' =>
          match Utf8.equal_to c x with
          | true  => read_literal w' l'
          | false => Result.Error (Error.UnexpectedCharacter, c :: l')%prod
          end
      end
  end.

(* The constructor of the decimal digit [c], or [None] when [c] is no
 * decimal digit.
 *)
(* [Utf8 -> Option (Literal.DEC.Unsigned -> Literal.DEC.Unsigned)] *)
Definition decimal_digit := fun (c : Utf8) .
  match c with
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 0 0) _ => Some Literal.DEC.Unsigned.Zero
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 0 1) _ => Some Literal.DEC.Unsigned.One
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 1 0) _ => Some Literal.DEC.Unsigned.Two
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 1 1) _ => Some Literal.DEC.Unsigned.Three
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 0 0) _ => Some Literal.DEC.Unsigned.Four
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 0 1) _ => Some Literal.DEC.Unsigned.Five
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 1 0) _ => Some Literal.DEC.Unsigned.Six
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 1 1) _ => Some Literal.DEC.Unsigned.Seven
  | Utf8.OneByte (Byte.introduction 0 0 1 1 1 0 0 0) _ => Some Literal.DEC.Unsigned.Eight
  | Utf8.OneByte (Byte.introduction 0 0 1 1 1 0 0 1) _ => Some Literal.DEC.Unsigned.Nine
  | _                                                  => None
  end.

(* The digits at the front of [l], as many as there are, and what follows
 * them.
 *)
(* [List Utf8 -> Literal.DEC.Unsigned * List Utf8] *)
Fixpoint read_digits (l : List Utf8) : Literal.DEC.Unsigned * List Utf8 :=
  match l with
  | []      => (Literal.DEC.Unsigned.End, [])%prod
  | c :: l' =>
      match decimal_digit c with
      | Some digit => Product.map_first digit (read_digits l')
      | None       => (Literal.DEC.Unsigned.End, l)%prod
      end
  end.

(* The integer part of a number at the front of [l]: [0] alone, or digits
 * opening with one from 1.
 *)
(* [List Utf8 -> Result (Literal.DEC.Unsigned * List Utf8) (Error * List Utf8)] *)
Definition read_integer := fun (l : List Utf8) .
  match l with
  | []      => Result.Error (Error.UnexpectedEnd, [])%prod
  | c :: l' =>
      match is_byte c 0x30%byte with
      | true  => Result.Ok (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End, l')%prod
      | false =>
          match read_digits l with
          | Product.introduction Literal.DEC.Unsigned.End _ =>
              Result.Error (Error.UnexpectedCharacter, c :: l')%prod
          | r => Result.Ok r
          end
      end
  end.

(* The digits after a [.] at the front of [l], or [None] when there is no
 * [.]; a [.] with no digit after it is refused where the digit should be.
 *)
(* [List Utf8 -> Result (Option Literal.DEC.Unsigned * List Utf8) (Error * List Utf8)] *)
Definition read_fraction := fun (l : List Utf8) .
  match l with
  | []      => Result.Ok (None, l)%prod
  | c :: l' =>
      match is_byte c 0x2e%byte with
      | true  =>
          match read_digits l' with
          | Product.introduction Literal.DEC.Unsigned.End _ =>
              match l' with
              | []       => Result.Error (Error.UnexpectedEnd, [])%prod
              | d :: l'' => Result.Error (Error.UnexpectedCharacter, d :: l'')%prod
              end
          | Product.introduction f l'' => Result.Ok (Some f, l'')%prod
          end
      | false => Result.Ok (None, l)%prod
      end
  end.

(* The exponent after an [e] or [E] at the front of [l], a sign or nothing
 * and digits, or 0 when there is no [e] or [E]; an exponent with no digit is
 * refused where the digit should be.
 *)
(* [List Utf8 -> Result (SignedBin * List Utf8) (Error * List Utf8)] *)
Definition read_exponent := fun (l : List Utf8) .
  let signed := fun (l' : List Utf8) .
    let sign := match l' with
      | []       => (false, l')%prod
      | c :: l'' =>
          match is_byte c 0x2d%byte with
          | true  => (true, l'')%prod
          | false =>
              match is_byte c 0x2b%byte with
              | true  => (false, l'')%prod
              | false => (false, l')%prod
              end
          end
      end in
    match read_digits (Product.second sign) with
    | Product.introduction Literal.DEC.Unsigned.End _ =>
        match Product.second sign with
        | []        => Result.Error (Error.UnexpectedEnd, [])%prod
        | d :: l''' => Result.Error (Error.UnexpectedCharacter, d :: l''')%prod
        end
    | Product.introduction x l'' =>
        Result.Ok
          (match Product.first sign with
            | true  => SignedBin.negate (SignedBin.convert.from.b0 (Bin0.convert.from.decimal 0%b0 x))
            | false => SignedBin.convert.from.b0 (Bin0.convert.from.decimal 0%b0 x)
            end,
            l'')%prod
    end in
  match l with
  | []      => Result.Ok (SignedBin.Zero, l)%prod
  | c :: l' =>
      match (is_byte c 0x65%byte || is_byte c 0x45%byte)%bool with
      | true  => signed l'
      | false => Result.Ok (SignedBin.Zero, l)%prod
      end
  end.

(* A number with no sign at the front of [l]: an integer part, a fraction and
 * an exponent. The magnitude is every digit read, and the exponent is the one
 * written less the digits after the point, so [1.50] is [150] and [-2].
 *)
(* [List Utf8 -> Result ((Bin0 * SignedBin) * List Utf8) (Error * List Utf8)] *)
Definition read_unsigned := fun (l : List Utf8) .
  let count := fix count (d : Literal.DEC.Unsigned) : Bin0 :=
    match d with
    | Literal.DEC.Unsigned.End      => 0%b0
    | Literal.DEC.Unsigned.Zero d'  => (count d' + 1)%b0
    | Literal.DEC.Unsigned.One d'   => (count d' + 1)%b0
    | Literal.DEC.Unsigned.Two d'   => (count d' + 1)%b0
    | Literal.DEC.Unsigned.Three d' => (count d' + 1)%b0
    | Literal.DEC.Unsigned.Four d'  => (count d' + 1)%b0
    | Literal.DEC.Unsigned.Five d'  => (count d' + 1)%b0
    | Literal.DEC.Unsigned.Six d'   => (count d' + 1)%b0
    | Literal.DEC.Unsigned.Seven d' => (count d' + 1)%b0
    | Literal.DEC.Unsigned.Eight d' => (count d' + 1)%b0
    | Literal.DEC.Unsigned.Nine d'  => (count d' + 1)%b0
    end in
  match read_integer l with
  | Result.Error e => Result.Error e
  | Result.Ok (Product.introduction i l1) =>
      match read_fraction l1 with
      | Result.Error e => Result.Error e
      | Result.Ok (Product.introduction f l2) =>
          match read_exponent l2 with
          | Result.Error e => Result.Error e
          | Result.Ok (Product.introduction x l3) =>
              match f with
              | None => Result.Ok ((Bin0.convert.from.decimal 0%b0 i, x), l3)%prod
              | Some f' =>
                  Result.Ok
                    ((Bin0.convert.from.decimal (Bin0.convert.from.decimal 0%b0 i) f',
                        (x - SignedBin.convert.from.b0 (count f'))%b_signed),
                      l3)%prod
              end
          end
      end
  end.

(* A number at the front of [l], as RFC 8259 writes one: a [-] or nothing,
 * then [read_unsigned].
 *)
(* [List Utf8 -> Result ((SignedBin * SignedBin) * List Utf8) (Error * List Utf8)] *)
Definition read_number := fun (l : List Utf8) .
  let unsigned :=
    Result.map (Product.map_first (Product.map_first SignedBin.convert.from.b0)) (read_unsigned l) in
  match l with
  | []      => unsigned
  | c :: l' =>
      match is_byte c 0x2d%byte with
      | true  =>
          Result.map
            (Product.map_first
              (Product.map_first (fun (n : Bin0) . SignedBin.negate (SignedBin.convert.from.b0 n))))
            (read_unsigned l')
      | false => unsigned
      end
  end.

(* The value of one hexadecimal digit, either case. *)
(* [Utf8 -> Option Bin0] *)
Definition hexadecimal_digit := fun (c : Utf8) .
  match c with
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 0 0) _ => Some 0%b0
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 0 1) _ => Some 1%b0
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 1 0) _ => Some 10%b0
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 1 1) _ => Some 11%b0
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 0 0) _ => Some 100%b0
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 0 1) _ => Some 101%b0
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 1 0) _ => Some 110%b0
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 1 1) _ => Some 111%b0
  | Utf8.OneByte (Byte.introduction 0 0 1 1 1 0 0 0) _ => Some 1000%b0
  | Utf8.OneByte (Byte.introduction 0 0 1 1 1 0 0 1) _ => Some 1001%b0
  | Utf8.OneByte (Byte.introduction 0 1 0 0 0 0 0 1) _ => Some 1010%b0
  | Utf8.OneByte (Byte.introduction 0 1 0 0 0 0 1 0) _ => Some 1011%b0
  | Utf8.OneByte (Byte.introduction 0 1 0 0 0 0 1 1) _ => Some 1100%b0
  | Utf8.OneByte (Byte.introduction 0 1 0 0 0 1 0 0) _ => Some 1101%b0
  | Utf8.OneByte (Byte.introduction 0 1 0 0 0 1 0 1) _ => Some 1110%b0
  | Utf8.OneByte (Byte.introduction 0 1 0 0 0 1 1 0) _ => Some 1111%b0
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 0 0 1) _ => Some 1010%b0
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 0 1 0) _ => Some 1011%b0
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 0 1 1) _ => Some 1100%b0
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 1 0 0) _ => Some 1101%b0
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 1 0 1) _ => Some 1110%b0
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 1 1 0) _ => Some 1111%b0
  | _ => None
  end.

(* The code unit four hexadecimal digits spell, the most significant first. *)
(* [Utf8 -> Utf8 -> Utf8 -> Utf8 -> Option Bin0] *)
Definition code_unit := fun (h3 : Utf8) (h2 : Utf8) (h1 : Utf8) (h0 : Utf8) .
  match hexadecimal_digit h3, hexadecimal_digit h2, hexadecimal_digit h1, hexadecimal_digit h0
  with
  | Some d3, Some d2, Some d1, Some d0 =>
      Some (((d3 * 10000 + d2) * 10000 + d1) * 10000 + d0)%b0
  | _, _, _, _ => None
  end.

(* The character an escape stands for, by the character after its reverse
 * solidus: a quotation mark, a reverse solidus, a solidus or one of the
 * letters [b f n r t], or [None] for any other, [u] included.
 *)
(* [Utf8 -> Option Utf8] *)
Definition unescape := fun (e : Utf8) .
  match e with
  | Utf8.OneByte (Byte.introduction 0 0 1 0 0 0 1 0) _ => Some (Utf8.OneByte 0x22%byte I)
  | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) _ => Some (Utf8.OneByte 0x5c%byte I)
  | Utf8.OneByte (Byte.introduction 0 0 1 0 1 1 1 1) _ => Some (Utf8.OneByte 0x2f%byte I)
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 0 1 0) _ => Some (Utf8.OneByte 0x08%byte I)
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 1 1 0) _ => Some (Utf8.OneByte 0x0c%byte I)
  | Utf8.OneByte (Byte.introduction 0 1 1 0 1 1 1 0) _ => Some (Utf8.OneByte 0x0a%byte I)
  | Utf8.OneByte (Byte.introduction 0 1 1 1 0 0 1 0) _ => Some (Utf8.OneByte 0x0d%byte I)
  | Utf8.OneByte (Byte.introduction 0 1 1 1 0 1 0 0) _ => Some (Utf8.OneByte 0x09%byte I)
  | _                                                  => None
  end.

(* The characters of a string up to its closing quotation mark, and what
 * follows that mark: the escapes of RFC 8259 are read back, a [\u] escape of
 * U+D800 to U+DBFF only with a second one of U+DC00 to U+DFFF, the two
 * standing for one character past U+FFFF. A control character written as it
 * is is refused where it stands, and a bad escape or a lone surrogate at its
 * reverse solidus.
 *)
(* [List Utf8 -> Result (List Utf8 * List Utf8) (Error * List Utf8)] *)
Fixpoint read_characters (l : List Utf8)
  : Result (List Utf8 * List Utf8) (Error * List Utf8) :=
  let prepend := fun (c : Utf8) (l' : List Utf8) .
    Result.map (Product.map_first (fun (s : List Utf8) . c :: s)) (read_characters l') in
  let unit := fun (u : Bin0) (l' : List Utf8) .
    match Utf8.convert.from.code (U32.convert.from.b0 u) with
    | Some c => prepend c l'
    | None   => Result.Error (Error.LoneSurrogate, l)%prod
    end in
  let pair := fun (high : Bin0) (l' : List Utf8) .
    match l' with
    | b :: u :: k3 :: k2 :: k1 :: k0 :: l'' =>
        match
          (is_byte b 0x5c%byte && is_byte u 0x75%byte)%bool
        with
        | false => Result.Error (Error.LoneSurrogate, l)%prod
        | true  =>
            match code_unit k3 k2 k1 k0 with
            | None     => Result.Error (Error.LoneSurrogate, l)%prod
            | Some low =>
                match
                  (Bin0.less_than_or_equal_to 1101110000000000%b0 low
                   && Bin0.less_than_or_equal_to low 1101111111111111%b0)%bool
                with
                | false => Result.Error (Error.LoneSurrogate, l)%prod
                | true  =>
                    unit
                      (10000000000000000
                        + Bin0.saturating_sub high 1101100000000000 * 10000000000
                        + Bin0.saturating_sub low 1101110000000000)%b0
                      l''
                end
            end
        end
    | _ => Result.Error (Error.LoneSurrogate, l)%prod
    end in
  match l with
  | []      => Result.Error (Error.UnexpectedEnd, [])%prod
  | c :: l' =>
      match is_byte c 0x22%byte with
      | true  => Result.Ok ([], l')%prod
      | false =>
          match is_byte c 0x5c%byte with
          | false =>
              match is_control c with
              | true  => Result.Error (Error.ControlCharacter, c :: l')%prod
              | false => prepend c l'
              end
          | true  =>
              match l' with
              | []       => Result.Error (Error.UnexpectedEnd, [])%prod
              | e :: l'' =>
                  match unescape e with
                  | Some c' => prepend c' l''
                  | None    =>
                      match is_byte e 0x75%byte with
                      | false => Result.Error (Error.InvalidEscape, c :: l')%prod
                      | true  =>
                          match l'' with
                          | h3 :: h2 :: h1 :: h0 :: l''' =>
                              match code_unit h3 h2 h1 h0 with
                              | None      => Result.Error (Error.InvalidEscape, c :: l')%prod
                              | Some high =>
                                  match
                                    (Bin0.less_than_or_equal_to 1101100000000000%b0 high
                                      && Bin0.less_than_or_equal_to high 1101101111111111%b0)%bool
                                  with
                                  | false => unit high l'''
                                  | true  => pair high l'''
                                  end
                              end
                          | _ => Result.Error (Error.InvalidEscape, c :: l')%prod
                          end
                      end
                  end
              end
          end
      end
  end.

(* A string at the front of [l]: its opening quotation mark, then
 * [read_characters].
 *)
(* [List Utf8 -> Result (Utf8.String * List Utf8) (Error * List Utf8)] *)
Definition read_string := fun (l : List Utf8) .
  match l with
  | []      => Result.Error (Error.UnexpectedEnd, [])%prod
  | c :: l' =>
      match is_byte c 0x22%byte with
      | true  => Result.map (Product.map_first Utf8.String.convert.from.list) (read_characters l')
      | false => Result.Error (Error.UnexpectedCharacter, c :: l')%prod
      end
  end.

(* A string, a number, a boolean or null at the front of [l], the four
 * primitive types of RFC 8259, and what follows it. The first character
 * chooses the reader, so a refusal is the chosen reader's own.
 *)
(* [List Utf8 -> Result (Json * List Utf8) (Error * List Utf8)] *)
Definition read_primitive := fun (l : List Utf8) .
  match l with
  | []     => Result.Error (Error.UnexpectedEnd, [])%prod
  | c :: _ =>
      match is_byte c 0x22%byte with
      | true  => Result.map (Product.map_first Json.String) (read_string l)
      | false =>
          match is_byte c 0x6e%byte with
          | true  =>
              Result.map (fun (r : List Utf8) . (Json.Null, r)%prod)
                (read_literal (Utf8.String.convert.into.list "null"%utf8) l)
          | false =>
              match is_byte c 0x74%byte with
              | true  =>
                  Result.map (fun (r : List Utf8) . (Json.Boolean true, r)%prod)
                    (read_literal (Utf8.String.convert.into.list "true"%utf8) l)
              | false =>
                  match is_byte c 0x66%byte with
                  | true  =>
                      Result.map (fun (r : List Utf8) . (Json.Boolean false, r)%prod)
                        (read_literal (Utf8.String.convert.into.list "false"%utf8) l)
                  | false =>
                      match decimal_digit c, is_byte c 0x2d%byte with
                      | None, false => Result.Error (Error.UnexpectedCharacter, l)%prod
                      | _,    _     =>
                          match read_number l with
                          | Result.Error e => Result.Error e
                          | Result.Ok (Product.introduction (Product.introduction m x) r) =>
                              Result.Ok (Json.Number m x, r)%prod
                          end
                      end
                  end
              end
          end
      end
  end.

(* A value at the front of [l] after its whitespace, and what follows the
 * value. Each call takes one [Nat.Successor] off [fuel] and refuses at
 * [Nat.One]; a text that ends before its value is refused as cut short
 * first, so that refusal is the same on every fuel. An empty array or object
 * is read here; the elements and members of the others are read by the two
 * readers below, on the same fuel.
 *)
(* [Nat -> List Utf8 -> Result (Json * List Utf8) (Error * List Utf8)] *)
Fixpoint read_value_with_fuel (fuel : Nat) (l : List Utf8)
  : Result (Json * List Utf8) (Error * List Utf8) :=
  let l' := skip_whitespace l in
  match l' with
  | []     => Result.Error (Error.UnexpectedEnd, [])%prod
  | c :: r =>
      match fuel with
      | Nat.One             => Result.Error (Error.OutOfFuel, c :: r)%prod
      | Nat.Successor fuel' =>
          match is_byte c 0x5b%byte with
          | true  =>
              match skip_whitespace r with
              | []      => Result.Error (Error.UnexpectedEnd, [])%prod
              | d :: r' =>
                  match is_byte d 0x5d%byte with
                  | true  => Result.Ok (Json.Array [], r')%prod
                  | false =>
                      Result.map (Product.map_first Json.Array) (read_elements_with_fuel fuel' r)
                  end
              end
          | false =>
              match is_byte c 0x7b%byte with
              | true  =>
                  match skip_whitespace r with
                  | []      => Result.Error (Error.UnexpectedEnd, [])%prod
                  | d :: r' =>
                      match is_byte d 0x7d%byte with
                      | true  => Result.Ok (Json.Object [], r')%prod
                      | false =>
                          Result.map (Product.map_first Json.Object)
                            (read_members_with_fuel fuel' r)
                      end
                  end
              | false => read_primitive l'
              end
          end
      end
  end

(* The elements of an array after its opening bracket, each followed by a
 * comma or by the closing bracket, and what follows that bracket.
 *)
(* [Nat -> List Utf8 -> Result (List Json * List Utf8) (Error * List Utf8)] *)
with read_elements_with_fuel (fuel : Nat) (l : List Utf8)
  : Result (List Json * List Utf8) (Error * List Utf8) :=
  match fuel with
  | Nat.One             => Result.Error (Error.OutOfFuel, l)%prod
  | Nat.Successor fuel' =>
      match read_value_with_fuel fuel' l with
      | Result.Error e                       => Result.Error e
      | Result.Ok (Product.introduction v r) =>
          match skip_whitespace r with
          | []      => Result.Error (Error.UnexpectedEnd, [])%prod
          | c :: r' =>
              match is_byte c 0x2c%byte with
              | true  =>
                  Result.map (Product.map_first (fun (vs : List Json) . v :: vs))
                    (read_elements_with_fuel fuel' r')
              | false =>
                  match is_byte c 0x5d%byte with
                  | true  => Result.Ok (v :: [], r')%prod
                  | false => Result.Error (Error.UnexpectedCharacter, c :: r')%prod
                  end
              end
          end
      end
  end

(* The members of an object after its opening brace, each a name, a colon and
 * a value followed by a comma or by the closing brace, and what follows that
 * brace.
 *)
(* [Nat -> List Utf8 -> Result (List (Utf8.String * Json) * List Utf8) (Error * List Utf8)] *)
with read_members_with_fuel (fuel : Nat) (l : List Utf8)
  : Result (List (Utf8.String * Json) * List Utf8) (Error * List Utf8) :=
  match fuel with
  | Nat.One             => Result.Error (Error.OutOfFuel, l)%prod
  | Nat.Successor fuel' =>
      match read_string (skip_whitespace l) with
      | Result.Error e                       => Result.Error e
      | Result.Ok (Product.introduction n r) =>
          match skip_whitespace r with
          | []      => Result.Error (Error.UnexpectedEnd, [])%prod
          | c :: r' =>
              match is_byte c 0x3a%byte with
              | false => Result.Error (Error.UnexpectedCharacter, c :: r')%prod
              | true  =>
                  match read_value_with_fuel fuel' r' with
                  | Result.Error e                         => Result.Error e
                  | Result.Ok (Product.introduction v r'') =>
                      match skip_whitespace r'' with
                      | []        => Result.Error (Error.UnexpectedEnd, [])%prod
                      | d :: r''' =>
                          match is_byte d 0x2c%byte with
                          | true  =>
                              Result.map
                                (Product.map_first
                                  (fun (ms : List (Utf8.String * Json)) . (n, v)%prod :: ms))
                                (read_members_with_fuel fuel' r''')
                          | false =>
                              match is_byte d 0x7d%byte with
                              | true  => Result.Ok ((n, v)%prod :: [], r''')%prod
                              | false =>
                                  Result.Error (Error.UnexpectedCharacter, d :: r''')%prod
                              end
                          end
                      end
                  end
              end
          end
      end
  end.

(* [base] and two more for each character of [l]. Every fuel from
 * [fuel_for Nat.One l] on is [fuel_for base l] for some [base].
 *)
(* [Nat -> List Utf8 -> Nat] *)
Definition fuel_for := fun (base : Nat) (l : List Utf8) .
  List.fold_right (fun (_ : Utf8) (n : Nat) . Nat.Successor (Nat.Successor n)) base l.

Module refusal. (* refusal *)

(* A refusal that is one for want of fuel has [OutOfFuel] as its reason. *)
(* refusal.reason *)
Lemma reason
  : forall {A : Type} {B : Type} {a : Error} {x : B} {r : B},
      @Result.Error A (Error * B) (a, x)%prod
      = Result.Error (Error.OutOfFuel, r)%prod ->
      a = Error.OutOfFuel.
Proof.
  intros A B a x r e.
  match (Product.introduction.injectivity (Result.error.injectivity &e)) with | ea _ end.
  ipso &ea.
Qed.

End refusal. (* refusal *)

Module classification. (* classification *)

Module null. (* classification.null *)

(* classification.null.specification *)
Theorem specification
  : forall (j : Json), is_null j = true <-> j = Json.Null.
Proof.
  intro j.
  divide et impera.
  - intro e.
    match &j with | | b | mantissa exponent | s | l | l end.
    + quod idem est.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
  - intro e.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End null. (* classification.null *)

Module boolean. (* classification.boolean *)

(* classification.boolean.specification *)
Theorem specification
  : forall (j : Json), is_boolean j = true <-> forsome (b : Bool), j = Json.Boolean b.
Proof.
  intro j.
  divide et impera.
  - intro e.
    match &j with | | b | mantissa exponent | s | l | l end.
    + simpl in &e.
      ex &e quodlibet.
    + exists &b.
      quod idem est.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
  - intro h.
    match &h with | introduction b e end.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End boolean. (* classification.boolean *)

Module number. (* classification.number *)

(* classification.number.specification *)
Theorem specification
  : forall (j : Json),
      is_number j = true
      <-> forsome (mantissa : SignedBin) (exponent : SignedBin),
            j = Json.Number mantissa exponent.
Proof.
  intro j.
  divide et impera.
  - intro e.
    match &j with | | b | mantissa exponent | s | l | l end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + exists &mantissa, &exponent.
      quod idem est.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
  - intro h.
    match &h with | introduction mantissa h' end.
    match &h' with | introduction exponent e end.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End number. (* classification.number *)

Module string. (* classification.string *)

(* classification.string.specification *)
Theorem specification
  : forall (j : Json), is_string j = true <-> forsome (s : Utf8.String), j = Json.String s.
Proof.
  intro j.
  divide et impera.
  - intro e.
    match &j with | | b | mantissa exponent | s | l | l end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + exists &s.
      quod idem est.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
  - intro h.
    match &h with | introduction s e end.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End string. (* classification.string *)

Module array. (* classification.array *)

(* classification.array.specification *)
Theorem specification
  : forall (j : Json), is_array j = true <-> forsome (l : List Json), j = Json.Array l.
Proof.
  intro j.
  divide et impera.
  - intro e.
    match &j with | | b | mantissa exponent | s | l | l end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + exists &l.
      quod idem est.
    + simpl in &e.
      ex &e quodlibet.
  - intro h.
    match &h with | introduction l e end.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End array. (* classification.array *)

Module object. (* classification.object *)

(* classification.object.specification *)
Theorem specification
  : forall (j : Json),
      is_object j = true <-> forsome (l : List (Utf8.String * Json)), j = Json.Object l.
Proof.
  intro j.
  divide et impera.
  - intro e.
    match &j with | | b | mantissa exponent | s | l | l end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + exists &l.
      quod idem est.
  - intro h.
    match &h with | introduction l e end.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End object. (* classification.object *)

End classification. (* classification *)

Module boolean. (* boolean *)

(* boolean.injectivity *)
Theorem injectivity
  : forall {b1 : Bool} {b2 : Bool}, Json.Boolean b1 = Json.Boolean b2 -> b1 = b2.
Proof.
  intros b1 b2 e.
  congru boolean, e |- e'.
  simpl in e'.
  ipso (Option.some.injectivity e').
Qed.

(* boolean.specification *)
Theorem specification
  : forall (j : Json) (b : Bool), boolean j = Some b <-> j = Json.Boolean b.
Proof.
  intros j b.
  divide et impera.
  - intro e.
    match &j with | | b' | mantissa exponent | s | l | l end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      leibniz (Option.some.injectivity &e) in |- *.
      quod idem est.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
  - intro e.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End boolean. (* boolean *)

Module number. (* number *)

(* number.injectivity *)
Theorem injectivity
  : forall {mantissa1 : SignedBin} {exponent1 : SignedBin}
      {mantissa2 : SignedBin} {exponent2 : SignedBin},
      Json.Number mantissa1 exponent1 = Json.Number mantissa2 exponent2
      -> mantissa1 = mantissa2 /\ exponent1 = exponent2.
Proof.
  intros mantissa1 exponent1 mantissa2 exponent2 e.
  congru number, e |- e'.
  simpl in e'.
  ipso (Product.introduction.injectivity (Option.some.injectivity e')).
Qed.

(* number.specification *)
Theorem specification
  : forall (j : Json) (mantissa : SignedBin) (exponent : SignedBin),
      number j = Some (mantissa, exponent)%prod <-> j = Json.Number mantissa exponent.
Proof.
  intros j mantissa exponent.
  divide et impera.
  - intro e.
    match &j with | | b | mantissa' exponent' | s | l | l end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      match (Product.introduction.injectivity (Option.some.injectivity &e)) with
      | em ex
      end.
      leibniz &em, &ex in |- *.
      quod idem est.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
  - intro e.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End number. (* number *)

Module string. (* string *)

(* string.injectivity *)
Theorem injectivity
  : forall {s1 : Utf8.String} {s2 : Utf8.String}, Json.String s1 = Json.String s2 -> s1 = s2.
Proof.
  intros s1 s2 e.
  congru string, e |- e'.
  simpl in e'.
  ipso (Option.some.injectivity e').
Qed.

(* string.specification *)
Theorem specification
  : forall (j : Json) (s : Utf8.String), string j = Some s <-> j = Json.String s.
Proof.
  intros j s.
  divide et impera.
  - intro e.
    match &j with | | b | mantissa exponent | s' | l | l end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      leibniz (Option.some.injectivity &e) in |- *.
      quod idem est.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
  - intro e.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End string. (* string *)

Module array. (* array *)

(* array.injectivity *)
Theorem injectivity
  : forall {l1 : List Json} {l2 : List Json}, Json.Array l1 = Json.Array l2 -> l1 = l2.
Proof.
  intros l1 l2 e.
  congru array, e |- e'.
  simpl in e'.
  ipso (Option.some.injectivity e').
Qed.

(* array.specification *)
Theorem specification
  : forall (j : Json) (l : List Json), array j = Some l <-> j = Json.Array l.
Proof.
  intros j l.
  divide et impera.
  - intro e.
    match &j with | | b | mantissa exponent | s | l' | l' end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      leibniz (Option.some.injectivity &e) in |- *.
      quod idem est.
    + simpl in &e.
      ex &e quodlibet.
  - intro e.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End array. (* array *)

Module object. (* object *)

(* object.injectivity *)
Theorem injectivity
  : forall {l1 : List (Utf8.String * Json)} {l2 : List (Utf8.String * Json)},
      Json.Object l1 = Json.Object l2 -> l1 = l2.
Proof.
  intros l1 l2 e.
  congru object, e |- e'.
  simpl in e'.
  ipso (Option.some.injectivity e').
Qed.

(* object.specification *)
Theorem specification
  : forall (j : Json) (l : List (Utf8.String * Json)), object j = Some l <-> j = Json.Object l.
Proof.
  intros j l.
  divide et impera.
  - intro e.
    match &j with | | b | mantissa exponent | s | l' | l' end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      leibniz (Option.some.injectivity &e) in |- *.
      quod idem est.
  - intro e.
    leibniz &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End object. (* object *)

Module member. (* member *)

(* member.absence *)
Theorem absence
  : forall (name : Utf8.String) (j : Json), is_object j = false -> member name j = None.
Proof.
  intros name j e.
  match &j with | | b | mantissa exponent | s | l | l end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in &e.
    ex &e quodlibet.
Qed.

(* The scan of the members answers what [Map.Sorted.find] answers in the map
 * the members make. [Map.Sorted.convert.from.list] folds the members into a
 * map from the left, so the proof runs over a map [m0] that stands for the
 * members already inserted.
 *)
(* member.projection *)
Theorem projection
  : forall (name : Utf8.String) (l : List (Utf8.String * Json)),
      member name (Json.Object l)
      = Map.Sorted.find name (Map.Sorted.convert.from.list Utf8.String.compare l).
Proof.
  intros name l.
  let ins
    := fun (m : Map.Sorted Utf8.String.compare Json) (p : Utf8.String * Json) .
        Map.Sorted.insert (Product.first p) (Product.second p) m.
  lemma general
    : forall (k : List (Utf8.String * Json)) (m0 : Map.Sorted Utf8.String.compare Json),
        Map.Sorted.find &name (List.fold_left &ins m0 k)
        = match member &name (Json.Object k) with
          | Some v => Some v
          | None   => Map.Sorted.find &name m0
          end.
  {
    intro k.
    match &k with | | p k' by IH end per List.induction.
    - intro m0.
      simpl in |- *.
      quod idem est.
    - intro m0.
      lemma step
        : List.fold_left &ins &m0 (&p :: &k')%list = List.fold_left &ins (&ins &m0 &p) &k'.
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz &step, (&IH (&ins &m0 &p)) in |- *.
      lemma cons
        : member &name (Json.Object (&p :: &k')%list)
          = match member &name (Json.Object &k') with
            | Some v => Some v
            | None   =>
                match Utf8.String.equal_to &name (Product.first &p) with
                | true  => Some (Product.second &p)
                | false => None
                end
            end.
      {
        match (member &name (Json.Object &k')) with | | v end |- e.
        + simpl member in &e |- *.
          simpl in |- *.
          leibniz &e in |- *.
          simpl in |- *.
          quod idem est.
        + simpl member in &e |- *.
          simpl in |- *.
          leibniz &e in |- *.
          simpl in |- *.
          quod idem est.
      }
      leibniz &cons in |- *.
      match (member &name (Json.Object &k')) with | | v end.
      + match (Utf8.String.equal_to &name (Product.first &p)) with | | end |- q.
        * let proof q'
            := modus aequans
                (Ordered.comparison.equality.reflection &name (Product.first &p)), &q.
          leibniz &q' in |- *.
          ipso (Map.Sorted.insertion.retrieval (Product.first &p) (Product.second &p) &m0).
        * let proof ne
            := modus aequans
                (Ordered.comparison.equality.refutation &name (Product.first &p)), &q.
          ipso
            (Map.Sorted.insertion.independence
              &name (Product.first &p) (Product.second &p) &m0 &ne).
      + quod idem est.
  }
  simpl Map.Sorted.convert.from.list in |- *.
  let &ins in |- *.
  leibniz
    (&general &l (Map.Sorted.empty Utf8.String.compare)),
    (Map.Sorted.emptiness Utf8.String.compare Json &name)
    in |- *.
  match (member &name (Json.Object &l)) with | | v end.
  - quod idem est.
  - quod idem est.
Qed.

(* member.retrieval *)
Theorem retrieval
  : forall (name : Utf8.String) (l : List (Utf8.String * Json)) (v : Json),
      member name (Json.Object (List.append l (name, v)%prod)) = Some v.
Proof.
  intros name l v.
  leibniz (member.projection &name (List.append &l (&name, &v)%prod)) in |- *.
  ipso (Map.Sorted.conversion.list.retrieval Utf8.String.compare &l &name &v).
Qed.

(* member.independence *)
Theorem independence
  : forall (name : Utf8.String) (l : List (Utf8.String * Json)) (p : Utf8.String * Json),
      ~ (name = Product.first p) ->
      member name (Json.Object (List.append l p)) = member name (Json.Object l).
Proof.
  intros name l p ne.
  leibniz (member.projection &name (List.append &l &p)), (member.projection &name &l) in |- *.
  ipso (Map.Sorted.conversion.list.independence Utf8.String.compare &l &p &name &ne).
Qed.

End member. (* member *)

Module selection. (* selection *)

(* selection.identity *)
Theorem identity : forall (j : Json), select [] j = Some j.
Proof.
  intro j.
  simpl in |- *.
  quod idem est.
Qed.

Module composition. (* selection.composition *)

Module over. (* selection.composition.over *)

(* A path made of two selects what the second selects in what the first
 * selects.
 *)
(* selection.composition.over.concatenation *)
Theorem concatenation
  : forall (p : Path) (q : Path) (j : Json),
      select (p ++ q) j
      = match select p j with
        | Some k => select q k
        | None   => None
        end.
Proof.
  intros p q j.
  extro &j.
  match &p with | | s p' by IH end per List.induction.
  - intro j.
    simpl in |- *.
    quod idem est.
  - intro j.
    simpl in |- *.
    match (child &s &j) with | | k end.
    + quod idem est.
    + ipso (&IH &k).
Qed.

End over. (* selection.composition.over *)

End composition. (* selection.composition *)

(* selection.name *)
Theorem name
  : forall (n : Utf8.String) (j : Json), select (Selector.Name n :: []) j = member n j.
Proof.
  intros n j.
  simpl select, child in |- *.
  match (member &n &j) with | | k end.
  - quod idem est.
  - quod idem est.
Qed.

(* selection.index *)
Theorem index
  : forall (i : Nat0) (l : List Json),
      select (Selector.Index i :: []) (Json.Array l) = List.nth l i.
Proof.
  intros i l.
  simpl select, child in |- *.
  match (List.nth &l &i) with | | k end.
  - quod idem est.
  - quod idem est.
Qed.

End selection. (* selection *)

Module equality. (* equality *)

(* equality.reflection *)
Theorem reflection
  : forall (j : Json) (k : Json), equal_to j k = true <-> j = k.
Proof.
  intro j.
  match &j with
  | Null | Boolean b | Number mantissa exponent | String s | Array l all | Object l all
  end per Json.induction.
  - intro k.
    match &k with | | b' | mantissa' exponent' | s' | l' | l' end; simpl in |- *.
    + divide et impera; intro e; quod idem est.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
  - intro k.
    match &k with | | b' | mantissa' exponent' | s' | l' | l' end; simpl in |- *.
    + divide et impera; intro e; ex &e quodlibet.
    + let proof rb := Bool.equality.reflection &b &b'.
      divide et impera.
      * intro e.
        leibniz (modus aequans &rb, &e) in |- *.
        quod idem est.
      * intro e.
        ipso (modus aequans &rb, (boolean.injectivity &e)).
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
  - intro k.
    match &k with | | b' | mantissa' exponent' | s' | l' | l' end; simpl in |- *.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + let proof rm : SignedBin.equal_to &mantissa &mantissa' = true <-> &mantissa = &mantissa'
        := Ordered.comparison.equality.reflection &mantissa &mantissa'.
      let proof rx : SignedBin.equal_to &exponent &exponent' = true <-> &exponent = &exponent'
        := Ordered.comparison.equality.reflection &exponent &exponent'.
      match (SignedBin.equal_to &mantissa &mantissa') with | | end.
      * simpl in |- *.
        let proof em := modus aequans &rm, (Identity.reflexivity true).
        divide et impera.
        -- intro e.
          let proof ee := modus aequans &rx, &e.
          leibniz &em, &ee in |- *.
          quod idem est.
        -- intro e.
          match (number.injectivity &e) with | _ ee end.
          ipso (modus aequans &rx, &ee).
      * simpl in |- *.
        divide et impera.
        -- intro e.
          ex &e quodlibet.
        -- intro e.
          match (number.injectivity &e) with | em _ end.
          let proof t := modus aequans &rm, &em.
          ex &t quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
  - intro k.
    match &k with | | b' | mantissa' exponent' | s' | l' | l' end; simpl in |- *.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + let proof rs : Utf8.String.equal_to &s &s' = true <-> &s = &s'
        := Ordered.comparison.equality.reflection &s &s'.
      divide et impera.
      * intro e.
        leibniz (modus aequans &rs, &e) in |- *.
        quod idem est.
      * intro e.
        ipso (modus aequans &rs, (string.injectivity &e)).
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
  - intro k.
    match &k with | | b' | mantissa' exponent' | s' | l' | l' end; simpl in |- *.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + let proof r := List.equality.local.reflection equal_to &l &all &l'.
      divide et impera.
      * intro e.
        leibniz (modus aequans &r, &e) in |- *.
        quod idem est.
      * intro e.
        ipso (modus aequans &r, (array.injectivity &e)).
    + divide et impera; intro e; ex &e quodlibet.
  - intro k.
    match &k with | | b' | mantissa' exponent' | s' | l' | l' end; simpl in |- *.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + divide et impera; intro e; ex &e quodlibet.
    + lemma members
        : List.All
            (fun (p : Utf8.String * Json) .
              forall (q : Utf8.String * Json),
                Product.equal_to (Utf8.String.equal_to, equal_to)%prod p q = true <-> p = q)
            &l.
      {
        ipso
          (List.quantification.all.monotonicity
            (fun (p : Utf8.String * Json)
              (h : forall (k : Json),
                      equal_to (Product.second p) k = true <-> Product.second p = k) .
              Product.equality.local.reflection (Utf8.String.equal_to, equal_to)%prod p
                (fun (n : Utf8.String) .
                  Ordered.comparison.equality.reflection (Product.first p) n)
                h)
            &all).
      }
      let proof r
        := List.equality.local.reflection (Product.equal_to (Utf8.String.equal_to, equal_to)%prod) &l &members &l'.
      divide et impera.
      * intro e.
        leibniz (modus aequans &r, &e) in |- *.
        quod idem est.
      * intro e.
        ipso (modus aequans &r, (object.injectivity &e)).
Qed.

End equality. (* equality *)

Module fuel. (* fuel *)

(* fuel.unfolding *)
Theorem unfolding
  : forall (f : Nat) (c : Utf8) (l : List Utf8),
      fuel_for f (c :: l) = Nat.Successor (Nat.Successor (fuel_for f l)).
Proof.
  intros f c l.
  ipso (Identity.reflexivity _).
Qed.

(* fuel.successor *)
Theorem successor
  : forall (f : Nat) (l : List Utf8),
      fuel_for (Nat.Successor f) l = Nat.Successor (fuel_for f l).
Proof.
  intros f l.
  match &l with | | c l' by IH end per List.induction.
  - ipso (Identity.reflexivity _).
  - leibniz (fuel.unfolding (Nat.Successor &f) &c &l'), (fuel.unfolding &f &c &l'), &IH in |- *.
    quod idem est.
Qed.

(* fuel.concatenation *)
Theorem concatenation
  : forall (f : Nat) (p : List Utf8) (r : List Utf8),
      fuel_for f (p ++ r) = fuel_for (fuel_for f p) r.
Proof.
  intros f p r.
  match &p with | | c p' by IH end per List.induction.
  - ipso (Identity.reflexivity _).
  - lemma step
      : fuel_for &f ((&c :: &p') ++ &r)
        = Nat.Successor (Nat.Successor (fuel_for &f (&p' ++ &r))).
    { ipso (Identity.reflexivity _). }
    leibniz &step, &IH, (fuel.unfolding &f &c &p') in |- *.
    leibniz (fuel.successor (Nat.Successor (fuel_for &f &p')) &r) in |- *.
    leibniz (fuel.successor (fuel_for &f &p') &r) in |- *.
    quod idem est.
Qed.

End fuel. (* fuel *)

(* A reader that does not refuse hands back a suffix of what it was given,
 * [forsome (p : List Utf8), l = p ++ r]; the laws named [consumption] say
 * so for each reader.
 *)
Module reading. (* reading *)

Module whitespace. (* reading.whitespace *)

(* reading.whitespace.consumption *)
Theorem consumption
  : forall (l : List Utf8), forsome (p : List Utf8), l = p ++ skip_whitespace l.
Proof.
  intro l.
  match &l with | | c l' by IH end per List.induction.
  - exists [].
    simpl in |- *.
    quod idem est.
  - simpl in |- *.
    match (is_whitespace &c) with | | end.
    + match &IH with | introduction p e end.
      exists (&c :: &p).
      simpl in |- *.
      leibniz <- &e in |- *.
      quod idem est.
    + exists [].
      simpl in |- *.
      quod idem est.
Qed.

End whitespace. (* reading.whitespace *)

Module literal. (* reading.literal *)

(* reading.literal.consumption *)
Theorem consumption
  : forall (w : List Utf8) (l : List Utf8) (r : List Utf8),
      read_literal w l = Result.Ok r -> forsome (p : List Utf8), l = p ++ r.
Proof.
  intro w.
  match &w with | | x w' by IH end per List.induction.
  - intros l r e.
    simpl in &e.
    exists [].
    simpl in |- *.
    ipso (Result.ok.injectivity &e).
  - intros l r e.
    match &l with | | c l' end.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      match (Utf8.equal_to &c &x) with | | end.
      * match (&IH &l' &r &e) with | introduction p e' end.
        exists (&c :: &p).
        simpl in |- *.
        leibniz <- &e' in |- *.
        quod idem est.
      * ex &e quodlibet.
Qed.

(* reading.literal.inexhaustibility *)
Theorem inexhaustibility
  : forall (w : List Utf8) (l : List Utf8) (r : List Utf8),
      ~ (read_literal w l = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intro w.
  match &w with | | x w' by IH end per List.induction.
  - intros l r e.
    simpl in &e.
    ex &e quodlibet.
  - intros l r e.
    match &l with | | c l' end.
    + simpl in &e.
      ex (refusal.reason &e) quodlibet.
    + simpl in &e.
      match (Utf8.equal_to &c &x) with | | end.
      * ipso (&IH &l' &r &e).
      * ex (refusal.reason &e) quodlibet.
Qed.

End literal. (* reading.literal *)

Module digits. (* reading.digits *)

(* [read_digits] reads back the digits [Utf8.String.convert.from.decimal] writes,
 * when no digit follows them.
 *)
(* reading.digits.inversion *)
Theorem inversion
  : forall (d : Literal.DEC.Unsigned) (l : List Utf8),
      read_digits l = (Literal.DEC.Unsigned.End, l)%prod ->
      read_digits (Utf8.String.convert.into.list (Utf8.String.convert.from.decimal d) ++ l) = (d, l)%prod.
Proof.
  intros d l h.
  match &d with
  | | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
    | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  end per Literal.DEC.Unsigned.induction.
  - simpl in |- *.
    ipso &h.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
  - simpl in &IH |- *. leibniz &IH in |- *. simpl in |- *. quod idem est.
Qed.

(* reading.digits.consumption *)
Theorem consumption
  : forall (l : List Utf8), forsome (p : List Utf8), l = p ++ Product.second (read_digits l).
Proof.
  intro l.
  match &l with | | c l' by IH end per List.induction.
  - exists [].
    simpl in |- *.
    quod idem est.
  - simpl in |- *.
    match (decimal_digit &c) with | | digit end.
    + exists [].
      simpl in |- *.
      quod idem est.
    + match (read_digits &l') with | d r end.
      simpl in &IH |- *.
      match &IH with | introduction p e end.
      exists (&c :: &p).
      simpl in |- *.
      leibniz <- &e in |- *.
      quod idem est.
Qed.

(* A reader that refuses no digits by a [z] that is no value and keeps what
 * follows them otherwise hands back a suffix.
 *)
Module nonempty. (* reading.digits.nonempty *)

(* reading.digits.nonempty.consumption *)
Lemma consumption
  : forall {A : Type} {B : Type} (F : Literal.DEC.Unsigned -> A)
      (z : Result (A * List Utf8) B) (m : List Utf8) (y : A) (r : List Utf8),
      (forall (q : A * List Utf8), ~ (z = Result.Ok q)) ->
      match read_digits m with
      | Product.introduction Literal.DEC.Unsigned.End _ => z
      | Product.introduction x l'' => Result.Ok (F x, l'')%prod
      end = Result.Ok (y, r)%prod ->
      forsome (p : List Utf8), m = p ++ r.
Proof.
  intros A B F z m y r nz e.
  let proof d := reading.digits.consumption &m.
  match (read_digits &m) with | d' r' end.
  simpl in &d.
  match &d' with | | t | t | t | t | t | t | t | t | t | t end.
  - ex (&nz (&y, &r)%prod &e) quodlibet.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso &d.
Qed.

(* The refusal of a reader that finds no digit at the front of [m] is no
 * value.
 *)
(* reading.digits.nonempty.refusal *)
Lemma refusal
  : forall {A : Type} (m : List Utf8) (q : A * List Utf8),
      ~ (match m with
        | []      => Result.Error (Error.UnexpectedEnd, [])%prod
        | d :: l' => Result.Error (Error.UnexpectedCharacter, d :: l')%prod
        end = Result.Ok q).
Proof.
  intros A m q e.
  match &m with | | d l' end.
  - ex &e quodlibet.
  - ex &e quodlibet.
Qed.

(* A reader that refuses no digits where the digit should be never refuses
 * for want of fuel.
 *)
(* reading.digits.nonempty.inexhaustibility *)
Lemma inexhaustibility
  : forall {A : Type} (F : Literal.DEC.Unsigned -> A) (m : List Utf8) (r : List Utf8),
      ~ (match read_digits m with
        | Product.introduction Literal.DEC.Unsigned.End _ =>
            match m with
            | []      => Result.Error (Error.UnexpectedEnd, [])%prod
            | d :: l' => Result.Error (Error.UnexpectedCharacter, d :: l')%prod
            end
        | Product.introduction x l'' => Result.Ok (F x, l'')%prod
        end = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros A F m r e.
  match (read_digits &m) with | d' r' end.
  match &d' with | | t | t | t | t | t | t | t | t | t | t end.
  - match &m with | | d l' end.
    + ex (refusal.reason &e) quodlibet.
    + ex (refusal.reason &e) quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
  - ex &e quodlibet.
Qed.

End nonempty. (* reading.digits.nonempty *)

End digits. (* reading.digits *)

Module integer. (* reading.integer *)

(* [read_integer] reads back the digits of a [Bin], when no digit follows
 * them: they open with a digit from 1, so they are not taken for a [0].
 *)
(* reading.integer.inversion *)
Theorem inversion
  : forall (p : Bin) (l : List Utf8),
      read_digits l = (Literal.DEC.Unsigned.End, l)%prod ->
      read_integer (Utf8.String.convert.into.list (Utf8.String.convert.from.decimal (Bin.convert.into.decimal p)) ++ l)
      = Result.Ok (Bin.convert.into.decimal p, l)%prod.
Proof.
  intros p l h.
  let proof positive := Bin.decimal.leading.positivity &p.
  let proof digits := reading.digits.inversion (Bin.convert.into.decimal &p) &l &h.
  simpl read_integer in |- *.
  leibniz &digits in |- *.
  match (Bin.convert.into.decimal &p) with | | d | d | d | d | d | d | d | d | d | d end.
  - ex &positive quodlibet.
  - ex &positive quodlibet.
  - simpl in |- *. quod idem est.
  - simpl in |- *. quod idem est.
  - simpl in |- *. quod idem est.
  - simpl in |- *. quod idem est.
  - simpl in |- *. quod idem est.
  - simpl in |- *. quod idem est.
  - simpl in |- *. quod idem est.
  - simpl in |- *. quod idem est.
  - simpl in |- *. quod idem est.
Qed.

(* reading.integer.consumption *)
Theorem consumption
  : forall (l : List Utf8) (i : Literal.DEC.Unsigned) (r : List Utf8),
      read_integer l = Result.Ok (i, r)%prod -> forsome (p : List Utf8), l = p ++ r.
Proof.
  intros l i r e.
  match &l with | | c l' end.
  - simpl in &e.
    ex &e quodlibet.
  - simpl read_integer in &e.
    match (is_byte &c 0x30%byte) with | | end.
    + match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
      exists (&c :: []).
      simpl in |- *.
      leibniz &er in |- *.
      quod idem est.
    + let proof d := reading.digits.consumption (&c :: &l').
      match (read_digits (&c :: &l')) with | d' r' end.
      simpl in &d.
      match &d' with | | t | t | t | t | t | t | t | t | t | t end.
      * ex &e quodlibet.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
      * match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso &d.
Qed.

(* reading.integer.inexhaustibility *)
Theorem inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (read_integer l = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros l r e.
  match &l with | | c l' end.
  - simpl in &e.
    ex (refusal.reason &e) quodlibet.
  - simpl read_integer in &e.
    match (is_byte &c 0x30%byte) with | | end.
    + ex &e quodlibet.
    + match (read_digits (&c :: &l')) with | d' r' end.
      match &d' with | | t | t | t | t | t | t | t | t | t | t end.
      * ex (refusal.reason &e) quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
Qed.

End integer. (* reading.integer *)

Module fraction. (* reading.fraction *)

(* reading.fraction.consumption *)
Theorem consumption
  : forall (l : List Utf8) (f : Option Literal.DEC.Unsigned) (r : List Utf8),
      read_fraction l = Result.Ok (f, r)%prod -> forsome (p : List Utf8), l = p ++ r.
Proof.
  intros l f r e.
  match &l with | | c l' end.
  - simpl in &e.
    match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    exists [].
    leibniz <- &er in |- *.
    simpl in |- *.
    quod idem est.
  - simpl read_fraction in &e.
    match (is_byte &c 0x2e%byte) with | | end.
    + match
        (reading.digits.nonempty.consumption Some _ &l' _ _
          (reading.digits.nonempty.refusal &l') &e)
      with
      | introduction p ep
      end.
      exists (&c :: &p).
      simpl in |- *.
      leibniz <- &ep in |- *.
      quod idem est.
    + match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
      exists [].
      leibniz <- &er in |- *.
      simpl in |- *.
      quod idem est.
Qed.

(* reading.fraction.inexhaustibility *)
Theorem inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (read_fraction l = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros l r e.
  match &l with | | c l' end.
  - simpl in &e.
    ex &e quodlibet.
  - simpl read_fraction in &e.
    match (is_byte &c 0x2e%byte) with | | end.
    + match (read_digits &l') with | d' r' end.
      match &d' with | | t | t | t | t | t | t | t | t | t | t end.
      * match &l' with | | d l'' end.
        -- ex (refusal.reason &e) quodlibet.
        -- ex (refusal.reason &e) quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + ex &e quodlibet.
Qed.

End fraction. (* reading.fraction *)

Module number. (* reading.number *)

(* reading.number.unsigned *)
Lemma unsigned
  : forall (p : Bin) (r : List Utf8) (x : SignedBin) (l : List Utf8),
      read_digits r = (Literal.DEC.Unsigned.End, r)%prod ->
      read_fraction r = Result.Ok (None, r)%prod ->
      read_exponent r = Result.Ok (x, l)%prod ->
      read_unsigned (Utf8.String.convert.into.list (Utf8.String.convert.from.decimal (Bin.convert.into.decimal p)) ++ r)
      = Result.Ok ((Bin0.Positive p, x), l)%prod.
Proof.
  intros p r x l hd hf he.
  let proof hi := reading.integer.inversion &p &r &hd.
  let proof value := Bin0.decimal.section (Bin0.Positive &p).
  simpl in &value.
  simpl read_unsigned in |- *.
  leibniz &hi in |- *.
  simpl in |- *.
  leibniz &hf in |- *.
  simpl in |- *.
  leibniz &he in |- *.
  simpl in |- *.
  leibniz &value in |- *.
  quod idem est.
Qed.

(* A text that opens with a digit is read with no sign. *)
(* reading.number.positivity *)
Lemma positivity
  : forall (p : Bin) (r : List Utf8),
      read_number (Utf8.String.convert.into.list (Utf8.String.convert.from.decimal (Bin.convert.into.decimal p)) ++ r)
      = Result.map (Product.map_first (Product.map_first SignedBin.convert.from.b0))
          (read_unsigned (Utf8.String.convert.into.list (Utf8.String.convert.from.decimal (Bin.convert.into.decimal p)) ++ r)).
Proof.
  intros p r.
  let proof positive := Bin.decimal.leading.positivity &p.
  match (Bin.convert.into.decimal &p) with | | d | d | d | d | d | d | d | d | d | d end.
  - ex &positive quodlibet.
  - ex &positive quodlibet.
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
Qed.

Module exponent. (* reading.number.exponent *)

(* An exponent [e] and the digits of a [Bin] is read as that [Bin]. *)
(* reading.number.exponent.positive *)
Lemma positive
  : forall (q : Bin) (l : List Utf8),
      read_digits l = (Literal.DEC.Unsigned.End, l)%prod ->
      read_exponent
        (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal q))%utf8 ++ l)
      = Result.Ok (SignedBin.Positive q, l)%prod.
Proof.
  intros q l hd.
  let proof digits := reading.digits.inversion (Bin.convert.into.decimal &q) &l &hd.
  let proof value := Bin0.decimal.section (Bin0.Positive &q).
  simpl in &value.
  let proof positive := Bin.decimal.leading.positivity &q.
  lemma unfolded
    : read_exponent
        (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q))%utf8 ++ &l)
      = match read_digits (Utf8.String.convert.into.list (Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q)) ++ &l) with
        | Product.introduction Literal.DEC.Unsigned.End _ =>
            match Utf8.String.convert.into.list (Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q)) ++ &l with
            | []      => Result.Error (Error.UnexpectedEnd, [])%prod
            | d :: l' => Result.Error (Error.UnexpectedCharacter, d :: l')%prod
            end
        | Product.introduction y l' =>
            Result.Ok (SignedBin.convert.from.b0 (Bin0.convert.from.decimal 0%b0 y), l')%prod
        end.
  {
    match (Bin.convert.into.decimal &q) with | | d | d | d | d | d | d | d | d | d | d end.
    - ex &positive quodlibet.
    - ex &positive quodlibet.
    - ipso (Identity.reflexivity _).
    - ipso (Identity.reflexivity _).
    - ipso (Identity.reflexivity _).
    - ipso (Identity.reflexivity _).
    - ipso (Identity.reflexivity _).
    - ipso (Identity.reflexivity _).
    - ipso (Identity.reflexivity _).
    - ipso (Identity.reflexivity _).
    - ipso (Identity.reflexivity _).
  }
  leibniz &unfolded, &digits in |- *.
  match (Bin.convert.into.decimal &q) with | | d | d | d | d | d | d | d | d | d | d end.
  - ex &positive quodlibet.
  - ex &positive quodlibet.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
Qed.

(* An exponent [e-] and the digits of a [Bin] is read as its negation. *)
(* reading.number.exponent.negative *)
Lemma negative
  : forall (q : Bin) (l : List Utf8),
      read_digits l = (Literal.DEC.Unsigned.End, l)%prod ->
      read_exponent
        (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal q)))%utf8 ++ l)
      = Result.Ok (SignedBin.Negative q, l)%prod.
Proof.
  intros q l hd.
  let proof digits := reading.digits.inversion (Bin.convert.into.decimal &q) &l &hd.
  let proof value := Bin0.decimal.section (Bin0.Positive &q).
  simpl in &value.
  let proof positive := Bin.decimal.leading.positivity &q.
  lemma unfolded
    : read_exponent
        (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q)))%utf8 ++ &l)
      = match read_digits (Utf8.String.convert.into.list (Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q)) ++ &l) with
        | Product.introduction Literal.DEC.Unsigned.End _ =>
            match Utf8.String.convert.into.list (Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q)) ++ &l with
            | []      => Result.Error (Error.UnexpectedEnd, [])%prod
            | d :: l' => Result.Error (Error.UnexpectedCharacter, d :: l')%prod
            end
        | Product.introduction y l' =>
            Result.Ok (SignedBin.negate (SignedBin.convert.from.b0 (Bin0.convert.from.decimal 0%b0 y)), l')%prod
        end.
  {
    ipso (Identity.reflexivity _).
  }
  leibniz &unfolded, &digits in |- *.
  match (Bin.convert.into.decimal &q) with | | d | d | d | d | d | d | d | d | d | d end.
  - ex &positive quodlibet.
  - ex &positive quodlibet.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
  - simpl in &value |- *. leibniz &value in |- *. simpl in |- *. quod idem est.
Qed.

(* reading.number.exponent.consumption *)
Lemma consumption
  : forall (l : List Utf8) (x : SignedBin) (r : List Utf8),
      read_exponent l = Result.Ok (x, r)%prod -> forsome (p : List Utf8), l = p ++ r.
Proof.
  intros l x r e.
  match &l with | | c l' end.
  - simpl in &e.
    match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    exists [].
    leibniz <- &er in |- *.
    simpl in |- *.
    quod idem est.
  - simpl read_exponent in &e.
    match ((is_byte &c 0x65%byte || is_byte &c 0x45%byte)%bool) with | | end.
    + match &l' with | | s l'' end.
      * simpl in &e.
        ex &e quodlibet.
      * match (is_byte &s 0x2d%byte) with | | end.
        -- match
            (reading.digits.nonempty.consumption _ _ &l'' _ _
              (reading.digits.nonempty.refusal &l'') &e)
          with
          | introduction p ep
          end.
          exists (&c :: &s :: &p).
          simpl in |- *.
          leibniz <- &ep in |- *.
          quod idem est.
        -- match (is_byte &s 0x2b%byte) with | | end.
          ++ match
              (reading.digits.nonempty.consumption _ _ &l'' _ _
                (reading.digits.nonempty.refusal &l'') &e)
            with
            | introduction p ep
            end.
            exists (&c :: &s :: &p).
            simpl in |- *.
            leibniz <- &ep in |- *.
            quod idem est.
          ++ match
              (reading.digits.nonempty.consumption _ _ (&s :: &l'') _ _
                (reading.digits.nonempty.refusal (&s :: &l'')) &e)
            with
            | introduction p ep
            end.
            exists (&c :: &p).
            simpl in |- *.
            leibniz <- &ep in |- *.
            quod idem est.
    + match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
      exists [].
      leibniz <- &er in |- *.
      simpl in |- *.
      quod idem est.
Qed.

(* reading.number.exponent.inexhaustibility *)
Lemma inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (read_exponent l = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros l r e.
  match &l with | | c l' end.
  - simpl in &e.
    ex &e quodlibet.
  - simpl read_exponent in &e.
    match ((is_byte &c 0x65%byte || is_byte &c 0x45%byte)%bool) with | | end.
    + match &l' with | | s l'' end.
      * simpl in &e.
        ex (refusal.reason &e) quodlibet.
      * match (is_byte &s 0x2d%byte) with | | end.
        -- ipso (reading.digits.nonempty.inexhaustibility _ &l'' &r &e).
        -- match (is_byte &s 0x2b%byte) with | | end.
          ++ ipso (reading.digits.nonempty.inexhaustibility _ &l'' &r &e).
          ++ ipso (reading.digits.nonempty.inexhaustibility _ (&s :: &l'') &r &e).
    + ex &e quodlibet.
Qed.

End exponent. (* reading.number.exponent *)

(* A [0] is read as the magnitude 0. *)
(* reading.number.zero *)
Lemma zero
  : forall (r : List Utf8) (x : SignedBin) (l : List Utf8),
      read_fraction r = Result.Ok (None, r)%prod ->
      read_exponent r = Result.Ok (x, l)%prod ->
      read_unsigned (Utf8.String.convert.into.list "0"%utf8 ++ r) = Result.Ok ((0%b0, x), l)%prod.
Proof.
  intros r x l hf he.
  simpl read_unsigned in |- *.
  simpl in |- *.
  leibniz &hf in |- *.
  simpl in |- *.
  leibniz &he in |- *.
  simpl in |- *.
  quod idem est.
Qed.

Module mantissa. (* reading.number.mantissa *)

(* A [-] and the digits of a [Bin] is read as its negation. *)
(* reading.number.mantissa.negative *)
Lemma negative
  : forall (p : Bin) (r : List Utf8) (x : SignedBin) (l : List Utf8),
      read_digits r = (Literal.DEC.Unsigned.End, r)%prod ->
      read_fraction r = Result.Ok (None, r)%prod ->
      read_exponent r = Result.Ok (x, l)%prod ->
      read_number (Utf8.String.convert.into.list ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal p))%utf8 ++ r)
      = Result.Ok ((SignedBin.Negative p, x), l)%prod.
Proof.
  intros p r x l hd hf he.
  lemma signed
    : read_number (Utf8.String.convert.into.list ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &p))%utf8 ++ &r)
      = Result.map
          (Product.map_first
            (Product.map_first (fun (n : Bin0) . SignedBin.negate (SignedBin.convert.from.b0 n))))
          (read_unsigned (Utf8.String.convert.into.list (Utf8.String.convert.from.decimal (Bin.convert.into.decimal &p)) ++ &r)).
  {
    ipso (Identity.reflexivity _).
  }
  leibniz &signed, (reading.number.unsigned &p &r &x &l &hd &hf &he) in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* The digits of a [Bin] are read as that [Bin]. *)
(* reading.number.mantissa.positive *)
Lemma positive
  : forall (p : Bin) (r : List Utf8) (x : SignedBin) (l : List Utf8),
      read_digits r = (Literal.DEC.Unsigned.End, r)%prod ->
      read_fraction r = Result.Ok (None, r)%prod ->
      read_exponent r = Result.Ok (x, l)%prod ->
      read_number (Utf8.String.convert.into.list (Utf8.String.convert.from.decimal (Bin.convert.into.decimal p)) ++ r)
      = Result.Ok ((SignedBin.Positive p, x), l)%prod.
Proof.
  intros p r x l hd hf he.
  leibniz (reading.number.positivity &p &r), (reading.number.unsigned &p &r &x &l &hd &hf &he)
    in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* A [0] is read as the mantissa 0. *)
(* reading.number.mantissa.zero *)
Lemma zero
  : forall (r : List Utf8) (x : SignedBin) (l : List Utf8),
      read_fraction r = Result.Ok (None, r)%prod ->
      read_exponent r = Result.Ok (x, l)%prod ->
      read_number (Utf8.String.convert.into.list "0"%utf8 ++ r) = Result.Ok ((SignedBin.Zero, x), l)%prod.
Proof.
  intros r x l hf he.
  lemma signed
    : read_number (Utf8.String.convert.into.list "0"%utf8 ++ &r)
      = Result.map (Product.map_first (Product.map_first SignedBin.convert.from.b0))
          (read_unsigned (Utf8.String.convert.into.list "0"%utf8 ++ &r)).
  {
    ipso (Identity.reflexivity _).
  }
  leibniz &signed, (reading.number.zero &r &x &l &hf &he) in |- *.
  simpl in |- *.
  quod idem est.
Qed.

End mantissa. (* reading.number.mantissa *)

(* The text of [concat s t] followed by [l] is that of [s] followed by that of
 * [t] and [l].
 *)
(* reading.number.composition *)
Lemma composition
  : forall (s : Utf8.String) (t : Utf8.String) (l : List Utf8),
      Utf8.String.convert.into.list (s ++ t)%utf8 ++ l = Utf8.String.convert.into.list s ++ (Utf8.String.convert.into.list t ++ l).
Proof.
  intros s t l.
  ipso (List.concatenation.associativity (Utf8.String.convert.into.list &s) (Utf8.String.convert.into.list &t) &l).
Qed.

(* reading.number.inversion *)
Theorem inversion
  : forall (m : SignedBin) (x : SignedBin) (l : List Utf8),
      read_digits l = (Literal.DEC.Unsigned.End, l)%prod ->
      read_fraction l = Result.Ok (None, l)%prod ->
      read_exponent l = Result.Ok (SignedBin.Zero, l)%prod ->
      read_number (Utf8.String.convert.into.list (generator.utf8_string (Json.Number m x)) ++ l)
      = Result.Ok ((m, x), l)%prod.
Proof.
  intros m x l hd hf he.
  match &x with | q | | q end.
  - let proof hdq
      : read_digits
          (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q)))%utf8 ++ &l)
        = (Literal.DEC.Unsigned.End,
            Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q)))%utf8
              ++ &l)%prod
      := Identity.reflexivity _.
    let proof hfq
      : read_fraction
          (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q)))%utf8 ++ &l)
        = Result.Ok
            (None,
              Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q)))%utf8
                ++ &l)%prod
      := Identity.reflexivity _.
    let proof heq := reading.number.exponent.negative &q &l &hd.
    match &m with | p | | p end.
    + lemma text
        : Utf8.String.convert.into.list
            (generator.utf8_string (Json.Number (SignedBin.Negative &p) (SignedBin.Negative &q)))
            ++ &l
          = Utf8.String.convert.into.list ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &p))%utf8
            ++ (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q)))%utf8
                ++ &l).
      {
        ipso
          (reading.number.composition
            ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &p))%utf8
            ("e" ++ ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q)))%utf8
            &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.mantissa.negative &p _ (SignedBin.Negative &q) &l &hdq &hfq &heq).
    + lemma text
        : Utf8.String.convert.into.list (generator.utf8_string (Json.Number SignedBin.Zero (SignedBin.Negative &q))) ++ &l
          = Utf8.String.convert.into.list "0"%utf8
            ++ (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q)))%utf8
                ++ &l).
      {
        ipso
          (reading.number.composition
            "0"%utf8 ("e" ++ ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q)))%utf8 &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.mantissa.zero _ (SignedBin.Negative &q) &l &hfq &heq).
    + lemma text
        : Utf8.String.convert.into.list
            (generator.utf8_string (Json.Number (SignedBin.Positive &p) (SignedBin.Negative &q)))
            ++ &l
          = Utf8.String.convert.into.list (Utf8.String.convert.from.decimal (Bin.convert.into.decimal &p))
            ++ (Utf8.String.convert.into.list ("e" ++ ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q)))%utf8
                ++ &l).
      {
        ipso
          (reading.number.composition
            (Utf8.String.convert.from.decimal (Bin.convert.into.decimal &p))
            ("e" ++ ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q)))%utf8
            &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.mantissa.positive &p _ (SignedBin.Negative &q) &l &hdq &hfq &heq).
  - match &m with | p | | p end.
    + lemma text
        : Utf8.String.convert.into.list (generator.utf8_string (Json.Number (SignedBin.Negative &p) SignedBin.Zero)) ++ &l
          = Utf8.String.convert.into.list ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &p))%utf8 ++ &l.
      {
        ipso (Identity.reflexivity _).
      }
      leibniz &text in |- *.
      ipso (reading.number.mantissa.negative &p &l SignedBin.Zero &l &hd &hf &he).
    + lemma text
        : Utf8.String.convert.into.list (generator.utf8_string (Json.Number SignedBin.Zero SignedBin.Zero)) ++ &l
          = Utf8.String.convert.into.list "0"%utf8 ++ &l.
      {
        ipso (Identity.reflexivity _).
      }
      leibniz &text in |- *.
      ipso (reading.number.mantissa.zero &l SignedBin.Zero &l &hf &he).
    + lemma text
        : Utf8.String.convert.into.list (generator.utf8_string (Json.Number (SignedBin.Positive &p) SignedBin.Zero)) ++ &l
          = Utf8.String.convert.into.list (Utf8.String.convert.from.decimal (Bin.convert.into.decimal &p)) ++ &l.
      {
        ipso (Identity.reflexivity _).
      }
      leibniz &text in |- *.
      ipso (reading.number.mantissa.positive &p &l SignedBin.Zero &l &hd &hf &he).
  - let proof hdq
      : read_digits
          (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q))%utf8 ++ &l)
        = (Literal.DEC.Unsigned.End,
            Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q))%utf8 ++ &l)%prod
      := Identity.reflexivity _.
    let proof hfq
      : read_fraction
          (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q))%utf8 ++ &l)
        = Result.Ok
            (None,
              Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q))%utf8 ++ &l)%prod
      := Identity.reflexivity _.
    let proof heq := reading.number.exponent.positive &q &l &hd.
    match &m with | p | | p end.
    + lemma text
        : Utf8.String.convert.into.list
            (generator.utf8_string (Json.Number (SignedBin.Negative &p) (SignedBin.Positive &q)))
            ++ &l
          = Utf8.String.convert.into.list ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &p))%utf8
            ++ (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q))%utf8 ++ &l).
      {
        ipso
          (reading.number.composition
            ("-" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &p))%utf8
            ("e" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q))%utf8
            &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.mantissa.negative &p _ (SignedBin.Positive &q) &l &hdq &hfq &heq).
    + lemma text
        : Utf8.String.convert.into.list (generator.utf8_string (Json.Number SignedBin.Zero (SignedBin.Positive &q))) ++ &l
          = Utf8.String.convert.into.list "0"%utf8
            ++ (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q))%utf8 ++ &l).
      {
        ipso
          (reading.number.composition
            "0"%utf8 ("e" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q))%utf8 &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.mantissa.zero _ (SignedBin.Positive &q) &l &hfq &heq).
    + lemma text
        : Utf8.String.convert.into.list
            (generator.utf8_string (Json.Number (SignedBin.Positive &p) (SignedBin.Positive &q)))
            ++ &l
          = Utf8.String.convert.into.list (Utf8.String.convert.from.decimal (Bin.convert.into.decimal &p))
            ++ (Utf8.String.convert.into.list ("e" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q))%utf8 ++ &l).
      {
        ipso
          (reading.number.composition
            (Utf8.String.convert.from.decimal (Bin.convert.into.decimal &p))
            ("e" ++ Utf8.String.convert.from.decimal (Bin.convert.into.decimal &q))%utf8
            &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.mantissa.positive &p _ (SignedBin.Positive &q) &l &hdq &hfq &heq).
Qed.

Module unsigned. (* reading.number.unsigned *)

(* reading.number.unsigned.consumption *)
Lemma consumption
  : forall (l : List Utf8) (n : Bin0 * SignedBin) (r : List Utf8),
      read_unsigned l = Result.Ok (n, r)%prod -> forsome (p : List Utf8), l = p ++ r.
Proof.
  intros l n r e.
  simpl read_unsigned in &e.
  match (read_integer &l) with | q1 | e1 end |- E1.
  - match &q1 with | i l1 end.
    match (read_fraction &l1) with | q2 | e2 end |- E2.
    + match &q2 with | f l2 end.
      match (read_exponent &l2) with | q3 | e3 end |- E3.
      * match &q3 with | x l3 end.
        lemma er : &l3 = &r.
        {
          match &f with | | f' end.
          - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
            ipso &er.
          - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
            ipso &er.
        }
        leibniz <- &er in |- *.
        ipso
          (List.concatenation.suffix.transitivity &l &l1 &l3
            (reading.integer.consumption &l &i &l1 &E1)
            (List.concatenation.suffix.transitivity &l1 &l2 &l3
              (reading.fraction.consumption &l1 &f &l2 &E2)
              (reading.number.exponent.consumption &l2 &x &l3 &E3))).
      * ex &e quodlibet.
    + ex &e quodlibet.
  - ex &e quodlibet.
Qed.

(* reading.number.unsigned.inexhaustibility *)
Lemma inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (read_unsigned l = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros l r e.
  simpl read_unsigned in &e.
  match (read_integer &l) with | q1 | e1 end |- E1.
  - match &q1 with | i l1 end.
    match (read_fraction &l1) with | q2 | e2 end |- E2.
    + match &q2 with | f l2 end.
      match (read_exponent &l2) with | q3 | e3 end |- E3.
      * match &q3 with | x l3 end.
        match &f with | | f' end.
        -- ex &e quodlibet.
        -- ex &e quodlibet.
      * leibniz (Result.error.injectivity &e) in &E3.
        ipso (reading.number.exponent.inexhaustibility &l2 &r &E3).
    + leibniz (Result.error.injectivity &e) in &E2.
      ipso (reading.fraction.inexhaustibility &l1 &r &E2).
  - leibniz (Result.error.injectivity &e) in &E1.
    ipso (reading.integer.inexhaustibility &l &r &E1).
Qed.

End unsigned. (* reading.number.unsigned *)

(* reading.number.consumption *)
Theorem consumption
  : forall (l : List Utf8) (n : SignedBin * SignedBin) (r : List Utf8),
      read_number l = Result.Ok (n, r)%prod -> forsome (p : List Utf8), l = p ++ r.
Proof.
  intros l n r e.
  simpl read_number in &e.
  match &l with | | c l' end.
  - match (read_unsigned []) with | q | f end |- E.
    + match &q with | z r' end.
      simpl in &e.
      match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
      leibniz <- &er in |- *.
      ipso (reading.number.unsigned.consumption [] &z &r' &E).
    + simpl in &e.
      ex &e quodlibet.
  - match (is_byte &c 0x2d%byte) with | | end.
    + match (read_unsigned &l') with | q | f end |- E.
      * match &q with | z r' end.
        simpl in &e.
        match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        match (reading.number.unsigned.consumption &l' &z &r' &E) with | introduction p ep end.
        exists (&c :: &p).
        simpl in |- *.
        leibniz <- &er, <- &ep in |- *.
        quod idem est.
      * simpl in &e.
        ex &e quodlibet.
    + match (read_unsigned (&c :: &l')) with | q | f end |- E.
      * match &q with | z r' end.
        simpl in &e.
        match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso (reading.number.unsigned.consumption (&c :: &l') &z &r' &E).
      * simpl in &e.
        ex &e quodlibet.
Qed.

(* reading.number.inexhaustibility *)
Theorem inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (read_number l = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros l r e.
  simpl read_number in &e.
  match &l with | | c l' end.
  - match (read_unsigned []) with | q | f end |- E.
    + simpl in &e.
      ex &e quodlibet.
    + simpl in &e.
      leibniz (Result.error.injectivity &e) in &E.
      ipso (reading.number.unsigned.inexhaustibility [] &r &E).
  - match (is_byte &c 0x2d%byte) with | | end.
    + match (read_unsigned &l') with | q | f end |- E.
      * simpl in &e.
        ex &e quodlibet.
      * simpl in &e.
        leibniz (Result.error.injectivity &e) in &E.
        ipso (reading.number.unsigned.inexhaustibility &l' &r &E).
    + match (read_unsigned (&c :: &l')) with | q | f end |- E.
      * simpl in &e.
        ex &e quodlibet.
      * simpl in &e.
        leibniz (Result.error.injectivity &e) in &E.
        ipso (reading.number.unsigned.inexhaustibility (&c :: &l') &r &E).
Qed.

End number. (* reading.number *)

Module character. (* reading.character *)

(* [read_characters] reads back one character as [escape] writes it. A
 * character of one byte is split into its 128 values, every one of which
 * both sides compute; a longer one is written as it is.
 *)
(* reading.character.inversion *)
Theorem inversion
  : forall (c : Utf8) (l : List Utf8),
      read_characters (Utf8.String.convert.into.list (escape c) ++ l)
      = Result.map (Product.map_first (fun (s : List Utf8) . c :: s)) (read_characters l).
Proof.
  intros c l.
  match &c with | x p | x y p | x y z p | x y z w p end.
  - match &x with | b7 b6 b5 b4 b3 b2 b1 b0 end.
    match &b7 with | | end.
    + match &p with end.
      match &b6 with | | end; match &b5 with | | end; match &b4 with | | end;
        match &b3 with | | end; match &b2 with | | end; match &b1 with | | end;
        match &b0 with | | end; ipso (Identity.reflexivity _).
    + simpl in &p.
      ex &p quodlibet.
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
Qed.

End character. (* reading.character *)

Module characters. (* reading.characters *)

(* [read_characters] reads back the characters [quote] writes, up to the
 * closing quotation mark.
 *)
(* reading.characters.inversion *)
Theorem inversion
  : forall (cs : List Utf8) (l : List Utf8),
      read_characters
        (Utf8.String.convert.into.list
          (List.fold_right (fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
            Utf8.String.empty cs)
          ++ (Utf8.String.convert.into.list """"%utf8 ++ l))
      = Result.Ok (cs, l)%prod.
Proof.
  intros cs l.
  match &cs with | | c cs' by IH end per List.induction.
  - ipso (Identity.reflexivity _).
  - lemma step
      : read_characters
          (Utf8.String.convert.into.list
            (List.fold_right (fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
              Utf8.String.empty (&c :: &cs'))
            ++ (Utf8.String.convert.into.list """"%utf8 ++ &l))
        = read_characters
            (Utf8.String.convert.into.list (escape &c)
              ++ (Utf8.String.convert.into.list
                    (List.fold_right (fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
                      Utf8.String.empty &cs')
                  ++ (Utf8.String.convert.into.list """"%utf8 ++ &l))).
    {
      leibniz
        <- (reading.number.composition
              (escape &c)
              (List.fold_right (fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
                Utf8.String.empty &cs')
              (Utf8.String.convert.into.list """"%utf8 ++ &l))
        in |- *.
      ipso (Identity.reflexivity _).
    }
    leibniz
      &step,
      (reading.character.inversion
        &c
        (Utf8.String.convert.into.list
          (List.fold_right (fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
            Utf8.String.empty &cs')
          ++ (Utf8.String.convert.into.list """"%utf8 ++ &l))),
      &IH
      in |- *.
    simpl in |- *.
    quod idem est.
Qed.

Module consumption. (* reading.characters.consumption *)

(* reading.characters.consumption.prepending *)
Lemma prepending
  : forall (c : Utf8) (m : List Utf8) (cs : List Utf8) (r : List Utf8),
      (forall (cs' : List Utf8) (r' : List Utf8),
        read_characters m = Result.Ok (cs', r')%prod ->
        forsome (p : List Utf8), m = p ++ r') ->
      Result.map (Product.map_first (fun (s : List Utf8) . c :: s)) (read_characters m)
      = Result.Ok (cs, r)%prod ->
      forsome (p : List Utf8), m = p ++ r.
Proof.
  intros c m cs r h e.
  match (read_characters &m) with | q | f end |- E.
  - match &q with | cs' r' end.
    simpl in &e.
    match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso (&h &cs' &r' (Identity.reflexivity _)).
  - simpl in &e.
    ex &e quodlibet.
Qed.

(* reading.characters.consumption.decoding *)
Lemma decoding
  : forall (o : Option Utf8) (w : Error * List Utf8) (m : List Utf8) (cs : List Utf8)
      (r : List Utf8),
      (forall (cs' : List Utf8) (r' : List Utf8),
        read_characters m = Result.Ok (cs', r')%prod ->
        forsome (p : List Utf8), m = p ++ r') ->
      match o with
      | None   => Result.Error w
      | Some c =>
          Result.map (Product.map_first (fun (s : List Utf8) . c :: s)) (read_characters m)
      end = Result.Ok (cs, r)%prod ->
      forsome (p : List Utf8), m = p ++ r.
Proof.
  intros o w m cs r h e.
  match &o with | | c end.
  - ex &e quodlibet.
  - ipso (reading.characters.consumption.prepending &c &m &cs &r &h &e).
Qed.

(* Each way [read_characters] goes on reads on a suffix of [l0], so what it
 * hands back is a suffix of [c0 :: l0] once it is one of that suffix.
 *)
(* reading.characters.consumption.step *)
Lemma step
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        forall (cs : List Utf8) (r : List Utf8),
          read_characters s = Result.Ok (cs, r)%prod ->
          forsome (p : List Utf8), s = p ++ r) ->
      forall (cs : List Utf8) (r : List Utf8),
        read_characters (c0 :: l0) = Result.Ok (cs, r)%prod ->
        forsome (p : List Utf8), c0 :: l0 = p ++ r.
Proof.
  intros c0 l0 IH cs r e.
  simpl in &e.
  match (is_byte &c0 0x22%byte) with | | end.
  - match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    exists (&c0 :: []).
    simpl in |- *.
    leibniz &er in |- *.
    quod idem est.
  - match (is_byte &c0 0x5c%byte) with | | end.
    + match &l0 with | | x l1 end.
      * ex &e quodlibet.
      * match (unescape &x) with | | c' end.
        -- match (is_byte &x 0x75%byte) with | | end.
          ++ match &l1 with | | h3 l2 end.
              { ex &e quodlibet. }
              match &l2 with | | h2 l3 end.
              { ex &e quodlibet. }
              match &l3 with | | h1 l4 end.
              { ex &e quodlibet. }
              match &l4 with | | h0 l5 end.
              { ex &e quodlibet. }
              match (code_unit &h3 &h2 &h1 &h0) with | | high end.
              { ex &e quodlibet. }
              match ((Bin0.less_than_or_equal_to 1101100000000000%b0 &high
                      && Bin0.less_than_or_equal_to &high 1101101111111111%b0)%bool)
              with | | end.
              ** match &l5 with | | b l6 end.
                { ex &e quodlibet. }
                match &l6 with | | u l7 end.
                { ex &e quodlibet. }
                match &l7 with | | k3 l8 end.
                { ex &e quodlibet. }
                match &l8 with | | k2 l9 end.
                { ex &e quodlibet. }
                match &l9 with | | k1 l10 end.
                { ex &e quodlibet. }
                match &l10 with | | k0 l11 end.
                { ex &e quodlibet. }
                match ((is_byte &b 0x5c%byte && is_byte &u 0x75%byte)%bool) with | | end.
                { match (code_unit &k3 &k2 &k1 &k0) with | | low end.
                  { ex &e quodlibet. }
                  match
                    ((Bin0.less_than_or_equal_to 1101110000000000%b0 &low
                      && Bin0.less_than_or_equal_to &low 1101111111111111%b0)%bool)
                  with | | end.
                  { match
                      (reading.characters.consumption.decoding _ _ &l11 &cs &r
                        (fun (cs' : List Utf8) (r' : List Utf8) .
                          &IH &l11
                            (Exists.introduction
                              (&x :: &h3 :: &h2 :: &h1 :: &h0 :: &b :: &u
                                :: &k3 :: &k2 :: &k1 :: &k0 :: [])
                              (Identity.reflexivity _))
                            cs' r')
                        &e)
                    with | introduction p ep end.
                    exists
                      (&c0 :: &x :: &h3 :: &h2 :: &h1 :: &h0 :: &b :: &u
                        :: &k3 :: &k2 :: &k1 :: &k0 :: &p).
                    simpl in |- *.
                    leibniz <- &ep in |- *.
                    quod idem est. }
                  ex &e quodlibet. }
                ex &e quodlibet.
              ** match
                  (reading.characters.consumption.decoding _ _ &l5 &cs &r
                    (fun (cs' : List Utf8) (r' : List Utf8) .
                      &IH &l5
                        (Exists.introduction (&x :: &h3 :: &h2 :: &h1 :: &h0 :: [])
                          (Identity.reflexivity _))
                        cs' r')
                    &e)
                with | introduction p ep end.
                exists (&c0 :: &x :: &h3 :: &h2 :: &h1 :: &h0 :: &p).
                simpl in |- *.
                leibniz <- &ep in |- *.
                quod idem est.
          ++ ex &e quodlibet.
        -- match
            (reading.characters.consumption.prepending &c' &l1 &cs &r
              (fun (cs' : List Utf8) (r' : List Utf8) .
                &IH &l1 (Exists.introduction (&x :: []) (Identity.reflexivity _)) cs' r')
              &e)
          with | introduction p ep end.
          exists (&c0 :: &x :: &p).
          simpl in |- *.
          leibniz <- &ep in |- *.
          quod idem est.
    + match (is_control &c0) with | | end.
      * ex &e quodlibet.
      * match
          (reading.characters.consumption.prepending &c0 &l0 &cs &r
            (fun (cs' : List Utf8) (r' : List Utf8) .
              &IH &l0 (Exists.introduction [] (Identity.reflexivity _)) cs' r')
            &e)
        with | introduction p ep end.
        exists (&c0 :: &p).
        simpl in |- *.
        leibniz <- &ep in |- *.
        quod idem est.
Qed.

End consumption. (* reading.characters.consumption *)

(* [read_characters] goes on past more than one character at a time, so the
 * induction runs over every suffix of [l] at once.
 *)
(* reading.characters.consumption *)
Theorem consumption
  : forall (l : List Utf8) (cs : List Utf8) (r : List Utf8),
      read_characters l = Result.Ok (cs, r)%prod -> forsome (p : List Utf8), l = p ++ r.
Proof.
  lemma all
    : forall (l : List Utf8) (s : List Utf8), (forsome (q : List Utf8), l = q ++ s) ->
        forall (cs : List Utf8) (r : List Utf8),
          read_characters s = Result.Ok (cs, r)%prod -> forsome (p : List Utf8), s = p ++ r.
  {
    intro l.
    match &l with | | c0 l0 by IH end per List.induction.
    - intros s h cs r e.
      match &h with | introduction q eq end.
      match &q with | | x q' end.
      + simpl in &eq.
        leibniz <- &eq in &e.
        simpl in &e.
        ex &e quodlibet.
      + simpl in &eq.
        ex &eq quodlibet.
    - intros s h cs r e.
      match &h with | introduction q eq end.
      match &q with | | x q' end.
      + simpl in &eq.
        leibniz <- &eq in &e |- *.
        ipso (reading.characters.consumption.step &c0 &l0 &IH &cs &r &e).
      + simpl in &eq.
        match (List.cons.injectivity &eq) with | _ et end.
        ipso (&IH &s (Exists.introduction &q' &et) &cs &r &e).
  }
  intros l cs r e.
  ipso (&all &l &l (Exists.introduction [] (Identity.reflexivity _)) &cs &r &e).
Qed.

Module inexhaustibility. (* reading.characters.inexhaustibility *)

(* reading.characters.inexhaustibility.prepending *)
Lemma prepending
  : forall (c : Utf8) (m : List Utf8) (r : List Utf8),
      (forall (r' : List Utf8),
        ~ (read_characters m = Result.Error (Error.OutOfFuel, r')%prod)) ->
      ~ (Result.map (Product.map_first (fun (s : List Utf8) . c :: s)) (read_characters m)
        = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros c m r h e.
  match (read_characters &m) with | q | f end |- E.
  - simpl in &e.
    ex &e quodlibet.
  - simpl in &e.
    ipso (&h &r &e).
Qed.

(* reading.characters.inexhaustibility.decoding *)
Lemma decoding
  : forall (o : Option Utf8) (x : List Utf8) (m : List Utf8) (r : List Utf8),
      (forall (r' : List Utf8),
        ~ (read_characters m = Result.Error (Error.OutOfFuel, r')%prod)) ->
      ~ (match o with
        | None   => Result.Error (Error.LoneSurrogate, x)%prod
        | Some c =>
            Result.map (Product.map_first (fun (s : List Utf8) . c :: s)) (read_characters m)
        end = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros o x m r h e.
  match &o with | | c end.
  - ex (refusal.reason &e) quodlibet.
  - ipso (reading.characters.inexhaustibility.prepending &c &m &r &h &e).
Qed.

(* Each way [read_characters] goes on reads on a suffix of [l0], so it never
 * refuses [c0 :: l0] for want of fuel once no such suffix is.
 *)
(* reading.characters.inexhaustibility.step *)
Lemma step
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        forall (r : List Utf8),
          ~ (read_characters s = Result.Error (Error.OutOfFuel, r)%prod)) ->
      forall (r : List Utf8),
        ~ (read_characters (c0 :: l0) = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros c0 l0 IH r e.
  simpl in &e.
  match (is_byte &c0 0x22%byte) with | | end.
  - ex &e quodlibet.
  - match (is_byte &c0 0x5c%byte) with | | end.
    + match &l0 with | | x l1 end.
      * ex (refusal.reason &e) quodlibet.
      * match (unescape &x) with | | c' end.
        -- match (is_byte &x 0x75%byte) with | | end.
          ++ match &l1 with | | h3 l2 end.
              { ex (refusal.reason &e) quodlibet. }
              match &l2 with | | h2 l3 end.
              { ex (refusal.reason &e) quodlibet. }
              match &l3 with | | h1 l4 end.
              { ex (refusal.reason &e) quodlibet. }
              match &l4 with | | h0 l5 end.
              { ex (refusal.reason &e) quodlibet. }
              match (code_unit &h3 &h2 &h1 &h0) with | | high end.
              { ex (refusal.reason &e) quodlibet. }
              match ((Bin0.less_than_or_equal_to 1101100000000000%b0 &high
                      && Bin0.less_than_or_equal_to &high 1101101111111111%b0)%bool)
              with | | end.
              ** match &l5 with | | b l6 end.
                { ex (refusal.reason &e) quodlibet. }
                match &l6 with | | u l7 end.
                { ex (refusal.reason &e) quodlibet. }
                match &l7 with | | k3 l8 end.
                { ex (refusal.reason &e) quodlibet. }
                match &l8 with | | k2 l9 end.
                { ex (refusal.reason &e) quodlibet. }
                match &l9 with | | k1 l10 end.
                { ex (refusal.reason &e) quodlibet. }
                match &l10 with | | k0 l11 end.
                { ex (refusal.reason &e) quodlibet. }
                match ((is_byte &b 0x5c%byte && is_byte &u 0x75%byte)%bool) with | | end.
                { match (code_unit &k3 &k2 &k1 &k0) with | | low end.
                  { ex (refusal.reason &e) quodlibet. }
                  match
                    ((Bin0.less_than_or_equal_to 1101110000000000%b0 &low
                      && Bin0.less_than_or_equal_to &low 1101111111111111%b0)%bool)
                  with | | end.
                  { ipso
                      (reading.characters.inexhaustibility.decoding _ _ &l11 &r
                        (&IH &l11
                          (Exists.introduction
                            (&x :: &h3 :: &h2 :: &h1 :: &h0 :: &b :: &u
                              :: &k3 :: &k2 :: &k1 :: &k0 :: [])
                            (Identity.reflexivity _)))
                        &e). }
                  ex (refusal.reason &e) quodlibet. }
                ex (refusal.reason &e) quodlibet.
              ** ipso
                  (reading.characters.inexhaustibility.decoding _ _ &l5 &r
                    (&IH &l5
                      (Exists.introduction (&x :: &h3 :: &h2 :: &h1 :: &h0 :: [])
                        (Identity.reflexivity _)))
                    &e).
          ++ ex (refusal.reason &e) quodlibet.
        -- ipso
            (reading.characters.inexhaustibility.prepending &c' &l1 &r
              (&IH &l1 (Exists.introduction (&x :: []) (Identity.reflexivity _)))
              &e).
    + match (is_control &c0) with | | end.
      * ex (refusal.reason &e) quodlibet.
      * ipso
          (reading.characters.inexhaustibility.prepending &c0 &l0 &r
            (&IH &l0 (Exists.introduction [] (Identity.reflexivity _)))
            &e).
Qed.

End inexhaustibility. (* reading.characters.inexhaustibility *)

(* reading.characters.inexhaustibility *)
Theorem inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (read_characters l = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  lemma all
    : forall (l : List Utf8) (s : List Utf8), (forsome (q : List Utf8), l = q ++ s) ->
        forall (r : List Utf8),
          ~ (read_characters s = Result.Error (Error.OutOfFuel, r)%prod).
  {
    intro l.
    match &l with | | c0 l0 by IH end per List.induction.
    - intros s h r e.
      match &h with | introduction q eq end.
      match &q with | | x q' end.
      + simpl in &eq.
        leibniz <- &eq in &e.
        simpl in &e.
        ex (refusal.reason &e) quodlibet.
      + simpl in &eq.
        ex &eq quodlibet.
    - intros s h r e.
      match &h with | introduction q eq end.
      match &q with | | x q' end.
      + simpl in &eq.
        leibniz <- &eq in &e.
        ipso (reading.characters.inexhaustibility.step &c0 &l0 &IH &r &e).
      + simpl in &eq.
        match (List.cons.injectivity &eq) with | _ et end.
        ipso (&IH &s (Exists.introduction &q' &et) &r &e).
  }
  intros l r e.
  ipso (&all &l &l (Exists.introduction [] (Identity.reflexivity _)) &r &e).
Qed.

End characters. (* reading.characters *)

Module string. (* reading.string *)

(* [read_string] reads back a string as [quote] writes it. *)
(* reading.string.inversion *)
Theorem inversion
  : forall (s : Utf8.String) (l : List Utf8),
      read_string (Utf8.String.convert.into.list (quote s) ++ l) = Result.Ok (s, l)%prod.
Proof.
  intros s l.
  match &s with | cs end.
  lemma unfolded
    : read_string (Utf8.String.convert.into.list (quote (Utf8.String.introduction &cs)) ++ &l)
      = Result.map (Product.map_first Utf8.String.convert.from.list)
          (read_characters
            ((Utf8.String.convert.into.list
                (List.fold_right (fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
                  Utf8.String.empty &cs)
                ++ Utf8.String.convert.into.list """"%utf8)
              ++ &l)).
  {
    ipso (Identity.reflexivity _).
  }
  leibniz
    &unfolded,
    (List.concatenation.associativity
      (Utf8.String.convert.into.list
        (List.fold_right (fun (c : Utf8) (rest : Utf8.String) . (escape c ++ rest)%utf8)
          Utf8.String.empty &cs))
      (Utf8.String.convert.into.list """"%utf8)
      &l),
    (reading.characters.inversion &cs &l)
    in |- *.
  ipso (Identity.reflexivity _).
Qed.

(* reading.string.consumption *)
Theorem consumption
  : forall (l : List Utf8) (s : Utf8.String) (r : List Utf8),
      read_string l = Result.Ok (s, r)%prod -> forsome (p : List Utf8), l = p ++ r.
Proof.
  intros l s r e.
  match &l with | | c l' end.
  - simpl in &e.
    ex &e quodlibet.
  - simpl read_string in &e.
    match (is_byte &c 0x22%byte) with | | end.
    + match (read_characters &l') with | q | f end |- E.
      * match &q with | cs r' end.
        simpl in &e.
        match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        match (reading.characters.consumption &l' &cs &r' &E) with | introduction p ep end.
        exists (&c :: &p).
        simpl in |- *.
        leibniz <- &er, <- &ep in |- *.
        quod idem est.
      * simpl in &e.
        ex &e quodlibet.
    + ex &e quodlibet.
Qed.

(* reading.string.inexhaustibility *)
Theorem inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (read_string l = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros l r e.
  match &l with | | c l' end.
  - simpl in &e.
    ex (refusal.reason &e) quodlibet.
  - simpl read_string in &e.
    match (is_byte &c 0x22%byte) with | | end.
    + match (read_characters &l') with | q | f end |- E.
      * simpl in &e.
        ex &e quodlibet.
      * simpl in &e.
        leibniz (Result.error.injectivity &e) in &E.
        ipso (reading.characters.inexhaustibility &l' &r &E).
    + ex (refusal.reason &e) quodlibet.
Qed.

End string. (* reading.string *)

Module primitive. (* reading.primitive *)

(* reading.primitive.consumption *)
Theorem consumption
  : forall (l : List Utf8) (v : Json) (r : List Utf8),
      read_primitive l = Result.Ok (v, r)%prod -> forsome (p : List Utf8), l = p ++ r.
Proof.
  intros l v r e.
  match &l with | | c l' end.
  - simpl in &e.
    ex &e quodlibet.
  - simpl read_primitive in &e.
    match (is_byte &c 0x22%byte) with | | end.
    + match (read_string (&c :: &l')) with | q | f end |- Es.
      * match &q with | s r' end.
        simpl in &e.
        match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
        leibniz <- &er in |- *.
        ipso (reading.string.consumption (&c :: &l') &s &r' &Es).
      * simpl in &e.
        ex &e quodlibet.
    + match (is_byte &c 0x6e%byte) with | | end.
      * match (read_literal (Utf8.String.convert.into.list "null"%utf8) (&c :: &l')) with | r' | f end |- E.
        -- simpl in &e.
          match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
          leibniz <- &er in |- *.
          ipso (reading.literal.consumption _ (&c :: &l') &r' &E).
        -- simpl in &e.
          ex &e quodlibet.
      * match (is_byte &c 0x74%byte) with | | end.
        -- match (read_literal (Utf8.String.convert.into.list "true"%utf8) (&c :: &l')) with | r' | f end |- E.
          ++ simpl in &e.
            match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
            leibniz <- &er in |- *.
            ipso (reading.literal.consumption _ (&c :: &l') &r' &E).
          ++ simpl in &e.
            ex &e quodlibet.
        -- match (is_byte &c 0x66%byte) with | | end.
          ++ match (read_literal (Utf8.String.convert.into.list "false"%utf8) (&c :: &l')) with | r' | f end |- E.
            ** simpl in &e.
              match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
              leibniz <- &er in |- *.
              ipso (reading.literal.consumption _ (&c :: &l') &r' &E).
            ** simpl in &e.
              ex &e quodlibet.
          ++ lemma number
              : match read_number (&c :: &l') with
                | Result.Error f => Result.Error f
                | Result.Ok (Product.introduction (Product.introduction m x) r') =>
                    Result.Ok (Json.Number m x, r')%prod
                end = Result.Ok (&v, &r)%prod ->
                forsome (p : List Utf8), &c :: &l' = p ++ &r.
            {
              intro en.
              match (read_number (&c :: &l')) with | q | f end |- En.
              - match &q with | n r' end.
                match &n with | m x end.
                match (Product.introduction.injectivity (Result.ok.injectivity &en)) with
                | _ er
                end.
                leibniz <- &er in |- *.
                ipso (reading.number.consumption (&c :: &l') (&m, &x)%prod &r' &En).
              - ex &en quodlibet.
            }
            match (decimal_digit &c) with | | d end.
            ** match (is_byte &c 0x2d%byte) with | | end.
              --- ipso (&number &e).
              --- ex &e quodlibet.
            ** ipso (&number &e).
Qed.

(* reading.primitive.inexhaustibility *)
Theorem inexhaustibility
  : forall (l : List Utf8) (r : List Utf8),
      ~ (read_primitive l = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros l r e.
  match &l with | | c l' end.
  - simpl in &e.
    ex (refusal.reason &e) quodlibet.
  - simpl read_primitive in &e.
    match (is_byte &c 0x22%byte) with | | end.
    + match (read_string (&c :: &l')) with | q | f end |- Es.
      * simpl in &e.
        ex &e quodlibet.
      * simpl in &e.
        leibniz (Result.error.injectivity &e) in &Es.
        ipso (reading.string.inexhaustibility (&c :: &l') &r &Es).
    + match (is_byte &c 0x6e%byte) with | | end.
      * match (read_literal (Utf8.String.convert.into.list "null"%utf8) (&c :: &l')) with | r' | f end |- E.
        -- simpl in &e.
          ex &e quodlibet.
        -- simpl in &e.
          leibniz (Result.error.injectivity &e) in &E.
          ipso (reading.literal.inexhaustibility _ (&c :: &l') &r &E).
      * match (is_byte &c 0x74%byte) with | | end.
        -- match (read_literal (Utf8.String.convert.into.list "true"%utf8) (&c :: &l')) with | r' | f end |- E.
          ++ simpl in &e.
            ex &e quodlibet.
          ++ simpl in &e.
            leibniz (Result.error.injectivity &e) in &E.
            ipso (reading.literal.inexhaustibility _ (&c :: &l') &r &E).
        -- match (is_byte &c 0x66%byte) with | | end.
          ++ match (read_literal (Utf8.String.convert.into.list "false"%utf8) (&c :: &l')) with | r' | f end |- E.
            ** simpl in &e.
              ex &e quodlibet.
            ** simpl in &e.
              leibniz (Result.error.injectivity &e) in &E.
              ipso (reading.literal.inexhaustibility _ (&c :: &l') &r &E).
          ++ lemma number
              : ~ (match read_number (&c :: &l') with
                  | Result.Error f => Result.Error f
                  | Result.Ok (Product.introduction (Product.introduction m x) r') =>
                      Result.Ok (Json.Number m x, r')%prod
                  end = Result.Error (Error.OutOfFuel, &r)%prod).
            {
              intro en.
              match (read_number (&c :: &l')) with | q | f end |- En.
              - match &q with | n r' end.
                match &n with | m x end.
                ex &en quodlibet.
              - leibniz (Result.error.injectivity &en) in &En.
                ipso (reading.number.inexhaustibility (&c :: &l') &r &En).
            }
            match (decimal_digit &c) with | | d end.
            ** match (is_byte &c 0x2d%byte) with | | end.
              --- ipso (&number &e).
              --- ex (refusal.reason &e) quodlibet.
            ** ipso (&number &e).
Qed.

End primitive. (* reading.primitive *)

Module elements. (* reading.elements *)

(* reading.elements.unfolding *)
Lemma unfolding
  : forall (n : Nat) (l : List Utf8),
      read_elements_with_fuel (Nat.Successor n) l
      = match read_value_with_fuel n l with
        | Result.Error e                       => Result.Error e
        | Result.Ok (Product.introduction v r) =>
            match skip_whitespace r with
            | []      => Result.Error (Error.UnexpectedEnd, [])%prod
            | c :: r' =>
                match is_byte c 0x2c%byte with
                | true  =>
                    Result.map (Product.map_first (fun (vs : List Json) . v :: vs))
                      (read_elements_with_fuel n r')
                | false =>
                    match is_byte c 0x5d%byte with
                    | true  => Result.Ok (v :: [], r')%prod
                    | false => Result.Error (Error.UnexpectedCharacter, c :: r')%prod
                    end
                end
            end
        end.
Proof.
  intros n l.
  ipso (Identity.reflexivity _).
Qed.

(* The elements of an array read back, given that each element is: [X] is
 * what follows the opening bracket of the array's text.
 *)
(* reading.elements.inversion *)
Lemma inversion
  : forall (vs : List Json),
      List.All
        (fun (a : Json) .
          forall (f : Nat) (l : List Utf8),
            read_digits l = (Literal.DEC.Unsigned.End, l)%prod ->
            read_fraction l = Result.Ok (None, l)%prod ->
            read_exponent l = Result.Ok (SignedBin.Zero, l)%prod ->
            read_value_with_fuel (fuel_for f (Utf8.String.convert.into.list (generator.utf8_string a) ++ l))
              (Utf8.String.convert.into.list (generator.utf8_string a) ++ l)
            = Result.Ok (a, l)%prod)
        vs ->
      forall (a : Json),
        (forall (f : Nat) (l : List Utf8),
          read_digits l = (Literal.DEC.Unsigned.End, l)%prod ->
          read_fraction l = Result.Ok (None, l)%prod ->
          read_exponent l = Result.Ok (SignedBin.Zero, l)%prod ->
          read_value_with_fuel (fuel_for f (Utf8.String.convert.into.list (generator.utf8_string a) ++ l))
            (Utf8.String.convert.into.list (generator.utf8_string a) ++ l)
          = Result.Ok (a, l)%prod) ->
        forall (f : Nat) (l : List Utf8) (X : List Utf8),
          Utf8.String.convert.into.list (generator.utf8_string (Json.Array (a :: vs))) ++ l
          = Utf8.OneByte 0x5b%byte I :: X ->
          read_elements_with_fuel (Nat.Successor (fuel_for f X)) X
          = Result.Ok (a :: vs, l)%prod.
Proof.
  intro vs.
  match &vs with | | b vs' by IH end per List.induction.
  - intros all a Pa f l X H.
    simpl in &H.
    match (List.cons.injectivity &H) with | _ eX end.
    lemma eX' : &X = Utf8.String.convert.into.list (generator.utf8_string &a) ++ "]"%utf8c :: &l.
    {
      leibniz <- &eX in |- *.
      ipso (List.concatenation.associativity _ _ _).
    }
    leibniz &eX' in |- *.
    leibniz
      (reading.elements.unfolding
        (fuel_for &f (Utf8.String.convert.into.list (generator.utf8_string &a) ++ "]"%utf8c :: &l))
        (Utf8.String.convert.into.list (generator.utf8_string &a) ++ "]"%utf8c :: &l))
      in |- *.
    leibniz
      (&Pa &f ("]"%utf8c :: &l) (Identity.reflexivity _) (Identity.reflexivity _)
        (Identity.reflexivity _))
      in |- *.
    simpl in |- *.
    quod idem est.
  - intros all a Pa f l X H.
    match &all with | Pb all' end.
    match (Utf8.String.convert.into.list (generator.utf8_string (Json.Array (&b :: &vs'))) ++ &l) with
    | | c X' end |- H'.
    + simpl in &H'.
      ex &H' quodlibet.
    + let proof H0 := &H'.
      simpl in &H, &H'.
      match (List.cons.injectivity &H) with | _ eX end.
      match (List.cons.injectivity &H') with | ec e2 end.
      leibniz <- &ec in &H0.
      lemma eXa : &X = Utf8.String.convert.into.list (generator.utf8_string &a) ++ ","%utf8c :: &X'.
      {
        leibniz <- &eX, <- &e2 in |- *.
        ipso (List.concatenation.associativity _ _ _).
      }
      leibniz &eXa in |- *.
      leibniz
        (reading.elements.unfolding
          (fuel_for &f (Utf8.String.convert.into.list (generator.utf8_string &a) ++ ","%utf8c :: &X'))
          (Utf8.String.convert.into.list (generator.utf8_string &a) ++ ","%utf8c :: &X'))
        in |- *.
      leibniz
        (&Pa &f (","%utf8c :: &X') (Identity.reflexivity _) (Identity.reflexivity _)
          (Identity.reflexivity _))
        in |- *.
      leibniz
        (fuel.concatenation &f (Utf8.String.convert.into.list (generator.utf8_string &a)) (","%utf8c :: &X')),
        (fuel.unfolding (fuel_for &f (Utf8.String.convert.into.list (generator.utf8_string &a))) ","%utf8c &X'),
        <- (fuel.successor (fuel_for &f (Utf8.String.convert.into.list (generator.utf8_string &a))) &X')
        in |- *.
      ipso
        (congru (Result.map (Product.map_first (fun (vs : List Json) . &a :: vs))),
          (&IH &all' &b &Pb (Nat.Successor (fuel_for &f (Utf8.String.convert.into.list (generator.utf8_string &a))))
            &l &X' &H0)).
Qed.

End elements. (* reading.elements *)

Module members. (* reading.members *)

(* reading.members.unfolding *)
Lemma unfolding
  : forall (n : Nat) (l : List Utf8),
      read_members_with_fuel (Nat.Successor n) l
      = match read_string (skip_whitespace l) with
        | Result.Error e                       => Result.Error e
        | Result.Ok (Product.introduction s r) =>
            match skip_whitespace r with
            | []      => Result.Error (Error.UnexpectedEnd, [])%prod
            | c :: r' =>
                match is_byte c 0x3a%byte with
                | false => Result.Error (Error.UnexpectedCharacter, c :: r')%prod
                | true  =>
                    match read_value_with_fuel n r' with
                    | Result.Error e                         => Result.Error e
                    | Result.Ok (Product.introduction v r'') =>
                        match skip_whitespace r'' with
                        | []        => Result.Error (Error.UnexpectedEnd, [])%prod
                        | d :: r''' =>
                            match is_byte d 0x2c%byte with
                            | true  =>
                                Result.map
                                  (Product.map_first
                                    (fun (ms : List (Utf8.String * Json)) . (s, v)%prod :: ms))
                                  (read_members_with_fuel n r''')
                            | false =>
                                match is_byte d 0x7d%byte with
                                | true  => Result.Ok ((s, v)%prod :: [], r''')%prod
                                | false =>
                                    Result.Error
                                      (Error.UnexpectedCharacter, d :: r''')%prod
                                end
                            end
                        end
                    end
                end
            end
        end.
Proof.
  intros n l.
  ipso (Identity.reflexivity _).
Qed.

(* One member read, its name and value as [quote] and [generator.utf8_string] write
 * them.
 *)
(* reading.members.step *)
Lemma step
  : forall (n : Utf8.String) (w : Json) (N : Nat) (R : List Utf8),
      read_value_with_fuel N (Utf8.String.convert.into.list (generator.utf8_string w) ++ R) = Result.Ok (w, R)%prod ->
      read_members_with_fuel (Nat.Successor N)
        (Utf8.String.convert.into.list (quote n) ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8_string w) ++ R))
      = match skip_whitespace R with
        | []        => Result.Error (Error.UnexpectedEnd, [])%prod
        | d :: r''' =>
            match is_byte d 0x2c%byte with
            | true  =>
                Result.map
                  (Product.map_first
                    (fun (ms : List (Utf8.String * Json)) . (n, w)%prod :: ms))
                  (read_members_with_fuel N r''')
            | false =>
                match is_byte d 0x7d%byte with
                | true  => Result.Ok ((n, w)%prod :: [], r''')%prod
                | false => Result.Error (Error.UnexpectedCharacter, d :: r''')%prod
                end
            end
        end.
Proof.
  intros n w N R h.
  leibniz
    (reading.members.unfolding &N
      (Utf8.String.convert.into.list (quote &n) ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8_string &w) ++ &R)))
    in |- *.
  lemma skipped
    : skip_whitespace
        (Utf8.String.convert.into.list (quote &n) ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8_string &w) ++ &R))
      = Utf8.String.convert.into.list (quote &n) ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8_string &w) ++ &R).
  { ipso (Identity.reflexivity _). }
  leibniz &skipped in |- *.
  leibniz
    (reading.string.inversion &n (":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8_string &w) ++ &R)))
    in |- *.
  simpl in |- *.
  leibniz &h in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* The members of an object read back, given that each value is: [X] is what
 * follows the opening brace of the object's text.
 *)
(* reading.members.inversion *)
Lemma inversion
  : forall (ms : List (Utf8.String * Json)),
      List.All
        (fun (p : Utf8.String * Json) .
          forall (f : Nat) (l : List Utf8),
            read_digits l = (Literal.DEC.Unsigned.End, l)%prod ->
            read_fraction l = Result.Ok (None, l)%prod ->
            read_exponent l = Result.Ok (SignedBin.Zero, l)%prod ->
            read_value_with_fuel
              (fuel_for f (Utf8.String.convert.into.list (generator.utf8_string (Product.second p)) ++ l))
              (Utf8.String.convert.into.list (generator.utf8_string (Product.second p)) ++ l)
            = Result.Ok (Product.second p, l)%prod)
        ms ->
      forall (n : Utf8.String) (w : Json),
        (forall (f : Nat) (l : List Utf8),
          read_digits l = (Literal.DEC.Unsigned.End, l)%prod ->
          read_fraction l = Result.Ok (None, l)%prod ->
          read_exponent l = Result.Ok (SignedBin.Zero, l)%prod ->
          read_value_with_fuel (fuel_for f (Utf8.String.convert.into.list (generator.utf8_string w) ++ l))
            (Utf8.String.convert.into.list (generator.utf8_string w) ++ l)
          = Result.Ok (w, l)%prod) ->
        forall (f : Nat) (l : List Utf8) (X : List Utf8),
          Utf8.String.convert.into.list (generator.utf8_string (Json.Object ((n, w)%prod :: ms))) ++ l
          = Utf8.OneByte 0x7b%byte I :: X ->
          read_members_with_fuel (Nat.Successor (fuel_for f X)) X
          = Result.Ok ((n, w)%prod :: ms, l)%prod.
Proof.
  intro ms.
  match &ms with | | q ms' by IH end per List.induction.
  - intros all n w Pw f l X H.
    simpl in &H.
    match (List.cons.injectivity &H) with | _ eX end.
    lemma eX'
      : &X
        = Utf8.String.convert.into.list (quote &n)
            ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8_string &w) ++ "}"%utf8c :: &l).
    {
      leibniz <- &eX in |- *.
      ipso
        (congru (List.Cons """"%utf8c),
          (trans (List.concatenation.associativity _ _ _),
            (List.concatenation.associativity _ _ _))).
    }
    leibniz &eX' in |- *.
    lemma value
      : read_value_with_fuel
          (fuel_for &f
            (Utf8.String.convert.into.list (quote &n)
              ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8_string &w) ++ "}"%utf8c :: &l)))
          (Utf8.String.convert.into.list (generator.utf8_string &w) ++ "}"%utf8c :: &l)
        = Result.Ok (&w, "}"%utf8c :: &l)%prod.
    {
      leibniz
        (fuel.concatenation &f (Utf8.String.convert.into.list (quote &n))
          (":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8_string &w) ++ "}"%utf8c :: &l))),
        (fuel.unfolding (fuel_for &f (Utf8.String.convert.into.list (quote &n))) ":"%utf8c
          (Utf8.String.convert.into.list (generator.utf8_string &w) ++ "}"%utf8c :: &l)),
        <- (fuel.successor (fuel_for &f (Utf8.String.convert.into.list (quote &n)))
            (Utf8.String.convert.into.list (generator.utf8_string &w) ++ "}"%utf8c :: &l)),
        <- (fuel.successor (Nat.Successor (fuel_for &f (Utf8.String.convert.into.list (quote &n))))
            (Utf8.String.convert.into.list (generator.utf8_string &w) ++ "}"%utf8c :: &l))
        in |- *.
      ipso
        (&Pw (Nat.Successor (Nat.Successor (fuel_for &f (Utf8.String.convert.into.list (quote &n)))))
          ("}"%utf8c :: &l) (Identity.reflexivity _) (Identity.reflexivity _)
          (Identity.reflexivity _)).
    }
    leibniz (reading.members.step &n &w _ ("}"%utf8c :: &l) &value) in |- *.
    ipso (Identity.reflexivity _).
  - intros all n w Pw f l X H.
    match &q with | k u end.
    match &all with | Pu all' end.
    match (Utf8.String.convert.into.list (generator.utf8_string (Json.Object ((&k, &u)%prod :: &ms'))) ++ &l) with
    | | c X'' end |- H'.
    + simpl in &H'.
      ex &H' quodlibet.
    + let proof H0 := &H'.
      simpl in &H, &H'.
      match (List.cons.injectivity &H) with | _ eX end.
      match (List.cons.injectivity &H') with | ec e2 end.
      leibniz <- &ec in &H0.
      lemma eXa
        : &X
          = Utf8.String.convert.into.list (quote &n)
              ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8_string &w) ++ ","%utf8c :: &X'').
      {
        leibniz <- &eX, <- &e2 in |- *.
        ipso
          (congru (List.Cons """"%utf8c),
            (trans (List.concatenation.associativity _ _ _),
              (List.concatenation.associativity _ _ _))).
      }
      leibniz &eXa in |- *.
      lemma value
        : read_value_with_fuel
            (fuel_for &f
              (Utf8.String.convert.into.list (quote &n)
                ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8_string &w) ++ ","%utf8c :: &X'')))
            (Utf8.String.convert.into.list (generator.utf8_string &w) ++ ","%utf8c :: &X'')
          = Result.Ok (&w, ","%utf8c :: &X'')%prod.
      {
        leibniz
          (fuel.concatenation &f (Utf8.String.convert.into.list (quote &n))
            (":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8_string &w) ++ ","%utf8c :: &X''))),
          (fuel.unfolding (fuel_for &f (Utf8.String.convert.into.list (quote &n))) ":"%utf8c
            (Utf8.String.convert.into.list (generator.utf8_string &w) ++ ","%utf8c :: &X'')),
          <- (fuel.successor (fuel_for &f (Utf8.String.convert.into.list (quote &n)))
              (Utf8.String.convert.into.list (generator.utf8_string &w) ++ ","%utf8c :: &X'')),
          <- (fuel.successor (Nat.Successor (fuel_for &f (Utf8.String.convert.into.list (quote &n))))
              (Utf8.String.convert.into.list (generator.utf8_string &w) ++ ","%utf8c :: &X''))
          in |- *.
        ipso
          (&Pw (Nat.Successor (Nat.Successor (fuel_for &f (Utf8.String.convert.into.list (quote &n)))))
            (","%utf8c :: &X'') (Identity.reflexivity _) (Identity.reflexivity _)
            (Identity.reflexivity _)).
      }
      lemma remaining
        : fuel_for &f
            (Utf8.String.convert.into.list (quote &n)
              ++ ":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8_string &w) ++ ","%utf8c :: &X''))
          = Nat.Successor
              (fuel_for
                (Nat.Successor (Nat.Successor (Nat.Successor
                  (fuel_for (fuel_for &f (Utf8.String.convert.into.list (quote &n)))
                    (Utf8.String.convert.into.list (generator.utf8_string &w))))))
                &X'').
      {
        leibniz
          (fuel.concatenation &f (Utf8.String.convert.into.list (quote &n))
            (":"%utf8c :: (Utf8.String.convert.into.list (generator.utf8_string &w) ++ ","%utf8c :: &X''))),
          (fuel.unfolding (fuel_for &f (Utf8.String.convert.into.list (quote &n))) ":"%utf8c
            (Utf8.String.convert.into.list (generator.utf8_string &w) ++ ","%utf8c :: &X'')),
          (fuel.concatenation (fuel_for &f (Utf8.String.convert.into.list (quote &n)))
            (Utf8.String.convert.into.list (generator.utf8_string &w)) (","%utf8c :: &X'')),
          (fuel.unfolding
            (fuel_for (fuel_for &f (Utf8.String.convert.into.list (quote &n))) (Utf8.String.convert.into.list (generator.utf8_string &w)))
            ","%utf8c &X'')
          in |- *.
        leibniz
          (fuel.successor
            (Nat.Successor (Nat.Successor
              (fuel_for (fuel_for &f (Utf8.String.convert.into.list (quote &n)))
                (Utf8.String.convert.into.list (generator.utf8_string &w)))))
            &X''),
          (fuel.successor
            (Nat.Successor
              (fuel_for (fuel_for &f (Utf8.String.convert.into.list (quote &n)))
                (Utf8.String.convert.into.list (generator.utf8_string &w))))
            &X''),
          (fuel.successor
            (fuel_for (fuel_for &f (Utf8.String.convert.into.list (quote &n))) (Utf8.String.convert.into.list (generator.utf8_string &w)))
            &X'')
          in |- *.
        quod idem est.
      }
      leibniz (reading.members.step &n &w _ (","%utf8c :: &X'') &value) in |- *.
      ipso
        (congru
          (Result.map
            (Product.map_first
              (fun (ms : List (Utf8.String * Json)) . (&n, &w)%prod :: ms))),
          (trans
            (congru (fun (N : Nat) . read_members_with_fuel N &X''), &remaining),
            (&IH &all' &k &u &Pu _ &l &X'' &H0))).
Qed.

End members. (* reading.members *)

Module value. (* reading.value *)

(* reading.value.unfolding *)
Lemma unfolding
  : forall (n : Nat) (l : List Utf8),
      read_value_with_fuel (Nat.Successor n) l
      = match skip_whitespace l with
        | []     => Result.Error (Error.UnexpectedEnd, [])%prod
        | c :: r =>
            match is_byte c 0x5b%byte with
            | true  =>
                match skip_whitespace r with
                | []      => Result.Error (Error.UnexpectedEnd, [])%prod
                | d :: r' =>
                    match is_byte d 0x5d%byte with
                    | true  => Result.Ok (Json.Array [], r')%prod
                    | false =>
                        Result.map (Product.map_first Json.Array) (read_elements_with_fuel n r)
                    end
                end
            | false =>
                match is_byte c 0x7b%byte with
                | true  =>
                    match skip_whitespace r with
                    | []      => Result.Error (Error.UnexpectedEnd, [])%prod
                    | d :: r' =>
                        match is_byte d 0x7d%byte with
                        | true  => Result.Ok (Json.Object [], r')%prod
                        | false =>
                            Result.map (Product.map_first Json.Object)
                              (read_members_with_fuel n r)
                        end
                    end
                | false => read_primitive (skip_whitespace l)
                end
            end
        end.
Proof.
  intros n l.
  ipso (Identity.reflexivity _).
Qed.

(* The three readers of a fuel at once, as each calls the others. *)
(* reading.value.consumption *)
Theorem consumption
  : forall (f : Nat),
      (forall (l : List Utf8) (v : Json) (r : List Utf8),
        read_value_with_fuel f l = Result.Ok (v, r)%prod ->
        forsome (p : List Utf8), l = p ++ r)
      /\ (forall (l : List Utf8) (vs : List Json) (r : List Utf8),
            read_elements_with_fuel f l = Result.Ok (vs, r)%prod ->
            forsome (p : List Utf8), l = p ++ r)
      /\ (forall (l : List Utf8) (ms : List (Utf8.String * Json)) (r : List Utf8),
            read_members_with_fuel f l = Result.Ok (ms, r)%prod ->
            forsome (p : List Utf8), l = p ++ r).
Proof.
  intro f.
  match &f with | | f' by IH end per Nat.induction.
  - divide et impera.
    + intros l v r e.
      simpl in &e.
      match (skip_whitespace &l) with | | c r0 end.
      * ex &e quodlibet.
      * ex &e quodlibet.
    + divide et impera.
      * intros l vs r e.
        simpl in &e.
        ex &e quodlibet.
      * intros l ms r e.
        simpl in &e.
        ex &e quodlibet.
  - match &IH with | IV IEM end.
    match &IEM with | IE IM end.
    divide et impera.
    + intros l v r e.
      simpl in &e.
      let proof w := reading.whitespace.consumption &l.
      match (skip_whitespace &l) with | | c r0 end.
      * ex &e quodlibet.
      * let proof w1 : forsome (q : List Utf8), &c :: &r0 = q ++ &r0
          := Exists.introduction (&c :: []) (Identity.reflexivity _).
        match (is_byte &c 0x5b%byte) with | | end.
        -- let proof w0 := reading.whitespace.consumption &r0.
          match (skip_whitespace &r0) with | | d r1 end.
          ++ ex &e quodlibet.
          ++ match (is_byte &d 0x5d%byte) with | | end.
              ** match (Product.introduction.injectivity (Result.ok.injectivity &e)) with
                | _ er end.
                leibniz <- &er in |- *.
                ipso
                  (List.concatenation.suffix.transitivity &l (&c :: &r0) &r1 &w
                    (List.concatenation.suffix.transitivity (&c :: &r0) &r0 &r1 &w1
                      (List.concatenation.suffix.transitivity &r0 (&d :: &r1) &r1 &w0
                        (Exists.introduction (&d :: []) (Identity.reflexivity _))))).
              ** match (read_elements_with_fuel &f' &r0) with | q | g end |- E.
                { match &q with | vs r2 end.
                  simpl in &e.
                  match (Product.introduction.injectivity (Result.ok.injectivity &e)) with
                  | _ er end.
                  leibniz <- &er in |- *.
                  ipso
                    (List.concatenation.suffix.transitivity &l (&c :: &r0) &r2 &w
                      (List.concatenation.suffix.transitivity (&c :: &r0) &r0 &r2 &w1
                        (&IE &r0 &vs &r2 &E))). }
                simpl in &e.
                ex &e quodlibet.
        -- match (is_byte &c 0x7b%byte) with | | end.
          ++ let proof w0 := reading.whitespace.consumption &r0.
              match (skip_whitespace &r0) with | | d r1 end.
              ** ex &e quodlibet.
              ** match (is_byte &d 0x7d%byte) with | | end.
                { match (Product.introduction.injectivity (Result.ok.injectivity &e)) with
                  | _ er end.
                  leibniz <- &er in |- *.
                  ipso
                    (List.concatenation.suffix.transitivity &l (&c :: &r0) &r1 &w
                      (List.concatenation.suffix.transitivity (&c :: &r0) &r0 &r1 &w1
                        (List.concatenation.suffix.transitivity &r0 (&d :: &r1) &r1 &w0
                          (Exists.introduction (&d :: []) (Identity.reflexivity _))))). }
                match (read_members_with_fuel &f' &r0) with | q | g end |- E.
                { match &q with | ms r2 end.
                  simpl in &e.
                  match (Product.introduction.injectivity (Result.ok.injectivity &e)) with
                  | _ er end.
                  leibniz <- &er in |- *.
                  ipso
                    (List.concatenation.suffix.transitivity &l (&c :: &r0) &r2 &w
                      (List.concatenation.suffix.transitivity (&c :: &r0) &r0 &r2 &w1
                        (&IM &r0 &ms &r2 &E))). }
                simpl in &e.
                ex &e quodlibet.
          ++ ipso
                (List.concatenation.suffix.transitivity &l (&c :: &r0) &r &w
                  (reading.primitive.consumption (&c :: &r0) &v &r &e)).
    + divide et impera.
      * intros l vs r e.
        simpl in &e.
        match (read_value_with_fuel &f' &l) with | q | g end |- E.
        { match &q with | v r0 end.
          let proof w := &IV &l &v &r0 &E.
          let proof w0 := reading.whitespace.consumption &r0.
          match (skip_whitespace &r0) with | | c r1 end.
          { ex &e quodlibet. }
          let proof w1 : forsome (q : List Utf8), &c :: &r1 = q ++ &r1
            := Exists.introduction (&c :: []) (Identity.reflexivity _).
          match (is_byte &c 0x2c%byte) with | | end.
          -- match (read_elements_with_fuel &f' &r1) with | q' | g end |- E'.
            { match &q' with | vs' r2 end.
              simpl in &e.
              match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
              leibniz <- &er in |- *.
              ipso
                (List.concatenation.suffix.transitivity &l &r0 &r2 &w
                  (List.concatenation.suffix.transitivity &r0 (&c :: &r1) &r2 &w0
                    (List.concatenation.suffix.transitivity (&c :: &r1) &r1 &r2 &w1
                      (&IE &r1 &vs' &r2 &E')))). }
            simpl in &e.
            ex &e quodlibet.
          -- match (is_byte &c 0x5d%byte) with | | end.
            ++ match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
              leibniz <- &er in |- *.
              ipso
                (List.concatenation.suffix.transitivity &l &r0 &r1 &w
                  (List.concatenation.suffix.transitivity &r0 (&c :: &r1) &r1 &w0 &w1)).
            ++ ex &e quodlibet. }
        ex &e quodlibet.
      * intros l ms r e.
        simpl in &e.
        let proof w := reading.whitespace.consumption &l.
        match (read_string (skip_whitespace &l)) with | q | g end |- Es.
        { match &q with | n r0 end.
          let proof a0
            := List.concatenation.suffix.transitivity &l (skip_whitespace &l) &r0 &w
                (reading.string.consumption (skip_whitespace &l) &n &r0 &Es).
          let proof w0 := reading.whitespace.consumption &r0.
          match (skip_whitespace &r0) with | | c r1 end.
          { ex &e quodlibet. }
          let proof w1 : forsome (q : List Utf8), &c :: &r1 = q ++ &r1
            := Exists.introduction (&c :: []) (Identity.reflexivity _).
          let proof a1
            := List.concatenation.suffix.transitivity &l &r0 &r1 &a0
                (List.concatenation.suffix.transitivity &r0 (&c :: &r1) &r1 &w0 &w1).
          match (is_byte &c 0x3a%byte) with | | end.
          -- match (read_value_with_fuel &f' &r1) with | q' | g end |- Ev.
            { match &q' with | v r2 end.
              let proof a2
                := List.concatenation.suffix.transitivity &l &r1 &r2 &a1 (&IV &r1 &v &r2 &Ev).
              let proof w2 := reading.whitespace.consumption &r2.
              match (skip_whitespace &r2) with | | d r3 end.
              { ex &e quodlibet. }
              let proof w3 : forsome (q : List Utf8), &d :: &r3 = q ++ &r3
                := Exists.introduction (&d :: []) (Identity.reflexivity _).
              let proof a3
                := List.concatenation.suffix.transitivity &l &r2 &r3 &a2
                    (List.concatenation.suffix.transitivity &r2 (&d :: &r3) &r3 &w2 &w3).
              match (is_byte &d 0x2c%byte) with | | end.
              ++ match (read_members_with_fuel &f' &r3) with | q'' | g end |- Em.
                { match &q'' with | ms' r4 end.
                  simpl in &e.
                  match (Product.introduction.injectivity (Result.ok.injectivity &e)) with
                  | _ er end.
                  leibniz <- &er in |- *.
                  ipso
                    (List.concatenation.suffix.transitivity &l &r3 &r4 &a3
                      (&IM &r3 &ms' &r4 &Em)). }
                simpl in &e.
                ex &e quodlibet.
              ++ match (is_byte &d 0x7d%byte) with | | end.
                ** match (Product.introduction.injectivity (Result.ok.injectivity &e)) with
                  | _ er end.
                  leibniz <- &er in |- *.
                  ipso &a3.
                ** ex &e quodlibet. }
            ex &e quodlibet.
          -- ex &e quodlibet. }
        ex &e quodlibet.
Qed.

Module opening. (* reading.value.opening *)

(* After the opening bracket of an array that holds [v] first, nothing but
 * its elements is left to read, whatever [v] is.
 *)
(* reading.value.opening.array *)
Lemma array
  : forall (v : Json) (Y : List Utf8) (n : Nat),
      read_value_with_fuel (Nat.Successor n)
        (Utf8.OneByte 0x5b%byte I :: (Utf8.String.convert.into.list (generator.utf8_string v) ++ Y))
      = Result.map (Product.map_first Json.Array)
          (read_elements_with_fuel n (Utf8.String.convert.into.list (generator.utf8_string v) ++ Y)).
Proof.
  intros v Y n.
  match &v with | | b | m x | s | l | l end.
  - ipso (Identity.reflexivity _).
  - match &b with | | end; ipso (Identity.reflexivity _).
  - match &m with | p | | p end.
    + match &x with | q | | q end; ipso (Identity.reflexivity _).
    + match &x with | q | | q end; ipso (Identity.reflexivity _).
    + let proof positive := Bin.decimal.leading.positivity &p.
      match &x with | q | | q end;
        simpl in |- *;
        match (Bin.convert.into.decimal &p) with | | d | d | d | d | d | d | d | d | d | d end.
      * ex &positive quodlibet.
      * ex &positive quodlibet.
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ex &positive quodlibet.
      * ex &positive quodlibet.
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ex &positive quodlibet.
      * ex &positive quodlibet.
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
      * ipso (Identity.reflexivity _).
  - ipso (Identity.reflexivity _).
  - match &l with | | a l' end; ipso (Identity.reflexivity _).
  - match &l with | | a l' end.
    + ipso (Identity.reflexivity _).
    + match &a with | k w end.
      ipso (Identity.reflexivity _).
Qed.

(* reading.value.opening.object *)
Lemma object
  : forall (n : Nat) (X : List Utf8),
      read_value_with_fuel (Nat.Successor n) (Utf8.OneByte 0x7b%byte I :: """"%utf8c :: X)
      = Result.map (Product.map_first Json.Object) (read_members_with_fuel n (""""%utf8c :: X)).
Proof.
  intros n X.
  ipso (Identity.reflexivity _).
Qed.

End opening. (* reading.value.opening *)

(* A number is read by [read_number], whatever its first character. *)
(* reading.value.number *)
Lemma number
  : forall (m : SignedBin) (x : SignedBin) (f : Nat) (l : List Utf8),
      read_value_with_fuel (fuel_for f (Utf8.String.convert.into.list (generator.utf8_string (Json.Number m x)) ++ l))
        (Utf8.String.convert.into.list (generator.utf8_string (Json.Number m x)) ++ l)
      = match read_number (Utf8.String.convert.into.list (generator.utf8_string (Json.Number m x)) ++ l) with
        | Result.Error e => Result.Error e
        | Result.Ok (Product.introduction (Product.introduction m' x') r) =>
            Result.Ok (Json.Number m' x', r)%prod
        end.
Proof.
  intros m x f l.
  match &m with | p | | p end.
  - match &x with | q | | q end; ipso (Identity.reflexivity _).
  - match &x with | q | | q end; ipso (Identity.reflexivity _).
  - let proof positive := Bin.decimal.leading.positivity &p.
    match &x with | q | | q end;
      simpl in |- *;
      match (Bin.convert.into.decimal &p) with | | d | d | d | d | d | d | d | d | d | d end.
    + ex &positive quodlibet.
    + ex &positive quodlibet.
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ex &positive quodlibet.
    + ex &positive quodlibet.
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ex &positive quodlibet.
    + ex &positive quodlibet.
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
    + ipso (Identity.reflexivity _).
Qed.

(* [read_value_with_fuel] reads back every value [generator.utf8_string] writes, on
 * any fuel from [fuel_for Nat.One] on, when no digit, point or exponent
 * follows the text.
 *)
(* reading.value.inversion *)
Theorem inversion
  : forall (v : Json) (f : Nat) (l : List Utf8),
      read_digits l = (Literal.DEC.Unsigned.End, l)%prod ->
      read_fraction l = Result.Ok (None, l)%prod ->
      read_exponent l = Result.Ok (SignedBin.Zero, l)%prod ->
      read_value_with_fuel (fuel_for f (Utf8.String.convert.into.list (generator.utf8_string v) ++ l))
        (Utf8.String.convert.into.list (generator.utf8_string v) ++ l)
      = Result.Ok (v, l)%prod.
Proof.
  intro v.
  match &v with | | b | m x | s | vs all | ms all end per Json.induction.
  - intros f l hd hf he.
    ipso (Identity.reflexivity _).
  - intros f l hd hf he.
    match &b with | | end; ipso (Identity.reflexivity _).
  - intros f l hd hf he.
    leibniz (reading.value.number &m &x &f &l), (reading.number.inversion &m &x &l &hd &hf &he)
      in |- *.
    ipso (Identity.reflexivity _).
  - intros f l hd hf he.
    lemma string
      : read_value_with_fuel
          (fuel_for &f (Utf8.String.convert.into.list (generator.utf8_string (Json.String &s)) ++ &l))
          (Utf8.String.convert.into.list (generator.utf8_string (Json.String &s)) ++ &l)
        = Result.map (Product.map_first Json.String)
            (read_string (Utf8.String.convert.into.list (quote &s) ++ &l)).
    { ipso (Identity.reflexivity _). }
    leibniz &string, (reading.string.inversion &s &l) in |- *.
    ipso (Identity.reflexivity _).
  - intros f l hd hf he.
    match &vs with | | a vs' end.
    + ipso (Identity.reflexivity _).
    + match &all with | Pa all' end.
      match (Utf8.String.convert.into.list (generator.utf8_string (Json.Array (&a :: &vs'))) ++ &l) with
      | | c X end |- H.
      * simpl in &H.
        ex &H quodlibet.
      * let proof H0 := &H.
        simpl in &H.
        match (List.cons.injectivity &H) with | ec eX end.
        leibniz <- &ec in &H0 |- *.
        leibniz (fuel.unfolding &f (Utf8.OneByte 0x5b%byte I) &X) in |- *.
        let proof eA
          : forsome (Y : List Utf8), &X = Utf8.String.convert.into.list (generator.utf8_string &a) ++ Y
          := Exists.introduction _ (trans (symm &eX), (List.concatenation.associativity _ _ _)).
        match &eA with | introduction Y eY end.
        leibniz &eY in |- *.
        leibniz
          (reading.value.opening.array &a &Y
            (Nat.Successor (fuel_for &f (Utf8.String.convert.into.list (generator.utf8_string &a) ++ &Y))))
          in |- *.
        leibniz <- &eY in |- *.
        leibniz (reading.elements.inversion &vs' &all' &a &Pa &f &l &X &H0) in |- *.
        ipso (Identity.reflexivity _).
  - intros f l hd hf he.
    match &ms with | | p ms' end.
    + ipso (Identity.reflexivity _).
    + match &p with | n w end.
      match &all with | Pw all' end.
      match (Utf8.String.convert.into.list (generator.utf8_string (Json.Object ((&n, &w)%prod :: &ms'))) ++ &l)
      with | | c X end |- H.
      * simpl in &H.
        ex &H quodlibet.
      * let proof H0 := &H.
        simpl in &H.
        match (List.cons.injectivity &H) with | ec eX end.
        leibniz <- &ec in &H0 |- *.
        match &X with | | x X1 end.
        -- ex &eX quodlibet.
        -- match (List.cons.injectivity &eX) with | ex _ end.
          leibniz <- &ex in &H0 |- *.
          leibniz (fuel.unfolding &f (Utf8.OneByte 0x7b%byte I) (""""%utf8c :: &X1)) in |- *.
          leibniz
            (reading.value.opening.object (Nat.Successor (fuel_for &f (""""%utf8c :: &X1))) &X1)
            in |- *.
          leibniz
            (reading.members.inversion &ms' &all' &n &w &Pw &f &l (""""%utf8c :: &X1) &H0)
            in |- *.
          ipso (Identity.reflexivity _).
Qed.

(* Each reader gives one answer on every fuel from [fuel_for Nat.One s] on;
 * the three hold together, each reader calling the others on a suffix.
 *)
Module invariance. (* reading.value.invariance *)

(* reading.value.invariance.value *)
Lemma value
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        (forall (f : Nat) (g : Nat),
          read_value_with_fuel (fuel_for f s) s = read_value_with_fuel (fuel_for g s) s)
        /\ (forall (f : Nat) (g : Nat),
              read_elements_with_fuel (Nat.Successor (fuel_for f s)) s
              = read_elements_with_fuel (Nat.Successor (fuel_for g s)) s)
        /\ (forall (f : Nat) (g : Nat),
              read_members_with_fuel (Nat.Successor (fuel_for f s)) s
              = read_members_with_fuel (Nat.Successor (fuel_for g s)) s)) ->
      forall (f : Nat) (g : Nat),
        read_value_with_fuel (fuel_for f (c0 :: l0)) (c0 :: l0)
        = read_value_with_fuel (fuel_for g (c0 :: l0)) (c0 :: l0).
Proof.
  intros c0 l0 IH f g.
  leibniz (fuel.unfolding &f &c0 &l0), (fuel.unfolding &g &c0 &l0) in |- *.
  leibniz
    (reading.value.unfolding (Nat.Successor (fuel_for &f &l0)) (&c0 :: &l0)),
    (reading.value.unfolding (Nat.Successor (fuel_for &g &l0)) (&c0 :: &l0))
    in |- *.
  let proof w := reading.whitespace.consumption (&c0 :: &l0).
  match (skip_whitespace (&c0 :: &l0)) with | | c r end.
  - quod idem est.
  - match (List.concatenation.suffix.descent &c0 &l0 &c &r &w) with | introduction q0 e0 end.
    match (&IH &r (Exists.introduction &q0 &e0)) with | _ EM end.
    match &EM with | E M end.
    leibniz &e0 in |- *.
    leibniz (fuel.concatenation &f &q0 &r), (fuel.concatenation &g &q0 &r) in |- *.
    leibniz (&E (fuel_for &f &q0) (fuel_for &g &q0)) in |- *.
    leibniz (&M (fuel_for &f &q0) (fuel_for &g &q0)) in |- *.
    quod idem est.
Qed.

(* reading.value.invariance.elements *)
Lemma elements
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        (forall (f : Nat) (g : Nat),
          read_value_with_fuel (fuel_for f s) s = read_value_with_fuel (fuel_for g s) s)
        /\ (forall (f : Nat) (g : Nat),
              read_elements_with_fuel (Nat.Successor (fuel_for f s)) s
              = read_elements_with_fuel (Nat.Successor (fuel_for g s)) s)
        /\ (forall (f : Nat) (g : Nat),
              read_members_with_fuel (Nat.Successor (fuel_for f s)) s
              = read_members_with_fuel (Nat.Successor (fuel_for g s)) s)) ->
      forall (f : Nat) (g : Nat),
        read_elements_with_fuel (Nat.Successor (fuel_for f (c0 :: l0))) (c0 :: l0)
        = read_elements_with_fuel (Nat.Successor (fuel_for g (c0 :: l0))) (c0 :: l0).
Proof.
  intros c0 l0 IH f g.
  leibniz
    (reading.elements.unfolding (fuel_for &f (&c0 :: &l0)) (&c0 :: &l0)),
    (reading.elements.unfolding (fuel_for &g (&c0 :: &l0)) (&c0 :: &l0))
    in |- *.
  leibniz (reading.value.invariance.value &c0 &l0 &IH &g &f) in |- *.
  match (read_value_with_fuel (fuel_for &f (&c0 :: &l0)) (&c0 :: &l0)) with
  | q | e end |- Ev.
  - match &q with | v r end.
    match (reading.value.consumption (fuel_for &f (&c0 :: &l0))) with | CV _ end.
    let proof cv := &CV (&c0 :: &l0) &v &r &Ev.
    let proof w := reading.whitespace.consumption &r.
    match (skip_whitespace &r) with | | c r' end.
    + quod idem est.
    + match
        (List.concatenation.suffix.descent &c0 &l0 &c &r'
          (List.concatenation.suffix.transitivity (&c0 :: &l0) &r (&c :: &r') &cv &w))
      with | introduction q0 e0 end.
      match (&IH &r' (Exists.introduction &q0 &e0)) with | _ EM end.
      match &EM with | E _ end.
      leibniz (fuel.unfolding &f &c0 &l0), (fuel.unfolding &g &c0 &l0), &e0 in |- *.
      leibniz (fuel.concatenation &f &q0 &r'), (fuel.concatenation &g &q0 &r') in |- *.
      leibniz <- (fuel.successor (fuel_for &f &q0) &r') in |- *.
      leibniz <- (fuel.successor (fuel_for &g &q0) &r') in |- *.
      leibniz (&E (Nat.Successor (fuel_for &f &q0)) (Nat.Successor (fuel_for &g &q0))) in |- *.
      quod idem est.
  - quod idem est.
Qed.

(* reading.value.invariance.members *)
Lemma members
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        (forall (f : Nat) (g : Nat),
          read_value_with_fuel (fuel_for f s) s = read_value_with_fuel (fuel_for g s) s)
        /\ (forall (f : Nat) (g : Nat),
              read_elements_with_fuel (Nat.Successor (fuel_for f s)) s
              = read_elements_with_fuel (Nat.Successor (fuel_for g s)) s)
        /\ (forall (f : Nat) (g : Nat),
              read_members_with_fuel (Nat.Successor (fuel_for f s)) s
              = read_members_with_fuel (Nat.Successor (fuel_for g s)) s)) ->
      forall (f : Nat) (g : Nat),
        read_members_with_fuel (Nat.Successor (fuel_for f (c0 :: l0))) (c0 :: l0)
        = read_members_with_fuel (Nat.Successor (fuel_for g (c0 :: l0))) (c0 :: l0).
Proof.
  intros c0 l0 IH f g.
  leibniz
    (reading.members.unfolding (fuel_for &f (&c0 :: &l0)) (&c0 :: &l0)),
    (reading.members.unfolding (fuel_for &g (&c0 :: &l0)) (&c0 :: &l0))
    in |- *.
  let proof w := reading.whitespace.consumption (&c0 :: &l0).
  match (read_string (skip_whitespace (&c0 :: &l0))) with | q | e end |- Es.
  - match &q with | n r end.
    let proof a0
      := List.concatenation.suffix.transitivity (&c0 :: &l0) (skip_whitespace (&c0 :: &l0)) &r
          &w (reading.string.consumption (skip_whitespace (&c0 :: &l0)) &n &r &Es).
    let proof w0 := reading.whitespace.consumption &r.
    match (skip_whitespace &r) with | | c r' end.
    + quod idem est.
    + match
        (List.concatenation.suffix.descent &c0 &l0 &c &r'
          (List.concatenation.suffix.transitivity (&c0 :: &l0) &r (&c :: &r') &a0 &w0))
      with | introduction q0 e0 end.
      match (&IH &r' (Exists.introduction &q0 &e0)) with | V _ end.
      leibniz (fuel.unfolding &f &c0 &l0), (fuel.unfolding &g &c0 &l0), &e0 in |- *.
      leibniz (fuel.concatenation &f &q0 &r'), (fuel.concatenation &g &q0 &r') in |- *.
      leibniz <- (fuel.successor (fuel_for &f &q0) &r') in |- *.
      leibniz <- (fuel.successor (fuel_for &g &q0) &r') in |- *.
      leibniz <- (fuel.successor (Nat.Successor (fuel_for &f &q0)) &r') in |- *.
      leibniz <- (fuel.successor (Nat.Successor (fuel_for &g &q0)) &r') in |- *.
      leibniz
        (&V (Nat.Successor (Nat.Successor (fuel_for &g &q0)))
          (Nat.Successor (Nat.Successor (fuel_for &f &q0))))
        in |- *.
      match
        (read_value_with_fuel (fuel_for (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &r')
          &r')
      with | q' | e end |- Ev.
      * match &q' with | v r2 end.
        match (reading.value.consumption
                (fuel_for (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &r'))
        with | CV _ end.
        let proof cv := &CV &r' &v &r2 &Ev.
        let proof w2 := reading.whitespace.consumption &r2.
        match (skip_whitespace &r2) with | | d r3 end.
        -- quod idem est.
        -- match (List.concatenation.suffix.transitivity &r' &r2 (&d :: &r3) &cv &w2) with
          | introduction q1 e1 end.
          let proof below
            := List.concatenation.suffix.transitivity &l0 &r' &r3
                  (Exists.introduction &q0 &e0)
                  (List.concatenation.suffix.transitivity &r' (&d :: &r3) &r3
                    (Exists.introduction &q1 &e1)
                    (Exists.introduction (&d :: []) (Identity.reflexivity _))).
          match (&IH &r3 &below) with | _ EM end.
          match &EM with | _ M end.
          leibniz &e1 in |- *.
          leibniz
            (fuel.concatenation (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &q1
                (&d :: &r3)),
            (fuel.concatenation (Nat.Successor (Nat.Successor (fuel_for &g &q0))) &q1
                (&d :: &r3))
            in |- *.
          leibniz
            (fuel.unfolding (fuel_for (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &q1)
                &d &r3),
            (fuel.unfolding (fuel_for (Nat.Successor (Nat.Successor (fuel_for &g &q0))) &q1)
                &d &r3)
            in |- *.
          leibniz
            <- (fuel.successor
                  (fuel_for (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &q1) &r3),
            <- (fuel.successor
                  (fuel_for (Nat.Successor (Nat.Successor (fuel_for &g &q0))) &q1) &r3)
            in |- *.
          leibniz
            (&M
              (Nat.Successor
                (fuel_for (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &q1))
              (Nat.Successor
                (fuel_for (Nat.Successor (Nat.Successor (fuel_for &g &q0))) &q1)))
            in |- *.
          quod idem est.
      * quod idem est.
  - quod idem est.
Qed.

End invariance. (* reading.value.invariance *)

(* reading.value.invariance *)
Lemma invariance
  : forall (l : List Utf8) (s : List Utf8), (forsome (q : List Utf8), l = q ++ s) ->
      (forall (f : Nat) (g : Nat),
        read_value_with_fuel (fuel_for f s) s = read_value_with_fuel (fuel_for g s) s)
      /\ (forall (f : Nat) (g : Nat),
            read_elements_with_fuel (Nat.Successor (fuel_for f s)) s
            = read_elements_with_fuel (Nat.Successor (fuel_for g s)) s)
      /\ (forall (f : Nat) (g : Nat),
            read_members_with_fuel (Nat.Successor (fuel_for f s)) s
            = read_members_with_fuel (Nat.Successor (fuel_for g s)) s).
Proof.
  intro l.
  match &l with | | c0 l0 by IH end per List.induction.
  - intros s h.
    match &h with | introduction q e end.
    match &q with | | x q' end.
    + simpl in &e.
      leibniz <- &e in |- *.
      divide et impera.
      * intros f g.
        match &f with | | f' end; match &g with | | g' end; simpl in |- *; quod idem est.
      * divide et impera.
        -- intros f g.
          match &f with | | f' end; match &g with | | g' end; simpl in |- *; quod idem est.
        -- intros f g.
          simpl in |- *.
          quod idem est.
    + simpl in &e.
      ex &e quodlibet.
  - intros s h.
    match &h with | introduction q e end.
    match &q with | | x q' end.
    + simpl in &e.
      leibniz <- &e in |- *.
      divide et impera.
      * ipso (reading.value.invariance.value &c0 &l0 &IH).
      * divide et impera.
        -- ipso (reading.value.invariance.elements &c0 &l0 &IH).
        -- ipso (reading.value.invariance.members &c0 &l0 &IH).
    + simpl in &e.
      match (List.cons.injectivity &e) with | _ e' end.
      ipso (&IH &s (Exists.introduction &q' &e')).
Qed.

(* Every fuel from [fuel_for Nat.One l] on gives the answer that one gives,
 * so a text it refuses is refused on any fuel.
 *)
(* reading.value.sufficiency *)
Theorem sufficiency
  : forall (f : Nat) (l : List Utf8),
      read_value_with_fuel (fuel_for f l) l = read_value_with_fuel (fuel_for Nat.One l) l.
Proof.
  intros f l.
  match (reading.value.invariance &l &l (Exists.introduction [] (Identity.reflexivity _))) with
  | V _ end.
  ipso (&V &f Nat.One).
Qed.

(* None of the three readers refuses for want of fuel on a fuel of
 * [fuel_for], each calling the others on a suffix.
 *)
Module inexhaustibility. (* reading.value.inexhaustibility *)

(* reading.value.inexhaustibility.value *)
Lemma value
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        (forall (f : Nat) (r : List Utf8),
          ~ (read_value_with_fuel (fuel_for f s) s
            = Result.Error (Error.OutOfFuel, r)%prod))
        /\ (forall (f : Nat) (r : List Utf8),
              ~ (read_elements_with_fuel (Nat.Successor (fuel_for f s)) s
                = Result.Error (Error.OutOfFuel, r)%prod))
        /\ (forall (f : Nat) (r : List Utf8),
              ~ (read_members_with_fuel (Nat.Successor (fuel_for f s)) s
                = Result.Error (Error.OutOfFuel, r)%prod))) ->
      forall (f : Nat) (r : List Utf8),
        ~ (read_value_with_fuel (fuel_for f (c0 :: l0)) (c0 :: l0)
          = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros c0 l0 IH f r e.
  leibniz (fuel.unfolding &f &c0 &l0) in &e.
  leibniz (reading.value.unfolding (Nat.Successor (fuel_for &f &l0)) (&c0 :: &l0)) in &e.
  let proof w := reading.whitespace.consumption (&c0 :: &l0).
  match (skip_whitespace (&c0 :: &l0)) with | | c r0 end.
  - ex (refusal.reason &e) quodlibet.
  - match (List.concatenation.suffix.descent &c0 &l0 &c &r0 &w) with | introduction q0 e0 end.
    match (&IH &r0 (Exists.introduction &q0 &e0)) with | _ EM end.
    match &EM with | E M end.
    leibniz &e0 in &e.
    leibniz (fuel.concatenation &f &q0 &r0) in &e.
    match (is_byte &c 0x5b%byte) with | | end.
    + match (skip_whitespace &r0) with | | d r1 end.
      * ex (refusal.reason &e) quodlibet.
      * match (is_byte &d 0x5d%byte) with | | end.
        -- ex &e quodlibet.
        -- match (read_elements_with_fuel (Nat.Successor (fuel_for (fuel_for &f &q0) &r0)) &r0)
          with | q | g end |- Ee.
          ++ simpl in &e.
            ex &e quodlibet.
          ++ simpl in &e.
            leibniz (Result.error.injectivity &e) in &Ee.
            ipso (&E (fuel_for &f &q0) &r &Ee).
    + match (is_byte &c 0x7b%byte) with | | end.
      * match (skip_whitespace &r0) with | | d r1 end.
        -- ex (refusal.reason &e) quodlibet.
        -- match (is_byte &d 0x7d%byte) with | | end.
          ++ ex &e quodlibet.
          ++ match (read_members_with_fuel (Nat.Successor (fuel_for (fuel_for &f &q0) &r0)) &r0)
            with | q | g end |- Em.
            ** simpl in &e.
              ex &e quodlibet.
            ** simpl in &e.
              leibniz (Result.error.injectivity &e) in &Em.
              ipso (&M (fuel_for &f &q0) &r &Em).
      * ipso (reading.primitive.inexhaustibility (&c :: &r0) &r &e).
Qed.

(* reading.value.inexhaustibility.elements *)
Lemma elements
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        (forall (f : Nat) (r : List Utf8),
          ~ (read_value_with_fuel (fuel_for f s) s
            = Result.Error (Error.OutOfFuel, r)%prod))
        /\ (forall (f : Nat) (r : List Utf8),
              ~ (read_elements_with_fuel (Nat.Successor (fuel_for f s)) s
                = Result.Error (Error.OutOfFuel, r)%prod))
        /\ (forall (f : Nat) (r : List Utf8),
              ~ (read_members_with_fuel (Nat.Successor (fuel_for f s)) s
                = Result.Error (Error.OutOfFuel, r)%prod))) ->
      forall (f : Nat) (r : List Utf8),
        ~ (read_elements_with_fuel (Nat.Successor (fuel_for f (c0 :: l0))) (c0 :: l0)
          = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros c0 l0 IH f r e.
  leibniz (reading.elements.unfolding (fuel_for &f (&c0 :: &l0)) (&c0 :: &l0)) in &e.
  match (read_value_with_fuel (fuel_for &f (&c0 :: &l0)) (&c0 :: &l0)) with | q | g end |- Ev.
  - match &q with | v r0 end.
    match (reading.value.consumption (fuel_for &f (&c0 :: &l0))) with | CV _ end.
    let proof cv := &CV (&c0 :: &l0) &v &r0 &Ev.
    let proof w := reading.whitespace.consumption &r0.
    match (skip_whitespace &r0) with | | c r' end.
    + ex (refusal.reason &e) quodlibet.
    + match (is_byte &c 0x2c%byte) with | | end.
      * match
          (List.concatenation.suffix.descent &c0 &l0 &c &r'
            (List.concatenation.suffix.transitivity (&c0 :: &l0) &r0 (&c :: &r') &cv &w))
        with | introduction q0 e0 end.
        match (&IH &r' (Exists.introduction &q0 &e0)) with | _ EM end.
        match &EM with | E _ end.
        leibniz (fuel.unfolding &f &c0 &l0), &e0 in &e.
        leibniz (fuel.concatenation &f &q0 &r') in &e.
        leibniz <- (fuel.successor (fuel_for &f &q0) &r') in &e.
        match
          (read_elements_with_fuel (Nat.Successor (fuel_for (Nat.Successor (fuel_for &f &q0)) &r'))
            &r')
        with | q' | g end |- Ee.
        -- simpl in &e.
          ex &e quodlibet.
        -- simpl in &e.
          leibniz (Result.error.injectivity &e) in &Ee.
          ipso (&E (Nat.Successor (fuel_for &f &q0)) &r &Ee).
      * match (is_byte &c 0x5d%byte) with | | end.
        -- ex &e quodlibet.
        -- ex (refusal.reason &e) quodlibet.
  - leibniz (Result.error.injectivity &e) in &Ev.
    ipso (reading.value.inexhaustibility.value &c0 &l0 &IH &f &r &Ev).
Qed.

(* reading.value.inexhaustibility.members *)
Lemma members
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        (forall (f : Nat) (r : List Utf8),
          ~ (read_value_with_fuel (fuel_for f s) s
            = Result.Error (Error.OutOfFuel, r)%prod))
        /\ (forall (f : Nat) (r : List Utf8),
              ~ (read_elements_with_fuel (Nat.Successor (fuel_for f s)) s
                = Result.Error (Error.OutOfFuel, r)%prod))
        /\ (forall (f : Nat) (r : List Utf8),
              ~ (read_members_with_fuel (Nat.Successor (fuel_for f s)) s
                = Result.Error (Error.OutOfFuel, r)%prod))) ->
      forall (f : Nat) (r : List Utf8),
        ~ (read_members_with_fuel (Nat.Successor (fuel_for f (c0 :: l0))) (c0 :: l0)
          = Result.Error (Error.OutOfFuel, r)%prod).
Proof.
  intros c0 l0 IH f r e.
  leibniz (reading.members.unfolding (fuel_for &f (&c0 :: &l0)) (&c0 :: &l0)) in &e.
  let proof w := reading.whitespace.consumption (&c0 :: &l0).
  match (read_string (skip_whitespace (&c0 :: &l0))) with | q | g end |- Es.
  - match &q with | n r0 end.
    let proof a0
      := List.concatenation.suffix.transitivity (&c0 :: &l0) (skip_whitespace (&c0 :: &l0)) &r0
          &w (reading.string.consumption (skip_whitespace (&c0 :: &l0)) &n &r0 &Es).
    let proof w0 := reading.whitespace.consumption &r0.
    match (skip_whitespace &r0) with | | c r' end.
    + ex (refusal.reason &e) quodlibet.
    + match (is_byte &c 0x3a%byte) with | | end.
      * match
          (List.concatenation.suffix.descent &c0 &l0 &c &r'
            (List.concatenation.suffix.transitivity (&c0 :: &l0) &r0 (&c :: &r') &a0 &w0))
        with | introduction q0 e0 end.
        match (&IH &r' (Exists.introduction &q0 &e0)) with | V _ end.
        leibniz (fuel.unfolding &f &c0 &l0), &e0 in &e.
        leibniz (fuel.concatenation &f &q0 &r') in &e.
        leibniz <- (fuel.successor (fuel_for &f &q0) &r') in &e.
        leibniz <- (fuel.successor (Nat.Successor (fuel_for &f &q0)) &r') in &e.
        match
          (read_value_with_fuel (fuel_for (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &r')
            &r')
        with | q' | g end |- Ev.
        -- match &q' with | v r2 end.
          match
            (reading.value.consumption
              (fuel_for (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &r'))
          with | CV _ end.
          let proof cv := &CV &r' &v &r2 &Ev.
          let proof w2 := reading.whitespace.consumption &r2.
          match (skip_whitespace &r2) with | | d r3 end.
          ++ ex (refusal.reason &e) quodlibet.
          ++ match (is_byte &d 0x2c%byte) with | | end.
            ** match (List.concatenation.suffix.transitivity &r' &r2 (&d :: &r3) &cv &w2) with
              | introduction q1 e1 end.
              let proof below
                := List.concatenation.suffix.transitivity &l0 &r' &r3
                    (Exists.introduction &q0 &e0)
                    (List.concatenation.suffix.transitivity &r' (&d :: &r3) &r3
                      (Exists.introduction &q1 &e1)
                      (Exists.introduction (&d :: []) (Identity.reflexivity _))).
              match (&IH &r3 &below) with | _ EM end.
              match &EM with | _ M end.
              leibniz &e1 in &e.
              leibniz
                (fuel.concatenation (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &q1
                  (&d :: &r3))
                in &e.
              leibniz
                (fuel.unfolding (fuel_for (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &q1)
                  &d &r3)
                in &e.
              leibniz
                <- (fuel.successor
                    (fuel_for (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &q1) &r3)
                in &e.
              match
                (read_members_with_fuel
                  (Nat.Successor
                    (fuel_for
                      (Nat.Successor
                        (fuel_for (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &q1))
                      &r3))
                  &r3)
              with | q'' | g end |- Em.
              --- simpl in &e.
                ex &e quodlibet.
              --- simpl in &e.
                leibniz (Result.error.injectivity &e) in &Em.
                ipso
                  (&M
                    (Nat.Successor
                      (fuel_for (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &q1))
                    &r &Em).
            ** match (is_byte &d 0x7d%byte) with | | end.
              --- ex &e quodlibet.
              --- ex (refusal.reason &e) quodlibet.
        -- leibniz (Result.error.injectivity &e) in &Ev.
          ipso (&V (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &r &Ev).
      * ex (refusal.reason &e) quodlibet.
  - leibniz (Result.error.injectivity &e) in &Es.
    ipso (reading.string.inexhaustibility (skip_whitespace (&c0 :: &l0)) &r &Es).
Qed.

End inexhaustibility. (* reading.value.inexhaustibility *)

(* reading.value.inexhaustibility *)
Lemma inexhaustibility
  : forall (l : List Utf8) (s : List Utf8), (forsome (q : List Utf8), l = q ++ s) ->
      (forall (f : Nat) (r : List Utf8),
        ~ (read_value_with_fuel (fuel_for f s) s
          = Result.Error (Error.OutOfFuel, r)%prod))
      /\ (forall (f : Nat) (r : List Utf8),
            ~ (read_elements_with_fuel (Nat.Successor (fuel_for f s)) s
              = Result.Error (Error.OutOfFuel, r)%prod))
      /\ (forall (f : Nat) (r : List Utf8),
            ~ (read_members_with_fuel (Nat.Successor (fuel_for f s)) s
              = Result.Error (Error.OutOfFuel, r)%prod)).
Proof.
  intro l.
  match &l with | | c0 l0 by IH end per List.induction.
  - intros s h.
    match &h with | introduction q e end.
    match &q with | | x q' end.
    + simpl in &e.
      leibniz <- &e in |- *.
      divide et impera.
      * intros f r e'.
        match &f with | | f' end; simpl in &e'; ex (refusal.reason &e') quodlibet.
      * divide et impera.
        -- intros f r e'.
          match &f with | | f' end; simpl in &e'; ex (refusal.reason &e') quodlibet.
        -- intros f r e'.
          simpl in &e'.
          ex (refusal.reason &e') quodlibet.
    + simpl in &e.
      ex &e quodlibet.
  - intros s h.
    match &h with | introduction q e end.
    match &q with | | x q' end.
    + simpl in &e.
      leibniz <- &e in |- *.
      divide et impera.
      * ipso (reading.value.inexhaustibility.value &c0 &l0 &IH).
      * divide et impera.
        -- ipso (reading.value.inexhaustibility.elements &c0 &l0 &IH).
        -- ipso (reading.value.inexhaustibility.members &c0 &l0 &IH).
    + simpl in &e.
      match (List.cons.injectivity &e) with | _ e' end.
      ipso (&IH &s (Exists.introduction &q' &e')).
Qed.

End value. (* reading.value *)

End reading. (* reading *)

(* Reading without fuel. The three readers become one descent, on which of
 * them runs and on what: [Coproduct.left l] reads a value of [l],
 * [Coproduct.right (Coproduct.left l)] the elements after an opening bracket,
 * [Coproduct.right (Coproduct.right l)] the members after an opening brace.
 * A call is measured by twice the length of its list, and one more for the
 * elements, which read their first value on the same list. Each answer comes
 * with the evidence that what follows it is a suffix of [l], which is what
 * lets the next call descend; the readers stand after the laws that evidence
 * is taken from.
 *)

Local Abbreviation Key := (Coproduct (List Utf8) (Coproduct (List Utf8) (List Utf8))).

(* What follows the answer [q] of a reader given [l] is a suffix of [l]. *)
(* [forall {A : Type}, List Utf8 -> Result (A * List Utf8) (Error * List Utf8) -> Prop] *)
Definition Suffix := fun {A : Type} (l : List Utf8)
    (q : Result (A * List Utf8) (Error * List Utf8)) .
  forall (v : A) (r : List Utf8),
    q = Result.Ok (v, r)%prod -> forsome (p : List Utf8), l = p ++ r.

(* [Key -> Nat0] *)
Definition measure := fun (k : Key) .
  match k with
  | Coproduct.left l                    => (List.length l + List.length l)%n0
  | Coproduct.right (Coproduct.left l)  => (++ (List.length l + List.length l))%n0
  | Coproduct.right (Coproduct.right l) => (List.length l + List.length l)%n0
  end.

(* The answer of each reader with the evidence about what follows it. *)
(* [Key -> Type] *)
Definition Answer := fun (k : Key) .
  match k return Type with
  | Coproduct.left l =>
      Sigma (Result (Json * List Utf8) (Error * List Utf8)) (Suffix l)
  | Coproduct.right (Coproduct.left l) =>
      Sigma (Result (List Json * List Utf8) (Error * List Utf8)) (Suffix l)
  | Coproduct.right (Coproduct.right l) =>
      Sigma (Result (List (Utf8.String * Json) * List Utf8) (Error * List Utf8)) (Suffix l)
  end.

Module suffix. (* suffix *)

(* suffix.refusal *)
Lemma refusal
  : forall {A : Type} (l : List Utf8) (w : Error * List Utf8),
      @Suffix A l (Result.Error w).
Proof.
  intros A l w.
  simpl Suffix in |- *.
  intros v r e.
  ex &e quodlibet.
Qed.

(* suffix.acceptance *)
Lemma acceptance
  : forall {A : Type} (l : List Utf8) (v : A) (r : List Utf8),
      (forsome (p : List Utf8), l = p ++ r) -> Suffix l (Result.Ok (v, r)%prod).
Proof.
  intros A l v r h.
  simpl Suffix in |- *.
  intros v' r' e.
  match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
  leibniz <- &er in |- *.
  ipso &h.
Qed.

(* suffix.widening *)
Lemma widening
  : forall {A : Type} (l : List Utf8) (m : List Utf8)
      (q : Result (A * List Utf8) (Error * List Utf8)),
      (forsome (p : List Utf8), l = p ++ m) -> Suffix m q -> Suffix l q.
Proof.
  intros A l m q h s.
  simpl Suffix in &s |- *.
  intros v r e.
  ipso (List.concatenation.suffix.transitivity &l &m &r &h (&s &v &r &e)).
Qed.

(* suffix.mapping *)
Lemma mapping
  : forall {A : Type} {B : Type} (f : A -> B) (l : List Utf8) (m : List Utf8)
      (q : Result (A * List Utf8) (Error * List Utf8)),
      (forsome (p : List Utf8), l = p ++ m) -> Suffix m q ->
      Suffix l (Result.map (Product.map_first f) q).
Proof.
  intros A B f l m q h s.
  simpl Suffix in &s |- *.
  intros v r e.
  match &q with | q' | g end.
  - match &q' with | a r0 end.
    simpl in &e.
    match (Product.introduction.injectivity (Result.ok.injectivity &e)) with | _ er end.
    leibniz <- &er in |- *.
    ipso
      (List.concatenation.suffix.transitivity &l &m &r0 &h
        (&s &a &r0 (Identity.reflexivity _))).
  - simpl in &e.
    ex &e quodlibet.
Qed.

End suffix. (* suffix *)

Module measure. (* measure *)

Module value. (* measure.value *)

(* measure.value.elements *)
Lemma elements
  : forall (l : List Utf8) (c : Utf8) (r : List Utf8),
      (forsome (p : List Utf8), l = p ++ c :: r) ->
      Induced (<)%n0 measure (Coproduct.right (Coproduct.left r)) (Coproduct.left l).
Proof.
  intros l c r h.
  ipso
    (Induced.introduction
      (Nat0.order.doubling _ _ (List.length.suffix.strictness &l &c &r &h))).
Qed.

(* measure.value.members *)
Lemma members
  : forall (l : List Utf8) (c : Utf8) (r : List Utf8),
      (forsome (p : List Utf8), l = p ++ c :: r) ->
      Induced (<)%n0 measure (Coproduct.right (Coproduct.right r)) (Coproduct.left l).
Proof.
  intros l c r h.
  ipso
    (Induced.introduction
      (Nat0.order.strict.transitivity
        (Nat0.increment.order.extensivity (List.length &r + List.length &r)%n0)
        (Nat0.order.doubling _ _ (List.length.suffix.strictness &l &c &r &h)))).
Qed.

End value. (* measure.value *)

Module elements. (* measure.elements *)

(* measure.elements.value *)
Lemma value
  : forall (l : List Utf8),
      Induced (<)%n0 measure (Coproduct.left l) (Coproduct.right (Coproduct.left l)).
Proof.
  intros l.
  ipso
    (Induced.introduction
      (Nat0.increment.order.extensivity (List.length &l + List.length &l)%n0)).
Qed.

(* measure.elements.elements *)
Lemma elements
  : forall (l : List Utf8) (c : Utf8) (r : List Utf8),
      (forsome (p : List Utf8), l = p ++ c :: r) ->
      Induced (<)%n0 measure
        (Coproduct.right (Coproduct.left r)) (Coproduct.right (Coproduct.left l)).
Proof.
  intros l c r h.
  let proof double
    := Nat0.order.strict.transitivity
        (Nat0.increment.order.extensivity (List.length &r + List.length &r)%n0)
        (Nat0.order.doubling _ _ (List.length.suffix.strictness &l &c &r &h)).
  let proof raised
    := Nat0.addition.order.strict.monotonicity (Nat0.Positive Nat.One) _ _ &double.
  leibniz
    <- (Nat0.increment.specification (List.length &r + List.length &r)%n0),
    <- (Nat0.increment.specification (List.length &l + List.length &l)%n0)
    in &raised.
  ipso (Induced.introduction &raised).
Qed.

End elements. (* measure.elements *)

Module members. (* measure.members *)

(* measure.members.value *)
Lemma value
  : forall (l : List Utf8) (c : Utf8) (r : List Utf8),
      (forsome (p : List Utf8), l = p ++ c :: r) ->
      Induced (<)%n0 measure (Coproduct.left r) (Coproduct.right (Coproduct.right l)).
Proof.
  intros l c r h.
  ipso
    (Induced.introduction
      (Nat0.order.strict.transitivity
        (Nat0.increment.order.extensivity (List.length &r + List.length &r)%n0)
        (Nat0.order.doubling _ _ (List.length.suffix.strictness &l &c &r &h)))).
Qed.

(* measure.members.members *)
Lemma members
  : forall (l : List Utf8) (c : Utf8) (r : List Utf8),
      (forsome (p : List Utf8), l = p ++ c :: r) ->
      Induced (<)%n0 measure
        (Coproduct.right (Coproduct.right r)) (Coproduct.right (Coproduct.right l)).
Proof.
  intros l c r h.
  ipso
    (Induced.introduction
      (Nat0.order.strict.transitivity
        (Nat0.increment.order.extensivity (List.length &r + List.length &r)%n0)
        (Nat0.order.doubling _ _ (List.length.suffix.strictness &l &c &r &h)))).
Qed.

End members. (* measure.members *)

End measure. (* measure *)

(* [forall (l : List Utf8),
 *    (forall (y : Key), Induced (<)%n0 measure y (Coproduct.left l) -> Answer y) ->
 *    Answer (Coproduct.left l)]
 *)
Definition descend_value := fun (l : List Utf8)
    (recurse : forall (y : Key), Induced (<)%n0 measure y (Coproduct.left l) -> Answer y) .
  match skip_whitespace l as m
    return
      (forsome (p : List Utf8), l = p ++ m) ->
      Sigma (Result (Json * List Utf8) (Error * List Utf8)) (Suffix l)
  with
  | [] =>
      fun (_ : forsome (p : List Utf8), l = p ++ []) .
        Sigma.introduction (Result.Error (Error.UnexpectedEnd, [])%prod)
          (suffix.refusal l _)
  | c :: r =>
      fun (w : forsome (p : List Utf8), l = p ++ c :: r) .
        let below := List.concatenation.suffix.transitivity l (c :: r) r w
                      (Exists.introduction (c :: []) (Identity.reflexivity _)) in
        match is_byte c 0x5b%byte with
        | true =>
            match skip_whitespace r as m
              return
                (forsome (p : List Utf8), r = p ++ m) ->
                Sigma (Result (Json * List Utf8) (Error * List Utf8)) (Suffix l)
            with
            | [] =>
                fun (_ : forsome (p : List Utf8), r = p ++ []) .
                  Sigma.introduction (Result.Error (Error.UnexpectedEnd, [])%prod)
                    (suffix.refusal l _)
            | d :: r' =>
                fun (w' : forsome (p : List Utf8), r = p ++ d :: r') .
                  match is_byte d 0x5d%byte with
                  | true =>
                      Sigma.introduction (Result.Ok (Json.Array [], r')%prod)
                        (suffix.acceptance l (Json.Array []) r'
                          (List.concatenation.suffix.transitivity l (d :: r') r'
                            (List.concatenation.suffix.transitivity l r (d :: r') below w')
                            (Exists.introduction (d :: []) (Identity.reflexivity _))))
                  | false =>
                      let s := recurse (Coproduct.right (Coproduct.left r))
                                (measure.value.elements l c r w) in
                      Sigma.introduction
                        (Result.map (Product.map_first Json.Array) (Sigma.witness s))
                        (suffix.mapping Json.Array l r (Sigma.witness s) below
                          (Sigma.evidence s))
                  end
            end (reading.whitespace.consumption r)
        | false =>
            match is_byte c 0x7b%byte with
            | true =>
                match skip_whitespace r as m
                  return
                    (forsome (p : List Utf8), r = p ++ m) ->
                    Sigma (Result (Json * List Utf8) (Error * List Utf8)) (Suffix l)
                with
                | [] =>
                    fun (_ : forsome (p : List Utf8), r = p ++ []) .
                      Sigma.introduction (Result.Error (Error.UnexpectedEnd, [])%prod)
                        (suffix.refusal l _)
                | d :: r' =>
                    fun (w' : forsome (p : List Utf8), r = p ++ d :: r') .
                      match is_byte d 0x7d%byte with
                      | true =>
                          Sigma.introduction (Result.Ok (Json.Object [], r')%prod)
                            (suffix.acceptance l (Json.Object []) r'
                              (List.concatenation.suffix.transitivity l (d :: r') r'
                                (List.concatenation.suffix.transitivity l r (d :: r') below w')
                                (Exists.introduction (d :: []) (Identity.reflexivity _))))
                      | false =>
                          let s := recurse (Coproduct.right (Coproduct.right r))
                                    (measure.value.members l c r w) in
                          Sigma.introduction
                            (Result.map (Product.map_first Json.Object) (Sigma.witness s))
                            (suffix.mapping Json.Object l r (Sigma.witness s) below
                              (Sigma.evidence s))
                      end
                end (reading.whitespace.consumption r)
            | false =>
                Sigma.introduction (read_primitive (c :: r))
                  (suffix.widening l (c :: r) (read_primitive (c :: r)) w
                    (reading.primitive.consumption (c :: r)))
            end
        end
  end (reading.whitespace.consumption l).

(* [forall (l : List Utf8),
 *    (forall (y : Key),
 *      Induced (<)%n0 measure y (Coproduct.right (Coproduct.left l)) -> Answer y) ->
 *    Answer (Coproduct.right (Coproduct.left l))]
 *)
Definition descend_elements := fun (l : List Utf8)
    (recurse
      : forall (y : Key),
          Induced (<)%n0 measure y (Coproduct.right (Coproduct.left l)) -> Answer y) .
  let s := recurse (Coproduct.left l) (measure.elements.value l) in
  match Sigma.witness s as q
    return
      Suffix l q -> Sigma (Result (List Json * List Utf8) (Error * List Utf8)) (Suffix l)
  with
  | Result.Error e =>
      fun (_ : Suffix l (Result.Error e)) . Sigma.introduction (Result.Error e) (suffix.refusal l e)
  | Result.Ok (Product.introduction v r) =>
      fun (h : Suffix l (Result.Ok (v, r)%prod)) .
        let hr := h v r (Identity.reflexivity _) in
        match skip_whitespace r as m
          return
            (forsome (p : List Utf8), r = p ++ m) ->
            Sigma (Result (List Json * List Utf8) (Error * List Utf8)) (Suffix l)
        with
        | [] =>
            fun (_ : forsome (p : List Utf8), r = p ++ []) .
              Sigma.introduction (Result.Error (Error.UnexpectedEnd, [])%prod)
                (suffix.refusal l _)
        | c :: r' =>
            fun (w : forsome (p : List Utf8), r = p ++ c :: r') .
              let hc := List.concatenation.suffix.transitivity l r (c :: r') hr w in
              let below := List.concatenation.suffix.transitivity l (c :: r') r' hc
                            (Exists.introduction (c :: []) (Identity.reflexivity _)) in
              match is_byte c 0x2c%byte with
              | true =>
                  let s' := recurse (Coproduct.right (Coproduct.left r'))
                              (measure.elements.elements l c r' hc) in
                  Sigma.introduction
                    (Result.map (Product.map_first (fun (vs : List Json) . v :: vs))
                      (Sigma.witness s'))
                    (suffix.mapping (fun (vs : List Json) . v :: vs) l r' (Sigma.witness s')
                      below (Sigma.evidence s'))
              | false =>
                  match is_byte c 0x5d%byte with
                  | true =>
                      Sigma.introduction (Result.Ok (v :: [], r')%prod)
                        (suffix.acceptance l (v :: []) r' below)
                  | false =>
                      Sigma.introduction
                        (Result.Error (Error.UnexpectedCharacter, c :: r')%prod)
                        (suffix.refusal l _)
                  end
              end
        end (reading.whitespace.consumption r)
  end (Sigma.evidence s).

(* [forall (l : List Utf8),
 *    (forall (y : Key),
 *      Induced (<)%n0 measure y (Coproduct.right (Coproduct.right l)) -> Answer y) ->
 *    Answer (Coproduct.right (Coproduct.right l))]
 *)
Definition descend_members := fun (l : List Utf8)
    (recurse
      : forall (y : Key),
          Induced (<)%n0 measure y (Coproduct.right (Coproduct.right l)) -> Answer y) .
  match read_string (skip_whitespace l) as q
    return
      Suffix (skip_whitespace l) q ->
      Sigma (Result (List (Utf8.String * Json) * List Utf8) (Error * List Utf8)) (Suffix l)
  with
  | Result.Error e =>
      fun (_ : Suffix (skip_whitespace l) (Result.Error e)) .
        Sigma.introduction (Result.Error e) (suffix.refusal l e)
  | Result.Ok (Product.introduction n r) =>
      fun (h : Suffix (skip_whitespace l) (Result.Ok (n, r)%prod)) .
        let hr := List.concatenation.suffix.transitivity l (skip_whitespace l) r
                    (reading.whitespace.consumption l) (h n r (Identity.reflexivity _)) in
        match skip_whitespace r as m
          return
            (forsome (p : List Utf8), r = p ++ m) ->
            Sigma (Result (List (Utf8.String * Json) * List Utf8) (Error * List Utf8)) (Suffix l)
        with
        | [] =>
            fun (_ : forsome (p : List Utf8), r = p ++ []) .
              Sigma.introduction (Result.Error (Error.UnexpectedEnd, [])%prod)
                (suffix.refusal l _)
        | c :: r' =>
            fun (w : forsome (p : List Utf8), r = p ++ c :: r') .
              let hc := List.concatenation.suffix.transitivity l r (c :: r') hr w in
              match is_byte c 0x3a%byte with
              | false =>
                  Sigma.introduction
                    (Result.Error (Error.UnexpectedCharacter, c :: r')%prod)
                    (suffix.refusal l _)
              | true =>
                  let s := recurse (Coproduct.left r') (measure.members.value l c r' hc) in
                  let below := List.concatenation.suffix.transitivity l (c :: r') r' hc
                                (Exists.introduction (c :: []) (Identity.reflexivity _)) in
                  match Sigma.witness s as q
                    return
                      Suffix r' q ->
                      Sigma (Result (List (Utf8.String * Json) * List Utf8) (Error * List Utf8))
                        (Suffix l)
                  with
                  | Result.Error e =>
                      fun (_ : Suffix r' (Result.Error e)) .
                        Sigma.introduction (Result.Error e) (suffix.refusal l e)
                  | Result.Ok (Product.introduction v r'') =>
                      fun (h' : Suffix r' (Result.Ok (v, r'')%prod)) .
                        let hv := List.concatenation.suffix.transitivity l r' r'' below
                                    (h' v r'' (Identity.reflexivity _)) in
                        match skip_whitespace r'' as m
                          return
                            (forsome (p : List Utf8), r'' = p ++ m) ->
                            Sigma
                              (Result (List (Utf8.String * Json) * List Utf8) (Error * List Utf8))
                              (Suffix l)
                        with
                        | [] =>
                            fun (_ : forsome (p : List Utf8), r'' = p ++ []) .
                              Sigma.introduction
                                (Result.Error (Error.UnexpectedEnd, [])%prod)
                                (suffix.refusal l _)
                        | d :: r''' =>
                            fun (w' : forsome (p : List Utf8), r'' = p ++ d :: r''') .
                              let hd := List.concatenation.suffix.transitivity l r'' (d :: r''')
                                          hv w' in
                              let rest := List.concatenation.suffix.transitivity l (d :: r''')
                                            r''' hd
                                            (Exists.introduction (d :: [])
                                              (Identity.reflexivity _)) in
                              match is_byte d 0x2c%byte with
                              | true =>
                                  let s' := recurse (Coproduct.right (Coproduct.right r'''))
                                              (measure.members.members l d r''' hd) in
                                  Sigma.introduction
                                    (Result.map
                                      (Product.map_first
                                        (fun (ms : List (Utf8.String * Json)) . (n, v)%prod :: ms))
                                      (Sigma.witness s'))
                                    (suffix.mapping
                                      (fun (ms : List (Utf8.String * Json)) . (n, v)%prod :: ms)
                                      l r''' (Sigma.witness s') rest (Sigma.evidence s'))
                              | false =>
                                  match is_byte d 0x7d%byte with
                                  | true =>
                                      Sigma.introduction
                                        (Result.Ok ((n, v)%prod :: [], r''')%prod)
                                        (suffix.acceptance l ((n, v)%prod :: []) r''' rest)
                                  | false =>
                                      Sigma.introduction
                                        (Result.Error
                                          (Error.UnexpectedCharacter, d :: r''')%prod)
                                        (suffix.refusal l _)
                                  end
                              end
                        end (reading.whitespace.consumption r'')
                  end (Sigma.evidence s)
              end
        end (reading.whitespace.consumption r)
  end (reading.string.consumption (skip_whitespace l)).

(* [Induction.Step (Induced (<)%n0 measure) Answer] *)
Definition descent := fun (k : Key)
    (recurse : forall (y : Key), Induced (<)%n0 measure y k -> Answer y) .
  match k as k0
    return (forall (y : Key), Induced (<)%n0 measure y k0 -> Answer y) -> Answer k0
  with
  | Coproduct.left l =>
      fun (recurse' : forall (y : Key), Induced (<)%n0 measure y (Coproduct.left l) -> Answer y) .
        descend_value l recurse'
  | Coproduct.right (Coproduct.left l) =>
      fun (recurse'
        : forall (y : Key),
            Induced (<)%n0 measure y (Coproduct.right (Coproduct.left l)) -> Answer y) .
        descend_elements l recurse'
  | Coproduct.right (Coproduct.right l) =>
      fun (recurse'
        : forall (y : Key),
            Induced (<)%n0 measure y (Coproduct.right (Coproduct.right l)) -> Answer y) .
        descend_members l recurse'
  end recurse.

(* A value at the front of [l] after its whitespace, and what follows it,
 * read by descent: the answer of [read_value_with_fuel] with no fuel.
 *)
(* [List Utf8 -> Result (Json * List Utf8) (Error * List Utf8)] *)
Definition read_value := fun (l : List Utf8) .
  Sigma.witness
    (@WF.recursion Key (Induced (<)%n0 measure) Answer
      (WF.induced (<)%n0 measure Nat0_less_than_well_founded)
      descent (Coproduct.left l)).

(* [List Utf8 -> Result (List Json * List Utf8) (Error * List Utf8)] *)
Definition read_elements := fun (l : List Utf8) .
  Sigma.witness
    (@WF.recursion Key (Induced (<)%n0 measure) Answer
      (WF.induced (<)%n0 measure Nat0_less_than_well_founded)
      descent (Coproduct.right (Coproduct.left l))).

(* [List Utf8 -> Result (List (Utf8.String * Json) * List Utf8) (Error * List Utf8)] *)
Definition read_members := fun (l : List Utf8) .
  Sigma.witness
    (@WF.recursion Key (Induced (<)%n0 measure) Answer
      (WF.induced (<)%n0 measure Nat0_less_than_well_founded)
      descent (Coproduct.right (Coproduct.right l))).

Module convert. (* convert *)

Module into := generator. (* convert.into *)

Module from. (* convert.from *)

Module utf8_string. (* convert.from.utf8_string *)

(* The value of the text [s] as RFC 8259 reads one: whitespace, a value and
 * whitespace, on a fuel of two for each character of [s] and one more. A
 * refusal holds its reason and the number of characters of [s] before the
 * point it stopped at. The fuel makes it the faster to compute in Rocq;
 * [convert.from.utf8_string] reads the same text by descent, with no fuel.
 *)
(* [Utf8.String -> Result Json (Error * Nat0)] *)
Definition fast := fun (s : Utf8.String) .
  let l := Utf8.String.convert.into.list s in
  let position := fun (r : List Utf8) . Nat0.saturating_sub (List.length l) (List.length r) in
  match read_value_with_fuel (fuel_for Nat.One l) l with
  | Result.Error (Product.introduction e r) => Result.Error (e, position r)%prod
  | Result.Ok (Product.introduction v r)    =>
      match skip_whitespace r with
      | []      => Result.Ok v
      | c :: r' => Result.Error (Error.TrailingInput, position (c :: r'))%prod
      end
  end.

End utf8_string. (* convert.from.utf8_string *)

(* The value of the text [s] as RFC 8259 reads one, as
 * [convert.from.utf8_string.fast] reads it, but by descent: no fuel, so no
 * [Error.OutOfFuel].
 *)
(* [Utf8.String -> Result Json (Error * Nat0)] *)
Definition utf8_string := fun (s : Utf8.String) .
  let l := Utf8.String.convert.into.list s in
  let position := fun (r : List Utf8) . Nat0.saturating_sub (List.length l) (List.length r) in
  match read_value l with
  | Result.Error (Product.introduction e r) => Result.Error (e, position r)%prod
  | Result.Ok (Product.introduction v r)    =>
      match skip_whitespace r with
      | []      => Result.Ok v
      | c :: r' => Result.Error (Error.TrailingInput, position (c :: r'))%prod
      end
  end.

End from. (* convert.from *)

End convert. (* convert *)

Module descent. (* descent *)

(* The descent gives what the readers on fuel give, on every accessibility
 * proof and every fuel of [fuel_for]: the three at once, each calling the
 * others on a suffix, as [reading.value.invariance] runs.
 *)
Module agreement. (* descent.agreement *)

(* descent.agreement.value *)
Lemma value
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.left s)) (f : Nat),
          Sigma.witness (Accessible.recursion descent (Coproduct.left s) a)
          = read_value_with_fuel (fuel_for f s) s)
        /\ (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.left s)))
              (f : Nat),
              Sigma.witness (Accessible.recursion descent (Coproduct.right (Coproduct.left s)) a)
              = read_elements_with_fuel (Nat.Successor (fuel_for f s)) s)
        /\ (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.right s)))
              (f : Nat),
              Sigma.witness (Accessible.recursion descent (Coproduct.right (Coproduct.right s)) a)
              = read_members_with_fuel (Nat.Successor (fuel_for f s)) s)) ->
      forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.left (c0 :: l0))) (f : Nat),
        Sigma.witness (Accessible.recursion descent (Coproduct.left (c0 :: l0)) a)
        = read_value_with_fuel (fuel_for f (c0 :: l0)) (c0 :: l0).
Proof.
  intros c0 l0 IH a f.
  leibniz (Accessible.recursion.unfolding descent (Coproduct.left (&c0 :: &l0)) &a) in |- *.
  leibniz (fuel.unfolding &f &c0 &l0) in |- *.
  leibniz (reading.value.unfolding (Nat.Successor (fuel_for &f &l0)) (&c0 :: &l0)) in |- *.
  simpl descent at 1 in |- *.
  simpl descend_value in |- *.
  let w := reading.whitespace.consumption (&c0 :: &l0) in |- *.
  let proof w := &w.
  extro &w.
  match (skip_whitespace (&c0 :: &l0)) with | | c r end.
  - intro w.
    simpl Sigma.witness at 1 in |- *.
    quod idem est.
  - intro w.
    match (List.concatenation.suffix.descent &c0 &l0 &c &r &w) with | introduction q0 e0 end.
    match (&IH &r (Exists.introduction &q0 &e0)) with | _ EM end.
    match &EM with | E M end.
    lemma fuel : fuel_for &f &l0 = fuel_for (fuel_for &f &q0) &r.
    {
      leibniz &e0 in |- *.
      ipso (fuel.concatenation &f &q0 &r).
    }
    leibniz &fuel in |- *.
    match (is_byte &c 0x5b%byte) with | | end.
    + let w' := reading.whitespace.consumption &r in |- *.
      let proof w' := &w'.
      extro &w'.
      match (skip_whitespace &r) with | | d r' end.
      * intro w'.
        simpl Sigma.witness at 1 in |- *.
        quod idem est.
      * intro w'.
        match (is_byte &d 0x5d%byte) with | | end.
        -- simpl Sigma.witness at 1 in |- *.
          quod idem est.
        -- simpl Sigma.witness at 1 in |- *.
          leibniz
            (&E (Accessible.descend &a (measure.value.elements (&c0 :: &l0) &c &r &w))
              (fuel_for &f &q0))
            in |- *.
          quod idem est.
    + match (is_byte &c 0x7b%byte) with | | end.
      * let w' := reading.whitespace.consumption &r in |- *.
        let proof w' := &w'.
        extro &w'.
        match (skip_whitespace &r) with | | d r' end.
        -- intro w'.
          simpl Sigma.witness at 1 in |- *.
          quod idem est.
        -- intro w'.
          match (is_byte &d 0x7d%byte) with | | end.
          ++ simpl Sigma.witness at 1 in |- *.
            quod idem est.
          ++ simpl Sigma.witness at 1 in |- *.
            leibniz
              (&M (Accessible.descend &a (measure.value.members (&c0 :: &l0) &c &r &w))
                (fuel_for &f &q0))
              in |- *.
            quod idem est.
      * simpl Sigma.witness at 1 in |- *.
        quod idem est.
Qed.

(* descent.agreement.elements *)
Lemma elements
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.left s)) (f : Nat),
          Sigma.witness (Accessible.recursion descent (Coproduct.left s) a)
          = read_value_with_fuel (fuel_for f s) s)
        /\ (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.left s)))
              (f : Nat),
              Sigma.witness (Accessible.recursion descent (Coproduct.right (Coproduct.left s)) a)
              = read_elements_with_fuel (Nat.Successor (fuel_for f s)) s)
        /\ (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.right s)))
              (f : Nat),
              Sigma.witness (Accessible.recursion descent (Coproduct.right (Coproduct.right s)) a)
              = read_members_with_fuel (Nat.Successor (fuel_for f s)) s)) ->
      forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.left (c0 :: l0))))
        (f : Nat),
        Sigma.witness (Accessible.recursion descent (Coproduct.right (Coproduct.left (c0 :: l0))) a)
        = read_elements_with_fuel (Nat.Successor (fuel_for f (c0 :: l0))) (c0 :: l0).
Proof.
  intros c0 l0 IH a f.
  let proof V := descent.agreement.value &c0 &l0 &IH.
  leibniz
    (Accessible.recursion.unfolding descent (Coproduct.right (Coproduct.left (&c0 :: &l0))) &a)
    in |- *.
  leibniz (reading.elements.unfolding (fuel_for &f (&c0 :: &l0)) (&c0 :: &l0)) in |- *.
  simpl descent at 1 in |- *.
  simpl descend_elements in |- *.
  leibniz <- (&V (Accessible.descend &a (measure.elements.value (&c0 :: &l0))) &f) in |- *.
  match
    (Accessible.recursion descent (Coproduct.left (&c0 :: &l0))
      (Accessible.descend &a (measure.elements.value (&c0 :: &l0))))
  with
  | q e
  end.
  match &q with | q' | g end.
  - match &q' with | v r end.
    symm in |- *.
    simpl Sigma.witness at 1 in |- *.
    symm in |- *.
    simpl Sigma.witness at 2 in |- *.
    let w := reading.whitespace.consumption &r in |- *.
    let proof w := &w.
    extro &w.
    match (skip_whitespace &r) with | | c r' end.
    + intro w.
      simpl Sigma.witness at 1 in |- *.
      quod idem est.
    + intro w.
      let hr
        := Sigma.evidence
            (@Sigma.introduction _ (Suffix (&c0 :: &l0)) (Result.Ok (&v, &r)%prod) &e)
            &v &r (Identity.reflexivity (Result.Ok (&v, &r)%prod))
        in |- *.
      match (is_byte &c 0x2c%byte) with | | end.
      * let proof hc := List.concatenation.suffix.transitivity (&c0 :: &l0) &r (&c :: &r') &hr &w.
        match (List.concatenation.suffix.descent &c0 &l0 &c &r' &hc) with
        | introduction q0 e0
        end.
        match (&IH &r' (Exists.introduction &q0 &e0)) with | _ EM end.
        match &EM with | E _ end.
        lemma fuel
          : fuel_for &f (&c0 :: &l0)
            = Nat.Successor (fuel_for (Nat.Successor (fuel_for &f &q0)) &r').
        {
          leibniz (fuel.unfolding &f &c0 &l0), &e0 in |- *.
          leibniz (fuel.concatenation &f &q0 &r') in |- *.
          leibniz <- (fuel.successor (fuel_for &f &q0) &r') in |- *.
          quod idem est.
        }
        simpl Sigma.witness at 1 in |- *.
        leibniz &fuel in |- *.
        leibniz
          (&E
            (Accessible.descend &a
              (measure.elements.elements (&c0 :: &l0) &c &r'
                (List.concatenation.suffix.transitivity (&c0 :: &l0) &r (&c :: &r') &hr &w)))
            (Nat.Successor (fuel_for &f &q0)))
          in |- *.
        quod idem est.
      * match (is_byte &c 0x5d%byte) with | | end.
        -- simpl Sigma.witness at 1 in |- *.
          quod idem est.
        -- simpl Sigma.witness at 1 in |- *.
          quod idem est.
  - symm in |- *.
    simpl Sigma.witness at 1 in |- *.
    symm in |- *.
    simpl Sigma.witness at 2 in |- *.
    simpl Sigma.witness at 1 in |- *.
    quod idem est.
Qed.

(* descent.agreement.members *)
Lemma members
  : forall (c0 : Utf8) (l0 : List Utf8),
      (forall (s : List Utf8), (forsome (q : List Utf8), l0 = q ++ s) ->
        (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.left s)) (f : Nat),
          Sigma.witness (Accessible.recursion descent (Coproduct.left s) a)
          = read_value_with_fuel (fuel_for f s) s)
        /\ (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.left s)))
              (f : Nat),
              Sigma.witness (Accessible.recursion descent (Coproduct.right (Coproduct.left s)) a)
              = read_elements_with_fuel (Nat.Successor (fuel_for f s)) s)
        /\ (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.right s)))
              (f : Nat),
              Sigma.witness (Accessible.recursion descent (Coproduct.right (Coproduct.right s)) a)
              = read_members_with_fuel (Nat.Successor (fuel_for f s)) s)) ->
      forall
        (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.right (c0 :: l0))))
        (f : Nat),
        Sigma.witness
          (Accessible.recursion descent (Coproduct.right (Coproduct.right (c0 :: l0))) a)
        = read_members_with_fuel (Nat.Successor (fuel_for f (c0 :: l0))) (c0 :: l0).
Proof.
  intros c0 l0 IH a f.
  leibniz
    (Accessible.recursion.unfolding descent (Coproduct.right (Coproduct.right (&c0 :: &l0))) &a)
    in |- *.
  leibniz (reading.members.unfolding (fuel_for &f (&c0 :: &l0)) (&c0 :: &l0)) in |- *.
  simpl descent at 1 in |- *.
  simpl descend_members in |- *.
  let w := reading.string.consumption (skip_whitespace (&c0 :: &l0)) in |- *.
  let proof w := &w.
  extro &w.
  match (read_string (skip_whitespace (&c0 :: &l0))) with | q | g end.
  - match &q with | n r end.
    intro w.
    let w' := reading.whitespace.consumption &r in |- *.
    let proof w' := &w'.
    extro &w'.
    match (skip_whitespace &r) with | | c r' end.
    + intro w'.
      simpl Sigma.witness at 1 in |- *.
      quod idem est.
    + intro w'.
      let hr
        := List.concatenation.suffix.transitivity (&c0 :: &l0) (skip_whitespace (&c0 :: &l0)) &r
            (reading.whitespace.consumption (&c0 :: &l0))
            (&w &n &r (Identity.reflexivity (Result.Ok (&n, &r)%prod)))
        in |- *.
      let hc := List.concatenation.suffix.transitivity (&c0 :: &l0) &r (&c :: &r') &hr &w' in |- *.
      match (is_byte &c 0x3a%byte) with | | end.
      * match (List.concatenation.suffix.descent &c0 &l0 &c &r' &hc) with
        | introduction q0 e0
        end.
        match (&IH &r' (Exists.introduction &q0 &e0)) with | V _ end.
        lemma fuel
          : fuel_for &f (&c0 :: &l0)
            = fuel_for (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &r'.
        {
          leibniz (fuel.unfolding &f &c0 &l0), &e0 in |- *.
          leibniz (fuel.concatenation &f &q0 &r') in |- *.
          leibniz <- (fuel.successor (fuel_for &f &q0) &r') in |- *.
          leibniz <- (fuel.successor (Nat.Successor (fuel_for &f &q0)) &r') in |- *.
          quod idem est.
        }
        leibniz &fuel in |- *.
        leibniz
          <- (&V (Accessible.descend &a (measure.members.value (&c0 :: &l0) &c &r' &hc))
              (Nat.Successor (Nat.Successor (fuel_for &f &q0))))
          in |- *.
        match
          (Accessible.recursion descent (Coproduct.left &r')
            (Accessible.descend &a (measure.members.value (&c0 :: &l0) &c &r' &hc)))
        with
        | s e
        end.
        match &s with | s' | g end.
        -- match &s' with | v r'' end.
          symm in |- *.
          simpl Sigma.witness at 1 in |- *.
          symm in |- *.
          simpl Sigma.witness at 2 in |- *.
          let w2 := reading.whitespace.consumption &r'' in |- *.
          let proof w2 := &w2.
          extro &w2.
          match (skip_whitespace &r'') with | | d r''' end.
          ++ intro w2.
            simpl Sigma.witness at 1 in |- *.
            quod idem est.
          ++ intro w2.
            let below
              := List.concatenation.suffix.transitivity (&c0 :: &l0) (&c :: &r') &r' &hc
                  (Exists.introduction (&c :: []) (Identity.reflexivity (&c :: &r')))
              in |- *.
            let hv
              := List.concatenation.suffix.transitivity (&c0 :: &l0) &r' &r'' &below
                  (Sigma.evidence
                    (@Sigma.introduction _ (Suffix &r') (Result.Ok (&v, &r'')%prod) &e)
                    &v &r'' (Identity.reflexivity (Result.Ok (&v, &r'')%prod)))
              in |- *.
            let hd
              := List.concatenation.suffix.transitivity (&c0 :: &l0) &r'' (&d :: &r''') &hv &w2
              in |- *.
            match (is_byte &d 0x2c%byte) with | | end.
            ** match (List.concatenation.suffix.descent &c0 &l0 &d &r''' &hd) with
              | introduction q1 e1
              end.
              match (&IH &r''' (Exists.introduction &q1 &e1)) with | _ EM end.
              match &EM with | _ M end.
              let proof hp
                := List.concatenation.suffix.transitivity &r' &r'' (&d :: &r''')
                    (&e &v &r'' (Identity.reflexivity _)) &w2.
              match &hp with | introduction p3 e3 end.
              lemma fuel'
                : fuel_for (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &r'
                  = Nat.Successor
                      (fuel_for
                        (Nat.Successor
                          (fuel_for (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &p3))
                        &r''').
              {
                leibniz &e3 in |- *.
                leibniz
                  (fuel.concatenation (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &p3
                    (&d :: &r'''))
                  in |- *.
                leibniz
                  (fuel.unfolding
                    (fuel_for (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &p3) &d &r''')
                  in |- *.
                leibniz
                  <- (fuel.successor
                      (fuel_for (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &p3) &r''')
                  in |- *.
                quod idem est.
              }
              simpl Sigma.witness at 1 in |- *.
              leibniz &fuel' in |- *.
              leibniz
                (&M (Accessible.descend &a (measure.members.members (&c0 :: &l0) &d &r''' &hd))
                  (Nat.Successor
                    (fuel_for (Nat.Successor (Nat.Successor (fuel_for &f &q0))) &p3)))
                in |- *.
              quod idem est.
            ** match (is_byte &d 0x7d%byte) with | | end.
              --- simpl Sigma.witness at 1 in |- *.
                quod idem est.
              --- simpl Sigma.witness at 1 in |- *.
                quod idem est.
        -- symm in |- *.
          simpl Sigma.witness at 1 in |- *.
          symm in |- *.
          simpl Sigma.witness at 2 in |- *.
          simpl Sigma.witness at 1 in |- *.
          quod idem est.
      * simpl Sigma.witness at 1 in |- *.
        quod idem est.
  - intro w.
    simpl Sigma.witness at 1 in |- *.
    quod idem est.
Qed.

End agreement. (* descent.agreement *)

(* descent.agreement *)
Lemma agreement
  : forall (l : List Utf8) (s : List Utf8), (forsome (q : List Utf8), l = q ++ s) ->
      (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.left s)) (f : Nat),
        Sigma.witness (Accessible.recursion descent (Coproduct.left s) a)
        = read_value_with_fuel (fuel_for f s) s)
      /\ (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.left s)))
            (f : Nat),
            Sigma.witness (Accessible.recursion descent (Coproduct.right (Coproduct.left s)) a)
            = read_elements_with_fuel (Nat.Successor (fuel_for f s)) s)
      /\ (forall (a : Accessible (Induced (<)%n0 measure) (Coproduct.right (Coproduct.right s)))
            (f : Nat),
            Sigma.witness (Accessible.recursion descent (Coproduct.right (Coproduct.right s)) a)
            = read_members_with_fuel (Nat.Successor (fuel_for f s)) s).
Proof.
  intro l.
  match &l with | | c0 l0 by IH end per List.induction.
  - intros s h.
    match &h with | introduction q e end.
    match &q with | | x q' end.
    + simpl in &e.
      leibniz <- &e in |- *.
      divide et impera.
      * intros a f.
        leibniz (Accessible.recursion.unfolding descent (Coproduct.left []) &a) in |- *.
        match &f with | | f' end; simpl in |- *; quod idem est.
      * divide et impera.
        -- intros a f.
          leibniz
            (Accessible.recursion.unfolding descent (Coproduct.right (Coproduct.left [])) &a)
            in |- *.
          simpl descent at 1 in |- *.
          simpl descend_elements in |- *.
          leibniz
            (Accessible.recursion.unfolding descent (Coproduct.left [])
              (Accessible.descend &a (measure.elements.value [])))
            in |- *.
          match &f with | | f' end; simpl in |- *; quod idem est.
        -- intros a f.
          leibniz
            (Accessible.recursion.unfolding descent (Coproduct.right (Coproduct.right [])) &a)
            in |- *.
          simpl in |- *.
          quod idem est.
    + simpl in &e.
      ex &e quodlibet.
  - intros s h.
    match &h with | introduction q e end.
    match &q with | | x q' end.
    + simpl in &e.
      leibniz <- &e in |- *.
      divide et impera.
      * ipso (descent.agreement.value &c0 &l0 &IH).
      * divide et impera.
        -- ipso (descent.agreement.elements &c0 &l0 &IH).
        -- ipso (descent.agreement.members &c0 &l0 &IH).
    + simpl in &e.
      match (List.cons.injectivity &e) with | _ e' end.
      ipso (&IH &s (Exists.introduction &q' &e')).
Qed.

End descent. (* descent *)

Module conversion. (* conversion *)

Module utf8_string. (* conversion.utf8_string *)

Module fast. (* conversion.utf8_string.fast *)

(* conversion.utf8_string.fast.section *)
Theorem section : forall (v : Json), convert.from.utf8_string.fast (convert.into.utf8_string v) = Result.Ok v.
Proof.
  intro v.
  lemma unfolded
    : convert.from.utf8_string.fast (convert.into.utf8_string &v)
      = match
          read_value_with_fuel (fuel_for Nat.One (Utf8.String.convert.into.list (convert.into.utf8_string &v)))
            (Utf8.String.convert.into.list (convert.into.utf8_string &v))
        with
        | Result.Error (Product.introduction e r) =>
            Result.Error
              (e,
                Nat0.saturating_sub (List.length (Utf8.String.convert.into.list (convert.into.utf8_string &v)))
                  (List.length r))%prod
        | Result.Ok (Product.introduction w r) =>
            match skip_whitespace r with
            | []      => Result.Ok w
            | c :: r' =>
                Result.Error
                  (Error.TrailingInput,
                    Nat0.saturating_sub (List.length (Utf8.String.convert.into.list (convert.into.utf8_string &v)))
                      (List.length (c :: r')))%prod
            end
        end.
  { ipso (Identity.reflexivity _). }
  leibniz &unfolded in |- *.
  leibniz <- (List.concatenation.right.identity (Utf8.String.convert.into.list (convert.into.utf8_string &v))) in |- *.
  leibniz
    (reading.value.inversion &v Nat.One [] (Identity.reflexivity _) (Identity.reflexivity _)
      (Identity.reflexivity _))
    in |- *.
  ipso (Identity.reflexivity _).
Qed.

(* The fuel [convert.from.utf8_string.fast] reads on is always enough: no text is
 * refused for want of it.
 *)
(* conversion.utf8_string.fast.inexhaustibility *)
Theorem inexhaustibility
  : forall (s : Utf8.String) (n : Nat0),
      ~ (convert.from.utf8_string.fast s = Result.Error (Error.OutOfFuel, n)%prod).
Proof.
  intros s n e.
  lemma unfolded
    : convert.from.utf8_string.fast &s
      = match
          read_value_with_fuel (fuel_for Nat.One (Utf8.String.convert.into.list &s)) (Utf8.String.convert.into.list &s)
        with
        | Result.Error (Product.introduction e r) =>
            Result.Error
              (e, Nat0.saturating_sub (List.length (Utf8.String.convert.into.list &s)) (List.length r))%prod
        | Result.Ok (Product.introduction w r) =>
            match skip_whitespace r with
            | []      => Result.Ok w
            | c :: r' =>
                Result.Error
                  (Error.TrailingInput,
                    Nat0.saturating_sub (List.length (Utf8.String.convert.into.list &s))
                      (List.length (c :: r')))%prod
            end
        end.
  { ipso (Identity.reflexivity _). }
  leibniz &unfolded in &e.
  match
    (reading.value.inexhaustibility (Utf8.String.convert.into.list &s) (Utf8.String.convert.into.list &s)
      (Exists.introduction [] (Identity.reflexivity _)))
  with
  | V _
  end.
  match (read_value_with_fuel (fuel_for Nat.One (Utf8.String.convert.into.list &s)) (Utf8.String.convert.into.list &s))
  with | q | g end |- E.
  - match &q with | w r end.
    match (skip_whitespace &r) with | | c r' end.
    + ex &e quodlibet.
    + ex (refusal.reason &e) quodlibet.
  - match &g with | a r end.
    leibniz (refusal.reason &e) in &E.
    ipso (&V Nat.One &r &E).
Qed.

End fast. (* conversion.utf8_string.fast *)

(* The descent and the fuel read every text alike. *)
(* conversion.utf8_string.agreement *)
Theorem agreement : forall (s : Utf8.String), convert.from.utf8_string s = convert.from.utf8_string.fast s.
Proof.
  intro s.
  match
    (descent.agreement (Utf8.String.convert.into.list &s) (Utf8.String.convert.into.list &s)
      (Exists.introduction [] (Identity.reflexivity _)))
  with
  | V _
  end.
  lemma value
    : read_value (Utf8.String.convert.into.list &s)
      = read_value_with_fuel (fuel_for Nat.One (Utf8.String.convert.into.list &s)) (Utf8.String.convert.into.list &s).
  {
    ipso
      (&V
        (@WF.accessibility _ _
          (WF.induced (<)%n0 measure Nat0_less_than_well_founded)
          (Coproduct.left (Utf8.String.convert.into.list &s)))
        Nat.One).
  }
  simpl convert.from.utf8_string, convert.from.utf8_string.fast in |- *.
  leibniz &value in |- *.
  quod idem est.
Qed.

(* conversion.utf8_string.section *)
Theorem section : forall (v : Json), convert.from.utf8_string (convert.into.utf8_string v) = Result.Ok v.
Proof.
  intro v.
  ipso
    (trans (conversion.utf8_string.agreement (convert.into.utf8_string &v)),
      (conversion.utf8_string.fast.section &v)).
Qed.

(* The descent runs on no fuel, so no text is refused for want of it. *)
(* conversion.utf8_string.inexhaustibility *)
Theorem inexhaustibility
  : forall (s : Utf8.String) (n : Nat0),
      ~ (convert.from.utf8_string s = Result.Error (Error.OutOfFuel, n)%prod).
Proof.
  intros s n e.
  leibniz (conversion.utf8_string.agreement &s) in &e.
  ipso (conversion.utf8_string.fast.inexhaustibility &s &n &e).
Qed.

End utf8_string. (* conversion.utf8_string *)

End conversion. (* conversion *)

Instance Json_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End Json. (* Json *)

Abbreviation Json := Json.T.

Existing Instance Json.Json_comparable.
