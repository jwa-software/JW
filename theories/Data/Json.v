(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: MIT
 *)

From JW Require Import Core.All.
From JW Require Import Data.Base.Bool.
From JW Require Import Data.Collection.List.
From JW Require Import Data.Comparable.
From JW Require Import Data.Discernible.
From JW Require Import Data.Machine.Bit.
From JW Require Import Data.Machine.Byte.
From JW Require Import Data.Machine.UInt32.
From JW Require Import Data.Number.Binary.Bin.
From JW Require Import Data.Number.Binary.Bin0.
From JW Require Import Data.Number.Binary.SignedBin.
From JW Require Import Data.Number.Nat.
From JW Require Import Data.Number.Numeral.
From JW Require Import Data.Option.
From JW Require Import Data.Product.
From JW Require Import Data.Text.Utf8.
From JW Require Import Data.Text.Utf8Str.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Tactics.Witness.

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
  | String  : Utf8Str -> T
  | Array   : List T -> T
  | Object  : List (Utf8Str * T) -> T.

Abbreviation Json := T.

Local Open Scope jw_list_scope.

(* The eliminator that [match ... per] takes, written out. An array's step
 * takes [P] of every element and an object's step [P] of every member's
 * value, each as one [List.All] stated right after the list.
 *)
Definition induction
  : forall (P : Json -> Prop) .
      P Json.Null ->
      (forall (b : Bool) . P (Json.Boolean b)) ->
      (forall (mantissa : SignedBin) (exponent : SignedBin) .
        P (Json.Number mantissa exponent)) ->
      (forall (s : Utf8Str) . P (Json.String s)) ->
      (forall (l : List Json) . List.All P l -> P (Json.Array l)) ->
      (forall (l : List (Utf8Str * Json)) .
        List.All (fun (p : Utf8Str * Json) . P (Product.second p)) l -> P (Json.Object l)) ->
      (forall (j : Json) . P j)
  := fun (P : Json -> Prop) (null : P Json.Null)
      (boolean : forall (b : Bool) . P (Json.Boolean b))
      (number : forall (mantissa : SignedBin) (exponent : SignedBin) .
        P (Json.Number mantissa exponent))
      (string : forall (s : Utf8Str) . P (Json.String s))
      (array : forall (l : List Json) . List.All P l -> P (Json.Array l))
      (object : forall (l : List (Utf8Str * Json)) .
        List.All (fun (p : Utf8Str * Json) . P (Product.second p)) l -> P (Json.Object l)) .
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
              ((fix all (l : List (Utf8Str * Json))
                  : List.All (fun (p : Utf8Str * Json) . P (Product.second p)) l :=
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
  | Json.Number mantissa exponent => Some (mantissa, exponent)%product
  | _                             => None
  end.

(* [Json -> Option Utf8Str] *)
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

(* [Json -> Option (List (Utf8Str * Json))] *)
Definition object := fun (j : Json) .
  match j with
  | Json.Object l => Some l
  | _             => None
  end.

(* The same term, not the same value: a number in two forms differs from
 * itself, and so does an object from the same members in another order.
 *)
(* [Json -> Json -> Bool] *)
Fixpoint test (j : Json) (k : Json) : Bool :=
  match j, k with
  | Json.Null,         Json.Null         => true
  | Json.Boolean b1,   Json.Boolean b2   => Bool.test b1 b2
  | Json.Number m1 x1, Json.Number m2 x2 => (SignedBin.eq m1 m2 && SignedBin.eq x1 x2)%bool
  | Json.String s1,    Json.String s2    => Utf8Str.eq s1 s2
  | Json.Array l1,     Json.Array l2     => List.test test l1 l2
  | Json.Object l1,    Json.Object l2    =>
      List.test (Product.test (Utf8Str.eq, test)%product) l1 l2
  | _,                 _                 => false
  end.

(* [Json -> Json -> Bool] *)
Abbreviation equivalent := Discernible.equivalent.

(* [Json -> Json -> Bool] *)
Abbreviation discern := Discernible.discern.

(* A character is matched by its byte, so the bits are written as such. *)
Local Open Scope jw_bit_scope.

(* [c] as RFC 8259 asks a character of a string to be written: the quotation
 * mark, the reverse solidus and the control characters U+0000 to U+001F
 * escaped, the five that have a short form by it and the others as [\u00xx],
 * and every other character as it is.
 *)
(* [Utf8 -> Utf8Str] *)
Definition escape := fun (c : Utf8) .
  match c with
  | Utf8.OneByte (Byte.introduction 0 0 1 0 0 0 1 0) _ => "\"""%u8
  | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) _ => "\\"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 0 0 0) _ => "\b"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 0 0 1) _ => "\t"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 0 1 0) _ => "\n"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 1 0 0) _ => "\f"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 1 0 1) _ => "\r"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 0 0 0) _ => "\u0000"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 0 0 1) _ => "\u0001"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 0 1 0) _ => "\u0002"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 0 1 1) _ => "\u0003"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 1 0 0) _ => "\u0004"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 1 0 1) _ => "\u0005"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 1 1 0) _ => "\u0006"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 0 1 1 1) _ => "\u0007"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 0 1 1) _ => "\u000b"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 1 1 0) _ => "\u000e"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 1 1 1) _ => "\u000f"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 0 0 0) _ => "\u0010"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 0 0 1) _ => "\u0011"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 0 1 0) _ => "\u0012"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 0 1 1) _ => "\u0013"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 1 0 0) _ => "\u0014"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 1 0 1) _ => "\u0015"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 1 1 0) _ => "\u0016"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 0 1 1 1) _ => "\u0017"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 0 0 0) _ => "\u0018"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 0 0 1) _ => "\u0019"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 0 1 0) _ => "\u001a"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 0 1 1) _ => "\u001b"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 1 0 0) _ => "\u001c"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 1 0 1) _ => "\u001d"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 1 1 0) _ => "\u001e"%u8
  | Utf8.OneByte (Byte.introduction 0 0 0 1 1 1 1 1) _ => "\u001f"%u8
  | _ => Utf8Str.from_list (c :: [])%list
  end.

(* [s] between quotation marks, each character as [escape] writes it. *)
(* [Utf8Str -> Utf8Str] *)
Definition quote := fun (s : Utf8Str) .
  ("""" ++
   List.fold_right (fun (c : Utf8) (rest : Utf8Str) . escape c ++ rest) Utf8Str.empty
     (Utf8Str.to_list s)
   ++ """")%u8.

(* The JSON text of [j], with no whitespace: an array's elements and an
 * object's members in their order, a number as its mantissa followed, when
 * the exponent is not zero, by [e] and the exponent.
 *)
(* [Json -> Utf8Str] *)
Fixpoint to_utf8_str (j : Json) : Utf8Str :=
  let signed := fun (n : SignedBin) .
    match n with
    | SignedBin.Negative p => ("-" ++ Utf8Str.from_decimal (Bin.to_decimal p))%u8
    | SignedBin.Zero       => "0"%u8
    | SignedBin.Positive p => Utf8Str.from_decimal (Bin.to_decimal p)
    end in
  match j with
  | Json.Null           => "null"%u8
  | Json.Boolean b      =>
      match b with
      | true  => "true"%u8
      | false => "false"%u8
      end
  | Json.Number m x     =>
      match x with
      | SignedBin.Zero => signed m
      | _              => (signed m ++ "e" ++ signed x)%u8
      end
  | Json.String s       => quote s
  | Json.Array []       => "[]"%u8
  | Json.Array (a :: l) =>
      ("[" ++ to_utf8_str a ++
       (fix others (l : List Json) : Utf8Str :=
          match l with
          | []      => "]"%u8
          | b :: l' => ("," ++ to_utf8_str b ++ others l')%u8
          end) l)%u8
  | Json.Object []       => "{}"%u8
  | Json.Object (p :: l) =>
      ("{" ++
       match p with
       | Product.introduction n v => (quote n ++ ":" ++ to_utf8_str v)%u8
       end ++
       (fix others (l : List (Utf8Str * Json)) : Utf8Str :=
          match l with
          | []      => "}"%u8
          | q :: l' =>
              ("," ++
               match q with
               | Product.introduction n v => (quote n ++ ":" ++ to_utf8_str v)%u8
               end ++
               others l')%u8
          end) l)%u8
  end.

(* The parser reads a list of characters and hands back what follows the part
 * it read. The characters it looks for are matched by their bytes.
 *)

(* [l] without the spaces, tabs, line feeds and carriage returns at its
 * front, the whitespace RFC 8259 allows between the parts of a text.
 *)
(* [List Utf8 -> List Utf8] *)
Fixpoint skip_whitespace (l : List Utf8) : List Utf8 :=
  match l with
  | Utf8.OneByte (Byte.introduction 0 0 1 0 0 0 0 0) _ :: l' => skip_whitespace l'
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 0 0 1) _ :: l' => skip_whitespace l'
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 0 1 0) _ :: l' => skip_whitespace l'
  | Utf8.OneByte (Byte.introduction 0 0 0 0 1 1 0 1) _ :: l' => skip_whitespace l'
  | _ => l
  end.

(* The digits at the front of [l], as many as there are, and what follows
 * them.
 *)
(* [List Utf8 -> Numeral.Decimal.Digits * List Utf8] *)
Fixpoint read_digits (l : List Utf8) : Numeral.Decimal.Digits * List Utf8 :=
  let prepend := fun (digit : Numeral.Decimal.Digits -> Numeral.Decimal.Digits) (l' : List Utf8) .
    Product.map_first digit (read_digits l') in
  match l with
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 0 0) _ :: l' =>
      prepend Numeral.Decimal.Digits.Zero l'
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 0 1) _ :: l' =>
      prepend Numeral.Decimal.Digits.One l'
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 1 0) _ :: l' =>
      prepend Numeral.Decimal.Digits.Two l'
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 1 1) _ :: l' =>
      prepend Numeral.Decimal.Digits.Three l'
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 0 0) _ :: l' =>
      prepend Numeral.Decimal.Digits.Four l'
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 0 1) _ :: l' =>
      prepend Numeral.Decimal.Digits.Five l'
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 1 0) _ :: l' =>
      prepend Numeral.Decimal.Digits.Six l'
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 1 1 1) _ :: l' =>
      prepend Numeral.Decimal.Digits.Seven l'
  | Utf8.OneByte (Byte.introduction 0 0 1 1 1 0 0 0) _ :: l' =>
      prepend Numeral.Decimal.Digits.Eight l'
  | Utf8.OneByte (Byte.introduction 0 0 1 1 1 0 0 1) _ :: l' =>
      prepend Numeral.Decimal.Digits.Nine l'
  | _ => (Numeral.Decimal.Digits.End, l)%product
  end.

(* The integer part of a number at the front of [l]: [0] alone, or digits
 * opening with one from 1.
 *)
(* [List Utf8 -> Option (Numeral.Decimal.Digits * List Utf8)] *)
Definition read_integer := fun (l : List Utf8) .
  match l with
  | Utf8.OneByte (Byte.introduction 0 0 1 1 0 0 0 0) _ :: l' =>
      Some (Numeral.Decimal.Digits.Zero Numeral.Decimal.Digits.End, l')%product
  | _ =>
      match read_digits l with
      | Product.introduction Numeral.Decimal.Digits.End _ => None
      | r                                                => Some r
      end
  end.

(* The digits after a [.] at the front of [l], or [None] when there is no
 * [.]; a [.] with no digit after it is refused.
 *)
(* [List Utf8 -> Option (Option Numeral.Decimal.Digits * List Utf8)] *)
Definition read_fraction := fun (l : List Utf8) .
  match l with
  | Utf8.OneByte (Byte.introduction 0 0 1 0 1 1 1 0) _ :: l' =>
      match read_digits l' with
      | Product.introduction Numeral.Decimal.Digits.End _ => None
      | Product.introduction f l''                     => Some (Some f, l'')%product
      end
  | _ => Some (None, l)%product
  end.

(* The exponent after an [e] or [E] at the front of [l], a sign or nothing
 * and digits, or 0 when there is no [e] or [E].
 *)
(* [List Utf8 -> Option (SignedBin * List Utf8)] *)
Definition read_exponent := fun (l : List Utf8) .
  let signed := fun (l' : List Utf8) .
    let sign := match l' with
      | Utf8.OneByte (Byte.introduction 0 0 1 0 1 1 0 1) _ :: l'' => (true, l'')%product
      | Utf8.OneByte (Byte.introduction 0 0 1 0 1 0 1 1) _ :: l'' => (false, l'')%product
      | _                                                         => (false, l')%product
      end in
    match read_digits (Product.second sign) with
    | Product.introduction Numeral.Decimal.Digits.End _ => None
    | Product.introduction x l'' =>
        Some
          (match Product.first sign with
            | true  => SignedBin.negate (SignedBin.from_b0 (Bin0.from_decimal 0%b0 x))
            | false => SignedBin.from_b0 (Bin0.from_decimal 0%b0 x)
            end,
            l'')%product
    end in
  match l with
  | Utf8.OneByte (Byte.introduction 0 1 1 0 0 1 0 1) _ :: l' => signed l'
  | Utf8.OneByte (Byte.introduction 0 1 0 0 0 1 0 1) _ :: l' => signed l'
  | _ => Some (SignedBin.Zero, l)%product
  end.

(* A number with no sign at the front of [l]: an integer part, a fraction and
 * an exponent. The magnitude is every digit read, and the exponent is the one
 * written less the digits after the point, so [1.50] is [150] and [-2].
 *)
(* [List Utf8 -> Option ((Bin0 * SignedBin) * List Utf8)] *)
Definition read_unsigned := fun (l : List Utf8) .
  let count := fix count (d : Numeral.Decimal.Digits) : Bin0 :=
    match d with
    | Numeral.Decimal.Digits.End      => 0%b0
    | Numeral.Decimal.Digits.Zero d'  => (count d' + 1)%b0
    | Numeral.Decimal.Digits.One d'   => (count d' + 1)%b0
    | Numeral.Decimal.Digits.Two d'   => (count d' + 1)%b0
    | Numeral.Decimal.Digits.Three d' => (count d' + 1)%b0
    | Numeral.Decimal.Digits.Four d'  => (count d' + 1)%b0
    | Numeral.Decimal.Digits.Five d'  => (count d' + 1)%b0
    | Numeral.Decimal.Digits.Six d'   => (count d' + 1)%b0
    | Numeral.Decimal.Digits.Seven d' => (count d' + 1)%b0
    | Numeral.Decimal.Digits.Eight d' => (count d' + 1)%b0
    | Numeral.Decimal.Digits.Nine d'  => (count d' + 1)%b0
    end in
  match read_integer l with
  | None => None
  | Some (Product.introduction i l1) =>
      match read_fraction l1 with
      | None => None
      | Some (Product.introduction f l2) =>
          match read_exponent l2 with
          | None => None
          | Some (Product.introduction x l3) =>
              match f with
              | None => Some ((Bin0.from_decimal 0%b0 i, x), l3)%product
              | Some f' =>
                  Some
                    ((Bin0.from_decimal (Bin0.from_decimal 0%b0 i) f',
                        (x - SignedBin.from_b0 (count f'))%b_signed),
                      l3)%product
              end
          end
      end
  end.

(* A number at the front of [l], as RFC 8259 writes one: a [-] or nothing,
 * then [read_unsigned].
 *)
(* [List Utf8 -> Option ((SignedBin * SignedBin) * List Utf8)] *)
Definition read_number := fun (l : List Utf8) .
  match l with
  | Utf8.OneByte (Byte.introduction 0 0 1 0 1 1 0 1) _ :: l' =>
      Option.map
        (Product.map_first
          (Product.map_first (fun (n : Bin0) . SignedBin.negate (SignedBin.from_b0 n))))
        (read_unsigned l')
  | _ => Option.map (Product.map_first (Product.map_first SignedBin.from_b0)) (read_unsigned l)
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

(* The characters of a string up to its closing quotation mark, and what
 * follows that mark: the escapes of RFC 8259 are read back, a [\u] escape of
 * U+D800 to U+DBFF only with a second one of U+DC00 to U+DFFF, the two
 * standing for one character past U+FFFF, and a control character written as
 * it is, or a lone surrogate, is refused.
 *)
(* [List Utf8 -> Option (List Utf8 * List Utf8)] *)
Fixpoint read_characters (l : List Utf8) : Option (List Utf8 * List Utf8) :=
  let prepend := fun (c : Utf8) (l' : List Utf8) .
    Option.map (Product.map_first (fun (s : List Utf8) . c :: s)) (read_characters l') in
  let unit := fun (u : Bin0) (l' : List Utf8) .
    match Utf8.from_code (UInt32.from_b0 u) with
    | Some c => prepend c l'
    | None   => None
    end in
  match l with
  | [] => None
  | Utf8.OneByte (Byte.introduction 0 0 1 0 0 0 1 0) _ :: l' => Some ([], l')%product
  | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) _
      :: Utf8.OneByte (Byte.introduction 0 0 1 0 0 0 1 0) _ :: l' =>
      prepend (Utf8.OneByte (Byte.introduction 0 0 1 0 0 0 1 0) I) l'
  | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) _
      :: Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) _ :: l' =>
      prepend (Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) I) l'
  | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) _
      :: Utf8.OneByte (Byte.introduction 0 0 1 0 1 1 1 1) _ :: l' =>
      prepend (Utf8.OneByte (Byte.introduction 0 0 1 0 1 1 1 1) I) l'
  | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) _
      :: Utf8.OneByte (Byte.introduction 0 1 1 0 0 0 1 0) _ :: l' =>
      prepend (Utf8.OneByte (Byte.introduction 0 0 0 0 1 0 0 0) I) l'
  | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) _
      :: Utf8.OneByte (Byte.introduction 0 1 1 0 0 1 1 0) _ :: l' =>
      prepend (Utf8.OneByte (Byte.introduction 0 0 0 0 1 1 0 0) I) l'
  | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) _
      :: Utf8.OneByte (Byte.introduction 0 1 1 0 1 1 1 0) _ :: l' =>
      prepend (Utf8.OneByte (Byte.introduction 0 0 0 0 1 0 1 0) I) l'
  | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) _
      :: Utf8.OneByte (Byte.introduction 0 1 1 1 0 0 1 0) _ :: l' =>
      prepend (Utf8.OneByte (Byte.introduction 0 0 0 0 1 1 0 1) I) l'
  | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) _
      :: Utf8.OneByte (Byte.introduction 0 1 1 1 0 1 0 0) _ :: l' =>
      prepend (Utf8.OneByte (Byte.introduction 0 0 0 0 1 0 0 1) I) l'
  | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) _
      :: Utf8.OneByte (Byte.introduction 0 1 1 1 0 1 0 1) _ :: h3 :: h2 :: h1 :: h0 :: l' =>
      match code_unit h3 h2 h1 h0 with
      | None => None
      | Some high =>
          match (Bin0.le 1101100000000000%b0 high && Bin0.le high 1101101111111111%b0)%bool with
          | false => unit high l'
          | true  =>
              match l' with
              | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) _
                  :: Utf8.OneByte (Byte.introduction 0 1 1 1 0 1 0 1) _
                  :: k3 :: k2 :: k1 :: k0 :: l'' =>
                  match code_unit k3 k2 k1 k0 with
                  | None => None
                  | Some low =>
                      match
                        (Bin0.le 1101110000000000%b0 low && Bin0.le low 1101111111111111%b0)%bool
                      with
                      | false => None
                      | true  =>
                          unit
                            (10000000000000000
                              + Bin0.saturating_sub high 1101100000000000 * 10000000000
                              + Bin0.saturating_sub low 1101110000000000)%b0
                            l''
                      end
                  end
              | _ => None
              end
          end
      end
  | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 0) _ :: _ => None
  | Utf8.OneByte (Byte.introduction 0 0 0 _ _ _ _ _) _ :: _ => None
  | _ =>
      match l with
      | []      => None
      | c :: l' => prepend c l'
      end
  end.

(* A string at the front of [l]: its opening quotation mark, then
 * [read_characters].
 *)
(* [List Utf8 -> Option (Utf8Str * List Utf8)] *)
Definition read_string := fun (l : List Utf8) .
  match l with
  | Utf8.OneByte (Byte.introduction 0 0 1 0 0 0 1 0) _ :: l' =>
      Option.map (Product.map_first Utf8Str.from_list) (read_characters l')
  | _ => None
  end.

(* A value at the front of [l] after its whitespace, and what follows the
 * value. Each call takes one [Nat.Successor] off [fuel] and refuses at
 * [Nat.One]. An empty array or object is read here; the elements and members
 * of the others are read by the two readers below, on the same fuel.
 *)
(* [Nat -> List Utf8 -> Option (Json * List Utf8)] *)
Fixpoint read_value_with_fuel (fuel : Nat) (l : List Utf8) : Option (Json * List Utf8) :=
  match fuel with
  | Nat.One             => None
  | Nat.Successor fuel' =>
      let l' := skip_whitespace l in
      match l' with
      | Utf8.OneByte (Byte.introduction 0 1 1 0 1 1 1 0) _
          :: Utf8.OneByte (Byte.introduction 0 1 1 1 0 1 0 1) _
          :: Utf8.OneByte (Byte.introduction 0 1 1 0 1 1 0 0) _
          :: Utf8.OneByte (Byte.introduction 0 1 1 0 1 1 0 0) _ :: r =>
          Some (Json.Null, r)%product
      | Utf8.OneByte (Byte.introduction 0 1 1 1 0 1 0 0) _
          :: Utf8.OneByte (Byte.introduction 0 1 1 1 0 0 1 0) _
          :: Utf8.OneByte (Byte.introduction 0 1 1 1 0 1 0 1) _
          :: Utf8.OneByte (Byte.introduction 0 1 1 0 0 1 0 1) _ :: r =>
          Some (Json.Boolean true, r)%product
      | Utf8.OneByte (Byte.introduction 0 1 1 0 0 1 1 0) _
          :: Utf8.OneByte (Byte.introduction 0 1 1 0 0 0 0 1) _
          :: Utf8.OneByte (Byte.introduction 0 1 1 0 1 1 0 0) _
          :: Utf8.OneByte (Byte.introduction 0 1 1 1 0 0 1 1) _
          :: Utf8.OneByte (Byte.introduction 0 1 1 0 0 1 0 1) _ :: r =>
          Some (Json.Boolean false, r)%product
      | Utf8.OneByte (Byte.introduction 0 0 1 0 0 0 1 0) _ :: _ =>
          Option.map (Product.map_first Json.String) (read_string l')
      | Utf8.OneByte (Byte.introduction 0 1 0 1 1 0 1 1) _ :: r =>
          match skip_whitespace r with
          | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 1) _ :: r' =>
              Some (Json.Array [], r')%product
          | _ => Option.map (Product.map_first Json.Array) (read_elements_with_fuel fuel' r)
          end
      | Utf8.OneByte (Byte.introduction 0 1 1 1 1 0 1 1) _ :: r =>
          match skip_whitespace r with
          | Utf8.OneByte (Byte.introduction 0 1 1 1 1 1 0 1) _ :: r' =>
              Some (Json.Object [], r')%product
          | _ => Option.map (Product.map_first Json.Object) (read_members_with_fuel fuel' r)
          end
      | _ =>
          match read_number l' with
          | None                                                      => None
          | Some (Product.introduction (Product.introduction m x) r) =>
              Some (Json.Number m x, r)%product
          end
      end
  end

(* The elements of an array after its opening bracket, each followed by a
 * comma or by the closing bracket, and what follows that bracket.
 *)
(* [Nat -> List Utf8 -> Option (List Json * List Utf8)] *)
with read_elements_with_fuel (fuel : Nat) (l : List Utf8) : Option (List Json * List Utf8) :=
  match fuel with
  | Nat.One             => None
  | Nat.Successor fuel' =>
      match read_value_with_fuel fuel' l with
      | None                             => None
      | Some (Product.introduction v r) =>
          match skip_whitespace r with
          | Utf8.OneByte (Byte.introduction 0 0 1 0 1 1 0 0) _ :: r' =>
              Option.map (Product.map_first (fun (vs : List Json) . v :: vs))
                (read_elements_with_fuel fuel' r')
          | Utf8.OneByte (Byte.introduction 0 1 0 1 1 1 0 1) _ :: r' =>
              Some (v :: [], r')%product
          | _ => None
          end
      end
  end

(* The members of an object after its opening brace, each a name, a colon and
 * a value followed by a comma or by the closing brace, and what follows that
 * brace.
 *)
(* [Nat -> List Utf8 -> Option (List (Utf8Str * Json) * List Utf8)] *)
with read_members_with_fuel (fuel : Nat) (l : List Utf8)
  : Option (List (Utf8Str * Json) * List Utf8) :=
  match fuel with
  | Nat.One             => None
  | Nat.Successor fuel' =>
      match read_string (skip_whitespace l) with
      | None                             => None
      | Some (Product.introduction n r) =>
          match skip_whitespace r with
          | Utf8.OneByte (Byte.introduction 0 0 1 1 1 0 1 0) _ :: r' =>
              match read_value_with_fuel fuel' r' with
              | None                               => None
              | Some (Product.introduction v r'') =>
                  match skip_whitespace r'' with
                  | Utf8.OneByte (Byte.introduction 0 0 1 0 1 1 0 0) _ :: r''' =>
                      Option.map
                        (Product.map_first
                          (fun (ms : List (Utf8Str * Json)) . (n, v)%product :: ms))
                        (read_members_with_fuel fuel' r''')
                  | Utf8.OneByte (Byte.introduction 0 1 1 1 1 1 0 1) _ :: r''' =>
                      Some ((n, v)%product :: [], r''')%product
                  | _ => None
                  end
              end
          | _ => None
          end
      end
  end.

(* The value of the text [s] as RFC 8259 reads one: whitespace, a value and
 * whitespace, on a fuel of two for each character of [s] and one more.
 *)
(* [Utf8Str -> Option Json] *)
Definition from_utf8_str := fun (s : Utf8Str) .
  let l := Utf8Str.to_list s in
  let fuel :=
    List.fold_right (fun (_ : Utf8) (n : Nat) . Nat.Successor (Nat.Successor n)) Nat.One l in
  match read_value_with_fuel fuel l with
  | None                             => None
  | Some (Product.introduction v r) =>
      match skip_whitespace r with
      | []     => Some v
      | _ :: _ => None
      end
  end.

Module classification. (* classification *)

Module null. (* classification.null *)

(* classification.null.specification *)
Theorem specification
  : forall (j : Json) . is_null j = true <-> j = Json.Null.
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
  : forall (j : Json) . is_boolean j = true <-> forsome (b : Bool) . j = Json.Boolean b.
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
  : forall (j : Json) .
      is_number j = true
      <-> forsome (mantissa : SignedBin) (exponent : SignedBin) .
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
  : forall (j : Json) . is_string j = true <-> forsome (s : Utf8Str) . j = Json.String s.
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
  : forall (j : Json) . is_array j = true <-> forsome (l : List Json) . j = Json.Array l.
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
  : forall (j : Json) .
      is_object j = true <-> forsome (l : List (Utf8Str * Json)) . j = Json.Object l.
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
  : forall {b1 : Bool} {b2 : Bool} . Json.Boolean b1 = Json.Boolean b2 -> b1 = b2.
Proof.
  intros b1 b2 e.
  congru boolean, e |- e'.
  simpl in e'.
  ipso (Option.some.injectivity e').
Qed.

(* boolean.specification *)
Theorem specification
  : forall (j : Json) (b : Bool) . boolean j = Some b <-> j = Json.Boolean b.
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
      {mantissa2 : SignedBin} {exponent2 : SignedBin} .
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
  : forall (j : Json) (mantissa : SignedBin) (exponent : SignedBin) .
      number j = Some (mantissa, exponent)%product <-> j = Json.Number mantissa exponent.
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
  : forall {s1 : Utf8Str} {s2 : Utf8Str} . Json.String s1 = Json.String s2 -> s1 = s2.
Proof.
  intros s1 s2 e.
  congru string, e |- e'.
  simpl in e'.
  ipso (Option.some.injectivity e').
Qed.

(* string.specification *)
Theorem specification
  : forall (j : Json) (s : Utf8Str) . string j = Some s <-> j = Json.String s.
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
  : forall {l1 : List Json} {l2 : List Json} . Json.Array l1 = Json.Array l2 -> l1 = l2.
Proof.
  intros l1 l2 e.
  congru array, e |- e'.
  simpl in e'.
  ipso (Option.some.injectivity e').
Qed.

(* array.specification *)
Theorem specification
  : forall (j : Json) (l : List Json) . array j = Some l <-> j = Json.Array l.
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
  : forall {l1 : List (Utf8Str * Json)} {l2 : List (Utf8Str * Json)} .
      Json.Object l1 = Json.Object l2 -> l1 = l2.
Proof.
  intros l1 l2 e.
  congru object, e |- e'.
  simpl in e'.
  ipso (Option.some.injectivity e').
Qed.

(* object.specification *)
Theorem specification
  : forall (j : Json) (l : List (Utf8Str * Json)) . object j = Some l <-> j = Json.Object l.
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

Module test. (* test *)

(* test.reflection *)
Theorem reflection
  : forall (j : Json) (k : Json) . test j k = true <-> j = k.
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
    + let proof rb := Bool.test.reflection &b &b'.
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
    + let proof rm : SignedBin.eq &mantissa &mantissa' = true <-> &mantissa = &mantissa'
        := Comparable.comparison.equality.reflection &mantissa &mantissa'.
      let proof rx : SignedBin.eq &exponent &exponent' = true <-> &exponent = &exponent'
        := Comparable.comparison.equality.reflection &exponent &exponent'.
      match (SignedBin.eq &mantissa &mantissa') with | | end.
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
    + let proof rs : Utf8Str.eq &s &s' = true <-> &s = &s'
        := Comparable.comparison.equality.reflection &s &s'.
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
    + let proof r := List.test.local.reflection test &l &all &l'.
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
            (fun (p : Utf8Str * Json) .
              forall (q : Utf8Str * Json) .
                Product.test (Utf8Str.eq, test)%product p q = true <-> p = q)
            &l.
      {
        ipso
          (List.quantification.all.monotonicity
            (fun (p : Utf8Str * Json)
                (h : forall (k : Json) .
                       test (Product.second p) k = true <-> Product.second p = k) .
              Product.test.local.reflection (Utf8Str.eq, test)%product p
                (fun (n : Utf8Str) .
                  Comparable.comparison.equality.reflection (Product.first p) n)
                h)
            &all).
      }
      let proof r
        := List.test.local.reflection (Product.test (Utf8Str.eq, test)%product) &l &members &l'.
      divide et impera.
      * intro e.
        leibniz (modus aequans &r, &e) in |- *.
        quod idem est.
      * intro e.
        ipso (modus aequans &r, (object.injectivity &e)).
Qed.

End test. (* test *)

Module reading. (* reading *)

Module digits. (* reading.digits *)

(* [read_digits] reads back the digits [Utf8Str.from_decimal] writes, when
 * no digit follows them.
 *)
(* reading.digits.inversion *)
Theorem inversion
  : forall (d : Numeral.Decimal.Digits) (l : List Utf8) .
      read_digits l = (Numeral.Decimal.Digits.End, l)%product ->
      read_digits (Utf8Str.to_list (Utf8Str.from_decimal d) ++ l) = (d, l)%product.
Proof.
  intros d l h.
  match &d with
  | | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
    | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  end per Numeral.Decimal.Digits.induction.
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

End digits. (* reading.digits *)

Module integer. (* reading.integer *)

(* [read_integer] reads back the digits of a [Bin], when no digit follows
 * them: they open with a digit from 1, so they are not taken for a [0].
 *)
(* reading.integer.inversion *)
Theorem inversion
  : forall (p : Bin) (l : List Utf8) .
      read_digits l = (Numeral.Decimal.Digits.End, l)%product ->
      read_integer (Utf8Str.to_list (Utf8Str.from_decimal (Bin.to_decimal p)) ++ l)
      = Some (Bin.to_decimal p, l)%product.
Proof.
  intros p l h.
  let proof positive := Bin.decimal.leading.positivity &p.
  let proof digits := reading.digits.inversion (Bin.to_decimal &p) &l &h.
  simpl read_integer in |- *.
  leibniz &digits in |- *.
  match (Bin.to_decimal &p) with | | d | d | d | d | d | d | d | d | d | d end.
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

End integer. (* reading.integer *)

Module number. (* reading.number *)

(* reading.number.unsigned *)
Lemma unsigned
  : forall (p : Bin) (r : List Utf8) (x : SignedBin) (l : List Utf8) .
      read_digits r = (Numeral.Decimal.Digits.End, r)%product ->
      read_fraction r = Some (None, r)%product ->
      read_exponent r = Some (x, l)%product ->
      read_unsigned (Utf8Str.to_list (Utf8Str.from_decimal (Bin.to_decimal p)) ++ r)
      = Some ((Bin0.Positive p, x), l)%product.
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
  : forall (p : Bin) (r : List Utf8) .
      read_number (Utf8Str.to_list (Utf8Str.from_decimal (Bin.to_decimal p)) ++ r)
      = Option.map (Product.map_first (Product.map_first SignedBin.from_b0))
          (read_unsigned (Utf8Str.to_list (Utf8Str.from_decimal (Bin.to_decimal p)) ++ r)).
Proof.
  intros p r.
  let proof positive := Bin.decimal.leading.positivity &p.
  match (Bin.to_decimal &p) with | | d | d | d | d | d | d | d | d | d | d end.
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
  : forall (q : Bin) (l : List Utf8) .
      read_digits l = (Numeral.Decimal.Digits.End, l)%product ->
      read_exponent
        (Utf8Str.to_list ("e" ++ Utf8Str.from_decimal (Bin.to_decimal q))%u8 ++ l)
      = Some (SignedBin.Positive q, l)%product.
Proof.
  intros q l hd.
  let proof digits := reading.digits.inversion (Bin.to_decimal &q) &l &hd.
  let proof value := Bin0.decimal.section (Bin0.Positive &q).
  simpl in &value.
  let proof positive := Bin.decimal.leading.positivity &q.
  lemma unfolded
    : read_exponent
        (Utf8Str.to_list ("e" ++ Utf8Str.from_decimal (Bin.to_decimal &q))%u8 ++ &l)
      = match read_digits (Utf8Str.to_list (Utf8Str.from_decimal (Bin.to_decimal &q)) ++ &l) with
        | Product.introduction Numeral.Decimal.Digits.End _ => None
        | Product.introduction y l' =>
            Some (SignedBin.from_b0 (Bin0.from_decimal 0%b0 y), l')%product
        end.
  {
    match (Bin.to_decimal &q) with | | d | d | d | d | d | d | d | d | d | d end.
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
  match (Bin.to_decimal &q) with | | d | d | d | d | d | d | d | d | d | d end.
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
  : forall (q : Bin) (l : List Utf8) .
      read_digits l = (Numeral.Decimal.Digits.End, l)%product ->
      read_exponent
        (Utf8Str.to_list ("e" ++ ("-" ++ Utf8Str.from_decimal (Bin.to_decimal q)))%u8 ++ l)
      = Some (SignedBin.Negative q, l)%product.
Proof.
  intros q l hd.
  let proof digits := reading.digits.inversion (Bin.to_decimal &q) &l &hd.
  let proof value := Bin0.decimal.section (Bin0.Positive &q).
  simpl in &value.
  let proof positive := Bin.decimal.leading.positivity &q.
  lemma unfolded
    : read_exponent
        (Utf8Str.to_list ("e" ++ ("-" ++ Utf8Str.from_decimal (Bin.to_decimal &q)))%u8 ++ &l)
      = match read_digits (Utf8Str.to_list (Utf8Str.from_decimal (Bin.to_decimal &q)) ++ &l) with
        | Product.introduction Numeral.Decimal.Digits.End _ => None
        | Product.introduction y l' =>
            Some (SignedBin.negate (SignedBin.from_b0 (Bin0.from_decimal 0%b0 y)), l')%product
        end.
  {
    ipso (Identity.reflexivity _).
  }
  leibniz &unfolded, &digits in |- *.
  match (Bin.to_decimal &q) with | | d | d | d | d | d | d | d | d | d | d end.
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

End exponent. (* reading.number.exponent *)

(* A [0] is read as the magnitude 0. *)
(* reading.number.zero *)
Lemma zero
  : forall (r : List Utf8) (x : SignedBin) (l : List Utf8) .
      read_fraction r = Some (None, r)%product ->
      read_exponent r = Some (x, l)%product ->
      read_unsigned (Utf8Str.to_list "0"%u8 ++ r) = Some ((0%b0, x), l)%product.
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
  : forall (p : Bin) (r : List Utf8) (x : SignedBin) (l : List Utf8) .
      read_digits r = (Numeral.Decimal.Digits.End, r)%product ->
      read_fraction r = Some (None, r)%product ->
      read_exponent r = Some (x, l)%product ->
      read_number (Utf8Str.to_list ("-" ++ Utf8Str.from_decimal (Bin.to_decimal p))%u8 ++ r)
      = Some ((SignedBin.Negative p, x), l)%product.
Proof.
  intros p r x l hd hf he.
  lemma signed
    : read_number (Utf8Str.to_list ("-" ++ Utf8Str.from_decimal (Bin.to_decimal &p))%u8 ++ &r)
      = Option.map
          (Product.map_first
            (Product.map_first (fun (n : Bin0) . SignedBin.negate (SignedBin.from_b0 n))))
          (read_unsigned (Utf8Str.to_list (Utf8Str.from_decimal (Bin.to_decimal &p)) ++ &r)).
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
  : forall (p : Bin) (r : List Utf8) (x : SignedBin) (l : List Utf8) .
      read_digits r = (Numeral.Decimal.Digits.End, r)%product ->
      read_fraction r = Some (None, r)%product ->
      read_exponent r = Some (x, l)%product ->
      read_number (Utf8Str.to_list (Utf8Str.from_decimal (Bin.to_decimal p)) ++ r)
      = Some ((SignedBin.Positive p, x), l)%product.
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
  : forall (r : List Utf8) (x : SignedBin) (l : List Utf8) .
      read_fraction r = Some (None, r)%product ->
      read_exponent r = Some (x, l)%product ->
      read_number (Utf8Str.to_list "0"%u8 ++ r) = Some ((SignedBin.Zero, x), l)%product.
Proof.
  intros r x l hf he.
  lemma signed
    : read_number (Utf8Str.to_list "0"%u8 ++ &r)
      = Option.map (Product.map_first (Product.map_first SignedBin.from_b0))
          (read_unsigned (Utf8Str.to_list "0"%u8 ++ &r)).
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
  : forall (s : Utf8Str) (t : Utf8Str) (l : List Utf8) .
      Utf8Str.to_list (s ++ t)%u8 ++ l = Utf8Str.to_list s ++ (Utf8Str.to_list t ++ l).
Proof.
  intros s t l.
  ipso (List.concatenation.associativity (Utf8Str.to_list &s) (Utf8Str.to_list &t) &l).
Qed.

(* reading.number.inversion *)
Theorem inversion
  : forall (m : SignedBin) (x : SignedBin) (l : List Utf8) .
      read_digits l = (Numeral.Decimal.Digits.End, l)%product ->
      read_fraction l = Some (None, l)%product ->
      read_exponent l = Some (SignedBin.Zero, l)%product ->
      read_number (Utf8Str.to_list (to_utf8_str (Json.Number m x)) ++ l)
      = Some ((m, x), l)%product.
Proof.
  intros m x l hd hf he.
  match &x with | q | | q end.
  - let proof hdq
      : read_digits
          (Utf8Str.to_list ("e" ++ ("-" ++ Utf8Str.from_decimal (Bin.to_decimal &q)))%u8 ++ &l)
        = (Numeral.Decimal.Digits.End,
            Utf8Str.to_list ("e" ++ ("-" ++ Utf8Str.from_decimal (Bin.to_decimal &q)))%u8
              ++ &l)%product
      := Identity.reflexivity _.
    let proof hfq
      : read_fraction
          (Utf8Str.to_list ("e" ++ ("-" ++ Utf8Str.from_decimal (Bin.to_decimal &q)))%u8 ++ &l)
        = Some
            (None,
              Utf8Str.to_list ("e" ++ ("-" ++ Utf8Str.from_decimal (Bin.to_decimal &q)))%u8
                ++ &l)%product
      := Identity.reflexivity _.
    let proof heq := reading.number.exponent.negative &q &l &hd.
    match &m with | p | | p end.
    + lemma text
        : Utf8Str.to_list
            (to_utf8_str (Json.Number (SignedBin.Negative &p) (SignedBin.Negative &q)))
            ++ &l
          = Utf8Str.to_list ("-" ++ Utf8Str.from_decimal (Bin.to_decimal &p))%u8
            ++ (Utf8Str.to_list ("e" ++ ("-" ++ Utf8Str.from_decimal (Bin.to_decimal &q)))%u8
                ++ &l).
      {
        ipso
          (reading.number.composition
            ("-" ++ Utf8Str.from_decimal (Bin.to_decimal &p))%u8
            ("e" ++ ("-" ++ Utf8Str.from_decimal (Bin.to_decimal &q)))%u8
            &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.mantissa.negative &p _ (SignedBin.Negative &q) &l &hdq &hfq &heq).
    + lemma text
        : Utf8Str.to_list (to_utf8_str (Json.Number SignedBin.Zero (SignedBin.Negative &q))) ++ &l
          = Utf8Str.to_list "0"%u8
            ++ (Utf8Str.to_list ("e" ++ ("-" ++ Utf8Str.from_decimal (Bin.to_decimal &q)))%u8
                ++ &l).
      {
        ipso
          (reading.number.composition
            "0"%u8 ("e" ++ ("-" ++ Utf8Str.from_decimal (Bin.to_decimal &q)))%u8 &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.mantissa.zero _ (SignedBin.Negative &q) &l &hfq &heq).
    + lemma text
        : Utf8Str.to_list
            (to_utf8_str (Json.Number (SignedBin.Positive &p) (SignedBin.Negative &q)))
            ++ &l
          = Utf8Str.to_list (Utf8Str.from_decimal (Bin.to_decimal &p))
            ++ (Utf8Str.to_list ("e" ++ ("-" ++ Utf8Str.from_decimal (Bin.to_decimal &q)))%u8
                ++ &l).
      {
        ipso
          (reading.number.composition
            (Utf8Str.from_decimal (Bin.to_decimal &p))
            ("e" ++ ("-" ++ Utf8Str.from_decimal (Bin.to_decimal &q)))%u8
            &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.mantissa.positive &p _ (SignedBin.Negative &q) &l &hdq &hfq &heq).
  - match &m with | p | | p end.
    + lemma text
        : Utf8Str.to_list (to_utf8_str (Json.Number (SignedBin.Negative &p) SignedBin.Zero)) ++ &l
          = Utf8Str.to_list ("-" ++ Utf8Str.from_decimal (Bin.to_decimal &p))%u8 ++ &l.
      {
        ipso (Identity.reflexivity _).
      }
      leibniz &text in |- *.
      ipso (reading.number.mantissa.negative &p &l SignedBin.Zero &l &hd &hf &he).
    + lemma text
        : Utf8Str.to_list (to_utf8_str (Json.Number SignedBin.Zero SignedBin.Zero)) ++ &l
          = Utf8Str.to_list "0"%u8 ++ &l.
      {
        ipso (Identity.reflexivity _).
      }
      leibniz &text in |- *.
      ipso (reading.number.mantissa.zero &l SignedBin.Zero &l &hf &he).
    + lemma text
        : Utf8Str.to_list (to_utf8_str (Json.Number (SignedBin.Positive &p) SignedBin.Zero)) ++ &l
          = Utf8Str.to_list (Utf8Str.from_decimal (Bin.to_decimal &p)) ++ &l.
      {
        ipso (Identity.reflexivity _).
      }
      leibniz &text in |- *.
      ipso (reading.number.mantissa.positive &p &l SignedBin.Zero &l &hd &hf &he).
  - let proof hdq
      : read_digits
          (Utf8Str.to_list ("e" ++ Utf8Str.from_decimal (Bin.to_decimal &q))%u8 ++ &l)
        = (Numeral.Decimal.Digits.End,
            Utf8Str.to_list ("e" ++ Utf8Str.from_decimal (Bin.to_decimal &q))%u8 ++ &l)%product
      := Identity.reflexivity _.
    let proof hfq
      : read_fraction
          (Utf8Str.to_list ("e" ++ Utf8Str.from_decimal (Bin.to_decimal &q))%u8 ++ &l)
        = Some
            (None,
              Utf8Str.to_list ("e" ++ Utf8Str.from_decimal (Bin.to_decimal &q))%u8 ++ &l)%product
      := Identity.reflexivity _.
    let proof heq := reading.number.exponent.positive &q &l &hd.
    match &m with | p | | p end.
    + lemma text
        : Utf8Str.to_list
            (to_utf8_str (Json.Number (SignedBin.Negative &p) (SignedBin.Positive &q)))
            ++ &l
          = Utf8Str.to_list ("-" ++ Utf8Str.from_decimal (Bin.to_decimal &p))%u8
            ++ (Utf8Str.to_list ("e" ++ Utf8Str.from_decimal (Bin.to_decimal &q))%u8 ++ &l).
      {
        ipso
          (reading.number.composition
            ("-" ++ Utf8Str.from_decimal (Bin.to_decimal &p))%u8
            ("e" ++ Utf8Str.from_decimal (Bin.to_decimal &q))%u8
            &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.mantissa.negative &p _ (SignedBin.Positive &q) &l &hdq &hfq &heq).
    + lemma text
        : Utf8Str.to_list (to_utf8_str (Json.Number SignedBin.Zero (SignedBin.Positive &q))) ++ &l
          = Utf8Str.to_list "0"%u8
            ++ (Utf8Str.to_list ("e" ++ Utf8Str.from_decimal (Bin.to_decimal &q))%u8 ++ &l).
      {
        ipso
          (reading.number.composition
            "0"%u8 ("e" ++ Utf8Str.from_decimal (Bin.to_decimal &q))%u8 &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.mantissa.zero _ (SignedBin.Positive &q) &l &hfq &heq).
    + lemma text
        : Utf8Str.to_list
            (to_utf8_str (Json.Number (SignedBin.Positive &p) (SignedBin.Positive &q)))
            ++ &l
          = Utf8Str.to_list (Utf8Str.from_decimal (Bin.to_decimal &p))
            ++ (Utf8Str.to_list ("e" ++ Utf8Str.from_decimal (Bin.to_decimal &q))%u8 ++ &l).
      {
        ipso
          (reading.number.composition
            (Utf8Str.from_decimal (Bin.to_decimal &p))
            ("e" ++ Utf8Str.from_decimal (Bin.to_decimal &q))%u8
            &l).
      }
      leibniz &text in |- *.
      ipso (reading.number.mantissa.positive &p _ (SignedBin.Positive &q) &l &hdq &hfq &heq).
Qed.

End number. (* reading.number *)

Module character. (* reading.character *)

(* [read_characters] reads back one character as [escape] writes it. A
 * character of one byte is split into its 128 values, every one of which
 * both sides compute; a longer one is written as it is.
 *)
(* reading.character.inversion *)
Theorem inversion
  : forall (c : Utf8) (l : List Utf8) .
      read_characters (Utf8Str.to_list (escape c) ++ l)
      = Option.map (Product.map_first (fun (s : List Utf8) . c :: s)) (read_characters l).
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
  : forall (cs : List Utf8) (l : List Utf8) .
      read_characters
        (Utf8Str.to_list
          (List.fold_right (fun (c : Utf8) (rest : Utf8Str) . (escape c ++ rest)%u8)
            Utf8Str.empty cs)
          ++ (Utf8Str.to_list """"%u8 ++ l))
      = Some (cs, l)%product.
Proof.
  intros cs l.
  match &cs with | | c cs' by IH end per List.induction.
  - ipso (Identity.reflexivity _).
  - lemma step
      : read_characters
          (Utf8Str.to_list
            (List.fold_right (fun (c : Utf8) (rest : Utf8Str) . (escape c ++ rest)%u8)
              Utf8Str.empty (&c :: &cs'))
            ++ (Utf8Str.to_list """"%u8 ++ &l))
        = read_characters
            (Utf8Str.to_list (escape &c)
              ++ (Utf8Str.to_list
                    (List.fold_right (fun (c : Utf8) (rest : Utf8Str) . (escape c ++ rest)%u8)
                      Utf8Str.empty &cs')
                  ++ (Utf8Str.to_list """"%u8 ++ &l))).
    {
      leibniz
        <- (reading.number.composition
              (escape &c)
              (List.fold_right (fun (c : Utf8) (rest : Utf8Str) . (escape c ++ rest)%u8)
                Utf8Str.empty &cs')
              (Utf8Str.to_list """"%u8 ++ &l))
        in |- *.
      ipso (Identity.reflexivity _).
    }
    leibniz
      &step,
      (reading.character.inversion
        &c
        (Utf8Str.to_list
          (List.fold_right (fun (c : Utf8) (rest : Utf8Str) . (escape c ++ rest)%u8)
            Utf8Str.empty &cs')
          ++ (Utf8Str.to_list """"%u8 ++ &l))),
      &IH
      in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End characters. (* reading.characters *)

Module string. (* reading.string *)

(* [read_string] reads back a string as [quote] writes it. *)
(* reading.string.inversion *)
Theorem inversion
  : forall (s : Utf8Str) (l : List Utf8) .
      read_string (Utf8Str.to_list (quote s) ++ l) = Some (s, l)%product.
Proof.
  intros s l.
  match &s with | cs end.
  lemma unfolded
    : read_string (Utf8Str.to_list (quote (Utf8Str.introduction &cs)) ++ &l)
      = Option.map (Product.map_first Utf8Str.from_list)
          (read_characters
            ((Utf8Str.to_list
                (List.fold_right (fun (c : Utf8) (rest : Utf8Str) . (escape c ++ rest)%u8)
                  Utf8Str.empty &cs)
                ++ Utf8Str.to_list """"%u8)
              ++ &l)).
  {
    ipso (Identity.reflexivity _).
  }
  leibniz
    &unfolded,
    (List.concatenation.associativity
      (Utf8Str.to_list
        (List.fold_right (fun (c : Utf8) (rest : Utf8Str) . (escape c ++ rest)%u8)
          Utf8Str.empty &cs))
      (Utf8Str.to_list """"%u8)
      &l),
    (reading.characters.inversion &cs &l)
    in |- *.
  ipso (Identity.reflexivity _).
Qed.

End string. (* reading.string *)

End reading. (* reading *)

Instance discernible
  : Discernible test :=
  {| Discernible.reflection := test.reflection |}.

End Json. (* Json *)

Abbreviation Json := Json.T.

Existing Instance Json.discernible.
