(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.Cancellative.
From JW Require Import Algebra.Commutative.
From JW Require Import Algebra.Group.
From JW Require Import Algebra.Idempotent.
From JW Require Import Algebra.Monoid.
From JW Require Import Algebra.Semi.Group.
From JW Require Import Algebra.Semi.Ring.
From JW Require Import Core.All.
From JW Require Import Relation.Accessible.
From JW Require Import Relation.Induced.
From JW Require Import Relation.Induction.
From JW Require Import Relation.WF.
From JW Require Import Tactic.Equation.
From JW Require Import Tactic.Modus.
From JW Require Import Tactic.Witness.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Base.Comparison.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Former.Product.
From JW Require Import Types.Literal.Literal.
From JW Require Import Types.Number.Nat.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Typeclass.Comparable.
From JW Require Import Types.Typeclass.Ordered.

Import Nat.Fast.Bits.

Local Unset Elimination Schemes.

Module Bin0. (* Bin0 *)

(* [Positive] wraps a [Nat.Fast], so addition, multiplication, powers, comparison
 * and subtraction here reduce to the [Nat.Fast] operation plus the [Zero] cases,
 * as [Nat0] does over [Nat].
 *)
Inductive T : Type :=
  | Zero     : T
  | Positive : Nat.Fast -> T.

Abbreviation Bin0 := T.

(* Short spellings for this module only. [+ p] is a prefix, apart from the
 * infix [+].
 *)
Local Notation "0" := Zero (only parsing).
Local Notation "+ p" := (Positive p)
  (at level 35, right associativity, only parsing).

(* [Bin0 -> Bin0 -> Bin0] *)
Definition add := fun (m : Bin0) (n : Bin0) .
  match m with
  | 0   => n
  | + p =>
      match n with
      | 0   => + p
      | + q => + (p + q)%nat_fast
      end
  end.

(* [Bin0 -> Bin0 -> Bin0] *)
Definition mul := fun (m : Bin0) (n : Bin0) .
  match m with
  | 0   => 0
  | + p =>
      match n with
      | 0   => 0
      | + q => + (p * q)%nat_fast
      end
  end.

Notation "m + n" := (add m n) (only parsing)
  : jw_bin0_scope.
Notation "m * n" := (mul m n) (only parsing)
  : jw_bin0_scope.

Local Open Scope jw_bin0_scope.

(* [Bin0 -> Bin0] *)
Definition inc := fun (n : Bin0) .
  match n with
  | 0   => + Nat.Fast.Unity
  | + p => + (Nat.Fast.increment p)
  end.

Notation "++ n" := (inc n) (only parsing)
  : jw_bin0_scope.

(* [n + 1] as a [Nat.Fast], which it always is. *)
(* [Bin0 -> Nat.Fast] *)
Definition successor := fun (n : Bin0) .
  match n with
  | 0   => Nat.Fast.Unity
  | + p => Nat.Fast.increment p
  end.

(* [Bin0 -> Bin0 -> Bin0] *)
Definition power := fun (m : Bin0) (n : Bin0) .
  match n with
  | 0   => + Nat.Fast.Unity
  | + q =>
      match m with
      | 0   => 0
      | + p => + (p ^ q)%nat_fast
      end
  end.

Notation "m ^ n" := (power m n) (only parsing)
  : jw_bin0_scope.

(* [Bin0 -> Bin0 -> Prop] *)
Definition LessThan := fun (m : Bin0) (n : Bin0) .
  forsome (k : Nat.Fast), m + (+ k) = n.

Notation "m < n" := (LessThan m n) (only parsing)
  : jw_bin0_scope.

(* [Bin0 -> Bin0 -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "m <= n" := (LessThanOrEqualTo m n) (only parsing)
  : jw_bin0_scope.

Notation "m > n" := (LessThan n m) (only parsing)
  : jw_bin0_scope.
Notation "m >= n" := (LessThanOrEqualTo n m) (only parsing)
  : jw_bin0_scope.

Notation "'(<)'" := LessThan (only parsing)
  : jw_bin0_scope.
Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : jw_bin0_scope.

(* [Bin0 -> Bin0 -> Comparison] *)
Definition compare := fun (m : Bin0) (n : Bin0) .
  match m with
  | 0 =>
      match n with
      | 0   => Comparison.Equal
      | + _ => Comparison.Less
      end
  | + p =>
      match n with
      | 0   => Comparison.Greater
      | + q => Nat.Fast.compare p q
      end
  end.

(* [Bin0 -> Bin0 -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [Bin0 -> Bin0 -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [Bin0 -> Bin0 -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [Bin0 -> Bin0 -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [Bin0 -> Bin0 -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [Bin0 -> Bin0 -> Bin0] *)
Abbreviation min := (Ordered.min compare).

(* [Bin0 -> Bin0 -> Bin0] *)
Abbreviation max := (Ordered.max compare).

(* [m - n], [None] when [n] is the greater, as [Nat0.sub] is. *)
(* [Bin0 -> Bin0 -> Option Bin0] *)
Definition sub := fun (m : Bin0) (n : Bin0) .
  match m with
  | 0 =>
      match n with
      | 0   => Some 0
      | + _ => None
      end
  | + p =>
      match n with
      | 0   => Some (+ p)
      | + q =>
          match Nat.Fast.difference p q with
          | Nat.Fast.Difference.Less      => None
          | Nat.Fast.Difference.Equal     => Some 0
          | Nat.Fast.Difference.Greater d => Some (+ d)
          end
      end
  end.

(* [m - n], and [0] where [sub] has nothing. *)
(* [Bin0 -> Bin0 -> Bin0] *)
Definition saturating_sub := fun (m : Bin0) (n : Bin0) .
  match sub m n with
  | Some k => k
  | None   => 0
  end.

(* [n] with [bit] written after its lowest bit: [2n], or [2n + 1] when [bit]
 * is [true].
 *)
(* [Bool -> Bin0 -> Bin0] *)
Definition append_bit := fun (bit : Bool) (n : Bin0) .
  match n with
  | 0 =>
      match bit with
      | true  => + Nat.Fast.Unity
      | false => 0
      end
  | + p =>
      match bit with
      | true  => + (p :: 1)%nat_fast
      | false => + (p :: 0)%nat_fast
      end
  end.

(* Every number is [0] or a number with a bit appended, so a law holds of
 * every number once it holds of [0] and survives the appending.
 *)
Definition induction
  : forall (P : Bin0 -> Prop),
      P 0 ->
      (forall (bit : Bool) (n : Bin0), P n -> P (append_bit bit n)) ->
      forall (n : Bin0), P n
  := fun (P : Bin0 -> Prop)
      (zero : P 0)
      (step : forall (bit : Bool) (n : Bin0), P n -> P (append_bit bit n))
      (n : Bin0) .
      match n with
      | 0   => zero
      | + p =>
          Nat.Fast.induction (fun (q : Nat.Fast) . P (+ q))
            (step true 0 zero)
            (fun (q : Nat.Fast) (h : P (+ q)) . step false (+ q) h)
            (fun (q : Nat.Fast) (h : P (+ q)) . step true (+ q) h)
            p
      end.

(* [n] with its lowest bit dropped. *)
(* [Bin0 -> Bin0] *)
Definition halve := fun (n : Bin0) .
  match n with
  | 0              => 0
  | + Nat.Fast.Unity  => 0
  | + (p :: 0)%nat_fast => + p
  | + (p :: 1)%nat_fast => + p
  end.

Local Open Scope jw_product_scope.

(* One step of long division: [bit] is written after the remainder, and the
 * divisor [d] is taken away from the result when it fits, the quotient
 * gaining a 1 in that case and a 0 otherwise.
 *)
(* [Bool -> Product Bin0 Bin0 -> Nat.Fast -> Product Bin0 Bin0] *)
Definition bring_down := fun (bit : Bool) (x : Product Bin0 Bin0) (d : Nat.Fast) .
  match x with
  | (quotient, remainder) =>
      match sub (append_bit bit remainder) (+ d) with
      | Some remainder' => (append_bit true quotient, remainder')
      | None            => (append_bit false quotient, append_bit bit remainder)
      end
  end.

(* Long division of [p] by [d], the bits of [p] brought down from the
 * leading one.
 *)
(* [Nat.Fast -> Nat.Fast -> Product Bin0 Bin0] *)
Fixpoint div_positive (p : Nat.Fast) (d : Nat.Fast) : Product Bin0 Bin0 :=
  match p with
  | Nat.Fast.Unity   => bring_down true (0, 0) d
  | (p' :: 0)%nat_fast => bring_down false (div_positive p' d) d
  | (p' :: 1)%nat_fast => bring_down true (div_positive p' d) d
  end.

(* The quotient and the remainder of [n] by [d]. The divisor is a [Nat.Fast], so
 * it is never zero.
 *)
(* [Bin0 -> Nat.Fast -> Product Bin0 Bin0] *)
Definition div := fun (n : Bin0) (d : Nat.Fast) .
  match n with
  | 0   => (0, 0)
  | + p => div_positive p d
  end.

(* [Bin0 -> Nat.Fast -> Bin0] *)
Definition divide := fun (n : Bin0) (d : Nat.Fast) . pi_1 (div n d).

(* [Bin0 -> Nat.Fast -> Bin0] *)
Definition modulo := fun (n : Bin0) (d : Nat.Fast) . pi_2 (div n d).

Notation "m /. n" := (divide m n) (only parsing)
  : jw_bin0_scope.
Notation "m %. n" := (modulo m n) (only parsing)
  : jw_bin0_scope.

Local Close Scope jw_product_scope.

(* [d] divides [n] when some multiple of [d] is [n]. *)
(* [Bin0 -> Bin0 -> Prop] *)
Definition Divides := fun (d : Bin0) (n : Bin0) .
  forsome (k : Bin0), d * k = n.

(* Euclid's algorithm on [a] and [b], two steps for each bit of [fuel] below
 * its leading one. Two steps at least halve [b], so while [b] is at most
 * [fuel] the steps never run out: at [Nat.Fast.Unity], [b] is [0] or [1], and [1]
 * divides [a].
 *)
(* [Nat.Fast -> Bin0 -> Bin0 -> Bin0] *)
Fixpoint gcd_with_fuel (fuel : Nat.Fast) (a : Bin0) (b : Bin0) : Bin0 :=
  match b with
  | 0   => a
  | + q =>
      match fuel with
      | Nat.Fast.Unity                 => + q
      | (f :: 0)%nat_fast | (f :: 1)%nat_fast =>
          match a %. q with
          | 0   => + q
          | + r => gcd_with_fuel f (+ r) ((+ q) %. r)
          end
      end
  end.

(* The greatest common divisor, [b] itself serving as the fuel. *)
(* [Bin0 -> Bin0 -> Bin0] *)
Definition gcd := fun (a : Bin0) (b : Bin0) .
  match b with
  | 0   => a
  | + q => gcd_with_fuel q a (+ q)
  end.

(* Bit by bit from the least significant end, a number reading as 0s past
 * its leading 1; the bits of the result may all be 0.
 *)
(* [Nat.Fast -> Nat.Fast -> Bin0] *)
Fixpoint and_positive (p : Nat.Fast) (q : Nat.Fast) : Bin0 :=
  match p, q with
  | Nat.Fast.Unity, Nat.Fast.Unity     => + Nat.Fast.Unity
  | Nat.Fast.Unity, (_ :: 0)%nat_fast    => 0
  | Nat.Fast.Unity, (_ :: 1)%nat_fast    => + Nat.Fast.Unity
  | (_ :: 0)%nat_fast, Nat.Fast.Unity    => 0
  | (p' :: 0)%nat_fast, (q' :: 0)%nat_fast => append_bit false (and_positive p' q')
  | (p' :: 0)%nat_fast, (q' :: 1)%nat_fast => append_bit false (and_positive p' q')
  | (_ :: 1)%nat_fast, Nat.Fast.Unity    => + Nat.Fast.Unity
  | (p' :: 1)%nat_fast, (q' :: 0)%nat_fast => append_bit false (and_positive p' q')
  | (p' :: 1)%nat_fast, (q' :: 1)%nat_fast => append_bit true (and_positive p' q')
  end.

(* [Bin0 -> Bin0 -> Bin0] *)
Definition and := fun (m : Bin0) (n : Bin0) .
  match m with
  | 0   => 0
  | + p =>
      match n with
      | 0   => 0
      | + q => and_positive p q
      end
  end.

Notation "m && n" := (and m n) (only parsing)
  : jw_bin0_scope.

(* As [and_positive], each bit the disjunction of the two. *)
(* [Nat.Fast -> Nat.Fast -> Bin0] *)
Fixpoint or_positive (p : Nat.Fast) (q : Nat.Fast) : Bin0 :=
  match p, q with
  | Nat.Fast.Unity, Nat.Fast.Unity     => + Nat.Fast.Unity
  | Nat.Fast.Unity, (q' :: 0)%nat_fast   => + (q' :: 1)%nat_fast
  | Nat.Fast.Unity, (q' :: 1)%nat_fast   => + (q' :: 1)%nat_fast
  | (p' :: 0)%nat_fast, Nat.Fast.Unity   => + (p' :: 1)%nat_fast
  | (p' :: 0)%nat_fast, (q' :: 0)%nat_fast => append_bit false (or_positive p' q')
  | (p' :: 0)%nat_fast, (q' :: 1)%nat_fast => append_bit true (or_positive p' q')
  | (p' :: 1)%nat_fast, Nat.Fast.Unity   => + (p' :: 1)%nat_fast
  | (p' :: 1)%nat_fast, (q' :: 0)%nat_fast => append_bit true (or_positive p' q')
  | (p' :: 1)%nat_fast, (q' :: 1)%nat_fast => append_bit true (or_positive p' q')
  end.

(* [Bin0 -> Bin0 -> Bin0] *)
Definition or := fun (m : Bin0) (n : Bin0) .
  match m with
  | 0   => n
  | + p =>
      match n with
      | 0   => + p
      | + q => or_positive p q
      end
  end.

Notation "m || n" := (or m n) (only parsing)
  : jw_bin0_scope.

(* As [and_positive], each bit the exclusive disjunction of the two. *)
(* [Nat.Fast -> Nat.Fast -> Bin0] *)
Fixpoint xor_positive (p : Nat.Fast) (q : Nat.Fast) : Bin0 :=
  match p, q with
  | Nat.Fast.Unity, Nat.Fast.Unity     => 0
  | Nat.Fast.Unity, (q' :: 0)%nat_fast   => + (q' :: 1)%nat_fast
  | Nat.Fast.Unity, (q' :: 1)%nat_fast   => + (q' :: 0)%nat_fast
  | (p' :: 0)%nat_fast, Nat.Fast.Unity   => + (p' :: 1)%nat_fast
  | (p' :: 0)%nat_fast, (q' :: 0)%nat_fast => append_bit false (xor_positive p' q')
  | (p' :: 0)%nat_fast, (q' :: 1)%nat_fast => append_bit true (xor_positive p' q')
  | (p' :: 1)%nat_fast, Nat.Fast.Unity   => + (p' :: 0)%nat_fast
  | (p' :: 1)%nat_fast, (q' :: 0)%nat_fast => append_bit true (xor_positive p' q')
  | (p' :: 1)%nat_fast, (q' :: 1)%nat_fast => append_bit false (xor_positive p' q')
  end.

(* [Bin0 -> Bin0 -> Bin0] *)
Definition xor := fun (m : Bin0) (n : Bin0) .
  match m with
  | 0   => n
  | + p =>
      match n with
      | 0   => + p
      | + q => xor_positive p q
      end
  end.

Notation "m ^^ n" := (xor m n) (only parsing)
  : jw_bin0_scope.

(* [Bin0 -> Nat -> Bin0] *)
Fixpoint shift_left_nat (n : Bin0) (k : Nat) : Bin0 :=
  match k with
  | Nat.One          => append_bit false n
  | Nat.Successor k' => append_bit false (shift_left_nat n k')
  end.

(* [n] with [k] 0s appended, [n * 2 ^ k]. *)
(* [Bin0 -> Nat0 -> Bin0] *)
Definition shift_left := fun (n : Bin0) (k : Nat0) .
  match k with
  | Nat0.Zero        => n
  | Nat0.Positive k' => shift_left_nat n k'
  end.

(* [Bin0 -> Nat -> Bin0] *)
Fixpoint shift_right_nat (n : Bin0) (k : Nat) : Bin0 :=
  match k with
  | Nat.One          => halve n
  | Nat.Successor k' => shift_right_nat (halve n) k'
  end.

(* [n] with its [k] lowest bits dropped. *)
(* [Bin0 -> Nat0 -> Bin0] *)
Definition shift_right := fun (n : Bin0) (k : Nat0) .
  match k with
  | Nat0.Zero        => n
  | Nat0.Positive k' => shift_right_nat n k'
  end.

(* Bit [i] of [n], [true] for 1, counted from 0 at the lowest bit. *)
(* [Bin0 -> Nat0 -> Bool] *)
Definition test_bit := fun (n : Bin0) (i : Nat0) .
  match shift_right n i with
  | 0              => false
  | + Nat.Fast.Unity  => true
  | + (_ :: 0)%nat_fast => false
  | + (_ :: 1)%nat_fast => true
  end.

Module convert. (* convert *)

Module into. (* convert.into *)

(* [Bin0 -> Option Nat.Fast] *)
Definition b := fun (n : Bin0) .
  match n with
  | 0   => None
  | + p => Some p
  end.

(* [Bin0 -> Literal.Unsigned] *)
Definition numeral := fun (n : Bin0) .
  match n with
  | 0   => Literal.Unsigned.DEC (Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End)
  | + p => Nat.Fast.convert.into.numeral p
  end.

(* [n] in decimal digits, the most significant first. *)
(* [Bin0 -> Literal.DEC.Unsigned] *)
Definition dec := fun (n : Bin0) .
  match n with
  | 0   => Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.End
  | + p => Nat.Fast.convert.into.dec p
  end.

(* [Bin0 -> Literal.Unsigned] *)
Definition dec_numeral := fun (n : Bin0) .
  Literal.Unsigned.DEC (convert.into.dec n).

(* The conversions to and from [Nat0], used to state the laws: they
 * go through [Nat], which is unary, so they are for proofs, not for
 * computing.
 *)
(* [Bin0 -> Nat0] *)
Definition nat0 := fun (n : Bin0) .
  match n with
  | 0   => Nat0.Zero
  | + p => Nat0.Positive (Nat.Fast.convert.into.nat p)
  end.

End into. (* convert.into *)

Module from. (* convert.from *)

(* [acc] with the digits [d] appended, [None] once a digit is neither 0 nor
 * 1.
 *)
(* [Bin0 -> Literal.DEC.Unsigned -> Option Bin0] *)
Fixpoint digits (acc : Bin0) (d : Literal.DEC.Unsigned)
  : Option Bin0 :=
  match d with
  | Literal.DEC.Unsigned.End     => Some acc
  | Literal.DEC.Unsigned.Zero d' => digits (append_bit false acc) d'
  | Literal.DEC.Unsigned.One d'  => digits (append_bit true  acc) d'
  | _                              => None
  end.

(* The number a literal's digits spell in binary. *)
(* [Literal.Unsigned -> Option Bin0] *)
Definition numeral := fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC d     => convert.from.digits 0 d
  | Literal.Unsigned.HEX _ => None
  end.

(* [acc] with the decimal digits [d] appended, the most significant first,
 * each step [acc * 1010 + d] in binary digits:
 * [convert.from.dec 0 (One (Two (Three End)))] is [1111011], the
 * decimal 123.
 *)
(* [Bin0 -> Literal.DEC.Unsigned -> Bin0] *)
Fixpoint dec (acc : Bin0) (d : Literal.DEC.Unsigned) : Bin0 :=
  match d with
  | Literal.DEC.Unsigned.End      => acc
  | Literal.DEC.Unsigned.Zero d'  => dec (acc * (+ 1010%nat_fast)) d'
  | Literal.DEC.Unsigned.One d'   => dec (acc * (+ 1010%nat_fast) + (+ 1%nat_fast)) d'
  | Literal.DEC.Unsigned.Two d'   => dec (acc * (+ 1010%nat_fast) + (+ 10%nat_fast)) d'
  | Literal.DEC.Unsigned.Three d' => dec (acc * (+ 1010%nat_fast) + (+ 11%nat_fast)) d'
  | Literal.DEC.Unsigned.Four d'  =>
      dec (acc * (+ 1010%nat_fast) + (+ 100%nat_fast)) d'
  | Literal.DEC.Unsigned.Five d'  =>
      dec (acc * (+ 1010%nat_fast) + (+ 101%nat_fast)) d'
  | Literal.DEC.Unsigned.Six d'   =>
      dec (acc * (+ 1010%nat_fast) + (+ 110%nat_fast)) d'
  | Literal.DEC.Unsigned.Seven d' =>
      dec (acc * (+ 1010%nat_fast) + (+ 111%nat_fast)) d'
  | Literal.DEC.Unsigned.Eight d' =>
      dec (acc * (+ 1010%nat_fast) + (+ 1000%nat_fast)) d'
  | Literal.DEC.Unsigned.Nine d'  =>
      dec (acc * (+ 1010%nat_fast) + (+ 1001%nat_fast)) d'
  end.

(* [n] with the hexadecimal digits [h] appended, the most significant first,
 * each step [n * 10000 + h] in binary digits.
 *)
(* [Bin0 -> Literal.HEX.Unsigned -> Bin0] *)
Fixpoint hex (n : Bin0) (h : Literal.HEX.Unsigned) : Bin0 :=
  match h with
  | Literal.HEX.Unsigned.End         => n
  | Literal.HEX.Unsigned.Zero h'     =>
      hex (n * (+ 10000%nat_fast)) h'
  | Literal.HEX.Unsigned.One h'      =>
      hex (n * (+ 10000%nat_fast) + (+ 1%nat_fast)) h'
  | Literal.HEX.Unsigned.Two h'      =>
      hex (n * (+ 10000%nat_fast) + (+ 10%nat_fast)) h'
  | Literal.HEX.Unsigned.Three h'    =>
      hex (n * (+ 10000%nat_fast) + (+ 11%nat_fast)) h'
  | Literal.HEX.Unsigned.Four h'     =>
      hex (n * (+ 10000%nat_fast) + (+ 100%nat_fast)) h'
  | Literal.HEX.Unsigned.Five h'     =>
      hex (n * (+ 10000%nat_fast) + (+ 101%nat_fast)) h'
  | Literal.HEX.Unsigned.Six h'      =>
      hex (n * (+ 10000%nat_fast) + (+ 110%nat_fast)) h'
  | Literal.HEX.Unsigned.Seven h'    =>
      hex (n * (+ 10000%nat_fast) + (+ 111%nat_fast)) h'
  | Literal.HEX.Unsigned.Eight h'    =>
      hex (n * (+ 10000%nat_fast) + (+ 1000%nat_fast)) h'
  | Literal.HEX.Unsigned.Nine h'     =>
      hex (n * (+ 10000%nat_fast) + (+ 1001%nat_fast)) h'
  | Literal.HEX.Unsigned.Ten h'      =>
      hex (n * (+ 10000%nat_fast) + (+ 1010%nat_fast)) h'
  | Literal.HEX.Unsigned.Eleven h'   =>
      hex (n * (+ 10000%nat_fast) + (+ 1011%nat_fast)) h'
  | Literal.HEX.Unsigned.Twelve h'   =>
      hex (n * (+ 10000%nat_fast) + (+ 1100%nat_fast)) h'
  | Literal.HEX.Unsigned.Thirteen h' =>
      hex (n * (+ 10000%nat_fast) + (+ 1101%nat_fast)) h'
  | Literal.HEX.Unsigned.Fourteen h' =>
      hex (n * (+ 10000%nat_fast) + (+ 1110%nat_fast)) h'
  | Literal.HEX.Unsigned.Fifteen h'  =>
      hex (n * (+ 10000%nat_fast) + (+ 1111%nat_fast)) h'
  end.

(* The number a literal's digits spell in decimal. *)
(* [Literal.Unsigned -> Option Bin0] *)
Definition dec_numeral := fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC d     => Some (convert.from.dec 0 d)
  | Literal.Unsigned.HEX _ => None
  end.

(* [Nat0 -> Bin0] *)
Definition nat0 := fun (n : Nat0) .
  match n with
  | Nat0.Zero       => 0
  | Nat0.Positive p => + Nat.Fast.convert.from.nat p
  end.

End from. (* convert.from *)

End convert. (* convert *)

Module conversion. (* conversion *)

(* conversion.successor *)
Theorem successor
  : forall (n : Bin0),
      convert.into.nat0 (++ n) = Nat0.inc (convert.into.nat0 n).
Proof.
  intro n.
  match n with | | p end.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    leibniz (Nat.Fast.conversion.successor &p) in |- *.
    simpl Nat.inc in |- *.
    quod idem est.
Qed.

(* conversion.retraction *)
Theorem retraction
  : forall (n : Nat0), convert.into.nat0 (convert.from.nat0 n) = n.
Proof.
  intro n.
  match n with | | p end.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    leibniz (Nat.Fast.conversion.retraction &p) in |- *.
    quod idem est.
Qed.

(* conversion.section *)
Theorem section
  : forall (n : Bin0), convert.from.nat0 (convert.into.nat0 n) = n.
Proof.
  intro n.
  match n with | | p end.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    leibniz (Nat.Fast.conversion.section &p) in |- *.
    quod idem est.
Qed.

(* conversion.addition *)
Theorem addition
  : forall (m : Bin0) (n : Bin0),
      convert.into.nat0 (m + n)
      = (convert.into.nat0 m + convert.into.nat0 n)%n0.
Proof.
  intros m n.
  match m with | | p end; match n with | | q end.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    quod idem est.
  -
    let proof e := Nat.Fast.conversion.addition &p &q.
    simpl in |- *.
    leibniz &e in |- *.
    quod idem est.
Qed.

(* conversion.multiplication *)
Theorem multiplication
  : forall (m : Bin0) (n : Bin0),
      convert.into.nat0 (m * n)
      = (convert.into.nat0 m * convert.into.nat0 n)%n0.
Proof.
  intros m n.
  match m with | | p end; match n with | | q end.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    leibniz (Nat.Fast.conversion.multiplication &p &q) in |- *.
    quod idem est.
Qed.

(* conversion.exponentiation *)
Theorem exponentiation
  : forall (m : Bin0) (n : Bin0),
      convert.into.nat0 (m ^ n)
      = (convert.into.nat0 m ^ convert.into.nat0 n)%n0.
Proof.
  intros m n.
  match n with | | q end; match m with | | p end.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    leibniz (Nat.Fast.conversion.exponentiation &p &q) in |- *.
    quod idem est.
Qed.

(* conversion.comparison *)
Theorem comparison
  : forall (m : Bin0) (n : Bin0),
      compare m n = Nat0.compare (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  intros m n.
  match m with | | p end; match n with | | q end.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    ipso (Nat.Fast.conversion.comparison &p &q).
Qed.

(* conversion.subtraction *)
Theorem subtraction
  : forall (m : Bin0) (n : Bin0),
      Option.map convert.into.nat0 (sub m n)
      = Nat0.sub (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  intros m n.
  match m with | | p end; match n with | | q end.
  -
    simpl in |- *.
    lemma sum
      : (Nat0.Zero + Nat0.Zero)%n0 = Nat0.Zero.
    {
      simpl in |- *.
      quod idem est.
    }
    modus aequans
      (Nat0.subtraction.specification
        Nat0.Zero Nat0.Zero Nat0.Zero),
      &sum
    |- e.
    leibniz &e in |- *.
    quod idem est.
  -
    simpl in |- *.
    lemma below
      : (Nat0.Zero < Nat0.Positive (Nat.Fast.convert.into.nat &q))%n0.
    {
      simpl Nat0.LessThan in |- *.
      exists (Nat.Fast.convert.into.nat &q).
      simpl in |- *.
      quod idem est.
    }
    leibniz (Nat0.subtraction.truncation &below) in |- *.
    quod idem est.
  -
    simpl in |- *.
    lemma sum
      : (Nat0.Zero + Nat0.Positive (Nat.Fast.convert.into.nat &p))%n0
        = Nat0.Positive (Nat.Fast.convert.into.nat &p).
    {
      simpl in |- *.
      quod idem est.
    }
    modus aequans
      (Nat0.subtraction.specification
        (Nat0.Positive (Nat.Fast.convert.into.nat &p)) Nat0.Zero
        (Nat0.Positive (Nat.Fast.convert.into.nat &p))),
      &sum
    |- e.
    leibniz &e in |- *.
    quod idem est.
  -
    simpl in |- *.
    let proof h := Nat.Fast.conversion.difference &p &q.
    extro &h.
    match (Nat.Fast.difference &p &q) with | | | d end.
    +
      intro h.
      simpl in |- *.
      lemma below
        : (Nat0.Positive (Nat.Fast.convert.into.nat &p)
          < Nat0.Positive (Nat.Fast.convert.into.nat &q))%n0.
      {
        simpl Nat0.LessThan in |- *.
        simpl Nat.LessThan in &h.
        match &h with | k e end.
        exists &k.
        simpl in |- *.
        leibniz &e in |- *.
        quod idem est.
      }
      leibniz (Nat0.subtraction.truncation &below) in |- *.
      quod idem est.
    +
      intro h.
      simpl in |- *.
      lemma sum
        : (Nat0.Positive (Nat.Fast.convert.into.nat &q) + Nat0.Zero)%n0
          = Nat0.Positive (Nat.Fast.convert.into.nat &p).
      {
        simpl in |- *.
        leibniz &h in |- *.
        quod idem est.
      }
      modus aequans
        (Nat0.subtraction.specification
          (Nat0.Positive (Nat.Fast.convert.into.nat &p))
          (Nat0.Positive (Nat.Fast.convert.into.nat &q)) Nat0.Zero),
        &sum
      |- e.
      leibniz &e in |- *.
      quod idem est.
    +
      intro h.
      simpl in |- *.
      lemma sum
        : (Nat0.Positive (Nat.Fast.convert.into.nat &q)
          + Nat0.Positive (Nat.Fast.convert.into.nat &d))%n0
          = Nat0.Positive (Nat.Fast.convert.into.nat &p).
      {
        simpl in |- *.
        leibniz &h in |- *.
        quod idem est.
      }
      modus aequans
        (Nat0.subtraction.specification
          (Nat0.Positive (Nat.Fast.convert.into.nat &p))
          (Nat0.Positive (Nat.Fast.convert.into.nat &q))
          (Nat0.Positive (Nat.Fast.convert.into.nat &d))),
        &sum
      |- e.
      leibniz &e in |- *.
      quod idem est.
Qed.

Module subtraction. (* conversion.subtraction *)

(* conversion.subtraction.saturating *)
Theorem saturating
  : forall (m : Bin0) (n : Bin0),
      convert.into.nat0 (saturating_sub m n)
      = Nat0.saturating_sub (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  intros m n.
  match m with | | p end; match n with | | q end.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    simpl saturating_sub, sub in |- *.
    let proof h := Nat.Fast.conversion.difference &p &q.
    extro &h.
    match (Nat.Fast.difference &p &q) with | | | d end.
    +
      intro h.
      simpl in |- *.
      let proof le : (Nat.Fast.convert.into.nat &p <= Nat.Fast.convert.into.nat &q)%n := disjoin _, &h.
      leibniz (Nat.subtraction.truncation &le) in |- *.
      simpl in |- *.
      quod idem est.
    +
      intro h.
      simpl in |- *.
      let proof le : (Nat.Fast.convert.into.nat &p <= Nat.Fast.convert.into.nat &q)%n := disjoin &h, _.
      leibniz (Nat.subtraction.truncation &le) in |- *.
      simpl in |- *.
      quod idem est.
    +
      intro h.
      simpl in |- *.
      leibniz <- &h in |- *.
      leibniz (Nat.addition.commutativity (Nat.Fast.convert.into.nat &q) (Nat.Fast.convert.into.nat &d)) in |- *.
      leibniz (Nat.subtraction.inversion.addition (Nat.Fast.convert.into.nat &d) (Nat.Fast.convert.into.nat &q))
        in |- *.
      simpl in |- *.
      quod idem est.
Qed.

End subtraction. (* conversion.subtraction *)

(* conversion.injectivity *)
Theorem injectivity
  : forall {m : Bin0} {n : Bin0},
      convert.into.nat0 m = convert.into.nat0 n -> m = n.
Proof.
  intros m n e.
  leibniz <- (conversion.section &m), <- (conversion.section &n) in |- *.
  leibniz &e in |- *.
  quod idem est.
Qed.

(* conversion.order *)
Theorem order
  : forall (m : Bin0) (n : Bin0),
      LessThan m n <-> Nat0.LessThan (convert.into.nat0 m) (convert.into.nat0 n).
Proof.
  intros m n.
  divide et impera.
  -
    intro h.
    simpl LessThan in &h.
    match &h with | k e end.
    simpl Nat0.LessThan in |- *.
    exists (Nat.Fast.convert.into.nat &k).
    leibniz <- &e in |- *.
    leibniz (conversion.addition &m (+ &k)) in |- *.
    simpl in |- *.
    quod idem est.
  -
    intro h.
    simpl Nat0.LessThan in &h.
    match &h with | j e end.
    simpl LessThan in |- *.
    exists (Nat.Fast.convert.from.nat &j).
    lemma f : convert.into.nat0 (&m + (+ Nat.Fast.convert.from.nat &j)) = convert.into.nat0 &n.
    {
      leibniz (conversion.addition &m (+ Nat.Fast.convert.from.nat &j)) in |- *.
      simpl in |- *.
      leibniz (Nat.Fast.conversion.retraction &j) in |- *.
      ipso &e.
    }
    ipso (conversion.injectivity &f).
Qed.

(* conversion.appending *)
Theorem appending
  : forall (bit : Bool) (n : Bin0),
      convert.into.nat0 (append_bit bit n)
      = match bit with
        | true  => Nat0.inc (convert.into.nat0 n + convert.into.nat0 n)%n0
        | false => (convert.into.nat0 n + convert.into.nat0 n)%n0
        end.
Proof.
  intros bit n.
  match n with | | p end.
  -
    match bit with | | end.
    +
      simpl in |- *.
      quod idem est.
    +
      simpl in |- *.
      quod idem est.
  -
    match bit with | | end.
    +
      simpl in |- *.
      simpl Nat.inc in |- *.
      quod idem est.
    +
      simpl in |- *.
      quod idem est.
Qed.

(* conversion.halving *)
Theorem halving
  : forall (n : Bin0),
      convert.into.nat0 (halve n) = (convert.into.nat0 n /. Nat.Successor Nat.One)%n0.
Proof.
  intro n.
  match n with | | p end.
  -
    simpl Nat0.divide, Nat0.div in |- *.
    simpl in |- *.
    quod idem est.
  -
    match p with | | p' | p' end.
    +
      simpl Nat0.divide, Nat0.div in |- *.
      simpl in |- *.
      quod idem est.
    +
      lemma witness
        : ((convert.into.nat0 (+ &p') * Nat.Successor Nat.One) + Nat0.Zero
            = convert.into.nat0 (+ (&p' :: 0)%nat_fast))%n0
          /\ (Nat0.Zero < Nat.Successor Nat.One)%n0.
      {
        divide et impera.
        -
          simpl in |- *.
          leibniz (Nat.multiplication.commutativity (Nat.Fast.convert.into.nat &p') (Nat.Successor Nat.One))
            in |- *.
          simpl in |- *.
          quod idem est.
        -
          simpl Nat0.LessThan in |- *.
          exists (Nat.Successor Nat.One).
          simpl in |- *.
          quod idem est.
      }
      match (Nat0.division.uniqueness
          (convert.into.nat0 (+ (&p' :: 0)%nat_fast)) (Nat.Successor Nat.One)
          (convert.into.nat0 (+ &p')) Nat0.Zero &witness)
        with | quotient _ end.
      simpl halve in |- *.
      ipso (symm &quotient).
    +
      lemma witness
        : ((convert.into.nat0 (+ &p') * Nat.Successor Nat.One) + Nat.One
            = convert.into.nat0 (+ (&p' :: 1)%nat_fast))%n0
          /\ (Nat.One < Nat.Successor Nat.One)%n0.
      {
        divide et impera.
        -
          simpl in |- *.
          leibniz (Nat.multiplication.commutativity (Nat.Fast.convert.into.nat &p') (Nat.Successor Nat.One)),
            (Nat.addition.commutativity (Nat.Successor Nat.One * Nat.Fast.convert.into.nat &p')%n Nat.One)
            in |- *.
          simpl in |- *.
          quod idem est.
        -
          simpl Nat0.LessThan in |- *.
          exists Nat.One.
          simpl in |- *.
          quod idem est.
      }
      match (Nat0.division.uniqueness
          (convert.into.nat0 (+ (&p' :: 1)%nat_fast)) (Nat.Successor Nat.One)
          (convert.into.nat0 (+ &p')) Nat.One &witness)
        with | quotient _ end.
      simpl halve in |- *.
      ipso (symm &quotient).
Qed.

Module left. (* conversion.left *)

(* conversion.left.shift *)
Theorem shift
  : forall (n : Bin0) (k : Nat0),
      convert.into.nat0 (shift_left n k)
      = (convert.into.nat0 n
        * Nat0.Positive (Nat.Successor Nat.One) ^ k)%n0.
Proof.
  intros n k.
  match k with | | k' end.
  -
    simpl shift_left, Nat0.power in |- *.
    let proof i := Nat0.multiplication.identity (convert.into.nat0 &n).
    match &i with | l r end.
    leibniz &r in |- *.
    quod idem est.
  -
    simpl shift_left in |- *.
    match n with | | p end.
    +
      match k' with | | k'' by IH end per Nat.induction.
      *
        simpl in |- *.
        quod idem est.
      *
        simpl in |- *.
        simpl in &IH.
        leibniz (conversion.appending false (shift_left_nat 0 &k'')) in |- *.
        simpl in |- *.
        leibniz &IH in |- *.
        simpl in |- *.
        quod idem est.
    +
      match k' with | | k'' by IH end per Nat.induction.
      *
        simpl in |- *.
        leibniz (Nat.multiplication.commutativity
                  (Nat.Fast.convert.into.nat &p) (Nat.Successor Nat.One)) in |- *.
        simpl in |- *.
        quod idem est.
      *
        simpl in |- *.
        simpl in &IH.
        leibniz (conversion.appending false (shift_left_nat (+ &p) &k'')) in |- *.
        simpl in |- *.
        leibniz &IH in |- *.
        simpl in |- *.
        leibniz (Nat.multiplication.left.distributivity.over.addition
                  (Nat.Fast.convert.into.nat &p)
                  (Nat.power (Nat.Successor Nat.One) &k'')
                  (Nat.power (Nat.Successor Nat.One) &k'')) in |- *.
        quod idem est.
Qed.

End left. (* conversion.left *)

Module right. (* conversion.right *)

(* conversion.right.shift *)
Theorem shift
  : forall (n : Bin0) (k : Nat),
      convert.into.nat0 (shift_right n k)
      = (convert.into.nat0 n /. (Nat.Successor Nat.One ^ k)%n)%n0.
Proof.
  intros n k.
  extro &n.
  match k with | | k' by IH end per Nat.induction.
  -
    intro n.
    simpl shift_right, shift_right_nat, Nat.power in |- *.
    ipso (conversion.halving &n).
  -
    intro n.
    lemma unfolding : shift_right &n (Nat.Successor &k') = shift_right (halve &n) k'.
    {
      simpl in |- *.
      quod idem est.
    }
    lemma power
      : (Nat.Successor Nat.One ^ Nat.Successor &k')%n
        = (Nat.Successor Nat.One * Nat.Successor Nat.One ^ &k')%n.
    {
      simpl in |- *.
      quod idem est.
    }
    leibniz &unfolding, (&IH (halve &n)), (conversion.halving &n), &power in |- *.
    ipso (Nat0.division.iteration
      (convert.into.nat0 &n) (Nat.Successor Nat.One) (Nat.Successor Nat.One ^ &k')%n).
Qed.

End right. (* conversion.right *)

Local Open Scope jw_product_scope.

Module division. (* conversion.division *)

(* conversion.division.step *)
Lemma step
  : forall (bit : Bool) (x : Product Bin0 Bin0) (d : Nat.Fast) (n : Bin0),
      ((convert.into.nat0 (pi_1 x) * Nat.Fast.convert.into.nat d) + convert.into.nat0 (pi_2 x)
        = convert.into.nat0 n)%n0
      /\ (convert.into.nat0 (pi_2 x) < Nat.Fast.convert.into.nat d)%n0 ->
      ((convert.into.nat0 (pi_1 (bring_down bit x d)) * Nat.Fast.convert.into.nat d)
        + convert.into.nat0 (pi_2 (bring_down bit x d))
        = convert.into.nat0 (append_bit bit n))%n0
      /\ (convert.into.nat0 (pi_2 (bring_down bit x d)) < Nat.Fast.convert.into.nat d)%n0.
Proof.
  intros bit x d n h.
  match x with | q r end.
  simpl Product.first, Product.second in &h.
  match &h with | e below end.
  lemma doubling
    : (((convert.into.nat0 &q + convert.into.nat0 &q) * Nat.Fast.convert.into.nat &d)
        + (convert.into.nat0 &r + convert.into.nat0 &r)
        = convert.into.nat0 &n + convert.into.nat0 &n)%n0.
  {
    leibniz (Nat0.multiplication.right.distributivity.over.addition
      (Nat.Fast.convert.into.nat &d) (convert.into.nat0 &q) (convert.into.nat0 &q)) in |- *.
    leibniz (Nat0.addition.interchange
      (convert.into.nat0 &q * Nat.Fast.convert.into.nat &d)%n0 (convert.into.nat0 &q * Nat.Fast.convert.into.nat &d)%n0
      (convert.into.nat0 &r) (convert.into.nat0 &r)) in |- *.
    leibniz &e in |- *.
    quod idem est.
  }
  lemma sum
    : (((convert.into.nat0 &q + convert.into.nat0 &q) * Nat.Fast.convert.into.nat &d)
        + convert.into.nat0 (append_bit &bit &r)
        = convert.into.nat0 (append_bit &bit &n))%n0.
  {
    leibniz (conversion.appending &bit &r), (conversion.appending &bit &n) in |- *.
    match bit with | | end.
    -
      leibniz (Nat0.increment.specification
          (convert.into.nat0 &r + convert.into.nat0 &r)%n0),
        (Nat0.increment.specification
          (convert.into.nat0 &n + convert.into.nat0 &n)%n0) in |- *.
      leibniz (Nat0.addition.left.commutativity
        ((convert.into.nat0 &q + convert.into.nat0 &q) * Nat.Fast.convert.into.nat &d)%n0 Nat.One
        (convert.into.nat0 &r + convert.into.nat0 &r)%n0) in |- *.
      leibniz &doubling in |- *.
      quod idem est.
    -
      ipso &doubling.
  }
  lemma bound
    : (convert.into.nat0 (append_bit &bit &r) < Nat.Fast.convert.into.nat &d + Nat.Fast.convert.into.nat &d)%n0.
  {
    simpl Nat0.LessThan in &below.
    match &below with | k ek end.
    leibniz <- &ek in |- *.
    leibniz (Nat0.addition.interchange (convert.into.nat0 &r) k (convert.into.nat0 &r) k)
      in |- *.
    leibniz (conversion.appending &bit &r) in |- *.
    match bit with | | end.
    -
      leibniz (Nat0.increment.specification
          (convert.into.nat0 &r + convert.into.nat0 &r)%n0),
        (Nat0.addition.commutativity Nat.One
          (convert.into.nat0 &r + convert.into.nat0 &r)%n0) in |- *.
      lemma one : (Nat.One < k + k)%n0.
      {
        simpl Nat0.LessThan in |- *.
        match k with | | k' end.
        +
          exists Nat.One.
          quod idem est.
        +
          exists (&k' + Nat.Successor &k')%n.
          simpl in |- *.
          quod idem est.
      }
      ipso (Nat0.addition.order.strict.monotonicity
        (convert.into.nat0 &r + convert.into.nat0 &r)%n0 Nat.One (k + k)%n0 &one).
    -
      simpl Nat0.LessThan in |- *.
      exists (&k + &k)%n.
      simpl in |- *.
      quod idem est.
  }
  simpl bring_down in |- *.
  let proof s := conversion.subtraction (append_bit &bit &r) (+ &d).
  extro &s.
  match (sub (append_bit &bit &r) (+ &d)) with | | r' end.
  -
    intro s.
    let proof s
      : None = Nat0.sub (convert.into.nat0 (append_bit &bit &r)) (Nat.Fast.convert.into.nat &d)
      := &s.
    simpl Product.first, Product.second in |- *.
    let proof a
      : convert.into.nat0 (append_bit false &q) = (convert.into.nat0 &q + convert.into.nat0 &q)%n0
      := conversion.appending false &q.
    leibniz &a in |- *.
    divide et impera.
    +
      ipso &sum.
    +
      match (Ordered.order.strict.trichotomy
          (convert.into.nat0 (append_bit &bit &r)) (Nat.Fast.convert.into.nat &d))
        with | less | rest end.
      *
        ipso &less.
      *
        match &rest with | same | greater end.
        {
          lemma plus
            : (Nat.Fast.convert.into.nat &d + Nat0.Zero = convert.into.nat0 (append_bit &bit &r))%n0.
          {
            leibniz &same in |- *.
            simpl in |- *.
            quod idem est.
          }
          modus aequans
            (Nat0.subtraction.specification
              (convert.into.nat0 (append_bit &bit &r)) (Nat.Fast.convert.into.nat &d) Nat0.Zero),
            &plus
          |- f.
          leibniz &f in &s.
          ex &s quodlibet.
        }
        {
          simpl Nat0.LessThan in &greater.
          match &greater with | k ek end.
          modus aequans
            (Nat0.subtraction.specification
              (convert.into.nat0 (append_bit &bit &r)) (Nat.Fast.convert.into.nat &d) k),
            &ek
          |- f.
          leibniz &f in &s.
          ex &s quodlibet.
        }
  -
    intro s.
    let proof s
      : Nat0.sub (convert.into.nat0 (append_bit &bit &r)) (Nat.Fast.convert.into.nat &d)
        = Some (convert.into.nat0 &r')
      := symm &s.
    modus aequans
      (Nat0.subtraction.specification
        (convert.into.nat0 (append_bit &bit &r)) (Nat.Fast.convert.into.nat &d) (convert.into.nat0 &r')),
      &s
    |- f.
    simpl Product.first, Product.second in |- *.
    let proof a
      : convert.into.nat0 (append_bit true &q)
        = Nat0.inc (convert.into.nat0 &q + convert.into.nat0 &q)%n0
      := conversion.appending true &q.
    leibniz &a in |- *.
    divide et impera.
    +
      leibniz (Nat0.increment.specification
        (convert.into.nat0 &q + convert.into.nat0 &q)%n0) in |- *.
      leibniz (Nat0.multiplication.right.distributivity.over.addition
        (Nat.Fast.convert.into.nat &d) Nat.One (convert.into.nat0 &q + convert.into.nat0 &q)%n0) in |- *.
      leibniz (Nat0.multiplication.left.identity (Nat.Fast.convert.into.nat &d)) in |- *.
      leibniz (Nat0.addition.commutativity
        (Nat.Fast.convert.into.nat &d) ((convert.into.nat0 &q + convert.into.nat0 &q) * Nat.Fast.convert.into.nat &d)%n0)
        in |- *.
      leibniz (Nat0.addition.associativity
        ((convert.into.nat0 &q + convert.into.nat0 &q) * Nat.Fast.convert.into.nat &d)%n0
        (Nat.Fast.convert.into.nat &d) (convert.into.nat0 &r')) in |- *.
      leibniz &f in |- *.
      ipso &sum.
    +
      leibniz <- &f in &bound.
      ipso (Nat0.addition.order.strict.cancellation
        (Nat.Fast.convert.into.nat &d) (convert.into.nat0 &r') (Nat.Fast.convert.into.nat &d) &bound).
Qed.

(* conversion.division.specification *)
Lemma specification
  : forall (n : Bin0) (d : Nat.Fast),
      ((convert.into.nat0 (n /. d)%b0 * Nat.Fast.convert.into.nat d)
        + convert.into.nat0 (n %. d)%b0
        = convert.into.nat0 n)%n0
      /\ (convert.into.nat0 (n %. d)%b0 < Nat.Fast.convert.into.nat d)%n0.
Proof.
  intros n d.
  lemma base
    : ((convert.into.nat0 (pi_1 (Zero, Zero)) * Nat.Fast.convert.into.nat &d) + convert.into.nat0 (pi_2 (Zero, Zero))
        = convert.into.nat0 Zero)%n0
      /\ (convert.into.nat0 (pi_2 (Zero, Zero)) < Nat.Fast.convert.into.nat &d)%n0.
  {
    simpl in |- *.
    divide et impera.
    -
      quod idem est.
    -
      simpl Nat0.LessThan in |- *.
      exists (Nat.Fast.convert.into.nat &d).
      simpl in |- *.
      quod idem est.
  }
  match n with | | p end.
  -
    simpl divide, modulo, div in |- *.
    ipso &base.
  -
    simpl divide, modulo, div in |- *.
    match p with | | p' by IH | p' by IH end per Nat.Fast.induction.
    +
      lemma unfolding : div_positive Nat.Fast.Unity &d = bring_down true (0, 0) &d.
      {
        simpl in |- *.
        quod idem est.
      }
      lemma appended : + Nat.Fast.Unity = append_bit true 0.
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz &unfolding, &appended in |- *.
      ipso (conversion.division.step true (0, 0) &d 0 &base).
    +
      lemma unfolding
        : div_positive (&p' :: 0)%nat_fast &d = bring_down false (div_positive &p' &d) &d.
      {
        simpl in |- *.
        quod idem est.
      }
      lemma appended : + (&p' :: 0)%nat_fast = append_bit false (+ &p').
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz &unfolding, &appended in |- *.
      ipso (conversion.division.step false (div_positive &p' &d) &d (+ &p') &IH).
    +
      lemma unfolding
        : div_positive (&p' :: 1)%nat_fast &d = bring_down true (div_positive &p' &d) &d.
      {
        simpl in |- *.
        quod idem est.
      }
      lemma appended : + (&p' :: 1)%nat_fast = append_bit true (+ &p').
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz &unfolding, &appended in |- *.
      ipso (conversion.division.step true (div_positive &p' &d) &d (+ &p') &IH).
Qed.

End division. (* conversion.division *)

Local Close Scope jw_product_scope.

(* conversion.division *)
Theorem division
  : forall (n : Bin0) (d : Nat.Fast),
      convert.into.nat0 (n /. d) = (convert.into.nat0 n /. Nat.Fast.convert.into.nat d)%n0.
Proof.
  intros n d.
  let proof u := Nat0.division.uniqueness
    (convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d)
    (convert.into.nat0 (&n /. &d)) (convert.into.nat0 (&n %. &d))
    (conversion.division.specification &n &d).
  match &u with | quotient _ end.
  ipso (symm &quotient).
Qed.

(* conversion.modulo *)
Theorem modulo
  : forall (n : Bin0) (d : Nat.Fast),
      convert.into.nat0 (n %. d) = (convert.into.nat0 n %. Nat.Fast.convert.into.nat d)%n0.
Proof.
  intros n d.
  let proof u := Nat0.division.uniqueness
    (convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d)
    (convert.into.nat0 (&n /. &d)) (convert.into.nat0 (&n %. &d))
    (conversion.division.specification &n &d).
  match &u with | _ remainder end.
  ipso (symm &remainder).
Qed.

(* conversion.divisibility *)
Theorem divisibility
  : forall (d : Bin0) (n : Bin0),
      Divides d n <-> Nat0.Divides (convert.into.nat0 d) (convert.into.nat0 n).
Proof.
  intros d n.
  divide et impera.
  -
    intro h.
    simpl Divides in &h.
    match &h with | k e end.
    simpl Nat0.Divides in |- *.
    exists (convert.into.nat0 &k).
    leibniz <- (conversion.multiplication &d &k), &e in |- *.
    quod idem est.
  -
    intro h.
    simpl Nat0.Divides in &h.
    match &h with | k e end.
    simpl Divides in |- *.
    exists (convert.from.nat0 &k).
    lemma f : convert.into.nat0 (&d * convert.from.nat0 &k) = convert.into.nat0 &n.
    {
      leibniz (conversion.multiplication &d (convert.from.nat0 &k)), (conversion.retraction &k)
        in |- *.
      ipso &e.
    }
    ipso (conversion.injectivity &f).
Qed.

Module gcd. (* conversion.gcd *)

(* conversion.gcd.sufficiency *)
Lemma sufficiency
  : forall (fuel : Nat.Fast) (a : Bin0) (b : Bin0),
      (convert.into.nat0 b <= Nat.Fast.convert.into.nat fuel)%n0 ->
      convert.into.nat0 (gcd_with_fuel fuel a b)
      = Nat0.gcd (convert.into.nat0 a) (convert.into.nat0 b).
Proof.
  intro fuel.
  lemma nothing : convert.into.nat0 0 = Nat0.Zero.
  {
    simpl in |- *.
    quod idem est.
  }
  lemma magnitude : forall (p : Nat.Fast), convert.into.nat0 (+ p) = Nat.Fast.convert.into.nat p.
  {
    intro p.
    simpl in |- *.
    quod idem est.
  }
  lemma odd
    : forall (f : Nat.Fast),
        (forall (a : Bin0) (b : Bin0),
          (convert.into.nat0 b <= Nat.Fast.convert.into.nat f)%n0 ->
          convert.into.nat0 (gcd_with_fuel f a b)
          = Nat0.gcd (convert.into.nat0 a) (convert.into.nat0 b)) ->
        forall (a : Bin0) (b : Bin0),
          (convert.into.nat0 b <= Nat.Fast.convert.into.nat (f :: 1)%nat_fast)%n0 ->
          convert.into.nat0 (gcd_with_fuel (f :: 1)%nat_fast a b)
          = Nat0.gcd (convert.into.nat0 a) (convert.into.nat0 b).
  {
    intros f IH a b h.
    match b with | | q end.
    -
      lemma facto : convert.into.nat0 (gcd_with_fuel (&f :: 1)%nat_fast &a 0) = convert.into.nat0 &a.
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz &facto, &nothing in |- *.
      ipso (symm (Nat0.gcd.zero (convert.into.nat0 &a))).
    -
      leibniz (&magnitude &q) in &h.
      lemma unfolding
        : gcd_with_fuel (&f :: 1)%nat_fast &a (+ &q)
          = match &a %. &q with
            | 0   => + &q
            | + r => gcd_with_fuel &f (+ r) ((+ &q) %. r)
            end.
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz &unfolding in |- *.
      let proof rec
        : Nat0.gcd (convert.into.nat0 &a) (convert.into.nat0 (+ &q))
          = Nat0.gcd (convert.into.nat0 (+ &q)) (convert.into.nat0 &a %. Nat.Fast.convert.into.nat &q)%n0
        := Nat0.gcd.recurrence (convert.into.nat0 &a) (Nat.Fast.convert.into.nat &q).
      leibniz <- (conversion.modulo &a &q) in &rec.
      leibniz &rec in |- *.
      let proof s
        := Nat0.division.remainder.boundedness (convert.into.nat0 &a) (Nat.Fast.convert.into.nat &q).
      leibniz <- (conversion.modulo &a &q) in &s.
      extro &s.
      match (&a %. &q) with | | r end.
      +
        intro s.
        leibniz &nothing in |- *.
        ipso (symm (Nat0.gcd.zero (convert.into.nat0 (+ &q)))).
      +
        intro s.
        leibniz (&magnitude &r) in &s.
        let proof m
          : convert.into.nat0 ((+ &q) %. &r) = (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0
          := conversion.modulo (+ &q) &r.
        lemma halving
          : ((Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r) + (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)
              < Nat.Fast.convert.into.nat &q)%n0.
        {
          match (Nat0.division.specification (Nat.Fast.convert.into.nat &q) (Nat.Fast.convert.into.nat &r))
            with | e t end.
          extro &e.
          match (Nat.Fast.convert.into.nat &q /. Nat.Fast.convert.into.nat &r)%n0 with | | k end.
          *
            intro e.
            let proof e
              : (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 = Nat0.Positive (Nat.Fast.convert.into.nat &q)
              := &e.
            let proof c := Nat0.order.strict.transitivity &t &s.
            leibniz &e in &c.
            ex (Nat0.order.strict.irreflexivity (Nat.Fast.convert.into.nat &q) &c) quodlibet.
          *
            intro e.
            let proof one := Nat0.addition.order.strict.monotonicity
              (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0
              (Nat.Fast.convert.into.nat &r) &t.
            leibniz (Nat0.addition.commutativity
              (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 (Nat.Fast.convert.into.nat &r)) in &one.
            let proof extension
              := Nat0.multiplication.right.order.extensivity &k (Nat.Fast.convert.into.nat &r).
            simpl Nat0.LessThanOrEqualTo in &extension.
            match &extension with | same | larger end.
            {
              leibniz <- &same in &e.
              leibniz &e in &one.
              ipso &one.
            }
            {
              let proof two := Nat0.addition.order.strict.monotonicity
                (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 (Nat.Fast.convert.into.nat &r) (k * Nat.Fast.convert.into.nat &r)%n0
                &larger.
              leibniz (Nat0.addition.commutativity
                  (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 (Nat.Fast.convert.into.nat &r)),
                (Nat0.addition.commutativity
                  (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 (k * Nat.Fast.convert.into.nat &r)%n0) in &two.
              leibniz &e in &two.
              ipso (Nat0.order.strict.transitivity &one &two).
            }
        }
        lemma bound : ((Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r) <= Nat.Fast.convert.into.nat &f)%n0.
        {
          lemma below
            : ((Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r) + (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)
                < Nat.Fast.convert.into.nat (&f :: 1)%nat_fast)%n0.
          {
            simpl Nat0.LessThanOrEqualTo in &h.
            match &h with | same | less end.
            -
              leibniz <- &same in |- *.
              ipso &halving.
            -
              ipso (Nat0.order.strict.transitivity &halving &less).
          }
          lemma twice
            : Nat0.Positive (Nat.Fast.convert.into.nat (&f :: 1)%nat_fast)
              = ((Nat.Fast.convert.into.nat &f + Nat.Fast.convert.into.nat &f) + Nat.One)%n0.
          {
            simpl in |- *.
            leibniz (Nat.addition.commutativity (Nat.Fast.convert.into.nat &f + Nat.Fast.convert.into.nat &f)%n Nat.One)
              in |- *.
            simpl in |- *.
            quod idem est.
          }
          leibniz &twice in &below.
          modus aequans
            (Nat0.order.discreteness
              ((Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r) + (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r))%n0
              (Nat.Fast.convert.into.nat &f + Nat.Fast.convert.into.nat &f)%n0),
            &below
          |- doubled.
          simpl Nat0.LessThanOrEqualTo in |- *.
          match (Ordered.order.strict.trichotomy
              (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 (Nat.Fast.convert.into.nat &f))
            with | less | rest end.
          -
            ipso (disjoin _, &less).
          -
            match &rest with | same | greater end.
            {
              ipso (disjoin &same, _).
            }
            {
              let proof one := Nat0.addition.order.strict.monotonicity
                (Nat.Fast.convert.into.nat &f) (Nat.Fast.convert.into.nat &f) (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 &greater.
              let proof two := Nat0.addition.order.strict.monotonicity
                (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 (Nat.Fast.convert.into.nat &f)
                (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 &greater.
              leibniz (Nat0.addition.commutativity
                (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0 (Nat.Fast.convert.into.nat &f)) in &two.
              let proof three := Nat0.order.strict.transitivity &one &two.
              simpl Nat0.LessThanOrEqualTo in &doubled.
              match &doubled with | equal | smaller end.
              -
                leibniz &equal in &three.
                ex (Nat0.order.strict.irreflexivity _ &three) quodlibet.
              -
                ex (Nat0.order.strict.irreflexivity _
                  (Nat0.order.strict.transitivity &three &smaller)) quodlibet.
            }
        }
        leibniz <- &m in &bound.
        leibniz (&IH (+ &r) ((+ &q) %. &r) &bound) in |- *.
        let proof rec
          : Nat0.gcd (convert.into.nat0 (+ &q)) (convert.into.nat0 (+ &r))
            = Nat0.gcd (convert.into.nat0 (+ &r)) (Nat.Fast.convert.into.nat &q %. Nat.Fast.convert.into.nat &r)%n0
          := Nat0.gcd.recurrence (convert.into.nat0 (+ &q)) (Nat.Fast.convert.into.nat &r).
        leibniz <- &m in &rec.
        ipso (symm &rec).
  }
  match fuel with | | f by IH | f by IH end per Nat.Fast.induction.
  -
    intros a b h.
    match b with | | q end.
    +
      lemma facto : convert.into.nat0 (gcd_with_fuel Nat.Fast.Unity &a 0) = convert.into.nat0 &a.
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz &facto, &nothing in |- *.
      ipso (symm (Nat0.gcd.zero (convert.into.nat0 &a))).
    +
      lemma unfolding : gcd_with_fuel Nat.Fast.Unity &a (+ &q) = + &q.
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz &unfolding in |- *.
      let proof s
        := Nat0.division.remainder.boundedness (convert.into.nat0 &a) (Nat.Fast.convert.into.nat &q).
      lemma unit : Nat.Fast.convert.into.nat Nat.Fast.Unity = Nat.One.
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz (&magnitude &q), &unit in &h.
      lemma one : ((convert.into.nat0 &a %. Nat.Fast.convert.into.nat &q) < Nat.One)%n0.
      {
        simpl Nat0.LessThanOrEqualTo in &h.
        match &h with | same | less end.
        -
          leibniz &same in &s.
          ipso &s.
        -
          ipso (Nat0.order.strict.transitivity &s &less).
      }
      lemma vanishing : (convert.into.nat0 &a %. Nat.Fast.convert.into.nat &q)%n0 = Nat0.Zero.
      {
        simpl Nat0.LessThan in &one.
        match &one with | k e end.
        extro &e.
        match (convert.into.nat0 &a %. Nat.Fast.convert.into.nat &q)%n0 with | | x end.
        -
          intro e.
          quod idem est.
        -
          intro e.
          let proof e : Nat0.Positive (&x + &k)%n = Nat0.Positive Nat.One := &e.
          let proof e := Nat0.positive.injectivity &e.
          match x with | | x' end.
          +
            simpl in &e.
            ex &e quodlibet.
          +
            simpl in &e.
            ex &e quodlibet.
      }
      let proof rec
        : Nat0.gcd (convert.into.nat0 &a) (convert.into.nat0 (+ &q))
          = Nat0.gcd (convert.into.nat0 (+ &q)) (convert.into.nat0 &a %. Nat.Fast.convert.into.nat &q)%n0
        := Nat0.gcd.recurrence (convert.into.nat0 &a) (Nat.Fast.convert.into.nat &q).
      leibniz &rec, &vanishing in |- *.
      ipso (symm (Nat0.gcd.zero (convert.into.nat0 (+ &q)))).
  -
    intros a b h.
    lemma step : (Nat.Fast.convert.into.nat (&f :: 0)%nat_fast < Nat.Fast.convert.into.nat (&f :: 1)%nat_fast)%n0.
    {
      simpl Nat0.LessThan in |- *.
      exists Nat.One.
      simpl in |- *.
      leibniz (Nat.addition.commutativity (Nat.Fast.convert.into.nat &f + Nat.Fast.convert.into.nat &f)%n Nat.One) in |- *.
      simpl in |- *.
      quod idem est.
    }
    lemma weaker : (convert.into.nat0 &b <= Nat.Fast.convert.into.nat (&f :: 1)%nat_fast)%n0.
    {
      simpl Nat0.LessThanOrEqualTo in &h |- *.
      match &h with | same | less end.
      -
        leibniz &same in |- *.
        ipso (disjoin _, &step).
      -
        ipso (disjoin _, (Nat0.order.strict.transitivity &less &step)).
    }
    lemma same : gcd_with_fuel (&f :: 0)%nat_fast &a &b = gcd_with_fuel (&f :: 1)%nat_fast &a &b.
    {
      match b with | | q end.
      -
        simpl in |- *.
        quod idem est.
      -
        simpl in |- *.
        quod idem est.
    }
    leibniz &same in |- *.
    ipso (&odd &f &IH &a &b &weaker).
  -
    ipso (&odd &f &IH).
Qed.

End gcd. (* conversion.gcd *)

(* conversion.gcd *)
Theorem gcd
  : forall (a : Bin0) (b : Bin0),
      convert.into.nat0 (gcd a b) = Nat0.gcd (convert.into.nat0 a) (convert.into.nat0 b).
Proof.
  intros a b.
  match b with | | q end.
  -
    lemma facto : convert.into.nat0 (gcd &a 0) = convert.into.nat0 &a.
    {
      simpl gcd in |- *.
      quod idem est.
    }
    lemma nothing : convert.into.nat0 0 = Nat0.Zero.
    {
      simpl in |- *.
      quod idem est.
    }
    leibniz &facto, &nothing in |- *.
    ipso (symm (Nat0.gcd.zero (convert.into.nat0 &a))).
  -
    lemma enough : (convert.into.nat0 (+ &q) <= Nat.Fast.convert.into.nat &q)%n0.
    {
      simpl Nat0.LessThanOrEqualTo in |- *.
      lemma same : convert.into.nat0 (+ &q) = Nat.Fast.convert.into.nat &q.
      {
        simpl in |- *.
        quod idem est.
      }
      ipso (disjoin &same, _).
    }
    simpl gcd in |- *.
    ipso (conversion.gcd.sufficiency &q &a (+ &q) &enough).
Qed.

End conversion. (* conversion *)

Module successor. (* successor *)

(* successor.specification *)
Theorem specification : forall (n : Bin0), (+ (successor n)) = n + (+ Nat.Fast.Unity).
Proof.
  intro n.
  lemma facto : convert.into.nat0 (+ (successor n)) = convert.into.nat0 (n + (+ Nat.Fast.Unity)).
  {
    leibniz (conversion.addition &n (+ Nat.Fast.Unity)) in |- *.
    match &n with | | p end.
    - simpl in |- *.
      quod idem est.
    - simpl successor in |- *.
      simpl convert.into.nat0 in |- *.
      leibniz (Nat.Fast.conversion.successor &p) in |- *.
      simpl in |- *.
      leibniz (Nat.addition.commutativity (Nat.Fast.convert.into.nat &p) Nat.One) in |- *.
      simpl in |- *.
      quod idem est.
  }
  ipso (conversion.injectivity &facto).
Qed.

End successor. (* successor *)

Module addition. (* addition *)

(* addition.associativity *)
Theorem associativity
  : forall (l : Bin0) (m : Bin0) (n : Bin0),
      (l + m) + n = l + (m + n).
Proof.
  intros l m n.
  lemma f : convert.into.nat0 ((&l + &m) + &n) = convert.into.nat0 (&l + (&m + &n)).
  {
    leibniz (conversion.addition (&l + &m) &n), (conversion.addition &l &m),
            (conversion.addition &l (&m + &n)), (conversion.addition &m &n) in |- *.
    ipso (Nat0.addition.associativity
            (convert.into.nat0 &l) (convert.into.nat0 &m) (convert.into.nat0 &n)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* addition.commutativity *)
Theorem commutativity
  : forall (m : Bin0) (n : Bin0), m + n = n + m.
Proof.
  intros m n.
  lemma f : convert.into.nat0 (&m + &n) = convert.into.nat0 (&n + &m).
  {
    leibniz (conversion.addition &m &n), (conversion.addition &n &m) in |- *.
    ipso (Nat0.addition.commutativity (convert.into.nat0 &m) (convert.into.nat0 &n)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* addition.identity *)
Theorem identity
  : forall (n : Bin0), (0 + n = n) /\ (n + 0 = n).
Proof.
  intro n.
  divide et impera.
  -
    simpl in |- *.
    quod idem est.
  -
    match n with | | p end; simpl in |- *; quod idem est.
Qed.

(* addition.cancellativity *)
Theorem cancellativity
  : forall (m : Bin0) (n : Bin0) (k : Bin0),
    (m + n = m + k -> n = k) /\ (m + n = k + n -> m = k).
Proof.
  intros m n k.
  let proof c := Nat0.addition.cancellativity
                  (convert.into.nat0 &m) (convert.into.nat0 &n) (convert.into.nat0 &k).
  match &c with | l r end.
  divide et impera.
  -
    intro e.
    let proof f := congru convert.into.nat0, &e.
    leibniz (conversion.addition &m &n), (conversion.addition &m &k) in &f.
    ipso (conversion.injectivity (&l &f)).
  -
    intro e.
    let proof f := congru convert.into.nat0, &e.
    leibniz (conversion.addition &m &n), (conversion.addition &k &n) in &f.
    ipso (conversion.injectivity (&r &f)).
Qed.

(* addition.conicality *)
Theorem conicality
  : forall (m : Bin0) (n : Bin0), m + n = 0 -> m = 0 /\ n = 0.
Proof.
  intros m n e.
  match m with | | p end; match n with | | q end; simpl in e.
  -
    divide et impera.
    +
      quod idem est.
    +
      quod idem est.
  -
    ex e quodlibet.
  -
    ex e quodlibet.
  -
    ex e quodlibet.
Qed.

Module right. (* addition.right *)

Module order. (* addition.right.order *)

(* addition.right.order.extensivity *)
Theorem extensivity : forall (m : Bin0) (n : Bin0), n <= m + n.
Proof.
  intros m n.
  let proof g := Nat0.addition.right.order.extensivity (convert.into.nat0 &m) (convert.into.nat0 &n).
  leibniz <- (conversion.addition &m &n) in &g.
  simpl ( _ <= _ ) in |- *.
  match &g with | same | smaller end.
  - ipso (disjoin (conversion.injectivity &same), _).
  - ipso (disjoin _, (modus aequans (conversion.order &n (&m + &n)), &smaller)).
Qed.

End order. (* addition.right.order *)

End right. (* addition.right *)

Module order. (* addition.order *)

Module strict. (* addition.order.strict *)

(* A sum grows strictly when one term grows strictly and the other does not
 * shrink.
 *)
(* addition.order.strict.monotonicity *)
Theorem monotonicity
  : forall (a : Bin0) (b : Bin0) (c : Bin0) (d : Bin0),
      a <= c -> b < d -> a + b < c + d.
Proof.
  intros a b c d hac hbd.
  let proof bd := modus aequans (conversion.order &b &d), &hbd.
  lemma first : (convert.into.nat0 &a + convert.into.nat0 &b < convert.into.nat0 &a + convert.into.nat0 &d)%n0.
  {
    ipso (Nat0.addition.order.strict.monotonicity (convert.into.nat0 &a) (convert.into.nat0 &b) (convert.into.nat0 &d) &bd).
  }
  lemma second : (convert.into.nat0 &a + convert.into.nat0 &d <= convert.into.nat0 &c + convert.into.nat0 &d)%n0.
  {
    leibniz
      (Nat0.addition.commutativity (convert.into.nat0 &a) (convert.into.nat0 &d)),
      (Nat0.addition.commutativity (convert.into.nat0 &c) (convert.into.nat0 &d))
      in |- *.
    simpl Nat0.LessThanOrEqualTo in |- *.
    match &hac with | same | smaller end.
    - leibniz &same in |- *.
      ipso (disjoin (refl (convert.into.nat0 &d + convert.into.nat0 &c)%n0), _).
    - let proof ac := modus aequans (conversion.order &a &c), &smaller.
      ipso
        (disjoin _,
          (Nat0.addition.order.strict.monotonicity (convert.into.nat0 &d) (convert.into.nat0 &a) (convert.into.nat0 &c) &ac)).
  }
  lemma both : (convert.into.nat0 &a + convert.into.nat0 &b < convert.into.nat0 &c + convert.into.nat0 &d)%n0.
  {
    match &second with | same | smaller end.
    - leibniz <- &same in |- *.
      ipso &first.
    - ipso (Nat0.order.strict.transitivity &first &smaller).
  }
  leibniz <- (conversion.addition &a &b), <- (conversion.addition &c &d) in &both.
  ipso (modus aequans (conversion.order (&a + &b) (&c + &d)), &both).
Qed.

End strict. (* addition.order.strict *)

(* addition.order.monotonicity *)
Theorem monotonicity
  : forall (k : Bin0) (m : Bin0) (n : Bin0), m <= n -> k + m <= k + n.
Proof.
  intros k m n h.
  lemma reflexive : k <= k.
  {
    ipso (disjoin (refl &k), _).
  }
  match &h with | same | smaller end.
  - leibniz &same in |- *.
    ipso (disjoin (refl (&k + &n)), _).
  - ipso (disjoin _, (addition.order.strict.monotonicity &k &m &k &n &reflexive &smaller)).
Qed.

(* addition.order.cancellation *)
Theorem cancellation
  : forall (k : Bin0) (m : Bin0) (n : Bin0), k + m <= k + n -> m <= n.
Proof.
  intros k m n h.
  match (addition.cancellativity &k &m &n) with | cancel _ end.
  match &h with | same | smaller end.
  - ipso (disjoin (&cancel &same), _).
  - simpl LessThan in &smaller.
    match &smaller with | j e end.
    leibniz (addition.associativity &k &m (+ &j)) in &e.
    match (addition.cancellativity &k (&m + (+ &j)) &n) with | shifted _ end.
    lemma facto : m < n.
    {
      simpl LessThan in |- *.
      exists &j.
      ipso (&shifted &e).
    }
    ipso (disjoin _, &facto).
Qed.

(* Every case but two equations is [strict.monotonicity], the strict step put
 * on the right by [commutativity] where it is the left one.
 *)
(* addition.order.accumulation *)
Theorem accumulation
  : forall (a : Bin0) (b : Bin0) (c : Bin0) (d : Bin0), a <= c -> b <= d -> a + b <= c + d.
Proof.
  intros a b c d hac hbd.
  match &hbd with | same | smaller end.
  - leibniz &same in |- *.
    match &hac with | equal | less end.
    + leibniz &equal in |- *.
      ipso (disjoin (refl (&c + &d)), _).
    + leibniz (addition.commutativity &a &d), (addition.commutativity &c &d) in |- *.
      ipso (disjoin _,
              (addition.order.strict.monotonicity &d &a &d &c (disjoin (refl &d), _) &less)).
  - ipso (disjoin _, (addition.order.strict.monotonicity &a &b &c &d &hac &smaller)).
Qed.

End order. (* addition.order *)

End addition. (* addition *)

Module multiplication. (* multiplication *)

(* multiplication.associativity *)
Theorem associativity
  : forall (l : Bin0) (m : Bin0) (n : Bin0),
      (l * m) * n = l * (m * n).
Proof.
  intros l m n.
  lemma f : convert.into.nat0 ((&l * &m) * &n) = convert.into.nat0 (&l * (&m * &n)).
  {
    leibniz (conversion.multiplication (&l * &m) &n), (conversion.multiplication &l &m),
            (conversion.multiplication &l (&m * &n)), (conversion.multiplication &m &n)
      in |- *.
    ipso (Nat0.multiplication.associativity
            (convert.into.nat0 &l) (convert.into.nat0 &m) (convert.into.nat0 &n)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* multiplication.commutativity *)
Theorem commutativity
  : forall (m : Bin0) (n : Bin0), m * n = n * m.
Proof.
  intros m n.
  lemma f : convert.into.nat0 (&m * &n) = convert.into.nat0 (&n * &m).
  {
    leibniz (conversion.multiplication &m &n), (conversion.multiplication &n &m) in |- *.
    ipso (Nat0.multiplication.commutativity
            (convert.into.nat0 &m) (convert.into.nat0 &n)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* multiplication.identity *)
Theorem identity
  : forall (n : Bin0), ((+ Nat.Fast.Unity) * n = n) /\ (n * (+ Nat.Fast.Unity) = n).
Proof.
  intro n.
  divide et impera.
  -
    match n with | | p end; simpl in |- *; quod idem est.
  -
    match n with | | p end.
    +
      simpl in |- *.
      quod idem est.
    +
      let proof i := Nat.Fast.multiplication.identity &p.
      match &i with | l r end.
      simpl in |- *.
      leibniz &r in |- *.
      quod idem est.
Qed.

(* multiplication.annihilation *)
Theorem annihilation
  : forall (n : Bin0), (0 * n = 0) /\ (n * 0 = 0).
Proof.
  intro n.
  divide et impera.
  -
    simpl in |- *.
    quod idem est.
  -
    match n with | | p end; simpl in |- *; quod idem est.
Qed.

(* multiplication.integrality *)
Theorem integrality
  : forall (m : Bin0) (n : Bin0), m * n = 0 -> m = 0 \/ n = 0.
Proof.
  intros m n e.
  match m with | | p end.
  -
    ipso (disjoin (refl 0), _).
  -
    match n with | | q end.
    +
      ipso (disjoin _, (refl 0)).
    +
      simpl in e.
      ex e quodlibet.
Qed.

Module distributivity. (* multiplication.distributivity *)

Module over. (* multiplication.distributivity.over *)

(* multiplication.distributivity.over.addition *)
Theorem addition
  : forall (x : Bin0) (y : Bin0) (z : Bin0),
      (x * (y + z) = (x * y) + (x * z)) /\ ((y + z) * x = (y * x) + (z * x)).
Proof.
  intros x y z.
  let proof d := Nat0.multiplication.distributivity.over.addition
                  (convert.into.nat0 &x) (convert.into.nat0 &y) (convert.into.nat0 &z).
  match &d with | l r end.
  divide et impera.
  -
    lemma f : convert.into.nat0 (&x * (&y + &z)) = convert.into.nat0 ((&x * &y) + (&x * &z)).
    {
      leibniz (conversion.multiplication &x (&y + &z)), (conversion.addition &y &z),
              (conversion.addition (&x * &y) (&x * &z)),
              (conversion.multiplication &x &y), (conversion.multiplication &x &z) in |- *.
      ipso &l.
    }
    ipso (conversion.injectivity &f).
  -
    lemma f : convert.into.nat0 ((&y + &z) * &x) = convert.into.nat0 ((&y * &x) + (&z * &x)).
    {
      leibniz (conversion.multiplication (&y + &z) &x), (conversion.addition &y &z),
              (conversion.addition (&y * &x) (&z * &x)),
              (conversion.multiplication &y &x), (conversion.multiplication &z &x) in |- *.
      ipso &r.
    }
    ipso (conversion.injectivity &f).
Qed.

End over. (* multiplication.distributivity.over *)

End distributivity. (* multiplication.distributivity *)

Module left. (* multiplication.left *)

Module order. (* multiplication.left.order *)

Module strict. (* multiplication.left.order.strict *)

(* [m + d = n] gives [k * n = k * m + k * d], and [k * d] is positive when [k]
 * and [d] are.
 *)
(* multiplication.left.order.strict.monotonicity *)
Theorem monotonicity
  : forall (k : Bin0) (m : Bin0) (n : Bin0), 0 < k -> m < n -> k * m < k * n.
Proof.
  intros k m n hk h.
  match &k with | | c end.
  - match &hk with | d e end.
    simpl in &e.
    ex &e quodlibet.
  - match &h with | d e end.
    simpl LessThan in |- *.
    exists (&c * &d)%nat_fast.
    leibniz <- &e in |- *.
    match (multiplication.distributivity.over.addition (+ &c) &m (+ &d)) with | spread _ end.
    leibniz &spread in |- *.
    ipso (refl ((+ &c) * &m + (+ (&c * &d)%nat_fast))).
Qed.

End strict. (* multiplication.left.order.strict *)

(* For [k = 0] both sides are [0]; for a positive [k] the strict law gives the
 * [<] case.
 *)
(* multiplication.left.order.monotonicity *)
Theorem monotonicity
  : forall (k : Bin0) (m : Bin0) (n : Bin0), m <= n -> k * m <= k * n.
Proof.
  intros k m n h.
  match &h with | same | smaller end.
  - leibniz &same in |- *.
    ipso (disjoin (refl (&k * &n)), _).
  - match &k with | | c end.
    + match (multiplication.annihilation &m) with | zm _ end.
      match (multiplication.annihilation &n) with | zn _ end.
      leibniz &zm, &zn in |- *.
      ipso (disjoin (refl 0), _).
    + lemma positive : 0 < (+ c).
      {
        simpl LessThan in |- *.
        exists &c.
        ipso (refl (+ &c)).
      }
      ipso (disjoin _,
              (multiplication.left.order.strict.monotonicity (+ &c) &m &n &positive &smaller)).
Qed.

End order. (* multiplication.left.order *)

End left. (* multiplication.left *)

End multiplication. (* multiplication *)

Module order. (* order *)

Module strict. (* order.strict *)

(* order.strict.irreflexivity *)
Theorem irreflexivity : forall (n : Bin0), ~ (n < n).
Proof.
  intros n h.
  ipso (Nat0.order.strict.irreflexivity (convert.into.nat0 &n)
          (modus aequans (conversion.order &n &n), &h)).
Qed.

(* order.strict.transitivity *)
Theorem transitivity
  : forall {l : Bin0} {m : Bin0} {n : Bin0},
      l < m -> m < n -> l < n.
Proof.
  intros l m n h1 h2.
  let proof k := Nat0.order.strict.transitivity
                  (modus aequans (conversion.order &l &m), &h1)
                  (modus aequans (conversion.order &m &n), &h2).
  ipso (modus aequans (conversion.order &l &n), &k).
Qed.

(* order.strict.wellfoundedness *)
Theorem wellfoundedness : forall (n : Bin0), Accessible (<) n.
Proof.
  intro n.
  lemma descent
    : Induction.Step (Induced Nat0.LessThan convert.into.nat0)
        (fun (x : Bin0) . Accessible (<) x).
  {
    intros x recurse.
    ipso (Accessible.introduction
            (fun (y : Bin0) (h : y < &x) .
              &recurse y (Induced.introduction (modus aequans (conversion.order y &x), h)))).
  }
  ipso (Accessible.recursion &descent &n
          (@WF.accessibility _ _ (WF.induced Nat0.LessThan convert.into.nat0 _) &n)).
Defined.

End strict. (* order.strict *)

(* Read in [Nat0], where [m < n] gives [m + k = n] for a [k] that is [1] or
 * a successor: [1] gives [m + 1 = n], a successor [m + 1 < n].
 *)
(* order.succession *)
Theorem succession
  : forall (m : Bin0) (n : Bin0), m < n -> m + (+ Nat.Fast.Unity) <= n.
Proof.
  intros m n h.
  let proof g := modus aequans (conversion.order &m &n), &h.
  simpl Nat0.LessThan in &g.
  match &g with | k e end.
  lemma one : convert.into.nat0 (+ Nat.Fast.Unity) = Nat0.Positive Nat.One.
  {
    simpl in |- *.
    quod idem est.
  }
  match &k with | One | Successor k' end.
  - lemma facto : convert.into.nat0 (m + (+ Nat.Fast.Unity)) = convert.into.nat0 n.
    {
      leibniz (conversion.addition &m (+ Nat.Fast.Unity)), &one in |- *.
      ipso &e.
    }
    ipso (disjoin (conversion.injectivity &facto), _).
  - lemma facto : (convert.into.nat0 (m + (+ Nat.Fast.Unity))%b0 < convert.into.nat0 n)%n0.
    {
      simpl Nat0.LessThan in |- *.
      exists &k'.
      leibniz (conversion.addition &m (+ Nat.Fast.Unity)), &one in |- *.
      leibniz
        (Nat0.addition.associativity (convert.into.nat0 &m) (Nat0.Positive Nat.One) (Nat0.Positive &k'))
        in |- *.
      lemma two
        : (Nat0.Positive Nat.One + Nat0.Positive k')%n0 = Nat0.Positive (Nat.Successor k').
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz &two in |- *.
      ipso &e.
    }
    ipso (disjoin _, (modus aequans (conversion.order (&m + (+ Nat.Fast.Unity)) &n), &facto)).
Qed.

(* Below 1 there is only 0: [n + 1 <= 1] by [succession], and [n + 1 < 1]
 * contradicts [1 <= n + 1].
 *)
(* order.discreteness *)
Theorem discreteness : forall (n : Bin0), n < (+ Nat.Fast.Unity) -> n = 0.
Proof.
  intros n h.
  let proof s := order.succession &n (+ Nat.Fast.Unity) &h.
  let proof g := addition.right.order.extensivity &n (+ Nat.Fast.Unity).
  match (addition.cancellativity &n (+ Nat.Fast.Unity) 0) with | _ cancel end.
  match &s with | same | smaller end.
  - ipso (&cancel &same).
  - match &g with | same | larger end.
    + leibniz <- &same in &smaller.
      ex (order.strict.irreflexivity (+ Nat.Fast.Unity) &smaller) quodlibet.
    + ex (order.strict.irreflexivity (+ Nat.Fast.Unity) (order.strict.transitivity &larger &smaller))
        quodlibet.
Qed.

(* order.minimum *)
Theorem minimum : forall (n : Bin0), 0 <= n.
Proof.
  intro n.
  match &n with | | p end.
  - ipso (disjoin (refl 0), _).
  - lemma facto : 0 < (+ p).
    {
      simpl LessThan in |- *.
      exists &p.
      ipso (refl (+ &p)).
    }
    ipso (disjoin _, &facto).
Qed.

Module positional. (* order.positional *)

(* [k * q + r] is below [k * q + k], which is [k * (q + 1)], and [q + 1] is at
 * most [b].
 *)
(* order.positional.boundedness *)
Theorem boundedness
  : forall (k : Bin0) (q : Bin0) (b : Bin0) (r : Bin0), q < b -> r < k -> k * q + r < k * b.
Proof.
  intros k q b r hq hr.
  let proof step :=
    addition.order.strict.monotonicity
      (&k * &q) &r (&k * &q) &k (disjoin (refl (&k * &q)), _) &hr.
  match (multiplication.distributivity.over.addition &k &q (+ Nat.Fast.Unity)) with | spread _ end.
  match (multiplication.identity &k) with | _ one end.
  leibniz &one in &spread.
  leibniz <- &spread in &step.
  let proof next :=
    multiplication.left.order.monotonicity &k (&q + (+ Nat.Fast.Unity)) &b (order.succession &q &b &hq).
  match &next with | same | smaller end.
  - leibniz &same in &step.
    ipso &step.
  - ipso (order.strict.transitivity &step &smaller).
Qed.

(* By [boundedness] the smaller number is below [k * q2], which is at most
 * the larger whatever its rest.
 *)
(* order.positional.monotonicity *)
Theorem monotonicity
  : forall (k : Bin0) (q1 : Bin0) (r1 : Bin0) (q2 : Bin0) (r2 : Bin0),
      q1 < q2 -> r1 < k -> k * q1 + r1 < k * q2 + r2.
Proof.
  intros k q1 r1 q2 r2 hq hr.
  let proof below := order.positional.boundedness &k &q1 &q2 &r1 &hq &hr.
  let proof wider := addition.right.order.extensivity &r2 (&k * &q2).
  leibniz (addition.commutativity &r2 (&k * &q2)) in &wider.
  match &wider with | same | larger end.
  - leibniz &same in &below.
    ipso &below.
  - ipso (order.strict.transitivity &below &larger).
Qed.

End positional. (* order.positional *)

End order. (* order *)

Module comparison. (* comparison *)

(* comparison.specification *)
Theorem specification
  : forall (m : Bin0) (n : Bin0),
      (compare m n = Comparison.Less <-> m < n) /\ (compare m n = Comparison.Equal <-> m = n).
Proof.
  intros m n.
  leibniz (conversion.comparison &m &n) in |- *.
  let proof s := Nat0.comparison.specification
                  (convert.into.nat0 &m) (convert.into.nat0 &n).
  match &s with | strict equality end.
  divide et impera.
  -
    divide et impera.
    +
      intro c.
      ipso (modus aequans (conversion.order &m &n), (modus aequans &strict, &c)).
    +
      intro h.
      ipso (modus aequans &strict, (modus aequans (conversion.order &m &n), &h)).
  -
    divide et impera.
    +
      intro c.
      ipso (conversion.injectivity (modus aequans &equality, &c)).
    +
      intro e.
      ipso (modus aequans &equality, (congru convert.into.nat0, &e)).
Qed.

(* comparison.antisymmetry *)
Theorem antisymmetry
  : forall (m : Bin0) (n : Bin0),
      compare m n = Comparison.transpose (compare n m).
Proof.
  intros m n.
  leibniz (conversion.comparison &m &n), (conversion.comparison &n &m) in |- *.
  ipso (Nat0.comparison.antisymmetry (convert.into.nat0 &m) (convert.into.nat0 &n)).
Qed.

End comparison. (* comparison *)

Module subtraction. (* subtraction *)

Module saturating. (* subtraction.saturating *)

(* subtraction.saturating.specification *)
Theorem specification : forall {m : Bin0} {n : Bin0}, n <= m -> n + saturating_sub m n = m.
Proof.
  intros m n h.
  lemma facto : convert.into.nat0 (n + saturating_sub m n) = convert.into.nat0 m.
  {
    leibniz
      (conversion.addition &n (saturating_sub &m &n)),
      (conversion.subtraction.saturating &m &n)
      in |- *.
    lemma below : (convert.into.nat0 n <= convert.into.nat0 m)%n0.
    {
      match &h with | same | smaller end.
      - leibniz &same in |- *.
        ipso (disjoin (refl (convert.into.nat0 &m)), _).
      - ipso (disjoin _, (modus aequans (conversion.order &n &m), &smaller)).
    }
    ipso (Nat0.subtraction.saturating.specification &below).
  }
  ipso (conversion.injectivity &facto).
Qed.

Module inversion. (* subtraction.saturating.inversion *)

(* subtraction.saturating.inversion.addition *)
Theorem addition : forall (m : Bin0) (n : Bin0), saturating_sub (m + n) n = m.
Proof.
  intros m n.
  lemma facto : convert.into.nat0 (saturating_sub (m + n) n) = convert.into.nat0 m.
  {
    leibniz (conversion.subtraction.saturating (&m + &n) &n), (conversion.addition &m &n) in |- *.
    ipso (Nat0.subtraction.saturating.inversion.addition (convert.into.nat0 &m) (convert.into.nat0 &n)).
  }
  ipso (conversion.injectivity &facto).
Qed.

End inversion. (* subtraction.saturating.inversion *)

End saturating. (* subtraction.saturating *)

End subtraction. (* subtraction *)

Instance Bin0_ordered
  : Ordered compare (<) :=
  {| Ordered.transitivity  := @order.strict.transitivity
   ; Ordered.specification := comparison.specification
   ; Ordered.antisymmetry  := comparison.antisymmetry |}.

Module maximum. (* maximum *)

(* maximum.identity *)
Theorem identity
  : forall (n : Bin0), (max 0 n = n) /\ (max n 0 = n).
Proof.
  intro n.
  simpl Ordered.max in |- *.
  divide et impera.
  -
    match n with | | p end; simpl in |- *; quod idem est.
  -
    match n with | | p end; simpl in |- *; quod idem est.
Qed.

End maximum. (* maximum *)

Module division. (* division *)

Module quotient. (* division.quotient *)

(* division.quotient.boundedness *)
Theorem boundedness : forall (n : Bin0) (d : Nat.Fast), (n /. d) <= n.
Proof.
  intros n d.
  let proof b := Nat0.division.quotient.boundedness (convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d).
  leibniz <- (conversion.division &n &d) in &b.
  simpl ( _ <= _ ) in |- *.
  match &b with | same | below end.
  - ipso (disjoin (conversion.injectivity &same), _).
  - ipso (disjoin _, (modus aequans (conversion.order (&n /. &d) &n), &below)).
Qed.

Module strict. (* division.quotient.strict *)

(* division.quotient.strict.boundedness *)
Theorem boundedness
  : forall (p : Nat.Fast) (d : Nat.Fast), ~ (d = Nat.Fast.Unity) -> ((+ p) /. d) < + p.
Proof.
  intros p d h.
  lemma beyond : (1 < Nat.Fast.convert.into.nat &d)%n.
  {
    match (Nat.Fast.convert.into.nat &d) with | One | Successor m end |- t.
    - lemma facto : &d = Nat.Fast.Unity.
      {
        lemma both : Nat.Fast.convert.into.nat &d = Nat.Fast.convert.into.nat Nat.Fast.Unity.
        {
          leibniz &t in |- *.
          simpl in |- *.
          quod idem est.
        }
        ipso (Nat.Fast.conversion.injectivity &both).
      }
      ex (&h &facto) quodlibet.
    - simpl Nat.LessThan in |- *.
      exists &m.
      simpl in |- *.
      quod idem est.
  }
  let proof one
    := modus aequans (Nat0.positive.order.embedding Nat.One (Nat.Fast.convert.into.nat &d)), &beyond.
  lemma shrinks
    : forall (n : Nat0), (0 < n)%n0 -> ((n /. Nat.Fast.convert.into.nat &d) < n)%n0.
  {
    intros n hn.
    let proof r := Nat0.division.dividend.reconstruction &n (Nat.Fast.convert.into.nat &d).
    match ((&n /. Nat.Fast.convert.into.nat &d)%n0) with | Zero | Positive q end |- f.
    - ipso &hn.
    - lemma grows
        : (Nat0.Positive &q < Nat0.Positive &q * Nat0.Positive (Nat.Fast.convert.into.nat &d))%n0.
      {
        let proof m
          := Nat0.multiplication.left.order.strict.monotonicity
              &q (Nat0.Positive Nat.One) (Nat0.Positive (Nat.Fast.convert.into.nat &d)) &one.
        match (Nat0.multiplication.identity (Nat0.Positive &q)) with | _ right end.
        leibniz &right in &m.
        ipso &m.
      }
      lemma padded : (Nat0.Positive &q * Nat0.Positive (Nat.Fast.convert.into.nat &d) <= &n)%n0.
      {
        leibniz <- &r in |- *.
        leibniz
          (Nat0.addition.commutativity
            (Nat0.Positive &q * Nat0.Positive (Nat.Fast.convert.into.nat &d))%n0
            (&n %. Nat.Fast.convert.into.nat &d)%n0)
          in |- *.
        ipso
          (Nat0.addition.right.order.extensivity
            (&n %. Nat.Fast.convert.into.nat &d)%n0
            (Nat0.Positive &q * Nat0.Positive (Nat.Fast.convert.into.nat &d))%n0).
      }
      match &padded with | same | smaller end.
      + leibniz <- &same in |- *.
        ipso &grows.
      + ipso (Nat0.order.strict.transitivity &grows &smaller).
  }
  lemma positive : (0 < convert.into.nat0 (+ &p))%n0.
  {
    simpl convert.into.nat0 in |- *.
    simpl Nat0.LessThan in |- *.
    exists (Nat.Fast.convert.into.nat &p).
    simpl in |- *.
    quod idem est.
  }
  let proof s := &shrinks (convert.into.nat0 (+ &p)) &positive.
  leibniz <- (conversion.division (+ &p) &d) in &s.
  ipso (modus aequans (conversion.order ((+ &p) /. &d) (+ &p)), &s).
Qed.

End strict. (* division.quotient.strict *)

End quotient. (* division.quotient *)

(* division.specification *)
Theorem specification
  : forall (n : Bin0) (d : Nat.Fast),
      (((n /. d) * (+ d)) + (n %. d) = n) /\ (n %. d) < + d.
Proof.
  intros n d.
  lemma divisor : convert.into.nat0 (+ &d) = Nat.Fast.convert.into.nat &d.
  {
    simpl in |- *.
    quod idem est.
  }
  let proof s := Nat0.division.specification (convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d).
  match &s with | e below end.
  divide et impera.
  -
    lemma f : convert.into.nat0 (((&n /. &d) * (+ &d)) + (&n %. &d)) = convert.into.nat0 &n.
    {
      leibniz (conversion.addition ((&n /. &d) * (+ &d)) (&n %. &d)),
        (conversion.multiplication (&n /. &d) (+ &d)),
        (conversion.division &n &d), (conversion.modulo &n &d), &divisor in |- *.
      ipso &e.
    }
    ipso (conversion.injectivity &f).
  -
    leibniz <- (conversion.modulo &n &d), <- &divisor in &below.
    ipso (modus aequans (conversion.order (&n %. &d) (+ &d)), &below).
Qed.

(* division.uniqueness *)
Theorem uniqueness
  : forall (n : Bin0) (d : Nat.Fast) (m : Bin0) (r : Bin0),
      ((m * (+ d)) + r = n /\ r < (+ d)) -> ((n /. d) = m) /\ ((n %. d) = r).
Proof.
  intros n d m r h.
  lemma divisor : convert.into.nat0 (+ &d) = Nat.Fast.convert.into.nat &d.
  {
    simpl in |- *.
    quod idem est.
  }
  match &h with | e below end.
  let proof f := congru convert.into.nat0, &e.
  leibniz (conversion.addition (&m * (+ &d)) &r), (conversion.multiplication &m (+ &d)),
    &divisor in &f.
  let proof bound := modus aequans (conversion.order &r (+ &d)), &below.
  leibniz &divisor in &bound.
  let proof u := Nat0.division.uniqueness
    (convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d) (convert.into.nat0 &m) (convert.into.nat0 &r)
    (conjoin &f, &bound).
  match &u with | quotient remainder end.
  leibniz <- (conversion.division &n &d) in &quotient.
  leibniz <- (conversion.modulo &n &d) in &remainder.
  divide et impera.
  -
    ipso (conversion.injectivity &quotient).
  -
    ipso (conversion.injectivity &remainder).
Qed.

(* [n] is [q] whole [d]s and less than one more, so a multiple of [d] fits
 * in [n] exactly when its factor is at most [q].
 *)
(* division.characterization *)
Theorem characterization
  : forall (m : Bin0) (n : Bin0) (d : Nat.Fast), m * (+ d) <= n <-> m <= n /. d.
Proof.
  intros m n d.
  match (division.specification &n &d) with | e below end.
  let q := n /. d in &e |- *.
  let r := n %. d in &e, &below.
  lemma positive : 0 < (+ d).
  {
    simpl LessThan in |- *.
    exists &d.
    ipso (Identity.reflexivity _).
  }
  lemma raised : forall (a : Bin0) (b : Bin0), a <= b -> a * (+ d) <= b * (+ d).
  {
    intros a b h.
    match &h with | same | smaller end.
    - leibniz &same in |- *.
      ipso (disjoin (Identity.reflexivity (&b * (+ &d))), _).
    - leibniz
        (multiplication.commutativity &a (+ &d)),
        (multiplication.commutativity &b (+ &d))
        in |- *.
      ipso (disjoin _,
              (multiplication.left.order.strict.monotonicity (+ &d) &a &b &positive &smaller)).
  }
  lemma lowered : forall (a : Bin0) (b : Bin0), a * (+ d) < b * (+ d) -> a < b.
  {
    intros a b h.
    match (Ordered.order.strict.trichotomy &a &b) with | smaller | rest end.
    - ipso &smaller.
    - lemma reversed : b * (+ d) <= a * (+ d).
      {
        match &rest with | same | greater end.
        - ipso (&raised &b &a (disjoin (symm &same), _)).
        - ipso (&raised &b &a (disjoin _, &greater)).
      }
      ex (order.strict.irreflexivity (&a * (+ &d))
            (Closure.Reflexive.right.absorption &h &reversed)) quodlibet.
  }
  divide et impera.
  -
    intro h.
    leibniz <- &e in &h.
    lemma next : &q * (+ d) + &r < (&q + (+ Nat.Fast.Unity)) * (+ d).
    {
      match (multiplication.distributivity.over.addition (+ &d) &q (+ Nat.Fast.Unity))
        with | _ distributed end.
      match (multiplication.identity (+ &d)) with | one _ end.
      leibniz &distributed, &one in |- *.
      ipso (addition.order.strict.monotonicity (&q * (+ &d)) &r (&q * (+ &d)) (+ &d)
              (disjoin (Identity.reflexivity (&q * (+ &d))), _) &below).
    }
    let proof f := Closure.Reflexive.left.absorption &h &next.
    let proof g := &lowered &m (&q + (+ Nat.Fast.Unity)) &f.
    match (Ordered.order.strict.trichotomy &m &q) with | smaller | rest end.
    + ipso (disjoin _, &smaller).
    + match &rest with | same | greater end.
      * ipso (disjoin &same, _).
      * let proof s := order.succession &q &m &greater.
        ex (order.strict.irreflexivity &m (Closure.Reflexive.right.absorption &g &s))
          quodlibet.
  -
    intro h.
    leibniz <- &e in |- *.
    lemma whole : &q * (+ d) <= &q * (+ d) + &r.
    {
      leibniz (addition.commutativity (&q * (+ &d)) &r) in |- *.
      ipso (addition.right.order.extensivity &r (&q * (+ &d))).
    }
    ipso (Closure.Reflexive.transitivity (&m * (+ &d)) (&q * (+ &d)) (&q * (+ &d) + &r)
            (&raised &m &q &h) &whole).
Qed.

(* Adding the divisor adds one to the quotient: [((n /. d) + 1) * d] plus
 * the old remainder is [n + d], and [division.uniqueness] takes it from there.
 *)
(* division.translation *)
Theorem translation
  : forall (n : Bin0) (d : Nat.Fast), (n + (+ d)) /. d = (n /. d) + (+ Nat.Fast.Unity).
Proof.
  intros n d.
  match (division.specification &n &d) with | e lt end.
  lemma sum : (((n /. d) + (+ Nat.Fast.Unity)) * (+ d)) + (n %. d) = n + (+ d).
  {
    match (multiplication.distributivity.over.addition (+ &d) (&n /. &d) (+ Nat.Fast.Unity))
      with | _ right end.
    leibniz &right in |- *.
    match (multiplication.identity (+ &d)) with | left _ end.
    leibniz &left in |- *.
    leibniz
      (addition.associativity ((&n /. &d) * (+ &d)) (+ &d) (&n %. &d)),
      (addition.commutativity (+ &d) (&n %. &d)),
      <- (addition.associativity ((&n /. &d) * (+ &d)) (&n %. &d) (+ &d)),
      &e
      in |- *.
    quod idem est.
  }
  match (division.uniqueness (&n + (+ &d)) &d ((&n /. &d) + (+ Nat.Fast.Unity)) (&n %. &d)
          (conjoin &sum, &lt))
    with | quotient _ end.
  ipso &quotient.
Qed.

Module succession. (* division.succession *)

(* Below the divisor, one more is one more remainder. *)
(* division.succession.interior *)
Theorem interior
  : forall (n : Bin0) (d : Nat.Fast),
      (n %. d) + (+ Nat.Fast.Unity) < + d
      -> ((n + (+ Nat.Fast.Unity)) /. d = n /. d)
        /\ ((n + (+ Nat.Fast.Unity)) %. d = (n %. d) + (+ Nat.Fast.Unity)).
Proof.
  intros n d h.
  match (division.specification &n &d) with | e _ end.
  lemma sum
    : ((n /. d) * (+ d)) + ((n %. d) + (+ Nat.Fast.Unity)) = n + (+ Nat.Fast.Unity).
  {
    leibniz
      <- (addition.associativity ((&n /. &d) * (+ &d)) (&n %. &d) (+ Nat.Fast.Unity)),
      &e
      in |- *.
    quod idem est.
  }
  ipso (division.uniqueness (&n + (+ Nat.Fast.Unity)) &d (&n /. &d) ((&n %. &d) + (+ Nat.Fast.Unity))
          (conjoin &sum, &h)).
Qed.

(* Reaching the divisor carries one into the quotient and leaves no
 * remainder.
 *)
(* division.succession.carry *)
Theorem carry
  : forall (n : Bin0) (d : Nat.Fast),
      (n %. d) + (+ Nat.Fast.Unity) = + d
      -> ((n + (+ Nat.Fast.Unity)) /. d = (n /. d) + (+ Nat.Fast.Unity))
        /\ ((n + (+ Nat.Fast.Unity)) %. d = 0).
Proof.
  intros n d h.
  match (division.specification &n &d) with | e _ end.
  lemma sum : (((n /. d) + (+ Nat.Fast.Unity)) * (+ d)) + 0 = n + (+ Nat.Fast.Unity).
  {
    match (addition.identity (((&n /. &d) + (+ Nat.Fast.Unity)) * (+ &d))) with | _ right end.
    leibniz &right in |- *.
    match (multiplication.distributivity.over.addition (+ &d) (&n /. &d) (+ Nat.Fast.Unity))
      with | _ distributed end.
    leibniz &distributed in |- *.
    match (multiplication.identity (+ &d)) with | left _ end.
    leibniz &left in |- *.
    lemma stepped : ((n /. d) * (+ d)) + ((n %. d) + (+ Nat.Fast.Unity)) = n + (+ Nat.Fast.Unity).
    {
      leibniz
        <- (addition.associativity ((&n /. &d) * (+ &d)) (&n %. &d) (+ Nat.Fast.Unity)),
        &e
        in |- *.
      quod idem est.
    }
    leibniz &h in &stepped.
    ipso &stepped.
  }
  lemma positive : 0 < + d.
  {
    simpl LessThan in |- *.
    exists &d.
    simpl in |- *.
    quod idem est.
  }
  ipso (division.uniqueness (&n + (+ Nat.Fast.Unity)) &d ((&n /. &d) + (+ Nat.Fast.Unity)) 0
          (conjoin &sum, &positive)).
Qed.

End succession. (* division.succession *)

End division. (* division *)

Module modulo. (* modulo *)

(* modulo.identity *)
Theorem identity : forall (n : Bin0) (d : Nat.Fast), n < + d -> n %. d = n.
Proof.
  intros n d h.
  let proof g := modus aequans (conversion.order &n (+ &d)), &h.
  lemma facto : convert.into.nat0 (&n %. &d) = convert.into.nat0 &n.
  {
    leibniz (conversion.modulo &n &d) in |- *.
    ipso (Nat0.modulo.identity (convert.into.nat0 &n) (Nat.Fast.convert.into.nat &d) &g).
  }
  ipso (conversion.injectivity &facto).
Qed.

Module sum. (* modulo.sum *)

Module left. (* modulo.sum.left *)

(* modulo.sum.left.absorption *)
Theorem absorption
  : forall (a : Bin0) (b : Bin0) (d : Nat.Fast),
      ((a %. d) + b) %. d = (a + b) %. d.
Proof.
  intros a b d.
  lemma facto : convert.into.nat0 ((&a %. &d + &b) %. &d) = convert.into.nat0 ((&a + &b) %. &d).
  {
    leibniz
      (conversion.modulo (&a %. &d + &b) &d),
      (conversion.addition (&a %. &d) &b),
      (conversion.modulo &a &d),
      (conversion.modulo (&a + &b) &d),
      (conversion.addition &a &b)
      in |- *.
    ipso (Nat0.modulo.sum.left.absorption (convert.into.nat0 &a) (convert.into.nat0 &b) (Nat.Fast.convert.into.nat &d)).
  }
  ipso (conversion.injectivity &facto).
Qed.

End left. (* modulo.sum.left *)

Module right. (* modulo.sum.right *)

(* modulo.sum.right.absorption *)
Theorem absorption
  : forall (a : Bin0) (b : Bin0) (d : Nat.Fast),
      (a + (b %. d)) %. d = (a + b) %. d.
Proof.
  intros a b d.
  leibniz
    (addition.commutativity &a (&b %. &d)),
    (modulo.sum.left.absorption &b &a &d),
    (addition.commutativity &b &a)
    in |- *.
  quod idem est.
Qed.

(* modulo.sum.right.invariance *)
Theorem invariance
  : forall (a : Bin0) (b : Bin0) (d : Nat.Fast),
      b %. d = 0 -> (a + b) %. d = a %. d.
Proof.
  intros a b d h.
  leibniz <- (modulo.sum.right.absorption &a &b &d), &h in |- *.
  match (addition.identity &a) with | _ right end.
  leibniz &right in |- *.
  quod idem est.
Qed.

End right. (* modulo.sum.right *)

End sum. (* modulo.sum *)

Module product. (* modulo.product *)

Module left. (* modulo.product.left *)

(* modulo.product.left.absorption *)
Theorem absorption
  : forall (a : Bin0) (b : Bin0) (d : Nat.Fast),
      ((a %. d) * b) %. d = (a * b) %. d.
Proof.
  intros a b d.
  lemma facto : convert.into.nat0 ((&a %. &d * &b) %. &d) = convert.into.nat0 ((&a * &b) %. &d).
  {
    leibniz
      (conversion.modulo (&a %. &d * &b) &d),
      (conversion.multiplication (&a %. &d) &b),
      (conversion.modulo &a &d),
      (conversion.modulo (&a * &b) &d),
      (conversion.multiplication &a &b)
      in |- *.
    ipso
      (Nat0.modulo.product.left.absorption (convert.into.nat0 &a) (convert.into.nat0 &b) (Nat.Fast.convert.into.nat &d)).
  }
  ipso (conversion.injectivity &facto).
Qed.

End left. (* modulo.product.left *)

Module right. (* modulo.product.right *)

(* modulo.product.right.absorption *)
Theorem absorption
  : forall (a : Bin0) (b : Bin0) (d : Nat.Fast),
      (a * (b %. d)) %. d = (a * b) %. d.
Proof.
  intros a b d.
  leibniz
    (multiplication.commutativity &a (&b %. &d)),
    (modulo.product.left.absorption &b &a &d),
    (multiplication.commutativity &b &a)
    in |- *.
  quod idem est.
Qed.

End right. (* modulo.product.right *)

End product. (* modulo.product *)

(* [n] is a multiple of [d * k] plus [n %. (d * k)], and the multiple is
 * also one of [d], so it leaves the remainder by [d] as it was.
 *)
(* modulo.nesting *)
Theorem nesting
  : forall (n : Bin0) (d : Nat.Fast) (k : Nat.Fast),
      (n %. (d * k)%nat_fast) %. d = n %. d.
Proof.
  intros n d k.
  match (division.specification &n (&d * &k)%nat_fast) with | e _ end.
  lemma self : (+ d) %. d = 0.
  {
    lemma positive : 0 < + d.
    {
      simpl LessThan in |- *.
      exists &d.
      simpl in |- *.
      quod idem est.
    }
    lemma sum : ((+ Nat.Fast.Unity) * (+ d)) + 0 = + d.
    {
      match (multiplication.identity (+ &d)) with | left _ end.
      match (addition.identity ((+ Nat.Fast.Unity) * (+ &d))) with | _ right end.
      leibniz &right, &left in |- *.
      quod idem est.
    }
    match (division.uniqueness (+ &d) &d (+ Nat.Fast.Unity) 0 (conjoin &sum, &positive))
      with | _ remainder end.
    ipso &remainder.
  }
  lemma multiple : ((n /. (d * k)%nat_fast) * (+ (d * k)%nat_fast)) %. d = 0.
  {
    lemma reordered
      : (n /. (d * k)%nat_fast) * ((+ d) * (+ k))
        = (+ d) * ((n /. (d * k)%nat_fast) * (+ k)).
    {
      leibniz
        <- (multiplication.associativity (&n /. (&d * &k)%nat_fast) (+ &d) (+ &k)),
        (multiplication.commutativity (&n /. (&d * &k)%nat_fast) (+ &d)),
        (multiplication.associativity (+ &d) (&n /. (&d * &k)%nat_fast) (+ &k))
        in |- *.
      quod idem est.
    }
    lemma facto : ((n /. (d * k)%nat_fast) * ((+ d) * (+ k))) %. d = 0.
    {
      leibniz &reordered in |- *.
      leibniz <- (modulo.product.left.absorption (+ &d) ((&n /. (&d * &k)%nat_fast) * (+ &k)) &d)
        in |- *.
      leibniz &self in |- *.
      match (multiplication.annihilation ((&n /. (&d * &k)%nat_fast) * (+ &k))) with | left _ end.
      leibniz &left in |- *.
      simpl modulo in |- *.
      simpl in |- *.
      quod idem est.
    }
    ipso &facto.
  }
  lemma facto
    : (((n /. (d * k)%nat_fast) * (+ (d * k)%nat_fast)) + (n %. (d * k)%nat_fast)) %. d
      = (n %. (d * k)%nat_fast) %. d.
  {
    leibniz
      (addition.commutativity
        ((&n /. (&d * &k)%nat_fast) * (+ (&d * &k)%nat_fast)) (&n %. (&d * &k)%nat_fast))
      in |- *.
    ipso (modulo.sum.right.invariance (&n %. (&d * &k)%nat_fast)
            ((&n /. (&d * &k)%nat_fast) * (+ (&d * &k)%nat_fast)) &d &multiple).
  }
  leibniz &e in &facto.
  ipso (symm &facto).
Qed.

End modulo. (* modulo *)

Module gcd. (* gcd *)

(* gcd.zero *)
Theorem zero : forall (a : Bin0), gcd a 0 = a.
Proof.
  intro a.
  simpl gcd in |- *.
  quod idem est.
Qed.

(* gcd.recurrence *)
Theorem recurrence
  : forall (a : Bin0) (q : Nat.Fast), gcd a (+ q) = gcd (+ q) (a %. q).
Proof.
  intros a q.
  lemma f : convert.into.nat0 (gcd &a (+ &q)) = convert.into.nat0 (gcd (+ &q) (&a %. &q)).
  {
    let proof rec
      : Nat0.gcd (convert.into.nat0 &a) (convert.into.nat0 (+ &q))
        = Nat0.gcd (convert.into.nat0 (+ &q)) (convert.into.nat0 &a %. Nat.Fast.convert.into.nat &q)%n0
      := Nat0.gcd.recurrence (convert.into.nat0 &a) (Nat.Fast.convert.into.nat &q).
    leibniz (conversion.gcd &a (+ &q)), (conversion.gcd (+ &q) (&a %. &q)),
      (conversion.modulo &a &q) in |- *.
    ipso &rec.
  }
  ipso (conversion.injectivity &f).
Qed.

(* gcd.divisibility *)
Theorem divisibility
  : forall (a : Bin0) (b : Bin0), Divides (gcd a b) a /\ Divides (gcd a b) b.
Proof.
  intros a b.
  let proof s := Nat0.gcd.divisibility (convert.into.nat0 &b) (convert.into.nat0 &a).
  leibniz <- (conversion.gcd &a &b) in &s.
  match &s with | of_a of_b end.
  divide et impera.
  -
    ipso (modus aequans (conversion.divisibility (gcd &a &b) &a), &of_a).
  -
    ipso (modus aequans (conversion.divisibility (gcd &a &b) &b), &of_b).
Qed.

(* gcd.universality *)
Theorem universality
  : forall (a : Bin0) (b : Bin0) (d : Bin0),
      Divides d a -> Divides d b -> Divides d (gcd a b).
Proof.
  intros a b d ha hb.
  let proof u := Nat0.gcd.universality
    (convert.into.nat0 &b) (convert.into.nat0 &a) (convert.into.nat0 &d)
    (modus aequans (conversion.divisibility &d &a), &ha)
    (modus aequans (conversion.divisibility &d &b), &hb).
  leibniz <- (conversion.gcd &a &b) in &u.
  ipso (modus aequans (conversion.divisibility &d (gcd &a &b)), &u).
Qed.

(* gcd.commutativity *)
Theorem commutativity
  : forall (a : Bin0) (b : Bin0), gcd a b = gcd b a.
Proof.
  intros a b.
  lemma f : convert.into.nat0 (gcd &a &b) = convert.into.nat0 (gcd &b &a).
  {
    leibniz (conversion.gcd &a &b), (conversion.gcd &b &a) in |- *.
    ipso (Nat0.gcd.commutativity (convert.into.nat0 &a) (convert.into.nat0 &b)).
  }
  ipso (conversion.injectivity &f).
Qed.

End gcd. (* gcd *)

Module narrowing. (* narrowing *)

Module base. (* narrowing.base *)

(* narrowing.base.retraction *)
Theorem retraction
  : forall (p : Nat.Fast), convert.into.b (+ p) = Some p.
Proof.
  intro p.
  simpl convert.into.b in |- *.
  quod idem est.
Qed.

(* narrowing.base.specification *)
Theorem specification
  : forall (n : Bin0) (p : Nat.Fast), convert.into.b n = Some p <-> n = + p.
Proof.
  intros n p.
  divide et impera.
  -
    intro e.
    match n with | | q end.
    +
      simpl convert.into.b in &e.
      ex &e quodlibet.
    +
      simpl convert.into.b in &e.
      let proof f := Option.some.injectivity &e.
      leibniz &f in |- *.
      quod idem est.
  -
    intro e.
    leibniz &e in |- *.
    ipso (narrowing.base.retraction &p).
Qed.

(* narrowing.base.failure *)
Theorem failure
  : forall (n : Bin0), convert.into.b n = None <-> n = 0.
Proof.
  intro n.
  divide et impera.
  -
    intro e.
    match n with | | q end.
    +
      quod idem est.
    +
      simpl convert.into.b in &e.
      ex &e quodlibet.
  -
    intro e.
    leibniz &e in |- *.
    simpl convert.into.b in |- *.
    quod idem est.
Qed.

End base. (* narrowing.base *)

End narrowing. (* narrowing *)

Module halving. (* halving *)

(* halving.retraction *)
Theorem retraction
  : forall (bit : Bool) (n : Bin0), halve (append_bit bit n) = n.
Proof.
  intros bit n.
  match n with | | p end; match bit with | | end; simpl in |- *; quod idem est.
Qed.

End halving. (* halving *)

Module appending. (* appending *)

Module distributivity. (* appending.distributivity *)

Module over. (* appending.distributivity.over *)

(* appending.distributivity.over.conjunction *)
Theorem conjunction
  : forall (b : Bool) (c : Bool) (m : Bin0) (n : Bin0),
      append_bit (b && c)%bool (m && n) = append_bit b m && append_bit c n.
Proof.
  intros b c m n.
  match m with | | p end; match n with | | q end; match b with | | end;
    match c with | | end; simpl in |- *; quod idem est.
Qed.

(* appending.distributivity.over.disjunction *)
Theorem disjunction
  : forall (b : Bool) (c : Bool) (m : Bin0) (n : Bin0),
      append_bit (b || c)%bool (m || n) = append_bit b m || append_bit c n.
Proof.
  intros b c m n.
  match m with | | p end; match n with | | q end; match b with | | end;
    match c with | | end; simpl in |- *; quod idem est.
Qed.

(* appending.distributivity.over.sejunction *)
Theorem sejunction
  : forall (b : Bool) (c : Bool) (m : Bin0) (n : Bin0),
      append_bit (b ^^ c)%bool (m ^^ n) = append_bit b m ^^ append_bit c n.
Proof.
  intros b c m n.
  match m with | | p end; match n with | | q end; match b with | | end;
    match c with | | end; simpl in |- *; quod idem est.
Qed.

End over. (* appending.distributivity.over *)

End distributivity. (* appending.distributivity *)

End appending. (* appending *)

Module conjunction. (* conjunction *)

(* conjunction.annihilation *)
Theorem annihilation
  : forall (n : Bin0), (0 && n = 0) /\ (n && 0 = 0).
Proof.
  intro n.
  divide et impera.
  -
    simpl in |- *.
    quod idem est.
  -
    match n with | | p end; simpl in |- *; quod idem est.
Qed.

(* conjunction.commutativity *)
Theorem commutativity
  : forall (m : Bin0) (n : Bin0), m && n = n && m.
Proof.
  intro m.
  match m with | | b m' by IH end per Bin0.induction.
  -
    intro n.
    match n with | | q end; simpl in |- *; quod idem est.
  -
    intro n.
    match n with | | c n' by _ end per Bin0.induction.
    +
      let proof a := conjunction.annihilation (append_bit &b &m').
      match &a with | l r end.
      leibniz &r, &l in |- *.
      quod idem est.
    +
      leibniz <- (appending.distributivity.over.conjunction &b &c &m' &n'),
              <- (appending.distributivity.over.conjunction &c &b &n' &m') in |- *.
      leibniz (&IH &n'), (Bool.conjunction.commutativity &b &c) in |- *.
      quod idem est.
Qed.

(* conjunction.associativity *)
Theorem associativity
  : forall (m : Bin0) (n : Bin0) (o : Bin0),
      (m && n) && o = m && (n && o).
Proof.
  intro m.
  match m with | | b m' by IH end per Bin0.induction.
  -
    intros n o.
    simpl in |- *.
    quod idem est.
  -
    intros n o.
    match n with | | c n' by _ end per Bin0.induction.
    +
      let proof a := conjunction.annihilation (append_bit &b &m').
      match &a with | l r end.
      leibniz &r in |- *.
      simpl in |- *.
      leibniz &r in |- *.
      quod idem est.
    +
      match o with | | d o' by _ end per Bin0.induction.
      *
        let proof a := conjunction.annihilation (append_bit &b &m' && append_bit &c &n').
        let proof a' := conjunction.annihilation (append_bit &c &n').
        let proof a'' := conjunction.annihilation (append_bit &b &m').
        match &a with | l r end.
        match &a' with | l' r' end.
        match &a'' with | l'' r'' end.
        leibniz &r, &r', &r'' in |- *.
        quod idem est.
      *
        leibniz <- (appending.distributivity.over.conjunction &b &c &m' &n'),
                <- (appending.distributivity.over.conjunction (&b && &c)%bool &d (&m' && &n') &o'),
                <- (appending.distributivity.over.conjunction &c &d &n' &o'),
                <- (appending.distributivity.over.conjunction &b (&c && &d)%bool &m' (&n' && &o'))
          in |- *.
        leibniz (&IH &n' &o'), (Bool.conjunction.associativity &b &c &d) in |- *.
        quod idem est.
Qed.

(* conjunction.idempotence *)
Theorem idempotence
  : forall (n : Bin0), n && n = n.
Proof.
  intro n.
  match n with | | b n' by IH end per Bin0.induction.
  -
    simpl in |- *.
    quod idem est.
  -
    leibniz <- (appending.distributivity.over.conjunction &b &b &n' &n') in |- *.
    leibniz &IH in |- *.
    match b with | | end; simpl in |- *; quod idem est.
Qed.

End conjunction. (* conjunction *)

Module disjunction. (* disjunction *)

(* disjunction.identity *)
Theorem identity
  : forall (n : Bin0), (0 || n = n) /\ (n || 0 = n).
Proof.
  intro n.
  divide et impera.
  -
    simpl in |- *.
    quod idem est.
  -
    match n with | | p end; simpl in |- *; quod idem est.
Qed.

(* disjunction.commutativity *)
Theorem commutativity
  : forall (m : Bin0) (n : Bin0), m || n = n || m.
Proof.
  intro m.
  match m with | | b m' by IH end per Bin0.induction.
  -
    intro n.
    match n with | | q end; simpl in |- *; quod idem est.
  -
    intro n.
    match n with | | c n' by _ end per Bin0.induction.
    +
      let proof i := disjunction.identity (append_bit &b &m').
      match &i with | l r end.
      leibniz &r, &l in |- *.
      quod idem est.
    +
      leibniz <- (appending.distributivity.over.disjunction &b &c &m' &n'),
              <- (appending.distributivity.over.disjunction &c &b &n' &m') in |- *.
      leibniz (&IH &n'), (Bool.disjunction.commutativity &b &c) in |- *.
      quod idem est.
Qed.

(* disjunction.associativity *)
Theorem associativity
  : forall (m : Bin0) (n : Bin0) (o : Bin0),
      (m || n) || o = m || (n || o).
Proof.
  intro m.
  match m with | | b m' by IH end per Bin0.induction.
  -
    intros n o.
    simpl in |- *.
    quod idem est.
  -
    intros n o.
    match n with | | c n' by _ end per Bin0.induction.
    +
      let proof i := disjunction.identity (append_bit &b &m').
      match &i with | l r end.
      leibniz &r in |- *.
      simpl in |- *.
      quod idem est.
    +
      match o with | | d o' by _ end per Bin0.induction.
      *
        let proof i := disjunction.identity (append_bit &b &m' || append_bit &c &n').
        let proof i' := disjunction.identity (append_bit &c &n').
        match &i with | l r end.
        match &i' with | l' r' end.
        leibniz &r, &r' in |- *.
        quod idem est.
      *
        leibniz <- (appending.distributivity.over.disjunction &b &c &m' &n'),
                <- (appending.distributivity.over.disjunction (&b || &c)%bool &d (&m' || &n') &o'),
                <- (appending.distributivity.over.disjunction &c &d &n' &o'),
                <- (appending.distributivity.over.disjunction &b (&c || &d)%bool &m' (&n' || &o'))
          in |- *.
        leibniz (&IH &n' &o'), (Bool.disjunction.associativity &b &c &d) in |- *.
        quod idem est.
Qed.

(* disjunction.idempotence *)
Theorem idempotence
  : forall (n : Bin0), n || n = n.
Proof.
  intro n.
  match n with | | b n' by IH end per Bin0.induction.
  -
    simpl in |- *.
    quod idem est.
  -
    leibniz <- (appending.distributivity.over.disjunction &b &b &n' &n') in |- *.
    leibniz &IH in |- *.
    match b with | | end; simpl in |- *; quod idem est.
Qed.

End disjunction. (* disjunction *)

Module sejunction. (* sejunction *)

(* sejunction.identity *)
Theorem identity
  : forall (n : Bin0), (0 ^^ n = n) /\ (n ^^ 0 = n).
Proof.
  intro n.
  divide et impera.
  -
    simpl in |- *.
    quod idem est.
  -
    match n with | | p end; simpl in |- *; quod idem est.
Qed.

(* sejunction.commutativity *)
Theorem commutativity
  : forall (m : Bin0) (n : Bin0), m ^^ n = n ^^ m.
Proof.
  intro m.
  match m with | | b m' by IH end per Bin0.induction.
  -
    intro n.
    match n with | | q end; simpl in |- *; quod idem est.
  -
    intro n.
    match n with | | c n' by _ end per Bin0.induction.
    +
      let proof i := sejunction.identity (append_bit &b &m').
      match &i with | l r end.
      leibniz &r, &l in |- *.
      quod idem est.
    +
      leibniz <- (appending.distributivity.over.sejunction &b &c &m' &n'),
              <- (appending.distributivity.over.sejunction &c &b &n' &m') in |- *.
      leibniz (&IH &n'), (Bool.sejunction.commutativity &b &c) in |- *.
      quod idem est.
Qed.

(* sejunction.associativity *)
Theorem associativity
  : forall (m : Bin0) (n : Bin0) (o : Bin0),
      (m ^^ n) ^^ o = m ^^ (n ^^ o).
Proof.
  intro m.
  match m with | | b m' by IH end per Bin0.induction.
  -
    intros n o.
    simpl in |- *.
    quod idem est.
  -
    intros n o.
    match n with | | c n' by _ end per Bin0.induction.
    +
      let proof i := sejunction.identity (append_bit &b &m').
      match &i with | l r end.
      leibniz &r in |- *.
      simpl in |- *.
      quod idem est.
    +
      match o with | | d o' by _ end per Bin0.induction.
      *
        let proof i := sejunction.identity (append_bit &b &m' ^^ append_bit &c &n').
        let proof i' := sejunction.identity (append_bit &c &n').
        match &i with | l r end.
        match &i' with | l' r' end.
        leibniz &r, &r' in |- *.
        quod idem est.
      *
        leibniz <- (appending.distributivity.over.sejunction &b &c &m' &n'),
                <- (appending.distributivity.over.sejunction (&b ^^ &c)%bool &d (&m' ^^ &n') &o'),
                <- (appending.distributivity.over.sejunction &c &d &n' &o'),
                <- (appending.distributivity.over.sejunction &b (&c ^^ &d)%bool &m' (&n' ^^ &o'))
          in |- *.
        leibniz (&IH &n' &o'), (Bool.sejunction.associativity &b &c &d) in |- *.
        quod idem est.
Qed.

(* sejunction.irreflexivity *)
Theorem irreflexivity
  : forall (n : Bin0), n ^^ n = 0.
Proof.
  intro n.
  match n with | | b n' by IH end per Bin0.induction.
  -
    simpl in |- *.
    quod idem est.
  -
    leibniz <- (appending.distributivity.over.sejunction &b &b &n' &n') in |- *.
    leibniz &IH, (Bool.sejunction.irreflexivity &b) in |- *.
    simpl in |- *.
    quod idem est.
Qed.

(* [Group.inverse] for [^^], whose inverse is the identity: both of its sides
 * are [irreflexivity], as in [Bool.sejunction.inverse].
 *)
(* sejunction.inverse *)
Theorem inverse
  : forall (n : Bin0), (n ^^ n = 0) /\ (n ^^ n = 0).
Proof.
  intros n.
  divide et impera; ipso (sejunction.irreflexivity n).
Qed.

End sejunction. (* sejunction *)

Module shift. (* shift *)

(* shift.retraction *)
Theorem retraction
  : forall (n : Bin0) (k : Nat0), shift_right (shift_left n k) k = n.
Proof.
  intros n k.
  match k with | | k' end.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl shift_left, shift_right in |- *.
    match k' with | | k'' by IH end per Nat.induction.
    +
      simpl in |- *.
      leibniz (halving.retraction false &n) in |- *.
      quod idem est.
    +
      simpl in |- *.
      leibniz (halving.retraction false (shift_left_nat &n &k'')) in |- *.
      ipso &IH.
Qed.

Module left. (* shift.left *)

(* shift.left.doubling *)
Theorem doubling : forall (n : Bin0), shift_left n 1%n0 = (+ 10%nat_fast) * n.
Proof.
  intros n.
  match &n with | Zero | Positive p end; simpl in |- *; quod idem est.
Qed.

(* shift.left.successor *)
Theorem successor
  : forall (n : Bin0) (k : Nat),
      shift_left n (Nat0.Positive (Nat.Successor k))
      = shift_left ((+ 10%nat_fast) * n) (Nat0.Positive k).
Proof.
  intros n k.
  simpl shift_left in |- *.
  match k with | One | Successor (k' by IH) end per Nat.induction.
  - lemma once : append_bit false &n = shift_left &n 1%n0.
    {
      simpl in |- *.
      quod idem est.
    }
    simpl shift_left_nat in |- *.
    leibniz &once, (shift.left.doubling &n) in |- *.
    quod idem est.
  - lemma left
      : shift_left_nat &n (Nat.Successor (Nat.Successor &k'))
        = append_bit false (shift_left_nat &n (Nat.Successor &k')).
    {
      simpl in |- *.
      quod idem est.
    }
    lemma right
      : shift_left_nat ((+ 10%nat_fast) * &n) (Nat.Successor &k')
        = append_bit false (shift_left_nat ((+ 10%nat_fast) * &n) &k').
    {
      simpl in |- *.
      quod idem est.
    }
    leibniz &left, &right, &IH in |- *.
    quod idem est.
Qed.

(* shift.left.multiplication *)
Theorem multiplication
  : forall (n : Bin0) (k : Nat0), shift_left n k = n * shift_left (+ Nat.Fast.Unity) k.
Proof.
  intros n k.
  lemma facto : convert.into.nat0 (shift_left &n &k) = convert.into.nat0 (&n * shift_left (+ Nat.Fast.Unity) &k).
  {
    lemma one : convert.into.nat0 (+ Nat.Fast.Unity) = 1%n0.
    {
      simpl in |- *.
      quod idem est.
    }
    match (Nat0.multiplication.identity (Nat0.Positive (Nat.Successor Nat.One) ^ &k)%n0)
    with | unit _ end.
    leibniz
      (conversion.left.shift &n &k),
      (conversion.multiplication &n (shift_left (+ Nat.Fast.Unity) &k)),
      (conversion.left.shift (+ Nat.Fast.Unity) &k),
      &one,
      &unit
      in |- *.
    quod idem est.
  }
  ipso (conversion.injectivity &facto).
Qed.

End left. (* shift.left *)

Module right. (* shift.right *)

(* shift.right.successor *)
Theorem successor
  : forall (n : Bin0) (i : Nat0),
      shift_right n (Nat0.inc i) = shift_right (halve n) i.
Proof.
  intros n i.
  match i with | | k end.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    quod idem est.
Qed.

(* shift.right.quotient *)
Theorem quotient
  : forall (n : Bin0) (k : Nat.Fast),
      shift_right n (Nat.Fast.convert.into.nat k) = n /. (10 ^ k)%nat_fast.
Proof.
  intros n k.
  lemma power : Nat.Fast.convert.into.nat (10 ^ &k)%nat_fast = (Nat.Successor Nat.One ^ Nat.Fast.convert.into.nat &k)%n.
  {
    leibniz (Nat.Fast.conversion.exponentiation 10%nat_fast &k) in |- *.
    simpl in |- *.
    quod idem est.
  }
  lemma f
    : convert.into.nat0 (shift_right &n (Nat.Fast.convert.into.nat &k))
      = convert.into.nat0 (&n /. (10 ^ &k)%nat_fast).
  {
    leibniz (conversion.right.shift &n (Nat.Fast.convert.into.nat &k)), (conversion.division &n (10 ^ &k)%nat_fast),
      &power in |- *.
    quod idem est.
  }
  ipso (conversion.injectivity &f).
Qed.

End right. (* shift.right *)

End shift. (* shift *)

Module bit. (* bit *)

(* bit.absence *)
Theorem absence
  : forall (i : Nat0), test_bit 0 i = false.
Proof.
  intro i.
  simpl test_bit, shift_right in |- *.
  match i with | | k end.
  -
    quod idem est.
  -
    match k with | | k' by IH end per Nat.induction.
    +
      simpl in |- *.
      quod idem est.
    +
      simpl in |- *.
      ipso &IH.
Qed.

(* bit.parity *)
Theorem parity
  : forall (bit : Bool) (n : Bin0),
      test_bit (append_bit bit n) Nat0.Zero = bit.
Proof.
  intros bit n.
  simpl test_bit, shift_right in |- *.
  match n with | | p end; match bit with | | end; simpl in |- *; quod idem est.
Qed.

(* bit.successor *)
Theorem successor
  : forall (bit : Bool) (n : Bin0) (i : Nat0),
      test_bit (append_bit bit n) (Nat0.inc i) = test_bit n i.
Proof.
  intros bit n i.
  simpl test_bit in |- *.
  leibniz (shift.right.successor (append_bit &bit &n) &i) in |- *.
  leibniz (halving.retraction &bit &n) in |- *.
  quod idem est.
Qed.

End bit. (* bit *)

Module dec. (* dec *)

(* The step of [Nat.Fast.twice_with_carry] at one digit, in four shapes, since
 * [convert.from.dec] adds no term for a digit 0: [u] and [o] are the
 * carries out and in, [k] the digit read and [v] the digit written.
 *)
Module step. (* dec.step *)

(* dec.step.both *)
Lemma both
  : forall (a : Bin0) (u : Bin0) (v : Bin0) (k : Bin0) (o : Bin0),
      u * (+ 1010%nat_fast) + v = k * (+ 10%nat_fast) + o ->
      (a * (+ 10%nat_fast) + u) * (+ 1010%nat_fast) + v = (a * (+ 1010%nat_fast) + k) * (+ 10%nat_fast) + o.
Proof.
  intros a u v k o h.
  match (multiplication.distributivity.over.addition (+ 1010%nat_fast) (a * (+ 10%nat_fast)) &u)
  with | _ left end.
  match (multiplication.distributivity.over.addition (+ 10%nat_fast) (a * (+ 1010%nat_fast)) &k)
  with | _ right end.
  leibniz
    &left,
    (addition.associativity ((a * (+ 10%nat_fast)) * (+ 1010%nat_fast)) (u * (+ 1010%nat_fast)) v),
    &h,
    &right,
    (addition.associativity ((a * (+ 1010%nat_fast)) * (+ 10%nat_fast)) (k * (+ 10%nat_fast)) o),
    (multiplication.associativity a (+ 10%nat_fast) (+ 1010%nat_fast)),
    (multiplication.associativity a (+ 1010%nat_fast) (+ 10%nat_fast))
    in |- *.
  ipso (Identity.reflexivity _).
Qed.

(* dec.step.read *)
Lemma read
  : forall (a : Bin0) (u : Bin0) (k : Bin0) (o : Bin0),
      u * (+ 1010%nat_fast) = k * (+ 10%nat_fast) + o ->
      (a * (+ 10%nat_fast) + u) * (+ 1010%nat_fast) = (a * (+ 1010%nat_fast) + k) * (+ 10%nat_fast) + o.
Proof.
  intros a u k o h.
  match (multiplication.distributivity.over.addition (+ 1010%nat_fast) (a * (+ 10%nat_fast)) &u)
  with | _ left end.
  match (multiplication.distributivity.over.addition (+ 10%nat_fast) (a * (+ 1010%nat_fast)) &k)
  with | _ right end.
  leibniz
    &left,
    &h,
    &right,
    (addition.associativity ((a * (+ 1010%nat_fast)) * (+ 10%nat_fast)) (k * (+ 10%nat_fast)) o),
    (multiplication.associativity a (+ 10%nat_fast) (+ 1010%nat_fast)),
    (multiplication.associativity a (+ 1010%nat_fast) (+ 10%nat_fast))
    in |- *.
  ipso (Identity.reflexivity _).
Qed.

(* dec.step.written *)
Lemma written
  : forall (a : Bin0) (u : Bin0) (v : Bin0) (o : Bin0),
      u * (+ 1010%nat_fast) + v = o ->
      (a * (+ 10%nat_fast) + u) * (+ 1010%nat_fast) + v = (a * (+ 1010%nat_fast)) * (+ 10%nat_fast) + o.
Proof.
  intros a u v o h.
  match (multiplication.distributivity.over.addition (+ 1010%nat_fast) (a * (+ 10%nat_fast)) &u)
  with | _ left end.
  leibniz
    &left,
    (addition.associativity ((a * (+ 10%nat_fast)) * (+ 1010%nat_fast)) (u * (+ 1010%nat_fast)) v),
    &h,
    (multiplication.associativity a (+ 10%nat_fast) (+ 1010%nat_fast)),
    (multiplication.associativity a (+ 1010%nat_fast) (+ 10%nat_fast))
    in |- *.
  ipso (Identity.reflexivity _).
Qed.

(* dec.step.neither *)
Lemma neither
  : forall (a : Bin0) (u : Bin0) (o : Bin0),
      u * (+ 1010%nat_fast) = o ->
      (a * (+ 10%nat_fast) + u) * (+ 1010%nat_fast) = (a * (+ 1010%nat_fast)) * (+ 10%nat_fast) + o.
Proof.
  intros a u o h.
  match (multiplication.distributivity.over.addition (+ 1010%nat_fast) (a * (+ 10%nat_fast)) &u)
  with | _ left end.
  leibniz
    &left,
    &h,
    (multiplication.associativity a (+ 10%nat_fast) (+ 1010%nat_fast)),
    (multiplication.associativity a (+ 1010%nat_fast) (+ 10%nat_fast))
    in |- *.
  ipso (Identity.reflexivity _).
Qed.

End step. (* dec.step *)

(* [Nat.Fast.twice_with_carry c d] read after the digits [a] stands for is twice [d]
 * read after them, plus [c]: the carry it returns goes in front.
 *)
(* dec.doubling *)
Lemma doubling
  : forall (c : Bool) (d : Literal.DEC.Unsigned) (a : Bin0),
      convert.from.dec
        (a * (+ 10%nat_fast)
          + match Product.first (Nat.Fast.twice_with_carry c d) with
            | true  => (+ 1%nat_fast)
            | false => 0
            end)
        (Product.second (Nat.Fast.twice_with_carry c d))
      = convert.from.dec a d * (+ 10%nat_fast) + match c with | true => (+ 1%nat_fast) | false => 0 end.
Proof.
  intros c d.
  match &d with
  | | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
    | d' by IH | d' by IH | d' by IH | d' by IH | d' by IH
  end per Literal.DEC.Unsigned.induction.
  - intro a.
    simpl in |- *.
    quod idem est.
  - intro a.
    simpl in |- *.
    match (Nat.Fast.twice_with_carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.written a 0 (+ 1%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.neither a 0 0 (Identity.reflexivity _))).
  - intro a.
    simpl in |- *.
    match (Nat.Fast.twice_with_carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 1%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.both a 0 (+ 11%nat_fast) (+ 1%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 1%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.both a 0 (+ 10%nat_fast) (+ 1%nat_fast) 0 (Identity.reflexivity _))).
  - intro a.
    simpl in |- *.
    match (Nat.Fast.twice_with_carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 10%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.both a 0 (+ 101%nat_fast) (+ 10%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 10%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.both a 0 (+ 100%nat_fast) (+ 10%nat_fast) 0 (Identity.reflexivity _))).
  - intro a.
    simpl in |- *.
    match (Nat.Fast.twice_with_carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 11%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.both a 0 (+ 111%nat_fast) (+ 11%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 11%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.both a 0 (+ 110%nat_fast) (+ 11%nat_fast) 0 (Identity.reflexivity _))).
  - intro a.
    simpl in |- *.
    match (Nat.Fast.twice_with_carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 100%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.both a 0 (+ 1001%nat_fast) (+ 100%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 100%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.both a 0 (+ 1000%nat_fast) (+ 100%nat_fast) 0 (Identity.reflexivity _))).
  - intro a.
    simpl in |- *.
    match (Nat.Fast.twice_with_carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 101%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.both a (+ 1%nat_fast) (+ 1%nat_fast) (+ 101%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 101%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.read a (+ 1%nat_fast) (+ 101%nat_fast) 0 (Identity.reflexivity _))).
  - intro a.
    simpl in |- *.
    match (Nat.Fast.twice_with_carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 110%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.both a (+ 1%nat_fast) (+ 11%nat_fast) (+ 110%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 110%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.both a (+ 1%nat_fast) (+ 10%nat_fast) (+ 110%nat_fast) 0 (Identity.reflexivity _))).
  - intro a.
    simpl in |- *.
    match (Nat.Fast.twice_with_carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 111%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.both a (+ 1%nat_fast) (+ 101%nat_fast) (+ 111%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 111%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.both a (+ 1%nat_fast) (+ 100%nat_fast) (+ 111%nat_fast) 0 (Identity.reflexivity _))).
  - intro a.
    simpl in |- *.
    match (Nat.Fast.twice_with_carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 1000%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.both a (+ 1%nat_fast) (+ 111%nat_fast) (+ 1000%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 1000%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.both a (+ 1%nat_fast) (+ 110%nat_fast) (+ 1000%nat_fast) 0 (Identity.reflexivity _))).
  - intro a.
    simpl in |- *.
    match (Nat.Fast.twice_with_carry &c &d') with | o e end.
    simpl in &IH |- *.
    match &o with | | end; simpl in |- *.
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 1001%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.both a (+ 1%nat_fast) (+ 1001%nat_fast) (+ 1001%nat_fast) (+ 1%nat_fast) (Identity.reflexivity _))).
    + leibniz <- (&IH (a * (+ 1010%nat_fast) + (+ 1001%nat_fast))) in |- *.
      ipso
        (congru (fun (n : Bin0) . convert.from.dec n &e),
          (dec.step.both a (+ 1%nat_fast) (+ 1000%nat_fast) (+ 1001%nat_fast) 0 (Identity.reflexivity _))).
Qed.

(* Reading back the digits [convert.into.dec] writes gives the number. *)
(* dec.section *)
Theorem section : forall (n : Bin0), convert.from.dec 0 (convert.into.dec n) = n.
Proof.
  intro n.
  match &n with | | p end.
  - simpl in |- *.
    quod idem est.
  - match &p with | | p' by IH | p' by IH end per Nat.Fast.induction.
    + simpl in |- *.
      quod idem est.
    + simpl in &IH |- *.
      let proof twice := dec.doubling false (Nat.Fast.convert.into.dec &p') 0.
      match (Nat.Fast.twice_with_carry false (Nat.Fast.convert.into.dec &p')) with | o e end.
      leibniz &IH in &twice.
      match &o with | | end; simpl in &twice |- *.
      * leibniz &twice, (Nat.Fast.multiplication.commutativity &p' 10%nat_fast) in |- *.
        simpl in |- *.
        quod idem est.
      * leibniz &twice, (Nat.Fast.multiplication.commutativity &p' 10%nat_fast) in |- *.
        simpl in |- *.
        quod idem est.
    + simpl in &IH |- *.
      let proof twice := dec.doubling true (Nat.Fast.convert.into.dec &p') 0.
      match (Nat.Fast.twice_with_carry true (Nat.Fast.convert.into.dec &p')) with | o e end.
      leibniz &IH in &twice.
      match &o with | | end; simpl in &twice |- *.
      * leibniz &twice, (Nat.Fast.multiplication.commutativity &p' 10%nat_fast) in |- *.
        ipso (Identity.reflexivity (Positive (&p' :: 1)%nat_fast)).
      * leibniz &twice, (Nat.Fast.multiplication.commutativity &p' 10%nat_fast) in |- *.
        ipso (Identity.reflexivity (Positive (&p' :: 1)%nat_fast)).
Qed.

End dec. (* dec *)

End Bin0. (* Bin0 *)

Abbreviation Bin0 := Bin0.T.

Export (notations) Bin0.

(* A number of the type is written in binary digits under its scope,
 * [1011%b0] for eleven, and a closed one prints that way; a literal with any
 * other digit is refused. It is also written in decimal digits under the
 * decimal scope, [11%b0_decimal] for the same eleven. The binary notation is
 * declared again last, so a closed number prints in binary unless the
 * decimal scope is open.
 *)
Number Notation Bin0.T Bin0.convert.from.numeral Bin0.convert.into.numeral
  : jw_bin0_scope.
Number Notation Bin0.T Bin0.convert.from.dec_numeral Bin0.convert.into.dec_numeral
  : jw_bin0_decimal_scope.
Number Notation Bin0.T Bin0.convert.from.numeral Bin0.convert.into.numeral
  : jw_bin0_scope.

(* A [Nat.Fast] stands wherever a [Bin0] is expected, read as its
 * [Positive], and the conversion is printed where it happened.
 *)
Coercion Bin0.Positive : Nat.Fast >-> Bin0.
Add Printing Coercion Bin0.Positive.

Existing Instance Bin0.Bin0_ordered.

Instance Bin0_less_than_well_founded
  : WF (<)%b0 :=
  {| WF.accessibility := Bin0.order.strict.wellfoundedness |}.

Instance Bin0_add_monoid
  : Monoid Bin0.add Bin0.Zero := {|
    Monoid.semigroup :=
      {| Semi.Group.associativity := Bin0.addition.associativity |}
  ; Monoid.identity := Bin0.addition.identity
  |}.

Instance Bin0_add_cancellative
  : Cancellative Bin0.add := {|
    Cancellative.cancellativity := Bin0.addition.cancellativity
  |}.

Instance Bin0_mul_monoid
  : Monoid Bin0.mul Nat.Fast.Unity := {|
    Monoid.semigroup := {|
      Semi.Group.associativity := Bin0.multiplication.associativity |}
  ; Monoid.identity := Bin0.multiplication.identity |}.

Instance Bin0_add_commutative
  : Commutative Bin0.add := {|
      Commutative.commutativity := Bin0.addition.commutativity
  |}.

Instance Bin0_add_abelian_monoid
  : Monoid.Abelian Bin0.add Bin0.Zero :=
  {| Monoid.Abelian.monoid      := Bin0_add_monoid
   ; Monoid.Abelian.commutative := Bin0_add_commutative |}.

Instance Bin0_mul_commutative
  : Commutative Bin0.mul := {|
    Commutative.commutativity := Bin0.multiplication.commutativity
  |}.

Instance Bin0_min_semigroup
  : Semi.Group Bin0.min :=
  {| Semi.Group.associativity := Ordered.minimum.associativity |}.

Instance Bin0_max_monoid
  : Monoid Bin0.max Bin0.Zero :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Ordered.maximum.associativity |}
   ; Monoid.identity := Bin0.maximum.identity |}.

Instance Bin0_min_commutative
  : Commutative Bin0.min :=
  {| Commutative.commutativity := Ordered.minimum.commutativity |}.

Instance Bin0_max_commutative
  : Commutative Bin0.max :=
  {| Commutative.commutativity := Ordered.maximum.commutativity |}.

Instance Bin0_semiring
  : Semi.Ring Bin0.add Bin0.Zero Bin0.mul
      Nat.Fast.Unity :=
  {| Semi.Ring.abelian_monoid := Bin0_add_abelian_monoid
   ; Semi.Ring.monoid         := Bin0_mul_monoid
   ; Semi.Ring.distributivity := Bin0.multiplication.distributivity.over.addition
   ; Semi.Ring.annihilation   := Bin0.multiplication.annihilation |}.

Instance Bin0_conical_semiring
  : Semi.Ring.Conical Bin0.add Bin0.Zero Bin0.mul
      Nat.Fast.Unity :=
  {| Semi.Ring.Conical.semiring   := Bin0_semiring
   ; Semi.Ring.Conical.conicality := Bin0.addition.conicality |}.

Instance Bin0_integral_semiring
  : Semi.Ring.Integral Bin0.add Bin0.Zero Bin0.mul
      Nat.Fast.Unity :=
  {| Semi.Ring.Integral.semiring    := Bin0_semiring
   ; Semi.Ring.Integral.integrality := Bin0.multiplication.integrality |}.

(* The bitwise operators, as [Bool] declares them. [&&] is a semigroup and no
 * more: [0] annihilates it, and its identity would need every bit set, which
 * no number of this type has. So there is no [Ring] here as [Bool] has.
 *)
Instance Bin0_and_semigroup
  : Semi.Group Bin0.and :=
  {| Semi.Group.associativity := Bin0.conjunction.associativity |}.

Instance Bin0_or_monoid
  : Monoid Bin0.or Bin0.Zero :=
  {| Monoid.semigroup      :=
      {| Semi.Group.associativity := Bin0.disjunction.associativity |}
   ; Monoid.identity       := Bin0.disjunction.identity |}.

Instance Bin0_xor_monoid
  : Monoid Bin0.xor Bin0.Zero :=
  {| Monoid.semigroup      :=
      {| Semi.Group.associativity := Bin0.sejunction.associativity |}
   ; Monoid.identity       := Bin0.sejunction.identity |}.

Instance Bin0_and_commutative
  : Commutative Bin0.and :=
  {| Commutative.commutativity := Bin0.conjunction.commutativity |}.

Instance Bin0_or_commutative
  : Commutative Bin0.or :=
  {| Commutative.commutativity := Bin0.disjunction.commutativity |}.

Instance Bin0_and_idempotent
  : Idempotent Bin0.and :=
  {| Idempotent.idempotence := Bin0.conjunction.idempotence |}.

Instance Bin0_or_idempotent
  : Idempotent Bin0.or :=
  {| Idempotent.idempotence := Bin0.disjunction.idempotence |}.

Instance Bin0_xor_commutative
  : Commutative Bin0.xor :=
  {| Commutative.commutativity := Bin0.sejunction.commutativity |}.

Instance Bin0_xor_group
  : Group Bin0.xor Bin0.Zero (fun (n : Bin0) . n) :=
  {| Group.monoid  := Bin0_xor_monoid
   ; Group.inverse := Bin0.sejunction.inverse |}.

Instance Bin0_xor_abelian_group
  : Group.Abelian Bin0.xor Bin0.Zero (fun (n : Bin0) . n) :=
  {| Group.Abelian.group       := Bin0_xor_group
   ; Group.Abelian.commutative := Bin0_xor_commutative |}.
