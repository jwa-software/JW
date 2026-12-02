(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.Cancellative.
From JW Require Import Algebra.Commutative.
From JW Require Import Algebra.Monoid.
From JW Require Import Algebra.Semi.Group.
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
From JW Require Import Types.Typeclass.Comparable.
From JW Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Module Bin. (* Bin *)

(* A positive number in binary, its leading bit innermost: [Unity] is 1,
 * [b :: 0] appends a 0 at the low end of [b] and [b :: 1] appends a 1, so
 * six, 110 in binary, is [(Unity :: 1) :: 0]. The leading bit is always 1, so
 * every positive number has exactly one term; [Nat0]'s counterpart [Bin0]
 * adds zero on top.
 *)
Inductive T : Type :=
  | Unity      : T
  | AppendZero : T -> T
  | AppendOne  : T -> T.

Abbreviation Bin := T.

(* At the level of the list's [::], so a chain is written [(b :: 1) :: 0]. *)
#[warnings="-postfix-notation-not-level-1"]
Notation "b :: 0" := (AppendZero b) (at level 60)
  : jw_bin_scope.
#[warnings="-postfix-notation-not-level-1"]
Notation "b :: 1" := (AppendOne b) (at level 60)
  : jw_bin_scope.

Local Open Scope jw_bin_scope.

Definition induction
  : forall (P : Bin -> Prop),
      P Unity ->
      (forall (b : Bin), P b -> P (b :: 0)) ->
      (forall (b : Bin), P b -> P (b :: 1)) ->
      forall (b : Bin), P b
  := fun (P : Bin -> Prop)
      (unity : P Unity)
      (append_zero : forall (b : Bin), P b -> P (b :: 0))
      (append_one : forall (b : Bin), P b -> P (b :: 1)) .
      fix go (b : Bin) : P b :=
        match b with
        | Unity   => unity
        | b' :: 0 => append_zero b' (go b')
        | b' :: 1 => append_one b' (go b')
        end.

(* [Bin -> Bin] *)
Fixpoint inc (b : Bin) : Bin :=
  match b with
  | Unity   => Unity :: 0
  | b' :: 0 => b' :: 1
  | b' :: 1 => (inc b') :: 0
  end.

Notation "++ b" := (inc b) (only parsing)
  : jw_bin_scope.

(* [b] with [bit] written after its lowest bit: [2b], or [2b + 1] when [bit]
 * is [true]. [Bin0] carries the same operation on its own type, and
 * takes its arguments in the same order.
 *)
(* [Bool -> Bin -> Bin] *)
Definition append_bit := fun (bit : Bool) (b : Bin) .
  match bit with
  | true  => b :: 1
  | false => b :: 0
  end.

(* [b] incremented when [bit] is [true] and left alone when it is [false]:
 * a carry added to a number, where [append_bit] writes a bit beside one.
 *)
(* [Bool -> Bin -> Bin] *)
Definition inc_if := fun (bit : Bool) (b : Bin) .
  match bit with
  | true  => inc b
  | false => b
  end.

(* Bit by bit from the least significant end, the carry passed on: [a + b]
 * when [carry] is [false], [a + b + 1] when it is [true]. Each bit is read
 * once, so a sum costs as many steps as the longer operand has bits.
 *
 * Every case is [append_bit <this bit> <the rest>], so each reads as the
 * arithmetic it stands for rather than as an entry in a table. The bit is
 * [carry] where the two bits taken from [a] and [b] sum to an even number,
 * and its negation where they sum to an odd one. The rest is what is left
 * to add, and takes a carry of its own wherever the column can reach two.
 *
 * The carry is threaded rather than dropped: [a + b + 1] is [inc (a + b)],
 * so the carried cases are redundant in principle, but [AppendOne] meeting [AppendOne]
 * would then call [inc] once per digit and a sum would cost the square of
 * its length instead of its length.
 *)
(* [Bool -> Bin -> Bin -> Bin] *)
Fixpoint add_with_carry (carry : Bool) (a : Bin) (b : Bin) : Bin :=
  match a, b with
  | Unity, Unity     => append_bit carry Unity
  | Unity, b' :: 0   => append_bit (Bool.negate carry) (inc_if carry b')
  | Unity, b' :: 1   => append_bit carry (inc b')
  | a' :: 0, Unity   => append_bit (Bool.negate carry) (inc_if carry a')
  | a' :: 0, b' :: 0 => append_bit carry (add_with_carry false a' b')
  | a' :: 0, b' :: 1 => append_bit (Bool.negate carry) (add_with_carry carry a' b')
  | a' :: 1, Unity   => append_bit carry (inc a')
  | a' :: 1, b' :: 0 => append_bit (Bool.negate carry) (add_with_carry carry a' b')
  | a' :: 1, b' :: 1 => append_bit carry (add_with_carry true a' b')
  end.

(* [Bin -> Bin -> Bin] *)
Definition add := fun (a : Bin) (b : Bin) . add_with_carry false a b.

Notation "a + b" := (add a b) (only parsing)
  : jw_bin_scope.

(* Shift and add: [2a * b] is [a * b] shifted, [(2a + 1) * b] adds [b]. *)
(* [Bin -> Bin -> Bin] *)
Fixpoint mul (a : Bin) (b : Bin) : Bin :=
  match a with
  | Unity   => b
  | a' :: 0 => (mul a' b) :: 0
  | a' :: 1 => add b ((mul a' b) :: 0)
  end.

Notation "a * b" := (mul a b) (only parsing)
  : jw_bin_scope.

(* [Bin -> Bin] *)
Definition square := fun (b : Bin) . b * b.

(* Squaring once per bit of the exponent: [a ^ 2n] squares [a ^ n] instead
 * of computing it twice, so a power costs as many steps as [n] has bits.
 *)
(* [Bin -> Bin -> Bin] *)
Fixpoint power (a : Bin) (n : Bin) : Bin :=
  match n with
  | Unity   => a
  | n' :: 0 => square (power a n')
  | n' :: 1 => a * square (power a n')
  end.

Notation "a ^ n" := (power a n) (only parsing)
  : jw_bin_scope.

Module Difference. (* Difference *)

(* Where [a] sits relative to [b], which is all [a - b] can report when only
 * positives exist: less, equal, or greater by this much. [Comparison] gives
 * the same three answers without the witness, so [compare] below is this type
 * with its payload forgotten.
 *)
Inductive T : Type :=
  | Less : T
  | Equal : T
  | Greater : Bin -> T.

Abbreviation Difference := T.

End Difference. (* Difference *)

Abbreviation Difference := Difference.T.

(* [2d] for a difference [d]. *)
(* [Difference -> Difference] *)
Definition append_zero_difference := fun (d : Difference) .
  match d with
  | Difference.Less      => Difference.Less
  | Difference.Equal     => Difference.Equal
  | Difference.Greater p => Difference.Greater (p :: 0)
  end.

(* [2d + 1]: from zero it reaches one. *)
(* [Difference -> Difference] *)
Definition append_one_difference := fun (d : Difference) .
  match d with
  | Difference.Less      => Difference.Less
  | Difference.Equal     => Difference.Greater Unity
  | Difference.Greater p => Difference.Greater (p :: 1)
  end.

(* [2d], or [2d + 1] when [bit] is [true]: the [Difference] counterpart of
 * [append_bit], and what lets one arm below answer for both borrows.
 *)
(* [Bool -> Difference -> Difference] *)
Definition append_bit_difference := fun (bit : Bool) (d : Difference) .
  match bit with
  | true  => append_one_difference d
  | false => append_zero_difference d
  end.

(* Bit by bit from the least significant end, the borrow passed on as
 * [add_with_carry] passes its carry: [a - b] when [borrow] is [false],
 * [a - b - 1] when it is [true].
 *
 * Seven of the nine cases answer for both borrows at once, in the shape
 * [append_bit_difference <this bit> <the rest>] that every case of
 * [add_with_carry] has. Two cannot. At [Unity] against [Unity] the answer is
 * [Equal] or [Less], and neither is a bit appended to anything. At [AppendOne]
 * against [Unity] the borrow decides whether the rest is [a'] or [a' - 1],
 * which are answers of different shapes rather than one answer under two
 * bits. Those two keep a [match borrow] of their own.
 *)
(* [Bool -> Bin -> Bin -> Difference] *)
Fixpoint difference_with_borrow (borrow : Bool) (a : Bin) (b : Bin) : Difference :=
  match a, b with
  | Unity, Unity     =>
      match borrow with
      | true  => Difference.Less
      | false => Difference.Equal
      end
  | Unity, _ :: 0    => Difference.Less
  | Unity, _ :: 1    => Difference.Less
  | a' :: 0, Unity   => append_bit_difference (Bool.negate borrow) (difference_with_borrow false a' Unity)
  | a' :: 0, b' :: 0 => append_bit_difference borrow (difference_with_borrow borrow a' b')
  | a' :: 0, b' :: 1 => append_bit_difference (Bool.negate borrow) (difference_with_borrow true a' b')
  | a' :: 1, Unity   =>
      match borrow with
      | true  => append_bit_difference true (difference_with_borrow false a' Unity)
      | false => Difference.Greater (a' :: 0)
      end
  | a' :: 1, b' :: 0 => append_bit_difference (Bool.negate borrow) (difference_with_borrow false a' b')
  | a' :: 1, b' :: 1 => append_bit_difference borrow (difference_with_borrow borrow a' b')
  end.

(* [Bin -> Bin -> Difference] *)
Definition diff := fun (a : Bin) (b : Bin) . difference_with_borrow false a b.

(* [Bin -> Bin -> Prop] *)
Definition LessThan := fun (a : Bin) (b : Bin) . forsome (k : Bin), a + k = b.

Notation "'(<)'" := LessThan (only parsing)
  : jw_bin_scope.

Notation "a < b" := (LessThan a b) (only parsing)
  : jw_bin_scope.

(* [Bin -> Bin -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : jw_bin_scope.

Notation "a <= b" := (LessThanOrEqualTo a b) (only parsing)
  : jw_bin_scope.

Notation "a > b" := (b < a) (only parsing)
  : jw_bin_scope.

Notation "a >= b" := (LessThanOrEqualTo b a) (only parsing)
  : jw_bin_scope.

(* [Bin -> Bin -> Comparison] *)
Definition compare := fun (a : Bin) (b : Bin) .
  match diff a b with
  | Difference.Less      => Comparison.Less
  | Difference.Equal     => Comparison.Equal
  | Difference.Greater _ => Comparison.Greater
  end.

(* [Bin -> Bin -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [Bin -> Bin -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [Bin -> Bin -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [Bin -> Bin -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [Bin -> Bin -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [Bin -> Bin -> Bin] *)
Abbreviation min := (Ordered.min compare).

(* [Bin -> Bin -> Bin] *)
Abbreviation max := (Ordered.max compare).

(* [a - b], [None] unless it is positive, as [Nat.sub] is. *)
(* [Bin -> Bin -> Option Bin] *)
Definition sub := fun (a : Bin) (b : Bin) .
  match diff a b with
  | Difference.Greater p => Some p
  | _                    => None
  end.

(* [Unity] where [sub] has nothing, as [Nat.saturating_sub] does. *)
(* [Bin -> Bin -> Bin] *)
Definition saturating_sub := fun (a : Bin) (b : Bin) .
  match sub a b with
  | Some k => k
  | None   => Unity
  end.

(* The digit [high] before [rest] when [carry] is set, [low] otherwise. *)
(* [Bool -> (Literal.DEC.Unsigned -> Literal.DEC.Unsigned)
 *   -> (Literal.DEC.Unsigned -> Literal.DEC.Unsigned)
 *   -> Literal.DEC.Unsigned -> Literal.DEC.Unsigned]
 *)
Definition select_digit :=
  fun (carry : Bool)
    (low : Literal.DEC.Unsigned -> Literal.DEC.Unsigned)
    (high : Literal.DEC.Unsigned -> Literal.DEC.Unsigned)
    (rest : Literal.DEC.Unsigned) .
    match carry with
    | true  => high rest
    | false => low rest
    end.

(* The carry out and the digits of twice [d] plus [carry], [d] the most
 * significant digit first: [carry] goes in at the lowest digit and each
 * digit passes its own carry up.
 *)
(* [Bool -> Literal.DEC.Unsigned -> Product Bool Literal.DEC.Unsigned] *)
Fixpoint double_dec (carry : Bool) (d : Literal.DEC.Unsigned) : Product Bool Literal.DEC.Unsigned :=
  match d with
  | Literal.DEC.Unsigned.End
    =>
      (carry, Literal.DEC.Unsigned.End)
  | Literal.DEC.Unsigned.Zero d'
    =>
      let r := double_dec carry d' in
      (false, select_digit (pi_1 r) Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.One (pi_2 r))
  | Literal.DEC.Unsigned.One d'
    =>
      let r := double_dec carry d' in
      (false, select_digit (pi_1 r) Literal.DEC.Unsigned.Two Literal.DEC.Unsigned.Three (pi_2 r))
  | Literal.DEC.Unsigned.Two d'
    =>
      let r := double_dec carry d' in
      (false, select_digit (pi_1 r) Literal.DEC.Unsigned.Four Literal.DEC.Unsigned.Five (pi_2 r))
  | Literal.DEC.Unsigned.Three d'
    =>
      let r := double_dec carry d' in
      (false, select_digit (pi_1 r) Literal.DEC.Unsigned.Six Literal.DEC.Unsigned.Seven (pi_2 r))
  | Literal.DEC.Unsigned.Four d'
    =>
      let r := double_dec carry d' in
      (false, select_digit (pi_1 r) Literal.DEC.Unsigned.Eight Literal.DEC.Unsigned.Nine (pi_2 r))
  | Literal.DEC.Unsigned.Five d'
    =>
      let r := double_dec carry d' in
      (true, select_digit (pi_1 r) Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.One (pi_2 r))
  | Literal.DEC.Unsigned.Six d'
    =>
      let r := double_dec carry d' in
      (true, select_digit (pi_1 r) Literal.DEC.Unsigned.Two Literal.DEC.Unsigned.Three (pi_2 r))
  | Literal.DEC.Unsigned.Seven d'
    =>
      let r := double_dec carry d' in
      (true, select_digit (pi_1 r) Literal.DEC.Unsigned.Four Literal.DEC.Unsigned.Five (pi_2 r))
  | Literal.DEC.Unsigned.Eight d'
    =>
      let r := double_dec carry d' in
      (true, select_digit (pi_1 r) Literal.DEC.Unsigned.Six Literal.DEC.Unsigned.Seven (pi_2 r))
  | Literal.DEC.Unsigned.Nine d'
    =>
      let r := double_dec carry d' in
      (true, select_digit (pi_1 r) Literal.DEC.Unsigned.Eight Literal.DEC.Unsigned.Nine (pi_2 r))
  end%prod.

Module convert. (* convert *)

Module into. (* convert.into *)

(* The digits of [b] written before [rest]. *)
(* [Bin -> Literal.DEC.Unsigned -> Literal.DEC.Unsigned] *)
Fixpoint digits (b : Bin) (rest : Literal.DEC.Unsigned) : Literal.DEC.Unsigned :=
  match b with
  | Unity   => Literal.DEC.Unsigned.One rest
  | b' :: 0 => digits b' (Literal.DEC.Unsigned.Zero rest)
  | b' :: 1 => digits b' (Literal.DEC.Unsigned.One rest)
  end.

(* [Bin -> Literal.Unsigned] *)
Definition numeral := fun (b : Bin) .
  Literal.Unsigned.DEC (convert.into.digits b Literal.DEC.Unsigned.End).

(* The decimal digits of [b], built bit by bit from the most significant: each
 * bit doubles the digits so far and adds itself, so no division is needed.
 *)
(* [Bin -> Literal.DEC.Unsigned] *)
Fixpoint dec (b : Bin) : Literal.DEC.Unsigned :=
  let grow := fun (r : Product Bool Literal.DEC.Unsigned) .
    (select_digit (pi_1 r) (fun (rest : Literal.DEC.Unsigned) . rest)
      Literal.DEC.Unsigned.One (pi_2 r))%prod in
  match b with
  | Unity   => Literal.DEC.Unsigned.One Literal.DEC.Unsigned.End
  | b' :: 0 => grow (double_dec false (dec b'))
  | b' :: 1 => grow (double_dec true (dec b'))
  end.

(* [Bin -> Literal.Unsigned] *)
Definition dec_numeral := fun (b : Bin) .
  Literal.Unsigned.DEC (convert.into.dec b).

(* The conversions to and from [Nat], used to state the laws:
 * [convert.into.nat] is unary, so it is for proofs, not for computing.
 *)
(* [Bin -> Nat] *)
Fixpoint nat (b : Bin) : Nat :=
  match b with
  | Unity   => Nat.One
  | b' :: 0 => (nat b' + nat b')%n
  | b' :: 1 => Nat.Successor (nat b' + nat b')%n
  end.

End into. (* convert.into *)

Module from. (* convert.from *)

(* [acc] with the digits [d] appended, [None] once a digit is neither 0 nor
 * 1.
 *)
(* [Bin -> Literal.DEC.Unsigned -> Option Bin] *)
Fixpoint digits (acc : Bin) (d : Literal.DEC.Unsigned) : Option Bin :=
  match d with
  | Literal.DEC.Unsigned.End     => Some acc
  | Literal.DEC.Unsigned.Zero d' => digits (acc :: 0) d'
  | Literal.DEC.Unsigned.One d'  => digits (acc :: 1) d'
  | _                            => None
  end.

(* The number a literal's digits spell in binary. The leading bit of a [Bin]
 * is 1, so a literal opening with any other digit is refused.
 *)
(* [Literal.Unsigned -> Option Bin] *)
Definition numeral := fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC d =>
      match d with
      | Literal.DEC.Unsigned.One d' => convert.from.digits Unity d'
      | _                           => None
      end
  | Literal.Unsigned.HEX _ => None
  end.

(* [acc] with the decimal digits [d] appended, the most significant first, each
 * step [acc * ten + d]; a digit 0 only multiplies. The literals are declared
 * at the end of this file, so ten and the digits are written as
 * constructors.
 *)
(* [Bin -> Literal.DEC.Unsigned -> Bin] *)
Fixpoint dec (acc : Bin) (d : Literal.DEC.Unsigned) : Bin :=
  let ten := ((Unity :: 0) :: 1) :: 0 in
  match d with
  | Literal.DEC.Unsigned.End      => acc
  | Literal.DEC.Unsigned.Zero d'  => dec (acc * ten) d'
  | Literal.DEC.Unsigned.One d'   => dec (acc * ten + Unity) d'
  | Literal.DEC.Unsigned.Two d'   => dec (acc * ten + (Unity :: 0)) d'
  | Literal.DEC.Unsigned.Three d' => dec (acc * ten + (Unity :: 1)) d'
  | Literal.DEC.Unsigned.Four d'  => dec (acc * ten + ((Unity :: 0) :: 0)) d'
  | Literal.DEC.Unsigned.Five d'  => dec (acc * ten + ((Unity :: 0) :: 1)) d'
  | Literal.DEC.Unsigned.Six d'   => dec (acc * ten + ((Unity :: 1) :: 0)) d'
  | Literal.DEC.Unsigned.Seven d' => dec (acc * ten + ((Unity :: 1) :: 1)) d'
  | Literal.DEC.Unsigned.Eight d' => dec (acc * ten + (((Unity :: 0) :: 0) :: 0)) d'
  | Literal.DEC.Unsigned.Nine d'  => dec (acc * ten + (((Unity :: 0) :: 0) :: 1)) d'
  end.

(* The number a literal's digits spell in decimal. A [Bin] is never 0, so
 * a literal opening with 0 is refused.
 *)
(* [Literal.Unsigned -> Option Bin] *)
Definition dec_numeral := fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC d =>
      match d with
      | Literal.DEC.Unsigned.One d'   => Some (convert.from.dec Unity d')
      | Literal.DEC.Unsigned.Two d'   => Some (convert.from.dec (Unity :: 0) d')
      | Literal.DEC.Unsigned.Three d' => Some (convert.from.dec (Unity :: 1) d')
      | Literal.DEC.Unsigned.Four d'  => Some (convert.from.dec ((Unity :: 0) :: 0) d')
      | Literal.DEC.Unsigned.Five d'  => Some (convert.from.dec ((Unity :: 0) :: 1) d')
      | Literal.DEC.Unsigned.Six d'   => Some (convert.from.dec ((Unity :: 1) :: 0) d')
      | Literal.DEC.Unsigned.Seven d' => Some (convert.from.dec ((Unity :: 1) :: 1) d')
      | Literal.DEC.Unsigned.Eight d' => Some (convert.from.dec (((Unity :: 0) :: 0) :: 0) d')
      | Literal.DEC.Unsigned.Nine d'  => Some (convert.from.dec (((Unity :: 0) :: 0) :: 1) d')
      | _                             => None
      end
  | Literal.Unsigned.HEX _ => None
  end.

(* [Nat -> Bin] *)
Fixpoint nat (n : Nat) : Bin :=
  match n with
  | Nat.One          => Unity
  | Nat.Successor n' => ++ nat n'
  end.

End from. (* convert.from *)

End convert. (* convert *)

Module conversion. (* conversion *)

(* conversion.successor *)
Theorem successor
  : forall (b : Bin), convert.into.nat (++ b) = Nat.Successor (convert.into.nat b).
Proof.
  intro b.
  match b with | | b' by IH | b' by IH end per Bin.induction.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    leibniz &IH in |- *.
    simpl in |- *.
    leibniz (Nat.addition.right.successor (convert.into.nat &b') (convert.into.nat &b')) in |- *.
    quod idem est.
Qed.

(* conversion.retraction *)
Theorem retraction
  : forall (n : Nat), convert.into.nat (convert.from.nat n) = n.
Proof.
  intro n.
  match n with | | n' by IH end per Nat.induction.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    leibniz (conversion.successor (convert.from.nat &n')) in |- *.
    leibniz &IH in |- *.
    quod idem est.
Qed.

(* conversion.doubling *)
Lemma doubling
  : forall (n : Nat), convert.from.nat (n + n)%n = (convert.from.nat n) :: 0.
Proof.
  intro n.
  match n with | | n' by IH end per Nat.induction.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    leibniz (Nat.addition.right.successor &n' &n') in |- *.
    simpl in |- *.
    leibniz &IH in |- *.
    simpl in |- *.
    quod idem est.
Qed.

(* conversion.section *)
Theorem section
  : forall (b : Bin), convert.from.nat (convert.into.nat b) = b.
Proof.
  intro b.
  match b with | | b' by IH | b' by IH end per Bin.induction.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    leibniz (conversion.doubling (convert.into.nat &b')) in |- *.
    leibniz &IH in |- *.
    quod idem est.
  -
    simpl in |- *.
    leibniz (conversion.doubling (convert.into.nat &b')) in |- *.
    leibniz &IH in |- *.
    simpl in |- *.
    quod idem est.
Qed.

(* conversion.carry *)
Lemma carry
  : forall (carry : Bool) (a : Bin) (b : Bin),
      convert.into.nat (add_with_carry carry a b)
      = match carry with
        | true  => Nat.Successor (convert.into.nat a + convert.into.nat b)%n
        | false => (convert.into.nat a + convert.into.nat b)%n
        end.
Proof.
  intros carry a.
  extro &carry.
  match a with | | a' by IH | a' by IH end per Bin.induction.
  -
    intros carry b.
    match b with | | b' | b' end.
    +
      match carry with | | end.
      *
        simpl in |- *.
        quod idem est.
      *
        simpl in |- *.
        quod idem est.
    +
      match carry with | | end.
      *
        simpl in |- *.
        leibniz (conversion.successor &b') in |- *.
        simpl in |- *.
        leibniz (Nat.addition.right.successor (convert.into.nat &b') (convert.into.nat &b')) in |- *.
        quod idem est.
      *
        simpl in |- *.
        quod idem est.
    +
      match carry with | | end.
      *
        simpl in |- *.
        leibniz (conversion.successor &b') in |- *.
        simpl in |- *.
        leibniz (Nat.addition.right.successor (convert.into.nat &b') (convert.into.nat &b')) in |- *.
        quod idem est.
      *
        simpl in |- *.
        leibniz (conversion.successor &b') in |- *.
        simpl in |- *.
        leibniz (Nat.addition.right.successor (convert.into.nat &b') (convert.into.nat &b')) in |- *.
        quod idem est.
  -
    intros carry b.
    match b with | | b' | b' end.
    +
      match carry with | | end.
      *
        simpl in |- *.
        leibniz (conversion.successor &a') in |- *.
        leibniz (Nat.addition.commutativity (convert.into.nat &a' + convert.into.nat &a')%n Nat.One) in |- *.
        simpl in |- *.
        leibniz (Nat.addition.right.successor (convert.into.nat &a') (convert.into.nat &a')) in |- *.
        quod idem est.
      *
        simpl in |- *.
        leibniz (Nat.addition.commutativity (convert.into.nat &a' + convert.into.nat &a')%n Nat.One) in |- *.
        simpl in |- *.
        quod idem est.
    +
      match carry with | | end.
      *
        simpl in |- *.
        let proof e
          : convert.into.nat (add_with_carry false &a' &b') = (convert.into.nat &a' + convert.into.nat &b')%n
          := &IH false &b'.
        leibniz &e in |- *.
        leibniz (Nat.addition.interchange (convert.into.nat &a') (convert.into.nat &a') (convert.into.nat &b') (convert.into.nat &b'))
          in |- *.
        quod idem est.
      *
        simpl in |- *.
        let proof e
          : convert.into.nat (add_with_carry false &a' &b') = (convert.into.nat &a' + convert.into.nat &b')%n
          := &IH false &b'.
        leibniz &e in |- *.
        leibniz (Nat.addition.interchange (convert.into.nat &a') (convert.into.nat &a') (convert.into.nat &b') (convert.into.nat &b'))
          in |- *.
        quod idem est.
    +
      match carry with | | end.
      *
        simpl in |- *.
        let proof e
          : convert.into.nat (add_with_carry true &a' &b')
            = Nat.Successor (convert.into.nat &a' + convert.into.nat &b')%n
          := &IH true &b'.
        leibniz &e in |- *.
        simpl in |- *.
        leibniz (Nat.addition.right.successor (convert.into.nat &a' + convert.into.nat &b')%n
                                              (convert.into.nat &a' + convert.into.nat &b')%n) in |- *.
        leibniz (Nat.addition.right.successor (convert.into.nat &a' + convert.into.nat &a')%n
                                              (convert.into.nat &b' + convert.into.nat &b')%n) in |- *.
        leibniz (Nat.addition.interchange (convert.into.nat &a') (convert.into.nat &a') (convert.into.nat &b') (convert.into.nat &b'))
          in |- *.
        quod idem est.
      *
        simpl in |- *.
        let proof e
          : convert.into.nat (add_with_carry false &a' &b') = (convert.into.nat &a' + convert.into.nat &b')%n
          := &IH false &b'.
        leibniz &e in |- *.
        leibniz (Nat.addition.right.successor (convert.into.nat &a' + convert.into.nat &a')%n
                                              (convert.into.nat &b' + convert.into.nat &b')%n) in |- *.
        leibniz (Nat.addition.interchange (convert.into.nat &a') (convert.into.nat &a') (convert.into.nat &b') (convert.into.nat &b'))
          in |- *.
        quod idem est.
  -
    intros carry b.
    match b with | | b' | b' end.
    +
      match carry with | | end.
      *
        simpl in |- *.
        leibniz (conversion.successor &a') in |- *.
        leibniz (Nat.addition.commutativity (convert.into.nat &a' + convert.into.nat &a')%n Nat.One) in |- *.
        simpl in |- *.
        leibniz (Nat.addition.right.successor (convert.into.nat &a') (convert.into.nat &a')) in |- *.
        quod idem est.
      *
        simpl in |- *.
        leibniz (conversion.successor &a') in |- *.
        leibniz (Nat.addition.commutativity (convert.into.nat &a' + convert.into.nat &a')%n Nat.One) in |- *.
        simpl in |- *.
        leibniz (Nat.addition.right.successor (convert.into.nat &a') (convert.into.nat &a')) in |- *.
        quod idem est.
    +
      match carry with | | end.
      *
        simpl in |- *.
        let proof e
          : convert.into.nat (add_with_carry true &a' &b')
            = Nat.Successor (convert.into.nat &a' + convert.into.nat &b')%n
          := &IH true &b'.
        leibniz &e in |- *.
        simpl in |- *.
        leibniz (Nat.addition.right.successor (convert.into.nat &a' + convert.into.nat &b')%n
                                              (convert.into.nat &a' + convert.into.nat &b')%n) in |- *.
        leibniz (Nat.addition.interchange (convert.into.nat &a') (convert.into.nat &a') (convert.into.nat &b') (convert.into.nat &b'))
          in |- *.
        quod idem est.
      *
        simpl in |- *.
        let proof e
          : convert.into.nat (add_with_carry false &a' &b') = (convert.into.nat &a' + convert.into.nat &b')%n
          := &IH false &b'.
        leibniz &e in |- *.
        leibniz (Nat.addition.interchange (convert.into.nat &a') (convert.into.nat &a') (convert.into.nat &b') (convert.into.nat &b'))
          in |- *.
        quod idem est.
    +
      match carry with | | end.
      *
        simpl in |- *.
        let proof e
          : convert.into.nat (add_with_carry true &a' &b')
            = Nat.Successor (convert.into.nat &a' + convert.into.nat &b')%n
          := &IH true &b'.
        leibniz &e in |- *.
        simpl in |- *.
        leibniz (Nat.addition.right.successor (convert.into.nat &a' + convert.into.nat &b')%n
                                              (convert.into.nat &a' + convert.into.nat &b')%n) in |- *.
        leibniz (Nat.addition.right.successor (convert.into.nat &a' + convert.into.nat &a')%n
                                              (convert.into.nat &b' + convert.into.nat &b')%n) in |- *.
        leibniz (Nat.addition.interchange (convert.into.nat &a') (convert.into.nat &a') (convert.into.nat &b') (convert.into.nat &b'))
          in |- *.
        quod idem est.
      *
        simpl in |- *.
        let proof e
          : convert.into.nat (add_with_carry true &a' &b')
            = Nat.Successor (convert.into.nat &a' + convert.into.nat &b')%n
          := &IH true &b'.
        leibniz &e in |- *.
        simpl in |- *.
        leibniz (Nat.addition.right.successor (convert.into.nat &a' + convert.into.nat &b')%n
                                              (convert.into.nat &a' + convert.into.nat &b')%n) in |- *.
        leibniz (Nat.addition.right.successor (convert.into.nat &a' + convert.into.nat &a')%n
                                              (convert.into.nat &b' + convert.into.nat &b')%n) in |- *.
        leibniz (Nat.addition.interchange (convert.into.nat &a') (convert.into.nat &a') (convert.into.nat &b') (convert.into.nat &b'))
          in |- *.
        quod idem est.
Qed.

(* conversion.addition *)
Theorem addition
  : forall (a : Bin) (b : Bin), convert.into.nat (a + b) = (convert.into.nat a + convert.into.nat b)%n.
Proof.
  intros a b.
  simpl add in |- *.
  ipso (conversion.carry false &a &b).
Qed.

(* conversion.multiplication *)
Theorem multiplication
  : forall (a : Bin) (b : Bin), convert.into.nat (a * b) = (convert.into.nat a * convert.into.nat b)%n.
Proof.
  intros a b.
  match a with | | a' by IH | a' by IH end per Bin.induction.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    leibniz &IH in |- *.
    leibniz (Nat.multiplication.right.distributivity.over.addition
              (convert.into.nat &b) (convert.into.nat &a') (convert.into.nat &a')) in |- *.
    quod idem est.
  -
    let proof e := conversion.addition &b ((mul &a' &b) :: 0).
    simpl in &e |- *.
    leibniz &e in |- *.
    leibniz &IH in |- *.
    leibniz (Nat.multiplication.right.distributivity.over.addition
              (convert.into.nat &b) (convert.into.nat &a') (convert.into.nat &a')) in |- *.
    quod idem est.
Qed.

(* conversion.exponentiation *)
Theorem exponentiation
  : forall (a : Bin) (n : Bin), convert.into.nat (a ^ n) = (convert.into.nat a ^ convert.into.nat n)%n.
Proof.
  intros a n.
  lemma split : forall (x : Nat) (k : Nat) (l : Nat), (x ^ k * x ^ l = x ^ (k + l))%n.
  {
    intros x k l.
    match k with | | k' by IH' end per Nat.induction.
    - simpl in |- *.
      quod idem est.
    - simpl in |- *.
      leibniz (Nat.multiplication.associativity x (x ^ k')%n (x ^ l)%n) in |- *.
      leibniz IH' in |- *.
      quod idem est.
  }
  match n with | | n' by IH | n' by IH end per Bin.induction.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    simpl square in |- *.
    leibniz (conversion.multiplication (power &a &n') (power &a &n')) in |- *.
    leibniz &IH in |- *.
    leibniz (&split (convert.into.nat &a) (convert.into.nat &n') (convert.into.nat &n')) in |- *.
    quod idem est.
  -
    simpl in |- *.
    leibniz (conversion.multiplication &a (square (power &a &n'))) in |- *.
    simpl square in |- *.
    leibniz (conversion.multiplication (power &a &n') (power &a &n')) in |- *.
    leibniz &IH in |- *.
    leibniz (&split (convert.into.nat &a) (convert.into.nat &n') (convert.into.nat &n')) in |- *.
    quod idem est.
Qed.

Module difference. (* conversion.difference *)

(* A difference [d] stands for [m - n] when its outcome agrees with [m] and
 * [n]; the lemmas below carry that agreement through the operations
 * [difference_with_borrow] applies to the difference of the rest.
 *)
(* conversion.difference.doubling *)
Lemma doubling
  : forall (d : Difference) (m : Nat) (n : Nat),
      match d with
      | Difference.Less      => (m < n)%n
      | Difference.Equal     => m = n
      | Difference.Greater p => (n + convert.into.nat p)%n = m
      end ->
      match append_zero_difference d with
      | Difference.Less      => (m + m < n + n)%n
      | Difference.Equal     => (m + m)%n = (n + n)%n
      | Difference.Greater p => (n + n + convert.into.nat p)%n = (m + m)%n
      end.
Proof.
  intros d m n.
  match d with | | | p end.
  -
    intro h.
    simpl in |- *.
    simpl Nat.LessThan in &h |- *.
    match &h with | k e end.
    exists (&k + &k)%n.
    leibniz <- &e in |- *.
    leibniz (Nat.addition.interchange &m &k &m &k) in |- *.
    quod idem est.
  -
    intro h.
    simpl in |- *.
    leibniz &h in |- *.
    quod idem est.
  -
    intro h.
    simpl in |- *.
    leibniz <- &h in |- *.
    leibniz (Nat.addition.interchange &n (convert.into.nat &p) &n (convert.into.nat &p)) in |- *.
    quod idem est.
Qed.

Module doubling. (* conversion.difference.doubling *)

(* conversion.difference.doubling.successor *)
Lemma successor
  : forall (d : Difference) (m : Nat) (n : Nat),
      match d with
      | Difference.Less      => (m < n)%n
      | Difference.Equal     => m = n
      | Difference.Greater p => (n + convert.into.nat p)%n = m
      end ->
      match append_one_difference d with
      | Difference.Less      => (Nat.Successor (m + m) < n + n)%n
      | Difference.Equal     => Nat.Successor (m + m)%n = (n + n)%n
      | Difference.Greater p => (n + n + convert.into.nat p)%n = Nat.Successor (m + m)%n
      end.
Proof.
  intros d m n.
  match d with | | | p end.
  -
    intro h.
    simpl in |- *.
    simpl Nat.LessThan in &h |- *.
    match &h with | k e end.
    match &k with | | k' end.
    +
      exists Nat.One.
      simpl in |- *.
      leibniz <- &e in |- *.
      leibniz (Nat.addition.interchange &m Nat.One &m Nat.One) in |- *.
      simpl in |- *.
      leibniz (Nat.addition.right.successor (&m + &m)%n Nat.One) in |- *.
      quod idem est.
    +
      exists (&k' + Nat.Successor &k')%n.
      simpl in |- *.
      leibniz <- &e in |- *.
      leibniz (Nat.addition.interchange &m (Nat.Successor &k') &m (Nat.Successor &k')) in |- *.
      simpl in |- *.
      leibniz (Nat.addition.right.successor (&m + &m)%n (&k' + Nat.Successor &k')%n)
        in |- *.
      quod idem est.
  -
    intro h.
    simpl in |- *.
    leibniz &h in |- *.
    leibniz (Nat.addition.commutativity (&n + &n)%n Nat.One) in |- *.
    simpl in |- *.
    quod idem est.
  -
    intro h.
    simpl in |- *.
    leibniz (Nat.addition.right.successor (&n + &n)%n (convert.into.nat &p + convert.into.nat &p)%n) in |- *.
    leibniz <- &h in |- *.
    leibniz (Nat.addition.interchange &n (convert.into.nat &p) &n (convert.into.nat &p)) in |- *.
    quod idem est.
Qed.

End doubling. (* conversion.difference.doubling *)

(* conversion.difference.cancellation *)
Lemma cancellation
  : forall (d : Difference) (m : Nat) (n : Nat),
      match d with
      | Difference.Less      => (Nat.Successor m < Nat.Successor n)%n
      | Difference.Equal     => Nat.Successor m = Nat.Successor n
      | Difference.Greater p => (Nat.Successor n + convert.into.nat p)%n = Nat.Successor m
      end
      <->
      match d with
      | Difference.Less      => (m < n)%n
      | Difference.Equal     => m = n
      | Difference.Greater p => (n + convert.into.nat p)%n = m
      end.
Proof.
  intros d m n.
  match d with | | | p end.
  -
    divide et impera.
    +
      ipso (@Nat.successor.order.monotonicity.inversion &m &n).
    +
      ipso (@Nat.successor.order.monotonicity &m &n).
  -
    divide et impera.
    +
      ipso (@Nat.successor.injectivity &m &n).
    +
      intro e.
      ipso (congru Nat.Successor, &e).
  -
    divide et impera.
    +
      intro e.
      simpl in &e.
      ipso (Nat.successor.injectivity &e).
    +
      intro e.
      simpl in |- *.
      leibniz &e in |- *.
      quod idem est.
Qed.

End difference. (* conversion.difference *)

(* conversion.borrow *)
Lemma borrow
  : forall (borrow : Bool) (a : Bin) (b : Bin),
      match borrow with
      | true  =>
          match difference_with_borrow true a b with
          | Difference.Less      => (convert.into.nat a < Nat.Successor (convert.into.nat b))%n
          | Difference.Equal     => convert.into.nat a = Nat.Successor (convert.into.nat b)
          | Difference.Greater p => (Nat.Successor (convert.into.nat b) + convert.into.nat p)%n = convert.into.nat a
          end
      | false =>
          match difference_with_borrow false a b with
          | Difference.Less      => (convert.into.nat a < convert.into.nat b)%n
          | Difference.Equal     => convert.into.nat a = convert.into.nat b
          | Difference.Greater p => (convert.into.nat b + convert.into.nat p)%n = convert.into.nat a
          end
      end.
Proof.
  intros borrow a.
  extro &borrow.
  match a with | | a' by IH | a' by IH end per Bin.induction.
  -
    intros borrow b.
    match b with | | b' | b' end.
    +
      match borrow with | | end.
      *
        simpl in |- *.
        simpl Nat.LessThan in |- *.
        exists Nat.One.
        simpl in |- *.
        quod idem est.
      *
        simpl in |- *.
        quod idem est.
    +
      match borrow with | | end.
      *
        simpl in |- *.
        simpl Nat.LessThan in |- *.
        exists (convert.into.nat &b' + convert.into.nat &b')%n.
        simpl in |- *.
        quod idem est.
      *
        simpl in |- *.
        simpl Nat.LessThan in |- *.
        match (convert.into.nat &b') with | | k end.
        --
          exists Nat.One.
          quod idem est.
        --
          exists (&k + Nat.Successor &k)%n.
          simpl in |- *.
          quod idem est.
    +
      match borrow with | | end.
      *
        simpl in |- *.
        simpl Nat.LessThan in |- *.
        exists (Nat.Successor (convert.into.nat &b' + convert.into.nat &b')%n).
        simpl in |- *.
        quod idem est.
      *
        simpl in |- *.
        simpl Nat.LessThan in |- *.
        exists (convert.into.nat &b' + convert.into.nat &b')%n.
        simpl in |- *.
        quod idem est.
  -
    intros borrow b.
    match b with | | b' | b' end.
    +
      match borrow with | | end.
      *
        ipso (conversion.difference.doubling
                (difference_with_borrow false &a' Unity) (convert.into.nat &a') Nat.One (&IH false Unity)).
      *
        let proof h := conversion.difference.doubling.successor
                        (difference_with_borrow false &a' Unity) (convert.into.nat &a') Nat.One
                        (&IH false Unity).
        ipso (modus aequans
                (conversion.difference.cancellation
                  (append_one_difference (difference_with_borrow false &a' Unity))
                  (convert.into.nat &a' + convert.into.nat &a')%n Nat.One),
                &h).
    +
      match borrow with | | end.
      *
        let proof h := conversion.difference.doubling.successor
                        (difference_with_borrow true &a' &b') (convert.into.nat &a')
                        (Nat.Successor (convert.into.nat &b')) (&IH true &b').
        leibniz (Nat.addition.successor (convert.into.nat &b') (convert.into.nat &b')) in &h.
        ipso (modus aequans
                (conversion.difference.cancellation
                  (append_one_difference (difference_with_borrow true &a' &b'))
                  (convert.into.nat &a' + convert.into.nat &a')%n
                  (Nat.Successor (convert.into.nat &b' + convert.into.nat &b')%n)),
                &h).
      *
        ipso (conversion.difference.doubling
                (difference_with_borrow false &a' &b') (convert.into.nat &a') (convert.into.nat &b')
                (&IH false &b')).
    +
      match borrow with | | end.
      *
        let proof h := conversion.difference.doubling
                        (difference_with_borrow true &a' &b') (convert.into.nat &a')
                        (Nat.Successor (convert.into.nat &b')) (&IH true &b').
        leibniz (Nat.addition.successor (convert.into.nat &b') (convert.into.nat &b')) in &h.
        ipso &h.
      *
        let proof h := conversion.difference.doubling.successor
                        (difference_with_borrow true &a' &b') (convert.into.nat &a')
                        (Nat.Successor (convert.into.nat &b')) (&IH true &b').
        leibniz (Nat.addition.successor (convert.into.nat &b') (convert.into.nat &b')) in &h.
        ipso (modus aequans
                (conversion.difference.cancellation
                  (append_one_difference (difference_with_borrow true &a' &b'))
                  (convert.into.nat &a' + convert.into.nat &a')%n
                  (Nat.Successor (convert.into.nat &b' + convert.into.nat &b')%n)),
                &h).
  -
    intros borrow b.
    match b with | | b' | b' end.
    +
      match borrow with | | end.
      *
        ipso (conversion.difference.doubling.successor
                (difference_with_borrow false &a' Unity) (convert.into.nat &a') Nat.One (&IH false Unity)).
      *
        simpl in |- *.
        quod idem est.
    +
      match borrow with | | end.
      *
        let proof h := conversion.difference.doubling
                        (difference_with_borrow false &a' &b') (convert.into.nat &a') (convert.into.nat &b')
                        (&IH false &b').
        ipso (modus aequans
                (conversion.difference.cancellation
                  (append_zero_difference (difference_with_borrow false &a' &b'))
                  (convert.into.nat &a' + convert.into.nat &a')%n (convert.into.nat &b' + convert.into.nat &b')%n),
                &h).
      *
        ipso (conversion.difference.doubling.successor
                (difference_with_borrow false &a' &b') (convert.into.nat &a') (convert.into.nat &b')
                (&IH false &b')).
    +
      match borrow with | | end.
      *
        let proof h := conversion.difference.doubling.successor
                        (difference_with_borrow true &a' &b') (convert.into.nat &a')
                        (Nat.Successor (convert.into.nat &b')) (&IH true &b').
        leibniz (Nat.addition.successor (convert.into.nat &b') (convert.into.nat &b')) in &h.
        ipso &h.
      *
        let proof h := conversion.difference.doubling
                        (difference_with_borrow false &a' &b') (convert.into.nat &a') (convert.into.nat &b')
                        (&IH false &b').
        ipso (modus aequans
                (conversion.difference.cancellation
                  (append_zero_difference (difference_with_borrow false &a' &b'))
                  (convert.into.nat &a' + convert.into.nat &a')%n (convert.into.nat &b' + convert.into.nat &b')%n),
                &h).
Qed.

(* What each outcome of [diff] says of the two numbers. *)
(* conversion.difference *)
Lemma difference
  : forall (a : Bin) (b : Bin),
      match Bin.diff a b with
      | Difference.Less      => (convert.into.nat a < convert.into.nat b)%n
      | Difference.Equal     => convert.into.nat a = convert.into.nat b
      | Difference.Greater p => (convert.into.nat b + convert.into.nat p)%n = convert.into.nat a
      end.
Proof.
  intros a b.
  ipso (conversion.borrow false &a &b).
Qed.

(* conversion.comparison *)
Theorem comparison
  : forall (a : Bin) (b : Bin),
      compare a b = Nat.compare (convert.into.nat a) (convert.into.nat b).
Proof.
  intros a b.
  simpl compare in |- *.
  let proof h := conversion.difference &a &b.
  extro &h.
  match (Bin.diff &a &b) with | | | p end.
  -
    intro h.
    ipso (symm (Nat.comparison.strict.backward.specification &h)).
  -
    intro h.
    ipso (symm (Nat.comparison.equality.backward.specification &h)).
  -
    intro h.
    lemma below : (convert.into.nat &b < convert.into.nat &a)%n.
    {
      simpl Nat.LessThan in |- *.
      exists (convert.into.nat &p).
      ipso &h.
    }
    leibniz (Nat.comparison.antisymmetry (convert.into.nat &a) (convert.into.nat &b)) in |- *.
    leibniz (Nat.comparison.strict.backward.specification &below) in |- *.
    simpl in |- *.
    quod idem est.
Qed.

(* conversion.subtraction *)
Theorem subtraction
  : forall (a : Bin) (b : Bin),
      Option.map convert.into.nat (sub a b) = Nat.sub (convert.into.nat a) (convert.into.nat b).
Proof.
  intros a b.
  simpl sub in |- *.
  let proof h := conversion.difference &a &b.
  extro &h.
  match (Bin.diff &a &b) with | | | p end.
  -
    intro h.
    simpl in |- *.
    let proof le : (convert.into.nat &a <= convert.into.nat &b)%n := disjoin _, &h.
    leibniz (Nat.subtraction.truncation &le) in |- *.
    quod idem est.
  -
    intro h.
    simpl in |- *.
    let proof le : (convert.into.nat &a <= convert.into.nat &b)%n := disjoin &h, _.
    leibniz (Nat.subtraction.truncation &le) in |- *.
    quod idem est.
  -
    intro h.
    simpl in |- *.
    leibniz <- &h in |- *.
    leibniz (Nat.addition.commutativity (convert.into.nat &b) (convert.into.nat &p)) in |- *.
    leibniz (Nat.subtraction.inversion.addition (convert.into.nat &p) (convert.into.nat &b)) in |- *.
    quod idem est.
Qed.

Module subtraction. (* conversion.subtraction *)

(* conversion.subtraction.saturating *)
Theorem saturating
  : forall (a : Bin) (b : Bin),
      convert.into.nat (saturating_sub a b) = Nat.saturating_sub (convert.into.nat a) (convert.into.nat b).
Proof.
  intros a b.
  simpl saturating_sub, Nat.saturating_sub in |- *.
  let proof e := conversion.subtraction &a &b.
  extro &e.
  match (sub &a &b) with | | k end.
  -
    intro e.
    simpl in &e |- *.
    leibniz <- &e in |- *.
    simpl in |- *.
    quod idem est.
  -
    intro e.
    simpl in &e.
    leibniz <- &e in |- *.
    simpl in |- *.
    quod idem est.
Qed.

End subtraction. (* conversion.subtraction *)

(* conversion.injectivity *)
Theorem injectivity
  : forall {a : Bin} {b : Bin}, convert.into.nat a = convert.into.nat b -> a = b.
Proof.
  intros a b e.
  leibniz <- (conversion.section &a), <- (conversion.section &b) in |- *.
  leibniz &e in |- *.
  quod idem est.
Qed.

(* conversion.order *)
Theorem order
  : forall (a : Bin) (b : Bin), LessThan a b <-> Nat.LessThan (convert.into.nat a) (convert.into.nat b).
Proof.
  intros a b.
  divide et impera.
  -
    intro h.
    simpl LessThan in &h.
    match &h with | k e end.
    simpl Nat.LessThan in |- *.
    exists (convert.into.nat &k).
    leibniz <- &e in |- *.
    leibniz (conversion.addition &a &k) in |- *.
    quod idem est.
  -
    intro h.
    simpl Nat.LessThan in &h.
    match &h with | j e end.
    simpl LessThan in |- *.
    exists (convert.from.nat &j).
    lemma f : convert.into.nat (&a + convert.from.nat &j) = convert.into.nat &b.
    {
      leibniz (conversion.addition &a (convert.from.nat &j)), (conversion.retraction &j) in |- *.
      ipso &e.
    }
    ipso (conversion.injectivity &f).
Qed.

End conversion. (* conversion *)

Module addition. (* addition *)

(* addition.associativity *)
Theorem associativity
  : forall (a : Bin) (b : Bin) (c : Bin), (a + b) + c = a + (b + c).
Proof.
  intros a b c.
  lemma f : convert.into.nat ((&a + &b) + &c) = convert.into.nat (&a + (&b + &c)).
  {
    leibniz (conversion.addition (&a + &b) &c), (conversion.addition &a &b),
            (conversion.addition &a (&b + &c)), (conversion.addition &b &c) in |- *.
    ipso (Nat.addition.associativity (convert.into.nat &a) (convert.into.nat &b) (convert.into.nat &c)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* addition.commutativity *)
Theorem commutativity : forall (a : Bin) (b : Bin), a + b = b + a.
Proof.
  intros a b.
  lemma f : convert.into.nat (&a + &b) = convert.into.nat (&b + &a).
  {
    leibniz (conversion.addition &a &b), (conversion.addition &b &a) in |- *.
    ipso (Nat.addition.commutativity (convert.into.nat &a) (convert.into.nat &b)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* addition.cancellativity *)
Theorem cancellativity
  : forall (a : Bin) (b : Bin) (c : Bin),
    (a + b = a + c -> b = c) /\ (a + b = c + b -> a = c).
Proof.
  intros a b c.
  let proof n := Nat.addition.cancellativity (convert.into.nat &a) (convert.into.nat &b) (convert.into.nat &c).
  match &n with | l r end.
  divide et impera.
  -
    intro e.
    let proof f := congru convert.into.nat, &e.
    leibniz (conversion.addition &a &b), (conversion.addition &a &c) in &f.
    ipso (conversion.injectivity (&l &f)).
  -
    intro e.
    let proof f := congru convert.into.nat, &e.
    leibniz (conversion.addition &a &b), (conversion.addition &c &b) in &f.
    ipso (conversion.injectivity (&r &f)).
Qed.

End addition. (* addition *)

Module multiplication. (* multiplication *)

(* multiplication.associativity *)
Theorem associativity
  : forall (a : Bin) (b : Bin) (c : Bin), (a * b) * c = a * (b * c).
Proof.
  intros a b c.
  lemma f : convert.into.nat ((&a * &b) * &c) = convert.into.nat (&a * (&b * &c)).
  {
    leibniz (conversion.multiplication (&a * &b) &c), (conversion.multiplication &a &b),
            (conversion.multiplication &a (&b * &c)), (conversion.multiplication &b &c)
      in |- *.
    ipso (Nat.multiplication.associativity (convert.into.nat &a) (convert.into.nat &b) (convert.into.nat &c)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* multiplication.commutativity *)
Theorem commutativity : forall (a : Bin) (b : Bin), a * b = b * a.
Proof.
  intros a b.
  lemma f : convert.into.nat (&a * &b) = convert.into.nat (&b * &a).
  {
    leibniz (conversion.multiplication &a &b), (conversion.multiplication &b &a) in |- *.
    ipso (Nat.multiplication.commutativity (convert.into.nat &a) (convert.into.nat &b)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* multiplication.identity *)
Theorem identity
  : forall (b : Bin), (Unity * b = b) /\ (b * Unity = b).
Proof.
  intro b.
  divide et impera.
  -
    simpl in |- *.
    quod idem est.
  -
    let proof i := Nat.multiplication.identity (convert.into.nat &b).
    match &i with | l r end.
    lemma f : convert.into.nat (&b * Unity) = convert.into.nat &b.
    {
      leibniz (conversion.multiplication &b Unity) in |- *.
      ipso &r.
    }
    ipso (conversion.injectivity &f).
Qed.

(* multiplication.cancellativity *)
Theorem cancellativity
  : forall (a : Bin) (b : Bin) (c : Bin),
      (a * b = a * c -> b = c) /\ (a * b = c * b -> a = c).
Proof.
  intros a b c.
  let proof n := Nat.multiplication.cancellativity (convert.into.nat &a) (convert.into.nat &b) (convert.into.nat &c).
  match &n with | l r end.
  divide et impera.
  -
    intro e.
    let proof f := congru convert.into.nat, &e.
    leibniz (conversion.multiplication &a &b), (conversion.multiplication &a &c) in &f.
    ipso (conversion.injectivity (&l &f)).
  -
    intro e.
    let proof f := congru convert.into.nat, &e.
    leibniz (conversion.multiplication &a &b), (conversion.multiplication &c &b) in &f.
    ipso (conversion.injectivity (&r &f)).
Qed.

Module distributivity. (* multiplication.distributivity *)

Module over. (* multiplication.distributivity.over *)

(* multiplication.distributivity.over.addition *)
Theorem addition
  : forall (a : Bin) (b : Bin) (c : Bin),
      (a * (b + c) = (a * b) + (a * c)) /\ ((b + c) * a = (b * a) + (c * a)).
Proof.
  intros a b c.
  divide et impera.
  -
    lemma f : convert.into.nat (&a * (&b + &c)) = convert.into.nat ((&a * &b) + (&a * &c)).
    {
      leibniz (conversion.multiplication &a (&b + &c)), (conversion.addition &b &c),
              (conversion.addition (&a * &b) (&a * &c)),
              (conversion.multiplication &a &b), (conversion.multiplication &a &c) in |- *.
      ipso (Nat.multiplication.left.distributivity.over.addition
              (convert.into.nat &a) (convert.into.nat &b) (convert.into.nat &c)).
    }
    ipso (conversion.injectivity &f).
  -
    lemma f : convert.into.nat ((&b + &c) * &a) = convert.into.nat ((&b * &a) + (&c * &a)).
    {
      leibniz (conversion.multiplication (&b + &c) &a), (conversion.addition &b &c),
              (conversion.addition (&b * &a) (&c * &a)),
              (conversion.multiplication &b &a), (conversion.multiplication &c &a) in |- *.
      ipso (Nat.multiplication.right.distributivity.over.addition
              (convert.into.nat &a) (convert.into.nat &b) (convert.into.nat &c)).
    }
    ipso (conversion.injectivity &f).
Qed.

End over. (* multiplication.distributivity.over *)

End distributivity. (* multiplication.distributivity *)

End multiplication. (* multiplication *)

Module order. (* order *)

Module strict. (* order.strict *)

(* order.strict.irreflexivity *)
Theorem irreflexivity : forall (b : Bin), ~ (b < b).
Proof.
  intros b h.
  ipso (Nat.order.strict.irreflexivity (convert.into.nat &b) (modus aequans (conversion.order &b &b), &h)).
Qed.

(* order.strict.transitivity *)
Theorem transitivity
  : forall {a : Bin} {b : Bin} {c : Bin}, a < b -> b < c -> a < c.
Proof.
  intros a b c h1 h2.
  let proof n := Nat.order.strict.transitivity
                  (modus aequans (conversion.order &a &b), &h1)
                  (modus aequans (conversion.order &b &c), &h2).
  ipso (modus aequans (conversion.order &a &c), &n).
Qed.

(* order.strict.trichotomy *)
Theorem trichotomy
  : forall (a : Bin) (b : Bin), (a < b) \/ (a = b) \/ (b < a).
Proof.
  intros a b.
  let proof t := Nat.order.strict.trichotomy (convert.into.nat &a) (convert.into.nat &b).
  match &t with | lt | rest end.
  -
    ipso (disjoin (modus aequans (conversion.order &a &b), &lt), _).
  -
    match &rest with | same | gt end.
    +
      ipso (disjoin _, (disjoin (conversion.injectivity &same), _)).
    +
      ipso (disjoin _, (disjoin _, (modus aequans (conversion.order &b &a), &gt))).
Qed.

(* order.strict.wellfoundedness *)
Theorem wellfoundedness : forall (b : Bin), Accessible (<) b.
Proof.
  intro b.
  lemma descent
    : Induction.Step (Induced Nat.LessThan convert.into.nat) (fun (x : Bin) . Accessible (<) x).
  {
    intros x recurse.
    ipso (Accessible.introduction
            (fun (y : Bin) (h : y < &x) .
              &recurse y (Induced.introduction (modus aequans (conversion.order y &x), h)))).
  }
  ipso (Accessible.recursion &descent &b
          (@WF.accessibility _ _ (WF.induced Nat.LessThan convert.into.nat _) &b)).
Defined.

End strict. (* order.strict *)

End order. (* order *)

Module comparison. (* comparison *)

(* comparison.specification *)
Theorem specification
  : forall (a : Bin) (b : Bin),
      (compare a b = Comparison.Less <-> a < b) /\ (compare a b = Comparison.Equal <-> a = b).
Proof.
  intros a b.
  leibniz (conversion.comparison &a &b) in |- *.
  let proof s := Nat.comparison.specification (convert.into.nat &a) (convert.into.nat &b).
  match &s with | strict equality end.
  divide et impera.
  -
    divide et impera.
    +
      intro c.
      ipso (modus aequans (conversion.order &a &b), (modus aequans &strict, &c)).
    +
      intro h.
      ipso (modus aequans &strict, (modus aequans (conversion.order &a &b), &h)).
  -
    divide et impera.
    +
      intro c.
      ipso (conversion.injectivity (modus aequans &equality, &c)).
    +
      intro e.
      ipso (modus aequans &equality, (congru convert.into.nat, &e)).
Qed.

(* comparison.antisymmetry *)
Theorem antisymmetry
  : forall (a : Bin) (b : Bin), compare a b = Comparison.transpose (compare b a).
Proof.
  intros a b.
  leibniz (conversion.comparison &a &b), (conversion.comparison &b &a) in |- *.
  ipso (Nat.comparison.antisymmetry (convert.into.nat &a) (convert.into.nat &b)).
Qed.

Module maximum. (* comparison.maximum *)

(* comparison.maximum.identity *)
Theorem identity
  : forall (b : Bin), (max Unity b = b) /\ (max b Unity = b).
Proof.
  intro b.
  divide et impera.
  -
    simpl Ordered.max in |- *.
    leibniz (conversion.comparison Unity &b) in |- *.
    simpl in |- *.
    match (convert.into.nat &b) with | | n end |- e.
    +
      let proof e : convert.into.nat &b = convert.into.nat Unity := &e.
      ipso (symm (conversion.injectivity &e)).
    +
      quod idem est.
  -
    simpl Ordered.max in |- *.
    leibniz (conversion.comparison &b Unity) in |- *.
    simpl in |- *.
    match (convert.into.nat &b) with | | n end.
    +
      simpl in |- *.
      quod idem est.
    +
      simpl in |- *.
      quod idem est.
Qed.

End maximum. (* comparison.maximum *)

End comparison. (* comparison *)

Module dec. (* dec *)

Module leading. (* dec.leading *)

(* The digits of a [Bin] open with a digit from 1 to 9: there is a first
 * digit, since [b] is not 0, and doubling keeps it from being 0, as a carry
 * out of it becomes a new first digit 1.
 *)
(* dec.leading.positivity *)
Theorem positivity
  : forall (b : Bin),
      match convert.into.dec b with
      | Literal.DEC.Unsigned.End    => Falsum
      | Literal.DEC.Unsigned.Zero _ => Falsum
      | _                             => Verum
      end.
Proof.
  intro b.
  match &b with | | b' by IH | b' by IH end per Bin.induction.
  - simpl in |- *.
    ipso I.
  - simpl in |- *.
    match (convert.into.dec &b') with | | d | d | d | d | d | d | d | d | d | d end.
    + ex &IH quodlibet.
    + ex &IH quodlibet.
    + simpl in |- *. match (double_dec false &d) with | o e end.
      match &o with | | end; simpl in |- *; ipso I.
    + simpl in |- *. match (double_dec false &d) with | o e end.
      match &o with | | end; simpl in |- *; ipso I.
    + simpl in |- *. match (double_dec false &d) with | o e end.
      match &o with | | end; simpl in |- *; ipso I.
    + simpl in |- *. match (double_dec false &d) with | o e end.
      match &o with | | end; simpl in |- *; ipso I.
    + simpl in |- *.
      ipso I.
    + simpl in |- *.
      ipso I.
    + simpl in |- *.
      ipso I.
    + simpl in |- *.
      ipso I.
    + simpl in |- *.
      ipso I.
  - simpl in |- *.
    match (convert.into.dec &b') with | | d | d | d | d | d | d | d | d | d | d end.
    + ex &IH quodlibet.
    + ex &IH quodlibet.
    + simpl in |- *. match (double_dec true &d) with | o e end.
      match &o with | | end; simpl in |- *; ipso I.
    + simpl in |- *. match (double_dec true &d) with | o e end.
      match &o with | | end; simpl in |- *; ipso I.
    + simpl in |- *. match (double_dec true &d) with | o e end.
      match &o with | | end; simpl in |- *; ipso I.
    + simpl in |- *. match (double_dec true &d) with | o e end.
      match &o with | | end; simpl in |- *; ipso I.
    + simpl in |- *.
      ipso I.
    + simpl in |- *.
      ipso I.
    + simpl in |- *.
      ipso I.
    + simpl in |- *.
      ipso I.
    + simpl in |- *.
      ipso I.
Qed.

End leading. (* dec.leading *)

End dec. (* dec *)

End Bin. (* Bin *)

Abbreviation Bin := Bin.T.

Export (notations) Bin.

(* A number of the type is written in binary digits under its scope,
 * [1011%b] for eleven, and a closed one prints that way; a literal with
 * any other digit, or opening with 0, is refused. It is also written in
 * decimal digits under the decimal scope, [11%b_decimal] for the same
 * eleven. The binary notation is declared again last, so a closed number
 * prints in binary unless the decimal scope is open.
 *)
Number Notation Bin.T Bin.convert.from.numeral Bin.convert.into.numeral
  : jw_bin_scope.
Number Notation Bin.T Bin.convert.from.dec_numeral Bin.convert.into.dec_numeral
  : jw_bin_decimal_scope.
Number Notation Bin.T Bin.convert.from.numeral Bin.convert.into.numeral
  : jw_bin_scope.

Instance Bin_less_than_well_founded
  : WF (<)%b :=
  {| WF.accessibility := Bin.order.strict.wellfoundedness |}.

Instance Bin_ordered
  : Ordered Bin.compare (<)%b :=
  {| Ordered.transitivity  := @Bin.order.strict.transitivity
   ; Ordered.specification := Bin.comparison.specification
   ; Ordered.antisymmetry  := Bin.comparison.antisymmetry |}.

Instance Bin_add_semigroup
  : Semi.Group Bin.add :=
  {| Semi.Group.associativity := Bin.addition.associativity |}.

Instance Bin_add_cancellative
  : Cancellative Bin.add :=
  {| Cancellative.cancellativity := Bin.addition.cancellativity |}.

Instance Bin_mul_cancellative
  : Cancellative Bin.mul :=
  {| Cancellative.cancellativity := Bin.multiplication.cancellativity |}.

Instance Bin_mul_monoid
  : Monoid Bin.mul Bin.Unity :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Bin.multiplication.associativity |}
   ; Monoid.identity := Bin.multiplication.identity |}.

Instance Bin_add_commutative
  : Commutative Bin.add :=
  {| Commutative.commutativity := Bin.addition.commutativity |}.

Instance Bin_mul_commutative
  : Commutative Bin.mul :=
  {| Commutative.commutativity := Bin.multiplication.commutativity |}.

Instance Bin_min_semigroup
  : Semi.Group Bin.min :=
  {| Semi.Group.associativity := Ordered.minimum.associativity |}.

Instance Bin_max_monoid
  : Monoid Bin.max Bin.Unity :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Ordered.maximum.associativity |}
   ; Monoid.identity := Bin.comparison.maximum.identity |}.

Instance Bin_min_commutative
  : Commutative Bin.min :=
  {| Commutative.commutativity := Ordered.minimum.commutativity |}.

Instance Bin_max_commutative
  : Commutative Bin.max :=
  {| Commutative.commutativity := Ordered.maximum.commutativity |}.
