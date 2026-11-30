(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.Cancellative.
From JW Require Import Algebra.Commutative.
From JW Require Import Algebra.Monoid.
From JW Require Import Algebra.Semigroup.
From JW Require Import Core.All.
From JW Require Import Data.Base.Bool.
From JW Require Import Data.Base.Comparison.
From JW Require Import Data.Comparable.
From JW Require Import Data.Discernible.
From JW Require Import Data.Number.Numeral.
From JW Require Import Data.Option.
From JW Require Import Dialect.ExFalso.
From JW Require Import Relation.Accessible.
From JW Require Import Relation.WellFounded.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Tactics.Witness.

Local Unset Elimination Schemes.

Module Nat. (* Nat *)

(* Zero is not a [Nat]; [One] is the smallest.
 * [Data.Number.Nat0] is the type that has it.
 *)
Inductive T : Type :=
  | One       : T
  | Successor : T -> T.

Abbreviation Nat := T.

Local Open Scope jw_nat_scope.

Definition induction
  : forall (P : Nat -> Prop),
      P One ->
      (forall (n : Nat), P n -> P (Successor n)) ->
      forall (n : Nat), P n
  := fun (P : Nat -> Prop)
      (base : P One)
      (step : forall (n : Nat), P n -> P (Successor n)) .
      fix go (n : Nat) : P n :=
        match n with
        | One          => base
        | Successor n' => step n' (go n')
        end.

Local Notation "1" := One (only parsing).

Local Abbreviation S := Successor (only parsing).

(* [Nat -> Nat -> Nat] *)
Fixpoint add (m : Nat) (n : Nat) : Nat :=
  match m with
  | 1    => S n
  | S m' => S (add m' n)
  end.

(* [Nat -> Nat -> Nat] *)
Fixpoint mul (m : Nat) (n : Nat) : Nat :=
  match m with
  | 1    => n
  | S m' => add n (mul m' n)
  end.

Notation "m + n" := (add m n) (only parsing)
  : jw_nat_scope.
Notation "m * n" := (mul m n) (only parsing)
  : jw_nat_scope.


(* [Nat -> Nat] *)
Definition inc := fun (n : Nat) . S n.

Notation "++ n" := (inc n) (only parsing)
  : jw_nat_scope.

(* [Nat -> Nat -> Prop] *)
Definition LessThan := fun (m : Nat) (n : Nat) . forsome (k : Nat), m + k = n.

Notation "'(<)'" := LessThan (only parsing)
  : jw_nat_scope.

Notation "m < n" := (LessThan m n) (only parsing)
  : jw_nat_scope.
(* [Nat -> Nat -> Prop] *)
Definition LessOrEqual := fun (m : Nat) (n : Nat) . (m = n) \/ ( m < n ).

Notation "'(<=)'" := LessOrEqual (only parsing)
  : jw_nat_scope.

Notation "m <= n" := (LessOrEqual m n) (only parsing)
  : jw_nat_scope.

Notation "m > n" := ( n < m ) (only parsing)
  : jw_nat_scope.

Notation "m >= n" := (LessOrEqual n m) (only parsing)
  : jw_nat_scope.

(* [Nat -> Nat -> Nat] *)
Fixpoint power (m : Nat) (n : Nat) : Nat :=
  match n with
  | 1    => m
  | S n' => m * power m n'
  end.

Notation "m ^ n" := (power m n) (only parsing)
  : jw_nat_scope.

(* [Nat -> Nat -> Comparison] *)
Fixpoint compare (m : Nat) (n : Nat) : Comparison :=
  match m, n with
  | 1, 1       => Comparison.Eq
  | 1, S _     => Comparison.Lt
  | S _, 1     => Comparison.Gt
  | S m', S n' => compare m' n'
  end.

(* [Nat -> Nat -> Bool] *)
Abbreviation eq := (Comparable.eq compare).

(* [Nat -> Nat -> Bool] *)
Abbreviation le := (Comparable.le compare).

(* [Nat -> Nat -> Bool] *)
Abbreviation lt := (Comparable.lt compare).

(* [Nat -> Nat -> Bool] *)
Abbreviation ge := (Comparable.ge compare).

(* [Nat -> Nat -> Bool] *)
Abbreviation gt := (Comparable.gt compare).

(* [Nat -> Nat -> Nat] *)
Abbreviation min := (Comparable.min compare).

(* [Nat -> Nat -> Nat] *)
Abbreviation max := (Comparable.max compare).

(* [Nat -> Nat -> Bool] *)
Abbreviation equivalent := Discernible.equivalent.

(* [Nat -> Nat -> Bool] *)
Abbreviation discern := Discernible.discern.

(* [Nat -> Nat -> Option Nat] *)
Fixpoint sub (m : Nat) (n : Nat) : Option Nat :=
  match m with
  | 1 => None
  | S m' =>
      match n with
      | 1    => Some m'
      | S n' => sub m' n'
      end
  end.

(* [Nat -> Nat -> Nat] *)
Definition saturating_sub := fun (m : Nat) (n : Nat) .
  match sub m n with
  | Some k => k
  | None   => 1
  end.

Local Abbreviation ten := (S (S (S (S (S (S (S (S (S 1))))))))) (only parsing).

Local Abbreviation sixteen := (S (S (S (S (S (S ten)))))) (only parsing).

(* [n] followed by the digit [d] in base [base]. [None] stands for zero on
 * both sides: a literal's digits may open with 0, and [Nat] has no zero.
 *)
(* [Nat -> Option Nat -> Option Nat -> Option Nat] *)
Definition append_digit := fun (base : Nat) (n : Option Nat) (d : Option Nat) .
  match n, d with
  | None,   _      => d
  | Some m, None   => Some (m * base)
  | Some m, Some k => Some (m * base + k)
  end.

(* The value of the leading digit of [d], [None] for 0 and for no digit. *)
(* [Numeral.Decimal.Digits -> Option Nat] *)
Definition decimal_value := fun (d : Numeral.Decimal.Digits) .
  match d with
  | Numeral.Decimal.Digits.End     => None
  | Numeral.Decimal.Digits.Zero _  => None
  | Numeral.Decimal.Digits.One _   => Some 1
  | Numeral.Decimal.Digits.Two _   => Some (S 1)
  | Numeral.Decimal.Digits.Three _ => Some (S (S 1))
  | Numeral.Decimal.Digits.Four _  => Some (S (S (S 1)))
  | Numeral.Decimal.Digits.Five _  => Some (S (S (S (S 1))))
  | Numeral.Decimal.Digits.Six _   => Some (S (S (S (S (S 1)))))
  | Numeral.Decimal.Digits.Seven _ => Some (S (S (S (S (S (S 1))))))
  | Numeral.Decimal.Digits.Eight _ => Some (S (S (S (S (S (S (S 1)))))))
  | Numeral.Decimal.Digits.Nine _  => Some (S (S (S (S (S (S (S (S 1))))))))
  end.

(* The value of the leading digit of [h], [None] for 0 and for no digit. *)
(* [Numeral.Hexadecimal.Digits -> Option Nat] *)
Definition hexadecimal_value := fun (h : Numeral.Hexadecimal.Digits) .
  match h with
  | Numeral.Hexadecimal.Digits.End        => None
  | Numeral.Hexadecimal.Digits.Zero _     => None
  | Numeral.Hexadecimal.Digits.One _      => Some 1
  | Numeral.Hexadecimal.Digits.Two _      => Some (S 1)
  | Numeral.Hexadecimal.Digits.Three _    => Some (S (S 1))
  | Numeral.Hexadecimal.Digits.Four _     => Some (S (S (S 1)))
  | Numeral.Hexadecimal.Digits.Five _     => Some (S (S (S (S 1))))
  | Numeral.Hexadecimal.Digits.Six _      => Some (S (S (S (S (S 1)))))
  | Numeral.Hexadecimal.Digits.Seven _    => Some (S (S (S (S (S (S 1))))))
  | Numeral.Hexadecimal.Digits.Eight _    => Some (S (S (S (S (S (S (S 1)))))))
  | Numeral.Hexadecimal.Digits.Nine _     => Some (S (S (S (S (S (S (S (S 1))))))))
  | Numeral.Hexadecimal.Digits.Ten _      => Some ten
  | Numeral.Hexadecimal.Digits.Eleven _   => Some (S ten)
  | Numeral.Hexadecimal.Digits.Twelve _   => Some (S (S ten))
  | Numeral.Hexadecimal.Digits.Thirteen _ => Some (S (S (S ten)))
  | Numeral.Hexadecimal.Digits.Fourteen _ => Some (S (S (S (S ten))))
  | Numeral.Hexadecimal.Digits.Fifteen _  => Some (S (S (S (S (S ten)))))
  end.

(* [d] with every digit 0, the same length. *)
(* [Numeral.Decimal.Digits -> Numeral.Decimal.Digits] *)
Fixpoint zeros (d : Numeral.Decimal.Digits) : Numeral.Decimal.Digits :=
  match d with
  | Numeral.Decimal.Digits.End      => Numeral.Decimal.Digits.End
  | Numeral.Decimal.Digits.Zero d'  => Numeral.Decimal.Digits.Zero (zeros d')
  | Numeral.Decimal.Digits.One d'   => Numeral.Decimal.Digits.Zero (zeros d')
  | Numeral.Decimal.Digits.Two d'   => Numeral.Decimal.Digits.Zero (zeros d')
  | Numeral.Decimal.Digits.Three d' => Numeral.Decimal.Digits.Zero (zeros d')
  | Numeral.Decimal.Digits.Four d'  => Numeral.Decimal.Digits.Zero (zeros d')
  | Numeral.Decimal.Digits.Five d'  => Numeral.Decimal.Digits.Zero (zeros d')
  | Numeral.Decimal.Digits.Six d'   => Numeral.Decimal.Digits.Zero (zeros d')
  | Numeral.Decimal.Digits.Seven d' => Numeral.Decimal.Digits.Zero (zeros d')
  | Numeral.Decimal.Digits.Eight d' => Numeral.Decimal.Digits.Zero (zeros d')
  | Numeral.Decimal.Digits.Nine d'  => Numeral.Decimal.Digits.Zero (zeros d')
  end.

(* A digit written by [keep] before the rest [d'] plus one, [r]; when that
 * rest carried ([r] is [None]), the next digit, written by [next], before
 * its zeros.
 *)
(* [(Numeral.Decimal.Digits -> Numeral.Decimal.Digits) ->
 *  (Numeral.Decimal.Digits -> Numeral.Decimal.Digits) ->
 *  Numeral.Decimal.Digits -> Option Numeral.Decimal.Digits -> Numeral.Decimal.Digits]
 *)
Definition carry :=
  fun (keep : Numeral.Decimal.Digits -> Numeral.Decimal.Digits)
    (next : Numeral.Decimal.Digits -> Numeral.Decimal.Digits)
    (d' : Numeral.Decimal.Digits)
    (r : Option Numeral.Decimal.Digits) .
    match r with
    | Some e => keep e
    | None   => next (zeros d')
    end.

(* [d] plus one, [None] when the carry passes the leading digit: every digit
 * of [d] was 9.
 *)
(* [Numeral.Decimal.Digits -> Option Numeral.Decimal.Digits] *)
Fixpoint next_digits (d : Numeral.Decimal.Digits) : Option Numeral.Decimal.Digits :=
  match d with
  | Numeral.Decimal.Digits.End      => None
  | Numeral.Decimal.Digits.Zero d'  =>
      Some (carry Numeral.Decimal.Digits.Zero Numeral.Decimal.Digits.One d' (next_digits d'))
  | Numeral.Decimal.Digits.One d'   =>
      Some (carry Numeral.Decimal.Digits.One Numeral.Decimal.Digits.Two d' (next_digits d'))
  | Numeral.Decimal.Digits.Two d'   =>
      Some (carry Numeral.Decimal.Digits.Two Numeral.Decimal.Digits.Three d' (next_digits d'))
  | Numeral.Decimal.Digits.Three d' =>
      Some (carry Numeral.Decimal.Digits.Three Numeral.Decimal.Digits.Four d' (next_digits d'))
  | Numeral.Decimal.Digits.Four d'  =>
      Some (carry Numeral.Decimal.Digits.Four Numeral.Decimal.Digits.Five d' (next_digits d'))
  | Numeral.Decimal.Digits.Five d'  =>
      Some (carry Numeral.Decimal.Digits.Five Numeral.Decimal.Digits.Six d' (next_digits d'))
  | Numeral.Decimal.Digits.Six d'   =>
      Some (carry Numeral.Decimal.Digits.Six Numeral.Decimal.Digits.Seven d' (next_digits d'))
  | Numeral.Decimal.Digits.Seven d' =>
      Some (carry Numeral.Decimal.Digits.Seven Numeral.Decimal.Digits.Eight d' (next_digits d'))
  | Numeral.Decimal.Digits.Eight d' =>
      Some (carry Numeral.Decimal.Digits.Eight Numeral.Decimal.Digits.Nine d' (next_digits d'))
  | Numeral.Decimal.Digits.Nine d'  =>
      match next_digits d' with
      | Some e => Some (Numeral.Decimal.Digits.Nine e)
      | None   => None
      end
  end.

Module convert. (* convert *)

Module into. (* convert.into *)

(* The decimal digits of [n], counted up from 1: [Nat] has no division by
 * ten to take them apart.
 *)
(* [Nat -> Numeral.Decimal.Digits] *)
Fixpoint digits (n : Nat) : Numeral.Decimal.Digits :=
  match n with
  | 1    => Numeral.Decimal.Digits.One Numeral.Decimal.Digits.End
  | S n' =>
      let d := digits n' in
      match next_digits d with
      | Some e => e
      | None   => Numeral.Decimal.Digits.One (zeros d)
      end
  end.

(* [n] as a literal, in decimal. *)
(* [Nat -> Numeral.Unsigned] *)
Definition numeral := fun (n : Nat) . Numeral.Unsigned.Decimal (convert.into.digits n).

End into. (* convert.into *)

Module from. (* convert.from *)

(* [acc] with the decimal digits [d] appended, most significant first. *)
(* [Option Nat -> Numeral.Decimal.Digits -> Option Nat] *)
Fixpoint decimal (acc : Option Nat) (d : Numeral.Decimal.Digits) : Option Nat :=
  match d with
  | Numeral.Decimal.Digits.End      => acc
  | Numeral.Decimal.Digits.Zero d'  => decimal (append_digit ten acc (decimal_value d)) d'
  | Numeral.Decimal.Digits.One d'   => decimal (append_digit ten acc (decimal_value d)) d'
  | Numeral.Decimal.Digits.Two d'   => decimal (append_digit ten acc (decimal_value d)) d'
  | Numeral.Decimal.Digits.Three d' => decimal (append_digit ten acc (decimal_value d)) d'
  | Numeral.Decimal.Digits.Four d'  => decimal (append_digit ten acc (decimal_value d)) d'
  | Numeral.Decimal.Digits.Five d'  => decimal (append_digit ten acc (decimal_value d)) d'
  | Numeral.Decimal.Digits.Six d'   => decimal (append_digit ten acc (decimal_value d)) d'
  | Numeral.Decimal.Digits.Seven d' => decimal (append_digit ten acc (decimal_value d)) d'
  | Numeral.Decimal.Digits.Eight d' => decimal (append_digit ten acc (decimal_value d)) d'
  | Numeral.Decimal.Digits.Nine d'  => decimal (append_digit ten acc (decimal_value d)) d'
  end.

(* [n] with the hexadecimal digits [h] appended, most significant first. *)
(* [Option Nat -> Numeral.Hexadecimal.Digits -> Option Nat] *)
Fixpoint hexadecimal (n : Option Nat) (h : Numeral.Hexadecimal.Digits) : Option Nat :=
  match h with
  | Numeral.Hexadecimal.Digits.End         => n
  | Numeral.Hexadecimal.Digits.Zero h'     =>
      hexadecimal (append_digit sixteen n (hexadecimal_value h)) h'
  | Numeral.Hexadecimal.Digits.One h'      =>
      hexadecimal (append_digit sixteen n (hexadecimal_value h)) h'
  | Numeral.Hexadecimal.Digits.Two h'      =>
      hexadecimal (append_digit sixteen n (hexadecimal_value h)) h'
  | Numeral.Hexadecimal.Digits.Three h'    =>
      hexadecimal (append_digit sixteen n (hexadecimal_value h)) h'
  | Numeral.Hexadecimal.Digits.Four h'     =>
      hexadecimal (append_digit sixteen n (hexadecimal_value h)) h'
  | Numeral.Hexadecimal.Digits.Five h'     =>
      hexadecimal (append_digit sixteen n (hexadecimal_value h)) h'
  | Numeral.Hexadecimal.Digits.Six h'      =>
      hexadecimal (append_digit sixteen n (hexadecimal_value h)) h'
  | Numeral.Hexadecimal.Digits.Seven h'    =>
      hexadecimal (append_digit sixteen n (hexadecimal_value h)) h'
  | Numeral.Hexadecimal.Digits.Eight h'    =>
      hexadecimal (append_digit sixteen n (hexadecimal_value h)) h'
  | Numeral.Hexadecimal.Digits.Nine h'     =>
      hexadecimal (append_digit sixteen n (hexadecimal_value h)) h'
  | Numeral.Hexadecimal.Digits.Ten h'      =>
      hexadecimal (append_digit sixteen n (hexadecimal_value h)) h'
  | Numeral.Hexadecimal.Digits.Eleven h'   =>
      hexadecimal (append_digit sixteen n (hexadecimal_value h)) h'
  | Numeral.Hexadecimal.Digits.Twelve h'   =>
      hexadecimal (append_digit sixteen n (hexadecimal_value h)) h'
  | Numeral.Hexadecimal.Digits.Thirteen h' =>
      hexadecimal (append_digit sixteen n (hexadecimal_value h)) h'
  | Numeral.Hexadecimal.Digits.Fourteen h' =>
      hexadecimal (append_digit sixteen n (hexadecimal_value h)) h'
  | Numeral.Hexadecimal.Digits.Fifteen h'  =>
      hexadecimal (append_digit sixteen n (hexadecimal_value h)) h'
  end.

(* The number a literal spells, in decimal or hexadecimal; [None] for 0,
 * which is no [Nat].
 *)
(* [Numeral.Unsigned -> Option Nat] *)
Definition numeral := fun (u : Numeral.Unsigned) .
  match u with
  | Numeral.Unsigned.Decimal d     => convert.from.decimal None d
  | Numeral.Unsigned.Hexadecimal h => convert.from.hexadecimal None h
  end.

End from. (* convert.from *)

End convert. (* convert *)

Module successor. (* successor *)

(* successor.injectivity *)
Lemma injectivity
  : forall {m : Nat} {n : Nat}, S m = S n -> m = n.
Proof.
  intros m n e.
  let f := fun (x : Nat) . match x with | 1 => m | S y => y end.
  congru f, e |- e'.
  simpl in e'.
  ipso e'.
Qed.

Module order. (* successor.order *)

(* "Strict" names the order preserved, not a direction: a strictly monotone
 * function carries [<] to [<] (equality excluded), a monotone one [<=] to
 * [<=]. The reversed [>] is [<] read from the other side and needs no law
 * of its own.
 *)
(* successor.order.monotonicity *)
Theorem monotonicity
  : forall {m : Nat} {n : Nat},
      m < n -> S m < S n.
Proof.
  intros m n h.
  simpl ( _ < _ ) in h.
  match h with | k e end.
  simpl ( _ < _ ) in |- *.
  exists k.
  simpl in |- *.
  leibniz e in |- *.
  quod idem est.
Qed.

Module monotonicity. (* successor.order.monotonicity *)

(* successor.order.monotonicity.inversion *)
Lemma inversion
  : forall {m : Nat} {n : Nat}, S m < S n -> m < n.
Proof.
  intros m n h.
  simpl ( _ < _ ) in h.
  match h with | k e end.
  simpl in e.
  let proof e' := successor.injectivity e.
  simpl ( _ < _ ) in |- *.
  exists &k.
  ipso &e'.
Qed.

End monotonicity. (* successor.order.monotonicity *)

End order. (* successor.order *)

End successor. (* successor *)

Module addition. (* addition *)

(* addition.associativity *)
Theorem associativity
  : forall (l : Nat) (m : Nat) (n : Nat), (l + m) + n = l + (m + n).
Proof.
  intros l m n.
  match l with | | l' by IH end per Nat.induction.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

(* addition.commutativity *)
Theorem commutativity : forall (m : Nat) (n : Nat), m + n = n + m.
Proof.
  intros m n.
  match m with
  |
  | m' by IH
  end per Nat.induction.
  -
    simpl in |- *.
    match n with
    |
    | n' by IH2
    end per Nat.induction.
    +
      simpl in |- *.
      quod idem est.
    +
      simpl in |- *.
      leibniz (symm IH2) in |- *.
      quod idem est.
  -
    simpl in |- *.
    leibniz IH in |- *.
    rm IH.
    match n with
    |
    | n' by IH2
    end per Nat.induction.
    +
      simpl in |- *.
      quod idem est.
    +
      simpl in |- *.
      leibniz (symm IH2) in |- *.
      quod idem est.
Qed.

Module identity. (* addition.identity *)

(* addition.identity.absence *)
Theorem absence : forall (k : Nat) (n : Nat), ~ (k + n = n).
Proof.
  intros k n.
  match n with
  |
  | n' by IH
  end per Nat.induction.
  -
    simpl (~ _) in |- *.
    intro e.
    leibniz (addition.commutativity k 1) in e.
    simpl in e.
    ex e quodlibet.
  -
    simpl (~ _) in |- *.
    intro e.
    leibniz (addition.commutativity k (S n')) in e.
    simpl in e.
    let proof e' := successor.injectivity e.
    leibniz (addition.commutativity n' k) in e'.
    simpl (~ _) in IH.
    ipso (modus ponens IH, e').
Qed.

End identity. (* addition.identity *)

Module left. (* addition.left *)

(* addition.left.cancellation *)
Theorem cancellation
  : forall {m : Nat} {n : Nat} {k : Nat}, m + n = m + k -> n = k.
Proof.
  intros m n k.
  match m with
  |
  | m' by IH
  end per Nat.induction.
  - simpl in |- *.
    intro e.
    ipso (successor.injectivity e).
  - simpl in |- *.
    intro e.
    let proof e' := successor.injectivity e.
    ipso (modus ponens IH, e').
Qed.

(* addition.left.commutativity *)
Lemma commutativity
  : forall (l : Nat) (m : Nat) (n : Nat), l + (m + n) = m + (l + n).
Proof.
  intros l m n.
  leibniz (addition.commutativity l (m + n)) in |- *.
  leibniz (addition.associativity m n l)     in |- *.
  leibniz (addition.commutativity n l)       in |- *.
  quod idem est.
Qed.

End left. (* addition.left *)

Module right. (* addition.right *)

(* addition.right.cancellation *)
Theorem cancellation
  : forall {m : Nat} {n : Nat} {k : Nat}, m + n = k + n -> m = k.
Proof.
  intros m n k e.
  leibniz (addition.commutativity k n) in e.
  leibniz (addition.commutativity m n) in e.
  ipso (addition.left.cancellation e).
Qed.

(* addition.right.commutativity *)
Lemma commutativity
  : forall (l : Nat) (m : Nat) (n : Nat), (l + m) + n = (l + n) + m.
Proof.
  intros l m n.
  leibniz (addition.associativity l m n) in |- *.
  leibniz (addition.associativity l n m) in |- *.
  leibniz (addition.commutativity m n)   in |- *.
  quod idem est.
Qed.

(* A successor on the right comes out, as one on the left does by the
 * definition of [add].
 *)
(* addition.right.successor *)
Theorem successor
  : forall (m : Nat) (n : Nat), m + S n = S (m + n).
Proof.
  intros m n.
  leibniz (addition.commutativity m (S n)) in |- *.
  simpl in |- *.
  leibniz (addition.commutativity n m) in |- *.
  quod idem est.
Qed.

End right. (* addition.right *)

(* addition.successor *)
Theorem successor
  : forall (m : Nat) (n : Nat), S m + S n = S (S (m + n)).
Proof.
  intros m n.
  simpl in |- *.
  leibniz (addition.right.successor &m &n) in |- *.
  quod idem est.
Qed.

(* addition.interchange *)
Theorem interchange
  : forall (a : Nat) (b : Nat) (c : Nat) (d : Nat),
      (a + b) + (c + d) = (a + c) + (b + d).
Proof.
  intros a b c d.
  leibniz (addition.associativity a b (c + d))    in |- *.
  leibniz (addition.left.commutativity b c d)     in |- *.
  leibniz <- (addition.associativity a c (b + d)) in |- *.
  quod idem est.
Qed.

(* addition.cancellativity *)
Theorem cancellativity
  : forall (m : Nat) (n : Nat) (k : Nat),
    (m + n = m + k -> n = k) /\ (m + n = k + n -> m = k).
Proof.
  intros m n k.
  divide et impera.
  - ipso (@addition.left.cancellation  m n k).
  - ipso (@addition.right.cancellation m n k).
Qed.

Module order. (* addition.order *)

(* addition.order.extensivity *)
Theorem extensivity : forall (m : Nat) (k : Nat), m < m + k.
Proof.
  intros m k.
  simpl ( _ < _ ) in |- *.
  exists k.
  quod idem est.
Qed.

(* addition.order.monotonicity *)
Theorem monotonicity
  : forall (k : Nat) (m : Nat) (n : Nat), m < n -> k + m < k + n.
Proof.
  intros k m n h.
  simpl ( _ < _ ) in h.
  match h with | d e end.
  simpl ( _ < _ ) in |- *.
  exists d.
  leibniz (addition.associativity k m d) in |- *.
  leibniz e in |- *.
  quod idem est.
Qed.

End order. (* addition.order *)

End addition. (* addition *)

Module order. (* order *)

Module strict. (* order.strict *)

(* order.strict.irreflexivity *)
Theorem irreflexivity : forall (n : Nat), ~ (n < n).
Proof.
  simpl (~ _) in |- *.

  intros n h.
  simpl ( _ < _ ) in h.

  match h with
  | k e
  end.
  leibniz (addition.commutativity n k) in e.

  let proof i := addition.identity.absence k n.
  simpl (~ _) in i.

  modus ponens i, e |- falso.

  ex falso quodlibet.
Qed.

(* order.strict.transitivity *)
Theorem transitivity
  : forall {l : Nat} {m : Nat} {n : Nat},
      l < m -> m < n -> l < n.
Proof.
  intros l m n h1 h2.

  simpl ( _ < _ ) in h1, h2.

  match h1 with
  | k1 e1
  end.

  match h2 with
  | k2 e2
  end.

  simpl ( _ < _ ) in |- *.

  exists (k1 + k2).

  let proof a := symm (addition.associativity l k1 k2).
  leibniz a, e1 in |- *.

  ipso e2.
Qed.

(* Trichotomy, "cut in three": for any [m] and [n], exactly one of
 * [m < n], [m = n], [n < m] holds. This theorem is the "at
 * least one" half; "at most one" is [order.strict.irreflexivity] with
 * [Comparable.order.strict.asymmetry].
 *)
(* order.strict.trichotomy *)
Theorem trichotomy
  : forall (m : Nat) (n : Nat), (m < n) \/ (m = n) \/ (n < m).
Proof.
  intro m.
  match m with | | m' by IH end per Nat.induction;
  intro n; match n with | | n' end.
  -
    let proof id
      : 1 = 1
      := refl 1.
    ipso (disjoin _, (disjoin id, _)).
  -
    lemma facto : 1 < Successor &n'.
    {
      simpl ( _ < _ ) in |- *.
      exists n'.
      simpl in |- *.
      quod idem est.
    }
    ipso (disjoin facto, _).
  -
    lemma facto : 1 < Successor &m'.
    {
      simpl ( _ < _ ) in |- *.
      exists m'.
      simpl in |- *.
      quod idem est.
    }
    ipso (disjoin _, (disjoin _, facto)).
  -
    let proof t := IH n'.
    match t with | lt | rest end.
    +
      ipso (disjoin (successor.order.monotonicity &lt), _).
    +
      match rest with | eq | gt end.
      *
        lemma facto : Successor &m' = Successor &n'.
        {
          leibniz &eq in |- *.
          quod idem est.
        }
        ipso (disjoin _, (disjoin facto, _)).
      *
        ipso (disjoin _, (disjoin _, (successor.order.monotonicity &gt))).
Qed.

(* Descending from [n] cannot go on for ever, since [One] has nothing below
 * it and each step down lands on a smaller [Nat]. Every
 * [Accessible.introduction] is built outright, never carried along an
 * equation that a lemma proves, and the proof ends in [Defined]: a descent on
 * [<] then reduces in Rocq, the facts about [<] it passes on being only ever
 * handed along, never taken apart.
 *)
(* order.strict.wellfoundedness *)
Theorem wellfoundedness : forall (n : Nat), Accessible (<) n.
Proof.
  lemma empty : forall (y : Nat), y < 1 -> Falsum.
  {
    intros y h.
    match &h with | k e end.
    match &y with | | y' end; simpl in &e; ex &e quodlibet.
  }
  lemma narrowing : forall (z : Nat) (y : Nat) (n : Nat), z < y -> y < Successor n -> z < n.
  {
    intros z y n s h.
    match &h with | k e end.
    leibniz (addition.commutativity &y &k) in &e.
    match &k with | | k' end.
    - simpl in &e.
      let proof e' := successor.injectivity &e.
      leibniz &e' in &s.
      ipso &s.
    - simpl in &e.
      let proof e' := successor.injectivity &e.
      lemma smaller : &y < &n.
      {
        simpl ( _ < _ ) in |- *.
        exists &k'.
        leibniz (addition.commutativity &y &k') in |- *.
        ipso &e'.
      }
      ipso (order.strict.transitivity &s &smaller).
  }
  lemma below : forall (n : Nat) (y : Nat), y < n -> Accessible (<) y.
  {
    intro n.
    match &n with | | n' by IH end per Nat.induction.
    - intros y h.
      ipso (match &empty &y &h return Accessible (<) &y with end).
    - intros y h.
      ipso
        (Accessible.introduction
          (fun (z : Nat) (s : z < &y) . &IH z (&narrowing z &y &n' s &h))).
  }
  intros n.
  ipso (Accessible.introduction (fun (z : Nat) (s : z < &n) . &below &n z s)).
Defined.

End strict. (* order.strict *)

(* order.discreteness *)
Theorem discreteness
  : forall (m : Nat) (n : Nat), m < S n <-> m <= n.
Proof.
  intros m n.
  divide et impera.
  - intro h.
    simpl ( _ < _ ) in h.
    match h with | k e end.
    simpl ( _ <= _ ) in |- *.
    match k with | | k' end.
    + leibniz (addition.commutativity m 1) in e.
      simpl in e.
      ipso (disjoin (successor.injectivity e), _).
    + leibniz (addition.right.successor m k') in e.
      lemma below : m < n.
      {
        simpl ( _ < _ ) in |- *.
        exists k'.
        ipso (successor.injectivity e).
      }
      ipso (disjoin _, &below).
  - intro h.
    simpl ( _ <= _ ) in h.
    simpl ( _ < _ ) in |- *.
    match h with | e | lt end.
    + exists 1.
      leibniz e in |- *.
      leibniz (addition.commutativity n 1) in |- *.
      simpl in |- *.
      quod idem est.
    + simpl ( _ < _ ) in lt.
      match &lt with | k e end.
      exists (S k).
      leibniz (addition.right.successor m k) in |- *.
      leibniz e in |- *.
      quod idem est.
Qed.

End order. (* order *)

Module multiplication. (* multiplication *)

(* multiplication.commutativity *)
Theorem commutativity : forall (m : Nat) (n : Nat), m * n = n * m.
Proof.
  intros m n.
  match m with | | m' by IH end
      per Nat.induction;
      simpl in |- *.
  -
    match n with | | n' by IH2 end
        per Nat.induction;
        simpl in |- *.
    +
      quod idem est.
    +
      let proof IH2' := symm IH2.
      leibniz IH2'
              in |- *.
      quod idem est.
  -
    leibniz IH in |- *.
    rm IH.
    match n with | | n' by IH2 end
        per Nat.induction;
        simpl in |- *.
    +
      quod idem est.
    +
      symm in IH2.
      leibniz IH2
          in |- *.
      leibniz (addition.left.commutativity n' m' (n' * m'))
          in |- *.
      quod idem est.
Qed.

Module left. (* multiplication.left *)

Module distributivity. (* multiplication.left.distributivity *)

Module over. (* multiplication.left.distributivity.over *)

(* multiplication.left.distributivity.over.addition *)
Theorem addition
  : forall (l : Nat) (m : Nat) (n : Nat),
      l * (m + n) = (l * m) + (l * n).
Proof.
  intros l m n.
  match l with | | l' by IH end per Nat.induction; simpl in |- *.
  -
    quod idem est.
  -
    leibniz IH in |- *.
    leibniz (addition.associativity m n ((l' * m) + (l' * n))) in |- *.
    leibniz (addition.left.commutativity n (l' * m) (l' * n))  in |- *.
    leibniz (addition.associativity m (l' * m) (n + (l' * n))) in |- *.
    quod idem est.
Qed.

End over. (* multiplication.left.distributivity.over *)

End distributivity. (* multiplication.left.distributivity *)

(* multiplication.left.commutativity *)
Lemma commutativity
  : forall (l : Nat) (m : Nat) (n : Nat), l * (m * n) = m * (l * n).
Proof.
  intros l m n.
  match l with | | l' by IH end per Nat.induction; simpl in |- *.
  - quod idem est.
  - leibniz IH in |- *.
    leibniz (multiplication.left.distributivity.over.addition m n (l' * n)) in |- *.
    quod idem est.
Qed.

Module order. (* multiplication.left.order *)

(* multiplication.left.order.monotonicity *)
Theorem monotonicity
  : forall (k : Nat) (m : Nat) (n : Nat),
      m < n -> k * m < k * n.
Proof.
  intros k m n h.
  simpl ( _ < _ ) in h.
  match h with | d e end.
  simpl ( _ < _ ) in |- *.
  exists (k * d).
  let proof dist := symm
                (multiplication.left.distributivity.over.addition k m d).
  leibniz dist in |- *.
  leibniz e    in |- *.
  quod idem est.
Qed.

End order. (* multiplication.left.order *)

(* multiplication.left.cancellation *)
Theorem cancellation
  : forall {m : Nat} {n : Nat} {k : Nat}, m * n = m * k -> n = k.
Proof.
  intros m n k e.
  let proof t := order.strict.trichotomy n k.
  match t with | lt | rest end.
  - let proof lt'
      := multiplication.left.order.monotonicity m n k &lt.
    let proof i
      := order.strict.irreflexivity (m * k).
    simpl (~ _) in i.
    leibniz e in lt'.
    modus ponens i, lt' |- falso.
    ex falso quodlibet.
  - match rest with | eq | gt end.
    + ipso &eq.
    + let proof gt' := multiplication.left.order.monotonicity m k n &gt.
      leibniz e in gt'.
      let proof i := order.strict.irreflexivity (m * k).
      simpl (~ _) in i.
      modus ponens i, gt' |- falso.
      ex falso quodlibet.
Qed.

End left. (* multiplication.left *)

Module right. (* multiplication.right *)

Module distributivity. (* multiplication.right.distributivity *)

Module over. (* multiplication.right.distributivity.over *)

(* multiplication.right.distributivity.over.addition *)
Theorem addition
  : forall (l : Nat) (m : Nat) (n : Nat),
      (m + n) * l = (m * l) + (n * l).
Proof.
  intros l m n.
  leibniz (multiplication.commutativity (m + n) l)                 in |- *.
  leibniz (multiplication.left.distributivity.over.addition l m n) in |- *.
  leibniz (multiplication.commutativity l m)                       in |- *.
  leibniz (multiplication.commutativity l n)                       in |- *.
  quod idem est.
Qed.

End over. (* multiplication.right.distributivity.over *)

End distributivity. (* multiplication.right.distributivity *)

(* multiplication.right.cancellation *)
Theorem cancellation
  : forall {m : Nat} {n : Nat} {k : Nat}, m * n = k * n -> m = k.
Proof.
  intros m n k e.
  leibniz (multiplication.commutativity m n) in e.
  leibniz (multiplication.commutativity k n) in e.
  ipso (multiplication.left.cancellation e).
Qed.

(* multiplication.right.commutativity *)
Lemma commutativity
  : forall (l : Nat) (m : Nat) (n : Nat), (l * m) * n = (l * n) * m.
Proof.
  intros l m n.
  leibniz (multiplication.commutativity (l * m) n)  in |- *.
  leibniz (multiplication.commutativity (l * n) m)  in |- *.
  leibniz (multiplication.left.commutativity n l m) in |- *.
  leibniz (multiplication.left.commutativity m l n) in |- *.
  leibniz (multiplication.commutativity n m)        in |- *.
  quod idem est.
Qed.

End right. (* multiplication.right *)

(* multiplication.associativity *)
Theorem associativity
  : forall (l : Nat) (m : Nat) (n : Nat),
    (l * m) * n = l * (m * n).
Proof.
  intros l m n.
  match l with | | l' by IH end per Nat.induction; simpl in |- *.
  -
    quod idem est.
  -
    leibniz (multiplication.right.distributivity.over.addition n m (l' * m)) in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

(* multiplication.identity *)
Theorem identity
  : forall (n : Nat), (1 * n = n) /\ (n * 1 = n).
Proof.
  intros n.
  divide et impera.
  - simpl in |- *.
    quod idem est.
  - leibniz (multiplication.commutativity n 1) in |- *.
    simpl in |- *.
    quod idem est.
Qed.

Module identity. (* multiplication.identity *)

(* multiplication.identity.factorization *)
Theorem factorization
  : forall {k : Nat} {j : Nat}, k * j = 1 -> k = 1 /\ j = 1.
Proof.
  intros k j e.
  match k with | | k' end; simpl in e.
  - divide et impera.
    + quod idem est.
    + ipso e.
  - match j with
    |
    | j' end.
    + simpl in e.
      ex e quodlibet.
    + simpl in e.
      ex e quodlibet.
Qed.

End identity. (* multiplication.identity *)

Module distributivity. (* multiplication.distributivity *)

Module over. (* multiplication.distributivity.over *)

(* multiplication.distributivity.over.addition *)
Theorem addition
  : forall (a : Nat) (b : Nat) (c : Nat) (d : Nat),
      (a + b) * (c + d) = ((a * c) + (a * d)) + ((b * c) + (b * d)).
Proof.
  intros a b c d.
  leibniz (multiplication.right.distributivity.over.addition (c + d) a b) in |- *.
  leibniz (multiplication.left.distributivity.over.addition a c d)        in |- *.
  leibniz (multiplication.left.distributivity.over.addition b c d)        in |- *.
  quod idem est.
Qed.

End over. (* multiplication.distributivity.over *)

End distributivity. (* multiplication.distributivity *)

(* multiplication.cancellativity *)
Theorem cancellativity
  : forall (m : Nat) (n : Nat) (k : Nat),
      (m * n = m * k -> n = k)
    /\ (m * n = k * n -> m = k).
Proof.
  intros m n k.
  divide et impera.
  - ipso (@multiplication.left.cancellation  m n k).
  - ipso (@multiplication.right.cancellation m n k).
Qed.

End multiplication. (* multiplication *)

Module power. (* power *)

(* power.identity *)
Lemma identity : forall (m : Nat), m ^ 1 = m.
Proof.
  intros m. simpl in |- *. quod idem est.
Qed.

(* power.annihilation *)
Lemma annihilation : forall (n : Nat), 1 ^ n = 1.
Proof.
  intros n.
  match n with | | n' by IH end per Nat.induction; simpl in |- *.
  - quod idem est.
  - ipso IH.
Qed.

Module exponent. (* power.exponent *)

(* power.exponent.addition *)
Theorem addition
  : forall (m : Nat) (a : Nat) (b : Nat),
      m ^ a * m ^ b = m ^ (a + b).
Proof.
  intros m a b.
  match a with
  |
  | a' by IH
  end per Nat.induction.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    leibniz (multiplication.associativity m (m ^ a') (m ^ b)) in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

(* power.exponent.multiplication *)
Theorem multiplication
  : forall (m : Nat) (a : Nat) (b : Nat),
      (m ^ a) ^ b = m ^ (a * b).
Proof.
  intros m a b.
  match b with | | b' by IH end per Nat.induction.
  -
    leibniz (multiplication.commutativity a 1) in |- *.
    simpl in |- *.
    quod idem est.
  -
    leibniz -> (multiplication.commutativity a (S b'))
            in |- *.
    simpl   in |- *.
    leibniz -> (multiplication.commutativity b' a)
            in |- *.
    leibniz <- (power.exponent.addition m a (a * b'))
            in |- *.
    leibniz -> IH
            in |- *.
    quod idem est.
Qed.

End exponent. (* power.exponent *)

Module distributivity. (* power.distributivity *)

Module over. (* power.distributivity.over *)

(* power.distributivity.over.multiplication *)
Theorem multiplication
  : forall (m : Nat) (n : Nat) (a : Nat),
      (m * n) ^ a = m ^ a * n ^ a.
Proof.
  intros m n a.
  match a with
  |
  | a' by IH
  end per Nat.induction.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    leibniz IH in |- *.
    leibniz (multiplication.associativity m n (m ^ a' * n ^ a')) in |- *.
    leibniz (multiplication.left.commutativity n (m ^ a') (n ^ a')) in |- *.
    leibniz (multiplication.associativity m (m ^ a') (n * n ^ a')) in |- *.
    quod idem est.
Qed.

End over. (* power.distributivity.over *)

End distributivity. (* power.distributivity *)

End power. (* power *)

Module comparison. (* comparison *)

Module strict. (* comparison.strict *)

Module forward. (* comparison.strict.forward *)

(* comparison.strict.forward.specification *)
Lemma specification
  : forall {m : Nat} {n : Nat}, compare m n = Comparison.Lt -> m < n.
Proof.
  intros m.
  match m with
  |
  | m' by IH
  end per Nat.induction; intro n;
  match n with
  |
  | n' end;
  simpl in |- *; intro e.
  -
    ex e quodlibet.
  -
    simpl ( _ < _ ) in |- *.
    exists n'.
    simpl in |- *.
    quod idem est.
  -
    ex e quodlibet.
  -
    ipso (successor.order.monotonicity (IH n' e)).
Qed.

End forward. (* comparison.strict.forward *)

Module backward. (* comparison.strict.backward *)

(* comparison.strict.backward.specification *)
Lemma specification
  : forall {m : Nat} {n : Nat}, m < n -> compare m n = Comparison.Lt.
Proof.
  intros m.
  match m with | | m' by IH end per Nat.induction; intro n;
  match n with | | n' end; intro h; simpl in |- *.
  +
    let proof i := order.strict.irreflexivity 1.
    simpl (~ _) in i.
    modus ponens i, h |- f.
    ex f quodlibet.
  +
    quod idem est.
  +
    simpl ( _ < _ ) in h.
    match h with | k e end.
    simpl in e.
    ex e quodlibet.
  +
    ipso (IH n' (successor.order.monotonicity.inversion h)).
Qed.

End backward. (* comparison.strict.backward *)

End strict. (* comparison.strict *)

Module equality. (* comparison.equality *)

Module forward. (* comparison.equality.forward *)

(* comparison.equality.forward.specification *)
Lemma specification
  : forall {m : Nat} {n : Nat}, compare m n = Comparison.Eq -> m = n.
Proof.
  intros m.
  match m with | | m' by IH end per Nat.induction; intro n;
  match n with | | n' end; intro e; simpl in e.
  + quod idem est.
  + ex e quodlibet.
  + ex e quodlibet.
  + leibniz (IH n' e) in |- *.
    quod idem est.
Qed.

End forward. (* comparison.equality.forward *)

Module backward. (* comparison.equality.backward *)

(* comparison.equality.backward.specification *)
Lemma specification
  : forall {m : Nat} {n : Nat}, m = n -> compare m n = Comparison.Eq.
Proof.
  intros m n e.
  leibniz e in |- *.
  rm e.
  match n with | | n' by IH end per Nat.induction.
  -
    simpl in |- *.
    quod idem est.
  -
    simpl in |- *.
    ipso IH.
Qed.

End backward. (* comparison.equality.backward *)

End equality. (* comparison.equality *)

(* comparison.specification *)
Theorem specification
  : forall (m : Nat) (n : Nat),
      (compare m n = Comparison.Lt <-> m < n) /\ (compare m n = Comparison.Eq <-> m = n).
Proof.
  intros m n.
  divide et impera; divide et impera.
  - ipso (@comparison.strict.forward.specification    m n).
  - ipso (@comparison.strict.backward.specification   m n).
  - ipso (@comparison.equality.forward.specification  m n).
  - ipso (@comparison.equality.backward.specification m n).
Qed.

(* comparison.antisymmetry *)
Theorem antisymmetry
  : forall (m : Nat) (n : Nat), compare m n = Comparison.transpose (compare n m).
Proof.
  intros m.
  match m with | | m' by IH end per Nat.induction;
      intros n;
  match n with | | n' end;
      simpl in |- *.
  - quod idem est.
  - quod idem est.
  - quod idem est.
  - ipso (IH n').
Qed.

Module maximum. (* comparison.maximum *)

Module right. (* comparison.maximum.right *)

(* comparison.maximum.right.identity *)
Lemma identity : forall (n : Nat), max n 1 = n.
Proof.
  intros n.
  simpl Comparable.max in |- *.
  match (compare n 1) with | | | end |- c.
  - let proof lt := comparison.strict.forward.specification c.
    simpl ( _ < _ ) in lt.
    match &lt with | k e end.
    match n with
    |
    | n' end; simpl in e; ex e quodlibet.
  - quod idem est.
  - quod idem est.
Qed.

End right. (* comparison.maximum.right *)

Module left. (* comparison.maximum.left *)

(* comparison.maximum.left.identity *)
Lemma identity : forall (n : Nat), max 1 n = n.
Proof.
  intros n.
  simpl Comparable.max in |- *.
  match n with | | n' end; simpl in |- *; quod idem est.
Qed.

End left. (* comparison.maximum.left *)

(* comparison.maximum.identity *)
Theorem identity
  : forall (n : Nat), (max 1 n = n) /\ (max n 1 = n).
Proof.
  intros n.
  divide et impera.
  - ipso (comparison.maximum.left.identity  n).
  - ipso (comparison.maximum.right.identity n).
Qed.

End maximum. (* comparison.maximum *)

End comparison. (* comparison *)

Module equality. (* equality *)

(* equality.decidability *)
Theorem decidability
  : forall (m : Nat) (n : Nat), m = n \/ ~ (m = n).
Proof.
  intros m n.
  match (compare m n) with | | | end |- e.
  - lemma facto : ~ (&m = &n).
    {
      simpl (~ _) in |- *.
      intro h.
      let proof b := comparison.equality.backward.specification h.
      leibniz e in b.
      ex b quodlibet.
    }
    ipso (disjoin _, facto).
  - ipso (disjoin (comparison.equality.forward.specification e), _).
  - lemma facto : ~ (&m = &n).
    {
      simpl (~ _) in |- *.
      intro h.
      let proof b := comparison.equality.backward.specification h.
      leibniz e in b.
      ex b quodlibet.
    }
    ipso (disjoin _, facto).
Qed.

(* equality.uniqueness *)
Theorem uniqueness
  : forall (m : Nat) (n : Nat) (p : m = n) (q : m = n), p = q.
Proof.
  intros m n p q.
  ipso (Identity.hedberg.uniqueness equality.decidability m n p q).
Qed.

End equality. (* equality *)

Module subtraction. (* subtraction *)

(* subtraction.truncation *)
Theorem truncation
  : forall {m : Nat} {n : Nat}, m <= n -> sub m n = None.
Proof.
  intros m n h.
  simpl ( _ <= _ ) in h.
  match h with | e | lt end.
  -
    leibniz e in |- *.
    rm e.
    match n with | | n' by IH end
        per Nat.induction;
        simpl in |- *.
    + quod idem est.
    + ipso IH.
  -
    simpl ( _ < _ ) in lt.
    match &lt with | k e end.
    let proof e' := symm e.
    leibniz e' in |- *.
    rm e e'.
    match m with | | m' by IH end
        per Nat.induction;
        simpl in |- *.
    + quod idem est.
    + ipso IH.
Qed.

Module inversion. (* subtraction.inversion *)

(* subtraction.inversion.addition *)
Theorem addition
  : forall (m : Nat) (n : Nat), sub (m + n) n = Some m.
Proof.
  intros m n.
  match n with | | n' by IH end per Nat.induction.
  - leibniz (addition.commutativity m 1) in |- *.
    simpl in |- *.
    quod idem est.
  - leibniz (addition.commutativity m (S n')) in |- *.
    simpl in |- *.
    leibniz (addition.commutativity n' m) in |- *.
    ipso IH.
Qed.

End inversion. (* subtraction.inversion *)

(* subtraction.cancellation *)
Theorem cancellation
  : forall (k : Nat) (m : Nat) (n : Nat), sub (k + m) (k + n) = sub m n.
Proof.
  intros k m n.
  match k with | | k' by IH end per Nat.induction; simpl in |- *.
  - quod idem est.
  - ipso IH.
Qed.

Module forward. (* subtraction.forward *)

(* subtraction.forward.specification *)
Lemma specification
  : forall {m : Nat} {n : Nat} {k : Nat}, sub m n = Some k -> n + k = m.
Proof.
  intros m.
  match m with
  |
  | m' by IH
  end per Nat.induction.
  -
    intros n k e.
    simpl in e.
    ex e quodlibet.
  -
    intros n k.
    simpl in |- *.
    match n with
    |
    | n' end.
    +
      intro e.
      let proof e' := Option.some.injectivity e.
      leibniz e' in |- *.
      simpl in |- *.
      quod idem est.
    +
      intro e.
      simpl in |- *.
      leibniz (IH n' k e) in |- *.
      quod idem est.
Qed.

End forward. (* subtraction.forward *)

Module backward. (* subtraction.backward *)

(* subtraction.backward.specification *)
Lemma specification
  : forall {m : Nat} {n : Nat} {k : Nat}, n + k = m -> sub m n = Some k.
Proof.
  intros m n k e.
  symm in e.
  leibniz e in |- *.
  leibniz (addition.commutativity n k) in |- *.
  ipso (subtraction.inversion.addition k n).
Qed.

End backward. (* subtraction.backward *)

(* subtraction.specification *)
Theorem specification
  : forall (m : Nat) (n : Nat) (k : Nat), sub m n = Some k <-> n + k = m.
Proof.
  intros m n k.
  divide et impera.
  - ipso (@subtraction.forward.specification  m n k).
  - ipso (@subtraction.backward.specification m n k).
Qed.

Module saturating. (* subtraction.saturating *)

(* subtraction.saturating.truncation *)
Theorem truncation
  : forall {m : Nat} {n : Nat}, m <= n -> saturating_sub m n = 1.
Proof.
  intros m n h.
  simpl saturating_sub in |- *.
  leibniz (subtraction.truncation h) in |- *.
  simpl in |- *.
  quod idem est.
Qed.

Module inversion. (* subtraction.saturating.inversion *)

(* subtraction.saturating.inversion.addition *)
Theorem addition
  : forall (m : Nat) (n : Nat), saturating_sub (m + n) n = m.
Proof.
  intros m n.
  simpl saturating_sub in |- *.
  leibniz (subtraction.inversion.addition m n) in |- *.
  simpl in |- *.
  quod idem est.
Qed.

End inversion. (* subtraction.saturating.inversion *)

(* subtraction.saturating.specification *)
Theorem specification
  : forall {m : Nat} {n : Nat}, n < m -> n + saturating_sub m n = m.
Proof.
  intros m n h.
  simpl ( _ < _ ) in h.
  match h with
  | k e
  end.
  simpl saturating_sub in |- *.
  leibniz (subtraction.backward.specification e) in |- *.
  simpl in |- *.
  ipso e.
Qed.

End saturating. (* subtraction.saturating *)

End subtraction. (* subtraction *)

End Nat. (* Nat *)

Abbreviation Nat := Nat.T.

Export (notations) Nat.

(* A number of the type is written in decimal or hexadecimal under its scope,
 * [3%n] or [0x1F%n], and a closed one prints in decimal; [0%n] is refused. A
 * literal is built in full, one ctor per unit, so one of 5000 or more draws a
 * warning.
 *)
Number Notation Nat.T Nat.convert.from.numeral Nat.convert.into.numeral (warning after 5000)
  : jw_nat_scope.

(* Where a [Nat] is expected, a literal or a notation reads in this scope
 * without its [%n].
 *)
Bind Scope jw_nat_scope with Nat.T.

Instance Nat_less_than_well_founded
  : WellFounded (<)%n :=
  {| WellFounded.accessibility := Nat.order.strict.wellfoundedness |}.

Instance Nat_comparable
  : Comparable Nat.compare (<)%n :=
  {| Comparable.transitivity  := @Nat.order.strict.transitivity
   ; Comparable.specification := Nat.comparison.specification
   ; Comparable.antisymmetry  := Nat.comparison.antisymmetry |}.

Instance Nat_add_semigroup
  : Semigroup Nat.add :=
  {| Semigroup.associativity := Nat.addition.associativity |}.

Instance Nat_add_cancellative
  : Cancellative Nat.add :=
  {| Cancellative.cancellativity := Nat.addition.cancellativity |}.

Instance Nat_mul_cancellative
  : Cancellative Nat.mul :=
  {| Cancellative.cancellativity := Nat.multiplication.cancellativity |}.

Instance Nat_mul_monoid
  : Monoid Nat.mul Nat.One :=
  {| Monoid.semigroup :=
      {| Semigroup.associativity := Nat.multiplication.associativity |}
   ; Monoid.identity := Nat.multiplication.identity |}.

Instance Nat_add_commutative
  : Commutative Nat.add :=
  {| Commutative.commutativity := Nat.addition.commutativity |}.

Instance Nat_mul_commutative
  : Commutative Nat.mul :=
  {| Commutative.commutativity := Nat.multiplication.commutativity |}.

Instance Nat_min_semigroup
  : Semigroup Nat.min :=
  {| Semigroup.associativity := Comparable.minimum.associativity |}.

Instance Nat_max_monoid
  : Monoid Nat.max Nat.One :=
  {| Monoid.semigroup :=
      {| Semigroup.associativity := Comparable.maximum.associativity |}
   ; Monoid.identity := Nat.comparison.maximum.identity |}.

Instance Nat_min_commutative
  : Commutative Nat.min :=
  {| Commutative.commutativity := Comparable.minimum.commutativity |}.

Instance Nat_max_commutative
  : Commutative Nat.max :=
  {| Commutative.commutativity := Comparable.maximum.commutativity |}.
