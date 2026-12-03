(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.Cancellative.
From JW Require Import Algebra.Commutative.
From JW Require Import Algebra.Monoid.
From JW Require Import Algebra.Semi.Group.
From JW Require Import Core.All.
From JW Require Import Tactic.EX_FALSO_QUODLIBET.
From JW Require Import Relation.Accessible.
From JW Require Import Relation.Induced.
From JW Require Import Relation.Induction.
From JW Require Import Relation.WF.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Base.Comparison.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Former.Product.
From JW Require Import Types.Literal.Literal.
From JW Require Import Types.Typeclass.Comparable.
From JW Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

Module Nat. (* Nat *)

(* Zero is not a [Nat]; [One] is the smallest.
 * [Types.Number.Nat0] is the type that has it.
 *)
Inductive T : Type :=
  | One       : T
  | Successor : T -> T.

Abbreviation Nat := T.

Local Open Scope jw_nat_scope.

(* induction *)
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

(* add *)
(* [Nat -> Nat -> Nat] *)
Fixpoint add (m : Nat) (n : Nat) : Nat :=
  match m with
  | 1    => S n
  | S m' => S (add m' n)
  end.

(* mul *)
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


(* increment *)
(* [Nat -> Nat] *)
Definition increment := fun (n : Nat) . S n.

Notation "++ n" := (increment n) (only parsing)
  : jw_nat_scope.

(* LessThan *)
(* [Nat -> Nat -> Prop] *)
Definition LessThan := fun (m : Nat) (n : Nat) . forsome (k : Nat), m + k = n.

Notation "'(<)'" := LessThan (only parsing)
  : jw_nat_scope.

Notation "m < n" := (LessThan m n) (only parsing)
  : jw_nat_scope.
(* LessThanOrEqualTo *)
(* [Nat -> Nat -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : jw_nat_scope.

Notation "m <= n" := (LessThanOrEqualTo m n) (only parsing)
  : jw_nat_scope.

Notation "m > n" := ( n < m ) (only parsing)
  : jw_nat_scope.

Notation "m >= n" := (LessThanOrEqualTo n m) (only parsing)
  : jw_nat_scope.

(* power *)
(* [Nat -> Nat -> Nat] *)
Fixpoint power (m : Nat) (n : Nat) : Nat :=
  match n with
  | 1    => m
  | S n' => m * power m n'
  end.

Notation "m ^ n" := (power m n) (only parsing)
  : jw_nat_scope.

(* compare *)
(* [Nat -> Nat -> Comparison] *)
Fixpoint compare (m : Nat) (n : Nat) : Comparison :=
  match m, n with
  | 1, 1       => Comparison.Equal
  | 1, S _     => Comparison.Less
  | S _, 1     => Comparison.Greater
  | S m', S n' => compare m' n'
  end.

(* [Nat -> Nat -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [Nat -> Nat -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [Nat -> Nat -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [Nat -> Nat -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [Nat -> Nat -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [Nat -> Nat -> Nat] *)
Abbreviation min := (Ordered.min compare).

(* [Nat -> Nat -> Nat] *)
Abbreviation max := (Ordered.max compare).

(* sub *)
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

Module sub. (* sub *)

(* sub.saturating *)
(* [Nat -> Nat -> Nat] *)
Definition saturating := fun (m : Nat) (n : Nat) .
  match sub m n with
  | Some k => k
  | None   => 1
  end.

End sub. (* sub *)

Local Abbreviation ten := (S (S (S (S (S (S (S (S (S 1))))))))) (only parsing).

Local Abbreviation sixteen := (S (S (S (S (S (S ten)))))) (only parsing).

Module append. (* append *)

(* [n] followed by the digit [d] in base [base]. [None] stands for zero on
 * both sides: a literal's digits may open with 0, and [Nat] has no zero.
 *)
(* append.digit *)
(* [Nat -> Option Nat -> Option Nat -> Option Nat] *)
Definition digit := fun (base : Nat) (n : Option Nat) (d : Option Nat) .
  match n, d with
  | None,   _      => d
  | Some m, None   => Some (m * base)
  | Some m, Some k => Some (m * base + k)
  end.

End append. (* append *)

Module digit's. (* digit's *)

Module value. (* digit's.value *)

(* The value of the leading digit of [d], [None] for 0 and for no digit. *)
(* digit's.value.dec *)
(* [Literal.DEC.Unsigned -> Option Nat] *)
Definition dec := fun (d : Literal.DEC.Unsigned) .
  match d with
  | Literal.DEC.Unsigned.End     => None
  | Literal.DEC.Unsigned.Zero _  => None
  | Literal.DEC.Unsigned.One _   => Some 1
  | Literal.DEC.Unsigned.Two _   => Some (S 1)
  | Literal.DEC.Unsigned.Three _ => Some (S (S 1))
  | Literal.DEC.Unsigned.Four _  => Some (S (S (S 1)))
  | Literal.DEC.Unsigned.Five _  => Some (S (S (S (S 1))))
  | Literal.DEC.Unsigned.Six _   => Some (S (S (S (S (S 1)))))
  | Literal.DEC.Unsigned.Seven _ => Some (S (S (S (S (S (S 1))))))
  | Literal.DEC.Unsigned.Eight _ => Some (S (S (S (S (S (S (S 1)))))))
  | Literal.DEC.Unsigned.Nine _  => Some (S (S (S (S (S (S (S (S 1))))))))
  end.

(* The value of the leading digit of [h], [None] for 0 and for no digit. *)
(* digit's.value.hex *)
(* [Literal.HEX.Unsigned -> Option Nat] *)
Definition hex := fun (h : Literal.HEX.Unsigned) .
  match h with
  | Literal.HEX.Unsigned.End        => None
  | Literal.HEX.Unsigned.Zero _     => None
  | Literal.HEX.Unsigned.One _      => Some 1
  | Literal.HEX.Unsigned.Two _      => Some (S 1)
  | Literal.HEX.Unsigned.Three _    => Some (S (S 1))
  | Literal.HEX.Unsigned.Four _     => Some (S (S (S 1)))
  | Literal.HEX.Unsigned.Five _     => Some (S (S (S (S 1))))
  | Literal.HEX.Unsigned.Six _      => Some (S (S (S (S (S 1)))))
  | Literal.HEX.Unsigned.Seven _    => Some (S (S (S (S (S (S 1))))))
  | Literal.HEX.Unsigned.Eight _    => Some (S (S (S (S (S (S (S 1)))))))
  | Literal.HEX.Unsigned.Nine _     => Some (S (S (S (S (S (S (S (S 1))))))))
  | Literal.HEX.Unsigned.Ten _      => Some ten
  | Literal.HEX.Unsigned.Eleven _   => Some (S ten)
  | Literal.HEX.Unsigned.Twelve _   => Some (S (S ten))
  | Literal.HEX.Unsigned.Thirteen _ => Some (S (S (S ten)))
  | Literal.HEX.Unsigned.Fourteen _ => Some (S (S (S (S ten))))
  | Literal.HEX.Unsigned.Fifteen _  => Some (S (S (S (S (S ten)))))
  end.

End value. (* digit's.value *)

End digit's. (* digit's *)

(* [d] with every digit 0, the same length. *)
(* zeros *)
(* [Literal.DEC.Unsigned -> Literal.DEC.Unsigned] *)
Fixpoint zeros (d : Literal.DEC.Unsigned) : Literal.DEC.Unsigned :=
  match d with
  | Literal.DEC.Unsigned.End      => Literal.DEC.Unsigned.End
  | Literal.DEC.Unsigned.Zero d'  => Literal.DEC.Unsigned.Zero (zeros d')
  | Literal.DEC.Unsigned.One d'   => Literal.DEC.Unsigned.Zero (zeros d')
  | Literal.DEC.Unsigned.Two d'   => Literal.DEC.Unsigned.Zero (zeros d')
  | Literal.DEC.Unsigned.Three d' => Literal.DEC.Unsigned.Zero (zeros d')
  | Literal.DEC.Unsigned.Four d'  => Literal.DEC.Unsigned.Zero (zeros d')
  | Literal.DEC.Unsigned.Five d'  => Literal.DEC.Unsigned.Zero (zeros d')
  | Literal.DEC.Unsigned.Six d'   => Literal.DEC.Unsigned.Zero (zeros d')
  | Literal.DEC.Unsigned.Seven d' => Literal.DEC.Unsigned.Zero (zeros d')
  | Literal.DEC.Unsigned.Eight d' => Literal.DEC.Unsigned.Zero (zeros d')
  | Literal.DEC.Unsigned.Nine d'  => Literal.DEC.Unsigned.Zero (zeros d')
  end.

(* A digit written by [keep] before the rest [d'] plus one, [r]; when that
 * rest carried ([r] is [None]), the next digit, written by [next], before
 * its zeros.
 *)
(* carry *)
(* [(Literal.DEC.Unsigned -> Literal.DEC.Unsigned) ->
 *  (Literal.DEC.Unsigned -> Literal.DEC.Unsigned) ->
 *  Literal.DEC.Unsigned -> Option Literal.DEC.Unsigned -> Literal.DEC.Unsigned]
 *)
Definition carry :=
  fun (keep : Literal.DEC.Unsigned -> Literal.DEC.Unsigned)
    (next : Literal.DEC.Unsigned -> Literal.DEC.Unsigned)
    (d' : Literal.DEC.Unsigned)
    (r : Option Literal.DEC.Unsigned) .
    match r with
    | Some e => keep e
    | None   => next (zeros d')
    end.

Module increment. (* increment *)

(* [d] plus one, [None] when the carry passes the leading digit: every digit
 * of [d] was 9.
 *)
(* increment.dec *)
(* [Literal.DEC.Unsigned -> Option Literal.DEC.Unsigned] *)
Fixpoint dec (d : Literal.DEC.Unsigned) : Option Literal.DEC.Unsigned :=
  match d with
  | Literal.DEC.Unsigned.End      => None
  | Literal.DEC.Unsigned.Zero d'  =>
      Some (carry Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.One d' (dec d'))
  | Literal.DEC.Unsigned.One d'   =>
      Some (carry Literal.DEC.Unsigned.One Literal.DEC.Unsigned.Two d' (dec d'))
  | Literal.DEC.Unsigned.Two d'   =>
      Some (carry Literal.DEC.Unsigned.Two Literal.DEC.Unsigned.Three d' (dec d'))
  | Literal.DEC.Unsigned.Three d' =>
      Some (carry Literal.DEC.Unsigned.Three Literal.DEC.Unsigned.Four d' (dec d'))
  | Literal.DEC.Unsigned.Four d'  =>
      Some (carry Literal.DEC.Unsigned.Four Literal.DEC.Unsigned.Five d' (dec d'))
  | Literal.DEC.Unsigned.Five d'  =>
      Some (carry Literal.DEC.Unsigned.Five Literal.DEC.Unsigned.Six d' (dec d'))
  | Literal.DEC.Unsigned.Six d'   =>
      Some (carry Literal.DEC.Unsigned.Six Literal.DEC.Unsigned.Seven d' (dec d'))
  | Literal.DEC.Unsigned.Seven d' =>
      Some (carry Literal.DEC.Unsigned.Seven Literal.DEC.Unsigned.Eight d' (dec d'))
  | Literal.DEC.Unsigned.Eight d' =>
      Some (carry Literal.DEC.Unsigned.Eight Literal.DEC.Unsigned.Nine d' (dec d'))
  | Literal.DEC.Unsigned.Nine d'  =>
      match dec d' with
      | Some e => Some (Literal.DEC.Unsigned.Nine e)
      | None   => None
      end
  end.

End increment. (* increment *)

Module convert. (* convert *)

Module into. (* convert.into *)

(* The decimal digits of [n], counted up from 1: [Nat] has no division by
 * ten to take them apart.
 *)
(* convert.into.digits *)
(* [Nat -> Literal.DEC.Unsigned] *)
Fixpoint digits (n : Nat) : Literal.DEC.Unsigned :=
  match n with
  | 1    => Literal.DEC.Unsigned.One Literal.DEC.Unsigned.End
  | S n' =>
      let d := digits n' in
      match increment.dec d with
      | Some e => e
      | None   => Literal.DEC.Unsigned.One (zeros d)
      end
  end.

(* [n] as a literal, in decimal. *)
(* convert.into.numeral *)
(* [Nat -> Literal.Unsigned] *)
Definition numeral := fun (n : Nat) . Literal.Unsigned.DEC (convert.into.digits n).

End into. (* convert.into *)

Module from. (* convert.from *)

(* [acc] with the decimal digits [d] appended, most significant first. *)
(* convert.from.dec *)
(* [Option Nat -> Literal.DEC.Unsigned -> Option Nat] *)
Fixpoint dec (acc : Option Nat) (d : Literal.DEC.Unsigned) : Option Nat :=
  match d with
  | Literal.DEC.Unsigned.End      => acc
  | Literal.DEC.Unsigned.Zero d'  => dec (append.digit ten acc (digit's.value.dec d)) d'
  | Literal.DEC.Unsigned.One d'   => dec (append.digit ten acc (digit's.value.dec d)) d'
  | Literal.DEC.Unsigned.Two d'   => dec (append.digit ten acc (digit's.value.dec d)) d'
  | Literal.DEC.Unsigned.Three d' => dec (append.digit ten acc (digit's.value.dec d)) d'
  | Literal.DEC.Unsigned.Four d'  => dec (append.digit ten acc (digit's.value.dec d)) d'
  | Literal.DEC.Unsigned.Five d'  => dec (append.digit ten acc (digit's.value.dec d)) d'
  | Literal.DEC.Unsigned.Six d'   => dec (append.digit ten acc (digit's.value.dec d)) d'
  | Literal.DEC.Unsigned.Seven d' => dec (append.digit ten acc (digit's.value.dec d)) d'
  | Literal.DEC.Unsigned.Eight d' => dec (append.digit ten acc (digit's.value.dec d)) d'
  | Literal.DEC.Unsigned.Nine d'  => dec (append.digit ten acc (digit's.value.dec d)) d'
  end.

(* [n] with the hexadecimal digits [h] appended, most significant first. *)
(* convert.from.hex *)
(* [Option Nat -> Literal.HEX.Unsigned -> Option Nat] *)
Fixpoint hex (n : Option Nat) (h : Literal.HEX.Unsigned) : Option Nat :=
  match h with
  | Literal.HEX.Unsigned.End         => n
  | Literal.HEX.Unsigned.Zero h'     =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.One h'      =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Two h'      =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Three h'    =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Four h'     =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Five h'     =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Six h'      =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Seven h'    =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Eight h'    =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Nine h'     =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Ten h'      =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Eleven h'   =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Twelve h'   =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Thirteen h' =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Fourteen h' =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  | Literal.HEX.Unsigned.Fifteen h'  =>
      hex (append.digit sixteen n (digit's.value.hex h)) h'
  end.

(* The number a literal spells, in decimal or hexadecimal; [None] for 0,
 * which is no [Nat].
 *)
(* convert.from.numeral *)
(* [Literal.Unsigned -> Option Nat] *)
Definition numeral := fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC d     => convert.from.dec None d
  | Literal.Unsigned.HEX h => convert.from.hex None h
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
 * [Order.Partial.Strict.asymmetry].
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

Module comparison. (* comparison *)

Module strict. (* comparison.strict *)

Module forward. (* comparison.strict.forward *)

(* comparison.strict.forward.specification *)
Lemma specification
  : forall {m : Nat} {n : Nat}, compare m n = Comparison.Less -> m < n.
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
  : forall {m : Nat} {n : Nat}, m < n -> compare m n = Comparison.Less.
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
  : forall {m : Nat} {n : Nat}, compare m n = Comparison.Equal -> m = n.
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
  : forall {m : Nat} {n : Nat}, m = n -> compare m n = Comparison.Equal.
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
      (compare m n = Comparison.Less <-> m < n) /\ (compare m n = Comparison.Equal <-> m = n).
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
  simpl Ordered.max in |- *.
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
  simpl Ordered.max in |- *.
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
  ipso (Identity.Hedberg.uniqueness equality.decidability m n p q).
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
  : forall {m : Nat} {n : Nat}, m <= n -> sub.saturating m n = 1.
Proof.
  intros m n h.
  simpl sub.saturating in |- *.
  leibniz (subtraction.truncation h) in |- *.
  simpl in |- *.
  quod idem est.
Qed.

Module inversion. (* subtraction.saturating.inversion *)

(* subtraction.saturating.inversion.addition *)
Theorem addition
  : forall (m : Nat) (n : Nat), sub.saturating (m + n) n = m.
Proof.
  intros m n.
  simpl sub.saturating in |- *.
  leibniz (subtraction.inversion.addition m n) in |- *.
  simpl in |- *.
  quod idem est.
Qed.

End inversion. (* subtraction.saturating.inversion *)

(* subtraction.saturating.specification *)
Theorem specification
  : forall {m : Nat} {n : Nat}, n < m -> n + sub.saturating m n = m.
Proof.
  intros m n h.
  simpl ( _ < _ ) in h.
  match h with
  | k e
  end.
  simpl sub.saturating in |- *.
  leibniz (subtraction.backward.specification e) in |- *.
  simpl in |- *.
  ipso e.
Qed.

End saturating. (* subtraction.saturating *)

End subtraction. (* subtraction *)

Module Fast. (* Nat.Fast *)

(* A positive number in binary, its leading bit innermost: [Unity] is 1,
 * [b :: 0] appends a 0 at the low end of [b] and [b :: 1] appends a 1, so
 * six, 110 in binary, is [Unity :: 1 :: 0]. The leading bit is always 1, so
 * every positive number has exactly one term; [Nat0]'s counterpart [Nat0.Fast]
 * adds zero on top.
 *)
Inductive T : Type :=
  | Unity      : T
  | AppendZero : T -> T
  | AppendOne  : T -> T.

Abbreviation Fast := T.

(* A postfix that binds tighter than application, so a chain reads
 * [b :: 1 :: 0] and an application is written [(f b) :: 0]. It stays out of
 * [Export (notations) Nat.Fast]: where it is imported, a list [x :: 1 :: l]
 * reads [x :: 1] as a bit.
 *)
Module Bits. (* Nat.Fast.Bits *)

Notation "b :: 0" := (AppendZero b)
  : jw_nat_fast_scope.
Notation "b :: 1" := (AppendOne b)
  : jw_nat_fast_scope.

End Bits. (* Nat.Fast.Bits *)

Import Bits.

Local Open Scope jw_nat_fast_scope.

(* Fast.induction *)
Definition induction
  : forall (P : Fast -> Prop),
      P Unity ->
      (forall (b : Fast), P b -> P (b :: 0)) ->
      (forall (b : Fast), P b -> P (b :: 1)) ->
      forall (b : Fast), P b
  := fun (P : Fast -> Prop)
      (unity : P Unity)
      (append_zero : forall (b : Fast), P b -> P (b :: 0))
      (append_one : forall (b : Fast), P b -> P (b :: 1)) .
      fix go (b : Fast) : P b :=
        match b with
        | Unity   => unity
        | b' :: 0 => append_zero b' (go b')
        | b' :: 1 => append_one b' (go b')
        end.

(* Fast.increment *)
(* [Fast -> Fast] *)
Fixpoint increment (b : Fast) : Fast :=
  match b with
  | Unity   => Unity :: 0
  | b' :: 0 => b' :: 1
  | b' :: 1 => (increment b') :: 0
  end.

Notation "++ b" := (increment b) (only parsing)
  : jw_nat_fast_scope.

(* The number of bits of [b], its leading 1 included. *)
(* Fast.length *)
(* [Fast -> Fast] *)
Fixpoint length (b : Fast) : Fast :=
  match b with
  | Unity   => Unity
  | b' :: 0 => ++ (length b')
  | b' :: 1 => ++ (length b')
  end.

(* [b] with [bit] written after its lowest bit: [2b], or [2b + 1] when [bit]
 * is [true]. [Nat0.Fast] carries the same operation on its own type, and
 * takes its arguments in the same order.
 *)
Module append. (* Fast.append *)

(* Fast.append.bit *)
(* [Bool -> Fast -> Fast] *)
Definition bit := fun (bit : Bool) (b : Fast) .
  match bit with
  | true  => b :: 1
  | false => b :: 0
  end.

End append. (* Fast.append *)

Module add. (* Fast.add *)

(* [b] incremented when [bit] is [true] and left alone when it is [false]:
 * a carry added to a number, where [append.bit] writes a bit beside one.
 *)
(* Fast.add.bit *)
(* [Bool -> Fast -> Fast] *)
Definition bit := fun (bit : Bool) (b : Fast) .
  match bit with
  | true  => increment b
  | false => b
  end.

Module with'. (* Fast.add.with' *)

(* Bit by bit from the least significant end, the carry passed on: [a + b]
 * when [carried] is [false], [a + b + 1] when it is [true]. Each bit is read
 * once, so a sum costs as many steps as the longer operand has bits.
 *
 * Every case is [append.bit <this bit> <the rest>], so each reads as the
 * arithmetic it stands for rather than as an entry in a table. The bit is
 * [carried] where the two bits taken from [a] and [b] sum to an even number,
 * and its negation where they sum to an odd one. The rest is what is left
 * to add, and takes a carry of its own wherever the column can reach two.
 *
 * The carry is threaded rather than dropped: [a + b + 1] is [increment (a + b)],
 * so the carried cases are redundant in principle, but [AppendOne] meeting [AppendOne]
 * would then call [increment] once per digit and a sum would cost the square of
 * its length instead of its length.
 *)
(* Fast.add.with'.carry *)
(* [Bool -> Fast -> Fast -> Fast] *)
Fixpoint carry (carried : Bool) (a : Fast) (b : Fast) : Fast :=
  match a, b with
  | Unity, Unity     => append.bit carried Unity
  | Unity, b' :: 0   => append.bit (Bool.negate carried) (add.bit carried b')
  | Unity, b' :: 1   => append.bit carried (increment b')
  | a' :: 0, Unity   => append.bit (Bool.negate carried) (add.bit carried a')
  | a' :: 0, b' :: 0 => append.bit carried (carry false a' b')
  | a' :: 0, b' :: 1 => append.bit (Bool.negate carried) (carry carried a' b')
  | a' :: 1, Unity   => append.bit carried (increment a')
  | a' :: 1, b' :: 0 => append.bit (Bool.negate carried) (carry carried a' b')
  | a' :: 1, b' :: 1 => append.bit carried (carry true a' b')
  end.

End with'. (* Fast.add.with' *)

End add. (* Fast.add *)

(* Fast.add *)
(* [Fast -> Fast -> Fast] *)
Definition add := fun (a : Fast) (b : Fast) . add.with'.carry false a b.

Notation "a + b" := (add a b) (only parsing)
  : jw_nat_fast_scope.

(* Shift and add: [2a * b] is [a * b] shifted, [(2a + 1) * b] adds [b]. *)
(* Fast.mul *)
(* [Fast -> Fast -> Fast] *)
Fixpoint mul (a : Fast) (b : Fast) : Fast :=
  match a with
  | Unity   => b
  | a' :: 0 => (mul a' b) :: 0
  | a' :: 1 => add b ((mul a' b) :: 0)
  end.

Notation "a * b" := (mul a b) (only parsing)
  : jw_nat_fast_scope.

(* Fast.square *)
(* [Fast -> Fast] *)
Definition square := fun (b : Fast) . b * b.

(* Squaring once per bit of the exponent: [a ^ 2n] squares [a ^ n] instead
 * of computing it twice, so a power costs as many steps as [n] has bits.
 *)
(* Fast.power *)
(* [Fast -> Fast -> Fast] *)
Fixpoint power (a : Fast) (n : Fast) : Fast :=
  match n with
  | Unity   => a
  | n' :: 0 => square (power a n')
  | n' :: 1 => a * square (power a n')
  end.

Notation "a ^ n" := (power a n) (only parsing)
  : jw_nat_fast_scope.

Module Difference. (* Nat.Fast.Difference *)

(* Where [a] sits relative to [b], which is all [a - b] can report when only
 * positives exist: less, equal, or greater by this much. [Comparison] gives
 * the same three answers without the witness, so [compare] below is this type
 * with its payload forgotten.
 *)
Inductive T : Type :=
  | Less : T
  | Equal : T
  | Greater : Fast -> T.

Abbreviation Difference := T.

Module append. (* Fast.Difference.append *)

(* [2d] for a difference [d]. *)
(* Fast.Difference.append.zero *)
(* [Difference -> Difference] *)
Definition zero := fun (d : Difference) .
  match d with
  | Less      => Less
  | Equal     => Equal
  | Greater p => Greater (p :: 0)
  end.

(* [2d + 1]: from zero it reaches one. *)
(* Fast.Difference.append.one *)
(* [Difference -> Difference] *)
Definition one := fun (d : Difference) .
  match d with
  | Less      => Less
  | Equal     => Greater Unity
  | Greater p => Greater (p :: 1)
  end.

(* [2d], or [2d + 1] when [bit] is [true]: the counterpart of [append.bit] on
 * [Fast], and what lets one arm below answer for both borrows.
 *)
(* Fast.Difference.append.bit *)
(* [Bool -> Difference -> Difference] *)
Definition bit := fun (bit : Bool) (d : Difference) .
  match bit with
  | true  => Difference.append.one d
  | false => Difference.append.zero d
  end.

End append. (* Fast.Difference.append *)

End Difference. (* Nat.Fast.Difference *)

Abbreviation Difference := Difference.T.

Module difference. (* Fast.difference *)

Module with'. (* Fast.difference.with' *)

(* Bit by bit from the least significant end, the borrow passed on as
 * [add.with'.carry] passes its carry: [a - b] when [borrowed] is [false],
 * [a - b - 1] when it is [true].
 *
 * Seven of the nine cases answer for both borrows at once, in the shape
 * [Difference.append.bit <this bit> <the rest>] that every case of
 * [add.with'.carry] has. Two cannot. At [Unity] against [Unity] the answer is
 * [Equal] or [Less], and neither is a bit appended to anything. At [AppendOne]
 * against [Unity] the borrow decides whether the rest is [a'] or [a' - 1],
 * which are answers of different shapes rather than one answer under two
 * bits. Those two keep a [match borrowed] of their own.
 *)
(* Fast.difference.with'.borrow *)
(* [Bool -> Fast -> Fast -> Difference] *)
Fixpoint borrow (borrowed : Bool) (a : Fast) (b : Fast) : Difference :=
  match a, b with
  | Unity, Unity     =>
      match borrowed with
      | true  => Difference.Less
      | false => Difference.Equal
      end
  | Unity, _ :: 0    => Difference.Less
  | Unity, _ :: 1    => Difference.Less
  | a' :: 0, Unity   => Difference.append.bit (Bool.negate borrowed) (borrow false a' Unity)
  | a' :: 0, b' :: 0 => Difference.append.bit borrowed (borrow borrowed a' b')
  | a' :: 0, b' :: 1 => Difference.append.bit (Bool.negate borrowed) (borrow true a' b')
  | a' :: 1, Unity   =>
      match borrowed with
      | true  => Difference.append.bit true (borrow false a' Unity)
      | false => Difference.Greater (a' :: 0)
      end
  | a' :: 1, b' :: 0 => Difference.append.bit (Bool.negate borrowed) (borrow false a' b')
  | a' :: 1, b' :: 1 => Difference.append.bit borrowed (borrow borrowed a' b')
  end.

End with'. (* Fast.difference.with' *)

End difference. (* Fast.difference *)

(* Fast.difference *)
(* [Fast -> Fast -> Difference] *)
Definition difference := fun (a : Fast) (b : Fast) . difference.with'.borrow false a b.

(* Fast.LessThan *)
(* [Fast -> Fast -> Prop] *)
Definition LessThan := fun (a : Fast) (b : Fast) . forsome (k : Fast), a + k = b.

Notation "'(<)'" := LessThan (only parsing)
  : jw_nat_fast_scope.

Notation "a < b" := (LessThan a b) (only parsing)
  : jw_nat_fast_scope.

(* Fast.LessThanOrEqualTo *)
(* [Fast -> Fast -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "'(<=)'" := LessThanOrEqualTo (only parsing)
  : jw_nat_fast_scope.

Notation "a <= b" := (LessThanOrEqualTo a b) (only parsing)
  : jw_nat_fast_scope.

Notation "a > b" := (b < a) (only parsing)
  : jw_nat_fast_scope.

Notation "a >= b" := (LessThanOrEqualTo b a) (only parsing)
  : jw_nat_fast_scope.

(* Fast.compare *)
(* [Fast -> Fast -> Comparison] *)
Definition compare := fun (a : Fast) (b : Fast) .
  match difference a b with
  | Difference.Less      => Comparison.Less
  | Difference.Equal     => Comparison.Equal
  | Difference.Greater _ => Comparison.Greater
  end.

(* [Fast -> Fast -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [Fast -> Fast -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [Fast -> Fast -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [Fast -> Fast -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [Fast -> Fast -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [Fast -> Fast -> Fast] *)
Abbreviation min := (Ordered.min compare).

(* [Fast -> Fast -> Fast] *)
Abbreviation max := (Ordered.max compare).

(* [a - b], [None] unless it is positive, as [Nat.sub] is. *)
(* Fast.sub *)
(* [Fast -> Fast -> Option Fast] *)
Definition sub := fun (a : Fast) (b : Fast) .
  match difference a b with
  | Difference.Greater p => Some p
  | _                    => None
  end.

Module sub. (* Fast.sub *)

(* [Unity] where [sub] has nothing, as [Nat.sub.saturating] does. *)
(* Fast.sub.saturating *)
(* [Fast -> Fast -> Fast] *)
Definition saturating := fun (a : Fast) (b : Fast) .
  match sub a b with
  | Some k => k
  | None   => Unity
  end.

End sub. (* Fast.sub *)

Module select. (* Fast.select *)

(* The digit [high] before [rest] when [carry] is set, [low] otherwise. *)
(* Fast.select.digit *)
(* [Bool -> (Literal.DEC.Unsigned -> Literal.DEC.Unsigned)
 *   -> (Literal.DEC.Unsigned -> Literal.DEC.Unsigned)
 *   -> Literal.DEC.Unsigned -> Literal.DEC.Unsigned]
 *)
Definition digit :=
  fun (carry : Bool)
    (low : Literal.DEC.Unsigned -> Literal.DEC.Unsigned)
    (high : Literal.DEC.Unsigned -> Literal.DEC.Unsigned)
    (rest : Literal.DEC.Unsigned) .
    match carry with
    | true  => high rest
    | false => low rest
    end.

End select. (* Fast.select *)

Module double. (* Fast.double *)

Module dec. (* Fast.double.dec *)

Module with'. (* Fast.double.dec.with' *)

(* The carry out and the digits of twice [d] plus [carried], [d] the most
 * significant digit first: [carried] goes in at the lowest digit and each
 * digit passes its own carry up.
 *)
(* Fast.double.dec.with'.carry *)
(* [Bool -> Literal.DEC.Unsigned -> Product Bool Literal.DEC.Unsigned] *)
Fixpoint carry (carried : Bool) (d : Literal.DEC.Unsigned) : Product Bool Literal.DEC.Unsigned :=
  match d with
  | Literal.DEC.Unsigned.End
    =>
      (carried, Literal.DEC.Unsigned.End)
  | Literal.DEC.Unsigned.Zero d'
    =>
      let r := carry carried d' in
      (false, select.digit (pi_1 r) Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.One (pi_2 r))
  | Literal.DEC.Unsigned.One d'
    =>
      let r := carry carried d' in
      (false, select.digit (pi_1 r) Literal.DEC.Unsigned.Two Literal.DEC.Unsigned.Three (pi_2 r))
  | Literal.DEC.Unsigned.Two d'
    =>
      let r := carry carried d' in
      (false, select.digit (pi_1 r) Literal.DEC.Unsigned.Four Literal.DEC.Unsigned.Five (pi_2 r))
  | Literal.DEC.Unsigned.Three d'
    =>
      let r := carry carried d' in
      (false, select.digit (pi_1 r) Literal.DEC.Unsigned.Six Literal.DEC.Unsigned.Seven (pi_2 r))
  | Literal.DEC.Unsigned.Four d'
    =>
      let r := carry carried d' in
      (false, select.digit (pi_1 r) Literal.DEC.Unsigned.Eight Literal.DEC.Unsigned.Nine (pi_2 r))
  | Literal.DEC.Unsigned.Five d'
    =>
      let r := carry carried d' in
      (true, select.digit (pi_1 r) Literal.DEC.Unsigned.Zero Literal.DEC.Unsigned.One (pi_2 r))
  | Literal.DEC.Unsigned.Six d'
    =>
      let r := carry carried d' in
      (true, select.digit (pi_1 r) Literal.DEC.Unsigned.Two Literal.DEC.Unsigned.Three (pi_2 r))
  | Literal.DEC.Unsigned.Seven d'
    =>
      let r := carry carried d' in
      (true, select.digit (pi_1 r) Literal.DEC.Unsigned.Four Literal.DEC.Unsigned.Five (pi_2 r))
  | Literal.DEC.Unsigned.Eight d'
    =>
      let r := carry carried d' in
      (true, select.digit (pi_1 r) Literal.DEC.Unsigned.Six Literal.DEC.Unsigned.Seven (pi_2 r))
  | Literal.DEC.Unsigned.Nine d'
    =>
      let r := carry carried d' in
      (true, select.digit (pi_1 r) Literal.DEC.Unsigned.Eight Literal.DEC.Unsigned.Nine (pi_2 r))
  end%prod.

End with'. (* Fast.double.dec.with' *)

End dec. (* Fast.double.dec *)

End double. (* Fast.double *)

Module convert. (* Fast.convert *)

Module into. (* Fast.convert.into *)

(* The digits of [b] written before [rest]. *)
(* Fast.convert.into.digits *)
(* [Fast -> Literal.DEC.Unsigned -> Literal.DEC.Unsigned] *)
Fixpoint digits (b : Fast) (rest : Literal.DEC.Unsigned) : Literal.DEC.Unsigned :=
  match b with
  | Unity   => Literal.DEC.Unsigned.One rest
  | b' :: 0 => digits b' (Literal.DEC.Unsigned.Zero rest)
  | b' :: 1 => digits b' (Literal.DEC.Unsigned.One rest)
  end.

(* Fast.convert.into.numeral *)
(* [Fast -> Literal.Unsigned] *)
Definition numeral := fun (b : Fast) .
  Literal.Unsigned.DEC (convert.into.digits b Literal.DEC.Unsigned.End).

(* The decimal digits of [b], built bit by bit from the most significant: each
 * bit doubles the digits so far and adds itself, so no division is needed.
 *)
(* Fast.convert.into.dec *)
(* [Fast -> Literal.DEC.Unsigned] *)
Fixpoint dec (b : Fast) : Literal.DEC.Unsigned :=
  let grow := fun (r : Product Bool Literal.DEC.Unsigned) .
    (select.digit (pi_1 r) (fun (rest : Literal.DEC.Unsigned) . rest)
      Literal.DEC.Unsigned.One (pi_2 r))%prod in
  match b with
  | Unity   => Literal.DEC.Unsigned.One Literal.DEC.Unsigned.End
  | b' :: 0 => grow (double.dec.with'.carry false (dec b'))
  | b' :: 1 => grow (double.dec.with'.carry true (dec b'))
  end.

Module numeral. (* Fast.convert.into.numeral *)

(* Fast.convert.into.numeral.dec *)
(* [Fast -> Literal.Unsigned] *)
Definition dec := fun (b : Fast) .
  Literal.Unsigned.DEC (convert.into.dec b).

End numeral. (* Fast.convert.into.numeral *)

(* The conversions to and from [Nat], used to state the laws:
 * [convert.into.nat] is unary, so it is for proofs, not for computing.
 *)
(* Fast.convert.into.nat *)
(* [Fast -> Nat] *)
Fixpoint nat (b : Fast) : Nat :=
  match b with
  | Unity   => Nat.One
  | b' :: 0 => (nat b' + nat b')%n
  | b' :: 1 => Nat.Successor (nat b' + nat b')%n
  end.

End into. (* Fast.convert.into *)

Module from. (* Fast.convert.from *)

(* [acc] with the digits [d] appended, [None] once a digit is neither 0 nor
 * 1.
 *)
(* Fast.convert.from.digits *)
(* [Fast -> Literal.DEC.Unsigned -> Option Fast] *)
Fixpoint digits (acc : Fast) (d : Literal.DEC.Unsigned) : Option Fast :=
  match d with
  | Literal.DEC.Unsigned.End     => Some acc
  | Literal.DEC.Unsigned.Zero d' => digits (acc :: 0) d'
  | Literal.DEC.Unsigned.One d'  => digits (acc :: 1) d'
  | _                            => None
  end.

(* The number a literal's digits spell in binary. The leading bit of a [Fast]
 * is 1, so a literal opening with any other digit is refused.
 *)
(* Fast.convert.from.numeral *)
(* [Literal.Unsigned -> Option Fast] *)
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
(* Fast.convert.from.dec *)
(* [Fast -> Literal.DEC.Unsigned -> Fast] *)
Fixpoint dec (acc : Fast) (d : Literal.DEC.Unsigned) : Fast :=
  let ten := Unity :: 0 :: 1 :: 0 in
  match d with
  | Literal.DEC.Unsigned.End      => acc
  | Literal.DEC.Unsigned.Zero d'  => dec (acc * ten) d'
  | Literal.DEC.Unsigned.One d'   => dec (acc * ten + Unity) d'
  | Literal.DEC.Unsigned.Two d'   => dec (acc * ten + (Unity :: 0)) d'
  | Literal.DEC.Unsigned.Three d' => dec (acc * ten + (Unity :: 1)) d'
  | Literal.DEC.Unsigned.Four d'  => dec (acc * ten + (Unity :: 0 :: 0)) d'
  | Literal.DEC.Unsigned.Five d'  => dec (acc * ten + (Unity :: 0 :: 1)) d'
  | Literal.DEC.Unsigned.Six d'   => dec (acc * ten + (Unity :: 1 :: 0)) d'
  | Literal.DEC.Unsigned.Seven d' => dec (acc * ten + (Unity :: 1 :: 1)) d'
  | Literal.DEC.Unsigned.Eight d' => dec (acc * ten + (Unity :: 0 :: 0 :: 0)) d'
  | Literal.DEC.Unsigned.Nine d'  => dec (acc * ten + (Unity :: 0 :: 0 :: 1)) d'
  end.

Module numeral. (* Fast.convert.from.numeral *)

(* The number a literal's digits spell in decimal. A [Fast] is never 0, so
 * a literal opening with 0 is refused.
 *)
(* Fast.convert.from.numeral.dec *)
(* [Literal.Unsigned -> Option Fast] *)
Definition dec := fun (u : Literal.Unsigned) .
  match u with
  | Literal.Unsigned.DEC d =>
      match d with
      | Literal.DEC.Unsigned.One d'   => Some (convert.from.dec Unity d')
      | Literal.DEC.Unsigned.Two d'   => Some (convert.from.dec (Unity :: 0) d')
      | Literal.DEC.Unsigned.Three d' => Some (convert.from.dec (Unity :: 1) d')
      | Literal.DEC.Unsigned.Four d'  => Some (convert.from.dec (Unity :: 0 :: 0) d')
      | Literal.DEC.Unsigned.Five d'  => Some (convert.from.dec (Unity :: 0 :: 1) d')
      | Literal.DEC.Unsigned.Six d'   => Some (convert.from.dec (Unity :: 1 :: 0) d')
      | Literal.DEC.Unsigned.Seven d' => Some (convert.from.dec (Unity :: 1 :: 1) d')
      | Literal.DEC.Unsigned.Eight d' => Some (convert.from.dec (Unity :: 0 :: 0 :: 0) d')
      | Literal.DEC.Unsigned.Nine d'  => Some (convert.from.dec (Unity :: 0 :: 0 :: 1) d')
      | _                             => None
      end
  | Literal.Unsigned.HEX _ => None
  end.

End numeral. (* Fast.convert.from.numeral *)

(* Fast.convert.from.nat *)
(* [Nat -> Fast] *)
Fixpoint nat (n : Nat) : Fast :=
  match n with
  | Nat.One          => Unity
  | Nat.Successor n' => ++ nat n'
  end.

End from. (* Fast.convert.from *)

End convert. (* Fast.convert *)

Module conversion. (* Fast.conversion *)

(* Fast.conversion.successor *)
Theorem successor
  : forall (b : Fast), convert.into.nat (++ b) = Nat.Successor (convert.into.nat b).
Proof.
  intro b.
  match b with | | b' by IH | b' by IH end per Nat.Fast.induction.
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

(* Fast.conversion.retraction *)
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

(* Fast.conversion.doubling *)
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

(* Fast.conversion.section *)
Theorem section
  : forall (b : Fast), convert.from.nat (convert.into.nat b) = b.
Proof.
  intro b.
  match b with | | b' by IH | b' by IH end per Nat.Fast.induction.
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

(* Fast.conversion.carry *)
Lemma carry
  : forall (carry : Bool) (a : Fast) (b : Fast),
      convert.into.nat (add.with'.carry carry a b)
      = match carry with
        | true  => Nat.Successor (convert.into.nat a + convert.into.nat b)%n
        | false => (convert.into.nat a + convert.into.nat b)%n
        end.
Proof.
  intros carry a.
  extro &carry.
  match a with | | a' by IH | a' by IH end per Nat.Fast.induction.
  -
    intros carry b.
    match b with | | b' | b' end.
    +
      match &carry with | | end.
      *
        simpl in |- *.
        quod idem est.
      *
        simpl in |- *.
        quod idem est.
    +
      match &carry with | | end.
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
      match &carry with | | end.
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
      match &carry with | | end.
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
      match &carry with | | end.
      *
        simpl in |- *.
        let proof e
          : convert.into.nat (add.with'.carry false &a' &b') = (convert.into.nat &a' + convert.into.nat &b')%n
          := &IH false &b'.
        leibniz &e in |- *.
        leibniz (Nat.addition.interchange (convert.into.nat &a') (convert.into.nat &a') (convert.into.nat &b') (convert.into.nat &b'))
          in |- *.
        quod idem est.
      *
        simpl in |- *.
        let proof e
          : convert.into.nat (add.with'.carry false &a' &b') = (convert.into.nat &a' + convert.into.nat &b')%n
          := &IH false &b'.
        leibniz &e in |- *.
        leibniz (Nat.addition.interchange (convert.into.nat &a') (convert.into.nat &a') (convert.into.nat &b') (convert.into.nat &b'))
          in |- *.
        quod idem est.
    +
      match &carry with | | end.
      *
        simpl in |- *.
        let proof e
          : convert.into.nat (add.with'.carry true &a' &b')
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
          : convert.into.nat (add.with'.carry false &a' &b') = (convert.into.nat &a' + convert.into.nat &b')%n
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
      match &carry with | | end.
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
      match &carry with | | end.
      *
        simpl in |- *.
        let proof e
          : convert.into.nat (add.with'.carry true &a' &b')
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
          : convert.into.nat (add.with'.carry false &a' &b') = (convert.into.nat &a' + convert.into.nat &b')%n
          := &IH false &b'.
        leibniz &e in |- *.
        leibniz (Nat.addition.interchange (convert.into.nat &a') (convert.into.nat &a') (convert.into.nat &b') (convert.into.nat &b'))
          in |- *.
        quod idem est.
    +
      match &carry with | | end.
      *
        simpl in |- *.
        let proof e
          : convert.into.nat (add.with'.carry true &a' &b')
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
          : convert.into.nat (add.with'.carry true &a' &b')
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

(* Fast.conversion.addition *)
Theorem addition
  : forall (a : Fast) (b : Fast), convert.into.nat (a + b) = (convert.into.nat a + convert.into.nat b)%n.
Proof.
  intros a b.
  simpl add in |- *.
  ipso (conversion.carry false &a &b).
Qed.

(* Fast.conversion.multiplication *)
Theorem multiplication
  : forall (a : Fast) (b : Fast), convert.into.nat (a * b) = (convert.into.nat a * convert.into.nat b)%n.
Proof.
  intros a b.
  match a with | | a' by IH | a' by IH end per Nat.Fast.induction.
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

(* Fast.conversion.exponentiation *)
Theorem exponentiation
  : forall (a : Fast) (n : Fast), convert.into.nat (a ^ n) = (convert.into.nat a ^ convert.into.nat n)%n.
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
  match n with | | n' by IH | n' by IH end per Nat.Fast.induction.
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

Module difference. (* Fast.conversion.difference *)

(* A difference [d] stands for [m - n] when its outcome agrees with [m] and
 * [n]; the lemmas below carry that agreement through the operations
 * [difference.with'.borrow] applies to the difference of the rest.
 *)
(* Fast.conversion.difference.doubling *)
Lemma doubling
  : forall (d : Difference) (m : Nat) (n : Nat),
      match d with
      | Difference.Less      => (m < n)%n
      | Difference.Equal     => m = n
      | Difference.Greater p => (n + convert.into.nat p)%n = m
      end ->
      match Difference.append.zero d with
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

Module doubling. (* Fast.conversion.difference.doubling *)

(* Fast.conversion.difference.doubling.successor *)
Lemma successor
  : forall (d : Difference) (m : Nat) (n : Nat),
      match d with
      | Difference.Less      => (m < n)%n
      | Difference.Equal     => m = n
      | Difference.Greater p => (n + convert.into.nat p)%n = m
      end ->
      match Difference.append.one d with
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

End doubling. (* Fast.conversion.difference.doubling *)

(* Fast.conversion.difference.cancellation *)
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

End difference. (* Fast.conversion.difference *)

(* Fast.conversion.borrow *)
Lemma borrow
  : forall (borrow : Bool) (a : Fast) (b : Fast),
      match borrow with
      | true  =>
          match difference.with'.borrow true a b with
          | Difference.Less      => (convert.into.nat a < Nat.Successor (convert.into.nat b))%n
          | Difference.Equal     => convert.into.nat a = Nat.Successor (convert.into.nat b)
          | Difference.Greater p => (Nat.Successor (convert.into.nat b) + convert.into.nat p)%n = convert.into.nat a
          end
      | false =>
          match difference.with'.borrow false a b with
          | Difference.Less      => (convert.into.nat a < convert.into.nat b)%n
          | Difference.Equal     => convert.into.nat a = convert.into.nat b
          | Difference.Greater p => (convert.into.nat b + convert.into.nat p)%n = convert.into.nat a
          end
      end.
Proof.
  intros borrow a.
  extro &borrow.
  match a with | | a' by IH | a' by IH end per Nat.Fast.induction.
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
                (difference.with'.borrow false &a' Unity) (convert.into.nat &a') Nat.One (&IH false Unity)).
      *
        let proof h := conversion.difference.doubling.successor
                        (difference.with'.borrow false &a' Unity) (convert.into.nat &a') Nat.One
                        (&IH false Unity).
        ipso (modus aequans
                (conversion.difference.cancellation
                  (Difference.append.one (difference.with'.borrow false &a' Unity))
                  (convert.into.nat &a' + convert.into.nat &a')%n Nat.One),
                &h).
    +
      match borrow with | | end.
      *
        let proof h := conversion.difference.doubling.successor
                        (difference.with'.borrow true &a' &b') (convert.into.nat &a')
                        (Nat.Successor (convert.into.nat &b')) (&IH true &b').
        leibniz (Nat.addition.successor (convert.into.nat &b') (convert.into.nat &b')) in &h.
        ipso (modus aequans
                (conversion.difference.cancellation
                  (Difference.append.one (difference.with'.borrow true &a' &b'))
                  (convert.into.nat &a' + convert.into.nat &a')%n
                  (Nat.Successor (convert.into.nat &b' + convert.into.nat &b')%n)),
                &h).
      *
        ipso (conversion.difference.doubling
                (difference.with'.borrow false &a' &b') (convert.into.nat &a') (convert.into.nat &b')
                (&IH false &b')).
    +
      match borrow with | | end.
      *
        let proof h := conversion.difference.doubling
                        (difference.with'.borrow true &a' &b') (convert.into.nat &a')
                        (Nat.Successor (convert.into.nat &b')) (&IH true &b').
        leibniz (Nat.addition.successor (convert.into.nat &b') (convert.into.nat &b')) in &h.
        ipso &h.
      *
        let proof h := conversion.difference.doubling.successor
                        (difference.with'.borrow true &a' &b') (convert.into.nat &a')
                        (Nat.Successor (convert.into.nat &b')) (&IH true &b').
        leibniz (Nat.addition.successor (convert.into.nat &b') (convert.into.nat &b')) in &h.
        ipso (modus aequans
                (conversion.difference.cancellation
                  (Difference.append.one (difference.with'.borrow true &a' &b'))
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
                (difference.with'.borrow false &a' Unity) (convert.into.nat &a') Nat.One (&IH false Unity)).
      *
        simpl in |- *.
        quod idem est.
    +
      match borrow with | | end.
      *
        let proof h := conversion.difference.doubling
                        (difference.with'.borrow false &a' &b') (convert.into.nat &a') (convert.into.nat &b')
                        (&IH false &b').
        ipso (modus aequans
                (conversion.difference.cancellation
                  (Difference.append.zero (difference.with'.borrow false &a' &b'))
                  (convert.into.nat &a' + convert.into.nat &a')%n (convert.into.nat &b' + convert.into.nat &b')%n),
                &h).
      *
        ipso (conversion.difference.doubling.successor
                (difference.with'.borrow false &a' &b') (convert.into.nat &a') (convert.into.nat &b')
                (&IH false &b')).
    +
      match borrow with | | end.
      *
        let proof h := conversion.difference.doubling.successor
                        (difference.with'.borrow true &a' &b') (convert.into.nat &a')
                        (Nat.Successor (convert.into.nat &b')) (&IH true &b').
        leibniz (Nat.addition.successor (convert.into.nat &b') (convert.into.nat &b')) in &h.
        ipso &h.
      *
        let proof h := conversion.difference.doubling
                        (difference.with'.borrow false &a' &b') (convert.into.nat &a') (convert.into.nat &b')
                        (&IH false &b').
        ipso (modus aequans
                (conversion.difference.cancellation
                  (Difference.append.zero (difference.with'.borrow false &a' &b'))
                  (convert.into.nat &a' + convert.into.nat &a')%n (convert.into.nat &b' + convert.into.nat &b')%n),
                &h).
Qed.

(* What each outcome of [difference] says of the two numbers. *)
(* Fast.conversion.difference *)
Lemma difference
  : forall (a : Fast) (b : Fast),
      match Nat.Fast.difference a b with
      | Difference.Less      => (convert.into.nat a < convert.into.nat b)%n
      | Difference.Equal     => convert.into.nat a = convert.into.nat b
      | Difference.Greater p => (convert.into.nat b + convert.into.nat p)%n = convert.into.nat a
      end.
Proof.
  intros a b.
  ipso (conversion.borrow false &a &b).
Qed.

(* Fast.conversion.comparison *)
Theorem comparison
  : forall (a : Fast) (b : Fast),
      compare a b = Nat.compare (convert.into.nat a) (convert.into.nat b).
Proof.
  intros a b.
  simpl compare in |- *.
  let proof h := conversion.difference &a &b.
  extro &h.
  match (Nat.Fast.difference &a &b) with | | | p end.
  -
    intro h.
    ipso (Nat.comparison.strict.backward.specification &h).
  -
    intro h.
    ipso (Nat.comparison.equality.backward.specification &h).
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

(* Fast.conversion.subtraction *)
Theorem subtraction
  : forall (a : Fast) (b : Fast),
      Option.map convert.into.nat (sub a b) = Nat.sub (convert.into.nat a) (convert.into.nat b).
Proof.
  intros a b.
  simpl sub in |- *.
  let proof h := conversion.difference &a &b.
  extro &h.
  match (Nat.Fast.difference &a &b) with | | | p end.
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

Module subtraction. (* Fast.conversion.subtraction *)

(* Fast.conversion.subtraction.saturating *)
Theorem saturating
  : forall (a : Fast) (b : Fast),
      convert.into.nat (sub.saturating a b) = Nat.sub.saturating (convert.into.nat a) (convert.into.nat b).
Proof.
  intros a b.
  simpl sub.saturating, Nat.sub.saturating in |- *.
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

End subtraction. (* Fast.conversion.subtraction *)

(* Fast.conversion.injectivity *)
Theorem injectivity
  : forall {a : Fast} {b : Fast}, convert.into.nat a = convert.into.nat b -> a = b.
Proof.
  intros a b e.
  leibniz <- (conversion.section &a), <- (conversion.section &b) in |- *.
  leibniz &e in |- *.
  quod idem est.
Qed.

(* Fast.conversion.order *)
Theorem order
  : forall (a : Fast) (b : Fast), LessThan a b <-> Nat.LessThan (convert.into.nat a) (convert.into.nat b).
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

End conversion. (* Fast.conversion *)

Module incrementation. (* Fast.incrementation *)

(* Fast.incrementation.specification *)
Theorem specification : forall (b : Fast), ++ b = b + Unity.
Proof.
  intro b.
  lemma facto : convert.into.nat (++ &b) = convert.into.nat (&b + Unity).
  {
    leibniz
      (conversion.successor &b),
      (conversion.addition &b Unity),
      (Nat.addition.commutativity (convert.into.nat &b) (convert.into.nat Unity))
      in |- *.
    simpl in |- *.
    quod idem est.
  }
  ipso (conversion.injectivity &facto).
Qed.

End incrementation. (* Fast.incrementation *)

Module addition. (* Fast.addition *)

(* Fast.addition.associativity *)
Theorem associativity
  : forall (a : Fast) (b : Fast) (c : Fast), (a + b) + c = a + (b + c).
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

(* Fast.addition.commutativity *)
Theorem commutativity : forall (a : Fast) (b : Fast), a + b = b + a.
Proof.
  intros a b.
  lemma f : convert.into.nat (&a + &b) = convert.into.nat (&b + &a).
  {
    leibniz (conversion.addition &a &b), (conversion.addition &b &a) in |- *.
    ipso (Nat.addition.commutativity (convert.into.nat &a) (convert.into.nat &b)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* Fast.addition.cancellativity *)
Theorem cancellativity
  : forall (a : Fast) (b : Fast) (c : Fast),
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

(* Fast.addition.doubling *)
Theorem doubling : forall (b : Fast), b + b = b :: 0.
Proof.
  intro b.
  lemma facto : convert.into.nat (&b + &b) = convert.into.nat (&b :: 0).
  {
    leibniz (conversion.addition &b &b) in |- *.
    simpl in |- *.
    quod idem est.
  }
  ipso (conversion.injectivity &facto).
Qed.

End addition. (* Fast.addition *)

Module multiplication. (* Fast.multiplication *)

(* Fast.multiplication.associativity *)
Theorem associativity
  : forall (a : Fast) (b : Fast) (c : Fast), (a * b) * c = a * (b * c).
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

(* Fast.multiplication.commutativity *)
Theorem commutativity : forall (a : Fast) (b : Fast), a * b = b * a.
Proof.
  intros a b.
  lemma f : convert.into.nat (&a * &b) = convert.into.nat (&b * &a).
  {
    leibniz (conversion.multiplication &a &b), (conversion.multiplication &b &a) in |- *.
    ipso (Nat.multiplication.commutativity (convert.into.nat &a) (convert.into.nat &b)).
  }
  ipso (conversion.injectivity &f).
Qed.

(* Fast.multiplication.identity *)
Theorem identity
  : forall (b : Fast), (Unity * b = b) /\ (b * Unity = b).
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

(* Fast.multiplication.cancellativity *)
Theorem cancellativity
  : forall (a : Fast) (b : Fast) (c : Fast),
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

Module distributivity. (* Fast.multiplication.distributivity *)

Module over. (* Fast.multiplication.distributivity.over *)

(* Fast.multiplication.distributivity.over.addition *)
Theorem addition
  : forall (a : Fast) (b : Fast) (c : Fast),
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

End over. (* Fast.multiplication.distributivity.over *)

End distributivity. (* Fast.multiplication.distributivity *)

End multiplication. (* Fast.multiplication *)

Module order. (* Fast.order *)

Module strict. (* Fast.order.strict *)

(* Fast.order.strict.irreflexivity *)
Theorem irreflexivity : forall (b : Fast), ~ (b < b).
Proof.
  intros b h.
  ipso (Nat.order.strict.irreflexivity (convert.into.nat &b) (modus aequans (conversion.order &b &b), &h)).
Qed.

(* Fast.order.strict.transitivity *)
Theorem transitivity
  : forall {a : Fast} {b : Fast} {c : Fast}, a < b -> b < c -> a < c.
Proof.
  intros a b c h1 h2.
  let proof n := Nat.order.strict.transitivity
                  (modus aequans (conversion.order &a &b), &h1)
                  (modus aequans (conversion.order &b &c), &h2).
  ipso (modus aequans (conversion.order &a &c), &n).
Qed.

(* Fast.order.strict.trichotomy *)
Theorem trichotomy
  : forall (a : Fast) (b : Fast), (a < b) \/ (a = b) \/ (b < a).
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

(* Fast.order.strict.wellfoundedness *)
Theorem wellfoundedness : forall (b : Fast), Accessible (<) b.
Proof.
  intro b.
  lemma descent
    : Induction.Step (Induced Nat.LessThan convert.into.nat) (fun (x : Fast) . Accessible (<) x).
  {
    intros x recurse.
    ipso (Accessible.introduction
            (fun (y : Fast) (h : y < &x) .
              &recurse y (Induced.introduction (modus aequans (conversion.order y &x), h)))).
  }
  ipso (Accessible.recursion &descent &b
          (@WF.accessibility _ _ (WF.induced.preservation Nat.LessThan convert.into.nat
            {| WF.accessibility := Nat.order.strict.wellfoundedness |}) &b)).
Defined.

End strict. (* Fast.order.strict *)

End order. (* Fast.order *)

Module exponentiation. (* Fast.exponentiation *)

(* Fast.exponentiation.doubling *)
Theorem doubling : forall (l : Fast), (Unity :: 0) ^ (++ l) = ((Unity :: 0) ^ l) :: 0.
Proof.
  intro l.
  lemma facto
    : convert.into.nat ((Unity :: 0) ^ (++ &l)) = convert.into.nat (((Unity :: 0) ^ &l) :: 0).
  {
    lemma appended
      : convert.into.nat (((Unity :: 0) ^ &l) :: 0)
        = (convert.into.nat ((Unity :: 0) ^ &l)%nat_fast
          + convert.into.nat ((Unity :: 0) ^ &l)%nat_fast)%n.
    {
      simpl in |- *.
      quod idem est.
    }
    leibniz
      &appended,
      (conversion.exponentiation (Unity :: 0) (++ &l)),
      (conversion.exponentiation (Unity :: 0) &l),
      (conversion.successor &l)
      in |- *.
    simpl in |- *.
    quod idem est.
  }
  ipso (conversion.injectivity &facto).
Qed.

Module addition. (* Fast.exponentiation.addition *)

(* Fast.exponentiation.addition.homomorphism *)
Theorem homomorphism
  : forall (b : Fast) (i : Fast) (j : Fast), b ^ (i + j) = b ^ i * b ^ j.
Proof.
  intros b i j.
  lemma split : forall (x : Nat) (k : Nat) (l : Nat), (x ^ k * x ^ l = x ^ (k + l))%n.
  {
    intros x k l.
    match &k with | | k' by IH end per Nat.induction.
    - simpl in |- *.
      quod idem est.
    - simpl in |- *.
      leibniz (Nat.multiplication.associativity &x (&x ^ &k')%n (&x ^ &l)%n) in |- *.
      leibniz &IH in |- *.
      quod idem est.
  }
  lemma facto : convert.into.nat (&b ^ (&i + &j)) = convert.into.nat (&b ^ &i * &b ^ &j).
  {
    leibniz
      (conversion.exponentiation &b (&i + &j)),
      (conversion.addition &i &j),
      (conversion.multiplication (&b ^ &i) (&b ^ &j)),
      (conversion.exponentiation &b &i),
      (conversion.exponentiation &b &j),
      (&split (convert.into.nat &b) (convert.into.nat &i) (convert.into.nat &j))
      in |- *.
    quod idem est.
  }
  ipso (conversion.injectivity &facto).
Qed.

End addition. (* Fast.exponentiation.addition *)

Module order. (* Fast.exponentiation.order *)

(* Fast.exponentiation.order.extensivity *)
Theorem extensivity : forall (b : Fast) (r : Fast), b <= b ^ r.
Proof.
  intros b r.
  lemma wider : forall (x : Nat) (y : Nat), (x <= x * y)%n.
  {
    intros x y.
    match (Nat.multiplication.identity &x) with | _ unit end.
    match &y with | One | Successor y' end.
    - leibniz &unit in |- *.
      ipso (Closure.Reflexive.reflexivity &x).
    - lemma above : (Nat.One < Nat.Successor &y')%n.
      {
        simpl Nat.LessThan in |- *.
        exists &y'.
        ipso (refl _).
      }
      let proof g := Nat.multiplication.left.order.monotonicity &x _ _ &above.
      leibniz &unit in &g.
      ipso (Closure.Reflexive.inclusion _ _ &g).
  }
  lemma raised : (convert.into.nat &b <= convert.into.nat &b ^ convert.into.nat &r)%n.
  {
    match (convert.into.nat &r) with | One | Successor k end.
    - ipso (Closure.Reflexive.reflexivity (convert.into.nat &b)).
    - ipso (&wider (convert.into.nat &b) (convert.into.nat &b ^ &k)%n).
  }
  leibniz <- (conversion.exponentiation &b &r) in &raised.
  match &raised with | same | less end.
  - ipso (disjoin (conversion.injectivity &same), _).
  - ipso (disjoin _, (modus aequans (conversion.order &b (&b ^ &r)), &less)).
Qed.

End order. (* Fast.exponentiation.order *)

End exponentiation. (* Fast.exponentiation *)

Module length. (* Fast.length *)

(* [b] has [length b] bits: [2^(length b - 1) <= b < 2^(length b)]. *)
(* Fast.length.boundedness *)
Theorem boundedness
  : forall (b : Fast), b < (Unity :: 0) ^ length b /\ (Unity :: 0) ^ length b <= (b :: 0).
Proof.
  intro b.
  lemma doubled : forall (x : Fast) (y : Fast), x < y -> (x :: 0) < (y :: 0).
  {
    intros x y h.
    simpl LessThan in &h |- *.
    match &h with | k e end.
    exists (&k :: 0).
    leibniz <- &e in |- *.
    ipso (refl _).
  }
  lemma kept : forall (x : Fast) (y : Fast), x <= y -> (x :: 0) <= (y :: 0).
  {
    intros x y h.
    match &h with | same | less end.
    - leibniz &same in |- *.
      ipso (Closure.Reflexive.reflexivity (&y :: 0)).
    - ipso (Closure.Reflexive.inclusion _ _ (&doubled &x &y &less)).
  }
  lemma left : forall (x : Fast) (y : Fast) (z : Fast), x <= y -> y < z -> x < z.
  {
    intros x y z h k.
    match &h with | same | less end.
    - leibniz &same in |- *.
      ipso &k.
    - ipso (order.strict.transitivity &less &k).
  }
  lemma right : forall (x : Fast) (y : Fast) (z : Fast), x < y -> y <= z -> x < z.
  {
    intros x y z h k.
    match &k with | same | less end.
    - leibniz <- &same in |- *.
      ipso &h.
    - ipso (order.strict.transitivity &h &less).
  }
  lemma tight : forall (c : Fast), ++ c <= (Unity :: 0) ^ length c.
  {
    intro c.
    match &c with | | c' by IH | c' by IH end per Nat.Fast.induction.
    - ipso (Closure.Reflexive.reflexivity (Unity :: 0)).
    - lemma unfolding : length (&c' :: 0) = ++ (length &c').
      {
        ipso (refl _).
      }
      leibniz &unfolding, (exponentiation.doubling (length &c')) in |- *.
      lemma step : (&c' :: 1) < ((++ &c') :: 0).
      {
        simpl LessThan in |- *.
        exists Unity.
        ipso (refl _).
      }
      ipso (Closure.Reflexive.inclusion _ _ (&right _ _ _ &step (&kept _ _ &IH))).
    - lemma unfolding : length (&c' :: 1) = ++ (length &c').
      {
        ipso (refl _).
      }
      leibniz &unfolding, (exponentiation.doubling (length &c')) in |- *.
      ipso (&kept _ _ &IH).
  }
  lemma lower : forall (c : Fast), (Unity :: 0) ^ length c <= (c :: 0).
  {
    intro c.
    match &c with | | c' by IH | c' by IH end per Nat.Fast.induction.
    - ipso (Closure.Reflexive.reflexivity (Unity :: 0)).
    - lemma unfolding : length (&c' :: 0) = ++ (length &c').
      {
        ipso (refl _).
      }
      leibniz &unfolding, (exponentiation.doubling (length &c')) in |- *.
      ipso (&kept _ _ &IH).
    - lemma unfolding : length (&c' :: 1) = ++ (length &c').
      {
        ipso (refl _).
      }
      leibniz &unfolding, (exponentiation.doubling (length &c')) in |- *.
      lemma step : ((&c' :: 0) :: 0) < ((&c' :: 1) :: 0).
      {
        lemma inner : (&c' :: 0) < (&c' :: 1).
        {
          simpl LessThan in |- *.
          exists Unity.
          ipso (refl _).
        }
        ipso (&doubled _ _ &inner).
      }
      ipso (Closure.Reflexive.inclusion _ _ (&left _ _ _ (&kept _ _ &IH) &step)).
  }
  lemma below : &b < ++ &b.
  {
    simpl LessThan in |- *.
    exists Unity.
    ipso (symm (incrementation.specification &b)).
  }
  ipso (conjoin (&right _ _ _ &below (&tight &b)), (&lower &b)).
Qed.

End length. (* Fast.length *)

Module comparison. (* Fast.comparison *)

(* Fast.comparison.specification *)
Theorem specification
  : forall (a : Fast) (b : Fast),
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

(* Fast.comparison.antisymmetry *)
Theorem antisymmetry
  : forall (a : Fast) (b : Fast), compare a b = Comparison.transpose (compare b a).
Proof.
  intros a b.
  leibniz (conversion.comparison &a &b), (conversion.comparison &b &a) in |- *.
  ipso (Nat.comparison.antisymmetry (convert.into.nat &a) (convert.into.nat &b)).
Qed.

Module maximum. (* Fast.comparison.maximum *)

(* Fast.comparison.maximum.identity *)
Theorem identity
  : forall (b : Fast), (max Unity b = b) /\ (max b Unity = b).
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
      ipso (conversion.injectivity &e).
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

End maximum. (* Fast.comparison.maximum *)

End comparison. (* Fast.comparison *)

Module dec. (* Fast.dec *)

Module leading. (* Fast.dec.leading *)

(* The digits of a [Fast] open with a digit from 1 to 9: there is a first
 * digit, since [b] is not 0, and doubling keeps it from being 0, as a carry
 * out of it becomes a new first digit 1.
 *)
(* Fast.dec.leading.positivity *)
Theorem positivity
  : forall (b : Fast),
      match convert.into.dec b with
      | Literal.DEC.Unsigned.End    => Falsum
      | Literal.DEC.Unsigned.Zero _ => Falsum
      | _                             => Verum
      end.
Proof.
  intro b.
  match &b with | | b' by IH | b' by IH end per Nat.Fast.induction.
  - simpl in |- *.
    ipso I.
  - simpl in |- *.
    match (convert.into.dec &b') with | | d | d | d | d | d | d | d | d | d | d end.
    + ex &IH quodlibet.
    + ex &IH quodlibet.
    + simpl in |- *. match (double.dec.with'.carry false &d) with | o e end.
      match &o with | | end; simpl in |- *; ipso I.
    + simpl in |- *. match (double.dec.with'.carry false &d) with | o e end.
      match &o with | | end; simpl in |- *; ipso I.
    + simpl in |- *. match (double.dec.with'.carry false &d) with | o e end.
      match &o with | | end; simpl in |- *; ipso I.
    + simpl in |- *. match (double.dec.with'.carry false &d) with | o e end.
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
    + simpl in |- *. match (double.dec.with'.carry true &d) with | o e end.
      match &o with | | end; simpl in |- *; ipso I.
    + simpl in |- *. match (double.dec.with'.carry true &d) with | o e end.
      match &o with | | end; simpl in |- *; ipso I.
    + simpl in |- *. match (double.dec.with'.carry true &d) with | o e end.
      match &o with | | end; simpl in |- *; ipso I.
    + simpl in |- *. match (double.dec.with'.carry true &d) with | o e end.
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

End leading. (* Fast.dec.leading *)

End dec. (* Fast.dec *)

End Fast. (* Nat.Fast *)

Abbreviation Fast := Fast.T.

End Nat. (* Nat *)

Abbreviation Nat := Nat.T.

Export (notations) Nat.

(* A number of the type is written in decimal or hexadecimal under its
 * scope, [3%n] or [0x1F%n], and a closed one prints in decimal; [0%n] is
 * refused. A literal is built in full, one constructor per unit, so one of
 * 5000 or more draws a warning.
 *)
Number Notation Nat.T Nat.convert.from.numeral Nat.convert.into.numeral (warning after 5000)
  : jw_nat_scope.

Bind Scope jw_nat_scope with Nat.T.

Instance Nat_less_than_well_founded
  : WF (<)%n :=
  {| WF.accessibility := Nat.order.strict.wellfoundedness |}.

Instance Nat_ordered
  : Ordered Nat.compare (<)%n :=
  {| Ordered.transitivity  := @Nat.order.strict.transitivity
   ; Ordered.specification := Nat.comparison.specification
   ; Ordered.antisymmetry  := Nat.comparison.antisymmetry |}.

Instance Nat_add_semigroup
  : Semi.Group Nat.add :=
  {| Semi.Group.associativity := Nat.addition.associativity |}.

Instance Nat_add_cancellative
  : Cancellative Nat.add :=
  {| Cancellative.cancellativity := Nat.addition.cancellativity |}.

Instance Nat_mul_cancellative
  : Cancellative Nat.mul :=
  {| Cancellative.cancellativity := Nat.multiplication.cancellativity |}.

Instance Nat_mul_monoid
  : Monoid Nat.mul Nat.One :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Nat.multiplication.associativity |}
   ; Monoid.identity := Nat.multiplication.identity |}.

Instance Nat_add_commutative
  : Commutative Nat.add :=
  {| Commutative.commutativity := Nat.addition.commutativity |}.

Instance Nat_mul_commutative
  : Commutative Nat.mul :=
  {| Commutative.commutativity := Nat.multiplication.commutativity |}.

Instance Nat_min_semigroup
  : Semi.Group Nat.min :=
  {| Semi.Group.associativity := Ordered.minimum.associativity |}.

Instance Nat_max_monoid
  : Monoid Nat.max Nat.One :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Ordered.maximum.associativity |}
   ; Monoid.identity := Nat.comparison.maximum.identity |}.

Instance Nat_min_commutative
  : Commutative Nat.min :=
  {| Commutative.commutativity := Ordered.minimum.commutativity |}.

Instance Nat_max_commutative
  : Commutative Nat.max :=
  {| Commutative.commutativity := Ordered.maximum.commutativity |}.

Export (notations) Nat.Fast.

(* A number of the type is written in binary digits under its scope,
 * [1011%nat_fast] for eleven, and a closed one prints that way; a literal with
 * any other digit, or opening with 0, is refused. It is also written in
 * decimal digits under the decimal scope, [11%nat_fast_decimal] for the same
 * eleven. The binary notation is declared again last, so a closed number
 * prints in binary unless the decimal scope is open.
 *)
Number Notation Nat.Fast.T Nat.Fast.convert.from.numeral Nat.Fast.convert.into.numeral
  : jw_nat_fast_scope.
Number Notation Nat.Fast.T Nat.Fast.convert.from.numeral.dec Nat.Fast.convert.into.numeral.dec
  : jw_nat_fast_decimal_scope.
Number Notation Nat.Fast.T Nat.Fast.convert.from.numeral Nat.Fast.convert.into.numeral
  : jw_nat_fast_scope.

Instance Nat_Fast_less_than_well_founded
  : WF (<)%nat_fast :=
  {| WF.accessibility := Nat.Fast.order.strict.wellfoundedness |}.

Instance Nat_Fast_ordered
  : Ordered Nat.Fast.compare (<)%nat_fast :=
  {| Ordered.transitivity  := @Nat.Fast.order.strict.transitivity
   ; Ordered.specification := Nat.Fast.comparison.specification
   ; Ordered.antisymmetry  := Nat.Fast.comparison.antisymmetry |}.

Instance Nat_Fast_add_semigroup
  : Semi.Group Nat.Fast.add :=
  {| Semi.Group.associativity := Nat.Fast.addition.associativity |}.

Instance Nat_Fast_add_cancellative
  : Cancellative Nat.Fast.add :=
  {| Cancellative.cancellativity := Nat.Fast.addition.cancellativity |}.

Instance Nat_Fast_mul_cancellative
  : Cancellative Nat.Fast.mul :=
  {| Cancellative.cancellativity := Nat.Fast.multiplication.cancellativity |}.

Instance Nat_Fast_mul_monoid
  : Monoid Nat.Fast.mul Nat.Fast.Unity :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Nat.Fast.multiplication.associativity |}
   ; Monoid.identity := Nat.Fast.multiplication.identity |}.

Instance Nat_Fast_add_commutative
  : Commutative Nat.Fast.add :=
  {| Commutative.commutativity := Nat.Fast.addition.commutativity |}.

Instance Nat_Fast_mul_commutative
  : Commutative Nat.Fast.mul :=
  {| Commutative.commutativity := Nat.Fast.multiplication.commutativity |}.

Instance Nat_Fast_min_semigroup
  : Semi.Group Nat.Fast.min :=
  {| Semi.Group.associativity := Ordered.minimum.associativity |}.

Instance Nat_Fast_max_monoid
  : Monoid Nat.Fast.max Nat.Fast.Unity :=
  {| Monoid.semigroup :=
      {| Semi.Group.associativity := Ordered.maximum.associativity |}
   ; Monoid.identity := Nat.Fast.comparison.maximum.identity |}.

Instance Nat_Fast_min_commutative
  : Commutative Nat.Fast.min :=
  {| Commutative.commutativity := Ordered.minimum.commutativity |}.

Instance Nat_Fast_max_commutative
  : Commutative Nat.Fast.max :=
  {| Commutative.commutativity := Ordered.maximum.commutativity |}.
