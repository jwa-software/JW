(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.Group.
From JW Require Import Coding.Machine.Bit.
From JW Require Import Core.All.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Base.Comparison.
From JW Require Import Types.Former.Assert.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Number.Binary.Bin.
From JW Require Import Types.Number.Integer.
From JW Require Import Types.Number.Nat.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Number.Rational.
From JW Require Import Types.Typeclass.Ordered.

Import Nat.Fast.Bits.

Local Unset Elimination Schemes.

(* A binary floating-point number of IEEE 754: a sign bit, a biased exponent
 * field of [w] bits and a trailing significand field of [t] bits, read as
 * zero, an infinity, a NaN or a finite value [m * 2^e].
 *)

(* The ten classes of IEEE 754's [class] operation, in its order. *)
Module Classification. (* Classification *)

Inductive T : Type :=
  | SignalingNaN      : T
  | QuietNaN          : T
  | NegativeInfinity  : T
  | NegativeNormal    : T
  | NegativeSubnormal : T
  | NegativeZero      : T
  | PositiveZero      : T
  | PositiveSubnormal : T
  | PositiveNormal    : T
  | PositiveInfinity  : T.

Abbreviation Classification := T.

End Classification. (* Classification *)

Abbreviation Classification := Classification.T.

(* What a binary interchange format of IEEE 754 provides: the widths of its
 * fields, its precision, bias and exponent range, and its bits read as a
 * number below [modulus]. Each [Parameter] is a field that every format fills,
 * not an axiom.
 *)
Module Type Format.

(* Format.Bits *)
Parameter Inline Bits : Type.

Module width. (* Format.width *)

(* Format.width.exponent *)
Parameter Inline exponent : Nat.Fast.

Module significand. (* Format.width.significand *)

(* Format.width.significand.trailing *)
Parameter Inline trailing : Nat.Fast.

End significand. (* Format.width.significand *)

End width. (* Format.width *)

(* The number of significand bits, the leading one included. *)
(* Format.precision *)
Parameter Inline precision : Nat.Fast.

(* Format.bias *)
Parameter Inline bias : Nat.Fast.

Module exponent. (* Format.exponent *)

(* Format.exponent.maximum *)
Parameter Inline maximum : Bin.Signed.

(* Format.exponent.minimum *)
Parameter Inline minimum : Bin.Signed.

Module maximum. (* Format.exponent.maximum *)

(* Format.exponent.maximum.specification *)
Parameter specification : exponent.maximum = bias.

End maximum. (* Format.exponent.maximum *)

Module minimum. (* Format.exponent.minimum *)

(* Format.exponent.minimum.specification *)
Parameter specification : exponent.minimum = (1 - exponent.maximum)%b_signed.

End minimum. (* Format.exponent.minimum *)

End exponent. (* Format.exponent *)

Module convert. (* Format.convert *)

Module into. (* Format.convert.into *)

Module nat0. (* Format.convert.into.nat0 *)

(* Format.convert.into.nat0.fast *)
Parameter Inline fast : Bits -> Nat0.Fast.

End nat0. (* Format.convert.into.nat0 *)

End into. (* Format.convert.into *)

Module from. (* Format.convert.from *)

Module nat0. (* Format.convert.from.nat0 *)

(* Format.convert.from.nat0.fast *)
Parameter Inline fast : Nat0.Fast -> Bits.

End nat0. (* Format.convert.from.nat0 *)

End from. (* Format.convert.from *)

End convert. (* Format.convert *)

(* The number of bit patterns. *)
(* Format.modulus *)
Parameter Inline modulus : Nat.Fast.

Module precision. (* Format.precision *)

(* Format.precision.specification *)
Parameter specification : precision = (++ width.significand.trailing)%nat_fast.

End precision. (* Format.precision *)

Module bias. (* Format.bias *)

(* Twice one more than the bias is [2^w]. *)
(* Format.bias.specification *)
Parameter specification : (10 * (++ bias) = 10 ^ width.exponent)%nat_fast.

End bias. (* Format.bias *)

Module modulus. (* Format.modulus *)

(* A sign bit, [w] exponent bits and [t] trailing significand bits. *)
(* Format.modulus.specification *)
Parameter specification
  : modulus = (10 * 10 ^ width.exponent * 10 ^ width.significand.trailing)%nat_fast.

End modulus. (* Format.modulus *)

Module conversion. (* Format.conversion *)

(* Format.conversion.boundedness *)
Parameter boundedness
  : forall (x : Bits), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.

(* Format.conversion.reduction *)
Parameter reduction
  : forall (n : Nat0.Fast),
      convert.into.nat0.fast (convert.from.nat0.fast n) = (n %. modulus)%nat0_fast.

(* Format.conversion.section *)
Parameter section
  : forall (x : Bits), convert.from.nat0.fast (convert.into.nat0.fast x) = x.

End conversion. (* Format.conversion *)

End Format.

(* The number of bits of [b], its leading 1 included. *)
(* length *)
(* [Nat.Fast -> Nat.Fast] *)
Local Fixpoint length (b : Nat.Fast) : Nat.Fast :=
  match b with
  | Nat.Fast.Unity        => Nat.Fast.Unity
  | Nat.Fast.AppendZero c => Nat.Fast.increment (length c)
  | Nat.Fast.AppendOne c  => Nat.Fast.increment (length c)
  end.

(* [2^u] for a positive [u], and [1] otherwise. *)
(* scale *)
(* [Bin.Signed -> Nat.Fast] *)
Local Definition scale := fun (u : Bin.Signed) .
  match u with
  | Bin.Signed.Positive r => (10 ^ r)%nat_fast
  | _                     => Nat.Fast.Unity
  end.

(* The value [(-1)^s * n / d * 2^e], the power of two in the numerator or the
 * denominator by the sign of [e].
 *)
(* exact *)
(* [Bit -> Nat0.Fast -> Nat.Fast -> Bin.Signed -> Rational] *)
Definition exact := fun (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed) .
  let magnitude :=
    Rational.make
      (Nat0.Fast.convert.into.nat0 (scale e * n)%nat0_fast)
      (Nat.Fast.convert.into.nat (scale (Bin.Signed.negate e) * d)%nat_fast)
  in
  match s with
  | Bit.Zero => magnitude
  | Bit.One  => Rational.negate magnitude
  end.

Module positive. (* positive *)

(* positive.injectivity *)
Local Lemma injectivity
  : forall {x : Nat.Fast} {y : Nat.Fast}, Nat0.Fast.Positive x = Nat0.Fast.Positive y -> x = y.
Proof.
  intros x y e.
  congru
    (fun (n : Nat0.Fast) .
      match n with
      | Nat0.Fast.Zero       => &x
      | Nat0.Fast.Positive z => z
      end),
    &e
    |- f.
  simpl in &f.
  ipso &f.
Qed.

(* positive.order *)
Local Lemma order : forall (x : Nat.Fast), (0 < Nat0.Fast.Positive x)%nat0_fast.
Proof.
  intro x.
  simpl Nat0.Fast.LessThan in |- *.
  exists &x.
  ipso (refl _).
Qed.

End positive. (* positive *)

Module increment. (* increment *)

(* increment.specification *)
Local Lemma specification : forall (b : Nat.Fast), (++ b = b + Nat.Fast.Unity)%nat_fast.
Proof.
  intro b.
  lemma facto
    : Nat.Fast.convert.into.nat (++ &b)%nat_fast
      = Nat.Fast.convert.into.nat (&b + Nat.Fast.Unity)%nat_fast.
  {
    leibniz
      (Nat.Fast.conversion.successor &b),
      (Nat.Fast.conversion.addition &b Nat.Fast.Unity),
      (Nat.addition.commutativity
        (Nat.Fast.convert.into.nat &b) (Nat.Fast.convert.into.nat Nat.Fast.Unity))
      in |- *.
    simpl in |- *.
    quod idem est.
  }
  ipso (Nat.Fast.conversion.injectivity &facto).
Qed.

(* increment.extension *)
Local Lemma extension
  : forall (n : Nat0.Fast), (++ n = n + Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
Proof.
  intro n.
  match &n with | | p end.
  - ipso (refl _).
  - let proof i := congru Nat0.Fast.Positive, (increment.specification &p).
    ipso &i.
Qed.

(* increment.positivity *)
Local Lemma positivity : forall (n : Nat0.Fast), (0 < ++ n)%nat0_fast.
Proof.
  intro n.
  match &n with | | p end.
  - ipso (positive.order Nat.Fast.Unity).
  - ipso (positive.order (++ &p)%nat_fast).
Qed.

End increment. (* increment *)

Module multiplication. (* multiplication *)

(* multiplication.interchange *)
Local Lemma interchange
  : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast) (d : Nat0.Fast),
      ((a * b) * (c * d) = (a * c) * (b * d))%nat0_fast.
Proof.
  intros a b c d.
  leibniz
    (Nat0.Fast.multiplication.associativity &a &b (&c * &d)%nat0_fast),
    <- (Nat0.Fast.multiplication.associativity &b &c &d),
    (Nat0.Fast.multiplication.commutativity &b &c),
    (Nat0.Fast.multiplication.associativity &c &b &d),
    <- (Nat0.Fast.multiplication.associativity &a &c (&b * &d)%nat0_fast)
    in |- *.
  quod idem est.
Qed.

Module left. (* multiplication.left *)

(* multiplication.left.commutativity *)
Local Lemma commutativity
  : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat0.Fast), (a * (b * c) = b * (a * c))%nat0_fast.
Proof.
  intros a b c.
  leibniz
    <- (Nat0.Fast.multiplication.associativity &a &b &c),
    (Nat0.Fast.multiplication.commutativity &a &b),
    (Nat0.Fast.multiplication.associativity &b &a &c)
    in |- *.
  quod idem est.
Qed.

(* multiplication.left.cancellation *)
Local Lemma cancellation
  : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
      (0 < k)%nat0_fast -> (k * m = k * n)%nat0_fast -> m = n.
Proof.
  intros k m n h e.
  match (Ordered.order.strict.trichotomy (compare := Nat0.Fast.compare) &m &n)
    with | less | rest end.
  - let proof g := Nat0.Fast.multiplication.left.order.strict.monotonicity &k &m &n &h &less.
    leibniz &e in &g.
    ex (Nat0.Fast.order.strict.irreflexivity _ &g) quodlibet.
  - match &rest with | same | greater end.
    + ipso &same.
    + let proof g := Nat0.Fast.multiplication.left.order.strict.monotonicity &k &n &m &h &greater.
      leibniz &e in &g.
      ex (Nat0.Fast.order.strict.irreflexivity _ &g) quodlibet.
Qed.

Module order. (* multiplication.left.order *)

Module strict. (* multiplication.left.order.strict *)

(* multiplication.left.order.strict.cancellation *)
Local Lemma cancellation
  : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
      (k * m < k * n)%nat0_fast -> (m < n)%nat0_fast.
Proof.
  intros k m n l.
  match (Ordered.order.strict.trichotomy (compare := Nat0.Fast.compare) &m &n)
    with | less | rest end.
  - ipso &less.
  - lemma below : (k * n <= k * m)%nat0_fast.
    {
      lemma flipped : (n <= m)%nat0_fast.
      {
        simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
        match &rest with | same | greater end.
        - ipso (disjoin (symm &same), _).
        - ipso (disjoin _, &greater).
      }
      ipso (Nat0.Fast.multiplication.left.order.monotonicity &k &n &m &flipped).
    }
    ex
      (Nat0.Fast.order.strict.irreflexivity _ (Closure.Reflexive.left.absorption &below &l))
      quodlibet.
Qed.

End strict. (* multiplication.left.order.strict *)

(* multiplication.left.order.cancellation *)
Local Lemma cancellation
  : forall (k : Nat0.Fast) (m : Nat0.Fast) (n : Nat0.Fast),
      (0 < k)%nat0_fast -> (k * m <= k * n)%nat0_fast -> (m <= n)%nat0_fast.
Proof.
  intros k m n h l.
  simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &l |- *.
  match &l with | same | less end.
  - ipso (disjoin (multiplication.left.cancellation &k &m &n &h &same), _).
  - ipso (disjoin _, (multiplication.left.order.strict.cancellation &k &m &n &less)).
Qed.

End order. (* multiplication.left.order *)

End left. (* multiplication.left *)

(* A positive factor on both sides leaves a comparison as it is. *)
(* multiplication.comparison *)
Local Lemma comparison
  : forall (a : Nat0.Fast) (b : Nat0.Fast) (c : Nat.Fast),
      Nat0.Fast.compare (a * Nat0.Fast.Positive c)%nat0_fast (b * Nat0.Fast.Positive c)%nat0_fast
      = Nat0.Fast.compare a b.
Proof.
  intros a b c.
  lemma scaled
    : forall (m : Nat0.Fast) (n : Nat0.Fast),
        (m < n)%nat0_fast -> (m * Nat0.Fast.Positive &c < n * Nat0.Fast.Positive &c)%nat0_fast.
  {
    intros m n h.
    let proof g
      := Nat0.Fast.multiplication.left.order.strict.monotonicity
        (Nat0.Fast.Positive &c) _ _ (positive.order &c) &h.
    leibniz
      (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &c) &m),
      (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &c) &n)
      in &g.
    ipso &g.
  }
  match (Ordered.order.strict.trichotomy (compare := Nat0.Fast.compare) &a &b) with | less | rest
    end.
  - leibniz
      (modus aequans
        (Ordered.comparison.strict.specification (compare := Nat0.Fast.compare) _ _), &less),
      (modus aequans
        (Ordered.comparison.strict.specification (compare := Nat0.Fast.compare) _ _),
        (&scaled _ _ &less))
      in |- *.
    quod idem est.
  - match &rest with | same | greater end.
    + leibniz
        &same,
        (Ordered.comparison.reflexivity (compare := Nat0.Fast.compare) (&b * Nat0.Fast.Positive
          &c)%nat0_fast),
        (Ordered.comparison.reflexivity (compare := Nat0.Fast.compare) &b)
        in |- *.
      quod idem est.
    + leibniz
        (modus aequans
          (Ordered.comparison.strict.transposition.specification (compare := Nat0.Fast.compare) _
            _),
          &greater),
        (modus aequans
          (Ordered.comparison.strict.transposition.specification (compare := Nat0.Fast.compare) _
            _),
          (&scaled _ _ &greater))
        in |- *.
      quod idem est.
Qed.

End multiplication. (* multiplication *)

Module subtraction. (* subtraction *)

(* subtraction.anticommutativity *)
Local Lemma anticommutativity
  : forall (x : Bin.Signed) (y : Bin.Signed), Bin.Signed.negate (x - y)%b_signed = (y - x)%b_signed.
Proof.
  intros x y.
  simpl Bin.Signed.sub in |- *.
  leibniz
    (Bin.Signed.negation.additivity &x (Bin.Signed.negate &y)),
    (Bin.Signed.negation.involution &y),
    (Bin.Signed.addition.commutativity (Bin.Signed.negate &x) &y)
    in |- *.
  quod idem est.
Qed.

(* subtraction.nonnegativity *)
Local Lemma nonnegativity
  : forall (x : Bin.Signed) (y : Bin.Signed), (x <= y)%b_signed -> (0 <= y - x)%b_signed.
Proof.
  intros x y h.
  simpl Bin.Signed.LessThanOrEqualTo, Closure.Reflexive.T in &h |- *.
  match &h with | same | less end.
  - leibniz
      &same, (Bin.Signed.subtraction.specification &y &y), (Bin.Signed.addition.right.inverse &y)
      in |- *.
    ipso (disjoin (refl _), _).
  - ipso (disjoin _, (modus aequans (Bin.Signed.order.subtraction.positivity &x &y), &less)).
Qed.

End subtraction. (* subtraction *)

Module addition. (* addition *)

(* addition.absorption *)
Local Lemma absorption
  : forall (x : Bin.Signed) (y : Bin.Signed), (x + (Bin.Signed.negate x + y))%b_signed = y.
Proof.
  intros x y.
  leibniz
    <- (Bin.Signed.addition.associativity &x (Bin.Signed.negate &x) &y),
    (Bin.Signed.addition.right.inverse &x),
    (Bin.Signed.addition.left.identity &y)
    in |- *.
  quod idem est.
Qed.

End addition. (* addition *)

Module exponentiation. (* exponentiation *)

(* exponentiation.homomorphism *)
Local Lemma homomorphism
  : forall (b : Nat.Fast) (i : Nat.Fast) (j : Nat.Fast), (b ^ (i + j) = b ^ i * b ^ j)%nat_fast.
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
  lemma facto
    : Nat.Fast.convert.into.nat (&b ^ (&i + &j))%nat_fast
      = Nat.Fast.convert.into.nat (&b ^ &i * &b ^ &j)%nat_fast.
  {
    leibniz
      (Nat.Fast.conversion.exponentiation &b (&i + &j)%nat_fast),
      (Nat.Fast.conversion.addition &i &j),
      (Nat.Fast.conversion.multiplication (&b ^ &i)%nat_fast (&b ^ &j)%nat_fast),
      (Nat.Fast.conversion.exponentiation &b &i),
      (Nat.Fast.conversion.exponentiation &b &j),
      (&split
        (Nat.Fast.convert.into.nat &b) (Nat.Fast.convert.into.nat &i)
        (Nat.Fast.convert.into.nat &j))
      in |- *.
    quod idem est.
  }
  ipso (Nat.Fast.conversion.injectivity &facto).
Qed.

(* exponentiation.extension *)
Local Lemma extension
  : forall (b : Nat.Fast) (i : Nat0.Fast) (j : Nat0.Fast),
      (Nat0.Fast.Positive b ^ (i + j)
      = Nat0.Fast.Positive b ^ i * Nat0.Fast.Positive b ^ j)%nat0_fast.
Proof.
  intros b i j.
  match &i with | | p end; match &j with | | q end.
  - ipso (refl _).
  - ipso (refl _).
  - match (Nat.Fast.multiplication.identity (&b ^ &p)%nat_fast) with | _ right end.
    simpl in |- *.
    leibniz &right in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (exponentiation.homomorphism &b &p &q) in |- *.
    quod idem est.
Qed.

(* exponentiation.bound *)
Local Lemma bound
  : forall (r : Nat.Fast),
      (Nat0.Fast.Positive 10%nat_fast <= Nat0.Fast.Positive (10 ^ r)%nat_fast)%nat0_fast.
Proof.
  intro r.
  lemma one
    : forall (z : Nat.Fast), (Nat0.Fast.Positive Nat.Fast.Unity <= Nat0.Fast.Positive z)%nat0_fast.
  {
    intro z.
    ipso (Nat0.Fast.order.succession _ _ (positive.order &z)).
  }
  match &r with | | c by IH | c by IH end per Nat.Fast.induction.
  - ipso (Closure.Reflexive.reflexivity _).
  - let proof g
      : (Nat0.Fast.Positive (10 ^ &c)%nat_fast * Nat0.Fast.Positive Nat.Fast.Unity
        <= Nat0.Fast.Positive (10 ^ &c)%nat_fast * Nat0.Fast.Positive (10 ^ &c)%nat_fast)%nat0_fast
      := Nat0.Fast.multiplication.left.order.monotonicity _ _ _ (&one (10 ^ &c)%nat_fast).
    match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive (10 ^ &c)%nat_fast))
      with | _ unit end.
    leibniz &unit in &g.
    ipso (Closure.Reflexive.transitivity _ _ _ &IH &g).
  - let proof g
      : (Nat0.Fast.Positive 10%nat_fast * Nat0.Fast.Positive Nat.Fast.Unity
        <= Nat0.Fast.Positive 10%nat_fast
          * (Nat0.Fast.Positive (10 ^ &c)%nat_fast
            * Nat0.Fast.Positive (10 ^ &c)%nat_fast))%nat0_fast
      := Nat0.Fast.multiplication.left.order.monotonicity _ _ _ (&one (10 ^ &c * 10 ^ &c)%nat_fast).
    match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive 10%nat_fast)) with | _ unit end.
    leibniz &unit in &g.
    ipso &g.
Qed.

End exponentiation. (* exponentiation *)

Module scaling. (* scaling *)

(* scaling.power *)
Local Lemma power
  : forall (u : Bin.Signed),
      Nat0.Fast.Positive (scale u) = (Nat0.Fast.Positive 10%nat_fast ^ Bin.Signed.ramp u)%nat0_fast.
Proof.
  intro u.
  match &u with | r | | r end; ipso (refl _).
Qed.

(* The powers of two of a sum and of its parts balance: [2^(u + v)] is
 * [2^u * 2^v].
 *)
(* scaling.addition *)
Local Lemma addition
  : forall (u : Bin.Signed) (v : Bin.Signed),
      (scale (u + v)%b_signed * (scale (Bin.Signed.negate u) * scale (Bin.Signed.negate v))
      = scale (Bin.Signed.negate (u + v)%b_signed) * (scale u * scale v))%nat_fast.
Proof.
  intros u v.
  let proof balance :=
    Bin.Signed.difference.specification
      (Bin.Signed.ramp &u + Bin.Signed.ramp &v)%nat0_fast
      (Bin.Signed.ramp (Bin.Signed.negate &u) + Bin.Signed.ramp (Bin.Signed.negate &v))%nat0_fast.
  lemma facto
    : Nat0.Fast.Positive
        (scale (&u + &v)%b_signed
          * (scale (Bin.Signed.negate &u) * scale (Bin.Signed.negate &v)))%nat_fast
      = Nat0.Fast.Positive
          (scale (Bin.Signed.negate (&u + &v)%b_signed) * (scale &u * scale &v))%nat_fast.
  {
    lemma product
      : forall (x : Nat.Fast) (y : Nat.Fast),
          Nat0.Fast.Positive (x * y)%nat_fast
          = (Nat0.Fast.Positive x * Nat0.Fast.Positive y)%nat0_fast.
    {
      intros x y.
      ipso (refl _).
    }
    leibniz
      (&product (scale (&u + &v)%b_signed)
        (scale (Bin.Signed.negate &u) * scale (Bin.Signed.negate &v))%nat_fast),
      (&product (scale (Bin.Signed.negate &u)) (scale (Bin.Signed.negate &v))),
      (&product (scale (Bin.Signed.negate (&u + &v)%b_signed)) (scale &u * scale &v)%nat_fast),
      (&product (scale &u) (scale &v)),
      (scaling.power (&u + &v)%b_signed),
      (scaling.power (Bin.Signed.negate &u)),
      (scaling.power (Bin.Signed.negate &v)),
      (scaling.power (Bin.Signed.negate (&u + &v)%b_signed)),
      (scaling.power &u),
      (scaling.power &v),
      <- (exponentiation.extension 10%nat_fast
        (Bin.Signed.ramp (Bin.Signed.negate &u)) (Bin.Signed.ramp (Bin.Signed.negate &v))),
      <- (exponentiation.extension 10%nat_fast (Bin.Signed.ramp &u) (Bin.Signed.ramp &v)),
      <- (exponentiation.extension 10%nat_fast
        (Bin.Signed.ramp (&u + &v)%b_signed)
        (Bin.Signed.ramp (Bin.Signed.negate &u)
          + Bin.Signed.ramp (Bin.Signed.negate &v))%nat0_fast),
      <- (exponentiation.extension 10%nat_fast
        (Bin.Signed.ramp (Bin.Signed.negate (&u + &v)%b_signed))
        (Bin.Signed.ramp &u + Bin.Signed.ramp &v)%nat0_fast)
      in |- *.
    ipso (congru (Nat0.Fast.power (Nat0.Fast.Positive 10%nat_fast)), &balance).
  }
  ipso (positive.injectivity &facto).
Qed.

(* scaling.difference *)
Local Lemma difference
  : forall (x : Nat.Fast) (y : Nat.Fast),
      (scale (x - y)%b_signed * 10 ^ y = scale (y - x)%b_signed * 10 ^ x)%nat_fast.
Proof.
  intros x y.
  lemma negation : Bin.Signed.negate (x - y)%b_signed = (y - x)%b_signed.
  {
    simpl Bin.Signed.sub in |- *.
    leibniz
      (Bin.Signed.negation.additivity
        (Bin.Signed.Positive &x) (Bin.Signed.negate (Bin.Signed.Positive &y))),
      (Bin.Signed.negation.involution (Bin.Signed.Positive &y)),
      (Bin.Signed.addition.commutativity
        (Bin.Signed.negate (Bin.Signed.Positive &x)) (Bin.Signed.Positive &y))
      in |- *.
    quod idem est.
  }
  let proof a := scaling.addition (x - y)%b_signed (Bin.Signed.Positive &y).
  leibniz (Bin.Signed.addition.inversion.subtraction x y), &negation in &a.
  let proof b
    : (10 ^ &x * (scale (y - x)%b_signed * Nat.Fast.Unity)
      = scale (x - y)%b_signed * 10 ^ &y)%nat_fast
    := &a.
  match (Nat.Fast.multiplication.identity (scale (y - x)%b_signed)) with | _ right end.
  leibniz &right in &b.
  leibniz
    (Nat.Fast.multiplication.commutativity (scale (y - x)%b_signed) (10 ^ &x)%nat_fast), &b
    in |- *.
  quod idem est.
Qed.

(* scaling.negation *)
Local Lemma negation
  : forall (j : Bin.Signed), (0 <= j)%b_signed -> scale (Bin.Signed.negate j) = Nat.Fast.Unity.
Proof.
  intros j h.
  match &j with | r | | r end.
  - simpl Bin.Signed.LessThanOrEqualTo, Closure.Reflexive.T in &h.
    match &h with | same | less end.
    + ex &same quodlibet.
    + ex
        (Bin.Signed.order.strict.irreflexivity _
          (Bin.Signed.order.strict.transitivity &less (Bin.Signed.order.sign.negativity &r)))
        quodlibet.
  - ipso (refl _).
  - ipso (refl _).
Qed.

End scaling. (* scaling *)

Module length. (* length *)

(* length.doubling *)
Local Lemma doubling : forall (l : Nat.Fast), (10 ^ (++ l) = (10 ^ l) :: 0)%nat_fast.
Proof.
  intro l.
  lemma facto
    : Nat.Fast.convert.into.nat (10 ^ (++ &l))%nat_fast
      = Nat.Fast.convert.into.nat ((10 ^ &l) :: 0)%nat_fast.
  {
    lemma appended
      : Nat.Fast.convert.into.nat ((10 ^ &l) :: 0)%nat_fast
        = (Nat.Fast.convert.into.nat (10 ^ &l)%nat_fast
          + Nat.Fast.convert.into.nat (10 ^ &l)%nat_fast)%n.
    {
      simpl in |- *.
      quod idem est.
    }
    leibniz
      &appended,
      (Nat.Fast.conversion.exponentiation 10%nat_fast (++ &l)%nat_fast),
      (Nat.Fast.conversion.exponentiation 10%nat_fast &l),
      (Nat.Fast.conversion.successor &l)
      in |- *.
    simpl in |- *.
    quod idem est.
  }
  ipso (Nat.Fast.conversion.injectivity &facto).
Qed.

(* [b] has [length b] bits: [2^(length b - 1) <= b < 2^(length b)]. *)
(* length.bounds *)
Local Lemma bounds
  : forall (b : Nat.Fast),
      (Nat0.Fast.Positive b < Nat0.Fast.Positive (10 ^ length b)%nat_fast)%nat0_fast
      /\ (Nat0.Fast.Positive (10 ^ length b)%nat_fast
        <= Nat0.Fast.Positive (b :: 0)%nat_fast)%nat0_fast.
Proof.
  intro b.
  match &b with | | c by IH | c by IH end per Nat.Fast.induction.
  - divide et impera.
    + simpl Nat0.Fast.LessThan in |- *.
      exists Nat.Fast.Unity.
      ipso (refl _).
    + ipso (Closure.Reflexive.reflexivity _).
  - match &IH with | below above end.
    lemma unfolding : length (&c :: 0)%nat_fast = Nat.Fast.increment (length &c).
    {
      ipso (refl _).
    }
    leibniz &unfolding, (length.doubling (length &c)) in |- *.
    divide et impera.
    + ipso
        (Nat0.Fast.multiplication.left.order.strict.monotonicity
          (Nat0.Fast.Positive 10%nat_fast) _ _ (positive.order 10%nat_fast) &below).
    + ipso
        (Nat0.Fast.multiplication.left.order.monotonicity
          (Nat0.Fast.Positive 10%nat_fast) _ _ &above).
  - match &IH with | below above end.
    lemma unfolding : length (&c :: 1)%nat_fast = Nat.Fast.increment (length &c).
    {
      ipso (refl _).
    }
    leibniz &unfolding, (length.doubling (length &c)) in |- *.
    divide et impera.
    + lemma one : (Nat0.Fast.Positive Nat.Fast.Unity < Nat0.Fast.Positive 10%nat_fast)%nat0_fast.
      {
        simpl Nat0.Fast.LessThan in |- *.
        exists Nat.Fast.Unity.
        ipso (refl _).
      }
      ipso
        (Nat0.Fast.order.positional.boundedness
          (Nat0.Fast.Positive 10%nat_fast) _ _ (Nat0.Fast.Positive Nat.Fast.Unity) &below &one).
    + lemma step
        : (Nat0.Fast.Positive ((&c :: 0) :: 0)%nat_fast
          < Nat0.Fast.Positive ((&c :: 1) :: 0)%nat_fast)%nat0_fast.
      {
        simpl Nat0.Fast.LessThan in |- *.
        exists 10%nat_fast.
        ipso (refl _).
      }
      let proof doubled
        : (Nat0.Fast.Positive ((10 ^ length &c) :: 0)%nat_fast
          <= Nat0.Fast.Positive ((&c :: 0) :: 0)%nat_fast)%nat0_fast
        := Nat0.Fast.multiplication.left.order.monotonicity
          (Nat0.Fast.Positive 10%nat_fast) _ _ &above.
      ipso (Closure.Reflexive.transitivity _ _ _ &doubled (Closure.Reflexive.inclusion _ _ &step)).
Qed.

End length. (* length *)

Module exponent. (* exponent *)

(* With [a < x <= 2a], [d < y <= 2d] and [s * y = t * x], the fraction
 * [t * a / (s * d)] lies in [[1/2, 1)] when [y * a < x * d] and in [[1, 2)]
 * otherwise.
 *)
(* exponent.estimation *)
Local Lemma estimation
  : forall (a : Nat.Fast) (d : Nat.Fast) (x : Nat.Fast) (y : Nat.Fast)
      (s : Nat.Fast) (t : Nat.Fast),
      (s * y = t * x)%nat0_fast
      -> (a < x)%nat0_fast
      -> (x <= 10%nat_fast * a)%nat0_fast
      -> (d < y)%nat0_fast
      -> (y <= 10%nat_fast * d)%nat0_fast
      -> ((y * a < x * d)%nat0_fast
          -> (s * d <= 10%nat_fast * (t * a))%nat0_fast /\ (t * a < s * d)%nat0_fast)
        /\ ((x * d <= y * a)%nat0_fast
          -> (s * d <= t * a)%nat0_fast /\ (t * a < 10%nat_fast * (s * d))%nat0_fast).
Proof.
  intros a d x y s t identity a_below a_above d_below d_above.
  let proof positive_y := positive.order &y.
  let proof positive_t := positive.order &t.
  lemma shifted
    : forall (z : Nat0.Fast),
        (Nat0.Fast.Positive &y * (Nat0.Fast.Positive &s * z)
        = Nat0.Fast.Positive &t * (Nat0.Fast.Positive &x * z))%nat0_fast.
  {
    intro z.
    leibniz
      <- (Nat0.Fast.multiplication.associativity
        (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &s) &z),
      (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &s)),
      &identity,
      (Nat0.Fast.multiplication.associativity (Nat0.Fast.Positive &t) (Nat0.Fast.Positive &x) &z)
      in |- *.
    quod idem est.
  }
  divide et impera.
  - intro less.
    divide et impera.
    + lemma raised
        : (Nat0.Fast.Positive &y * (Nat0.Fast.Positive &s * Nat0.Fast.Positive &d)
          <= Nat0.Fast.Positive &y
            * (Nat0.Fast.Positive 10%nat_fast
              * (Nat0.Fast.Positive &t * Nat0.Fast.Positive &a)))%nat0_fast.
      {
        leibniz
          (&shifted (Nat0.Fast.Positive &d)),
          (multiplication.left.commutativity
            (Nat0.Fast.Positive &y) (Nat0.Fast.Positive 10%nat_fast)
            (Nat0.Fast.Positive &t * Nat0.Fast.Positive &a)%nat0_fast),
          (multiplication.left.commutativity
            (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &t) (Nat0.Fast.Positive &a)),
          (multiplication.left.commutativity
            (Nat0.Fast.Positive 10%nat_fast) (Nat0.Fast.Positive &t)
            (Nat0.Fast.Positive &y * Nat0.Fast.Positive &a)%nat0_fast)
          in |- *.
        let proof first
          := Nat0.Fast.multiplication.left.order.monotonicity (Nat0.Fast.Positive &d) _ _ &a_above.
        leibniz
          (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &d) (Nat0.Fast.Positive &x)),
          (Nat0.Fast.multiplication.commutativity
            (Nat0.Fast.Positive &d)
            (Nat0.Fast.Positive 10%nat_fast * Nat0.Fast.Positive &a)%nat0_fast)
          in &first.
        let proof second
          := Nat0.Fast.multiplication.left.order.strict.monotonicity
            (Nat0.Fast.Positive 10%nat_fast * Nat0.Fast.Positive &a)%nat0_fast _ _
            (positive.order (10 * &a)%nat_fast) &d_below.
        leibniz
          (Nat0.Fast.multiplication.associativity
            (Nat0.Fast.Positive 10%nat_fast) (Nat0.Fast.Positive &a) (Nat0.Fast.Positive &y)),
          (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &a) (Nat0.Fast.Positive &y))
          in &second.
        ipso
          (Nat0.Fast.multiplication.left.order.monotonicity (Nat0.Fast.Positive &t) _ _
            (Closure.Reflexive.inclusion _ _ (Closure.Reflexive.left.absorption &first &second))).
      }
      ipso (multiplication.left.order.cancellation _ _ _ &positive_y &raised).
    + lemma raised
        : (Nat0.Fast.Positive &y * (Nat0.Fast.Positive &t * Nat0.Fast.Positive &a)
          < Nat0.Fast.Positive &y * (Nat0.Fast.Positive &s * Nat0.Fast.Positive &d))%nat0_fast.
      {
        leibniz
          (&shifted (Nat0.Fast.Positive &d)),
          (multiplication.left.commutativity
            (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &t) (Nat0.Fast.Positive &a))
          in |- *.
        ipso
          (Nat0.Fast.multiplication.left.order.strict.monotonicity
            (Nat0.Fast.Positive &t) _ _ &positive_t &less).
      }
      ipso (multiplication.left.order.strict.cancellation _ _ _ &raised).
  - intro more.
    divide et impera.
    + lemma raised
        : (Nat0.Fast.Positive &y * (Nat0.Fast.Positive &s * Nat0.Fast.Positive &d)
          <= Nat0.Fast.Positive &y * (Nat0.Fast.Positive &t * Nat0.Fast.Positive &a))%nat0_fast.
      {
        leibniz
          (&shifted (Nat0.Fast.Positive &d)),
          (multiplication.left.commutativity
            (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &t) (Nat0.Fast.Positive &a))
          in |- *.
        ipso (Nat0.Fast.multiplication.left.order.monotonicity (Nat0.Fast.Positive &t) _ _ &more).
      }
      ipso (multiplication.left.order.cancellation _ _ _ &positive_y &raised).
    + lemma raised
        : (Nat0.Fast.Positive &y * (Nat0.Fast.Positive &t * Nat0.Fast.Positive &a)
          < Nat0.Fast.Positive &y
            * (Nat0.Fast.Positive 10%nat_fast
              * (Nat0.Fast.Positive &s * Nat0.Fast.Positive &d)))%nat0_fast.
      {
        leibniz
          (multiplication.left.commutativity
            (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &t) (Nat0.Fast.Positive &a)),
          (multiplication.left.commutativity
            (Nat0.Fast.Positive &y) (Nat0.Fast.Positive 10%nat_fast)
            (Nat0.Fast.Positive &s * Nat0.Fast.Positive &d)%nat0_fast),
          (&shifted (Nat0.Fast.Positive &d)),
          (multiplication.left.commutativity
            (Nat0.Fast.Positive 10%nat_fast) (Nat0.Fast.Positive &t)
            (Nat0.Fast.Positive &x * Nat0.Fast.Positive &d)%nat0_fast)
          in |- *.
        let proof first
          := Nat0.Fast.multiplication.left.order.strict.monotonicity
            (Nat0.Fast.Positive &y) _ _ &positive_y &a_below.
        let proof second
          := Nat0.Fast.multiplication.left.order.monotonicity (Nat0.Fast.Positive &x) _ _ &d_above.
        leibniz
          (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &x) (Nat0.Fast.Positive &y)),
          (multiplication.left.commutativity
            (Nat0.Fast.Positive &x) (Nat0.Fast.Positive 10%nat_fast) (Nat0.Fast.Positive &d))
          in &second.
        ipso
          (Nat0.Fast.multiplication.left.order.strict.monotonicity (Nat0.Fast.Positive &t) _ _
            &positive_t (Closure.Reflexive.right.absorption &first &second)).
      }
      ipso (multiplication.left.order.strict.cancellation _ _ _ &raised).
Qed.

End exponent. (* exponent *)

(* A [Rational.make] of binary numbers compares as the cross products do. *)
Module fraction. (* fraction *)

(* fraction.embedding *)
Local Lemma embedding
  : forall (u : Nat0.Fast) (v : Nat.Fast),
      (Nat0.Fast.convert.into.nat0 u * Nat.Fast.convert.into.nat v)%z
      = Nat0.Fast.convert.into.nat0 (u * Nat0.Fast.Positive v)%nat0_fast.
Proof.
  intros u v.
  match &u with | | p end.
  - ipso (refl _).
  - simpl in |- *.
    leibniz (Nat.Fast.conversion.multiplication &p &v) in |- *.
    quod idem est.
Qed.

(* fraction.comparison *)
Local Lemma comparison
  : forall (x : Nat0.Fast) (y : Nat0.Fast),
      Integer.compare (Nat0.Fast.convert.into.nat0 x) (Nat0.Fast.convert.into.nat0 y)
      = Nat0.Fast.compare x y.
Proof.
  intros x y.
  leibniz (Nat0.Fast.conversion.comparison &x &y) in |- *.
  match &x with | | p end; match &y with | | q end; ipso (refl _).
Qed.

(* fraction.equality *)
Local Lemma equality
  : forall (u : Nat0.Fast) (v : Nat.Fast) (u' : Nat0.Fast) (v' : Nat.Fast),
      Rational.make (Nat0.Fast.convert.into.nat0 u) (Nat.Fast.convert.into.nat v)
      = Rational.make (Nat0.Fast.convert.into.nat0 u') (Nat.Fast.convert.into.nat v')
      <-> (u * Nat0.Fast.Positive v' = u' * Nat0.Fast.Positive v)%nat0_fast.
Proof.
  intros u v u' v'.
  let proof c :=
    Rational.make.characterisation
      (Nat0.Fast.convert.into.nat0 &u) (Nat.Fast.convert.into.nat &v)
      (Nat0.Fast.convert.into.nat0 &u') (Nat.Fast.convert.into.nat &v').
  leibniz (fraction.embedding &u &v'), (fraction.embedding &u' &v) in &c.
  divide et impera.
  - intro h.
    let proof i := modus aequans &c, &h.
    ipso (Nat0.Fast.conversion.injectivity (Integer.embedding.injectivity &i)).
  - intro h.
    lemma facto
      : Integer.convert.from.nat0
          (Nat0.Fast.convert.into.nat0 (&u * Nat0.Fast.Positive &v')%nat0_fast)
        = Integer.convert.from.nat0
            (Nat0.Fast.convert.into.nat0 (&u' * Nat0.Fast.Positive &v)%nat0_fast).
    {
      leibniz &h in |- *.
      quod idem est.
    }
    ipso (modus aequans &c, &facto).
Qed.

(* fraction.order *)
Local Lemma order
  : forall (u : Nat0.Fast) (v : Nat.Fast) (u' : Nat0.Fast) (v' : Nat.Fast),
      (Rational.make (Nat0.Fast.convert.into.nat0 u) (Nat.Fast.convert.into.nat v)
      < Rational.make (Nat0.Fast.convert.into.nat0 u') (Nat.Fast.convert.into.nat v'))%q
      <-> (u * Nat0.Fast.Positive v' < u' * Nat0.Fast.Positive v)%nat0_fast.
Proof.
  intros u v u' v'.
  let proof c :=
    Rational.make.order.strict.characterisation
      (Nat0.Fast.convert.into.nat0 &u) (Nat.Fast.convert.into.nat &v)
      (Nat0.Fast.convert.into.nat0 &u') (Nat.Fast.convert.into.nat &v').
  leibniz (fraction.embedding &u &v'), (fraction.embedding &u' &v) in &c.
  let proof i :=
    Ordered.comparison.strict.specification (compare := Integer.compare)
      (Nat0.Fast.convert.into.nat0 (&u * Nat0.Fast.Positive &v')%nat0_fast)
      (Nat0.Fast.convert.into.nat0 (&u' * Nat0.Fast.Positive &v)%nat0_fast).
  let proof n :=
    Ordered.comparison.strict.specification (compare := Nat0.Fast.compare)
      (&u * Nat0.Fast.Positive &v')%nat0_fast (&u' * Nat0.Fast.Positive &v)%nat0_fast.
  leibniz
    (fraction.comparison
      (&u * Nat0.Fast.Positive &v')%nat0_fast (&u' * Nat0.Fast.Positive &v)%nat0_fast)
    in &i.
  divide et impera.
  - intro h.
    ipso (modus aequans &n, (modus aequans &i, (modus aequans &c, &h))).
  - intro h.
    ipso (modus aequans &c, (modus aequans &i, (modus aequans &n, &h))).
Qed.

End fraction. (* fraction *)

(* Two values at one exponent compare as the cross products of their
 * fractions, and a value moves to another exponent with its fraction scaled.
 *)
Module value. (* value *)

(* value.order *)
Local Lemma order
  : forall (u : Nat0.Fast) (v : Nat.Fast) (u' : Nat0.Fast) (v' : Nat.Fast) (g : Bin.Signed),
      (exact 0%bit u v g < exact 0%bit u' v' g)%q
      <-> (u * Nat0.Fast.Positive v' < u' * Nat0.Fast.Positive v)%nat0_fast.
Proof.
  intros u v u' v' g.
  let proof f
    : (exact 0%bit &u &v &g < exact 0%bit &u' &v' &g)%q
      <-> ((Nat0.Fast.Positive (scale &g) * &u)
            * (Nat0.Fast.Positive (scale (Bin.Signed.negate &g)) * Nat0.Fast.Positive &v')
          < (Nat0.Fast.Positive (scale &g) * &u')
            * (Nat0.Fast.Positive (scale (Bin.Signed.negate &g)) * Nat0.Fast.Positive &v))%nat0_fast
    := fraction.order
      (Nat0.Fast.Positive (scale &g) * &u)%nat0_fast (scale (Bin.Signed.negate &g) * &v)%nat_fast
      (Nat0.Fast.Positive (scale &g) * &u')%nat0_fast (scale (Bin.Signed.negate &g) * &v')%nat_fast.
  leibniz
    (multiplication.interchange
      (Nat0.Fast.Positive (scale &g)) &u
      (Nat0.Fast.Positive (scale (Bin.Signed.negate &g))) (Nat0.Fast.Positive &v')),
    (multiplication.interchange
      (Nat0.Fast.Positive (scale &g)) &u'
      (Nat0.Fast.Positive (scale (Bin.Signed.negate &g))) (Nat0.Fast.Positive &v))
    in &f.
  let proof k
    : (0
      < Nat0.Fast.Positive (scale &g) * Nat0.Fast.Positive (scale (Bin.Signed.negate &g)))%nat0_fast
    := positive.order (scale &g * scale (Bin.Signed.negate &g))%nat_fast.
  divide et impera.
  - intro h.
    ipso (multiplication.left.order.strict.cancellation _ _ _ (modus aequans &f, &h)).
  - intro h.
    ipso (modus aequans &f, (Nat0.Fast.multiplication.left.order.strict.monotonicity _ _ _ &k &h)).
Qed.

(* value.equality *)
Local Lemma equality
  : forall (u : Nat0.Fast) (v : Nat.Fast) (u' : Nat0.Fast) (v' : Nat.Fast) (g : Bin.Signed),
      exact 0%bit u v g = exact 0%bit u' v' g
      <-> (u * Nat0.Fast.Positive v' = u' * Nat0.Fast.Positive v)%nat0_fast.
Proof.
  intros u v u' v' g.
  let proof f
    : exact 0%bit &u &v &g = exact 0%bit &u' &v' &g
      <-> ((Nat0.Fast.Positive (scale &g) * &u)
            * (Nat0.Fast.Positive (scale (Bin.Signed.negate &g)) * Nat0.Fast.Positive &v')
          = (Nat0.Fast.Positive (scale &g) * &u')
            * (Nat0.Fast.Positive (scale (Bin.Signed.negate &g)) * Nat0.Fast.Positive &v))%nat0_fast
    := fraction.equality
      (Nat0.Fast.Positive (scale &g) * &u)%nat0_fast (scale (Bin.Signed.negate &g) * &v)%nat_fast
      (Nat0.Fast.Positive (scale &g) * &u')%nat0_fast (scale (Bin.Signed.negate &g) * &v')%nat_fast.
  leibniz
    (multiplication.interchange
      (Nat0.Fast.Positive (scale &g)) &u
      (Nat0.Fast.Positive (scale (Bin.Signed.negate &g))) (Nat0.Fast.Positive &v')),
    (multiplication.interchange
      (Nat0.Fast.Positive (scale &g)) &u'
      (Nat0.Fast.Positive (scale (Bin.Signed.negate &g))) (Nat0.Fast.Positive &v))
    in &f.
  let proof k
    : (0
      < Nat0.Fast.Positive (scale &g) * Nat0.Fast.Positive (scale (Bin.Signed.negate &g)))%nat0_fast
    := positive.order (scale &g * scale (Bin.Signed.negate &g))%nat_fast.
  divide et impera.
  - intro h.
    ipso (multiplication.left.cancellation _ _ _ &k (modus aequans &f, &h)).
  - intro h.
    lemma facto
      : ((Nat0.Fast.Positive (scale &g) * Nat0.Fast.Positive (scale (Bin.Signed.negate &g)))
          * (&u * Nat0.Fast.Positive &v')
        = (Nat0.Fast.Positive (scale &g) * Nat0.Fast.Positive (scale (Bin.Signed.negate &g)))
          * (&u' * Nat0.Fast.Positive &v))%nat0_fast.
    {
      leibniz &h in |- *.
      quod idem est.
    }
    ipso (modus aequans &f, &facto).
Qed.

(* [a / d * 2^(t + g)] is [(a * 2^t) / d * 2^g], the power of two [2^t] in
 * the numerator or the denominator by the sign of [t].
 *)
(* value.scaling *)
Local Lemma scaling
  : forall (n : Nat0.Fast) (d : Nat.Fast) (t : Bin.Signed) (g : Bin.Signed),
      exact 0%bit n d (t + g)%b_signed
      = exact 0%bit
          (Nat0.Fast.Positive (scale t) * n)%nat0_fast (scale (Bin.Signed.negate t) * d)%nat_fast g.
Proof.
  intros n d t g.
  let proof f
    : exact 0%bit &n &d (&t + &g)%b_signed
      = exact 0%bit
          (Nat0.Fast.Positive (scale &t) * &n)%nat0_fast
          (scale (Bin.Signed.negate &t) * &d)%nat_fast &g
      <-> ((Nat0.Fast.Positive (scale (&t + &g)%b_signed) * &n)
            * (Nat0.Fast.Positive (scale (Bin.Signed.negate &g))
              * (Nat0.Fast.Positive (scale (Bin.Signed.negate &t)) * Nat0.Fast.Positive &d))
          = (Nat0.Fast.Positive (scale &g) * (Nat0.Fast.Positive (scale &t) * &n))
            * (Nat0.Fast.Positive (scale (Bin.Signed.negate (&t + &g)%b_signed))
              * Nat0.Fast.Positive &d))%nat0_fast
    := fraction.equality
      (Nat0.Fast.Positive (scale (&t + &g)%b_signed) * &n)%nat0_fast
      (scale (Bin.Signed.negate (&t + &g)%b_signed) * &d)%nat_fast
      (Nat0.Fast.Positive (scale &g) * (Nat0.Fast.Positive (scale &t) * &n))%nat0_fast
      (scale (Bin.Signed.negate &g) * (scale (Bin.Signed.negate &t) * &d))%nat_fast.
  lemma balance
    : (Nat0.Fast.Positive (scale (&t + &g)%b_signed)
        * (Nat0.Fast.Positive (scale (Bin.Signed.negate &g))
          * Nat0.Fast.Positive (scale (Bin.Signed.negate &t)))
      = (Nat0.Fast.Positive (scale &g) * Nat0.Fast.Positive (scale &t))
        * Nat0.Fast.Positive (scale (Bin.Signed.negate (&t + &g)%b_signed)))%nat0_fast.
  {
    let proof a
      : Nat0.Fast.Positive
          (scale (&t + &g)%b_signed
            * (scale (Bin.Signed.negate &t) * scale (Bin.Signed.negate &g)))%nat_fast
        = Nat0.Fast.Positive
            (scale (Bin.Signed.negate (&t + &g)%b_signed) * (scale &t * scale &g))%nat_fast
      := congru Nat0.Fast.Positive, (scaling.addition &t &g).
    let proof b
      : (Nat0.Fast.Positive (scale (&t + &g)%b_signed)
          * (Nat0.Fast.Positive (scale (Bin.Signed.negate &t))
            * Nat0.Fast.Positive (scale (Bin.Signed.negate &g)))
        = Nat0.Fast.Positive (scale (Bin.Signed.negate (&t + &g)%b_signed))
          * (Nat0.Fast.Positive (scale &t) * Nat0.Fast.Positive (scale &g)))%nat0_fast
      := &a.
    leibniz
      (Nat0.Fast.multiplication.commutativity
        (Nat0.Fast.Positive (scale (Bin.Signed.negate &t)))
        (Nat0.Fast.Positive (scale (Bin.Signed.negate &g))))
      in &b.
    leibniz
      &b,
      (Nat0.Fast.multiplication.commutativity
        (Nat0.Fast.Positive (scale &g) * Nat0.Fast.Positive (scale &t))%nat0_fast
        (Nat0.Fast.Positive (scale (Bin.Signed.negate (&t + &g)%b_signed)))),
      (Nat0.Fast.multiplication.commutativity
        (Nat0.Fast.Positive (scale &g)) (Nat0.Fast.Positive (scale &t)))
      in |- *.
    quod idem est.
  }
  lemma facto
    : ((Nat0.Fast.Positive (scale (&t + &g)%b_signed) * &n)
        * (Nat0.Fast.Positive (scale (Bin.Signed.negate &g))
          * (Nat0.Fast.Positive (scale (Bin.Signed.negate &t)) * Nat0.Fast.Positive &d))
      = (Nat0.Fast.Positive (scale &g) * (Nat0.Fast.Positive (scale &t) * &n))
        * (Nat0.Fast.Positive (scale (Bin.Signed.negate (&t + &g)%b_signed))
          * Nat0.Fast.Positive &d))%nat0_fast.
  {
    leibniz
      <- (Nat0.Fast.multiplication.associativity
        (Nat0.Fast.Positive (scale (Bin.Signed.negate &g)))
        (Nat0.Fast.Positive (scale (Bin.Signed.negate &t)))
        (Nat0.Fast.Positive &d)),
      (multiplication.interchange
        (Nat0.Fast.Positive (scale (&t + &g)%b_signed)) &n
        (Nat0.Fast.Positive (scale (Bin.Signed.negate &g))
          * Nat0.Fast.Positive (scale (Bin.Signed.negate &t)))%nat0_fast
        (Nat0.Fast.Positive &d)),
      <- (Nat0.Fast.multiplication.associativity
        (Nat0.Fast.Positive (scale &g)) (Nat0.Fast.Positive (scale &t)) &n),
      (multiplication.interchange
        (Nat0.Fast.Positive (scale &g) * Nat0.Fast.Positive (scale &t))%nat0_fast &n
        (Nat0.Fast.Positive (scale (Bin.Signed.negate (&t + &g)%b_signed)))
        (Nat0.Fast.Positive &d)),
      &balance
      in |- *.
    quod idem est.
  }
  ipso (modus aequans &f, &facto).
Qed.

(* value.zero *)
Local Lemma zero
  : forall (s : Bit) (d : Nat.Fast) (e : Bin.Signed), exact s 0%nat0_fast d e = Rational.Zero.
Proof.
  intros s d e.
  match &s with | | end.
  - ipso (Rational.make.annihilation _).
  - lemma facto
      : Rational.negate
          (Rational.make
            Integer.Zero (Nat.Fast.convert.into.nat (scale (Bin.Signed.negate &e) * &d)%nat_fast))
        = Rational.Zero.
    {
      leibniz
        (Rational.make.annihilation
          (Nat.Fast.convert.into.nat (scale (Bin.Signed.negate &e) * &d)%nat_fast))
        in |- *.
      ipso (Rational.make.annihilation Nat.One).
    }
    ipso &facto.
Qed.

(* value.positivity *)
Local Lemma positivity
  : forall (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed), (Rational.Zero < exact 0%bit a d e)%q.
Proof.
  intros a d e.
  let proof f
    := fraction.order
      0%nat0_fast Nat.Fast.Unity
      (Nat0.Fast.Positive (scale &e) * a)%nat0_fast (scale (Bin.Signed.negate &e) * &d)%nat_fast.
  let proof p
    : (0%nat0_fast * Nat0.Fast.Positive (scale (Bin.Signed.negate &e) * &d)%nat_fast
      < (Nat0.Fast.Positive (scale &e) * a) * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast
    := positive.order ((scale &e * &a) * Nat.Fast.Unity)%nat_fast.
  let proof g
    : (Rational.make Integer.Zero Nat.One < exact 0%bit a &d &e)%q
    := modus aequans &f, &p.
  leibniz (Rational.make.annihilation Nat.One) in &g.
  ipso &g.
Qed.

(* value.negativity *)
Local Lemma negativity
  : forall (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed), (exact 1%bit a d e < Rational.Zero)%q.
Proof.
  intros a d e.
  let proof g
    := Rational.addition.order.strict.monotonicity
      (Rational.negate (exact 0%bit a &d &e)) Rational.Zero (exact 0%bit a &d &e)
      (value.positivity &a &d &e).
  leibniz
    (Rational.addition.right.identity (Rational.negate (exact 0%bit a &d &e))),
    (Rational.addition.left.inverse (exact 0%bit a &d &e))
    in &g.
  ipso &g.
Qed.

(* Equal values of positive fractions have one sign and one magnitude. *)
(* value.sign *)
Local Lemma sign
  : forall (s1 : Bit) (a1 : Nat.Fast) (d1 : Nat.Fast) (e1 : Bin.Signed)
      (s2 : Bit) (a2 : Nat.Fast) (d2 : Nat.Fast) (e2 : Bin.Signed),
      exact s1 a1 d1 e1 = exact s2 a2 d2 e2
      -> s1 = s2 /\ exact 0%bit a1 d1 e1 = exact 0%bit a2 d2 e2.
Proof.
  intros s1 a1 d1 e1 s2 a2 d2 e2 h.
  match &s1 with | | end; match &s2 with | | end.
  - ipso (conjoin (refl _), &h).
  - let proof p := value.positivity &a1 &d1 &e1.
    leibniz &h in &p.
    ex
      (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
        (Rational.order.strict.transitivity _ _ _ &p (value.negativity &a2 &d2 &e2)))
      quodlibet.
  - let proof p := value.negativity &a1 &d1 &e1.
    leibniz &h in &p.
    ex
      (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
        (Rational.order.strict.transitivity _ _ _ (value.positivity &a2 &d2 &e2) &p))
      quodlibet.
  - divide et impera.
    + quod idem est.
    + let proof n
        : Rational.negate (exact 0%bit a1 &d1 &e1) = Rational.negate (exact 0%bit a2 &d2 &e2)
        := &h.
      lemma facto
        : Rational.add (exact 0%bit a1 &d1 &e1) (Rational.negate (exact 0%bit a1 &d1 &e1))
          = Rational.add (exact 0%bit a2 &d2 &e2) (Rational.negate (exact 0%bit a1 &d1 &e1)).
      {
        leibniz
          (Rational.addition.right.inverse (exact 0%bit a1 &d1 &e1)),
          &n,
          (Rational.addition.right.inverse (exact 0%bit a2 &d2 &e2))
          in |- *.
        quod idem est.
      }
      ipso (Rational.addition.right.cancellation _ _ _ &facto).
Qed.

(* value.monotonicity *)
Local Lemma monotonicity
  : forall (u : Bin.Signed) (v : Bin.Signed),
      (u <= v)%b_signed
      -> (exact 0%bit 1%nat0_fast Nat.Fast.Unity u <= exact 0%bit 1%nat0_fast Nat.Fast.Unity v)%q.
Proof.
  intros u v h.
  let proof s := value.scaling 1%nat0_fast Nat.Fast.Unity (v - u)%b_signed &u.
  leibniz (Bin.Signed.addition.inversion.subtraction &v &u) in &s.
  leibniz &s in |- *.
  simpl Bin.Signed.LessThanOrEqualTo, Closure.Reflexive.T in &h.
  simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
  match &h with | same | less end.
  - leibniz
      &same, (Bin.Signed.subtraction.specification &v &v), (Bin.Signed.addition.right.inverse &v)
      in |- *.
    ipso (disjoin (refl _), _).
  - let proof p := modus aequans (Bin.Signed.order.subtraction.positivity &u &v), &less.
    match ((&v - &u)%b_signed) with | r | | r end.
    + ex
        (Bin.Signed.order.strict.irreflexivity _
          (Bin.Signed.order.strict.transitivity &p (Bin.Signed.order.sign.negativity &r)))
        quodlibet.
    + ex (Bin.Signed.order.strict.irreflexivity _ &p) quodlibet.
    + let proof one
        : (Nat0.Fast.Positive Nat.Fast.Unity <= Nat0.Fast.Positive (10 ^ &r)%nat_fast)%nat0_fast
        := Nat0.Fast.order.succession _ _ (positive.order (10 ^ &r)%nat_fast).
      simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &one.
      match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive (10 ^ &r)%nat_fast))
        with | _ unit end.
      match &one with | equal | below end.
      * lemma facto
          : (1%nat0_fast * Nat0.Fast.Positive (Nat.Fast.Unity * Nat.Fast.Unity)%nat_fast
            = (Nat0.Fast.Positive (10 ^ &r)%nat_fast * 1%nat0_fast)
              * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
        {
          leibniz &unit, &unit in |- *.
          ipso &equal.
        }
        ipso
          (disjoin
            (modus aequans
              (value.equality
                1%nat0_fast Nat.Fast.Unity
                (Nat0.Fast.Positive (10 ^ &r)%nat_fast * 1%nat0_fast)%nat0_fast
                (Nat.Fast.Unity * Nat.Fast.Unity)%nat_fast &u),
              &facto),
            _).
      * lemma facto
          : (1%nat0_fast * Nat0.Fast.Positive (Nat.Fast.Unity * Nat.Fast.Unity)%nat_fast
            < (Nat0.Fast.Positive (10 ^ &r)%nat_fast * 1%nat0_fast)
              * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
        {
          leibniz &unit, &unit in |- *.
          ipso &below.
        }
        ipso
          (disjoin
            _,
            (modus aequans
              (value.order
                1%nat0_fast Nat.Fast.Unity
                (Nat0.Fast.Positive (10 ^ &r)%nat_fast * 1%nat0_fast)%nat0_fast
                (Nat.Fast.Unity * Nat.Fast.Unity)%nat_fast &u),
              &facto)).
Qed.

End value. (* value *)

Module leading. (* leading *)

(* The exponent [E] of the leading bit of [a / d * 2^e], computed from the
 * lengths and one comparison, has [2^E <= a / d * 2^e < 2^(E + 1)].
 *)
(* leading.bounds *)
Local Lemma bounds
  : forall (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed) (E : Bin.Signed),
      E
      = match
          Nat0.Fast.less_than (10 ^ length d * a)%nat_fast (10 ^ length a * d)%nat_fast
        with
        | true  => (length a - length d + e - 1)%b_signed
        | false => (length a - length d + e)%b_signed
        end
      -> (exact 0%bit 1%nat0_fast Nat.Fast.Unity E <= exact 0%bit a d e)%q
        /\ (exact 0%bit a d e < exact 0%bit 1%nat0_fast Nat.Fast.Unity (E + 1)%b_signed)%q.
Proof.
  intros a d e E h.
  lemma moved
    : exact 0%bit a &d &e
      = exact 0%bit
          (Nat0.Fast.Positive (scale (length d - length a)%b_signed) * a)%nat0_fast
          (scale (length a - length d)%b_signed * &d)%nat_fast
          (length a - length d + e)%b_signed.
  {
    let proof s
      := value.scaling a &d (length d - length a)%b_signed (length a - length d + e)%b_signed.
    leibniz (subtraction.anticommutativity (length d) (length a)) in &s.
    lemma sum : (length d - length a + (length a - length d + e))%b_signed = &e.
    {
      leibniz <- (subtraction.anticommutativity (length d) (length a)) in |- *.
      ipso (addition.absorption (length d - length a)%b_signed &e).
    }
    leibniz &sum in &s.
    ipso &s.
  }
  leibniz &moved in |- *.
  match (length.bounds &a) with | a_below a_above end.
  match (length.bounds &d) with | d_below d_above end.
  let proof identity
    : (Nat0.Fast.Positive (scale (length a - length d)%b_signed)
        * Nat0.Fast.Positive (10 ^ length &d)%nat_fast
      = Nat0.Fast.Positive (scale (length d - length a)%b_signed)
        * Nat0.Fast.Positive (10 ^ length &a)%nat_fast)%nat0_fast
    := congru Nat0.Fast.Positive, (scaling.difference (length &a) (length &d)).
  match
    (exponent.estimation
      &a &d (10 ^ length &a)%nat_fast (10 ^ length &d)%nat_fast
      (scale (length a - length d)%b_signed) (scale (length d - length a)%b_signed)
      &identity &a_below &a_above &d_below &d_above)
    with | short long end.
  match
    (Nat0.Fast.multiplication.identity
      (Nat0.Fast.Positive (scale (length d - length a)%b_signed) * a)%nat0_fast)
    with | _ unit end.
  match
    (Nat0.Fast.less_than (10 ^ length &d * &a)%nat_fast (10 ^ length &a * &d)%nat_fast)
    with | | end |- c.
  - leibniz &h in |- *.
    let proof less
      := modus aequans
        (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
          (10 ^ length &d * &a)%nat_fast (10 ^ length &a * &d)%nat_fast),
        &c.
    match (&short &less) with | lower upper end.
    divide et impera.
    + lemma down
        : exact 0%bit 1%nat0_fast Nat.Fast.Unity (length a - length d + e - 1)%b_signed
          = exact 0%bit 1%nat0_fast 10%nat_fast (length a - length d + e)%b_signed.
      {
        lemma turned
          : (length a - length d + e - 1)%b_signed
            = (Bin.Signed.negate 1 + (length a - length d + e))%b_signed.
        {
          simpl Bin.Signed.sub at 3 in |- *.
          ipso (Bin.Signed.addition.commutativity _ _).
        }
        leibniz &turned in |- *.
        ipso
          (value.scaling
            1%nat0_fast Nat.Fast.Unity (Bin.Signed.negate 1%b_signed)
            (length a - length d + e)%b_signed).
      }
      leibniz &down in |- *.
      simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &lower.
      simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
      match &lower with | same | below end.
      * lemma facto
          : (1%nat0_fast * Nat0.Fast.Positive (scale (length a - length d)%b_signed * &d)%nat_fast
            = (Nat0.Fast.Positive (scale (length d - length a)%b_signed) * a)
              * Nat0.Fast.Positive 10%nat_fast)%nat0_fast.
        {
          leibniz
            (Nat0.Fast.multiplication.commutativity
              (Nat0.Fast.Positive (scale (length d - length a)%b_signed) * a)%nat0_fast
              (Nat0.Fast.Positive 10%nat_fast))
            in |- *.
          ipso &same.
        }
        ipso
          (disjoin
            (modus aequans
              (value.equality
                1%nat0_fast 10%nat_fast
                (Nat0.Fast.Positive (scale (length d - length a)%b_signed) * a)%nat0_fast
                (scale (length a - length d)%b_signed * &d)%nat_fast
                (length a - length d + e)%b_signed),
              &facto),
            _).
      * lemma facto
          : (1%nat0_fast * Nat0.Fast.Positive (scale (length a - length d)%b_signed * &d)%nat_fast
            < (Nat0.Fast.Positive (scale (length d - length a)%b_signed) * a)
              * Nat0.Fast.Positive 10%nat_fast)%nat0_fast.
        {
          leibniz
            (Nat0.Fast.multiplication.commutativity
              (Nat0.Fast.Positive (scale (length d - length a)%b_signed) * a)%nat0_fast
              (Nat0.Fast.Positive 10%nat_fast))
            in |- *.
          ipso &below.
        }
        ipso
          (disjoin
            _,
            (modus aequans
              (value.order
                1%nat0_fast 10%nat_fast
                (Nat0.Fast.Positive (scale (length d - length a)%b_signed) * a)%nat0_fast
                (scale (length a - length d)%b_signed * &d)%nat_fast
                (length a - length d + e)%b_signed),
              &facto)).
    + leibniz
        (Bin.Signed.addition.inversion.subtraction (length a - length d + e)%b_signed 1%b_signed)
        in |- *.
      lemma facto
        : ((Nat0.Fast.Positive (scale (length d - length a)%b_signed) * a)
            * Nat0.Fast.Positive Nat.Fast.Unity
          < 1%nat0_fast
            * Nat0.Fast.Positive (scale (length a - length d)%b_signed * &d)%nat_fast)%nat0_fast.
      {
        leibniz &unit in |- *.
        ipso &upper.
      }
      ipso
        (modus aequans
          (value.order
            (Nat0.Fast.Positive (scale (length d - length a)%b_signed) * a)%nat0_fast
            (scale (length a - length d)%b_signed * &d)%nat_fast
            1%nat0_fast Nat.Fast.Unity
            (length a - length d + e)%b_signed),
          &facto).
  - leibniz &h in |- *.
    let proof more
      := modus aequans
        (Ordered.order.strict.refutation (compare := Nat0.Fast.compare)
          (10 ^ length &d * &a)%nat_fast (10 ^ length &a * &d)%nat_fast),
        &c.
    match (&long &more) with | lower upper end.
    divide et impera.
    + simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &lower.
      simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
      match &lower with | same | below end.
      * lemma facto
          : (1%nat0_fast * Nat0.Fast.Positive (scale (length a - length d)%b_signed * &d)%nat_fast
            = (Nat0.Fast.Positive (scale (length d - length a)%b_signed) * a)
              * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
        {
          leibniz &unit in |- *.
          ipso &same.
        }
        ipso
          (disjoin
            (modus aequans
              (value.equality
                1%nat0_fast Nat.Fast.Unity
                (Nat0.Fast.Positive (scale (length d - length a)%b_signed) * a)%nat0_fast
                (scale (length a - length d)%b_signed * &d)%nat_fast
                (length a - length d + e)%b_signed),
              &facto),
            _).
      * lemma facto
          : (1%nat0_fast * Nat0.Fast.Positive (scale (length a - length d)%b_signed * &d)%nat_fast
            < (Nat0.Fast.Positive (scale (length d - length a)%b_signed) * a)
              * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
        {
          leibniz &unit in |- *.
          ipso &below.
        }
        ipso
          (disjoin
            _,
            (modus aequans
              (value.order
                1%nat0_fast Nat.Fast.Unity
                (Nat0.Fast.Positive (scale (length d - length a)%b_signed) * a)%nat0_fast
                (scale (length a - length d)%b_signed * &d)%nat_fast
                (length a - length d + e)%b_signed),
              &facto)).
    + lemma up
        : exact 0%bit 1%nat0_fast Nat.Fast.Unity (length a - length d + e + 1)%b_signed
          = exact 0%bit 10%nat0_fast Nat.Fast.Unity (length a - length d + e)%b_signed.
      {
        leibniz
          (Bin.Signed.addition.commutativity (length a - length d + e)%b_signed 1%b_signed)
          in |- *.
        ipso
          (value.scaling
            1%nat0_fast Nat.Fast.Unity 1%b_signed (length a - length d + e)%b_signed).
      }
      leibniz &up in |- *.
      lemma facto
        : ((Nat0.Fast.Positive (scale (length d - length a)%b_signed) * a)
            * Nat0.Fast.Positive Nat.Fast.Unity
          < 10%nat0_fast
            * Nat0.Fast.Positive (scale (length a - length d)%b_signed * &d)%nat_fast)%nat0_fast.
      {
        leibniz &unit in |- *.
        ipso &upper.
      }
      ipso
        (modus aequans
          (value.order
            (Nat0.Fast.Positive (scale (length d - length a)%b_signed) * a)%nat0_fast
            (scale (length a - length d)%b_signed * &d)%nat_fast
            10%nat0_fast Nat.Fast.Unity
            (length a - length d + e)%b_signed),
          &facto).
Qed.

(* One value has one exponent of its leading bit. *)
(* leading.uniqueness *)
Local Lemma uniqueness
  : forall (E : Bin.Signed) (E' : Bin.Signed) (M : Rational),
      (exact 0%bit 1%nat0_fast Nat.Fast.Unity E <= M)%q
      -> (M < exact 0%bit 1%nat0_fast Nat.Fast.Unity (E + 1)%b_signed)%q
      -> (exact 0%bit 1%nat0_fast Nat.Fast.Unity E' <= M)%q
      -> (M < exact 0%bit 1%nat0_fast Nat.Fast.Unity (E' + 1)%b_signed)%q
      -> E = E'.
Proof.
  intros E E' M l u l' u'.
  lemma apart
    : forall (A : Bin.Signed) (B : Bin.Signed),
        (A < B)%b_signed
        -> (M < exact 0%bit 1%nat0_fast Nat.Fast.Unity (A + 1)%b_signed)%q
        -> (exact 0%bit 1%nat0_fast Nat.Fast.Unity B <= M)%q
        -> Falsum.
  {
    intros A B h ua lb.
    let proof step := modus aequans (Bin.Signed.order.increment.specification &A &B), &h.
    let proof rise := value.monotonicity _ _ &step.
    let proof m := Closure.Reflexive.right.absorption &ua &rise.
    ipso
      (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
        (Closure.Reflexive.left.absorption &lb &m)).
  }
  match (Ordered.order.strict.trichotomy (compare := Bin.Signed.compare) &E &E') with | less |
    rest end.
  - ex (&apart _ _ &less &u &l') quodlibet.
  - match &rest with | same | greater end.
    + ipso &same.
    + ex (&apart _ _ &greater &u' &l) quodlibet.
Qed.

End leading. (* leading *)

(* The absolute value of a rational number. *)
(* abs *)
(* [Rational -> Rational] *)
Local Definition abs := fun (z : Rational) .
  match Rational.compare z Rational.Zero with
  | Comparison.Less    => Rational.negate z
  | Comparison.Equal   => z
  | Comparison.Greater => z
  end.

(* Laws of the difference of two rational numbers. *)
Module difference. (* difference *)

(* difference.anticommutativity *)
Local Lemma anticommutativity
  : forall (a : Rational) (b : Rational), Rational.negate (b - a)%q = (a - b)%q.
Proof.
  intros a b.
  leibniz
    (Rational.subtraction.specification &b &a),
    (Rational.subtraction.specification &a &b),
    (Group.Abelian.inversion.homomorphism (op := Rational.add) &b (Rational.negate &a)),
    (Group.inversion.involution (op := Rational.add) &a),
    (Rational.addition.commutativity (Rational.negate &b) &a)
    in |- *.
  quod idem est.
Qed.

(* difference.cancellation *)
Local Lemma cancellation : forall (r : Rational) (c : Rational), ((r + c) - r)%q = c.
Proof.
  intros r c.
  leibniz
    (Rational.subtraction.specification (&r + &c)%q &r),
    (Rational.addition.commutativity &r &c),
    (Rational.addition.associativity &c &r (Rational.negate &r)),
    (Rational.addition.right.inverse &r),
    (Rational.addition.right.identity &c)
    in |- *.
  quod idem est.
Qed.

(* difference.positivity *)
Local Lemma positivity
  : forall (a : Rational) (b : Rational), (a < b)%q -> (Rational.Zero < b - a)%q.
Proof.
  intros a b h.
  let proof g := Rational.addition.order.strict.monotonicity (Rational.negate &a) &a &b &h.
  leibniz
    (Rational.addition.left.inverse &a),
    (Rational.addition.commutativity (Rational.negate &a) &b),
    <- (Rational.subtraction.specification &b &a)
    in &g.
  ipso &g.
Qed.

(* difference.reversal *)
Local Lemma reversal
  : forall (x : Rational) (y : Rational), (x < y)%q -> (Rational.negate y < Rational.negate x)%q.
Proof.
  intros x y h.
  let proof g
    := Rational.addition.order.strict.monotonicity
      (Rational.negate &x + Rational.negate &y)%q &x &y &h.
  leibniz
    (Rational.addition.commutativity (Rational.negate &x) (Rational.negate &y)),
    (Rational.addition.associativity (Rational.negate &y) (Rational.negate &x) &x),
    (Rational.addition.left.inverse &x),
    (Rational.addition.right.identity (Rational.negate &y)),
    (Rational.addition.commutativity (Rational.negate &y) (Rational.negate &x)),
    (Rational.addition.associativity (Rational.negate &x) (Rational.negate &y) &y),
    (Rational.addition.left.inverse &y),
    (Rational.addition.right.identity (Rational.negate &x))
    in &g.
  ipso &g.
Qed.

(* difference.monotonicity *)
Local Lemma monotonicity
  : forall (x : Rational) (y : Rational) (z : Rational), (x < y)%q -> (x - z < y - z)%q.
Proof.
  intros x y z h.
  let proof g := Rational.addition.order.strict.monotonicity (Rational.negate &z) &x &y &h.
  leibniz
    (Rational.addition.commutativity (Rational.negate &z) &x),
    (Rational.addition.commutativity (Rational.negate &z) &y),
    <- (Rational.subtraction.specification &x &z),
    <- (Rational.subtraction.specification &y &z)
    in &g.
  ipso &g.
Qed.

(* difference.antitonicity *)
Local Lemma antitonicity
  : forall (x : Rational) (y : Rational) (z : Rational), (x < y)%q -> (z - y < z - x)%q.
Proof.
  intros x y z h.
  let proof g
    := Rational.addition.order.strict.monotonicity &z _ _ (difference.reversal &x &y &h).
  leibniz
    <- (Rational.subtraction.specification &z &y),
    <- (Rational.subtraction.specification &z &x)
    in &g.
  ipso &g.
Qed.

(* difference.negation *)
Local Lemma negation
  : forall (a : Rational) (b : Rational),
      (Rational.negate a - Rational.negate b)%q = Rational.negate (a - b)%q.
Proof.
  intros a b.
  leibniz
    (Rational.subtraction.specification (Rational.negate &a) (Rational.negate &b)),
    (Rational.subtraction.specification &a &b),
    (Group.Abelian.inversion.homomorphism (op := Rational.add) &a (Rational.negate &b))
    in |- *.
  quod idem est.
Qed.

(* difference.addition *)
Local Lemma addition
  : forall (a : Rational) (b : Rational), (a - Rational.negate b)%q = (a + b)%q.
Proof.
  intros a b.
  leibniz
    (Rational.subtraction.specification &a (Rational.negate &b)),
    (Group.inversion.involution (op := Rational.add) &b)
    in |- *.
  quod idem est.
Qed.

(* difference.opposition *)
Local Lemma opposition
  : forall (a : Rational) (b : Rational),
      (Rational.negate a - b)%q = Rational.negate (a + b)%q.
Proof.
  intros a b.
  leibniz
    (Rational.subtraction.specification (Rational.negate &a) &b),
    (Group.Abelian.inversion.homomorphism (op := Rational.add) &a &b)
    in |- *.
  quod idem est.
Qed.

End difference. (* difference *)

(* Laws of [abs]. *)
Module magnitude. (* magnitude *)

(* magnitude.identity *)
Local Lemma identity
  : forall (c : Rational), (Rational.Zero <= c)%q -> abs c = c.
Proof.
  intros c h.
  simpl abs in |- *.
  match (Rational.compare &c Rational.Zero) with | | | end |- k.
  - let proof l
      := modus aequans
        (Ordered.comparison.strict.specification (compare := Rational.compare) _ _), &k.
    ex
      (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
        (Closure.Reflexive.left.absorption &h &l))
      quodlibet.
  - quod idem est.
  - quod idem est.
Qed.

(* magnitude.negation *)
Local Lemma negation : forall (w : Rational), abs (Rational.negate w) = abs w.
Proof.
  intro w.
  let proof zero := Group.inversion.identity (op := Rational.add) (inv := Rational.negate).
  match (Ordered.order.strict.trichotomy (compare := Rational.compare) &w Rational.Zero)
    with | below | rest end.
  - let proof up := difference.reversal _ _ &below.
    leibniz &zero in &up.
    leibniz (magnitude.identity _ (Closure.Reflexive.inclusion _ _ &up)) in |- *.
    simpl abs in |- *.
    leibniz
      (modus aequans
        (Ordered.comparison.strict.specification (compare := Rational.compare) _ _), &below)
      in |- *.
    ipso (refl _).
  - match &rest with | same | above end.
    + leibniz &same, &zero in |- *.
      quod idem est.
    + let proof down := difference.reversal _ _ &above.
      leibniz &zero in &down.
      leibniz (magnitude.identity _ (Closure.Reflexive.inclusion _ _ &above)) in |- *.
      simpl abs in |- *.
      leibniz
        (modus aequans
          (Ordered.comparison.strict.specification (compare := Rational.compare) _ _), &down)
        in |- *.
      ipso (Group.inversion.involution (op := Rational.add) &w).
Qed.

(* magnitude.nonnegativity *)
Local Lemma nonnegativity : forall (w : Rational), (Rational.Zero <= abs w)%q.
Proof.
  intro w.
  let proof zero := Group.inversion.identity (op := Rational.add) (inv := Rational.negate).
  match (Ordered.order.strict.trichotomy (compare := Rational.compare) &w Rational.Zero)
    with | below | rest end.
  - let proof up := difference.reversal _ _ &below.
    leibniz &zero in &up.
    leibniz
      <- (magnitude.negation &w), (magnitude.identity _ (Closure.Reflexive.inclusion _ _ &up))
      in |- *.
    ipso (Closure.Reflexive.inclusion _ _ &up).
  - match &rest with | same | above end.
    + leibniz &same in |- *.
      leibniz (magnitude.identity _ (Closure.Reflexive.reflexivity Rational.Zero)) in |- *.
      ipso (Closure.Reflexive.reflexivity _).
    + leibniz (magnitude.identity _ (Closure.Reflexive.inclusion _ _ &above)) in |- *.
      ipso (Closure.Reflexive.inclusion _ _ &above).
Qed.

End magnitude. (* magnitude *)

(* Sums and distances of values [exact s u v g] at one exponent [g] and one
 * denominator [v], read off their numerators.
 *)
Module distance. (* distance *)

(* distance.nonnegativity *)
Local Lemma nonnegativity
  : forall (u : Nat0.Fast) (v : Nat.Fast) (g : Bin.Signed), (Rational.Zero <= exact 0%bit u v g)%q.
Proof.
  intros u v g.
  match &u with | | p end.
  - leibniz (value.zero 0%bit &v &g) in |- *.
    ipso (Closure.Reflexive.reflexivity _).
  - ipso (Closure.Reflexive.inclusion _ _ (value.positivity &p &v &g)).
Qed.

(* distance.sum *)
Local Lemma sum
  : forall (u : Nat0.Fast) (u' : Nat0.Fast) (v : Nat.Fast) (g : Bin.Signed),
      (exact 0%bit u v g + exact 0%bit u' v g)%q = exact 0%bit (u + u')%nat0_fast v g.
Proof.
  intros u u' v g.
  lemma plus
    : forall (p : Nat0.Fast) (q : Nat0.Fast),
        (Nat0.Fast.convert.into.nat0 p + Nat0.Fast.convert.into.nat0 q)%z
        = Nat0.Fast.convert.into.nat0 (p + q)%nat0_fast.
  {
    intros p q.
    leibniz (Nat0.Fast.conversion.addition &p &q) in |- *.
    match &p with | | x end; match &q with | | y end; ipso (refl _).
  }
  let proof h
    := Rational.make.addition.homomorphism
      (Nat0.Fast.convert.into.nat0 (Nat0.Fast.Positive (scale &g) * &u)%nat0_fast)
      (Nat.Fast.convert.into.nat (scale (Bin.Signed.negate &g) * &v)%nat_fast)
      (Nat0.Fast.convert.into.nat0 (Nat0.Fast.Positive (scale &g) * &u')%nat0_fast)
      (Nat.Fast.convert.into.nat (scale (Bin.Signed.negate &g) * &v)%nat_fast).
  leibniz
    (fraction.embedding
      (Nat0.Fast.Positive (scale &g) * &u)%nat0_fast (scale (Bin.Signed.negate &g) * &v)%nat_fast),
    (fraction.embedding
      (Nat0.Fast.Positive (scale &g) * &u')%nat0_fast (scale (Bin.Signed.negate &g) * &v)%nat_fast),
    (&plus
      (Nat0.Fast.Positive (scale &g) * &u
        * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast)%nat0_fast
      (Nat0.Fast.Positive (scale &g) * &u'
        * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast)%nat0_fast),
    <- (Nat.Fast.conversion.multiplication
      (scale (Bin.Signed.negate &g) * &v)%nat_fast (scale (Bin.Signed.negate &g) * &v)%nat_fast)
    in &h.
  let proof h
    : (exact 0%bit &u &v &g + exact 0%bit &u' &v &g)%q
      = Rational.make
          (Nat0.Fast.convert.into.nat0
            (Nat0.Fast.Positive (scale &g) * &u
                * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast
              + Nat0.Fast.Positive (scale &g) * &u'
                * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast)%nat0_fast)
          (Nat.Fast.convert.into.nat
            (scale (Bin.Signed.negate &g) * &v * (scale (Bin.Signed.negate &g) * &v))%nat_fast)
    := &h.
  leibniz &h in |- *.
  lemma facto
    : ((Nat0.Fast.Positive (scale &g) * &u
          * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast
        + Nat0.Fast.Positive (scale &g) * &u'
          * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast)
        * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast
      = (Nat0.Fast.Positive (scale &g) * (&u + &u'))
        * (Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast
          * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast))%nat0_fast.
  {
    match
      (Nat0.Fast.multiplication.distributivity.over.addition
        (Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast)
        (Nat0.Fast.Positive (scale &g) * &u)%nat0_fast
        (Nat0.Fast.Positive (scale &g) * &u')%nat0_fast)
      with | _ right end.
    match
      (Nat0.Fast.multiplication.distributivity.over.addition
        (Nat0.Fast.Positive (scale &g)) &u &u')
      with | left _ end.
    leibniz
      <- &right, <- &left,
      (Nat0.Fast.multiplication.associativity
        (Nat0.Fast.Positive (scale &g) * (&u + &u'))%nat0_fast
        (Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast)
        (Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast))
      in |- *.
    quod idem est.
  }
  ipso
    (modus aequans
      (fraction.equality
        (Nat0.Fast.Positive (scale &g) * &u
            * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast
          + Nat0.Fast.Positive (scale &g) * &u'
            * Nat0.Fast.Positive (scale (Bin.Signed.negate &g) * &v)%nat_fast)%nat0_fast
        (scale (Bin.Signed.negate &g) * &v * (scale (Bin.Signed.negate &g) * &v))%nat_fast
        (Nat0.Fast.Positive (scale &g) * (&u + &u'))%nat0_fast
        (scale (Bin.Signed.negate &g) * &v)%nat_fast),
      &facto).
Qed.

(* distance.forward *)
Local Lemma forward
  : forall (s : Bit) (u : Nat0.Fast) (u' : Nat0.Fast) (c : Nat0.Fast) (v : Nat.Fast) (g :
    Bin.Signed),
      u = (u' + c)%nat0_fast -> abs (exact s u v g - exact s u' v g)%q = exact 0%bit c v g.
Proof.
  intros s u u' c v g h.
  leibniz &h in |- *.
  lemma base
    : (exact 0%bit (&u' + &c)%nat0_fast &v &g - exact 0%bit &u' &v &g)%q = exact 0%bit &c &v &g.
  {
    leibniz <- (distance.sum &u' &c &v &g) in |- *.
    ipso (difference.cancellation _ _).
  }
  match &s with | | end.
  - leibniz &base in |- *.
    ipso (magnitude.identity _ (distance.nonnegativity &c &v &g)).
  - lemma turned
      : (exact 1%bit (&u' + &c)%nat0_fast &v &g - exact 1%bit &u' &v &g)%q
        = Rational.negate
            (exact 0%bit (&u' + &c)%nat0_fast &v &g - exact 0%bit &u' &v &g)%q.
    {
      ipso
        (difference.negation
          (exact 0%bit (&u' + &c)%nat0_fast &v &g) (exact 0%bit &u' &v &g)).
    }
    leibniz
      &turned,
      (magnitude.negation
        (exact 0%bit (&u' + &c)%nat0_fast &v &g - exact 0%bit &u' &v &g)%q),
      &base
      in |- *.
    ipso (magnitude.identity _ (distance.nonnegativity &c &v &g)).
Qed.

(* distance.backward *)
Local Lemma backward
  : forall (s : Bit) (u : Nat0.Fast) (u' : Nat0.Fast) (c : Nat0.Fast) (v : Nat.Fast) (g :
    Bin.Signed),
      u = (u' + c)%nat0_fast -> abs (exact s u' v g - exact s u v g)%q = exact 0%bit c v g.
Proof.
  intros s u u' c v g h.
  leibniz
    <- (difference.anticommutativity (exact &s &u' &v &g) (exact &s &u &v &g)),
    (magnitude.negation (exact &s &u &v &g - exact &s &u' &v &g)%q)
    in |- *.
  ipso (distance.forward &s &u &u' &c &v &g &h).
Qed.

(* distance.opposite *)
Local Lemma opposite
  : forall (s : Bit) (u : Nat0.Fast) (u' : Nat0.Fast) (v : Nat.Fast) (g : Bin.Signed),
      abs (exact s u v g - exact (Bit.flip s) u' v g)%q = exact 0%bit (u + u')%nat0_fast v g.
Proof.
  intros s u u' v g.
  match &s with | | end.
  - lemma turned
      : (exact 0%bit &u &v &g - exact (Bit.flip 0%bit) &u' &v &g)%q
        = (exact 0%bit &u &v &g + exact 0%bit &u' &v &g)%q.
    {
      ipso (difference.addition (exact 0%bit &u &v &g) (exact 0%bit &u' &v &g)).
    }
    leibniz &turned, (distance.sum &u &u' &v &g) in |- *.
    ipso (magnitude.identity _ (distance.nonnegativity _ &v &g)).
  - lemma turned
      : (exact 1%bit &u &v &g - exact (Bit.flip 1%bit) &u' &v &g)%q
        = Rational.negate (exact 0%bit &u &v &g + exact 0%bit &u' &v &g)%q.
    {
      ipso (difference.opposition (exact 0%bit &u &v &g) (exact 0%bit &u' &v &g)).
    }
    leibniz
      &turned,
      (magnitude.negation (exact 0%bit &u &v &g + exact 0%bit &u' &v &g)%q),
      (distance.sum &u &u' &v &g)
      in |- *.
    ipso (magnitude.identity _ (distance.nonnegativity _ &v &g)).
Qed.

(* distance.order *)
Local Lemma order
  : forall (c : Nat0.Fast) (c' : Nat0.Fast) (v : Nat.Fast) (g : Bin.Signed),
      (c <= c')%nat0_fast -> (exact 0%bit c v g <= exact 0%bit c' v g)%q.
Proof.
  intros c c' v g h.
  simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &h.
  simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
  match &h with | same | less end.
  - leibniz &same in |- *.
    ipso (disjoin (refl _), _).
  - let proof l
      := Nat0.Fast.multiplication.left.order.strict.monotonicity
        (Nat0.Fast.Positive &v) _ _ (positive.order &v) &less.
    leibniz
      (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &v) &c),
      (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &v) &c')
      in &l.
    ipso (disjoin _, (modus aequans (value.order &c &v &c' &v &g), &l)).
Qed.

(* distance.equality *)
Local Lemma equality
  : forall (c : Nat0.Fast) (c' : Nat0.Fast) (v : Nat.Fast) (g : Bin.Signed),
      exact 0%bit c v g = exact 0%bit c' v g -> c = c'.
Proof.
  intros c c' v g h.
  let proof l := modus aequans (value.equality &c &v &c' &v &g), &h.
  leibniz
    (Nat0.Fast.multiplication.commutativity &c (Nat0.Fast.Positive &v)),
    (Nat0.Fast.multiplication.commutativity &c' (Nat0.Fast.Positive &v))
    in &l.
  ipso (multiplication.left.cancellation _ _ _ (positive.order &v) &l).
Qed.

(* The distance between two ordered numbers, and between a number and itself
 * or zero.
 *)
(* distance.above *)
Local Lemma above
  : forall (a : Rational) (b : Rational), (a < b)%q -> abs (b - a)%q = (b - a)%q.
Proof.
  intros a b h.
  ipso (magnitude.identity _ (Closure.Reflexive.inclusion _ _ (difference.positivity _ _ &h))).
Qed.

(* distance.below *)
Local Lemma below
  : forall (a : Rational) (b : Rational), (a < b)%q -> abs (a - b)%q = (b - a)%q.
Proof.
  intros a b h.
  leibniz <- (difference.anticommutativity &a &b), (magnitude.negation (&b - &a)%q) in |- *.
  ipso (distance.above _ _ &h).
Qed.

(* distance.point *)
Local Lemma point : forall (a : Rational), abs (a - a)%q = Rational.Zero.
Proof.
  intro a.
  leibniz (Rational.subtraction.specification &a &a), (Rational.addition.right.inverse &a) in |- *.
  ipso (magnitude.identity _ (Closure.Reflexive.reflexivity _)).
Qed.

(* distance.origin *)
Local Lemma origin : forall (w : Rational), abs (Rational.Zero - w)%q = abs w.
Proof.
  intro w.
  leibniz
    (Rational.subtraction.specification Rational.Zero &w),
    (Rational.addition.left.identity (Rational.negate &w)),
    (magnitude.negation &w)
    in |- *.
  quod idem est.
Qed.

(* [value.scaling] for either sign. *)
(* distance.rescaling *)
Local Lemma rescaling
  : forall (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (t : Bin.Signed) (g : Bin.Signed),
      exact s n d (t + g)%b_signed
      = exact s (Nat0.Fast.Positive (scale t) * n)%nat0_fast (scale (Bin.Signed.negate t) *
        d)%nat_fast g.
Proof.
  intros s n d t g.
  match &s with | | end.
  - ipso (value.scaling &n &d &t &g).
  - ipso (congru Rational.negate, (value.scaling &n &d &t &g)).
Qed.

(* A numerator and a denominator multiplied by one number give one value. *)
(* distance.expansion *)
Local Lemma expansion
  : forall (s : Bit) (n : Nat0.Fast) (v : Nat.Fast) (g : Bin.Signed) (c : Nat.Fast),
      exact s n v g = exact s (n * Nat0.Fast.Positive c)%nat0_fast (v * c)%nat_fast g.
Proof.
  intros s n v g c.
  lemma base : exact 0%bit &n &v &g = exact 0%bit (&n * Nat0.Fast.Positive &c)%nat0_fast (&v *
    &c)%nat_fast &g.
  {
    lemma facto
      : (&n * Nat0.Fast.Positive (&v * &c)%nat_fast
        = (&n * Nat0.Fast.Positive &c) * Nat0.Fast.Positive &v)%nat0_fast.
    {
      leibniz
        (Nat0.Fast.multiplication.associativity &n (Nat0.Fast.Positive &c) (Nat0.Fast.Positive &v)),
        (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &c) (Nat0.Fast.Positive &v))
        in |- *.
      ipso (refl _).
    }
    ipso
      (modus aequans
        (value.equality
          &n &v (&n * Nat0.Fast.Positive &c)%nat0_fast (&v * &c)%nat_fast &g),
        &facto).
  }
  match &s with | | end.
  - ipso &base.
  - ipso (congru Rational.negate, &base).
Qed.

(* distance.magnitude *)
Local Lemma magnitude
  : forall (s : Bit) (u : Nat0.Fast) (v : Nat.Fast) (g : Bin.Signed),
      abs (exact s u v g) = exact 0%bit u v g.
Proof.
  intros s u v g.
  match &s with | | end.
  - ipso (magnitude.identity _ (distance.nonnegativity &u &v &g)).
  - let proof n := magnitude.negation (exact 0%bit &u &v &g).
    leibniz (magnitude.identity _ (distance.nonnegativity &u &v &g)) in &n.
    ipso &n.
Qed.

(* distance.comparison *)
Local Lemma comparison
  : forall (u : Nat0.Fast) (v : Nat.Fast) (u' : Nat0.Fast) (v' : Nat.Fast) (g : Bin.Signed),
      (u * Nat0.Fast.Positive v' <= u' * Nat0.Fast.Positive v)%nat0_fast
      -> (exact 0%bit u v g <= exact 0%bit u' v' g)%q.
Proof.
  intros u v u' v' g h.
  simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &h.
  simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
  match &h with | same | less end.
  - ipso (disjoin (modus aequans (value.equality &u &v &u' &v' &g), &same), _).
  - ipso (disjoin _, (modus aequans (value.order &u &v &u' &v' &g), &less)).
Qed.

(* Multiplying by [2^-c] multiplies the denominator by [2^c]. *)
(* distance.contraction *)
Local Lemma contraction
  : forall (u : Nat0.Fast) (v : Nat.Fast) (g : Bin.Signed) (c : Nat.Fast),
      (exact 0%bit u v g
        * exact 0%bit 1%nat0_fast Nat.Fast.Unity (Bin.Signed.negate (Bin.Signed.Positive c)))%q
      = exact 0%bit u (v * 10 ^ c)%nat_fast g.
Proof.
  intros u v g c.
  let proof h
    : (exact 0%bit &u &v &g
        * exact 0%bit 1%nat0_fast Nat.Fast.Unity (Bin.Signed.negate (Bin.Signed.Positive &c)))%q
      = Rational.make
          (Nat0.Fast.convert.into.nat0 (Nat0.Fast.Positive (scale &g) * &u)%nat0_fast
            * Nat.Fast.convert.into.nat Nat.Fast.Unity)%z
          (Nat.Fast.convert.into.nat (scale (Bin.Signed.negate &g) * &v)%nat_fast
            * Nat.Fast.convert.into.nat (10 ^ &c * Nat.Fast.Unity)%nat_fast)%n
    := Rational.make.multiplication.homomorphism
      (Nat0.Fast.convert.into.nat0 (Nat0.Fast.Positive (scale &g) * &u)%nat0_fast)
      (Nat.Fast.convert.into.nat (scale (Bin.Signed.negate &g) * &v)%nat_fast)
      (Nat0.Fast.convert.into.nat0 (Nat0.Fast.Positive Nat.Fast.Unity * 1%nat0_fast)%nat0_fast)
      (Nat.Fast.convert.into.nat (10 ^ &c * Nat.Fast.Unity)%nat_fast).
  match (Nat.Fast.multiplication.identity (10 ^ &c)%nat_fast) with | _ cunit end.
  match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive (scale &g) * &u)%nat0_fast)
    with | _ uunit end.
  leibniz
    (fraction.embedding (Nat0.Fast.Positive (scale &g) * &u)%nat0_fast Nat.Fast.Unity),
    &uunit,
    <- (Nat.Fast.conversion.multiplication
      (scale (Bin.Signed.negate &g) * &v)%nat_fast (10 ^ &c * Nat.Fast.Unity)%nat_fast),
    &cunit,
    (Nat.Fast.multiplication.associativity (scale (Bin.Signed.negate &g)) &v (10 ^ &c)%nat_fast)
    in &h.
  leibniz &h in |- *.
  ipso (refl _).
Qed.

End distance. (* distance *)

(* The value [x / y * 2^g], with [x = t * (q * y + r)], against a value
 * [t * m * 2^g] that rounds [x / (t * y)] to the integer [q] or [q + 1], and
 * against any value [w * 2^g] with [w] outside the open interval between
 * [t * q] and [t * (q + 1)]: the rounded one is never farther, and as near
 * only when it is the other one, both are zero, or both candidates are as
 * near.
 *)
Module closeness. (* closeness *)

(* closeness.specification *)
Local Lemma specification
  : forall (s : Bit) (sz : Bit) (y : Nat.Fast) (g : Bin.Signed) (t : Nat.Fast)
      (q : Nat0.Fast) (r : Nat0.Fast) (r' : Nat.Fast) (m : Nat0.Fast) (w : Nat0.Fast),
      (r + Nat0.Fast.Positive r' = Nat0.Fast.Positive y)%nat0_fast
      -> ((m = q /\ (r <= Nat0.Fast.Positive r')%nat0_fast)
        \/ (m = (++ q)%nat0_fast /\ (Nat0.Fast.Positive r' <= r)%nat0_fast))
      -> ((w <= Nat0.Fast.Positive t * q)%nat0_fast \/ (Nat0.Fast.Positive t * ++ q <= w)%nat0_fast)
      -> (abs
            (exact s (Nat0.Fast.Positive t * (q * Nat0.Fast.Positive y + r))%nat0_fast y g
              - exact s (Nat0.Fast.Positive t * m * Nat0.Fast.Positive y)%nat0_fast y g)%q
          <= abs
            (exact s (Nat0.Fast.Positive t * (q * Nat0.Fast.Positive y + r))%nat0_fast y g
              - exact sz (w * Nat0.Fast.Positive y)%nat0_fast y g)%q)%q
        /\ (abs
              (exact s (Nat0.Fast.Positive t * (q * Nat0.Fast.Positive y + r))%nat0_fast y g
                - exact s (Nat0.Fast.Positive t * m * Nat0.Fast.Positive y)%nat0_fast y g)%q
            = abs
              (exact s (Nat0.Fast.Positive t * (q * Nat0.Fast.Positive y + r))%nat0_fast y g
                - exact sz (w * Nat0.Fast.Positive y)%nat0_fast y g)%q
          -> (sz = s /\ w = (Nat0.Fast.Positive t * m)%nat0_fast)
            \/ (w = 0%nat0_fast /\ m = 0%nat0_fast)
            \/ (r = Nat0.Fast.Positive r'
              /\ (w = (Nat0.Fast.Positive t * q)%nat0_fast
                \/ w = (Nat0.Fast.Positive t * ++ q)%nat0_fast))).
Proof.
  intros s sz y g t q r r' m w split choice gap.
  let X := (Nat0.Fast.Positive &t * (&q * Nat0.Fast.Positive &y + &r))%nat0_fast in |- *.
  lemma low
    : (&X = Nat0.Fast.Positive &t * &q * Nat0.Fast.Positive &y + Nat0.Fast.Positive &t *
      &r)%nat0_fast.
  {
    match
      (Nat0.Fast.multiplication.distributivity.over.addition
        (Nat0.Fast.Positive &t) (&q * Nat0.Fast.Positive &y)%nat0_fast &r)
      with | left _ end.
    simpl &X in |- *.
    leibniz
      &left,
      <- (Nat0.Fast.multiplication.associativity (Nat0.Fast.Positive &t) &q (Nat0.Fast.Positive &y))
      in |- *.
    quod idem est.
  }
  lemma below : (Nat0.Fast.Positive &t * &r <= &X)%nat0_fast.
  {
    leibniz &low in |- *.
    ipso
      (Nat0.Fast.addition.right.order.extensivity
        (Nat0.Fast.Positive &t * &q * Nat0.Fast.Positive &y)%nat0_fast _).
  }
  lemma high
    : (Nat0.Fast.Positive &t * (++ &q) * Nat0.Fast.Positive &y
      = &X + Nat0.Fast.Positive &t * Nat0.Fast.Positive &r')%nat0_fast.
  {
    match
      (Nat0.Fast.multiplication.distributivity.over.addition
        (Nat0.Fast.Positive &y) &q (Nat0.Fast.Positive Nat.Fast.Unity))
      with | _ right end.
    match
      (Nat0.Fast.multiplication.distributivity.over.addition
        (Nat0.Fast.Positive &t) (&q * Nat0.Fast.Positive &y + &r)%nat0_fast
        (Nat0.Fast.Positive &r'))
      with | left _ end.
    match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive &y)) with | one _ end.
    simpl &X in |- *.
    leibniz
      (Nat0.Fast.multiplication.associativity
        (Nat0.Fast.Positive &t) (++ &q)%nat0_fast (Nat0.Fast.Positive &y)),
      (increment.extension &q), &right, &one, <- &left,
      (Nat0.Fast.addition.associativity
        (&q * Nat0.Fast.Positive &y)%nat0_fast &r (Nat0.Fast.Positive &r')),
      &split
      in |- *.
    quod idem est.
  }
  lemma zero
    : forall (n : Nat0.Fast) (c : Nat0.Fast), n = (c + n)%nat0_fast -> c = 0%nat0_fast.
  {
    intros n c h.
    match (Nat0.Fast.addition.cancellativity 0%nat0_fast &n &c) with | _ right end.
    ipso (symm (&right &h)).
  }
  lemma unit
    : forall (n : Nat0.Fast) (c : Nat.Fast),
        (n * Nat0.Fast.Positive c)%nat0_fast = 0%nat0_fast -> n = 0%nat0_fast.
  {
    intros n c h.
    match (Nat0.Fast.multiplication.integrality _ _ &h) with | z | p end.
    - ipso &z.
    - ex &p quodlibet.
  }
  lemma sides : &sz = &s \/ &sz = Bit.flip &s.
  {
    match &s with | | end; match &sz with | | end.
    - ipso (disjoin (refl _), _).
    - ipso (disjoin _, (refl _)).
    - ipso (disjoin _, (refl _)).
    - ipso (disjoin (refl _), _).
  }
  let proof tpos := positive.order &t.
  match &choice with | down | up end.
  - match &down with | mq rr end.
    lemma ex1
      : (&X = Nat0.Fast.Positive &t * &m * Nat0.Fast.Positive &y + Nat0.Fast.Positive &t *
        &r)%nat0_fast.
    {
      leibniz &mq in |- *.
      ipso &low.
    }
    leibniz
      (distance.forward &s &X (Nat0.Fast.Positive &t * &m * Nat0.Fast.Positive &y)%nat0_fast
        (Nat0.Fast.Positive &t * &r)%nat0_fast &y &g &ex1)
      in |- *.
    match &sides with | same | opp end.
    + leibniz &same in |- *.
      match &gap with | lw | hw end.
      * let proof hj := Nat0.Fast.subtraction.saturating.specification &lw.
        let j := (Nat0.Fast.saturating_sub (Nat0.Fast.Positive &t * &q) &w)%nat0_fast in &hj.
        let proof j := &j.
        lemma ex2
          : (&X = &w * Nat0.Fast.Positive &y
              + (&j * Nat0.Fast.Positive &y + Nat0.Fast.Positive &t * &r))%nat0_fast.
        {
          match
            (Nat0.Fast.multiplication.distributivity.over.addition (Nat0.Fast.Positive &y) &w &j)
            with | _ right end.
          leibniz
            &low, <- &hj, &right,
            (Nat0.Fast.addition.associativity
              (&w * Nat0.Fast.Positive &y)%nat0_fast (&j * Nat0.Fast.Positive &y)%nat0_fast
              (Nat0.Fast.Positive &t * &r)%nat0_fast)
            in |- *.
          quod idem est.
        }
        leibniz
          (distance.forward &s &X (&w * Nat0.Fast.Positive &y)%nat0_fast
            (&j * Nat0.Fast.Positive &y + Nat0.Fast.Positive &t * &r)%nat0_fast &y &g &ex2)
          in |- *.
        divide et impera.
        --  ipso
              (distance.order _ _ &y &g
                (Nat0.Fast.addition.right.order.extensivity (&j * Nat0.Fast.Positive &y)%nat0_fast
                  _)).
        --  intro e.
            let proof c := distance.equality _ _ _ _ &e.
            let proof jz := &unit _ _ (&zero _ _ &c).
            match (Nat0.Fast.addition.identity &w) with | _ wz end.
            leibniz &jz, &wz, <- &mq in &hj.
            ipso (disjoin (conjoin (refl _), &hj), _).
      * let proof hj := Nat0.Fast.subtraction.saturating.specification &hw.
        let j := (Nat0.Fast.saturating_sub &w (Nat0.Fast.Positive &t * ++ &q))%nat0_fast in &hj.
        let proof j := &j.
        lemma ex3
          : (&w * Nat0.Fast.Positive &y
            = &X + (Nat0.Fast.Positive &t * Nat0.Fast.Positive &r' + &j * Nat0.Fast.Positive
              &y))%nat0_fast.
        {
          match
            (Nat0.Fast.multiplication.distributivity.over.addition
              (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &t * ++ &q)%nat0_fast &j)
            with | _ right end.
          leibniz
            <- &hj, &right, &high,
            (Nat0.Fast.addition.associativity
              &X (Nat0.Fast.Positive &t * Nat0.Fast.Positive &r')%nat0_fast
              (&j * Nat0.Fast.Positive &y)%nat0_fast)
            in |- *.
          quod idem est.
        }
        leibniz
          (distance.backward &s (&w * Nat0.Fast.Positive &y)%nat0_fast &X
            (Nat0.Fast.Positive &t * Nat0.Fast.Positive &r' + &j * Nat0.Fast.Positive &y)%nat0_fast
            &y &g &ex3)
          in |- *.
        let proof up
          := Nat0.Fast.addition.right.order.extensivity
            (&j * Nat0.Fast.Positive &y)%nat0_fast (Nat0.Fast.Positive &t * Nat0.Fast.Positive
              &r')%nat0_fast.
        leibniz
          (Nat0.Fast.addition.commutativity
            (&j * Nat0.Fast.Positive &y)%nat0_fast (Nat0.Fast.Positive &t * Nat0.Fast.Positive
              &r')%nat0_fast)
          in &up.
        let proof tr := Nat0.Fast.multiplication.left.order.monotonicity (Nat0.Fast.Positive &t) _
          _ &rr.
        divide et impera.
        --  ipso (distance.order _ _ &y &g (Closure.Reflexive.transitivity _ _ _ &tr &up)).
        --  intro e.
            let proof c := distance.equality _ _ _ _ &e.
            simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &rr.
            match &rr with | tie | less end.
            ++  leibniz &tie in &c.
                leibniz
                  (Nat0.Fast.addition.commutativity
                    (Nat0.Fast.Positive &t * Nat0.Fast.Positive &r')%nat0_fast
                    (&j * Nat0.Fast.Positive &y)%nat0_fast)
                  in &c.
                let proof jz := &unit _ _ (&zero _ _ &c).
                match (Nat0.Fast.addition.identity (Nat0.Fast.Positive &t * ++ &q)%nat0_fast)
                  with | _ wz end.
                leibniz &jz, &wz in &hj.
                ipso (disjoin _, (disjoin _, (conjoin &tie, (disjoin _, (symm &hj))))).
            ++  let proof l
                  := Nat0.Fast.multiplication.left.order.strict.monotonicity
                    (Nat0.Fast.Positive &t) _ _ &tpos &less.
                leibniz &c in &l.
                ex
                  (Nat0.Fast.order.strict.irreflexivity _ (Closure.Reflexive.right.absorption &l
                    &up))
                  quodlibet.
    + leibniz &opp in |- *.
      leibniz (distance.opposite &s &X (&w * Nat0.Fast.Positive &y)%nat0_fast &y &g) in |- *.
      let proof up
        := Nat0.Fast.addition.right.order.extensivity (&w * Nat0.Fast.Positive &y)%nat0_fast &X.
      leibniz (Nat0.Fast.addition.commutativity (&w * Nat0.Fast.Positive &y)%nat0_fast &X) in &up.
      divide et impera.
      * ipso (distance.order _ _ &y &g (Closure.Reflexive.transitivity _ _ _ &below &up)).
      * intro e.
        let proof c := distance.equality _ _ _ _ &e.
        leibniz &low in &c.
        leibniz
          (Nat0.Fast.addition.associativity
            (Nat0.Fast.Positive &t * &q * Nat0.Fast.Positive &y)%nat0_fast
            (Nat0.Fast.Positive &t * &r)%nat0_fast (&w * Nat0.Fast.Positive &y)%nat0_fast),
          (Nat0.Fast.addition.commutativity
            (Nat0.Fast.Positive &t * &r)%nat0_fast (&w * Nat0.Fast.Positive &y)%nat0_fast),
          <- (Nat0.Fast.addition.associativity
            (Nat0.Fast.Positive &t * &q * Nat0.Fast.Positive &y)%nat0_fast
            (&w * Nat0.Fast.Positive &y)%nat0_fast (Nat0.Fast.Positive &t * &r)%nat0_fast)
          in &c.
        match (Nat0.Fast.addition.conicality _ _ (&zero _ _ &c)) with | qz wz end.
        let proof wz := &unit _ _ &wz.
        let proof qz := &unit _ _ &qz.
        match (Nat0.Fast.multiplication.integrality _ _ &qz) with | tz | qz' end.
        --  ex &tz quodlibet.
        --  leibniz <- &mq in &qz'.
            ipso (disjoin _, (disjoin (conjoin &wz, &qz'), _)).
  - match &up with | mq rr end.
    lemma ex1
      : (Nat0.Fast.Positive &t * &m * Nat0.Fast.Positive &y
        = &X + Nat0.Fast.Positive &t * Nat0.Fast.Positive &r')%nat0_fast.
    {
      leibniz &mq in |- *.
      ipso &high.
    }
    leibniz
      (distance.backward &s (Nat0.Fast.Positive &t * &m * Nat0.Fast.Positive &y)%nat0_fast &X
        (Nat0.Fast.Positive &t * Nat0.Fast.Positive &r')%nat0_fast &y &g &ex1)
      in |- *.
    let proof tr := Nat0.Fast.multiplication.left.order.monotonicity (Nat0.Fast.Positive &t) _ _
      &rr.
    match &sides with | same | opp end.
    + leibniz &same in |- *.
      match &gap with | lw | hw end.
      * let proof hj := Nat0.Fast.subtraction.saturating.specification &lw.
        let j := (Nat0.Fast.saturating_sub (Nat0.Fast.Positive &t * &q) &w)%nat0_fast in &hj.
        let proof j := &j.
        lemma ex2
          : (&X = &w * Nat0.Fast.Positive &y
              + (&j * Nat0.Fast.Positive &y + Nat0.Fast.Positive &t * &r))%nat0_fast.
        {
          match
            (Nat0.Fast.multiplication.distributivity.over.addition (Nat0.Fast.Positive &y) &w &j)
            with | _ right end.
          leibniz
            &low, <- &hj, &right,
            (Nat0.Fast.addition.associativity
              (&w * Nat0.Fast.Positive &y)%nat0_fast (&j * Nat0.Fast.Positive &y)%nat0_fast
              (Nat0.Fast.Positive &t * &r)%nat0_fast)
            in |- *.
          quod idem est.
        }
        leibniz
          (distance.forward &s &X (&w * Nat0.Fast.Positive &y)%nat0_fast
            (&j * Nat0.Fast.Positive &y + Nat0.Fast.Positive &t * &r)%nat0_fast &y &g &ex2)
          in |- *.
        let proof ext
          := Nat0.Fast.addition.right.order.extensivity (&j * Nat0.Fast.Positive &y)%nat0_fast
            (Nat0.Fast.Positive &t * &r)%nat0_fast.
        divide et impera.
        --  ipso (distance.order _ _ &y &g (Closure.Reflexive.transitivity _ _ _ &tr &ext)).
        --  intro e.
            let proof c := distance.equality _ _ _ _ &e.
            simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &rr.
            match &rr with | tie | less end.
            ++  leibniz <- &tie in &c.
                let proof jz := &unit _ _ (&zero _ _ &c).
                match (Nat0.Fast.addition.identity &w) with | _ wz end.
                leibniz &jz, &wz in &hj.
                ipso (disjoin _, (disjoin _, (conjoin (symm &tie), (disjoin &hj, _)))).
            ++  let proof l
                  := Nat0.Fast.multiplication.left.order.strict.monotonicity
                    (Nat0.Fast.Positive &t) _ _ &tpos &less.
                let proof l' := Closure.Reflexive.right.absorption &l &ext.
                leibniz <- &c in &l'.
                ex (Nat0.Fast.order.strict.irreflexivity _ &l') quodlibet.
      * let proof hj := Nat0.Fast.subtraction.saturating.specification &hw.
        let j := (Nat0.Fast.saturating_sub &w (Nat0.Fast.Positive &t * ++ &q))%nat0_fast in &hj.
        let proof j := &j.
        lemma ex3
          : (&w * Nat0.Fast.Positive &y
            = &X + (Nat0.Fast.Positive &t * Nat0.Fast.Positive &r' + &j * Nat0.Fast.Positive
              &y))%nat0_fast.
        {
          match
            (Nat0.Fast.multiplication.distributivity.over.addition
              (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &t * ++ &q)%nat0_fast &j)
            with | _ right end.
          leibniz
            <- &hj, &right, &high,
            (Nat0.Fast.addition.associativity
              &X (Nat0.Fast.Positive &t * Nat0.Fast.Positive &r')%nat0_fast
              (&j * Nat0.Fast.Positive &y)%nat0_fast)
            in |- *.
          quod idem est.
        }
        leibniz
          (distance.backward &s (&w * Nat0.Fast.Positive &y)%nat0_fast &X
            (Nat0.Fast.Positive &t * Nat0.Fast.Positive &r' + &j * Nat0.Fast.Positive &y)%nat0_fast
            &y &g &ex3)
          in |- *.
        let proof up
          := Nat0.Fast.addition.right.order.extensivity
            (&j * Nat0.Fast.Positive &y)%nat0_fast (Nat0.Fast.Positive &t * Nat0.Fast.Positive
              &r')%nat0_fast.
        leibniz
          (Nat0.Fast.addition.commutativity
            (&j * Nat0.Fast.Positive &y)%nat0_fast (Nat0.Fast.Positive &t * Nat0.Fast.Positive
              &r')%nat0_fast)
          in &up.
        divide et impera.
        --  ipso (distance.order _ _ &y &g &up).
        --  intro e.
            let proof c := distance.equality _ _ _ _ &e.
            leibniz
              (Nat0.Fast.addition.commutativity
                (Nat0.Fast.Positive &t * Nat0.Fast.Positive &r')%nat0_fast
                (&j * Nat0.Fast.Positive &y)%nat0_fast)
              in &c.
            let proof jz := &unit _ _ (&zero _ _ &c).
            match (Nat0.Fast.addition.identity (Nat0.Fast.Positive &t * ++ &q)%nat0_fast)
              with | _ wz end.
            leibniz &jz, &wz, <- &mq in &hj.
            ipso (disjoin (conjoin (refl _), (symm &hj)), _).
    + leibniz &opp in |- *.
      leibniz (distance.opposite &s &X (&w * Nat0.Fast.Positive &y)%nat0_fast &y &g) in |- *.
      let proof upw
        := Nat0.Fast.addition.right.order.extensivity (&w * Nat0.Fast.Positive &y)%nat0_fast &X.
      leibniz (Nat0.Fast.addition.commutativity (&w * Nat0.Fast.Positive &y)%nat0_fast &X) in &upw.
      let proof chain := Closure.Reflexive.transitivity _ _ _ &below &upw.
      divide et impera.
      * ipso (distance.order _ _ &y &g (Closure.Reflexive.transitivity _ _ _ &tr &chain)).
      * intro e.
        let proof c := distance.equality _ _ _ _ &e.
        let proof a1 := &tr.
        leibniz &c in &a1.
        let proof eq1 := Closure.Reflexive.antisymmetry _ _ &chain &a1.
        let proof tie := multiplication.left.cancellation _ _ _ &tpos (trans &c, (symm &eq1)).
        let proof a2 := &upw.
        leibniz <- &eq1 in &a2.
        let proof xr := Closure.Reflexive.antisymmetry _ _ &a2 &below.
        let proof c' := &eq1.
        leibniz <- &xr in &c'.
        leibniz (Nat0.Fast.addition.commutativity &X (&w * Nat0.Fast.Positive &y)%nat0_fast) in &c'.
        let proof wz := &unit _ _ (&zero _ _ &c').
        let proof d := &low.
        leibniz <- &xr in &d.
        let proof qz := &unit _ _ (&zero _ _ &d).
        match (Nat0.Fast.multiplication.integrality _ _ &qz) with | tz | qz' end.
        --  ex &tz quodlibet.
        --  leibniz &qz' in |- *.
            ipso (disjoin _, (disjoin _, (conjoin (symm &tie), (disjoin &wz, _)))).
Qed.

End closeness. (* closeness *)

(* A number of a format [F]: its bits, read as IEEE 754 reads them, and the
 * laws of that reading.
 *)
Module Laws (F : Format).

Inductive T : Type :=
  | introduction : F.Bits -> T.

(* What the bits of a number stand for: zero or an infinity with its sign, a
 * NaN with its sign and payload, or a finite value [m * 2^e] with its sign,
 * [e] the exponent of the least significant bit of [m].
 *)
Module Representation. (* Laws.Representation *)

Module test. (* Laws.Representation.test *)

(* A payload is not zero and has at most [t] bits. *)
(* Laws.Representation.test.payload *)
(* [Nat0.Fast -> Bool] *)
Definition payload := fun (n : Nat0.Fast) .
  (Nat0.Fast.less_than 0%nat0_fast n
    && Nat0.Fast.less_than n (10 ^ F.width.significand.trailing)%nat_fast)%bool.

(* [m] has exactly [p] bits and [e] runs from [emin - (p - 1)] to
 * [emax - (p - 1)], [p - 1] being [t].
 *)
(* Laws.Representation.test.normal *)
(* [Nat0.Fast -> Bin.Signed -> Bool] *)
Definition normal := fun (m : Nat0.Fast) (e : Bin.Signed) .
  (Nat0.Fast.less_than_or_equal_to (10 ^ F.width.significand.trailing)%nat_fast m
    && Nat0.Fast.less_than m (10 ^ F.precision)%nat_fast
    && Bin.Signed.less_than_or_equal_to
      (F.exponent.minimum - F.width.significand.trailing)%b_signed e
    && Bin.Signed.less_than_or_equal_to
      e (F.exponent.maximum - F.width.significand.trailing)%b_signed)%bool.

(* [m] is positive with fewer than [p] bits and [e] is [emin - (p - 1)]. *)
(* Laws.Representation.test.subnormal *)
(* [Nat0.Fast -> Bin.Signed -> Bool] *)
Definition subnormal := fun (m : Nat0.Fast) (e : Bin.Signed) .
  (Nat0.Fast.less_than 0%nat0_fast m
    && Nat0.Fast.less_than m (10 ^ F.width.significand.trailing)%nat_fast
    && Bin.Signed.equal_to e (F.exponent.minimum - F.width.significand.trailing)%b_signed)%bool.

(* The leading bit of a payload of [t] bits is 1: twice the payload reaches
 * [2^t].
 *)
(* Laws.Representation.test.quiet *)
(* [Nat0.Fast -> Bool] *)
Definition quiet := fun (n : Nat0.Fast) .
  Nat0.Fast.less_than_or_equal_to (10 ^ F.width.significand.trailing)%nat_fast (10 * n)%nat0_fast.

End test. (* Laws.Representation.test *)

Inductive T : Type :=
  | Zero     : Bit -> T
  | Infinity : Bit -> T
  | NaN
    : forall (s : Bit) (payload : Nat0.Fast),
        Assert (Representation.test.payload payload) -> T
  | Finite
    : forall (s : Bit) (m : Nat0.Fast) (e : Bin.Signed),
        Assert (Representation.test.normal m e || Representation.test.subnormal m e)%bool -> T.

Abbreviation Representation := T.

End Representation. (* Laws.Representation *)

Abbreviation Representation := Representation.T.

Module field. (* Laws.field *)

(* The sign bit, the highest. *)
(* Laws.field.sign *)
(* [F.Bits -> Bit] *)
Local Definition sign := fun (x : F.Bits) .
  match ((F.convert.into.nat0.fast x /. (10 ^ F.width.significand.trailing)%nat_fast)
          /. (10 ^ F.width.exponent)%nat_fast)%nat0_fast with
  | Nat0.Fast.Zero       => 0%bit
  | Nat0.Fast.Positive _ => 1%bit
  end.

(* The biased exponent, the [w] bits below the sign bit. *)
(* Laws.field.exponent *)
(* [F.Bits -> Nat0.Fast] *)
Local Definition exponent := fun (x : F.Bits) .
  ((F.convert.into.nat0.fast x /. (10 ^ F.width.significand.trailing)%nat_fast)
    %. (10 ^ F.width.exponent)%nat_fast)%nat0_fast.

Module significand. (* Laws.field.significand *)

(* The [t] lowest bits. *)
(* Laws.field.significand.trailing *)
(* [F.Bits -> Nat0.Fast] *)
Local Definition trailing := fun (x : F.Bits) .
  (F.convert.into.nat0.fast x %. (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast.

End significand. (* Laws.field.significand *)

End field. (* Laws.field *)

(* The bits with the sign [s], the biased exponent [exponent] and the trailing
 * significand [trailing].
 *)
(* Laws.assemble *)
(* [Bit -> Nat0.Fast -> Nat0.Fast -> F.Bits] *)
Local Definition assemble := fun (s : Bit) (exponent : Nat0.Fast) (trailing : Nat0.Fast) .
  F.convert.from.nat0.fast
    ((Bit.convert.into.nat0.fast s * (10 ^ F.width.exponent)%nat_fast + exponent)
      * (10 ^ F.width.significand.trailing)%nat_fast
      + trailing)%nat0_fast.

(* The three fields read as IEEE 754 reads them; a biased exponent of all
 * ones, [bias :: 1], is an infinity or a NaN. The fields of a format always
 * pass the checks and never exceed all ones; the branches for the other case
 * answer a zero or an infinity of the same sign.
 *)
(* Laws.decode *)
(* [Bit -> Nat0.Fast -> Nat0.Fast -> Representation] *)
Local Definition decode := fun (s : Bit) (exponent : Nat0.Fast) (trailing : Nat0.Fast) .
  match exponent with
  | Nat0.Fast.Zero =>
      match trailing with
      | Nat0.Fast.Zero       => Representation.Zero s
      | Nat0.Fast.Positive _ =>
          Option.unwrap_or (Representation.Zero s)
            (Assert.guard
              (Representation.test.normal
                trailing (F.exponent.minimum - F.width.significand.trailing)%b_signed
                || Representation.test.subnormal
                  trailing (F.exponent.minimum - F.width.significand.trailing)%b_signed)%bool
              (Representation.Finite
                s trailing (F.exponent.minimum - F.width.significand.trailing)%b_signed))
      end
  | Nat0.Fast.Positive q =>
      match Nat.Fast.compare q (F.bias :: 1)%nat_fast with
      | Comparison.Less =>
          Option.unwrap_or (Representation.Zero s)
            (Assert.guard
              (Representation.test.normal
                (trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                (exponent - F.bias - F.width.significand.trailing)%b_signed
                || Representation.test.subnormal
                  (trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                  (exponent - F.bias - F.width.significand.trailing)%b_signed)%bool
              (Representation.Finite
                s
                (trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                (exponent - F.bias - F.width.significand.trailing)%b_signed))
      | Comparison.Equal   =>
          match trailing with
          | Nat0.Fast.Zero       => Representation.Infinity s
          | Nat0.Fast.Positive _ =>
              Option.unwrap_or (Representation.Infinity s)
                (Assert.guard (Representation.test.payload trailing)
                  (Representation.NaN s trailing))
          end
      | Comparison.Greater =>
          match trailing with
          | Nat0.Fast.Zero       => Representation.Infinity s
          | Nat0.Fast.Positive _ =>
              Option.unwrap_or (Representation.Infinity s)
                (Assert.guard (Representation.test.payload trailing)
                  (Representation.NaN s trailing))
          end
      end
  end.

Module convert. (* Laws.convert *)

Module into. (* Laws.convert.into *)

(* Laws.convert.into.bits *)
(* [T -> F.Bits] *)
Definition bits := fun (x : T) .
  match x with
  | Laws.introduction b => b
  end.

(* Laws.convert.into.representation *)
(* [T -> Representation] *)
Definition representation := fun (x : T) .
  decode
    (field.sign (convert.into.bits x))
    (field.exponent (convert.into.bits x))
    (field.significand.trailing (convert.into.bits x)).

(* The value of a zero or a finite number, [None] for an infinity or a NaN.
 * The value is unary inside, so this states laws and is not for computing.
 *)
(* Laws.convert.into.rational *)
(* [T -> Option Rational] *)
Definition rational := fun (x : T) .
  match convert.into.representation x with
  | Representation.Zero _         => Some Rational.Zero
  | Representation.Infinity _     => None
  | Representation.NaN _ _ _      => None
  | Representation.Finite s m e _ =>
      let magnitude :=
        match e with
        | Bin.Signed.Negative k =>
            Rational.make
              (Nat0.Fast.convert.into.nat0 m) (Nat.Fast.convert.into.nat (10 ^ k)%nat_fast)
        | Bin.Signed.Zero =>
            Rational.make (Nat0.Fast.convert.into.nat0 m) Nat.One
        | Bin.Signed.Positive k =>
            Rational.make (Nat0.Fast.convert.into.nat0 (m * (10 ^ k)%nat_fast)%nat0_fast) Nat.One
        end
      in
      match s with
      | Bit.Zero => Some magnitude
      | Bit.One  => Some (Rational.negate magnitude)
      end
  end.

End into. (* Laws.convert.into *)

Module from. (* Laws.convert.from *)

(* Laws.convert.from.bits *)
(* [F.Bits -> T] *)
Definition bits := fun (b : F.Bits) . Laws.introduction b.

(* A normal value keeps [m] less its leading bit and its biased exponent
 * [e + t + bias]; a subnormal one keeps [m] over an exponent field of 0.
 *)
(* Laws.convert.from.representation *)
(* [Representation -> T] *)
Definition representation := fun (r : Representation) .
  match r with
  | Representation.Zero s => convert.from.bits (assemble s 0%nat0_fast 0%nat0_fast)
  | Representation.Infinity s =>
      convert.from.bits (assemble s (F.bias :: 1)%nat_fast 0%nat0_fast)
  | Representation.NaN s payload _ =>
      convert.from.bits (assemble s (F.bias :: 1)%nat_fast payload)
  | Representation.Finite s m e _ =>
      match Representation.test.normal m e with
      | true =>
          convert.from.bits
            (assemble s
              (Option.unwrap_or 0%nat0_fast
                (Bin.Signed.convert.into.nat0.fast
                  (e + F.width.significand.trailing + F.bias)%b_signed))
              (Nat0.Fast.saturating_sub m (10 ^ F.width.significand.trailing)%nat_fast))
      | false => convert.from.bits (assemble s 0%nat0_fast m)
      end
  end.

End from. (* Laws.convert.from *)

End convert. (* Laws.convert *)

(* Laws.classify *)
(* [T -> Classification] *)
Definition classify := fun (x : T) .
  match convert.into.representation x with
  | Representation.Zero s =>
      match s with
      | Bit.Zero => Classification.PositiveZero
      | Bit.One  => Classification.NegativeZero
      end
  | Representation.Infinity s =>
      match s with
      | Bit.Zero => Classification.PositiveInfinity
      | Bit.One  => Classification.NegativeInfinity
      end
  | Representation.NaN _ payload _ =>
      match Representation.test.quiet payload with
      | true  => Classification.QuietNaN
      | false => Classification.SignalingNaN
      end
  | Representation.Finite s m e _ =>
      match Representation.test.normal m e, s with
      | true,  Bit.Zero => Classification.PositiveNormal
      | true,  Bit.One  => Classification.NegativeNormal
      | false, Bit.Zero => Classification.PositiveSubnormal
      | false, Bit.One  => Classification.NegativeSubnormal
      end
  end.

Module test. (* Laws.test *)

(* Laws.test.zero *)
(* [T -> Bool] *)
Definition zero := fun (x : T) .
  match classify x with
  | Classification.PositiveZero => true
  | Classification.NegativeZero => true
  | _                           => false
  end.

(* Laws.test.subnormal *)
(* [T -> Bool] *)
Definition subnormal := fun (x : T) .
  match classify x with
  | Classification.PositiveSubnormal => true
  | Classification.NegativeSubnormal => true
  | _                                => false
  end.

(* Laws.test.normal *)
(* [T -> Bool] *)
Definition normal := fun (x : T) .
  match classify x with
  | Classification.PositiveNormal => true
  | Classification.NegativeNormal => true
  | _                             => false
  end.

(* Zero, subnormal or normal. *)
(* Laws.test.finite *)
(* [T -> Bool] *)
Definition finite := fun (x : T) .
  match classify x with
  | Classification.PositiveZero      => true
  | Classification.NegativeZero      => true
  | Classification.PositiveSubnormal => true
  | Classification.NegativeSubnormal => true
  | Classification.PositiveNormal    => true
  | Classification.NegativeNormal    => true
  | _                                => false
  end.

(* Laws.test.infinite *)
(* [T -> Bool] *)
Definition infinite := fun (x : T) .
  match classify x with
  | Classification.PositiveInfinity => true
  | Classification.NegativeInfinity => true
  | _                               => false
  end.

(* Laws.test.nan *)
(* [T -> Bool] *)
Definition nan := fun (x : T) .
  match classify x with
  | Classification.SignalingNaN => true
  | Classification.QuietNaN     => true
  | _                           => false
  end.

Module nan. (* Laws.test.nan *)

(* Laws.test.nan.signaling *)
(* [T -> Bool] *)
Definition signaling := fun (x : T) .
  match classify x with
  | Classification.SignalingNaN => true
  | _                           => false
  end.

(* Laws.test.nan.quiet *)
(* [T -> Bool] *)
Definition quiet := fun (x : T) .
  match classify x with
  | Classification.QuietNaN => true
  | _                       => false
  end.

End nan. (* Laws.test.nan *)

Module sign. (* Laws.test.sign *)

(* The sign bit is 1, a NaN's included, as IEEE 754's isSignMinus reads it. *)
(* Laws.test.sign.minus *)
(* [T -> Bool] *)
Definition minus := fun (x : T) .
  match convert.into.representation x with
  | Representation.Zero s         => Bit.convert.into.bool s
  | Representation.Infinity s     => Bit.convert.into.bool s
  | Representation.NaN s _ _      => Bit.convert.into.bool s
  | Representation.Finite s _ _ _ => Bit.convert.into.bool s
  end.

End sign. (* Laws.test.sign *)

End test. (* Laws.test *)

Module zero. (* Laws.zero *)

(* Laws.zero.positive *)
(* [T] *)
Definition positive := convert.from.representation (Representation.Zero 0%bit).

(* Laws.zero.negative *)
(* [T] *)
Definition negative := convert.from.representation (Representation.Zero 1%bit).

End zero. (* Laws.zero *)

Module infinity. (* Laws.infinity *)

(* Laws.infinity.positive *)
(* [T] *)
Definition positive := convert.from.representation (Representation.Infinity 0%bit).

(* Laws.infinity.negative *)
(* [T] *)
Definition negative := convert.from.representation (Representation.Infinity 1%bit).

End infinity. (* Laws.infinity *)

Module nan. (* Laws.nan *)

(* The quiet NaN of sign 0 whose payload is its leading bit alone, [2^(t - 1)]. *)
(* Laws.nan.quiet *)
(* [T] *)
Definition quiet :=
  convert.from.bits
    (assemble 0%bit (F.bias :: 1)%nat_fast
      (Nat0.Fast.halve (10 ^ F.width.significand.trailing)%nat_fast)).

End nan. (* Laws.nan *)

(* The two modes round to nearest and differ only at a tie, a value
 * exactly halfway between two neighbours: ties.away rounds half away
 * from zero (Mandarin: 四捨五入), ties.even rounds half to even, also
 * called banker's rounding (Mandarin: 四捨六入五成雙).
 *
 *    value    ties.away    ties.even
 *     2.4         2            2
 *     2.5         3            2
 *     3.5         4            4
 *     0.5         1            0
 *    -2.5        -3           -2
 *)
Module round. (* Laws.round *)

(* The exponent of the leading bit of [a / d * 2^e]: [a / d] lies between
 * [2^(c - 1)] and [2^(c + 1)] for [c] the difference of the lengths, and one
 * comparison tells which side of [2^c] it is on.
 *)
(* Laws.round.exponent *)
(* [Nat.Fast -> Nat.Fast -> Bin.Signed -> Bin.Signed] *)
Local Definition exponent := fun (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed) .
  match Nat0.Fast.less_than (10 ^ length d * a)%nat_fast (10 ^ length a * d)%nat_fast with
  | true  => (length a - length d + e - 1)%b_signed
  | false => (length a - length d + e)%b_signed
  end.

(* The exponent of the least significant bit the result keeps, its quantum:
 * [p] bits from the leading one, and never below the least exponent.
 *)
(* Laws.round.quantum *)
(* [Nat.Fast -> Nat.Fast -> Bin.Signed -> Bin.Signed] *)
Local Definition quantum := fun (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed) .
  Bin.Signed.max
    (round.exponent a d e - F.width.significand.trailing)%b_signed
    (F.exponent.minimum - F.width.significand.trailing)%b_signed.

(* [x / y] rounded to the nearest integer; at a tie it goes up when [up] says
 * so of the integer below.
 *)
(* Laws.round.division *)
(* [(Nat0.Fast -> Bool) -> Nat.Fast -> Nat.Fast -> Nat0.Fast] *)
Local Definition division := fun (up : Nat0.Fast -> Bool) (x : Nat.Fast) (y : Nat.Fast) .
  match Nat0.Fast.compare (x %. y + x %. y)%nat0_fast y with
  | Comparison.Less    => (x /. y)%nat0_fast
  | Comparison.Equal   =>
      match up (x /. y)%nat0_fast with
      | true  => (++ (x /. y))%nat0_fast
      | false => (x /. y)%nat0_fast
      end
  | Comparison.Greater => (++ (x /. y))%nat0_fast
  end.

(* [a / d * 2^t] rounded to the nearest integer, the power of two in the
 * numerator or the denominator.
 *)
(* Laws.round.quotient *)
(* [(Nat0.Fast -> Bool) -> Nat.Fast -> Nat.Fast -> Bin.Signed -> Nat0.Fast] *)
Local Definition quotient :=
  fun (up : Nat0.Fast -> Bool) (a : Nat.Fast) (d : Nat.Fast) (t : Bin.Signed) .
  round.division up (scale t * a)%nat_fast (scale (Bin.Signed.negate t) * d)%nat_fast.

(* The representation of [m * 2^k] with the sign [s], for [m] at most [2^p]:
 * zero, [2^p] carried to the next exponent, the infinity of that sign past
 * the largest exponent, or the finite value.
 *)
(* Laws.round.representation *)
(* [Bit -> Nat0.Fast -> Bin.Signed -> Representation] *)
Local Definition representation := fun (s : Bit) (m : Nat0.Fast) (k : Bin.Signed) .
  let significand :=
    match Nat0.Fast.less_than m (10 ^ F.precision)%nat_fast with
    | true  => m
    | false => Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast
    end
  in
  let exponent :=
    match Nat0.Fast.less_than m (10 ^ F.precision)%nat_fast with
    | true  => k
    | false => (k + 1)%b_signed
    end
  in
  match significand with
  | Nat0.Fast.Zero       => Representation.Zero s
  | Nat0.Fast.Positive _ =>
      match
        Bin.Signed.less_than_or_equal_to
          exponent (F.exponent.maximum - F.width.significand.trailing)%b_signed
      with
      | true  =>
          Option.unwrap_or (Representation.Infinity s)
            (Assert.guard
              (Representation.test.normal significand exponent
                || Representation.test.subnormal significand exponent)%bool
              (Representation.Finite s significand exponent))
      | false => Representation.Infinity s
      end
  end.

(* The value [a / d * 2^e], rounded at its quantum. *)
(* Laws.round.nearest *)
(* [(Nat0.Fast -> Bool) -> Bit -> Nat0.Fast -> Nat.Fast -> Bin.Signed -> Representation] *)
Local Definition nearest :=
  fun (up : Nat0.Fast -> Bool) (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed) .
  match n with
  | Nat0.Fast.Zero       => Representation.Zero 0%bit
  | Nat0.Fast.Positive a =>
      round.representation s
        (round.quotient up a d (e - round.quantum a d e)%b_signed) (round.quantum a d e)
  end.

Module ties. (* Laws.round.ties *)

(* A tie goes up exactly when the integer below is odd. *)
(* Laws.round.ties.even *)
(* [Bit -> Nat0.Fast -> Nat.Fast -> Bin.Signed -> T] *)
Definition even := fun (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed) .
  convert.from.representation
    (round.nearest
      (fun (q : Nat0.Fast) .
        match q with
        | Nat0.Fast.Zero                             => false
        | Nat0.Fast.Positive Nat.Fast.Unity          => true
        | Nat0.Fast.Positive (Nat.Fast.AppendZero _) => false
        | Nat0.Fast.Positive (Nat.Fast.AppendOne _)  => true
        end)
      s n d e).

(* A tie always goes up, away from zero. *)
(* Laws.round.ties.away *)
(* [Bit -> Nat0.Fast -> Nat.Fast -> Bin.Signed -> T] *)
Definition away := fun (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed) .
  convert.from.representation (round.nearest (fun (_ : Nat0.Fast) . true) s n d e).

End ties. (* Laws.round.ties *)

End round. (* Laws.round *)

(* Laws.doubling *)
Local Lemma doubling : forall (b : Nat.Fast), (b + b = b :: 0)%nat_fast.
Proof.
  intro b.
  lemma facto
    : Nat.Fast.convert.into.nat (&b + &b)%nat_fast = Nat.Fast.convert.into.nat (&b :: 0)%nat_fast.
  {
    leibniz (Nat.Fast.conversion.addition &b &b) in |- *.
    simpl in |- *.
    quod idem est.
  }
  ipso (Nat.Fast.conversion.injectivity &facto).
Qed.

Module precision. (* Laws.precision *)

(* Laws.precision.doubling *)
Local Lemma doubling
  : (10 ^ F.precision = (10 ^ F.width.significand.trailing) :: 0)%nat_fast.
Proof.
  leibniz F.precision.specification in |- *.
  lemma facto
    : Nat.Fast.convert.into.nat (10 ^ (++ F.width.significand.trailing))%nat_fast
      = Nat.Fast.convert.into.nat ((10 ^ F.width.significand.trailing) :: 0)%nat_fast.
  {
    lemma appended
      : Nat.Fast.convert.into.nat ((10 ^ F.width.significand.trailing) :: 0)%nat_fast
        = (Nat.Fast.convert.into.nat (10 ^ F.width.significand.trailing)%nat_fast
          + Nat.Fast.convert.into.nat (10 ^ F.width.significand.trailing)%nat_fast)%n.
    {
      simpl in |- *.
      quod idem est.
    }
    leibniz
      &appended,
      (Nat.Fast.conversion.exponentiation 10%nat_fast (++ F.width.significand.trailing)%nat_fast),
      (Nat.Fast.conversion.exponentiation 10%nat_fast F.width.significand.trailing),
      (Nat.Fast.conversion.successor F.width.significand.trailing)
      in |- *.
    simpl in |- *.
    quod idem est.
  }
  ipso (Nat.Fast.conversion.injectivity &facto).
Qed.

End precision. (* Laws.precision *)

Module assembly. (* Laws.assembly *)

(* Below [2^w] and [2^t] the fields are read back as they were written. *)
(* Laws.assembly.retraction *)
Local Lemma retraction
  : forall (s : Bit) (exponent : Nat0.Fast) (trailing : Nat0.Fast),
      (exponent < (10 ^ F.width.exponent)%nat_fast)%nat0_fast
      -> (trailing < (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
      -> field.sign (assemble s exponent trailing) = s
        /\ field.exponent (assemble s exponent trailing) = exponent
        /\ field.significand.trailing (assemble s exponent trailing) = trailing.
Proof.
  intros s exponent trailing h k.
  lemma twice
    : (Nat0.Fast.Positive (10 ^ F.width.exponent)%nat_fast
      < Nat0.Fast.Positive (10 * 10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists (10 ^ F.width.exponent)%nat_fast.
    simpl in |- *.
    leibniz (doubling (10 ^ F.width.exponent)%nat_fast) in |- *.
    quod idem est.
  }
  lemma high
    : (Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent
      < Nat0.Fast.Positive (10 * 10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    match &s with | | end.
    - simpl in |- *.
      ipso (Nat0.Fast.order.strict.transitivity &h &twice).
    - simpl in |- *.
      let proof sum :=
        Nat0.Fast.addition.order.strict.monotonicity
          (Nat0.Fast.Positive (10 ^ F.width.exponent)%nat_fast) &exponent
          (Nat0.Fast.Positive (10 ^ F.width.exponent)%nat_fast)
          (Nat0.Fast.Positive (10 ^ F.width.exponent)%nat_fast)
          (disjoin (refl (Nat0.Fast.Positive (10 ^ F.width.exponent)%nat_fast)), _) &h.
      simpl in &sum.
      leibniz (doubling (10 ^ F.width.exponent)%nat_fast) in &sum.
      ipso &sum.
  }
  lemma below
    : ((Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)
        * (10 ^ F.width.significand.trailing)%nat_fast
      + &trailing
      < F.modulus)%nat0_fast.
  {
    leibniz F.modulus.specification in |- *.
    leibniz
      (Nat.Fast.multiplication.commutativity
        (10 * 10 ^ F.width.exponent)%nat_fast (10 ^ F.width.significand.trailing)%nat_fast),
      (Nat0.Fast.multiplication.commutativity
        (Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)%nat0_fast
        (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast))
      in |- *.
    ipso
      (Nat0.Fast.order.positional.boundedness
        (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
        (Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)%nat0_fast
        (Nat0.Fast.Positive (10 * 10 ^ F.width.exponent)%nat_fast)
        &trailing &high &k).
  }
  let proof r :=
    F.conversion.reduction
      ((Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)
          * (10 ^ F.width.significand.trailing)%nat_fast
        + &trailing)%nat0_fast.
  leibniz
    (Nat0.Fast.modulo.identity
      ((Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)
          * (10 ^ F.width.significand.trailing)%nat_fast
        + &trailing)%nat0_fast
      F.modulus &below)
    in &r.
  simpl field.sign, field.exponent, field.significand.trailing, assemble in |- *.
  leibniz &r in |- *.
  match
    (Nat0.Fast.division.uniqueness
      ((Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)
          * (10 ^ F.width.significand.trailing)%nat_fast
        + &trailing)%nat0_fast
      (10 ^ F.width.significand.trailing)%nat_fast
      (Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)%nat0_fast
      &trailing
      (conjoin (refl _), &k))
    with | quotient remainder end.
  leibniz &quotient, &remainder in |- *.
  match
    (Nat0.Fast.division.uniqueness
      (Bit.convert.into.nat0.fast &s * (10 ^ F.width.exponent)%nat_fast + &exponent)%nat0_fast
      (10 ^ F.width.exponent)%nat_fast
      (Bit.convert.into.nat0.fast &s)
      &exponent
      (conjoin (refl _), &h))
    with | high_quotient high_remainder end.
  leibniz &high_quotient, &high_remainder in |- *.
  match &s with | | end.
  - simpl in |- *.
    ipso (conjoin (refl 0%bit), (conjoin (refl &exponent), (refl &trailing))).
  - simpl in |- *.
    ipso (conjoin (refl 1%bit), (conjoin (refl &exponent), (refl &trailing))).
Qed.

(* The bits are below [2 * 2^w * 2^t], so what lies above the exponent field
 * is 0 or 1, the sign bit.
 *)
(* Laws.assembly.section *)
Local Lemma section
  : forall (x : F.Bits),
      assemble (field.sign x) (field.exponent x) (field.significand.trailing x) = x.
Proof.
  intro x.
  let proof bound := F.conversion.boundedness &x.
  leibniz F.modulus.specification in &bound.
  lemma narrow
    : ~ (Nat0.Fast.Positive 10%nat_fast
        <= (F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
          /. (10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    simpl (~ _) in |- *.
    intro h.
    let proof q :=
      modus aequans
        (Nat0.Fast.division.characterization
          (Nat0.Fast.Positive 10%nat_fast)
          (F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
          (10 ^ F.width.exponent)%nat_fast),
        &h.
    let proof n :=
      modus aequans
        (Nat0.Fast.division.characterization
          (Nat0.Fast.Positive 10%nat_fast * (10 ^ F.width.exponent)%nat_fast)%nat0_fast
          (F.convert.into.nat0.fast &x)
          (10 ^ F.width.significand.trailing)%nat_fast),
        &q.
    ex (Nat0.Fast.order.strict.irreflexivity
          (Nat0.Fast.Positive
            (10 * 10 ^ F.width.exponent * 10 ^ F.width.significand.trailing)%nat_fast)
          (Closure.Reflexive.left.absorption &n &bound))
      quodlibet.
  }
  lemma cases
    : ((F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
          /. (10 ^ F.width.exponent)%nat_fast = 0
      \/ (F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
          /. (10 ^ F.width.exponent)%nat_fast = Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
  {
    match
      (Ordered.order.strict.trichotomy
        ((F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
          /. (10 ^ F.width.exponent)%nat_fast)%nat0_fast
        (Nat0.Fast.Positive Nat.Fast.Unity))
      with | smaller | rest end.
    - ipso (disjoin (Nat0.Fast.order.discreteness _ &smaller), _).
    - match &rest with | same | greater end.
      + ipso (disjoin _, &same).
      + let proof g
          : (Nat0.Fast.Positive 10%nat_fast
            <= (F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
              /. (10 ^ F.width.exponent)%nat_fast)%nat0_fast
          := Nat0.Fast.order.succession _ _ &greater.
        ex (&narrow &g) quodlibet.
  }
  simpl assemble, field.sign, field.exponent, field.significand.trailing in |- *.
  lemma bit
    : Bit.convert.into.nat0.fast
        match
          ((F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
            /. (10 ^ F.width.exponent)%nat_fast)%nat0_fast
        with
        | Nat0.Fast.Zero       => 0%bit
        | Nat0.Fast.Positive _ => 1%bit
        end
      = ((F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)
        /. (10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    match &cases with | zero | one end.
    - leibniz &zero in |- *.
      simpl in |- *.
      quod idem est.
    - leibniz &one in |- *.
      simpl in |- *.
      quod idem est.
  }
  leibniz &bit in |- *.
  match
    (Nat0.Fast.division.specification
      (F.convert.into.nat0.fast &x /. (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
      (10 ^ F.width.exponent)%nat_fast)
    with | high _ end.
  leibniz &high in |- *.
  match
    (Nat0.Fast.division.specification
      (F.convert.into.nat0.fast &x) (10 ^ F.width.significand.trailing)%nat_fast)
    with | whole _ end.
  leibniz &whole in |- *.
  ipso (F.conversion.section &x).
Qed.

End assembly. (* Laws.assembly *)

(* The exponent [e] of a normal value and its biased exponent [e + t + bias]
 * meet the bounds at the same places.
 *)
Module biasing. (* Laws.biasing *)

(* Laws.biasing.translation *)
Local Lemma translation
  : forall (x : Bin.Signed) (y : Bin.Signed) (z : Bin.Signed),
      Bin.Signed.compare (x + z)%b_signed (y + z)%b_signed = Bin.Signed.compare x y.
Proof.
  intros x y z.
  leibniz
    (Bin.Signed.addition.commutativity &x &z), (Bin.Signed.addition.commutativity &y &z)
    in |- *.
  ipso (Bin.Signed.comparison.translation &z &x &y).
Qed.

(* Laws.biasing.minimum *)
Local Lemma minimum
  : forall (e : Bin.Signed),
      Bin.Signed.less_than_or_equal_to
        (F.exponent.minimum - F.width.significand.trailing)%b_signed e
      = Bin.Signed.less_than_or_equal_to
          1%b_signed (e + F.width.significand.trailing + F.bias)%b_signed.
Proof.
  intro e.
  simpl Ordered.less_than_or_equal_to in |- *.
  leibniz
    <- (biasing.translation
          (F.exponent.minimum - F.width.significand.trailing)%b_signed &e
          F.width.significand.trailing),
    <- (biasing.translation
          (F.exponent.minimum - F.width.significand.trailing
            + F.width.significand.trailing)%b_signed
          (&e + F.width.significand.trailing)%b_signed
          F.bias),
    (Bin.Signed.addition.inversion.subtraction F.exponent.minimum F.width.significand.trailing),
    F.exponent.minimum.specification,
    F.exponent.maximum.specification,
    (Bin.Signed.addition.inversion.subtraction 1%b_signed F.bias)
    in |- *.
  quod idem est.
Qed.

(* Laws.biasing.maximum *)
Local Lemma maximum
  : forall (e : Bin.Signed),
      Bin.Signed.less_than_or_equal_to
        e (F.exponent.maximum - F.width.significand.trailing)%b_signed
      = Bin.Signed.less_than_or_equal_to
          (e + F.width.significand.trailing + F.bias)%b_signed (F.bias :: 0)%nat_fast.
Proof.
  intro e.
  lemma twice
    : (Bin.Signed.Positive F.bias + Bin.Signed.Positive F.bias)%b_signed
      = Bin.Signed.Positive (F.bias :: 0)%nat_fast.
  {
    ipso (congru Bin.Signed.Positive, (doubling F.bias)).
  }
  simpl Ordered.less_than_or_equal_to in |- *.
  leibniz
    <- (biasing.translation
          &e (F.exponent.maximum - F.width.significand.trailing)%b_signed
          F.width.significand.trailing),
    <- (biasing.translation
          (&e + F.width.significand.trailing)%b_signed
          (F.exponent.maximum - F.width.significand.trailing
            + F.width.significand.trailing)%b_signed
          F.bias),
    (Bin.Signed.addition.inversion.subtraction F.exponent.maximum F.width.significand.trailing),
    F.exponent.maximum.specification,
    &twice
    in |- *.
  quod idem est.
Qed.

End biasing. (* Laws.biasing *)

Module conversion. (* Laws.conversion *)

Module bits. (* Laws.conversion.bits *)

(* Laws.conversion.bits.retraction *)
Theorem retraction : forall (b : F.Bits), convert.into.bits (convert.from.bits b) = b.
Proof.
  intro b.
  simpl in |- *.
  quod idem est.
Qed.

(* Laws.conversion.bits.section *)
Theorem section : forall (x : T), convert.from.bits (convert.into.bits x) = x.
Proof.
  intro x.
  match &x with | introduction b end.
  simpl in |- *.
  simpl convert.from.bits in |- *.
  quod idem est.
Qed.

End bits. (* Laws.conversion.bits *)

Module representation. (* Laws.conversion.representation *)

(* Laws.conversion.representation.reading *)
Local Lemma reading
  : forall (s : Bit) (exponent : Nat0.Fast) (trailing : Nat0.Fast),
      (exponent < (10 ^ F.width.exponent)%nat_fast)%nat0_fast
      -> (trailing < (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
      -> convert.into.representation (convert.from.bits (assemble s exponent trailing))
        = decode s exponent trailing.
Proof.
  intros s exponent trailing h k.
  match (assembly.retraction &s &exponent &trailing &h &k) with | sign rest end.
  match &rest with | biased low end.
  simpl convert.into.representation in |- *.
  leibniz
    (conversion.bits.retraction (assemble &s &exponent &trailing)), &sign, &biased, &low
    in |- *.
  quod idem est.
Qed.

(* Laws.conversion.representation.decoding *)
Local Lemma decoding
  : forall (s : Bit) (exponent : Nat0.Fast) (trailing : Nat0.Fast),
      (exponent < (10 ^ F.width.exponent)%nat_fast)%nat0_fast
      -> (trailing < (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
      -> convert.from.representation (decode s exponent trailing)
        = convert.from.bits (assemble s exponent trailing).
Proof.
  intros s exponent trailing h k.
  match &exponent with | | q end.
  - match &trailing with | | r end.
    + simpl in |- *.
      quod idem est.
    + lemma short
        : Representation.test.normal
            (Nat0.Fast.Positive &r) (F.exponent.minimum - F.width.significand.trailing)%b_signed
          = false.
      {
        simpl Representation.test.normal in |- *.
        leibniz
          (modus aequans
            (Ordered.order.refutation (compare := Nat0.Fast.compare)
              (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
              (Nat0.Fast.Positive &r)),
            &k)
          in |- *.
        simpl in |- *.
        quod idem est.
      }
      lemma sub
        : Representation.test.subnormal
            (Nat0.Fast.Positive &r) (F.exponent.minimum - F.width.significand.trailing)%b_signed
          = true.
      {
        simpl Representation.test.subnormal in |- *.
        leibniz
          (modus aequans
            (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
              (Nat0.Fast.Positive &r)
              (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)),
            &k),
          (modus aequans
            (Ordered.comparison.equality.reflection (compare := Bin.Signed.compare)
              (F.exponent.minimum - F.width.significand.trailing)%b_signed
              (F.exponent.minimum - F.width.significand.trailing)%b_signed),
            (refl (F.exponent.minimum - F.width.significand.trailing)%b_signed))
          in |- *.
        simpl in |- *.
        quod idem est.
      }
      lemma a
        : Assert
            (Representation.test.normal
              (Nat0.Fast.Positive &r) (F.exponent.minimum - F.width.significand.trailing)%b_signed
            || Representation.test.subnormal
              (Nat0.Fast.Positive &r)
              (F.exponent.minimum - F.width.significand.trailing)%b_signed)%bool.
      {
        leibniz &short, &sub in |- *.
        simpl in |- *.
        ipso I.
      }
      simpl decode in |- *.
      leibniz
        (Assert.guarding.evaluation _
          (Representation.Finite
            &s (Nat0.Fast.Positive &r) (F.exponent.minimum - F.width.significand.trailing)%b_signed)
          &a)
        in |- *.
      simpl Option.unwrap_or, convert.from.representation in |- *.
      leibniz &short in |- *.
      simpl in |- *.
      quod idem est.
  - match (Nat.Fast.compare &q (F.bias :: 1)%nat_fast) with | | | end |- c.
    + lemma above
        : (&trailing + (10 ^ F.width.significand.trailing)%nat_fast
          < (10 ^ F.precision)%nat_fast)%nat0_fast.
      {
        leibniz precision.doubling in |- *.
        let proof m :=
          Nat0.Fast.addition.order.strict.monotonicity
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) &trailing
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
            (disjoin (refl (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)), _)
            &k.
        leibniz
          (Nat0.Fast.addition.commutativity
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) &trailing)
          in &m.
        let proof sum
          : (&trailing + (10 ^ F.width.significand.trailing)%nat_fast
            < Nat0.Fast.Positive
              (10 ^ F.width.significand.trailing
                + 10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
          := &m.
        leibniz (doubling (10 ^ F.width.significand.trailing)%nat_fast) in &sum.
        ipso &sum.
      }
      let proof one
        : (1 <= Bin.Signed.Positive &q)%b_signed
        := modus aequans
          (Bin.Signed.order.increment.specification 0%b_signed (Bin.Signed.Positive &q)),
          (Bin.Signed.order.sign.positivity &q).
      let proof below
        : (Bin.Signed.Positive &q < Bin.Signed.Positive (F.bias :: 0)%nat_fast + 1)%b_signed
        := modus aequans
          (Ordered.comparison.strict.specification (compare := Bin.Signed.compare)
            (Bin.Signed.Positive &q) (Bin.Signed.Positive (F.bias :: 1)%nat_fast)),
          &c.
      let proof top
        : (Bin.Signed.Positive &q <= Bin.Signed.Positive (F.bias :: 0)%nat_fast)%b_signed
        := modus aequans
          (Bin.Signed.order.discreteness
            (Bin.Signed.Positive &q) (Bin.Signed.Positive (F.bias :: 0)%nat_fast)),
          &below.
      lemma normal
        : Representation.test.normal
            (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
            (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed
          = true.
      {
        simpl Representation.test.normal in |- *.
        leibniz
          (biasing.minimum
            (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed),
          (biasing.maximum
            (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed),
          (Bin.Signed.addition.inversion.subtraction
            (Bin.Signed.Positive &q - F.bias)%b_signed F.width.significand.trailing),
          (Bin.Signed.addition.inversion.subtraction (Bin.Signed.Positive &q) F.bias),
          (modus aequans
            (Ordered.order.reflection (compare := Nat0.Fast.compare)
              (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
              (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast),
            (Nat0.Fast.addition.right.order.extensivity
              &trailing (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast))),
          (modus aequans
            (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
              (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
              (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)),
            &above),
          (modus aequans
            (Ordered.order.reflection (compare := Bin.Signed.compare)
              1%b_signed (Bin.Signed.Positive &q)),
            &one),
          (modus aequans
            (Ordered.order.reflection (compare := Bin.Signed.compare)
              (Bin.Signed.Positive &q) (Bin.Signed.Positive (F.bias :: 0)%nat_fast)),
            &top)
          in |- *.
        simpl in |- *.
        quod idem est.
      }
      lemma a
        : Assert
            (Representation.test.normal
              (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
              (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed
            || Representation.test.subnormal
              (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
              (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed)%bool.
      {
        leibniz &normal in |- *.
        simpl in |- *.
        ipso I.
      }
      lemma facto
        : decode &s (Nat0.Fast.Positive &q) &trailing
          = Option.unwrap_or (Representation.Zero &s)
              (Assert.guard
                (Representation.test.normal
                  (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                  (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed
                || Representation.test.subnormal
                  (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                  (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed)%bool
                (Representation.Finite
                  &s
                  (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                  (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed)).
      {
        simpl decode in |- *.
        leibniz &c in |- *.
        ipso (refl _).
      }
      lemma back
        : convert.from.representation
            (Representation.Finite
              &s
              (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
              (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed
              &a)
          = convert.from.bits
              (assemble &s
                (Option.unwrap_or 0%nat0_fast
                  (Bin.Signed.convert.into.nat0.fast
                    (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing
                      + F.width.significand.trailing + F.bias)%b_signed))
                (Nat0.Fast.saturating_sub
                  (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                  (10 ^ F.width.significand.trailing)%nat_fast)).
      {
        simpl convert.from.representation in |- *.
        leibniz &normal in |- *.
        ipso (refl _).
      }
      leibniz
        &facto,
        (Assert.guarding.evaluation _
          (Representation.Finite
            &s
            (&trailing + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
            (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed)
          &a)
        in |- *.
      simpl Option.unwrap_or in |- *.
      leibniz
        &back,
        (Bin.Signed.addition.inversion.subtraction
          (Bin.Signed.Positive &q - F.bias)%b_signed F.width.significand.trailing),
        (Bin.Signed.addition.inversion.subtraction (Bin.Signed.Positive &q) F.bias),
        (Nat0.Fast.subtraction.saturating.inversion.addition
          &trailing (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast))
        in |- *.
      simpl Bin.Signed.convert.into.nat0.fast, Option.unwrap_or in |- *.
      quod idem est.
    + let proof same
        := modus aequans
          (Ordered.comparison.equality.specification (compare := Nat.Fast.compare)
            &q (F.bias :: 1)%nat_fast),
          &c.
      match &trailing with | | r end.
      * lemma facto
          : decode &s (Nat0.Fast.Positive &q) 0%nat0_fast = Representation.Infinity &s.
        {
          simpl decode in |- *.
          leibniz &c in |- *.
          ipso (refl _).
        }
        leibniz &facto, &same in |- *.
        simpl convert.from.representation in |- *.
        quod idem est.
      * lemma payload : Representation.test.payload (Nat0.Fast.Positive &r) = true.
        {
          simpl Representation.test.payload in |- *.
          leibniz
            (modus aequans
              (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
                (Nat0.Fast.Positive &r)
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)),
              &k)
            in |- *.
          simpl in |- *.
          quod idem est.
        }
        lemma a : Assert (Representation.test.payload (Nat0.Fast.Positive &r)).
        {
          leibniz &payload in |- *.
          simpl in |- *.
          ipso I.
        }
        lemma facto
          : decode &s (Nat0.Fast.Positive &q) (Nat0.Fast.Positive &r)
            = Option.unwrap_or (Representation.Infinity &s)
                (Assert.guard (Representation.test.payload (Nat0.Fast.Positive &r))
                  (Representation.NaN &s (Nat0.Fast.Positive &r))).
        {
          simpl decode in |- *.
          leibniz &c in |- *.
          ipso (refl _).
        }
        leibniz
          &facto,
          (Assert.guarding.evaluation _ (Representation.NaN &s (Nat0.Fast.Positive &r)) &a),
          &same
          in |- *.
        simpl Option.unwrap_or, convert.from.representation in |- *.
        quod idem est.
    + lemma reversed : Nat.Fast.compare (F.bias :: 1)%nat_fast &q = Comparison.Less.
      {
        leibniz (Nat.Fast.comparison.antisymmetry (F.bias :: 1)%nat_fast &q), &c in |- *.
        simpl in |- *.
        quod idem est.
      }
      let proof above
        : (Nat0.Fast.Positive (F.bias :: 1)%nat_fast < Nat0.Fast.Positive &q)%nat0_fast
        := modus aequans
          (Ordered.comparison.strict.specification (compare := Nat0.Fast.compare)
            (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) (Nat0.Fast.Positive &q)),
          &reversed.
      let proof next
        : (Nat0.Fast.Positive (10 * (++ F.bias))%nat_fast <= Nat0.Fast.Positive &q)%nat0_fast
        := Nat0.Fast.order.succession _ _ &above.
      leibniz <- F.bias.specification in &h.
      ex (Nat0.Fast.order.strict.irreflexivity
            (Nat0.Fast.Positive (10 * (++ F.bias))%nat_fast)
            (Closure.Reflexive.left.absorption &next &h))
        quodlibet.
Qed.

(* Laws.conversion.representation.retraction *)
Theorem retraction
  : forall (r : Representation), convert.into.representation (convert.from.representation r) = r.
Proof.
  intro r.
  lemma zero_exponent : (0 < (10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists (10 ^ F.width.exponent)%nat_fast.
    simpl in |- *.
    quod idem est.
  }
  lemma zero_trailing : (0 < (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists (10 ^ F.width.significand.trailing)%nat_fast.
    simpl in |- *.
    quod idem est.
  }
  lemma all_ones
    : (Nat0.Fast.Positive (F.bias :: 1)%nat_fast < (10 ^ F.width.exponent)%nat_fast)%nat0_fast.
  {
    leibniz <- F.bias.specification in |- *.
    simpl Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    ipso (refl _).
  }
  match &r with | s | s | s payload a | s m e a end.
  - simpl convert.from.representation in |- *.
    leibniz
      (conversion.representation.reading
        &s 0%nat0_fast 0%nat0_fast &zero_exponent &zero_trailing)
      in |- *.
    simpl decode in |- *.
    quod idem est.
  - simpl convert.from.representation in |- *.
    leibniz
      (conversion.representation.reading
        &s (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) 0%nat0_fast &all_ones &zero_trailing)
      in |- *.
    simpl decode in |- *.
    leibniz
      (Ordered.comparison.reflexivity (compare := Nat.Fast.compare) (F.bias :: 1)%nat_fast)
      in |- *.
    ipso (refl _).
  - let proof t
      : (Nat0.Fast.less_than 0%nat0_fast &payload
        && Nat0.Fast.less_than &payload (10 ^ F.width.significand.trailing)%nat_fast)%bool
        = true
      := modus aequans (Assert.specification (Representation.test.payload &payload)), &a.
    modus aequans (Bool.conjunction.truth.specification _ _), &t |- parts.
    match &parts with | positive small end.
    let proof below
      := modus aequans
        (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
          &payload (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)),
        &small.
    match &payload with | | p end.
    + let proof f : false = true := &positive.
      ex &f quodlibet.
    + simpl convert.from.representation in |- *.
      leibniz
        (conversion.representation.reading
          &s (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) (Nat0.Fast.Positive &p)
          &all_ones &below)
        in |- *.
      lemma facto
        : decode &s (Nat0.Fast.Positive (F.bias :: 1)%nat_fast) (Nat0.Fast.Positive &p)
          = Option.unwrap_or (Representation.Infinity &s)
              (Assert.guard (Representation.test.payload (Nat0.Fast.Positive &p))
                (Representation.NaN &s (Nat0.Fast.Positive &p))).
      {
        simpl decode in |- *.
        leibniz
          (Ordered.comparison.reflexivity (compare := Nat.Fast.compare) (F.bias :: 1)%nat_fast)
          in |- *.
        ipso (refl _).
      }
      leibniz
        &facto,
        (Assert.guarding.evaluation _ (Representation.NaN &s (Nat0.Fast.Positive &p)) &a)
        in |- *.
      simpl Option.unwrap_or in |- *.
      quod idem est.
  - lemma cases
      : Representation.test.normal &m &e = true \/ Representation.test.normal &m &e = false.
    {
      match (Representation.test.normal &m &e) with | | end.
      - ipso (disjoin (refl true), _).
      - ipso (disjoin _, (refl false)).
    }
    match &cases with | n | n end.
    + lemma back
        : convert.from.representation (Representation.Finite &s &m &e &a)
          = convert.from.bits
              (assemble &s
                (Option.unwrap_or 0%nat0_fast
                  (Bin.Signed.convert.into.nat0.fast
                    (&e + F.width.significand.trailing + F.bias)%b_signed))
                (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast)).
      {
        simpl convert.from.representation in |- *.
        leibniz &n in |- *.
        ipso (refl _).
      }
      let proof t := &n.
      simpl Representation.test.normal in &t.
      modus aequans (Bool.conjunction.truth.specification _ _), &t |- t1.
      match &t1 with | t2 upper end.
      modus aequans (Bool.conjunction.truth.specification _ _), &t2 |- t3.
      match &t3 with | t4 lower end.
      modus aequans (Bool.conjunction.truth.specification _ _), &t4 |- t5.
      match &t5 with | wide narrow end.
      leibniz (biasing.minimum &e) in &lower.
      leibniz (biasing.maximum &e) in &upper.
      let proof least
        := modus aequans
          (Ordered.order.reflection (compare := Nat0.Fast.compare)
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) &m),
          &wide.
      let proof most
        := modus aequans
          (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
            &m (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)),
          &narrow.
      let proof whole := Nat0.Fast.subtraction.saturating.specification &least.
      lemma rest
        : (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast
          < (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast.
      {
        leibniz
          precision.doubling,
          <- (doubling (10 ^ F.width.significand.trailing)%nat_fast),
          <- &whole
          in &most.
        let proof sum
          : ((10 ^ F.width.significand.trailing)%nat_fast
              + Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast
            < Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast
              + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
          := &most.
        match
          (Nat0.Fast.less_than_or_equal_to
            (10 ^ F.width.significand.trailing)%nat_fast
            (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast))
          with | | end |- f.
        - let proof g
            := modus aequans
              (Ordered.order.reflection (compare := Nat0.Fast.compare)
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast)),
              &f.
          let proof raised
            := Nat0.Fast.addition.order.monotonicity
              (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
              (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
              (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast)
              &g.
          ex (Nat0.Fast.order.strict.irreflexivity
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast
                  + Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                (Closure.Reflexive.left.absorption &raised &sum))
            quodlibet.
        - ipso
            (modus aequans
              (Ordered.order.refutation (compare := Nat0.Fast.compare)
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast)),
              &f).
      }
      match ((&e + F.width.significand.trailing + F.bias)%b_signed) with | p | | q end |- y.
      * let proof f : false = true := &lower.
        ex &f quodlibet.
      * let proof f : false = true := &lower.
        ex &f quodlibet.
      * let proof top
          := modus aequans
            (Ordered.order.reflection (compare := Bin.Signed.compare)
              (Bin.Signed.Positive &q) (Bin.Signed.Positive (F.bias :: 0)%nat_fast)),
            &upper.
        let proof below
          : (Bin.Signed.Positive &q < Bin.Signed.Positive (F.bias :: 1)%nat_fast)%b_signed
          := modus aequans
            (Bin.Signed.order.discreteness
              (Bin.Signed.Positive &q) (Bin.Signed.Positive (F.bias :: 0)%nat_fast)),
            &top.
        let proof c
          : Nat.Fast.compare &q (F.bias :: 1)%nat_fast = Comparison.Less
          := modus aequans
            (Ordered.comparison.strict.specification (compare := Bin.Signed.compare)
              (Bin.Signed.Positive &q) (Bin.Signed.Positive (F.bias :: 1)%nat_fast)),
            &below.
        let proof below_all_ones
          : (Nat0.Fast.Positive &q < Nat0.Fast.Positive (F.bias :: 1)%nat_fast)%nat0_fast
          := modus aequans
            (Ordered.comparison.strict.specification (compare := Nat0.Fast.compare)
              (Nat0.Fast.Positive &q) (Nat0.Fast.Positive (F.bias :: 1)%nat_fast)),
            &c.
        let proof fits := Nat0.Fast.order.strict.transitivity &below_all_ones &all_ones.
        leibniz &back in |- *.
        simpl Bin.Signed.convert.into.nat0.fast, Option.unwrap_or in |- *.
        leibniz
          (conversion.representation.reading &s (Nat0.Fast.Positive &q) _ &fits &rest)
          in |- *.
        lemma facto
          : decode &s (Nat0.Fast.Positive &q)
              (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast)
            = Option.unwrap_or (Representation.Zero &s)
                (Assert.guard
                  (Representation.test.normal
                    (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast
                      + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                    (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed
                  || Representation.test.subnormal
                    (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast
                      + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                    (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed)%bool
                  (Representation.Finite
                    &s
                    (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast
                      + (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                    (Bin.Signed.Positive &q - F.bias - F.width.significand.trailing)%b_signed)).
        {
          simpl decode in |- *.
          leibniz &c in |- *.
          ipso (refl _).
        }
        leibniz
          &facto,
          (Nat0.Fast.addition.commutativity
            (Nat0.Fast.saturating_sub &m (10 ^ F.width.significand.trailing)%nat_fast)
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)),
          &whole,
          <- &y,
          (Bin.Signed.subtraction.inversion.addition
            (&e + F.width.significand.trailing)%b_signed F.bias),
          (Bin.Signed.subtraction.inversion.addition &e F.width.significand.trailing),
          (Assert.guarding.evaluation _ (Representation.Finite &s &m &e) &a)
          in |- *.
        simpl Option.unwrap_or in |- *.
        quod idem est.
    + lemma back
        : convert.from.representation (Representation.Finite &s &m &e &a)
          = convert.from.bits (assemble &s 0%nat0_fast &m).
      {
        simpl convert.from.representation in |- *.
        leibniz &n in |- *.
        ipso (refl _).
      }
      let proof either
        := modus aequans
          (Assert.specification
            (Representation.test.normal &m &e || Representation.test.subnormal &m &e)%bool),
          &a.
      leibniz &n in &either.
      let proof t : Representation.test.subnormal &m &e = true := &either.
      simpl Representation.test.subnormal in &t.
      modus aequans (Bool.conjunction.truth.specification _ _), &t |- t1.
      match &t1 with | t2 same end.
      modus aequans (Bool.conjunction.truth.specification _ _), &t2 |- t3.
      match &t3 with | positive small end.
      let proof exponent
        := modus aequans
          (Ordered.comparison.equality.reflection (compare := Bin.Signed.compare)
            &e (F.exponent.minimum - F.width.significand.trailing)%b_signed),
          &same.
      let proof below
        := modus aequans
          (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
            &m (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)),
          &small.
      match &m with | | p end.
      * let proof f : false = true := &positive.
        ex &f quodlibet.
      * leibniz
          &back,
          (conversion.representation.reading
            &s 0%nat0_fast (Nat0.Fast.Positive &p) &zero_exponent &below)
          in |- *.
        simpl decode in |- *.
        leibniz
          <- &exponent,
          (Assert.guarding.evaluation _ (Representation.Finite &s (Nat0.Fast.Positive &p) &e) &a)
          in |- *.
        simpl Option.unwrap_or in |- *.
        quod idem est.
Qed.

(* Laws.conversion.representation.section *)
Theorem section
  : forall (x : T), convert.from.representation (convert.into.representation x) = x.
Proof.
  intro x.
  match &x with | introduction b end.
  match
    (Nat0.Fast.division.specification
      (F.convert.into.nat0.fast &b /. (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
      (10 ^ F.width.exponent)%nat_fast)
    with | _ exponent end.
  match
    (Nat0.Fast.division.specification
      (F.convert.into.nat0.fast &b) (10 ^ F.width.significand.trailing)%nat_fast)
    with | _ trailing end.
  simpl convert.into.representation, convert.into.bits in |- *.
  leibniz
    (conversion.representation.decoding
      (field.sign &b) (field.exponent &b) (field.significand.trailing &b) &exponent &trailing),
    (assembly.section &b)
    in |- *.
  simpl convert.from.bits in |- *.
  quod idem est.
Qed.

End representation. (* Laws.conversion.representation *)

End conversion. (* Laws.conversion *)

(* Laws.dichotomy *)
Local Lemma dichotomy : forall (b : Bool), b = true \/ b = false.
Proof.
  intro b.
  match &b with | | end.
  - ipso (disjoin (refl true), _).
  - ipso (disjoin _, (refl false)).
Qed.

(* Each class names the representations it is read from. *)
Module classification. (* Laws.classification *)

Module zero. (* Laws.classification.zero *)

(* Laws.classification.zero.positive *)
Theorem positive
  : forall (x : T),
      classify x = Classification.PositiveZero
      <-> convert.into.representation x = Representation.Zero 0%bit.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end.
      *quod idem est.
      * ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; simpl in &h; ex &h quodlibet.
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro r.
    simpl classify in |- *.
    leibniz &r in |- *.
    ipso (refl _).
Qed.

(* Laws.classification.zero.negative *)
Theorem negative
  : forall (x : T),
      classify x = Classification.NegativeZero
      <-> convert.into.representation x = Representation.Zero 1%bit.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end.
      *ex &h quodlibet.
      * quod idem est.
    + match &s with | | end; ex &h quodlibet.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; simpl in &h; ex &h quodlibet.
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro r.
    simpl classify in |- *.
    leibniz &r in |- *.
    ipso (refl _).
Qed.

End zero. (* Laws.classification.zero *)

Module infinity. (* Laws.classification.infinity *)

(* Laws.classification.infinity.positive *)
Theorem positive
  : forall (x : T),
      classify x = Classification.PositiveInfinity
      <-> convert.into.representation x = Representation.Infinity 0%bit.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end.
      *quod idem est.
      * ex &h quodlibet.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; simpl in &h; ex &h quodlibet.
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro r.
    simpl classify in |- *.
    leibniz &r in |- *.
    ipso (refl _).
Qed.

(* Laws.classification.infinity.negative *)
Theorem negative
  : forall (x : T),
      classify x = Classification.NegativeInfinity
      <-> convert.into.representation x = Representation.Infinity 1%bit.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end.
      *ex &h quodlibet.
      * quod idem est.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; simpl in &h; ex &h quodlibet.
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro r.
    simpl classify in |- *.
    leibniz &r in |- *.
    ipso (refl _).
Qed.

End infinity. (* Laws.classification.infinity *)

Module nan. (* Laws.classification.nan *)

(* Laws.classification.nan.quiet *)
Theorem quiet
  : forall (x : T),
      classify x = Classification.QuietNaN
      <-> forsome (s : Bit) (p : Nat0.Fast) (a : Assert (Representation.test.payload p)),
            convert.into.representation x = Representation.NaN s p a
            /\ Representation.test.quiet p = true.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end.
      * exists &s, &p, &a.
        ipso (conjoin (refl (Representation.NaN &s &p &a)), &q).
      * leibniz &q in &h.
        simpl in &h.
        ex &h quodlibet.
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro w.
    match &w with | s w1 end.
    match &w1 with | p w2 end.
    match &w2 with | a w3 end.
    match &w3 with | r q end.
    lemma facto
      : classify &x
        = match Representation.test.quiet &p with
          | true  => Classification.QuietNaN
          | false => Classification.SignalingNaN
          end.
    {
      simpl classify in |- *.
      leibniz &r in |- *.
      ipso (refl _).
    }
    leibniz &facto, &q in |- *.
    ipso (refl _).
Qed.

(* Laws.classification.nan.signaling *)
Theorem signaling
  : forall (x : T),
      classify x = Classification.SignalingNaN
      <-> forsome (s : Bit) (p : Nat0.Fast) (a : Assert (Representation.test.payload p)),
            convert.into.representation x = Representation.NaN s p a
            /\ Representation.test.quiet p = false.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end.
      * leibniz &q in &h.
        simpl in &h.
        ex &h quodlibet.
      * exists &s, &p, &a.
        ipso (conjoin (refl (Representation.NaN &s &p &a)), &q).
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end; ex &h quodlibet.
  - intro w.
    match &w with | s w1 end.
    match &w1 with | p w2 end.
    match &w2 with | a w3 end.
    match &w3 with | r q end.
    lemma facto
      : classify &x
        = match Representation.test.quiet &p with
          | true  => Classification.QuietNaN
          | false => Classification.SignalingNaN
          end.
    {
      simpl classify in |- *.
      leibniz &r in |- *.
      ipso (refl _).
    }
    leibniz &facto, &q in |- *.
    ipso (refl _).
Qed.

End nan. (* Laws.classification.nan *)

Module normal. (* Laws.classification.normal *)

(* Laws.classification.normal.positive *)
Theorem positive
  : forall (x : T),
      classify x = Classification.PositiveNormal
      <-> forsome (m : Nat0.Fast) (e : Bin.Signed)
            (a : Assert (Representation.test.normal m e || Representation.test.subnormal m e)%bool),
            convert.into.representation x = Representation.Finite 0%bit m e a
            /\ Representation.test.normal m e = true.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; simpl in &h; ex &h quodlibet.
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end.
      * exists &m, &e, &a.
        ipso (conjoin (refl (Representation.Finite 0%bit &m &e &a)), &n).
      * ex &h quodlibet.
      * ex &h quodlibet.
      * ex &h quodlibet.
  - intro w.
    match &w with | m w1 end.
    match &w1 with | e w2 end.
    match &w2 with | a w3 end.
    match &w3 with | r n end.
    lemma facto
      : classify &x
        = match Representation.test.normal &m &e with
          | true  => Classification.PositiveNormal
          | false => Classification.PositiveSubnormal
          end.
    {
      simpl classify in |- *.
      leibniz &r in |- *.
      ipso (refl _).
    }
    leibniz &facto, &n in |- *.
    ipso (refl _).
Qed.

(* Laws.classification.normal.negative *)
Theorem negative
  : forall (x : T),
      classify x = Classification.NegativeNormal
      <-> forsome (m : Nat0.Fast) (e : Bin.Signed)
            (a : Assert (Representation.test.normal m e || Representation.test.subnormal m e)%bool),
            convert.into.representation x = Representation.Finite 1%bit m e a
            /\ Representation.test.normal m e = true.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; simpl in &h; ex &h quodlibet.
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end.
      * ex &h quodlibet.
      * exists &m, &e, &a.
        ipso (conjoin (refl (Representation.Finite 1%bit &m &e &a)), &n).
      * ex &h quodlibet.
      * ex &h quodlibet.
  - intro w.
    match &w with | m w1 end.
    match &w1 with | e w2 end.
    match &w2 with | a w3 end.
    match &w3 with | r n end.
    lemma facto
      : classify &x
        = match Representation.test.normal &m &e with
          | true  => Classification.NegativeNormal
          | false => Classification.NegativeSubnormal
          end.
    {
      simpl classify in |- *.
      leibniz &r in |- *.
      ipso (refl _).
    }
    leibniz &facto, &n in |- *.
    ipso (refl _).
Qed.

End normal. (* Laws.classification.normal *)

Module subnormal. (* Laws.classification.subnormal *)

(* Laws.classification.subnormal.positive *)
Theorem positive
  : forall (x : T),
      classify x = Classification.PositiveSubnormal
      <-> forsome (m : Nat0.Fast) (e : Bin.Signed)
            (a : Assert (Representation.test.normal m e || Representation.test.subnormal m e)%bool),
            convert.into.representation x = Representation.Finite 0%bit m e a
            /\ Representation.test.normal m e = false.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; simpl in &h; ex &h quodlibet.
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end.
      * ex &h quodlibet.
      * ex &h quodlibet.
      * exists &m, &e, &a.
        ipso (conjoin (refl (Representation.Finite 0%bit &m &e &a)), &n).
      * ex &h quodlibet.
  - intro w.
    match &w with | m w1 end.
    match &w1 with | e w2 end.
    match &w2 with | a w3 end.
    match &w3 with | r n end.
    lemma facto
      : classify &x
        = match Representation.test.normal &m &e with
          | true  => Classification.PositiveNormal
          | false => Classification.PositiveSubnormal
          end.
    {
      simpl classify in |- *.
      leibniz &r in |- *.
      ipso (refl _).
    }
    leibniz &facto, &n in |- *.
    ipso (refl _).
Qed.

(* Laws.classification.subnormal.negative *)
Theorem negative
  : forall (x : T),
      classify x = Classification.NegativeSubnormal
      <-> forsome (m : Nat0.Fast) (e : Bin.Signed)
            (a : Assert (Representation.test.normal m e || Representation.test.subnormal m e)%bool),
            convert.into.representation x = Representation.Finite 1%bit m e a
            /\ Representation.test.normal m e = false.
Proof.
  intro x.
  divide et impera.
  - intro h.
    simpl classify in &h.
    match (convert.into.representation &x) with | s | s | s p a | s m e a end.
    + match &s with | | end; ex &h quodlibet.
    + match &s with | | end; ex &h quodlibet.
    + match (dichotomy (Representation.test.quiet &p)) with | q | q end;
        leibniz &q in &h; simpl in &h; ex &h quodlibet.
    + match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
        leibniz &n in &h; match &s with | | end.
      * ex &h quodlibet.
      * ex &h quodlibet.
      * ex &h quodlibet.
      * exists &m, &e, &a.
        ipso (conjoin (refl (Representation.Finite 1%bit &m &e &a)), &n).
  - intro w.
    match &w with | m w1 end.
    match &w1 with | e w2 end.
    match &w2 with | a w3 end.
    match &w3 with | r n end.
    lemma facto
      : classify &x
        = match Representation.test.normal &m &e with
          | true  => Classification.NegativeNormal
          | false => Classification.NegativeSubnormal
          end.
    {
      simpl classify in |- *.
      leibniz &r in |- *.
      ipso (refl _).
    }
    leibniz &facto, &n in |- *.
    ipso (refl _).
Qed.

End subnormal. (* Laws.classification.subnormal *)

End classification. (* Laws.classification *)

Module narrowing. (* Laws.narrowing *)

Module rational. (* Laws.narrowing.rational *)

(* Laws.narrowing.rational.failure *)
Theorem failure : forall (x : T), convert.into.rational x = None <-> test.finite x = false.
Proof.
  intro x.
  simpl convert.into.rational, test.finite, classify in |- *.
  match (convert.into.representation &x) with | s | s | s p a | s m e a end.
  - match &s with | | end; divide et impera; intro h; ex &h quodlibet.
  - match &s with | | end; divide et impera; intro h; quod idem est.
  - match (dichotomy (Representation.test.quiet &p)) with | q | q end;
      leibniz &q in |- *; simpl in |- *; divide et impera; intro h; quod idem est.
  - match (dichotomy (Representation.test.normal &m &e)) with | n | n end;
      leibniz &n in |- *; match &s with | | end;
      divide et impera; intro h; ex &h quodlibet.
Qed.

(* Laws.narrowing.rational.finite *)
Theorem finite
  : forall (x : T) (s : Bit) (m : Nat0.Fast) (e : Bin.Signed)
      (a : Assert (Representation.test.normal m e || Representation.test.subnormal m e)%bool),
      convert.into.representation x = Representation.Finite s m e a
      -> convert.into.rational x = Some (exact s m Nat.Fast.Unity e).
Proof.
  intros x s m e a r.
  simpl convert.into.rational, exact in |- *.
  leibniz &r in |- *.
  match &e with | k | | k end.
  - match (Nat.Fast.multiplication.identity (10 ^ &k)%nat_fast) with | _ right end.
    simpl scale, Bin.Signed.negate in |- *.
    leibniz &right in |- *.
    match &m with | | q end; match &s with | | end; ipso (refl _).
  - match &m with | | q end; match &s with | | end; ipso (refl _).
  - simpl scale, Bin.Signed.negate in |- *.
    leibniz
      (Nat0.Fast.multiplication.commutativity
        (Nat0.Fast.Positive (10 ^ &k)%nat_fast) &m)
      in |- *.
    match &s with | | end; ipso (refl _).
Qed.

(* Laws.narrowing.rational.zero *)
Theorem zero
  : forall (x : T) (s : Bit),
      convert.into.representation x = Representation.Zero s
      -> convert.into.rational x = Some Rational.Zero.
Proof.
  intros x s r.
  simpl convert.into.rational in |- *.
  leibniz &r in |- *.
  ipso (refl _).
Qed.

End rational. (* Laws.narrowing.rational *)

End narrowing. (* Laws.narrowing *)

(* Laws.guarding *)
Local Lemma guarding
  : forall {X : Type} (x : X) (b : Bool) (f : Assert b -> X),
      Option.unwrap_or x (Assert.guard b f) = x
      \/ forsome (p : Assert b), Option.unwrap_or x (Assert.guard b f) = f p.
Proof.
  intros X x b f.
  match &b with | | end.
  - ipso (disjoin _, (Exists.introduction I (refl _))).
  - ipso (disjoin (refl _), _).
Qed.

(* The laws both modes satisfy, each stated once for any [f] that is one of
 * them.
 *)
Module rounding. (* Laws.rounding *)

(* Every value [round.representation] gives carries the sign [s]. *)
(* Laws.rounding.representation *)
Local Lemma representation
  : forall (s : Bit) (m : Nat0.Fast) (k : Bin.Signed),
      test.sign.minus (convert.from.representation (round.representation s m k))
      = Bit.convert.into.bool s.
Proof.
  intros s m k.
  simpl test.sign.minus in |- *.
  leibniz (conversion.representation.retraction (round.representation &s &m &k)) in |- *.
  simpl round.representation in |- *.
  let m' :=
    match Nat0.Fast.less_than &m (10 ^ F.precision)%nat_fast with
    | true  => &m
    | false => Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast
    end
    in |- *.
  let k' :=
    match Nat0.Fast.less_than &m (10 ^ F.precision)%nat_fast with
    | true  => &k
    | false => (&k + 1)%b_signed
    end
    in |- *.
  let proof m' := &m'.
  let proof k' := &k'.
  match &m' with | | a end.
  - ipso (refl _).
  - match
      (Bin.Signed.less_than_or_equal_to
        &k' (F.exponent.maximum - F.width.significand.trailing)%b_signed)
      with | | end.
    + match
        (guarding
          (Representation.Infinity &s)
          (Representation.test.normal (Nat0.Fast.Positive &a) &k'
            || Representation.test.subnormal (Nat0.Fast.Positive &a) &k')%bool
          (Representation.Finite &s (Nat0.Fast.Positive &a) &k'))
        with | g | g end.
      * leibniz &g in |- *.
        ipso (refl _).
      * match &g with | p q end.
        leibniz &q in |- *.
        ipso (refl _).
    + ipso (refl _).
Qed.

(* Laws.rounding.signing *)
Local Lemma signing
  : forall (up : Nat0.Fast -> Bool) (s : Bit) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed),
      test.sign.minus (convert.from.representation (round.nearest up s a d e))
      = Bit.convert.into.bool s.
Proof.
  intros up s a d e.
  simpl round.nearest in |- *.
  ipso (rounding.representation &s _ _).
Qed.

(* Laws.rounding.precision *)
Local Lemma precision
  : (F.width.significand.trailing + 1)%b_signed = Bin.Signed.Positive F.precision.
Proof.
  leibniz F.precision.specification, (increment.specification F.width.significand.trailing) in |- *.
  ipso (refl _).
Qed.

(* The quantum is [p] bits below the leading one, or the least exponent
 * above that.
 *)
(* Laws.rounding.quantum *)
Local Lemma quantum
  : forall (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed),
      (round.quantum a d e = (round.exponent a d e - F.width.significand.trailing)%b_signed
        /\ (F.exponent.minimum - F.width.significand.trailing
          <= round.exponent a d e - F.width.significand.trailing)%b_signed)
      \/ (round.quantum a d e = (F.exponent.minimum - F.width.significand.trailing)%b_signed
        /\ (round.exponent a d e - F.width.significand.trailing
          < F.exponent.minimum - F.width.significand.trailing)%b_signed).
Proof.
  intros a d e.
  simpl round.quantum, Ordered.max, Bin.Signed.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
  match
    (Bin.Signed.compare
      (round.exponent &a &d &e - F.width.significand.trailing)%b_signed
      (F.exponent.minimum - F.width.significand.trailing)%b_signed)
    with | | | end |- c.
  - ipso
      (disjoin
        _,
        (conjoin
          (refl _),
          (modus aequans
            (Ordered.comparison.strict.specification (compare := Bin.Signed.compare) _ _), &c))).
  - let proof same
      := modus aequans
        (Ordered.comparison.equality.specification (compare := Bin.Signed.compare) _ _), &c.
    ipso (disjoin (conjoin (refl _), (disjoin (symm &same), _)), _).
  - let proof greater
      := modus aequans
        (Ordered.comparison.strict.transposition.specification (compare := Bin.Signed.compare) _ _),
        &c.
    ipso (disjoin (conjoin (refl _), (disjoin _, &greater)), _).
Qed.

(* At the quantum [k] the value is [x / y * 2^k] with [x / y] below [2^p],
 * and at least [2^(p - 1)] unless [k] is the least exponent.
 *)
(* Laws.rounding.range *)
Local Lemma range
  : forall (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed),
      ((Nat0.Fast.Positive (scale (e - round.quantum a d e)%b_signed) * a)
        < Nat0.Fast.Positive (10 ^ F.precision)%nat_fast
          * Nat0.Fast.Positive
              (scale (Bin.Signed.negate (e - round.quantum a d e)%b_signed) * d)%nat_fast)%nat0_fast
      /\ (round.quantum a d e = (F.exponent.minimum - F.width.significand.trailing)%b_signed
        \/ (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast
            * Nat0.Fast.Positive
                (scale (Bin.Signed.negate (e - round.quantum a d e)%b_signed) * d)%nat_fast
          <= Nat0.Fast.Positive (scale (e - round.quantum a d e)%b_signed) * a)%nat0_fast).
Proof.
  intros a d e.
  match (leading.bounds &a &d &e (round.exponent &a &d &e) (refl _)) with | lower upper end.
  let proof s
    := value.scaling a &d (e - round.quantum &a &d &e)%b_signed (round.quantum &a &d &e).
  leibniz (Bin.Signed.addition.inversion.subtraction &e (round.quantum &a &d &e)) in &s.
  leibniz &s in &lower, &upper.
  let x := (Nat0.Fast.Positive (scale (e - round.quantum &a &d &e)%b_signed) * a)%nat0_fast
    in &lower, &upper |- *.
  let y := (scale (Bin.Signed.negate (e - round.quantum &a &d &e)%b_signed) * &d)%nat_fast
    in &lower, &upper |- *.
  let proof x := &x.
  let proof y := &y.
  match (Nat0.Fast.multiplication.identity &x) with | _ xunit end.
  match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast))
    with | _ punit end.
  match
    (Nat0.Fast.multiplication.identity
      (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast))
    with | _ tunit end.
  match (rounding.quantum &a &d &e) with | normal | subnormal end.
  - match &normal with | k bound end.
    let proof at_e
      := value.scaling
        1%nat0_fast Nat.Fast.Unity F.width.significand.trailing (round.quantum &a &d &e).
    leibniz
      &k,
      (Bin.Signed.addition.commutativity
        F.width.significand.trailing
        (round.exponent &a &d &e - F.width.significand.trailing)%b_signed),
      (Bin.Signed.addition.inversion.subtraction
        (round.exponent &a &d &e) F.width.significand.trailing)
      in &at_e.
    lemma sum
      : (F.precision + (round.exponent &a &d &e - F.width.significand.trailing))%b_signed
        = (round.exponent &a &d &e + 1)%b_signed.
    {
      leibniz
        (Bin.Signed.addition.commutativity
          F.precision (round.exponent &a &d &e - F.width.significand.trailing)%b_signed),
        <- rounding.precision,
        <- (Bin.Signed.addition.associativity
          (round.exponent &a &d &e - F.width.significand.trailing)%b_signed
          F.width.significand.trailing 1%b_signed),
        (Bin.Signed.addition.inversion.subtraction
          (round.exponent &a &d &e) F.width.significand.trailing)
        in |- *.
      quod idem est.
    }
    let proof at_e1
      := value.scaling 1%nat0_fast Nat.Fast.Unity F.precision (round.quantum &a &d &e).
    leibniz &k, &sum in &at_e1.
    leibniz &k in &lower, &upper |- *.
    leibniz &at_e in &lower.
    leibniz &at_e1 in &upper.
    divide et impera.
    + let proof u
        : (&x * Nat0.Fast.Positive Nat.Fast.Unity
          < (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast * 1%nat0_fast)
            * Nat0.Fast.Positive &y)%nat0_fast
        := modus aequans (value.order _ _ _ _ _), &upper.
      leibniz &xunit, &punit in &u.
      ipso &u.
    + simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in &lower.
      simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
      match &lower with | same | below end.
      * let proof l
          : ((Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast * 1%nat0_fast)
              * Nat0.Fast.Positive &y
            = &x * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast
          := modus aequans (value.equality _ _ _ _ _), &same.
        leibniz &xunit, &tunit in &l.
        ipso (disjoin _, (disjoin &l, _)).
      * let proof l
          : ((Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast * 1%nat0_fast)
              * Nat0.Fast.Positive &y
            < &x * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast
          := modus aequans (value.order _ _ _ _ _), &below.
        leibniz &xunit, &tunit in &l.
        ipso (disjoin _, (disjoin _, &l)).
  - match &subnormal with | k bound end.
    divide et impera.
    + let proof step
        := modus aequans
          (Bin.Signed.order.increment.specification
            (round.exponent &a &d &e - F.width.significand.trailing)%b_signed
            (F.exponent.minimum - F.width.significand.trailing)%b_signed),
          &bound.
      let proof shifted
        := Bin.Signed.addition.order.monotonicity F.width.significand.trailing _ _ &step.
      leibniz
        <- (Bin.Signed.addition.associativity
          F.width.significand.trailing
          (round.exponent &a &d &e - F.width.significand.trailing)%b_signed
          (Bin.Signed.Positive Nat.Fast.Unity)),
        (Bin.Signed.addition.commutativity
          F.width.significand.trailing
          (round.exponent &a &d &e - F.width.significand.trailing)%b_signed),
        (Bin.Signed.addition.inversion.subtraction
          (round.exponent &a &d &e) F.width.significand.trailing),
        <- &k
        in &shifted.
      let proof rising := value.monotonicity _ _ &shifted.
      let proof at_k
        := value.scaling
          1%nat0_fast Nat.Fast.Unity F.width.significand.trailing (round.quantum &a &d &e).
      leibniz &at_k in &rising.
      let proof below := Closure.Reflexive.right.absorption &upper &rising.
      let proof u
        : (&x * Nat0.Fast.Positive Nat.Fast.Unity
          < (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast * 1%nat0_fast)
            * Nat0.Fast.Positive &y)%nat0_fast
        := modus aequans (value.order _ _ _ _ _), &below.
      leibniz &xunit, &tunit in &u.
      lemma twice
        : (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast
          < Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)%nat0_fast.
      {
        leibniz F.precision.specification, (length.doubling F.width.significand.trailing) in |- *.
        simpl Nat0.Fast.LessThan in |- *.
        exists (10 ^ F.width.significand.trailing)%nat_fast.
        let proof two := doubling (10 ^ F.width.significand.trailing)%nat_fast.
        ipso (congru Nat0.Fast.Positive, &two).
      }
      let proof wider
        := Nat0.Fast.multiplication.left.order.strict.monotonicity
          (Nat0.Fast.Positive &y) _ _ (positive.order &y) &twice.
      leibniz
        (Nat0.Fast.multiplication.commutativity
          (Nat0.Fast.Positive &y)
          (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)),
        (Nat0.Fast.multiplication.commutativity
          (Nat0.Fast.Positive &y) (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast))
        in &wider.
      ipso (Nat0.Fast.order.strict.transitivity &u &wider).
    + ipso (disjoin &k, _).
Qed.

(* [2^p] is twice [2^(p - 1)]. *)
(* Laws.rounding.binade *)
Local Lemma binade
  : (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast
    = Nat0.Fast.Positive 10%nat_fast
      * Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast.
Proof.
  leibniz F.precision.specification, (length.doubling F.width.significand.trailing) in |- *.
  ipso (refl _).
Qed.

(* The least exponent is at most the largest. *)
(* Laws.rounding.span *)
Local Lemma span
  : (F.exponent.minimum - F.width.significand.trailing
    <= F.exponent.maximum - F.width.significand.trailing)%b_signed.
Proof.
  lemma order : (F.exponent.minimum <= F.exponent.maximum)%b_signed.
  {
    leibniz F.exponent.minimum.specification, F.exponent.maximum.specification in |- *.
    simpl Bin.Signed.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
    match
      (Ordered.order.strict.trichotomy (compare := Bin.Signed.compare) (1 - F.bias)%b_signed F.bias)
      with | less | rest end.
    - ipso (disjoin _, &less).
    - match &rest with | same | greater end.
      + ipso (disjoin &same, _).
      + let proof g := Bin.Signed.addition.order.strict.monotonicity F.bias _ _ &greater.
        leibniz
          (Bin.Signed.addition.commutativity F.bias (1 - F.bias)%b_signed),
          (Bin.Signed.addition.inversion.subtraction 1%b_signed F.bias)
          in &g.
        let proof one
          : (Nat0.Fast.Positive Nat.Fast.Unity
            <= Nat0.Fast.Positive (F.bias + F.bias)%nat_fast)%nat0_fast
          := Nat0.Fast.order.succession _ _ (positive.order (F.bias + F.bias)%nat_fast).
        simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in &one.
        match &one with | equal | below end.
        * let proof e
            : Bin.Signed.convert.from.nat0.fast (Nat0.Fast.Positive Nat.Fast.Unity)
              = Bin.Signed.convert.from.nat0.fast (Nat0.Fast.Positive (F.bias + F.bias)%nat_fast)
            := congru Bin.Signed.convert.from.nat0.fast, &equal.
          let proof e' : 1%b_signed = (F.bias + F.bias)%b_signed := &e.
          leibniz <- &e' in &g.
          ex (Bin.Signed.order.strict.irreflexivity _ &g) quodlibet.
        * let proof b
            : (1 < F.bias + F.bias)%b_signed
            := modus aequans (Bin.Signed.order.embedding.preservation _ _), &below.
          ex (Bin.Signed.order.strict.irreflexivity _ (Bin.Signed.order.strict.transitivity &g &b))
            quodlibet.
  }
  simpl Bin.Signed.LessThanOrEqualTo, Closure.Reflexive.T in &order |- *.
  match &order with | same | less end.
  - leibniz &same in |- *.
    ipso (disjoin (refl _), _).
  - ipso (disjoin _, (Bin.Signed.order.subtraction.left.monotonicity _ _ _ &less)).
Qed.

(* What the assertion of a finite representation says of its significand
 * and exponent.
 *)
(* Laws.rounding.unpacking *)
Local Lemma unpacking
  : forall (m : Nat0.Fast) (e : Bin.Signed),
      Assert (Representation.test.normal m e || Representation.test.subnormal m e)%bool
      -> (0 < m)%nat0_fast
        /\ (m < Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)%nat0_fast
        /\ (F.exponent.minimum - F.width.significand.trailing <= e)%b_signed
        /\ (e <= F.exponent.maximum - F.width.significand.trailing)%b_signed
        /\ ((Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast <= m)%nat0_fast
          \/ e = (F.exponent.minimum - F.width.significand.trailing)%b_signed).
Proof.
  intros m e h.
  modus aequans (Assert.disjunction _ _), &h |- cases.
  lemma below
    : (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast
      < Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)%nat0_fast.
  {
    leibniz rounding.binade in |- *.
    simpl Nat0.Fast.LessThan in |- *.
    exists (10 ^ F.width.significand.trailing)%nat_fast.
    let proof two := doubling (10 ^ F.width.significand.trailing)%nat_fast.
    ipso (congru Nat0.Fast.Positive, &two).
  }
  match &cases with | normal | subnormal end.
  - simpl Representation.test.normal in &normal.
    modus aequans (Assert.conjunction _ _), &normal |- n1.
    match &n1 with | n2 top end.
    modus aequans (Assert.conjunction _ _), &n2 |- n3.
    match &n3 with | n4 bottom end.
    modus aequans (Assert.conjunction _ _), &n4 |- n5.
    match &n5 with | wide narrow end.
    modus aequans (Assert.specification _), &wide |- wide'.
    modus aequans (Assert.specification _), &narrow |- narrow'.
    modus aequans (Assert.specification _), &bottom |- bottom'.
    modus aequans (Assert.specification _), &top |- top'.
    modus aequans (Ordered.order.reflection (compare := Nat0.Fast.compare) _ _), &wide' |- w.
    modus aequans
      (Ordered.order.strict.reflection (compare := Nat0.Fast.compare) _ _), &narrow' |- n.
    modus aequans (Ordered.order.reflection (compare := Bin.Signed.compare) _ _), &bottom' |- b.
    modus aequans (Ordered.order.reflection (compare := Bin.Signed.compare) _ _), &top' |- t.
    ipso
      (conjoin
        (Closure.Reflexive.right.absorption (positive.order _) &w),
        (conjoin &n, (conjoin &b, (conjoin &t, (disjoin &w, _))))).
  - simpl Representation.test.subnormal in &subnormal.
    modus aequans (Assert.conjunction _ _), &subnormal |- s1.
    match &s1 with | s2 same end.
    modus aequans (Assert.conjunction _ _), &s2 |- s3.
    match &s3 with | positive narrow end.
    modus aequans (Assert.specification _), &positive |- positive'.
    modus aequans (Assert.specification _), &narrow |- narrow'.
    modus aequans (Assert.specification _), &same |- same'.
    modus aequans
      (Ordered.order.strict.reflection (compare := Nat0.Fast.compare) _ _), &positive' |- p.
    modus aequans
      (Ordered.order.strict.reflection (compare := Nat0.Fast.compare) _ _), &narrow' |- n.
    modus aequans
      (Ordered.comparison.equality.reflection (compare := Bin.Signed.compare) _ _), &same' |- q.
    leibniz &q in |- *.
    ipso
      (conjoin
        &p,
        (conjoin
          (Nat0.Fast.order.strict.transitivity &n &below),
          (conjoin
            (Closure.Reflexive.reflexivity _),
            (conjoin rounding.span, (disjoin _, (refl _)))))).
Qed.

(* The quantum is never below the least exponent. *)
(* Laws.rounding.floor *)
Local Lemma floor
  : forall (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed),
      (F.exponent.minimum - F.width.significand.trailing <= round.quantum a d e)%b_signed.
Proof.
  intros a d e.
  match (rounding.quantum &a &d &e) with | normal | subnormal end.
  - match &normal with | k bound end.
    leibniz &k in |- *.
    ipso &bound.
  - match &subnormal with | k _ end.
    leibniz &k in |- *.
    ipso (Closure.Reflexive.reflexivity _).
Qed.

(* A significand and exponent that pass the test are encoded as they are. *)
(* Laws.rounding.encoding *)
Local Lemma encoding
  : forall (s : Bit) (m : Nat0.Fast) (k : Bin.Signed)
      (h : Assert (Representation.test.normal m k || Representation.test.subnormal m k)%bool),
      round.representation s m k = Representation.Finite s m k h.
Proof.
  intros s m k h.
  match (rounding.unpacking &m &k &h) with | positive rest end.
  match &rest with | narrow rest1 end.
  match &rest1 with | _ rest2 end.
  match &rest2 with | top _ end.
  let proof lt
    := modus aequans
      (Ordered.order.strict.reflection (compare := Nat0.Fast.compare)
        &m (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)),
      &narrow.
  let proof le
    := modus aequans
      (Ordered.order.reflection (compare := Bin.Signed.compare)
        &k (F.exponent.maximum - F.width.significand.trailing)%b_signed),
      &top.
  lemma unfolded
    : round.representation &s &m &k
      = match &m with
        | Nat0.Fast.Zero       => Representation.Zero &s
        | Nat0.Fast.Positive _ =>
            match
              Bin.Signed.less_than_or_equal_to
                &k (F.exponent.maximum - F.width.significand.trailing)%b_signed
            with
            | true  =>
                Option.unwrap_or (Representation.Infinity &s)
                  (Assert.guard
                    (Representation.test.normal &m &k || Representation.test.subnormal &m &k)%bool
                    (Representation.Finite &s &m &k))
            | false => Representation.Infinity &s
            end
        end.
  {
    simpl round.representation in |- *.
    leibniz &lt in |- *.
    ipso (refl _).
  }
  leibniz &unfolded, &le in |- *.
  match &m with | | mm end.
  - ex (Nat0.Fast.order.strict.irreflexivity _ &positive) quodlibet.
  - leibniz
      (Assert.guarding.evaluation _ (Representation.Finite &s (Nat0.Fast.Positive &mm) &k) &h)
      in |- *.
    ipso (refl _).
Qed.

(* A positive significand past the largest exponent is an infinity, carried
 * or not.
 *)
(* Laws.rounding.infinity *)
Local Lemma infinity
  : forall (s : Bit) (m : Nat0.Fast) (k : Bin.Signed),
      (0 < m)%nat0_fast
      -> (F.exponent.maximum - F.width.significand.trailing <= k)%b_signed
      -> (m = Nat0.Fast.Positive (10 ^ F.precision)%nat_fast
        \/ (F.exponent.maximum - F.width.significand.trailing < k)%b_signed)
      -> round.representation s m k = Representation.Infinity s.
Proof.
  intros s m k p h c.
  match (Nat0.Fast.less_than &m (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast))
    with | | end |- lt.
  - match &m with | | mm end.
    + ex (Nat0.Fast.order.strict.irreflexivity _ &p) quodlibet.
    + lemma unfolded
        : round.representation &s (Nat0.Fast.Positive &mm) &k
          = match
              Bin.Signed.less_than_or_equal_to
                &k (F.exponent.maximum - F.width.significand.trailing)%b_signed
            with
            | true  =>
                Option.unwrap_or (Representation.Infinity &s)
                  (Assert.guard
                    (Representation.test.normal (Nat0.Fast.Positive &mm) &k
                      || Representation.test.subnormal (Nat0.Fast.Positive &mm) &k)%bool
                    (Representation.Finite &s (Nat0.Fast.Positive &mm) &k))
            | false => Representation.Infinity &s
            end.
      {
        simpl round.representation in |- *.
        leibniz &lt in |- *.
        ipso (refl _).
      }
      match &c with | equal | above end.
      * leibniz &equal in &lt.
        let proof l
          := modus aequans
            (Ordered.order.strict.reflection (compare := Nat0.Fast.compare) _ _), &lt.
        ex (Nat0.Fast.order.strict.irreflexivity _ &l) quodlibet.
      * let proof le
          := modus aequans
            (Ordered.order.refutation (compare := Bin.Signed.compare)
              &k (F.exponent.maximum - F.width.significand.trailing)%b_signed),
            &above.
        leibniz &unfolded, &le in |- *.
        ipso (refl _).
  - lemma unfolded
      : round.representation &s &m &k
        = match
            Bin.Signed.less_than_or_equal_to
              (&k + 1)%b_signed (F.exponent.maximum - F.width.significand.trailing)%b_signed
          with
          | true  =>
              Option.unwrap_or (Representation.Infinity &s)
                (Assert.guard
                  (Representation.test.normal
                    (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                    (&k + 1)%b_signed
                    || Representation.test.subnormal
                      (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                      (&k + 1)%b_signed)%bool
                  (Representation.Finite
                    &s (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                    (&k + 1)%b_signed))
          | false => Representation.Infinity &s
          end.
    {
      simpl round.representation in |- *.
      leibniz &lt in |- *.
      ipso (refl _).
    }
    let proof next
      := Closure.Reflexive.left.absorption &h (Bin.Signed.order.increment.extensivity &k).
    let proof le
      := modus aequans
        (Ordered.order.refutation (compare := Bin.Signed.compare)
          (&k + 1)%b_signed (F.exponent.maximum - F.width.significand.trailing)%b_signed),
        &next.
    leibniz &unfolded, &le in |- *.
    ipso (refl _).
Qed.

(* The exponent [emax - p] of the threshold is one below the largest
 * exponent of a least significant bit.
 *)
(* Laws.rounding.halfway *)
Local Lemma halfway
  : (F.exponent.maximum - F.precision)%b_signed
    = (Bin.Signed.negate 1 + (F.exponent.maximum - F.width.significand.trailing))%b_signed.
Proof.
  leibniz
    <- rounding.precision,
    (Bin.Signed.subtraction.specification
      F.exponent.maximum (F.width.significand.trailing + 1)%b_signed),
    (Bin.Signed.negation.additivity F.width.significand.trailing 1%b_signed),
    <- (Bin.Signed.addition.associativity
      F.exponent.maximum (Bin.Signed.negate F.width.significand.trailing)
      (Bin.Signed.negate 1%b_signed)),
    (Bin.Signed.addition.commutativity
      (F.exponent.maximum + Bin.Signed.negate F.width.significand.trailing)%b_signed
      (Bin.Signed.negate 1%b_signed)),
    <- (Bin.Signed.subtraction.specification F.exponent.maximum F.width.significand.trailing)
    in |- *.
  quod idem est.
Qed.

(* The numerator [2^(p + 1) - 1] of the threshold, one below [2 * 2^p] and
 * at least [2^p].
 *)
(* Laws.rounding.threshold *)
Local Lemma threshold
  : (1%nat0_fast
      + Nat0.Fast.saturating_sub (Nat0.Fast.Positive ((10 ^ F.precision) :: 0)%nat_fast) 1%nat0_fast
    = Nat0.Fast.Positive 10%nat_fast * Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)%nat0_fast
    /\ (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast
      <= Nat0.Fast.saturating_sub
          (Nat0.Fast.Positive ((10 ^ F.precision) :: 0)%nat_fast) 1%nat0_fast)%nat0_fast.
Proof.
  let proof one
    : (1%nat0_fast <= Nat0.Fast.Positive ((10 ^ F.precision) :: 0)%nat_fast)%nat0_fast
    := Nat0.Fast.order.succession _ _ (positive.order ((10 ^ F.precision) :: 0)%nat_fast).
  let proof whole := Nat0.Fast.subtraction.saturating.specification &one.
  divide et impera.
  - ipso &whole.
  - let proof low
      : (1%nat0_fast <= Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)%nat0_fast
      := Nat0.Fast.order.succession _ _ (positive.order (10 ^ F.precision)%nat_fast).
    let proof sum
      := Nat0.Fast.addition.order.accumulation _ _ _ _
        &low (Closure.Reflexive.reflexivity (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)).
    let proof two
      : (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast
          + Nat0.Fast.Positive (10 ^ F.precision)%nat_fast
        = Nat0.Fast.Positive ((10 ^ F.precision) :: 0)%nat_fast)%nat0_fast
      := congru Nat0.Fast.Positive, (doubling (10 ^ F.precision)%nat_fast).
    leibniz &two, <- &whole in &sum.
    ipso (Nat0.Fast.addition.order.cancellation _ _ _ &sum).
Qed.

(* Twice a number is the number added to itself. *)
(* Laws.rounding.twice *)
Local Lemma twice
  : forall (n : Nat0.Fast), (Nat0.Fast.Positive 10%nat_fast * n = n + n)%nat0_fast.
Proof.
  intro n.
  match &n with | | q end.
  - ipso (refl _).
  - let proof two := congru Nat0.Fast.Positive, (doubling &q).
    ipso (symm &two).
Qed.

(* A value at or past the threshold [(2^(p + 1) - 1) * 2^(emax - p)] rounds
 * to the infinity of its sign, at a tie rule that goes up from [2^p - 1].
 *)
(* Laws.rounding.saturation *)
Local Lemma saturation
  : forall (up : Nat0.Fast -> Bool),
      (forall (q : Nat0.Fast),
        (++ q)%nat0_fast = Nat0.Fast.Positive (10 ^ F.precision)%nat_fast -> up q = true)
      -> forall (s : Bit) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed),
            (exact 0%bit
              (Nat0.Fast.saturating_sub
                (Nat0.Fast.Positive ((10 ^ F.precision) :: 0)%nat_fast) 1%nat0_fast)
              Nat.Fast.Unity (F.exponent.maximum - F.precision)%b_signed
            <= exact 0%bit a d e)%q
            -> round.nearest up s a d e = Representation.Infinity s.
Proof.
  intros up tie s a d e h.
  simpl round.nearest in |- *.
  match (rounding.range &a &d &e) with | upper lower end.
  let proof floor := rounding.floor &a &d &e.
  let proof sa
    := value.scaling a &d (e - round.quantum &a &d &e)%b_signed (round.quantum &a &d &e).
  leibniz (Bin.Signed.addition.inversion.subtraction &e (round.quantum &a &d &e)) in &sa.
  leibniz &sa in &h.
  let k := round.quantum &a &d &e in &upper, &lower, &floor, &h |- *.
  let proof k := &k.
  simpl round.quotient, round.division in |- *.
  let x := (scale (&e - &k)%b_signed * &a)%nat_fast in |- *.
  let y := (scale (Bin.Signed.negate (&e - &k)%b_signed) * &d)%nat_fast in |- *.
  let proof upper
    : (Nat0.Fast.Positive &x
      < Nat0.Fast.Positive (10 ^ F.precision)%nat_fast * Nat0.Fast.Positive &y)%nat0_fast
    := &upper.
  let proof lower
    : &k = (F.exponent.minimum - F.width.significand.trailing)%b_signed
      \/ (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast * Nat0.Fast.Positive &y
        <= Nat0.Fast.Positive &x)%nat0_fast
    := &lower.
  let proof h
    : (exact 0%bit
        (Nat0.Fast.saturating_sub
          (Nat0.Fast.Positive ((10 ^ F.precision) :: 0)%nat_fast) 1%nat0_fast)
        Nat.Fast.Unity (F.exponent.maximum - F.precision)%b_signed
      <= exact 0%bit (Nat0.Fast.Positive &x) &y &k)%q
    := &h.
  let proof x := &x.
  let proof y := &y.
  let T :=
    Nat0.Fast.saturating_sub (Nat0.Fast.Positive ((10 ^ F.precision) :: 0)%nat_fast) 1%nat0_fast
    in &h.
  match rounding.threshold with | succeeded wide end.
  let &T in &succeeded, &wide.
  let proof T := &T.
  match (Nat0.Fast.division.specification (Nat0.Fast.Positive &x) &y) with | whole small end.
  let q := (Nat0.Fast.Positive &x /. &y)%nat0_fast in &whole |- *.
  let rr := (Nat0.Fast.Positive &x %. &y)%nat0_fast in &whole, &small |- *.
  match
    (Ordered.order.strict.trichotomy (compare := Bin.Signed.compare)
      &k (F.exponent.maximum - F.width.significand.trailing)%b_signed)
    with | before | rest end.
  - lemma below : (&k <= F.exponent.maximum - F.precision)%b_signed.
    {
      let proof step
        := modus aequans
          (Bin.Signed.order.increment.specification
            &k (F.exponent.maximum - F.width.significand.trailing)%b_signed),
          &before.
      let proof shifted
        := Bin.Signed.addition.order.monotonicity (Bin.Signed.negate 1%b_signed) _ _ &step.
      leibniz
        (Bin.Signed.addition.commutativity &k (Bin.Signed.Positive Nat.Fast.Unity)),
        <- (Bin.Signed.addition.associativity
          (Bin.Signed.negate 1%b_signed) (Bin.Signed.Positive Nat.Fast.Unity) &k),
        (Bin.Signed.addition.left.inverse (Bin.Signed.Positive Nat.Fast.Unity)),
        (Bin.Signed.addition.left.identity &k),
        <- rounding.halfway
        in &shifted.
      ipso &shifted.
    }
    let proof j := subtraction.nonnegativity _ _ &below.
    let proof th
      := value.scaling
        &T Nat.Fast.Unity ((F.exponent.maximum - F.precision) - &k)%b_signed &k.
    leibniz
      (Bin.Signed.addition.inversion.subtraction (F.exponent.maximum - F.precision)%b_signed &k),
      (scaling.negation _ &j)
      in &th.
    leibniz &th in &h.
    let proof one
      : (Nat0.Fast.Positive Nat.Fast.Unity
        <= Nat0.Fast.Positive (scale ((F.exponent.maximum - F.precision) - &k)%b_signed))%nat0_fast
      := Nat0.Fast.order.succession _ _
        (positive.order (scale ((F.exponent.maximum - F.precision) - &k)%b_signed)).
    let proof grown
      := Nat0.Fast.multiplication.left.order.monotonicity &T _ _ &one.
    match (Nat0.Fast.multiplication.identity &T) with | _ tunit end.
    leibniz
      &tunit,
      (Nat0.Fast.multiplication.commutativity
        &T (Nat0.Fast.Positive (scale ((F.exponent.maximum - F.precision) - &k)%b_signed)))
      in &grown.
    let proof chain
      := Closure.Reflexive.transitivity _ _ _
        (Nat0.Fast.multiplication.left.order.monotonicity (Nat0.Fast.Positive &y) _ _ &wide)
        (Nat0.Fast.multiplication.left.order.monotonicity (Nat0.Fast.Positive &y) _ _ &grown).
    leibniz
      (Nat0.Fast.multiplication.commutativity
        (Nat0.Fast.Positive &y) (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)),
      (Nat0.Fast.multiplication.commutativity
        (Nat0.Fast.Positive &y)
        (Nat0.Fast.Positive (scale ((F.exponent.maximum - F.precision) - &k)%b_signed)
          * &T)%nat0_fast)
      in &chain.
    let proof past := Closure.Reflexive.right.absorption &upper &chain.
    match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive &x)) with | _ xunit end.
    simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in &h.
    match &h with | same | less end.
    + let proof l
        : ((Nat0.Fast.Positive (scale ((F.exponent.maximum - F.precision) - &k)%b_signed) * &T)
            * Nat0.Fast.Positive &y
          = Nat0.Fast.Positive &x * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast
        := modus aequans (value.equality _ _ _ _ _), &same.
      leibniz &xunit in &l.
      leibniz &l in &past.
      ex (Nat0.Fast.order.strict.irreflexivity _ &past) quodlibet.
    + let proof l
        : ((Nat0.Fast.Positive (scale ((F.exponent.maximum - F.precision) - &k)%b_signed) * &T)
            * Nat0.Fast.Positive &y
          < Nat0.Fast.Positive &x * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast
        := modus aequans (value.order _ _ _ _ _), &less.
      leibniz &xunit in &l.
      ex
        (Nat0.Fast.order.strict.irreflexivity _ (Nat0.Fast.order.strict.transitivity &past &l))
        quodlibet.
  - match &rest with | same | after end.
    + lemma top : (F.exponent.maximum - F.width.significand.trailing <= &k)%b_signed.
      {
        leibniz &same in |- *.
        ipso (Closure.Reflexive.reflexivity _).
      }
      leibniz rounding.halfway, <- &same in &h.
      let proof th := value.scaling &T Nat.Fast.Unity (Bin.Signed.negate 1%b_signed) &k.
      leibniz &th in &h.
      match (Nat0.Fast.multiplication.identity &T) with | tleft _ end.
      lemma hB
        : (&T * Nat0.Fast.Positive &y
          <= Nat0.Fast.Positive &x * Nat0.Fast.Positive 10%nat_fast)%nat0_fast.
      {
        simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in &h.
        simpl Nat0.Fast.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
        match &h with | equal | less end.
        - let proof l
            : ((Nat0.Fast.Positive Nat.Fast.Unity * &T) * Nat0.Fast.Positive &y
              = Nat0.Fast.Positive &x * Nat0.Fast.Positive 10%nat_fast)%nat0_fast
            := modus aequans (value.equality _ _ _ _ _), &equal.
          leibniz &tleft in &l.
          ipso (disjoin &l, _).
        - let proof l
            : ((Nat0.Fast.Positive Nat.Fast.Unity * &T) * Nat0.Fast.Positive &y
              < Nat0.Fast.Positive &x * Nat0.Fast.Positive 10%nat_fast)%nat0_fast
            := modus aequans (value.order _ _ _ _ _), &less.
          leibniz &tleft in &l.
          ipso (disjoin _, &l).
      }
      let proof extended
        := Nat0.Fast.addition.right.order.extensivity &rr (&q * Nat0.Fast.Positive &y)%nat0_fast.
      leibniz (Nat0.Fast.addition.commutativity &rr (&q * Nat0.Fast.Positive &y)%nat0_fast), &whole
        in &extended.
      let proof qlow := Closure.Reflexive.left.absorption &extended &upper.
      leibniz
        (Nat0.Fast.multiplication.commutativity &q (Nat0.Fast.Positive &y)),
        (Nat0.Fast.multiplication.commutativity
          (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast) (Nat0.Fast.Positive &y))
        in &qlow.
      let proof qlt := multiplication.left.order.strict.cancellation _ _ _ &qlow.
      lemma stepped
        : ((++ &q) * Nat0.Fast.Positive &y
          = &q * Nat0.Fast.Positive &y + Nat0.Fast.Positive &y)%nat0_fast.
      {
        match (Nat0.Fast.multiplication.distributivity.over.addition
          (Nat0.Fast.Positive &y) &q (Nat0.Fast.Positive Nat.Fast.Unity)) with | _ right end.
        match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive &y)) with | yleft _ end.
        leibniz (increment.extension &q), &right, &yleft in |- *.
        quod idem est.
      }
      let proof shy
        := Nat0.Fast.addition.order.strict.monotonicity
          (&q * Nat0.Fast.Positive &y)%nat0_fast &rr
          (&q * Nat0.Fast.Positive &y)%nat0_fast (Nat0.Fast.Positive &y)
          (Closure.Reflexive.reflexivity _) &small.
      leibniz &whole, <- &stepped in &shy.
      let proof doubled
        := Nat0.Fast.multiplication.left.order.strict.monotonicity
          (Nat0.Fast.Positive 10%nat_fast) _ _ (positive.order 10%nat_fast) &shy.
      leibniz
        <- (Nat0.Fast.multiplication.associativity
          (Nat0.Fast.Positive 10%nat_fast) (++ &q)%nat0_fast (Nat0.Fast.Positive &y))
        in &doubled.
      let proof hB' := &hB.
      leibniz
        (Nat0.Fast.multiplication.commutativity
          (Nat0.Fast.Positive &x) (Nat0.Fast.Positive 10%nat_fast))
        in &hB'.
      let proof tq := Closure.Reflexive.left.absorption &hB' &doubled.
      leibniz
        (Nat0.Fast.multiplication.commutativity &T (Nat0.Fast.Positive &y)),
        (Nat0.Fast.multiplication.commutativity
          (Nat0.Fast.Positive 10%nat_fast * (++ &q))%nat0_fast (Nat0.Fast.Positive &y))
        in &tq.
      let proof tlt := multiplication.left.order.strict.cancellation _ _ _ &tq.
      let proof tsucc := Nat0.Fast.order.succession _ _ &tlt.
      leibniz (Nat0.Fast.addition.commutativity &T (Nat0.Fast.Positive Nat.Fast.Unity)), &succeeded
        in &tsucc.
      let proof plow
        := multiplication.left.order.cancellation _ _ _ (positive.order 10%nat_fast) &tsucc.
      let proof phigh := Nat0.Fast.order.succession _ _ &qlt.
      leibniz <- (increment.extension &q) in &phigh.
      let proof carry := Closure.Reflexive.antisymmetry _ _ &phigh &plow.
      lemma tvalue
        : &T = (Nat0.Fast.Positive 10%nat_fast * &q + Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
      {
        lemma ones
          : (Nat0.Fast.Positive 10%nat_fast * &q + Nat0.Fast.Positive 10%nat_fast
            = (Nat0.Fast.Positive 10%nat_fast * &q + Nat0.Fast.Positive Nat.Fast.Unity)
              + Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast.
        {
          leibniz
            (Nat0.Fast.addition.associativity
              (Nat0.Fast.Positive 10%nat_fast * &q)%nat0_fast
              (Nat0.Fast.Positive Nat.Fast.Unity) (Nat0.Fast.Positive Nat.Fast.Unity))
            in |- *.
          ipso (refl _).
        }
        let proof s1 := &succeeded.
        match
          (Nat0.Fast.multiplication.distributivity.over.addition
            (Nat0.Fast.Positive 10%nat_fast) &q (Nat0.Fast.Positive Nat.Fast.Unity))
          with | left _ end.
        match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive 10%nat_fast))
          with | _ tright end.
        leibniz <- &carry, (increment.extension &q), &left, &tright, &ones in &s1.
        leibniz
          (Nat0.Fast.addition.commutativity
            (Nat0.Fast.Positive 10%nat_fast * &q + Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast
            (Nat0.Fast.Positive Nat.Fast.Unity))
          in &s1.
        match (Nat0.Fast.addition.cancellativity (Nat0.Fast.Positive Nat.Fast.Unity) &T
          (Nat0.Fast.Positive 10%nat_fast * &q + Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast)
          with | cancel _ end.
        ipso (&cancel &s1).
      }
      lemma remainder : (Nat0.Fast.Positive &y <= &rr + &rr)%nat0_fast.
      {
        let proof hB'' := &hB'.
        match (Nat0.Fast.multiplication.distributivity.over.addition
          (Nat0.Fast.Positive &y) (Nat0.Fast.Positive 10%nat_fast * &q)%nat0_fast
          (Nat0.Fast.Positive Nat.Fast.Unity)) with | _ right end.
        match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive &y)) with | yleft _ end.
        match
          (Nat0.Fast.multiplication.distributivity.over.addition
            (Nat0.Fast.Positive 10%nat_fast) (&q * Nat0.Fast.Positive &y)%nat0_fast &rr)
          with | left _ end.
        leibniz
          &tvalue, &right, &yleft, <- &whole, &left,
          (Nat0.Fast.multiplication.associativity
            (Nat0.Fast.Positive 10%nat_fast) &q (Nat0.Fast.Positive &y)),
          (rounding.twice &rr)
          in &hB''.
        ipso (Nat0.Fast.addition.order.cancellation _ _ _ &hB'').
      }
      match (Nat0.Fast.compare (&rr + &rr)%nat0_fast (Nat0.Fast.Positive &y)) with | | | end |- c.
      * let proof l
          := modus aequans
            (Ordered.comparison.strict.specification (compare := Nat0.Fast.compare) _ _), &c.
        ex
          (Nat0.Fast.order.strict.irreflexivity _ (Closure.Reflexive.left.absorption &remainder &l))
          quodlibet.
      * leibniz (&tie &q &carry), &carry in |- *.
        ipso
          (rounding.infinity &s (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast) &k
            (positive.order _) &top (disjoin (refl _), _)).
      * leibniz &carry in |- *.
        ipso
          (rounding.infinity &s (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast) &k
            (positive.order _) &top (disjoin (refl _), _)).
    + let proof past := Closure.Reflexive.left.absorption rounding.span &after.
      match &lower with | least | low end.
      * leibniz &least in &past.
        ex (Bin.Signed.order.strict.irreflexivity _ &past) quodlibet.
      * let proof qbound
          := modus aequans (Nat0.Fast.division.characterization _ (Nat0.Fast.Positive &x) &y), &low.
        let proof qpos
          := Closure.Reflexive.right.absorption
            (positive.order (10 ^ F.width.significand.trailing)%nat_fast) &qbound.
        let proof top := Closure.Reflexive.inclusion _ _ &after.
        match (Nat0.Fast.compare (&rr + &rr)%nat0_fast (Nat0.Fast.Positive &y)) with | | | end.
        --  ipso (rounding.infinity &s &q &k &qpos &top (disjoin _, &after)).
        --  match (&up &q) with | | end.
            ++  ipso
                  (rounding.infinity &s (++ &q)%nat0_fast &k (increment.positivity &q) &top
                    (disjoin _, &after)).
            ++  ipso (rounding.infinity &s &q &k &qpos &top (disjoin _, &after)).
        --  ipso
              (rounding.infinity &s (++ &q)%nat0_fast &k (increment.positivity &q) &top
                (disjoin _, &after)).
Qed.

(* The integer [2^p - 1] below [2^p] is odd, so the rule of [ties.even] goes
 * up from it.
 *)
(* Laws.rounding.oddness *)
Local Lemma oddness
  : forall (q : Nat0.Fast),
      (++ q)%nat0_fast = Nat0.Fast.Positive (10 ^ F.precision)%nat_fast
      -> (fun (q : Nat0.Fast) .
            match q with
            | Nat0.Fast.Zero                             => false
            | Nat0.Fast.Positive Nat.Fast.Unity          => true
            | Nat0.Fast.Positive (Nat.Fast.AppendZero _) => false
            | Nat0.Fast.Positive (Nat.Fast.AppendOne _)  => true
            end) q
        = true.
Proof.
  intros q h.
  leibniz rounding.binade in &h.
  match &q with | | p end.
  - let proof h
      : Nat0.Fast.Positive Nat.Fast.Unity
        = Nat0.Fast.Positive ((10 ^ F.width.significand.trailing) :: 0)%nat_fast
      := &h.
    let proof i := positive.injectivity &h.
    ex &i quodlibet.
  - match &p with | | c | c end.
    + ipso (refl _).
    + let proof h
        : Nat0.Fast.Positive (&c :: 1)%nat_fast
          = Nat0.Fast.Positive ((10 ^ F.width.significand.trailing) :: 0)%nat_fast
        := &h.
      let proof i := positive.injectivity &h.
      ex &i quodlibet.
    + ipso (refl _).
Qed.

(* A value that a finite number has is rounded, at any tie rule, to a
 * finite number of that value.
 *)
(* Laws.rounding.exactness *)
Local Lemma exactness
  : forall (up : Nat0.Fast -> Bool) (s : Bit) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed)
      (x : T),
      convert.into.rational x = Some (exact s a d e)
      -> convert.into.rational (convert.from.representation (round.nearest up s a d e))
        = Some (exact s a d e).
Proof.
  intros up s a d e x v.
  match (convert.into.representation &x) with | sx | sx | sx p ap | sx m ex ax end |- r.
  - let proof z := narrowing.rational.zero &x &sx &r.
    leibniz &z in &v.
    let proof w := Option.some.injectivity &v.
    match &s with | | end.
    + let proof p := value.positivity &a &d &e.
      leibniz <- &w in &p.
      ex (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &p) quodlibet.
    + let proof p := value.negativity &a &d &e.
      leibniz <- &w in &p.
      ex (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &p) quodlibet.
  - simpl convert.into.rational in &v.
    leibniz &r in &v.
    simpl in &v.
    ex &v quodlibet.
  - simpl convert.into.rational in &v.
    leibniz &r in &v.
    simpl in &v.
    ex &v quodlibet.
  - let proof f := narrowing.rational.finite &x &sx &m &ex &ax &r.
    leibniz &f in &v.
    let proof w := Option.some.injectivity &v.
    match (rounding.unpacking &m &ex &ax) with | positive rest end.
    match &rest with | narrow rest1 end.
    match &rest1 with | bottom rest2 end.
    match &rest2 with | top kind end.
    match &m with | | mm end.
    + ex (Nat0.Fast.order.strict.irreflexivity _ &positive) quodlibet.
    + match (value.sign &sx &mm Nat.Fast.Unity &ex &s &a &d &e &w) with | sign magnitude end.
      simpl round.nearest in |- *.
      match (rounding.range &a &d &e) with | upper lower end.
      let proof floor := rounding.floor &a &d &e.
      let proof sa
        := value.scaling a &d (e - round.quantum &a &d &e)%b_signed (round.quantum &a &d &e).
      leibniz (Bin.Signed.addition.inversion.subtraction &e (round.quantum &a &d &e)) in &sa.
      let proof sm
        := value.scaling
          mm Nat.Fast.Unity (ex - round.quantum &a &d &e)%b_signed (round.quantum &a &d &e).
      leibniz (Bin.Signed.addition.inversion.subtraction &ex (round.quantum &a &d &e)) in &sm.
      leibniz &sa, &sm in &magnitude.
      let proof same := modus aequans (value.equality _ _ _ _ _), &magnitude.
      let k := round.quantum &a &d &e in &same, &upper, &lower, &floor |- *.
      let proof k := &k.
      let num := (Nat0.Fast.Positive (scale (e - k)%b_signed) * a)%nat0_fast
        in &same, &upper, &lower.
      let den := (scale (Bin.Signed.negate (e - k)%b_signed) * &d)%nat_fast
        in &same, &upper, &lower.
      match (Nat0.Fast.multiplication.identity &num) with | _ unit end.
      lemma exponent
        : &ex = &k /\ (&num = Nat0.Fast.Positive &mm * Nat0.Fast.Positive &den)%nat0_fast.
      {
        let proof num := &num.
        let proof den := &den.
        match ((&ex - &k)%b_signed) with | j | | j end |- c.
        - let proof same
            : (Nat0.Fast.Positive &mm * Nat0.Fast.Positive &den
              = &num * Nat0.Fast.Positive (10 ^ &j * Nat.Fast.Unity)%nat_fast)%nat0_fast
            := &same.
          match (Nat.Fast.multiplication.identity (10 ^ &j)%nat_fast) with | _ junit end.
          leibniz &junit in &same.
          lemma flip : (&k - &ex)%b_signed = Bin.Signed.Positive &j.
          {
            leibniz <- (subtraction.anticommutativity &ex &k), &c in |- *.
            ipso (refl _).
          }
          let proof gap := Bin.Signed.order.sign.positivity &j.
          leibniz <- &flip in &gap.
          let proof later := modus aequans (Bin.Signed.order.subtraction.positivity &ex &k), &gap.
          let proof above := Closure.Reflexive.left.absorption &bottom &later.
          match &lower with | least | wide end.
          + leibniz &least in &above.
            ex (Bin.Signed.order.strict.irreflexivity _ &above) quodlibet.
          + let proof raised
              := Nat0.Fast.multiplication.left.order.monotonicity
                (Nat0.Fast.Positive (10 ^ &j)%nat_fast) _ _ &wide.
            leibniz
              (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive (10 ^ &j)%nat_fast) &num),
              <- &same,
              <- (Nat0.Fast.multiplication.associativity
                (Nat0.Fast.Positive (10 ^ &j)%nat_fast)
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                (Nat0.Fast.Positive &den)),
              (Nat0.Fast.multiplication.commutativity
                (Nat0.Fast.Positive (10 ^ &j)%nat_fast
                  * Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)%nat0_fast
                (Nat0.Fast.Positive &den)),
              (Nat0.Fast.multiplication.commutativity
                (Nat0.Fast.Positive &mm) (Nat0.Fast.Positive &den))
              in &raised.
            let proof bound
              := multiplication.left.order.cancellation _ _ _ (positive.order &den) &raised.
            let proof wider
              := Nat0.Fast.multiplication.left.order.monotonicity
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) _ _
                (exponentiation.bound &j).
            leibniz
              (Nat0.Fast.multiplication.commutativity
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                (Nat0.Fast.Positive 10%nat_fast)),
              <- rounding.binade,
              (Nat0.Fast.multiplication.commutativity
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                (Nat0.Fast.Positive (10 ^ &j)%nat_fast))
              in &wider.
            let proof most := Closure.Reflexive.transitivity _ _ _ &wider &bound.
            ex
              (Nat0.Fast.order.strict.irreflexivity _
                (Closure.Reflexive.left.absorption &most &narrow))
              quodlibet.
        - let proof same
            : (Nat0.Fast.Positive &mm * Nat0.Fast.Positive &den
              = &num * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast
            := &same.
          leibniz &unit in &same.
          divide et impera.
          + let proof back := Bin.Signed.addition.inversion.subtraction &ex &k.
            leibniz &c, (Bin.Signed.addition.left.identity &k) in &back.
            ipso (symm &back).
          + ipso (symm &same).
        - let proof same
            : ((Nat0.Fast.Positive (10 ^ &j)%nat_fast * Nat0.Fast.Positive &mm)
                * Nat0.Fast.Positive &den
              = &num * Nat0.Fast.Positive Nat.Fast.Unity)%nat0_fast
            := &same.
          leibniz &unit in &same.
          let proof gap := Bin.Signed.order.sign.positivity &j.
          leibniz <- &c in &gap.
          let proof earlier := modus aequans (Bin.Signed.order.subtraction.positivity &k &ex), &gap.
          match &kind with | wide | least end.
          + let proof first
              := Nat0.Fast.multiplication.left.order.monotonicity
                (Nat0.Fast.Positive (10 ^ &j)%nat_fast) _ _ &wide.
            let proof second
              := Nat0.Fast.multiplication.left.order.monotonicity
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) _ _
                (exponentiation.bound &j).
            leibniz
              (Nat0.Fast.multiplication.commutativity
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                (Nat0.Fast.Positive 10%nat_fast)),
              <- rounding.binade,
              (Nat0.Fast.multiplication.commutativity
                (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                (Nat0.Fast.Positive (10 ^ &j)%nat_fast))
              in &second.
            let proof most := Closure.Reflexive.transitivity _ _ _ &second &first.
            let proof scaled
              := Nat0.Fast.multiplication.left.order.monotonicity
                (Nat0.Fast.Positive &den) _ _ &most.
            leibniz
              (Nat0.Fast.multiplication.commutativity
                (Nat0.Fast.Positive &den) (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)),
              (Nat0.Fast.multiplication.commutativity
                (Nat0.Fast.Positive &den)
                (Nat0.Fast.Positive (10 ^ &j)%nat_fast * Nat0.Fast.Positive &mm)%nat0_fast),
              &same
              in &scaled.
            ex
              (Nat0.Fast.order.strict.irreflexivity _
                (Closure.Reflexive.left.absorption &scaled &upper))
              quodlibet.
          + leibniz &least in &earlier.
            ex
              (Bin.Signed.order.strict.irreflexivity _
                (Closure.Reflexive.left.absorption &floor &earlier))
              quodlibet.
      }
      match &exponent with | at_k divided end.
      lemma quotient : round.quotient &up &a &d (&e - &k)%b_signed = Nat0.Fast.Positive &mm.
      {
        simpl round.quotient, round.division in |- *.
        match
          (Nat0.Fast.division.uniqueness
            (Nat0.Fast.Positive (scale (&e - &k)%b_signed * &a)%nat_fast)
            (scale (Bin.Signed.negate (&e - &k)%b_signed) * &d)%nat_fast
            (Nat0.Fast.Positive &mm) 0%nat0_fast
            (conjoin (symm &divided), (positive.order _)))
          with | q0 r0 end.
        leibniz &q0, &r0 in |- *.
        ipso (refl _).
      }
      leibniz &quotient, <- &at_k, (rounding.encoding &s (Nat0.Fast.Positive &mm) &ex &ax) in |- *.
      leibniz
        (narrowing.rational.finite _ &s (Nat0.Fast.Positive &mm) &ex &ax
          (conversion.representation.retraction _))
        in |- *.
      leibniz &sign in &w.
      leibniz &w in |- *.
      quod idem est.
Qed.

(* A finite value [convert.from.representation] gives back is the value of its
 * significand at its exponent, the carry changing nothing.
 *)
(* Laws.rounding.reading *)
Local Lemma reading
  : forall (s : Bit) (m : Nat0.Fast) (k : Bin.Signed) (r : Rational),
      (m <= Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)%nat0_fast
      -> convert.into.rational (convert.from.representation (round.representation s m k)) = Some r
      -> r = exact s m Nat.Fast.Unity k.
Proof.
  intros s m k r h v.
  lemma empty
    : convert.into.rational (convert.from.representation (Representation.Infinity &s)) = None.
  {
    simpl convert.into.rational in |- *.
    leibniz (conversion.representation.retraction (Representation.Infinity &s)) in |- *.
    ipso (refl _).
  }
  lemma guarded
    : forall (m' : Nat0.Fast) (k' : Bin.Signed),
        convert.into.rational
          (convert.from.representation
            (Option.unwrap_or (Representation.Infinity &s)
              (Assert.guard
                (Representation.test.normal m' k' || Representation.test.subnormal m' k')%bool
                (Representation.Finite &s m' k'))))
        = Some &r
        -> &r = exact &s m' Nat.Fast.Unity k'.
  {
    intros m' k' g.
    match
      (guarding (Representation.Infinity &s)
        (Representation.test.normal &m' &k' || Representation.test.subnormal &m' &k')%bool
        (Representation.Finite &s &m' &k'))
      with | i | f end.
    - leibniz &i, &empty in &g.
      ex &g quodlibet.
    - match &f with | p e end.
      leibniz
        &e,
        (narrowing.rational.finite _ &s &m' &k' &p (conversion.representation.retraction _))
        in &g.
      ipso (symm (Option.some.injectivity &g)).
  }
  match (Nat0.Fast.less_than &m (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast))
    with | | end |- lt.
  - lemma unfolded
      : round.representation &s &m &k
        = match &m with
          | Nat0.Fast.Zero       => Representation.Zero &s
          | Nat0.Fast.Positive _ =>
              match
                Bin.Signed.less_than_or_equal_to
                  &k (F.exponent.maximum - F.width.significand.trailing)%b_signed
              with
              | true  =>
                  Option.unwrap_or (Representation.Infinity &s)
                    (Assert.guard
                      (Representation.test.normal &m &k || Representation.test.subnormal &m &k)%bool
                      (Representation.Finite &s &m &k))
              | false => Representation.Infinity &s
              end
          end.
    {
      simpl round.representation in |- *.
      leibniz &lt in |- *.
      ipso (refl _).
    }
    leibniz &unfolded in &v.
    match &m with | | mm end.
    + let proof v
        : convert.into.rational (convert.from.representation (Representation.Zero &s)) = Some &r
        := &v.
      leibniz (narrowing.rational.zero _ &s (conversion.representation.retraction _)) in &v.
      leibniz (value.zero &s Nat.Fast.Unity &k) in |- *.
      ipso (symm (Option.some.injectivity &v)).
    + match
        (Bin.Signed.less_than_or_equal_to
          &k (F.exponent.maximum - F.width.significand.trailing)%b_signed)
        with | | end |- c.
      * ipso (&guarded _ _ &v).
      * let proof v
          : convert.into.rational (convert.from.representation (Representation.Infinity &s))
            = Some &r
          := &v.
        leibniz &empty in &v.
        ex &v quodlibet.
  - let proof top
      := modus aequans
        (Ordered.order.strict.refutation (compare := Nat0.Fast.compare)
          &m (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)),
        &lt.
    let proof em := Closure.Reflexive.antisymmetry _ _ &h &top.
    lemma unfolded
      : round.representation &s &m &k
        = match
            Bin.Signed.less_than_or_equal_to
              (&k + 1)%b_signed (F.exponent.maximum - F.width.significand.trailing)%b_signed
          with
          | true  =>
              Option.unwrap_or (Representation.Infinity &s)
                (Assert.guard
                  (Representation.test.normal
                    (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                    (&k + 1)%b_signed
                    || Representation.test.subnormal
                      (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                      (&k + 1)%b_signed)%bool
                  (Representation.Finite
                    &s (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                    (&k + 1)%b_signed))
          | false => Representation.Infinity &s
          end.
    {
      simpl round.representation in |- *.
      leibniz &lt in |- *.
      ipso (refl _).
    }
    leibniz &unfolded in &v.
    match
      (Bin.Signed.less_than_or_equal_to
        (&k + 1)%b_signed (F.exponent.maximum - F.width.significand.trailing)%b_signed)
      with | | end |- c.
    + leibniz (&guarded _ _ &v) in |- *.
      leibniz
        &em, (Bin.Signed.addition.commutativity &k 1%b_signed),
        (distance.rescaling
          &s (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) Nat.Fast.Unity
          1%b_signed &k),
        rounding.binade
        in |- *.
      ipso (refl _).
    + let proof v
        : convert.into.rational (convert.from.representation (Representation.Infinity &s))
          = Some &r
        := &v.
      leibniz &empty in &v.
      ex &v quodlibet.
Qed.

(* How [round.division] chose, with [r'] what the remainder lacks of the
 * divisor: down when the remainder is at most [r'], up when at least, and at
 * a tie as [up] says.
 *)
(* Laws.rounding.choice *)
Local Lemma choice
  : forall (up : Nat0.Fast -> Bool) (x : Nat.Fast) (y : Nat.Fast) (r' : Nat.Fast),
      ((x %. y) + Nat0.Fast.Positive r' = Nat0.Fast.Positive y)%nat0_fast
      -> (round.division up x y = (x /. y)%nat0_fast
          /\ ((x %. y) <= Nat0.Fast.Positive r')%nat0_fast
          /\ ((x %. y)%nat0_fast = Nat0.Fast.Positive r' -> up (x /. y)%nat0_fast = false))
        \/ (round.division up x y = (++ (x /. y))%nat0_fast
          /\ (Nat0.Fast.Positive r' <= (x %. y))%nat0_fast
          /\ ((x %. y)%nat0_fast = Nat0.Fast.Positive r' -> up (x /. y)%nat0_fast = true)).
Proof.
  intros up x y r' h.
  simpl round.division in |- *.
  let R := (Nat0.Fast.Positive &x %. &y)%nat0_fast in &h |- *.
  let Q := (Nat0.Fast.Positive &x /. &y)%nat0_fast in |- *.
  match (Nat0.Fast.compare (&R + &R)%nat0_fast (Nat0.Fast.Positive &y)) with | | | end |- c.
  - let proof l
      := modus aequans
        (Ordered.comparison.strict.specification (compare := Nat0.Fast.compare) _ _), &c.
    leibniz <- &h in &l.
    lemma no : &R = Nat0.Fast.Positive &r' -> &up &Q = false.
    {
      intro e.
      leibniz &e in &l.
      ex (Nat0.Fast.order.strict.irreflexivity _ &l) quodlibet.
    }
    ipso
      (disjoin
        (conjoin
          (refl _),
          (conjoin
            (Nat0.Fast.addition.order.cancellation _ _ _ (Closure.Reflexive.inclusion _ _ &l)),
            &no)),
        _).
  - let proof e
      := modus aequans
        (Ordered.comparison.equality.specification (compare := Nat0.Fast.compare) _ _), &c.
    leibniz <- &h in &e.
    match (Nat0.Fast.addition.cancellativity &R &R (Nat0.Fast.Positive &r')) with | left _ end.
    let proof tie := &left &e.
    lemma ge : (Nat0.Fast.Positive &r' <= &R)%nat0_fast.
    {
      leibniz &tie in |- *.
      ipso (Closure.Reflexive.reflexivity _).
    }
    lemma le : (&R <= Nat0.Fast.Positive &r')%nat0_fast.
    {
      leibniz &tie in |- *.
      ipso (Closure.Reflexive.reflexivity _).
    }
    match (&up &Q) with | | end |- u.
    + ipso
        (disjoin
          _, (conjoin (refl _), (conjoin &ge, (fun (_ : &R = Nat0.Fast.Positive &r') . refl
            true)))).
    + ipso
        (disjoin
          (conjoin (refl _), (conjoin &le, (fun (_ : &R = Nat0.Fast.Positive &r') . refl false))),
            _).
  - let proof l
      := modus aequans
        (Ordered.comparison.strict.transposition.specification (compare := Nat0.Fast.compare) _ _),
        &c.
    leibniz <- &h in &l.
    lemma no : &R = Nat0.Fast.Positive &r' -> &up &Q = true.
    {
      intro e.
      leibniz &e in &l.
      ex (Nat0.Fast.order.strict.irreflexivity _ &l) quodlibet.
    }
    ipso
      (disjoin
        _,
        (conjoin
          (refl _),
          (conjoin
            (Nat0.Fast.addition.order.cancellation _ _ _ (Closure.Reflexive.inclusion _ _ &l)),
            &no))).
Qed.

(* The rounded quotient at the quantum is at most [2^p]. *)
(* Laws.rounding.ceiling *)
Local Lemma ceiling
  : forall (up : Nat0.Fast -> Bool) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed),
      (round.quotient up a d (e - round.quantum a d e)%b_signed
        <= Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)%nat0_fast.
Proof.
  intros up a d e.
  match (rounding.range &a &d &e) with | upper _ end.
  simpl round.quotient in |- *.
  let x := (scale (&e - round.quantum &a &d &e)%b_signed * &a)%nat_fast in |- *.
  let y := (scale (Bin.Signed.negate (&e - round.quantum &a &d &e)%b_signed) * &d)%nat_fast in |- *.
  let proof upper
    : (Nat0.Fast.Positive &x
      < Nat0.Fast.Positive (10 ^ F.precision)%nat_fast * Nat0.Fast.Positive &y)%nat0_fast
    := &upper.
  let proof x := &x.
  let proof y := &y.
  match (Nat0.Fast.division.specification (Nat0.Fast.Positive &x) &y) with | whole small end.
  simpl Nat0.Fast.LessThan in &small.
  match &small with | r' hr end.
  let proof extended
    := Nat0.Fast.addition.right.order.extensivity
      (Nat0.Fast.Positive &x %. &y)%nat0_fast ((Nat0.Fast.Positive &x /. &y) * Nat0.Fast.Positive
        &y)%nat0_fast.
  leibniz
    (Nat0.Fast.addition.commutativity
      (Nat0.Fast.Positive &x %. &y)%nat0_fast ((Nat0.Fast.Positive &x /. &y) * Nat0.Fast.Positive
        &y)%nat0_fast),
    &whole
    in &extended.
  let proof qlow := Closure.Reflexive.left.absorption &extended &upper.
  leibniz
    (Nat0.Fast.multiplication.commutativity
      (Nat0.Fast.Positive &x /. &y)%nat0_fast (Nat0.Fast.Positive &y)),
    (Nat0.Fast.multiplication.commutativity
      (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast) (Nat0.Fast.Positive &y))
    in &qlow.
  let proof qlt := multiplication.left.order.strict.cancellation _ _ _ &qlow.
  match (rounding.choice &up &x &y &r' &hr) with | lo | hi end.
  - match &lo with | m1 _ end.
    leibniz &m1 in |- *.
    ipso (Closure.Reflexive.inclusion _ _ &qlt).
  - match &hi with | m1 _ end.
    leibniz &m1, (increment.extension (Nat0.Fast.Positive &x /. &y)%nat0_fast) in |- *.
    ipso (Nat0.Fast.order.succession _ _ &qlt).
Qed.

(* The value of a finite result is the rounded quotient at the quantum. *)
(* Laws.rounding.result *)
Local Lemma result
  : forall (up : Nat0.Fast -> Bool) (s : Bit) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed)
      (r : Rational),
      convert.into.rational (convert.from.representation (round.nearest up s a d e)) = Some r
      -> r
        = exact s (round.quotient up a d (e - round.quantum a d e)%b_signed) Nat.Fast.Unity
            (round.quantum a d e).
Proof.
  intros up s a d e r h.
  simpl round.nearest in &h.
  ipso (rounding.reading _ _ _ _ (rounding.ceiling &up &a &d &e) &h).
Qed.

(* Every finite value is a significand below [2^p] at an exponent no lower
 * than the least, normal unless at the least.
 *)
(* Laws.rounding.finiteness *)
Local Lemma finiteness
  : forall (z : T) (w : Rational),
      convert.into.rational z = Some w
      -> forsome (sz : Bit) (mz : Nat0.Fast) (ez : Bin.Signed),
            w = exact sz mz Nat.Fast.Unity ez
            /\ (mz < Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)%nat0_fast
            /\ (F.exponent.minimum - F.width.significand.trailing <= ez)%b_signed
            /\ ((Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast <= mz)%nat0_fast
              \/ ez = (F.exponent.minimum - F.width.significand.trailing)%b_signed).
Proof.
  intros z w h.
  match (convert.into.representation &z) with | sz | sz | sz p ap | sz m ez ax end |- rr.
  - let proof v := narrowing.rational.zero &z &sz &rr.
    leibniz &v in &h.
    exists &sz, 0%nat0_fast, (F.exponent.minimum - F.width.significand.trailing)%b_signed.
    leibniz
      (value.zero &sz Nat.Fast.Unity (F.exponent.minimum - F.width.significand.trailing)%b_signed)
      in |- *.
    ipso
      (conjoin
        (symm (Option.some.injectivity &h)),
        (conjoin
          (positive.order _),
          (conjoin (Closure.Reflexive.reflexivity _), (disjoin _, (refl _))))).
  - simpl convert.into.rational in &h.
    leibniz &rr in &h.
    simpl in &h.
    ex &h quodlibet.
  - simpl convert.into.rational in &h.
    leibniz &rr in &h.
    simpl in &h.
    ex &h quodlibet.
  - let proof v := narrowing.rational.finite &z &sz &m &ez &ax &rr.
    leibniz &v in &h.
    match (rounding.unpacking &m &ez &ax) with | _ rest end.
    match &rest with | narrow rest1 end.
    match &rest1 with | bottom rest2 end.
    match &rest2 with | _ kind end.
    exists &sz, &m, &ez.
    ipso
      (conjoin (symm (Option.some.injectivity &h)), (conjoin &narrow, (conjoin &bottom, &kind))).
Qed.

(* The result of any tie rule is no farther from the exact value than any
 * finite value, and as near only when it is that value or the value lies
 * halfway, the rule having decided, between the two neighbours at the
 * quantum, one of which the finite value then is.
 *)
(* Laws.rounding.proximity *)
Local Lemma proximity
  : forall (up : Nat0.Fast -> Bool) (s : Bit) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed)
      (z : T) (r : Rational) (w : Rational),
      convert.into.rational (convert.from.representation (round.nearest up s a d e)) = Some r
      -> convert.into.rational z = Some w
      -> (abs (exact s a d e - r)%q <= abs (exact s a d e - w)%q)%q
        /\ (abs (exact s a d e - r)%q = abs (exact s a d e - w)%q
          -> w = r
            \/ (((round.quotient up a d (e - round.quantum a d e)%b_signed
                  = (Nat0.Fast.Positive (scale (e - round.quantum a d e)%b_signed * a)%nat_fast
                    /. (scale (Bin.Signed.negate (e - round.quantum a d e)%b_signed) *
                      d)%nat_fast)%nat0_fast
                /\ up
                    (Nat0.Fast.Positive (scale (e - round.quantum a d e)%b_signed * a)%nat_fast
                      /. (scale (Bin.Signed.negate (e - round.quantum a d e)%b_signed) *
                        d)%nat_fast)%nat0_fast
                  = false)
              \/ (round.quotient up a d (e - round.quantum a d e)%b_signed
                  = (++ (Nat0.Fast.Positive (scale (e - round.quantum a d e)%b_signed * a)%nat_fast
                    /. (scale (Bin.Signed.negate (e - round.quantum a d e)%b_signed) *
                      d)%nat_fast))%nat0_fast
                /\ up
                    (Nat0.Fast.Positive (scale (e - round.quantum a d e)%b_signed * a)%nat_fast
                      /. (scale (Bin.Signed.negate (e - round.quantum a d e)%b_signed) *
                        d)%nat_fast)%nat0_fast
                  = true))
              /\ (abs w
                  = exact 0%bit
                      (Nat0.Fast.Positive (scale (e - round.quantum a d e)%b_signed * a)%nat_fast
                        /. (scale (Bin.Signed.negate (e - round.quantum a d e)%b_signed) *
                          d)%nat_fast)%nat0_fast
                      Nat.Fast.Unity (round.quantum a d e)
                \/ abs w
                  = exact 0%bit
                      (++ (Nat0.Fast.Positive (scale (e - round.quantum a d e)%b_signed *
                        a)%nat_fast
                        /. (scale (Bin.Signed.negate (e - round.quantum a d e)%b_signed) *
                          d)%nat_fast))%nat0_fast
                      Nat.Fast.Unity (round.quantum a d e)))).
Proof.
  intros up s a d e z r w hr hw.
  let proof rv := rounding.result &up &s &a &d &e &r &hr.
  match (rounding.finiteness &z &w &hw) with | sz f1 end.
  match &f1 with | mz f2 end.
  match &f2 with | ez f3 end.
  match &f3 with | wv f4 end.
  match &f4 with | narrow f5 end.
  match &f5 with | bottom kind end.
  leibniz &rv, &wv in |- *.
  match (rounding.range &a &d &e) with | upper lower end.
  let proof floor := rounding.floor &a &d &e.
  simpl round.quotient in |- *.
  let k := round.quantum &a &d &e in &upper, &lower, &floor |- *.
  let x := (scale (&e - &k)%b_signed * &a)%nat_fast in |- *.
  let y := (scale (Bin.Signed.negate (&e - &k)%b_signed) * &d)%nat_fast in |- *.
  lemma qk : exact &s a &d &e = exact &s (Nat0.Fast.Positive &x) &y &k.
  {
    let proof t := distance.rescaling &s a &d (&e - &k)%b_signed &k.
    leibniz (Bin.Signed.addition.inversion.subtraction &e &k) in &t.
    ipso &t.
  }
  leibniz &qk in |- *.
  let proof upper
    : (Nat0.Fast.Positive &x
      < Nat0.Fast.Positive (10 ^ F.precision)%nat_fast * Nat0.Fast.Positive &y)%nat0_fast
    := &upper.
  let proof lower
    : &k = (F.exponent.minimum - F.width.significand.trailing)%b_signed
      \/ (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast * Nat0.Fast.Positive &y
        <= Nat0.Fast.Positive &x)%nat0_fast
    := &lower.
  let proof x := &x.
  let proof y := &y.
  let proof k := &k.
  let m := round.division &up &x &y in |- *.
  let Q := (Nat0.Fast.Positive &x /. &y)%nat0_fast in |- *.
  let R := (Nat0.Fast.Positive &x %. &y)%nat0_fast.
  match (Nat0.Fast.division.specification (Nat0.Fast.Positive &x) &y) with | whole small end.
  let &Q in &whole.
  let &R in &whole, &small.
  simpl Nat0.Fast.LessThan in &small.
  match &small with | r' hr' end.
  let proof ch := rounding.choice &up &x &y &r' &hr'.
  let &m in &ch.
  let &Q in &ch.
  let &R in &ch.
  lemma choice'
    : (&m = &Q /\ (&R <= Nat0.Fast.Positive &r')%nat0_fast)
      \/ (&m = (++ &Q)%nat0_fast /\ (Nat0.Fast.Positive &r' <= &R)%nat0_fast).
  {
    match &ch with | lo | hi end.
    - match &lo with | l1 l2 end.
      match &l2 with | l3 _ end.
      ipso (disjoin (conjoin &l1, &l3), _).
    - match &hi with | h1 h2 end.
      match &h2 with | h3 _ end.
      ipso (disjoin _, (conjoin &h1, &h3)).
  }
  lemma normal
    : forsome (g : Bin.Signed) (t : Nat.Fast) (v : Nat0.Fast),
        exact &s (Nat0.Fast.Positive &x) &y &k
          = exact &s (Nat0.Fast.Positive &t * (&Q * Nat0.Fast.Positive &y + &R))%nat0_fast &y &g
        /\ exact &s &m Nat.Fast.Unity &k
          = exact &s (Nat0.Fast.Positive &t * &m * Nat0.Fast.Positive &y)%nat0_fast &y &g
        /\ exact &sz &mz Nat.Fast.Unity &ez = exact &sz (&v * Nat0.Fast.Positive &y)%nat0_fast &y &g
        /\ ((&v <= Nat0.Fast.Positive &t * &Q)%nat0_fast
          \/ (Nat0.Fast.Positive &t * ++ &Q <= &v)%nat0_fast)
        /\ exact 0%bit &Q Nat.Fast.Unity &k
          = exact 0%bit (Nat0.Fast.Positive &t * &Q)%nat0_fast Nat.Fast.Unity &g
        /\ exact 0%bit (++ &Q)%nat0_fast Nat.Fast.Unity &k
          = exact 0%bit (Nat0.Fast.Positive &t * ++ &Q)%nat0_fast Nat.Fast.Unity &g.
  {
    match (Ordered.order.strict.trichotomy (compare := Bin.Signed.compare) &ez &k)
      with | before | rest end.
    - let proof gap0 := modus aequans (Bin.Signed.order.subtraction.positivity &ez &k), &before.
      match ((&k - &ez)%b_signed) with | j | | j end |- c.
      + ex
          (Bin.Signed.order.strict.irreflexivity _
            (Bin.Signed.order.strict.transitivity &gap0 (Bin.Signed.order.sign.negativity &j)))
          quodlibet.
      + ex (Bin.Signed.order.strict.irreflexivity _ &gap0) quodlibet.
      + lemma move
          : forall (s' : Bit) (n : Nat0.Fast) (u : Nat.Fast),
              exact s' n u &k
              = exact s' (Nat0.Fast.Positive (10 ^ &j)%nat_fast * n)%nat0_fast
                  (Nat.Fast.Unity * u)%nat_fast &ez.
        {
          intros s' n u.
          let proof t := distance.rescaling &s' &n &u (&k - &ez)%b_signed &ez.
          leibniz (Bin.Signed.addition.inversion.subtraction &k &ez), &c in &t.
          ipso &t.
        }
        exists &ez, (10 ^ &j)%nat_fast, &mz.
        lemma qb : (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast <=
          &Q)%nat0_fast.
        {
          let proof past := Closure.Reflexive.left.absorption &bottom &before.
          match &lower with | least | wide end.
          - leibniz &least in &past.
            ex (Bin.Signed.order.strict.irreflexivity _ &past) quodlibet.
          - ipso (modus aequans (Nat0.Fast.division.characterization _ _ _), &wide).
        }
        let proof two
          := Nat0.Fast.multiplication.left.order.monotonicity
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) _ _
            (exponentiation.bound &j).
        leibniz
          (Nat0.Fast.multiplication.commutativity
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
            (Nat0.Fast.Positive 10%nat_fast)),
          <- rounding.binade,
          (Nat0.Fast.multiplication.commutativity
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
            (Nat0.Fast.Positive (10 ^ &j)%nat_fast))
          in &two.
        let proof three
          := Nat0.Fast.multiplication.left.order.monotonicity
            (Nat0.Fast.Positive (10 ^ &j)%nat_fast) _ _ &qb.
        let proof chain := Closure.Reflexive.transitivity _ _ _ &two &three.
        divide et impera.
        * leibniz &whole in |- *.
          ipso (&move &s (Nat0.Fast.Positive &x) &y).
        * divide et impera.
          --  leibniz (&move &s &m Nat.Fast.Unity) in |- *.
              ipso
                (distance.expansion
                  &s (Nat0.Fast.Positive (10 ^ &j)%nat_fast * &m)%nat0_fast Nat.Fast.Unity &ez &y).
          --  divide et impera.
              ++  ipso (distance.expansion &sz &mz Nat.Fast.Unity &ez &y).
              ++  divide et impera.
                  **  ipso (disjoin (Closure.Reflexive.inclusion _ _
                      (Closure.Reflexive.right.absorption &narrow &chain)), _).
                  **  divide et impera.
                      --- ipso (&move 0%bit &Q Nat.Fast.Unity).
                      --- ipso (&move 0%bit (++ &Q)%nat0_fast Nat.Fast.Unity).
    - lemma kle : (&k <= &ez)%b_signed.
      {
        match &rest with | same | after end.
        - leibniz &same in |- *.
          ipso (Closure.Reflexive.reflexivity _).
        - ipso (Closure.Reflexive.inclusion _ _ &after).
      }
      let proof nn := subtraction.nonnegativity _ _ &kle.
      exists &k, Nat.Fast.Unity, (Nat0.Fast.Positive (scale (&ez - &k)%b_signed) * &mz)%nat0_fast.
      match (Nat0.Fast.multiplication.identity (&Q * Nat0.Fast.Positive &y + &R)%nat0_fast)
        with | one_q _ end.
      match (Nat0.Fast.multiplication.identity &m) with | one_m _ end.
      match (Nat0.Fast.multiplication.identity &Q) with | one_low _ end.
      match (Nat0.Fast.multiplication.identity (++ &Q)%nat0_fast) with | one_high _ end.
      divide et impera.
      + leibniz &one_q, &whole in |- *.
        quod idem est.
      + divide et impera.
        * leibniz &one_m in |- *.
          ipso (distance.expansion &s &m Nat.Fast.Unity &k &y).
        * divide et impera.
          --  let proof t := distance.rescaling &sz &mz Nat.Fast.Unity (&ez - &k)%b_signed &k.
              leibniz
                (Bin.Signed.addition.inversion.subtraction &ez &k), (scaling.negation _ &nn)
                in &t.
              leibniz &t in |- *.
              ipso
                (distance.expansion
                  &sz (Nat0.Fast.Positive (scale (&ez - &k)%b_signed) * &mz)%nat0_fast
                  Nat.Fast.Unity &k &y).
          --  divide et impera.
              ++  leibniz &one_low, &one_high in |- *.
                  match
                    (Ordered.order.strict.trichotomy (compare := Nat0.Fast.compare)
                      (Nat0.Fast.Positive (scale (&ez - &k)%b_signed) * &mz)%nat0_fast &Q)
                    with | less | rest' end.
                  **  ipso (disjoin (Closure.Reflexive.inclusion _ _ &less), _).
                  **  match &rest' with | same | more end.
                      --- leibniz &same in |- *.
                          ipso (disjoin (Closure.Reflexive.reflexivity _), _).
                      --- let proof s1 := Nat0.Fast.order.succession _ _ &more.
                          leibniz <- (increment.extension &Q) in &s1.
                          ipso (disjoin _, &s1).
              ++  divide et impera.
                  **  leibniz &one_low in |- *.
                      quod idem est.
                  **  leibniz &one_high in |- *.
                      quod idem est.
  }
  match &normal with | g n1 end.
  match &n1 with | t n2 end.
  match &n2 with | v n3 end.
  match &n3 with | eqq n4 end.
  match &n4 with | eqr n5 end.
  match &n5 with | eqw n6 end.
  match &n6 with | gap n7 end.
  match &n7 with | eqlow eqhigh end.
  leibniz &eqq, &eqr, &eqw in |- *.
  match
    (closeness.specification &s &sz &y &g &t &Q &R &r' &m &v &hr' &choice' &gap)
    with | near same end.
  divide et impera.
  - ipso &near.
  - intro h.
    match (&same &h) with | one | rest end.
    + match &one with | ss vv end.
      leibniz &ss, &vv in |- *.
      ipso (disjoin (refl _), _).
    + match &rest with | both | tie end.
      * match &both with | vz mz' end.
        leibniz &vz, &mz' in |- *.
        ipso (disjoin (trans (value.zero &sz &y &g), (symm (value.zero &s &y &g))), _).
      * match &tie with | rt vq end.
        lemma av
          : abs (exact &sz (&v * Nat0.Fast.Positive &y)%nat0_fast &y &g)
            = exact 0%bit &v Nat.Fast.Unity &g.
        {
          leibniz (distance.magnitude &sz (&v * Nat0.Fast.Positive &y)%nat0_fast &y &g) in |- *.
          ipso (symm (distance.expansion 0%bit &v Nat.Fast.Unity &g &y)).
        }
        lemma decided
          : (&m = &Q /\ &up &Q = false) \/ (&m = (++ &Q)%nat0_fast /\ &up &Q = true).
        {
          match &ch with | lo | hi end.
          - match &lo with | l1 l2 end.
            match &l2 with | _ l3 end.
            ipso (disjoin (conjoin &l1, (&l3 &rt)), _).
          - match &hi with | h1 h2 end.
            match &h2 with | _ h3 end.
            ipso (disjoin _, (conjoin &h1, (&h3 &rt))).
        }
        lemma which
          : abs (exact &sz (&v * Nat0.Fast.Positive &y)%nat0_fast &y &g)
              = exact 0%bit &Q Nat.Fast.Unity &k
            \/ abs (exact &sz (&v * Nat0.Fast.Positive &y)%nat0_fast &y &g)
              = exact 0%bit (++ &Q)%nat0_fast Nat.Fast.Unity &k.
        {
          leibniz &av in |- *.
          match &vq with | lq | hq end.
          - leibniz &lq, <- &eqlow in |- *.
            ipso (disjoin (refl _), _).
          - leibniz &hq, <- &eqhigh in |- *.
            ipso (disjoin _, (refl _)).
        }
        ipso (disjoin _, (conjoin &decided, &which)).
Qed.

(* An exact zero rounds to [+0] whatever its sign. *)
(* Laws.rounding.zero *)
Theorem zero
  : forall (f : Bit -> Nat0.Fast -> Nat.Fast -> Bin.Signed -> T),
      f = round.ties.even \/ f = round.ties.away
      -> forall (s : Bit) (d : Nat.Fast) (e : Bin.Signed), f s 0%nat0_fast d e = zero.positive.
Proof.
  intros f h s d e.
  match &h with | g | g end; leibniz &g in |- *; ipso (refl _).
Qed.

(* A value that is not zero keeps its sign, also when it rounds to zero or
 * overflows.
 *)
(* Laws.rounding.sign *)
Theorem sign
  : forall (f : Bit -> Nat0.Fast -> Nat.Fast -> Bin.Signed -> T),
      f = round.ties.even \/ f = round.ties.away
      -> forall (s : Bit) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed),
            test.sign.minus (f s a d e) = Bit.convert.into.bool s.
Proof.
  intros f h s a d e.
  match &h with | g | g end; leibniz &g in |- *.
  - ipso (rounding.signing _ &s &a &d &e).
  - ipso (rounding.signing _ &s &a &d &e).
Qed.

(* A value that a finite number already has is returned unchanged, the sign
 * of zero aside.
 *)
(* Laws.rounding.representability *)
Theorem representability
  : forall (f : Bit -> Nat0.Fast -> Nat.Fast -> Bin.Signed -> T),
      f = round.ties.even \/ f = round.ties.away
      -> forall (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed) (x : T),
            convert.into.rational x = Some (exact s n d e)
            -> convert.into.rational (f s n d e) = Some (exact s n d e).
Proof.
  intros f h s n d e x v.
  match &n with | | a end.
  - leibniz (rounding.zero &f &h &s &d &e), (value.zero &s &d &e) in |- *.
    ipso (narrowing.rational.zero zero.positive 0%bit (conversion.representation.retraction _)).
  - match &h with | g | g end; leibniz &g in |- *.
    + ipso (rounding.exactness _ &s &a &d &e &x &v).
    + ipso (rounding.exactness _ &s &a &d &e &x &v).
Qed.

(* A value at or past [(2^(p + 1) - 1) * 2^(emax - p)], which is
 * [2^emax * (2 - 2^-p)], rounds to the infinity of its sign.
 *)
(* Laws.rounding.overflow *)
Theorem overflow
  : forall (f : Bit -> Nat0.Fast -> Nat.Fast -> Bin.Signed -> T),
      f = round.ties.even \/ f = round.ties.away
      -> forall (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed),
            (exact 0%bit
              (Nat0.Fast.saturating_sub
                (Nat0.Fast.Positive ((10 ^ F.precision) :: 0)%nat_fast) 1%nat0_fast)
              Nat.Fast.Unity (F.exponent.maximum - F.precision)%b_signed
            <= exact 0%bit n d e)%q
            -> f s n d e = convert.from.representation (Representation.Infinity s).
Proof.
  intros f h s n d e t.
  match &n with | | a end.
  - leibniz (value.zero 0%bit &d &e) in &t.
    match rounding.threshold with | _ wide end.
    match
      (Nat0.Fast.saturating_sub
        (Nat0.Fast.Positive ((10 ^ F.precision) :: 0)%nat_fast) 1%nat0_fast)
      with | | r end |- c.
    + ex
        (Nat0.Fast.order.strict.irreflexivity _
          (Closure.Reflexive.right.absorption (positive.order (10 ^ F.precision)%nat_fast) &wide))
        quodlibet.
    + let proof p := value.positivity &r Nat.Fast.Unity (F.exponent.maximum - F.precision)%b_signed.
      ex
        (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
          (Closure.Reflexive.right.absorption &p &t))
        quodlibet.
  - match &h with | g | g end; leibniz &g in |- *.
    + ipso
        (congru convert.from.representation,
          (rounding.saturation _ rounding.oddness &s &a &d &e &t)).
    + ipso
        (congru convert.from.representation,
          (rounding.saturation
            (fun (_ : Nat0.Fast) . true)
            (fun (q : Nat0.Fast)
                (_ : (++ q)%nat0_fast = Nat0.Fast.Positive (10 ^ F.precision)%nat_fast) .
              refl true)
            &s &a &d &e &t)).
Qed.

(* Laws.rounding.null *)
Local Lemma null
  : forall (f : Bit -> Nat0.Fast -> Nat.Fast -> Bin.Signed -> T),
      f = round.ties.even \/ f = round.ties.away
      -> forall (s : Bit) (d : Nat.Fast) (e : Bin.Signed) (r : Rational),
            convert.into.rational (f s 0%nat0_fast d e) = Some r -> r = Rational.Zero.
Proof.
  intros f h s d e r v.
  leibniz
    (rounding.zero &f &h &s &d &e),
    (narrowing.rational.zero zero.positive 0%bit (conversion.representation.retraction _))
    in &v.
  ipso (symm (Option.some.injectivity &v)).
Qed.

(* Laws.rounding.encoded *)
Local Lemma encoded
  : forall (r : Representation) (s : Bit) (m : Nat0.Fast) (e : Bin.Signed)
      (a : Assert (Representation.test.normal m e || Representation.test.subnormal m e)%bool),
      convert.into.representation (convert.from.representation r) = Representation.Finite s m e a
      -> r = Representation.Finite s m e a.
Proof.
  intros r s m e a h.
  leibniz (conversion.representation.retraction &r) in &h.
  ipso &h.
Qed.

(* The significand of a finite result is the rounded quotient, or [2^(p - 1)]
 * when that carried.
 *)
(* Laws.rounding.significand *)
Local Lemma significand
  : forall (s : Bit) (m0 : Nat0.Fast) (k : Bin.Signed) (s' : Bit) (m : Nat0.Fast) (e' : Bin.Signed)
      (a : Assert (Representation.test.normal m e' || Representation.test.subnormal m e')%bool),
      round.representation s m0 k = Representation.Finite s' m e' a
      -> m = m0 \/ m = Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast.
Proof.
  intros s m0 k s' m e' a h.
  lemma pick
    : forall (r : Representation),
        r = Representation.Finite &s' &m &e' &a
        -> match r with
            | Representation.Finite _ m1 _ _ => &m = m1
            | _                              => Falsum
            end.
  {
    intros r e.
    leibniz &e in |- *.
    ipso (refl _).
  }
  lemma guarded
    : forall (m1 : Nat0.Fast) (k1 : Bin.Signed),
        Option.unwrap_or (Representation.Infinity &s)
          (Assert.guard
            (Representation.test.normal m1 k1 || Representation.test.subnormal m1 k1)%bool
            (Representation.Finite &s m1 k1))
        = Representation.Finite &s' &m &e' &a
        -> &m = m1.
  {
    intros m1 k1 g.
    match
      (guarding (Representation.Infinity &s)
        (Representation.test.normal &m1 &k1 || Representation.test.subnormal &m1 &k1)%bool
        (Representation.Finite &s &m1 &k1))
      with | i | f end.
    - leibniz &i in &g.
      ex &g quodlibet.
    - match &f with | p q end.
      leibniz &q in &g.
      ipso (&pick _ &g).
  }
  match (Nat0.Fast.less_than &m0 (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast))
    with | | end |- lt.
  - lemma unfolded
      : round.representation &s &m0 &k
        = match &m0 with
          | Nat0.Fast.Zero       => Representation.Zero &s
          | Nat0.Fast.Positive _ =>
              match
                Bin.Signed.less_than_or_equal_to
                  &k (F.exponent.maximum - F.width.significand.trailing)%b_signed
              with
              | true  =>
                  Option.unwrap_or (Representation.Infinity &s)
                    (Assert.guard
                      (Representation.test.normal &m0 &k || Representation.test.subnormal &m0
                        &k)%bool
                      (Representation.Finite &s &m0 &k))
              | false => Representation.Infinity &s
              end
          end.
    {
      simpl round.representation in |- *.
      leibniz &lt in |- *.
      ipso (refl _).
    }
    leibniz &unfolded in &h.
    match &m0 with | | mm end.
    + ex &h quodlibet.
    + match
        (Bin.Signed.less_than_or_equal_to
          &k (F.exponent.maximum - F.width.significand.trailing)%b_signed)
        with | | end |- c.
      * ipso (disjoin (&guarded _ _ &h), _).
      * let proof h : Representation.Infinity &s = Representation.Finite &s' &m &e' &a := &h.
        ex &h quodlibet.
  - lemma unfolded
      : round.representation &s &m0 &k
        = match
            Bin.Signed.less_than_or_equal_to
              (&k + 1)%b_signed (F.exponent.maximum - F.width.significand.trailing)%b_signed
          with
          | true  =>
              Option.unwrap_or (Representation.Infinity &s)
                (Assert.guard
                  (Representation.test.normal
                    (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                    (&k + 1)%b_signed
                    || Representation.test.subnormal
                      (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                      (&k + 1)%b_signed)%bool
                  (Representation.Finite
                    &s (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
                    (&k + 1)%b_signed))
          | false => Representation.Infinity &s
          end.
    {
      simpl round.representation in |- *.
      leibniz &lt in |- *.
      ipso (refl _).
    }
    leibniz &unfolded in &h.
    match
      (Bin.Signed.less_than_or_equal_to
        (&k + 1)%b_signed (F.exponent.maximum - F.width.significand.trailing)%b_signed)
      with | | end |- c.
    + ipso (disjoin _, (&guarded _ _ &h)).
    + let proof h : Representation.Infinity &s = Representation.Finite &s' &m &e' &a := &h.
      ex &h quodlibet.
Qed.

(* Every power [2^b] is even. *)
(* Laws.rounding.evenness *)
Local Lemma evenness
  : forall (b : Nat.Fast),
      forsome (h : Nat0.Fast),
        Nat0.Fast.Positive (10 ^ b)%nat_fast = (Nat0.Fast.Positive 10%nat_fast * h)%nat0_fast.
Proof.
  intro b.
  match &b with | | c by IH | c by IH end per Nat.Fast.induction.
  - exists (Nat0.Fast.Positive Nat.Fast.Unity).
    ipso (refl _).
  - match &IH with | h0 e0 end.
    exists (&h0 * Nat0.Fast.Positive (10 ^ &c)%nat_fast)%nat0_fast.
    lemma square
      : Nat0.Fast.Positive (10 ^ (&c :: 0))%nat_fast
        = (Nat0.Fast.Positive (10 ^ &c)%nat_fast * Nat0.Fast.Positive (10 ^ &c)%nat_fast)%nat0_fast.
    {
      ipso (refl _).
    }
    leibniz &square, &e0 in |- *.
    ipso
      (Nat0.Fast.multiplication.associativity
        (Nat0.Fast.Positive 10%nat_fast) &h0 (Nat0.Fast.Positive 10%nat_fast * &h0)%nat0_fast).
  - exists (Nat0.Fast.Positive (10 ^ &c * 10 ^ &c)%nat_fast).
    ipso (refl _).
Qed.

(* The rule of [ties.even] leaves an even integer, zero aside. *)
(* Laws.rounding.balance *)
Local Lemma balance
  : forall (q : Nat0.Fast) (m : Nat0.Fast),
      (m = q
        /\ (fun (q : Nat0.Fast) .
              match q with
              | Nat0.Fast.Zero                             => false
              | Nat0.Fast.Positive Nat.Fast.Unity          => true
              | Nat0.Fast.Positive (Nat.Fast.AppendZero _) => false
              | Nat0.Fast.Positive (Nat.Fast.AppendOne _)  => true
              end) q
          = false)
      \/ (m = (++ q)%nat0_fast
        /\ (fun (q : Nat0.Fast) .
              match q with
              | Nat0.Fast.Zero                             => false
              | Nat0.Fast.Positive Nat.Fast.Unity          => true
              | Nat0.Fast.Positive (Nat.Fast.AppendZero _) => false
              | Nat0.Fast.Positive (Nat.Fast.AppendOne _)  => true
              end) q
          = true)
      -> (0 < m)%nat0_fast
      -> forsome (h : Nat0.Fast), m = (Nat0.Fast.Positive 10%nat_fast * h)%nat0_fast.
Proof.
  intros q m c p.
  match &q with | | t end.
  - match &c with | lo | hi end.
    + match &lo with | mq _ end.
      leibniz &mq in &p.
      ex (Nat0.Fast.order.strict.irreflexivity _ &p) quodlibet.
    + match &hi with | _ f end.
      let proof f : false = true := &f.
      ex &f quodlibet.
  - match &t with | | u | u end.
    + match &c with | lo | hi end.
      * match &lo with | _ f end.
        let proof f : true = false := &f.
        ex &f quodlibet.
      * match &hi with | mq _ end.
        exists (Nat0.Fast.Positive Nat.Fast.Unity).
        leibniz &mq in |- *.
        ipso (refl _).
    + match &c with | lo | hi end.
      * match &lo with | mq _ end.
        exists (Nat0.Fast.Positive &u).
        leibniz &mq in |- *.
        ipso (refl _).
      * match &hi with | _ f end.
        let proof f : false = true := &f.
        ex &f quodlibet.
    + match &c with | lo | hi end.
      * match &lo with | _ f end.
        let proof f : true = false := &f.
        ex &f quodlibet.
      * match &hi with | mq _ end.
        exists (Nat0.Fast.Positive (++ &u)%nat_fast).
        leibniz &mq in |- *.
        ipso (refl _).
Qed.

(* Laws.rounding.step *)
Local Lemma step : forall (n : Nat0.Fast), (n <= ++ n)%nat0_fast.
Proof.
  intro n.
  leibniz (increment.extension &n) in |- *.
  let proof g := Nat0.Fast.addition.right.order.extensivity (Nat0.Fast.Positive Nat.Fast.Unity) &n.
  leibniz (Nat0.Fast.addition.commutativity (Nat0.Fast.Positive Nat.Fast.Unity) &n) in &g.
  ipso &g.
Qed.

(* The result, when finite, is a finite value nearest to the exact value. *)
(* Laws.rounding.nearest *)
Theorem nearest
  : forall (f : Bit -> Nat0.Fast -> Nat.Fast -> Bin.Signed -> T),
      f = round.ties.even \/ f = round.ties.away
      -> forall (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed) (z : T) (r : Rational)
            (w : Rational),
            convert.into.rational (f s n d e) = Some r
            -> convert.into.rational z = Some w
            -> (abs (exact s n d e - r)%q <= abs (exact s n d e - w)%q)%q.
Proof.
  intros f h s n d e z r w hr hw.
  match &n with | | a end.
  - leibniz
      (rounding.null &f &h &s &d &e &r &hr), (value.zero &s &d &e),
      (distance.point Rational.Zero), (distance.origin &w)
      in |- *.
    ipso (magnitude.nonnegativity &w).
  - match &h with | g | g end; leibniz &g in &hr.
    + match (rounding.proximity _ &s &a &d &e &z &r &w &hr &hw) with | near _ end.
      ipso &near.
    + match (rounding.proximity _ &s &a &d &e &z &r &w &hr &hw) with | near _ end.
      ipso &near.
Qed.

(* In the normal range the result of any tie rule is within [|q| * 2^-p] of
 * the exact value [q].
 *)
(* Laws.rounding.bound *)
Local Lemma bound
  : forall (up : Nat0.Fast -> Bool) (s : Bit) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed)
      (r : Rational),
      (exact 0%bit 1%nat0_fast Nat.Fast.Unity F.exponent.minimum <= abs (exact s a d e))%q
      -> convert.into.rational (convert.from.representation (round.nearest up s a d e)) = Some r
      -> (abs (r - exact s a d e)%q
          <= abs (exact s a d e)
            * exact 0%bit 1%nat0_fast Nat.Fast.Unity (Bin.Signed.negate F.precision))%q.
Proof.
  intros up s a d e r hn hr.
  let proof rv := rounding.result &up &s &a &d &e &r &hr.
  leibniz &rv in |- *.
  leibniz (distance.magnitude &s a &d &e) in &hn |- *.
  leibniz (distance.contraction a &d &e F.precision) in |- *.
  match (rounding.range &a &d &e) with | upper lower end.
  simpl round.quotient in |- *.
  let k := round.quantum &a &d &e in &upper, &lower |- *.
  lemma qk
    : forall (s' : Bit),
        exact s' a &d &e
        = exact s' (Nat0.Fast.Positive (scale (&e - &k)%b_signed * &a)%nat_fast)
            (scale (Bin.Signed.negate (&e - &k)%b_signed) * &d)%nat_fast &k.
  {
    intro s'.
    let proof t := distance.rescaling &s' a &d (&e - &k)%b_signed &k.
    leibniz (Bin.Signed.addition.inversion.subtraction &e &k) in &t.
    ipso &t.
  }
  lemma tk
    : exact 0%bit a (&d * 10 ^ F.precision)%nat_fast &e
      = exact 0%bit (Nat0.Fast.Positive (scale (&e - &k)%b_signed * &a)%nat_fast)
          (scale (Bin.Signed.negate (&e - &k)%b_signed) * &d * 10 ^ F.precision)%nat_fast &k.
  {
    let proof t := distance.rescaling 0%bit a (&d * 10 ^ F.precision)%nat_fast (&e - &k)%b_signed
      &k.
    leibniz
      (Bin.Signed.addition.inversion.subtraction &e &k),
      <- (Nat.Fast.multiplication.associativity
        (scale (Bin.Signed.negate (&e - &k)%b_signed)) &d (10 ^ F.precision)%nat_fast)
      in &t.
    ipso &t.
  }
  leibniz (&qk &s), &tk in |- *.
  leibniz (&qk 0%bit) in &hn.
  let x := (scale (&e - &k)%b_signed * &a)%nat_fast in &hn |- *.
  let y := (scale (Bin.Signed.negate (&e - &k)%b_signed) * &d)%nat_fast in &hn |- *.
  let proof upper
    : (Nat0.Fast.Positive &x
      < Nat0.Fast.Positive (10 ^ F.precision)%nat_fast * Nat0.Fast.Positive &y)%nat0_fast
    := &upper.
  let proof lower
    : &k = (F.exponent.minimum - F.width.significand.trailing)%b_signed
      \/ (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast * Nat0.Fast.Positive &y
        <= Nat0.Fast.Positive &x)%nat0_fast
    := &lower.
  let proof x := &x.
  let proof y := &y.
  let proof k := &k.
  lemma normal
    : (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast * Nat0.Fast.Positive &y
      <= Nat0.Fast.Positive &x)%nat0_fast.
  {
    match &lower with | least | wide end.
    - match
        (Ordered.order.strict.trichotomy (compare := Nat0.Fast.compare)
          (Nat0.Fast.Positive &x)
          (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast * Nat0.Fast.Positive
            &y)%nat0_fast)
        with | less | rest end.
      + let proof t
          := distance.rescaling 0%bit 1%nat0_fast Nat.Fast.Unity F.width.significand.trailing &k.
        leibniz
          &least,
          (Bin.Signed.addition.commutativity
            F.width.significand.trailing (F.exponent.minimum -
              F.width.significand.trailing)%b_signed),
          (Bin.Signed.addition.inversion.subtraction F.exponent.minimum
            F.width.significand.trailing)
          in &t.
        leibniz &least in &hn.
        leibniz &t in &hn.
        match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive &x)) with | _ xunit end.
        match
          (Nat0.Fast.multiplication.identity
            (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast))
          with | _ tunit end.
        lemma l
          : (Nat0.Fast.Positive &x * Nat0.Fast.Positive Nat.Fast.Unity
            < (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast * 1%nat0_fast)
              * Nat0.Fast.Positive &y)%nat0_fast.
        {
          leibniz &xunit, &tunit in |- *.
          ipso &less.
        }
        let proof l'
          := modus aequans
            (value.order
              (Nat0.Fast.Positive &x) &y
              (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast *
                1%nat0_fast)%nat0_fast
              (Nat.Fast.Unity * Nat.Fast.Unity)%nat_fast
              (F.exponent.minimum - F.width.significand.trailing)%b_signed),
            &l.
        ex
          (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
            (Closure.Reflexive.left.absorption &hn &l'))
          quodlibet.
      + match &rest with | same | greater end.
        * leibniz &same in |- *.
          ipso (Closure.Reflexive.reflexivity _).
        * ipso (Closure.Reflexive.inclusion _ _ &greater).
    - ipso &wide.
  }
  lemma finish
    : forall (c : Nat0.Fast),
        (c + c <= Nat0.Fast.Positive &y)%nat0_fast
        -> (exact 0%bit c &y &k
          <= exact 0%bit (Nat0.Fast.Positive &x) (&y * 10 ^ F.precision)%nat_fast &k)%q.
  {
    intros c h.
    leibniz <- (rounding.twice &c) in &h.
    let proof one
      := Nat0.Fast.multiplication.left.order.monotonicity
        (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast) _ _ &h.
    let proof two := Closure.Reflexive.transitivity _ _ _ &one &normal.
    leibniz
      <- (Nat0.Fast.multiplication.associativity
        (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
        (Nat0.Fast.Positive 10%nat_fast) &c),
      (Nat0.Fast.multiplication.commutativity
        (Nat0.Fast.Positive (10 ^ F.width.significand.trailing)%nat_fast)
        (Nat0.Fast.Positive 10%nat_fast)),
      <- rounding.binade,
      (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast) &c)
      in &two.
    let proof three
      := Nat0.Fast.multiplication.left.order.monotonicity (Nat0.Fast.Positive &y) _ _ &two.
    leibniz
      (Nat0.Fast.multiplication.commutativity
        (Nat0.Fast.Positive &y) (&c * Nat0.Fast.Positive (10 ^ F.precision)%nat_fast)%nat0_fast),
      (Nat0.Fast.multiplication.associativity
        &c (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast) (Nat0.Fast.Positive &y)),
      (Nat0.Fast.multiplication.commutativity
        (Nat0.Fast.Positive (10 ^ F.precision)%nat_fast) (Nat0.Fast.Positive &y)),
      (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &x))
      in &three.
    ipso (distance.comparison _ _ _ _ _ &three).
  }
  match (Nat0.Fast.division.specification (Nat0.Fast.Positive &x) &y) with | whole small end.
  simpl Nat0.Fast.LessThan in &small.
  match &small with | r' hr' end.
  lemma ry
    : exact &s (round.division &up &x &y) Nat.Fast.Unity &k
      = exact &s (round.division &up &x &y * Nat0.Fast.Positive &y)%nat0_fast &y &k.
  {
    ipso (distance.expansion &s (round.division &up &x &y) Nat.Fast.Unity &k &y).
  }
  leibniz &ry in |- *.
  match (rounding.choice &up &x &y &r' &hr') with | lo | hi end.
  - match &lo with | md l2 end.
    match &l2 with | rr _ end.
    lemma split
      : Nat0.Fast.Positive &x
        = (round.division &up &x &y * Nat0.Fast.Positive &y + (Nat0.Fast.Positive &x %.
          &y))%nat0_fast.
    {
      leibniz &md in |- *.
      ipso (symm &whole).
    }
    leibniz
      (distance.backward &s (Nat0.Fast.Positive &x)
        (round.division &up &x &y * Nat0.Fast.Positive &y)%nat0_fast
        (Nat0.Fast.Positive &x %. &y)%nat0_fast &y &k &split)
      in |- *.
    let proof c := Nat0.Fast.addition.order.monotonicity (Nat0.Fast.Positive &x %. &y)%nat0_fast _
      _ &rr.
    leibniz &hr' in &c.
    ipso (&finish _ &c).
  - match &hi with | mu h2 end.
    match &h2 with | rr _ end.
    lemma split
      : (round.division &up &x &y * Nat0.Fast.Positive &y
        = Nat0.Fast.Positive &x + Nat0.Fast.Positive &r')%nat0_fast.
    {
      match
        (Nat0.Fast.multiplication.distributivity.over.addition
          (Nat0.Fast.Positive &y) (Nat0.Fast.Positive &x /. &y)%nat0_fast
          (Nat0.Fast.Positive Nat.Fast.Unity))
        with | _ right end.
      match (Nat0.Fast.multiplication.identity (Nat0.Fast.Positive &y)) with | one _ end.
      let proof w2
        : (((Nat0.Fast.Positive &x /. &y) * Nat0.Fast.Positive &y + (Nat0.Fast.Positive &x %. &y))
            + Nat0.Fast.Positive &r'
          = Nat0.Fast.Positive &x + Nat0.Fast.Positive &r')%nat0_fast
        := congru (fun (n : Nat0.Fast) . (n + Nat0.Fast.Positive &r')%nat0_fast), &whole.
      leibniz
        (Nat0.Fast.addition.associativity
          ((Nat0.Fast.Positive &x /. &y) * Nat0.Fast.Positive &y)%nat0_fast
          (Nat0.Fast.Positive &x %. &y)%nat0_fast (Nat0.Fast.Positive &r')),
        &hr'
        in &w2.
      leibniz
        &mu, (increment.extension (Nat0.Fast.Positive &x /. &y)%nat0_fast), &right, &one in |- *.
      ipso &w2.
    }
    leibniz
      (distance.forward &s (round.division &up &x &y * Nat0.Fast.Positive &y)%nat0_fast
        (Nat0.Fast.Positive &x) (Nat0.Fast.Positive &r') &y &k &split)
      in |- *.
    let proof c
      := Nat0.Fast.addition.order.accumulation _ _ _ _ &rr
        (Closure.Reflexive.reflexivity (Nat0.Fast.Positive &r')).
    leibniz &hr' in &c.
    ipso (&finish _ &c).
Qed.

(* In the normal range the result is within [|q| * 2^-p] of the exact value
 * [q].
 *)
(* Laws.rounding.error *)
Theorem error
  : forall (f : Bit -> Nat0.Fast -> Nat.Fast -> Bin.Signed -> T),
      f = round.ties.even \/ f = round.ties.away
      -> forall (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed) (r : Rational),
            (exact 0%bit 1%nat0_fast Nat.Fast.Unity F.exponent.minimum <= abs (exact s n d e))%q
            -> convert.into.rational (f s n d e) = Some r
            -> (abs (r - exact s n d e)%q
                <= abs (exact s n d e)
                 * exact 0%bit 1%nat0_fast Nat.Fast.Unity (Bin.Signed.negate F.precision))%q.
Proof.
  intros f h s n d e r hn hr.
  match &n with | | a end.
  - leibniz
      (value.zero &s &d &e),
      (magnitude.identity Rational.Zero (Closure.Reflexive.reflexivity _))
      in &hn.
    ex
      (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
        (Closure.Reflexive.right.absorption
          (value.positivity Nat.Fast.Unity Nat.Fast.Unity F.exponent.minimum) &hn))
      quodlibet.
  - match &h with | g | g end; leibniz &g in &hr.
    + ipso (rounding.bound _ &s &a &d &e &r &hn &hr).
    + ipso (rounding.bound _ &s &a &d &e &r &hn &hr).
Qed.

(* Two fractions of one value round to one integer. *)
(* Laws.rounding.proportion *)
Local Lemma proportion
  : forall (up : Nat0.Fast -> Bool) (x1 : Nat.Fast) (y1 : Nat.Fast) (x2 : Nat.Fast) (y2 : Nat.Fast),
      (Nat0.Fast.Positive x1 * Nat0.Fast.Positive y2
      = Nat0.Fast.Positive x2 * Nat0.Fast.Positive y1)%nat0_fast
      -> round.division up x1 y1 = round.division up x2 y2.
Proof.
  intros up x1 y1 x2 y2 h.
  match (Nat0.Fast.division.specification (Nat0.Fast.Positive &x1) &y1) with | w1 s1 end.
  match (Nat0.Fast.division.specification (Nat0.Fast.Positive &x2) &y2) with | w2 s2 end.
  let proof d1
    : (((Nat0.Fast.Positive &x1 /. &y1) * Nat0.Fast.Positive &y1 + (Nat0.Fast.Positive &x1 %. &y1))
        * Nat0.Fast.Positive &y2
      = Nat0.Fast.Positive &x1 * Nat0.Fast.Positive &y2)%nat0_fast
    := congru (fun (n : Nat0.Fast) . (n * Nat0.Fast.Positive &y2)%nat0_fast), &w1.
  match
    (Nat0.Fast.multiplication.distributivity.over.addition
      (Nat0.Fast.Positive &y2)
      ((Nat0.Fast.Positive &x1 /. &y1) * Nat0.Fast.Positive &y1)%nat0_fast
      (Nat0.Fast.Positive &x1 %. &y1)%nat0_fast)
    with | _ right1 end.
  leibniz
    &right1,
    (Nat0.Fast.multiplication.associativity
      (Nat0.Fast.Positive &x1 /. &y1)%nat0_fast (Nat0.Fast.Positive &y1) (Nat0.Fast.Positive &y2))
    in &d1.
  let proof d2
    : (((Nat0.Fast.Positive &x2 /. &y2) * Nat0.Fast.Positive &y2 + (Nat0.Fast.Positive &x2 %. &y2))
        * Nat0.Fast.Positive &y1
      = Nat0.Fast.Positive &x2 * Nat0.Fast.Positive &y1)%nat0_fast
    := congru (fun (n : Nat0.Fast) . (n * Nat0.Fast.Positive &y1)%nat0_fast), &w2.
  match
    (Nat0.Fast.multiplication.distributivity.over.addition
      (Nat0.Fast.Positive &y1)
      ((Nat0.Fast.Positive &x2 /. &y2) * Nat0.Fast.Positive &y2)%nat0_fast
      (Nat0.Fast.Positive &x2 %. &y2)%nat0_fast)
    with | _ right2 end.
  leibniz
    &right2,
    (Nat0.Fast.multiplication.associativity
      (Nat0.Fast.Positive &x2 /. &y2)%nat0_fast (Nat0.Fast.Positive &y2) (Nat0.Fast.Positive &y1)),
    (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &y2) (Nat0.Fast.Positive &y1)),
    <- &h
    in &d2.
  let proof b1
    := Nat0.Fast.multiplication.left.order.strict.monotonicity
      (Nat0.Fast.Positive &y2) _ _ (positive.order &y2) &s1.
  leibniz
    (Nat0.Fast.multiplication.commutativity
      (Nat0.Fast.Positive &y2) (Nat0.Fast.Positive &x1 %. &y1)%nat0_fast),
    (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &y2) (Nat0.Fast.Positive &y1))
    in &b1.
  let proof b2
    := Nat0.Fast.multiplication.left.order.strict.monotonicity
      (Nat0.Fast.Positive &y1) _ _ (positive.order &y1) &s2.
  leibniz
    (Nat0.Fast.multiplication.commutativity
      (Nat0.Fast.Positive &y1) (Nat0.Fast.Positive &x2 %. &y2)%nat0_fast)
    in &b2.
  match
    (Nat0.Fast.division.uniqueness
      (Nat0.Fast.Positive &x1 * Nat0.Fast.Positive &y2)%nat0_fast (&y1 * &y2)%nat_fast
      (Nat0.Fast.Positive &x1 /. &y1)%nat0_fast
      ((Nat0.Fast.Positive &x1 %. &y1) * Nat0.Fast.Positive &y2)%nat0_fast
      (conjoin &d1, &b1))
    with | q1 r1 end.
  match
    (Nat0.Fast.division.uniqueness
      (Nat0.Fast.Positive &x1 * Nat0.Fast.Positive &y2)%nat0_fast (&y1 * &y2)%nat_fast
      (Nat0.Fast.Positive &x2 /. &y2)%nat0_fast
      ((Nat0.Fast.Positive &x2 %. &y2) * Nat0.Fast.Positive &y1)%nat0_fast
      (conjoin &d2, &b2))
    with | q2 r2 end.
  let proof qe := trans (symm &q1), &q2.
  let proof re := trans (symm &r1), &r2.
  lemma ce
    : Nat0.Fast.compare
        (Nat0.Fast.Positive &x1 %. &y1 + Nat0.Fast.Positive &x1 %. &y1)%nat0_fast
        (Nat0.Fast.Positive &y1)
      = Nat0.Fast.compare
          (Nat0.Fast.Positive &x2 %. &y2 + Nat0.Fast.Positive &x2 %. &y2)%nat0_fast
          (Nat0.Fast.Positive &y2).
  {
    leibniz
      <- (multiplication.comparison
        (Nat0.Fast.Positive &x1 %. &y1 + Nat0.Fast.Positive &x1 %. &y1)%nat0_fast
        (Nat0.Fast.Positive &y1) &y2),
      <- (multiplication.comparison
        (Nat0.Fast.Positive &x2 %. &y2 + Nat0.Fast.Positive &x2 %. &y2)%nat0_fast
        (Nat0.Fast.Positive &y2) &y1)
      in |- *.
    match
      (Nat0.Fast.multiplication.distributivity.over.addition
        (Nat0.Fast.Positive &y2)
        (Nat0.Fast.Positive &x1 %. &y1)%nat0_fast (Nat0.Fast.Positive &x1 %. &y1)%nat0_fast)
      with | _ e1 end.
    match
      (Nat0.Fast.multiplication.distributivity.over.addition
        (Nat0.Fast.Positive &y1)
        (Nat0.Fast.Positive &x2 %. &y2)%nat0_fast (Nat0.Fast.Positive &x2 %. &y2)%nat0_fast)
      with | _ e2 end.
    leibniz
      &e1, &e2, &re,
      (Nat0.Fast.multiplication.commutativity (Nat0.Fast.Positive &y1) (Nat0.Fast.Positive &y2))
      in |- *.
    quod idem est.
  }
  simpl round.division in |- *.
  leibniz &ce, &qe in |- *.
  quod idem est.
Qed.

(* One value rounds alike however it is written. *)
(* Laws.rounding.coincidence *)
Local Lemma coincidence
  : forall (up : Nat0.Fast -> Bool) (s1 : Bit) (n1 : Nat0.Fast) (d1 : Nat.Fast) (e1 : Bin.Signed)
      (s2 : Bit) (n2 : Nat0.Fast) (d2 : Nat.Fast) (e2 : Bin.Signed),
      exact s1 n1 d1 e1 = exact s2 n2 d2 e2
      -> round.nearest up s1 n1 d1 e1 = round.nearest up s2 n2 d2 e2.
Proof.
  intros up s1 n1 d1 e1 s2 n2 d2 e2 h.
  lemma nonzero
    : forall (s : Bit) (a : Nat.Fast) (d : Nat.Fast) (e : Bin.Signed),
        Rational.Zero = exact s a d e -> Falsum.
  {
    intros s a d e z.
    match &s with | | end.
    - let proof p := value.positivity &a &d &e.
      leibniz <- &z in &p.
      ipso (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &p).
    - let proof p := value.negativity &a &d &e.
      leibniz <- &z in &p.
      ipso (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &p).
  }
  match &n1 with | | a1 end; match &n2 with | | a2 end.
  - ipso (refl _).
  - leibniz (value.zero &s1 &d1 &e1) in &h.
    ex (&nonzero _ _ _ _ &h) quodlibet.
  - leibniz (value.zero &s2 &d2 &e2) in &h.
    ex (&nonzero _ _ _ _ (symm &h)) quodlibet.
  - match (value.sign &s1 &a1 &d1 &e1 &s2 &a2 &d2 &e2 &h) with | se mag end.
    match (leading.bounds &a1 &d1 &e1 (round.exponent &a1 &d1 &e1) (refl _)) with | l1 u1 end.
    match (leading.bounds &a2 &d2 &e2 (round.exponent &a2 &d2 &e2) (refl _)) with | l2 u2 end.
    leibniz &mag in &l1, &u1.
    let proof ee := leading.uniqueness _ _ _ &l1 &u1 &l2 &u2.
    lemma ke : round.quantum &a1 &d1 &e1 = round.quantum &a2 &d2 &e2.
    {
      simpl round.quantum in |- *.
      leibniz &ee in |- *.
      quod idem est.
    }
    simpl round.nearest, round.quotient in |- *.
    leibniz &se, &ke in |- *.
    lemma prop
      : (Nat0.Fast.Positive (scale (&e1 - round.quantum &a2 &d2 &e2)%b_signed * &a1)%nat_fast
          * Nat0.Fast.Positive
              (scale (Bin.Signed.negate (&e2 - round.quantum &a2 &d2 &e2)%b_signed) * &d2)%nat_fast
        = Nat0.Fast.Positive (scale (&e2 - round.quantum &a2 &d2 &e2)%b_signed * &a2)%nat_fast
          * Nat0.Fast.Positive
              (scale (Bin.Signed.negate (&e1 - round.quantum &a2 &d2 &e2)%b_signed) *
                &d1)%nat_fast)%nat0_fast.
    {
      let proof t1
        := distance.rescaling 0%bit a1 &d1 (&e1 - round.quantum &a2 &d2 &e2)%b_signed
          (round.quantum &a2 &d2 &e2).
      leibniz (Bin.Signed.addition.inversion.subtraction &e1 (round.quantum &a2 &d2 &e2)) in &t1.
      let proof t2
        := distance.rescaling 0%bit a2 &d2 (&e2 - round.quantum &a2 &d2 &e2)%b_signed
          (round.quantum &a2 &d2 &e2).
      leibniz (Bin.Signed.addition.inversion.subtraction &e2 (round.quantum &a2 &d2 &e2)) in &t2.
      let proof m := &mag.
      leibniz &t1, &t2 in &m.
      ipso (modus aequans (value.equality _ _ _ _ _), &m).
    }
    leibniz (rounding.proportion &up _ _ _ _ &prop) in |- *.
    quod idem est.
Qed.

(* Laws.rounding.monotonicity *)
Theorem monotonicity
  : forall (f : Bit -> Nat0.Fast -> Nat.Fast -> Bin.Signed -> T),
      f = round.ties.even \/ f = round.ties.away
      -> forall (s1 : Bit) (n1 : Nat0.Fast) (d1 : Nat.Fast) (e1 : Bin.Signed)
            (s2 : Bit) (n2 : Nat0.Fast) (d2 : Nat.Fast) (e2 : Bin.Signed) (r1 : Rational)
            (r2 : Rational),
            (exact s1 n1 d1 e1 <= exact s2 n2 d2 e2)%q
            -> convert.into.rational (f s1 n1 d1 e1) = Some r1
            -> convert.into.rational (f s2 n2 d2 e2) = Some r2
            -> (r1 <= r2)%q.
Proof.
  intros f h s1 n1 d1 e1 s2 n2 d2 e2 r1 r2 hq h1 h2.
  let proof N1 := rounding.nearest &f &h &s1 &n1 &d1 &e1 (&f &s2 &n2 &d2 &e2) &r1 &r2 &h1 &h2.
  let proof N2 := rounding.nearest &f &h &s2 &n2 &d2 &e2 (&f &s1 &n1 &d1 &e1) &r2 &r1 &h2 &h1.
  simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in |- *.
  match (Ordered.order.strict.trichotomy (compare := Rational.compare) &r1 &r2) with | less | rest
    end.
  - ipso (disjoin _, &less).
  - match &rest with | same | greater end.
    + ipso (disjoin &same, _).
    + lemma absurd : Falsum.
      {
        simpl Rational.LessThanOrEqualTo, Closure.Reflexive.T in &hq.
        match &hq with | qe | ql end.
        - lemma eqf : &f &s1 &n1 &d1 &e1 = &f &s2 &n2 &d2 &e2.
          {
            match &h with | g | g end; leibniz &g in |- *.
            - ipso (congru convert.from.representation, (rounding.coincidence _ _ _ _ _ _ _ _ _
              &qe)).
            - ipso (congru convert.from.representation, (rounding.coincidence _ _ _ _ _ _ _ _ _
              &qe)).
          }
          leibniz &eqf, &h2 in &h1.
          let proof rr := Option.some.injectivity &h1.
          leibniz &rr in &greater.
          ipso (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &greater).
        - let q1 := exact &s1 &n1 &d1 &e1 in &ql, &N1.
          let q2 := exact &s2 &n2 &d2 &e2 in &ql, &N2.
          match (Ordered.order.strict.trichotomy (compare := Rational.compare) &q1 &r2)
            with | a1 | arest end.
          + let proof qr1 := Rational.order.strict.transitivity _ _ _ &a1 &greater.
            leibniz (distance.below _ _ &qr1), (distance.below _ _ &a1) in &N1.
            let proof d := difference.monotonicity _ _ &q1 &greater.
            ipso
              (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
                (Closure.Reflexive.left.absorption &N1 &d)).
          + match &arest with | aq | a2 end.
            * leibniz &aq in &N1.
              leibniz (distance.below _ _ &greater), (distance.point &r2) in &N1.
              let proof p := difference.positivity _ _ &greater.
              ipso
                (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
                  (Closure.Reflexive.left.absorption &N1 &p)).
            * match (Ordered.order.strict.trichotomy (compare := Rational.compare) &r1 &q2)
                with | b1 | brest end.
              --  let proof r2q2 := Rational.order.strict.transitivity _ _ _ &greater &b1.
                  leibniz (distance.above _ _ &r2q2), (distance.above _ _ &b1) in &N2.
                  let proof d := difference.antitonicity _ _ &q2 &greater.
                  ipso
                    (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
                      (Closure.Reflexive.left.absorption &N2 &d)).
              --  match &brest with | bq | b2 end.
                  ++  leibniz <- &bq in &N2.
                      leibniz (distance.above _ _ &greater), (distance.point &r1) in &N2.
                      let proof p := difference.positivity _ _ &greater.
                      ipso
                        (Ordered.order.strict.irreflexivity (compare := Rational.compare) _
                          (Closure.Reflexive.left.absorption &N2 &p)).
                  ++  let proof q1r1 := Rational.order.strict.transitivity _ _ _ &ql &b2.
                      let proof r2q2 := Rational.order.strict.transitivity _ _ _ &a2 &ql.
                      leibniz (distance.below _ _ &q1r1), (distance.above _ _ &a2) in &N1.
                      leibniz (distance.above _ _ &r2q2), (distance.below _ _ &b2) in &N2.
                      let proof x1 := difference.monotonicity _ _ &r2 &ql.
                      let proof x2 := difference.antitonicity _ _ &r1 &ql.
                      let proof c1 := Closure.Reflexive.left.absorption &N1 &x1.
                      let proof c2 := Closure.Reflexive.right.absorption &c1 &N2.
                      let proof c3 := Rational.order.strict.transitivity _ _ _ &c2 &x2.
                      ipso (Ordered.order.strict.irreflexivity (compare := Rational.compare) _ &c3).
      }
      ex &absurd quodlibet.
Qed.

Module ties. (* Laws.rounding.ties *)

Module even. (* Laws.rounding.ties.even *)

(* At a tie, a value as near as the result and not its value, the
 * significand of the result is even.
 *)
(* Laws.rounding.ties.even.parity *)
Theorem parity
  : forall (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed) (z : T) (r : Rational)
      (w : Rational) (s' : Bit) (m : Nat0.Fast) (e' : Bin.Signed)
      (a : Assert (Representation.test.normal m e' || Representation.test.subnormal m e')%bool),
      convert.into.representation (round.ties.even s n d e) = Representation.Finite s' m e' a
      -> convert.into.rational (round.ties.even s n d e) = Some r
      -> convert.into.rational z = Some w
      -> ~ (w = r)
      -> abs (exact s n d e - r)%q = abs (exact s n d e - w)%q
      -> forsome (h : Nat0.Fast), m = (Nat0.Fast.Positive 10%nat_fast * h)%nat0_fast.
Proof.
  intros s n d e z r w s' m e' a hrep hr hw ne h.
  match &n with | | b end.
  - let proof hrep
      : convert.into.representation (convert.from.representation (Representation.Zero 0%bit))
        = Representation.Finite &s' &m &e' &a
      := &hrep.
    leibniz (conversion.representation.retraction (Representation.Zero 0%bit)) in &hrep.
    ex &hrep quodlibet.
  - match (rounding.proximity _ &s &b &d &e &z &r &w &hr &hw) with | _ eqcase end.
    match (&eqcase &h) with | same | tie end.
    + ex (&ne &same) quodlibet.
    + match &tie with | decided _ end.
      let proof hr2 := rounding.encoded _ _ _ _ _ &hrep.
      simpl round.nearest in &hr2.
      match (rounding.significand _ _ _ _ _ _ _ &hr2) with | mm | carry end.
      * leibniz <- &mm in &decided.
        match (rounding.unpacking &m &e' &a) with | positive _ end.
        ipso (rounding.balance _ _ &decided &positive).
      * match (rounding.evenness F.width.significand.trailing) with | h0 e0 end.
        exists &h0.
        leibniz &carry in |- *.
        ipso &e0.
Qed.

End even. (* Laws.rounding.ties.even *)

Module away. (* Laws.rounding.ties.away *)

(* At a tie, every value as near as the result is of no larger magnitude. *)
(* Laws.rounding.ties.away.magnitude *)
Theorem magnitude
  : forall (s : Bit) (n : Nat0.Fast) (d : Nat.Fast) (e : Bin.Signed) (z : T) (r : Rational)
      (w : Rational),
      convert.into.rational (round.ties.away s n d e) = Some r
      -> convert.into.rational z = Some w
      -> abs (exact s n d e - r)%q = abs (exact s n d e - w)%q
      -> (abs w <= abs r)%q.
Proof.
  intros s n d e z r w hr hw h.
  match &n with | | a end.
  - let proof rz := rounding.null round.ties.away (disjoin _, (refl _)) &s &d &e &r &hr.
    leibniz &rz, (value.zero &s &d &e), (distance.point Rational.Zero), (distance.origin &w) in &h.
    leibniz &rz, <- &h in |- *.
    ipso (Closure.Reflexive.reflexivity _).
  - match (rounding.proximity _ &s &a &d &e &z &r &w &hr &hw) with | _ eqcase end.
    match (&eqcase &h) with | same | tie end.
    + leibniz &same in |- *.
      ipso (Closure.Reflexive.reflexivity _).
    + match &tie with | decided which end.
      match &decided with | down | up end.
      * match &down with | _ f0 end.
        let proof f0 : true = false := &f0.
        ex &f0 quodlibet.
      * match &up with | mq _ end.
        let proof ar
          := trans (congru abs, (rounding.result _ &s &a &d &e &r &hr)),
            (distance.magnitude &s _ Nat.Fast.Unity _).
        leibniz &ar, &mq in |- *.
        match &which with | lw | hw' end.
        --  leibniz &lw in |- *.
            ipso (distance.order _ _ Nat.Fast.Unity _ (rounding.step _)).
        --  leibniz &hw' in |- *.
            ipso (Closure.Reflexive.reflexivity _).
Qed.

End away. (* Laws.rounding.ties.away *)

End ties. (* Laws.rounding.ties *)

End rounding. (* Laws.rounding *)

End Laws.
