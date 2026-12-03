(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Types.Number.Nat.
From JW Require Import Types.Number.Nat0.

(* A fixed-width integer whose arithmetic wraps modulo [modulus], read as a
 * value below it through [convert.into.nat0.fast]. Each [Parameter] is a field that
 * every width fills, not an axiom; they are [Inline], so the laws a width
 * includes are stated with its own operations, such as [U8.add], and
 * [leibniz] can rewrite with them.
 *)
Module Type Width.

Parameter Inline T : Type.
Parameter Inline Zero : T.
Parameter Inline One : T.

Module convert. (* Width.convert *)

Module into. (* Width.convert.into *)

Module nat0. (* Width.convert.into.nat0 *)

(* Width.convert.into.nat0.fast *)
Parameter Inline fast : T -> Nat0.Fast.

End nat0. (* Width.convert.into.nat0 *)

End into. (* Width.convert.into *)

End convert. (* Width.convert *)

Parameter Inline add : T -> T -> T.
Parameter Inline sub : T -> T -> T.
Parameter Inline negate : T -> T.
Parameter Inline mul : T -> T -> T.
Parameter Inline modulus : Nat.Fast.

Module conversion. (* Width.conversion *)

Parameter zero
  : convert.into.nat0.fast Zero = 0%nat0_fast.
Parameter one
  : convert.into.nat0.fast One = 1%nat0_fast.
Parameter boundedness
  : forall (x : T), (convert.into.nat0.fast x < Nat0.Fast.Positive modulus)%nat0_fast.
Parameter injectivity
  : forall {x : T} {y : T}, convert.into.nat0.fast x = convert.into.nat0.fast y -> x = y.
Parameter addition
  : forall (x : T) (y : T),
      (convert.into.nat0.fast (add x y)
        = (convert.into.nat0.fast x + convert.into.nat0.fast y) %. modulus)%nat0_fast.
Parameter subtraction
  : forall (x : T) (y : T),
      ((convert.into.nat0.fast (sub x y) + convert.into.nat0.fast y) %. modulus
        = convert.into.nat0.fast x)%nat0_fast.
Parameter negation
  : forall (x : T),
      ((convert.into.nat0.fast (negate x) + convert.into.nat0.fast x) %. modulus = 0)%nat0_fast.
Parameter multiplication
  : forall (x : T) (y : T),
      (convert.into.nat0.fast (mul x y)
        = (convert.into.nat0.fast x * convert.into.nat0.fast y) %. modulus)%nat0_fast.

End conversion. (* Width.conversion *)

End Width.

(* The laws of addition, subtraction and multiplication, each read through
 * [convert.into.nat0.fast] modulo [modulus].
 *)
Module Laws (W : Width).

Local Notation "x + y" := (W.add x y) (only parsing)
  : jw_modular_scope.
Local Notation "x - y" := (W.sub x y) (only parsing)
  : jw_modular_scope.
Local Notation "- x" := (W.negate x)
  (at level 35, right associativity, only parsing)
  : jw_modular_scope.
Local Notation "x * y" := (W.mul x y) (only parsing)
  : jw_modular_scope.
#[local] Bind Scope jw_modular_scope with W.T.
Local Open Scope jw_modular_scope.

Module addition. (* Laws.addition *)

(* Laws.addition.associativity *)
Theorem associativity
  : forall (x : W.T) (y : W.T) (z : W.T), (x + y) + z = x + (y + z).
Proof.
  intros x y z.
  lemma facto : W.convert.into.nat0.fast ((&x + &y) + &z) = W.convert.into.nat0.fast (&x + (&y + &z)).
  {
    leibniz
      (W.conversion.addition (&x + &y) &z),
      (W.conversion.addition &x &y),
      (W.conversion.addition &x (&y + &z)),
      (W.conversion.addition &y &z)
      in |- *.
    mutatis mutandis in |- *.
    let a := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x) in |- *.
    let b := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &y) in |- *.
    let c := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &z) in |- *.
    let d := Nat.Fast.convert.into.nat W.modulus in |- *.
    leibniz
      (Nat0.modulo.sum.left.absorption (&a + &b)%n0 &c &d),
      (Nat0.modulo.sum.right.absorption &a (&b + &c)%n0 &d),
      (Nat0.addition.associativity &a &b &c)
      in |- *.
    quod idem est.
  }
  ipso (W.conversion.injectivity &facto).
Qed.

(* Laws.addition.commutativity *)
Theorem commutativity : forall (x : W.T) (y : W.T), x + y = y + x.
Proof.
  intros x y.
  lemma facto : W.convert.into.nat0.fast (&x + &y) = W.convert.into.nat0.fast (&y + &x).
  {
    leibniz
      (W.conversion.addition &x &y),
      (W.conversion.addition &y &x),
      (Nat0.Fast.addition.commutativity (W.convert.into.nat0.fast &x) (W.convert.into.nat0.fast &y))
      in |- *.
    quod idem est.
  }
  ipso (W.conversion.injectivity &facto).
Qed.

(* Laws.addition.identity *)
Theorem identity : forall (x : W.T), (W.Zero + x = x) /\ (x + W.Zero = x).
Proof.
  intros x.
  lemma left : W.Zero + &x = &x.
  {
    lemma facto : W.convert.into.nat0.fast (W.Zero + &x) = W.convert.into.nat0.fast &x.
    {
      match (Nat0.Fast.addition.identity (W.convert.into.nat0.fast &x)) with | left _ end.
      leibniz (W.conversion.addition W.Zero &x), W.conversion.zero, &left in |- *.
      let proof bound := W.conversion.boundedness &x.
      mutatis mutandis in &bound |- *.
      ipso
        (Nat0.modulo.identity
          (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x))
          (Nat.Fast.convert.into.nat W.modulus) &bound).
    }
    ipso (W.conversion.injectivity &facto).
  }
  divide et impera.
  - ipso &left.
  - leibniz (addition.commutativity &x W.Zero) in |- *.
    ipso &left.
Qed.

(* Laws.addition.inverse *)
Theorem inverse : forall (x : W.T), (- x + x = W.Zero) /\ (x + - x = W.Zero).
Proof.
  intros x.
  lemma left : - &x + &x = W.Zero.
  {
    lemma facto : W.convert.into.nat0.fast (- &x + &x) = W.convert.into.nat0.fast W.Zero.
    {
      leibniz
        (W.conversion.addition (- &x) &x),
        (W.conversion.negation &x),
        W.conversion.zero
        in |- *.
      quod idem est.
    }
    ipso (W.conversion.injectivity &facto).
  }
  divide et impera.
  - ipso &left.
  - leibniz (addition.commutativity &x (- &x)) in |- *.
    ipso &left.
Qed.

Module inversion. (* Laws.addition.inversion *)

(* The subtraction ripples a borrow, so this is read through the values
 * modulo [W.modulus], as the other laws are.
 *)
(* Laws.addition.inversion.subtraction *)
Theorem subtraction : forall (x : W.T) (y : W.T), (x - y) + y = x.
Proof.
  intros x y.
  lemma facto : W.convert.into.nat0.fast ((&x - &y) + &y) = W.convert.into.nat0.fast &x.
  {
    leibniz (W.conversion.addition (&x - &y) &y) in |- *.
    ipso (W.conversion.subtraction &x &y).
  }
  ipso (W.conversion.injectivity &facto).
Qed.

End inversion. (* Laws.addition.inversion *)

End addition. (* Laws.addition *)

Module subtraction. (* Laws.subtraction *)

(* Adding [- y] to both sides of [addition.inversion.subtraction]. *)
(* Laws.subtraction.specification *)
Theorem specification : forall (x : W.T) (y : W.T), x - y = x + (- y).
Proof.
  intros x y.
  let proof shifted : ((&x - &y) + &y) + (- &y) = &x + (- &y)
    := congru (fun (z : W.T) . z + (- &y)), (addition.inversion.subtraction &x &y).
  match (addition.inverse &y) with | _ r end.
  match (addition.identity (&x - &y)) with | _ i end.
  leibniz (addition.associativity (&x - &y) &y (- &y)), &r, &i in &shifted.
  ipso &shifted.
Qed.

Module inversion. (* Laws.subtraction.inversion *)

(* Laws.subtraction.inversion.addition *)
Theorem addition : forall (x : W.T) (y : W.T), (x + y) - y = x.
Proof.
  intros x y.
  match (addition.inverse &y) with | _ r end.
  match (addition.identity &x) with | _ i end.
  leibniz
    (subtraction.specification (&x + &y) &y),
    (addition.associativity &x &y (- &y)),
    &r,
    &i
    in |- *.
  quod idem est.
Qed.

End inversion. (* Laws.subtraction.inversion *)

Module right. (* Laws.subtraction.right *)

(* Laws.subtraction.right.identity *)
Theorem identity : forall (x : W.T), x - W.Zero = x.
Proof.
  intros x.
  match (addition.identity (&x - W.Zero)) with | _ i end.
  leibniz <- &i in |- *.
  ipso (addition.inversion.subtraction &x W.Zero).
Qed.

End right. (* Laws.subtraction.right *)

End subtraction. (* Laws.subtraction *)

Module multiplication. (* Laws.multiplication *)

(* Laws.multiplication.associativity *)
Theorem associativity
  : forall (x : W.T) (y : W.T) (z : W.T), (x * y) * z = x * (y * z).
Proof.
  intros x y z.
  lemma facto : W.convert.into.nat0.fast ((&x * &y) * &z) = W.convert.into.nat0.fast (&x * (&y * &z)).
  {
    leibniz
      (W.conversion.multiplication (&x * &y) &z),
      (W.conversion.multiplication &x &y),
      (W.conversion.multiplication &x (&y * &z)),
      (W.conversion.multiplication &y &z)
      in |- *.
    mutatis mutandis in |- *.
    let a := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x) in |- *.
    let b := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &y) in |- *.
    let c := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &z) in |- *.
    let d := Nat.Fast.convert.into.nat W.modulus in |- *.
    leibniz
      (Nat0.modulo.product.left.absorption (&a * &b)%n0 &c &d),
      (Nat0.modulo.product.right.absorption &a (&b * &c)%n0 &d),
      (Nat0.multiplication.associativity &a &b &c)
      in |- *.
    quod idem est.
  }
  ipso (W.conversion.injectivity &facto).
Qed.

(* Laws.multiplication.commutativity *)
Theorem commutativity : forall (x : W.T) (y : W.T), x * y = y * x.
Proof.
  intros x y.
  lemma facto : W.convert.into.nat0.fast (&x * &y) = W.convert.into.nat0.fast (&y * &x).
  {
    leibniz
      (W.conversion.multiplication &x &y),
      (W.conversion.multiplication &y &x),
      (Nat0.Fast.multiplication.commutativity (W.convert.into.nat0.fast &x) (W.convert.into.nat0.fast &y))
      in |- *.
    quod idem est.
  }
  ipso (W.conversion.injectivity &facto).
Qed.

(* Laws.multiplication.identity *)
Theorem identity : forall (x : W.T), (W.One * x = x) /\ (x * W.One = x).
Proof.
  intros x.
  lemma left : W.One * &x = &x.
  {
    lemma facto : W.convert.into.nat0.fast (W.One * &x) = W.convert.into.nat0.fast &x.
    {
      match (Nat0.Fast.multiplication.identity (W.convert.into.nat0.fast &x)) with | left _ end.
      leibniz (W.conversion.multiplication W.One &x), W.conversion.one, &left in |- *.
      let proof bound := W.conversion.boundedness &x.
      mutatis mutandis in &bound |- *.
      ipso
        (Nat0.modulo.identity
          (Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x))
          (Nat.Fast.convert.into.nat W.modulus) &bound).
    }
    ipso (W.conversion.injectivity &facto).
  }
  divide et impera.
  - ipso &left.
  - leibniz (multiplication.commutativity &x W.One) in |- *.
    ipso &left.
Qed.

(* Laws.multiplication.annihilation *)
Theorem annihilation : forall (x : W.T), (W.Zero * x = W.Zero) /\ (x * W.Zero = W.Zero).
Proof.
  intros x.
  lemma right : &x * W.Zero = W.Zero.
  {
    lemma facto : W.convert.into.nat0.fast (&x * W.Zero) = W.convert.into.nat0.fast W.Zero.
    {
      match (Nat0.Fast.multiplication.annihilation (W.convert.into.nat0.fast &x)) with | _ r end.
      lemma positive : (0 < Nat0.Fast.Positive W.modulus)%nat0_fast.
      {
        simpl Nat0.Fast.LessThan in |- *.
        exists W.modulus.
        ipso (refl (Nat0.Fast.Positive W.modulus)).
      }
      leibniz (W.conversion.multiplication &x W.Zero), W.conversion.zero, &r in |- *.
      mutatis mutandis in &positive |- *.
      ipso (Nat0.modulo.identity Nat0.Zero (Nat.Fast.convert.into.nat W.modulus) &positive).
    }
    ipso (W.conversion.injectivity &facto).
  }
  divide et impera.
  - leibniz (multiplication.commutativity W.Zero &x) in |- *.
    ipso &right.
  - ipso &right.
Qed.

Module left. (* Laws.multiplication.left *)

Module distributivity. (* Laws.multiplication.left.distributivity *)

Module over. (* Laws.multiplication.left.distributivity.over *)

(* Laws.multiplication.left.distributivity.over.addition *)
Theorem addition
  : forall (x : W.T) (y : W.T) (z : W.T), x * (y + z) = (x * y) + (x * z).
Proof.
  intros x y z.
  lemma facto : W.convert.into.nat0.fast (&x * (&y + &z)) = W.convert.into.nat0.fast ((&x * &y) + (&x * &z)).
  {
    leibniz
      (W.conversion.multiplication &x (&y + &z)),
      (W.conversion.addition &y &z),
      (W.conversion.addition (&x * &y) (&x * &z)),
      (W.conversion.multiplication &x &y),
      (W.conversion.multiplication &x &z)
      in |- *.
    mutatis mutandis in |- *.
    let a := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &x) in |- *.
    let b := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &y) in |- *.
    let c := Nat0.Fast.convert.into.nat0 (W.convert.into.nat0.fast &z) in |- *.
    let d := Nat.Fast.convert.into.nat W.modulus in |- *.
    match (Nat0.multiplication.distributivity.over.addition &a &b &c) with | spread _ end.
    leibniz
      (Nat0.modulo.product.right.absorption &a (&b + &c)%n0 &d),
      &spread,
      (Nat0.modulo.sum.left.absorption (&a * &b)%n0 ((&a * &c) %. &d)%n0 &d),
      (Nat0.modulo.sum.right.absorption (&a * &b)%n0 (&a * &c)%n0 &d)
      in |- *.
    quod idem est.
  }
  ipso (W.conversion.injectivity &facto).
Qed.

End over. (* Laws.multiplication.left.distributivity.over *)

End distributivity. (* Laws.multiplication.left.distributivity *)

(* [(- x) * y + x * y] is [y * (- x + x)], which is zero, so [(- x) * y] is
 * the inverse of [x * y].
 *)
(* Laws.multiplication.left.negation *)
Theorem negation : forall (x : W.T) (y : W.T), (- x) * y = - (x * y).
Proof.
  intros x y.
  lemma sum : (- &x) * &y + &x * &y = W.Zero.
  {
    leibniz
      (multiplication.commutativity (- &x) &y),
      (multiplication.commutativity &x &y),
      <- (multiplication.left.distributivity.over.addition &y (- &x) &x)
      in |- *.
    match (addition.inverse &x) with | l _ end.
    leibniz &l in |- *.
    match (multiplication.annihilation &y) with | _ r end.
    ipso &r.
  }
  match (addition.identity ((- &x) * &y)) with | _ i end.
  leibniz <- &i in |- *.
  match (addition.inverse (&x * &y)) with | _ r end.
  leibniz <- &r in |- *.
  leibniz <- (addition.associativity ((- &x) * &y) (&x * &y) (- (&x * &y))), &sum in |- *.
  match (addition.identity (- (&x * &y))) with | l _ end.
  ipso &l.
Qed.

End left. (* Laws.multiplication.left *)

Module right. (* Laws.multiplication.right *)

Module distributivity. (* Laws.multiplication.right.distributivity *)

Module over. (* Laws.multiplication.right.distributivity.over *)

(* Laws.multiplication.right.distributivity.over.addition *)
Theorem addition
  : forall (x : W.T) (y : W.T) (z : W.T), (y + z) * x = (y * x) + (z * x).
Proof.
  intros x y z.
  leibniz
    (multiplication.commutativity (&y + &z) &x),
    (multiplication.commutativity &y &x),
    (multiplication.commutativity &z &x)
    in |- *.
  ipso (multiplication.left.distributivity.over.addition &x &y &z).
Qed.

End over. (* Laws.multiplication.right.distributivity.over *)

End distributivity. (* Laws.multiplication.right.distributivity *)

(* Laws.multiplication.right.negation *)
Theorem negation : forall (x : W.T) (y : W.T), x * (- y) = - (x * y).
Proof.
  intros x y.
  leibniz
    (multiplication.commutativity &x (- &y)),
    (multiplication.left.negation &y &x),
    (multiplication.commutativity &y &x)
    in |- *.
  quod idem est.
Qed.

End right. (* Laws.multiplication.right *)

Module distributivity. (* Laws.multiplication.distributivity *)

Module over. (* Laws.multiplication.distributivity.over *)

(* Laws.multiplication.distributivity.over.addition *)
Theorem addition
  : forall (x : W.T) (y : W.T) (z : W.T),
      (x * (y + z) = (x * y) + (x * z)) /\ ((y + z) * x = (y * x) + (z * x)).
Proof.
  intros x y z.
  divide et impera.
  - ipso (multiplication.left.distributivity.over.addition  &x &y &z).
  - ipso (multiplication.right.distributivity.over.addition &x &y &z).
Qed.

End over. (* Laws.multiplication.distributivity.over *)

End distributivity. (* Laws.multiplication.distributivity *)

End multiplication. (* Laws.multiplication *)

End Laws.
