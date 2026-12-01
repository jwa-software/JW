(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The umbrella under guard, and nothing else that it owes a client. The one
 * other import is a tactic language, not a type: some guards below are proved
 * rather than stated, and [Tactics.Equation] is what writes them. A type this
 * file can name only because it imported it would defeat the guard.
 *)
From JW Require Import Data.Number.All.
From JW Require Import Tactics.Equation.

Definition data_number_all_delivers
  : Nat -> Nat0 -> Integer -> ~ Falsum -> Verum
  := fun (_ : Nat) (_ : Nat0) (_ : Integer) (_ : ~ Falsum) . I.

Definition data_number_all_delivers_operations
  : Integer
  := (Integer.Zero + Integer.Negative Nat.One * Integer.Positive Nat.One)%z.

Definition data_number_all_delivers_well_founded
  : forall (m : Nat) (n : Nat0) (x : Integer),
      Accessible Nat.LessThan m
  := fun (m : Nat) (n : Nat0) (x : Integer) . WellFounded.accessibility m.

Definition data_number_all_delivers_well_founded_with_zero
  : forall (n : Nat0), Accessible Nat0.LessThan n
  := fun (n : Nat0) . WellFounded.accessibility n.

Definition data_number_all_delivers_nat_equality_decidability
  : forall (m : Nat) (n : Nat), m = n \/ ~ (m = n)
  := Nat.equality.decidability.

Definition data_number_all_delivers_nat_equality_uniqueness
  : forall (m : Nat) (n : Nat) (p : m = n) (q : m = n), p = q
  := Nat.equality.uniqueness.

Definition data_number_all_delivers_nat0_addition_conicality
  : forall (m : Nat0) (n : Nat0),
      (m + n)%n0 = Nat0.Zero -> m = Nat0.Zero /\ n = Nat0.Zero
  := Nat0.addition.conicality.

Definition data_number_all_delivers_nat0_multiplication_integrality
  : forall (m : Nat0) (n : Nat0),
      (m * n)%n0 = Nat0.Zero -> m = Nat0.Zero \/ n = Nat0.Zero
  := Nat0.multiplication.integrality.

Definition data_number_all_delivers_gcd_zero
  : forall (a : Nat0), Nat0.gcd a Nat0.Zero = a
  := Nat0.gcd.zero.

Definition data_number_all_delivers_gcd_recurrence
  : forall (a : Nat0) (q : Nat),
      Nat0.gcd a (Nat0.Positive q)
      = Nat0.gcd (Nat0.Positive q) (Nat0.modulo a q)
  := Nat0.gcd.recurrence.

(* The gcds and [Rational] evaluate, checked by reflexivity: if either gcd
 * stops reducing, every [Rational] stops with it, and these fail.
 *)
Definition data_number_all_delivers_gcd_computes
  : Nat0.gcd 6%n0 4%n0 = 2%n0
  := Identity.reflexivity _.

Definition data_number_all_delivers_gcd_nat_computes
  : Nat0.gcd.nat 6%n0 4%n = 2%n
  := Identity.reflexivity _.

Definition data_number_all_delivers_nat0_divisibility_remainder
  : forall (n : Nat0) (d : Nat), Nat0.Divides (Nat0.Positive d) n <-> Nat0.modulo n d = Nat0.Zero
  := Nat0.divisibility.remainder.

Definition data_number_all_delivers_nat0_divisibility_reflection
  : forall (d : Nat0) (n : Nat0), Nat0.divides d n = true <-> Nat0.Divides d n
  := Nat0.divisibility.reflection.

Definition data_number_all_delivers_nat0_parity_even_reflection
  : forall (n : Nat0), Nat0.is_even n = true <-> Nat0.Even n
  := Nat0.parity.even.reflection.

Definition data_number_all_delivers_nat0_parity_odd_reflection
  : forall (n : Nat0), Nat0.is_odd n = true <-> Nat0.Odd n
  := Nat0.parity.odd.reflection.

Definition data_number_all_delivers_nat0_parity_exclusion
  : forall (n : Nat0), ~ (Nat0.Even n /\ Nat0.Odd n)
  := Nat0.parity.exclusion.

Definition data_number_all_delivers_nat0_coprimality_reflection
  : forall (a : Nat0) (b : Nat0), Nat0.coprime a b = true <-> Nat0.Coprime a b
  := Nat0.coprimality.reflection.

Definition data_number_all_computes_nat0_divides
  : Nat0.divides 3%n0 12%n0 = true
    /\ Nat0.divides 5%n0 12%n0 = false
    /\ Nat0.divides 0%n0 0%n0 = true
    /\ Nat0.divides 0%n0 7%n0 = false
  := conjoin (Identity.reflexivity _),
     (conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _), (Identity.reflexivity _))).

Definition data_number_all_computes_nat0_parity
  : Nat0.is_even 6%n0 = true
    /\ Nat0.is_even 7%n0 = false
    /\ Nat0.is_odd 7%n0 = true
    /\ Nat0.is_odd 0%n0 = false
  := conjoin (Identity.reflexivity _),
     (conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _), (Identity.reflexivity _))).

Definition data_number_all_computes_nat0_coprime
  : Nat0.coprime 8%n0 15%n0 = true /\ Nat0.coprime 6%n0 9%n0 = false
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_number_all_delivers_nat_order_discreteness
  : forall (m : Nat) (n : Nat), (m < Nat.Successor n)%n <-> (m <= n)%n
  := Nat.order.discreteness.

Definition data_number_all_delivers_nat0_divisibility_bound
  : forall (d : Nat0) (n : Nat),
      Nat0.Divides d (Nat0.Positive n) -> (d <= Nat0.Positive n)%n0
  := Nat0.divisibility.bound.

Definition data_number_all_delivers_nat0_trial_specification
  : forall (n : Nat0) (d : Nat),
      Nat0.trial n d = true
      <-> forsome (e : Nat), (e <= d)%n /\ Nat0.Divides (Nat0.Positive (Nat.Successor e)) n
  := Nat0.trial.specification.

Definition data_number_all_delivers_nat0_primality_reflection
  : forall (n : Nat0), Nat0.is_prime n = true <-> Nat0.Prime n
  := Nat0.primality.reflection.

Definition data_number_all_computes_nat0_is_prime
  : Nat0.is_prime 0%n0 = false
    /\ Nat0.is_prime 1%n0 = false
    /\ Nat0.is_prime 2%n0 = true
    /\ Nat0.is_prime 9%n0 = false
    /\ Nat0.is_prime 13%n0 = true
  := conjoin (Identity.reflexivity _),
     (conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _),
       (conjoin (Identity.reflexivity _), (Identity.reflexivity _)))).

Definition data_number_all_delivers_nat0_compositeness_reflection
  : forall (n : Nat0), Nat0.is_composite n = true <-> Nat0.Composite n
  := Nat0.compositeness.reflection.

Definition data_number_all_delivers_nat0_primality_dichotomy
  : forall (n : Nat0),
      (Nat0.Positive Nat.One < n)%n0 -> Nat0.Prime n \/ Nat0.Composite n
  := Nat0.primality.dichotomy.

Definition data_number_all_delivers_nat0_primality_parity
  : forall (p : Nat0),
      Nat0.Prime p -> Nat0.Even p -> p = Nat0.Positive (Nat.Successor Nat.One)
  := Nat0.primality.parity.

Definition data_number_all_delivers_nat0_primality_coprimality
  : forall (p : Nat0) (n : Nat0),
      Nat0.Prime p -> ~ (Nat0.Divides p n) -> Nat0.Coprime p n
  := Nat0.primality.coprimality.

Definition data_number_all_computes_nat0_is_composite
  : Nat0.is_composite 1%n0 = false
    /\ Nat0.is_composite 2%n0 = false
    /\ Nat0.is_composite 9%n0 = true
    /\ Nat0.is_composite 13%n0 = false
  := conjoin (Identity.reflexivity _),
     (conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _), (Identity.reflexivity _))).

Definition data_number_all_delivers_nat0_fibonacci_zero
  : Nat0.fibonacci Nat0.Zero = Nat0.Zero
  := Nat0.fibonacci.zero.

Definition data_number_all_delivers_nat0_fibonacci_one
  : Nat0.fibonacci (Nat0.Positive Nat.One) = Nat0.Positive Nat.One
  := Nat0.fibonacci.one.

Definition data_number_all_delivers_nat0_fibonacci_recurrence
  : forall (n : Nat0),
      Nat0.fibonacci (Nat0.inc (Nat0.inc n))
      = (Nat0.fibonacci (Nat0.inc n) + Nat0.fibonacci n)%n0
  := Nat0.fibonacci.recurrence.

Definition data_number_all_delivers_nat0_fibonacci_monotonicity
  : forall (n : Nat0), (Nat0.fibonacci n <= Nat0.fibonacci (Nat0.inc n))%n0
  := Nat0.fibonacci.monotonicity.

Definition data_number_all_delivers_nat0_fibonacci_coprimality
  : forall (n : Nat0), Nat0.Coprime (Nat0.fibonacci n) (Nat0.fibonacci (Nat0.inc n))
  := Nat0.fibonacci.coprimality.

Definition data_number_all_delivers_nat0_fibonacci_addition
  : forall (m : Nat0) (n : Nat0),
      Nat0.fibonacci (Nat0.inc (m + n)%n0)
      = (Nat0.fibonacci (Nat0.inc m) * Nat0.fibonacci (Nat0.inc n)
         + Nat0.fibonacci m * Nat0.fibonacci n)%n0
  := Nat0.fibonacci.addition.

Definition data_number_all_delivers_nat0_fibonacci_divisibility
  : forall (m : Nat0) (n : Nat0),
      Nat0.Divides m n -> Nat0.Divides (Nat0.fibonacci m) (Nat0.fibonacci n)
  := Nat0.fibonacci.divisibility.

Definition data_number_all_delivers_nat0_fibonacci_distributivity_over_gcd
  : forall (m : Nat0) (n : Nat0),
      Nat0.fibonacci (Nat0.gcd m n) = Nat0.gcd (Nat0.fibonacci m) (Nat0.fibonacci n)
  := Nat0.fibonacci.distributivity.over.gcd.

Definition data_number_all_computes_nat0_fibonacci
  : Nat0.fibonacci 2%n0 = 1%n0
    /\ Nat0.fibonacci 10%n0 = 55%n0
    /\ Nat0.gcd (Nat0.fibonacci 12%n0) (Nat0.fibonacci 8%n0) = Nat0.fibonacci 4%n0
  := conjoin (Identity.reflexivity _),
     (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Definition data_number_all_delivers_integer_divisibility_magnitude
  : forall (d : Integer) (n : Integer),
      Integer.Divides d n <-> Nat0.Divides (Integer.abs d) (Integer.abs n)
  := Integer.divisibility.magnitude.

Definition data_number_all_delivers_integer_divisibility_reflection
  : forall (d : Integer) (n : Integer), Integer.divides d n = true <-> Integer.Divides d n
  := Integer.divisibility.reflection.

Definition data_number_all_delivers_integer_parity_even_magnitude
  : forall (n : Integer), Integer.Even n <-> Nat0.Even (Integer.abs n)
  := Integer.parity.even.magnitude.

Definition data_number_all_delivers_integer_parity_even_reflection
  : forall (n : Integer), Integer.is_even n = true <-> Integer.Even n
  := Integer.parity.even.reflection.

Definition data_number_all_delivers_integer_parity_odd_magnitude
  : forall (n : Integer), Integer.Odd n <-> Nat0.Odd (Integer.abs n)
  := Integer.parity.odd.magnitude.

Definition data_number_all_delivers_integer_parity_odd_reflection
  : forall (n : Integer), Integer.is_odd n = true <-> Integer.Odd n
  := Integer.parity.odd.reflection.

Definition data_number_all_delivers_integer_parity_exclusion
  : forall (n : Integer), ~ (Integer.Even n /\ Integer.Odd n)
  := Integer.parity.exclusion.

Definition data_number_all_delivers_integer_coprimality_reflection
  : forall (a : Integer) (b : Integer), Integer.coprime a b = true <-> Integer.Coprime a b
  := Integer.coprimality.reflection.

Definition data_number_all_computes_integer_deciders
  : Integer.divides (-3)%z 12%z = true
    /\ Integer.is_odd (-7)%z = true
    /\ Integer.is_even (-7)%z = false
    /\ Integer.coprime (-8)%z 15%z = true
  := conjoin (Identity.reflexivity _),
     (conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _), (Identity.reflexivity _))).

Definition data_number_all_delivers_rational_make_computes
  : Rational.numerator (Rational.make 6%z 4%n) = 3%z
    /\ Rational.denominator (Rational.make 6%z 4%n) = 2%n
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_number_all_delivers_rational_addition_computes
  : Rational.numerator (Rational.add (Rational.make 1%z 2%n) (Rational.make 1%z 3%n)) = 5%z
    /\ Rational.denominator (Rational.add (Rational.make 1%z 2%n) (Rational.make 1%z 3%n)) = 6%n
  := conjoin (Identity.reflexivity _), (Identity.reflexivity _).

Definition data_number_all_delivers_integer_subtraction_notation
  : (3 - 5)%z = (-2)%z /\ ((1 - 2) - 3)%z = (-4)%z /\ ((-3) - 2)%z = (-5)%z
  := conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Definition data_number_all_delivers_rational_subtraction_notation
  : Rational.numerator ((Rational.make 1%z 2%n) - (Rational.make 1%z 3%n))%q = 1%z
    /\ Rational.denominator ((Rational.make 1%z 2%n) - (Rational.make 1%z 3%n))%q = 6%n
    /\ Rational.numerator (- (Rational.make 1%z 2%n))%q = (-1)%z
  := conjoin (Identity.reflexivity _),
      (conjoin (Identity.reflexivity _), (Identity.reflexivity _)).

Definition data_number_all_delivers_integer_subtraction_specification
  : forall (m : Integer) (n : Integer), (m - n)%z = (m + Integer.negate n)%z
  := Integer.subtraction.specification.

Definition data_number_all_delivers_integer_subtraction_inversion_addition
  : forall (m : Integer) (n : Integer), ((m + n) - n)%z = m
  := Integer.subtraction.inversion.addition.

Definition data_number_all_delivers_integer_addition_inversion_subtraction
  : forall (m : Integer) (n : Integer), ((m - n) + n)%z = m
  := Integer.addition.inversion.subtraction.

Definition data_number_all_delivers_integer_subtraction_right_identity
  : forall (n : Integer), (n - Integer.Zero)%z = n
  := Integer.subtraction.right.identity.

Definition data_number_all_delivers_integer_subtraction_annihilation
  : forall (n : Integer), (n - n)%z = Integer.Zero
  := Integer.subtraction.annihilation.

Definition data_number_all_delivers_rational_subtraction_specification
  : forall (x : Rational) (y : Rational), (x - y)%q = (x + Rational.negate y)%q
  := Rational.subtraction.specification.

Definition data_number_all_delivers_rational_subtraction_inversion_addition
  : forall (x : Rational) (y : Rational), ((x + y) - y)%q = x
  := Rational.subtraction.inversion.addition.

Definition data_number_all_delivers_rational_addition_inversion_subtraction
  : forall (x : Rational) (y : Rational), ((x - y) + y)%q = x
  := Rational.addition.inversion.subtraction.

Definition data_number_all_delivers_rational_subtraction_right_identity
  : forall (x : Rational), (x - Rational.Zero)%q = x
  := Rational.subtraction.right.identity.

Definition data_number_all_delivers_rational_subtraction_annihilation
  : forall (x : Rational), (x - x)%q = Rational.Zero
  := Rational.subtraction.annihilation.

Definition data_number_all_delivers_gcd_divisibility
  : forall (b : Nat0) (a : Nat0),
      Nat0.Divides (Nat0.gcd a b) a
      /\ Nat0.Divides (Nat0.gcd a b) b
  := Nat0.gcd.divisibility.

Definition data_number_all_delivers_gcd_left_right_divisibility
  : forall (a : Nat0) (b : Nat0),
      Nat0.Divides (Nat0.gcd a b) a
      /\ Nat0.Divides (Nat0.gcd a b) b
  := fun (a : Nat0) (b : Nat0) .
      conjoin
        (Nat0.gcd.left.divisibility a b), (Nat0.gcd.right.divisibility a b).

Definition data_number_all_delivers_gcd_universality
  : forall (b : Nat0) (a : Nat0) (d : Nat0),
      Nat0.Divides d a ->
      Nat0.Divides d b -> Nat0.Divides d (Nat0.gcd a b)
  := Nat0.gcd.universality.

Definition data_number_all_delivers_gcd_nat
  : forall (q : Nat) (a : Nat0),
      Nat0.gcd a (Nat0.Positive q)
      = Nat0.Positive (Nat0.gcd.nat a q)
  := Nat0.gcd.nat.specification.

Definition data_number_all_delivers_integer_divide
  : forall (x : Integer) (d : Nat),
      Integer.abs (Integer.divide x d) = Nat0.divide (Integer.abs x) d
  := Integer.division.magnitude.

Definition data_number_all_delivers_well_founded_magnitude
  : forall (x : Integer),
      Accessible (Induced Nat0.LessThan Integer.abs) x
  := fun (x : Integer) . WellFounded.accessibility x.

Definition data_number_all_delivers_divide_nat_safe
  : forall (d : Nat) (g : Nat)
      (h : Nat0.Divides (Nat0.Positive g) (Nat0.Positive d)),
      Nat0.Positive (Nat0.divide.nat.safe d g h)
      = Nat0.divide (Nat0.Positive d) g
  := Nat0.divide.nat.safe.specification.

Definition data_number_all_delivers_gcd_nat_left_divisibility
  : forall (a : Nat0) (q : Nat),
      Nat0.Divides (Nat0.Positive (Nat0.gcd.nat a q)) a
  := Nat0.gcd.nat.left.divisibility.

Definition data_number_all_delivers_gcd_nat_right_divisibility
  : forall (a : Nat0) (q : Nat),
      Nat0.Divides
        (Nat0.Positive (Nat0.gcd.nat a q)) (Nat0.Positive q)
  := Nat0.gcd.nat.right.divisibility.

Definition data_number_all_delivers_gcd_nat_divisibility
  : forall (a : Nat0) (q : Nat),
      Nat0.Divides (Nat0.Positive (Nat0.gcd.nat a q)) a
      /\ Nat0.Divides
          (Nat0.Positive (Nat0.gcd.nat a q)) (Nat0.Positive q)
  := Nat0.gcd.nat.divisibility.

Definition data_number_all_delivers_multiplication_right_order_extensivity
  : forall (k : Nat) (n : Nat0),
      Nat0.LessOrEqual n (Nat0.mul (Nat0.Positive k) n)
  := Nat0.multiplication.right.order.extensivity.

Definition data_number_all_delivers_division_uniqueness
  : forall (n : Nat0) (d : Nat) (m : Nat0) (r : Nat0),
      (Nat0.add (Nat0.mul m (Nat0.Positive d)) r = n
        /\ Nat0.LessThan r (Nat0.Positive d))
      -> Nat0.divide n d = m /\ Nat0.modulo n d = r
  := Nat0.division.uniqueness.

Definition data_number_all_delivers_division_invariance
  : forall (n : Nat0) (d : Nat) (k : Nat),
      Nat0.divide
        (Nat0.mul (Nat0.Positive k) n) (Nat.mul k d)
      = Nat0.divide n d
  := Nat0.division.invariance.

Definition data_number_all_delivers_modulo_homogeneity
  : forall (n : Nat0) (d : Nat) (k : Nat),
      Nat0.modulo
        (Nat0.mul (Nat0.Positive k) n) (Nat.mul k d)
      = Nat0.mul (Nat0.Positive k) (Nat0.modulo n d)
  := Nat0.modulo.homogeneity.

Definition data_number_all_delivers_gcd_left_distributivity_multiplication
  : forall (k : Nat) (b : Nat0) (a : Nat0),
      Nat0.mul (Nat0.Positive k) (Nat0.gcd a b)
      = Nat0.gcd
          (Nat0.mul (Nat0.Positive k) a)
          (Nat0.mul (Nat0.Positive k) b)
  := Nat0.gcd.left.distributivity.multiplication.

Definition data_number_all_delivers_gcd_nat_left_distributivity_multiplication
  : forall (k : Nat) (q : Nat) (a : Nat0),
      Nat.mul k (Nat0.gcd.nat a q)
      = Nat0.gcd.nat
          (Nat0.mul (Nat0.Positive k) a) (Nat.mul k q)
  := Nat0.gcd.nat.left.distributivity.multiplication.

Definition data_number_all_delivers_divide_nat_safe_congruence
  : forall (d1 : Nat) (g1 : Nat)
      (h1 : Nat0.Divides
              (Nat0.Positive g1) (Nat0.Positive d1))
      (d2 : Nat) (g2 : Nat)
      (h2 : Nat0.Divides
              (Nat0.Positive g2) (Nat0.Positive d2)),
      Nat0.divide (Nat0.Positive d1) g1
      = Nat0.divide (Nat0.Positive d2) g2
      -> Nat0.divide.nat.safe d1 g1 h1
        = Nat0.divide.nat.safe d2 g2 h2
  := Nat0.divide.nat.safe.congruence.

Definition data_number_all_delivers_division_exactness
  : forall (n : Nat0) (d : Nat),
      Nat0.Divides (Nat0.Positive d) n
      -> Nat0.mul (Nat0.divide n d) (Nat0.Positive d) = n
  := Nat0.division.exactness.

Definition data_number_all_delivers_gcd_nat_exhaustiveness
  : forall (a : Nat0) (q : Nat),
      Nat0.gcd.nat
        (Nat0.divide a (Nat0.gcd.nat a q))
        (Nat0.divide.nat.safe q (Nat0.gcd.nat a q)
          (Nat0.gcd.nat.right.divisibility a q))
      = Nat.One
  := Nat0.gcd.nat.exhaustiveness.

Definition data_number_all_delivers_gcd_multiplication_cancellation
  : forall (p : Nat0) (q : Nat0) (r : Nat0),
      Nat0.Divides p (Nat0.mul q r)
      -> Nat0.gcd p q = Nat0.Positive Nat.One
      -> Nat0.Divides p r
  := Nat0.gcd.multiplication.cancellation.

Definition data_number_all_delivers_gcd_commutativity
  : forall (a : Nat0) (b : Nat0),
      Nat0.gcd a b = Nat0.gcd b a
  := Nat0.gcd.commutativity.

Definition data_number_all_delivers_integer_multiplication_magnitude
  : forall (m : Integer) (n : Integer),
      Integer.abs (Integer.mul m n)
      = Nat0.mul (Integer.abs m) (Integer.abs n)
  := Integer.multiplication.magnitude.

Definition data_number_all_delivers_integer_division_invariance
  : forall (x : Integer) (d : Nat) (k : Nat),
      Integer.divide (Integer.mul (Integer.Positive k) x) (Nat.mul k d)
      = Integer.divide x d
  := Integer.division.invariance.

Definition data_number_all_delivers_integer_division_exactness
  : forall (x : Integer) (d : Nat),
      Nat0.Divides (Nat0.Positive d) (Integer.abs x)
      -> Integer.mul (Integer.divide x d) (Integer.Positive d) = x
  := Integer.division.exactness.

Definition data_number_all_delivers_integer_division_exhaustiveness
  : forall (x : Integer) (d : Nat),
      Nat0.gcd.nat
        (Integer.abs
          (Integer.divide x (Nat0.gcd.nat (Integer.abs x) d)))
        (Nat0.divide.nat.safe d
          (Nat0.gcd.nat (Integer.abs x) d)
          (Nat0.gcd.nat.right.divisibility (Integer.abs x) d))
      = Nat.One
  := Integer.division.exhaustiveness.

Definition data_number_all_delivers_integer_multiplication_cancellation
  : forall (k : Integer) (m : Integer) (n : Integer),
      ~ (k = Integer.Zero)
      -> Integer.mul k m = Integer.mul k n
      -> m = n
  := Integer.multiplication.cancellation.

Definition data_number_all_delivers_integer_multiplication_interchange
  : forall (a : Integer) (b : Integer) (c : Integer) (d : Integer),
      Integer.mul (Integer.mul a b) (Integer.mul c d)
      = Integer.mul (Integer.mul a c) (Integer.mul b d)
  := Integer.multiplication.interchange.

Definition data_number_all_delivers_integer_multiplication_positive_homomorphism
  : forall (m : Nat) (n : Nat),
      Integer.mul (Integer.Positive m) (Integer.Positive n)
      = Integer.Positive (Nat.mul m n)
  := Integer.multiplication.positive.homomorphism.

Definition data_number_all_delivers_rational_numerator
  : Rational -> Integer
  := Rational.numerator.

Definition data_number_all_delivers_rational_denominator
  : Rational -> Nat
  := Rational.denominator.

Definition data_number_all_delivers_rational_make
  : Integer -> Nat -> Rational
  := Rational.make.

Definition data_number_all_delivers_rational_negate
  : Rational -> Rational
  := Rational.negate.

Definition data_number_all_delivers_rational_add
  : Rational -> Rational -> Rational
  := Rational.add.

Definition data_number_all_delivers_rational_sub
  : Rational -> Rational -> Rational
  := Rational.sub.

Definition data_number_all_delivers_rational_mul
  : Rational -> Rational -> Rational
  := Rational.mul.

Definition data_number_all_delivers_rational_inverse
  : Rational -> Option Rational
  := Rational.inverse.

Definition data_number_all_delivers_rational_make_invariance
  : forall (n : Integer) (d : Nat) (k : Nat),
      Rational.make (Integer.mul (Integer.Positive k) n) (Nat.mul k d)
      = Rational.make n d
  := Rational.make.invariance.

Definition data_number_all_delivers_rational_make_proportionality
  : forall (a : Integer) (b : Nat),
      Integer.mul (Rational.numerator (Rational.make a b)) (Integer.convert.from.nat b)
      = Integer.mul a
          (Integer.convert.from.nat (Rational.denominator (Rational.make a b)))
  := Rational.make.proportionality.

Definition data_number_all_delivers_rational_irreducibility
  : forall (x : Rational),
      Nat0.gcd.nat
        (Integer.abs (Rational.numerator x))
        (Rational.denominator x)
      = Nat.One
  := Rational.irreducibility.

Definition data_number_all_delivers_rational_extensionality
  : forall (x : Rational) (y : Rational),
      Rational.numerator x = Rational.numerator y
      -> Rational.denominator x = Rational.denominator y
      -> x = y
  := Rational.extensionality.

Definition data_number_all_delivers_rational_make_characterisation
  : forall (a : Integer) (b : Nat) (c : Integer) (d : Nat),
      Rational.make a b = Rational.make c d
      <-> Integer.mul a (Integer.convert.from.nat d)
          = Integer.mul c (Integer.convert.from.nat b)
  := Rational.make.characterisation.

Definition data_number_all_delivers_rational_zero
  : Rational
  := Rational.Zero.

Definition data_number_all_delivers_rational_one
  : Rational
  := Rational.One.

Definition data_number_all_delivers_rational_make_retraction
  : forall (x : Rational),
      Rational.make (Rational.numerator x) (Rational.denominator x) = x
  := Rational.make.retraction.

Definition data_number_all_delivers_rational_make_annihilation
  : forall (b : Nat), Rational.make Integer.Zero b = Rational.Zero
  := Rational.make.annihilation.

Definition data_number_all_delivers_rational_make_addition_homomorphism
  : forall (a : Integer) (b : Nat) (c : Integer) (d : Nat),
      Rational.add (Rational.make a b) (Rational.make c d)
      = Rational.make
          (Integer.add (Integer.mul a (Integer.convert.from.nat d))
                      (Integer.mul c (Integer.convert.from.nat b)))
          (Nat.mul b d)
  := Rational.make.addition.homomorphism.

Definition data_number_all_delivers_rational_make_multiplication_homomorphism
  : forall (a : Integer) (b : Nat) (c : Integer) (d : Nat),
      Rational.mul (Rational.make a b) (Rational.make c d)
      = Rational.make (Integer.mul a c) (Nat.mul b d)
  := Rational.make.multiplication.homomorphism.

Definition data_number_all_delivers_rational_make_negation_homomorphism
  : forall (a : Integer) (b : Nat),
      Rational.negate (Rational.make a b)
      = Rational.make (Integer.negate a) b
  := Rational.make.negation.homomorphism.

Definition data_number_all_delivers_rational_addition_associativity
  : forall (x : Rational) (y : Rational) (z : Rational),
      Rational.add (Rational.add x y) z = Rational.add x (Rational.add y z)
  := Rational.addition.associativity.

Definition data_number_all_delivers_rational_addition_commutativity
  : forall (x : Rational) (y : Rational),
      Rational.add x y = Rational.add y x
  := Rational.addition.commutativity.

Definition data_number_all_delivers_rational_addition_identity
  : forall (x : Rational),
      (Rational.add Rational.Zero x = x) /\ (Rational.add x Rational.Zero = x)
  := Rational.addition.identity.

Definition data_number_all_delivers_rational_addition_inverse
  : forall (x : Rational),
      (Rational.add (Rational.negate x) x = Rational.Zero)
      /\ (Rational.add x (Rational.negate x) = Rational.Zero)
  := Rational.addition.inverse.

Definition data_number_all_delivers_rational_addition_cancellativity
  : forall (m : Rational) (n : Rational) (k : Rational),
      (Rational.add m n = Rational.add m k -> n = k)
      /\ (Rational.add m n = Rational.add k n -> m = k)
  := Rational.addition.cancellativity.

Definition data_number_all_delivers_rational_multiplication_associativity
  : forall (x : Rational) (y : Rational) (z : Rational),
      Rational.mul (Rational.mul x y) z = Rational.mul x (Rational.mul y z)
  := Rational.multiplication.associativity.

Definition data_number_all_delivers_rational_multiplication_commutativity
  : forall (x : Rational) (y : Rational),
      Rational.mul x y = Rational.mul y x
  := Rational.multiplication.commutativity.

Definition data_number_all_delivers_rational_multiplication_identity
  : forall (x : Rational),
      (Rational.mul Rational.One x = x) /\ (Rational.mul x Rational.One = x)
  := Rational.multiplication.identity.

Definition data_number_all_delivers_rational_multiplication_left_annihilation
  : forall (x : Rational), Rational.mul Rational.Zero x = Rational.Zero
  := Rational.multiplication.left.annihilation.

Definition data_number_all_delivers_rational_multiplication_right_annihilation
  : forall (x : Rational), Rational.mul x Rational.Zero = Rational.Zero
  := Rational.multiplication.right.annihilation.

Definition data_number_all_delivers_rational_multiplication_distributivity
  : forall (x : Rational) (y : Rational) (z : Rational),
      (Rational.mul x (Rational.add y z)
        = Rational.add (Rational.mul x y) (Rational.mul x z))
      /\ (Rational.mul (Rational.add y z) x
          = Rational.add (Rational.mul y x) (Rational.mul z x))
  := Rational.multiplication.distributivity.over.addition.

Definition data_number_all_delivers_rational_inverse_specification
  : forall (x : Rational) (y : Rational),
      Rational.inverse x = Some y -> Rational.mul x y = Rational.One
  := Rational.inverse.specification.

Definition data_number_all_delivers_rational_less_or_equal
  : Rational -> Rational -> Prop
  := Rational.LessOrEqual.

Definition data_number_all_delivers_rational_characterisation
  : forall (x : Rational) (y : Rational),
      x = y
      <-> Integer.mul (Rational.numerator x)
                      (Integer.convert.from.nat (Rational.denominator y))
          = Integer.mul (Rational.numerator y)
                        (Integer.convert.from.nat (Rational.denominator x))
  := Rational.characterisation.

Definition data_number_all_delivers_rational_order_strict_transitivity
  : forall (x : Rational) (y : Rational) (z : Rational),
      Rational.LessThan x y
      -> Rational.LessThan y z
      -> Rational.LessThan x z
  := Rational.order.strict.transitivity.

Definition data_number_all_delivers_rational_make_order_strict_characterisation
  : forall (a : Integer) (b : Nat) (c : Integer) (d : Nat),
      Rational.LessThan (Rational.make a b) (Rational.make c d)
      <-> Integer.LessThan (Integer.mul a (Integer.convert.from.nat d))
                          (Integer.mul c (Integer.convert.from.nat b))
  := Rational.make.order.strict.characterisation.

Definition data_number_all_delivers_rational_addition_order_strict_monotonicity
  : forall (z : Rational) (x : Rational) (y : Rational),
      Rational.LessThan x y
      -> Rational.LessThan (Rational.add z x) (Rational.add z y)
  := Rational.addition.order.strict.monotonicity.

Definition data_number_all_delivers_rational_multiplication_left_order_strict_monotonicity
  : forall (z : Rational) (x : Rational) (y : Rational),
      Rational.LessThan Rational.Zero z
      -> Rational.LessThan x y
      -> Rational.LessThan (Rational.mul z x) (Rational.mul z y)
  := Rational.multiplication.left.order.strict.monotonicity.

Definition data_number_all_delivers_rational_comparison_specification
  : forall (x : Rational) (y : Rational),
      (Rational.compare x y = Comparison.Lt <-> Rational.LessThan x y)
      /\ (Rational.compare x y = Comparison.Eq <-> x = y)
  := Rational.comparison.specification.

Definition data_number_all_delivers_rational_comparison_antisymmetry
  : forall (x : Rational) (y : Rational),
      Rational.compare x y = Comparison.transpose (Rational.compare y x)
  := Rational.comparison.antisymmetry.

Definition data_number_all_delivers_rational_embedding_injectivity
  : forall (m : Integer) (n : Integer),
      Rational.convert.from.integer m = Rational.convert.from.integer n -> m = n
  := fun (m : Integer) (n : Integer) . @Rational.embedding.injectivity m n.

Definition data_number_all_delivers_rational_embedding_addition
  : forall (m : Integer) (n : Integer),
      Rational.convert.from.integer (Integer.add m n)
      = Rational.add (Rational.convert.from.integer m) (Rational.convert.from.integer n)
  := Rational.embedding.addition.

Definition data_number_all_delivers_rational_embedding_multiplication
  : forall (m : Integer) (n : Integer),
      Rational.convert.from.integer (Integer.mul m n)
      = Rational.mul (Rational.convert.from.integer m) (Rational.convert.from.integer n)
  := Rational.embedding.multiplication.

Definition data_number_all_delivers_rational_embedding_order
  : forall (m : Integer) (n : Integer),
      Integer.LessThan m n
      <-> Rational.LessThan (Rational.convert.from.integer m)
                            (Rational.convert.from.integer n)
  := Rational.embedding.order.

Definition data_number_all_delivers_gcd_nat_right_annihilation
  : forall (a : Nat0), Nat0.gcd.nat a Nat.One = Nat.One
  := Nat0.gcd.nat.right.annihilation.

Definition data_number_all_delivers_nat0_narrowing_nat_retraction
  : forall (p : Nat), Nat0.convert.into.nat p = Some p
  := Nat0.narrowing.nat.retraction.

Definition data_number_all_delivers_nat0_narrowing_nat_specification
  : forall (n : Nat0) (p : Nat), Nat0.convert.into.nat n = Some p <-> n = p
  := Nat0.narrowing.nat.specification.

Definition data_number_all_delivers_nat0_narrowing_nat_failure
  : forall (n : Nat0), Nat0.convert.into.nat n = None <-> n = Nat0.Zero
  := Nat0.narrowing.nat.failure.

Definition data_number_all_delivers_integer_narrowing_nat0_retraction
  : forall (n : Nat0), Integer.convert.into.nat0 n = Some n
  := Integer.narrowing.nat0.retraction.

Definition data_number_all_delivers_integer_narrowing_nat0_specification
  : forall (x : Integer) (n : Nat0), Integer.convert.into.nat0 x = Some n <-> x = n
  := Integer.narrowing.nat0.specification.

Definition data_number_all_delivers_integer_narrowing_nat0_failure
  : forall (x : Integer), Integer.convert.into.nat0 x = None <-> (x < Integer.Zero)%z
  := Integer.narrowing.nat0.failure.

Definition data_number_all_delivers_integer_narrowing_nat_retraction
  : forall (p : Nat), Integer.convert.into.nat p = Some p
  := Integer.narrowing.nat.retraction.

Definition data_number_all_delivers_integer_narrowing_nat_specification
  : forall (x : Integer) (p : Nat), Integer.convert.into.nat x = Some p <-> x = p
  := Integer.narrowing.nat.specification.

Definition data_number_all_delivers_integer_narrowing_nat_failure
  : forall (x : Integer), Integer.convert.into.nat x = None <-> (x <= Integer.Zero)%z
  := Integer.narrowing.nat.failure.

Definition data_number_all_delivers_nat_literal
  : 3%n = Nat.Successor (Nat.Successor Nat.One)
  := Identity.reflexivity _.

Definition data_number_all_delivers_nat_literal_hexadecimal
  : 0x1F%n = 31%n
  := Identity.reflexivity _.

Fail Definition data_number_all_refuses_nat_literal_zero
  : Nat
  := 0%n.

Definition data_number_all_delivers_nat0_literal
  : 3%n0 = Nat0.Positive 3%n
  := Identity.reflexivity _.

Definition data_number_all_delivers_nat0_literal_zero
  : 0%n0 = Nat0.Zero
  := Identity.reflexivity _.

#[warnings="-abstract-large-number"]
Definition data_number_all_delivers_nat0_literal_large
  : Nat0
  := 100000%n0.

Definition data_number_all_delivers_integer_literal_negative
  : (-5)%z = Integer.Negative 5%n
  := Identity.reflexivity _.

Definition data_number_all_delivers_integer_literal_hexadecimal
  : (-0x10)%z = (-16)%z
  := Identity.reflexivity _.

Definition data_number_all_delivers_integer_literal_zero
  : (-0)%z = Integer.Zero
  := Identity.reflexivity _.

#[warnings="-abstract-large-number"]
Definition data_number_all_delivers_integer_literal_large
  : Integer
  := (-100000)%z.

Definition data_number_all_delivers_integer_minimum_computes
  : Integer.min 3%z (-5)%z = (-5)%z
  := Identity.reflexivity _.

Definition data_number_all_delivers_integer_maximum_computes
  : Integer.max 3%z (-5)%z = 3%z
  := Identity.reflexivity _.

Definition data_number_all_delivers_bare_numeral
  := 3.

Definition data_number_all_delivers_bare_numeral_integer
  : data_number_all_delivers_bare_numeral = Integer.Positive 3%n
  := Identity.reflexivity _.

Definition data_number_all_delivers_numeral_expected_type
  : Nat0.add 3 4 = 7%n0
  := Identity.reflexivity _.

Definition data_number_all_delivers_rational_narrowing_integer_retraction
  : forall (n : Integer), Rational.convert.into.integer n = Some n
  := Rational.narrowing.integer.retraction.

Definition data_number_all_delivers_rational_narrowing_integer_specification
  : forall (x : Rational) (n : Integer), Rational.convert.into.integer x = Some n <-> x = n
  := Rational.narrowing.integer.specification.

Definition data_number_all_delivers_rational_narrowing_integer_failure
  : forall (x : Rational),
      Rational.convert.into.integer x = None <-> ~ (Rational.denominator x = Nat.One)
  := Rational.narrowing.integer.failure.

Definition data_number_all_delivers_rational_narrowing_nat0_retraction
  : forall (n : Nat0), Rational.convert.into.nat0 n = Some n
  := Rational.narrowing.nat0.retraction.

Definition data_number_all_delivers_rational_narrowing_nat0_specification
  : forall (x : Rational) (n : Nat0), Rational.convert.into.nat0 x = Some n <-> x = n
  := Rational.narrowing.nat0.specification.

Definition data_number_all_delivers_rational_narrowing_nat0_failure
  : forall (x : Rational),
      Rational.convert.into.nat0 x = None
      <-> ~ (Rational.denominator x = Nat.One)
          \/ (Rational.numerator x < Integer.Zero)%z
  := Rational.narrowing.nat0.failure.

Definition data_number_all_delivers_rational_narrowing_nat_retraction
  : forall (p : Nat), Rational.convert.into.nat p = Some p
  := Rational.narrowing.nat.retraction.

Definition data_number_all_delivers_rational_narrowing_nat_specification
  : forall (x : Rational) (p : Nat), Rational.convert.into.nat x = Some p <-> x = p
  := Rational.narrowing.nat.specification.

Definition data_number_all_delivers_rational_narrowing_nat_failure
  : forall (x : Rational),
      Rational.convert.into.nat x = None
      <-> ~ (Rational.denominator x = Nat.One)
          \/ (Rational.numerator x <= Integer.Zero)%z
  := Rational.narrowing.nat.failure.

Theorem data_number_all_delivers_unwrap_of_a_narrowing
  : forall (n : Integer) (h : ~ (Rational.convert.into.integer n = None)),
      Option.unwrap (Rational.convert.into.integer n) h = n.
Proof.
  intros n h.
  let proof r := Option.unwrapping.restoration (Rational.convert.into.integer n) h.
  ipso
    (Option.some.injectivity
      (Identity.transitivity r (Rational.narrowing.integer.retraction n))).
Qed.

Theorem data_number_all_delivers_coercion_nat_to_nat0
  : forall (n : Nat),
      Nat0.add n n = Nat0.add (Nat0.Positive n) (Nat0.Positive n).
Proof.
  intro n.
  quod idem est.
Qed.

Theorem data_number_all_delivers_coercion_nat_to_integer
  : forall (n : Nat), Integer.negate n = Integer.negate (Integer.Positive n).
Proof.
  intro n.
  quod idem est.
Qed.

Theorem data_number_all_delivers_coercion_nat0_to_integer
  : forall (w : Nat0), Integer.negate w = Integer.negate (Integer.convert.from.nat0 w).
Proof.
  intro w.
  quod idem est.
Qed.

Theorem data_number_all_delivers_coercion_integer_to_rational
  : forall (z : Integer), Rational.negate z = Rational.negate (Rational.convert.from.integer z).
Proof.
  intro z.
  quod idem est.
Qed.

Theorem data_number_all_delivers_coercion_nat_to_rational
  : forall (n : Nat),
      Rational.negate n = Rational.negate (Rational.convert.from.integer (Integer.Positive n)).
Proof.
  intro n.
  quod idem est.
Qed.

Theorem data_number_all_delivers_coercion_nat0_to_rational
  : forall (w : Nat0),
      Rational.negate w = Rational.negate (Rational.convert.from.integer (Integer.convert.from.nat0 w)).
Proof.
  intro w.
  quod idem est.
Qed.

Definition data_number_all_delivers_bin_retraction
  : forall (n : Nat), Bin.convert.into.nat (Bin.convert.from.nat n) = n
  := Bin.conversion.retraction.

Definition data_number_all_delivers_bin_section
  : forall (b : Bin), Bin.convert.from.nat (Bin.convert.into.nat b) = b
  := Bin.conversion.section.

Definition data_number_all_delivers_bin_successor
  : forall (b : Bin), Bin.convert.into.nat (++ b)%b = Nat.Successor (Bin.convert.into.nat b)
  := Bin.conversion.successor.

Definition data_number_all_delivers_bin_addition
  : forall (a : Bin) (b : Bin),
      Bin.convert.into.nat (a + b)%b = (Bin.convert.into.nat a + Bin.convert.into.nat b)%n
  := Bin.conversion.addition.

Definition data_number_all_delivers_bin_multiplication
  : forall (a : Bin) (b : Bin),
      Bin.convert.into.nat (a * b)%b = (Bin.convert.into.nat a * Bin.convert.into.nat b)%n
  := Bin.conversion.multiplication.

Definition data_number_all_delivers_bin_power
  : forall (a : Bin) (n : Bin),
      Bin.convert.into.nat (a ^ n)%b = (Bin.convert.into.nat a ^ Bin.convert.into.nat n)%n
  := Bin.conversion.power.

Definition data_number_all_delivers_bin_comparison
  : forall (a : Bin) (b : Bin),
      Bin.compare a b = Nat.compare (Bin.convert.into.nat a) (Bin.convert.into.nat b)
  := Bin.conversion.comparison.

Definition data_number_all_delivers_bin_subtraction
  : forall (a : Bin) (b : Bin),
      Option.map Bin.convert.into.nat (Bin.sub a b) = Nat.sub (Bin.convert.into.nat a) (Bin.convert.into.nat b)
  := Bin.conversion.subtraction.

Definition data_number_all_delivers_bin_saturating_subtraction
  : forall (a : Bin) (b : Bin),
      Bin.convert.into.nat (Bin.saturating_sub a b)
      = Nat.saturating_sub (Bin.convert.into.nat a) (Bin.convert.into.nat b)
  := Bin.conversion.subtraction.saturating.

Definition data_number_all_delivers_bin_multiplication_computes
  : (Bin.b1 Bin.One * Bin.b0 (Bin.b1 Bin.One))%b
    = Bin.b0 (Bin.b1 (Bin.b0 (Bin.b0 Bin.One)))
  := Identity.reflexivity _.

Definition data_number_all_delivers_bin_comparison_computes
  : Bin.compare (Bin.b1 Bin.One)
                  (Bin.b0 (Bin.b1 Bin.One))
    = Comparison.Lt
  := Identity.reflexivity _.

Definition data_number_all_delivers_bin0_retraction
  : forall (n : Nat0),
      Bin0.convert.into.nat0 (Bin0.convert.from.nat0 n) = n
  := Bin0.conversion.retraction.

Definition data_number_all_delivers_bin0_addition
  : forall (m : Bin0) (n : Bin0),
      Bin0.convert.into.nat0 (m + n)%b0
      = (Bin0.convert.into.nat0 m + Bin0.convert.into.nat0 n)%n0
  := Bin0.conversion.addition.

Definition data_number_all_delivers_bin0_subtraction
  : forall (m : Bin0) (n : Bin0),
      Option.map Bin0.convert.into.nat0 (Bin0.sub m n)
      = Nat0.sub (Bin0.convert.into.nat0 m) (Bin0.convert.into.nat0 n)
  := Bin0.conversion.subtraction.

Definition data_number_all_delivers_bin0_subtraction_computes
  : Bin0.sub (Bin.b0 Bin.One) (Bin.b0 Bin.One)
    = Some Bin0.Zero
  := Identity.reflexivity _.

Definition data_number_all_delivers_bin0_conjunction_commutativity
  : forall (m : Bin0) (n : Bin0),
      (m && n)%b0 = (n && m)%b0
  := Bin0.conjunction.commutativity.

Definition data_number_all_delivers_bin0_sejunction_irreflexivity
  : forall (n : Bin0), (n ^^ n)%b0 = Bin0.Zero
  := Bin0.sejunction.irreflexivity.

Definition data_number_all_delivers_bin0_shift_retraction
  : forall (n : Bin0) (k : Nat0),
      Bin0.shift_right (Bin0.shift_left n k) k = n
  := Bin0.shift.retraction.

Definition data_number_all_delivers_bin0_left_shift
  : forall (n : Bin0) (k : Nat0),
      Bin0.convert.into.nat0 (Bin0.shift_left n k)
      = (Bin0.convert.into.nat0 n
        * Nat0.Positive (Nat.Successor Nat.One) ^ k)%n0
  := Bin0.conversion.left.shift.

Definition data_number_all_delivers_bin0_conjunction_computes
  : (Bin.b0 (Bin.b0 (Bin.b1 Bin.One))
    && Bin.b0 (Bin.b1 (Bin.b0 Bin.One)))%b0
    = Bin.b0 (Bin.b0 (Bin.b0 Bin.One))
  := Identity.reflexivity _.

Definition data_number_all_delivers_bin0_disjunction_computes
  : (Bin.b0 (Bin.b0 (Bin.b1 Bin.One))
    || Bin.b0 (Bin.b1 (Bin.b0 Bin.One)))%b0
    = Bin.b0 (Bin.b1 (Bin.b1 Bin.One))
  := Identity.reflexivity _.

Definition data_number_all_delivers_bin0_sejunction_computes
  : (Bin.b0 (Bin.b0 (Bin.b1 Bin.One))
    ^^ Bin.b0 (Bin.b1 (Bin.b0 Bin.One)))%b0
    = Bin.b0 (Bin.b1 Bin.One)
  := Identity.reflexivity _.

Definition data_number_all_delivers_bin0_shift_computes
  : Bin0.shift_left (Bin.b1 Bin.One) (Nat.Successor Nat.One)
    = Bin.b0 (Bin.b0 (Bin.b1 Bin.One))
  := Identity.reflexivity _.

Definition data_number_all_delivers_bin0_bit_computes
  : Bin0.test_bit (Bin.b0 (Bin.b1 (Bin.b0 Bin.One)))
                            Nat.One
    = true
  := Identity.reflexivity _.

Definition data_number_all_delivers_bin_addition_commutativity
  : forall (a : Bin) (b : Bin), (a + b)%b = (b + a)%b
  := Bin.addition.commutativity.

Definition data_number_all_delivers_bin_order
  : forall (a : Bin) (b : Bin),
      (a < b)%b <-> (Bin.convert.into.nat a < Bin.convert.into.nat b)%n
  := Bin.conversion.order.

Definition data_number_all_delivers_bin_well_founded
  : forall (b : Bin), Accessible Bin.LessThan b
  := fun (b : Bin) . WellFounded.accessibility b.

Definition data_number_all_delivers_bin_maximum_computes
  : Bin.max (Bin.b1 Bin.One) (Bin.b0 Bin.One)
    = Bin.b1 Bin.One
  := Identity.reflexivity _.

Definition data_number_all_delivers_bin0_distributivity
  : forall (x : Bin0) (y : Bin0) (z : Bin0),
      ((x * (y + z)) = (x * y) + (x * z) /\ (y + z) * x = (y * x) + (z * x))%b0
  := Bin0.multiplication.distributivity.over.addition.

Definition data_number_all_delivers_bin0_well_founded
  : forall (n : Bin0), Accessible Bin0.LessThan n
  := fun (n : Bin0) . WellFounded.accessibility n.

Definition data_number_all_delivers_bin0_narrowing_base_specification
  : forall (n : Bin0) (p : Bin), Bin0.convert.into.b n = Some p <-> n = p
  := Bin0.narrowing.base.specification.

Definition data_number_all_delivers_bin0_narrowing_base_failure
  : forall (n : Bin0),
      Bin0.convert.into.b n = None <-> n = Bin0.Zero
  := Bin0.narrowing.base.failure.

Definition data_number_all_delivers_bin0_literal
  : (1011 + 1)%b0 = 1100%b0
  := Identity.reflexivity _.

Definition data_number_all_delivers_bin0_literal_zero
  : 0%b0 = Bin0.Zero
  := Identity.reflexivity _.

Fail Definition data_number_all_refuses_bin0_literal_digit
  : Bin0
  := 1021%b0.

Definition data_number_all_delivers_bin0_large_power
  : (10 ^ 11001000)%b0 = (100 ^ 1100100)%b0
  := Identity.reflexivity _.

Definition data_number_all_delivers_bin0_large_product
  : (1111111111111111 * 1111111111111111)%b0
    = 11111111111111100000000000000001%b0
  := Identity.reflexivity _.

Theorem data_number_all_delivers_coercion_bin_to_bin0
  : forall (b : Bin), Bin0.inc b = Bin0.inc (Bin0.Positive b).
Proof.
  intro b.
  quod idem est.
Qed.

Definition data_number_all_delivers_bin
  : SignedBin -> Verum
  := fun (_ : SignedBin) . I.

Definition data_number_all_delivers_signed_bin_addition
  : forall (x : SignedBin) (y : SignedBin),
      SignedBin.convert.into.integer (x + y)%b_signed
      = (SignedBin.convert.into.integer x + SignedBin.convert.into.integer y)%z
  := SignedBin.conversion.addition.

Definition data_number_all_delivers_signed_bin_difference
  : forall (p : Bin) (q : Bin),
      SignedBin.convert.into.integer (SignedBin.b_difference p q)
      = Integer.nat_difference (Bin.convert.into.nat p) (Bin.convert.into.nat q)
  := SignedBin.conversion.difference.

Definition data_number_all_delivers_signed_bin_order
  : forall (x : SignedBin) (y : SignedBin),
      (x < y)%b_signed <-> (SignedBin.convert.into.integer x < SignedBin.convert.into.integer y)%z
  := SignedBin.conversion.order.

Definition data_number_all_delivers_signed_bin_associativity
  : forall (x : SignedBin) (y : SignedBin) (z : SignedBin),
      ((x + y) + z = x + (y + z))%b_signed
  := SignedBin.addition.associativity.

Definition data_number_all_delivers_signed_bin_inverse
  : forall (x : SignedBin),
      ((SignedBin.negate x + x = SignedBin.Zero)
        /\ (x + SignedBin.negate x = SignedBin.Zero))%b_signed
  := SignedBin.addition.inverse.

Definition data_number_all_delivers_signed_bin_involution
  : forall (x : SignedBin),
      SignedBin.negate (SignedBin.negate x) = x
  := SignedBin.negation.involution.

Definition data_number_all_delivers_signed_bin_comparison
  : forall (x : SignedBin) (y : SignedBin),
      (SignedBin.compare x y = Comparison.Lt <-> (x < y)%b_signed)
      /\ (SignedBin.compare x y = Comparison.Eq <-> x = y)
  := SignedBin.comparison.specification.

Definition data_number_all_delivers_signed_bin_literal
  : (1011 + 1)%b_signed = 1100%b_signed
  := Identity.reflexivity _.

Definition data_number_all_delivers_signed_bin_literal_negative
  : ((-1011) + 1011)%b_signed = 0%b_signed
  := Identity.reflexivity _.

Definition data_number_all_delivers_signed_bin_literal_zero
  : (-0)%b_signed = SignedBin.Zero
  := Identity.reflexivity _.

Fail Definition data_number_all_refuses_signed_bin_literal_digit
  : SignedBin
  := 1021%b_signed.

Definition data_number_all_delivers_signed_bin_well_founded_magnitude
  : forall (x : SignedBin),
      Accessible (Induced Bin0.LessThan SignedBin.abs) x
  := fun (x : SignedBin) . WellFounded.accessibility x.

Definition data_number_all_delivers_signed_bin_maximum_computes
  : SignedBin.max 1011%b_signed (-1011)%b_signed = 1011%b_signed
  := Identity.reflexivity _.

Theorem data_number_all_delivers_coercion_bin_to_bin
  : forall (b : Bin),
      SignedBin.negate b = SignedBin.negate (SignedBin.Positive b).
Proof.
  intro b.
  quod idem est.
Qed.

(* The types the operations above return, named rather than merely produced. A
 * client who cannot write [Comparison] cannot state anything about [compare],
 * and every guard here would still have passed while that was true.
 *)
Definition data_number_all_delivers_comparison
  : Comparison
  := Bin.compare Bin.One Bin.One.

Definition data_number_all_delivers_bool
  : Bool
  := Bin.eq Bin.One Bin.One.

Definition data_number_all_delivers_option
  : Option Bin
  := Bin.sub (Bin.b0 Bin.One) Bin.One.

Definition data_number_all_delivers_numeral
  : Numeral.Unsigned
  := Bin0.convert.into.numeral 1011%b0.
