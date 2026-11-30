<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Changelog

## 0.4.4 -- 2026-11-30

### Added

- `Nat0.fibonacci`, the Fibonacci numbers from `fibonacci 0 = 0` and `fibonacci 1 = 1`, computed in linear steps through `Nat0.fibonacci_pair` (#152).
- `Nat0.fibonacci.zero`, `Nat0.fibonacci.one`, `Nat0.fibonacci.recurrence`, `Nat0.fibonacci.monotonicity` and `Nat0.fibonacci.coprimality` (#152).
- `Nat0.fibonacci.addition`, `Nat0.fibonacci.divisibility` and `Nat0.fibonacci.distributivity.over.gcd` (#152).

## 0.4.3 -- 2026-11-30

### Added

- `Nat0.divides`, `Nat0.is_even`, `Nat0.is_odd` and `Nat0.coprime`, the tests of `Nat0.Divides`, `Nat0.Even`, `Nat0.Odd` and the new `Nat0.Coprime`, with `Nat0.divisibility.reflection`, `Nat0.parity.even.reflection`, `Nat0.parity.odd.reflection` and `Nat0.coprimality.reflection` (#149).
- `Nat0.divisibility.remainder` and `Nat0.parity.exclusion` (#149).
- The same tests for `Integer`, deciding on the magnitudes, with `Integer.Coprime`, `Integer.divisibility.magnitude`, `Integer.parity.even.magnitude`, `Integer.parity.odd.magnitude`, `Integer.parity.exclusion` and the four reflection laws (#149).
- `Nat0.Prime` and `Nat0.Composite`, with the tests `Nat0.is_prime` and `Nat0.is_composite` by trial division (`Nat0.trial`), and `Nat0.primality.reflection` and `Nat0.compositeness.reflection` (#150).
- `Nat0.divisibility.bound`, `Nat0.trial.specification`, `Nat0.primality.dichotomy`, `Nat0.primality.parity` and `Nat0.primality.coprimality` (#150).
- `Nat.order.discreteness` (#150).

## 0.4.2 -- 2026-11-30

### Added

- `Option.is_some` and `Option.is_none`, with `Option.classification.some.specification` and `Option.classification.none.specification` (#147).
- `List.convert.from.option`, with `List.conversion.option.membership` (#147).
