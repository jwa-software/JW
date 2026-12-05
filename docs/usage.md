<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Usage

## 1. Install

The opam package is **`rocq-principia`**; its logical root is `Principia`. Numbered releases are in the opam repository [`jwa-software/opam-repository`](https://github.com/jwa-software/opam-repository), not in the default one. Add it to your switch once, then install a version by its number:

```
opam repository add jwa-software git+https://github.com/jwa-software/opam-repository.git
opam install rocq-principia.0.17.0
```

- **An opam package of your own** depends on a version with `depends: [ "rocq-principia" {= "0.17.0"} ]`.
- **The versions**, each with its commit and license, are listed in the repository's README.
- **To follow `main`** instead of a release, pin it: `opam pin add rocq-principia git+https://github.com/jwa-software/rocq-principia.git`.

## 2. Declare the dependency

In a dune project whose `dune-project` declares `(using rocq 0.11)`, list `Ltac2` and the layers your theory uses, and build it with `-noinit`, as the library itself is built:

```
(rocq.theory
 (name my_theory)
 (theories
  Ltac2
  Principia
  Principia.Tactic
  Principia.Core
  Principia.Algebra
  Principia.Relation
  Principia.Types
  Principia.Coding)
 (flags :standard -noinit))
```

**Classical logic is a layer of its own**, `Principia.Axioms`, which no other layer depends on. A theory that uses it lists `Principia.Axioms` beside the layers above, since it depends on `Principia.Types` and every layer below it. See [Layout](layout.md).

## 3. Import and prove

A file of that theory imports the layers it needs. This one proves the commutativity of `Nat0` addition from the library's own law, and checks that `U8` addition wraps:

```
From Principia Require Import Coding.All.

Theorem commutation
  : forall (m : Nat0) (n : Nat0), (m + n = n + m)%n0.
Proof.
  intros m n.
  ipso (Nat0.addition.commutativity &m &n).
Qed.

Theorem wrapping
  : (200 + 100 = 44)%u8.
Proof.
  ipso (Identity.reflexivity _).
Qed.
```

**Keep `-noinit`.** Without it, Rocq's prelude is loaded beside the library, the two declare overlapping notations, and Rocq warns wherever the library is imported (`Hiding binding of key list to list_scope`).
