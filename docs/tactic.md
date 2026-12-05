<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# The tactic language

Proofs are written in **Ltac2, with Rocq's own tactic syntax hidden**. `theories/Tactic/Ltac.v` exports `Ltac2.Init` but never `Ltac2.Notations`, so `exact` is an `Unbound value`: a tactic exists only once this library declares it.

- **`Principia.Tactic`** declares the tactics that name no definition of the library.
- **`Core.Tactic`**, inside `Principia.Core`, declares those that apply its laws.
- **One file per tactic**, named by the tactic in capitals: `SIMPL.v`, `LET_PROOF.v`, `EX_FALSO_QUODLIBET.v`. The moods, the syllogisms and the junctions each have a folder: `Core/Tactic/Modus/MODUS_PONENS.v`, `Core/Tactic/Syllogism/BARBARA.v`, `Core/Tactic/Join/CONJOIN.v`.

**Every file with a proof imports the language**, through `Core.All` or `Tactic.All`. A file that does not falls back to Rocq's default proof mode, where every built-in tactic is open again.

```
Theorem commutativity
  : forall {A : Prop} {B : Prop}, A \/ B -> B \/ A.
Proof.
  intros A B h.
  match &h with | a | b end.
  - ipso (disjoin _, &a).
  - ipso (disjoin &b, _).
Qed.
```

---

## Rocq's tactics and their replacements

Each tactic file opens with its grammar in a comment. In outline:

| Rocq | Here | Declared in |
|:---|:---|:---|
| `intro`, `intros` | the same, borrowed from `Ltac2.Notations` | `Tactic/INTRO.v`, `Tactic/INTROS.v` |
| `exact h` | `ipso &h` | `Tactic/IPSO.v` |
| `reflexivity` | `quod idem est` | `Tactic/QUOD_IDEM_EST.v` |
| `split` | `divide et impera` | `Tactic/DIVIDE_ET_IMPERA.v` |
| `contradiction h`, `discriminate h` | `ex &h quodlibet` | `Tactic/EX_FALSO_QUODLIBET.v` |
| `destruct h as [a \| b] eqn:e` | `match &h with \| a \| b end \|- e` | `Tactic/MATCH.v` |
| `induction n as [\| n' IH] using Nat.induction` | `match &n with \| One \| Successor (n' by IH) end per Nat.induction` | `Tactic/MATCH.v` |
| `rewrite e in h \|- *` | `leibniz &e in &h \|- *` | `Tactic/LEIBNIZ.v` |
| `unfold d in h`, `simpl in h` | `simpl d in &h`, `simpl in &h` | `Tactic/SIMPL.v` |
| `pose (x := t)`, `set (x := t) in h` | `let x := t`, `let x := t in &h` | `Tactic/LET.v` |
| `pose proof t as p` | `let proof p := t` | `Tactic/LET_PROOF.v` |
| `assert (h : T)` | `lemma h : T.` | `Tactic/LEMMA.v` |
| `rename h into g`, `clear h` | `mv &h g`, `rm &h` (also `rm -f`, `rm -r`) | `Tactic/MV.v`, `Tactic/RM.v` |
| `revert h`, `generalize dependent h` | `extro &h`, `extros &h1 &h2` | `Tactic/EXTRO.v`, `Tactic/EXTROS.v` |
| `symmetry in h`, `symmetry` | `symm in &h`, `symm in \|- *` | `Core/Tactic/SYMM.v` |
| `exists w` | `exists &w` | `Core/Tactic/EXISTS.v` |
| `left`, `right` | the terms `disjoin a, _` and `disjoin _, b` | `Core/Deduction/Disjunction.v` |

---

## Rules of inference

`Core.Tactic` also names the rules of inference:

- `modus ponens`, `modus tollens`, `modus tollendo ponens`, `modus ponendo tollens` and `modus aequans`;
- `hs` (hypothetical syllogism) and `barbara`;
- `dni` (double negation introduction, `A |- ~ ~ A`), `tnr` (triple negation reduction, `~ ~ ~ A |- ~ A`) and `de morgan`;
- `refl`, `symm`, `trans` and `congru`, the reflexivity, the symmetry, the transitivity and the congruence of `=`;
- the introductions `conjoin`, `sejoin` and `abjoin`.

Bare, each is a term: `ipso (modus ponens &hab, &a)`. Followed by `as <p>` or `|- <p>`, it is a tactic that adds the conclusion as `<p>`.

**An equation may be given the other way round.** `ipso` and the second premise of every modus also take an equation flipped, beneath any number of `~`:

- with `e : a = b`, `ipso &e` closes `b = a`;
- with `h : b = a -> P`, `modus ponens &h, &e` proves `P`;
- with `n : ~ (a = b)`, `ipso &n` closes `~ (b = a)`.

The proof is read as written first; when both readings fail, the error is the first one. `leibniz`, `trans` and `let` take their equation as written, since they build something new from it.

`dne` (double negation elimination, `~ ~ A |- A`) is classical, so it is not in `Core.Tactic`: it comes with the axiom, from `From Principia Require Import Axioms.All`, shaped like `dni`, and on the goal `dne in |- *` turns `A` into `~ ~ A`, which is proof by contradiction.

---

## Moving a statement into the unary types

**`mutatis mutandis` moves a statement about a binary number into the unary type its conversion lands in**, where the laws are: `Nat.Fast` into `Nat`, `Nat0.Fast` into `Nat0`, `Bin.Signed` into `Integer`. It is declared in `Core/Tactic/MUTATIS_MUTANDIS.v`.

- `mutatis mutandis in |- *` moves the goal;
- `mutatis mutandis in &h1, &h2` moves hypotheses;
- `mutatis mutandis in &h1, &h2 |- *` moves both;
- `mutatis mutandis in *` moves every place where something moves.

**What moves:**

1. An equation `x = y` becomes `into x = into y`, and a relation with a conversion law, such as `x < y` or `x <= y`, becomes the relation of the unary type; either may stand beneath any number of `~`.
2. `into` is then pushed through every operation with a law (`+`, `*`, `/.`, `%.`, `&&`, `shift.left`, ...) and through every constructor, until it stands on variables and on terms with no law, which it keeps.
3. A literal becomes its bits: `10%nat0_fast` becomes `Nat0.Positive (Nat.append.bit false 1)`.

```
Goal forall (a : Nat0.Fast) (d : Nat.Fast), (a < Nat0.Fast.Positive d -> a %. d = a)%nat0_fast.
Proof.
  intros a d h.
  mutatis mutandis in &h |- *.
  ipso (Nat0.modulo.identity _ _ &h).
Qed.
```

**What it refuses:** a place with nothing to move. It does not move beneath `/\`, `->` or a quantifier, so a conjunction is split first, and a fact the binary type needs is stated as a `lemma` whose proof moves it. A conversion and its laws join the tactic by `Ltac2 Set MUTATIS_MUTANDIS.conversions` and `Ltac2 Set MUTATIS_MUTANDIS.laws` in the file that proves them, as `Nat.v`, `Nat0.v`, `Bin.v` and `Rational.v` do.

---

## Principles

1. **Nothing is reduced on your behalf.**
   - `quod idem est` closes `a = b` only when both sides are the same term as written.
   - `ex &h quodlibet` needs the empty type, or a clash of constructors, as written.
   - `leibniz` takes an equation given whole, never a law left to be instantiated.

   A step that computes is written out first, with `simpl`, or as the term `simpl &h`, which is `&h` with its type reduced: `leibniz (simpl &e) in |- *`.
2. **Every refusal says what and where**, in the tactic's own words: `simpl: negate does not occur in h`, `rm: the goal depends on n, so it cannot be cleared`.
3. **A name of the context is written `&h`**: a hypothesis, a local definition or a type introduced by `intros`. A global name is written bare, and a name being introduced takes no `&` (`intro a`, `let proof x`, the names of a `match` branch). A bare name of the context is accepted by default; `Ltac2 Set Local.checking := Strict` makes every tactic refuse it with `<tactic>: h is in the context; write &h`.
4. **A type has one eliminator, its `induction`, written by hand.** Each file that declares a type opens with `Local Unset Elimination Schemes.`, so Rocq generates none of its own: `Nat.T_ind` does not exist, and `match ... per Nat.induction` names the only one there is. The flag is local to the file, so your own types keep the eliminators Rocq generates for them.

---

## Writing Ltac2 code

**`let` and `match` take over Ltac2's own `let ... in` and `match ... with ... end`.** In a proof, and in any file that imports `Tactic.All` or `Core.All`, those two Ltac2 constructs no longer parse. Ltac2 code is therefore written only in files that import `Tactic.Ltac` and no tactic file, as the files of `Principia.Tactic` and `Core.Tactic` do. A function that several tactics share lives in `Tactic/Auxiliary.v`; `Tactic/Local.v` holds the `&` check and its switch.
