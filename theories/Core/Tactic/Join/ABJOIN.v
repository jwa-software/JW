(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Import Core.Deduction.Abjunction.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.

(* abjoin <a>, <nb>    <a> : A, <nb> : ~ B    |- A -/> B
 *
 * Bare, it is a term, defined beside its connective in [Core.Deduction].
 * With [|- <p>], it is also a tactic that adds the conclusion as <p>.
 *)

Ltac2 Notation "abjoin" a(preterm) "," b(preterm) "|-" p(intropattern) :=
  Auxiliary.join "abjoin" a b
    (fun () => Local.elaborate preterm:(Abjunction.introduction $preterm:a $preterm:b)) p.
