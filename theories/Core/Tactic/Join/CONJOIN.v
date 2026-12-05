(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Import Core.Deduction.Conjunction.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.

(* conjoin <a>, <b>    <a> : A, <b> : B    |- A /\ B
 *
 * Bare, it is a term, defined beside its connective in [Core.Deduction].
 * With [|- <p>], it is also a tactic that adds the conclusion as <p>.
 *)

Ltac2 Notation "conjoin" a(preterm) "," b(preterm) "|-" p(intropattern) :=
  Auxiliary.join "conjoin" a b
    (fun () => Local.elaborate preterm:(Conjunction.introduction $preterm:a $preterm:b)) p.
