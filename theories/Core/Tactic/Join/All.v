(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The introduction of each junction, written as the rule reads:
 *
 *   conjoin <a>, <b>       <a> : A, <b> : B         |- A /\ B
 *   disjoin <a>, _         <a> : A                  |- A \/ B
 *   disjoin _, <b>         <b> : B                  |- A \/ B
 *   sejoin <a>, <nb>       <a> : A, <nb> : ~ B      |- A _\/_ B
 *   sejoin <na>, <b>       <na> : ~ A, <b> : B      |- A _\/_ B
 *   abjoin <a>, <nb>       <a> : A, <nb> : ~ B      |- A -/> B
 *
 * Bare, each is a term, defined beside its connective in [Core.Deduction]. With
 * [|- <p>], [conjoin], [sejoin] and [abjoin] are also tactics that add the
 * conclusion as <p>. [disjoin] has no such form: the side written [_] is
 * known only from an expected type, so it is written inside [ipso (...)] or
 * [let proof <p> : A \/ B := ...].
 *)
From Principia Require Export Core.Tactic.Join.ABJOIN.
From Principia Require Export Core.Tactic.Join.CONJOIN.
From Principia Require Export Core.Tactic.Join.SEJOIN.
