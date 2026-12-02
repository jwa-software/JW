(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Dialect.Context.
From JW Require Import Axioms.Classical.
From JW Require Import Core.Deduction.Negation.
From JW Require Import Core.Notations.
From JW Require Import Dialect.Local.
From JW Require Import Dialect.Ltac.
From Ltac2 Require Import Notations.
From Ltac2 Require Constr Control List Message Std.

Ltac2 refuse (message : string) :=
  Control.zero (Tactic_failure (Some (Message.of_string message))).

(* Double negation elimination, which holds only classically.
 *
 *   dne <H>    ~ ~ A |- A
 *
 * Shaped like [dni]: a term when bare, a tactic with [as <p>] or [|- <p>].
 * Nothing anywhere may be named [dne].
 *)
Notation "'dne' H" := (Classical.negation.double.elimination H)
  (only parsing).

Ltac2 Notation "dne" h(preterm) "as" p(intropattern) :=
  Control.enter (fun () =>
    Local.check_preterm "dne" h;
    Std.specialize
      (Local.elaborate preterm:(Classical.negation.double.elimination $preterm:h), Std.NoBindings)
      (Some p)).

Ltac2 Notation "dne" h(preterm) "|-" p(intropattern) :=
  Control.enter (fun () =>
    Local.check_preterm "dne" h;
    Std.specialize
      (Local.elaborate preterm:(Classical.negation.double.elimination $preterm:h), Std.NoBindings)
      (Some p)).

(* In place, adding nothing:
 *
 *   dne in <hypotheses>           each ~ ~ A becomes A
 *   dne in |- *                   the goal A becomes ~ ~ A
 *   dne in <hypotheses> |- *      both
 *
 * On the goal it is proof by contradiction: assume [~ A] and reach [Falsum].
 *)
Ltac2 dne_in_hypothesis (h : ident) :=
  let p := Control.hyp h in
  lazy_match! Constr.type p with
  | ~ ~ _ => Context.replace_hypothesis h constr:(Classical.negation.double.elimination $p)
  | _ => refuse "dne: expects ~ ~ A"
  end.

Ltac2 dne_in_goal () :=
  lazy_match! goal with
  | [ |- ?a ] =>
      Control.refine (fun () => open_constr:(Classical.negation.double.elimination (_ : ~ ~ $a)))
  end.

Ltac2 Notation "dne" "in" hypotheses(list1(context_name, ",")) :=
  Control.enter (fun () =>
    List.iter dne_in_hypothesis (Local.context_idents "dne" hypotheses)).

Ltac2 Notation "dne" "in" "|-" "*" :=
  Control.enter dne_in_goal.

Ltac2 Notation "dne" "in" hypotheses(list1(context_name, ",")) "|-" "*" :=
  Control.enter (fun () =>
    List.iter dne_in_hypothesis (Local.context_idents "dne" hypotheses); dne_in_goal ()).
