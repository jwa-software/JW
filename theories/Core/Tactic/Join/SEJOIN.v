(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Import Core.Deduction.Sejunction.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Control Message.

(* sejoin <a>, <nb>    <a> : A, <nb> : ~ B    |- A _\/_ B
 * sejoin <na>, <b>    <na> : ~ A, <b> : B    |- A _\/_ B
 *
 * Bare, it is a term, defined beside its connective in [Core.Deduction].
 * With [|- <p>], it is also a tactic that adds the conclusion as <p>.
 *)

(* The left ctor is tried first, then the right; when neither types, the
 * refusal says what the two must be.
 *)
Ltac2 Notation "sejoin" a(preterm) "," b(preterm) "|-" p(intropattern) :=
  Auxiliary.join "sejoin" a b
    (fun () =>
      Control.once_plus
        (fun () =>
          Local.elaborate preterm:(Sejunction.introduction_left $preterm:a $preterm:b))
        (fun _ =>
          Control.once_plus
            (fun () =>
              Local.elaborate preterm:(Sejunction.introduction_right $preterm:a $preterm:b))
            (fun _ =>
              Control.zero
                (Tactic_failure
                  (Some (Message.concat
                          (Message.of_string
                              "sejoin: give a proof of one side and a refutation of the other,")
                          (Message.of_string " as in sejoin a, nb or sejoin na, b")))))))
    p.

