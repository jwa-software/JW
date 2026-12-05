(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Import Core.Deduction.Biconditional.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Control Std.

(* modus aequans <H1>, <H2>    A <-> B, A |- B
 *                             A <-> B, B |- A
 *
 * A fifth modus in the pattern of the four of traditional logic. Bare, it
 * is a term: [ipso (modus aequans e, a)], [let proof h := modus aequans e,
 * a], or one nested in another. Only [... as <p>] is a tactic, and
 * [... |- <p>] spells the same tactic the way the rule reads. The premises
 * are taken in the order written, the connective first and the term
 * second, and either side of the biconditional is read.
 *
 * A second premise that is an equation beneath any number of negations is
 * also taken flipped, [b = a] for [a = b], once every reading as written
 * has failed.
 *
 * Nothing anywhere may be named [modus] or [aequans]. The tactic types the
 * whole application at once, so a lemma's implicit arguments may be fixed
 * by the other premise; the term form, whose body must try its branches,
 * does not, and there a premise that is a bare lemma name whose implicits
 * only the other premise would fix does not elaborate: give them with [@],
 * name the lemma first, or use the [as] form.
 *)

Ltac2 aequans_forms () := "A <-> B with A, or A <-> B with B".

Notation "'modus' 'aequans' H1 , H2"
    := (ltac2:(Auxiliary.first_branch
                (fun () => Auxiliary.refuse_premises "modus aequans" (aequans_forms ())
                              preterm:($preterm:H1) preterm:($preterm:H2))
                (Auxiliary.with_flipped preterm:($preterm:H2)
                  [ (fun (m : preterm) => Control.refine (fun () =>
                        constr:(Biconditional.forward.elimination
                                  $preterm:H1 $preterm:m)));
                    (fun (m : preterm) => Control.refine (fun () =>
                        constr:(Biconditional.backward.elimination
                                  $preterm:H1 $preterm:m))) ])))
  (only parsing).

Ltac2 modus_aequans (h1 : preterm) (h2 : preterm) (p : Std.intro_pattern) :=
  Control.enter (fun () =>
    Local.check_preterms "modus aequans" [h1; h2];
    Auxiliary.first_branch
      (fun () => Auxiliary.refuse_premises "modus aequans" (aequans_forms ()) h1 h2)
      (Auxiliary.with_flipped h2
        [ (fun (m : preterm) => Std.specialize
            (Local.elaborate preterm:(Biconditional.forward.elimination
                        $preterm:h1 $preterm:m), Std.NoBindings) (Some p));
          (fun (m : preterm) => Std.specialize
            (Local.elaborate preterm:(Biconditional.backward.elimination
                        $preterm:h1 $preterm:m), Std.NoBindings) (Some p)) ])).

Ltac2 Notation "modus" "aequans" h1(preterm) "," h2(preterm) "as" p(intropattern) :=
  modus_aequans h1 h2 p.

Ltac2 Notation "modus" "aequans" h1(preterm) "," h2(preterm) "|-" p(intropattern) :=
  modus_aequans h1 h2 p.

