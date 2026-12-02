(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Dialect.Ipso.
From JW Require Import Core.Deduction.Biconditional.
From JW Require Import Core.Deduction.Negation.
From JW Require Import Core.Deduction.Sejunction.
From JW Require Import Core.Notations.
From JW Require Import Dialect.Local.
From JW Require Import Dialect.Ltac.
From Ltac2 Require Control List Std.

(* The four modi of traditional logic and a fifth in their pattern.
 *
 *   modus ponens          <H1>, <H2>    A -> B, A |- B
 *   modus tollens         <H1>, <H2>    A -> B, ~ B |- ~ A
 *   modus tollendo ponens <H1>, <H2>    A \/ B, ~ A |- B
 *                                       A \/ B, ~ B |- A
 *   modus ponendo tollens <H1>, <H2>    ~ (A /\ B), A |- ~ B
 *                                       ~ (A /\ B), B |- ~ A
 *   modus aequans         <H1>, <H2>    A <-> B, A |- B
 *                                       A <-> B, B |- A
 *
 * Bare, each is a term: [ipso (modus ponens hab, ha)], [let proof h := modus
 * aequans e, a], or one nested in another. Only [... as <p>] is a tactic, and
 * [... |- <p>] spells the same tactic the way the table above reads. Every
 * one takes its premises in the order written, the connective first and the
 * term second. The last three read either side of their connective, and
 * [modus ponendo tollens] takes a sejunction [A _\/_ B] as well as a negated
 * conjunction; the first two also answer to [modus ponendo ponens] and
 * [modus tollendo tollens].
 *
 * A second premise that is an equation beneath any number of negations is
 * also taken flipped, [b = a] for [a = b], once every reading as written has
 * failed.
 *
 * Nothing anywhere may be named [modus], [ponens], [tollens], [ponendo],
 * [tollendo] or [aequans]. The tactics type the whole application at once,
 * so a lemma's implicit arguments may be fixed by the other premise; the
 * term forms of the last three, whose bodies must try their branches, do
 * not, and there a premise that is a bare lemma name whose implicits only
 * the other premise would fix does not elaborate: give them with [@], name
 * the lemma first, or use the [as] form.
 *)

(* Tries each branch in turn and keeps the first that succeeds; a later
 * failure does not come back to try the next, as [Control.plus] alone
 * would. When none succeeds, [refusal] says why.
 *)
Ltac2 rec first_branch (refusal : unit -> unit) (branches : (unit -> unit) list) :=
  match branches with
  | [] => refusal ()
  | branch :: rest => Control.once_plus branch (fun _ => first_branch refusal rest)
  end.

(* The second premise with its equation flipped. *)
Ltac2 flipped_premise (h : preterm) : preterm :=
  let c := Ipso.flip (Local.elaborate h) in
  preterm:($c).

(* Every branch on the second premise as written, then every branch on it flipped. *)
Ltac2 with_flipped (h : preterm) (branches : (preterm -> unit) list) : (unit -> unit) list :=
  List.append
    (List.map (fun branch => fun () => branch h) branches)
    (List.map (fun branch => fun () => branch (flipped_premise h)) branches).

(* The one branch on the second premise as written, else on it flipped; when both fail, the
 * error is the first one.
 *)
Ltac2 as_written_or_flipped (h : preterm) (branch : preterm -> unit) :=
  match Control.case (fun () => branch h) with
  | Val _ => ()
  | Err first =>
      Control.once_plus (fun () => branch (flipped_premise h)) (fun _ => Control.zero first)
  end.

(* A premise and its type, printed from the elaborated term, where [&h] reads [h]. *)
Ltac2 premise (h : preterm) : message :=
  Control.once_plus
    (fun () =>
      let t := Local.elaborate h in
      Message.concat (Message.of_constr t)
        (Message.concat (Message.of_string " proves ")
            (Message.of_constr (Constr.type t))))
    (fun _ => Message.of_string "a premise that does not type on its own").

(* The refusal of a modus whose two premises fit none of its forms. *)
Ltac2 refuse_premises (who : string) (forms : string) (h1 : preterm) (h2 : preterm) :=
  Control.zero
    (Tactic_failure
      (Some (Message.concat (Message.of_string who)
            (Message.concat (Message.of_string ": ")
            (Message.concat (premise h1)
            (Message.concat (Message.of_string " and ")
            (Message.concat (premise h2)
            (Message.concat (Message.of_string "; the rule takes ")
                (Message.of_string forms))))))))).

Ltac2 tollendo_ponens_forms () := "A \/ B with ~ A, or A \/ B with ~ B".

Ltac2 ponendo_tollens_forms () := "~ (A /\ B) or A _\/_ B, with A or with B".

Ltac2 aequans_forms () := "A <-> B with A, or A <-> B with B".

(* The levels are reserved in [Core.Notations]; only the meanings belong
 * here. [ltac2:] is what lets a term try branches: it opens a goal, runs the
 * tactic, and the proof is the term. Inside it the notation's variables are
 * [preterm]s, typed with the whole application at once.
 *)
Notation "'modus' 'ponens' H1 , H2"
    := (ltac2:(as_written_or_flipped preterm:($preterm:H2)
                (fun (m : preterm) => Control.refine (fun () =>
                    constr:($preterm:H1 $preterm:m)))))
  (only parsing).

Ltac2 modus_ponens (who : string) (h1 : preterm) (h2 : preterm) (p : Std.intro_pattern) :=
  Control.enter (fun () =>
    Local.check_preterms who [h1; h2];
    as_written_or_flipped h2
      (fun (m : preterm) => Std.specialize
          (Local.elaborate preterm:($preterm:h1 $preterm:m), Std.NoBindings) (Some p))).

Ltac2 Notation "modus" "ponens" h1(preterm) "," h2(preterm) "as" p(intropattern) :=
  modus_ponens "modus ponens" h1 h2 p.

Ltac2 Notation "modus" "ponens" h1(preterm) "," h2(preterm) "|-" p(intropattern) :=
  modus_ponens "modus ponens" h1 h2 p.

Notation "'modus' 'ponendo' 'ponens' H1 , H2"
    := (ltac2:(as_written_or_flipped preterm:($preterm:H2)
                (fun (m : preterm) => Control.refine (fun () =>
                    constr:($preterm:H1 $preterm:m)))))
  (only parsing).

Ltac2 Notation "modus" "ponendo" "ponens" h1(preterm) "," h2(preterm)
    "as" p(intropattern) :=
  modus_ponens "modus ponendo ponens" h1 h2 p.

Ltac2 Notation "modus" "ponendo" "ponens" h1(preterm) "," h2(preterm)
    "|-" p(intropattern) :=
  modus_ponens "modus ponendo ponens" h1 h2 p.

Notation "'modus' 'tollens' H1 , H2"
    := (ltac2:(as_written_or_flipped preterm:($preterm:H2)
                (fun (m : preterm) => Control.refine (fun () =>
                    constr:(Negation.contraposition $preterm:H1 $preterm:m)))))
  (only parsing).

Ltac2 modus_tollens (who : string) (h1 : preterm) (h2 : preterm) (p : Std.intro_pattern) :=
  Control.enter (fun () =>
    Local.check_preterms who [h1; h2];
    as_written_or_flipped h2
      (fun (m : preterm) => Std.specialize
          (Local.elaborate preterm:(Negation.contraposition $preterm:h1 $preterm:m),
           Std.NoBindings)
          (Some p))).

Ltac2 Notation "modus" "tollens" h1(preterm) "," h2(preterm) "as" p(intropattern) :=
  modus_tollens "modus tollens" h1 h2 p.

Ltac2 Notation "modus" "tollens" h1(preterm) "," h2(preterm) "|-" p(intropattern) :=
  modus_tollens "modus tollens" h1 h2 p.

Notation "'modus' 'tollendo' 'tollens' H1 , H2"
    := (ltac2:(as_written_or_flipped preterm:($preterm:H2)
                (fun (m : preterm) => Control.refine (fun () =>
                    constr:(Negation.contraposition $preterm:H1 $preterm:m)))))
  (only parsing).

Ltac2 Notation "modus" "tollendo" "tollens" h1(preterm) "," h2(preterm)
    "as" p(intropattern) :=
  modus_tollens "modus tollendo tollens" h1 h2 p.

Ltac2 Notation "modus" "tollendo" "tollens" h1(preterm) "," h2(preterm)
    "|-" p(intropattern) :=
  modus_tollens "modus tollendo tollens" h1 h2 p.

Notation "'modus' 'tollendo' 'ponens' H1 , H2"
    := (ltac2:(first_branch
                (fun () => refuse_premises "modus tollendo ponens" (tollendo_ponens_forms ())
                              preterm:($preterm:H1) preterm:($preterm:H2))
                (with_flipped preterm:($preterm:H2)
                  [ (fun (m : preterm) => Control.refine (fun () =>
                        constr:(Negation.elimination.left.disjunction
                                  $preterm:H1 $preterm:m)));
                    (fun (m : preterm) => Control.refine (fun () =>
                        constr:(Negation.elimination.right.disjunction
                                  $preterm:H1 $preterm:m))) ])))
  (only parsing).

Ltac2 modus_tollendo_ponens (h1 : preterm) (h2 : preterm) (p : Std.intro_pattern) :=
  Control.enter (fun () =>
    Local.check_preterms "modus tollendo ponens" [h1; h2];
    first_branch
      (fun () => refuse_premises "modus tollendo ponens" (tollendo_ponens_forms ()) h1 h2)
      (with_flipped h2
        [ (fun (m : preterm) => Std.specialize
            (Local.elaborate preterm:(Negation.elimination.left.disjunction
                        $preterm:h1 $preterm:m), Std.NoBindings) (Some p));
          (fun (m : preterm) => Std.specialize
            (Local.elaborate preterm:(Negation.elimination.right.disjunction
                        $preterm:h1 $preterm:m), Std.NoBindings) (Some p)) ])).

Ltac2 Notation "modus" "tollendo" "ponens" h1(preterm) "," h2(preterm)
    "as" p(intropattern) :=
  modus_tollendo_ponens h1 h2 p.

Ltac2 Notation "modus" "tollendo" "ponens" h1(preterm) "," h2(preterm)
    "|-" p(intropattern) :=
  modus_tollendo_ponens h1 h2 p.

Notation "'modus' 'ponendo' 'tollens' H1 , H2"
    := (ltac2:(first_branch
                (fun () => refuse_premises "modus ponendo tollens" (ponendo_tollens_forms ())
                              preterm:($preterm:H1) preterm:($preterm:H2))
                (with_flipped preterm:($preterm:H2)
                  [ (fun (m : preterm) => Control.refine (fun () =>
                        constr:(Negation.exclusion.left.conjunction
                                  $preterm:H1 $preterm:m)));
                    (fun (m : preterm) => Control.refine (fun () =>
                        constr:(Negation.exclusion.right.conjunction
                                  $preterm:H1 $preterm:m)));
                    (fun (m : preterm) => Control.refine (fun () =>
                        constr:(Negation.exclusion.left.conjunction
                                  (Sejunction.exclusion.conjunction $preterm:H1)
                                  $preterm:m)));
                    (fun (m : preterm) => Control.refine (fun () =>
                        constr:(Negation.exclusion.right.conjunction
                                  (Sejunction.exclusion.conjunction $preterm:H1)
                                  $preterm:m))) ])))
  (only parsing).

Ltac2 modus_ponendo_tollens (h1 : preterm) (h2 : preterm) (p : Std.intro_pattern) :=
  Control.enter (fun () =>
    Local.check_preterms "modus ponendo tollens" [h1; h2];
    first_branch
      (fun () => refuse_premises "modus ponendo tollens" (ponendo_tollens_forms ()) h1 h2)
      (with_flipped h2
        [ (fun (m : preterm) => Std.specialize
            (Local.elaborate preterm:(Negation.exclusion.left.conjunction
                        $preterm:h1 $preterm:m), Std.NoBindings) (Some p));
          (fun (m : preterm) => Std.specialize
            (Local.elaborate preterm:(Negation.exclusion.right.conjunction
                        $preterm:h1 $preterm:m), Std.NoBindings) (Some p));
          (fun (m : preterm) => Std.specialize
            (Local.elaborate preterm:(Negation.exclusion.left.conjunction
                        (Sejunction.exclusion.conjunction $preterm:h1)
                        $preterm:m), Std.NoBindings) (Some p));
          (fun (m : preterm) => Std.specialize
            (Local.elaborate preterm:(Negation.exclusion.right.conjunction
                        (Sejunction.exclusion.conjunction $preterm:h1)
                        $preterm:m), Std.NoBindings) (Some p)) ])).

Ltac2 Notation "modus" "ponendo" "tollens" h1(preterm) "," h2(preterm)
    "as" p(intropattern) :=
  modus_ponendo_tollens h1 h2 p.

Ltac2 Notation "modus" "ponendo" "tollens" h1(preterm) "," h2(preterm)
    "|-" p(intropattern) :=
  modus_ponendo_tollens h1 h2 p.

Notation "'modus' 'aequans' H1 , H2"
    := (ltac2:(first_branch
                (fun () => refuse_premises "modus aequans" (aequans_forms ())
                              preterm:($preterm:H1) preterm:($preterm:H2))
                (with_flipped preterm:($preterm:H2)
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
    first_branch
      (fun () => refuse_premises "modus aequans" (aequans_forms ()) h1 h2)
      (with_flipped h2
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
