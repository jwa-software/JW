(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Tactic.Auxiliary.
From Principia Require Tactic.LEIBNIZ.
From Principia Require Import Core.Identity.
From Principia Require Import Core.Notations.
From Principia Require Import Tactic.Local.
From Principia Require Import Tactic.Ltac.
From Ltac2 Require Array Bool Constr Control Int List Message Std.

Local Unset Elimination Schemes.

(* Things equal to the same thing are equal to one another: a chain of
 * equations, each step written with the formula it reaches and its reason.
 *
 *   euclid <a>
 *     = <b>   per <reasons>
 *     = <c>   per <reasons>          closes the goal <a> = <c>
 *
 *   euclid <a>
 *     = <b>   per <reasons>
 *     = <c>   per <reasons>
 *     |- <p>                         adds <a> = <c> to the context as <p>
 *
 * Inside a term it is a term, the proof of <a> = <c>:
 * [let proof h : a = c := euclid a = b per j = c per k], [ipso (euclid ...)].
 *
 * <reasons> is one reason, or several separated by commas and used in turn:
 *
 *   <j>             the equation <j> proves, its left side replaced by its
 *                   right side in the formula before
 *   <- <j>          the same, the right side replaced by the left
 *   definitionem    the two formulas are the same by computation; it stands
 *                   alone
 *
 * A step holds when the formula before it, rewritten by its reasons, is the
 * formula written: the two are compared as written, nothing reduced. A
 * single <j> that proves the step itself, up to computation, holds as well.
 *
 * No parentheses are needed: a formula ends at [per], a reason at the next
 * [=], [,] or [|-]. A formula that holds a relation or a connective of its
 * own takes them.
 *
 * Refused: a reason that is no equation, or whose side does not occur; a
 * step its reasons do not give; a formula that is the one before it; a <p>
 * already in the context; a chain whose two ends are not the goal's.
 *
 * Nothing anywhere may be named [euclid], [per] or [definitionem].
 *)

Module Euclid. (* Euclid *)

(* The relation a step opens with. *)
(* Euclid.Relation *)
Inductive Relation : Type :=
  | Equal : Relation.

(* One reason of a step, as it was written. *)
(* Euclid.Reason *)
Inductive Reason : Type :=
  | forward    : forall {P : Prop} (_ : P), Reason
  | backward   : forall {P : Prop} (_ : P), Reason
  | definition : Reason.

(* What follows a [per]: the reasons of the step it closes, then the steps
 * after it, each with its relation and its formula.
 *)
(* Euclid.Tail *)
Inductive Tail (A : Type) : Type :=
  | last : forall (_ : Reason), Tail A
  | more : forall (_ : Reason) (_ : Tail A), Tail A
  | step : forall (_ : Reason) (_ : Relation) (_ : A) (_ : Tail A), Tail A.

Arguments last {A} _.
Arguments more {A} _ _.
Arguments step {A} _ _ _ _.

(* A chain as it was written, before any proof: the first formula, the
 * first step, and the rest. Every formula has the one type [A].
 *)
(* Euclid.Chain *)
Inductive Chain : Type :=
  | start : forall {A : Type} (_ : A) (_ : Relation) (_ : A) (_ : Tail A), Chain.

End Euclid. (* Euclid *)

Notation "j" := (Euclid.forward j)
  (in custom euclid_reason at level 69, j constr at level 69, only parsing).
Notation "<- j" := (Euclid.backward j)
  (in custom euclid_reason at level 69, j constr at level 69, only parsing).
(* At the level of the two above, so that the word is read before a term is
 * tried.
 *)
#[warnings="-closed-notation-not-level-0"]
Notation "'definitionem'" := Euclid.definition
  (in custom euclid_reason at level 69, only parsing).

Notation "r" := (Euclid.last r)
  (in custom euclid_tail at level 100, r custom euclid_reason at level 69, only parsing).
Notation "r , t" := (Euclid.more r t)
  (in custom euclid_tail at level 100, r custom euclid_reason at level 69,
   t custom euclid_tail at level 100, only parsing).
Notation "r = b 'per' t" := (Euclid.step r Euclid.Equal b t)
  (in custom euclid_tail at level 100, r custom euclid_reason at level 69,
   b constr at level 69, t custom euclid_tail at level 100, only parsing).

Notation "x = y 'per' t" := (Euclid.start x Euclid.Equal y t)
  (only parsing).

Ltac2 says (s : string) : message := Message.of_string s.

Ltac2 Type relation := [ Equal ].

Ltac2 Type reason := [ Forward (constr) | Backward (constr) | Computation ].

Ltac2 malformed (c : constr) :=
  Local.refuse [says "euclid: "; Message.of_constr c; says " is not a chain as euclid reads one"].

(* The constructor at the head of <c> and what it is applied to. *)
Ltac2 taken_apart (c : constr) : constr * constr array :=
  match Constr.Unsafe.kind c with
  | Constr.Unsafe.App head arguments => (head, arguments)
  | _ => (c, Array.make 0 c)
  end.

Ltac2 read_relation (c : constr) : relation :=
  if Constr.equal c constr:(Euclid.Equal) then Equal else malformed c.

Ltac2 read_reason (c : constr) : reason :=
  let (head, arguments) := taken_apart c in
  if Constr.equal head constr:(@Euclid.forward) then Forward (Array.get arguments 1)
  else if Constr.equal head constr:(@Euclid.backward) then Backward (Array.get arguments 1)
  else if Constr.equal head constr:(Euclid.definition) then Computation
  else malformed c.

(* The reasons of the step being read, then the steps after it, each with
 * its relation, its formula and its reasons.
 *)
Ltac2 rec read_tail (t : constr) : reason list * (relation * constr * reason list) list :=
  let (head, arguments) := taken_apart t in
  if Constr.equal head constr:(@Euclid.last)
  then ([read_reason (Array.get arguments 1)], [])
  else if Constr.equal head constr:(@Euclid.more)
  then
    let (reasons, steps) := read_tail (Array.get arguments 2) in
    (read_reason (Array.get arguments 1) :: reasons, steps)
  else if Constr.equal head constr:(@Euclid.step)
  then
    let (reasons, steps) := read_tail (Array.get arguments 4) in
    ([read_reason (Array.get arguments 1)],
      (read_relation (Array.get arguments 2), Array.get arguments 3, reasons) :: steps)
  else malformed t.

(* The type of the formulas, the first formula, and the steps. *)
Ltac2 read_chain (c : constr) : constr * constr * (relation * constr * reason list) list :=
  let (head, arguments) := taken_apart c in
  if Constr.equal head constr:(@Euclid.start)
  then
    let (reasons, steps) := read_tail (Array.get arguments 4) in
    (Array.get arguments 0, Array.get arguments 1,
      (read_relation (Array.get arguments 2), Array.get arguments 3, reasons) :: steps)
  else malformed c.

Ltac2 at_step (index : int) : message :=
  Message.concat (says "euclid, step ") (Message.concat (Message.of_int index) (says ": ")).

Ltac2 reason_message (r : reason) : message :=
  match r with
  | Forward j => Message.of_constr j
  | Backward j => Message.concat (says "<- ") (Message.of_constr j)
  | Computation => says "definitionem"
  end.

Ltac2 rec reasons_message (reasons : reason list) : message :=
  match reasons with
  | [] => says ""
  | [r] => reason_message r
  | r :: rest =>
      Message.concat (reason_message r) (Message.concat (says ", ") (reasons_message rest))
  end.

(* The type and the two sides of the equation <j> proves. *)
Ltac2 equation_of (index : int) (j : constr) : constr * constr * constr :=
  let t := Constr.type j in
  let refuse (rest : message) :=
    Local.refuse [at_step index; Message.of_constr j; says " proves "; Message.of_constr t; rest] in
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App head arguments =>
      if Bool.and (Auxiliary.is_equality head) (Int.equal (Array.length arguments) 3)
      then (Array.get arguments 0, Array.get arguments 1, Array.get arguments 2)
      else refuse (says ", which is not an equation")
  | Constr.Unsafe.Prod _ _ =>
      refuse
        (Message.concat (says ", a law still waiting for arguments; write ")
          (Message.concat (Message.of_constr j) (says " <arguments>")))
  | _ => refuse (says ", which is not an equation")
  end.

Ltac2 Type outcome := [ Rewritten (constr, constr) | Absent (message) ].

(* <current> with one side of the equation <j> put for the other, and the
 * proof that <current> equals it; [Absent] when that side does not occur.
 *)
Ltac2 rewrite_once
  (index : int) (ty : constr) (current : constr) (forward : bool) (j : constr) : outcome :=
  let (t, l, r) := equation_of index j in
  let from := if forward then l else r in
  let to := if forward then r else l in
  match LEIBNIZ.rewritten t from to current with
  | Some (motive, after) =>
      if LEIBNIZ.well_typed motive
      then
        let e := if forward then j else constr:(@Identity.symmetry $t $l $r $j) in
        Rewritten after constr:(@Identity.congruence $t $ty $from $to $motive $e)
      else
        Local.refuse [at_step index; says "putting "; Message.of_constr to; says " for ";
                      Message.of_constr from; says " in "; Message.of_constr current;
                      says " does not give a well-typed formula"]
  | None =>
      Absent (Message.concat (Message.of_constr from)
               (Message.concat (says " does not occur in ") (Message.of_constr current)))
  end.

(* <current> rewritten by each reason in turn, with the proof that <left>
 * equals the result.
 *)
Ltac2 rec rewrite_all
  (index : int) (ty : constr) (left : constr) (current : constr) (proof : constr option)
  (reasons : reason list) : outcome :=
  match reasons with
  | [] =>
      match proof with
      | Some p => Rewritten current p
      | None => Absent (says "no reason is given")
      end
  | r :: rest =>
      let once :=
        match r with
        | Forward j => rewrite_once index ty current true j
        | Backward j => rewrite_once index ty current false j
        | Computation =>
            Local.refuse [at_step index; says "definitionem stands alone, with no other reason"]
        end in
      match once with
      | Rewritten after p =>
          let joined :=
            match proof with
            | Some q => constr:(@Identity.transitivity $ty $left $current $after $q $p)
            | None => p
            end in
          rewrite_all index ty left after (Some joined) rest
      | Absent m => Absent m
      end
  end.

(* [true] when <j> proves <statement>, up to computation. *)
Ltac2 proves (j : constr) (statement : constr) : bool :=
  Control.plus
    (fun () => let _ := constr:($j : $statement) in true)
    (fun _ => false).

(* The proof of [<left> = <right>] the reasons give: the rewriting first,
 * which compares as written, and then the one reason taken as the proof of
 * the step itself.
 *)
Ltac2 equal_step
  (index : int) (ty : constr) (left : constr) (right : constr) (reasons : reason list) : constr :=
  let statement := constr:(@Identity.T $ty $left $right) in
  match reasons with
  | [Computation] =>
      let p := constr:(@Identity.reflexivity $ty $left) in
      if proves p statement
      then p
      else
        Local.refuse [at_step index; Message.of_constr left; says " does not compute to ";
                      Message.of_constr right]
  | _ =>
      let as_written (m : message) :=
        match reasons with
        | [Forward j] =>
            if proves j statement
            then j
            else
              Local.refuse [at_step index; Message.of_constr j; says " does not prove ";
                            Message.of_constr statement; says ": "; m]
        | _ =>
            Local.refuse [at_step index; says "the reasons "; reasons_message reasons;
                          says " do not prove "; Message.of_constr statement; says ": "; m]
        end in
      match rewrite_all index ty left left None reasons with
      | Rewritten after p =>
          if Constr.equal after right
          then p
          else
            as_written
              (Message.concat (says "they turn the left side into ") (Message.of_constr after))
      | Absent m => as_written m
      end
  end.

(* The statement the chain proves and its proof. *)
Ltac2 derive (c : constr) : constr * constr :=
  let (ty, first, steps) := read_chain c in
  let rec go (index : int) (left : constr) (proof : constr option)
             (steps : (relation * constr * reason list) list) : constr * constr :=
    match steps with
    | [] =>
        match proof with
        | Some p => (constr:(@Identity.T $ty $first $left), p)
        | None => malformed c
        end
    | (Equal, right, reasons) :: rest =>
        if Constr.equal left right
        then
          Local.refuse [at_step index; says "the formula "; Message.of_constr right;
                        says " is the one before it"]
        else
          let p := equal_step index ty left right reasons in
          let joined :=
            match proof with
            | Some q => constr:(@Identity.transitivity $ty $first $left $right $q $p)
            | None => p
            end in
          go (Int.add index 1) right (Some joined) rest
    end in
  go 1 first None steps.

(* The goal closed by the chain's proof. The proof goes in without a cast,
 * which [let proof h : T := euclid ...] would refuse at the top of its value.
 *)
Ltac2 close (statement : constr) (proof : constr) :=
  let goal := Control.goal () in
  Control.plus
    (fun () => Control.refine (fun () => proof))
    (fun _ =>
      Local.refuse [says "euclid: the chain proves "; Message.of_constr statement;
                    says ", but the goal is "; Message.of_constr goal]).

Ltac2 euclid_term (c : unit -> constr) :=
  let (statement, proof) := derive (Local.checked "euclid" c) in
  close statement proof.

Ltac2 euclid_tactic (c : unit -> constr) (name : Std.intro_pattern option) :=
  Control.enter (fun () =>
    let (statement, proof) := derive (Local.checked "euclid" c) in
    match name with
    | Some p =>
        Auxiliary.must_be_new "euclid" p;
        Std.specialize (constr:($proof : $statement), Std.NoBindings) (Some p)
    | None => close statement proof
    end).

(* [ltac2:] is what lets a term run the steps: it opens a goal, the tactic
 * builds the proof, and the proof is the term.
 *)
Notation "'euclid' c" := (ltac2:(euclid_term (fun () => constr:($preterm:c))))
  (only parsing).

(* One notation with the name optional: two that open with the same chain
 * cannot be told apart by the parser.
 *)
Ltac2 Notation "euclid" c(thunk(lconstr)) name(opt(seq("|-", intropattern))) :=
  euclid_tactic c name.
