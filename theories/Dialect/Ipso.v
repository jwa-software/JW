(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Dialect.Idem.
From JW Require Export Dialect.Ltac.
From JW Require Import Dialect.Local.
From Ltac2 Require Array Constr Control Int Std.

(* ipso <H>    closes the goal with <H>, as Rocq's [exact <H>] does
 *
 * Latin for "by itself": the proof given is the whole of it. The preferred
 * use names the closing proof [facto], so the step reads [ipso facto], "by
 * the fact itself"; [facto] alone may be written without [&]. A tactic
 * notation, not a term notation, so [ipso] stays free as a name.
 *
 * <H> is a [preterm], typed against the goal only here, so that a hole or an
 * implicit argument in it is filled from the goal.
 *
 * A goal that is an equation beneath any number of negations also takes an
 * <H> proving it with the equation flipped, [b = a] from [a = b]; <H> is read
 * as written first, and when both readings fail the error is the first one.
 *)

(* The symmetry law of the equation [Idem.equality] names, set with
 * [Ltac2 Set] by the file that proves it; until then nothing is flipped.
 *)
Ltac2 mutable symmetry : unit -> constr option := fun () => None.

(* The negation and its contraposition law, set the same way. *)
Ltac2 mutable negation : unit -> (constr * constr) option := fun () => None.

(* The type with its equation flipped beneath any number of negations, and that number. *)
Ltac2 rec flipped (t : constr) : (constr * int) option :=
  match Constr.Unsafe.kind t with
  | Constr.Unsafe.App head args =>
      if Idem.is_equality head
      then
        if Int.equal (Array.length args) 3
        then
          Some (Constr.Unsafe.make (Constr.Unsafe.App head
                  (Array.of_list [Array.get args 0; Array.get args 2; Array.get args 1])), 0)
        else None
      else
        match negation () with
        | Some pair =>
            let (negated, _) := pair in
            if Constr.equal head negated
            then
              if Int.equal (Array.length args) 1
              then
                match flipped (Array.get args 0) with
                | Some inner =>
                    let (t', depth) := inner in
                    Some (Constr.Unsafe.make (Constr.Unsafe.App head (Array.of_list [t'])),
                          Int.add depth 1)
                | None => None
                end
              else None
            else None
        | None => None
        end
  | _ => None
  end.

(* A function from a proof of a type to a proof of its flip, [depth] negations deep. *)
Ltac2 rec flipper (depth : int) : constr :=
  if Int.equal depth 0
  then
    match symmetry () with
    | Some law => open_constr:($law _ _ _)
    | None => Control.zero (Tactic_failure None)
    end
  else
    match negation () with
    | Some pair =>
        let (_, law) := pair in
        let inner := flipper (Int.sub depth 1) in
        open_constr:($law _ _ $inner)
    | None => Control.zero (Tactic_failure None)
    end.

(* [c] with the equation of its type flipped; a type that is no such equation is refused. *)
Ltac2 flip (c : constr) : constr :=
  match flipped (Constr.type c) with
  | Some pair =>
      let (_, depth) := pair in
      let f := flipper depth in
      open_constr:($f $c)
  | None => Control.zero (Tactic_failure None)
  end.

Ltac2 typed (c : preterm) (t : constr) : constr :=
  Local.checked "ipso" (fun () =>
    Constr.Pretype.pretype
      Constr.Pretype.Flags.constr_flags
      (Constr.Pretype.expected_oftype t)
      c).

Ltac2 exact_preterm (c : preterm) :=
  Control.enter (fun () =>
    let goal := Control.goal () in
    match Control.case (fun () => typed c goal) with
    | Val result => let (proof, _) := result in Std.exact_no_check proof
    | Err first =>
        match flipped goal with
        | Some pair =>
            let (other, depth) := pair in
            Control.once_plus
              (fun () =>
                let proof := typed c other in
                let f := flipper depth in
                Control.refine (fun () => open_constr:($f $proof)))
              (fun _ => Control.zero first)
        | None => Control.zero first
        end
    end).

Ltac2 Notation "ipso" c(preterm) :=
  exact_preterm c.
