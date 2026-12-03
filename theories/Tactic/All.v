(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* The tactic language: Ltac2 with Rocq's own tactic syntax hidden, and the
 * tactics that name no definition of this library. The tactics that apply
 * the laws of [Core] live in [JW.Core.Tactic].
 *)

From JW Require Export Tactic.Auxiliary.
From JW Require Export Tactic.DIVIDE_ET_IMPERA.
From JW Require Export Tactic.EX_FALSO_QUODLIBET.
From JW Require Export Tactic.EXTRO.
From JW Require Export Tactic.EXTROS.
From JW Require Export Tactic.INTRO.
From JW Require Export Tactic.INTROS.
From JW Require Export Tactic.IPSO.
From JW Require Export Tactic.LEIBNIZ.
From JW Require Export Tactic.LEMMA.
From JW Require Export Tactic.LET.
From JW Require Export Tactic.LET_PROOF.
From JW Require Export Tactic.Local.
From JW Require Export Tactic.Ltac.
From JW Require Export Tactic.MATCH.
From JW Require Export Tactic.MV.
From JW Require Export Tactic.QUOD_IDEM_EST.
From JW Require Export Tactic.RM.
From JW Require Export Tactic.SIMPL.
