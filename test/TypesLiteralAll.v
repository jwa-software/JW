(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

(* Guards [JW.Types.Literal.All] by importing that umbrella and nothing else,
 * so anything it fails to re-export is a build failure here.
 *)
From JW Require Import Types.Literal.All.

Definition types_literal_all_delivers_numerals
  : Numeral.Unsigned -> Numeral.Signed -> Verum
  := fun (_ : Numeral.Unsigned) (_ : Numeral.Signed) . I.

Definition types_literal_all_delivers_digits
  : Numeral.Decimal.Digits.T
  := Numeral.Decimal.Digits.Zero Numeral.Decimal.Digits.End.
