(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Coding.Calendar.Gregorian.Date.
From JW Require Import Coding.Calendar.Month.
From JW Require Import Coding.Calendar.Weekday.
From JW Require Import Core.All.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Base.Comparison.
From JW Require Import Types.Former.Assert.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Number.Nat.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Typeclass.Comparable.
From JW Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

(* A date of the ISO 8601 week calendar: an ISO year, a week of it and a day
 * of that week. Week 1 is the week, Monday first, that holds January 4.
 *)
Module IsoWeekDate. (* IsoWeekDate *)

(* Numbers are written in decimal, as in [Date]. *)
Local Open Scope jw_nat0_fast_scope.
Local Open Scope jw_nat_fast_decimal_scope.

Abbreviation Year := Nat.Fast (only parsing).
Abbreviation Week := Nat.Fast (only parsing).
Abbreviation Days := Nat0.Fast (only parsing).

(* The constructor takes only a week that its year has, so the checks it
 * asserts come first.
 *)

(* January 4 of [y]: every month has a day 4, so its proof is [I]. *)
(* january_4th *)
(* [Year -> Date] *)
Definition january_4th := fun (y : Year) . Date.introduction y Month.January 4 I.

(* The day number of the Monday of week 1 of ISO year [y]: January 4 less its
 * place in its week.
 *)
(* week_one_start *)
(* [Year -> Days] *)
Definition week_one_start := fun (y : Year) .
  let n := Date.day_number (january_4th y) in
  Nat0.Fast.sub.saturating n (Weekday.convert.into.nat0.fast (Date.weekday_of_day_number n)).

(* The weeks from the start of week 1 of [y] to that of [y + 1]. *)
(* weeks_in_year *)
(* [Year -> Nat0.Fast] *)
Definition weeks_in_year := fun (y : Year) .
  Nat0.Fast.sub.saturating (week_one_start (y + 1)%nat_fast) (week_one_start y) /. Weekday.days_in_week.

Module test. (* test *)

(* A week is a [Nat.Fast], never 0, so the only check is the number of weeks of
 * its year.
 *)
(* test.valid *)
(* [Year -> Week -> Bool] *)
Definition valid := fun (y : Year) (w : Week) . Nat0.Fast.less_than_or_equal_to w (weeks_in_year y).

End test. (* test *)

(* The ISO year, the week of that year and the day of that week, with the
 * proof that the year has that week.
 *)
Inductive T : Type :=
  | introduction
    : forall (y : Year) (w : Week) (d : Weekday), Assert (test.valid y w) -> T.

Abbreviation IsoWeekDate := T.

(* year *)
(* [IsoWeekDate -> Year] *)
Definition year := fun (x : IsoWeekDate) .
  match x with
  | IsoWeekDate.introduction y _ _ _ => y
  end.

(* week *)
(* [IsoWeekDate -> Week] *)
Definition week := fun (x : IsoWeekDate) .
  match x with
  | IsoWeekDate.introduction _ w _ _ => w
  end.

(* weekday *)
(* [IsoWeekDate -> Weekday] *)
Definition weekday := fun (x : IsoWeekDate) .
  match x with
  | IsoWeekDate.introduction _ _ d _ => d
  end.

(* Two proofs of one validity are equal, so an ISO week date is its year,
 * week and weekday.
 *)
(* extensionality *)
Theorem extensionality
  : forall (x1 : IsoWeekDate) (x2 : IsoWeekDate),
      year x1 = year x2 -> week x1 = week x2 -> weekday x1 = weekday x2 -> x1 = x2.
Proof.
  intros x1 x2.
  match &x1 with | introduction y1 w1 d1 a1 end.
  match &x2 with | introduction y2 w2 d2 a2 end.
  simpl year, week, weekday in |- *.
  intros ey ew ed.
  extro &a2.
  match &ey with | end.
  match &ew with | end.
  match &ed with | end.
  intro a2.
  leibniz (Assert.uniqueness _ &a1 &a2) in |- *.
  quod idem est.
Qed.

Module january. (* january *)

(* january.decomposition *)
Theorem decomposition
  : forall (y : Year), Date.day_number (january_4th y) = Date.days_before_year y + 3.
Proof.
  intro y.
  lemma facto
    : Date.days_before_year y + Date.days_before_month y Month.January
        + Nat0.Fast.sub.saturating 4 1
      = Date.days_before_year y + 3.
  {
    lemma start : Date.days_before_month y Month.January = 0%nat0_fast.
    {
      ipso (Identity.reflexivity _).
    }
    leibniz &start in |- *.
    match (Nat0.Fast.addition.identity (Date.days_before_year &y)) with | _ vanishing end.
    leibniz &vanishing in |- *.
    ipso (Identity.reflexivity (Date.days_before_year &y + 3)).
  }
  ipso facto.
Qed.

(* January 4 of the next year is a year's length later. *)
(* january.succession *)
Theorem succession
  : forall (y : Year),
      Date.day_number (january_4th (y + 1)%nat_fast) = Date.day_number (january_4th y) + Date.days_in_year y.
Proof.
  intro y.
  leibniz
    (january.decomposition (y + 1)%nat_fast),
    (january.decomposition &y),
    (Date.year.succession &y)
    in |- *.
  leibniz
    (Nat0.Fast.addition.associativity (Date.days_before_year &y) (Date.days_in_year &y) 3),
    (Nat0.Fast.addition.commutativity (Date.days_in_year &y) 3),
    <- (Nat0.Fast.addition.associativity (Date.days_before_year &y) 3 (Date.days_in_year &y))
    in |- *.
  quod idem est.
Qed.

(* January 4 is three days after January 1, so its place in its week is that
 * of January 1 moved on three times.
 *)
(* january.weekday *)
Theorem weekday
  : forall (y : Year),
      Date.day_number (january_4th y) %. Weekday.days_in_week
      = Weekday.convert.into.nat0.fast
          (Weekday.next (Weekday.next (Weekday.next
            (Date.weekday_of_day_number (Date.days_before_year y))))).
Proof.
  intro y.
  lemma steps : Date.day_number (january_4th y) = Date.days_before_year y + 1 + 1 + 1.
  {
    leibniz (january.decomposition &y) in |- *.
    leibniz
      (Nat0.Fast.addition.associativity (Date.days_before_year &y + 1) 1 1),
      (Nat0.Fast.addition.associativity (Date.days_before_year &y) 1 (1 + 1))
      in |- *.
    ipso (Identity.reflexivity (Date.days_before_year &y + 3)).
  }
  leibniz <- (Date.weekday.specification (Date.day_number (january_4th &y))) in |- *.
  leibniz &steps in |- *.
  leibniz
    (Date.weekday.succession (Date.days_before_year &y + 1 + 1)),
    (Date.weekday.succession (Date.days_before_year &y + 1)),
    (Date.weekday.succession (Date.days_before_year &y))
    in |- *.
  quod idem est.
Qed.

End january. (* january *)

Module start. (* start *)

(* The start of week 1 is January 4 with its remainder by 7 taken away, so it
 * is the whole weeks of January 4.
 *)
(* start.decomposition *)
Theorem decomposition
  : forall (y : Year),
      week_one_start y
      = (Date.day_number (january_4th y) /. Weekday.days_in_week) * Weekday.days_in_week.
Proof.
  intro y.
  lemma facto
    : Nat0.Fast.sub.saturating (Date.day_number (january_4th y))
        (Weekday.convert.into.nat0.fast (Date.weekday_of_day_number (Date.day_number (january_4th y))))
      = (Date.day_number (january_4th y) /. Weekday.days_in_week) * Weekday.days_in_week.
  {
    leibniz (Date.weekday.specification (Date.day_number (january_4th &y))) in |- *.
    match (Nat0.Fast.division.specification (Date.day_number (january_4th &y)) Weekday.days_in_week)
      with | e _ end.
    let proof f :=
      Nat0.Fast.subtraction.saturating.inversion.addition
        ((Date.day_number (january_4th &y) /. Weekday.days_in_week) * Weekday.days_in_week)
        (Date.day_number (january_4th &y) %. Weekday.days_in_week).
    leibniz &e in &f.
    ipso &f.
  }
  ipso facto.
Qed.

(* start.weekday *)
Theorem weekday : forall (y : Year), Date.weekday_of_day_number (week_one_start y) = Weekday.Monday.
Proof.
  intro y.
  leibniz (start.decomposition &y) in |- *.
  let q := Date.day_number (january_4th y) /. Weekday.days_in_week in |- *.
  lemma positive : 0%nat0_fast < Weekday.days_in_week.
  {
    match (Nat0.Fast.comparison.specification 0%nat0_fast Weekday.days_in_week) with | strict _ end.
    ipso (modus aequans &strict, (Identity.reflexivity Comparison.Less)).
  }
  match (Nat0.Fast.addition.identity (&q * Weekday.days_in_week)) with | _ vanishing end.
  match (Nat0.Fast.division.uniqueness (&q * Weekday.days_in_week) Weekday.days_in_week &q 0%nat0_fast
          (conjoin &vanishing, &positive))
    with | _ remainder end.
  simpl Date.weekday_of_day_number in |- *.
  leibniz &remainder in |- *.
  ipso (Identity.reflexivity Weekday.Monday).
Qed.

(* January 4 lies in the week that week 1 starts. *)
(* start.boundedness *)
Theorem boundedness
  : forall (y : Year),
      week_one_start y <= Date.day_number (january_4th y)
      /\ Date.day_number (january_4th y) < week_one_start y + Weekday.days_in_week.
Proof.
  intro y.
  leibniz (start.decomposition &y) in |- *.
  match (Nat0.Fast.division.specification (Date.day_number (january_4th &y)) Weekday.days_in_week)
    with | e below end.
  let q := Date.day_number (january_4th y) /. Weekday.days_in_week in &e |- *.
  let r := Date.day_number (january_4th y) %. Weekday.days_in_week in &e, &below.
  leibniz <- &e in |- *.
  lemma reflexive : &q * Weekday.days_in_week <= &q * Weekday.days_in_week.
  {
    ipso (disjoin (Identity.reflexivity (&q * Weekday.days_in_week)), _).
  }
  divide et impera.
  - leibniz (Nat0.Fast.addition.commutativity (&q * Weekday.days_in_week) &r) in |- *.
    ipso (Nat0.Fast.addition.right.order.extensivity &r (&q * Weekday.days_in_week)).
  - ipso (Nat0.Fast.addition.order.strict.monotonicity
            (&q * Weekday.days_in_week) &r (&q * Weekday.days_in_week) Weekday.days_in_week
            &reflexive &below).
Qed.

End start. (* start *)

Module year. (* year *)

Module length. (* year.length *)

(* January 4 of the next year is a year's length later; a remainder [r] of
 * January 4 by 7 and a length [l] whose sum is [w] weeks and [s] days, [s]
 * under 7, put the next January 4 [w] whole weeks further.
 *)
(* year.length.quotient *)
Lemma quotient
  : forall (y : Year) (w : Nat0.Fast) (s : Nat0.Fast) {r : Nat0.Fast} {l : Nat.Fast},
      Date.day_number (january_4th y) %. Weekday.days_in_week = r
      -> Date.days_in_year y = l
      -> w * Weekday.days_in_week + s = r + l
      -> s < Weekday.days_in_week
      -> Date.day_number (january_4th (y + 1)%nat_fast) /. Weekday.days_in_week
        = Date.day_number (january_4th y) /. Weekday.days_in_week + w.
Proof.
  intros y w s r l remainder length counted below.
  match (Nat0.Fast.division.specification (Date.day_number (january_4th &y)) Weekday.days_in_week)
    with | e _ end.
  leibniz &remainder in &e.
  let q := Date.day_number (january_4th y) /. Weekday.days_in_week in &e |- *.
  lemma whole
    : (&q + w) * Weekday.days_in_week + s = Date.day_number (january_4th (y + 1)%nat_fast).
  {
    leibniz (january.succession &y), &length in |- *.
    leibniz <- &e in |- *.
    match (Nat0.Fast.multiplication.distributivity.over.addition Weekday.days_in_week &q &w)
      with | _ distributed end.
    leibniz &distributed in |- *.
    leibniz
      (Nat0.Fast.addition.associativity (&q * Weekday.days_in_week) (&w * Weekday.days_in_week) &s),
      (Nat0.Fast.addition.associativity (&q * Weekday.days_in_week) &r l)
      in |- *.
    leibniz &counted in |- *.
    quod idem est.
  }
  match (Nat0.Fast.division.uniqueness
          (Date.day_number (january_4th (&y + 1)%nat_fast)) Weekday.days_in_week (&q + &w) &s
          (conjoin &whole, &below))
    with | quotient _ end.
  ipso &quotient.
Qed.

(* The starts of week 1 are the whole weeks of the two January 4ths, so
 * their distance is the difference of those weeks.
 *)
(* year.length.count *)
Lemma count
  : forall (y : Year) (w : Nat0.Fast),
      Date.day_number (january_4th (y + 1)%nat_fast) /. Weekday.days_in_week
      = Date.day_number (january_4th y) /. Weekday.days_in_week + w
      -> weeks_in_year y = w.
Proof.
  intros y w h.
  lemma positive : 0%nat0_fast < Weekday.days_in_week.
  {
    match (Nat0.Fast.comparison.specification 0%nat0_fast Weekday.days_in_week) with | strict _ end.
    ipso (modus aequans &strict, (Identity.reflexivity Comparison.Less)).
  }
  simpl weeks_in_year in |- *.
  leibniz (start.decomposition (&y + 1)%nat_fast), (start.decomposition &y), &h in |- *.
  let q := Date.day_number (january_4th y) /. Weekday.days_in_week in |- *.
  match (Nat0.Fast.multiplication.distributivity.over.addition Weekday.days_in_week &q &w)
    with | _ distributed end.
  leibniz
    &distributed,
    (Nat0.Fast.addition.commutativity (&q * Weekday.days_in_week) (&w * Weekday.days_in_week)),
    (Nat0.Fast.subtraction.saturating.inversion.addition
      (&w * Weekday.days_in_week) (&q * Weekday.days_in_week))
    in |- *.
  match (Nat0.Fast.addition.identity (&w * Weekday.days_in_week)) with | _ vanishing end.
  match (Nat0.Fast.division.uniqueness (&w * Weekday.days_in_week) Weekday.days_in_week &w 0%nat0_fast
          (conjoin &vanishing, &positive))
    with | quotient _ end.
  ipso &quotient.
Qed.

(* January 1 has one of seven weekdays and the year one of two lengths;
 * each of the fourteen cases puts the next January 4 52 or 53 whole weeks
 * further.
 *)
(* year.length.tabulation *)
Lemma tabulation
  : forall (y : Year),
      Date.day_number (january_4th (y + 1)%nat_fast) /. Weekday.days_in_week
      = Date.day_number (january_4th y) /. Weekday.days_in_week + 52
      \/ Date.day_number (january_4th (y + 1)%nat_fast) /. Weekday.days_in_week
        = Date.day_number (january_4th y) /. Weekday.days_in_week + 53.
Proof.
  intro y.
  lemma below
    : forall (s : Nat0.Fast), Nat0.Fast.compare s Weekday.days_in_week = Comparison.Less -> s < Weekday.days_in_week.
  {
    intros s c.
    match (Nat0.Fast.comparison.specification &s Weekday.days_in_week) with | strict _ end.
    ipso (modus aequans &strict, &c).
  }
  let proof weekday := january.weekday &y.
  extro &weekday.
  match (Date.year.length.dichotomy &y) with | common | leap end.
  -
    match (Date.weekday_of_day_number (Date.days_before_year &y)) with
    | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday
    end; intro weekday.
    + ipso (disjoin (quotient &y 52 4 &weekday &common (Identity.reflexivity _)
                      (&below 4 (Identity.reflexivity _))), _).
    + ipso (disjoin (quotient &y 52 5 &weekday &common (Identity.reflexivity _)
                      (&below 5 (Identity.reflexivity _))), _).
    + ipso (disjoin (quotient &y 52 6 &weekday &common (Identity.reflexivity _)
                      (&below 6 (Identity.reflexivity _))), _).
    + ipso (disjoin _, (quotient &y 53 0%nat0_fast &weekday &common (Identity.reflexivity _)
                          (&below 0%nat0_fast (Identity.reflexivity _)))).
    + ipso (disjoin (quotient &y 52 1 &weekday &common (Identity.reflexivity _)
                      (&below 1 (Identity.reflexivity _))), _).
    + ipso (disjoin (quotient &y 52 2 &weekday &common (Identity.reflexivity _)
                      (&below 2 (Identity.reflexivity _))), _).
    + ipso (disjoin (quotient &y 52 3 &weekday &common (Identity.reflexivity _)
                      (&below 3 (Identity.reflexivity _))), _).
  -
    match (Date.weekday_of_day_number (Date.days_before_year &y)) with
    | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday
    end; intro weekday.
    + ipso (disjoin (quotient &y 52 5 &weekday &leap (Identity.reflexivity _)
                      (&below 5 (Identity.reflexivity _))), _).
    + ipso (disjoin (quotient &y 52 6 &weekday &leap (Identity.reflexivity _)
                      (&below 6 (Identity.reflexivity _))), _).
    + ipso (disjoin _, (quotient &y 53 0%nat0_fast &weekday &leap (Identity.reflexivity _)
                          (&below 0%nat0_fast (Identity.reflexivity _)))).
    + ipso (disjoin _, (quotient &y 53 1 &weekday &leap (Identity.reflexivity _)
                          (&below 1 (Identity.reflexivity _)))).
    + ipso (disjoin (quotient &y 52 2 &weekday &leap (Identity.reflexivity _)
                      (&below 2 (Identity.reflexivity _))), _).
    + ipso (disjoin (quotient &y 52 3 &weekday &leap (Identity.reflexivity _)
                      (&below 3 (Identity.reflexivity _))), _).
    + ipso (disjoin (quotient &y 52 4 &weekday &leap (Identity.reflexivity _)
                      (&below 4 (Identity.reflexivity _))), _).
Qed.

(* year.length.dichotomy *)
Theorem dichotomy : forall (y : Year), weeks_in_year y = 52 \/ weeks_in_year y = 53.
Proof.
  intro y.
  match (year.length.tabulation &y) with | short | long end.
  - ipso (disjoin (year.length.count &y 52 &short), _).
  - ipso (disjoin _, (year.length.count &y 53 &long)).
Qed.

(* A year of 53 weeks is one whose January 1 is a Thursday, or a leap year
 * whose January 1 is a Wednesday: each of the fourteen cases of
 * [tabulation] is checked.
 *)
(* year.length.specification *)
Theorem specification
  : forall (y : Year),
      weeks_in_year y = 53
      <-> (Date.weekday_of_day_number (Date.days_before_year y) = Weekday.Thursday
          \/ (Date.test.leap y = true
              /\ Date.weekday_of_day_number (Date.days_before_year y) = Weekday.Wednesday)).
Proof.
  intro y.
  lemma below
    : forall (s : Nat0.Fast), Nat0.Fast.compare s Weekday.days_in_week = Comparison.Less -> s < Weekday.days_in_week.
  {
    intros s c.
    match (Nat0.Fast.comparison.specification &s Weekday.days_in_week) with | strict _ end.
    ipso (modus aequans &strict, &c).
  }
  lemma distinct : ~ ((52 : Nat0.Fast) = 53).
  {
    simpl (~ _) in |- *.
    intro e.
    let proof f := Option.some.injectivity (congru Nat0.Fast.convert.into.nat.fast, &e).
    ex &f quodlibet.
  }
  let proof weekday := january.weekday &y.
  extro &weekday.
  match (Date.year.length.dichotomy &y) with | common | leap end.
  -
    lemma ordinary : ~ (Date.test.leap y = true).
    {
      simpl (~ _) in |- *.
      intro l.
      let proof f := modus aequans (Date.year.length.specification &y), &l.
      leibniz &common in &f.
      ex &f quodlibet.
    }
    match (Date.weekday_of_day_number (Date.days_before_year &y)) with
    | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday
    end; intro weekday.
    + let proof c := year.length.count &y 52
                      (quotient &y 52 4 &weekday &common (Identity.reflexivity _)
                          (&below 4 (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        -- match &wednesday with | _ e end.
          ex &e quodlibet.
    + let proof c := year.length.count &y 52
                      (quotient &y 52 5 &weekday &common (Identity.reflexivity _)
                          (&below 5 (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        -- match &wednesday with | _ e end.
          ex &e quodlibet.
    + let proof c := year.length.count &y 52
                      (quotient &y 52 6 &weekday &common (Identity.reflexivity _)
                          (&below 6 (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        -- match &wednesday with | l _ end.
          ex (&ordinary &l) quodlibet.
    + let proof c := year.length.count &y 53
                      (quotient &y 53 0%nat0_fast &weekday &common (Identity.reflexivity _)
                          (&below 0%nat0_fast (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        ipso (disjoin (Identity.reflexivity Weekday.Thursday), _).
      * intro h.
        ipso &c.
    + let proof c := year.length.count &y 52
                      (quotient &y 52 1 &weekday &common (Identity.reflexivity _)
                          (&below 1 (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        -- match &wednesday with | _ e end.
          ex &e quodlibet.
    + let proof c := year.length.count &y 52
                      (quotient &y 52 2 &weekday &common (Identity.reflexivity _)
                          (&below 2 (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        -- match &wednesday with | _ e end.
          ex &e quodlibet.
    + let proof c := year.length.count &y 52
                      (quotient &y 52 3 &weekday &common (Identity.reflexivity _)
                          (&below 3 (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        -- match &wednesday with | _ e end.
          ex &e quodlibet.
  -
    lemma leap_year : Date.test.leap y = true.
    {
      ipso (modus aequans (Date.year.length.specification &y), &leap).
    }
    match (Date.weekday_of_day_number (Date.days_before_year &y)) with
    | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday
    end; intro weekday.
    + let proof c := year.length.count &y 52
                      (quotient &y 52 5 &weekday &leap (Identity.reflexivity _)
                          (&below 5 (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        -- match &wednesday with | _ e end.
          ex &e quodlibet.
    + let proof c := year.length.count &y 52
                      (quotient &y 52 6 &weekday &leap (Identity.reflexivity _)
                          (&below 6 (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        -- match &wednesday with | _ e end.
          ex &e quodlibet.
    + let proof c := year.length.count &y 53
                      (quotient &y 53 0%nat0_fast &weekday &leap (Identity.reflexivity _)
                          (&below 0%nat0_fast (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        ipso (disjoin _, (conjoin &leap_year, (Identity.reflexivity Weekday.Wednesday))).
      * intro h.
        ipso &c.
    + let proof c := year.length.count &y 53
                      (quotient &y 53 1 &weekday &leap (Identity.reflexivity _)
                          (&below 1 (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        ipso (disjoin (Identity.reflexivity Weekday.Thursday), _).
      * intro h.
        ipso &c.
    + let proof c := year.length.count &y 52
                      (quotient &y 52 2 &weekday &leap (Identity.reflexivity _)
                          (&below 2 (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        -- match &wednesday with | _ e end.
          ex &e quodlibet.
    + let proof c := year.length.count &y 52
                      (quotient &y 52 3 &weekday &leap (Identity.reflexivity _)
                          (&below 3 (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        -- match &wednesday with | _ e end.
          ex &e quodlibet.
    + let proof c := year.length.count &y 52
                      (quotient &y 52 4 &weekday &leap (Identity.reflexivity _)
                          (&below 4 (Identity.reflexivity _))).
      divide et impera.
      * intro h.
        leibniz &c in &h.
        ex (&distinct &h) quodlibet.
      * intro h.
        match &h with | thursday | wednesday end.
        -- ex &thursday quodlibet.
        -- match &wednesday with | _ e end.
          ex &e quodlibet.
Qed.

(* The whole weeks before January 4 grow by the weeks of the year. *)
(* year.length.carry *)
Theorem carry
  : forall (y : Year),
      Date.day_number (january_4th (y + 1)%nat_fast) /. Weekday.days_in_week
      = Date.day_number (january_4th y) /. Weekday.days_in_week + weeks_in_year y.
Proof.
  intro y.
  match (year.length.tabulation &y) with | short | long end.
  - leibniz (year.length.count &y 52 &short) in |- *.
    ipso &short.
  - leibniz (year.length.count &y 53 &long) in |- *.
    ipso &long.
Qed.

End length. (* year.length *)

(* The next ISO year starts its weeks later by the number of weeks of this
 * one.
 *)
(* year.succession *)
Theorem succession
  : forall (y : Year),
      week_one_start (y + 1)%nat_fast = week_one_start y + weeks_in_year y * Weekday.days_in_week.
Proof.
  intro y.
  leibniz
    (start.decomposition (&y + 1)%nat_fast), (start.decomposition &y), (year.length.carry &y)
    in |- *.
  match (Nat0.Fast.multiplication.distributivity.over.addition
          Weekday.days_in_week
          (Date.day_number (january_4th &y) /. Weekday.days_in_week) (weeks_in_year &y))
    with | _ distributed end.
  ipso &distributed.
Qed.

End year. (* year *)

Module week. (* week *)

(* Week [k], counted from the week of 0001-01-01, belongs to the ISO year of
 * its Thursday: the Thursday lies in that year, so January 4 of the year is
 * no later than the week, and January 4 of the next year is after it.
 *)
(* week.boundedness *)
Theorem boundedness
  : forall (k : Nat0.Fast),
      let y :=
        Date.year
          (Date.convert.from.day_number (k * Weekday.days_in_week + Weekday.convert.into.nat0.fast Weekday.Thursday)) in
      Date.day_number (january_4th y) /. Weekday.days_in_week <= k
      /\ k < Date.day_number (january_4th (y + 1)%nat_fast) /. Weekday.days_in_week.
Proof.
  intros k y.
  lemma thursday : Weekday.convert.into.nat0.fast Weekday.Thursday = 3.
  {
    ipso (Identity.reflexivity _).
  }
  lemma whole
    : forall (m : Nat0.Fast),
        (m + 1) * Weekday.days_in_week = m * Weekday.days_in_week + Weekday.days_in_week.
  {
    intro m.
    match (Nat0.Fast.multiplication.distributivity.over.addition Weekday.days_in_week &m 1)
      with | _ distributed end.
    match (Nat0.Fast.multiplication.identity Weekday.days_in_week) with | one _ end.
    leibniz &distributed, &one in |- *.
    quod idem est.
  }
  match (Date.number.boundedness
          (Date.convert.from.day_number (&k * Weekday.days_in_week + Weekday.convert.into.nat0.fast Weekday.Thursday)))
    with | low high end.
  let &y in &low, &high.
  leibniz
    (Date.number.retraction (&k * Weekday.days_in_week + Weekday.convert.into.nat0.fast Weekday.Thursday)),
    &thursday
    in &low, &high.
  divide et impera.
  -
    match (Ordered.order.strict.trichotomy
            &k (Date.day_number (january_4th &y) /. Weekday.days_in_week))
      with | smaller | rest end.
    +
      let proof s :=
        Nat0.Fast.order.succession
          &k (Date.day_number (january_4th &y) /. Weekday.days_in_week) &smaller.
      let proof t :=
        modus aequans
          (Nat0.Fast.division.characterization
            (&k + 1) (Date.day_number (january_4th &y)) Weekday.days_in_week),
          &s.
      leibniz (january.decomposition &y), (&whole &k) in &t.
      let proof u := Nat0.Fast.addition.order.monotonicity 3 _ _ &low.
      leibniz
        (Nat0.Fast.addition.commutativity 3 (Date.days_before_year &y)),
        (Nat0.Fast.addition.commutativity 3 (&k * Weekday.days_in_week + 3))
        in &u.
      lemma short
        : &k * Weekday.days_in_week + 3 + 3 < &k * Weekday.days_in_week + Weekday.days_in_week.
      {
        simpl Nat0.Fast.LessThan in |- *.
        exists Nat.Fast.Unity.
        leibniz
          (Nat0.Fast.addition.associativity (&k * Weekday.days_in_week + 3) 3 1),
          (Nat0.Fast.addition.associativity (&k * Weekday.days_in_week) 3 (3 + 1))
          in |- *.
        ipso (Identity.reflexivity (&k * Weekday.days_in_week + Weekday.days_in_week)).
      }
      let proof v := Closure.Reflexive.left.absorption &u &short.
      let proof g := Closure.Reflexive.left.absorption &t &v.
      ex (Nat0.Fast.order.strict.irreflexivity _ &g) quodlibet.
    +
      match &rest with | same | greater end.
      * ipso (disjoin (symm &same), _).
      * ipso (disjoin _, &greater).
  -
    let proof s :=
      Nat0.Fast.order.succession
        (&k * Weekday.days_in_week + 3) (Date.days_before_year (&y + 1)%nat_fast) &high.
    let proof u := Nat0.Fast.addition.order.monotonicity 3 _ _ &s.
    leibniz
      (Nat0.Fast.addition.commutativity 3 (&k * Weekday.days_in_week + 3 + 1)),
      (Nat0.Fast.addition.commutativity 3 (Date.days_before_year (&y + 1)%nat_fast))
      in &u.
    lemma level
      : &k * Weekday.days_in_week + 3 + 1 + 3 = (&k + 1) * Weekday.days_in_week.
    {
      leibniz (&whole &k) in |- *.
      leibniz
        (Nat0.Fast.addition.associativity (&k * Weekday.days_in_week + 3) 1 3),
        (Nat0.Fast.addition.associativity (&k * Weekday.days_in_week) 3 (1 + 3))
        in |- *.
      ipso (Identity.reflexivity (&k * Weekday.days_in_week + Weekday.days_in_week)).
    }
    leibniz &level, <- (january.decomposition (&y + 1)%nat_fast) in &u.
    let proof q :=
      modus aequans
        (Nat0.Fast.division.characterization
          (&k + 1) (Date.day_number (january_4th (&y + 1)%nat_fast)) Weekday.days_in_week),
        &u.
    lemma step : &k < &k + 1.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists Nat.Fast.Unity.
      quod idem est.
    }
    ipso (Closure.Reflexive.right.absorption &step &q).
Qed.

(* The converse of [boundedness]: a week between the whole weeks of
 * January 4 of [y] and of [y + 1] has its Thursday in [y].
 *)
(* week.location *)
Theorem location
  : forall (y : Year) (k : Nat0.Fast),
      Date.day_number (january_4th y) /. Weekday.days_in_week <= k
      -> k < Date.day_number (january_4th (y + 1)%nat_fast) /. Weekday.days_in_week
      -> Date.days_before_year y <= k * Weekday.days_in_week + Weekday.convert.into.nat0.fast Weekday.Thursday
        /\ k * Weekday.days_in_week + Weekday.convert.into.nat0.fast Weekday.Thursday
            < Date.days_before_year (y + 1)%nat_fast.
Proof.
  intros y k lower upper.
  lemma thursday : Weekday.convert.into.nat0.fast Weekday.Thursday = 3.
  {
    ipso (Identity.reflexivity _).
  }
  lemma whole
    : forall (m : Nat0.Fast),
        (m + 1) * Weekday.days_in_week = m * Weekday.days_in_week + Weekday.days_in_week.
  {
    intro m.
    match (Nat0.Fast.multiplication.distributivity.over.addition Weekday.days_in_week &m 1)
      with | _ distributed end.
    match (Nat0.Fast.multiplication.identity Weekday.days_in_week) with | one _ end.
    leibniz &distributed, &one in |- *.
    quod idem est.
  }
  lemma positive : 0%nat0_fast < Weekday.days_in_week.
  {
    match (Nat0.Fast.comparison.specification 0%nat0_fast Weekday.days_in_week) with | strict _ end.
    ipso (modus aequans &strict, (Identity.reflexivity Comparison.Less)).
  }
  leibniz &thursday in |- *.
  divide et impera.
  -
    match (Nat0.Fast.division.specification (Date.day_number (january_4th &y)) Weekday.days_in_week)
      with | e below end.
    let a := Date.day_number (january_4th y) /. Weekday.days_in_week in &e, &lower.
    let r := Date.day_number (january_4th y) %. Weekday.days_in_week in &e, &below.
    leibniz (january.decomposition &y) in &e.
    lemma inside
      : Date.days_before_year y + 3 < &a * Weekday.days_in_week + Weekday.days_in_week.
    {
      leibniz <- &e in |- *.
      ipso (Nat0.Fast.addition.order.strict.monotonicity
              (&a * Weekday.days_in_week) &r (&a * Weekday.days_in_week) Weekday.days_in_week
              (disjoin (Identity.reflexivity (&a * Weekday.days_in_week)), _) &below).
    }
    let proof s := Nat0.Fast.order.succession _ _ &inside.
    lemma wide
      : &a * Weekday.days_in_week + Weekday.days_in_week
        = &a * Weekday.days_in_week + 3 + 3 + 1.
    {
      leibniz
        (Nat0.Fast.addition.associativity (&a * Weekday.days_in_week + 3) 3 1),
        (Nat0.Fast.addition.associativity (&a * Weekday.days_in_week) 3 (3 + 1))
        in |- *.
      ipso (Identity.reflexivity (&a * Weekday.days_in_week + Weekday.days_in_week)).
    }
    leibniz &wide in &s.
    leibniz
      (Nat0.Fast.addition.commutativity (Date.days_before_year &y + 3) 1),
      (Nat0.Fast.addition.commutativity (&a * Weekday.days_in_week + 3 + 3) 1)
      in &s.
    let proof c1 := Nat0.Fast.addition.order.cancellation 1 _ _ &s.
    leibniz
      (Nat0.Fast.addition.commutativity (Date.days_before_year &y) 3),
      (Nat0.Fast.addition.commutativity (&a * Weekday.days_in_week + 3) 3)
      in &c1.
    let proof c2 := Nat0.Fast.addition.order.cancellation 3 _ _ &c1.
    lemma multiple : &a * Weekday.days_in_week <= &k * Weekday.days_in_week.
    {
      match &lower with | same | smaller end.
      - leibniz &same in |- *.
        ipso (disjoin (Identity.reflexivity (&k * Weekday.days_in_week)), _).
      - leibniz
          (Nat0.Fast.multiplication.commutativity &a Weekday.days_in_week),
          (Nat0.Fast.multiplication.commutativity &k Weekday.days_in_week)
          in |- *.
        ipso (disjoin _,
                (Nat0.Fast.multiplication.left.order.strict.monotonicity
                  Weekday.days_in_week &a &k &positive &smaller)).
    }
    let proof m3 := Nat0.Fast.addition.order.monotonicity 3 _ _ &multiple.
    leibniz
      (Nat0.Fast.addition.commutativity 3 (&a * Weekday.days_in_week)),
      (Nat0.Fast.addition.commutativity 3 (&k * Weekday.days_in_week))
      in &m3.
    ipso (Closure.Reflexive.transitivity _ _ _ &c2 &m3).
  -
    let proof s := Nat0.Fast.order.succession _ _ &upper.
    let proof t :=
      modus aequans
        (Nat0.Fast.division.characterization
          (&k + 1) (Date.day_number (january_4th (&y + 1)%nat_fast)) Weekday.days_in_week),
        &s.
    leibniz (january.decomposition (&y + 1)%nat_fast), (&whole &k) in &t.
    lemma level
      : &k * Weekday.days_in_week + Weekday.days_in_week
        = &k * Weekday.days_in_week + 3 + 1 + 3.
    {
      leibniz
        (Nat0.Fast.addition.associativity (&k * Weekday.days_in_week + 3) 1 3),
        (Nat0.Fast.addition.associativity (&k * Weekday.days_in_week) 3 (1 + 3))
        in |- *.
      ipso (Identity.reflexivity (&k * Weekday.days_in_week + Weekday.days_in_week)).
    }
    leibniz &level in &t.
    leibniz
      (Nat0.Fast.addition.commutativity (&k * Weekday.days_in_week + 3 + 1) 3),
      (Nat0.Fast.addition.commutativity (Date.days_before_year (&y + 1)%nat_fast) 3)
      in &t.
    let proof c := Nat0.Fast.addition.order.cancellation 3 _ _ &t.
    lemma step : &k * Weekday.days_in_week + 3 < &k * Weekday.days_in_week + 3 + 1.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists Nat.Fast.Unity.
      quod idem est.
    }
    ipso (Closure.Reflexive.right.absorption &step &c).
Qed.

(* The week's place in its ISO year is at most the weeks of that year, by
 * [boundedness] and [year.length.carry].
 *)
(* week.validity *)
Theorem validity
  : forall (k : Nat0.Fast),
      let y :=
        Date.year
          (Date.convert.from.day_number (k * Weekday.days_in_week + Weekday.convert.into.nat0.fast Weekday.Thursday)) in
      Assert
        (test.valid y
          (Nat0.Fast.successor
              (Nat0.Fast.sub.saturating k (Date.day_number (january_4th y) /. Weekday.days_in_week)))).
Proof.
  intros k y.
  match (week.boundedness &k) with | lower upper end.
  let &y in &lower, &upper.
  leibniz (year.length.carry &y) in &upper.
  let a := Date.day_number (january_4th y) /. Weekday.days_in_week in &lower, &upper |- *.
  let proof restored := Nat0.Fast.subtraction.saturating.specification &lower.
  leibniz <- &restored in &upper.
  lemma inner : Nat0.Fast.sub.saturating &k &a < weeks_in_year &y.
  {
    simpl Nat0.Fast.LessThan in &upper |- *.
    match &upper with | j e end.
    leibniz (Nat0.Fast.addition.associativity &a (Nat0.Fast.sub.saturating &k &a) (Nat0.Fast.Positive &j)) in &e.
    match (Nat0.Fast.addition.cancellativity
            &a (Nat0.Fast.sub.saturating &k &a + Nat0.Fast.Positive &j) (weeks_in_year &y))
      with | cancel _ end.
    exists &j.
    ipso (&cancel &e).
  }
  let proof fits := Nat0.Fast.order.succession _ _ &inner.
  leibniz <- (Nat0.Fast.successor.specification (Nat0.Fast.sub.saturating &k &a)) in &fits.
  simpl test.valid in |- *.
  let proof checked :=
    modus aequans
      (Ordered.order.reflection
        (Nat0.Fast.Positive (Nat0.Fast.successor (Nat0.Fast.sub.saturating &k &a))) (weeks_in_year &y)),
      &fits.
  ipso (modus aequans (Assert.specification _), &checked).
Qed.

End week. (* week *)

Module convert. (* convert *)

Module into. (* convert.into *)

(* The date of the day: the start of week 1, the whole weeks before the
 * week, and the day's place in its week.
 *)
(* convert.into.date *)
(* [IsoWeekDate -> Date] *)
Definition date := fun (x : IsoWeekDate) .
  Date.convert.from.day_number
    (week_one_start (year x) + Nat0.Fast.sub.saturating (week x) 1 * Weekday.days_in_week
      + Weekday.convert.into.nat0.fast (weekday x)).

End into. (* convert.into *)

Module from. (* convert.from *)

(* The ISO week date of [d]: its week has [k] whole weeks before it, counted
 * from the week of 0001-01-01, and its ISO year is the year of that week's
 * Thursday. It stands below [week.validity] because its constructor takes
 * that proof.
 *)
(* convert.from.date *)
(* [Date -> IsoWeekDate] *)
Definition date := fun (d : Date) .
  let k := Date.day_number d /. Weekday.days_in_week in
  let y :=
    Date.year (Date.convert.from.day_number (k * Weekday.days_in_week + Weekday.convert.into.nat0.fast Weekday.Thursday)) in
  IsoWeekDate.introduction y
    (Nat0.Fast.successor (Nat0.Fast.sub.saturating k (Date.day_number (january_4th y) /. Weekday.days_in_week)))
    (Date.weekday d) (week.validity k).

End from. (* convert.from *)

End convert. (* convert *)

(* The order of the dates the two stand for. *)
(* compare *)
(* [IsoWeekDate -> IsoWeekDate -> Comparison] *)
Definition compare := fun (x1 : IsoWeekDate) (x2 : IsoWeekDate) .
  Date.compare (convert.into.date x1) (convert.into.date x2).

(* [IsoWeekDate -> IsoWeekDate -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [IsoWeekDate -> IsoWeekDate -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [IsoWeekDate -> IsoWeekDate -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [IsoWeekDate -> IsoWeekDate -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [IsoWeekDate -> IsoWeekDate -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [IsoWeekDate -> IsoWeekDate -> IsoWeekDate] *)
Abbreviation min := (Ordered.min compare).

(* [IsoWeekDate -> IsoWeekDate -> IsoWeekDate] *)
Abbreviation max := (Ordered.max compare).

(* LessThan *)
(* [IsoWeekDate -> IsoWeekDate -> Prop] *)
Definition LessThan := fun (x1 : IsoWeekDate) (x2 : IsoWeekDate) .
  (convert.into.date x1 < convert.into.date x2)%date.

Module conversion. (* conversion *)

Module date. (* conversion.date *)

(* The start of the ISO year and the whole weeks after it give back the whole
 * weeks of the day number, and the weekday its remainder by 7.
 *)
(* conversion.date.retraction *)
Theorem retraction : forall (d : Date), convert.into.date (convert.from.date d) = d.
Proof.
  intro d.
  lemma facto
    : let k := Date.day_number d /. Weekday.days_in_week in
      let y :=
        Date.year
          (Date.convert.from.day_number (k * Weekday.days_in_week + Weekday.convert.into.nat0.fast Weekday.Thursday)) in
      Date.convert.from.day_number
        (week_one_start y
          + Nat0.Fast.sub.saturating
            (Nat0.Fast.successor
                (Nat0.Fast.sub.saturating k (Date.day_number (january_4th y) /. Weekday.days_in_week)))
            1
            * Weekday.days_in_week
          + Weekday.convert.into.nat0.fast (Date.weekday d))
      = d.
  {
    intros k y.
    match (week.boundedness &k) with | lower _ end.
    let &y in &lower.
    leibniz (start.decomposition &y) in |- *.
    let a := Date.day_number (january_4th y) /. Weekday.days_in_week in &lower |- *.
    leibniz
      (Nat0.Fast.successor.specification (Nat0.Fast.sub.saturating &k &a)),
      (Nat0.Fast.subtraction.saturating.inversion.addition (Nat0.Fast.sub.saturating &k &a) 1)
      in |- *.
    simpl Date.weekday in |- *.
    leibniz (Date.weekday.specification (Date.day_number &d)) in |- *.
    match (Nat0.Fast.multiplication.distributivity.over.addition
            Weekday.days_in_week &a (Nat0.Fast.sub.saturating &k &a))
      with | _ distributed end.
    leibniz <- &distributed in |- *.
    leibniz (Nat0.Fast.subtraction.saturating.specification &lower) in |- *.
    match (Nat0.Fast.division.specification (Date.day_number &d) Weekday.days_in_week)
      with | e _ end.
    let &k in &e.
    leibniz &e in |- *.
    ipso (Date.number.section &d).
  }
  ipso facto.
Qed.

(* The day number of [convert.into.date x] is the whole weeks before the week
 * of [x] and the day's place, so its quotient by 7 lies between the whole
 * weeks of the two January 4ths around [x], its Thursday lies in the year of
 * [x], and every part of [x] comes back.
 *)
(* conversion.date.section *)
Theorem section : forall (x : IsoWeekDate), convert.from.date (convert.into.date x) = x.
Proof.
  intro x.
  match &x with | introduction y w d p end.
  lemma place : Weekday.convert.into.nat0.fast d < Weekday.days_in_week.
  {
    match (Nat0.Fast.comparison.specification (Weekday.convert.into.nat0.fast &d) Weekday.days_in_week)
      with | strict _ end.
    lemma facto : Nat0.Fast.compare (Weekday.convert.into.nat0.fast d) Weekday.days_in_week = Comparison.Less.
    {
      match &d with
      | Monday | Tuesday | Wednesday | Thursday | Friday | Saturday | Sunday
      end; ipso (Identity.reflexivity _).
    }
    ipso (modus aequans &strict, &facto).
  }
  lemma within : Nat0.Fast.Positive w <= weeks_in_year y.
  {
    let proof checked := modus aequans (Assert.specification _), &p.
    simpl test.valid in &checked.
    ipso (modus aequans (Ordered.order.reflection (Nat0.Fast.Positive &w) (weeks_in_year &y)),
            &checked).
  }
  lemma restored : Nat0.Fast.sub.saturating w 1 + 1 = Nat0.Fast.Positive w.
  {
    let proof r := Date.year.antecedence.restoration w.
    simpl Date.years_before in &r.
    ipso &r.
  }
  let X := IsoWeekDate.introduction y w d p in |- *.
  lemma retracted
    : Date.day_number (convert.into.date X)
      = week_one_start y + Nat0.Fast.sub.saturating w 1 * Weekday.days_in_week + Weekday.convert.into.nat0.fast d.
  {
    ipso (Date.number.retraction
            (week_one_start &y + Nat0.Fast.sub.saturating w 1 * Weekday.days_in_week
              + Weekday.convert.into.nat0.fast &d)).
  }
  lemma spread
    : week_one_start y + Nat0.Fast.sub.saturating w 1 * Weekday.days_in_week + Weekday.convert.into.nat0.fast d
      = (Date.day_number (january_4th y) /. Weekday.days_in_week + Nat0.Fast.sub.saturating w 1)
          * Weekday.days_in_week
        + Weekday.convert.into.nat0.fast d.
  {
    leibniz (start.decomposition &y) in |- *.
    match (Nat0.Fast.multiplication.distributivity.over.addition
            Weekday.days_in_week
            (Date.day_number (january_4th &y) /. Weekday.days_in_week) (Nat0.Fast.sub.saturating w 1))
      with | _ distributed end.
    leibniz &distributed in |- *.
    quod idem est.
  }
  match (Nat0.Fast.division.uniqueness
          ((Date.day_number (january_4th &y) /. Weekday.days_in_week + Nat0.Fast.sub.saturating w 1)
              * Weekday.days_in_week
            + Weekday.convert.into.nat0.fast &d)
          Weekday.days_in_week
          (Date.day_number (january_4th &y) /. Weekday.days_in_week + Nat0.Fast.sub.saturating w 1)
          (Weekday.convert.into.nat0.fast &d)
          (conjoin (Identity.reflexivity _), &place))
    with | quotient remainder end.
  leibniz <- &spread in &quotient, &remainder.
  lemma next
    : Date.day_number (january_4th y) /. Weekday.days_in_week + Nat0.Fast.sub.saturating w 1 + 1
      <= Date.day_number (january_4th (y + 1)%nat_fast) /. Weekday.days_in_week.
  {
    leibniz (year.length.carry &y) in |- *.
    leibniz
      (Nat0.Fast.addition.associativity
        (Date.day_number (january_4th &y) /. Weekday.days_in_week) (Nat0.Fast.sub.saturating w 1) 1),
      &restored
      in |- *.
    ipso (Nat0.Fast.addition.order.monotonicity
            (Date.day_number (january_4th &y) /. Weekday.days_in_week) _ _ &within).
  }
  lemma step
    : Date.day_number (january_4th y) /. Weekday.days_in_week + Nat0.Fast.sub.saturating w 1
      < Date.day_number (january_4th y) /. Weekday.days_in_week + Nat0.Fast.sub.saturating w 1 + 1.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists Nat.Fast.Unity.
    quod idem est.
  }
  let proof upper := Closure.Reflexive.right.absorption &step &next.
  lemma lower
    : Date.day_number (january_4th y) /. Weekday.days_in_week
      <= Date.day_number (january_4th y) /. Weekday.days_in_week + Nat0.Fast.sub.saturating w 1.
  {
    leibniz
      (Nat0.Fast.addition.commutativity
        (Date.day_number (january_4th &y) /. Weekday.days_in_week) (Nat0.Fast.sub.saturating w 1))
      in |- *.
    ipso (Nat0.Fast.addition.right.order.extensivity
            (Nat0.Fast.sub.saturating w 1) (Date.day_number (january_4th &y) /. Weekday.days_in_week)).
  }
  match (week.location &y
          (Date.day_number (january_4th &y) /. Weekday.days_in_week + Nat0.Fast.sub.saturating w 1)
          &lower &upper)
    with | low high end.
  match (Date.number.boundedness
          (Date.convert.from.day_number
              ((Date.day_number (january_4th &y) /. Weekday.days_in_week + Nat0.Fast.sub.saturating w 1)
                * Weekday.days_in_week
                + Weekday.convert.into.nat0.fast Weekday.Thursday)))
    with | own_low own_high end.
  leibniz
    (Date.number.retraction
      ((Date.day_number (january_4th &y) /. Weekday.days_in_week + Nat0.Fast.sub.saturating w 1)
          * Weekday.days_in_week
        + Weekday.convert.into.nat0.fast Weekday.Thursday))
    in &own_low, &own_high.
  let proof found := Date.year.uniqueness &own_low &own_high &low &high.
  lemma same_year : year (convert.from.date (convert.into.date X)) = year X.
  {
    lemma facto
      : Date.year
          (Date.convert.from.day_number
            ((Date.day_number (convert.into.date X) /. Weekday.days_in_week) * Weekday.days_in_week
              + Weekday.convert.into.nat0.fast Weekday.Thursday))
        = y.
    {
      leibniz &retracted, &quotient in |- *.
      ipso &found.
    }
    ipso facto.
  }
  lemma same_week : week (convert.from.date (convert.into.date X)) = week X.
  {
    lemma facto
      : Nat0.Fast.successor
          (Nat0.Fast.sub.saturating
            (Date.day_number (convert.into.date X) /. Weekday.days_in_week)
            (Date.day_number
                (january_4th
                  (Date.year
                      (Date.convert.from.day_number
                        ((Date.day_number (convert.into.date X) /. Weekday.days_in_week)
                            * Weekday.days_in_week
                          + Weekday.convert.into.nat0.fast Weekday.Thursday))))
              /. Weekday.days_in_week))
        = w.
    {
      leibniz &retracted, &quotient, &found in |- *.
      leibniz
        (Nat0.Fast.addition.commutativity
          (Date.day_number (january_4th &y) /. Weekday.days_in_week) (Nat0.Fast.sub.saturating w 1)),
        (Nat0.Fast.subtraction.saturating.inversion.addition
          (Nat0.Fast.sub.saturating w 1) (Date.day_number (january_4th &y) /. Weekday.days_in_week))
        in |- *.
      let proof s := Date.year.antecedence.section w.
      simpl Date.years_before in &s.
      ipso &s.
    }
    ipso facto.
  }
  lemma same_weekday : weekday (convert.from.date (convert.into.date X)) = weekday X.
  {
    lemma facto : Date.weekday_of_day_number (Date.day_number (convert.into.date X)) = d.
    {
      leibniz &retracted in |- *.
      simpl Date.weekday_of_day_number in |- *.
      leibniz &remainder, (Weekday.conversion.bin0.retraction &d) in |- *.
      ipso (Identity.reflexivity &d).
    }
    ipso facto.
  }
  ipso (extensionality (convert.from.date (convert.into.date &X)) &X &same_year &same_week &same_weekday).
Qed.

(* conversion.date.injectivity *)
Theorem injectivity
  : forall {x1 : IsoWeekDate} {x2 : IsoWeekDate}, convert.into.date x1 = convert.into.date x2 -> x1 = x2.
Proof.
  intros x1 x2 e.
  congru convert.from.date, &e |- f.
  leibniz (conversion.date.section &x1), (conversion.date.section &x2) in &f.
  ipso &f.
Qed.

End date. (* conversion.date *)

End conversion. (* conversion *)

Module weekday. (* weekday *)

Module agreement. (* weekday.agreement *)

(* [convert.from.date] takes the date's weekday as it is. *)
(* weekday.agreement.forward *)
Theorem forward : forall (d : Date), weekday (convert.from.date d) = Date.weekday d.
Proof.
  intro d.
  ipso (Identity.reflexivity (Date.weekday &d)).
Qed.

(* By [conversion.date.section], the weekday of [x] is that of the date
 * [convert.into.date x] read back.
 *)
(* weekday.agreement.backward *)
Theorem backward : forall (x : IsoWeekDate), Date.weekday (convert.into.date x) = weekday x.
Proof.
  intro x.
  ipso (congru weekday, (conversion.date.section &x)).
Qed.

End agreement. (* weekday.agreement *)

End weekday. (* weekday *)

Module order. (* order *)

Module strict. (* order.strict *)

(* order.strict.transitivity *)
Theorem transitivity
  : forall {x1 : IsoWeekDate} {x2 : IsoWeekDate} {x3 : IsoWeekDate},
      LessThan x1 x2 -> LessThan x2 x3 -> LessThan x1 x3.
Proof.
  intros x1 x2 x3 h1 h2.
  simpl LessThan in &h1, &h2 |- *.
  ipso (Date.order.strict.transitivity &h1 &h2).
Qed.

End strict. (* order.strict *)

End order. (* order *)

Module comparison. (* comparison *)

(* comparison.specification *)
Theorem specification
  : forall (x1 : IsoWeekDate) (x2 : IsoWeekDate),
      (compare x1 x2 = Comparison.Less <-> LessThan x1 x2)
      /\ (compare x1 x2 = Comparison.Equal <-> x1 = x2).
Proof.
  intros x1 x2.
  simpl compare, LessThan in |- *.
  let proof s := Date.comparison.specification (convert.into.date &x1) (convert.into.date &x2).
  match &s with | strict equality end.
  divide et impera.
  - ipso &strict.
  - divide et impera.
    + intro c.
      ipso (conversion.date.injectivity (modus aequans &equality, &c)).
    + intro e.
      ipso (modus aequans &equality, (congru convert.into.date, &e)).
Qed.

(* comparison.antisymmetry *)
Theorem antisymmetry
  : forall (x1 : IsoWeekDate) (x2 : IsoWeekDate),
      compare x1 x2 = Comparison.transpose (compare x2 x1).
Proof.
  intros x1 x2.
  simpl compare in |- *.
  ipso (Date.antisymmetry (convert.into.date &x1) (convert.into.date &x2)).
Qed.

End comparison. (* comparison *)

Instance IsoWeekDate_ordered
  : Ordered compare LessThan :=
  {| Ordered.transitivity := @order.strict.transitivity
   ; Ordered.specification := comparison.specification
   ; Ordered.antisymmetry := comparison.antisymmetry |}.

End IsoWeekDate. (* IsoWeekDate *)

Abbreviation IsoWeekDate := IsoWeekDate.T.

Existing Instance IsoWeekDate.IsoWeekDate_ordered.
