(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Coding.Calendar.Month.
From JW Require Import Coding.Calendar.Weekday.
From JW Require Import Core.All.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Base.Comparison.
From JW Require Import Types.Former.Assert.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Former.Product.
From JW Require Import Types.Number.Binary.Bin.
From JW Require Import Types.Number.Nat.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Typeclass.Comparable.
From JW Require Import Types.Typeclass.Ordered.

Local Unset Elimination Schemes.

(* A date of the proleptic Gregorian calendar: the Gregorian leap rule holds
 * for every year, the years count from 1, and day 0 is 0001-01-01.
 *)
Module Date. (* Date *)

(* Numbers are written in decimal: a bare literal is a [Nat.Fast], which
 * stands for a [Nat0.Fast] wherever one is expected, so only zero carries
 * its key.
 *)
Local Open Scope jw_nat0_fast_scope.
Local Open Scope jw_nat_fast_decimal_scope.
Local Open Scope jw_product_scope.

Abbreviation Year := Nat.Fast (only parsing).
Abbreviation Day := Nat.Fast (only parsing).
Abbreviation Days := Nat0.Fast (only parsing).

(* The constructor takes only a day that its month has, so the checks it
 * asserts come first.
 *)

(* The years of each period of the leap rule. *)
(* years_in_quadrennium *)
(* [Nat.Fast] *)
Definition years_in_quadrennium : Nat.Fast := 4.

(* years_in_century *)
(* [Nat.Fast] *)
Definition years_in_century : Nat.Fast := 100.

(* years_in_quadricentennium *)
(* [Nat.Fast] *)
Definition years_in_quadricentennium : Nat.Fast := 400.

(* A year divisible by 4 is a leap year, except one divisible by 100 and not
 * by 400. [days_in_month] reads this test and [test.valid] reads
 * [days_in_month], so it stands here and [test] takes it by abbreviation.
 *)
(* leap *)
(* [Year -> Bool] *)
Definition leap := fun (y : Year) .
  (Nat0.Fast.equal_to (y %. years_in_quadrennium) 0%nat0_fast
    && (! Nat0.Fast.equal_to (y %. years_in_century) 0%nat0_fast
          || Nat0.Fast.equal_to (y %. years_in_quadricentennium) 0%nat0_fast))%bool.

(* days_in_month *)
(* [Year -> Month -> Nat.Fast] *)
Definition days_in_month := fun (y : Year) (m : Month) .
  match m with
  | Month.January   => 31
  | Month.February  =>
      match leap y with
      | true  => 29
      | false => 28
      end
  | Month.March     => 31
  | Month.April     => 30
  | Month.May       => 31
  | Month.June      => 30
  | Month.July      => 31
  | Month.August    => 31
  | Month.September => 30
  | Month.October   => 31
  | Month.November  => 30
  | Month.December  => 31
  end.

Module test. (* test *)

(* [Year -> Bool] *)
Abbreviation leap := Date.leap.

(* A day is a [Nat.Fast], never 0, so the only check is the length of its month. *)
(* test.valid *)
(* [Year -> Month -> Day -> Bool] *)
Definition valid := fun (y : Year) (m : Month) (d : Day) .
  Ordered.less_than_or_equal_to Nat.Fast.compare d (days_in_month y m).

End test. (* test *)

(* The year, the month and the day of the month, with the proof that the
 * month has that day, so no other value can be built.
 *)
Inductive T : Type :=
  | introduction
    : forall (y : Year) (m : Month) (d : Day), Assert (test.valid y m d) -> T.

Abbreviation Date := T.

(* year *)
(* [Date -> Year] *)
Definition year := fun (x : Date) .
  match x with
  | Date.introduction y _ _ _ => y
  end.

(* month *)
(* [Date -> Month] *)
Definition month := fun (x : Date) .
  match x with
  | Date.introduction _ m _ _ => m
  end.

(* day *)
(* [Date -> Day] *)
Definition day := fun (x : Date) .
  match x with
  | Date.introduction _ _ d _ => d
  end.

(* The date, [None] when its month has no such day. *)
(* make *)
(* [Year -> Month -> Day -> Option Date] *)
Definition make := fun (y : Year) (m : Month) (d : Day) .
  Assert.guard (test.valid y m d) (Date.introduction y m d).

(* The lengths of the periods the leap rule repeats over. Each period's leap
 * year is its last year, so a period that is not complete has no leap day.
 * None is zero, so each is a [Nat.Fast] and can divide; it stands for [Days]
 * wherever it is added or multiplied.
 *)
(* days_in_common_year *)
(* [Nat.Fast] *)
Definition days_in_common_year : Nat.Fast := 365.

(* days_in_leap_year *)
(* [Nat.Fast] *)
Definition days_in_leap_year : Nat.Fast := (days_in_common_year + 1)%nat_fast.

(* days_in_year *)
(* [Year -> Nat.Fast] *)
Definition days_in_year := fun (y : Year) .
  match test.leap y with
  | true  => days_in_leap_year
  | false => days_in_common_year
  end.

(* A quadrennium, four years: three common years and a leap year. *)
(* days_in_quadrennium *)
(* [Nat.Fast] *)
Definition days_in_quadrennium : Nat.Fast :=
  ((3%nat_fast_decimal * days_in_common_year) + days_in_leap_year)%nat_fast.

(* A century, 100 years: 25 quadrennia, but the century year is not leap, so
 * the last quadrennium has four common years.
 *)
(* days_in_century *)
(* [Nat.Fast] *)
Definition days_in_century : Nat.Fast :=
  ((24%nat_fast_decimal * days_in_quadrennium) + (years_in_quadrennium * days_in_common_year))%nat_fast.

(* A quadricentennium, 400 years: four centuries, and the last year of the
 * fourth is leap after all.
 *)
(* days_in_quadricentennium *)
(* [Nat.Fast] *)
Definition days_in_quadricentennium : Nat.Fast := ((4%nat_fast_decimal * days_in_century) + 1)%nat_fast.

(* The years before [y], the first year being 1. *)
(* years_before *)
(* [Year -> Nat0.Fast] *)
Definition years_before := fun (y : Year) . Nat0.Fast.sub.saturating y 1.

(* The days before January 1 of [y]: the years before [y] taken apart into
 * whole quadricentennia, then whole centuries, then whole quadrennia, then
 * single years.
 *)
(* days_before_year *)
(* [Year -> Days] *)
Definition days_before_year := fun (y : Year) .
  let n := years_before y in
  let in_quadricentennium := n %. years_in_quadricentennium in
  let in_century := in_quadricentennium %. years_in_century in
  (days_in_quadricentennium * (n /. years_in_quadricentennium))
    + (days_in_century * (in_quadricentennium /. years_in_century))
    + (days_in_quadrennium * (in_century /. years_in_quadrennium))
    + (days_in_common_year * (in_century %. years_in_quadrennium)).

(* The days of [y] before day 1 of [m], each month's count the one before it
 * plus the length of the month before it.
 *)
(* days_before_month *)
(* [Year -> Month -> Days] *)
Definition days_before_month := fun (y : Year) (m : Month) .
  let january   := 0%nat0_fast in
  let february  := january + days_in_month y Month.January in
  let march     := february + days_in_month y Month.February in
  let april     := march + days_in_month y Month.March in
  let may       := april + days_in_month y Month.April in
  let june      := may + days_in_month y Month.May in
  let july      := june + days_in_month y Month.June in
  let august    := july + days_in_month y Month.July in
  let september := august + days_in_month y Month.August in
  let october   := september + days_in_month y Month.September in
  let november  := october + days_in_month y Month.October in
  let december  := november + days_in_month y Month.November in
  match m with
  | Month.January   => january
  | Month.February  => february
  | Month.March     => march
  | Month.April     => april
  | Month.May       => may
  | Month.June      => june
  | Month.July      => july
  | Month.August    => august
  | Month.September => september
  | Month.October   => october
  | Month.November  => november
  | Month.December  => december
  end.

(* The day's place in its year, January 1 being 1. *)
(* day_of_year *)
(* [Date -> Day] *)
Definition day_of_year := fun (x : Date) .
  match days_before_month (year x) (month x) with
  | Nat0.Fast.Zero       => day x
  | Nat0.Fast.Positive p => (p + day x)%nat_fast
  end.

(* The days from 0001-01-01 to the date, 0001-01-01 itself being 0. *)
(* day_number *)
(* [Date -> Days] *)
Definition day_number := fun (x : Date) .
  days_before_year (year x)
    + days_before_month (year x) (month x)
    + Nat0.Fast.sub.saturating (day x) 1.

(* The months from January of year 1 to the date's month, January of year 1
 * being 0.
 *)
(* month_number *)
(* [Date -> Nat0.Fast] *)
Definition month_number := fun (d : Date) .
  years_before (year d) * Month.months_in_year + Month.convert.into.nat0.fast (month d).

(* The weekday of day number [n], 0001-01-01 being a Monday. The remainder
 * by 7 is below 7, so [Weekday.convert.from.nat0.fast] never gives [None] here.
 *)
(* weekday_of_day_number *)
(* [Days -> Weekday] *)
Definition weekday_of_day_number := fun (n : Days) .
  match Weekday.convert.from.nat0.fast (n %. Weekday.days_in_week) with
  | Some w => w
  | None   => Weekday.Monday
  end.

(* weekday *)
(* [Date -> Weekday] *)
Definition weekday := fun (x : Date) . weekday_of_day_number (day_number x).

(* [r] divided by [d], the quotient held at 3: a fourth period may be one day
 * longer than [d], and its last day stays in it.
 *)
(* div_clamped_at_3 *)
(* [Nat0.Fast -> Nat.Fast -> Product Nat0.Fast Nat0.Fast] *)
Definition div_clamped_at_3 := fun (r : Nat0.Fast) (d : Nat.Fast) .
  let quotient := Nat0.Fast.min (r /. d) 3 in
  (quotient, Nat0.Fast.sub.saturating r (quotient * d)).

(* The whole years before day number [n], and the days of its year before it,
 * counted through the quadricentennia, the centuries, the quadrennia and the
 * years.
 *)
(* div_year *)
(* [Days -> Product Nat0.Fast Days] *)
Definition div_year := fun (n : Days) .
  let centuries := div_clamped_at_3 (n %. days_in_quadricentennium) days_in_century in
  let years := div_clamped_at_3 (pi_2 centuries %. days_in_quadrennium) days_in_common_year in
  ((years_in_quadricentennium * (n /. days_in_quadricentennium))
    + (years_in_century * pi_1 centuries)
    + (years_in_quadrennium * (pi_2 centuries /. days_in_quadrennium))
    + pi_1 years,
    pi_2 years).

(* The month and the day of the month of the date which is [days] days after
 * January 1 of year [y].
 *)
(* calendar_date_after_days *)
(* [Year -> Days -> Product Month Day] *)
Definition calendar_date_after_days := fun (y : Year) (days : Days) .
  let begun := fun (m : Month) . Nat0.Fast.less_than_or_equal_to (days_before_month y m) days in
  let month :=
    match begun Month.December with
    | true  => Month.December
    | false =>
        match begun Month.November with
        | true  => Month.November
        | false =>
            match begun Month.October with
            | true  => Month.October
            | false =>
                match begun Month.September with
                | true  => Month.September
                | false =>
                    match begun Month.August with
                    | true  => Month.August
                    | false =>
                        match begun Month.July with
                        | true  => Month.July
                        | false =>
                            match begun Month.June with
                            | true  => Month.June
                            | false =>
                                match begun Month.May with
                                | true  => Month.May
                                | false =>
                                    match begun Month.April with
                                    | true  => Month.April
                                    | false =>
                                        match begun Month.March with
                                        | true  => Month.March
                                        | false =>
                                            match begun Month.February with
                                            | true  => Month.February
                                            | false => Month.January
                                            end
                                        end
                                    end
                                end
                            end
                        end
                    end
                end
            end
        end
    end in
  (month, Nat0.Fast.successor (Nat0.Fast.sub.saturating days (days_before_month y month))).

(* The month in year [y] that holds the date [days] days after January 1. *)
(* month_after_days *)
(* [Year -> Days -> Month] *)
Definition month_after_days := fun (y : Year) (days : Days) .
  pi_1 (calendar_date_after_days y days).

(* The day of the month of the date [days] days after January 1 of year [y]. *)
(* day_of_month_after_days *)
(* [Year -> Days -> Day] *)
Definition day_of_month_after_days := fun (y : Year) (days : Days) .
  pi_2 (calendar_date_after_days y days).

(* The order of time: by year, then by month, then by day. *)
(* compare *)
(* [Date -> Date -> Comparison] *)
Definition compare := fun (x1 : Date) (x2 : Date) .
  match Nat.Fast.compare (year x1) (year x2) with
  | Comparison.Less    => Comparison.Less
  | Comparison.Equal   =>
      match Month.compare (month x1) (month x2) with
      | Comparison.Less    => Comparison.Less
      | Comparison.Equal   => Nat.Fast.compare (day x1) (day x2)
      | Comparison.Greater => Comparison.Greater
      end
  | Comparison.Greater => Comparison.Greater
  end.

(* [Date -> Date -> Bool] *)
Abbreviation equal_to := (Ordered.equal_to compare).

(* [Date -> Date -> Bool] *)
Abbreviation less_than_or_equal_to := (Ordered.less_than_or_equal_to compare).

(* [Date -> Date -> Bool] *)
Abbreviation less_than := (Ordered.less_than compare).

(* [Date -> Date -> Bool] *)
Abbreviation greater_than_or_equal_to := (Ordered.greater_than_or_equal_to compare).

(* [Date -> Date -> Bool] *)
Abbreviation greater_than := (Ordered.greater_than compare).

(* [Date -> Date -> Date] *)
Abbreviation min := (Ordered.min compare).

(* [Date -> Date -> Date] *)
Abbreviation max := (Ordered.max compare).

(* [x1] comes before [x2] in the order of time. *)
(* LessThan *)
(* [Date -> Date -> Prop] *)
Definition LessThan := fun (x1 : Date) (x2 : Date) . compare x1 x2 = Comparison.Less.

Notation "x1 < x2" := (LessThan x1 x2) (only parsing)
  : jw_date_scope.

(* LessThanOrEqualTo *)
(* [Date -> Date -> Prop] *)
Definition LessThanOrEqualTo := Closure.Reflexive LessThan.

Notation "x1 <= x2" := (LessThanOrEqualTo x1 x2) (only parsing)
  : jw_date_scope.

Notation "x1 > x2" := (LessThan x2 x1) (only parsing)
  : jw_date_scope.
Notation "x1 >= x2" := (LessThanOrEqualTo x2 x1) (only parsing)
  : jw_date_scope.

(* antisymmetry *)
Theorem antisymmetry
  : forall (x1 : Date) (x2 : Date), compare x1 x2 = Comparison.transpose (compare x2 x1).
Proof.
  intros x1 x2.
  match &x1 with | introduction y1 m1 d1 a1 end.
  match &x2 with | introduction y2 m2 d2 a2 end.
  simpl compare, year, month, day in |- *.
  leibniz
    (Nat.Fast.comparison.antisymmetry &y1 &y2),
    (Month.comparison.antisymmetry &m1 &m2),
    (Nat.Fast.comparison.antisymmetry &d1 &d2)
    in |- *.
  match (Nat.Fast.compare &y2 &y1) with | | | end;
    match (Month.compare &m2 &m1) with | | | end;
    match (Nat.Fast.compare &d2 &d1) with | | | end;
    simpl in |- *; quod idem est.
Qed.

(* Equal years, months and days make the same date, the proofs of validity
 * being equal by [Assert.uniqueness].
 *)
(* separation *)
Theorem separation : forall (x1 : Date) (x2 : Date), compare x1 x2 = Comparison.Equal -> x1 = x2.
Proof.
  intros x1 x2 h.
  match &x1 with | introduction y1 m1 d1 a1 end.
  match &x2 with | introduction y2 m2 d2 a2 end.
  simpl compare, year, month, day in &h.
  match (Nat.Fast.compare &y1 &y2) with | | | end |- cy.
  - ex &h quodlibet.
  - match (Month.compare &m1 &m2) with | | | end |- cm.
    + ex &h quodlibet.
    + match (Nat.Fast.comparison.specification &y1 &y2) with | _ year_equality end.
      match (Month.comparison.specification &m1 &m2) with | _ month_equality end.
      match (Nat.Fast.comparison.specification &d1 &d2) with | _ day_equality end.
      let proof ey := modus aequans &year_equality, &cy.
      let proof em := modus aequans &month_equality, &cm.
      let proof ed := modus aequans &day_equality, &h.
      match &ey with | end.
      match &em with | end.
      match &ed with | end.
      leibniz (Assert.uniqueness _ &a1 &a2) in |- *.
      quod idem est.
    + ex &h quodlibet.
  - ex &h quodlibet.
Qed.

(* Two proofs of one validity are equal, so a date is its year, month and
 * day.
 *)
(* extensionality *)
Theorem extensionality
  : forall (x1 : Date) (x2 : Date),
      year x1 = year x2 -> month x1 = month x2 -> day x1 = day x2 -> x1 = x2.
Proof.
  intros x1 x2.
  match &x1 with | introduction y1 m1 d1 a1 end.
  match &x2 with | introduction y2 m2 d2 a2 end.
  simpl year, month, day in |- *.
  intros ey em ed.
  extro &a2.
  match &ey with | end.
  match &em with | end.
  match &ed with | end.
  intro a2.
  leibniz (Assert.uniqueness _ &a1 &a2) in |- *.
  quod idem est.
Qed.

Module leap. (* leap *)

(* The statement adds years, so [+] is read as [Nat.Fast]'s. *)
Local Open Scope jw_nat_fast_scope.
Local Open Scope jw_nat_fast_decimal_scope.

(* leap.periodicity *)
Theorem periodicity : forall (y : Year), test.leap (y + 400) = test.leap y.
Proof.
  intro y.
  lemma four : (y + 400) %. 4 = y %. 4.
  {
    lemma zero : 400 %. 4 = 0%nat0_fast.
    {
      simpl Nat0.Fast.modulo in |- *.
      simpl in |- *.
      quod idem est.
    }
    ipso (Nat0.Fast.modulo.sum.right.invariance y 400 4 &zero).
  }
  lemma hundred : (y + 400) %. 100 = y %. 100.
  {
    lemma zero : 400 %. 100 = 0%nat0_fast.
    {
      simpl Nat0.Fast.modulo in |- *.
      simpl in |- *.
      quod idem est.
    }
    ipso (Nat0.Fast.modulo.sum.right.invariance y 400 100 &zero).
  }
  lemma four_hundred : (y + 400) %. 400 = y %. 400.
  {
    lemma zero : 400 %. 400 = 0%nat0_fast.
    {
      simpl Nat0.Fast.modulo in |- *.
      simpl in |- *.
      quod idem est.
    }
    ipso (Nat0.Fast.modulo.sum.right.invariance y 400 400 &zero).
  }
  simpl test.leap in |- *.
  simpl years_in_quadrennium, years_in_century, years_in_quadricentennium in |- *.
  leibniz &four, &hundred, &four_hundred in |- *.
  quod idem est.
Qed.

End leap. (* leap *)

Module month. (* month *)

Module length. (* month.length *)

(* The statement compares days of a month, so [<=] is read as [Nat.Fast]'s. *)
Local Open Scope jw_nat_fast_scope.
Local Open Scope jw_nat_fast_decimal_scope.

(* month.length.boundedness *)
Theorem boundedness
  : forall (y : Year) (m : Month), 28 <= days_in_month y m /\ days_in_month y m <= 31.
Proof.
  intros y m.
  lemma lower : Ordered.less_than_or_equal_to Nat.Fast.compare 28 (days_in_month y m) = true.
  {
    simpl days_in_month, Ordered.less_than_or_equal_to, Nat.Fast.compare in |- *.
    match (test.leap &y) with | | end;
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; simpl in |- *; quod idem est.
  }
  lemma upper : Ordered.less_than_or_equal_to Nat.Fast.compare (days_in_month y m) 31 = true.
  {
    simpl days_in_month, Ordered.less_than_or_equal_to, Nat.Fast.compare in |- *.
    match (test.leap &y) with | | end;
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; simpl in |- *; quod idem est.
  }
  divide et impera.
  - ipso (modus aequans (Ordered.order.reflection 28 (days_in_month &y &m)), &lower).
  - ipso (modus aequans (Ordered.order.reflection (days_in_month &y &m) 31), &upper).
Qed.

End length. (* month.length *)

(* Each month's count is defined as the one before it plus the length of the
 * month before it, so each case reduces to the same term on both sides.
 *)
(* month.succession *)
Theorem succession
  : forall (y : Year) (m : Month),
      ~ (m = Month.December)
      -> days_before_month y (Month.next m) = days_before_month y m + days_in_month y m.
Proof.
  intros y m h.
  match &m with
  | January | February | March | April | May | June
  | July | August | September | October | November | December
  end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
  - ex (&h (refl Month.December)) quodlibet.
Qed.

(* month.completion *)
Theorem completion
  : forall (y : Year), days_before_month y Month.December + 31 = days_in_year y.
Proof.
  intro y.
  simpl days_before_month, days_in_month, days_in_year in |- *.
  simpl days_in_leap_year, days_in_common_year in |- *.
  match (test.leap &y) with | | end;
    simpl in |- *; simpl Nat.Fast.add in |- *; simpl in |- *; quod idem est.
Qed.

(* month.boundedness *)
Theorem boundedness
  : forall (y : Year) (m : Month),
      days_before_month y m + days_in_month y m <= days_in_year y.
Proof.
  intros y m.
  lemma facto
    : Ordered.less_than_or_equal_to Nat0.Fast.compare
        (days_before_month y m + days_in_month y m) (days_in_year y)
      = true.
  {
    simpl days_before_month, days_in_month, days_in_year, Ordered.less_than_or_equal_to, Nat0.Fast.compare
      in |- *.
    match (test.leap &y) with | | end;
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; simpl in |- *; quod idem est.
  }
  ipso (modus aequans
          (Ordered.order.reflection
            (days_before_month &y &m + days_in_month &y &m) (days_in_year &y)),
          &facto).
Qed.

(* The days through a month are at most the days before any later month.
 * The check is computed for every pair of months and both kinds of year;
 * a pair that is not in order checks [true].
 *)
(* month.monotonicity *)
Theorem monotonicity
  : forall (y : Year) (m1 : Month) (m2 : Month),
      Month.compare m1 m2 = Comparison.Less
      -> days_before_month y m1 + days_in_month y m1 <= days_before_month y m2.
Proof.
  intros y m1 m2 h.
  lemma facto
    : match Month.compare m1 m2 with
      | Comparison.Less    =>
          Ordered.less_than_or_equal_to Nat0.Fast.compare
            (days_before_month y m1 + days_in_month y m1) (days_before_month y m2)
      | Comparison.Equal   => true
      | Comparison.Greater => true
      end
      = true.
  {
    simpl Month.compare in |- *.
    simpl days_before_month, days_in_month, Nat.Fast.compare, Ordered.less_than_or_equal_to, Nat0.Fast.compare
      in |- *.
    match (test.leap &y) with | | end;
      match &m1 with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end;
      match &m2 with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; simpl in |- *; quod idem est.
  }
  leibniz &h in &facto.
  ipso (modus aequans
          (Ordered.order.reflection
            (days_before_month &y &m1 + days_in_month &y &m1) (days_before_month &y &m2)),
          &facto).
Qed.

Module validity. (* month.validity *)

(* month.validity.minimum *)
Theorem minimum : forall (y : Year) (m : Month), Assert (test.valid y m 1).
Proof.
  intros y m.
  lemma facto : test.valid y m 1 = true.
  {
    simpl test.valid, days_in_month, Ordered.less_than_or_equal_to, Nat.Fast.compare in |- *.
    match (test.leap &y) with | | end;
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; simpl in |- *; quod idem est.
  }
  ipso (modus aequans (Assert.specification _), &facto).
Qed.

(* month.validity.maximum *)
Theorem maximum : forall (y : Year) (m : Month), Assert (test.valid y m (days_in_month y m)).
Proof.
  intros y m.
  lemma facto : test.valid y m (days_in_month y m) = true.
  {
    simpl test.valid, days_in_month, Ordered.less_than_or_equal_to, Nat.Fast.compare in |- *.
    match (test.leap &y) with | | end;
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; simpl in |- *; quod idem est.
  }
  ipso (modus aequans (Assert.specification _), &facto).
Qed.

(* A day held at the month's length is at most the month's length. *)
(* month.validity.clamping *)
Theorem clamping
  : forall (y : Year) (m : Month) (n : Day),
      Assert (test.valid y m (Nat.Fast.min n (days_in_month y m))).
Proof.
  intros y m n.
  let proof below :=
    @Ordered.minimum.right.projection _ Nat.Fast.compare Nat.Fast.LessThan _ &n (days_in_month &y &m).
  let proof checked :=
    modus aequans
      (Ordered.order.reflection (Nat.Fast.min &n (days_in_month &y &m)) (days_in_month &y &m)),
      &below.
  simpl test.valid in |- *.
  ipso (modus aequans (Assert.specification _), &checked).
Qed.

End validity. (* month.validity *)

(* The remainder by 12 is one of 0 to 11, pinned from 11 down, and each has
 * its month; so a month always answers it.
 *)
(* month.totality *)
Theorem totality
  : forall (n : Nat0.Fast), ~ (Month.convert.from.nat0.fast (n %. Month.months_in_year) = None).
Proof.
  intro n.
  match (Nat0.Fast.division.specification n Month.months_in_year) with | _ below end.
  let r := n %. Month.months_in_year in &below |- *.
  let proof r := &r.
  lemma pin : forall (k : Nat0.Fast), r < k + 1 -> r = k \/ r < k.
  {
    intros k h.
    match (Ordered.order.strict.trichotomy r k) with | smaller | rest end.
    - ipso (disjoin _, &smaller).
    - match &rest with | same | greater end.
      + ipso (disjoin &same, _).
      + let proof after := Nat0.Fast.order.succession &k &r &greater.
        let proof loop := Closure.Reflexive.left.absorption &after &h.
        ex (Nat0.Fast.order.strict.irreflexivity (&k + 1) &loop) quodlibet.
  }
  simpl (~ _) in |- *.
  intro e.
  match (&pin 11 &below) with | eleven | below11 end.
  {
    leibniz &eleven in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 10 &below11) with | ten | below10 end.
  {
    leibniz &ten in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 9 &below10) with | nine | below9 end.
  {
    leibniz &nine in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 8 &below9) with | eight | below8 end.
  {
    leibniz &eight in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 7 &below8) with | seven | below7 end.
  {
    leibniz &seven in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 6 &below7) with | six | below6 end.
  {
    leibniz &six in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 5 &below6) with | five | below5 end.
  {
    leibniz &five in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 4 &below5) with | four | below4 end.
  {
    leibniz &four in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 3 &below4) with | three | below3 end.
  {
    leibniz &three in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 2 &below3) with | two | below2 end.
  {
    leibniz &two in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 1 &below2) with | one | below1 end.
  {
    leibniz &one in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 0%nat0_fast &below1) with | zero | below0 end.
  {
    leibniz &zero in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match &below0 with | k f end.
  match &r with | | p end.
  {
    simpl in &f.
    ex &f quodlibet.
  }
  simpl in &f.
  ex &f quodlibet.
Qed.

End month. (* month *)

Module year. (* year *)

Module length. (* year.length *)

(* year.length.dichotomy *)
Theorem dichotomy : forall (y : Year), days_in_year y = 365 \/ days_in_year y = 366.
Proof.
  intro y.
  simpl days_in_year in |- *.
  match (test.leap &y) with | | end.
  - ipso (disjoin _, (refl 366)).
  - ipso (disjoin (refl 365), _).
Qed.

(* year.length.specification *)
Theorem specification : forall (y : Year), days_in_year y = 366 <-> test.leap y = true.
Proof.
  intro y.
  simpl days_in_year in |- *.
  simpl days_in_leap_year, days_in_common_year in |- *.
  match (test.leap &y) with | | end.
  - divide et impera.
    + intro e.
      quod idem est.
    + intro e.
      simpl Nat.Fast.add in |- *.
      simpl in |- *.
      quod idem est.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro e.
      ex &e quodlibet.
Qed.

End length. (* year.length *)

Module antecedence. (* year.antecedence *)

(* Both sides are read in [Nat0], where [y] is [1] or a successor and each
 * case computes.
 *)
(* year.antecedence.translation *)
Theorem translation
  : forall (y : Year) (k : Nat.Fast), years_before (y + k)%nat_fast = years_before y + k.
Proof.
  intros y k.
  lemma facto
    : Nat0.Fast.convert.into.nat0 (years_before (y + k)%nat_fast)
      = Nat0.Fast.convert.into.nat0 (years_before y + k).
  {
    simpl years_before in |- *.
    leibniz
      (Nat0.Fast.conversion.subtraction.saturating (y + k)%nat_fast 1),
      (Nat0.Fast.conversion.addition (Nat0.Fast.sub.saturating y 1) k),
      (Nat0.Fast.conversion.subtraction.saturating y 1)
      in |- *.
    simpl Nat0.Fast.convert.into.nat0 in |- *.
    leibniz (Nat.Fast.conversion.addition &y &k) in |- *.
    let a := Nat.Fast.convert.into.nat &y in |- *.
    let proof a := &a.
    extro &a.
    intro a.
    match &a with | One | Successor a' end.
    - simpl in |- *.
      quod idem est.
    - simpl in |- *.
      quod idem est.
  }
  ipso (Nat0.Fast.conversion.injectivity &facto).
Qed.

(* Read in [Nat0] as [translation] is, with the [1] put first so that each
 * case computes.
 *)
(* year.antecedence.restoration *)
Theorem restoration : forall (y : Year), years_before y + 1 = y.
Proof.
  intro y.
  lemma facto : Nat0.Fast.convert.into.nat0 (years_before y + 1) = Nat0.Fast.convert.into.nat0 y.
  {
    simpl years_before in |- *.
    leibniz
      (Nat0.Fast.conversion.addition (Nat0.Fast.sub.saturating y 1) 1),
      (Nat0.Fast.conversion.subtraction.saturating y 1)
      in |- *.
    simpl Nat0.Fast.convert.into.nat0 in |- *.
    leibniz
      (Nat0.addition.commutativity
        (Nat0.sub.saturating
            (Nat0.Positive (Nat.Fast.convert.into.nat &y)) (Nat0.Positive (Nat.Fast.convert.into.nat 1)))
        (Nat0.Positive (Nat.Fast.convert.into.nat 1)))
      in |- *.
    let a := Nat.Fast.convert.into.nat &y in |- *.
    let proof a := &a.
    extro &a.
    intro a.
    match &a with | One | Successor a' end.
    - simpl in |- *.
      quod idem est.
    - simpl in |- *.
      quod idem est.
  }
  ipso (Nat0.Fast.conversion.injectivity &facto).
Qed.

(* year.antecedence.section *)
Theorem section : forall (y : Year), Nat0.Fast.successor (years_before y) = y.
Proof.
  intro y.
  let proof e :=
    trans (Nat0.Fast.successor.specification (years_before &y)), (year.antecedence.restoration &y).
  ipso (Option.some.injectivity (congru Nat0.Fast.convert.into.nat.fast, &e)).
Qed.

End antecedence. (* year.antecedence *)

(* 400 more years before [y] add one whole quadricentennium and leave the rest
 * of the decomposition as it was.
 *)
(* year.periodicity *)
Theorem periodicity
  : forall (y : Year),
      days_before_year (y + 400%nat_fast_decimal)%nat_fast
      = days_before_year y + days_in_quadricentennium.
Proof.
  intro y.
  simpl days_before_year in |- *.
  simpl years_in_quadrennium, years_in_century, years_in_quadricentennium in |- *.
  leibniz (year.antecedence.translation &y 400) in |- *.
  let n := years_before &y in |- *.
  lemma quotient : (n + 400) /. 400 = (n /. 400) + 1.
  {
    ipso (Nat0.Fast.division.translation n 400).
  }
  lemma remainder : (n + 400) %. 400 = n %. 400.
  {
    lemma zero : 400 %. 400 = 0%nat0_fast.
    {
      simpl Nat0.Fast.modulo in |- *.
      simpl in |- *.
      quod idem est.
    }
    ipso (Nat0.Fast.modulo.sum.right.invariance n 400 400 &zero).
  }
  leibniz &quotient, &remainder in |- *.
  match (Nat0.Fast.multiplication.distributivity.over.addition
          days_in_quadricentennium (n /. 400) 1)
    with | left _ end.
  leibniz &left in |- *.
  match (Nat0.Fast.multiplication.identity days_in_quadricentennium) with | _ right end.
  leibniz &right in |- *.
  lemma swap
    : forall (u : Nat0.Fast) (v : Nat0.Fast),
        (u + days_in_quadricentennium) + v = (u + v) + days_in_quadricentennium.
  {
    intros u v.
    leibniz
      (Nat0.Fast.addition.associativity &u days_in_quadricentennium &v),
      (Nat0.Fast.addition.commutativity days_in_quadricentennium &v),
      <- (Nat0.Fast.addition.associativity &u &v days_in_quadricentennium)
      in |- *.
    quod idem est.
  }
  let a := days_in_quadricentennium * (n /. 400) in |- *.
  let b := days_in_century * ((n %. 400) /. 100) in |- *.
  let c := days_in_quadrennium * (((n %. 400) %. 100) /. 4) in |- *.
  let e := days_in_common_year * (((n %. 400) %. 100) %. 4) in |- *.
  leibniz (&swap &a &b), (&swap (&a + &b) &c), (&swap ((&a + &b) + &c) &e) in |- *.
  quod idem est.
Qed.

(* One more year before [y] carries through the decomposition and stops at
 * one of four levels: the single years, which adds a common year; the
 * quadrennia, a leap year; the centuries, a common century year; the
 * quadricentennia, a leap year divisible by 400. Each level of the carry is
 * the one the leap rule reads for [y].
 *)
(* year.succession *)
Theorem succession
  : forall (y : Year),
      days_before_year (y + 1)%nat_fast = days_before_year y + days_in_year y.
Proof.
  intro y.
  simpl days_before_year in |- *.
  simpl years_in_quadrennium, years_in_century, years_in_quadricentennium in |- *.
  leibniz (year.antecedence.translation &y 1) in |- *.
  let n := years_before &y in |- *.
  let proof restored := year.antecedence.restoration &y.
  let &n in &restored.
  match (Nat0.Fast.division.specification n 400) with | _ below400 end.
  match (Nat0.Fast.division.specification (n %. 400) 100) with | _ below100 end.
  match (Nat0.Fast.division.specification ((n %. 400) %. 100) 4) with | _ below4 end.
  lemma hundred : (n %. 400) %. 100 = n %. 100.
  {
    ipso (Nat0.Fast.modulo.nesting n 100 4).
  }
  lemma four : ((n %. 400) %. 100) %. 4 = n %. 4.
  {
    leibniz &hundred in |- *.
    ipso (Nat0.Fast.modulo.nesting n 4 25).
  }
  lemma hundred_y : (y %. 400) %. 100 = y %. 100.
  {
    ipso (Nat0.Fast.modulo.nesting y 100 4).
  }
  lemma four_y : (y %. 100) %. 4 = y %. 4.
  {
    ipso (Nat0.Fast.modulo.nesting y 4 25).
  }
  lemma zero_by_hundred : 0%nat0_fast /. 100 = 0%nat0_fast.
  {
    simpl Nat0.Fast.divide in |- *.
    simpl in |- *.
    quod idem est.
  }
  lemma zero_mod_hundred : 0%nat0_fast %. 100 = 0%nat0_fast.
  {
    simpl Nat0.Fast.modulo in |- *.
    simpl in |- *.
    quod idem est.
  }
  lemma zero_by_four : 0%nat0_fast /. 4 = 0%nat0_fast.
  {
    simpl Nat0.Fast.divide in |- *.
    simpl in |- *.
    quod idem est.
  }
  lemma zero_mod_four : 0%nat0_fast %. 4 = 0%nat0_fast.
  {
    simpl Nat0.Fast.modulo in |- *.
    simpl in |- *.
    quod idem est.
  }
  lemma last_by_hundred : 399 /. 100 = 3.
  {
    simpl Nat0.Fast.divide in |- *.
    simpl in |- *.
    quod idem est.
  }
  lemma last_mod_hundred : 399 %. 100 = 99.
  {
    simpl Nat0.Fast.modulo in |- *.
    simpl in |- *.
    quod idem est.
  }
  lemma last_by_four : 99 /. 4 = 24.
  {
    simpl Nat0.Fast.divide in |- *.
    simpl in |- *.
    quod idem est.
  }
  lemma last_mod_four : 99 %. 4 = 3.
  {
    simpl Nat0.Fast.modulo in |- *.
    simpl in |- *.
    quod idem est.
  }
  match (Nat0.Fast.multiplication.annihilation days_in_century) with | _ century_zero end.
  match (Nat0.Fast.multiplication.annihilation days_in_quadrennium) with | _ quadrennium_zero end.
  match (Nat0.Fast.multiplication.annihilation days_in_common_year) with | _ common_zero end.
  match (Nat0.Fast.order.succession (n %. 400) 400 &below400) with | carry400 | interior400 end.
  - (* [y] is divisible by 400. *)
    match (Nat0.Fast.division.succession.carry n 400 &carry400) with | q400 r400 end.
    lemma r1 : n %. 400 = 399.
    {
      lemma shifted : (n %. 400) + 1 = 399 + 1.
      {
        ipso &carry400.
      }
      match (Nat0.Fast.addition.cancellativity (n %. 400) 1 399) with | _ right end.
      ipso (&right &shifted).
    }
    lemma y400 : y %. 400 = 0%nat0_fast.
    {
      leibniz <- &restored in |- *.
      ipso &r400.
    }
    lemma y100 : y %. 100 = 0%nat0_fast.
    {
      leibniz <- &hundred_y, &y400 in |- *.
      ipso &zero_mod_hundred.
    }
    lemma y4 : y %. 4 = 0%nat0_fast.
    {
      leibniz <- &four_y, &y100 in |- *.
      ipso &zero_mod_four.
    }
    lemma length : days_in_year y = 366.
    {
      simpl days_in_year, days_in_leap_year, days_in_common_year, test.leap in |- *.
      simpl years_in_quadrennium, years_in_century, years_in_quadricentennium in |- *.
      leibniz &y4, &y100, &y400 in |- *.
      simpl Ordered.equal_to, Nat0.Fast.compare in |- *.
      simpl in |- *.
      simpl Nat.Fast.add in |- *.
      simpl in |- *.
      quod idem est.
    }
    leibniz &q400, &r400, &length, &r1 in |- *.
    leibniz
      &zero_by_hundred, &zero_mod_hundred, &zero_by_four, &zero_mod_four,
      &last_by_hundred, &last_mod_hundred, &last_by_four, &last_mod_four
      in |- *.
    leibniz &century_zero, &quadrennium_zero, &common_zero in |- *.
    match (Nat0.Fast.addition.identity (days_in_quadricentennium * ((n /. 400) + 1)))
      with | _ plus_zero end.
    leibniz &plus_zero, &plus_zero, &plus_zero in |- *.
    match (Nat0.Fast.multiplication.distributivity.over.addition
            days_in_quadricentennium (n /. 400) 1)
      with | distributed _ end.
    match (Nat0.Fast.multiplication.identity days_in_quadricentennium) with | _ times_one end.
    leibniz &distributed, &times_one in |- *.
    leibniz
      (Nat0.Fast.addition.associativity
        (((days_in_quadricentennium * (n /. 400)) + (days_in_century * 3))
            + (days_in_quadrennium * 24))
        (days_in_common_year * 3) 366),
      (Nat0.Fast.addition.associativity
        ((days_in_quadricentennium * (n /. 400)) + (days_in_century * 3))
        (days_in_quadrennium * 24) ((days_in_common_year * 3) + 366)),
      (Nat0.Fast.addition.associativity
        (days_in_quadricentennium * (n /. 400)) (days_in_century * 3)
        ((days_in_quadrennium * 24) + ((days_in_common_year * 3) + 366)))
      in |- *.
    lemma constant
      : (days_in_century * 3) + ((days_in_quadrennium * 24) + ((days_in_common_year * 3) + 366))
        = days_in_quadricentennium.
    {
      simpl days_in_quadricentennium, days_in_century, days_in_quadrennium, days_in_common_year
        in |- *.
      simpl in |- *.
      simpl Nat.Fast.add in |- *.
      simpl in |- *.
      quod idem est.
    }
    leibniz &constant in |- *.
    quod idem est.
  - (* [y] is not divisible by 400. *)
    match (Nat0.Fast.division.succession.interior n 400 &interior400) with | q400 r400 end.
    lemma y400 : y %. 400 = (n %. 400) + 1.
    {
      leibniz <- &restored in |- *.
      ipso &r400.
    }
    leibniz &q400, &r400 in |- *.
    match (Nat0.Fast.order.succession ((n %. 400) %. 100) 100 &below100)
      with | carry100 | interior100 end.
    + (* [y] is divisible by 100 and not by 400. *)
      match (Nat0.Fast.division.succession.carry (n %. 400) 100 &carry100) with | q100 r100 end.
      lemma r2 : (n %. 400) %. 100 = 99.
      {
        lemma shifted : ((n %. 400) %. 100) + 1 = 99 + 1.
        {
          ipso &carry100.
        }
        match (Nat0.Fast.addition.cancellativity ((n %. 400) %. 100) 1 99) with | _ right end.
        ipso (&right &shifted).
      }
      lemma carry100n : (n %. 100) + 1 = 100.
      {
        leibniz <- &hundred in |- *.
        ipso &carry100.
      }
      match (Nat0.Fast.division.succession.carry n 100 &carry100n) with | _ r100n end.
      lemma y100 : y %. 100 = 0%nat0_fast.
      {
        leibniz <- &restored in |- *.
        ipso &r100n.
      }
      lemma y4 : y %. 4 = 0%nat0_fast.
      {
        leibniz <- &four_y, &y100 in |- *.
        ipso &zero_mod_four.
      }
      lemma length : days_in_year y = 365.
      {
        simpl days_in_year, days_in_leap_year, days_in_common_year, test.leap in |- *.
        simpl years_in_quadrennium, years_in_century, years_in_quadricentennium in |- *.
        leibniz &y4, &y100, &y400 in |- *.
        match (n %. 400) with | | p end;
          simpl Ordered.equal_to, Nat0.Fast.compare in |- *; simpl in |- *; quod idem est.
      }
      leibniz &q100, &r100, &r2, &length in |- *.
      leibniz &zero_by_four, &zero_mod_four, &last_by_four, &last_mod_four in |- *.
      leibniz &quadrennium_zero, &common_zero in |- *.
      match (Nat0.Fast.addition.identity
              ((days_in_quadricentennium * (n /. 400))
                  + (days_in_century * (((n %. 400) /. 100) + 1))))
        with | _ plus_zero end.
      leibniz &plus_zero, &plus_zero in |- *.
      match (Nat0.Fast.multiplication.distributivity.over.addition
              days_in_century ((n %. 400) /. 100) 1)
        with | distributed _ end.
      match (Nat0.Fast.multiplication.identity days_in_century) with | _ times_one end.
      leibniz &distributed, &times_one in |- *.
      leibniz
        <- (Nat0.Fast.addition.associativity
              (days_in_quadricentennium * (n /. 400))
              (days_in_century * ((n %. 400) /. 100)) days_in_century),
        (Nat0.Fast.addition.associativity
          (((days_in_quadricentennium * (n /. 400)) + (days_in_century * ((n %. 400) /. 100)))
              + (days_in_quadrennium * 24))
          (days_in_common_year * 3) 365),
        (Nat0.Fast.addition.associativity
          ((days_in_quadricentennium * (n /. 400)) + (days_in_century * ((n %. 400) /. 100)))
          (days_in_quadrennium * 24) ((days_in_common_year * 3) + 365))
        in |- *.
      lemma constant
        : (days_in_quadrennium * 24) + ((days_in_common_year * 3) + 365) = days_in_century.
      {
        simpl days_in_century, days_in_quadrennium, days_in_common_year in |- *.
        simpl in |- *.
        simpl Nat.Fast.add in |- *.
        simpl in |- *.
        quod idem est.
      }
      leibniz &constant in |- *.
      quod idem est.
    + (* [y] is not divisible by 100. *)
      match (Nat0.Fast.division.succession.interior (n %. 400) 100 &interior100)
        with | q100 r100 end.
      leibniz &q100, &r100 in |- *.
      lemma interior100n : (n %. 100) + 1 < 100.
      {
        leibniz <- &hundred in |- *.
        ipso &interior100.
      }
      match (Nat0.Fast.division.succession.interior n 100 &interior100n) with | _ r100n end.
      lemma y100 : y %. 100 = (n %. 100) + 1.
      {
        leibniz <- &restored in |- *.
        ipso &r100n.
      }
      match (Nat0.Fast.order.succession (((n %. 400) %. 100) %. 4) 4 &below4)
        with | carry4 | interior4 end.
      * (* [y] is divisible by 4 and not by 100. *)
        match (Nat0.Fast.division.succession.carry ((n %. 400) %. 100) 4 &carry4)
          with | q4 r4 end.
        lemma r3 : ((n %. 400) %. 100) %. 4 = 3.
        {
          lemma shifted : (((n %. 400) %. 100) %. 4) + 1 = 3 + 1.
          {
            ipso &carry4.
          }
          match (Nat0.Fast.addition.cancellativity (((n %. 400) %. 100) %. 4) 1 3)
            with | _ right end.
          ipso (&right &shifted).
        }
        lemma carry4n : (n %. 4) + 1 = 4.
        {
          leibniz <- &four in |- *.
          ipso &carry4.
        }
        match (Nat0.Fast.division.succession.carry n 4 &carry4n) with | _ r4n end.
        lemma y4 : y %. 4 = 0%nat0_fast.
        {
          leibniz <- &restored in |- *.
          ipso &r4n.
        }
        lemma length : days_in_year y = 366.
        {
          simpl days_in_year, days_in_leap_year, days_in_common_year, test.leap in |- *.
          simpl years_in_quadrennium, years_in_century, years_in_quadricentennium in |- *.
          leibniz &y4, &y100 in |- *.
          match (n %. 100) with | | p end;
            simpl Ordered.equal_to, Nat0.Fast.compare in |- *; simpl in |- *;
            simpl Nat.Fast.add in |- *; simpl in |- *; quod idem est.
        }
        leibniz &q4, &r4, &r3, &length in |- *.
        leibniz &common_zero in |- *.
        match (Nat0.Fast.addition.identity
                (((days_in_quadricentennium * (n /. 400))
                    + (days_in_century * ((n %. 400) /. 100)))
                    + (days_in_quadrennium * ((((n %. 400) %. 100) /. 4) + 1))))
          with | _ plus_zero end.
        leibniz &plus_zero in |- *.
        match (Nat0.Fast.multiplication.distributivity.over.addition
                days_in_quadrennium (((n %. 400) %. 100) /. 4) 1)
          with | distributed _ end.
        match (Nat0.Fast.multiplication.identity days_in_quadrennium) with | _ times_one end.
        leibniz &distributed, &times_one in |- *.
        leibniz
          <- (Nat0.Fast.addition.associativity
                ((days_in_quadricentennium * (n /. 400))
                  + (days_in_century * ((n %. 400) /. 100)))
                (days_in_quadrennium * (((n %. 400) %. 100) /. 4)) days_in_quadrennium),
          (Nat0.Fast.addition.associativity
            (((days_in_quadricentennium * (n /. 400))
                + (days_in_century * ((n %. 400) /. 100)))
                + (days_in_quadrennium * (((n %. 400) %. 100) /. 4)))
            (days_in_common_year * 3) 366)
          in |- *.
        lemma constant : (days_in_common_year * 3) + 366 = days_in_quadrennium.
        {
          simpl days_in_quadrennium, days_in_common_year in |- *.
          simpl in |- *.
          simpl Nat.Fast.add in |- *.
          simpl in |- *.
          quod idem est.
        }
        leibniz &constant in |- *.
        quod idem est.
      * (* [y] is not divisible by 4. *)
        match (Nat0.Fast.division.succession.interior ((n %. 400) %. 100) 4 &interior4)
          with | q4 r4 end.
        lemma interior4n : (n %. 4) + 1 < 4.
        {
          leibniz <- &four in |- *.
          ipso &interior4.
        }
        match (Nat0.Fast.division.succession.interior n 4 &interior4n) with | _ r4n end.
        lemma y4 : y %. 4 = (n %. 4) + 1.
        {
          leibniz <- &restored in |- *.
          ipso &r4n.
        }
        lemma length : days_in_year y = 365.
        {
          simpl days_in_year, days_in_leap_year, days_in_common_year, test.leap in |- *.
          simpl years_in_quadrennium, years_in_century, years_in_quadricentennium in |- *.
          leibniz &y4 in |- *.
          match (n %. 4) with | | p end;
            simpl Ordered.equal_to, Nat0.Fast.compare in |- *; simpl in |- *; quod idem est.
        }
        leibniz &q4, &r4, &length in |- *.
        match (Nat0.Fast.multiplication.distributivity.over.addition
                days_in_common_year (((n %. 400) %. 100) %. 4) 1)
          with | distributed _ end.
        match (Nat0.Fast.multiplication.identity days_in_common_year) with | _ times_one end.
        leibniz &distributed, &times_one in |- *.
        leibniz
          <- (Nat0.Fast.addition.associativity
                (((days_in_quadricentennium * (n /. 400))
                    + (days_in_century * ((n %. 400) /. 100)))
                  + (days_in_quadrennium * (((n %. 400) %. 100) /. 4)))
                (days_in_common_year * (((n %. 400) %. 100) %. 4)) days_in_common_year)
          in |- *.
        simpl days_in_common_year in |- *.
        quod idem est.
Qed.

(* The days through a year are at most the days before any later year: by
 * induction on how many years later, each one adding a year's length by
 * [year.succession].
 *)
(* year.monotonicity *)
Theorem monotonicity
  : forall (y : Year) (k : Nat.Fast),
      days_before_year y + days_in_year y <= days_before_year (y + k)%nat_fast.
Proof.
  intros y k.
  leibniz <- (Nat.Fast.conversion.section &k) in |- *.
  let n := Nat.Fast.convert.into.nat &k in |- *.
  let proof n := &n.
  extro &n.
  intro n.
  match &n with | One | Successor (n' by IH) end per Nat.induction.
  - lemma facto : days_before_year y + days_in_year y <= days_before_year (y + 1)%nat_fast.
    {
      leibniz (year.succession &y) in |- *.
      ipso (disjoin (refl (days_before_year &y + days_in_year &y)), _).
    }
    ipso &facto.
  - lemma shift : forall (b : Nat.Fast), (y + (++ b))%nat_fast = ((y + b) + 1)%nat_fast.
    {
      intro b.
      lemma facto : Nat.Fast.convert.into.nat (y + (++ b))%nat_fast = Nat.Fast.convert.into.nat ((y + b) + 1)%nat_fast.
      {
        leibniz
          (Nat.Fast.conversion.addition &y (++ &b)%nat_fast),
          (Nat.Fast.conversion.successor &b),
          (Nat.Fast.conversion.addition (&y + &b)%nat_fast 1),
          (Nat.Fast.conversion.addition &y &b)
          in |- *.
        leibniz
          (Nat.addition.right.successor (Nat.Fast.convert.into.nat &y) (Nat.Fast.convert.into.nat &b)),
          (Nat.addition.commutativity
            (Nat.Fast.convert.into.nat &y + Nat.Fast.convert.into.nat &b)%n (Nat.Fast.convert.into.nat 1))
          in |- *.
        simpl in |- *.
        quod idem est.
      }
      ipso (Nat.Fast.conversion.injectivity &facto).
    }
    lemma extended
      : days_before_year (y + Nat.Fast.convert.from.nat n')%nat_fast
        <= days_before_year (y + Nat.Fast.convert.from.nat n')%nat_fast
          + days_in_year (y + Nat.Fast.convert.from.nat n')%nat_fast.
    {
      leibniz
        (Nat0.Fast.addition.commutativity
          (days_before_year (&y + Nat.Fast.convert.from.nat &n')%nat_fast)
          (days_in_year (&y + Nat.Fast.convert.from.nat &n')%nat_fast))
        in |- *.
      ipso (Nat0.Fast.addition.right.order.extensivity
              (days_in_year (&y + Nat.Fast.convert.from.nat &n')%nat_fast)
              (days_before_year (&y + Nat.Fast.convert.from.nat &n')%nat_fast)).
    }
    lemma step
      : days_before_year y + days_in_year y
        <= days_before_year ((y + Nat.Fast.convert.from.nat n') + 1)%nat_fast.
    {
      leibniz (year.succession (&y + Nat.Fast.convert.from.nat &n')%nat_fast) in |- *.
      ipso (@Closure.Reflexive.transitivity _ Nat0.Fast.LessThan _
              (days_before_year &y + days_in_year &y)
              (days_before_year (&y + Nat.Fast.convert.from.nat &n')%nat_fast)
              (days_before_year (&y + Nat.Fast.convert.from.nat &n')%nat_fast
                + days_in_year (&y + Nat.Fast.convert.from.nat &n')%nat_fast)
              &IH &extended).
    }
    lemma facto
      : days_before_year y + days_in_year y
        <= days_before_year (y + (++ Nat.Fast.convert.from.nat n'))%nat_fast.
    {
      leibniz (&shift (Nat.Fast.convert.from.nat &n')) in |- *.
      ipso &step.
    }
    ipso &facto.
Qed.

(* A later year begins no earlier than the earlier one ends, by
 * [monotonicity], so two years cannot both hold one day number.
 *)
(* year.uniqueness *)
Theorem uniqueness
  : forall {y1 : Year} {y2 : Year} {n : Days},
      days_before_year y1 <= n -> n < days_before_year (y1 + 1)%nat_fast
      -> days_before_year y2 <= n -> n < days_before_year (y2 + 1)%nat_fast
      -> y1 = y2.
Proof.
  intros y1 y2 n l1 u1 l2 u2.
  lemma apart
    : forall (a : Year) (b : Year),
        n < days_before_year (a + 1)%nat_fast -> days_before_year b <= n -> ~ ((a < b)%nat_fast).
  {
    intros a b ua lb.
    simpl (~ _) in |- *.
    intro h.
    match &h with | k e end.
    let proof m := year.monotonicity &a &k.
    leibniz <- (year.succession &a), &e in &m.
    let proof f := Closure.Reflexive.right.absorption &ua &m.
    let proof g := Closure.Reflexive.right.absorption &f &lb.
    ex (Nat0.Fast.order.strict.irreflexivity &n &g) quodlibet.
  }
  match (Ordered.order.strict.trichotomy &y1 &y2) with | smaller | rest end.
  - ex (&apart &y1 &y2 &u1 &l2 &smaller) quodlibet.
  - match &rest with | same | greater end.
    + ipso &same.
    + ex (&apart &y2 &y1 &u2 &l1 &greater) quodlibet.
Qed.

End year. (* year *)

Module calendar. (* calendar *)

(* The months are tried from December down, so the month found is the last
 * that has begun by the date, and the date comes before the next one begins.
 *)
(* calendar.boundedness *)
Theorem boundedness
  : forall (y : Year) (days : Days),
      days < days_in_year y
      -> days_before_month y (month_after_days y days) <= days
        /\ days
            < days_before_month y (month_after_days y days)
              + days_in_month y (month_after_days y days).
Proof.
  intros y days h.
  lemma placed
    : forall (m : Month),
        Nat0.Fast.less_than_or_equal_to (days_before_month y m) days = true
        -> days < days_before_month y m + days_in_month y m
        -> days_before_month y m <= days /\ days < days_before_month y m + days_in_month y m.
  {
    intros m after before.
    ipso (conjoin
            (modus aequans (Ordered.order.reflection (days_before_month &y &m) &days), &after),
            &before).
  }
  lemma below : forall (x : Nat0.Fast), Nat0.Fast.less_than_or_equal_to x days = false -> days < x.
  {
    intros x f.
    match (Ordered.order.strict.trichotomy days x) with | smaller | rest end.
    - ipso &smaller.
    - lemma reached : x <= days.
      {
        match &rest with | same | greater end.
        - ipso (disjoin (symm &same), _).
        - ipso (disjoin _, &greater).
      }
      let proof t := modus aequans (Ordered.order.reflection &x &days), &reached.
      leibniz &f in &t.
      ex &t quodlibet.
  }
  lemma first : Nat0.Fast.less_than_or_equal_to (days_before_month y Month.January) days = true.
  {
    simpl days_before_month, Ordered.less_than_or_equal_to, Nat0.Fast.compare in |- *.
    match &days with | | p end; quod idem est.
  }
  lemma last : days < days_before_month y Month.December + days_in_month y Month.December.
  {
    leibniz <- (month.completion &y) in &h.
    ipso &h.
  }
  simpl month_after_days, calendar_date_after_days in |- *.
  match (Nat0.Fast.less_than_or_equal_to (days_before_month y Month.December) days) with | | end |- december.
  {
    ipso (&placed Month.December &december &last).
  }
  match (Nat0.Fast.less_than_or_equal_to (days_before_month y Month.November) days) with | | end |- november.
  {
    ipso (&placed Month.November &november (&below _ &december)).
  }
  match (Nat0.Fast.less_than_or_equal_to (days_before_month y Month.October) days) with | | end |- october.
  {
    ipso (&placed Month.October &october (&below _ &november)).
  }
  match (Nat0.Fast.less_than_or_equal_to (days_before_month y Month.September) days) with | | end |- september.
  {
    ipso (&placed Month.September &september (&below _ &october)).
  }
  match (Nat0.Fast.less_than_or_equal_to (days_before_month y Month.August) days) with | | end |- august.
  {
    ipso (&placed Month.August &august (&below _ &september)).
  }
  match (Nat0.Fast.less_than_or_equal_to (days_before_month y Month.July) days) with | | end |- july.
  {
    ipso (&placed Month.July &july (&below _ &august)).
  }
  match (Nat0.Fast.less_than_or_equal_to (days_before_month y Month.June) days) with | | end |- june.
  {
    ipso (&placed Month.June &june (&below _ &july)).
  }
  match (Nat0.Fast.less_than_or_equal_to (days_before_month y Month.May) days) with | | end |- may.
  {
    ipso (&placed Month.May &may (&below _ &june)).
  }
  match (Nat0.Fast.less_than_or_equal_to (days_before_month y Month.April) days) with | | end |- april.
  {
    ipso (&placed Month.April &april (&below _ &may)).
  }
  match (Nat0.Fast.less_than_or_equal_to (days_before_month y Month.March) days) with | | end |- march.
  {
    ipso (&placed Month.March &march (&below _ &april)).
  }
  match (Nat0.Fast.less_than_or_equal_to (days_before_month y Month.February) days) with | | end |- february.
  {
    ipso (&placed Month.February &february (&below _ &march)).
  }
  ipso (&placed Month.January &first (&below _ &february)).
Qed.

(* calendar.validity *)
Theorem validity
  : forall (y : Year) (days : Days),
      days < days_in_year y
      -> Assert (test.valid y (month_after_days y days) (day_of_month_after_days y days)).
Proof.
  intros y days h.
  match (calendar.boundedness &y &days &h) with | started before end.
  lemma facto
    : Assert
        (test.valid y (month_after_days y days)
          (Nat0.Fast.successor
              (Nat0.Fast.sub.saturating days (days_before_month y (month_after_days y days))))).
  {
    simpl test.valid in |- *.
    let m := month_after_days y days in &started, &before |- *.
    let proof m := &m.
    let c := days_before_month y m in &started, &before |- *.
    let proof c := &c.
    let k := days_in_month y m in &before |- *.
    let proof k := &k.
    let proof restored := Nat0.Fast.subtraction.saturating.specification &started.
    let s := Nat0.Fast.sub.saturating days c in &restored |- *.
    let proof s := &s.
    lemma inside : s < k.
    {
      leibniz <- &restored in &before.
      match &before with | j e end.
      simpl Nat0.Fast.LessThan in |- *.
      exists &j.
      leibniz (Nat0.Fast.addition.associativity &c &s (Nat0.Fast.Positive &j)) in &e.
      match (Nat0.Fast.addition.cancellativity &c (&s + Nat0.Fast.Positive &j) (Nat0.Fast.Positive &k))
        with | left _ end.
      ipso (&left &e).
    }
    let proof fits := Nat0.Fast.order.succession &s (Nat0.Fast.Positive &k) &inside.
    leibniz <- (Nat0.Fast.successor.specification &s) in &fits.
    let proof checked :=
      modus aequans
        (Ordered.order.reflection (Nat0.Fast.Positive (Nat0.Fast.successor &s)) (Nat0.Fast.Positive &k)),
        &fits.
    ipso (modus aequans (Assert.specification _), &checked).
  }
  ipso facto.
Qed.

Module ordinal. (* calendar.ordinal *)

(* The day of the year [d] counts from 1, so [d - 1] days of [y] come
 * before it.
 *)
(* calendar.ordinal.validity *)
Theorem validity
  : forall (y : Year) (d : Day),
      Assert (Ordered.less_than_or_equal_to Nat.Fast.compare d (days_in_year y))
      -> Assert
          (test.valid y
              (month_after_days y (Nat0.Fast.sub.saturating d 1))
              (day_of_month_after_days y (Nat0.Fast.sub.saturating d 1))).
Proof.
  intros y d a.
  let proof t := modus aequans (Assert.specification _), &a.
  let proof b := modus aequans (Ordered.order.reflection &d (days_in_year &y)), &t.
  lemma within : (d : Nat0.Fast) <= days_in_year y.
  {
    match &b with | e | s end.
    - ipso (disjoin (congru Nat0.Fast.Positive, &e), _).
    - match &s with | k e end.
      lemma facto : (d : Nat0.Fast) < days_in_year y.
      {
        simpl Nat0.Fast.LessThan in |- *.
        exists &k.
        ipso (congru Nat0.Fast.Positive, &e).
      }
      ipso (disjoin _, &facto).
  }
  lemma earlier : Nat0.Fast.sub.saturating d 1 < d.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists 1.
    ipso (year.antecedence.restoration &d).
  }
  ipso (calendar.validity &y (Nat0.Fast.sub.saturating d 1)
          (@Closure.Reflexive.right.absorption _ Nat0.Fast.LessThan _
            (Nat0.Fast.sub.saturating d 1) (Nat0.Fast.Positive &d) (Nat0.Fast.Positive (days_in_year &y))
            &earlier &within)).
Qed.

End ordinal. (* calendar.ordinal *)

(* The month search finds the month of a valid date back: no other month
 * holds the days before the date, by [month.monotonicity].
 *)
(* calendar.inversion *)
Theorem inversion
  : forall (y : Year) (m : Month) (d : Day),
      Assert (test.valid y m d)
      -> calendar_date_after_days y (days_before_month y m + Nat0.Fast.sub.saturating d 1) = (m, d).
Proof.
  intros y m d a.
  simpl test.valid in &a.
  let proof t := modus aequans (Assert.specification _), &a.
  let proof b := modus aequans (Ordered.order.reflection &d (days_in_month &y &m)), &t.
  lemma fits : (d : Nat0.Fast) <= days_in_month y m.
  {
    match &b with | e | s end.
    - ipso (disjoin (congru Nat0.Fast.Positive, &e), _).
    - match &s with | k e end.
      lemma facto : (d : Nat0.Fast) < days_in_month y m.
      {
        simpl Nat0.Fast.LessThan in |- *.
        exists &k.
        ipso (congru Nat0.Fast.Positive, &e).
      }
      ipso (disjoin _, &facto).
  }
  lemma earlier : Nat0.Fast.sub.saturating d 1 < d.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists 1.
    ipso (year.antecedence.restoration &d).
  }
  let s := Nat0.Fast.sub.saturating d 1 in &earlier |- *.
  let proof restored : s + 1 = d := year.antecedence.restoration &d.
  let c := days_before_month y m in |- *.
  lemma lower : c <= c + s.
  {
    leibniz (Nat0.Fast.addition.commutativity &c &s) in |- *.
    ipso (Nat0.Fast.addition.right.order.extensivity &s &c).
  }
  lemma upper : c + s < c + days_in_month y m.
  {
    ipso (Nat0.Fast.addition.order.strict.monotonicity &c &s &c (days_in_month &y &m)
            (disjoin (refl &c), _)
            (@Closure.Reflexive.right.absorption _ Nat0.Fast.LessThan _
              &s (Nat0.Fast.Positive &d) (Nat0.Fast.Positive (days_in_month &y &m)) &earlier &fits)).
  }
  lemma inside : c + s < days_in_year y.
  {
    ipso (@Closure.Reflexive.right.absorption _ Nat0.Fast.LessThan _
            (&c + &s) (&c + days_in_month &y &m) (Nat0.Fast.Positive (days_in_year &y))
            &upper (month.boundedness &y &m)).
  }
  match (calendar.boundedness &y (&c + &s) &inside) with | started before end.
  lemma same : month_after_days y (c + s) = m.
  {
    match (Month.compare &m (month_after_days &y (&c + &s))) with | | | end |- order.
    - let proof through := month.monotonicity &y &m (month_after_days &y (&c + &s)) &order.
      let proof reached :=
        @Closure.Reflexive.transitivity _ Nat0.Fast.LessThan _
          (days_before_month &y &m + days_in_month &y &m)
          (days_before_month &y (month_after_days &y (&c + &s)))
          (&c + &s)
          &through &started.
      let proof loop := Closure.Reflexive.left.absorption &reached &upper.
      ex (Nat0.Fast.order.strict.irreflexivity (&c + days_in_month &y &m) &loop) quodlibet.
    - match (Month.comparison.specification &m (month_after_days &y (&c + &s)))
        with | _ equality end.
      ipso (modus aequans &equality, &order).
    - lemma reversed : Month.compare (month_after_days y (c + s)) m = Comparison.Less.
      {
        leibniz (Month.comparison.antisymmetry (month_after_days &y (&c + &s)) &m), &order
          in |- *.
        simpl in |- *.
        quod idem est.
      }
      let proof through := month.monotonicity &y (month_after_days &y (&c + &s)) &m &reversed.
      let proof reached :=
        @Closure.Reflexive.transitivity _ Nat0.Fast.LessThan _
          (days_before_month &y (month_after_days &y (&c + &s))
            + days_in_month &y (month_after_days &y (&c + &s)))
          &c (&c + &s)
          &through &lower.
      let proof loop := Closure.Reflexive.left.absorption &reached &before.
      ex (Nat0.Fast.order.strict.irreflexivity
            (days_before_month &y (month_after_days &y (&c + &s))
              + days_in_month &y (month_after_days &y (&c + &s)))
            &loop)
        quodlibet.
  }
  lemma day : Nat0.Fast.successor (Nat0.Fast.sub.saturating (c + s) c) = d.
  {
    leibniz (Nat0.Fast.addition.commutativity &c &s) in |- *.
    leibniz (Nat0.Fast.subtraction.saturating.inversion.addition &s &c) in |- *.
    lemma lifted : Nat0.Fast.Positive (Nat0.Fast.successor s) = Nat0.Fast.Positive d.
    {
      leibniz (Nat0.Fast.successor.specification &s) in |- *.
      ipso &restored.
    }
    let proof f :
      Nat0.Fast.successor s = d
      := congru (fun (z : Nat0.Fast) . match z with | Nat0.Fast.Zero => Nat.Fast.Unity | Nat0.Fast.Positive p => p end),
          &lifted.
    ipso &f.
  }
  lemma pair
    : calendar_date_after_days y (c + s)
      = (month_after_days y (c + s),
        Nat0.Fast.successor
          (Nat0.Fast.sub.saturating (c + s) (days_before_month y (month_after_days y (c + s))))).
  {
    ipso (refl (calendar_date_after_days &y (&c + &s))).
  }
  leibniz &pair, &same in |- *.
  let &c in |- *.
  leibniz &day in |- *.
  quod idem est.
Qed.

(* The days before the month the search finds, and the days of that month
 * before the date, are the days the search started from.
 *)
(* calendar.reconstruction *)
Theorem reconstruction
  : forall (y : Year) (days : Days),
      days < days_in_year y
      -> days_before_month y (month_after_days y days)
          + Nat0.Fast.sub.saturating (day_of_month_after_days y days) 1
        = days.
Proof.
  intros y days h.
  match (calendar.boundedness &y &days &h) with | started _ end.
  lemma facto
    : days_before_month y (month_after_days y days)
        + Nat0.Fast.sub.saturating
            (Nat0.Fast.successor
              (Nat0.Fast.sub.saturating days (days_before_month y (month_after_days y days))))
            1
      = days.
  {
    let proof restored := Nat0.Fast.subtraction.saturating.specification &started.
    let s := Nat0.Fast.sub.saturating days (days_before_month y (month_after_days y days))
      in &restored |- *.
    let proof s := &s.
    leibniz
      (Nat0.Fast.successor.specification &s),
      (Nat0.Fast.subtraction.saturating.inversion.addition &s 1)
      in |- *.
    ipso &restored.
  }
  ipso facto.
Qed.

End calendar. (* calendar *)

Module division. (* division *)

Module clamped. (* division.clamped *)

Module remainder. (* division.clamped.remainder *)

(* The remainder is below [d], except when [r] is [4 * d], the one case the
 * clamp changes.
 *)
(* division.clamped.remainder.boundedness *)
Lemma boundedness
  : forall (r : Nat0.Fast) (d : Nat.Fast),
      r < (4 * d) + 1
      -> pi_2 (div_clamped_at_3 r d) < d
        \/ (r = 4 * d /\ pi_2 (div_clamped_at_3 r d) = d /\ pi_1 (div_clamped_at_3 r d) = 3).
Proof.
  intros r d h.
  lemma discreteness : forall (x : Nat0.Fast) (y : Nat0.Fast), x < y + 1 -> x <= y.
  {
    intros x y g.
    match (Ordered.order.strict.trichotomy x y) with | smaller | rest end.
    - ipso (disjoin _, &smaller).
    - match &rest with | same | greater end.
      + ipso (disjoin &same, _).
      + let proof after := Nat0.Fast.order.succession &y &x &greater.
        let proof loop := Closure.Reflexive.left.absorption &after &g.
        ex (Nat0.Fast.order.strict.irreflexivity (&y + 1) &loop) quodlibet.
  }
  simpl div_clamped_at_3 in |- *.
  simpl Product.first, Product.second, Ordered.min in |- *.
  match (Nat0.Fast.division.specification r d) with | reconstruction bounded end.
  lemma swapped : r = (r %. d) + ((r /. d) * d).
  {
    leibniz (Nat0.Fast.addition.commutativity (r %. d) ((r /. d) * d)), &reconstruction in |- *.
    quod idem est.
  }
  lemma remainder : Nat0.Fast.sub.saturating r ((r /. d) * d) < d.
  {
    let proof inverted :=
      Nat0.Fast.subtraction.saturating.inversion.addition (r %. d) ((r /. d) * d).
    leibniz <- &swapped in &inverted.
    leibniz &inverted in |- *.
    ipso &bounded.
  }
  match (Nat0.Fast.compare (r /. d) 3) with | | | end |- c.
  - ipso (disjoin &remainder, _).
  - ipso (disjoin &remainder, _).
  - lemma reversed : Nat0.Fast.compare 3 (r /. d) = Comparison.Less.
    {
      leibniz (Nat0.Fast.comparison.antisymmetry 3 (r /. d)), &c in |- *.
      simpl in |- *.
      quod idem est.
    }
    match (Nat0.Fast.comparison.specification 3 (r /. d)) with | strict _ end.
    let proof three := modus aequans &strict, &reversed.
    let proof four := Nat0.Fast.order.succession 3 (r /. d) &three.
    lemma positive : 0%nat0_fast < d.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists &d.
      simpl in |- *.
      quod idem est.
    }
    lemma scaled : 4 * d <= (r /. d) * d.
    {
      match &four with | same | smaller end.
      - leibniz <- &same in |- *.
        ipso (disjoin (refl (4 * d)), _).
      - let proof f :=
          Nat0.Fast.multiplication.left.order.strict.monotonicity d 4 (r /. d) &positive &smaller.
        leibniz
          (Nat0.Fast.multiplication.commutativity d 4),
          (Nat0.Fast.multiplication.commutativity d (r /. d))
          in &f.
        ipso (disjoin _, &f).
    }
    lemma widened : (r /. d) * d <= r.
    {
      let proof f := Nat0.Fast.addition.right.order.extensivity (r %. d) ((r /. d) * d).
      leibniz <- &swapped in &f.
      ipso &f.
    }
    lemma equal : r = 4 * d.
    {
      ipso (@Closure.Reflexive.antisymmetry _ Nat0.Fast.LessThan _ r (4 * d)
              (&discreteness r (4 * d) &h)
              (@Closure.Reflexive.transitivity _ Nat0.Fast.LessThan _
                (4 * d) ((r /. d) * d) r &scaled &widened)).
    }
    lemma split : 4 * d = d + (3 * d).
    {
      match (Nat0.Fast.multiplication.distributivity.over.addition d 1 3) with | _ right end.
      match (Nat0.Fast.multiplication.identity d) with | left _ end.
      leibniz &left in &right.
      ipso &right.
    }
    lemma facto : r = 4 * d /\ Nat0.Fast.sub.saturating r (3 * d) = d /\ (3 : Nat0.Fast) = 3.
    {
      divide et impera.
      - ipso &equal.
      - divide et impera.
        + leibniz &equal, &split in |- *.
          ipso (Nat0.Fast.subtraction.saturating.inversion.addition d (3 * d)).
        + quod idem est.
    }
    ipso (disjoin _, &facto).
Qed.

End remainder. (* division.clamped.remainder *)

Module dividend. (* division.clamped.dividend *)

(* division.clamped.dividend.reconstruction *)
Lemma reconstruction
  : forall (r : Nat0.Fast) (d : Nat.Fast),
      (pi_1 (div_clamped_at_3 r d) * d) + pi_2 (div_clamped_at_3 r d) = r.
Proof.
  intros r d.
  simpl div_clamped_at_3 in |- *.
  simpl Product.first, Product.second in |- *.
  let q := Nat0.Fast.min (r /. d) 3 in |- *.
  lemma below : q <= r /. d.
  {
    ipso (@Ordered.minimum.left.projection _ Nat0.Fast.compare Nat0.Fast.LessThan _ (r /. d) 3).
  }
  let proof q := &q.
  lemma positive : 0%nat0_fast < d.
  {
    simpl Nat0.Fast.LessThan in |- *.
    exists &d.
    simpl in |- *.
    quod idem est.
  }
  lemma scaled : q * d <= (r /. d) * d.
  {
    match &below with | same | smaller end.
    - leibniz &same in |- *.
      ipso (disjoin (refl ((r /. d) * d)), _).
    - let proof f :=
        Nat0.Fast.multiplication.left.order.strict.monotonicity d &q (r /. d) &positive &smaller.
      leibniz
        (Nat0.Fast.multiplication.commutativity d &q),
        (Nat0.Fast.multiplication.commutativity d (r /. d))
        in &f.
      ipso (disjoin _, &f).
  }
  match (Nat0.Fast.division.specification r d) with | reconstruction _ end.
  lemma widened : (r /. d) * d <= r.
  {
    let proof f := Nat0.Fast.addition.right.order.extensivity (r %. d) ((r /. d) * d).
    leibniz (Nat0.Fast.addition.commutativity (r %. d) ((r /. d) * d)), &reconstruction in &f.
    ipso &f.
  }
  ipso (Nat0.Fast.subtraction.saturating.specification
          (@Closure.Reflexive.transitivity _ Nat0.Fast.LessThan _
            (&q * d) ((r /. d) * d) r &scaled &widened)).
Qed.

End dividend. (* division.clamped.dividend *)

Module quotient. (* division.clamped.quotient *)

(* division.clamped.quotient.boundedness *)
Lemma boundedness : forall (r : Nat0.Fast) (d : Nat.Fast), pi_1 (div_clamped_at_3 r d) <= 3.
Proof.
  intros r d.
  simpl div_clamped_at_3 in |- *.
  simpl Product.first in |- *.
  ipso (@Ordered.minimum.right.projection _ Nat0.Fast.compare Nat0.Fast.LessThan _ (r /. d) 3).
Qed.

End quotient. (* division.clamped.quotient *)

End clamped. (* division.clamped *)

(* Only the last day of a quadrennium reaches day 365 of its year, and that
 * year is leap: it ends a quadrennium, and when it also ends a century, the
 * century is the last of a quadricentennium.
 *)
(* division.boundedness *)
Theorem boundedness
  : forall (n : Days),
      pi_2 (div_year n) < days_in_year (Nat0.Fast.successor (pi_1 (div_year n))).
Proof.
  intro n.
  lemma absorption : forall (k : Nat.Fast) (a : Nat0.Fast) (b : Nat0.Fast), ((k * a) + b) %. k = b %. k.
  {
    intros k a b.
    lemma whole : (Nat0.Fast.Positive k) %. k = 0%nat0_fast.
    {
      lemma once : (1 * k) + 0%nat0_fast = Nat0.Fast.Positive k /\ 0%nat0_fast < k.
      {
        divide et impera.
        - match (Nat0.Fast.multiplication.identity k) with | left _ end.
          leibniz &left in |- *.
          match (Nat0.Fast.addition.identity k) with | _ right end.
          ipso &right.
        - simpl Nat0.Fast.LessThan in |- *.
          exists &k.
          simpl in |- *.
          quod idem est.
      }
      match (Nat0.Fast.division.uniqueness (Nat0.Fast.Positive k) k 1 0%nat0_fast &once) with | _ r end.
      ipso &r.
    }
    lemma empty : 0%nat0_fast %. k = 0%nat0_fast.
    {
      simpl Nat0.Fast.modulo in |- *.
      simpl in |- *.
      quod idem est.
    }
    leibniz
      <- (Nat0.Fast.modulo.sum.left.absorption (k * a) b k),
      <- (Nat0.Fast.modulo.product.left.absorption k a k),
      &whole
      in |- *.
    match (Nat0.Fast.multiplication.annihilation a) with | left _ end.
    leibniz &left, &empty in |- *.
    match (Nat0.Fast.addition.identity b) with | plus_zero _ end.
    leibniz &plus_zero in |- *.
    quod idem est.
  }
  lemma facto
    : pi_2 (div_clamped_at_3 (pi_2 (div_clamped_at_3 (n %. 146097) 36524) %. 1461) 365)
      < days_in_year
          (Nat0.Fast.successor
            ((400 * (n /. 146097))
                + (100 * pi_1 (div_clamped_at_3 (n %. 146097) 36524))
                + (4 * (pi_2 (div_clamped_at_3 (n %. 146097) 36524) /. 1461))
                + pi_1
                    (div_clamped_at_3 (pi_2 (div_clamped_at_3 (n %. 146097) 36524) %. 1461) 365))).
  {
    match (Nat0.Fast.division.specification n 146097) with | _ bounded400 end.
    let proof clamped100 :=
      division.clamped.remainder.boundedness (n %. 146097) 36524 &bounded400.
    let q400 := n /. 146097 in |- *.
    let proof q400 := &q400.
    let r400 := n %. 146097 in &clamped100 |- *.
    let proof r400 := &r400.
    let C := div_clamped_at_3 r400 36524 in &clamped100 |- *.
    let proof C := &C.
    let r100 := pi_2 C in &clamped100 |- *.
    let proof r100 := &r100.
    let c := pi_1 C in &clamped100 |- *.
    let proof c := &c.
    match (Nat0.Fast.division.specification r100 1461) with | e4 bounded4 end.
    let proof clamped4 := division.clamped.remainder.boundedness (r100 %. 1461) 365 &bounded4.
    let Y := div_clamped_at_3 (r100 %. 1461) 365 in &clamped4 |- *.
    let proof Y := &Y.
    let r1 := pi_2 Y in &clamped4 |- *.
    let proof r1 := &r1.
    let c1 := pi_1 Y in &clamped4 |- *.
    let proof c1 := &c1.
    let q4 := r100 /. 1461 in &e4 |- *.
    let proof q4 := &q4.
    let r4 := r100 %. 1461 in &e4, &clamped4.
    let proof r4 := &r4.
    rm &Y &C &bounded400 &bounded4.
    lemma common_below_leap : (365 : Nat0.Fast) < 366.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists 1.
      simpl in |- *.
      simpl Nat.Fast.add in |- *.
      simpl in |- *.
      quod idem est.
    }
    match &clamped4 with | short | full end.
    - let y := Nat0.Fast.successor ((((400 * q400) + (100 * c)) + (4 * q4)) + c1) in |- *.
      let proof y := &y.
      match (year.length.dichotomy &y) with | common | leap end.
      + leibniz &common in |- *.
        ipso &short.
      + leibniz &leap in |- *.
        ipso (Nat0.Fast.order.strict.transitivity &short &common_below_leap).
    - match &full with | four_years rest end.
      match &rest with | last_day third end.
      leibniz &last_day, &third in |- *.
      lemma leap : test.leap (Nat0.Fast.successor ((((400 * q400) + (100 * c)) + (4 * q4)) + 3)) = true.
      {
        simpl test.leap in |- *.
        simpl years_in_quadrennium, years_in_century, years_in_quadricentennium in |- *.
        leibniz (Nat0.Fast.successor.specification ((((400 * q400) + (100 * c)) + (4 * q4)) + 3))
          in |- *.
        lemma shape
          : ((((400 * q400) + (100 * c)) + (4 * q4)) + 3) + 1
            = (400 * q400) + ((100 * c) + ((4 * q4) + (3 + 1))).
        {
          leibniz
            (Nat0.Fast.addition.associativity (((400 * &q400) + (100 * &c)) + (4 * &q4)) 3 1),
            (Nat0.Fast.addition.associativity ((400 * &q400) + (100 * &c)) (4 * &q4) (3 + 1)),
            (Nat0.Fast.addition.associativity (400 * &q400) (100 * &c) ((4 * &q4) + (3 + 1)))
            in |- *.
          quod idem est.
        }
        leibniz &shape in |- *.
        let X := (100 * c) + ((4 * q4) + (3 + 1)) in |- *.
        let N := (400 * q400) + X in |- *.
        lemma y400 : N %. 400 = X %. 400.
        {
          ipso (&absorption 400 &q400 &X).
        }
        let proof y100 : (N %. 400) %. 100 = N %. 100 := Nat0.Fast.modulo.nesting &N 100 4.
        leibniz &y400 in &y100.
        let proof outer100 : (X %. 400) %. 100 = X %. 100 := Nat0.Fast.modulo.nesting &X 100 4.
        leibniz &outer100 in &y100.
        let proof y4 : (N %. 100) %. 4 = N %. 4 := Nat0.Fast.modulo.nesting &N 4 25.
        leibniz <- &y100 in &y4.
        let proof outer4 : (X %. 100) %. 4 = X %. 4 := Nat0.Fast.modulo.nesting &X 4 25.
        leibniz &outer4 in &y4.
        let V := (4 * q4) + (3 + 1) in &X.
        lemma x100 : X %. 100 = V %. 100.
        {
          ipso (&absorption 100 &c &V).
        }
        lemma v4 : V %. 4 = 0%nat0_fast.
        {
          simpl &V in |- *.
          leibniz (&absorption 4 &q4 (3 + 1)) in |- *.
          simpl Nat0.Fast.modulo in |- *.
          simpl in |- *.
          quod idem est.
        }
        lemma n4 : N %. 4 = 0%nat0_fast.
        {
          leibniz <- &y4, <- &outer4, &x100 in |- *.
          let proof nested : (V %. 100) %. 4 = V %. 4 := Nat0.Fast.modulo.nesting &V 4 25.
          leibniz &nested, &v4 in |- *.
          quod idem est.
        }
        lemma n100 : N %. 100 = V %. 100.
        {
          leibniz <- &y100, &x100 in |- *.
          quod idem est.
        }
        leibniz &n4, &n100 in |- *.
        leibniz &four_years in &e4.
        match &clamped100 with | inside | boundary end.
        - (* The quadrennium ends inside its century, so the year is not a
           * century year.
           *)
          leibniz <- &e4 in &inside.
          lemma q4_below : q4 < 24.
          {
            match (Ordered.order.strict.trichotomy q4 24) with | smaller | rest end.
            - ipso &smaller.
            - match &rest with | same | greater end.
              + leibniz &same in &inside.
                ex (Nat0.Fast.order.strict.irreflexivity 36524 &inside) quodlibet.
              + lemma positive : 0%nat0_fast < 1461.
                {
                  simpl Nat0.Fast.LessThan in |- *.
                  exists 1461.
                  simpl in |- *.
                  quod idem est.
                }
                let proof g :=
                  Nat0.Fast.multiplication.left.order.strict.monotonicity 1461 24 &q4 &positive &greater.
                let proof h :=
                  Nat0.Fast.addition.order.strict.monotonicity
                    (4 * 365) (1461 * 24) (4 * 365) (1461 * &q4)
                    (disjoin (refl (4 * 365)), _) &g.
                leibniz
                  (Nat0.Fast.addition.commutativity (4 * 365) (1461 * &q4)),
                  (Nat0.Fast.multiplication.commutativity 1461 &q4)
                  in &h.
                let proof loop := Nat0.Fast.order.strict.transitivity &h &inside.
                ex (Nat0.Fast.order.strict.irreflexivity 36524 &loop) quodlibet.
          }
          lemma v_below : V < 100.
          {
            lemma positive : 0%nat0_fast < 4.
            {
              simpl Nat0.Fast.LessThan in |- *.
              exists 4.
              simpl in |- *.
              quod idem est.
            }
            let proof g :=
              Nat0.Fast.multiplication.left.order.strict.monotonicity 4 &q4 24 &positive &q4_below.
            let proof h :=
              Nat0.Fast.addition.order.strict.monotonicity
                (3 + 1) (4 * &q4) (3 + 1) (4 * 24) (disjoin (refl (3 + 1)), _) &g.
            leibniz
              (Nat0.Fast.addition.commutativity (3 + 1) (4 * &q4)),
              (Nat0.Fast.addition.commutativity (3 + 1) (4 * 24))
              in &h.
            ipso &h.
          }
          leibniz (Nat0.Fast.modulo.identity &V 100 &v_below) in |- *.
          simpl &V in |- *.
          let proof N := &N.
          let proof X := &X.
          let proof V := &V.
          match &q4 with | | p end;
            simpl Ordered.equal_to, Nat0.Fast.compare in |- *; simpl in |- *; quod idem est.
        - (* The day is the last of a quadricentennium, so the year is
           * divisible by 400.
           *)
          match &boundary with | _ rest end.
          match &rest with | full_century third_century end.
          lemma q4_value : q4 = 24.
          {
            leibniz &full_century in &e4.
            lemma within : (4 * 365) < 1461.
            {
              simpl Nat0.Fast.LessThan in |- *.
              exists 1.
              simpl in |- *.
              simpl Nat.Fast.add in |- *.
              simpl in |- *.
              quod idem est.
            }
            match (Nat0.Fast.division.uniqueness 36524 1461 &q4 (4 * 365) (conjoin &e4, &within))
              with | quotient _ end.
            leibniz <- &quotient in |- *.
            simpl Nat0.Fast.divide in |- *.
            simpl in |- *.
            quod idem est.
          }
          leibniz &y400 in |- *.
          simpl &X, &V in |- *.
          leibniz &third_century, &q4_value in |- *.
          simpl Ordered.equal_to, Nat0.Fast.compare, Nat0.Fast.modulo in |- *.
          simpl in |- *.
          quod idem est.
      }
      simpl days_in_year in |- *.
      leibniz &leap in |- *.
      ipso &common_below_leap.
  }
  ipso facto.
Qed.

(* The year that [div_year] finds, taken apart by [days_before_year], gives
 * back the quotients it was built from, since each one is below its limit.
 *)
(* division.reconstruction *)
Theorem reconstruction
  : forall (n : Days),
      days_before_year (Nat0.Fast.successor (pi_1 (div_year n))) + pi_2 (div_year n) = n.
Proof.
  intro n.
  lemma scaled : forall (k : Nat.Fast) (a : Nat0.Fast) (b : Nat0.Fast), a <= b -> a * k <= b * k.
  {
    intros k a b h.
    lemma positive : 0%nat0_fast < k.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists &k.
      simpl in |- *.
      quod idem est.
    }
    match &h with | same | smaller end.
    - leibniz &same in |- *.
      ipso (disjoin (refl (&b * k)), _).
    - let proof f := Nat0.Fast.multiplication.left.order.strict.monotonicity k &a &b &positive &smaller.
      leibniz
        (Nat0.Fast.multiplication.commutativity k &a),
        (Nat0.Fast.multiplication.commutativity k &b)
        in &f.
      ipso (disjoin _, &f).
  }
  lemma next : forall (a : Nat0.Fast) (b : Nat0.Fast), a <= b -> a < b + 1.
  {
    intros a b h.
    lemma step : b < b + 1.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists 1.
      quod idem est.
    }
    ipso (@Closure.Reflexive.left.absorption _ Nat0.Fast.LessThan _
            &a &b (&b + 1) &h &step).
  }
  lemma facto
    : let C := div_clamped_at_3 (n %. days_in_quadricentennium) days_in_century in
      let Y := div_clamped_at_3 (pi_2 C %. days_in_quadrennium) days_in_common_year in
      days_before_year
        (Nat0.Fast.successor
          ((years_in_quadricentennium * (n /. days_in_quadricentennium))
              + (years_in_century * pi_1 C)
              + (years_in_quadrennium * (pi_2 C /. days_in_quadrennium))
              + pi_1 Y))
        + pi_2 Y
      = n.
  {
    intros C Y.
    match (Nat0.Fast.division.specification n days_in_quadricentennium) with | e400 bounded400 end.
    let proof rc := division.clamped.dividend.reconstruction (n %. days_in_quadricentennium)
                      days_in_century.
    let proof qc := division.clamped.quotient.boundedness (n %. days_in_quadricentennium)
                      days_in_century.
    let proof bc := division.clamped.remainder.boundedness (n %. days_in_quadricentennium)
                      days_in_century &bounded400.
    let &C in &rc, &qc, &bc.
    let q400 := n /. days_in_quadricentennium in &e400 |- *.
    let proof q400 := &q400.
    let r400 := n %. days_in_quadricentennium in &e400, &rc, &bc.
    let proof r400 := &r400.
    let c := pi_1 C in &rc, &qc, &bc |- *.
    let proof c := &c.
    let r100 := pi_2 C in &rc, &bc, &Y |- *.
    let proof r100 := &r100.
    match (Nat0.Fast.division.specification r100 days_in_quadrennium) with | e4 bounded4 end.
    let proof ry := division.clamped.dividend.reconstruction (r100 %. days_in_quadrennium)
                      days_in_common_year.
    let proof qy := division.clamped.quotient.boundedness (r100 %. days_in_quadrennium)
                      days_in_common_year.
    let &Y in &ry, &qy.
    let q4 := r100 /. days_in_quadrennium in &e4 |- *.
    let proof q4 := &q4.
    let r4 := r100 %. days_in_quadrennium in &e4, &ry.
    let proof r4 := &r4.
    let c1 := pi_1 Y in &ry, &qy |- *.
    let proof c1 := &c1.
    let r1 := pi_2 Y in &ry |- *.
    let proof r1 := &r1.
    rm &C &Y &bounded400 &bounded4.
    lemma century_bounded : r100 <= days_in_century.
    {
      match &bc with | below | rest end.
      - ipso (disjoin _, &below).
      - match &rest with | _ more end.
        match &more with | full _ end.
        ipso (disjoin &full, _).
    }
    lemma quadrennia_bounded : q4 <= 24.
    {
      lemma part : q4 * days_in_quadrennium <= r100.
      {
        let proof f := Nat0.Fast.addition.right.order.extensivity &r4 (&q4 * days_in_quadrennium).
        leibniz (Nat0.Fast.addition.commutativity &r4 (&q4 * days_in_quadrennium)), &e4 in &f.
        ipso &f.
      }
      match (Ordered.order.strict.trichotomy q4 24) with | smaller | rest end.
      - ipso (disjoin _, &smaller).
      - match &rest with | same | greater end.
        + ipso (disjoin &same, _).
        + let proof g := Nat0.Fast.order.succession 24 &q4 &greater.
          let proof h := &scaled days_in_quadrennium (24 + 1) &q4 &g.
          let proof chain :=
            @Closure.Reflexive.transitivity _ Nat0.Fast.LessThan _
              ((24 + 1) * days_in_quadrennium) (&q4 * days_in_quadrennium)
              (Nat0.Fast.Positive days_in_century)
              &h
              (@Closure.Reflexive.transitivity _ Nat0.Fast.LessThan _
                (&q4 * days_in_quadrennium) &r100 (Nat0.Fast.Positive days_in_century)
                &part &century_bounded).
          let proof t :=
            modus aequans
              (Ordered.order.reflection
                ((24 + 1) * days_in_quadrennium) (Nat0.Fast.Positive days_in_century)),
              &chain.
          simpl days_in_century, days_in_quadrennium, days_in_leap_year, days_in_common_year
            in &t.
          simpl in &t.
          simpl Nat.Fast.add in &t.
          simpl in &t.
          simpl Ordered.less_than_or_equal_to, Nat0.Fast.compare in &t.
          simpl in &t.
          ex &t quodlibet.
    }
    lemma antecedence : forall (x : Nat0.Fast), years_before (Nat0.Fast.successor x) = x.
    {
      intro x.
      simpl years_before in |- *.
      leibniz (Nat0.Fast.successor.specification &x) in |- *.
      ipso (Nat0.Fast.subtraction.saturating.inversion.addition &x 1).
    }
    lemma years_below : (q4 * years_in_quadrennium) + c1 < years_in_century.
    {
      ipso (Nat0.Fast.addition.order.strict.monotonicity
              (&q4 * years_in_quadrennium) &c1 (24 * years_in_quadrennium) 4
              (&scaled years_in_quadrennium &q4 24 &quadrennia_bounded)
              (&next &c1 3 &qy)).
    }
    lemma centuries_below
      : (c * years_in_century) + ((q4 * years_in_quadrennium) + c1) < years_in_quadricentennium.
    {
      ipso (Nat0.Fast.addition.order.strict.monotonicity
              (&c * years_in_century) ((&q4 * years_in_quadrennium) + &c1)
              (3 * years_in_century) years_in_century
              (&scaled years_in_century &c 3 &qc)
              &years_below).
    }
    lemma shape
      : (years_in_quadricentennium * q400) + (years_in_century * c)
          + (years_in_quadrennium * q4) + c1
        = (q400 * years_in_quadricentennium)
          + ((c * years_in_century) + ((q4 * years_in_quadrennium) + c1)).
    {
      leibniz
        (Nat0.Fast.addition.associativity
          ((years_in_quadricentennium * &q400) + (years_in_century * &c))
          (years_in_quadrennium * &q4) &c1),
        (Nat0.Fast.addition.associativity
          (years_in_quadricentennium * &q400) (years_in_century * &c)
          ((years_in_quadrennium * &q4) + &c1)),
        (Nat0.Fast.multiplication.commutativity years_in_quadricentennium &q400),
        (Nat0.Fast.multiplication.commutativity years_in_century &c),
        (Nat0.Fast.multiplication.commutativity years_in_quadrennium &q4)
        in |- *.
      quod idem est.
    }
    leibniz &shape in |- *.
    simpl days_before_year in |- *.
    leibniz
      (&antecedence
        ((&q400 * years_in_quadricentennium)
            + ((&c * years_in_century) + ((&q4 * years_in_quadrennium) + &c1))))
      in |- *.
    match (Nat0.Fast.division.uniqueness
            ((&q400 * years_in_quadricentennium)
                + ((&c * years_in_century) + ((&q4 * years_in_quadrennium) + &c1)))
            years_in_quadricentennium &q400
            ((&c * years_in_century) + ((&q4 * years_in_quadrennium) + &c1))
            (conjoin
                (refl
                  ((&q400 * years_in_quadricentennium)
                      + ((&c * years_in_century) + ((&q4 * years_in_quadrennium) + &c1)))),
                &centuries_below))
      with | quadricentennia rest400 end.
    leibniz &quadricentennia, &rest400 in |- *.
    match (Nat0.Fast.division.uniqueness
            ((&c * years_in_century) + ((&q4 * years_in_quadrennium) + &c1))
            years_in_century &c ((&q4 * years_in_quadrennium) + &c1)
            (conjoin
                (refl ((&c * years_in_century) + ((&q4 * years_in_quadrennium) + &c1))),
                &years_below))
      with | centuries rest100 end.
    leibniz &centuries, &rest100 in |- *.
    match (Nat0.Fast.division.uniqueness
            ((&q4 * years_in_quadrennium) + &c1) years_in_quadrennium &q4 &c1
            (conjoin (refl ((&q4 * years_in_quadrennium) + &c1)), (&next &c1 3 &qy)))
      with | quadrennia rest4 end.
    leibniz &quadrennia, &rest4 in |- *.
    leibniz <- &e400, <- &rc, <- &e4, <- &ry in |- *.
    leibniz
      (Nat0.Fast.addition.associativity
        (((days_in_quadricentennium * &q400) + (days_in_century * &c))
            + (days_in_quadrennium * &q4))
        (days_in_common_year * &c1) &r1),
      (Nat0.Fast.addition.associativity
        ((days_in_quadricentennium * &q400) + (days_in_century * &c))
        (days_in_quadrennium * &q4) ((days_in_common_year * &c1) + &r1)),
      (Nat0.Fast.addition.associativity
        (days_in_quadricentennium * &q400) (days_in_century * &c)
        ((days_in_quadrennium * &q4) + ((days_in_common_year * &c1) + &r1))),
      (Nat0.Fast.multiplication.commutativity days_in_quadricentennium &q400),
      (Nat0.Fast.multiplication.commutativity days_in_century &c),
      (Nat0.Fast.multiplication.commutativity days_in_quadrennium &q4),
      (Nat0.Fast.multiplication.commutativity days_in_common_year &c1)
      in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

End division. (* division *)

(* 1970-01-01, the day the Unix day counts from. *)
(* unix_epoch *)
(* [Date] *)
Definition unix_epoch : Date :=
  Date.introduction 1970 Month.January 1 (month.validity.minimum 1970 Month.January).

Module convert. (* convert *)

Module from. (* convert.from *)

(* The date of day number [n]. It stands below [calendar.validity] and
 * [division.boundedness] because its constructor takes their proofs.
 *)
(* convert.from.day_number *)
(* [Days -> Date] *)
Definition day_number := fun (n : Days) .
  let y := Nat0.Fast.successor (pi_1 (div_year n)) in
  let days := pi_2 (div_year n) in
  Date.introduction y
    (month_after_days y days)
    (day_of_month_after_days y days)
    (calendar.validity y days
    (division.boundedness n)).

(* The date that is day [d] of year [y], [None] when the year has fewer than
 * [d] days. It stands below [calendar.ordinal.validity] because its
 * constructor takes that proof.
 *)
(* convert.from.day_of_year *)
(* [Year -> Day -> Option Date] *)
Definition day_of_year := fun (y : Year) (d : Day) .
  Assert.guard (Ordered.less_than_or_equal_to Nat.Fast.compare d (days_in_year y))
    (fun (a : Assert (Ordered.less_than_or_equal_to Nat.Fast.compare d (days_in_year y))) .
      let days := Nat0.Fast.sub.saturating d 1 in
      Date.introduction y (month_after_days y days) (day_of_month_after_days y days)
        (calendar.ordinal.validity y d a)).

(* The date of Unix day [u], [None] before 0001-01-01. *)
(* convert.from.unix_day *)
(* [Bin.Signed -> Option Date] *)
Definition unix_day := fun (u : Bin.Signed) .
  Option.map convert.from.day_number (Bin.Signed.convert.into.nat0.fast (u + Date.day_number unix_epoch)%b_signed).

End from. (* convert.from *)

End convert. (* convert *)

(* The date [k] days after [x]. *)
(* add_days *)
(* [Date -> Days -> Date] *)
Definition add_days := fun (x : Date) (k : Days) . convert.from.day_number (day_number x + k).

(* The date [k] days before [x], [None] when it would fall before 0001-01-01. *)
(* subtract_days *)
(* [Date -> Days -> Option Date] *)
Definition subtract_days := fun (x : Date) (k : Days) .
  match Nat0.Fast.less_than_or_equal_to k (day_number x) with
  | true  => Some (convert.from.day_number (Nat0.Fast.sub.saturating (day_number x) k))
  | false => None
  end.

(* next_day *)
(* [Date -> Date] *)
Definition next_day := fun (d : Date) . add_days d 1.

(* previous_day *)
(* [Date -> Option Date] *)
Definition previous_day := fun (d : Date) . subtract_days d 1.

(* The days from [d1] to [d2], negative when [d2] is the earlier. *)
(* days_between *)
(* [Date -> Date -> Bin.Signed] *)
Definition days_between := fun (d1 : Date) (d2 : Date) .
  Bin.Signed.sub.nat0.fast (day_number d2) (day_number d1).

(* first_day_of_month *)
(* [Date -> Date] *)
Definition first_day_of_month := fun (d : Date) .
  Date.introduction (year d) (month d) 1 (month.validity.minimum (year d) (month d)).

(* last_day_of_month *)
(* [Date -> Date] *)
Definition last_day_of_month := fun (d : Date) .
  Date.introduction (year d) (month d) (days_in_month (year d) (month d))
    (month.validity.maximum (year d) (month d)).

(* first_day_of_year *)
(* [Date -> Date] *)
Definition first_day_of_year := fun (d : Date) .
  Date.introduction (year d) Month.January 1 (month.validity.minimum (year d) Month.January).

(* last_day_of_year *)
(* [Date -> Date] *)
Definition last_day_of_year := fun (d : Date) .
  Date.introduction (year d) Month.December (days_in_month (year d) Month.December)
    (month.validity.maximum (year d) Month.December).

(* The date [k] months after [d], its day held at the length of the month it
 * lands in. The remainder by 12 always has a month, so the [None] case never
 * occurs, by [month.totality].
 *)
(* add_months *)
(* [Date -> Nat0.Fast -> Date] *)
Definition add_months := fun (d : Date) (k : Nat0.Fast) .
  let n := month_number d + k in
  let y := Nat0.Fast.successor (n /. Month.months_in_year) in
  let m :=
    match Month.convert.from.nat0.fast (n %. Month.months_in_year) with
    | Some m => m
    | None   => Month.January
    end in
  Date.introduction y m (Nat.Fast.min (day d) (days_in_month y m)) (month.validity.clamping y m (day d)).

(* The date [k] years after [d], its day held at the length of its month in
 * the new year, so February 29 becomes February 28 in a common year.
 *)
(* add_years *)
(* [Date -> Nat0.Fast -> Date] *)
Definition add_years := fun (d : Date) (k : Nat0.Fast) .
  let y := Nat0.Fast.successor (years_before (year d) + k) in
  Date.introduction y (month d) (Nat.Fast.min (day d) (days_in_month y (month d)))
    (month.validity.clamping y (month d) (day d)).

(* The days from 1970-01-01 to [d], negative before it. *)
(* unix_day *)
(* [Date -> Bin.Signed] *)
Definition unix_day := fun (d : Date) . days_between unix_epoch d.

Module ordinal. (* ordinal *)

(* ordinal.decomposition *)
Theorem decomposition
  : forall (d : Date), (day_of_year d : Nat0.Fast) = days_before_month (year d) (month d) + day d.
Proof.
  intro d.
  simpl day_of_year in |- *.
  match (days_before_month (year &d) (month &d)) with | | p end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    quod idem est.
Qed.

(* ordinal.boundedness *)
Theorem boundedness : forall (d : Date), day_of_year d <= days_in_year (year d).
Proof.
  intro d.
  leibniz (ordinal.decomposition &d) in |- *.
  match &d with | introduction y m d a end.
  simpl year, month, day in |- *.
  simpl test.valid in &a.
  let proof t := modus aequans (Assert.specification _), &a.
  let proof b := modus aequans (Ordered.order.reflection &d (days_in_month &y &m)), &t.
  lemma widened : (d : Nat0.Fast) <= days_in_month y m.
  {
    match &b with | e | s end.
    - ipso (disjoin (congru Nat0.Fast.Positive, &e), _).
    - match &s with | k e end.
      lemma facto : (d : Nat0.Fast) < days_in_month y m.
      {
        simpl Nat0.Fast.LessThan in |- *.
        exists &k.
        ipso (congru Nat0.Fast.Positive, &e).
      }
      ipso (disjoin _, &facto).
  }
  lemma shifted
    : days_before_month y m + d <= days_before_month y m + days_in_month y m.
  {
    match &widened with | e | s end.
    - leibniz &e in |- *.
      ipso (disjoin (refl (days_before_month &y &m + days_in_month &y &m)), _).
    - ipso (disjoin _,
              (Nat0.Fast.addition.order.strict.monotonicity
                (days_before_month &y &m) d (days_before_month &y &m) (days_in_month &y &m)
                (disjoin (refl (days_before_month &y &m)), _) &s)).
  }
  ipso (@Closure.Reflexive.transitivity _ Nat0.Fast.LessThan _
          (days_before_month &y &m + d)
          (days_before_month &y &m + days_in_month &y &m)
          (days_in_year &y)
          &shifted (month.boundedness &y &m)).
Qed.

(* The guard of [convert.from.day_of_year] holds by [ordinal.boundedness],
 * and the month search finds the date back by [calendar.inversion].
 *)
(* ordinal.section *)
Theorem section : forall (d : Date), convert.from.day_of_year (year d) (day_of_year d) = Some d.
Proof.
  intro d.
  match &d with | introduction y m d a end.
  let X := introduction y m d a in |- *.
  lemma within : Assert (Ordered.less_than_or_equal_to Nat.Fast.compare (day_of_year X) (days_in_year y)).
  {
    let proof bounded : (day_of_year X : Nat0.Fast) <= days_in_year y := ordinal.boundedness &X.
    let proof checked :=
      modus aequans
        (Ordered.order.reflection
          (Nat0.Fast.Positive (day_of_year &X)) (Nat0.Fast.Positive (days_in_year &y))),
        &bounded.
    ipso (modus aequans (Assert.specification _), &checked).
  }
  lemma located
    : calendar_date_after_days y (Nat0.Fast.sub.saturating (day_of_year X) 1) = (m, d).
  {
    lemma days
      : Nat0.Fast.sub.saturating (day_of_year X) 1 = days_before_month y m + Nat0.Fast.sub.saturating d 1.
    {
      let proof decomposed
        : (day_of_year X : Nat0.Fast) = days_before_month y m + d
        := ordinal.decomposition &X.
      leibniz &decomposed in |- *.
      leibniz <- (year.antecedence.restoration &d) in |- *.
      leibniz
        <- (Nat0.Fast.addition.associativity (days_before_month &y &m) (years_before &d) 1),
        (Nat0.Fast.subtraction.saturating.inversion.addition
          (days_before_month &y &m + years_before &d) 1),
        (Nat0.Fast.subtraction.saturating.inversion.addition (years_before &d) 1)
        in |- *.
      quod idem est.
    }
    leibniz &days in |- *.
    ipso (calendar.inversion &y &m &d &a).
  }
  let proof month_found
    : month_after_days y (Nat0.Fast.sub.saturating (day_of_year X) 1) = m
    := congru Product.first, &located.
  let proof day_found
    : day_of_month_after_days y (Nat0.Fast.sub.saturating (day_of_year X) 1) = d
    := congru Product.second, &located.
  lemma same
    : Date.introduction y
        (month_after_days y (Nat0.Fast.sub.saturating (day_of_year X) 1))
        (day_of_month_after_days y (Nat0.Fast.sub.saturating (day_of_year X) 1))
        (calendar.ordinal.validity y (day_of_year X) within)
      = X.
  {
    lemma equal
      : compare
          (Date.introduction y
            (month_after_days y (Nat0.Fast.sub.saturating (day_of_year X) 1))
            (day_of_month_after_days y (Nat0.Fast.sub.saturating (day_of_year X) 1))
            (calendar.ordinal.validity y (day_of_year X) within))
          X
        = Comparison.Equal.
    {
      simpl compare, year, month, day in |- *.
      leibniz &month_found, &day_found in |- *.
      simpl &X in |- *.
      leibniz
        (@Ordered.comparison.reflexivity _ Nat.Fast.compare Nat.Fast.LessThan _ &y),
        (@Ordered.comparison.reflexivity _ Month.compare Month.LessThan _ &m),
        (@Ordered.comparison.reflexivity _ Nat.Fast.compare Nat.Fast.LessThan _ &d)
        in |- *.
      simpl in |- *.
      quod idem est.
    }
    ipso (separation _ _ &equal).
  }
  lemma facto : year X = y.
  {
    simpl &X in |- *.
    simpl year in |- *.
    quod idem est.
  }
  simpl convert.from.day_of_year in |- *.
  leibniz &facto in |- *.
  ipso (trans (Assert.guarding.evaluation _ _ &within), (congru Some, &same)).
Qed.

End ordinal. (* ordinal *)

Module validity. (* validity *)

(* The constructor's proof, read as an order between numbers. *)
(* validity.boundedness *)
Theorem boundedness : forall (d : Date), day d <= days_in_month (year d) (month d).
Proof.
  intro d.
  match &d with | introduction y m d a end.
  simpl year, month, day in |- *.
  simpl test.valid in &a.
  let proof t := modus aequans (Assert.specification _), &a.
  let proof b := modus aequans (Ordered.order.reflection &d (days_in_month &y &m)), &t.
  match &b with | e | s end.
  - ipso (disjoin (congru Nat0.Fast.Positive, &e), _).
  - match &s with | k e end.
    lemma facto : (d : Nat0.Fast) < days_in_month y m.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists &k.
      ipso (congru Nat0.Fast.Positive, &e).
    }
    ipso (disjoin _, &facto).
Qed.

End validity. (* validity *)

Module number. (* number *)

(* One more than the day number counts the days before the year and the
 * days of the year up to and including the date.
 *)
(* number.decomposition *)
Theorem decomposition
  : forall (d : Date), day_number d + 1 = days_before_year (year d) + day_of_year d.
Proof.
  intro d.
  simpl day_number in |- *.
  leibniz (ordinal.decomposition &d) in |- *.
  leibniz
    (Nat0.Fast.addition.associativity
      (days_before_year (year &d) + days_before_month (year &d) (month &d))
      (Nat0.Fast.sub.saturating (day &d) 1) 1)
    in |- *.
  lemma restored : Nat0.Fast.sub.saturating (day d) 1 + 1 = day d.
  {
    ipso (year.antecedence.restoration (day &d)).
  }
  leibniz &restored in |- *.
  leibniz
    (Nat0.Fast.addition.associativity
      (days_before_year (year &d)) (days_before_month (year &d) (month &d)) (day &d))
    in |- *.
  quod idem est.
Qed.

(* The day number lies within its year: from the days before the year up to,
 * not including, the days before the next one.
 *)
(* number.boundedness *)
Theorem boundedness
  : forall (d : Date),
      days_before_year (year d) <= day_number d
      /\ day_number d < days_before_year (year d + 1)%nat_fast.
Proof.
  intro d.
  divide et impera.
  - simpl day_number in |- *.
    leibniz
      (Nat0.Fast.addition.associativity
        (days_before_year (year &d)) (days_before_month (year &d) (month &d))
        (Nat0.Fast.sub.saturating (day &d) 1)),
      (Nat0.Fast.addition.commutativity
        (days_before_year (year &d))
        (days_before_month (year &d) (month &d) + Nat0.Fast.sub.saturating (day &d) 1))
      in |- *.
    ipso (Nat0.Fast.addition.right.order.extensivity
            (days_before_month (year &d) (month &d) + Nat0.Fast.sub.saturating (day &d) 1)
            (days_before_year (year &d))).
  - leibniz (year.succession (year &d)) in |- *.
    lemma raised : day_number d + 1 <= days_before_year (year d) + days_in_year (year d).
    {
      leibniz (number.decomposition &d) in |- *.
      ipso (Nat0.Fast.addition.order.monotonicity (days_before_year (year &d)) _ _
              (ordinal.boundedness &d)).
    }
    lemma step : day_number d < day_number d + 1.
    {
      simpl Nat0.Fast.LessThan in |- *.
      exists Nat.Fast.Unity.
      quod idem est.
    }
    ipso (Closure.Reflexive.right.absorption &step &raised).
Qed.

(* An earlier date has the smaller day number: by an earlier year, the
 * earlier date's year ends no later than the later year begins; by an
 * earlier month of the same year, its month ends no later than the later
 * month begins; by an earlier day of the same month, it is a smaller day.
 *)
(* number.monotonicity *)
Theorem monotonicity
  : forall (d1 : Date) (d2 : Date), LessThan d1 d2 -> Nat0.Fast.LessThan (day_number d1) (day_number d2).
Proof.
  intros d1 d2 h.
  simpl LessThan in &h.
  lemma cancelled
    : forall (a : Nat0.Fast) (b : Nat0.Fast), a + 1 < b + 1 -> a < b.
  {
    intros a b g.
    simpl Nat0.Fast.LessThan in &g |- *.
    match &g with | k e end.
    exists &k.
    leibniz
      (Nat0.Fast.addition.associativity &a 1 k),
      (Nat0.Fast.addition.commutativity 1 k),
      <- (Nat0.Fast.addition.associativity &a k 1)
      in &e.
    match (Nat0.Fast.addition.cancellativity (&a + k) 1 &b) with | _ right end.
    ipso (&right &e).
  }
  lemma widened
    : forall (n1 : Nat.Fast) (n2 : Nat.Fast), (n1 < n2)%nat_fast -> (n1 : Nat0.Fast) < n2.
  {
    intros n1 n2 g.
    match &g with | k e end.
    simpl Nat0.Fast.LessThan in |- *.
    exists &k.
    ipso (congru Nat0.Fast.Positive, &e).
  }
  lemma ordered
    : days_before_year (year d1) + day_of_year d1 < days_before_year (year d2) + day_of_year d2.
  {
    match &d1 with | introduction y1 m1 d1 a1 end.
    match &d2 with | introduction y2 m2 d2 a2 end.
    simpl compare, year, month, day in &h.
    match (Nat.Fast.compare &y1 &y2) with | | | end |- cy.
    - match (Nat.Fast.comparison.specification &y1 &y2) with | year_order _ end.
      let proof earlier := modus aequans &year_order, &cy.
      match &earlier with | k e end.
      let proof through := ordinal.boundedness (introduction &y1 &m1 &d1 &a1).
      lemma first
        : days_before_year y1 + day_of_year (introduction y1 m1 d1 a1)
          <= days_before_year y1 + days_in_year y1.
      {
        match &through with | same | smaller end.
        - leibniz &same in |- *.
          ipso (disjoin (refl (days_before_year &y1 + days_in_year &y1)), _).
        - ipso (disjoin _,
                  (Nat0.Fast.addition.order.strict.monotonicity
                    (days_before_year &y1) (day_of_year (introduction &y1 &m1 &d1 &a1))
                    (days_before_year &y1) (days_in_year &y1)
                    (disjoin (refl (days_before_year &y1)), _) &smaller)).
      }
      lemma second : days_before_year y1 + days_in_year y1 <= days_before_year y2.
      {
        leibniz <- &e in |- *.
        ipso (year.monotonicity &y1 &k).
      }
      lemma third
        : days_before_year y2 < days_before_year y2 + day_of_year (introduction y2 m2 d2 a2).
      {
        match (Nat0.Fast.addition.identity (days_before_year &y2)) with | _ plus_zero end.
        lemma positive : 0%nat0_fast < day_of_year (introduction y2 m2 d2 a2).
        {
          simpl Nat0.Fast.LessThan in |- *.
          exists (day_of_year (introduction &y2 &m2 &d2 &a2)).
          simpl in |- *.
          quod idem est.
        }
        let proof s :=
          Nat0.Fast.addition.order.strict.monotonicity
            (days_before_year &y2) 0%nat0_fast
            (days_before_year &y2) (day_of_year (introduction &y2 &m2 &d2 &a2))
            (disjoin (refl (days_before_year &y2)), _)
            &positive.
        leibniz &plus_zero in &s.
        ipso &s.
      }
      ipso (Closure.Reflexive.left.absorption
              (@Closure.Reflexive.transitivity _ Nat0.Fast.LessThan _
                (days_before_year &y1 + day_of_year (introduction &y1 &m1 &d1 &a1))
                (days_before_year &y1 + days_in_year &y1)
                (days_before_year &y2)
                &first &second)
              &third).
    - match (Nat.Fast.comparison.specification &y1 &y2) with | _ year_equality end.
      let proof ey := modus aequans &year_equality, &cy.
      match &ey with | end.
      lemma inner
        : days_before_month y1 m1 + d1 < days_before_month y1 m2 + d2.
      {
        match (Month.compare &m1 &m2) with | | | end |- cm.
        + lemma valid : (d1 : Nat0.Fast) <= days_in_month y1 m1.
          {
            ipso (validity.boundedness (introduction &y1 &m1 &d1 &a1)).
          }
          lemma first
            : days_before_month y1 m1 + d1
              <= days_before_month y1 m1 + days_in_month y1 m1.
          {
            match &valid with | same | smaller end.
            - leibniz &same in |- *.
              ipso (disjoin (refl (days_before_month &y1 &m1 + days_in_month &y1 &m1)), _).
            - ipso (disjoin _,
                      (Nat0.Fast.addition.order.strict.monotonicity
                        (days_before_month &y1 &m1) d1
                        (days_before_month &y1 &m1) (days_in_month &y1 &m1)
                        (disjoin (refl (days_before_month &y1 &m1)), _) &smaller)).
          }
          lemma third : days_before_month y1 m2 < days_before_month y1 m2 + d2.
          {
            match (Nat0.Fast.addition.identity (days_before_month &y1 &m2))
              with | _ plus_zero end.
            lemma positive : 0%nat0_fast < d2.
            {
              simpl Nat0.Fast.LessThan in |- *.
              exists &d2.
              simpl in |- *.
              quod idem est.
            }
            let proof s :=
              Nat0.Fast.addition.order.strict.monotonicity
                (days_before_month &y1 &m2) 0%nat0_fast
                (days_before_month &y1 &m2) d2
                (disjoin (refl (days_before_month &y1 &m2)), _) &positive.
            leibniz &plus_zero in &s.
            ipso &s.
          }
          ipso (Closure.Reflexive.left.absorption
                  (@Closure.Reflexive.transitivity _ Nat0.Fast.LessThan _
                    (days_before_month &y1 &m1 + d1)
                    (days_before_month &y1 &m1 + days_in_month &y1 &m1)
                    (days_before_month &y1 &m2)
                    &first (month.monotonicity &y1 &m1 &m2 &cm))
                  &third).
        + match (Month.comparison.specification &m1 &m2) with | _ month_equality end.
          let proof em := modus aequans &month_equality, &cm.
          match &em with | end.
          match (Nat.Fast.comparison.specification &d1 &d2) with | day_order _ end.
          let proof smaller := modus aequans &day_order, &h.
          ipso (Nat0.Fast.addition.order.strict.monotonicity
                  (days_before_month &y1 &m1) d1 (days_before_month &y1 &m1) d2
                  (disjoin (refl (days_before_month &y1 &m1)), _)
                  (&widened &d1 &d2 &smaller)).
        + ex &h quodlibet.
      }
      leibniz
        (ordinal.decomposition (introduction &y1 &m1 &d1 &a1)),
        (ordinal.decomposition (introduction &y1 &m2 &d2 &a2))
        in |- *.
      ipso (Nat0.Fast.addition.order.strict.monotonicity
              (days_before_year &y1) (days_before_month &y1 &m1 + d1)
              (days_before_year &y1) (days_before_month &y1 &m2 + d2)
              (disjoin (refl (days_before_year &y1)), _) &inner).
    - ex &h quodlibet.
  }
  leibniz <- (number.decomposition &d1), <- (number.decomposition &d2) in &ordered.
  ipso (&cancelled (day_number &d1) (day_number &d2) &ordered).
Qed.

(* Spec law 9: the order of dates is the order of their day numbers. *)
(* number.comparison *)
Theorem comparison
  : forall (d1 : Date) (d2 : Date),
      compare d1 d2 = Nat0.Fast.compare (day_number d1) (day_number d2).
Proof.
  intros d1 d2.
  match (compare &d1 &d2) with | | | end |- c.
  - let proof smaller := number.monotonicity &d1 &d2 &c.
    match (Nat0.Fast.comparison.specification (day_number &d1) (day_number &d2))
      with | strict _ end.
    ipso (modus aequans &strict, &smaller).
  - match (separation &d1 &d2 &c) with | end.
    ipso (@Ordered.comparison.reflexivity _ Nat0.Fast.compare Nat0.Fast.LessThan _
            (day_number &d1)).
  - lemma reversed : compare d2 d1 = Comparison.Less.
    {
      leibniz (antisymmetry &d2 &d1), &c in |- *.
      simpl in |- *.
      quod idem est.
    }
    let proof smaller := number.monotonicity &d2 &d1 &reversed.
    match (Nat0.Fast.comparison.specification (day_number &d2) (day_number &d1))
      with | strict _ end.
    let proof below := modus aequans &strict, &smaller.
    leibniz
      (Nat0.Fast.comparison.antisymmetry (day_number &d1) (day_number &d2)), &below
      in |- *.
    simpl in |- *.
    quod idem est.
Qed.

(* Spec law 9, as an order. *)
(* number.order *)
Theorem order
  : forall (d1 : Date) (d2 : Date), LessThan d1 d2 <-> Nat0.Fast.LessThan (day_number d1) (day_number d2).
Proof.
  intros d1 d2.
  divide et impera.
  - ipso (number.monotonicity &d1 &d2).
  - intro smaller.
    simpl LessThan in |- *.
    leibniz (number.comparison &d1 &d2) in |- *.
    match (Nat0.Fast.comparison.specification (day_number &d1) (day_number &d2))
      with | strict _ end.
    ipso (modus aequans &strict, &smaller).
Qed.

(* Spec law 10. *)
(* number.injectivity *)
Theorem injectivity
  : forall {d1 : Date} {d2 : Date}, day_number d1 = day_number d2 -> d1 = d2.
Proof.
  intros d1 d2 e.
  lemma same : compare d1 d2 = Comparison.Equal.
  {
    leibniz (number.comparison &d1 &d2), &e in |- *.
    ipso (@Ordered.comparison.reflexivity _ Nat0.Fast.compare Nat0.Fast.LessThan _
            (day_number &d2)).
  }
  ipso (separation &d1 &d2 &same).
Qed.

(* The days before the month and the day give back the days of the year
 * before the date, by [calendar.reconstruction]; with the days before the
 * year they give back [n], by [division.reconstruction].
 *)
(* number.retraction *)
Theorem retraction : forall (n : Days), day_number (convert.from.day_number n) = n.
Proof.
  intro n.
  lemma facto
    : let y := Nat0.Fast.successor (pi_1 (div_year n)) in
      let days := pi_2 (div_year n) in
      (days_before_year y + days_before_month y (month_after_days y days))
        + Nat0.Fast.sub.saturating (day_of_month_after_days y days) 1
      = n.
  {
    intros y days.
    leibniz
      (Nat0.Fast.addition.associativity
        (days_before_year &y) (days_before_month &y (month_after_days &y &days))
        (Nat0.Fast.sub.saturating (day_of_month_after_days &y &days) 1))
      in |- *.
    leibniz (calendar.reconstruction &y &days (division.boundedness &n)) in |- *.
    ipso (division.reconstruction &n).
  }
  ipso facto.
Qed.

(* [day_number] is injective, so [retraction] decides it. *)
(* number.section *)
Theorem section : forall (x : Date), convert.from.day_number (day_number x) = x.
Proof.
  intro x.
  ipso (number.injectivity (number.retraction (day_number &x))).
Qed.

End number. (* number *)

Module weekday. (* weekday *)

(* The remainder by 7 is one of 0 to 6, pinned from 6 down, and each has its
 * weekday; so the [None] case of [weekday_of_day_number] never occurs.
 *)
(* weekday.totality *)
Theorem totality
  : forall (n : Days), ~ (Weekday.convert.from.nat0.fast (n %. Weekday.days_in_week) = None).
Proof.
  intro n.
  match (Nat0.Fast.division.specification n Weekday.days_in_week) with | _ below end.
  let r := n %. Weekday.days_in_week in &below |- *.
  let proof r := &r.
  lemma pin : forall (k : Nat0.Fast), r < k + 1 -> r = k \/ r < k.
  {
    intros k h.
    match (Ordered.order.strict.trichotomy r k) with | smaller | rest end.
    - ipso (disjoin _, &smaller).
    - match &rest with | same | greater end.
      + ipso (disjoin &same, _).
      + let proof after := Nat0.Fast.order.succession &k &r &greater.
        let proof loop := Closure.Reflexive.left.absorption &after &h.
        ex (Nat0.Fast.order.strict.irreflexivity (&k + 1) &loop) quodlibet.
  }
  simpl (~ _) in |- *.
  intro e.
  match (&pin 6 &below) with | six | below6 end.
  {
    leibniz &six in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 5 &below6) with | five | below5 end.
  {
    leibniz &five in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 4 &below5) with | four | below4 end.
  {
    leibniz &four in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 3 &below4) with | three | below3 end.
  {
    leibniz &three in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 2 &below3) with | two | below2 end.
  {
    leibniz &two in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 1 &below2) with | one | below1 end.
  {
    leibniz &one in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match (&pin 0%nat0_fast &below1) with | zero | below0 end.
  {
    leibniz &zero in &e.
    simpl in &e.
    ex &e quodlibet.
  }
  match &below0 with | k f end.
  match &r with | | p end.
  {
    simpl in &f.
    ex &f quodlibet.
  }
  simpl in &f.
  ex &f quodlibet.
Qed.

(* The weekday's place counted from 0 is the remainder by 7, since its
 * [None] case never occurs.
 *)
(* weekday.specification *)
Theorem specification
  : forall (n : Days),
      Weekday.convert.into.nat0.fast (weekday_of_day_number n) = n %. Weekday.days_in_week.
Proof.
  intro n.
  simpl weekday_of_day_number in |- *.
  match (Weekday.convert.from.nat0.fast (&n %. Weekday.days_in_week)) with | | w end |- e.
  - ex (weekday.totality &n &e) quodlibet.
  - ipso (modus aequans
            (Weekday.conversion.bin0.specification (&n %. Weekday.days_in_week) &w), &e).
Qed.

(* The remainder by 7 either steps up by one or wraps from 6 to 0, and the
 * weekday follows it; every remainder from 6 on is refused by computing its
 * comparison with 7.
 *)
(* weekday.succession *)
Theorem succession
  : forall (n : Days),
      weekday_of_day_number (n + 1) = Weekday.next (weekday_of_day_number n).
Proof.
  intro n.
  simpl weekday_of_day_number in |- *.
  match (Nat0.Fast.division.specification n Weekday.days_in_week) with | _ below end.
  match (Nat0.Fast.order.succession (n %. Weekday.days_in_week) Weekday.days_in_week &below)
    with | carry | interior end.
  - match (Nat0.Fast.division.succession.carry n Weekday.days_in_week &carry) with | _ wrapped end.
    leibniz &wrapped in |- *.
    lemma last : n %. Weekday.days_in_week = 6.
    {
      lemma shifted : (n %. Weekday.days_in_week) + 1 = 6 + 1.
      {
        ipso &carry.
      }
      match (Nat0.Fast.addition.cancellativity (n %. Weekday.days_in_week) 1 6) with | _ right end.
      ipso (&right &shifted).
    }
    leibniz &last in |- *.
    simpl in |- *.
    quod idem est.
  - match (Nat0.Fast.division.succession.interior n Weekday.days_in_week &interior)
      with | _ stepped end.
    leibniz &stepped in |- *.
    let r := n %. Weekday.days_in_week in &interior, &below |- *.
    let proof r := &r.
    match (Nat0.Fast.comparison.specification (&r + 1) Weekday.days_in_week) with | strict _ end.
    let proof c := modus aequans &strict, &interior.
    lemma pin : forall (k : Nat0.Fast), r < k + 1 -> r = k \/ r < k.
    {
      intros k h.
      match (Ordered.order.strict.trichotomy r k) with | smaller | rest end.
      - ipso (disjoin _, &smaller).
      - match &rest with | same | greater end.
        + ipso (disjoin &same, _).
        + let proof after := Nat0.Fast.order.succession &k &r &greater.
          let proof loop := Closure.Reflexive.left.absorption &after &h.
          ex (Nat0.Fast.order.strict.irreflexivity (&k + 1) &loop) quodlibet.
    }
    match (&pin 6 &below) with | six | below6 end.
    {
      leibniz &six in &c.
      simpl Weekday.days_in_week in &c.
      simpl in &c.
      simpl Nat.Fast.add in &c.
      simpl in &c.
      simpl Nat.Fast.compare in &c.
      simpl in &c.
      ex &c quodlibet.
    }
    match (&pin 5 &below6) with | five | below5 end.
    {
      leibniz &five in |- *.
      simpl in |- *.
      quod idem est.
    }
    match (&pin 4 &below5) with | four | below4 end.
    {
      leibniz &four in |- *.
      simpl in |- *.
      quod idem est.
    }
    match (&pin 3 &below4) with | three | below3 end.
    {
      leibniz &three in |- *.
      simpl in |- *.
      quod idem est.
    }
    match (&pin 2 &below3) with | two | below2 end.
    {
      leibniz &two in |- *.
      simpl in |- *.
      quod idem est.
    }
    match (&pin 1 &below2) with | one | below1 end.
    {
      leibniz &one in |- *.
      simpl in |- *.
      quod idem est.
    }
    match (&pin 0%nat0_fast &below1) with | zero | below0 end.
    {
      leibniz &zero in |- *.
      simpl in |- *.
      quod idem est.
    }
    match &below0 with | k e end.
    match &r with | | p end.
    {
      simpl in &e.
      ex &e quodlibet.
    }
    simpl in &e.
    ex &e quodlibet.
Qed.

(* weekday.periodicity *)
Theorem periodicity
  : forall (n : Days),
      weekday_of_day_number (n + Weekday.days_in_week) = weekday_of_day_number n.
Proof.
  intro n.
  lemma whole : Weekday.days_in_week %. Weekday.days_in_week = 0%nat0_fast.
  {
    simpl Weekday.days_in_week, Nat0.Fast.modulo in |- *.
    simpl in |- *.
    quod idem est.
  }
  simpl weekday_of_day_number in |- *.
  leibniz
    (Nat0.Fast.modulo.sum.right.invariance n Weekday.days_in_week Weekday.days_in_week &whole)
    in |- *.
  quod idem est.
Qed.

Module quadricentennium. (* weekday.quadricentennium *)

(* A quadricentennium is 20871 whole weeks. *)
(* weekday.quadricentennium.periodicity *)
Theorem periodicity
  : forall (n : Days),
      weekday_of_day_number (n + days_in_quadricentennium) = weekday_of_day_number n.
Proof.
  intro n.
  lemma whole : days_in_quadricentennium %. Weekday.days_in_week = 0%nat0_fast.
  {
    simpl days_in_quadricentennium, days_in_century, days_in_quadrennium, days_in_leap_year,
      days_in_common_year, years_in_quadrennium, Weekday.days_in_week, Nat0.Fast.modulo
      in |- *.
    simpl in |- *.
    quod idem est.
  }
  simpl weekday_of_day_number in |- *.
  leibniz
    (Nat0.Fast.modulo.sum.right.invariance n days_in_quadricentennium Weekday.days_in_week &whole)
    in |- *.
  quod idem est.
Qed.

End quadricentennium. (* weekday.quadricentennium *)

End weekday. (* weekday *)

Module first. (* first *)

Module month. (* first.month *)

(* first.month.specification *)
Theorem specification
  : forall (d : Date),
      year (first_day_of_month d) = year d
      /\ month (first_day_of_month d) = month d
      /\ day (first_day_of_month d) = 1.
Proof.
  intro d.
  ipso (conjoin (refl (year &d)), (conjoin (refl (month &d)), (refl 1))).
Qed.

(* first.month.decomposition *)
Theorem decomposition
  : forall (d : Date),
      day_number (first_day_of_month d)
      = days_before_year (year d) + days_before_month (year d) (month d).
Proof.
  intro d.
  match (first.month.specification &d) with | year_kept rest end.
  match &rest with | month_kept day_one end.
  simpl day_number in |- *.
  leibniz &year_kept, &month_kept, &day_one in |- *.
  lemma zero : Nat0.Fast.sub.saturating 1 1 = 0%nat0_fast.
  {
    ipso (refl 0%nat0_fast).
  }
  leibniz &zero in |- *.
  match (Nat0.Fast.addition.identity
          (days_before_year (year &d) + days_before_month (year &d) (month &d)))
    with | _ vanishing end.
  ipso &vanishing.
Qed.

(* first.month.order *)
Theorem order : forall (d : Date), day_number (first_day_of_month d) <= day_number d.
Proof.
  intro d.
  leibniz (first.month.decomposition &d) in |- *.
  simpl day_number in |- *.
  leibniz
    (Nat0.Fast.addition.commutativity
      (days_before_year (year &d) + days_before_month (year &d) (month &d))
      (Nat0.Fast.sub.saturating (day &d) 1))
    in |- *.
  ipso (Nat0.Fast.addition.right.order.extensivity
          (Nat0.Fast.sub.saturating (day &d) 1)
          (days_before_year (year &d) + days_before_month (year &d) (month &d))).
Qed.

End month. (* first.month *)

Module year. (* first.year *)

(* first.year.specification *)
Theorem specification
  : forall (d : Date),
      year (first_day_of_year d) = year d
      /\ month (first_day_of_year d) = Month.January
      /\ day (first_day_of_year d) = 1.
Proof.
  intro d.
  ipso (conjoin (refl (year &d)), (conjoin (refl Month.January), (refl 1))).
Qed.

(* first.year.decomposition *)
Theorem decomposition
  : forall (d : Date), day_number (first_day_of_year d) = days_before_year (year d).
Proof.
  intro d.
  match (first.year.specification &d) with | year_kept rest end.
  match &rest with | january day_one end.
  simpl day_number in |- *.
  leibniz &year_kept, &january, &day_one in |- *.
  lemma start : days_before_month (year d) Month.January = 0%nat0_fast.
  {
    ipso (refl 0%nat0_fast).
  }
  lemma zero : Nat0.Fast.sub.saturating 1 1 = 0%nat0_fast.
  {
    ipso (refl 0%nat0_fast).
  }
  leibniz &start, &zero in |- *.
  match (Nat0.Fast.addition.identity (days_before_year (year &d))) with | _ vanishing end.
  leibniz &vanishing in |- *.
  ipso &vanishing.
Qed.

(* first.year.order *)
Theorem order : forall (d : Date), day_number (first_day_of_year d) <= day_number d.
Proof.
  intro d.
  leibniz (first.year.decomposition &d) in |- *.
  simpl day_number in |- *.
  leibniz
    (Nat0.Fast.addition.associativity
      (days_before_year (year &d)) (days_before_month (year &d) (month &d))
      (Nat0.Fast.sub.saturating (day &d) 1))
    in |- *.
  leibniz
    (Nat0.Fast.addition.commutativity
      (days_before_year (year &d))
      (days_before_month (year &d) (month &d) + Nat0.Fast.sub.saturating (day &d) 1))
    in |- *.
  ipso (Nat0.Fast.addition.right.order.extensivity
          (days_before_month (year &d) (month &d) + Nat0.Fast.sub.saturating (day &d) 1)
          (days_before_year (year &d))).
Qed.

End year. (* first.year *)

End first. (* first *)

Module last. (* last *)

Module month. (* last.month *)

(* last.month.specification *)
Theorem specification
  : forall (d : Date),
      year (last_day_of_month d) = year d
      /\ month (last_day_of_month d) = month d
      /\ day (last_day_of_month d) = days_in_month (year d) (month d).
Proof.
  intro d.
  ipso (conjoin (refl (year &d)),
          (conjoin (refl (month &d)), (refl (days_in_month (year &d) (month &d))))).
Qed.

(* One more than the day number of the month's last day counts the days
 * through the month.
 *)
(* last.month.decomposition *)
Theorem decomposition
  : forall (d : Date),
      day_number (last_day_of_month d) + 1
      = days_before_year (year d)
        + (days_before_month (year d) (month d) + days_in_month (year d) (month d)).
Proof.
  intro d.
  leibniz
    (number.decomposition (last_day_of_month &d)),
    (ordinal.decomposition (last_day_of_month &d))
    in |- *.
  match (last.month.specification &d) with | year_kept rest end.
  match &rest with | month_kept day_last end.
  leibniz &year_kept, &month_kept, &day_last in |- *.
  quod idem est.
Qed.

(* The day is at most the month's length, so the days through it are at most
 * the days through the month.
 *)
(* last.month.order *)
Theorem order : forall (d : Date), day_number d <= day_number (last_day_of_month d).
Proof.
  intro d.
  lemma raised : day_number d + 1 <= day_number (last_day_of_month d) + 1.
  {
    leibniz
      (number.decomposition &d),
      (ordinal.decomposition &d),
      (last.month.decomposition &d)
      in |- *.
    ipso (Nat0.Fast.addition.order.monotonicity (days_before_year (year &d)) _ _
            (Nat0.Fast.addition.order.monotonicity (days_before_month (year &d) (month &d)) _ _
              (validity.boundedness &d))).
  }
  leibniz
    (Nat0.Fast.addition.commutativity (day_number &d) 1),
    (Nat0.Fast.addition.commutativity (day_number (last_day_of_month &d)) 1)
    in &raised.
  ipso (Nat0.Fast.addition.order.cancellation 1 (day_number &d) (day_number (last_day_of_month &d))
          &raised).
Qed.

End month. (* last.month *)

Module year. (* last.year *)

(* last.year.specification *)
Theorem specification
  : forall (d : Date),
      year (last_day_of_year d) = year d
      /\ month (last_day_of_year d) = Month.December
      /\ day (last_day_of_year d) = 31.
Proof.
  intro d.
  ipso (conjoin (refl (year &d)), (conjoin (refl Month.December), (refl 31))).
Qed.

(* One more than the day number of the year's last day counts the days
 * through the year.
 *)
(* last.year.decomposition *)
Theorem decomposition
  : forall (d : Date),
      day_number (last_day_of_year d) + 1 = days_before_year (year d) + days_in_year (year d).
Proof.
  intro d.
  leibniz
    (number.decomposition (last_day_of_year &d)),
    (ordinal.decomposition (last_day_of_year &d))
    in |- *.
  match (last.year.specification &d) with | year_kept rest end.
  match &rest with | december day_last end.
  leibniz &year_kept, &december, &day_last in |- *.
  leibniz (month.completion (year &d)) in |- *.
  quod idem est.
Qed.

(* The day's place in its year is at most the year's length. *)
(* last.year.order *)
Theorem order : forall (d : Date), day_number d <= day_number (last_day_of_year d).
Proof.
  intro d.
  lemma raised : day_number d + 1 <= day_number (last_day_of_year d) + 1.
  {
    leibniz (number.decomposition &d), (last.year.decomposition &d) in |- *.
    ipso (Nat0.Fast.addition.order.monotonicity (days_before_year (year &d)) _ _
            (ordinal.boundedness &d)).
  }
  leibniz
    (Nat0.Fast.addition.commutativity (day_number &d) 1),
    (Nat0.Fast.addition.commutativity (day_number (last_day_of_year &d)) 1)
    in &raised.
  ipso (Nat0.Fast.addition.order.cancellation 1 (day_number &d) (day_number (last_day_of_year &d))
          &raised).
Qed.

End year. (* last.year *)

End last. (* last *)

Module addition. (* addition *)

(* addition.specification *)
Theorem specification
  : forall (x : Date) (k : Days), day_number (add_days x k) = day_number x + k.
Proof.
  intros x k.
  simpl add_days in |- *.
  ipso (number.retraction (day_number &x + &k)).
Qed.

(* addition.identity *)
Theorem identity : forall (x : Date), add_days x 0%nat0_fast = x.
Proof.
  intro x.
  lemma facto : day_number (add_days x 0%nat0_fast) = day_number x.
  {
    match (Nat0.Fast.addition.identity (day_number &x)) with | _ zero end.
    leibniz (addition.specification &x 0%nat0_fast), &zero in |- *.
    quod idem est.
  }
  ipso (number.injectivity &facto).
Qed.

(* addition.associativity *)
Theorem associativity
  : forall (x : Date) (k : Days) (l : Days), add_days (add_days x k) l = add_days x (k + l).
Proof.
  intros x k l.
  lemma facto : day_number (add_days (add_days x k) l) = day_number (add_days x (k + l)).
  {
    leibniz
      (addition.specification (add_days &x &k) &l),
      (addition.specification &x &k),
      (addition.specification &x (&k + &l))
      in |- *.
    ipso (Nat0.Fast.addition.associativity (day_number &x) &k &l).
  }
  ipso (number.injectivity &facto).
Qed.

Module month. (* addition.month *)

(* The new year and month are the quotient and the remainder by 12 of the
 * month number, which [division.specification] puts back together.
 *)
(* addition.month.specification *)
Theorem specification
  : forall (d : Date) (k : Nat0.Fast),
      month_number (add_months d k) = month_number d + k
      /\ day (add_months d k)
        = Nat.Fast.min (day d) (days_in_month (year (add_months d k)) (month (add_months d k))).
Proof.
  intros d k.
  lemma facto
    : let n := month_number d + k in
      let y := Nat0.Fast.successor (n /. Month.months_in_year) in
      let m :=
        match Month.convert.from.nat0.fast (n %. Month.months_in_year) with
        | Some m => m
        | None   => Month.January
        end in
      years_before y * Month.months_in_year + Month.convert.into.nat0.fast m = n.
  {
    intros n y m.
    lemma restored : years_before y = n /. Month.months_in_year.
    {
      simpl years_before, &y in |- *.
      leibniz (Nat0.Fast.successor.specification (&n /. Month.months_in_year)) in |- *.
      ipso (Nat0.Fast.subtraction.saturating.inversion.addition (&n /. Month.months_in_year) 1).
    }
    lemma placed : Month.convert.into.nat0.fast m = n %. Month.months_in_year.
    {
      simpl &m in |- *.
      match (Month.convert.from.nat0.fast (&n %. Month.months_in_year)) with | | found end |- e.
      - ex (month.totality &n &e) quodlibet.
      - ipso (modus aequans
                (Month.conversion.bin0.specification (&n %. Month.months_in_year) &found), &e).
    }
    leibniz &restored, &placed in |- *.
    match (Nat0.Fast.division.specification &n Month.months_in_year) with | e _ end.
    ipso &e.
  }
  ipso (conjoin &facto, (refl (day (add_months &d &k)))).
Qed.

(* addition.month.preservation *)
Theorem preservation
  : forall (d : Date) (k : Nat0.Fast),
      (day d <= days_in_month (year (add_months d k)) (month (add_months d k)))%nat_fast
      -> day (add_months d k) = day d.
Proof.
  intros d k h.
  lemma below
    : Closure.Reflexive Nat.Fast.LessThan
        (day d) (days_in_month (year (add_months d k)) (month (add_months d k))).
  {
    ipso &h.
  }
  lemma facto
    : Nat.Fast.min (day d) (days_in_month (year (add_months d k)) (month (add_months d k))) = day d.
  {
    ipso (modus aequans
            (Ordered.minimum.specification
              (day &d) (days_in_month (year (add_months &d &k)) (month (add_months &d &k)))),
            &below).
  }
  ipso facto.
Qed.

(* The month number of [d] divides by 12 into the years before it and its
 * month's place, below 12, so every part comes back.
 *)
(* addition.month.identity *)
Theorem identity : forall (d : Date), add_months d 0%nat0_fast = d.
Proof.
  intro d.
  match &d with | introduction y m n a end.
  let X := Date.introduction y m n a in |- *.
  lemma bounded : Month.convert.into.nat0.fast m < Month.months_in_year.
  {
    lemma facto : Nat0.Fast.compare (Month.convert.into.nat0.fast m) Month.months_in_year = Comparison.Less.
    {
      simpl Month.months_in_year, Nat0.Fast.compare, Nat.Fast.compare in |- *.
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; simpl in |- *; quod idem est.
    }
    match (Nat0.Fast.comparison.specification (Month.convert.into.nat0.fast &m) Month.months_in_year)
      with | strict _ end.
    ipso (modus aequans &strict, &facto).
  }
  match (Nat0.Fast.division.uniqueness
          (years_before &y * Month.months_in_year + Month.convert.into.nat0.fast &m) Month.months_in_year
          (years_before &y) (Month.convert.into.nat0.fast &m)
          (conjoin (refl (years_before &y * Month.months_in_year + Month.convert.into.nat0.fast &m)), &bounded))
    with | quotient remainder end.
  match (Nat0.Fast.addition.identity (years_before &y * Month.months_in_year + Month.convert.into.nat0.fast &m))
    with | _ vanishing end.
  lemma same_year : year (add_months X 0%nat0_fast) = year X.
  {
    lemma facto
      : Nat0.Fast.successor
          ((years_before y * Month.months_in_year + Month.convert.into.nat0.fast m + 0%nat0_fast) /. Month.months_in_year)
        = y.
    {
      leibniz &vanishing, &quotient in |- *.
      ipso (year.antecedence.section &y).
    }
    ipso facto.
  }
  lemma same_month : month (add_months X 0%nat0_fast) = month X.
  {
    lemma facto
      : match
          Month.convert.from.nat0.fast
            ((years_before y * Month.months_in_year + Month.convert.into.nat0.fast m + 0%nat0_fast) %. Month.months_in_year)
        with
        | Some m' => m'
        | None    => Month.January
        end
        = m.
    {
      leibniz &vanishing, &remainder, (Month.conversion.bin0.retraction &m) in |- *.
      ipso (refl &m).
    }
    ipso facto.
  }
  lemma same_day : day (add_months X 0%nat0_fast) = day X.
  {
    lemma below : Closure.Reflexive Nat.Fast.LessThan n (days_in_month y m).
    {
      ipso (modus aequans (Ordered.order.reflection &n (days_in_month &y &m)),
              (modus aequans (Assert.specification _), &a)).
    }
    lemma facto
      : Nat.Fast.min n (days_in_month (year (add_months X 0%nat0_fast)) (month (add_months X 0%nat0_fast))) = n.
    {
      leibniz &same_year, &same_month in |- *.
      ipso (modus aequans (Ordered.minimum.specification &n (days_in_month &y &m)), &below).
    }
    ipso facto.
  }
  ipso (extensionality (add_months &X 0%nat0_fast) &X &same_year &same_month &same_day).
Qed.

End month. (* addition.month *)

Module year. (* addition.year *)

(* addition.year.specification *)
Theorem specification
  : forall (d : Date) (k : Nat0.Fast),
      (year (add_years d k) : Nat0.Fast) = year d + k
      /\ month (add_years d k) = month d
      /\ day (add_years d k) = Nat.Fast.min (day d) (days_in_month (year (add_years d k)) (month d)).
Proof.
  intros d k.
  lemma facto : (Nat0.Fast.successor (years_before (year d) + k) : Nat0.Fast) = year d + k.
  {
    leibniz (Nat0.Fast.successor.specification (years_before (year &d) + &k)) in |- *.
    leibniz
      (Nat0.Fast.addition.associativity (years_before (year &d)) &k 1),
      (Nat0.Fast.addition.commutativity &k 1),
      <- (Nat0.Fast.addition.associativity (years_before (year &d)) 1 &k)
      in |- *.
    leibniz (year.antecedence.restoration (year &d)) in |- *.
    quod idem est.
  }
  ipso (conjoin &facto, (conjoin (refl (month &d)), (refl (day (add_years &d &k))))).
Qed.

(* addition.year.preservation *)
Theorem preservation
  : forall (d : Date) (k : Nat0.Fast),
      (day d <= days_in_month (year (add_years d k)) (month d))%nat_fast
      -> day (add_years d k) = day d.
Proof.
  intros d k h.
  lemma below
    : Closure.Reflexive Nat.Fast.LessThan (day d) (days_in_month (year (add_years d k)) (month d)).
  {
    ipso &h.
  }
  lemma facto : Nat.Fast.min (day d) (days_in_month (year (add_years d k)) (month d)) = day d.
  {
    ipso (modus aequans
            (Ordered.minimum.specification
              (day &d) (days_in_month (year (add_years &d &k)) (month &d))),
            &below).
  }
  ipso facto.
Qed.

(* addition.year.identity *)
Theorem identity : forall (d : Date), add_years d 0%nat0_fast = d.
Proof.
  intro d.
  match &d with | introduction y m n a end.
  let X := Date.introduction y m n a in |- *.
  match (Nat0.Fast.addition.identity (years_before &y)) with | _ vanishing end.
  lemma same_year : year (add_years X 0%nat0_fast) = year X.
  {
    lemma facto : Nat0.Fast.successor (years_before y + 0%nat0_fast) = y.
    {
      leibniz &vanishing in |- *.
      ipso (year.antecedence.section &y).
    }
    ipso facto.
  }
  lemma same_month : month (add_years X 0%nat0_fast) = month X.
  {
    ipso (refl &m).
  }
  lemma same_day : day (add_years X 0%nat0_fast) = day X.
  {
    lemma below : Closure.Reflexive Nat.Fast.LessThan n (days_in_month y m).
    {
      ipso (modus aequans (Ordered.order.reflection &n (days_in_month &y &m)),
              (modus aequans (Assert.specification _), &a)).
    }
    lemma facto : Nat.Fast.min n (days_in_month (year (add_years X 0%nat0_fast)) m) = n.
    {
      leibniz &same_year in |- *.
      ipso (modus aequans (Ordered.minimum.specification &n (days_in_month &y &m)), &below).
    }
    ipso facto.
  }
  ipso (extensionality (add_years &X 0%nat0_fast) &X &same_year &same_month &same_day).
Qed.

(* [k] years are [k * 12] months: the month number plus [k * 12] divides by 12
 * into the years before plus [k], with the month's place left over.
 *)
(* addition.year.reduction *)
Theorem reduction
  : forall (d : Date) (k : Nat0.Fast), add_years d k = add_months d (k * Month.months_in_year).
Proof.
  intros d k.
  match &d with | introduction y m n a end.
  let X := Date.introduction y m n a in |- *.
  lemma bounded : Month.convert.into.nat0.fast m < Month.months_in_year.
  {
    lemma facto : Nat0.Fast.compare (Month.convert.into.nat0.fast m) Month.months_in_year = Comparison.Less.
    {
      simpl Month.months_in_year, Nat0.Fast.compare, Nat.Fast.compare in |- *.
      match &m with
      | January | February | March | April | May | June
      | July | August | September | October | November | December
      end; simpl in |- *; quod idem est.
    }
    match (Nat0.Fast.comparison.specification (Month.convert.into.nat0.fast &m) Month.months_in_year)
      with | strict _ end.
    ipso (modus aequans &strict, &facto).
  }
  lemma balanced
    : (years_before y + k) * Month.months_in_year + Month.convert.into.nat0.fast m
      = years_before y * Month.months_in_year + Month.convert.into.nat0.fast m + k * Month.months_in_year.
  {
    match (Nat0.Fast.multiplication.distributivity.over.addition
            Month.months_in_year (years_before &y) &k)
      with | _ distributed end.
    leibniz &distributed in |- *.
    leibniz
      (Nat0.Fast.addition.associativity
        (years_before &y * Month.months_in_year) (&k * Month.months_in_year) (Month.convert.into.nat0.fast &m)),
      (Nat0.Fast.addition.commutativity (&k * Month.months_in_year) (Month.convert.into.nat0.fast &m)),
      <- (Nat0.Fast.addition.associativity
            (years_before &y * Month.months_in_year) (Month.convert.into.nat0.fast &m) (&k * Month.months_in_year))
      in |- *.
    quod idem est.
  }
  match (Nat0.Fast.division.uniqueness
          (years_before &y * Month.months_in_year + Month.convert.into.nat0.fast &m + &k * Month.months_in_year)
          Month.months_in_year (years_before &y + &k) (Month.convert.into.nat0.fast &m)
          (conjoin &balanced, &bounded))
    with | quotient remainder end.
  lemma same_year : year (add_years X k) = year (add_months X (k * Month.months_in_year)).
  {
    lemma facto
      : Nat0.Fast.successor (years_before y + k)
        = Nat0.Fast.successor
            ((years_before y * Month.months_in_year + Month.convert.into.nat0.fast m + k * Month.months_in_year)
              /. Month.months_in_year).
    {
      leibniz &quotient in |- *.
      quod idem est.
    }
    ipso facto.
  }
  lemma same_month : month (add_years X k) = month (add_months X (k * Month.months_in_year)).
  {
    lemma facto
      : m
        = match
            Month.convert.from.nat0.fast
              ((years_before y * Month.months_in_year + Month.convert.into.nat0.fast m + k * Month.months_in_year)
                %. Month.months_in_year)
          with
          | Some m' => m'
          | None    => Month.January
          end.
    {
      leibniz &remainder, (Month.conversion.bin0.retraction &m) in |- *.
      ipso (refl &m).
    }
    ipso facto.
  }
  lemma same_day : day (add_years X k) = day (add_months X (k * Month.months_in_year)).
  {
    lemma facto
      : Nat.Fast.min n (days_in_month (year (add_years X k)) (month (add_years X k)))
        = Nat.Fast.min n
            (days_in_month
              (year (add_months X (k * Month.months_in_year)))
              (month (add_months X (k * Month.months_in_year)))).
    {
      leibniz <- &same_year, <- &same_month in |- *.
      quod idem est.
    }
    ipso facto.
  }
  ipso (extensionality (add_years &X &k) (add_months &X (&k * Month.months_in_year))
          &same_year &same_month &same_day).
Qed.

End year. (* addition.year *)

End addition. (* addition *)

Module subtraction. (* subtraction *)

Module inversion. (* subtraction.inversion *)

(* subtraction.inversion.addition *)
Theorem addition : forall (x : Date) (k : Days), subtract_days (add_days x k) k = Some x.
Proof.
  intros x k.
  simpl subtract_days in |- *.
  leibniz (addition.specification &x &k) in |- *.
  lemma below : Nat0.Fast.less_than_or_equal_to k (day_number x + k) = true.
  {
    ipso (modus aequans (Ordered.order.reflection &k (day_number &x + &k)),
            (Nat0.Fast.addition.right.order.extensivity (day_number &x) &k)).
  }
  leibniz &below in |- *.
  lemma facto : Some (convert.from.day_number (Nat0.Fast.sub.saturating (day_number x + k) k)) = Some x.
  {
    leibniz
      (Nat0.Fast.subtraction.saturating.inversion.addition (day_number &x) &k),
      (number.section &x)
      in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

End inversion. (* subtraction.inversion *)

(* [subtract_days] takes the saturating difference only when [k] is at most
 * the day number, where adding [k] back restores it.
 *)
(* subtraction.specification *)
Theorem specification
  : forall (x : Date) (k : Days) (y : Date), subtract_days x k = Some y <-> add_days y k = x.
Proof.
  intros x k y.
  divide et impera.
  -
    simpl subtract_days in |- *.
    match (Nat0.Fast.less_than_or_equal_to &k (day_number &x)) with | | end |- c.
    +
      intro e.
      let proof same := Option.some.injectivity &e.
      leibniz <- &same in |- *.
      lemma below : k <= day_number x.
      {
        ipso (modus aequans (Ordered.order.reflection &k (day_number &x)), &c).
      }
      lemma facto
        : day_number (add_days (convert.from.day_number (Nat0.Fast.sub.saturating (day_number x) k)) k)
          = day_number x.
      {
        leibniz
          (addition.specification (convert.from.day_number (Nat0.Fast.sub.saturating (day_number &x) &k)) &k),
          (number.retraction (Nat0.Fast.sub.saturating (day_number &x) &k)),
          (Nat0.Fast.addition.commutativity (Nat0.Fast.sub.saturating (day_number &x) &k) &k)
          in |- *.
        ipso (Nat0.Fast.subtraction.saturating.specification &below).
      }
      ipso (number.injectivity &facto).
    +
      intro e.
      ex &e quodlibet.
  -
    intro e.
    leibniz <- &e in |- *.
    ipso (subtraction.inversion.addition &y &k).
Qed.

(* subtraction.failure *)
Theorem failure : forall (x : Date) (k : Days), subtract_days x k = None <-> day_number x < k.
Proof.
  intros x k.
  simpl subtract_days in |- *.
  match (Nat0.Fast.less_than_or_equal_to &k (day_number &x)) with | | end |- c.
  -
    lemma below : k <= day_number x.
    {
      ipso (modus aequans (Ordered.order.reflection &k (day_number &x)), &c).
    }
    divide et impera.
    +
      intro e.
      ex &e quodlibet.
    +
      intro h.
      match &below with | same | smaller end.
      *
        leibniz &same in &h.
        ex (Nat0.Fast.order.strict.irreflexivity (day_number &x) &h) quodlibet.
      *
        ex (Nat0.Fast.order.strict.irreflexivity &k (Nat0.Fast.order.strict.transitivity &smaller &h))
          quodlibet.
  -
    divide et impera.
    +
      intro e.
      match (Ordered.order.strict.trichotomy (day_number &x) &k) with | smaller | rest end.
      *
        ipso &smaller.
      *
        lemma reached : k <= day_number x.
        {
          match &rest with | same | greater end.
          - ipso (disjoin (symm &same), _).
          - ipso (disjoin _, &greater).
        }
        let proof t := modus aequans (Ordered.order.reflection &k (day_number &x)), &reached.
        leibniz &c in &t.
        ex &t quodlibet.
    +
      intro h.
      ipso (refl (@None Date)).
Qed.

End subtraction. (* subtraction *)

Module succession. (* succession *)

(* succession.specification *)
Theorem specification : forall (x : Date), day_number (next_day x) = day_number x + 1.
Proof.
  intro x.
  simpl next_day in |- *.
  ipso (addition.specification &x 1).
Qed.

(* succession.inversion *)
Theorem inversion : forall (x : Date) (y : Date), previous_day x = Some y <-> next_day y = x.
Proof.
  intros x y.
  simpl previous_day, next_day in |- *.
  ipso (subtraction.specification &x 1 &y).
Qed.

(* Only day number 0 has no day before it, and that is the first day of
 * year 1.
 *)
(* succession.origin *)
Theorem origin
  : forall (d : Date), previous_day d = None <-> (year d = 1 /\ d = first_day_of_year d).
Proof.
  intro d.
  simpl previous_day in |- *.
  divide et impera.
  -
    intro e.
    let proof below := modus aequans (subtraction.failure &d 1), &e.
    let proof zero := Nat0.Fast.order.discreteness (day_number &d) &below.
    lemma start : d = convert.from.day_number 0%nat0_fast.
    {
      leibniz <- &zero in |- *.
      symm in |- *.
      ipso (number.section &d).
    }
    leibniz &start in |- *.
    divide et impera.
    +
      ipso (refl 1).
    +
      lemma same
        : day_number (convert.from.day_number 0%nat0_fast)
          = day_number (first_day_of_year (convert.from.day_number 0%nat0_fast)).
      {
        leibniz
          (number.retraction 0%nat0_fast),
          (first.year.decomposition (convert.from.day_number 0%nat0_fast))
          in |- *.
        ipso (refl 0%nat0_fast).
      }
      ipso (number.injectivity &same).
  -
    intro h.
    match &h with | one same end.
    lemma below : day_number d < 1.
    {
      leibniz &same in |- *.
      leibniz (first.year.decomposition &d), &one in |- *.
      simpl Nat0.Fast.LessThan in |- *.
      exists Nat.Fast.Unity.
      ipso (refl (Nat0.Fast.Positive Nat.Fast.Unity)).
    }
    ipso (modus aequans (subtraction.failure &d 1), &below).
Qed.

End succession. (* succession *)

Module difference. (* difference *)

(* The days from [x] to [k] days later balance as [k] against none. *)
(* difference.specification *)
Theorem specification
  : forall (x : Date) (k : Days), days_between x (add_days x k) = Bin.Signed.convert.from.nat0.fast k.
Proof.
  intros x k.
  simpl days_between in |- *.
  leibniz (addition.specification &x &k) in |- *.
  lemma balanced : (day_number x + k) + 0%nat0_fast = k + day_number x.
  {
    match (Nat0.Fast.addition.identity (day_number &x + &k)) with | _ zero end.
    leibniz &zero, (Nat0.Fast.addition.commutativity (day_number &x) &k) in |- *.
    quod idem est.
  }
  leibniz (Bin.Signed.difference.invariance &balanced) in |- *.
  rm &balanced.
  match &k with | | p end; simpl in |- *; quod idem est.
Qed.

End difference. (* difference *)

Module unix. (* unix *)

(* unix.addition *)
Theorem addition
  : forall (d : Date) (k : Days), unix_day (add_days d k) = (unix_day d + k)%b_signed.
Proof.
  intros d k.
  simpl unix_day, days_between in |- *.
  leibniz (addition.specification &d &k) in |- *.
  leibniz <- (Bin.Signed.difference.identity &k) in |- *.
  leibniz
    (Bin.Signed.difference.additivity (day_number &d) (day_number unix_epoch) &k 0%nat0_fast)
    in |- *.
  match (Nat0.Fast.addition.identity (day_number unix_epoch)) with | _ vanishing end.
  leibniz &vanishing in |- *.
  quod idem est.
Qed.

(* Adding the epoch's day number back to the Unix day gives the day number,
 * which [Bin.Signed.convert.into.nat0.fast] keeps.
 *)
(* unix.section *)
Theorem section : forall (d : Date), convert.from.unix_day (unix_day d) = Some d.
Proof.
  intro d.
  lemma shifted : (unix_day d + day_number unix_epoch)%b_signed = day_number d.
  {
    simpl unix_day, days_between in |- *.
    leibniz <- (Bin.Signed.difference.identity (day_number unix_epoch)) in |- *.
    leibniz
      (Bin.Signed.difference.additivity
        (day_number &d) (day_number unix_epoch) (day_number unix_epoch) 0%nat0_fast)
      in |- *.
    match (Nat0.Fast.addition.identity (day_number unix_epoch)) with | _ vanishing end.
    leibniz &vanishing in |- *.
    match (Nat0.Fast.addition.identity (day_number &d + day_number unix_epoch)) with | _ balanced end.
    leibniz (Bin.Signed.difference.invariance &balanced) in |- *.
    ipso (Bin.Signed.difference.identity (day_number &d)).
  }
  simpl convert.from.unix_day in |- *.
  leibniz &shifted, (Bin.Signed.narrowing.nat0.fast.retraction (day_number &d)) in |- *.
  lemma facto : Some (convert.from.day_number (day_number d)) = Some d.
  {
    leibniz (number.section &d) in |- *.
    quod idem est.
  }
  ipso facto.
Qed.

(* A Unix day with a date gives back the day number of that date, and the
 * epoch's day number added and taken away again cancels.
 *)
(* unix.specification *)
Theorem specification
  : forall (u : Bin.Signed) (d : Date), convert.from.unix_day u = Some d <-> unix_day d = u.
Proof.
  intros u d.
  divide et impera.
  -
    simpl convert.from.unix_day in |- *.
    match (Bin.Signed.convert.into.nat0.fast (&u + day_number unix_epoch)%b_signed) with | | n end |- e.
    +
      intro h.
      simpl in &h.
      ex &h quodlibet.
    +
      intro h.
      let proof same := Option.some.injectivity &h.
      leibniz <- &same in |- *.
      lemma facto
        : unix_day (convert.from.day_number n) = (n + (- day_number unix_epoch))%b_signed.
      {
        simpl unix_day, days_between in |- *.
        leibniz (number.retraction &n) in |- *.
        leibniz
          <- (Bin.Signed.difference.identity &n),
          <- (Bin.Signed.difference.negation (day_number unix_epoch))
          in |- *.
        leibniz (Bin.Signed.difference.additivity &n 0%nat0_fast 0%nat0_fast (day_number unix_epoch)) in |- *.
        match (Nat0.Fast.addition.identity &n) with | _ right_zero end.
        match (Nat0.Fast.addition.identity (day_number unix_epoch)) with | left_zero _ end.
        leibniz &right_zero, &left_zero in |- *.
        quod idem est.
      }
      leibniz &facto in |- *.
      modus aequans
        (Bin.Signed.narrowing.nat0.fast.specification (&u + day_number unix_epoch)%b_signed &n), &e
        |- g.
      leibniz <- &g in |- *.
      leibniz
        (Bin.Signed.addition.associativity
          &u (Bin.Signed.convert.from.nat0.fast (day_number unix_epoch))
          (Bin.Signed.negate (Bin.Signed.convert.from.nat0.fast (day_number unix_epoch)))),
        (Bin.Signed.addition.right.inverse (Bin.Signed.convert.from.nat0.fast (day_number unix_epoch))),
        (Bin.Signed.addition.right.identity &u)
        in |- *.
      quod idem est.
  -
    intro e.
    leibniz <- &e in |- *.
    ipso (unix.section &d).
Qed.

End unix. (* unix *)

Module order. (* order *)

Module strict. (* order.strict *)

(* order.strict.transitivity *)
Theorem transitivity
  : forall {x1 : Date} {x2 : Date} {x3 : Date},
      (x1 < x2)%date -> (x2 < x3)%date -> (x1 < x3)%date.
Proof.
  intros x1 x2 x3 h1 h2.
  let proof n1 := modus aequans (number.order &x1 &x2), &h1.
  let proof n2 := modus aequans (number.order &x2 &x3), &h2.
  ipso (modus aequans (number.order &x1 &x3), (Nat0.Fast.order.strict.transitivity &n1 &n2)).
Qed.

End strict. (* order.strict *)

End order. (* order *)

Module comparison. (* comparison *)

(* comparison.specification *)
Theorem specification
  : forall (x1 : Date) (x2 : Date),
      (compare x1 x2 = Comparison.Less <-> (x1 < x2)%date)
      /\ (compare x1 x2 = Comparison.Equal <-> x1 = x2).
Proof.
  intros x1 x2.
  divide et impera.
  - simpl LessThan in |- *.
    divide et impera.
    + intro c.
      ipso &c.
    + intro c.
      ipso &c.
  - divide et impera.
    + ipso (separation &x1 &x2).
    + intro e.
      leibniz &e, (number.comparison &x2 &x2) in |- *.
      ipso (@Ordered.comparison.reflexivity _ Nat0.Fast.compare Nat0.Fast.LessThan _
              (day_number &x2)).
Qed.

End comparison. (* comparison *)

Instance Date_ordered
  : Ordered compare LessThan :=
  {| Ordered.transitivity := @order.strict.transitivity
   ; Ordered.specification := comparison.specification
   ; Ordered.antisymmetry := antisymmetry |}.

End Date. (* Date *)

Abbreviation Date := Date.T.

Export (notations) Date.

Existing Instance Date.Date_ordered.
