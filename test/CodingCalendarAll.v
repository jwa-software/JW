(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Coding.Calendar.All.

Local Open Scope jw_nat_fast_decimal_scope.

Definition coding_calendar_all_delivers_month
  : Month
  := Month.January.

Definition coding_calendar_all_delivers_month_conversion_nat_fast_retraction
  : forall (m : Month), Month.convert.from.nat.fast (Month.convert.into.nat.fast m) = Some m
  := Month.conversion.nat.fast.retraction.

Definition coding_calendar_all_delivers_month_conversion_nat_fast_specification
  : forall (n : Nat.Fast) (m : Month), Month.convert.from.nat.fast n = Some m <-> Month.convert.into.nat.fast m = n
  := Month.conversion.nat.fast.specification.

Definition coding_calendar_all_delivers_month_conversion_nat0_fast_retraction
  : forall (m : Month), Month.convert.from.nat0.fast (Month.convert.into.nat0.fast m) = Some m
  := Month.conversion.nat0.fast.retraction.

Definition coding_calendar_all_delivers_month_conversion_nat0_fast_specification
  : forall (k : Nat0.Fast) (m : Month), Month.convert.from.nat0.fast k = Some m <-> Month.convert.into.nat0.fast m = k
  := Month.conversion.nat0.fast.specification.

Definition coding_calendar_all_delivers_month_succession_forward_inverse
  : forall (m : Month), Month.prev (Month.next m) = m
  := Month.succession.forward.inverse.

Definition coding_calendar_all_delivers_month_succession_backward_inverse
  : forall (m : Month), Month.next (Month.prev m) = m
  := Month.succession.backward.inverse.

Definition coding_calendar_all_delivers_month_ordered
  : Ordered Month.compare Month.LessThan
  := _.

Definition coding_calendar_all_computes_month_convert_into_nat_fast
  : Month.convert.into.nat.fast Month.December = 12
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_month_convert_from_nat_fast
  : Month.convert.from.nat.fast 9 = Some Month.September
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_month_convert_from_nat_fast_refusal
  : Month.convert.from.nat.fast 13 = None
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_month_convert_into_nat0_fast
  : Month.convert.into.nat0.fast Month.December = 11%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_month_convert_from_nat0_fast
  : Month.convert.from.nat0.fast 0%nat0_fast_decimal = Some Month.January
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_month_convert_from_nat0_fast_refusal
  : Month.convert.from.nat0.fast 12%nat0_fast_decimal = None
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_month_next
  : Month.next Month.December = Month.January
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_month_prev
  : Month.prev Month.January = Month.December
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_month_compare
  : Month.compare Month.March Month.October = Comparison.Less
  := Identity.reflexivity _.

Definition coding_calendar_all_delivers_weekday
  : Weekday
  := Weekday.Monday.

Definition coding_calendar_all_delivers_weekday_conversion_nat_fast_retraction
  : forall (w : Weekday), Weekday.convert.from.nat.fast (Weekday.convert.into.nat.fast w) = Some w
  := Weekday.conversion.nat.fast.retraction.

Definition coding_calendar_all_delivers_weekday_conversion_nat_fast_specification
  : forall (n : Nat.Fast) (w : Weekday), Weekday.convert.from.nat.fast n = Some w <-> Weekday.convert.into.nat.fast w = n
  := Weekday.conversion.nat.fast.specification.

Definition coding_calendar_all_delivers_weekday_conversion_nat0_fast_retraction
  : forall (w : Weekday), Weekday.convert.from.nat0.fast (Weekday.convert.into.nat0.fast w) = Some w
  := Weekday.conversion.nat0.fast.retraction.

Definition coding_calendar_all_delivers_weekday_conversion_nat0_fast_specification
  : forall (k : Nat0.Fast) (w : Weekday), Weekday.convert.from.nat0.fast k = Some w <-> Weekday.convert.into.nat0.fast w = k
  := Weekday.conversion.nat0.fast.specification.

Definition coding_calendar_all_delivers_weekday_succession_forward_inverse
  : forall (w : Weekday), Weekday.prev (Weekday.next w) = w
  := Weekday.succession.forward.inverse.

Definition coding_calendar_all_delivers_weekday_succession_backward_inverse
  : forall (w : Weekday), Weekday.next (Weekday.prev w) = w
  := Weekday.succession.backward.inverse.

Definition coding_calendar_all_computes_weekday_convert_into_nat_fast
  : Weekday.convert.into.nat.fast Weekday.Sunday = 7
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_weekday_convert_from_nat_fast_refusal
  : Weekday.convert.from.nat.fast 8 = None
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_weekday_convert_into_nat0_fast
  : Weekday.convert.into.nat0.fast Weekday.Sunday = 6%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_weekday_convert_from_nat0_fast_refusal
  : Weekday.convert.from.nat0.fast 7%nat0_fast_decimal = None
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_weekday_next
  : Weekday.next Weekday.Sunday = Weekday.Monday
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_weekday_prev
  : Weekday.prev Weekday.Monday = Weekday.Sunday
  := Identity.reflexivity _.

Definition coding_calendar_all_delivers_date
  : Date
  := Date.introduction 2024 Month.February 29 I.

Definition coding_calendar_all_computes_date_leap_1900
  : Date.test.leap 1900 = false
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_leap_2000
  : Date.test.leap 2000 = true
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_leap_2023
  : Date.test.leap 2023 = false
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_leap_2024
  : Date.test.leap 2024 = true
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_days_in_year_common
  : Date.days.in'.year.common = 365
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_days_in_quadrennium
  : Date.days.in'.quadrennium = 1461
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_days_in_century
  : Date.days.in'.century = 36524
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_days_in_quadricentennium
  : Date.days.in'.quadricentennium = 146097
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_day_number_0001_01_01
  : Date.day.number (Date.introduction 1 Month.January 1 I) = 0%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_day_number_0004_12_31
  : Date.day.number (Date.introduction 4 Month.December 31 I) = 1460%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_day_number_0100_12_31
  : Date.day.number (Date.introduction 100 Month.December 31 I) = 36523%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_day_number_0400_12_31
  : Date.day.number (Date.introduction 400 Month.December 31 I) = 146096%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_day_number_1970_01_01
  : Date.day.number (Date.introduction 1970 Month.January 1 I) = 719162%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_day_number_2000_01_01
  : Date.day.number (Date.introduction 2000 Month.January 1 I) = 730119%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_day_number_2024_02_29
  : Date.day.number (Date.introduction 2024 Month.February 29 I) = 738944%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_day_number_9999_12_31
  : Date.day.number (Date.introduction 9999 Month.December 31 I) = 3652058%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_days_before_year_2001
  : Date.days.before.year 2001 = 730485%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_days_before_year_10000
  : Date.days.before.year 10000 = 3652059%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_day_of_year_2024_12_31
  : Date.day.of'.year (Date.introduction 2024 Month.December 31 I) = 366
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_make
  : Date.make 2024 Month.February 29 = Some (Date.introduction 2024 Month.February 29 I)
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_make_refusal_2023_02_29
  : Date.make 2023 Month.February 29 = None
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_make_refusal_1900_02_29
  : Date.make 1900 Month.February 29 = None
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_make_refusal_2024_04_31
  : Date.make 2024 Month.April 31 = None
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_compare
  : Date.compare
      (Date.introduction 1970 Month.January 1 I) (Date.introduction 2000 Month.January 1 I)
    = Comparison.Less
  := Identity.reflexivity _.

Definition coding_calendar_all_delivers_date_leap_periodicity
  : forall (y : Nat.Fast), Date.test.leap (y + 400%nat_fast_decimal)%nat_fast = Date.test.leap y
  := Date.leap.periodicity.

Definition coding_calendar_all_delivers_date_months_length_boundedness
  : forall (y : Nat.Fast) (m : Month),
      (28%nat_fast_decimal <= Date.days.in'.month y m
        /\ Date.days.in'.month y m <= 31%nat_fast_decimal)%nat_fast
  := Date.months.length.boundedness.

Definition coding_calendar_all_delivers_date_months_succession
  : forall (y : Nat.Fast) (m : Month),
      ~ (m = Month.December)
      -> Date.days.before.month y (Month.next m)
        = (Date.days.before.month y m + Date.days.in'.month y m)%nat0_fast
  := Date.months.succession.

Definition coding_calendar_all_delivers_date_months_completion
  : forall (y : Nat.Fast),
      (Date.days.before.month y Month.December + 31%nat_fast_decimal)%nat0_fast
      = Date.days.in'.year y
  := Date.months.completion.

Definition coding_calendar_all_delivers_date_months_boundedness
  : forall (y : Nat.Fast) (m : Month),
      (Date.days.before.month y m + Date.days.in'.month y m <= Date.days.in'.year y)%nat0_fast
  := Date.months.boundedness.

Definition coding_calendar_all_delivers_date_year_length_dichotomy
  : forall (y : Nat.Fast), Date.days.in'.year y = 365 \/ Date.days.in'.year y = 366
  := Date.year.length.dichotomy.

Definition coding_calendar_all_delivers_date_year_length_specification
  : forall (y : Nat.Fast), Date.days.in'.year y = 366 <-> Date.test.leap y = true
  := Date.year.length.specification.

Definition coding_calendar_all_delivers_date_ordinal_decomposition
  : forall (x : Date),
      (Date.day.of'.year x : Nat0.Fast)
      = (Date.days.before.month (Date.year x) (Date.month x) + Date.day x)%nat0_fast
  := Date.ordinal.decomposition.

Definition coding_calendar_all_delivers_date_ordinal_boundedness
  : forall (x : Date), (Date.day.of'.year x <= Date.days.in'.year (Date.year x))%nat0_fast
  := Date.ordinal.boundedness.

Definition coding_calendar_all_delivers_date_year_antecedence_translation
  : forall (y : Nat.Fast) (k : Nat.Fast),
      Date.years.before (y + k)%nat_fast = (Date.years.before y + k)%nat0_fast
  := Date.year.antecedence.translation.

Definition coding_calendar_all_delivers_date_year_periodicity
  : forall (y : Nat.Fast),
      Date.days.before.year (y + 400%nat_fast_decimal)%nat_fast
      = (Date.days.before.year y + Date.days.in'.quadricentennium)%nat0_fast
  := Date.year.periodicity.

Definition coding_calendar_all_delivers_date_year_antecedence_restoration
  : forall (y : Nat.Fast), (Date.years.before y + 1%nat_fast_decimal)%nat0_fast = y
  := Date.year.antecedence.restoration.

Definition coding_calendar_all_delivers_date_year_succession
  : forall (y : Nat.Fast),
      Date.days.before.year (y + 1)%nat_fast
      = (Date.days.before.year y + Date.days.in'.year y)%nat0_fast
  := Date.year.succession.

Definition coding_calendar_all_delivers_date_year_monotonicity
  : forall (y : Nat.Fast) (k : Nat.Fast),
      (Date.days.before.year y + Date.days.in'.year y
        <= Date.days.before.year (y + k)%nat_fast)%nat0_fast
  := Date.year.monotonicity.

Definition coding_calendar_all_delivers_date_months_monotonicity
  : forall (y : Nat.Fast) (m1 : Month) (m2 : Month),
      Month.compare m1 m2 = Comparison.Less
      -> (Date.days.before.month y m1 + Date.days.in'.month y m1
          <= Date.days.before.month y m2)%nat0_fast
  := Date.months.monotonicity.

Definition coding_calendar_all_delivers_date_validity_boundedness
  : forall (x : Date),
      (Date.day x <= Date.days.in'.month (Date.year x) (Date.month x))%nat0_fast
  := Date.validity.boundedness.

Definition coding_calendar_all_delivers_date_antisymmetry
  : forall (x1 : Date) (x2 : Date),
      Date.compare x1 x2 = Comparison.transpose (Date.compare x2 x1)
  := Date.antisymmetry.

Definition coding_calendar_all_delivers_date_separation
  : forall (x1 : Date) (x2 : Date), Date.compare x1 x2 = Comparison.Equal -> x1 = x2
  := Date.separation.

Definition coding_calendar_all_delivers_date_number_decomposition
  : forall (x : Date),
      (Date.day.number x + 1%nat_fast_decimal)%nat0_fast
      = (Date.days.before.year (Date.year x) + Date.day.of'.year x)%nat0_fast
  := Date.number.decomposition.

Definition coding_calendar_all_delivers_date_number_comparison
  : forall (x1 : Date) (x2 : Date),
      Date.compare x1 x2 = Nat0.Fast.compare (Date.day.number x1) (Date.day.number x2)
  := Date.number.comparison.

Definition coding_calendar_all_delivers_date_number_order
  : forall (x1 : Date) (x2 : Date),
      (x1 < x2)%date <-> (Date.day.number x1 < Date.day.number x2)%nat0_fast
  := Date.number.order.

Definition coding_calendar_all_delivers_date_number_injectivity
  : forall (x1 : Date) (x2 : Date), Date.day.number x1 = Date.day.number x2 -> x1 = x2
  := @Date.number.injectivity.

Definition coding_calendar_all_delivers_date_ordered
  : Ordered Date.compare Date.LessThan
  := _.

Definition coding_calendar_all_delivers_date_calendar_boundedness
  : forall (y : Nat.Fast) (days : Nat0.Fast),
      (days < Date.days.in'.year y)%nat0_fast
      -> (Date.days.before.month y (Date.month.after.days y days) <= days)%nat0_fast
        /\ (days
            < Date.days.before.month y (Date.month.after.days y days)
              + Date.days.in'.month y (Date.month.after.days y days))%nat0_fast
  := Date.calendar.boundedness.

Definition coding_calendar_all_delivers_date_calendar_validity
  : forall (y : Nat.Fast) (days : Nat0.Fast),
      (days < Date.days.in'.year y)%nat0_fast
      -> Assert
          (Date.test.valid y (Date.month.after.days y days) (Date.day.after.days y days))
  := Date.calendar.validity.

Definition coding_calendar_all_delivers_date_calendar_ordinal_validity
  : forall (y : Nat.Fast) (d : Nat.Fast),
      Assert (Ordered.less_than_or_equal_to Nat.Fast.compare d (Date.days.in'.year y))
      -> Assert
          (Date.test.valid y
              (Date.month.after.days y (Nat0.Fast.sub.saturating d 1))
              (Date.day.after.days y (Nat0.Fast.sub.saturating d 1)))
  := Date.calendar.ordinal.validity.

Definition coding_calendar_all_delivers_date_calendar_inversion
  : forall (y : Nat.Fast) (m : Month) (d : Nat.Fast),
      Assert (Date.test.valid y m d)
      -> Date.calendar y
          (Date.days.before.month y m + Nat0.Fast.sub.saturating d 1)%nat0_fast
        = (m, d)%prod
  := Date.calendar.inversion.

Definition coding_calendar_all_delivers_date_calendar_reconstruction
  : forall (y : Nat.Fast) (days : Nat0.Fast),
      (days < Date.days.in'.year y)%nat0_fast
      -> (Date.days.before.month y (Date.month.after.days y days)
            + Nat0.Fast.sub.saturating (Date.day.after.days y days) 1)%nat0_fast
        = days
  := Date.calendar.reconstruction.

Definition coding_calendar_all_delivers_date_division_year_boundedness
  : forall (n : Nat0.Fast),
      (Product.second (Date.div.year n)
        < Date.days.in'.year (Nat0.Fast.successor (Product.first (Date.div.year n))))%nat0_fast
  := Date.division.year.boundedness.

Definition coding_calendar_all_delivers_date_division_year_reconstruction
  : forall (n : Nat0.Fast),
      (Date.days.before.year (Nat0.Fast.successor (Product.first (Date.div.year n)))
        + Product.second (Date.div.year n))%nat0_fast
      = n
  := Date.division.year.reconstruction.

Definition coding_calendar_all_delivers_date_ordinal_section
  : forall (x : Date), Date.convert.from.ordinal (Date.year x) (Date.day.of'.year x) = Some x
  := Date.ordinal.section.

Definition coding_calendar_all_delivers_date_number_retraction
  : forall (n : Nat0.Fast), Date.day.number (Date.convert.from.days n) = n
  := Date.number.retraction.

Definition coding_calendar_all_delivers_date_number_section
  : forall (x : Date), Date.convert.from.days (Date.day.number x) = x
  := Date.number.section.

Definition coding_calendar_all_delivers_date_weekdays_totality
  : forall (n : Nat0.Fast), ~ (Weekday.convert.from.nat0.fast (Nat0.Fast.modulo n Weekday.days.in'.week) = None)
  := Date.weekdays.totality.

Definition coding_calendar_all_delivers_date_weekdays_succession
  : forall (n : Nat0.Fast),
      Date.weekday.of'.day.number (n + 1%nat_fast_decimal)%nat0_fast
      = Weekday.next (Date.weekday.of'.day.number n)
  := Date.weekdays.succession.

Definition coding_calendar_all_delivers_date_weekdays_periodicity
  : forall (n : Nat0.Fast),
      Date.weekday.of'.day.number (n + Weekday.days.in'.week)%nat0_fast = Date.weekday.of'.day.number n
  := Date.weekdays.periodicity.

Definition coding_calendar_all_delivers_date_weekdays_quadricentennium_periodicity
  : forall (n : Nat0.Fast),
      Date.weekday.of'.day.number (n + Date.days.in'.quadricentennium)%nat0_fast
      = Date.weekday.of'.day.number n
  := Date.weekdays.quadricentennium.periodicity.

Definition coding_calendar_all_computes_date_convert_from_days_0
  : Date.compare (Date.convert.from.days 0%nat0_fast_decimal) (Date.introduction 1 Month.January 1 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_convert_from_days_1460
  : Date.compare (Date.convert.from.days 1460%nat0_fast_decimal) (Date.introduction 4 Month.December 31 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_convert_from_days_36523
  : Date.compare
      (Date.convert.from.days 36523%nat0_fast_decimal) (Date.introduction 100 Month.December 31 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_convert_from_days_146096
  : Date.compare
      (Date.convert.from.days 146096%nat0_fast_decimal) (Date.introduction 400 Month.December 31 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_convert_from_days_738944
  : Date.compare
      (Date.convert.from.days 738944%nat0_fast_decimal) (Date.introduction 2024 Month.February 29 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_convert_from_days_739940
  : Date.compare
      (Date.convert.from.days 739940%nat0_fast_decimal) (Date.introduction 2026 Month.November 21 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_convert_from_days_3652058
  : Date.compare
      (Date.convert.from.days 3652058%nat0_fast_decimal) (Date.introduction 9999 Month.December 31 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_convert_from_ordinal_2024_60
  : Option.map Date.day.number (Date.convert.from.ordinal 2024 60) = Some 738944%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_convert_from_ordinal_2024_366
  : Option.map Date.day.number (Date.convert.from.ordinal 2024 366) = Some 739250%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_convert_from_ordinal_refusal_2023_366
  : Option.map Date.day.number (Date.convert.from.ordinal 2023 366) = None
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_weekday_0001_01_01
  : Date.weekday (Date.introduction 1 Month.January 1 I) = Weekday.Monday
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_weekday_0400_12_31
  : Date.weekday (Date.introduction 400 Month.December 31 I) = Weekday.Sunday
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_weekday_1970_01_01
  : Date.weekday (Date.introduction 1970 Month.January 1 I) = Weekday.Thursday
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_weekday_2000_01_01
  : Date.weekday (Date.introduction 2000 Month.January 1 I) = Weekday.Saturday
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_weekday_2026_11_21
  : Date.weekday (Date.introduction 2026 Month.November 21 I) = Weekday.Saturday
  := Identity.reflexivity _.

Definition coding_calendar_all_delivers_date_extensionality
  : forall (x1 : Date) (x2 : Date),
      Date.year x1 = Date.year x2 -> Date.month x1 = Date.month x2 -> Date.day x1 = Date.day x2
      -> x1 = x2
  := Date.extensionality.

Definition coding_calendar_all_delivers_date_year_antecedence_section
  : forall (y : Nat.Fast), Nat0.Fast.successor (Date.years.before y) = y
  := Date.year.antecedence.section.

Definition coding_calendar_all_delivers_date_months_validity_minimum
  : forall (y : Nat.Fast) (m : Month), Assert (Date.test.valid y m 1)
  := Date.months.validity.minimum.

Definition coding_calendar_all_delivers_date_months_validity_maximum
  : forall (y : Nat.Fast) (m : Month), Assert (Date.test.valid y m (Date.days.in'.month y m))
  := Date.months.validity.maximum.

Definition coding_calendar_all_delivers_date_months_validity_clamping
  : forall (y : Nat.Fast) (m : Month) (n : Nat.Fast),
      Assert (Date.test.valid y m (Nat.Fast.min n (Date.days.in'.month y m)))
  := Date.months.validity.clamping.

Definition coding_calendar_all_delivers_date_months_totality
  : forall (n : Nat0.Fast), ~ (Month.convert.from.nat0.fast (n %. Month.months.in'.year)%nat0_fast = None)
  := Date.months.totality.

Definition coding_calendar_all_delivers_date_first_month_specification
  : forall (d : Date),
      Date.year (Date.month's.first.day d) = Date.year d
      /\ Date.month (Date.month's.first.day d) = Date.month d
      /\ Date.day (Date.month's.first.day d) = 1
  := Date.first.month.specification.

Definition coding_calendar_all_delivers_date_first_month_decomposition
  : forall (d : Date),
      Date.day.number (Date.month's.first.day d)
      = (Date.days.before.year (Date.year d) + Date.days.before.month (Date.year d) (Date.month d))%nat0_fast
  := Date.first.month.decomposition.

Definition coding_calendar_all_delivers_date_first_month_order
  : forall (d : Date), (Date.day.number (Date.month's.first.day d) <= Date.day.number d)%nat0_fast
  := Date.first.month.order.

Definition coding_calendar_all_delivers_date_first_year_specification
  : forall (d : Date),
      Date.year (Date.year's.first.day d) = Date.year d
      /\ Date.month (Date.year's.first.day d) = Month.January
      /\ Date.day (Date.year's.first.day d) = 1
  := Date.first.year.specification.

Definition coding_calendar_all_delivers_date_first_year_decomposition
  : forall (d : Date), Date.day.number (Date.year's.first.day d) = Date.days.before.year (Date.year d)
  := Date.first.year.decomposition.

Definition coding_calendar_all_delivers_date_first_year_order
  : forall (d : Date), (Date.day.number (Date.year's.first.day d) <= Date.day.number d)%nat0_fast
  := Date.first.year.order.

Definition coding_calendar_all_delivers_date_last_month_specification
  : forall (d : Date),
      Date.year (Date.month's.last.day d) = Date.year d
      /\ Date.month (Date.month's.last.day d) = Date.month d
      /\ Date.day (Date.month's.last.day d) = Date.days.in'.month (Date.year d) (Date.month d)
  := Date.last.month.specification.

Definition coding_calendar_all_delivers_date_last_month_decomposition
  : forall (d : Date),
      (Date.day.number (Date.month's.last.day d) + 1
        = Date.days.before.year (Date.year d)
          + (Date.days.before.month (Date.year d) (Date.month d)
            + Date.days.in'.month (Date.year d) (Date.month d)))%nat0_fast
  := Date.last.month.decomposition.

Definition coding_calendar_all_delivers_date_last_month_order
  : forall (d : Date), (Date.day.number d <= Date.day.number (Date.month's.last.day d))%nat0_fast
  := Date.last.month.order.

Definition coding_calendar_all_delivers_date_last_year_specification
  : forall (d : Date),
      Date.year (Date.year's.last.day d) = Date.year d
      /\ Date.month (Date.year's.last.day d) = Month.December
      /\ Date.day (Date.year's.last.day d) = 31
  := Date.last.year.specification.

Definition coding_calendar_all_delivers_date_last_year_decomposition
  : forall (d : Date),
      (Date.day.number (Date.year's.last.day d) + 1
        = Date.days.before.year (Date.year d) + Date.days.in'.year (Date.year d))%nat0_fast
  := Date.last.year.decomposition.

Definition coding_calendar_all_delivers_date_last_year_order
  : forall (d : Date), (Date.day.number d <= Date.day.number (Date.year's.last.day d))%nat0_fast
  := Date.last.year.order.

Definition coding_calendar_all_delivers_date_addition_days_specification
  : forall (x : Date) (k : Nat0.Fast),
      Date.day.number (Date.add.days x k) = (Date.day.number x + k)%nat0_fast
  := Date.addition.days.specification.

Definition coding_calendar_all_delivers_date_addition_days_identity
  : forall (x : Date), Date.add.days x 0%nat0_fast = x
  := Date.addition.days.identity.

Definition coding_calendar_all_delivers_date_addition_days_associativity
  : forall (x : Date) (k : Nat0.Fast) (l : Nat0.Fast),
      Date.add.days (Date.add.days x k) l = Date.add.days x (k + l)%nat0_fast
  := Date.addition.days.associativity.

Definition coding_calendar_all_delivers_date_addition_months_specification
  : forall (d : Date) (k : Nat0.Fast),
      Date.month.number (Date.add.months d k) = (Date.month.number d + k)%nat0_fast
      /\ Date.day (Date.add.months d k)
        = Nat.Fast.min (Date.day d)
            (Date.days.in'.month (Date.year (Date.add.months d k)) (Date.month (Date.add.months d k)))
  := Date.addition.months.specification.

Definition coding_calendar_all_delivers_date_addition_months_preservation
  : forall (d : Date) (k : Nat0.Fast),
      (Date.day d
        <= Date.days.in'.month (Date.year (Date.add.months d k))
          (Date.month (Date.add.months d k)))%nat_fast
      -> Date.day (Date.add.months d k) = Date.day d
  := Date.addition.months.preservation.

Definition coding_calendar_all_delivers_date_addition_months_identity
  : forall (d : Date), Date.add.months d 0%nat0_fast = d
  := Date.addition.months.identity.

Definition coding_calendar_all_delivers_date_addition_years_specification
  : forall (d : Date) (k : Nat0.Fast),
      (Date.year (Date.add.years d k) : Nat0.Fast) = (Date.year d + k)%nat0_fast
      /\ Date.month (Date.add.years d k) = Date.month d
      /\ Date.day (Date.add.years d k)
        = Nat.Fast.min (Date.day d) (Date.days.in'.month (Date.year (Date.add.years d k)) (Date.month d))
  := Date.addition.years.specification.

Definition coding_calendar_all_delivers_date_addition_years_preservation
  : forall (d : Date) (k : Nat0.Fast),
      (Date.day d <= Date.days.in'.month (Date.year (Date.add.years d k)) (Date.month d))%nat_fast
      -> Date.day (Date.add.years d k) = Date.day d
  := Date.addition.years.preservation.

Definition coding_calendar_all_delivers_date_addition_years_identity
  : forall (d : Date), Date.add.years d 0%nat0_fast = d
  := Date.addition.years.identity.

Definition coding_calendar_all_delivers_date_addition_years_reduction
  : forall (d : Date) (k : Nat0.Fast),
      Date.add.years d k = Date.add.months d (k * Month.months.in'.year)%nat0_fast
  := Date.addition.years.reduction.

Definition coding_calendar_all_delivers_date_subtraction_inversion_addition
  : forall (x : Date) (k : Nat0.Fast), Date.sub.days (Date.add.days x k) k = Some x
  := Date.subtraction.inversion.addition.

Definition coding_calendar_all_delivers_date_subtraction_specification
  : forall (x : Date) (k : Nat0.Fast) (y : Date),
      Date.sub.days x k = Some y <-> Date.add.days y k = x
  := Date.subtraction.specification.

Definition coding_calendar_all_delivers_date_subtraction_failure
  : forall (x : Date) (k : Nat0.Fast),
      Date.sub.days x k = None <-> (Date.day.number x < k)%nat0_fast
  := Date.subtraction.failure.

Definition coding_calendar_all_delivers_date_succession_specification
  : forall (x : Date), Date.day.number (Date.next.day x) = (Date.day.number x + 1)%nat0_fast
  := Date.succession.specification.

Definition coding_calendar_all_delivers_date_succession_inversion
  : forall (x : Date) (y : Date), Date.previous.day x = Some y <-> Date.next.day y = x
  := Date.succession.inversion.

Definition coding_calendar_all_delivers_date_succession_origin
  : forall (d : Date),
      Date.previous.day d = None <-> (Date.year d = 1 /\ d = Date.year's.first.day d)
  := Date.succession.origin.

Definition coding_calendar_all_delivers_date_difference_specification
  : forall (x : Date) (k : Nat0.Fast), Date.between.days x (Date.add.days x k) = k
  := Date.difference.specification.

Definition coding_calendar_all_delivers_date_unix_addition
  : forall (d : Date) (k : Nat0.Fast),
      Date.convert.into.unix.day (Date.add.days d k) = (Date.convert.into.unix.day d + k)%b_signed
  := Date.unix.addition.

Definition coding_calendar_all_delivers_date_unix_section
  : forall (d : Date), Date.convert.from.unix.day (Date.convert.into.unix.day d) = Some d
  := Date.unix.section.

Definition coding_calendar_all_delivers_date_unix_specification
  : forall (u : Bin.Signed) (d : Date), Date.convert.from.unix.day u = Some d <-> Date.convert.into.unix.day d = u
  := Date.unix.specification.

Definition coding_calendar_all_computes_date_less_than_or_equal_to
  : (Date.introduction 1970 Month.January 1 I <= Date.introduction 2000 Month.January 1 I)%date
  := Disjunction.introduction_right (Identity.reflexivity _).

Definition coding_calendar_all_computes_date_next_day_2023_12_31
  : Date.compare
      (Date.next.day (Date.introduction 2023 Month.December 31 I))
      (Date.introduction 2024 Month.January 1 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_add_days_2024_02_28
  : Date.compare
      (Date.add.days (Date.introduction 2024 Month.February 28 I) 1%nat0_fast_decimal)
      (Date.introduction 2024 Month.February 29 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_sub_days_2024_03_01
  : Option.map Date.day.number
      (Date.sub.days (Date.introduction 2024 Month.March 1 I) 1%nat0_fast_decimal)
    = Some 738944%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_previous_day_refusal_0001_01_01
  : Date.previous.day (Date.introduction 1 Month.January 1 I) = None
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_between_days_2000_01_01_2024_02_29
  : Date.between.days
      (Date.introduction 2000 Month.January 1 I) (Date.introduction 2024 Month.February 29 I)
    = 8825%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_between_days_2024_02_29_2000_01_01
  : Date.between.days
      (Date.introduction 2024 Month.February 29 I) (Date.introduction 2000 Month.January 1 I)
    = (- 8825%nat0_fast_decimal)%b_signed
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_months_first_day_2024_07_15
  : Date.compare
      (Date.month's.first.day (Date.introduction 2024 Month.July 15 I))
      (Date.introduction 2024 Month.July 1 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_months_last_day_2024_02_10
  : Date.compare
      (Date.month's.last.day (Date.introduction 2024 Month.February 10 I))
      (Date.introduction 2024 Month.February 29 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_months_last_day_2023_02_10
  : Date.compare
      (Date.month's.last.day (Date.introduction 2023 Month.February 10 I))
      (Date.introduction 2023 Month.February 28 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_years_first_day_2024_07_15
  : Date.compare
      (Date.year's.first.day (Date.introduction 2024 Month.July 15 I))
      (Date.introduction 2024 Month.January 1 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_years_last_day_2024_07_15
  : Date.compare
      (Date.year's.last.day (Date.introduction 2024 Month.July 15 I))
      (Date.introduction 2024 Month.December 31 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_month_number_2024_03_15
  : Date.month.number (Date.introduction 2024 Month.March 15 I) = 24278%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_add_months_2024_01_31
  : Date.compare
      (Date.add.months (Date.introduction 2024 Month.January 31 I) 1%nat0_fast_decimal)
      (Date.introduction 2024 Month.February 29 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_add_months_2023_01_31
  : Date.compare
      (Date.add.months (Date.introduction 2023 Month.January 31 I) 1%nat0_fast_decimal)
      (Date.introduction 2023 Month.February 28 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_add_months_2024_03_15
  : Date.compare
      (Date.add.months (Date.introduction 2024 Month.March 15 I) 11%nat0_fast_decimal)
      (Date.introduction 2025 Month.February 15 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_add_months_stepwise_2024_01_31
  : Date.compare
      (Date.add.months
        (Date.add.months (Date.introduction 2024 Month.January 31 I) 1%nat0_fast_decimal) 1%nat0_fast_decimal)
      (Date.introduction 2024 Month.March 29 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_add_months_whole_2024_01_31
  : Date.compare
      (Date.add.months (Date.introduction 2024 Month.January 31 I) 2%nat0_fast_decimal)
      (Date.introduction 2024 Month.March 31 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_add_years_2024_02_29
  : Date.compare
      (Date.add.years (Date.introduction 2024 Month.February 29 I) 1%nat0_fast_decimal)
      (Date.introduction 2025 Month.February 28 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_add_years_2024_02_29_by_4
  : Date.compare
      (Date.add.years (Date.introduction 2024 Month.February 29 I) 4%nat0_fast_decimal)
      (Date.introduction 2028 Month.February 29 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_epoch_unix
  : Date.day.number Date.epoch.unix = 719162%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_convert_into_unix_day_1970_01_01
  : Date.convert.into.unix.day (Date.introduction 1970 Month.January 1 I) = 0%b_signed
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_convert_into_unix_day_2000_01_01
  : Date.convert.into.unix.day (Date.introduction 2000 Month.January 1 I) = 10957%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_convert_into_unix_day_0001_01_01
  : Date.convert.into.unix.day (Date.introduction 1 Month.January 1 I) = (- 719162%nat0_fast_decimal)%b_signed
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_convert_from_unix_day_0
  : Option.map Date.day.number (Date.convert.from.unix.day 0%b_signed) = Some 719162%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_date_convert_from_unix_day_refusal
  : Date.convert.from.unix.day (- 719163%nat0_fast_decimal)%b_signed = None
  := Identity.reflexivity _.

Definition coding_calendar_all_delivers_date_weekdays_specification
  : forall (n : Nat0.Fast),
      Weekday.convert.into.nat0.fast (Date.weekday.of'.day.number n) = (n %. Weekday.days.in'.week)%nat0_fast
  := Date.weekdays.specification.

Definition coding_calendar_all_delivers_date_number_boundedness
  : forall (d : Date),
      (Date.days.before.year (Date.year d) <= Date.day.number d
        /\ Date.day.number d < Date.days.before.year (Date.year d + 1)%nat_fast)%nat0_fast
  := Date.number.boundedness.

Definition coding_calendar_all_delivers_date_year_uniqueness
  : forall (y1 : Nat.Fast) (y2 : Nat.Fast) (n : Nat0.Fast),
      (Date.days.before.year y1 <= n)%nat0_fast -> (n < Date.days.before.year (y1 + 1)%nat_fast)%nat0_fast
      -> (Date.days.before.year y2 <= n)%nat0_fast -> (n < Date.days.before.year (y2 + 1)%nat_fast)%nat0_fast
      -> y1 = y2
  := @Date.year.uniqueness.

Definition coding_calendar_all_delivers_iso_week_date
  : IsoWeekDate
  := IsoWeekDate.introduction 2025 1 Weekday.Monday I.

Definition coding_calendar_all_delivers_iso_week_date_january_decomposition
  : forall (y : Nat.Fast),
      Date.day.number (IsoWeekDate.year's.january.fourth y) = (Date.days.before.year y + 3%nat0_fast_decimal)%nat0_fast
  := IsoWeekDate.january.decomposition.

Definition coding_calendar_all_delivers_iso_week_date_january_succession
  : forall (y : Nat.Fast),
      Date.day.number (IsoWeekDate.year's.january.fourth (y + 1)%nat_fast)
      = (Date.day.number (IsoWeekDate.year's.january.fourth y) + Date.days.in'.year y)%nat0_fast
  := IsoWeekDate.january.succession.

Definition coding_calendar_all_delivers_iso_week_date_january_weekday
  : forall (y : Nat.Fast),
      (Date.day.number (IsoWeekDate.year's.january.fourth y) %. Weekday.days.in'.week)%nat0_fast
      = Weekday.convert.into.nat0.fast
          (Weekday.next (Weekday.next (Weekday.next
            (Date.weekday.of'.day.number (Date.days.before.year y)))))
  := IsoWeekDate.january.weekday.

Definition coding_calendar_all_delivers_iso_week_date_start_decomposition
  : forall (y : Nat.Fast),
      IsoWeekDate.year's.start y
      = (Date.day.number (IsoWeekDate.year's.january.fourth y) /. Weekday.days.in'.week
        * Weekday.days.in'.week)%nat0_fast
  := IsoWeekDate.start.decomposition.

Definition coding_calendar_all_delivers_iso_week_date_start_weekday
  : forall (y : Nat.Fast), Date.weekday.of'.day.number (IsoWeekDate.year's.start y) = Weekday.Monday
  := IsoWeekDate.start.weekday.

Definition coding_calendar_all_delivers_iso_week_date_start_boundedness
  : forall (y : Nat.Fast),
      (IsoWeekDate.year's.start y <= Date.day.number (IsoWeekDate.year's.january.fourth y)
        /\ Date.day.number (IsoWeekDate.year's.january.fourth y)
          < IsoWeekDate.year's.start y + Weekday.days.in'.week)%nat0_fast
  := IsoWeekDate.start.boundedness.

Definition coding_calendar_all_delivers_iso_week_date_year_length_dichotomy
  : forall (y : Nat.Fast),
      IsoWeekDate.weeks.in'.year y = 52%nat0_fast_decimal \/ IsoWeekDate.weeks.in'.year y = 53%nat0_fast_decimal
  := IsoWeekDate.year.length.dichotomy.

Definition coding_calendar_all_delivers_iso_week_date_year_length_specification
  : forall (y : Nat.Fast),
      IsoWeekDate.weeks.in'.year y = 53%nat0_fast_decimal
      <-> (Date.weekday.of'.day.number (Date.days.before.year y) = Weekday.Thursday
          \/ (Date.test.leap y = true
              /\ Date.weekday.of'.day.number (Date.days.before.year y) = Weekday.Wednesday))
  := IsoWeekDate.year.length.specification.

Definition coding_calendar_all_delivers_iso_week_date_year_length_carry
  : forall (y : Nat.Fast),
      (Date.day.number (IsoWeekDate.year's.january.fourth (y + 1)%nat_fast) /. Weekday.days.in'.week
        = Date.day.number (IsoWeekDate.year's.january.fourth y) /. Weekday.days.in'.week
          + IsoWeekDate.weeks.in'.year y)%nat0_fast
  := IsoWeekDate.year.length.carry.

Definition coding_calendar_all_delivers_iso_week_date_year_succession
  : forall (y : Nat.Fast),
      IsoWeekDate.year's.start (y + 1)%nat_fast
      = (IsoWeekDate.year's.start y + IsoWeekDate.weeks.in'.year y * Weekday.days.in'.week)%nat0_fast
  := IsoWeekDate.year.succession.

Definition coding_calendar_all_delivers_iso_week_date_extensionality
  : forall (x1 : IsoWeekDate) (x2 : IsoWeekDate),
      IsoWeekDate.year x1 = IsoWeekDate.year x2
      -> IsoWeekDate.week x1 = IsoWeekDate.week x2
      -> IsoWeekDate.weekday x1 = IsoWeekDate.weekday x2
      -> x1 = x2
  := IsoWeekDate.extensionality.

Definition coding_calendar_all_delivers_iso_week_date_week_boundedness
  : forall (k : Nat0.Fast),
      let y :=
        Date.year
          (Date.convert.from.days
            (k * Weekday.days.in'.week + Weekday.convert.into.nat0.fast Weekday.Thursday)%nat0_fast) in
      (Date.day.number (IsoWeekDate.year's.january.fourth y) /. Weekday.days.in'.week <= k
        /\ k < Date.day.number (IsoWeekDate.year's.january.fourth (y + 1)%nat_fast) /. Weekday.days.in'.week)%nat0_fast
  := IsoWeekDate.week.boundedness.

Definition coding_calendar_all_delivers_iso_week_date_week_location
  : forall (y : Nat.Fast) (k : Nat0.Fast),
      (Date.day.number (IsoWeekDate.year's.january.fourth y) /. Weekday.days.in'.week <= k
        -> k < Date.day.number (IsoWeekDate.year's.january.fourth (y + 1)%nat_fast) /. Weekday.days.in'.week
        -> Date.days.before.year y <= k * Weekday.days.in'.week + Weekday.convert.into.nat0.fast Weekday.Thursday
          /\ k * Weekday.days.in'.week + Weekday.convert.into.nat0.fast Weekday.Thursday
            < Date.days.before.year (y + 1)%nat_fast)%nat0_fast
  := IsoWeekDate.week.location.

Definition coding_calendar_all_delivers_iso_week_date_conversion_date_retraction
  : forall (d : Date), IsoWeekDate.convert.into.date (IsoWeekDate.convert.from.date d) = d
  := IsoWeekDate.conversion.date.retraction.

Definition coding_calendar_all_delivers_iso_week_date_conversion_date_section
  : forall (x : IsoWeekDate), IsoWeekDate.convert.from.date (IsoWeekDate.convert.into.date x) = x
  := IsoWeekDate.conversion.date.section.

Definition coding_calendar_all_delivers_iso_week_date_weekday_agreement_forward
  : forall (d : Date), IsoWeekDate.weekday (IsoWeekDate.convert.from.date d) = Date.weekday d
  := IsoWeekDate.weekday.agreement.forward.

Definition coding_calendar_all_delivers_iso_week_date_weekday_agreement_backward
  : forall (x : IsoWeekDate), Date.weekday (IsoWeekDate.convert.into.date x) = IsoWeekDate.weekday x
  := IsoWeekDate.weekday.agreement.backward.

Definition coding_calendar_all_computes_iso_week_date_years_start_2025
  : IsoWeekDate.year's.start 2025
    = Date.day.number (Date.introduction 2024 Month.December 30 I)
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_iso_week_date_weeks_in_year_2015
  : IsoWeekDate.weeks.in'.year 2015 = 53%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_iso_week_date_weeks_in_year_2020
  : IsoWeekDate.weeks.in'.year 2020 = 53%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_iso_week_date_weeks_in_year_2024
  : IsoWeekDate.weeks.in'.year 2024 = 52%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_iso_week_date_weeks_in_year_2026
  : IsoWeekDate.weeks.in'.year 2026 = 53%nat0_fast_decimal
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_iso_week_date_test_valid_refusal_2024_53
  : IsoWeekDate.test.valid 2024 53 = false
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_iso_week_date_convert_from_date_2024_12_30
  : IsoWeekDate.convert.from.date (Date.introduction 2024 Month.December 30 I)
    = IsoWeekDate.introduction 2025 1 Weekday.Monday I
  := IsoWeekDate.extensionality
      (IsoWeekDate.convert.from.date (Date.introduction 2024 Month.December 30 I))
      (IsoWeekDate.introduction 2025 1 Weekday.Monday I)
      (Identity.reflexivity _) (Identity.reflexivity _) (Identity.reflexivity _).

Definition coding_calendar_all_computes_iso_week_date_convert_from_date_2021_01_03
  : IsoWeekDate.convert.from.date (Date.introduction 2021 Month.January 3 I)
    = IsoWeekDate.introduction 2020 53 Weekday.Sunday I
  := IsoWeekDate.extensionality
      (IsoWeekDate.convert.from.date (Date.introduction 2021 Month.January 3 I))
      (IsoWeekDate.introduction 2020 53 Weekday.Sunday I)
      (Identity.reflexivity _) (Identity.reflexivity _) (Identity.reflexivity _).

Definition coding_calendar_all_computes_iso_week_date_convert_from_date_2026_11_21
  : IsoWeekDate.convert.from.date (Date.introduction 2026 Month.November 21 I)
    = IsoWeekDate.introduction 2026 47 Weekday.Saturday I
  := IsoWeekDate.extensionality
      (IsoWeekDate.convert.from.date (Date.introduction 2026 Month.November 21 I))
      (IsoWeekDate.introduction 2026 47 Weekday.Saturday I)
      (Identity.reflexivity _) (Identity.reflexivity _) (Identity.reflexivity _).

Definition coding_calendar_all_computes_iso_week_date_convert_into_date_2020_53_7
  : Date.compare
      (IsoWeekDate.convert.into.date (IsoWeekDate.introduction 2020 53 Weekday.Sunday I))
      (Date.introduction 2021 Month.January 3 I)
    = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_delivers_weekday_ordered
  : Ordered Weekday.compare Weekday.LessThan
  := _.

Definition coding_calendar_all_delivers_weekday_order_strict_transitivity
  : forall (w1 : Weekday) (w2 : Weekday) (w3 : Weekday),
      Weekday.LessThan w1 w2 -> Weekday.LessThan w2 w3 -> Weekday.LessThan w1 w3
  := @Weekday.order.strict.transitivity.

Definition coding_calendar_all_delivers_weekday_comparison_specification
  : forall (w1 : Weekday) (w2 : Weekday),
      (Weekday.compare w1 w2 = Comparison.Less <-> Weekday.LessThan w1 w2)
      /\ (Weekday.compare w1 w2 = Comparison.Equal <-> w1 = w2)
  := Weekday.comparison.specification.

Definition coding_calendar_all_delivers_weekday_comparison_antisymmetry
  : forall (w1 : Weekday) (w2 : Weekday),
      Weekday.compare w1 w2 = Comparison.transpose (Weekday.compare w2 w1)
  := Weekday.comparison.antisymmetry.

Definition coding_calendar_all_computes_weekday_compare_monday_sunday
  : Weekday.compare Weekday.Monday Weekday.Sunday = Comparison.Less
  := Identity.reflexivity _.

Definition coding_calendar_all_computes_weekday_compare_friday_friday
  : Weekday.compare Weekday.Friday Weekday.Friday = Comparison.Equal
  := Identity.reflexivity _.

Definition coding_calendar_all_delivers_iso_week_date_ordered
  : Ordered IsoWeekDate.compare IsoWeekDate.LessThan
  := _.

Definition coding_calendar_all_delivers_iso_week_date_conversion_date_injectivity
  : forall (x1 : IsoWeekDate) (x2 : IsoWeekDate),
      IsoWeekDate.convert.into.date x1 = IsoWeekDate.convert.into.date x2 -> x1 = x2
  := @IsoWeekDate.conversion.date.injectivity.

Definition coding_calendar_all_delivers_iso_week_date_order_strict_transitivity
  : forall (x1 : IsoWeekDate) (x2 : IsoWeekDate) (x3 : IsoWeekDate),
      IsoWeekDate.LessThan x1 x2 -> IsoWeekDate.LessThan x2 x3 -> IsoWeekDate.LessThan x1 x3
  := @IsoWeekDate.order.strict.transitivity.

Definition coding_calendar_all_delivers_iso_week_date_comparison_specification
  : forall (x1 : IsoWeekDate) (x2 : IsoWeekDate),
      (IsoWeekDate.compare x1 x2 = Comparison.Less <-> IsoWeekDate.LessThan x1 x2)
      /\ (IsoWeekDate.compare x1 x2 = Comparison.Equal <-> x1 = x2)
  := IsoWeekDate.comparison.specification.

Definition coding_calendar_all_delivers_iso_week_date_comparison_antisymmetry
  : forall (x1 : IsoWeekDate) (x2 : IsoWeekDate),
      IsoWeekDate.compare x1 x2 = Comparison.transpose (IsoWeekDate.compare x2 x1)
  := IsoWeekDate.comparison.antisymmetry.

Definition coding_calendar_all_computes_iso_week_date_compare_across_a_year
  : IsoWeekDate.compare
      (IsoWeekDate.introduction 2020 53 Weekday.Sunday I)
      (IsoWeekDate.introduction 2021 1 Weekday.Monday I)
    = Comparison.Less
  := Identity.reflexivity _.
