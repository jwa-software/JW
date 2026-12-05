<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Calendar

`theories/Coding/Calendar/` holds the months, the weekdays, the dates of the Gregorian calendar and the week dates of ISO 8601. `From Principia Require Import Coding.Calendar.All` brings them.

- **The problem.** A date is three numbers that do not combine freely: February 30 is no day, and February 29 is one only in some years. A type that takes any three numbers lets a program hold a date that does not exist, and every law about dates then needs a premise that rules it out.
- **Proleptic.** The Gregorian leap rule holds for every year, also for the years before 1582, when the calendar came into use.
- **The years count from 1.** There is no year 0 and no negative year, so every number is a binary number without a sign: a `Nat.Fast` for the year and the day, and a `Nat0.Fast` for a count of days.
- **Day 0 is 0001-01-01.** `Date.day.number` counts the days from it.
- **The laws of a type stand in its file**, under its name: `Date.year.succession` in `theories/Coding/Calendar/Gregorian/Date.v`. `Search _ inside Date.` lists them.

```
From Principia Require Import Coding.All.

Local Open Scope principia_nat_fast_decimal_scope.

Compute Option.map Date.weekday (Date.make 2024 Month.February 29).   (* Some Weekday.Thursday *)
Compute Option.map Date.weekday (Date.make 2023 Month.February 29).   (* None *)
Compute Date.test.leap 1900.                                          (* false *)
Compute Date.day.number (Date.introduction 2024 Month.February 29 I). (* day 738944, in binary *)
Compute Month.next Month.December.                                    (* Month.January *)
```

---

## Month and Weekday

- **The types.** `Month` has `Month.January` to `Month.December`, and `Weekday` has `Weekday.Monday` to `Weekday.Sunday`, the week of ISO 8601, Monday first.
- **The operations.** `Month.next` and `Month.prev` go round the year, and `Weekday.next` and `Weekday.prev` round the week. `Month.convert.into.nat.fast` gives the place of a month in the year, January being 1, and `Weekday.convert.into.nat.fast` the place of a weekday in the week.
- **Each is an ordered type**, by its place.

---

## Date

- **Only a real date can be built.** The constructor `Date.introduction y m d` takes, as its last argument, a proof that the month `m` of the year `y` has a day `d`. For written numbers that proof is `I`, and the file is refused where the date does not exist:

  ```
  Date.introduction 2024 Month.February 29 I    (* a date *)
  Date.introduction 2023 Month.February 29 I    (* refused: 2023 is not a leap year *)
  ```

- **`Date.make y m d` checks instead**, and answers `None` for a date that does not exist.
- **Write the numbers in decimal.** Under `principia_nat_fast_decimal_scope`, `2024` is the year. The binary scopes would read it as binary digits and refuse it.
- **The leap rule.** A year divisible by 4 is a leap year, except a year divisible by 100 that is not divisible by 400. `Date.test.leap` computes it.
- **A date and its day number.** `Date.day.number x` is the number of days from 0001-01-01 to `x`, and `Date.convert.from.days n` is the date of day number `n`. The two undo each other, so a question about dates can be asked about numbers.
- **The weekday.** `Date.weekday x` reads the remainder of the day number by 7: 0001-01-01 was a Monday.
- **The order.** `Date.compare` compares by year, then month, then day, which is the order of the day numbers. `(x1 < x2)%date` and `<=` are written under the key `%date`.
- **Days after and before.** `Date.add.days x k` is the date `k` days after `x`. `Date.sub.days x k` is the date `k` days before it, and answers `None` before 0001-01-01. `Date.between.days x1 x2` is the signed number of days from one to the other.
- **Months and years after.** `Date.add.months x k` and `Date.add.years x k` move the month or the year, and hold the day at the length of the month they land in: one month after January 31 is the last day of February.
- **The Unix day.** `Date.convert.into.unix.day x` is the number of days from 1970-01-01 to `x`, negative before it, and `Date.convert.from.unix.day` goes back.
- **The other operations**, `Date.month's.first.day`, `Date.day.of'.year`, etc., stand in the same file.
- **What it does not say.** That adding months is associative. The day is held at each step, so two steps of one month differ from one step of two: from January 31, one month and then one more reach March 29 in a leap year, and two months at once reach March 31. Nor anything of a time of day or a time zone.

---

## IsoWeekDate

- **The problem.** ISO 8601 also names a day by a year, a week and a weekday. Week 1 is the week that holds January 4, so an ISO year starts on a Monday, which may fall in the last days of the year before; its first and last days belong to another year than the Gregorian date says.
- **The type.** `IsoWeekDate.introduction y w d` takes the ISO year, the week, the weekday, and a proof that the year has a week `w`: an ISO year has 52 or 53 weeks, which `IsoWeekDate.weeks.in'.year` gives.
- **To and from a date.** `IsoWeekDate.convert.from.date` gives the week date of a `Date`, and `IsoWeekDate.convert.into.date` goes back: 2021-01-03 is the Sunday of week 53 of the ISO year 2020.
- **The order** is the order of the dates the week dates stand for.
