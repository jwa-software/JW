<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Calendar

`Coding/Calendar/` holds the months of the year, the days of the week, the proleptic Gregorian calendar and its ISO week dates:

| Type | What it is |
|:---|:---|
| `Month` | The twelve months, `Month.January` to `Month.December` |
| `Weekday` | The seven days of the week, `Weekday.Monday` to `Weekday.Sunday` |
| `Date` | A date of the proleptic Gregorian calendar: a year, a month and a day of that month |
| `IsoWeekDate` | The same day in the ISO 8601 week calendar: an ISO year, a week of it and a weekday |

- **Proleptic.** The Gregorian leap rule holds for every year, also for the years before 1582, when the calendar came into use.
- **The years count from 1.** There is no year 0 and no negative year, so every number is a binary number without a sign: `Nat.Fast` for the year and the day, which are never 0, and `Nat0.Fast` for a count of days. `Date.v` names them `Year`, `Day` and `Days`.
- **Day 0 is 0001-01-01.** `Date.day.number` counts the days from it.

`From Principia Require Import Coding.Calendar.All` brings the three types. The laws are written with the type's prefix: `Date.year.succession`.

---

## Month

- **The number of a month.** `Month.convert.into.nat.fast` gives the month's place in the year, `Month.January` being 1, and `Month.convert.from.nat.fast` goes back, `None` past 12. `Month.conversion.nat.fast.retraction` states `Month.convert.from.nat.fast (Month.convert.into.nat.fast m) = Some m`, and `Month.conversion.nat.fast.specification` states that `Month.convert.from.nat.fast n = Some m` exactly when `Month.convert.into.nat.fast m = n`.
- **The number counted from 0.** `Month.convert.into.nat0.fast` gives the same place counted from 0, `Month.January` being 0, and `Month.convert.from.nat0.fast` goes back, `None` past 11. The laws are the same, under `Month.conversion.nat0.fast`.
- **The next and the previous month.** `Month.next` and `Month.prev` go round the year, `Month.January` after `Month.December`. Each undoes the other: `Month.succession.forward.inverse` and `Month.succession.backward.inverse`.
- **The order of the year.** `Month.compare` compares the months' numbers, and `Month.Month_ordered` makes it an instance of `Ordered`.
- **The length of a year.** `Month.months.in'.year` is 12.

---

## Weekday

- **The number of a weekday.** `Weekday.convert.into.nat.fast` gives the weekday's place in the week as ISO 8601 numbers it, `Weekday.Monday` being 1 and `Weekday.Sunday` 7, and `Weekday.convert.from.nat.fast` goes back, `None` past 7. `Weekday.convert.into.nat0.fast` and `Weekday.convert.from.nat0.fast` count from 0, `Weekday.Monday` being 0, `None` past 6. The laws are `Weekday.conversion.nat.fast.retraction`, `.specification` and `.injectivity`, and the same under `Weekday.conversion.nat0.fast`.
- **The length of a week.** `Weekday.days.in'.week` is 7.
- **The next and the previous weekday.** `Weekday.next` and `Weekday.prev` go round the week, `Weekday.Monday` after `Weekday.Sunday`. Each undoes the other: `Weekday.succession.forward.inverse` and `Weekday.succession.backward.inverse`.
- **The order of the week.** `Weekday.compare` compares the weekdays' numbers, `Weekday.Monday` first, and `Weekday.Weekday_ordered` makes it an instance of `Ordered`.

---

## Date

- **Only a real date can be built.** The constructor `Date.introduction y m d` takes, as its last argument, a proof of `Assert (Date.test.valid y m d)`: the month `m` of the year `y` has a day `d`. For a written date the proof is `I`, and a date that does not exist is a type error, since its `Assert` is `Falsum`:

  ```
  Date.introduction 2024 Month.February 29 I    (* a date *)
  Date.introduction 2023 Month.February 29 I    (* refused: 2023 is not a leap year *)
  ```

  `Date.make y m d` checks at run time and answers `None` for a date that does not exist. Two dates with the same year, month and day are equal, the proofs being equal by `Assert.uniqueness`.
- **Write the numbers in decimal.** Under `principia_nat_fast_decimal_scope`, `2024` is a `Nat.Fast` and stands for a `Nat0.Fast` wherever one is expected. The binary scopes read `2024` as binary digits and refuse it.

### The leap rule

- **The rule.** A year divisible by 4 is a leap year, except a year divisible by 100 that is not divisible by 400. So 2024 and 2000 are leap years, and 1900 and 2100 are not. `Date.test.leap` computes it.
- **The rule repeats every 400 years.** `Date.leap.periodicity` states `Date.test.leap (y + 400) = Date.test.leap y`. Four and 100 are not periods: 1896 is a leap year and 1900 is not; 2000 is a leap year and 2100 is not.
- **The lengths.** `Date.days.in'.month` gives 28 to 31 days (`Date.months.length.boundedness`), and `Date.days.in'.year` gives 365 or 366 (`Date.year.length.dichotomy`), 366 exactly for a leap year (`Date.year.length.specification`).

### From a date to a day number

- **The periods of the rule.** Each period that the rule repeats over has a fixed length, and its leap year is its last year:

  | Constant | Period | Days |
  |:---|:---|:---|
  | `Date.days.in'.year.common` | one year | 365 |
  | `Date.days.in'.quadrennium` | four years: three common years and a leap year | 1461 |
  | `Date.days.in'.century` | 100 years: 25 quadrennia, the century year not leap | 36524 |
  | `Date.days.in'.quadricentennium` | 400 years: four centuries, the 400th year leap | 146097 |

- **The days before a year.** `Date.days.before.year y` takes the years before `y` apart into whole quadricentennia, centuries, quadrennia and single years, and adds their lengths. For 2024: 5 quadricentennia, no century, 5 quadrennia and 3 years give 738885 days.
- **The days before a month.** `Date.days.before.month y m` adds the lengths of the months before `m`, each month's count being the one before it plus the length of the month before it.
- **The day number.** `Date.day.number x` is the days before the year, plus the days before the month, plus the day less one. `Date.day.of'.year x` is the day's place in its year, 1 for January 1.

| Date | `Date.day.number` |
|:---|:---|
| 0001-01-01 | 0 |
| 1970-01-01 | 719162 |
| 2000-01-01 | 730119 |
| 2024-02-29 | 738944 |
| 9999-12-31 | 3652058 |

### Laws

- **One year more.** `Date.year.succession` states `Date.days.before.year (y + 1) = Date.days.before.year y + Date.days.in'.year y`. The carry of one more year stops at the single years, the quadrennia, the centuries or the quadricentennia, which adds 365, 366, 365 or 366 days: the four cases of the leap rule.
- **400 years more.** `Date.year.periodicity` states `Date.days.before.year (y + 400) = Date.days.before.year y + Date.days.in'.quadricentennium`.
- **One month more.** `Date.months.succession` states that, for a month `m` before December, the days before the next month are the days before `m` plus the length of `m`. `Date.months.completion` closes the year: the days before December plus 31 are the year's length.
- **The day of the year.** `Date.day.of'.year x` is a `Nat.Fast`, so it is never 0; `Date.ordinal.decomposition` states it is the days before the month plus the day, and `Date.ordinal.boundedness` keeps it within the length of the year.

### From a day number to a date

- **The day number taken apart.** `Date.div.year n` divides the day number `n` by the periods of the rule, from the quadricentennium down, and gives the whole years before the day and the days of its year before it. A fourth century, or a fourth year of a quadrennium, may be one day longer than the others; its last day would give a quotient of 4, so `Date.div.clamped.at'.three` holds the quotient at 3 and leaves that day in the fourth period.
- **The month and the day.** `Date.calendar y days` gives the month and the day of the month of the date `days` days after January 1 of `y`, searching the months from December down. `Date.month.after.days` and `Date.day.after.days` are its two components.
- **The date.** `Date.convert.from.days n` is the date of day number `n`, for every `n`. `Date.convert.from.ordinal y d` is day `d` of year `y`, `None` when the year has fewer days:

| Day number | `Date.convert.from.days` | Weekday |
|:---|:---|:---|
| 0 | 0001-01-01 | Monday |
| 36523 | 0100-12-31 | Friday |
| 146096 | 0400-12-31 | Sunday |
| 719162 | 1970-01-01 | Thursday |
| 738944 | 2024-02-29 | Thursday |
| 3652058 | 9999-12-31 | Friday |

- **Every date it builds is valid.** The constructor of `Date` takes a proof, so `Date.convert.from.days` stands on two laws: `Date.division.year.boundedness`, the days of the year before the date are fewer than the year has, and `Date.calendar.validity`, the month and the day found pass `Date.test.valid`. `Date.calendar.ordinal.validity` does the same for `Date.convert.from.ordinal`.

### Round trips

- **From a day number and back.** `Date.number.retraction` states `Date.day.number (Date.convert.from.days n) = n`. It rests on `Date.division.year.reconstruction` and `Date.calendar.reconstruction`: each step of the division gives its number back.
- **From a date and back.** `Date.number.section` states `Date.convert.from.days (Date.day.number x) = x`, and `Date.ordinal.section` states `Date.convert.from.ordinal (Date.year x) (Date.day.of'.year x) = Some x`. `Date.calendar.inversion` finds the month and the day of a valid date back from the days before it.

### The weekday

- **The weekday of a date.** `Date.weekday x` is `Date.weekday.of'.day.number (Date.day.number x)`, which reads the remainder of the day number by 7 through `Weekday.convert.from.nat0.fast`: 0001-01-01 was a Monday. `Date.weekdays.totality` states that the remainder always names a weekday.
- **One day more.** `Date.weekdays.succession` states `Date.weekday.of'.day.number (n + 1) = Weekday.next (Date.weekday.of'.day.number n)`.
- **A week more, and 400 years more.** `Date.weekdays.periodicity` states that `n` and `n + Weekday.days.in'.week` have the same weekday, and `Date.weekdays.quadricentennium.periodicity` the same for `n + Date.days.in'.quadricentennium`: a quadricentennium is 20871 whole weeks, so the weekdays repeat every 400 years.

### The order of dates

- **By year, then by month, then by day.** `Date.compare` compares the dates that way, and `Date.LessThan x1 x2` states that `x1` comes first. `Date.LessThanOrEqualTo x1 x2` states that `x1` comes first or is `x2`. `Date.Date_ordered` makes it an instance of `Ordered`.
- **The notations.** Under `principia_date_scope`, key `%date`, `(x1 < x2)%date`, `<=`, `>` and `>=` stand for the order. The scope is not opened, so a date's `<` and a number's `<` can share a file.
- **The order is the order of the day numbers.** `Date.number.comparison` states `Date.compare x1 x2 = Nat0.Fast.compare (Date.day.number x1) (Date.day.number x2)`, and `Date.number.order` states that `x1` comes first exactly when its day number is the smaller.
- **A day number names one date.** `Date.number.injectivity` states that two dates with the same day number are the same date, and `Date.extensionality` that two dates with the same year, month and day are the same date.

### Day arithmetic

- **Days after and before.** `Date.add.days x k` is the date `k` days after `x`, and `Date.sub.days x k` the date `k` days before it, `None` before 0001-01-01. `Date.next.day` and `Date.previous.day` step by one day. Each goes through the day number and back.
- **The laws.** `Date.addition.days.specification` states `Date.day.number (Date.add.days x k) = Date.day.number x + k`, with `Date.addition.days.identity` (adding 0) and `Date.addition.days.associativity`. `Date.subtraction.specification` states that `Date.sub.days x k = Some y` exactly when `Date.add.days y k = x`, and `Date.subtraction.failure` that the answer is `None` exactly when the day number is less than `k`. `Date.succession.inversion` states the same for `Date.previous.day` and `Date.next.day`, and `Date.succession.origin` that only the first day of year 1 has no day before it.
- **The days between.** `Date.between.days x1 x2` is a `Bin.Signed`, negative when `x2` is the earlier date; `Date.difference.specification` states that the days from `x` to `Date.add.days x k` are `k`.

| From | To | `Date.between.days` |
|:---|:---|:---|
| 2000-01-01 | 2024-02-29 | 8825 |
| 2024-02-29 | 2000-01-01 | -8825 |

### The first and the last day

- **Of the month and of the year.** `Date.month's.first.day`, `Date.month's.last.day`, `Date.year's.first.day` and `Date.year's.last.day` take a date and give the first or the last day of its month or its year. Day 1 and the month's length are valid days of every month, by `Date.months.validity.minimum` and `Date.months.validity.maximum`, so each builds its date with no `Option`.
- **The laws.** For each, `.specification` gives the year, the month and the day, `.decomposition` gives the day number, and `.order` states that the date lies between the first and the last day: `Date.first.month`, `Date.first.year`, `Date.last.month` and `Date.last.year`.

### Months and years

- **The month number.** `Date.month.number x` counts the months from January of year 1, which is 0.
- **Months and years after a date.** `Date.add.months x k` and `Date.add.years x k` move the month or the year and hold the day at the length of the month they land in, by `Date.months.validity.clamping`. So January 31 plus one month is February 29 in 2024 and February 28 in 2023, and February 29, 2024 plus one year is February 28, 2025.
- **The laws.** `Date.addition.months.specification` states `Date.month.number (Date.add.months x k) = Date.month.number x + k`; `Date.addition.months.preservation` states that a day that fits stays; `Date.addition.months.identity` states that 0 months change nothing. `Date.addition.years` has the same three laws, and `Date.addition.years.reduction` states that `k` years are `k * 12` months.
- **No associativity.** The day is held at each step, so two steps of one month differ from one step of two months:

| Date | Operation | Result |
|:---|:---|:---|
| 2024-01-31 | `add.months` 1, then 1 | 2024-03-29 |
| 2024-01-31 | `add.months` 2 | 2024-03-31 |

### The Unix day

- **The epoch.** `Date.epoch.unix` is 1970-01-01, and `Date.convert.into.unix.day x` is `Date.between.days Date.epoch.unix x`: 0 at the epoch, negative before it. The offset is the epoch's day number, 719162, computed and not written.
- **The way back.** `Date.convert.from.unix.day u` is the date of Unix day `u`, `None` below -719162. `Date.unix.section` states `Date.convert.from.unix.day (Date.convert.into.unix.day x) = Some x`, `Date.unix.specification` states that `Date.convert.from.unix.day u = Some x` exactly when `Date.convert.into.unix.day x = u`, and `Date.unix.addition` that `k` days more are `k` more Unix days.

| Date | `Date.convert.into.unix.day` |
|:---|:---|
| 0001-01-01 | -719162 |
| 1970-01-01 | 0 |
| 2000-01-01 | 10957 |

## IsoWeekDate

ISO 8601 numbers the weeks of a year, Monday first: week 1 is the week that holds January 4, so it holds the year's first Thursday. An ISO year therefore starts on the Monday of that week, which may fall in the last days of December, and ends before the next one.

- **Only a real week can be built.** The constructor `IsoWeekDate.introduction y w d` takes the ISO year `y`, the week `w`, the weekday `d` and a proof of `Assert (IsoWeekDate.test.valid y w)`: the year has a week `w`. For a written value the proof is `I`, as for `Date`.
- **The start of an ISO year.** `IsoWeekDate.year's.january.fourth y` is January 4 of `y`, and `IsoWeekDate.year's.start y` is the day number of the Monday of its week. `IsoWeekDate.start.weekday` states that it is a Monday, and `IsoWeekDate.start.boundedness` that January 4 lies in the week it starts.
- **52 or 53 weeks.** `IsoWeekDate.weeks.in'.year y` is the distance from the start of `y` to the start of `y + 1`, in weeks. `IsoWeekDate.year.length.dichotomy` states that it is 52 or 53, and `IsoWeekDate.year.length.specification` that it is 53 exactly when January 1 is a Thursday, or a Wednesday in a leap year. `IsoWeekDate.year.succession` states that the next ISO year starts that many weeks later.
- **From a date and back.** `IsoWeekDate.convert.from.date` counts the whole weeks of the day number, 0001-01-01 being a Monday, and takes as the ISO year the year of that week's Thursday; `IsoWeekDate.convert.into.date` goes back. `IsoWeekDate.conversion.date.retraction` and `IsoWeekDate.conversion.date.section` state that each undoes the other, and `IsoWeekDate.weekday.agreement` that the weekday is kept.
- **The order of ISO week dates.** `IsoWeekDate.compare` compares the dates the two stand for, `Date.compare (IsoWeekDate.convert.into.date x1) (IsoWeekDate.convert.into.date x2)`, and `IsoWeekDate.IsoWeekDate_ordered` makes it an instance of `Ordered`. `IsoWeekDate.conversion.date.injectivity` states that two ISO week dates of one date are equal.

| Date | `IsoWeekDate.convert.from.date` |
|:---|:---|
| 0001-01-01 | year 1, week 1, Monday |
| 2021-01-03 | year 2020, week 53, Sunday |
| 2024-12-30 | year 2025, week 1, Monday |
| 2026-11-21 | year 2026, week 47, Saturday |

| ISO year | `IsoWeekDate.weeks.in'.year` | January 1 |
|:---|:---|:---|
| 2015 | 53 | Thursday |
| 2020 | 53 | Wednesday, leap year |
| 2024 | 52 | Monday |
| 2026 | 53 | Thursday |
