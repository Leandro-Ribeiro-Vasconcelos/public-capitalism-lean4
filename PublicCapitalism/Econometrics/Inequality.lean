import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-!
# Calculating the Impact of Investing Tax Revenue in Public Companies on Reducing Income
# Inequality in Brazil over 5 and 10 Years

This file formalizes the Gini-coefficient chapter (§1–§5 and the Conclusion).

**The Gini coefficient of quintile data.** With the population split into five groups of 20%
(ordered from poorest to richest), cumulative population shares `Pᵢ = i/5` and cumulative income
shares `Sᵢ`, the book's discrete formula (trapezoid rule) is
`G = 1 − Σᵢ (Sᵢ + Sᵢ₋₁)(Pᵢ − Pᵢ₋₁) = 1 − 2A`, where `A` is the area under the Lorenz curve.

**What is proved.**

* The numbers of the chapter: the initial quintile incomes, the new income of each quintile, the
  final incomes and shares after 5 and 10 years, and the Gini coefficients
  (`gini_initial`, `gini_after5`, `gini_after10_book_order`, `gini_after10_sorted`).
* General properties of the formula: `0 ≤ G` whenever the groups are ordered from poorest to
  richest (`gini_nonneg_of_sorted`), `G ≤ 4/5` for quintile data (`gini_le_four_fifths`),
  `G = 0` under perfect equality (`gini_eq_zero_of_equal`).
* **Why the book obtains a negative Gini after 10 years** (`gini_neg_not_sorted`): after 10 years
  the formerly richest quintile has the *smallest* income, so the groups are no longer ordered
  from poorest to richest; the formula requires re-ordering them. Re-ordered, the 10-year Gini is
  ≈ 0.060 (`gini_after10_sorted`) — very low, but not ≈ 0 and not negative.
* **What drives the result** (`gini_addNewIncome`): when new income `Δ` is distributed according
  to a rule `w` (the percentages of §2.2), the new Gini is the weighted average of the old Gini and
  the Gini of the rule `w`, with weights `X/(X+Δ)` and `Δ/(X+Δ)`. So, as the economy grows, the Gini
  converges to the Gini of the distribution rule (`gini_addNewIncome_dist`); if new income were
  distributed like the old income, the Gini would not change at all, however large the growth
  (`gini_unchanged_of_proportional_rule`). The fall in inequality therefore comes from the
  assumption on *how* the new income is distributed (more equally than today), and growth
  determines how fast the Gini approaches that rule.

Amounts in R$ billions (exact rationals).
-/

namespace PublicCapitalism.Inequality

/-- Incomes (or income shares) of the five quintiles, listed from the first to the fifth. -/
structure Quintiles where
  q1 : ℚ
  q2 : ℚ
  q3 : ℚ
  q4 : ℚ
  q5 : ℚ

namespace Quintiles

variable (x : Quintiles)

/-- Total income. -/
def total : ℚ := x.q1 + x.q2 + x.q3 + x.q4 + x.q5

/-- Area under the Lorenz curve by the trapezoid rule,
`A = Σᵢ (Sᵢ + Sᵢ₋₁)(Pᵢ − Pᵢ₋₁)/2`, with `Pᵢ − Pᵢ₋₁ = 1/5`, `S₀ = 0`, `S₅ = 1` and
`Sᵢ = (q₁ + ⋯ + qᵢ)/total`. -/
def lorenzArea : ℚ :=
  let C1 := x.q1
  let C2 := C1 + x.q2
  let C3 := C2 + x.q3
  let C4 := C3 + x.q4
  ((0 + C1) + (C1 + C2) + (C2 + C3) + (C3 + C4) + (C4 + x.total)) / x.total * (1 / 5) / 2

/-- The Gini coefficient `G = 1 − 2A` (book, §1.1 and §3.1.5). -/
def gini : ℚ := 1 - 2 * x.lorenzArea

/-- Closed form of the Gini coefficient of quintile data. -/
theorem gini_eq (h : x.total ≠ 0) :
    x.gini = 4 / 5 - 2 * (4 * x.q1 + 3 * x.q2 + 2 * x.q3 + x.q4) / (5 * x.total) := by
  unfold gini lorenzArea
  field_simp
  ring

/-- The quintiles are listed from the poorest to the richest. -/
def Sorted : Prop := x.q1 ≤ x.q2 ∧ x.q2 ≤ x.q3 ∧ x.q3 ≤ x.q4 ∧ x.q4 ≤ x.q5

/-- **The Gini coefficient is non-negative** when the groups are ordered from poorest to
richest (the Lorenz curve then lies below the line of perfect equality). -/
theorem gini_nonneg_of_sorted (hT : 0 < x.total) (hs : x.Sorted) : 0 ≤ x.gini := by
  rw [gini_eq x hT.ne']
  obtain ⟨h12, h23, h34, h45⟩ := hs
  have key : 2 * (4 * x.q1 + 3 * x.q2 + 2 * x.q3 + x.q4) ≤ 4 * x.total := by
    unfold total; linarith
  rw [sub_nonneg, div_le_iff₀ (by positivity)]
  linarith

/-- **A negative value reveals unordered groups.** If the formula gives a negative number, the
quintiles were not listed from poorest to richest. -/
theorem gini_neg_not_sorted (hT : 0 < x.total) (hneg : x.gini < 0) : ¬ x.Sorted :=
  fun hs => absurd (x.gini_nonneg_of_sorted hT hs) (not_le.mpr hneg)

/-- For quintile data with non-negative incomes the Gini is at most `4/5` (all income in the
top quintile). -/
theorem gini_le_four_fifths (hT : 0 < x.total) (h1 : 0 ≤ x.q1) (h2 : 0 ≤ x.q2)
    (h3 : 0 ≤ x.q3) (h4 : 0 ≤ x.q4) : x.gini ≤ 4 / 5 := by
  rw [gini_eq x hT.ne']
  have : 0 ≤ 2 * (4 * x.q1 + 3 * x.q2 + 2 * x.q3 + x.q4) / (5 * x.total) := by positivity
  linarith

/-- Perfect equality gives `G = 0`. -/
theorem gini_eq_zero_of_equal (c : ℚ) (hc : c ≠ 0) : (⟨c, c, c, c, c⟩ : Quintiles).gini = 0 := by
  unfold gini lorenzArea total
  field_simp
  ring

/-! ### New income distributed by a rule -/

/-- Add new income `Δ`, distributed among the quintiles according to the fractions `w`
(book, §2.2). -/
def addNewIncome (Δ : ℚ) (w : Quintiles) : Quintiles :=
  ⟨x.q1 + Δ * w.q1, x.q2 + Δ * w.q2, x.q3 + Δ * w.q3, x.q4 + Δ * w.q4, x.q5 + Δ * w.q5⟩

theorem total_addNewIncome (Δ : ℚ) (w : Quintiles) (hw : w.total = 1) :
    (x.addNewIncome Δ w).total = x.total + Δ := by
  unfold addNewIncome total at *
  dsimp only
  linear_combination Δ * hw

/-- **Decomposition of the new Gini.** If the fractions `w` add up to 1, the Gini after adding
the new income `Δ` is the weighted average of the old Gini and the Gini of the rule `w`, with
weights equal to the old income `X` and the new income `Δ` as shares of the final income. -/
theorem gini_addNewIncome (Δ : ℚ) (w : Quintiles) (hw : w.total = 1) (hX : x.total ≠ 0)
    (hXΔ : x.total + Δ ≠ 0) :
    (x.addNewIncome Δ w).gini =
      x.total / (x.total + Δ) * x.gini + Δ / (x.total + Δ) * w.gini := by
  have hT := x.total_addNewIncome Δ w hw
  rw [gini_eq _ (by rw [hT]; exact hXΔ), gini_eq x hX, gini_eq w (by rw [hw]; norm_num), hT, hw]
  unfold addNewIncome
  field_simp
  ring

/-- **Convergence to the distribution rule.** The distance between the new Gini and the Gini of
the rule `w` is the old distance multiplied by `X/(X+Δ)`: the more the economy grows (the larger
`Δ`), the closer the Gini gets to the Gini of the rule. -/
theorem gini_addNewIncome_dist (Δ : ℚ) (w : Quintiles) (hw : w.total = 1) (hX : x.total ≠ 0)
    (hXΔ : x.total + Δ ≠ 0) :
    (x.addNewIncome Δ w).gini - w.gini = x.total / (x.total + Δ) * (x.gini - w.gini) := by
  rw [x.gini_addNewIncome Δ w hw hX hXΔ]
  field_simp
  ring

/-- **Growth alone does not change inequality.** If the new income is distributed in the same
proportions as the existing income (`wᵢ = qᵢ / X`), the Gini coefficient is unchanged, however
large the growth. -/
theorem gini_unchanged_of_proportional_rule (Δ : ℚ) (hX : 0 < x.total) (hΔ : 0 ≤ Δ) :
    (x.addNewIncome Δ ⟨x.q1 / x.total, x.q2 / x.total, x.q3 / x.total, x.q4 / x.total,
      x.q5 / x.total⟩).gini = x.gini := by
  set w : Quintiles := ⟨x.q1 / x.total, x.q2 / x.total, x.q3 / x.total, x.q4 / x.total,
      x.q5 / x.total⟩ with hwdef
  have hw : w.total = 1 := by
    change x.q1 / x.total + x.q2 / x.total + x.q3 / x.total + x.q4 / x.total + x.q5 / x.total = 1
    rw [← add_div, ← add_div, ← add_div, ← add_div]
    exact div_self hX.ne'
  have hX' : x.total ≠ 0 := hX.ne'
  have hXΔ : x.total + Δ ≠ 0 := by positivity
  rw [x.gini_addNewIncome Δ w hw hX' hXΔ]
  rw [gini_eq w (by rw [hw]; norm_num), gini_eq x hX', hw, hwdef]
  dsimp only
  field_simp

end Quintiles

/-! ## §1.2 The current income distribution -/

open Quintiles

/-- Shares of total income by quintile in Brazil (percent): 3, 7, 12, 20, 58. -/
def initialShares : Quintiles := ⟨3, 7, 12, 20, 58⟩

/-- Brazil's GDP in 2022 (R$ billions). -/
def gdp0 : ℚ := 9930

/-- Initial income by quintile, R$ billions (§3.1.3): 297.9, 695.1, 1,191.6, 1,986, 5,759.4. -/
def initialIncome : Quintiles := ⟨297.9, 695.1, 1191.6, 1986, 5759.4⟩

theorem initialIncome_eq_shares :
    initialIncome = ⟨initialShares.q1 / 100 * gdp0, initialShares.q2 / 100 * gdp0,
      initialShares.q3 / 100 * gdp0, initialShares.q4 / 100 * gdp0,
      initialShares.q5 / 100 * gdp0⟩ ∧ initialIncome.total = gdp0 := by
  norm_num [initialIncome, initialShares, gdp0, total]

/-- **Initial Gini of the quintile table: exactly 0.492.** The book compares its projections with
0.518, the official Gini of Brazil in 2022, which is computed from much finer data; the
like-for-like starting point for the quintile formula is 0.492. -/
theorem gini_initial : initialShares.gini = 0.492 ∧ initialIncome.gini = 0.492 := by
  constructor <;> norm_num [gini, lorenzArea, total, initialShares, initialIncome]

/-! ## §2.2 The distribution rules for the new income -/

/-- After 5 years: Q1 and Q2 receive 35% (17.5% each), Q3 and Q4 receive 45% (22.5% each),
Q5 receives 20%. -/
def rule5 : Quintiles := ⟨0.175, 0.175, 0.225, 0.225, 0.20⟩

/-- After 10 years: Q1 and Q2 receive 40% (20% each), Q3 and Q4 45%, Q5 15%. -/
def rule10 : Quintiles := ⟨0.20, 0.20, 0.225, 0.225, 0.15⟩

theorem rule5_total : rule5.total = 1 := by norm_num [rule5, total]
theorem rule10_total : rule10.total = 1 := by norm_num [rule10, total]

/-- The Gini coefficients of the two rules themselves (in the book's order): 0.04 and −0.03.
The negative value already shows that the 10-year rule gives the fifth quintile *less* than the
others. Ordered from poorest to richest, the 10-year rule has Gini 0.07. -/
theorem gini_rules : rule5.gini = 0.04 ∧ rule10.gini = -0.03 ∧
    (⟨0.15, 0.20, 0.20, 0.225, 0.225⟩ : Quintiles).gini = 0.07 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [gini, lorenzArea, total, rule5, rule10]

/-! ## §3.1 After 5 years -/

/-- GDP after 5 years (the book's cumulative figure, R$51,001 billion) and the increase. -/
def gdp5 : ℚ := 51001
def increase5 : ℚ := gdp5 - gdp0

theorem increase5_eq : increase5 = 41071 := by norm_num [increase5, gdp5, gdp0]

/-- Income by quintile after 5 years. -/
def income5 : Quintiles := initialIncome.addNewIncome increase5 rule5

/-- §3.1.2–3.1.3: new and final incomes, as in the book (R$ trillions there, billions here):
7,485.325; 7,882.525; 10,432.575; 11,226.975; 13,973.6. -/
theorem income5_eq :
    income5 = ⟨7485.325, 7882.525, 10432.575, 11226.975, 13973.6⟩ ∧ income5.total = gdp5 := by
  norm_num [income5, addNewIncome, initialIncome, increase5, gdp5, gdp0, rule5, total]

/-- §3.1.4: income shares after 5 years ≈ 14.68%, 15.46%, 20.46%, 22.01%, 27.40% (each within
0.01 percentage point of the book's figures, except Q5: 27.399%, book 27.39%). -/
theorem shares5 :
    |income5.q1 / gdp5 - 0.1468| < 0.0001 ∧ |income5.q2 / gdp5 - 0.1546| < 0.0001 ∧
      |income5.q3 / gdp5 - 0.2046| < 0.0001 ∧ |income5.q4 / gdp5 - 0.2201| < 0.0001 ∧
      |income5.q5 / gdp5 - 0.2740| < 0.0001 := by
  rw [income5_eq.1]; norm_num [gdp5, abs_lt]

/-- After 5 years the quintiles are still ordered from poorest to richest, so the formula
applies directly. -/
theorem income5_sorted : income5.Sorted := by
  rw [income5_eq.1]; norm_num [Sorted]

/-- **§3.1.5: the Gini coefficient after 5 years is ≈ 0.128** (exactly 0.12800…; the book, using
shares rounded to two decimals, obtains 0.12788). -/
theorem gini_after5 : 0.1279 < income5.gini ∧ income5.gini < 0.1281 := by
  rw [income5_eq.1]; constructor <;> norm_num [gini, lorenzArea, total]

/-- The book's own computation from the rounded shares (Lorenz areas 1.468% + 4.481% + 8.074% +
12.322% + 17.261% = 43.606%) does give `1 − 2 × 0.43606 = 0.12788`. -/
theorem gini_after5_book_arithmetic :
    (0 + 14.68 + (14.68 + 30.14) + (30.14 + 50.60) + (50.60 + 72.61) + (72.61 + 100) : ℚ)
        * 20 / 2 / 100 / 100 = 0.43606 ∧
      (1.468 + 4.481 + 8.074 + 12.322 + 17.261 : ℚ) / 100 = 0.43606 ∧
      1 - 2 * (0.43606 : ℚ) = 0.12788 := by
  norm_num

/-- The decomposition for the 5-year scenario: the final Gini is the average of the initial
Gini (0.492, weight 9,930/51,001 ≈ 19.5%) and the Gini of the rule (0.04, weight ≈ 80.5%). -/
theorem gini_after5_decomposition :
    income5.gini = gdp0 / gdp5 * 0.492 + increase5 / gdp5 * 0.04 := by
  have h := initialIncome.gini_addNewIncome increase5 rule5 rule5_total
    (by norm_num [initialIncome, total]) (by norm_num [initialIncome, total, increase5, gdp5, gdp0])
  rw [income5, h, gini_initial.2, gini_rules.1, initialIncome_eq_shares.2]
  norm_num [increase5, gdp5, gdp0]

/-! ## §3.2 After 10 years -/

/-- GDP after 10 years (the book's cumulative figure, R$345,632 billion) and the increase. -/
def gdp10 : ℚ := 345632
def increase10 : ℚ := gdp10 - gdp0

theorem increase10_eq : increase10 = 335702 := by norm_num [increase10, gdp10, gdp0]

/-- Income by quintile after 10 years. -/
def income10 : Quintiles := initialIncome.addNewIncome increase10 rule10

/-- §3.2.3: 67,438.3; 67,835.5; 76,724.55; 77,518.95; 56,114.7 (R$ billions; the book rounds
the middle two to 76,724.6 and 77,519). -/
theorem income10_eq :
    income10 = ⟨67438.3, 67835.5, 76724.55, 77518.95, 56114.7⟩ ∧ income10.total = gdp10 := by
  norm_num [income10, addNewIncome, initialIncome, increase10, gdp10, gdp0, rule10, total]

/-- After 10 years the *fifth* quintile (formerly the richest) has the **lowest** income: the
groups are no longer ordered from poorest to richest. -/
theorem income10_not_sorted : income10.q5 < income10.q1 ∧ ¬ income10.Sorted := by
  rw [income10_eq.1]
  refine ⟨by norm_num, ?_⟩
  norm_num [Sorted]

/-- Applying the formula **without re-ordering** gives a negative number, ≈ −0.015 (the book
obtains −0.0113 because of two arithmetic slips in the Lorenz areas, see
`gini_after10_book_arithmetic`). -/
theorem gini_after10_book_order : -0.0151 < income10.gini ∧ income10.gini < -0.0150 := by
  rw [income10_eq.1]; constructor <;> norm_num [gini, lorenzArea, total]

/-- The book's areas from its rounded cumulative shares: `Area₂ = (19.51% + 39.14%) × 20% / 2 =
5.865%` (the book has 5.433%) and `Area₄ = (61.35% + 83.77%) × 20% / 2 = 14.512%` (the book has
14.755%); with the correct areas, `A = 50.754%` and `1 − 2A = −0.01508`. -/
theorem gini_after10_book_arithmetic :
    (19.51 + 39.14 : ℚ) * 20 / 2 / 100 = 5.865 ∧ (61.35 + 83.77 : ℚ) * 20 / 2 / 100 = 14.512 ∧
      (1.951 + 5.865 + 10.049 + 14.512 + 18.377 : ℚ) = 50.754 ∧
      1 - 2 * (50.754 : ℚ) / 100 = -0.01508 := by
  norm_num

/-- The 10-year incomes re-ordered from poorest to richest (Q5, Q1, Q2, Q3, Q4). -/
def income10Sorted : Quintiles := ⟨income10.q5, income10.q1, income10.q2, income10.q3, income10.q4⟩

theorem income10Sorted_sorted : income10Sorted.Sorted := by
  unfold income10Sorted; rw [income10_eq.1]; norm_num [Sorted]

/-- **Corrected §3.2.5: the Gini coefficient after 10 years is ≈ 0.060** (not ≈ 0). -/
theorem gini_after10_sorted : 0.0602 < income10Sorted.gini ∧ income10Sorted.gini < 0.0604 := by
  unfold income10Sorted; rw [income10_eq.1]; constructor <;> norm_num [gini, lorenzArea, total]

/-! ## §4 and the charts: summary of the reduction in inequality -/

/-- Share of the poorest 40% after 10 years ≈ 39.1% (from 10%), and share of the formerly
richest 20% ≈ 16.2% (from 58%) — as stated in the "Main Conclusions" of the charts. -/
theorem shares10 :
    0.391 < (income10.q1 + income10.q2) / gdp10 ∧ (income10.q1 + income10.q2) / gdp10 < 0.392 ∧
      0.162 < income10.q5 / gdp10 ∧ income10.q5 / gdp10 < 0.163 := by
  rw [income10_eq.1]; norm_num [gdp10]

/-- **The chapter's conclusion, corrected and proved.** Under the book's assumptions (GDP path of
the growth model and the distribution rules of §2.2), the quintile Gini falls from 0.492 to
≈ 0.128 after 5 years and to ≈ 0.060 after 10 years: inequality falls strongly and
monotonically, but does not vanish. -/
theorem inequality_reduction :
    initialIncome.gini = 0.492 ∧ income5.gini < 0.1281 ∧ income10Sorted.gini < 0.0604 ∧
      income10Sorted.gini < income5.gini ∧ income5.gini < initialIncome.gini ∧
      0 < income10Sorted.gini := by
  obtain ⟨h5a, h5b⟩ := gini_after5
  obtain ⟨h10a, h10b⟩ := gini_after10_sorted
  have h0 := gini_initial.2
  refine ⟨h0, h5b, h10b, by linarith, by rw [h0]; linarith, by linarith⟩

end PublicCapitalism.Inequality
