import PublicCapitalism.LogicalStructure
import PublicCapitalism.Econometrics.Investment
import PublicCapitalism.Econometrics.GrowthModel
import PublicCapitalism.Econometrics.Inequality
import PublicCapitalism.Econometrics.MoneyCreation

set_option linter.style.header false

/-!
# Conclusions X, Y and Z — what has been proved

This file collects the main machine-checked results in a single statement,
`PublicCapitalism.main_results`.

**Conclusion X** (growth with the tax revenue invested in public companies): with the book's
parameters, Brazil's annual GDP overtakes US GDP (growing at 2% a year) — in year 12 when the
80% survival rate is applied to every cohort and GDP is measured as an annual flow; between
years 8 and 9 with the book's "cumulative GDP". More importantly, overtaking happens for **any**
admissible parameters in which the companies' internal growth rate exceeds the US growth rate
(`Growth.Params.gdp_eventually_overtakes`).

**Inequality** (the Gini chapter): under the distribution rules of the book, the quintile Gini
falls from 0.492 to ≈ 0.128 in 5 years and to ≈ 0.060 in 10 years.

**Conclusion Y** (money creation / public borrowing): with the book's figures, GDP grows by
33.41% in the first year (R$9.93 → 13.25 trillion).

**Conclusion Z** (double dividend; inflation): total impact = multiplier effect + companies'
revenue; and money creation is non-inflationary exactly when output grows at least in proportion
to money (`MoneyCreation.money_creation_noninflationary_iff`).

**Part VI** (logic): in the compound-growth model, a company that reinvests all of its profit
outperforms an otherwise identical company that distributes part of it, and the gap grows
without bound.

**What a proof assistant cannot establish.** Lean checks that the conclusions follow from the
premises and that the calculations are right. It cannot check the *empirical* premises — that
public companies will in fact earn the assumed returns, survive at 80%, grow at 5% a year, that
their revenue adds fully to GDP, that the marginal propensity to consume is 0.6, that new income
will be distributed by the stated rules, or that physical and human-resource limits will not
bind. Those appear in the formalization as explicit parameters and hypotheses.
-/

namespace PublicCapitalism

open Logic Growth Inequality

/-- **Main theorem: the verified core of Part VI and of the econometric chapters.** -/
theorem main_results :
    -- Part VI: the reinvestment advantage, proved in the compound-growth model
    (∀ a b : FirmModel, a.EqualExceptReinvestment b → a.Reinvests → 0 ≤ b.s → b.s < 1 →
        0 < a.r → 0 < a.K₀ → a.Outperforms b) ∧
    (∀ a b : FirmModel, a.EqualExceptReinvestment b → a.Reinvests → 0 ≤ b.s → b.s < 1 →
        0 < a.r → 0 < a.K₀ → ∀ M : ℝ, ∃ t : ℕ, M * b.capital t < a.capital t) ∧
    -- Superiority chapter, §1–4: between 1,068 and 5,341 companies, 854 to 4,273 survivors
    (∀ v : ℚ, Investment.valueLow ≤ v → v ≤ Investment.valueHigh →
        1068 ≤ Investment.companies Investment.investment v ∧
          Investment.companies Investment.investment v ≤ 5341) ∧
    (∀ v : ℚ, Investment.valueLow ≤ v → v ≤ Investment.valueHigh →
        854 ≤ Investment.survivors (Investment.companies Investment.investment v)
            Investment.survivalLarge ∧
          Investment.survivors (Investment.companies Investment.investment v)
            Investment.survivalLarge ≤ 4273) ∧
    -- Conclusion X: Brazil's annual GDP overtakes US GDP, in year 12 with the book's parameters
    (∃ T : ℕ, usGDP usRate T < bookParams.gdp T) ∧
    (∀ t < 12, bookParams.gdp t < usGDP usRate t) ∧ usGDP usRate 12 < bookParams.gdp 12 ∧
    -- Inequality: Gini 0.492 → ≈ 0.128 (5 years) → ≈ 0.060 (10 years)
    initialIncome.gini = 0.492 ∧ income5.gini < 0.1281 ∧
    0 < income10Sorted.gini ∧ income10Sorted.gini < 0.0604 ∧
    -- Conclusion Y: growth of 33.41% in the first year with money creation
    0.3341 < MoneyCreation.gdpGrowthRate ∧ MoneyCreation.gdpGrowthRate < 0.33415 ∧
    -- Conclusion Z: the double dividend
    MoneyCreation.gdpIncreaseInvestment < MoneyCreation.gdpIncreaseTotal := by
  refine ⟨fun a b hE hA h0 h1 hr hK => FirmModel.reinvesting_firm_outperforms a b hE hA h0 h1 hr hK,
    fun a b hE hA h0 h1 hr hK => FirmModel.capital_ratio_unbounded a b hE hA h0 h1 hr hK,
    Investment.companies_between, Investment.survivors_between, bookModel_eventually_overtakes,
    bookModel_overtakes_in_year_12.1, bookModel_overtakes_in_year_12.2, gini_initial.2,
    gini_after5.2, ?_, gini_after10_sorted.2, MoneyCreation.growthRate_bounds.1,
    MoneyCreation.growthRate_bounds.2, MoneyCreation.double_dividend_book.1⟩
  have := gini_after10_sorted.1
  linarith

end PublicCapitalism
