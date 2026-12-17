import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-!
# Proof of the Superiority of Public Capitalism Through Calculations and Mathematical Projections

Sections 1–4 of the chapter (Propositions A–D, the number of companies that receive investment,
the survival rate, and the conclusion).

**Units.** All money amounts are in **R$ billions** and are exact rational numbers (`ℚ`), so every
check below is an exact computation, not a floating-point one.

**What is proved here.**

* Proposition A: the tax revenue, the share of public security in GDP and the amount available
  for investment (`taxRevenue2022_approx`, `security_share_approx`, `investable_eq`).
* Proposition D: the range of market values of a large company and the middle scenario
  (`marketValue_range`, `middleScenario_eq`).
* §1: the number of companies in each scenario (`companies_conservative`, …) and, for **any**
  average value between R$0.6 and R$3 billion, the number of companies lies between 1,068 and
  5,341 (`companies_between`).
* §2: the number of surviving companies after five years at an 80% survival rate
  (`survivors_conservative`, …) and the general bound `survivors_between`.

**Convention on rounding.** The number of companies that can be *fully funded* is
`⌊investment / value⌋` (the floor), which is what the book obtains (5,341; 1,780; 1,068).
Survivors are rounded to the nearest integer (4,273; 1,424; 854), as in the book.

The empirical inputs (tax burden, survival rates, valuation multiples) are data taken from the
book's sources; Lean checks the arithmetic and the logical consequences, not the data.
-/

namespace PublicCapitalism.Investment

/-! ## Proposition A — tax burden and the amount available for investment -/

/-- Brazil's GDP in 2022, R$ billions (R$9.93 trillion). -/
def gdp2022 : ℚ := 9930

/-- Gross tax burden in 2022: 33.56% of GDP. -/
def taxBurden2022 : ℚ := 33.56 / 100

/-- Tax revenue in 2022 reported by the book: approximately R$3.33 trillion. -/
def taxRevenue2022 : ℚ := 3330

/-- Spending on public security in 2022: R$124.8 billion. -/
def securitySpending2022 : ℚ := 124.8

/-- Amount available for investment: tax revenue minus public security. -/
def investable : ℚ := taxRevenue2022 - securitySpending2022

/-- The reported tax revenue agrees with 33.56% of R$9.93 trillion (= R$3,332.5 billion) to
within R$3 billion. -/
theorem taxRevenue2022_approx : |taxBurden2022 * gdp2022 - taxRevenue2022| < 3 := by
  norm_num [taxBurden2022, gdp2022, taxRevenue2022, abs_lt]

/-- Public security spending is ≈ 1.26% of GDP (between 1.25% and 1.265%). -/
theorem security_share_approx :
    1.25 / 100 < securitySpending2022 / gdp2022 ∧ securitySpending2022 / gdp2022 < 1.265 / 100 := by
  norm_num [securitySpending2022, gdp2022]

/-- The amount available for investment is R$3,205.2 billion ≈ R$3.205 trillion. -/
theorem investable_eq : investable = 3205.2 := by
  norm_num [investable, taxRevenue2022, securitySpending2022]

/-- The value used in all later calculations: R$3.205 trillion. -/
def investment : ℚ := 3205

/-! ## Proposition B — company survival data -/

/-- Survival of new US establishments after 2 years (KNAUP, 2005). -/
def survival2y : ℚ := 66 / 100
/-- Survival after 4 years. -/
def survival4y : ℚ := 44 / 100
/-- Mortality after 5 years, 62%, i.e. survival 38%. -/
def survival5y : ℚ := 1 - 62 / 100
/-- **Hypothesis of the book** for large companies: 80% survival over five years. -/
def survivalLarge : ℚ := 80 / 100

/-- The survival data decrease with age, and the hypothetical rate for large companies (80%)
is higher than every survival rate observed for new companies. This is an *assumption* of the
model, justified in the book by the greater solidity of large companies. -/
theorem survival_data_ordered :
    survival5y < survival4y ∧ survival4y < survival2y ∧ survival2y < survivalLarge := by
  norm_num [survival5y, survival4y, survival2y, survivalLarge]

/-! ## Proposition D — market value of a large company -/

/-- Revenue threshold of a large company (BNDES): R$300 million = R$0.3 billion. -/
def largeRevenue : ℚ := 0.3

/-- Market value = revenue × multiple, with a multiple between 2 and 10:
R$0.6 billion to R$3 billion. -/
theorem marketValue_range : largeRevenue * 2 = 0.6 ∧ largeRevenue * 10 = 3 := by
  norm_num [largeRevenue]

/-- The three scenarios of §1: average value per company (R$ billions). -/
def valueLow : ℚ := 0.6
def valueMiddle : ℚ := 1.8
def valueHigh : ℚ := 3

/-- The middle scenario is the average of the two extremes. -/
theorem middleScenario_eq : valueMiddle = (valueLow + valueHigh) / 2 := by
  norm_num [valueMiddle, valueLow, valueHigh]

/-! ## §1 — Number of companies to receive investment -/

/-- Number of companies that can be fully funded with investment `I` at value `v` each. -/
def companies (I v : ℚ) : ℕ := ⌊I / v⌋₊

theorem companies_conservative : companies investment valueLow = 5341 := by
  norm_num [companies, investment, valueLow, Nat.floor_eq_iff]

theorem companies_middle : companies investment valueMiddle = 1780 := by
  norm_num [companies, investment, valueMiddle, Nat.floor_eq_iff]

theorem companies_optimistic : companies investment valueHigh = 1068 := by
  norm_num [companies, investment, valueHigh, Nat.floor_eq_iff]

/-- **General statement of §4 ("between 1,068 and 5,341 companies").** For *any* average value
per company between R$0.6 billion and R$3 billion, the number of companies funded by R$3.205
trillion lies between 1,068 and 5,341. -/
theorem companies_between (v : ℚ) (hlo : valueLow ≤ v) (hhi : v ≤ valueHigh) :
    1068 ≤ companies investment v ∧ companies investment v ≤ 5341 := by
  have hv : 0 < v := lt_of_lt_of_le (by norm_num [valueLow]) hlo
  constructor
  · rw [← companies_optimistic]
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_left (by norm_num [investment]) hv hhi
  · rw [← companies_conservative]
    apply Nat.floor_mono
    exact div_le_div_of_nonneg_left (by norm_num [investment]) (by norm_num [valueLow]) hlo

/-! ## §2 — Accounting for company success rates -/

/-- Expected number of survivors, rounded to the nearest integer. -/
def survivors (n : ℕ) (s : ℚ) : ℤ := round ((n : ℚ) * s)

theorem survivors_conservative : survivors 5341 survivalLarge = 4273 := by
  rw [survivors, round_eq, Int.floor_eq_iff]; norm_num [survivalLarge]

theorem survivors_middle : survivors 1780 survivalLarge = 1424 := by
  rw [survivors, round_eq, Int.floor_eq_iff]; norm_num [survivalLarge]

theorem survivors_optimistic : survivors 1068 survivalLarge = 854 := by
  rw [survivors, round_eq, Int.floor_eq_iff]; norm_num [survivalLarge]

/-- **General statement of §4 ("between 854 and 4,273 companies survive").** For every average
value per company in the range of Proposition D, the expected number of survivors lies between
854 and 4,273. -/
theorem survivors_between (v : ℚ) (hlo : valueLow ≤ v) (hhi : v ≤ valueHigh) :
    854 ≤ survivors (companies investment v) survivalLarge ∧
      survivors (companies investment v) survivalLarge ≤ 4273 := by
  obtain ⟨h1, h2⟩ := companies_between v hlo hhi
  have h1' : (1068 : ℚ) ≤ (companies investment v : ℚ) := by exact_mod_cast h1
  have h2' : (companies investment v : ℚ) ≤ 5341 := by exact_mod_cast h2
  constructor
  · rw [← survivors_optimistic, survivors, survivors, round_eq, round_eq]
    apply Int.floor_mono
    have : ((1068 : ℕ) : ℚ) = 1068 := by norm_num
    rw [this]
    nlinarith [show (0 : ℚ) ≤ survivalLarge by norm_num [survivalLarge]]
  · rw [← survivors_conservative, survivors, survivors, round_eq, round_eq]
    apply Int.floor_mono
    have : ((5341 : ℕ) : ℚ) = 5341 := by norm_num
    rw [this]
    nlinarith [show (0 : ℚ) ≤ survivalLarge by norm_num [survivalLarge]]

/-- **Summary of the chapter's conclusion (§4).** With R$3.205 trillion: between 1,068 and 5,341
companies receive investment, and between 854 and 4,273 survive after five years at 80%. -/
theorem section4_conclusion :
    companies investment valueHigh = 1068 ∧ companies investment valueLow = 5341 ∧
      survivors 1068 survivalLarge = 854 ∧ survivors 5341 survivalLarge = 4273 :=
  ⟨companies_optimistic, companies_conservative, survivors_optimistic, survivors_conservative⟩

end PublicCapitalism.Investment
