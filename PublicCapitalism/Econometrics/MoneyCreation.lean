import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option linter.style.header false

/-!
# Initial Calculations of the GDP Impact of Creating Public Companies Through Money Creation and
# Public Borrowing

This file formalizes §1–§9 of the chapter, together with the mathematical content of
Conclusions Y and Z.

**What is proved.**

* §1–§7, the numbers: investment of 10% of GDP (R$993 billion), 552 companies, 442 survivors,
  revenue R$835.38 billion, multiplier 2.5, impact of the investment R$2,482.5 billion, total
  impact R$3,317.88 billion, final GDP R$13,247.88 billion, growth ≈ 33.41%
  (`summary_of_results`). The book rounds the growth rate to 33.42%; the exact value is
  33.4127…% (`growthRate_bounds`).
* §5.1, the Keynesian multiplier: the rounds of spending `ΔI, c·ΔI, c²·ΔI, …` add up to
  `ΔI/(1 − c)` (`multiplier_hasSum`, `spending_rounds_hasSum`); the multiplier exceeds 1 and
  increases with the marginal propensity to consume (`multiplier_gt_one`,
  `multiplier_strictMono`).
* A closed formula for the growth rate (without rounding the number of companies):
  `growth = s · (k + S (1 + g))`, where `s` is the investment as a share of GDP
  (`growthRate_closed_form`); for the book, `0.1 × (2.5 + 0.84) = 33.4%`.
* The "double dividend" of Conclusion Z: the total impact exceeds the multiplier effect alone by
  exactly the revenue of the surviving companies (`double_dividend`).
* Conclusions Y and Z on inflation, in the quantity theory of money (`P = M v / Q`): money creation
  does not raise the price level **if and only if** output grows at least in the same proportion
  as money (`no_inflation_iff`, `money_creation_noninflationary_iff`). This is the exact condition
  under which the book's claim "the increase in production itself would act as a natural
  counterweight to inflationary pressures" holds.

**Assumptions (economic hypotheses, as in the book):** the marginal propensity to consume is
0.6; revenue of the companies counts fully as additional GDP on top of the multiplier effect
(§8.1); no inflation, crowding-out or capacity limits are modelled in the GDP calculation.
-/

namespace PublicCapitalism.MoneyCreation

/-! ## §1–§7 The numbers of the chapter (R$ billions) -/

/-- §1.1 Brazil's GDP in 2022. -/
def gdp2022 : ℚ := 9930
/-- §1.2 Investment: 10% of GDP. -/
def investment : ℚ := 0.10 * gdp2022
/-- §2.1 Average value per company (middle scenario). -/
def valuePerCompany : ℚ := 1.8
/-- §2.2 Number of companies created, rounded to a whole number. -/
def companiesCreated : ℤ := round (investment / valuePerCompany)
/-- §3.1 Survival rate. -/
def survivalRate : ℚ := 0.8
/-- §3.2 Number of surviving companies, rounded. -/
def survivors : ℤ := round ((companiesCreated : ℚ) * survivalRate)
/-- §4.1 Growth rate of the companies. -/
def growthRate : ℚ := 0.05
/-- §4.2 Revenue per company in the first year: `V (1 + g)`. -/
def revenuePerCompany : ℚ := valuePerCompany * (1 + growthRate)
/-- §4.3 Total revenue of the surviving companies. -/
def totalRevenue : ℚ := (survivors : ℚ) * revenuePerCompany
/-- §5.1.1 Marginal propensity to consume. -/
def mpc : ℚ := 0.6
/-- §5.1.2 The Keynesian multiplier `k = 1 / (1 − MPC)`. -/
def multiplier (c : ℚ) : ℚ := 1 / (1 - c)
/-- §5.1.3 Increase in GDP due to the investment: `k · ΔI`. -/
def gdpIncreaseInvestment : ℚ := multiplier mpc * investment
/-- §5.2.2 Increase in GDP due to the companies' revenue. -/
def gdpIncreaseCompanies : ℚ := totalRevenue
/-- §5.3 Total impact on GDP in the first year. -/
def gdpIncreaseTotal : ℚ := gdpIncreaseInvestment + gdpIncreaseCompanies
/-- §6.2 GDP at the end of the year. -/
def gdpFinal : ℚ := gdp2022 + gdpIncreaseTotal
/-- §6.3 GDP growth rate. -/
def gdpGrowthRate : ℚ := gdpIncreaseTotal / gdp2022

theorem investment_eq : investment = 993 := by norm_num [investment, gdp2022]

/-- §2.2: `993 / 1.8 ≈ 551.67`, rounded to 552 companies. -/
theorem companiesCreated_eq : companiesCreated = 552 := by
  rw [companiesCreated, investment_eq, round_eq, Int.floor_eq_iff]
  norm_num [valuePerCompany]

/-- §3.2: `552 × 0.8 = 441.6`, rounded to 442 survivors. -/
theorem survivors_eq : survivors = 442 := by
  rw [survivors, companiesCreated_eq, round_eq, Int.floor_eq_iff]
  norm_num [survivalRate]

theorem revenuePerCompany_eq : revenuePerCompany = 1.89 := by
  norm_num [revenuePerCompany, valuePerCompany, growthRate]

/-- §4.3: `442 × 1.89 = R$835.38 billion`. -/
theorem totalRevenue_eq : totalRevenue = 835.38 := by
  rw [totalRevenue, survivors_eq, revenuePerCompany_eq]; norm_num

/-- §5.1.2: `k = 1 / (1 − 0.6) = 2.5`. -/
theorem multiplier_mpc : multiplier mpc = 2.5 := by norm_num [multiplier, mpc]

/-- §5.1.3: `2.5 × 993 = R$2,482.5 billion`. -/
theorem gdpIncreaseInvestment_eq : gdpIncreaseInvestment = 2482.5 := by
  rw [gdpIncreaseInvestment, multiplier_mpc, investment_eq]; norm_num

/-- §5.3: `2,482.5 + 835.38 = R$3,317.88 billion`. -/
theorem gdpIncreaseTotal_eq : gdpIncreaseTotal = 3317.88 := by
  rw [gdpIncreaseTotal, gdpIncreaseInvestment_eq, gdpIncreaseCompanies, totalRevenue_eq]
  norm_num

/-- §6.2: GDP at the end of the year, R$13,247.88 billion = R$13.24788 trillion (the summary in
§7 writes "R$13,247.88 trillion", a unit slip). -/
theorem gdpFinal_eq : gdpFinal = 13247.88 := by
  rw [gdpFinal, gdpIncreaseTotal_eq]; norm_num [gdp2022]

/-- §6.3: the growth rate is 33.4127…%: between 33.41% and 33.415%, so it rounds to **33.41%**
(the book writes 33.42%). -/
theorem growthRate_bounds : 0.3341 < gdpGrowthRate ∧ gdpGrowthRate < 0.33415 := by
  rw [gdpGrowthRate, gdpIncreaseTotal_eq]; norm_num [gdp2022]

/-- **§7 Summary of results**, all checked. -/
theorem summary_of_results :
    investment = 993 ∧ companiesCreated = 552 ∧ survivors = 442 ∧ totalRevenue = 835.38 ∧
      gdpIncreaseInvestment = 2482.5 ∧ gdpIncreaseCompanies = 835.38 ∧
      gdpIncreaseTotal = 3317.88 ∧ gdpFinal = 13247.88 ∧
      0.3341 < gdpGrowthRate ∧ gdpGrowthRate < 0.33415 :=
  ⟨investment_eq, companiesCreated_eq, survivors_eq, totalRevenue_eq, gdpIncreaseInvestment_eq,
    totalRevenue_eq, gdpIncreaseTotal_eq, gdpFinal_eq, growthRate_bounds.1, growthRate_bounds.2⟩

/-! ## §5.1 The Keynesian multiplier as a sum of spending rounds -/

/-- **The multiplier formula.** With a marginal propensity to consume `0 ≤ c < 1`, the
geometric series of spending rounds `1 + c + c² + ⋯` converges to `1 / (1 − c)`. -/
theorem multiplier_hasSum (c : ℝ) (h0 : 0 ≤ c) (h1 : c < 1) :
    HasSum (fun n : ℕ => c ^ n) (1 / (1 - c)) := by
  rw [one_div]; exact hasSum_geometric_of_lt_one h0 h1

/-- An initial injection `ΔI` generates spending `ΔI, c ΔI, c² ΔI, …`, whose total is
`ΔI / (1 − c) = k · ΔI` (§5.1.3). -/
theorem spending_rounds_hasSum (c ΔI : ℝ) (h0 : 0 ≤ c) (h1 : c < 1) :
    HasSum (fun n : ℕ => ΔI * c ^ n) (ΔI * (1 / (1 - c))) :=
  (multiplier_hasSum c h0 h1).mul_left ΔI

/-- For the book's values, the spending rounds add up to R$2,482.5 billion. -/
theorem book_spending_rounds :
    HasSum (fun n : ℕ => (993 : ℝ) * 0.6 ^ n) 2482.5 := by
  have h := spending_rounds_hasSum 0.6 993 (by norm_num) (by norm_num)
  have e : (993 : ℝ) * (1 / (1 - 0.6)) = 2482.5 := by norm_num
  rwa [e] at h

/-- The multiplier is greater than 1 when `0 < c < 1`. -/
theorem multiplier_gt_one (c : ℚ) (h0 : 0 < c) (h1 : c < 1) : 1 < multiplier c := by
  rw [multiplier, lt_div_iff₀ (by linarith)]; linarith

/-- The multiplier increases with the marginal propensity to consume. -/
theorem multiplier_strictMono {c₁ c₂ : ℚ} (h : c₁ < c₂) (h2 : c₂ < 1) :
    multiplier c₁ < multiplier c₂ := by
  unfold multiplier
  apply one_div_lt_one_div_of_lt <;> linarith

/-! ## A closed formula for the growth rate -/

/-- **Growth rate, closed form.** If a share `s` of GDP `Y` is invested in companies worth `V`
each (fractional number `s Y / V`), a fraction `S` survives and each survivor has revenue
`V (1 + g)`, then the growth rate of GDP is `s · (k + S (1 + g))`. It does not depend on `V`
or on `Y`. -/
theorem growthRate_closed_form (Y s V S g k : ℚ) (hY : Y ≠ 0) (hV : V ≠ 0) :
    (k * (s * Y) + (s * Y / V) * S * (V * (1 + g))) / Y = s * (k + S * (1 + g)) := by
  field_simp

/-- For the book: `0.1 × (2.5 + 0.8 × 1.05) = 0.334`, i.e. 33.4% (33.41% with the rounding
of the number of companies). -/
theorem growthRate_book_closed_form : (0.1 : ℚ) * (2.5 + 0.8 * 1.05) = 0.334 := by norm_num

/-- Without any multiplier effect (`k = 1`, only the injection itself), growth would be
`0.1 × (1 + 0.84) = 18.4%`; the multiplier contributes the difference. -/
theorem growthRate_without_multiplier : (0.1 : ℚ) * (1 + 0.8 * 1.05) = 0.184 := by norm_num

/-! ## Conclusion Z — the "double dividend" -/

/-- **Double dividend.** The total impact equals the multiplier effect plus the revenue of the
surviving companies; hence it is strictly larger than the multiplier effect alone whenever the
companies have positive revenue. -/
theorem double_dividend (k ΔI TR : ℚ) (hTR : 0 < TR) : k * ΔI < k * ΔI + TR := by linarith

theorem double_dividend_book : gdpIncreaseInvestment < gdpIncreaseTotal ∧
    gdpIncreaseTotal - gdpIncreaseInvestment = totalRevenue := by
  rw [gdpIncreaseTotal, gdpIncreaseCompanies, totalRevenue_eq, gdpIncreaseInvestment_eq]
  norm_num

/-! ## Conclusions Y and Z — money creation and inflation (quantity theory of money) -/

/-- Price level in the quantity equation `M v = P Q`: `P = M v / Q`. -/
def priceLevel (M v Q : ℚ) : ℚ := M * v / Q

/-- **No inflation if and only if output keeps pace with money.** With constant velocity, the
price level does not rise when money goes from `M₀` to `M₁` and output from `Q₀` to `Q₁` exactly
when `M₁ / M₀ ≤ Q₁ / Q₀`. -/
theorem no_inflation_iff (M₀ M₁ Q₀ Q₁ v : ℚ) (hM₀ : 0 < M₀) (hQ₀ : 0 < Q₀) (hQ₁ : 0 < Q₁)
    (hv : 0 < v) :
    priceLevel M₁ v Q₁ ≤ priceLevel M₀ v Q₀ ↔ M₁ / M₀ ≤ Q₁ / Q₀ := by
  unfold priceLevel
  rw [div_le_div_iff₀ hQ₁ hQ₀, div_le_div_iff₀ hM₀ hQ₀]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Conclusion Z, made precise.** Creating new money `ΔM` (to fund public companies) is
non-inflationary if and only if the extra output `ΔQ` it generates grows output at least in the
same proportion: `ΔM / M ≤ ΔQ / Q`. The book's claim that production acts as "a natural
counterweight to inflationary pressures" is therefore true exactly in this case; whether the
condition holds in practice is an empirical question. -/
theorem money_creation_noninflationary_iff (M ΔM Q ΔQ v : ℚ) (hM : 0 < M) (hQ : 0 < Q)
    (hQ' : 0 < Q + ΔQ) (hv : 0 < v) :
    priceLevel (M + ΔM) v (Q + ΔQ) ≤ priceLevel M v Q ↔ ΔM / M ≤ ΔQ / Q := by
  rw [no_inflation_iff M (M + ΔM) Q (Q + ΔQ) v hM hQ hQ' hv, add_div, add_div, div_self hM.ne',
    div_self hQ.ne', add_le_add_iff_left]

/-- If money grows faster than output, prices rise (the risk acknowledged in Conclusion Y). -/
theorem inflation_of_money_outpaces_output (M ΔM Q ΔQ v : ℚ) (hM : 0 < M) (hQ : 0 < Q)
    (hQ' : 0 < Q + ΔQ) (hv : 0 < v) (h : ΔQ / Q < ΔM / M) :
    priceLevel M v Q < priceLevel (M + ΔM) v (Q + ΔQ) := by
  by_contra hle
  exact absurd ((money_creation_noninflationary_iff M ΔM Q ΔQ v hM hQ hQ' hv).mp
    (not_lt.mp hle)) (not_le.mpr h)

end PublicCapitalism.MoneyCreation
