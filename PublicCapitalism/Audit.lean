import PublicCapitalism.Conclusions

/-!
# Audit

## 1. Axioms

The commands below print the axioms on which the main results depend. The expected output is
only the three standard axioms of Lean's mathematics library — `propext`, `Classical.choice` and
`Quot.sound` (or a subset of them). In particular **no `sorryAx`** (no unfinished proof) and no
`Lean.ofReduceBool` (no use of `native_decide`): every numerical check is done by the Lean
kernel itself (`decide +kernel`) or by `norm_num`.

## 2. Discrepancies found in the text (each one is a theorem)

* **Part VI, first argument.** Book: premises `E(A,B) → (R(A) ↔ R(B))` and `E(A,B) ∧ S(A) ∧ ¬S(B)
  → R(A) ∧ ¬R(B)`. Verified: contradictory when `E(A,B)` and `S(A) ∧ ¬S(B)` hold; repaired with
  "equal except the reinvestment policy". Theorems: `Logic.book_premises_inconsistent`,
  `Logic.A_beats_B_repaired`, `Logic.repaired_premises_consistent`.
* **Part VI, third argument.** Book: predominance `P(x)` used. Verified: not needed in the
  one-variable form. Theorems: `Logic.richer_and_fairer_without_predominance`.
* **Growth, year 1.** Book: "R$2.693 billion", "R$0.9046 billion", "R$779.8 million". Verified:
  R$2,693 billion, R$903.8 billion, R$779.0 billion (unit slips; 433 new companies is right).
  Theorems: `Growth.year1_reinvestment`.
* **Growth, year-1 rate.** Book: 26.43%. Verified: 26.438…% (≈ 26.44%). Theorems:
  `Growth.year1_growth_rate`.
* **Summary table, companies.** Book: "adding the new surviving companies". Verified: from year 2
  on the table adds 100% of new companies; year 1 uses a different rule. Theorems:
  `Growth.Table.companies_recurrence`, `Growth.Table.companies_year1`.
* **Summary table, year 8.** Book: 9,003 new companies. Verified: 15,906 / 1.8 ≈ 8,837. Theorems:
  `Growth.Table.newCompanies_year8_error`.
* **Summary table, year 9.** Book: total revenue 74,755. Verified: 26,946 × 2.79 ≈ 75,244.
  Theorems: `Growth.Table.totalRevenue_year9_error`.
* **Summary table, year 9.** Book: cumulative GDP 225,968. Verified: 150,213 + 74,755 = 224,968.
  Theorems: `Growth.Table.cumulativeGDP_year9_error`.
* **Analysis.** Book: surpasses the US "between Year 9 and Year 10". Verified: between years 8 and
  9 (table's cumulative GDP). Theorems: `Growth.Table.crossover_between_8_and_9`.
* **Cumulative GDP.** Book: sum of all past revenues. Verified: GDP is an annual flow; read as a
  flow, the table is still below the US in year 10; the uniform model overtakes in year 12.
  Theorems: `Growth.Params.cumulativeGDP_eq`, `Growth.Table.annualGDP_year10_below_us`,
  `Growth.bookModel_overtakes_in_year_12`.
* **Gini, starting value.** Book: 0.518. Verified: the same quintile formula gives 0.492 for the
  initial table. Theorems: `Inequality.gini_initial`.
* **Gini, 5 years.** Book: 0.12788. Verified: 0.12800… (difference due to rounded shares).
  Theorems: `Inequality.gini_after5`.
* **Gini, 10 years.** Book: −0.0113, read as "≈ 0". Verified: groups no longer ordered; ordered, G
  ≈ 0.060; unordered, −0.015 (two slips in the Lorenz areas). Theorems:
  `Inequality.income10_not_sorted`, `Inequality.gini_after10_sorted`,
  `Inequality.gini_after10_book_arithmetic`.
* **Money creation, growth.** Book: 33.42%. Verified: 33.4127…% (≈ 33.41%). Theorems:
  `MoneyCreation.growthRate_bounds`.
* **Money creation, §7.** Book: "R$13,247.88 trillion". Verified: R$13,247.88 billion. Theorems:
  `MoneyCreation.gdpFinal_eq`.

None of these discrepancies changes the *direction* of the book's conclusions: under the book's
assumptions, the projected GDP still overtakes US GDP and the Gini still falls strongly. They
change some of the dates and magnitudes.
-/

#print axioms PublicCapitalism.main_results
#print axioms PublicCapitalism.Logic.A_beats_B
#print axioms PublicCapitalism.Logic.A_beats_B_repaired
#print axioms PublicCapitalism.Logic.book_premises_inconsistent
#print axioms PublicCapitalism.Logic.repaired_premises_consistent
#print axioms PublicCapitalism.Logic.FirmModel.part_VI_argument_holds_in_model
#print axioms PublicCapitalism.Logic.publicCapitalism_economy_superior
#print axioms PublicCapitalism.Logic.richer_and_fairer
#print axioms PublicCapitalism.Growth.Params.gdp_eventually_overtakes
#print axioms PublicCapitalism.Growth.bookModel_overtakes_in_year_12
#print axioms PublicCapitalism.Growth.bookModel_cumulative_crossover
#print axioms PublicCapitalism.Growth.Table.crossover_between_8_and_9
#print axioms PublicCapitalism.Inequality.Quintiles.gini_addNewIncome
#print axioms PublicCapitalism.Inequality.gini_after10_sorted
#print axioms PublicCapitalism.Inequality.inequality_reduction
#print axioms PublicCapitalism.MoneyCreation.summary_of_results
#print axioms PublicCapitalism.MoneyCreation.money_creation_noninflationary_iff
