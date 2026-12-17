# Public Capitalism — a Lean 4 formalization

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25345190.svg)](https://doi.org/10.5281/zenodo.25345190)
[![Lean Action CI](https://github.com/Leandro-Ribeiro-Vasconcelos/public-capitalism-lean4/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/Leandro-Ribeiro-Vasconcelos/public-capitalism-lean4/actions/workflows/lean_action_ci.yml)

Machine-checked verification, in [Lean 4](https://lean-lang.org/) with
[Mathlib](https://github.com/leanprover-community/mathlib4), of the logical and econometric
arguments of the book **_Public Capitalism_** by **Leandro Ribeiro Vasconcelos**:

* **Part VI — The Logical Structure of Public Capitalism**, and
* **Econometrics and Econometric Analyses of Public Capitalism**, from *Proof of the Superiority
  of Public Capitalism Through Calculations and Mathematical Projections* up to *Conclusion Z*.

Every result is proved, with **no `sorry`**, no `native_decide`, and only the three standard
axioms of Lean's mathematics library (`propext`, `Classical.choice`, `Quot.sound`) — see
[`PublicCapitalism/Audit.lean`](PublicCapitalism/Audit.lean).

## What is proved

| File | Book section | Main results |
|---|---|---|
| [`LogicalStructure.lean`](PublicCapitalism/LogicalStructure.lean) | Part VI | `A_beats_B`, `publicCapitalism_economy_superior`, `richer_and_fairer`; the repair `A_beats_B_repaired`; the compound-growth model `reinvesting_firm_outperforms`, `capital_ratio_unbounded` |
| [`Econometrics/Investment.lean`](PublicCapitalism/Econometrics/Investment.lean) | Proof of the Superiority …, §1–4 (Propositions A–D) | 1,068–5,341 companies (`companies_between`), 854–4,273 survivors (`survivors_between`) |
| [`Econometrics/GrowthModel.lean`](PublicCapitalism/Econometrics/GrowthModel.lean) | Direct Economic Growth …, Summary Table, Comparison with US GDP, Conclusion X | `gdp_eventually_overtakes` (for any parameters), `bookModel_overtakes_in_year_12`, audit of every column of the Summary Table |
| [`Econometrics/Inequality.lean`](PublicCapitalism/Econometrics/Inequality.lean) | Reducing Income Inequality over 5 and 10 Years (Gini) | `gini_after5` (≈ 0.128), `gini_after10_sorted` (≈ 0.060), `gini_nonneg_of_sorted`, `gini_addNewIncome` |
| [`Econometrics/MoneyCreation.lean`](PublicCapitalism/Econometrics/MoneyCreation.lean) | GDP Impact … Through Money Creation and Public Borrowing, Conclusions Y and Z | `summary_of_results` (growth 33.41%), `multiplier_hasSum`, `growthRate_closed_form`, `money_creation_noninflationary_iff` |
| [`Conclusions.lean`](PublicCapitalism/Conclusions.lean) | Conclusions X, Y, Z | the main theorem `PublicCapitalism.main_results` |

### Highlights

* **The reinvestment advantage is a theorem, not only an assumption.** In a compound-growth
  model, a company that reinvests all of its profit ends every year with strictly more capital
  than an otherwise identical company that pays out part of it, and the ratio between them grows
  without bound.
* **Overtaking does not depend on the particular numbers.** For any admissible parameters, if the
  internal growth rate of the public companies exceeds the US growth rate, Brazil's annual GDP
  eventually overtakes US GDP, whatever the initial gap. With the book's parameters this happens
  in year 12 (annual GDP) or between years 8 and 9 (the book's cumulative GDP).
* **What drives the fall in the Gini coefficient.** The Gini after growth is a weighted average of
  the initial Gini and the Gini of the rule used to distribute the new income; as the economy
  grows, it converges to the latter. If new income were distributed like current income, the Gini
  would not change, however large the growth.
* **The multiplier and inflation.** The Keynesian multiplier `1/(1 − c)` is proved as the sum of
  the rounds of spending, and money creation is shown to be non-inflationary (in the quantity
  theory of money) exactly when output grows at least in proportion to money.

### Discrepancies found

The formalization also found some slips in the text: a contradiction in the literal premises of
the first argument of Part VI (repaired), arithmetic errors in rows 8 and 9 of the Summary Table,
the crossover with US GDP (between years 8 and 9, not 9 and 10), a negative 10-year Gini caused by
not re-ordering the quintiles (≈ 0.060 once ordered), and some rounding and unit slips. None of
them reverses the direction of the book's conclusions. The full list, each item backed by a
theorem, is in [`Audit.lean`](PublicCapitalism/Audit.lean).

## What a proof assistant can and cannot do

Lean verifies that **the conclusions follow from the premises** and that **the calculations are
correct**. It cannot verify the **empirical premises** — the survival rate of 80%, the 5% internal
growth, the marginal propensity to consume of 0.6, that company revenue adds fully to GDP, the
rules for distributing new income, or the absence of physical and human-resource limits. These
appear in the code as explicit parameters and hypotheses, so that anyone can change them and see
which conclusions survive.

## Building

Requirements: [elan](https://github.com/leanprover/elan). The toolchain (`lean-toolchain`) is
Lean `v4.37.0-rc2` with Mathlib `v4.37.0-rc2`.

```bash
lake exe cache get          # download the compiled Mathlib
lake build                  # check every proof
lake env lean PublicCapitalism/Audit.lean   # print the axioms used
```

On a machine with limited memory, build the modules one at a time, e.g.
`lake build PublicCapitalism.LogicalStructure`.

## How to cite

Please cite the archived version on Zenodo:

> Vasconcelos, L. R. (2026). *Public Capitalism: a Lean 4 formalization of the logical
> structure and econometric projections of the book Public Capitalism* (software).
> Zenodo. https://doi.org/10.5281/zenodo.25345190

```bibtex
@software{vasconcelos_public_capitalism_lean4,
  author    = {Vasconcelos, Leandro Ribeiro},
  title     = {Public Capitalism: a Lean 4 formalization of the logical structure
               and econometric projections of the book Public Capitalism},
  year      = {2026},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25345190},
  url       = {https://doi.org/10.5281/zenodo.25345190}
}
```

The DOI above always resolves to the latest version; each release also has its own DOI
(v1.0.0: [10.5281/zenodo.25345191](https://doi.org/10.5281/zenodo.25345191)).
GitHub's **"Cite this repository"** button (from [`CITATION.cff`](CITATION.cff)) gives the
citation in APA and BibTeX.

## Author

Leandro Ribeiro Vasconcelos — author of *Public Capitalism*.

## License

The code is released under the [Apache License 2.0](LICENSE).
The book *Public Capitalism* is © Leandro Ribeiro Vasconcelos and is not covered by this
license.
