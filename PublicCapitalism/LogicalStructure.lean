import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

set_option linter.style.header false

/-!
# Part VI — The Logical Structure of Public Capitalism

This file formalizes the three propositional arguments of Part VI of *Public Capitalism*
(Leandro Ribeiro Vasconcelos):

1. **Company A versus company B.** A Public Capitalism company `A` (which reinvests its
   profits) beats a normal capitalist company `B` (which distributes them) when the two are
   otherwise equal (`A_beats_B`).
2. **The economy of Public Capitalism is superior.** An economy in which Public Capitalism
   companies predominate is efficient; one in which vulgar-capitalist companies predominate
   is not (`item3`, `item4`, `publicCapitalism_economy_superior`).
3. **A richer economy that reduces poverty.** If Public Capitalism companies predominate,
   the economy is both dynamic/productive and reduces inequality and poverty
   (`richer_and_fairer`).

Besides checking that each deduction is valid, the formalization makes two things explicit
that are left implicit in the text:

* **A repair of the first argument.** Read literally, the premise
  `E(A,B) → (R(A) ↔ R(B))` together with the hypotheses `E(A,B)`, `S(A)` and `¬S(B)` and
  the second premise is *contradictory* (`book_premises_inconsistent`), so the conclusion
  follows trivially — and so would its opposite (`book_premises_prove_anything`). The cause is
  that "equal in everything" already includes the reinvestment policy. Replacing `E` by
  "equal in everything **except** the reinvestment policy" (`RepairedPremises`) removes the
  contradiction: the repaired premises have a model (`repaired_premises_consistent`) and still
  yield the book's conclusion (`A_beats_B_repaired`).
* **A quantitative model of the advantage.** In the section `ReinvestmentModel` the premise
  "an advantage gives better results" is *proved* in a simple compound-growth model: a company
  that reinvests all of its profit ends every year with strictly more capital than an otherwise
  identical company that pays out part of it (`reinvesting_firm_outperforms`), and the gap grows
  without bound (`capital_ratio_unbounded`).

The "bridge" premises that the book uses informally in its proofs ("efficient companies make
an economy efficient", "efficient companies make an economy dynamic and productive") are stated
as explicit hypotheses.
-/

namespace PublicCapitalism.Logic

/-! ## 1. Company A versus company B -/

section FirmComparison

variable {Firm : Type*}
  (E : Firm → Firm → Prop) -- `E(x,y)`: company `x` is equal to company `y` in everything
  (R : Firm → Prop) -- `R(x)`: company `x` obtains better results
  (V : Firm → Firm → Prop) -- `V(x,y)`: company `x` beats company `y` in competition
  (S : Firm → Prop) -- `S(x)`: company `x` reinvests its profits

/-- The three premises of Part VI, exactly as written in the book.

* `identity`    : `E(A,B) → (R(A) ↔ R(B))`
* `advantage`   : `(E(A,B) ∧ S(A) ∧ ¬S(B)) → (R(A) ∧ ¬R(B))`
* `competition` : `(R(A) ∧ ¬R(B)) → V(A,B)` -/
structure BookPremises (A B : Firm) : Prop where
  identity : E A B → (R A ↔ R B)
  advantage : E A B ∧ S A ∧ ¬ S B → R A ∧ ¬ R B
  competition : R A ∧ ¬ R B → V A B

/-- **The book's deduction (Part VI).** From the hypotheses `E(A,B)`, `S(A)`, `¬S(B)`:
step 4 (conjunction), step 5 (modus ponens with the second premise), step 6 (modus ponens
with the third premise) give `V(A,B)`. -/
theorem A_beats_B {A B : Firm} (h : BookPremises E R V S A B)
    (hE : E A B) (hSA : S A) (hSB : ¬ S B) : V A B :=
  h.competition (h.advantage ⟨hE, hSA, hSB⟩)

/-- **Audit: read literally, the premises contradict the hypotheses.**
`E(A,B)` gives `R(A) ↔ R(B)` (first premise), while the second premise gives
`R(A) ∧ ¬R(B)`. Both cannot hold. The reason is that "equal in everything" already
includes the reinvestment policy, so `E(A,B)` is incompatible with `S(A) ∧ ¬S(B)`. -/
theorem book_premises_inconsistent {A B : Firm} (h : BookPremises E R V S A B)
    (hE : E A B) (hSA : S A) (hSB : ¬ S B) : False := by
  obtain ⟨hRA, hRB⟩ := h.advantage ⟨hE, hSA, hSB⟩
  exact hRB ((h.identity hE).mp hRA)

/-- Consequence of the contradiction: under the literal premises *any* statement follows —
for instance, that `B` beats `A`. This is why the premises need the repair below. -/
theorem book_premises_prove_anything {A B : Firm} (h : BookPremises E R V S A B)
    (hE : E A B) (hSA : S A) (hSB : ¬ S B) (Q : Prop) : Q :=
  (book_premises_inconsistent E R V S h hE hSA hSB).elim

/-- **Repaired premises.** `Eₓ(A,B)` now means "`A` and `B` are equal in everything
**except, possibly, their reinvestment policy**" (ceteris paribus).

* `identity`    : `Eₓ(A,B) → (S(A) ↔ S(B)) → (R(A) ↔ R(B))` — same policy, same results
  (the principle of identity of the book, `A = A`);
* `advantage`   : `(Eₓ(A,B) ∧ S(A) ∧ ¬S(B)) → (R(A) ∧ ¬R(B))`;
* `competition` : `(R(A) ∧ ¬R(B)) → V(A,B)`. -/
structure RepairedPremises (Eₓ : Firm → Firm → Prop) (A B : Firm) : Prop where
  identity : Eₓ A B → (S A ↔ S B) → (R A ↔ R B)
  advantage : Eₓ A B ∧ S A ∧ ¬ S B → R A ∧ ¬ R B
  competition : R A ∧ ¬ R B → V A B

/-- **The book's conclusion from the repaired premises:** `A` beats `B`. -/
theorem A_beats_B_repaired {Eₓ : Firm → Firm → Prop} {A B : Firm}
    (h : RepairedPremises R V S Eₓ A B) (hE : Eₓ A B) (hSA : S A) (hSB : ¬ S B) :
    V A B :=
  h.competition (h.advantage ⟨hE, hSA, hSB⟩)

/-- With the repaired premises, the conclusion is not obtained "by explosion": `B` does
**not** beat `A` whenever beating is asymmetric in the obvious sense
(`V(x,y) → R(x) ∧ ¬R(y)`). -/
theorem B_does_not_beat_A_repaired {Eₓ : Firm → Firm → Prop} {A B : Firm}
    (h : RepairedPremises R V S Eₓ A B) (hE : Eₓ A B) (hSA : S A) (hSB : ¬ S B)
    (hV : ∀ x y, V x y → R x ∧ ¬ R y) : ¬ V B A := by
  intro hBA
  exact (hV B A hBA).2 (h.advantage ⟨hE, hSA, hSB⟩).1

end FirmComparison

/-- **The repaired premises are consistent**: there is an interpretation (two firms, `A`
reinvesting and `B` distributing) in which all premises and all hypotheses are true at
once. Hence the repaired argument is not vacuous. -/
theorem repaired_premises_consistent :
    ∃ (Firm : Type) (A B : Firm) (Eₓ V : Firm → Firm → Prop) (R S : Firm → Prop),
      RepairedPremises R V S Eₓ A B ∧ Eₓ A B ∧ S A ∧ ¬ S B ∧ V A B := by
  refine ⟨Bool, true, false, fun _ _ => True, fun x y => x = true ∧ y = false,
    fun x => x = true, fun x => x = true, ⟨?_, ?_, ?_⟩, trivial, rfl, by simp, by simp⟩
  · intro _ h; exact h
  · intro h; exact ⟨h.2.1, h.2.2⟩
  · intro _; exact ⟨rfl, rfl⟩

/-! ## 2. A quantitative model of the reinvestment advantage

The premise "if A receives an advantage that B does not have, then A obtains better results"
can be *proved* in a standard compound-growth model. A firm starts with capital `K₀`, earns a
return `r` per year on its capital and keeps (reinvests) a fraction `s ∈ [0,1]` of its profit,
paying out the rest. Its capital after `t` years is `K₀ (1 + s r)ᵗ`.

The Public Capitalism company reinvests everything (`s = 1`); a normal capitalist company
distributes part of its profit (`s < 1`).

Assumptions of the model (economic hypotheses, not theorems): the reinvested profit earns the
same return `r` as the existing capital (constant returns), and paying out dividends brings no
offsetting benefit to the firm. -/

section ReinvestmentModel

/-- A company in the reinvestment model. -/
structure FirmModel where
  /-- Initial capital. -/
  K₀ : ℝ
  /-- Annual return on capital (profit rate). -/
  r : ℝ
  /-- Retention ratio: the fraction of profit that is reinvested. -/
  s : ℝ

namespace FirmModel

/-- Capital of the firm after `t` years: `K₀ · (1 + s·r)ᵗ`. -/
def capital (f : FirmModel) (t : ℕ) : ℝ := f.K₀ * (1 + f.s * f.r) ^ t

/-- `Eₓ(a,b)` in the model: equal in everything except the reinvestment policy. -/
def EqualExceptReinvestment (a b : FirmModel) : Prop := a.K₀ = b.K₀ ∧ a.r = b.r

/-- `S(x)` in the model: the firm reinvests all of its profit. -/
def Reinvests (f : FirmModel) : Prop := f.s = 1

/-- `R(a)` relative to `b`, and `V(a,b)`: `a` ends every year (from year 1 on) with strictly
more capital than `b`. -/
def Outperforms (a b : FirmModel) : Prop := ∀ t : ℕ, 1 ≤ t → b.capital t < a.capital t

/-- **Principle of identity (A = A)** in the model: two firms equal in everything, including
the reinvestment policy, have identical capital at every date. -/
theorem identity_principle (a b : FirmModel) (hE : EqualExceptReinvestment a b)
    (hs : a.s = b.s) (t : ℕ) : a.capital t = b.capital t := by
  obtain ⟨hK, hr⟩ := hE
  simp [capital, hK, hr, hs]

/-- **The advantage premise, proved.** If `a` and `b` are equal except that `a` reinvests all of
its profit while `b` keeps only a fraction `s_b ∈ [0,1)`, and the return is positive, then `a` has
strictly more capital than `b` at the end of every year. -/
theorem reinvesting_firm_outperforms (a b : FirmModel) (hE : EqualExceptReinvestment a b)
    (hA : Reinvests a) (hb0 : 0 ≤ b.s) (hb1 : b.s < 1) (hr : 0 < a.r) (hK : 0 < a.K₀) :
    Outperforms a b := by
  obtain ⟨hK', hr'⟩ := hE
  intro t ht
  unfold capital
  rw [← hK', ← hr', hA, one_mul]
  have h0 : 0 ≤ 1 + b.s * a.r := by nlinarith
  have hlt : 1 + b.s * a.r < 1 + a.r := by nlinarith
  have hpow : (1 + b.s * a.r) ^ t < (1 + a.r) ^ t :=
    pow_lt_pow_left₀ hlt h0 (by omega)
  exact mul_lt_mul_of_pos_left hpow hK

/-- **The gap grows without bound.** For every factor `M`, after enough years the reinvesting
firm is more than `M` times larger than the firm that distributes part of its profit. -/
theorem capital_ratio_unbounded (a b : FirmModel) (hE : EqualExceptReinvestment a b)
    (hA : Reinvests a) (hb0 : 0 ≤ b.s) (hb1 : b.s < 1) (hr : 0 < a.r) (hK : 0 < a.K₀)
    (M : ℝ) : ∃ t : ℕ, M * b.capital t < a.capital t := by
  obtain ⟨hK', hr'⟩ := hE
  have hbpos : 0 < 1 + b.s * a.r := by nlinarith
  have hq : 1 < (1 + a.r) / (1 + b.s * a.r) := by
    rw [one_lt_div hbpos]; nlinarith
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt M hq
  refine ⟨t, ?_⟩
  unfold capital
  rw [← hK', ← hr', hA, one_mul]
  rw [div_pow] at ht
  have hpos : 0 < (1 + b.s * a.r) ^ t := pow_pos hbpos t
  rw [lt_div_iff₀ hpos] at ht
  calc M * (a.K₀ * (1 + b.s * a.r) ^ t) = a.K₀ * (M * (1 + b.s * a.r) ^ t) := by ring
    _ < a.K₀ * (1 + a.r) ^ t := mul_lt_mul_of_pos_left ht hK

open Classical in
/-- **The book's argument holds in the model.** Interpreting `Eₓ`, `S`, `R` and `V` as above,
the repaired premises of Part VI are all *true* (not assumed), so `A` beats `B`. -/
theorem part_VI_argument_holds_in_model (A B : FirmModel)
    (hE : EqualExceptReinvestment A B) (hA : Reinvests A) (hb0 : 0 ≤ B.s) (hb1 : B.s < 1)
    (hr : 0 < A.r) (hK : 0 < A.K₀) :
    RepairedPremises (fun x => Outperforms x (if x = A then B else A))
      (fun x y => Outperforms x y) Reinvests
      (fun x y => EqualExceptReinvestment x y ∧ 0 ≤ y.s ∧ y.s ≤ 1 ∧ 0 < x.r ∧ 0 < x.K₀)
      A B ∧ Outperforms A B := by
  have hAB : Outperforms A B := reinvesting_firm_outperforms A B hE hA hb0 hb1 hr hK
  have hBA : ¬ Outperforms B A := by
    intro h
    have h1 := h 1 le_rfl
    have h2 := hAB 1 le_rfl
    linarith
  have hne : A ≠ B := by
    intro h; subst h; exact hBA hAB
  refine ⟨⟨?_, ?_, ?_⟩, hAB⟩
  · intro _ hS
    have hB : Reinvests B := hS.mp hA
    unfold Reinvests at hB; exfalso; linarith
  · intro _
    refine ⟨by simpa using hAB, ?_⟩
    simpa [Ne.symm hne] using hBA
  · intro _; exact hAB

end FirmModel

end ReinvestmentModel

/-! ## 3. The economy of Public Capitalism is superior to the vulgar capitalist economy

The book uses a single variable `x` for both companies and economies. We first check the
argument in that literal form (items 3 and 4), with the bridge premises that the book uses in
the last step made explicit. Then we give a typed version with separate types for firms and
economies. -/

section LiteralEconomy

variable {X : Type*}
  (C : X → Prop) -- `C(x)`: `x` is a Public Capitalism company
  (N : X → Prop) -- `N(x)`: `x` is a company of vulgar capitalism
  (R : X → Prop) -- `R(x)`: `x` obtains better results (is more efficient)
  (P : X → Prop) -- `P(x)`: `x` is predominant in the economy
  (Eff : X → Prop) -- `E(x)`: the economy `x` is efficient

/-- **Item 3:** `(P(x) ∧ C(x)) → E(x)`, from `C(x) → R(x)` and the bridge premise
"efficient predominant companies make the economy efficient", `P(x) → R(x) → E(x)`. -/
theorem item3 (hC : ∀ x, C x → R x) (bridge : ∀ x, P x → R x → Eff x) :
    ∀ x, P x ∧ C x → Eff x :=
  fun x ⟨hP, hCx⟩ => bridge x hP (hC x hCx)

/-- **Item 4:** `(P(x) ∧ N(x)) → ¬E(x)`, from `N(x) → ¬R(x)` and the bridge premise
"inefficient predominant companies make the economy inefficient". -/
theorem item4 (hN : ∀ x, N x → ¬ R x) (bridge : ∀ x, P x → ¬ R x → ¬ Eff x) :
    ∀ x, P x ∧ N x → ¬ Eff x :=
  fun x ⟨hP, hNx⟩ => bridge x hP (hN x hNx)

/-- A consistency check implied by the premises: no company is both a Public Capitalism
company and a vulgar-capitalist company. -/
theorem not_both_kinds (hC : ∀ x, C x → R x) (hN : ∀ x, N x → ¬ R x) :
    ∀ x, ¬ (C x ∧ N x) :=
  fun x ⟨hCx, hNx⟩ => hN x hNx (hC x hCx)

end LiteralEconomy

section TypedEconomy

variable {Firm Economy : Type*}
  (C N R : Firm → Prop)
  (predominant : Economy → Firm → Prop) -- `P(e,f)`: firms like `f` predominate in `e`
  (Eff : Economy → Prop)

/-- **The economy of Public Capitalism is superior (typed version).** Assume that an economy is
efficient exactly when the firms predominating in it are efficient. Then an economy where Public
Capitalism companies predominate is efficient, an economy where vulgar-capitalist companies
predominate is not, and therefore the two economies differ in efficiency. -/
theorem publicCapitalism_economy_superior
    (hC : ∀ f, C f → R f) (hN : ∀ f, N f → ¬ R f)
    (bridge : ∀ e f, predominant e f → (Eff e ↔ R f))
    (e₁ e₂ : Economy) (f₁ f₂ : Firm)
    (h₁ : predominant e₁ f₁ ∧ C f₁) (h₂ : predominant e₂ f₂ ∧ N f₂) :
    Eff e₁ ∧ ¬ Eff e₂ :=
  ⟨(bridge e₁ f₁ h₁.1).mpr (hC f₁ h₁.2),
   fun h => hN f₂ h₂.2 ((bridge e₂ f₂ h₂.1).mp h)⟩

end TypedEconomy

/-! ## 4. Public Capitalism leads to a richer economy while reducing poverty -/

section RicherAndFairer

variable {X : Type*}
  (C R P : X → Prop)
  (O : X → Prop) -- `O(x)`: `x` operates with collectively owned means of production
  (G : X → Prop) -- `G(x)`: `x` reduces inequality and poverty
  (D : X → Prop) -- `D(x)`: `x` is dynamic and productive

/-- **The book's theorem:** `(P(x) ∧ C(x)) → (G(x) ∧ D(x))`, from
`C(x) → R(x)`, `C(x) → O(x)`, `O(x) → G(x)` and the bridge premise `R(x) → D(x)`
("efficient companies make an economy dynamic and productive"). -/
theorem richer_and_fairer (hC : ∀ x, C x → R x) (hCO : ∀ x, C x → O x)
    (hOG : ∀ x, O x → G x) (hRD : ∀ x, R x → D x) :
    ∀ x, P x ∧ C x → G x ∧ D x :=
  fun x ⟨_, hCx⟩ => ⟨hOG x (hCO x hCx), hRD x (hC x hCx)⟩

/-- **Remark (audit):** in the literal one-variable form, predominance `P(x)` is not used: the
conclusion already follows from `C(x)` alone. Predominance matters only when firms and economies
are distinguished, as in `richer_and_fairer_typed`. -/
theorem richer_and_fairer_without_predominance (hC : ∀ x, C x → R x)
    (hCO : ∀ x, C x → O x) (hOG : ∀ x, O x → G x) (hRD : ∀ x, R x → D x) :
    ∀ x, C x → G x ∧ D x :=
  fun x hCx => ⟨hOG x (hCO x hCx), hRD x (hC x hCx)⟩

end RicherAndFairer

section RicherAndFairerTyped

variable {Firm Economy : Type*}
  (C R O : Firm → Prop)
  (predominant : Economy → Firm → Prop)
  (G D : Economy → Prop)

/-- **Typed version.** If, in an economy, the predominant firms are Public Capitalism companies,
and if predominant firms that operate with collective property make the economy reduce poverty
and inequality, while predominant efficient firms make it dynamic and productive, then the
economy is both fairer and more productive. -/
theorem richer_and_fairer_typed (hC : ∀ f, C f → R f) (hCO : ∀ f, C f → O f)
    (bridgeG : ∀ e f, predominant e f → O f → G e)
    (bridgeD : ∀ e f, predominant e f → R f → D e)
    (e : Economy) (f : Firm) (hP : predominant e f) (hCf : C f) : G e ∧ D e :=
  ⟨bridgeG e f hP (hCO f hCf), bridgeD e f hP (hC f hCf)⟩

end RicherAndFairerTyped

end PublicCapitalism.Logic
