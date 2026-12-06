module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Kaucic, Filippo Piccotto,
   Gabriele Sbaiz, Giorgio Valentinuz, "A hybrid level-based learning swarm algorithm with
   mutation operator for solving large-scale cardinality-constrained portfolio optimization
   problems", arXiv:2206.14760 (v1), https://arxiv.org/abs/2206.14760. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign

import Mathlib.Algebra.Order.Star.Real

/-!
# Portfolio Framework, Modified Sharpe Ratio, and Cardinality-Box-Turnover Constraints

Formalization of Section 2 (`ArXiv_KPS.tex:242-337`) of Kaucic, Piccotto, Sbaiz, and Valentinuz,
*A hybrid level-based learning swarm algorithm with mutation operator for solving large-scale
cardinality-constrained portfolio optimization problems* (`arXiv:2206.14760v1`), on
`EuclideanSpace ℝ (Fin n)`:

1. **Portfolio return, variance, volatility, and dominance** (Section 2.1, Eqs. (2.1)–(2.2),
   Definition 2.1):
   `portfolioReturn`, `portfolioVariance`, `portfolioRisk`, `IsPortfolioPreferred`, plus
   convexity, quadratic nonnegativity for positive semidefinite covariance matrices, and
   strict-partial-order properties.
2. **Sharpe and modified Sharpe ratios** (Section 2.2, Eqs. (2.3)–(2.4), Problems (2.10)–(2.11)):
   `sharpeRatio`, `modifiedSharpeRatio`, `portfolioObj`, and monotonicity coherence with
   `IsPortfolioPreferred` in both positive and negative excess-return regimes (showing how
   `sharpeRatio` reverses preference on negative excess returns while `modifiedSharpeRatio`
   preserves it).
3. **Real-world portfolio constraints and feasible sets** (Section 2.3, Eqs. (2.5)–(2.9)):
   `SatisfiesBudget`, `SatisfiesCardinality`, `SatisfiesBox`, `SatisfiesTurnover`,
   `mixedFeasibleSet`, `cardBoxSimplexSet` ($\mathcal{B}$), and `cardSemiContSimplexSet`,
   together with non-degenerate intended-domain witnesses.

## Main declarations

- `Papers.arxiv_2206_14760.portfolioReturn`, `Papers.arxiv_2206_14760.portfolioVariance`,
  `Papers.arxiv_2206_14760.portfolioRisk`, `Papers.arxiv_2206_14760.IsPortfolioPreferred`
- `Papers.arxiv_2206_14760.sharpeRatio`, `Papers.arxiv_2206_14760.modifiedSharpeRatio`,
  `Papers.arxiv_2206_14760.portfolioObj`,
  `Papers.arxiv_2206_14760.modifiedSharpeRatio_lt_of_isPortfolioPreferred`
- `Papers.arxiv_2206_14760.SatisfiesBudget`, `Papers.arxiv_2206_14760.SatisfiesCardinality`,
  `Papers.arxiv_2206_14760.SatisfiesBox`, `Papers.arxiv_2206_14760.SatisfiesTurnover`,
  `Papers.arxiv_2206_14760.mixedFeasibleSet`, `Papers.arxiv_2206_14760.cardBoxSimplexSet`,
  `Papers.arxiv_2206_14760.cardSemiContSimplexSet`
- `Papers.arxiv_2206_14760.IsOptimalPortfolio`, `Papers.arxiv_2206_14760.IsOptMinPortfolio`,
  `Papers.arxiv_2206_14760.isOptimalPortfolio_iff_isOptMinPortfolio`

## Source correspondence

- `ArXiv_KPS.tex` (`arXiv:2206.14760v1`), Section 2:
  - Eq. (2.1): `Papers.arxiv_2206_14760.portfolioReturn`
  - Eq. (2.2): `Papers.arxiv_2206_14760.portfolioRisk`
  - Definition 2.1 (ll. 261–263): `Papers.arxiv_2206_14760.IsPortfolioPreferred`
  - Eq. (2.3): `Papers.arxiv_2206_14760.sharpeRatio`
  - Eq. (2.4): `Papers.arxiv_2206_14760.modifiedSharpeRatio`
  - Eq. (2.5): `Papers.arxiv_2206_14760.SatisfiesBudget`
  - Eq. (2.7): `Papers.arxiv_2206_14760.SatisfiesCardinality`
  - Eq. (2.8): `Papers.arxiv_2206_14760.SatisfiesBox`
  - Eqs. (2.9) & (3.15): `Papers.arxiv_2206_14760.SatisfiesTurnover`,
    `Papers.arxiv_2206_14760.turnoverExcess`
  - Problems (2.10) and (2.11) (Remark 2.2, ll. 327–336):
    `Papers.arxiv_2206_14760.IsOptimalPortfolio`, `Papers.arxiv_2206_14760.IsOptMinPortfolio`,
    `Papers.arxiv_2206_14760.portfolioObj`,
    `Papers.arxiv_2206_14760.isOptimalPortfolio_iff_isOptMinPortfolio`

## Formalization Notes

None for Section 2 definitions and equivalences.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2206_14760

section ReturnAndRisk

variable {n : ℕ}

/-- Expected portfolio rate of return $\mu_p(x) = \sum_{i=1}^n x_i \mu_i$ for weight vector `x`
and asset expected returns `mu`. -/
@[nolint defsWithUnderscore]
def portfolioReturn (mu : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, x i * mu i

lemma portfolioReturn_def (mu : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    portfolioReturn mu x = ∑ i : Fin n, x i * mu i := by rfl

@[simp, grind =]
lemma portfolioReturn_apply (mu : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    portfolioReturn mu x = ∑ i : Fin n, x i * mu i := by rfl

/-- Linearity of `portfolioReturn` with respect to portfolio addition. -/
lemma portfolioReturn_add (mu : Fin n → ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    portfolioReturn mu (x + y) = portfolioReturn mu x + portfolioReturn mu y := by
  simp only [portfolioReturn, PiLp.add_apply, add_mul, Finset.sum_add_distrib]

/-- Homogeneity of `portfolioReturn` with respect to scalar multiplication. -/
lemma portfolioReturn_smul (mu : Fin n → ℝ) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    portfolioReturn mu (c • x) = c * portfolioReturn mu x := by
  simp only [portfolioReturn, PiLp.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Portfolio return variance $x^\top C x = \sum_{i,j} c_{ij} x_i x_j$ associated with covariance
matrix `C`. -/
@[nolint defsWithUnderscore]
def portfolioVariance (C : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, C i j * x i * x j

lemma portfolioVariance_def (C : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    portfolioVariance C x = ∑ i : Fin n, ∑ j : Fin n, C i j * x i * x j := by rfl

@[simp, grind =]
lemma portfolioVariance_apply (C : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    portfolioVariance C x = ∑ i : Fin n, ∑ j : Fin n, C i j * x i * x j := by rfl

/-- Expresses `portfolioVariance C x` as the quadratic form `x ⬝ᵥ C *ᵥ x`. -/
lemma portfolioVariance_eq_dotProduct_mulVec (C : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    portfolioVariance C x = dotProduct (fun i ↦ x i) (C *ᵥ fun i ↦ x i) := by
  simp only [portfolioVariance, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Nonnegativity of `portfolioVariance` for positive semidefinite covariance matrices `C`. -/
lemma portfolioVariance_nonneg_of_posSemidef {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ portfolioVariance C x := by
  rw [portfolioVariance_eq_dotProduct_mulVec]
  exact hC.dotProduct_mulVec_nonneg (fun i ↦ x i)

/-- Strict positivity of `portfolioVariance` for positive definite `C` and nonzero `x`. -/
lemma portfolioVariance_pos_of_posDef {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < portfolioVariance C x := by
  rw [portfolioVariance_eq_dotProduct_mulVec]
  have hx' : (fun i ↦ x i) ≠ 0 := fun h ↦ hx (by ext i; exact congrFun h i)
  exact hC.dotProduct_mulVec_pos hx'

/-- Portfolio volatility (standard deviation) $\sigma_p(x) = \sqrt{\sum_{i,j} c_{ij} x_i x_j}$. -/
@[nolint defsWithUnderscore]
noncomputable def portfolioRisk (C : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (portfolioVariance C x)

lemma portfolioRisk_def (C : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    portfolioRisk C x = Real.sqrt (portfolioVariance C x) := by rfl

/-- Nonnegativity of `portfolioRisk`. -/
lemma portfolioRisk_nonneg (C : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ portfolioRisk C x :=
  Real.sqrt_nonneg _

/-- Strict positivity of `portfolioRisk` for positive definite `C` and nonzero `x`. -/
lemma portfolioRisk_pos_of_posDef {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosDef)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) : 0 < portfolioRisk C x :=
  Real.sqrt_pos.mpr (portfolioVariance_pos_of_posDef hC hx)

/-- Squaring `portfolioRisk` recovers `portfolioVariance` when `C` is positive semidefinite. -/
lemma portfolioRisk_sq_of_posSemidef {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef)
    (x : EuclideanSpace ℝ (Fin n)) :
    portfolioRisk C x ^ 2 = portfolioVariance C x :=
  Real.sq_sqrt (portfolioVariance_nonneg_of_posSemidef hC x)

/-- Convexity of `portfolioVariance C` for positive semidefinite covariance matrices `C`. -/
lemma portfolioVariance_convex_le {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.PosSemidef)
    (x y : EuclideanSpace ℝ (Fin n)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    portfolioVariance C (a • x + b • y) ≤
      a * portfolioVariance C x + b * portfolioVariance C y := by
  let xv : Fin n → ℝ := fun i ↦ x i
  let yv : Fin n → ℝ := fun i ↦ y i
  have hsym : dotProduct yv (C *ᵥ xv) = dotProduct xv (C *ᵥ yv) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hC.isHermitian.isSymm.eq,
      dotProduct_comm]
  have h1 : portfolioVariance C (a • x + b • y) =
      a ^ 2 * portfolioVariance C x + b ^ 2 * portfolioVariance C y +
      2 * a * b * dotProduct xv (C *ᵥ yv) := by
    rw [portfolioVariance_eq_dotProduct_mulVec]
    have hlin : (fun i ↦ (a • x + b • y) i) = a • xv + b • yv := by rfl
    rw [hlin, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      dotProduct_add, add_dotProduct, add_dotProduct]
    simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym]
    dsimp only [xv, yv]
    rw [← portfolioVariance_eq_dotProduct_mulVec, ← portfolioVariance_eq_dotProduct_mulVec]
    ring
  have hdiff : 0 ≤ dotProduct (xv - yv) (C *ᵥ (xv - yv)) :=
    hC.dotProduct_mulVec_nonneg (xv - yv)
  have hexp : dotProduct (xv - yv) (C *ᵥ (xv - yv)) =
      portfolioVariance C x + portfolioVariance C y -
        2 * dotProduct xv (C *ᵥ yv) := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      hsym, portfolioVariance_eq_dotProduct_mulVec, portfolioVariance_eq_dotProduct_mulVec]
    ring
  have hdiff_mul : 0 ≤ a * b * (portfolioVariance C x + portfolioVariance C y -
      2 * dotProduct xv (C *ᵥ yv)) :=
    mul_nonneg (mul_nonneg ha hb) (hexp ▸ hdiff)
  have ha2 : a - a ^ 2 = a * b := by linear_combination -a * hab
  have hb2 : b - b ^ 2 = a * b := by linear_combination -b * hab
  have hid : a * portfolioVariance C x + b * portfolioVariance C y -
      portfolioVariance C (a • x + b • y) =
      a * b * (portfolioVariance C x + portfolioVariance C y -
        2 * dotProduct xv (C *ᵥ yv)) := by
    rw [h1]
    linear_combination (portfolioVariance C x) * ha2 + (portfolioVariance C y) * hb2
  linarith

/-- Mean-volatility portfolio dominance: portfolio `x` is preferred to portfolio `y` iff
`μ_p(x) ≥ μ_p(y)`, `σ_p(x) ≤ σ_p(y)`, and at least one inequality is strict. -/
@[nolint defsWithUnderscore]
def IsPortfolioPreferred (mu : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : Prop :=
  portfolioReturn mu y ≤ portfolioReturn mu x ∧
    portfolioRisk C x ≤ portfolioRisk C y ∧
    (portfolioReturn mu y < portfolioReturn mu x ∨ portfolioRisk C x < portfolioRisk C y)

lemma isPortfolioPreferred_def (mu : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    IsPortfolioPreferred mu C x y =
      (portfolioReturn mu y ≤ portfolioReturn mu x ∧
        portfolioRisk C x ≤ portfolioRisk C y ∧
        (portfolioReturn mu y < portfolioReturn mu x ∨ portfolioRisk C x < portfolioRisk C y)) := by
  rfl

@[simp, grind =]
lemma isPortfolioPreferred_iff {mu : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} :
    IsPortfolioPreferred mu C x y ↔
      portfolioReturn mu y ≤ portfolioReturn mu x ∧
        portfolioRisk C x ≤ portfolioRisk C y ∧
        (portfolioReturn mu y < portfolioReturn mu x ∨ portfolioRisk C x < portfolioRisk C y) := by
  rfl

/-- Irreflexivity of `IsPortfolioPreferred`. -/
lemma IsPortfolioPreferred.irrefl (mu : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ¬ IsPortfolioPreferred mu C x x := by
  rintro ⟨_, _, hlt | hlt⟩ <;> exact lt_irrefl _ hlt

/-- Asymmetry of `IsPortfolioPreferred`. -/
lemma IsPortfolioPreferred.asymm {mu : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hxy : IsPortfolioPreferred mu C x y) :
    ¬ IsPortfolioPreferred mu C y x := by
  rintro ⟨hmu', hsig', _⟩
  rcases hxy with ⟨hmu, hsig, hlt | hlt⟩
  · linarith
  · linarith

/-- Transitivity of `IsPortfolioPreferred`. -/
lemma IsPortfolioPreferred.trans {mu : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {x y z : EuclideanSpace ℝ (Fin n)} (hxy : IsPortfolioPreferred mu C x y)
    (hyz : IsPortfolioPreferred mu C y z) : IsPortfolioPreferred mu C x z := by
  rcases hxy with ⟨hmu1, hsig1, hst1⟩
  rcases hyz with ⟨hmu2, hsig2, hst2⟩
  refine ⟨hmu2.trans hmu1, hsig1.trans hsig2, ?_⟩
  rcases hst1 with h | h
  · exact Or.inl (lt_of_le_of_lt hmu2 h)
  · rcases hst2 with h2 | h2
    · exact Or.inl (lt_of_lt_of_le h2 hmu1)
    · exact Or.inr (lt_of_lt_of_le h hsig2)

end ReturnAndRisk

section ObjectiveFunctions

variable {n : ℕ}

/-- Classical Sharpe ratio $SR(x) = (\mu_p(x) - r_f) / \sigma_p(x)$ relative to risk-free rate
`rf`. -/
@[nolint defsWithUnderscore]
noncomputable def sharpeRatio (mu : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (rf : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (portfolioReturn mu x - rf) / portfolioRisk C x

lemma sharpeRatio_def (mu : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (rf : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    sharpeRatio mu C rf x = (portfolioReturn mu x - rf) / portfolioRisk C x := by rfl

/-- Modified Sharpe ratio $MSR(x) = (\mu_p(x) - r_f) / \sigma_p(x)^{\mathrm{sign}(\mu_p(x) - r_f)}$,
which coincides with `sharpeRatio` when excess return is nonnegative and multiplies negative excess
returns by portfolio volatility. -/
@[nolint defsWithUnderscore]
noncomputable def modifiedSharpeRatio (mu : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (rf : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (portfolioReturn mu x - rf) / portfolioRisk C x ^ Real.sign (portfolioReturn mu x - rf)

lemma modifiedSharpeRatio_def (mu : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (rf : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    modifiedSharpeRatio mu C rf x =
      (portfolioReturn mu x - rf) / portfolioRisk C x ^ Real.sign (portfolioReturn mu x - rf) := by
  rfl

/-- Piecewise characterization of `modifiedSharpeRatio` splitting on the sign of excess return
`portfolioReturn mu x - rf`. -/
lemma modifiedSharpeRatio_eq_ite (mu : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (rf : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    modifiedSharpeRatio mu C rf x =
      if 0 ≤ portfolioReturn mu x - rf then (portfolioReturn mu x - rf) / portfolioRisk C x
      else (portfolioReturn mu x - rf) * portfolioRisk C x := by
  rw [modifiedSharpeRatio_def]
  rcases lt_trichotomy (portfolioReturn mu x - rf) 0 with hneg | hzero | hpos
  · simp only [not_le.mpr hneg, ↓reduceIte, Real.sign_of_neg hneg, Real.rpow_neg_one,
      div_inv_eq_mul]
  · simp only [hzero, le_rfl, ↓reduceIte, zero_div]
  · simp only [hpos.le, ↓reduceIte, Real.sign_of_pos hpos, Real.rpow_one]

/-- When excess return is nonnegative, `modifiedSharpeRatio` equals `sharpeRatio`. -/
lemma modifiedSharpeRatio_eq_sharpeRatio_of_nonneg {mu : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {rf : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hex : 0 ≤ portfolioReturn mu x - rf) :
    modifiedSharpeRatio mu C rf x = sharpeRatio mu C rf x := by
  simp only [modifiedSharpeRatio_eq_ite, hex, ↓reduceIte, sharpeRatio_def]

/-- When excess return is negative, `modifiedSharpeRatio` equals excess return multiplied by
`portfolioRisk`. -/
lemma modifiedSharpeRatio_eq_mul_of_neg {mu : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {rf : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hex : portfolioReturn mu x - rf < 0) :
    modifiedSharpeRatio mu C rf x = (portfolioReturn mu x - rf) * portfolioRisk C x := by
  simp only [modifiedSharpeRatio_eq_ite, not_le.mpr hex, ↓reduceIte]

/-- When expected portfolio return equals `rf`, `modifiedSharpeRatio` is `0`. -/
lemma modifiedSharpeRatio_eq_zero_of_eq {mu : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {rf : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hex : portfolioReturn mu x = rf) :
    modifiedSharpeRatio mu C rf x = 0 := by
  simp only [modifiedSharpeRatio_def, hex, sub_self, zero_div]

/-- For positive portfolio volatility, `modifiedSharpeRatio` is nonnegative iff excess return is
nonnegative. -/
lemma modifiedSharpeRatio_nonneg_iff {mu : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    {rf : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hsig : 0 < portfolioRisk C x) :
    0 ≤ modifiedSharpeRatio mu C rf x ↔ 0 ≤ portfolioReturn mu x - rf := by
  by_cases h : 0 ≤ portfolioReturn mu x - rf
  · rw [modifiedSharpeRatio_eq_sharpeRatio_of_nonneg h, sharpeRatio]
    exact ⟨fun _ ↦ h, fun _ ↦ div_nonneg h hsig.le⟩
  · have hlt : portfolioReturn mu x - rf < 0 := not_le.mp h
    have hneg : (portfolioReturn mu x - rf) * portfolioRisk C x < 0 :=
      mul_neg_of_neg_of_pos hlt hsig
    rw [modifiedSharpeRatio_eq_mul_of_neg hlt]
    exact ⟨fun hle ↦ False.elim (not_le.mpr hneg hle), fun hle ↦ False.elim (h hle)⟩

/-- Minimization objective $f(x) = -MSR(x)$ reformulating modified Sharpe maximization as
minimization. -/
@[nolint defsWithUnderscore]
noncomputable def portfolioObj (mu : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (rf : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -modifiedSharpeRatio mu C rf x

lemma portfolioObj_def (mu : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (rf : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    portfolioObj mu C rf x = -modifiedSharpeRatio mu C rf x := by rfl

@[simp, grind =]
lemma portfolioObj_apply (mu : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (rf : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    portfolioObj mu C rf x = -modifiedSharpeRatio mu C rf x := by rfl

/-- Strict preference monotonicity of `modifiedSharpeRatio` across both positive and negative
excess returns whenever volatilities are positive and zero-excess-return ties break strictly on
return. -/
theorem modifiedSharpeRatio_lt_of_isPortfolioPreferred {mu : Fin n → ℝ}
    {C : Matrix (Fin n) (Fin n) ℝ} {rf : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (hpref : IsPortfolioPreferred mu C x y)
    (hsigx : 0 < portfolioRisk C x) (hsigy : 0 < portfolioRisk C y)
    (hnondeg : portfolioReturn mu x = rf → portfolioReturn mu y < portfolioReturn mu x) :
    modifiedSharpeRatio mu C rf y < modifiedSharpeRatio mu C rf x := by
  rcases hpref with ⟨hmu, hsig, hstrict⟩
  set ex := portfolioReturn mu x - rf
  set ey := portfolioReturn mu y - rf
  have hex : ey ≤ ex := sub_le_sub_right hmu rf
  by_cases hxp : 0 ≤ ex
  · by_cases hyp : 0 ≤ ey
    · rw [modifiedSharpeRatio_eq_sharpeRatio_of_nonneg hxp,
        modifiedSharpeRatio_eq_sharpeRatio_of_nonneg hyp, sharpeRatio, sharpeRatio]
      rcases hstrict with hlt | hlt
      · calc ey / portfolioRisk C y
            < ex / portfolioRisk C y := div_lt_div_of_pos_right (sub_lt_sub_right hlt rf) hsigy
          _ ≤ ex / portfolioRisk C x := div_le_div_of_nonneg_left hxp hsigx hsig
      · have hex_pos : 0 < ex := by
          rcases eq_or_lt_of_le hxp with heq | hpos
          · have hx0 : portfolioReturn mu x = rf := sub_eq_zero.mp heq.symm
            linarith [hnondeg hx0, show ey = portfolioReturn mu y - rf from rfl]
          · exact hpos
        calc ey / portfolioRisk C y
            ≤ ex / portfolioRisk C y := div_le_div_of_nonneg_right hex hsigy.le
          _ < ex / portfolioRisk C x := div_lt_div_of_pos_left hex_pos hsigx hlt
    · have hyneg : ey < 0 := not_le.mp hyp
      have hy_msr : modifiedSharpeRatio mu C rf y < 0 := by
        rw [modifiedSharpeRatio_eq_mul_of_neg hyneg]
        exact mul_neg_of_neg_of_pos hyneg hsigy
      have hx_msr : 0 ≤ modifiedSharpeRatio mu C rf x := by
        rw [modifiedSharpeRatio_eq_sharpeRatio_of_nonneg hxp, sharpeRatio]
        exact div_nonneg hxp hsigx.le
      exact hy_msr.trans_le hx_msr
  · have hxneg : ex < 0 := not_le.mp hxp
    have hyneg : ey < 0 := lt_of_le_of_lt hex hxneg
    rw [modifiedSharpeRatio_eq_mul_of_neg hyneg, modifiedSharpeRatio_eq_mul_of_neg hxneg]
    rcases hstrict with hlt | hlt
    · have h1 : ey * portfolioRisk C y < ex * portfolioRisk C y :=
        mul_lt_mul_of_pos_right (sub_lt_sub_right hlt rf) hsigy
      have h2 : ex * portfolioRisk C y ≤ ex * portfolioRisk C x :=
        mul_le_mul_of_nonpos_left hsig hxneg.le
      exact h1.trans_le h2
    · have h1 : ey * portfolioRisk C y ≤ ex * portfolioRisk C y :=
        mul_le_mul_of_nonneg_right hex hsigy.le
      have h2 : ex * portfolioRisk C y < ex * portfolioRisk C x :=
        mul_lt_mul_of_neg_left hlt hxneg
      exact h1.trans_lt h2

/-- Concrete positive-definite covariance witness showing that classical `sharpeRatio` can strictly
invert `IsPortfolioPreferred` under negative excess returns while `modifiedSharpeRatio` strictly
preserves it. -/
theorem exists_sharpeRatio_reverses_preference_while_modifiedSharpeRatio_respects :
    ∃ (mu : Fin 2 → ℝ) (C : Matrix (Fin 2) (Fin 2) ℝ) (rf : ℝ)
      (x y : EuclideanSpace ℝ (Fin 2)),
      C.PosDef ∧
      IsPortfolioPreferred mu C x y ∧
      sharpeRatio mu C rf x < sharpeRatio mu C rf y ∧
      modifiedSharpeRatio mu C rf y < modifiedSharpeRatio mu C rf x := by
  let mu : Fin 2 → ℝ := ![(-1 : ℝ), (-1 : ℝ)]
  let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 4]
  let rf : ℝ := 0
  let x : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hC : C.PosDef := (Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num)
  have hx_ret : portfolioReturn mu x = -1 := by
    simp [portfolioReturn, mu, x, Fin.sum_univ_two]
  have hy_ret : portfolioReturn mu y = -1 := by
    simp [portfolioReturn, mu, y, Fin.sum_univ_two]
  have hx_var : portfolioVariance C x = 1 := by
    simp [portfolioVariance, C, x, Fin.sum_univ_two]
  have hy_var : portfolioVariance C y = 4 := by
    simp [portfolioVariance, C, y, Fin.sum_univ_two]
  have hx_risk : portfolioRisk C x = 1 := by rw [portfolioRisk, hx_var, Real.sqrt_one]
  have hy_risk : portfolioRisk C y = 2 := by
    rw [portfolioRisk, hy_var, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨mu, C, rf, x, y, hC, ?_, ?_, ?_⟩
  · exact ⟨by linarith, by linarith, Or.inr (by linarith)⟩
  · rw [sharpeRatio, sharpeRatio, hx_ret, hy_ret, hx_risk, hy_risk]
    norm_num [rf]
  · rw [modifiedSharpeRatio_eq_mul_of_neg (by linarith),
      modifiedSharpeRatio_eq_mul_of_neg (by linarith),
      hx_ret, hy_ret, hx_risk, hy_risk]
    norm_num [rf]

end ObjectiveFunctions

section ConstraintsAndFeasibleSets

variable {n : ℕ}

/-- Full-investment budget constraint $\sum_{i=1}^n x_i = 1$. -/
@[nolint defsWithUnderscore]
def SatisfiesBudget (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∑ i : Fin n, x i = 1

lemma satisfiesBudget_def (x : EuclideanSpace ℝ (Fin n)) :
    SatisfiesBudget x = (∑ i : Fin n, x i = 1) := by rfl

@[simp, grind =]
lemma satisfiesBudget_iff {x : EuclideanSpace ℝ (Fin n)} :
    SatisfiesBudget x ↔ ∑ i : Fin n, x i = 1 := by rfl

/-- Cardinality constraint $\sum_{i=1}^n \mathbf{1}_{\delta_i} \le k$ on binary asset-selection
vector `delta : Fin n → Bool`. -/
@[nolint defsWithUnderscore]
def SatisfiesCardinality (k : ℕ) (delta : Fin n → Bool) : Prop :=
  (Finset.univ.filter fun i : Fin n ↦ delta i = true).card ≤ k

lemma satisfiesCardinality_def (k : ℕ) (delta : Fin n → Bool) :
    SatisfiesCardinality k delta =
      ((Finset.univ.filter fun i : Fin n ↦ delta i = true).card ≤ k) := by rfl

@[simp, grind =]
lemma satisfiesCardinality_iff {k : ℕ} {delta : Fin n → Bool} :
    SatisfiesCardinality k delta ↔
      (Finset.univ.filter fun i : Fin n ↦ delta i = true).card ≤ k := by rfl

/-- Equivalent `0/1` real-sum characterization of `SatisfiesCardinality`. -/
lemma satisfiesCardinality_iff_sum_ite (k : ℕ) (delta : Fin n → Bool) :
    SatisfiesCardinality k delta ↔
      (∑ i : Fin n, if delta i then (1 : ℝ) else 0) ≤ k := by
  rw [satisfiesCardinality_iff, Finset.sum_boole]
  norm_cast

/-- Semi-continuous box constraint $\delta_i l_i \le x_i \le \delta_i u_i$ for all coordinates `i`.
-/
@[nolint defsWithUnderscore]
def SatisfiesBox (l u : Fin n → ℝ) (delta : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ i : Fin n,
    (if delta i then l i else 0) ≤ x i ∧ x i ≤ (if delta i then u i else 0)

lemma satisfiesBox_def (l u : Fin n → ℝ) (delta : Fin n → Bool)
    (x : EuclideanSpace ℝ (Fin n)) :
    SatisfiesBox l u delta x =
      (∀ i : Fin n, (if delta i then l i else 0) ≤ x i ∧ x i ≤ (if delta i then u i else 0)) := by
  rfl

@[simp, grind =]
lemma satisfiesBox_iff {l u : Fin n → ℝ} {delta : Fin n → Bool}
    {x : EuclideanSpace ℝ (Fin n)} :
    SatisfiesBox l u delta x ↔
      ∀ i : Fin n,
        (if delta i then l i else 0) ≤ x i ∧ x i ≤ (if delta i then u i else 0) := by
  rfl

/-- Turnover excess $\psi(x) = \sum_{i=1}^n |x_i - x_{0,i}| - TR$ relative to current positions
`x₀` and maximum turnover rate `tr`. -/
@[nolint defsWithUnderscore]
def turnoverExcess (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i : Fin n, |x i - x₀ i|) - tr

lemma turnoverExcess_def (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    turnoverExcess x₀ tr x = (∑ i : Fin n, |x i - x₀ i|) - tr := by rfl

@[simp, grind =]
lemma turnoverExcess_apply (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    turnoverExcess x₀ tr x = (∑ i : Fin n, |x i - x₀ i|) - tr := by rfl

/-- Portfolio turnover rebalancing constraint $\sum_{i=1}^n |x_i - x_{0,i}| \le TR$. -/
@[nolint defsWithUnderscore]
def SatisfiesTurnover (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  turnoverExcess x₀ tr x ≤ 0

lemma satisfiesTurnover_def (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    SatisfiesTurnover x₀ tr x = (turnoverExcess x₀ tr x ≤ 0) := by rfl

@[simp, grind =]
lemma satisfiesTurnover_iff {x₀ : EuclideanSpace ℝ (Fin n)} {tr : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    SatisfiesTurnover x₀ tr x ↔ ∑ i : Fin n, |x i - x₀ i| ≤ tr := by
  rw [SatisfiesTurnover, turnoverExcess_apply, sub_nonpos]

/-- Full mixed-integer feasible set $\mathcal{F}$ of pairs `(δ, x)` satisfying budget, cardinality,
box, and turnover constraints. -/
@[nolint defsWithUnderscore]
def mixedFeasibleSet (l u : Fin n → ℝ) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ) :
    Set ((Fin n → Bool) × EuclideanSpace ℝ (Fin n)) :=
  {p | SatisfiesBudget p.2 ∧ SatisfiesCardinality k p.1 ∧
    SatisfiesBox l u p.1 p.2 ∧ SatisfiesTurnover x₀ tr p.2}

lemma mixedFeasibleSet_def (l u : Fin n → ℝ) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ) :
    mixedFeasibleSet l u k x₀ tr =
      {p | SatisfiesBudget p.2 ∧ SatisfiesCardinality k p.1 ∧
        SatisfiesBox l u p.1 p.2 ∧ SatisfiesTurnover x₀ tr p.2} := by rfl

@[simp, grind =]
lemma mem_mixedFeasibleSet_iff {l u : Fin n → ℝ} {k : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {tr : ℝ} {delta : Fin n → Bool} {x : EuclideanSpace ℝ (Fin n)} :
    (delta, x) ∈ mixedFeasibleSet l u k x₀ tr ↔
      SatisfiesBudget x ∧ SatisfiesCardinality k delta ∧
        SatisfiesBox l u delta x ∧ SatisfiesTurnover x₀ tr x := by
  rfl

/-- Semi-continuous box-simplex feasible set $\mathcal{B}(K)$ of vectors supported in `K` with
`x_i ∈ {0} ∪ [l_i, u_i]` for `i ∈ K` and `∑ x_i = 1`. -/
@[nolint defsWithUnderscore]
def cardBoxSimplexSet (K : Finset (Fin n)) (l u : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i, i ∈ K → x i = 0 ∨ (l i ≤ x i ∧ x i ≤ u i)) ∧
    (∀ i, i ∉ K → x i = 0) ∧ ∑ i : Fin n, x i = 1}

lemma cardBoxSimplexSet_def (K : Finset (Fin n)) (l u : Fin n → ℝ) :
    cardBoxSimplexSet K l u =
      {x | (∀ i, i ∈ K → x i = 0 ∨ (l i ≤ x i ∧ x i ≤ u i)) ∧
        (∀ i, i ∉ K → x i = 0) ∧ ∑ i : Fin n, x i = 1} := by rfl

@[simp, grind =]
lemma mem_cardBoxSimplexSet_iff {K : Finset (Fin n)} {l u : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cardBoxSimplexSet K l u ↔
      (∀ i, i ∈ K → x i = 0 ∨ (l i ≤ x i ∧ x i ≤ u i)) ∧
        (∀ i, i ∉ K → x i = 0) ∧ ∑ i : Fin n, x i = 1 := by
  rfl

/-- Canonical active support `supp(x) = {i | x_i ≠ 0}` as a `Finset (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def activeSupport (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i ↦ x i ≠ 0

@[simp, grind =]
lemma mem_activeSupport_iff {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ activeSupport x ↔ x i ≠ 0 := by
  classical simp [activeSupport]

/-- Global cardinality-constrained semi-continuous simplex of vectors `x` with at most `k` nonzero
entries, `x_i ∈ {0} ∪ [l_i, u_i]`, and `∑ x_i = 1`. -/
@[nolint defsWithUnderscore]
def cardSemiContSimplexSet (k : ℕ) (l u : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (Finset.univ.filter fun i ↦ x i ≠ 0).card ≤ k ∧
    (∀ i, x i = 0 ∨ (l i ≤ x i ∧ x i ≤ u i)) ∧ ∑ i : Fin n, x i = 1}

lemma cardSemiContSimplexSet_def (k : ℕ) (l u : Fin n → ℝ) :
    cardSemiContSimplexSet k l u =
      {x | (Finset.univ.filter fun i ↦ x i ≠ 0).card ≤ k ∧
        (∀ i, x i = 0 ∨ (l i ≤ x i ∧ x i ≤ u i)) ∧ ∑ i : Fin n, x i = 1} := by rfl

@[simp, grind =]
lemma mem_cardSemiContSimplexSet_iff {k : ℕ} {l u : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ cardSemiContSimplexSet k l u ↔
      (Finset.univ.filter fun i ↦ x i ≠ 0).card ≤ k ∧
        (∀ i, x i = 0 ∨ (l i ≤ x i ∧ x i ≤ u i)) ∧ ∑ i : Fin n, x i = 1 := by
  rfl

/-- Global optimality of `(delta, x)` for maximizing `modifiedSharpeRatio` over
`mixedFeasibleSet`. -/
@[nolint defsWithUnderscore]
def IsOptimalPortfolio (mu : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (rf : ℝ)
    (l u : Fin n → ℝ) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ)
    (delta : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (delta, x) ∈ mixedFeasibleSet l u k x₀ tr ∧
    ∀ delta' x', (delta', x') ∈ mixedFeasibleSet l u k x₀ tr →
      modifiedSharpeRatio mu C rf x' ≤ modifiedSharpeRatio mu C rf x

lemma isOptimalPortfolio_def (mu : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (rf : ℝ)
    (l u : Fin n → ℝ) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ)
    (delta : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) :
    IsOptimalPortfolio mu C rf l u k x₀ tr delta x =
      ((delta, x) ∈ mixedFeasibleSet l u k x₀ tr ∧
        ∀ delta' x', (delta', x') ∈ mixedFeasibleSet l u k x₀ tr →
          modifiedSharpeRatio mu C rf x' ≤ modifiedSharpeRatio mu C rf x) := by rfl

@[simp, grind =]
lemma isOptimalPortfolio_iff {mu : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ} {rf : ℝ}
    {l u : Fin n → ℝ} {k : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {tr : ℝ}
    {delta : Fin n → Bool} {x : EuclideanSpace ℝ (Fin n)} :
    IsOptimalPortfolio mu C rf l u k x₀ tr delta x ↔
      (delta, x) ∈ mixedFeasibleSet l u k x₀ tr ∧
        ∀ delta' x', (delta', x') ∈ mixedFeasibleSet l u k x₀ tr →
          modifiedSharpeRatio mu C rf x' ≤ modifiedSharpeRatio mu C rf x := by rfl

/-- Global optimality of `(delta, x)` for minimizing `portfolioObj` (`f(x) = -MSR(x)`) over
`mixedFeasibleSet`. -/
@[nolint defsWithUnderscore]
def IsOptMinPortfolio (mu : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (rf : ℝ)
    (l u : Fin n → ℝ) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ)
    (delta : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (delta, x) ∈ mixedFeasibleSet l u k x₀ tr ∧
    ∀ delta' x', (delta', x') ∈ mixedFeasibleSet l u k x₀ tr →
      portfolioObj mu C rf x ≤ portfolioObj mu C rf x'

lemma isOptMinPortfolio_def (mu : Fin n → ℝ) (C : Matrix (Fin n) (Fin n) ℝ) (rf : ℝ)
    (l u : Fin n → ℝ) (k : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ)
    (delta : Fin n → Bool) (x : EuclideanSpace ℝ (Fin n)) :
    IsOptMinPortfolio mu C rf l u k x₀ tr delta x =
      ((delta, x) ∈ mixedFeasibleSet l u k x₀ tr ∧
        ∀ delta' x', (delta', x') ∈ mixedFeasibleSet l u k x₀ tr →
          portfolioObj mu C rf x ≤ portfolioObj mu C rf x') := by rfl

@[simp, grind =]
lemma isOptMinPortfolio_iff {mu : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ} {rf : ℝ}
    {l u : Fin n → ℝ} {k : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)} {tr : ℝ}
    {delta : Fin n → Bool} {x : EuclideanSpace ℝ (Fin n)} :
    IsOptMinPortfolio mu C rf l u k x₀ tr delta x ↔
      (delta, x) ∈ mixedFeasibleSet l u k x₀ tr ∧
        ∀ delta' x', (delta', x') ∈ mixedFeasibleSet l u k x₀ tr →
          portfolioObj mu C rf x ≤ portfolioObj mu C rf x' := by rfl

/-- Equivalence between maximizing `modifiedSharpeRatio` and minimizing `portfolioObj` over
`mixedFeasibleSet`. -/
theorem isOptimalPortfolio_iff_isOptMinPortfolio (mu : Fin n → ℝ)
    (C : Matrix (Fin n) (Fin n) ℝ) (rf : ℝ) (l u : Fin n → ℝ) (k : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (tr : ℝ) (delta : Fin n → Bool)
    (x : EuclideanSpace ℝ (Fin n)) :
    IsOptimalPortfolio mu C rf l u k x₀ tr delta x ↔
      IsOptMinPortfolio mu C rf l u k x₀ tr delta x := by
  simp only [IsOptimalPortfolio, IsOptMinPortfolio, portfolioObj, neg_le_neg_iff]

/-- Every point `x ∈ cardBoxSimplexSet K l u` with `K.card ≤ k` and `SatisfiesTurnover x₀ tr x`
admits a binary selector `delta` with `(delta, x) ∈ mixedFeasibleSet l u k x₀ tr`. -/
theorem mem_mixedFeasibleSet_of_mem_cardBoxSimplexSet {K : Finset (Fin n)} {l u : Fin n → ℝ}
    {k : ℕ} (hK : K.card ≤ k) {x₀ : EuclideanSpace ℝ (Fin n)} {tr : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ cardBoxSimplexSet K l u)
    (hturn : SatisfiesTurnover x₀ tr x) :
    ∃ delta : Fin n → Bool, (delta, x) ∈ mixedFeasibleSet l u k x₀ tr := by
  classical
  rw [mem_cardBoxSimplexSet_iff] at hx
  let delta : Fin n → Bool := fun i ↦ decide (x i ≠ 0)
  refine ⟨delta, mem_mixedFeasibleSet_iff.mpr ⟨satisfiesBudget_iff.mpr hx.2.2, ?_, ?_, hturn⟩⟩
  · rw [satisfiesCardinality_iff]
    refine (Finset.card_le_card fun i hi ↦ ?_).trans hK
    simp only [Finset.mem_filter, Finset.mem_univ, delta, decide_eq_true_eq, true_and] at hi
    by_contra hiK
    exact hi (hx.2.1 i hiK)
  · rw [satisfiesBox_iff]
    intro i
    by_cases hxi : x i = 0
    · simp [delta, hxi]
    · have hiK : i ∈ K := by
        by_contra hiK
        exact hxi (hx.2.1 i hiK)
      rcases hx.1 i hiK with h0 | hlu
      · exact (hxi h0).elim
      · simpa [delta, hxi] using hlu

/-- Concrete non-degenerate `n = 4, k = 2` intended-domain witness inhabiting `mixedFeasibleSet`
with positive `portfolioReturn`, positive `modifiedSharpeRatio`, positive definite covariance
matrix, and strict box bounds `0 < l_i < u_i ≤ 1`. -/
theorem exists_nondegenerate_mixedFeasibleSet_witness :
    ∃ (mu l u : Fin 4 → ℝ) (C : Matrix (Fin 4) (Fin 4) ℝ)
      (x₀ x : EuclideanSpace ℝ (Fin 4)),
      C.PosDef ∧
      (∀ i, 0 < l i ∧ l i < u i ∧ u i ≤ 1) ∧
      ∃ delta : Fin 4 → Bool,
        (delta, x) ∈ mixedFeasibleSet l u 2 x₀ (1 / 2) ∧
        0 < portfolioReturn mu x ∧
        0 < modifiedSharpeRatio mu C 0 x := by
  let mu : Fin 4 → ℝ := ![0.08, 0.12, 0.05, 0.03]
  let l : Fin 4 → ℝ := ![0.1, 0.1, 0.1, 0.1]
  let u : Fin 4 → ℝ := ![0.8, 0.8, 0.8, 0.8]
  let C : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![0.04, 0.09, 0.05, 0.03]
  let x₀ : EuclideanSpace ℝ (Fin 4) := !₂[0.5, 0.5, 0, 0]
  let x : EuclideanSpace ℝ (Fin 4) := !₂[0.4, 0.6, 0, 0]
  let delta : Fin 4 → Bool := ![true, true, false, false]
  have hC : C.PosDef := (Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num)
  have hlu : ∀ i, 0 < l i ∧ l i < u i ∧ u i ≤ 1 := fun i ↦ by fin_cases i <;> norm_num [l, u]
  have hbudg : SatisfiesBudget x := by
    simp [SatisfiesBudget, x, Fin.sum_univ_four]
    norm_num
  have hcard : SatisfiesCardinality 2 delta := by
    rw [satisfiesCardinality_iff]
    decide
  have hbox : SatisfiesBox l u delta x := by
    intro i
    fin_cases i <;> simp [delta, l, u, x] <;> norm_num
  have hturn : SatisfiesTurnover x₀ (1 / 2) x := by
    rw [satisfiesTurnover_iff]
    simp [x, x₀, Fin.sum_univ_four]
    norm_num
  have hret : 0 < portfolioReturn mu x := by
    simp [portfolioReturn, mu, x, Fin.sum_univ_four]
    norm_num
  have hrisk : 0 < portfolioRisk C x := portfolioRisk_pos_of_posDef hC (by
    intro h0
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v 0) h0
    simp [x] at h0'
    norm_num at h0')
  have hmsr : 0 < modifiedSharpeRatio mu C 0 x := by
    rw [modifiedSharpeRatio_eq_sharpeRatio_of_nonneg (by linarith), sharpeRatio]
    exact div_pos (by linarith) hrisk
  exact ⟨mu, l, u, C, x₀, x, hC, hlu, delta, ⟨hbudg, hcard, hbox, hturn⟩, hret, hmsr⟩

end ConstraintsAndFeasibleSets

end Papers.arxiv_2206_14760
