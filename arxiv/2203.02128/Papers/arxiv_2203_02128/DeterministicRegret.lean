module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hisham Husain, Vu Nguyen, Anton van den
   Hengel, "Distributionally Robust Bayesian Optimization with $\varphi$-divergences",
   arXiv:2203.02128 (v1), https://arxiv.org/abs/2203.02128. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02128.DivergenceComparison

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# GP-UCB DRO Acquisitions, Robust Regret, and Deterministic Regret Bounds

Formalizes GP-UCB DRO acquisitions (`alphaChiSq`, `alphaTV`, `alphaKL`, `alphaPhi`,
empirical-context formulas Eqs. `eq:alpha_x2`, `eq:alpha_tv`, and the `Bool` counterexample for
literal Eq. `eq:alpha_kl`), cumulative distributionally robust regret `robustRegret`
(`eq:robust_regret`), per-round regret decompositions, and deterministic / observed-context
versions of Theorems 4 and 11 (and Theorem 14) from Sections 3.1–3.2 and Appendices B–C of
*Distributionally Robust Bayesian Optimization with $\varphi$-divergences* (`arXiv:2203.02128v1`),
under standard Lean axioms.

## Main declarations

* **GP-UCB DRO acquisitions**: `gpUcbSurrogate`, `alphaChiSq`,
  `alphaChiSq_empiricalContextMeasure`, `alphaTV`, `alphaTV_empiricalContextMeasure`, `alphaKL`,
  `alphaKL_empiricalContextMeasure`, `alphaPhi`, `alphaPhi_phiKL_eq_iSup`, `alphaKLLiteral`,
  `alphaKLLiteral_eq_avg_ucb_sub`, `counterexample_alphaKLLiteral_setting1_bool`.
* **Robust regret and per-round decompositions**: `robustInstantRegret`, `robustRegret`,
  `robustInstantRegret_le_of_subset_tv_alphaTV`, `robustInstantRegret_phiTV_le`,
  `robustInstantRegret_le_of_subset_tv_alphaPhi_tight`,
  `robustInstantRegret_le_of_subset_tv_alphaPhi`, `robustInstantRegret_phiChiSq_le_of_alphaChiSq`,
  `robustInstantRegret_phiChiSq_le_gammaChiSq_of_alphaChiSq`.
* **Deterministic and observed-context regret (Theorems 4, 11, and 14)**:
  `measurable_gpPosteriorVar_eval`, `measurable_gpPosteriorMean_snd`,
  `measurable_gpPosteriorStd_snd`, `detDrboMaxAcq`, `detDrboDriftBound`,
  `theorem4_phi_regret_deterministic_of_alphaTV`,
  `theorem11_tv_regret_deterministic`, `theorem11_tv_regret_observed_context`,
  `theorem4_phi_regret_deterministic_of_alphaPhi`,
  `theorem4_phi_regret_observed_context_of_alphaTV`,
  `theorem4_phi_regret_observed_context_of_alphaPhi`,
  `theorem4_chiSq_regret_deterministic_of_alphaChiSq`.

## Source correspondence

* Section 3.1 (`content/theory.tex:51-106`, Eqs. `eq:alpha_x2`, `eq:alpha_tv`, Algorithm 1):
  Section 1.
* Section 3.2 (`content/theory.tex:166-197`, Eq. `eq:robust_regret`, Theorem 4): Sections 2–3.
* Appendices B–C (`content/appendix_August.tex:166-236, 252-272, 320-335`, Theorem 11, Theorem 14,
  Eq. `eq:alpha_kl`): Sections 1–3.

## Formalization Notes

* `content/appendix_August.tex:332` (`eq:alpha_kl`, `arXiv:2203.02128v1`): placing the empirical
  average inside the outer `E_{p_t}[exp(-·/λ)]` collapses `alphaKLLiteral` to the non-robust
  average UCB minus `λ ε` and selects `x_stoch = true` on Setting 1 (`Bool`)
  (`counterexample_alphaKLLiteral_setting1_bool`); the valid KL acquisition `alphaKL` evaluates
  `exp(-(μ + √β σ)/λ)` pointwise inside `E_{p_t}` (`alphaPhi_phiKL_eq_iSup`).
-/

public section
noncomputable section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal Pointwise Topology

namespace Papers.arxiv_2203_02128

section Helpers

private lemma nonempty_of_prob {C : Type*} [MeasurableSpace C] (p : Measure C)
    [IsProbabilityMeasure p] : Nonempty C := by
  by_contra h
  exact zero_ne_one <| measure_empty.symm.trans (by
    rw [← Set.univ_eq_empty_iff.mpr (not_nonempty_iff.mp h)]
    exact measure_univ (μ := p))

private lemma integral_const_prob'' {C : Type*} [MeasurableSpace C] (μ : Measure C)
    [IsProbabilityMeasure μ] (a : ℝ) : ∫ _ : C, a ∂μ = a := by
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

private lemma integrable_of_bdd_meas'' {C : Type*} [MeasurableSpace C] (μ : Measure C)
    [IsFiniteMeasure μ] {h : C → ℝ} (hm : Measurable h) {m M : ℝ} (hle : ∀ c, m ≤ h c)
    (hge : ∀ c, h c ≤ M) : Integrable h μ :=
  Integrable.of_mem_Icc m M hm.aemeasurable (ae_of_all _ fun c ↦ ⟨hle c, hge c⟩)

private lemma integrable_of_abs_le {C : Type*} [MeasurableSpace C] (μ : Measure C)
    [IsFiniteMeasure μ] {h : C → ℝ} (hm : Measurable h) {B : ℝ} (hbd : ∀ c, |h c| ≤ B) :
    Integrable h μ :=
  integrable_of_bdd_meas'' μ hm (fun c ↦ (abs_le.mp (hbd c)).1) (fun c ↦ (abs_le.mp (hbd c)).2)

/-- Lower boundedness of the DRO expectation image `(q ↦ ∫ c, g c ∂q) '' phiDroBall φ p ε`
when `g` is measurable and bounded. -/
theorem bddBelow_worstCasePhiExpect {C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (ε : ℝ) {g : C → ℝ} (hm : Measurable g) {B : ℝ} (hbd : ∀ c, |g c| ≤ B) :
    BddBelow ((fun q ↦ ∫ c, g c ∂q) '' phiDroBall φ p ε) := ⟨-B, by
  rintro _ ⟨q, hq, rfl⟩
  have := ((mem_phiDroBall_iff φ p q ε).mp hq).1
  exact (integral_const_prob'' q (-B)).symm.trans_le (integral_mono (integrable_const _)
    (integrable_of_abs_le q hm hbd) fun c ↦ (abs_le.mp (hbd c)).1)⟩

private lemma worstCasePhiExpect_mono_abs {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (h1 : φ 1 = 0) {p : Measure C} [IsProbabilityMeasure p] (ε : ℝ) {g₁ g₂ : C → ℝ}
    (hm₁ : Measurable g₁) (hm₂ : Measurable g₂) {B₁ B₂ : ℝ} (hbd₁ : ∀ c, |g₁ c| ≤ B₁)
    (hbd₂ : ∀ c, |g₂ c| ≤ B₂) (hle : ∀ c, g₁ c ≤ g₂ c) :
    worstCasePhiExpect φ p ε g₁ ≤ worstCasePhiExpect φ p ε g₂ := by
  rw [worstCasePhiExpect_def, worstCasePhiExpect_def]
  refine le_csInf ⟨_, p, self_mem_phiDroBall h1 p ε, rfl⟩ ?_
  rintro _ ⟨q, hq, rfl⟩
  have := ((mem_phiDroBall_iff φ p q ε).mp hq).1
  exact (csInf_le (bddBelow_worstCasePhiExpect φ p ε hm₁ hbd₁) ⟨q, hq, rfl⟩).trans
    (integral_mono (integrable_of_abs_le q hm₁ hbd₁) (integrable_of_abs_le q hm₂ hbd₂) hle)

private lemma worstCasePhiExpect_le_integral_abs {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (h1 : φ 1 = 0) {p : Measure C} [IsProbabilityMeasure p] (ε : ℝ) {g : C → ℝ}
    (hm : Measurable g) {B : ℝ} (hbd : ∀ c, |g c| ≤ B) :
    worstCasePhiExpect φ p ε g ≤ ∫ c, g c ∂p :=
  worstCasePhiExpect_le_integral (self_mem_phiDroBall h1 p ε)
    (bddBelow_worstCasePhiExpect φ p ε hm hbd)

private lemma range_sub_range_le_two_mul {C : Type*} [Nonempty C] {g : C → ℝ} {B : ℝ}
    (hbd : ∀ c, |g c| ≤ B) :
    0 ≤ (⨆ c, g c) - (⨅ c, g c) ∧ (⨆ c, g c) - (⨅ c, g c) ≤ 2 * B :=
  ⟨sub_nonneg.mpr (ciInf_le_ciSup ⟨-B, by rintro _ ⟨c, rfl⟩; exact (abs_le.mp (hbd c)).1⟩
    ⟨B, by rintro _ ⟨c, rfl⟩; exact (abs_le.mp (hbd c)).2⟩),
    by linarith [ciSup_le fun c ↦ (abs_le.mp (hbd c)).2, le_ciInf fun c ↦ (abs_le.mp (hbd c)).1]⟩

private lemma measurable_matrix_det' {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}
    (M : Ω → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable[m] fun ω ↦ M ω i j) :
    Measurable[m] fun ω ↦ (M ω).det := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact Finset.measurable_sum _ fun σ _ ↦
    Measurable.const_mul (Finset.measurable_prod _ fun i _ ↦ hM (σ i) i) _

private lemma measurable_matrix_inv' {Ω : Type*} {m : MeasurableSpace Ω} {n : ℕ}
    (M : Ω → Matrix (Fin n) (Fin n) ℝ) (hM : ∀ i j, Measurable[m] fun ω ↦ M ω i j) :
    ∀ i j, Measurable[m] fun ω ↦ (M ω)⁻¹ i j := fun i j ↦ by
  simp_rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul,
    Matrix.adjugate_apply]
  exact (measurable_matrix_det' M hM).inv.mul (measurable_matrix_det' _ fun r c ↦ by
    by_cases hr : r = j <;> simp [hr, Matrix.updateRow_self, hM r c])

end Helpers

/-! ### 1. GP-UCB DRO Acquisitions and Empirical Bridges -/

section Acquisitions

/-- GP-UCB surrogate `μ x c + √β * σ x c`. -/
def gpUcbSurrogate {X C : Type*} (μ σ : X → C → ℝ) (β : ℝ) (x : X) (c : C) : ℝ :=
  μ x c + Real.sqrt β * σ x c

theorem gpUcbSurrogate_def {X C : Type*} (μ σ : X → C → ℝ) (β : ℝ) (x : X) (c : C) :
    gpUcbSurrogate μ σ β x c = μ x c + Real.sqrt β * σ x c := by rfl

@[simp, grind =]
theorem gpUcbSurrogate_apply {X C : Type*} (μ σ : X → C → ℝ) (β : ℝ) (x : X) (c : C) :
    gpUcbSurrogate μ σ β x c = μ x c + Real.sqrt β * σ x c := by rfl

theorem measurable_gpUcbSurrogate {X C : Type*} [MeasurableSpace C] {μ σ : X → C → ℝ} (β : ℝ)
    {x : X} (hμ : Measurable (μ x)) (hσ : Measurable (σ x)) :
    Measurable (gpUcbSurrogate μ σ β x) :=
  hμ.add (hσ.const_mul (Real.sqrt β))

/-- GP-UCB acquisition for $\chi^2$-divergence DRO (`eq:alpha_x2`). -/
def alphaChiSq {X C : Type*} [MeasurableSpace C] (p : Measure C) (ε : ℝ) (μ σ : X → C → ℝ)
    (β : ℝ) (x : X) : ℝ :=
  ∫ c, gpUcbSurrogate μ σ β x c ∂p - Real.sqrt (ε * ProbabilityTheory.variance (μ x) p)

theorem alphaChiSq_def {X C : Type*} [MeasurableSpace C] (p : Measure C) (ε : ℝ) (μ σ : X → C → ℝ)
    (β : ℝ) (x : X) :
    alphaChiSq p ε μ σ β x =
      ∫ c, gpUcbSurrogate μ σ β x c ∂p - Real.sqrt (ε * ProbabilityTheory.variance (μ x) p) := by
  rfl

/-- Empirical-context evaluation of `alphaChiSq` matching Eq. `eq:alpha_x2`. -/
theorem alphaChiSq_empiricalContextMeasure {X C : Type*} [MeasurableSpace C] {m : ℕ}
    (c_pts : Fin m → C) (ε : ℝ) {μ σ : X → C → ℝ} (β : ℝ) {x : X} (hμ : Measurable (μ x))
    (hσ : Measurable (σ x)) :
    let μ_bar : ℝ := (m : ℝ)⁻¹ * ∑ s : Fin m, μ x (c_pts s)
    alphaChiSq (empiricalContextMeasure c_pts) ε μ σ β x = (m : ℝ)⁻¹ * ∑ s : Fin m,
      (μ x (c_pts s) + Real.sqrt β * σ x (c_pts s)) -
        Real.sqrt (ε * ((m : ℝ)⁻¹ * ∑ s : Fin m, (μ x (c_pts s) - μ_bar) ^ 2)) := by
  intro _
  rw [alphaChiSq_def, integral_empiricalContextMeasure c_pts (measurable_gpUcbSurrogate β hμ hσ),
    ProbabilityTheory.variance_eq_integral hμ.aemeasurable,
    integral_empiricalContextMeasure c_pts hμ]
  congr 3
  exact integral_empiricalContextMeasure c_pts ((hμ.sub measurable_const).pow_const 2)

/-- GP-UCB acquisition for Total Variation DRO (`eq:alpha_tv`). -/
def alphaTV {X C : Type*} [MeasurableSpace C] (p : Measure C) (ε : ℝ) (μ σ : X → C → ℝ)
    (β : ℝ) (x : X) : ℝ :=
  ∫ c, gpUcbSurrogate μ σ β x c ∂p - (ε / 2) * ((⨆ c, μ x c) - (⨅ c, μ x c))

theorem alphaTV_def {X C : Type*} [MeasurableSpace C] (p : Measure C) (ε : ℝ) (μ σ : X → C → ℝ)
    (β : ℝ) (x : X) :
    alphaTV p ε μ σ β x =
      ∫ c, gpUcbSurrogate μ σ β x c ∂p - (ε / 2) * ((⨆ c, μ x c) - (⨅ c, μ x c)) := by rfl

/-- Empirical-context evaluation of `alphaTV` matching Eq. `eq:alpha_tv`. -/
theorem alphaTV_empiricalContextMeasure {X C : Type*} [MeasurableSpace C] {m : ℕ}
    (c_pts : Fin m → C) (ε : ℝ) {μ σ : X → C → ℝ} (β : ℝ) {x : X} (hμ : Measurable (μ x))
    (hσ : Measurable (σ x)) :
    alphaTV (empiricalContextMeasure c_pts) ε μ σ β x =
      (m : ℝ)⁻¹ * ∑ s : Fin m, (μ x (c_pts s) + Real.sqrt β * σ x (c_pts s)) -
        (ε / 2) * ((⨆ c, μ x c) - (⨅ c, μ x c)) := by
  rw [alphaTV_def, integral_empiricalContextMeasure c_pts (measurable_gpUcbSurrogate β hμ hσ)]
  rfl

/-- Corrected GP-UCB acquisition for KL-divergence DRO at dual multiplier `lam > 0`. -/
def alphaKL {X C : Type*} [MeasurableSpace C] (p : Measure C) (ε : ℝ) (μ σ : X → C → ℝ)
    (β lam : ℝ) (x : X) : ℝ :=
  klDualTerm p ε (gpUcbSurrogate μ σ β x) lam

theorem alphaKL_def {X C : Type*} [MeasurableSpace C] (p : Measure C) (ε : ℝ) (μ σ : X → C → ℝ)
    (β lam : ℝ) (x : X) :
    alphaKL p ε μ σ β lam x = klDualTerm p ε (gpUcbSurrogate μ σ β x) lam := by rfl

/-- Empirical-context evaluation of `alphaKL`. -/
theorem alphaKL_empiricalContextMeasure {X C : Type*} [MeasurableSpace C] {m : ℕ}
    (c_pts : Fin m → C) (ε : ℝ) {μ σ : X → C → ℝ} (β lam : ℝ) {x : X} (hμ : Measurable (μ x))
    (hσ : Measurable (σ x)) :
    alphaKL (empiricalContextMeasure c_pts) ε μ σ β lam x =
      -lam * ε - lam * Real.log ((m : ℝ)⁻¹ * ∑ s : Fin m,
        Real.exp (-(μ x (c_pts s) + Real.sqrt β * σ x (c_pts s)) / lam)) := by
  rw [alphaKL_def, klDualTerm_def, integral_empiricalContextMeasure c_pts
    (h := fun c ↦ Real.exp (-gpUcbSurrogate μ σ β x c / lam))
    (Real.continuous_exp.measurable.comp ((measurable_gpUcbSurrogate β hμ hσ).neg.div_const lam))]
  simp only [gpUcbSurrogate_apply]

/-- General $\varphi$-divergence GP-UCB acquisition. -/
def alphaPhi {X C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C) (ε : ℝ)
    (μ σ : X → C → ℝ) (β : ℝ) (x : X) : ℝ :=
  worstCasePhiExpect φ p ε (gpUcbSurrogate μ σ β x)

theorem alphaPhi_def {X C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C) (ε : ℝ)
    (μ σ : X → C → ℝ) (β : ℝ) (x : X) :
    alphaPhi φ p ε μ σ β x = worstCasePhiExpect φ p ε (gpUcbSurrogate μ σ β x) := by rfl

/-- Strong duality equating `alphaPhi phiKL` with the supremum of `alphaKL` over `λ > 0`. -/
theorem alphaPhi_phiKL_eq_iSup {X C : Type*} [MeasurableSpace C] {p : Measure C}
    [IsProbabilityMeasure p] {ε : ℝ} (hε : 0 < ε) {μ σ : X → C → ℝ} (β : ℝ) {x : X}
    (hμ : Measurable (μ x)) (hσ : Measurable (σ x)) {m M : ℝ}
    (hm : ∀ c, m ≤ gpUcbSurrogate μ σ β x c) (hM : ∀ c, gpUcbSurrogate μ σ β x c ≤ M) :
    alphaPhi phiKL p ε μ σ β x = ⨆ lam : {l : ℝ // 0 < l}, alphaKL p ε μ σ β lam.1 x :=
  worstCasePhiExpect_phiKL_eq hε (measurable_gpUcbSurrogate β hμ hσ) hm hM

/-- Literal Eq. `eq:alpha_kl` (`content/appendix_August.tex:332`) with constant integrand. -/
def alphaKLLiteral {X C : Type*} [MeasurableSpace C] (p : Measure C) (ε : ℝ) {m : ℕ}
    (c_pts : Fin m → C) (μ σ : X → C → ℝ) (β lam : ℝ) (x : X) : ℝ := -lam * ε - lam * Real.log
  (∫ _c : C, Real.exp (-((m : ℝ)⁻¹ * ∑ s : Fin m, gpUcbSurrogate μ σ β x (c_pts s)) / lam) ∂p)

theorem alphaKLLiteral_def {X C : Type*} [MeasurableSpace C] (p : Measure C) (ε : ℝ) {m : ℕ}
    (c_pts : Fin m → C) (μ σ : X → C → ℝ) (β lam : ℝ) (x : X) :
    alphaKLLiteral p ε c_pts μ σ β lam x = -lam * ε - lam * Real.log (∫ _c : C,
      Real.exp (-((m : ℝ)⁻¹ * ∑ s : Fin m, gpUcbSurrogate μ σ β x (c_pts s)) / lam) ∂p) := by rfl

/-- `alphaKLLiteral` collapses to the non-robust average UCB minus `lam * ε` for `0 < lam`. -/
theorem alphaKLLiteral_eq_avg_ucb_sub {X C : Type*} [MeasurableSpace C] (p : Measure C)
    [IsProbabilityMeasure p] (ε : ℝ) {m : ℕ} (c_pts : Fin m → C)
    (μ σ : X → C → ℝ) (β : ℝ) {lam : ℝ} (hlam : 0 < lam) (x : X) :
    alphaKLLiteral p ε c_pts μ σ β lam x =
      (m : ℝ)⁻¹ * ∑ s : Fin m, gpUcbSurrogate μ σ β x (c_pts s) - lam * ε := by
  rw [alphaKLLiteral_def, integral_const_prob'', Real.log_exp]; field_simp [hlam.ne']; ring

/-- **Erratum counterexample for literal Eq. `eq:alpha_kl` (`content/appendix_August.tex:332`)**:
on Setting 1 `Bool` at zero uncertainty, maximizing `alphaKLLiteral` selects `x_stoch = true`. -/
theorem counterexample_alphaKLLiteral_setting1_bool (β : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    let c_pts : Fin 2 → Bool := ![true, false]; let p := empiricalContextMeasure c_pts
    let f : Bool → Bool → ℝ := fun x c ↦ if x then (if c then 3 else -1) else (1 / 2 : ℝ)
    IsMaxOn (alphaKLLiteral p 1 c_pts f 0 β lam) Set.univ true ∧
      ¬ IsMaxOn (alphaKLLiteral p 1 c_pts f 0 β lam) Set.univ false ∧
      IsMaxOn (alphaPhi phiKL p 1 f 0 β) Set.univ false ∧
      ¬ IsMaxOn (alphaPhi phiKL p 1 f 0 β) Set.univ true ∧
      IsMaxOn (alphaKL p 1 f 0 β 1) Set.univ false ∧
      ¬ IsMaxOn (alphaKL p 1 f 0 β 1) Set.univ true := by
  intro c_pts p f
  have hev : ∀ x : Bool,
      alphaKLLiteral p 1 c_pts f 0 β lam x = (if x then (1 : ℝ) else 1 / 2) - lam := fun x ↦ by
    rw [alphaKLLiteral_eq_avg_ucb_sub p 1 c_pts f 0 β hlam x, Fin.sum_univ_two]
    cases x <;> norm_num [c_pts, f]
  have hab := ablation_setting1_distinct_optima_bool
  have hpeq : alphaPhi phiKL p 1 f 0 β = fun x ↦ worstCasePhiExpect phiKL p 1 (f x) :=
    funext fun x ↦ by rw [alphaPhi_def, show gpUcbSurrogate f 0 β x = f x by ext; simp]
  have hkt : alphaKL p 1 f 0 β 1 true < -1 := by
    rw [alphaKL_empiricalContextMeasure c_pts 1 β 1 (measurable_of_finite _)
      (measurable_of_finite _), Fin.sum_univ_two]
    simp only [c_pts, f, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      Bool.false_eq_true, Pi.zero_apply, mul_zero, add_zero, Nat.cast_ofNat, div_one, neg_neg]
    linarith [Real.log_pos (by linarith [Real.exp_one_gt_d9, Real.exp_pos (-3 : ℝ)] :
      1 < (2 : ℝ)⁻¹ * (Real.exp (-3) + Real.exp 1))]
  have hkf : alphaKL p 1 f 0 β 1 false = -1 / 2 := by
    rw [alphaKL_empiricalContextMeasure c_pts 1 β 1 (measurable_of_finite _)
      (measurable_of_finite _), Fin.sum_univ_two]
    simp only [c_pts, f, Bool.false_eq_true, ↓reduceIte, Pi.zero_apply, mul_zero, add_zero,
      Nat.cast_ofNat, div_one]
    rw [show (2 : ℝ)⁻¹ * (Real.exp (-(1 / 2)) + Real.exp (-(1 / 2))) = Real.exp (-(1 / 2)) by
      ring, Real.log_exp]; norm_num
  refine ⟨fun y _ ↦ by cases y <;> [(simp [hev]; norm_num); exact le_rfl],
    fun h ↦ by have := h (Set.mem_univ true); simp [hev] at this; norm_num at this,
    hpeq ▸ hab.2.2.2.2.2.2.2.2.2.2.2.1, fun h ↦ hab.2.2.2.2.2.2.2.2.2.2.2.2 (hpeq ▸ h),
    isMaxOn_iff.mpr fun y _ ↦ by cases y <;> linarith,
    fun h ↦ by have := isMaxOn_iff.mp h false (Set.mem_univ _); linarith⟩

end Acquisitions

/-! ### 2. Robust Regret and Per-Round Decompositions -/

section PerRoundRegret

/-- Instantaneous distributionally robust regret. -/
def robustInstantRegret {X C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C) (ε : ℝ)
    (f : X → C → ℝ) (xStar x : X) : ℝ :=
  worstCasePhiExpect φ p ε (f xStar) - worstCasePhiExpect φ p ε (f x)

theorem robustInstantRegret_def {X C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (ε : ℝ) (f : X → C → ℝ) (xStar x : X) :
    robustInstantRegret φ p ε f xStar x =
      worstCasePhiExpect φ p ε (f xStar) - worstCasePhiExpect φ p ε (f x) := by rfl

theorem robustInstantRegret_nonneg {X C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : Measure C)
    (ε : ℝ) (f : X → C → ℝ) {xStar : X}
    (hmax : IsMaxOn (fun y ↦ worstCasePhiExpect φ p ε (f y)) Set.univ xStar) (x : X) :
    0 ≤ robustInstantRegret φ p ε f xStar x :=
  sub_nonneg.mpr (hmax (Set.mem_univ x))

theorem robustInstantRegret_eq_drboObjective_sub {X C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ)
    (p : Measure C) (ε : ℝ) (f : X → C → ℝ) {xStar : X}
    (hmax : IsMaxOn (fun y ↦ worstCasePhiExpect φ p ε (f y)) Set.univ xStar)
    (hbdd : BddAbove (Set.range fun y ↦ worstCasePhiExpect φ p ε (f y))) (x : X) :
    robustInstantRegret φ p ε f xStar x =
      drboObjective φ p ε f - worstCasePhiExpect φ p ε (f x) := by
  have : Nonempty X := ⟨xStar⟩
  rw [robustInstantRegret_def, drboObjective_def]
  congr 1
  exact le_antisymm (le_ciSup hbdd xStar) (ciSup_le fun y ↦ hmax (Set.mem_univ y))

/-- Cumulative distributionally robust regret `R_T(φ)` (`eq:robust_regret`). -/
def robustRegret {X C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : ℕ → Measure C) (ε : ℕ → ℝ)
    (f : X → C → ℝ) (xStar x : ℕ → X) (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range T, robustInstantRegret φ (p t) (ε t) f (xStar t) (x t)

theorem robustRegret_def {X C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : ℕ → Measure C)
    (ε : ℕ → ℝ) (f : X → C → ℝ) (xStar x : ℕ → X) (T : ℕ) :
    robustRegret φ p ε f xStar x T =
      ∑ t ∈ Finset.range T, robustInstantRegret φ (p t) (ε t) f (xStar t) (x t) := by rfl

@[simp, grind =]
theorem robustRegret_zero {X C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ)
    (p : ℕ → Measure C) (ε : ℕ → ℝ) (f : X → C → ℝ) (xStar x : ℕ → X) :
    robustRegret φ p ε f xStar x 0 = 0 := by simp [robustRegret_def]

@[simp, grind =]
theorem robustRegret_succ {X C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ)
    (p : ℕ → Measure C) (ε : ℕ → ℝ) (f : X → C → ℝ) (xStar x : ℕ → X) (T : ℕ) :
    robustRegret φ p ε f xStar x (T + 1) =
      robustRegret φ p ε f xStar x T + robustInstantRegret φ (p T) (ε T) f (xStar T) (x T) := by
  simp [robustRegret_def, Finset.sum_range_succ]

theorem robustRegret_Icc {X C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (p : ℕ → Measure C)
    (ε : ℕ → ℝ) (f : X → C → ℝ) (xStar x : ℕ → X) (T : ℕ) :
    (∑ t ∈ Finset.Icc 1 T,
      robustInstantRegret φ (p (t - 1)) (ε (t - 1)) f (xStar (t - 1)) (x (t - 1))) =
      robustRegret φ p ε f xStar x T := by
  induction T with
  | zero => simp
  | succ T ih => rw [Finset.sum_Icc_succ_top (by omega), ih, robustRegret_succ, Nat.add_sub_cancel]

private lemma abs_mu_le_of_conf {X C : Type*} {M β : ℝ} {f μ σ : X → C → ℝ}
    (hf_bd : ∀ x c, |f x c| ≤ M) (hσ_bd : ∀ x c, 0 ≤ σ x c ∧ σ x c ≤ 1)
    (hconf : ∀ x c, |μ x c - f x c| ≤ Real.sqrt β * σ x c) (x : X) (c : C) :
    |μ x c| ≤ M + Real.sqrt β := by
  have := abs_sub_abs_le_abs_sub (μ x c) (f x c)
  linarith [mul_le_of_le_one_right (Real.sqrt_nonneg β) (hσ_bd x c).2, hconf x c, hf_bd x c]

private lemma integrable_ucb {X C : Type*} [MeasurableSpace C] (p : Measure C)
    [IsProbabilityMeasure p] {β M : ℝ} {f μ σ : X → C → ℝ} {x : X} (hμm : Measurable (μ x))
    (hσm : Measurable (σ x)) (hf_bd : ∀ x c, |f x c| ≤ M)
    (hσ_bd : ∀ x c, 0 ≤ σ x c ∧ σ x c ≤ 1)
    (hconf : ∀ x c, |μ x c - f x c| ≤ Real.sqrt β * σ x c) :
    Integrable (gpUcbSurrogate μ σ β x) p :=
  (integrable_of_abs_le p hμm (abs_mu_le_of_conf hf_bd hσ_bd hconf x)).add
    ((integrable_of_bdd_meas'' p hσm (fun c ↦ (hσ_bd x c).1)
      (fun c ↦ (hσ_bd x c).2)).const_mul _)

private lemma integral_gpUcbSurrogate_le {X C : Type*} [MeasurableSpace C] (p : Measure C)
    [IsProbabilityMeasure p] {β M : ℝ} {f μ σ : X → C → ℝ} {x : X} (hfm : Measurable (f x))
    (hμm : Measurable (μ x)) (hσm : Measurable (σ x)) (hf_bd : ∀ x c, |f x c| ≤ M)
    (hσ_bd : ∀ x c, 0 ≤ σ x c ∧ σ x c ≤ 1)
    (hconf : ∀ x c, |μ x c - f x c| ≤ Real.sqrt β * σ x c) :
    ∫ c, gpUcbSurrogate μ σ β x c ∂p ≤ ∫ c, f x c ∂p + 2 * Real.sqrt β * ∫ c, σ x c ∂p := by
  have hfi := integrable_of_abs_le p hfm (hf_bd x)
  have hσi := integrable_of_bdd_meas'' p hσm (fun c ↦ (hσ_bd x c).1) (fun c ↦ (hσ_bd x c).2)
  have h := integral_mono (integrable_ucb p hμm hσm hf_bd hσ_bd hconf)
    (hfi.add (hσi.const_mul (2 * Real.sqrt β))) fun c ↦ by
      dsimp only [Pi.add_apply]; rw [gpUcbSurrogate_apply]; linarith [(abs_le.mp (hconf x c)).2]
  change ∫ c, gpUcbSurrogate μ σ β x c ∂p ≤ ∫ c, f x c + 2 * Real.sqrt β * σ x c ∂p at h
  rwa [integral_add hfi (hσi.const_mul _), integral_const_mul] at h

private lemma integral_sub_mul_le_worstCase {C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    (h1 : φ 1 = 0) (p : Measure C) [IsProbabilityMeasure p] {ε Γε M : ℝ}
    (hsub : phiDroBall φ p ε ⊆ phiDroBall phiTV p Γε) (hΓ : 0 ≤ Γε) {g : C → ℝ}
    (hgm : Measurable g) (hg_bd : ∀ c, |g c| ≤ M) :
    ∫ c, g c ∂p - Γε * M ≤ worstCasePhiExpect φ p ε g := by
  have : Nonempty C := nonempty_of_prob p
  have hge : worstCasePhiExpect phiTV p Γε g ≤ worstCasePhiExpect φ p ε g := by
    rw [worstCasePhiExpect_def, worstCasePhiExpect_def]
    exact csInf_le_csInf (bddBelow_worstCasePhiExpect phiTV p Γε hgm hg_bd)
      ⟨_, p, self_mem_phiDroBall h1 p ε, rfl⟩ (Set.image_mono hsub)
  have htv := tvRangePenalty_le_worstCasePhiExpect (p := p) hΓ hgm
    ⟨-M, by rintro _ ⟨c, rfl⟩; exact (abs_le.mp (hg_bd c)).1⟩
    ⟨M, by rintro _ ⟨c, rfl⟩; exact (abs_le.mp (hg_bd c)).2⟩
  rw [tvRangePenalty_def] at htv; nlinarith [(range_sub_range_le_two_mul hg_bd).2]

section

variable {X C : Type*} [MeasurableSpace C] {p : Measure C} [IsProbabilityMeasure p] {ε β M : ℝ}
  {f μ σ : X → C → ℝ} (hfm : ∀ x, Measurable (f x)) (hμm : ∀ x, Measurable (μ x))
  (hσm : ∀ x, Measurable (σ x)) (hf_bd : ∀ x c, |f x c| ≤ M)
  (hσ_bd : ∀ x c, 0 ≤ σ x c ∧ σ x c ≤ 1) (hconf : ∀ x c, |μ x c - f x c| ≤ Real.sqrt β * σ x c)
  {xStar x_t : X}
include hfm hμm hσm hf_bd hσ_bd hconf

/-- Per-round regret decomposition for general `φ`-divergence using TV inclusion and `alphaTV`. -/
theorem robustInstantRegret_le_of_subset_tv_alphaTV {φ : ℝ → ℝ} (h1 : φ 1 = 0) {Γε : ℝ}
    (hsub : phiDroBall φ p ε ⊆ phiDroBall phiTV p Γε) (hΓ : 0 ≤ Γε)
    (hmax : IsMaxOn (alphaTV p Γε μ σ β) Set.univ x_t) :
    robustInstantRegret φ p ε f xStar x_t ≤
      2 * Real.sqrt β * ∫ c, σ x_t c ∂p + Γε * (2 * M + Real.sqrt β) := by
  have : Nonempty C := nonempty_of_prob p; have hμ_bd := abs_mu_le_of_conf hf_bd hσ_bd hconf
  have hs1 : ∫ c, f xStar c ∂p ≤ ∫ c, gpUcbSurrogate μ σ β xStar c ∂p := integral_mono
    (integrable_of_abs_le p (hfm xStar) (hf_bd xStar))
    (integrable_ucb p (hμm xStar) (hσm xStar) hf_bd hσ_bd hconf)
    fun c ↦ by rw [gpUcbSurrogate_apply]; linarith [(abs_le.mp (hconf xStar c)).1]
  have hmax_le := isMaxOn_iff.mp hmax xStar (Set.mem_univ _)
  rw [alphaTV_def, alphaTV_def] at hmax_le; rw [robustInstantRegret_def]
  have := integral_gpUcbSurrogate_le p (hfm x_t) (hμm x_t) (hσm x_t) hf_bd hσ_bd hconf
  have := integral_sub_mul_le_worstCase h1 p hsub hΓ (hfm x_t) (hf_bd x_t)
  have := worstCasePhiExpect_le_integral_abs (p := p) h1 ε (hfm xStar) (hf_bd xStar)
  nlinarith [(range_sub_range_le_two_mul (hμ_bd x_t)).1,
    (range_sub_range_le_two_mul (hμ_bd xStar)).2]

/-- Per-round regret decomposition for Total Variation (`alphaTV`). -/
theorem robustInstantRegret_phiTV_le (hε : 0 ≤ ε)
    (hmax : IsMaxOn (alphaTV p ε μ σ β) Set.univ x_t) :
    robustInstantRegret phiTV p ε f xStar x_t ≤
      2 * Real.sqrt β * ∫ c, σ x_t c ∂p + ε * (2 * M + Real.sqrt β) :=
  robustInstantRegret_le_of_subset_tv_alphaTV hfm hμm hσm hf_bd hσ_bd hconf phiTV_one
    Set.Subset.rfl hε hmax

/-- Tight per-round regret decomposition for general `φ`-divergence maximizing `alphaPhi`. -/
theorem robustInstantRegret_le_of_subset_tv_alphaPhi_tight {φ : ℝ → ℝ} (h1 : φ 1 = 0) {Γε : ℝ}
    (hsub : phiDroBall φ p ε ⊆ phiDroBall phiTV p Γε) (hΓ : 0 ≤ Γε)
    (hmax : IsMaxOn (alphaPhi φ p ε μ σ β) Set.univ x_t) :
    robustInstantRegret φ p ε f xStar x_t ≤ 2 * Real.sqrt β * ∫ c, σ x_t c ∂p + Γε * M := by
  have hμ_bd := abs_mu_le_of_conf hf_bd hσ_bd hconf
  have hucb_bd : ∀ x c, |gpUcbSurrogate μ σ β x c| ≤ M + 2 * Real.sqrt β := fun x c ↦ by
    rw [gpUcbSurrogate_apply, abs_le]
    have := mul_le_of_le_one_right (Real.sqrt_nonneg β) (hσ_bd x c).2
    have := mul_nonneg (Real.sqrt_nonneg β) (hσ_bd x c).1
    constructor <;> linarith [(abs_le.mp (hμ_bd x c)).1, (abs_le.mp (hμ_bd x c)).2]
  have hs1 := worstCasePhiExpect_mono_abs (p := p) h1 ε (hfm xStar)
    (measurable_gpUcbSurrogate β (hμm xStar) (hσm xStar)) (hf_bd xStar) (hucb_bd xStar)
    fun c ↦ by rw [gpUcbSurrogate_apply]; linarith [(abs_le.mp (hconf xStar c)).1]
  have hs2 := worstCasePhiExpect_le_integral_abs (p := p) h1 ε
    (measurable_gpUcbSurrogate β (hμm x_t) (hσm x_t)) (hucb_bd x_t)
  have hmax_le := isMaxOn_iff.mp hmax xStar (Set.mem_univ _)
  rw [alphaPhi_def, alphaPhi_def] at hmax_le; rw [robustInstantRegret_def]
  linarith [integral_gpUcbSurrogate_le p (hfm x_t) (hμm x_t) (hσm x_t) hf_bd hσ_bd hconf,
    integral_sub_mul_le_worstCase h1 p hsub hΓ (hfm x_t) (hf_bd x_t)]

/-- Coarser per-round regret decomposition for general `φ`-divergence maximizing `alphaPhi`. -/
theorem robustInstantRegret_le_of_subset_tv_alphaPhi {φ : ℝ → ℝ} (h1 : φ 1 = 0) {Γε : ℝ}
    (hsub : phiDroBall φ p ε ⊆ phiDroBall phiTV p Γε) (hΓ : 0 ≤ Γε)
    (hmax : IsMaxOn (alphaPhi φ p ε μ σ β) Set.univ x_t) :
    robustInstantRegret φ p ε f xStar x_t ≤
      2 * Real.sqrt β * ∫ c, σ x_t c ∂p + Γε * (2 * M + Real.sqrt β) := by
  obtain ⟨c₀⟩ := nonempty_of_prob p; have : 0 ≤ M := (abs_nonneg _).trans (hf_bd x_t c₀)
  linarith [robustInstantRegret_le_of_subset_tv_alphaPhi_tight (xStar := xStar) hfm hμm hσm hf_bd
    hσ_bd hconf h1 hsub hΓ hmax,
    mul_le_mul_of_nonneg_left (by linarith [Real.sqrt_nonneg β] : M ≤ 2 * M + Real.sqrt β) hΓ]

/-- Per-round regret decomposition for $\chi^2$-divergence when maximizing `alphaChiSq`. -/
theorem robustInstantRegret_phiChiSq_le_of_alphaChiSq (hε : 0 ≤ ε)
    (hmax : IsMaxOn (alphaChiSq p ε μ σ β) Set.univ x_t) :
    robustInstantRegret phiChiSq p ε f xStar x_t ≤
      2 * Real.sqrt β * ∫ c, σ x_t c ∂p + Real.sqrt ε * (M + Real.sqrt β) + M * gammaChiSq ε := by
  obtain ⟨c₀⟩ := nonempty_of_prob p; have : 0 ≤ M := (abs_nonneg _).trans (hf_bd x_t c₀)
  have hμ_bd := abs_mu_le_of_conf hf_bd hσ_bd hconf
  have hs1 := (worstCasePhiExpect_le_integral_abs (p := p) phiChiSq_one ε (hfm xStar)
    (hf_bd xStar)).trans (integral_mono (integrable_of_abs_le p (hfm xStar) (hf_bd xStar))
    (integrable_ucb p (hμm xStar) (hσm xStar) hf_bd hσ_bd hconf)
    fun c ↦ by rw [gpUcbSurrogate_apply]; linarith [(abs_le.mp (hconf xStar c)).1])
  have hmlp : MemLp (μ xStar) 2 p := MemLp.of_bound (hμm xStar).aestronglyMeasurable
    (M + Real.sqrt β) (ae_of_all _ fun c ↦ by simpa [Real.norm_eq_abs] using hμ_bd xStar c)
  have hsq : ∀ c, (μ xStar ^ 2) c ≤ (M + Real.sqrt β) ^ 2 := fun c ↦ by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hμ_bd xStar c) 2
  have hint : ∫ c, μ xStar c ^ 2 ∂p ≤ (M + Real.sqrt β) ^ 2 := (integral_mono
    (integrable_of_bdd_meas'' p ((hμm xStar).pow_const 2) (fun _ ↦ sq_nonneg _) hsq)
    (integrable_const _) hsq).trans_eq (integral_const_prob'' p _)
  have hvar_bd : ProbabilityTheory.variance (μ xStar) p ≤ (M + Real.sqrt β) ^ 2 := by
    rw [ProbabilityTheory.variance_eq_sub hmlp]; simp only [Pi.pow_apply]
    linarith [sq_nonneg (∫ c, μ xStar c ∂p)]
  have hsq_var : Real.sqrt (ε * ProbabilityTheory.variance (μ xStar) p) ≤
      Real.sqrt ε * (M + Real.sqrt β) := by
    rw [← Real.sqrt_sq (by linarith [Real.sqrt_nonneg β] : 0 ≤ M + Real.sqrt β),
      ← Real.sqrt_mul hε]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hvar_bd hε)
  have hmax_le := isMaxOn_iff.mp hmax xStar (Set.mem_univ _)
  rw [alphaChiSq_def, alphaChiSq_def] at hmax_le; rw [robustInstantRegret_def]
  linarith [integral_gpUcbSurrogate_le p (hfm x_t) (hμm x_t) (hσm x_t) hf_bd hσ_bd hconf,
    integral_sub_mul_le_worstCase phiChiSq_one p (phiDroBall_phiChiSq_subset_tv hε)
      (by rw [gammaChiSq_def]; positivity) (hfm x_t) (hf_bd x_t),
    Real.sqrt_nonneg (ε * ProbabilityTheory.variance (μ x_t) p)]

/-- General per-round $\chi^2$ regret decomposition in terms of `gammaChiSq ε` for all `0 ≤ ε`. -/
theorem robustInstantRegret_phiChiSq_le_gammaChiSq_of_alphaChiSq (hε0 : 0 ≤ ε)
    (hmax : IsMaxOn (alphaChiSq p ε μ σ β) Set.univ x_t) :
    robustInstantRegret phiChiSq p ε f xStar x_t ≤
      2 * Real.sqrt β * ∫ c, σ x_t c ∂p + gammaChiSq ε * (2 * M + Real.sqrt β) := by
  obtain ⟨c₀⟩ := nonempty_of_prob p
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hf_bd x_t c₀)
  by_cases hε3 : ε ≤ 3
  · have hsqrt_le : Real.sqrt ε ≤ gammaChiSq ε := by
      rw [gammaChiSq_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.sqrt_mul (by norm_num)]
      refine Real.sqrt_le_sqrt ?_
      rw [show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_assoc', le_div_iff₀ (by linarith)]; nlinarith
    have hMβ : 0 ≤ M + Real.sqrt β := by linarith [Real.sqrt_nonneg β]
    linarith [robustInstantRegret_phiChiSq_le_of_alphaChiSq (xStar := xStar) hfm hμm hσm hf_bd hσ_bd
      hconf hε0 hmax, mul_le_mul_of_nonneg_right hsqrt_le hMβ]
  · have h3ε : 3 < ε := not_le.mp hε3
    have hlo : -M ≤ worstCasePhiExpect phiChiSq p ε (f x_t) := by
      rw [worstCasePhiExpect_def]
      exact le_csInf ⟨_, p, self_mem_phiDroBall phiChiSq_one p ε, rfl⟩ fun _ ⟨q, hq, hx⟩ ↦ by
        subst hx; have := ((mem_phiDroBall_iff phiChiSq p q ε).mp hq).1
        exact (integral_const_prob'' q (-M)).symm.trans_le (integral_mono (integrable_const _)
          (integrable_of_abs_le q (hfm x_t) (hf_bd x_t)) fun c ↦ (abs_le.mp (hf_bd x_t c)).1)
    have hhi : worstCasePhiExpect phiChiSq p ε (f xStar) ≤ M :=
      (worstCasePhiExpect_le_integral_abs phiChiSq_one ε (hfm xStar) (hf_bd xStar)).trans
        ((integral_mono (integrable_of_abs_le p (hfm xStar) (hf_bd xStar)) (integrable_const M)
          fun c ↦ (abs_le.mp (hf_bd xStar c)).2).trans_eq (integral_const_prob'' p M))
    have hgamma : 1 ≤ gammaChiSq ε := by
      rw [gammaChiSq_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.sqrt_mul (by norm_num), Real.one_le_sqrt, mul_div_assoc',
        le_div_iff₀ (by linarith)]; nlinarith
    have hσ_nn : 0 ≤ ∫ c, σ x_t c ∂p := integral_nonneg fun c ↦ (hσ_bd x_t c).1
    have hMβ2 : 0 ≤ 2 * M + Real.sqrt β := by linarith [Real.sqrt_nonneg β]
    rw [robustInstantRegret_def]
    nlinarith [Real.sqrt_nonneg β]

end

end PerRoundRegret

/-! ### 3. Deterministic Trajectory Regret and Observed-Context Specialization -/

section DeterministicRegret

/-- Measurability of `ω ↦ gpPosteriorVar k σ_f (D ω) (z ω)` with respect to any σ-algebra `m`
making the kernel Gram evaluations measurable. -/
theorem measurable_gpPosteriorVar_eval {Ω Z : Type*} {m : MeasurableSpace Ω}
    {k : Z → Z → ℝ} {t : ℕ} {D : Ω → Fin t → Z} {z : Ω → Z} (σ_f : ℝ)
    (hkD : ∀ i j, Measurable[m] fun ω ↦ k (D ω i) (D ω j))
    (hkz : ∀ i, Measurable[m] fun ω ↦ k (z ω) (D ω i))
    (hkzz : Measurable[m] fun ω ↦ k (z ω) (z ω)) :
    Measurable[m] fun ω ↦ gpPosteriorVar k σ_f (D ω) (z ω) := by
  simp only [gpPosteriorVar_def, dotProduct, Matrix.mulVec, kernelVec_apply]
  have hinv := measurable_matrix_inv' (fun ω ↦ gpNoiseMatrix k σ_f (D ω)) fun i j ↦ by
    simp only [gpNoiseMatrix_apply]; exact (hkD i j).add measurable_const
  exact hkzz.sub (Finset.measurable_sum _ fun i _ ↦ (hkz i).mul
    (Finset.measurable_sum _ fun j _ ↦ (hinv i j).mul (hkz j)))

/-- Measurability of `c ↦ gpPosteriorMean k σ_f D y (x, c)` in `c`. -/
theorem measurable_gpPosteriorMean_snd {X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    {k : X × C → X × C → ℝ} (hk_meas : Measurable (Function.uncurry k)) (σ_f : ℝ) {t : ℕ}
    (D : Fin t → X × C) (y : Fin t → ℝ) (x : X) :
    Measurable fun c : C ↦ gpPosteriorMean k σ_f D y (x, c) := by
  simp only [gpPosteriorMean_def, dotProduct, Matrix.mulVec, kernelVec_apply]
  exact Finset.measurable_sum _ fun i _ ↦ (hk_meas.comp
    ((measurable_const.prodMk measurable_id).prodMk measurable_const)).mul measurable_const

/-- Measurability of `c ↦ gpPosteriorStd k σ_f D (x, c)` in `c`. -/
theorem measurable_gpPosteriorStd_snd {X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    {k : X × C → X × C → ℝ} (hk_meas : Measurable (Function.uncurry k)) (σ_f : ℝ) {t : ℕ}
    (D : Fin t → X × C) (x : X) : Measurable fun c : C ↦ gpPosteriorStd k σ_f D (x, c) := by
  simp only [gpPosteriorStd_def]
  exact Real.continuous_sqrt.measurable.comp (measurable_gpPosteriorVar_eval σ_f
    (fun _ _ ↦ measurable_const)
    (fun _ ↦ hk_meas.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const))
    (hk_meas.comp ((measurable_const.prodMk measurable_id).prodMk
      (measurable_const.prodMk measurable_id))))

/-- Round-wise deterministic GP-UCB DRO acquisition maximization condition along `(x, c, y)`. -/
abbrev detDrboMaxAcq {X C : Type*} (k : X × C → X × C → ℝ) (σ_f : ℝ) (x : ℕ → X) (c : ℕ → C)
    (y β : ℕ → ℝ) (T : ℕ) (acq : ℕ → (X → C → ℝ) → (X → C → ℝ) → ℝ → X → ℝ) : Prop :=
  ∀ t < T, IsMaxOn (acq t (fun x' c' ↦ gpPosteriorMean k σ_f
    (prefixDataset (fun i ↦ (x i, c i)) t) (prefixDataset y t) (x', c'))
    (fun x' c' ↦ gpPosteriorStd k σ_f (prefixDataset (fun i ↦ (x i, c i)) t) (x', c')) (β t))
    Set.univ (x t)

/-- Deterministic GP-DRBO regret bound with explicit context-drift sum. -/
abbrev detDrboDriftBound {X C : Type*} [MeasurableSpace C] (φ : ℝ → ℝ) (k : X × C → X × C → ℝ)
    (σ_f M : ℝ) (p : ℕ → Measure C) (ε : ℕ → ℝ) (f : X → C → ℝ) (xStar x : ℕ → X) (c : ℕ → C)
    (β : ℕ → ℝ) (T : ℕ) (radSum : ℝ) : Prop :=
  robustRegret φ p ε f xStar x T ≤
    Real.sqrt (8 * (T : ℝ) * β T * maxInfoGain k σ_f T / Real.log (1 + (σ_f ^ 2)⁻¹)) +
      ∑ t ∈ Finset.range T, 2 * Real.sqrt (β t) * ((∫ c', gpPosteriorStd k σ_f
        (prefixDataset (fun i ↦ (x i, c i)) t) (x t, c') ∂(p t)) -
        gpPosteriorStd k σ_f (prefixDataset (fun i ↦ (x i, c i)) t) (x t, c t)) +
      (2 * M + Real.sqrt (β T)) * radSum

private lemma deterministic_regret_of_per_round {X C : Type*} [MeasurableSpace C] {φ : ℝ → ℝ}
    {k : X × C → X × C → ℝ} (hk : IsCovarianceKernel k) (hdiag : ∀ z, k z z ≤ 1)
    {σ_f : ℝ} (hσ : σ_f ≠ 0) (p : ℕ → Measure C) (ε Γε : ℕ → ℝ) (f : X → C → ℝ)
    (xStar x : ℕ → X) (c : ℕ → C) {T : ℕ} {β : ℕ → ℝ} {M : ℝ} (hβ_nn : ∀ t ≤ T, 0 ≤ β t)
    (hβ_mono : ∀ t < T, β t ≤ β T) (hΓ_nn : ∀ t < T, 0 ≤ Γε t) (hper : ∀ t < T,
      robustInstantRegret φ (p t) (ε t) f (xStar t) (x t) ≤ 2 * Real.sqrt (β t) *
        (∫ c', gpPosteriorStd k σ_f (prefixDataset (fun i ↦ (x i, c i)) t) (x t, c') ∂(p t)) +
        Γε t * (2 * M + Real.sqrt (β t))) :
    detDrboDriftBound φ k σ_f M p ε f xStar x c β T (∑ t ∈ Finset.range T, Γε t) := by
  let D : ℕ → X × C := fun i ↦ (x i, c i)
  let s : ℕ → ℝ := fun t ↦ gpPosteriorStd k σ_f (prefixDataset D t) (D t)
  have hs_sq : ∑ t ∈ Finset.range T, (s t) ^ 2 ≤
      (2 / Real.log (1 + (σ_f ^ 2)⁻¹)) * maxInfoGain k σ_f T := by
    rw [show ∑ t ∈ Finset.range T, (s t) ^ 2 = ∑ t ∈ Finset.range T, gpPosteriorVar k σ_f
      (prefixDataset D t) (D t) from Finset.sum_congr rfl fun t _ ↦ by
      simp [s, gpPosteriorStd_def, Real.sq_sqrt (gpPosteriorVar_nonneg hk hσ _ _)]]
    exact sum_gpPosteriorVar_le_maxInfoGain hk hdiag hσ D T
  have hcs := sum_two_mul_sqrt_beta_mul_le σ_f hβ_nn hβ_mono
    (fun t _ ↦ gpPosteriorStd_nonneg k σ_f _ _) hs_sq
  have hsum_per : robustRegret φ p ε f xStar x T ≤ ∑ t ∈ Finset.range T, (2 * Real.sqrt (β t) *
      s t + 2 * Real.sqrt (β t) * ((∫ c', gpPosteriorStd k σ_f (prefixDataset D t) (x t, c')
        ∂(p t)) - s t)) + ∑ t ∈ Finset.range T, Γε t * (2 * M + Real.sqrt (β t)) := by
    rw [robustRegret_def, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t ht ↦ (hper t (Finset.mem_range.mp ht)).trans_eq (by ring)
  have hrad : ∑ t ∈ Finset.range T, Γε t * (2 * M + Real.sqrt (β t)) ≤
      (2 * M + Real.sqrt (β T)) * ∑ t ∈ Finset.range T, Γε t := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun t ht ↦ ?_
    have htT := Finset.mem_range.mp ht; rw [mul_comm (2 * M + Real.sqrt (β T))]
    exact mul_le_mul_of_nonneg_left
      (by linarith [Real.sqrt_le_sqrt (hβ_mono t htT)]) (hΓ_nn t htT)
  rw [Finset.sum_add_distrib] at hsum_per; linarith

private lemma drift_sum_dirac_eq_zero {X C : Type*} [MeasurableSpace X] [MeasurableSpace C]
    {k : X × C → X × C → ℝ} (hk_meas : Measurable (Function.uncurry k)) (σ_f : ℝ)
    (p : ℕ → Measure C) (x : ℕ → X) (c : ℕ → C) {T : ℕ}
    (hp_dirac : ∀ t < T, p t = Measure.dirac (c t)) (β : ℕ → ℝ) :
    ∑ t ∈ Finset.range T, 2 * Real.sqrt (β t) * ((∫ c', gpPosteriorStd k σ_f
      (prefixDataset (fun i ↦ (x i, c i)) t) (x t, c') ∂(p t)) -
      gpPosteriorStd k σ_f (prefixDataset (fun i ↦ (x i, c i)) t) (x t, c t)) = 0 :=
  Finset.sum_eq_zero fun t ht ↦ by rw [hp_dirac t (Finset.mem_range.mp ht), integral_dirac'
    (fun c' ↦ gpPosteriorStd k σ_f (prefixDataset (fun i ↦ (x i, c i)) t) (x t, c')) (c t)
    (measurable_gpPosteriorStd_snd hk_meas σ_f _ _).stronglyMeasurable, sub_self, mul_zero]

section

variable {X C : Type*} [MeasurableSpace X] [MeasurableSpace C] {k : X × C → X × C → ℝ}
  (hk : IsCovarianceKernel k) (hk_meas : Measurable (Function.uncurry k))
  (hdiag : ∀ z, k z z ≤ 1) {σ_f : ℝ} (hσ : σ_f ≠ 0) {T : ℕ} (p : ℕ → Measure C) (c : ℕ → C)
  (ε : ℕ → ℝ) {f : X → C → ℝ} (hfm : ∀ x', Measurable (f x')) {M : ℝ}
  (hf_bd : ∀ x' c', |f x' c'| ≤ M) (xStar x : ℕ → X) (y : ℕ → ℝ) {β : ℕ → ℝ}
  (hβ_nn : ∀ t ≤ T, 0 ≤ β t) (hβ_mono : ∀ t < T, β t ≤ β T)
  (hconf : ∀ t < T, ∀ x' c', |gpPosteriorMean k σ_f (prefixDataset (fun i ↦ (x i, c i)) t)
    (prefixDataset y t) (x', c') - f x' c'| ≤ Real.sqrt (β t) *
    gpPosteriorStd k σ_f (prefixDataset (fun i ↦ (x i, c i)) t) (x', c'))
include hk hk_meas hdiag hσ hfm hf_bd hβ_nn hβ_mono hconf

/-- Deterministic Theorem 4 regret bound for general `φ`-divergence maximizing `alphaTV`. -/
theorem theorem4_phi_regret_deterministic_of_alphaTV {φ : ℝ → ℝ} (h1 : φ 1 = 0)
    (hp : ∀ t < T, IsProbabilityMeasure (p t)) (Γε : ℕ → ℝ)
    (hsub : ∀ t < T, phiDroBall φ (p t) (ε t) ⊆ phiDroBall phiTV (p t) (Γε t))
    (hΓ : ∀ t < T, 0 ≤ Γε t) (hmax : detDrboMaxAcq k σ_f x c y β T fun t ↦ alphaTV (p t) (Γε t)) :
    detDrboDriftBound φ k σ_f M p ε f xStar x c β T (∑ t ∈ Finset.range T, Γε t) :=
  deterministic_regret_of_per_round hk hdiag hσ p ε Γε f xStar x c hβ_nn hβ_mono hΓ fun t ht ↦
    let _ := hp t ht; robustInstantRegret_le_of_subset_tv_alphaTV hfm
      (measurable_gpPosteriorMean_snd hk_meas σ_f _ _)
      (measurable_gpPosteriorStd_snd hk_meas σ_f _) hf_bd
      (fun _ _ ↦ ⟨gpPosteriorStd_nonneg k σ_f _ _, gpPosteriorStd_le_one hk hσ _ (hdiag _)⟩)
      (hconf t ht) h1 (hsub t ht) (hΓ t ht) (hmax t ht)

/-- Repaired deterministic Theorem 11 regret bound when maximizing `alphaTV`. -/
theorem theorem11_tv_regret_deterministic (hp : ∀ t < T, IsProbabilityMeasure (p t))
    (hε : ∀ t < T, 0 ≤ ε t) (hmax : detDrboMaxAcq k σ_f x c y β T fun t ↦ alphaTV (p t) (ε t)) :
    detDrboDriftBound phiTV k σ_f M p ε f xStar x c β T (∑ t ∈ Finset.range T, ε t) :=
  theorem4_phi_regret_deterministic_of_alphaTV hk hk_meas hdiag hσ p c ε hfm hf_bd xStar x y hβ_nn
    hβ_mono hconf phiTV_one hp ε (fun _ _ ↦ Set.Subset.rfl) hε hmax

/-- Observed-context specialization of `theorem11_tv_regret_deterministic`. -/
theorem theorem11_tv_regret_observed_context (hp_dirac : ∀ t < T, p t = Measure.dirac (c t))
    (hε : ∀ t < T, 0 ≤ ε t) (hmax : detDrboMaxAcq k σ_f x c y β T fun t ↦ alphaTV (p t) (ε t)) :
    robustRegret phiTV p ε f xStar x T ≤
      Real.sqrt (8 * (T : ℝ) * β T * maxInfoGain k σ_f T / Real.log (1 + (σ_f ^ 2)⁻¹)) +
        (2 * M + Real.sqrt (β T)) * ∑ t ∈ Finset.range T, ε t := by
  have := theorem11_tv_regret_deterministic hk hk_meas hdiag hσ p c ε hfm hf_bd xStar x y hβ_nn
    hβ_mono hconf (fun t ht ↦ by rw [hp_dirac t ht]; infer_instance) hε hmax
  linarith [drift_sum_dirac_eq_zero hk_meas σ_f p x c hp_dirac β]

/-- Deterministic Theorem 4 regret bound for general `φ`-divergence maximizing `alphaPhi`. -/
theorem theorem4_phi_regret_deterministic_of_alphaPhi {φ : ℝ → ℝ} (h1 : φ 1 = 0)
    (hp : ∀ t < T, IsProbabilityMeasure (p t)) (Γε : ℕ → ℝ)
    (hsub : ∀ t < T, phiDroBall φ (p t) (ε t) ⊆ phiDroBall phiTV (p t) (Γε t))
    (hΓ : ∀ t < T, 0 ≤ Γε t)
    (hmax : detDrboMaxAcq k σ_f x c y β T fun t ↦ alphaPhi φ (p t) (ε t)) :
    detDrboDriftBound φ k σ_f M p ε f xStar x c β T (∑ t ∈ Finset.range T, Γε t) :=
  deterministic_regret_of_per_round hk hdiag hσ p ε Γε f xStar x c hβ_nn hβ_mono hΓ fun t ht ↦
    let _ := hp t ht; robustInstantRegret_le_of_subset_tv_alphaPhi hfm
      (measurable_gpPosteriorMean_snd hk_meas σ_f _ _)
      (measurable_gpPosteriorStd_snd hk_meas σ_f _) hf_bd
      (fun _ _ ↦ ⟨gpPosteriorStd_nonneg k σ_f _ _, gpPosteriorStd_le_one hk hσ _ (hdiag _)⟩)
      (hconf t ht) h1 (hsub t ht) (hΓ t ht) (hmax t ht)

/-- Observed-context specialization of `theorem4_phi_regret_deterministic_of_alphaTV`. -/
theorem theorem4_phi_regret_observed_context_of_alphaTV {φ : ℝ → ℝ} (h1 : φ 1 = 0)
    (hp_dirac : ∀ t < T, p t = Measure.dirac (c t)) (Γε : ℕ → ℝ)
    (hsub : ∀ t < T, phiDroBall φ (p t) (ε t) ⊆ phiDroBall phiTV (p t) (Γε t))
    (hΓ : ∀ t < T, 0 ≤ Γε t) (hmax : detDrboMaxAcq k σ_f x c y β T fun t ↦ alphaTV (p t) (Γε t)) :
    robustRegret φ p ε f xStar x T ≤
      Real.sqrt (8 * (T : ℝ) * β T * maxInfoGain k σ_f T / Real.log (1 + (σ_f ^ 2)⁻¹)) +
        (2 * M + Real.sqrt (β T)) * ∑ t ∈ Finset.range T, Γε t := by
  have := theorem4_phi_regret_deterministic_of_alphaTV hk hk_meas hdiag hσ p c ε hfm hf_bd xStar x
    y hβ_nn hβ_mono hconf h1 (fun t ht ↦ by rw [hp_dirac t ht]; infer_instance) Γε hsub hΓ hmax
  linarith [drift_sum_dirac_eq_zero hk_meas σ_f p x c hp_dirac β]

/-- Observed-context specialization of `theorem4_phi_regret_deterministic_of_alphaPhi`. -/
theorem theorem4_phi_regret_observed_context_of_alphaPhi {φ : ℝ → ℝ} (h1 : φ 1 = 0)
    (hp_dirac : ∀ t < T, p t = Measure.dirac (c t)) (Γε : ℕ → ℝ)
    (hsub : ∀ t < T, phiDroBall φ (p t) (ε t) ⊆ phiDroBall phiTV (p t) (Γε t))
    (hΓ : ∀ t < T, 0 ≤ Γε t)
    (hmax : detDrboMaxAcq k σ_f x c y β T fun t ↦ alphaPhi φ (p t) (ε t)) :
    robustRegret φ p ε f xStar x T ≤
      Real.sqrt (8 * (T : ℝ) * β T * maxInfoGain k σ_f T / Real.log (1 + (σ_f ^ 2)⁻¹)) +
        (2 * M + Real.sqrt (β T)) * ∑ t ∈ Finset.range T, Γε t := by
  have := theorem4_phi_regret_deterministic_of_alphaPhi hk hk_meas hdiag hσ p c ε hfm hf_bd xStar
    x y hβ_nn hβ_mono hconf h1 (fun t ht ↦ by rw [hp_dirac t ht]; infer_instance) Γε hsub hΓ hmax
  linarith [drift_sum_dirac_eq_zero hk_meas σ_f p x c hp_dirac β]

/-- Deterministic Theorem 4 regret bound for $\chi^2$-divergence maximizing `alphaChiSq`. -/
theorem theorem4_chiSq_regret_deterministic_of_alphaChiSq
    (hp : ∀ t < T, IsProbabilityMeasure (p t)) (hε0 : ∀ t < T, 0 ≤ ε t)
    (hmax : detDrboMaxAcq k σ_f x c y β T fun t ↦ alphaChiSq (p t) (ε t)) :
    detDrboDriftBound phiChiSq k σ_f M p ε f xStar x c β T
      (∑ t ∈ Finset.range T, gammaChiSq (ε t)) :=
  deterministic_regret_of_per_round hk hdiag hσ p ε (fun t ↦ gammaChiSq (ε t)) f xStar x c
    hβ_nn hβ_mono (fun t _ ↦ by rw [gammaChiSq_def]; positivity) fun t ht ↦
    let _ := hp t ht; robustInstantRegret_phiChiSq_le_gammaChiSq_of_alphaChiSq hfm
      (measurable_gpPosteriorMean_snd hk_meas σ_f _ _)
      (measurable_gpPosteriorStd_snd hk_meas σ_f _) hf_bd
      (fun _ _ ↦ ⟨gpPosteriorStd_nonneg k σ_f _ _, gpPosteriorStd_le_one hk hσ _ (hdiag _)⟩)
      (hconf t ht) (hε0 t ht) (hmax t ht)

end

end DeterministicRegret

end Papers.arxiv_2203_02128

end
