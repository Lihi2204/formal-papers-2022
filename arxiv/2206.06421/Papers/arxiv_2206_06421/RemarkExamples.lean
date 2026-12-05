module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Min-ge Xie, Peng Wang, "Repro Samples
   Method for Finite- and Large-Sample Inferences", arXiv:2206.06421 (v1),
   https://arxiv.org/abs/2206.06421. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2206_06421.Defs
public import Papers.arxiv_2206_06421.NuisanceCandidate
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Tactic

/-!
# Remark 2.1, Censored Quantile Regression, and Generalized Nuisance Profiling

Formalizes the remaining examples and remarks from Min-ge Xie and Peng Wang, *"Repro Samples Method
for Finite- and Large-Sample Inferences"* (`arXiv:2206.06421v1`), under standard Lean axioms:

- **Section 2.1, Remark 2.1**: Bernoulli indicator model `Y = I(U < θ₀)` with non-statistic nuclear
  mapping `T(u, θ) = u`, counterexample to the printed `B_α(θ)` formula, exact repaired reduction
  to `(1 - α, 1]` and `[0, α]`, and finite-sample coverage across all `θ₀ ∈ [0, 1]`.
- **Section 2.3, Example 2(B)**: Powell's censored quantile regression estimating equation, inverse
  Gram nuclear mapping `T(u, θ)`, generalized Theorem 2 coverage, and explicit `F.quantile`-coupled
  `Uniform(0, 1)^n` coverage for arbitrary error distributions `F` (including Remark 2.4 empirical
  depth regions).
- **Section 3.2, `ex:crq_b` (continuation of Example 2(B))**: Generalized nuisance profiling
  (`genProfileNuclearMap`, `genNuisanceConfidenceSet`), empirical-depth minimal-level identity
  (`lemma3_genProfile_empiricalDepth_eq`), exact coverage
  (`theorem3_genNuisanceConfidenceSet_coverage`), coordinate-sliced censored quantile regression
  confidence sets, and a concrete `n = 2, p = 2` `gaussianReal 0 1` non-vacuity witness.
-/

@[expose] public section

namespace Papers.arxiv_2206_06421

open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace Matrix

local notation:max "Euc(" p ")" => EuclideanSpace ℝ (Fin p)

/-! ### Section 2.1, Remark 2.1: Bernoulli indicator model `Y = I(U < θ₀)` -/

section Remark21

/-- Structural Bernoulli indicator map `(θ, u) ↦ I(u < θ) ∈ {0, 1}`. -/
noncomputable def bernoulliIndicatorGen (θ u : ℝ) : ℕ := if u < θ then 1 else 0

/-- Definitional unfolding of `bernoulliIndicatorGen`. -/
lemma bernoulliIndicatorGen_def (θ u : ℝ) :
    bernoulliIndicatorGen θ u = if u < θ then 1 else 0 := rfl

/-- Printed Borel box `B_α(θ)` from Remark 2.1 (with the `θ > 1 / 2` and `θ < 1 / 2` intervals
swapped relative to `[0, α]` and `[1 - α, 1]`). -/
noncomputable def remark21PrintedBox (α θ : ℝ) : Set ℝ :=
  if 1 / 2 < θ then Icc (1 - α) 1
  else if θ = 1 / 2 then Icc ((1 - α) / 2) ((1 + α) / 2)
  else Icc 0 α

/-- Repaired Borel box `B_α(θ)` for Remark 2.1 placing `[0, α]` on `θ > 1 / 2`,
`[(1 - α) / 2, (1 + α) / 2]` at `θ = 1 / 2`, and `[1 - α, 1]` on `θ < 1 / 2`. -/
noncomputable def remark21RepairedBox (α θ : ℝ) : Set ℝ :=
  if 1 / 2 < θ then Icc 0 α
  else if θ = 1 / 2 then Icc ((1 - α) / 2) ((1 + α) / 2)
  else Icc (1 - α) 1

private lemma uniformMeasure_zero_one_Icc_real {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b)
    (hb1 : b ≤ 1) :
    (TauCeti.Probability.uniformMeasure 0 1).real (Icc a b) = b - a := by
  have hvol : volume (Icc a b ∩ Ioc (0 : ℝ) 1) = ENNReal.ofReal (b - a) :=
    le_antisymm ((measure_mono inter_subset_left).trans_eq (by rw [Real.volume_Icc]))
      ((measure_mono (subset_inter Ioc_subset_Icc_self (Ioc_subset_Ioc ha0 hb1))).trans_eq'
        (by rw [Real.volume_Ioc]))
  rw [Measure.real, TauCeti.Probability.uniformMeasure_apply, hvol]
  norm_num [ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Counterexample showing the printed `remark21PrintedBox` includes `1 / 100` at `y_obs = 1` and
`99 / 100` at `y_obs = 0` when `α = 0.95`, and that `U_set = (0, 1)` yields the open left endpoint
`(1 - α, 1]` rather than `[1 - α, 1]` under `remark21RepairedBox`. -/
theorem remark21_printed_counterexample :
    (1 / 100 : ℝ) ∈ reproConfidenceSet (Icc 0 1) (Ioo 0 1) bernoulliIndicatorGen (fun u _ ↦ u)
        (remark21PrintedBox (95 / 100)) 1 ∧
      (1 / 100 : ℝ) ∉ Ioc (1 - 95 / 100) 1 ∧
      (99 / 100 : ℝ) ∈ reproConfidenceSet (Icc 0 1) (Ioo 0 1) bernoulliIndicatorGen (fun u _ ↦ u)
        (remark21PrintedBox (95 / 100)) 0 ∧
      (99 / 100 : ℝ) ∉ Icc (0 : ℝ) (95 / 100) ∧
      (1 - 95 / 100 : ℝ) ∉ reproConfidenceSet (Icc 0 1) (Ioo 0 1) bernoulliIndicatorGen
        (fun u _ ↦ u) (remark21RepairedBox (95 / 100)) 1 := by
  refine ⟨⟨⟨by norm_num, by norm_num⟩, 1 / 200, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩,
    by norm_num, ⟨⟨by norm_num, by norm_num⟩, 199 / 200, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩,
    by norm_num, ?_⟩
  · simp [bernoulliIndicatorGen]; norm_num
  · simp [remark21PrintedBox]; norm_num
  · simp [bernoulliIndicatorGen]; norm_num
  · simp [remark21PrintedBox]; norm_num
  · rintro ⟨_, u, -, h1, huB⟩
    have hlt : u < 1 - 95 / 100 := by
      by_contra hge
      rw [bernoulliIndicatorGen, ite_eq_right hge] at h1
      norm_num at h1
    rw [remark21RepairedBox, ite_eq_right (by norm_num), ite_eq_right (by norm_num), mem_Icc]
      at huB
    linarith [huB.1]

/-- Exact simplification of the Remark 2.1 repro confidence set under `remark21RepairedBox α`
for any `α ∈ (1 / 2, 1)`: `Γ_α(1) = (1 - α, 1]` and `Γ_α(0) = [0, α]`. -/
theorem remark21_reproConfidenceSet_eq {α : ℝ} (hα : α ∈ Ioo (1 / 2 : ℝ) 1) :
    reproConfidenceSet (Icc 0 1) (Ioo 0 1) bernoulliIndicatorGen (fun u _ ↦ u)
        (remark21RepairedBox α) 1 = Ioc (1 - α) 1 ∧
      reproConfidenceSet (Icc 0 1) (Ioo 0 1) bernoulliIndicatorGen (fun u _ ↦ u)
        (remark21RepairedBox α) 0 = Icc 0 α := by
  have hα0 : 0 < α := lt_trans (by norm_num) hα.1
  have h1α : 1 - α < 1 / 2 := by linarith [hα.1]
  have h1α_pos : 0 < 1 - α := by linarith [hα.2]
  refine ⟨?_, ?_⟩
  · ext θ
    simp only [mem_reproConfidenceSet_iff, mem_Icc, mem_Ioo, bernoulliIndicatorGen_def, mem_Ioc]
    constructor
    · rintro ⟨hθ, u, hu, h1, huB⟩
      have hlt : u < θ := by by_contra hle; simp [hle] at h1
      refine ⟨?_, hθ.2⟩
      rcases lt_trichotomy θ (1 / 2) with hlt_h | rfl | hgt_h
      · rw [remark21RepairedBox, ite_eq_right hlt_h.not_gt, ite_eq_right hlt_h.ne, mem_Icc]
          at huB
        linarith [huB.1]
      · linarith
      · linarith
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨by linarith, hhi⟩, ?_⟩
      rcases lt_trichotomy θ (1 / 2) with hlt_h | rfl | hgt_h
      · refine ⟨(1 - α + θ) / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · rw [ite_eq_left (by linarith)]
        · rw [remark21RepairedBox, ite_eq_right hlt_h.not_gt, ite_eq_right hlt_h.ne, mem_Icc]
          exact ⟨by linarith, by linarith⟩
      · refine ⟨(1 - α) / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · rw [ite_eq_left (by linarith)]
        · rw [remark21RepairedBox, ite_eq_right (by norm_num), ite_eq_left rfl, mem_Icc]
          exact ⟨le_rfl, by linarith⟩
      · refine ⟨min (1 / 4) (α / 2), ⟨by positivity, by linarith [min_le_left (1 / 4) (α / 2)]⟩,
          ?_, ?_⟩
        · rw [ite_eq_left (by linarith [min_le_left (1 / 4 : ℝ) (α / 2)])]
        · rw [remark21RepairedBox, ite_eq_left hgt_h, mem_Icc]
          exact ⟨le_min (by norm_num) (by linarith), (min_le_right _ _).trans (by linarith)⟩
  · ext θ
    simp only [mem_reproConfidenceSet_iff, mem_Icc, mem_Ioo, bernoulliIndicatorGen_def]
    constructor
    · rintro ⟨hθ, u, hu, h0, huB⟩
      have hle : θ ≤ u := by by_contra hlt; have hgt := not_le.mp hlt; simp [hgt] at h0
      refine ⟨hθ.1, ?_⟩
      rcases lt_trichotomy θ (1 / 2) with hlt_h | rfl | hgt_h
      · linarith [hα.1]
      · linarith [hα.1]
      · rw [remark21RepairedBox, ite_eq_left hgt_h, mem_Icc] at huB; linarith [huB.2]
    · rintro ⟨hlo, hhi⟩
      refine ⟨⟨hlo, by linarith [hα.2]⟩, ?_⟩
      rcases lt_trichotomy θ (1 / 2) with hlt_h | rfl | hgt_h
      · refine ⟨3 / 4, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
        · rw [ite_eq_right (by linarith)]
        · rw [remark21RepairedBox, ite_eq_right hlt_h.not_gt, ite_eq_right hlt_h.ne, mem_Icc]
          exact ⟨by linarith, by norm_num⟩
      · refine ⟨(1 + α) / 2, ⟨by linarith, by linarith [hα.2]⟩, ?_, ?_⟩
        · rw [ite_eq_right (by linarith)]
        · rw [remark21RepairedBox, ite_eq_right (by norm_num), ite_eq_left rfl, mem_Icc]
          exact ⟨by linarith, le_rfl⟩
      · refine ⟨α, ⟨hα0, hα.2⟩, ?_, ?_⟩
        · rw [ite_eq_right (by linarith)]
        · rw [remark21RepairedBox, ite_eq_left hgt_h, mem_Icc]; exact ⟨hα0.le, le_rfl⟩

/-- Exact finite-sample coverage `≥ α` of the Remark 2.1 repro confidence set for every
`θ₀ ∈ [0, 1]` and every level `α ∈ (0, 1)` under `U ~ Uniform(0, 1)`. -/
theorem remark21_reproConfidenceSet_coverage {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Icc (0 : ℝ) 1) {α : ℝ}
    (hα : α ∈ Ioo (0 : ℝ) 1) :
    α ≤ (TauCeti.Probability.uniformMeasure 0 1).real {u | θ₀ ∈ reproConfidenceSet (Icc 0 1)
      (Ioo 0 1) bernoulliIndicatorGen (fun u _ ↦ u) (remark21RepairedBox α)
      (bernoulliIndicatorGen θ₀ u)} := by
  let μ := TauCeti.Probability.uniformMeasure 0 1
  have : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
  have hU_ae : ∀ᵐ u ∂μ, u ∈ Ioo (0 : ℝ) 1 := by
    have hμ : μ = volume.restrict (Ioo (0 : ℝ) 1) := by
      dsimp [μ]; rw [TauCeti.Probability.uniformMeasure_eq_smul]; norm_num
      exact restrict_Ioo_eq_restrict_Ioc.symm
    rw [hμ]; exact ae_restrict_mem measurableSet_Ioo
  have hB : α ≤ μ.real {u | u ∈ remark21RepairedBox α θ₀} := by
    change α ≤ μ.real (remark21RepairedBox α θ₀)
    dsimp [remark21RepairedBox]
    split_ifs
    · rw [uniformMeasure_zero_one_Icc_real le_rfl hα.1.le hα.2.le, sub_zero]
    · rw [uniformMeasure_zero_one_Icc_real (by linarith [hα.2]) (by linarith [hα.1])
        (by linarith [hα.2])]; linarith
    · rw [uniformMeasure_zero_one_Icc_real (by linarith [hα.2]) (by linarith [hα.1]) le_rfl]
      linarith
  exact measureReal_mem_reproConfidenceSet_ge_ae μ hθ₀ (hU_ae.mono fun _ hu ↦ ⟨hu, rfl⟩) hB

end Remark21

/-! ### Section 2.3, Example 2(B): Powell's censored quantile regression -/

section CensoredQuantileRegression

/-- Generalized estimating equation
`g(y, θ, u) = ∑ x_i I(x_i^T θ > 0) (I(y_i ≤ x_i^T θ) - I(u_i ≤ ζ))` for Powell's censored quantile
regression (Example 2(B)). -/
noncomputable def cqrEstimatingEq {n p : ℕ} (x : Fin n → Euc(p)) (ζ : ℝ) (y : Fin n → ℝ)
    (θ : Euc(p)) (u : Fin n → ℝ) : Euc(p) :=
  ∑ i : Fin n, if 0 < ⟪x i, θ⟫ then
    ((if y i ≤ ⟪x i, θ⟫ then (1 : ℝ) else 0) - if u i ≤ ζ then (1 : ℝ) else 0) • x i
  else 0

/-- Active-set covariate Gram matrix `∑ i, I(x_i^T θ > 0) x_i x_i^T`. -/
noncomputable def cqrGramMatrix {n p : ℕ} (x : Fin n → Euc(p)) (θ : Euc(p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  ∑ i : Fin n, if 0 < ⟪x i, θ⟫ then Matrix.vecMulVec (x i).ofLp (x i).ofLp else 0

/-- Nuclear mapping `T(u, θ) = (∑ x_i x_i^T I(x_i^T θ > 0))⁻¹ ∑ x_i I(x_i^T θ > 0) I(u_i ≤ ζ)`
for censored quantile regression (`cqrGramMatrix x θ` inverted via `Matrix.inv`). -/
noncomputable def cqrNuclearMap {n p : ℕ} (x : Fin n → Euc(p)) (ζ : ℝ) (u : Fin n → ℝ)
    (θ : Euc(p)) : Euc(p) :=
  WithLp.toLp 2 ((cqrGramMatrix x θ)⁻¹ *ᵥ
    ∑ i : Fin n, if 0 < ⟪x i, θ⟫ ∧ u i ≤ ζ then (x i).ofLp else 0)

/-- Quantile-shifted regression parameter `θ₀(ζ) = (q, 0, …, 0)^T + θ₀` in
`EuclideanSpace ℝ (Fin p)` when `0 < p`. -/
noncomputable def cqrQuantileParam {p : ℕ} (hp : 0 < p) (θ₀ : Euc(p)) (q : ℝ) : Euc(p) :=
  θ₀ + q • EuclideanSpace.single ⟨0, hp⟩ 1

private lemma inner_cqrQuantileParam {p : ℕ} (hp : 0 < p) {x_i θ₀ : Euc(p)}
    (hx0 : x_i ⟨0, hp⟩ = 1) (q : ℝ) :
    ⟪x_i, cqrQuantileParam hp θ₀ q⟫ = ⟪x_i, θ₀⟫ + q := by
  simp [cqrQuantileParam, inner_add_right, real_inner_smul_right,
    EuclideanSpace.inner_single_right, hx0]

/-- Algebraic censoring equivalence: on any uncensored observation `0 < ⟪x_i, θ_ζ⟫` with intercept
coordinate `x_i 0 = 1`, `max 0 (⟪x_i, θ₀⟫ + ε_i) ≤ ⟪x_i, θ_ζ⟫ ↔ ε_i ≤ q`. -/
theorem cqr_powell_le_iff {p : ℕ} (hp : 0 < p) {x_i θ₀ : Euc(p)} (hx0 : x_i ⟨0, hp⟩ = 1)
    {ε_i q : ℝ} (hpos : 0 < ⟪x_i, cqrQuantileParam hp θ₀ q⟫) :
    max 0 (⟪x_i, θ₀⟫ + ε_i) ≤ ⟪x_i, cqrQuantileParam hp θ₀ q⟫ ↔ ε_i ≤ q := by
  rw [inner_cqrQuantileParam hp hx0 q] at hpos ⊢
  exact ⟨fun h ↦ by linarith [(le_max_right _ _).trans h],
    fun h ↦ max_le hpos.le (by linarith)⟩

/-- Verification of `cqrEstimatingEq = 0` under Powell's censored regression model whenever
`ε_i ≤ q ↔ u_i ≤ ζ` on every active covariate `0 < ⟪x_i, θ_ζ⟫`. -/
theorem cqrEstimatingEq_eq_zero_of_powell {n p : ℕ} (hp : 0 < p) {x : Fin n → Euc(p)}
    (hx0 : ∀ i, x i ⟨0, hp⟩ = 1) {θ₀ : Euc(p)} {q : ℝ} {ε u : Fin n → ℝ} {ζ : ℝ}
    (hmatch : ∀ i, 0 < ⟪x i, cqrQuantileParam hp θ₀ q⟫ → (ε i ≤ q ↔ u i ≤ ζ)) :
    cqrEstimatingEq x ζ (fun i ↦ max 0 (⟪x i, θ₀⟫ + ε i)) (cqrQuantileParam hp θ₀ q) u = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hpos : 0 < ⟪x i, cqrQuantileParam hp θ₀ q⟫
  · simp only [hpos, ↓reduceIte, cqr_powell_le_iff hp (hx0 i) hpos, hmatch i hpos, sub_self,
      zero_smul]
  · exact ite_eq_right hpos

/-- Equivalent sum balance `∑ x_i I(x_i^T θ > 0, u_i ≤ ζ) = ∑ x_i I(x_i^T θ > 0, y_i ≤ x_i^T θ)`
for the censored quantile estimating equation `cqrEstimatingEq x ζ y θ u = 0`. -/
theorem cqrEstimatingEq_eq_zero_iff {n p : ℕ} (x : Fin n → Euc(p)) (ζ : ℝ) (y : Fin n → ℝ)
    (θ : Euc(p)) (u : Fin n → ℝ) :
    cqrEstimatingEq x ζ y θ u = 0 ↔
      ∑ i : Fin n, (if 0 < ⟪x i, θ⟫ ∧ u i ≤ ζ then (x i).ofLp else 0) =
        ∑ i : Fin n, (if 0 < ⟪x i, θ⟫ ∧ y i ≤ ⟪x i, θ⟫ then (x i).ofLp else 0) := by
  have hcoe : (cqrEstimatingEq x ζ y θ u).ofLp =
      (∑ i : Fin n, if 0 < ⟪x i, θ⟫ ∧ y i ≤ ⟪x i, θ⟫ then (x i).ofLp else 0) -
        (∑ i : Fin n, if 0 < ⟪x i, θ⟫ ∧ u i ≤ ζ then (x i).ofLp else 0) := by
    rw [cqrEstimatingEq, WithLp.ofLp_sum, ← Finset.sum_sub_distrib]
    congr 1 with i
    by_cases h1 : 0 < ⟪x i, θ⟫ <;> by_cases h2 : y i ≤ ⟪x i, θ⟫ <;> by_cases h3 : u i ≤ ζ <;>
      simp [h1, h2, h3]
  constructor
  · intro h
    have h0 : (cqrEstimatingEq x ζ y θ u).ofLp = 0 := congrArg WithLp.ofLp h
    rw [hcoe, sub_eq_zero] at h0
    exact h0.symm
  · intro h
    ext j
    have h0 := congrFun (hcoe.trans (sub_eq_zero.mpr h.symm)) j
    simpa using h0

/-- Whenever `cqrEstimatingEq x ζ y θ u = 0`, the nuclear mapping `cqrNuclearMap x ζ u θ` is
uniquely determined by `(y, θ)` independently of the auxiliary witness `u`. -/
theorem cqrNuclearMap_eq_of_estimatingEq_eq_zero {n p : ℕ} {x : Fin n → Euc(p)} {ζ : ℝ}
    {y : Fin n → ℝ} {θ : Euc(p)} {u : Fin n → ℝ} (hg : cqrEstimatingEq x ζ y θ u = 0) :
    cqrNuclearMap x ζ u θ = WithLp.toLp 2 ((cqrGramMatrix x θ)⁻¹ *ᵥ
      ∑ i : Fin n, if 0 < ⟪x i, θ⟫ ∧ y i ≤ ⟪x i, θ⟫ then (x i).ofLp else 0) := by
  rw [cqrNuclearMap, (cqrEstimatingEq_eq_zero_iff x ζ y θ u).mp hg]

/-- Abstract generalized Theorem 2 finite-sample coverage guarantee for Powell's censored quantile
regression confidence set
`genReproConfidenceSet Θ U_set (cqrEstimatingEq x ζ) (cqrNuclearMap x ζ) B`. -/
theorem measureReal_mem_cqr_genReproConfidenceSet_ge {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] {n p : ℕ} {x : Fin n → Euc(p)} {ζ : ℝ} (Θ : Set Euc(p))
    (U_set : Set (Fin n → ℝ)) (B : Euc(p) → Set Euc(p)) {U_rv : Ω → Fin n → ℝ}
    {Y_rv : Ω → Fin n → ℝ} {θ_ζ : Euc(p)} (hθ : θ_ζ ∈ Θ)
    (hmodel : ∀ᵐ ω ∂P, U_rv ω ∈ U_set ∧ cqrEstimatingEq x ζ (Y_rv ω) θ_ζ (U_rv ω) = 0)
    {α : ℝ} (hB : α ≤ P.real {ω | cqrNuclearMap x ζ (U_rv ω) θ_ζ ∈ B θ_ζ}) :
    α ≤ P.real {ω | θ_ζ ∈ genReproConfidenceSet Θ U_set (cqrEstimatingEq x ζ)
      (cqrNuclearMap x ζ) B (Y_rv ω)} :=
  measureReal_mem_genReproConfidenceSet_ge_ae P hθ hmodel hB

private lemma uniformMeasure_zero_one_ae_Ioo :
    ∀ᵐ x ∂TauCeti.Probability.uniformMeasure 0 1, x ∈ Ioo (0 : ℝ) 1 := by
  have hμ : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul]; norm_num
    exact restrict_Ioo_eq_restrict_Ioc.symm
  rw [hμ]; exact ae_restrict_mem measurableSet_Ioo

private lemma pi_uniformMeasure_zero_one_ae_Ioo (n : ℕ) :
    ∀ᵐ u ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1),
      ∀ i : Fin n, u i ∈ Ioo (0 : ℝ) 1 :=
  ae_all_iff.mpr fun i ↦
    (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1)
      i).quasiMeasurePreserving.tendsto_ae.eventually uniformMeasure_zero_one_ae_Ioo

/-- Explicit `F.quantile`-coupled finite-sample coverage for Example 2(B) under ANY error
distribution `F` (`IsProbabilityMeasure F`) with `cdf F q = ζ`: on `(Fin n → ℝ, Uniform(0, 1)^n)`,
`ε_i(u) = F.quantile (u i)` are i.i.d. with law `F`, `Y_i(u) = max 0 (⟪x_i, θ₀⟫ + ε_i(u))`, and the
generalized repro confidence set covers `θ₀(ζ) = (q, 0, …, 0)^T + θ₀` with probability `≥ α`. -/
theorem measureReal_mem_cqr_quantileCoupled_ge {n p : ℕ} (hp : 0 < p) {x : Fin n → Euc(p)}
    (hx0 : ∀ i, x i ⟨0, hp⟩ = 1) (F : Measure ℝ) [IsProbabilityMeasure F] {θ₀ : Euc(p)}
    {q ζ : ℝ} (hcdf : cdf F q = ζ) (Θ : Set Euc(p)) (B : Euc(p) → Set Euc(p))
    (hθ : cqrQuantileParam hp θ₀ q ∈ Θ) {α : ℝ}
    (hB : α ≤ (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
      {u | cqrNuclearMap x ζ u (cqrQuantileParam hp θ₀ q) ∈ B (cqrQuantileParam hp θ₀ q)}) :
    let P_pi := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
    let ε : Fin n → (Fin n → ℝ) → ℝ := fun i u ↦ F.quantile (u i)
    let Y : (Fin n → ℝ) → Fin n → ℝ := fun u i ↦ max 0 (⟪x i, θ₀⟫ + ε i u)
    let U_set : Set (Fin n → ℝ) := {u | ∀ i, u i ∈ Ioo 0 1}
    iIndepFun ε P_pi ∧ (∀ i, HasLaw (ε i) F P_pi) ∧
      α ≤ P_pi.real {u | cqrQuantileParam hp θ₀ q ∈ genReproConfidenceSet Θ U_set
        (cqrEstimatingEq x ζ) (cqrNuclearMap x ζ) B (Y u)} := by
  intro P_pi ε Y U_set
  have hpi_ind : iIndepFun (fun (i : Fin n) (u : Fin n → ℝ) ↦ u i) P_pi :=
    iIndepFun_pi fun _ ↦ aemeasurable_id
  have hε_ind : iIndepFun ε P_pi :=
    hpi_ind.comp (fun _ ↦ F.quantile) (fun _ ↦ F.measurable_quantile)
  have hε_law : ∀ i, HasLaw (ε i) F P_pi := fun i ↦ by
    have hlaw_u : HasLaw (fun u : Fin n → ℝ ↦ u i)
        (TauCeti.Probability.uniformMeasure 0 1) P_pi :=
      (measurePreserving_eval (fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1) i).hasLaw
    have hq_law : HasLaw F.quantile F (TauCeti.Probability.uniformMeasure 0 1) := by
      refine ⟨F.measurable_quantile.aemeasurable, ?_⟩
      have hμ : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
        rw [TauCeti.Probability.uniformMeasure_eq_smul]; norm_num
        exact restrict_Ioo_eq_restrict_Ioc.symm
      rw [hμ, F.map_quantile_volume_Ioo]
    exact hq_law.comp hlaw_u
  have hmodel : ∀ᵐ u ∂P_pi, u ∈ U_set ∧
      cqrEstimatingEq x ζ (Y u) (cqrQuantileParam hp θ₀ q) u = 0 := by
    filter_upwards [pi_uniformMeasure_zero_one_ae_Ioo n] with u hu
    refine ⟨hu, cqrEstimatingEq_eq_zero_of_powell hp hx0 fun i _ ↦ ?_⟩
    rw [F.quantile_le_iff (hu i).1 (hu i).2, hcdf]
  exact ⟨hε_ind, hε_law,
    measureReal_mem_cqr_genReproConfidenceSet_ge P_pi Θ U_set B hθ hmodel hB⟩

/-- Specialization of `measureReal_mem_cqr_quantileCoupled_ge` to Remark 2.4's empirical depth
region `empiricalDepthRegion V (cqrNuclearMap x ζ) D α`. -/
theorem measureReal_mem_cqr_empiricalDepth_ge {n p : ℕ} (hp : 0 < p) {x : Fin n → Euc(p)}
    (hx0 : ∀ i, x i ⟨0, hp⟩ = 1) (F : Measure ℝ) [IsProbabilityMeasure F] {θ₀ : Euc(p)}
    {q ζ : ℝ} (hcdf : cdf F q = ζ) (Θ : Set Euc(p)) (V : Finset (Fin n → ℝ))
    (D : Euc(p) → Euc(p) → ℝ) (hθ : cqrQuantileParam hp θ₀ q ∈ Θ) {α : ℝ}
    (hB : α ≤ (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
      {u | cqrNuclearMap x ζ u (cqrQuantileParam hp θ₀ q) ∈
        empiricalDepthRegion V (cqrNuclearMap x ζ) D α (cqrQuantileParam hp θ₀ q)}) :
    let P_pi := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
    let Y : (Fin n → ℝ) → Fin n → ℝ := fun u i ↦ max 0 (⟪x i, θ₀⟫ + F.quantile (u i))
    let U_set : Set (Fin n → ℝ) := {u | ∀ i, u i ∈ Ioo 0 1}
    α ≤ P_pi.real {u | cqrQuantileParam hp θ₀ q ∈ genReproConfidenceSet Θ U_set
      (cqrEstimatingEq x ζ) (cqrNuclearMap x ζ)
      (empiricalDepthRegion V (cqrNuclearMap x ζ) D α) (Y u)} :=
  (measureReal_mem_cqr_quantileCoupled_ge hp hx0 F hcdf Θ
    (empiricalDepthRegion V (cqrNuclearMap x ζ) D α) hθ hB).2.2

end CensoredQuantileRegression

/-! ### Section 3.2, `ex:crq_b`: Generalized nuisance profiling and coordinate CQR inference -/

section GeneralizedNuisanceAndCRQb

section GenNuisance
variable {Ω Target Nuisance U Z T_space R : Type*}

/-- Guarded profile nuclear mapping for a generalized confidence-set family `Γ` evaluated at
observed data `z_obs`: `inf_{ξ̃ : (η, ξ̃) ∈ Θ} reproMinLevel Γ z_obs (η, ξ̃)`. -/
noncomputable def genProfileNuclearMap (Θ : Set (Target × Nuisance))
    (Γ : ℝ → Z → Set (Target × Nuisance)) (z_obs : Z) (η : Target) : ℝ :=
  sInf (insert (1 : ℝ) {v | ∃ ξ_tilde, (η, ξ_tilde) ∈ Θ ∧ v = reproMinLevel Γ z_obs (η, ξ_tilde)})

private lemma bddBelow_insert_genProfile (Θ : Set (Target × Nuisance))
    (Γ : ℝ → Z → Set (Target × Nuisance)) (z_obs : Z) (η : Target) :
    BddBelow (insert (1 : ℝ)
      {v | ∃ ξ_tilde, (η, ξ_tilde) ∈ Θ ∧ v = reproMinLevel Γ z_obs (η, ξ_tilde)}) :=
  ⟨0, fun _ hx ↦ hx.elim (fun h ↦ by linarith)
    fun ⟨ξ_tilde, _, hv⟩ ↦ hv ▸ (reproMinLevel_mem_Icc Γ z_obs (η, ξ_tilde)).1⟩

/-- Upper bound `genProfileNuclearMap Θ Γ z_obs η ≤ reproMinLevel Γ z_obs (η, ξ)` for any
feasible `(η, ξ) ∈ Θ`. -/
lemma genProfileNuclearMap_le_of_mem {Θ : Set (Target × Nuisance)}
    (Γ : ℝ → Z → Set (Target × Nuisance)) (z_obs : Z) {η : Target} {ξ : Nuisance}
    (hθ : (η, ξ) ∈ Θ) :
    genProfileNuclearMap Θ Γ z_obs η ≤ reproMinLevel Γ z_obs (η, ξ) :=
  csInf_le (bddBelow_insert_genProfile Θ Γ z_obs η) (mem_insert_of_mem 1 ⟨ξ, hθ, rfl⟩)

/-- Generalized nuisance-profiled confidence set `{η | ∃ u ∈ U_set, ∃ ξ, (η, ξ) ∈ Θ ∧
g z_obs (η, ξ) u = 0 ∧ genProfileNuclearMap Θ Γ z_obs η ≤ α}`. -/
def genNuisanceConfidenceSet [Zero R] (Θ : Set (Target × Nuisance)) (U_set : Set U)
    (Γ : ℝ → Z → Set (Target × Nuisance)) (g : Z → Target × Nuisance → U → R)
    (α : ℝ) (z_obs : Z) : Set Target :=
  {η | ∃ u ∈ U_set, ∃ ξ, (η, ξ) ∈ Θ ∧ g z_obs (η, ξ) u = 0 ∧
    genProfileNuclearMap Θ Γ z_obs η ≤ α}

/-- Repaired empirical-depth formula (generalized Lemma 3) for `reproMinLevel` under an arbitrary
generalized model equation `g z_obs (η, ξ_tilde) u* = 0`. -/
theorem lemma3_genProfile_empiricalDepth_eq [Zero R] {Θ : Set (Target × Nuisance)} {U_set : Set U}
    {g : Z → Target × Nuisance → U → R} {T_a : U → Target × Nuisance → T_space}
    {D : Target × Nuisance → T_space → ℝ} {V : Finset U} (hV : V.Nonempty)
    {η : Target} {ξ_tilde : Nuisance} (hθ_tilde : (η, ξ_tilde) ∈ Θ) (z_obs : Z) :
    reproMinLevel (fun α' ↦ genReproConfidenceSet Θ U_set g T_a (empiricalDepthRegion V T_a D α'))
        z_obs (η, ξ_tilde) =
      sInf (insert (1 : ℝ) ((fun u_star ↦ 1 - empiricalDepthCdf V T_a D (η, ξ_tilde)
        (D (η, ξ_tilde) (T_a u_star (η, ξ_tilde)))) ''
        {u_star ∈ U_set | g z_obs (η, ξ_tilde) u_star = 0})) := by
  let A := {u_star ∈ U_set | g z_obs (η, ξ_tilde) u_star = 0}
  let c : U → ℝ := fun u_star ↦
    1 - empiricalDepthCdf V T_a D (η, ξ_tilde) (D (η, ξ_tilde) (T_a u_star (η, ξ_tilde)))
  have hc_Icc : ∀ u_star, c u_star ∈ Icc (0 : ℝ) 1 := fun u_star ↦ by
    have hm := empiricalDepthCdf_mem_Icc hV T_a D (η, ξ_tilde)
      (D (η, ξ_tilde) (T_a u_star (η, ξ_tilde)))
    exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
  let S_lhs : Set ℝ := insert (1 : ℝ) {α' ∈ Ioo (0 : ℝ) 1 | (η, ξ_tilde) ∈
    genReproConfidenceSet Θ U_set g T_a (empiricalDepthRegion V T_a D α') z_obs}
  have hbdd_lhs : BddBelow S_lhs := ⟨0, fun _ hx ↦ hx.elim (fun h ↦ by linarith) fun h ↦ h.1.1.le⟩
  have hbdd_rhs : BddBelow (insert (1 : ℝ) (c '' A)) :=
    ⟨0, fun _ hx ↦ hx.elim (fun h ↦ by linarith) fun ⟨u_star, _, hcu⟩ ↦ hcu ▸ (hc_Icc u_star).1⟩
  change sInf S_lhs = sInf (insert (1 : ℝ) (c '' A))
  refine le_antisymm (le_csInf (insert_nonempty _ _) fun y hy ↦ ?_)
    (le_csInf (insert_nonempty _ _) fun α' hα' ↦ ?_)
  · rcases mem_insert_iff.mp hy with rfl | ⟨u_star, huA, rfl⟩
    · exact csInf_le hbdd_lhs (mem_insert 1 _)
    · rcases eq_or_lt_of_le (hc_Icc u_star).2 with hcu1 | hcu_lt
      · exact hcu1 ▸ csInf_le hbdd_lhs (mem_insert 1 _)
      · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
        let α' : ℝ := (c u_star + min 1 (c u_star + ε)) / 2
        have hα'_Ioo : α' ∈ Ioo (0 : ℝ) 1 := ⟨by have := (hc_Icc u_star).1; positivity,
          by dsimp [α']; linarith [min_le_left 1 (c u_star + ε)]⟩
        have hcu_le : c u_star ≤ α' := by
          dsimp [α']; linarith [lt_min hcu_lt (lt_add_of_pos_right (c u_star) hε)]
        exact (csInf_le hbdd_lhs (mem_insert_of_mem 1 ⟨hα'_Ioo, hθ_tilde, u_star, huA.1, huA.2,
          mem_empiricalDepthRegion_iff.mpr (by dsimp [c] at hcu_le; linarith)⟩)).trans_lt
          (by dsimp [α']; linarith [min_le_right 1 (c u_star + ε)])
  · rcases mem_insert_iff.mp hα' with rfl | ⟨_, _, u_star, hu, hz, hdepth⟩
    · exact csInf_le hbdd_rhs (mem_insert 1 _)
    · rw [mem_empiricalDepthRegion_iff] at hdepth
      exact (csInf_le hbdd_rhs (mem_insert_of_mem 1 ⟨u_star, ⟨hu, hz⟩, rfl⟩)).trans
        (by dsimp [c]; linarith)

/-- Every coordinate projection of the joint generalized repro set at level `α ∈ (0, 1)` lies inside
the generalized profiled confidence set `genNuisanceConfidenceSet`. -/
theorem fst_image_genReproConfidenceSet_subset_genNuisanceConfidenceSet [Zero R]
    (Θ : Set (Target × Nuisance)) (U_set : Set U) (g : Z → Target × Nuisance → U → R)
    (T_a : U → Target × Nuisance → T_space) (B : ℝ → Target × Nuisance → Set T_space)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) (z_obs : Z) :
    Prod.fst '' genReproConfidenceSet Θ U_set g T_a (B α) z_obs ⊆
      genNuisanceConfidenceSet Θ U_set
        (fun α' ↦ genReproConfidenceSet Θ U_set g T_a (B α')) g α z_obs := by
  rintro η ⟨⟨_, ξ⟩, hmem, rfl⟩
  have ⟨hθ, u, hu, hz, _⟩ := hmem
  exact ⟨u, hu, ξ, hθ, hz, (genProfileNuclearMap_le_of_mem _ z_obs hθ).trans
    (reproMinLevel_le_of_mem hα hmem)⟩

/-- Finite-sample coverage guarantee `α ≤ P.real {ω | η₀ ∈ genNuisanceConfidenceSet ... (Z_rv ω)}`
for generalized estimating-equation models (generalized Theorem 3). -/
theorem theorem3_genNuisanceConfidenceSet_coverage [MeasurableSpace Ω] [Zero R] (P : Measure Ω)
    [IsFiniteMeasure P] {Θ : Set (Target × Nuisance)} {U_set : Set U}
    {g : Z → Target × Nuisance → U → R} {T_a : U → Target × Nuisance → T_space}
    {B : ℝ → Target × Nuisance → Set T_space} {U_rv : Ω → U} {Z_rv : Ω → Z}
    {η₀ : Target} {ξ₀ : Nuisance} (hθ₀ : (η₀, ξ₀) ∈ Θ)
    (hmodel : ∀ᵐ ω ∂P, U_rv ω ∈ U_set ∧ g (Z_rv ω) (η₀, ξ₀) (U_rv ω) = 0)
    {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hB : α ≤ P.real {ω | T_a (U_rv ω) (η₀, ξ₀) ∈ B α (η₀, ξ₀)}) :
    α ≤ P.real {ω | η₀ ∈ genNuisanceConfidenceSet Θ U_set
      (fun α' ↦ genReproConfidenceSet Θ U_set g T_a (B α')) g α (Z_rv ω)} := by
  refine (measureReal_mem_genReproConfidenceSet_ge_ae P hθ₀ hmodel hB).trans
    (measureReal_mono fun ω hω ↦ ?_)
  exact fst_image_genReproConfidenceSet_subset_genNuisanceConfidenceSet Θ U_set g T_a B hα (Z_rv ω)
    ⟨(η₀, ξ₀), hω, rfl⟩

end GenNuisance

/-- Reconstructs a full parameter vector `θ ∈ Euc(p' + 1)` from target coordinate `η = θ k` and
nuisance coordinates `ξ : Fin p' → ℝ` via `Fin.insertNth`. -/
noncomputable def cqrCoordParam {p' : ℕ} (k : Fin (p' + 1)) (η : ℝ) (ξ : Fin p' → ℝ) :
    Euc(p' + 1) :=
  WithLp.toLp 2 (k.insertNth η ξ)

/-- Reconstructing `cqrCoordParam k (θ k) (k.removeNth θ)` recovers `θ` identically. -/
@[simp]
lemma cqrCoordParam_self {p' : ℕ} (k : Fin (p' + 1)) (θ : Euc(p' + 1)) :
    cqrCoordParam k (θ k) (k.removeNth θ) = θ := by
  ext j; simp [cqrCoordParam]

/-- Coordinate-k scalar nuclear mapping `T_a(u, θ) = (cqrNuclearMap x ζ u θ)_k` for `ex:crq_b`. -/
noncomputable def cqrCoordNuclearMap {n p' : ℕ} (x : Fin n → Euc(p' + 1)) (ζ : ℝ)
    (k : Fin (p' + 1)) (u : Fin n → ℝ) (θ : ℝ × (Fin p' → ℝ)) : ℝ :=
  cqrNuclearMap x ζ u (cqrCoordParam k θ.1 θ.2) k

/-- Repaired profiled confidence set `Ξ_α(y_obs)` for the single censored quantile regression
coefficient `θ_k(ζ)` using empirical depth regions `empiricalDepthRegion V T_a D α'`. -/
noncomputable def cqrCoordConfidenceSet {n p' : ℕ} (Θ : Set Euc(p' + 1)) (U_set : Set (Fin n → ℝ))
    (x : Fin n → Euc(p' + 1)) (ζ : ℝ) (k : Fin (p' + 1)) (V : Finset (Fin n → ℝ))
    (D : ℝ × (Fin p' → ℝ) → ℝ → ℝ) (α : ℝ) (y_obs : Fin n → ℝ) : Set ℝ :=
  let Θ_split : Set (ℝ × (Fin p' → ℝ)) := {p | cqrCoordParam k p.1 p.2 ∈ Θ}
  let g_split := fun y (p : ℝ × (Fin p' → ℝ)) u ↦ cqrEstimatingEq x ζ y (cqrCoordParam k p.1 p.2) u
  let T_a := cqrCoordNuclearMap x ζ k
  genNuisanceConfidenceSet Θ_split U_set
    (fun α' ↦ genReproConfidenceSet Θ_split U_set g_split T_a (empiricalDepthRegion V T_a D α'))
    g_split α y_obs

/-- Finite-sample coverage `≥ α` of `cqrCoordConfidenceSet` for the `k`-th regression coefficient
`(cqrQuantileParam ... θ₀ q) k` in `ex:crq_b` under `F.quantile`-coupled `Uniform(0, 1)^n` draws. -/
theorem cqrCoordConfidenceSet_coverage {n p' : ℕ} {x : Fin n → Euc(p' + 1)}
    (hx0 : ∀ i, x i ⟨0, Nat.succ_pos p'⟩ = 1) (F : Measure ℝ)
    {θ₀ : Euc(p' + 1)} {q ζ : ℝ} (hcdf : cdf F q = ζ) (Θ : Set Euc(p' + 1))
    (k : Fin (p' + 1)) (V : Finset (Fin n → ℝ)) (D : ℝ × (Fin p' → ℝ) → ℝ → ℝ)
    (hθ : cqrQuantileParam (Nat.succ_pos p') θ₀ q ∈ Θ) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hB : α ≤ (Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1).real
      {u | cqrNuclearMap x ζ u (cqrQuantileParam (Nat.succ_pos p') θ₀ q) k ∈
        empiricalDepthRegion V (cqrCoordNuclearMap x ζ k) D α
          (cqrQuantileParam (Nat.succ_pos p') θ₀ q k,
            k.removeNth (cqrQuantileParam (Nat.succ_pos p') θ₀ q))}) :
    let P_pi := Measure.pi fun _ : Fin n ↦ TauCeti.Probability.uniformMeasure 0 1
    let Y : (Fin n → ℝ) → Fin n → ℝ := fun u i ↦
      max 0 (⟪x i, θ₀⟫ + F.quantile (u i))
    let U_set : Set (Fin n → ℝ) := {u | ∀ i, u i ∈ Ioo 0 1}
    α ≤ P_pi.real {u | cqrQuantileParam (Nat.succ_pos p') θ₀ q k ∈
      cqrCoordConfidenceSet Θ U_set x ζ k V D α (Y u)} := by
  intro P_pi Y U_set
  let θ_ζ := cqrQuantileParam (Nat.succ_pos p') θ₀ q
  let Θ_split : Set (ℝ × (Fin p' → ℝ)) := {p | cqrCoordParam k p.1 p.2 ∈ Θ}
  let g_split : (Fin n → ℝ) → ℝ × (Fin p' → ℝ) → (Fin n → ℝ) → Euc(p' + 1) :=
    fun y p u ↦ cqrEstimatingEq x ζ y (cqrCoordParam k p.1 p.2) u
  let T_a := cqrCoordNuclearMap x ζ k
  have hθ_split : (θ_ζ k, k.removeNth θ_ζ) ∈ Θ_split := by
    simpa [Θ_split, cqrCoordParam_self] using hθ
  have hmodel : ∀ᵐ u ∂P_pi, u ∈ U_set ∧ g_split (Y u) (θ_ζ k, k.removeNth θ_ζ) u = 0 := by
    filter_upwards [pi_uniformMeasure_zero_one_ae_Ioo n] with u hu
    refine ⟨hu, ?_⟩
    dsimp only [g_split]
    rw [cqrCoordParam_self]
    exact cqrEstimatingEq_eq_zero_of_powell (Nat.succ_pos p') hx0 fun i _ ↦ by
      rw [F.quantile_le_iff (hu i).1 (hu i).2, hcdf]
  have hB' : α ≤ P_pi.real {u | T_a u (θ_ζ k, k.removeNth θ_ζ) ∈
      empiricalDepthRegion V T_a D α (θ_ζ k, k.removeNth θ_ζ)} := by
    dsimp only [T_a, cqrCoordNuclearMap]
    simpa [cqrCoordParam_self] using hB
  exact theorem3_genNuisanceConfidenceSet_coverage P_pi
    (Θ := Θ_split) (U_set := U_set) (g := g_split) (T_a := T_a)
    (B := empiricalDepthRegion V T_a D) (U_rv := id) (Z_rv := Y)
    hθ_split hmodel hα hB'

private lemma cdf_stdGaussian_real_zero : cdf (gaussianReal 0 1) 0 = 1 / 2 := by
  let μ : Measure ℝ := gaussianReal 0 1
  have hneg : μ.map (fun x : ℝ ↦ -x) = μ := by
    simpa [μ] using gaussianReal_map_neg (μ := 0) (v := 1)
  have hsymm : μ.real (Ici (0 : ℝ)) = μ.real (Iic 0) := by
    have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iic (0 : ℝ) = Ici 0 := by ext x; simp
    rw [← hpre, ← map_measureReal_apply measurable_neg measurableSet_Iic, hneg]
  have h0 : μ {0} = 0 := by
    rw [gaussianReal_apply 0 one_ne_zero {0}, setLIntegral_measure_zero _ _ (measure_singleton 0)]
  have hinter : μ (Iic 0 ∩ Ici (0 : ℝ)) = 0 := by rw [Iic_inter_Ici, Set.Icc_self]; exact h0
  have hadd_e := measure_union_add_inter (μ := μ) (Iic (0 : ℝ)) (t := Ici (0 : ℝ))
    measurableSet_Ici
  rw [hinter, add_zero, Iic_union_Ici] at hadd_e
  have hadd : (1 : ℝ) = μ.real (Iic 0) + μ.real (Ici 0) := by
    have h := congrArg ENNReal.toReal hadd_e
    rw [measure_univ, ENNReal.toReal_one, ENNReal.toReal_add (measure_ne_top μ _)
      (measure_ne_top μ _)] at h
    exact h
  rw [cdf_eq_real]
  change μ.real (Iic 0) = 1 / 2
  linarith

/-- Non-vacuity witness for Example 2(B) and `ex:crq_b` on `n = 2`, `p = 2` with intercept
`x i 0 = 1`, `x 0 = ![1, 0]`, `x 1 = ![1, 1]`, `F = gaussianReal 0 1` (`ζ = 1 / 2`, `q = 0`),
`θ₀ = ![1, 1]`, invertible Gram matrix `!![2, 1; 1, 1]`, and joint & `k = 1` empirical-depth
coverage `≥ 1 / 2` over a 4-point Monte Carlo design `V`. -/
theorem cqr_example2B_and_ex_crq_b_witness :
    let x : Fin 2 → Euc(2) := ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1]]
    let θ₀ : Euc(2) := WithLp.toLp 2 ![1, 1]
    let Θ : Set Euc(2) := {θ | IsUnit (cqrGramMatrix x θ).det}
    let P_pi := Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1
    let Y : (Fin 2 → ℝ) → Fin 2 → ℝ := fun u i ↦
      max 0 (⟪x i, θ₀⟫ + (gaussianReal 0 1).quantile (u i))
    let U_set : Set (Fin 2 → ℝ) := {u | ∀ i, u i ∈ Ioo 0 1}
    let V : Finset (Fin 2 → ℝ) :=
      {![1 / 4, 1 / 4], ![1 / 4, 3 / 4], ![3 / 4, 1 / 4], ![3 / 4, 3 / 4]}
    let D₂ : Euc(2) → Euc(2) → ℝ := fun _ t ↦ -(‖t‖ ^ 2)
    let D₁ : ℝ × (Fin 1 → ℝ) → ℝ → ℝ := fun _ t ↦ -(t ^ 2)
    let θ_ζ := cqrQuantileParam (p := 2) (by omega) θ₀ 0
    (∀ i, x i ⟨0, by omega⟩ = 1) ∧ θ_ζ ∈ Θ ∧ cdf (gaussianReal 0 1) 0 = 1 / 2 ∧
      (∀ i, HasLaw (fun u : Fin 2 → ℝ ↦ (gaussianReal 0 1).quantile (u i))
        (gaussianReal 0 1) P_pi) ∧
      (1 / 2 : ℝ) ≤ P_pi.real {u | θ_ζ ∈ genReproConfidenceSet Θ U_set
        (cqrEstimatingEq x (1 / 2)) (cqrNuclearMap x (1 / 2))
        (empiricalDepthRegion V (cqrNuclearMap x (1 / 2)) D₂ (1 / 2)) (Y u)} ∧
      (1 / 2 : ℝ) ≤ P_pi.real {u | θ_ζ 1 ∈ cqrCoordConfidenceSet Θ U_set x (1 / 2) 1 V D₁
        (1 / 2) (Y u)} := by
  intro x θ₀ Θ P_pi Y U_set V D₂ D₁ θ_ζ
  have hx0 : ∀ i, x i ⟨0, by omega⟩ = 1 := fun i ↦ by fin_cases i <;> rfl
  have hθ_eq : θ_ζ = θ₀ := by dsimp [θ_ζ, cqrQuantileParam]; simp
  have hpos0 : 0 < ⟪x 0, θ_ζ⟫ := by
    rw [hθ_eq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [x, θ₀]
  have hpos1 : 0 < ⟪x 1, θ_ζ⟫ := by
    rw [hθ_eq, PiLp.inner_apply, Fin.sum_univ_two]; norm_num [x, θ₀]
  have hG : cqrGramMatrix x θ_ζ = !![2, 1; 1, 1] := by
    ext i j
    simp only [cqrGramMatrix, Fin.sum_univ_two, hpos0, hpos1, ↓reduceIte, Matrix.add_apply,
      Matrix.vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> norm_num [x]
  have hdet : (cqrGramMatrix x θ_ζ).det = 1 := by rw [hG, Matrix.det_fin_two]; norm_num
  have hθ_mem : θ_ζ ∈ Θ := by simp [Θ, hdet]
  have hGinv : (cqrGramMatrix x θ_ζ)⁻¹ = !![1, -1; -1, 2] := by
    have hdet2 : (!![2, 1; 1, 1] : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
      rw [Matrix.det_fin_two]; norm_num
    rw [hG, Matrix.inv_def, hdet2, Ring.inverse_one, one_smul, Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hT_vals : ∀ u : Fin 2 → ℝ,
      ((¬ u 0 ≤ 1 / 2 ∧ ¬ u 1 ≤ 1 / 2 → cqrNuclearMap x (1 / 2) u θ_ζ = 0) ∧
      (u 0 ≤ 1 / 2 ∧ ¬ u 1 ≤ 1 / 2 → cqrNuclearMap x (1 / 2) u θ_ζ = WithLp.toLp 2 ![1, -1]) ∧
      (¬ u 0 ≤ 1 / 2 ∧ u 1 ≤ 1 / 2 → cqrNuclearMap x (1 / 2) u θ_ζ = WithLp.toLp 2 ![0, 1]) ∧
      (u 0 ≤ 1 / 2 ∧ u 1 ≤ 1 / 2 → cqrNuclearMap x (1 / 2) u θ_ζ = WithLp.toLp 2 ![1, 0])) := by
    intro u
    have hmul (c₀ c₁ : ℝ) (hu0 : (if u 0 ≤ 1 / 2 then (1 : ℝ) else 0) = c₀)
        (hu1 : (if u 1 ≤ 1 / 2 then (1 : ℝ) else 0) = c₁) :
        cqrNuclearMap x (1 / 2) u θ_ζ = WithLp.toLp 2 ![c₀, c₁ - c₀] := by
      have hx_sum : (∑ i : Fin 2, if 0 < ⟪x i, θ_ζ⟫ ∧ u i ≤ 1 / 2 then (x i).ofLp else 0) =
          ![c₀ + c₁, c₁] := by
        have hv0 : (if 0 < ⟪x 0, θ_ζ⟫ ∧ u 0 ≤ 1 / 2 then (x 0).ofLp else 0) = ![c₀, 0] := by
          by_cases h0 : u 0 ≤ 1 / 2
          · have hc0 : c₀ = 1 := by rw [← hu0, ite_eq_left h0]
            subst hc0
            rw [ite_eq_left ⟨hpos0, h0⟩]; ext j; fin_cases j <;> rfl
          · have hc0 : c₀ = 0 := by rw [← hu0, ite_eq_right h0]
            subst hc0
            rw [ite_eq_right (fun h ↦ h0 h.2)]; ext j; fin_cases j <;> rfl
        have hv1 : (if 0 < ⟪x 1, θ_ζ⟫ ∧ u 1 ≤ 1 / 2 then (x 1).ofLp else 0) = ![c₁, c₁] := by
          by_cases h1 : u 1 ≤ 1 / 2
          · have hc1 : c₁ = 1 := by rw [← hu1, ite_eq_left h1]
            subst hc1
            rw [ite_eq_left ⟨hpos1, h1⟩]; ext j; fin_cases j <;> rfl
          · have hc1 : c₁ = 0 := by rw [← hu1, ite_eq_right h1]
            subst hc1
            rw [ite_eq_right (fun h ↦ h1 h.2)]; ext j; fin_cases j <;> rfl
        rw [Fin.sum_univ_two, hv0, hv1]
        ext j; fin_cases j <;> simp
      rw [cqrNuclearMap, hGinv, hx_sum]
      ext j; fin_cases j
      · simp [Matrix.mulVec, dotProduct]
      · simp [Matrix.mulVec, dotProduct]; ring
    refine ⟨fun ⟨h0, h1⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_, fun ⟨h0, h1⟩ ↦ ?_⟩
    · rw [hmul 0 0 (ite_eq_right_iff.mpr fun h ↦ (h0 h).elim)
        (ite_eq_right_iff.mpr fun h ↦ (h1 h).elim)]
      ext j; fin_cases j <;> simp
    · rw [hmul 1 0 (ite_eq_left_iff.mpr fun h ↦ (h h0).elim)
        (ite_eq_right_iff.mpr fun h ↦ (h1 h).elim)]
      ext j; fin_cases j <;> simp
    · rw [hmul 0 1 (ite_eq_right_iff.mpr fun h ↦ (h0 h).elim)
        (ite_eq_left_iff.mpr fun h ↦ (h h1).elim)]
      ext j; fin_cases j <;> simp
    · rw [hmul 1 1 (ite_eq_left_iff.mpr fun h ↦ (h h0).elim)
        (ite_eq_left_iff.mpr fun h ↦ (h h1).elim)]
      ext j; fin_cases j <;> simp
  have hVcard : V.card = 4 := by
    dsimp [V]
    rw [Finset.card_insert_of_notMem (by simp [funext_iff, Fin.forall_fin_two]; norm_num),
      Finset.card_insert_of_notMem (by simp [funext_iff, Fin.forall_fin_two]; norm_num),
      Finset.card_insert_of_notMem (by simp [funext_iff, Fin.forall_fin_two]; norm_num),
      Finset.card_singleton]
  have hD2_vals :
      ∀ u_s ∈ ({![1 / 4, 1 / 4], ![1 / 4, 3 / 4], ![3 / 4, 1 / 4]} : Finset (Fin 2 → ℝ)),
      D₂ θ_ζ (cqrNuclearMap x (1 / 2) u_s θ_ζ) ≤ -1 := by
    intro u_s hus
    simp only [Finset.mem_insert, Finset.mem_singleton] at hus
    rcases hus with rfl | rfl | rfl
    · rw [(hT_vals _).2.2.2 ⟨by norm_num, by norm_num⟩]
      dsimp [D₂]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    · rw [(hT_vals _).2.1 ⟨by norm_num, by norm_num⟩]
      dsimp [D₂]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    · rw [(hT_vals _).2.2.1 ⟨by norm_num, by norm_num⟩]
      dsimp [D₂]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hD2_top : ∀ t : Euc(2), -1 ≤ D₂ θ_ζ t →
      (1 / 2 : ℝ) ≤ empiricalDepthCdf V (cqrNuclearMap x (1 / 2)) D₂ θ_ζ (D₂ θ_ζ t) := by
    intro t ht
    have hsub : ({![1 / 4, 1 / 4], ![1 / 4, 3 / 4], ![3 / 4, 1 / 4]} : Finset (Fin 2 → ℝ)) ⊆
        V.filter fun u_s ↦ D₂ θ_ζ (cqrNuclearMap x (1 / 2) u_s θ_ζ) ≤ D₂ θ_ζ t := by
      intro u_s hus
      refine Finset.mem_filter.mpr ⟨?_, (hD2_vals u_s hus).trans ht⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hus
      rcases hus with rfl | rfl | rfl <;> simp [V]
    have hc3 :
        3 ≤ (V.filter fun u_s ↦ D₂ θ_ζ (cqrNuclearMap x (1 / 2) u_s θ_ζ) ≤ D₂ θ_ζ t).card := by
      refine le_trans ?_ (Finset.card_le_card hsub)
      rw [Finset.card_insert_of_notMem (by simp [funext_iff, Fin.forall_fin_two]; norm_num),
        Finset.card_insert_of_notMem (by simp [funext_iff, Fin.forall_fin_two]; norm_num),
        Finset.card_singleton]
    rw [empiricalDepthCdf_def, hVcard]
    have h3 : (3 : ℝ) ≤
        (V.filter fun u_s ↦ D₂ θ_ζ (cqrNuclearMap x (1 / 2) u_s θ_ζ) ≤ D₂ θ_ζ t).card := by
      exact_mod_cast hc3
    linarith
  have : IsProbabilityMeasure P_pi := Measure.pi.instIsProbabilityMeasure _
  have hB2 : (1 / 2 : ℝ) ≤ P_pi.real {u | cqrNuclearMap x (1 / 2) u θ_ζ ∈
      empiricalDepthRegion V (cqrNuclearMap x (1 / 2)) D₂ (1 / 2) θ_ζ} := by
    let box : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Ioc (1 / 2 : ℝ) 1
    have hvol : P_pi.real box = 1 / 4 := by
      rw [Measure.real, Measure.pi_pi]
      have hIoc : TauCeti.Probability.uniformMeasure 0 1 (Ioc (1 / 2 : ℝ) 1) =
          ENNReal.ofReal (1 / 2) := by
        rw [TauCeti.Probability.uniformMeasure_apply]
        have hinter : Ioc (1 / 2 : ℝ) 1 ∩ Ioc 0 1 = Ioc (1 / 2) 1 :=
          inter_eq_left.mpr (Ioc_subset_Ioc_left (by norm_num))
        rw [hinter, Real.volume_Ioc]; norm_num
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hIoc, ENNReal.toReal_pow]
      norm_num
    have hu1_prob : P_pi.real {u : Fin 2 → ℝ | u 1 ≤ 1 / 2} = 1 / 2 := by
      have hpre : {u : Fin 2 → ℝ | u 1 ≤ 1 / 2} =
          (fun u : Fin 2 → ℝ ↦ u 1) ⁻¹' Iic (1 / 2) := rfl
      have hlaw1 : HasLaw (fun u : Fin 2 → ℝ ↦ u 1)
          (TauCeti.Probability.uniformMeasure 0 1) P_pi :=
        (measurePreserving_eval (fun _ : Fin 2 ↦ TauCeti.Probability.uniformMeasure 0 1) 1).hasLaw
      have hinter : Iic (1 / 2 : ℝ) ∩ Ioc (0 : ℝ) 1 = Ioc 0 (1 / 2) := by
        ext t; simp only [mem_inter_iff, mem_Iic, mem_Ioc]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, by linarith⟩⟩
      rw [hpre, ← map_measureReal_apply (measurable_pi_apply 1) measurableSet_Iic, hlaw1.map_eq,
        Measure.real, TauCeti.Probability.uniformMeasure_apply, hinter, Real.volume_Ioc]
      norm_num
    have hdisj : Disjoint {u : Fin 2 → ℝ | u 1 ≤ 1 / 2} box :=
      Set.disjoint_left.mpr fun u hu1 hu2 ↦ not_lt_of_ge hu1 (hu2 1 trivial).1
    have hm_box : MeasurableSet box := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    have hsub : {u : Fin 2 → ℝ | u 1 ≤ 1 / 2} ∪ box ⊆
        {u | cqrNuclearMap x (1 / 2) u θ_ζ ∈
          empiricalDepthRegion V (cqrNuclearMap x (1 / 2)) D₂ (1 / 2) θ_ζ} := by
      rintro u (hu1 | hub)
      · change cqrNuclearMap x (1 / 2) u θ_ζ ∈
          empiricalDepthRegion V (cqrNuclearMap x (1 / 2)) D₂ (1 / 2) θ_ζ
        rw [mem_empiricalDepthRegion_iff]
        have htop : (1 / 2 : ℝ) ≤ empiricalDepthCdf V (cqrNuclearMap x (1 / 2)) D₂ θ_ζ
            (D₂ θ_ζ (cqrNuclearMap x (1 / 2) u θ_ζ)) := by
          refine hD2_top _ ?_
          by_cases hu0 : u 0 ≤ 1 / 2
          · rw [(hT_vals u).2.2.2 ⟨hu0, hu1⟩]
            dsimp [D₂]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
          · rw [(hT_vals u).2.2.1 ⟨hu0, hu1⟩]
            dsimp [D₂]; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
        linarith
      · change cqrNuclearMap x (1 / 2) u θ_ζ ∈
          empiricalDepthRegion V (cqrNuclearMap x (1 / 2)) D₂ (1 / 2) θ_ζ
        rw [mem_empiricalDepthRegion_iff,
          (hT_vals u).1 ⟨not_le.mpr (hub 0 trivial).1, not_le.mpr (hub 1 trivial).1⟩]
        have htop := hD2_top 0 (by simp [D₂])
        linarith
    calc
      (1 / 2 : ℝ) ≤ 3 / 4 := by norm_num
      _ = P_pi.real ({u : Fin 2 → ℝ | u 1 ≤ 1 / 2} ∪ box) := by
        rw [measureReal_union hdisj hm_box, hu1_prob, hvol]; norm_num
      _ ≤ P_pi.real {u | cqrNuclearMap x (1 / 2) u θ_ζ ∈
          empiricalDepthRegion V (cqrNuclearMap x (1 / 2)) D₂ (1 / 2) θ_ζ} :=
        measureReal_mono hsub
  have hB1 : (1 / 2 : ℝ) ≤ P_pi.real {u | cqrNuclearMap x (1 / 2) u θ_ζ 1 ∈
      empiricalDepthRegion V (cqrCoordNuclearMap x (1 / 2) 1) D₁ (1 / 2)
        (θ_ζ 1, (1 : Fin 2).removeNth θ_ζ)} := by
    have huniv : {u | cqrNuclearMap x (1 / 2) u θ_ζ 1 ∈
        empiricalDepthRegion V (cqrCoordNuclearMap x (1 / 2) 1) D₁ (1 / 2)
          (θ_ζ 1, (1 : Fin 2).removeNth θ_ζ)} = Set.univ := by
      ext u
      simp only [mem_ofPred_eq, mem_univ, iff_true, mem_empiricalDepthRegion_iff]
      have hge_neg1 : ∀ w : Fin 2 → ℝ, -1 ≤ D₁ (θ_ζ 1, (1 : Fin 2).removeNth θ_ζ)
          (cqrNuclearMap x (1 / 2) w θ_ζ 1) := fun w ↦ by
        dsimp [D₁]
        by_cases hw0 : w 0 ≤ 1 / 2 <;> by_cases hw1 : w 1 ≤ 1 / 2
        · rw [(hT_vals w).2.2.2 ⟨hw0, hw1⟩]; norm_num
        · rw [(hT_vals w).2.1 ⟨hw0, hw1⟩]; norm_num
        · rw [(hT_vals w).2.2.1 ⟨hw0, hw1⟩]; norm_num
        · rw [(hT_vals w).1 ⟨hw0, hw1⟩]; norm_num
      have hsub1 : ({![1 / 4, 3 / 4], ![3 / 4, 1 / 4]} : Finset (Fin 2 → ℝ)) ⊆
          V.filter fun u_s ↦
            D₁ (θ_ζ 1, (1 : Fin 2).removeNth θ_ζ)
              (cqrCoordNuclearMap x (1 / 2) 1 u_s (θ_ζ 1, (1 : Fin 2).removeNth θ_ζ)) ≤
            D₁ (θ_ζ 1, (1 : Fin 2).removeNth θ_ζ) (cqrNuclearMap x (1 / 2) u θ_ζ 1) := by
        intro u_s hus
        refine Finset.mem_filter.mpr ⟨?_, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hus
          rcases hus with rfl | rfl <;> simp [V]
        · rw [cqrCoordNuclearMap, cqrCoordParam_self]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hus
          rcases hus with rfl | rfl
          · have hlhs : D₁ (θ_ζ 1, (1 : Fin 2).removeNth θ_ζ)
                (cqrNuclearMap x (1 / 2) ![1 / 4, 3 / 4] θ_ζ 1) = -1 := by
              rw [(hT_vals _).2.1 ⟨by norm_num, by norm_num⟩]; dsimp [D₁]; norm_num
            rw [hlhs]; exact hge_neg1 u
          · have hlhs : D₁ (θ_ζ 1, (1 : Fin 2).removeNth θ_ζ)
                (cqrNuclearMap x (1 / 2) ![3 / 4, 1 / 4] θ_ζ 1) = -1 := by
              rw [(hT_vals _).2.2.1 ⟨by norm_num, by norm_num⟩]; dsimp [D₁]; norm_num
            rw [hlhs]; exact hge_neg1 u
      have hc2 : 2 ≤ (V.filter fun u_s ↦
          D₁ (θ_ζ 1, (1 : Fin 2).removeNth θ_ζ)
            (cqrCoordNuclearMap x (1 / 2) 1 u_s (θ_ζ 1, (1 : Fin 2).removeNth θ_ζ)) ≤
          D₁ (θ_ζ 1, (1 : Fin 2).removeNth θ_ζ) (cqrNuclearMap x (1 / 2) u θ_ζ 1)).card := by
        refine le_trans ?_ (Finset.card_le_card hsub1)
        rw [Finset.card_insert_of_notMem (by simp [funext_iff, Fin.forall_fin_two]; norm_num),
          Finset.card_singleton]
      rw [empiricalDepthCdf_def, hVcard]
      have : (2 : ℝ) ≤ (V.filter fun u_s ↦
          D₁ (θ_ζ 1, (1 : Fin 2).removeNth θ_ζ)
            (cqrCoordNuclearMap x (1 / 2) 1 u_s (θ_ζ 1, (1 : Fin 2).removeNth θ_ζ)) ≤
          D₁ (θ_ζ 1, (1 : Fin 2).removeNth θ_ζ) (cqrNuclearMap x (1 / 2) u θ_ζ 1)).card := by
        exact_mod_cast hc2
      linarith
    rw [huniv, probReal_univ]; norm_num
  have hmain := measureReal_mem_cqr_quantileCoupled_ge (p := 2) (by omega) hx0 (gaussianReal 0 1)
    cdf_stdGaussian_real_zero Θ (empiricalDepthRegion V (cqrNuclearMap x (1 / 2)) D₂ (1 / 2))
    hθ_mem hB2
  refine ⟨hx0, hθ_mem, cdf_stdGaussian_real_zero, hmain.2.1, hmain.2.2, ?_⟩
  exact cqrCoordConfidenceSet_coverage hx0 (gaussianReal 0 1) cdf_stdGaussian_real_zero Θ 1 V D₁
    hθ_mem (by norm_num) hB1

end GeneralizedNuisanceAndCRQb

end Papers.arxiv_2206_06421
