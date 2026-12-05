module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianjun Jin, Shuan Tang, Xiaogao Feng,
   "Hilbert-type operators acting between weighted Fock spaces", arXiv:2205.05210,
   https://arxiv.org/abs/2205.05210, DOI: https://doi.org/10.1007/s11785-022-01284-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.FiniteRange
public import Papers.arxiv_2205_05210.HilbertBoundedness

import Mathlib.Analysis.InnerProductSpace.Dual
import Papers.arxiv_2205_05210.Lemmas
import TauCeti.Analysis.Normed.Operator.Compact.Finite.Rank

/-!
# Section 5: Compactness of $\mathbf{H}_\mu$ (Theorem 1.7)

Formalization of Section 1 lines 201--208 and Section 5 (Theorem 1.7, `\label{main-3}`) of Jianjun
Jin, Shuan Tang, and Xiaogao Feng, *Hilbert-type operators acting between weighted Fock spaces*
(`arXiv:2205.05210v1`, *Complex Anal. Oper. Theory* **16**, 103 (2022)), proved under standard
Lean axioms.

## Main declarations

* `Papers.«arxiv-2205.05210».truncatedMeasureHilbertKernel`,
  `Papers.«arxiv-2205.05210».measureHilbertCLM`,
  `Papers.«arxiv-2205.05210».truncatedMeasureHilbertCLM`,
  `Papers.«arxiv-2205.05210».hasFiniteRange_truncatedMeasureHilbertCLM`,
  `Papers.«arxiv-2205.05210».isCompactOperator_truncatedMeasureHilbertCLM`: finite-rank
  truncations $\mathbf{H}_\mu^{[N]}$ and their compactness.
* `Papers.«arxiv-2205.05210».tendsto_truncatedMeasureHilbertCLM`,
  `Papers.«arxiv-2205.05210».isCompactMeasureHilbertOp_of_isVanishingCarleson`: operator-norm
  convergence of $\mathbf{H}_\mu^{[N]}$ to $\mathbf{H}_\mu$ and sufficiency of the vanishing
  Carleson condition.
* `Papers.«arxiv-2205.05210».compactTestVec`,
  `Papers.«arxiv-2205.05210».exists_norm_compactTestVec_le`,
  `Papers.«arxiv-2205.05210».tendsto_inner_testVec`,
  `Papers.«arxiv-2205.05210».tendsto_norm_op_testVec_of_isCompactOperator`,
  `Papers.«arxiv-2205.05210».isVanishingUnitIntervalCarleson_of_isCompactMeasureHilbertOp`:
  weak convergence of $\widetilde{f}_w$, image norm decay under compactness, and necessity of the
  vanishing Carleson condition.
* `Papers.«arxiv-2205.05210».isCompactMeasureHilbertOp_iff_isVanishingCarleson`: Theorem 1.7
  (`\label{main-3}`).

## Source correspondence

From `main.tex`: Section 1 (L201--208) and Section 5 (L398--442).

## Formalization notes

* Section 5 (`main.tex` L410, L414): the squared norm identity for $(\mathbf{H}_\mu -
  \mathbf{H}_\mu^{[\mathfrak{N}]})(f)$ omits the $n!$ weight inside $\sum (n + \theta)^\beta
  |b_n|^2 n!$ in L410 and drops $n!^{-1/2}$ and $\sqrt{k!}$ in L414; the proof here tracks the
  exact weighted $\ell^2$ norm using `WeightedFockSpace.norm_sq_eq_tsum` and
  `tsum_tail_fockMatrixOpCoeff_le_of_tail_le_checkHilbertKernel`.
-/

public noncomputable section

namespace Papers.arxiv_2205_05210

open Complex Filter MeasureTheory Metric Set Topology InnerProductSpace Asymptotics
open scoped ENNReal NNReal Real

/-! ### 1. Finite-Rank Truncations $\mathbf{H}_\mu^{[N]}$ -/

/-- Kernel of the `N`-th finite-rank truncation $\mathbf{H}_\mu^{[N]}$ of $\mathbf{H}_\mu$
(`main.tex` L400--402). -/
def truncatedMeasureHilbertKernel (μ : Measure (Set.Ico (0 : ℝ) 1)) (N n k : ℕ) : ℝ :=
  if n ≤ N then measureHilbertKernel μ n k else 0

theorem truncatedMeasureHilbertKernel_def (μ : Measure (Set.Ico (0 : ℝ) 1)) (N n k : ℕ) :
    truncatedMeasureHilbertKernel μ N n k =
      if n ≤ N then measureHilbertKernel μ n k else 0 := by rfl

@[simp, grind =] theorem truncatedMeasureHilbertKernel_apply (μ : Measure (Set.Ico (0 : ℝ) 1))
    (N n k : ℕ) :
    truncatedMeasureHilbertKernel μ N n k = if n ≤ N then carlesonMoment μ (k + n) else 0 := by
  rw [truncatedMeasureHilbertKernel_def, measureHilbertKernel_apply]

private lemma exists_measureHilbertKernel_le {θ α β : ℝ} (hθ : 0 < θ) (hα₂ : α < 1)
    (hβ₁ : -1 < β) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (hμ : IsUnitIntervalCarleson (1 + (β - α) / 2) μ) :
    ∃ C₀ > 0, ∀ n k : ℕ, |measureHilbertKernel μ n k| ≤ C₀ * checkHilbertKernel θ α β n k := by
  have hs : 0 < 1 + (β - α) / 2 := by linarith
  obtain ⟨C₀, hC₀, hmom⟩ := exists_carlesonMoment_le hs hθ hμ
  refine ⟨C₀, hC₀, fun n k ↦ ?_⟩
  rw [measureHilbertKernel_apply, abs_of_nonneg (carlesonMoment_nonneg μ (k + n)),
    checkHilbertKernel_apply, ← Real.rpow_neg (by positivity)]
  simpa only [Nat.cast_add] using hmom (k + n)

/-- The continuous linear operator $\mathbf{H}_\mu : \mathcal{F}^2_{\theta, \alpha} \to
\mathcal{F}^2_{\theta, \beta}$ associated with a `(1 + (β - α) / 2)`-Carleson measure `μ`. -/
def measureHilbertCLM {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1) (hβ₁ : -1 < β)
    (hβ₂ : β < 1) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (hμ : IsUnitIntervalCarleson (1 + (β - α) / 2) μ) :
    WeightedFockSpace θ α →L[ℂ] WeightedFockSpace θ β :=
  mkWeightedFockMatrixCLM_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂
    (exists_measureHilbertKernel_le hθ hα₂ hβ₁ hμ).choose_spec.2

@[simp] theorem entireTaylorCoeff_measureHilbertCLM {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α)
    (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (hμ : IsUnitIntervalCarleson (1 + (β - α) / 2) μ) (f : WeightedFockSpace θ α) (n : ℕ) :
    entireTaylorCoeff (measureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ hμ f) n =
      fockMatrixOpCoeff (measureHilbertKernel μ) f n :=
  entireTaylorCoeff_mkWeightedFockMatrixCLM_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂ _ f n

theorem hasSum_measureHilbertCLM {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1)
    (hβ₁ : -1 < β) (hβ₂ : β < 1) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (hμ : IsUnitIntervalCarleson (1 + (β - α) / 2) μ) (f : WeightedFockSpace θ α) (n : ℕ) :
    HasSum (fun k : ℕ ↦ (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
      (measureHilbertKernel μ n k : ℂ) * entireTaylorCoeff f k *
      ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))
      (entireTaylorCoeff (measureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ hμ f) n) :=
  hasSum_mkWeightedFockMatrixCLM_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂ _ f n

private lemma truncatedMeasureHilbertKernel_le {θ α β : ℝ} (hθ : 0 < θ) (hα₂ : α < 1)
    (hβ₁ : -1 < β) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (hμ : IsUnitIntervalCarleson (1 + (β - α) / 2) μ) (N : ℕ) :
    let hC := exists_measureHilbertKernel_le hθ hα₂ hβ₁ hμ
    ∀ n k : ℕ, |truncatedMeasureHilbertKernel μ N n k| ≤
      hC.choose * checkHilbertKernel θ α β n k := fun n k ↦ by
  rw [truncatedMeasureHilbertKernel_def]
  split_ifs
  · exact (exists_measureHilbertKernel_le hθ hα₂ hβ₁ hμ).choose_spec.2 n k
  · rw [abs_zero]
    exact mul_nonneg (exists_measureHilbertKernel_le hθ hα₂ hβ₁ hμ).choose_spec.1.le
      (checkHilbertKernel_pos hθ α β n k).le

/-- The finite-rank truncation $\mathbf{H}_\mu^{[N]} : \mathcal{F}^2_{\theta, \alpha} \to
\mathcal{F}^2_{\theta, \beta}$ (`main.tex` L400--402). -/
def truncatedMeasureHilbertCLM {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1)
    (hβ₁ : -1 < β) (hβ₂ : β < 1) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (hμ : IsUnitIntervalCarleson (1 + (β - α) / 2) μ) (N : ℕ) :
    WeightedFockSpace θ α →L[ℂ] WeightedFockSpace θ β :=
  mkWeightedFockMatrixCLM_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂
    (truncatedMeasureHilbertKernel_le hθ hα₂ hβ₁ hμ N)

@[simp] theorem entireTaylorCoeff_truncatedMeasureHilbertCLM {θ α β : ℝ} (hθ : 0 < θ)
    (hα₁ : -1 < α) (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (hμ : IsUnitIntervalCarleson (1 + (β - α) / 2) μ) (N : ℕ) (f : WeightedFockSpace θ α)
    (n : ℕ) :
    entireTaylorCoeff (truncatedMeasureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ hμ N f) n =
      if n ≤ N then fockMatrixOpCoeff (measureHilbertKernel μ) f n else 0 := by
  dsimp only [truncatedMeasureHilbertCLM]
  rw [entireTaylorCoeff_mkWeightedFockMatrixCLM_of_le_checkHilbertKernel, fockMatrixOpCoeff_def]
  by_cases hn : n ≤ N
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hn).elim, fockMatrixOpCoeff_def]
    refine tsum_congr fun k ↦ ?_
    rw [truncatedMeasureHilbertKernel_def, ite_eq_left_iff.mpr fun h ↦ (h hn).elim]
  · rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim]
    have hzero : ∀ k : ℕ, (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
        (truncatedMeasureHilbertKernel μ N n k : ℂ) * entireTaylorCoeff f k *
        ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) = 0 := fun k ↦ by
      rw [truncatedMeasureHilbertKernel_def, ite_eq_right_iff.mpr fun h ↦ (hn h).elim,
        Complex.ofReal_zero, mul_zero, zero_mul, zero_mul]
    simp_rw [hzero]
    exact tsum_zero

theorem hasSum_truncatedMeasureHilbertCLM {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α) (hα₂ : α < 1)
    (hβ₁ : -1 < β) (hβ₂ : β < 1) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (hμ : IsUnitIntervalCarleson (1 + (β - α) / 2) μ) (N : ℕ) (f : WeightedFockSpace θ α)
    (n : ℕ) :
    HasSum (fun k : ℕ ↦ (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
      (truncatedMeasureHilbertKernel μ N n k : ℂ) * entireTaylorCoeff f k *
      ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))
      (entireTaylorCoeff (truncatedMeasureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ hμ N f) n) :=
  hasSum_mkWeightedFockMatrixCLM_of_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂ _ f n

/-- Each truncated operator $\mathbf{H}_\mu^{[N]}$ has finite-dimensional range (`main.tex` L403).
-/
theorem hasFiniteRange_truncatedMeasureHilbertCLM {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α)
    (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (hμ : IsUnitIntervalCarleson (1 + (β - α) / 2) μ) (N : ℕ) :
    (truncatedMeasureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ hμ N :
      WeightedFockSpace θ α →ₗ[ℂ] WeightedFockSpace θ β).HasFiniteRange := by
  classical
  let T := truncatedMeasureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ hμ N
  let gens : Finset (WeightedFockSpace θ β) :=
    (Finset.range (N + 1)).image (WeightedFockSpace.monomial θ β)
  let S : Submodule ℂ (WeightedFockSpace θ β) := Submodule.span ℂ (gens : Set _)
  have hS_fg : S.FG := ⟨gens, rfl⟩
  have hS_noeth : IsNoetherian ℂ S := isNoetherian_of_fg_of_noetherian S hS_fg
  have hrange_le :
      LinearMap.range (T : WeightedFockSpace θ α →ₗ[ℂ] WeightedFockSpace θ β) ≤ S := by
    rintro _ ⟨f, rfl⟩
    have hpoly : T f = ∑ n ∈ Finset.range (N + 1),
        entireTaylorCoeff (T f) n • WeightedFockSpace.monomial θ β n := by
      refine WeightedFockSpace.eq_of_entireTaylorCoeff_eq fun m ↦ ?_
      symm
      calc entireTaylorCoeff (∑ n ∈ Finset.range (N + 1),
              entireTaylorCoeff (T f) n • WeightedFockSpace.monomial θ β n :
              WeightedFockSpace θ β) m
          = WeightedFockSpace.taylorCoeffCLM θ β m (∑ n ∈ Finset.range (N + 1),
              entireTaylorCoeff (T f) n • WeightedFockSpace.monomial θ β n) :=
            (WeightedFockSpace.taylorCoeffCLM_apply θ β m _).symm
        _ = ∑ n ∈ Finset.range (N + 1),
              entireTaylorCoeff (T f) n *
                WeightedFockSpace.taylorCoeffCLM θ β m (WeightedFockSpace.monomial θ β n) := by
            rw [map_sum]; simp_rw [map_smul, smul_eq_mul]
        _ = if m ≤ N then entireTaylorCoeff (T f) m else 0 := by
            simp_rw [WeightedFockSpace.taylorCoeffCLM_apply,
              WeightedFockSpace.entireTaylorCoeff_monomial, mul_ite, mul_one, mul_zero,
              Finset.sum_ite_eq, Finset.mem_range, Nat.lt_succ_iff]
        _ = entireTaylorCoeff (T f) m := by
            by_cases hm : m ≤ N
            · rw [ite_eq_left_iff.mpr fun h ↦ (h hm).elim]
            · rw [ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
              dsimp only [T]
              rw [entireTaylorCoeff_truncatedMeasureHilbertCLM,
                ite_eq_right_iff.mpr fun h ↦ (hm h).elim]
    rw [ContinuousLinearMap.coe_coe, hpoly]
    refine Submodule.sum_mem S fun n hn ↦ Submodule.smul_mem S _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem (WeightedFockSpace.monomial θ β) hn)
  rw [LinearMap.hasFiniteRange_iff_range]
  exact isNoetherian_submodule.mp hS_noeth _ hrange_le

/-- Each finite-rank truncation $\mathbf{H}_\mu^{[N]}$ is a compact operator (`main.tex` L403). -/
theorem isCompactOperator_truncatedMeasureHilbertCLM {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α)
    (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (hμ : IsUnitIntervalCarleson (1 + (β - α) / 2) μ) (N : ℕ) :
    IsCompactOperator (truncatedMeasureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ hμ N) :=
  (hasFiniteRange_truncatedMeasureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ hμ N).isCompactOperator

/-! ### 2. Sufficiency in Theorem 1.7 -/

/-- Under the vanishing `(1 + (β - α) / 2)`-Carleson condition, the finite-rank truncations
$\mathbf{H}_\mu^{[N]}$ converge to $\mathbf{H}_\mu$ in the operator norm (`main.tex` L405--419).
-/
theorem tendsto_truncatedMeasureHilbertCLM {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α)
    (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (hμ : IsVanishingUnitIntervalCarleson (1 + (β - α) / 2) μ) :
    Tendsto
      (fun N : ℕ ↦
        truncatedMeasureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ hμ.isUnitIntervalCarleson N)
      atTop (𝓝 (measureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ hμ.isUnitIntervalCarleson)) := by
  let B : ℝ := realBeta ((1 + β) / 2) ((1 - α) / 2) + θ⁻¹
  have hB : 0 < B := add_pos (realBeta_pos (by linarith) (by linarith)) (inv_pos.mpr hθ)
  have hs : 0 < 1 + (β - α) / 2 := by linarith
  have hlo := carlesonMoment_isLittleO hs hθ hμ
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := ε / (2 * B)
  have hδ : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (Asymptotics.isLittleO_iff.mp hlo hδ)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  have htail_bd : ∀ n, N < n → ∀ k,
      |measureHilbertKernel μ n k| ≤ δ * checkHilbertKernel θ α β n k := fun n hn k ↦ by
    have hkn : N₀ ≤ k + n := by omega
    have hstep := hN₀ (k + n) hkn
    rw [Real.norm_of_nonneg (carlesonMoment_nonneg μ (k + n)),
      Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)] at hstep
    rw [measureHilbertKernel_apply, abs_of_nonneg (carlesonMoment_nonneg μ (k + n)),
      checkHilbertKernel_apply, ← Real.rpow_neg (by positivity)]
    simpa only [Nat.cast_add] using hstep
  have hnorm_le : ‖measureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ hμ.isUnitIntervalCarleson -
      truncatedMeasureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ hμ.isUnitIntervalCarleson N‖ ≤ ε / 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
    let g := (measureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ hμ.isUnitIntervalCarleson -
      truncatedMeasureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ hμ.isUnitIntervalCarleson N) f
    have hcoeff : ∀ n : ℕ, entireTaylorCoeff g n =
        if N < n then fockMatrixOpCoeff (measureHilbertKernel μ) f n else 0 := fun n ↦ by
      have hg : g = measureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ hμ.isUnitIntervalCarleson f -
          truncatedMeasureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ hμ.isUnitIntervalCarleson N f := rfl
      rw [hg, WeightedFockSpace.entireTaylorCoeff_coe_sub, entireTaylorCoeff_measureHilbertCLM,
        entireTaylorCoeff_truncatedMeasureHilbertCLM]
      by_cases hn : n ≤ N
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hn).elim, sub_self,
          ite_eq_right_iff.mpr fun h ↦ ((not_lt.mpr hn) h).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hn h).elim, sub_zero,
          ite_eq_left_iff.mpr fun h ↦ (h (not_le.mp hn)).elim]
    have hsq : ‖g‖ ^ 2 ≤ ((ε / 2) * ‖f‖) ^ 2 := by
      rw [WeightedFockSpace.norm_sq_eq_tsum hθ g]
      have hrewrite : (fun n : ℕ ↦ ((n : ℝ) + θ) ^ β * ‖entireTaylorCoeff g n‖ ^ 2 *
            (n.factorial : ℝ)) =
          (fun n : ℕ ↦ if N < n then ((n : ℝ) + θ) ^ β *
            ‖fockMatrixOpCoeff (measureHilbertKernel μ) f n‖ ^ 2 * (n.factorial : ℝ) else 0) := by
        ext n
        rw [hcoeff n]
        split_ifs <;> simp
      rw [hrewrite, show ε / 2 = δ * B by dsimp [δ]; field_simp [hB.ne'], mul_pow]
      exact tsum_tail_fockMatrixOpCoeff_le_of_tail_le_checkHilbertKernel hθ hα₁ hα₂ hβ₁ hβ₂
        htail_bd f
    rw [← Real.sqrt_sq (norm_nonneg g),
      ← Real.sqrt_sq (mul_nonneg (by positivity : (0 : ℝ) ≤ ε / 2) (norm_nonneg f))]
    exact Real.sqrt_le_sqrt hsq
  linarith

/-- Sufficiency in Theorem 1.7 (`\label{main-3}`): if `μ` is a vanishing `(1 + (β - α) / 2)`-
Carleson measure on `[0, 1)`, then $\mathbf{H}_\mu : \mathcal{F}^2_{\theta, \alpha} \to
\mathcal{F}^2_{\theta, \beta}$ is compact. -/
theorem isCompactMeasureHilbertOp_of_isVanishingCarleson {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α)
    (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    (hμ : IsVanishingUnitIntervalCarleson (1 + (β - α) / 2) μ) :
    IsCompactMeasureHilbertOp μ θ α β := by
  rw [isCompactMeasureHilbertOp_iff,
    isCompactWeightedFockMatrixOp_iff_of_operator
      (hasSum_measureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ hμ.isUnitIntervalCarleson)]
  exact isCompactOperator_of_tendsto (tendsto_truncatedMeasureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂ hμ)
    (Eventually.of_forall (isCompactOperator_truncatedMeasureHilbertCLM hθ hα₁ hα₂ hβ₁ hβ₂
      hμ.isUnitIntervalCarleson))

/-! ### 3. Necessity in Theorem 1.7 -/

private lemma rpow_add_theta_le {θ p : ℝ} (hθ : 0 < θ) (m : ℕ) :
    (((m + 1 : ℕ) : ℝ) + θ) ^ p ≤ max (1 : ℝ) ((1 + θ) ^ p) * ((m + 1 : ℕ) : ℝ) ^ p := by
  set x : ℝ := ((m + 1 : ℕ) : ℝ)
  have hx1 : (1 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast Nat.succ_pos m
  have hx0 : 0 < x := by linarith
  rcases le_or_gt 0 p with hp | hp
  · have hmul : (x + θ) ^ p ≤ ((1 + θ) * x) ^ p :=
      Real.rpow_le_rpow (by positivity) (by nlinarith) hp
    rw [Real.mul_rpow (by positivity) hx0.le] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx0.le p))
  · refine (Real.rpow_le_rpow_of_nonpos hx0 (by linarith) hp.le).trans ?_
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) ((1 + θ) ^ p)) (Real.rpow_nonneg hx0.le p)

private lemma min_one_add_theta_rpow_le_local {θ p : ℝ} (hθ : 0 < θ) (m : ℕ) :
    min (1 : ℝ) ((1 + θ) ^ p) * ((m + 1 : ℕ) : ℝ) ^ p ≤ (((m + 1 : ℕ) : ℝ) + θ) ^ p := by
  set x : ℝ := ((m + 1 : ℕ) : ℝ)
  have hx1 : (1 : ℝ) ≤ x := by dsimp [x]; exact_mod_cast Nat.succ_pos m
  have hx0 : 0 < x := by linarith
  rcases le_or_gt 0 p with hp | hp
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hx0.le p)).trans
      (by simpa only [one_mul] using Real.rpow_le_rpow hx0.le (by linarith) hp)
  · have hmul : ((1 + θ) * x) ^ p ≤ (x + θ) ^ p :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) hp.le
    rw [Real.mul_rpow (by positivity) hx0.le] at hmul
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hx0.le p)).trans hmul

private lemma compactTestVec_norm_term {θ α w : ℝ} (hw : w ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    ((k : ℝ) + θ) ^ α *
      ‖(((1 - w ^ 2) ^ ((1 + α) / 2) * w ^ k / Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)‖ ^ 2 *
      (k.factorial : ℝ) =
      (1 - w ^ 2) ^ (1 + α) * (((k : ℝ) + θ) ^ α * (w ^ 2) ^ k) := by
  have hw0 : 0 ≤ w := hw.1
  have h1w2 : 0 ≤ 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
  have hsq : ((1 - w ^ 2) ^ ((1 + α) / 2)) ^ 2 = (1 - w ^ 2) ^ (1 + α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1w2]; congr 1; ring
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow, mul_pow,
    Real.sq_sqrt hfac.le, hsq, ← pow_mul, mul_comm k 2, pow_mul]
  field_simp [hfac.ne']

private lemma summable_compactTestVec_coeff {θ : ℝ} (hθ : 0 < θ) (α : ℝ) {w : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w < 1) :
    Summable (fun k : ℕ ↦ ((k : ℝ) + θ) ^ α *
      ‖(((1 - w ^ 2) ^ ((1 + α) / 2) * w ^ k / Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)‖ ^ 2 *
      (k.factorial : ℝ)) := by
  have hw2_hi : w ^ 2 < 1 := by nlinarith
  have hbase : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ α * (w ^ 2) ^ m) := by
    simpa only [add_sub_cancel_left] using
      summable_nat_add_one_rpow_mul_pow (c := 1 + α) (sq_nonneg w) hw2_hi
  have hsum_pow : Summable (fun k : ℕ ↦ ((k : ℝ) + θ) ^ α * (w ^ 2) ^ k) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (hbase.mul_left (max (1 : ℝ) ((1 + θ) ^ α) * w ^ 2))
    have h1 := mul_le_mul_of_nonneg_right (rpow_add_theta_le (p := α) hθ m)
      (pow_nonneg (sq_nonneg w) (m + 1))
    exact h1.trans_eq (by rw [pow_succ']; ring)
  exact (hsum_pow.mul_left ((1 - w ^ 2) ^ (1 + α))).congr
    fun k ↦ (compactTestVec_norm_term ⟨hw0, hw1⟩ k).symm

/-- Test vectors $\widetilde{f}_w \in \mathcal{F}^2_{\theta, \alpha}$ from Section 5 (`main.tex`
L421--423), defined for $w \in [0, 1)$ by $\widetilde{a}_k = (1 - w^2)^{(1 + \alpha) / 2} w^k /
\sqrt{k!}$ and extended by `0` outside $[0, 1)$. -/
def compactTestVec {θ : ℝ} (hθ : 0 < θ) (α w : ℝ) : WeightedFockSpace θ α :=
  if hw : w ∈ Set.Ico (0 : ℝ) 1 then
    WeightedFockSpace.ofCoeff hθ
      (fun k : ℕ ↦
        (((1 - w ^ 2) ^ ((1 + α) / 2) * w ^ k / Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))
      (summable_compactTestVec_coeff hθ α hw.1 hw.2)
  else 0

@[simp] theorem entireTaylorCoeff_compactTestVec {θ : ℝ} (hθ : 0 < θ) (α : ℝ) {w : ℝ}
    (hw : w ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    entireTaylorCoeff (compactTestVec hθ α w) k =
      (((1 - w ^ 2) ^ ((1 + α) / 2) * w ^ k / Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := by
  rw [compactTestVec]; split_ifs
  rw [WeightedFockSpace.entireTaylorCoeff_ofCoeff]

/-- Uniform norm bound `‖\widetilde{f}_w‖ ≤ M` for `w ∈ [0, 1)` when `-1 < α` (`main.tex` L425).
-/
theorem exists_norm_compactTestVec_le {θ α : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α) :
    ∃ M > 0, ∀ w ∈ Set.Ico (0 : ℝ) 1, ‖compactTestVec hθ α w‖ ≤ M := by
  have hc : 0 < 1 + α := by linarith
  obtain ⟨C₀, hC₀, hbd⟩ := exists_tsum_nat_add_one_rpow_mul_pow_le hc
  let Kmax : ℝ := max (1 : ℝ) ((1 + θ) ^ α)
  let M : ℝ := Real.sqrt (θ ^ α + Kmax * C₀)
  have hM : 0 < M := Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (Real.rpow_pos_of_pos hθ α)
    (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hC₀.le))
  refine ⟨M, hM, fun w hw ↦ ?_⟩
  have hw2_lo : 0 ≤ w ^ 2 := sq_nonneg w
  have hw2_hi : w ^ 2 < 1 := by nlinarith [hw.1, hw.2]
  have h1w2_pos : 0 < 1 - w ^ 2 := by linarith
  have hsq : ‖compactTestVec hθ α w‖ ^ 2 ≤ M ^ 2 := by
    rw [compactTestVec]; split_ifs
    rw [WeightedFockSpace.norm_ofCoeff_sq]
    have hterm : (fun k : ℕ ↦ ((k : ℝ) + θ) ^ α *
        ‖(((1 - w ^ 2) ^ ((1 + α) / 2) * w ^ k /
          Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ)‖ ^ 2 * (k.factorial : ℝ)) =
        fun k : ℕ ↦ (1 - w ^ 2) ^ (1 + α) * (((k : ℝ) + θ) ^ α * (w ^ 2) ^ k) :=
      funext (compactTestVec_norm_term hw)
    rw [hterm, tsum_mul_left]
    have hsum_full : Summable (fun k : ℕ ↦ ((k : ℝ) + θ) ^ α * (w ^ 2) ^ k) := by
      have h0 := summable_compactTestVec_coeff hθ α hw.1 hw.2
      rw [hterm] at h0
      exact (summable_mul_left_iff (Real.rpow_pos_of_pos h1w2_pos (1 + α)).ne').mp h0
    rw [hsum_full.tsum_eq_zero_add, Nat.cast_zero, zero_add, pow_zero, mul_one, mul_add]
    have hfirst : (1 - w ^ 2) ^ (1 + α) * θ ^ α ≤ θ ^ α := by
      have hle1 : (1 - w ^ 2) ^ (1 + α) ≤ 1 := Real.rpow_le_one h1w2_pos.le (by linarith) hc.le
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hle1 (Real.rpow_nonneg hθ.le α)
    have hbase : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ α * (w ^ 2) ^ m) := by
      simpa only [add_sub_cancel_left] using
        summable_nat_add_one_rpow_mul_pow (c := 1 + α) hw2_lo hw2_hi
    have htail_le : ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) + θ) ^ α * (w ^ 2) ^ (m + 1) ≤
        Kmax * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) ^ α * (w ^ 2) ^ m := by
      rw [← tsum_mul_left]
      refine ((summable_nat_add_iff 1).mpr hsum_full).tsum_le_tsum (fun m ↦ ?_)
        (hbase.mul_left Kmax)
      have hpow : (w ^ 2) ^ (m + 1) ≤ (w ^ 2) ^ m := by
        rw [pow_succ']; exact mul_le_of_le_one_left (pow_nonneg hw2_lo m) hw2_hi.le
      exact (mul_le_mul (rpow_add_theta_le (p := α) hθ m) hpow (pow_nonneg hw2_lo (m + 1))
        (by positivity)).trans_eq (by dsimp [Kmax]; ring)
    have htail_bd : (1 - w ^ 2) ^ (1 + α) *
        ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) + θ) ^ α * (w ^ 2) ^ (m + 1) ≤ Kmax * C₀ := by
      have h1 := hbd (w ^ 2) ⟨hw2_lo, hw2_hi⟩
      rw [add_sub_cancel_left] at h1
      have hKmax : 0 ≤ Kmax := le_trans zero_le_one (le_max_left _ _)
      refine (mul_le_mul_of_nonneg_left (htail_le.trans (mul_le_mul_of_nonneg_left h1 hKmax))
        (Real.rpow_nonneg h1w2_pos.le _)).trans_eq ?_
      rw [show (1 - w ^ 2) ^ (1 + α) * (Kmax * (C₀ * (1 - w ^ 2) ^ (-(1 + α)))) =
          Kmax * C₀ * ((1 - w ^ 2) ^ (1 + α) * (1 - w ^ 2) ^ (-(1 + α))) by ring,
        ← Real.rpow_add h1w2_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    have hMsq : M ^ 2 = θ ^ α + Kmax * C₀ := Real.sq_sqrt (add_nonneg
      (Real.rpow_nonneg hθ.le α) (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hC₀.le))
    linarith [hMsq]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hM.le]
  exact Real.sqrt_le_sqrt hsq

private lemma inner_orthonormalMonomial_compactTestVec {θ : ℝ} (hθ : 0 < θ) (α : ℝ)
    {w : ℝ} (hw : w ∈ Set.Ico (0 : ℝ) 1) (k : ℕ) :
    ⟪WeightedFockSpace.orthonormalMonomial θ α k, compactTestVec hθ α w⟫_ℂ =
      ((((k : ℝ) + θ) ^ (α / 2) * (1 - w ^ 2) ^ ((1 + α) / 2) * w ^ k : ℝ) : ℂ) := by
  refine (WeightedFockSpace.hasSum_inner hθ _ _).unique ((hasSum_ite_eq k _).congr_fun fun n ↦ ?_)
  by_cases hnk : n = k
  · subst hnk
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      WeightedFockSpace.entireTaylorCoeff_orthonormalMonomial_of_pos hθ,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, entireTaylorCoeff_compactTestVec hθ α hw,
      Complex.conj_ofReal]
    have hkt : 0 < (n : ℝ) + θ := by positivity
    have hfac_pos : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr n.factorial_pos
    have hfac : 0 < Real.sqrt (n.factorial : ℝ) := Real.sqrt_pos.mpr hfac_pos
    have hsq_kt : (((n : ℝ) + θ) ^ (α / 2)) ^ 2 = ((n : ℝ) + θ) ^ α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hkt.le]; congr 1; ring
    have hsqrt_prod : Real.sqrt (((n : ℝ) + θ) ^ α * (n.factorial : ℝ)) =
        ((n : ℝ) + θ) ^ (α / 2) * Real.sqrt (n.factorial : ℝ) := by
      rw [Real.sqrt_mul (Real.rpow_nonneg hkt.le _), ← hsq_kt,
        Real.sqrt_sq (Real.rpow_nonneg hkt.le _)]
    rw [hsqrt_prod, ← Complex.ofReal_natCast n.factorial]
    simp only [← Complex.ofReal_mul]
    congr 1
    rw [← hsq_kt, sq]
    nth_rw 3 [(Real.mul_self_sqrt hfac_pos.le).symm]
    field_simp [(Real.rpow_pos_of_pos hkt _).ne', hfac.ne']
  · rw [ite_eq_right_iff.mpr fun h ↦ (hnk h).elim,
      WeightedFockSpace.entireTaylorCoeff_orthonormalMonomial_of_pos hθ,
      ite_eq_right_iff.mpr fun h ↦ (hnk h).elim, map_zero, mul_zero, zero_mul, zero_mul]

private lemma tendsto_inner_orthonormalMonomial_compactTestVec {θ α : ℝ} (hθ : 0 < θ)
    (hα₁ : -1 < α) (k : ℕ) :
    Tendsto
      (fun w : ℝ ↦ ⟪WeightedFockSpace.orthonormalMonomial θ α k, compactTestVec hθ α w⟫_ℂ)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have hev : ∀ᶠ w : ℝ in 𝓝[<] (1 : ℝ), w ∈ Set.Ico (0 : ℝ) 1 :=
    mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun _ hx ↦ ⟨hx.1.le, hx.2⟩
  refine Tendsto.congr'
    (hev.mono fun w hw ↦ (inner_orthonormalMonomial_compactTestVec hθ α hw k).symm) ?_
  have hw1 : Tendsto (fun w : ℝ ↦ w) (𝓝[<] (1 : ℝ)) (𝓝 1) := continuous_id.continuousWithinAt
  have hsub : Tendsto (fun w : ℝ ↦ 1 - w ^ 2) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [one_pow, sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hw1.pow 2)
  have hrpow : Tendsto (fun w : ℝ ↦ (1 - w ^ 2) ^ ((1 + α) / 2)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow (by linarith : (1 + α) / 2 ≠ 0)] using
      hsub.rpow_const (Or.inr (by linarith : 0 ≤ (1 + α) / 2))
  have hreal : Tendsto (fun w : ℝ ↦ ((k : ℝ) + θ) ^ (α / 2) *
      (1 - w ^ 2) ^ ((1 + α) / 2) * w ^ k) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      ((tendsto_const_nhds (x := ((k : ℝ) + θ) ^ (α / 2)).mul hrpow).mul (hw1.pow k))
  simpa only [Function.comp_def, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp hreal

/-- Weak convergence $\widetilde{f}_w \rightharpoonup 0$ in $\mathcal{F}^2_{\theta, \alpha}$ as
$w \to 1^-$ (`main.tex` L425). -/
theorem tendsto_inner_testVec {θ α : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α)
    (h : WeightedFockSpace θ α) :
    Tendsto (fun w : ℝ ↦ ⟪h, compactTestVec hθ α w⟫_ℂ) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  obtain ⟨M, hM, hbd⟩ := exists_norm_compactTestVec_le hθ hα₁
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hrepr := ((WeightedFockSpace.hilbertBasis θ α).hasSum_repr h).tendsto_sum_nat
  rw [Metric.tendsto_atTop] at hrepr
  obtain ⟨N, hN⟩ := hrepr (ε / (2 * M)) (by positivity)
  let c := (WeightedFockSpace.hilbertBasis θ α).repr h
  let h₀ : WeightedFockSpace θ α :=
    ∑ k ∈ Finset.range N, c k • WeightedFockSpace.orthonormalMonomial θ α k
  have hh₀_dist : ‖h - h₀‖ < ε / (2 * M) := by
    simpa only [h₀, c, WeightedFockSpace.coe_hilbertBasis, dist_eq_norm, norm_sub_rev] using
      hN N le_rfl
  have hh₀_lim : Tendsto (fun w : ℝ ↦ ⟪h₀, compactTestVec hθ α w⟫_ℂ) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    have hsum_eq : ∀ w : ℝ, ⟪h₀, compactTestVec hθ α w⟫_ℂ = ∑ k ∈ Finset.range N,
        starRingEnd ℂ (c k) * ⟪WeightedFockSpace.orthonormalMonomial θ α k,
          compactTestVec hθ α w⟫_ℂ := fun w ↦ by
      dsimp only [h₀]; rw [sum_inner]
      exact Finset.sum_congr rfl fun k _ ↦ inner_smul_left _ _ _
    simp_rw [hsum_eq]
    have hsum_tendsto : ∀ m : ℕ, Tendsto (fun w : ℝ ↦ ∑ k ∈ Finset.range m,
        starRingEnd ℂ (c k) * ⟪WeightedFockSpace.orthonormalMonomial θ α k,
          compactTestVec hθ α w⟫_ℂ) (𝓝[<] (1 : ℝ)) (𝓝 0) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        simpa only [mul_zero, add_zero] using
          ih.add ((tendsto_const_nhds (x := starRingEnd ℂ (c m))).mul
            (tendsto_inner_orthonormalMonomial_compactTestVec hθ hα₁ m))
    exact hsum_tendsto N
  have hev_ico : ∀ᶠ w : ℝ in 𝓝[<] (1 : ℝ), w ∈ Set.Ico (0 : ℝ) 1 :=
    mem_of_superset (Ioo_mem_nhdsLT zero_lt_one) fun _ hx ↦ ⟨hx.1.le, hx.2⟩
  have hev_h₀ : ∀ᶠ w : ℝ in 𝓝[<] (1 : ℝ), ‖⟪h₀, compactTestVec hθ α w⟫_ℂ‖ < ε / 2 := by
    simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp hh₀_lim) (ε / 2) (by positivity)
  filter_upwards [hev_ico, hev_h₀] with w hw_ico hw_h₀
  rw [dist_zero_right]
  have hcs : ‖⟪h - h₀, compactTestVec hθ α w⟫_ℂ‖ < ε / 2 := by
    calc ‖⟪h - h₀, compactTestVec hθ α w⟫_ℂ‖
        ≤ ‖h - h₀‖ * ‖compactTestVec hθ α w‖ := norm_inner_le_norm _ _
      _ ≤ ‖h - h₀‖ * M := mul_le_mul_of_nonneg_left (hbd w hw_ico) (norm_nonneg _)
      _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hh₀_dist hM
      _ = ε / 2 := by field_simp [hM.ne']
  rw [show ⟪h, compactTestVec hθ α w⟫_ℂ =
    ⟪h - h₀, compactTestVec hθ α w⟫_ℂ + ⟪h₀, compactTestVec hθ α w⟫_ℂ by
    rw [← inner_add_left, sub_add_cancel]]
  exact (norm_add_le _ _).trans_lt ((add_lt_add hcs hw_h₀).trans_eq (add_halves ε))

/-- If $T : \mathcal{F}^2_{\theta, \alpha} \to \mathcal{F}^2_{\theta, \beta}$ is compact, then
$\|T(\widetilde{f}_w)\|_{\theta, \beta} \to 0$ as $w \to 1^-$ (`main.tex` L426,
`\label{com-0}`). -/
theorem tendsto_norm_op_testVec_of_isCompactOperator {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α)
    {T : WeightedFockSpace θ α →L[ℂ] WeightedFockSpace θ β} (hT : IsCompactOperator T) :
    Tendsto (fun w : ℝ ↦ ‖T (compactTestVec hθ α w)‖) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hfreq⟩ := hnot
  simp only [dist_zero_right, norm_norm] at hfreq
  have hex : ∀ m : ℕ, ∃ w : ℝ,
      max (1 / 2 : ℝ) (1 - ((m + 1 : ℕ) : ℝ)⁻¹) < w ∧ w < 1 ∧
        δ ≤ ‖T (compactTestVec hθ α w)‖ := fun m ↦ by
    let a : ℝ := max (1 / 2 : ℝ) (1 - ((m + 1 : ℕ) : ℝ)⁻¹)
    have ha : a < 1 := max_lt (by norm_num) (by
      have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      linarith [inv_pos.mpr hm])
    exact (hfreq.and_eventually (Ioo_mem_nhdsLT ha)).exists.elim fun w ⟨hwδ, hwa, hw1⟩ ↦
      ⟨w, hwa, hw1, hwδ⟩
  choose w hw_lo hw_hi hw_norm using hex
  have hw_ico : ∀ m : ℕ, w m ∈ Set.Ico (0 : ℝ) 1 := fun m ↦
    ⟨by linarith [le_max_left (1 / 2 : ℝ) (1 - ((m + 1 : ℕ) : ℝ)⁻¹), hw_lo m], hw_hi m⟩
  have hw_tendsto : Tendsto w atTop (𝓝[<] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within w ?_
      (Eventually.of_forall hw_hi)
    have h1 : Tendsto (fun m : ℕ ↦ 1 - ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
      have hinv : Tendsto (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa only [sub_zero] using tendsto_const_nhds.sub hinv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
      (fun m ↦ (le_max_right _ _).trans (hw_lo m).le) (fun m ↦ (hw_hi m).le)
  obtain ⟨M, _, hM_bd⟩ := exists_norm_compactTestVec_le hθ hα₁
  let K : Set (WeightedFockSpace θ β) := closure (T '' Metric.closedBall 0 M)
  have hmemK : ∀ m : ℕ, T (compactTestVec hθ α (w m)) ∈ K := fun m ↦
    subset_closure ⟨compactTestVec hθ α (w m),
      mem_closedBall_zero_iff.mpr (hM_bd (w m) (hw_ico m)), rfl⟩
  obtain ⟨g, _, φ, hφ_mono, hφ_lim⟩ :=
    (hT.isCompact_closure_image_closedBall M).tendsto_subseq hmemK
  have hg_norm : δ ≤ ‖g‖ :=
    ge_of_tendsto hφ_lim.norm (Eventually.of_forall fun j ↦ hw_norm (φ j))
  let h_g : WeightedFockSpace θ α :=
    (InnerProductSpace.toDual ℂ (WeightedFockSpace θ α)).symm ((innerSL ℂ g).comp T)
  have hlim_gg : Tendsto (fun j : ℕ ↦ ⟪g, T (compactTestVec hθ α (w (φ j)))⟫_ℂ)
      atTop (𝓝 ⟪g, g⟫_ℂ) := ((innerSL ℂ g).continuous.tendsto g).comp hφ_lim
  have hlim_zero : Tendsto (fun j : ℕ ↦ ⟪g, T (compactTestVec hθ α (w (φ j)))⟫_ℂ)
      atTop (𝓝 0) := by
    have hinner_eq : ∀ v : WeightedFockSpace θ α, ⟪g, T v⟫_ℂ = ⟪h_g, v⟫_ℂ := fun v ↦ by
      rw [InnerProductSpace.toDual_symm_apply]; rfl
    simp_rw [hinner_eq]
    exact (tendsto_inner_testVec hθ hα₁ h_g).comp (hw_tendsto.comp hφ_mono.tendsto_atTop)
  have hg0 : g = 0 := inner_self_eq_zero.mp (tendsto_nhds_unique hlim_gg hlim_zero)
  rw [hg0, norm_zero] at hg_norm
  linarith

private lemma real_fockMatrix_row_eq_local {K : ℕ → ℕ → ℝ} {θ α β : ℝ}
    (f : WeightedFockSpace θ α) {c : ℕ → ℝ} (hf : ∀ k, entireTaylorCoeff f k = (c k : ℂ))
    {T : WeightedFockSpace θ α →L[ℂ] WeightedFockSpace θ β}
    (hT : ∀ g : WeightedFockSpace θ α, ∀ n : ℕ,
      HasSum (fun k : ℕ ↦ (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) * (K n k : ℂ) *
        entireTaylorCoeff g k * ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ))
        (entireTaylorCoeff (T g) n)) (n : ℕ) :
    Summable (fun k : ℕ ↦ K n k * c k * Real.sqrt (k.factorial : ℝ)) ∧
      ((n : ℝ) + θ) ^ β * ‖entireTaylorCoeff (T f) n‖ ^ 2 * (n.factorial : ℝ) =
        ((n : ℝ) + θ) ^ β * (∑' k : ℕ, K n k * c k * Real.sqrt (k.factorial : ℝ)) ^ 2 := by
  let r : ℝ := (Real.sqrt (n.factorial : ℝ))⁻¹
  let b : ℕ → ℝ := fun k ↦ K n k * c k * Real.sqrt (k.factorial : ℝ)
  have hcast : ∀ k : ℕ, ((r * b k : ℝ) : ℂ) = (((Real.sqrt (n.factorial : ℝ))⁻¹ : ℝ) : ℂ) *
      (K n k : ℂ) * entireTaylorCoeff f k * ((Real.sqrt (k.factorial : ℝ) : ℝ) : ℂ) := fun k ↦ by
    dsimp only [r, b]; rw [hf k]; simp only [Complex.ofReal_mul]; ring
  have hreal_hs : HasSum (fun k ↦ r * b k) (entireTaylorCoeff (T f) n).re :=
    (Complex.reCLM.hasSum (hT f n)).congr_fun fun k ↦ by
      rw [← hcast k, Complex.reCLM_apply, Complex.ofReal_re]
  have hb_eq : entireTaylorCoeff (T f) n = ((∑' k : ℕ, r * b k : ℝ) : ℂ) :=
    ((hT f n).congr_fun hcast).unique (by
      simpa only [Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.hasSum hreal_hs.summable.hasSum)
  have hfn : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr n.factorial_pos
  have hK_sum : Summable b :=
    (summable_mul_left_iff (inv_ne_zero (Real.sqrt_pos.mpr hfn).ne')).mp hreal_hs.summable
  have hfac_n : r ^ 2 * (n.factorial : ℝ) = 1 := by
    dsimp only [r]; rw [inv_pow, Real.sq_sqrt hfn.le, inv_mul_cancel₀ hfn.ne']
  refine ⟨hK_sum, ?_⟩
  rw [hb_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs, tsum_mul_left, mul_pow]
  linear_combination ((n : ℝ) + θ) ^ β * (∑' k : ℕ, b k) ^ 2 * hfac_n

private lemma unitHalfOpenTail_mul_pow_le_carlesonMoment_local
    (μ : Measure (Set.Ico (0 : ℝ) 1)) [IsFiniteMeasure μ] {w : ℝ} (hw : 0 ≤ w) (m : ℕ) :
    μ.real (unitHalfOpenTail w) * w ^ m ≤ carlesonMoment μ m := by
  let g : Set.Ico (0 : ℝ) 1 → ℝ := (unitHalfOpenTail w).indicator (fun _ ↦ w ^ m)
  have hg_int : Integrable g μ :=
    (integrableOn_const (by simp : μ (unitHalfOpenTail w) ≠ ⊤)).integrable_indicator
      (measurableSet_unitHalfOpenTail w)
  have hx_int : Integrable (fun x : Set.Ico (0 : ℝ) 1 ↦ (x : ℝ) ^ m) μ :=
    Integrable.of_bound (continuous_subtype_val.pow m).aestronglyMeasurable 1 <|
      Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg x.2.1 m)]; exact pow_le_one₀ x.2.1 x.2.2.le
  have hle : ∀ x : Set.Ico (0 : ℝ) 1, g x ≤ (x : ℝ) ^ m := fun x ↦ by
    by_cases hx : x ∈ unitHalfOpenTail w
    · simpa [g, hx] using pow_le_pow_left₀ hw (mem_unitHalfOpenTail_iff.mp hx) m
    · simpa [g, hx] using pow_nonneg x.2.1 m
  have hconst : ∫ x : Set.Ico (0 : ℝ) 1, g x ∂μ = μ.real (unitHalfOpenTail w) * w ^ m := by
    rw [integral_indicator_const _ (measurableSet_unitHalfOpenTail w), smul_eq_mul]
  rw [← hconst, carlesonMoment_def]
  exact integral_mono hg_int hx_int hle

/-- Necessity in Theorem 1.7 (`\label{main-3}`): if `μ` is a finite Borel measure on `[0, 1)` and
$\mathbf{H}_\mu : \mathcal{F}^2_{\theta, \alpha} \to \mathcal{F}^2_{\theta, \beta}$ is compact
(for `θ > 0`, `-1 < α < 1`, `-1 < β`), then `μ` is a vanishing `(1 + (β - α) / 2)`-Carleson
measure on `[0, 1)`. -/
theorem isVanishingUnitIntervalCarleson_of_isCompactMeasureHilbertOp {θ α β : ℝ} (hθ : 0 < θ)
    (hα₁ : -1 < α) (hα₂ : α < 1) (hβ₁ : -1 < β) {μ : Measure (Set.Ico (0 : ℝ) 1)}
    [IsFiniteMeasure μ] (hcomp : IsCompactMeasureHilbertOp μ θ α β) :
    IsVanishingUnitIntervalCarleson (1 + (β - α) / 2) μ := by
  have hcarl : IsUnitIntervalCarleson (1 + (β - α) / 2) μ :=
    isUnitIntervalCarleson_of_isBoundedMeasureHilbertOp hθ hα₂ hβ₁
      ((isBoundedMeasureHilbertOp_iff μ θ α β).mpr
        (IsCompactWeightedFockMatrixOp.isBoundedWeightedFockMatrixOp
          ((isCompactMeasureHilbertOp_iff μ θ α β).mp hcomp)))
  rw [isCompactMeasureHilbertOp_iff, isCompactWeightedFockMatrixOp_iff] at hcomp
  obtain ⟨T, hT_comp, hT⟩ := hcomp
  let s : ℝ := 1 + (β - α) / 2
  have hs : 0 < s := by dsimp [s]; linarith
  have hc₁ : 0 < 1 + β := by linarith
  obtain ⟨A₁, hA₁_pos, hA₁⟩ :=
    exists_le_tsum_nat_rpow_mul_pow hc₁ (by norm_num : (0 : ℝ) < 1 / 4)
  let Cβ : ℝ := min (1 : ℝ) ((1 + θ) ^ β)
  have hCβ : 0 < Cβ := by dsimp [Cβ]; positivity
  let c₁ : ℝ := Cβ * (1 / 4 : ℝ) ^ 2 * A₁
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  have htail_bd : ∀ w ∈ Set.Ico (1 / 2 : ℝ) 1,
      μ.real (unitHalfOpenTail w) / (1 - w) ^ s ≤
        (2 ^ s / Real.sqrt c₁) * ‖T (compactTestVec hθ α w)‖ := fun w hw ↦ by
    have hw_ico : w ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hw.1], hw.2⟩
    have hw0 : 0 ≤ w := hw_ico.1
    have hw2_lo : (1 / 4 : ℝ) ≤ w ^ 2 := by nlinarith [hw.1]
    have hw2_hi : w ^ 2 < 1 := by nlinarith [hw.1, hw.2]
    have h1w_pos : 0 < 1 - w := sub_pos.mpr hw.2
    have h1w2_pos : 0 < 1 - w ^ 2 := by linarith
    let cw : ℕ → ℝ := fun k ↦
      (1 - w ^ 2) ^ ((1 + α) / 2) * w ^ k / Real.sqrt (k.factorial : ℝ)
    let Sw : ℕ → ℝ := fun n ↦ ∑' k : ℕ, w ^ k * carlesonMoment μ (k + n)
    have hfw_coeff : ∀ k : ℕ, entireTaylorCoeff (compactTestVec hθ α w) k = (cw k : ℂ) :=
      entireTaylorCoeff_compactTestVec hθ α hw_ico
    have hSw_info : ∀ n : ℕ,
        Summable (fun k : ℕ ↦ w ^ k * carlesonMoment μ (k + n)) ∧
        ((n : ℝ) + θ) ^ β * ‖entireTaylorCoeff (T (compactTestVec hθ α w)) n‖ ^ 2 *
          (n.factorial : ℝ) = (1 - w ^ 2) ^ (1 + α) * ((n : ℝ) + θ) ^ β * (Sw n) ^ 2 := by
      intro n
      obtain ⟨hK_sum, hnorm_eq⟩ := real_fockMatrix_row_eq_local (compactTestVec hθ α w)
        hfw_coeff hT n
      have hterm_eq : ∀ k : ℕ,
          measureHilbertKernel μ n k * cw k * Real.sqrt (k.factorial : ℝ) =
            (1 - w ^ 2) ^ ((1 + α) / 2) * (w ^ k * carlesonMoment μ (k + n)) := fun k ↦ by
        have hfac : 0 < Real.sqrt (k.factorial : ℝ) :=
          Real.sqrt_pos.mpr (Nat.cast_pos.mpr k.factorial_pos)
        dsimp only [cw]; rw [measureHilbertKernel_apply]; field_simp [hfac.ne']
      have hSw_sum : Summable (fun k : ℕ ↦ w ^ k * carlesonMoment μ (k + n)) :=
        (summable_mul_left_iff (Real.rpow_pos_of_pos h1w2_pos _).ne').mp (hK_sum.congr hterm_eq)
      have htsum_eq : ∑' k : ℕ, measureHilbertKernel μ n k * cw k * Real.sqrt (k.factorial : ℝ) =
          (1 - w ^ 2) ^ ((1 + α) / 2) * Sw n := by rw [tsum_congr hterm_eq, tsum_mul_left]
      have hsq_pref : ((1 - w ^ 2) ^ ((1 + α) / 2)) ^ 2 = (1 - w ^ 2) ^ (1 + α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h1w2_pos.le]; congr 1; ring
      refine ⟨hSw_sum, ?_⟩
      rw [hnorm_eq, htsum_eq, mul_pow, hsq_pref]; ring
    have hT_bd : (∑' n : ℕ, (1 - w ^ 2) ^ (1 + α) * ((n : ℝ) + θ) ^ β * (Sw n) ^ 2) ≤
        ‖T (compactTestVec hθ α w)‖ ^ 2 := by
      rw [(T (compactTestVec hθ α w)).norm_sq_eq_tsum hθ]
      exact le_of_eq (tsum_congr fun n ↦ (hSw_info n).2.symm)
    have hT_sum : Summable (fun n : ℕ ↦
        (1 - w ^ 2) ^ (1 + α) * ((n : ℝ) + θ) ^ β * (Sw n) ^ 2) :=
      ((T (compactTestVec hθ α w)).summable_norm_sq hθ).congr fun n ↦ (hSw_info n).2
    let Kw : ℝ := ∑' k : ℕ, (w ^ 2) ^ (k + 1)
    let Nw : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ β * (w ^ 2) ^ (n + 1)
    have hKw_sum : Summable (fun k : ℕ ↦ (w ^ 2) ^ (k + 1)) :=
      ((summable_geometric_of_lt_one (sq_nonneg w) hw2_hi).mul_left (w ^ 2)).congr fun k ↦
        (pow_succ' (w ^ 2) k).symm
    have hNw_sum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ β * (w ^ 2) ^ (n + 1)) := by
      simpa only [add_sub_cancel_left] using
        summable_nat_add_one_rpow_mul_pow_succ (c := 1 + β) (sq_nonneg w) hw2_hi
    have hKw_nn : 0 ≤ Kw := tsum_nonneg fun _ ↦ by positivity
    have hNw_nn : 0 ≤ Nw := tsum_nonneg fun _ ↦ by positivity
    have hSw_lower : ∀ n : ℕ,
        μ.real (unitHalfOpenTail w) * w ^ (n + 1) * Kw ≤ Sw (n + 1) := fun n ↦ by
      have hdrop : ∑' k : ℕ, w ^ (k + 1) * carlesonMoment μ ((k + 1) + (n + 1)) ≤
          Sw (n + 1) := by
        dsimp only [Sw]; rw [(hSw_info (n + 1)).1.tsum_eq_zero_add]
        exact le_add_of_nonneg_left (mul_nonneg (pow_nonneg hw0 0) (carlesonMoment_nonneg _ _))
      have htsum : μ.real (unitHalfOpenTail w) * w ^ (n + 1) * Kw ≤
          ∑' k : ℕ, w ^ (k + 1) * carlesonMoment μ ((k + 1) + (n + 1)) := by
        dsimp only [Kw]; rw [← tsum_mul_left]
        refine (hKw_sum.mul_left _).tsum_le_tsum (fun k ↦ ?_)
          ((summable_nat_add_iff 1).mpr (hSw_info (n + 1)).1)
        have hmom := unitHalfOpenTail_mul_pow_le_carlesonMoment_local μ hw0 ((k + 1) + (n + 1))
        rw [show (w ^ 2) ^ (k + 1) = w ^ (k + 1) * w ^ (k + 1) by
          rw [← pow_mul, two_mul, pow_add]]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hmom (pow_nonneg hw0 (k + 1)))
        rw [pow_add]; ring
      exact htsum.trans hdrop
    have hmain_bd :
        (1 - w ^ 2) ^ (1 + α) * Cβ * (μ.real (unitHalfOpenTail w)) ^ 2 * Kw ^ 2 * Nw ≤
          ‖T (compactTestVec hθ α w)‖ ^ 2 := by
      have hdrop_n : ∑' n : ℕ,
          (1 - w ^ 2) ^ (1 + α) * (((n + 1 : ℕ) : ℝ) + θ) ^ β * (Sw (n + 1)) ^ 2 ≤
          ∑' n : ℕ, (1 - w ^ 2) ^ (1 + α) * ((n : ℝ) + θ) ^ β * (Sw n) ^ 2 := by
        rw [hT_sum.tsum_eq_zero_add]
        have h0 : 0 ≤ (1 - w ^ 2) ^ (1 + α) * ((0 : ℝ) + θ) ^ β * (Sw 0) ^ 2 := by positivity
        simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] using le_add_of_nonneg_left h0
      have htsum_n :
          (1 - w ^ 2) ^ (1 + α) * Cβ * (μ.real (unitHalfOpenTail w)) ^ 2 * Kw ^ 2 * Nw ≤
            ∑' n : ℕ,
              (1 - w ^ 2) ^ (1 + α) * (((n + 1 : ℕ) : ℝ) + θ) ^ β * (Sw (n + 1)) ^ 2 := by
        dsimp only [Nw]; rw [← tsum_mul_left]
        refine (hNw_sum.mul_left _).tsum_le_tsum (fun n ↦ ?_)
          ((summable_nat_add_iff 1).mpr hT_sum)
        have hsq : (μ.real (unitHalfOpenTail w) * Kw) ^ 2 * (w ^ 2) ^ (n + 1) ≤
            (Sw (n + 1)) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) (hSw_lower n) 2
          rwa [mul_pow, mul_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul,
            show μ.real (unitHalfOpenTail w) ^ 2 * (w ^ 2) ^ (n + 1) * Kw ^ 2 =
              (μ.real (unitHalfOpenTail w) * Kw) ^ 2 * (w ^ 2) ^ (n + 1) by ring] at h1
        have hCβ_le := min_one_add_theta_rpow_le_local (p := β) hθ n
        rw [show ((1 - w ^ 2) ^ (1 + α) * Cβ * (μ.real (unitHalfOpenTail w)) ^ 2 * Kw ^ 2) *
            (((n + 1 : ℕ) : ℝ) ^ β * (w ^ 2) ^ (n + 1)) =
            (1 - w ^ 2) ^ (1 + α) * (Cβ * ((n + 1 : ℕ) : ℝ) ^ β) *
              ((μ.real (unitHalfOpenTail w) * Kw) ^ 2 * (w ^ 2) ^ (n + 1)) by ring]
        gcongr
      exact htsum_n.trans (hdrop_n.trans hT_bd)
    have hKw_lo : (1 / 4 : ℝ) * (1 - w ^ 2)⁻¹ ≤ Kw := by
      have hkw_eq : Kw = w ^ 2 * (1 - w ^ 2)⁻¹ := by
        rw [show Kw = ∑' k : ℕ, w ^ 2 * (w ^ 2) ^ k from tsum_congr fun k ↦ pow_succ' (w ^ 2) k,
          tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg w) hw2_hi]
      rw [hkw_eq]; exact mul_le_mul_of_nonneg_right hw2_lo (inv_nonneg.mpr h1w2_pos.le)
    have hNw_lo : A₁ * (1 - w ^ 2) ^ (-(1 + β)) ≤ Nw := by
      simpa only [add_sub_cancel_left] using hA₁ (w ^ 2) ⟨hw2_lo, hw2_hi⟩
    have hpow_comb : (1 - w ^ 2) ^ (1 + α) * ((1 - w ^ 2)⁻¹) ^ 2 *
        (1 - w ^ 2) ^ (-(1 + β)) = ((1 - w ^ 2) ^ s)⁻¹ ^ 2 := by
      rw [← Real.rpow_neg_one (1 - w ^ 2), ← Real.rpow_neg h1w2_pos.le,
        ← Real.rpow_natCast ((1 - w ^ 2) ^ (-1 : ℝ)), ← Real.rpow_mul h1w2_pos.le,
        ← Real.rpow_natCast ((1 - w ^ 2) ^ (-s)), ← Real.rpow_mul h1w2_pos.le,
        ← Real.rpow_add h1w2_pos, ← Real.rpow_add h1w2_pos]
      congr 1; dsimp [s]; ring
    have hsq_asymp : c₁ * (μ.real (unitHalfOpenTail w) / (1 - w ^ 2) ^ s) ^ 2 ≤
        ‖T (compactTestVec hθ α w)‖ ^ 2 := by
      have hKw_sq : (1 / 4 : ℝ) ^ 2 * ((1 - w ^ 2)⁻¹) ^ 2 ≤ Kw ^ 2 := by
        simpa only [mul_pow] using pow_le_pow_left₀ (by positivity) hKw_lo 2
      have h1 : c₁ * (μ.real (unitHalfOpenTail w) / (1 - w ^ 2) ^ s) ^ 2 =
          (1 - w ^ 2) ^ (1 + α) * Cβ * (μ.real (unitHalfOpenTail w)) ^ 2 *
            ((1 / 4 : ℝ) ^ 2 * ((1 - w ^ 2)⁻¹) ^ 2) * (A₁ * (1 - w ^ 2) ^ (-(1 + β))) := by
        rw [div_pow, div_eq_mul_inv, ← inv_pow, ← hpow_comb]; dsimp only [c₁]; ring
      rw [h1]
      exact (by gcongr : _ ≤ (1 - w ^ 2) ^ (1 + α) * Cβ * (μ.real (unitHalfOpenTail w)) ^ 2 *
        Kw ^ 2 * Nw).trans hmain_bd
    have hbound_w2 : μ.real (unitHalfOpenTail w) / (1 - w ^ 2) ^ s ≤
        (Real.sqrt c₁)⁻¹ * ‖T (compactTestVec hθ α w)‖ := by
      have hdiv_sq : (μ.real (unitHalfOpenTail w) / (1 - w ^ 2) ^ s) ^ 2 ≤
          ((Real.sqrt c₁)⁻¹ * ‖T (compactTestVec hθ α w)‖) ^ 2 := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hc₁_pos.le, inv_mul_eq_div, le_div_iff₀ hc₁_pos,
          mul_comm]
        exact hsq_asymp
      rw [← Real.sqrt_sq (div_nonneg measureReal_nonneg (by positivity)),
        ← Real.sqrt_sq (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _))]
      exact Real.sqrt_le_sqrt hdiv_sq
    have hrpow_le : (1 - w ^ 2) ^ s / 2 ^ s ≤ (1 - w) ^ s := by
      rw [div_le_iff₀ (by positivity), ← Real.mul_rpow h1w_pos.le zero_le_two]
      exact Real.rpow_le_rpow (by nlinarith [hw0, hw.2]) (by nlinarith [hw.2]) hs.le
    calc μ.real (unitHalfOpenTail w) / (1 - w) ^ s
        ≤ μ.real (unitHalfOpenTail w) / ((1 - w ^ 2) ^ s / 2 ^ s) :=
          div_le_div_of_nonneg_left measureReal_nonneg (by positivity) hrpow_le
      _ = 2 ^ s * (μ.real (unitHalfOpenTail w) / (1 - w ^ 2) ^ s) := by
          rw [div_div_eq_mul_div, mul_comm (μ.real _), mul_div_assoc]
      _ ≤ 2 ^ s * ((Real.sqrt c₁)⁻¹ * ‖T (compactTestVec hθ α w)‖) := by gcongr
      _ = (2 ^ s / Real.sqrt c₁) * ‖T (compactTestVec hθ α w)‖ := by rw [div_eq_mul_inv]; ring
  have hev_upper : ∀ᶠ w : ℝ in 𝓝[<] (1 : ℝ),
      μ.real (unitHalfOpenTail w) / (1 - w) ^ s ≤
        (2 ^ s / Real.sqrt c₁) * ‖T (compactTestVec hθ α w)‖ :=
    mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1))
      fun w hw ↦ htail_bd w ⟨hw.1.le, hw.2⟩
  have hev_nonneg : ∀ᶠ w : ℝ in 𝓝[<] (1 : ℝ),
      0 ≤ μ.real (unitHalfOpenTail w) / (1 - w) ^ s :=
    eventually_nhdsWithin_of_forall fun w hw ↦
      div_nonneg measureReal_nonneg (Real.rpow_nonneg (sub_pos.mpr hw).le s)
  have hlim_rhs : Tendsto
      (fun w : ℝ ↦ (2 ^ s / Real.sqrt c₁) * ‖T (compactTestVec hθ α w)‖)
      (𝓝[<] (1 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_norm_op_testVec_of_isCompactOperator hθ hα₁ hT_comp).const_mul
        (2 ^ s / Real.sqrt c₁)
  exact (isVanishingUnitIntervalCarleson_iff _ _).mpr
    ⟨hcarl, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_rhs
      hev_nonneg hev_upper⟩

/-! ### 4. Theorem 1.7 (`\label{main-3}`) -/

/-- **Theorem 1.7** (`\label{main-3}`): for `-1 < α, β < 1`, `θ > 0`, and a finite positive Borel
measure `μ` on `[0, 1)`, $\mathbf{H}_\mu : \mathcal{F}^2_{\theta, \alpha} \to
\mathcal{F}^2_{\theta, \beta}$ is compact if and only if `μ` is a vanishing
`(1 + (β - α) / 2)`-Carleson measure on `[0, 1)`. -/
theorem isCompactMeasureHilbertOp_iff_isVanishingCarleson {θ α β : ℝ} (hθ : 0 < θ) (hα₁ : -1 < α)
    (hα₂ : α < 1) (hβ₁ : -1 < β) (hβ₂ : β < 1) (μ : Measure (Set.Ico (0 : ℝ) 1))
    [IsFiniteMeasure μ] :
    IsCompactMeasureHilbertOp μ θ α β ↔
      IsVanishingUnitIntervalCarleson (1 + (β - α) / 2) μ :=
  ⟨isVanishingUnitIntervalCarleson_of_isCompactMeasureHilbertOp hθ hα₁ hα₂ hβ₁,
    isCompactMeasureHilbertOp_of_isVanishingCarleson hθ hα₁ hα₂ hβ₁ hβ₂⟩

end Papers.arxiv_2205_05210
