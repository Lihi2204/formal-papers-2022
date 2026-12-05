module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Ferrera, "An elementary example of
   Sard's Theorem sharpness", arXiv:2202.08000, https://arxiv.org/abs/2202.08000. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2202_08000.HolderBridge
public import TauCeti.Analysis.Calculus.Sard.OutermostStratum
public import TauCeti.Analysis.Holder.One

import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Sharpness of Sard's Theorem in `C^{1, 1/2}` and `C^{1, α}`

This module formalizes the main **Example** and **Remark** of Juan Ferrera, *"An elementary
example of Sard's Theorem sharpness"* (`arXiv:2202.08000`), together with the direct contrast
against Sard's theorem (`TauCeti.addHaar_image_criticalPoints_eq_zero` and
`ContDiff.addHaar_image_criticalPoints_eq_zero`):

* For every `0 < α < log (3 / 2) / log 2` (and in particular `α = 1 / 2`, proved in
  `half_lt_log_three_halves_div_log_two`), define `F_α(x, y) = f_α(x) + f_α(y)` both on
  `ℝ × ℝ` (`sardExample α`) and on `EuclideanSpace ℝ (Fin 2)` (`sardExampleEuclid α`), restricted
  to the square `[0, M_α]^2` (`sardSquare α` / `sardSquareEuclid α`).
* `sardExample_mem_Icc`, `sardExampleHalf_mem_Icc`: `F_α` maps `ℝ × ℝ` (and `[0, M_α]^2`) into
  `[0, 2]`.
* `hasFDerivAt_sardExample`, `contDiff_one_sardExample`, `contDiffOn_one_sardExample`: `F_α` is
  `C^1` on `ℝ^2` and on `[0, M_α]^2`.
* `holderWith_fderiv_sardExample`, `sardExampleC1Holder`, `sardExampleHalfC1Holder`: `DF_α` is
  globally `α`-Hölder continuous (and `1 / 2`-Hölder at `α = 1 / 2`), instantiating
  `TauCeti.C1HolderSpace`.
* `fderiv_sardExample_eq_zero_iff` and `not_surjective_fderiv_sardExample_iff`: for
  `p ∈ [0, M_α]^2`, `p` is a critical point of `F_α` (`DF_α(p) = 0`, equivalently `DF_α(p)` is not
  surjective) if and only if `p ∈ A_α ×ˢ A_α`.
* `criticalValues_sardExample_on_square` and `criticalValues_sardExample`: critical values
  of `F_α` on `[0, M_α]^2` (and on `ℝ^2`) equal `F_α(A_α ×ˢ A_α) = C + C = [0, 2]`.
* `volume_criticalValues_sardExample_pos` and `not_contDiff_two_sardExample`: the critical values
  have Lebesgue measure `2 > 0`, and by `ContDiff.addHaar_image_criticalPoints_eq_zero`, `F_α`
  cannot be `C^2`, demonstrating that the `C^2` regularity hypothesis of Sard's theorem for maps
  `ℝ^2 → ℝ` cannot be weakened to `C^{1, 1/2}` or `C^{1, α}` (`α < log (3 / 2) / log 2`).

## Formalization Notes

None.
-/

open MeasureTheory Set Filter Function Metric Module
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2202_08000

/-! ### Exponent bound for the `α = 1 / 2` example -/

/-- The exponent `1 / 2` satisfies `1 / 2 < log (3 / 2) / log 2` (equivalently `2 < 3 ^ (2 / 3)`),
so all general `α`-constructions apply at `α = 1 / 2` (`Example` and `Remark`). -/
public theorem half_lt_log_three_halves_div_log_two :
    (1 / 2 : ℝ) < Real.log (3 / 2) / Real.log 2 := by
  rw [lt_div_iff₀ (Real.log_pos one_lt_two)]
  have hlog : (1 / 2 : ℝ) * Real.log 2 < Real.log (3 / 2) := by
    have h2 : Real.log 2 < 2 * Real.log (3 / 2) := by
      calc
        Real.log 2 < Real.log ((3 / 2 : ℝ) ^ (2 : ℕ)) :=
          Real.log_lt_log (by norm_num) (by norm_num)
        _ = 2 * Real.log (3 / 2) := by
          rw [Real.log_pow]
          norm_num
    linarith
  exact hlog

/-! ### Generic two-coordinate calculus and Hölder helpers -/

private lemma dist_Icc_le {a b x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    dist x y ≤ b - a := by
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩

private lemma opNorm_smul_add_smul_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π₀ π₁ : E →L[ℝ] ℝ) (hπ₀ : ∀ v : E, ‖π₀ v‖ ≤ ‖v‖) (hπ₁ : ∀ v : E, ‖π₁ v‖ ≤ ‖v‖)
    (a b : ℝ) :
    ‖a • π₀ + b • π₁‖ ≤ |a| + |b| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, Real.norm_eq_abs]
  have h0 : |π₀ v| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using hπ₀ v
  have h1 : |π₁ v| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using hπ₁ v
  calc
    |a * π₀ v + b * π₁ v| ≤ |a * π₀ v| + |b * π₁ v| := abs_add_le _ _
    _ = |a| * |π₀ v| + |b| * |π₁ v| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * ‖v‖ + |b| * ‖v‖ :=
      add_le_add (mul_le_mul_of_nonneg_left h0 (abs_nonneg a))
        (mul_le_mul_of_nonneg_left h1 (abs_nonneg b))
    _ = (|a| + |b|) * ‖v‖ := by ring

private lemma smul_add_smul_eq_zero_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π₀ π₁ : E →L[ℝ] ℝ) (e₀ e₁ : E)
    (h00 : π₀ e₀ = 1) (h10 : π₁ e₀ = 0) (h01 : π₀ e₁ = 0) (h11 : π₁ e₁ = 1)
    (a b : ℝ) :
    a • π₀ + b • π₁ = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have ha : (a • π₀ + b • π₁) e₀ = 0 := by simp [h]
    have hb : (a • π₀ + b • π₁) e₁ = 0 := by simp [h]
    simp only [add_apply, smul_apply, smul_eq_mul, h00, h10, h01, h11,
      mul_one, mul_zero, add_zero, zero_add] at ha hb
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    simp

private lemma not_surjective_clm_real_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) :
    ¬ Function.Surjective L ↔ L = 0 := by
  by_cases hL : L = 0
  · subst hL
    simp only [iff_true]
    intro hsurj
    obtain ⟨v, hv⟩ := hsurj 1
    simp at hv
  · simp only [hL, iff_false, not_not]
    intro y
    obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
      by_contra! hall
      exact hL (ContinuousLinearMap.ext hall)
    exact ⟨(y / L v) • v, by simp [hv]⟩

private lemma holderWith_smul_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π₀ π₁ : E →L[ℝ] ℝ)
    (hπ₀_norm : ∀ v : E, ‖π₀ v‖ ≤ ‖v‖) (hπ₁_norm : ∀ v : E, ‖π₁ v‖ ≤ ‖v‖)
    (hπ₀_dist : ∀ x y : E, dist (π₀ x) (π₀ y) ≤ dist x y)
    (hπ₁_dist : ∀ x y : E, dist (π₁ x) (π₁ y) ≤ dist x y)
    {g : ℝ → ℝ} {r : ℝ≥0} (hg : HolderWith 4 r g) :
    HolderWith 8 r (fun p : E ↦ g (π₀ p) • π₀ + g (π₁ p) • π₁) := by
  intro x y
  have hsub : (g (π₀ x) • π₀ + g (π₁ x) • π₁) - (g (π₀ y) • π₀ + g (π₁ y) • π₁) =
      (g (π₀ x) - g (π₀ y)) • π₀ + (g (π₁ x) - g (π₁ y)) • π₁ := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [sub_apply, add_apply, smul_apply, smul_eq_mul]
    ring
  have hnorm : dist (g (π₀ x) • π₀ + g (π₁ x) • π₁) (g (π₀ y) • π₀ + g (π₁ y) • π₁) ≤
      dist (g (π₀ x)) (g (π₀ y)) + dist (g (π₁ x)) (g (π₁ y)) := by
    rw [dist_eq_norm, hsub, Real.dist_eq, Real.dist_eq]
    exact opNorm_smul_add_smul_le π₀ π₁ hπ₀_norm hπ₁_norm _ _
  have hed₀ : edist (π₀ x) (π₀ y) ≤ edist x y := by
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hπ₀_dist x y)
  have hed₁ : edist (π₁ x) (π₁ y) ≤ edist x y := by
    rw [edist_dist, edist_dist]
    exact ENNReal.ofReal_le_ofReal (hπ₁_dist x y)
  have h0 : edist (g (π₀ x)) (g (π₀ y)) ≤ 4 * edist x y ^ (r : ℝ) :=
    (hg (π₀ x) (π₀ y)).trans
      (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hed₀ NNReal.zero_le_coe) (by positivity))
  have h1 : edist (g (π₁ x)) (g (π₁ y)) ≤ 4 * edist x y ^ (r : ℝ) :=
    (hg (π₁ x) (π₁ y)).trans
      (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hed₁ NNReal.zero_le_coe) (by positivity))
  have hsum : edist (g (π₀ x) • π₀ + g (π₁ x) • π₁) (g (π₀ y) • π₀ + g (π₁ y) • π₁) ≤
      edist (g (π₀ x)) (g (π₀ y)) + edist (g (π₁ x)) (g (π₁ y)) := by
    rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
    exact ENNReal.ofReal_le_ofReal hnorm
  have h44 : (4 : ℝ≥0∞) * edist x y ^ (r : ℝ) + 4 * edist x y ^ (r : ℝ) =
      ((8 : ℝ≥0) : ℝ≥0∞) * edist x y ^ (r : ℝ) := by
    have h8 : ((8 : ℝ≥0) : ℝ≥0∞) = (4 : ℝ≥0∞) + 4 := by norm_num
    rw [h8, add_mul]
  exact hsum.trans ((add_le_add h0 h1).trans_eq h44)

/-! ### Main example `F_α` on `ℝ × ℝ` (`Example` & `Remark`) -/

/-- Two-dimensional Sard sharpness function `F_α(x, y) = f_α(x) + f_α(y)` on `ℝ × ℝ`. -/
@[expose] public noncomputable def sardExample (α : ℝ) (p : ℝ × ℝ) : ℝ :=
  bridgeAntideriv α p.1 + bridgeAntideriv α p.2

/-- Unfolding lemma for `sardExample`. -/
public theorem sardExample_def (α : ℝ) (p : ℝ × ℝ) :
    sardExample α p = bridgeAntideriv α p.1 + bridgeAntideriv α p.2 :=
  rfl

/-- The `α = 1 / 2` Sard sharpness function `F(x, y) = f(x) + f(y)` (`Example` of
`arXiv:2202.08000`). -/
@[expose] public noncomputable def sardExampleHalf (p : ℝ × ℝ) : ℝ :=
  sardExample (1 / 2) p

/-- Unfolding lemma for `sardExampleHalf`. -/
public theorem sardExampleHalf_def (p : ℝ × ℝ) :
    sardExampleHalf p = sardExample (1 / 2) p :=
  rfl

/-- Domain square `[0, M_α]^2 ⊆ ℝ × ℝ`. -/
@[expose] public noncomputable def sardSquare (α : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc 0 (cantorSpan (remarkRatio α)) ×ˢ Set.Icc 0 (cantorSpan (remarkRatio α))

/-- Unfolding lemma for `sardSquare`. -/
public theorem sardSquare_def (α : ℝ) :
    sardSquare α =
      Set.Icc 0 (cantorSpan (remarkRatio α)) ×ˢ Set.Icc 0 (cantorSpan (remarkRatio α)) :=
  rfl

/-- `sardExample α` takes values in `[0, 2]` everywhere on `ℝ × ℝ` (and hence on `[0, M_α]^2`). -/
public theorem sardExample_mem_Icc {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (p : ℝ × ℝ) :
    sardExample α p ∈ Set.Icc 0 2 := by
  have h1 := bridgeAntideriv_mem_Icc hα0 hα1 p.1
  have h2 := bridgeAntideriv_mem_Icc hα0 hα1 p.2
  rw [sardExample_def]
  exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-- `sardExampleHalf` takes values in `[0, 2]`. -/
public theorem sardExampleHalf_mem_Icc (p : ℝ × ℝ) :
    sardExampleHalf p ∈ Set.Icc 0 2 :=
  sardExample_mem_Icc (by norm_num) half_lt_log_three_halves_div_log_two p

/-- Explicit Fréchet derivative of `sardExample α` at `p : ℝ × ℝ`. -/
@[expose] public noncomputable def sardExampleFDeriv (α : ℝ) (p : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
  (bridgeDeriv α p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (bridgeDeriv α p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Evaluation formula for `sardExampleFDeriv`. -/
@[simp]
public theorem sardExampleFDeriv_apply (α : ℝ) (p v : ℝ × ℝ) :
    sardExampleFDeriv α p v = bridgeDeriv α p.1 * v.1 + bridgeDeriv α p.2 * v.2 := by
  simp [sardExampleFDeriv, smul_eq_mul]

/-- `sardExample α` is Fréchet differentiable at every `p : ℝ × ℝ` with derivative
`sardExampleFDeriv α p`. -/
public theorem hasFDerivAt_sardExample {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (p : ℝ × ℝ) :
    HasFDerivAt (sardExample α) (sardExampleFDeriv α p) p :=
  ((hasDerivAt_bridgeAntideriv hα0 hα1 p.1).comp_hasFDerivAt p
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).add
    ((hasDerivAt_bridgeAntideriv hα0 hα1 p.2).comp_hasFDerivAt p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)

/-- `fderiv ℝ (sardExample α) p = sardExampleFDeriv α p`. -/
@[simp]
public theorem fderiv_sardExample {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (p : ℝ × ℝ) :
    fderiv ℝ (sardExample α) p = sardExampleFDeriv α p :=
  (hasFDerivAt_sardExample hα0 hα1 p).fderiv

/-- `sardExample α` is continuously differentiable (`C^1`) on `ℝ × ℝ`. -/
public theorem contDiff_one_sardExample {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    ContDiff ℝ 1 (sardExample α) :=
  ((contDiff_one_bridgeAntideriv hα0 hα1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff).add
    ((contDiff_one_bridgeAntideriv hα0 hα1).comp (ContinuousLinearMap.snd ℝ ℝ ℝ).contDiff)

/-- `sardExampleHalf` is continuously differentiable (`C^1`) on `ℝ × ℝ`. -/
public theorem contDiff_one_sardExampleHalf : ContDiff ℝ 1 sardExampleHalf :=
  contDiff_one_sardExample (by norm_num) half_lt_log_three_halves_div_log_two

/-- `sardExample α` is `C^1` on the square `[0, M_α]^2`. -/
public theorem contDiffOn_one_sardExample {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    ContDiffOn ℝ 1 (sardExample α) (sardSquare α) :=
  (contDiff_one_sardExample hα0 hα1).contDiffOn

/-- The Fréchet derivative of `sardExample α` is globally `α`-Hölder continuous (`Remark` of
`arXiv:2202.08000`). -/
public theorem holderWith_fderiv_sardExample {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    HolderWith 8 ⟨α, hα0.le⟩ (fderiv ℝ (sardExample α)) := by
  have hEq : fderiv ℝ (sardExample α) =
      fun p : ℝ × ℝ ↦ bridgeDeriv α (ContinuousLinearMap.fst ℝ ℝ ℝ p) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
        bridgeDeriv α (ContinuousLinearMap.snd ℝ ℝ ℝ p) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    funext p
    exact fderiv_sardExample hα0 hα1 p
  rw [hEq]
  exact holderWith_smul_add_smul (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (fun v ↦ norm_fst_le v) (fun v ↦ norm_snd_le v)
    (fun x y ↦ le_max_left _ _) (fun x y ↦ le_max_right _ _)
    (holderWith_bridgeDeriv hα0.le hα1)

/-- The Fréchet derivative of `sardExampleHalf` is globally `1 / 2`-Hölder continuous (`Example`
of `arXiv:2202.08000`). -/
public theorem holderWith_fderiv_sardExampleHalf :
    HolderWith 8 (1 / 2 : ℝ≥0) (fderiv ℝ sardExampleHalf) := by
  have h := holderWith_fderiv_sardExample (by norm_num) half_lt_log_three_halves_div_log_two
  have hhalf : (⟨(1 / 2 : ℝ), by norm_num⟩ : ℝ≥0) = (1 / 2 : ℝ≥0) := by ext; norm_num
  rwa [hhalf] at h

/-- Global `MemHolder` membership for `fderiv ℝ (sardExample α)`. -/
public theorem memHolder_fderiv_sardExample {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    MemHolder ⟨α, hα0.le⟩ (fderiv ℝ (sardExample α)) :=
  ⟨8, holderWith_fderiv_sardExample hα0 hα1⟩

private noncomputable def sardExampleBCF {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) : (ℝ × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨sardExample α, (contDiff_one_sardExample hα0 hα1).continuous⟩ 2
    fun x y ↦
      (dist_Icc_le (sardExample_mem_Icc hα0 hα1 x) (sardExample_mem_Icc hα0 hα1 y)).trans_eq
        (by norm_num)

private noncomputable def sardExampleFDerivBCF {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) : (ℝ × ℝ) →ᵇ ((ℝ × ℝ) →L[ℝ] ℝ) :=
  BoundedContinuousFunction.mkOfBound
    ⟨fderiv ℝ (sardExample α), (holderWith_fderiv_sardExample hα0 hα1).continuous hα0⟩ 8
    fun x y ↦ by
      change dist (fderiv ℝ (sardExample α) x) (fderiv ℝ (sardExample α) y) ≤ 8
      rw [dist_eq_norm]
      have hsub : fderiv ℝ (sardExample α) x - fderiv ℝ (sardExample α) y =
          (bridgeDeriv α x.1 - bridgeDeriv α y.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
            (bridgeDeriv α x.2 - bridgeDeriv α y.2) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp [fderiv_sardExample hα0 hα1, smul_eq_mul]
        ring
      rw [hsub]
      refine (opNorm_smul_add_smul_le (ContinuousLinearMap.fst ℝ ℝ ℝ)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) norm_fst_le norm_snd_le _ _).trans ?_
      have hx1 := norm_bridgeDeriv_le_two hα0.le hα1 x.1
      have hy1 := norm_bridgeDeriv_le_two hα0.le hα1 y.1
      have hx2 := norm_bridgeDeriv_le_two hα0.le hα1 x.2
      have hy2 := norm_bridgeDeriv_le_two hα0.le hα1 y.2
      rw [Real.norm_eq_abs] at hx1 hy1 hx2 hy2
      linarith [abs_sub (bridgeDeriv α x.1) (bridgeDeriv α y.1),
        abs_sub (bridgeDeriv α x.2) (bridgeDeriv α y.2)]

/-- `sardExample α` as an explicit inhabitant of `TauCeti.C1HolderSpace` (`C^{1, α}`). -/
public noncomputable def sardExampleC1Holder {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    TauCeti.C1HolderSpace ⟨α, hα0.le⟩ (ℝ × ℝ) ℝ :=
  TauCeti.C1HolderSpace.mk (sardExampleBCF hα0 hα1)
    (TauCeti.HolderSpace.ofBoundedContinuousFunction (sardExampleFDerivBCF hα0 hα1)
      (memHolder_fderiv_sardExample hα0 hα1))
    fun p ↦ by
      have hd := hasFDerivAt_sardExample hα0 hα1 p
      have hf1 : (sardExampleBCF hα0 hα1 : (ℝ × ℝ) → ℝ) = sardExample α := rfl
      have hf2 := TauCeti.HolderSpace.ofBoundedContinuousFunction_apply
        (sardExampleFDerivBCF hα0 hα1) (memHolder_fderiv_sardExample hα0 hα1) p
      have hf3 : (sardExampleFDerivBCF hα0 hα1 p) = sardExampleFDeriv α p :=
        fderiv_sardExample hα0 hα1 p
      rw [hf1, hf2, hf3]
      exact hd

/-- `sardExampleC1Holder` agrees pointwise with `sardExample α`. -/
@[simp]
public theorem sardExampleC1Holder_apply {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (p : ℝ × ℝ) :
    (sardExampleC1Holder hα0 hα1).toBoundedContinuousFunction p = sardExample α p :=
  DFunLike.congr_fun
    (TauCeti.C1HolderSpace.toBoundedContinuousFunction_mk (sardExampleBCF hα0 hα1) _ _) p

/-- At `α = 1 / 2`, `sardExampleHalf` belongs to `TauCeti.C1HolderSpace (1 / 2) (ℝ × ℝ) ℝ`
(`Example` of `arXiv:2202.08000`). -/
public noncomputable def sardExampleHalfC1Holder :
    TauCeti.C1HolderSpace (1 / 2 : ℝ≥0) (ℝ × ℝ) ℝ :=
  sardExampleC1Holder (by norm_num) half_lt_log_three_halves_div_log_two

/-- `sardExampleHalfC1Holder` agrees pointwise with `sardExampleHalf`. -/
public theorem sardExampleHalfC1Holder_apply (p : ℝ × ℝ) :
    sardExampleHalfC1Holder.toBoundedContinuousFunction p = sardExampleHalf p :=
  sardExampleC1Holder_apply (by norm_num) half_lt_log_three_halves_div_log_two p

/-- On `[0, M_α]^2`, `fderiv ℝ (sardExample α) p = 0 ↔ p ∈ A_α ×ˢ A_α`. -/
public theorem fderiv_sardExample_eq_zero_iff {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2)
    {p : ℝ × ℝ} (hp : p ∈ sardSquare α) :
    fderiv ℝ (sardExample α) p = 0 ↔
      p ∈ rescaledCantorSet (remarkRatio α) ×ˢ rescaledCantorSet (remarkRatio α) := by
  rw [fderiv_sardExample hα0 hα1 p, sardExampleFDeriv]
  rw [smul_add_smul_eq_zero_iff (ContinuousLinearMap.fst ℝ ℝ ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ)
    (1, 0) (0, 1) rfl rfl rfl rfl]
  rw [bridgeDeriv_eq_zero_iff (by linarith) hα1 hp.1,
    bridgeDeriv_eq_zero_iff (by linarith) hα1 hp.2, Set.mem_prod]

/-- On `[0, M_α]^2`, `p` is a critical point of `sardExample α` (`¬ Surjective (fderiv ...)`)
if and only if `p ∈ A_α ×ˢ A_α`. -/
public theorem not_surjective_fderiv_sardExample_iff {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2)
    {p : ℝ × ℝ} (hp : p ∈ sardSquare α) :
    ¬ Function.Surjective (fderiv ℝ (sardExample α) p) ↔
      p ∈ rescaledCantorSet (remarkRatio α) ×ˢ rescaledCantorSet (remarkRatio α) := by
  rw [not_surjective_clm_real_iff]
  exact fderiv_sardExample_eq_zero_iff hα0 hα1 hp

/-- `sardExample α` maps `A_α ×ˢ A_α` onto `[0, 2]` (`F(A × A) = f(A) + f(A) = C + C = [0, 2]`). -/
public theorem sardExample_image_cantorProd {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    sardExample α '' (rescaledCantorSet (remarkRatio α) ×ˢ rescaledCantorSet (remarkRatio α)) =
      Set.Icc (0 : ℝ) 2 := by
  ext u
  simp only [Set.mem_image, Set.mem_prod, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
    have hfx : bridgeAntideriv α x ∈ cantorSet := by
      rw [← bridgeAntideriv_image_rescaledCantorSet hα0 hα1]
      exact ⟨x, hx, rfl⟩
    have hfy : bridgeAntideriv α y ∈ cantorSet := by
      rw [← bridgeAntideriv_image_rescaledCantorSet hα0 hα1]
      exact ⟨y, hy, rfl⟩
    rw [← cantorSet_add_cantorSet]
    exact Set.add_mem_add hfx hfy
  · intro hu
    rw [← cantorSet_add_cantorSet] at hu
    obtain ⟨c₁, hc₁, c₂, hc₂, hadd⟩ := Set.mem_add.mp hu
    rw [← bridgeAntideriv_image_rescaledCantorSet hα0 hα1] at hc₁ hc₂
    obtain ⟨x, hx, rfl⟩ := hc₁
    obtain ⟨y, hy, rfl⟩ := hc₂
    exact ⟨x, y, ⟨hx, hy⟩, hadd⟩

/-- The critical values of `sardExample α` on `[0, M_α]^2` equal `[0, 2]` (`Example` & `Remark`
of `arXiv:2202.08000`). -/
public theorem criticalValues_sardExample_on_square {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    sardExample α ''
        (sardSquare α ∩ {p | ¬ Function.Surjective (fderiv ℝ (sardExample α) p)}) =
      Set.Icc (0 : ℝ) 2 := by
  have hcrit : sardSquare α ∩ {p | ¬ Function.Surjective (fderiv ℝ (sardExample α) p)} =
      rescaledCantorSet (remarkRatio α) ×ˢ rescaledCantorSet (remarkRatio α) := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hp, hns⟩
      exact (not_surjective_fderiv_sardExample_iff hα0 hα1 hp).mp hns
    · intro hp
      have hsub := rescaledCantorSet_subset_Icc (remarkRatio α)
      have hpSq : p ∈ sardSquare α := ⟨hsub hp.1, hsub hp.2⟩
      exact ⟨hpSq, (not_surjective_fderiv_sardExample_iff hα0 hα1 hpSq).mpr hp⟩
  rw [hcrit]
  exact sardExample_image_cantorProd hα0 hα1

/-- Every value `u ∈ [0, 2]` is a critical value of `sardExample α : ℝ × ℝ → ℝ` on all of
`ℝ × ℝ`, and the set of all critical values of `sardExample α` equals `[0, 2]`. -/
public theorem criticalValues_sardExample {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    sardExample α '' {p | ¬ Function.Surjective (fderiv ℝ (sardExample α) p)} =
      Set.Icc (0 : ℝ) 2 := by
  refine Subset.antisymm ?_ ?_
  · rintro u ⟨p, _, rfl⟩
    exact sardExample_mem_Icc hα0 hα1 p
  · rw [← criticalValues_sardExample_on_square hα0 hα1]
    exact Set.image_mono Set.inter_subset_right

/-- Every value `u ∈ [0, 2]` is a critical value of `sardExampleHalf` (`Example` of
`arXiv:2202.08000`). -/
public theorem criticalValues_sardExampleHalf :
    sardExampleHalf '' {p | ¬ Function.Surjective (fderiv ℝ sardExampleHalf p)} =
      Set.Icc (0 : ℝ) 2 :=
  criticalValues_sardExample (by norm_num) half_lt_log_three_halves_div_log_two

/-- The critical values of `sardExample α` on `[0, M_α]^2` have Lebesgue measure `2`. -/
public theorem volume_criticalValues_sardExample_on_square {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    volume (sardExample α ''
        (sardSquare α ∩ {p | ¬ Function.Surjective (fderiv ℝ (sardExample α) p)})) = 2 := by
  rw [criticalValues_sardExample_on_square hα0 hα1, Real.volume_Icc]
  norm_num

/-- The critical values of `sardExample α` on `ℝ × ℝ` have Lebesgue measure `2`. -/
public theorem volume_criticalValues_sardExample {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    volume (sardExample α '' {p | ¬ Function.Surjective (fderiv ℝ (sardExample α) p)}) = 2 := by
  rw [criticalValues_sardExample hα0 hα1, Real.volume_Icc]
  norm_num

/-- The critical values of `sardExample α` have strictly positive Lebesgue measure. -/
public theorem volume_criticalValues_sardExample_pos {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    0 < volume (sardExample α '' {p | ¬ Function.Surjective (fderiv ℝ (sardExample α) p)}) := by
  rw [volume_criticalValues_sardExample hα0 hα1]
  norm_num

/-- The critical values of `sardExampleHalf` have strictly positive Lebesgue measure `2`. -/
public theorem volume_criticalValues_sardExampleHalf_pos :
    0 < volume (sardExampleHalf '' {p | ¬ Function.Surjective (fderiv ℝ sardExampleHalf p)}) :=
  volume_criticalValues_sardExample_pos (by norm_num) half_lt_log_three_halves_div_log_two

/-- By Sard's theorem (`ContDiff.addHaar_image_criticalPoints_eq_zero`), `sardExample α` cannot
be `C^2` on `ℝ × ℝ`: any `C^2` map `ℝ × ℝ → ℝ` has null critical values, whereas the critical
values of `sardExample α` have Lebesgue measure `2`. -/
public theorem not_contDiff_two_sardExample {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    ¬ ContDiff ℝ 2 (sardExample α) := by
  intro hC2
  have hnull := hC2.addHaar_image_criticalPoints_eq_zero volume (by norm_num)
  rw [volume_criticalValues_sardExample hα0 hα1] at hnull
  norm_num at hnull

/-- In particular, `sardExampleHalf` is `C^{1, 1/2}` (`sardExampleHalfC1Holder`) but not `C^2`. -/
public theorem not_contDiff_two_sardExampleHalf : ¬ ContDiff ℝ 2 sardExampleHalf :=
  not_contDiff_two_sardExample (by norm_num) half_lt_log_three_halves_div_log_two

/-! ### Euclidean plane `EuclideanSpace ℝ (Fin 2)` formulation -/

/-- Coordinate projection onto the `i`-th axis of `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] public noncomputable def euclidProj (i : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i

/-- Two-dimensional Sard sharpness function `F_α(x₀, x₁) = f_α(x₀) + f_α(x₁)` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[expose] public noncomputable def sardExampleEuclid (α : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  bridgeAntideriv α (p 0) + bridgeAntideriv α (p 1)

/-- Unfolding lemma for `sardExampleEuclid`. -/
public theorem sardExampleEuclid_def (α : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    sardExampleEuclid α p = bridgeAntideriv α (p 0) + bridgeAntideriv α (p 1) :=
  rfl

/-- Domain square `[0, M_α]^2 ⊆ EuclideanSpace ℝ (Fin 2)`. -/
@[expose] public noncomputable def sardSquareEuclid (α : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc 0 (cantorSpan (remarkRatio α)) ∧
    p 1 ∈ Set.Icc 0 (cantorSpan (remarkRatio α))}

/-- `sardExampleEuclid α` takes values in `[0, 2]` everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
public theorem sardExampleEuclid_mem_Icc {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (p : EuclideanSpace ℝ (Fin 2)) :
    sardExampleEuclid α p ∈ Set.Icc 0 2 := by
  have h0 := bridgeAntideriv_mem_Icc hα0 hα1 (p 0)
  have h1 := bridgeAntideriv_mem_Icc hα0 hα1 (p 1)
  rw [sardExampleEuclid_def]
  exact ⟨by linarith [h0.1, h1.1], by linarith [h0.2, h1.2]⟩

/-- Explicit Fréchet derivative of `sardExampleEuclid α` at `p : EuclideanSpace ℝ (Fin 2)`. -/
@[expose] public noncomputable def sardExampleEuclidFDeriv (α : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (bridgeDeriv α (p 0)) • euclidProj 0 + (bridgeDeriv α (p 1)) • euclidProj 1

/-- `sardExampleEuclid α` is Fréchet differentiable at every `p : EuclideanSpace ℝ (Fin 2)`. -/
public theorem hasFDerivAt_sardExampleEuclid {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (p : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (sardExampleEuclid α) (sardExampleEuclidFDeriv α p) p := by
  have h0 : HasFDerivAt (bridgeAntideriv α ∘ euclidProj 0)
      ((bridgeDeriv α (p 0)) • euclidProj 0) p :=
    (hasDerivAt_bridgeAntideriv hα0 hα1 (p 0)).comp_hasFDerivAt p (euclidProj 0).hasFDerivAt
  have h1 : HasFDerivAt (bridgeAntideriv α ∘ euclidProj 1)
      ((bridgeDeriv α (p 1)) • euclidProj 1) p :=
    (hasDerivAt_bridgeAntideriv hα0 hα1 (p 1)).comp_hasFDerivAt p (euclidProj 1).hasFDerivAt
  exact h0.add h1

/-- `fderiv ℝ (sardExampleEuclid α) p = sardExampleEuclidFDeriv α p`. -/
@[simp]
public theorem fderiv_sardExampleEuclid {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (p : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (sardExampleEuclid α) p = sardExampleEuclidFDeriv α p :=
  (hasFDerivAt_sardExampleEuclid hα0 hα1 p).fderiv

/-- `sardExampleEuclid α` is continuously differentiable (`C^1`) on `EuclideanSpace ℝ (Fin 2)`. -/
public theorem contDiff_one_sardExampleEuclid {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    ContDiff ℝ 1 (sardExampleEuclid α) :=
  ((contDiff_one_bridgeAntideriv hα0 hα1).comp (euclidProj 0).contDiff).add
    ((contDiff_one_bridgeAntideriv hα0 hα1).comp (euclidProj 1).contDiff)

/-- The Fréchet derivative of `sardExampleEuclid α` is globally `α`-Hölder continuous. -/
public theorem holderWith_fderiv_sardExampleEuclid {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    HolderWith 8 ⟨α, hα0.le⟩ (fderiv ℝ (sardExampleEuclid α)) := by
  have hEq : fderiv ℝ (sardExampleEuclid α) =
      fun p : EuclideanSpace ℝ (Fin 2) ↦ bridgeDeriv α (euclidProj 0 p) • euclidProj 0 +
        bridgeDeriv α (euclidProj 1 p) • euclidProj 1 := by
    funext p
    rw [fderiv_sardExampleEuclid hα0 hα1 p]
    rfl
  rw [hEq]
  exact holderWith_smul_add_smul (euclidProj 0) (euclidProj 1)
    (fun v ↦ PiLp.norm_apply_le v 0) (fun v ↦ PiLp.norm_apply_le v 1)
    (fun x y ↦ PiLp.dist_apply_le x y 0) (fun x y ↦ PiLp.dist_apply_le x y 1)
    (holderWith_bridgeDeriv hα0.le hα1)

/-- Global `MemHolder` membership for `fderiv ℝ (sardExampleEuclid α)`. -/
public theorem memHolder_fderiv_sardExampleEuclid {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    MemHolder ⟨α, hα0.le⟩ (fderiv ℝ (sardExampleEuclid α)) :=
  ⟨8, holderWith_fderiv_sardExampleEuclid hα0 hα1⟩

private noncomputable def sardExampleEuclidBCF {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) : EuclideanSpace ℝ (Fin 2) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨sardExampleEuclid α, (contDiff_one_sardExampleEuclid hα0 hα1).continuous⟩ 2
    fun x y ↦
      (dist_Icc_le (sardExampleEuclid_mem_Icc hα0 hα1 x)
        (sardExampleEuclid_mem_Icc hα0 hα1 y)).trans_eq (by norm_num)

private noncomputable def sardExampleEuclidFDerivBCF {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    EuclideanSpace ℝ (Fin 2) →ᵇ (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  BoundedContinuousFunction.mkOfBound
    ⟨fderiv ℝ (sardExampleEuclid α),
      (holderWith_fderiv_sardExampleEuclid hα0 hα1).continuous hα0⟩
    8
    fun x y ↦ by
      change dist (fderiv ℝ (sardExampleEuclid α) x) (fderiv ℝ (sardExampleEuclid α) y) ≤ 8
      rw [dist_eq_norm]
      have hsub :
          fderiv ℝ (sardExampleEuclid α) x - fderiv ℝ (sardExampleEuclid α) y =
            (bridgeDeriv α (x 0) - bridgeDeriv α (y 0)) • euclidProj 0 +
              (bridgeDeriv α (x 1) - bridgeDeriv α (y 1)) • euclidProj 1 := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp [fderiv_sardExampleEuclid hα0 hα1, sardExampleEuclidFDeriv, euclidProj, smul_eq_mul]
        ring
      rw [hsub]
      refine (opNorm_smul_add_smul_le (euclidProj 0) (euclidProj 1)
        (fun v ↦ PiLp.norm_apply_le v 0) (fun v ↦ PiLp.norm_apply_le v 1) _ _).trans ?_
      have hx0 := norm_bridgeDeriv_le_two hα0.le hα1 (x 0)
      have hy0 := norm_bridgeDeriv_le_two hα0.le hα1 (y 0)
      have hx1 := norm_bridgeDeriv_le_two hα0.le hα1 (x 1)
      have hy1 := norm_bridgeDeriv_le_two hα0.le hα1 (y 1)
      rw [Real.norm_eq_abs] at hx0 hy0 hx1 hy1
      linarith [abs_sub (bridgeDeriv α (x 0)) (bridgeDeriv α (y 0)),
        abs_sub (bridgeDeriv α (x 1)) (bridgeDeriv α (y 1))]

/-- `sardExampleEuclid α` as an explicit inhabitant of `TauCeti.C1HolderSpace`. -/
public noncomputable def sardExampleEuclidC1Holder {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    TauCeti.C1HolderSpace ⟨α, hα0.le⟩ (EuclideanSpace ℝ (Fin 2)) ℝ :=
  TauCeti.C1HolderSpace.mk (sardExampleEuclidBCF hα0 hα1)
    (TauCeti.HolderSpace.ofBoundedContinuousFunction (sardExampleEuclidFDerivBCF hα0 hα1)
      (memHolder_fderiv_sardExampleEuclid hα0 hα1))
    fun p ↦ by
      have hd := hasFDerivAt_sardExampleEuclid hα0 hα1 p
      have hf1 : (sardExampleEuclidBCF hα0 hα1 : EuclideanSpace ℝ (Fin 2) → ℝ) =
          sardExampleEuclid α := rfl
      have hf2 := TauCeti.HolderSpace.ofBoundedContinuousFunction_apply
        (sardExampleEuclidFDerivBCF hα0 hα1) (memHolder_fderiv_sardExampleEuclid hα0 hα1) p
      have hf3 : (sardExampleEuclidFDerivBCF hα0 hα1 p) = sardExampleEuclidFDeriv α p :=
        fderiv_sardExampleEuclid hα0 hα1 p
      rw [hf1, hf2, hf3]
      exact hd

/-- `sardExampleEuclidC1Holder` agrees pointwise with `sardExampleEuclid α`. -/
@[simp]
public theorem sardExampleEuclidC1Holder_apply {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) (p : EuclideanSpace ℝ (Fin 2)) :
    (sardExampleEuclidC1Holder hα0 hα1).toBoundedContinuousFunction p =
      sardExampleEuclid α p :=
  DFunLike.congr_fun
    (TauCeti.C1HolderSpace.toBoundedContinuousFunction_mk (sardExampleEuclidBCF hα0 hα1) _ _) p

/-- On `EuclideanSpace ℝ (Fin 2)`, `p ∈ [0, M_α]^2` is critical for `sardExampleEuclid α` if and
only if `p 0 ∈ A_α` and `p 1 ∈ A_α`. -/
public theorem not_surjective_fderiv_sardExampleEuclid_iff {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2)
    {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ sardSquareEuclid α) :
    ¬ Function.Surjective (fderiv ℝ (sardExampleEuclid α) p) ↔
      p 0 ∈ rescaledCantorSet (remarkRatio α) ∧ p 1 ∈ rescaledCantorSet (remarkRatio α) := by
  rw [not_surjective_clm_real_iff, fderiv_sardExampleEuclid hα0 hα1 p, sardExampleEuclidFDeriv]
  have he00 : euclidProj 0 (WithLp.toLp 2 ![1, 0]) = 1 := rfl
  have he10 : euclidProj 1 (WithLp.toLp 2 ![1, 0]) = 0 := rfl
  have he01 : euclidProj 0 (WithLp.toLp 2 ![0, 1]) = 0 := rfl
  have he11 : euclidProj 1 (WithLp.toLp 2 ![0, 1]) = 1 := rfl
  rw [smul_add_smul_eq_zero_iff (euclidProj 0) (euclidProj 1)
    (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![0, 1]) he00 he10 he01 he11]
  rw [bridgeDeriv_eq_zero_iff (by linarith) hα1 hp.1,
    bridgeDeriv_eq_zero_iff (by linarith) hα1 hp.2]

/-- The critical values of `sardExampleEuclid α` on `EuclideanSpace ℝ (Fin 2)` equal `[0, 2]`. -/
public theorem criticalValues_sardExampleEuclid {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    sardExampleEuclid α ''
        {p | ¬ Function.Surjective (fderiv ℝ (sardExampleEuclid α) p)} =
      Set.Icc (0 : ℝ) 2 := by
  refine Subset.antisymm ?_ ?_
  · rintro u ⟨p, _, rfl⟩
    exact sardExampleEuclid_mem_Icc hα0 hα1 p
  · intro u hu
    rw [← cantorSet_add_cantorSet] at hu
    obtain ⟨c₀, hc₀, c₁, hc₁, hadd⟩ := Set.mem_add.mp hu
    rw [← bridgeAntideriv_image_rescaledCantorSet hα0 hα1] at hc₀ hc₁
    obtain ⟨x₀, hx₀, rfl⟩ := hc₀
    obtain ⟨x₁, hx₁, rfl⟩ := hc₁
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₀, x₁]
    have hp0 : p 0 = x₀ := rfl
    have hp1 : p 1 = x₁ := rfl
    have hsub := rescaledCantorSet_subset_Icc (remarkRatio α)
    have hpSq : p ∈ sardSquareEuclid α := ⟨hp0 ▸ hsub hx₀, hp1 ▸ hsub hx₁⟩
    have hcrit : ¬ Function.Surjective (fderiv ℝ (sardExampleEuclid α) p) :=
      (not_surjective_fderiv_sardExampleEuclid_iff hα0 hα1 hpSq).mpr
        ⟨hp0 ▸ hx₀, hp1 ▸ hx₁⟩
    exact ⟨p, hcrit, hadd⟩

/-- The critical values of `sardExampleEuclid α` have Lebesgue measure `2 > 0`. -/
public theorem volume_criticalValues_sardExampleEuclid {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    volume (sardExampleEuclid α ''
        {p | ¬ Function.Surjective (fderiv ℝ (sardExampleEuclid α) p)}) = 2 := by
  rw [criticalValues_sardExampleEuclid hα0 hα1, Real.volume_Icc]
  norm_num

/-- By Sard's theorem (`ContDiff.addHaar_image_criticalPoints_eq_zero`), `sardExampleEuclid α`
cannot be `C^2` on `EuclideanSpace ℝ (Fin 2)`. -/
public theorem not_contDiff_two_sardExampleEuclid {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < Real.log (3 / 2) / Real.log 2) :
    ¬ ContDiff ℝ 2 (sardExampleEuclid α) := by
  intro hC2
  have hnull := hC2.addHaar_image_criticalPoints_eq_zero volume (by norm_num)
  rw [volume_criticalValues_sardExampleEuclid hα0 hα1] at hnull
  norm_num at hnull

end Papers.arxiv_2202_08000
