module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengnan Gao, Tengyao Wang, "Sparse change
   detection in high-dimensional linear regression", arXiv:2208.06326,
   https://arxiv.org/abs/2208.06326. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06326.PropositionWtWz
public import Papers.arxiv_2208_06326.SingleChangepointDet
public import Papers.arxiv_2208_06326.SketchedNoiseTail

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Burn-In Entrywise Bounds and Subset CUSUM Argmax Reduction

This module supplies the burn-in concentration and entrywise error estimates needed for
Theorems 2, 4, and 5 and Proposition 3 of Gao and Wang (`arXiv:2208.06326v2`):

1. Burn-in signal-coordinate `ℓ_2` concentration (`Eq:SignalCoordinates`, `cpreg.tex:927-932`),
   off-support `ℓ_∞` sketched Gram concentration (`Eq:NoiseCoordinates`, `cpreg.tex:939-944`),
   and entrywise error bounds for `Q'_t - θ γ_t` (`Eq:Qtqt`, `cpreg.tex:1025-1038`).
2. A deterministic subset CUSUM peak-perturbation reduction allowing maximizers over `[1, n - 1]`
   to be localized on an interior subgrid `G₀ ⊆ G` once off-subgrid scores are dominated by
   `|⟨vHat, Q'_z⟩|`.

## Main declarations

* `Papers.arxiv_2208_06326.exists_burnInGrid_signal_coord_l2_bound`: burn-in `S`-coordinate `ℓ_2`
  tail bound (`Eq:SignalCoordinates`).
* `Papers.arxiv_2208_06326.exists_burnInGrid_offSupport_gram_linf_bound`: burn-in `S^c` `ℓ_∞`
  tail bound (`Eq:NoiseCoordinates`).
* `Papers.arxiv_2208_06326.exists_burnInGrid_gram_entrywise_error_bound`,
  `Papers.arxiv_2208_06326.exists_burnInGrid_entrywise_error_bound`: burn-in entrywise error
  bounds for `(W_t^\top W_z - g(t; z) I_p) θ` and `Q'_t - θ γ_t` (`Eq:Qtqt`).
* `Papers.arxiv_2208_06326.abs_argmaxFinset_sub_le_of_subset_cusum_perturbation`: subset
  CUSUM argmax localization reduction.

## Source correspondence

* `cpreg.tex`:
  * Lines 927–944:
    `exists_burnInGrid_signal_coord_l2_bound`, `exists_burnInGrid_offSupport_gram_linf_bound`.
  * Lines 1025–1038: `exists_burnInGrid_entrywise_error_bound`.
  * Lines 476–482, 1090–1136:
    `abs_argmaxFinset_sub_le_of_subset_cusum_perturbation`.

## Formalization Notes

None in this module (using `ℓ = 1` directly in `PropositionWtWz` yields `√(log p)` entrywise
control without needing `k ≤ p / 2`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix
open scoped Matrix.Norms.L2Operator

/-! ### 1. Burn-In Signal-Coordinate, Off-Support, and Entrywise Error Bounds -/

private theorem restrictVec_smul {p : ℕ} (S : Finset (Fin p)) (c : ℝ)
    (v : EuclideanSpace ℝ (Fin p)) :
    restrictVec S (c • v) = c • restrictVec S v := by
  ext j
  by_cases hj : j ∈ S <;> simp [hj]

private theorem sqrt_log_le_sqrt_two_mul_log {p : ℕ} (hp2 : 2 ≤ p) :
    √(Real.log (p : ℝ)) ≤ √2 * Real.log (p : ℝ) := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hlog2 : 1 ≤ 2 * Real.log (p : ℝ) := by
    have hexp4 : Real.exp 1 ≤ (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have hlog4 : (1 : ℝ) ≤ Real.log (2 ^ 2) := by
      simpa [Real.log_exp] using
        Real.log_le_log (Real.exp_pos 1) (by norm_num [hexp4] : Real.exp 1 ≤ (2 : ℝ) ^ 2)
    rw [Real.log_pow, Nat.cast_ofNat] at hlog4
    exact hlog4.trans (mul_le_mul_of_nonneg_left (Real.log_le_log zero_lt_two hp_real) zero_le_two)
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
  calc √(Real.log (p : ℝ))
      = √(1 * Real.log (p : ℝ)) := by rw [one_mul]
    _ ≤ √((2 * Real.log (p : ℝ)) * Real.log (p : ℝ)) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hlog2 hlog_nn)
    _ = √(2 * (Real.log (p : ℝ)) ^ 2) := by ring_nf
    _ = √2 * Real.log (p : ℝ) := by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hlog_nn]

/-- Burn-in grid signal-coordinate `ℓ_2` concentration bound
(`cpreg.tex:927-932`). -/
theorem exists_burnInGrid_signal_coord_l2_bound {τ₀ η₀ : ℝ} (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) :
    ∃ C_sig > 0, ∃ c_exp > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p z k : ℕ} {α : ℝ},
        0 < α → α < 1 / 2 →
        2 ≤ p → p < n →
        η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ) →
        τ₀ * (n : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (1 - τ₀) * (n : ℝ) →
        ∀ {θ : EuclideanSpace ℝ (Fin p)}, l0Norm θ ≤ k →
        ∀ {X : Ω → Matrix (Fin n) (Fin p) ℝ}, HasLaw X (stdGaussianMatrix n p) μ →
        μ.real {ω | ∃ t ∈ burnInGrid n α,
          (C_sig / √(α * (1 - α))) * √((k : ℝ) * Real.log (p : ℝ)) * ‖θ‖ <
            ‖√((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) •
              restrictVec (l0Support θ)
                ((((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
                  sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
                  expectedGramScale n p z t • 1).toEuclideanLin θ)‖} ≤
          10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) := by
  obtain ⟨C_wt, hC_wt, c_exp, hc_exp, hwt⟩ :=
    exists_burnInGrid_wtWz_bilinear_badEvent_bound hτ₀ hη₀
  refine ⟨C_wt, hC_wt, c_exp, hc_exp, ?_⟩
  intro Ω _ μ n p z k α hα0 hα_half hp2 hpn hη hz_lo hz_hi θ hθk X hX
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  by_cases hθ0 : θ = 0
  · subst hθ0
    have hres0 : ∀ S : Finset (Fin p),
        restrictVec S (0 : EuclideanSpace ℝ (Fin p)) = 0 := fun S ↦ by
      ext j; by_cases hj : j ∈ S <;> simp [hj]
    have hemp : {ω : Ω | ∃ t ∈ burnInGrid n α,
        (C_wt / √(α * (1 - α))) * √((k : ℝ) * Real.log (p : ℝ)) *
          ‖(0 : EuclideanSpace ℝ (Fin p))‖ <
          ‖√((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) •
            restrictVec (l0Support (0 : EuclideanSpace ℝ (Fin p)))
              ((((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
                sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
                expectedGramScale n p z t • 1).toEuclideanLin 0)‖} = ∅ := by
      ext ω
      simp [hres0]
    rw [hemp, measureReal_empty]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    positivity
  · let ℓ : ℕ := l0Norm θ
    have hℓ1 : 1 ≤ ℓ := by
      dsimp [ℓ]; rw [l0Norm_def, Finset.one_le_card]
      by_contra hnot
      rw [Finset.not_nonempty_iff_eq_empty] at hnot
      apply hθ0
      ext j
      by_contra hj
      have hmem : j ∈ l0Support θ := mem_l0Support_iff.mpr hj
      rw [hnot] at hmem
      exact Finset.notMem_empty j hmem
    have hℓp : ℓ ≤ p := by
      simpa [ℓ, l0Norm_def] using (l0Support θ).card_le_univ
    have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ0
    let v : EuclideanSpace ℝ (Fin p) := ‖θ‖⁻¹ • θ
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hθ_pos, inv_mul_cancel₀ hθ_pos.ne']
    have hsub : {ω : Ω | ∃ t ∈ burnInGrid n α,
        (C_wt / √(α * (1 - α))) * √((k : ℝ) * Real.log (p : ℝ)) * ‖θ‖ <
          ‖√((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) •
            restrictVec (l0Support θ)
              ((((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
                sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
                expectedGramScale n p z t • 1).toEuclideanLin θ)‖} ⊆
        {ω : Ω | ∃ t ∈ burnInGrid n α, ∃ u ∈ sparseUnitBall p ℓ,
          (C_wt / √(α * (1 - α))) * √((ℓ : ℝ) * Real.log (p : ℝ)) <
            √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
              |⟪u, (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
                sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
                expectedGramScale n p z t • 1).toEuclideanLin v⟫_ℝ|} := by
      intro ω hω
      by_contra hgood
      simp only [Set.mem_ofPred_eq] at hgood hω
      push Not at hgood
      obtain ⟨t, ht, hgt⟩ := hω
      have hα_prod_pos : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      let M := ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
        sketchedDesign (canonicalSketch (X ω)) (X ω) z) - expectedGramScale n p z t • 1
      let s_t : ℝ := √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ))))
      have hs_nn : 0 ≤ s_t := Real.sqrt_nonneg _
      let B : ℝ := (C_wt / √(α * (1 - α))) * √((ℓ : ℝ) * Real.log (p : ℝ))
      have hB_nn : 0 ≤ B := by positivity
      have hfor : ∀ u ∈ sparseUnitBall p ℓ, |⟪u, s_t • M.toEuclideanLin v⟫_ℝ| ≤ B := fun u hu ↦ by
        rw [real_inner_smul_right, abs_mul, abs_of_nonneg hs_nn]
        exact hgood t ht u hu
      have hnorm_v := norm_restrictVec_le_of_forall_sparseUnitBall (S := l0Support θ)
        (le_of_eq (l0Norm_def θ).symm) hB_nn hfor
      have hnorm_θ : ‖s_t • restrictVec (l0Support θ) (M.toEuclideanLin θ)‖ =
          ‖θ‖ * ‖restrictVec (l0Support θ) (s_t • M.toEuclideanLin v)‖ := by
        have hθ_eq : θ = ‖θ‖ • v := by
          dsimp [v]
          rw [smul_smul, mul_inv_cancel₀ hθ_pos.ne', one_smul]
        have hlin : M.toEuclideanLin θ = ‖θ‖ • M.toEuclideanLin v := by
          rw [← map_smul, ← hθ_eq]
        rw [hlin, restrictVec_smul, smul_comm, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos,
          ← restrictVec_smul]
      have hℓk_real : (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hθk
      have hB_le : B * ‖θ‖ ≤ (C_wt / √(α * (1 - α))) * √((k : ℝ) * Real.log (p : ℝ)) * ‖θ‖ := by
        dsimp [B]
        have hsq_le : √((ℓ : ℝ) * Real.log (p : ℝ)) ≤ √((k : ℝ) * Real.log (p : ℝ)) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hℓk_real hlog_nn)
        have hc_nn : 0 ≤ C_wt / √(α * (1 - α)) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsq_le hc_nn, hθ_pos]
      have hle_final : ‖s_t • restrictVec (l0Support θ) (M.toEuclideanLin θ)‖ ≤
          (C_wt / √(α * (1 - α))) * √((k : ℝ) * Real.log (p : ℝ)) * ‖θ‖ := by
        rw [hnorm_θ]
        calc ‖θ‖ * ‖restrictVec (l0Support θ) (s_t • M.toEuclideanLin v)‖
            ≤ ‖θ‖ * B := mul_le_mul_of_nonneg_left hnorm_v hθ_pos.le
          _ = B * ‖θ‖ := mul_comm _ _
          _ ≤ _ := hB_le
      exact absurd hgt (not_lt.mpr hle_final)
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans
      (hwt hα0 hα_half hp2 hpn hℓ1 hℓp hη hz_lo hz_hi hX hv)

/-- Burn-in grid off-support `ℓ_∞` sketched Gram tail bound
(`cpreg.tex:939-944`). -/
theorem exists_burnInGrid_offSupport_gram_linf_bound {τ₀ η₀ : ℝ} (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) :
    ∃ C_off > 0, ∃ c_exp > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p z : ℕ} {α : ℝ},
        0 < α → α < 1 / 2 →
        2 ≤ p → p < n →
        192 * Real.log (p : ℝ) ≤ (p : ℝ) →
        η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ) →
        τ₀ * (n : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (1 - τ₀) * (n : ℝ) →
        ∀ {θ : EuclideanSpace ℝ (Fin p)}, 2 * l0Norm θ ≤ p →
        ∀ {X : Ω → Matrix (Fin n) (Fin p) ℝ}, HasLaw X (stdGaussianMatrix n p) μ →
        μ.real {ω | ∃ t ∈ burnInGrid n α, ∃ j ∈ (l0Support θ)ᶜ,
          (C_off / √(α * (1 - α))) * Real.log (p : ℝ) * ‖θ‖ <
            √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
              |(((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
                sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ) j|} ≤
          10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) +
            2 * (n : ℝ) * (p : ℝ) ^ (-5 : ℝ) := by
  obtain ⟨C_wt, hC_wt, c_exp, hc_exp, hwt⟩ :=
    exists_burnInGrid_wtWz_bilinear_badEvent_bound hτ₀ hη₀
  refine ⟨5 * √2 * C_wt, by positivity, c_exp, hc_exp, ?_⟩
  intro Ω _ μ n p z α hα0 hα_half hp2 hpn hlog_p hη hz_lo hz_hi θ hθp X hX
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  by_cases hθ0 : θ = 0
  · subst hθ0
    have hemp : {ω : Ω | ∃ t ∈ burnInGrid n α, ∃ j ∈ (l0Support (0 : EuclideanSpace ℝ (Fin p)))ᶜ,
        (5 * √2 * C_wt / √(α * (1 - α))) * Real.log (p : ℝ) *
          ‖(0 : EuclideanSpace ℝ (Fin p))‖ <
          √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
            |(((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
              sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin 0) j|} = ∅ := by
      ext ω; simp
    rw [hemp, measureReal_empty]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    positivity
  · have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ0
    let v : EuclideanSpace ℝ (Fin p) := ‖θ‖⁻¹ • θ
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hθ_pos, inv_mul_cancel₀ hθ_pos.ne']
    let S := l0Support θ
    let d := Sᶜ.card
    have hS_add : S.card + d = p := by
      simp [d]
    have hp_le_2d : (p : ℝ) ≤ 2 * (d : ℝ) := by
      have : p ≤ 2 * d := by
        have h1 := hθp
        rw [l0Norm_def] at h1
        dsimp [S] at hS_add
        omega
      exact_mod_cast this
    have hd_log : 96 * Real.log (p : ℝ) ≤ (d : ℝ) := by linarith
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp2)
      linarith
    let Bad₁ : Set Ω := {ω | ∃ t ∈ burnInGrid n α, ∃ u ∈ sparseUnitBall p 1,
      (C_wt / √(α * (1 - α))) * √(((1 : ℕ) : ℝ) * Real.log (p : ℝ)) <
        √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
          |⟪u, (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
            expectedGramScale n p z t • 1).toEuclideanLin v⟫_ℝ|}
    let Bad₂ : Set Ω := {ω | ∃ t ∈ Finset.Icc 1 (n - 1), ∃ j ∈ Sᶜ,
      (5 * √(Real.log (p : ℝ)) / √(d : ℝ)) *
        ‖restrictVec Sᶜ (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
          sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ)‖ <
        |(((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
          sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ) j|}
    have hBad₁ := hwt hα0 hα_half hp2 hpn (le_refl 1) (by omega) hη hz_lo hz_hi hX hv
    have hBad₂ := measureReal_offSupport_sketchedGram_linf_ge_le (z := z) hp2 hpn (θ := θ)
      hd_log hX
    have hsub : {ω : Ω | ∃ t ∈ burnInGrid n α, ∃ j ∈ Sᶜ,
        (5 * √2 * C_wt / √(α * (1 - α))) * Real.log (p : ℝ) * ‖θ‖ <
          √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
            |(((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
              sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ) j|} ⊆
        Bad₁ ∪ Bad₂ := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      obtain ⟨h1, h2⟩ := hnot
      simp only [Bad₁, Set.mem_ofPred_eq] at h1
      simp only [Bad₂, Set.mem_ofPred_eq] at h2
      push Not at h1 h2
      obtain ⟨t, ht, j, hjSc, hgt⟩ := hω
      have ht_icc : t ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr (mem_burnInGrid_iff.mp ht).1
      have hα_prod_pos : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      let M := ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
        sketchedDesign (canonicalSketch (X ω)) (X ω) z) - expectedGramScale n p z t • 1
      let s_t : ℝ := √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ))))
      have hs_nn : 0 ≤ s_t := Real.sqrt_nonneg _
      have hM_sup : (⨆ u ∈ sparseUnitBall p 1, ⟪u, M.toEuclideanLin v⟫_ℝ) * s_t ≤
          (C_wt / √(α * (1 - α))) * √(Real.log (p : ℝ)) := by
        have hci : ⨆ u ∈ sparseUnitBall p 1, ⟪u, M.toEuclideanLin v⟫_ℝ ≤
            ((C_wt / √(α * (1 - α))) * √(Real.log (p : ℝ))) / s_t := by
          by_cases hs0 : s_t = 0
          · rw [hs0, div_zero]
            have hmem := h1 t ht
            obtain ⟨ht1, htn⟩ := Finset.mem_Icc.mp ht_icc
            have ht_lt : t < n := by omega
            have hs_pos' : 0 < s_t := by
              dsimp [s_t]
              exact Real.sqrt_pos.mpr (div_pos (by exact_mod_cast (by omega : 0 < n))
                (mul_pos (by exact_mod_cast ht1) (sub_pos.mpr (by exact_mod_cast ht_lt))))
            exact absurd hs0 hs_pos'.ne'
          · have hs_pos' : 0 < s_t := lt_of_le_of_ne hs_nn (Ne.symm hs0)
            refine ciSup_le fun u ↦ ?_
            by_cases hu : u ∈ sparseUnitBall p 1
            · rw [ciSup_pos hu]
              have h1t : s_t * |⟪u, M.toEuclideanLin v⟫_ℝ| ≤
                  (C_wt / √(α * (1 - α))) * √(Real.log (p : ℝ)) := by
                simpa only [Nat.cast_one, one_mul] using h1 t ht u hu
              exact (le_div_iff₀' hs_pos').mpr
                ((mul_le_mul_of_nonneg_left (le_abs_self _) hs_nn).trans h1t)
            · rw [ciSup_neg hu, Real.sSup_empty]
              positivity
        calc (⨆ u ∈ sparseUnitBall p 1, ⟪u, M.toEuclideanLin v⟫_ℝ) * s_t
            ≤ (((C_wt / √(α * (1 - α))) * √(Real.log (p : ℝ))) / s_t) * s_t :=
              mul_le_mul_of_nonneg_right hci hs_nn
          _ = (C_wt / √(α * (1 - α))) * √(Real.log (p : ℝ)) := by
              obtain ⟨ht1, htn⟩ := Finset.mem_Icc.mp ht_icc
              have ht_lt : t < n := by omega
              have hs_pos' : 0 < s_t := Real.sqrt_pos.mpr (div_pos
                (by exact_mod_cast (by omega : 0 < n))
                (mul_pos (by exact_mod_cast ht1) (sub_pos.mpr (by exact_mod_cast ht_lt))))
              exact div_mul_cancel₀ _ hs_pos'.ne'
      have hM_norm : s_t * ‖M.toEuclideanLin θ‖ ≤
          √(p : ℝ) * (C_wt / √(α * (1 - α))) * √(Real.log (p : ℝ)) * ‖θ‖ := by
        have hk := norm_toEuclideanLin_le_sqrt_div_mul_sup_sparseUnitBall_left
          (p := p) (k := 1) (le_refl 1) (by omega) M v
        rw [Nat.cast_one, div_one] at hk
        have hθ_eq : θ = ‖θ‖ • v := by
          dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hθ_pos.ne', one_smul]
        have hlin : M.toEuclideanLin θ = ‖θ‖ • M.toEuclideanLin v := by
          rw [← map_smul, ← hθ_eq]
        rw [hlin, norm_smul, Real.norm_eq_abs, abs_of_pos hθ_pos]
        calc s_t * (‖θ‖ * ‖M.toEuclideanLin v‖)
            ≤ s_t * (‖θ‖ * (√(p : ℝ) * ⨆ u ∈ sparseUnitBall p 1, ⟪u, M.toEuclideanLin v⟫_ℝ)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk hθ_pos.le) hs_nn
          _ = √(p : ℝ) * ((⨆ u ∈ sparseUnitBall p 1, ⟪u, M.toEuclideanLin v⟫_ℝ) * s_t) * ‖θ‖ := by
              ring
          _ ≤ √(p : ℝ) * ((C_wt / √(α * (1 - α))) * √(Real.log (p : ℝ))) * ‖θ‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hM_sup (Real.sqrt_nonneg _)) hθ_pos.le
          _ = √(p : ℝ) * (C_wt / √(α * (1 - α))) * √(Real.log (p : ℝ)) * ‖θ‖ := by ring
      have hrest_eq : restrictVec Sᶜ (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
          sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ) =
          restrictVec Sᶜ (M.toEuclideanLin θ) := by
        ext r
        by_cases hr : r ∈ Sᶜ
        · have hθr : θ r = 0 := by
            by_contra hne
            exact Finset.mem_compl.mp hr (mem_l0Support_iff.mpr hne)
          simp only [restrictVec_apply, hr, ↓reduceIte]
          change (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z) *ᵥ θ.ofLp) r =
            (M *ᵥ θ.ofLp) r
          simp [M, Matrix.sub_mulVec, Matrix.smul_mulVec, hθr]
        · simp [hr]
      have hrest_le : s_t * ‖restrictVec Sᶜ (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
          sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ)‖ ≤
          √(p : ℝ) * (C_wt / √(α * (1 - α))) * √(Real.log (p : ℝ)) * ‖θ‖ := by
        rw [hrest_eq]
        exact (mul_le_mul_of_nonneg_left (norm_restrictVec_le Sᶜ _) hs_nn).trans hM_norm
      have hp_d_ratio : √(p : ℝ) / √(d : ℝ) ≤ √2 := by
        rw [← Real.sqrt_div (Nat.cast_nonneg p)]
        exact Real.sqrt_le_sqrt ((div_le_iff₀ hd_pos).mpr hp_le_2d)
      have hpt := h2 t ht_icc j hjSc
      have hfinal : s_t * |(((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
          sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ) j| ≤
          (5 * √2 * C_wt / √(α * (1 - α))) * Real.log (p : ℝ) * ‖θ‖ := by
        calc s_t * |(((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
              sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ) j|
            ≤ s_t * ((5 * √(Real.log (p : ℝ)) / √(d : ℝ)) *
                ‖restrictVec Sᶜ (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
                  sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ)‖) :=
              mul_le_mul_of_nonneg_left hpt hs_nn
          _ = (5 * √(Real.log (p : ℝ)) / √(d : ℝ)) *
                (s_t * ‖restrictVec Sᶜ (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
                  sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ)‖) := by ring
          _ ≤ (5 * √(Real.log (p : ℝ)) / √(d : ℝ)) *
                (√(p : ℝ) * (C_wt / √(α * (1 - α))) * √(Real.log (p : ℝ)) * ‖θ‖) :=
              mul_le_mul_of_nonneg_left hrest_le (by positivity)
          _ = 5 * (√(p : ℝ) / √(d : ℝ)) * (C_wt / √(α * (1 - α))) *
                (√(Real.log (p : ℝ)) * √(Real.log (p : ℝ))) * ‖θ‖ := by ring
          _ = 5 * (√(p : ℝ) / √(d : ℝ)) * (C_wt / √(α * (1 - α))) * Real.log (p : ℝ) * ‖θ‖ := by
              rw [Real.mul_self_sqrt hlog_nn]
          _ ≤ 5 * √2 * (C_wt / √(α * (1 - α))) * Real.log (p : ℝ) * ‖θ‖ := by
              have hfac_nn : 0 ≤ 5 * (C_wt / √(α * (1 - α))) * Real.log (p : ℝ) * ‖θ‖ := by
                positivity
              have hm := mul_le_mul_of_nonneg_right hp_d_ratio hfac_nn
              linarith
          _ = (5 * √2 * C_wt / √(α * (1 - α))) * Real.log (p : ℝ) * ‖θ‖ := by ring
      exact absurd hgt (not_lt.mpr hfinal)
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans
      ((measureReal_union_le Bad₁ Bad₂).trans (add_le_add hBad₁ hBad₂))

/-- Entrywise burn-in bound on `√(n / (t (n - t))) ((W_t^\top W_z - g(t; z) I_p) θ)_j` with
rate `√(log p) ‖θ‖`, requiring no `k ≤ p / 2` condition. -/
theorem exists_burnInGrid_gram_entrywise_error_bound {τ₀ η₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) :
    ∃ C_gram > 0, ∃ c_exp > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p z : ℕ} {α : ℝ},
        0 < α → α < 1 / 2 →
        2 ≤ p → p < n →
        η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ) →
        τ₀ * (n : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (1 - τ₀) * (n : ℝ) →
        ∀ (θ : EuclideanSpace ℝ (Fin p)),
        ∀ {X : Ω → Matrix (Fin n) (Fin p) ℝ}, HasLaw X (stdGaussianMatrix n p) μ →
        μ.real {ω | ∃ t ∈ burnInGrid n α, ∃ j : Fin p,
          (C_gram / √(α * (1 - α))) * √(Real.log (p : ℝ)) * ‖θ‖ <
            √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
              |((((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
                sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
                expectedGramScale n p z t • 1).toEuclideanLin θ) j|} ≤
          10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) := by
  obtain ⟨C_wt, hC_wt, c_exp, hc_exp, hwt⟩ :=
    exists_burnInGrid_wtWz_bilinear_badEvent_bound hτ₀ hη₀
  refine ⟨C_wt, hC_wt, c_exp, hc_exp, ?_⟩
  intro Ω _ μ n p z α hα0 hα_half hp2 hpn hη hz_lo hz_hi θ X hX
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  by_cases hθ0 : θ = 0
  · subst hθ0
    have hemp : {ω : Ω | ∃ t ∈ burnInGrid n α, ∃ j : Fin p,
        (C_wt / √(α * (1 - α))) * √(Real.log (p : ℝ)) *
          ‖(0 : EuclideanSpace ℝ (Fin p))‖ <
          √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
            |((((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
              sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
              expectedGramScale n p z t • 1).toEuclideanLin 0) j|} = ∅ := by
      ext ω; simp
    rw [hemp, measureReal_empty]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
    positivity
  · have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ0
    let v : EuclideanSpace ℝ (Fin p) := ‖θ‖⁻¹ • θ
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hθ_pos, inv_mul_cancel₀ hθ_pos.ne']
    have hsub : {ω : Ω | ∃ t ∈ burnInGrid n α, ∃ j : Fin p,
        (C_wt / √(α * (1 - α))) * √(Real.log (p : ℝ)) * ‖θ‖ <
          √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
            |((((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
              sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
              expectedGramScale n p z t • 1).toEuclideanLin θ) j|} ⊆
        {ω | ∃ t ∈ burnInGrid n α, ∃ u ∈ sparseUnitBall p 1,
          (C_wt / √(α * (1 - α))) * √(((1 : ℕ) : ℝ) * Real.log (p : ℝ)) <
            √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
              |⟪u, (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
                sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
                expectedGramScale n p z t • 1).toEuclideanLin v⟫_ℝ|} := by
      rintro ω ⟨t, ht, j, hgt⟩
      refine ⟨t, ht, EuclideanSpace.single j (1 : ℝ), single_mem_sparseUnitBall (le_refl 1) j, ?_⟩
      let M := ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
        sketchedDesign (canonicalSketch (X ω)) (X ω) z) - expectedGramScale n p z t • 1
      have hθ_eq : θ = ‖θ‖ • v := by
        dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hθ_pos.ne', one_smul]
      have hid : ⟪(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin p)),
          M.toEuclideanLin v⟫_ℝ = (M.toEuclideanLin v) j := by
        simp [PiLp.inner_apply, PiLp.single_apply]
      have hscal : (M.toEuclideanLin θ) j = ‖θ‖ * (M.toEuclideanLin v) j := by
        calc (M.toEuclideanLin θ) j
            = (M.toEuclideanLin (‖θ‖ • v)) j := by rw [← hθ_eq]
          _ = ‖θ‖ * (M.toEuclideanLin v) j := by rw [map_smul, PiLp.smul_apply, smul_eq_mul]
      rw [hid]
      have hgt' : (C_wt / √(α * (1 - α))) * √(Real.log (p : ℝ)) * ‖θ‖ <
          (√((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) * |(M.toEuclideanLin v) j|) * ‖θ‖ := by
        calc (C_wt / √(α * (1 - α))) * √(Real.log (p : ℝ)) * ‖θ‖
            < √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) * |(M.toEuclideanLin θ) j| := hgt
          _ = √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) * (‖θ‖ * |(M.toEuclideanLin v) j|) := by
              rw [hscal, abs_mul, abs_of_pos hθ_pos]
          _ = _ := by ring
      simpa only [Nat.cast_one, one_mul] using lt_of_mul_lt_mul_right hgt' hθ_pos.le
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans
      (hwt hα0 hα_half hp2 hpn (le_refl 1) (by omega) hη hz_lo hz_hi hX hv)

/-- Full entrywise burn-in bound on `|Q'_t j - θ_j γ_t|` (`cpreg.tex:1025-1038`).
Uses `√(log p) ≤ √2 log p` for `p ≥ 2` and requires no `k ≤ p / 2` hypothesis. -/
theorem exists_burnInGrid_entrywise_error_bound {τ₀ η₀ : ℝ} (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) :
    ∃ C_ent > 0, ∃ c_exp > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p z : ℕ} {α : ℝ},
        0 < α → α < 1 / 2 →
        2 ≤ p → p < n →
        Real.log (p : ℝ) ≤ α * (n : ℝ) →
        η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ) →
        τ₀ * (n : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (1 - τ₀) * (n : ℝ) →
        ∀ (β₁ β₂ : EuclideanSpace ℝ (Fin p))
          {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε : Ω → EuclideanSpace ℝ (Fin n)},
          HasLaw X (stdGaussianMatrix n p) μ →
          HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin n))) μ →
          IndepFun X ε μ →
          μ.real {ω | ∃ t ∈ burnInGrid n α, ∃ j : Fin p,
            (C_ent / √(α * (1 - α))) * max 1 ‖singleChangeDiff β₁ β₂‖ * Real.log (p : ℝ) <
              |primedStat n (sketchedDesign (canonicalSketch (X ω)) (X ω) t)
                (sketchedResponse (canonicalSketch (X ω))
                  (singleRegressionResponse (X ω) z β₁ β₂ (ε ω))) t j -
                singleChangeDiff β₁ β₂ j * cusumFactor n p z t|} ≤
            10 * Real.exp (-c_exp * (p : ℝ)) + 40 * (n : ℝ) * (p : ℝ) ^ (-6 : ℝ) +
              3 * (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) := by
  obtain ⟨C_gram, hC_gram, c_exp, hc_exp, hgram⟩ :=
    exists_burnInGrid_gram_entrywise_error_bound hτ₀ hη₀
  refine ⟨√2 * (C_gram + 24), by positivity, c_exp, hc_exp, ?_⟩
  intro Ω _ μ n p z α hα0 hα_half hp2 hpn hlog_an hη hz_lo hz_hi β₁ β₂ X ε hX hε hind
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  let θ := singleChangeDiff β₁ β₂
  let NullPos : Set Ω := {ω | ¬ ((X ω)ᵀ * X ω).PosDef}
  have hNull : μ.real NullPos = 0 := by
    have hae := ae_posDef_gram_stdGaussianMatrix hpn.le hX
    have h0 : μ NullPos = 0 := by rwa [ae_iff] at hae
    simp [Measure.real, h0]
  let BadG : Set Ω := {ω | ∃ t ∈ burnInGrid n α, ∃ j : Fin p,
    (C_gram / √(α * (1 - α))) * √(Real.log (p : ℝ)) * ‖θ‖ <
      √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
        |((((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
          sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
          expectedGramScale n p z t • 1).toEuclideanLin θ) j|}
  let BadN : Set Ω := {ω | ∃ t ∈ burnInGrid n α, ∃ j : Fin p,
    (24 / √(α * (1 - α))) * √(Real.log (p : ℝ)) <
      √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
        |((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
          ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))) j|}
  have hBadG := hgram hα0 hα_half hp2 hpn hη hz_lo hz_hi θ hX
  have hBadN := measureReal_burnInGrid_sketchedNoise_linf_ge_le hp2 hpn hα0 hα_half hlog_an hX hε
    hind
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_rpow : (p : ℝ) * (p : ℝ) ^ (-5 : ℝ) = (p : ℝ) ^ (-4 : ℝ) := by
    have hp5 : (p : ℝ) ^ (-5 : ℝ) = ((p : ℝ) ^ 5)⁻¹ := by
      rw [show (-5 : ℝ) = -((5 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp_pos.le, Real.rpow_natCast]
    have hp4 : (p : ℝ) ^ (-4 : ℝ) = ((p : ℝ) ^ 4)⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp_pos.le, Real.rpow_natCast]
    rw [hp5, hp4]; field_simp [hp_pos.ne']
  have hBadN' : μ.real BadN ≤ 3 * (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) := by
    calc μ.real BadN
        ≤ 3 * (n : ℝ) * (p : ℝ) * (p : ℝ) ^ (-5 : ℝ) := hBadN
      _ = 3 * (n : ℝ) * ((p : ℝ) * (p : ℝ) ^ (-5 : ℝ)) := by ring
      _ = 3 * (n : ℝ) * (p : ℝ) ^ (-4 : ℝ) := by rw [hp_rpow]
  have hsub : {ω : Ω | ∃ t ∈ burnInGrid n α, ∃ j : Fin p,
      (√2 * (C_gram + 24) / √(α * (1 - α))) * max 1 ‖θ‖ * Real.log (p : ℝ) <
        |primedStat n (sketchedDesign (canonicalSketch (X ω)) (X ω) t)
          (sketchedResponse (canonicalSketch (X ω))
            (singleRegressionResponse (X ω) z β₁ β₂ (ε ω))) t j -
          θ j * cusumFactor n p z t|} ⊆
      NullPos ∪ (BadG ∪ BadN) := by
    intro ω hω
    by_cases hpos : ((X ω)ᵀ * X ω).PosDef
    · by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      obtain ⟨_, h1, h2⟩ := hnot
      simp only [BadG, Set.mem_ofPred_eq] at h1
      simp only [BadN, Set.mem_ofPred_eq] at h2
      push Not at h1 h2
      obtain ⟨t, ht, j, hgt⟩ := hω
      obtain ⟨ht1, htn⟩ := (mem_burnInGrid_iff.mp ht).1
      let s_t : ℝ := √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ))))
      have hs_nn : 0 ≤ s_t := Real.sqrt_nonneg _
      have hdecomp : primedStat n (sketchedDesign (canonicalSketch (X ω)) (X ω) t)
          (sketchedResponse (canonicalSketch (X ω))
            (singleRegressionResponse (X ω) z β₁ β₂ (ε ω))) t -
          cusumFactor n p z t • θ =
          s_t • ((((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
            expectedGramScale n p z t • 1).toEuclideanLin θ) +
          s_t • ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
            ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))) := by
        rw [primedStat_singleRegressionResponse_eq hpos z β₁ β₂ (ε ω) t,
          cusumFactor_eq_expectedGramScale_mul_sqrt ht1 htn (by omega)]
        ext r
        change (s_t * (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
          sketchedDesign (canonicalSketch (X ω)) (X ω) z) *ᵥ θ.ofLp) r +
          s_t * ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
            ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))) r) -
          (expectedGramScale n p z t * s_t) * θ r =
          s_t * ((((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z -
            expectedGramScale n p z t • 1) *ᵥ θ.ofLp) r) +
          s_t * ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
            ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))) r
        simp [Matrix.sub_mulVec, Matrix.smul_mulVec]; ring
      have hentry_eq : primedStat n (sketchedDesign (canonicalSketch (X ω)) (X ω) t)
          (sketchedResponse (canonicalSketch (X ω))
            (singleRegressionResponse (X ω) z β₁ β₂ (ε ω))) t j -
          θ j * cusumFactor n p z t =
          s_t * ((((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
            expectedGramScale n p z t • 1).toEuclideanLin θ) j +
          s_t * ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
            ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))) j := by
        have h := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp) hdecomp) j
        simpa [mul_comm] using h
      have hα_prod_pos : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
      have htri : |primedStat n (sketchedDesign (canonicalSketch (X ω)) (X ω) t)
          (sketchedResponse (canonicalSketch (X ω))
            (singleRegressionResponse (X ω) z β₁ β₂ (ε ω))) t j -
          θ j * cusumFactor n p z t| ≤
          ((C_gram + 24) / √(α * (1 - α))) * max 1 ‖θ‖ * √(Real.log (p : ℝ)) := by
        rw [hentry_eq]
        have h1' : |s_t * ((((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z) -
            expectedGramScale n p z t • 1).toEuclideanLin θ) j| ≤
            (C_gram / √(α * (1 - α))) * √(Real.log (p : ℝ)) * ‖θ‖ := by
          rw [abs_mul, abs_of_nonneg hs_nn]; exact h1 t ht j
        have h2' : |s_t * ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
            ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))) j| ≤
            (24 / √(α * (1 - α))) * √(Real.log (p : ℝ)) := by
          rw [abs_mul, abs_of_nonneg hs_nn]; exact h2 t ht j
        have hlog_nn : 0 ≤ √(Real.log (p : ℝ)) := Real.sqrt_nonneg _
        have hθ_le : ‖θ‖ ≤ max 1 ‖θ‖ := le_max_right 1 ‖θ‖
        have h1_le : (1 : ℝ) ≤ max 1 ‖θ‖ := le_max_left 1 ‖θ‖
        have hG_le : (C_gram / √(α * (1 - α))) * √(Real.log (p : ℝ)) * ‖θ‖ ≤
            (C_gram / √(α * (1 - α))) * max 1 ‖θ‖ * √(Real.log (p : ℝ)) := by
          have hc : 0 ≤ (C_gram / √(α * (1 - α))) * √(Real.log (p : ℝ)) := by positivity
          calc (C_gram / √(α * (1 - α))) * √(Real.log (p : ℝ)) * ‖θ‖
              ≤ (C_gram / √(α * (1 - α))) * √(Real.log (p : ℝ)) * max 1 ‖θ‖ :=
                mul_le_mul_of_nonneg_left hθ_le hc
            _ = _ := by ring
        have hN_le : (24 / √(α * (1 - α))) * √(Real.log (p : ℝ)) ≤
            (24 / √(α * (1 - α))) * max 1 ‖θ‖ * √(Real.log (p : ℝ)) := by
          have hc : 0 ≤ (24 / √(α * (1 - α))) * √(Real.log (p : ℝ)) := by positivity
          calc (24 / √(α * (1 - α))) * √(Real.log (p : ℝ))
              = (24 / √(α * (1 - α))) * √(Real.log (p : ℝ)) * 1 := (mul_one _).symm
            _ ≤ (24 / √(α * (1 - α))) * √(Real.log (p : ℝ)) * max 1 ‖θ‖ :=
                mul_le_mul_of_nonneg_left h1_le hc
            _ = _ := by ring
        calc |s_t * _ + s_t * _|
            ≤ |s_t * _| + |s_t * _| := abs_add_le _ _
          _ ≤ (C_gram / √(α * (1 - α))) * √(Real.log (p : ℝ)) * ‖θ‖ +
              (24 / √(α * (1 - α))) * √(Real.log (p : ℝ)) := add_le_add h1' h2'
          _ ≤ (C_gram / √(α * (1 - α))) * max 1 ‖θ‖ * √(Real.log (p : ℝ)) +
              (24 / √(α * (1 - α))) * max 1 ‖θ‖ * √(Real.log (p : ℝ)) := add_le_add hG_le hN_le
          _ = ((C_gram + 24) / √(α * (1 - α))) * max 1 ‖θ‖ * √(Real.log (p : ℝ)) := by ring
      have hlog_step : ((C_gram + 24) / √(α * (1 - α))) * max 1 ‖θ‖ * √(Real.log (p : ℝ)) ≤
          (√2 * (C_gram + 24) / √(α * (1 - α))) * max 1 ‖θ‖ * Real.log (p : ℝ) := by
        have hc_nn : 0 ≤ ((C_gram + 24) / √(α * (1 - α))) * max 1 ‖θ‖ := by positivity
        calc ((C_gram + 24) / √(α * (1 - α))) * max 1 ‖θ‖ * √(Real.log (p : ℝ))
            ≤ ((C_gram + 24) / √(α * (1 - α))) * max 1 ‖θ‖ * (√2 * Real.log (p : ℝ)) :=
              mul_le_mul_of_nonneg_left (sqrt_log_le_sqrt_two_mul_log hp2) hc_nn
          _ = _ := by ring
      exact absurd hgt (not_lt.mpr (htri.trans hlog_step))
    · exact Or.inl hpos
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    (((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _))).trans
      (by linarith))

/-! ### 2. Subset CUSUM Peak-Perturbation Localization Reduction -/

/-- **Subset CUSUM peak-perturbation reduction**: if the global maximizer `argmaxFinset G` over
`G ⊆ [1, n - 1]` cannot leave an interior grid `G₀ ⊆ G` because off-`G₀` scores are strictly
smaller than `|⟪vHat, f z⟫|`, then the global argmax obeys the same CUSUM localization bound as
on `G₀` (`cpreg.tex:1069-1084, 1126-1131`). -/
theorem abs_argmaxFinset_sub_le_of_subset_cusum_perturbation {n p z : ℕ} {G₀ G : Finset ℕ}
    (hG₀_sub : G₀ ⊆ G) (hzG₀ : z ∈ G₀) (hG_sub : G ⊆ Finset.Icc 1 (n - 1)) (hp : p < n)
    {θ vHat : EuclideanSpace ℝ (Fin p)} (hθ : θ ≠ 0) (hv : ‖vHat‖ = 1)
    (hsin : sinAngle vHat θ ≤ 1 / 2) {f : ℕ → EuclideanSpace ℝ (Fin p)} {E : ℝ}
    (hf : ∀ t ∈ G₀, |⟪vHat, f t - cusumFactor n p z t • θ⟫_ℝ| ≤ E)
    (hoff : ∀ t ∈ G \ G₀, |⟪vHat, f t⟫_ℝ| < |⟪vHat, f z⟫_ℝ|) :
    |(argmaxFinset G (fun t ↦ |⟪vHat, f t⟫_ℝ|) : ℝ) - (z : ℝ)| / (n : ℝ) ≤
      (2 * E) / ((((n : ℝ) - (p : ℝ)) / (n : ℝ)) *
        min ((z : ℝ) / (n : ℝ)) (((n : ℝ) - (z : ℝ)) / (n : ℝ)) * √(n : ℝ) * ‖θ‖) := by
  let zHat := argmaxFinset G (fun t ↦ |⟪vHat, f t⟫_ℝ|)
  obtain ⟨hzHatG, hmax⟩ := argmaxFinset_mem_and_ge ⟨z, hG₀_sub hzG₀⟩ (fun t ↦ |⟪vHat, f t⟫_ℝ|)
  have hzHatG₀ : zHat ∈ G₀ := by
    by_contra hnot
    have hlt := hoff zHat (Finset.mem_sdiff.mpr ⟨hzHatG, hnot⟩)
    exact absurd (hmax z (hG₀_sub hzG₀)) (not_le.mpr hlt)
  obtain ⟨hz1, hzn⟩ := Finset.mem_Icc.mp (hG_sub (hG₀_sub hzG₀))
  obtain ⟨hzHat1, hzHatn⟩ := Finset.mem_Icc.mp (hG_sub hzHatG)
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  have hzn_lt : z < n := by omega
  have hnz_pos : (0 : ℝ) < (n : ℝ) - z := sub_pos.mpr (by exact_mod_cast hzn_lt)
  have hz_pos : (0 : ℝ) < z := by exact_mod_cast hz1
  have hn_pos : (0 : ℝ) < n := by linarith
  have hnp_pos : (0 : ℝ) < (n : ℝ) - p := sub_pos.mpr (by exact_mod_cast hp)
  let w := if 0 ≤ ⟪vHat, θ⟫_ℝ then vHat else -vHat
  have hw_unit : ‖w‖ = 1 := by dsimp [w]; split_ifs <;> simp [hv]
  have hw_inner_nn : 0 ≤ ⟪w, θ⟫_ℝ := by
    dsimp [w]; split_ifs with h
    · exact h
    · rw [inner_neg_left]; linarith
  have hw_sin : sinAngle w θ = sinAngle vHat θ := by
    dsimp [w]; split_ifs
    · rfl
    · rw [sinAngle_def, sinAngle_def, inner_neg_left, norm_neg, neg_div, neg_sq]
  have hw_abs : ∀ u : EuclideanSpace ℝ (Fin p), |⟪w, u⟫_ℝ| = |⟪vHat, u⟫_ℝ| := fun u ↦ by
    dsimp [w]; split_ifs <;> simp [inner_neg_left]
  have hcos_ge : (1 / 2 : ℝ) * ‖θ‖ ≤ ⟪w, θ⟫_ℝ := by
    have hsq := (sq_le_sq₀ (norm_nonneg _) zero_le_one).mpr
      ((norm_sub_unit_le_two_mul_sinAngle_of_inner_nonneg hw_unit hθ hw_inner_nn).trans
        (by rw [hw_sin]; linarith : 2 * sinAngle w θ ≤ 1))
    rw [norm_sub_sq_real, hw_unit, show ‖‖θ‖⁻¹ • θ‖ = 1 by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hθ_pos, inv_mul_cancel₀ hθ_pos.ne'],
      real_inner_smul_right] at hsq
    exact (le_div_iff₀ hθ_pos).mp (by
      rw [show ⟪w, θ⟫_ℝ / ‖θ‖ = ‖θ‖⁻¹ * ⟪w, θ⟫_ℝ by ring]; dsimp [w] at *; linarith)
  have hfz : cusumFactor n p z z * ⟪w, θ⟫_ℝ - E ≤ |⟪w, f z⟫_ℝ| := by
    have h1 : |⟪w, f z - cusumFactor n p z z • θ⟫_ℝ| ≤ E := by
      rw [hw_abs]; exact hf z hzG₀
    rw [inner_sub_right, real_inner_smul_right] at h1
    linarith [(abs_le.mp h1).1, le_abs_self ⟪w, f z⟫_ℝ]
  have hfzHat : |⟪w, f zHat⟫_ℝ| ≤ cusumFactor n p z zHat * ⟪w, θ⟫_ℝ + E := by
    have h1 : |⟪w, f zHat - cusumFactor n p z zHat • θ⟫_ℝ| ≤ E := by
      rw [hw_abs]; exact hf zHat hzHatG₀
    have hγ0 : 0 ≤ cusumFactor n p z zHat := by
      have hnp : (0 : ℝ) ≤ (n : ℝ) - p := sub_nonneg.mpr (by exact_mod_cast hp.le)
      have hnz : (0 : ℝ) ≤ (n : ℝ) - z := sub_nonneg.mpr (by exact_mod_cast hzn_lt.le)
      rw [cusumFactor_def]
      split_ifs <;> positivity
    have hγ_nn := mul_nonneg hγ0 hw_inner_nn
    rw [show ⟪w, f zHat⟫_ℝ = ⟪w, f zHat - cusumFactor n p z zHat • θ⟫_ℝ +
      cusumFactor n p z zHat * ⟪w, θ⟫_ℝ by rw [inner_sub_right, real_inner_smul_right]; ring]
    exact (abs_add_le _ _).trans (by rw [abs_of_nonneg hγ_nn]; linarith)
  have hmax_w : |⟪w, f z⟫_ℝ| ≤ |⟪w, f zHat⟫_ℝ| := by
    rw [hw_abs, hw_abs]; exact hmax z (hG₀_sub hzG₀)
  have hγ_sub_nn := sub_nonneg.mpr (cusumFactor_le_at_changepoint hz1 hzn_lt hp.le hzHat1 hzHatn)
  have hdiff_θ : (cusumFactor n p z z - cusumFactor n p z zHat) * ‖θ‖ ≤ 4 * E := by
    linarith [mul_le_mul_of_nonneg_left hcos_ge hγ_sub_nn]
  have hcomb := (mul_le_mul_of_nonneg_right
    (cusumFactor_sub_ge (z := z) (t := zHat) hp.le hz1 hzn hzHat1 hzHatn) hθ_pos.le).trans hdiff_θ
  let D : ℝ := (((n : ℝ) - p) / n) * min ((z : ℝ) / n) (((n : ℝ) - z) / n) * √(n : ℝ) * ‖θ‖
  rw [le_div_iff₀ (by positivity)]
  linarith [show (|(zHat : ℝ) - z| / n) * D = (((n : ℝ) - p) / n) *
    min ((z : ℝ) / n) (((n : ℝ) - z) / n) * (|(zHat : ℝ) - z| / √(n : ℝ)) * ‖θ‖ by
      dsimp [D]; field_simp [(Real.sqrt_pos.mpr hn_pos).ne', hn_pos.ne']
      rw [Real.sq_sqrt hn_pos.le]]

end Papers.arxiv_2208_06326

end
