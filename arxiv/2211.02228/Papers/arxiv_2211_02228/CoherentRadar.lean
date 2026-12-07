module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinan Hu, Quanyan Zhu, "Quantum
   Man-in-the-middle Attacks: a Game-theoretic Approach with Applications to Radars",
   arXiv:2211.02228 (v2), https://arxiv.org/abs/2211.02228. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_02228.CoherentGeometry

/-!
# Coherent-State Non-Orthogonal Quantum Radar Model and Stackelberg Benchmark

This module complements the orthonormal three-mode Fock specialization in
`Papers.arxiv_2211_02228.DetectionLimitsAndRadar` by formalizing the non-orthogonal coherent-state
quantum radar model and Stackelberg benchmark of Section 3 of Yinan Hu and Quanyan Zhu,
*Quantum Man-in-the-middle Attacks: a Game-theoretic Approach with Applications to Radars*
(`arXiv:2211.02228v2`, `MAIN_ICASSP_PAPER.tex:352-390`), built atop the arbitrary-state ensembles
and isometric three-mode coherent embedding in `Papers.arxiv_2211_02228.CoherentGeometry`:

1. **Coherent-state quantum radar densities**: `coherentRadarH0` and `coherentRadarH1` instantiate
   `radarStateH0` and `radarStateH1` on `coherentMode0`, `coherentMode1`, `coherentMode2` in
   `Matrix (Fin 3) (Fin 3) 𝕜`, proving density-matrix validity and strict positive definiteness
   (`posDef_coherentRadarH1`) for all `x, N_B ∈ (0, 1)` and pairwise distinct amplitudes
   `α₀, αₖ, αₗ`.
2. **Genuine quantum non-commutativity and strict rate separation**:
   - Unlike the orthogonal Fock limit, `coherentRadarH1` and `coherentRadarH0` do not commute
     (`not_commute_coherentRadarH1_H0`), and `coherentRadarH1` does not commute with the Helstrom
     optimal projection `helstromProjection ρ₁ ρ₀ τ` when `1 - x ≤ τ`
     (`not_commute_coherentRadarH1_helstromProjection`).
   - Both counterfactual false-alarm and detection rates are strictly non-trivial
     (`0 < P_F < P_D < 1` at `τ = 1`), and the optimal attacker strictly degrades detection
     (`genuineDetectionRate_lt_detectionRate_coherentRadar`: `P̄_D(Π₁*) < P_D(Π₁*)`).
3. **Coherent-state Stackelberg benchmark and high-separation Fock limit**:
   - Instantiating `N_B = 2 / 5`, `x = 9 / 10`, `c₀ = c₁ = 1 / 2`, and coherent mean photon
     numbers `0, k = 1, l = 2` (amplitudes `0, 1, √2`) defines `coherentRadarBenchmarkGame`, with
     strict two-sided bounds `P_D exp (-lam⁻¹) ≤ P̄_D < P_D` and full Kraus-realized Stackelberg
     equilibrium `exists_kraus_equilibrium_coherentRadarBenchmarkGame`.
   - As amplitude separation scales `R → +∞`, `coherentRadarH0` and `coherentRadarH1` converge
     entrywise to the orthonormal Fock limits `radarDensityH0` and `radarDensityH1`
     (`tendsto_coherentRadarH0_atTop`, `tendsto_coherentRadarH1_atTop`).

## Main declarations

- `Papers.arxiv_2211_02228.coherentRadarH0`, `Papers.arxiv_2211_02228.coherentRadarH1`,
  `Papers.arxiv_2211_02228.isDensityMatrix_coherentRadarH0`,
  `Papers.arxiv_2211_02228.isDensityMatrix_coherentRadarH1`,
  `Papers.arxiv_2211_02228.posDef_coherentRadarH1`
- `Papers.arxiv_2211_02228.not_commute_coherentRadarH1_H0`,
  `Papers.arxiv_2211_02228.helstromProjection_coherentRadar_ne_zero`,
  `Papers.arxiv_2211_02228.helstromProjection_coherentRadar_ne_one`,
  `Papers.arxiv_2211_02228.falseAlarmRate_coherentRadar_pos`,
  `Papers.arxiv_2211_02228.detectionRate_coherentRadar_pos`,
  `Papers.arxiv_2211_02228.falseAlarmRate_lt_detectionRate_coherentRadar`,
  `Papers.arxiv_2211_02228.detectionRate_coherentRadar_lt_one`,
  `Papers.arxiv_2211_02228.not_commute_coherentRadarH1_helstromProjection`,
  `Papers.arxiv_2211_02228.genuineDetectionRate_lt_detectionRate_coherentRadar`
- `Papers.arxiv_2211_02228.coherentRadarGame`,
  `Papers.arxiv_2211_02228.coherentRadarBenchmarkGame`,
  `Papers.arxiv_2211_02228.posDef_coherentRadarBenchmarkGame`,
  `Papers.arxiv_2211_02228.not_commute_coherentRadarBenchmarkGame`,
  `Papers.arxiv_2211_02228.falseAlarmRate_coherentRadarBenchmarkGame_pos`,
  `Papers.arxiv_2211_02228.falseAlarmRate_lt_detectionRate_coherentRadarBenchmarkGame`,
  `Papers.arxiv_2211_02228.genuineDetectionRate_strict_bounds_coherentRadarBenchmarkGame`,
  `Papers.arxiv_2211_02228.exists_kraus_equilibrium_coherentRadarBenchmarkGame`,
  `Papers.arxiv_2211_02228.tendsto_coherentRadarH0_atTop`,
  `Papers.arxiv_2211_02228.tendsto_coherentRadarH1_atTop`

## Source correspondence

- `MAIN_ICASSP_PAPER.tex`, Section 3 (`sec:quantum_radar`):
  - Coherent-state / mean-number representation and Eq. (13) (lines 354–368):
    `coherentRadarH0`, `coherentRadarH1`, `not_commute_coherentRadarH1_H0`,
    `not_commute_coherentRadarH1_helstromProjection`.
  - Benchmark parameters `N_B = 0.4, k = 1, l = 2, x = 0.9, τ = 1` and Figures 2–3
    (lines 377–390): `coherentRadarGame`, `coherentRadarBenchmarkGame`,
    `falseAlarmRate_coherentRadarBenchmarkGame_pos`,
    `falseAlarmRate_lt_detectionRate_coherentRadarBenchmarkGame`,
    `genuineDetectionRate_strict_bounds_coherentRadarBenchmarkGame`,
    `exists_kraus_equilibrium_coherentRadarBenchmarkGame`.
-/

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Topology

namespace Papers.arxiv_2211_02228

/-! ### Section 1: Non-Orthogonal Coherent-State Quantum Radar Densities and Properties -/

section CoherentRadarProperties

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma re_dotProduct_spectralDensity_mulVec {n : Type*} [Fintype n] (r : n → ℝ)
    (ψ : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)) (w : n → 𝕜) :
    RCLike.re (star w ⬝ᵥ (spectralDensity r ψ *ᵥ w)) =
      ∑ i : n, r i * ‖⟪ψ i, WithLp.toLp 2 w⟫_𝕜‖ ^ 2 := by
  simp only [spectralDensity_def, Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum,
    dotProduct_smul, dotProduct_ketBra_mulVec, RCLike.real_smul_eq_coe_mul, map_sum,
    RCLike.re_ofReal_mul, RCLike.ofReal_re]

private lemma posPartTrace_eq_sum_max_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Matrix.posPartTrace A = ∑ i : n, max (hA.eigenvalues i) 0 := by
  rw [Matrix.posPartTrace_eq_re_trace_cfc]
  conv_lhs => rw [IsHermitian.eq_spectralDensity hA, cfc_spectralDensity]
  rw [spectralDensity_def, Matrix.trace_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.trace_smul, Matrix.trace_ketBra, hA.eigenvectorBasis.orthonormal.1, one_pow,
    RCLike.ofReal_one, Function.comp_apply, RCLike.real_smul_eq_coe_mul, mul_one, RCLike.ofReal_re]

private lemma re_toLp_radarStateH0_quadratic {N_B : ℝ} (v₀ vₖ u : EuclideanSpace 𝕜 (Fin 3)) :
    RCLike.re (star u.ofLp ⬝ᵥ (radarStateH0 N_B v₀ vₖ *ᵥ u.ofLp)) =
      (1 - N_B) * ‖⟪v₀, u⟫_𝕜‖ ^ 2 + N_B * ‖⟪vₖ, u⟫_𝕜‖ ^ 2 := by
  simp only [radarStateH0_def, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_ketBra_mulVec, RCLike.real_smul_eq_coe_mul, map_add,
    RCLike.re_ofReal_mul, RCLike.ofReal_re, WithLp.toLp_ofLp]

private lemma toEuclideanLin_ketBra_apply (v w : EuclideanSpace 𝕜 (Fin 3)) :
    Matrix.toEuclideanLin (Matrix.ketBra v) w = ⟪v, w⟫_𝕜 • v := by
  ext a
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.ketBra_apply, PiLp.smul_apply,
    smul_eq_mul, EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

private lemma toEuclideanLin_mul_apply (A B : Matrix (Fin 3) (Fin 3) 𝕜)
    (x : EuclideanSpace 𝕜 (Fin 3)) :
    Matrix.toEuclideanLin (A * B) x =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_of_isHermitian {P : Matrix (Fin 3) (Fin 3) 𝕜}
    (hP : P.IsHermitian) (x y : EuclideanSpace 𝕜 (Fin 3)) :
    ⟪Matrix.toEuclideanLin P x, y⟫_𝕜 = ⟪x, Matrix.toEuclideanLin P y⟫_𝕜 := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, star_sum, star_mul']
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hji : star (P i j) = P j i := hP.apply j i
  rw [hji]
  ring

private lemma exists_pos_eigenvalue_of_helstromProjection_ne_zero
    {ρ₁ ρ₀ : Matrix (Fin 3) (Fin 3) 𝕜} {τ : ℝ}
    (hΔ : (ρ₁ - τ • ρ₀).IsHermitian) (hP_ne : helstromProjection ρ₁ ρ₀ τ ≠ 0) :
    ∃ j : Fin 3, 0 < hΔ.eigenvalues j := by
  by_contra hno
  push Not at hno
  apply hP_ne
  rw [helstromProjection_eq_sum_ketBra hΔ]
  exact Finset.sum_eq_zero fun j hj ↦
    False.elim ((not_lt.mpr (hno j)) (Finset.mem_filter.mp hj).2)

/-- Null-hypothesis coherent-state quantum radar density matrix
`ρ₀ = (1 - N_B) |v₀⟩⟨v₀| + N_B |vₖ⟩⟨vₖ|` in `Matrix (Fin 3) (Fin 3) 𝕜`. -/
def coherentRadarH0 (N_B α₀ αₖ : ℝ) : Matrix (Fin 3) (Fin 3) 𝕜 :=
  radarStateH0 N_B coherentMode0 (coherentMode1 α₀ αₖ)

theorem coherentRadarH0_def (N_B α₀ αₖ : ℝ) :
    coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ =
      radarStateH0 N_B coherentMode0 (coherentMode1 α₀ αₖ) := by rfl

/-- Alternative-hypothesis coherent-state quantum radar density matrix
`ρ₁ = (1 - x) ρ₀ + x |vₗ⟩⟨vₗ|` in `Matrix (Fin 3) (Fin 3) 𝕜`. -/
def coherentRadarH1 (x N_B α₀ αₖ αₗ : ℝ) : Matrix (Fin 3) (Fin 3) 𝕜 :=
  radarStateH1 x N_B coherentMode0 (coherentMode1 α₀ αₖ) (coherentMode2 α₀ αₖ αₗ)

theorem coherentRadarH1_def (x N_B α₀ αₖ αₗ : ℝ) :
    coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ =
      radarStateH1 x N_B coherentMode0 (coherentMode1 α₀ αₖ) (coherentMode2 α₀ αₖ αₗ) := by rfl

/-- For `N_B ∈ [0, 1]`, `coherentRadarH0 N_B α₀ αₖ` is a valid density matrix. -/
theorem isDensityMatrix_coherentRadarH0 {N_B : ℝ} (hNB : N_B ∈ Set.Icc (0 : ℝ) 1)
    (α₀ αₖ : ℝ) : (coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ).IsDensityMatrix :=
  isDensityMatrix_radarStateH0 hNB norm_coherentMode0 (norm_coherentMode1 α₀ αₖ)

/-- For `x, N_B ∈ [0, 1]`, `coherentRadarH1 x N_B α₀ αₖ αₗ` is a valid density matrix. -/
theorem isDensityMatrix_coherentRadarH1 {x N_B : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hNB : N_B ∈ Set.Icc (0 : ℝ) 1) (α₀ αₖ αₗ : ℝ) :
    (coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ).IsDensityMatrix :=
  isDensityMatrix_radarStateH1 hx hNB norm_coherentMode0 (norm_coherentMode1 α₀ αₖ)
    (norm_coherentMode2 α₀ αₖ αₗ)

/-- For `x, N_B ∈ (0, 1)` and pairwise distinct coherent amplitudes `α₀, αₖ, αₗ`,
`coherentRadarH1` is strictly positive definite. -/
theorem posDef_coherentRadarH1 {x N_B α₀ αₖ αₗ : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1)
    (h0k : α₀ ≠ αₖ) (h0l : α₀ ≠ αₗ) (hkl : αₖ ≠ αₗ) :
    (coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ).PosDef :=
  posDef_radarStateH1 hx hNB (coherentModes_span h0k h0l hkl)

private lemma re_quadratic_coherentRadar_sub_le_zero {x N_B τ α₀ αₖ αₗ : ℝ}
    (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1) (hτ : 1 - x ≤ τ) (u : EuclideanSpace 𝕜 (Fin 3))
    (hperp : ⟪coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ, u⟫_𝕜 = 0) :
    RCLike.re (star u.ofLp ⬝ᵥ
      ((coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ -
        τ • coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ) *ᵥ u.ofLp)) ≤ 0 := by
  have hsub_eq : coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ -
        τ • coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ =
      (1 - x - τ) • coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ +
        x • Matrix.ketBra (coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ) := by
    simp only [coherentRadarH1_def, radarStateH1_def, coherentRadarH0_def]
    ext a b
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
    push_cast
    ring
  rw [hsub_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, dotProduct_smul, dotProduct_ketBra_mulVec, WithLp.toLp_ofLp, hperp, norm_zero,
    zero_pow two_ne_zero, RCLike.ofReal_zero, smul_zero, add_zero, RCLike.real_smul_eq_coe_mul,
    RCLike.re_ofReal_mul, coherentRadarH0_def, re_toLp_radarStateH0_quadratic]
  refine mul_nonpos_of_nonpos_of_nonneg (by linarith) ?_
  exact add_nonneg (mul_nonneg (sub_pos.mpr hNB.2).le (sq_nonneg _))
    (mul_nonneg hNB.1.le (sq_nonneg _))

private lemma coherentRadarH0_row2 (N_B α₀ αₖ : ℝ) (j : Fin 3) :
    coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ 2 j = 0 := by
  simp [coherentRadarH0_def, radarStateH0_def, Matrix.ketBra_apply]

private lemma coherentRadarH0_col2 (N_B α₀ αₖ : ℝ) (i : Fin 3) :
    coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ i 2 = 0 := by
  simp [coherentRadarH0_def, radarStateH0_def, Matrix.ketBra_apply]

private lemma ketBra_coherentMode2_mul_H0_entry20 {N_B α₀ αₖ αₗ : ℝ}
    (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1) (h0k : α₀ ≠ αₖ) (h0l : α₀ ≠ αₗ) (hkl : αₖ ≠ αₗ) :
    0 < RCLike.re
      ((Matrix.ketBra (coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ) *
        coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ) 2 0) := by
  have hc2_pos : 0 < RCLike.re ((coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ).ofLp 2) :=
    coherentMode2_coord2_pos h0k h0l hkl
  have hcoord2 : (coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ).ofLp 2 =
      ((RCLike.re ((coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ).ofLp 2) : ℝ) : 𝕜) := by
    simp
  have hinner12 : coherentOverlap α₀ αₖ * coherentOverlap α₀ αₗ +
      Real.sqrt (1 - (coherentOverlap α₀ αₖ) ^ 2) * coherentMode2Coord1 α₀ αₖ αₗ =
      coherentOverlap αₖ αₗ := by
    have h := congrArg RCLike.re (inner_coherentMode1_coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ)
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three, Pi.star_apply,
      mul_comm] using h
  have hEntry : (Matrix.ketBra (coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ) *
      coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ) 2 0 =
      ((RCLike.re ((coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ).ofLp 2) *
        ((1 - N_B) * coherentOverlap α₀ αₗ +
          N_B * coherentOverlap αₖ αₗ * coherentOverlap α₀ αₖ) : ℝ) : 𝕜) := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.ketBra_apply, coherentRadarH0_def, radarStateH0_def, Matrix.add_apply,
      Matrix.smul_apply, RCLike.real_smul_eq_coe_mul, coherentMode0_apply, coherentMode1_apply_zero,
      coherentMode1_apply_one, coherentMode1_apply_two, coherentMode2_apply_zero,
      coherentMode2_apply_one, Fin.isValue, Fin.reduceEq, ↓reduceIte, RCLike.star_def,
      map_one, mul_zero, zero_mul, add_zero, zero_add, mul_one, RCLike.conj_ofReal]
    rw [hcoord2]
    set c2 : ℝ := RCLike.re ((coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ).ofLp 2)
    have hcoeff : ((c2 : 𝕜) * (coherentOverlap α₀ αₗ : 𝕜) *
        (((1 - N_B : ℝ) : 𝕜) + (N_B : 𝕜) *
          ((coherentOverlap α₀ αₖ : 𝕜) * (coherentOverlap α₀ αₖ : 𝕜))) +
        (c2 : 𝕜) * (coherentMode2Coord1 α₀ αₖ αₗ : 𝕜) *
          ((N_B : 𝕜) * ((Real.sqrt (1 - (coherentOverlap α₀ αₖ) ^ 2) : 𝕜) *
            (coherentOverlap α₀ αₖ : 𝕜)))) =
        (c2 : 𝕜) * (((1 - N_B : ℝ) : 𝕜) * (coherentOverlap α₀ αₗ : 𝕜) +
          (N_B : 𝕜) * ((coherentOverlap α₀ αₖ : 𝕜) * (coherentOverlap α₀ αₗ : 𝕜) +
            (Real.sqrt (1 - (coherentOverlap α₀ αₖ) ^ 2) : 𝕜) *
              (coherentMode2Coord1 α₀ αₖ αₗ : 𝕜)) * (coherentOverlap α₀ αₖ : 𝕜)) := by
      ring
    rw [hcoeff]
    have hreal : ((coherentOverlap α₀ αₖ : 𝕜) * (coherentOverlap α₀ αₗ : 𝕜) +
          (Real.sqrt (1 - (coherentOverlap α₀ αₖ) ^ 2) : 𝕜) *
            (coherentMode2Coord1 α₀ αₖ αₗ : 𝕜)) =
        (coherentOverlap αₖ αₗ : 𝕜) := by
      rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, ← RCLike.ofReal_add, hinner12]
    rw [hreal]
    push_cast
    ring
  rw [hEntry, RCLike.ofReal_re]
  refine mul_pos hc2_pos (add_pos ?_ ?_)
  · exact mul_pos (sub_pos.mpr hNB.2) (coherentOverlap_pos _ _)
  · exact mul_pos (mul_pos hNB.1 (coherentOverlap_pos _ _)) (coherentOverlap_pos _ _)

private lemma not_commute_ketBra_coherentMode2_H0 {N_B α₀ αₖ αₗ : ℝ}
    (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1) (h0k : α₀ ≠ αₖ) (h0l : α₀ ≠ αₗ) (hkl : αₖ ≠ αₗ) :
    Matrix.ketBra (coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ) * coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ ≠
      coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ *
        Matrix.ketBra (coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ) := by
  intro hcomm
  have h20 := congrArg (fun M : Matrix (Fin 3) (Fin 3) 𝕜 ↦ RCLike.re (M 2 0)) hcomm
  have hrhs : (coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ *
      Matrix.ketBra (coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ)) 2 0 = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by rw [coherentRadarH0_row2, zero_mul]
  rw [hrhs, map_zero] at h20
  linarith [ketBra_coherentMode2_mul_H0_entry20 (𝕜 := 𝕜) hNB h0k h0l hkl]

/-- **Genuine quantum non-commutativity**: for `x, N_B ∈ (0, 1)` and pairwise distinct coherent
amplitudes `α₀, αₖ, αₗ`, the coherent-state radar densities `ρ₁` and `ρ₀` do not commute. -/
theorem not_commute_coherentRadarH1_H0 {x N_B α₀ αₖ αₗ : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1)
    (h0k : α₀ ≠ αₖ) (h0l : α₀ ≠ αₗ) (hkl : αₖ ≠ αₗ) :
    coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ * coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ ≠
      coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ * coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ := by
  intro hcomm
  apply not_commute_ketBra_coherentMode2_H0 (𝕜 := 𝕜) hNB h0k h0l hkl
  have hsub : x • (Matrix.ketBra (coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ) *
        coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ) =
      x • (coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ *
        Matrix.ketBra (coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ)) := by
    have h1 := hcomm
    simp only [coherentRadarH1_def, radarStateH1_def, coherentRadarH0_def, Matrix.add_mul,
      Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul] at h1
    exact add_left_cancel h1
  exact smul_right_injective (Matrix (Fin 3) (Fin 3) 𝕜) hx.1.ne' hsub

/-- For `x ∈ (0, 1)` and pairwise distinct coherent amplitudes `α₀, αₖ, αₗ`, the Helstrom
projection `helstromProjection ρ₁ ρ₀ τ` is nonzero for every threshold `τ : ℝ` and noise `N_B`. -/
theorem helstromProjection_coherentRadar_ne_zero {x N_B α₀ αₖ αₗ : ℝ} (τ : ℝ)
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (h0k : α₀ ≠ αₖ) (h0l : α₀ ≠ αₗ) (hkl : αₖ ≠ αₗ) :
    helstromProjection (coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ)
      (coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ) τ ≠ 0 := by
  set ρ₀ := coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ
  set ρ₁ := coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ
  have hΔ : (ρ₁ - τ • ρ₀).IsHermitian :=
    (isHermitian_radarStateH1 x N_B _ _ _).sub
      ((isHermitian_radarStateH0 N_B _ _).smul (IsSelfAdjoint.all _))
  intro hzero
  have hpos_tr : Matrix.posPartTrace (ρ₁ - τ • ρ₀) = 0 := by
    rw [← re_trace_helstromProjection_mul_sub hΔ, hzero, zero_mul, Matrix.trace_zero, map_zero]
  have hle : ∀ i, hΔ.eigenvalues i ≤ 0 := by
    intro i
    have hsum : ∑ j : Fin 3, max (hΔ.eigenvalues j) 0 = 0 := by
      simpa [posPartTrace_eq_sum_max_eigenvalues hΔ] using hpos_tr
    have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ max (hΔ.eigenvalues j) 0 := fun _ _ ↦ le_max_right _ _
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum i (Finset.mem_univ i)
    exact max_eq_right_iff.mp hi
  let w : Fin 3 → 𝕜 := Pi.single 2 (1 : 𝕜)
  have hrhs_le : RCLike.re (star w ⬝ᵥ ((ρ₁ - τ • ρ₀) *ᵥ w)) ≤ 0 := by
    rw [IsHermitian.eq_spectralDensity hΔ, re_dotProduct_spectralDensity_mulVec]
    exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hle i) (sq_nonneg _)
  have hlhs_pos : 0 < RCLike.re (star w ⬝ᵥ ((ρ₁ - τ • ρ₀) *ᵥ w)) := by
    have he22 : RCLike.re ((ρ₁ - τ • ρ₀) 2 2) =
        x * (RCLike.re ((coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ).ofLp 2)) ^ 2 := by
      have hcoord2 : (coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ).ofLp 2 =
          ((RCLike.re ((coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ).ofLp 2) : ℝ) : 𝕜) := by
        simp
      simp only [ρ₁, ρ₀, coherentRadarH1_def, radarStateH1_def, ← coherentRadarH0_def,
        Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul,
        coherentRadarH0_row2, mul_zero, zero_add, sub_zero, Matrix.ketBra_apply]
      rw [hcoord2]
      simp only [RCLike.star_def, RCLike.conj_ofReal, sq]
      rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, RCLike.ofReal_re, RCLike.ofReal_re]
    have hdot_eq : star w ⬝ᵥ ((ρ₁ - τ • ρ₀) *ᵥ w) = (ρ₁ - τ • ρ₀) 2 2 := by
      simp [w, dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    rw [hdot_eq, he22]
    exact mul_pos hx.1 (sq_pos_of_ne_zero (coherentMode2_coord2_pos h0k h0l hkl).ne')
  linarith

/-- For `N_B ∈ (0, 1)` and `1 - x ≤ τ`, the Helstrom projection `helstromProjection ρ₁ ρ₀ τ` is
strictly less than `1`. -/
theorem helstromProjection_coherentRadar_ne_one {x N_B τ α₀ αₖ αₗ : ℝ}
    (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1) (hτ : 1 - x ≤ τ) :
    helstromProjection (coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ)
      (coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ) τ ≠ 1 := by
  set ρ₀ := coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ
  set ρ₁ := coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ
  have hΔ : (ρ₁ - τ • ρ₀).IsHermitian :=
    (isHermitian_radarStateH1 x N_B _ _ _).sub
      ((isHermitian_radarStateH0 N_B _ _).smul (IsSelfAdjoint.all _))
  intro hone
  have hall_pos : ∀ i : Fin 3, 0 < hΔ.eigenvalues i := by
    have htr : (helstromProjection ρ₁ ρ₀ τ).trace =
        (∑ j : Fin 3 with 0 < hΔ.eigenvalues j, (1 : 𝕜)) := by
      rw [helstromProjection_eq_sum_ketBra hΔ, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.trace_ketBra, (hΔ.eigenvectorBasis.orthonormal.1 j), one_pow, RCLike.ofReal_one]
    rw [hone, Matrix.trace_one, Fintype.card_fin] at htr
    have hcard : (Finset.univ.filter fun j : Fin 3 ↦ 0 < hΔ.eigenvalues j).card = 3 := by
      have hre : (3 : ℝ) =
          ((Finset.univ.filter fun j : Fin 3 ↦ 0 < hΔ.eigenvalues j).card : ℝ) := by
        simpa [Finset.sum_const, nsmul_eq_mul, mul_one] using congrArg RCLike.re htr
      exact_mod_cast hre.symm
    have hsub : (Finset.univ.filter fun j : Fin 3 ↦ 0 < hΔ.eigenvalues j) = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)
    intro i
    have hi : i ∈ Finset.univ.filter fun j : Fin 3 ↦ 0 < hΔ.eigenvalues j := by
      rw [hsub]; exact Finset.mem_univ i
    exact (Finset.mem_filter.mp hi).2
  let v₂ := coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ
  let u : EuclideanSpace 𝕜 (Fin 3) :=
    WithLp.toLp 2 ![-(v₂.ofLp 1), v₂.ofLp 0, 0]
  have hu_ne : u ≠ 0 := by
    intro hu
    have h1' : ((coherentOverlap α₀ αₗ : ℝ) : 𝕜) = 0 := by
      simpa [u, v₂] using congrArg (fun v : EuclideanSpace 𝕜 (Fin 3) ↦ v.ofLp 1) hu
    have hre := congrArg RCLike.re h1'
    simp at hre
    linarith [coherentOverlap_pos α₀ αₗ]
  have huv2 : ⟪v₂, u⟫_𝕜 = 0 := by
    simp [v₂, u, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
    ring
  have hrhs_pos : 0 < RCLike.re (star u.ofLp ⬝ᵥ ((ρ₁ - τ • ρ₀) *ᵥ u.ofLp)) := by
    rw [IsHermitian.eq_spectralDensity hΔ, re_dotProduct_spectralDensity_mulVec]
    have hsum_nn : ∀ i ∈ Finset.univ,
        0 ≤ hΔ.eigenvalues i * ‖⟪hΔ.eigenvectorBasis i, u⟫_𝕜‖ ^ 2 := fun i _ ↦
      mul_nonneg (hall_pos i).le (sq_nonneg _)
    by_contra hle
    push Not at hle
    have hzero : ∀ i : Fin 3,
        hΔ.eigenvalues i * ‖⟪hΔ.eigenvectorBasis i, u⟫_𝕜‖ ^ 2 = 0 := fun i ↦
      le_antisymm (by
        have hi := Finset.single_le_sum hsum_nn (Finset.mem_univ i)
        linarith) (hsum_nn i (Finset.mem_univ i))
    have hcoeff : ∀ i : Fin 3, ⟪hΔ.eigenvectorBasis i, u⟫_𝕜 = 0 := fun i ↦ by
      rcases mul_eq_zero.mp (hzero i) with he | hn
      · linarith [hall_pos i]
      · exact norm_eq_zero.mp (sq_eq_zero_iff.mp hn)
    have hu_eq := hΔ.eigenvectorBasis.sum_repr' u
    have : u = 0 := by
      rw [← hu_eq]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [hcoeff i]
    exact hu_ne this
  have hlhs_le := re_quadratic_coherentRadar_sub_le_zero (𝕜 := 𝕜) hNB hτ u huv2
  linarith

/-- For `x, N_B ∈ (0, 1)`, `τ : ℝ`, and pairwise distinct coherent amplitudes `α₀, αₖ, αₗ`, the
false-alarm rate under the Helstrom projection `helstromProjection ρ₁ ρ₀ τ` is strictly positive
(contrasting with `0` in the orthonormal Fock specialization). -/
theorem falseAlarmRate_coherentRadar_pos {x N_B τ α₀ αₖ αₗ : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1)
    (h0k : α₀ ≠ αₖ) (h0l : α₀ ≠ αₗ) (hkl : αₖ ≠ αₗ) :
    0 < falseAlarmRate (coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ)
      (helstromProjection (coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ)
        (coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ) τ) := by
  set ρ₀ := coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ
  set ρ₁ := coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ
  set P := helstromProjection ρ₁ ρ₀ τ
  have hΔ : (ρ₁ - τ • ρ₀).IsHermitian :=
    (isHermitian_radarStateH1 x N_B _ _ _).sub
      ((isHermitian_radarStateH0 N_B _ _).smul (IsSelfAdjoint.all _))
  have hρ₀_dm : ρ₀.IsDensityMatrix :=
    isDensityMatrix_coherentRadarH0 ⟨hNB.1.le, hNB.2.le⟩ α₀ αₖ
  have hP_eff : P.IsEffect := isEffect_helstromProjection ρ₁ ρ₀ τ
  have hnn : 0 ≤ falseAlarmRate ρ₀ P := by
    rw [falseAlarmRate_def]
    exact re_trace_mul_nonneg_of_posSemidef hP_eff.posSemidef hρ₀_dm.posSemidef
  by_contra hle
  have hpf0 : falseAlarmRate ρ₀ P = 0 := le_antisymm (not_lt.mp hle) hnn
  have hP_ne : P ≠ 0 := helstromProjection_coherentRadar_ne_zero τ hx h0k h0l hkl
  rcases exists_pos_eigenvalue_of_helstromProjection_ne_zero hΔ hP_ne with ⟨j, hj_pos⟩
  let u := hΔ.eigenvectorBasis j
  have hP_sum : falseAlarmRate ρ₀ P =
      ∑ k with 0 < hΔ.eigenvalues k,
        ((1 - N_B) * ‖⟪(coherentMode0 : EuclideanSpace 𝕜 (Fin 3)),
            hΔ.eigenvectorBasis k⟫_𝕜‖ ^ 2 +
          N_B * ‖⟪coherentMode1 (𝕜 := 𝕜) α₀ αₖ, hΔ.eigenvectorBasis k⟫_𝕜‖ ^ 2) := by
    rw [falseAlarmRate_def, show P = helstromProjection ρ₁ ρ₀ τ from rfl,
      helstromProjection_eq_sum_ketBra hΔ, Finset.sum_mul, Matrix.trace_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have htr : RCLike.re (Matrix.ketBra (hΔ.eigenvectorBasis k) * ρ₀).trace =
        RCLike.re (star (hΔ.eigenvectorBasis k).ofLp ⬝ᵥ (ρ₀ *ᵥ (hΔ.eigenvectorBasis k).ofLp)) := by
      have hdk := detectionRate_ketBra (𝕜 := 𝕜) ρ₀ (hΔ.eigenvectorBasis k)
      rw [detectionRate_def, decisionRule_def, Matrix.trace_mul_comm,
        EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply] at hdk
      have heq : RCLike.re ((WithLp.toLp 2 (ρ₀ *ᵥ (hΔ.eigenvectorBasis k).ofLp)).ofLp ⬝ᵥ
            star (hΔ.eigenvectorBasis k).ofLp) =
          RCLike.re (star (hΔ.eigenvectorBasis k).ofLp ⬝ᵥ
            (ρ₀ *ᵥ (hΔ.eigenvectorBasis k).ofLp)) := by
        rw [dotProduct_comm]
      rw [hdk, heq]
    dsimp only [ρ₀] at htr ⊢
    have hrhs : star (hΔ.eigenvectorBasis k).ofLp ⬝ᵥ
          (coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ *ᵥ (hΔ.eigenvectorBasis k).ofLp) =
        star (hΔ.eigenvectorBasis k).ofLp ⬝ᵥ
          (radarStateH0 (𝕜 := 𝕜) N_B coherentMode0 (coherentMode1 α₀ αₖ) *ᵥ
            (hΔ.eigenvectorBasis k).ofLp) :=
      congrArg (fun M ↦ star (hΔ.eigenvectorBasis k).ofLp ⬝ᵥ
        (M *ᵥ (hΔ.eigenvectorBasis k).ofLp)) (coherentRadarH0_def N_B α₀ αₖ)
    rw [htr, hrhs, re_toLp_radarStateH0_quadratic]
  have hj_zero : (1 - N_B) * ‖⟪(coherentMode0 : EuclideanSpace 𝕜 (Fin 3)), u⟫_𝕜‖ ^ 2 +
      N_B * ‖⟪coherentMode1 (𝕜 := 𝕜) α₀ αₖ, u⟫_𝕜‖ ^ 2 = 0 := by
    have hterm_nn : ∀ k ∈ Finset.univ.filter (fun k ↦ 0 < hΔ.eigenvalues k),
        0 ≤ (1 - N_B) * ‖⟪(coherentMode0 : EuclideanSpace 𝕜 (Fin 3)),
            hΔ.eigenvectorBasis k⟫_𝕜‖ ^ 2 +
          N_B * ‖⟪coherentMode1 (𝕜 := 𝕜) α₀ αₖ, hΔ.eigenvectorBasis k⟫_𝕜‖ ^ 2 := fun k _ ↦
      add_nonneg (mul_nonneg (sub_pos.mpr hNB.2).le (sq_nonneg _))
        (mul_nonneg hNB.1.le (sq_nonneg _))
    have hle_sum := Finset.single_le_sum hterm_nn
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_pos⟩)
    have hle0 : (1 - N_B) * ‖⟪(coherentMode0 : EuclideanSpace 𝕜 (Fin 3)), u⟫_𝕜‖ ^ 2 +
        N_B * ‖⟪coherentMode1 (𝕜 := 𝕜) α₀ αₖ, u⟫_𝕜‖ ^ 2 ≤ 0 := by
      linarith [hP_sum]
    exact le_antisymm hle0 (hterm_nn j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_pos⟩))
  have hc0 : ⟪(coherentMode0 : EuclideanSpace 𝕜 (Fin 3)), u⟫_𝕜 = 0 := by
    have h0_nn : 0 ≤ (1 - N_B) * ‖⟪(coherentMode0 : EuclideanSpace 𝕜 (Fin 3)), u⟫_𝕜‖ ^ 2 :=
      mul_nonneg (sub_pos.mpr hNB.2).le (sq_nonneg _)
    have hk_nn : 0 ≤ N_B * ‖⟪coherentMode1 (𝕜 := 𝕜) α₀ αₖ, u⟫_𝕜‖ ^ 2 :=
      mul_nonneg hNB.1.le (sq_nonneg _)
    have heq0 : (1 - N_B) * ‖⟪(coherentMode0 : EuclideanSpace 𝕜 (Fin 3)), u⟫_𝕜‖ ^ 2 = 0 := by
      linarith
    rcases mul_eq_zero.mp heq0 with h1 | h2
    · linarith [hNB.2]
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
  have hck : ⟪coherentMode1 (𝕜 := 𝕜) α₀ αₖ, u⟫_𝕜 = 0 := by
    have h0_nn : 0 ≤ (1 - N_B) * ‖⟪(coherentMode0 : EuclideanSpace 𝕜 (Fin 3)), u⟫_𝕜‖ ^ 2 :=
      mul_nonneg (sub_pos.mpr hNB.2).le (sq_nonneg _)
    have hk_nn : 0 ≤ N_B * ‖⟪coherentMode1 (𝕜 := 𝕜) α₀ αₖ, u⟫_𝕜‖ ^ 2 :=
      mul_nonneg hNB.1.le (sq_nonneg _)
    have heqk : N_B * ‖⟪coherentMode1 (𝕜 := 𝕜) α₀ αₖ, u⟫_𝕜‖ ^ 2 = 0 := by linarith
    rcases mul_eq_zero.mp heqk with h1 | h2
    · linarith [hNB.1]
    · exact norm_eq_zero.mp (sq_eq_zero_iff.mp h2)
  have hu0 : u.ofLp 0 = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      using hc0
  have h1mc_pos : 0 < 1 - (coherentOverlap α₀ αₖ) ^ 2 := by
    have hpos := (coherentOverlap_pos α₀ αₖ).le
    have hlt := coherentOverlap_lt_one_of_ne h0k
    nlinarith
  have hu1 : u.ofLp 1 = 0 := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three,
      Pi.star_apply, coherentMode1_apply_zero, coherentMode1_apply_one, coherentMode1_apply_two,
      hu0, zero_mul, zero_add, RCLike.star_def, map_zero, mul_zero, add_zero,
      RCLike.conj_ofReal] at hck
    exact (mul_eq_zero.mp hck).resolve_right
      (RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h1mc_pos).ne')
  have hu2_ne : u.ofLp 2 ≠ 0 := by
    intro hu2
    have hu_zero : u = 0 := by ext i; fin_cases i <;> simp [hu0, hu1, hu2]
    have hnorm := hΔ.eigenvectorBasis.orthonormal.1 j
    rw [show hΔ.eigenvectorBasis j = u from rfl, hu_zero, norm_zero] at hnorm
    norm_num at hnorm
  have heig := congrFun (hΔ.mulVec_eigenvectorBasis j) 0
  have heig_rhs : (hΔ.eigenvalues j • (hΔ.eigenvectorBasis j).ofLp) 0 = 0 := by
    have hu0' : (hΔ.eigenvectorBasis j).ofLp 0 = 0 := hu0
    dsimp
    rw [hu0', smul_zero]
  have heig_lhs : ((ρ₁ - τ • ρ₀) *ᵥ u.ofLp) 0 =
      ((x * coherentOverlap α₀ αₗ *
        RCLike.re ((coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ).ofLp 2) : ℝ) : 𝕜) * u.ofLp 2 := by
    have hcoord2 : (coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ).ofLp 2 =
        ((RCLike.re ((coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ).ofLp 2) : ℝ) : 𝕜) := by
      simp
    simp only [ρ₁, ρ₀, coherentRadarH1_def, radarStateH1_def, ← coherentRadarH0_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, hu0, hu1, mul_zero, zero_add, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul, coherentRadarH0_col2,
      add_zero, sub_zero, Matrix.ketBra_apply, coherentMode2_apply_zero]
    rw [hcoord2]
    simp only [RCLike.star_def, RCLike.conj_ofReal]
    push_cast
    ring
  rw [heig_lhs, heig_rhs] at heig
  rcases mul_eq_zero.mp heig with hcoef | hbad
  · have hre := congrArg RCLike.re hcoef
    simp only [RCLike.ofReal_re, map_zero] at hre
    have hpos : 0 < x * coherentOverlap α₀ αₗ *
        RCLike.re ((coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ).ofLp 2) :=
      mul_pos (mul_pos hx.1 (coherentOverlap_pos _ _)) (coherentMode2_coord2_pos h0k h0l hkl)
    linarith
  · exact hu2_ne hbad

/-- For `x, N_B ∈ (0, 1)`, `0 ≤ τ`, and pairwise distinct coherent amplitudes `α₀, αₖ, αₗ`, the
counterfactual detection rate under the Helstrom projection `helstromProjection ρ₁ ρ₀ τ` is
strictly positive. -/
theorem detectionRate_coherentRadar_pos {x N_B τ α₀ αₖ αₗ : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1) (hτ : 0 ≤ τ)
    (h0k : α₀ ≠ αₖ) (h0l : α₀ ≠ αₗ) (hkl : αₖ ≠ αₗ) :
    0 < detectionRate (coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ)
      (helstromProjection (coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ)
        (coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ) τ) := by
  set ρ₀ := coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ
  set ρ₁ := coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ
  set P := helstromProjection ρ₁ ρ₀ τ
  have hΔ : (ρ₁ - τ • ρ₀).IsHermitian :=
    (isHermitian_radarStateH1 x N_B _ _ _).sub
      ((isHermitian_radarStateH0 N_B _ _).smul (IsSelfAdjoint.all _))
  have hP_ne : P ≠ 0 := helstromProjection_coherentRadar_ne_zero τ hx h0k h0l hkl
  have hpos_part : 0 < Matrix.posPartTrace (ρ₁ - τ • ρ₀) := by
    rw [posPartTrace_eq_sum_max_eigenvalues hΔ]
    rcases exists_pos_eigenvalue_of_helstromProjection_ne_zero hΔ hP_ne with ⟨j, hj⟩
    have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ max (hΔ.eigenvalues k) 0 := fun _ _ ↦ le_max_right _ _
    have hle := Finset.single_le_sum hnonneg (Finset.mem_univ j)
    linarith [le_max_left (hΔ.eigenvalues j) 0]
  have hdiff :
      detectionRate ρ₁ P - τ * falseAlarmRate ρ₀ P = Matrix.posPartTrace (ρ₁ - τ • ρ₀) := by
    rw [detectionRate_def, falseAlarmRate_def, ← re_trace_helstromProjection_mul_sub hΔ,
      mul_sub, mul_smul_comm, Matrix.trace_sub, Matrix.trace_smul, map_sub,
      RCLike.real_smul_eq_coe_mul, RCLike.re_ofReal_mul]
  have hpf_nn : 0 ≤ falseAlarmRate ρ₀ P := by
    rw [falseAlarmRate_def]
    exact re_trace_mul_nonneg_of_posSemidef (isEffect_helstromProjection ρ₁ ρ₀ τ).posSemidef
      (isDensityMatrix_coherentRadarH0 ⟨hNB.1.le, hNB.2.le⟩ α₀ αₖ).posSemidef
  nlinarith

/-- At equal priors (`τ = 1`), the coherent-state Helstrom detector strictly outperforms random
guessing (`falseAlarmRate < detectionRate`). -/
theorem falseAlarmRate_lt_detectionRate_coherentRadar {x N_B α₀ αₖ αₗ : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (h0k : α₀ ≠ αₖ) (h0l : α₀ ≠ αₗ) (hkl : αₖ ≠ αₗ) :
    falseAlarmRate (coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ)
        (helstromProjection (coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ)
          (coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ) 1) <
      detectionRate (coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ)
        (helstromProjection (coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ)
          (coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ) 1) := by
  set ρ₀ := coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ
  set ρ₁ := coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ
  set P := helstromProjection ρ₁ ρ₀ 1
  have hΔ : (ρ₁ - (1 : ℝ) • ρ₀).IsHermitian :=
    (isHermitian_radarStateH1 x N_B _ _ _).sub
      ((isHermitian_radarStateH0 N_B _ _).smul (IsSelfAdjoint.all _))
  have hP_ne : P ≠ 0 := helstromProjection_coherentRadar_ne_zero 1 hx h0k h0l hkl
  have hpos_part : 0 < Matrix.posPartTrace (ρ₁ - (1 : ℝ) • ρ₀) := by
    rw [posPartTrace_eq_sum_max_eigenvalues hΔ]
    rcases exists_pos_eigenvalue_of_helstromProjection_ne_zero hΔ hP_ne with ⟨j, hj⟩
    have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ max (hΔ.eigenvalues k) 0 := fun _ _ ↦ le_max_right _ _
    have hle := Finset.single_le_sum hnonneg (Finset.mem_univ j)
    linarith [le_max_left (hΔ.eigenvalues j) 0]
  have hdiff : detectionRate ρ₁ P - falseAlarmRate ρ₀ P =
      Matrix.posPartTrace (ρ₁ - (1 : ℝ) • ρ₀) := by
    rw [detectionRate_def, falseAlarmRate_def, ← re_trace_helstromProjection_mul_sub hΔ]
    simp only [one_smul, mul_sub, Matrix.trace_sub, map_sub]
    rfl
  linarith

/-- For `x, N_B ∈ (0, 1)`, `1 - x ≤ τ`, and pairwise distinct coherent amplitudes `α₀, αₖ, αₗ`,
the counterfactual detection rate `detectionRate ρ₁ (helstromProjection ρ₁ ρ₀ τ)` is strictly less
than `1`. -/
theorem detectionRate_coherentRadar_lt_one {x N_B τ α₀ αₖ αₗ : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1) (hτ : 1 - x ≤ τ)
    (h0k : α₀ ≠ αₖ) (h0l : α₀ ≠ αₗ) (hkl : αₖ ≠ αₗ) :
    detectionRate (coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ)
      (helstromProjection (coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ)
        (coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ) τ) < 1 := by
  set ρ₀ := coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ
  set ρ₁ := coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ
  set P := helstromProjection ρ₁ ρ₀ τ
  have hQ_ne : 1 - P ≠ 0 :=
    sub_ne_zero.mpr (helstromProjection_coherentRadar_ne_one hNB hτ).symm
  have hQ_proj : IsStarProjection (1 - P) :=
    isStarProjection_one_sub_iff.mpr (isStarProjection_helstromProjection ρ₁ ρ₀ τ)
  have hQH : (1 - P)ᴴ = 1 - P := hQ_proj.isSelfAdjoint.star_eq
  have hρ₁_pos : ρ₁.PosDef := posDef_coherentRadarH1 hx hNB h0k h0l hkl
  have hρ₁_dm : ρ₁.IsDensityMatrix :=
    isDensityMatrix_coherentRadarH1 ⟨hx.1.le, hx.2.le⟩ ⟨hNB.1.le, hNB.2.le⟩ α₀ αₖ αₗ
  have hcomp_pos : 0 < RCLike.re ((1 - P) * ρ₁).trace := by
    have hex : ∃ j : Fin 3, (1 - P) *ᵥ Pi.single j (1 : 𝕜) ≠ 0 := by
      by_contra hno
      push Not at hno
      apply hQ_ne
      ext i j
      simpa [Matrix.mulVec_single] using congrFun (hno j) i
    rcases hex with ⟨j, hj_ne⟩
    have hQ_pos_tr : 0 < RCLike.re ((1 - P) * ρ₁ * (1 - P)).trace := by
      have hM_psd : ((1 - P) * ρ₁ * (1 - P)ᴴ).PosSemidef :=
        hρ₁_dm.posSemidef.mul_mul_conjTranspose_same (1 - P)
      have hM_ne : (1 - P) * ρ₁ * (1 - P)ᴴ ≠ 0 := by
        intro hM0
        have hdot : star ((1 - P)ᴴ *ᵥ Pi.single j (1 : 𝕜)) ⬝ᵥ
            (ρ₁ *ᵥ ((1 - P)ᴴ *ᵥ Pi.single j (1 : 𝕜))) = 0 := by
          calc star ((1 - P)ᴴ *ᵥ Pi.single j (1 : 𝕜)) ⬝ᵥ
                (ρ₁ *ᵥ ((1 - P)ᴴ *ᵥ Pi.single j (1 : 𝕜)))
              = star (Pi.single j (1 : 𝕜)) ⬝ᵥ
                  (((1 - P) * ρ₁ * (1 - P)ᴴ) *ᵥ Pi.single j (1 : 𝕜)) := by
                rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose,
                  ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
            _ = 0 := by rw [hM0, Matrix.zero_mulVec, dotProduct_zero]
        have hjH_ne : (1 - P)ᴴ *ᵥ Pi.single j (1 : 𝕜) ≠ 0 := by
          rwa [hQH]
        have hpos := hρ₁_pos.re_dotProduct_pos hjH_ne
        rw [hdot, map_zero] at hpos
        exact lt_irrefl 0 hpos
      rw [hQH] at hM_ne hM_psd
      exact hM_psd.re_trace_pos_of_ne_zero hM_ne
    have hcyc : ((1 - P) * ρ₁ * (1 - P)).trace = ((1 - P) * ρ₁).trace := by
      rw [Matrix.trace_mul_cycle, hQ_proj.isIdempotentElem.eq]
    rwa [← hcyc]
  have hsum : detectionRate ρ₁ P + RCLike.re ((1 - P) * ρ₁).trace = 1 := by
    rw [detectionRate_def, ← map_add, ← Matrix.trace_add, ← add_mul, add_sub_cancel, one_mul,
      hρ₁_dm.re_trace]
  linarith

/-- **Non-commuting Helstrom measurement**: for `x, N_B ∈ (0, 1)`, `1 - x ≤ τ`, and pairwise
distinct coherent amplitudes `α₀, αₖ, αₗ`, the target density `ρ₁` does not commute with the
Helstrom optimal measurement `helstromProjection ρ₁ ρ₀ τ`. -/
theorem not_commute_coherentRadarH1_helstromProjection {x N_B τ α₀ αₖ αₗ : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1) (hτ : 1 - x ≤ τ)
    (h0k : α₀ ≠ αₖ) (h0l : α₀ ≠ αₗ) (hkl : αₖ ≠ αₗ) :
    coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ *
        helstromProjection (coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ)
          (coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ) τ ≠
      helstromProjection (coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ)
        (coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ) τ *
        coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ := by
  set ρ₀ := coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ
  set ρ₁ := coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ
  set P := helstromProjection ρ₁ ρ₀ τ
  set v₂ := coherentMode2 (𝕜 := 𝕜) α₀ αₖ αₗ
  have hΔ : (ρ₁ - τ • ρ₀).IsHermitian :=
    (isHermitian_radarStateH1 x N_B _ _ _).sub
      ((isHermitian_radarStateH0 N_B _ _).smul (IsSelfAdjoint.all _))
  have hP_proj : IsStarProjection P := isStarProjection_helstromProjection ρ₁ ρ₀ τ
  have hP_herm : P.IsHermitian := isHermitian_helstromProjection ρ₁ ρ₀ τ
  intro hcomm_P_ρ₁
  have hcomm_P_Δ : P * (ρ₁ - τ • ρ₀) = (ρ₁ - τ • ρ₀) * P := by
    rw [show P = helstromProjection ρ₁ ρ₀ τ from rfl, helstromProjection_def]
    exact hΔ.cfc_mul_eq_mul_cfc hΔ (Commute.refl (ρ₁ - τ • ρ₀)).eq _
  have hτ_pos : 0 < τ := lt_of_lt_of_le (sub_pos.mpr hx.2) hτ
  have hcomm_P_ρ₀ : P * ρ₀ = ρ₀ * P := by
    have h1 : τ • (P * ρ₀) = τ • (ρ₀ * P) := by
      have hsub : ρ₁ * P - τ • (P * ρ₀) = ρ₁ * P - τ • (ρ₀ * P) := by
        simpa [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, hcomm_P_ρ₁] using hcomm_P_Δ
      exact sub_right_inj.mp hsub
    exact smul_right_injective (Matrix (Fin 3) (Fin 3) 𝕜) hτ_pos.ne' h1
  have hcomm_P_v₂ : P * Matrix.ketBra v₂ = Matrix.ketBra v₂ * P := by
    have h1 : x • (P * Matrix.ketBra v₂) = x • (Matrix.ketBra v₂ * P) := by
      have hdef : ρ₁ = (1 - x) • ρ₀ + x • Matrix.ketBra v₂ := by
        simp [ρ₁, ρ₀, v₂, coherentRadarH1_def, radarStateH1_def, coherentRadarH0_def]
      have hadd := hcomm_P_ρ₁
      rw [hdef, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, hcomm_P_ρ₀] at hadd
      exact add_left_cancel hadd.symm
    exact smul_right_injective (Matrix (Fin 3) (Fin 3) 𝕜) hx.1.ne' h1
  let u := Matrix.toEuclideanLin P v₂
  have hu_eq : u = ⟪v₂, u⟫_𝕜 • v₂ := by
    have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) 𝕜 ↦ Matrix.toEuclideanLin M v₂) hcomm_P_v₂
    rw [toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, toEuclideanLin_ketBra_apply,
      inner_self_eq_norm_sq_to_K, toEuclideanLin_ketBra_apply] at h1
    simp only [v₂, norm_coherentMode2, one_pow, RCLike.ofReal_one, one_smul] at h1
    dsimp only [u, v₂]
    exact h1
  have hP_u : Matrix.toEuclideanLin P u = u := by
    rw [show u = Matrix.toEuclideanLin P v₂ from rfl, ← toEuclideanLin_mul_apply,
      hP_proj.isIdempotentElem.eq]
  have h_idem : ⟪v₂, u⟫_𝕜 = 0 ∨ ⟪v₂, u⟫_𝕜 = 1 := by
    have h1 : ⟪v₂, Matrix.toEuclideanLin P u⟫_𝕜 = ⟪v₂, u⟫_𝕜 := by rw [hP_u]
    conv_lhs at h1 => rw [hu_eq, map_smul, inner_smul_right]
    conv_rhs at h1 => rw [hu_eq, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [v₂, norm_coherentMode2, one_pow, RCLike.ofReal_one, mul_one] at h1
    have hmul : ⟪v₂, u⟫_𝕜 * (⟪v₂, u⟫_𝕜 - 1) = 0 := by rw [mul_sub, mul_one, sub_eq_zero]; exact h1
    rcases mul_eq_zero.mp hmul with hz | ho
    · exact Or.inl hz
    · exact Or.inr (sub_eq_zero.mp ho)
  have hP_eig_on : ∀ j : Fin 3, 0 < hΔ.eigenvalues j →
      Matrix.toEuclideanLin P (hΔ.eigenvectorBasis j) = hΔ.eigenvectorBasis j := by
    intro j hj_pos
    rw [show P = helstromProjection ρ₁ ρ₀ τ from rfl, helstromProjection_eq_sum_ketBra hΔ,
      map_sum, LinearMap.sum_apply, Finset.sum_eq_single j]
    · simp [toEuclideanLin_ketBra_apply, inner_self_eq_norm_sq_to_K,
        hΔ.eigenvectorBasis.orthonormal.1 j]
    · intro k _ hkj
      rw [toEuclideanLin_ketBra_apply, hΔ.eigenvectorBasis.orthonormal.2 hkj, zero_smul]
    · intro hj_nmem
      exact False.elim (hj_nmem (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_pos⟩))
  rcases h_idem with hz | ho
  · have hu_zero : u = 0 := by rw [hu_eq, hz, zero_smul]
    have hP_ne : P ≠ 0 := helstromProjection_coherentRadar_ne_zero τ hx h0k h0l hkl
    rcases exists_pos_eigenvalue_of_helstromProjection_ne_zero hΔ hP_ne with ⟨j, hj_pos⟩
    let ψj := hΔ.eigenvectorBasis j
    have hv2_ψj : ⟪v₂, ψj⟫_𝕜 = 0 := by
      have hsym := inner_toEuclideanLin_of_isHermitian hP_herm v₂ ψj
      rw [show Matrix.toEuclideanLin P v₂ = u from rfl, hu_zero, inner_zero_left,
        hP_eig_on j hj_pos] at hsym
      exact hsym.symm
    have hquad_le := re_quadratic_coherentRadar_sub_le_zero (𝕜 := 𝕜) hNB hτ ψj hv2_ψj
    have hquad_pos : 0 < RCLike.re (star ψj.ofLp ⬝ᵥ ((ρ₁ - τ • ρ₀) *ᵥ ψj.ofLp)) := by
      rw [hΔ.mulVec_eigenvectorBasis j, dotProduct_smul, RCLike.real_smul_eq_coe_mul,
        dotProduct_comm]
      have hnorm : (hΔ.eigenvectorBasis j).ofLp ⬝ᵥ star ψj.ofLp = (1 : 𝕜) := by
        rw [← EuclideanSpace.inner_eq_star_dotProduct,
          inner_self_eq_norm_sq_to_K, hΔ.eigenvectorBasis.orthonormal.1 j]
        norm_num
      rw [hnorm, mul_one, RCLike.ofReal_re]
      exact hj_pos
    linarith
  · have hu_v2 : u = v₂ := by rw [hu_eq, ho, one_smul]
    have h_collinear : ∀ j : Fin 3, 0 < hΔ.eigenvalues j →
        ∃ c : 𝕜, hΔ.eigenvectorBasis j = c • v₂ := by
      intro j hj_pos
      let ψj := hΔ.eigenvectorBasis j
      let w : EuclideanSpace 𝕜 (Fin 3) := ψj - ⟪v₂, ψj⟫_𝕜 • v₂
      have hw_perp : ⟪v₂, w⟫_𝕜 = 0 := by
        simp [w, v₂, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      have hPw : Matrix.toEuclideanLin P w = w := by
        simp [w, ψj, map_sub, map_smul, hP_eig_on j hj_pos,
          show Matrix.toEuclideanLin P v₂ = u from rfl, hu_v2]
      have hw_zero : w = 0 := by
        by_contra hw_ne
        have hw_quad_pos : 0 < RCLike.re (star w.ofLp ⬝ᵥ ((ρ₁ - τ • ρ₀) *ᵥ w.ofLp)) := by
          rw [IsHermitian.eq_spectralDensity hΔ, re_dotProduct_spectralDensity_mulVec,
            WithLp.toLp_ofLp]
          have hcoord_zero : ∀ i : Fin 3, ¬ 0 < hΔ.eigenvalues i →
              ⟪hΔ.eigenvectorBasis i, w⟫_𝕜 = 0 := by
            intro i hi_le
            have hPi : Matrix.toEuclideanLin P (hΔ.eigenvectorBasis i) = 0 := by
              rw [show P = helstromProjection ρ₁ ρ₀ τ from rfl,
                helstromProjection_eq_sum_ketBra hΔ, map_sum, LinearMap.sum_apply]
              exact Finset.sum_eq_zero fun k hk ↦ by
                have hki : k ≠ i := fun h ↦ hi_le (h ▸ (Finset.mem_filter.mp hk).2)
                rw [toEuclideanLin_ketBra_apply, hΔ.eigenvectorBasis.orthonormal.2 hki, zero_smul]
            have hsym := inner_toEuclideanLin_of_isHermitian hP_herm (hΔ.eigenvectorBasis i) w
            rw [hPi, inner_zero_left, hPw] at hsym
            exact hsym.symm
          have hex_pos : ∃ i : Fin 3, 0 < hΔ.eigenvalues i ∧
              ⟪hΔ.eigenvectorBasis i, w⟫_𝕜 ≠ 0 := by
            by_contra hnone
            push Not at hnone
            apply hw_ne
            rw [← hΔ.eigenvectorBasis.sum_repr' w]
            refine Finset.sum_eq_zero fun i _ ↦ ?_
            by_cases hi : 0 < hΔ.eigenvalues i
            · simp [hnone i hi]
            · simp [hcoord_zero i hi]
          rcases hex_pos with ⟨i, hi_pos, hi_ne⟩
          have hsum_nn : ∀ k ∈ Finset.univ,
              0 ≤ hΔ.eigenvalues k * ‖⟪hΔ.eigenvectorBasis k, w⟫_𝕜‖ ^ 2 := fun k _ ↦ by
            by_cases hk : 0 < hΔ.eigenvalues k
            · exact mul_nonneg hk.le (sq_nonneg _)
            · simp [hcoord_zero k hk]
          have hle_sum := Finset.single_le_sum hsum_nn (Finset.mem_univ i)
          have hterm_pos : 0 < hΔ.eigenvalues i * ‖⟪hΔ.eigenvectorBasis i, w⟫_𝕜‖ ^ 2 :=
            mul_pos hi_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi_ne))
          linarith
        have hw_quad_le := re_quadratic_coherentRadar_sub_le_zero (𝕜 := 𝕜) hNB hτ w hw_perp
        linarith
      exact ⟨⟪v₂, ψj⟫_𝕜, sub_eq_zero.mp hw_zero⟩
    have hP_eq_v2 : P = Matrix.ketBra v₂ := by
      have hP_ne : P ≠ 0 := helstromProjection_coherentRadar_ne_zero τ hx h0k h0l hkl
      rcases exists_pos_eigenvalue_of_helstromProjection_ne_zero hΔ hP_ne with ⟨j₀, hj₀⟩
      rcases h_collinear j₀ hj₀ with ⟨c₀, hc₀⟩
      have hc₀_norm : ‖c₀‖ = 1 := by
        have h1 := hΔ.eigenvectorBasis.orthonormal.1 j₀
        rwa [hc₀, norm_smul, norm_coherentMode2, mul_one] at h1
      have hket_eq : Matrix.ketBra (hΔ.eigenvectorBasis j₀) = Matrix.ketBra v₂ := by
        rw [hc₀]
        exact Matrix.ketBra_smul_unit hc₀_norm v₂
      rw [show P = helstromProjection ρ₁ ρ₀ τ from rfl, helstromProjection_eq_sum_ketBra hΔ,
        Finset.sum_eq_single j₀]
      · exact hket_eq
      · intro k hk hkj
        exfalso
        rcases h_collinear k (Finset.mem_filter.mp hk).2 with ⟨ck, hck⟩
        have h_ortho : ⟪hΔ.eigenvectorBasis k, hΔ.eigenvectorBasis j₀⟫_𝕜 = 0 :=
          hΔ.eigenvectorBasis.orthonormal.2 hkj
        rw [hck, hc₀, inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K] at h_ortho
        simp only [v₂, norm_coherentMode2, one_pow, RCLike.ofReal_one, mul_one] at h_ortho
        have hck_norm : ‖ck‖ = 1 := by
          have h1 := hΔ.eigenvectorBasis.orthonormal.1 k
          rwa [hck, norm_smul, norm_coherentMode2, mul_one] at h1
        rcases mul_eq_zero.mp h_ortho with h1 | h2
        · have h0 : ‖ck‖ = 0 := by simpa using congrArg norm h1
          linarith
        · have h0 : ‖c₀‖ = 0 := by simpa using congrArg norm h2
          linarith
      · intro hj_nmem
        exact False.elim (hj_nmem (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj₀⟩))
    apply not_commute_ketBra_coherentMode2_H0 (𝕜 := 𝕜) hNB h0k h0l hkl
    rw [← hP_eq_v2]
    exact hcomm_P_ρ₀

/-- **Strict attacker degradation**: for every `lam > 0`, `x, N_B ∈ (0, 1)`, `1 - x ≤ τ`, and
pairwise distinct coherent amplitudes `α₀, αₖ, αₗ`, the optimal attack strictly degrades the
coherent-state radar's detection rate: `P̄_D(Π₁*) < P_D(Π₁*)`. -/
theorem genuineDetectionRate_lt_detectionRate_coherentRadar {x N_B τ lam α₀ αₖ αₗ : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) (hNB : N_B ∈ Set.Ioo (0 : ℝ) 1) (hτ : 1 - x ≤ τ)
    (hlam : 0 < lam) (h0k : α₀ ≠ αₖ) (h0l : α₀ ≠ αₗ) (hkl : αₖ ≠ αₗ) :
    genuineDetectionRate (coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ)
        (helstromProjection (coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ)
          (coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ) τ) lam <
      detectionRate (coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ)
        (helstromProjection (coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ)
          (coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ) τ) := by
  set ρ₀ := coherentRadarH0 (𝕜 := 𝕜) N_B α₀ αₖ
  set ρ₁ := coherentRadarH1 (𝕜 := 𝕜) x N_B α₀ αₖ αₗ
  set P := helstromProjection ρ₁ ρ₀ τ
  have hρ₁_dm : ρ₁.IsDensityMatrix :=
    isDensityMatrix_coherentRadarH1 ⟨hx.1.le, hx.2.le⟩ ⟨hNB.1.le, hNB.2.le⟩ α₀ αₖ αₗ
  have hρ₁_pos : ρ₁.PosDef := posDef_coherentRadarH1 hx hNB h0k h0l hkl
  have hρ₀_dm : ρ₀.IsDensityMatrix :=
    isDensityMatrix_coherentRadarH0 ⟨hNB.1.le, hNB.2.le⟩ α₀ αₖ
  have hP_herm : P.IsHermitian := isHermitian_helstromProjection ρ₁ ρ₀ τ
  have hP_proj : IsStarProjection P := isStarProjection_helstromProjection ρ₁ ρ₀ τ
  have hle : genuineDetectionRate ρ₁ P lam ≤ detectionRate ρ₁ P :=
    genuineDetectionRate_le_detectionRate hρ₁_dm hρ₁_pos hP_herm hlam
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hopt_dm : (optimalAttackerDensity1 ρ₁ P lam).IsDensityMatrix :=
    isDensityMatrix_optimalAttackerDensity1 ρ₁ hP_herm hlam.ne'
  have hcost_opt : attackerCostEReal ρ₁ ρ₀ lam (optimalAttackerDensity1 ρ₁ P lam)
      (optimalAttackerDensity0 ρ₀) P =
      attackerCostEReal ρ₁ ρ₀ lam ρ₁ ρ₀ P := by
    have h1 := attackerCostEReal_optimal_le hρ₁_dm hρ₁_pos hρ₀_dm hP_herm hlam hρ₁_dm hρ₀_dm
    have h2 : attackerCostEReal ρ₁ ρ₀ lam ρ₁ ρ₀ P ≤
        attackerCostEReal ρ₁ ρ₀ lam (optimalAttackerDensity1 ρ₁ P lam)
          (optimalAttackerDensity0 ρ₀) P := by
      rw [attackerCostEReal_def, Matrix.relativeEntropy_self, Matrix.relativeEntropy_self,
        add_zero, mul_zero, add_zero, attackerCostEReal_def, optimalAttackerDensity0_eq,
        Matrix.relativeEntropy_self, add_zero]
      have hrel_nn := hopt_dm.relativeEntropy_nonneg hρ₁_dm
      have hmul_nn : (0 : EReal) ≤ (lam : EReal) * Matrix.relativeEntropy
          (optimalAttackerDensity1 ρ₁ P lam) ρ₁ :=
        EReal.mul_nonneg (EReal.coe_nonneg.mpr hlam.le) hrel_nn
      have heq_tr : (RCLike.re (P * ρ₁).trace : EReal) =
          ((RCLike.re (P * optimalAttackerDensity1 ρ₁ P lam).trace : ℝ) : EReal) := by
        have := heq
        simp only [genuineDetectionRate_def, detectionRate_def] at this
        exact congrArg (fun t : ℝ ↦ (t : EReal)) this.symm
      rw [heq_tr]
      exact le_add_of_nonneg_right hmul_nn
    exact le_antisymm h1 h2
  have h_eq_ρ₁ : optimalAttackerDensity1 ρ₁ P lam = ρ₁ :=
    ((attackerCostEReal_eq_optimal_iff hρ₁_dm hρ₁_pos hρ₀_dm hP_herm hlam hρ₁_dm hρ₀_dm).mp
      hcost_opt.symm).1.symm
  have hlog : cfc Real.log (optimalAttackerDensity1 ρ₁ P lam) = cfc Real.log ρ₁ :=
    congrArg (cfc Real.log) h_eq_ρ₁
  have hH : (attackerHamiltonian ρ₁ P lam).IsHermitian :=
    isHermitian_attackerHamiltonian ρ₁ hP_herm lam
  rw [optimalAttackerDensity1_eq_gibbsDensity ρ₁ P hlam.ne', hH.cfc_log_gibbsDensity lam] at hlog
  set c : ℝ :=
    Real.log (RCLike.re (NormedSpace.exp (-(lam⁻¹ • attackerHamiltonian ρ₁ P lam))).trace)
  have hP_scalar : P = (-lam * c) • (1 : Matrix (Fin 3) (Fin 3) 𝕜) := by
    have h1 := congrArg (fun M : Matrix (Fin 3) (Fin 3) 𝕜 ↦ lam • (cfc Real.log ρ₁ - M)) hlog
    rw [sub_self, smul_zero, neg_inv_smul_attackerHamiltonian ρ₁ P hlam.ne'] at h1
    have h2 : lam • (cfc Real.log ρ₁ - (cfc Real.log ρ₁ - lam⁻¹ • P - c • 1)) =
        P + (lam * c) • (1 : Matrix (Fin 3) (Fin 3) 𝕜) := by
      have halg : cfc Real.log ρ₁ -
            (cfc Real.log ρ₁ - lam⁻¹ • P - c • (1 : Matrix (Fin 3) (Fin 3) 𝕜)) =
          lam⁻¹ • P + c • 1 := by abel
      rw [halg, smul_add, smul_smul, mul_inv_cancel₀ hlam.ne', one_smul, smul_smul]
    rw [h2] at h1
    rw [eq_neg_of_add_eq_zero_left h1, ← neg_smul]
    congr 1; ring
  have hP_sq : P * P = P := hP_proj.isIdempotentElem.eq
  rw [hP_scalar, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul] at hP_sq
  have hscalar_sq : (-lam * c) * (-lam * c) = -lam * c := by
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) 𝕜 ↦ RCLike.re (M 0 0)) hP_sq
    simpa [RCLike.real_smul_eq_coe_mul] using h00
  have h01 : -lam * c = 0 ∨ -lam * c = 1 := by
    have hfac : (-lam * c) * (-lam * c - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with hz | ho
    · exact Or.inl hz
    · exact Or.inr (sub_eq_zero.mp ho)
  rcases h01 with hz | ho
  · rw [hz, zero_smul] at hP_scalar
    exact helstromProjection_coherentRadar_ne_zero τ hx h0k h0l hkl hP_scalar
  · rw [ho, one_smul] at hP_scalar
    exact helstromProjection_coherentRadar_ne_one hNB hτ hP_scalar

end CoherentRadarProperties

/-! ### Section 2: Coherent-State Benchmark Game and High-Separation Fock Limit -/

section CoherentBenchmarkAndLimit

/-- Parameterized coherent-state quantum radar Stackelberg game on `Fin 3` with arbitrary
reflectivity `x ∈ [0, 1]`, environmental noise `N_B ∈ [0, 1]`, priors `c₀, c₁ > 0` (`c₁ + c₀ = 1`),
distortion penalty `lam > 0`, and coherent-state amplitudes `α₀, αₖ, αₗ : ℝ`. -/
def coherentRadarGame (𝕜 : Type*) [RCLike 𝕜] (x N_B c₀ c₁ lam : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hNB : N_B ∈ Set.Icc (0 : ℝ) 1)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc_sum : c₁ + c₀ = 1) (hlam : 0 < lam)
    (α₀ αₖ αₗ : ℝ) : QuantumMITMStackelbergGame 𝕜 (Fin 3) where
  ρ₀ := coherentRadarH0 N_B α₀ αₖ
  ρ₁ := coherentRadarH1 x N_B α₀ αₖ αₗ
  c₀ := c₀
  c₁ := c₁
  lam := lam
  hρ₀ := isDensityMatrix_coherentRadarH0 hNB α₀ αₖ
  hρ₁ := isDensityMatrix_coherentRadarH1 hx hNB α₀ αₖ αₗ
  hc₀ := hc₀
  hc₁ := hc₁
  hc_sum := hc_sum
  hlam := hlam

theorem coherentRadarGame_def (𝕜 : Type*) [RCLike 𝕜] (x N_B c₀ c₁ lam : ℝ)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hNB : N_B ∈ Set.Icc (0 : ℝ) 1)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hc_sum : c₁ + c₀ = 1) (hlam : 0 < lam)
    (α₀ αₖ αₗ : ℝ) :
    coherentRadarGame 𝕜 x N_B c₀ c₁ lam hx hNB hc₀ hc₁ hc_sum hlam α₀ αₖ αₗ =
      { ρ₀ := coherentRadarH0 N_B α₀ αₖ
        ρ₁ := coherentRadarH1 x N_B α₀ αₖ αₗ
        c₀ := c₀
        c₁ := c₁
        lam := lam
        hρ₀ := isDensityMatrix_coherentRadarH0 hNB α₀ αₖ
        hρ₁ := isDensityMatrix_coherentRadarH1 hx hNB α₀ αₖ αₗ
        hc₀ := hc₀
        hc₁ := hc₁
        hc_sum := hc_sum
        hlam := hlam } := by rfl

/-- Section 3 coherent-state quantum radar benchmark Stackelberg game (`N_B = 2 / 5`, `x = 9 / 10`,
equal priors `c₀ = c₁ = 1 / 2`, `lam > 0`) at mean photon numbers `0`, `k = 1`, `l = 2` (coherent
amplitudes `α₀ = 0`, `αₖ = 1`, `αₗ = √2`). -/
def coherentRadarBenchmarkGame (𝕜 : Type*) [RCLike 𝕜] {lam : ℝ} (hlam : 0 < lam) :
    QuantumMITMStackelbergGame 𝕜 (Fin 3) :=
  coherentRadarGame 𝕜 (9 / 10) (2 / 5) (1 / 2) (1 / 2) lam
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam
    0 1 (Real.sqrt 2)

theorem coherentRadarBenchmarkGame_def (𝕜 : Type*) [RCLike 𝕜] {lam : ℝ} (hlam : 0 < lam) :
    coherentRadarBenchmarkGame 𝕜 hlam =
      coherentRadarGame 𝕜 (9 / 10) (2 / 5) (1 / 2) (1 / 2) lam
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hlam
        0 1 (Real.sqrt 2) := by rfl

private lemma benchmark_amplitudes_ne :
    (0 : ℝ) ≠ 1 ∧ (0 : ℝ) ≠ Real.sqrt 2 ∧ (1 : ℝ) ≠ Real.sqrt 2 := by
  refine ⟨by norm_num, ?_, ?_⟩
  · intro h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    norm_num at hsq
  · intro h
    have hsq := congrArg (fun t : ℝ ↦ t ^ 2) h
    norm_num at hsq

/-- `coherentRadarBenchmarkGame` has a strictly positive definite target density `ρ₁`. -/
theorem posDef_coherentRadarBenchmarkGame (𝕜 : Type*) [RCLike 𝕜] {lam : ℝ} (hlam : 0 < lam) :
    (coherentRadarBenchmarkGame 𝕜 hlam).ρ₁.PosDef := by
  have ⟨h01, h02, h12⟩ := benchmark_amplitudes_ne
  exact posDef_coherentRadarH1 (by norm_num) (by norm_num) h01 h02 h12

/-- In `coherentRadarBenchmarkGame`, the true densities `ρ₁` and `ρ₀` do not commute, and `ρ₁`
does not commute with the detector's Helstrom optimal measurement `optimalMeasurement`. -/
theorem not_commute_coherentRadarBenchmarkGame (𝕜 : Type*) [RCLike 𝕜] {lam : ℝ}
    (hlam : 0 < lam) :
    (coherentRadarBenchmarkGame 𝕜 hlam).ρ₁ * (coherentRadarBenchmarkGame 𝕜 hlam).ρ₀ ≠
        (coherentRadarBenchmarkGame 𝕜 hlam).ρ₀ * (coherentRadarBenchmarkGame 𝕜 hlam).ρ₁ ∧
      (coherentRadarBenchmarkGame 𝕜 hlam).ρ₁ *
          (coherentRadarBenchmarkGame 𝕜 hlam).optimalMeasurement ≠
        (coherentRadarBenchmarkGame 𝕜 hlam).optimalMeasurement *
          (coherentRadarBenchmarkGame 𝕜 hlam).ρ₁ := by
  have ⟨h01, h02, h12⟩ := benchmark_amplitudes_ne
  refine ⟨not_commute_coherentRadarH1_H0 (𝕜 := 𝕜) (x := 9 / 10) (N_B := 2 / 5)
    (by norm_num) (by norm_num) h01 h02 h12, ?_⟩
  simpa [coherentRadarBenchmarkGame, coherentRadarGame,
    QuantumMITMStackelbergGame.optimalMeasurement_def,
    QuantumMITMStackelbergGame.priorOdds_def] using
    not_commute_coherentRadarH1_helstromProjection (𝕜 := 𝕜) (x := 9 / 10) (N_B := 2 / 5)
      (τ := (1 / 2 : ℝ) / (1 / 2)) (by norm_num) (by norm_num) (by norm_num) h01 h02 h12

/-- Unlike the orthonormal Fock limit (`P_F = 0`), the coherent-state benchmark radar has a
strictly positive counterfactual false-alarm rate `0 < P_F`. -/
theorem falseAlarmRate_coherentRadarBenchmarkGame_pos (𝕜 : Type*) [RCLike 𝕜] {lam : ℝ}
    (hlam : 0 < lam) :
    0 < falseAlarmRate (coherentRadarBenchmarkGame 𝕜 hlam).ρ₀
      (coherentRadarBenchmarkGame 𝕜 hlam).optimalMeasurement := by
  have ⟨h01, h02, h12⟩ := benchmark_amplitudes_ne
  have h := falseAlarmRate_coherentRadar_pos (𝕜 := 𝕜) (x := 9 / 10) (N_B := 2 / 5)
    (τ := (1 / 2 : ℝ) / (1 / 2)) (by norm_num) (by norm_num) h01 h02 h12
  simpa [coherentRadarBenchmarkGame, coherentRadarGame,
    QuantumMITMStackelbergGame.optimalMeasurement_def,
    QuantumMITMStackelbergGame.priorOdds_def] using h

/-- Strict separation `0 < P_F < P_D < 1` for `coherentRadarBenchmarkGame`. -/
theorem falseAlarmRate_lt_detectionRate_coherentRadarBenchmarkGame (𝕜 : Type*) [RCLike 𝕜]
    {lam : ℝ} (hlam : 0 < lam) :
    falseAlarmRate (coherentRadarBenchmarkGame 𝕜 hlam).ρ₀
        (coherentRadarBenchmarkGame 𝕜 hlam).optimalMeasurement <
      detectionRate (coherentRadarBenchmarkGame 𝕜 hlam).ρ₁
        (coherentRadarBenchmarkGame 𝕜 hlam).optimalMeasurement ∧
      detectionRate (coherentRadarBenchmarkGame 𝕜 hlam).ρ₁
        (coherentRadarBenchmarkGame 𝕜 hlam).optimalMeasurement < 1 := by
  have ⟨h01, h02, h12⟩ := benchmark_amplitudes_ne
  refine ⟨?_, ?_⟩
  · have h := falseAlarmRate_lt_detectionRate_coherentRadar (𝕜 := 𝕜)
      (x := 9 / 10) (N_B := 2 / 5) (by norm_num) h01 h02 h12
    simpa [coherentRadarBenchmarkGame, coherentRadarGame,
      QuantumMITMStackelbergGame.optimalMeasurement_def,
      QuantumMITMStackelbergGame.priorOdds_def] using h
  · have h := detectionRate_coherentRadar_lt_one (𝕜 := 𝕜) (x := 9 / 10) (N_B := 2 / 5)
      (τ := (1 / 2 : ℝ) / (1 / 2)) (by norm_num) (by norm_num) (by norm_num) h01 h02 h12
    simpa [coherentRadarBenchmarkGame, coherentRadarGame,
      QuantumMITMStackelbergGame.optimalMeasurement_def,
      QuantumMITMStackelbergGame.priorOdds_def] using h

/-- Strict two-sided attenuation bounds `P_D(Π₁*) * exp (-lam⁻¹) ≤ P̄_D(Π₁*) < P_D(Π₁*)` for
`coherentRadarBenchmarkGame`. -/
theorem genuineDetectionRate_strict_bounds_coherentRadarBenchmarkGame (𝕜 : Type*) [RCLike 𝕜]
    {lam : ℝ} (hlam : 0 < lam) :
    detectionRate (coherentRadarBenchmarkGame 𝕜 hlam).ρ₁
          (coherentRadarBenchmarkGame 𝕜 hlam).optimalMeasurement * Real.exp (-lam⁻¹) ≤
        genuineDetectionRate (coherentRadarBenchmarkGame 𝕜 hlam).ρ₁
          (coherentRadarBenchmarkGame 𝕜 hlam).optimalMeasurement lam ∧
      genuineDetectionRate (coherentRadarBenchmarkGame 𝕜 hlam).ρ₁
          (coherentRadarBenchmarkGame 𝕜 hlam).optimalMeasurement lam <
        detectionRate (coherentRadarBenchmarkGame 𝕜 hlam).ρ₁
          (coherentRadarBenchmarkGame 𝕜 hlam).optimalMeasurement := by
  have ⟨h01, h02, h12⟩ := benchmark_amplitudes_ne
  have hpos := posDef_coherentRadarBenchmarkGame 𝕜 hlam
  have hlower := ((coherentRadarBenchmarkGame 𝕜 hlam).fundamental_limit_detection_rate hpos).1
  have hlt := genuineDetectionRate_lt_detectionRate_coherentRadar (𝕜 := 𝕜)
    (x := 9 / 10) (N_B := 2 / 5) (τ := (1 / 2 : ℝ) / (1 / 2))
    (by norm_num) (by norm_num) (by norm_num) hlam h01 h02 h12
  exact ⟨hlower, by simpa [coherentRadarBenchmarkGame, coherentRadarGame,
    QuantumMITMStackelbergGame.optimalMeasurement_def,
    QuantumMITMStackelbergGame.priorOdds_def] using hlt⟩

/-- **End-to-end Kraus Stackelberg equilibrium on the non-orthogonal coherent-state quantum radar
benchmark** (`N_B = 2 / 5`, `x = 9 / 10`, `c₀ = c₁ = 1 / 2`, coherent mean photon numbers
`0, k = 1, l = 2`, `lam > 0`). -/
theorem exists_kraus_equilibrium_coherentRadarBenchmarkGame (𝕜 : Type*) [RCLike 𝕜] {lam : ℝ}
    (hlam : 0 < lam) :
    ∃ E₀ E₁ : (Fin 3 × Fin 3) → Matrix (Fin 3) (Fin 3) 𝕜,
      IsAttackerKrausPair E₀ E₁ ∧
      Matrix.krausChannel E₀ (coherentRadarBenchmarkGame 𝕜 hlam).ρ₀ =
        (coherentRadarBenchmarkGame 𝕜 hlam).optimalLeaderDensity0 ∧
      Matrix.krausChannel E₁ (coherentRadarBenchmarkGame 𝕜 hlam).ρ₁ =
        (coherentRadarBenchmarkGame 𝕜 hlam).optimalLeaderDensity1 ∧
      (∀ P : Matrix (Fin 3) (Fin 3) 𝕜, P.IsEffect →
        (coherentRadarBenchmarkGame 𝕜 hlam).detectorObjective
            (coherentRadarBenchmarkGame 𝕜 hlam).optimalMeasurement ≤
          (coherentRadarBenchmarkGame 𝕜 hlam).detectorObjective P) ∧
      (∀ F₀ F₁ : (Fin 3 × Fin 3) → Matrix (Fin 3) (Fin 3) 𝕜, IsAttackerKrausPair F₀ F₁ →
        (coherentRadarBenchmarkGame 𝕜 hlam).attackerObjectiveEReal
            (Matrix.krausChannel E₁ (coherentRadarBenchmarkGame 𝕜 hlam).ρ₁)
            (Matrix.krausChannel E₀ (coherentRadarBenchmarkGame 𝕜 hlam).ρ₀)
            (coherentRadarBenchmarkGame 𝕜 hlam).optimalMeasurement ≤
          (coherentRadarBenchmarkGame 𝕜 hlam).attackerObjectiveEReal
            (Matrix.krausChannel F₁ (coherentRadarBenchmarkGame 𝕜 hlam).ρ₁)
            (Matrix.krausChannel F₀ (coherentRadarBenchmarkGame 𝕜 hlam).ρ₀)
            (coherentRadarBenchmarkGame 𝕜 hlam).optimalMeasurement) ∧
      detectionRate (coherentRadarBenchmarkGame 𝕜 hlam).ρ₁
          (coherentRadarBenchmarkGame 𝕜 hlam).optimalMeasurement * Real.exp (-lam⁻¹) ≤
        genuineDetectionRate (coherentRadarBenchmarkGame 𝕜 hlam).ρ₁
          (coherentRadarBenchmarkGame 𝕜 hlam).optimalMeasurement lam ∧
      genuineDetectionRate (coherentRadarBenchmarkGame 𝕜 hlam).ρ₁
          (coherentRadarBenchmarkGame 𝕜 hlam).optimalMeasurement lam <
        detectionRate (coherentRadarBenchmarkGame 𝕜 hlam).ρ₁
          (coherentRadarBenchmarkGame 𝕜 hlam).optimalMeasurement := by
  rcases (coherentRadarBenchmarkGame 𝕜 hlam).exists_kraus_stackelberg_equilibrium
      (posDef_coherentRadarBenchmarkGame 𝕜 hlam) with
    ⟨E₀, E₁, hpair, hE₀, hE₁, hdet, hatt, _⟩
  exact ⟨E₀, E₁, hpair, hE₀, hE₁, hdet, hatt,
    genuineDetectionRate_strict_bounds_coherentRadarBenchmarkGame 𝕜 hlam⟩

/-! #### High-Separation Convergence to the Orthonormal Fock Limit -/

private lemma tendsto_coherentOverlap_scaled_atTop {β₁ β₂ : ℝ} (hne : β₁ ≠ β₂) :
    Filter.Tendsto (fun R : ℝ ↦ coherentOverlap (R * β₁) (R * β₂)) Filter.atTop (nhds 0) := by
  have hsq_pos : 0 < (β₁ - β₂) ^ 2 / 2 := by positivity
  have hlin : Filter.Tendsto (fun R : ℝ ↦ -((R * β₁ - R * β₂) ^ 2) / 2)
      Filter.atTop Filter.atBot := by
    have heq : (fun R : ℝ ↦ -((R * β₁ - R * β₂) ^ 2) / 2) =
        fun R : ℝ ↦ -(((β₁ - β₂) ^ 2 / 2) * R ^ 2) := by
      ext R; ring
    rw [heq]
    have hsq_atTop : Filter.Tendsto (fun R : ℝ ↦ R ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.2 fun b ↦ ⟨max b 1, fun R hR ↦ by
        have h1 : 1 ≤ R := (le_max_right b 1).trans hR
        have hb : b ≤ R := (le_max_left b 1).trans hR
        nlinarith⟩
    exact Filter.tendsto_neg_atTop_atBot.comp <| Filter.Tendsto.const_mul_atTop hsq_pos hsq_atTop
  simpa [coherentOverlap_def, Function.comp_def] using Real.tendsto_exp_atBot.comp hlin

private lemma tendsto_coherentMode1_atTop {𝕜 : Type*} [RCLike 𝕜] {βₖ : ℝ} (hβₖ : βₖ ≠ 0) :
    Filter.Tendsto (fun R : ℝ ↦ coherentMode1 (𝕜 := 𝕜) 0 (R * βₖ))
      Filter.atTop (nhds (EuclideanSpace.basisFun (Fin 3) 𝕜 1)) := by
  have hc0k : Filter.Tendsto (fun R : ℝ ↦ coherentOverlap 0 (R * βₖ)) Filter.atTop (nhds 0) := by
    simpa using tendsto_coherentOverlap_scaled_atTop hβₖ.symm
  have hsq : Filter.Tendsto (fun R : ℝ ↦ Real.sqrt (1 - (coherentOverlap 0 (R * βₖ)) ^ 2))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun R : ℝ ↦ 1 - (coherentOverlap 0 (R * βₖ)) ^ 2)
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (hc0k.pow 2)
    simpa using h1.sqrt
  have heq : (fun R : ℝ ↦ coherentMode1 (𝕜 := 𝕜) 0 (R * βₖ)) =
      fun R ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ (coherentMode1 (𝕜 := 𝕜) 0 (R * βₖ)).ofLp i) :=
    funext fun R ↦ (WithLp.toLp_ofLp 2 (coherentMode1 (𝕜 := 𝕜) 0 (R * βₖ))).symm
  rw [heq, show EuclideanSpace.basisFun (Fin 3) 𝕜 1 =
      WithLp.toLp 2 (fun i : Fin 3 ↦ (EuclideanSpace.basisFun (Fin 3) 𝕜 1).ofLp i) from
    (WithLp.toLp_ofLp 2 (EuclideanSpace.basisFun (Fin 3) 𝕜 1)).symm]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ 𝕜)).continuousAt.tendsto.comp ?_
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · simpa [Function.comp_def, RCLike.ofReal_zero] using
      ((RCLike.continuous_ofReal (K := 𝕜)).tendsto 0).comp hc0k
  · simpa [Function.comp_def, RCLike.ofReal_one] using
      ((RCLike.continuous_ofReal (K := 𝕜)).tendsto 1).comp hsq
  · simp

private lemma tendsto_coherentMode2_atTop {𝕜 : Type*} [RCLike 𝕜] {βₖ βₗ : ℝ}
    (hβₖ : βₖ ≠ 0) (hβₗ : βₗ ≠ 0) (hkl : βₖ ≠ βₗ) :
    Filter.Tendsto (fun R : ℝ ↦ coherentMode2 (𝕜 := 𝕜) 0 (R * βₖ) (R * βₗ))
      Filter.atTop (nhds (EuclideanSpace.basisFun (Fin 3) 𝕜 2)) := by
  have hc0k : Filter.Tendsto (fun R : ℝ ↦ coherentOverlap 0 (R * βₖ)) Filter.atTop (nhds 0) := by
    simpa using tendsto_coherentOverlap_scaled_atTop hβₖ.symm
  have hc0l : Filter.Tendsto (fun R : ℝ ↦ coherentOverlap 0 (R * βₗ)) Filter.atTop (nhds 0) := by
    simpa using tendsto_coherentOverlap_scaled_atTop hβₗ.symm
  have hckl : Filter.Tendsto (fun R : ℝ ↦ coherentOverlap (R * βₖ) (R * βₗ))
      Filter.atTop (nhds 0) :=
    tendsto_coherentOverlap_scaled_atTop hkl
  have hden : Filter.Tendsto (fun R : ℝ ↦ Real.sqrt (1 - (coherentOverlap 0 (R * βₖ)) ^ 2))
      Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun R : ℝ ↦ 1 - (coherentOverlap 0 (R * βₖ)) ^ 2)
        Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub (hc0k.pow 2)
    simpa using h1.sqrt
  have hc1 : Filter.Tendsto (fun R : ℝ ↦ coherentMode2Coord1 0 (R * βₖ) (R * βₗ))
      Filter.atTop (nhds 0) := by
    have hnum : Filter.Tendsto
        (fun R : ℝ ↦ coherentOverlap (R * βₖ) (R * βₗ) -
          coherentOverlap 0 (R * βₖ) * coherentOverlap 0 (R * βₗ))
        Filter.atTop (nhds 0) := by
      simpa using hckl.sub (hc0k.mul hc0l)
    have hdiv : Filter.Tendsto
        (fun R : ℝ ↦ (coherentOverlap (R * βₖ) (R * βₗ) -
          coherentOverlap 0 (R * βₖ) * coherentOverlap 0 (R * βₗ)) /
          Real.sqrt (1 - (coherentOverlap 0 (R * βₖ)) ^ 2))
        Filter.atTop (nhds (0 / 1)) := hnum.div hden one_ne_zero
    rw [zero_div] at hdiv
    exact hdiv.congr fun R ↦ (coherentMode2Coord1_def 0 (R * βₖ) (R * βₗ)).symm
  have hc2 : Filter.Tendsto
      (fun R : ℝ ↦ Real.sqrt (1 - (coherentOverlap 0 (R * βₗ)) ^ 2 -
        (coherentMode2Coord1 0 (R * βₖ) (R * βₗ)) ^ 2))
      Filter.atTop (nhds 1) := by
    have hrad : Filter.Tendsto
        (fun R : ℝ ↦ 1 - (coherentOverlap 0 (R * βₗ)) ^ 2 -
          (coherentMode2Coord1 0 (R * βₖ) (R * βₗ)) ^ 2)
        Filter.atTop (nhds 1) := by
      simpa using (tendsto_const_nhds.sub (hc0l.pow 2)).sub (hc1.pow 2)
    simpa using hrad.sqrt
  have heq : (fun R : ℝ ↦ coherentMode2 (𝕜 := 𝕜) 0 (R * βₖ) (R * βₗ)) =
      fun R ↦ WithLp.toLp 2 (fun i : Fin 3 ↦
        (coherentMode2 (𝕜 := 𝕜) 0 (R * βₖ) (R * βₗ)).ofLp i) :=
    funext fun R ↦ (WithLp.toLp_ofLp 2 (coherentMode2 (𝕜 := 𝕜) 0 (R * βₖ) (R * βₗ))).symm
  rw [heq, show EuclideanSpace.basisFun (Fin 3) 𝕜 2 =
      WithLp.toLp 2 (fun i : Fin 3 ↦ (EuclideanSpace.basisFun (Fin 3) 𝕜 2).ofLp i) from
    (WithLp.toLp_ofLp 2 (EuclideanSpace.basisFun (Fin 3) 𝕜 2)).symm]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ 𝕜)).continuousAt.tendsto.comp ?_
  rw [tendsto_pi_nhds]
  intro i
  fin_cases i
  · simpa [Function.comp_def, RCLike.ofReal_zero] using
      ((RCLike.continuous_ofReal (K := 𝕜)).tendsto 0).comp hc0l
  · simpa [Function.comp_def, RCLike.ofReal_zero] using
      ((RCLike.continuous_ofReal (K := 𝕜)).tendsto 0).comp hc1
  · simpa [Function.comp_def, RCLike.ofReal_one] using
      ((RCLike.continuous_ofReal (K := 𝕜)).tendsto 1).comp hc2

private lemma tendsto_ketBra_of_tendsto {𝕜 n : Type*} [RCLike 𝕜] {ι : Type*} {l : Filter ι}
    {v : ι → EuclideanSpace 𝕜 n} {v₀ : EuclideanSpace 𝕜 n} (hv : Filter.Tendsto v l (nhds v₀)) :
    Filter.Tendsto (fun i ↦ Matrix.ketBra (v i)) l (nhds (Matrix.ketBra v₀)) := by
  change Filter.Tendsto (fun (i : ι) (a b : n) ↦ Matrix.ketBra (v i) a b) l
    (nhds (fun a b ↦ Matrix.ketBra v₀ a b))
  rw [tendsto_pi_nhds]
  intro a
  rw [tendsto_pi_nhds]
  intro b
  have ha : Filter.Tendsto (fun i ↦ (v i).ofLp a) l (nhds (v₀.ofLp a)) :=
    ((_root_.continuous_apply a).comp
      (PiLp.continuous_ofLp 2 (fun _ : n ↦ 𝕜))).continuousAt.tendsto.comp hv
  have hb : Filter.Tendsto (fun i ↦ (v i).ofLp b) l (nhds (v₀.ofLp b)) :=
    ((_root_.continuous_apply b).comp
      (PiLp.continuous_ofLp 2 (fun _ : n ↦ 𝕜))).continuousAt.tendsto.comp hv
  simpa [Matrix.ketBra_apply] using ha.mul (continuous_star.tendsto _ |>.comp hb)

/-- In the high-separation limit `R → +∞` (`α₀ = 0`, `αₖ = R * βₖ` with `βₖ ≠ 0`), the
non-orthogonal coherent-state null density `coherentRadarH0` converges to the orthonormal Fock
density `radarDensityH0 N_B 0 1`. -/
theorem tendsto_coherentRadarH0_atTop {𝕜 : Type*} [RCLike 𝕜] (N_B : ℝ) {βₖ : ℝ}
    (hβₖ : βₖ ≠ 0) :
    Filter.Tendsto (fun R : ℝ ↦ coherentRadarH0 (𝕜 := 𝕜) N_B 0 (R * βₖ))
      Filter.atTop (nhds (radarDensityH0 (𝕜 := 𝕜) N_B 0 1)) := by
  rw [← radarStateH0_basisFun (𝕜 := 𝕜) N_B 0 1]
  have h1 := tendsto_ketBra_of_tendsto (tendsto_coherentMode1_atTop (𝕜 := 𝕜) hβₖ)
  have h0 : Filter.Tendsto
      (fun _ : ℝ ↦
        ((1 - N_B : ℝ) • Matrix.ketBra (coherentMode0 : EuclideanSpace 𝕜 (Fin 3))))
      Filter.atTop
      (nhds ((1 - N_B : ℝ) • Matrix.ketBra (EuclideanSpace.basisFun (Fin 3) 𝕜 0))) := by
    rw [coherentMode0_eq_basisFun]
    exact tendsto_const_nhds
  simpa [coherentRadarH0_def, radarStateH0_def] using
    h0.add (tendsto_const_nhds.smul h1)

/-- In the high-separation limit `R → +∞` (`α₀ = 0`, `αₖ = R * βₖ`, `αₗ = R * βₗ` with
`βₖ, βₗ ≠ 0` and `βₖ ≠ βₗ`), the non-orthogonal coherent-state alternative density `coherentRadarH1`
converges to the orthonormal Fock density `radarDensityH1 x N_B 0 1 2`. -/
theorem tendsto_coherentRadarH1_atTop {𝕜 : Type*} [RCLike 𝕜] (x N_B : ℝ) {βₖ βₗ : ℝ}
    (hβₖ : βₖ ≠ 0) (hβₗ : βₗ ≠ 0) (hkl : βₖ ≠ βₗ) :
    Filter.Tendsto (fun R : ℝ ↦ coherentRadarH1 (𝕜 := 𝕜) x N_B 0 (R * βₖ) (R * βₗ))
      Filter.atTop (nhds (radarDensityH1 (𝕜 := 𝕜) x N_B 0 1 2)) := by
  rw [← radarStateH1_basisFun (𝕜 := 𝕜) x N_B 0 1 2, radarStateH1_def, radarStateH0_basisFun]
  have hH0 := tendsto_coherentRadarH0_atTop (𝕜 := 𝕜) N_B hβₖ
  have h2 := tendsto_ketBra_of_tendsto (tendsto_coherentMode2_atTop (𝕜 := 𝕜) hβₖ hβₗ hkl)
  simpa [coherentRadarH1_def, radarStateH1_def, ← coherentRadarH0_def] using
    (tendsto_const_nhds.smul hH0).add (tendsto_const_nhds.smul h2)

end CoherentBenchmarkAndLimit

end Papers.arxiv_2211_02228
