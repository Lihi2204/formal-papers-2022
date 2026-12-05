module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marie Badreau, Frédéric Proïa, "Consistency
   and asymptotic normality in a class of nearly unstable processes", arXiv:2211.03385,
   https://arxiv.org/abs/2211.03385. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Marie Badreau and Frédéric Proïa,
"Consistency and asymptotic normality in a class of nearly unstable processes",
arXiv:2211.03385 (v2), https://arxiv.org/abs/2211.03385. Original paper copyright (c) 2022
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03385.HorizonMoments

import Papers.arxiv_2211_03385.Convergence
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Convergence in Probability of the Renormalized Empirical Gram Matrix

This module establishes the convergence in probability of the anisotropically renormalized
empirical Gram matrix `V_n^{1/2} P_n⁻¹ (S_{n, m_n - 1} / m_n) (P_n⁻¹)ᵀ V_n^{1/2}` to the
asymptotic precision matrix `H` (`\label{CvgSnRenorm}`, eq. `(3.15)`) at general proportional
horizons `m_n / n → r > 0` as well as at the full sample size `m_n = n`, from Section 3.3 of
Marie Badreau and Frédéric Proïa, *Consistency and asymptotic normality in a class of nearly
unstable processes* (`arXiv:2211.03385v2`).

## Main declarations

* `tendsto_measureReal_arRenormGramComplex_horizon`: convergence in probability of
  `arRenormGramComplex θSeq lam Φ₀ ε n (m n)` to `arPrecisionComplex lam σSq` whenever
  `m n / n → r > 0`.
* `tendsto_measureReal_arRenormGramComplex`: specialization at `m_n = n` (`\label{CvgSnRenorm}`).
* `tendsto_measureReal_arRenormGramReal`: real-spectrum specialization
  `arRenormGramReal θSeq lam Φ₀ ε n n → arPrecisionReal lam σSq`.

## Source correspondence

* Section 3.3 (`\label{CvgSnRenorm}`): `tendsto_measureReal_arRenormGramComplex_horizon`,
  `tendsto_measureReal_arRenormGramComplex`, `tendsto_measureReal_arRenormGramReal`.

## Formalization notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set Topology WithLp
open scoped ENNReal Kronecker Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2211_03385

section RenormGramConvergence

private lemma tendsto_measureReal_mulVec_ge_of_tendsto_matrix_complex {ι : Type*}
    [Fintype ι] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {M : ℕ → Matrix ι ι ℂ} {M₀ : Matrix ι ι ℂ}
    {X : ℕ → Ω → ι → ℂ} {X₀ : ι → ℂ}
    (hM : Tendsto M atTop (𝓝 M₀))
    (hX : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ ‖WithLp.toLp 2 (X n ω - X₀)‖}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ ≤ ‖WithLp.toLp 2 ((M n).mulVec (X n ω) - M₀.mulVec X₀)‖})
      atTop (𝓝 0) := by
  let K : ℝ := ‖M₀‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  have hM_norm : Tendsto (fun n ↦ ‖M n - M₀‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hM
  have hM_bdd : ∀ᶠ n in atTop, ‖M n‖ ≤ K := by
    filter_upwards [(hM.norm).eventually (gt_mem_nhds (lt_add_one ‖M₀‖))] with n hn using hn.le
  have hM_X₀ : ∀ᶠ n in atTop, ‖M n - M₀‖ * ‖WithLp.toLp 2 X₀‖ < δ / 2 := by
    have hprod : Tendsto (fun n ↦ ‖M n - M₀‖ * ‖WithLp.toLp 2 X₀‖) atTop (𝓝 0) := by
      simpa using hM_norm.mul_const ‖WithLp.toLp 2 X₀‖
    exact hprod.eventually (gt_mem_nhds (half_pos hδ))
  have hnorm_mulVec : ∀ (N : Matrix ι ι ℂ) (u : ι → ℂ),
      ‖WithLp.toLp 2 (N.mulVec u)‖ ≤ ‖N‖ * ‖WithLp.toLp 2 u‖ := by
    intro N u
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Matrix.frobenius_norm_def,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Real.sqrt_le_sqrt ?_
    calc
      ∑ i : ι, ‖N.mulVec u i‖ ^ 2
        ≤ ∑ i : ι, (∑ j : ι, ‖N i j‖ ^ 2) * (∑ j : ι, ‖u j‖ ^ 2) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            calc
              ‖N.mulVec u i‖ ^ 2
                ≤ (∑ j : ι, ‖N i j‖ * ‖u j‖) ^ 2 := by
                    refine sq_le_sq.mpr ?_
                    rw [abs_of_nonneg (norm_nonneg _),
                      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦
                        mul_nonneg (norm_nonneg _) (norm_nonneg _))]
                    simpa [Matrix.mulVec, dotProduct] using
                      norm_sum_le (Finset.univ : Finset ι) (fun j ↦ N i j * u j)
              _ ≤ (∑ j : ι, ‖N i j‖ ^ 2) * (∑ j : ι, ‖u j‖ ^ 2) :=
                    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
                      (fun j ↦ ‖N i j‖) (fun j ↦ ‖u j‖)
      _ = (∑ i : ι, ∑ j : ι, ‖N i j‖ ^ (2 : ℝ)) * ∑ j : ι, ‖u j‖ ^ 2 := by
            simp only [Real.rpow_two, ← Finset.sum_mul]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (hX (by positivity : 0 < δ / (2 * K)))
  filter_upwards [hM_bdd, hM_X₀] with n hnK hnX₀
  refine measureReal_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hsplit :
      WithLp.toLp 2 ((M n).mulVec (X n ω) - M₀.mulVec X₀) =
        WithLp.toLp 2 ((M n).mulVec (X n ω - X₀)) +
          WithLp.toLp 2 ((M n - M₀).mulVec X₀) := by
    ext i; simp [Matrix.mulVec_sub, Matrix.sub_mulVec]
  have h1 : ‖WithLp.toLp 2 ((M n).mulVec (X n ω - X₀))‖ ≤ K * ‖WithLp.toLp 2 (X n ω - X₀)‖ :=
    (hnorm_mulVec (M n) (X n ω - X₀)).trans (mul_le_mul_of_nonneg_right hnK (norm_nonneg _))
  have h2 : ‖WithLp.toLp 2 ((M n - M₀).mulVec X₀)‖ < δ / 2 :=
    (hnorm_mulVec (M n - M₀) X₀).trans_lt hnX₀
  have htri : ‖WithLp.toLp 2 ((M n).mulVec (X n ω) - M₀.mulVec X₀)‖ ≤
      K * ‖WithLp.toLp 2 (X n ω - X₀)‖ + ‖WithLp.toLp 2 ((M n - M₀).mulVec X₀)‖ := by
    rw [hsplit]; exact (norm_add_le _ _).trans (add_le_add_left h1 _)
  rw [div_le_iff₀' (by positivity : 0 < 2 * K)]
  linarith

private lemma tendsto_measureReal_add_ge_of_tendsto_complex {ι : Type*} [Fintype ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X Y : ℕ → Ω → ι → ℂ} {X₀ Y₀ : ι → ℂ}
    (hX : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ ‖WithLp.toLp 2 (X n ω - X₀)‖}) atTop (𝓝 0))
    (hY : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ ‖WithLp.toLp 2 (Y n ω - Y₀)‖}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ ≤ ‖WithLp.toLp 2 ((X n ω + Y n ω) - (X₀ + Y₀))‖})
      atTop (𝓝 0) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hsum : Tendsto (fun n ↦
      P.real {ω | δ / 2 ≤ ‖WithLp.toLp 2 (X n ω - X₀)‖} +
        P.real {ω | δ / 2 ≤ ‖WithLp.toLp 2 (Y n ω - Y₀)‖}) atTop (𝓝 0) := by
    simpa only [add_zero] using (hX hδ2).add (hY hδ2)
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) hsum
  let S₁ : Set Ω := {ω | δ / 2 ≤ ‖WithLp.toLp 2 (X n ω - X₀)‖}
  let S₂ : Set Ω := {ω | δ / 2 ≤ ‖WithLp.toLp 2 (Y n ω - Y₀)‖}
  refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_union_le S₁ S₂)
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  have h1 : ‖WithLp.toLp 2 (X n ω - X₀)‖ < δ / 2 := lt_of_not_ge hnot.1
  have h2 : ‖WithLp.toLp 2 (Y n ω - Y₀)‖ < δ / 2 := lt_of_not_ge hnot.2
  have htri : ‖WithLp.toLp 2 ((X n ω + Y n ω) - (X₀ + Y₀))‖ ≤
      ‖WithLp.toLp 2 (X n ω - X₀)‖ + ‖WithLp.toLp 2 (Y n ω - Y₀)‖ := by
    have hsplit : WithLp.toLp 2 ((X n ω + Y n ω) - (X₀ + Y₀)) =
        WithLp.toLp 2 (X n ω - X₀) + WithLp.toLp 2 (Y n ω - Y₀) := by
      ext i; simp; ring
    rw [hsplit]
    exact norm_add_le _ _
  exact not_le_of_gt (by linarith : ‖WithLp.toLp 2 ((X n ω + Y n ω) - (X₀ + Y₀))‖ < δ) hω

private lemma tendsto_measureReal_four_mulVec_add_complex {ι : Type*}
    [Fintype ι] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {M₁ M₂ M₃ M₄ : ℕ → Matrix ι ι ℂ}
    {M₁₀ M₂₀ M₃₀ M₄₀ : Matrix ι ι ℂ}
    {X₁ X₂ X₃ X₄ : ℕ → Ω → ι → ℂ}
    {X₁₀ X₂₀ X₃₀ X₄₀ : ι → ℂ}
    (hM₁ : Tendsto M₁ atTop (𝓝 M₁₀)) (hM₂ : Tendsto M₂ atTop (𝓝 M₂₀))
    (hM₃ : Tendsto M₃ atTop (𝓝 M₃₀)) (hM₄ : Tendsto M₄ atTop (𝓝 M₄₀))
    (hX₁ : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ ‖WithLp.toLp 2 (X₁ n ω - X₁₀)‖}) atTop (𝓝 0))
    (hX₂ : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ ‖WithLp.toLp 2 (X₂ n ω - X₂₀)‖}) atTop (𝓝 0))
    (hX₃ : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ ‖WithLp.toLp 2 (X₃ n ω - X₃₀)‖}) atTop (𝓝 0))
    (hX₄ : ∀ {ε : ℝ}, 0 < ε →
      Tendsto (fun n ↦ P.real {ω | ε ≤ ‖WithLp.toLp 2 (X₄ n ω - X₄₀)‖}) atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n ↦ P.real {ω | δ ≤
      ‖WithLp.toLp 2 (((M₁ n).mulVec (X₁ n ω) +
        (M₂ n).mulVec (X₂ n ω) +
        (M₃ n).mulVec (X₃ n ω) +
        (M₄ n).mulVec (X₄ n ω)) -
        (M₁₀.mulVec X₁₀ + M₂₀.mulVec X₂₀ + M₃₀.mulVec X₃₀ + M₄₀.mulVec X₄₀))‖})
      atTop (𝓝 0) :=
  tendsto_measureReal_add_ge_of_tendsto_complex
    (tendsto_measureReal_add_ge_of_tendsto_complex
      (tendsto_measureReal_add_ge_of_tendsto_complex
        (tendsto_measureReal_mulVec_ge_of_tendsto_matrix_complex hM₁ hX₁)
        (tendsto_measureReal_mulVec_ge_of_tendsto_matrix_complex hM₂ hX₂))
      (tendsto_measureReal_mulVec_ge_of_tendsto_matrix_complex hM₃ hX₃))
    (tendsto_measureReal_mulVec_ge_of_tendsto_matrix_complex hM₄ hX₄) hδ

/-- **Renormalized empirical Gram convergence at general proportional horizons**
(`m_n / n → r > 0`):
under `(H₁)`, `(H₂₁)`, `(H₃)`, and `IsNearlyUnstableNoise`,
`arRenormGramComplex θSeq lam Φ₀ ε n (m n)` converges in `P.real`-probability to
`arPrecisionComplex lam σSq` whenever `m n / n → r > 0`. -/
theorem tendsto_measureReal_arRenormGramComplex_horizon {p : ℕ} [NeZero p]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v)
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq)
    {m : ℕ → ℕ} {r : ℝ} (hr : 0 < r)
    (hm : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 r))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
      ‖arRenormGramComplex θSeq lam Φ₀ ε n (m n) ω - arPrecisionComplex lam σSq‖})
      atTop (𝓝 0) := by
  have hH1' := isHypH1_iff.mp hH1
  have hH3' := isHypH3_iff.mp hH3
  let A : ℕ → Matrix (Fin p) (Fin p) ℝ := fun k ↦ arCompanion (θSeq k)
  let ρ : ℕ → ℝ := fun n ↦ realSpectralRadius (A n)
  let μ : ℕ → Fin p → ℂ := fun n ↦ arEigenBranch θSeq lam n
  obtain ⟨n₀, hn₀, _, _, C_pow, hC_pow, hdiag_all⟩ :=
    exists_arEigenBranch_diag_and_frobenius_bounds hH1 hH3
  have hbound : ∃ n₁ : ℕ, ∃ C : ℝ, 0 < C ∧
      ∀ n > n₁, 0 ≤ ρ n ∧ ρ n < 1 ∧ ∀ k : ℕ, ‖A n ^ k‖ ≤ C * ρ n ^ k :=
    ⟨n₀, C_pow, hC_pow, fun n hn ↦
      ⟨realSpectralRadius_nonneg _, hH3'.2.1 n (hn₀.trans hn.le), (hdiag_all n hn).2.2.2.2.2.2.2⟩⟩
  have hm_ge : ∀ᶠ n : ℕ in atTop, 1 ≤ m n := by
    filter_upwards [eventually_ge_atTop 1, hm.eventually (lt_mem_nhds (half_lt_self hr))] with
      n hn hmn
    have hpos_r : 0 < (m n : ℝ) / (n : ℝ) := (half_pos hr).trans hmn
    have hm_pos : 0 < (m n : ℝ) := (div_pos_iff_of_pos_right (Nat.cast_pos.mpr hn)).mp hpos_r
    exact Nat.succ_le_of_lt (Nat.cast_pos.mp hm_pos)
  have hr_lim : Tendsto (fun n : ℕ ↦ (1 - ρ n)⁻¹ / (m n : ℝ)) atTop (𝓝 0) := by
    have hev : ∀ᶠ n in atTop, (1 - ρ n)⁻¹ / (m n : ℝ) =
        ((v n / (n : ℝ)) / c) / ((m n : ℝ) / (n : ℝ)) := by
      filter_upwards [eventually_ge_atTop 1, hm_ge] with n hn hmn
      have hρ_eq : 1 - ρ n = c / v n := by dsimp [ρ, A]; linarith [hH3'.2.2.1 n hn]
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      have hm_ne : (m n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hmn).ne'
      rw [hρ_eq, inv_div]
      field_simp [hH3'.1.ne', hn_ne, hm_ne]
    have hdiv := (hH3'.2.2.2.2.div_const c).div hm hr.ne'
    rw [zero_div, zero_div] at hdiv
    exact hdiv.congr' (hev.mono fun _ h ↦ h.symm)
  generalize hM₁_def :
      (fun n : ℕ ↦ arKroneckerRate (1 - ρ n) (arEigenMatrix (μ n)) *
        (varKroneckerSub ((A n).map Complex.ofReal))⁻¹) = M₁
  let M₁₀ : Matrix (Fin p × Fin p) (Fin p × Fin p) ℂ := arKroneckerRateInvLimit lam
  have hM₁_lim : Tendsto M₁ atTop (𝓝 M₁₀) := by
    rw [← hM₁_def]; exact tendsto_arKroneckerRate_mul_inv_varKroneckerSub hH1 hH21 hH3
  generalize hM₂_def :
      (fun n : ℕ ↦ M₁ n * ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (A n).map Complex.ofReal)) = M₂
  let M₂₀ : Matrix (Fin p × Fin p) (Fin p × Fin p) ℂ :=
    M₁₀ * ((1 : Matrix (Fin p) (Fin p) ℂ) ⊗ₖ (arCompanion θ).map Complex.ofReal)
  have hAc_lim : Tendsto (fun n ↦ (A n).map Complex.ofReal) atTop
      (𝓝 ((arCompanion θ).map Complex.ofReal)) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    exact (Complex.continuous_ofReal.tendsto _).comp
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hH1'.1) i)) j)
  have hM₂_lim : Tendsto M₂ atTop (𝓝 M₂₀) := by
    rw [← hM₂_def]
    refine hM₁_lim.mul (tendsto_pi_nhds.mpr fun ij ↦ tendsto_pi_nhds.mpr fun kl ↦ ?_)
    rw [Matrix.kroneckerMap_apply]
    exact tendsto_const_nhds.mul
      ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hAc_lim) ij.2)) kl.2)
  generalize hM₃_def :
      (fun n : ℕ ↦ M₁ n * ((A n).map Complex.ofReal ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ))) = M₃
  let M₃₀ : Matrix (Fin p × Fin p) (Fin p × Fin p) ℂ :=
    M₁₀ * ((arCompanion θ).map Complex.ofReal ⊗ₖ (1 : Matrix (Fin p) (Fin p) ℂ))
  have hM₃_lim : Tendsto M₃ atTop (𝓝 M₃₀) := by
    rw [← hM₃_def]
    refine hM₁_lim.mul (tendsto_pi_nhds.mpr fun ij ↦ tendsto_pi_nhds.mpr fun kl ↦ ?_)
    rw [Matrix.kroneckerMap_apply]
    exact ((tendsto_pi_nhds.mp ((tendsto_pi_nhds.mp hAc_lim) ij.1)) kl.1).mul
      tendsto_const_nhds
  have hnorm_ofReal_vec : ∀ (N : Matrix (Fin p) (Fin p) ℝ),
      ‖WithLp.toLp 2 ((N.map Complex.ofReal).vec - 0)‖ = ‖N‖ := fun N ↦ by
    rw [sub_zero, ← frobenius_norm_map_eq N Complex.ofReal Complex.norm_real,
      EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    congr 1
    simp only [Matrix.vec, Real.rpow_two, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
  have hm_top : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop]; intro B
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hm.eventually (lt_mem_nhds (half_lt_self hr)))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 * (B : ℝ) / r)
    refine ⟨max (max N₁ N₂) 1, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans (le_max_left _ 1) |>.trans hn
    have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans (le_max_left _ 1) |>.trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ 1).trans hn))
    have hrat : r / 2 < (m n : ℝ) / (n : ℝ) := hN₁ n hn1
    have hm_gt : (B : ℝ) < (m n : ℝ) := by
      have h1 : (r / 2) * (n : ℝ) < (m n : ℝ) := (lt_div_iff₀ hn_pos).mp hrat
      have h2 : 2 * (B : ℝ) / r < (n : ℝ) := hN₂.trans_le (Nat.cast_le.mpr hn2)
      have h3 : 2 * (B : ℝ) < (n : ℝ) * r := (div_lt_iff₀ hr).mp h2
      linarith
    exact Nat.le_of_lt (Nat.cast_lt.mp hm_gt)
  have hT_lim : ∀ {ε' : ℝ}, 0 < ε' →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε' ≤
        ‖WithLp.toLp 2 ((((m n : ℝ)⁻¹ • varIsolTermHorizon A Φ₀ ε n (m n) ω).map
          Complex.ofReal).vec - 0)‖}) atTop (𝓝 0) := by
    intro ε' hε'
    simpa only [hnorm_ofReal_vec] using
      tendsto_measureReal_inv_smul_varIsolTermHorizon hNoise A hbound hr hm hr_lim hε'
  have hZ_lim : ∀ {ε' : ℝ}, 0 < ε' →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε' ≤
        ‖WithLp.toLp 2 ((((m n : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n) ω).map
          Complex.ofReal).vec - 0)‖}) atTop (𝓝 0) := by
    intro ε' hε'
    simpa only [hnorm_ofReal_vec] using
      tendsto_measureReal_inv_smul_varMartTermHorizon hNoise A hbound hr hm hr_lim hε'
  have hZt_lim : ∀ {ε' : ℝ}, 0 < ε' →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε' ≤
        ‖WithLp.toLp 2 ((((m n : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n) ω)ᵀ.map
          Complex.ofReal).vec - 0)‖}) atTop (𝓝 0) := by
    intro ε' hε'
    have hnorm_eq : ∀ (n : ℕ) ω,
        ‖WithLp.toLp 2 ((((m n : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n) ω)ᵀ.map
          Complex.ofReal).vec - 0)‖ =
          ‖(m n : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n) ω‖ := fun n ω ↦ by
      rw [hnorm_ofReal_vec, Matrix.frobenius_norm_transpose]
    simpa only [hnorm_eq] using
      tendsto_measureReal_inv_smul_varMartTermHorizon hNoise A hbound hr hm hr_lim hε'
  have hL_lim : ∀ {ε' : ℝ}, 0 < ε' →
      Tendsto (fun n : ℕ ↦ P.real {ω | ε' ≤
        ‖WithLp.toLp 2 ((((m n : ℝ)⁻¹ • varNoiseCov p ε (m n) ω).map Complex.ofReal).vec -
          ((σSq : ℂ) • (arProjFirst p ℂ).vec))‖}) atTop (𝓝 0) := by
    intro ε' hε'
    have hnorm_eq : ∀ (n : ℕ) ω,
        ‖WithLp.toLp 2 ((((m n : ℝ)⁻¹ • varNoiseCov p ε (m n) ω).map Complex.ofReal).vec -
          ((σSq : ℂ) • (arProjFirst p ℂ).vec))‖ =
          ‖(m n : ℝ)⁻¹ • varNoiseCov p ε (m n) ω - σSq • Matrix.single 0 0 1‖ := fun n ω ↦ by
      have hmap_sub :
          (((m n : ℝ)⁻¹ • varNoiseCov p ε (m n) ω).map Complex.ofReal).vec -
            ((σSq : ℂ) • (arProjFirst p ℂ).vec) =
          (((m n : ℝ)⁻¹ • varNoiseCov p ε (m n) ω -
            σSq • Matrix.single 0 0 1).map Complex.ofReal).vec - 0 := by
        rw [sub_zero]
        ext ij
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.vec, Matrix.map_apply,
          Matrix.sub_apply, Matrix.smul_apply, arProjFirst_apply, Matrix.single_apply,
          Complex.ofReal_sub, Complex.ofReal_mul]
        by_cases hij : ij.2 = 0 ∧ ij.1 = 0
        · rcases hij with ⟨h1, h2⟩; simp [h1, h2]
        · simp [hij, eq_comm]
      rw [hmap_sub]
      exact hnorm_ofReal_vec
        ((m n : ℝ)⁻¹ • varNoiseCov p ε (m n) ω - σSq • Matrix.single 0 0 1)
    simp_rw [hnorm_eq]
    exact (hNoise.tendsto_measureReal_inv_smul_varNoiseCov hε').comp hm_top
  have hsum_vec :=
    tendsto_measureReal_four_mulVec_add_complex
      hM₁_lim hM₂_lim hM₃_lim hM₁_lim hT_lim hZ_lim hZt_lim hL_lim hδ
  have hlim_rhs :
      M₁₀.mulVec 0 + M₂₀.mulVec 0 + M₃₀.mulVec 0 +
          M₁₀.mulVec ((σSq : ℂ) • (arProjFirst p ℂ).vec) =
        (arPrecisionComplex lam σSq).vec := by
    simp only [Matrix.mulVec_zero, add_zero, zero_add, M₁₀]
    rw [Matrix.mulVec_smul, ← unvec_smul_arKroneckerRateInvLimit_mulVec lam σSq, vec_unvec]
  have hev_decomp : ∀ᶠ n in atTop,
      P.real {ω | δ ≤
        ‖arRenormGramComplex θSeq lam Φ₀ ε n (m n) ω - arPrecisionComplex lam σSq‖} =
      P.real {ω | δ ≤
        ‖WithLp.toLp 2 ((((M₁ n).mulVec
            (((m n : ℝ)⁻¹ • varIsolTermHorizon A Φ₀ ε n (m n) ω).map Complex.ofReal).vec) +
          (M₂ n).mulVec
            (((m n : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n) ω).map Complex.ofReal).vec +
          (M₃ n).mulVec
            (((m n : ℝ)⁻¹ • varMartTermHorizon A Φ₀ ε n (m n) ω)ᵀ.map Complex.ofReal).vec +
          (M₁ n).mulVec
            (((m n : ℝ)⁻¹ • varNoiseCov p ε (m n) ω).map Complex.ofReal).vec) -
          (M₁₀.mulVec 0 + M₂₀.mulVec 0 + M₃₀.mulVec 0 +
            M₁₀.mulVec ((σSq : ℂ) • (arProjFirst p ℂ).vec)))‖} := by
    filter_upwards [eventually_gt_atTop n₀, hm_ge] with n hn hm1
    have hB_real : IsUnit (1 - A n ⊗ₖ A n) := by
      simpa only [varKroneckerSub_def] using
        isUnit_varKroneckerSub_of_realSpectralRadius_lt_one (hH3'.2.1 n (hn₀.trans hn.le))
    have hB_c : IsUnit (1 - (A n).map Complex.ofReal ⊗ₖ (A n).map Complex.ofReal) := by
      rw [Matrix.isUnit_iff_isUnit_det] at hB_real ⊢
      rw [isUnit_iff_ne_zero] at hB_real ⊢
      intro hdet0
      apply hB_real
      have hmap : ((1 - A n ⊗ₖ A n).map Complex.ofReal) =
          1 - (A n).map Complex.ofReal ⊗ₖ (A n).map Complex.ofReal := by
        ext ij kl
        simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.kroneckerMap_apply,
          Complex.ofReal_sub, Complex.ofReal_mul]
        by_cases hij : ij = kl <;> simp [hij]
      rw [← hmap, show (Complex.ofReal : ℝ → ℂ) = Complex.ofRealHom from rfl,
        ← RingHom.mapMatrix_apply Complex.ofRealHom, ← RingHom.map_det] at hdet0
      exact Complex.ofReal_eq_zero.mp hdet0
    have hnorm_vec : ∀ M : Matrix (Fin p) (Fin p) ℂ, ‖WithLp.toLp 2 M.vec‖ = ‖M‖ := by
      intro M
      rw [EuclideanSpace.norm_eq, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      congr 1
      simp only [Matrix.vec, Real.rpow_two, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← hnorm_vec (arRenormGramComplex θSeq lam Φ₀ ε n (m n) ω - arPrecisionComplex lam σSq),
      Matrix.vec_sub, hlim_rhs,
      vec_arRenormGramComplex_eq θSeq lam Φ₀ ε hm1 hB_c ω, ← hM₁_def, ← hM₂_def, ← hM₃_def]
    dsimp only
    rw [← congrFun hM₁_def n]
  exact hsum_vec.congr' (hev_decomp.mono fun _ h ↦ h.symm)

/-- **Renormalized empirical Gram convergence** (`\label{CvgSnRenorm}`, eq. `(3.15)`): under
`(H₁)`, `(H₂₁)`, `(H₃)`, and `IsNearlyUnstableNoise`,
`V_n^{1/2} P_n⁻¹ (S_{n, n-1} / n) (P_n⁻¹)ᵀ V_n^{1/2}` converges in `P.real`-probability to
`arPrecisionComplex lam σSq`. -/
theorem tendsto_measureReal_arRenormGramComplex {p : ℕ} [NeZero p]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v)
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
      ‖arRenormGramComplex θSeq lam Φ₀ ε n n ω - arPrecisionComplex lam σSq‖})
      atTop (𝓝 0) := by
  have hid : Tendsto (fun n : ℕ ↦ ((n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) / (n : ℝ) = 1 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_self (Nat.cast_pos.mpr hn).ne'
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact tendsto_measureReal_arRenormGramComplex_horizon
    hH1 hH21 hH3 hNoise (m := id) zero_lt_one hid hδ

/-- **Real renormalized empirical Gram convergence** (`\label{CvgSnRenorm}` when all limit
eigenvalues of `A` are real): `arRenormGramReal θSeq lam Φ₀ ε n n` converges in
`P.real`-probability to `arPrecisionReal lam σSq`. -/
theorem tendsto_measureReal_arRenormGramReal {p : ℕ} [NeZero p]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θSeq : ℕ → Fin p → ℝ} {θ : Fin p → ℝ} {lam : Fin p → ℂ} {c : ℝ} {v : ℕ → ℝ}
    {Φ₀ : ℕ → Ω → Fin p → ℝ} {ε : ℕ → Ω → ℝ} {σSq : ℝ}
    (hH1 : IsHypH1 θSeq θ lam) (hH21 : IsHypH21 lam) (hH3 : IsHypH3 θSeq c v)
    (hNoise : IsNearlyUnstableNoise p P Φ₀ ε σSq) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ P.real {ω | δ ≤
      ‖arRenormGramReal θSeq lam Φ₀ ε n n ω - arPrecisionReal lam σSq‖})
      atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    (tendsto_measureReal_arRenormGramComplex hH1 hH21 hH3 hNoise hδ)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hreal_eq : arPrecisionReal lam σSq = (arPrecisionComplex lam σSq).map Complex.re := by
    ext i j
    simp [arPrecisionReal_def, arPrecisionComplex_def, arPrecisionStdReal_def]
  have hnorm_le :
      ‖arRenormGramReal θSeq lam Φ₀ ε n n ω - arPrecisionReal lam σSq‖ ≤
        ‖arRenormGramComplex θSeq lam Φ₀ ε n n ω - arPrecisionComplex lam σSq‖ := by
    rw [arRenormGramReal_def, hreal_eq, Matrix.frobenius_norm_def, Matrix.frobenius_norm_def,
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_)
    simp only [Matrix.sub_apply, Matrix.map_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have hre := Complex.abs_re_le_norm
      (arRenormGramComplex θSeq lam Φ₀ ε n n ω i j - arPrecisionComplex lam σSq i j)
    exact sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _)]; simpa [Complex.sub_re] using hre)
  exact hω.trans hnorm_le

end RenormGramConvergence

end Papers.arxiv_2211_03385
