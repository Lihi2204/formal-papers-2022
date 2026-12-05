module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefano Favaro, Sandra Fortini, Stefano
   Peluchetti, "Large-width asymptotics for ReLU neural networks with $\alpha$-Stable
   initializations", arXiv:2206.08065 (v1), https://arxiv.org/abs/2206.08065. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_08065.NTKLimitsTwo
import PaperLib.Probability.CentralLimitTheorem.MultivariateStableAttraction
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Monoid
import TauCeti.MeasureTheory.Measure.Portmanteau

/-!
# Joint NTK Polar Tail Asymptotic (`hasMultivariateStableTail_ntkJoint`)

This module sets up the `L²`-product matrix-pair topology and Borel space
(`borelSpace_withLp_matrix_prod`, `secondCountableTopology_withLp_matrix_prod`) and establishes the
polar `(α/2)`-stable tail asymptotic (`hasMultivariateStableTail_ntkJoint`) for the paired
single-neuron NTK contribution `(ntkOneTerm X w₀ w, reluOuterMat X w₀)` in
`WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)`, supporting Lemma `lem:joint`
and Theorem 2 (`grad_asy`) in `NTKLimits.lean`.

## Main declarations

* `Papers.arxiv_2206_08065.borelSpace_withLp_matrix_prod`
* `Papers.arxiv_2206_08065.secondCountableTopology_withLp_matrix_prod`
* `Papers.arxiv_2206_08065.hasMultivariateStableTail_ntkJoint`

## Source correspondence

* Appendix B.2 (`\label{lem:joint}`, lines 873–950): `hasMultivariateStableTail_ntkJoint`.

## Formalization Notes

* Lemma `\ref{lem:joint}` (line 876) prints `(\tilde H_m^{(1)}, \tilde H_m^{(1)})` instead of
  `(\tilde H_m^{(1)}, \tilde H_m^{(2)})`; `hasMultivariateStableTail_ntkJoint` uses the true pair.
* Equations `\eqref{spectral_1}` and `\eqref{spectral2}` print leading constant `C_{α/2}` instead
  of `C_α / C_{α/2}` and `C_α / (2 * C_{α/2})`.
-/

public section

noncomputable section

namespace Papers.arxiv_2206_08065

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal
open scoped RealInnerProductSpace Topology Papers.arxiv_2206_08065

/-! ### Borel Compatibility, L2 Pair Norm Bounds, and Joint Tail Independence -/

theorem borelSpace_withLp_matrix_prod (k : ℕ) :
    BorelSpace (WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)) := by
  let _ : SecondCountableTopology (Matrix (Fin k) (Fin k) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℝ))
  refine ⟨le_antisymm ?_ ?_⟩
  · rw [show WithLp.measurableSpace 2
        (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) =
      MeasurableSpace.comap WithLp.ofLp inferInstance from rfl]
    exact (WithLp.prod_continuous_ofLp 2 (Matrix (Fin k) (Fin k) ℝ)
      (Matrix (Fin k) (Fin k) ℝ)).borel_measurable.comap_le.trans' (by
      rw [BorelSpace.measurable_eq (α := Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)])
  · intro s hs
    have ht : MeasurableSet[borel (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)]
        (WithLp.toLp 2 ⁻¹' s) :=
      (WithLp.prod_continuous_toLp 2 (Matrix (Fin k) (Fin k) ℝ)
        (Matrix (Fin k) (Fin k) ℝ)).borel_measurable hs
    rw [← BorelSpace.measurable_eq
      (α := Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)] at ht
    exact (WithLp.measurable_ofLp 2 _) ht

theorem secondCountableTopology_withLp_matrix_prod (k : ℕ) :
    SecondCountableTopology (WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)) :=
  let _ : SecondCountableTopology (Matrix (Fin k) (Fin k) ℝ) :=
    inferInstanceAs (SecondCountableTopology (Fin k → Fin k → ℝ))
  Homeomorph.secondCountableTopology
    { toFun := WithLp.ofLp
      invFun := WithLp.toLp 2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := WithLp.prod_continuous_ofLp 2 _ _
      continuous_invFun := WithLp.prod_continuous_toLp 2 _ _ }

private lemma toLp_inl_sub {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    WithLp.toLp 2 (A, (0 : Matrix (Fin k) (Fin k) ℝ)) -
        WithLp.toLp 2 (B, (0 : Matrix (Fin k) (Fin k) ℝ)) =
      WithLp.toLp 2 (A - B, (0 : Matrix (Fin k) (Fin k) ℝ)) := by
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_sub]
  exact Prod.ext rfl (sub_zero _)

private lemma toLp_inr_sub {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    WithLp.toLp 2 ((0 : Matrix (Fin k) (Fin k) ℝ), A) -
        WithLp.toLp 2 ((0 : Matrix (Fin k) (Fin k) ℝ), B) =
      WithLp.toLp 2 ((0 : Matrix (Fin k) (Fin k) ℝ), A - B) := by
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_sub]
  exact Prod.ext (sub_zero _) rfl

private lemma norm_toLp_pair {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    ‖WithLp.toLp 2 (A, B)‖ = Real.sqrt (‖A‖ ^ 2 + ‖B‖ ^ 2) := by
  have hsq : ‖WithLp.toLp 2 (A, B)‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    simp only [real_inner_self_eq_norm_sq]
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_toLp_inl {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) :
    ‖WithLp.toLp 2 (A, (0 : Matrix (Fin k) (Fin k) ℝ))‖ = ‖A‖ := by
  rw [norm_toLp_pair, norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq (norm_nonneg _)]

private lemma norm_toLp_inr {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ) :
    ‖WithLp.toLp 2 ((0 : Matrix (Fin k) (Fin k) ℝ), B)‖ = ‖B‖ := by
  rw [norm_toLp_pair, norm_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _)]

private lemma dist_toLp_inl {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    dist (WithLp.toLp 2 (A, (0 : Matrix (Fin k) (Fin k) ℝ)))
      (WithLp.toLp 2 (B, (0 : Matrix (Fin k) (Fin k) ℝ))) = dist A B := by
  simp only [dist_eq_norm, toLp_inl_sub, norm_toLp_inl]

private lemma dist_toLp_inr {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    dist (WithLp.toLp 2 ((0 : Matrix (Fin k) (Fin k) ℝ), A))
      (WithLp.toLp 2 ((0 : Matrix (Fin k) (Fin k) ℝ), B)) = dist A B := by
  simp only [dist_eq_norm, toLp_inr_sub, norm_toLp_inr]

private lemma norm_le_norm_toLp_pair_left {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    ‖A‖ ≤ ‖WithLp.toLp 2 (A, B)‖ := by
  rw [norm_toLp_pair]
  exact (Real.sqrt_sq (norm_nonneg A)).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))

private lemma norm_le_norm_toLp_pair_right {k : ℕ} (A B : Matrix (Fin k) (Fin k) ℝ) :
    ‖B‖ ≤ ‖WithLp.toLp 2 (A, B)‖ := by
  rw [norm_toLp_pair]
  exact (Real.sqrt_sq (norm_nonneg B)).symm.le.trans
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))

private lemma frobenius_inner_smul_right {k : ℕ} (c : ℝ) (A B : Matrix (Fin k) (Fin k) ℝ) :
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [real_inner_comm, Matrix.frobenius_inner_smul_left, real_inner_comm]
  rfl

/-- Scalar multiplication commutes with `WithLp.toLp 2` on matrix pairs. -/
theorem toLp_pair_smul {k : ℕ} (r : ℝ) (A B : Matrix (Fin k) (Fin k) ℝ) :
    r • WithLp.toLp 2 (A, B) = WithLp.toLp 2 (r • A, r • B) := by
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  set D := r • WithLp.toLp 2 (A, B) - WithLp.toLp 2 (r • A, r • B)
  have h1 : ⟪r • WithLp.toLp 2 (A, B), D⟫_ℝ = r * ⟪WithLp.toLp 2 (A, B), D⟫_ℝ := by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.ofLp_smul, WithLp.ofLp_toLp,
      WithLp.ofLp_toLp]
    change ⟪r • A, D.ofLp.1⟫_ℝ + ⟪r • B, D.ofLp.2⟫_ℝ = r * (⟪A, D.ofLp.1⟫_ℝ + ⟪B, D.ofLp.2⟫_ℝ)
    rw [Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left, mul_add]
    rfl
  have h2 : ⟪WithLp.toLp 2 (r • A, r • B), D⟫_ℝ = r * ⟪WithLp.toLp 2 (A, B), D⟫_ℝ := by
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_toLp, Matrix.frobenius_inner_smul_left, Matrix.frobenius_inner_smul_left,
      mul_add]
    rfl
  rw [inner_sub_left, h1, h2, sub_self]

private lemma toLp_pair_sub {k : ℕ} (A B C D : Matrix (Fin k) (Fin k) ℝ) :
    WithLp.toLp 2 (A, B) - WithLp.toLp 2 (C, D) = WithLp.toLp 2 (A - C, B - D) := by
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_sub]
  rfl

private lemma toLp_pair_sub_smul_fst {k : ℕ} (r a : ℝ) (A B C D : Matrix (Fin k) (Fin k) ℝ) :
    (WithLp.ofLp (r • WithLp.toLp 2 (A, B) - WithLp.toLp 2 (a • C, D))).1 = r • A - a • C := by
  rw [toLp_pair_smul, toLp_pair_sub, WithLp.ofLp_toLp]

private lemma toLp_pair_sub_smul_snd {k : ℕ} (r b : ℝ) (A B C D : Matrix (Fin k) (Fin k) ℝ) :
    (WithLp.ofLp (r • WithLp.toLp 2 (A, B) - WithLp.toLp 2 (C, b • D))).2 = r • B - b • D := by
  rw [toLp_pair_smul, toLp_pair_sub, WithLp.ofLp_toLp]

private lemma dist_unit_toLp_pair_inl_le {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    {ε : ℝ} (hA : A ≠ 0) (hAB : ‖WithLp.toLp 2 (A, B)‖ ≠ 0)
    (hle : ‖B‖ ≤ ε * ‖WithLp.toLp 2 (A, B)‖) :
    dist (‖WithLp.toLp 2 (A, B)‖⁻¹ • WithLp.toLp 2 (A, B))
        (WithLp.toLp 2 (‖A‖⁻¹ • A, (0 : Matrix (Fin k) (Fin k) ℝ))) ≤
      Real.sqrt 2 * ε := by
  set R : ℝ := ‖WithLp.toLp 2 (A, B)‖
  set a : ℝ := ‖A‖
  set b : ℝ := ‖B‖
  have hR_pos : 0 < R := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hAB)
  have ha_pos : 0 < a := norm_pos_iff.mpr hA
  have hR_sq : R ^ 2 = a ^ 2 + b ^ 2 := by
    dsimp only [R, a, b]
    rw [norm_toLp_pair, Real.sq_sqrt (by positivity)]
  have hε0 : 0 ≤ ε := (div_nonneg (norm_nonneg B) hR_pos.le).trans ((div_le_iff₀ hR_pos).mpr hle)
  have hdiff_sq :
      dist (R⁻¹ • WithLp.toLp 2 (A, B))
          (WithLp.toLp 2 (a⁻¹ • A, (0 : Matrix (Fin k) (Fin k) ℝ))) ^ 2 =
        2 * (1 - a / R) := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    have h1 : (WithLp.ofLp (R⁻¹ • WithLp.toLp 2 (A, B) -
        WithLp.toLp 2 (a⁻¹ • A, (0 : Matrix (Fin k) (Fin k) ℝ)))).1 =
        (R⁻¹ - a⁻¹) • A := by
      rw [toLp_pair_sub_smul_fst, ← sub_smul]
    have h2 : (WithLp.ofLp (R⁻¹ • WithLp.toLp 2 (A, B) -
        WithLp.toLp 2 (a⁻¹ • A, (0 : Matrix (Fin k) (Fin k) ℝ)))).2 =
        R⁻¹ • B := by
      rw [show (0 : Matrix (Fin k) (Fin k) ℝ) = (0 : ℝ) • B by simp,
        toLp_pair_sub_smul_snd, zero_smul, sub_zero]
    rw [h1, h2, Matrix.frobenius_inner_smul_left, frobenius_inner_smul_right,
      Matrix.frobenius_inner_smul_left, frobenius_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    change (R⁻¹ - a⁻¹) * ((R⁻¹ - a⁻¹) * a ^ 2) + R⁻¹ * (R⁻¹ * b ^ 2) = 2 * (1 - a / R)
    have hb2 : b ^ 2 = R ^ 2 - a ^ 2 := by linarith
    rw [hb2]
    field_simp [hR_pos.ne', ha_pos.ne']
    ring
  have haR_le : a / R ≤ 1 := (div_le_one hR_pos).mpr (norm_le_norm_toLp_pair_left A B)
  have ht_le : (b / R) ^ 2 ≤ ε ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hR_pos.le) ((div_le_iff₀ hR_pos).mpr hle) 2
  have haR_sq : (a / R) ^ 2 = 1 - (b / R) ^ 2 := by
    field_simp [hR_pos.ne']
    linarith
  have h1m : 1 - (b / R) ^ 2 ≤ a / R := by
    rw [← haR_sq, sq]
    exact mul_le_of_le_one_right (div_nonneg (norm_nonneg _) hR_pos.le) haR_le
  have hle_eps2 : 2 * (1 - a / R) ≤ (Real.sqrt 2 * ε) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt two_pos.le]
    linarith
  rw [← sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) hε0), hdiff_sq]
  exact hle_eps2

private lemma dist_unit_toLp_pair_inr_le {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    {ε : ℝ} (hB : B ≠ 0) (hAB : ‖WithLp.toLp 2 (A, B)‖ ≠ 0)
    (hle : ‖A‖ ≤ ε * ‖WithLp.toLp 2 (A, B)‖) :
    dist (‖WithLp.toLp 2 (A, B)‖⁻¹ • WithLp.toLp 2 (A, B))
        (WithLp.toLp 2 ((0 : Matrix (Fin k) (Fin k) ℝ), ‖B‖⁻¹ • B)) ≤
      Real.sqrt 2 * ε := by
  set R : ℝ := ‖WithLp.toLp 2 (A, B)‖
  set a : ℝ := ‖A‖
  set b : ℝ := ‖B‖
  have hR_pos : 0 < R := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hAB)
  have hb_pos : 0 < b := norm_pos_iff.mpr hB
  have hR_sq : R ^ 2 = a ^ 2 + b ^ 2 := by
    dsimp only [R, a, b]
    rw [norm_toLp_pair, Real.sq_sqrt (by positivity)]
  have hε0 : 0 ≤ ε := (div_nonneg (norm_nonneg A) hR_pos.le).trans ((div_le_iff₀ hR_pos).mpr hle)
  have hdiff_sq :
      dist (R⁻¹ • WithLp.toLp 2 (A, B))
          (WithLp.toLp 2 ((0 : Matrix (Fin k) (Fin k) ℝ), b⁻¹ • B)) ^ 2 =
        2 * (1 - b / R) := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply]
    have h1 : (WithLp.ofLp (R⁻¹ • WithLp.toLp 2 (A, B) -
        WithLp.toLp 2 ((0 : Matrix (Fin k) (Fin k) ℝ), b⁻¹ • B))).1 =
        R⁻¹ • A := by
      rw [show (0 : Matrix (Fin k) (Fin k) ℝ) = (0 : ℝ) • A by simp,
        toLp_pair_sub_smul_fst, zero_smul, sub_zero]
    have h2 : (WithLp.ofLp (R⁻¹ • WithLp.toLp 2 (A, B) -
        WithLp.toLp 2 ((0 : Matrix (Fin k) (Fin k) ℝ), b⁻¹ • B))).2 =
        (R⁻¹ - b⁻¹) • B := by
      rw [toLp_pair_sub_smul_snd, ← sub_smul]
    rw [h1, h2, Matrix.frobenius_inner_smul_left, frobenius_inner_smul_right,
      Matrix.frobenius_inner_smul_left, frobenius_inner_smul_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    change R⁻¹ * (R⁻¹ * a ^ 2) + (R⁻¹ - b⁻¹) * ((R⁻¹ - b⁻¹) * b ^ 2) = 2 * (1 - b / R)
    have ha2 : a ^ 2 = R ^ 2 - b ^ 2 := by linarith
    rw [ha2]
    field_simp [hR_pos.ne', hb_pos.ne']
    ring
  have hbR_le : b / R ≤ 1 := (div_le_one hR_pos).mpr (norm_le_norm_toLp_pair_right A B)
  have ht_le : (a / R) ^ 2 ≤ ε ^ 2 :=
    pow_le_pow_left₀ (div_nonneg (norm_nonneg _) hR_pos.le) ((div_le_iff₀ hR_pos).mpr hle) 2
  have hbR_sq : (b / R) ^ 2 = 1 - (a / R) ^ 2 := by
    field_simp [hR_pos.ne']
    linarith
  have h1m : 1 - (a / R) ^ 2 ≤ b / R := by
    rw [← hbR_sq, sq]
    exact mul_le_of_le_one_right (div_nonneg (norm_nonneg _) hR_pos.le) hbR_le
  have hle_eps2 : 2 * (1 - b / R) ≤ (Real.sqrt 2 * ε) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt two_pos.le]
    linarith
  rw [← sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg _) hε0), hdiff_sq]
  exact hle_eps2

private lemma tendsto_nat_mul_both_gt_zero {d k : ℕ} {α c : ℝ}
    (hα : α ∈ Set.Ioo 0 2) (hc : 0 < c) (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    let Q := (canonicalFirstLayerLaw α d).prod (TauCeti.Probability.stableMeasure α 0 1 0)
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) *
        Q.real {p : EuclideanSpace ℝ (Fin d) × ℝ |
          (n : ℝ) ^ (1 / (α / 2)) * c < ‖ntkOneTerm X p.1 p.2‖ ∧
          (n : ℝ) ^ (1 / (α / 2)) * c < ‖reluOuterMat X p.1‖})
      atTop (𝓝 0) := by
  intro Q
  have hα2 : α / 2 ∈ Set.Ioo 0 1 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  let σS := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure σS :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) ⟨hα.1, hα.2.le⟩
      (by norm_num) 1 0
  let νw0 : Measure (EuclideanSpace ℝ (Fin d)) := canonicalFirstLayerLaw α d
  let _ : IsProbabilityMeasure νw0 := isProbabilityMeasure_canonicalFirstLayerLaw ⟨hα.1, hα.2.le⟩ d
  let _ : IsProbabilityMeasure Q := inferInstance
  have htwo_lim := (hasMultivariateStableTail_iff _ _ _).mp
    (hasMultivariateStableTail_ntkTwo hα X) hc MeasurableSet.univ (by
      simp only [Set.preimage_univ, frontier_univ, Set.image_empty, measure_empty])
  have hterm : ∀ u : Fin k → Bool,
      Tendsto
        (fun n : ℕ ↦ (n : ℝ) *
          Q.real ({p : EuclideanSpace ℝ (Fin d) × ℝ |
            (n : ℝ) ^ (1 / (α / 2)) * c < ‖ntkOneTerm X p.1 p.2‖ ∧
            (n : ℝ) ^ (1 / (α / 2)) * c < ‖reluOuterMat X p.1‖} ∩
            (activationRegion X u ×ˢ Set.univ)))
        atTop (𝓝 0) := by
    intro u
    by_cases hMu : ntkPatternOne X u = 0
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hr_pos : 0 < (n : ℝ) ^ (1 / (α / 2)) * c :=
        mul_pos (Real.rpow_pos_of_pos hn_pos _) hc
      have hemp : {p : EuclideanSpace ℝ (Fin d) × ℝ |
          (n : ℝ) ^ (1 / (α / 2)) * c < ‖ntkOneTerm X p.1 p.2‖ ∧
          (n : ℝ) ^ (1 / (α / 2)) * c < ‖reluOuterMat X p.1‖} ∩
          (activationRegion X u ×ˢ Set.univ) = ∅ := by
        ext ⟨v, w⟩
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_prod, Set.mem_univ, and_true,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨hlt, _⟩, hvu⟩
        rw [ntkOneTerm_eq_smul_ntkPatternOne X hvu, hMu, smul_zero, norm_zero] at hlt
        exact absurd hlt hr_pos.not_gt
      dsimp only
      rw [hemp, measureReal_empty, mul_zero]
    · have hMu_pos : 0 < ‖ntkPatternOne X u‖ := norm_pos_iff.mpr hMu
      have hcomp_r : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / (α / 2)))) atTop atTop :=
        (tendsto_rpow_atTop (one_div_pos.mpr hα2.1)).comp tendsto_natCast_atTop_atTop
      have hσ_lim : Tendsto
          (fun n : ℕ ↦ σS.real {w : ℝ |
            Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (c / ‖ntkPatternOne X u‖)) < |w|})
          atTop (𝓝 0) :=
        (tendsto_stableMeasure_abs_gt_sqrt_zero hα (div_pos hc hMu_pos)).comp hcomp_r
      have hprod_lim : Tendsto
          (fun n : ℕ ↦
            ((n : ℝ) * (νw0.map (reluOuterMat X)).real
              {M : Matrix (Fin k) (Fin k) ℝ |
                (n : ℝ) ^ (1 / (α / 2)) * c < ‖M‖ ∧ (‖M‖⁻¹ • M) ∈ Set.univ}) *
            σS.real {w : ℝ |
              Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (c / ‖ntkPatternOne X u‖)) < |w|})
          atTop (𝓝 0) := by
        simpa [mul_zero] using htwo_lim.mul hσ_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hprod_lim
        (Eventually.of_forall fun n ↦ mul_nonneg (Nat.cast_nonneg n) measureReal_nonneg)
        ((eventually_ge_atTop 1).mono fun n hn ↦ ?_)
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      have hr_pos : 0 < (n : ℝ) ^ (1 / (α / 2)) * c :=
        mul_pos (Real.rpow_pos_of_pos hn_pos _) hc
      have hsub : {p : EuclideanSpace ℝ (Fin d) × ℝ |
            (n : ℝ) ^ (1 / (α / 2)) * c < ‖ntkOneTerm X p.1 p.2‖ ∧
            (n : ℝ) ^ (1 / (α / 2)) * c < ‖reluOuterMat X p.1‖} ∩
            (activationRegion X u ×ˢ Set.univ) ⊆
          (reluOuterMat X ⁻¹' {M : Matrix (Fin k) (Fin k) ℝ |
            (n : ℝ) ^ (1 / (α / 2)) * c < ‖M‖ ∧ (‖M‖⁻¹ • M) ∈ Set.univ}) ×ˢ
          {w : ℝ |
            Real.sqrt ((n : ℝ) ^ (1 / (α / 2)) * (c / ‖ntkPatternOne X u‖)) < |w|} := by
        rintro ⟨v, w⟩ ⟨⟨hlt1, hlt2⟩, hvu, _⟩
        refine ⟨⟨hlt2, Set.mem_univ _⟩, ?_⟩
        rw [ntkOneTerm_eq_smul_ntkPatternOne X hvu, norm_smul, Real.norm_of_nonneg (sq_nonneg w)]
          at hlt1
        have hw_ne : w ≠ 0 := fun hz ↦ by
          rw [hz, zero_pow two_ne_zero, zero_mul] at hlt1
          exact absurd hlt1 hr_pos.not_gt
        rw [Set.mem_ofPred_eq, Real.sqrt_lt' (abs_pos.mpr hw_ne), sq_abs, mul_div_assoc',
          div_lt_iff₀ hMu_pos]
        exact hlt1
      have hm_le := measureReal_mono hsub (measure_ne_top Q _)
      dsimp only [Q] at hm_le
      have hS₂_meas : MeasurableSet {M : Matrix (Fin k) (Fin k) ℝ |
          (n : ℝ) ^ (1 / (α / 2)) * c < ‖M‖ ∧ (‖M‖⁻¹ • M) ∈ Set.univ} := by
        simpa only [Set.mem_univ, and_true] using
          (isOpen_lt continuous_const continuous_norm).measurableSet
      rw [measureReal_prod_prod, ← map_measureReal_apply (measurable_reluOuterMat X) hS₂_meas]
        at hm_le
      calc (n : ℝ) * Q.real _ ≤ (n : ℝ) * (_ * _) :=
            mul_le_mul_of_nonneg_left hm_le (Nat.cast_nonneg n)
        _ = _ := by ring
  have hsum_lim : Tendsto
      (fun n : ℕ ↦ ∑ u : Fin k → Bool, (n : ℝ) *
        Q.real ({p : EuclideanSpace ℝ (Fin d) × ℝ |
          (n : ℝ) ^ (1 / (α / 2)) * c < ‖ntkOneTerm X p.1 p.2‖ ∧
          (n : ℝ) ^ (1 / (α / 2)) * c < ‖reluOuterMat X p.1‖} ∩
          (activationRegion X u ×ˢ Set.univ)))
      atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun u _ ↦ hterm u
  refine hsum_lim.congr fun n ↦ ?_
  let S : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    {p : EuclideanSpace ℝ (Fin d) × ℝ |
      (n : ℝ) ^ (1 / (α / 2)) * c < ‖ntkOneTerm X p.1 p.2‖ ∧
      (n : ℝ) ^ (1 / (α / 2)) * c < ‖reluOuterMat X p.1‖}
  have hS_meas : MeasurableSet S :=
    ((isOpen_lt continuous_const continuous_norm).measurableSet.preimage
      (measurable_ntkOneTerm X)).inter
      ((isOpen_lt continuous_const continuous_norm).measurableSet.preimage
        ((measurable_reluOuterMat X).comp measurable_fst))
  have hdisj : Pairwise (Function.onFun Disjoint
      (fun u : Fin k → Bool ↦ S ∩ (activationRegion X u ×ˢ Set.univ))) := by
    intro u u' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨v, w⟩ ⟨_, hv, _⟩ ⟨_, hv', _⟩
    exact Set.disjoint_left.mp (disjoint_activationRegion_of_ne X hne) hv hv'
  have hmeas : ∀ u : Fin k → Bool, MeasurableSet (S ∩ (activationRegion X u ×ˢ Set.univ)) :=
    fun u ↦ hS_meas.inter ((measurableSet_activationRegion X u).prod MeasurableSet.univ)
  have hunion : S = ⋃ u : Fin k → Bool, S ∩ (activationRegion X u ×ˢ Set.univ) := by
    rw [← Set.inter_iUnion]
    refine (Set.inter_eq_left.mpr ?_).symm
    rintro ⟨v, w⟩ _
    have hv : v ∈ ⋃ u : Fin k → Bool, activationRegion X u := by
      rw [iUnion_activationRegion]; exact Set.mem_univ v
    rcases Set.mem_iUnion.mp hv with ⟨u, hu⟩
    exact Set.mem_iUnion.mpr ⟨u, hu, Set.mem_univ w⟩
  rw [← Finset.mul_sum]
  congr 1
  rw [← measureReal_iUnion_fintype hdisj hmeas, ← hunion]

private lemma measure_unitDiracMat_compl_of_mem {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) {S : Set (Matrix (Fin k) (Fin k) ℝ)}
    (hSm : MeasurableSet S) (hmem : M ≠ 0 → ‖M‖⁻¹ • M ∈ S) :
    unitDiracMat M Sᶜ = 0 := by
  by_cases hM : M = 0
  · simp [hM]
  · rw [unitDiracMat_of_ne_zero hM, Measure.dirac_apply' _ hSm.compl]
    simp [hmem hM]

private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (B : Set α) :
    (∑ i ∈ s, μ i) B = ∑ i ∈ s, μ i B := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma measureReal_sub_ge {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] (A B : Set α) :
    μ.real A - μ.real B ≤ μ.real (A \ B) := by
  have h1 : A ⊆ (A \ B) ∪ B := fun x hx ↦ by
    by_cases hxB : x ∈ B
    · exact Or.inr hxB
    · exact Or.inl ⟨hx, hxB⟩
  have h2 := (measureReal_mono h1 (measure_ne_top μ _)).trans (measureReal_union_le _ _)
  linarith

/-- Continuity of the left embedding `A ↦ WithLp.toLp 2 (A, 0)`. -/
theorem continuous_toLp_inl {k : ℕ} :
    Continuous (fun A : Matrix (Fin k) (Fin k) ℝ ↦
      WithLp.toLp 2 (A, (0 : Matrix (Fin k) (Fin k) ℝ))) :=
  (Isometry.of_dist_eq dist_toLp_inl).continuous

/-- Continuity of the right embedding `B ↦ WithLp.toLp 2 (0, B)`. -/
theorem continuous_toLp_inr {k : ℕ} :
    Continuous (fun B : Matrix (Fin k) (Fin k) ℝ ↦
      WithLp.toLp 2 ((0 : Matrix (Fin k) (Fin k) ℝ), B)) :=
  (Isometry.of_dist_eq dist_toLp_inr).continuous

/-- Continuity of `WithLp.ofLp` from the `L²`-product matrix space to the product topology. -/
theorem continuous_ofLp_matrix_prod (k : ℕ) :
    Continuous (WithLp.ofLp :
      WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) →
        Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) := by
  have h1 : Continuous (fun z : WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) ↦
      (WithLp.ofLp z).1) :=
    continuous_pi fun j ↦ continuous_pi fun j' ↦ by
      refine continuous_iff_continuousAt.mpr fun z ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
      refine ⟨ε, hε, fun {w} hw ↦ ?_⟩
      have hj := Matrix.norm_apply_le_frobenius_norm ((WithLp.ofLp w).1 - (WithLp.ofLp z).1) j j'
      have hle : ‖(WithLp.ofLp w).1 - (WithLp.ofLp z).1‖ ≤ ‖w - z‖ :=
        norm_le_norm_toLp_pair_left _ _
      exact (lt_of_le_of_lt (hj.trans hle) hw)
  have h2 : Continuous (fun z : WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ) ↦
      (WithLp.ofLp z).2) :=
    continuous_pi fun j ↦ continuous_pi fun j' ↦ by
      refine continuous_iff_continuousAt.mpr fun z ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
      refine ⟨ε, hε, fun {w} hw ↦ ?_⟩
      have hj := Matrix.norm_apply_le_frobenius_norm ((WithLp.ofLp w).2 - (WithLp.ofLp z).2) j j'
      have hle : ‖(WithLp.ofLp w).2 - (WithLp.ofLp z).2‖ ≤ ‖w - z‖ :=
        norm_le_norm_toLp_pair_right _ _
      exact (lt_of_le_of_lt (hj.trans hle) hw)
  exact h1.prodMk h2

/-! ### Joint Tail Asymptotic (`hasMultivariateStableTail_ntkJoint`) -/

private lemma measurable_unitVec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] :
    Measurable (fun x : E ↦ ‖x‖⁻¹ • x) :=
  continuous_smul.measurable.comp (continuous_norm.measurable.inv.prodMk measurable_id)

private lemma norm_toLp_fst_gt_of_snd_le {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    {r ε : ℝ} (hr : 0 < r) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hZ : r < ‖WithLp.toLp 2 (A, B)‖) (hB : ‖B‖ ≤ ε * r) :
    (1 - ε) * r < ‖A‖ := by
  have hsqZ : ‖WithLp.toLp 2 (A, B)‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
    rw [norm_toLp_pair, Real.sq_sqrt (by positivity)]
  have h1 : (1 - ε) ^ 2 ≤ 1 - ε ^ 2 := by nlinarith
  have hZ_sq : r ^ 2 < ‖WithLp.toLp 2 (A, B)‖ ^ 2 := pow_lt_pow_left₀ hZ hr.le two_ne_zero
  have hB_sq : ‖B‖ ^ 2 ≤ (ε * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB 2
  have hA_sq : ((1 - ε) * r) ^ 2 < ‖A‖ ^ 2 := by
    calc ((1 - ε) * r) ^ 2 = (1 - ε) ^ 2 * r ^ 2 := by ring
      _ ≤ (1 - ε ^ 2) * r ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = r ^ 2 - (ε * r) ^ 2 := by ring
      _ < ‖WithLp.toLp 2 (A, B)‖ ^ 2 - ‖B‖ ^ 2 := by linarith
      _ = ‖A‖ ^ 2 := by linarith
  by_contra! hle
  exact hA_sq.not_ge (pow_le_pow_left₀ (norm_nonneg _) hle 2)

private lemma norm_toLp_snd_gt_of_fst_le {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ}
    {r ε : ℝ} (hr : 0 < r) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hZ : r < ‖WithLp.toLp 2 (A, B)‖) (hA : ‖A‖ ≤ ε * r) :
    (1 - ε) * r < ‖B‖ := by
  have hZ' : r < ‖WithLp.toLp 2 (B, A)‖ := by
    rwa [norm_toLp_pair, add_comm, ← norm_toLp_pair]
  exact norm_toLp_fst_gt_of_snd_le hr hε0 hε1 hZ' hA

private lemma exists_atom_sphere_radius {E : Type*} [NormedAddCommGroup E]
    (S_atoms : Finset E) (B : Set E)
    (hS : ∀ s ∈ S_atoms, ‖s‖ = 1 ∧
      s ∉ Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)) :
    ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ s ∈ S_atoms, ∀ z : E, ‖z‖ = 1 → dist z s < η₀ → (z ∈ B ↔ s ∈ B) := by
  have hball : ∀ s ∈ S_atoms, ∃ r : ℝ, 0 < r ∧
      ∀ z : E, ‖z‖ = 1 → dist z s < r → (z ∈ B ↔ s ∈ B) := by
    intro s hs
    obtain ⟨hs_norm, hs_nfront⟩ := hS s hs
    have hs_sph : s ∈ Metric.sphere (0 : E) 1 := mem_sphere_zero_iff_norm.mpr hs_norm
    let p : Metric.sphere (0 : E) 1 := ⟨s, hs_sph⟩
    let Bs : Set (Metric.sphere (0 : E) 1) := Subtype.val ⁻¹' B
    have hp_nf : p ∉ frontier Bs := fun hp ↦ hs_nfront ⟨p, hp, rfl⟩
    by_cases hsB : s ∈ B
    · have hp_int : p ∈ interior Bs := by
        rw [← self_sdiff_frontier]
        exact ⟨hsB, hp_nf⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
      refine ⟨r, hr, fun z hz hdz ↦ ?_⟩
      have hz_mem : (⟨z, mem_sphere_zero_iff_norm.mpr hz⟩ : Metric.sphere (0 : E) 1) ∈ Bs :=
        hball (by simpa [Metric.mem_ball, Subtype.dist_eq] using hdz)
      exact ⟨fun _ ↦ hsB, fun _ ↦ hz_mem⟩
    · have hp_int : p ∈ interior Bsᶜ := by
        rw [← self_sdiff_frontier, frontier_compl]
        exact ⟨hsB, hp_nf⟩
      obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp_int)
      refine ⟨r, hr, fun z hz hdz ↦ ?_⟩
      have hz_nmem : (⟨z, mem_sphere_zero_iff_norm.mpr hz⟩ : Metric.sphere (0 : E) 1) ∈ Bsᶜ :=
        hball (by simpa [Metric.mem_ball, Subtype.dist_eq] using hdz)
      exact ⟨fun hzB ↦ absurd hzB hz_nmem, fun hsB' ↦ absurd hsB' hsB⟩
  choose r_atom hr_pos hr_spec using hball
  by_cases hne : S_atoms.Nonempty
  · let rfun : S_atoms → ℝ := fun s ↦ r_atom s.1 s.2
    have hne_att : S_atoms.attach.Nonempty := ⟨⟨hne.choose, hne.choose_spec⟩,
      Finset.mem_attach _ _⟩
    obtain ⟨s₀, _, hs₀_min⟩ := S_atoms.attach.exists_min_image rfun hne_att
    refine ⟨r_atom s₀.1 s₀.2, hr_pos s₀.1 s₀.2, fun s hs z hz hdz ↦ ?_⟩
    exact hr_spec s hs z hz (hdz.trans_le (hs₀_min ⟨s, hs⟩ (Finset.mem_attach _ _)))
  · exact ⟨1, one_pos, fun s hs ↦ False.elim (hne ⟨s, hs⟩)⟩

private lemma ntkSpectralMeasureOne_compl_atoms {d k : ℕ} (α : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    let νw0 := canonicalFirstLayerLaw α d
    let atoms₁ := (Finset.univ.filter fun u : Fin k → Bool ↦
        ntkPatternOne X u ≠ 0 ∧ 0 < νw0.real (activationRegion X u)).image
      fun u ↦ ‖ntkPatternOne X u‖⁻¹ • ntkPatternOne X u
    ntkSpectralMeasureOne α X (atoms₁ : Set (Matrix (Fin k) (Fin k) ℝ))ᶜ = 0 := by
  classical
  intro νw0 atoms₁
  rw [ntkSpectralMeasureOne_def, smul_apply, smul_eq_mul, finset_sum_measure_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun u _ ↦ ?_)
  rw [smul_apply, smul_eq_mul]
  by_cases hMu : ntkPatternOne X u = 0
  · simp [hMu]
  · by_cases hν : νw0.real (activationRegion X u) = 0
    · rw [hν, zero_mul, ENNReal.ofReal_zero, zero_mul]
    · have hν_pos : 0 < νw0.real (activationRegion X u) :=
        lt_of_le_of_ne measureReal_nonneg (Ne.symm hν)
      have hu_mem : u ∈ Finset.univ.filter fun u : Fin k → Bool ↦
          ntkPatternOne X u ≠ 0 ∧ 0 < νw0.real (activationRegion X u) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hMu, hν_pos⟩
      have hat_mem : ‖ntkPatternOne X u‖⁻¹ • ntkPatternOne X u ∈
          (atoms₁ : Set (Matrix (Fin k) (Fin k) ℝ)) :=
        Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hu_mem)
      rw [measure_unitDiracMat_compl_of_mem _ (Finset.measurableSet atoms₁) (fun _ ↦ hat_mem),
        mul_zero]

private lemma ntkSpectralMeasureTwo_compl_atoms {d k : ℕ} (α : ℝ)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    let eVec : Fin d × Bool → EuclideanSpace ℝ (Fin d) := fun q ↦
      (if q.2 then (1 : ℝ) else -1) • EuclideanSpace.single q.1 (1 : ℝ)
    let atoms₂ := (Finset.univ.filter fun q : Fin d × Bool ↦
        reluOuterMat X (eVec q) ≠ 0).image
      fun q ↦ ‖reluOuterMat X (eVec q)‖⁻¹ • reluOuterMat X (eVec q)
    ntkSpectralMeasureTwo α X (atoms₂ : Set (Matrix (Fin k) (Fin k) ℝ))ᶜ = 0 := by
  classical
  intro eVec atoms₂
  rw [ntkSpectralMeasureTwo_def, smul_apply, smul_eq_mul, finset_sum_measure_apply]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ ↦ ?_)
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  have hmem_t : reluOuterMat X (EuclideanSpace.single i (1 : ℝ)) ≠ 0 →
      ‖reluOuterMat X (EuclideanSpace.single i (1 : ℝ))‖⁻¹ •
        reluOuterMat X (EuclideanSpace.single i (1 : ℝ)) ∈
        (atoms₂ : Set (Matrix (Fin k) (Fin k) ℝ)) := fun hne ↦ by
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, true), ?_, by simp [eVec]⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ (i, true), by simpa [eVec] using hne⟩
  have hmem_f : reluOuterMat X (-EuclideanSpace.single i (1 : ℝ)) ≠ 0 →
      ‖reluOuterMat X (-EuclideanSpace.single i (1 : ℝ))‖⁻¹ •
        reluOuterMat X (-EuclideanSpace.single i (1 : ℝ)) ∈
        (atoms₂ : Set (Matrix (Fin k) (Fin k) ℝ)) := fun hne ↦ by
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(i, false), ?_, by simp [eVec]⟩)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ (i, false), by simpa [eVec] using hne⟩
  rw [measure_unitDiracMat_compl_of_mem _ (Finset.measurableSet atoms₂) hmem_t,
    measure_unitDiracMat_compl_of_mem _ (Finset.measurableSet atoms₂) hmem_f,
    mul_zero, mul_zero, add_zero]

/-- Polar `(α / 2)`-stable tail property for the paired single-neuron NTK contribution
`(ntkOneTerm X p.1 p.2, reluOuterMat X p.1)` on
`WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)`. -/
theorem hasMultivariateStableTail_ntkJoint {d k : ℕ} {α : ℝ} (hα : α ∈ Set.Ioo 0 2)
    (X : Fin k → EuclideanSpace ℝ (Fin d)) :
    let Q := (canonicalFirstLayerLaw α d).prod (TauCeti.Probability.stableMeasure α 0 1 0)
    let _ : BorelSpace (WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)) :=
      borelSpace_withLp_matrix_prod k
    let _ : SecondCountableTopology
        (WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)) :=
      secondCountableTopology_withLp_matrix_prod k
    HasMultivariateStableTail
      (Q.map (fun p ↦ WithLp.toLp 2 (ntkOneTerm X p.1 p.2, reluOuterMat X p.1)))
      (α / 2) (ntkSpectralMeasureJoint α X) := by
  intro Q _ _
  classical
  have hα2 : α / 2 ∈ Set.Ioo 0 1 := ⟨half_pos hα.1, by linarith [hα.2]⟩
  let σS := TauCeti.Probability.stableMeasure α 0 1 0
  let _ : IsProbabilityMeasure σS :=
    TauCeti.Probability.isProbabilityMeasure_stableMeasure (β := 0) ⟨hα.1, hα.2.le⟩
      (by norm_num) 1 0
  let νw0 : Measure (EuclideanSpace ℝ (Fin d)) := canonicalFirstLayerLaw α d
  let _ : IsProbabilityMeasure νw0 := isProbabilityMeasure_canonicalFirstLayerLaw ⟨hα.1, hα.2.le⟩ d
  let _ : IsProbabilityMeasure Q := inferInstance
  let E := WithLp 2 (Matrix (Fin k) (Fin k) ℝ × Matrix (Fin k) (Fin k) ℝ)
  let F₁ : Matrix (Fin k) (Fin k) ℝ → E :=
    fun A ↦ WithLp.toLp 2 (A, (0 : Matrix (Fin k) (Fin k) ℝ))
  let F₂ : Matrix (Fin k) (Fin k) ℝ → E :=
    fun B ↦ WithLp.toLp 2 ((0 : Matrix (Fin k) (Fin k) ℝ), B)
  let M₁ : EuclideanSpace ℝ (Fin d) × ℝ → Matrix (Fin k) (Fin k) ℝ :=
    fun p ↦ ntkOneTerm X p.1 p.2
  let M₂ : EuclideanSpace ℝ (Fin d) × ℝ → Matrix (Fin k) (Fin k) ℝ :=
    fun p ↦ reluOuterMat X p.1
  let Z : EuclideanSpace ℝ (Fin d) × ℝ → E := fun p ↦ WithLp.toLp 2 (M₁ p, M₂ p)
  have hF₁_meas : Measurable F₁ := continuous_toLp_inl.measurable
  have hF₂_meas : Measurable F₂ := continuous_toLp_inr.measurable
  have hM₁_meas : Measurable M₁ := measurable_ntkOneTerm X
  have hM₂_meas : Measurable M₂ := (measurable_reluOuterMat X).comp measurable_fst
  have hZ_meas : Measurable Z := (WithLp.measurable_toLp 2 _).comp (hM₁_meas.prodMk hM₂_meas)
  have hΓ₁_fin : IsFiniteMeasure (ntkSpectralMeasureOne α X) :=
    (isAmbientSpectralMeasure_ntkSpectralMeasureOne α X).isFiniteMeasure
  have hΓ₂_fin : IsFiniteMeasure (ntkSpectralMeasureTwo α X) :=
    (isAmbientSpectralMeasure_ntkSpectralMeasureTwo α X).isFiniteMeasure
  have hΓ_fin : IsFiniteMeasure (ntkSpectralMeasureJoint α X) :=
    (isAmbientSpectralMeasure_ntkSpectralMeasureJoint α X).isFiniteMeasure
  have _ : IsProbabilityMeasure (Q.map M₁) :=
    (Measure.isProbabilityMeasure_map_iff hM₁_meas.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (νw0.map (reluOuterMat X)) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_reluOuterMat X).aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure (Q.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
  rw [hasMultivariateStableTail_iff]
  intro x hx B hBm hBf
  have hC12_pos : 0 < twoSidedStableTailConst α / twoSidedStableTailConst (α / 2) :=
    div_pos (twoSidedStableTailConst_pos hα)
      (twoSidedStableTailConst_pos ⟨hα2.1, hα2.2.trans one_lt_two⟩)
  have hC22_pos : 0 < twoSidedStableTailConst α / (2 * twoSidedStableTailConst (α / 2)) :=
    div_pos (twoSidedStableTailConst_pos hα)
      (mul_pos two_pos (twoSidedStableTailConst_pos ⟨hα2.1, hα2.2.trans one_lt_two⟩))
  let U₁_idx : Finset (Fin k → Bool) := Finset.univ.filter fun u ↦
    ntkPatternOne X u ≠ 0 ∧ 0 < νw0.real (activationRegion X u)
  let atoms₁ : Finset (Matrix (Fin k) (Fin k) ℝ) := U₁_idx.image
    fun u ↦ ‖ntkPatternOne X u‖⁻¹ • ntkPatternOne X u
  let eVec : Fin d × Bool → EuclideanSpace ℝ (Fin d) := fun q ↦
    (if q.2 then (1 : ℝ) else -1) • EuclideanSpace.single q.1 (1 : ℝ)
  let U₂_idx : Finset (Fin d × Bool) := Finset.univ.filter fun q ↦
    reluOuterMat X (eVec q) ≠ 0
  let atoms₂ : Finset (Matrix (Fin k) (Fin k) ℝ) := U₂_idx.image
    fun q ↦ ‖reluOuterMat X (eVec q)‖⁻¹ • reluOuterMat X (eVec q)
  have hΓ₂_compl : ntkSpectralMeasureTwo α X (atoms₂ : Set (Matrix (Fin k) (Fin k) ℝ))ᶜ = 0 :=
    ntkSpectralMeasureTwo_compl_atoms α X
  let N₁ : Set (EuclideanSpace ℝ (Fin d) × ℝ) :=
    ⋃ u ∈ Finset.univ.filter (fun u : Fin k → Bool ↦ νw0.real (activationRegion X u) = 0),
      activationRegion X u ×ˢ Set.univ
  have hN₁_meas : MeasurableSet N₁ :=
    Finset.measurableSet_biUnion _ fun u _ ↦
      (measurableSet_activationRegion X u).prod MeasurableSet.univ
  have hQ_N₁ : Q N₁ = 0 := by
    refine le_antisymm ?_ zero_le
    refine (measure_biUnion_finset_le _ _).trans (le_of_eq (Finset.sum_eq_zero fun u hu ↦ ?_))
    have hν0 : νw0.real (activationRegion X u) = 0 := (Finset.mem_filter.mp hu).2
    have hνm0 : νw0 (activationRegion X u) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top νw0 _)).mp hν0
    dsimp only [Q]
    rw [Measure.prod_prod, hνm0, zero_mul]
  have hQ_N₁_real : Q.real N₁ = 0 := by simp [measureReal_def, hQ_N₁]
  have hp_atoms₁ : ∀ {p : EuclideanSpace ℝ (Fin d) × ℝ}, p ∉ N₁ → M₁ p ≠ 0 →
      ‖M₁ p‖⁻¹ • M₁ p ∈ atoms₁ := by
    intro ⟨v, w⟩ hpN₁ hM₁_ne
    have hv : v ∈ ⋃ u : Fin k → Bool, activationRegion X u := by
      rw [iUnion_activationRegion]; exact Set.mem_univ v
    rcases Set.mem_iUnion.mp hv with ⟨u, hvu⟩
    have hν_ne : νw0.real (activationRegion X u) ≠ 0 := fun hν0 ↦
      hpN₁ (Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hν0⟩) ⟨hvu, Set.mem_univ w⟩)
    have hν_pos : 0 < νw0.real (activationRegion X u) :=
      lt_of_le_of_ne measureReal_nonneg (Ne.symm hν_ne)
    have hM₁_eq : M₁ (v, w) = (w ^ 2) • ntkPatternOne X u :=
      ntkOneTerm_eq_smul_ntkPatternOne X hvu w
    have hw_ne : w ≠ 0 := fun hz ↦ hM₁_ne (by rw [hM₁_eq, hz, zero_pow two_ne_zero, zero_smul])
    have hMu_ne : ntkPatternOne X u ≠ 0 := fun h0 ↦ hM₁_ne (by rw [hM₁_eq, h0, smul_zero])
    have hdir_eq : ‖M₁ (v, w)‖⁻¹ • M₁ (v, w) = ‖ntkPatternOne X u‖⁻¹ • ntkPatternOne X u := by
      have hw2 : 0 < w ^ 2 := sq_pos_of_ne_zero hw_ne
      have hMu_pos : 0 < ‖ntkPatternOne X u‖ := norm_pos_iff.mpr hMu_ne
      rw [hM₁_eq, norm_smul, Real.norm_of_nonneg hw2.le, smul_smul, mul_inv]
      congr 1
      field_simp [hw2.ne', hMu_pos.ne']
    rw [hdir_eq]
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hMu_ne, hν_pos⟩)
  let Fr : Set E := Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : E) 1 → E) ⁻¹' B)
  have hFr_meas : MeasurableSet Fr :=
    (Metric.isClosed_sphere.isClosedEmbedding_subtypeVal.isClosedMap _
      _root_.isClosed_frontier).measurableSet
  let S_atoms : Finset E := atoms₁.image F₁ ∪ atoms₂.image F₂
  have hS_atoms_prop : ∀ s ∈ S_atoms, ‖s‖ = 1 ∧ s ∉ Fr := by
    intro s hs
    rcases Finset.mem_union.mp hs with hs₁ | hs₂
    · rcases Finset.mem_image.mp hs₁ with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp ha with ⟨u, hu, rfl⟩
      obtain ⟨_, hMu, hν_pos⟩ := Finset.mem_filter.mp hu
      have hMu_pos : 0 < ‖ntkPatternOne X u‖ := norm_pos_iff.mpr hMu
      have ha_norm : ‖‖ntkPatternOne X u‖⁻¹ • ntkPatternOne X u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hMu_pos.ne']
      refine ⟨(norm_toLp_inl _).trans ha_norm, fun hfront ↦ ?_⟩
      have hdir_ge : (1 : ℝ≥0∞) ≤ Measure.dirac (‖ntkPatternOne X u‖⁻¹ • ntkPatternOne X u)
          (F₁ ⁻¹' Fr) := by
        have hmem : ‖ntkPatternOne X u‖⁻¹ • ntkPatternOne X u ∈ F₁ ⁻¹' Fr := hfront
        rw [Measure.dirac_apply' _ (hFr_meas.preimage hF₁_meas), Set.indicator_of_mem hmem]
        exact le_rfl
      have hΓ₁_ge : ENNReal.ofReal (twoSidedStableTailConst α / twoSidedStableTailConst (α / 2)) *
          ENNReal.ofReal (νw0.real (activationRegion X u) * ‖ntkPatternOne X u‖ ^ (α / 2)) * 1 ≤
          ntkSpectralMeasureOne α X (F₁ ⁻¹' Fr) := by
        rw [ntkSpectralMeasureOne_def, smul_apply, smul_eq_mul, finset_sum_measure_apply, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ u))
        rw [smul_apply, smul_eq_mul, unitDiracMat_of_ne_zero hMu]
        exact mul_le_mul_of_nonneg_left hdir_ge zero_le
      have hpos1 :
          0 < ENNReal.ofReal (twoSidedStableTailConst α / twoSidedStableTailConst (α / 2)) *
            ENNReal.ofReal (νw0.real (activationRegion X u) * ‖ntkPatternOne X u‖ ^ (α / 2)) :=
        ENNReal.mul_pos (ENNReal.ofReal_ne_zero_iff.mpr hC12_pos)
          (ENNReal.ofReal_ne_zero_iff.mpr (mul_pos hν_pos (Real.rpow_pos_of_pos hMu_pos _)))
      have hpos : 0 < ENNReal.ofReal (twoSidedStableTailConst α / twoSidedStableTailConst (α / 2)) *
          ENNReal.ofReal (νw0.real (activationRegion X u) * ‖ntkPatternOne X u‖ ^ (α / 2)) * 1 :=
        ENNReal.mul_pos hpos1.ne' one_ne_zero
      have hΓ_le : ntkSpectralMeasureOne α X (F₁ ⁻¹' Fr) ≤ ntkSpectralMeasureJoint α X Fr := by
        rw [ntkSpectralMeasureJoint_def, add_apply, Measure.map_apply hF₁_meas hFr_meas]
        exact le_add_of_le_of_nonneg le_rfl zero_le
      exact (hpos.trans_le (hΓ₁_ge.trans hΓ_le)).not_ge hBf.le
    · rcases Finset.mem_image.mp hs₂ with ⟨b, hb, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
      have hAq : reluOuterMat X (eVec q) ≠ 0 := (Finset.mem_filter.mp hq).2
      have hAq_pos : 0 < ‖reluOuterMat X (eVec q)‖ := norm_pos_iff.mpr hAq
      have hb_norm : ‖‖reluOuterMat X (eVec q)‖⁻¹ • reluOuterMat X (eVec q)‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hAq_pos.ne']
      refine ⟨(norm_toLp_inr _).trans hb_norm, fun hfront ↦ ?_⟩
      let Mq := reluOuterMat X (eVec q)
      have hdir_ge : (1 : ℝ≥0∞) ≤ Measure.dirac (‖Mq‖⁻¹ • Mq) (F₂ ⁻¹' Fr) := by
        have hmem : ‖Mq‖⁻¹ • Mq ∈ F₂ ⁻¹' Fr := hfront
        rw [Measure.dirac_apply' _ (hFr_meas.preimage hF₂_meas), Set.indicator_of_mem hmem]
        exact le_rfl
      have hΓ₂_ge :
          ENNReal.ofReal (twoSidedStableTailConst α / (2 * twoSidedStableTailConst (α / 2))) *
            ENNReal.ofReal (‖Mq‖ ^ (α / 2)) * 1 ≤
          ntkSpectralMeasureTwo α X (F₂ ⁻¹' Fr) := by
        rw [ntkSpectralMeasureTwo_def, smul_apply, smul_eq_mul, finset_sum_measure_apply, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ zero_le
        refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ zero_le) (Finset.mem_univ q.1))
        rw [add_apply]
        cases hq2 : q.2
        · have hev : eVec q = -EuclideanSpace.single q.1 (1 : ℝ) := by simp [eVec, hq2]
          refine le_add_of_nonneg_of_le zero_le ?_
          rw [smul_apply, smul_eq_mul]
          have hMneg : reluOuterMat X (-EuclideanSpace.single q.1 (1 : ℝ)) = Mq := by
            simp [Mq, hev]
          rw [hMneg, unitDiracMat_of_ne_zero hAq]
          exact mul_le_mul_of_nonneg_left hdir_ge zero_le
        · have hev : eVec q = EuclideanSpace.single q.1 (1 : ℝ) := by simp [eVec, hq2]
          refine le_add_of_le_of_nonneg ?_ zero_le
          rw [smul_apply, smul_eq_mul]
          have hMpos : reluOuterMat X (EuclideanSpace.single q.1 (1 : ℝ)) = Mq := by
            simp [Mq, hev]
          rw [hMpos, unitDiracMat_of_ne_zero hAq]
          exact mul_le_mul_of_nonneg_left hdir_ge zero_le
      have hpos1 :
          0 < ENNReal.ofReal
              (twoSidedStableTailConst α / (2 * twoSidedStableTailConst (α / 2))) *
            ENNReal.ofReal (‖Mq‖ ^ (α / 2)) :=
        ENNReal.mul_pos (ENNReal.ofReal_ne_zero_iff.mpr hC22_pos)
          (ENNReal.ofReal_ne_zero_iff.mpr (Real.rpow_pos_of_pos hAq_pos _))
      have hpos :
          0 < ENNReal.ofReal
              (twoSidedStableTailConst α / (2 * twoSidedStableTailConst (α / 2))) *
            ENNReal.ofReal (‖Mq‖ ^ (α / 2)) * 1 :=
        ENNReal.mul_pos hpos1.ne' one_ne_zero
      have hΓ_le : ntkSpectralMeasureTwo α X (F₂ ⁻¹' Fr) ≤ ntkSpectralMeasureJoint α X Fr := by
        rw [ntkSpectralMeasureJoint_def, add_apply, Measure.map_apply hF₂_meas hFr_meas]
        exact le_add_of_nonneg_of_le zero_le le_rfl
      exact (hpos.trans_le (hΓ₂_ge.trans hΓ_le)).not_ge hBf.le
  obtain ⟨η₀, hη₀_pos, hη₀_spec⟩ := exists_atom_sphere_radius S_atoms B hS_atoms_prop
  let Fr₁ : Set (Matrix (Fin k) (Fin k) ℝ) :=
    Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : Matrix (Fin k) (Fin k) ℝ) 1 → _) ⁻¹'
      (F₁ ⁻¹' B))
  let Fr₂ : Set (Matrix (Fin k) (Fin k) ℝ) :=
    Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : Matrix (Fin k) (Fin k) ℝ) 1 → _) ⁻¹'
      (F₂ ⁻¹' B))
  have hFr₁_sub : Fr₁ ⊆ F₁ ⁻¹' Fr := by
    rintro A ⟨⟨A', hA'_sph⟩, hA'_fr, rfl⟩
    let g₁ : Metric.sphere (0 : Matrix (Fin k) (Fin k) ℝ) 1 → Metric.sphere (0 : E) 1 :=
      fun X' ↦ ⟨F₁ X'.1, mem_sphere_zero_iff_norm.mpr <| by
        rw [norm_toLp_inl]
        exact mem_sphere_zero_iff_norm.mp X'.2⟩
    have hg₁_cont : Continuous g₁ :=
      (continuous_toLp_inl.comp continuous_subtype_val).subtype_mk _
    exact ⟨g₁ ⟨A', hA'_sph⟩, hg₁_cont.frontier_preimage_subset _ hA'_fr, rfl⟩
  have hFr₂_sub : Fr₂ ⊆ F₂ ⁻¹' Fr := by
    rintro B₀ ⟨⟨B', hB'_sph⟩, hB'_fr, rfl⟩
    let g₂ : Metric.sphere (0 : Matrix (Fin k) (Fin k) ℝ) 1 → Metric.sphere (0 : E) 1 :=
      fun X' ↦ ⟨F₂ X'.1, mem_sphere_zero_iff_norm.mpr <| by
        rw [norm_toLp_inr]
        exact mem_sphere_zero_iff_norm.mp X'.2⟩
    have hg₂_cont : Continuous g₂ :=
      (continuous_toLp_inr.comp continuous_subtype_val).subtype_mk _
    exact ⟨g₂ ⟨B', hB'_sph⟩, hg₂_cont.frontier_preimage_subset _ hB'_fr, rfl⟩
  have hΓ₁_Fr₁ : ntkSpectralMeasureOne α X Fr₁ = 0 := by
    refine le_antisymm ?_ zero_le
    calc ntkSpectralMeasureOne α X Fr₁
        ≤ ntkSpectralMeasureOne α X (F₁ ⁻¹' Fr) := measure_mono hFr₁_sub
      _ = (ntkSpectralMeasureOne α X).map F₁ Fr := (Measure.map_apply hF₁_meas hFr_meas).symm
      _ ≤ ntkSpectralMeasureJoint α X Fr := by
          rw [ntkSpectralMeasureJoint_def, add_apply]
          exact le_add_of_le_of_nonneg le_rfl zero_le
      _ = 0 := hBf
  have hΓ₂_Fr₂ : ntkSpectralMeasureTwo α X Fr₂ = 0 := by
    refine le_antisymm ?_ zero_le
    calc ntkSpectralMeasureTwo α X Fr₂
        ≤ ntkSpectralMeasureTwo α X (F₂ ⁻¹' Fr) := measure_mono hFr₂_sub
      _ = (ntkSpectralMeasureTwo α X).map F₂ Fr := (Measure.map_apply hF₂_meas hFr_meas).symm
      _ ≤ ntkSpectralMeasureJoint α X Fr := by
          rw [ntkSpectralMeasureJoint_def, add_apply]
          exact le_add_of_nonneg_of_le zero_le le_rfl
      _ = 0 := hBf
  let U₂ : Set (Matrix (Fin k) (Fin k) ℝ) := ⋃ b ∈ atoms₂, Metric.ball b (η₀ / 2)
  have hU₂_open : IsOpen U₂ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hU₂c_meas : MeasurableSet U₂ᶜ := hU₂_open.isClosed_compl.measurableSet
  have hatoms₂_U₂ : (atoms₂ : Set (Matrix (Fin k) (Fin k) ℝ)) ⊆ U₂ := fun b hb ↦
    Set.mem_biUnion (Finset.mem_coe.mp hb) (Metric.mem_ball_self (half_pos hη₀_pos))
  have hΓ₂_U₂c : ntkSpectralMeasureTwo α X U₂ᶜ = 0 :=
    le_antisymm ((measure_mono (Set.compl_subset_compl.mpr hatoms₂_U₂)).trans hΓ₂_compl.le) zero_le
  let Fr_U₂ : Set (Matrix (Fin k) (Fin k) ℝ) :=
    Subtype.val '' frontier ((Subtype.val : Metric.sphere (0 : Matrix (Fin k) (Fin k) ℝ) 1 → _) ⁻¹'
      U₂ᶜ)
  have hΓ₂_FrU₂ : ntkSpectralMeasureTwo α X Fr_U₂ = 0 := by
    refine le_antisymm ?_ zero_le
    have hsub_compl : Fr_U₂ ⊆ U₂ᶜ := by
      rintro M ⟨⟨M', hM'_sph⟩, hM'_fr, rfl⟩
      have hmem_cl := (continuous_subtype_val : Continuous
        (Subtype.val : Metric.sphere (0 : Matrix (Fin k) (Fin k) ℝ) 1 → Matrix (Fin k) (Fin k) ℝ)
        ).closure_preimage_subset U₂ᶜ (frontier_subset_closure hM'_fr)
      rw [hU₂_open.isClosed_compl.closure_eq] at hmem_cl
      exact hmem_cl
    exact (measure_mono hsub_compl).trans hΓ₂_U₂c.le
  have hmap_Z_eq : ∀ S : Set E, MeasurableSet S → (Q.map Z).real S = Q.real (Z ⁻¹' S) :=
    fun S hSm ↦ map_measureReal_apply hZ_meas hSm
  have hmap_M₁_eq : ∀ S : Set (Matrix (Fin k) (Fin k) ℝ), MeasurableSet S →
      (Q.map M₁).real S = Q.real (M₁ ⁻¹' S) :=
    fun S hSm ↦ map_measureReal_apply hM₁_meas hSm
  have hmap_M₂_eq : ∀ S : Set (Matrix (Fin k) (Fin k) ℝ), MeasurableSet S →
      (νw0.map (reluOuterMat X)).real S = Q.real (M₂ ⁻¹' S) := fun S hSm ↦ by
    rw [map_measureReal_apply (measurable_reluOuterMat X) hSm]
    have hpre : M₂ ⁻¹' S = ((reluOuterMat X) ⁻¹' S) ×ˢ Set.univ := by
      ext ⟨v, w⟩; simp [M₂]
    dsimp only [Q]
    rw [hpre, measureReal_prod_prod, probReal_univ, mul_one]
  have hΓjoint_real : (ntkSpectralMeasureJoint α X).real B =
      (ntkSpectralMeasureOne α X).real (F₁ ⁻¹' B) +
        (ntkSpectralMeasureTwo α X).real (F₂ ⁻¹' B) := by
    rw [ntkSpectralMeasureJoint_def, measureReal_def, add_apply,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      Measure.map_apply hF₁_meas hBm, Measure.map_apply hF₂_meas hBm,
      ← measureReal_def, ← measureReal_def]
  rw [hΓjoint_real]
  set C₂ : ℝ := twoSidedStableTailConst (α / 2)
  set L₁ : ℝ := C₂ * x ^ (-(α / 2)) * (ntkSpectralMeasureOne α X).real (F₁ ⁻¹' B)
  set L₂ : ℝ := C₂ * x ^ (-(α / 2)) * (ntkSpectralMeasureTwo α X).real (F₂ ⁻¹' B)
  set L : ℝ := L₁ + L₂
  have hL_eq : C₂ * x ^ (-(α / 2)) *
      ((ntkSpectralMeasureOne α X).real (F₁ ⁻¹' B) +
        (ntkSpectralMeasureTwo α X).real (F₂ ⁻¹' B)) = L := by
    dsimp only [L, L₁, L₂]; ring
  rw [hL_eq, Metric.tendsto_atTop]
  intro δ hδ
  have hcont_eps : ContinuousWithinAt (fun t : ℝ ↦ (1 - t) ^ (-(α / 2)) * L) (Set.Ici 0) 0 := by
    refine ContinuousWithinAt.mul ?_ continuousWithinAt_const
    exact (continuous_const.sub continuous_id).continuousWithinAt.rpow_const
      (Or.inl (by norm_num))
  have hnhds : (fun t : ℝ ↦ (1 - t) ^ (-(α / 2)) * L) ⁻¹' Metric.ball L (δ / 2) ∈ 𝓝[Set.Ici 0] 0 :=
    hcont_eps (by
      simpa only [sub_zero, Real.one_rpow, one_mul] using Metric.ball_mem_nhds L (half_pos hδ))
  obtain ⟨ε₁, hε₁_pos, hε₁_ball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  let ε : ℝ := min (1 / 4) (min (η₀ / 4) (ε₁ / 2))
  have hε_pos : 0 < ε := lt_min (by norm_num) (lt_min (by linarith) (half_pos hε₁_pos))
  have hε_le_quarter : ε ≤ 1 / 4 := min_le_left _ _
  have hε_le_η : ε ≤ η₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_lt_ε₁ : ε < ε₁ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self hε₁_pos)
  have h1mε_pos : 0 < 1 - ε := by linarith
  have hL_eps_lt : (1 - ε) ^ (-(α / 2)) * L < L + δ / 2 := by
    have hmem : ε ∈ Metric.ball 0 ε₁ ∩ Set.Ici (0 : ℝ) :=
      ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hε_pos] using hε_lt_ε₁, hε_pos.le⟩
    have hb := hε₁_ball hmem
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hb
    linarith [(abs_lt.mp hb).2]
  have hL_eps_eq :
      C₂ * ((1 - ε) * x) ^ (-(α / 2)) * (ntkSpectralMeasureOne α X).real (F₁ ⁻¹' B) +
      C₂ * ((1 - ε) * x) ^ (-(α / 2)) * (ntkSpectralMeasureTwo α X).real (F₂ ⁻¹' B) =
        (1 - ε) ^ (-(α / 2)) * L := by
    rw [Real.mul_rpow h1mε_pos.le hx.le]
    dsimp only [L, L₁, L₂]; ring
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' two_pos]; norm_num
  have hsqrt2_ε_lt : Real.sqrt 2 * ε < η₀ / 2 := by nlinarith
  have hlim₁ := (hasMultivariateStableTail_iff _ _ _).mp
    (hasMultivariateStableTail_ntkOne hα X) hx (hBm.preimage hF₁_meas) hΓ₁_Fr₁
  have hlim₂ := (hasMultivariateStableTail_iff _ _ _).mp
    (hasMultivariateStableTail_ntkTwo hα X) hx (hBm.preimage hF₂_meas) hΓ₂_Fr₂
  have hlim₁' := (hasMultivariateStableTail_iff _ _ _).mp
    (hasMultivariateStableTail_ntkOne hα X) (mul_pos h1mε_pos hx) (hBm.preimage hF₁_meas) hΓ₁_Fr₁
  have hlim₂' := (hasMultivariateStableTail_iff _ _ _).mp
    (hasMultivariateStableTail_ntkTwo hα X) (mul_pos h1mε_pos hx) (hBm.preimage hF₂_meas) hΓ₂_Fr₂
  have hlim_U₂ := (hasMultivariateStableTail_iff _ _ _).mp
    (hasMultivariateStableTail_ntkTwo hα X) hx hU₂c_meas hΓ₂_FrU₂
  have hlim_U₂' := (hasMultivariateStableTail_iff _ _ _).mp
    (hasMultivariateStableTail_ntkTwo hα X) (mul_pos h1mε_pos hx) hU₂c_meas hΓ₂_FrU₂
  have hlim_both := tendsto_nat_mul_both_gt_zero hα (mul_pos hε_pos hx) X
  have hm_pre : ∀ {S : Set (Matrix (Fin k) (Fin k) ℝ)} (hSm : MeasurableSet S) (c : ℝ),
      MeasurableSet {M : Matrix (Fin k) (Fin k) ℝ | c < ‖M‖ ∧ (‖M‖⁻¹ • M) ∈ S} := fun hSm c ↦
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (hSm.preimage measurable_unitVec)
  have hm_preE : ∀ (c : ℝ), MeasurableSet {z : E | c < ‖z‖ ∧ (‖z‖⁻¹ • z) ∈ B} := fun c ↦
    (isOpen_lt continuous_const continuous_norm).measurableSet.inter
      (hBm.preimage measurable_unitVec)
  let rSeq : ℕ → ℝ := fun n ↦ (n : ℝ) ^ (1 / (α / 2)) * x
  let En : ℕ → Set (EuclideanSpace ℝ (Fin d) × ℝ) := fun n ↦
    {p | rSeq n < ‖Z p‖ ∧ (‖Z p‖⁻¹ • Z p) ∈ B}
  let A₁ : ℕ → Set (EuclideanSpace ℝ (Fin d) × ℝ) := fun n ↦
    {p | rSeq n < ‖M₁ p‖ ∧ (‖M₁ p‖⁻¹ • M₁ p) ∈ F₁ ⁻¹' B}
  let A₂ : ℕ → Set (EuclideanSpace ℝ (Fin d) × ℝ) := fun n ↦
    {p | rSeq n < ‖M₂ p‖ ∧ (‖M₂ p‖⁻¹ • M₂ p) ∈ F₂ ⁻¹' B}
  let A₁' : ℕ → Set (EuclideanSpace ℝ (Fin d) × ℝ) := fun n ↦
    {p | (1 - ε) * rSeq n < ‖M₁ p‖ ∧ (‖M₁ p‖⁻¹ • M₁ p) ∈ F₁ ⁻¹' B}
  let A₂' : ℕ → Set (EuclideanSpace ℝ (Fin d) × ℝ) := fun n ↦
    {p | (1 - ε) * rSeq n < ‖M₂ p‖ ∧ (‖M₂ p‖⁻¹ • M₂ p) ∈ F₂ ⁻¹' B}
  let Both : ℕ → Set (EuclideanSpace ℝ (Fin d) × ℝ) := fun n ↦
    {p | ε * rSeq n < ‖M₁ p‖ ∧ ε * rSeq n < ‖M₂ p‖}
  let U₂Bad : ℕ → Set (EuclideanSpace ℝ (Fin d) × ℝ) := fun n ↦
    {p | rSeq n < ‖M₂ p‖ ∧ (‖M₂ p‖⁻¹ • M₂ p) ∈ U₂ᶜ}
  let U₂Bad' : ℕ → Set (EuclideanSpace ℝ (Fin d) × ℝ) := fun n ↦
    {p | (1 - ε) * rSeq n < ‖M₂ p‖ ∧ (‖M₂ p‖⁻¹ • M₂ p) ∈ U₂ᶜ}
  have hBoth_meas : ∀ n, MeasurableSet (Both n) := fun n ↦
    ((isOpen_lt continuous_const continuous_norm).measurableSet.preimage hM₁_meas).inter
      ((isOpen_lt continuous_const continuous_norm).measurableSet.preimage hM₂_meas)
  have hU₂Bad_meas : ∀ n, MeasurableSet (U₂Bad n) := fun n ↦
    (hm_pre hU₂c_meas (rSeq n)).preimage hM₂_meas
  have hA₁_meas : ∀ n, MeasurableSet (A₁ n) := fun n ↦
    (hm_pre (hBm.preimage hF₁_meas) (rSeq n)).preimage hM₁_meas
  have hA₂_meas : ∀ n, MeasurableSet (A₂ n) := fun n ↦
    (hm_pre (hBm.preimage hF₂_meas) (rSeq n)).preimage hM₂_meas
  have hcaseB : ∀ {n : ℕ} {p : EuclideanSpace ℝ (Fin d) × ℝ}, 1 ≤ n →
      p ∉ N₁ → rSeq n < ‖Z p‖ → ‖M₂ p‖ ≤ ε * rSeq n →
      (1 - ε) * rSeq n < ‖M₁ p‖ ∧ ((‖Z p‖⁻¹ • Z p) ∈ B ↔ (‖M₁ p‖⁻¹ • M₁ p) ∈ F₁ ⁻¹' B) := by
    intro n p hn hpN₁ hrZ hM₂_le
    have hr_pos : 0 < rSeq n := mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) hx
    have hZ_ne : ‖Z p‖ ≠ 0 := (hr_pos.trans hrZ).ne'
    have hZ_norm : ‖‖Z p‖⁻¹ • Z p‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hZ_ne]
    have hM₁_gt : (1 - ε) * rSeq n < ‖M₁ p‖ :=
      norm_toLp_fst_gt_of_snd_le hr_pos hε_pos.le (by linarith) hrZ hM₂_le
    have hM₁_pos : 0 < ‖M₁ p‖ := (mul_pos h1mε_pos hr_pos).trans hM₁_gt
    have hM₁_ne : M₁ p ≠ 0 := norm_ne_zero_iff.mp hM₁_pos.ne'
    have hatom_mem : F₁ (‖M₁ p‖⁻¹ • M₁ p) ∈ S_atoms :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hp_atoms₁ hpN₁ hM₁_ne))
    have hdist_le : dist (‖Z p‖⁻¹ • Z p) (F₁ (‖M₁ p‖⁻¹ • M₁ p)) ≤ Real.sqrt 2 * ε :=
      dist_unit_toLp_pair_inl_le hM₁_ne hZ_ne
        (hM₂_le.trans (mul_le_mul_of_nonneg_left hrZ.le hε_pos.le))
    have hdist_lt : dist (‖Z p‖⁻¹ • Z p) (F₁ (‖M₁ p‖⁻¹ • M₁ p)) < η₀ :=
      hdist_le.trans_lt (hsqrt2_ε_lt.trans (half_lt_self hη₀_pos))
    exact ⟨hM₁_gt, hη₀_spec (F₁ (‖M₁ p‖⁻¹ • M₁ p)) hatom_mem (‖Z p‖⁻¹ • Z p) hZ_norm hdist_lt⟩
  have hcaseC : ∀ {n : ℕ} {p : EuclideanSpace ℝ (Fin d) × ℝ}, 1 ≤ n →
      rSeq n < ‖Z p‖ → ‖M₁ p‖ ≤ ε * rSeq n → (‖M₂ p‖⁻¹ • M₂ p) ∈ U₂ →
      (1 - ε) * rSeq n < ‖M₂ p‖ ∧ ((‖Z p‖⁻¹ • Z p) ∈ B ↔ (‖M₂ p‖⁻¹ • M₂ p) ∈ F₂ ⁻¹' B) := by
    intro n p hn hrZ hM₁_le hU₂_mem
    have hr_pos : 0 < rSeq n := mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) hx
    have hZ_ne : ‖Z p‖ ≠ 0 := (hr_pos.trans hrZ).ne'
    have hZ_norm : ‖‖Z p‖⁻¹ • Z p‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hZ_ne]
    have hM₂_gt : (1 - ε) * rSeq n < ‖M₂ p‖ :=
      norm_toLp_snd_gt_of_fst_le hr_pos hε_pos.le (by linarith) hrZ hM₁_le
    have hM₂_pos : 0 < ‖M₂ p‖ := (mul_pos h1mε_pos hr_pos).trans hM₂_gt
    have hM₂_ne : M₂ p ≠ 0 := norm_ne_zero_iff.mp hM₂_pos.ne'
    rcases Set.mem_iUnion₂.mp hU₂_mem with ⟨b, hb_at, hb_ball⟩
    have hb_S : F₂ b ∈ S_atoms := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb_at)
    have hdist1 : dist (‖Z p‖⁻¹ • Z p) (F₂ (‖M₂ p‖⁻¹ • M₂ p)) ≤ Real.sqrt 2 * ε :=
      dist_unit_toLp_pair_inr_le hM₂_ne hZ_ne
        (hM₁_le.trans (mul_le_mul_of_nonneg_left hrZ.le hε_pos.le))
    have hdist2 : dist (F₂ (‖M₂ p‖⁻¹ • M₂ p)) (F₂ b) < η₀ / 2 := by
      rw [dist_toLp_inr]
      exact Metric.mem_ball.mp hb_ball
    have hdist_Zb : dist (‖Z p‖⁻¹ • Z p) (F₂ b) < η₀ :=
      (dist_triangle (‖Z p‖⁻¹ • Z p) (F₂ (‖M₂ p‖⁻¹ • M₂ p)) (F₂ b)).trans_lt (by linarith)
    have hF₂_norm : ‖F₂ (‖M₂ p‖⁻¹ • M₂ p)‖ = 1 := by
      rw [norm_toLp_inr, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hM₂_pos.ne']
    have h1 := hη₀_spec (F₂ b) hb_S (‖Z p‖⁻¹ • Z p) hZ_norm hdist_Zb
    have h2 := hη₀_spec (F₂ b) hb_S (F₂ (‖M₂ p‖⁻¹ • M₂ p)) hF₂_norm
      (hdist2.trans (half_lt_self hη₀_pos))
    exact ⟨hM₂_gt, h1.trans h2.symm⟩
  have hEn_upper : ∀ {n : ℕ}, 1 ≤ n →
      En n ⊆ N₁ ∪ Both n ∪ A₁' n ∪ U₂Bad' n ∪ A₂' n := by
    intro n hn p hp
    rcases hp with ⟨hrZ, hpB⟩
    have hr_pos : 0 < rSeq n := mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) hx
    by_cases hpN₁ : p ∈ N₁
    · exact Or.inl (Or.inl (Or.inl (Or.inl hpN₁)))
    · by_cases hpBoth : p ∈ Both n
      · exact Or.inl (Or.inl (Or.inl (Or.inr hpBoth)))
      · by_cases hM₂_le : ‖M₂ p‖ ≤ ε * rSeq n
        · obtain ⟨hgt, hiff⟩ := hcaseB hn hpN₁ hrZ hM₂_le
          exact Or.inl (Or.inl (Or.inr ⟨hgt, hiff.mp hpB⟩))
        · push Not at hM₂_le
          have hM₁_le : ‖M₁ p‖ ≤ ε * rSeq n := by
            by_contra! hM₁_gt
            exact hpBoth ⟨hM₁_gt, hM₂_le⟩
          have hM₂_gt : (1 - ε) * rSeq n < ‖M₂ p‖ :=
            norm_toLp_snd_gt_of_fst_le hr_pos hε_pos.le (by linarith) hrZ hM₁_le
          by_cases hU₂ : (‖M₂ p‖⁻¹ • M₂ p) ∈ U₂
          · obtain ⟨_, hiff⟩ := hcaseC hn hrZ hM₁_le hU₂
            exact Or.inr ⟨hM₂_gt, hiff.mp hpB⟩
          · exact Or.inl (Or.inr ⟨hM₂_gt, hU₂⟩)
  have hA₁_sub : ∀ {n : ℕ}, 1 ≤ n → A₁ n \ (N₁ ∪ Both n) ⊆ En n := by
    intro n hn p ⟨⟨hM₁_gt, hpB₁⟩, hpBad⟩
    have hpN₁ : p ∉ N₁ := fun h ↦ hpBad (Or.inl h)
    have hpBoth : p ∉ Both n := fun h ↦ hpBad (Or.inr h)
    have hr_pos : 0 < rSeq n := mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) hx
    have hZ_gt : rSeq n < ‖Z p‖ := hM₁_gt.trans_le (norm_le_norm_toLp_pair_left _ _)
    have hM₁_eps : ε * rSeq n < ‖M₁ p‖ :=
      (mul_lt_of_lt_one_left hr_pos (by linarith)).trans hM₁_gt
    have hM₂_le : ‖M₂ p‖ ≤ ε * rSeq n := by
      by_contra! hM₂_gt
      exact hpBoth ⟨hM₁_eps, hM₂_gt⟩
    exact ⟨hZ_gt, (hcaseB hn hpN₁ hZ_gt hM₂_le).2.mpr hpB₁⟩
  have hA₂_sub : ∀ {n : ℕ}, 1 ≤ n → A₂ n \ (Both n ∪ U₂Bad n) ⊆ En n := by
    intro n hn p ⟨⟨hM₂_gt, hpB₂⟩, hpBad⟩
    have hpBoth : p ∉ Both n := fun h ↦ hpBad (Or.inl h)
    have hpU₂ : p ∉ U₂Bad n := fun h ↦ hpBad (Or.inr h)
    have hr_pos : 0 < rSeq n := mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) hx
    have hZ_gt : rSeq n < ‖Z p‖ := hM₂_gt.trans_le (norm_le_norm_toLp_pair_right _ _)
    have hM₂_eps : ε * rSeq n < ‖M₂ p‖ :=
      (mul_lt_of_lt_one_left hr_pos (by linarith)).trans hM₂_gt
    have hM₁_le : ‖M₁ p‖ ≤ ε * rSeq n := by
      by_contra! hM₁_gt
      exact hpBoth ⟨hM₁_gt, hM₂_eps⟩
    have hU₂_mem : (‖M₂ p‖⁻¹ • M₂ p) ∈ U₂ := by
      by_contra hnot
      exact hpU₂ ⟨hM₂_gt, hnot⟩
    exact ⟨hZ_gt, (hcaseC hn hZ_gt hM₁_le hU₂_mem).2.mpr hpB₂⟩
  have hdisj : ∀ {n : ℕ}, 1 ≤ n →
      Disjoint (A₁ n \ (N₁ ∪ Both n)) (A₂ n \ (Both n ∪ U₂Bad n)) := by
    intro n hn
    rw [Set.disjoint_left]
    intro p hp₁ hp₂
    have hr_pos : 0 < rSeq n := mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) hx
    have hM₁_eps : ε * rSeq n < ‖M₁ p‖ :=
      (mul_lt_of_lt_one_left hr_pos (by linarith)).trans hp₁.1.1
    have hM₂_le : ‖M₂ p‖ ≤ ε * rSeq n := by
      by_contra! hM₂_gt
      exact hp₁.2 (Or.inr ⟨hM₁_eps, hM₂_gt⟩)
    have hM₂_gt : rSeq n < ‖M₂ p‖ := hp₂.1.1
    linarith [mul_lt_of_lt_one_left hr_pos (show ε < 1 by linarith)]
  have hlim_A₁ : Tendsto (fun n : ℕ ↦ (n : ℝ) * Q.real (A₁ n)) atTop (𝓝 L₁) := by
    refine hlim₁.congr fun n ↦ ?_
    dsimp only [A₁, rSeq]
    rw [hmap_M₁_eq _ (hm_pre (hBm.preimage hF₁_meas) _)]
    rfl
  have hlim_A₂ : Tendsto (fun n : ℕ ↦ (n : ℝ) * Q.real (A₂ n)) atTop (𝓝 L₂) := by
    refine hlim₂.congr fun n ↦ ?_
    dsimp only [A₂, rSeq]
    rw [hmap_M₂_eq _ (hm_pre (hBm.preimage hF₂_meas) _)]
    rfl
  have hlim_A₁' : Tendsto (fun n : ℕ ↦ (n : ℝ) * Q.real (A₁' n)) atTop
      (𝓝 (C₂ * ((1 - ε) * x) ^ (-(α / 2)) * (ntkSpectralMeasureOne α X).real (F₁ ⁻¹' B))) := by
    refine hlim₁'.congr fun n ↦ ?_
    dsimp only [A₁', rSeq]
    rw [hmap_M₁_eq _ (hm_pre (hBm.preimage hF₁_meas) _)]
    congr 2; ext p; simp only [Set.mem_preimage, Set.mem_ofPred_eq, mul_left_comm]
  have hlim_A₂' : Tendsto (fun n : ℕ ↦ (n : ℝ) * Q.real (A₂' n)) atTop
      (𝓝 (C₂ * ((1 - ε) * x) ^ (-(α / 2)) * (ntkSpectralMeasureTwo α X).real (F₂ ⁻¹' B))) := by
    refine hlim₂'.congr fun n ↦ ?_
    dsimp only [A₂', rSeq]
    rw [hmap_M₂_eq _ (hm_pre (hBm.preimage hF₂_meas) _)]
    congr 2; ext p; simp only [Set.mem_preimage, Set.mem_ofPred_eq, mul_left_comm]
  have hlim_U₂Bad : Tendsto (fun n : ℕ ↦ (n : ℝ) * Q.real (U₂Bad n)) atTop (𝓝 0) := by
    have h0 : C₂ * x ^ (-(α / 2)) * (ntkSpectralMeasureTwo α X).real U₂ᶜ = 0 := by
      simp [measureReal_def, hΓ₂_U₂c]
    rw [h0] at hlim_U₂
    refine hlim_U₂.congr fun n ↦ ?_
    dsimp only [U₂Bad, rSeq]
    rw [hmap_M₂_eq _ (hm_pre hU₂c_meas _)]
    rfl
  have hlim_U₂Bad' : Tendsto (fun n : ℕ ↦ (n : ℝ) * Q.real (U₂Bad' n)) atTop (𝓝 0) := by
    have h0 : C₂ * ((1 - ε) * x) ^ (-(α / 2)) * (ntkSpectralMeasureTwo α X).real U₂ᶜ = 0 := by
      simp [measureReal_def, hΓ₂_U₂c]
    rw [h0] at hlim_U₂'
    refine hlim_U₂'.congr fun n ↦ ?_
    dsimp only [U₂Bad', rSeq]
    rw [hmap_M₂_eq _ (hm_pre hU₂c_meas _)]
    congr 2; ext p; simp only [Set.mem_preimage, Set.mem_ofPred_eq, mul_left_comm]
  have hlim_Both' : Tendsto (fun n : ℕ ↦ (n : ℝ) * Q.real (Both n)) atTop (𝓝 0) := by
    refine hlim_both.congr fun n ↦ ?_
    congr 2; ext p; dsimp only [M₁, M₂, Both, rSeq]
    simp only [Set.mem_ofPred_eq, mul_left_comm]
  have hlim_lo : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * Q.real (A₁ n) + (n : ℝ) * Q.real (A₂ n) -
        2 * ((n : ℝ) * Q.real (Both n)) - (n : ℝ) * Q.real (U₂Bad n))
      atTop (𝓝 L) := by
    simpa [L] using ((hlim_A₁.add hlim_A₂).sub (hlim_Both'.const_mul 2)).sub hlim_U₂Bad
  have hlim_hi : Tendsto
      (fun n : ℕ ↦ (n : ℝ) * Q.real (Both n) + (n : ℝ) * Q.real (A₁' n) +
        (n : ℝ) * Q.real (U₂Bad' n) + (n : ℝ) * Q.real (A₂' n))
      atTop (𝓝 ((1 - ε) ^ (-(α / 2)) * L)) := by
    simpa [hL_eps_eq, zero_add, add_zero] using
      ((hlim_Both'.add hlim_A₁').add hlim_U₂Bad').add hlim_A₂'
  have hev_lo := hlim_lo.eventually (Metric.ball_mem_nhds L hδ)
  have hev_hi := hlim_hi.eventually (Metric.ball_mem_nhds ((1 - ε) ^ (-(α / 2)) * L) (half_pos hδ))
  obtain ⟨N, hN⟩ := (eventually_atTop.mp ((eventually_ge_atTop 1).and (hev_lo.and hev_hi)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn1, hlo_ball, hhi_ball⟩ := hN n hn
  have hlo_gt : L - δ < (n : ℝ) * Q.real (A₁ n) + (n : ℝ) * Q.real (A₂ n) -
      2 * ((n : ℝ) * Q.real (Both n)) - (n : ℝ) * Q.real (U₂Bad n) := by
    rw [Real.dist_eq] at hlo_ball
    linarith [(abs_lt.mp hlo_ball).1]
  have hhi_lt : (n : ℝ) * Q.real (Both n) + (n : ℝ) * Q.real (A₁' n) +
      (n : ℝ) * Q.real (U₂Bad' n) + (n : ℝ) * Q.real (A₂' n) < L + δ := by
    rw [Real.dist_eq] at hhi_ball
    linarith [(abs_lt.mp hhi_ball).2, hL_eps_lt]
  have hEn_lo_ineq :
      (n : ℝ) * Q.real (A₁ n) + (n : ℝ) * Q.real (A₂ n) -
        2 * ((n : ℝ) * Q.real (Both n)) - (n : ℝ) * Q.real (U₂Bad n) ≤
      (n : ℝ) * Q.real (En n) := by
    have h1 := measureReal_sub_ge (μ := Q) (A₁ n) (N₁ ∪ Both n)
    have h2 := measureReal_sub_ge (μ := Q) (A₂ n) (Both n ∪ U₂Bad n)
    have hb1 : Q.real (N₁ ∪ Both n) ≤ Q.real (Both n) := by
      have hu := measureReal_union_le (μ := Q) N₁ (Both n)
      rw [hQ_N₁_real, zero_add] at hu; exact hu
    have hb2 : Q.real (Both n ∪ U₂Bad n) ≤ Q.real (Both n) + Q.real (U₂Bad n) :=
      measureReal_union_le (μ := Q) (Both n) (U₂Bad n)
    have hun_eq : Q.real (A₁ n \ (N₁ ∪ Both n)) + Q.real (A₂ n \ (Both n ∪ U₂Bad n)) =
        Q.real ((A₁ n \ (N₁ ∪ Both n)) ∪ (A₂ n \ (Both n ∪ U₂Bad n))) :=
      (measureReal_union (hdisj hn1)
        ((hA₂_meas n).diff ((hBoth_meas n).union (hU₂Bad_meas n)))).symm
    have hun_le : Q.real ((A₁ n \ (N₁ ∪ Both n)) ∪ (A₂ n \ (Both n ∪ U₂Bad n))) ≤ Q.real (En n) :=
      measureReal_mono (Set.union_subset (hA₁_sub hn1) (hA₂_sub hn1)) (measure_ne_top Q _)
    have hQ_le : Q.real (A₁ n) + Q.real (A₂ n) - 2 * Q.real (Both n) - Q.real (U₂Bad n) ≤
        Q.real (En n) := by
      set qA1 := Q.real (A₁ n); set qA2 := Q.real (A₂ n)
      set qB := Q.real (Both n); set qU := Q.real (U₂Bad n)
      set qE := Q.real (En n)
      linarith
    calc (n : ℝ) * Q.real (A₁ n) + (n : ℝ) * Q.real (A₂ n) -
          2 * ((n : ℝ) * Q.real (Both n)) - (n : ℝ) * Q.real (U₂Bad n)
        = (n : ℝ) * (Q.real (A₁ n) + Q.real (A₂ n) - 2 * Q.real (Both n) - Q.real (U₂Bad n)) := by
          ring
      _ ≤ (n : ℝ) * Q.real (En n) := mul_le_mul_of_nonneg_left hQ_le (Nat.cast_nonneg n)
  have hEn_hi_ineq :
      (n : ℝ) * Q.real (En n) ≤
      (n : ℝ) * Q.real (Both n) + (n : ℝ) * Q.real (A₁' n) +
        (n : ℝ) * Q.real (U₂Bad' n) + (n : ℝ) * Q.real (A₂' n) := by
    have hmono := measureReal_mono (hEn_upper hn1) (measure_ne_top Q _)
    have hu1 := measureReal_union_le (μ := Q) (N₁ ∪ Both n ∪ A₁' n ∪ U₂Bad' n) (A₂' n)
    have hu2 := measureReal_union_le (μ := Q) (N₁ ∪ Both n ∪ A₁' n) (U₂Bad' n)
    have hu3 := measureReal_union_le (μ := Q) (N₁ ∪ Both n) (A₁' n)
    have hu4 := measureReal_union_le (μ := Q) N₁ (Both n)
    have hQ_le : Q.real (En n) ≤ Q.real (Both n) + Q.real (A₁' n) + Q.real (U₂Bad' n) +
        Q.real (A₂' n) := by
      set qE := Q.real (En n); set qB := Q.real (Both n); set qA1' := Q.real (A₁' n)
      set qU' := Q.real (U₂Bad' n); set qA2' := Q.real (A₂' n)
      rw [hQ_N₁_real, zero_add] at hu4
      linarith
    calc (n : ℝ) * Q.real (En n)
        ≤ (n : ℝ) * (Q.real (Both n) + Q.real (A₁' n) + Q.real (U₂Bad' n) + Q.real (A₂' n)) :=
          mul_le_mul_of_nonneg_left hQ_le (Nat.cast_nonneg n)
      _ = (n : ℝ) * Q.real (Both n) + (n : ℝ) * Q.real (A₁' n) +
            (n : ℝ) * Q.real (U₂Bad' n) + (n : ℝ) * Q.real (A₂' n) := by
          ring
  have hZ_eq : (Q.map Z).real {y : E | (n : ℝ) ^ (1 / (α / 2)) * x < ‖y‖ ∧ (‖y‖⁻¹ • y) ∈ B} =
      Q.real (En n) := hmap_Z_eq _ (hm_preE _)
  rw [hZ_eq, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2206_08065

