module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Sola, "A note on polydegree $(n,1)$
   rational inner functions, slice matrices, and singularities", arXiv:2207.08961,
   https://arxiv.org/abs/2207.08961, DOI: https://doi.org/10.1007/s00013-022-01812-3. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_08961.ContactOrder
public import Papers.arxiv_2207_08961.IteratedScaling
public import Papers.arxiv_2207_08961.SymPowerFamily

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Symmetric $d$-Variable Integrability Cutoffs and Iterated Slice Power Example

This module establishes the quadratic asymptotics, dyadic-shell integrability thresholds, and
exact local and global $z_d$-derivative integrability indices
$\mathfrak{p}^*(d, N) = 1 + (d - 1) / (2 N)$ for the $N$-fold iterated slice compositions of the
symmetric $d$-variable rational inner family `symRatInner m` ($d = m + 1 \ge 2$), together with
the $d = 2$ contact-order $2N$ realization and the $d = 3, N = 2$ specialization (`3 / 2`).
All declarations live in `namespace Papers.arxiv_2207_08961`.

## Main declarations

* **Quadratic asymptotics and dyadic-shell threshold**: `sliceRefl_diff_symDenom_eq`,
  `sliceRefl_diff_symDenom_sum_sq_bounds`, `sliceRefl_diff_symDenom_norm_sq_bounds`,
  `lintegral_ball_norm_sliceDet_symDenom_pow_lt_top_iff`,
  `isLocalLpDerivAt_symRatInner_one_iff`, `localDerivIntegrabilityIndex_symRatInner_one`,
  `globalDerivIntegrabilityIndex_symRatInner`.
* **Iterated slice cutoffs `\eqref{dNcutoffs}` and specializations**:
  `symIterDenom_eq_iteratedDenom`, `symIterNum_eq_iteratedNum`, `hasFullPolydegree_symDenom`,
  `polydiscSingularitySet_iteratedSliceFun_symRatInner`,
  `isLocalLpDerivAt_iteratedSliceFun_symRatInner_one_iff`,
  `localDerivIntegrabilityIndex_iteratedSliceFun_symRatInner`,
  `isGlobalLpDeriv_iteratedSliceFun_symRatInner_iff`,
  `globalDerivIntegrabilityIndex_iteratedSliceFun_symRatInner`,
  `contactOrder_symIterDenom_one`,
  `localDerivIntegrabilityIndex_iteratedSliceFun_symRatInner_three_two`,
  `iteratedDenom_symDenom_three_two_eq`,
  `globalDerivIntegrabilityIndex_bidiscExample`.

## Source correspondence

In `main.tex` (`arXiv:2207.08961`):

* Example `\label{dpowerex}` and `\eqref{dNcutoffs}` (`main.tex:272-293`):
  `sliceRefl_diff_symDenom_sum_sq_bounds`, `lintegral_ball_norm_sliceDet_symDenom_pow_lt_top_iff`,
  `localDerivIntegrabilityIndex_symRatInner_one`, `globalDerivIntegrabilityIndex_symRatInner`,
  `hasFullPolydegree_symDenom`, `localDerivIntegrabilityIndex_iteratedSliceFun_symRatInner`,
  `globalDerivIntegrabilityIndex_iteratedSliceFun_symRatInner`, `contactOrder_symIterDenom_one`,
  `localDerivIntegrabilityIndex_iteratedSliceFun_symRatInner_three_two`,
  `iteratedDenom_symDenom_three_two_eq`.
-/

public section

namespace Papers.arxiv_2207_08961

open MvPolynomial Complex Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

/-! ### Quadratic asymptotics and exact integrability threshold -/

section QuadraticAsymptotics

/-- Exact trigonometric identity for the reflection difference of `symDenom m` on `polytorus`. -/
theorem sliceRefl_diff_symDenom_eq (m : ℕ) (h : Fin m → ℝ) :
    ‖eval (polydiscChar (fun i ↦ (h i : AddCircle (1 : ℝ)))) (sliceRefl₁ (symDenom m))‖ ^ 2 -
      ‖eval (polydiscChar (fun i ↦ (h i : AddCircle (1 : ℝ)))) (sliceRefl₂ (symDenom m))‖ ^ 2 =
    4 * (∑ i : Fin m, Real.sin (Real.pi * h i) ^ 2) +
      4 * (∑ i : Fin m, Real.sin (Real.pi * h i) ^ 2) ^ 2 +
      (∑ i : Fin m, Real.sin (2 * Real.pi * h i)) ^ 2 := by
  let θ' : Fin m → AddCircle (1 : ℝ) := fun i ↦ (h i : AddCircle (1 : ℝ))
  have htor : polydiscChar θ' ∈ polytorus (Fin m) := polydiscChar_mem_polytorus θ'
  rw [norm_eval_sliceRefl₁_polytorus _ htor, norm_eval_sliceRefl₂_polytorus _ htor,
    slicePoly₂_symDenom, map_neg, map_one, norm_neg, norm_one, one_pow]
  let z : ℂ := eval (polydiscChar θ') (slicePoly₁ (symDenom m))
  have hz_eq : z = ((m + 1 : ℕ) : ℂ) -
      ∑ i : Fin m, Complex.exp (((2 * Real.pi * h i : ℝ) : ℂ) * Complex.I) := by
    dsimp [z]
    rw [slicePoly₁_symDenom, map_sub, eval_C, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [eval_X, polydiscChar_apply, θ', PolydiscHardyCore.circleChar_coe_real]
    congr 1; push_cast; ring
  have hre : z.re = 1 + 2 * ∑ i : Fin m, Real.sin (Real.pi * h i) ^ 2 := by
    rw [hz_eq, Complex.sub_re, Complex.natCast_re, Complex.re_sum]
    simp_rw [Complex.exp_ofReal_mul_I_re]
    have hcos (i : Fin m) :
        1 - Real.cos (2 * Real.pi * h i) = 2 * Real.sin (Real.pi * h i) ^ 2 := by
      have hc := Real.cos_two_mul (Real.pi * h i)
      have hsc := Real.sin_sq_add_cos_sq (Real.pi * h i)
      rw [show 2 * Real.pi * h i = 2 * (Real.pi * h i) by ring, hc]
      linarith
    have hsum : (m : ℝ) - ∑ i : Fin m, Real.cos (2 * Real.pi * h i) =
        2 * ∑ i : Fin m, Real.sin (Real.pi * h i) ^ 2 := by
      calc (m : ℝ) - ∑ i : Fin m, Real.cos (2 * Real.pi * h i)
          = ∑ i : Fin m, (1 - Real.cos (2 * Real.pi * h i)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
        _ = ∑ i : Fin m, (2 * Real.sin (Real.pi * h i) ^ 2) := Finset.sum_congr rfl fun i _ ↦ hcos i
        _ = 2 * ∑ i : Fin m, Real.sin (Real.pi * h i) ^ 2 := (Finset.mul_sum _ _ _).symm
    push_cast
    linarith
  have him : z.im = -∑ i : Fin m, Real.sin (2 * Real.pi * h i) := by
    rw [hz_eq, Complex.sub_im, Complex.natCast_im, zero_sub, Complex.im_sum]
    simp_rw [Complex.exp_ofReal_mul_I_im]
  have hnorm_sq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  change ‖z‖ ^ 2 - 1 = _
  rw [hnorm_sq, hre, him]
  ring

private lemma sliceRefl_diff_symDenom_explicit_sum_sq_bounds {m : ℕ} (h : Fin m → ℝ)
    (hh : ‖h‖ ≤ 1 / 4) :
    16 * (∑ i : Fin m, h i ^ 2) ≤
        ‖eval (polydiscChar (fun i ↦ (h i : AddCircle (1 : ℝ)))) (sliceRefl₁ (symDenom m))‖ ^ 2 -
          ‖eval (polydiscChar (fun i ↦ (h i : AddCircle (1 : ℝ)))) (sliceRefl₂ (symDenom m))‖ ^ 2 ∧
      ‖eval (polydiscChar (fun i ↦ (h i : AddCircle (1 : ℝ)))) (sliceRefl₁ (symDenom m))‖ ^ 2 -
          ‖eval (polydiscChar (fun i ↦ (h i : AddCircle (1 : ℝ)))) (sliceRefl₂ (symDenom m))‖ ^ 2 ≤
        (4 * Real.pi ^ 2 * (2 * (m : ℝ) + 1)) * (∑ i : Fin m, h i ^ 2) := by
  rw [sliceRefl_diff_symDenom_eq]
  set S : ℝ := ∑ i : Fin m, Real.sin (Real.pi * h i) ^ 2
  set T : ℝ := ∑ i : Fin m, Real.sin (2 * Real.pi * h i)
  have hsin_low (i : Fin m) : 4 * h i ^ 2 ≤ Real.sin (Real.pi * h i) ^ 2 := by
    have hi : |h i| ≤ 1 / 4 := by
      have := (norm_le_pi_norm h i).trans hh
      rwa [Real.norm_eq_abs] at this
    have harg0 : 0 ≤ Real.pi * |h i| := mul_nonneg Real.pi_pos.le (abs_nonneg _)
    have harg_le : Real.pi * |h i| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hjord := Real.mul_le_sin harg0 harg_le
    have hsimp : 2 / Real.pi * (Real.pi * |h i|) = 2 * |h i| := by
      field_simp [Real.pi_ne_zero]
    rw [hsimp] at hjord
    have habs_sin : |Real.sin (Real.pi * h i)| = Real.sin (Real.pi * |h i|) := by
      rcases le_or_gt 0 (h i) with hpos | hneg
      · rw [abs_of_nonneg hpos, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg Real.pi_pos.le hpos) (by nlinarith [Real.pi_pos, abs_of_nonneg hpos]))]
      · have hnt : 0 ≤ Real.pi * (-h i) := mul_nonneg Real.pi_pos.le (by linarith)
        have hnt_le : Real.pi * (-h i) ≤ Real.pi := by nlinarith [Real.pi_pos, abs_of_neg hneg]
        rw [abs_of_neg hneg, show Real.pi * h i = -(Real.pi * (-h i)) by ring,
          Real.sin_neg, abs_neg, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnt hnt_le)]
    have h2 : 2 * |h i| ≤ |Real.sin (Real.pi * h i)| := by rw [habs_sin]; exact hjord
    have hsq := (sq_le_sq₀ (by positivity) (abs_nonneg _)).mpr h2
    rw [mul_pow, sq_abs, sq_abs] at hsq
    linarith
  have hS_ge : 4 * (∑ i : Fin m, h i ^ 2) ≤ S := by
    calc 4 * (∑ i : Fin m, h i ^ 2) = ∑ i : Fin m, (4 * h i ^ 2) := Finset.mul_sum _ _ _
      _ ≤ ∑ i : Fin m, Real.sin (Real.pi * h i) ^ 2 := Finset.sum_le_sum fun i _ ↦ hsin_low i
  have hS_le : S ≤ Real.pi ^ 2 * (∑ i : Fin m, h i ^ 2) := by
    calc S ≤ ∑ i : Fin m, (Real.pi * h i) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs (Real.sin _), ← sq_abs (Real.pi * h i)]
          exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (Real.abs_sin_le_abs)
      _ = Real.pi ^ 2 * (∑ i : Fin m, h i ^ 2) := by
          simp_rw [mul_pow]; rw [← Finset.mul_sum]
  have hS_le_m : S ≤ (m : ℝ) := by
    calc S ≤ ∑ _i : Fin m, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ Real.sin_sq_le_one _
      _ = (m : ℝ) := by simp
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_sq_le : S ^ 2 ≤ (m : ℝ) * Real.pi ^ 2 * (∑ i : Fin m, h i ^ 2) := by
    calc S ^ 2 = S * S := sq S
      _ ≤ (m : ℝ) * (Real.pi ^ 2 * (∑ i : Fin m, h i ^ 2)) :=
          mul_le_mul hS_le_m hS_le hS_nonneg (Nat.cast_nonneg m)
      _ = (m : ℝ) * Real.pi ^ 2 * (∑ i : Fin m, h i ^ 2) := by ring
  have hT_sq_le : T ^ 2 ≤ 4 * (m : ℝ) * Real.pi ^ 2 * (∑ i : Fin m, h i ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin m ↦ (1 : ℝ)) (fun i : Fin m ↦ Real.sin (2 * Real.pi * h i))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at hcs
    have hsum_sin2 : ∑ i : Fin m, Real.sin (2 * Real.pi * h i) ^ 2 ≤
        4 * Real.pi ^ 2 * (∑ i : Fin m, h i ^ 2) := by
      calc ∑ i : Fin m, Real.sin (2 * Real.pi * h i) ^ 2
          ≤ ∑ i : Fin m, (2 * Real.pi * h i) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs (Real.sin _), ← sq_abs (2 * Real.pi * h i)]
            exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr Real.abs_sin_le_abs
        _ = 4 * Real.pi ^ 2 * (∑ i : Fin m, h i ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    calc T ^ 2 ≤ (m : ℝ) * ∑ i : Fin m, Real.sin (2 * Real.pi * h i) ^ 2 := hcs
      _ ≤ (m : ℝ) * (4 * Real.pi ^ 2 * (∑ i : Fin m, h i ^ 2)) :=
          mul_le_mul_of_nonneg_left hsum_sin2 (Nat.cast_nonneg m)
      _ = 4 * (m : ℝ) * Real.pi ^ 2 * (∑ i : Fin m, h i ^ 2) := by ring
  refine ⟨?_, ?_⟩
  · nlinarith [sq_nonneg S, sq_nonneg T]
  · linarith

/-- Two-sided sum-of-squares quadratic equivalence for `symDenom m` near `0` (`main.tex:276`). -/
theorem sliceRefl_diff_symDenom_sum_sq_bounds {m : ℕ} (hm : 1 ≤ m) :
    ∃ c_low c_high : ℝ, 0 < c_low ∧ c_low ≤ c_high ∧ ∀ h : Fin m → ℝ, ‖h‖ ≤ 1 / 4 →
      c_low * (∑ i : Fin m, h i ^ 2) ≤
          ‖eval (polydiscChar (fun i ↦ (h i : AddCircle (1 : ℝ)))) (sliceRefl₁ (symDenom m))‖ ^ 2 -
            ‖eval (polydiscChar (fun i ↦ (h i : AddCircle (1 : ℝ))))
              (sliceRefl₂ (symDenom m))‖ ^ 2 ∧
        ‖eval (polydiscChar (fun i ↦ (h i : AddCircle (1 : ℝ)))) (sliceRefl₁ (symDenom m))‖ ^ 2 -
            ‖eval (polydiscChar (fun i ↦ (h i : AddCircle (1 : ℝ))))
              (sliceRefl₂ (symDenom m))‖ ^ 2 ≤
          c_high * (∑ i : Fin m, h i ^ 2) := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  refine ⟨16, 4 * Real.pi ^ 2 * (2 * (m : ℝ) + 1), by norm_num, by nlinarith,
    fun h hh ↦ sliceRefl_diff_symDenom_explicit_sum_sq_bounds h hh⟩

private lemma pi_norm_sq_le_sum_sq {m : ℕ} (h : Fin m → ℝ) :
    ‖h‖ ^ 2 ≤ ∑ i : Fin m, h i ^ 2 := by
  by_cases hm : m = 0
  · subst hm
    have h0 : h = 0 := funext fun i ↦ Fin.elim0 i
    simp [h0]
  · have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hm⟩⟩
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image Finset.univ (fun i : Fin m ↦ ‖h i‖) hne
    have hnorm_le : ‖h‖ ≤ ‖h i₀‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg (h i₀))).mpr fun i ↦ hi₀ i (Finset.mem_univ i)
    have hsq_le : ‖h‖ ^ 2 ≤ h i₀ ^ 2 := by
      have h1 := (sq_le_sq₀ (norm_nonneg h) (norm_nonneg (h i₀))).mpr hnorm_le
      rwa [Real.norm_eq_abs, sq_abs] at h1
    exact hsq_le.trans (Finset.single_le_sum (fun i _ ↦ sq_nonneg (h i)) (Finset.mem_univ i₀))

private lemma sum_sq_le_mul_pi_norm_sq {m : ℕ} (h : Fin m → ℝ) :
    ∑ i : Fin m, h i ^ 2 ≤ (m : ℝ) * ‖h‖ ^ 2 := by
  calc ∑ i : Fin m, h i ^ 2 ≤ ∑ _i : Fin m, ‖h‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        have hi := norm_le_pi_norm h i
        rw [Real.norm_eq_abs] at hi
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (norm_nonneg h)).mpr hi
    _ = (m : ℝ) * ‖h‖ ^ 2 := by simp

/-- Two-sided sup-norm quadratic equivalence for `symDenom m` near `0`. -/
theorem sliceRefl_diff_symDenom_norm_sq_bounds {m : ℕ} (hm : 1 ≤ m) :
    ∃ c_low c_high : ℝ, 0 < c_low ∧ c_low ≤ c_high ∧ ∀ h : Fin m → ℝ, ‖h‖ ≤ 1 / 4 →
      c_low * ‖h‖ ^ 2 ≤
          ‖eval (polydiscChar (fun i ↦ (h i : AddCircle (1 : ℝ)))) (sliceRefl₁ (symDenom m))‖ ^ 2 -
            ‖eval (polydiscChar (fun i ↦ (h i : AddCircle (1 : ℝ))))
              (sliceRefl₂ (symDenom m))‖ ^ 2 ∧
        ‖eval (polydiscChar (fun i ↦ (h i : AddCircle (1 : ℝ)))) (sliceRefl₁ (symDenom m))‖ ^ 2 -
            ‖eval (polydiscChar (fun i ↦ (h i : AddCircle (1 : ℝ))))
              (sliceRefl₂ (symDenom m))‖ ^ 2 ≤
          c_high * ‖h‖ ^ 2 := by
  obtain ⟨c_low, c_high, hc_low, hc_le, hbd⟩ := sliceRefl_diff_symDenom_sum_sq_bounds hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  refine ⟨c_low, c_high * (m : ℝ), hc_low, by nlinarith, fun h hh ↦ ?_⟩
  obtain ⟨hlow, hhigh⟩ := hbd h hh
  refine ⟨?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left (pi_norm_sq_le_sum_sq h) hc_low.le).trans hlow
  · exact hhigh.trans (by
      calc c_high * (∑ i : Fin m, h i ^ 2)
          ≤ c_high * ((m : ℝ) * ‖h‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (sum_sq_le_mul_pi_norm_sq h) (hc_low.le.trans hc_le)
        _ = (c_high * (m : ℝ)) * ‖h‖ ^ 2 := by ring)

private lemma polydiscTorusMeasure_setLIntegral_ball_zero_eq {m : ℕ} {ε : ℝ}
    (hε0 : 0 < ε) (hε_half : ε < 1 / 2)
    (f : (Fin m → AddCircle (1 : ℝ)) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ θ' in Metric.ball (0 : Fin m → AddCircle (1 : ℝ)) ε, f θ' ∂(polydiscTorusMeasure m) =
      ∫⁻ h in Metric.ball (0 : Fin m → ℝ) ε,
        f (fun i ↦ (h i : AddCircle (1 : ℝ))) ∂(volume : Measure (Fin m → ℝ)) := by
  have : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hvol_circle : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have htorus_eq : polydiscTorusMeasure m =
      Measure.pi (fun _ : Fin m ↦ (volume : Measure (AddCircle (1 : ℝ)))) := by
    rw [polydiscTorusMeasure_def]; congr 1; funext _; exact hvol_circle.symm
  let I_box : Set (Fin m → ℝ) := Set.univ.pi fun _ ↦ Set.Ioc (-1 / 2 : ℝ) (1 / 2)
  let T : (Fin m → ℝ) → (Fin m → AddCircle (1 : ℝ)) := fun h i ↦ (h i : AddCircle (1 : ℝ))
  have hmp_mk1 : MeasurePreserving ((↑) : ℝ → AddCircle (1 : ℝ))
      (volume.restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) (volume : Measure (AddCircle (1 : ℝ))) := by
    have hm := AddCircle.measurePreserving_mk (1 : ℝ) (-1 / 2)
    rwa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] at hm
  have hmp_mk : MeasurePreserving T
      ((volume : Measure (Fin m → ℝ)).restrict I_box) (polydiscTorusMeasure m) := by
    rw [htorus_eq]
    have hpi_res : ((volume : Measure (Fin m → ℝ)).restrict I_box) =
        Measure.pi (fun _ : Fin m ↦
          (volume : Measure ℝ).restrict (Set.Ioc (-1 / 2 : ℝ) (1 / 2))) := by
      change (Measure.pi fun _ : Fin m ↦ (volume : Measure ℝ)).restrict I_box = _
      rw [Measure.restrict_pi_pi]
    rw [hpi_res]; exact measurePreserving_pi _ _ fun _ ↦ hmp_mk1
  have hT_cont : Continuous T :=
    continuous_pi fun i ↦ (AddCircle.continuous_mk' 1).comp (continuous_apply i)
  rw [← hmp_mk.setLIntegral_comp_preimage (s := Metric.ball 0 ε) measurableSet_ball hf,
    Measure.restrict_restrict (measurableSet_ball.preimage hT_cont.measurable)]
  have hset_eq : T ⁻¹' Metric.ball (0 : Fin m → AddCircle (1 : ℝ)) ε ∩ I_box =
      Metric.ball (0 : Fin m → ℝ) ε := by
    ext h
    simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right,
      pi_norm_lt_iff hε0, I_box, Set.mem_pi, Set.mem_univ, Set.mem_Ioc, true_implies]
    constructor
    · rintro ⟨hT, hI⟩ i
      have hTi := hT i
      have hIi := hI i
      have habs_le : |h i| ≤ |1| / 2 := by
        rw [abs_one, abs_le]; constructor <;> linarith
      have hnorm := (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr habs_le
      rw [Real.norm_eq_abs, ← hnorm]
      exact hTi
    · intro hh
      refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
      · have hi : |h i| < ε := by simpa [Real.norm_eq_abs] using hh i
        have habs_le : |h i| ≤ |1| / 2 := by rw [abs_one]; linarith
        change ‖(h i : AddCircle (1 : ℝ))‖ < ε
        rwa [(AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr habs_le]
      · have hi : |h i| < ε := by simpa [Real.norm_eq_abs] using hh i
        have hlr := abs_lt.mp hi
        exact ⟨by linarith, by linarith⟩
  rw [hset_eq]

private lemma volume_ball_zero_fin {m : ℕ} {R : ℝ} (hR : 0 < R) :
    (volume : Measure (Fin m → ℝ)) (Metric.ball (0 : Fin m → ℝ) R) =
      ENNReal.ofReal ((2 * R) ^ m) := by
  have hball : Metric.ball (0 : Fin m → ℝ) R = Set.univ.pi fun _ : Fin m ↦ Set.Ioo (-R) R := by
    ext h
    simp only [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hR, Real.norm_eq_abs, abs_lt,
      Set.mem_pi, Set.mem_univ, Set.mem_Ioo, true_implies]
  rw [hball]
  change Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi, Finset.prod_congr rfl (g := fun _ ↦ ENNReal.ofReal (2 * R)) fun _ _ ↦ by
      rw [Real.volume_Ioo]; congr 1; ring,
    Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow (by positivity)]

/-- **Exact dyadic-shell integrability threshold `\eqref{dNcutoffs}`**: for `m ≥ 1`, `N ≥ 1`,
`q ≥ 1`, and `0 < ε < 1 / 4`, the local $L^{q}$ slice-determinant power integral on
`Metric.ball 0 ε` is finite if and only if `q < 1 + m / (2 * N)`. -/
theorem lintegral_ball_norm_sliceDet_symDenom_pow_lt_top_iff {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {q ε : ℝ} (hq : 1 ≤ q) (hε0 : 0 < ε) (hε : ε < 1 / 4) :
    (∫⁻ θ' in Metric.ball (0 : Fin m → AddCircle (1 : ℝ)) ε,
        ENNReal.ofReal (‖sliceDet (symDenom m) 1 (polydiscChar θ')‖ ^ N) ^ (1 - q)
        ∂(polydiscTorusMeasure m) < ⊤) ↔
      q < 1 + (m : ℝ) / (2 * (N : ℝ)) := by
  have hf_meas : Measurable (fun θ' : Fin m → AddCircle (1 : ℝ) ↦
      ENNReal.ofReal (‖sliceDet (symDenom m) 1 (polydiscChar θ')‖ ^ N) ^ (1 - q)) := by
    have hcont : Continuous (fun θ' : Fin m → AddCircle (1 : ℝ) ↦
        ‖sliceDet (symDenom m) 1 (polydiscChar θ')‖ ^ N) := by
      simp_rw [← eval_sliceDetPoly]
      exact (((continuous_eval _).comp (continuous_polydiscChar m)).norm).pow N
    exact (ENNReal.continuous_ofReal.comp hcont).measurable.pow_const (1 - q)
  rw [polydiscTorusMeasure_setLIntegral_ball_zero_eq hε0 (by linarith) _ hf_meas]
  let G : (Fin m → ℝ) → ℝ := fun h ↦
    ‖sliceDet (symDenom m) 1 (polydiscChar (fun i ↦ (h i : AddCircle (1 : ℝ))))‖
  have hG_eq (h : Fin m → ℝ) :
      G h =
        ‖eval (polydiscChar (fun i ↦ (h i : AddCircle (1 : ℝ)))) (sliceRefl₁ (symDenom m))‖ ^ 2 -
          ‖eval (polydiscChar (fun i ↦ (h i : AddCircle (1 : ℝ))))
            (sliceRefl₂ (symDenom m))‖ ^ 2 := by
    dsimp [G]
    rw [norm_sliceDet_eq_polytorus_of_isStable (isStableOnPolydisc_symDenom m)
      (degreeOf_symDenom m (Fin.last m)).le 1 (polydiscChar_mem_polytorus _), norm_one, one_mul]
  obtain ⟨c_low, c_high, hc_low, hc_le, hbd⟩ := sliceRefl_diff_symDenom_norm_sq_bounds hm
  have hc_high : 0 < c_high := lt_of_lt_of_le hc_low hc_le
  have hvol0 : (volume : Measure (Fin m → ℝ)) ({0} : Set (Fin m → ℝ)) = 0 := by
    have h0_eq : ({0} : Set (Fin m → ℝ)) = Set.univ.pi fun _ : Fin m ↦ ({0} : Set ℝ) := by
      ext x; simp [funext_iff]
    rw [h0_eq]
    change Measure.pi (fun _ : Fin m ↦ (volume : Measure ℝ)) _ = 0
    rw [Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hm⟩ : Fin m)) Real.volume_singleton
  let r : ℕ → ℝ := fun k ↦ ε * (1 / 2 : ℝ) ^ k
  have hr_pos (k : ℕ) : 0 < r k := mul_pos hε0 (pow_pos (by norm_num) k)
  let S : ℕ → Set (Fin m → ℝ) := fun k ↦
    Metric.ball (0 : Fin m → ℝ) (r k) \ Metric.ball (0 : Fin m → ℝ) (r (k + 1))
  have hS_meas (k : ℕ) : MeasurableSet (S k) := measurableSet_ball.diff measurableSet_ball
  have hS_disj_lt {k₁ k₂ : ℕ} (hlt : k₁ < k₂) : Disjoint (S k₁) (S k₂) :=
    Set.disjoint_left.mpr fun h h1 h2 ↦ by
      have hge1 : r (k₁ + 1) ≤ ‖h‖ := by
        have hnot := h1.2
        rw [Metric.mem_ball, dist_zero_right] at hnot
        linarith
      have hlt2 : ‖h‖ < r k₂ := by simpa [Metric.mem_ball, dist_zero_right] using h2.1
      have hr_le : r k₂ ≤ r (k₁ + 1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_of_lt hlt)) hε0.le
      linarith
  have hS_disj : Pairwise fun k₁ k₂ ↦ Disjoint (S k₁) (S k₂) := fun k₁ k₂ hne ↦
    (lt_or_gt_of_ne hne).elim hS_disj_lt fun hgt ↦ (hS_disj_lt hgt).symm
  have hS_union : (⋃ k : ℕ, S k) = Metric.ball (0 : Fin m → ℝ) ε \ {0} := by
    ext h
    simp only [Set.mem_iUnion, S, Set.mem_sdiff, Metric.mem_ball, dist_zero_right,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨k, hlt, hge⟩
      have hle_eps : r k ≤ ε :=
        mul_le_of_le_one_right hε0.le (pow_le_one₀ (by norm_num) (by norm_num))
      refine ⟨lt_of_lt_of_le hlt hle_eps, fun h0 ↦ hge ?_⟩
      rw [h0, norm_zero]; exact hr_pos (k + 1)
    · rintro ⟨hlt, hne⟩
      have hnorm_pos : 0 < ‖h‖ := norm_pos_iff.mpr hne
      have hex : ∃ n : ℕ, r n ≤ ‖h‖ := by
        have htend : Tendsto r atTop (𝓝 0) := by
          have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
            (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ε
          simpa [r] using this
        obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds hnorm_pos)).exists
        exact ⟨n, le_of_lt hn⟩
      classical
      let n₀ := Nat.find hex
      have hn₀_le : r n₀ ≤ ‖h‖ := Nat.find_spec hex
      have hn₀_pos : 0 < n₀ := by
        by_contra h0
        have heq0 : n₀ = 0 := by omega
        rw [heq0] at hn₀_le
        simp only [r, pow_zero, mul_one] at hn₀_le
        linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn₀_pos)
      refine ⟨k, ?_, ?_⟩
      · have hlt_n := Nat.find_min hex (show k < n₀ by omega)
        push Not at hlt_n
        exact hlt_n
      · rw [hk, Nat.succ_eq_add_one] at hn₀_le
        exact not_lt.mpr hn₀_le
  have hI_eq :
      ∫⁻ h in Metric.ball (0 : Fin m → ℝ) ε,
          ENNReal.ofReal (G h ^ N) ^ (1 - q) ∂(volume : Measure (Fin m → ℝ)) =
        ∑' k : ℕ, ∫⁻ h in S k,
          ENNReal.ofReal (G h ^ N) ^ (1 - q) ∂(volume : Measure (Fin m → ℝ)) := by
    have hsplit : Metric.ball (0 : Fin m → ℝ) ε =
        (Metric.ball (0 : Fin m → ℝ) ε \ {0}) ∪ {0} := by
      ext h; by_cases hh : h = 0 <;> simp [hh, Metric.mem_ball_self hε0]
    rw [hsplit, lintegral_union (measurableSet_singleton (0 : Fin m → ℝ)) Set.disjoint_sdiff_left,
      setLIntegral_measure_zero _ _ hvol0, add_zero, ← hS_union, lintegral_iUnion hS_meas hS_disj]
  let C_vol : ℝ := (2 * ε) ^ m * (1 - (1 / 2 : ℝ) ^ m)
  have hC_vol_pos : 0 < C_vol := by
    have hhalf_lt : (1 / 2 : ℝ) ^ m < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    exact mul_pos (pow_pos (by linarith) m) (sub_pos.mpr hhalf_lt)
  have hvol_S (k : ℕ) : (volume : Measure (Fin m → ℝ)) (S k) =
      ENNReal.ofReal (C_vol * ((1 / 2 : ℝ) ^ m) ^ k) := by
    have hsub : Metric.ball (0 : Fin m → ℝ) (r (k + 1)) ⊆ Metric.ball (0 : Fin m → ℝ) (r k) :=
      Metric.ball_subset_ball (mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)) hε0.le)
    rw [measure_sdiff hsub measurableSet_ball.nullMeasurableSet
        (by rw [volume_ball_zero_fin (hr_pos (k + 1))]; exact ENNReal.ofReal_ne_top),
      volume_ball_zero_fin (hr_pos k), volume_ball_zero_fin (hr_pos (k + 1)),
      ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1
    dsimp [C_vol, r]
    rw [show 2 * (ε * (1 / 2 : ℝ) ^ k) = (2 * ε) * (1 / 2 : ℝ) ^ k by ring,
      show 2 * (ε * (1 / 2 : ℝ) ^ (k + 1)) = (2 * ε) * ((1 / 2 : ℝ) ^ k * (1 / 2 : ℝ)) by
        rw [pow_succ]; ring,
      mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k m, pow_mul]
    ring
  let α : ℝ := 2 * (N : ℝ) * (1 - q) + (m : ℝ)
  let ρ : ℝ := (1 / 2 : ℝ) ^ α
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (by norm_num) α
  let K_low : ℝ := (c_high ^ N * ε ^ (2 * N)) ^ (1 - q) * C_vol
  let K_high : ℝ := (c_low ^ N * (ε / 2) ^ (2 * N)) ^ (1 - q) * C_vol
  have hK_low_pos : 0 < K_low :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos (pow_pos hc_high N) (pow_pos hε0 _)) _) hC_vol_pos
  have hK_high_pos : 0 < K_high :=
    mul_pos (Real.rpow_pos_of_pos (mul_pos (pow_pos hc_low N) (pow_pos (half_pos hε0) _)) _)
      hC_vol_pos
  have hpow_r_eq (a : ℝ) (ha : 0 < a) (k : ℕ) :
      ((a * (1 / 2 : ℝ) ^ k) ^ (2 * N)) ^ (1 - q) * ((1 / 2 : ℝ) ^ m) ^ k =
        (a ^ (2 * N)) ^ (1 - q) * ρ ^ k := by
    have hhalf_k : 0 < (1 / 2 : ℝ) ^ k := pow_pos (by norm_num) k
    rw [mul_pow, Real.mul_rpow (pow_nonneg ha.le _) (pow_nonneg hhalf_k.le _), mul_assoc]
    congr 1
    rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ k) (2 * N), ← Real.rpow_mul hhalf_k.le,
      ← Real.rpow_natCast ((1 / 2 : ℝ) ^ m) k, ← Real.rpow_natCast (1 / 2 : ℝ) m,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.rpow_natCast (1 / 2 : ℝ) k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2),
      ← Real.rpow_natCast ρ k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    push_cast [α]
    ring
  have hterm_bounds (k : ℕ) :
      ENNReal.ofReal K_low * ENNReal.ofReal ρ ^ k ≤
          ∫⁻ h in S k, ENNReal.ofReal (G h ^ N) ^ (1 - q) ∂(volume : Measure (Fin m → ℝ)) ∧
        ∫⁻ h in S k, ENNReal.ofReal (G h ^ N) ^ (1 - q) ∂(volume : Measure (Fin m → ℝ)) ≤
          ENNReal.ofReal K_high * ENNReal.ofReal ρ ^ k := by
    have hpt (h : Fin m → ℝ) (hh : h ∈ S k) :
        ENNReal.ofReal (c_high ^ N * r k ^ (2 * N)) ^ (1 - q) ≤
            ENNReal.ofReal (G h ^ N) ^ (1 - q) ∧
          ENNReal.ofReal (G h ^ N) ^ (1 - q) ≤
            ENNReal.ofReal (c_low ^ N * r (k + 1) ^ (2 * N)) ^ (1 - q) := by
      have hlt_k : ‖h‖ < r k := by simpa [Metric.mem_ball, dist_zero_right] using hh.1
      have hge_k : r (k + 1) ≤ ‖h‖ := by
        have hnot := hh.2; rw [Metric.mem_ball, dist_zero_right] at hnot; linarith
      have hh_14 : ‖h‖ ≤ 1 / 4 := by
        have hle_eps : r k ≤ ε :=
          mul_le_of_le_one_right hε0.le (pow_le_one₀ (by norm_num) (by norm_num))
        linarith
      obtain ⟨hlow, hhigh⟩ := hbd h hh_14
      rw [← hG_eq h] at hlow hhigh
      have hG_low : c_low ^ N * r (k + 1) ^ (2 * N) ≤ G h ^ N := by
        have h1 : c_low * r (k + 1) ^ 2 ≤ G h :=
          (mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (hr_pos (k + 1)).le (norm_nonneg h)).mpr hge_k) hc_low.le).trans hlow
        calc c_low ^ N * r (k + 1) ^ (2 * N) = c_low ^ N * (r (k + 1) ^ 2) ^ N := by
              rw [← pow_mul, mul_comm 2 N]
          _ = (c_low * r (k + 1) ^ 2) ^ N := (mul_pow _ _ _).symm
          _ ≤ G h ^ N := pow_le_pow_left₀ (by positivity) h1 N
      have hG_high : G h ^ N ≤ c_high ^ N * r k ^ (2 * N) := by
        have h1 : G h ≤ c_high * r k ^ 2 :=
          hhigh.trans (mul_le_mul_of_nonneg_left
            ((sq_le_sq₀ (norm_nonneg h) (hr_pos k).le).mpr hlt_k.le) hc_high.le)
        calc G h ^ N ≤ (c_high * r k ^ 2) ^ N :=
              pow_le_pow_left₀ (lt_of_lt_of_le (by positivity)
                ((mul_le_mul_of_nonneg_left ((sq_le_sq₀ (hr_pos (k + 1)).le
                  (norm_nonneg h)).mpr hge_k) hc_low.le).trans hlow)).le h1 N
          _ = c_high ^ N * r k ^ (2 * N) := by rw [mul_pow, ← pow_mul]
      have hpos_low : 0 < c_low ^ N * r (k + 1) ^ (2 * N) :=
        mul_pos (pow_pos hc_low N) (pow_pos (hr_pos (k + 1)) _)
      have hpos_G : 0 < G h ^ N := lt_of_lt_of_le hpos_low hG_low
      have hpos_high : 0 < c_high ^ N * r k ^ (2 * N) := lt_of_lt_of_le hpos_G hG_high
      refine ⟨?_, ?_⟩
      · rw [ENNReal.ofReal_rpow_of_pos hpos_high, ENNReal.ofReal_rpow_of_pos hpos_G]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hpos_G hG_high (by linarith))
      · rw [ENNReal.ofReal_rpow_of_pos hpos_G, ENNReal.ofReal_rpow_of_pos hpos_low]
        exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hpos_low hG_low (by linarith))
    have hlow_int : ENNReal.ofReal (c_high ^ N * r k ^ (2 * N)) ^ (1 - q) *
        (volume : Measure (Fin m → ℝ)) (S k) ≤
        ∫⁻ h in S k, ENNReal.ofReal (G h ^ N) ^ (1 - q) ∂(volume : Measure (Fin m → ℝ)) := by
      rw [← setLIntegral_const (S k)]
      exact setLIntegral_mono_ae' (hS_meas k) (Eventually.of_forall fun h hh ↦ (hpt h hh).1)
    have hhigh_int :
        ∫⁻ h in S k, ENNReal.ofReal (G h ^ N) ^ (1 - q) ∂(volume : Measure (Fin m → ℝ)) ≤
          ENNReal.ofReal (c_low ^ N * r (k + 1) ^ (2 * N)) ^ (1 - q) *
            (volume : Measure (Fin m → ℝ)) (S k) := by
      rw [← setLIntegral_const (S k)]
      exact setLIntegral_mono_ae' (hS_meas k) (Eventually.of_forall fun h hh ↦ (hpt h hh).2)
    have hlow_eq : ENNReal.ofReal (c_high ^ N * r k ^ (2 * N)) ^ (1 - q) *
        (volume : Measure (Fin m → ℝ)) (S k) = ENNReal.ofReal K_low * ENNReal.ofReal ρ ^ k := by
      rw [hvol_S k, ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hc_high N) (pow_pos (hr_pos k) _)),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        ← ENNReal.ofReal_pow hρ_pos.le k, ← ENNReal.ofReal_mul hK_low_pos.le]
      congr 1
      rw [Real.mul_rpow (pow_nonneg hc_high.le _) (pow_nonneg (hr_pos k).le _),
        show (c_high ^ N) ^ (1 - q) * (r k ^ (2 * N)) ^ (1 - q) *
            (C_vol * ((1 / 2 : ℝ) ^ m) ^ k) =
          (c_high ^ N) ^ (1 - q) * C_vol *
            ((r k ^ (2 * N)) ^ (1 - q) * ((1 / 2 : ℝ) ^ m) ^ k) by ring,
        hpow_r_eq ε hε0 k]
      dsimp [K_low]
      rw [Real.mul_rpow (pow_nonneg hc_high.le _) (pow_nonneg hε0.le _)]
      ring
    have hhigh_eq : ENNReal.ofReal (c_low ^ N * r (k + 1) ^ (2 * N)) ^ (1 - q) *
        (volume : Measure (Fin m → ℝ)) (S k) = ENNReal.ofReal K_high * ENNReal.ofReal ρ ^ k := by
      rw [hvol_S k,
        ENNReal.ofReal_rpow_of_pos (mul_pos (pow_pos hc_low N) (pow_pos (hr_pos (k + 1)) _)),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
        ← ENNReal.ofReal_pow hρ_pos.le k, ← ENNReal.ofReal_mul hK_high_pos.le]
      congr 1
      have hr_succ : r (k + 1) = (ε / 2) * (1 / 2 : ℝ) ^ k := by
        dsimp [r]; rw [pow_succ]; ring
      rw [hr_succ, Real.mul_rpow (pow_nonneg hc_low.le _) (pow_nonneg (by positivity) _),
        show (c_low ^ N) ^ (1 - q) * (((ε / 2) * (1 / 2 : ℝ) ^ k) ^ (2 * N)) ^ (1 - q) *
            (C_vol * ((1 / 2 : ℝ) ^ m) ^ k) =
          (c_low ^ N) ^ (1 - q) * C_vol *
            ((((ε / 2) * (1 / 2 : ℝ) ^ k) ^ (2 * N)) ^ (1 - q) * ((1 / 2 : ℝ) ^ m) ^ k) by ring,
        hpow_r_eq (ε / 2) (half_pos hε0) k]
      dsimp [K_high]
      rw [Real.mul_rpow (pow_nonneg hc_low.le _) (pow_nonneg (half_pos hε0).le _)]
      ring
    exact ⟨hlow_eq ▸ hlow_int, hhigh_int.trans_eq hhigh_eq⟩
  change (∫⁻ h in Metric.ball (0 : Fin m → ℝ) ε,
    ENNReal.ofReal (G h ^ N) ^ (1 - q) ∂(volume : Measure (Fin m → ℝ)) < ⊤) ↔ _
  rw [hI_eq]
  have hα_iff : 0 < α ↔ q < 1 + (m : ℝ) / (2 * (N : ℝ)) := by
    have h2N : (0 : ℝ) < 2 * (N : ℝ) := by positivity
    dsimp [α]
    constructor
    · intro hα
      have h1 : 2 * (N : ℝ) * (q - 1) < (m : ℝ) := by linarith
      have h2 : q - 1 < (m : ℝ) / (2 * (N : ℝ)) := (lt_div_iff₀' h2N).mpr h1
      linarith
    · intro hq_lt
      have h1 : q - 1 < (m : ℝ) / (2 * (N : ℝ)) := by linarith
      have h2 : 2 * (N : ℝ) * (q - 1) < (m : ℝ) := (lt_div_iff₀' h2N).mp h1
      linarith
  rw [← hα_iff]
  constructor
  · intro hlt_top
    by_contra hα_le
    push Not at hα_le
    have hρ_ge1 : 1 ≤ ρ := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hα_le
    have htsum_top : ∑' k : ℕ, ENNReal.ofReal ρ ^ k = ⊤ := by
      refine eq_top_iff.mpr ?_
      calc ⊤ = ∑' _k : ℕ, (1 : ℝ≥0∞) := (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
        _ ≤ ∑' k : ℕ, ENNReal.ofReal ρ ^ k := tsum_le_tsum fun k ↦
            one_le_pow₀ (by simpa using ENNReal.ofReal_le_ofReal hρ_ge1)
    have hge_top : ⊤ ≤ ∑' k : ℕ, ∫⁻ h in S k,
        ENNReal.ofReal (G h ^ N) ^ (1 - q) ∂(volume : Measure (Fin m → ℝ)) := by
      calc ⊤ = ENNReal.ofReal K_low * ⊤ :=
            (ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK_low_pos).ne').symm
        _ = ENNReal.ofReal K_low * ∑' k : ℕ, ENNReal.ofReal ρ ^ k := by rw [htsum_top]
        _ = ∑' k : ℕ, ENNReal.ofReal K_low * ENNReal.ofReal ρ ^ k := ENNReal.tsum_mul_left.symm
        _ ≤ ∑' k : ℕ, ∫⁻ h in S k,
              ENNReal.ofReal (G h ^ N) ^ (1 - q) ∂(volume : Measure (Fin m → ℝ)) :=
            tsum_le_tsum fun k ↦ (hterm_bounds k).1
    exact not_lt_of_ge hge_top hlt_top
  · intro hα_pos
    have hρ_lt1 : ρ < 1 := by
      simpa only [Real.rpow_zero] using Real.rpow_lt_rpow_of_exponent_gt
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hα_pos
    have htsum_lt : ∑' k : ℕ, ENNReal.ofReal ρ ^ k < ⊤ := by
      rw [ENNReal.tsum_geometric, ENNReal.inv_lt_top]
      exact tsub_pos_of_lt (by simpa using ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hρ_lt1)
    calc ∑' k : ℕ, ∫⁻ h in S k,
            ENNReal.ofReal (G h ^ N) ^ (1 - q) ∂(volume : Measure (Fin m → ℝ))
        ≤ ∑' k : ℕ, ENNReal.ofReal K_high * ENNReal.ofReal ρ ^ k :=
          tsum_le_tsum fun k ↦ (hterm_bounds k).2
      _ = ENNReal.ofReal K_high * ∑' k : ℕ, ENNReal.ofReal ρ ^ k := ENNReal.tsum_mul_left
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top htsum_lt

/-- Exact local $L^q$ derivative integrability threshold for `symRatInner m` at `(1, ..., 1)`:
for `m ≥ 1` and `q ≥ 1`, `IsLocalLpDerivAt (symRatInner m) (fun _ ↦ 1) q ↔ q < 1 + m / 2`. -/
theorem isLocalLpDerivAt_symRatInner_one_iff {m : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 1 ≤ q) :
    IsLocalLpDerivAt (symRatInner m) (fun _ : Fin (m + 1) ↦ (1 : ℂ)) q ↔
      q < 1 + (m : ℝ) / 2 := by
  have hsnoc1 : Fin.snoc (polydiscChar (0 : Fin m → AddCircle (1 : ℝ))) (1 : ℂ) =
      fun _ : Fin (m + 1) ↦ (1 : ℂ) := by
    ext i; cases i using Fin.lastCases <;> simp
  have hz1 : eval (Fin.snoc (polydiscChar (0 : Fin m → AddCircle (1 : ℝ))) (1 : ℂ)) (symDenom m) =
      0 := by
    rw [hsnoc1]; simp
  rw [symRatInner_def, ← hsnoc1, isLocalLpDerivAt_iff_eventually_lintegral_ball_sliceDet_lt_top
    (isFiniteSingularityPoly_symDenom hm) norm_one 0 norm_one hz1 hq]
  constructor
  · rintro ⟨ε₀, hε₀, hball⟩
    let ε : ℝ := min (ε₀ / 2) (1 / 8)
    have hε_pos : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
    have hε_lt₀ : ε < ε₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₀)
    have hε_14 : ε < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hlt := hball ε ⟨hε_pos, hε_lt₀⟩
    have hiff := lintegral_ball_norm_sliceDet_symDenom_pow_lt_top_iff hm le_rfl hq hε_pos hε_14
    simp only [pow_one, Nat.cast_one, mul_one] at hiff
    exact hiff.mp hlt
  · intro hq_lt
    refine ⟨1 / 4, by norm_num, fun ε ⟨hε0, hε⟩ ↦ ?_⟩
    have hiff := lintegral_ball_norm_sliceDet_symDenom_pow_lt_top_iff hm le_rfl hq hε0 hε
    simp only [pow_one, Nat.cast_one, mul_one] at hiff
    exact hiff.mpr hq_lt

/-- Exact local $z_d$-derivative integrability index of `symRatInner m` at `(1, ..., 1)`:
`localDerivIntegrabilityIndex (symRatInner m) (fun _ ↦ 1) = 1 + m / 2` (`\eqref{dNcutoffs}`,
`N = 1`). -/
theorem localDerivIntegrabilityIndex_symRatInner_one {m : ℕ} (hm : 1 ≤ m) :
    localDerivIntegrabilityIndex (symRatInner m) (fun _ : Fin (m + 1) ↦ (1 : ℂ)) =
      ((1 + (m : ℝ) / 2 : ℝ) : EReal) := by
  have h1 : IsLocalLpDerivAt (symRatInner m) (fun _ : Fin (m + 1) ↦ (1 : ℂ)) 1 := by
    rw [symRatInner_def]
    exact isLocalLpDerivAt_one_of_isFiniteSingularity (isFiniteSingularityPoly_symDenom hm)
      norm_one _
  rw [localDerivIntegrabilityIndex_eq_coe_iff h1]
  refine ⟨fun q hq1 hq_lt ↦ (isLocalLpDerivAt_symRatInner_one_iff hm hq1).mpr hq_lt,
    fun q hq_gt ↦ ?_⟩
  have hq1 : 1 ≤ q := by
    have hm0 : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
    linarith
  rw [isLocalLpDerivAt_symRatInner_one_iff hm hq1]
  linarith

/-- Exact global $z_d$-derivative integrability index of `symRatInner m`:
`globalDerivIntegrabilityIndex (symRatInner m) = 1 + m / 2`. -/
theorem globalDerivIntegrabilityIndex_symRatInner {m : ℕ} (hm : 1 ≤ m) :
    globalDerivIntegrabilityIndex (symRatInner m) = ((1 + (m : ℝ) / 2 : ℝ) : EReal) := by
  rw [symRatInner_def, globalDerivIntegrabilityIndex_eq_sInf (isFiniteSingularityPoly_symDenom hm)
    norm_one]
  have hsing : polydiscSingularitySet (ratInner (symDenom m) 1 0) =
      {(fun _ : Fin (m + 1) ↦ (1 : ℂ))} := by
    rw [← symRatInner_def]; exact polydiscSingularitySet_symRatInner hm
  rw [hsing, Set.image_singleton, sInf_singleton, ← symRatInner_def]
  exact localDerivIntegrabilityIndex_symRatInner_one hm

end QuadraticAsymptotics

/-! ### Iterated slice cutoffs `\eqref{dNcutoffs}` and specializations -/

section IteratedCutoffs

/-- `symIterDenom m N` coincides with `iteratedDenom (symDenom m) 1 N`. -/
theorem symIterDenom_eq_iteratedDenom (m N : ℕ) :
    symIterDenom m N = iteratedDenom (symDenom m) 1 N := by
  rw [symIterDenom_def, iteratedDenom_def]

/-- `symIterNum m N` coincides with `iteratedNum (symDenom m) 1 N`. -/
theorem symIterNum_eq_iteratedNum (m N : ℕ) :
    symIterNum m N = iteratedNum (symDenom m) 1 N := by
  rw [symIterNum_def, iteratedNum_def]

/-- For every `m ≥ 1` and `N ≥ 1`, `symDenom m` with `c = 1` has full polydegree
`(N, ..., N, 1)` under $N$-fold slice iteration. -/
theorem hasFullPolydegree_symDenom {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    HasFullPolydegree (symDenom m) 1 N := by
  rw [hasFullPolydegree_iff, ← symIterNum_eq_iteratedNum, ← symIterDenom_eq_iteratedDenom]
  refine ⟨isRelPrime_symIterNum_symIterDenom hm hN, fun i ↦ ?_, degreeOf_symIterDenom_last hN⟩
  rw [degreeOf_symIterDenom_castSucc hm N i, degreeOf_symDenom, mul_one]

private lemma sliceMatrix_symDenom_pow_ne_zero_at_sing {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    ∀ ζ ∈ polydiscSingularitySet (ratInner (symDenom m) 1 0),
      sliceMatrix (symDenom m) 1 (Fin.init ζ) ^ N ≠ 0 := by
  intro ζ hζ
  rw [← symRatInner_def, polydiscSingularitySet_symRatInner hm] at hζ
  rw [Set.mem_singleton_iff.mp hζ]
  have hinit : Fin.init (fun _ : Fin (m + 1) ↦ (1 : ℂ)) = fun _ : Fin m ↦ (1 : ℂ) := rfl
  rw [hinit]
  intro h0
  exact sliceMatrix_symDenom_one_pow_apply_ne_zero m hN 1 0
    (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 1 0) h0)

/-- For every `m ≥ 1` and `N ≥ 1`, the $N$-fold iterate of `symRatInner m` has boundary
singularity set `{(1, ..., 1)}`. -/
theorem polydiscSingularitySet_iteratedSliceFun_symRatInner {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N) :
    polydiscSingularitySet (iteratedSliceFun (symRatInner m) N) =
      {(fun _ : Fin (m + 1) ↦ (1 : ℂ))} := by
  rw [symRatInner_def, polydiscSingularitySet_iteratedSliceFun_eq
      (isFiniteSingularityPoly_symDenom hm) norm_one hN (hasFullPolydegree_symDenom hm hN)
      (sliceMatrix_symDenom_pow_ne_zero_at_sing hm hN),
    ← symRatInner_def, polydiscSingularitySet_symRatInner hm]

/-- **Exact local $L^q$ threshold for $N$-fold iterates of `symRatInner m`**: for `m ≥ 1`,
`N ≥ 1`, and `q ≥ 1`, `IsLocalLpDerivAt (iteratedSliceFun (symRatInner m) N) (fun _ ↦ 1) q`
holds if and only if `q < 1 + m / (2 * N)`. -/
theorem isLocalLpDerivAt_iteratedSliceFun_symRatInner_one_iff {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {q : ℝ} (hq : 1 ≤ q) :
    IsLocalLpDerivAt (iteratedSliceFun (symRatInner m) N) (fun _ : Fin (m + 1) ↦ (1 : ℂ)) q ↔
      q < 1 + (m : ℝ) / (2 * (N : ℝ)) := by
  have hsing1 : (fun _ : Fin (m + 1) ↦ (1 : ℂ)) ∈
      polydiscSingularitySet (ratInner (symDenom m) 1 0) := by
    rw [← symRatInner_def, polydiscSingularitySet_symRatInner hm]
    exact Set.mem_singleton _
  have hq_sc : 1 ≤ 1 + (N : ℝ) * (q - 1) := by
    have : (0 : ℝ) ≤ (N : ℝ) * (q - 1) := mul_nonneg (Nat.cast_nonneg N) (by linarith)
    linarith
  rw [symRatInner_def, isLocalLpDerivAt_iteratedSliceFun_iff (isFiniteSingularityPoly_symDenom hm)
      norm_one hN (hasFullPolydegree_symDenom hm hN)
      (sliceMatrix_symDenom_pow_ne_zero_at_sing hm hN) hsing1 hq,
    ← symRatInner_def, isLocalLpDerivAt_symRatInner_one_iff hm hq_sc]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  constructor
  · intro hlt
    have h1 : (N : ℝ) * (q - 1) < (m : ℝ) / 2 := by linarith
    have h2 : q - 1 < ((m : ℝ) / 2) / (N : ℝ) := (lt_div_iff₀' hNpos).mpr h1
    rw [div_div] at h2
    linarith
  · intro hlt
    have h1 : q - 1 < (m : ℝ) / (2 * (N : ℝ)) := by linarith
    rw [← div_div] at h1
    have h2 : (N : ℝ) * (q - 1) < (m : ℝ) / 2 := (lt_div_iff₀' hNpos).mp h1
    linarith

/-- **Exact dyadic-shell local integrability index `\eqref{dNcutoffs}`**: for `m ≥ 1` and
`N ≥ 1`, `localDerivIntegrabilityIndex (iteratedSliceFun (symRatInner m) N) (fun _ ↦ 1)`
equals `1 + m / (2 * N)`. -/
theorem localDerivIntegrabilityIndex_iteratedSliceFun_symRatInner {m N : ℕ} (hm : 1 ≤ m)
    (hN : 1 ≤ N) :
    localDerivIntegrabilityIndex (iteratedSliceFun (symRatInner m) N)
        (fun _ : Fin (m + 1) ↦ (1 : ℂ)) =
      ((1 + (m : ℝ) / (2 * (N : ℝ)) : ℝ) : EReal) := by
  have hm0 : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
  have hres := localDerivIntegrabilityIndex_iteratedSliceFun_one
    (isFiniteSingularityPoly_symDenom hm) norm_one hN (hasFullPolydegree_symDenom hm hN)
    (sliceMatrix_symDenom_pow_ne_zero_at_sing hm hN) (by simp) hm0
    (by simpa [symRatInner_def] using localDerivIntegrabilityIndex_symRatInner_one hm)
  rw [symRatInner_def, hres, EReal.coe_eq_coe_iff]
  congr 1; ring

/-- **Exact global $L^q$ threshold for $N$-fold iterates of `symRatInner m`**: for `m ≥ 1`,
`N ≥ 1`, and `q ≥ 1`, `IsGlobalLpDeriv (iteratedSliceFun (symRatInner m) N) q` holds if and
only if `q < 1 + m / (2 * N)`. -/
theorem isGlobalLpDeriv_iteratedSliceFun_symRatInner_iff {m N : ℕ} (hm : 1 ≤ m) (hN : 1 ≤ N)
    {q : ℝ} (hq : 1 ≤ q) :
    IsGlobalLpDeriv (iteratedSliceFun (symRatInner m) N) q ↔
      q < 1 + (m : ℝ) / (2 * (N : ℝ)) := by
  have hp := isFiniteSingularityPoly_symDenom hm
  have hfull := hasFullPolydegree_symDenom hm hN
  have hmat := sliceMatrix_symDenom_pow_ne_zero_at_sing hm hN
  rw [isGlobalLpDeriv_iff_forall_isLocalLpDerivAt]
  constructor
  · intro hglob
    exact (isLocalLpDerivAt_iteratedSliceFun_symRatInner_one_iff hm hN hq).mp
      (hglob (fun _ ↦ 1) (mem_polytorus_iff.mpr fun _ ↦ norm_one))
  · intro hlt ζ hζ
    by_cases hζ1 : ζ = fun _ : Fin (m + 1) ↦ (1 : ℂ)
    · subst hζ1
      exact (isLocalLpDerivAt_iteratedSliceFun_symRatInner_one_iff hm hN hq).mpr hlt
    · rw [symRatInner_def, isLocalLpDerivAt_iteratedSliceFun_iff_ratInner hp norm_one hfull]
      refine isLocalLpDerivAt_of_eval_ne_zero (1 ^ N) (fun h0 ↦ hζ1 ?_) q
      have hp0 : eval ζ (symDenom m) = 0 :=
        (eval_iteratedDenom_eq_zero_iff_eval_eq_zero_polytorus hp norm_one hN hfull hmat
          hζ).mp h0
      have hmem : ζ ∈ polydiscSingularitySet (symRatInner m) := by
        rw [symRatInner_def, hp.singularitySet_eq norm_one]; exact ⟨hζ, hp0⟩
      rw [polydiscSingularitySet_symRatInner hm] at hmem
      exact Set.mem_singleton_iff.mp hmem

/-- **Exact global integrability index `\eqref{dNcutoffs}`**: for `m ≥ 1` and `N ≥ 1`,
`globalDerivIntegrabilityIndex (iteratedSliceFun (symRatInner m) N)` equals
`1 + m / (2 * N)`. -/
theorem globalDerivIntegrabilityIndex_iteratedSliceFun_symRatInner {m N : ℕ} (hm : 1 ≤ m)
    (hN : 1 ≤ N) :
    globalDerivIntegrabilityIndex (iteratedSliceFun (symRatInner m) N) =
      ((1 + (m : ℝ) / (2 * (N : ℝ)) : ℝ) : EReal) := by
  let qStar : ℝ := 1 + (m : ℝ) / (2 * (N : ℝ))
  have hqStar1 : 1 ≤ qStar := by
    have : (0 : ℝ) ≤ (m : ℝ) / (2 * (N : ℝ)) := by positivity
    linarith
  have h1 : IsGlobalLpDeriv (iteratedSliceFun (symRatInner m) N) 1 :=
    (isGlobalLpDeriv_iteratedSliceFun_symRatInner_iff hm hN le_rfl).mpr (by
      have : (0 : ℝ) < (m : ℝ) / (2 * (N : ℝ)) :=
        div_pos (Nat.cast_pos.mpr hm) (by positivity)
      linarith)
  rw [globalDerivIntegrabilityIndex_def]
  refine le_antisymm (sSup_le ?_) (le_of_forall_lt fun a ha ↦ ?_)
  · rintro y ⟨q, ⟨hq1, hq_glob⟩, rfl⟩
    rw [EReal.coe_le_coe_iff]
    exact ((isGlobalLpDeriv_iteratedSliceFun_symRatInner_iff hm hN hq1).mp hq_glob).le
  · rcases lt_or_ge a (1 : EReal) with ha1 | ha1
    · exact lt_of_lt_of_le ha1 (le_sSup ⟨1, ⟨le_rfl, h1⟩, rfl⟩)
    · obtain ⟨x, rfl⟩ : ∃ x : ℝ, (x : EReal) = a :=
        ⟨a.toReal, EReal.coe_toReal (lt_of_lt_of_le ha le_top).ne
          (lt_of_lt_of_le (EReal.bot_lt_coe 1) ha1).ne'⟩
      have hx1 : 1 ≤ x := EReal.coe_le_coe_iff.mp ha1
      have hxq : x < qStar := EReal.coe_lt_coe_iff.mp ha
      let q_mid : ℝ := (x + qStar) / 2
      have hq_mid1 : 1 ≤ q_mid := by dsimp [q_mid]; linarith
      have hq_mid_lt : q_mid < qStar := by dsimp [q_mid]; linarith
      exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by dsimp [q_mid]; linarith))
        (le_sSup ⟨q_mid, ⟨hq_mid1,
          (isGlobalLpDeriv_iteratedSliceFun_symRatInner_iff hm hN hq_mid1).mpr hq_mid_lt⟩, rfl⟩)

/-- For $d = 2$ (`m = 1`) and `N ≥ 1`, the $N$-fold iterated denominator `symIterDenom 1 N` has
$z_2$-contact order `2 * N` at `(1, 1)` (`main.tex:288`). -/
theorem contactOrder_symIterDenom_one {N : ℕ} (hN : 1 ≤ N) :
    contactOrder (symIterDenom 1 N) (fun _ : Fin 2 ↦ (1 : ℂ)) = 2 * N := by
  have hp := isFiniteSingularityPoly_symDenom le_rfl
  have hfull := hasFullPolydegree_symDenom le_rfl hN
  have hmat := sliceMatrix_symDenom_pow_ne_zero_at_sing le_rfl hN
  have heq_den : symIterDenom 1 N = iteratedDenom (symDenom 1) 1 N :=
    symIterDenom_eq_iteratedDenom 1 N
  have hfin_iter : IsFiniteSingularityPoly (symIterDenom 1 N) := by
    refine isFiniteSingularityPoly_of_bidisc (irreducible_symIterDenom le_rfl hN)
      ?_ ?_ (degreeOf_symIterDenom_last hN) ⟨fun _ ↦ 1, ?_⟩
    · rw [heq_den]; exact isStableOnPolydisc_iteratedDenom hp norm_one N
    · rw [heq_den]; exact isAtoral_iteratedDenom norm_one hfull
    · rw [polydiscSingularitySet_ratInner_eq
        (by rw [heq_den]; exact isStableOnPolydisc_iteratedDenom hp norm_one N)
        (by rw [heq_den]; exact isAtoral_iteratedDenom norm_one hfull) norm_one 0
        (fun _ _ ↦ rfl)]
      refine ⟨mem_polytorus_iff.mpr fun _ ↦ norm_one, ?_⟩
      rw [heq_den, eval_iteratedDenom_eq_zero_iff_eval_eq_zero_polytorus hp norm_one hN hfull hmat
        (mem_polytorus_iff.mpr fun _ ↦ norm_one)]
      simp
  have hsing : (fun _ : Fin 2 ↦ (1 : ℂ)) ∈
      polydiscSingularitySet (ratInner (symIterDenom 1 N) 1 0) := by
    rw [hfin_iter.singularitySet_eq norm_one]
    refine ⟨mem_polytorus_iff.mpr fun _ ↦ norm_one, ?_⟩
    rw [heq_den, eval_iteratedDenom_eq_zero_iff_eval_eq_zero_polytorus hp norm_one hN hfull hmat
      (mem_polytorus_iff.mpr fun _ ↦ norm_one)]
    simp
  have hidx_contact := localDerivIntegrabilityIndex_eq_one_add_inv_contactOrder hfin_iter
    norm_one hsing
  have hidx_iter : localDerivIntegrabilityIndex (ratInner (symIterDenom 1 N) 1 0)
      (fun _ : Fin 2 ↦ (1 : ℂ)) = ((1 + (1 : ℝ) / (2 * (N : ℝ)) : ℝ) : EReal) := by
    have hcongr : localDerivIntegrabilityIndex (ratInner (symIterDenom 1 N) 1 0)
        (fun _ : Fin 2 ↦ (1 : ℂ)) =
        localDerivIntegrabilityIndex (iteratedSliceFun (symRatInner 1) N)
          (fun _ : Fin 2 ↦ (1 : ℂ)) := by
      rw [localDerivIntegrabilityIndex_def, localDerivIntegrabilityIndex_def]
      congr 1; ext y; simp only [Set.mem_image, mem_localDerivExponents_iff]
      refine exists_congr fun q ↦ and_congr_left fun _ ↦ and_congr_right fun _ ↦ ?_
      rw [symRatInner_def, isLocalLpDerivAt_iteratedSliceFun_iff_ratInner hp norm_one hfull,
        heq_den, one_pow]
    rw [hcongr, localDerivIntegrabilityIndex_iteratedSliceFun_symRatInner le_rfl hN, Nat.cast_one]
  rw [hidx_contact, EReal.coe_eq_coe_iff] at hidx_iter
  have hinv_eq : 1 / (contactOrder (symIterDenom 1 N) (fun _ : Fin 2 ↦ (1 : ℂ)) : ℝ) =
      1 / (2 * (N : ℝ)) := by linarith
  have hcast_eq : (contactOrder (symIterDenom 1 N) (fun _ : Fin 2 ↦ (1 : ℂ)) : ℝ) =
      ((2 * N : ℕ) : ℝ) := by
    have h1 := one_div_one_div (contactOrder (symIterDenom 1 N) (fun _ : Fin 2 ↦ (1 : ℂ)) : ℝ)
    have h2 := one_div_one_div (2 * (N : ℝ))
    rw [← h1, hinv_eq, h2, Nat.cast_mul, Nat.cast_ofNat]
  exact Nat.cast_injective hcast_eq

/-- Specialization $d = 3$ (`m = 2`), $N = 2$ (`main.tex:290-292`): the $2$-fold iterate of
`symRatInner 2` has local $z_3$-derivative integrability index `3 / 2` at `(1, 1, 1)`. -/
theorem localDerivIntegrabilityIndex_iteratedSliceFun_symRatInner_three_two :
    localDerivIntegrabilityIndex (iteratedSliceFun (symRatInner 2) 2)
        (fun _ : Fin 3 ↦ (1 : ℂ)) = ((3 / 2 : ℝ) : EReal) := by
  rw [localDerivIntegrabilityIndex_iteratedSliceFun_symRatInner (by decide) (by decide)]
  norm_num

/-- Specialization $d = 3$ (`m = 2`), $N = 2$ (`main.tex:291`): explicit denominator polynomial
`iteratedDenom (symDenom 2) 1 2` matching $p_{3,2}$. -/
theorem iteratedDenom_symDenom_three_two_eq :
    iteratedDenom (symDenom 2) 1 2 =
      C 9 - C 6 * X 0 - C 6 * X 1 - C 3 * X 2 + X 0 ^ 2 + X 1 ^ 2 +
        C 3 * X 0 * X 1 + C 2 * X 0 * X 2 + C 2 * X 1 * X 2 - C 3 * X 0 * X 1 * X 2 := by
  rw [← symIterDenom_eq_iteratedDenom, symIterDenom_def]
  exact symIterDenom_three_two_eq

/-- Specialization `m = 1`: exact global $z_1$-derivative integrability index `3 / 2` for the
canonical bidisc example `ratInner bidiscExampleDenom 1 0`. -/
theorem globalDerivIntegrabilityIndex_bidiscExample :
    globalDerivIntegrabilityIndex (ratInner bidiscExampleDenom 1 0) = ((3 / 2 : ℝ) : EReal) := by
  rw [← symRatInner_one_eq_bidiscExample, globalDerivIntegrabilityIndex_symRatInner le_rfl]
  norm_num

end IteratedCutoffs

end Papers.arxiv_2207_08961
