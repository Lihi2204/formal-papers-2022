module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Richard V Craster, Bryn Davies, "Asymptotic
   characterisation of localised defect modes: Su-Schrieffer-Heeger and related models",
   arXiv:2202.07324v2, https://arxiv.org/abs/2202.07324. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07324.FloquetBloch

import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo

/-!
# Floquet–Bloch Quasiperiodic Modes, Unimodular Non-Decay, and Mesh-to-Continuum Decay

Shared analytic and spectral-matrix infrastructure for `arXiv:2202.07324v2` Sections 2–3:

1. Exact equivalence between the Bloch dispersion relation `ω ∈ blochSpectrum c₀ h` and
   quasiperiodic Helmholtz solutions on the elementary cell `[0, h]`, together with globally bounded
   Bloch states on `ℝ`.
2. Non-decay of powers `(M ^ n) *ᵥ w` (`w ≠ 0`) for unimodular `2 × 2` real matrices `M` with
   `det M = 1` and `|trace M| ≤ 2`.
3. Quantitative Carathéodory $L^1$-Grönwall estimates propagating mesh-point decay
   `(u(x_n), v(x_n)) → 0` to continuum decay `(u(x), v(x)) → 0` as `x → ±∞`.

## Main declarations

* `Papers.arxiv_2202_07324.helmholtzSymmetryMat_mulVec`,
  `Papers.arxiv_2202_07324.helmholtzSymmetryMat_map_ofReal_mulVec`,
  `Papers.arxiv_2202_07324.helmholtzSymmetryMat_map_ofReal_sq`: action of `S = diag(1, -1)`.
* `Papers.arxiv_2202_07324.mem_blochSpectrum_iff_exists_quasiperiodic_sol`,
  `Papers.arxiv_2202_07324.exists_bounded_isHelmholtzSol_of_mem_blochSpectrum`: quasiperiodic and
  global bounded Floquet–Bloch solutions on `blochSpectrum c₀ h`.
* `Papers.arxiv_2202_07324.not_tendsto_zero_pow_mulVec_of_abs_trace_le_two`,
  `Papers.arxiv_2202_07324.two_lt_abs_trace_of_pow_mulVec_tendsto_zero`: unimodular `2 × 2` matrix
  non-decay criterion.
* `Papers.arxiv_2202_07324.norm_helmholtzSol_le_on_Icc`,
  `Papers.arxiv_2202_07324.norm_helmholtzSol_le_on_Icc_right`,
  `Papers.arxiv_2202_07324.tendsto_helmholtzSol_zero_atTop_of_mesh`,
  `Papers.arxiv_2202_07324.tendsto_helmholtzSol_zero_atBot_of_mesh`: uniform cellwise Carathéodory
  Grönwall bounds and mesh-to-continuum decay propagation.

## Source correspondence

Formalizes the Floquet–Bloch quasiperiodic formulation in
`SSH_HFH-arXiv.tex` (`arXiv:2202.07324v2`), Section 2.2
(lines 158–169), and supplies the discrete-to-continuum decay and unimodular non-decay bridges
used in Sections 2.3 and 3.2.

## Formalization notes

None (uses the Brillouin zone `[0, 2π / h)` from `FloquetBloch`).
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2202_07324

/-! ### 1. Symmetry Matrix Action and `2 × 2` Linear Helpers -/

section MatrixHelpers

/-- Explicit real vector action of `S = diag(1, -1)`. -/
@[simp]
theorem helmholtzSymmetryMat_mulVec (v : Fin 2 → ℝ) :
    helmholtzSymmetryMat *ᵥ v = fun i : Fin 2 ↦ if i = 0 then v 0 else -v 1 := by
  ext i
  rw [helmholtzSymmetryMat_def]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Explicit complex vector action of `S = diag(1, -1)`. -/
@[simp]
theorem helmholtzSymmetryMat_map_ofReal_mulVec (v : Fin 2 → ℂ) :
    (helmholtzSymmetryMat.map Complex.ofReal) *ᵥ v =
      fun i : Fin 2 ↦ if i = 0 then v 0 else -v 1 := by
  ext i
  rw [helmholtzSymmetryMat_def]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Involution identity `S * S = 1` over `ℂ`. -/
@[simp]
theorem helmholtzSymmetryMat_map_ofReal_sq :
    (helmholtzSymmetryMat.map Complex.ofReal) * (helmholtzSymmetryMat.map Complex.ofReal) = 1 := by
  ext i j
  rw [helmholtzSymmetryMat_def]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

private lemma exists_nonzero_ker_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ} (hdet : A.det = 0) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ A *ᵥ v = 0 := by
  have hmul : A * A.adjugate = 0 := by rw [Matrix.mul_adjugate, hdet, zero_smul]
  have hcol : ∀ j : Fin 2, A *ᵥ (fun i ↦ A.adjugate i j) = 0 := fun j ↦ by
    ext i
    simpa [Matrix.mulVec, Matrix.mul_apply, dotProduct] using congrFun (congrFun hmul i) j
  by_cases h0 : (fun i : Fin 2 ↦ A.adjugate i 0) ≠ 0
  · exact ⟨_, h0, hcol 0⟩
  · by_cases h1 : (fun i : Fin 2 ↦ A.adjugate i 1) ≠ 0
    · exact ⟨_, h1, hcol 1⟩
    · push Not at h0 h1
      have hA : A = 0 := by
        have h00 : A 0 0 = 0 := by simpa [Matrix.adjugate_fin_two] using congrFun h1 1
        have h01 : A 0 1 = 0 := by simpa [Matrix.adjugate_fin_two] using congrFun h1 0
        have h10 : A 1 0 = 0 := by simpa [Matrix.adjugate_fin_two] using congrFun h0 1
        have h11 : A 1 1 = 0 := by simpa [Matrix.adjugate_fin_two] using congrFun h0 0
        ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11]
      refine ⟨fun i ↦ if i = 0 then 1 else 0, ?_, by simp [hA]⟩
      intro hc
      have := congrFun hc 0
      simp at this

private lemma det_eq_zero_of_mulVec_eq_zero_fin_two {A : Matrix (Fin 2) (Fin 2) ℂ}
    {v : Fin 2 → ℂ} (hv : v ≠ 0) (hAv : A *ᵥ v = 0) : A.det = 0 := by
  by_contra hdet
  have h0 : A⁻¹ *ᵥ (A *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec]
  rw [hAv, Matrix.mulVec_zero] at h0
  exact hv h0.symm

end MatrixHelpers

/-! ### 2. Cellwise Carathéodory Grönwall Bounds and Mesh-to-Continuum Decay -/

section GronwallDecay

private noncomputable def helmholtzPairLin (q : ℂ) : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) where
  toFun p := (p.2, q * p.1)
  map_add' _ _ := by simp [mul_add]
  map_smul' r p := by ext <;> simp [Algebra.smul_def, mul_left_comm]
  cont := continuous_snd.prodMk (continuous_const.mul continuous_fst)

private lemma lipschitzWith_helmholtzPairLin : LipschitzWith 1 helmholtzPairLin := by
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  rw [dist_eq_norm, NNReal.coe_one, one_mul, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun p ↦ ?_
  change ‖(p.2 - p.2, q₁ * p.1 - q₂ * p.1)‖ ≤ ‖q₁ - q₂‖ * ‖p‖
  rw [sub_self, ← sub_mul, Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_mul]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)

private lemma norm_helmholtzPairLin_le (q : ℂ) : ‖helmholtzPairLin q‖ ≤ 1 + ‖q‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ max_le
    ((le_max_right _ _).trans (le_mul_of_one_le_left (norm_nonneg p)
      (by linarith [norm_nonneg q])))
    (calc ‖q * p.1‖ = ‖q‖ * ‖p.1‖ := norm_mul _ _
      _ ≤ (1 + ‖q‖) * ‖p.1‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ (1 + ‖q‖) * ‖p‖ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))

private lemma isCaratheodoryLipschitzOn_helmholtzPair {c : ℝ → ℝ} (ω : ℂ) {a b : ℝ}
    (hab : a ≤ b) (hc : IsInvSqLocIntegrable c) :
    let A : ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
      fun s ↦ helmholtzPairLin (-(ω ^ 2) * (((c s)⁻¹ ^ 2 : ℝ) : ℂ))
    ODE.IsCaratheodoryLipschitzOn (fun s p ↦ A s p + 0) a b (fun s ↦ ‖A s‖) := by
  intro A
  have hA : AEStronglyMeasurable A (volume.restrict (Icc a b)) :=
    lipschitzWith_helmholtzPairLin.continuous.comp_aestronglyMeasurable
      ((continuous_const.mul Complex.continuous_ofReal).comp_aestronglyMeasurable
        (hc.aestronglyMeasurable a b))
  have hnorm : IntegrableOn (fun s ↦ ‖A s‖) (Icc a b) := by
    refine (((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc).add
      ((hc.integrableOn a b).norm.const_mul ‖ω ^ 2‖)).mono' hA.norm
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (norm_helmholtzPairLin_le _).trans ?_
    simp only [Pi.add_apply, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), le_rfl]
  exact ODE.isCaratheodoryLipschitzOn_linear hab hA hnorm integrableOn_zero

private lemma intervalIntegrable_invSq_of_le {c : ℝ → ℝ} (hc : IsInvSqLocIntegrable c)
    {a b x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    IntervalIntegrable (fun s ↦ (c s)⁻¹ ^ 2) volume x y :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
    ((hc.integrableOn a b).mono_set (Icc_subset_Icc hx.1 hy.2))

private lemma intervalIntegrable_helmholtzPair_rhs {c : ℝ → ℝ} {ω : ℂ} {a b : ℝ} {u v : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (hsol : IsHelmholtzSolOn c ω a b u v)
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
    IntervalIntegrable (fun s ↦ helmholtzPairLin (-(ω ^ 2) * (((c s)⁻¹ ^ 2 : ℝ) : ℂ)) (u s, v s))
      volume x y := by
  have hv_int : IntervalIntegrable v volume x y :=
    (hsol.2.1.mono (Icc_subset_Icc hx.1 hy.2)).intervalIntegrable_of_Icc hxy
  have hg : IntegrableOn (fun s ↦ ((c s)⁻¹ ^ 2 : ℝ) * ‖u s‖) (Icc a b) volume := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hsol.1
    refine ((hc.integrableOn a b).mul_const (max M 0)).mono'
      ((hc.aestronglyMeasurable a b).mul (hsol.1.norm.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((hM s hs).trans (le_max_left _ _)) (sq_nonneg _)
  have hu_int : IntervalIntegrable (fun s ↦ -(ω ^ 2) * (((c s)⁻¹ ^ 2 : ℝ) : ℂ) * u s)
      volume x y := by
    have hgC : IntegrableOn (fun s ↦ -(ω ^ 2) * (((c s)⁻¹ ^ 2 : ℝ) : ℂ) * u s)
        (Icc a b) volume := by
      refine (hg.const_mul ‖ω ^ 2‖).mono'
        (((continuous_const.mul Complex.continuous_ofReal).comp_aestronglyMeasurable
          (hc.aestronglyMeasurable a b)).mul (hsol.1.aestronglyMeasurable measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        mul_assoc]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
      (hgC.mono_set (Icc_subset_Icc hx.1 hy.2))
  exact ⟨hv_int.1.prodMk hu_int.1, hv_int.2.prodMk hu_int.2⟩

private lemma helmholtz_pair_eq_add_intervalIntegral {c : ℝ → ℝ} {ω : ℂ} {a b : ℝ} {u v : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (hab : a ≤ b) (hsol : IsHelmholtzSolOn c ω a b u v) :
    ∀ t ∈ Icc a b, (u t, v t) = (u a, v a) +
      ∫ s in a..t, (helmholtzPairLin (-(ω ^ 2) * (((c s)⁻¹ ^ 2 : ℝ) : ℂ)) (u s, v s) + 0) := by
  intro t ht
  have hint := intervalIntegrable_helmholtzPair_rhs hc hsol (left_mem_Icc.mpr hab) ht ht.1
  have hf := (ContinuousLinearMap.fst ℝ ℂ ℂ).intervalIntegral_comp_comm hint
  have hs := (ContinuousLinearMap.snd ℝ ℂ ℂ).intervalIntegral_comp_comm hint
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', add_zero] at hf hs ⊢
  apply Prod.ext
  · rw [Prod.fst_add, ← hf]
    exact (hsol.2.2 t ht).1
  · rw [Prod.snd_add, ← hs]
    have heq : (fun s ↦ -(ω ^ 2) * (((c s)⁻¹ ^ 2 : ℝ) : ℂ) * u s) =
        fun s ↦ -(ω ^ 2) * (((c s : ℂ)⁻¹ ^ 2) * u s) := by
      ext s; push_cast; ring
    change v t = v a + ∫ s in a..t, -(ω ^ 2) * (((c s)⁻¹ ^ 2 : ℝ) : ℂ) * u s
    rw [heq, intervalIntegral.integral_const_mul, neg_mul, ← sub_eq_add_neg]
    exact (hsol.2.2 t ht).2

private lemma helmholtz_pair_eq_sub_intervalIntegral {c : ℝ → ℝ} {ω : ℂ} {a b : ℝ} {u v : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (hab : a ≤ b) (hsol : IsHelmholtzSolOn c ω a b u v) :
    ∀ t ∈ Icc a b, (u t, v t) = (u b, v b) -
      ∫ s in t..b, (helmholtzPairLin (-(ω ^ 2) * (((c s)⁻¹ ^ 2 : ℝ) : ℂ)) (u s, v s) + 0) := by
  intro t ht
  have heq_a := helmholtz_pair_eq_add_intervalIntegral hc hab hsol t ht
  have heq_b := helmholtz_pair_eq_add_intervalIntegral hc hab hsol b (right_mem_Icc.mpr hab)
  have h1 := intervalIntegrable_helmholtzPair_rhs hc hsol (left_mem_Icc.mpr hab) ht ht.1
  have h2 := intervalIntegrable_helmholtzPair_rhs hc hsol ht (right_mem_Icc.mpr hab) ht.2
  have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
  simp only [add_zero] at heq_a heq_b ⊢
  rw [← hadd] at heq_b
  rw [heq_a, heq_b]
  abel

/-- Quantitative forward Carathéodory $L^1$-Grönwall bound on `[a, b]` for complex Helmholtz
solutions. -/
theorem norm_helmholtzSol_le_on_Icc {c : ℝ → ℝ} {ω : ℂ} {a b : ℝ} {u v : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (hab : a ≤ b) (hsol : IsHelmholtzSolOn c ω a b u v) :
    ∀ t ∈ Icc a b, max ‖u t‖ ‖v t‖ ≤
      max ‖u a‖ ‖v a‖ * Real.exp ((b - a) + ‖ω ^ 2‖ * ∫ s in a..b, (c s)⁻¹ ^ 2) := by
  let A : ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
    fun s ↦ helmholtzPairLin (-(ω ^ 2) * (((c s)⁻¹ ^ 2 : ℝ) : ℂ))
  have hf := isCaratheodoryLipschitzOn_helmholtzPair ω hab hc
  have hbd := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₂ := fun _ _ ↦ (0 : ℂ × ℂ))
    (x₂ := fun _ ↦ (0 : ℂ × ℂ)) hf (hsol.1.prodMk hsol.2.1) continuousOn_const integrableOn_zero
    (helmholtz_pair_eq_add_intervalIntegral hc hab hsol) (fun _ _ ↦ by simp)
  intro t ht
  have h0 := hbd t ht
  simp only [sub_zero, map_zero, norm_zero, intervalIntegral.integral_zero, add_zero] at h0
  have hI_le : (∫ s in a..t, ‖A s‖) ≤ (b - a) + ‖ω ^ 2‖ * ∫ s in a..b, (c s)⁻¹ ^ 2 := by
    have hpt : ∀ s ∈ Icc a t, ‖A s‖ ≤ 1 + ‖ω ^ 2‖ * (c s)⁻¹ ^ 2 := fun s _ ↦ by
      refine (norm_helmholtzPairLin_le _).trans_eq ?_
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hiA := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hf.integrableOn_bound.mono_set (Icc_subset_Icc_right ht.2))
    have hiR := (intervalIntegrable_const (c := (1 : ℝ))).add
      ((intervalIntegrable_invSq_of_le hc (left_mem_Icc.mpr hab) ht ht.1).const_mul ‖ω ^ 2‖)
    have hi1 : (∫ s in a..t, ‖A s‖) ≤ ∫ s in a..t, (1 + ‖ω ^ 2‖ * (c s)⁻¹ ^ 2) :=
      intervalIntegral.integral_mono_ae_restrict ht.1 hiA hiR
        (ae_restrict_of_forall_mem measurableSet_Icc hpt)
    have hi2 : (∫ s in a..t, (1 + ‖ω ^ 2‖ * (c s)⁻¹ ^ 2)) ≤
        ∫ s in a..b, (1 + ‖ω ^ 2‖ * (c s)⁻¹ ^ 2) :=
      intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
        (Eventually.of_forall fun _ ↦ by positivity)
        ((intervalIntegrable_const (c := (1 : ℝ))).add
          ((intervalIntegrable_invSq_of_le hc (left_mem_Icc.mpr hab)
            (right_mem_Icc.mpr hab) hab).const_mul ‖ω ^ 2‖))
    have hi3 : (∫ s in a..b, (1 + ‖ω ^ 2‖ * (c s)⁻¹ ^ 2)) =
        (b - a) + ‖ω ^ 2‖ * ∫ s in a..b, (c s)⁻¹ ^ 2 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((intervalIntegrable_invSq_of_le hc (left_mem_Icc.mpr hab)
          (right_mem_Icc.mpr hab) hab).const_mul ‖ω ^ 2‖),
        intervalIntegral.integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const_mul]
    exact hi1.trans (hi2.trans_eq hi3)
  calc max ‖u t‖ ‖v t‖ = ‖(u t, v t)‖ := (Prod.norm_def (u t, v t)).symm
    _ ≤ ‖(u a, v a)‖ * Real.exp (∫ s in a..t, ‖A s‖) := h0
    _ ≤ max ‖u a‖ ‖v a‖ * Real.exp ((b - a) + ‖ω ^ 2‖ * ∫ s in a..b, (c s)⁻¹ ^ 2) := by
        rw [Prod.norm_def (u a, v a)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hI_le) (by positivity)

/-- Quantitative backward Carathéodory $L^1$-Grönwall bound on `[a, b]` for complex Helmholtz
solutions. -/
theorem norm_helmholtzSol_le_on_Icc_right {c : ℝ → ℝ} {ω : ℂ} {a b : ℝ} {u v : ℝ → ℂ}
    (hc : IsInvSqLocIntegrable c) (hab : a ≤ b) (hsol : IsHelmholtzSolOn c ω a b u v) :
    ∀ t ∈ Icc a b, max ‖u t‖ ‖v t‖ ≤
      max ‖u b‖ ‖v b‖ * Real.exp ((b - a) + ‖ω ^ 2‖ * ∫ s in a..b, (c s)⁻¹ ^ 2) := by
  let A : ℝ → (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) :=
    fun s ↦ helmholtzPairLin (-(ω ^ 2) * (((c s)⁻¹ ^ 2 : ℝ) : ℂ))
  have hf := isCaratheodoryLipschitzOn_helmholtzPair ω hab hc
  have hbd := ODE.norm_sub_le_of_eq_sub_intervalIntegral (f₂ := fun _ _ ↦ (0 : ℂ × ℂ))
    (p₂ := fun _ ↦ (0 : ℂ × ℂ)) hf (hsol.1.prodMk hsol.2.1) continuousOn_const integrableOn_zero
    (helmholtz_pair_eq_sub_intervalIntegral hc hab hsol) (fun _ _ ↦ by simp)
  intro t ht
  have h0 := hbd t ht
  simp only [sub_zero, map_zero, norm_zero, intervalIntegral.integral_zero, add_zero] at h0
  have hI_le : (∫ s in t..b, ‖A s‖) ≤ (b - a) + ‖ω ^ 2‖ * ∫ s in a..b, (c s)⁻¹ ^ 2 := by
    have hpt : ∀ s ∈ Icc t b, ‖A s‖ ≤ 1 + ‖ω ^ 2‖ * (c s)⁻¹ ^ 2 := fun s _ ↦ by
      refine (norm_helmholtzPairLin_le _).trans_eq ?_
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hiA := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (hf.integrableOn_bound.mono_set (Icc_subset_Icc_left ht.1))
    have hiR := (intervalIntegrable_const (c := (1 : ℝ))).add
      ((intervalIntegrable_invSq_of_le hc ht (right_mem_Icc.mpr hab) ht.2).const_mul ‖ω ^ 2‖)
    have hi1 : (∫ s in t..b, ‖A s‖) ≤ ∫ s in t..b, (1 + ‖ω ^ 2‖ * (c s)⁻¹ ^ 2) :=
      intervalIntegral.integral_mono_ae_restrict ht.2 hiA hiR
        (ae_restrict_of_forall_mem measurableSet_Icc hpt)
    have hi2 : (∫ s in t..b, (1 + ‖ω ^ 2‖ * (c s)⁻¹ ^ 2)) ≤
        ∫ s in a..b, (1 + ‖ω ^ 2‖ * (c s)⁻¹ ^ 2) :=
      intervalIntegral.integral_mono_interval ht.1 ht.2 le_rfl
        (Eventually.of_forall fun _ ↦ by positivity)
        ((intervalIntegrable_const (c := (1 : ℝ))).add
          ((intervalIntegrable_invSq_of_le hc (left_mem_Icc.mpr hab)
            (right_mem_Icc.mpr hab) hab).const_mul ‖ω ^ 2‖))
    have hi3 : (∫ s in a..b, (1 + ‖ω ^ 2‖ * (c s)⁻¹ ^ 2)) =
        (b - a) + ‖ω ^ 2‖ * ∫ s in a..b, (c s)⁻¹ ^ 2 := by
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((intervalIntegrable_invSq_of_le hc (left_mem_Icc.mpr hab)
          (right_mem_Icc.mpr hab) hab).const_mul ‖ω ^ 2‖),
        intervalIntegral.integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const_mul]
    exact hi1.trans (hi2.trans_eq hi3)
  calc max ‖u t‖ ‖v t‖ = ‖(u t, v t)‖ := (Prod.norm_def (u t, v t)).symm
    _ ≤ ‖(u b, v b)‖ * Real.exp (∫ s in t..b, ‖A s‖) := h0
    _ ≤ max ‖u b‖ ‖v b‖ * Real.exp ((b - a) + ‖ω ^ 2‖ * ∫ s in a..b, (c s)⁻¹ ^ 2) := by
        rw [Prod.norm_def (u b, v b)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hI_le) (by positivity)

/-- Mesh-to-continuum decay at `+∞`: if `(u(x_n), v(x_n)) → 0` along a monotone mesh with
uniformly bounded cell length and inverse-square $L^1$ norm, then `u(x), v(x) → 0` as `x → +∞`. -/
theorem tendsto_helmholtzSol_zero_atTop_of_mesh {c : ℝ → ℝ} {ω : ℂ} {u v : ℝ → ℂ}
    {x : ℕ → ℝ} {H K : ℝ} (hc : IsInvSqLocIntegrable c) (hsol : IsHelmholtzSol c ω u v)
    (hx_mono : ∀ n, x n ≤ x (n + 1)) (hx_top : Tendsto x atTop atTop)
    (hx_step : ∀ n, x (n + 1) - x n ≤ H) (hc_bd : ∀ n, ∫ s in x n..x (n + 1), (c s)⁻¹ ^ 2 ≤ K)
    (hu : Tendsto (fun n ↦ u (x n)) atTop (𝓝 0))
    (hv : Tendsto (fun n ↦ v (x n)) atTop (𝓝 0)) :
    Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) := by
  let C : ℝ := Real.exp (H + ‖ω ^ 2‖ * K)
  have hC : 0 < C := Real.exp_pos _
  have hcell : ∀ n : ℕ, ∀ t ∈ Icc (x n) (x (n + 1)),
      max ‖u t‖ ‖v t‖ ≤ max ‖u (x n)‖ ‖v (x n)‖ * C :=
    fun n t ht ↦ (norm_helmholtzSol_le_on_Icc hc (hx_mono n) (hsol (x n) (x (n + 1))
      (hx_mono n)) t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add
        (hx_step n) (mul_le_mul_of_nonneg_left (hc_bd n) (norm_nonneg _)))) (by positivity))
  have hmax_lim : Tendsto (fun n ↦ max ‖u (x n)‖ ‖v (x n)‖ * C) atTop (𝓝 0) := by
    simpa only [norm_zero, max_self, zero_mul] using ((hu.norm.max hv.norm).mul_const C)
  have hbound : Tendsto (fun t ↦ max ‖u t‖ ‖v t‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hmax_lim) ε hε
    refine ⟨x N, fun t ht ↦ ?_⟩
    have hgt : ∃ m ≥ N, t < x (m + 1) := by
      obtain ⟨m, hm⟩ := (hx_top.eventually_gt_atTop t).exists_forall_of_atTop
      exact ⟨max m N, le_max_right _ _, hm (max m N + 1) (by omega)⟩
    obtain ⟨m, hmN, hm_gt⟩ := hgt
    have hm_le : ∀ m ≥ N, t < x (m + 1) → ∃ k, N ≤ k ∧ x k ≤ t ∧ t ≤ x (k + 1) := by
      intro m
      induction m with
      | zero =>
        intro hmN0 hm_gt0
        have hN0 : N = 0 := by omega
        subst hN0
        exact ⟨0, le_rfl, ht, hm_gt0.le⟩
      | succ m ih =>
        intro hmN' hm_gt'
        by_cases hmN_lt : m < N
        · have hEq : m + 1 = N := by omega
          exact ⟨N, le_rfl, ht, by rw [hEq] at hm_gt'; exact hm_gt'.le⟩
        · by_cases htm : x (m + 1) ≤ t
          · exact ⟨m + 1, hmN', htm, hm_gt'.le⟩
          · exact ih (by omega) (not_le.mp htm)
    obtain ⟨k, hkN, hkx, hxk⟩ := hm_le m hmN hm_gt
    have hk_bd := hcell k t ⟨hkx, hxk⟩
    have hN_k := hN k hkN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN_k ⊢
    exact hk_bd.trans_lt hN_k
  exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ le_max_left _ _) hbound),
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ le_max_right _ _) hbound)⟩

/-- Mesh-to-continuum decay at `-∞`: if `(u(x_n), v(x_n)) → 0` along an antitone mesh with
uniformly bounded cell length and inverse-square $L^1$ norm, then `u(x), v(x) → 0` as `x → -∞`. -/
theorem tendsto_helmholtzSol_zero_atBot_of_mesh {c : ℝ → ℝ} {ω : ℂ} {u v : ℝ → ℂ}
    {x : ℕ → ℝ} {H K : ℝ} (hc : IsInvSqLocIntegrable c) (hsol : IsHelmholtzSol c ω u v)
    (hx_anti : ∀ n, x (n + 1) ≤ x n) (hx_bot : Tendsto x atTop atBot)
    (hx_step : ∀ n, x n - x (n + 1) ≤ H) (hc_bd : ∀ n, ∫ s in x (n + 1)..x n, (c s)⁻¹ ^ 2 ≤ K)
    (hu : Tendsto (fun n ↦ u (x n)) atTop (𝓝 0))
    (hv : Tendsto (fun n ↦ v (x n)) atTop (𝓝 0)) :
    Tendsto u atBot (𝓝 0) ∧ Tendsto v atBot (𝓝 0) := by
  let C : ℝ := Real.exp (H + ‖ω ^ 2‖ * K)
  have hC : 0 < C := Real.exp_pos _
  have hcell : ∀ n : ℕ, ∀ t ∈ Icc (x (n + 1)) (x n),
      max ‖u t‖ ‖v t‖ ≤ max ‖u (x n)‖ ‖v (x n)‖ * C :=
    fun n t ht ↦ (norm_helmholtzSol_le_on_Icc_right hc (hx_anti n) (hsol (x (n + 1)) (x n)
      (hx_anti n)) t ht).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add
        (hx_step n) (mul_le_mul_of_nonneg_left (hc_bd n) (norm_nonneg _)))) (by positivity))
  have hmax_lim : Tendsto (fun n ↦ max ‖u (x n)‖ ‖v (x n)‖ * C) atTop (𝓝 0) := by
    simpa only [norm_zero, max_self, zero_mul] using ((hu.norm.max hv.norm).mul_const C)
  have hbound : Tendsto (fun t ↦ max ‖u t‖ ‖v t‖) atBot (𝓝 0) := by
    rw [(Filter.atBot_basis (α := ℝ)).tendsto_iff Metric.nhds_basis_ball]
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hmax_lim) ε hε
    refine ⟨x N, trivial, fun t (ht : t ≤ x N) ↦ ?_⟩
    have hlt : ∃ m ≥ N, x (m + 1) < t := by
      obtain ⟨m, hm⟩ := (hx_bot.eventually (eventually_lt_atBot t)).exists_forall_of_atTop
      exact ⟨max m N, le_max_right _ _, hm (max m N + 1) (by omega)⟩
    obtain ⟨m, hmN, hm_lt⟩ := hlt
    have hm_le : ∀ m ≥ N, x (m + 1) < t → ∃ k, N ≤ k ∧ x (k + 1) ≤ t ∧ t ≤ x k := by
      intro m
      induction m with
      | zero =>
        intro hmN0 hm_lt0
        have hN0 : N = 0 := by omega
        subst hN0
        exact ⟨0, le_rfl, hm_lt0.le, ht⟩
      | succ m ih =>
        intro hmN' hm_lt'
        by_cases hmN_lt : m < N
        · have hEq : m + 1 = N := by omega
          exact ⟨N, le_rfl, by rw [hEq] at hm_lt'; exact hm_lt'.le, ht⟩
        · by_cases htm : t ≤ x (m + 1)
          · exact ⟨m + 1, hmN', hm_lt'.le, htm⟩
          · exact ih (by omega) (not_le.mp htm)
    obtain ⟨k, hkN, hkx, hxk⟩ := hm_le m hmN hm_lt
    have hk_bd := hcell k t ⟨hkx, hxk⟩
    have hN_k := hN k hkN
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN_k
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    exact hk_bd.trans_lt hN_k
  exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ le_max_left _ _) hbound),
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ le_max_right _ _) hbound)⟩

end GronwallDecay

/-! ### 3. Quasiperiodic Bloch Equivalence and Global Bounded Bloch Modes -/

section FloquetBlochEquiv

/-- Exact equivalence between `ω ∈ blochSpectrum c₀ h` and existence of a nontrivial
quasiperiodic Carathéodory Helmholtz solution on `[0, h]` with boundary condition
`u(0) = exp(i h α) u(h)`, `u'(0) = exp(i h α) u'(h)` for `α ∈ [0, 2π / h)`. -/
theorem mem_blochSpectrum_iff_exists_quasiperiodic_sol {c₀ : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hc₀ : IsInvSqLocIntegrable c₀) (ω : ℝ) :
    ω ∈ blochSpectrum c₀ h ↔ ∃ α ∈ Set.Ico (0 : ℝ) (2 * Real.pi / h),
      ∃ u v : ℝ → ℂ, IsHelmholtzSolOn c₀ (ω : ℂ) 0 h u v ∧ (u 0 ≠ 0 ∨ v 0 ≠ 0) ∧
        u 0 = Complex.exp (Complex.I * h * α) * u h ∧
        v 0 = Complex.exp (Complex.I * h * α) * v h := by
  let T := helmholtzTransferMatrix c₀ ω 0 h
  refine ⟨fun hω ↦ ?_, fun ⟨α, _, u, v, hsol, hne, hu0, hv0⟩ ↦ ?_⟩
  · rw [mem_blochSpectrum_iff_exists_Ico hh] at hω
    obtain ⟨α', hα', hdet⟩ := hω
    obtain ⟨w, hw_ne, hw_ker⟩ := exists_nonzero_ker_fin_two hdet
    have hTw : T.map Complex.ofReal *ᵥ w = Complex.exp (Complex.I * h * α') • w := by
      ext i
      have hi := congrFun hw_ker i
      simpa [T, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] using hi
    obtain ⟨u, v, hsol, hu0, hv0⟩ := exists_isHelmholtzSol_ivp hc₀ (ω : ℂ) 0 (w 0) (w 1)
    have hprop := helmholtzTransferMatrix_map_ofReal_mulVec hh.le hc₀ (Complex.ofReal_im ω)
      (hsol 0 h hh.le)
    rw [Complex.ofReal_re] at hprop
    have hinit : (fun i : Fin 2 ↦ if i = 0 then u 0 else v 0) = w := by
      ext i; fin_cases i <;> simp [hu0, hv0]
    rw [hinit, hTw] at hprop
    have huh : u h = Complex.exp (Complex.I * h * α') * u 0 := by
      have := congrFun hprop 0
      simpa [hu0] using this
    have hvh : v h = Complex.exp (Complex.I * h * α') * v 0 := by
      have := congrFun hprop 1
      simpa [hv0] using this
    have hne : u 0 ≠ 0 ∨ v 0 ≠ 0 := by
      by_contra! hzero
      exact hw_ne (by ext i; fin_cases i <;> simp [← hu0, ← hv0, hzero.1, hzero.2])
    let α : ℝ := if α' = 0 then 0 else 2 * Real.pi / h - α'
    have hα_mem : α ∈ Ico (0 : ℝ) (2 * Real.pi / h) := by
      by_cases h0 : α' = 0
      · exact ⟨by simp [α, h0], by simp only [α, h0, ↓reduceIte]; positivity⟩
      · have hpos : 0 < α' := lt_of_le_of_ne hα'.1 (Ne.symm h0)
        exact ⟨by simp [α, h0]; linarith [hα'.2], by simp [α, h0]; linarith⟩
    have hexp_mul : Complex.exp (Complex.I * h * α) * Complex.exp (Complex.I * h * α') = 1 := by
      rw [← Complex.exp_add]
      by_cases h0 : α' = 0
      · simp [α, h0]
      · rw [show Complex.I * (h : ℂ) * (α : ℂ) + Complex.I * (h : ℂ) * (α' : ℂ) =
            2 * Real.pi * Complex.I by
          simp only [α, h0, ↓reduceIte]; push_cast; field_simp [hh.ne']; ring,
          Complex.exp_two_pi_mul_I]
    refine ⟨α, hα_mem, u, v, hsol 0 h hh.le, hne, ?_, ?_⟩
    · rw [huh, ← mul_assoc, hexp_mul, one_mul]
    · rw [hvh, ← mul_assoc, hexp_mul, one_mul]
  · let w : Fin 2 → ℂ := fun i ↦ if i = 0 then u 0 else v 0
    have hw_ne : w ≠ 0 := fun hc ↦ by
      rcases hne with hu | hv
      · exact hu (by simpa [w] using congrFun hc 0)
      · exact hv (by simpa [w] using congrFun hc 1)
    have hprop := helmholtzTransferMatrix_map_ofReal_mulVec hh.le hc₀ (Complex.ofReal_im ω) hsol
    rw [Complex.ofReal_re] at hprop
    have hinv : Complex.exp (Complex.I * h * (-α)) * Complex.exp (Complex.I * h * α) = 1 := by
      rw [← Complex.exp_add]; ring_nf; simp
    have hker : (T.map Complex.ofReal - Complex.exp (Complex.I * h * (-α)) • 1) *ᵥ w = 0 := by
      ext i
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      have hi := congrFun hprop i
      change (T.map Complex.ofReal *ᵥ w) i - Complex.exp (Complex.I * h * (-α)) * w i = 0
      rw [← hi]
      fin_cases i
      · change u h - Complex.exp (Complex.I * h * (-α)) * u 0 = 0
        rw [hu0, ← mul_assoc, hinv, one_mul, sub_self]
      · change v h - Complex.exp (Complex.I * h * (-α)) * v 0 = 0
        rw [hv0, ← mul_assoc, hinv, one_mul, sub_self]
    rw [mem_blochSpectrum_iff]
    exact ⟨-α, by simpa only [Complex.ofReal_neg] using
      det_eq_zero_of_mulVec_eq_zero_fin_two hw_ne hker⟩

/-- Every `ω ∈ blochSpectrum c₀ h` for a periodic symmetric medium `(c₀, h)` admits a nontrivial
globally bounded Carathéodory Helmholtz solution `(u, v)` on `ℝ`. -/
theorem exists_bounded_isHelmholtzSol_of_mem_blochSpectrum {c₀ : ℝ → ℝ} {h : ℝ}
    (hmed : IsPeriodicSymmetricMedium c₀ h) {ω : ℝ} (hω : ω ∈ blochSpectrum c₀ h) :
    ∃ u v : ℝ → ℂ, IsHelmholtzSol c₀ (ω : ℂ) u v ∧ (u 0 ≠ 0 ∨ v 0 ≠ 0) ∧
      ∃ C : ℝ, ∀ x : ℝ, ‖u x‖ ≤ C ∧ ‖v x‖ ≤ C := by
  let T := helmholtzTransferMatrix c₀ ω 0 h
  rw [mem_blochSpectrum_iff] at hω
  obtain ⟨α, hdet⟩ := hω
  obtain ⟨w, hw_ne, hw_ker⟩ := exists_nonzero_ker_fin_two hdet
  let μ : ℂ := Complex.exp (Complex.I * h * α)
  have hμ_norm : ‖μ‖ = 1 := by
    simpa only [μ, show Complex.I * (h : ℂ) * (α : ℂ) = ((h * α : ℝ) : ℂ) * Complex.I by
      push_cast; ring] using Complex.norm_exp_ofReal_mul_I (h * α)
  have hμ_ne : μ ≠ 0 := Complex.exp_ne_zero _
  have hTw : T.map Complex.ofReal *ᵥ w = μ • w := by
    ext i
    have hi := congrFun hw_ker i
    simpa [T, μ, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] using hi
  obtain ⟨u, v, hsol, hu0, hv0⟩ := exists_isHelmholtzSol_ivp hmed.2.1 (ω : ℂ) 0 (w 0) (w 1)
  have hne : u 0 ≠ 0 ∨ v 0 ≠ 0 := by
    by_contra! hzero
    exact hw_ne (by ext i; fin_cases i <;> simp [← hu0, ← hv0, hzero.1, hzero.2])
  have hstep : ∀ n : ℤ, (fun i : Fin 2 ↦ if i = 0 then u ((n + 1) * h) else v ((n + 1) * h)) =
      T.map Complex.ofReal *ᵥ (fun i : Fin 2 ↦ if i = 0 then u (n * h) else v (n * h)) := by
    intro n
    have hp := IsHelmholtzSol.helmholtzTransferMatrix_map_ofReal_mulVec hmed.2.1
      (Complex.ofReal_im ω) hsol (n * h) ((n + 1) * h)
    rwa [Complex.ofReal_re, hmed.transfer_period ω n] at hp
  have hgrid : ∀ n : ℤ, (fun i : Fin 2 ↦ if i = 0 then u (n * h) else v (n * h)) = (μ ^ n) • w := by
    intro n
    induction n using Int.induction_on with
    | zero =>
      ext i; fin_cases i <;> simp [hu0, hv0]
    | succ k ih =>
      have hk := hstep k
      rw [ih, Matrix.mulVec_smul, hTw, smul_smul, ← zpow_add_one₀ hμ_ne] at hk
      simpa only [Int.cast_add, Int.cast_natCast, Int.cast_one] using hk
    | pred k ih =>
      have hk := hstep (-(k : ℤ) - 1)
      have hcast : (((-(k : ℤ) - 1 : ℤ) : ℝ) + 1) * h = (((-(k : ℤ) : ℤ) : ℝ)) * h := by
        push_cast; ring
      rw [hcast, ih] at hk
      have hdetT : (T.map Complex.ofReal).det = 1 := by
        rw [Matrix.det_fin_two]; simp only [Matrix.map_apply]
        exact_mod_cast (by simpa [Matrix.det_fin_two] using
          det_helmholtzTransferMatrix hmed.2.1 ω 0 h : T 0 0 * T 1 1 - T 0 1 * T 1 0 = 1)
      have hT_inv : (T.map Complex.ofReal) *ᵥ ((μ ^ (-(k : ℤ) - 1)) • w) =
          (μ ^ (-(k : ℤ))) • w := by
        rw [Matrix.mulVec_smul, hTw, smul_smul, zpow_sub_one₀ hμ_ne]
        congr 1
        field_simp
      have hinj : (T.map Complex.ofReal)⁻¹ *ᵥ ((T.map Complex.ofReal) *ᵥ _) =
          (T.map Complex.ofReal)⁻¹ *ᵥ ((T.map Complex.ofReal) *ᵥ _) :=
        congrArg ((T.map Complex.ofReal)⁻¹ *ᵥ ·) (hk.symm.trans hT_inv.symm)
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (by rw [hdetT]; exact isUnit_one),
        Matrix.one_mulVec, Matrix.one_mulVec] at hinj
      simpa only [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one] using hinj
  let C₀ : ℝ := max ‖w 0‖ ‖w 1‖
  let K : ℝ := ∫ s in (0 : ℝ)..h, (c₀ s)⁻¹ ^ 2
  let C : ℝ := C₀ * Real.exp (h + ‖((ω : ℂ) ^ 2)‖ * K)
  refine ⟨u, v, hsol, hne, C, fun x ↦ ?_⟩
  let n : ℤ := ⌊x / h⌋
  have hx_lo : (n : ℝ) * h ≤ x := by
    have := mul_le_mul_of_nonneg_right (Int.floor_le (x / h)) hmed.1.le
    rwa [div_mul_cancel₀ _ hmed.1.ne'] at this
  have hx_hi : x ≤ ((n : ℝ) + 1) * h := by
    have := mul_le_mul_of_nonneg_right (Int.lt_floor_add_one (x / h)).le hmed.1.le
    rwa [div_mul_cancel₀ _ hmed.1.ne'] at this
  have hcell_le : (n : ℝ) * h ≤ ((n : ℝ) + 1) * h := hx_lo.trans hx_hi
  have hcell := norm_helmholtzSol_le_on_Icc hmed.2.1 hcell_le
    (hsol (n * h) ((n + 1) * h) hcell_le) x ⟨hx_lo, hx_hi⟩
  have hgrid_n := hgrid n
  have hun : u ((n : ℝ) * h) = (μ ^ n) * w 0 := by
    simpa only [Pi.smul_apply, smul_eq_mul, ↓reduceIte] using congrFun hgrid_n 0
  have hvn : v ((n : ℝ) * h) = (μ ^ n) * w 1 := by
    simpa only [Pi.smul_apply, smul_eq_mul, Fin.reduceEq, ↓reduceIte] using congrFun hgrid_n 1
  have hmax_n : max ‖u ((n : ℝ) * h)‖ ‖v ((n : ℝ) * h)‖ = C₀ := by
    rw [hun, hvn, norm_mul, norm_mul, norm_zpow, hμ_norm, one_zpow, one_mul, one_mul]
  have hI_eq : ∫ s in ((n : ℝ) * h)..(((n : ℝ) + 1) * h), (c₀ s)⁻¹ ^ 2 = K := by
    have hshift := intervalIntegral.integral_comp_add_right (fun s ↦ (c₀ s)⁻¹ ^ 2)
      ((n : ℝ) * h) (a := 0) (b := h)
    rw [zero_add, add_comm h ((n : ℝ) * h),
      show (n : ℝ) * h + h = ((n : ℝ) + 1) * h by ring] at hshift
    rw [← hshift]
    have hper := hmed.2.2.2.1 n
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hper
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hper] with s hs hm
    rw [uIoc_of_le hmed.1.le] at hm
    simpa only [add_comm s ((n : ℝ) * h)] using hs hm
  have hstep_len : ((n : ℝ) + 1) * h - (n : ℝ) * h = h := by ring
  rw [hmax_n, hstep_len, hI_eq] at hcell
  exact ⟨(le_max_left _ _).trans hcell, (le_max_right _ _).trans hcell⟩

end FloquetBlochEquiv

/-! ### 4. Unimodular `2 × 2` Matrix Non-Decay -/

section UnimodularNonDecay

private lemma sq_sub_smul_eq_zero_of_abs_trace_eq_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det = 1) (htr : |M.trace| = 2) :
    let s : ℝ := if M.trace = 2 then 1 else -1
    (M - s • 1) ^ 2 = 0 ∧ s ^ 2 = 1 ∧ M.trace = 2 * s := by
  intro s
  have hcases : M.trace = 2 ∨ M.trace = -2 := abs_eq (by norm_num) |>.mp htr
  have hms : M.trace = 2 * s := by
    rcases hcases with h | h <;> simp [s, h]
  have hs2 : s ^ 2 = 1 := by
    by_cases h2 : M.trace = 2 <;> simp [s, h2]
  have h11 : M 1 1 = 2 * s - M 0 0 := by
    have htr_eq : M 0 0 + M 1 1 = 2 * s := by simpa [Matrix.trace_fin_two] using hms
    linarith
  have hdet_eq : M 0 0 * (2 * s - M 0 0) - M 0 1 * M 1 0 = 1 := by
    simpa [Matrix.det_fin_two, h11] using hdet
  refine ⟨?_, hs2, hms⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq, Matrix.mul_apply, Fin.sum_univ_two, h11]
  · linear_combination -hdet_eq + hs2
  · ring
  · ring
  · linear_combination -hdet_eq + hs2

private lemma pow_eq_of_nilpotent_shift {M N : Matrix (Fin 2) (Fin 2) ℂ} {s : ℂ}
    (hMN : M = s • 1 + N) (hN2 : N ^ 2 = 0) :
    ∀ n : ℕ, M ^ n = (s ^ n) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      ((n : ℂ) * s ^ (n - 1)) • N := by
  intro n
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, hMN]
    have hmul :
        ((s ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((k : ℂ) * s ^ (k - 1)) • N) * (s • 1 + N) =
        (s ^ (k + 1)) • 1 + (((k : ℂ) * s ^ (k - 1) * s + s ^ k)) • N := by
      calc ((s ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((k : ℂ) * s ^ (k - 1)) • N) *
            (s • 1 + N)
          = ((s ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * (s • 1) +
            ((s ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * N +
            ((((k : ℂ) * s ^ (k - 1)) • N) * (s • 1) +
            (((k : ℂ) * s ^ (k - 1)) • N) * N) := by
              rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
        _ = (s ^ (k + 1)) • 1 + ((k : ℂ) * s ^ (k - 1) * s + s ^ k) • N := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
              ← sq, hN2, smul_zero, add_zero, smul_smul]
            rw [← pow_succ', add_assoc, ← add_smul, mul_comm s (↑k * s ^ (k - 1)), add_comm (s ^ k)]
    rw [hmul]
    congr 2
    cases k with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]
      ring

private lemma linear_dep_of_orthogonal_fin_two {ℓ₁ ℓ₂ w : Fin 2 → ℂ} (hw : w ≠ 0)
    (h1 : ℓ₁ ⬝ᵥ w = 0) (h2 : ℓ₂ ⬝ᵥ w = 0) : ∃ c : ℂ, ℓ₂ = c • ℓ₁ ∨ ℓ₁ = c • ℓ₂ := by
  by_cases h10 : ℓ₁ 0 = 0
  · by_cases h11 : ℓ₁ 1 = 0
    · exact ⟨0, Or.inr (by ext i; fin_cases i <;> simp [h10, h11])⟩
    · have hw1 : w 1 = 0 := by
        have := h1
        simp only [dotProduct, Fin.sum_univ_two, h10, zero_mul, zero_add] at this
        exact (mul_eq_zero.mp this).resolve_left h11
      have hw0 : w 0 ≠ 0 := fun hc ↦ hw (by ext i; fin_cases i <;> assumption)
      have h20 : ℓ₂ 0 = 0 := by
        have := h2
        simp only [dotProduct, Fin.sum_univ_two, hw1, mul_zero, add_zero] at this
        exact (mul_eq_zero.mp this).resolve_right hw0
      refine ⟨ℓ₂ 1 / ℓ₁ 1, Or.inl ?_⟩
      ext i; fin_cases i <;> simp [h10, h20, div_mul_cancel₀ _ h11]
  · refine ⟨ℓ₂ 0 / ℓ₁ 0, Or.inl ?_⟩
    have hdet : ℓ₁ 0 * ℓ₂ 1 - ℓ₂ 0 * ℓ₁ 1 = 0 := by
      simp only [dotProduct, Fin.sum_univ_two] at h1 h2
      by_cases hw1 : w 1 = 0
      · have hw0 : w 0 ≠ 0 := fun hc ↦ hw (by ext i; fin_cases i <;> assumption)
        rw [hw1, mul_zero, add_zero] at h1
        exact absurd ((mul_eq_zero.mp h1).resolve_right hw0) h10
      · apply mul_right_cancel₀ hw1
        linear_combination ℓ₁ 0 * h2 - ℓ₂ 0 * h1
    ext i; fin_cases i
    · simp [div_mul_cancel₀ _ h10]
    · simp only [Pi.smul_apply, smul_eq_mul]
      change ℓ₂ 1 = (ℓ₂ 0 / ℓ₁ 0) * ℓ₁ 1
      rw [div_mul_eq_mul_div, ← show ℓ₂ 1 * ℓ₁ 0 = ℓ₂ 0 * ℓ₁ 1 by linear_combination hdet,
        mul_div_cancel_right₀ _ h10]

/-- Non-decay of powers `(M ^ n) *ᵥ w` (`w ≠ 0`) for any `2 × 2` real unimodular matrix with
`|trace M| ≤ 2`. -/
theorem not_tendsto_zero_pow_mulVec_of_abs_trace_le_two
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) (htr : |M.trace| ≤ 2)
    {w : Fin 2 → ℂ} (hw : w ≠ 0) :
    ¬ Tendsto (fun n : ℕ ↦ ((M.map Complex.ofReal) ^ n) *ᵥ w) atTop (𝓝 0) := by
  intro htend
  rcases eq_or_lt_of_le htr with hEq | hLt
  · obtain ⟨hN2, hs2, _⟩ := sq_sub_smul_eq_zero_of_abs_trace_eq_two hdet hEq
    set s : ℝ := if M.trace = 2 then 1 else -1
    set N : Matrix (Fin 2) (Fin 2) ℝ := M - s • 1
    let MC : Matrix (Fin 2) (Fin 2) ℂ := M.map Complex.ofReal
    let NC : Matrix (Fin 2) (Fin 2) ℂ := N.map Complex.ofReal
    have hNC2 : NC ^ 2 = 0 := by
      have hmap : NC ^ 2 = (N ^ 2).map Complex.ofReal := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [NC, sq, Matrix.mul_apply]
      rw [hmap, hN2]
      ext i j; simp
    have hMC : MC = (s : ℂ) • 1 + NC := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [MC, NC, N]
    have hsC_norm : ‖(s : ℂ)‖ = 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      by_cases h2 : M.trace = 2 <;> simp [s, h2]
    let z : Fin 2 → ℂ := NC *ᵥ w
    have hpow_vec : ∀ n : ℕ,
        (MC ^ n) *ᵥ w = ((s : ℂ) ^ n) • w + ((n : ℂ) * (s : ℂ) ^ (n - 1)) • z := fun n ↦ by
      rw [pow_eq_of_nilpotent_shift hMC hNC2 n, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have hnorm_tend : Tendsto (fun n : ℕ ↦ ‖(MC ^ n) *ᵥ w‖) atTop (𝓝 0) := by
      simpa only [norm_zero] using htend.norm
    by_cases hz : z = 0
    · have hconst : ∀ n : ℕ, ‖(MC ^ n) *ᵥ w‖ = ‖w‖ := fun n ↦ by
        rw [hpow_vec n, hz, smul_zero, add_zero, norm_smul, norm_pow, hsC_norm, one_pow, one_mul]
      simp_rw [hconst] at hnorm_tend
      exact hw (norm_eq_zero.mp (tendsto_const_nhds_iff.mp hnorm_tend))
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      have hgrowth : ∀ n : ℕ, (n : ℝ) * ‖z‖ - ‖w‖ ≤ ‖(MC ^ n) *ᵥ w‖ := fun n ↦ by
        rw [hpow_vec n]
        have h1 : ‖((s : ℂ) ^ n) • w‖ = ‖w‖ := by
          rw [norm_smul, norm_pow, hsC_norm, one_pow, one_mul]
        have h2 : ‖((n : ℂ) * (s : ℂ) ^ (n - 1)) • z‖ = (n : ℝ) * ‖z‖ := by
          rw [norm_smul, norm_mul, norm_pow, hsC_norm, one_pow, mul_one, Complex.norm_natCast]
        have hrev := norm_sub_norm_le (((n : ℂ) * (s : ℂ) ^ (n - 1)) • z) (-(((s : ℂ) ^ n) • w))
        rw [sub_neg_eq_add, add_comm, norm_neg, h1, h2] at hrev
        exact hrev
      obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hnorm_tend) 1 one_pos
      obtain ⟨k, hk⟩ := exists_nat_gt ((1 + ‖w‖) / ‖z‖)
      let m := max k N₀
      have hm1 := hN₀ m (le_max_right k N₀)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hm1
      have hm2 := hgrowth m
      have hm3 : (1 + ‖w‖) / ‖z‖ < (m : ℝ) := hk.trans_le (by exact_mod_cast le_max_left k N₀)
      have hm4 : 1 + ‖w‖ < (m : ℝ) * ‖z‖ := (div_lt_iff₀ hz_pos).mp hm3
      linarith
  · let θ := Real.arccos (M.trace / 2)
    have hθ_range : θ ∈ Ioo 0 Real.pi := by
      have habs : |M.trace / 2| < 1 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      exact ⟨Real.arccos_pos.mpr (abs_lt.mp habs).2, Real.arccos_lt_pi.mpr (abs_lt.mp habs).1⟩
    let μ₁ : ℂ := Complex.exp (Complex.I * θ)
    let μ₂ : ℂ := Complex.exp (Complex.I * (-θ))
    have hcos : Real.cos θ = M.trace / 2 :=
      Real.cos_arccos (by linarith [(abs_lt.mp hLt).1]) (by linarith [(abs_lt.mp hLt).2])
    have hne_μ : μ₁ ≠ μ₂ := by
      intro heq
      have him := congrArg Complex.im heq
      have h1 : μ₁.im = Real.sin θ := by
        simpa only [μ₁, mul_comm (Complex.I : ℂ)] using Complex.exp_ofReal_mul_I_im θ
      have h2 : μ₂.im = -Real.sin θ := by
        simpa only [μ₂, show Complex.I * -(θ : ℂ) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Real.sin_neg] using Complex.exp_ofReal_mul_I_im (-θ)
      rw [h1, h2] at him
      have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ_range
      linarith
    have hdetT : (Mᵀ).det = 1 := by simpa using hdet
    have htrT : (Mᵀ).trace = M.trace := Matrix.trace_transpose M
    have hchar_zero : ∀ s : ℝ, Real.cos s = M.trace / 2 →
        ((Mᵀ).map Complex.ofReal - Complex.exp (Complex.I * s) • 1).det = 0 := fun s hs ↦ by
      have hdetC : ((Mᵀ).map Complex.ofReal).det = 1 := by
        rw [Matrix.det_fin_two]; simp only [Matrix.map_apply, Matrix.transpose_apply]
        exact_mod_cast (by
          rw [Matrix.det_fin_two, Matrix.transpose_apply] at hdetT
          simpa only [Matrix.transpose_apply] using hdetT :
            M 0 0 * M 1 1 - M 1 0 * M 0 1 = 1)
      have htrC : ((Mᵀ).map Complex.ofReal).trace = (M.trace : ℂ) := by
        rw [← htrT]; simp [Matrix.trace_fin_two]
      rw [show ((Mᵀ).map Complex.ofReal - Complex.exp (Complex.I * s) • 1).det =
          1 - (M.trace : ℂ) * Complex.exp (Complex.I * s) + (Complex.exp (Complex.I * s)) ^ 2 by
        simpa only [one_smul, hdetC, htrC, one_pow, mul_one, one_mul] using
          TauCeti.Matrix.det_smul_sub_smul_one_fin_two ((Mᵀ).map Complex.ofReal) 1
            (Complex.exp (Complex.I * s))]
      have hz_inv : (Complex.exp (Complex.I * s))⁻¹ =
          starRingEnd ℂ (Complex.exp (Complex.I * s)) :=
        inv_eq_of_mul_eq_one_left (by
          rw [Complex.conj_mul', show ‖Complex.exp (Complex.I * s)‖ = 1 by
            simpa only [mul_comm (Complex.I : ℂ)] using Complex.norm_exp_ofReal_mul_I s]; norm_num)
      have hsum : Complex.exp (Complex.I * s) + (Complex.exp (Complex.I * s))⁻¹ =
          (M.trace : ℂ) := by
        rw [hz_inv]; apply Complex.ext
        · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re,
            show (Complex.exp (Complex.I * s)).re = Real.cos s by
              simpa only [mul_comm (Complex.I : ℂ)] using Complex.exp_ofReal_mul_I_re s]; linarith
        · simp
      rw [← hsum, add_mul, inv_mul_cancel₀ (Complex.exp_ne_zero _)]; ring
    obtain ⟨ℓ₁, hℓ₁_ne, hℓ₁_ker⟩ := exists_nonzero_ker_fin_two (hchar_zero θ hcos)
    obtain ⟨ℓ₂, hℓ₂_ne, hℓ₂_ker⟩ := exists_nonzero_ker_fin_two
      (hchar_zero (-θ) (by rw [Real.cos_neg]; exact hcos))
    have hℓ₁_ev : (Mᵀ).map Complex.ofReal *ᵥ ℓ₁ = μ₁ • ℓ₁ := by
      ext i; simpa [μ₁, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
        using congrFun hℓ₁_ker i
    have hℓ₂_ev : (Mᵀ).map Complex.ofReal *ᵥ ℓ₂ = μ₂ • ℓ₂ := by
      ext i; simpa [μ₂, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero]
        using congrFun hℓ₂_ker i
    have hexists_nz : ∃ (ℓ : Fin 2 → ℂ) (μ : ℂ), ‖μ‖ = 1 ∧
        (Mᵀ).map Complex.ofReal *ᵥ ℓ = μ • ℓ ∧ ℓ ⬝ᵥ w ≠ 0 := by
      by_cases h1 : ℓ₁ ⬝ᵥ w ≠ 0
      · exact ⟨ℓ₁, μ₁, by simpa only [μ₁, mul_comm (Complex.I : ℂ)] using
          Complex.norm_exp_ofReal_mul_I θ, hℓ₁_ev, h1⟩
      · by_cases h2 : ℓ₂ ⬝ᵥ w ≠ 0
        · exact ⟨ℓ₂, μ₂, by simpa only [μ₂, show Complex.I * -(θ : ℂ) =
            ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring] using
              Complex.norm_exp_ofReal_mul_I (-θ), hℓ₂_ev, h2⟩
        · exfalso
          push Not at h1 h2
          rcases linear_dep_of_orthogonal_fin_two hw h1 h2 with ⟨c, rfl | rfl⟩
          · rw [Matrix.mulVec_smul, hℓ₁_ev, smul_comm] at hℓ₂_ev
            have : (μ₁ - μ₂) • (c • ℓ₁) = 0 := by rw [sub_smul, hℓ₂_ev, sub_self]
            rcases smul_eq_zero.mp this with hc | hc
            · exact hne_μ (sub_eq_zero.mp hc)
            · exact hℓ₂_ne hc
          · rw [Matrix.mulVec_smul, hℓ₂_ev, smul_comm] at hℓ₁_ev
            have : (μ₂ - μ₁) • (c • ℓ₂) = 0 := by rw [sub_smul, hℓ₁_ev, sub_self]
            rcases smul_eq_zero.mp this with hc | hc
            · exact hne_μ (sub_eq_zero.mp hc).symm
            · exact hℓ₁_ne hc
    obtain ⟨ℓ, μ, hμ1, hℓ_ev, hℓw⟩ := hexists_nz
    have hdot_step : ∀ z : Fin 2 → ℂ, ℓ ⬝ᵥ ((M.map Complex.ofReal) *ᵥ z) = μ * (ℓ ⬝ᵥ z) :=
      fun z ↦ by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
          show (M.map Complex.ofReal)ᵀ = (Mᵀ).map Complex.ofReal by ext i j; simp,
          hℓ_ev, smul_dotProduct, smul_eq_mul]
    have hdot_pow : ∀ n : ℕ, ℓ ⬝ᵥ (((M.map Complex.ofReal) ^ n) *ᵥ w) = μ ^ n * (ℓ ⬝ᵥ w) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, hdot_step, ih, pow_succ', mul_assoc]
    have hconst : ∀ n : ℕ, ‖ℓ ⬝ᵥ (((M.map Complex.ofReal) ^ n) *ᵥ w)‖ = ‖ℓ ⬝ᵥ w‖ := fun n ↦ by
      rw [hdot_pow n, norm_mul, norm_pow, hμ1, one_pow, one_mul]
    have hcont : Continuous (fun z : Fin 2 → ℂ ↦ ℓ ⬝ᵥ z) := by
      simp_rw [dotProduct, Fin.sum_univ_two]
      exact (continuous_const.mul (continuous_apply 0)).add
        (continuous_const.mul (continuous_apply 1))
    have hlim : Tendsto (fun n : ℕ ↦ ‖ℓ ⬝ᵥ (((M.map Complex.ofReal) ^ n) *ᵥ w)‖) atTop (𝓝 0) := by
      have h0 : ℓ ⬝ᵥ (0 : Fin 2 → ℂ) = 0 := by simp [dotProduct]
      simpa only [Function.comp_def, h0, norm_zero] using
        ((hcont.tendsto 0).comp htend).norm
    simp_rw [hconst] at hlim
    exact hℓw (norm_eq_zero.mp (tendsto_const_nhds_iff.mp hlim))

/-- If `M : Matrix (Fin 2) (Fin 2) ℝ` is unimodular (`M.det = 1`) and `(M ^ n) *ᵥ w → 0` for some
nonzero `w : Fin 2 → ℂ`, then necessarily `2 < |M.trace|`. -/
theorem two_lt_abs_trace_of_pow_mulVec_tendsto_zero
    {M : Matrix (Fin 2) (Fin 2) ℝ} (hdet : M.det = 1) {w : Fin 2 → ℂ} (hw : w ≠ 0)
    (htend : Tendsto (fun n : ℕ ↦ ((M.map Complex.ofReal) ^ n) *ᵥ w) atTop (𝓝 0)) :
    2 < |M.trace| :=
  lt_of_not_ge fun hle ↦ not_tendsto_zero_pow_mulVec_of_abs_trace_le_two hdet hle hw htend

end UnimodularNonDecay

end Papers.arxiv_2202_07324
