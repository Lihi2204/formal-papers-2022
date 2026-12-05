module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Arslan, Fatih Kilinc, Sultangali
   Arzykulov, Ali Tugberk Dogukan, Abdulkadir Celik, Ertugrul Basar, Ahmad M. Eltawil,
   "Reconfigurable Intelligent Surface Enabled Over-the-Air Uplink Non-orthogonal Multiple
   Access", arXiv:2208.03582 (v1), https://arxiv.org/abs/2208.03582. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_03582.ChannelMoments

import Mathlib.Probability.Independence.Integration

/-!
# Zero Linear Covariances and Finite-Element Channel Correlations

This module formalizes Lemma 4 and Appendix D of Arslan et al. (`arXiv:2208.03582v1`) under
standard Lean axioms: exact zero linear covariances between `{A, C}` and between `{B, D}`,
strictly positive higher-order cross-covariances on `channelMeasure M N v` at finite `M, N`, and
resulting finite-element non-independence.

## Main declarations

* `integral_rvA_mul_rvC`, `covariance_rvA_re_rvC`, `covariance_rvA_im_rvC`: zero linear
  cross-moment and real/imaginary covariances between `A` and `C`.
* `integral_rvB_mul_rvD`, `covariance_re_rvB_rvD`, `covariance_im_rvB_rvD`: zero linear
  cross-moment and real/imaginary covariances between `B` and `D`.
* `covariance_rvA_sum_norm_sq_rvE`, `not_indepFun_rvA_sum_norm_sq_rvE`: positive cross-covariance
  and non-independence between `A` and `∑ m, ‖E_m‖^2`.
* `covariance_norm_sq_add_rvAB_sum_norm_sq_rvE`, `not_indepFun_norm_sq_add_rvAB_sum_norm_sq_rvE`:
  positive cross-covariance and non-independence between `‖(A : ℂ) + B‖^2` and `∑ m, ‖E_m‖^2`.
* `covariance_rvA_sq_norm_sq_rvC`, `not_indepFun_rvA_rvC`: positive cross-covariance between `A^2`
  and `‖C‖^2` and finite-`M` non-independence of `A` and `C`.

## Source correspondence

Corresponds to `main.tex`, Section III Lemma 4,
Eq., and Appendix D.

## Formalization Notes

In `arXiv:2208.03582v1`, Appendix D (`main.tex:583, 591`) and Eq. (, `main.tex:307`),
`{A, C}` and `{B, D}` have zero covariance at all `M, N`, but on the exact finite-element Rayleigh
channel model they are not independent (`not_indepFun_rvA_rvC`), and `‖(A : ℂ) + B‖^2` and
`∑ m, ‖E_m‖^2` have positive covariance (`not_indepFun_norm_sq_add_rvAB_sum_norm_sq_rvE`).
-/

namespace Papers.arxiv_2208_03582

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ComplexOrder

/-! ### Lemma 4: Zero Linear Covariances and Finite-`M` Non-Independence -/

private lemma covariance_of_complex_mul_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {Z : Ω → ℂ} (hX : MemLp X 2 P) (hZ : MemLp Z 2 P)
    (hMeanZ : ∫ ω, Z ω ∂P = 0) (hProd : ∫ ω, (X ω : ℂ) * Z ω ∂P = 0) :
    cov[X, fun ω ↦ (Z ω).re; P] = 0 ∧ cov[X, fun ω ↦ (Z ω).im; P] = 0 := by
  have hre : MemLp (fun ω ↦ (Z ω).re) 2 P := hZ.continuousLinearMap_comp Complex.reCLM
  have him : MemLp (fun ω ↦ (Z ω).im) 2 P := hZ.continuousLinearMap_comp Complex.imCLM
  have hMeanRe : ∫ ω, (Z ω).re ∂P = 0 := by
    simpa [hMeanZ] using Complex.reCLM.integral_comp_comm (hZ.integrable (by simp))
  have hMeanIm : ∫ ω, (Z ω).im ∂P = 0 := by
    simpa [hMeanZ] using Complex.imCLM.integral_comp_comm (hZ.integrable (by simp))
  have hXZ_int : Integrable (fun ω ↦ (X ω : ℂ) * Z ω) P :=
    (memLp_ofReal hX).integrable_mul hZ
  have hProdRe : ∫ ω, X ω * (Z ω).re ∂P = 0 := by
    have hpt : (fun ω ↦ Complex.reCLM ((X ω : ℂ) * Z ω)) = fun ω ↦ X ω * (Z ω).re := by
      ext ω; simp
    have h := Complex.reCLM.integral_comp_comm hXZ_int; rwa [hpt, hProd, map_zero] at h
  have hProdIm : ∫ ω, X ω * (Z ω).im ∂P = 0 := by
    have hpt : (fun ω ↦ Complex.imCLM ((X ω : ℂ) * Z ω)) = fun ω ↦ X ω * (Z ω).im := by
      ext ω; simp
    have h := Complex.imCLM.integral_comp_comm hXZ_int; rwa [hpt, hProd, map_zero] at h
  refine ⟨?_, ?_⟩
  · rw [covariance_eq_sub hX hre]
    simp only [Pi.mul_apply]; rw [hProdRe, hMeanRe, mul_zero, sub_zero]
  · rw [covariance_eq_sub hX him]
    simp only [Pi.mul_apply]; rw [hProdIm, hMeanIm, mul_zero, sub_zero]

private lemma integral_sum_coord_mul_indep {M N K : ℕ} (v : ChannelVariances)
    (idxU : Fin K → ChannelIndex M N) (S : Set (ChannelIndex M N))
    (hNotMem : ∀ k, idxU k ∉ S) (W : Fin K → ChannelOmega M N → ℂ)
    (hW_meas : ∀ k, Measurable (W k))
    (hW_sup : ∀ k ω₁ ω₂, (∀ i ∈ S, ω₁ i = ω₂ i) → W k ω₁ = W k ω₂)
    (hW_Lp : ∀ k, MemLp (W k) 2 (channelMeasure M N v)) :
    ∫ ω, ∑ k : Fin K, ω (idxU k) * W k ω ∂channelMeasure M N v = 0 := by
  let P := channelMeasure M N v
  rw [integral_finsetSum (f := fun k ω ↦ ω (idxU k) * W k ω) _ fun k _ ↦
    (memLp_coord v (idxU k) 2 (by simp)).integrable_mul (hW_Lp k)]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hInd : IndepFun (fun ω : ChannelOmega M N ↦ ω (idxU k)) (W k) P :=
    indepFun_of_support v {idxU k} S (Set.disjoint_singleton_left.mpr (hNotMem k))
      (measurable_pi_apply (idxU k)) (hW_meas k) (fun _ _ h ↦ h _ (by simp)) (hW_sup k)
  rw [hInd.integral_fun_mul_eq_mul_integral
    (memLp_coord v (idxU k) 1 (by simp)).aestronglyMeasurable (hW_Lp k).aestronglyMeasurable,
    integral_of_hasLaw_complexGaussianLaw (hasLaw_coord_channelMeasure M N v (idxU k)), zero_mul]

/-- Zero cross-moment `E[(A : ℂ) * C] = 0` under `channelMeasure M N v`. -/
theorem integral_rvA_mul_rvC (M N : ℕ) (v : ChannelVariances) (alpha : ℝ) :
    ∫ ω, (rvA alpha (toChannelRealization ω) : ℂ) *
      rvC alpha (toChannelRealization ω) ∂channelMeasure M N v = 0 := by
  let W : Fin M → ChannelOmega M N → ℂ := fun m ω ↦
    (rvA alpha (toChannelRealization ω) : ℂ) *
      ((Real.sqrt alpha : ℂ) * rvE (toChannelRealization ω) m)
  have hsum : (fun ω : ChannelOmega M N ↦
      (rvA alpha (toChannelRealization ω) : ℂ) * rvC alpha (toChannelRealization ω)) =
      fun ω ↦ ∑ m : Fin M, ω (.h2 m) * W m ω := by
    ext ω; rw [rvC_def, activeCascadeSum_def, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [W, rvE_def, toChannelRealization_h2, toChannelRealization_hBS]; ring
  rw [hsum]
  refine integral_sum_coord_mul_indep v ChannelIndex.h2
    {idx | ∃ k, idx = .h1 k ∨ idx = .hBS k}
    (by rintro m ⟨k, h | h⟩ <;> cases h) W
    (fun m ↦ by
      simp only [W, rvA_def, rvE_def, coherentActiveTheta_def, toChannelRealization_h1,
        toChannelRealization_hBS]; fun_prop)
    (fun m ω₁ ω₂ h ↦ by
      simp only [W, rvA_def, rvE_def, coherentActiveTheta_def, toChannelRealization_h1,
        toChannelRealization_hBS]
      rw [h _ ⟨m, Or.inl rfl⟩, h _ ⟨m, Or.inr rfl⟩]; congr 3
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [h _ ⟨k, Or.inl rfl⟩, h _ ⟨k, Or.inr rfl⟩])
    (fun m ↦ memLp_fun_mul_of_forall (fun q hq ↦ memLp_ofReal (memLp_rvA M N v alpha q hq))
      (fun q hq ↦ (memLp_of_hasLaw_complexGaussianLaw (hasLaw_rvE M N v m) q hq).const_mul _)
      2 (by simp))

/-- Zero covariance between `A` and `Re(C)` under `channelMeasure M N v`. -/
theorem covariance_rvA_re_rvC (M N : ℕ) (v : ChannelVariances) (alpha : ℝ) :
    cov[fun ω ↦ rvA alpha (toChannelRealization ω),
      fun ω ↦ (rvC alpha (toChannelRealization ω)).re; channelMeasure M N v] = 0 :=
  (covariance_of_complex_mul_zero (memLp_rvA M N v alpha 2 (by simp))
    (memLp_rvC M N v alpha 2 (by simp)) (integral_rvC M N v alpha)
    (integral_rvA_mul_rvC M N v alpha)).1

/-- Zero covariance between `A` and `Im(C)` under `channelMeasure M N v`. -/
theorem covariance_rvA_im_rvC (M N : ℕ) (v : ChannelVariances) (alpha : ℝ) :
    cov[fun ω ↦ rvA alpha (toChannelRealization ω),
      fun ω ↦ (rvC alpha (toChannelRealization ω)).im; channelMeasure M N v] = 0 :=
  (covariance_of_complex_mul_zero (memLp_rvA M N v alpha 2 (by simp))
    (memLp_rvC M N v alpha 2 (by simp)) (integral_rvC M N v alpha)
    (integral_rvA_mul_rvC M N v alpha)).2

/-- Zero cross-moment `E[B * (D : ℂ)] = 0` under `channelMeasure M N v`. -/
theorem integral_rvB_mul_rvD (M N : ℕ) (v : ChannelVariances) :
    ∫ ω, rvB (toChannelRealization ω) *
      (rvD (toChannelRealization ω) : ℂ) ∂channelMeasure M N v = 0 := by
  let V : Fin N → ChannelOmega M N → ℂ := fun n ω ↦
    coherentPhase (ω (.g2 n) * ω (.gBS n)) * ω (.gBS n)
  let W : Fin N → ChannelOmega M N → ℂ := fun n ω ↦ V n ω * (rvD (toChannelRealization ω) : ℂ)
  have hsum : (fun ω : ChannelOmega M N ↦
      rvB (toChannelRealization ω) * (rvD (toChannelRealization ω) : ℂ)) =
      fun ω ↦ ∑ n : Fin N, ω (.g1 n) * W n ω := by
    ext ω; rw [rvB_def, passiveCascadeSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [W, V, coherentPassiveBeta_def, toChannelRealization_g1,
      toChannelRealization_g2, toChannelRealization_gBS]; ring
  rw [hsum]
  refine integral_sum_coord_mul_indep v ChannelIndex.g1
    {idx | ∃ k, idx = .g2 k ∨ idx = .gBS k}
    (by rintro n ⟨k, h | h⟩ <;> cases h) W
    (fun n ↦ by
      simp only [W, V, rvD_def, toChannelRealization_g2, toChannelRealization_gBS]; fun_prop)
    (fun n ω₁ ω₂ h ↦ by
      have hD : rvD (toChannelRealization ω₁) = rvD (toChannelRealization ω₂) := by
        simp only [rvD_def, toChannelRealization_g2, toChannelRealization_gBS]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [h _ ⟨k, Or.inl rfl⟩, h _ ⟨k, Or.inr rfl⟩]
      simp only [W, V]
      rw [h _ ⟨n, Or.inl rfl⟩, h _ ⟨n, Or.inr rfl⟩, hD])
    (fun n ↦ memLp_fun_mul_of_forall
      (fun q hq ↦ memLp_of_hasLaw_complexGaussianLaw (by
        simpa only [V, coherentPhase_def] using
          hasLaw_phaseCancel_mul_right (hasLaw_coord_channelMeasure M N v (.g2 n)) v.hG2
            (hasLaw_coord_channelMeasure M N v (.gBS n)) v.hGBS
            (indepFun_coord_channelMeasure M N v (by simp))) q hq)
      (fun q hq ↦ memLp_ofReal (memLp_rvD M N v q hq)) 2 (by simp))

/-- Zero covariance between `Re(B)` and `D` under `channelMeasure M N v`. -/
theorem covariance_re_rvB_rvD (M N : ℕ) (v : ChannelVariances) :
    cov[fun ω ↦ (rvB (toChannelRealization ω)).re,
      fun ω ↦ rvD (toChannelRealization ω); channelMeasure M N v] = 0 := by
  rw [covariance_comm]
  exact (covariance_of_complex_mul_zero (memLp_rvD M N v 2 (by simp))
    (memLp_rvB M N v 2 (by simp)) (integral_rvB M N v)
    (by simpa [mul_comm] using integral_rvB_mul_rvD M N v)).1

/-- Zero covariance between `Im(B)` and `D` under `channelMeasure M N v`. -/
theorem covariance_im_rvB_rvD (M N : ℕ) (v : ChannelVariances) :
    cov[fun ω ↦ (rvB (toChannelRealization ω)).im,
      fun ω ↦ rvD (toChannelRealization ω); channelMeasure M N v] = 0 := by
  rw [covariance_comm]
  exact (covariance_of_complex_mul_zero (memLp_rvD M N v 2 (by simp))
    (memLp_rvB M N v 2 (by simp)) (integral_rvB M N v)
    (by simpa [mul_comm] using integral_rvB_mul_rvD M N v)).2

private lemma memLp_norm_hBS_sq {M N : ℕ} (v : ChannelVariances) (m : Fin M)
    (p : ℝ≥0∞) (hp : p ≠ ⊤) :
    MemLp (fun ω : ChannelOmega M N ↦ ‖ω (.hBS m)‖ ^ 2) p (channelMeasure M N v) :=
  memLp_pow_of_forall (fun q hq ↦ (memLp_coord v (.hBS m) q hq).norm) 2 p hp

/-- Exact finite-`M` cross-covariance between `A` and `∑ m, ‖E_m‖^2`. -/
theorem covariance_rvA_sum_norm_sq_rvE (M N : ℕ) (v : ChannelVariances)
    (alpha : ℝ) :
    cov[fun ω ↦ rvA alpha (toChannelRealization ω),
      fun ω ↦ ∑ m : Fin M, ‖rvE (toChannelRealization ω) m‖ ^ 2;
      channelMeasure M N v] =
      Real.sqrt alpha * M * Real.pi * Real.sqrt v.sigmaSqH1 * v.sigmaSqHBS *
        Real.sqrt v.sigmaSqHBS / 8 := by
  let P := channelMeasure M N v
  let X : Fin M → ChannelOmega M N → ℝ := fun m ω ↦ ‖ω (.h1 m)‖
  let Y : Fin M → ChannelOmega M N → ℝ := fun m ω ↦ ‖ω (.hBS m)‖
  have hX_Lp : ∀ m p, p ≠ ⊤ → MemLp (X m) p P := fun m p hp ↦ (memLp_coord v (.h1 m) p hp).norm
  have hY_Lp : ∀ m p, p ≠ ⊤ → MemLp (Y m) p P := fun m p hp ↦ (memLp_coord v (.hBS m) p hp).norm
  have hXY_Lp : ∀ m : Fin M, MemLp (fun ω ↦ Real.sqrt alpha * (X m ω * Y m ω)) 2 P := fun m ↦
    (memLp_fun_mul_of_forall (hX_Lp m) (hY_Lp m) 2 (by simp)).const_mul _
  have hY2_Lp : ∀ k : Fin M, MemLp (fun ω ↦ Y k ω ^ 2) 2 P :=
    fun k ↦ memLp_pow_of_forall (hY_Lp k) 2 2 (by simp)
  have hA_eq : (fun ω : ChannelOmega M N ↦ rvA alpha (toChannelRealization ω)) =
      fun ω ↦ ∑ m : Fin M, Real.sqrt alpha * (X m ω * Y m ω) := by
    ext ω; rw [rvA_def, Finset.mul_sum]; simp [X, Y]
  have hE_eq : (fun ω : ChannelOmega M N ↦ ∑ k : Fin M, ‖rvE (toChannelRealization ω) k‖ ^ 2) =
      fun ω ↦ ∑ k : Fin M, Y k ω ^ 2 := by
    ext ω; simp [Y]
  rw [hA_eq, hE_eq, covariance_fun_sum_fun_sum hXY_Lp hY2_Lp]
  have hterm : ∀ m k : Fin M,
      cov[fun ω ↦ Real.sqrt alpha * (X m ω * Y m ω), fun ω ↦ Y k ω ^ 2; P] =
        if k = m then
          Real.sqrt alpha *
            (Real.pi * Real.sqrt v.sigmaSqH1 * v.sigmaSqHBS * Real.sqrt v.sigmaSqHBS / 8)
        else 0 := by
    intro m k; rw [covariance_const_mul_left]
    split_ifs with hkm
    · subst hkm
      rw [covariance_eq_sub (memLp_fun_mul_of_forall (hX_Lp k) (hY_Lp k) 2 (by simp)) (hY2_Lp k)]
      have hpt3 : (fun ω ↦ (X k ω * Y k ω) * Y k ω ^ 2) = fun ω ↦ X k ω * Y k ω ^ 3 := by
        ext ω; ring
      have hLawX := hasLaw_coord_channelMeasure M N v (.h1 k)
      have hLawY := hasLaw_coord_channelMeasure M N v (.hBS k)
      have hInd1 : IndepFun (X k) (fun ω ↦ Y k ω ^ 3) P :=
        (indepFun_coord_channelMeasure M N v (by simp)).comp
          continuous_norm.measurable (continuous_norm.measurable.pow_const 3)
      have hInd2 : IndepFun (X k) (Y k) P :=
        (indepFun_coord_channelMeasure M N v (by simp)).comp
          continuous_norm.measurable continuous_norm.measurable
      simp only [Pi.mul_apply]
      rw [hpt3,
        hInd1.integral_fun_mul_eq_mul_integral
          (hX_Lp k 1 (by simp)).aestronglyMeasurable
          (memLp_pow_of_forall (hY_Lp k) 3 1 (by simp)).aestronglyMeasurable,
        hInd2.integral_fun_mul_eq_mul_integral
          (hX_Lp k 1 (by simp)).aestronglyMeasurable (hY_Lp k 1 (by simp)).aestronglyMeasurable,
        integral_norm_of_hasLaw_complexGaussianLaw_eq hLawX v.hH1,
        integral_norm_cube_of_hasLaw_complexGaussianLaw hLawY v.hHBS,
        integral_norm_of_hasLaw_complexGaussianLaw_eq hLawY v.hHBS,
        integral_norm_sq_of_hasLaw_complexGaussianLaw hLawY v.hHBS]
      have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_nonneg
      calc Real.sqrt alpha *
          ((Real.sqrt v.sigmaSqH1 * Real.sqrt Real.pi / 2) *
            (3 * v.sigmaSqHBS * Real.sqrt v.sigmaSqHBS * Real.sqrt Real.pi / 4) -
            (Real.sqrt v.sigmaSqH1 * Real.sqrt Real.pi / 2) *
              (Real.sqrt v.sigmaSqHBS * Real.sqrt Real.pi / 2) * v.sigmaSqHBS)
        _ = Real.sqrt alpha * (Real.sqrt v.sigmaSqH1 * v.sigmaSqHBS * Real.sqrt v.sigmaSqHBS *
              (Real.sqrt Real.pi * Real.sqrt Real.pi) / 8) := by ring
        _ = Real.sqrt alpha *
              (Real.pi * Real.sqrt v.sigmaSqH1 * v.sigmaSqHBS * Real.sqrt v.sigmaSqHBS / 8) := by
            rw [hpi]; ring
    · have hInd : IndepFun (fun ω ↦ X m ω * Y m ω) (fun ω ↦ Y k ω ^ 2) P :=
        indepFun_of_support v {.h1 m, .hBS m} {.hBS k}
          (by rw [Set.disjoint_left]; rintro x (rfl | rfl) h
              · cases h
              · exact hkm (ChannelIndex.hBS.inj h).symm)
          (by fun_prop) (by fun_prop)
          (fun _ _ h ↦ by simp only [X, Y]; rw [h _ (by simp), h _ (by simp)])
          (fun _ _ h ↦ by simp only [Y]; rw [h _ (by simp)])
      rw [hInd.covariance_eq_zero
        (memLp_fun_mul_of_forall (hX_Lp m) (hY_Lp m) 2 (by simp)) (hY2_Lp k), mul_zero]
  simp_rw [hterm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Non-independence of `A` and `∑ m, ‖E_m‖^2` at finite `M > 0` under positive parameters. -/
theorem not_indepFun_rvA_sum_norm_sq_rvE (M N : ℕ) (v : ChannelVariances)
    (hM : 0 < M) {alpha : ℝ} (halpha : 0 < alpha)
    (hH1 : 0 < v.sigmaSqH1) (hHBS : 0 < v.sigmaSqHBS) :
    ¬ IndepFun (fun ω ↦ rvA alpha (toChannelRealization ω))
      (fun ω ↦ ∑ m : Fin M, ‖rvE (toChannelRealization ω) m‖ ^ 2)
      (channelMeasure M N v) := by
  intro hInd
  have hcov0 := hInd.covariance_eq_zero (memLp_rvA M N v alpha 2 (by simp))
    (memLp_sum_norm_sq_rvE M N v 2 (by simp))
  rw [covariance_rvA_sum_norm_sq_rvE M N v alpha] at hcov0
  have hpos : 0 < Real.sqrt alpha * M * Real.pi * Real.sqrt v.sigmaSqH1 * v.sigmaSqHBS *
      Real.sqrt v.sigmaSqHBS / 8 := by positivity
  linarith

private lemma covariance_sum_rayleighProd_sq_sum_sq (M N : ℕ) (v : ChannelVariances) :
    cov[fun ω : ChannelOmega M N ↦ (∑ m : Fin M, ‖ω (.h1 m)‖ * ‖ω (.hBS m)‖) ^ 2,
      fun ω : ChannelOmega M N ↦ ∑ k : Fin M, ‖ω (.hBS k)‖ ^ 2;
      channelMeasure M N v] =
      M * v.sigmaSqH1 * v.sigmaSqHBS ^ 2 * (1 + ((M : ℝ) - 1) * Real.pi ^ 2 / 16) := by
  let P := channelMeasure M N v
  let X : Fin M → ChannelOmega M N → ℝ := fun m ω ↦ ‖ω (.h1 m)‖
  let Y : Fin M → ChannelOmega M N → ℝ := fun m ω ↦ ‖ω (.hBS m)‖
  let SXY : ChannelOmega M N → ℝ := fun ω ↦ ∑ m : Fin M, X m ω * Y m ω
  have hX_Lp : ∀ m p, p ≠ ⊤ → MemLp (X m) p P := fun m p hp ↦ (memLp_coord v (.h1 m) p hp).norm
  have hY_Lp : ∀ m p, p ≠ ⊤ → MemLp (Y m) p P := fun m p hp ↦ (memLp_coord v (.hBS m) p hp).norm
  have hXY_Lp : ∀ m p, p ≠ ⊤ → MemLp (fun ω ↦ X m ω * Y m ω) p P :=
    fun m p hp ↦ memLp_fun_mul_of_forall (hX_Lp m) (hY_Lp m) p hp
  have hSXY_Lp : ∀ p, p ≠ ⊤ → MemLp SXY p P := fun p hp ↦ by
    simpa only [SXY, Finset.sum_fn] using memLp_finsetSum' Finset.univ fun m _ ↦ hXY_Lp m p hp
  have hSXY2_Lp : MemLp (fun ω ↦ SXY ω ^ 2) 2 P := memLp_pow_of_forall hSXY_Lp 2 2 (by simp)
  have hY2_Lp : ∀ k : Fin M, MemLp (fun ω ↦ Y k ω ^ 2) 2 P :=
    fun k ↦ memLp_pow_of_forall (hY_Lp k) 2 2 (by simp)
  change cov[fun ω ↦ SXY ω ^ 2, fun ω ↦ ∑ k : Fin M, Y k ω ^ 2; P] = _
  rw [covariance_fun_sum_right hY2_Lp hSXY2_Lp]
  have hterm : ∀ k : Fin M,
      cov[fun ω ↦ SXY ω ^ 2, fun ω ↦ Y k ω ^ 2; P] =
        v.sigmaSqH1 * v.sigmaSqHBS ^ 2 * (1 + ((M : ℝ) - 1) * Real.pi ^ 2 / 16) := by
    intro k
    let R : ChannelOmega M N → ℝ := fun ω ↦ ∑ m ∈ Finset.univ.erase k, X m ω * Y m ω
    have hR_Lp : ∀ p, p ≠ ⊤ → MemLp R p P := fun p hp ↦ by
      simpa only [R, Finset.sum_fn] using
        memLp_finsetSum' (Finset.univ.erase k) fun m _ ↦ hXY_Lp m p hp
    have hsplit : (fun ω ↦ SXY ω ^ 2) =
        ((fun ω ↦ X k ω ^ 2 * Y k ω ^ 2) + fun ω ↦ 2 * (X k ω * R ω * Y k ω)) +
          fun ω ↦ R ω ^ 2 := by
      ext ω; have hs : SXY ω = X k ω * Y k ω + R ω := by simp [SXY, R]
      rw [hs]; simp only [Pi.add_apply]; ring
    have h1_Lp : MemLp (fun ω ↦ X k ω ^ 2 * Y k ω ^ 2) 2 P :=
      memLp_fun_mul_of_forall (memLp_pow_of_forall (hX_Lp k) 2)
        (memLp_pow_of_forall (hY_Lp k) 2) 2 (by simp)
    have h2_Lp : MemLp (fun ω ↦ 2 * (X k ω * R ω * Y k ω)) 2 P :=
      (memLp_fun_mul_of_forall
        (memLp_fun_mul_of_forall (hX_Lp k) hR_Lp) (hY_Lp k) 2 (by simp)).const_mul 2
    have hR2_Lp : MemLp (fun ω ↦ R ω ^ 2) 2 P := memLp_pow_of_forall hR_Lp 2 2 (by simp)
    rw [hsplit, covariance_add_left (h1_Lp.add h2_Lp) hR2_Lp (hY2_Lp k),
      covariance_add_left h1_Lp h2_Lp (hY2_Lp k)]
    let S : Set (ChannelIndex M N) := {idx | ∃ m ≠ k, idx = .h1 m ∨ idx = .hBS m}
    have hR_sup : ∀ ω₁ ω₂, (∀ i ∈ S, ω₁ i = ω₂ i) → R ω₁ = R ω₂ := fun ω₁ ω₂ h ↦ by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
      simp only [X, Y]; rw [h _ ⟨m, hmk, Or.inl rfl⟩, h _ ⟨m, hmk, Or.inr rfl⟩]
    have hCovR2 : cov[fun ω ↦ R ω ^ 2, fun ω ↦ Y k ω ^ 2; P] = 0 := by
      have hdisj : Disjoint S {.hBS k} := by
        rw [Set.disjoint_left]; rintro x ⟨m, hmk, h | h⟩ rfl <;> cases h; exact hmk rfl
      exact (indepFun_of_support v S {.hBS k} hdisj (by fun_prop) (by fun_prop)
        (fun ω₁ ω₂ h ↦ by rw [hR_sup ω₁ ω₂ h])
        (fun ω₁ ω₂ h ↦ by simp only [Y]; rw [h _ (by simp)])).covariance_eq_zero hR2_Lp (hY2_Lp k)
    have hLawX := hasLaw_coord_channelMeasure M N v (.h1 k)
    have hLawY := hasLaw_coord_channelMeasure M N v (.hBS k)
    have hCov1 : cov[fun ω ↦ X k ω ^ 2 * Y k ω ^ 2, fun ω ↦ Y k ω ^ 2; P] =
        v.sigmaSqH1 * v.sigmaSqHBS ^ 2 := by
      rw [covariance_eq_sub h1_Lp (hY2_Lp k)]
      have hpt4 : (fun ω ↦ (X k ω ^ 2 * Y k ω ^ 2) * Y k ω ^ 2) =
          fun ω ↦ X k ω ^ 2 * Y k ω ^ 4 := by ext ω; ring
      have hInd1 : IndepFun (fun ω ↦ X k ω ^ 2) (fun ω ↦ Y k ω ^ 4) P :=
        (indepFun_coord_channelMeasure M N v (by simp)).comp
          (continuous_norm.measurable.pow_const 2) (continuous_norm.measurable.pow_const 4)
      have hInd2 : IndepFun (fun ω ↦ X k ω ^ 2) (fun ω ↦ Y k ω ^ 2) P :=
        (indepFun_coord_channelMeasure M N v (by simp)).comp
          (continuous_norm.measurable.pow_const 2) (continuous_norm.measurable.pow_const 2)
      simp only [Pi.mul_apply]
      rw [hpt4,
        hInd1.integral_fun_mul_eq_mul_integral
          (memLp_pow_of_forall (hX_Lp k) 2 1 (by simp)).aestronglyMeasurable
          (memLp_pow_of_forall (hY_Lp k) 4 1 (by simp)).aestronglyMeasurable,
        hInd2.integral_fun_mul_eq_mul_integral
          (memLp_pow_of_forall (hX_Lp k) 2 1 (by simp)).aestronglyMeasurable
          (hY2_Lp k).aestronglyMeasurable,
        integral_norm_sq_of_hasLaw_complexGaussianLaw hLawX v.hH1,
        integral_norm_pow_four_of_hasLaw_complexGaussianLaw hLawY v.hHBS,
        integral_norm_sq_of_hasLaw_complexGaussianLaw hLawY v.hHBS]
      simp only [ChannelVariances.coordVariance_h1, ChannelVariances.coordVariance_hBS]; ring
    have hCov2 : cov[fun ω ↦ 2 * (X k ω * R ω * Y k ω), fun ω ↦ Y k ω ^ 2; P] =
        v.sigmaSqH1 * v.sigmaSqHBS ^ 2 * (((M : ℝ) - 1) * Real.pi ^ 2 / 16) := by
      rw [covariance_const_mul_left,
        covariance_eq_sub
          (memLp_fun_mul_of_forall (memLp_fun_mul_of_forall (hX_Lp k) hR_Lp) (hY_Lp k) 2 (by simp))
          (hY2_Lp k)]
      have hIndXR : IndepFun (X k) R P :=
        indepFun_of_support v {.h1 k} S
          (by rw [Set.disjoint_left]; rintro x rfl ⟨m, hmk, h | h⟩ <;> cases h; exact hmk rfl)
          (by fun_prop) (by fun_prop) (fun _ _ h ↦ by simp only [X]; rw [h _ (by simp)]) hR_sup
      have hdisjXRY : Disjoint ({.h1 k} ∪ S) {.hBS k} := by
        rw [Set.disjoint_union_left, Set.disjoint_singleton_left, Set.disjoint_left]
        refine ⟨by simp, ?_⟩; rintro x ⟨m, hmk, h | h⟩ rfl <;> cases h; exact hmk rfl
      have hXR_sup : ∀ ω₁ ω₂, (∀ i ∈ ({.h1 k} ∪ S : Set (ChannelIndex M N)), ω₁ i = ω₂ i) →
          X k ω₁ * R ω₁ = X k ω₂ * R ω₂ := fun ω₁ ω₂ h ↦ by
        rw [show X k ω₁ = X k ω₂ by simp only [X]; rw [h _ (Or.inl rfl)],
          hR_sup ω₁ ω₂ fun i hi ↦ h i (Or.inr hi)]
      have hIndXRY3 : IndepFun (fun ω ↦ X k ω * R ω) (fun ω ↦ Y k ω ^ 3) P :=
        indepFun_of_support v ({.h1 k} ∪ S) {.hBS k} hdisjXRY (by fun_prop) (by fun_prop)
          hXR_sup (fun _ _ h ↦ by simp only [Y]; rw [h _ (by simp)])
      have hIndXRY : IndepFun (fun ω ↦ X k ω * R ω) (Y k) P :=
        indepFun_of_support v ({.h1 k} ∪ S) {.hBS k} hdisjXRY (by fun_prop) (by fun_prop)
          hXR_sup (fun _ _ h ↦ by simp only [Y]; rw [h _ (by simp)])
      have hpt3 : (fun ω ↦ (X k ω * R ω * Y k ω) * Y k ω ^ 2) =
          fun ω ↦ (X k ω * R ω) * Y k ω ^ 3 := by ext ω; ring
      have hR_mean : ∫ ω, R ω ∂P =
          ((M : ℝ) - 1) * (Real.pi * Real.sqrt v.sigmaSqH1 * Real.sqrt v.sigmaSqHBS / 4) := by
        have hSXY_mean := (rayleighPair_moments (M := M) (N := N) (K := M)
          v 1 v.sigmaSqH1 v.sigmaSqHBS v.hH1 v.hHBS
          ChannelIndex.h1 ChannelIndex.hBS (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by simp)
          (pairwise_disjoint_pair (fun _ _ h ↦ by cases h; rfl) (fun _ _ h ↦ by cases h; rfl)
            (fun _ _ ↦ by simp))).2.1
        have hk_mean := (rayleighPair_moments (M := M) (N := N) (K := 1)
          v 1 v.sigmaSqH1 v.sigmaSqHBS v.hH1 v.hHBS
          (fun _ : Fin 1 ↦ .h1 k) (fun _ : Fin 1 ↦ .hBS k) (fun _ ↦ rfl) (fun _ ↦ rfl)
          (fun _ ↦ by simp) (fun _ _ h ↦ absurd (Fin.ext (by omega)) h)).2.1
        have hR_sub : R = fun ω ↦ SXY ω - X k ω * Y k ω := by
          ext ω; simp [R, SXY, Finset.sum_erase_eq_sub (Finset.mem_univ k)]
        rw [hR_sub, integral_sub ((hSXY_Lp 1 (by simp)).integrable le_rfl)
          ((hXY_Lp k 1 (by simp)).integrable le_rfl)]
        simp only [one_mul, Nat.cast_one, Fin.sum_univ_one] at hSXY_mean hk_mean
        dsimp only [SXY, X, Y, P]
        rw [hSXY_mean, hk_mean]; ring
      simp only [Pi.mul_apply]
      rw [hpt3,
        hIndXRY3.integral_fun_mul_eq_mul_integral
          (memLp_fun_mul_of_forall (hX_Lp k) hR_Lp 1 (by simp)).aestronglyMeasurable
          (memLp_pow_of_forall (hY_Lp k) 3 1 (by simp)).aestronglyMeasurable,
        hIndXRY.integral_fun_mul_eq_mul_integral
          (memLp_fun_mul_of_forall (hX_Lp k) hR_Lp 1 (by simp)).aestronglyMeasurable
          (hY_Lp k 1 (by simp)).aestronglyMeasurable,
        hIndXR.integral_fun_mul_eq_mul_integral
          (hX_Lp k 1 (by simp)).aestronglyMeasurable (hR_Lp 1 (by simp)).aestronglyMeasurable,
        integral_norm_of_hasLaw_complexGaussianLaw_eq hLawX v.hH1,
        integral_norm_cube_of_hasLaw_complexGaussianLaw hLawY v.hHBS,
        integral_norm_of_hasLaw_complexGaussianLaw_eq hLawY v.hHBS,
        integral_norm_sq_of_hasLaw_complexGaussianLaw hLawY v.hHBS, hR_mean]
      have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
        Real.mul_self_sqrt Real.pi_nonneg
      have hs1 : Real.sqrt v.sigmaSqH1 * Real.sqrt v.sigmaSqH1 = v.sigmaSqH1 :=
        Real.mul_self_sqrt v.hH1
      have hsB : Real.sqrt v.sigmaSqHBS * Real.sqrt v.sigmaSqHBS = v.sigmaSqHBS :=
        Real.mul_self_sqrt v.hHBS
      calc 2 *
          ((Real.sqrt v.sigmaSqH1 * Real.sqrt Real.pi / 2) *
            (((M : ℝ) - 1) * (Real.pi * Real.sqrt v.sigmaSqH1 * Real.sqrt v.sigmaSqHBS / 4)) *
            (3 * v.sigmaSqHBS * Real.sqrt v.sigmaSqHBS * Real.sqrt Real.pi / 4) -
            (Real.sqrt v.sigmaSqH1 * Real.sqrt Real.pi / 2) *
            (((M : ℝ) - 1) * (Real.pi * Real.sqrt v.sigmaSqH1 * Real.sqrt v.sigmaSqHBS / 4)) *
            (Real.sqrt v.sigmaSqHBS * Real.sqrt Real.pi / 2) * v.sigmaSqHBS)
        _ = (Real.sqrt v.sigmaSqH1 * Real.sqrt v.sigmaSqH1) *
              (v.sigmaSqHBS * (Real.sqrt v.sigmaSqHBS * Real.sqrt v.sigmaSqHBS)) *
              (((M : ℝ) - 1) * Real.pi * (Real.sqrt Real.pi * Real.sqrt Real.pi) / 16) := by ring
        _ = v.sigmaSqH1 * v.sigmaSqHBS ^ 2 * (((M : ℝ) - 1) * Real.pi ^ 2 / 16) := by
            rw [hs1, hsB, hpi]; ring
    rw [hCov1, hCov2, hCovR2, add_zero]; ring
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Exact finite-`M` cross-covariance between `‖(A : ℂ) + B‖^2` and `∑ m, ‖E_m‖^2`
(`0 ≤ alpha`). -/
theorem covariance_norm_sq_add_rvAB_sum_norm_sq_rvE (M N : ℕ) (v : ChannelVariances)
    {alpha : ℝ} (halpha : 0 ≤ alpha) :
    cov[fun ω ↦ ‖(rvA alpha (toChannelRealization ω) : ℂ) +
        rvB (toChannelRealization ω)‖ ^ 2,
      fun ω ↦ ∑ m : Fin M, ‖rvE (toChannelRealization ω) m‖ ^ 2;
      channelMeasure M N v] =
      alpha * M * v.sigmaSqH1 * v.sigmaSqHBS ^ 2 *
        (1 + ((M : ℝ) - 1) * Real.pi ^ 2 / 16) := by
  let P := channelMeasure M N v
  let A : ChannelOmega M N → ℝ := fun ω ↦ rvA alpha (toChannelRealization ω)
  let B : ChannelOmega M N → ℂ := fun ω ↦ rvB (toChannelRealization ω)
  let SE : ChannelOmega M N → ℝ := fun ω ↦ ∑ m : Fin M, ‖rvE (toChannelRealization ω) m‖ ^ 2
  have hA_Lp : ∀ p, p ≠ ⊤ → MemLp A p P := memLp_rvA M N v alpha
  have hB_Lp : ∀ p, p ≠ ⊤ → MemLp B p P := memLp_rvB M N v
  have hBre_Lp : ∀ p, p ≠ ⊤ → MemLp (fun ω ↦ (B ω).re) p P :=
    fun p hp ↦ (hB_Lp p hp).continuousLinearMap_comp Complex.reCLM
  have hSE_Lp : MemLp SE 2 P := memLp_sum_norm_sq_rvE M N v 2 (by simp)
  have hA2_Lp : MemLp (fun ω ↦ A ω ^ 2) 2 P := memLp_pow_of_forall hA_Lp 2 2 (by simp)
  have hAB_Lp : MemLp (fun ω ↦ 2 * (A ω * (B ω).re)) 2 P :=
    (memLp_fun_mul_of_forall hA_Lp hBre_Lp 2 (by simp)).const_mul 2
  have hB2_Lp : MemLp (fun ω ↦ ‖B ω‖ ^ 2) 2 P :=
    memLp_pow_of_forall (fun q hq ↦ (hB_Lp q hq).norm) 2 2 (by simp)
  have hnorm : (fun ω ↦ ‖(A ω : ℂ) + B ω‖ ^ 2) =
      ((fun ω ↦ A ω ^ 2) + fun ω ↦ 2 * (A ω * (B ω).re)) + fun ω ↦ ‖B ω‖ ^ 2 := by
    ext ω; rw [Pi.add_apply, Pi.add_apply, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]; ring
  rw [hnorm, covariance_add_left (hA2_Lp.add hAB_Lp) hB2_Lp hSE_Lp,
    covariance_add_left hA2_Lp hAB_Lp hSE_Lp]
  let SB : Set (ChannelIndex M N) := {idx | ∃ n, idx = .g1 n ∨ idx = .g2 n ∨ idx = .gBS n}
  let SA : Set (ChannelIndex M N) := {idx | ∃ m, idx = .h1 m ∨ idx = .hBS m}
  have hdisj : Disjoint SB SA := by
    rw [Set.disjoint_left]; rintro x ⟨n, rfl | rfl | rfl⟩ ⟨m, h | h⟩ <;> cases h
  have hB_meas : Measurable B := by
    simp only [B, rvB_def, passiveCascadeSum_def, coherentPassiveBeta_def,
      toChannelRealization_g1, toChannelRealization_g2, toChannelRealization_gBS]; fun_prop
  have hASE_meas : Measurable (fun ω ↦ (A ω, SE ω)) := by
    simp only [A, SE, rvA_def, rvE_def, coherentActiveTheta_def, toChannelRealization_h1,
      toChannelRealization_hBS]; fun_prop
  have hIndB_ASE : IndepFun B (fun ω ↦ (A ω, SE ω)) P :=
    indepFun_of_support v SB SA hdisj hB_meas hASE_meas
      (fun ω₁ ω₂ h ↦ by
        simp only [B, rvB_def, passiveCascadeSum_def, coherentPassiveBeta_def,
          toChannelRealization_g1, toChannelRealization_g2, toChannelRealization_gBS]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [h _ ⟨n, Or.inl rfl⟩, h _ ⟨n, Or.inr (Or.inl rfl)⟩, h _ ⟨n, Or.inr (Or.inr rfl)⟩])
      (fun ω₁ ω₂ h ↦ by
        simp only [A, SE, rvA_def, rvE_def, coherentActiveTheta_def, toChannelRealization_h1,
          toChannelRealization_hBS]
        congr 1
        · congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [h _ ⟨m, Or.inl rfl⟩, h _ ⟨m, Or.inr rfl⟩]
        · refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [h _ ⟨m, Or.inl rfl⟩, h _ ⟨m, Or.inr rfl⟩])
  have hCovB2 : cov[fun ω ↦ ‖B ω‖ ^ 2, SE; P] = 0 :=
    (hIndB_ASE.comp (continuous_norm.measurable.pow_const 2) measurable_snd).covariance_eq_zero
      hB2_Lp hSE_Lp
  have hCovAB : cov[fun ω ↦ 2 * (A ω * (B ω).re), SE; P] = 0 := by
    rw [covariance_const_mul_left,
      covariance_eq_sub (memLp_fun_mul_of_forall hA_Lp hBre_Lp 2 (by simp)) hSE_Lp]
    have hInd1 : IndepFun (fun ω ↦ (B ω).re) (fun ω ↦ A ω * SE ω) P :=
      hIndB_ASE.comp Complex.continuous_re.measurable (measurable_fst.mul measurable_snd)
    have hInd2 : IndepFun A (fun ω ↦ (B ω).re) P :=
      (hIndB_ASE.comp Complex.continuous_re.measurable measurable_fst).symm
    have hMeanBre : ∫ ω, (B ω).re ∂P = 0 := by
      have h := Complex.reCLM.integral_comp_comm ((hB_Lp 1 (by simp)).integrable le_rfl)
      dsimp only [B] at h; rw [integral_rvB, map_zero] at h; exact h
    have hpt : (fun ω ↦ (A ω * (B ω).re) * SE ω) = fun ω ↦ (B ω).re * (A ω * SE ω) := by
      ext ω; ring
    have hASE_aesm : AEStronglyMeasurable (fun ω ↦ A ω * SE ω) P :=
      ((hA_Lp 2 (by simp)).integrable_mul hSE_Lp).aestronglyMeasurable
    simp only [Pi.mul_apply]
    rw [hpt,
      hInd1.integral_fun_mul_eq_mul_integral (hBre_Lp 1 (by simp)).aestronglyMeasurable hASE_aesm,
      hInd2.integral_fun_mul_eq_mul_integral (hA_Lp 1 (by simp)).aestronglyMeasurable
        (hBre_Lp 1 (by simp)).aestronglyMeasurable,
      hMeanBre]; ring
  have hCovA2 : cov[fun ω ↦ A ω ^ 2, SE; P] =
      alpha * M * v.sigmaSqH1 * v.sigmaSqHBS ^ 2 * (1 + ((M : ℝ) - 1) * Real.pi ^ 2 / 16) := by
    have hA2_eq : (fun ω ↦ A ω ^ 2) =
        fun ω ↦ alpha * (∑ m : Fin M, ‖ω (.h1 m)‖ * ‖ω (.hBS m)‖) ^ 2 := by
      ext ω; simp only [A, rvA_def, mul_pow, Real.sq_sqrt halpha, toChannelRealization_h1,
        toChannelRealization_hBS]
    have hSE_eq : SE = fun ω ↦ ∑ m : Fin M, ‖ω (.hBS m)‖ ^ 2 := by
      ext ω; simp [SE, norm_rvE_eq_norm_hBS]
    rw [hA2_eq, hSE_eq, covariance_const_mul_left,
      covariance_sum_rayleighProd_sq_sum_sq M N v]; ring
  rw [hCovA2, hCovAB, hCovB2, add_zero, add_zero]

/-- Non-independence of `‖(A : ℂ) + B‖^2` and `∑ m, ‖E_m‖^2` at finite `M > 0`. -/
theorem not_indepFun_norm_sq_add_rvAB_sum_norm_sq_rvE (M N : ℕ) (v : ChannelVariances)
    (hM : 0 < M) {alpha : ℝ} (halpha : 0 < alpha)
    (hH1 : 0 < v.sigmaSqH1) (hHBS : 0 < v.sigmaSqHBS) :
    ¬ IndepFun
      (fun ω ↦ ‖(rvA alpha (toChannelRealization ω) : ℂ) +
        rvB (toChannelRealization ω)‖ ^ 2)
      (fun ω ↦ ∑ m : Fin M, ‖rvE (toChannelRealization ω) m‖ ^ 2)
      (channelMeasure M N v) := by
  intro hInd
  have hAB2_Lp : MemLp (fun ω : ChannelOmega M N ↦
      ‖(rvA alpha (toChannelRealization ω) : ℂ) + rvB (toChannelRealization ω)‖ ^ 2) 2
      (channelMeasure M N v) :=
    memLp_pow_of_forall (fun q hq ↦
      (memLp_ofReal (memLp_rvA M N v alpha q hq)).add (memLp_rvB M N v q hq) |>.norm) 2 2 (by simp)
  have hcov0 := hInd.covariance_eq_zero hAB2_Lp (memLp_sum_norm_sq_rvE M N v 2 (by simp))
  rw [covariance_norm_sq_add_rvAB_sum_norm_sq_rvE M N v halpha.le] at hcov0
  have hM1 : (0 : ℝ) ≤ (M : ℝ) - 1 := by have : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM; linarith
  have hfac : 0 < 1 + ((M : ℝ) - 1) * Real.pi ^ 2 / 16 := by positivity
  have hpos : 0 < alpha * M * v.sigmaSqH1 * v.sigmaSqHBS ^ 2 *
      (1 + ((M : ℝ) - 1) * Real.pi ^ 2 / 16) := by positivity
  linarith

/-- Exact finite-`M` cross-covariance between `A^2` and `‖C‖^2` (`0 ≤ alpha`). -/
theorem covariance_rvA_sq_norm_sq_rvC (M N : ℕ) (v : ChannelVariances)
    {alpha : ℝ} (halpha : 0 ≤ alpha) :
    cov[fun ω ↦ rvA alpha (toChannelRealization ω) ^ 2,
      fun ω ↦ ‖rvC alpha (toChannelRealization ω)‖ ^ 2;
      channelMeasure M N v] =
      alpha ^ 2 * M * v.sigmaSqH1 * v.sigmaSqH2 * v.sigmaSqHBS ^ 2 *
        (1 + ((M : ℝ) - 1) * Real.pi ^ 2 / 16) := by
  let P := channelMeasure M N v
  let A : ChannelOmega M N → ℝ := fun ω ↦ rvA alpha (toChannelRealization ω)
  let C : ChannelOmega M N → ℂ := fun ω ↦ rvC alpha (toChannelRealization ω)
  let Z : Fin M → ChannelOmega M N → ℂ :=
    fun k ω ↦ (Real.sqrt alpha : ℂ) * (coherentActiveTheta (toChannelRealization ω) k * ω (.hBS k))
  let SYY : ChannelOmega M N → ℝ := fun ω ↦ ∑ k : Fin M, ‖ω (.hBS k)‖ ^ 2
  have hA_Lp : ∀ p, p ≠ ⊤ → MemLp A p P := memLp_rvA M N v alpha
  have hC_Lp : ∀ p, p ≠ ⊤ → MemLp C p P := memLp_rvC M N v alpha
  have hA2_Lp : ∀ p, p ≠ ⊤ → MemLp (fun ω ↦ A ω ^ 2) p P := memLp_pow_of_forall hA_Lp 2
  have hC2_Lp : MemLp (fun ω ↦ ‖C ω‖ ^ 2) 2 P :=
    memLp_pow_of_forall (fun q hq ↦ (hC_Lp q hq).norm) 2 2 (by simp)
  have hSYY_Lp : MemLp SYY 2 P := by
    have hpt : SYY = ∑ k : Fin M, fun ω : ChannelOmega M N ↦ ‖ω (.hBS k)‖ ^ 2 := by
      ext ω; simp [SYY]
    rw [hpt]; exact memLp_finsetSum' Finset.univ fun k _ ↦ memLp_norm_hBS_sq v k 2 (by simp)
  have hZ_Lp : ∀ k p, p ≠ ⊤ → MemLp (Z k) p P := fun k p hp ↦
    (memLp_of_hasLaw_complexGaussianLaw (hasLaw_rvE M N v k) p hp).const_mul _
  have hProd_eq : ∫ ω, A ω ^ 2 * ‖C ω‖ ^ 2 ∂P = alpha * v.sigmaSqH2 * ∫ ω, A ω ^ 2 * SYY ω ∂P := by
    let term : Fin M → Fin M → ChannelOmega M N → ℂ := fun k₁ k₂ ω ↦
      ω (.h2 k₁) * (starRingEnd ℂ (ω (.h2 k₂)) *
        (((A ω ^ 2 : ℝ) : ℂ) * (Z k₁ ω * starRingEnd ℂ (Z k₂ ω))))
    have hpt : (fun ω ↦ ((A ω ^ 2 * ‖C ω‖ ^ 2 : ℝ) : ℂ)) =
        fun ω ↦ ∑ k₁ : Fin M, ∑ k₂ : Fin M, term k₁ k₂ ω := by
      ext ω
      have hnormC : ((‖C ω‖ ^ 2 : ℝ) : ℂ) = C ω * starRingEnd ℂ (C ω) := by
        rw [Complex.mul_conj', Complex.ofReal_pow]
      have hC_sum : C ω = ∑ k : Fin M, ω (.h2 k) * Z k ω := by
        dsimp only [C]; rw [rvC_def, activeCascadeSum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp only [Z, toChannelRealization_h2, toChannelRealization_hBS]; ring
      rw [Complex.ofReal_mul, hnormC, hC_sum, map_sum, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      simp only [term, map_mul]; ring
    have hrest_Lp : ∀ k₁ k₂ p, p ≠ ⊤ →
        MemLp (fun ω ↦ starRingEnd ℂ (ω (.h2 k₂)) *
          (((A ω ^ 2 : ℝ) : ℂ) * (Z k₁ ω * starRingEnd ℂ (Z k₂ ω)))) p P :=
      fun k₁ k₂ ↦ memLp_fun_mul_of_forall (fun q hq ↦ memLp_conj (memLp_coord v (.h2 k₂) q hq))
        (memLp_fun_mul_of_forall (fun q hq ↦ memLp_ofReal (hA2_Lp q hq))
          (memLp_fun_mul_of_forall (hZ_Lp k₁) (fun q hq ↦ memLp_conj (hZ_Lp k₂ q hq))))
    have hint_term : ∀ k₁ k₂ : Fin M, Integrable (term k₁ k₂) P := fun k₁ k₂ ↦
      (memLp_coord v (.h2 k₁) 2 (by simp)).integrable_mul (hrest_Lp k₁ k₂ 2 (by simp))
    have hA_meas : Measurable A := by
      simp only [A, rvA_def, toChannelRealization_h1, toChannelRealization_hBS]; fun_prop
    have hZ_meas : ∀ k, Measurable (Z k) := fun k ↦ by
      simp only [Z, coherentActiveTheta_def, toChannelRealization_h1, toChannelRealization_hBS]
      fun_prop
    have hcomplex : ∫ ω, ((A ω ^ 2 * ‖C ω‖ ^ 2 : ℝ) : ℂ) ∂P =
        ((alpha * v.sigmaSqH2 * ∫ ω, A ω ^ 2 * SYY ω ∂P : ℝ) : ℂ) := by
      rw [hpt, integral_finsetSum _ fun k₁ _ ↦
        integrable_finsetSum _ fun k₂ _ ↦ hint_term k₁ k₂]
      simp_rw [integral_finsetSum _ fun k₂ _ ↦ hint_term _ k₂]
      have hrow : ∀ k₁ : Fin M,
          (∑ k₂ : Fin M, ∫ ω, term k₁ k₂ ω ∂P) =
            ((alpha * v.sigmaSqH2 * ∫ ω, A ω ^ 2 * ‖ω (.hBS k₁)‖ ^ 2 ∂P : ℝ) : ℂ) := by
        intro k₁; rw [Finset.sum_eq_single k₁]
        · have hpt1 : term k₁ k₁ =
              fun ω ↦ ((‖ω (.h2 k₁)‖ ^ 2 * (alpha * (A ω ^ 2 * ‖ω (.hBS k₁)‖ ^ 2)) : ℝ) : ℂ) := by
            ext ω; dsimp only [term]
            have h1 : ω (.h2 k₁) * starRingEnd ℂ (ω (.h2 k₁)) = ((‖ω (.h2 k₁)‖ : ℂ) ^ 2) :=
              Complex.mul_conj' _
            have h2 : Z k₁ ω * starRingEnd ℂ (Z k₁ ω) =
                (alpha : ℂ) * ((‖ω (.hBS k₁)‖ : ℂ) ^ 2) := by
              dsimp only [Z]
              rw [Complex.mul_conj', norm_mul, norm_mul,
                coherentActiveTheta_def, norm_coherentPhase, one_mul, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg alpha),
                ← Complex.ofReal_pow, mul_pow, Real.sq_sqrt halpha, Complex.ofReal_mul,
                Complex.ofReal_pow]
            calc ω (.h2 k₁) * (starRingEnd ℂ (ω (.h2 k₁)) *
                  (((A ω ^ 2 : ℝ) : ℂ) * (Z k₁ ω * starRingEnd ℂ (Z k₁ ω))))
              _ = (ω (.h2 k₁) * starRingEnd ℂ (ω (.h2 k₁))) *
                    (((A ω ^ 2 : ℝ) : ℂ) * (Z k₁ ω * starRingEnd ℂ (Z k₁ ω))) := by ring
              _ = ((‖ω (.h2 k₁)‖ : ℂ) ^ 2) *
                    (((A ω ^ 2 : ℝ) : ℂ) * ((alpha : ℂ) * ((‖ω (.hBS k₁)‖ : ℂ) ^ 2))) := by
                  rw [h1, h2]
              _ = ((‖ω (.h2 k₁)‖ ^ 2 * (alpha * (A ω ^ 2 * ‖ω (.hBS k₁)‖ ^ 2)) : ℝ) : ℂ) := by
                  push_cast; ring
          let SA : Set (ChannelIndex M N) := {idx | ∃ m, idx = .h1 m ∨ idx = .hBS m}
          have hdisj : Disjoint ({.h2 k₁} : Set (ChannelIndex M N)) SA := by
            rw [Set.disjoint_left]; rintro x rfl ⟨m, h | h⟩ <;> cases h
          have hInd : IndepFun (fun ω ↦ ‖ω (.h2 k₁)‖ ^ 2)
              (fun ω ↦ alpha * (A ω ^ 2 * ‖ω (.hBS k₁)‖ ^ 2)) P :=
            indepFun_of_support v {.h2 k₁} SA hdisj (by fun_prop) (by fun_prop)
              (fun _ _ h ↦ by rw [h _ (by simp)])
              (fun ω₁ ω₂ h ↦ by
                have hA : A ω₁ = A ω₂ := by
                  simp only [A, rvA_def, toChannelRealization_h1, toChannelRealization_hBS]
                  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
                  rw [h _ ⟨m, Or.inl rfl⟩, h _ ⟨m, Or.inr rfl⟩]
                rw [hA, h _ ⟨k₁, Or.inr rfl⟩])
          have hrest_aesm :
              AEStronglyMeasurable (fun ω ↦ alpha * (A ω ^ 2 * ‖ω (.hBS k₁)‖ ^ 2)) P :=
            ((memLp_fun_mul_of_forall hA2_Lp (memLp_norm_hBS_sq v k₁) 1 (by simp)).const_mul
              alpha).aestronglyMeasurable
          rw [hpt1, integral_complex_ofReal,
            hInd.integral_fun_mul_eq_mul_integral
              (memLp_pow_of_forall (fun q hq ↦ (memLp_coord v (.h2 k₁) q hq).norm) 2 1
                (by simp)).aestronglyMeasurable hrest_aesm,
            integral_norm_sq_of_hasLaw_complexGaussianLaw
              (hasLaw_coord_channelMeasure M N v (.h2 k₁)) v.hH2,
            integral_const_mul]
          change ((v.sigmaSqH2 * (alpha * ∫ ω, A ω ^ 2 * ‖ω (.hBS k₁)‖ ^ 2 ∂P) : ℝ) : ℂ) = _
          push_cast; ring
        · intro k₂ _ hne
          let T : Set (ChannelIndex M N) :=
            {idx | idx = .h2 k₂ ∨ ∃ m, idx = .h1 m ∨ idx = .hBS m}
          have hdisj : Disjoint ({.h2 k₁} : Set (ChannelIndex M N)) T := by
            rw [Set.disjoint_left]; rintro x rfl (h | ⟨m, h | h⟩)
            · exact hne (ChannelIndex.h2.inj h).symm
            · cases h
            · cases h
          have hInd : IndepFun (fun ω ↦ ω (.h2 k₁))
              (fun ω ↦ starRingEnd ℂ (ω (.h2 k₂)) *
                (((A ω ^ 2 : ℝ) : ℂ) * (Z k₁ ω * starRingEnd ℂ (Z k₂ ω)))) P :=
            indepFun_of_support v {.h2 k₁} T hdisj (by fun_prop) (by fun_prop)
              (fun _ _ h ↦ h _ (by simp))
              (fun ω₁ ω₂ h ↦ by
                have hA : A ω₁ = A ω₂ := by
                  simp only [A, rvA_def, toChannelRealization_h1, toChannelRealization_hBS]
                  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
                  rw [h _ (Or.inr ⟨m, Or.inl rfl⟩), h _ (Or.inr ⟨m, Or.inr rfl⟩)]
                have hZ : ∀ k, Z k ω₁ = Z k ω₂ := fun k ↦ by
                  simp only [Z, coherentActiveTheta_def, toChannelRealization_h1,
                    toChannelRealization_hBS]
                  rw [h _ (Or.inr ⟨k, Or.inl rfl⟩), h _ (Or.inr ⟨k, Or.inr rfl⟩)]
                rw [h _ (Or.inl rfl), hA, hZ k₁, hZ k₂])
          rw [hInd.integral_fun_mul_eq_mul_integral
            (memLp_coord v (.h2 k₁) 1 (by simp)).aestronglyMeasurable
            (hrest_Lp k₁ k₂ 1 (by simp)).aestronglyMeasurable,
            integral_of_hasLaw_complexGaussianLaw (hasLaw_coord_channelMeasure M N v (.h2 k₁)),
            zero_mul]
        · simp
      have hsum_row :
          (∑ k₁ : Fin M, ∑ k₂ : Fin M, ∫ ω, term k₁ k₂ ω ∂P) =
            ∑ k₁ : Fin M,
              ((alpha * v.sigmaSqH2 * ∫ ω, A ω ^ 2 * ‖ω (.hBS k₁)‖ ^ 2 ∂P : ℝ) : ℂ) :=
        Finset.sum_congr rfl fun k₁ _ ↦ hrow k₁
      rw [hsum_row, ← Complex.ofReal_sum]
      congr 1
      have hSYY_eq : (fun ω ↦ A ω ^ 2 * SYY ω) =
          fun ω ↦ ∑ k₁ : Fin M, A ω ^ 2 * ‖ω (.hBS k₁)‖ ^ 2 := by
        ext ω; simp [SYY, Finset.mul_sum]
      rw [← Finset.mul_sum, hSYY_eq]
      congr 1
      exact (integral_finsetSum _ fun k₁ _ ↦
        (hA2_Lp 2 (by simp)).integrable_mul (memLp_norm_hBS_sq v k₁ 2 (by simp))).symm
    have hre := congrArg Complex.re hcomplex
    rw [integral_complex_ofReal] at hre; simpa using hre
  have hSYY_mean : ∫ ω, SYY ω ∂P = M * v.sigmaSqHBS := by
    have hpt : SYY = fun ω ↦ ∑ m : Fin M, ‖rvE (toChannelRealization ω) m‖ ^ 2 := by
      ext ω; simp [SYY, norm_rvE_eq_norm_hBS]
    rw [hpt, integral_sum_norm_sq_rvE]
  rw [covariance_eq_sub (hA2_Lp 2 (by simp)) hC2_Lp]
  change ∫ ω, A ω ^ 2 * ‖C ω‖ ^ 2 ∂P - (∫ ω, A ω ^ 2 ∂P) * ∫ ω, ‖C ω‖ ^ 2 ∂P = _
  rw [hProd_eq, integral_norm_sq_rvC M N v halpha]
  have hcov_eq : ∫ ω, A ω ^ 2 * SYY ω ∂P - (∫ ω, A ω ^ 2 ∂P) * (∫ ω, SYY ω ∂P) =
      cov[fun ω ↦ A ω ^ 2, SYY; P] :=
    (covariance_eq_sub (hA2_Lp 2 (by simp)) hSYY_Lp).symm
  have hA2_eq : (fun ω ↦ A ω ^ 2) =
      fun ω ↦ alpha * (∑ m : Fin M, ‖ω (.h1 m)‖ * ‖ω (.hBS m)‖) ^ 2 := by
    ext ω; simp only [A, rvA_def, mul_pow, Real.sq_sqrt halpha, toChannelRealization_h1,
      toChannelRealization_hBS]
  calc alpha * v.sigmaSqH2 * ∫ ω, A ω ^ 2 * SYY ω ∂P -
      (∫ ω, A ω ^ 2 ∂P) * (alpha * M * v.sigmaSqH2 * v.sigmaSqHBS)
    _ = alpha * v.sigmaSqH2 * (∫ ω, A ω ^ 2 * SYY ω ∂P - (∫ ω, A ω ^ 2 ∂P) * (∫ ω, SYY ω ∂P)) := by
        rw [hSYY_mean]; ring
    _ = alpha * v.sigmaSqH2 * cov[fun ω ↦ A ω ^ 2, SYY; P] := by rw [hcov_eq]
    _ = alpha ^ 2 * v.sigmaSqH2 *
          cov[fun ω ↦ (∑ m : Fin M, ‖ω (.h1 m)‖ * ‖ω (.hBS m)‖) ^ 2, SYY; P] := by
        rw [hA2_eq, covariance_const_mul_left]; ring
    _ = alpha ^ 2 * M * v.sigmaSqH1 * v.sigmaSqH2 * v.sigmaSqHBS ^ 2 *
          (1 + ((M : ℝ) - 1) * Real.pi ^ 2 / 16) := by
        rw [covariance_sum_rayleighProd_sq_sum_sq M N v]; ring

/-- Non-independence of `A` and `C` at finite `M > 0` under positive parameters. -/
theorem not_indepFun_rvA_rvC (M N : ℕ) (v : ChannelVariances)
    (hM : 0 < M) {alpha : ℝ} (halpha : 0 < alpha)
    (hH1 : 0 < v.sigmaSqH1) (hH2 : 0 < v.sigmaSqH2) (hHBS : 0 < v.sigmaSqHBS) :
    ¬ IndepFun (fun ω ↦ rvA alpha (toChannelRealization ω))
      (fun ω ↦ rvC alpha (toChannelRealization ω))
      (channelMeasure M N v) := by
  intro hInd
  have hInd2 : IndepFun (fun ω ↦ rvA alpha (toChannelRealization ω) ^ 2)
      (fun ω ↦ ‖rvC alpha (toChannelRealization ω)‖ ^ 2) (channelMeasure M N v) :=
    hInd.comp (measurable_id.pow_const 2) (continuous_norm.measurable.pow_const 2)
  have hcov0 := hInd2.covariance_eq_zero
    (memLp_pow_of_forall (memLp_rvA M N v alpha) 2 2 (by simp))
    (memLp_pow_of_forall (fun q hq ↦ (memLp_rvC M N v alpha q hq).norm) 2 2 (by simp))
  rw [covariance_rvA_sq_norm_sq_rvC M N v halpha.le] at hcov0
  have hM1 : (0 : ℝ) ≤ (M : ℝ) - 1 := by have : (1 : ℝ) ≤ M := Nat.one_le_cast.mpr hM; linarith
  have hfac : 0 < 1 + ((M : ℝ) - 1) * Real.pi ^ 2 / 16 := by positivity
  have hpos : 0 < alpha ^ 2 * M * v.sigmaSqH1 * v.sigmaSqH2 * v.sigmaSqHBS ^ 2 *
      (1 + ((M : ℝ) - 1) * Real.pi ^ 2 / 16) := by positivity
  linarith


end

end

end Papers.arxiv_2208_03582
