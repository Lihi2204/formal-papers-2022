module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad A. Khasawneh, Mohammed F. Daqaq,
   "Response Behavior of Bi-stable Point Wave Energy Absorbers under Harmonic Wave Excitations",
   arXiv:2202.00351, https://arxiv.org/abs/2202.00351. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00351.RadiationIntegral

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Multiple-Scales Perturbation Analysis of the Bi-Stable Point Wave Energy Absorber

This module formalizes the multiple-scales perturbation derivation from Khasawneh and Daqaq,
*Response Behavior of Bi-stable Point Wave Energy Absorbers under Harmonic Wave Excitations*
(`arXiv:2202.00351`), under standard Lean axioms.

## Main declarations

- `msD0`, `msD1`, `msD2`, `hasDerivAt_multiScale`, `hasDerivAt_multiScale_second`: first- and
  second-order chain rules along `t ↦ (t, ε t, ε² t)`, with Schwarz symmetry.
- `intraGamma0`, `intraGamma1`, `intraZ0`, `intraV0`, `intraZ1`, `intraV1`,
  `intra_order2_nonlinear_harmonics`, `intraSecularResidual`, `intraDampingCoeff`,
  `intraDetuningCoeff`, `intraNonlinCoeff`, `intraAmpRHS`, `intraPhaseRHS`,
  `intra_secular_eq_zero_iff_modulation`, `intraNonlinCoeff_shifted_eq`,
  `intra_steady_state_frc`, `exists_phase_intra_steady_state`: intra-well perturbation expansions,
  radiation convolution integration, polar modulation equivalence, softening identity, and FRC.
- `interwell_freq_splitting`, `interGamma2`, `interY0`, `interV0`, `interY1`, `interY2`,
  `inter_order1_backbone_iff`, `inter_order2_cubic_harmonics`, `interSecularResidual`,
  `interAmpRHS`, `interPhaseRHS`, `inter_secular_eq_zero_iff_modulation`,
  `inter_steady_state_frc`, `exists_phase_inter_steady_state`: inter-well frequency splitting,
  fifth-harmonic perturbation expansion, polar modulation equivalence, and FRC.
-/

public section

namespace Papers.arxiv_2202_00351

/-! ### Multi-scale partial derivative operators and chain rule -/

/-- Partial derivative with respect to the fast time scale `T₀`. -/
noncomputable def msD0 (F : ℝ → ℝ → ℝ → ℝ) (T₀ T₁ T₂ : ℝ) : ℝ :=
  deriv (fun s ↦ F s T₁ T₂) T₀

/-- Definitional unfolding of `msD0`. -/
theorem msD0_def (F : ℝ → ℝ → ℝ → ℝ) (T₀ T₁ T₂ : ℝ) :
    msD0 F T₀ T₁ T₂ = deriv (fun s ↦ F s T₁ T₂) T₀ := by rfl

/-- Evaluation of `msD0`. -/
@[simp, grind =]
theorem msD0_apply (F : ℝ → ℝ → ℝ → ℝ) (T₀ T₁ T₂ : ℝ) :
    msD0 F T₀ T₁ T₂ = deriv (fun s ↦ F s T₁ T₂) T₀ := by rfl

/-- Partial derivative with respect to the intermediate time scale `T₁`. -/
noncomputable def msD1 (F : ℝ → ℝ → ℝ → ℝ) (T₀ T₁ T₂ : ℝ) : ℝ :=
  deriv (fun s ↦ F T₀ s T₂) T₁

/-- Definitional unfolding of `msD1`. -/
theorem msD1_def (F : ℝ → ℝ → ℝ → ℝ) (T₀ T₁ T₂ : ℝ) :
    msD1 F T₀ T₁ T₂ = deriv (fun s ↦ F T₀ s T₂) T₁ := by rfl

/-- Evaluation of `msD1`. -/
@[simp, grind =]
theorem msD1_apply (F : ℝ → ℝ → ℝ → ℝ) (T₀ T₁ T₂ : ℝ) :
    msD1 F T₀ T₁ T₂ = deriv (fun s ↦ F T₀ s T₂) T₁ := by rfl

/-- Partial derivative with respect to the slow time scale `T₂`. -/
noncomputable def msD2 (F : ℝ → ℝ → ℝ → ℝ) (T₀ T₁ T₂ : ℝ) : ℝ :=
  deriv (fun s ↦ F T₀ T₁ s) T₂

/-- Definitional unfolding of `msD2`. -/
theorem msD2_def (F : ℝ → ℝ → ℝ → ℝ) (T₀ T₁ T₂ : ℝ) :
    msD2 F T₀ T₁ T₂ = deriv (fun s ↦ F T₀ T₁ s) T₂ := by rfl

/-- Evaluation of `msD2`. -/
@[simp, grind =]
theorem msD2_apply (F : ℝ → ℝ → ℝ → ℝ) (T₀ T₁ T₂ : ℝ) :
    msD2 F T₀ T₁ T₂ = deriv (fun s ↦ F T₀ T₁ s) T₂ := by rfl

private lemma msAxis (T₀ T₁ T₂ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s, T₁, T₂)) (1, 0, 0) T₀ ∧
      HasDerivAt (fun s : ℝ ↦ (T₀, s, T₂)) (0, 1, 0) T₁ ∧
      HasDerivAt (fun s : ℝ ↦ (T₀, T₁, s)) (0, 0, 1) T₂ :=
  ⟨(hasDerivAt_id T₀).prodMk ((hasDerivAt_const T₀ T₁).prodMk (hasDerivAt_const T₀ T₂)),
   (hasDerivAt_const T₁ T₀).prodMk ((hasDerivAt_id T₁).prodMk (hasDerivAt_const T₁ T₂)),
   (hasDerivAt_const T₂ T₀).prodMk ((hasDerivAt_const T₂ T₁).prodMk (hasDerivAt_id T₂))⟩

private lemma msD0_eq_fderiv {F : ℝ → ℝ → ℝ → ℝ} {f' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ} {T₀ T₁ T₂ : ℝ}
    (hF : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) f' (T₀, T₁, T₂)) :
    msD0 F T₀ T₁ T₂ = f' (1, 0, 0) := by
  rw [msD0_def]
  exact (hF.comp_hasDerivAt T₀ (msAxis T₀ T₁ T₂).1).deriv

private lemma msD1_eq_fderiv {F : ℝ → ℝ → ℝ → ℝ} {f' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ} {T₀ T₁ T₂ : ℝ}
    (hF : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) f' (T₀, T₁, T₂)) :
    msD1 F T₀ T₁ T₂ = f' (0, 1, 0) := by
  rw [msD1_def]
  exact (hF.comp_hasDerivAt T₁ (msAxis T₀ T₁ T₂).2.1).deriv

private lemma msD2_eq_fderiv {F : ℝ → ℝ → ℝ → ℝ} {f' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ} {T₀ T₁ T₂ : ℝ}
    (hF : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) f' (T₀, T₁, T₂)) :
    msD2 F T₀ T₁ T₂ = f' (0, 0, 1) := by
  rw [msD2_def]
  exact (hF.comp_hasDerivAt T₂ (msAxis T₀ T₁ T₂).2.2).deriv

private lemma hasDerivAt_msCurve (ε t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s, ε * s, ε ^ 2 * s)) (1, ε, ε ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ ε * s) ε t := by simpa using (hasDerivAt_id t).const_mul ε
  have h2 : HasDerivAt (fun s : ℝ ↦ ε ^ 2 * s) (ε ^ 2) t := by
    simpa using (hasDerivAt_id t).const_mul (ε ^ 2)
  exact (hasDerivAt_id t).prodMk (h1.prodMk h2)

/-- First-order multiple-scales chain rule along `s ↦ (s, ε s, ε² s)`. -/
theorem hasDerivAt_multiScale {F : ℝ → ℝ → ℝ → ℝ} {f' : (ℝ × ℝ × ℝ) →L[ℝ] ℝ} (ε t : ℝ)
    (hF : HasFDerivAt (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) f' (t, ε * t, ε ^ 2 * t)) :
    HasDerivAt (fun s : ℝ ↦ F s (ε * s) (ε ^ 2 * s))
      (msD0 F t (ε * t) (ε ^ 2 * t) + ε * msD1 F t (ε * t) (ε ^ 2 * t) +
        ε ^ 2 * msD2 F t (ε * t) (ε ^ 2 * t)) t := by
  refine (hF.comp_hasDerivAt t (hasDerivAt_msCurve ε t)).congr_deriv ?_
  have hvec : (1, ε, ε ^ 2) = ((1, 0, 0) : ℝ × ℝ × ℝ) + ε • (0, 1, 0) + (ε ^ 2) • (0, 0, 1) := by
    ext <;> simp
  rw [hvec, map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    msD0_eq_fderiv hF, msD1_eq_fderiv hF, msD2_eq_fderiv hF]

private lemma msD_second_eq_fderiv {F : ℝ → ℝ → ℝ → ℝ} {T₀ T₁ T₂ : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (T₀, T₁, T₂)) :
    let B := fderiv ℝ (fderiv ℝ (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2)) (T₀, T₁, T₂)
    msD0 (msD0 F) T₀ T₁ T₂ = B (1, 0, 0) (1, 0, 0) ∧
      msD0 (msD1 F) T₀ T₁ T₂ = B (1, 0, 0) (0, 1, 0) ∧
      msD1 (msD0 F) T₀ T₁ T₂ = B (0, 1, 0) (1, 0, 0) ∧
      msD0 (msD2 F) T₀ T₁ T₂ = B (1, 0, 0) (0, 0, 1) ∧
      msD2 (msD0 F) T₀ T₁ T₂ = B (0, 0, 1) (1, 0, 0) ∧
      msD1 (msD1 F) T₀ T₁ T₂ = B (0, 1, 0) (0, 1, 0) ∧
      msD1 (msD2 F) T₀ T₁ T₂ = B (0, 1, 0) (0, 0, 1) ∧
      msD2 (msD1 F) T₀ T₁ T₂ = B (0, 0, 1) (0, 1, 0) ∧
      msD2 (msD2 F) T₀ T₁ T₂ = B (0, 0, 1) (0, 0, 1) := by
  let Fu : (ℝ × ℝ × ℝ) → ℝ := fun p ↦ F p.1 p.2.1 p.2.2
  let p₀ : ℝ × ℝ × ℝ := (T₀, T₁, T₂)
  obtain ⟨u, hu, h'u⟩ := hF.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.1 hu with ⟨v, vu, hv_open, hp₀v⟩
  have hv_diff : ∀ p ∈ v, HasFDerivAt Fu (fderiv ℝ Fu p) p := fun p hp ↦
    ((h'u.mono vu p hp).contDiffAt (hv_open.mem_nhds hp)).differentiableAt
      two_ne_zero |>.hasFDerivAt
  have hB : HasFDerivAt (fderiv ℝ Fu) (fderiv ℝ (fderiv ℝ Fu) p₀) p₀ :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.hasFDerivAt
  have haxis : ∀ (c : ℝ → ℝ × ℝ × ℝ) (d : ℝ × ℝ × ℝ) (x : ℝ)
      (hc : HasDerivAt c d x) (hcx : c x = p₀) (g : ℝ → ℝ → ℝ → ℝ) (e : ℝ × ℝ × ℝ),
      (∀ p ∈ v, g p.1 p.2.1 p.2.2 = fderiv ℝ Fu p e) →
        deriv (fun s ↦ g (c s).1 (c s).2.1 (c s).2.2) x = fderiv ℝ (fderiv ℝ Fu) p₀ d e := by
    intro c d x hc hcx g e hg
    have hpt := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp p₀ hB
    have hcxv : c x ∈ v := hcx ▸ hp₀v
    have hev : (fun s ↦ g (c s).1 (c s).2.1 (c s).2.2) =ᶠ[nhds x]
        fun s ↦ fderiv ℝ Fu (c s) e := by
      filter_upwards [hc.continuousAt.preimage_mem_nhds (hv_open.mem_nhds hcxv)] with s hs
      exact hg (c s) hs
    have hd : HasDerivAt (fun s ↦ fderiv ℝ Fu (c s) e) (fderiv ℝ (fderiv ℝ Fu) p₀ d e) x := by
      rw [← hcx] at hpt
      simpa [Function.comp_def, hcx] using hpt.comp_hasDerivAt x hc
    rw [hev.deriv_eq, hd.deriv]
  obtain ⟨hc0, hc1, hc2⟩ := msAxis T₀ T₁ T₂
  exact ⟨haxis _ _ T₀ hc0 rfl (msD0 F) (1, 0, 0) (fun p hp ↦ msD0_eq_fderiv (hv_diff p hp)),
    haxis _ _ T₀ hc0 rfl (msD1 F) (0, 1, 0) (fun p hp ↦ msD1_eq_fderiv (hv_diff p hp)),
    haxis _ _ T₁ hc1 rfl (msD0 F) (1, 0, 0) (fun p hp ↦ msD0_eq_fderiv (hv_diff p hp)),
    haxis _ _ T₀ hc0 rfl (msD2 F) (0, 0, 1) (fun p hp ↦ msD2_eq_fderiv (hv_diff p hp)),
    haxis _ _ T₂ hc2 rfl (msD0 F) (1, 0, 0) (fun p hp ↦ msD0_eq_fderiv (hv_diff p hp)),
    haxis _ _ T₁ hc1 rfl (msD1 F) (0, 1, 0) (fun p hp ↦ msD1_eq_fderiv (hv_diff p hp)),
    haxis _ _ T₁ hc1 rfl (msD2 F) (0, 0, 1) (fun p hp ↦ msD2_eq_fderiv (hv_diff p hp)),
    haxis _ _ T₂ hc2 rfl (msD1 F) (0, 1, 0) (fun p hp ↦ msD1_eq_fderiv (hv_diff p hp)),
    haxis _ _ T₂ hc2 rfl (msD2 F) (0, 0, 1) (fun p hp ↦ msD2_eq_fderiv (hv_diff p hp))⟩

/-- Symmetry of `msD0` and `msD1` for a twice continuously differentiable three-scale function. -/
theorem msD0_msD1_comm {F : ℝ → ℝ → ℝ → ℝ} {T₀ T₁ T₂ : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (T₀, T₁, T₂)) :
    msD1 (msD0 F) T₀ T₁ T₂ = msD0 (msD1 F) T₀ T₁ T₂ := by
  rcases msD_second_eq_fderiv hF with ⟨_, h01, h10, _⟩
  rw [h10, h01]; exact hF.isSymmSndFDerivAt (by simp) (0, 1, 0) (1, 0, 0)

/-- Symmetry of `msD0` and `msD2` for a twice continuously differentiable three-scale function. -/
theorem msD0_msD2_comm {F : ℝ → ℝ → ℝ → ℝ} {T₀ T₁ T₂ : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (T₀, T₁, T₂)) :
    msD2 (msD0 F) T₀ T₁ T₂ = msD0 (msD2 F) T₀ T₁ T₂ := by
  rcases msD_second_eq_fderiv hF with ⟨_, _, _, h02, h20, _⟩
  rw [h20, h02]; exact hF.isSymmSndFDerivAt (by simp) (0, 0, 1) (1, 0, 0)

/-- Symmetry of `msD1` and `msD2` for a twice continuously differentiable three-scale function. -/
theorem msD1_msD2_comm {F : ℝ → ℝ → ℝ → ℝ} {T₀ T₁ T₂ : ℝ}
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (T₀, T₁, T₂)) :
    msD2 (msD1 F) T₀ T₁ T₂ = msD1 (msD2 F) T₀ T₁ T₂ := by
  rcases msD_second_eq_fderiv hF with ⟨_, _, _, _, _, _, h12, h21, _⟩
  rw [h21, h12]; exact hF.isSymmSndFDerivAt (by simp) (0, 0, 1) (0, 1, 0)

/-- Second-order multiple-scales chain rule along `s ↦ (s, ε s, ε² s)`. -/
theorem hasDerivAt_multiScale_second {F : ℝ → ℝ → ℝ → ℝ} (ε t : ℝ)
    (hF : ContDiffAt ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ F p.1 p.2.1 p.2.2) (t, ε * t, ε ^ 2 * t)) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun u : ℝ ↦ F u (ε * u) (ε ^ 2 * u)) s)
      (msD0 (msD0 F) t (ε * t) (ε ^ 2 * t) +
        2 * ε * msD0 (msD1 F) t (ε * t) (ε ^ 2 * t) +
        ε ^ 2 * (msD1 (msD1 F) t (ε * t) (ε ^ 2 * t) +
          2 * msD0 (msD2 F) t (ε * t) (ε ^ 2 * t)) +
        2 * ε ^ 3 * msD1 (msD2 F) t (ε * t) (ε ^ 2 * t) +
        ε ^ 4 * msD2 (msD2 F) t (ε * t) (ε ^ 2 * t)) t := by
  let Fu : (ℝ × ℝ × ℝ) → ℝ := fun p ↦ F p.1 p.2.1 p.2.2
  let p₀ : ℝ × ℝ × ℝ := (t, ε * t, ε ^ 2 * t)
  obtain ⟨u, hu, h'u⟩ := hF.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.1 hu with ⟨v, vu, hv_open, hp₀v⟩
  have hev : (fun s : ℝ ↦ deriv (fun u : ℝ ↦ F u (ε * u) (ε ^ 2 * u)) s) =ᶠ[nhds t]
      fun s : ℝ ↦ fderiv ℝ Fu (s, ε * s, ε ^ 2 * s) (1, ε, ε ^ 2) := by
    filter_upwards [(hasDerivAt_msCurve ε t).continuousAt.preimage_mem_nhds
      (hv_open.mem_nhds hp₀v)] with s hs
    have hFs := ((h'u.mono vu (s, ε * s, ε ^ 2 * s) hs).contDiffAt
      (hv_open.mem_nhds hs)).differentiableAt two_ne_zero |>.hasFDerivAt
    exact (hFs.comp_hasDerivAt s (hasDerivAt_msCurve ε s)).deriv
  have hB := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero |>.hasFDerivAt
  have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (1, ε, ε ^ 2)).hasFDerivAt.comp p₀
    hB).comp_hasDerivAt t (hasDerivAt_msCurve ε t)
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  have hvec : (1, ε, ε ^ 2) = ((1, 0, 0) : ℝ × ℝ × ℝ) + ε • (0, 1, 0) + (ε ^ 2) • (0, 0, 1) := by
    ext <;> simp
  set B := fderiv ℝ (fderiv ℝ Fu) p₀
  have hsymm : ∀ a b, B a b = B b a := hF.isSymmSndFDerivAt (by simp)
  rcases msD_second_eq_fderiv hF with ⟨h00, h01, _, h02, _, h11, h12, _, h22⟩
  rw [h00, h01, h02, h11, h12, h22]
  change (B (1, ε, ε ^ 2)) (1, ε, ε ^ 2) = _
  rw [hvec]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [hsymm (0, 1, 0) (1, 0, 0), hsymm (0, 0, 1) (1, 0, 0), hsymm (0, 0, 1) (0, 1, 0)]
  ring

/-! ### Complex harmonic calculus helpers -/

private lemma exp_I_mul_conj (x : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ))) = (Complex.exp (Complex.I * (x : ℂ)))⁻¹ := by
  rw [← Complex.exp_conj, ← Complex.exp_neg]; simp

private lemma normSq_exp_I_mul (x : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (x : ℂ))) = 1 := by
  rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Complex.normSq_add_mul_I, Real.cos_sq_add_sin_sq]

private lemma ofReal_mul_exp_re (r θ : ℝ) :
    (((r : ℝ) : ℂ) * Complex.exp (((θ : ℝ) : ℂ) * Complex.I)).re = r * Real.cos θ := by
  rw [Complex.exp_mul_I, Complex.re_ofReal_mul, Complex.add_re, Complex.cos_ofReal_re,
    Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im]
  ring

private lemma eq_two_re_add_two_re (r : ℝ) (z₁ z₃ : ℂ)
    (h : (r : ℂ) = z₁ + starRingEnd ℂ z₁ + (z₃ + starRingEnd ℂ z₃)) :
    r = 2 * z₁.re + 2 * z₃.re := by
  rw [Complex.add_conj, Complex.add_conj] at h; exact_mod_cast h

private lemma eq_two_re_add_two_re_add (r : ℝ) (z₁ z₃ z₅ : ℂ)
    (h : (r : ℂ) = z₁ + starRingEnd ℂ z₁ + (z₃ + starRingEnd ℂ z₃) + (z₅ + starRingEnd ℂ z₅)) :
    r = 2 * z₁.re + 2 * z₃.re + 2 * z₅.re := by
  rw [Complex.add_conj, Complex.add_conj, Complex.add_conj] at h; exact_mod_cast h

private lemma hasDerivAt_harm (C : ℂ) (c ω T₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * (C * Complex.exp ((c : ℂ) * Complex.I * (ω : ℂ) * (s : ℂ))).re)
      (2 * ((c : ℂ) * Complex.I * (ω : ℂ) * C *
        Complex.exp ((c : ℂ) * Complex.I * (ω : ℂ) * (T₀ : ℂ))).re) T₀ := by
  have h1 : (fun s : ℝ ↦ 2 * (C * Complex.exp ((c : ℂ) * Complex.I * (ω : ℂ) * (s : ℂ))).re) =
      fun s : ℝ ↦ 2 * (C * Complex.exp (Complex.I * ((c * ω : ℝ) : ℂ) * (s : ℂ))).re := by
    ext s; rw [show (c : ℂ) * Complex.I * (ω : ℂ) * (s : ℂ) =
      Complex.I * ((c * ω : ℝ) : ℂ) * (s : ℂ) by push_cast; ring]
  rw [h1]
  refine (hasDerivAt_harmonicComplexRe C (c * ω) T₀).congr_deriv ?_
  rw [show Complex.I * ((c * ω : ℝ) : ℂ) * C *
      Complex.exp (Complex.I * ((c * ω : ℝ) : ℂ) * (T₀ : ℂ)) =
      ((c : ℂ) * Complex.I * (ω : ℂ) * C) *
      Complex.exp ((c : ℂ) * Complex.I * (ω : ℂ) * (T₀ : ℂ)) by push_cast; ring]

private lemma hasDerivAt_harm_second (C : ℂ) (c ω T₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦
        deriv (fun u : ℝ ↦ 2 * (C * Complex.exp ((c : ℂ) * Complex.I * (ω : ℂ) * (u : ℂ))).re) s)
      (-((c * ω) ^ 2 *
        (2 * (C * Complex.exp ((c : ℂ) * Complex.I * (ω : ℂ) * (T₀ : ℂ))).re))) T₀ := by
  have hfn : (fun s : ℝ ↦
      deriv (fun u : ℝ ↦ 2 * (C * Complex.exp ((c : ℂ) * Complex.I * (ω : ℂ) * (u : ℂ))).re) s) =
      fun s : ℝ ↦ 2 * (((c : ℂ) * Complex.I * (ω : ℂ) * C) *
        Complex.exp ((c : ℂ) * Complex.I * (ω : ℂ) * (s : ℂ))).re := by
    ext s; exact (hasDerivAt_harm C c ω s).deriv
  rw [hfn]
  refine (hasDerivAt_harm ((c : ℂ) * Complex.I * (ω : ℂ) * C) c ω T₀).congr_deriv ?_
  have hz : (c : ℂ) * Complex.I * (ω : ℂ) * ((c : ℂ) * Complex.I * (ω : ℂ) * C) *
        Complex.exp ((c : ℂ) * Complex.I * (ω : ℂ) * (T₀ : ℂ)) =
      ((-((c * ω) ^ 2) : ℝ) : ℂ) *
        (C * Complex.exp ((c : ℂ) * Complex.I * (ω : ℂ) * (T₀ : ℂ))) := by
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast; ring_nf; rw [hI]; ring
  rw [hz, Complex.re_ofReal_mul]; ring

/-! ### Local intra-well multiple-scales expansion -/

/-- Fundamental harmonic circuit transfer function `Γ₀(ω₀, θ)`. -/
noncomputable def intraGamma0 (ω₀ θ : ℝ) : ℂ :=
  ((ω₀ : ℂ) ^ 2 + Complex.I * (θ : ℂ) * (ω₀ : ℂ)) / ((ω₀ : ℂ) ^ 2 + (θ : ℂ) ^ 2)

/-- Definitional unfolding of `intraGamma0`. -/
theorem intraGamma0_def (ω₀ θ : ℝ) : intraGamma0 ω₀ θ =
    ((ω₀ : ℂ) ^ 2 + Complex.I * (θ : ℂ) * (ω₀ : ℂ)) / ((ω₀ : ℂ) ^ 2 + (θ : ℂ) ^ 2) := by rfl

/-- Evaluation of `intraGamma0`. -/
@[simp, grind =]
theorem intraGamma0_apply (ω₀ θ : ℝ) : intraGamma0 ω₀ θ =
    ((ω₀ : ℂ) ^ 2 + Complex.I * (θ : ℂ) * (ω₀ : ℂ)) / ((ω₀ : ℂ) ^ 2 + (θ : ℂ) ^ 2) := by rfl

/-- Second-harmonic circuit transfer function `Γ₁(ω₀, θ)`. -/
noncomputable def intraGamma1 (ω₀ θ : ℝ) : ℂ :=
  (4 * (ω₀ : ℂ) ^ 2 + 2 * Complex.I * (θ : ℂ) * (ω₀ : ℂ)) / (4 * (ω₀ : ℂ) ^ 2 + (θ : ℂ) ^ 2)

/-- Definitional unfolding of `intraGamma1`. -/
theorem intraGamma1_def (ω₀ θ : ℝ) : intraGamma1 ω₀ θ =
    (4 * (ω₀ : ℂ) ^ 2 + 2 * Complex.I * (θ : ℂ) * (ω₀ : ℂ)) /
      (4 * (ω₀ : ℂ) ^ 2 + (θ : ℂ) ^ 2) := by rfl

/-- Evaluation of `intraGamma1`. -/
@[simp, grind =]
theorem intraGamma1_apply (ω₀ θ : ℝ) : intraGamma1 ω₀ θ =
    (4 * (ω₀ : ℂ) ^ 2 + 2 * Complex.I * (θ : ℂ) * (ω₀ : ℂ)) /
      (4 * (ω₀ : ℂ) ^ 2 + (θ : ℂ) ^ 2) := by rfl

/-- Algebraic transfer identity `(i ω₀ + θ) Γ₀(ω₀, θ) = i ω₀`. -/
theorem mul_intraGamma0 {ω₀ θ : ℝ} (h : ω₀ ^ 2 + θ ^ 2 ≠ 0) :
    (Complex.I * (ω₀ : ℂ) + (θ : ℂ)) * intraGamma0 ω₀ θ = Complex.I * (ω₀ : ℂ) := by
  have hc : (ω₀ : ℂ) ^ 2 + (θ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h
  have hnum : (Complex.I * (ω₀ : ℂ) + (θ : ℂ)) * ((ω₀ : ℂ) ^ 2 + Complex.I * (θ : ℂ) * (ω₀ : ℂ)) =
      Complex.I * (ω₀ : ℂ) * ((ω₀ : ℂ) ^ 2 + (θ : ℂ) ^ 2) := by
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf; rw [hI]; ring
  rw [intraGamma0_def, mul_div_assoc', hnum, mul_div_cancel_right₀ _ hc]

/-- Algebraic transfer identity `(2 i ω₀ + θ) Γ₁(ω₀, θ) = 2 i ω₀`. -/
theorem mul_intraGamma1 {ω₀ θ : ℝ} (h : 4 * ω₀ ^ 2 + θ ^ 2 ≠ 0) :
    (2 * Complex.I * (ω₀ : ℂ) + (θ : ℂ)) * intraGamma1 ω₀ θ = 2 * Complex.I * (ω₀ : ℂ) := by
  have hc : 4 * (ω₀ : ℂ) ^ 2 + (θ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast h
  have hnum : (2 * Complex.I * (ω₀ : ℂ) + (θ : ℂ)) *
        (4 * (ω₀ : ℂ) ^ 2 + 2 * Complex.I * (θ : ℂ) * (ω₀ : ℂ)) =
      2 * Complex.I * (ω₀ : ℂ) * (4 * (ω₀ : ℂ) ^ 2 + (θ : ℂ) ^ 2) := by
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    ring_nf; rw [hI]; ring
  rw [intraGamma1_def, mul_div_assoc', hnum, mul_div_cancel_right₀ _ hc]

/-- Leading-order intra-well displacement `z₀(T₀) = 2 Re(A exp(i ω₀ T₀))`. -/
noncomputable def intraZ0 (A : ℂ) (ω₀ T₀ : ℝ) : ℝ :=
  2 * (A * Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re

/-- Definitional unfolding of `intraZ0`. -/
theorem intraZ0_def (A : ℂ) (ω₀ T₀ : ℝ) :
    intraZ0 A ω₀ T₀ = 2 * (A * Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re := by rfl

/-- Evaluation of `intraZ0`. -/
@[simp, grind =]
theorem intraZ0_apply (A : ℂ) (ω₀ T₀ : ℝ) :
    intraZ0 A ω₀ T₀ = 2 * (A * Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re := by rfl

/-- Leading-order intra-well voltage `v₀(T₀) = 2 Re(Γ₀ A exp(i ω₀ T₀))`. -/
noncomputable def intraV0 (A : ℂ) (ω₀ θ T₀ : ℝ) : ℝ :=
  2 * (intraGamma0 ω₀ θ * A * Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re

/-- Definitional unfolding of `intraV0`. -/
theorem intraV0_def (A : ℂ) (ω₀ θ T₀ : ℝ) : intraV0 A ω₀ θ T₀ =
    2 * (intraGamma0 ω₀ θ * A * Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re := by rfl

/-- Evaluation of `intraV0`. -/
@[simp, grind =]
theorem intraV0_apply (A : ℂ) (ω₀ θ T₀ : ℝ) : intraV0 A ω₀ θ T₀ =
    2 * (intraGamma0 ω₀ θ * A * Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re := by rfl

/-- Complex conjugate-pair representation `z₀ = A exp(i ω₀ T₀) + Ā exp(i ω₀ T₀)⁻¹`. -/
theorem intraZ0_eq_add_conj (A : ℂ) (ω₀ T₀ : ℝ) :
    (intraZ0 A ω₀ T₀ : ℂ) =
      A * Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ)) +
        starRingEnd ℂ A * (Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ)))⁻¹ := by
  rw [intraZ0_def]
  have hc := Complex.add_conj (A * Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ)))
  have hconjE : starRingEnd ℂ (Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))) =
      (Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ)))⁻¹ := by
    rw [mul_assoc, ← Complex.ofReal_mul, exp_I_mul_conj]
  rw [map_mul, hconjE] at hc
  simpa [mul_comm (2 : ℂ), Complex.ofReal_mul] using hc.symm

/-- First `T₀`-derivative of `intraZ0`. -/
theorem hasDerivAt_intraZ0 (A : ℂ) (ω₀ T₀ : ℝ) :
    HasDerivAt (intraZ0 A ω₀)
      (2 * (Complex.I * (ω₀ : ℂ) * A * Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re) T₀ := by
  have hfn : intraZ0 A ω₀ = fun u : ℝ ↦ 2 * (A * Complex.exp (Complex.I * (ω₀ : ℂ) * (u : ℂ))).re :=
    funext (intraZ0_def A ω₀)
  rw [hfn]; exact hasDerivAt_harmonicComplexRe A ω₀ T₀

/-- Second `T₀`-derivative of `intraZ0`, showing `D₀² z₀ + ω₀² z₀ = 0`. -/
theorem hasDerivAt_intraZ0_second (A : ℂ) (ω₀ T₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deriv (intraZ0 A ω₀) s) (-(ω₀ ^ 2 * intraZ0 A ω₀ T₀)) T₀ := by
  have hfn : intraZ0 A ω₀ =
      fun u : ℝ ↦ 2 * (A * Complex.exp ((1 : ℝ) * Complex.I * (ω₀ : ℂ) * (u : ℂ))).re := by
    ext u; rw [intraZ0_def]; simp
  rw [hfn]
  refine (hasDerivAt_harm_second A 1 ω₀ T₀).congr_deriv ?_
  simp

/-- `intraV0` solves `D₀ v₀ + θ v₀ = D₀ z₀` whenever `ω₀² + θ² ≠ 0`. -/
theorem hasDerivAt_intraV0 (A : ℂ) {ω₀ θ : ℝ} (h : ω₀ ^ 2 + θ ^ 2 ≠ 0) (T₀ : ℝ) :
    HasDerivAt (intraV0 A ω₀ θ) (deriv (intraZ0 A ω₀) T₀ - θ * intraV0 A ω₀ θ T₀) T₀ := by
  have hfn : intraV0 A ω₀ θ =
      fun u : ℝ ↦ 2 * ((intraGamma0 ω₀ θ * A) *
        Complex.exp (Complex.I * (ω₀ : ℂ) * (u : ℂ))).re := by
    ext u; rw [intraV0_def, mul_assoc]
  rw [hfn]
  refine (hasDerivAt_harmonicComplexRe (intraGamma0 ω₀ θ * A) ω₀ T₀).congr_deriv ?_
  rw [(hasDerivAt_intraZ0 A ω₀ T₀).deriv]
  have hsum : (Complex.I * (ω₀ : ℂ) * (intraGamma0 ω₀ θ * A) *
        Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re +
      θ * ((intraGamma0 ω₀ θ * A) * Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re =
      (((Complex.I * (ω₀ : ℂ) + (θ : ℂ)) * intraGamma0 ω₀ θ) * A *
        Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re := by
    rw [← Complex.re_ofReal_mul, ← Complex.add_re]; congr 1; ring
  rw [mul_intraGamma0 h] at hsum; linarith

/-- Polar evaluation of `intraZ0` as `a₀ cos(Ω t - ψ₀)`. -/
theorem intraZ0_polar_eq (a₀ Ω ψ₀ t : ℝ) :
    intraZ0 (((a₀ / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (ψ₀ : ℂ))) Ω t =
      a₀ * Real.cos (Ω * t - ψ₀) := by
  have hexp : Complex.exp (-Complex.I * (ψ₀ : ℂ)) * Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ)) =
      Complex.exp (((Ω * t - ψ₀ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [intraZ0_def, mul_assoc, hexp, ofReal_mul_exp_re]; ring

/-- Exact match between `intraV0` and `steadyVoltage` at `A = (a₀ / 2) exp(-i ψ₀)`. -/
theorem intraV0_eq_steadyVoltage (Ω θ a₀ ψ₀ t : ℝ) :
    intraV0 (((a₀ / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (ψ₀ : ℂ))) Ω θ t =
      steadyVoltage Ω θ a₀ ψ₀ t := by
  have hexp : Complex.exp (-Complex.I * (ψ₀ : ℂ)) * Complex.exp (Complex.I * (Ω : ℂ) * (t : ℂ)) =
      Complex.exp (((Ω * t - ψ₀ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hdiv : intraGamma0 Ω θ = ((Ω ^ 2 / (Ω ^ 2 + θ ^ 2) : ℝ) : ℂ) +
      ((Ω * θ / (Ω ^ 2 + θ ^ 2) : ℝ) : ℂ) * Complex.I := by
    rw [intraGamma0_def]; push_cast; ring
  rw [intraV0_def, steadyVoltage_def, mul_assoc _ _ (Complex.exp _),
    mul_assoc _ (Complex.exp _), hexp, hdiv, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

/-- Order-`ε¹` solvability condition: `-2 i ω₀ D₁ A = 0` holds iff `D₁ A = 0` for `ω₀ ≠ 0`. -/
theorem intra_order1_solvability_iff {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (dA : ℂ) :
    -2 * Complex.I * (ω₀ : ℂ) * dA = 0 ↔ dA = 0 := by
  have hc : -2 * Complex.I * (ω₀ : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (by exact_mod_cast hω₀)
  exact mul_eq_zero.trans (or_iff_right hc)

/-- First-order intra-well displacement correction `z₁(T₀)`. -/
noncomputable def intraZ1 (A : ℂ) (η ω₀ T₀ : ℝ) : ℝ :=
  (η / ω₀ ^ 2) *
    (2 * ((A ^ 2 / 3) * Complex.exp (2 * Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re -
      2 * Complex.normSq A)

/-- Definitional unfolding of `intraZ1`. -/
theorem intraZ1_def (A : ℂ) (η ω₀ T₀ : ℝ) : intraZ1 A η ω₀ T₀ =
    (η / ω₀ ^ 2) * (2 * ((A ^ 2 / 3) * Complex.exp (2 * Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re -
      2 * Complex.normSq A) := by rfl

/-- Evaluation of `intraZ1`. -/
@[simp, grind =]
theorem intraZ1_apply (A : ℂ) (η ω₀ T₀ : ℝ) : intraZ1 A η ω₀ T₀ =
    (η / ω₀ ^ 2) * (2 * ((A ^ 2 / 3) * Complex.exp (2 * Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re -
      2 * Complex.normSq A) := by rfl

/-- First-order intra-well voltage correction `v₁(T₀)`. -/
noncomputable def intraV1 (A : ℂ) (η ω₀ θ T₀ : ℝ) : ℝ :=
  (η / ω₀ ^ 2) * 2 *
    (intraGamma1 ω₀ θ * (A ^ 2 / 3) * Complex.exp (2 * Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re

/-- Definitional unfolding of `intraV1`. -/
theorem intraV1_def (A : ℂ) (η ω₀ θ T₀ : ℝ) : intraV1 A η ω₀ θ T₀ = (η / ω₀ ^ 2) * 2 *
    (intraGamma1 ω₀ θ * (A ^ 2 / 3) *
      Complex.exp (2 * Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re := by rfl

/-- Evaluation of `intraV1`. -/
@[simp, grind =]
theorem intraV1_apply (A : ℂ) (η ω₀ θ T₀ : ℝ) : intraV1 A η ω₀ θ T₀ = (η / ω₀ ^ 2) * 2 *
    (intraGamma1 ω₀ θ * (A ^ 2 / 3) *
      Complex.exp (2 * Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re := by rfl

/-- First `T₀`-derivative of `intraZ1`. -/
theorem hasDerivAt_intraZ1 (A : ℂ) (η ω₀ T₀ : ℝ) :
    HasDerivAt (intraZ1 A η ω₀)
      ((η / ω₀ ^ 2) * (2 * (2 * Complex.I * (ω₀ : ℂ) * (A ^ 2 / 3) *
        Complex.exp (2 * Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re)) T₀ := by
  have h2c : ((2 : ℝ) : ℂ) = 2 := by norm_num
  have hfn : intraZ1 A η ω₀ = fun s : ℝ ↦ (η / ω₀ ^ 2) *
      (2 * ((A ^ 2 / 3) * Complex.exp (((2 : ℝ) : ℂ) * Complex.I * (ω₀ : ℂ) * (s : ℂ))).re -
        2 * Complex.normSq A) := by ext s; rw [intraZ1_def, h2c]
  rw [hfn]
  refine (((hasDerivAt_harm (A ^ 2 / 3) 2 ω₀ T₀).sub_const
    (2 * Complex.normSq A)).const_mul (η / ω₀ ^ 2)).congr_deriv ?_
  rw [h2c]

/-- Second `T₀`-derivative of `intraZ1`, verifying `D₀² z₁ + ω₀² z₁ = -η z₀²`. -/
theorem hasDerivAt_intraZ1_second (A : ℂ) (η : ℝ) {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (T₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deriv (intraZ1 A η ω₀) s)
      (-(ω₀ ^ 2 * intraZ1 A η ω₀ T₀) - η * (intraZ0 A ω₀ T₀) ^ 2) T₀ := by
  have h2c : ((2 : ℝ) : ℂ) = 2 := by norm_num
  have hfn : (fun s : ℝ ↦ deriv (intraZ1 A η ω₀) s) = fun s : ℝ ↦ (η / ω₀ ^ 2) *
      deriv (fun u : ℝ ↦ 2 * ((A ^ 2 / 3) *
        Complex.exp (((2 : ℝ) : ℂ) * Complex.I * (ω₀ : ℂ) * (u : ℂ))).re) s := by
    ext s; rw [(hasDerivAt_intraZ1 A η ω₀ s).deriv, (hasDerivAt_harm (A ^ 2 / 3) 2 ω₀ s).deriv, h2c]
  rw [hfn]
  refine ((hasDerivAt_harm_second (A ^ 2 / 3) 2 ω₀ T₀).const_mul (η / ω₀ ^ 2)).congr_deriv ?_
  have hsq : (intraZ0 A ω₀ T₀) ^ 2 =
      2 * (A ^ 2 * Complex.exp (2 * Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re +
        2 * Complex.normSq A := by
    set E := Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))
    have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
    have hE2 : Complex.exp (2 * Complex.I * (ω₀ : ℂ) * (T₀ : ℂ)) = E ^ 2 := by
      dsimp only [E]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hconjE : starRingEnd ℂ E = E⁻¹ := by
      dsimp only [E]; rw [mul_assoc, ← Complex.ofReal_mul, exp_I_mul_conj]
    have hc : ((intraZ0 A ω₀ T₀ ^ 2 : ℝ) : ℂ) =
        (A ^ 2 * E ^ 2 + starRingEnd ℂ (A ^ 2 * E ^ 2)) + 2 * (Complex.normSq A : ℂ) := by
      push_cast; rw [intraZ0_eq_add_conj]
      change (A * E + starRingEnd ℂ A * E⁻¹) ^ 2 = _
      simp only [map_mul, map_pow, hconjE, ← Complex.mul_conj A]
      field_simp [hE_ne]; ring
    rw [Complex.add_conj, ← hE2] at hc
    exact_mod_cast hc
  have hre3 : (A ^ 2 * Complex.exp (2 * Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re =
      3 * ((A ^ 2 / 3) * Complex.exp (((2 : ℝ) : ℂ) * Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re := by
    rw [← Complex.re_ofReal_mul]; congr 1; rw [h2c]; push_cast; ring
  rw [intraZ1_def, hsq, hre3, h2c]; field_simp [hω₀]; ring

/-- `intraV1` solves `D₀ v₁ + θ v₁ = D₀ z₁` whenever `4 ω₀² + θ² ≠ 0`. -/
theorem hasDerivAt_intraV1 (A : ℂ) (η : ℝ) {ω₀ θ : ℝ}
    (h : 4 * ω₀ ^ 2 + θ ^ 2 ≠ 0) (T₀ : ℝ) :
    HasDerivAt (intraV1 A η ω₀ θ) (deriv (intraZ1 A η ω₀) T₀ - θ * intraV1 A η ω₀ θ T₀) T₀ := by
  have h2c : ((2 : ℝ) : ℂ) = 2 := by norm_num
  have hfn : intraV1 A η ω₀ θ = fun s : ℝ ↦ (η / ω₀ ^ 2) * (2 * (intraGamma1 ω₀ θ * (A ^ 2 / 3) *
      Complex.exp (((2 : ℝ) : ℂ) * Complex.I * (ω₀ : ℂ) * (s : ℂ))).re) := by
    ext s; rw [intraV1_def, h2c]; ring
  rw [hfn]
  refine ((hasDerivAt_harm (intraGamma1 ω₀ θ * (A ^ 2 / 3)) 2 ω₀ T₀).const_mul
    (η / ω₀ ^ 2)).congr_deriv ?_
  rw [(hasDerivAt_intraZ1 A η ω₀ T₀).deriv]
  have hsum : (((2 : ℝ) : ℂ) * Complex.I * (ω₀ : ℂ) * (intraGamma1 ω₀ θ * (A ^ 2 / 3)) *
        Complex.exp (((2 : ℝ) : ℂ) * Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re +
      θ * (intraGamma1 ω₀ θ * (A ^ 2 / 3) *
        Complex.exp (((2 : ℝ) : ℂ) * Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re =
      (((2 * Complex.I * (ω₀ : ℂ) + (θ : ℂ)) * intraGamma1 ω₀ θ) * (A ^ 2 / 3) *
        Complex.exp (2 * Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re := by
    rw [← Complex.re_ofReal_mul, ← Complex.add_re]; congr 1; rw [h2c]; ring
  rw [mul_intraGamma1 h, h2c] at hsum
  dsimp only; rw [h2c]
  linear_combination (η / ω₀ ^ 2 * 2) * hsum

/-- Exact match between `intraZ0 + intraZ1` at the slow phase `(Ω - ω₀) t - ψ₀` and
`intraWellResponse`. -/
theorem intraZ0_add_intraZ1_eq_intraWellResponse (a₀ Ω ψ₀ η ω₀ t : ℝ) :
    let A : ℂ := ((a₀ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (((Ω - ω₀) * t - ψ₀ : ℝ) : ℂ))
    intraZ0 A ω₀ t + intraZ1 A η ω₀ t = intraWellResponse a₀ Ω ψ₀ η ω₀ t := by
  dsimp only
  set A := ((a₀ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (((Ω - ω₀) * t - ψ₀ : ℝ) : ℂ))
  have hz0 : intraZ0 A ω₀ t = a₀ * Real.cos (Ω * t - ψ₀) := by
    have hmul : A * Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ)) =
        ((a₀ / 2 : ℝ) : ℂ) * Complex.exp (((Ω * t - ψ₀ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [A]; rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [intraZ0_def, hmul, ofReal_mul_exp_re]; ring
  have hre2 : ((A ^ 2 / 3) * Complex.exp (2 * Complex.I * (ω₀ : ℂ) * (t : ℂ))).re =
      (a₀ ^ 2 / 12) * Real.cos (2 * Ω * t - 2 * ψ₀) := by
    have hmul : (A ^ 2 / 3) * Complex.exp (2 * Complex.I * (ω₀ : ℂ) * (t : ℂ)) =
        ((a₀ ^ 2 / 12 : ℝ) : ℂ) * Complex.exp (((2 * Ω * t - 2 * ψ₀ : ℝ) : ℂ) * Complex.I) := by
      dsimp only [A]; rw [mul_pow, ← Complex.exp_nat_mul]
      calc
        ((a₀ / 2 : ℝ) : ℂ) ^ 2 * Complex.exp ((2 : ℕ) * (Complex.I * ↑((Ω - ω₀) * t - ψ₀))) / 3 *
            Complex.exp (2 * Complex.I * (ω₀ : ℂ) * (t : ℂ))
          = ((a₀ ^ 2 / 12 : ℝ) : ℂ) *
              (Complex.exp ((2 : ℕ) * (Complex.I * ↑((Ω - ω₀) * t - ψ₀))) *
                Complex.exp (2 * Complex.I * (ω₀ : ℂ) * (t : ℂ))) := by push_cast; ring
        _ = _ := by
          rw [← Complex.exp_add]; congr 2; simp only [Nat.cast_ofNat]; push_cast; ring
    rw [hmul, ofReal_mul_exp_re]
  have hnsq : Complex.normSq A = a₀ ^ 2 / 4 := by
    dsimp only [A]; rw [Complex.normSq_mul, Complex.normSq_ofReal, normSq_exp_I_mul]; ring
  rw [hz0, intraZ1_def, hre2, hnsq, intraWellResponse_def]; ring

/-- Exact radiation convolution integral applied to `D₀ z₀`. -/
theorem integral_radKernel_mul_deriv_intraZ0 {μ : ℝ} (hμ : 0 < μ) (lam₁ lam₂ lam₃ ω₀ T₀ : ℝ)
    (A : ℂ) :
    (∫ τ in (0 : ℝ)..T₀,
      radKernel μ lam₁ lam₂ lam₃ (T₀ - τ) * deriv (intraZ0 A ω₀) τ) =
      2 * ((ω₀ : ℂ) *
        ((radXi μ lam₁ lam₂ lam₃ ω₀ : ℂ) + Complex.I * (radXiBar μ lam₁ lam₂ lam₃ ω₀ : ℂ)) *
        A * Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))).re +
      2 * (A * radTransient μ lam₁ lam₂ lam₃ ω₀ T₀).re := by
  have hfn : intraZ0 A ω₀ =
      fun s : ℝ ↦ 2 * (A * Complex.exp (Complex.I * (ω₀ : ℂ) * (s : ℂ))).re :=
    funext (intraZ0_def A ω₀)
  rw [hfn]
  exact integral_radKernel_mul_deriv_harmonic hμ lam₁ lam₂ lam₃ ω₀ T₀ A

/-- Exact harmonic decomposition of `-2 η z₀ z₁ - γ z₀³` at order `ε²`, isolating the secular
`exp(i ω₀ T₀)` coefficient `(10 η² / (3 ω₀²) - 3 γ) A² Ā`. -/
theorem intra_order2_nonlinear_harmonics (A : ℂ) (η γ : ℝ) {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0) (T₀ : ℝ) :
    let E : ℂ := Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))
    let c₁ : ℂ := ((10 * η ^ 2 / (3 * ω₀ ^ 2) - 3 * γ : ℝ) : ℂ) * A ^ 2 * starRingEnd ℂ A
    let c₃ : ℂ := ((-2 * η ^ 2 / (3 * ω₀ ^ 2) - γ : ℝ) : ℂ) * A ^ 3;
    -2 * η * intraZ0 A ω₀ T₀ * intraZ1 A η ω₀ T₀ - γ * (intraZ0 A ω₀ T₀) ^ 3 =
      2 * (c₁ * E).re + 2 * (c₃ * E ^ 3).re := by
  dsimp only
  apply eq_two_re_add_two_re
  set E := Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ))
  have hE : Complex.exp (Complex.I * (ω₀ : ℂ) * (T₀ : ℂ)) = E := rfl
  have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
  have hconjE : starRingEnd ℂ E = E⁻¹ := by
    dsimp only [E]; rw [mul_assoc, ← Complex.ofReal_mul, exp_I_mul_conj]
  have hE2 : Complex.exp (2 * Complex.I * (ω₀ : ℂ) * (T₀ : ℂ)) = E ^ 2 := by
    dsimp only [E]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hz1c : (intraZ1 A η ω₀ T₀ : ℂ) = ((η / ω₀ ^ 2 : ℝ) : ℂ) *
      ((A ^ 2 / 3) * E ^ 2 + (starRingEnd ℂ A ^ 2 / 3) * E⁻¹ ^ 2 -
        2 * (A * starRingEnd ℂ A)) := by
    rw [intraZ1_def]
    have hadd := Complex.add_conj ((A ^ 2 / 3) * Complex.exp (2 * Complex.I * (ω₀ : ℂ) * (T₀ : ℂ)))
    rw [map_mul, map_div₀, map_pow, map_ofNat, hE2, map_pow, hconjE] at hadd
    have hadd' : (2 * ((A ^ 2 / 3) * E ^ 2).re : ℂ) =
        A ^ 2 / 3 * E ^ 2 + starRingEnd ℂ A ^ 2 / 3 * E⁻¹ ^ 2 := by
      simpa [mul_comm (2 : ℂ), Complex.ofReal_mul] using hadd.symm
    rw [hE2]
    push_cast
    rw [hadd', ← Complex.mul_conj]
  simp only [map_mul, map_pow, Complex.conj_ofReal]
  push_cast
  rw [intraZ0_eq_add_conj, hE, hz1c]
  simp only [Complex.conj_conj, hconjE]
  have hωc : (ω₀ : ℂ) ≠ 0 := by exact_mod_cast hω₀
  push_cast; field_simp [hωc, hE_ne]; ring

/-- Complex second-order intra-well secular-elimination residual. -/
noncomputable def intraSecularResidual
    (ω₀ δ₁ δ₂ ξ₀ ξ₀Bar η γ gWave σ T₂ : ℝ) (A dA : ℂ) : ℂ :=
  -2 * Complex.I * (ω₀ : ℂ) * dA -
    (δ₁ : ℂ) * (ω₀ : ℂ) * ((ξ₀ : ℂ) + Complex.I * (ξ₀Bar : ℂ)) * A -
    Complex.I * (ω₀ : ℂ) * (δ₂ : ℂ) * A +
    ((10 * η ^ 2 / (3 * ω₀ ^ 2) - 3 * γ : ℝ) : ℂ) * A ^ 2 * starRingEnd ℂ A +
    ((gWave / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (σ : ℂ) * (T₂ : ℂ))

/-- Definitional unfolding of `intraSecularResidual`. -/
theorem intraSecularResidual_def (ω₀ δ₁ δ₂ ξ₀ ξ₀Bar η γ gWave σ T₂ : ℝ) (A dA : ℂ) :
    intraSecularResidual ω₀ δ₁ δ₂ ξ₀ ξ₀Bar η γ gWave σ T₂ A dA =
      -2 * Complex.I * (ω₀ : ℂ) * dA -
        (δ₁ : ℂ) * (ω₀ : ℂ) * ((ξ₀ : ℂ) + Complex.I * (ξ₀Bar : ℂ)) * A -
        Complex.I * (ω₀ : ℂ) * (δ₂ : ℂ) * A +
        ((10 * η ^ 2 / (3 * ω₀ ^ 2) - 3 * γ : ℝ) : ℂ) * A ^ 2 * starRingEnd ℂ A +
        ((gWave / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (σ : ℂ) * (T₂ : ℂ)) := by rfl

/-- Evaluation of `intraSecularResidual`. -/
@[simp, grind =]
theorem intraSecularResidual_apply (ω₀ δ₁ δ₂ ξ₀ ξ₀Bar η γ gWave σ T₂ : ℝ) (A dA : ℂ) :
    intraSecularResidual ω₀ δ₁ δ₂ ξ₀ ξ₀Bar η γ gWave σ T₂ A dA =
      -2 * Complex.I * (ω₀ : ℂ) * dA -
        (δ₁ : ℂ) * (ω₀ : ℂ) * ((ξ₀ : ℂ) + Complex.I * (ξ₀Bar : ℂ)) * A -
        Complex.I * (ω₀ : ℂ) * (δ₂ : ℂ) * A +
        ((10 * η ^ 2 / (3 * ω₀ ^ 2) - 3 * γ : ℝ) : ℂ) * A ^ 2 * starRingEnd ℂ A +
        ((gWave / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (σ : ℂ) * (T₂ : ℂ)) := by rfl

/-- Intra-well effective linear damping coefficient `δ₁ ξ̄₀ / 2 + δ₂ / 2`. -/
noncomputable def intraDampingCoeff (δ₁ δ₂ ξ₀Bar : ℝ) : ℝ := δ₁ * ξ₀Bar / 2 + δ₂ / 2

/-- Definitional unfolding of `intraDampingCoeff`. -/
theorem intraDampingCoeff_def (δ₁ δ₂ ξ₀Bar : ℝ) :
    intraDampingCoeff δ₁ δ₂ ξ₀Bar = δ₁ * ξ₀Bar / 2 + δ₂ / 2 := by rfl

/-- Evaluation of `intraDampingCoeff`. -/
@[simp, grind =]
theorem intraDampingCoeff_apply (δ₁ δ₂ ξ₀Bar : ℝ) :
    intraDampingCoeff δ₁ δ₂ ξ₀Bar = δ₁ * ξ₀Bar / 2 + δ₂ / 2 := by rfl

/-- Intra-well shifted detuning coefficient `σ - δ₁ ξ₀ / 2`. -/
noncomputable def intraDetuningCoeff (σ δ₁ ξ₀ : ℝ) : ℝ := σ - δ₁ * ξ₀ / 2

/-- Definitional unfolding of `intraDetuningCoeff`. -/
theorem intraDetuningCoeff_def (σ δ₁ ξ₀ : ℝ) :
    intraDetuningCoeff σ δ₁ ξ₀ = σ - δ₁ * ξ₀ / 2 := by rfl

/-- Evaluation of `intraDetuningCoeff`. -/
@[simp, grind =]
theorem intraDetuningCoeff_apply (σ δ₁ ξ₀ : ℝ) :
    intraDetuningCoeff σ δ₁ ξ₀ = σ - δ₁ * ξ₀ / 2 := by rfl

/-- Intra-well effective cubic modulation coefficient `5 η² / (12 ω₀³) - 3 γ / (8 ω₀)`. -/
noncomputable def intraNonlinCoeff (η γ ω₀ : ℝ) : ℝ :=
  5 * η ^ 2 / (12 * ω₀ ^ 3) - 3 * γ / (8 * ω₀)

/-- Definitional unfolding of `intraNonlinCoeff`. -/
theorem intraNonlinCoeff_def (η γ ω₀ : ℝ) :
    intraNonlinCoeff η γ ω₀ = 5 * η ^ 2 / (12 * ω₀ ^ 3) - 3 * γ / (8 * ω₀) := by rfl

/-- Evaluation of `intraNonlinCoeff`. -/
@[simp, grind =]
theorem intraNonlinCoeff_apply (η γ ω₀ : ℝ) :
    intraNonlinCoeff η γ ω₀ = 5 * η ^ 2 / (12 * ω₀ ^ 3) - 3 * γ / (8 * ω₀) := by rfl

/-- Right-hand side of the intra-well amplitude modulation equation `D₂ a`. -/
noncomputable def intraAmpRHS (δ₁ δ₂ ξ₀Bar gWave ω₀ a ψ : ℝ) : ℝ :=
  -(intraDampingCoeff δ₁ δ₂ ξ₀Bar * a) + gWave / (2 * ω₀) * Real.sin ψ

/-- Definitional unfolding of `intraAmpRHS`. -/
theorem intraAmpRHS_def (δ₁ δ₂ ξ₀Bar gWave ω₀ a ψ : ℝ) : intraAmpRHS δ₁ δ₂ ξ₀Bar gWave ω₀ a ψ =
    -(intraDampingCoeff δ₁ δ₂ ξ₀Bar * a) + gWave / (2 * ω₀) * Real.sin ψ := by rfl

/-- Evaluation of `intraAmpRHS`. -/
@[simp, grind =]
theorem intraAmpRHS_apply (δ₁ δ₂ ξ₀Bar gWave ω₀ a ψ : ℝ) : intraAmpRHS δ₁ δ₂ ξ₀Bar gWave ω₀ a ψ =
    -(intraDampingCoeff δ₁ δ₂ ξ₀Bar * a) + gWave / (2 * ω₀) * Real.sin ψ := by rfl

/-- Right-hand side of the intra-well phase modulation equation `a D₂ ψ`. -/
noncomputable def intraPhaseRHS (σ δ₁ ξ₀ η γ gWave ω₀ a ψ : ℝ) : ℝ :=
  intraDetuningCoeff σ δ₁ ξ₀ * a + intraNonlinCoeff η γ ω₀ * a ^ 3 +
    gWave / (2 * ω₀) * Real.cos ψ

/-- Definitional unfolding of `intraPhaseRHS`. -/
theorem intraPhaseRHS_def (σ δ₁ ξ₀ η γ gWave ω₀ a ψ : ℝ) :
    intraPhaseRHS σ δ₁ ξ₀ η γ gWave ω₀ a ψ = intraDetuningCoeff σ δ₁ ξ₀ * a +
      intraNonlinCoeff η γ ω₀ * a ^ 3 + gWave / (2 * ω₀) * Real.cos ψ := by rfl

/-- Evaluation of `intraPhaseRHS`. -/
@[simp, grind =]
theorem intraPhaseRHS_apply (σ δ₁ ξ₀ η γ gWave ω₀ a ψ : ℝ) :
    intraPhaseRHS σ δ₁ ξ₀ η γ gWave ω₀ a ψ = intraDetuningCoeff σ δ₁ ξ₀ * a +
      intraNonlinCoeff η γ ω₀ * a ^ 3 + gWave / (2 * ω₀) * Real.cos ψ := by rfl

/-- Derivative of the polar amplitude-phase ansatz `A(T₂) = (a(T₂) / 2) exp(i β(T₂))` and
phase relation `ψ(T₂) = σ T₂ - β(T₂)`. -/
theorem hasDerivAt_intraPolar {a β : ℝ → ℝ} {da dβ σ T₂ : ℝ}
    (ha : HasDerivAt a da T₂) (hβ : HasDerivAt β dβ T₂) :
    HasDerivAt (fun s : ℝ ↦ ((a s / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (β s : ℂ)))
      ((((da / 2 : ℝ) : ℂ) + Complex.I * ((a T₂ / 2 : ℝ) : ℂ) * (dβ : ℂ)) *
        Complex.exp (Complex.I * (β T₂ : ℂ))) T₂ ∧
      HasDerivAt (fun s : ℝ ↦ σ * s - β s) (σ - dβ) T₂ := by
  have ha_c : HasDerivAt (fun s : ℝ ↦ ((a s / 2 : ℝ) : ℂ)) ((da / 2 : ℝ) : ℂ) T₂ :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt T₂ (ha.div_const 2)
  have hβ_c : HasDerivAt (fun s : ℝ ↦ Complex.I * (β s : ℂ)) (Complex.I * (dβ : ℂ)) T₂ := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt T₂ hβ).const_mul Complex.I
  have hexp := (Complex.hasDerivAt_exp _).comp T₂ hβ_c
  have hs : HasDerivAt (fun s : ℝ ↦ σ * s) σ T₂ := by simpa using (hasDerivAt_id T₂).const_mul σ
  refine ⟨(ha_c.mul hexp).congr_deriv ?_, hs.sub hβ⟩
  simp only [Function.comp_apply]; ring

/-- Exact equivalence between vanishing of the complex intra-well secular residual and the
polar amplitude and phase modulation equations. -/
theorem intra_secular_eq_zero_iff_modulation {ω₀ : ℝ} (hω₀ : ω₀ ≠ 0)
    (δ₁ δ₂ ξ₀ ξ₀Bar η γ gWave σ T₂ a da β dβ : ℝ) :
    let A : ℂ := ((a / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (β : ℂ))
    let dA : ℂ :=
      (((da / 2 : ℝ) : ℂ) + Complex.I * ((a / 2 : ℝ) : ℂ) * (dβ : ℂ)) *
        Complex.exp (Complex.I * (β : ℂ))
    let ψ : ℝ := σ * T₂ - β
    let dψ : ℝ := σ - dβ
    intraSecularResidual ω₀ δ₁ δ₂ ξ₀ ξ₀Bar η γ gWave σ T₂ A dA = 0 ↔
      da = intraAmpRHS δ₁ δ₂ ξ₀Bar gWave ω₀ a ψ ∧
        a * dψ = intraPhaseRHS σ δ₁ ξ₀ η γ gWave ω₀ a ψ := by
  dsimp only
  set Eβ := Complex.exp (Complex.I * (β : ℂ))
  set ψ := σ * T₂ - β
  have hEβ_ne : Eβ ≠ 0 := Complex.exp_ne_zero _
  have hconj : starRingEnd ℂ Eβ = Eβ⁻¹ := exp_I_mul_conj β
  have hphase : Complex.exp (Complex.I * (σ : ℂ) * (T₂ : ℂ)) * Eβ⁻¹ =
      Complex.exp (((ψ : ℝ) : ℂ) * Complex.I) := by
    dsimp only [Eβ, ψ]; rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
  have h4 : (-2 * Complex.I * (ω₀ : ℂ) *
        ((((da / 2 : ℝ) : ℂ) + Complex.I * ((a / 2 : ℝ) : ℂ) * (dβ : ℂ)) * Eβ) -
      (δ₁ : ℂ) * (ω₀ : ℂ) * ((ξ₀ : ℂ) + Complex.I * (ξ₀Bar : ℂ)) * (((a / 2 : ℝ) : ℂ) * Eβ) -
      Complex.I * (ω₀ : ℂ) * (δ₂ : ℂ) * (((a / 2 : ℝ) : ℂ) * Eβ) +
      ((10 * η ^ 2 / (3 * ω₀ ^ 2) - 3 * γ : ℝ) : ℂ) * (((a / 2 : ℝ) : ℂ) * Eβ) ^ 2 *
        starRingEnd ℂ (((a / 2 : ℝ) : ℂ) * Eβ)) * Eβ⁻¹ =
      -2 * Complex.I * (ω₀ : ℂ) * (((da / 2 : ℝ) : ℂ) + Complex.I * ((a / 2 : ℝ) : ℂ) * (dβ : ℂ)) -
      (δ₁ : ℂ) * (ω₀ : ℂ) * ((ξ₀ : ℂ) + Complex.I * (ξ₀Bar : ℂ)) * ((a / 2 : ℝ) : ℂ) -
      Complex.I * (ω₀ : ℂ) * (δ₂ : ℂ) * ((a / 2 : ℝ) : ℂ) +
      ((10 * η ^ 2 / (3 * ω₀ ^ 2) - 3 * γ : ℝ) : ℂ) * ((a ^ 3 / 8 : ℝ) : ℂ) := by
    simp only [map_mul, Complex.conj_ofReal, hconj]
    push_cast; field_simp [hEβ_ne]; ring
  have hrot :
      intraSecularResidual ω₀ δ₁ δ₂ ξ₀ ξ₀Bar η γ gWave σ T₂ (((a / 2 : ℝ) : ℂ) * Eβ)
          ((((da / 2 : ℝ) : ℂ) + Complex.I * ((a / 2 : ℝ) : ℂ) * (dβ : ℂ)) * Eβ) * Eβ⁻¹ =
        ((ω₀ * (intraPhaseRHS σ δ₁ ξ₀ η γ gWave ω₀ a ψ - a * (σ - dβ)) : ℝ) : ℂ) +
          ((ω₀ * (intraAmpRHS δ₁ δ₂ ξ₀Bar gWave ω₀ a ψ - da) : ℝ) : ℂ) * Complex.I := by
    rw [intraSecularResidual_def, intraAmpRHS_def, intraPhaseRHS_def, intraDampingCoeff_def,
      intraDetuningCoeff_def, intraNonlinCoeff_def, add_mul, h4, mul_assoc ((gWave / 2 : ℝ) : ℂ),
      hphase, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    have hωc : (ω₀ : ℂ) ≠ 0 := by exact_mod_cast hω₀
    push_cast; field_simp [hωc]; ring_nf; rw [hI]; ring
  rw [← mul_eq_zero_iff_right (inv_ne_zero hEβ_ne), hrot, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im,
    mul_zero, sub_zero, add_zero, mul_one, zero_add, mul_eq_zero, or_iff_right hω₀, sub_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩⟩

/-- Exact intra-well softening nonlinearity identity under `ω₀² = 2 ωₙ²` and `η² = 9 γ ωₙ²`. -/
theorem intraNonlinCoeff_shifted_eq {η γ ω₀ ωn : ℝ} (hω₀ : ω₀ ≠ 0)
    (hω₀_sq : ω₀ ^ 2 = 2 * ωn ^ 2) (hη_sq : η ^ 2 = 9 * γ * ωn ^ 2) :
    intraNonlinCoeff η γ ω₀ = 3 * γ / (2 * ω₀) := by
  rw [intraNonlinCoeff_def]
  have hη_rel : η ^ 2 = 9 / 2 * γ * ω₀ ^ 2 := by rw [hη_sq, hω₀_sq]; ring
  rw [hη_rel]; field_simp [hω₀]; ring

/-- Strict positivity of `intraNonlinCoeff` for `γ > 0`, `ω₀ > 0`, yielding softening in the
backbone frequency-amplitude curve. -/
theorem intraNonlinCoeff_shifted_pos {η γ ω₀ ωn : ℝ} (hω₀ : 0 < ω₀) (hγ : 0 < γ)
    (hω₀_sq : ω₀ ^ 2 = 2 * ωn ^ 2) (hη_sq : η ^ 2 = 9 * γ * ωn ^ 2) :
    0 < intraNonlinCoeff η γ ω₀ := by
  rw [intraNonlinCoeff_shifted_eq hω₀.ne' hω₀_sq hη_sq]; positivity

/-- Steady-state intra-well frequency-response equation eliminating the phase `ψ`. -/
theorem intra_steady_state_frc {σ δ₁ δ₂ ξ₀ ξ₀Bar η γ gWave ω₀ a ψ : ℝ}
    (hamp : intraAmpRHS δ₁ δ₂ ξ₀Bar gWave ω₀ a ψ = 0)
    (hph : intraPhaseRHS σ δ₁ ξ₀ η γ gWave ω₀ a ψ = 0) :
    (gWave / (2 * ω₀)) ^ 2 =
      a ^ 2 * ((intraDampingCoeff δ₁ δ₂ ξ₀Bar) ^ 2 +
        (intraDetuningCoeff σ δ₁ ξ₀ + intraNonlinCoeff η γ ω₀ * a ^ 2) ^ 2) := by
  rw [intraAmpRHS_def] at hamp; rw [intraPhaseRHS_def] at hph
  have hsin : gWave / (2 * ω₀) * Real.sin ψ = intraDampingCoeff δ₁ δ₂ ξ₀Bar * a := by linarith
  have hcos : gWave / (2 * ω₀) * Real.cos ψ =
      -(intraDetuningCoeff σ δ₁ ξ₀ * a + intraNonlinCoeff η γ ω₀ * a ^ 3) := by linarith
  calc
    (gWave / (2 * ω₀)) ^ 2 = (gWave / (2 * ω₀)) ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by
        rw [Real.sin_sq_add_cos_sq, mul_one]
    _ = (gWave / (2 * ω₀) * Real.sin ψ) ^ 2 + (gWave / (2 * ω₀) * Real.cos ψ) ^ 2 := by ring
    _ = _ := by rw [hsin, hcos]; ring

private lemma exists_cos_sin_eq_of_sq_add_sq {F x₀ y₀ : ℝ} (hF : F ≠ 0)
    (hsq : F ^ 2 = x₀ ^ 2 + y₀ ^ 2) :
    ∃ ψ : ℝ, F * Real.cos ψ = x₀ ∧ F * Real.sin ψ = y₀ := by
  set z : ℂ := ((x₀ / F : ℝ) : ℂ) + ((y₀ / F : ℝ) : ℂ) * Complex.I
  have hnsq : Complex.normSq z = 1 := by
    dsimp only [z]; rw [Complex.normSq_add_mul_I]; field_simp [hF]; linarith
  have hexp := Complex.norm_mul_exp_arg_mul_I z
  rw [Complex.norm_def, hnsq, Real.sqrt_one, Complex.ofReal_one, one_mul, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hexp
  have hre := congr_arg Complex.re hexp
  have him := congr_arg Complex.im hexp
  simp only [z, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, add_zero, zero_add,
    mul_one] at hre him
  exact ⟨Complex.arg z, by rw [hre]; field_simp [hF], by rw [him]; field_simp [hF]⟩

/-- Converse to the intra-well frequency-response equation: any amplitude solving the FRC with
nonzero excitation admits a phase solving both steady-state modulation equations. -/
theorem exists_phase_intra_steady_state {σ δ₁ δ₂ ξ₀ ξ₀Bar η γ gWave ω₀ a : ℝ}
    (hg : gWave ≠ 0) (hω₀ : ω₀ ≠ 0)
    (hfrc : (gWave / (2 * ω₀)) ^ 2 =
      a ^ 2 * ((intraDampingCoeff δ₁ δ₂ ξ₀Bar) ^ 2 +
        (intraDetuningCoeff σ δ₁ ξ₀ + intraNonlinCoeff η γ ω₀ * a ^ 2) ^ 2)) :
    ∃ ψ : ℝ, intraAmpRHS δ₁ δ₂ ξ₀Bar gWave ω₀ a ψ = 0 ∧
      intraPhaseRHS σ δ₁ ξ₀ η γ gWave ω₀ a ψ = 0 := by
  have hF : gWave / (2 * ω₀) ≠ 0 := div_ne_zero hg (mul_ne_zero two_ne_zero hω₀)
  have hsq : (gWave / (2 * ω₀)) ^ 2 =
      (-(intraDetuningCoeff σ δ₁ ξ₀ * a + intraNonlinCoeff η γ ω₀ * a ^ 3)) ^ 2 +
        (intraDampingCoeff δ₁ δ₂ ξ₀Bar * a) ^ 2 := by rw [hfrc]; ring
  obtain ⟨ψ, hcos, hsin⟩ := exists_cos_sin_eq_of_sq_add_sq hF hsq
  exact ⟨ψ, by rw [intraAmpRHS_def, hsin]; ring, by rw [intraPhaseRHS_def, hcos]; ring⟩

/-! ### Global inter-well multiple-scales expansion -/

/-- Exact inter-well frequency-splitting identity under `ω_N² = -ωₙ² + σ₁` and
`Ω² = ω_N² + ε² σ₂`. -/
theorem interwell_freq_splitting {ωN ωn Ω ε σ₁ σ₂ : ℝ}
    (h1 : ωN ^ 2 = -ωn ^ 2 + σ₁) (h2 : Ω ^ 2 = ωN ^ 2 + ε ^ 2 * σ₂) :
    -ωn ^ 2 = Ω ^ 2 - (ωN ^ 2 + ωn ^ 2) - (Ω ^ 2 - ωN ^ 2) ∧
      -ωn ^ 2 = Ω ^ 2 - σ₁ - ε ^ 2 * σ₂ := by constructor <;> linarith

/-- Inter-well circuit transfer function `Γ₂(Ω, θ)`. -/
noncomputable def interGamma2 (Ω θ : ℝ) : ℂ :=
  ((Ω : ℂ) ^ 2 + Complex.I * (θ : ℂ) * (Ω : ℂ)) / ((Ω : ℂ) ^ 2 + (θ : ℂ) ^ 2)

/-- Definitional unfolding of `interGamma2`. -/
theorem interGamma2_def (Ω θ : ℝ) : interGamma2 Ω θ =
    ((Ω : ℂ) ^ 2 + Complex.I * (θ : ℂ) * (Ω : ℂ)) / ((Ω : ℂ) ^ 2 + (θ : ℂ) ^ 2) := by rfl

/-- Evaluation of `interGamma2`. -/
@[simp, grind =]
theorem interGamma2_apply (Ω θ : ℝ) : interGamma2 Ω θ =
    ((Ω : ℂ) ^ 2 + Complex.I * (θ : ℂ) * (Ω : ℂ)) / ((Ω : ℂ) ^ 2 + (θ : ℂ) ^ 2) := by rfl

/-- `interGamma2` coincides with `intraGamma0`. -/
theorem interGamma2_eq_intraGamma0 (Ω θ : ℝ) : interGamma2 Ω θ = intraGamma0 Ω θ := by rfl

/-- Algebraic transfer identity `(i Ω + θ) Γ₂(Ω, θ) = i Ω`. -/
theorem mul_interGamma2 {Ω θ : ℝ} (h : Ω ^ 2 + θ ^ 2 ≠ 0) :
    (Complex.I * (Ω : ℂ) + (θ : ℂ)) * interGamma2 Ω θ = Complex.I * (Ω : ℂ) :=
  mul_intraGamma0 h

/-- Leading-order inter-well displacement `Y₀(T₀) = 2 Re(A exp(i Ω T₀))`. -/
noncomputable def interY0 (A : ℂ) (Ω T₀ : ℝ) : ℝ :=
  2 * (A * Complex.exp (Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re

/-- Definitional unfolding of `interY0`. -/
theorem interY0_def (A : ℂ) (Ω T₀ : ℝ) :
    interY0 A Ω T₀ = 2 * (A * Complex.exp (Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re := by rfl

/-- Evaluation of `interY0`. -/
@[simp, grind =]
theorem interY0_apply (A : ℂ) (Ω T₀ : ℝ) :
    interY0 A Ω T₀ = 2 * (A * Complex.exp (Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re := by rfl

/-- Leading-order inter-well voltage `v₀(T₀) = 2 Re(Γ₂ A exp(i Ω T₀))`. -/
noncomputable def interV0 (A : ℂ) (Ω θ T₀ : ℝ) : ℝ :=
  2 * (interGamma2 Ω θ * A * Complex.exp (Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re

/-- Definitional unfolding of `interV0`. -/
theorem interV0_def (A : ℂ) (Ω θ T₀ : ℝ) : interV0 A Ω θ T₀ =
    2 * (interGamma2 Ω θ * A * Complex.exp (Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re := by rfl

/-- Evaluation of `interV0`. -/
@[simp, grind =]
theorem interV0_apply (A : ℂ) (Ω θ T₀ : ℝ) : interV0 A Ω θ T₀ =
    2 * (interGamma2 Ω θ * A * Complex.exp (Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re := by rfl

/-- First-order inter-well third-harmonic correction `Y₁(T₀)`. -/
noncomputable def interY1 (A : ℂ) (γ Ω T₀ : ℝ) : ℝ :=
  2 * (((γ / (8 * Ω ^ 2) : ℝ) : ℂ) * A ^ 3 *
    Complex.exp (3 * Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re

/-- Definitional unfolding of `interY1`. -/
theorem interY1_def (A : ℂ) (γ Ω T₀ : ℝ) : interY1 A γ Ω T₀ =
    2 * (((γ / (8 * Ω ^ 2) : ℝ) : ℂ) * A ^ 3 *
      Complex.exp (3 * Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re := by rfl

/-- Evaluation of `interY1`. -/
@[simp, grind =]
theorem interY1_apply (A : ℂ) (γ Ω T₀ : ℝ) : interY1 A γ Ω T₀ =
    2 * (((γ / (8 * Ω ^ 2) : ℝ) : ℂ) * A ^ 3 *
      Complex.exp (3 * Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re := by rfl

/-- Second-order inter-well third- and fifth-harmonic correction `Y₂(T₀)`. -/
noncomputable def interY2 (A : ℂ) (γ Ω T₀ : ℝ) : ℝ :=
  2 * (((3 * γ ^ 2 / (64 * Ω ^ 4) : ℝ) : ℂ) * A ^ 4 * starRingEnd ℂ A *
      Complex.exp (3 * Complex.I * (Ω : ℂ) * (T₀ : ℂ)) +
    ((γ ^ 2 / (64 * Ω ^ 4) : ℝ) : ℂ) * A ^ 5 *
      Complex.exp (5 * Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re

/-- Definitional unfolding of `interY2`. -/
theorem interY2_def (A : ℂ) (γ Ω T₀ : ℝ) : interY2 A γ Ω T₀ =
    2 * (((3 * γ ^ 2 / (64 * Ω ^ 4) : ℝ) : ℂ) * A ^ 4 * starRingEnd ℂ A *
        Complex.exp (3 * Complex.I * (Ω : ℂ) * (T₀ : ℂ)) +
      ((γ ^ 2 / (64 * Ω ^ 4) : ℝ) : ℂ) * A ^ 5 *
        Complex.exp (5 * Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re := by rfl

/-- Evaluation of `interY2`. -/
@[simp, grind =]
theorem interY2_apply (A : ℂ) (γ Ω T₀ : ℝ) : interY2 A γ Ω T₀ =
    2 * (((3 * γ ^ 2 / (64 * Ω ^ 4) : ℝ) : ℂ) * A ^ 4 * starRingEnd ℂ A *
        Complex.exp (3 * Complex.I * (Ω : ℂ) * (T₀ : ℂ)) +
      ((γ ^ 2 / (64 * Ω ^ 4) : ℝ) : ℂ) * A ^ 5 *
        Complex.exp (5 * Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re := by rfl

/-- First `T₀`-derivative of `interY0`. -/
theorem hasDerivAt_interY0 (A : ℂ) (Ω T₀ : ℝ) : HasDerivAt (interY0 A Ω)
    (2 * (Complex.I * (Ω : ℂ) * A * Complex.exp (Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re) T₀ :=
  hasDerivAt_intraZ0 A Ω T₀

/-- Second `T₀`-derivative of `interY0`, showing `D₀² Y₀ + Ω² Y₀ = 0`. -/
theorem hasDerivAt_interY0_second (A : ℂ) (Ω T₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deriv (interY0 A Ω) s) (-(Ω ^ 2 * interY0 A Ω T₀)) T₀ :=
  hasDerivAt_intraZ0_second A Ω T₀

/-- `interV0` solves `D₀ v₀ + θ v₀ = D₀ Y₀` whenever `Ω² + θ² ≠ 0`. -/
theorem hasDerivAt_interV0 (A : ℂ) {Ω θ : ℝ} (h : Ω ^ 2 + θ ^ 2 ≠ 0) (T₀ : ℝ) :
    HasDerivAt (interV0 A Ω θ) (deriv (interY0 A Ω) T₀ - θ * interV0 A Ω θ T₀) T₀ :=
  hasDerivAt_intraV0 A h T₀

/-- Exact match between `interV0` and `steadyVoltage` at `A = (a₀ / 2) exp(-i ψ₀)`. -/
theorem interV0_eq_steadyVoltage (Ω θ a₀ ψ₀ t : ℝ) :
    interV0 (((a₀ / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (ψ₀ : ℂ))) Ω θ t =
      steadyVoltage Ω θ a₀ ψ₀ t :=
  intraV0_eq_steadyVoltage Ω θ a₀ ψ₀ t

/-- Exact harmonic decomposition of `(ω_N² + ωₙ²) Y₀ - γ Y₀³` at order `ε¹`. -/
theorem inter_order1_cubic_harmonics (A : ℂ) (ωN ωn γ Ω T₀ : ℝ) :
    let E : ℂ := Complex.exp (Complex.I * (Ω : ℂ) * (T₀ : ℂ))
    let c₁ : ℂ := (((ωN ^ 2 + ωn ^ 2 : ℝ) : ℂ) - 3 * (γ : ℂ) * (Complex.normSq A : ℂ)) * A
    let c₃ : ℂ := -(γ : ℂ) * A ^ 3;
    (ωN ^ 2 + ωn ^ 2) * interY0 A Ω T₀ - γ * (interY0 A Ω T₀) ^ 3 =
      2 * (c₁ * E).re + 2 * (c₃ * E ^ 3).re := by
  dsimp only
  apply eq_two_re_add_two_re
  set E := Complex.exp (Complex.I * (Ω : ℂ) * (T₀ : ℂ))
  have hE : Complex.exp (Complex.I * (Ω : ℂ) * (T₀ : ℂ)) = E := rfl
  have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
  have hconjE : starRingEnd ℂ E = E⁻¹ := by
    dsimp only [E]; rw [mul_assoc, ← Complex.ofReal_mul, exp_I_mul_conj]
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
    show (interY0 A Ω T₀ : ℂ) = A * E + starRingEnd ℂ A * E⁻¹ by
      rw [show interY0 A Ω T₀ = intraZ0 A Ω T₀ from rfl, intraZ0_eq_add_conj, hE]]
  simp only [map_mul, map_sub, map_neg, map_pow, map_ofNat, Complex.conj_ofReal,
    Complex.conj_conj, hconjE, ← Complex.mul_conj A]
  push_cast; field_simp [hE_ne]; ring

/-- Inter-well order-`ε¹` backbone solvability: for `A ≠ 0`, the fundamental secular coefficient
of `(ω_N² + ωₙ²) Y₀ - γ Y₀³` vanishes iff `ω_N² + ωₙ² = 3 γ |A|²`. -/
theorem inter_order1_backbone_iff {A : ℂ} (hA : A ≠ 0) (ωN ωn γ : ℝ) :
    ((((ωN ^ 2 + ωn ^ 2 : ℝ) : ℂ) - 3 * (γ : ℂ) * (Complex.normSq A : ℂ)) * A = 0) ↔
      ωN ^ 2 + ωn ^ 2 = 3 * γ * Complex.normSq A := by
  rw [mul_eq_zero, or_iff_left hA, sub_eq_zero]
  exact_mod_cast Iff.rfl

/-- Second `T₀`-derivative of `interY1`, verifying `D₀² Y₁ + Ω² Y₁ = -γ (2 Re(A³ e^{3 i Ω T₀}))`
for `Ω ≠ 0`. -/
theorem hasDerivAt_interY1_second (A : ℂ) (γ : ℝ) {Ω : ℝ} (hΩ : Ω ≠ 0) (T₀ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deriv (interY1 A γ Ω) s)
      (-(Ω ^ 2 * interY1 A γ Ω T₀) -
        γ * (2 * (A ^ 3 * Complex.exp (3 * Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re)) T₀ := by
  have h3c : ((3 : ℝ) : ℂ) = 3 := by norm_num
  have hfn : interY1 A γ Ω = fun s : ℝ ↦ 2 * ((((γ / (8 * Ω ^ 2) : ℝ) : ℂ) * A ^ 3) *
      Complex.exp (((3 : ℝ) : ℂ) * Complex.I * (Ω : ℂ) * (s : ℂ))).re := by
    ext s; rw [interY1_def, h3c]
  rw [hfn]
  refine (hasDerivAt_harm_second (((γ / (8 * Ω ^ 2) : ℝ) : ℂ) * A ^ 3) 3 Ω T₀).congr_deriv ?_
  simp only [mul_assoc (((γ / (8 * Ω ^ 2) : ℝ) : ℂ)), Complex.re_ofReal_mul, h3c]
  field_simp [hΩ]; ring

/-- Exact harmonic decomposition of `(3 γ |A|²) Y₁ - 3 γ Y₀² Y₁` at order `ε²`, extracting
the secular `e^{i Ω T₀}` coefficient `-(3 γ² / (8 Ω²)) A³ Ā²` and the third- and
fifth-harmonic terms driving `interY2`. -/
theorem inter_order2_cubic_harmonics (A : ℂ) (γ Ω T₀ : ℝ) :
    let E : ℂ := Complex.exp (Complex.I * (Ω : ℂ) * (T₀ : ℂ))
    let c₁ : ℂ := -((3 * γ ^ 2 / (8 * Ω ^ 2) : ℝ) : ℂ) * A ^ 3 * starRingEnd ℂ A ^ 2
    let c₃ : ℂ := -((3 * γ ^ 2 / (8 * Ω ^ 2) : ℝ) : ℂ) * A ^ 4 * starRingEnd ℂ A
    let c₅ : ℂ := -((3 * γ ^ 2 / (8 * Ω ^ 2) : ℝ) : ℂ) * A ^ 5;
    3 * γ * Complex.normSq A * interY1 A γ Ω T₀ - 3 * γ * (interY0 A Ω T₀) ^ 2 * interY1 A γ Ω T₀ =
      2 * (c₁ * E).re + 2 * (c₃ * E ^ 3).re + 2 * (c₅ * E ^ 5).re := by
  dsimp only
  apply eq_two_re_add_two_re_add
  set E := Complex.exp (Complex.I * (Ω : ℂ) * (T₀ : ℂ))
  have hE : Complex.exp (Complex.I * (Ω : ℂ) * (T₀ : ℂ)) = E := rfl
  have hE_ne : E ≠ 0 := Complex.exp_ne_zero _
  have hconjE : starRingEnd ℂ E = E⁻¹ := by
    dsimp only [E]; rw [mul_assoc, ← Complex.ofReal_mul, exp_I_mul_conj]
  have hE3 : Complex.exp (3 * Complex.I * (Ω : ℂ) * (T₀ : ℂ)) = E ^ 3 := by
    dsimp only [E]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hy1c : (interY1 A γ Ω T₀ : ℂ) = ((γ / (8 * Ω ^ 2) : ℝ) : ℂ) * A ^ 3 * E ^ 3 +
      ((γ / (8 * Ω ^ 2) : ℝ) : ℂ) * starRingEnd ℂ A ^ 3 * E⁻¹ ^ 3 := by
    rw [interY1_def, hE3]
    have hadd := Complex.add_conj (((γ / (8 * Ω ^ 2) : ℝ) : ℂ) * A ^ 3 * E ^ 3)
    rw [map_mul, map_mul, Complex.conj_ofReal, map_pow, map_pow, hconjE] at hadd
    exact hadd.symm.trans (by ring)
  rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow, hy1c,
    show (interY0 A Ω T₀ : ℂ) = A * E + starRingEnd ℂ A * E⁻¹ by
      rw [show interY0 A Ω T₀ = intraZ0 A Ω T₀ from rfl, intraZ0_eq_add_conj, hE]]
  simp only [map_mul, map_neg, map_pow, Complex.conj_ofReal, Complex.conj_conj, hconjE,
    ← Complex.mul_conj A]
  push_cast; field_simp [hE_ne]; ring

/-- Second `T₀`-derivative of `interY2`, verifying that `D₀² Y₂ + Ω² Y₂` cancels the non-secular
third- and fifth-harmonic terms of `(3 γ |A|²) Y₁ - 3 γ Y₀² Y₁` for `Ω ≠ 0`. -/
theorem hasDerivAt_interY2_second (A : ℂ) (γ : ℝ) {Ω : ℝ} (hΩ : Ω ≠ 0) (T₀ : ℝ) :
    let c₃ : ℂ := -((3 * γ ^ 2 / (8 * Ω ^ 2) : ℝ) : ℂ) * A ^ 4 * starRingEnd ℂ A
    let c₅ : ℂ := -((3 * γ ^ 2 / (8 * Ω ^ 2) : ℝ) : ℂ) * A ^ 5;
    HasDerivAt (fun s : ℝ ↦ deriv (interY2 A γ Ω) s)
      (-(Ω ^ 2 * interY2 A γ Ω T₀) +
        2 * (c₃ * Complex.exp (3 * Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re +
        2 * (c₅ * Complex.exp (5 * Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re) T₀ := by
  dsimp only
  set B₃ := ((3 * γ ^ 2 / (64 * Ω ^ 4) : ℝ) : ℂ) * A ^ 4 * starRingEnd ℂ A
  set B₅ := ((γ ^ 2 / (64 * Ω ^ 4) : ℝ) : ℂ) * A ^ 5
  have h3c : ((3 : ℝ) : ℂ) = 3 := by norm_num
  have h5c : ((5 : ℝ) : ℂ) = 5 := by norm_num
  have hsplit : interY2 A γ Ω = fun s : ℝ ↦
      2 * (B₃ * Complex.exp (((3 : ℝ) : ℂ) * Complex.I * (Ω : ℂ) * (s : ℂ))).re +
        2 * (B₅ * Complex.exp (((5 : ℝ) : ℂ) * Complex.I * (Ω : ℂ) * (s : ℂ))).re := by
    ext s; rw [interY2_def, Complex.add_re, mul_add, h3c, h5c]
  have hderiv_add : (fun s : ℝ ↦ deriv (interY2 A γ Ω) s) = fun s : ℝ ↦
      deriv (fun u : ℝ ↦
        2 * (B₃ * Complex.exp (((3 : ℝ) : ℂ) * Complex.I * (Ω : ℂ) * (u : ℂ))).re) s +
      deriv (fun u : ℝ ↦
        2 * (B₅ * Complex.exp (((5 : ℝ) : ℂ) * Complex.I * (Ω : ℂ) * (u : ℂ))).re) s := by
    ext s
    have hd : deriv (interY2 A γ Ω) s = _ :=
      (by rw [hsplit]; exact (hasDerivAt_harm B₃ 3 Ω s).add (hasDerivAt_harm B₅ 5 Ω s) :
        HasDerivAt (interY2 A γ Ω) _ s).deriv
    rw [hd, (hasDerivAt_harm B₃ 3 Ω s).deriv, (hasDerivAt_harm B₅ 5 Ω s).deriv]
  rw [hderiv_add]
  refine ((hasDerivAt_harm_second B₃ 3 Ω T₀).add (hasDerivAt_harm_second B₅ 5 Ω T₀)).congr_deriv ?_
  have hc3 : (-((3 * γ ^ 2 / (8 * Ω ^ 2) : ℝ) : ℂ) * A ^ 4 * starRingEnd ℂ A *
        Complex.exp (3 * Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re =
      (-8 * Ω ^ 2) * (B₃ * Complex.exp (((3 : ℝ) : ℂ) * Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re := by
    rw [← Complex.re_ofReal_mul]; congr 1; dsimp only [B₃]; rw [h3c]; push_cast
    field_simp [hΩ]; ring
  have hc5 : (-((3 * γ ^ 2 / (8 * Ω ^ 2) : ℝ) : ℂ) * A ^ 5 *
        Complex.exp (5 * Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re =
      (-24 * Ω ^ 2) * (B₅ * Complex.exp (((5 : ℝ) : ℂ) * Complex.I * (Ω : ℂ) * (T₀ : ℂ))).re := by
    rw [← Complex.re_ofReal_mul]; congr 1; dsimp only [B₅]; rw [h5c]; push_cast
    field_simp [hΩ]; ring
  rw [hc3, hc5, hsplit]; ring

private lemma polar_pow_exp_re (a₀ Ω ψ₀ t : ℝ) (n : ℕ) :
    ((((a₀ / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (ψ₀ : ℂ))) ^ n *
      Complex.exp ((n : ℂ) * Complex.I * (Ω : ℂ) * (t : ℂ))).re =
      (a₀ / 2) ^ n * Real.cos (n * (Ω * t - ψ₀)) := by
  rw [mul_pow, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add, ← Complex.ofReal_pow]
  have hexp : (n : ℂ) * (-Complex.I * (ψ₀ : ℂ)) + (n : ℂ) * Complex.I * (Ω : ℂ) * (t : ℂ) =
      (((n : ℝ) * (Ω * t - ψ₀) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, ofReal_mul_exp_re]

/-- Exact match between the three-term inter-well expansion `Y₀ + Y₁ + Y₂` at
`A = (a₀ / 2) exp(-i ψ₀)` and `oddHarmonicResponse`. -/
theorem inter_expansion_eq_oddHarmonicResponse (a₀ Ω ψ₀ γ t : ℝ) :
    let A : ℂ := ((a₀ / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (ψ₀ : ℂ))
    interY0 A Ω t + interY1 A γ Ω t + interY2 A γ Ω t =
      oddHarmonicResponse a₀ (γ / (32 * Ω ^ 2) * a₀ ^ 3 + 3 * γ ^ 2 / (1024 * Ω ^ 4) * a₀ ^ 5)
        (γ ^ 2 / (1024 * Ω ^ 4) * a₀ ^ 5) Ω ψ₀ t := by
  dsimp only
  set A := ((a₀ / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (ψ₀ : ℂ))
  have hy0 : interY0 A Ω t = a₀ * Real.cos (Ω * t - ψ₀) := intraZ0_polar_eq a₀ Ω ψ₀ t
  have hconj : starRingEnd ℂ A = ((a₀ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (ψ₀ : ℂ)) := by
    simp only [A, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_neg, Complex.conj_I]
    ring_nf
  have hre3 : (A ^ 3 * Complex.exp (3 * Complex.I * (Ω : ℂ) * (t : ℂ))).re =
      (a₀ ^ 3 / 8) * Real.cos (3 * (Ω * t - ψ₀)) := by
    have h := polar_pow_exp_re a₀ Ω ψ₀ t 3
    have h3c : ((3 : ℕ) : ℂ) = 3 := by norm_num
    have h3r : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [h3c, h3r] at h
    dsimp only [A]; rw [h]; ring
  have hre3' : (A ^ 4 * starRingEnd ℂ A * Complex.exp (3 * Complex.I * (Ω : ℂ) * (t : ℂ))).re =
      (a₀ ^ 5 / 32) * Real.cos (3 * (Ω * t - ψ₀)) := by
    have hmul : A ^ 4 * starRingEnd ℂ A * Complex.exp (3 * Complex.I * (Ω : ℂ) * (t : ℂ)) =
        ((a₀ ^ 5 / 32 : ℝ) : ℂ) * Complex.exp (((3 * (Ω * t - ψ₀) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [A]; rw [hconj, mul_pow, ← Complex.exp_nat_mul]
      have harg : (4 : ℕ) * (-Complex.I * (ψ₀ : ℂ)) + Complex.I * (ψ₀ : ℂ) +
          3 * Complex.I * (Ω : ℂ) * (t : ℂ) =
          (((3 * (Ω * t - ψ₀) : ℝ) : ℂ) * Complex.I) := by
        simp only [Nat.cast_ofNat]; push_cast; ring
      calc
        ((a₀ / 2 : ℝ) : ℂ) ^ 4 * Complex.exp ((4 : ℕ) * (-Complex.I * (ψ₀ : ℂ))) *
            (((a₀ / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (ψ₀ : ℂ))) *
            Complex.exp (3 * Complex.I * (Ω : ℂ) * (t : ℂ))
          = ((a₀ ^ 5 / 32 : ℝ) : ℂ) *
              Complex.exp ((4 : ℕ) * (-Complex.I * (ψ₀ : ℂ)) + Complex.I * (ψ₀ : ℂ) +
                3 * Complex.I * (Ω : ℂ) * (t : ℂ)) := by
            rw [Complex.exp_add, Complex.exp_add]; push_cast; ring
        _ = _ := by rw [harg]
    rw [hmul, ofReal_mul_exp_re]
  have hre5 : (A ^ 5 * Complex.exp (5 * Complex.I * (Ω : ℂ) * (t : ℂ))).re =
      (a₀ ^ 5 / 32) * Real.cos (5 * (Ω * t - ψ₀)) := by
    have h := polar_pow_exp_re a₀ Ω ψ₀ t 5
    have h5c : ((5 : ℕ) : ℂ) = 5 := by norm_num
    have h5r : ((5 : ℕ) : ℝ) = 5 := by norm_num
    rw [h5c, h5r] at h
    dsimp only [A]; rw [h]; ring
  rw [hy0, interY1_def, interY2_def, oddHarmonicResponse_def,
    mul_assoc (((γ / (8 * Ω ^ 2) : ℝ) : ℂ)), Complex.re_ofReal_mul, hre3, Complex.add_re,
    mul_assoc (((3 * γ ^ 2 / (64 * Ω ^ 4) : ℝ) : ℂ)),
    mul_assoc (((3 * γ ^ 2 / (64 * Ω ^ 4) : ℝ) : ℂ)),
    mul_assoc (((γ ^ 2 / (64 * Ω ^ 4) : ℝ) : ℂ)), Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    hre3', hre5]; ring

/-- At `Ω = ωₙ`, `Y₀ + Y₁ + Y₂` matches `interWellResponse` identically. -/
theorem inter_expansion_eq_interWellResponse_at_wn (a₀ ωn ψ₀ γ t : ℝ) :
    let A : ℂ := ((a₀ / 2 : ℝ) : ℂ) * Complex.exp (-Complex.I * (ψ₀ : ℂ))
    interY0 A ωn t + interY1 A γ ωn t + interY2 A γ ωn t =
      interWellResponse a₀ ωn ψ₀ γ ωn t := by
  dsimp only
  rw [inter_expansion_eq_oddHarmonicResponse, ← interWellResponse_eq_oddHarmonicResponse]

/-- Complex second-order inter-well secular-elimination residual. -/
noncomputable def interSecularResidual (Ω ωn δ₁ δ₂ ξ ξBar γ fWave : ℝ) (A dA : ℂ) : ℂ :=
  -2 * Complex.I * (Ω : ℂ) * dA -
    (δ₁ : ℂ) * (Ω : ℂ) * ((ξ : ℂ) + Complex.I * (ξBar : ℂ)) * A -
    Complex.I * (Ω : ℂ) * (δ₂ : ℂ) * A +
    (((Ω ^ 2 + ωn ^ 2 : ℝ) : ℂ) - 3 * (γ : ℂ) * (Complex.normSq A : ℂ)) * A -
    ((3 * γ ^ 2 / (8 * Ω ^ 2) : ℝ) : ℂ) * A ^ 3 * starRingEnd ℂ A ^ 2 + ((fWave / 2 : ℝ) : ℂ)

/-- Definitional unfolding of `interSecularResidual`. -/
theorem interSecularResidual_def (Ω ωn δ₁ δ₂ ξ ξBar γ fWave : ℝ) (A dA : ℂ) :
    interSecularResidual Ω ωn δ₁ δ₂ ξ ξBar γ fWave A dA =
      -2 * Complex.I * (Ω : ℂ) * dA -
        (δ₁ : ℂ) * (Ω : ℂ) * ((ξ : ℂ) + Complex.I * (ξBar : ℂ)) * A -
        Complex.I * (Ω : ℂ) * (δ₂ : ℂ) * A +
        (((Ω ^ 2 + ωn ^ 2 : ℝ) : ℂ) - 3 * (γ : ℂ) * (Complex.normSq A : ℂ)) * A -
        ((3 * γ ^ 2 / (8 * Ω ^ 2) : ℝ) : ℂ) * A ^ 3 * starRingEnd ℂ A ^ 2 +
        ((fWave / 2 : ℝ) : ℂ) := by rfl

/-- Evaluation of `interSecularResidual`. -/
@[simp, grind =]
theorem interSecularResidual_apply (Ω ωn δ₁ δ₂ ξ ξBar γ fWave : ℝ) (A dA : ℂ) :
    interSecularResidual Ω ωn δ₁ δ₂ ξ ξBar γ fWave A dA =
      -2 * Complex.I * (Ω : ℂ) * dA -
        (δ₁ : ℂ) * (Ω : ℂ) * ((ξ : ℂ) + Complex.I * (ξBar : ℂ)) * A -
        Complex.I * (Ω : ℂ) * (δ₂ : ℂ) * A +
        (((Ω ^ 2 + ωn ^ 2 : ℝ) : ℂ) - 3 * (γ : ℂ) * (Complex.normSq A : ℂ)) * A -
        ((3 * γ ^ 2 / (8 * Ω ^ 2) : ℝ) : ℂ) * A ^ 3 * starRingEnd ℂ A ^ 2 +
        ((fWave / 2 : ℝ) : ℂ) := by rfl

/-- Right-hand side of the inter-well amplitude modulation equation `ωRef D₂ a`. -/
noncomputable def interAmpRHS (ωRef δ₁ δ₂ ξBar fWave a ψ : ℝ) : ℝ :=
  -((ωRef * δ₁ * ξBar + ωRef * δ₂) / 2 * a) - fWave / 2 * Real.sin ψ

/-- Definitional unfolding of `interAmpRHS`. -/
theorem interAmpRHS_def (ωRef δ₁ δ₂ ξBar fWave a ψ : ℝ) : interAmpRHS ωRef δ₁ δ₂ ξBar fWave a ψ =
    -((ωRef * δ₁ * ξBar + ωRef * δ₂) / 2 * a) - fWave / 2 * Real.sin ψ := by rfl

/-- Evaluation of `interAmpRHS`. -/
@[simp, grind =]
theorem interAmpRHS_apply (ωRef δ₁ δ₂ ξBar fWave a ψ : ℝ) : interAmpRHS ωRef δ₁ δ₂ ξBar fWave a ψ =
    -((ωRef * δ₁ * ξBar + ωRef * δ₂) / 2 * a) - fWave / 2 * Real.sin ψ := by rfl

/-- Right-hand side of the inter-well phase modulation equation `ωRef a D₂ ψ`, parameterized by
reference frequency `ωRef` and radiation-shift factor `cXi`. -/
noncomputable def interPhaseRHS (ωRef Ω ωn δ₁ ξ cXi γ fWave a ψ : ℝ) : ℝ :=
  -((Ω ^ 2 + ωn ^ 2) / 2 - cXi / 2 * ωRef * δ₁ * ξ) * a +
    3 * γ / 8 * a ^ 3 + 3 * γ ^ 2 / (256 * ωRef ^ 2) * a ^ 5 - fWave / 2 * Real.cos ψ

/-- Definitional unfolding of `interPhaseRHS`. -/
theorem interPhaseRHS_def (ωRef Ω ωn δ₁ ξ cXi γ fWave a ψ : ℝ) :
    interPhaseRHS ωRef Ω ωn δ₁ ξ cXi γ fWave a ψ =
      -((Ω ^ 2 + ωn ^ 2) / 2 - cXi / 2 * ωRef * δ₁ * ξ) * a +
        3 * γ / 8 * a ^ 3 + 3 * γ ^ 2 / (256 * ωRef ^ 2) * a ^ 5 - fWave / 2 * Real.cos ψ := by rfl

/-- Evaluation of `interPhaseRHS`. -/
@[simp, grind =]
theorem interPhaseRHS_apply (ωRef Ω ωn δ₁ ξ cXi γ fWave a ψ : ℝ) :
    interPhaseRHS ωRef Ω ωn δ₁ ξ cXi γ fWave a ψ =
      -((Ω ^ 2 + ωn ^ 2) / 2 - cXi / 2 * ωRef * δ₁ * ξ) * a +
        3 * γ / 8 * a ^ 3 + 3 * γ ^ 2 / (256 * ωRef ^ 2) * a ^ 5 - fWave / 2 * Real.cos ψ := by rfl

/-- Derivative of the inter-well polar ansatz `A(T₂) = (a(T₂) / 2) exp(i ψ(T₂))`. -/
theorem hasDerivAt_interPolar {a ψ : ℝ → ℝ} {da dψ T₂ : ℝ}
    (ha : HasDerivAt a da T₂) (hψ : HasDerivAt ψ dψ T₂) :
    HasDerivAt (fun s : ℝ ↦ ((a s / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (ψ s : ℂ)))
      ((((da / 2 : ℝ) : ℂ) + Complex.I * ((a T₂ / 2 : ℝ) : ℂ) * (dψ : ℂ)) *
        Complex.exp (Complex.I * (ψ T₂ : ℂ))) T₂ :=
  (hasDerivAt_intraPolar (σ := 0) ha hψ).1

/-- Exact equivalence between vanishing of the complex inter-well secular residual and the
polar modulation equations with `ωRef = Ω` and `cXi = 1`. -/
theorem inter_secular_eq_zero_iff_modulation (Ω ωn δ₁ δ₂ ξ ξBar γ fWave a da ψ dψ : ℝ) :
    let A : ℂ := ((a / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (ψ : ℂ))
    let dA : ℂ := (((da / 2 : ℝ) : ℂ) + Complex.I * ((a / 2 : ℝ) : ℂ) * (dψ : ℂ)) *
      Complex.exp (Complex.I * (ψ : ℂ))
    interSecularResidual Ω ωn δ₁ δ₂ ξ ξBar γ fWave A dA = 0 ↔
      Ω * da = interAmpRHS Ω δ₁ δ₂ ξBar fWave a ψ ∧
        Ω * a * dψ = interPhaseRHS Ω Ω ωn δ₁ ξ 1 γ fWave a ψ := by
  dsimp only
  set Eψ := Complex.exp (Complex.I * (ψ : ℂ))
  have hEψ_ne : Eψ ≠ 0 := Complex.exp_ne_zero _
  have hconj : starRingEnd ℂ Eψ = Eψ⁻¹ := exp_I_mul_conj ψ
  have hphase : Eψ⁻¹ = Complex.exp (((-ψ : ℝ) : ℂ) * Complex.I) := by
    dsimp only [Eψ]; rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have hnsq : Complex.normSq (((a / 2 : ℝ) : ℂ) * Eψ) = a ^ 2 / 4 := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, normSq_exp_I_mul]; ring
  have h5 : (-2 * Complex.I * (Ω : ℂ) *
        ((((da / 2 : ℝ) : ℂ) + Complex.I * ((a / 2 : ℝ) : ℂ) * (dψ : ℂ)) * Eψ) -
      (δ₁ : ℂ) * (Ω : ℂ) * ((ξ : ℂ) + Complex.I * (ξBar : ℂ)) * (((a / 2 : ℝ) : ℂ) * Eψ) -
      Complex.I * (Ω : ℂ) * (δ₂ : ℂ) * (((a / 2 : ℝ) : ℂ) * Eψ) +
      (((Ω ^ 2 + ωn ^ 2 : ℝ) : ℂ) - 3 * (γ : ℂ) * ((a ^ 2 / 4 : ℝ) : ℂ)) *
        (((a / 2 : ℝ) : ℂ) * Eψ) -
      ((3 * γ ^ 2 / (8 * Ω ^ 2) : ℝ) : ℂ) * (((a / 2 : ℝ) : ℂ) * Eψ) ^ 3 *
        starRingEnd ℂ (((a / 2 : ℝ) : ℂ) * Eψ) ^ 2) * Eψ⁻¹ =
      -2 * Complex.I * (Ω : ℂ) * (((da / 2 : ℝ) : ℂ) + Complex.I * ((a / 2 : ℝ) : ℂ) * (dψ : ℂ)) -
      (δ₁ : ℂ) * (Ω : ℂ) * ((ξ : ℂ) + Complex.I * (ξBar : ℂ)) * ((a / 2 : ℝ) : ℂ) -
      Complex.I * (Ω : ℂ) * (δ₂ : ℂ) * ((a / 2 : ℝ) : ℂ) +
      (((Ω ^ 2 + ωn ^ 2 : ℝ) : ℂ) - 3 * (γ : ℂ) * ((a ^ 2 / 4 : ℝ) : ℂ)) * ((a / 2 : ℝ) : ℂ) -
      ((3 * γ ^ 2 * a ^ 5 / (256 * Ω ^ 2) : ℝ) : ℂ) := by
    simp only [map_mul, Complex.conj_ofReal, hconj]
    push_cast; field_simp [hEψ_ne]; ring
  have hrot :
      interSecularResidual Ω ωn δ₁ δ₂ ξ ξBar γ fWave (((a / 2 : ℝ) : ℂ) * Eψ)
          ((((da / 2 : ℝ) : ℂ) + Complex.I * ((a / 2 : ℝ) : ℂ) * (dψ : ℂ)) * Eψ) * Eψ⁻¹ =
        ((Ω * a * dψ - interPhaseRHS Ω Ω ωn δ₁ ξ 1 γ fWave a ψ : ℝ) : ℂ) +
          ((interAmpRHS Ω δ₁ δ₂ ξBar fWave a ψ - Ω * da : ℝ) : ℂ) * Complex.I := by
    rw [interSecularResidual_def, interAmpRHS_def, interPhaseRHS_def, hnsq, add_mul, h5, hphase,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast; ring_nf; rw [hI]; ring
  rw [← mul_eq_zero_iff_right (inv_ne_zero hEψ_ne), hrot, Complex.ext_iff]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.zero_re, Complex.zero_im,
    mul_zero, sub_zero, add_zero, mul_one, zero_add, sub_eq_zero]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1.symm⟩⟩

/-- Steady-state inter-well frequency-response equation eliminating `ψ`. -/
theorem inter_steady_state_frc {ωRef Ω ωn δ₁ δ₂ ξ ξBar cXi γ fWave a ψ : ℝ}
    (hamp : interAmpRHS ωRef δ₁ δ₂ ξBar fWave a ψ = 0)
    (hph : interPhaseRHS ωRef Ω ωn δ₁ ξ cXi γ fWave a ψ = 0) :
    fWave ^ 2 = a ^ 2 * ((ωRef * δ₁ * ξBar + ωRef * δ₂) ^ 2 +
      (Ω ^ 2 + ωn ^ 2 - cXi * ωRef * δ₁ * ξ - 3 * γ / 4 * a ^ 2 -
        3 * γ ^ 2 / (128 * ωRef ^ 2) * a ^ 4) ^ 2) := by
  rw [interAmpRHS_def] at hamp; rw [interPhaseRHS_def] at hph
  have hsin : fWave * Real.sin ψ = -((ωRef * δ₁ * ξBar + ωRef * δ₂) * a) := by linarith
  have hcos : fWave * Real.cos ψ = -((Ω ^ 2 + ωn ^ 2 - cXi * ωRef * δ₁ * ξ - 3 * γ / 4 * a ^ 2 -
      3 * γ ^ 2 / (128 * ωRef ^ 2) * a ^ 4) * a) := by linear_combination -2 * hph
  calc
    fWave ^ 2 = fWave ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) := by
        rw [Real.sin_sq_add_cos_sq, mul_one]
    _ = (fWave * Real.sin ψ) ^ 2 + (fWave * Real.cos ψ) ^ 2 := by ring
    _ = _ := by rw [hsin, hcos]; ring

/-- Converse to the inter-well frequency-response equation: any amplitude solving the FRC with
nonzero excitation admits a phase solving both steady-state modulation equations. -/
theorem exists_phase_inter_steady_state {ωRef Ω ωn δ₁ δ₂ ξ ξBar cXi γ fWave a : ℝ}
    (hf : fWave ≠ 0) (hfrc : fWave ^ 2 = a ^ 2 * ((ωRef * δ₁ * ξBar + ωRef * δ₂) ^ 2 +
      (Ω ^ 2 + ωn ^ 2 - cXi * ωRef * δ₁ * ξ - 3 * γ / 4 * a ^ 2 -
        3 * γ ^ 2 / (128 * ωRef ^ 2) * a ^ 4) ^ 2)) :
    ∃ ψ : ℝ, interAmpRHS ωRef δ₁ δ₂ ξBar fWave a ψ = 0 ∧
      interPhaseRHS ωRef Ω ωn δ₁ ξ cXi γ fWave a ψ = 0 := by
  have hsq : fWave ^ 2 = (-((Ω ^ 2 + ωn ^ 2 - cXi * ωRef * δ₁ * ξ - 3 * γ / 4 * a ^ 2 -
      3 * γ ^ 2 / (128 * ωRef ^ 2) * a ^ 4) * a)) ^ 2 +
      (-((ωRef * δ₁ * ξBar + ωRef * δ₂) * a)) ^ 2 := by rw [hfrc]; ring
  obtain ⟨ψ, hcos, hsin⟩ := exists_cos_sin_eq_of_sq_add_sq hf hsq
  exact ⟨ψ, by rw [interAmpRHS_def]; linarith,
    by rw [interPhaseRHS_def]; linear_combination -((1 / 2 : ℝ) * hcos)⟩

end Papers.arxiv_2202_00351
