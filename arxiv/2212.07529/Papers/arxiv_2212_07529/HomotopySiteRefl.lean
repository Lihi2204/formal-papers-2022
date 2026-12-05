module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph E. Avron, Ari M. Turner, "Homotopy
   of periodic two by two matrices", arXiv:2212.07529 (v1), https://arxiv.org/abs/2212.07529.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_07529.HomotopySimple

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination

/-!
# Homotopy Classification for Site Reflection (`S` and `S ∧ Θ_+`)

Homotopy classifications for the site-reflection symmetry classes `S` (Section 4.5,
`main.tex:715–745`) and `S ∧ Θ_+` (Appendix A.5, `main.tex:1041–1063`) of Avron and Turner
(`arXiv:2212.07529v1`), proving `HomotopyPhaseClass S ≃ ℤˣ` with representatives `{±σ_z}` as well
as classifying the site-reflection SSH model (`ex:srs`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07529

open Matrix Complex

/-! ### Section 4.5 & Appendix A.5: Site reflection `S` and `S ∧ Θ_+` -/

private lemma siteRefl_at_neg_one_xy_zero {H : GappedSymmLoop .siteRefl} :
    blochVec (H.toContinuousMap (-1)) 0 = 0 ∧ blochVec (H.toContinuousMap (-1)) 1 = 0 := by
  have hxy := ((satisfiesSymmetry_siteRefl_iff fun z ↦ (H.gapped z).isHermitian).mp
    H.satisfies (-1)).1
  rw [inv_neg, inv_one, Circle.coe_neg, Circle.coe_one, neg_mul, one_mul, Complex.ext_iff] at hxy
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.neg_re, Complex.add_im,
    Complex.mul_im, mul_one, zero_add, Complex.neg_im] at hxy
  exact ⟨by linarith [hxy.1], by linarith [hxy.2]⟩

private lemma unitBlochVec_axis_eq {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsGappedHermitian A)
    (i : Fin 3) (hzero : ∀ j ≠ i, blochVec A j = 0) :
    blochVec A i ≠ 0 ∧ (unitBlochVec A hA).1 i = (if 0 ≤ blochVec A i then (1 : ℝ) else -1) ∧
      ∀ j ≠ i, (unitBlochVec A hA).1 j = 0 := by
  have hi : blochVec A i ≠ 0 :=
    fun h0 ↦ hA.blochVec_ne_zero (funext fun j ↦ if hj : j = i then hj ▸ h0 else hzero j hj)
  have hsq : ‖blochVecL2 A‖ ^ 2 = |blochVec A i| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hzero j hj])
      (fun h ↦ absurd (Finset.mem_univ i) h), Real.norm_eq_abs, blochVecL2_apply]
  have hn : ‖blochVecL2 A‖ = |blochVec A i| := by
    nlinarith [norm_nonneg (blochVecL2 A), abs_nonneg (blochVec A i)]
  refine ⟨hi, ?_, fun j hj ↦ by simp [coe_unitBlochVec, hzero j hj]⟩
  rw [coe_unitBlochVec, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, blochVecL2_apply, hn]
  split_ifs with h0
  · rw [abs_of_pos (lt_of_le_of_ne h0 hi.symm), inv_mul_cancel₀ hi]
  · rw [abs_of_neg (lt_of_not_ge h0), inv_neg, neg_mul, inv_mul_cancel₀ hi]

private noncomputable def rotZVec (z : Circle) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![((z : ℂ) * ((v 0 : ℂ) + (v 1 : ℂ) * I)).re, ((z : ℂ) * ((v 0 : ℂ) + (v 1 : ℂ) * I)).im, v 2]

private lemma continuous_rotZVec {X : Type*} [TopologicalSpace X]
    {z : X → Circle} (hz : Continuous z) {v : X → Fin 3 → ℝ} (hv : Continuous v) :
    Continuous fun p ↦ rotZVec (z p) (v p) :=
  have hc : Continuous fun p ↦ (z p : ℂ) * ((v p 0 : ℂ) + (v p 1 : ℂ) * I) :=
    (continuous_subtype_val.comp hz).mul ((Complex.continuous_ofReal.comp
      ((continuous_apply 0).comp hv)).add ((Complex.continuous_ofReal.comp
      ((continuous_apply 1).comp hv)).mul continuous_const))
  continuous_vec3 (Complex.continuous_re.comp hc) (Complex.continuous_im.comp hc)
    ((continuous_apply 2).comp hv)

private lemma rotZVec_complex (z : Circle) (v : Fin 3 → ℝ) :
    (rotZVec z v 0 : ℂ) + (rotZVec z v 1 : ℂ) * I = (z : ℂ) * ((v 0 : ℂ) + (v 1 : ℂ) * I) :=
  Complex.re_add_im _

private lemma rotZVec_one (v : Fin 3 → ℝ) : rotZVec 1 v = v := by
  ext i; fin_cases i <;> simp [rotZVec]

private lemma complex_xy_eq_iff {a b c d : ℝ} :
    (a : ℂ) + (b : ℂ) * I = (c : ℂ) + (d : ℂ) * I ↔ a = c ∧ b = d := by
  rw [Complex.ext_iff]; simp

private lemma rotZVec_mul (z w : Circle) (v : Fin 3 → ℝ) :
    rotZVec z (rotZVec w v) = rotZVec (z * w) v := by
  obtain ⟨h0, h1⟩ := complex_xy_eq_iff.mp (show (rotZVec z (rotZVec w v) 0 : ℂ) +
      (rotZVec z (rotZVec w v) 1 : ℂ) * I =
      (rotZVec (z * w) v 0 : ℂ) + (rotZVec (z * w) v 1 : ℂ) * I by
    rw [rotZVec_complex, rotZVec_complex, rotZVec_complex, Circle.coe_mul, mul_assoc])
  ext i; fin_cases i <;> [exact h0; exact h1; rfl]

private lemma rotZVec_ne_zero (z : Circle) {v : Fin 3 → ℝ} (hv : v ≠ 0) : rotZVec z v ≠ 0 := by
  have hns : Complex.normSq ((rotZVec z v 0 : ℂ) + (rotZVec z v 1 : ℂ) * I) =
      Complex.normSq ((v 0 : ℂ) + (v 1 : ℂ) * I) := by
    rw [rotZVec_complex, Complex.normSq_mul, Complex.normSq_eq_norm_sq (z : ℂ), Circle.norm_coe,
      one_pow, one_mul]
  have hns' : rotZVec z v 0 ^ 2 + rotZVec z v 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
    simpa [Complex.normSq_apply, ← pow_two] using hns
  intro h; apply hv; apply fin3_eq_zero_of_sq_sum_eq_zero
  have h2 : v 2 = 0 := congrFun h 2
  rw [h2, zero_pow two_ne_zero, add_zero]
  simpa [h] using hns'.symm

private noncomputable def siteThetaL (s : unitInterval) (k : ℝ) : ℝ :=
  (1 - (s : ℝ)) * k - (s : ℝ) * Real.pi

private lemma siteThetaL_zero (k : ℝ) : siteThetaL 0 k = k := by simp [siteThetaL]
private lemma siteThetaL_one (k : ℝ) : siteThetaL 1 k = -Real.pi := by simp [siteThetaL]
private lemma siteThetaL_neg_pi (s : unitInterval) :
    siteThetaL s (-Real.pi) = -Real.pi := by dsimp [siteThetaL]; ring

private lemma continuous_siteThetaL {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) : Continuous fun p : unitInterval × X ↦ siteThetaL p.1 (f p.2) :=
  ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
    (hf.comp continuous_snd)).sub ((continuous_subtype_val.comp continuous_fst).mul
      continuous_const)

private lemma sitePi_blochVec_neg_one {S : SymmetryClass}
    (hS : S = .siteRefl ∨ S = .siteAndThetaPlus) (H : GappedSymmLoop S) :
    blochVec (H.toContinuousMap (-1)) 2 ≠ 0 ∧ blochVec ((unitBlochLoop H).toContinuousMap (-1)) =
      ![0, 0, if 0 ≤ blochVec (H.toContinuousMap (-1)) 2 then 1 else -1] := by
  have hsat : SatisfiesSymmetry .siteRefl H.toContinuousMap := by
    rcases hS with rfl | rfl <;> [exact H.satisfies;
      exact ((satisfiesSymmetry_siteAndThetaPlus _).mp H.satisfies).1]
  have hxy := siteRefl_at_neg_one_xy_zero (H := ⟨H.toContinuousMap, H.isGapped, hsat⟩)
  have hax := unitBlochVec_axis_eq (H.gapped (-1)) 2
    (fun j hj ↦ by fin_cases j <;> [exact hxy.1; exact hxy.2; exact absurd rfl hj])
  refine ⟨hax.1, ?_⟩; rw [blochVec_unitBlochLoop]; ext i
  fin_cases i <;> [exact hax.2.2 0 (by decide); exact hax.2.2 1 (by decide); exact hax.2.1]

private lemma sitePiSign_invariant_of {S : SymmetryClass}
    (hS : S = .siteRefl ∨ S = .siteAndThetaPlus) {H₀ H₁ : GappedSymmLoop S}
    (h : GappedSymmHomotopic S H₀ H₁) : realSignUnit (blochVec (H₀.toContinuousMap (-1)) 2) =
      realSignUnit (blochVec (H₁.toContinuousMap (-1)) 2) :=
  anchor_sign_invariant_of (-1) 2 (fun H ↦ (sitePi_blochVec_neg_one hS H).1) h

private lemma two_reps_of_equiv {S : SymmetryClass}
    (e : HomotopyPhaseClass S ≃ ℤˣ) (rep : ℤˣ → GappedSymmLoop S)
    (hinv : ∀ u, e.symm u = HomotopyPhaseClass.mk (rep u)) :
    (∀ q, q = HomotopyPhaseClass.mk (rep 1) ∨ q = HomotopyPhaseClass.mk (rep (-1))) ∧
    HomotopyPhaseClass.mk (rep 1) ≠ HomotopyPhaseClass.mk (rep (-1)) := by
  refine ⟨fun q ↦ ?_, fun h ↦ absurd (congrArg e h) (by
    rw [← hinv 1, ← hinv (-1), e.apply_symm_apply, e.apply_symm_apply]; decide)⟩
  have hq := e.symm_apply_apply q
  rcases Int.units_eq_one_or (e q) with hu | hu <;> rw [hu, hinv] at hq <;>
    [exact Or.inl hq.symm; exact Or.inr hq.symm]

private lemma sigmaZ_rep_blochVec {S : SymmetryClass}
    (hs1 : SatisfiesSymmetry S (constBlochLoop sigmaZ))
    (hs2 : SatisfiesSymmetry S (constBlochLoop (-sigmaZ))) (r : ℝ) (z : Circle) :
    blochVec ((unitBlochLoop (unitSelect (sigmaZGappedLoop S hs1)
      (negSigmaZGappedLoop S hs2) (realSignUnit r))).toContinuousMap z) =
      ![0, 0, if 0 ≤ r then 1 else -1] := by
  rw [realSignUnit_def]; split_ifs
  · rw [unitSelect_one, blochVec_unitBlochLoop_of_unit _ z (by simp [sigmaZ_def])]
    simp [sigmaZ_def]
  · rw [unitSelect_neg_one, blochVec_unitBlochLoop_of_unit _ z
      (by simp [sigmaZ_def, neg_pauli])]
    simp [sigmaZ_def, neg_pauli]

/-- The site-reflection parity invariant `sgn z_π ∈ ℤˣ`. -/
noncomputable def siteReflPiSign (H : GappedSymmLoop .siteRefl) : ℤˣ :=
  realSignUnit (blochVec (H.toContinuousMap (-1)) 2)

theorem siteReflPiSign_def (H : GappedSymmLoop .siteRefl) :
    siteReflPiSign H = realSignUnit (blochVec (H.toContinuousMap (-1)) 2) := by
  unfold siteReflPiSign; rfl

/-- Homotopy invariance of `siteReflPiSign` under `GappedSymmHomotopic .siteRefl`. -/
theorem siteReflPiSign_invariant {H₀ H₁ : GappedSymmLoop .siteRefl}
    (h : GappedSymmHomotopic .siteRefl H₀ H₁) : siteReflPiSign H₀ = siteReflPiSign H₁ :=
  sitePiSign_invariant_of (Or.inl rfl) h

private noncomputable def siteReflRepOfSign : ℤˣ → GappedSymmLoop .siteRefl :=
  unitSelect (sigmaZGappedLoop .siteRefl satisfiesSymmetry_sigmaZ_siteRefl)
    (negSigmaZGappedLoop .siteRefl satisfiesSymmetry_negSigmaZ_siteRefl)

private lemma siteReflPiSign_siteReflRepOfSign (u : ℤˣ) :
    siteReflPiSign (siteReflRepOfSign u) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp [siteReflRepOfSign, unitSelect_one,
    unitSelect_neg_one, siteReflPiSign, sigmaZ_def, neg_pauli, realSignUnit_def]

private lemma siteRefl_homotopic_rep (H : GappedSymmLoop .siteRefl) :
    GappedSymmHomotopic .siteRefl H (siteReflRepOfSign (siteReflPiSign H)) := by
  have hbv := (sitePi_blochVec_neg_one (Or.inl rfl) H).2
  let FL : C(unitInterval × Set.Icc (-Real.pi) 0, Fin 3 → ℝ) :=
    ⟨fun p ↦ blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp (siteThetaL p.1 p.2.1))),
      continuous_blochVec.comp ((unitBlochLoop H).toContinuousMap.continuous.comp
        (Circle.exp.continuous.comp (continuous_siteThetaL continuous_subtype_val)))⟩
  let FR : C(unitInterval × Set.Icc (0 : ℝ) Real.pi, Fin 3 → ℝ) :=
    ⟨fun p ↦ rotZVec (Circle.exp p.2.1)
        (blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp (siteThetaL p.1 (-p.2.1))))),
      continuous_rotZVec (Circle.exp.continuous.comp (continuous_subtype_val.comp continuous_snd))
        (continuous_blochVec.comp ((unitBlochLoop H).toContinuousMap.continuous.comp
          (Circle.exp.continuous.comp (continuous_siteThetaL continuous_subtype_val.neg))))⟩
  let Fvec := glueIccPiHomotopy FL FR fun s ↦ by
    change blochVec _ = rotZVec (Circle.exp 0) _; simp [rotZVec_one]
  have hF_pi (s : unitInterval) :
      Fvec (s, ⟨-Real.pi, neg_pi_mem_iccPi⟩) = Fvec (s, ⟨Real.pi, pi_mem_iccPi⟩) := by
    dsimp only [Fvec]
    rw [glueIccPiHomotopy_of_nonpos _ _ _ s _ (neg_nonpos.mpr Real.pi_pos.le),
      glueIccPiHomotopy_of_nonneg _ _ _ s _ Real.pi_pos.le]
    dsimp only [FL, FR, ContinuousMap.coe_mk]
    rw [siteThetaL_neg_pi, Circle.exp_neg, circle_exp_pi, inv_neg, inv_one, hbv]
    ext i; fin_cases i <;> simp [rotZVec]
  have hF_ne (s : unitInterval) (k : Set.Icc (-Real.pi) Real.pi) : Fvec (s, k) ≠ 0 := by
    dsimp only [Fvec]; rcases le_total k.1 0 with hk | hk
    · rw [glueIccPiHomotopy_of_nonpos _ _ _ s k hk]; change blochVec _ ≠ 0
      rw [blochVec_unitBlochLoop]; exact ne_zero_of_mem_sphere
    · rw [glueIccPiHomotopy_of_nonneg _ _ _ s k hk]; refine rotZVec_ne_zero _ ?_
      rw [blochVec_unitBlochLoop]; exact ne_zero_of_mem_sphere
  refine gappedSymmHomotopic_of_iccPi_homotopy Fvec hF_pi hF_ne (fun k ↦ ?_) (fun k ↦ ?_) fun s ↦ ?_
  · dsimp only [Fvec]; rcases le_total k.1 0 with hk | hk
    · rw [glueIccPiHomotopy_of_nonpos _ _ _ 0 k hk]; dsimp [FL]
      rw [siteThetaL_zero, iccPiToCircle_apply]
    · rw [glueIccPiHomotopy_of_nonneg _ _ _ 0 k hk]; dsimp [FR]
      rw [siteThetaL_zero, iccPiToCircle_apply]
      have hs := (satisfiesSymmetry_siteRefl_iff fun w ↦
        ((unitBlochLoop H).gapped w).isHermitian).mp (unitBlochLoop H).satisfies (Circle.exp k.1)
      rw [← Circle.exp_neg] at hs
      have hxy' := complex_xy_eq_iff.mp (hs.1.trans (rotZVec_complex (Circle.exp k.1) _).symm)
      ext i; fin_cases i <;> [exact hxy'.1.symm; exact hxy'.2.symm; exact hs.2.1.symm]
  · dsimp only [Fvec, siteReflRepOfSign, siteReflPiSign]
    have hrep := sigmaZ_rep_blochVec satisfiesSymmetry_sigmaZ_siteRefl
      satisfiesSymmetry_negSigmaZ_siteRefl (blochVec (H.toContinuousMap (-1)) 2) (iccPiToCircle k)
    rcases le_total k.1 0 with hk | hk
    · rw [glueIccPiHomotopy_of_nonpos _ _ _ 1 k hk]; dsimp [FL]
      rw [siteThetaL_one, Circle.exp_neg, circle_exp_pi, inv_neg, inv_one, hbv, hrep]
    · rw [glueIccPiHomotopy_of_nonneg _ _ _ 1 k hk]; dsimp [FR]
      rw [siteThetaL_one, Circle.exp_neg, circle_exp_pi, inv_neg, inv_one, hbv, hrep]
      ext i; fin_cases i <;> simp [rotZVec]
  · have hd := descendFromIccPi_pauli_inv_step
      ⟨fun k ↦ Fvec (s, k), Fvec.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (hF_pi s) (fun z a b ↦ a = rotZVec z b) fun k ↦ by
        dsimp only [Fvec, ContinuousMap.coe_mk]; rcases le_total k.1 0 with hk | hk
        · have hkn : 0 ≤ (negIccPi k).1 := by simp [hk]
          rw [glueIccPiHomotopy_of_nonpos _ _ _ s k hk,
            glueIccPiHomotopy_of_nonneg _ _ _ s _ hkn]
          dsimp [FL, FR]
          rw [coe_negIccPi, neg_neg, iccPiToCircle_apply, Circle.exp_neg, rotZVec_mul,
            mul_inv_cancel, rotZVec_one]
        · have hkn : (negIccPi k).1 ≤ 0 := by simp [hk]
          rw [glueIccPiHomotopy_of_nonneg _ _ _ s k hk,
            glueIccPiHomotopy_of_nonpos _ _ _ s _ hkn]
          dsimp [FR, FL]; rw [coe_negIccPi, iccPiToCircle_apply]
    exact (satisfiesSymmetry_siteRefl_iff hd.1).mpr fun z ↦
      ⟨(congrArg (fun v ↦ (v 0 : ℂ) + (v 1 : ℂ) * I) (hd.2 z).1).trans (rotZVec_complex z _),
       by simpa [rotZVec] using congrFun (hd.2 z).1 2, by rw [(hd.2 z).2.1, (hd.2 z).2.2]⟩

/-- Classification `HomotopyPhaseClass .siteRefl ≃ ℤˣ`. -/
noncomputable def equiv_homotopyPhaseClass_siteRefl : HomotopyPhaseClass .siteRefl ≃ ℤˣ :=
  twoClassEquiv siteReflPiSign (fun _ _ h ↦ siteReflPiSign_invariant h) siteReflRepOfSign
    siteReflPiSign_siteReflRepOfSign siteRefl_homotopic_rep

@[simp] theorem equiv_homotopyPhaseClass_siteRefl_apply (H : GappedSymmLoop .siteRefl) :
    equiv_homotopyPhaseClass_siteRefl (HomotopyPhaseClass.mk H) = siteReflPiSign H := by
  unfold equiv_homotopyPhaseClass_siteRefl; simp

@[simp] theorem equiv_homotopyPhaseClass_siteRefl_symm_apply (u : ℤˣ) :
    equiv_homotopyPhaseClass_siteRefl.symm u = HomotopyPhaseClass.mk (unitSelect
      (sigmaZGappedLoop .siteRefl satisfiesSymmetry_sigmaZ_siteRefl)
      (negSigmaZGappedLoop .siteRefl satisfiesSymmetry_negSigmaZ_siteRefl) u) := by
  unfold equiv_homotopyPhaseClass_siteRefl
  rw [twoClassEquiv_symm_apply]
  unfold siteReflRepOfSign
  rfl

/-- `Fintype` instance on `HomotopyPhaseClass .siteRefl`. -/
noncomputable instance instFintypeHomotopyPhaseClassSiteRefl :
    Fintype (HomotopyPhaseClass .siteRefl) :=
  Fintype.ofEquiv ℤˣ equiv_homotopyPhaseClass_siteRefl.symm

/-- `S`-symmetric gapped loops fall into two distinct homotopy classes `{±σ_z}`. -/
theorem homotopyPhaseClass_siteRefl_eq_two_reps :
    (∀ q : HomotopyPhaseClass .siteRefl,
      q = HomotopyPhaseClass.mk (sigmaZGappedLoop .siteRefl satisfiesSymmetry_sigmaZ_siteRefl) ∨
      q = HomotopyPhaseClass.mk
        (negSigmaZGappedLoop .siteRefl satisfiesSymmetry_negSigmaZ_siteRefl)) ∧
    HomotopyPhaseClass.mk (sigmaZGappedLoop .siteRefl satisfiesSymmetry_sigmaZ_siteRefl) ≠
      HomotopyPhaseClass.mk (negSigmaZGappedLoop .siteRefl satisfiesSymmetry_negSigmaZ_siteRefl) ∧
    Fintype.card (HomotopyPhaseClass .siteRefl) = 2 := by
  have h := two_reps_of_equiv equiv_homotopyPhaseClass_siteRefl siteReflRepOfSign
    (fun _ ↦ by unfold siteReflRepOfSign; simp)
  exact ⟨by simpa [siteReflRepOfSign, unitSelect_one, unitSelect_neg_one] using h.1,
    by simpa [siteReflRepOfSign, unitSelect_one, unitSelect_neg_one] using h.2,
    by rw [Fintype.card_congr equiv_homotopyPhaseClass_siteRefl, Fintype.card_units_int]⟩

/-- The site-reflection SSH model with `v > 0` (`ex:srs`) is homotopic to `σ_z`. -/
theorem sshSiteReflGappedLoop_homotopic_sigmaZ {v : ℝ} (hv : 0 < v) :
    GappedSymmHomotopic .siteRefl (sshSiteReflGappedLoop hv)
      (sigmaZGappedLoop .siteRefl satisfiesSymmetry_sigmaZ_siteRefl) := by
  have hsign : siteReflPiSign (sshSiteReflGappedLoop hv) = 1 := by
    rw [siteReflPiSign, sshSiteReflGappedLoop_toContinuousMap hv, blochVec_apply,
      sshSiteReflLoop_apply]
    simp [trace_fin_two, (realSignUnit_eq_one_iff hv.ne').mpr hv]
  simpa [hsign, siteReflRepOfSign, unitSelect_one] using
    siteRefl_homotopic_rep (sshSiteReflGappedLoop hv)

private lemma exp_half_mul_I (k : ℝ) : Complex.exp (((k / 2 : ℝ) : ℂ) * I) =
    (Circle.exp k : ℂ) * Complex.exp (-(((k / 2 : ℝ) : ℂ) * I)) := by
  rw [Circle.coe_exp, ← Complex.exp_add]; congr 1; push_cast; ring

private noncomputable def siteLambda (H : GappedSymmLoop .siteAndThetaPlus) (k : ℝ) : ℝ :=
  (Complex.exp (-(((k / 2 : ℝ) : ℂ) * I)) *
    ((blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp k)) 0 : ℂ) +
     (blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp k)) 1 : ℂ) * I)).re

private lemma continuous_siteLambda (H : GappedSymmLoop .siteAndThetaPlus) :
    Continuous (siteLambda H) :=
  have hv := continuous_blochVec.comp ((unitBlochLoop H).toContinuousMap.continuous.comp
    Circle.exp.continuous)
  Complex.continuous_re.comp ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
    (continuous_id.div_const 2)).mul continuous_const).neg).mul
    ((Complex.continuous_ofReal.comp ((continuous_apply 0).comp hv)).add
      ((Complex.continuous_ofReal.comp ((continuous_apply 1).comp hv)).mul continuous_const)))

private lemma siteLambda_real_eq (H : GappedSymmLoop .siteAndThetaPlus) (k : ℝ) :
    (siteLambda H k : ℂ) = Complex.exp (-(((k / 2 : ℝ) : ℂ) * I)) *
      ((blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp k)) 0 : ℂ) +
       (blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp k)) 1 : ℂ) * I) := by
  let xk := blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp k)) 0
  let yk := blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp k)) 1
  have hxy := ((satisfiesSymmetry_siteAndThetaPlus_iff fun z ↦
    ((unitBlochLoop H).gapped z).isHermitian).mp (unitBlochLoop H).satisfies (Circle.exp k)).2.2.2.2
  have hconj : starRingEnd ℂ (Complex.exp (-(((k / 2 : ℝ) : ℂ) * I)) *
      ((xk : ℂ) + (yk : ℂ) * I)) =
      Complex.exp (-(((k / 2 : ℝ) : ℂ) * I)) * ((xk : ℂ) + (yk : ℂ) * I) := by
    rw [map_mul, ← Complex.exp_conj, show starRingEnd ℂ (-(((k / 2 : ℝ) : ℂ) * I)) =
        ((k / 2 : ℝ) : ℂ) * I by rw [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring,
      show starRingEnd ℂ ((xk : ℂ) + (yk : ℂ) * I) = (xk : ℂ) - (yk : ℂ) * I by
        simp [Complex.conj_I, sub_eq_add_neg], exp_half_mul_I k, mul_assoc]
    change (Circle.exp k : ℂ) * (Complex.exp (-(((k / 2 : ℝ) : ℂ) * I)) *
      ((xk : ℂ) - (yk : ℂ) * I)) = _
    rw [← mul_left_comm, ← hxy]
  have him := congrArg Complex.im hconj; rw [Complex.conj_im] at him
  exact Complex.ext rfl (by dsimp only [xk, yk] at him; rw [Complex.ofReal_im]; linarith)

private lemma siteLambda_mul_cos_sin (H : GappedSymmLoop .siteAndThetaPlus) (k : ℝ) :
    blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp k)) 0 =
      siteLambda H k * Real.cos (k / 2) ∧
    blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp k)) 1 =
      siteLambda H k * Real.sin (k / 2) := by
  have h := congrArg (Complex.exp (((k / 2 : ℝ) : ℂ) * I) * ·) (siteLambda_real_eq H k)
  rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul,
    Complex.exp_ofReal_mul_I, Complex.ext_iff] at h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
    zero_add] at h
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma siteLambda_neg (H : GappedSymmLoop .siteAndThetaPlus) (k : ℝ) :
    siteLambda H (-k) = siteLambda H k := by
  have hst := (satisfiesSymmetry_siteAndThetaPlus_iff fun z ↦
    ((unitBlochLoop H).gapped z).isHermitian).mp (unitBlochLoop H).satisfies (Circle.exp k)
  have h0 := hst.2.2.1; have h1 := hst.2.2.2.1; rw [← Circle.exp_neg] at h0 h1
  have ha : Complex.exp (-((((-k) / 2 : ℝ) : ℂ) * I)) =
      starRingEnd ℂ (Complex.exp (-(((k / 2 : ℝ) : ℂ) * I))) := by
    rw [← Complex.exp_conj]; congr 1
    rw [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  have hb : (blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp (-k))) 0 : ℂ) +
      (blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp (-k))) 1 : ℂ) * I =
      starRingEnd ℂ ((blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp k)) 0 : ℂ) +
        (blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp k)) 1 : ℂ) * I) := by
    rw [← h0, show blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp (-k))) 1 =
      -blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp k)) 1 by linarith]
    simp [Complex.conj_I]
  dsimp only [siteLambda]; rw [ha, hb, ← map_mul, Complex.conj_re]

private lemma siteLambda_neg_pi (H : GappedSymmLoop .siteAndThetaPlus) :
    siteLambda H (-Real.pi) = 0 := by
  have h1 := (siteLambda_mul_cos_sin H (-Real.pi)).2
  have hy : blochVec ((unitBlochLoop H).toContinuousMap (-1)) 1 = 0 := by
    simpa using congrFun (sitePi_blochVec_neg_one (Or.inr rfl) H).2 1
  rw [Circle.exp_neg, circle_exp_pi, inv_neg, inv_one, hy, neg_div, Real.sin_neg,
    Real.sin_pi_div_two] at h1; linarith

/-- Homotopy-invariant sign `sgn z_π ∈ ℤˣ` for `S ∧ Θ_+`. -/
noncomputable def siteAndThetaPlusPiSign (H : GappedSymmLoop .siteAndThetaPlus) : ℤˣ :=
  realSignUnit (blochVec (H.toContinuousMap (-1)) 2)

theorem siteAndThetaPlusPiSign_def (H : GappedSymmLoop .siteAndThetaPlus) :
    siteAndThetaPlusPiSign H = realSignUnit (blochVec (H.toContinuousMap (-1)) 2) := by
  unfold siteAndThetaPlusPiSign; rfl

/-- Homotopy invariance of `siteAndThetaPlusPiSign` under
`GappedSymmHomotopic .siteAndThetaPlus`. -/
theorem siteAndThetaPlusPiSign_invariant {H₀ H₁ : GappedSymmLoop .siteAndThetaPlus}
    (h : GappedSymmHomotopic .siteAndThetaPlus H₀ H₁) :
    siteAndThetaPlusPiSign H₀ = siteAndThetaPlusPiSign H₁ := sitePiSign_invariant_of (Or.inr rfl) h

private noncomputable def siteAndThetaPlusRepOfSign : ℤˣ → GappedSymmLoop .siteAndThetaPlus :=
  unitSelect (sigmaZGappedLoop .siteAndThetaPlus satisfiesSymmetry_sigmaZ_siteAndThetaPlus)
    (negSigmaZGappedLoop .siteAndThetaPlus satisfiesSymmetry_negSigmaZ_siteAndThetaPlus)

private lemma siteAndThetaPlusPiSign_siteAndThetaPlusRepOfSign (u : ℤˣ) :
    siteAndThetaPlusPiSign (siteAndThetaPlusRepOfSign u) = u := by
  rcases Int.units_eq_one_or u with rfl | rfl <;>
    simp [siteAndThetaPlusRepOfSign, unitSelect_one, unitSelect_neg_one, siteAndThetaPlusPiSign,
      sigmaZ_def, neg_pauli, realSignUnit_def]

private lemma siteAndThetaPlus_homotopic_rep (H : GappedSymmLoop .siteAndThetaPlus) :
    GappedSymmHomotopic .siteAndThetaPlus H
      (siteAndThetaPlusRepOfSign (siteAndThetaPlusPiSign H)) := by
  let θf : unitInterval × Set.Icc (-Real.pi) Real.pi → ℝ := fun p ↦ siteThetaL p.1 (-|p.2.1|)
  have hθ : Continuous θf := continuous_siteThetaL continuous_subtype_val.abs.neg
  have hhalf : Continuous fun p : unitInterval × Set.Icc (-Real.pi) Real.pi ↦ p.2.1 / 2 :=
    (continuous_subtype_val.comp continuous_snd).div_const 2
  let Fvec : C(unitInterval × Set.Icc (-Real.pi) Real.pi, Fin 3 → ℝ) :=
    ⟨fun p ↦ ![siteLambda H (θf p) * Real.cos (p.2.1 / 2),
        siteLambda H (θf p) * Real.sin (p.2.1 / 2),
        blochVec ((unitBlochLoop H).toContinuousMap (Circle.exp (θf p))) 2],
      continuous_vec3 (((continuous_siteLambda H).comp hθ).mul (Real.continuous_cos.comp hhalf))
        (((continuous_siteLambda H).comp hθ).mul (Real.continuous_sin.comp hhalf))
        ((continuous_apply 2).comp (continuous_blochVec.comp
          ((unitBlochLoop H).toContinuousMap.continuous.comp (Circle.exp.continuous.comp hθ))))⟩
  have hF_pi (s : unitInterval) :
      Fvec (s, ⟨-Real.pi, neg_pi_mem_iccPi⟩) = Fvec (s, ⟨Real.pi, pi_mem_iccPi⟩) := by
    simp [Fvec, θf, abs_of_nonpos (neg_nonpos.mpr Real.pi_pos.le), abs_of_nonneg Real.pi_pos.le,
      siteThetaL_neg_pi, siteLambda_neg_pi H]
  have hF_ne (s : unitInterval) (k : Set.Icc (-Real.pi) Real.pi) : Fvec (s, k) ≠ 0 := fun h0 ↦ by
    have h01 := siteLambda_mul_cos_sin H (θf (s, k))
    have hsq := sq_sum_blochVec_unitBlochLoop H (Circle.exp (θf (s, k))); rw [h01.1, h01.2] at hsq
    have hsq' : Fvec (s, k) 0 ^ 2 + Fvec (s, k) 1 ^ 2 + Fvec (s, k) 2 ^ 2 = 1 := by
      dsimp [Fvec]; linear_combination hsq - siteLambda H (θf (s, k)) ^ 2 *
        (Real.cos_sq_add_sin_sq (θf (s, k) / 2) - Real.cos_sq_add_sin_sq (k.1 / 2))
    rw [h0] at hsq'; norm_num at hsq'
  refine gappedSymmHomotopic_of_iccPi_homotopy Fvec hF_pi hF_ne (fun k ↦ ?_) (fun k ↦ ?_) fun s ↦ ?_
  · dsimp [Fvec, θf]; rw [siteThetaL_zero]; have h01 := siteLambda_mul_cos_sin H k.1
    rcases le_total k.1 0 with hk | hk
    · rw [abs_of_nonpos hk, neg_neg, iccPiToCircle_apply]
      ext i; fin_cases i <;> [exact h01.1.symm; exact h01.2.symm; rfl]
    · rw [abs_of_nonneg hk, siteLambda_neg H k.1, iccPiToCircle_apply]
      have hz2 := ((satisfiesSymmetry_siteAndThetaPlus_iff fun z ↦
        ((unitBlochLoop H).gapped z).isHermitian).mp (unitBlochLoop H).satisfies (Circle.exp k.1)).1
      rw [← Circle.exp_neg] at hz2
      ext i; fin_cases i <;> [exact h01.1.symm; exact h01.2.symm; exact hz2.symm]
  · dsimp [Fvec, θf, siteAndThetaPlusRepOfSign, siteAndThetaPlusPiSign]
    rw [siteThetaL_one, siteLambda_neg_pi H, Circle.exp_neg, circle_exp_pi, inv_neg, inv_one,
      show blochVec ((unitBlochLoop H).toContinuousMap (-1)) 2 =
        if 0 ≤ blochVec (H.toContinuousMap (-1)) 2 then 1 else -1 by
        simpa using congrFun (sitePi_blochVec_neg_one (Or.inr rfl) H).2 2,
      sigmaZ_rep_blochVec satisfiesSymmetry_sigmaZ_siteAndThetaPlus
        satisfiesSymmetry_negSigmaZ_siteAndThetaPlus]; ext i; fin_cases i <;> simp
  · have hd := descendFromIccPi_pauli_inv_step
      ⟨fun k ↦ Fvec (s, k), Fvec.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (hF_pi s) (fun z a b ↦ a 2 = b 2 ∧ a 0 = b 0 ∧ a 1 = -b 1 ∧
        (a 0 : ℂ) + (a 1 : ℂ) * I = (z : ℂ) * ((a 0 : ℂ) - (a 1 : ℂ) * I)) fun k ↦ by
      dsimp [Fvec, θf]; refine ⟨by simp, by simp [neg_div], by simp [neg_div], ?_⟩
      set lam := siteLambda H (siteThetaL s (-|k.1|))
      rw [iccPiToCircle_apply, show ((lam * Real.cos (k.1 / 2) : ℝ) : ℂ) +
          ((lam * Real.sin (k.1 / 2) : ℝ) : ℂ) * I =
          (lam : ℂ) * Complex.exp (((k.1 / 2 : ℝ) : ℂ) * I) by
        rw [Complex.exp_ofReal_mul_I]; push_cast; ring, exp_half_mul_I k.1,
        show ((lam * Real.cos (k.1 / 2) : ℝ) : ℂ) - ((lam * Real.sin (k.1 / 2) : ℝ) : ℂ) * I =
          (lam : ℂ) * Complex.exp (-(((k.1 / 2 : ℝ) : ℂ) * I)) by
        rw [show -(((k.1 / 2 : ℝ) : ℂ) * I) = ((-(k.1 / 2) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_ofReal_mul_I]; simp [Real.cos_neg, Real.sin_neg]; ring]; ring
    exact (satisfiesSymmetry_siteAndThetaPlus_iff hd.1).mpr fun z ↦
      ⟨(hd.2 z).1.1, by rw [(hd.2 z).2.1, (hd.2 z).2.2], (hd.2 z).1.2.1, (hd.2 z).1.2.2.1,
       (hd.2 z).1.2.2.2⟩

/-- Classification `HomotopyPhaseClass .siteAndThetaPlus ≃ ℤˣ`. -/
noncomputable def equiv_homotopyPhaseClass_siteAndThetaPlus :
    HomotopyPhaseClass .siteAndThetaPlus ≃ ℤˣ :=
  twoClassEquiv siteAndThetaPlusPiSign (fun _ _ h ↦ siteAndThetaPlusPiSign_invariant h)
    siteAndThetaPlusRepOfSign siteAndThetaPlusPiSign_siteAndThetaPlusRepOfSign
    siteAndThetaPlus_homotopic_rep

@[simp]
theorem equiv_homotopyPhaseClass_siteAndThetaPlus_apply (H : GappedSymmLoop .siteAndThetaPlus) :
    equiv_homotopyPhaseClass_siteAndThetaPlus (HomotopyPhaseClass.mk H) =
      siteAndThetaPlusPiSign H := by
  unfold equiv_homotopyPhaseClass_siteAndThetaPlus; simp

@[simp] theorem equiv_homotopyPhaseClass_siteAndThetaPlus_symm_apply (u : ℤˣ) :
    equiv_homotopyPhaseClass_siteAndThetaPlus.symm u = HomotopyPhaseClass.mk (unitSelect
      (sigmaZGappedLoop .siteAndThetaPlus satisfiesSymmetry_sigmaZ_siteAndThetaPlus)
      (negSigmaZGappedLoop .siteAndThetaPlus satisfiesSymmetry_negSigmaZ_siteAndThetaPlus) u) := by
  unfold equiv_homotopyPhaseClass_siteAndThetaPlus
  rw [twoClassEquiv_symm_apply]
  unfold siteAndThetaPlusRepOfSign
  rfl

/-- `Fintype` instance on `HomotopyPhaseClass .siteAndThetaPlus`. -/
noncomputable instance instFintypeHomotopyPhaseClassSiteAndThetaPlus :
    Fintype (HomotopyPhaseClass .siteAndThetaPlus) :=
  Fintype.ofEquiv ℤˣ equiv_homotopyPhaseClass_siteAndThetaPlus.symm

/-- `S ∧ Θ_+`-symmetric gapped loops fall into two distinct homotopy classes `{±σ_z}`. -/
theorem homotopyPhaseClass_siteAndThetaPlus_eq_two_reps :
    (∀ q : HomotopyPhaseClass .siteAndThetaPlus, q = HomotopyPhaseClass.mk
        (sigmaZGappedLoop .siteAndThetaPlus satisfiesSymmetry_sigmaZ_siteAndThetaPlus) ∨
      q = HomotopyPhaseClass.mk
        (negSigmaZGappedLoop .siteAndThetaPlus satisfiesSymmetry_negSigmaZ_siteAndThetaPlus)) ∧
    HomotopyPhaseClass.mk
        (sigmaZGappedLoop .siteAndThetaPlus satisfiesSymmetry_sigmaZ_siteAndThetaPlus) ≠
      HomotopyPhaseClass.mk
        (negSigmaZGappedLoop .siteAndThetaPlus satisfiesSymmetry_negSigmaZ_siteAndThetaPlus) ∧
    Fintype.card (HomotopyPhaseClass .siteAndThetaPlus) = 2 := by
  have h := two_reps_of_equiv equiv_homotopyPhaseClass_siteAndThetaPlus
    siteAndThetaPlusRepOfSign (fun _ ↦ by unfold siteAndThetaPlusRepOfSign; simp)
  exact ⟨by simpa [siteAndThetaPlusRepOfSign, unitSelect_one, unitSelect_neg_one] using h.1,
    by simpa [siteAndThetaPlusRepOfSign, unitSelect_one, unitSelect_neg_one] using h.2,
    by rw [Fintype.card_congr equiv_homotopyPhaseClass_siteAndThetaPlus, Fintype.card_units_int]⟩

end Papers.arxiv_2212_07529
