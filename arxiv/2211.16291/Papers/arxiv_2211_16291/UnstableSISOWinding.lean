module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolin Ren, Yang Zheng, Maryam Fazel, Na
   Li, "On Controller Reduction in Linear Quadratic Gaussian Control with Performance Bounds",
   arXiv:2211.16291 (v1), https://arxiv.org/abs/2211.16291. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_16291.SISOModalPoles
public import TauCeti.Analysis.Contour.Winding.Number.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic

/-!
# SISO Nyquist Winding Criterion and Perturbation Terms for Theorem 3 (`arxiv.tex` Section 5.2)

This module formalizes the repaired perturbation functionals `lqgModalS1` and `lqgModalS2`
(`Erratum 2c`) and the Nyquist winding-number criterion for SISO controller perturbations when
unstable poles of `K` are truncated (`arxiv.tex` Section 5.2, Theorem 3):

1. **`lqgModalS1` / `lqgModalS2`**: repaired linear and quadratic LQG perturbation terms for
   Theorem 3 (replacing divergent `‖Y‖_{H_2}` and the `‖K Y‖` factor in `arxiv.tex` eq. (22) with
   `‖K X‖_{H_2}`).
2. **`siso_one_sub_cayleyMatrix_ne_zero_of_memRLInf`**: unit-circle nonvanishing of
   `1 - cayleyMatrix F` from `MemRLInf (1 - F)⁻¹`.
3. **`nyquist_winding_diff_eq_rhpRootCount_diff`** and
   **`theorem_modal_truncation_SISO_stable_of_winding`**: exact winding identity
   `W(1 + X Δ) = n_p(K_r) - n_p(K)` + `n_p(A_cl_r)` and the resulting internal stability criterion.
-/

@[expose] public section

noncomputable section

open Complex Filter Matrix Metric Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2211_16291

/-! ### Repaired `S₁`, `S₂` Definitions and Nyquist Winding Stability -/

section RepairedDefinitionsAndWinding

/-- Repaired linear perturbation term `S₁` for Theorem 3 (`arxiv.tex` Section 5.2, eq. (22)),
resolving `Erratum 2c` (`‖K X‖_{H_2}` in place of `‖K Y‖_{H_2}` and omitting divergent
`‖Y‖_{H_2}`). -/
def lqgModalS1 {p m : Type*} [Fintype p] [DecidableEq p] [Fintype m] [DecidableEq m]
    (G : Matrix p m (RatFunc ℝ)) (K K_r : Matrix m p (RatFunc ℝ)) : ℝ :=
  let Y := (1 - G * K)⁻¹
  let X := Y * G
  let Δ := K - K_r
  2 * lInfNorm Δ * h2Norm X * h2Norm (X * K) +
    2 * h2Norm (K * Y) * (l2Norm Δ * hInfNorm Y + lInfNorm Δ * h2Norm (K * X) * hInfNorm Y) +
    2 * h2Norm (K * X) * (lInfNorm Δ * (hInfNorm (K * X) * h2Norm X + h2Norm X))

theorem lqgModalS1_def {p m : Type*} [Fintype p] [DecidableEq p] [Fintype m] [DecidableEq m]
    (G : Matrix p m (RatFunc ℝ)) (K K_r : Matrix m p (RatFunc ℝ)) :
    lqgModalS1 G K K_r =
      2 * lInfNorm (K - K_r) * h2Norm ((1 - G * K)⁻¹ * G) *
          h2Norm (((1 - G * K)⁻¹ * G) * K) +
        2 * h2Norm (K * (1 - G * K)⁻¹) *
          (l2Norm (K - K_r) * hInfNorm (1 - G * K)⁻¹ +
            lInfNorm (K - K_r) * h2Norm (K * ((1 - G * K)⁻¹ * G)) * hInfNorm (1 - G * K)⁻¹) +
        2 * h2Norm (K * ((1 - G * K)⁻¹ * G)) *
          (lInfNorm (K - K_r) *
            (hInfNorm (K * ((1 - G * K)⁻¹ * G)) * h2Norm ((1 - G * K)⁻¹ * G) +
              h2Norm ((1 - G * K)⁻¹ * G))) :=
  rfl

/-- Quadratic perturbation term `S₂` for Theorem 3 (`arxiv.tex` Section 5.2, eq. (22)). -/
def lqgModalS2 {p m : Type*} [Fintype p] [DecidableEq p] [Fintype m] [DecidableEq m]
    (G : Matrix p m (RatFunc ℝ)) (K K_r : Matrix m p (RatFunc ℝ)) : ℝ :=
  let Y := (1 - G * K)⁻¹
  let X := Y * G
  let Δ := K - K_r
  lInfNorm Δ ^ 2 * h2Norm X ^ 2 +
    (hInfNorm Y * (lInfNorm Δ * h2Norm (K * X) + l2Norm Δ)) ^ 2 +
    h2Norm X ^ 2 * (lInfNorm Δ * hInfNorm (K * X) + lInfNorm Δ) ^ 2

theorem lqgModalS2_def {p m : Type*} [Fintype p] [DecidableEq p] [Fintype m] [DecidableEq m]
    (G : Matrix p m (RatFunc ℝ)) (K K_r : Matrix m p (RatFunc ℝ)) :
    lqgModalS2 G K K_r =
      lInfNorm (K - K_r) ^ 2 * h2Norm ((1 - G * K)⁻¹ * G) ^ 2 +
        (hInfNorm (1 - G * K)⁻¹ *
          (lInfNorm (K - K_r) * h2Norm (K * ((1 - G * K)⁻¹ * G)) + l2Norm (K - K_r))) ^ 2 +
        h2Norm ((1 - G * K)⁻¹ * G) ^ 2 *
          (lInfNorm (K - K_r) * hInfNorm (K * ((1 - G * K)⁻¹ * G)) + lInfNorm (K - K_r)) ^ 2 :=
  rfl

/-- SISO Cayley–Nyquist nonvanishing on `sphere 0 1` follows from `MemRLInf (1 - F)⁻¹`. -/
theorem siso_one_sub_cayleyMatrix_ne_zero_of_memRLInf {p : Type*}
    [Fintype p] [DecidableEq p] [Unique p] {F : Matrix p p (RatFunc ℝ)}
    (hF_sp : IsStrictlyProper F) (hF_im : HasNoImagPole F) (hInv : MemRLInf (1 - F)⁻¹)
    {w : ℂ} (hw : w ∈ sphere (0 : ℂ) 1) :
    1 - cayleyMatrix F w default default ≠ 0 := by
  by_cases hw1 : w = 1
  · subst hw1; rw [cayleyMatrix_one_of_isStrictlyProper hF_sp]; simp
  · rw [cayleyMatrix_eq_evalTransfer_of_sphere hF_sp hF_im hw hw1]
    have hre0 := re_cayley_eq_zero_of_mem_sphere hw hw1
    set ω : ℝ := ((1 + w) / (1 - w)).im
    have hcm : (1 + w) / (1 - w) = Complex.I * (ω : ℂ) := by
      apply Complex.ext <;> simp [hre0, ω]
    rw [hcm]
    have h1F_u := (isUnit_one_sub_and_isProper_inv_of_isStrictlyProper hF_sp).1
    have hmul : (1 - F) * (1 - F)⁻¹ = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1F_u)
    have h1F_im : HasNoImagPole (1 - F) := hasNoImagPole_sub hasNoImagPole_one hF_im
    have hev_mul := congrArg (fun M ↦ (evalTransfer M (Complex.I * ω)) default default) hmul
    rw [evalTransfer_mul (fun i j ↦ h1F_im i j ω) (fun i j ↦ hInv.2 i j ω),
      evalTransfer_one, evalTransfer_sub (fun i j ↦ hasNoImagPole_one i j ω)
        (fun i j ↦ hF_im i j ω),
      evalTransfer_one, siso_mul_default, Matrix.sub_apply, Matrix.one_apply_eq] at hev_mul
    exact left_ne_zero_of_mul (by rw [hev_mul]; exact one_ne_zero)

/-- Exact Nyquist winding-number identity for SISO controller perturbations:
`W(1 + cayleyMatrix (X * Δ)) = rhpRootCount A_cl_r.charpoly + rhpRootCount A_K.charpoly -
rhpRootCount A_Kr.charpoly`. -/
theorem nyquist_winding_diff_eq_rhpRootCount_diff {n q q_r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype q_r] [DecidableEq q_r]
    [Fintype m] [Unique m] [Fintype p] [DecidableEq p] [Unique p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_Kr : Matrix q_r q_r ℝ} {B_Kr : Matrix q_r p ℝ} {C_Kr : Matrix m q_r ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hKr_stab : A_Kr.IsContinuousStabilizable B_Kr)
    (hKr_det : A_Kr.IsContinuousDetectable C_Kr)
    (hKr_im : HasNoImagPole (transferMatrix A_Kr B_Kr C_Kr))
    (hXΔ_im : HasNoImagPole (((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) * (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K)))
    (hcirc_ne : ∀ w ∈ sphere (0 : ℂ) 1,
      1 - cayleyMatrix (((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
        transferMatrix A B C) * (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K))
        w default default ≠ 0) :
    let F := ((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) * (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K)
    (∀ ω : ℝ, ((closedLoopA A B C A_Kr B_Kr C_Kr).charpoly.map Complex.ofRealHom).eval
      (Complex.I * ω) ≠ 0) ∧
    TauCeti.Contour.windingNumber
        (fun t ↦ 1 - cayleyMatrix F (circleMap 0 1 t) default default) 0 (2 * Real.pi) 0 +
      (rhpRootCount A_Kr.charpoly : ℂ) =
      (rhpRootCount (closedLoopA A B C A_Kr B_Kr C_Kr).charpoly : ℂ) +
        (rhpRootCount A_K.charpoly : ℂ) := by
  classical
  set G := transferMatrix A B C
  set K := transferMatrix A_K B_K C_K
  set K_r := transferMatrix A_Kr B_Kr C_Kr
  set Y := (1 - G * K)⁻¹
  set X := Y * G
  set F := X * (K_r - K)
  have hG_sp : IsStrictlyProper G := isStrictlyProper_transferMatrix A B C
  have hK_sp : IsStrictlyProper K := isStrictlyProper_transferMatrix A_K B_K C_K
  have hKr_sp : IsStrictlyProper K_r := isStrictlyProper_transferMatrix A_Kr B_Kr C_Kr
  have h1GK := isUnit_one_sub_feedback hG_sp hK_sp.isProper
  have hF_sp : IsStrictlyProper F :=
    isStrictlyProper_mul_isProper (isProper_mul_isStrictlyProper h1GK.2.1 hG_sp)
      (isStrictlyProper_sub hKr_sp hK_sp).isProper
  have hfac : 1 - G * K_r = (1 - G * K) * (1 - F) := by
    have hmul : (1 - G * K) * Y = 1 :=
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h1GK.1)
    symm
    calc (1 - G * K) * (1 - F)
        = (1 - G * K) - ((1 - G * K) * Y) * (G * (K_r - K)) := by
          rw [Matrix.mul_sub, Matrix.mul_one]; simp only [F, X, Matrix.mul_assoc]
      _ = (1 - G * K) - G * (K_r - K) := by rw [hmul, Matrix.one_mul]
      _ = 1 - G * K_r := by rw [Matrix.mul_sub]; abel
  let A_cl := closedLoopA A B C A_K B_K C_K
  let A_cl_r := closedLoopA A B C A_Kr B_Kr C_Kr
  let p_L : ℝ[X] := A_cl_r.charpoly * A_K.charpoly
  let p_R : ℝ[X] := A_cl.charpoly * A_Kr.charpoly
  have hpL_mon : p_L.Monic := A_cl_r.charpoly_monic.mul A_K.charpoly_monic
  have hpR_mon : p_R.Monic := A_cl.charpoly_monic.mul A_Kr.charpoly_monic
  have hdeg : p_L.natDegree = p_R.natDegree := by
    rw [Polynomial.natDegree_mul A_cl_r.charpoly_monic.ne_zero A_K.charpoly_monic.ne_zero,
      Polynomial.natDegree_mul A_cl.charpoly_monic.ne_zero A_Kr.charpoly_monic.ne_zero,
      Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim,
      Matrix.charpoly_natDegree_eq_dim, Matrix.charpoly_natDegree_eq_dim]
    simp only [Fintype.card_sum]; omega
  have halg : algebraMap ℝ[X] (RatFunc ℝ) p_L =
      algebraMap ℝ[X] (RatFunc ℝ) p_R * (1 - F default default) := by
    have hcl := charpoly_closedLoopA_eq A B C A_K B_K C_K
    have hclr := charpoly_closedLoopA_eq A B C A_Kr B_Kr C_Kr
    have hdet : (1 - G * K_r).det = (1 - G * K).det * (1 - F).det := by rw [hfac, Matrix.det_mul]
    have hdetF : (1 - F).det = 1 - F default default := by
      rw [Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq]
    simp only [p_L, p_R, map_mul]
    rw [hclr, hdet, hdetF, hcl]
    ring
  have hKr_char_im : ∀ ω : ℝ, (A_Kr.charpoly.map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 :=
    eval_charpoly_imag_ne_zero_of_hasNoImagPole hKr_stab hKr_det hKr_im
  have hAcl_char_im : ∀ ω : ℝ, (A_cl.charpoly.map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 :=
    fun ω hev ↦ by
      have haev : Polynomial.aeval (Complex.I * ω) A_cl.charpoly = 0 := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]; exact hev
      have hre := Matrix.isHurwitzStable_iff.mp hstab (Complex.I * ω) haev
      simp at hre
  have hpR_im : ∀ ω : ℝ, (p_R.map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 := fun ω ↦ by
    rw [Polynomial.map_mul, Polynomial.eval_mul]; exact mul_ne_zero (hAcl_char_im ω) (hKr_char_im ω)
  have hcay_eq : ∀ w ∈ sphere (0 : ℂ) 1,
      (cayleyPoly (p_L.map Complex.ofRealHom)).eval w =
        (cayleyPoly (p_R.map Complex.ofRealHom)).eval w *
          (1 - cayleyMatrix F w default default) := by
    intro w hw
    have hdegL : (p_L.map Complex.ofRealHom).natDegree = p_L.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective p_L
    have hdegR : (p_R.map Complex.ofRealHom).natDegree = p_R.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Complex.ofRealHom.injective p_R
    have hmonL : (p_L.map Complex.ofRealHom).Monic := hpL_mon.map Complex.ofRealHom
    have hmonR : (p_R.map Complex.ofRealHom).Monic := hpR_mon.map Complex.ofRealHom
    by_cases hw1 : w = 1
    · subst hw1
      rw [cayleyPoly_eval_one, cayleyPoly_eval_one, hmonL.leadingCoeff, hmonR.leadingCoeff,
        hdegL, hdegR, hdeg, cayleyMatrix_one_of_isStrictlyProper hF_sp, Matrix.zero_apply,
        sub_zero, mul_one]
    · set s : ℂ := (1 + w) / (1 - w)
      have hre0 := re_cayley_eq_zero_of_mem_sphere hw hw1
      have hs_im : s = Complex.I * (s.im : ℂ) := by apply Complex.ext <;> simp [s, hre0]
      have h1_den : (denomPolyℂ (1 : RatFunc ℝ)).eval s ≠ 0 := by simp
      have hF_den : (denomPolyℂ (F default default)).eval s ≠ 0 := by
        rw [hs_im]; exact hXΔ_im default default _
      have h1F_den : (denomPolyℂ (1 - F default default)).eval s ≠ 0 := by
        rw [sub_eq_add_neg]
        exact evalEntry_denom_dvd (RatFunc.denom_add_dvd _ _) fun h0 ↦ by
          rw [Polynomial.map_mul, Polynomial.eval_mul] at h0
          rcases mul_eq_zero.mp h0 with h10 | hf0
          · exact h1_den h10
          · rw [denom_neg_ratFunc] at hf0; exact hF_den hf0
      have hpR_den : (denomPolyℂ (algebraMap ℝ[X] (RatFunc ℝ) p_R)).eval s ≠ 0 := by
        rw [denomPolyℂ_def, RatFunc.denom_algebraMap]; simp
      have hev_halg := congrArg (fun f : RatFunc ℝ ↦ evalEntry f s) halg
      have hcm : cayleyMatrix F w default default = evalEntry (F default default) s := by
        rw [cayleyMatrix_eq_evalTransfer_of_sphere hF_sp hXΔ_im hw hw1, evalTransfer_apply]
      rw [evalEntry_mul hpR_den h1F_den, evalEntry_algebraMap_poly, evalEntry_algebraMap_poly,
        evalEntry_sub h1_den hF_den, evalEntry_one] at hev_halg
      rw [cayleyPoly_eval_ne_one _ hw1, cayleyPoly_eval_ne_one _ hw1, hdegL, hdegR, hdeg, hcm,
        hev_halg]
      ring
  have hpR_sphere : ∀ w ∈ sphere (0 : ℂ) 1,
      (cayleyPoly (p_R.map Complex.ofRealHom)).eval w ≠ 0 := fun w hw ↦
    cayleyPoly_ne_zero_of_sphere (Polynomial.map_ne_zero hpR_mon.ne_zero) hpR_im hw
  have hpL_sphere : ∀ w ∈ sphere (0 : ℂ) 1,
      (cayleyPoly (p_L.map Complex.ofRealHom)).eval w ≠ 0 := fun w hw ↦ by
    rw [hcay_eq w hw]; exact mul_ne_zero (hpR_sphere w hw) (hcirc_ne w hw)
  have hpL_im : ∀ ω : ℝ, (p_L.map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 := fun ω ↦ by
    set s : ℂ := Complex.I * ω
    set w : ℂ := (s - 1) / (s + 1)
    have hs1 : s + 1 ≠ 0 := fun h0 ↦ by have hre := congrArg Complex.re h0; simp [s] at hre
    have hw_mem : w ∈ sphere (0 : ℂ) 1 := by
      have hnorm_sq : Complex.normSq (s - 1) = Complex.normSq (s + 1) := by
        simp [Complex.normSq_apply, s]
      have hsq1 : ‖w‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq]; dsimp only [w]
        rw [Complex.normSq_div, hnorm_sq, div_self (Complex.normSq_pos.mpr hs1).ne']
      rw [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg w]
    have hw1 : w ≠ 1 := fun h0 ↦ by
      have hsub := (div_eq_one_iff_eq hs1).mp h0
      have h2 : (-1 : ℂ) = 1 := by linear_combination hsub
      norm_num at h2
    have hinv : (1 + w) / (1 - w) = s := by dsimp only [w]; field_simp [hs1]; ring
    have hcay_ne := hpL_sphere w hw_mem
    rw [cayleyPoly_eval_ne_one _ hw1, hinv] at hcay_ne
    exact right_ne_zero_of_mul hcay_ne
  have hAclr_im : ∀ ω : ℝ, (A_cl_r.charpoly.map Complex.ofRealHom).eval (Complex.I * ω) ≠ 0 :=
    fun ω hev ↦ hpL_im ω (by simp [p_L, hev])
  refine ⟨hAclr_im, ?_⟩
  have hF_an : ∀ w ∈ sphere (0 : ℂ) 1,
      AnalyticAt ℂ (fun z ↦ 1 - cayleyMatrix F z default default) w := by
    intro w hw
    have hdet_eq : (fun z ↦ 1 - cayleyMatrix F z default default) =
        fun z ↦ (1 - cayleyMatrix F z).det := by
      ext z; rw [Matrix.det_unique, Matrix.sub_apply, Matrix.one_apply_eq]
    rw [hdet_eq]
    exact analyticAt_det_one_sub_cayleyMatrix_of_sphere hXΔ_im hw
  have hfun_eq :
      ((fun w ↦ (cayleyPoly (p_L.map Complex.ofRealHom)).eval w) ∘ circleMap 0 1) =
        ((fun w ↦ (cayleyPoly (p_R.map Complex.ofRealHom)).eval w *
          (1 - cayleyMatrix F w default default)) ∘ circleMap 0 1) :=
    funext fun t ↦ hcay_eq _ (circleMap_mem_sphere 0 zero_le_one t)
  have hwn_prod := windingNumber_comp_circleMap_mul
    (fun w _ ↦ analyticAt_poly_eval _ w) hF_an hpR_sphere hcirc_ne
  have hwnL := cayleyPoly_windingNumber_eq_rhpRootCount hpL_mon.ne_zero hpL_im
  have hwnR := cayleyPoly_windingNumber_eq_rhpRootCount hpR_mon.ne_zero hpR_im
  have heq_wn : (rhpRootCount p_L : ℂ) = (rhpRootCount p_R : ℂ) +
      TauCeti.Contour.windingNumber
        (fun t ↦ 1 - cayleyMatrix F (circleMap 0 1 t) default default) 0 (2 * Real.pi) 0 := by
    rw [← hwnL, hfun_eq, hwn_prod, hwnR]; rfl
  have hL_add : (rhpRootCount p_L : ℂ) =
      (rhpRootCount A_cl_r.charpoly : ℂ) + (rhpRootCount A_K.charpoly : ℂ) := by
    rw [show p_L = A_cl_r.charpoly * A_K.charpoly from rfl,
      rhpRootCount_mul A_cl_r.charpoly_monic.ne_zero A_K.charpoly_monic.ne_zero, Nat.cast_add]
  have hR_add : (rhpRootCount p_R : ℂ) = (rhpRootCount A_Kr.charpoly : ℂ) := by
    rw [show p_R = A_cl.charpoly * A_Kr.charpoly from rfl,
      rhpRootCount_mul A_cl.charpoly_monic.ne_zero A_Kr.charpoly_monic.ne_zero,
      rhpRootCount_eq_zero_of_isHurwitzStable hstab, zero_add]
  rw [hL_add, hR_add] at heq_wn
  linear_combination -heq_wn

/-- Stability half of Theorem 3 via the Nyquist winding-number criterion (`W(1 + X Δ) =
n_p(K) - n_p(K_r)`), valid even when unstable modes of `K` are truncated. -/
theorem theorem_modal_truncation_SISO_stable_of_winding {n q q_r m p : Type*}
    [Fintype n] [DecidableEq n] [Fintype q] [DecidableEq q]
    [Fintype q_r] [DecidableEq q_r]
    [Fintype m] [Unique m] [Fintype p] [DecidableEq p] [Unique p]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {A_K : Matrix q q ℝ} {B_K : Matrix q p ℝ} {C_K : Matrix m q ℝ}
    {A_Kr : Matrix q_r q_r ℝ} {B_Kr : Matrix q_r p ℝ} {C_Kr : Matrix m q_r ℝ}
    (hstab : IsInternallyStabilizing A B C A_K B_K C_K)
    (hKr_stab : A_Kr.IsContinuousStabilizable B_Kr)
    (hKr_det : A_Kr.IsContinuousDetectable C_Kr)
    (hKr_im : HasNoImagPole (transferMatrix A_Kr B_Kr C_Kr))
    (hXΔ_im : HasNoImagPole (((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
      transferMatrix A B C) * (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K)))
    (hcirc_ne : ∀ w ∈ sphere (0 : ℂ) 1,
      1 - cayleyMatrix (((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
        transferMatrix A B C) * (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K))
        w default default ≠ 0)
    (hwind : TauCeti.Contour.windingNumber
        (fun t ↦ 1 - cayleyMatrix (((1 - transferMatrix A B C * transferMatrix A_K B_K C_K)⁻¹ *
          transferMatrix A B C) * (transferMatrix A_Kr B_Kr C_Kr - transferMatrix A_K B_K C_K))
          (circleMap 0 1 t) default default) 0 (2 * Real.pi) 0 =
      (rhpRootCount A_K.charpoly : ℂ) - (rhpRootCount A_Kr.charpoly : ℂ)) :
    IsInternallyStabilizing A B C A_Kr B_Kr C_Kr := by
  obtain ⟨hAclr_im, heq_wn⟩ :=
    nyquist_winding_diff_eq_rhpRootCount_diff hstab hKr_stab hKr_det hKr_im hXΔ_im hcirc_ne
  rw [hwind] at heq_wn
  have hzeroℂ : (rhpRootCount (closedLoopA A B C A_Kr B_Kr C_Kr).charpoly : ℂ) = 0 := by
    linear_combination -heq_wn
  exact isHurwitzStable_of_rhpRootCount_eq_zero_of_imag_ne_zero (Nat.cast_eq_zero.mp hzeroℂ)
    hAclr_im

end RepairedDefinitionsAndWinding

end Papers.arxiv_2211_16291
