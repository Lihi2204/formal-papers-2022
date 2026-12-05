module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasaman Omid, S. M. Mahdi Shahabi, Cunhua
   Pan, Yansha Deng, Arumugam Nallanathan, "Low-Complexity Beamforming Design for IRS-Aided NOMA
   Communication System with Imperfect CSI", arXiv:2203.03004 (v1),
   https://arxiv.org/abs/2203.03004. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2203_03004.PddFormulation

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form BSUM Block Updates for W, α, and T

Formalization of Steps 2–4 of Algorithm 1 in `arXiv:2203.03004v1`: the positive-definite linear
beamformer update `w1Update`/`w2Update` (eqs. (25)-(26)), the scalar power-allocation updates
`a1Update`/`a2Update` (eqs. (27)-(28)), and the entrywise matrix target updates
`t11Update`–`t22Update`/`tUpdate` (eqs. (29)-(32)), together with proofs of global blockwise
optimality for the BSUM objective `pddBsumObj` (eq. (24)).

## Main declarations

* `Papers.arxiv_2203_03004.wUpdateMatrix`, `Papers.arxiv_2203_03004.posDef_wUpdateMatrix`,
  `Papers.arxiv_2203_03004.isUnit_wUpdateMatrix`, `Papers.arxiv_2203_03004.wUpdateRhs`,
  `Papers.arxiv_2203_03004.w1Update`, `Papers.arxiv_2203_03004.w2Update`,
  `Papers.arxiv_2203_03004.wUpdate_isMin`.
* `Papers.arxiv_2203_03004.a1Update`, `Papers.arxiv_2203_03004.a2Update`,
  `Papers.arxiv_2203_03004.a1Update_isMin`, `Papers.arxiv_2203_03004.a2Update_isMin`.
* `Papers.arxiv_2203_03004.t11Update`, `Papers.arxiv_2203_03004.t12Update`,
  `Papers.arxiv_2203_03004.t21Update`, `Papers.arxiv_2203_03004.t22Update`,
  `Papers.arxiv_2203_03004.tUpdate`,
  `Papers.arxiv_2203_03004.t11Update_isMin`, `Papers.arxiv_2203_03004.t12Update_isMin`,
  `Papers.arxiv_2203_03004.t21Update_isMin`, `Papers.arxiv_2203_03004.t22Update_isMin`,
  `Papers.arxiv_2203_03004.tUpdate_isMin`.

## Source correspondence

* Section III.A (`main.tex:482-511`): equations (25)-(32).

## Formalization Notes

None in this module (closed-form updates (25)-(32) are exact minimizers of (24)).
-/

public section

noncomputable section

open Complex
open scoped BigOperators Matrix ComplexOrder

namespace Papers.arxiv_2203_03004

/-! ### 1. Beamformer Block Update `W = (w_1, w_2)` -/

/-- Positive definite `N × N` coefficient matrix for the `W`-subproblem. -/
def wUpdateMatrix {N : ℕ} (γ d1 d2 σh_sq : ℝ) (q1 q2 : ℂ) (h1 h2 : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  ((2 * γ * ‖q1‖ ^ 2 * d1 * σh_sq + 2 * γ * ‖q2‖ ^ 2 * d2 * σh_sq + 1 : ℝ) : ℂ) •
      (1 : Matrix (Fin N) (Fin N) ℂ) +
    Matrix.vecMulVec (star h1) h1 + Matrix.vecMulVec (star h2) h2

/-- Definitional unfolding of `wUpdateMatrix`. -/
theorem wUpdateMatrix_def {N : ℕ} (γ d1 d2 σh_sq : ℝ) (q1 q2 : ℂ) (h1 h2 : Fin N → ℂ) :
    wUpdateMatrix γ d1 d2 σh_sq q1 q2 h1 h2 =
      ((2 * γ * ‖q1‖ ^ 2 * d1 * σh_sq + 2 * γ * ‖q2‖ ^ 2 * d2 * σh_sq + 1 : ℝ) : ℂ) •
          (1 : Matrix (Fin N) (Fin N) ℂ) +
        Matrix.vecMulVec (star h1) h1 + Matrix.vecMulVec (star h2) h2 :=
  (rfl)

private lemma posSemidef_vecMulVec_star {N : ℕ} (h : Fin N → ℂ) :
    (Matrix.vecMulVec (star h) h).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      star_mul, star_star, mul_comm]
  · intro x
    have hdot : star x ⬝ᵥ (Matrix.vecMulVec (star h) h *ᵥ x) =
        star (h ⬝ᵥ x) * (h ⬝ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        star_sum, star_mul, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdot, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    exact Complex.nonneg_iff.mpr ⟨sq_nonneg _, rfl⟩

/-- `wUpdateMatrix` is positive definite whenever `0 < γ` and `0 ≤ d1, d2, σh_sq`. -/
theorem posDef_wUpdateMatrix {N : ℕ} {γ d1 d2 σh_sq : ℝ} (hγ : 0 < γ)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hσh : 0 ≤ σh_sq) (q1 q2 : ℂ) (h1 h2 : Fin N → ℂ) :
    (wUpdateMatrix γ d1 d2 σh_sq q1 q2 h1 h2).PosDef := by
  rw [wUpdateMatrix_def]
  set c : ℝ := 2 * γ * ‖q1‖ ^ 2 * d1 * σh_sq + 2 * γ * ‖q2‖ ^ 2 * d2 * σh_sq + 1
  have hc : 0 < c := by dsimp only [c]; positivity
  have hdiag_eq : (c : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) =
      Matrix.diagonal (fun _ : Fin N ↦ (c : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag_eq]
  have hcC : (0 : ℂ) < (c : ℂ) := Complex.pos_iff.mpr ⟨hc, rfl⟩
  have hdiag := Matrix.PosDef.diagonal (fun _ : Fin N ↦ hcC)
  exact (hdiag.add_posSemidef (posSemidef_vecMulVec_star h1)).add_posSemidef
    (posSemidef_vecMulVec_star h2)

/-- `wUpdateMatrix` is invertible whenever `0 < γ` and `0 ≤ d1, d2, σh_sq`. -/
theorem isUnit_wUpdateMatrix {N : ℕ} {γ d1 d2 σh_sq : ℝ} (hγ : 0 < γ)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hσh : 0 ≤ σh_sq) (q1 q2 : ℂ) (h1 h2 : Fin N → ℂ) :
    IsUnit (wUpdateMatrix γ d1 d2 σh_sq q1 q2 h1 h2) :=
  (posDef_wUpdateMatrix hγ hd1 hd2 hσh q1 q2 h1 h2).isUnit

/-- Right-hand side vector for the linear system in the closed-form `w_i` update. -/
def wUpdateRhs {N : ℕ} (γ : ℝ) (wBar lamW h1 h2 : Fin N → ℂ) (t1 t2 lamH1 lamH2 : ℂ) :
    Fin N → ℂ :=
  wBar - (γ : ℂ) • lamW +
    (star t1 + (γ : ℂ) * star lamH1) • star h1 +
    (star t2 + (γ : ℂ) * star lamH2) • star h2

/-- Definitional unfolding of `wUpdateRhs`. -/
theorem wUpdateRhs_def {N : ℕ} (γ : ℝ) (wBar lamW h1 h2 : Fin N → ℂ)
    (t1 t2 lamH1 lamH2 : ℂ) :
    wUpdateRhs γ wBar lamW h1 h2 t1 t2 lamH1 lamH2 =
      wBar - (γ : ℂ) • lamW +
        (star t1 + (γ : ℂ) * star lamH1) • star h1 +
        (star t2 + (γ : ℂ) * star lamH2) • star h2 :=
  (rfl)

/-- Closed-form BSUM update for `w_1`. -/
def w1Update {N : ℕ} (γ d1 d2 σh_sq : ℝ) (q1 q2 : ℂ) (h1 h2 wBar1 lamW1 : Fin N → ℂ)
    (T lamH : Matrix (Fin 2) (Fin 2) ℂ) : Fin N → ℂ :=
  (wUpdateMatrix γ d1 d2 σh_sq q1 q2 h1 h2)⁻¹ *ᵥ
    wUpdateRhs γ wBar1 lamW1 h1 h2 (T 0 0) (T 0 1) (lamH 0 0) (lamH 0 1)

/-- Definitional unfolding of `w1Update`. -/
theorem w1Update_def {N : ℕ} (γ d1 d2 σh_sq : ℝ) (q1 q2 : ℂ)
    (h1 h2 wBar1 lamW1 : Fin N → ℂ) (T lamH : Matrix (Fin 2) (Fin 2) ℂ) :
    w1Update γ d1 d2 σh_sq q1 q2 h1 h2 wBar1 lamW1 T lamH =
      (wUpdateMatrix γ d1 d2 σh_sq q1 q2 h1 h2)⁻¹ *ᵥ
        wUpdateRhs γ wBar1 lamW1 h1 h2 (T 0 0) (T 0 1) (lamH 0 0) (lamH 0 1) :=
  (rfl)

/-- Closed-form BSUM update for `w_2`. -/
def w2Update {N : ℕ} (γ d1 d2 σh_sq : ℝ) (q1 q2 : ℂ) (h1 h2 wBar2 lamW2 : Fin N → ℂ)
    (T lamH : Matrix (Fin 2) (Fin 2) ℂ) : Fin N → ℂ :=
  (wUpdateMatrix γ d1 d2 σh_sq q1 q2 h1 h2)⁻¹ *ᵥ
    wUpdateRhs γ wBar2 lamW2 h1 h2 (T 1 0) (T 1 1) (lamH 1 0) (lamH 1 1)

/-- Definitional unfolding of `w2Update`. -/
theorem w2Update_def {N : ℕ} (γ d1 d2 σh_sq : ℝ) (q1 q2 : ℂ)
    (h1 h2 wBar2 lamW2 : Fin N → ℂ) (T lamH : Matrix (Fin 2) (Fin 2) ℂ) :
    w2Update γ d1 d2 σh_sq q1 q2 h1 h2 wBar2 lamW2 T lamH =
      (wUpdateMatrix γ d1 d2 σh_sq q1 q2 h1 h2)⁻¹ *ᵥ
        wUpdateRhs γ wBar2 lamW2 h1 h2 (T 1 0) (T 1 1) (lamH 1 0) (lamH 1 1) :=
  (rfl)

private lemma vecMulVec_star_mulVec {N : ℕ} (h w : Fin N → ℂ) :
    Matrix.vecMulVec (star h) h *ᵥ w = (h ⬝ᵥ w) • star h := by
  ext n
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  ring

private lemma chanInner_re_shift {N : ℕ} (h u : Fin N → ℂ) (α : ℂ) :
    ((h ⬝ᵥ u) * star α).re = (u ⬝ᵥ star (α • star h)).re := by
  simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul, star_star,
    Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring_nf

private lemma wSingleBlock_isMin {N : ℕ} {c0 : ℝ} (hc0 : 0 ≤ c0)
    (h1 h2 p : Fin N → ℂ) (z1 z2 : ℂ) (wOpt : Fin N → ℂ) :
    let M : Matrix (Fin N) (Fin N) ℂ :=
      ((c0 + 1 : ℝ) : ℂ) • 1 + Matrix.vecMulVec (star h1) h1 + Matrix.vecMulVec (star h2) h2
    let b : Fin N → ℂ := p + z1 • star h1 + z2 • star h2
    M *ᵥ wOpt = b →
      ∀ w : Fin N → ℂ,
        c0 * vecNormSq wOpt + vecNormSq (wOpt - p) +
            ‖h1 ⬝ᵥ wOpt - z1‖ ^ 2 + ‖h2 ⬝ᵥ wOpt - z2‖ ^ 2 ≤
          c0 * vecNormSq w + vecNormSq (w - p) +
            ‖h1 ⬝ᵥ w - z1‖ ^ 2 + ‖h2 ⬝ᵥ w - z2‖ ^ 2 := by
  intro M b hsol w
  have h1d : ‖h1 ⬝ᵥ w - z1‖ ^ 2 - ‖h1 ⬝ᵥ wOpt - z1‖ ^ 2 =
      ‖h1 ⬝ᵥ (w - wOpt)‖ ^ 2 +
        2 * ((w - wOpt) ⬝ᵥ star ((h1 ⬝ᵥ wOpt - z1) • star h1)).re := by
    have hs : h1 ⬝ᵥ w - z1 = h1 ⬝ᵥ (w - wOpt) + (h1 ⬝ᵥ wOpt - z1) := by
      simp only [dotProduct_sub]; ring
    rw [hs, norm_sq_add_complex, chanInner_re_shift]; ring
  have h2d : ‖h2 ⬝ᵥ w - z2‖ ^ 2 - ‖h2 ⬝ᵥ wOpt - z2‖ ^ 2 =
      ‖h2 ⬝ᵥ (w - wOpt)‖ ^ 2 +
        2 * ((w - wOpt) ⬝ᵥ star ((h2 ⬝ᵥ wOpt - z2) • star h2)).re := by
    have hs : h2 ⬝ᵥ w - z2 = h2 ⬝ᵥ (w - wOpt) + (h2 ⬝ᵥ wOpt - z2) := by
      simp only [dotProduct_sub]; ring
    rw [hs, norm_sq_add_complex, chanInner_re_shift]; ring
  have h0d := vecNormSq_diff w wOpt
  have hpd := vecNormSq_sub_diff w wOpt p
  have hgrad : ((c0 : ℂ) • wOpt + (wOpt - p) +
      (h1 ⬝ᵥ wOpt - z1) • star h1 + (h2 ⬝ᵥ wOpt - z2) • star h2) = M *ᵥ wOpt - b := by
    dsimp only [M, b]
    rw [Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      vecMulVec_star_mulVec, vecMulVec_star_mulVec]
    ext n
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_add,
      Complex.ofReal_one]
    ring
  have hmul : (w - wOpt) ⬝ᵥ star ((c0 : ℂ) • wOpt) + (w - wOpt) ⬝ᵥ star (wOpt - p) +
      (w - wOpt) ⬝ᵥ star ((h1 ⬝ᵥ wOpt - z1) • star h1) +
      (w - wOpt) ⬝ᵥ star ((h2 ⬝ᵥ wOpt - z2) • star h2) =
      (w - wOpt) ⬝ᵥ star (M *ᵥ wOpt - b) := by
    rw [← hgrad, star_add, star_add, star_add, dotProduct_add, dotProduct_add, dotProduct_add]
  rw [hsol, sub_self, star_zero, dotProduct_zero] at hmul
  have hre := congrArg Complex.re hmul
  simp only [Complex.add_re, Complex.zero_re] at hre
  have hc0_mul : c0 * ((w - wOpt) ⬝ᵥ star wOpt).re =
      ((w - wOpt) ⬝ᵥ star ((c0 : ℂ) • wOpt)).re := by
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul,
      Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hc0_diff : c0 * vecNormSq w - c0 * vecNormSq wOpt =
      c0 * vecNormSq (w - wOpt) + 2 * ((w - wOpt) ⬝ᵥ star ((c0 : ℂ) • wOpt)).re := by
    rw [← mul_sub, h0d, mul_add, ← mul_assoc, mul_comm c0 2, mul_assoc, hc0_mul]
  have hnn : 0 ≤ (c0 + 1) * vecNormSq (w - wOpt) +
      ‖h1 ⬝ᵥ (w - wOpt)‖ ^ 2 + ‖h2 ⬝ᵥ (w - wOpt)‖ ^ 2 := by
    have hv := vecNormSq_nonneg (w - wOpt); positivity
  linarith [hc0_diff, hpd, h1d, h2d, hre]

/-- Closed-form global optimality of `(w1Update, w2Update)` for the `(w_1, w_2)`-subproblem. -/
theorem wUpdate_isMin {M N : ℕ} {γ d1 d2 σh_sq σn_sq : ℝ} (hγ : 0 < γ) (hd1 : 0 ≤ d1)
    (hd2 : 0 ≤ d2) (hσh : 0 ≤ σh_sq) (q1 q2 : ℂ) (α1 α2 : ℝ) (T TBar : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin M → ℂ) (wBar1 wBar2 : Fin N → ℂ) (αBar1 αBar2 : ℝ)
    (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ)
    (lamW1 lamW2 : Fin N → ℂ) (lamH lamT : Matrix (Fin 2) (Fin 2) ℂ) (lamA1 lamA2 : ℝ)
    (w1 w2 : Fin N → ℂ) :
    let h1 := effectiveChannel hAU1 hIU1 GAI v
    let h2 := effectiveChannel hAU2 hIU2 GAI v
    let w1Opt := w1Update γ d1 d2 σh_sq q1 q2 h1 h2 wBar1 lamW1 T lamH
    let w2Opt := w2Update γ d1 d2 σh_sq q1 q2 h1 h2 wBar2 lamW2 T lamH
    pddBsumObj γ d1 d2 q1 q2 α1 α2 T TBar v w1Opt w2Opt wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 ≤
      pddBsumObj γ d1 d2 q1 q2 α1 α2 T TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 := by
  intro h1 h2 w1Opt w2Opt
  set c0 : ℝ := 2 * γ * ‖q1‖ ^ 2 * d1 * σh_sq + 2 * γ * ‖q2‖ ^ 2 * d2 * σh_sq
  have hc0 : 0 ≤ c0 := by dsimp only [c0]; positivity
  set Mw := wUpdateMatrix γ d1 d2 σh_sq q1 q2 h1 h2
  have hUnit := isUnit_wUpdateMatrix hγ hd1 hd2 hσh q1 q2 h1 h2
  obtain ⟨Minv, hMinv⟩ := hUnit.exists_right_inv
  have hdet_mul : Mw.det * Minv.det = 1 := by rw [← Matrix.det_mul, hMinv, Matrix.det_one]
  have hdet : IsUnit Mw.det := isUnit_iff_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdet_mul)
  have hMulInv : Mw * Mw⁻¹ = 1 := Matrix.mul_nonsing_inv Mw hdet
  have hMw : ((c0 + 1 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      Matrix.vecMulVec (star h1) h1 + Matrix.vecMulVec (star h2) h2 = Mw := by
    dsimp only [Mw]; rw [wUpdateMatrix_def]
  have hsol1 : (((c0 + 1 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      Matrix.vecMulVec (star h1) h1 + Matrix.vecMulVec (star h2) h2) *ᵥ w1Opt =
      (wBar1 - (γ : ℂ) • lamW1) +
        (star (T 0 0) + (γ : ℂ) * star (lamH 0 0)) • star h1 +
        (star (T 0 1) + (γ : ℂ) * star (lamH 0 1)) • star h2 := by
    rw [hMw]
    dsimp only [w1Opt]
    rw [w1Update_def, wUpdateRhs_def, Matrix.mulVec_mulVec, hMulInv, Matrix.one_mulVec]
  have hsol2 : (((c0 + 1 : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) +
      Matrix.vecMulVec (star h1) h1 + Matrix.vecMulVec (star h2) h2) *ᵥ w2Opt =
      (wBar2 - (γ : ℂ) • lamW2) +
        (star (T 1 0) + (γ : ℂ) * star (lamH 1 0)) • star h1 +
        (star (T 1 1) + (γ : ℂ) * star (lamH 1 1)) • star h2 := by
    rw [hMw]
    dsimp only [w2Opt]
    rw [w2Update_def, wUpdateRhs_def, Matrix.mulVec_mulVec, hMulInv, Matrix.one_mulVec]
  have hMin1 := wSingleBlock_isMin hc0 h1 h2 (wBar1 - (γ : ℂ) • lamW1)
    (star (T 0 0) + (γ : ℂ) * star (lamH 0 0)) (star (T 0 1) + (γ : ℂ) * star (lamH 0 1))
    w1Opt hsol1 w1
  have hMin2 := wSingleBlock_isMin hc0 h1 h2 (wBar2 - (γ : ℂ) • lamW2)
    (star (T 1 0) + (γ : ℂ) * star (lamH 1 0)) (star (T 1 1) + (γ : ℂ) * star (lamH 1 1))
    w2Opt hsol2 w2
  have hNorm1 : ∀ (u : Fin N → ℂ) (tVal lamVal : ℂ) (hVec : Fin N → ℂ),
      ‖tVal - star (chanInner hVec u) + (γ : ℂ) * lamVal‖ ^ 2 =
        ‖hVec ⬝ᵥ u - (star tVal + (γ : ℂ) * star lamVal)‖ ^ 2 := by
    intro u tVal lamVal hVec
    rw [← norm_star (tVal - star (chanInner hVec u) + (γ : ℂ) * lamVal), ← norm_neg]
    congr 2
    simp only [star_add, star_sub, star_mul, Complex.star_def, Complex.conj_ofReal,
      starRingEnd_self_apply, chanInner_def]
    ring
  have hObj : ∀ u1 u2 : Fin N → ℂ,
      2 * γ * pddBsumObj γ d1 d2 q1 q2 α1 α2 T TBar v u1 u2 wBar1 wBar2 αBar1 αBar2
          σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 =
        (c0 * vecNormSq u1 + vecNormSq (u1 - (wBar1 - (γ : ℂ) • lamW1)) +
          ‖h1 ⬝ᵥ u1 - (star (T 0 0) + (γ : ℂ) * star (lamH 0 0))‖ ^ 2 +
          ‖h2 ⬝ᵥ u1 - (star (T 0 1) + (γ : ℂ) * star (lamH 0 1))‖ ^ 2) +
        (c0 * vecNormSq u2 + vecNormSq (u2 - (wBar2 - (γ : ℂ) • lamW2)) +
          ‖h1 ⬝ᵥ u2 - (star (T 1 0) + (γ : ℂ) * star (lamH 1 0))‖ ^ 2 +
          ‖h2 ⬝ᵥ u2 - (star (T 1 1) + (γ : ℂ) * star (lamH 1 1))‖ ^ 2) +
        (2 * γ * (d1 * (‖1 - star q1 * ((α1 : ℂ) * T 0 0)‖ ^ 2 + σn_sq * ‖q1‖ ^ 2) +
          d2 * (‖1 - star q2 * ((α2 : ℂ) * T 1 1)‖ ^ 2 +
            (α1 ^ 2 * ‖T 0 1‖ ^ 2 + σn_sq) * ‖q2‖ ^ 2)) +
          (∑ i : Fin 2, ∑ j : Fin 2, ‖T i j - TBar i j + (γ : ℂ) * lamT i j‖ ^ 2) +
          ((α1 - αBar1 + γ * lamA1) ^ 2 + (α2 - αBar2 + γ * lamA2) ^ 2)) := by
    intro u1 u2
    rw [pddBsumObj_def, wmmseF1_eq, wmmseF2_eq, penaltyQ_def]
    simp only [Fin.sum_univ_two, channelTargetMatrix_apply, pairSel_zero, pairSel_one]
    rw [hNorm1 u1 (T 0 0) (lamH 0 0) h1, hNorm1 u1 (T 0 1) (lamH 0 1) h2,
      hNorm1 u2 (T 1 0) (lamH 1 0) h1, hNorm1 u2 (T 1 1) (lamH 1 1) h2]
    have hp1 : u1 - wBar1 + (γ : ℂ) • lamW1 = u1 - (wBar1 - (γ : ℂ) • lamW1) := by abel
    have hp2 : u2 - wBar2 + (γ : ℂ) • lamW2 = u2 - (wBar2 - (γ : ℂ) • lamW2) := by abel
    rw [hp1, hp2]
    have hγne : (2 * γ) ≠ 0 := (mul_pos zero_lt_two hγ).ne'
    dsimp only [c0, h1, h2]
    field_simp [hγne]; ring
  have h2γ : 0 < 2 * γ := mul_pos zero_lt_two hγ
  exact le_of_mul_le_mul_left (by rw [hObj w1Opt w2Opt, hObj w1 w2]; linarith) h2γ

/-! ### 2. Power-Split Block Updates `α_1, α_2` -/

/-- Closed-form BSUM update for `α_1`. -/
def a1Update (γ d1 d2 : ℝ) (q1 q2 t11 t12 : ℂ) (αBar1 lamA1 : ℝ) : ℝ :=
  (2 * γ * d1 * (q1 * star t11).re + αBar1 - γ * lamA1) /
    (1 + 2 * γ * d1 * ‖q1‖ ^ 2 * ‖t11‖ ^ 2 + 2 * γ * d2 * ‖star q2 * t12‖ ^ 2)

/-- Definitional unfolding of `a1Update`. -/
theorem a1Update_def (γ d1 d2 : ℝ) (q1 q2 t11 t12 : ℂ) (αBar1 lamA1 : ℝ) :
    a1Update γ d1 d2 q1 q2 t11 t12 αBar1 lamA1 =
      (2 * γ * d1 * (q1 * star t11).re + αBar1 - γ * lamA1) /
        (1 + 2 * γ * d1 * ‖q1‖ ^ 2 * ‖t11‖ ^ 2 + 2 * γ * d2 * ‖star q2 * t12‖ ^ 2) :=
  (rfl)

/-- Closed-form BSUM update for `α_2`. -/
def a2Update (γ d2 : ℝ) (q2 t22 : ℂ) (αBar2 lamA2 : ℝ) : ℝ :=
  (2 * γ * d2 * (star q2 * t22).re + αBar2 - γ * lamA2) /
    (1 + 2 * γ * d2 * ‖q2‖ ^ 2 * ‖t22‖ ^ 2)

/-- Definitional unfolding of `a2Update`. -/
theorem a2Update_def (γ d2 : ℝ) (q2 t22 : ℂ) (αBar2 lamA2 : ℝ) :
    a2Update γ d2 q2 t22 αBar2 lamA2 =
      (2 * γ * d2 * (star q2 * t22).re + αBar2 - γ * lamA2) /
        (1 + 2 * γ * d2 * ‖q2‖ ^ 2 * ‖t22‖ ^ 2) :=
  (rfl)

private lemma norm_sq_one_sub_star_real (q t : ℂ) (x : ℝ) :
    ‖1 - star q * (x : ℂ) * t‖ ^ 2 =
      1 - 2 * x * (q * star t).re + x ^ 2 * ‖q‖ ^ 2 * ‖t‖ ^ 2 := by
  rw [norm_sq_sub_complex, norm_one, one_pow]
  have hre : ((1 : ℂ) * star (star q * (x : ℂ) * t)).re = x * (q * star t).re := by
    simp only [one_mul, star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
    have hmul : (starRingEnd ℂ) t * ((x : ℂ) * q) = (x : ℂ) * (q * (starRingEnd ℂ) t) := by ring
    rw [hmul, Complex.re_ofReal_mul]
  have hnm : ‖star q * (x : ℂ) * t‖ ^ 2 = x ^ 2 * ‖q‖ ^ 2 * ‖t‖ ^ 2 := by
    simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [hre, hnm]; ring

/-- Global optimality of `a1Update` for the `α_1`-subproblem. -/
theorem a1Update_isMin {M N : ℕ} {γ d1 d2 : ℝ} (hγ : 0 < γ) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (q1 q2 : ℂ) (α2 : ℝ) (T TBar : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin M → ℂ)
    (w1 w2 wBar1 wBar2 : Fin N → ℂ) (αBar1 αBar2 σh_sq σn_sq : ℝ)
    (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ)
    (lamW1 lamW2 : Fin N → ℂ) (lamH lamT : Matrix (Fin 2) (Fin 2) ℂ) (lamA1 lamA2 : ℝ)
    (α1 : ℝ) :
    let α1Opt := a1Update γ d1 d2 q1 q2 (T 0 0) (T 0 1) αBar1 lamA1
    pddBsumObj γ d1 d2 q1 q2 α1Opt α2 T TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 ≤
      pddBsumObj γ d1 d2 q1 q2 α1 α2 T TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 := by
  intro α1Opt
  set a : ℝ := 1 + 2 * γ * d1 * ‖q1‖ ^ 2 * ‖T 0 0‖ ^ 2 + 2 * γ * d2 * ‖star q2 * T 0 1‖ ^ 2
  set b : ℝ := 2 * γ * d1 * (q1 * star (T 0 0)).re + αBar1 - γ * lamA1
  have ha : 0 < a := by dsimp only [a]; positivity
  have h2γ : 0 < 2 * γ := mul_pos zero_lt_two hγ
  have hObj : ∀ x : ℝ,
      2 * γ * pddBsumObj γ d1 d2 q1 q2 x α2 T TBar v w1 w2 wBar1 wBar2 αBar1 αBar2
          σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 -
        (a * x ^ 2 - 2 * b * x) =
      2 * γ * (d1 * (1 + σh_sq * (vecNormSq ((star q1) • w1) + vecNormSq ((star q1) • w2)) +
        σn_sq * ‖q1‖ ^ 2) + d2 * (‖1 - star q2 * (α2 : ℂ) * T 1 1‖ ^ 2 +
        σh_sq * (vecNormSq ((star q2) • w1) + vecNormSq ((star q2) • w2)) + σn_sq * ‖q2‖ ^ 2)) +
        (vecNormSq (w1 - wBar1 + (γ : ℂ) • lamW1) + vecNormSq (w2 - wBar2 + (γ : ℂ) • lamW2) +
          (∑ i : Fin 2, ∑ j : Fin 2,
            ‖T i j - channelTargetMatrix (effectiveChannel hAU1 hIU1 GAI v)
              (effectiveChannel hAU2 hIU2 GAI v) w1 w2 i j + (γ : ℂ) * lamH i j‖ ^ 2) +
          (∑ i : Fin 2, ∑ j : Fin 2, ‖T i j - TBar i j + (γ : ℂ) * lamT i j‖ ^ 2) +
          (αBar1 - γ * lamA1) ^ 2 + (α2 - αBar2 + γ * lamA2) ^ 2) := by
    intro x
    rw [pddBsumObj_def, wmmseF1_def, wmmseF2_def, penaltyQ_def,
      norm_sq_one_sub_star_real q1 (T 0 0) x]
    dsimp only [a, b]; field_simp [h2γ.ne']; ring
  have hle := complete_sq_real_isMin (b := b) (c := 0) ha α1
  have hba : b / a = α1Opt := by simp only [α1Opt, a1Update_def, a, b]
  rw [hba] at hle
  have hdiff := (hObj α1Opt).trans (hObj α1).symm
  exact le_of_mul_le_mul_left (by linarith) h2γ

/-- Global optimality of `a2Update` for the `α_2`-subproblem. -/
theorem a2Update_isMin {M N : ℕ} {γ d1 d2 : ℝ} (hγ : 0 < γ) (hd2 : 0 ≤ d2)
    (q1 q2 : ℂ) (α1 : ℝ) (T TBar : Matrix (Fin 2) (Fin 2) ℂ) (v : Fin M → ℂ)
    (w1 w2 wBar1 wBar2 : Fin N → ℂ) (αBar1 αBar2 σh_sq σn_sq : ℝ)
    (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ)
    (lamW1 lamW2 : Fin N → ℂ) (lamH lamT : Matrix (Fin 2) (Fin 2) ℂ) (lamA1 lamA2 : ℝ)
    (α2 : ℝ) :
    let α2Opt := a2Update γ d2 q2 (T 1 1) αBar2 lamA2
    pddBsumObj γ d1 d2 q1 q2 α1 α2Opt T TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 ≤
      pddBsumObj γ d1 d2 q1 q2 α1 α2 T TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 := by
  intro α2Opt
  set a : ℝ := 1 + 2 * γ * d2 * ‖q2‖ ^ 2 * ‖T 1 1‖ ^ 2
  set b : ℝ := 2 * γ * d2 * (star q2 * T 1 1).re + αBar2 - γ * lamA2
  have ha : 0 < a := by dsimp only [a]; positivity
  have h2γ : 0 < 2 * γ := mul_pos zero_lt_two hγ
  have hObj : ∀ x : ℝ,
      2 * γ * pddBsumObj γ d1 d2 q1 q2 α1 x T TBar v w1 w2 wBar1 wBar2 αBar1 αBar2
          σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 -
        (a * x ^ 2 - 2 * b * x) =
      2 * γ * (d1 * wmmseF1 q1 α1 (T 0 0) w1 w2 σh_sq σn_sq +
        d2 * (1 + α1 ^ 2 * ‖star q2 * T 0 1‖ ^ 2 +
          σh_sq * (vecNormSq ((star q2) • w1) + vecNormSq ((star q2) • w2)) + σn_sq * ‖q2‖ ^ 2)) +
        (vecNormSq (w1 - wBar1 + (γ : ℂ) • lamW1) + vecNormSq (w2 - wBar2 + (γ : ℂ) • lamW2) +
          (∑ i : Fin 2, ∑ j : Fin 2,
            ‖T i j - channelTargetMatrix (effectiveChannel hAU1 hIU1 GAI v)
              (effectiveChannel hAU2 hIU2 GAI v) w1 w2 i j + (γ : ℂ) * lamH i j‖ ^ 2) +
          (∑ i : Fin 2, ∑ j : Fin 2, ‖T i j - TBar i j + (γ : ℂ) * lamT i j‖ ^ 2) +
          (α1 - αBar1 + γ * lamA1) ^ 2 + (αBar2 - γ * lamA2) ^ 2) := by
    intro x
    rw [pddBsumObj_def, wmmseF2_def, penaltyQ_def, norm_sq_one_sub_star_real q2 (T 1 1) x,
      ← re_star_mul_eq q2 (T 1 1)]
    dsimp only [a, b]; field_simp [h2γ.ne']; ring
  have hle := complete_sq_real_isMin (b := b) (c := 0) ha α2
  have hba : b / a = α2Opt := by simp only [α2Opt, a2Update_def, a, b]
  rw [hba] at hle
  have hdiff := (hObj α2Opt).trans (hObj α2).symm
  exact le_of_mul_le_mul_left (by linarith) h2γ

/-! ### 3. Matrix Target Block Update `T` -/

/-- Closed-form BSUM update for `t_{11}`. -/
def t11Update (γ d1 α1 : ℝ) (q1 w1H_h1H tBar11 lamH11 lamT11 : ℂ) : ℂ :=
  ((2 * γ * d1 : ℝ) * q1 * (α1 : ℂ) + w1H_h1H + tBar11 - (γ : ℂ) * (lamH11 + lamT11)) /
    ((2 * γ * d1 * ‖q1‖ ^ 2 * α1 ^ 2 + 2 : ℝ) : ℂ)

/-- Definitional unfolding of `t11Update`. -/
theorem t11Update_def (γ d1 α1 : ℝ) (q1 w1H_h1H tBar11 lamH11 lamT11 : ℂ) :
    t11Update γ d1 α1 q1 w1H_h1H tBar11 lamH11 lamT11 =
      ((2 * γ * d1 : ℝ) * q1 * (α1 : ℂ) + w1H_h1H + tBar11 - (γ : ℂ) * (lamH11 + lamT11)) /
        ((2 * γ * d1 * ‖q1‖ ^ 2 * α1 ^ 2 + 2 : ℝ) : ℂ) :=
  (rfl)

/-- Closed-form BSUM update for `t_{12}`. -/
def t12Update (γ d2 α1 : ℝ) (q2 w1H_h2H tBar12 lamH12 lamT12 : ℂ) : ℂ :=
  (w1H_h2H + tBar12 - (γ : ℂ) * (lamH12 + lamT12)) /
    ((2 * γ * d2 * α1 ^ 2 * ‖q2‖ ^ 2 + 2 : ℝ) : ℂ)

/-- Definitional unfolding of `t12Update`. -/
theorem t12Update_def (γ d2 α1 : ℝ) (q2 w1H_h2H tBar12 lamH12 lamT12 : ℂ) :
    t12Update γ d2 α1 q2 w1H_h2H tBar12 lamH12 lamT12 =
      (w1H_h2H + tBar12 - (γ : ℂ) * (lamH12 + lamT12)) /
        ((2 * γ * d2 * α1 ^ 2 * ‖q2‖ ^ 2 + 2 : ℝ) : ℂ) :=
  (rfl)

/-- Closed-form BSUM update for `t_{21}`. -/
def t21Update (γ : ℝ) (w2H_h1H tBar21 lamH21 lamT21 : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (w2H_h1H + tBar21 - (γ : ℂ) * (lamH21 + lamT21))

/-- Definitional unfolding of `t21Update`. -/
theorem t21Update_def (γ : ℝ) (w2H_h1H tBar21 lamH21 lamT21 : ℂ) :
    t21Update γ w2H_h1H tBar21 lamH21 lamT21 =
      (1 / 2 : ℂ) * (w2H_h1H + tBar21 - (γ : ℂ) * (lamH21 + lamT21)) :=
  (rfl)

/-- Closed-form BSUM update for `t_{22}`. -/
def t22Update (γ d2 α2 : ℝ) (q2 w2H_h2H tBar22 lamH22 lamT22 : ℂ) : ℂ :=
  ((2 * γ * d2 : ℝ) * q2 * (α2 : ℂ) + w2H_h2H + tBar22 - (γ : ℂ) * (lamH22 + lamT22)) /
    ((2 * γ * d2 * ‖q2‖ ^ 2 * α2 ^ 2 + 2 : ℝ) : ℂ)

/-- Definitional unfolding of `t22Update`. -/
theorem t22Update_def (γ d2 α2 : ℝ) (q2 w2H_h2H tBar22 lamH22 lamT22 : ℂ) :
    t22Update γ d2 α2 q2 w2H_h2H tBar22 lamH22 lamT22 =
      ((2 * γ * d2 : ℝ) * q2 * (α2 : ℂ) + w2H_h2H + tBar22 - (γ : ℂ) * (lamH22 + lamT22)) /
        ((2 * γ * d2 * ‖q2‖ ^ 2 * α2 ^ 2 + 2 : ℝ) : ℂ) :=
  (rfl)

/-- Full closed-form BSUM update matrix for `T`. -/
def tUpdate {N : ℕ} (γ d1 d2 α1 α2 : ℝ) (q1 q2 : ℂ) (h1 h2 w1 w2 : Fin N → ℂ)
    (TBar lamH lamT : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let W_H := channelTargetMatrix h1 h2 w1 w2
  fin2Mat
    (t11Update γ d1 α1 q1 (W_H 0 0) (TBar 0 0) (lamH 0 0) (lamT 0 0))
    (t12Update γ d2 α1 q2 (W_H 0 1) (TBar 0 1) (lamH 0 1) (lamT 0 1))
    (t21Update γ (W_H 1 0) (TBar 1 0) (lamH 1 0) (lamT 1 0))
    (t22Update γ d2 α2 q2 (W_H 1 1) (TBar 1 1) (lamH 1 1) (lamT 1 1))

/-- Definitional unfolding of `tUpdate`. -/
theorem tUpdate_def {N : ℕ} (γ d1 d2 α1 α2 : ℝ) (q1 q2 : ℂ) (h1 h2 w1 w2 : Fin N → ℂ)
    (TBar lamH lamT : Matrix (Fin 2) (Fin 2) ℂ) :
    tUpdate γ d1 d2 α1 α2 q1 q2 h1 h2 w1 w2 TBar lamH lamT =
      let W_H := channelTargetMatrix h1 h2 w1 w2
      fin2Mat
        (t11Update γ d1 α1 q1 (W_H 0 0) (TBar 0 0) (lamH 0 0) (lamT 0 0))
        (t12Update γ d2 α1 q2 (W_H 0 1) (TBar 0 1) (lamH 0 1) (lamT 0 1))
        (t21Update γ (W_H 1 0) (TBar 1 0) (lamH 1 0) (lamT 1 0))
        (t22Update γ d2 α2 q2 (W_H 1 1) (TBar 1 1) (lamH 1 1) (lamT 1 1)) :=
  (rfl)

private lemma t_entry_isMin {a : ℝ} (ha : 0 ≤ a) (c0 c1 c2 z : ℂ) :
    let zOpt := (c0 + c1 + c2) / ((a + 2 : ℝ) : ℂ)
    a * ‖zOpt‖ ^ 2 - 2 * (zOpt * star c0).re + ‖zOpt - c1‖ ^ 2 + ‖zOpt - c2‖ ^ 2 ≤
      a * ‖z‖ ^ 2 - 2 * (z * star c0).re + ‖z - c1‖ ^ 2 + ‖z - c2‖ ^ 2 := by
  have h := complete_sq_complex a 1 1 (by linarith) c0 c1 c2 z
  dsimp only at h ⊢
  have hden : (a + 1 + 1 : ℝ) = a + 2 := by ring
  simpa only [one_mul, Complex.ofReal_one, hden, add_assoc] using h

private lemma t_sub_norm_sq_expand (q : ℂ) (α : ℝ) (t : ℂ) :
    ‖1 - star q * (α : ℂ) * t‖ ^ 2 =
      1 + α ^ 2 * ‖q‖ ^ 2 * ‖t‖ ^ 2 - 2 * (t * star (q * (α : ℂ))).re := by
  rw [norm_sq_sub_complex, norm_one, one_pow]
  have hre : ((1 : ℂ) * star (star q * (α : ℂ) * t)).re = (t * star (q * (α : ℂ))).re := by
    simp only [one_mul, star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
    rw [← Complex.star_def, re_star_mul_eq]
    congr 1
    simp only [Complex.star_def, star_mul, Complex.conj_ofReal]
    ring
  have hnm : ‖star q * (α : ℂ) * t‖ ^ 2 = α ^ 2 * ‖q‖ ^ 2 * ‖t‖ ^ 2 := by
    simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  rw [hre, hnm]; ring

private lemma tUpdate_obj_split {M N : ℕ} {γ d1 d2 : ℝ} (hγ : 0 < γ)
    (q1 q2 : ℂ) (α1 α2 : ℝ) (T TBar : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin M → ℂ) (w1 w2 wBar1 wBar2 : Fin N → ℂ) (αBar1 αBar2 σh_sq σn_sq : ℝ)
    (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ)
    (lamW1 lamW2 : Fin N → ℂ) (lamH lamT : Matrix (Fin 2) (Fin 2) ℂ) (lamA1 lamA2 : ℝ) :
    let W_H := channelTargetMatrix (effectiveChannel hAU1 hIU1 GAI v)
      (effectiveChannel hAU2 hIU2 GAI v) w1 w2
    2 * γ * pddBsumObj γ d1 d2 q1 q2 α1 α2 T TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 =
      ((2 * γ * d1 * ‖q1‖ ^ 2 * α1 ^ 2) * ‖T 0 0‖ ^ 2 -
          2 * (T 0 0 * star ((2 * γ * d1 : ℝ) * q1 * (α1 : ℂ))).re +
          ‖T 0 0 - (W_H 0 0 - (γ : ℂ) * lamH 0 0)‖ ^ 2 +
          ‖T 0 0 - (TBar 0 0 - (γ : ℂ) * lamT 0 0)‖ ^ 2) +
        ((2 * γ * d2 * α1 ^ 2 * ‖q2‖ ^ 2) * ‖T 0 1‖ ^ 2 +
          ‖T 0 1 - (W_H 0 1 - (γ : ℂ) * lamH 0 1)‖ ^ 2 +
          ‖T 0 1 - (TBar 0 1 - (γ : ℂ) * lamT 0 1)‖ ^ 2) +
        (‖T 1 0 - (W_H 1 0 - (γ : ℂ) * lamH 1 0)‖ ^ 2 +
          ‖T 1 0 - (TBar 1 0 - (γ : ℂ) * lamT 1 0)‖ ^ 2) +
        ((2 * γ * d2 * ‖q2‖ ^ 2 * α2 ^ 2) * ‖T 1 1‖ ^ 2 -
          2 * (T 1 1 * star ((2 * γ * d2 : ℝ) * q2 * (α2 : ℂ))).re +
          ‖T 1 1 - (W_H 1 1 - (γ : ℂ) * lamH 1 1)‖ ^ 2 +
          ‖T 1 1 - (TBar 1 1 - (γ : ℂ) * lamT 1 1)‖ ^ 2) +
        (2 * γ * (d1 * (1 + σh_sq * (vecNormSq ((star q1) • w1) + vecNormSq ((star q1) • w2)) +
          σn_sq * ‖q1‖ ^ 2) + d2 * (1 +
          σh_sq * (vecNormSq ((star q2) • w1) + vecNormSq ((star q2) • w2)) + σn_sq * ‖q2‖ ^ 2)) +
          vecNormSq (w1 - wBar1 + (γ : ℂ) • lamW1) + vecNormSq (w2 - wBar2 + (γ : ℂ) • lamW2) +
          (α1 - αBar1 + γ * lamA1) ^ 2 + (α2 - αBar2 + γ * lamA2) ^ 2) := by
  intro W_H
  rw [pddBsumObj_def, wmmseF1_def, wmmseF2_def, penaltyQ_def,
    t_sub_norm_sq_expand q1 α1 (T 0 0), t_sub_norm_sq_expand q2 α2 (T 1 1)]
  simp only [Fin.sum_univ_two, norm_mul, norm_star, mul_pow]
  have hre1 : (T 0 0 * star (((2 * γ * d1 : ℝ) : ℂ) * q1 * (α1 : ℂ))).re =
      2 * γ * d1 * (T 0 0 * star (q1 * (α1 : ℂ))).re := by
    have hfac : T 0 0 * star (((2 * γ * d1 : ℝ) : ℂ) * q1 * (α1 : ℂ)) =
        ((2 * γ * d1 : ℝ) : ℂ) * (T 0 0 * star (q1 * (α1 : ℂ))) := by
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    rw [hfac, Complex.re_ofReal_mul]
  have hre2 : (T 1 1 * star (((2 * γ * d2 : ℝ) : ℂ) * q2 * (α2 : ℂ))).re =
      2 * γ * d2 * (T 1 1 * star (q2 * (α2 : ℂ))).re := by
    have hfac : T 1 1 * star (((2 * γ * d2 : ℝ) : ℂ) * q2 * (α2 : ℂ)) =
        ((2 * γ * d2 : ℝ) : ℂ) * (T 1 1 * star (q2 * (α2 : ℂ))) := by
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    rw [hfac, Complex.re_ofReal_mul]
  have hr : ∀ i j : Fin 2,
      T i j - W_H i j + (γ : ℂ) * lamH i j = T i j - (W_H i j - (γ : ℂ) * lamH i j) := by
    intro i j; ring
  have hs : ∀ i j : Fin 2,
      T i j - TBar i j + (γ : ℂ) * lamT i j = T i j - (TBar i j - (γ : ℂ) * lamT i j) := by
    intro i j; ring
  have hγne : (2 * γ) ≠ 0 := (mul_pos zero_lt_two hγ).ne'
  change _ = _
  rw [hre1, hre2, hr 0 0, hr 0 1, hr 1 0, hr 1 1, hs 0 0, hs 0 1, hs 1 0, hs 1 1]
  field_simp [hγne]; ring

private lemma tUpdate_le_of_entries {M N : ℕ} {γ d1 d2 : ℝ} (hγ : 0 < γ)
    (q1 q2 : ℂ) (α1 α2 : ℝ) (TOpt TAlt TBar : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin M → ℂ) (w1 w2 wBar1 wBar2 : Fin N → ℂ) (αBar1 αBar2 σh_sq σn_sq : ℝ)
    (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ)
    (lamW1 lamW2 : Fin N → ℂ) (lamH lamT : Matrix (Fin 2) (Fin 2) ℂ) (lamA1 lamA2 : ℝ)
    (h00 : TOpt 0 0 = TAlt 0 0 ∨
      let W_H := channelTargetMatrix (effectiveChannel hAU1 hIU1 GAI v)
        (effectiveChannel hAU2 hIU2 GAI v) w1 w2
      (2 * γ * d1 * ‖q1‖ ^ 2 * α1 ^ 2) * ‖TOpt 0 0‖ ^ 2 -
          2 * (TOpt 0 0 * star ((2 * γ * d1 : ℝ) * q1 * (α1 : ℂ))).re +
          ‖TOpt 0 0 - (W_H 0 0 - (γ : ℂ) * lamH 0 0)‖ ^ 2 +
          ‖TOpt 0 0 - (TBar 0 0 - (γ : ℂ) * lamT 0 0)‖ ^ 2 ≤
        (2 * γ * d1 * ‖q1‖ ^ 2 * α1 ^ 2) * ‖TAlt 0 0‖ ^ 2 -
          2 * (TAlt 0 0 * star ((2 * γ * d1 : ℝ) * q1 * (α1 : ℂ))).re +
          ‖TAlt 0 0 - (W_H 0 0 - (γ : ℂ) * lamH 0 0)‖ ^ 2 +
          ‖TAlt 0 0 - (TBar 0 0 - (γ : ℂ) * lamT 0 0)‖ ^ 2)
    (h01 : TOpt 0 1 = TAlt 0 1 ∨
      let W_H := channelTargetMatrix (effectiveChannel hAU1 hIU1 GAI v)
        (effectiveChannel hAU2 hIU2 GAI v) w1 w2
      (2 * γ * d2 * α1 ^ 2 * ‖q2‖ ^ 2) * ‖TOpt 0 1‖ ^ 2 +
          ‖TOpt 0 1 - (W_H 0 1 - (γ : ℂ) * lamH 0 1)‖ ^ 2 +
          ‖TOpt 0 1 - (TBar 0 1 - (γ : ℂ) * lamT 0 1)‖ ^ 2 ≤
        (2 * γ * d2 * α1 ^ 2 * ‖q2‖ ^ 2) * ‖TAlt 0 1‖ ^ 2 +
          ‖TAlt 0 1 - (W_H 0 1 - (γ : ℂ) * lamH 0 1)‖ ^ 2 +
          ‖TAlt 0 1 - (TBar 0 1 - (γ : ℂ) * lamT 0 1)‖ ^ 2)
    (h10 : TOpt 1 0 = TAlt 1 0 ∨
      let W_H := channelTargetMatrix (effectiveChannel hAU1 hIU1 GAI v)
        (effectiveChannel hAU2 hIU2 GAI v) w1 w2
      ‖TOpt 1 0 - (W_H 1 0 - (γ : ℂ) * lamH 1 0)‖ ^ 2 +
          ‖TOpt 1 0 - (TBar 1 0 - (γ : ℂ) * lamT 1 0)‖ ^ 2 ≤
        ‖TAlt 1 0 - (W_H 1 0 - (γ : ℂ) * lamH 1 0)‖ ^ 2 +
          ‖TAlt 1 0 - (TBar 1 0 - (γ : ℂ) * lamT 1 0)‖ ^ 2)
    (h11 : TOpt 1 1 = TAlt 1 1 ∨
      let W_H := channelTargetMatrix (effectiveChannel hAU1 hIU1 GAI v)
        (effectiveChannel hAU2 hIU2 GAI v) w1 w2
      (2 * γ * d2 * ‖q2‖ ^ 2 * α2 ^ 2) * ‖TOpt 1 1‖ ^ 2 -
          2 * (TOpt 1 1 * star ((2 * γ * d2 : ℝ) * q2 * (α2 : ℂ))).re +
          ‖TOpt 1 1 - (W_H 1 1 - (γ : ℂ) * lamH 1 1)‖ ^ 2 +
          ‖TOpt 1 1 - (TBar 1 1 - (γ : ℂ) * lamT 1 1)‖ ^ 2 ≤
        (2 * γ * d2 * ‖q2‖ ^ 2 * α2 ^ 2) * ‖TAlt 1 1‖ ^ 2 -
          2 * (TAlt 1 1 * star ((2 * γ * d2 : ℝ) * q2 * (α2 : ℂ))).re +
          ‖TAlt 1 1 - (W_H 1 1 - (γ : ℂ) * lamH 1 1)‖ ^ 2 +
          ‖TAlt 1 1 - (TBar 1 1 - (γ : ℂ) * lamT 1 1)‖ ^ 2) :
    pddBsumObj γ d1 d2 q1 q2 α1 α2 TOpt TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 ≤
      pddBsumObj γ d1 d2 q1 q2 α1 α2 TAlt TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 := by
  have le00 :
      let W_H := channelTargetMatrix (effectiveChannel hAU1 hIU1 GAI v)
        (effectiveChannel hAU2 hIU2 GAI v) w1 w2
      (2 * γ * d1 * ‖q1‖ ^ 2 * α1 ^ 2) * ‖TOpt 0 0‖ ^ 2 -
          2 * (TOpt 0 0 * star ((2 * γ * d1 : ℝ) * q1 * (α1 : ℂ))).re +
          ‖TOpt 0 0 - (W_H 0 0 - (γ : ℂ) * lamH 0 0)‖ ^ 2 +
          ‖TOpt 0 0 - (TBar 0 0 - (γ : ℂ) * lamT 0 0)‖ ^ 2 ≤
        (2 * γ * d1 * ‖q1‖ ^ 2 * α1 ^ 2) * ‖TAlt 0 0‖ ^ 2 -
          2 * (TAlt 0 0 * star ((2 * γ * d1 : ℝ) * q1 * (α1 : ℂ))).re +
          ‖TAlt 0 0 - (W_H 0 0 - (γ : ℂ) * lamH 0 0)‖ ^ 2 +
          ‖TAlt 0 0 - (TBar 0 0 - (γ : ℂ) * lamT 0 0)‖ ^ 2 := by
    rcases h00 with h | h; · rw [h]
    · exact h
  have le01 :
      let W_H := channelTargetMatrix (effectiveChannel hAU1 hIU1 GAI v)
        (effectiveChannel hAU2 hIU2 GAI v) w1 w2
      (2 * γ * d2 * α1 ^ 2 * ‖q2‖ ^ 2) * ‖TOpt 0 1‖ ^ 2 +
          ‖TOpt 0 1 - (W_H 0 1 - (γ : ℂ) * lamH 0 1)‖ ^ 2 +
          ‖TOpt 0 1 - (TBar 0 1 - (γ : ℂ) * lamT 0 1)‖ ^ 2 ≤
        (2 * γ * d2 * α1 ^ 2 * ‖q2‖ ^ 2) * ‖TAlt 0 1‖ ^ 2 +
          ‖TAlt 0 1 - (W_H 0 1 - (γ : ℂ) * lamH 0 1)‖ ^ 2 +
          ‖TAlt 0 1 - (TBar 0 1 - (γ : ℂ) * lamT 0 1)‖ ^ 2 := by
    rcases h01 with h | h; · rw [h]
    · exact h
  have le10 :
      let W_H := channelTargetMatrix (effectiveChannel hAU1 hIU1 GAI v)
        (effectiveChannel hAU2 hIU2 GAI v) w1 w2
      ‖TOpt 1 0 - (W_H 1 0 - (γ : ℂ) * lamH 1 0)‖ ^ 2 +
          ‖TOpt 1 0 - (TBar 1 0 - (γ : ℂ) * lamT 1 0)‖ ^ 2 ≤
        ‖TAlt 1 0 - (W_H 1 0 - (γ : ℂ) * lamH 1 0)‖ ^ 2 +
          ‖TAlt 1 0 - (TBar 1 0 - (γ : ℂ) * lamT 1 0)‖ ^ 2 := by
    rcases h10 with h | h; · rw [h]
    · exact h
  have le11 :
      let W_H := channelTargetMatrix (effectiveChannel hAU1 hIU1 GAI v)
        (effectiveChannel hAU2 hIU2 GAI v) w1 w2
      (2 * γ * d2 * ‖q2‖ ^ 2 * α2 ^ 2) * ‖TOpt 1 1‖ ^ 2 -
          2 * (TOpt 1 1 * star ((2 * γ * d2 : ℝ) * q2 * (α2 : ℂ))).re +
          ‖TOpt 1 1 - (W_H 1 1 - (γ : ℂ) * lamH 1 1)‖ ^ 2 +
          ‖TOpt 1 1 - (TBar 1 1 - (γ : ℂ) * lamT 1 1)‖ ^ 2 ≤
        (2 * γ * d2 * ‖q2‖ ^ 2 * α2 ^ 2) * ‖TAlt 1 1‖ ^ 2 -
          2 * (TAlt 1 1 * star ((2 * γ * d2 : ℝ) * q2 * (α2 : ℂ))).re +
          ‖TAlt 1 1 - (W_H 1 1 - (γ : ℂ) * lamH 1 1)‖ ^ 2 +
          ‖TAlt 1 1 - (TBar 1 1 - (γ : ℂ) * lamT 1 1)‖ ^ 2 := by
    rcases h11 with h | h; · rw [h]
    · exact h
  have hsOpt := tUpdate_obj_split (d1 := d1) (d2 := d2) hγ q1 q2 α1 α2 TOpt TBar v w1 w2
    wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2
  have hsAlt := tUpdate_obj_split (d1 := d1) (d2 := d2) hγ q1 q2 α1 α2 TAlt TBar v w1 w2
    wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2
  dsimp only at hsOpt hsAlt le00 le01 le10 le11
  exact le_of_mul_le_mul_left (by linarith) (mul_pos zero_lt_two hγ)

/-- Entrywise global optimality of `t11Update` for `t_{11}`. -/
theorem t11Update_isMin {M N : ℕ} {γ d1 d2 : ℝ} (hγ : 0 < γ) (hd1 : 0 ≤ d1)
    (q1 q2 : ℂ) (α1 α2 : ℝ) (T TBar : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin M → ℂ) (w1 w2 wBar1 wBar2 : Fin N → ℂ) (αBar1 αBar2 σh_sq σn_sq : ℝ)
    (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ)
    (lamW1 lamW2 : Fin N → ℂ) (lamH lamT : Matrix (Fin 2) (Fin 2) ℂ) (lamA1 lamA2 : ℝ)
    (t11 : ℂ) :
    let h1 := effectiveChannel hAU1 hIU1 GAI v
    let h2 := effectiveChannel hAU2 hIU2 GAI v
    let t11Opt := t11Update γ d1 α1 q1 (channelTargetMatrix h1 h2 w1 w2 0 0)
      (TBar 0 0) (lamH 0 0) (lamT 0 0)
    let TOpt := fin2Mat t11Opt (T 0 1) (T 1 0) (T 1 1)
    let TAlt := fin2Mat t11 (T 0 1) (T 1 0) (T 1 1)
    pddBsumObj γ d1 d2 q1 q2 α1 α2 TOpt TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 ≤
      pddBsumObj γ d1 d2 q1 q2 α1 α2 TAlt TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 := by
  intro h1 h2 t11Opt TOpt TAlt
  set W_H := channelTargetMatrix h1 h2 w1 w2
  have hle := t_entry_isMin (by positivity : 0 ≤ 2 * γ * d1 * ‖q1‖ ^ 2 * α1 ^ 2)
    ((2 * γ * d1 : ℝ) * q1 * (α1 : ℂ)) (W_H 0 0 - (γ : ℂ) * lamH 0 0)
    (TBar 0 0 - (γ : ℂ) * lamT 0 0) t11
  have hOpt : ((2 * γ * d1 : ℝ) * q1 * (α1 : ℂ) + (W_H 0 0 - (γ : ℂ) * lamH 0 0) +
      (TBar 0 0 - (γ : ℂ) * lamT 0 0)) / ((2 * γ * d1 * ‖q1‖ ^ 2 * α1 ^ 2 + 2 : ℝ) : ℂ) =
      t11Opt := by simp only [t11Opt, t11Update_def, W_H]; congr 1; ring
  rw [hOpt] at hle
  refine tUpdate_le_of_entries hγ q1 q2 α1 α2 TOpt TAlt TBar v w1 w2 wBar1 wBar2 αBar1 αBar2
    σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 ?_
    (.inl (by simp [TOpt, TAlt])) (.inl (by simp [TOpt, TAlt])) (.inl (by simp [TOpt, TAlt]))
  exact .inr (by simpa only [TOpt, TAlt, fin2Mat_00] using hle)

/-- Entrywise global optimality of `t12Update` for `t_{12}`. -/
theorem t12Update_isMin {M N : ℕ} {γ d1 d2 : ℝ} (hγ : 0 < γ) (hd2 : 0 ≤ d2)
    (q1 q2 : ℂ) (α1 α2 : ℝ) (T TBar : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin M → ℂ) (w1 w2 wBar1 wBar2 : Fin N → ℂ) (αBar1 αBar2 σh_sq σn_sq : ℝ)
    (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ)
    (lamW1 lamW2 : Fin N → ℂ) (lamH lamT : Matrix (Fin 2) (Fin 2) ℂ) (lamA1 lamA2 : ℝ)
    (t12 : ℂ) :
    let h1 := effectiveChannel hAU1 hIU1 GAI v
    let h2 := effectiveChannel hAU2 hIU2 GAI v
    let t12Opt := t12Update γ d2 α1 q2 (channelTargetMatrix h1 h2 w1 w2 0 1)
      (TBar 0 1) (lamH 0 1) (lamT 0 1)
    let TOpt := fin2Mat (T 0 0) t12Opt (T 1 0) (T 1 1)
    let TAlt := fin2Mat (T 0 0) t12 (T 1 0) (T 1 1)
    pddBsumObj γ d1 d2 q1 q2 α1 α2 TOpt TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 ≤
      pddBsumObj γ d1 d2 q1 q2 α1 α2 TAlt TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 := by
  intro h1 h2 t12Opt TOpt TAlt
  set W_H := channelTargetMatrix h1 h2 w1 w2
  have hle := t_entry_isMin (by positivity : 0 ≤ 2 * γ * d2 * α1 ^ 2 * ‖q2‖ ^ 2)
    0 (W_H 0 1 - (γ : ℂ) * lamH 0 1) (TBar 0 1 - (γ : ℂ) * lamT 0 1) t12
  have hOpt : (0 + (W_H 0 1 - (γ : ℂ) * lamH 0 1) + (TBar 0 1 - (γ : ℂ) * lamT 0 1)) /
      ((2 * γ * d2 * α1 ^ 2 * ‖q2‖ ^ 2 + 2 : ℝ) : ℂ) = t12Opt := by
    simp only [t12Opt, t12Update_def, W_H]; congr 1; ring
  rw [hOpt] at hle
  simp only [star_zero, mul_zero, Complex.zero_re, sub_zero] at hle
  refine tUpdate_le_of_entries hγ q1 q2 α1 α2 TOpt TAlt TBar v w1 w2 wBar1 wBar2 αBar1 αBar2
    σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2
    (.inl (by simp [TOpt, TAlt])) ?_ (.inl (by simp [TOpt, TAlt])) (.inl (by simp [TOpt, TAlt]))
  exact .inr (by simpa only [TOpt, TAlt, fin2Mat_01] using hle)

/-- Entrywise global optimality of `t21Update` for `t_{21}`. -/
theorem t21Update_isMin {M N : ℕ} {γ d1 d2 : ℝ} (hγ : 0 < γ)
    (q1 q2 : ℂ) (α1 α2 : ℝ) (T TBar : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin M → ℂ) (w1 w2 wBar1 wBar2 : Fin N → ℂ) (αBar1 αBar2 σh_sq σn_sq : ℝ)
    (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ)
    (lamW1 lamW2 : Fin N → ℂ) (lamH lamT : Matrix (Fin 2) (Fin 2) ℂ) (lamA1 lamA2 : ℝ)
    (t21 : ℂ) :
    let h1 := effectiveChannel hAU1 hIU1 GAI v
    let h2 := effectiveChannel hAU2 hIU2 GAI v
    let t21Opt := t21Update γ (channelTargetMatrix h1 h2 w1 w2 1 0)
      (TBar 1 0) (lamH 1 0) (lamT 1 0)
    let TOpt := fin2Mat (T 0 0) (T 0 1) t21Opt (T 1 1)
    let TAlt := fin2Mat (T 0 0) (T 0 1) t21 (T 1 1)
    pddBsumObj γ d1 d2 q1 q2 α1 α2 TOpt TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 ≤
      pddBsumObj γ d1 d2 q1 q2 α1 α2 TAlt TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 := by
  intro h1 h2 t21Opt TOpt TAlt
  set W_H := channelTargetMatrix h1 h2 w1 w2
  have hle := t_entry_isMin le_rfl 0 (W_H 1 0 - (γ : ℂ) * lamH 1 0)
    (TBar 1 0 - (γ : ℂ) * lamT 1 0) t21
  have hOpt : (0 + (W_H 1 0 - (γ : ℂ) * lamH 1 0) + (TBar 1 0 - (γ : ℂ) * lamT 1 0)) /
      ((0 + 2 : ℝ) : ℂ) = t21Opt := by simp only [t21Opt, t21Update_def, W_H]; norm_num; ring
  rw [hOpt] at hle
  simp only [zero_mul, star_zero, mul_zero, Complex.zero_re, sub_zero, zero_add] at hle
  refine tUpdate_le_of_entries hγ q1 q2 α1 α2 TOpt TAlt TBar v w1 w2 wBar1 wBar2 αBar1 αBar2
    σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2
    (.inl (by simp [TOpt, TAlt])) (.inl (by simp [TOpt, TAlt])) ?_ (.inl (by simp [TOpt, TAlt]))
  exact .inr (by simpa only [TOpt, TAlt, fin2Mat_10] using hle)

/-- Entrywise global optimality of `t22Update` for `t_{22}`. -/
theorem t22Update_isMin {M N : ℕ} {γ d1 d2 : ℝ} (hγ : 0 < γ) (hd2 : 0 ≤ d2)
    (q1 q2 : ℂ) (α1 α2 : ℝ) (T TBar : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin M → ℂ) (w1 w2 wBar1 wBar2 : Fin N → ℂ) (αBar1 αBar2 σh_sq σn_sq : ℝ)
    (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ)
    (lamW1 lamW2 : Fin N → ℂ) (lamH lamT : Matrix (Fin 2) (Fin 2) ℂ) (lamA1 lamA2 : ℝ)
    (t22 : ℂ) :
    let h1 := effectiveChannel hAU1 hIU1 GAI v
    let h2 := effectiveChannel hAU2 hIU2 GAI v
    let t22Opt := t22Update γ d2 α2 q2 (channelTargetMatrix h1 h2 w1 w2 1 1)
      (TBar 1 1) (lamH 1 1) (lamT 1 1)
    let TOpt := fin2Mat (T 0 0) (T 0 1) (T 1 0) t22Opt
    let TAlt := fin2Mat (T 0 0) (T 0 1) (T 1 0) t22
    pddBsumObj γ d1 d2 q1 q2 α1 α2 TOpt TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 ≤
      pddBsumObj γ d1 d2 q1 q2 α1 α2 TAlt TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 := by
  intro h1 h2 t22Opt TOpt TAlt
  set W_H := channelTargetMatrix h1 h2 w1 w2
  have hle := t_entry_isMin (by positivity : 0 ≤ 2 * γ * d2 * ‖q2‖ ^ 2 * α2 ^ 2)
    ((2 * γ * d2 : ℝ) * q2 * (α2 : ℂ)) (W_H 1 1 - (γ : ℂ) * lamH 1 1)
    (TBar 1 1 - (γ : ℂ) * lamT 1 1) t22
  have hOpt : ((2 * γ * d2 : ℝ) * q2 * (α2 : ℂ) + (W_H 1 1 - (γ : ℂ) * lamH 1 1) +
      (TBar 1 1 - (γ : ℂ) * lamT 1 1)) / ((2 * γ * d2 * ‖q2‖ ^ 2 * α2 ^ 2 + 2 : ℝ) : ℂ) =
      t22Opt := by simp only [t22Opt, t22Update_def, W_H]; congr 1; ring
  rw [hOpt] at hle
  refine tUpdate_le_of_entries hγ q1 q2 α1 α2 TOpt TAlt TBar v w1 w2 wBar1 wBar2 αBar1 αBar2
    σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2
    (.inl (by simp [TOpt, TAlt])) (.inl (by simp [TOpt, TAlt])) (.inl (by simp [TOpt, TAlt])) ?_
  exact .inr (by simpa only [TOpt, TAlt, fin2Mat_11] using hle)

/-- Joint global optimality of `tUpdate` over all `T ∈ ℂ^{2 × 2}`. -/
theorem tUpdate_isMin {M N : ℕ} {γ d1 d2 : ℝ} (hγ : 0 < γ) (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2)
    (q1 q2 : ℂ) (α1 α2 : ℝ) (T TBar : Matrix (Fin 2) (Fin 2) ℂ)
    (v : Fin M → ℂ) (w1 w2 wBar1 wBar2 : Fin N → ℂ) (αBar1 αBar2 σh_sq σn_sq : ℝ)
    (hAU1 hAU2 : Fin N → ℂ) (hIU1 hIU2 : Fin M → ℂ) (GAI : Matrix (Fin M) (Fin N) ℂ)
    (lamW1 lamW2 : Fin N → ℂ) (lamH lamT : Matrix (Fin 2) (Fin 2) ℂ) (lamA1 lamA2 : ℝ) :
    let h1 := effectiveChannel hAU1 hIU1 GAI v
    let h2 := effectiveChannel hAU2 hIU2 GAI v
    let TOpt := tUpdate γ d1 d2 α1 α2 q1 q2 h1 h2 w1 w2 TBar lamH lamT
    pddBsumObj γ d1 d2 q1 q2 α1 α2 TOpt TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 ≤
      pddBsumObj γ d1 d2 q1 q2 α1 α2 T TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
        hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 := by
  intro h1 h2 TOpt
  set T1 := fin2Mat (TOpt 0 0) (T 0 1) (T 1 0) (T 1 1)
  set T2 := fin2Mat (TOpt 0 0) (TOpt 0 1) (T 1 0) (T 1 1)
  set T3 := fin2Mat (TOpt 0 0) (TOpt 0 1) (TOpt 1 0) (T 1 1)
  have hTeq : fin2Mat (T 0 0) (T 0 1) (T 1 0) (T 1 1) = T := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hOptEq : fin2Mat (TOpt 0 0) (TOpt 0 1) (TOpt 1 0) (TOpt 1 1) = TOpt := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have he : TOpt 0 0 = t11Update γ d1 α1 q1 (channelTargetMatrix h1 h2 w1 w2 0 0)
      (TBar 0 0) (lamH 0 0) (lamT 0 0) ∧
      TOpt 0 1 = t12Update γ d2 α1 q2 (channelTargetMatrix h1 h2 w1 w2 0 1)
      (TBar 0 1) (lamH 0 1) (lamT 0 1) ∧
      TOpt 1 0 = t21Update γ (channelTargetMatrix h1 h2 w1 w2 1 0)
      (TBar 1 0) (lamH 1 0) (lamT 1 0) ∧
      TOpt 1 1 = t22Update γ d2 α2 q2 (channelTargetMatrix h1 h2 w1 w2 1 1)
      (TBar 1 1) (lamH 1 1) (lamT 1 1) := by
    simp [TOpt, tUpdate_def]
  have h1' : pddBsumObj γ d1 d2 q1 q2 α1 α2 T1 TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
      hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 ≤
    pddBsumObj γ d1 d2 q1 q2 α1 α2 T TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
      hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 := by
    have h := t11Update_isMin (d2 := d2) hγ hd1 q1 q2 α1 α2 T TBar v w1 w2 wBar1 wBar2
      αBar1 αBar2 σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 (T 0 0)
    change pddBsumObj γ d1 d2 q1 q2 α1 α2
        (fin2Mat (t11Update γ d1 α1 q1 (channelTargetMatrix h1 h2 w1 w2 0 0)
          (TBar 0 0) (lamH 0 0) (lamT 0 0)) (T 0 1) (T 1 0) (T 1 1))
        TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI
        lamW1 lamW2 lamH lamT lamA1 lamA2 ≤
      pddBsumObj γ d1 d2 q1 q2 α1 α2
        (fin2Mat (T 0 0) (T 0 1) (T 1 0) (T 1 1))
        TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI
        lamW1 lamW2 lamH lamT lamA1 lamA2 at h
    rwa [← he.1, hTeq] at h
  have h2' : pddBsumObj γ d1 d2 q1 q2 α1 α2 T2 TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
      hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 ≤
    pddBsumObj γ d1 d2 q1 q2 α1 α2 T1 TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
      hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 := by
    have h := t12Update_isMin (d1 := d1) hγ hd2 q1 q2 α1 α2 T1 TBar v w1 w2 wBar1 wBar2
      αBar1 αBar2 σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 (T 0 1)
    change pddBsumObj γ d1 d2 q1 q2 α1 α2
        (fin2Mat (T1 0 0) (t12Update γ d2 α1 q2 (channelTargetMatrix h1 h2 w1 w2 0 1)
          (TBar 0 1) (lamH 0 1) (lamT 0 1)) (T1 1 0) (T1 1 1))
        TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI
        lamW1 lamW2 lamH lamT lamA1 lamA2 ≤
      pddBsumObj γ d1 d2 q1 q2 α1 α2
        (fin2Mat (T1 0 0) (T 0 1) (T1 1 0) (T1 1 1))
        TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI
        lamW1 lamW2 lamH lamT lamA1 lamA2 at h
    have hA1 : fin2Mat (T1 0 0) (T 0 1) (T1 1 0) (T1 1 1) = T1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [T1]
    have hA2 : fin2Mat (T1 0 0) (TOpt 0 1) (T1 1 0) (T1 1 1) = T2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [T1, T2]
    rwa [← he.2.1, hA1, hA2] at h
  have h3' : pddBsumObj γ d1 d2 q1 q2 α1 α2 T3 TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
      hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 ≤
    pddBsumObj γ d1 d2 q1 q2 α1 α2 T2 TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
      hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 := by
    have h := t21Update_isMin (d1 := d1) (d2 := d2) hγ q1 q2 α1 α2 T2 TBar v w1 w2 wBar1 wBar2
      αBar1 αBar2 σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 (T 1 0)
    change pddBsumObj γ d1 d2 q1 q2 α1 α2
        (fin2Mat (T2 0 0) (T2 0 1) (t21Update γ (channelTargetMatrix h1 h2 w1 w2 1 0)
          (TBar 1 0) (lamH 1 0) (lamT 1 0)) (T2 1 1))
        TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI
        lamW1 lamW2 lamH lamT lamA1 lamA2 ≤
      pddBsumObj γ d1 d2 q1 q2 α1 α2
        (fin2Mat (T2 0 0) (T2 0 1) (T 1 0) (T2 1 1))
        TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI
        lamW1 lamW2 lamH lamT lamA1 lamA2 at h
    have hB1 : fin2Mat (T2 0 0) (T2 0 1) (T 1 0) (T2 1 1) = T2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [T2]
    have hB2 : fin2Mat (T2 0 0) (T2 0 1) (TOpt 1 0) (T2 1 1) = T3 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [T2, T3]
    rwa [← he.2.2.1, hB1, hB2] at h
  have h4' : pddBsumObj γ d1 d2 q1 q2 α1 α2 TOpt TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
      hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 ≤
    pddBsumObj γ d1 d2 q1 q2 α1 α2 T3 TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq
      hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 := by
    have h := t22Update_isMin (d1 := d1) hγ hd2 q1 q2 α1 α2 T3 TBar v w1 w2 wBar1 wBar2
      αBar1 αBar2 σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI lamW1 lamW2 lamH lamT lamA1 lamA2 (T 1 1)
    change pddBsumObj γ d1 d2 q1 q2 α1 α2
        (fin2Mat (T3 0 0) (T3 0 1) (T3 1 0) (t22Update γ d2 α2 q2
          (channelTargetMatrix h1 h2 w1 w2 1 1) (TBar 1 1) (lamH 1 1) (lamT 1 1)))
        TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI
        lamW1 lamW2 lamH lamT lamA1 lamA2 ≤
      pddBsumObj γ d1 d2 q1 q2 α1 α2
        (fin2Mat (T3 0 0) (T3 0 1) (T3 1 0) (T 1 1))
        TBar v w1 w2 wBar1 wBar2 αBar1 αBar2 σh_sq σn_sq hAU1 hAU2 hIU1 hIU2 GAI
        lamW1 lamW2 lamH lamT lamA1 lamA2 at h
    have hC1 : fin2Mat (T3 0 0) (T3 0 1) (T3 1 0) (T 1 1) = T3 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [T3]
    have hC2 : fin2Mat (T3 0 0) (T3 0 1) (T3 1 0) (TOpt 1 1) = TOpt := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [T3]
    rwa [← he.2.2.2, hC1, hC2] at h
  exact le_trans h4' (le_trans h3' (le_trans h2' h1'))

end Papers.arxiv_2203_03004
