module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hennes Hajduk, Dmitri Kuzmin,
   "Bound-preserving and entropy-stable algebraic flux correction schemes for the shallow water
   equations with topography", arXiv:2207.07261, https://arxiv.org/abs/2207.07261v1. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_07261.LowOrder
public import Papers.arxiv_2207_07261.MonolithicLimiting
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Momentum Monolithic Convex Limiting for Shallow Water Equations with Topography

Formalizes the sharp repaired momentum limiting of Section 3.3 (`L743–779`) of
`arXiv:2207.07261v1` (`iccfd11-3003.tex`) under standard Lean axioms:
1. Repaired local velocity bounds (`localVelElem`, `localVelMin`, `localVelMax`) dividing by the
   bathymetry-limited height bar state $\bar{h}_{ij}^b$ (Erratum 1 Part B repair) and verifying
   low-order membership (`lowOrderMomBarState_mem_velBounds`).
2. Repaired momentum auxiliary and limited fluxes (`momFluxG`, `limitedMomFluxG`,
   `limitedMomFlux`, `limitedMomBarState`) using $\bar{h}_{ij}^{b,*}$ (Erratum 1 Part A repair),
   skew-symmetry, zero-preservation, edge conservation, and sharp velocity-bounds preservation
   (`limitedMomBarState_mem_velBounds`).

## Source correspondence

- `iccfd11-3003.tex`, Section 3.3 (`L743–779`).
- `Papers/arxiv_2207_07261/README.md` (`## Formalization Notes`), Note 1 (`L746–776`).
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_07261

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### Private Scalar MCL Helpers -/

private def scalarMcl (dVal fVal upA upB dnA dnB : ℝ) : ℝ :=
  if 0 ≤ fVal then min fVal (2 * dVal * min upA upB)
  else max fVal (2 * dVal * max dnA dnB)

private lemma neg_min_eq (a b : ℝ) : -min a b = max (-a) (-b) := by
  rcases le_total a b with h | h <;> simp [h]

private lemma neg_max_eq (a b : ℝ) : -max a b = min (-a) (-b) := by
  rcases le_total a b with h | h <;> simp [h]

private lemma scalarMcl_skew {dVal fVal upA upB dnA dnB : ℝ} (hd : 0 ≤ dVal)
    (hupA : 0 ≤ upA) (hupB : 0 ≤ upB) (hdnA : dnA ≤ 0) (hdnB : dnB ≤ 0) :
    scalarMcl dVal fVal upA upB dnA dnB =
      -scalarMcl dVal (-fVal) (-dnB) (-dnA) (-upB) (-upA) := by
  rw [scalarMcl, scalarMcl]
  rcases lt_trichotomy fVal 0 with hlt | rfl | hgt
  · have hpf : 0 ≤ -fVal := by linarith
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hlt)),
      ite_eq_left_iff.mpr (fun h ↦ absurd hpf h), neg_min_eq, neg_neg]
    congr 1; rw [← neg_max_eq, max_comm]; ring
  · have h1 : 0 ≤ 2 * dVal * min upA upB := mul_nonneg (by linarith) (le_min hupA hupB)
    have h2 : 0 ≤ 2 * dVal * min (-dnB) (-dnA) :=
      mul_nonneg (by linarith) (le_min (by linarith) (by linarith))
    simp [min_eq_left h1, min_eq_left h2]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hgt.le h),
      ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)), neg_max_eq, neg_neg]
    congr 1; rw [← neg_min_eq, min_comm]; ring

private lemma scalarMcl_bounds {dVal fVal upA upB dnA dnB : ℝ} (hd : 0 ≤ dVal)
    (hupA : 0 ≤ upA) (hupB : 0 ≤ upB) (hdnA : dnA ≤ 0) (hdnB : dnB ≤ 0) :
    2 * dVal * dnA ≤ scalarMcl dVal fVal upA upB dnA dnB ∧
      scalarMcl dVal fVal upA upB dnA dnB ≤ 2 * dVal * upA ∧
      2 * dVal * dnB ≤ scalarMcl dVal fVal upA upB dnA dnB ∧
      scalarMcl dVal fVal upA upB dnA dnB ≤ 2 * dVal * upB := by
  have h2d : 0 ≤ 2 * dVal := by linarith
  have hm1 : 0 ≤ 2 * dVal * min upA upB := mul_nonneg h2d (le_min hupA hupB)
  have hm2 : 2 * dVal * max dnA dnB ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2d (max_le hdnA hdnB)
  rw [scalarMcl]; split_ifs with hf
  · exact ⟨(mul_nonpos_of_nonneg_of_nonpos h2d hdnA).trans (le_min hf hm1),
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (min_le_left _ _) h2d),
      (mul_nonpos_of_nonneg_of_nonpos h2d hdnB).trans (le_min hf hm1),
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) h2d)⟩
  · have hfn : fVal ≤ 0 := (not_le.mp hf).le
    exact ⟨(mul_le_mul_of_nonneg_left (le_max_left _ _) h2d).trans (le_max_right _ _),
      (max_le hfn hm2).trans (mul_nonneg h2d hupA),
      (mul_le_mul_of_nonneg_left (le_max_right _ _) h2d).trans (le_max_right _ _),
      (max_le hfn hm2).trans (mul_nonneg h2d hupB)⟩

private lemma scalarMcl_eq_self {dVal fVal upA upB dnA dnB : ℝ}
    (hupA : fVal ≤ 2 * dVal * upA) (hupB : fVal ≤ 2 * dVal * upB)
    (hdnA : 2 * dVal * dnA ≤ fVal) (hdnB : 2 * dVal * dnB ≤ fVal) (h2d : 0 ≤ 2 * dVal) :
    scalarMcl dVal fVal upA upB dnA dnB = fVal := by
  rw [scalarMcl]; split_ifs
  · exact min_eq_left (by rw [mul_min_of_nonneg _ _ h2d]; exact le_min hupA hupB)
  · exact max_eq_left (by rw [mul_max_of_nonneg _ _ h2d]; exact max_le hdnA hdnB)

/-! ### 1. Sharp Velocity Bounds and Momentum MCL (`L746–779`) -/

section SharpMomentumMCL

variable {ι : Type*} {d : ℕ}

/-- Repaired velocity candidate $\overline{(h\mathbf{v})}_{ij}^b / \bar{h}_{ij}^b$ (`L774–775`),
falling back to $\bar{\mathbf{v}}_{ij}$ when $\bar{h}_{ij}^b \le 0$. -/
def localVelElem (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (i j : ι) : Euc[d] :=
  if lowOrderHeightBarState d_coeff c h b hv i j ≤ 0 then
    velocityBarState g d_coeff c h b hv v i j
  else
    (lowOrderHeightBarState d_coeff c h b hv i j)⁻¹ • lowOrderMomBarState g d_coeff c h b hv v i j

@[grind =]
theorem localVelElem_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (i j : ι) : localVelElem g d_coeff c h b hv v i j =
      if lowOrderHeightBarState d_coeff c h b hv i j ≤ 0 then
        velocityBarState g d_coeff c h b hv v i j
      else (lowOrderHeightBarState d_coeff c h b hv i j)⁻¹ •
        lowOrderMomBarState g d_coeff c h b hv v i j := by unfold localVelElem; rfl

/-- Sharp repaired local lower velocity bound $\mathbf{v}_i^{\min}$ (`L774`). -/
def localVelMin [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d]) (i : ι) : Euc[d] :=
  WithLp.toLp 2 fun k ↦
    if hne : ((stencil i).erase i).Nonempty then ((stencil i).erase i).inf' hne fun j ↦
      min ((velocityBarState g d_coeff c h b hv v i j).ofLp k)
        ((localVelElem g d_coeff c h b hv v i j).ofLp k)
    else (v i).ofLp k

@[grind =]
theorem localVelMin_apply [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d]) (i : ι) :
    localVelMin g stencil d_coeff c h b hv v i = WithLp.toLp 2 fun k ↦
      if hne : ((stencil i).erase i).Nonempty then ((stencil i).erase i).inf' hne fun j ↦
        min ((velocityBarState g d_coeff c h b hv v i j).ofLp k)
          ((localVelElem g d_coeff c h b hv v i j).ofLp k)
      else (v i).ofLp k := by unfold localVelMin; rfl

/-- Sharp repaired local upper velocity bound $\mathbf{v}_i^{\max}$ (`L775`). -/
def localVelMax [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d]) (i : ι) : Euc[d] :=
  WithLp.toLp 2 fun k ↦
    if hne : ((stencil i).erase i).Nonempty then ((stencil i).erase i).sup' hne fun j ↦
      max ((velocityBarState g d_coeff c h b hv v i j).ofLp k)
        ((localVelElem g d_coeff c h b hv v i j).ofLp k)
    else (v i).ofLp k

@[grind =]
theorem localVelMax_apply [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d]) (i : ι) :
    localVelMax g stencil d_coeff c h b hv v i = WithLp.toLp 2 fun k ↦
      if hne : ((stencil i).erase i).Nonempty then ((stencil i).erase i).sup' hne fun j ↦
        max ((velocityBarState g d_coeff c h b hv v i j).ofLp k)
          ((localVelElem g d_coeff c h b hv v i j).ofLp k)
      else (v i).ofLp k := by unfold localVelMax; rfl

theorem localVelMin_le_velocityBarState [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d])
    {i j : ι} (hj : j ∈ (stencil i).erase i) (k : Fin d) :
    (localVelMin g stencil d_coeff c h b hv v i).ofLp k ≤
      (velocityBarState g d_coeff c h b hv v i j).ofLp k := by
  rw [localVelMin_apply, WithLp.ofLp_toLp]; dsimp only; split_ifs with hne
  exacts [(Finset.inf'_le _ hj).trans (min_le_left _ _), absurd ⟨j, hj⟩ hne]

theorem velocityBarState_le_localVelMax [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d])
    {i j : ι} (hj : j ∈ (stencil i).erase i) (k : Fin d) :
    (velocityBarState g d_coeff c h b hv v i j).ofLp k ≤
      (localVelMax g stencil d_coeff c h b hv v i).ofLp k := by
  rw [localVelMax_apply, WithLp.ofLp_toLp]; dsimp only; split_ifs with hne
  exacts [le_trans (le_max_left _ _) (Finset.le_sup' (fun j ↦
    max ((velocityBarState g d_coeff c h b hv v i j).ofLp k)
      ((localVelElem g d_coeff c h b hv v i j).ofLp k)) hj), absurd ⟨j, hj⟩ hne]

theorem localVelMin_le_localVelElem [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d])
    {i j : ι} (hj : j ∈ (stencil i).erase i) (k : Fin d) :
    (localVelMin g stencil d_coeff c h b hv v i).ofLp k ≤
      (localVelElem g d_coeff c h b hv v i j).ofLp k := by
  rw [localVelMin_apply, WithLp.ofLp_toLp]; dsimp only; split_ifs with hne
  exacts [(Finset.inf'_le _ hj).trans (min_le_right _ _), absurd ⟨j, hj⟩ hne]

theorem localVelElem_le_localVelMax [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d])
    {i j : ι} (hj : j ∈ (stencil i).erase i) (k : Fin d) :
    (localVelElem g d_coeff c h b hv v i j).ofLp k ≤
      (localVelMax g stencil d_coeff c h b hv v i).ofLp k := by
  rw [localVelMax_apply, WithLp.ofLp_toLp]; dsimp only; split_ifs with hne
  exacts [le_trans (le_max_right _ _) (Finset.le_sup' (fun j ↦
    max ((velocityBarState g d_coeff c h b hv v i j).ofLp k)
      ((localVelElem g d_coeff c h b hv v i j).ofLp k)) hj), absurd ⟨j, hj⟩ hne]

/-- Low-order discharge bar states satisfy the sharp local velocity bounds when
$0 < \bar{h}_{ij}^b$. -/
theorem lowOrderMomBarState_mem_velBounds [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d])
    {i j : ι} (hj : j ∈ (stencil i).erase i)
    (hhb : 0 < lowOrderHeightBarState d_coeff c h b hv i j) (k : Fin d) :
    lowOrderHeightBarState d_coeff c h b hv i j *
        (localVelMin g stencil d_coeff c h b hv v i).ofLp k ≤
      (lowOrderMomBarState g d_coeff c h b hv v i j).ofLp k ∧
    (lowOrderMomBarState g d_coeff c h b hv v i j).ofLp k ≤
      lowOrderHeightBarState d_coeff c h b hv i j *
        (localVelMax g stencil d_coeff c h b hv v i).ofLp k := by
  rw [show (lowOrderMomBarState g d_coeff c h b hv v i j).ofLp k =
      lowOrderHeightBarState d_coeff c h b hv i j * (localVelElem g d_coeff c h b hv v i j).ofLp k
    by rw [localVelElem_apply, ite_eq_right_iff.mpr (fun hn ↦ absurd hn (not_le.mpr hhb)),
      PiLp.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hhb.ne']]
  exact ⟨mul_le_mul_of_nonneg_left (localVelMin_le_localVelElem g stencil d_coeff c h b hv v hj k)
      hhb.le,
    mul_le_mul_of_nonneg_left (localVelElem_le_localVelMax g stencil d_coeff c h b hv v hj k)
      hhb.le⟩

/-- Sharp repaired auxiliary flux $\vec{g}_{ij}^{h\mathbf{v}}$ (`L751`) using
$\bar{h}_{ij}^{b,*}$. -/
def momFluxG (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d]) (i j : ι) : Euc[d] :=
  f_hv i j + (2 * d_coeff i j) • (lowOrderMomBarState g d_coeff c h b hv v i j -
    limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j •
      velocityBarState g d_coeff c h b hv v i j)

@[grind =]
theorem momFluxG_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d]) (i j : ι) :
    momFluxG g d_coeff c h b hv v fStar_h f_hv i j = f_hv i j + (2 * d_coeff i j) •
      (lowOrderMomBarState g d_coeff c h b hv v i j -
        limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j •
          velocityBarState g d_coeff c h b hv v i j) := by unfold momFluxG; rfl

/-- Sharp repaired limited auxiliary flux $\vec{g}_{ij}^{h\mathbf{v},*}$ (`L757–761`) using
$\bar{h}_{ij}^{b,*}, \bar{h}_{ji}^{b,*}$. -/
def limitedMomFluxG (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v vMin vMax : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d])
    (i j : ι) : Euc[d] :=
  WithLp.toLp 2 fun k ↦
    let gij := (momFluxG g d_coeff c h b hv v fStar_h f_hv i j).ofLp k
    let hbi := limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j
    let hbj := limitedLowOrderHeightBarState d_coeff c h b hv fStar_h j i
    let vbar := (velocityBarState g d_coeff c h b hv v i j).ofLp k
    if 0 ≤ gij then min gij (2 * d_coeff i j *
      min (hbi * ((vMax i).ofLp k - vbar)) (hbj * (vbar - (vMin j).ofLp k)))
    else max gij (2 * d_coeff i j *
      max (hbi * ((vMin i).ofLp k - vbar)) (hbj * (vbar - (vMax j).ofLp k)))

@[grind =]
theorem limitedMomFluxG_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v vMin vMax : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d])
    (i j : ι) :
    limitedMomFluxG g d_coeff c h b hv v vMin vMax fStar_h f_hv i j =
      WithLp.toLp 2 fun k ↦
        let gij := (momFluxG g d_coeff c h b hv v fStar_h f_hv i j).ofLp k
        let hbi := limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j
        let hbj := limitedLowOrderHeightBarState d_coeff c h b hv fStar_h j i
        let vbar := (velocityBarState g d_coeff c h b hv v i j).ofLp k
        if 0 ≤ gij then min gij (2 * d_coeff i j *
          min (hbi * ((vMax i).ofLp k - vbar)) (hbj * (vbar - (vMin j).ofLp k)))
        else max gij (2 * d_coeff i j *
          max (hbi * ((vMin i).ofLp k - vbar)) (hbj * (vbar - (vMax j).ofLp k)))
  := by unfold limitedMomFluxG; rfl

/-- Sharp repaired flux-corrected momentum flux $\vec{f}_{ij}^{h\mathbf{v},*}$ (`L766`) using
$\bar{h}_{ij}^{b,*}$. -/
def limitedMomFlux (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v vMin vMax : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d])
    (i j : ι) : Euc[d] :=
  limitedMomFluxG g d_coeff c h b hv v vMin vMax fStar_h f_hv i j - (2 * d_coeff i j) •
    (lowOrderMomBarState g d_coeff c h b hv v i j -
      limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j •
        velocityBarState g d_coeff c h b hv v i j)

@[grind =]
theorem limitedMomFlux_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v vMin vMax : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d])
    (i j : ι) :
    limitedMomFlux g d_coeff c h b hv v vMin vMax fStar_h f_hv i j =
      limitedMomFluxG g d_coeff c h b hv v vMin vMax fStar_h f_hv i j - (2 * d_coeff i j) •
        (lowOrderMomBarState g d_coeff c h b hv v i j -
          limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j •
            velocityBarState g d_coeff c h b hv v i j) := by unfold limitedMomFlux; rfl

/-- Flux-corrected momentum bar state $\overline{(h\mathbf{v})}_{ij}^{b,*}$ (`L747`, `L767`). -/
def limitedMomBarState (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (fStar_hv : ι → ι → Euc[d]) (i j : ι) : Euc[d] :=
  lowOrderMomBarState g d_coeff c h b hv v i j + (1 / (2 * d_coeff i j)) • fStar_hv i j

@[grind =]
theorem limitedMomBarState_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (fStar_hv : ι → ι → Euc[d]) (i j : ι) :
    limitedMomBarState g d_coeff c h b hv v fStar_hv i j =
      lowOrderMomBarState g d_coeff c h b hv v i j + (1 / (2 * d_coeff i j)) • fStar_hv i j
  := by unfold limitedMomBarState; rfl

private lemma d_smul_velocityBarState_cancel (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (fStar_h : ι → ι → ℝ) {i j : ι}
    (hd : d_coeff i j = d_coeff j i) (hf_h : fStar_h i j = -fStar_h j i)
    (hvel : lowOrderHeightBarState d_coeff c h b hv i j +
        lowOrderHeightBarState d_coeff c h b hv j i ≠ 0 ∨
      lowOrderMomBarState g d_coeff c h b hv v i j +
        lowOrderMomBarState g d_coeff c h b hv v j i = 0) :
    (2 * d_coeff i j) • (lowOrderMomBarState g d_coeff c h b hv v i j -
        limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j •
          velocityBarState g d_coeff c h b hv v i j) +
      (2 * d_coeff j i) • (lowOrderMomBarState g d_coeff c h b hv v j i -
        limitedLowOrderHeightBarState d_coeff c h b hv fStar_h j i •
          velocityBarState g d_coeff c h b hv v j i) = 0 := by
  rw [← hd, ← smul_add, velocityBarState_symm g d_coeff c h b hv v j i,
    show (lowOrderMomBarState g d_coeff c h b hv v i j -
        limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j •
          velocityBarState g d_coeff c h b hv v i j) +
      (lowOrderMomBarState g d_coeff c h b hv v j i -
        limitedLowOrderHeightBarState d_coeff c h b hv fStar_h j i •
          velocityBarState g d_coeff c h b hv v i j) =
      (lowOrderMomBarState g d_coeff c h b hv v i j +
        lowOrderMomBarState g d_coeff c h b hv v j i) -
      (limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j +
        limitedLowOrderHeightBarState d_coeff c h b hv fStar_h j i) •
        velocityBarState g d_coeff c h b hv v i j by module,
    limitedLowOrderHeightBarState_add_symm d_coeff c h b hv fStar_h hd hf_h,
    velocityBarState_apply]
  rcases hvel with hne | h0
  · rw [smul_smul, mul_inv_cancel₀ hne, one_smul, sub_self, smul_zero]
  · rw [h0, smul_zero, smul_zero, sub_self, smul_zero]

/-- Skew-symmetry of the repaired auxiliary flux: $\vec{g}_{ij}^{h\mathbf{v}} +
\vec{g}_{ji}^{h\mathbf{v}} = \vec{0}$ (`L753`). -/
theorem momFluxG_skew (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d]) {i j : ι}
    (hf_hv : f_hv i j = -f_hv j i) (hf_h : fStar_h i j = -fStar_h j i)
    (hd : d_coeff i j = d_coeff j i)
    (hvel : lowOrderHeightBarState d_coeff c h b hv i j +
        lowOrderHeightBarState d_coeff c h b hv j i ≠ 0 ∨
      lowOrderMomBarState g d_coeff c h b hv v i j +
        lowOrderMomBarState g d_coeff c h b hv v j i = 0) :
    momFluxG g d_coeff c h b hv v fStar_h f_hv i j =
      -momFluxG g d_coeff c h b hv v fStar_h f_hv j i := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [momFluxG_apply, momFluxG_apply, hf_hv, add_add_add_comm, neg_add_cancel, zero_add,
    d_smul_velocityBarState_cancel g d_coeff c h b hv v fStar_h hd hf_h hvel]

/-- Skew-symmetry of the repaired limited auxiliary flux $\vec{g}_{ij}^{h\mathbf{v},*} =
-\vec{g}_{ji}^{h\mathbf{v},*}$ (`L753–761`). -/
theorem limitedMomFluxG_skew (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v vMin vMax : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d]) {i j : ι}
    (hf_hv : f_hv i j = -f_hv j i) (hf_h : fStar_h i j = -fStar_h j i)
    (hd : d_coeff i j = d_coeff j i) (hd_nn : 0 ≤ d_coeff i j)
    (hvel : lowOrderHeightBarState d_coeff c h b hv i j +
        lowOrderHeightBarState d_coeff c h b hv j i ≠ 0 ∨
      lowOrderMomBarState g d_coeff c h b hv v i j +
        lowOrderMomBarState g d_coeff c h b hv v j i = 0)
    (hhbi : 0 ≤ limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j)
    (hhbj : 0 ≤ limitedLowOrderHeightBarState d_coeff c h b hv fStar_h j i)
    (hvi : ∀ k : Fin d, (vMin i).ofLp k ≤ (velocityBarState g d_coeff c h b hv v i j).ofLp k ∧
      (velocityBarState g d_coeff c h b hv v i j).ofLp k ≤ (vMax i).ofLp k)
    (hvj : ∀ k : Fin d, (vMin j).ofLp k ≤ (velocityBarState g d_coeff c h b hv v i j).ofLp k ∧
      (velocityBarState g d_coeff c h b hv v i j).ofLp k ≤ (vMax j).ofLp k) :
    limitedMomFluxG g d_coeff c h b hv v vMin vMax fStar_h f_hv i j =
      -limitedMomFluxG g d_coeff c h b hv v vMin vMax fStar_h f_hv j i := by
  have hmg := momFluxG_skew g d_coeff c h b hv v fStar_h f_hv hf_hv hf_h hd hvel
  ext k
  rw [PiLp.neg_apply, limitedMomFluxG_apply, limitedMomFluxG_apply, WithLp.ofLp_toLp,
    WithLp.ofLp_toLp, ← hd, velocityBarState_symm g d_coeff c h b hv v j i]
  have hsk := scalarMcl_skew hd_nn
    (mul_nonneg hhbi (sub_nonneg.mpr (hvi k).2)) (mul_nonneg hhbj (sub_nonneg.mpr (hvj k).1))
    (mul_nonpos_of_nonneg_of_nonpos hhbi (sub_nonpos.mpr (hvi k).1))
    (mul_nonpos_of_nonneg_of_nonpos hhbj (sub_nonpos.mpr (hvj k).2))
    (fVal := (momFluxG g d_coeff c h b hv v fStar_h f_hv i j).ofLp k)
  rw [scalarMcl, scalarMcl] at hsk; dsimp only at hsk ⊢
  rw [hmg, PiLp.neg_apply] at hsk ⊢
  rw [neg_neg] at hsk
  simp only [← mul_neg, neg_sub] at hsk
  exact hsk

/-- Skew-symmetry of the repaired flux-corrected momentum flux:
$\vec{f}_{ij}^{h\mathbf{v},*} = -\vec{f}_{ji}^{h\mathbf{v},*}$. -/
theorem limitedMomFlux_skew (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v vMin vMax : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d]) {i j : ι}
    (hf_hv : f_hv i j = -f_hv j i) (hf_h : fStar_h i j = -fStar_h j i)
    (hd : d_coeff i j = d_coeff j i) (hd_nn : 0 ≤ d_coeff i j)
    (hvel : lowOrderHeightBarState d_coeff c h b hv i j +
        lowOrderHeightBarState d_coeff c h b hv j i ≠ 0 ∨
      lowOrderMomBarState g d_coeff c h b hv v i j +
        lowOrderMomBarState g d_coeff c h b hv v j i = 0)
    (hhbi : 0 ≤ limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j)
    (hhbj : 0 ≤ limitedLowOrderHeightBarState d_coeff c h b hv fStar_h j i)
    (hvi : ∀ k : Fin d, (vMin i).ofLp k ≤ (velocityBarState g d_coeff c h b hv v i j).ofLp k ∧
      (velocityBarState g d_coeff c h b hv v i j).ofLp k ≤ (vMax i).ofLp k)
    (hvj : ∀ k : Fin d, (vMin j).ofLp k ≤ (velocityBarState g d_coeff c h b hv v i j).ofLp k ∧
      (velocityBarState g d_coeff c h b hv v i j).ofLp k ≤ (vMax j).ofLp k) :
    limitedMomFlux g d_coeff c h b hv v vMin vMax fStar_h f_hv i j =
      -limitedMomFlux g d_coeff c h b hv v vMin vMax fStar_h f_hv j i := by
  refine eq_neg_of_add_eq_zero_left ?_
  rw [limitedMomFlux_apply, limitedMomFlux_apply, limitedMomFluxG_skew g d_coeff c h b hv v vMin
      vMax fStar_h f_hv hf_hv hf_h hd hd_nn hvel hhbi hhbj hvi hvj,
    sub_add_sub_comm, neg_add_cancel, zero_sub,
    d_smul_velocityBarState_cancel g d_coeff c h b hv v fStar_h hd hf_h hvel, neg_zero]

/-- `limitedMomFluxG` vanishes whenever `momFluxG` vanishes and bounds are non-empty. -/
theorem limitedMomFluxG_eq_zero_of_zero (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v vMin vMax : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d])
    {i j : ι} (hd_nn : 0 ≤ d_coeff i j)
    (hhbi : 0 ≤ limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j)
    (hhbj : 0 ≤ limitedLowOrderHeightBarState d_coeff c h b hv fStar_h j i)
    (hvi : ∀ k : Fin d, (vMin i).ofLp k ≤ (velocityBarState g d_coeff c h b hv v i j).ofLp k ∧
      (velocityBarState g d_coeff c h b hv v i j).ofLp k ≤ (vMax i).ofLp k)
    (hvj : ∀ k : Fin d, (vMin j).ofLp k ≤ (velocityBarState g d_coeff c h b hv v i j).ofLp k ∧
      (velocityBarState g d_coeff c h b hv v i j).ofLp k ≤ (vMax j).ofLp k)
    (hg0 : momFluxG g d_coeff c h b hv v fStar_h f_hv i j = 0) :
    limitedMomFluxG g d_coeff c h b hv v vMin vMax fStar_h f_hv i j = 0 := by
  ext k
  have hg0k : (momFluxG g d_coeff c h b hv v fStar_h f_hv i j).ofLp k = 0 := by rw [hg0]; rfl
  have hpos := mul_nonneg (show 0 ≤ 2 * d_coeff i j by linarith)
    (le_min (mul_nonneg hhbi (sub_nonneg.mpr (hvi k).2))
      (mul_nonneg hhbj (sub_nonneg.mpr (hvj k).1)))
  rw [limitedMomFluxG_apply, WithLp.ofLp_toLp]; dsimp only
  rw [hg0k, ite_eq_left_iff.mpr (fun hn ↦ absurd le_rfl hn), min_eq_left hpos]; rfl

/-- `limitedMomFlux` preserves zero flux when $f_{ij}^{h,*} = f_{ji}^{h,*} = 0$,
$\vec{f}_{ij}^{h\mathbf{v}} = 0$, $d_{ij} \ge 0$, and $0 < \bar{h}_{ij}^b, \bar{h}_{ji}^b$ on an
undirected edge. -/
theorem limitedMomFlux_eq_zero_of_zero [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d])
    (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d]) {i j : ι} (hd_nn : 0 ≤ d_coeff i j)
    (hj_st : j ∈ (stencil i).erase i) (hi_st : i ∈ (stencil j).erase j)
    (hhbi : 0 < lowOrderHeightBarState d_coeff c h b hv i j)
    (hhbj : 0 < lowOrderHeightBarState d_coeff c h b hv j i)
    (hfh_ij : fStar_h i j = 0) (hfh_ji : fStar_h j i = 0) (hf0 : f_hv i j = 0) :
    limitedMomFlux g d_coeff c h b hv v (localVelMin g stencil d_coeff c h b hv v)
        (localVelMax g stencil d_coeff c h b hv v) fStar_h f_hv i j = 0 := by
  have hbi : limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j =
      lowOrderHeightBarState d_coeff c h b hv i j := by
    rw [limitedLowOrderHeightBarState_apply, hfh_ij, zero_div, add_zero]
  have hbj : limitedLowOrderHeightBarState d_coeff c h b hv fStar_h j i =
      lowOrderHeightBarState d_coeff c h b hv j i := by
    rw [limitedLowOrderHeightBarState_apply, hfh_ji, zero_div, add_zero]
  have hv_sum : (lowOrderHeightBarState d_coeff c h b hv i j +
        lowOrderHeightBarState d_coeff c h b hv j i) • velocityBarState g d_coeff c h b hv v i j =
      lowOrderMomBarState g d_coeff c h b hv v i j +
        lowOrderMomBarState g d_coeff c h b hv v j i := by
    rw [velocityBarState_apply, smul_smul, mul_inv_cancel₀ (by linarith), one_smul]
  have hG_eq : limitedMomFluxG g d_coeff c h b hv v (localVelMin g stencil d_coeff c h b hv v)
      (localVelMax g stencil d_coeff c h b hv v) fStar_h f_hv i j =
      momFluxG g d_coeff c h b hv v fStar_h f_hv i j := by
    ext k
    rw [limitedMomFluxG_apply, WithLp.ofLp_toLp]; dsimp only
    rw [momFluxG_apply, hf0, zero_add, hbi, hbj]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    have hcomp := congrArg (fun u : Euc[d] ↦ u.ofLp k) hv_sum
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcomp
    have hm_i := lowOrderMomBarState_mem_velBounds g stencil d_coeff c h b hv v hj_st hhbi k
    have hm_j := lowOrderMomBarState_mem_velBounds g stencil d_coeff c h b hv v hi_st hhbj k
    have h2d : 0 ≤ 2 * d_coeff i j := by linarith
    change scalarMcl (d_coeff i j) _ _ _ _ _ = _
    exact scalarMcl_eq_self (mul_le_mul_of_nonneg_left (by rw [mul_sub]; linarith [hm_i.2]) h2d)
      (mul_le_mul_of_nonneg_left (by rw [mul_sub]; linarith [hm_j.1]) h2d)
      (mul_le_mul_of_nonneg_left (by rw [mul_sub]; linarith [hm_i.1]) h2d)
      (mul_le_mul_of_nonneg_left (by rw [mul_sub]; linarith [hm_j.2]) h2d) h2d
  rw [limitedMomFlux_apply, hG_eq, momFluxG_apply, hf0, zero_add, sub_self]

/-- Identity $\overline{(h\mathbf{v})}_{ij}^{b,*} = \bar{h}_{ij}^{b,*} \bar{\mathbf{v}}_{ij} +
\frac{\vec{g}_{ij}^{h\mathbf{v},*}}{2d_{ij}}$ (`L747`) for $d_{ij} \neq 0$. -/
theorem limitedMomBarState_eq_velBar_add (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v vMin vMax : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d])
    {i j : ι} (hd0 : d_coeff i j ≠ 0) :
    limitedMomBarState g d_coeff c h b hv v
        (limitedMomFlux g d_coeff c h b hv v vMin vMax fStar_h f_hv) i j =
      limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j •
          velocityBarState g d_coeff c h b hv v i j +
        (1 / (2 * d_coeff i j)) •
          limitedMomFluxG g d_coeff c h b hv v vMin vMax fStar_h f_hv i j := by
  rw [limitedMomBarState_apply, limitedMomFlux_apply, smul_sub, smul_smul,
    one_div_mul_cancel (mul_ne_zero two_ne_zero hd0), one_smul]; module

/-- **Sharp velocity-bounds preservation** (`L747`): under $d_{ij} > 0$,
$\bar{h}_{ij}^{b,*} \ge 0$, $\bar{h}_{ji}^{b,*} \ge 0$, and undirected stencil edge $(i, j)$,
$\bar{h}_{ij}^{b,*} \mathbf{v}_i^{\min} \le \overline{(h\mathbf{v})}_{ij}^{b,*} \le
\bar{h}_{ij}^{b,*} \mathbf{v}_i^{\max}$ componentwise. -/
theorem limitedMomBarState_mem_velBounds [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d])
    (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d]) {i j : ι}
    (hd : 0 < d_coeff i j) (hj_st : j ∈ (stencil i).erase i)
    (hi_st : i ∈ (stencil j).erase j)
    (hhbi : 0 ≤ limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j)
    (hhbj : 0 ≤ limitedLowOrderHeightBarState d_coeff c h b hv fStar_h j i) (k : Fin d) :
    limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j *
        (localVelMin g stencil d_coeff c h b hv v i).ofLp k ≤
      (limitedMomBarState g d_coeff c h b hv v
        (limitedMomFlux g d_coeff c h b hv v (localVelMin g stencil d_coeff c h b hv v)
          (localVelMax g stencil d_coeff c h b hv v) fStar_h f_hv) i j).ofLp k ∧
    (limitedMomBarState g d_coeff c h b hv v
        (limitedMomFlux g d_coeff c h b hv v (localVelMin g stencil d_coeff c h b hv v)
          (localVelMax g stencil d_coeff c h b hv v) fStar_h f_hv) i j).ofLp k ≤
      limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j *
        (localVelMax g stencil d_coeff c h b hv v i).ofLp k := by
  let vMin := localVelMin g stencil d_coeff c h b hv v
  let vMax := localVelMax g stencil d_coeff c h b hv v
  rw [limitedMomBarState_eq_velBar_add g d_coeff c h b hv v vMin vMax fStar_h f_hv hd.ne',
    PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul,
    limitedMomFluxG_apply, WithLp.ofLp_toLp]; dsimp only
  have hvi_lo := localVelMin_le_velocityBarState g stencil d_coeff c h b hv v hj_st k
  have hvi_hi := velocityBarState_le_localVelMax g stencil d_coeff c h b hv v hj_st k
  have hvj_lo : (vMin j).ofLp k ≤ (velocityBarState g d_coeff c h b hv v i j).ofLp k := by
    rw [velocityBarState_symm]
    exact localVelMin_le_velocityBarState g stencil d_coeff c h b hv v hi_st k
  have hvj_hi : (velocityBarState g d_coeff c h b hv v i j).ofLp k ≤ (vMax j).ofLp k := by
    rw [velocityBarState_symm]
    exact velocityBarState_le_localVelMax g stencil d_coeff c h b hv v hi_st k
  have hbd := scalarMcl_bounds hd.le
    (mul_nonneg hhbi (sub_nonneg.mpr hvi_hi)) (mul_nonneg hhbj (sub_nonneg.mpr hvj_lo))
    (mul_nonpos_of_nonneg_of_nonpos hhbi (sub_nonpos.mpr hvi_lo))
    (mul_nonpos_of_nonneg_of_nonpos hhbj (sub_nonpos.mpr hvj_hi))
    (fVal := (momFluxG g d_coeff c h b hv v fStar_h f_hv i j).ofLp k)
  rw [scalarMcl] at hbd
  have hd2 : 0 < 2 * d_coeff i j := by linarith
  have hlo := mul_le_mul_of_nonneg_left hbd.1 (inv_nonneg.mpr hd2.le)
  have hhi := mul_le_mul_of_nonneg_left hbd.2.1 (inv_nonneg.mpr hd2.le)
  rw [← mul_assoc, inv_mul_cancel₀ hd2.ne', one_mul, ← one_div] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Edge sum conservation for `limitedMomBarState` (`L767`). -/
theorem limitedMomBarState_add_symm (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (fStar_hv : ι → ι → Euc[d]) {i j : ι}
    (hd : d_coeff i j = d_coeff j i) (hf : fStar_hv i j = -fStar_hv j i) :
    limitedMomBarState g d_coeff c h b hv v fStar_hv i j +
        limitedMomBarState g d_coeff c h b hv v fStar_hv j i =
      lowOrderMomBarState g d_coeff c h b hv v i j +
        lowOrderMomBarState g d_coeff c h b hv v j i := by
  rw [limitedMomBarState_apply, limitedMomBarState_apply, ← hd, hf, smul_neg]; module

/-- Bar-state reformulation of the flux-corrected momentum RHS (`L787–788`). -/
theorem limitedMomRhs_eq_sum_barState [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d])
    (fStar_hv : ι → ι → Euc[d]) (i : ι) (hd : ∀ j ∈ (stencil i).erase i, d_coeff i j ≠ 0) :
    lowOrderMomRhs g stencil d_coeff c h b hv v i + ∑ j ∈ (stencil i).erase i, fStar_hv i j =
      ∑ j ∈ (stencil i).erase i,
        (2 * d_coeff i j) • (limitedMomBarState g d_coeff c h b hv v fStar_hv i j - hv i) := by
  rw [lowOrderMomRhs_eq_sum_barState g stencil d_coeff c h b hv v i hd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [limitedMomBarState_apply, add_sub_right_comm, smul_add, smul_smul,
    mul_one_div_cancel (mul_ne_zero two_ne_zero (hd j hj)), one_smul]

end SharpMomentumMCL

end Papers.arxiv_2207_07261

end
