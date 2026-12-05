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
public import Papers.arxiv_2207_07261.MomentumLimiting
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Erratum 1 Counterexamples for Literal Paper Momentum Limiting Formulas

Formalizes the literal paper momentum-limiting formulas (`*_paper`) from Section 3.3
(`L746–776`) of `arXiv:2207.07261v1` (`iccfd11-3003.tex`) and proves concrete domain-valid
counterexamples for Erratum 1 Parts A and B:
1. `erratum1_momLimitingPaper_empty_admissible`: on a 4-node 1D $P_1$ mesh with raw mass flux
   `rawMassFlux` driven by low-order time derivatives, using $\bar{h}_{ij}^*$ instead of
   $\bar{h}_{ij}^{b,*}$ in `\eqref{eq-swe-v-constr}` yields an empty admissible discharge
   interval ($\bar{h}_{12}^* = -43/96 < 0$ while $\bar{h}_{12}^{b,*} = 53/96 > 0$).
2. `erratum1_momLimitingPaper_nonzero_at_dry`: on a 2-node 1D $P_1$ mesh with raw fluxes
   `rawMassFlux`/`rawMomFlux`, using $\bar{h}_{ij}^*$ forces nonzero discharge bar state
   $\overline{(hv)}_{01}^{b,*} = 29/16 \neq 0$ at dry $\bar{h}_{01}^{b,*} = 0$.
3. `erratum1_velBoundsPaper_violated_at_lowOrder`: on a 2-node 1D $P_1$ mesh with $h > 0$, using
   $\overline{(h\mathbf{v})}_{ij}^b / \bar{h}_{ij}$ instead of
   $\overline{(h\mathbf{v})}_{ij}^b / \bar{h}_{ij}^b$ violates the low-order velocity-bound
   inequality $\overline{(hv)}_{01}^b \le \bar{h}_{01}^b v_0^{\max}$ ($14/5 < 11/3$).

## Source correspondence

- `iccfd11-3003.tex`, Section 3.3 (`L746–776`).
- `Papers/arxiv_2207_07261/README.md` (`## Formalization Notes`), Note 1 (`L746–776`).
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_07261

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Erratum 1 Part A (`L746–768`): Paper's Literal Formulas Using $\bar{h}_{ij}^*$ -/

section Erratum1PaperDefs

variable {ι : Type*} {d : ℕ}

/-- Literal paper auxiliary flux $\vec{g}_{ij}^{h\mathbf{v}}$ (`L751`, Erratum 1). -/
def momFluxG_paper (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d]) (i j : ι) : Euc[d] :=
  f_hv i j + (2 * d_coeff i j) • (lowOrderMomBarState g d_coeff c h b hv v i j -
    limitedHeightBarState d_coeff c h hv fStar_h i j •
      velocityBarState g d_coeff c h b hv v i j)

@[grind =]
theorem momFluxG_paper_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d]) (i j : ι) :
    momFluxG_paper g d_coeff c h b hv v fStar_h f_hv i j = f_hv i j + (2 * d_coeff i j) •
      (lowOrderMomBarState g d_coeff c h b hv v i j -
        limitedHeightBarState d_coeff c h hv fStar_h i j •
          velocityBarState g d_coeff c h b hv v i j) := by unfold momFluxG_paper; rfl

/-- Literal paper limited auxiliary flux $\vec{g}_{ij}^{h\mathbf{v},*}$ (`L757–761`, Erratum 1).
-/
def limitedMomFluxG_paper (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v vMin vMax : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d])
    (i j : ι) : Euc[d] :=
  WithLp.toLp 2 fun k ↦
    let gij := (momFluxG_paper g d_coeff c h b hv v fStar_h f_hv i j).ofLp k
    let hi := limitedHeightBarState d_coeff c h hv fStar_h i j
    let hj := limitedHeightBarState d_coeff c h hv fStar_h j i
    let vbar := (velocityBarState g d_coeff c h b hv v i j).ofLp k
    if 0 ≤ gij then min gij (2 * d_coeff i j *
      min (hi * ((vMax i).ofLp k - vbar)) (hj * (vbar - (vMin j).ofLp k)))
    else max gij (2 * d_coeff i j *
      max (hi * ((vMin i).ofLp k - vbar)) (hj * (vbar - (vMax j).ofLp k)))

@[grind =]
theorem limitedMomFluxG_paper_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v vMin vMax : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d])
    (i j : ι) :
    limitedMomFluxG_paper g d_coeff c h b hv v vMin vMax fStar_h f_hv i j =
      WithLp.toLp 2 fun k ↦
        let gij := (momFluxG_paper g d_coeff c h b hv v fStar_h f_hv i j).ofLp k
        let hi := limitedHeightBarState d_coeff c h hv fStar_h i j
        let hj := limitedHeightBarState d_coeff c h hv fStar_h j i
        let vbar := (velocityBarState g d_coeff c h b hv v i j).ofLp k
        if 0 ≤ gij then min gij (2 * d_coeff i j *
          min (hi * ((vMax i).ofLp k - vbar)) (hj * (vbar - (vMin j).ofLp k)))
        else max gij (2 * d_coeff i j *
          max (hi * ((vMin i).ofLp k - vbar)) (hj * (vbar - (vMax j).ofLp k)))
  := by unfold limitedMomFluxG_paper; rfl

/-- Literal paper flux-corrected momentum flux $\vec{f}_{ij}^{h\mathbf{v},*}$ (`L766`, Erratum 1).
-/
def limitedMomFlux_paper (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v vMin vMax : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d])
    (i j : ι) : Euc[d] :=
  limitedMomFluxG_paper g d_coeff c h b hv v vMin vMax fStar_h f_hv i j - (2 * d_coeff i j) •
    (lowOrderMomBarState g d_coeff c h b hv v i j -
      limitedHeightBarState d_coeff c h hv fStar_h i j •
        velocityBarState g d_coeff c h b hv v i j)

@[grind =]
theorem limitedMomFlux_paper_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v vMin vMax : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d])
    (i j : ι) :
    limitedMomFlux_paper g d_coeff c h b hv v vMin vMax fStar_h f_hv i j =
      limitedMomFluxG_paper g d_coeff c h b hv v vMin vMax fStar_h f_hv i j - (2 * d_coeff i j) •
        (lowOrderMomBarState g d_coeff c h b hv v i j -
          limitedHeightBarState d_coeff c h hv fStar_h i j •
            velocityBarState g d_coeff c h b hv v i j) := by unfold limitedMomFlux_paper; rfl

/-- Literal paper flux-corrected momentum bar state (`L747`, `L767`). -/
def limitedMomBarState_paper (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v vMin vMax : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d])
    (i j : ι) : Euc[d] :=
  lowOrderMomBarState g d_coeff c h b hv v i j +
    (1 / (2 * d_coeff i j)) • limitedMomFlux_paper g d_coeff c h b hv v vMin vMax fStar_h f_hv i j

@[grind =]
theorem limitedMomBarState_paper_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v vMin vMax : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d])
    (i j : ι) :
    limitedMomBarState_paper g d_coeff c h b hv v vMin vMax fStar_h f_hv i j =
      lowOrderMomBarState g d_coeff c h b hv v i j + (1 / (2 * d_coeff i j)) •
        limitedMomFlux_paper g d_coeff c h b hv v vMin vMax fStar_h f_hv i j
  := by unfold limitedMomBarState_paper; rfl

/-! ### 2. Erratum 1 Part B (`L774–775`): Literal Velocity Bounds Dividing by $\bar{h}_{ij}$ -/

/-- Literal paper local lower velocity bound (`L774`) dividing by $\bar{h}_{ij}$ (Erratum 1). -/
def localVelMin_paper [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d]) (i : ι) : Euc[d] :=
  WithLp.toLp 2 fun k ↦
    if hne : ((stencil i).erase i).Nonempty then ((stencil i).erase i).inf' hne fun j ↦
      min ((velocityBarState g d_coeff c h b hv v i j).ofLp k)
        (((alfHeightBarState d_coeff c h hv i j)⁻¹ •
          lowOrderMomBarState g d_coeff c h b hv v i j).ofLp k)
    else (v i).ofLp k

@[grind =]
theorem localVelMin_paper_apply [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d]) (i : ι) :
    localVelMin_paper g stencil d_coeff c h b hv v i = WithLp.toLp 2 fun k ↦
      if hne : ((stencil i).erase i).Nonempty then ((stencil i).erase i).inf' hne fun j ↦
        min ((velocityBarState g d_coeff c h b hv v i j).ofLp k)
          (((alfHeightBarState d_coeff c h hv i j)⁻¹ •
            lowOrderMomBarState g d_coeff c h b hv v i j).ofLp k)
      else (v i).ofLp k := by unfold localVelMin_paper; rfl

/-- Literal paper local upper velocity bound (`L775`) dividing by $\bar{h}_{ij}$ (Erratum 1). -/
def localVelMax_paper [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d]) (i : ι) : Euc[d] :=
  WithLp.toLp 2 fun k ↦
    if hne : ((stencil i).erase i).Nonempty then ((stencil i).erase i).sup' hne fun j ↦
      max ((velocityBarState g d_coeff c h b hv v i j).ofLp k)
        (((alfHeightBarState d_coeff c h hv i j)⁻¹ •
          lowOrderMomBarState g d_coeff c h b hv v i j).ofLp k)
    else (v i).ofLp k

@[grind =]
theorem localVelMax_paper_apply [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d]) (i : ι) :
    localVelMax_paper g stencil d_coeff c h b hv v i = WithLp.toLp 2 fun k ↦
      if hne : ((stencil i).erase i).Nonempty then ((stencil i).erase i).sup' hne fun j ↦
        max ((velocityBarState g d_coeff c h b hv v i j).ofLp k)
          (((alfHeightBarState d_coeff c h hv i j)⁻¹ •
            lowOrderMomBarState g d_coeff c h b hv v i j).ofLp k)
      else (v i).ofLp k := by unfold localVelMax_paper; rfl

end Erratum1PaperDefs

/-! ### 3. Erratum 1 Concrete Counterexamples (`L746–776`) -/

section Erratum1Counterexamples

private lemma inf'_two_of_eq {α β : Type*} [DecidableEq α] [LinearOrder β] {s : Finset α}
    (hs : s.Nonempty) (a b : α) (h : s = {a, b}) (f : α → β) :
    s.inf' hs f = min (f a) (f b) := by subst h; simp

private lemma inf'_singleton_of_eq {α β : Type*} [LinearOrder β] {s : Finset α}
    (hs : s.Nonempty) (a : α) (h : s = {a}) (f : α → β) :
    s.inf' hs f = f a := by subst h; simp

private lemma sup'_singleton_of_eq {α β : Type*} [LinearOrder β] {s : Finset α}
    (hs : s.Nonempty) (a : α) (h : s = {a}) (f : α → β) :
    s.sup' hs f = f a := by subst h; simp

private lemma sup'_two_of_eq {α β : Type*} [DecidableEq α] [LinearOrder β] {s : Finset α}
    (hs : s.Nonempty) (a b : α) (h : s = {a, b}) (f : α → β) :
    s.sup' hs f = max (f a) (f b) := by subst h; simp

private def chainStencil1D (n : ℕ) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ i.val = j.val ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val

private def p1Grad1D (n : ℕ) (i j : Fin n) : Euc[1] :=
  let e : Euc[1] := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  if i = j then
    if i.val = 0 then (-1 / 2 : ℝ) • e
    else if i.val + 1 = n then (1 / 2 : ℝ) • e
    else 0
  else if j.val = i.val + 1 then (1 / 2 : ℝ) • e
  else if i.val = j.val + 1 then (-1 / 2 : ℝ) • e
  else 0

private def p1Mass1D (n : ℕ) (i j : Fin n) : ℝ :=
  if i = j then if i.val = 0 ∨ i.val + 1 = n then 1 / 3 else 2 / 3
  else if j.val = i.val + 1 ∨ i.val = j.val + 1 then 1 / 6
  else 0

private lemma norm_p1Grad1D_le (n : ℕ) (i j : Fin n) : ‖p1Grad1D n i j‖ ≤ 1 / 2 := by
  unfold p1Grad1D
  split_ifs <;> simp [norm_smul]

private lemma p1Grad1D_skew (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    p1Grad1D n i j = -p1Grad1D n j i := by
  unfold p1Grad1D
  simp only [hij, hij.symm, ↓reduceIte]
  split_ifs <;> first | omega | module

private lemma rusanovCoeff_le_of_bounds {κ : Type*} (h : κ → ℝ) (v : κ → Euc[1])
    (c : κ → κ → Euc[1]) {V H C : ℝ} (hV : 0 ≤ V) (hH : 0 ≤ H)
    (hv_bd : ∀ k, ‖v k‖ ≤ V) (hh_bd : ∀ k, h k ≤ H ^ 2)
    (hc_bd : ∀ k l, ‖c k l‖ ≤ C) (i j : κ) :
    rusanovCoeff 1 c h v i j ≤ (V + H) * C := by
  have hwave : ∀ (a b : κ) (cij : Euc[1]),
      rusanovWaveSpeed 1 (h a) (h b) (v a) (v b) cij ≤ V + H := fun a b cij ↦ by
    have hproj : ∀ k, |⟪v k, (‖cij‖)⁻¹ • cij⟫| ≤ V := fun k ↦ by
      refine (abs_real_inner_le_norm (v k) ((‖cij‖)⁻¹ • cij)).trans ?_
      rw [norm_smul, norm_inv, norm_norm]
      by_cases hc0 : ‖cij‖ = 0
      · rw [hc0, inv_zero, zero_mul, mul_zero]; exact hV
      · rw [inv_mul_cancel₀ hc0, mul_one]; exact hv_bd k
    have hsqrt : ∀ k, Real.sqrt (1 * h k) ≤ H := fun k ↦
      Real.sqrt_le_iff.mpr ⟨hH, by rw [one_mul]; exact hh_bd k⟩
    rw [rusanovWaveSpeed_apply]
    exact max_le (add_le_add (hproj a) (hsqrt a)) (add_le_add (hproj b) (hsqrt b))
  rw [rusanovCoeff_apply]
  exact max_le
    (mul_le_mul (hwave i j (c i j)) (hc_bd i j) (norm_nonneg _) (add_nonneg hV hH))
    (mul_le_mul (hwave j i (c j i)) (hc_bd j i) (norm_nonneg _) (add_nonneg hV hH))

private lemma inner_euc1 (u w : Euc[1]) : ⟪u, w⟫ = u.ofLp 0 * w.ofLp 0 := by
  simp [PiLp.inner_apply, mul_comm]

private lemma localVelMin_singleton {κ : Type*} [DecidableEq κ] (g : ℝ) (stencil : κ → Finset κ)
    (d_coeff : κ → κ → ℝ) (c : κ → κ → Euc[1]) (h b : κ → ℝ) (hv v : κ → Euc[1])
    (i j : κ) (hj : (stencil i).erase i = {j}) :
    (localVelMin g stencil d_coeff c h b hv v i).ofLp 0 =
      min ((velocityBarState g d_coeff c h b hv v i j).ofLp 0)
        ((localVelElem g d_coeff c h b hv v i j).ofLp 0) := by
  rw [localVelMin_apply, WithLp.ofLp_toLp]; dsimp only; split_ifs with hne
  · exact inf'_singleton_of_eq hne j hj _
  · exact absurd (hj ▸ Finset.singleton_nonempty j) hne

private lemma localVelMax_singleton {κ : Type*} [DecidableEq κ] (g : ℝ) (stencil : κ → Finset κ)
    (d_coeff : κ → κ → ℝ) (c : κ → κ → Euc[1]) (h b : κ → ℝ) (hv v : κ → Euc[1])
    (i j : κ) (hj : (stencil i).erase i = {j}) :
    (localVelMax g stencil d_coeff c h b hv v i).ofLp 0 =
      max ((velocityBarState g d_coeff c h b hv v i j).ofLp 0)
        ((localVelElem g d_coeff c h b hv v i j).ofLp 0) := by
  rw [localVelMax_apply, WithLp.ofLp_toLp]; dsimp only; split_ifs with hne
  · exact sup'_singleton_of_eq hne j hj _
  · exact absurd (hj ▸ Finset.singleton_nonempty j) hne

private lemma chainStencil1D_4_eq (i : Fin 4) :
    chainStencil1D 4 i = match i with
      | 0 => {0, 1} | 1 => {0, 1, 2} | 2 => {1, 2, 3} | 3 => {2, 3} := by
  fin_cases i <;> decide

private lemma chainStencil1D_2_eq (i : Fin 2) : chainStencil1D 2 i = {0, 1} := by
  fin_cases i <;> decide

private lemma chainStencil1D_mem_self (n : ℕ) (i : Fin n) : i ∈ chainStencil1D n i := by
  simp [chainStencil1D]

private lemma chainStencil1D_symm (n : ℕ) (i j : Fin n) :
    j ∈ chainStencil1D n i ↔ i ∈ chainStencil1D n j := by
  simp only [chainStencil1D, Finset.mem_filter, Finset.mem_univ, true_and]; omega

private lemma p1Grad1D_sum_4 (i : Fin 4) :
    ∑ j ∈ chainStencil1D 4 i, p1Grad1D 4 i j = 0 := by
  fin_cases i <;> rw [chainStencil1D_4_eq] <;> simp [p1Grad1D] <;> module

private lemma p1Grad1D_sum_2 (i : Fin 2) :
    ∑ j ∈ chainStencil1D 2 i, p1Grad1D 2 i j = 0 := by
  fin_cases i <;> rw [chainStencil1D_2_eq] <;> simp [p1Grad1D] <;> module

private lemma p1Grad1D_nz (n : ℕ) (i j : Fin n)
    (hij : j ∈ (chainStencil1D n i).erase i) : p1Grad1D n i j ≠ 0 := by
  simp only [chainStencil1D, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
    true_and] at hij
  have hne : i ≠ j := hij.1.symm
  rcases hij.2 with h | h | h
  · exact absurd h (Fin.val_ne_of_ne hne)
  · unfold p1Grad1D; simp only [hne, ↓reduceIte]
    split_ifs <;>
      first | omega | (intro hh; apply congrArg (fun x : Euc[1] ↦ x.ofLp 0) at hh; simp at hh)
  · unfold p1Grad1D; simp only [hne, ↓reduceIte]
    split_ifs <;>
      first | omega | (intro hh; apply congrArg (fun x : Euc[1] ↦ x.ofLp 0) at hh; simp at hh)

private lemma p1Mass1D_prop (n : ℕ) (k l : Fin n) :
    p1Mass1D n k l = p1Mass1D n l k ∧ 0 ≤ p1Mass1D n k l := by
  unfold p1Mass1D
  rcases eq_or_ne k l with rfl | hne
  · simp only [↓reduceIte]; split_ifs <;> norm_num
  · simp only [hne, hne.symm, ↓reduceIte, or_comm]; split_ifs <;> norm_num

private lemma p1Mass1D_lump_4 (k : Fin 4) :
    (![1 / 2, 1, 1, 1 / 2] : Fin 4 → ℝ) k = ∑ l ∈ chainStencil1D 4 k, p1Mass1D 4 k l ∧
      0 < (![1 / 2, 1, 1, 1 / 2] : Fin 4 → ℝ) k := by
  fin_cases k <;> rw [chainStencil1D_4_eq] <;> simp [p1Mass1D] <;> norm_num

private lemma p1Mass1D_lump_2 (k : Fin 2) :
    (![1 / 2, 1 / 2] : Fin 2 → ℝ) k = ∑ l ∈ chainStencil1D 2 k, p1Mass1D 2 k l ∧
      0 < (![1 / 2, 1 / 2] : Fin 2 → ℝ) k := by
  fin_cases k <;> rw [chainStencil1D_2_eq] <;> simp [p1Mass1D] <;> norm_num

/-- **Erratum 1 Part A (empty admissible interval, `L746–768`)**: on a 4-node 1D $P_1$ chain mesh
with discrete gradient $\mathbf{c}_{ij} = \int \varphi_i \varphi_j'\,\mathrm{d}x$, consistent
mass matrix $m_{ij} = \int \varphi_i \varphi_j\,\mathrm{d}x$ ($\Delta x = 1$), $h = (1/2, 0, 2, 4)$,
$b = (0, 0, 4, 4)$, $v = (e_0, 0, 0, 0)$, $d_{ij} = 2 \ge d_{ij}^{\mathrm{Rus}}$, and raw flux
$f_h = \mathrm{rawMassFlux}$ with low-order $\dot{h}_k = m_k^{-1} L_k^{\mathrm{low},h}$, we get
$\bar{h}_{12}^{b,*} = 53/96 > 0$ yet $\bar{h}_{12}^* = -43/96 < 0$ and
$v_1^{\min} \le -1/2 < 21/20 \le v_1^{\max}$, leaving no admissible $w \in \mathbb{R}$. -/
theorem erratum1_momLimitingPaper_empty_admissible :
    ∃ (stencil : Fin 4 → Finset (Fin 4)) (m d_coeff : Fin 4 → Fin 4 → ℝ)
      (mLump : Fin 4 → ℝ) (c : Fin 4 → Fin 4 → Euc[1]) (h b : Fin 4 → ℝ)
      (hv v : Fin 4 → Euc[1]),
      (∀ k, 0 ≤ h k) ∧ (∀ k, hv k = h k • v k) ∧
      (∀ i, i ∈ stencil i) ∧ (∀ i j, j ∈ stencil i ↔ i ∈ stencil j) ∧
      (∀ i, ∑ j ∈ stencil i, c i j = 0) ∧
      (∀ i j, i ≠ j → c i j = -c j i) ∧
      (∀ i, ∀ j ∈ (stencil i).erase i, c i j ≠ 0) ∧
      (∀ k l, m k l = m l k ∧ 0 ≤ m k l) ∧
      (∀ k, mLump k = ∑ l ∈ stencil k, m k l ∧ 0 < mLump k) ∧
      (∀ k l, d_coeff k l = d_coeff l k ∧ 0 < d_coeff k l) ∧
      (∀ k l, rusanovCoeff 1 c h v k l ≤ d_coeff k l) ∧
      let hdot := fun k ↦ (mLump k)⁻¹ * lowOrderMassRhs stencil d_coeff c h b hv k
      let f_h := rawMassFlux m d_coeff c h b hdot hv
      let fStar_h := limitedMassFlux stencil d_coeff c h b hv f_h
      0 ≤ limitedLowOrderHeightBarState d_coeff c h b hv fStar_h 1 2 ∧
      limitedHeightBarState d_coeff c h hv fStar_h 1 2 < 0 ∧
      (localVelMin 1 stencil d_coeff c h b hv v 1).ofLp 0 <
        (localVelMax 1 stencil d_coeff c h b hv v 1).ofLp 0 ∧
      ¬ ∃ w : ℝ,
        limitedHeightBarState d_coeff c h hv fStar_h 1 2 *
            (localVelMin 1 stencil d_coeff c h b hv v 1).ofLp 0 ≤ w ∧
          w ≤ limitedHeightBarState d_coeff c h hv fStar_h 1 2 *
              (localVelMax 1 stencil d_coeff c h b hv v 1).ofLp 0 := by
  let e₀ : Euc[1] := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let stencil : Fin 4 → Finset (Fin 4) := chainStencil1D 4
  let m : Fin 4 → Fin 4 → ℝ := p1Mass1D 4
  let mLump : Fin 4 → ℝ := ![1 / 2, 1, 1, 1 / 2]
  let d_coeff : Fin 4 → Fin 4 → ℝ := fun _ _ ↦ 2
  let c : Fin 4 → Fin 4 → Euc[1] := p1Grad1D 4
  let h : Fin 4 → ℝ := ![1 / 2, 0, 2, 4]
  let b : Fin 4 → ℝ := ![0, 0, 4, 4]
  let v : Fin 4 → Euc[1] := ![e₀, 0, 0, 0]
  let hv : Fin 4 → Euc[1] := ![(1 / 2 : ℝ) • e₀, 0, 0, 0]
  let hdot := fun k ↦ (mLump k)⁻¹ * lowOrderMassRhs stencil d_coeff c h b hv k
  let f_h := rawMassFlux m d_coeff c h b hdot hv
  let fStar_h := limitedMassFlux stencil d_coeff c h b hv f_h
  have he0 : e₀.ofLp 0 = 1 := by simp [e₀]
  have he_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hrus : ∀ k l, rusanovCoeff 1 c h v k l ≤ d_coeff k l := fun k l ↦ by
    refine (rusanovCoeff_le_of_bounds h v c (V := 1) (H := 2) (C := 1 / 2) zero_le_one
      (by norm_num) (fun t ↦ by fin_cases t <;> simp [v, he_norm])
      (fun t ↦ by fin_cases t <;> norm_num [h]) (norm_p1Grad1D_le 4) k l).trans ?_
    norm_num [d_coeff]
  have hc10 : c 1 0 = (-1 / 2 : ℝ) • e₀ := by simp [c, p1Grad1D, e₀]
  have hc01 : c 0 1 = (1 / 2 : ℝ) • e₀ := by simp [c, p1Grad1D, e₀]
  have hc12 : c 1 2 = (1 / 2 : ℝ) • e₀ := by simp [c, p1Grad1D, e₀]
  have hc21 : c 2 1 = (-1 / 2 : ℝ) • e₀ := by simp [c, p1Grad1D, e₀]
  have half01 : alfHeightBarState d_coeff c h hv 0 1 = 5 / 16 := by
    rw [alfHeightBarState_apply, hc01, inner_euc1]; simp [h, hv, d_coeff, he0]; norm_num
  have half10 : alfHeightBarState d_coeff c h hv 1 0 = 5 / 16 := by
    rw [alfHeightBarState_apply, hc10, inner_euc1]; simp [h, hv, d_coeff, he0]; norm_num
  have half12 : alfHeightBarState d_coeff c h hv 1 2 = 1 := by
    rw [alfHeightBarState_apply]; simp [h, hv, d_coeff]
  have half21 : alfHeightBarState d_coeff c h hv 2 1 = 1 := by
    rw [alfHeightBarState_apply]; simp [h, hv, d_coeff]
  have half23 : alfHeightBarState d_coeff c h hv 2 3 = 3 := by
    rw [alfHeightBarState_apply]; simp [h, hv, d_coeff]; norm_num
  have halp12 : bathymetryLimiter d_coeff c h b hv 1 2 = 1 / 2 := by
    rw [bathymetryLimiter_apply, half12, half21]; simp [b]; norm_num
  have halp21 : bathymetryLimiter d_coeff c h b hv 2 1 = 1 / 2 := by
    rw [bathymetryLimiter_symm, halp12]
  have h10_lb : lowOrderHeightBarState d_coeff c h b hv 1 0 = 5 / 16 := by
    rw [lowOrderHeightBarState_apply, half10, bathymetryLimiter_apply]; simp [b]
  have h01_lb : lowOrderHeightBarState d_coeff c h b hv 0 1 = 5 / 16 := by
    rw [lowOrderHeightBarState_apply, half01, bathymetryLimiter_apply]; simp [b]
  have h12_lb : lowOrderHeightBarState d_coeff c h b hv 1 2 = 2 := by
    rw [lowOrderHeightBarState_apply, half12, halp12]; simp [b]; norm_num
  have h21_lb : lowOrderHeightBarState d_coeff c h b hv 2 1 = 0 := by
    rw [lowOrderHeightBarState_apply, half21, halp21]; simp [b]; norm_num
  have h23_lb : lowOrderHeightBarState d_coeff c h b hv 2 3 = 3 := by
    rw [lowOrderHeightBarState_apply, half23, bathymetryLimiter_apply]; simp [b]
  have hmin1 : localHeightMin stencil d_coeff c h b hv 1 = 5 / 16 := by
    rw [localHeightMin_apply]; split_ifs with hne
    · rw [inf'_two_of_eq hne 0 2 (by decide), h10_lb, h12_lb]; norm_num
    · exact absurd ⟨0, by decide⟩ hne
  have hmax2 : localHeightMax stencil d_coeff c h b hv 2 = 3 := by
    rw [localHeightMax_apply]; split_ifs with hne
    · rw [sup'_two_of_eq hne 1 3 (by decide), h21_lb, h23_lb]; norm_num
    · exact absurd ⟨1, by decide⟩ hne
  have hdot1 : hdot 1 = 37 / 4 := by
    have hrhs : lowOrderMassRhs stencil d_coeff c h b hv 1 = 37 / 4 := by
      rw [lowOrderMassRhs_eq_sum_barState _ _ _ _ _ _ _ (fun _ ↦ by norm_num [d_coeff])]
      rw [show (stencil 1).erase 1 = ({0, 2} : Finset (Fin 4)) by decide,
        Finset.sum_pair (by decide), h10_lb, h12_lb]
      norm_num [d_coeff, h]
    dsimp only [hdot]; rw [hrhs]; norm_num [mLump]
  have hdot2 : hdot 2 = -4 := by
    have hrhs : lowOrderMassRhs stencil d_coeff c h b hv 2 = -4 := by
      rw [lowOrderMassRhs_eq_sum_barState _ _ _ _ _ _ _ (fun _ ↦ by norm_num [d_coeff])]
      rw [show (stencil 2).erase 2 = ({1, 3} : Finset (Fin 4)) by decide,
        Finset.sum_pair (by decide), h21_lb, h23_lb]
      norm_num [d_coeff, h]
    dsimp only [hdot]; rw [hrhs]; norm_num [mLump]
  have hfh12 : f_h 1 2 = -139 / 24 := by
    rw [show f_h 1 2 = rawMassFlux m d_coeff c h b hdot hv 1 2 from rfl, rawMassFlux_apply,
      halp12, hdot1, hdot2, show m 1 2 = 1 / 6 by simp [m, p1Mass1D]]
    norm_num [d_coeff, h, b]
  have hflux12 : fStar_h 1 2 = -139 / 24 := by
    rw [show fStar_h 1 2 = limitedMassFlux stencil d_coeff c h b hv f_h 1 2 from rfl,
      limitedMassFlux_apply, hmin1, hmax2, h12_lb, h21_lb, hfh12]
    norm_num [d_coeff]
  have hlb_star : limitedLowOrderHeightBarState d_coeff c h b hv fStar_h 1 2 = 53 / 96 := by
    rw [limitedLowOrderHeightBarState_apply, hflux12, h12_lb]; norm_num [d_coeff]
  have hbar_star : limitedHeightBarState d_coeff c h hv fStar_h 1 2 = -43 / 96 := by
    rw [limitedHeightBarState_apply, hflux12, half12]; norm_num [d_coeff]
  have hlm12 : (lowOrderMomBarState 1 d_coeff c h b hv v 1 2).ofLp 0 = -1 / 2 := by
    rw [lowOrderMomBarState_apply, alfMomBarState_apply, hc12, halp12]
    simp [hv, v, h, b, d_coeff, sweMomFlux_apply, he0]; norm_num
  have hlm21 : (lowOrderMomBarState 1 d_coeff c h b hv v 2 1).ofLp 0 = -1 / 2 := by
    rw [lowOrderMomBarState_apply, alfMomBarState_apply, hc21, halp21]
    simp [hv, v, h, b, d_coeff, sweMomFlux_apply, he0]; norm_num
  have hlm10 : (lowOrderMomBarState 1 d_coeff c h b hv v 1 0).ofLp 0 = 21 / 64 := by
    rw [lowOrderMomBarState_apply, alfMomBarState_apply, hc10]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sweMomFlux_apply,
      inner_euc1, hv, v, h, b, d_coeff, Matrix.cons_val_zero, Matrix.cons_val_one, he0]
    norm_num
  have hlm01 : (lowOrderMomBarState 1 d_coeff c h b hv v 0 1).ofLp 0 = 21 / 64 := by
    rw [lowOrderMomBarState_apply, alfMomBarState_apply, hc01]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sweMomFlux_apply,
      inner_euc1, hv, v, h, b, d_coeff, Matrix.cons_val_zero, Matrix.cons_val_one, he0]
    norm_num
  have hvbar12 : (velocityBarState 1 d_coeff c h b hv v 1 2).ofLp 0 = -1 / 2 := by
    rw [velocityBarState_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, h12_lb, h21_lb,
      hlm12, hlm21]
    norm_num
  have hvbar10 : (velocityBarState 1 d_coeff c h b hv v 1 0).ofLp 0 = 21 / 20 := by
    rw [velocityBarState_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, h10_lb, h01_lb,
      hlm10, hlm01]
    norm_num
  have hvmin_le := localVelMin_le_velocityBarState 1 stencil d_coeff c h b hv v
    (i := (1 : Fin 4)) (j := (2 : Fin 4)) (by decide) 0
  have hvmax_ge := velocityBarState_le_localVelMax 1 stencil d_coeff c h b hv v
    (i := (1 : Fin 4)) (j := (0 : Fin 4)) (by decide) 0
  refine ⟨stencil, m, d_coeff, mLump, c, h, b, hv, v,
    fun k ↦ by fin_cases k <;> norm_num [h],
    fun k ↦ by fin_cases k <;> simp [h, v, hv],
    chainStencil1D_mem_self 4, chainStencil1D_symm 4, p1Grad1D_sum_4,
    fun _ _ ↦ p1Grad1D_skew 4, p1Grad1D_nz 4, p1Mass1D_prop 4, p1Mass1D_lump_4,
    fun _ _ ↦ ⟨rfl, by norm_num [d_coeff]⟩, hrus,
    by rw [hlb_star]; norm_num, by rw [hbar_star]; norm_num, by linarith, ?_⟩
  rintro ⟨w, hw1, hw2⟩; rw [hbar_star] at hw1 hw2; nlinarith

/-- **Erratum 1 Part A (nonzero discharge forced at zero height, `L746–768`)**: on a 2-node 1D $P_1$
mesh with discrete gradient $\mathbf{c}_{ij} = \int \varphi_i \varphi_j'\,\mathrm{d}x$, consistent
mass matrix $m_{ij} = \int \varphi_i \varphi_j\,\mathrm{d}x$ ($\Delta x = 1$), $h = (2, 0)$,
$b = (4, 0)$, $v = (e_0, 0)$, $d_{ij} = 2 \ge d_{ij}^{\mathrm{Rus}}$, and raw fluxes
`rawMassFlux`/`rawMomFlux` driven by low-order time derivatives, $\bar{h}_{01}^{b,*} = 0$ yet
$\bar{h}_{01}^* = 5/4 > 0$, forcing `limitedMomBarState_paper` to equal $29/16 \neq 0$ at zero water
height. -/
theorem erratum1_momLimitingPaper_nonzero_at_dry :
    ∃ (stencil : Fin 2 → Finset (Fin 2)) (m d_coeff : Fin 2 → Fin 2 → ℝ)
      (mLump : Fin 2 → ℝ) (c : Fin 2 → Fin 2 → Euc[1]) (h b : Fin 2 → ℝ)
      (hv v : Fin 2 → Euc[1]),
      (∀ k, 0 ≤ h k) ∧ (∀ k, hv k = h k • v k) ∧
      (∀ i, i ∈ stencil i) ∧ (∀ i j, j ∈ stencil i ↔ i ∈ stencil j) ∧
      (∀ i, ∑ j ∈ stencil i, c i j = 0) ∧
      (∀ i j, i ≠ j → c i j = -c j i) ∧
      (∀ i, ∀ j ∈ (stencil i).erase i, c i j ≠ 0) ∧
      (∀ k l, m k l = m l k ∧ 0 ≤ m k l) ∧
      (∀ k, mLump k = ∑ l ∈ stencil k, m k l ∧ 0 < mLump k) ∧
      (∀ k l, d_coeff k l = d_coeff l k ∧ 0 < d_coeff k l) ∧
      (∀ k l, rusanovCoeff 1 c h v k l ≤ d_coeff k l) ∧
      let hdot := fun k ↦ (mLump k)⁻¹ * lowOrderMassRhs stencil d_coeff c h b hv k
      let hvdot := fun k ↦ (mLump k)⁻¹ • lowOrderMomRhs 1 stencil d_coeff c h b hv v k
      let f_h := rawMassFlux m d_coeff c h b hdot hv
      let f_hv := rawMomFlux m d_coeff c h b hv v hvdot
      let fStar_h := limitedMassFlux stencil d_coeff c h b hv f_h
      limitedLowOrderHeightBarState d_coeff c h b hv fStar_h 0 1 = 0 ∧
      0 < limitedHeightBarState d_coeff c h hv fStar_h 0 1 ∧
      (limitedMomBarState_paper 1 d_coeff c h b hv v
        (localVelMin 1 stencil d_coeff c h b hv v)
        (localVelMax 1 stencil d_coeff c h b hv v) fStar_h f_hv 0 1).ofLp 0 ≠ 0 := by
  let e₀ : Euc[1] := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let stencil : Fin 2 → Finset (Fin 2) := chainStencil1D 2
  let m : Fin 2 → Fin 2 → ℝ := p1Mass1D 2
  let mLump : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  let d_coeff : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
  let c : Fin 2 → Fin 2 → Euc[1] := p1Grad1D 2
  let h : Fin 2 → ℝ := ![2, 0]
  let b : Fin 2 → ℝ := ![4, 0]
  let v : Fin 2 → Euc[1] := ![e₀, 0]
  let hv : Fin 2 → Euc[1] := ![(2 : ℝ) • e₀, 0]
  let hdot := fun k ↦ (mLump k)⁻¹ * lowOrderMassRhs stencil d_coeff c h b hv k
  let hvdot := fun k ↦ (mLump k)⁻¹ • lowOrderMomRhs 1 stencil d_coeff c h b hv v k
  let f_h := rawMassFlux m d_coeff c h b hdot hv
  let f_hv := rawMomFlux m d_coeff c h b hv v hvdot
  let fStar_h := limitedMassFlux stencil d_coeff c h b hv f_h
  have he0 : e₀.ofLp 0 = 1 := by simp [e₀]
  have he_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hrus : ∀ k l, rusanovCoeff 1 c h v k l ≤ d_coeff k l := fun k l ↦ by
    refine (rusanovCoeff_le_of_bounds h v c (V := 1) (H := 2) (C := 1 / 2) zero_le_one
      (by norm_num) (fun t ↦ by fin_cases t <;> simp [v, he_norm])
      (fun t ↦ by fin_cases t <;> norm_num [h]) (norm_p1Grad1D_le 2) k l).trans ?_
    norm_num [d_coeff]
  have hc01 : c 0 1 = (1 / 2 : ℝ) • e₀ := by simp [c, p1Grad1D, e₀]
  have hc10 : c 1 0 = (-1 / 2 : ℝ) • e₀ := by simp [c, p1Grad1D, e₀]
  have halb01 : alfHeightBarState d_coeff c h hv 0 1 = 5 / 4 := by
    rw [alfHeightBarState_apply, hc01, inner_euc1]; simp [h, hv, d_coeff, he0]; norm_num
  have halb10 : alfHeightBarState d_coeff c h hv 1 0 = 5 / 4 := by
    rw [alfHeightBarState_apply, hc10, inner_euc1]; simp [h, hv, d_coeff, he0]; norm_num
  have halp01 : bathymetryLimiter d_coeff c h b hv 0 1 = 5 / 8 := by
    rw [bathymetryLimiter_apply, halb01, halb10]; simp [b]; norm_num
  have hlb01 : lowOrderHeightBarState d_coeff c h b hv 0 1 = 0 := by
    rw [lowOrderHeightBarState_apply, halb01, halp01]; norm_num [h, b]
  have hlb10 : lowOrderHeightBarState d_coeff c h b hv 1 0 = 5 / 2 := by
    rw [lowOrderHeightBarState_apply, halb10, bathymetryLimiter_symm, halp01]; norm_num [h, b]
  have hmin0 : localHeightMin stencil d_coeff c h b hv 0 = 0 := by
    rw [localHeightMin_apply]; split_ifs with hne
    · rw [inf'_singleton_of_eq hne 1 (by decide), hlb01]
    · exact absurd ⟨1, by decide⟩ hne
  have hmax0 : localHeightMax stencil d_coeff c h b hv 0 = 0 := by
    rw [localHeightMax_apply]; split_ifs with hne
    · rw [sup'_singleton_of_eq hne 1 (by decide), hlb01]
    · exact absurd ⟨1, by decide⟩ hne
  have hmin1 : localHeightMin stencil d_coeff c h b hv 1 = 5 / 2 := by
    rw [localHeightMin_apply]; split_ifs with hne
    · rw [inf'_singleton_of_eq hne 0 (by decide), hlb10]
    · exact absurd ⟨0, by decide⟩ hne
  have hmax1 : localHeightMax stencil d_coeff c h b hv 1 = 5 / 2 := by
    rw [localHeightMax_apply]; split_ifs with hne
    · rw [sup'_singleton_of_eq hne 0 (by decide), hlb10]
    · exact absurd ⟨0, by decide⟩ hne
  have hf01 : fStar_h 0 1 = 0 := by
    rw [show fStar_h 0 1 = limitedMassFlux stencil d_coeff c h b hv f_h 0 1 from rfl,
      limitedMassFlux_apply, hmin0, hmax0, hmin1, hmax1, hlb01, hlb10]
    split_ifs with hf
    · rw [show min (0 - 0 : ℝ) (5 / 2 - 5 / 2) = 0 by norm_num, mul_zero, min_eq_right hf]
    · rw [show max (0 - 0 : ℝ) (5 / 2 - 5 / 2) = 0 by norm_num, mul_zero,
        max_eq_right (le_of_not_ge hf)]
  have hf10 : fStar_h 1 0 = 0 := by
    rw [show fStar_h 1 0 = limitedMassFlux stencil d_coeff c h b hv f_h 1 0 from rfl,
      limitedMassFlux_apply, hmin0, hmax0, hmin1, hmax1, hlb01, hlb10]
    split_ifs with hf
    · rw [show min (5 / 2 - 5 / 2 : ℝ) (0 - 0) = 0 by norm_num, mul_zero, min_eq_right hf]
    · rw [show max (5 / 2 - 5 / 2 : ℝ) (0 - 0) = 0 by norm_num, mul_zero,
        max_eq_right (le_of_not_ge hf)]
  have hmb01 : (lowOrderMomBarState 1 d_coeff c h b hv v 0 1).ofLp 0 = 19 / 16 := by
    rw [lowOrderMomBarState_apply, alfMomBarState_apply, hc01, halp01]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sweMomFlux_apply,
      inner_euc1, hv, v, h, b, d_coeff, Matrix.cons_val_zero, Matrix.cons_val_one, he0]
    norm_num
  have hmb10 : (lowOrderMomBarState 1 d_coeff c h b hv v 1 0).ofLp 0 = 39 / 16 := by
    rw [lowOrderMomBarState_apply, alfMomBarState_apply, hc10, bathymetryLimiter_symm, halp01]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sweMomFlux_apply,
      inner_euc1, hv, v, h, b, d_coeff, Matrix.cons_val_zero, Matrix.cons_val_one, he0]
    norm_num
  have hvbar01 : (velocityBarState 1 d_coeff c h b hv v 0 1).ofLp 0 = 29 / 20 := by
    rw [velocityBarState_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hlb01, hlb10,
      hmb01, hmb10]
    norm_num
  have hvmin0 : (localVelMin 1 stencil d_coeff c h b hv v 0).ofLp 0 = 29 / 20 := by
    rw [localVelMin_singleton 1 stencil d_coeff c h b hv v 0 1 (by decide), localVelElem_apply,
      hlb01, ite_eq_left_iff.mpr (fun hn ↦ absurd le_rfl hn), hvbar01, min_self]
  have hvmax0 : (localVelMax 1 stencil d_coeff c h b hv v 0).ofLp 0 = 29 / 20 := by
    rw [localVelMax_singleton 1 stencil d_coeff c h b hv v 0 1 (by decide), localVelElem_apply,
      hlb01, ite_eq_left_iff.mpr (fun hn ↦ absurd le_rfl hn), hvbar01, max_self]
  have hvmin1 : (localVelMin 1 stencil d_coeff c h b hv v 1).ofLp 0 = 39 / 40 := by
    rw [localVelMin_singleton 1 stencil d_coeff c h b hv v 1 0 (by decide), localVelElem_apply,
      ite_eq_right_iff.mpr (fun hn ↦ by linarith [hlb10]), PiLp.smul_apply, smul_eq_mul,
      velocityBarState_symm, hvbar01, hlb10, hmb10]
    norm_num
  have hvmax1 : (localVelMax 1 stencil d_coeff c h b hv v 1).ofLp 0 = 29 / 20 := by
    rw [localVelMax_singleton 1 stencil d_coeff c h b hv v 1 0 (by decide), localVelElem_apply,
      ite_eq_right_iff.mpr (fun hn ↦ by linarith [hlb10]), PiLp.smul_apply, smul_eq_mul,
      velocityBarState_symm, hvbar01, hlb10, hmb10]
    norm_num
  have hstar01 : limitedHeightBarState d_coeff c h hv fStar_h 0 1 = 5 / 4 := by
    rw [limitedHeightBarState_apply, hf01, halb01]; norm_num [d_coeff]
  have hstar10 : limitedHeightBarState d_coeff c h hv fStar_h 1 0 = 5 / 4 := by
    rw [limitedHeightBarState_apply, hf10, halb10]; norm_num [d_coeff]
  have hpaper_val : (limitedMomBarState_paper 1 d_coeff c h b hv v
      (localVelMin 1 stencil d_coeff c h b hv v) (localVelMax 1 stencil d_coeff c h b hv v)
      fStar_h f_hv 0 1).ofLp 0 = 29 / 16 := by
    rw [limitedMomBarState_paper_apply, limitedMomFlux_paper_apply, limitedMomFluxG_paper_apply]
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [hstar01, hstar10, hvbar01, hvmin0, hvmax0, hvmin1, hvmax1, hmb01]
    split_ifs with hg
    · rw [show min (5 / 4 * (29 / 20 - 29 / 20)) (5 / 4 * (29 / 20 - 39 / 40)) = (0 : ℝ) by
        norm_num, mul_zero, min_eq_right hg]
      norm_num [d_coeff]
    · rw [show max (5 / 4 * (29 / 20 - 29 / 20)) (5 / 4 * (29 / 20 - 29 / 20)) = (0 : ℝ) by
        norm_num, mul_zero, max_eq_right (le_of_not_ge hg)]
      norm_num [d_coeff]
  have hlb_star : limitedLowOrderHeightBarState d_coeff c h b hv fStar_h 0 1 = 0 := by
    rw [limitedLowOrderHeightBarState_apply, hf01, hlb01]; norm_num [d_coeff]
  refine ⟨stencil, m, d_coeff, mLump, c, h, b, hv, v,
    fun k ↦ by fin_cases k <;> norm_num [h],
    fun k ↦ by fin_cases k <;> simp [h, v, hv],
    chainStencil1D_mem_self 2, chainStencil1D_symm 2, p1Grad1D_sum_2,
    fun _ _ ↦ p1Grad1D_skew 2, p1Grad1D_nz 2, p1Mass1D_prop 2, p1Mass1D_lump_2,
    fun _ _ ↦ ⟨rfl, by norm_num [d_coeff]⟩, hrus,
    hlb_star, by rw [hstar01]; norm_num, ?_⟩
  rw [hpaper_val]; norm_num

/-- **Erratum 1 Part B (velocity bounds violated at low order, `L774–775`)**: on a 2-node 1D $P_1$
mesh with discrete gradient $\mathbf{c}_{ij} = \int \varphi_i \varphi_j'\,\mathrm{d}x$,
$h = (3, 1) > 0$, $b = (2, 0)$ ($b_1 < b_0$), $v = (2 e_0, 0)$,
$(h\mathbf{v})_k = h_k \mathbf{v}_k$, and $d_{ij} = 3 \ge d_{ij}^{\mathrm{Rus}}$, we have
$\bar{h}_{01}^b = 3/2 < 5/2 = \bar{h}_{01}$ and
$\bar{h}_{01}^b v_0^{\max,\mathrm{paper}} = 14/5 < 11/3 = \overline{(hv)}_{01}^b$. -/
theorem erratum1_velBoundsPaper_violated_at_lowOrder :
    ∃ (stencil : Fin 2 → Finset (Fin 2)) (d_coeff : Fin 2 → Fin 2 → ℝ)
      (c : Fin 2 → Fin 2 → Euc[1]) (h b : Fin 2 → ℝ) (hv v : Fin 2 → Euc[1]),
      (∀ k, 0 < h k) ∧ (∀ k, hv k = h k • v k) ∧
      (∀ i, i ∈ stencil i) ∧ (∀ i j, j ∈ stencil i ↔ i ∈ stencil j) ∧
      (∀ i, ∑ j ∈ stencil i, c i j = 0) ∧
      (∀ i j, i ≠ j → c i j = -c j i) ∧
      (∀ i, ∀ j ∈ (stencil i).erase i, c i j ≠ 0) ∧
      (∀ k l, d_coeff k l = d_coeff l k ∧ 0 < d_coeff k l) ∧
      (∀ k l, rusanovCoeff 1 c h v k l ≤ d_coeff k l) ∧
      b 1 < b 0 ∧ 0 < lowOrderHeightBarState d_coeff c h b hv 0 1 ∧
      lowOrderHeightBarState d_coeff c h b hv 0 1 < alfHeightBarState d_coeff c h hv 0 1 ∧
      lowOrderHeightBarState d_coeff c h b hv 0 1 *
          (localVelMax_paper 1 stencil d_coeff c h b hv v 0).ofLp 0 <
        (lowOrderMomBarState 1 d_coeff c h b hv v 0 1).ofLp 0 := by
  let e₀ : Euc[1] := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  let stencil : Fin 2 → Finset (Fin 2) := chainStencil1D 2
  let d_coeff : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 3
  let c : Fin 2 → Fin 2 → Euc[1] := p1Grad1D 2
  let h : Fin 2 → ℝ := ![3, 1]
  let b : Fin 2 → ℝ := ![2, 0]
  let v : Fin 2 → Euc[1] := ![(2 : ℝ) • e₀, 0]
  let hv : Fin 2 → Euc[1] := ![(6 : ℝ) • e₀, 0]
  have he0 : e₀.ofLp 0 = 1 := by simp [e₀]
  have he_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hrus : ∀ k l, rusanovCoeff 1 c h v k l ≤ d_coeff k l := fun k l ↦ by
    refine (rusanovCoeff_le_of_bounds h v c (V := 2) (H := 2) (C := 1 / 2) (by norm_num)
      (by norm_num) (fun t ↦ by fin_cases t <;> simp [v, norm_smul, he_norm])
      (fun t ↦ by fin_cases t <;> norm_num [h]) (norm_p1Grad1D_le 2) k l).trans ?_
    norm_num [d_coeff]
  have hc01 : c 0 1 = (1 / 2 : ℝ) • e₀ := by simp [c, p1Grad1D, e₀]
  have hc10 : c 1 0 = (-1 / 2 : ℝ) • e₀ := by simp [c, p1Grad1D, e₀]
  have halb01 : alfHeightBarState d_coeff c h hv 0 1 = 5 / 2 := by
    rw [alfHeightBarState_apply, hc01, inner_euc1]; simp [h, hv, d_coeff, he0]; norm_num
  have halb10 : alfHeightBarState d_coeff c h hv 1 0 = 5 / 2 := by
    rw [alfHeightBarState_apply, hc10, inner_euc1]; simp [h, hv, d_coeff, he0]; norm_num
  have halp : bathymetryLimiter d_coeff c h b hv 0 1 = 1 := by
    rw [bathymetryLimiter_apply, halb01, halb10]; simp [b]; norm_num
  have hlb01 : lowOrderHeightBarState d_coeff c h b hv 0 1 = 3 / 2 := by
    rw [lowOrderHeightBarState_apply, halb01, halp]; norm_num [h, b]
  have hlb10 : lowOrderHeightBarState d_coeff c h b hv 1 0 = 7 / 2 := by
    rw [lowOrderHeightBarState_apply, halb10, bathymetryLimiter_symm, halp]; norm_num [h, b]
  have hmb01 : (lowOrderMomBarState 1 d_coeff c h b hv v 0 1).ofLp 0 = 11 / 3 := by
    rw [lowOrderMomBarState_apply, alfMomBarState_apply, hc01, halp]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sweMomFlux_apply,
      inner_euc1, hv, v, h, b, d_coeff, Matrix.cons_val_zero, Matrix.cons_val_one, he0]
    norm_num
  have hmb10 : (lowOrderMomBarState 1 d_coeff c h b hv v 1 0).ofLp 0 = 17 / 3 := by
    rw [lowOrderMomBarState_apply, alfMomBarState_apply, hc10, bathymetryLimiter_symm, halp]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, sweMomFlux_apply,
      inner_euc1, hv, v, h, b, d_coeff, Matrix.cons_val_zero, Matrix.cons_val_one, he0]
    norm_num
  have hvbar01 : (velocityBarState 1 d_coeff c h b hv v 0 1).ofLp 0 = 28 / 15 := by
    rw [velocityBarState_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hlb01, hlb10,
      hmb01, hmb10]; norm_num
  have hvmax_p : (localVelMax_paper 1 stencil d_coeff c h b hv v 0).ofLp 0 = 28 / 15 := by
    rw [localVelMax_paper_apply, WithLp.ofLp_toLp]; dsimp only; split_ifs with hne
    · rw [sup'_singleton_of_eq hne 1 (by decide), PiLp.smul_apply, smul_eq_mul, hvbar01, halb01,
        hmb01]
      norm_num
    · exact absurd ⟨1, by decide⟩ hne
  have hhv : ∀ k, hv k = h k • v k := fun k ↦ by
    fin_cases k
    · ext m; fin_cases m; simp [h, v, hv, he0]; norm_num
    · simp [h, v, hv]
  refine ⟨stencil, d_coeff, c, h, b, hv, v, fun k ↦ by fin_cases k <;> norm_num [h], hhv,
    chainStencil1D_mem_self 2, chainStencil1D_symm 2, p1Grad1D_sum_2,
    fun _ _ ↦ p1Grad1D_skew 2, p1Grad1D_nz 2, fun _ _ ↦ ⟨rfl, by norm_num [d_coeff]⟩, hrus,
    by norm_num [b], by rw [hlb01]; norm_num, by rw [hlb01, halb01]; norm_num, ?_⟩
  rw [hlb01, hvmax_p, hmb01]; norm_num

end Erratum1Counterexamples

end Papers.arxiv_2207_07261

end
