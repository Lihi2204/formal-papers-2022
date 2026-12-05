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

public import Papers.arxiv_2207_07261.ConservationLawAFC
public import Papers.arxiv_2207_07261.ContinuousAndTargetSWE
public import Papers.arxiv_2207_07261.LowOrder
public import Papers.arxiv_2207_07261.EntropyStability
public import Papers.arxiv_2207_07261.MonolithicLimiting
public import Papers.arxiv_2207_07261.MomentumLimiting
public import Papers.arxiv_2207_07261.EntropyFix
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Water-Height Positivity and Lake-at-Rest Well-Balancedness of Entropy-Limited Schemes

Formalizes Theorem 9 parts (ii) and (iii) (`iccfd11-3003.tex`,
Section 3.4, `L835–841`) under standard Lean axioms:
1. Water height nonnegativity and strict positivity (`L836–839`): forward-Euler
   theorems, concrete SWE spatial operator `sweEntropyLimitedRhs` and limiter
   `sweStageEntropyLimiterCoeff`, and stage-by-stage proofs for forward Euler, explicit Heun
   (SSP2), and Shu–Osher RK3 (SSP3).
2. Lake-at-rest well-balancedness (`L840–841`): vanishing of `lowOrderMomBarState`,
   `velocityBarState`, `momFluxG`, `limitedMomFluxG`, `limitedMomFlux`, `limitedMassFlux`,
   entropy-limited RHSs, and `sweEntropyLimitedRhs` under `IsDiscreteLakeAtRest` (including dry and
   shoreline edges).

## Source correspondence
- `iccfd11-3003.tex`, Section 3.4 (`L835–841`).

## Formalization notes
None for the declarations in this module (Theorem 9(i) and (iv) live in `EntropyFix.lean` and
`EntropyLimitedStability.lean`; Note 1 (Section 3.3 sharp momentum limiting) lives in
`MomentumLimiting.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2207_07261

open scoped RealInnerProductSpace

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Water Height Nonnegativity and SSP-RK Positivity (`L836–839`) -/

section HeightNonnegativity

variable {ι : Type*} {d : ℕ}

private lemma mem_erase_symm_on [DecidableEq ι] {S : Finset ι} {stencil : ι → Finset ι}
    (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hsymm : ∀ a ∈ S, ∀ b ∈ S, b ∈ stencil a ↔ a ∈ stencil b) {i j : ι} (hi : i ∈ S)
    (hj : j ∈ (stencil i).erase i) : i ∈ (stencil j).erase j :=
  Finset.mem_erase.mpr
    ⟨(Finset.ne_of_mem_erase hj).symm,
      (hsymm i hi j (hstencil_sub i hi (Finset.mem_of_mem_erase hj))).mp
        (Finset.mem_of_mem_erase hj)⟩

/-- Forward-Euler height nonnegativity for $\beta_{ij} f_{ij}^{h,*}$ when the low-order and MCL
bar states are nonnegative and $\beta_{ij} \in [0, 1]$. -/
theorem forwardEuler_entropyLimitedHeight_nonneg_of_barNonneg [DecidableEq ι]
    (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv : ι → Euc[d]) (β fStar_h : ι → ι → ℝ) {dt : ℝ} {i : ι}
    (hdt : 0 ≤ dt) (hm : 0 < mLump i) (hd : ∀ j ∈ (stencil i).erase i, 0 < d_coeff i j)
    (hcfl : 0 ≤ 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff i j) (hh : 0 ≤ h i)
    (hlo : ∀ j ∈ (stencil i).erase i, 0 ≤ lowOrderHeightBarState d_coeff c h b hv i j)
    (hmcl : ∀ j ∈ (stencil i).erase i,
      0 ≤ limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j)
    (hβ : ∀ j ∈ (stencil i).erase i, β i j ∈ Set.Icc 0 1) :
    0 ≤ forwardEulerStep (fun w k ↦ (mLump k)⁻¹ * (lowOrderMassRhs stencil d_coeff c w b hv k +
        ∑ j ∈ (stencil k).erase k, entropyLimitedMassFlux β fStar_h k j)) dt h i := by
  rw [forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    ← div_eq_mul_inv]
  change 0 ≤ h i + (dt / mLump i) • (lowOrderMassRhs stencil d_coeff c h b hv i +
    ∑ j ∈ (stencil i).erase i, entropyLimitedMassFlux β fStar_h i j)
  rw [entropyLimitedMassRhs_eq_sum_barState stencil d_coeff c h b hv β fStar_h i
    (fun j hj ↦ (hd j hj).ne')]
  exact forwardEuler_barState_mem_convex (convex_Ici (0 : ℝ)) hdt hm (fun j hj ↦ (hd j hj).le)
    hcfl hh fun j hj ↦
      entropyLimitedHeightBarState_nonneg_of_barNonneg (hβ j hj) (hlo j hj) (hmcl j hj)

/-- **Water height nonnegativity (`L836–839`)**: forward-Euler height
nonnegativity for any $\beta_{ij} \in [0, 1]$ (LOW, MCL, and MCL-SDE). -/
theorem forwardEuler_entropyLimitedHeight_nonneg [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (β f_h : ι → ι → ℝ) {dt : ℝ} {i : ι}
    (hg : 0 ≤ g) (hdt : 0 ≤ dt) (hm : 0 < mLump i)
    (hd : ∀ j ∈ (stencil i).erase i, 0 < d_coeff i j)
    (hd_ji : ∀ j ∈ (stencil i).erase i, c j i = 0 ∨ 0 < d_coeff j i)
    (hrus : rusanovCoeff g c h v ≤ d_coeff)
    (hcfl : 0 ≤ 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff i j)
    (hsymm : ∀ j ∈ (stencil i).erase i, i ∈ (stencil j).erase j)
    (hh : ∀ k, 0 ≤ h k) (hhv : ∀ k, hv k = h k • v k)
    (hβ : ∀ j ∈ (stencil i).erase i, β i j ∈ Set.Icc 0 1) :
    0 ≤ forwardEulerStep (fun w k ↦ (mLump k)⁻¹ * (lowOrderMassRhs stencil d_coeff c w b hv k +
        ∑ j ∈ (stencil k).erase k, entropyLimitedMassFlux β
          (limitedMassFlux stencil d_coeff c w b hv f_h) k j)) dt h i := by
  have hbar : ∀ j ∈ (stencil i).erase i, 0 ≤ lowOrderHeightBarState d_coeff c h b hv i j :=
    fun j hj ↦ lowOrderHeightBarState_nonneg_of_rusanov hg (hh i) (hh j) (hhv i) (hhv j)
      (hrus i j) (hrus j i) (Or.inr (hd j hj)) (hd_ji j hj)
  exact forwardEuler_entropyLimitedHeight_nonneg_of_barNonneg stencil d_coeff mLump c h b hv β
    (limitedMassFlux stencil d_coeff c h b hv f_h) hdt hm hd hcfl (hh i) hbar
    (fun j hj ↦ limitedLowOrderHeightBarState_nonneg stencil d_coeff c h b hv f_h (hd j hj) hj
      (hsymm j hj) (hh i) hbar) hβ

/-- Instantiation of `forwardEuler_entropyLimitedHeight_nonneg` at $\beta =
\mathrm{entropyLimiterCoeff}$ under the low-order Tadmor condition `\eqref{eq-mod-tadmor}`. -/
theorem forwardEuler_entropyLimitedHeight_nonneg_of_coeff [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (f_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d])
    {dt : ℝ} {i : ι} (hg : 0 ≤ g) (hdt : 0 ≤ dt) (hm : 0 < mLump i)
    (hd : ∀ j ∈ (stencil i).erase i, 0 < d_coeff i j)
    (hd_symm : ∀ j ∈ (stencil i).erase i, d_coeff i j = d_coeff j i)
    (hrus : rusanovCoeff g c h v ≤ d_coeff)
    (hcfl : 0 ≤ 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff i j)
    (hsymm : ∀ j ∈ (stencil i).erase i, i ∈ (stencil j).erase j)
    (hh : ∀ k, 0 ≤ h k) (hhv : ∀ k, hv k = h k • v k)
    (htad_ij : ∀ j ∈ (stencil i).erase i,
      (d_coeff i j / 2) * tadmorEntropyP g d_coeff c h b hv v i j ≤
        tadmorEntropyQ g d_coeff c h b hv v i j)
    (htad_ji : ∀ j ∈ (stencil i).erase i,
      (d_coeff j i / 2) * tadmorEntropyP g d_coeff c h b hv v j i ≤
        tadmorEntropyQ g d_coeff c h b hv v j i) :
    0 ≤ forwardEulerStep (fun w k ↦ (mLump k)⁻¹ * (lowOrderMassRhs stencil d_coeff c w b hv k +
        ∑ j ∈ (stencil k).erase k, entropyLimitedMassFlux
          (entropyLimiterCoeff d_coeff
            (tadmorEntropyP g d_coeff c h b hv v) (tadmorEntropyQ g d_coeff c h b hv v)
            (tadmorEntropyR g d_coeff c h b hv v (limitedMassFlux stencil d_coeff c h b hv f_h)
              fStar_hv))
          (limitedMassFlux stencil d_coeff c w b hv f_h) k j)) dt h i :=
  forwardEuler_entropyLimitedHeight_nonneg g stencil d_coeff mLump c h b hv v _ f_h hg hdt hm
    hd (fun j hj ↦ Or.inr (hd_symm j hj ▸ hd j hj)) hrus hcfl hsymm hh hhv
    fun j hj ↦ swe_entropyLimiterCoeff_mem_Icc g d_coeff c h b hv v _ fStar_hv (hd_symm j hj)
      (hhv i) (hhv j) (htad_ij j hj) (htad_ji j hj)

/-- Convexity of the nonnegative-height state set `{u : ι → ℝ × Euc[d] | ∀ k, 0 ≤ (u k).1}`. -/
theorem convex_nonnegHeightStateSet : Convex ℝ {u : ι → ℝ × Euc[d] | ∀ k, 0 ≤ (u k).1} :=
  fun _ hx _ hy _ _ ha hb _ k ↦ add_nonneg (mul_nonneg ha (hx k)) (mul_nonneg hb (hy k))

/-- Forward-Euler height nonnegativity on a `stencil`-closed submesh `S : Finset ι`. -/
theorem forwardEuler_entropyLimitedHeight_nonneg_on [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (β f_h : ι → ι → ℝ) {S : Finset ι} {dt : ℝ} {i : ι}
    (hi : i ∈ S) (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hdt : 0 ≤ dt) (hm : 0 < mLump i)
    (hd : ∀ j ∈ (stencil i).erase i, 0 < d_coeff i j)
    (hd_symm : ∀ j ∈ (stencil i).erase i, d_coeff i j = d_coeff j i)
    (hrus : ∀ j ∈ (stencil i).erase i, rusanovCoeff g c h v i j ≤ d_coeff i j)
    (hcfl : 0 ≤ 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff i j)
    (hh : ∀ k ∈ S, 0 ≤ h k) (hhv : ∀ k ∈ S, hv k = h k • v k)
    (hβ : ∀ j ∈ (stencil i).erase i, β i j ∈ Set.Icc 0 1) :
    0 ≤ forwardEulerStep (fun w k ↦ (mLump k)⁻¹ * (lowOrderMassRhs stencil d_coeff c w b hv k +
        ∑ j ∈ (stencil k).erase k, entropyLimitedMassFlux β
          (limitedMassFlux stencil d_coeff c w b hv f_h) k j)) dt h i := by
  have hbar : ∀ j ∈ (stencil i).erase i, 0 ≤ lowOrderHeightBarState d_coeff c h b hv i j :=
    fun j hj ↦
      have hjS := hstencil_sub i hi (Finset.mem_of_mem_erase hj)
      lowOrderHeightBarState_nonneg_of_rusanov hg (hh i hi) (hh j hjS) (hhv i hi) (hhv j hjS)
        (hrus j hj) (by rw [rusanovCoeff_symm, ← hd_symm j hj]; exact hrus j hj)
        (Or.inr (hd j hj)) (Or.inr (hd_symm j hj ▸ hd j hj))
  exact forwardEuler_entropyLimitedHeight_nonneg_of_barNonneg stencil d_coeff mLump c h b hv β
    (limitedMassFlux stencil d_coeff c h b hv f_h) hdt hm hd hcfl (hh i hi) hbar
    (fun j hj ↦ limitedLowOrderHeightBarState_nonneg stencil d_coeff c h b hv f_h (hd j hj) hj
      (mem_erase_symm_on hstencil_sub hstencil_symm hi hj) (hh i hi) hbar) hβ

/-- Strict forward-Euler height positivity on `S : Finset ι` when $h_i > 0$ and the CFL
coefficient $1 - \frac{\Delta t}{m_i}\sum_{j} 2 d_{ij} > 0$ is strictly positive. -/
theorem forwardEuler_entropyLimitedHeight_pos_on [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (β f_h : ι → ι → ℝ) {S : Finset ι} {dt : ℝ} {i : ι}
    (hi : i ∈ S) (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hdt : 0 ≤ dt) (hm : 0 < mLump i)
    (hd : ∀ j ∈ (stencil i).erase i, 0 < d_coeff i j)
    (hd_symm : ∀ j ∈ (stencil i).erase i, d_coeff i j = d_coeff j i)
    (hrus : ∀ j ∈ (stencil i).erase i, rusanovCoeff g c h v i j ≤ d_coeff i j)
    (hcfl : 0 < 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff i j)
    (hh : ∀ k ∈ S, 0 ≤ h k) (hhi_pos : 0 < h i) (hhv : ∀ k ∈ S, hv k = h k • v k)
    (hβ : ∀ j ∈ (stencil i).erase i, β i j ∈ Set.Icc 0 1) :
    0 < forwardEulerStep (fun w k ↦ (mLump k)⁻¹ * (lowOrderMassRhs stencil d_coeff c w b hv k +
        ∑ j ∈ (stencil k).erase k, entropyLimitedMassFlux β
          (limitedMassFlux stencil d_coeff c w b hv f_h) k j)) dt h i := by
  have hbar : ∀ j ∈ (stencil i).erase i, 0 ≤ lowOrderHeightBarState d_coeff c h b hv i j :=
    fun j hj ↦
      have hjS := hstencil_sub i hi (Finset.mem_of_mem_erase hj)
      lowOrderHeightBarState_nonneg_of_rusanov hg (hh i hi) (hh j hjS) (hhv i hi) (hhv j hjS)
        (hrus j hj) (by rw [rusanovCoeff_symm, ← hd_symm j hj]; exact hrus j hj)
        (Or.inr (hd j hj)) (Or.inr (hd_symm j hj ▸ hd j hj))
  have hmcl : ∀ j ∈ (stencil i).erase i, 0 ≤ limitedLowOrderHeightBarState d_coeff c h b hv
      (limitedMassFlux stencil d_coeff c h b hv f_h) i j := fun j hj ↦
    limitedLowOrderHeightBarState_nonneg stencil d_coeff c h b hv f_h (hd j hj) hj
      (mem_erase_symm_on hstencil_sub hstencil_symm hi hj) (hh i hi) hbar
  rw [forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    ← div_eq_mul_inv]
  change 0 < h i + (dt / mLump i) • (lowOrderMassRhs stencil d_coeff c h b hv i +
    ∑ j ∈ (stencil i).erase i, entropyLimitedMassFlux β
      (limitedMassFlux stencil d_coeff c h b hv f_h) i j)
  have hconv := forwardEuler_barState_eq_convexComb ((stencil i).erase i) (d_coeff i) (mLump i) dt
    (h i) (entropyLimitedHeightBarState d_coeff c h b hv β
      (limitedMassFlux stencil d_coeff c h b hv f_h) i)
  simp only [smul_eq_mul] at hconv
  rw [entropyLimitedMassRhs_eq_sum_barState stencil d_coeff c h b hv β _ i
    (fun j hj ↦ (hd j hj).ne'), smul_eq_mul, hconv]
  refine add_pos_of_pos_of_nonneg (mul_pos hcfl hhi_pos) (Finset.sum_nonneg fun j hj ↦ ?_)
  exact mul_nonneg (mul_nonneg (div_nonneg hdt hm.le) (by linarith [hd j hj]))
    (entropyLimitedHeightBarState_nonneg_of_barNonneg (hβ j hj) (hbar j hj) (hmcl j hj))

/-- Stage-dependent flux-corrected momentum flux (`L765–768`, `L815–829`) at state `u`. -/
def sweStageLimitedMomFlux [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (c : ι → ι → Euc[d]) (b : ι → ℝ)
    (v : (ι → ℝ × Euc[d]) → ι → Euc[d]) (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ)
    (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d]) (u : ι → ℝ × Euc[d]) : ι → ι → Euc[d] :=
  let h : ι → ℝ := fun m ↦ (u m).1; let hv : ι → Euc[d] := fun m ↦ (u m).2
  limitedMomFlux g (d_coeff u) c h b hv (v u)
    (localVelMin g stencil (d_coeff u) c h b hv (v u))
    (localVelMax g stencil (d_coeff u) c h b hv (v u))
    (limitedMassFlux stencil (d_coeff u) c h b hv (f_h u)) (f_hv u)

@[grind =]
theorem sweStageLimitedMomFlux_apply [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (c : ι → ι → Euc[d]) (b : ι → ℝ)
    (v : (ι → ℝ × Euc[d]) → ι → Euc[d]) (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ)
    (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d]) (u : ι → ℝ × Euc[d]) :
    sweStageLimitedMomFlux g stencil d_coeff c b v f_h f_hv u =
      let h : ι → ℝ := fun m ↦ (u m).1; let hv : ι → Euc[d] := fun m ↦ (u m).2
      limitedMomFlux g (d_coeff u) c h b hv (v u)
        (localVelMin g stencil (d_coeff u) c h b hv (v u))
        (localVelMax g stencil (d_coeff u) c h b hv (v u))
        (limitedMassFlux stencil (d_coeff u) c h b hv (f_h u)) (f_hv u) := by
  unfold sweStageLimitedMomFlux; rfl

/-- Concrete semi-discrete entropy-limited SWE spatial operator (`L815–829`) on state vectors
`u : ι → ℝ × Euc[d]` storing `(h_k, (hv)_k)`. -/
def sweEntropyLimitedRhs [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d])
    (b : ι → ℝ) (v : (ι → ℝ × Euc[d]) → ι → Euc[d])
    (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d])
    (β : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (u : ι → ℝ × Euc[d]) (k : ι) : ℝ × Euc[d] :=
  let h : ι → ℝ := fun m ↦ (u m).1; let hv : ι → Euc[d] := fun m ↦ (u m).2
  let fStar_h := limitedMassFlux stencil (d_coeff u) c h b hv (f_h u)
  let fStar_hv := sweStageLimitedMomFlux g stencil d_coeff c b v f_h f_hv u
  ((mLump k)⁻¹ * (lowOrderMassRhs stencil (d_coeff u) c h b hv k +
      ∑ j ∈ (stencil k).erase k, entropyLimitedMassFlux (β u) fStar_h k j),
   (mLump k)⁻¹ • (lowOrderMomRhs g stencil (d_coeff u) c h b hv (v u) k +
      ∑ j ∈ (stencil k).erase k, entropyLimitedMomFlux (β u) fStar_hv k j))

@[grind =]
theorem sweEntropyLimitedRhs_apply [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d])
    (b : ι → ℝ) (v : (ι → ℝ × Euc[d]) → ι → Euc[d])
    (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d])
    (β : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (u : ι → ℝ × Euc[d]) (k : ι) :
    sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β u k =
      let h : ι → ℝ := fun m ↦ (u m).1; let hv : ι → Euc[d] := fun m ↦ (u m).2
      let fStar_h := limitedMassFlux stencil (d_coeff u) c h b hv (f_h u)
      let fStar_hv := sweStageLimitedMomFlux g stencil d_coeff c b v f_h f_hv u
      ((mLump k)⁻¹ * (lowOrderMassRhs stencil (d_coeff u) c h b hv k +
          ∑ j ∈ (stencil k).erase k, entropyLimitedMassFlux (β u) fStar_h k j),
       (mLump k)⁻¹ • (lowOrderMomRhs g stencil (d_coeff u) c h b hv (v u) k +
          ∑ j ∈ (stencil k).erase k, entropyLimitedMomFlux (β u) fStar_hv k j)) := by
  unfold sweEntropyLimitedRhs; rfl

/-- Stage-dependent SWE entropy limiter `β_{ij}(u)` (`\label{eq-entropy-lim-swe}`, `L806–809`)
evaluated at the flux-corrected SWE fluxes `limitedMassFlux` and `limitedMomFlux`. -/
def sweStageEntropyLimiterCoeff [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (c : ι → ι → Euc[d]) (b : ι → ℝ)
    (v : (ι → ℝ × Euc[d]) → ι → Euc[d]) (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ)
    (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d]) (u : ι → ℝ × Euc[d]) (i j : ι) : ℝ :=
  let h : ι → ℝ := fun m ↦ (u m).1; let hv : ι → Euc[d] := fun m ↦ (u m).2
  entropyLimiterCoeff (d_coeff u) (tadmorEntropyP g (d_coeff u) c h b hv (v u))
    (tadmorEntropyQ g (d_coeff u) c h b hv (v u))
    (tadmorEntropyR g (d_coeff u) c h b hv (v u)
      (limitedMassFlux stencil (d_coeff u) c h b hv (f_h u))
      (sweStageLimitedMomFlux g stencil d_coeff c b v f_h f_hv u)) i j

@[grind =]
theorem sweStageEntropyLimiterCoeff_apply [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (c : ι → ι → Euc[d]) (b : ι → ℝ)
    (v : (ι → ℝ × Euc[d]) → ι → Euc[d]) (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ)
    (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d]) (u : ι → ℝ × Euc[d]) (i j : ι) :
    sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv u i j =
      let h : ι → ℝ := fun m ↦ (u m).1; let hv : ι → Euc[d] := fun m ↦ (u m).2
      entropyLimiterCoeff (d_coeff u) (tadmorEntropyP g (d_coeff u) c h b hv (v u))
        (tadmorEntropyQ g (d_coeff u) c h b hv (v u))
        (tadmorEntropyR g (d_coeff u) c h b hv (v u)
          (limitedMassFlux stencil (d_coeff u) c h b hv (f_h u))
          (sweStageLimitedMomFlux g stencil d_coeff c b v f_h f_hv u)) i j := by
  unfold sweStageEntropyLimiterCoeff; rfl

/-- Bounds $\beta_{ij}(u) \in [0, 1]$ for `sweStageEntropyLimiterCoeff` on `S`. -/
theorem sweStageEntropyLimiterCoeff_mem_Icc [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (c : ι → ι → Euc[d]) (b : ι → ℝ)
    (v : (ι → ℝ × Euc[d]) → ι → Euc[d]) (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ)
    (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d]) {S : Finset ι} {u : ι → ℝ × Euc[d]}
    (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hd_symm : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u i j = d_coeff u j i)
    (hhv : ∀ k ∈ S, (u k).2 = (u k).1 • v u k)
    (htad : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      (d_coeff u i j / 2) *
          tadmorEntropyP g (d_coeff u) c (fun k ↦ (u k).1) b (fun k ↦ (u k).2) (v u) i j ≤
        tadmorEntropyQ g (d_coeff u) c (fun k ↦ (u k).1) b (fun k ↦ (u k).2) (v u) i j) :
    ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv u i j ∈ Set.Icc 0 1 := by
  intro i hi j hj
  have hjS := hstencil_sub i hi (Finset.mem_of_mem_erase hj)
  have hi_st := mem_erase_symm_on hstencil_sub hstencil_symm hi hj
  exact swe_entropyLimiterCoeff_mem_Icc g (d_coeff u) c (fun k ↦ (u k).1) b (fun k ↦ (u k).2)
    (v u) _ _ (hd_symm i hi j hj) (hhv i hi) (hhv j hjS) (htad i hi j hj) (htad j hjS i hi_st)

/-- Concrete forward-Euler height nonnegativity for `sweEntropyLimitedRhs` on `S`. -/
theorem forwardEuler_sweEntropyLimited_height_nonneg [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ)
    (c : ι → ι → Euc[d]) (b : ι → ℝ) (v : (ι → ℝ × Euc[d]) → ι → Euc[d])
    (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d])
    (β : (ι → ℝ × Euc[d]) → ι → ι → ℝ) {S : Finset ι} {dt : ℝ} {u : ι → ℝ × Euc[d]}
    (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hdt : 0 ≤ dt) (hm : ∀ k ∈ S, 0 < mLump k)
    (hd : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u i j)
    (hd_symm : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u i j = d_coeff u j i)
    (hrus : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff g c (fun k ↦ (u k).1) (v u) i j ≤ d_coeff u i j)
    (hcfl : ∀ i ∈ S, 0 ≤ 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u i j)
    (hh : ∀ k ∈ S, 0 ≤ (u k).1) (hhv : ∀ k ∈ S, (u k).2 = (u k).1 • v u k)
    (hβ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u i j ∈ Set.Icc 0 1) :
    ∀ k ∈ S, 0 ≤ (forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β)
      dt u k).1 := fun i hi ↦ by
  simpa only [forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst,
    smul_eq_mul, sweEntropyLimitedRhs_apply] using
    forwardEuler_entropyLimitedHeight_nonneg_on g stencil (d_coeff u) mLump c (fun k ↦ (u k).1) b
      (fun k ↦ (u k).2) (v u) (β u) (f_h u) hi hstencil_sub hstencil_symm hg hdt (hm i hi)
      (hd i hi) (hd_symm i hi) (hrus i hi) (hcfl i hi) hh hhv (hβ i hi)

/-- Concrete forward-Euler strict height positivity for `sweEntropyLimitedRhs` on `S`. -/
theorem forwardEuler_sweEntropyLimited_height_pos [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ)
    (c : ι → ι → Euc[d]) (b : ι → ℝ) (v : (ι → ℝ × Euc[d]) → ι → Euc[d])
    (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d])
    (β : (ι → ℝ × Euc[d]) → ι → ι → ℝ) {S : Finset ι} {dt : ℝ} {u : ι → ℝ × Euc[d]}
    (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hdt : 0 ≤ dt) (hm : ∀ k ∈ S, 0 < mLump k)
    (hd : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u i j)
    (hd_symm : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u i j = d_coeff u j i)
    (hrus : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff g c (fun k ↦ (u k).1) (v u) i j ≤ d_coeff u i j)
    (hcfl : ∀ i ∈ S, 0 < 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u i j)
    (hh_pos : ∀ k ∈ S, 0 < (u k).1) (hhv : ∀ k ∈ S, (u k).2 = (u k).1 • v u k)
    (hβ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u i j ∈ Set.Icc 0 1) :
    ∀ k ∈ S, 0 < (forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β)
      dt u k).1 := fun i hi ↦ by
  simpa only [forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst,
    smul_eq_mul, sweEntropyLimitedRhs_apply] using
    forwardEuler_entropyLimitedHeight_pos_on g stencil (d_coeff u) mLump c (fun k ↦ (u k).1) b
      (fun k ↦ (u k).2) (v u) (β u) (f_h u) hi hstencil_sub hstencil_symm hg hdt (hm i hi)
      (hd i hi) (hd_symm i hi) (hrus i hi) (hcfl i hi) (fun k hk ↦ (hh_pos k hk).le)
      (hh_pos i hi) hhv (hβ i hi)

/-- Concrete forward-Euler height nonnegativity for `sweEntropyLimitedRhs` instantiated at
`sweStageEntropyLimiterCoeff` under `\eqref{eq-mod-tadmor}`. -/
theorem forwardEuler_sweEntropyLimiterCoeff_height_nonneg [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ)
    (c : ι → ι → Euc[d]) (b : ι → ℝ) (v : (ι → ℝ × Euc[d]) → ι → Euc[d])
    (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d])
    {S : Finset ι} {dt : ℝ} {u : ι → ℝ × Euc[d]}
    (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hdt : 0 ≤ dt) (hm : ∀ k ∈ S, 0 < mLump k)
    (hd : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u i j)
    (hd_symm : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u i j = d_coeff u j i)
    (hrus : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff g c (fun k ↦ (u k).1) (v u) i j ≤ d_coeff u i j)
    (hcfl : ∀ i ∈ S, 0 ≤ 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u i j)
    (hh : ∀ k ∈ S, 0 ≤ (u k).1) (hhv : ∀ k ∈ S, (u k).2 = (u k).1 • v u k)
    (htad : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      (d_coeff u i j / 2) *
          tadmorEntropyP g (d_coeff u) c (fun k ↦ (u k).1) b (fun k ↦ (u k).2) (v u) i j ≤
        tadmorEntropyQ g (d_coeff u) c (fun k ↦ (u k).1) b (fun k ↦ (u k).2) (v u) i j) :
    ∀ k ∈ S, 0 ≤ (forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv
      (sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv)) dt u k).1 :=
  forwardEuler_sweEntropyLimited_height_nonneg g stencil d_coeff mLump c b v f_h f_hv _
    hstencil_sub hstencil_symm hg hdt hm hd hd_symm hrus hcfl hh hhv
    (sweStageEntropyLimiterCoeff_mem_Icc g stencil d_coeff c b v f_h f_hv hstencil_sub
      hstencil_symm hd_symm hhv htad)

/-- Concrete forward-Euler strict height positivity for `sweEntropyLimitedRhs` instantiated at
`sweStageEntropyLimiterCoeff` under `\eqref{eq-mod-tadmor}`. -/
theorem forwardEuler_sweEntropyLimiterCoeff_height_pos [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ)
    (c : ι → ι → Euc[d]) (b : ι → ℝ) (v : (ι → ℝ × Euc[d]) → ι → Euc[d])
    (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d])
    {S : Finset ι} {dt : ℝ} {u : ι → ℝ × Euc[d]}
    (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hdt : 0 ≤ dt) (hm : ∀ k ∈ S, 0 < mLump k)
    (hd : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u i j)
    (hd_symm : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u i j = d_coeff u j i)
    (hrus : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff g c (fun k ↦ (u k).1) (v u) i j ≤ d_coeff u i j)
    (hcfl : ∀ i ∈ S, 0 < 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u i j)
    (hh_pos : ∀ k ∈ S, 0 < (u k).1) (hhv : ∀ k ∈ S, (u k).2 = (u k).1 • v u k)
    (htad : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      (d_coeff u i j / 2) *
          tadmorEntropyP g (d_coeff u) c (fun k ↦ (u k).1) b (fun k ↦ (u k).2) (v u) i j ≤
        tadmorEntropyQ g (d_coeff u) c (fun k ↦ (u k).1) b (fun k ↦ (u k).2) (v u) i j) :
    ∀ k ∈ S, 0 < (forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv
      (sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv)) dt u k).1 :=
  forwardEuler_sweEntropyLimited_height_pos g stencil d_coeff mLump c b v f_h f_hv _
    hstencil_sub hstencil_symm hg hdt hm hd hd_symm hrus hcfl hh_pos hhv
    (sweStageEntropyLimiterCoeff_mem_Icc g stencil d_coeff c b v f_h f_hv hstencil_sub
      hstencil_symm hd_symm hhv htad)

/-- **Water height nonnegativity (`L836–839`, SSP2 Heun)**: concrete two-stage proof for
`sweEntropyLimitedRhs` without assuming `0 ≤ (u₁ k).1`. -/
theorem heunStep_sweEntropyLimited_height_nonneg [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ)
    (c : ι → ι → Euc[d]) (b : ι → ℝ) (v : (ι → ℝ × Euc[d]) → ι → Euc[d])
    (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d])
    (β : (ι → ℝ × Euc[d]) → ι → ι → ℝ) {S : Finset ι} {dt : ℝ} {u₀ : ι → ℝ × Euc[d]}
    (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hdt : 0 ≤ dt) (hm : ∀ k ∈ S, 0 < mLump k)
    (hh₀ : ∀ k ∈ S, 0 ≤ (u₀ k).1) (hhv₀ : ∀ k ∈ S, (u₀ k).2 = (u₀ k).1 • v u₀ k)
    (hd₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₀ i j)
    (hd₀_symm : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₀ i j = d_coeff u₀ j i)
    (hrus₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff g c (fun k ↦ (u₀ k).1) (v u₀) i j ≤ d_coeff u₀ i j)
    (hcfl₀ : ∀ i ∈ S, 0 ≤ 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₀ i j)
    (hβ₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u₀ i j ∈ Set.Icc 0 1)
    (hhv₁ : let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀
      ∀ k ∈ S, (u₁ k).2 = (u₁ k).1 • v u₁ k)
    (hd₁ : let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₁ i j)
    (hd₁_symm : let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v
        f_h f_hv β) dt u₀
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₁ i j = d_coeff u₁ j i)
    (hrus₁ : let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₁ k).1) (v u₁) i j ≤ d_coeff u₁ i j)
    (hcfl₁ : let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀
      ∀ i ∈ S, 0 ≤ 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₁ i j)
    (hβ₁ : let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h
        f_hv β) dt u₀
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u₁ i j ∈ Set.Icc 0 1) :
    ∀ k ∈ S, 0 ≤ (heunStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β)
      dt u₀ k).1 := by
  let L := sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β
  have hu₁ : ∀ k ∈ S, 0 ≤ (forwardEulerStep L dt u₀ k).1 :=
    forwardEuler_sweEntropyLimited_height_nonneg g stencil d_coeff mLump c b v f_h f_hv β
      hstencil_sub hstencil_symm hg hdt hm hd₀ hd₀_symm hrus₀ hcfl₀ hh₀ hhv₀ hβ₀
  have hu₂ : ∀ k ∈ S, 0 ≤ (forwardEulerStep L dt (forwardEulerStep L dt u₀) k).1 :=
    forwardEuler_sweEntropyLimited_height_nonneg g stencil d_coeff mLump c b v f_h f_hv β
      hstencil_sub hstencil_symm hg hdt hm hd₁ hd₁_symm hrus₁ hcfl₁ hu₁ hhv₁ hβ₁
  intro k hk
  rw [heunStep_eq_convexComb, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Prod.fst_add,
    Prod.smul_fst, Prod.smul_fst, smul_eq_mul, smul_eq_mul]
  linarith [hh₀ k hk, hu₂ k hk]

/-- Concrete SSP2 Heun height nonnegativity for `sweStageEntropyLimiterCoeff`. -/
theorem heunStep_sweEntropyLimiterCoeff_height_nonneg [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ)
    (c : ι → ι → Euc[d]) (b : ι → ℝ) (v : (ι → ℝ × Euc[d]) → ι → Euc[d])
    (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d])
    {S : Finset ι} {dt : ℝ} {u₀ : ι → ℝ × Euc[d]}
    (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hdt : 0 ≤ dt) (hm : ∀ k ∈ S, 0 < mLump k)
    (hh₀ : ∀ k ∈ S, 0 ≤ (u₀ k).1) (hhv₀ : ∀ k ∈ S, (u₀ k).2 = (u₀ k).1 • v u₀ k)
    (hd₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₀ i j)
    (hd₀_symm : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₀ i j = d_coeff u₀ j i)
    (hrus₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff g c (fun k ↦ (u₀ k).1) (v u₀) i j ≤ d_coeff u₀ i j)
    (hcfl₀ : ∀ i ∈ S, 0 ≤ 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₀ i j)
    (htad₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      (d_coeff u₀ i j / 2) *
          tadmorEntropyP g (d_coeff u₀) c (fun k ↦ (u₀ k).1) b (fun k ↦ (u₀ k).2) (v u₀) i j ≤
        tadmorEntropyQ g (d_coeff u₀) c (fun k ↦ (u₀ k).1) b (fun k ↦ (u₀ k).2) (v u₀) i j)
    (hhv₁ : let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β)
        dt u₀
      ∀ k ∈ S, (u₁ k).2 = (u₁ k).1 • v u₁ k)
    (hd₁ : let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β)
        dt u₀
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₁ i j)
    (hd₁_symm : let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β)
        dt u₀
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₁ i j = d_coeff u₁ j i)
    (hrus₁ : let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β)
        dt u₀
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₁ k).1) (v u₁) i j ≤ d_coeff u₁ i j)
    (hcfl₁ : let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β)
        dt u₀
      ∀ i ∈ S, 0 ≤ 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₁ i j)
    (htad₁ : let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β)
        dt u₀
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        (d_coeff u₁ i j / 2) *
            tadmorEntropyP g (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2) (v u₁) i j ≤
          tadmorEntropyQ g (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2) (v u₁) i j) :
    ∀ k ∈ S, 0 ≤ (heunStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv
      (sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv)) dt u₀ k).1 :=
  heunStep_sweEntropyLimited_height_nonneg g stencil d_coeff mLump c b v f_h f_hv _
    hstencil_sub hstencil_symm hg hdt hm hh₀ hhv₀ hd₀ hd₀_symm hrus₀ hcfl₀
    (sweStageEntropyLimiterCoeff_mem_Icc g stencil d_coeff c b v f_h f_hv hstencil_sub
      hstencil_symm hd₀_symm hhv₀ htad₀)
    hhv₁ hd₁ hd₁_symm hrus₁ hcfl₁
    (sweStageEntropyLimiterCoeff_mem_Icc g stencil d_coeff c b v f_h f_hv hstencil_sub
      hstencil_symm hd₁_symm hhv₁ htad₁)

/-- Strictly wet SSP2 Heun height positivity with `v u k = (u k).1⁻¹ • (u k).2`: stage-1
velocity consistency `(u₁ k).2 = (u₁ k).1 • v u₁ k` is proved automatically from `0 < (u₁ k).1`. -/
theorem heunStep_sweEntropyLimited_height_pos_of_inv [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ)
    (c : ι → ι → Euc[d]) (b : ι → ℝ) (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ)
    (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d]) (β : (ι → ℝ × Euc[d]) → ι → ι → ℝ)
    {S : Finset ι} {dt : ℝ} {u₀ : ι → ℝ × Euc[d]}
    (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hdt : 0 ≤ dt) (hm : ∀ k ∈ S, 0 < mLump k) (hh₀ : ∀ k ∈ S, 0 < (u₀ k).1)
    (hd₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₀ i j)
    (hd₀_symm : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₀ i j = d_coeff u₀ j i)
    (hrus₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff g c (fun k ↦ (u₀ k).1) (fun k ↦ (u₀ k).1⁻¹ • (u₀ k).2) i j ≤ d_coeff u₀ i j)
    (hcfl₀ : ∀ i ∈ S, 0 < 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₀ i j)
    (hβ₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u₀ i j ∈ Set.Icc 0 1)
    (hd₁ : let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b
        (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv β) dt u₀
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₁ i j)
    (hd₁_symm : let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b
        (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv β) dt u₀
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₁ i j = d_coeff u₁ j i)
    (hrus₁ : let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b
        (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv β) dt u₀
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₁ k).1) (fun k ↦ (u₁ k).1⁻¹ • (u₁ k).2) i j ≤ d_coeff u₁ i j)
    (hcfl₁ : let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b
        (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv β) dt u₀
      ∀ i ∈ S, 0 ≤ 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₁ i j)
    (hβ₁ : let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b
        (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv β) dt u₀
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u₁ i j ∈ Set.Icc 0 1) :
    ∀ k ∈ S, 0 < (heunStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b
      (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv β) dt u₀ k).1 := by
  let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2
  let L := sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β
  have hhv₀ : ∀ k ∈ S, (u₀ k).2 = (u₀ k).1 • v u₀ k := fun k hk ↦ by
    dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ (hh₀ k hk).ne', one_smul]
  have hu₁ : ∀ k ∈ S, 0 < (forwardEulerStep L dt u₀ k).1 :=
    forwardEuler_sweEntropyLimited_height_pos g stencil d_coeff mLump c b v f_h f_hv β
      hstencil_sub hstencil_symm hg hdt hm hd₀ hd₀_symm hrus₀ hcfl₀ hh₀ hhv₀ hβ₀
  have hhv₁ : ∀ k ∈ S, (forwardEulerStep L dt u₀ k).2 =
      (forwardEulerStep L dt u₀ k).1 • v (forwardEulerStep L dt u₀) k := fun k hk ↦ by
    dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ (hu₁ k hk).ne', one_smul]
  have hu₂ : ∀ k ∈ S, 0 ≤ (forwardEulerStep L dt (forwardEulerStep L dt u₀) k).1 :=
    forwardEuler_sweEntropyLimited_height_nonneg g stencil d_coeff mLump c b v f_h f_hv β
      hstencil_sub hstencil_symm hg hdt hm hd₁ hd₁_symm hrus₁ hcfl₁
      (fun k hk ↦ (hu₁ k hk).le) hhv₁ hβ₁
  intro k hk
  rw [heunStep_eq_convexComb, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Prod.fst_add,
    Prod.smul_fst, Prod.smul_fst, smul_eq_mul, smul_eq_mul]
  linarith [hh₀ k hk, hu₂ k hk]

/-- Strictly wet SSP2 Heun height positivity for `sweStageEntropyLimiterCoeff` with canonical
inverse-height velocity `v u k = (u k).1⁻¹ • (u k).2`. -/
theorem heunStep_sweEntropyLimiterCoeff_height_pos_of_inv [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ)
    (c : ι → ι → Euc[d]) (b : ι → ℝ) (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ)
    (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d]) {S : Finset ι} {dt : ℝ} {u₀ : ι → ℝ × Euc[d]}
    (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hdt : 0 ≤ dt) (hm : ∀ k ∈ S, 0 < mLump k) (hh₀ : ∀ k ∈ S, 0 < (u₀ k).1)
    (hd₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₀ i j)
    (hd₀_symm : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₀ i j = d_coeff u₀ j i)
    (hrus₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff g c (fun k ↦ (u₀ k).1) (fun k ↦ (u₀ k).1⁻¹ • (u₀ k).2) i j ≤ d_coeff u₀ i j)
    (hcfl₀ : ∀ i ∈ S, 0 < 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₀ i j)
    (htad₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      (d_coeff u₀ i j / 2) * tadmorEntropyP g (d_coeff u₀) c (fun k ↦ (u₀ k).1) b
          (fun k ↦ (u₀ k).2) (fun k ↦ (u₀ k).1⁻¹ • (u₀ k).2) i j ≤
        tadmorEntropyQ g (d_coeff u₀) c (fun k ↦ (u₀ k).1) b
          (fun k ↦ (u₀ k).2) (fun k ↦ (u₀ k).1⁻¹ • (u₀ k).2) i j)
    (hd₁ : let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β)
        dt u₀
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₁ i j)
    (hd₁_symm : let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β)
        dt u₀
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₁ i j = d_coeff u₁ j i)
    (hrus₁ : let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β)
        dt u₀
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₁ k).1) (v u₁) i j ≤ d_coeff u₁ i j)
    (hcfl₁ : let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β)
        dt u₀
      ∀ i ∈ S, 0 ≤ 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₁ i j)
    (htad₁ : let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv
      let u₁ := forwardEulerStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β)
        dt u₀
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        (d_coeff u₁ i j / 2) *
            tadmorEntropyP g (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2) (v u₁) i j ≤
          tadmorEntropyQ g (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2) (v u₁) i j) :
    ∀ k ∈ S, 0 < (heunStep (sweEntropyLimitedRhs g stencil d_coeff mLump c b
      (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv (sweStageEntropyLimiterCoeff g stencil d_coeff c b
        (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv)) dt u₀ k).1 := by
  let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2
  let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv
  let L := sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β
  have hhv₀ : ∀ k ∈ S, (u₀ k).2 = (u₀ k).1 • v u₀ k := fun k hk ↦ by
    dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ (hh₀ k hk).ne', one_smul]
  have hβ₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u₀ i j ∈ Set.Icc 0 1 :=
    sweStageEntropyLimiterCoeff_mem_Icc g stencil d_coeff c b v f_h f_hv hstencil_sub
      hstencil_symm hd₀_symm hhv₀ htad₀
  have hu₁ : ∀ k ∈ S, 0 < (forwardEulerStep L dt u₀ k).1 :=
    forwardEuler_sweEntropyLimited_height_pos g stencil d_coeff mLump c b v f_h f_hv β
      hstencil_sub hstencil_symm hg hdt hm hd₀ hd₀_symm hrus₀ hcfl₀ hh₀ hhv₀ hβ₀
  have hhv₁ : ∀ k ∈ S, (forwardEulerStep L dt u₀ k).2 =
      (forwardEulerStep L dt u₀ k).1 • v (forwardEulerStep L dt u₀) k := fun k hk ↦ by
    dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ (hu₁ k hk).ne', one_smul]
  exact heunStep_sweEntropyLimited_height_pos_of_inv g stencil d_coeff mLump c b f_h f_hv β
    hstencil_sub hstencil_symm hg hdt hm hh₀ hd₀ hd₀_symm hrus₀ hcfl₀ hβ₀ hd₁ hd₁_symm hrus₁
    hcfl₁ (sweStageEntropyLimiterCoeff_mem_Icc g stencil d_coeff c b v f_h f_hv hstencil_sub
      hstencil_symm hd₁_symm hhv₁ htad₁)

private lemma rk3_stage1_eq {W : Type*} [AddCommGroup W] [Module ℝ W] (L : W → W) (Δt : ℝ)
    (u₀ : W) : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1 =
      forwardEulerStep L Δt u₀ := by
  rw [shuOsherStages_succ (i := 0), Fin.sum_univ_one]
  have h10a : shuOsherRK3Alpha 1 0 = 1 := rfl
  have h10b : shuOsherRK3Beta 1 0 = 1 := rfl
  simp [h10a, h10b, forwardEulerStep_apply]

private lemma rk3_stage2_eq {W : Type*} [AddCommGroup W] [Module ℝ W] (L : W → W) (Δt : ℝ)
    (u₀ : W) : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2 =
      (3 / 4 : ℝ) • u₀ + (1 / 4 : ℝ) • forwardEulerStep L Δt
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1) := by
  rw [shuOsherStages_succ (i := 1), Fin.sum_univ_two, Fin.val_zero, Fin.val_one,
    shuOsherStages_zero]
  have h20a : shuOsherRK3Alpha 2 0 = 3 / 4 := rfl
  have h20b : shuOsherRK3Beta 2 0 = 0 := rfl
  have h21a : shuOsherRK3Alpha 2 1 = 1 / 4 := rfl
  have h21b : shuOsherRK3Beta 2 1 = 1 / 4 := rfl
  rw [h20a, h20b, h21a, h21b, forwardEulerStep_apply]
  module

private lemma rk3_stage3_eq {W : Type*} [AddCommGroup W] [Module ℝ W] (L : W → W) (Δt : ℝ)
    (u₀ : W) : shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3 =
      (1 / 3 : ℝ) • u₀ + (2 / 3 : ℝ) • forwardEulerStep L Δt
        (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2) := by
  rw [shuOsherStages_succ (i := 2), Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two,
    shuOsherStages_zero]
  have h30a : shuOsherRK3Alpha 3 0 = 1 / 3 := rfl
  have h30b : shuOsherRK3Beta 3 0 = 0 := rfl
  have h31a : shuOsherRK3Alpha 3 1 = 0 := rfl
  have h31b : shuOsherRK3Beta 3 1 = 0 := rfl
  have h32a : shuOsherRK3Alpha 3 2 = 2 / 3 := rfl
  have h32b : shuOsherRK3Beta 3 2 = 2 / 3 := rfl
  rw [h30a, h30b, h31a, h31b, h32a, h32b, forwardEulerStep_apply]
  module

/-- **Water height nonnegativity (`L836–839`, SSP3 Shu–Osher RK3)**: concrete three-stage proof
for `sweEntropyLimitedRhs` without assuming `0 ≤ (u₁ k).1` or `0 ≤ (u₂ k).1`. -/
theorem shuOsherRK3_sweEntropyLimited_height_nonneg [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ)
    (c : ι → ι → Euc[d]) (b : ι → ℝ) (v : (ι → ℝ × Euc[d]) → ι → Euc[d])
    (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d])
    (β : (ι → ℝ × Euc[d]) → ι → ι → ℝ) {S : Finset ι} {Δt : ℝ} {u₀ : ι → ℝ × Euc[d]}
    (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hΔt : 0 ≤ Δt) (hm : ∀ k ∈ S, 0 < mLump k)
    (hh₀ : ∀ k ∈ S, 0 ≤ (u₀ k).1) (hhv₀ : ∀ k ∈ S, (u₀ k).2 = (u₀ k).1 • v u₀ k)
    (hd₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₀ i j)
    (hd₀_symm : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₀ i j = d_coeff u₀ j i)
    (hrus₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff g c (fun k ↦ (u₀ k).1) (v u₀) i j ≤ d_coeff u₀ i j)
    (hcfl₀ : ∀ i ∈ S, 0 ≤ 1 - (Δt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₀ i j)
    (hβ₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u₀ i j ∈ Set.Icc 0 1)
    (hhv₁ :
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ k ∈ S, (u₁ k).2 = (u₁ k).1 • v u₁ k)
    (hd₁ :
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₁ i j)
    (hd₁_symm :
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₁ i j = d_coeff u₁ j i)
    (hrus₁ :
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₁ k).1) (v u₁) i j ≤ d_coeff u₁ i j)
    (hcfl₁ :
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, 0 ≤ 1 - (Δt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₁ i j)
    (hβ₁ :
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u₁ i j ∈ Set.Icc 0 1)
    (hhv₂ :
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ k ∈ S, (u₂ k).2 = (u₂ k).1 • v u₂ k)
    (hd₂ :
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₂ i j)
    (hd₂_symm :
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₂ i j = d_coeff u₂ j i)
    (hrus₂ :
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₂ k).1) (v u₂) i j ≤ d_coeff u₂ i j)
    (hcfl₂ :
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, 0 ≤ 1 - (Δt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₂ i j)
    (hβ₂ :
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u₂ i j ∈ Set.Icc 0 1) :
    let L := sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β
    (∀ s ≤ 3, ∀ k ∈ S,
      0 ≤ (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ s k).1) ∧
    (∀ k ∈ S, 0 ≤ (shuOsherRK3Tableau.stageOut L Δt u₀
      (fun s : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ s) k).1) := by
  let L := sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β
  have hu₁ : ∀ k ∈ S, 0 ≤ (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1 k).1 := by
    rw [rk3_stage1_eq]
    exact forwardEuler_sweEntropyLimited_height_nonneg g stencil d_coeff mLump c b v f_h f_hv β
      hstencil_sub hstencil_symm hg hΔt hm hd₀ hd₀_symm hrus₀ hcfl₀ hh₀ hhv₀ hβ₀
  have hu₁_fe := forwardEuler_sweEntropyLimited_height_nonneg g stencil d_coeff mLump c b v f_h
    f_hv β hstencil_sub hstencil_symm hg hΔt hm hd₁ hd₁_symm hrus₁ hcfl₁ hu₁ hhv₁ hβ₁
  have hu₂ : ∀ k ∈ S, 0 ≤ (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2 k).1 :=
    fun k hk ↦ by
      rw [rk3_stage2_eq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst,
        Prod.smul_fst, smul_eq_mul, smul_eq_mul]
      linarith [hh₀ k hk, hu₁_fe k hk]
  have hu₂_fe := forwardEuler_sweEntropyLimited_height_nonneg g stencil d_coeff mLump c b v f_h
    f_hv β hstencil_sub hstencil_symm hg hΔt hm hd₂ hd₂_symm hrus₂ hcfl₂ hu₂ hhv₂ hβ₂
  have hu₃ : ∀ k ∈ S, 0 ≤ (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3 k).1 :=
    fun k hk ↦ by
      rw [rk3_stage3_eq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst,
        Prod.smul_fst, smul_eq_mul, smul_eq_mul]
      linarith [hh₀ k hk, hu₂_fe k hk]
  refine ⟨fun s hs k hk ↦ ?_, fun k hk ↦ ?_⟩
  · match s with
    | 0 => simpa [shuOsherStages_zero] using hh₀ k hk
    | 1 => exact hu₁ k hk
    | 2 => exact hu₂ k hk
    | 3 => exact hu₃ k hk
    | _ + 4 => omega
  · rw [← shuOsherStages_three_eq_stageOut]; exact hu₃ k hk

/-- Concrete SSP3 Shu–Osher RK3 height nonnegativity for `sweStageEntropyLimiterCoeff`. -/
theorem shuOsherRK3_sweEntropyLimiterCoeff_height_nonneg [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ)
    (c : ι → ι → Euc[d]) (b : ι → ℝ) (v : (ι → ℝ × Euc[d]) → ι → Euc[d])
    (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d])
    {S : Finset ι} {Δt : ℝ} {u₀ : ι → ℝ × Euc[d]}
    (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hΔt : 0 ≤ Δt) (hm : ∀ k ∈ S, 0 < mLump k)
    (hh₀ : ∀ k ∈ S, 0 ≤ (u₀ k).1) (hhv₀ : ∀ k ∈ S, (u₀ k).2 = (u₀ k).1 • v u₀ k)
    (hd₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₀ i j)
    (hd₀_symm : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₀ i j = d_coeff u₀ j i)
    (hrus₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff g c (fun k ↦ (u₀ k).1) (v u₀) i j ≤ d_coeff u₀ i j)
    (hcfl₀ : ∀ i ∈ S, 0 ≤ 1 - (Δt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₀ i j)
    (htad₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      (d_coeff u₀ i j / 2) *
          tadmorEntropyP g (d_coeff u₀) c (fun k ↦ (u₀ k).1) b (fun k ↦ (u₀ k).2) (v u₀) i j ≤
        tadmorEntropyQ g (d_coeff u₀) c (fun k ↦ (u₀ k).1) b (fun k ↦ (u₀ k).2) (v u₀) i j)
    (hhv₁ :
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ k ∈ S, (u₁ k).2 = (u₁ k).1 • v u₁ k)
    (hd₁ :
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₁ i j)
    (hd₁_symm :
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₁ i j = d_coeff u₁ j i)
    (hrus₁ :
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₁ k).1) (v u₁) i j ≤ d_coeff u₁ i j)
    (hcfl₁ :
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, 0 ≤ 1 - (Δt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₁ i j)
    (htad₁ :
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        (d_coeff u₁ i j / 2) *
            tadmorEntropyP g (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2) (v u₁) i j ≤
          tadmorEntropyQ g (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2) (v u₁) i j)
    (hhv₂ :
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ k ∈ S, (u₂ k).2 = (u₂ k).1 • v u₂ k)
    (hd₂ :
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₂ i j)
    (hd₂_symm :
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₂ i j = d_coeff u₂ j i)
    (hrus₂ :
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₂ k).1) (v u₂) i j ≤ d_coeff u₂ i j)
    (hcfl₂ :
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, 0 ≤ 1 - (Δt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₂ i j)
    (htad₂ :
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        (d_coeff u₂ i j / 2) *
            tadmorEntropyP g (d_coeff u₂) c (fun k ↦ (u₂ k).1) b (fun k ↦ (u₂ k).2) (v u₂) i j ≤
          tadmorEntropyQ g (d_coeff u₂) c (fun k ↦ (u₂ k).1) b (fun k ↦ (u₂ k).2) (v u₂) i j) :
    let L := sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv
      (sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv)
    (∀ s ≤ 3, ∀ k ∈ S,
      0 ≤ (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ s k).1) ∧
    (∀ k ∈ S, 0 ≤ (shuOsherRK3Tableau.stageOut L Δt u₀
      (fun s : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ s) k).1) :=
  shuOsherRK3_sweEntropyLimited_height_nonneg g stencil d_coeff mLump c b v f_h f_hv _
    hstencil_sub hstencil_symm hg hΔt hm hh₀ hhv₀ hd₀ hd₀_symm hrus₀ hcfl₀
    (sweStageEntropyLimiterCoeff_mem_Icc g stencil d_coeff c b v f_h f_hv hstencil_sub
      hstencil_symm hd₀_symm hhv₀ htad₀)
    hhv₁ hd₁ hd₁_symm hrus₁ hcfl₁
    (sweStageEntropyLimiterCoeff_mem_Icc g stencil d_coeff c b v f_h f_hv hstencil_sub
      hstencil_symm hd₁_symm hhv₁ htad₁)
    hhv₂ hd₂ hd₂_symm hrus₂ hcfl₂
    (sweStageEntropyLimiterCoeff_mem_Icc g stencil d_coeff c b v f_h f_hv hstencil_sub
      hstencil_symm hd₂_symm hhv₂ htad₂)

/-- Strictly wet SSP3 Shu–Osher RK3 height positivity with `v u k = (u k).1⁻¹ • (u k).2`:
stage-1 and stage-2 velocity consistency follow automatically from `0 < (u₁ k).1`, `0 < (u₂ k).1`.
-/
theorem shuOsherRK3_sweEntropyLimited_height_pos_of_inv [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ)
    (c : ι → ι → Euc[d]) (b : ι → ℝ) (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ)
    (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d]) (β : (ι → ℝ × Euc[d]) → ι → ι → ℝ)
    {S : Finset ι} {Δt : ℝ} {u₀ : ι → ℝ × Euc[d]}
    (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hΔt : 0 ≤ Δt) (hm : ∀ k ∈ S, 0 < mLump k) (hh₀ : ∀ k ∈ S, 0 < (u₀ k).1)
    (hd₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₀ i j)
    (hd₀_symm : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₀ i j = d_coeff u₀ j i)
    (hrus₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff g c (fun k ↦ (u₀ k).1) (fun k ↦ (u₀ k).1⁻¹ • (u₀ k).2) i j ≤ d_coeff u₀ i j)
    (hcfl₀ : ∀ i ∈ S, 0 < 1 - (Δt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₀ i j)
    (hβ₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u₀ i j ∈ Set.Icc 0 1)
    (hd₁ :
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (sweEntropyLimitedRhs g
        stencil d_coeff mLump c b (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₁ i j)
    (hd₁_symm :
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (sweEntropyLimitedRhs g
        stencil d_coeff mLump c b (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₁ i j = d_coeff u₁ j i)
    (hrus₁ :
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (sweEntropyLimitedRhs g
        stencil d_coeff mLump c b (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₁ k).1) (fun k ↦ (u₁ k).1⁻¹ • (u₁ k).2) i j ≤ d_coeff u₁ i j)
    (hcfl₁ :
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (sweEntropyLimitedRhs g
        stencil d_coeff mLump c b (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, 0 ≤ 1 - (Δt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₁ i j)
    (hβ₁ :
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (sweEntropyLimitedRhs g
        stencil d_coeff mLump c b (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u₁ i j ∈ Set.Icc 0 1)
    (hd₂ :
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (sweEntropyLimitedRhs g
        stencil d_coeff mLump c b (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₂ i j)
    (hd₂_symm :
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (sweEntropyLimitedRhs g
        stencil d_coeff mLump c b (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₂ i j = d_coeff u₂ j i)
    (hrus₂ :
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (sweEntropyLimitedRhs g
        stencil d_coeff mLump c b (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₂ k).1) (fun k ↦ (u₂ k).1⁻¹ • (u₂ k).2) i j ≤ d_coeff u₂ i j)
    (hcfl₂ :
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (sweEntropyLimitedRhs g
        stencil d_coeff mLump c b (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, 0 ≤ 1 - (Δt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₂ i j)
    (hβ₂ :
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta (sweEntropyLimitedRhs g
        stencil d_coeff mLump c b (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u₂ i j ∈ Set.Icc 0 1) :
    let L := sweEntropyLimitedRhs g stencil d_coeff mLump c b (fun u k ↦ (u k).1⁻¹ • (u k).2) f_h
      f_hv β
    (∀ s ≤ 3, ∀ k ∈ S,
      0 < (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ s k).1) ∧
    (∀ k ∈ S, 0 < (shuOsherRK3Tableau.stageOut L Δt u₀
      (fun s : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ s) k).1) := by
  let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2
  let L := sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β
  have hhv₀ : ∀ k ∈ S, (u₀ k).2 = (u₀ k).1 • v u₀ k := fun k hk ↦ by
    dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ (hh₀ k hk).ne', one_smul]
  have hu₁ : ∀ k ∈ S, 0 < (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1 k).1 := by
    rw [rk3_stage1_eq]
    exact forwardEuler_sweEntropyLimited_height_pos g stencil d_coeff mLump c b v f_h f_hv β
      hstencil_sub hstencil_symm hg hΔt hm hd₀ hd₀_symm hrus₀ hcfl₀ hh₀ hhv₀ hβ₀
  have hhv₁ : ∀ k ∈ S, (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1 k).2 =
      (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1 k).1 •
        v (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1) k := fun k hk ↦ by
    dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ (hu₁ k hk).ne', one_smul]
  have hu₁_fe := forwardEuler_sweEntropyLimited_height_nonneg g stencil d_coeff mLump c b v f_h
    f_hv β hstencil_sub hstencil_symm hg hΔt hm hd₁ hd₁_symm hrus₁ hcfl₁
    (fun k hk ↦ (hu₁ k hk).le) hhv₁ hβ₁
  have hu₂ : ∀ k ∈ S, 0 < (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2 k).1 :=
    fun k hk ↦ by
      rw [rk3_stage2_eq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst,
        Prod.smul_fst, smul_eq_mul, smul_eq_mul]
      linarith [hh₀ k hk, hu₁_fe k hk]
  have hhv₂ : ∀ k ∈ S, (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2 k).2 =
      (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2 k).1 •
        v (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2) k := fun k hk ↦ by
    dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ (hu₂ k hk).ne', one_smul]
  have hu₂_fe := forwardEuler_sweEntropyLimited_height_nonneg g stencil d_coeff mLump c b v f_h
    f_hv β hstencil_sub hstencil_symm hg hΔt hm hd₂ hd₂_symm hrus₂ hcfl₂
    (fun k hk ↦ (hu₂ k hk).le) hhv₂ hβ₂
  have hu₃ : ∀ k ∈ S, 0 < (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 3 k).1 :=
    fun k hk ↦ by
      rw [rk3_stage3_eq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst,
        Prod.smul_fst, smul_eq_mul, smul_eq_mul]
      linarith [hh₀ k hk, hu₂_fe k hk]
  refine ⟨fun s hs k hk ↦ ?_, fun k hk ↦ ?_⟩
  · match s with
    | 0 => simpa [shuOsherStages_zero] using hh₀ k hk
    | 1 => exact hu₁ k hk
    | 2 => exact hu₂ k hk
    | 3 => exact hu₃ k hk
    | _ + 4 => omega
  · rw [← shuOsherStages_three_eq_stageOut]; exact hu₃ k hk

/-- Strictly wet SSP3 Shu–Osher RK3 height positivity for `sweStageEntropyLimiterCoeff` with
canonical inverse-height velocity `v u k = (u k).1⁻¹ • (u k).2`. -/
theorem shuOsherRK3_sweEntropyLimiterCoeff_height_pos_of_inv [DecidableEq ι] (g : ℝ)
    (stencil : ι → Finset ι) (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ) (mLump : ι → ℝ)
    (c : ι → ι → Euc[d]) (b : ι → ℝ) (f_h : (ι → ℝ × Euc[d]) → ι → ι → ℝ)
    (f_hv : (ι → ℝ × Euc[d]) → ι → ι → Euc[d]) {S : Finset ι} {Δt : ℝ} {u₀ : ι → ℝ × Euc[d]}
    (hstencil_sub : ∀ k ∈ S, stencil k ⊆ S)
    (hstencil_symm : ∀ a ∈ S, ∀ k ∈ S, k ∈ stencil a ↔ a ∈ stencil k)
    (hg : 0 ≤ g) (hΔt : 0 ≤ Δt) (hm : ∀ k ∈ S, 0 < mLump k) (hh₀ : ∀ k ∈ S, 0 < (u₀ k).1)
    (hd₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₀ i j)
    (hd₀_symm : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₀ i j = d_coeff u₀ j i)
    (hrus₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      rusanovCoeff g c (fun k ↦ (u₀ k).1) (fun k ↦ (u₀ k).1⁻¹ • (u₀ k).2) i j ≤ d_coeff u₀ i j)
    (hcfl₀ : ∀ i ∈ S, 0 < 1 - (Δt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₀ i j)
    (htad₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      (d_coeff u₀ i j / 2) * tadmorEntropyP g (d_coeff u₀) c (fun k ↦ (u₀ k).1) b
          (fun k ↦ (u₀ k).2) (fun k ↦ (u₀ k).1⁻¹ • (u₀ k).2) i j ≤
        tadmorEntropyQ g (d_coeff u₀) c (fun k ↦ (u₀ k).1) b
          (fun k ↦ (u₀ k).2) (fun k ↦ (u₀ k).1⁻¹ • (u₀ k).2) i j)
    (hd₁ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₁ i j)
    (hd₁_symm :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₁ i j = d_coeff u₁ j i)
    (hrus₁ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₁ k).1) (v u₁) i j ≤ d_coeff u₁ i j)
    (hcfl₁ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, 0 ≤ 1 - (Δt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₁ i j)
    (htad₁ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₁ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 1;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        (d_coeff u₁ i j / 2) *
            tadmorEntropyP g (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2) (v u₁) i j ≤
          tadmorEntropyQ g (d_coeff u₁) c (fun k ↦ (u₁ k).1) b (fun k ↦ (u₁ k).2) (v u₁) i j)
    (hd₂ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, 0 < d_coeff u₂ i j)
    (hd₂_symm :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, d_coeff u₂ i j = d_coeff u₂ j i)
    (hrus₂ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        rusanovCoeff g c (fun k ↦ (u₂ k).1) (v u₂) i j ≤ d_coeff u₂ i j)
    (hcfl₂ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, 0 ≤ 1 - (Δt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff u₂ i j)
    (htad₂ :
      let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2;
      let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv;
      let u₂ := shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta
        (sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β) Δt u₀ 2;
      ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
        (d_coeff u₂ i j / 2) *
            tadmorEntropyP g (d_coeff u₂) c (fun k ↦ (u₂ k).1) b (fun k ↦ (u₂ k).2) (v u₂) i j ≤
          tadmorEntropyQ g (d_coeff u₂) c (fun k ↦ (u₂ k).1) b (fun k ↦ (u₂ k).2) (v u₂) i j) :
    let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2
    let L := sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv
      (sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv)
    (∀ s ≤ 3, ∀ k ∈ S,
      0 < (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ s k).1) ∧
    (∀ k ∈ S, 0 < (shuOsherRK3Tableau.stageOut L Δt u₀
      (fun s : Fin 3 ↦ shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ s) k).1) := by
  let v : (ι → ℝ × Euc[d]) → ι → Euc[d] := fun u k ↦ (u k).1⁻¹ • (u k).2
  let β := sweStageEntropyLimiterCoeff g stencil d_coeff c b v f_h f_hv
  let L := sweEntropyLimitedRhs g stencil d_coeff mLump c b v f_h f_hv β
  have hhv₀ : ∀ k ∈ S, (u₀ k).2 = (u₀ k).1 • v u₀ k := fun k hk ↦ by
    dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ (hh₀ k hk).ne', one_smul]
  have hβ₀ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i, β u₀ i j ∈ Set.Icc 0 1 :=
    sweStageEntropyLimiterCoeff_mem_Icc g stencil d_coeff c b v f_h f_hv hstencil_sub
      hstencil_symm hd₀_symm hhv₀ htad₀
  have hu₁ : ∀ k ∈ S, 0 < (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1 k).1 := by
    rw [rk3_stage1_eq]
    exact forwardEuler_sweEntropyLimited_height_pos g stencil d_coeff mLump c b v f_h f_hv β
      hstencil_sub hstencil_symm hg hΔt hm hd₀ hd₀_symm hrus₀ hcfl₀ hh₀ hhv₀ hβ₀
  have hhv₁ : ∀ k ∈ S, (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1 k).2 =
      (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1 k).1 •
        v (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1) k := fun k hk ↦ by
    dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ (hu₁ k hk).ne', one_smul]
  have hβ₁ : ∀ i ∈ S, ∀ j ∈ (stencil i).erase i,
      β (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 1) i j ∈ Set.Icc 0 1 :=
    sweStageEntropyLimiterCoeff_mem_Icc g stencil d_coeff c b v f_h f_hv hstencil_sub
      hstencil_symm hd₁_symm hhv₁ htad₁
  have hu₁_fe := forwardEuler_sweEntropyLimited_height_nonneg g stencil d_coeff mLump c b v f_h
    f_hv β hstencil_sub hstencil_symm hg hΔt hm hd₁ hd₁_symm hrus₁ hcfl₁
    (fun k hk ↦ (hu₁ k hk).le) hhv₁ hβ₁
  have hu₂ : ∀ k ∈ S, 0 < (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2 k).1 :=
    fun k hk ↦ by
      rw [rk3_stage2_eq, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Prod.fst_add, Prod.smul_fst,
        Prod.smul_fst, smul_eq_mul, smul_eq_mul]
      linarith [hh₀ k hk, hu₁_fe k hk]
  have hhv₂ : ∀ k ∈ S, (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2 k).2 =
      (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2 k).1 •
        v (shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u₀ 2) k := fun k hk ↦ by
    dsimp only [v]; rw [smul_smul, mul_inv_cancel₀ (hu₂ k hk).ne', one_smul]
  exact shuOsherRK3_sweEntropyLimited_height_pos_of_inv g stencil d_coeff mLump c b f_h f_hv β
    hstencil_sub hstencil_symm hg hΔt hm hh₀ hd₀ hd₀_symm hrus₀ hcfl₀ hβ₀ hd₁ hd₁_symm hrus₁
    hcfl₁ hβ₁ hd₂ hd₂_symm hrus₂ hcfl₂ (sweStageEntropyLimiterCoeff_mem_Icc g stencil d_coeff c b v
      f_h f_hv hstencil_sub hstencil_symm hd₂_symm hhv₂ htad₂)

end HeightNonnegativity

/-! ### 2. Lake-at-Rest Well-Balancedness (`L840–841`) -/

section LakeAtRestWellBalancedness

variable {ι : Type*} {d : ℕ}

private lemma mem_erase_symm [DecidableEq ι] {stencil : ι → Finset ι}
    (hsymm : ∀ a b, b ∈ stencil a ↔ a ∈ stencil b) {i j : ι} (hj : j ∈ (stencil i).erase i) :
    i ∈ (stencil j).erase j := Finset.mem_erase.mpr
  ⟨(Finset.ne_of_mem_erase hj).symm, (hsymm i j).mp (Finset.mem_of_mem_erase hj)⟩

/-- Under `IsDiscreteLakeAtRest`, `lowOrderMomBarState` vanishes on every stencil edge (including
dry and shoreline edges, without requiring $0 < \bar{h}_{ij}^b$). -/
theorem lowOrderMomBarState_eq_zero_of_isDiscreteLakeAtRest [DecidableEq ι] (g : ℝ)
    {stencil : ι → Finset ι} (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) {h b : ι → ℝ}
    {hv v : ι → Euc[d]} (hLAR : IsDiscreteLakeAtRest stencil h b hv v) {i j : ι}
    (hj : j ∈ (stencil i).erase i) :
    lowOrderMomBarState g d_coeff c h b hv v i j = 0 := by
  rcases isDiscreteLakeAtRest_iff.mp hLAR with ⟨hh, hhv, hv0, hwb⟩
  rw [lowOrderMomBarState_apply, alfMomBarState_apply, hhv i, hhv j, hv0 i, hv0 j]
  simp only [add_zero, smul_zero, zero_sub]
  rcases hwb i j hj with ⟨hi0, hj0⟩ | hH
  · simp [hi0, hj0]
  · rw [bathymetryLimiter_eq_one_of_const_surface d_coeff c (hh i) (hh j) (hhv i) (hhv j) hH,
      mul_one]
    have hsum := sweTargetMom_edge_of_discharge_zero g (h i) (h j) (b i) (b j) (c i j)
    rw [show h j + b j - (h i + b i) = 0 by linarith, mul_zero, zero_smul] at hsum
    have h0 := congrArg (fun u ↦ -(1 / (2 * d_coeff i j)) • u) hsum
    rw [smul_zero, neg_smul, smul_add, smul_smul, neg_add_rev,
      show (1 / (2 * d_coeff i j)) * (g * ((h i + h j) / 2 * (b j - b i))) =
        (g * ((h i + h j) / 2) * (b j - b i)) / (2 * d_coeff i j) by ring] at h0
    simpa [sub_eq_add_neg, add_comm] using h0

/-- Under `IsDiscreteLakeAtRest`, `velocityBarState` vanishes on undirected edges (even on dry or
shoreline edges where $\bar{h}_{ij}^b = 0$). -/
theorem velocityBarState_eq_zero_of_isDiscreteLakeAtRest [DecidableEq ι] (g : ℝ)
    {stencil : ι → Finset ι} (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) {h b : ι → ℝ}
    {hv v : ι → Euc[d]} (hLAR : IsDiscreteLakeAtRest stencil h b hv v) {i j : ι}
    (hj : j ∈ (stencil i).erase i) (hi : i ∈ (stencil j).erase j) :
    velocityBarState g d_coeff c h b hv v i j = 0 := by
  rw [velocityBarState_apply,
    lowOrderMomBarState_eq_zero_of_isDiscreteLakeAtRest g d_coeff c hLAR hj,
    lowOrderMomBarState_eq_zero_of_isDiscreteLakeAtRest g d_coeff c hLAR hi, add_zero, smul_zero]

private lemma localVelElem_eq_zero_of_isDiscreteLakeAtRest [DecidableEq ι] (g : ℝ)
    {stencil : ι → Finset ι} (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) {h b : ι → ℝ}
    {hv v : ι → Euc[d]} (hLAR : IsDiscreteLakeAtRest stencil h b hv v) {i j : ι}
    (hj : j ∈ (stencil i).erase i) (hi : i ∈ (stencil j).erase j) :
    localVelElem g d_coeff c h b hv v i j = 0 := by
  rw [localVelElem_apply]; split_ifs
  · exact velocityBarState_eq_zero_of_isDiscreteLakeAtRest g d_coeff c hLAR hj hi
  · rw [lowOrderMomBarState_eq_zero_of_isDiscreteLakeAtRest g d_coeff c hLAR hj, smul_zero]

private lemma localVelMin_eq_zero_of_isDiscreteLakeAtRest [DecidableEq ι] (g : ℝ)
    {stencil : ι → Finset ι} (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) {h b : ι → ℝ}
    {hv v : ι → Euc[d]} (hLAR : IsDiscreteLakeAtRest stencil h b hv v)
    (hsymm : ∀ a b, b ∈ stencil a ↔ a ∈ stencil b) (i : ι) :
    localVelMin g stencil d_coeff c h b hv v i = 0 := by
  ext k; rw [localVelMin_apply, WithLp.ofLp_toLp, PiLp.zero_apply]; dsimp only
  split_ifs with hne
  · let f : ι → ℝ := fun j ↦ min ((velocityBarState g d_coeff c h b hv v i j).ofLp k)
      ((localVelElem g d_coeff c h b hv v i j).ofLp k)
    have hmem : ∀ j ∈ (stencil i).erase i, f j = 0 := fun j hj ↦ by
      have hi := mem_erase_symm hsymm hj
      dsimp only [f]
      rw [velocityBarState_eq_zero_of_isDiscreteLakeAtRest g d_coeff c hLAR hj hi,
        localVelElem_eq_zero_of_isDiscreteLakeAtRest g d_coeff c hLAR hj hi]
      simp
    exact le_antisymm ((Finset.inf'_le f hne.choose_spec).trans (hmem _ hne.choose_spec).le)
      (Finset.le_inf' _ _ fun j hj ↦ (hmem j hj).ge)
  · rw [(isDiscreteLakeAtRest_iff.mp hLAR).2.2.1 i, PiLp.zero_apply]

private lemma localVelMax_eq_zero_of_isDiscreteLakeAtRest [DecidableEq ι] (g : ℝ)
    {stencil : ι → Finset ι} (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) {h b : ι → ℝ}
    {hv v : ι → Euc[d]} (hLAR : IsDiscreteLakeAtRest stencil h b hv v)
    (hsymm : ∀ a b, b ∈ stencil a ↔ a ∈ stencil b) (i : ι) :
    localVelMax g stencil d_coeff c h b hv v i = 0 := by
  ext k; rw [localVelMax_apply, WithLp.ofLp_toLp, PiLp.zero_apply]; dsimp only
  split_ifs with hne
  · let f : ι → ℝ := fun j ↦ max ((velocityBarState g d_coeff c h b hv v i j).ofLp k)
      ((localVelElem g d_coeff c h b hv v i j).ofLp k)
    have hmem : ∀ j ∈ (stencil i).erase i, f j = 0 := fun j hj ↦ by
      have hi := mem_erase_symm hsymm hj
      dsimp only [f]
      rw [velocityBarState_eq_zero_of_isDiscreteLakeAtRest g d_coeff c hLAR hj hi,
        localVelElem_eq_zero_of_isDiscreteLakeAtRest g d_coeff c hLAR hj hi]
      simp
    exact le_antisymm (Finset.sup'_le _ _ fun j hj ↦ (hmem j hj).le)
      ((hmem _ hne.choose_spec).symm.le.trans (Finset.le_sup' f hne.choose_spec))
  · rw [(isDiscreteLakeAtRest_iff.mp hLAR).2.2.1 i, PiLp.zero_apply]

/-- Under `IsDiscreteLakeAtRest`, the auxiliary momentum flux `momFluxG` vanishes on undirected
edges (even when $\bar{h}_{ij}^b = 0$). -/
theorem momFluxG_eq_zero_of_isDiscreteLakeAtRest [DecidableEq ι] (g : ℝ) {stencil : ι → Finset ι}
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) {h b : ι → ℝ} {hv v : ι → Euc[d]}
    (fStar_h : ι → ι → ℝ) {f_hv : ι → ι → Euc[d]} (hLAR : IsDiscreteLakeAtRest stencil h b hv v)
    {i j : ι} (hj : j ∈ (stencil i).erase i) (hi : i ∈ (stencil j).erase j) (hf0 : f_hv i j = 0) :
    momFluxG g d_coeff c h b hv v fStar_h f_hv i j = 0 := by
  rw [momFluxG_apply, hf0,
    lowOrderMomBarState_eq_zero_of_isDiscreteLakeAtRest g d_coeff c hLAR hj,
    velocityBarState_eq_zero_of_isDiscreteLakeAtRest g d_coeff c hLAR hj hi]; simp

/-- Under `IsDiscreteLakeAtRest`, the limited auxiliary momentum flux `limitedMomFluxG` vanishes
on undirected edges (without requiring $0 < \bar{h}_{ij}^b$ or $0 \le d_{ij}$). -/
theorem limitedMomFluxG_eq_zero_of_isDiscreteLakeAtRest [DecidableEq ι] (g : ℝ)
    {stencil : ι → Finset ι} (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) {h b : ι → ℝ}
    {hv v : ι → Euc[d]} (fStar_h : ι → ι → ℝ) {f_hv : ι → ι → Euc[d]}
    (hLAR : IsDiscreteLakeAtRest stencil h b hv v) (hsymm : ∀ a b, b ∈ stencil a ↔ a ∈ stencil b)
    {i j : ι} (hj : j ∈ (stencil i).erase i) (hf0 : f_hv i j = 0) :
    limitedMomFluxG g d_coeff c h b hv v (localVelMin g stencil d_coeff c h b hv v)
        (localVelMax g stencil d_coeff c h b hv v) fStar_h f_hv i j = 0 := by
  have hi := mem_erase_symm hsymm hj
  ext k; rw [limitedMomFluxG_apply, WithLp.ofLp_toLp, PiLp.zero_apply]; dsimp only
  rw [momFluxG_eq_zero_of_isDiscreteLakeAtRest g d_coeff c fStar_h hLAR hj hi hf0,
    velocityBarState_eq_zero_of_isDiscreteLakeAtRest g d_coeff c hLAR hj hi,
    localVelMin_eq_zero_of_isDiscreteLakeAtRest g d_coeff c hLAR hsymm j,
    localVelMax_eq_zero_of_isDiscreteLakeAtRest g d_coeff c hLAR hsymm i]; simp

/-- Under `IsDiscreteLakeAtRest`, `limitedMomFlux` vanishes on undirected edges (even on dry or
shoreline edges where $\bar{h}_{ij}^b = 0$). -/
theorem limitedMomFlux_eq_zero_of_isDiscreteLakeAtRest [DecidableEq ι] (g : ℝ)
    {stencil : ι → Finset ι} (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) {h b : ι → ℝ}
    {hv v : ι → Euc[d]} (fStar_h : ι → ι → ℝ) {f_hv : ι → ι → Euc[d]}
    (hLAR : IsDiscreteLakeAtRest stencil h b hv v) (hsymm : ∀ a b, b ∈ stencil a ↔ a ∈ stencil b)
    {i j : ι} (hj : j ∈ (stencil i).erase i) (hf0 : f_hv i j = 0) :
    limitedMomFlux g d_coeff c h b hv v (localVelMin g stencil d_coeff c h b hv v)
        (localVelMax g stencil d_coeff c h b hv v) fStar_h f_hv i j = 0 := by
  have hi := mem_erase_symm hsymm hj
  rw [limitedMomFlux_apply,
    limitedMomFluxG_eq_zero_of_isDiscreteLakeAtRest g d_coeff c fStar_h hLAR hsymm hj hf0,
    lowOrderMomBarState_eq_zero_of_isDiscreteLakeAtRest g d_coeff c hLAR hj,
    velocityBarState_eq_zero_of_isDiscreteLakeAtRest g d_coeff c hLAR hj hi]; simp

/-- Under `IsDiscreteLakeAtRest` and $\dot{h} \equiv 0$, `limitedMassFlux` of `rawMassFlux`
vanishes on undirected edges when $d_{ij} \ge 0$. -/
theorem limitedMassFlux_eq_zero_of_isDiscreteLakeAtRest [DecidableEq ι] {stencil : ι → Finset ι}
    (m d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) {h b hdot : ι → ℝ} {hv v : ι → Euc[d]}
    (hLAR : IsDiscreteLakeAtRest stencil h b hv v) (hhdot : ∀ k, hdot k = 0)
    (hsymm : ∀ a b, b ∈ stencil a ↔ a ∈ stencil b) {i j : ι} (hd_nn : 0 ≤ d_coeff i j)
    (hj : j ∈ (stencil i).erase i) :
    limitedMassFlux stencil d_coeff c h b hv (rawMassFlux m d_coeff c h b hdot hv) i j = 0 :=
  limitedMassFlux_eq_zero_of_zero stencil d_coeff c h b hv _ hd_nn hj (mem_erase_symm hsymm hj)
    (rawMassFlux_eq_zero_of_isDiscreteLakeAtRest m d_coeff c hLAR hhdot hj)

/-- **Lake-at-rest well-balancedness (`L840–841`)**: under `IsDiscreteLakeAtRest` with $\dot{h}=0$
and $\dot{h\mathbf{v}}=0$, both entropy-limited RHSs vanish at every node $i$ for any $\beta$. -/
theorem entropyLimited_wellBalanced_of_isDiscreteLakeAtRest [DecidableEq ι] (g : ℝ)
    {stencil : ι → Finset ι} (m d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    {h b hdot : ι → ℝ} {hv v hvdot : ι → Euc[d]} (β : ι → ι → ℝ)
    (hLAR : IsDiscreteLakeAtRest stencil h b hv v) (hsymm : ∀ a b, b ∈ stencil a ↔ a ∈ stencil b)
    (hd_nn : ∀ i j, 0 ≤ d_coeff i j) (hhdot : ∀ k, hdot k = 0) (hhvdot : ∀ k, hvdot k = 0)
    (i : ι) :
    let fStar_h := limitedMassFlux stencil d_coeff c h b hv (rawMassFlux m d_coeff c h b hdot hv)
    let fStar_hv := limitedMomFlux g d_coeff c h b hv v
      (localVelMin g stencil d_coeff c h b hv v) (localVelMax g stencil d_coeff c h b hv v)
      fStar_h (rawMomFlux m d_coeff c h b hv v hvdot)
    lowOrderMassRhs stencil d_coeff c h b hv i +
        ∑ j ∈ (stencil i).erase i, entropyLimitedMassFlux β fStar_h i j = 0 ∧
      lowOrderMomRhs g stencil d_coeff c h b hv v i +
        ∑ j ∈ (stencil i).erase i, entropyLimitedMomFlux β fStar_hv i j = 0 := by
  dsimp only; constructor
  · rw [lowOrderMassRhs_eq_zero_of_isDiscreteLakeAtRest d_coeff c hLAR i, zero_add]
    exact Finset.sum_eq_zero fun j hj ↦ entropyLimitedMassFlux_eq_zero_of_zero
      (limitedMassFlux_eq_zero_of_isDiscreteLakeAtRest m d_coeff c hLAR hhdot hsymm
        (hd_nn i j) hj)
  · rw [lowOrderMomRhs_eq_zero_of_isDiscreteLakeAtRest g d_coeff c hLAR i, zero_add]
    exact Finset.sum_eq_zero fun j hj ↦ entropyLimitedMomFlux_eq_zero_of_zero
      (limitedMomFlux_eq_zero_of_isDiscreteLakeAtRest g d_coeff c _ hLAR hsymm hj
        (rawMomFlux_eq_zero_of_isDiscreteLakeAtRest m d_coeff c hLAR hhvdot i j))

/-- Lake-at-rest well-balancedness with low-order dotted time derivatives (`L711`, `L840–841`). -/
theorem entropyLimited_wellBalanced_of_lowOrderDeriv [DecidableEq ι] (g : ℝ)
    {stencil : ι → Finset ι} (m d_coeff : ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d])
    {h b : ι → ℝ} {hv v : ι → Euc[d]} (β : ι → ι → ℝ)
    (hLAR : IsDiscreteLakeAtRest stencil h b hv v) (hsymm : ∀ a b, b ∈ stencil a ↔ a ∈ stencil b)
    (hd_nn : ∀ i j, 0 ≤ d_coeff i j) (i : ι) :
    let hdot := fun k ↦ (mLump k)⁻¹ * lowOrderMassRhs stencil d_coeff c h b hv k
    let hvdot := fun k ↦ (mLump k)⁻¹ • lowOrderMomRhs g stencil d_coeff c h b hv v k
    let fStar_h := limitedMassFlux stencil d_coeff c h b hv (rawMassFlux m d_coeff c h b hdot hv)
    let fStar_hv := limitedMomFlux g d_coeff c h b hv v
      (localVelMin g stencil d_coeff c h b hv v) (localVelMax g stencil d_coeff c h b hv v)
      fStar_h (rawMomFlux m d_coeff c h b hv v hvdot)
    lowOrderMassRhs stencil d_coeff c h b hv i +
        ∑ j ∈ (stencil i).erase i, entropyLimitedMassFlux β fStar_h i j = 0 ∧
      lowOrderMomRhs g stencil d_coeff c h b hv v i +
        ∑ j ∈ (stencil i).erase i, entropyLimitedMomFlux β fStar_hv i j = 0 :=
  entropyLimited_wellBalanced_of_isDiscreteLakeAtRest g m d_coeff c β hLAR hsymm hd_nn
    (fun k ↦ by rw [lowOrderMassRhs_eq_zero_of_isDiscreteLakeAtRest d_coeff c hLAR k, mul_zero])
    (fun k ↦ by rw [lowOrderMomRhs_eq_zero_of_isDiscreteLakeAtRest g d_coeff c hLAR k, smul_zero])
    i

/-- Under `IsDiscreteLakeAtRest`, the concrete operator `sweEntropyLimitedRhs` vanishes identically
for both low-order dotted derivatives and zeroed time derivatives. -/
theorem sweEntropyLimitedRhs_eq_zero_of_isDiscreteLakeAtRest [DecidableEq ι] (g : ℝ)
    {stencil : ι → Finset ι} (m : ι → ι → ℝ) (d_coeff : (ι → ℝ × Euc[d]) → ι → ι → ℝ)
    (mLump : ι → ℝ) (c : ι → ι → Euc[d]) {b : ι → ℝ} (v : (ι → ℝ × Euc[d]) → ι → Euc[d])
    (hdot : (ι → ℝ × Euc[d]) → ι → ℝ) (hvdot : (ι → ℝ × Euc[d]) → ι → Euc[d])
    (β : (ι → ℝ × Euc[d]) → ι → ι → ℝ) {u : ι → ℝ × Euc[d]}
    (hLAR : IsDiscreteLakeAtRest stencil (fun k ↦ (u k).1) b (fun k ↦ (u k).2) (v u))
    (hsymm : ∀ a k, k ∈ stencil a ↔ a ∈ stencil k) (hd_nn : ∀ i j, 0 ≤ d_coeff u i j)
    (hhdot : ∀ k, hdot u k = 0) (hhvdot : ∀ k, hvdot u k = 0) (i : ι) :
    sweEntropyLimitedRhs g stencil d_coeff mLump c b v
      (fun w ↦ rawMassFlux m (d_coeff w) c (fun k ↦ (w k).1) b (hdot w) (fun k ↦ (w k).2))
      (fun w ↦ rawMomFlux m (d_coeff w) c (fun k ↦ (w k).1) b (fun k ↦ (w k).2) (v w)
        (hvdot w)) β u i = 0 := by
  obtain ⟨hmass, hmom⟩ := entropyLimited_wellBalanced_of_isDiscreteLakeAtRest g m (d_coeff u) c
    (β u) hLAR hsymm hd_nn hhdot hhvdot i
  rw [sweEntropyLimitedRhs_apply, sweStageLimitedMomFlux_apply]
  exact Prod.ext (by simp only [Prod.fst_zero]; rw [hmass, mul_zero])
    (by simp only [Prod.snd_zero]; rw [hmom, smul_zero])

end LakeAtRestWellBalancedness

end Papers.arxiv_2207_07261

end
