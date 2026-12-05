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
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Semi-Discrete Entropy Fix and Flat-Bottom Reduction

Formalizes `iccfd11-3003.tex` (`arXiv:2207.07261v1`), Section 3.4
(`L780–835`), under standard Lean axioms:
1. Semi-discrete entropy limiter:
   `tadmorEntropyR`, `entropyLimiterCoeff`, `entropyLimitedMassFlux`, `entropyLimitedMomFlux`,
   `entropyLimitedHeightBarState`, `entropyLimitedMomBarState`, and velocity-bound preservation.
2. Theorem 9 (i) (`iccfd11-3003.tex:833–834`): flat-bottom reduction
   (`flatBottom_entropyLimiter_eq`, `flatBottom_entropyLimiterCoeff_eq_zero`,
   `flatBottom_entropyLimited_eq_afc`).

## Source correspondence
- `iccfd11-3003.tex`, Section 3.4 (`L780–835`).

## Formalization notes
None for the declarations in this module (see `Papers/arxiv_2207_07261/README.md`
`## Formalization Notes` for the `iccfd11-3003.tex:800` bracket note).
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2207_07261

local notation "Euc[" d "]" => EuclideanSpace ℝ (Fin d)

/-! ### 1. Semi-Discrete Entropy Limiter (`eq-tadmor-swe`, `eq-entropy-lim-swe`) -/

section EntropyLimiterDefs

variable {ι : Type*} {d : ℕ}

/-- Antidiffusive entropy pairing $R_{ij}$ (`L799–802`). -/
def tadmorEntropyR (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d]) (i j : ι) : ℝ :=
  (g * (h i - h j + bathymetryLimiter d_coeff c h b hv i j * (b i - b j)) -
      (‖v i‖ ^ 2 - ‖v j‖ ^ 2) / 2) * fStar_h i j + ⟪v i - v j, fStar_hv i j⟫

@[grind =]
theorem tadmorEntropyR_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d]) (i j : ι) :
    tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv i j =
      (g * (h i - h j + bathymetryLimiter d_coeff c h b hv i j * (b i - b j)) -
          (‖v i‖ ^ 2 - ‖v j‖ ^ 2) / 2) * fStar_h i j + ⟪v i - v j, fStar_hv i j⟫ := by
  unfold tadmorEntropyR; rfl

/-- Symmetry $R_{ij} = R_{ji}$ under skew-symmetric fluxes $f_{ij}^* = -f_{ji}^*$ (`L802`). -/
theorem tadmorEntropyR_symm (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d]) {i j : ι}
    (hfh : fStar_h i j = -fStar_h j i) (hfhv : fStar_hv i j = -fStar_hv j i) :
    tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv i j =
      tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv j i := by
  rw [tadmorEntropyR_apply, tadmorEntropyR_apply, bathymetryLimiter_symm, hfh, hfhv,
    inner_neg_right, show v i - v j = -(v j - v i) by module, inner_neg_left, neg_neg]; ring

/-- Vanishing of $R_{ij}$ when the antidiffusive fluxes vanish. -/
theorem tadmorEntropyR_eq_zero_of_zero (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d]) {i j : ι}
    (hfh : fStar_h i j = 0) (hfhv : fStar_hv i j = 0) :
    tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv i j = 0 := by
  simp [tadmorEntropyR_apply, hfh, hfhv]

/-- Semi-discrete entropy limiter $\beta_{ij}$ (`\label{eq-entropy-lim-swe}`, `L806–809`). -/
def entropyLimiterCoeff (d_coeff P Q R : ι → ι → ℝ) (i j : ι) : ℝ :=
  let num := 2 * min (Q i j) (Q j i) - d_coeff i j * P i j
  if R i j > num then num / R i j else 1

@[grind =]
theorem entropyLimiterCoeff_apply (d_coeff P Q R : ι → ι → ℝ) (i j : ι) :
    entropyLimiterCoeff d_coeff P Q R i j =
      let num := 2 * min (Q i j) (Q j i) - d_coeff i j * P i j
      if R i j > num then num / R i j else 1 := by unfold entropyLimiterCoeff; rfl

/-- Symmetry $\beta_{ij} = \beta_{ji}$ when $d_{ij}$, $P_{ij}$, and $R_{ij}$ are symmetric. -/
theorem entropyLimiterCoeff_symm {d_coeff P Q R : ι → ι → ℝ} {i j : ι}
    (hd : d_coeff i j = d_coeff j i) (hP : P i j = P j i) (hR : R i j = R j i) :
    entropyLimiterCoeff d_coeff P Q R i j = entropyLimiterCoeff d_coeff P Q R j i := by
  simp only [entropyLimiterCoeff_apply, hd, hP, hR, min_comm]

/-- Bounds $\beta_{ij} \in [0, 1]$ when $d_{ij} P_{ij} \le 2\min\{Q_{ij}, Q_{ji}\}$ (`L811`). -/
theorem entropyLimiterCoeff_mem_Icc {d_coeff P Q R : ι → ι → ℝ} {i j : ι}
    (hnum : d_coeff i j * P i j ≤ 2 * min (Q i j) (Q j i)) :
    entropyLimiterCoeff d_coeff P Q R i j ∈ Set.Icc 0 1 := by
  rw [entropyLimiterCoeff_apply, Set.mem_Icc]; dsimp only; split_ifs with hgt
  · exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).mpr hgt.le⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- Entropy-limited Tadmor bound against $\min\{Q_{ij}, Q_{ji}\}$. -/
theorem entropyLimiterCoeff_tadmor_min {d_coeff P Q R : ι → ι → ℝ} {i j : ι}
    (hnum : d_coeff i j * P i j ≤ 2 * min (Q i j) (Q j i)) :
    (d_coeff i j / 2) * P i j + (entropyLimiterCoeff d_coeff P Q R i j / 2) * R i j ≤
      min (Q i j) (Q j i) := by
  rw [entropyLimiterCoeff_apply]; dsimp only; split_ifs with hgt
  · rw [div_div, mul_comm (R i j) 2, ← div_div, div_mul_cancel₀ _ (by linarith)]; linarith
  · linarith [not_lt.mp hgt]

/-- Entropy-limited Tadmor inequality at $(i, j)$. -/
theorem entropyLimiterCoeff_tadmor {d_coeff P Q R : ι → ι → ℝ} {i j : ι}
    (hnum : d_coeff i j * P i j ≤ 2 * min (Q i j) (Q j i)) :
    (d_coeff i j / 2) * P i j + (entropyLimiterCoeff d_coeff P Q R i j / 2) * R i j ≤ Q i j :=
  (entropyLimiterCoeff_tadmor_min hnum).trans (min_le_left _ _)

/-- Entropy-limited Tadmor inequality at $(j, i)$. -/
theorem entropyLimiterCoeff_tadmor_symm {d_coeff P Q R : ι → ι → ℝ} {i j : ι}
    (hnum : d_coeff i j * P i j ≤ 2 * min (Q i j) (Q j i)) :
    (d_coeff i j / 2) * P i j + (entropyLimiterCoeff d_coeff P Q R i j / 2) * R i j ≤ Q j i :=
  (entropyLimiterCoeff_tadmor_min hnum).trans (min_le_right _ _)

/-- `entropyLimiterCoeff` is `1` when $R_{ij} \le 2\min\{Q_{ij}, Q_{ji}\} - d_{ij} P_{ij}$. -/
theorem entropyLimiterCoeff_eq_one_of_le {d_coeff P Q R : ι → ι → ℝ} {i j : ι}
    (hle : R i j ≤ 2 * min (Q i j) (Q j i) - d_coeff i j * P i j) :
    entropyLimiterCoeff d_coeff P Q R i j = 1 := by
  rw [entropyLimiterCoeff_apply]; exact ite_eq_right_iff.mpr fun hgt ↦ absurd hgt (not_lt.mpr hle)

/-- When $R_{ij} = 0$ and $d_{ij} P_{ij} \le 2\min\{Q_{ij}, Q_{ji}\}$, $\beta_{ij} = 1$. -/
theorem entropyLimiterCoeff_eq_one_of_zero {d_coeff P Q R : ι → ι → ℝ} {i j : ι}
    (hnum : d_coeff i j * P i j ≤ 2 * min (Q i j) (Q j i)) (hR : R i j = 0) :
    entropyLimiterCoeff d_coeff P Q R i j = 1 := entropyLimiterCoeff_eq_one_of_le (by linarith)

/-- Symmetry $P_{ij} = P_{ji}$ for `tadmorEntropyP` when $(h\mathbf{v})_k = h_k \mathbf{v}_k$. -/
theorem tadmorEntropyP_symm (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    {hv v : ι → Euc[d]} {i j : ι} (hhvi : hv i = h i • v i) (hhvj : hv j = h j • v j) :
    tadmorEntropyP g d_coeff c h b hv v i j = tadmorEntropyP g d_coeff c h b hv v j i := by
  rw [tadmorEntropyP_apply, tadmorEntropyP_apply, bathymetryLimiter_symm]
  exact tadmorEntropyP_of_alpha_symm g _ (h i) (h j) (b i) (b j) hhvi hhvj

private lemma swe_tadmor_num_le {g : ℝ} {d_coeff : ι → ι → ℝ} {c : ι → ι → Euc[d]} {h b : ι → ℝ}
    {hv v : ι → Euc[d]} {i j : ι} (hd : d_coeff i j = d_coeff j i) (hhvi : hv i = h i • v i)
    (hhvj : hv j = h j • v j)
    (htad_ij : (d_coeff i j / 2) * tadmorEntropyP g d_coeff c h b hv v i j ≤
      tadmorEntropyQ g d_coeff c h b hv v i j)
    (htad_ji : (d_coeff j i / 2) * tadmorEntropyP g d_coeff c h b hv v j i ≤
      tadmorEntropyQ g d_coeff c h b hv v j i) :
    d_coeff i j * tadmorEntropyP g d_coeff c h b hv v i j ≤ 2 * min
      (tadmorEntropyQ g d_coeff c h b hv v i j) (tadmorEntropyQ g d_coeff c h b hv v j i) := by
  rw [← hd, ← tadmorEntropyP_symm g d_coeff c h b hhvi hhvj] at htad_ji
  linarith [le_min htad_ij htad_ji]

/-- Symmetry of the SWE-instantiated `entropyLimiterCoeff`. -/
theorem swe_entropyLimiterCoeff_symm (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d])
    {i j : ι} (hd : d_coeff i j = d_coeff j i) (hhvi : hv i = h i • v i)
    (hhvj : hv j = h j • v j) (hfh : fStar_h i j = -fStar_h j i)
    (hfhv : fStar_hv i j = -fStar_hv j i) :
    entropyLimiterCoeff d_coeff (tadmorEntropyP g d_coeff c h b hv v)
        (tadmorEntropyQ g d_coeff c h b hv v)
        (tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv) i j =
      entropyLimiterCoeff d_coeff (tadmorEntropyP g d_coeff c h b hv v)
        (tadmorEntropyQ g d_coeff c h b hv v)
        (tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv) j i :=
  entropyLimiterCoeff_symm hd (tadmorEntropyP_symm g d_coeff c h b hhvi hhvj)
    (tadmorEntropyR_symm g d_coeff c h b hv v fStar_h fStar_hv hfh hfhv)

/-- `[0, 1]` bounds for the SWE `entropyLimiterCoeff` under `\eqref{eq-mod-tadmor}`. -/
theorem swe_entropyLimiterCoeff_mem_Icc (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d])
    {i j : ι} (hd : d_coeff i j = d_coeff j i) (hhvi : hv i = h i • v i)
    (hhvj : hv j = h j • v j)
    (htad_ij : (d_coeff i j / 2) * tadmorEntropyP g d_coeff c h b hv v i j ≤
      tadmorEntropyQ g d_coeff c h b hv v i j)
    (htad_ji : (d_coeff j i / 2) * tadmorEntropyP g d_coeff c h b hv v j i ≤
      tadmorEntropyQ g d_coeff c h b hv v j i) :
    entropyLimiterCoeff d_coeff (tadmorEntropyP g d_coeff c h b hv v)
      (tadmorEntropyQ g d_coeff c h b hv v)
      (tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv) i j ∈ Set.Icc 0 1 :=
  entropyLimiterCoeff_mem_Icc (swe_tadmor_num_le hd hhvi hhvj htad_ij htad_ji)

/-- Verification of `\eqref{eq-tadmor-swe}` at $(i, j)$ for the SWE `entropyLimiterCoeff`. -/
theorem swe_entropyLimiterCoeff_tadmor (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d])
    {i j : ι} (hd : d_coeff i j = d_coeff j i) (hhvi : hv i = h i • v i)
    (hhvj : hv j = h j • v j)
    (htad_ij : (d_coeff i j / 2) * tadmorEntropyP g d_coeff c h b hv v i j ≤
      tadmorEntropyQ g d_coeff c h b hv v i j)
    (htad_ji : (d_coeff j i / 2) * tadmorEntropyP g d_coeff c h b hv v j i ≤
      tadmorEntropyQ g d_coeff c h b hv v j i) :
    (d_coeff i j / 2) * tadmorEntropyP g d_coeff c h b hv v i j +
        (entropyLimiterCoeff d_coeff (tadmorEntropyP g d_coeff c h b hv v)
          (tadmorEntropyQ g d_coeff c h b hv v)
          (tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv) i j / 2) *
          tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv i j ≤
      tadmorEntropyQ g d_coeff c h b hv v i j :=
  entropyLimiterCoeff_tadmor (swe_tadmor_num_le hd hhvi hhvj htad_ij htad_ji)

/-- Verification of `\eqref{eq-tadmor-swe}` against $Q_{ji}$ for the SWE `entropyLimiterCoeff`. -/
theorem swe_entropyLimiterCoeff_tadmor_symm (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d])
    {i j : ι} (hd : d_coeff i j = d_coeff j i) (hhvi : hv i = h i • v i)
    (hhvj : hv j = h j • v j)
    (htad_ij : (d_coeff i j / 2) * tadmorEntropyP g d_coeff c h b hv v i j ≤
      tadmorEntropyQ g d_coeff c h b hv v i j)
    (htad_ji : (d_coeff j i / 2) * tadmorEntropyP g d_coeff c h b hv v j i ≤
      tadmorEntropyQ g d_coeff c h b hv v j i) :
    (d_coeff i j / 2) * tadmorEntropyP g d_coeff c h b hv v i j +
        (entropyLimiterCoeff d_coeff (tadmorEntropyP g d_coeff c h b hv v)
          (tadmorEntropyQ g d_coeff c h b hv v)
          (tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv) i j / 2) *
          tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv i j ≤
      tadmorEntropyQ g d_coeff c h b hv v j i :=
  entropyLimiterCoeff_tadmor_symm (swe_tadmor_num_le hd hhvi hhvj htad_ij htad_ji)

/-- Entropy-limited antidiffusive mass flux $f_{ij}^{h,**} = \beta_{ij} f_{ij}^{h,*}$ (`L790`). -/
def entropyLimitedMassFlux (β fStar_h : ι → ι → ℝ) (i j : ι) : ℝ := β i j * fStar_h i j

@[grind =]
theorem entropyLimitedMassFlux_apply (β fStar_h : ι → ι → ℝ) (i j : ι) :
    entropyLimitedMassFlux β fStar_h i j = β i j * fStar_h i j := by
  unfold entropyLimitedMassFlux; rfl

theorem entropyLimitedMassFlux_skew {β fStar_h : ι → ι → ℝ} {i j : ι} (hβ : β i j = β j i)
    (hfh : fStar_h i j = -fStar_h j i) :
    entropyLimitedMassFlux β fStar_h i j = -entropyLimitedMassFlux β fStar_h j i := by
  rw [entropyLimitedMassFlux_apply, entropyLimitedMassFlux_apply, hβ, hfh]; ring

theorem entropyLimitedMassFlux_eq_zero_of_zero {β fStar_h : ι → ι → ℝ} {i j : ι}
    (hfh : fStar_h i j = 0) : entropyLimitedMassFlux β fStar_h i j = 0 := by
  rw [entropyLimitedMassFlux_apply, hfh, mul_zero]

/-- Entropy-limited antidiffusive momentum flux
$\vec{f}_{ij}^{h\mathbf{v},**} = \beta_{ij} \vec{f}_{ij}^{h\mathbf{v},*}$ (`L790`). -/
def entropyLimitedMomFlux (β : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d]) (i j : ι) : Euc[d] :=
  β i j • fStar_hv i j

@[grind =]
theorem entropyLimitedMomFlux_apply (β : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d]) (i j : ι) :
    entropyLimitedMomFlux β fStar_hv i j = β i j • fStar_hv i j := by
  unfold entropyLimitedMomFlux; rfl

theorem entropyLimitedMomFlux_skew {β : ι → ι → ℝ} {fStar_hv : ι → ι → Euc[d]} {i j : ι}
    (hβ : β i j = β j i) (hfhv : fStar_hv i j = -fStar_hv j i) :
    entropyLimitedMomFlux β fStar_hv i j = -entropyLimitedMomFlux β fStar_hv j i := by
  rw [entropyLimitedMomFlux_apply, entropyLimitedMomFlux_apply, hβ, hfhv, smul_neg]

theorem entropyLimitedMomFlux_eq_zero_of_zero {β : ι → ι → ℝ} {fStar_hv : ι → ι → Euc[d]}
    {i j : ι} (hfhv : fStar_hv i j = 0) :
    entropyLimitedMomFlux β fStar_hv i j = 0 := by rw [entropyLimitedMomFlux_apply, hfhv, smul_zero]

/-- Entropy-limited height bar state
$\bar{h}_{ij}^{b,**} = \bar{h}_{ij}^b + \frac{\beta_{ij} f_{ij}^{h,*}}{2 d_{ij}}$ (`L816`). -/
def entropyLimitedHeightBarState (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv : ι → Euc[d]) (β fStar_h : ι → ι → ℝ) (i j : ι) : ℝ :=
  lowOrderHeightBarState d_coeff c h b hv i j + (β i j * fStar_h i j) / (2 * d_coeff i j)

@[grind =]
theorem entropyLimitedHeightBarState_apply (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv : ι → Euc[d]) (β fStar_h : ι → ι → ℝ) (i j : ι) :
    entropyLimitedHeightBarState d_coeff c h b hv β fStar_h i j =
      lowOrderHeightBarState d_coeff c h b hv i j +
        (β i j * fStar_h i j) / (2 * d_coeff i j) := by unfold entropyLimitedHeightBarState; rfl

/-- Convex combination $\bar{h}_{ij}^{b,**} = (1 - \beta_{ij}) \bar{h}_{ij}^b +
\beta_{ij} \bar{h}_{ij}^{b,*}$. -/
theorem entropyLimitedHeightBarState_eq_convexComb (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv : ι → Euc[d]) (β fStar_h : ι → ι → ℝ) (i j : ι) :
    entropyLimitedHeightBarState d_coeff c h b hv β fStar_h i j =
      (1 - β i j) * lowOrderHeightBarState d_coeff c h b hv i j +
        β i j * limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j := by
  rw [entropyLimitedHeightBarState_apply, limitedLowOrderHeightBarState_apply]; ring

/-- Local-bounds admissibility $h_i^{\min} \le \bar{h}_{ij}^{b,**} \le h_i^{\max}$ when
$\beta_{ij} \in [0, 1]$ and $f_{ij}^{h,*}$ is produced by `limitedMassFlux`. -/
theorem entropyLimitedHeightBarState_mem_bounds [DecidableEq ι] (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d])
    (β f_h : ι → ι → ℝ) {i j : ι} (hd : 0 < d_coeff i j) (hj_st : j ∈ (stencil i).erase i)
    (hi_st : i ∈ (stencil j).erase j) (hβ : β i j ∈ Set.Icc 0 1) :
    localHeightMin stencil d_coeff c h b hv i ≤
        entropyLimitedHeightBarState d_coeff c h b hv β
          (limitedMassFlux stencil d_coeff c h b hv f_h) i j ∧
      entropyLimitedHeightBarState d_coeff c h b hv β
          (limitedMassFlux stencil d_coeff c h b hv f_h) i j ≤
        localHeightMax stencil d_coeff c h b hv i := by
  rw [entropyLimitedHeightBarState_eq_convexComb]
  have hlo1 := localHeightMin_le_barState stencil d_coeff c h b hv hj_st
  have hhi1 := barState_le_localHeightMax stencil d_coeff c h b hv hj_st
  have hbd2 := limitedLowOrderHeightBarState_mem_bounds stencil d_coeff c h b hv f_h hd
    hj_st hi_st
  exact ⟨by nlinarith [hβ.1, hβ.2], by nlinarith [hβ.1, hβ.2]⟩

/-- Nonnegativity of `entropyLimitedHeightBarState` when low-order/MCL bar states are `≥ 0`. -/
theorem entropyLimitedHeightBarState_nonneg_of_barNonneg {d_coeff : ι → ι → ℝ}
    {c : ι → ι → Euc[d]} {h b : ι → ℝ} {hv : ι → Euc[d]} {β fStar_h : ι → ι → ℝ} {i j : ι}
    (hβ : β i j ∈ Set.Icc 0 1) (hlo : 0 ≤ lowOrderHeightBarState d_coeff c h b hv i j)
    (hmcl : 0 ≤ limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j) :
    0 ≤ entropyLimitedHeightBarState d_coeff c h b hv β fStar_h i j := by
  rw [entropyLimitedHeightBarState_eq_convexComb]; nlinarith [hβ.1, hβ.2]

/-- Nonnegativity of `entropyLimitedHeightBarState` for `limitedMassFlux` when $h_i \ge 0$. -/
theorem entropyLimitedHeightBarState_nonneg [DecidableEq ι] (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d])
    (β f_h : ι → ι → ℝ) {i j : ι} (hd : 0 < d_coeff i j) (hj_st : j ∈ (stencil i).erase i)
    (hi_st : i ∈ (stencil j).erase j) (hh : 0 ≤ h i)
    (hbar : ∀ k ∈ (stencil i).erase i, 0 ≤ lowOrderHeightBarState d_coeff c h b hv i k)
    (hβ : β i j ∈ Set.Icc 0 1) :
    0 ≤ entropyLimitedHeightBarState d_coeff c h b hv β
      (limitedMassFlux stencil d_coeff c h b hv f_h) i j :=
  (localHeightMin_nonneg stencil d_coeff c h b hv hh hbar).trans
    (entropyLimitedHeightBarState_mem_bounds stencil d_coeff c h b hv β f_h hd hj_st hi_st hβ).1

/-- Bar-state reformulation of the entropy-limited continuity RHS (`L822–823`). -/
theorem entropyLimitedMassRhs_eq_sum_barState [DecidableEq ι] (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d])
    (β fStar_h : ι → ι → ℝ) (i : ι) (hd : ∀ j ∈ (stencil i).erase i, d_coeff i j ≠ 0) :
    lowOrderMassRhs stencil d_coeff c h b hv i +
        ∑ j ∈ (stencil i).erase i, entropyLimitedMassFlux β fStar_h i j =
      ∑ j ∈ (stencil i).erase i, 2 * d_coeff i j *
        (entropyLimitedHeightBarState d_coeff c h b hv β fStar_h i j - h i) := by
  rw [limitedMassRhs_eq_sum_barState stencil d_coeff c h b hv
    (entropyLimitedMassFlux β fStar_h) i hd]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [entropyLimitedHeightBarState_apply, limitedLowOrderHeightBarState_apply,
      entropyLimitedMassFlux_apply]

/-- Entropy-limited momentum bar state (`L817`): $\overline{(h\mathbf{v})}_{ij}^{b,**} =
\overline{(h\mathbf{v})}_{ij}^b + \beta_{ij} \vec{f}_{ij}^{h\mathbf{v},*} / (2 d_{ij})$. -/
def entropyLimitedMomBarState (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (β : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d]) (i j : ι) : Euc[d] :=
  lowOrderMomBarState g d_coeff c h b hv v i j + (1 / (2 * d_coeff i j)) • (β i j • fStar_hv i j)

@[grind =]
theorem entropyLimitedMomBarState_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) (β : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d]) (i j : ι) :
    entropyLimitedMomBarState g d_coeff c h b hv v β fStar_hv i j =
      lowOrderMomBarState g d_coeff c h b hv v i j +
        (1 / (2 * d_coeff i j)) • (β i j • fStar_hv i j) := by
  unfold entropyLimitedMomBarState; rfl

/-- Convex combination $\overline{(h\mathbf{v})}_{ij}^{b,**} = (1 - \beta_{ij})
\overline{(h\mathbf{v})}_{ij}^b + \beta_{ij} \overline{(h\mathbf{v})}_{ij}^{b,*}$. -/
theorem entropyLimitedMomBarState_eq_convexComb (g : ℝ) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d]) (β : ι → ι → ℝ)
    (fStar_hv : ι → ι → Euc[d]) (i j : ι) :
    entropyLimitedMomBarState g d_coeff c h b hv v β fStar_hv i j =
      (1 - β i j) • lowOrderMomBarState g d_coeff c h b hv v i j +
        β i j • limitedMomBarState g d_coeff c h b hv v fStar_hv i j := by
  rw [entropyLimitedMomBarState_apply, limitedMomBarState_apply, smul_add, smul_smul, smul_smul,
    mul_comm (β i j) (1 / (2 * d_coeff i j))]; module

/-- Velocity-bounds preservation for `entropyLimitedMomBarState` (`L771`, `L747`, `L817`). -/
theorem entropyLimitedMomBarState_mem_velBounds [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d])
    (β fStar_h : ι → ι → ℝ) (f_hv : ι → ι → Euc[d]) {i j : ι} (hd : 0 < d_coeff i j)
    (hj_st : j ∈ (stencil i).erase i) (hi_st : i ∈ (stencil j).erase j)
    (hhb_lo : 0 < lowOrderHeightBarState d_coeff c h b hv i j)
    (hhbi : 0 ≤ limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j)
    (hhbj : 0 ≤ limitedLowOrderHeightBarState d_coeff c h b hv fStar_h j i)
    (hβ : β i j ∈ Set.Icc 0 1) (k : Fin d) :
    entropyLimitedHeightBarState d_coeff c h b hv β fStar_h i j *
        (localVelMin g stencil d_coeff c h b hv v i).ofLp k ≤
      (entropyLimitedMomBarState g d_coeff c h b hv v β
        (limitedMomFlux g d_coeff c h b hv v (localVelMin g stencil d_coeff c h b hv v)
          (localVelMax g stencil d_coeff c h b hv v) fStar_h f_hv) i j).ofLp k ∧
    (entropyLimitedMomBarState g d_coeff c h b hv v β
        (limitedMomFlux g d_coeff c h b hv v (localVelMin g stencil d_coeff c h b hv v)
          (localVelMax g stencil d_coeff c h b hv v) fStar_h f_hv) i j).ofLp k ≤
      entropyLimitedHeightBarState d_coeff c h b hv β fStar_h i j *
        (localVelMax g stencil d_coeff c h b hv v i).ofLp k := by
  have hlo := lowOrderMomBarState_mem_velBounds g stencil d_coeff c h b hv v hj_st hhb_lo k
  have hmcl := limitedMomBarState_mem_velBounds g stencil d_coeff c h b hv v fStar_h f_hv hd
    hj_st hi_st hhbi hhbj k
  rw [entropyLimitedHeightBarState_eq_convexComb, entropyLimitedMomBarState_eq_convexComb,
    PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  exact ⟨by nlinarith [hβ.1, hβ.2, hlo.1, hmcl.1], by nlinarith [hβ.1, hβ.2, hlo.2, hmcl.2]⟩

/-- Bar-state reformulation of the entropy-limited momentum RHS (`L824–825`). -/
theorem entropyLimitedMomRhs_eq_sum_barState [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv v : ι → Euc[d])
    (β : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d]) (i : ι)
    (hd : ∀ j ∈ (stencil i).erase i, d_coeff i j ≠ 0) :
    lowOrderMomRhs g stencil d_coeff c h b hv v i +
        ∑ j ∈ (stencil i).erase i, entropyLimitedMomFlux β fStar_hv i j =
      ∑ j ∈ (stencil i).erase i, (2 * d_coeff i j) •
        (entropyLimitedMomBarState g d_coeff c h b hv v β fStar_hv i j - hv i) := by
  rw [limitedMomRhs_eq_sum_barState g stencil d_coeff c h b hv v
    (entropyLimitedMomFlux β fStar_hv) i hd]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [entropyLimitedMomBarState_apply, limitedMomBarState_apply, entropyLimitedMomFlux_apply]

end EntropyLimiterDefs

/-! ### 2. Flat-Bottom Reduction (`L833–834`) -/

section FlatBottomReduction

variable {ι : Type*} {d : ℕ}

/-- **Flat-bottom reduction (`L833–834`)**: when $b \equiv b_0$ is constant, `bathymetryLimiter`,
`tadmorEntropy{P,Q,R}`, and `entropyLimiterCoeff` reduce to flat-bottom ($b \equiv 0$) forms. -/
theorem flatBottom_entropyLimiter_eq (g b₀ : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    {h b : ι → ℝ} (hb : ∀ k, b k = b₀) (hv v : ι → Euc[d]) (fStar_h : ι → ι → ℝ)
    (fStar_hv : ι → ι → Euc[d]) (i j : ι) :
    bathymetryLimiter d_coeff c h b hv i j = 1 ∧
    tadmorEntropyP g d_coeff c h b hv v i j =
      ((sweEntropyVar g (h i) 0 (v i)).1 - (sweEntropyVar g (h j) 0 (v j)).1) * (h j - h i) +
        ⟪(sweEntropyVar g (h i) 0 (v i)).2 - (sweEntropyVar g (h j) 0 (v j)).2, hv j - hv i⟫ ∧
    tadmorEntropyQ g d_coeff c h b hv v i j =
      ⟪sweEntropyPotential g (h j) (v j) - sweEntropyPotential g (h i) (v i), c i j⟫ +
        1 / 2 *
          (((sweEntropyVar g (h i) 0 (v i)).1 - (sweEntropyVar g (h j) 0 (v j)).1) *
              ((sweFlux g (h j, hv j) (c i j)).1 + (sweFlux g (h i, hv i) (c i j)).1) +
            ⟪(sweEntropyVar g (h i) 0 (v i)).2 - (sweEntropyVar g (h j) 0 (v j)).2,
              (sweFlux g (h j, hv j) (c i j)).2 + (sweFlux g (h i, hv i) (c i j)).2⟫) ∧
    tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv i j =
      ((sweEntropyVar g (h i) 0 (v i)).1 - (sweEntropyVar g (h j) 0 (v j)).1) * fStar_h i j +
        ⟪(sweEntropyVar g (h i) 0 (v i)).2 - (sweEntropyVar g (h j) 0 (v j)).2,
          fStar_hv i j⟫ := by
  have hbij : b i = b j := by rw [hb i, hb j]
  have hα := bathymetryLimiter_eq_one_of_eq d_coeff c h b hv hbij
  refine ⟨hα, ?_, ?_, ?_⟩
  · rw [tadmorEntropyP_apply, tadmorEntropyP_of_alpha_apply, hα, hbij]
    simp only [sub_self, mul_zero, zero_div, zero_smul, add_zero, sweEntropyVar_apply]; ring
  · rw [tadmorEntropyQ_apply, tadmorEntropyQ_of_alpha_apply, hα, hbij]
    simp only [sub_self, mul_zero, add_zero, sweFlux_apply, sweMassFlux_apply, inner_add_left]
  · rw [tadmorEntropyR_apply, hα, hbij]
    simp only [sub_self, mul_zero, add_zero, sweEntropyVar_apply]; ring

/-- On flat topography ($b \equiv b_0$), `tadmorEntropyP`, `tadmorEntropyQ`, `tadmorEntropyR`,
and `entropyLimiterCoeff` coincide with their `b ≡ 0` evaluations. -/
theorem flatBottom_entropyLimiterCoeff_eq_zero (g b₀ : ℝ) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) {h b : ι → ℝ} (hb : ∀ k, b k = b₀) (hv v : ι → Euc[d])
    (fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d]) (i j : ι) :
    tadmorEntropyP g d_coeff c h b hv v i j =
        tadmorEntropyP g d_coeff c h (fun _ ↦ 0) hv v i j ∧
    tadmorEntropyQ g d_coeff c h b hv v i j =
        tadmorEntropyQ g d_coeff c h (fun _ ↦ 0) hv v i j ∧
    tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv i j =
        tadmorEntropyR g d_coeff c h (fun _ ↦ 0) hv v fStar_h fStar_hv i j ∧
    entropyLimiterCoeff d_coeff
        (tadmorEntropyP g d_coeff c h b hv v) (tadmorEntropyQ g d_coeff c h b hv v)
        (tadmorEntropyR g d_coeff c h b hv v fStar_h fStar_hv) i j =
      entropyLimiterCoeff d_coeff (tadmorEntropyP g d_coeff c h (fun _ ↦ 0) hv v)
        (tadmorEntropyQ g d_coeff c h (fun _ ↦ 0) hv v)
        (tadmorEntropyR g d_coeff c h (fun _ ↦ 0) hv v fStar_h fStar_hv) i j := by
  have hF := flatBottom_entropyLimiter_eq g b₀ d_coeff c (h := h) hb hv v fStar_h fStar_hv
  have hZ := flatBottom_entropyLimiter_eq g 0 d_coeff c (h := h) (b := fun _ ↦ 0)
    (fun _ ↦ rfl) hv v fStar_h fStar_hv
  have hP := fun a b' ↦ (hF a b').2.1.trans (hZ a b').2.1.symm
  have hQ := fun a b' ↦ (hF a b').2.2.1.trans (hZ a b').2.2.1.symm
  have hR := fun a b' ↦ (hF a b').2.2.2.trans (hZ a b').2.2.2.symm
  exact ⟨hP i j, hQ i j, hR i j, by simp only [entropyLimiterCoeff_apply, hP, hQ, hR]⟩

/-- **Flat-bottom reduction (`L833–834`)**: on flat topography ($b \equiv b_0$), the
entropy-limited bar states and RHSs reduce to `mclBarState` and `afcRhs`. -/
theorem flatBottom_entropyLimited_eq_afc [DecidableEq ι] (g b₀ : ℝ) (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) {h b : ι → ℝ} (hb : ∀ k, b k = b₀)
    (hv v : ι → Euc[d]) (β fStar_h : ι → ι → ℝ) (fStar_hv : ι → ι → Euc[d]) (i j : ι) :
    entropyLimitedHeightBarState d_coeff c h b hv β fStar_h i j =
      (mclBarState d_coeff (sweFlux g) c (fun a b' ↦
        (entropyLimitedMassFlux β fStar_h a b', entropyLimitedMomFlux β fStar_hv a b'))
        (fun k ↦ (h k, hv k)) i j).1 ∧
    entropyLimitedMomBarState g d_coeff c h b hv v β fStar_hv i j =
      (mclBarState d_coeff (sweFlux g) c (fun a b' ↦
        (entropyLimitedMassFlux β fStar_h a b', entropyLimitedMomFlux β fStar_hv a b'))
        (fun k ↦ (h k, hv k)) i j).2 ∧
    (lowOrderMassRhs stencil d_coeff c h b hv i +
        ∑ j ∈ (stencil i).erase i, entropyLimitedMassFlux β fStar_h i j,
      lowOrderMomRhs g stencil d_coeff c h b hv v i +
        ∑ j ∈ (stencil i).erase i, entropyLimitedMomFlux β fStar_hv i j) =
      afcRhs stencil d_coeff (sweFlux g) c (fun a b' ↦
        (entropyLimitedMassFlux β fStar_h a b', entropyLimitedMomFlux β fStar_hv a b'))
        (fun k ↦ (h k, hv k)) i := by
  have hlow := lowOrder_flat_eq_afc g stencil d_coeff c (h := h) (b := b) hv v
    (fun k l ↦ by rw [hb k, hb l]) i j
  refine ⟨?_, ?_, ?_⟩
  · rw [entropyLimitedHeightBarState_apply, hlow.1, alfHeightBarState_eq_alfBarState_fst g,
      mclBarState_apply, Prod.fst_add, Prod.smul_fst, smul_eq_mul, entropyLimitedMassFlux_apply]
    ring
  · rw [entropyLimitedMomBarState_apply, hlow.2.1, alfMomBarState_eq_alfBarState_snd,
      mclBarState_apply, Prod.snd_add, Prod.smul_snd, entropyLimitedMomFlux_apply]
  · have hr := hlow.2.2; rw [afcRhs_apply] at hr; rw [afcRhs_apply]
    have hf := congrArg Prod.fst hr; have hs := congrArg Prod.snd hr
    simp only [Pi.zero_apply, add_zero, Prod.fst_sum, Prod.snd_sum] at hf hs
    exact Prod.ext (by rw [Prod.fst_sum, hf, ← Finset.sum_add_distrib]; rfl)
      (by rw [Prod.snd_sum, hs, ← Finset.sum_add_distrib]; rfl)

end FlatBottomReduction

end Papers.arxiv_2207_07261

end
