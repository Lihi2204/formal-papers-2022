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
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Monolithic Convex Limiting: Raw Fluxes, Sequential Height Limiting, and Velocity Bar States

Formalizes the first half of Section 3.3 (`L693–742`) of `arXiv:2207.07261v1` (`iccfd11-3003.tex`)
under standard Lean axioms:
1. Raw antidiffusive fluxes (`rawMassFlux`, `rawMomFlux`), target recovery, and lake-at-rest
   vanishing (`L698–708`).
2. Sequential height MCL (`localHeightMin`, `localHeightMax`, `limitedMassFlux`,
   `limitedHeightBarState`, `limitedLowOrderHeightBarState`) and forward-Euler positivity
   (`L716–733`).
3. Velocity bar states (`velocityBarState`, `L737`).

Momentum MCL and Erratum 1 counterexamples live in `MomentumLimiting.lean` and
`MonolithicLimitingErrata.lean`.

## Source correspondence

- `iccfd11-3003.tex`, Section 3.3 (`L693–742`).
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

/-! ### 1. Raw Antidiffusive Fluxes (`L707–708`) and Target Recovery (`L698–703`) -/

section RawAntidiffusiveFluxes

variable {ι : Type*} {d : ℕ}

/-- Raw antidiffusive mass flux (`L707`). -/
def rawMassFlux (m d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b hdot : ι → ℝ)
    (hv : ι → Euc[d]) (i j : ι) : ℝ :=
  m i j * (hdot i - hdot j) +
    d_coeff i j * (h i - h j + bathymetryLimiter d_coeff c h b hv i j * (b i - b j))

@[grind =]
theorem rawMassFlux_apply (m d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b hdot : ι → ℝ)
    (hv : ι → Euc[d]) (i j : ι) : rawMassFlux m d_coeff c h b hdot hv i j =
      m i j * (hdot i - hdot j) + d_coeff i j *
        (h i - h j + bathymetryLimiter d_coeff c h b hv i j * (b i - b j)) := by
  unfold rawMassFlux; rfl

/-- Raw antidiffusive momentum flux (`L708`). -/
def rawMomFlux (m d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v hvdot : ι → Euc[d]) (i j : ι) : Euc[d] :=
  m i j • (hvdot i - hvdot j) + d_coeff i j • (hv i - hv j +
    ((bathymetryLimiter d_coeff c h b hv i j * (b i - b j)) / 2) • (v i + v j))

@[grind =]
theorem rawMomFlux_apply (m d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v hvdot : ι → Euc[d]) (i j : ι) : rawMomFlux m d_coeff c h b hv v hvdot i j =
      m i j • (hvdot i - hvdot j) + d_coeff i j • (hv i - hv j +
        ((bathymetryLimiter d_coeff c h b hv i j * (b i - b j)) / 2) • (v i + v j)) := by
  unfold rawMomFlux; rfl

/-- Skew-symmetry of `rawMassFlux`: $f_{ij}^h = -f_{ji}^h$. -/
theorem rawMassFlux_skew {m d_coeff : ι → ι → ℝ} (hm : ∀ i j, m i j = m j i)
    (hd : ∀ i j, d_coeff i j = d_coeff j i) (c : ι → ι → Euc[d]) (h b hdot : ι → ℝ)
    (hv : ι → Euc[d]) (i j : ι) :
    rawMassFlux m d_coeff c h b hdot hv i j = -rawMassFlux m d_coeff c h b hdot hv j i := by
  rw [rawMassFlux_apply, rawMassFlux_apply, hm i j, hd i j, bathymetryLimiter_symm]; ring

/-- Skew-symmetry of `rawMomFlux`: $\vec{f}_{ij}^{h\mathbf{v}} = -\vec{f}_{ji}^{h\mathbf{v}}$. -/
theorem rawMomFlux_skew {m d_coeff : ι → ι → ℝ} (hm : ∀ i j, m i j = m j i)
    (hd : ∀ i j, d_coeff i j = d_coeff j i) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v hvdot : ι → Euc[d]) (i j : ι) :
    rawMomFlux m d_coeff c h b hv v hvdot i j = -rawMomFlux m d_coeff c h b hv v hvdot j i := by
  rw [rawMomFlux_apply, rawMomFlux_apply, hm i j, hd i j, bathymetryLimiter_symm,
    show ((bathymetryLimiter d_coeff c h b hv j i * (b i - b j)) / 2) • (v i + v j) =
      -(((bathymetryLimiter d_coeff c h b hv j i * (b j - b i)) / 2) • (v j + v i)) by
      rw [add_comm (v i) (v j), ← neg_smul]; congr 1; ring]
  module

private lemma sum_mass_time_diff [DecidableEq ι] (stencil : ι → Finset ι) (m : ι → ι → ℝ)
    (mLump hdot : ι → ℝ) (i : ι) (hi : i ∈ stencil i)
    (hmLump : mLump i = ∑ j ∈ stencil i, m i j) :
    ∑ j ∈ (stencil i).erase i, m i j * (hdot i - hdot j) =
      mLump i * hdot i - ∑ j ∈ stencil i, m i j * hdot j := by
  rw [← zero_add (∑ j ∈ (stencil i).erase i, _), ← show m i i * (hdot i - hdot i) = 0 by ring,
    Finset.add_sum_erase (stencil i) (fun j ↦ m i j * (hdot i - hdot j)) hi]
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmLump]

private lemma sum_mom_time_diff [DecidableEq ι] (stencil : ι → Finset ι) (m : ι → ι → ℝ)
    (mLump : ι → ℝ) (hvdot : ι → Euc[d]) (i : ι) (hi : i ∈ stencil i)
    (hmLump : mLump i = ∑ j ∈ stencil i, m i j) :
    ∑ j ∈ (stencil i).erase i, m i j • (hvdot i - hvdot j) =
      mLump i • hvdot i - ∑ j ∈ stencil i, m i j • hvdot j := by
  rw [← zero_add (∑ j ∈ (stencil i).erase i, _), ← show m i i • (hvdot i - hvdot i) = 0 by module,
    Finset.add_sum_erase (stencil i) (fun j ↦ m i j • (hvdot i - hvdot j)) hi]
  simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hmLump]

/-- Sum identity relating `lowOrderMassRhs` plus `rawMassFlux` to `sweTargetMassRhs`
(`L698–701`). -/
theorem lowOrderMassRhs_add_sum_rawMassFlux [DecidableEq ι] (stencil : ι → Finset ι)
    (m d_coeff : ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d]) (h b hdot : ι → ℝ)
    (hv : ι → Euc[d]) (i : ι) (hi : i ∈ stencil i)
    (hmLump : mLump i = ∑ j ∈ stencil i, m i j) :
    lowOrderMassRhs stencil d_coeff c h b hv i +
        ∑ j ∈ (stencil i).erase i, rawMassFlux m d_coeff c h b hdot hv i j =
      sweTargetMassRhs stencil c hv i + mLump i * hdot i - ∑ j ∈ stencil i, m i j * hdot j := by
  rw [lowOrderMassRhs_apply, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun j _ ↦ show
      (d_coeff i j * (h j - h i + bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) -
        ⟪hv j - hv i, c i j⟫) + rawMassFlux m d_coeff c h b hdot hv i j =
      m i j * (hdot i - hdot j) + (-⟪hv j - hv i, c i j⟫) by rw [rawMassFlux_apply]; ring,
    Finset.sum_add_distrib, sum_mass_time_diff stencil m mLump hdot i hi hmLump,
    sweTargetMassRhs_apply, Finset.sum_neg_distrib]
  ring

/-- Target continuity recovery (`L700`) in low-order RHS form. -/
theorem recoverTargetMass_lowOrder_of_rawMassFlux [DecidableEq ι] (stencil : ι → Finset ι)
    (m d_coeff : ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d]) (h b hdot : ι → ℝ)
    (hv : ι → Euc[d]) (i : ι) (hi : i ∈ stencil i)
    (hmLump : mLump i = ∑ j ∈ stencil i, m i j) :
    mLump i * hdot i = lowOrderMassRhs stencil d_coeff c h b hv i +
        ∑ j ∈ (stencil i).erase i, rawMassFlux m d_coeff c h b hdot hv i j ↔
      ∑ j ∈ stencil i, m i j * hdot j = sweTargetMassRhs stencil c hv i := by
  rw [lowOrderMassRhs_add_sum_rawMassFlux stencil m d_coeff mLump c h b hdot hv i hi hmLump]
  constructor <;> intro heq <;> linarith

/-- Target continuity recovery in bar-state form (`L700`). -/
theorem recoverTargetMass_of_rawMassFlux [DecidableEq ι] (stencil : ι → Finset ι)
    (m d_coeff : ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d]) (h b hdot : ι → ℝ)
    (hv : ι → Euc[d]) (i : ι) (hi : i ∈ stencil i)
    (hmLump : mLump i = ∑ j ∈ stencil i, m i j)
    (hd : ∀ j ∈ (stencil i).erase i, d_coeff i j ≠ 0) :
    mLump i * hdot i = ∑ j ∈ (stencil i).erase i,
        (2 * d_coeff i j * (lowOrderHeightBarState d_coeff c h b hv i j - h i) +
          rawMassFlux m d_coeff c h b hdot hv i j) ↔
      ∑ j ∈ stencil i, m i j * hdot j = sweTargetMassRhs stencil c hv i := by
  rw [Finset.sum_add_distrib, ← lowOrderMassRhs_eq_sum_barState stencil d_coeff c h b hv i hd]
  exact recoverTargetMass_lowOrder_of_rawMassFlux stencil m d_coeff mLump c h b hdot hv i hi
    hmLump

/-- Sum identity relating `lowOrderMomRhs` plus `rawMomFlux` to `sweTargetMomRhs` when
$\alpha_{ij}^b = 1$ on all edges (`L698–703`). -/
theorem lowOrderMomRhs_add_sum_rawMomFlux [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (m d_coeff : ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v hvdot : ι → Euc[d]) (i : ι) (hi : i ∈ stencil i)
    (hmLump : mLump i = ∑ j ∈ stencil i, m i j)
    (halpha : ∀ j ∈ (stencil i).erase i, bathymetryLimiter d_coeff c h b hv i j = 1) :
    lowOrderMomRhs g stencil d_coeff c h b hv v i +
        ∑ j ∈ (stencil i).erase i, rawMomFlux m d_coeff c h b hv v hvdot i j =
      sweTargetMomRhs g stencil c h b hv i + mLump i • hvdot i -
        ∑ j ∈ stencil i, m i j • hvdot j := by
  rw [lowOrderMomRhs_apply, ← Finset.sum_add_distrib]
  have hterm : ∀ j ∈ (stencil i).erase i,
      (d_coeff i j • (hv j - hv i +
            ((bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) / 2) • (v i + v j)) -
          (sweMomFlux g (h j) (hv j) (c i j) - sweMomFlux g (h i) (hv i) (c i j)) -
          (g * ((h i + h j) / 2) * bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) •
            c i j) + rawMomFlux m d_coeff c h b hv v hvdot i j =
        m i j • (hvdot i - hvdot j) -
          (sweMomFlux g (h j) (hv j) (c i j) - sweMomFlux g (h i) (hv i) (c i j) +
            (g * ((h i + h j) / 2 * (b j - b i))) • c i j) := fun j hj ↦ by
    rw [rawMomFlux_apply, halpha j hj, one_mul, one_mul, mul_one]
    have hdm : d_coeff i j • (hv j - hv i + ((b j - b i) / 2) • (v i + v j)) +
        d_coeff i j • (hv i - hv j + ((b i - b j) / 2) • (v i + v j)) = 0 := by
      rw [← smul_add, show (hv j - hv i + ((b j - b i) / 2) • (v i + v j)) +
          (hv i - hv j + ((b i - b j) / 2) • (v i + v j)) = 0 by
        rw [show (b j - b i) / 2 = -((b i - b j) / 2) by ring, neg_smul]; module, smul_zero]
    rw [show g * ((h i + h j) / 2) * (b j - b i) = g * ((h i + h j) / 2 * (b j - b i)) by ring,
      ← zero_add (m i j • (hvdot i - hvdot j) - _), ← hdm]
    module
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    sum_mom_time_diff stencil m mLump hvdot i hi hmLump, sweTargetMomRhs_apply]
  module

/-- Target momentum recovery (`L702`) in bar-state form when $\alpha_{ij}^b = 1$ and
$d_{ij} \neq 0$. -/
theorem recoverTargetMom_of_rawMomFlux [DecidableEq ι] (g : ℝ) (stencil : ι → Finset ι)
    (m d_coeff : ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v hvdot : ι → Euc[d]) (i : ι) (hi : i ∈ stencil i)
    (hmLump : mLump i = ∑ j ∈ stencil i, m i j)
    (halpha : ∀ j ∈ (stencil i).erase i, bathymetryLimiter d_coeff c h b hv i j = 1)
    (hd : ∀ j ∈ (stencil i).erase i, d_coeff i j ≠ 0) :
    mLump i • hvdot i = ∑ j ∈ (stencil i).erase i,
        ((2 * d_coeff i j) • (lowOrderMomBarState g d_coeff c h b hv v i j - hv i) +
          rawMomFlux m d_coeff c h b hv v hvdot i j) ↔
      ∑ j ∈ stencil i, m i j • hvdot j = sweTargetMomRhs g stencil c h b hv i := by
  rw [Finset.sum_add_distrib, ← lowOrderMomRhs_eq_sum_barState g stencil d_coeff c h b hv v i hd,
    lowOrderMomRhs_add_sum_rawMomFlux g stencil m d_coeff mLump c h b hv v hvdot i hi hmLump
      halpha]
  constructor <;> intro heq
  · have h0 : sweTargetMomRhs g stencil c h b hv i - ∑ j ∈ stencil i, m i j • hvdot j = 0 := by
      rw [show sweTargetMomRhs g stencil c h b hv i - ∑ j ∈ stencil i, m i j • hvdot j =
        (sweTargetMomRhs g stencil c h b hv i + mLump i • hvdot i -
          ∑ j ∈ stencil i, m i j • hvdot j) - mLump i • hvdot i by module, ← heq, sub_self]
    exact (sub_eq_zero.mp h0).symm
  · rw [heq]; module

/-- Under `IsDiscreteLakeAtRest` and $\dot{h} \equiv 0$, `rawMassFlux` vanishes on stencil
edges. -/
theorem rawMassFlux_eq_zero_of_isDiscreteLakeAtRest [DecidableEq ι] {stencil : ι → Finset ι}
    (m d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) {h b hdot : ι → ℝ} {hv v : ι → Euc[d]}
    (hLAR : IsDiscreteLakeAtRest stencil h b hv v) (hhdot : ∀ k, hdot k = 0)
    {i j : ι} (hj : j ∈ (stencil i).erase i) :
    rawMassFlux m d_coeff c h b hdot hv i j = 0 := by
  rcases isDiscreteLakeAtRest_iff.mp hLAR with ⟨hh, hhv, _, hwb⟩
  rw [rawMassFlux_apply, hhdot i, hhdot j, sub_zero, mul_zero, zero_add]
  rcases hwb i j hj with ⟨hi0, hj0⟩ | hH
  · have hmul := (bathymetryLimiter_mul_eq_zero_of_dry d_coeff c b (hhv i) (hhv j) hi0 hj0).1
    rw [hi0, hj0, sub_self, show bathymetryLimiter d_coeff c h b hv i j * (b i - b j) =
      -(bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) by ring, hmul]; simp
  · rw [bathymetryLimiter_eq_one_of_const_surface d_coeff c (hh i) (hh j) (hhv i) (hhv j) hH,
      one_mul, show h i - h j + (b i - b j) = 0 by linarith, mul_zero]

/-- Under `IsDiscreteLakeAtRest` and $\dot{(h\mathbf{v})} \equiv 0$, `rawMomFlux` vanishes. -/
theorem rawMomFlux_eq_zero_of_isDiscreteLakeAtRest [DecidableEq ι] {stencil : ι → Finset ι}
    (m d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) {h b : ι → ℝ} {hv v hvdot : ι → Euc[d]}
    (hLAR : IsDiscreteLakeAtRest stencil h b hv v) (hhvdot : ∀ k, hvdot k = 0) (i j : ι) :
    rawMomFlux m d_coeff c h b hv v hvdot i j = 0 := by
  rcases isDiscreteLakeAtRest_iff.mp hLAR with ⟨_, hhv, hv0, _⟩
  simp [rawMomFlux_apply, hhvdot, hhv, hv0]

end RawAntidiffusiveFluxes

/-! ### 2. Sequential Height MCL (`L716–733`) -/

section HeightMCL

variable {ι : Type*} {d : ℕ}

/-- Local lower bound $h_i^{\min}$ (`L717`), defaulting to $h_i$ when the stencil is empty. -/
def localHeightMin [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (i : ι) : ℝ :=
  if hne : ((stencil i).erase i).Nonempty then
    ((stencil i).erase i).inf' hne (lowOrderHeightBarState d_coeff c h b hv i)
  else h i

@[grind =]
theorem localHeightMin_apply [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (i : ι) :
    localHeightMin stencil d_coeff c h b hv i = if hne : ((stencil i).erase i).Nonempty then
      ((stencil i).erase i).inf' hne (lowOrderHeightBarState d_coeff c h b hv i) else h i
  := by unfold localHeightMin; rfl

/-- Local upper bound $h_i^{\max}$ (`L718`), defaulting to $h_i$ when the stencil is empty. -/
def localHeightMax [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (i : ι) : ℝ :=
  if hne : ((stencil i).erase i).Nonempty then
    ((stencil i).erase i).sup' hne (lowOrderHeightBarState d_coeff c h b hv i)
  else h i

@[grind =]
theorem localHeightMax_apply [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (i : ι) :
    localHeightMax stencil d_coeff c h b hv i = if hne : ((stencil i).erase i).Nonempty then
      ((stencil i).erase i).sup' hne (lowOrderHeightBarState d_coeff c h b hv i) else h i
  := by unfold localHeightMax; rfl

/-- Every neighbor bar state $\bar{h}_{ij}^b$ bounds $h_i^{\min}$ from above. -/
theorem localHeightMin_le_barState [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) {i j : ι}
    (hj : j ∈ (stencil i).erase i) :
    localHeightMin stencil d_coeff c h b hv i ≤ lowOrderHeightBarState d_coeff c h b hv i j := by
  rw [localHeightMin_apply]; split_ifs with hne
  exacts [Finset.inf'_le _ hj, absurd ⟨j, hj⟩ hne]

/-- Every neighbor bar state $\bar{h}_{ij}^b$ bounds $h_i^{\max}$ from below. -/
theorem barState_le_localHeightMax [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) {i j : ι}
    (hj : j ∈ (stencil i).erase i) :
    lowOrderHeightBarState d_coeff c h b hv i j ≤ localHeightMax stencil d_coeff c h b hv i := by
  rw [localHeightMax_apply]; split_ifs with hne
  exacts [Finset.le_sup' _ hj, absurd ⟨j, hj⟩ hne]

/-- Nonnegativity of `localHeightMin` when $0 \le h_i$ and $0 \le \bar{h}_{ij}^b$. -/
theorem localHeightMin_nonneg [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) {i : ι} (hh : 0 ≤ h i)
    (hbar : ∀ j ∈ (stencil i).erase i, 0 ≤ lowOrderHeightBarState d_coeff c h b hv i j) :
    0 ≤ localHeightMin stencil d_coeff c h b hv i := by
  rw [localHeightMin_apply]; split_ifs; exacts [Finset.le_inf' _ _ hbar, hh]

/-- Flux-corrected continuity flux $f_{ij}^{h,*}$ (`\label{eq-mcl-H}`, `L723–728`). -/
def limitedMassFlux [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (f_h : ι → ι → ℝ) (i j : ι) : ℝ :=
  if 0 ≤ f_h i j then min (f_h i j) (2 * d_coeff i j * min
    (localHeightMax stencil d_coeff c h b hv i - lowOrderHeightBarState d_coeff c h b hv i j)
    (lowOrderHeightBarState d_coeff c h b hv j i - localHeightMin stencil d_coeff c h b hv j))
  else max (f_h i j) (2 * d_coeff i j * max
    (localHeightMin stencil d_coeff c h b hv i - lowOrderHeightBarState d_coeff c h b hv i j)
    (lowOrderHeightBarState d_coeff c h b hv j i - localHeightMax stencil d_coeff c h b hv j))

@[grind =]
theorem limitedMassFlux_apply [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (f_h : ι → ι → ℝ) (i j : ι) :
    limitedMassFlux stencil d_coeff c h b hv f_h i j =
      if 0 ≤ f_h i j then min (f_h i j) (2 * d_coeff i j * min
        (localHeightMax stencil d_coeff c h b hv i - lowOrderHeightBarState d_coeff c h b hv i j)
        (lowOrderHeightBarState d_coeff c h b hv j i - localHeightMin stencil d_coeff c h b hv j))
      else max (f_h i j) (2 * d_coeff i j * max
        (localHeightMin stencil d_coeff c h b hv i - lowOrderHeightBarState d_coeff c h b hv i j)
        (lowOrderHeightBarState d_coeff c h b hv j i -
          localHeightMax stencil d_coeff c h b hv j)) := by unfold limitedMassFlux; rfl

/-- `limitedMassFlux` vanishes when `f_h i j = 0`, `0 ≤ d_coeff i j`, and `(i, j)` is an
undirected edge. -/
theorem limitedMassFlux_eq_zero_of_zero [DecidableEq ι] (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d])
    (f_h : ι → ι → ℝ) {i j : ι} (hd_nn : 0 ≤ d_coeff i j)
    (hj_st : j ∈ (stencil i).erase i) (hi_st : i ∈ (stencil j).erase j) (hf0 : f_h i j = 0) :
    limitedMassFlux stencil d_coeff c h b hv f_h i j = 0 := by
  have hpos := mul_nonneg (show 0 ≤ 2 * d_coeff i j by linarith) (le_min
    (sub_nonneg.mpr (barState_le_localHeightMax stencil d_coeff c h b hv hj_st))
    (sub_nonneg.mpr (localHeightMin_le_barState stencil d_coeff c h b hv hi_st)))
  rw [limitedMassFlux_apply, hf0, ite_eq_left_iff.mpr (fun hn ↦ absurd le_rfl hn),
    min_eq_left hpos]

/-- Skew-symmetry of `limitedMassFlux`: $f_{ij}^{h,*} = -f_{ji}^{h,*}$. -/
theorem limitedMassFlux_skew [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (f_h : ι → ι → ℝ) {i j : ι}
    (hf_skew : f_h i j = -f_h j i) (hd_symm : d_coeff i j = d_coeff j i)
    (hd_nn : 0 ≤ d_coeff i j) (hj_st : j ∈ (stencil i).erase i)
    (hi_st : i ∈ (stencil j).erase j) :
    limitedMassFlux stencil d_coeff c h b hv f_h i j =
      -limitedMassFlux stencil d_coeff c h b hv f_h j i := by
  have hsk := scalarMcl_skew hd_nn
    (sub_nonneg.mpr (barState_le_localHeightMax stencil d_coeff c h b hv hj_st))
    (sub_nonneg.mpr (localHeightMin_le_barState stencil d_coeff c h b hv hi_st))
    (sub_nonpos.mpr (localHeightMin_le_barState stencil d_coeff c h b hv hj_st))
    (sub_nonpos.mpr (barState_le_localHeightMax stencil d_coeff c h b hv hi_st)) (fVal := f_h i j)
  rw [scalarMcl, scalarMcl] at hsk
  rw [limitedMassFlux_apply, limitedMassFlux_apply, ← hd_symm]
  convert hsk using 2; rw [show -f_h i j = f_h j i by linarith]; simp only [neg_sub]

/-- Algebraic bounds satisfied by `limitedMassFlux`. -/
theorem limitedMassFlux_bounds [DecidableEq ι] (stencil : ι → Finset ι) (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (f_h : ι → ι → ℝ) {i j : ι}
    (hd_nn : 0 ≤ d_coeff i j) (hj_st : j ∈ (stencil i).erase i)
    (hi_st : i ∈ (stencil j).erase j) :
    2 * d_coeff i j * (localHeightMin stencil d_coeff c h b hv i -
        lowOrderHeightBarState d_coeff c h b hv i j) ≤
      limitedMassFlux stencil d_coeff c h b hv f_h i j ∧
    limitedMassFlux stencil d_coeff c h b hv f_h i j ≤
      2 * d_coeff i j * (localHeightMax stencil d_coeff c h b hv i -
        lowOrderHeightBarState d_coeff c h b hv i j) ∧
    2 * d_coeff i j * (lowOrderHeightBarState d_coeff c h b hv j i -
        localHeightMax stencil d_coeff c h b hv j) ≤
      limitedMassFlux stencil d_coeff c h b hv f_h i j ∧
    limitedMassFlux stencil d_coeff c h b hv f_h i j ≤
      2 * d_coeff i j * (lowOrderHeightBarState d_coeff c h b hv j i -
        localHeightMin stencil d_coeff c h b hv j) :=
  scalarMcl_bounds hd_nn
    (sub_nonneg.mpr (barState_le_localHeightMax stencil d_coeff c h b hv hj_st))
    (sub_nonneg.mpr (localHeightMin_le_barState stencil d_coeff c h b hv hi_st))
    (sub_nonpos.mpr (localHeightMin_le_barState stencil d_coeff c h b hv hj_st))
    (sub_nonpos.mpr (barState_le_localHeightMax stencil d_coeff c h b hv hi_st)) (fVal := f_h i j)

/-- Flux-corrected ALF height bar state
$\bar{h}_{ij}^* = \bar{h}_{ij} + \frac{f_{ij}^{h,*}}{2d_{ij}}$ (`L732`). -/
def limitedHeightBarState (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h : ι → ℝ)
    (hv : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (i j : ι) : ℝ :=
  alfHeightBarState d_coeff c h hv i j + fStar_h i j / (2 * d_coeff i j)

@[grind =]
theorem limitedHeightBarState_apply (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h : ι → ℝ)
    (hv : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (i j : ι) :
    limitedHeightBarState d_coeff c h hv fStar_h i j =
      alfHeightBarState d_coeff c h hv i j + fStar_h i j / (2 * d_coeff i j) := by
  unfold limitedHeightBarState; rfl

/-- Flux-corrected bathymetry-limited height bar state
$\bar{h}_{ij}^{b,*} = \bar{h}_{ij}^b + \frac{f_{ij}^{h,*}}{2d_{ij}}$ (`L732`). -/
def limitedLowOrderHeightBarState (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (i j : ι) : ℝ :=
  lowOrderHeightBarState d_coeff c h b hv i j + fStar_h i j / (2 * d_coeff i j)

@[grind =]
theorem limitedLowOrderHeightBarState_apply (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (i j : ι) :
    limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j =
      lowOrderHeightBarState d_coeff c h b hv i j + fStar_h i j / (2 * d_coeff i j) := by
  unfold limitedLowOrderHeightBarState; rfl

/-- Decomposition $\bar{h}_{ij}^{b,*} = \bar{h}_{ij}^* + \frac{\alpha_{ij}^b}{2}(b_j - b_i)$
(`L732`). -/
theorem limitedLowOrderHeightBarState_eq_limitedHeightBarState_add (d_coeff : ι → ι → ℝ)
    (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d]) (fStar_h : ι → ι → ℝ) (i j : ι) :
    limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j =
      limitedHeightBarState d_coeff c h hv fStar_h i j +
        (bathymetryLimiter d_coeff c h b hv i j / 2) * (b j - b i) := by
  rw [limitedLowOrderHeightBarState_apply, lowOrderHeightBarState_apply,
    limitedHeightBarState_apply]; ring

/-- Edge sum conservation: $\bar{h}_{ij}^{b,*} + \bar{h}_{ji}^{b,*} = \bar{h}_{ij}^b +
\bar{h}_{ji}^b$ when $d_{ij} = d_{ji}$ and $f_{ij}^{h,*} = -f_{ji}^{h,*}$. -/
theorem limitedLowOrderHeightBarState_add_symm (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv : ι → Euc[d]) (fStar_h : ι → ι → ℝ) {i j : ι}
    (hd : d_coeff i j = d_coeff j i) (hf_skew : fStar_h i j = -fStar_h j i) :
    limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j +
        limitedLowOrderHeightBarState d_coeff c h b hv fStar_h j i =
      lowOrderHeightBarState d_coeff c h b hv i j +
        lowOrderHeightBarState d_coeff c h b hv j i := by
  rw [limitedLowOrderHeightBarState_apply, limitedLowOrderHeightBarState_apply, hd, hf_skew]; ring

/-- Local-bounds admissibility $h_i^{\min} \le \bar{h}_{ij}^{b,*} \le h_i^{\max}$ for
`limitedMassFlux`. -/
theorem limitedLowOrderHeightBarState_mem_bounds [DecidableEq ι] (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d])
    (f_h : ι → ι → ℝ) {i j : ι} (hd : 0 < d_coeff i j)
    (hj_st : j ∈ (stencil i).erase i) (hi_st : i ∈ (stencil j).erase j) :
    localHeightMin stencil d_coeff c h b hv i ≤
        limitedLowOrderHeightBarState d_coeff c h b hv
          (limitedMassFlux stencil d_coeff c h b hv f_h) i j ∧
      limitedLowOrderHeightBarState d_coeff c h b hv
          (limitedMassFlux stencil d_coeff c h b hv f_h) i j ≤
        localHeightMax stencil d_coeff c h b hv i := by
  have hb := limitedMassFlux_bounds stencil d_coeff c h b hv f_h hd.le hj_st hi_st
  have hd2 : 0 < 2 * d_coeff i j := by linarith
  have hlo := mul_le_mul_of_nonneg_left hb.1 (inv_nonneg.mpr hd2.le)
  have hhi := mul_le_mul_of_nonneg_left hb.2.1 (inv_nonneg.mpr hd2.le)
  rw [← mul_assoc, inv_mul_cancel₀ hd2.ne', one_mul, ← div_eq_inv_mul] at hlo hhi
  rw [limitedLowOrderHeightBarState_apply]; exact ⟨by linarith, by linarith⟩

/-- Nonnegativity of `limitedLowOrderHeightBarState` under `localHeightMin` nonnegativity. -/
theorem limitedLowOrderHeightBarState_nonneg [DecidableEq ι] (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d])
    (f_h : ι → ι → ℝ) {i j : ι} (hd : 0 < d_coeff i j) (hj_st : j ∈ (stencil i).erase i)
    (hi_st : i ∈ (stencil j).erase j) (hh : 0 ≤ h i)
    (hbar : ∀ k ∈ (stencil i).erase i, 0 ≤ lowOrderHeightBarState d_coeff c h b hv i k) :
    0 ≤ limitedLowOrderHeightBarState d_coeff c h b hv
        (limitedMassFlux stencil d_coeff c h b hv f_h) i j :=
  (localHeightMin_nonneg stencil d_coeff c h b hv hh hbar).trans
    (limitedLowOrderHeightBarState_mem_bounds stencil d_coeff c h b hv f_h hd hj_st hi_st).1

/-- Bar-state reformulation of the flux-corrected continuity RHS (`L784–786`). -/
theorem limitedMassRhs_eq_sum_barState [DecidableEq ι] (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ) (hv : ι → Euc[d])
    (fStar_h : ι → ι → ℝ) (i : ι) (hd : ∀ j ∈ (stencil i).erase i, d_coeff i j ≠ 0) :
    lowOrderMassRhs stencil d_coeff c h b hv i + ∑ j ∈ (stencil i).erase i, fStar_h i j =
      ∑ j ∈ (stencil i).erase i,
        2 * d_coeff i j * (limitedLowOrderHeightBarState d_coeff c h b hv fStar_h i j - h i) := by
  rw [lowOrderMassRhs_eq_sum_barState stencil d_coeff c h b hv i hd, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [limitedLowOrderHeightBarState_apply, mul_sub, mul_sub, mul_add,
    mul_div_cancel₀ _ (mul_ne_zero two_ne_zero (hd j hj))]; ring

/-- Forward-Euler height positivity under the CFL condition for `limitedMassFlux`. -/
theorem forwardEuler_limitedHeight_nonneg [DecidableEq ι] (stencil : ι → Finset ι)
    (d_coeff : ι → ι → ℝ) (mLump : ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv : ι → Euc[d]) (f_h : ι → ι → ℝ) {dt : ℝ} {i : ι} (hdt : 0 ≤ dt) (hm : 0 < mLump i)
    (hd : ∀ j ∈ (stencil i).erase i, 0 < d_coeff i j)
    (hcfl : 0 ≤ 1 - (dt / mLump i) * ∑ j ∈ (stencil i).erase i, 2 * d_coeff i j)
    (hsymm : ∀ j ∈ (stencil i).erase i, i ∈ (stencil j).erase j) (hh : 0 ≤ h i)
    (hbar : ∀ j ∈ (stencil i).erase i, 0 ≤ lowOrderHeightBarState d_coeff c h b hv i j) :
    0 ≤ forwardEulerStep (fun w k ↦ (mLump k)⁻¹ * (lowOrderMassRhs stencil d_coeff c w b hv k +
        ∑ j ∈ (stencil k).erase k, limitedMassFlux stencil d_coeff c w b hv f_h k j)) dt h i := by
  rw [forwardEulerStep_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
    ← div_eq_mul_inv]
  change 0 ≤ h i + (dt / mLump i) • (lowOrderMassRhs stencil d_coeff c h b hv i +
    ∑ j ∈ (stencil i).erase i, limitedMassFlux stencil d_coeff c h b hv f_h i j)
  rw [limitedMassRhs_eq_sum_barState stencil d_coeff c h b hv _ i (fun j hj ↦ (hd j hj).ne')]
  exact forwardEuler_barState_mem_convex (convex_Ici (0 : ℝ)) hdt hm (fun j hj ↦ (hd j hj).le)
    hcfl hh (fun j hj ↦ limitedLowOrderHeightBarState_nonneg stencil d_coeff c h b hv f_h
      (hd j hj) hj (hsymm j hj) hh hbar)

end HeightMCL

/-! ### 3. Velocity Bar States (`L737`) -/

section VelocityBarState

variable {ι : Type*} {d : ℕ}

/-- Velocity bar state $\bar{\mathbf{v}}_{ij}$ (`L737`). -/
def velocityBarState (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (i j : ι) : Euc[d] :=
  (lowOrderHeightBarState d_coeff c h b hv i j + lowOrderHeightBarState d_coeff c h b hv j i)⁻¹ •
    (lowOrderMomBarState g d_coeff c h b hv v i j + lowOrderMomBarState g d_coeff c h b hv v j i)

@[grind =]
theorem velocityBarState_apply (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (i j : ι) : velocityBarState g d_coeff c h b hv v i j =
      (lowOrderHeightBarState d_coeff c h b hv i j +
          lowOrderHeightBarState d_coeff c h b hv j i)⁻¹ •
        (lowOrderMomBarState g d_coeff c h b hv v i j +
          lowOrderMomBarState g d_coeff c h b hv v j i) := by unfold velocityBarState; rfl

/-- Symmetry $\bar{\mathbf{v}}_{ij} = \bar{\mathbf{v}}_{ji}$ (`L737`). -/
theorem velocityBarState_symm (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d]) (h b : ι → ℝ)
    (hv v : ι → Euc[d]) (i j : ι) :
    velocityBarState g d_coeff c h b hv v i j = velocityBarState g d_coeff c h b hv v j i := by
  rw [velocityBarState_apply, velocityBarState_apply,
    add_comm (lowOrderHeightBarState _ _ _ _ _ _ _),
    add_comm (lowOrderMomBarState _ _ _ _ _ _ _ _ _)]

/-- Expanded velocity bar-state identity (`L737`) when $d_{ij} = d_{ji} \neq 0$. -/
theorem velocityBarState_eq_expanded (g : ℝ) (d_coeff : ι → ι → ℝ) (c : ι → ι → Euc[d])
    (h b : ι → ℝ) (hv v : ι → Euc[d]) {i j : ι}
    (hd : d_coeff i j = d_coeff j i) (hd0 : d_coeff i j ≠ 0) :
    velocityBarState g d_coeff c h b hv v i j =
      (2 * d_coeff i j *
          (alfHeightBarState d_coeff c h hv i j + alfHeightBarState d_coeff c h hv j i))⁻¹ •
        ((2 * d_coeff i j) •
            (alfMomBarState g d_coeff c h hv i j + alfMomBarState g d_coeff c h hv j i) -
          (g * ((h i + h j) / 2) * bathymetryLimiter d_coeff c h b hv i j * (b j - b i)) •
            (c i j - c j i)) := by
  rw [← smul_lowOrderMomBarState_add_symm g d_coeff c h b hv v hd hd0,
    ← lowOrderHeightBarState_add_symm d_coeff c h b hv i j, mul_inv_rev, smul_smul,
    mul_assoc _ (2 * d_coeff i j)⁻¹, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hd0), mul_one,
    velocityBarState_apply]

end VelocityBarState

end Papers.arxiv_2207_07261

end
