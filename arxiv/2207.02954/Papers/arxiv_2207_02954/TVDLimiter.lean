module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpit Babbar, Sudarshan Kumar Kenettinkara,
   Praveen Chandrashekar, "Lax-Wendroff flux reconstruction method for hyperbolic conservation
   laws", arXiv:2207.02954, https://arxiv.org/abs/2207.02954, DOI:
   https://doi.org/10.1016/j.jcp.2022.111423. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2207_02954.ElementCorrection
public import PaperLib.NumericalAnalysis.FiniteVolume.SlopeLimiter
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# TVD and TVB Slope Limiters for Flux Reconstruction

Three-argument minmod and TVB-modified minmod slope limiters, limited linear polynomial
reconstruction on the reference element `[0, 1]`, nodal TVD/TVB post-processing, exact
cell-average conservation for degree-`1` exact quadrature rules (including Gauss–Legendre and
Gauss–Lobatto–Legendre rules), extremum flatness, Cockburn–Shu interface trace bounds,
no-clipping on monotone affine states, and TVB overshoot bounds.

## Main declarations

* `Papers.«arxiv-2207.02954».minmod3`,
  `Papers.«arxiv-2207.02954».minmod3_eq_minmod_minmod`: three-argument minmod
  function with symmetry, oddness, positive homogeneity, contraction, and equivalence to iterated
  two-argument `NumericalAnalysis.FiniteVolume.minmod`.
* `Papers.«arxiv-2207.02954».minmodTVB`,
  `Papers.«arxiv-2207.02954».minmodTVB_zero_eq_minmod3`,
  `Papers.«arxiv-2207.02954».minmodTVB_eq_self_of_abs_le`: TVB-modified minmod with
  threshold $M \Delta x^2$.
* `Papers.«arxiv-2207.02954».tvdLimitedDiffs`,
  `Papers.«arxiv-2207.02954».tvbLimitedDiffs`,
  `Papers.«arxiv-2207.02954».limitedLinearPoly`,
  `Papers.«arxiv-2207.02954».tvdLimitedPoly`,
  `Papers.«arxiv-2207.02954».tvbLimitedPoly`,
  `Papers.«arxiv-2207.02954».tvdLimitedNodalValues`,
  `Papers.«arxiv-2207.02954».tvbLimitedNodalValues`: limited boundary differences,
  reconstructed linear polynomial, and nodal post-processing maps.
* `Papers.«arxiv-2207.02954».intervalIntegral_limitedLinearPoly`,
  `Papers.«arxiv-2207.02954».quadEval_limitedLinearPoly`,
  `Papers.«arxiv-2207.02954».quadEval_limitedLinearPoly_gaussLegendre`,
  `Papers.«arxiv-2207.02954».quadEval_limitedLinearPoly_gaussLobatto`,
  `Papers.«arxiv-2207.02954».sum_weights_mul_tvdLimitedNodalValues`: exact cell-average
  conservation under integration and quadrature.
* `Papers.«arxiv-2207.02954».tvdLimitedPoly_eq_const_of_extremum`,
  `Papers.«arxiv-2207.02954».limitedLinearPoly_eval_mem_Icc`,
  `Papers.«arxiv-2207.02954».tvdLimitedPoly_eval_mem_Icc`,
  `Papers.«arxiv-2207.02954».tvdLimitedNodalValues_affine_eq_self`,
  `Papers.«arxiv-2207.02954».tvbLimitedPoly_eval_mem_Icc`: extremum clipping,
  Cockburn–Shu interface trace bounds, monotone affine preservation, and TVB bound preservation,
  with positive and negative witnesses on `N = 1` Gauss–Legendre and `N = 2`
  Gauss–Lobatto–Legendre rules.

## Source correspondence

* `paper.tex` (`\label{sec:lim}`):
  `minmod3`, `minmodTVB`, `tvdLimitedDiffs`, `tvbLimitedDiffs`, `limitedLinearPoly`,
  `tvdLimitedPoly`, `tvbLimitedPoly`, `tvdLimitedNodalValues`, `tvbLimitedNodalValues`.
-/

@[expose] public section

open scoped Polynomial Matrix

namespace Papers.arxiv_2207_02954

/-! ### 1. Three-Argument Minmod and TVB Modified Minmod -/

section Minmod3AndTVB

/-- Three-argument `minmod` slope limiter: returns $s \min(|a|, |b|, |c|)$ when $a, b, c$ share
strict sign $s \in \{+1, -1\}$, and $0$ otherwise. -/
noncomputable def minmod3 (a b c : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b ∧ 0 < c then min a (min b c)
  else if a < 0 ∧ b < 0 ∧ c < 0 then max a (max b c)
  else 0

theorem minmod3_def (a b c : ℝ) :
    minmod3 a b c =
      if 0 < a ∧ 0 < b ∧ 0 < c then min a (min b c)
      else if a < 0 ∧ b < 0 ∧ c < 0 then max a (max b c)
      else 0 :=
  rfl

@[grind =]
theorem minmod3_apply (a b c : ℝ) :
    minmod3 a b c =
      if 0 < a ∧ 0 < b ∧ 0 < c then min a (min b c)
      else if a < 0 ∧ b < 0 ∧ c < 0 then max a (max b c)
      else 0 :=
  rfl

/-- Magnitude-and-sign expression for `minmod3`. -/
theorem minmod3_eq_ite_abs (a b c : ℝ) :
    minmod3 a b c =
      if 0 < a ∧ 0 < b ∧ 0 < c then min |a| (min |b| |c|)
      else if a < 0 ∧ b < 0 ∧ c < 0 then -min |a| (min |b| |c|)
      else 0 := by
  rw [minmod3_apply]
  split_ifs with hp hn
  · rw [abs_of_pos hp.1, abs_of_pos hp.2.1, abs_of_pos hp.2.2]
  · rw [abs_of_neg hn.1, abs_of_neg hn.2.1, abs_of_neg hn.2.2]
    rcases le_total a b with hab | hab <;> rcases le_total b c with hbc | hbc <;>
      rcases le_total a c with hac | hac <;> simp [hab, hbc, hac]
  · rfl

/-- Exact sign-function formulation of `minmod3` matching the source formula:
`s * min |a| (min |b| |c|)` when `s = sign a = sign b = sign c`, and `0` otherwise. -/
theorem minmod3_eq_sign_mul (a b c : ℝ) :
    let sgn : ℝ → ℝ := fun x ↦ if 0 < x then 1 else if x < 0 then -1 else 0
    minmod3 a b c =
      if sgn a = sgn b ∧ sgn b = sgn c then sgn a * min |a| (min |b| |c|) else 0 := by
  intro sgn
  have hsgn_pos : ∀ {x : ℝ}, 0 < x → sgn x = 1 := fun hx ↦ ite_eq_left hx
  have hsgn_neg : ∀ {x : ℝ}, x < 0 → sgn x = -1 := fun hx ↦ by
    dsimp only [sgn]; rw [ite_eq_right (lt_asymm hx), ite_eq_left hx]
  have hsgn_zero : sgn 0 = 0 := by simp [sgn]
  rw [minmod3_eq_ite_abs]
  by_cases hp : 0 < a ∧ 0 < b ∧ 0 < c
  · rw [ite_eq_left hp, hsgn_pos hp.1, hsgn_pos hp.2.1, hsgn_pos hp.2.2,
      ite_eq_left ⟨rfl, rfl⟩, one_mul]
  · rw [ite_eq_right hp]
    by_cases hn : a < 0 ∧ b < 0 ∧ c < 0
    · rw [ite_eq_left hn, hsgn_neg hn.1, hsgn_neg hn.2.1, hsgn_neg hn.2.2,
        ite_eq_left ⟨rfl, rfl⟩, neg_one_mul]
    · rw [ite_eq_right hn]
      by_cases hcond : sgn a = sgn b ∧ sgn b = sgn c
      · rw [ite_eq_left hcond]
        have hpos_of : ∀ {x : ℝ}, sgn x = 1 → 0 < x := fun {x} hx ↦ by
          by_contra h
          rcases lt_or_eq_of_le (not_lt.mp h) with hlt | rfl
          · rw [hsgn_neg hlt] at hx; norm_num at hx
          · rw [hsgn_zero] at hx; norm_num at hx
        have hneg_of : ∀ {x : ℝ}, sgn x = -1 → x < 0 := fun {x} hx ↦ by
          by_contra h
          rcases lt_or_eq_of_le (not_lt.mp h) with hgt | rfl
          · rw [hsgn_pos hgt] at hx; norm_num at hx
          · rw [hsgn_zero] at hx; norm_num at hx
        rcases lt_trichotomy a 0 with ha | rfl | ha
        · have hsa := hsgn_neg ha
          exact absurd ⟨ha, hneg_of (hsa ▸ hcond.1.symm),
            hneg_of (hsa ▸ (hcond.1.trans hcond.2).symm)⟩ hn
        · simp [hsgn_zero]
        · have hsa := hsgn_pos ha
          exact absurd ⟨ha, hpos_of (hsa ▸ hcond.1.symm),
            hpos_of (hsa ▸ (hcond.1.trans hcond.2).symm)⟩ hp
      · rw [ite_eq_right hcond]

/-- Bridge between `minmod3` and iterated two-argument `NumericalAnalysis.FiniteVolume.minmod`. -/
theorem minmod3_eq_minmod_minmod (a b c : ℝ) :
    minmod3 a b c =
      NumericalAnalysis.FiniteVolume.minmod a (NumericalAnalysis.FiniteVolume.minmod b c) := by
  rw [minmod3_apply]
  by_cases hbc_pos : 0 < b ∧ 0 < c
  · have hbc_eq : NumericalAnalysis.FiniteVolume.minmod b c = min b c := by
      rw [NumericalAnalysis.FiniteVolume.minmod_def, ite_eq_left hbc_pos]
    have hbc : 0 < min b c := lt_min hbc_pos.1 hbc_pos.2
    rw [hbc_eq, NumericalAnalysis.FiniteVolume.minmod_def]
    by_cases ha : 0 < a
    · rw [ite_eq_left ⟨ha, hbc_pos.1, hbc_pos.2⟩, ite_eq_left ⟨ha, hbc⟩]
    · rw [ite_eq_right (fun h ↦ ha h.1),
        ite_eq_right (fun h : a < 0 ∧ b < 0 ∧ c < 0 ↦ lt_asymm hbc_pos.1 h.2.1),
        ite_eq_right (fun h ↦ ha h.1), ite_eq_right (fun h ↦ lt_asymm hbc h.2)]
  · by_cases hbc_neg : b < 0 ∧ c < 0
    · have hbc_eq : NumericalAnalysis.FiniteVolume.minmod b c = max b c := by
        rw [NumericalAnalysis.FiniteVolume.minmod_def, ite_eq_right hbc_pos, ite_eq_left hbc_neg]
      have hbc : max b c < 0 := max_lt hbc_neg.1 hbc_neg.2
      rw [hbc_eq, NumericalAnalysis.FiniteVolume.minmod_def]
      by_cases ha : a < 0
      · rw [ite_eq_right (fun h ↦ lt_asymm ha h.1), ite_eq_left ⟨ha, hbc_neg.1, hbc_neg.2⟩,
          ite_eq_right (fun h ↦ lt_asymm ha h.1), ite_eq_left ⟨ha, hbc⟩]
      · rw [ite_eq_right (fun h ↦ hbc_pos ⟨h.2.1, h.2.2⟩),
          ite_eq_right (fun h ↦ ha h.1), ite_eq_right (fun h ↦ lt_asymm hbc h.2),
          ite_eq_right (fun h ↦ ha h.1)]
    · have hbc_eq : NumericalAnalysis.FiniteVolume.minmod b c = 0 := by
        rw [NumericalAnalysis.FiniteVolume.minmod_def, ite_eq_right hbc_pos, ite_eq_right hbc_neg]
      rw [hbc_eq, NumericalAnalysis.FiniteVolume.minmod_zero_right,
        ite_eq_right (fun h ↦ hbc_pos ⟨h.2.1, h.2.2⟩),
        ite_eq_right (fun h ↦ hbc_neg ⟨h.2.1, h.2.2⟩)]

/-- Symmetry of `minmod3` in its first two arguments. -/
theorem minmod3_comm_left (a b c : ℝ) : minmod3 a b c = minmod3 b a c := by
  rw [minmod3_apply, minmod3_apply]
  by_cases hp : 0 < a ∧ 0 < b ∧ 0 < c
  · rw [ite_eq_left hp, ite_eq_left ⟨hp.2.1, hp.1, hp.2.2⟩, min_left_comm]
  · have h1 : (if 0 < a ∧ 0 < b ∧ 0 < c then min a (min b c)
        else if a < 0 ∧ b < 0 ∧ c < 0 then max a (max b c) else 0) =
        if a < 0 ∧ b < 0 ∧ c < 0 then max a (max b c) else 0 := ite_eq_right hp
    have h2 : (if 0 < b ∧ 0 < a ∧ 0 < c then min b (min a c)
        else if b < 0 ∧ a < 0 ∧ c < 0 then max b (max a c) else 0) =
        if b < 0 ∧ a < 0 ∧ c < 0 then max b (max a c) else 0 :=
      ite_eq_right (fun h ↦ hp ⟨h.2.1, h.1, h.2.2⟩)
    rw [h1, h2]
    by_cases hn : a < 0 ∧ b < 0 ∧ c < 0
    · rw [ite_eq_left hn, ite_eq_left ⟨hn.2.1, hn.1, hn.2.2⟩, max_left_comm]
    · rw [ite_eq_right hn, ite_eq_right (fun h ↦ hn ⟨h.2.1, h.1, h.2.2⟩)]

/-- Symmetry of `minmod3` in its last two arguments. -/
theorem minmod3_comm_right (a b c : ℝ) : minmod3 a b c = minmod3 a c b := by
  rw [minmod3_eq_minmod_minmod, minmod3_eq_minmod_minmod,
    NumericalAnalysis.FiniteVolume.minmod_comm b c]

/-- Symmetry of `minmod3` swapping its outer arguments. -/
theorem minmod3_comm_outer (a b c : ℝ) : minmod3 a b c = minmod3 c b a := by
  rw [minmod3_comm_left, minmod3_comm_right, minmod3_comm_left]

/-- Cyclic rotation symmetry of `minmod3`. -/
theorem minmod3_rotate (a b c : ℝ) : minmod3 a b c = minmod3 b c a := by
  rw [minmod3_comm_left, minmod3_comm_right]

@[simp, grind =]
theorem minmod3_self (a : ℝ) : minmod3 a a a = a := by
  rw [minmod3_eq_minmod_minmod, NumericalAnalysis.FiniteVolume.minmod_self,
    NumericalAnalysis.FiniteVolume.minmod_self]

@[simp, grind =]
theorem minmod3_zero_left (b c : ℝ) : minmod3 0 b c = 0 := by
  rw [minmod3_eq_minmod_minmod, NumericalAnalysis.FiniteVolume.minmod_zero_left]

@[simp, grind =]
theorem minmod3_zero_mid (a c : ℝ) : minmod3 a 0 c = 0 := by
  rw [minmod3_comm_left, minmod3_zero_left]

@[simp, grind =]
theorem minmod3_zero_right (a b : ℝ) : minmod3 a b 0 = 0 := by
  rw [minmod3_comm_outer, minmod3_zero_left]

/-- Oddness of `minmod3`: $\mathrm{minmod}(-a, -b, -c) = -\mathrm{minmod}(a, b, c)$. -/
theorem minmod3_neg (a b c : ℝ) : minmod3 (-a) (-b) (-c) = -minmod3 a b c := by
  rw [minmod3_eq_minmod_minmod, minmod3_eq_minmod_minmod,
    NumericalAnalysis.FiniteVolume.minmod_neg, NumericalAnalysis.FiniteVolume.minmod_neg]

/-- Positive homogeneity of `minmod3` for `0 ≤ k`. -/
theorem minmod3_mul_of_nonneg {k : ℝ} (hk : 0 ≤ k) (a b c : ℝ) :
    minmod3 (k * a) (k * b) (k * c) = k * minmod3 a b c := by
  rw [minmod3_eq_minmod_minmod, minmod3_eq_minmod_minmod,
    NumericalAnalysis.FiniteVolume.minmod_mul_of_nonneg hk b c,
    NumericalAnalysis.FiniteVolume.minmod_mul_of_nonneg hk]

/-- Positive scaling under division by `0 < k`. -/
theorem minmod3_div_of_pos {k : ℝ} (hk : 0 < k) (a b c : ℝ) :
    minmod3 (a / k) (b / k) (c / k) = minmod3 a b c / k := by
  simpa [div_eq_inv_mul] using minmod3_mul_of_nonneg (inv_nonneg.mpr hk.le) a b c

/-- Contraction bound: `|minmod3 a b c| ≤ min |a| (min |b| |c|)`. -/
theorem abs_minmod3_le_min (a b c : ℝ) : |minmod3 a b c| ≤ min |a| (min |b| |c|) := by
  rw [minmod3_eq_minmod_minmod]
  have h1 := NumericalAnalysis.FiniteVolume.abs_minmod_le_min a
    (NumericalAnalysis.FiniteVolume.minmod b c)
  have h2 := NumericalAnalysis.FiniteVolume.abs_minmod_le_min b c
  exact h1.trans (min_le_min_left |a| h2)

theorem abs_minmod3_le_first (a b c : ℝ) : |minmod3 a b c| ≤ |a| :=
  (abs_minmod3_le_min a b c).trans (min_le_left _ _)

theorem abs_minmod3_le_second (a b c : ℝ) : |minmod3 a b c| ≤ |b| :=
  (abs_minmod3_le_min a b c).trans ((min_le_right _ _).trans (min_le_left _ _))

theorem abs_minmod3_le_third (a b c : ℝ) : |minmod3 a b c| ≤ |c| :=
  (abs_minmod3_le_min a b c).trans ((min_le_right _ _).trans (min_le_right _ _))

/-- Vanishing when `b * c ≤ 0`. -/
theorem minmod3_eq_zero_of_mul_nonpos_bc {a b c : ℝ} (h : b * c ≤ 0) : minmod3 a b c = 0 := by
  rw [minmod3_eq_minmod_minmod, NumericalAnalysis.FiniteVolume.minmod_eq_zero_of_mul_nonpos h,
    NumericalAnalysis.FiniteVolume.minmod_zero_right]

/-- Vanishing when `a * b ≤ 0`. -/
theorem minmod3_eq_zero_of_mul_nonpos_ab {a b c : ℝ} (h : a * b ≤ 0) : minmod3 a b c = 0 := by
  rw [minmod3_comm_outer]
  exact minmod3_eq_zero_of_mul_nonpos_bc (by rwa [mul_comm])

/-- Vanishing when `a * c ≤ 0`. -/
theorem minmod3_eq_zero_of_mul_nonpos_ac {a b c : ℝ} (h : a * c ≤ 0) : minmod3 a b c = 0 := by
  rw [minmod3_comm_left]
  exact minmod3_eq_zero_of_mul_nonpos_bc h

theorem minmod3_nonneg_of_nonneg_second {a b c : ℝ} (hb : 0 ≤ b) : 0 ≤ minmod3 a b c := by
  rw [minmod3_comm_left, minmod3_eq_minmod_minmod]
  exact NumericalAnalysis.FiniteVolume.minmod_nonneg_of_nonneg hb

theorem minmod3_nonpos_of_nonpos_second {a b c : ℝ} (hb : b ≤ 0) : minmod3 a b c ≤ 0 := by
  rw [minmod3_comm_left, minmod3_eq_minmod_minmod]
  exact NumericalAnalysis.FiniteVolume.minmod_nonpos_of_nonpos hb

theorem minmod3_le_second_of_nonneg {a b c : ℝ} (hb : 0 ≤ b) : minmod3 a b c ≤ b := by
  rw [minmod3_comm_left, minmod3_eq_minmod_minmod]
  exact NumericalAnalysis.FiniteVolume.minmod_le_left_of_nonneg hb

theorem minmod3_le_third_of_nonneg {a b c : ℝ} (hc : 0 ≤ c) : minmod3 a b c ≤ c := by
  rw [minmod3_comm_right]
  exact minmod3_le_second_of_nonneg hc

theorem minmod3_ge_second_of_nonpos {a b c : ℝ} (hb : b ≤ 0) : b ≤ minmod3 a b c := by
  rw [minmod3_comm_left, minmod3_eq_minmod_minmod]
  exact NumericalAnalysis.FiniteVolume.minmod_ge_left_of_nonpos hb

theorem minmod3_ge_third_of_nonpos {a b c : ℝ} (hc : c ≤ 0) : c ≤ minmod3 a b c := by
  rw [minmod3_comm_right]
  exact minmod3_ge_second_of_nonpos hc

/-- When `0 ≤ a` and `a ≤ b`, `a ≤ c`, `minmod3 a b c` returns `a` without clipping. -/
theorem minmod3_eq_first_of_nonneg_le {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hac : a ≤ c) :
    minmod3 a b c = a := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · exact minmod3_zero_left b c
  · rw [minmod3_apply, ite_eq_left ⟨ha_pos, lt_of_lt_of_le ha_pos hab, lt_of_lt_of_le ha_pos hac⟩]
    exact min_eq_left (le_min hab hac)

/-- When `a ≤ 0` and `b ≤ a`, `c ≤ a`, `minmod3 a b c` returns `a` without clipping. -/
theorem minmod3_eq_first_of_le_nonpos {a b c : ℝ} (ha : a ≤ 0) (hba : b ≤ a) (hca : c ≤ a) :
    minmod3 a b c = a := by
  have h := minmod3_eq_first_of_nonneg_le (neg_nonneg.mpr ha) (neg_le_neg hba) (neg_le_neg hca)
  rw [minmod3_neg] at h
  linarith

/-- TVB-modified three-argument minmod limiter with threshold `M * dx ^ 2`:
returns `a` when `|a| ≤ M * dx ^ 2`, and `minmod3 a b c` otherwise. -/
noncomputable def minmodTVB (M dx a b c : ℝ) : ℝ :=
  if |a| ≤ M * dx ^ 2 then a else minmod3 a b c

theorem minmodTVB_def (M dx a b c : ℝ) :
    minmodTVB M dx a b c = if |a| ≤ M * dx ^ 2 then a else minmod3 a b c := rfl

@[grind =]
theorem minmodTVB_apply (M dx a b c : ℝ) :
    minmodTVB M dx a b c = if |a| ≤ M * dx ^ 2 then a else minmod3 a b c := rfl

/-- Whenever `M * dx ^ 2 ≤ 0`, `minmodTVB` collapses to `minmod3`. -/
theorem minmodTVB_eq_minmod3_of_mul_nonpos {M dx : ℝ} (hM : M * dx ^ 2 ≤ 0) (a b c : ℝ) :
    minmodTVB M dx a b c = minmod3 a b c := by
  rw [minmodTVB_apply]
  split_ifs with h
  · have ha : a = 0 := abs_eq_zero.mp (le_antisymm (h.trans hM) (abs_nonneg a))
    simp [ha]
  · rfl

@[simp, grind =]
theorem minmodTVB_zero_eq_minmod3 (dx a b c : ℝ) :
    minmodTVB 0 dx a b c = minmod3 a b c :=
  minmodTVB_eq_minmod3_of_mul_nonpos (by simp) a b c

@[simp, grind =]
theorem minmodTVB_dx_zero_eq_minmod3 (M a b c : ℝ) :
    minmodTVB M 0 a b c = minmod3 a b c :=
  minmodTVB_eq_minmod3_of_mul_nonpos (by simp) a b c

/-- When `|a| ≤ M * dx ^ 2`, `minmodTVB` passes `a` through unmodified. -/
theorem minmodTVB_eq_self_of_abs_le {M dx a b c : ℝ} (h : |a| ≤ M * dx ^ 2) :
    minmodTVB M dx a b c = a := by rw [minmodTVB_apply, ite_eq_left h]

/-- When `M * dx ^ 2 < |a|`, `minmodTVB` falls back to `minmod3`. -/
theorem minmodTVB_eq_minmod3_of_lt {M dx a b c : ℝ} (h : M * dx ^ 2 < |a|) :
    minmodTVB M dx a b c = minmod3 a b c := by rw [minmodTVB_apply, ite_eq_right (not_le.mpr h)]

/-- `minmodTVB` never amplifies the magnitude of its first argument. -/
theorem abs_minmodTVB_le_first (M dx a b c : ℝ) : |minmodTVB M dx a b c| ≤ |a| := by
  rw [minmodTVB_apply]; split_ifs <;> [exact le_rfl; exact abs_minmod3_le_first a b c]

/-- TVB magnitude bound: `|minmodTVB M dx a b c| ≤ max (M * dx ^ 2) (min |b| |c|)`. -/
theorem abs_minmodTVB_le_max (M dx a b c : ℝ) :
    |minmodTVB M dx a b c| ≤ max (M * dx ^ 2) (min |b| |c|) := by
  rw [minmodTVB_apply]; split_ifs with h
  · exact h.trans (le_max_left _ _)
  · exact ((abs_minmod3_le_min a b c).trans (min_le_right _ _)).trans (le_max_right _ _)

/-- Oddness of `minmodTVB`. -/
theorem minmodTVB_neg (M dx a b c : ℝ) :
    minmodTVB M dx (-a) (-b) (-c) = -minmodTVB M dx a b c := by
  rw [minmodTVB_apply, minmodTVB_apply, abs_neg]; split_ifs <;> [rfl; exact minmod3_neg a b c]

end Minmod3AndTVB

/-! ### 2. TVD and TVB Slope Limiting and Polynomial Reconstruction -/

section LimitedReconstruction

/-- TVD-limited backward and forward element boundary differences
$(\Delta^- u_e^m, \Delta^+ u_e^m)$ computed from left/center/right cell averages
`(uAvgL, uAvg, uAvgR)` and interior cell boundary traces `(uLeftTrace, uRightTrace)`. -/
noncomputable def tvdLimitedDiffs (uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) : ℝ × ℝ :=
  (minmod3 (uAvg - uLeftTrace) (uAvg - uAvgL) (uAvgR - uAvg),
   minmod3 (uRightTrace - uAvg) (uAvg - uAvgL) (uAvgR - uAvg))

theorem tvdLimitedDiffs_def (uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) :
    tvdLimitedDiffs uAvgL uAvg uAvgR uLeftTrace uRightTrace =
      (minmod3 (uAvg - uLeftTrace) (uAvg - uAvgL) (uAvgR - uAvg),
       minmod3 (uRightTrace - uAvg) (uAvg - uAvgL) (uAvgR - uAvg)) := rfl

@[grind =]
theorem tvdLimitedDiffs_apply (uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) :
    tvdLimitedDiffs uAvgL uAvg uAvgR uLeftTrace uRightTrace =
      (minmod3 (uAvg - uLeftTrace) (uAvg - uAvgL) (uAvgR - uAvg),
       minmod3 (uRightTrace - uAvg) (uAvg - uAvgL) (uAvgR - uAvg)) := rfl

/-- TVB-limited backward and forward element boundary differences using `minmodTVB M dx`. -/
noncomputable def tvbLimitedDiffs (M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) : ℝ × ℝ :=
  (minmodTVB M dx (uAvg - uLeftTrace) (uAvg - uAvgL) (uAvgR - uAvg),
   minmodTVB M dx (uRightTrace - uAvg) (uAvg - uAvgL) (uAvgR - uAvg))

theorem tvbLimitedDiffs_def (M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) :
    tvbLimitedDiffs M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace =
      (minmodTVB M dx (uAvg - uLeftTrace) (uAvg - uAvgL) (uAvgR - uAvg),
       minmodTVB M dx (uRightTrace - uAvg) (uAvg - uAvgL) (uAvgR - uAvg)) := rfl

@[grind =]
theorem tvbLimitedDiffs_apply (M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) :
    tvbLimitedDiffs M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace =
      (minmodTVB M dx (uAvg - uLeftTrace) (uAvg - uAvgL) (uAvgR - uAvg),
       minmodTVB M dx (uRightTrace - uAvg) (uAvg - uAvgL) (uAvgR - uAvg)) := rfl

@[simp, grind =]
theorem tvbLimitedDiffs_zero_eq_tvdLimitedDiffs
    (dx uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) :
    tvbLimitedDiffs 0 dx uAvgL uAvg uAvgR uLeftTrace uRightTrace =
      tvdLimitedDiffs uAvgL uAvg uAvgR uLeftTrace uRightTrace := by
  simp [tvbLimitedDiffs_def, tvdLimitedDiffs_def]

/-- Limited linear solution polynomial on the reference interval `[0, 1]`:
$u_h|_{\Omega_e}(\xi) = \overline{u}_e + \frac{d^- + d^+}{2}(2\xi - 1)$. -/
noncomputable def limitedLinearPoly (uAvg dm dp : ℝ) : ℝ[X] :=
  Polynomial.C uAvg + Polynomial.C ((dm + dp) / 2) * (Polynomial.C (2 : ℝ) * Polynomial.X - 1)

theorem limitedLinearPoly_def (uAvg dm dp : ℝ) :
    limitedLinearPoly uAvg dm dp =
      Polynomial.C uAvg +
        Polynomial.C ((dm + dp) / 2) * (Polynomial.C (2 : ℝ) * Polynomial.X - 1) := rfl

@[grind =]
theorem limitedLinearPoly_eval (uAvg dm dp ξ : ℝ) :
    (limitedLinearPoly uAvg dm dp).eval ξ = uAvg + ((dm + dp) / 2) * (2 * ξ - 1) := by
  simp [limitedLinearPoly_def]

@[simp] theorem limitedLinearPoly_eval_zero (uAvg dm dp : ℝ) :
    (limitedLinearPoly uAvg dm dp).eval 0 = uAvg - (dm + dp) / 2 := by
  rw [limitedLinearPoly_eval]; ring

@[simp] theorem limitedLinearPoly_eval_one (uAvg dm dp : ℝ) :
    (limitedLinearPoly uAvg dm dp).eval 1 = uAvg + (dm + dp) / 2 := by
  rw [limitedLinearPoly_eval]; ring

@[simp] theorem limitedLinearPoly_eval_half (uAvg dm dp : ℝ) :
    (limitedLinearPoly uAvg dm dp).eval (2⁻¹ : ℝ) = uAvg := by
  rw [limitedLinearPoly_eval]; ring

/-- Every `limitedLinearPoly` has degree at most `1`. -/
theorem natDegree_limitedLinearPoly_le (uAvg dm dp : ℝ) :
    (limitedLinearPoly uAvg dm dp).natDegree ≤ 1 := by
  rw [limitedLinearPoly_def]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
    ((Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_sub_le _ _).trans
      (max_le ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le) (by simp)))))

/-- Zero limited differences produce the constant polynomial `Polynomial.C uAvg`. -/
theorem limitedLinearPoly_zero_zero (uAvg : ℝ) :
    limitedLinearPoly uAvg 0 0 = Polynomial.C uAvg := by simp [limitedLinearPoly_def]

/-- TVD-limited linear polynomial reconstructed from neighbor cell averages and cell traces. -/
noncomputable def tvdLimitedPoly (uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) : ℝ[X] :=
  let d := tvdLimitedDiffs uAvgL uAvg uAvgR uLeftTrace uRightTrace
  limitedLinearPoly uAvg d.1 d.2

theorem tvdLimitedPoly_def (uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) :
    tvdLimitedPoly uAvgL uAvg uAvgR uLeftTrace uRightTrace =
      let d := tvdLimitedDiffs uAvgL uAvg uAvgR uLeftTrace uRightTrace
      limitedLinearPoly uAvg d.1 d.2 := rfl

@[grind =]
theorem tvdLimitedPoly_eval (uAvgL uAvg uAvgR uLeftTrace uRightTrace ξ : ℝ) :
    (tvdLimitedPoly uAvgL uAvg uAvgR uLeftTrace uRightTrace).eval ξ =
      let d := tvdLimitedDiffs uAvgL uAvg uAvgR uLeftTrace uRightTrace
      uAvg + ((d.1 + d.2) / 2) * (2 * ξ - 1) := by
  rw [tvdLimitedPoly_def, limitedLinearPoly_eval]

theorem natDegree_tvdLimitedPoly_le (uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) :
    (tvdLimitedPoly uAvgL uAvg uAvgR uLeftTrace uRightTrace).natDegree ≤ 1 :=
  natDegree_limitedLinearPoly_le _ _ _

/-- TVB-limited linear polynomial reconstructed from neighbor cell averages and cell traces. -/
noncomputable def tvbLimitedPoly (M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) : ℝ[X] :=
  let d := tvbLimitedDiffs M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace
  limitedLinearPoly uAvg d.1 d.2

theorem tvbLimitedPoly_def (M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) :
    tvbLimitedPoly M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace =
      let d := tvbLimitedDiffs M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace
      limitedLinearPoly uAvg d.1 d.2 := rfl

@[grind =]
theorem tvbLimitedPoly_eval (M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace ξ : ℝ) :
    (tvbLimitedPoly M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace).eval ξ =
      let d := tvbLimitedDiffs M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace
      uAvg + ((d.1 + d.2) / 2) * (2 * ξ - 1) := by
  rw [tvbLimitedPoly_def, limitedLinearPoly_eval]

theorem natDegree_tvbLimitedPoly_le (M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) :
    (tvbLimitedPoly M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace).natDegree ≤ 1 :=
  natDegree_limitedLinearPoly_le _ _ _

@[simp, grind =]
theorem tvbLimitedPoly_zero_eq_tvdLimitedPoly
    (dx uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) :
    tvbLimitedPoly 0 dx uAvgL uAvg uAvgR uLeftTrace uRightTrace =
      tvdLimitedPoly uAvgL uAvg uAvgR uLeftTrace uRightTrace := by
  rw [tvbLimitedPoly_def, tvdLimitedPoly_def, tvbLimitedDiffs_zero_eq_tvdLimitedDiffs]

/-- A posteriori nodal TVD limiter on a unit quadrature rule `Q : Quadrature.UnitRule (N + 1)`:
computes cell average $\overline{u}_e = \sum_j w_j u_j$ and extrapolated traces via
`vandermondeLeft` / `vandermondeRight`, leaving `u` untouched when both differences pass
unclipped, and replacing `u` with nodal values of `tvdLimitedPoly` otherwise. -/
noncomputable def tvdLimitedNodalValues {N : ℕ} (Q : Quadrature.UnitRule (N + 1))
    (uAvgL uAvgR : ℝ) (u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  let uAvg := ∑ j : Fin (N + 1), Q.weights j * u j
  let uLeftTrace := vandermondeLeft Q.nodes ⬝ᵥ u
  let uRightTrace := vandermondeRight Q.nodes ⬝ᵥ u
  let d := tvdLimitedDiffs uAvgL uAvg uAvgR uLeftTrace uRightTrace
  if d.1 = uAvg - uLeftTrace ∧ d.2 = uRightTrace - uAvg then u
  else fun j ↦ (limitedLinearPoly uAvg d.1 d.2).eval (Q.nodes j)

theorem tvdLimitedNodalValues_def {N : ℕ} (Q : Quadrature.UnitRule (N + 1))
    (uAvgL uAvgR : ℝ) (u : Fin (N + 1) → ℝ) :
    tvdLimitedNodalValues Q uAvgL uAvgR u =
      let uAvg := ∑ j : Fin (N + 1), Q.weights j * u j
      let uLeftTrace := vandermondeLeft Q.nodes ⬝ᵥ u
      let uRightTrace := vandermondeRight Q.nodes ⬝ᵥ u
      let d := tvdLimitedDiffs uAvgL uAvg uAvgR uLeftTrace uRightTrace
      if d.1 = uAvg - uLeftTrace ∧ d.2 = uRightTrace - uAvg then u
      else fun j ↦ (limitedLinearPoly uAvg d.1 d.2).eval (Q.nodes j) := rfl

/-- A posteriori nodal TVB limiter on a unit quadrature rule `Q : Quadrature.UnitRule (N + 1)`
with TVB threshold parameter `M` and cell size `dx`. -/
noncomputable def tvbLimitedNodalValues {N : ℕ} (M dx : ℝ) (Q : Quadrature.UnitRule (N + 1))
    (uAvgL uAvgR : ℝ) (u : Fin (N + 1) → ℝ) : Fin (N + 1) → ℝ :=
  let uAvg := ∑ j : Fin (N + 1), Q.weights j * u j
  let uLeftTrace := vandermondeLeft Q.nodes ⬝ᵥ u
  let uRightTrace := vandermondeRight Q.nodes ⬝ᵥ u
  let d := tvbLimitedDiffs M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace
  if d.1 = uAvg - uLeftTrace ∧ d.2 = uRightTrace - uAvg then u
  else fun j ↦ (limitedLinearPoly uAvg d.1 d.2).eval (Q.nodes j)

theorem tvbLimitedNodalValues_def {N : ℕ} (M dx : ℝ) (Q : Quadrature.UnitRule (N + 1))
    (uAvgL uAvgR : ℝ) (u : Fin (N + 1) → ℝ) :
    tvbLimitedNodalValues M dx Q uAvgL uAvgR u =
      let uAvg := ∑ j : Fin (N + 1), Q.weights j * u j
      let uLeftTrace := vandermondeLeft Q.nodes ⬝ᵥ u
      let uRightTrace := vandermondeRight Q.nodes ⬝ᵥ u
      let d := tvbLimitedDiffs M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace
      if d.1 = uAvg - uLeftTrace ∧ d.2 = uRightTrace - uAvg then u
      else fun j ↦ (limitedLinearPoly uAvg d.1 d.2).eval (Q.nodes j) := rfl

@[simp, grind =]
theorem tvbLimitedNodalValues_zero_eq_tvdLimitedNodalValues {N : ℕ} (dx : ℝ)
    (Q : Quadrature.UnitRule (N + 1)) (uAvgL uAvgR : ℝ) (u : Fin (N + 1) → ℝ) :
    tvbLimitedNodalValues 0 dx Q uAvgL uAvgR u = tvdLimitedNodalValues Q uAvgL uAvgR u := by
  rw [tvbLimitedNodalValues_def, tvdLimitedNodalValues_def]; dsimp only
  rw [tvbLimitedDiffs_zero_eq_tvdLimitedDiffs]

end LimitedReconstruction

/-! ### 3. Cell-Average Conservation, Extremum Flatness, and Bounds -/

section CoreTheorems

/-- **Exact cell-average conservation on `[0, 1]`**:
$\int_0^1 \bigl(\overline{u} + \frac{d^- + d^+}{2}(2\xi - 1)\bigr)\,\mathrm{d}\xi = \overline{u}$.
-/
theorem intervalIntegral_limitedLinearPoly (uAvg dm dp : ℝ) :
    (∫ ξ in (0 : ℝ)..1, (limitedLinearPoly uAvg dm dp).eval ξ) = uAvg := by
  let c : ℝ := (dm + dp) / 2
  have hfun : ∀ ξ : ℝ, (limitedLinearPoly uAvg dm dp).eval ξ = uAvg + c * (2 * ξ - 1) :=
    fun ξ ↦ limitedLinearPoly_eval uAvg dm dp ξ
  simp_rw [hfun]
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ uAvg) MeasureTheory.volume 0 1 :=
    intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun ξ : ℝ ↦ c * (2 * ξ - 1)) MeasureTheory.volume 0 1 :=
    (continuous_const.mul
      ((continuous_const.mul continuous_id).sub continuous_const)).intervalIntegrable _ _
  have hlin : (∫ ξ in (0 : ℝ)..1, 2 * ξ - 1) = 0 := by
    have hsplit : (∫ ξ in (0 : ℝ)..1, 2 * ξ - 1) =
        (∫ ξ in (0 : ℝ)..1, 2 * ξ) - ∫ _ in (0 : ℝ)..1, (1 : ℝ) :=
      intervalIntegral.integral_sub (f := fun ξ ↦ 2 * ξ) (g := fun _ ↦ (1 : ℝ))
        ((continuous_const.mul continuous_id).intervalIntegrable _ _) intervalIntegrable_const
    rw [hsplit, intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
    norm_num
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul, hlin,
    mul_zero, add_zero, intervalIntegral.integral_const]
  norm_num

theorem intervalIntegral_tvdLimitedPoly (uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) :
    (∫ ξ in (0 : ℝ)..1, (tvdLimitedPoly uAvgL uAvg uAvgR uLeftTrace uRightTrace).eval ξ) =
      uAvg :=
  intervalIntegral_limitedLinearPoly _ _ _

theorem intervalIntegral_tvbLimitedPoly (M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) :
    (∫ ξ in (0 : ℝ)..1, (tvbLimitedPoly M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace).eval ξ) =
      uAvg :=
  intervalIntegral_limitedLinearPoly _ _ _

/-- **Quadrature cell-average conservation**: any unit quadrature rule exact of degree `1`
integrates `limitedLinearPoly uAvg dm dp` to `uAvg`. -/
theorem quadEval_limitedLinearPoly {n : ℕ} {Q : Quadrature.UnitRule n}
    (hQ : Q.IsExactOfDegree 1) (uAvg dm dp : ℝ) :
    Q.eval (fun ξ ↦ (limitedLinearPoly uAvg dm dp).eval ξ) = uAvg := by
  rw [hQ _ (natDegree_limitedLinearPoly_le uAvg dm dp), intervalIntegral_limitedLinearPoly]

/-- Exact cell-average conservation of `limitedLinearPoly` under `(N + 1)`-point Gauss–Legendre
quadrature for every `N ≥ 0`. -/
theorem quadEval_limitedLinearPoly_gaussLegendre (N : ℕ) (uAvg dm dp : ℝ) :
    (Quadrature.gaussLegendreUnitRule N).eval (fun ξ ↦ (limitedLinearPoly uAvg dm dp).eval ξ) =
      uAvg :=
  quadEval_limitedLinearPoly
    ((Quadrature.isExactOfDegree_gaussLegendreUnitRule N).mono (by omega)) uAvg dm dp

/-- Exact cell-average conservation of `limitedLinearPoly` under `(N + 1)`-point
Gauss–Lobatto–Legendre quadrature for every `1 ≤ N`. -/
theorem quadEval_limitedLinearPoly_gaussLobatto {N : ℕ} (hN : 1 ≤ N) (uAvg dm dp : ℝ) :
    (Quadrature.gaussLobattoUnitRule N).eval (fun ξ ↦ (limitedLinearPoly uAvg dm dp).eval ξ) =
      uAvg :=
  quadEval_limitedLinearPoly
    ((Quadrature.isExactOfDegree_gaussLobattoUnitRule hN).mono (by omega)) uAvg dm dp

/-- Discrete cell-average conservation for `tvdLimitedNodalValues` under any degree-`1` exact
quadrature rule `Q`. -/
theorem sum_weights_mul_tvdLimitedNodalValues {N : ℕ} {Q : Quadrature.UnitRule (N + 1)}
    (hQ : Q.IsExactOfDegree 1) (uAvgL uAvgR : ℝ) (u : Fin (N + 1) → ℝ) :
    ∑ j : Fin (N + 1), Q.weights j * tvdLimitedNodalValues Q uAvgL uAvgR u j =
      ∑ j : Fin (N + 1), Q.weights j * u j := by
  rw [tvdLimitedNodalValues_def]
  dsimp only
  split_ifs
  · rfl
  · simpa [Quadrature.UnitRule.eval_apply, smul_eq_mul] using quadEval_limitedLinearPoly hQ
      (∑ j : Fin (N + 1), Q.weights j * u j) _ _

/-- Discrete cell-average conservation for `tvbLimitedNodalValues` under any degree-`1` exact
quadrature rule `Q`. -/
theorem sum_weights_mul_tvbLimitedNodalValues {N : ℕ} {Q : Quadrature.UnitRule (N + 1)}
    (hQ : Q.IsExactOfDegree 1) (M dx uAvgL uAvgR : ℝ) (u : Fin (N + 1) → ℝ) :
    ∑ j : Fin (N + 1), Q.weights j * tvbLimitedNodalValues M dx Q uAvgL uAvgR u j =
      ∑ j : Fin (N + 1), Q.weights j * u j := by
  rw [tvbLimitedNodalValues_def]
  dsimp only
  split_ifs
  · rfl
  · simpa [Quadrature.UnitRule.eval_apply, smul_eq_mul] using quadEval_limitedLinearPoly hQ
      (∑ j : Fin (N + 1), Q.weights j * u j) _ _

/-- **Extremum flatness for TVD differences**: when `(uAvg - uAvgL) * (uAvgR - uAvg) ≤ 0`, both
limited differences vanish. -/
theorem tvdLimitedDiffs_eq_zero_of_extremum {uAvgL uAvg uAvgR : ℝ}
    (hext : (uAvg - uAvgL) * (uAvgR - uAvg) ≤ 0) (uLeftTrace uRightTrace : ℝ) :
    tvdLimitedDiffs uAvgL uAvg uAvgR uLeftTrace uRightTrace = (0, 0) := by
  rw [tvdLimitedDiffs_def, minmod3_eq_zero_of_mul_nonpos_bc hext,
    minmod3_eq_zero_of_mul_nonpos_bc hext]

/-- **Extremum flatness for TVD limited polynomial**: when `(uAvg - uAvgL) * (uAvgR - uAvg) ≤ 0`,
`tvdLimitedPoly` collapses to the constant polynomial `Polynomial.C uAvg`. -/
theorem tvdLimitedPoly_eq_const_of_extremum {uAvgL uAvg uAvgR : ℝ}
    (hext : (uAvg - uAvgL) * (uAvgR - uAvg) ≤ 0) (uLeftTrace uRightTrace : ℝ) :
    tvdLimitedPoly uAvgL uAvg uAvgR uLeftTrace uRightTrace = Polynomial.C uAvg := by
  rw [tvdLimitedPoly_def, tvdLimitedDiffs_eq_zero_of_extremum hext, limitedLinearPoly_zero_zero]

/-- At a cell-average extremum where at least one cell trace differs from the cell average,
`tvdLimitedNodalValues` clips to the constant cell average. -/
theorem tvdLimitedNodalValues_eq_const_of_extremum {N : ℕ} (Q : Quadrature.UnitRule (N + 1))
    {uAvgL uAvgR : ℝ} {u : Fin (N + 1) → ℝ}
    (hext : (∑ j : Fin (N + 1), Q.weights j * u j - uAvgL) *
      (uAvgR - ∑ j : Fin (N + 1), Q.weights j * u j) ≤ 0)
    (hne : vandermondeLeft Q.nodes ⬝ᵥ u ≠ ∑ j : Fin (N + 1), Q.weights j * u j ∨
      vandermondeRight Q.nodes ⬝ᵥ u ≠ ∑ j : Fin (N + 1), Q.weights j * u j) :
    tvdLimitedNodalValues Q uAvgL uAvgR u = fun _ ↦ ∑ j : Fin (N + 1), Q.weights j * u j := by
  rw [tvdLimitedNodalValues_def]
  dsimp only
  have hzero := tvdLimitedDiffs_eq_zero_of_extremum hext
    (vandermondeLeft Q.nodes ⬝ᵥ u) (vandermondeRight Q.nodes ⬝ᵥ u)
  have htrig : ¬ ((tvdLimitedDiffs uAvgL (∑ j : Fin (N + 1), Q.weights j * u j) uAvgR
      (vandermondeLeft Q.nodes ⬝ᵥ u) (vandermondeRight Q.nodes ⬝ᵥ u)).1 =
      (∑ j : Fin (N + 1), Q.weights j * u j) - vandermondeLeft Q.nodes ⬝ᵥ u ∧
      (tvdLimitedDiffs uAvgL (∑ j : Fin (N + 1), Q.weights j * u j) uAvgR
      (vandermondeLeft Q.nodes ⬝ᵥ u) (vandermondeRight Q.nodes ⬝ᵥ u)).2 =
      vandermondeRight Q.nodes ⬝ᵥ u - ∑ j : Fin (N + 1), Q.weights j * u j) := by
    rw [hzero]
    intro ⟨h1, h2⟩
    rcases hne with hL | hR
    · exact hL (by linarith)
    · exact hR (by linarith)
  rw [ite_eq_right htrig, hzero]
  ext j
  rw [limitedLinearPoly_zero_zero, Polynomial.eval_C]

/-- Pointwise bound on `[0, 1]` for `limitedLinearPoly` in terms of `|(dm + dp) / 2|`. -/
theorem limitedLinearPoly_eval_mem_Icc {uAvg dm dp ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    (limitedLinearPoly uAvg dm dp).eval ξ ∈
      Set.Icc (uAvg - |(dm + dp) / 2|) (uAvg + |(dm + dp) / 2|) := by
  rw [limitedLinearPoly_eval, Set.mem_Icc]
  have habs : |2 * ξ - 1| ≤ 1 := abs_le.mpr ⟨by linarith [hξ.1], by linarith [hξ.2]⟩
  have hmul : |((dm + dp) / 2) * (2 * ξ - 1)| ≤ |(dm + dp) / 2| := by
    rw [abs_mul]
    calc |(dm + dp) / 2| * |2 * ξ - 1| ≤ |(dm + dp) / 2| * 1 :=
          mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ = |(dm + dp) / 2| := mul_one _
  have hbd := abs_le.mp hmul
  exact ⟨by linarith [hbd.1], by linarith [hbd.2]⟩

/-- Every evaluation of `limitedLinearPoly uAvg dm dp` on `[0, 1]` is a convex combination of its
endpoint values at `0` and `1`, hence lies in `Set.uIcc (.eval 0) (.eval 1)`. -/
theorem limitedLinearPoly_eval_mem_uIcc {uAvg dm dp ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    (limitedLinearPoly uAvg dm dp).eval ξ ∈
      Set.uIcc ((limitedLinearPoly uAvg dm dp).eval 0) ((limitedLinearPoly uAvg dm dp).eval 1) := by
  rw [limitedLinearPoly_eval_zero, limitedLinearPoly_eval_one, limitedLinearPoly_eval]
  set r : ℝ := (dm + dp) / 2
  have hconv : uAvg + r * (2 * ξ - 1) = (1 - ξ) * (uAvg - r) + ξ * (uAvg + r) := by ring
  rw [hconv]
  rcases le_total (uAvg - r) (uAvg + r) with hle | hle
  · rw [Set.uIcc_of_le hle, Set.mem_Icc]
    exact ⟨by nlinarith [hξ.1, hξ.2], by nlinarith [hξ.1, hξ.2]⟩
  · rw [Set.uIcc_of_ge hle, Set.mem_Icc]
    exact ⟨by nlinarith [hξ.1, hξ.2], by nlinarith [hξ.1, hξ.2]⟩

private lemma minmod3_diffs_bounds_of_mono {uAvgL uAvg uAvgR d : ℝ}
    (hL : uAvgL ≤ uAvg) (hR : uAvg ≤ uAvgR) (t : ℝ)
    (hd : d = minmod3 t (uAvg - uAvgL) (uAvgR - uAvg)) :
    0 ≤ d ∧ d ≤ uAvg - uAvgL ∧ d ≤ uAvgR - uAvg := by
  rw [hd]
  exact ⟨minmod3_nonneg_of_nonneg_second (sub_nonneg.mpr hL),
    minmod3_le_second_of_nonneg (sub_nonneg.mpr hL),
    minmod3_le_third_of_nonneg (sub_nonneg.mpr hR)⟩

private lemma minmod3_diffs_bounds_of_anti {uAvgL uAvg uAvgR d : ℝ}
    (hL : uAvg ≤ uAvgL) (hR : uAvgR ≤ uAvg) (t : ℝ)
    (hd : d = minmod3 t (uAvg - uAvgL) (uAvgR - uAvg)) :
    d ≤ 0 ∧ uAvg - uAvgL ≤ d ∧ uAvgR - uAvg ≤ d := by
  rw [hd]
  exact ⟨minmod3_nonpos_of_nonpos_second (sub_nonpos.mpr hL),
    minmod3_ge_second_of_nonpos (sub_nonpos.mpr hL),
    minmod3_ge_third_of_nonpos (sub_nonpos.mpr hR)⟩

private lemma minmod3_pm_mem_Icc {uAvgL uAvg uAvgR t d : ℝ}
    (hd : d = minmod3 t (uAvg - uAvgL) (uAvgR - uAvg)) :
    uAvg - d ∈ Set.Icc (min uAvgL (min uAvg uAvgR)) (max uAvgL (max uAvg uAvgR)) ∧
      uAvg + d ∈ Set.Icc (min uAvgL (min uAvg uAvgR)) (max uAvgL (max uAvg uAvgR)) := by
  have hmL : min uAvgL (min uAvg uAvgR) ≤ uAvgL := min_le_left _ _
  have hmC : min uAvgL (min uAvg uAvgR) ≤ uAvg := (min_le_right _ _).trans (min_le_left _ _)
  have hmR : min uAvgL (min uAvg uAvgR) ≤ uAvgR := (min_le_right _ _).trans (min_le_right _ _)
  have hML : uAvgL ≤ max uAvgL (max uAvg uAvgR) := le_max_left _ _
  have hMC : uAvg ≤ max uAvgL (max uAvg uAvgR) := (le_max_left _ _).trans (le_max_right _ _)
  have hMR : uAvgR ≤ max uAvgL (max uAvg uAvgR) := (le_max_right _ _).trans (le_max_right _ _)
  rcases le_total uAvgL uAvg with h1 | h1 <;> rcases le_total uAvg uAvgR with h2 | h2
  · obtain ⟨h0, hd1, hd2⟩ := minmod3_diffs_bounds_of_mono h1 h2 t hd
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · have hzero : d = 0 := by
      rw [hd]
      exact minmod3_eq_zero_of_mul_nonpos_bc
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr h2))
    rw [hzero, sub_zero, add_zero]
    exact ⟨⟨hmC, hMC⟩, ⟨hmC, hMC⟩⟩
  · have hzero : d = 0 := by
      rw [hd]
      exact minmod3_eq_zero_of_mul_nonpos_bc
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) (sub_nonneg.mpr h2))
    rw [hzero, sub_zero, add_zero]
    exact ⟨⟨hmC, hMC⟩, ⟨hmC, hMC⟩⟩
  · obtain ⟨h0, hd1, hd2⟩ := minmod3_diffs_bounds_of_anti h1 h2 t hd
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- **Cockburn–Shu monotone left-trace bound**: when `uAvgL ≤ uAvg ≤ uAvgR`, the left boundary
trace of `tvdLimitedPoly` at `ξ = 0` lies in `[uAvgL, uAvg]`. -/
theorem tvdLimitedPoly_eval_zero_mem_Icc_of_mono {uAvgL uAvg uAvgR : ℝ}
    (hL : uAvgL ≤ uAvg) (hR : uAvg ≤ uAvgR) (uLeftTrace uRightTrace : ℝ) :
    (tvdLimitedPoly uAvgL uAvg uAvgR uLeftTrace uRightTrace).eval 0 ∈ Set.Icc uAvgL uAvg := by
  rw [tvdLimitedPoly_def, limitedLinearPoly_eval_zero, tvdLimitedDiffs_def]
  dsimp only
  obtain ⟨hm0, hmL, _⟩ := minmod3_diffs_bounds_of_mono hL hR (uAvg - uLeftTrace) rfl
  obtain ⟨hp0, hpL, _⟩ := minmod3_diffs_bounds_of_mono hL hR (uRightTrace - uAvg) rfl
  exact ⟨by linarith, by linarith⟩

/-- **Cockburn–Shu monotone right-trace bound**: when `uAvgL ≤ uAvg ≤ uAvgR`, the right boundary
trace of `tvdLimitedPoly` at `ξ = 1` lies in `[uAvg, uAvgR]`. -/
theorem tvdLimitedPoly_eval_one_mem_Icc_of_mono {uAvgL uAvg uAvgR : ℝ}
    (hL : uAvgL ≤ uAvg) (hR : uAvg ≤ uAvgR) (uLeftTrace uRightTrace : ℝ) :
    (tvdLimitedPoly uAvgL uAvg uAvgR uLeftTrace uRightTrace).eval 1 ∈ Set.Icc uAvg uAvgR := by
  rw [tvdLimitedPoly_def, limitedLinearPoly_eval_one, tvdLimitedDiffs_def]
  dsimp only
  obtain ⟨hm0, _, hmR⟩ := minmod3_diffs_bounds_of_mono hL hR (uAvg - uLeftTrace) rfl
  obtain ⟨hp0, _, hpR⟩ := minmod3_diffs_bounds_of_mono hL hR (uRightTrace - uAvg) rfl
  exact ⟨by linarith, by linarith⟩

/-- **Cockburn–Shu monotone range bound**: when `uAvgL ≤ uAvg ≤ uAvgR`, all values of
`tvdLimitedPoly` on `[0, 1]` lie in `[uAvgL, uAvgR]`. -/
theorem tvdLimitedPoly_eval_mem_Icc_of_mono {uAvgL uAvg uAvgR : ℝ}
    (hL : uAvgL ≤ uAvg) (hR : uAvg ≤ uAvgR) (uLeftTrace uRightTrace : ℝ)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    (tvdLimitedPoly uAvgL uAvg uAvgR uLeftTrace uRightTrace).eval ξ ∈ Set.Icc uAvgL uAvgR := by
  have h0 := tvdLimitedPoly_eval_zero_mem_Icc_of_mono hL hR uLeftTrace uRightTrace
  have h1 := tvdLimitedPoly_eval_one_mem_Icc_of_mono hL hR uLeftTrace uRightTrace
  rw [tvdLimitedPoly_def] at h0 h1 ⊢
  exact Set.uIcc_subset_Icc ⟨h0.1, h0.2.trans hR⟩ ⟨hL.trans h1.1, h1.2⟩
    (limitedLinearPoly_eval_mem_uIcc hξ)

/-- Decreasing monotone left-trace bound: when `uAvgR ≤ uAvg ≤ uAvgL`, the left boundary trace at
`ξ = 0` lies in `[uAvg, uAvgL]`. -/
theorem tvdLimitedPoly_eval_zero_mem_Icc_of_anti {uAvgL uAvg uAvgR : ℝ}
    (hL : uAvg ≤ uAvgL) (hR : uAvgR ≤ uAvg) (uLeftTrace uRightTrace : ℝ) :
    (tvdLimitedPoly uAvgL uAvg uAvgR uLeftTrace uRightTrace).eval 0 ∈ Set.Icc uAvg uAvgL := by
  rw [tvdLimitedPoly_def, limitedLinearPoly_eval_zero, tvdLimitedDiffs_def]
  dsimp only
  obtain ⟨hm0, hmL, _⟩ := minmod3_diffs_bounds_of_anti hL hR (uAvg - uLeftTrace) rfl
  obtain ⟨hp0, hpL, _⟩ := minmod3_diffs_bounds_of_anti hL hR (uRightTrace - uAvg) rfl
  exact ⟨by linarith, by linarith⟩

/-- Decreasing monotone right-trace bound: when `uAvgR ≤ uAvg ≤ uAvgL`, the right boundary trace at
`ξ = 1` lies in `[uAvgR, uAvg]`. -/
theorem tvdLimitedPoly_eval_one_mem_Icc_of_anti {uAvgL uAvg uAvgR : ℝ}
    (hL : uAvg ≤ uAvgL) (hR : uAvgR ≤ uAvg) (uLeftTrace uRightTrace : ℝ) :
    (tvdLimitedPoly uAvgL uAvg uAvgR uLeftTrace uRightTrace).eval 1 ∈ Set.Icc uAvgR uAvg := by
  rw [tvdLimitedPoly_def, limitedLinearPoly_eval_one, tvdLimitedDiffs_def]
  dsimp only
  obtain ⟨hm0, _, hmR⟩ := minmod3_diffs_bounds_of_anti hL hR (uAvg - uLeftTrace) rfl
  obtain ⟨hp0, _, hpR⟩ := minmod3_diffs_bounds_of_anti hL hR (uRightTrace - uAvg) rfl
  exact ⟨by linarith, by linarith⟩

/-- Decreasing monotone range bound: when `uAvgR ≤ uAvg ≤ uAvgL`, all values of `tvdLimitedPoly`
on `[0, 1]` lie in `[uAvgR, uAvgL]`. -/
theorem tvdLimitedPoly_eval_mem_Icc_of_anti {uAvgL uAvg uAvgR : ℝ}
    (hL : uAvg ≤ uAvgL) (hR : uAvgR ≤ uAvg) (uLeftTrace uRightTrace : ℝ)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    (tvdLimitedPoly uAvgL uAvg uAvgR uLeftTrace uRightTrace).eval ξ ∈ Set.Icc uAvgR uAvgL := by
  have h0 := tvdLimitedPoly_eval_zero_mem_Icc_of_anti hL hR uLeftTrace uRightTrace
  have h1 := tvdLimitedPoly_eval_one_mem_Icc_of_anti hL hR uLeftTrace uRightTrace
  rw [tvdLimitedPoly_def] at h0 h1 ⊢
  exact Set.uIcc_subset_Icc ⟨hR.trans h0.1, h0.2⟩ ⟨h1.1, h1.2.trans hL⟩
    (limitedLinearPoly_eval_mem_uIcc hξ)

/-- **General Cockburn–Shu TVDM interval bound**: for arbitrary neighbor cell averages, all values
of `tvdLimitedPoly` on `[0, 1]` (and in particular boundary traces at `0` and `1`) lie in
`[min uAvgL (min uAvg uAvgR), max uAvgL (max uAvg uAvgR)]`. -/
theorem tvdLimitedPoly_eval_mem_Icc (uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ)
    {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    (tvdLimitedPoly uAvgL uAvg uAvgR uLeftTrace uRightTrace).eval ξ ∈
      Set.Icc (min uAvgL (min uAvg uAvgR)) (max uAvgL (max uAvg uAvgR)) := by
  obtain ⟨hm0, hm1⟩ := minmod3_pm_mem_Icc (uAvgL := uAvgL) (uAvg := uAvg) (uAvgR := uAvgR)
    (t := uAvg - uLeftTrace) rfl
  obtain ⟨hp0, hp1⟩ := minmod3_pm_mem_Icc (uAvgL := uAvgL) (uAvg := uAvg) (uAvgR := uAvgR)
    (t := uRightTrace - uAvg) rfl
  have h0 : (tvdLimitedPoly uAvgL uAvg uAvgR uLeftTrace uRightTrace).eval 0 ∈
      Set.Icc (min uAvgL (min uAvg uAvgR)) (max uAvgL (max uAvg uAvgR)) := by
    rw [tvdLimitedPoly_def, limitedLinearPoly_eval_zero, tvdLimitedDiffs_def, Set.mem_Icc]
    dsimp only
    exact ⟨by linarith [hm0.1, hp0.1], by linarith [hm0.2, hp0.2]⟩
  have h1 : (tvdLimitedPoly uAvgL uAvg uAvgR uLeftTrace uRightTrace).eval 1 ∈
      Set.Icc (min uAvgL (min uAvg uAvgR)) (max uAvgL (max uAvg uAvgR)) := by
    rw [tvdLimitedPoly_def, limitedLinearPoly_eval_one, tvdLimitedDiffs_def, Set.mem_Icc]
    dsimp only
    exact ⟨by linarith [hm1.1, hp1.1], by linarith [hm1.2, hp1.2]⟩
  rw [tvdLimitedPoly_def] at h0 h1 ⊢
  exact Set.uIcc_subset_Icc h0 h1 (limitedLinearPoly_eval_mem_uIcc hξ)

theorem tvdLimitedPoly_eval_zero_mem_Icc (uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) :
    (tvdLimitedPoly uAvgL uAvg uAvgR uLeftTrace uRightTrace).eval 0 ∈
      Set.Icc (min uAvgL (min uAvg uAvgR)) (max uAvgL (max uAvg uAvgR)) :=
  tvdLimitedPoly_eval_mem_Icc uAvgL uAvg uAvgR uLeftTrace uRightTrace ⟨le_rfl, zero_le_one⟩

theorem tvdLimitedPoly_eval_one_mem_Icc (uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) :
    (tvdLimitedPoly uAvgL uAvg uAvgR uLeftTrace uRightTrace).eval 1 ∈
      Set.Icc (min uAvgL (min uAvg uAvgR)) (max uAvgL (max uAvg uAvgR)) :=
  tvdLimitedPoly_eval_mem_Icc uAvgL uAvg uAvgR uLeftTrace uRightTrace ⟨zero_le_one, le_rfl⟩

/-- **Cockburn–Shu boundary-trace preservation for `tvdLimitedNodalValues`**: for `1 ≤ N` and
injective nodes `Q.nodes`, the extrapolated left boundary trace of `tvdLimitedNodalValues` lies in
`[min uAvgL (min uAvg uAvgR), max uAvgL (max uAvg uAvgR)]`. -/
theorem vandermondeLeft_tvdLimitedNodalValues_mem_Icc {N : ℕ} (hN : 1 ≤ N)
    {Q : Quadrature.UnitRule (N + 1)} (hξ : Function.Injective Q.nodes)
    (uAvgL uAvgR : ℝ) (u : Fin (N + 1) → ℝ) :
    vandermondeLeft Q.nodes ⬝ᵥ tvdLimitedNodalValues Q uAvgL uAvgR u ∈
      Set.Icc (min uAvgL (min (∑ j : Fin (N + 1), Q.weights j * u j) uAvgR))
        (max uAvgL (max (∑ j : Fin (N + 1), Q.weights j * u j) uAvgR)) := by
  rw [tvdLimitedNodalValues_def]; dsimp only
  set uAvg := ∑ j : Fin (N + 1), Q.weights j * u j
  set uL := vandermondeLeft Q.nodes ⬝ᵥ u
  set uR := vandermondeRight Q.nodes ⬝ᵥ u
  set d := tvdLimitedDiffs uAvgL uAvg uAvgR uL uR
  split_ifs with htrig
  · rw [show vandermondeLeft Q.nodes ⬝ᵥ u = uAvg - d.1 by linarith [htrig.1]]
    exact (minmod3_pm_mem_Icc (uAvgL := uAvgL) (uAvg := uAvg) (uAvgR := uAvgR)
      (t := uAvg - uL) rfl).1
  · rw [dotProduct_vandermondeLeft_poly hξ ((natDegree_limitedLinearPoly_le uAvg d.1 d.2).trans hN)]
    exact tvdLimitedPoly_eval_zero_mem_Icc uAvgL uAvg uAvgR uL uR

/-- **Cockburn–Shu right boundary-trace preservation for `tvdLimitedNodalValues`**: for `1 ≤ N`
and injective nodes `Q.nodes`, the extrapolated right boundary trace of `tvdLimitedNodalValues`
lies in `[min uAvgL (min uAvg uAvgR), max uAvgL (max uAvg uAvgR)]`. -/
theorem vandermondeRight_tvdLimitedNodalValues_mem_Icc {N : ℕ} (hN : 1 ≤ N)
    {Q : Quadrature.UnitRule (N + 1)} (hξ : Function.Injective Q.nodes)
    (uAvgL uAvgR : ℝ) (u : Fin (N + 1) → ℝ) :
    vandermondeRight Q.nodes ⬝ᵥ tvdLimitedNodalValues Q uAvgL uAvgR u ∈
      Set.Icc (min uAvgL (min (∑ j : Fin (N + 1), Q.weights j * u j) uAvgR))
        (max uAvgL (max (∑ j : Fin (N + 1), Q.weights j * u j) uAvgR)) := by
  rw [tvdLimitedNodalValues_def]; dsimp only
  set uAvg := ∑ j : Fin (N + 1), Q.weights j * u j
  set uL := vandermondeLeft Q.nodes ⬝ᵥ u
  set uR := vandermondeRight Q.nodes ⬝ᵥ u
  set d := tvdLimitedDiffs uAvgL uAvg uAvgR uL uR
  split_ifs with htrig
  · rw [show vandermondeRight Q.nodes ⬝ᵥ u = uAvg + d.2 by linarith [htrig.2]]
    exact (minmod3_pm_mem_Icc (uAvgL := uAvgL) (uAvg := uAvg) (uAvgR := uAvgR)
      (t := uR - uAvg) rfl).2
  · rw [dotProduct_vandermondeRight_poly hξ
      ((natDegree_limitedLinearPoly_le uAvg d.1 d.2).trans hN)]
    exact tvdLimitedPoly_eval_one_mem_Icc uAvgL uAvg uAvgR uL uR

/-- For any Lobatto rule (`Q.nodes 0 = 0`, `Q.nodes (Fin.last N) = 1`) with injective nodes,
`vandermondeLeft` and `vandermondeRight` extract the endpoint nodal values `u 0` and
`u (Fin.last N)`. -/
theorem vandermondeLeft_dotProduct_of_isLobatto {N : ℕ} {Q : Quadrature.UnitRule (N + 1)}
    (hLob : Q.IsLobatto) (hξ : Function.Injective Q.nodes) (u : Fin (N + 1) → ℝ) :
    vandermondeLeft Q.nodes ⬝ᵥ u = u 0 := by
  rw [dotProduct_vandermondeLeft_eq_nodalReconstruct, ← hLob.1,
    Lagrange.nodalReconstruct_node hξ u 0]

theorem vandermondeRight_dotProduct_of_isLobatto {N : ℕ} {Q : Quadrature.UnitRule (N + 1)}
    (hLob : Q.IsLobatto) (hξ : Function.Injective Q.nodes) (u : Fin (N + 1) → ℝ) :
    vandermondeRight Q.nodes ⬝ᵥ u = u (Fin.last N) := by
  rw [dotProduct_vandermondeRight_eq_nodalReconstruct, ← hLob.2,
    Lagrange.nodalReconstruct_node hξ u (Fin.last N)]

/-- **No clipping on monotone nondecreasing affine states**. -/
theorem tvdLimitedDiffs_affine_of_nonneg_le {uAvgL uAvg uAvgR s : ℝ}
    (hs : 0 ≤ s) (hL : s ≤ uAvg - uAvgL) (hR : s ≤ uAvgR - uAvg) :
    tvdLimitedDiffs uAvgL uAvg uAvgR (uAvg - s) (uAvg + s) = (s, s) := by
  rw [tvdLimitedDiffs_def, show uAvg - (uAvg - s) = s by ring,
    show uAvg + s - uAvg = s by ring, minmod3_eq_first_of_nonneg_le hs hL hR]

/-- **No clipping on monotone nonincreasing affine states**. -/
theorem tvdLimitedDiffs_affine_of_le_nonpos {uAvgL uAvg uAvgR s : ℝ}
    (hs : s ≤ 0) (hL : uAvg - uAvgL ≤ s) (hR : uAvgR - uAvg ≤ s) :
    tvdLimitedDiffs uAvgL uAvg uAvgR (uAvg - s) (uAvg + s) = (s, s) := by
  rw [tvdLimitedDiffs_def, show uAvg - (uAvg - s) = s by ring,
    show uAvg + s - uAvg = s by ring, minmod3_eq_first_of_le_nonpos hs hL hR]

/-- **No clipping on uniform-grid affine states**: for any `uAvg, s : ℝ` and neighbor cell
averages `uAvg - 2 * s, uAvg + 2 * s`, `tvdLimitedDiffs` recovers `(s, s)` without clipping. -/
theorem tvdLimitedDiffs_uniform_affine (uAvg s : ℝ) :
    tvdLimitedDiffs (uAvg - 2 * s) uAvg (uAvg + 2 * s) (uAvg - s) (uAvg + s) = (s, s) := by
  rcases le_total 0 s with hs | hs
  · exact tvdLimitedDiffs_affine_of_nonneg_le hs (by linarith) (by linarith)
  · exact tvdLimitedDiffs_affine_of_le_nonpos hs (by linarith) (by linarith)

theorem tvdLimitedPoly_uniform_affine (uAvg s : ℝ) :
    tvdLimitedPoly (uAvg - 2 * s) uAvg (uAvg + 2 * s) (uAvg - s) (uAvg + s) =
      limitedLinearPoly uAvg s s := by rw [tvdLimitedPoly_def, tvdLimitedDiffs_uniform_affine]

/-- **No clipping of `tvdLimitedNodalValues` on monotone affine states**: for `1 ≤ N`, injective
nodes, and degree-`1` exact quadrature `Q`, any affine nodal state `a + s * (2 * Q.nodes j - 1)`
compatible with monotone neighbor jumps is preserved identically by `tvdLimitedNodalValues`. -/
theorem tvdLimitedNodalValues_affine_eq_self {N : ℕ} (hN : 1 ≤ N)
    {Q : Quadrature.UnitRule (N + 1)} (hξ : Function.Injective Q.nodes)
    (hQ : Q.IsExactOfDegree 1) (uAvgL uAvgR a s : ℝ)
    (hmono : (0 ≤ s ∧ s ≤ a - uAvgL ∧ s ≤ uAvgR - a) ∨
      (s ≤ 0 ∧ a - uAvgL ≤ s ∧ uAvgR - a ≤ s)) :
    let u : Fin (N + 1) → ℝ := fun j ↦ (limitedLinearPoly a s s).eval (Q.nodes j)
    tvdLimitedNodalValues Q uAvgL uAvgR u = u := by
  intro u
  have huAvg : ∑ j : Fin (N + 1), Q.weights j * u j = a := by
    simpa [u, Quadrature.UnitRule.eval_apply, smul_eq_mul] using quadEval_limitedLinearPoly hQ a s s
  have huL : vandermondeLeft Q.nodes ⬝ᵥ u = a - s := by
    have hp := dotProduct_vandermondeLeft_poly hξ
      ((natDegree_limitedLinearPoly_le a s s).trans hN) (p := limitedLinearPoly a s s)
    rw [limitedLinearPoly_eval_zero] at hp; simpa [u] using hp
  have huR : vandermondeRight Q.nodes ⬝ᵥ u = a + s := by
    have hp := dotProduct_vandermondeRight_poly hξ
      ((natDegree_limitedLinearPoly_le a s s).trans hN) (p := limitedLinearPoly a s s)
    rw [limitedLinearPoly_eval_one] at hp; simpa [u] using hp
  have hdiffs : tvdLimitedDiffs uAvgL a uAvgR (a - s) (a + s) = (s, s) := by
    rcases hmono with ⟨hs, hL, hR⟩ | ⟨hs, hL, hR⟩
    · exact tvdLimitedDiffs_affine_of_nonneg_le hs hL hR
    · exact tvdLimitedDiffs_affine_of_le_nonpos hs hL hR
  rw [tvdLimitedNodalValues_def]; dsimp only
  rw [huAvg, huL, huR, hdiffs, ite_eq_left ⟨by ring, by ring⟩]

/-- **TVB amplitude bound**: each component of `tvbLimitedDiffs` is bounded in magnitude by
`max (M * dx ^ 2) (min |uAvg - uAvgL| |uAvgR - uAvg|)` and by the corresponding raw cell
variation. -/
theorem tvbLimitedDiffs_abs_le (M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) :
    let d := tvbLimitedDiffs M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace
    |d.1| ≤ max (M * dx ^ 2) (min |uAvg - uAvgL| |uAvgR - uAvg|) ∧
      |d.2| ≤ max (M * dx ^ 2) (min |uAvg - uAvgL| |uAvgR - uAvg|) ∧
      |d.1| ≤ |uAvg - uLeftTrace| ∧ |d.2| ≤ |uRightTrace - uAvg| := by
  rw [tvbLimitedDiffs_def]
  exact ⟨abs_minmodTVB_le_max _ _ _ _ _, abs_minmodTVB_le_max _ _ _ _ _,
    abs_minmodTVB_le_first _ _ _ _ _, abs_minmodTVB_le_first _ _ _ _ _⟩

private lemma minmodTVB_pm_mem_Icc {M dx uAvgL uAvg uAvgR t d : ℝ} (hM : 0 ≤ M)
    (hd : d = minmodTVB M dx t (uAvg - uAvgL) (uAvgR - uAvg)) :
    uAvg - d ∈ Set.Icc (min uAvgL (min uAvg uAvgR) - M * dx ^ 2)
        (max uAvgL (max uAvg uAvgR) + M * dx ^ 2) ∧
      uAvg + d ∈ Set.Icc (min uAvgL (min uAvg uAvgR) - M * dx ^ 2)
        (max uAvgL (max uAvg uAvgR) + M * dx ^ 2) := by
  have hm_le : min uAvgL (min uAvg uAvgR) ≤ uAvg := (min_le_right _ _).trans (min_le_left _ _)
  have hM_ge : uAvg ≤ max uAvgL (max uAvg uAvgR) := (le_max_left _ _).trans (le_max_right _ _)
  have hε : 0 ≤ M * dx ^ 2 := mul_nonneg hM (sq_nonneg dx)
  rw [hd, minmodTVB_apply]
  split_ifs with h
  · have hbd := abs_le.mp h
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · obtain ⟨h0, h1⟩ := minmod3_pm_mem_Icc (uAvgL := uAvgL) (uAvg := uAvg) (uAvgR := uAvgR)
      (t := t) rfl
    exact ⟨⟨by linarith [h0.1, hε], by linarith [h0.2, hε]⟩,
      ⟨by linarith [h1.1, hε], by linarith [h1.2, hε]⟩⟩

/-- **TVB bound preservation**: for `0 ≤ M`, all values of `tvbLimitedPoly` on `[0, 1]` stay
within `M * dx ^ 2` of `[min uAvgL (min uAvg uAvgR), max uAvgL (max uAvg uAvgR)]`. -/
theorem tvbLimitedPoly_eval_mem_Icc {M : ℝ} (hM : 0 ≤ M)
    (dx uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ) {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    (tvbLimitedPoly M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace).eval ξ ∈
      Set.Icc (min uAvgL (min uAvg uAvgR) - M * dx ^ 2)
        (max uAvgL (max uAvg uAvgR) + M * dx ^ 2) := by
  obtain ⟨hm0, hm1⟩ := minmodTVB_pm_mem_Icc (dx := dx) (uAvgL := uAvgL) (uAvg := uAvg)
    (uAvgR := uAvgR) (t := uAvg - uLeftTrace) hM rfl
  obtain ⟨hp0, hp1⟩ := minmodTVB_pm_mem_Icc (dx := dx) (uAvgL := uAvgL) (uAvg := uAvg)
    (uAvgR := uAvgR) (t := uRightTrace - uAvg) hM rfl
  have h0 : (tvbLimitedPoly M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace).eval 0 ∈
      Set.Icc (min uAvgL (min uAvg uAvgR) - M * dx ^ 2)
        (max uAvgL (max uAvg uAvgR) + M * dx ^ 2) := by
    rw [tvbLimitedPoly_def, limitedLinearPoly_eval_zero, tvbLimitedDiffs_def, Set.mem_Icc]
    dsimp only; exact ⟨by linarith [hm0.1, hp0.1], by linarith [hm0.2, hp0.2]⟩
  have h1 : (tvbLimitedPoly M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace).eval 1 ∈
      Set.Icc (min uAvgL (min uAvg uAvgR) - M * dx ^ 2)
        (max uAvgL (max uAvg uAvgR) + M * dx ^ 2) := by
    rw [tvbLimitedPoly_def, limitedLinearPoly_eval_one, tvbLimitedDiffs_def, Set.mem_Icc]
    dsimp only; exact ⟨by linarith [hm1.1, hp1.1], by linarith [hm1.2, hp1.2]⟩
  rw [tvbLimitedPoly_def] at h0 h1 ⊢
  exact Set.uIcc_subset_Icc h0 h1 (limitedLinearPoly_eval_mem_uIcc hξ)

/-- **TVB smooth-extremum preservation**: when both boundary jumps lie within the `M * dx ^ 2`
threshold, `tvbLimitedDiffs` leaves both differences unmodified (even at extrema). -/
theorem tvbLimitedDiffs_eq_of_abs_le {M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace : ℝ}
    (hm : |uAvg - uLeftTrace| ≤ M * dx ^ 2) (hp : |uRightTrace - uAvg| ≤ M * dx ^ 2) :
    tvbLimitedDiffs M dx uAvgL uAvg uAvgR uLeftTrace uRightTrace =
      (uAvg - uLeftTrace, uRightTrace - uAvg) := by
  rw [tvbLimitedDiffs_def, minmodTVB_eq_self_of_abs_le hm, minmodTVB_eq_self_of_abs_le hp]

/-- When both boundary jumps lie within `M * dx ^ 2`, `tvbLimitedNodalValues` keeps `u`
unmodified. -/
theorem tvbLimitedNodalValues_eq_self_of_abs_le {N : ℕ} (M dx : ℝ)
    (Q : Quadrature.UnitRule (N + 1)) (uAvgL uAvgR : ℝ) (u : Fin (N + 1) → ℝ)
    (hm : |(∑ j : Fin (N + 1), Q.weights j * u j) - vandermondeLeft Q.nodes ⬝ᵥ u| ≤
      M * dx ^ 2)
    (hp : |vandermondeRight Q.nodes ⬝ᵥ u - ∑ j : Fin (N + 1), Q.weights j * u j| ≤
      M * dx ^ 2) :
    tvbLimitedNodalValues M dx Q uAvgL uAvgR u = u := by
  rw [tvbLimitedNodalValues_def]; dsimp only
  rw [tvbLimitedDiffs_eq_of_abs_le hm hp, ite_eq_left ⟨rfl, rfl⟩]

/-- **TVB left boundary-trace bound for `tvbLimitedNodalValues`**: for `0 ≤ M`, `1 ≤ N`, and
injective nodes, the extrapolated left boundary trace stays within `M * dx ^ 2` of
`[min uAvgL (min uAvg uAvgR), max uAvgL (max uAvg uAvgR)]`. -/
theorem vandermondeLeft_tvbLimitedNodalValues_mem_Icc {N : ℕ} (hN : 1 ≤ N) {M : ℝ} (hM : 0 ≤ M)
    (dx : ℝ) {Q : Quadrature.UnitRule (N + 1)} (hξ : Function.Injective Q.nodes)
    (uAvgL uAvgR : ℝ) (u : Fin (N + 1) → ℝ) :
    vandermondeLeft Q.nodes ⬝ᵥ tvbLimitedNodalValues M dx Q uAvgL uAvgR u ∈
      Set.Icc (min uAvgL (min (∑ j : Fin (N + 1), Q.weights j * u j) uAvgR) - M * dx ^ 2)
        (max uAvgL (max (∑ j : Fin (N + 1), Q.weights j * u j) uAvgR) + M * dx ^ 2) := by
  rw [tvbLimitedNodalValues_def]; dsimp only
  set uAvg := ∑ j : Fin (N + 1), Q.weights j * u j
  set uL := vandermondeLeft Q.nodes ⬝ᵥ u
  set uR := vandermondeRight Q.nodes ⬝ᵥ u
  set d := tvbLimitedDiffs M dx uAvgL uAvg uAvgR uL uR
  split_ifs with htrig
  · rw [show vandermondeLeft Q.nodes ⬝ᵥ u = uAvg - d.1 by linarith [htrig.1]]
    exact (minmodTVB_pm_mem_Icc (dx := dx) (uAvgL := uAvgL) (uAvg := uAvg) (uAvgR := uAvgR)
      (t := uAvg - uL) hM rfl).1
  · rw [dotProduct_vandermondeLeft_poly hξ ((natDegree_limitedLinearPoly_le uAvg d.1 d.2).trans hN)]
    exact tvbLimitedPoly_eval_mem_Icc hM dx uAvgL uAvg uAvgR uL uR ⟨le_rfl, zero_le_one⟩

/-- **TVB right boundary-trace bound for `tvbLimitedNodalValues`**: for `0 ≤ M`, `1 ≤ N`, and
injective nodes, the extrapolated right boundary trace stays within `M * dx ^ 2` of
`[min uAvgL (min uAvg uAvgR), max uAvgL (max uAvg uAvgR)]`. -/
theorem vandermondeRight_tvbLimitedNodalValues_mem_Icc {N : ℕ} (hN : 1 ≤ N) {M : ℝ} (hM : 0 ≤ M)
    (dx : ℝ) {Q : Quadrature.UnitRule (N + 1)} (hξ : Function.Injective Q.nodes)
    (uAvgL uAvgR : ℝ) (u : Fin (N + 1) → ℝ) :
    vandermondeRight Q.nodes ⬝ᵥ tvbLimitedNodalValues M dx Q uAvgL uAvgR u ∈
      Set.Icc (min uAvgL (min (∑ j : Fin (N + 1), Q.weights j * u j) uAvgR) - M * dx ^ 2)
        (max uAvgL (max (∑ j : Fin (N + 1), Q.weights j * u j) uAvgR) + M * dx ^ 2) := by
  rw [tvbLimitedNodalValues_def]; dsimp only
  set uAvg := ∑ j : Fin (N + 1), Q.weights j * u j
  set uL := vandermondeLeft Q.nodes ⬝ᵥ u
  set uR := vandermondeRight Q.nodes ⬝ᵥ u
  set d := tvbLimitedDiffs M dx uAvgL uAvg uAvgR uL uR
  split_ifs with htrig
  · rw [show vandermondeRight Q.nodes ⬝ᵥ u = uAvg + d.2 by linarith [htrig.2]]
    exact (minmodTVB_pm_mem_Icc (dx := dx) (uAvgL := uAvgL) (uAvg := uAvg) (uAvgR := uAvgR)
      (t := uR - uAvg) hM rfl).2
  · rw [dotProduct_vandermondeRight_poly hξ
      ((natDegree_limitedLinearPoly_le uAvg d.1 d.2).trans hN)]
    exact tvbLimitedPoly_eval_mem_Icc hM dx uAvgL uAvg uAvgR uL uR ⟨zero_le_one, le_rfl⟩

end CoreTheorems

/-! ### 4. Positive and Negative Non-Vacuity Witnesses (`N = 1` GL and `N = 2` GLL) -/

section Witnesses

/-- **Positive witness on 2-point Gauss–Legendre (`N = 1`)**:
(1) exact quadrature conservation for any `limitedLinearPoly`,
(2) a nonconstant monotone affine state (`s = 1 / 2`) is preserved unclipped by
`tvdLimitedNodalValues`, and
(3) an oscillatory steep affine state (`a = 1, s = 3` with neighbor averages `0, 2`) triggers
limiting, conserves cell average `1`, and restores both boundary traces into `[0, 2]`. -/
theorem gl_one_tvd_witness :
    let Q := Quadrature.gaussLegendreUnitRule 1
    (∀ uAvg dm dp : ℝ, Q.eval (fun ξ ↦ (limitedLinearPoly uAvg dm dp).eval ξ) = uAvg) ∧
    (let uMono : Fin 2 → ℝ := fun j ↦ (limitedLinearPoly 1 (1 / 2) (1 / 2)).eval (Q.nodes j)
     uMono 0 ≠ uMono 1 ∧ tvdLimitedNodalValues Q 0 2 uMono = uMono ∧
       ∑ j : Fin 2, Q.weights j * uMono j = 1) ∧
    (let uOsc : Fin 2 → ℝ := fun j ↦ (limitedLinearPoly 1 3 3).eval (Q.nodes j)
     let uLim := tvdLimitedNodalValues Q 0 2 uOsc
     vandermondeLeft Q.nodes ⬝ᵥ uOsc = -2 ∧ vandermondeRight Q.nodes ⬝ᵥ uOsc = 4 ∧
       uLim ≠ uOsc ∧ ∑ j : Fin 2, Q.weights j * uLim j = 1 ∧
       vandermondeLeft Q.nodes ⬝ᵥ uLim ∈ Set.Icc (0 : ℝ) 2 ∧
       vandermondeRight Q.nodes ⬝ᵥ uLim ∈ Set.Icc (0 : ℝ) 2) := by
  refine ⟨quadEval_limitedLinearPoly_gaussLegendre 1, ?_, ?_⟩
  · have hQ : (Quadrature.gaussLegendreUnitRule 1).IsExactOfDegree 1 :=
      (Quadrature.isExactOfDegree_gaussLegendreUnitRule 1).mono (by omega)
    have hξ : Function.Injective (Quadrature.gaussLegendreUnitRule 1).nodes :=
      Quadrature.injective_gaussLegendreUnitNodes 1
    have hsm : StrictMono (Quadrature.gaussLegendreUnitRule 1).nodes :=
      Quadrature.strictMono_gaussLegendreUnitNodes 1
    have hne : (Quadrature.gaussLegendreUnitNodes 1 0) ≠ (Quadrature.gaussLegendreUnitNodes 1 1) :=
      (hsm (by decide : (0 : Fin 2) < 1)).ne
    have hu_ne : (limitedLinearPoly 1 (1 / 2) (1 / 2)).eval
          (Quadrature.gaussLegendreUnitNodes 1 0) ≠
        (limitedLinearPoly 1 (1 / 2) (1 / 2)).eval (Quadrature.gaussLegendreUnitNodes 1 1) := by
      simp only [limitedLinearPoly_eval]; intro h; exact hne (by linarith)
    have hkeep := tvdLimitedNodalValues_affine_eq_self (le_rfl : 1 ≤ 1) hξ hQ 0 2 1 (1 / 2)
      (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩)
    have havg : ∑ j : Fin 2, (Quadrature.gaussLegendreUnitRule 1).weights j *
        (limitedLinearPoly 1 (1 / 2) (1 / 2)).eval ((Quadrature.gaussLegendreUnitRule 1).nodes j) =
        1 := by
      simpa [Quadrature.UnitRule.eval_apply, smul_eq_mul] using
        quadEval_limitedLinearPoly_gaussLegendre 1 1 (1 / 2) (1 / 2)
    exact ⟨hu_ne, hkeep, havg⟩
  · set Q := Quadrature.gaussLegendreUnitRule 1
    have hQ : Q.IsExactOfDegree 1 :=
      (Quadrature.isExactOfDegree_gaussLegendreUnitRule 1).mono (by omega)
    have hξ : Function.Injective Q.nodes := Quadrature.injective_gaussLegendreUnitNodes 1
    let uOsc : Fin 2 → ℝ := fun j ↦ (limitedLinearPoly 1 3 3).eval (Q.nodes j)
    have huL : vandermondeLeft Q.nodes ⬝ᵥ uOsc = -2 := by
      have hp := dotProduct_vandermondeLeft_poly hξ
        ((natDegree_limitedLinearPoly_le 1 3 3).trans le_rfl) (p := limitedLinearPoly 1 3 3)
      rw [limitedLinearPoly_eval_zero] at hp; simpa [uOsc] using hp.trans (by norm_num)
    have huR : vandermondeRight Q.nodes ⬝ᵥ uOsc = 4 := by
      have hp := dotProduct_vandermondeRight_poly hξ
        ((natDegree_limitedLinearPoly_le 1 3 3).trans le_rfl) (p := limitedLinearPoly 1 3 3)
      rw [limitedLinearPoly_eval_one] at hp; simpa [uOsc] using hp.trans (by norm_num)
    have huAvg : ∑ j : Fin 2, Q.weights j * uOsc j = 1 := by
      simpa [uOsc, Quadrature.UnitRule.eval_apply, smul_eq_mul] using
        quadEval_limitedLinearPoly hQ 1 3 3
    have hcons : ∑ j : Fin 2, Q.weights j * tvdLimitedNodalValues Q 0 2 uOsc j = 1 := by
      rw [sum_weights_mul_tvdLimitedNodalValues hQ, huAvg]
    have hLmem := vandermondeLeft_tvdLimitedNodalValues_mem_Icc le_rfl hξ 0 2 uOsc
    have hRmem := vandermondeRight_tvdLimitedNodalValues_mem_Icc le_rfl hξ 0 2 uOsc
    rw [huAvg, show min (0 : ℝ) (min 1 2) = 0 by norm_num,
      show max (0 : ℝ) (max 1 2) = 2 by norm_num] at hLmem hRmem
    have hne : tvdLimitedNodalValues Q 0 2 uOsc ≠ uOsc := by
      intro heq; have hbad := heq ▸ hLmem; rw [huL, Set.mem_Icc] at hbad; norm_num at hbad
    exact ⟨huL, huR, hne, hcons, hLmem, hRmem⟩

/-- **Positive and TVD/TVB contrast witness on 3-point Gauss–Lobatto–Legendre (`N = 2`)**:
for the smooth quadratic bump $p(\xi) = 3\xi(1 - \xi)$ (cell average `1 / 2`, boundary traces `0`)
with neighbor averages `(0, 0)`:
(1) `gaussLobattoUnitRule 2` integrates `limitedLinearPoly` exactly,
(2) `tvdLimitedNodalValues` clips the smooth extremum to the constant `1 / 2` while conserving
cell average `1 / 2`, and
(3) `tvbLimitedNodalValues` with `M = 1, dx = 1` preserves the quadratic state unclipped and
satisfies the TVB bound `[-1, 3 / 2]`. -/
theorem gll_two_tvd_witness :
    let Q := Quadrature.gaussLobattoUnitRule 2
    let p : ℝ[X] := Polynomial.C 3 * Polynomial.X * (1 - Polynomial.X)
    let u : Fin 3 → ℝ := fun j ↦ p.eval (Q.nodes j)
    (∀ uAvg dm dp : ℝ, Q.eval (fun ξ ↦ (limitedLinearPoly uAvg dm dp).eval ξ) = uAvg) ∧
    (∑ j : Fin 3, Q.weights j * u j = 1 / 2) ∧
    (tvdLimitedNodalValues Q 0 0 u = fun _ ↦ 1 / 2) ∧
    (tvdLimitedNodalValues Q 0 0 u ≠ u) ∧
    (∑ j : Fin 3, Q.weights j * tvdLimitedNodalValues Q 0 0 u j = 1 / 2) ∧
    (tvbLimitedNodalValues 1 1 Q 0 0 u = u) ∧
    (∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      (tvbLimitedPoly 1 1 0 (1 / 2) 0 0 0).eval ξ ∈ Set.Icc (-1 : ℝ) (3 / 2)) := by
  set Q := Quadrature.gaussLobattoUnitRule 2
  let p : ℝ[X] := Polynomial.C 3 * Polynomial.X * (1 - Polynomial.X)
  let u : Fin 3 → ℝ := fun j ↦ p.eval (Q.nodes j)
  have hQ3 : Q.IsExactOfDegree 3 :=
    Quadrature.isExactOfDegree_gaussLobattoUnitRule (M := 2) (by decide)
  have hQ1 : Q.IsExactOfDegree 1 := hQ3.mono (by decide)
  have hξ : Function.Injective Q.nodes := Quadrature.injective_gaussLobattoUnitNodes 2
  have hLob : Q.IsLobatto := Quadrature.isLobatto_gaussLobattoUnitRule (by decide)
  have hp_deg : p.natDegree ≤ 2 := by
    have h1X : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp)
    have h3X : (Polynomial.C (3 : ℝ) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    exact Polynomial.natDegree_mul_le.trans (by omega)
  have hp_int : (∫ ξ in (0 : ℝ)..1, p.eval ξ) = 1 / 2 := by
    have hfun : ∀ ξ : ℝ, p.eval ξ = 3 * ξ - 3 * ξ ^ 2 := fun ξ ↦ by
      simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
        Polynomial.eval_one]; ring
    simp_rw [hfun]
    rw [intervalIntegral.integral_sub (f := fun ξ ↦ 3 * ξ) (g := fun ξ ↦ 3 * ξ ^ 2)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id, integral_pow]; norm_num
  have huAvg : ∑ j : Fin 3, Q.weights j * u j = 1 / 2 := by
    simpa [u, Quadrature.UnitRule.eval_apply, smul_eq_mul, hp_int] using
      hQ3 p (hp_deg.trans (by decide))
  have huL : vandermondeLeft Q.nodes ⬝ᵥ u = 0 := by
    rw [vandermondeLeft_dotProduct_of_isLobatto hLob hξ]; simp [u, p, hLob.1]
  have huR : vandermondeRight Q.nodes ⬝ᵥ u = 0 := by
    rw [vandermondeRight_dotProduct_of_isLobatto hLob hξ]
    change p.eval (Q.nodes (Fin.last 2)) = 0; rw [hLob.2]; simp [p]
  have hclip : tvdLimitedNodalValues Q 0 0 u = fun _ ↦ 1 / 2 := by
    have hext : (∑ j : Fin 3, Q.weights j * u j - 0) *
        (0 - ∑ j : Fin 3, Q.weights j * u j) ≤ 0 := by rw [huAvg]; norm_num
    have hne_trace : vandermondeLeft Q.nodes ⬝ᵥ u ≠ ∑ j : Fin 3, Q.weights j * u j ∨
        vandermondeRight Q.nodes ⬝ᵥ u ≠ ∑ j : Fin 3, Q.weights j * u j := by
      left; rw [huL, huAvg]; norm_num
    simpa [huAvg] using tvdLimitedNodalValues_eq_const_of_extremum Q hext hne_trace
  have hclip_ne : tvdLimitedNodalValues Q 0 0 u ≠ u := by
    intro heq; have h0 := congrFun heq 0; rw [hclip] at h0
    have hu0 : u 0 = 0 := by simp [u, p, hLob.1]
    rw [hu0] at h0; norm_num at h0
  have hcons : ∑ j : Fin 3, Q.weights j * tvdLimitedNodalValues Q 0 0 u j = 1 / 2 := by
    rw [sum_weights_mul_tvdLimitedNodalValues hQ1, huAvg]
  have htvb_keep : tvbLimitedNodalValues 1 1 Q 0 0 u = u :=
    tvbLimitedNodalValues_eq_self_of_abs_le 1 1 Q 0 0 u
      (by rw [huAvg, huL]; norm_num) (by rw [huAvg, huR]; norm_num)
  have htvb_bd : ∀ ξ ∈ Set.Icc (0 : ℝ) 1,
      (tvbLimitedPoly 1 1 0 (1 / 2) 0 0 0).eval ξ ∈ Set.Icc (-1 : ℝ) (3 / 2) := by
    intro ξ hξ_mem
    have hmem := tvbLimitedPoly_eval_mem_Icc (le_of_lt zero_lt_one) 1 0 (1 / 2) 0 0 0 hξ_mem
    rwa [show min (0 : ℝ) (min (1 / 2) 0) - 1 * 1 ^ 2 = -1 by norm_num,
      show max (0 : ℝ) (max (1 / 2) 0) + 1 * 1 ^ 2 = 3 / 2 by norm_num] at hmem
  exact ⟨quadEval_limitedLinearPoly_gaussLobatto (by decide), huAvg, hclip, hclip_ne, hcons,
    htvb_keep, htvb_bd⟩

/-- **Negative sharpness witness for `N = 0` GLL**: `gaussLobattoUnitRule 0` is not exact of
degree `1`, and fails to preserve the cell average of `limitedLinearPoly 0 1 1`. -/
theorem not_isExactOfDegree_one_gaussLobattoUnitRule_zero :
    ¬ (Quadrature.gaussLobattoUnitRule 0).IsExactOfDegree 1 ∧
      (Quadrature.gaussLobattoUnitRule 0).eval
        (fun ξ ↦ (limitedLinearPoly 0 1 1).eval ξ) ≠ 0 := by
  have hev : (Quadrature.gaussLobattoUnitRule 0).eval
      (fun ξ ↦ (limitedLinearPoly 0 1 1).eval ξ) = -1 := by
    have hw : (Quadrature.gaussLobattoUnitRule 0).weights 0 = 1 := by
      have h0 := (Quadrature.isExactOfDegree_interpolatoryUnitRule
        (Quadrature.injective_gaussLobattoUnitNodes 0)).sum_weights
      simp [Quadrature.gaussLobattoUnitRule_def] at h0 ⊢
    rw [Quadrature.UnitRule.eval_apply, Fin.sum_univ_one, Quadrature.gaussLobattoUnitRule_nodes,
      Quadrature.gaussLobattoUnitNodes_zero, limitedLinearPoly_eval, hw]; norm_num
  have hne : (Quadrature.gaussLobattoUnitRule 0).eval
      (fun ξ ↦ (limitedLinearPoly 0 1 1).eval ξ) ≠ 0 := by rw [hev]; norm_num
  refine ⟨fun hQ ↦ hne (quadEval_limitedLinearPoly hQ 0 1 1), hne⟩

/-- **Negative non-degeneracy witness for `tvdLimitedPoly`**: on strictly monotone data
`(uAvgL = 0, uAvg = 1, uAvgR = 2, uLeftTrace = 0, uRightTrace = 2)`, `tvdLimitedPoly` does not
collapse to the constant polynomial `Polynomial.C 1`. -/
theorem not_tvdLimitedPoly_eq_const_of_strictMono :
    tvdLimitedPoly 0 1 2 0 2 ≠ Polynomial.C 1 := by
  intro heq; have h0 := congrArg (Polynomial.eval 0) heq
  rw [tvdLimitedPoly_def, tvdLimitedDiffs_def,
    show (1 - (0 : ℝ)) = 1 by norm_num, show (2 - (1 : ℝ)) = 1 by norm_num,
    minmod3_self, limitedLinearPoly_eval_zero, Polynomial.eval_C] at h0; norm_num at h0

end Witnesses

end Papers.arxiv_2207_02954
