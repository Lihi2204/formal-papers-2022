module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Benjamin Decardi-Nelson and Jinfeng Liu, "An efficient implementation of graph-based invariant
set algorithm for constrained nonlinear dynamical systems", arXiv:2202.06111 (v1),
https://arxiv.org/abs/2202.06111. Original paper copyright (c) 2022 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
definitions, statements, and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2202_06111.AdaptiveSubdivision

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Counterexample to Convergence of Adaptive Subdivision with `N = 0` Neighbors

Explicit 2D `C^∞` counterexample showing that adaptive boundary-only subdivision (`N = 0` nearest
neighbors) in Section 3.3 of Benjamin Decardi-Nelson and Jinfeng Liu, *An efficient
implementation of graph-based invariant set algorithm for constrained nonlinear dynamical systems*
(`arXiv:2202.06111v1`, lines 428–433) can fail to converge to `R_X`:

Starting from the `3 × 3` unit-square partition `C₀` of `X = [0, 3]^2` with enlargement factor
`δ = 1/2` and neighbor count `N = 0`, an invariant outer annulus `A ⊆ R_X` covers all four
enlarged vertices of the central cell `B₁,₁ = [1, 2]^2` while the center `(3/2, 3/2)` maps to
itself and points in `(1, 2)^2 \ {(3/2, 3/2)}` are repelled out of `X`. Thus `B₁,₁` is never
flagged as a boundary cell and never subdivided, leaving `coveringDiam (C_k) ≥ √2` for all `k`
and `(5/4, 3/2) ∈ (⋂ k, coveringUnion C_k) \ R_X`.

## Main declarations

- `holeGridBox`: unit square cell `[i, i + 1] × [j, j + 1]` in `ℝ²`.
- `holeCounterRadial`, `holeCounterMap`: smooth `C^∞` radial-expanding vector field on `ℝ²`.
- `counterexample_adaptive_zero_neighbors_nonconvergent`: explicit `C^∞` witness showing
  non-convergence of `adaptiveGisIter` when `N = 0`.

## Source correspondence

- `main.tex` (`arXiv:2202.06111v1`), Section 3.3
  (lines 428–433) and Section 4.2 (lines 470–475).
-/

@[expose] public section

noncomputable section

open Set
open scoped Topology

namespace Papers.arxiv_2202_06111

/-- Unit square cell `[i, i + 1] × [j, j + 1]` in `EuclideanSpace ℝ (Fin 2)`. -/
def holeGridBox (i j : ℕ) : BoxIntegral.Box (Fin 2) where
  lower := fun c ↦ if c = 0 then (i : ℝ) else (j : ℝ)
  upper := fun c ↦ if c = 0 then (i + 1 : ℝ) else (j + 1 : ℝ)
  lower_lt_upper c := by fin_cases c <;> simp

private lemma mem_closedBoxSet_holeGridBox_iff {i j : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ closedBoxSet (holeGridBox i j) ↔
      (i : ℝ) ≤ x 0 ∧ x 0 ≤ (i : ℝ) + 1 ∧ (j : ℝ) ≤ x 1 ∧ x 1 ≤ (j : ℝ) + 1 := by
  rw [mem_closedBoxSet_iff]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    simp only [holeGridBox, ↓reduceIte, Fin.reduceEq] at h0 h1
    exact ⟨h0.1, h0.2, h1.1, h1.2⟩
  · rintro ⟨h0a, h0b, h1a, h1b⟩ c
    fin_cases c
    · simp only [holeGridBox]; exact ⟨h0a, h0b⟩
    · simp only [holeGridBox]; exact ⟨h1a, h1b⟩

/-- Smooth radial expansion factor `30 exp(-16 s) + 1 / √(s + 1/10)` centered at `(3/2, 3/2)`. -/
def holeCounterRadial (s : ℝ) : ℝ :=
  30 * Real.exp (-16 * s) + 1 / √(s + 1 / 10)

/-- Smooth 2D dynamical system on `[0, 3]^2` with an invariant outer annulus and a repelling
interior pocket around the fixed point `(3/2, 3/2)`. -/
def holeCounterMap (x : EuclideanSpace ℝ (Fin 2)) (_u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let dx := x 0 - 3 / 2
  let dy := x 1 - 3 / 2
  let phi := holeCounterRadial (dx ^ 2 + dy ^ 2)
  WithLp.toLp 2 fun i ↦ if i = 0 then 3 / 2 + phi * dx else 3 / 2 + phi * dy

private lemma contDiff_holeCounterMap :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      holeCounterMap p.1 p.2) := by
  let coord0 : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).comp (ContinuousLinearMap.fst ℝ _ _)
  let coord1 : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
    (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).comp (ContinuousLinearMap.fst ℝ _ _)
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then (1 : ℝ) else 0
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then (0 : ℝ) else 1
  have hdx : ContDiff ℝ ⊤ (fun p ↦ coord0 p - 3 / 2) := coord0.contDiff.sub contDiff_const
  have hdy : ContDiff ℝ ⊤ (fun p ↦ coord1 p - 3 / 2) := coord1.contDiff.sub contDiff_const
  have hs : ContDiff ℝ ⊤ (fun p ↦ (coord0 p - 3 / 2) ^ 2 + (coord1 p - 3 / 2) ^ 2) :=
    (hdx.pow 2).add (hdy.pow 2)
  have hs_pos : ∀ p, (coord0 p - 3 / 2) ^ 2 + (coord1 p - 3 / 2) ^ 2 + 1 / 10 ≠ 0 := fun p ↦ by
    have h1 : 0 ≤ (coord0 p - 3 / 2) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (coord1 p - 3 / 2) ^ 2 := sq_nonneg _
    linarith
  have hphi : ContDiff ℝ ⊤ (fun p ↦
      holeCounterRadial ((coord0 p - 3 / 2) ^ 2 + (coord1 p - 3 / 2) ^ 2)) := by
    unfold holeCounterRadial
    have hexp : ContDiff ℝ ⊤ (fun p ↦
        30 * Real.exp (-16 * ((coord0 p - 3 / 2) ^ 2 + (coord1 p - 3 / 2) ^ 2))) :=
      contDiff_const.mul (contDiff_const.mul hs).exp
    have hinv : ContDiff ℝ ⊤ (fun p ↦
        1 / √((coord0 p - 3 / 2) ^ 2 + (coord1 p - 3 / 2) ^ 2 + 1 / 10)) :=
      contDiff_const.div (ContDiff.sqrt (hs.add contDiff_const) hs_pos)
        (fun p ↦ Real.sqrt_ne_zero'.mpr (by
          have h1 : 0 ≤ (coord0 p - 3 / 2) ^ 2 := sq_nonneg _
          have h2 : 0 ≤ (coord1 p - 3 / 2) ^ 2 := sq_nonneg _
          linarith))
    exact hexp.add hinv
  have heq : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      holeCounterMap p.1 p.2) =
      fun p ↦ (3 / 2 + holeCounterRadial ((coord0 p - 3 / 2) ^ 2 + (coord1 p - 3 / 2) ^ 2) *
          (coord0 p - 3 / 2)) • e0 +
        (3 / 2 + holeCounterRadial ((coord0 p - 3 / 2) ^ 2 + (coord1 p - 3 / 2) ^ 2) *
          (coord1 p - 3 / 2)) • e1 := by
    ext p i
    fin_cases i <;> simp [holeCounterMap, coord0, coord1, e0, e1]
  rw [heq]
  exact ((contDiff_const.add (hphi.mul hdx)).smul contDiff_const).add
    ((contDiff_const.add (hphi.mul hdy)).smul contDiff_const)

private lemma holeCounterRadial_at_sixteenth : 10 < holeCounterRadial (1 / 16 : ℝ) := by
  rw [holeCounterRadial]
  have hexp_ge : (1 / 3 : ℝ) < Real.exp (-16 * (1 / 16 : ℝ)) := by
    rw [show (-16 * (1 / 16 : ℝ)) = -1 by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (Real.exp_pos 1)
      (lt_trans Real.exp_one_lt_d9 (by norm_num : (2.7182818286 : ℝ) < 3))
  have hsqrt_pos : 0 < 1 / √((1 / 16 : ℝ) + 1 / 10) := by positivity
  linarith

private lemma holeCounterRadial_annulus_bounds {s : ℝ} (hs_lo : 9 / 25 ≤ s) (hs_hi : s ≤ 9 / 2) :
    6 / 7 < holeCounterRadial s * √s ∧ holeCounterRadial s * √s < 3 / 2 := by
  rw [holeCounterRadial, add_mul]
  have hs_pos : 0 < s := by linarith
  have hsqrt_pos : 0 < √s := Real.sqrt_pos.mpr hs_pos
  have hexp_pos : 0 < 30 * Real.exp (-16 * s) * √s := by positivity
  have hfrac_ge : 6 / 7 < (1 / √(s + 1 / 10)) * √s := by
    rw [one_div_mul_eq_div, ← Real.sqrt_div hs_pos.le]
    have h67 : (6 / 7 : ℝ) = √((6 / 7 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
    rw [h67, Real.sqrt_lt_sqrt_iff (by norm_num)]
    rw [lt_div_iff₀ (by linarith)]
    linarith
  have hfrac_lt_one : (1 / √(s + 1 / 10)) * √s < 1 := by
    rw [one_div_mul_eq_div, div_lt_one (Real.sqrt_pos.mpr (by linarith))]
    exact Real.sqrt_lt_sqrt hs_pos.le (by linarith)
  have hexp_lt : Real.exp (-16 * s) < 6 / 870 := by
    have h5_le : (5 : ℝ) ≤ 16 * s := by linarith
    have hexp5 : (145 : ℝ) < Real.exp 5 := by
      have he : (2718 / 1000 : ℝ) < Real.exp 1 := by
        linarith [Real.exp_one_gt_d9]
      have hpow : (2718 / 1000 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
        pow_lt_pow_left₀ he (by norm_num) (by decide : 5 ≠ 0)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith
    have hexp_neg : Real.exp (-16 * s) ≤ Real.exp (-5) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg] at hexp_neg
    have hinv : (Real.exp 5)⁻¹ < 6 / 870 := by
      rw [inv_eq_one_div]
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact hexp_neg.trans_lt hinv
  have hsqrt_lt : √s < 9 / 4 := by
    rw [show (9 / 4 : ℝ) = √((9 / 4 : ℝ) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt hs_pos.le (by linarith)
  have hexp_prod : 30 * Real.exp (-16 * s) * √s < 27 / 58 := by
    have h1 : 30 * Real.exp (-16 * s) < 6 / 29 := by linarith
    have hpos_left : 0 ≤ 30 * Real.exp (-16 * s) := by positivity
    calc
      30 * Real.exp (-16 * s) * √s
        < (6 / 29) * (9 / 4) := mul_lt_mul' h1.le hsqrt_lt (Real.sqrt_nonneg _) (by norm_num)
      _ = 27 / 58 := by norm_num
  exact ⟨by linarith, by linarith⟩

private def holeGridBox3x3 : Finset (BoxIntegral.Box (Fin 2)) := by
  classical
  exact (Finset.univ : Finset (Fin 3 × Fin 3)).image fun p ↦ holeGridBox p.1.val p.2.val

private lemma mem_coveringUnion_holeGridBox3x3_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ coveringUnion holeGridBox3x3 ↔
      0 ≤ x 0 ∧ x 0 ≤ 3 ∧ 0 ≤ x 1 ∧ x 1 ≤ 3 := by
  classical
  rw [mem_coveringUnion_iff]
  simp only [holeGridBox3x3, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro ⟨_, ⟨i, j, rfl⟩, hx⟩
    obtain ⟨h0a, h0b, h1a, h1b⟩ := mem_closedBoxSet_holeGridBox_iff.mp hx
    have hi : (i.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    have hj : (j.val : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hi0 : (0 : ℝ) ≤ i.val := Nat.cast_nonneg _
    have hj0 : (0 : ℝ) ≤ j.val := Nat.cast_nonneg _
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0a, h0b, h1a, h1b⟩
    have hi_ex : ∃ i : Fin 3, (i.val : ℝ) ≤ x 0 ∧ x 0 ≤ (i.val : ℝ) + 1 := by
      by_cases h1 : x 0 ≤ 1
      · exact ⟨0, by simp [h0a], by simp [h1]⟩
      · by_cases h2 : x 0 ≤ 2
        · exact ⟨1, by simp; linarith, by simp; linarith⟩
        · exact ⟨2, by simp; linarith, by simp; linarith⟩
    have hj_ex : ∃ j : Fin 3, (j.val : ℝ) ≤ x 1 ∧ x 1 ≤ (j.val : ℝ) + 1 := by
      by_cases h1 : x 1 ≤ 1
      · exact ⟨0, by simp [h1a], by simp [h1]⟩
      · by_cases h2 : x 1 ≤ 2
        · exact ⟨1, by simp; linarith, by simp; linarith⟩
        · exact ⟨2, by simp; linarith, by simp; linarith⟩
    obtain ⟨i, hi1, hi2⟩ := hi_ex
    obtain ⟨j, hj1, hj2⟩ := hj_ex
    exact ⟨holeGridBox i.val j.val, ⟨i, j, rfl⟩,
      mem_closedBoxSet_holeGridBox_iff.mpr ⟨hi1, hi2, hj1, hj2⟩⟩

private lemma holeCounterMap_annulus_invariant {x u : EuclideanSpace ℝ (Fin 2)}
    (hxX : x ∈ coveringUnion holeGridBox3x3)
    (hx_max : 3 / 5 ≤ max |x 0 - 3 / 2| |x 1 - 3 / 2|) :
    holeCounterMap x u ∈ coveringUnion holeGridBox3x3 ∧
      3 / 5 ≤ max |(holeCounterMap x u) 0 - 3 / 2| |(holeCounterMap x u) 1 - 3 / 2| := by
  rw [mem_coveringUnion_holeGridBox3x3_iff] at hxX ⊢
  set dx := x 0 - 3 / 2
  set dy := x 1 - 3 / 2
  set s := dx ^ 2 + dy ^ 2
  have hdx_abs : |dx| ≤ 3 / 2 := by
    rw [abs_le]
    dsimp [dx]
    constructor <;> linarith [hxX.1, hxX.2.1]
  have hdy_abs : |dy| ≤ 3 / 2 := by
    rw [abs_le]
    dsimp [dy]
    constructor <;> linarith [hxX.2.2.1, hxX.2.2.2]
  have hs_hi : s ≤ 9 / 2 := by
    have h1 : dx ^ 2 ≤ 9 / 4 := by nlinarith [abs_nonneg dx, sq_abs dx]
    have h2 : dy ^ 2 ≤ 9 / 4 := by nlinarith [abs_nonneg dy, sq_abs dy]
    linarith
  have hs_lo : 9 / 25 ≤ s := by
    rcases le_total |dx| |dy| with hle | hle
    · have hdy_ge : 3 / 5 ≤ |dy| := by simpa [dx, dy, max_eq_right hle] using hx_max
      have h2 : 9 / 25 ≤ dy ^ 2 := by nlinarith [sq_abs dy]
      linarith [sq_nonneg dx]
    · have hdx_ge : 3 / 5 ≤ |dx| := by simpa [dx, dy, max_eq_left hle] using hx_max
      have h1 : 9 / 25 ≤ dx ^ 2 := by nlinarith [sq_abs dx]
      linarith [sq_nonneg dy]
  obtain ⟨_, hprod_hi⟩ := holeCounterRadial_annulus_bounds hs_lo hs_hi
  have hs_pos : 0 < s := by linarith
  have hphi_pos : 0 < holeCounterRadial s := by
    by_contra hle
    have hle' : holeCounterRadial s ≤ 0 := le_of_not_gt hle
    have : holeCounterRadial s * √s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle' (Real.sqrt_nonneg _)
    linarith
  have hdx_le_sqrt : |dx| ≤ √s := by
    rw [← Real.sqrt_sq (abs_nonneg dx), sq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg dy])
  have hdy_le_sqrt : |dy| ≤ √s := by
    rw [← Real.sqrt_sq (abs_nonneg dy), sq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg dx])
  have hfx0 : (holeCounterMap x u) 0 - 3 / 2 = holeCounterRadial s * dx := by
    simp [holeCounterMap, dx, dy, s]
  have hfx1 : (holeCounterMap x u) 1 - 3 / 2 = holeCounterRadial s * dy := by
    simp [holeCounterMap, dx, dy, s]
  have hfx0_abs : |(holeCounterMap x u) 0 - 3 / 2| < 3 / 2 := by
    rw [hfx0, abs_mul, abs_of_pos hphi_pos]
    exact (mul_le_mul_of_nonneg_left hdx_le_sqrt hphi_pos.le).trans_lt hprod_hi
  have hfx1_abs : |(holeCounterMap x u) 1 - 3 / 2| < 3 / 2 := by
    rw [hfx1, abs_mul, abs_of_pos hphi_pos]
    exact (mul_le_mul_of_nonneg_left hdy_le_sqrt hphi_pos.le).trans_lt hprod_hi
  rw [abs_lt] at hfx0_abs hfx1_abs
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  have hsq_sum : ((holeCounterMap x u) 0 - 3 / 2) ^ 2 + ((holeCounterMap x u) 1 - 3 / 2) ^ 2 =
      (holeCounterRadial s * √s) ^ 2 := by
    rw [hfx0, hfx1]
    calc
      (holeCounterRadial s * dx) ^ 2 + (holeCounterRadial s * dy) ^ 2
        = holeCounterRadial s ^ 2 * s := by dsimp [s]; ring
      _ = holeCounterRadial s ^ 2 * (√s) ^ 2 := by rw [Real.sq_sqrt hs_pos.le]
      _ = (holeCounterRadial s * √s) ^ 2 := by ring
  have hsum_gt : 36 / 49 <
      ((holeCounterMap x u) 0 - 3 / 2) ^ 2 + ((holeCounterMap x u) 1 - 3 / 2) ^ 2 := by
    rw [hsq_sum]
    nlinarith
  have hmax_sq : 18 / 49 <
      (max |(holeCounterMap x u) 0 - 3 / 2| |(holeCounterMap x u) 1 - 3 / 2|) ^ 2 := by
    have ha0 : ((holeCounterMap x u) 0 - 3 / 2) ^ 2 ≤
        (max |(holeCounterMap x u) 0 - 3 / 2| |(holeCounterMap x u) 1 - 3 / 2|) ^ 2 := by
      rw [← sq_abs ((holeCounterMap x u) 0 - 3 / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
    have ha1 : ((holeCounterMap x u) 1 - 3 / 2) ^ 2 ≤
        (max |(holeCounterMap x u) 0 - 3 / 2| |(holeCounterMap x u) 1 - 3 / 2|) ^ 2 := by
      rw [← sq_abs ((holeCounterMap x u) 1 - 3 / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
    linarith
  have hmax_nonneg : 0 ≤ max |(holeCounterMap x u) 0 - 3 / 2| |(holeCounterMap x u) 1 - 3 / 2| :=
    le_trans (abs_nonneg _) (le_max_left _ _)
  exact (lt_of_pow_lt_pow_left₀ 2 hmax_nonneg (by linarith : (3 / 5 : ℝ) ^ 2 < _)).le

/-- Explicit 2D `C^∞` counterexample to convergence of adaptive subdivision when `N = 0`:
starting from the `3 × 3` unit-box partition `C₀` of `X = [0, 3]^2` with `δ = 1/2` and `N = 0`,
the outer annulus `{x ∈ X | max |x₀ - 3/2| |x₁ - 3/2| ≥ 3/5}` is positively invariant under
`holeCounterMap` and covers all four enlarged vertices of the central cell `B₁,₁ = [1, 2]^2`.
Hence `B₁,₁` is never selected as a boundary cell and remains unsubdivided in `adaptiveGisIter`
for all `k ∈ ℕ`, so `coveringDiam (C_k) ≥ √2` for all `k` and
`(5/4, 3/2) ∈ ⋂ k, coveringUnion (C_k)` even though `(5/4, 3/2) ∉ largestControlInvariantSet`. -/
theorem counterexample_adaptive_zero_neighbors_nonconvergent :
    ∃ (U : Set (EuclideanSpace ℝ (Fin 2)))
      (C₀ : Finset (BoxIntegral.Box (Fin 2))),
      ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        holeCounterMap p.1 p.2) ∧
      IsCompact (coveringUnion C₀) ∧ IsCompact U ∧
      (∀ k : ℕ, holeGridBox 1 1 ∈
        adaptiveGisIter (by norm_num : 0 < 2) holeCounterMap U C₀ (1 / 2) (by norm_num) 0 k) ∧
      (∀ k : ℕ, √2 ≤ coveringDiam
        (adaptiveGisIter (by norm_num : 0 < 2) holeCounterMap U C₀ (1 / 2) (by norm_num) 0 k)) ∧
      ∃ q : EuclideanSpace ℝ (Fin 2),
        (∀ k : ℕ, q ∈ coveringUnion
          (adaptiveGisIter (by norm_num : 0 < 2) holeCounterMap U C₀ (1 / 2) (by norm_num) 0 k)) ∧
        q ∉ largestControlInvariantSet holeCounterMap (coveringUnion C₀) U := by
  classical
  let C₀ : Finset (BoxIntegral.Box (Fin 2)) := holeGridBox3x3
  let Ubox : BoxIntegral.Box (Fin 2) := holeGridBox 0 0
  let U : Set (EuclideanSpace ℝ (Fin 2)) := closedBoxSet Ubox
  let X : Set (EuclideanSpace ℝ (Fin 2)) := coveringUnion C₀
  let A : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x ∈ X | 3 / 5 ≤ max |x 0 - 3 / 2| |x 1 - 3 / 2|}
  let uZero : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 0
  have huZero : uZero ∈ U := by
    rw [mem_closedBoxSet_holeGridBox_iff]
    simp [uZero]
  have hA_sub_R : A ⊆ largestControlInvariantSet holeCounterMap X U :=
    subset_largestControlInvariantSet_of_isControlInvariantSet holeCounterMap X U
      ⟨fun _ hx ↦ hx.1, fun x hx ↦ ⟨uZero, huZero, holeCounterMap_annulus_invariant hx.1 hx.2⟩⟩
  have hRC_all : ∀ m : ℕ, largestControlInvariantSet holeCounterMap X U ⊆ coveringUnion
      (adaptiveGisIter (by norm_num : 0 < 2) holeCounterMap U C₀ (1 / 2) (by norm_num) 0 m) := by
    intro m
    induction m with
    | zero => exact largestControlInvariantSet_subset holeCounterMap X U
    | succ m ihm =>
      rw [adaptiveGisIter_succ]
      exact subset_coveringUnion_nonLeavingCells_adaptive holeCounterMap X U _ _ ihm
  have hB11_C₀ : holeGridBox 1 1 ∈ C₀ :=
    Finset.mem_image.mpr ⟨(1, 1), Finset.mem_univ _, rfl⟩
  have hB11_all : ∀ k : ℕ,
      holeGridBox 1 1 ∈
        adaptiveGisIter (by norm_num : 0 < 2) holeCounterMap U C₀ (1 / 2) (by norm_num) 0 k := by
    intro k
    induction k with
    | zero => exact hB11_C₀
    | succ k ih =>
      rw [adaptiveGisIter_succ]
      set Ck := adaptiveGisIter (by norm_num : 0 < 2) holeCounterMap U C₀ (1 / 2) (by norm_num) 0 k
      have hB11_not_bd : holeGridBox 1 1 ∉ boundaryCells Ck (1 / 2) (by norm_num) := by
        rw [mem_boundaryCells_iff, not_and]
        intro _
        push Not
        intro s
        refine hRC_all k (hA_sub_R ⟨?_, ?_⟩)
        · rw [mem_coveringUnion_holeGridBox3x3_iff]
          cases hb0 : s 0 <;> cases hb1 : s 1 <;>
            simp [boxVertex_apply, holeGridBox, hb0, hb1] <;> norm_num
        · cases hb0 : s 0 <;> cases hb1 : s 1 <;>
            simp [boxVertex_apply, holeGridBox, hb0, hb1] <;> norm_num
      have hB11_not_targ :
          holeGridBox 1 1 ∉ adaptiveSubdivisionTargets Ck (1 / 2) (by norm_num) 0 := by
        rw [adaptiveSubdivisionTargets_def, Finset.mem_union]
        refine not_or.mpr ⟨hB11_not_bd, ?_⟩
        simp only [nNearestNeighbors_zero]
        intro hmem
        rcases Finset.mem_biUnion.mp hmem with ⟨_, _, h⟩
        exact Finset.notMem_empty _ h
      have hB11_sub : holeGridBox 1 1 ∈
          adaptiveSubdivide Ck ⟨k % 2, Nat.mod_lt k (by norm_num)⟩
            (adaptiveSubdivisionTargets Ck (1 / 2) (by norm_num) 0) :=
        mem_adaptiveSubdivide_iff.mpr (.inr ⟨ih, hB11_not_targ⟩)
      let pStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun _ ↦ 3 / 2
      have hpStar_B11 : pStar ∈ closedBoxSet (holeGridBox 1 1) := by
        rw [mem_closedBoxSet_holeGridBox_iff]
        simp [pStar]
        norm_num
      have hf_pStar : holeCounterMap pStar uZero = pStar := by
        ext i
        fin_cases i <;> simp [holeCounterMap, pStar]
      have hadj_self :
          (symbolicImage holeCounterMap U
            (adaptiveSubdivide Ck ⟨k % 2, Nat.mod_lt k (by norm_num)⟩
              (adaptiveSubdivisionTargets Ck (1 / 2) (by norm_num) 0))).Adj
            ⟨holeGridBox 1 1, hB11_sub⟩ ⟨holeGridBox 1 1, hB11_sub⟩ :=
        symbolicImage_adj_iff.mpr
          ⟨pStar, hpStar_B11, uZero, huZero, by rw [hf_pStar]; exact hpStar_B11⟩
      exact mem_nonLeavingCells_iff.mpr
        ⟨hB11_sub, fun _ ↦ ⟨holeGridBox 1 1, hB11_sub⟩, rfl, fun _ ↦ hadj_self⟩
  have hdiam_ge : ∀ k : ℕ, √2 ≤ coveringDiam
      (adaptiveGisIter (by norm_num : 0 < 2) holeCounterMap U C₀ (1 / 2) (by norm_num) 0 k) := by
    intro k
    have hdiag : √2 = Metric.diam (closedBoxSet (holeGridBox 1 1)) := by
      rw [diam_closedBoxSet_eq, boxDiag_def]
      simp [holeGridBox]
    rw [hdiag]
    exact diam_le_coveringDiam (hB11_all k)
  let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 5 / 4 else 3 / 2
  have hq_B11 : q ∈ closedBoxSet (holeGridBox 1 1) := by
    rw [mem_closedBoxSet_holeGridBox_iff]
    simp [q]
    norm_num
  refine ⟨U, C₀, contDiff_holeCounterMap, isCompact_coveringUnion C₀,
    isCompact_closedBoxSet Ubox, hB11_all, hdiam_ge, q, ?_, ?_⟩
  · intro k
    exact mem_coveringUnion_iff.mpr ⟨holeGridBox 1 1, hB11_all k, hq_B11⟩
  · intro hqR
    obtain ⟨u, _, hfuR⟩ := exists_step_mem_largestControlInvariantSet holeCounterMap X U hqR
    have hfuX : holeCounterMap q u ∈ X :=
      largestControlInvariantSet_subset holeCounterMap X U hfuR
    rw [mem_coveringUnion_holeGridBox3x3_iff] at hfuX
    have hdx : q 0 - 3 / 2 = -1 / 4 := by simp [q]; norm_num
    have hdy : q 1 - 3 / 2 = 0 := by simp [q]
    have hfx0 : (holeCounterMap q u) 0 = 3 / 2 + holeCounterRadial (1 / 16) * (-1 / 4) := by
      simp only [holeCounterMap, ↓reduceIte]
      rw [hdx, hdy]
      norm_num
    have hneg : (holeCounterMap q u) 0 < 0 := by
      rw [hfx0]
      linarith [holeCounterRadial_at_sixteenth]
    linarith [hfuX.1]

end Papers.arxiv_2202_06111
