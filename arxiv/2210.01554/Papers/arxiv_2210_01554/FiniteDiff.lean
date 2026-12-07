module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Chopin, Mathieu Gerber,
   "Higher-order stochastic integration through cubic stratification", arXiv:2210.01554 (v2),
   https://arxiv.org/abs/2210.01554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01554.Stratification
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor

/-!
# Univariate Vandermonde Finite Differences and Block-Localized Stencils

Univariate higher-order finite-difference approximations, error bounds, and canonical
block-localized integer shift stencils for Chopin & Gerber (2022),
*Higher-order stochastic integration through cubic stratification* (`arXiv:2210.01554v2`), under
standard Lean axioms:

- Univariate Vandermonde coefficient matrix $A_\kappa$, weight vector $w = A_\kappa^{-1} e^{(a)}$,
  polynomial moment conditions, Lagrange remainder identity, and error bound (`lemma:num_deriv`,
  Remark 1, `paper.tex:674-721`).
- Forward vs. central three-point second-derivative stencils (Remark 2, `paper.tex:723-733`).
- Finite $s$-independent weight alphabet $\mathcal{W}_r$, univariate stencil constants
  $\tilde{C}_l$, and canonical block-localized integer shift stencils (`paper.tex:1910-1945`).

## Main declarations

- `Papers.«arxiv-2210.01554».vandermondeCoeffMatrix`, `Papers.«arxiv-2210.01554».fdBasisVec`,
  `Papers.«arxiv-2210.01554».fdWeights`, `Papers.«arxiv-2210.01554».sum_fdWeights_mul_pow`,
  `Papers.«arxiv-2210.01554».lemma_num_deriv`.
- `Papers.«arxiv-2210.01554».forward3_second_deriv_bound`,
  `Papers.«arxiv-2210.01554».central3_second_deriv_bound`.
- `Papers.«arxiv-2210.01554».intShiftFinset`, `Papers.«arxiv-2210.01554».weightAlphabet`,
  `Papers.«arxiv-2210.01554».univarConst`, `Papers.«arxiv-2210.01554».gridCoordIdx`,
  `Papers.«arxiv-2210.01554».blockShift`, `Papers.«arxiv-2210.01554».canonicalShift`.

## Source correspondence

- `paper.tex:668-734` (`\label{sub:num_diff}`, `\label{lemma:num_deriv}`, Remark 1, Remark 2) and
  `paper.tex:1908-1945` (`\label{app:p-lemma:num_deriv2}`).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology Nat Pointwise

namespace Papers.arxiv_2210_01554

/-! ### Univariate Vandermonde Finite Differences (`lemma:num_deriv`, Remarks 1–2) -/

section UnivariateFiniteDiff

/-- Transpose Vandermonde matrix $A_\kappa \in \mathbb{R}^{l \times l}$ with entries
$(A_\kappa)_{i, j} = \kappa_j^i$ (`paper.tex:681-687`). -/
def vandermondeCoeffMatrix {l : ℕ} (κ : Fin l → ℝ) : Matrix (Fin l) (Fin l) ℝ :=
  (Matrix.vandermonde κ)ᵀ

theorem vandermondeCoeffMatrix_def {l : ℕ} (κ : Fin l → ℝ) :
    vandermondeCoeffMatrix κ = (Matrix.vandermonde κ)ᵀ := by
  rw [vandermondeCoeffMatrix]

@[simp, grind =]
theorem vandermondeCoeffMatrix_apply {l : ℕ} (κ : Fin l → ℝ) (i j : Fin l) :
    vandermondeCoeffMatrix κ i j = κ j ^ i.1 := by
  simp [vandermondeCoeffMatrix, Matrix.vandermonde_apply]

/-- Invertibility of $A_\kappa$ when $\kappa_0, \dots, \kappa_{l-1}$ are pairwise distinct
(Remark 1, `paper.tex:696-699`). -/
theorem isUnit_vandermondeCoeffMatrix {l : ℕ} {κ : Fin l → ℝ} (hinj : Function.Injective κ) :
    IsUnit (vandermondeCoeffMatrix κ) := by
  rw [Matrix.isUnit_iff_isUnit_det, vandermondeCoeffMatrix, Matrix.det_transpose,
    isUnit_iff_ne_zero]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr hinj

/-- Target right-hand side vector $e^{(a)} \in \mathbb{R}^l$ with $e^{(a)}_a = a!$ and
$e^{(a)}_i = 0$ for $i \ne a$ (`paper.tex:677-678`). -/
def fdBasisVec (l a : ℕ) : Fin l → ℝ :=
  fun i ↦ if i.1 = a then (a ! : ℝ) else 0

@[simp, grind =]
theorem fdBasisVec_apply (l a : ℕ) (i : Fin l) :
    fdBasisVec l a i = if i.1 = a then (a ! : ℝ) else 0 := by
  rw [fdBasisVec]

/-- Finite-difference stencil weights $w = A_\kappa^{-1} e^{(a)} \in \mathbb{R}^l$
(`paper.tex:680`). -/
def fdWeights {l : ℕ} (κ : Fin l → ℝ) (a : ℕ) : Fin l → ℝ :=
  (vandermondeCoeffMatrix κ)⁻¹.mulVec (fdBasisVec l a)

theorem fdWeights_def {l : ℕ} (κ : Fin l → ℝ) (a : ℕ) :
    fdWeights κ a = (vandermondeCoeffMatrix κ)⁻¹.mulVec (fdBasisVec l a) := by
  rw [fdWeights]

theorem mulVec_fdWeights {l : ℕ} {κ : Fin l → ℝ} (hinj : Function.Injective κ) (a : ℕ) :
    (vandermondeCoeffMatrix κ).mulVec (fdWeights κ a) = fdBasisVec l a := by
  have hdet : IsUnit (vandermondeCoeffMatrix κ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_vandermondeCoeffMatrix hinj)
  rw [fdWeights, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Polynomial moment conditions $\sum_{j=0}^{l-1} w_j \kappa_j^i = a! \mathbf{1}_{i = a}$ for
$0 \le i < l$ (`paper.tex:703-705`). -/
theorem sum_fdWeights_mul_pow {l : ℕ} {κ : Fin l → ℝ} (hinj : Function.Injective κ)
    {a i : ℕ} (ha : a < l) (hi : i < l) :
    ∑ j : Fin l, fdWeights κ a j * κ j ^ i = if i = a then (a ! : ℝ) else 0 := by
  have _ := ha
  have h := congrFun (mulVec_fdWeights hinj a) ⟨i, hi⟩
  simp only [Matrix.mulVec, dotProduct, vandermondeCoeffMatrix_apply, fdBasisVec_apply] at h
  simpa only [mul_comm] using h

/-- Uniqueness characterization: if $A_\kappa w = e^{(a)}$ for injective $\kappa$, then
`fdWeights κ a = w`. -/
theorem fdWeights_eq_of_mulVec {l : ℕ} {κ : Fin l → ℝ} (hinj : Function.Injective κ)
    (a : ℕ) (w : Fin l → ℝ)
    (hw : (vandermondeCoeffMatrix κ).mulVec w = fdBasisVec l a) :
    fdWeights κ a = w := by
  have hdet : IsUnit (vandermondeCoeffMatrix κ).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_vandermondeCoeffMatrix hinj)
  rw [fdWeights, ← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Univariate Lagrange Taylor expansion on `[0, 1]` at order `l`. -/
theorem exists_taylor_Icc_zero_one {l : ℕ} (hl : 1 ≤ l) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ l g (Icc (0 : ℝ) 1)) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    ∃ ξ ∈ Icc (0 : ℝ) 1,
      g y =
        (∑ i ∈ Finset.range l,
          ((i ! : ℝ)⁻¹ * (y - x) ^ i) * iteratedDerivWithin i g (Icc (0 : ℝ) 1) x) +
        ((l ! : ℝ)⁻¹ * (y - x) ^ l) * iteratedDerivWithin l g (Icc (0 : ℝ) 1) ξ := by
  by_cases hyx : y = x
  · subst hyx
    refine ⟨y, hy, ?_⟩
    have h0 : 0 ∈ Finset.range l := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp [show l ≠ 0 by omega]
    · intro i _ hi0
      simp [hi0]
    · intro hnot
      exact absurd h0 hnot
  · rcases Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0) with ⟨m, rfl⟩
    rw [Nat.succ_eq_add_one] at hg ⊢
    let I := uIcc x y
    have hI_sub : I ⊆ Icc (0 : ℝ) 1 := uIcc_subset_Icc hx hy
    have hI_uniq : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (min_lt_max.mpr (Ne.symm hyx))
    have hgI : ContDiffOn ℝ (m + 1 : ℕ) g I := hg.mono hI_sub
    have hd : DifferentiableOn ℝ (iteratedDerivWithin m g I) (uIoo x y) :=
      (hgI.differentiableOn_iteratedDerivWithin (by norm_cast; omega) hI_uniq).mono
        Ioo_subset_Icc_self
    obtain ⟨ξ, hξ_open, hlag⟩ := taylor_mean_remainder_lagrange (Ne.symm hyx) hgI.of_succ hd
    have hξI : ξ ∈ I := Ioo_subset_Icc_self hξ_open
    have hxI : x ∈ I := left_mem_uIcc
    have hderiv_eq : ∀ k ≤ m + 1, ∀ z ∈ I,
        iteratedDerivWithin k g I z = iteratedDerivWithin k g (Icc (0 : ℝ) 1) z := by
      intro k hk z hz
      have hft : HasFTaylorSeriesUpToOn (m + 1 : ℕ) g
          (ftaylorSeriesWithin ℝ g (Icc (0 : ℝ) 1)) I :=
        (hg.ftaylorSeriesWithin uniqueDiffOn_Icc_zero_one).mono hI_sub
      have hft2 := hft.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by norm_cast) hI_uniq hz
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedDerivWithin_eq_iteratedFDerivWithin]
      exact DFunLike.congr_fun hft2.symm _
    refine ⟨ξ, hI_sub hξI, ?_⟩
    rw [taylor_within_apply] at hlag
    have hsum : ∑ k ∈ Finset.range (m + 1),
        ((k ! : ℝ)⁻¹ * (y - x) ^ k) • iteratedDerivWithin k g I x =
        ∑ k ∈ Finset.range (m + 1),
          ((k ! : ℝ)⁻¹ * (y - x) ^ k) * iteratedDerivWithin k g (Icc (0 : ℝ) 1) x := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : k ≤ m + 1 := Nat.le_of_lt (Finset.mem_range.mp hk)
      rw [smul_eq_mul, hderiv_eq k hk_le x hxI]
    rw [hsum, hderiv_eq (m + 1) le_rfl ξ hξI] at hlag
    linarith [show iteratedDerivWithin (m + 1) g (Icc (0 : ℝ) 1) ξ * (y - x) ^ (m + 1) /
      ((m + 1)! : ℝ) =
      (((m + 1)! : ℝ)⁻¹ * (y - x) ^ (m + 1)) * iteratedDerivWithin (m + 1) g (Icc (0 : ℝ) 1) ξ
      by ring]

/-- Exact Lagrange remainder identity for univariate finite differences on `[0, 1]`
(`paper.tex:708-713`). -/
theorem num_deriv_remainder {l a : ℕ} (hl : 2 ≤ l) (hal : a < l)
    {κ : Fin l → ℝ} (hinj : Function.Injective κ)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ l g (Icc (0 : ℝ) 1))
    {x h : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hh : 0 < h)
    (hxκ : ∀ j : Fin l, x + κ j * h ∈ Icc (0 : ℝ) 1) :
    ∃ ξ : Fin l → Icc (0 : ℝ) 1,
      (∑ j : Fin l, fdWeights κ a j * g (x + κ j * h)) / h ^ a -
        iteratedDerivWithin a g (Icc (0 : ℝ) 1) x =
      h ^ (l - a) * ∑ j : Fin l,
        (fdWeights κ a j * κ j ^ l) *
          ((l ! : ℝ)⁻¹ * iteratedDerivWithin l g (Icc (0 : ℝ) 1) (ξ j)) := by
  have hex : ∀ j : Fin l, ∃ ξj : Icc (0 : ℝ) 1,
      g (x + κ j * h) =
        (∑ i ∈ Finset.range l,
          ((i ! : ℝ)⁻¹ * (κ j * h) ^ i) * iteratedDerivWithin i g (Icc (0 : ℝ) 1) x) +
        ((l ! : ℝ)⁻¹ * (κ j * h) ^ l) * iteratedDerivWithin l g (Icc (0 : ℝ) 1) ξj := by
    intro j
    obtain ⟨ξj, hξj_mem, hξj⟩ := exists_taylor_Icc_zero_one (by omega) hg hx (hxκ j)
    refine ⟨⟨ξj, hξj_mem⟩, ?_⟩
    simpa only [add_sub_cancel_left] using hξj
  choose ξ hξ using hex
  refine ⟨ξ, ?_⟩
  have hsum_j : ∑ j : Fin l, fdWeights κ a j * g (x + κ j * h) =
      (∑ i ∈ Finset.range l,
        ((i ! : ℝ)⁻¹ * h ^ i * iteratedDerivWithin i g (Icc (0 : ℝ) 1) x) *
          ∑ j : Fin l, fdWeights κ a j * κ j ^ i) +
      h ^ l * ∑ j : Fin l,
        (fdWeights κ a j * κ j ^ l) *
          ((l ! : ℝ)⁻¹ * iteratedDerivWithin l g (Icc (0 : ℝ) 1) (ξ j)) := by
    simp_rw [hξ, mul_add, Finset.sum_add_distrib]
    congr 1
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hterm_i : ∀ j : Fin l,
          fdWeights κ a j *
            (((i ! : ℝ)⁻¹ * (κ j * h) ^ i) * iteratedDerivWithin i g (Icc 0 1) x) =
          ((i ! : ℝ)⁻¹ * h ^ i * iteratedDerivWithin i g (Icc 0 1) x) *
            (fdWeights κ a j * κ j ^ i) := fun j ↦ by
        rw [mul_pow]
        ring
      simp_rw [hterm_i]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_pow]
      ring
  have hmom : ∑ i ∈ Finset.range l,
      ((i ! : ℝ)⁻¹ * h ^ i * iteratedDerivWithin i g (Icc (0 : ℝ) 1) x) *
        (∑ j : Fin l, fdWeights κ a j * κ j ^ i) =
      h ^ a * iteratedDerivWithin a g (Icc (0 : ℝ) 1) x := by
    rw [Finset.sum_eq_single a]
    · rw [sum_fdWeights_mul_pow hinj hal hal, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have hafac : (a ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
      calc
        ((a ! : ℝ)⁻¹ * h ^ a * iteratedDerivWithin a g (Icc (0 : ℝ) 1) x) * (a ! : ℝ)
          = ((a ! : ℝ)⁻¹ * (a ! : ℝ)) * (h ^ a * iteratedDerivWithin a g (Icc (0 : ℝ) 1) x) := by
            ring
        _ = h ^ a * iteratedDerivWithin a g (Icc (0 : ℝ) 1) x := by
            rw [inv_mul_cancel₀ hafac, one_mul]
    · intro i hi hia
      rw [sum_fdWeights_mul_pow hinj hal (Finset.mem_range.mp hi),
        ite_eq_right_iff.mpr fun h ↦ absurd h hia, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_range.mpr hal) hnot
  rw [hsum_j, hmom]
  have hha : h ^ a ≠ 0 := pow_ne_zero a hh.ne'
  have hpow_sub : h ^ l / h ^ a = h ^ (l - a) := by
    rw [div_eq_iff hha, ← pow_add, Nat.sub_add_cancel hal.le]
  calc
    (h ^ a * iteratedDerivWithin a g (Icc (0 : ℝ) 1) x +
        h ^ l * ∑ j : Fin l, (fdWeights κ a j * κ j ^ l) *
          ((l ! : ℝ)⁻¹ * iteratedDerivWithin l g (Icc (0 : ℝ) 1) (ξ j))) / h ^ a -
      iteratedDerivWithin a g (Icc (0 : ℝ) 1) x
      = (h ^ a / h ^ a) * iteratedDerivWithin a g (Icc (0 : ℝ) 1) x +
          (h ^ l / h ^ a) * ∑ j : Fin l, (fdWeights κ a j * κ j ^ l) *
            ((l ! : ℝ)⁻¹ * iteratedDerivWithin l g (Icc (0 : ℝ) 1) (ξ j)) -
          iteratedDerivWithin a g (Icc (0 : ℝ) 1) x := by
        ring
    _ = h ^ (l - a) * ∑ j : Fin l, (fdWeights κ a j * κ j ^ l) *
          ((l ! : ℝ)⁻¹ * iteratedDerivWithin l g (Icc (0 : ℝ) 1) (ξ j)) := by
        rw [div_self hha, one_mul, hpow_sub]
        ring

/-- **Univariate Vandermonde Finite-Difference Error Bound** (Lemma 1, `lemma:num_deriv`,
`paper.tex:674-694`). -/
theorem lemma_num_deriv {l a : ℕ} (_hl : 2 ≤ l) (ha1 : 1 ≤ a) (hal : a < l)
    {κ : Fin l → ℝ} (hinj : Function.Injective κ)
    {g : ℝ → ℝ} (hg : ContDiffOn ℝ l g (Icc (0 : ℝ) 1))
    {x h : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hh : 0 < h)
    (hxκ : ∀ j : Fin l, x + κ j * h ∈ Icc (0 : ℝ) 1) :
    |(∑ j : Fin l, fdWeights κ a j * g (x + κ j * h)) / h ^ a -
      iteratedDerivWithin a g (Icc (0 : ℝ) 1) x| ≤
      h ^ (l - a) * sSup ((fun t ↦ |iteratedDerivWithin l g (Icc (0 : ℝ) 1) t|) '' Icc 0 1) *
        ∑ j : Fin l, |fdWeights κ a j * κ j ^ l| := by
  have hl2 : 2 ≤ l := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ha1 hal)
  obtain ⟨ξ, hrem⟩ := num_deriv_remainder hl2 hal hinj hg hx hh hxκ
  rw [hrem, abs_mul, abs_of_pos (pow_pos hh (l - a))]
  set M := sSup ((fun t ↦ |iteratedDerivWithin l g (Icc (0 : ℝ) 1) t|) '' Icc 0 1)
  have hcont : ContinuousOn
      (fun t ↦ |iteratedDerivWithin l g (Icc (0 : ℝ) 1) t|) (Icc (0 : ℝ) 1) :=
    (hg.continuousOn_iteratedDerivWithin le_rfl uniqueDiffOn_Icc_zero_one).abs
  have hbdd : BddAbove ((fun t ↦ |iteratedDerivWithin l g (Icc (0 : ℝ) 1) t|) '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have hlfac_ge : (1 : ℝ) ≤ (l ! : ℝ) := by exact_mod_cast Nat.factorial_pos l
  have hinv_le : (l ! : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlfac_ge
  have hterm : ∀ j : Fin l,
      |(fdWeights κ a j * κ j ^ l) *
        ((l ! : ℝ)⁻¹ * iteratedDerivWithin l g (Icc (0 : ℝ) 1) (ξ j))| ≤
      M * |fdWeights κ a j * κ j ^ l| := by
    intro j
    rw [abs_mul (fdWeights κ a j * κ j ^ l), abs_mul (l ! : ℝ)⁻¹,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (l ! : ℝ)⁻¹)]
    have hleM : |iteratedDerivWithin l g (Icc (0 : ℝ) 1) (ξ j)| ≤ M :=
      le_csSup hbdd ⟨(ξ j).1, (ξ j).2, rfl⟩
    have hprod_le : (l ! : ℝ)⁻¹ * |iteratedDerivWithin l g (Icc (0 : ℝ) 1) (ξ j)| ≤ M :=
      calc
        (l ! : ℝ)⁻¹ * |iteratedDerivWithin l g (Icc (0 : ℝ) 1) (ξ j)|
          ≤ 1 * M := mul_le_mul hinv_le hleM (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    calc
      |fdWeights κ a j * κ j ^ l| *
          ((l ! : ℝ)⁻¹ * |iteratedDerivWithin l g (Icc (0 : ℝ) 1) (ξ j)|)
        ≤ |fdWeights κ a j * κ j ^ l| * M :=
          mul_le_mul_of_nonneg_left hprod_le (abs_nonneg _)
      _ = M * |fdWeights κ a j * κ j ^ l| := mul_comm _ _
  have hsum_le : |∑ j : Fin l, (fdWeights κ a j * κ j ^ l) *
      ((l ! : ℝ)⁻¹ * iteratedDerivWithin l g (Icc (0 : ℝ) 1) (ξ j))| ≤
      M * ∑ j : Fin l, |fdWeights κ a j * κ j ^ l| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (Finset.mul_sum _ _ _).symm)
  calc
    h ^ (l - a) * |∑ j : Fin l, (fdWeights κ a j * κ j ^ l) *
        ((l ! : ℝ)⁻¹ * iteratedDerivWithin l g (Icc (0 : ℝ) 1) (ξ j))|
      ≤ h ^ (l - a) * (M * ∑ j : Fin l, |fdWeights κ a j * κ j ^ l|) :=
        mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hh.le _)
    _ = h ^ (l - a) * M * ∑ j : Fin l, |fdWeights κ a j * κ j ^ l| := by ring

/-! ### Forward vs. Central Three-Point Second Derivative (Remark 2) -/

/-- Forward 3-point shift stencil $\kappa = (0, 1, 2)$ (Remark 2, `paper.tex:725`). -/
def forward3Kappa : Fin 3 → ℝ := ![0, 1, 2]

/-- Central 3-point shift stencil $\kappa = (-1, 0, 1)$ (Remark 2, `paper.tex:728`). -/
def central3Kappa : Fin 3 → ℝ := ![-1, 0, 1]

theorem forward3Kappa_injective : Function.Injective forward3Kappa := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [forward3Kappa]

theorem central3Kappa_injective : Function.Injective central3Kappa := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [central3Kappa] <;> norm_num at h

theorem fdWeights_forward3Kappa : fdWeights forward3Kappa 2 = ![1, -2, 1] := by
  refine fdWeights_eq_of_mulVec forward3Kappa_injective 2 ![1, -2, 1] ?_
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, forward3Kappa] <;> norm_num

theorem fdWeights_central3Kappa : fdWeights central3Kappa 2 = ![1, -2, 1] := by
  refine fdWeights_eq_of_mulVec central3Kappa_injective 2 ![1, -2, 1] ?_
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, central3Kappa] <;> norm_num

/-- First-order $O(h)$ accuracy of the forward 3-point second derivative formula
(Remark 2, `paper.tex:725-727`). -/
theorem forward3_second_deriv_bound {g : ℝ → ℝ} (hg : ContDiffOn ℝ 3 g (Icc (0 : ℝ) 1))
    {x h : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hh : 0 < h) (hx2 : x + 2 * h ≤ 1) :
    |(g x - 2 * g (x + h) + g (x + 2 * h)) / h ^ 2 -
      iteratedDerivWithin 2 g (Icc (0 : ℝ) 1) x| ≤
      10 * h * sSup ((fun t ↦ |iteratedDerivWithin 3 g (Icc (0 : ℝ) 1) t|) '' Icc 0 1) := by
  have hxκ : ∀ j : Fin 3, x + forward3Kappa j * h ∈ Icc (0 : ℝ) 1 := by
    intro j
    fin_cases j <;> simp [forward3Kappa] <;> constructor <;> linarith [hx.1, hx.2]
  have hmain := lemma_num_deriv (l := 3) (a := 2) (by omega) (by omega) (by omega)
    forward3Kappa_injective hg hx hh hxκ
  have hsum_lhs : ∑ j : Fin 3, fdWeights forward3Kappa 2 j * g (x + forward3Kappa j * h) =
      g x - 2 * g (x + h) + g (x + 2 * h) := by
    rw [fdWeights_forward3Kappa, Fin.sum_univ_three]
    norm_num [forward3Kappa]
    ring
  have hsum_rhs : ∑ j : Fin 3, |fdWeights forward3Kappa 2 j * forward3Kappa j ^ 3| = 10 := by
    rw [fdWeights_forward3Kappa, Fin.sum_univ_three]
    norm_num [forward3Kappa]
  rw [hsum_lhs, hsum_rhs] at hmain
  simpa only [Nat.reduceSub, pow_one, mul_comm, mul_left_comm, mul_assoc] using hmain

/-- Second-order $O(h^2)$ accuracy of the central 3-point second derivative formula for
$g \in \mathcal{C}^4([0, 1])$ (Remark 2, `paper.tex:728-730`). -/
theorem central3_second_deriv_bound {g : ℝ → ℝ} (hg : ContDiffOn ℝ 4 g (Icc (0 : ℝ) 1))
    {x h : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hh : 0 < h) (hxm : 0 ≤ x - h) (hxp : x + h ≤ 1) :
    |(g (x - h) - 2 * g x + g (x + h)) / h ^ 2 -
      iteratedDerivWithin 2 g (Icc (0 : ℝ) 1) x| ≤
      h ^ 2 * sSup ((fun t ↦ |iteratedDerivWithin 4 g (Icc (0 : ℝ) 1) t|) '' Icc 0 1) := by
  have hxm_mem : x - h ∈ Icc (0 : ℝ) 1 := ⟨hxm, by linarith [hx.2]⟩
  have hxp_mem : x + h ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], hxp⟩
  obtain ⟨ξ₁, hξ₁_mem, htp⟩ := exists_taylor_Icc_zero_one (l := 4) (by omega) hg hx hxp_mem
  obtain ⟨ξ₂, hξ₂_mem, htm⟩ := exists_taylor_Icc_zero_one (l := 4) (by omega) hg hx hxm_mem
  have hsubp : x + h - x = h := by ring
  have hsubm : x - h - x = -h := by ring
  rw [hsubp] at htp
  rw [hsubm] at htm
  have hcomb : g (x - h) - 2 * g x + g (x + h) =
      h ^ 2 * iteratedDerivWithin 2 g (Icc (0 : ℝ) 1) x +
      h ^ 4 * ((24 : ℝ)⁻¹ * (iteratedDerivWithin 4 g (Icc (0 : ℝ) 1) ξ₁ +
        iteratedDerivWithin 4 g (Icc (0 : ℝ) 1) ξ₂)) := by
    rw [htp, htm]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
    ring
  have hh2 : h ^ 2 ≠ 0 := pow_ne_zero 2 hh.ne'
  have hdiff : (g (x - h) - 2 * g x + g (x + h)) / h ^ 2 -
      iteratedDerivWithin 2 g (Icc (0 : ℝ) 1) x =
      h ^ 2 * ((24 : ℝ)⁻¹ * (iteratedDerivWithin 4 g (Icc (0 : ℝ) 1) ξ₁ +
        iteratedDerivWithin 4 g (Icc (0 : ℝ) 1) ξ₂)) := by
    rw [hcomb]
    have hpow4 : h ^ 4 / h ^ 2 = h ^ 2 := by
      rw [div_eq_iff hh2, ← pow_add]
    calc
      (h ^ 2 * iteratedDerivWithin 2 g (Icc (0 : ℝ) 1) x +
          h ^ 4 * ((24 : ℝ)⁻¹ * (iteratedDerivWithin 4 g (Icc (0 : ℝ) 1) ξ₁ +
            iteratedDerivWithin 4 g (Icc (0 : ℝ) 1) ξ₂))) / h ^ 2 -
        iteratedDerivWithin 2 g (Icc (0 : ℝ) 1) x
        = (h ^ 2 / h ^ 2) * iteratedDerivWithin 2 g (Icc (0 : ℝ) 1) x +
            (h ^ 4 / h ^ 2) * ((24 : ℝ)⁻¹ * (iteratedDerivWithin 4 g (Icc (0 : ℝ) 1) ξ₁ +
              iteratedDerivWithin 4 g (Icc (0 : ℝ) 1) ξ₂)) -
            iteratedDerivWithin 2 g (Icc (0 : ℝ) 1) x := by ring
      _ = h ^ 2 * ((24 : ℝ)⁻¹ * (iteratedDerivWithin 4 g (Icc (0 : ℝ) 1) ξ₁ +
            iteratedDerivWithin 4 g (Icc (0 : ℝ) 1) ξ₂)) := by
          rw [div_self hh2, one_mul, hpow4]
          ring
  set M := sSup ((fun t ↦ |iteratedDerivWithin 4 g (Icc (0 : ℝ) 1) t|) '' Icc 0 1)
  have hcont : ContinuousOn
      (fun t ↦ |iteratedDerivWithin 4 g (Icc (0 : ℝ) 1) t|) (Icc (0 : ℝ) 1) :=
    (hg.continuousOn_iteratedDerivWithin le_rfl uniqueDiffOn_Icc_zero_one).abs
  have hbdd : BddAbove ((fun t ↦ |iteratedDerivWithin 4 g (Icc (0 : ℝ) 1) t|) '' Icc 0 1) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  have h1 : |iteratedDerivWithin 4 g (Icc (0 : ℝ) 1) ξ₁| ≤ M :=
    le_csSup hbdd ⟨ξ₁, hξ₁_mem, rfl⟩
  have h2 : |iteratedDerivWithin 4 g (Icc (0 : ℝ) 1) ξ₂| ≤ M :=
    le_csSup hbdd ⟨ξ₂, hξ₂_mem, rfl⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans h1
  rw [hdiff, abs_mul, abs_of_pos (pow_pos hh 2), abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (24 : ℝ)⁻¹)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hh.le 2)
  have habs_sum : |iteratedDerivWithin 4 g (Icc (0 : ℝ) 1) ξ₁ +
      iteratedDerivWithin 4 g (Icc (0 : ℝ) 1) ξ₂| ≤ M + M :=
    (abs_add_le _ _).trans (add_le_add h1 h2)
  nlinarith

end UnivariateFiniteDiff

/-! ### Weight Alphabet, Univariate Constants, and Block-Localized Shifts -/

section WeightAlphabetAndShifts

/-- Finite set $S_l$ of injective integer shift vectors in $\{-l+1, \dots, l-1\}^l$
(`paper.tex:1918`). -/
def intShiftFinset (l : ℕ) : Finset (Fin l → ℤ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin l ↦ Finset.Icc (-((l : ℤ) - 1)) ((l : ℤ) - 1)).filter
    Function.Injective

theorem mem_intShiftFinset_iff {l : ℕ} {κ : Fin l → ℤ} :
    κ ∈ intShiftFinset l ↔
      (∀ i : Fin l, -((l : ℤ) - 1) ≤ κ i ∧ κ i ≤ (l : ℤ) - 1) ∧ Function.Injective κ := by
  classical
  simp [intShiftFinset, Fintype.mem_piFinset]

/-- Finite set of all univariate stencil weights appearing in $V_l$ (`paper.tex:1923`). -/
def univarWeightFinset (l : ℕ) : Finset ℝ :=
  ((intShiftFinset l) ×ˢ Finset.Ico 1 l).biUnion fun p ↦
    Finset.univ.image fun j : Fin l ↦ fdWeights (fun i ↦ (p.1 i : ℝ)) p.2 j

/-- Finite $s$-independent weight alphabet $\mathcal{W}_r := \bigcup_{l=2}^r V_l$
(`paper.tex:754`, `1945`). -/
def weightAlphabet (r : ℕ) : Finset ℝ :=
  (Finset.Icc 2 r).biUnion univarWeightFinset

theorem fdWeights_mem_weightAlphabet {r l a : ℕ} (hl2 : 2 ≤ l) (hlr : l ≤ r)
    {κ : Fin l → ℤ} (hκ : κ ∈ intShiftFinset l) (ha1 : 1 ≤ a) (hal : a < l) (j : Fin l) :
    fdWeights (fun i ↦ (κ i : ℝ)) a j ∈ weightAlphabet r := by
  rw [weightAlphabet, Finset.mem_biUnion]
  refine ⟨l, Finset.mem_Icc.mpr ⟨hl2, hlr⟩, ?_⟩
  rw [univarWeightFinset, Finset.mem_biUnion]
  refine ⟨(κ, a), Finset.mem_product.mpr ⟨hκ, Finset.mem_Ico.mpr ⟨ha1, hal⟩⟩, ?_⟩
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩

theorem zero_mem_weightAlphabet_of_three_le {r : ℕ} (hr : 3 ≤ r) :
    (0 : ℝ) ∈ weightAlphabet r := by
  let κ : Fin 3 → ℤ := ![-1, 0, 1]
  have hκ_inj : Function.Injective κ := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [κ]
  have hκ_mem : κ ∈ intShiftFinset 3 := by
    rw [mem_intShiftFinset_iff]
    refine ⟨fun i ↦ ?_, hκ_inj⟩
    fin_cases i <;> simp [κ]
  have hκ_real : (fun i : Fin 3 ↦ (κ i : ℝ)) = central3Kappa := by
    ext i
    fin_cases i <;> simp [κ, central3Kappa]
  have hw1 : fdWeights (fun i : Fin 3 ↦ (κ i : ℝ)) 1 1 = 0 := by
    have hw_vec : fdWeights (fun i : Fin 3 ↦ (κ i : ℝ)) 1 = ![-1 / 2, 0, 1 / 2] := by
      rw [hκ_real]
      refine fdWeights_eq_of_mulVec central3Kappa_injective 1 ![-1 / 2, 0, 1 / 2] ?_
      ext i
      fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, central3Kappa] <;>
        norm_num
    rw [hw_vec]
    simp
  rw [← hw1]
  exact fdWeights_mem_weightAlphabet (by omega) hr hκ_mem le_rfl (by omega) 1

/-- Uniform univariate stencil constant $\tilde{C}_l$ bounding both
$\sum_j |w_j \kappa_j^l|$ and $\sum_j |w_j|$ over $(\kappa, a) \in S_l \times \{1, \dots, l-1\}$
(`paper.tex:1931`, `2070`). -/
def univarConst (l : ℕ) : ℝ :=
  ((intShiftFinset l) ×ˢ Finset.Ico 1 l).fold max 0 fun p ↦
    max (∑ j : Fin l, |fdWeights (fun i ↦ (p.1 i : ℝ)) p.2 j * (p.1 j : ℝ) ^ l|)
        (∑ j : Fin l, |fdWeights (fun i ↦ (p.1 i : ℝ)) p.2 j|)

theorem univarConst_nonneg (l : ℕ) : 0 ≤ univarConst l := by
  rw [univarConst, Finset.le_fold_max]
  exact Or.inl le_rfl

theorem sum_abs_fdWeights_mul_pow_le_univarConst {l a : ℕ} {κ : Fin l → ℤ}
    (hκ : κ ∈ intShiftFinset l) (ha1 : 1 ≤ a) (hal : a < l) :
    ∑ j : Fin l, |fdWeights (fun i ↦ (κ i : ℝ)) a j * (κ j : ℝ) ^ l| ≤ univarConst l := by
  rw [univarConst, Finset.le_fold_max]
  refine Or.inr ⟨(κ, a), Finset.mem_product.mpr ⟨hκ, Finset.mem_Ico.mpr ⟨ha1, hal⟩⟩, ?_⟩
  exact le_max_left _ _

theorem sum_abs_fdWeights_le_univarConst {l a : ℕ} {κ : Fin l → ℤ}
    (hκ : κ ∈ intShiftFinset l) (ha1 : 1 ≤ a) (hal : a < l) :
    ∑ j : Fin l, |fdWeights (fun i ↦ (κ i : ℝ)) a j| ≤ univarConst l := by
  rw [univarConst, Finset.le_fold_max]
  refine Or.inr ⟨(κ, a), Finset.mem_product.mpr ⟨hκ, Finset.mem_Ico.mpr ⟨ha1, hal⟩⟩, ?_⟩
  exact le_max_right _ _

/-- Integer grid coordinate $\lfloor x k \rfloor \in \mathbb{Z}$ recovering $j_i$ from
$c_i = (2 j_i + 1) / (2 k)$. -/
def gridCoordIdx (k : ℕ) (x : ℝ) : ℤ :=
  ⌊x * (k : ℝ)⌋

theorem gridCoordIdx_gridPoint {s k : ℕ} (hk : 0 < k) (j : Fin s → ℤ) (i : Fin s) :
    gridCoordIdx k (gridPoint k j i) = j i := by
  rw [gridCoordIdx, gridPoint_apply, Int.floor_eq_iff]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hval : (2 * (j i : ℝ) + 1) / (2 * (k : ℝ)) * (k : ℝ) = (j i : ℝ) + 1 / 2 := by
    field_simp
  rw [hval]
  constructor <;> linarith

theorem gridPoint_gridCoordIdx_of_mem {s k : ℕ} (hk : 0 < k) {c : Fin s → ℝ}
    (hc : c ∈ gridFinset s 0 k) :
    gridPoint k (fun i ↦ gridCoordIdx k (c i)) = c := by
  rcases mem_gridFinset_iff.mp hc with ⟨j, _, rfl⟩
  congr 1
  ext i
  exact gridCoordIdx_gridPoint hk j i

theorem gridCoordIdx_mem_Ico {s k : ℕ} (hk : 0 < k) {c : Fin s → ℝ}
    (hc : c ∈ gridFinset s 0 k) (i : Fin s) :
    0 ≤ gridCoordIdx k (c i) ∧ gridCoordIdx k (c i) < (k : ℤ) := by
  rcases mem_gridFinset_iff.mp hc with ⟨j, hj, rfl⟩
  rw [gridCoordIdx_gridPoint hk j i]
  simpa using (mem_gridIndexFinset_iff.mp hj) i

theorem gridPoint_update_eq_add {s k : ℕ} (hk : 0 < k) (j : Fin s → ℤ) (p : Fin s) (δ : ℤ) :
    gridPoint k (Function.update j p (j p + δ)) =
      Function.update (gridPoint k j) p (gridPoint k j p + (δ : ℝ) / (k : ℝ)) := by
  ext i
  by_cases hip : i = p
  · subst hip
    simp only [gridPoint_apply, Function.update_self, Int.cast_add]
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    field_simp
    ring
  · simp [Function.update_of_ne hip]

/-- Canonical 1D integer shift stencil of length `l` inside an `r`-block at block offset
`rem < r`. -/
def blockShift (r l rem : ℕ) (t : Fin l) : ℤ :=
  if rem + l ≤ r then (t.1 : ℤ)
  else ((r : ℤ) - (l : ℤ) - (rem : ℤ)) + (t.1 : ℤ)

/-- Canonical 1D integer shift stencil of length `l` at grid index `m ∈ {0, ..., k - 1}`,
localized to the `(r/k)`-block containing `m` whenever the full `r`-block fits in
`{0, ..., k - 1}` (i.e. `r * (m.toNat / r) + r ≤ k`). -/
def canonicalShift (r k l : ℕ) (m : ℤ) (t : Fin l) : ℤ :=
  if r * (m.toNat / r) + r ≤ k then
    blockShift r l (m.toNat % r) t
  else if m + (l : ℤ) ≤ (k : ℤ) then
    (t.1 : ℤ)
  else
    ((k : ℤ) - (l : ℤ) - m) + (t.1 : ℤ)

theorem canonicalShift_of_block_le {r k l : ℕ} {m : ℤ} (hm : r * (m.toNat / r) + r ≤ k) :
    canonicalShift r k l m = blockShift r l (m.toNat % r) := by
  funext t
  simp [canonicalShift, hm]

theorem canonicalShift_of_add_le {r k l : ℕ} {m : ℤ} (hm0 : 0 ≤ m)
    (hm : m + (r : ℤ) ≤ (k : ℤ)) :
    canonicalShift r k l m = blockShift r l (m.toNat % r) := by
  have hm_nat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
  have hle : r * (m.toNat / r) ≤ m.toNat := Nat.mul_div_le m.toNat r
  exact canonicalShift_of_block_le (by omega)

theorem canonicalShift_mem_intShiftFinset {r k l : ℕ} (hl2 : 2 ≤ l) (hlr : l ≤ r) (_hrk : r ≤ k)
    {m : ℤ} (_hm0 : 0 ≤ m) (hmk : m < (k : ℤ)) :
    canonicalShift r k l m ∈ intShiftFinset l := by
  rw [mem_intShiftFinset_iff]
  refine ⟨fun t ↦ ?_, fun t₁ t₂ h ↦ ?_⟩
  · have ht := t.2
    simp only [canonicalShift, blockShift]
    split_ifs with h1 h2 h3
    · omega
    · have hrem : m.toNat % r < r := Nat.mod_lt _ (by omega)
      omega
    · omega
    · omega
  · simp only [canonicalShift, blockShift] at h
    split_ifs at h <;> exact Fin.ext (by omega)

theorem canonicalShift_grid_bounds {r k l : ℕ} (_hl2 : 2 ≤ l) (hlr : l ≤ r) (hrk : r ≤ k)
    {m : ℤ} (hm0 : 0 ≤ m) (_hmk : m < (k : ℤ)) (t : Fin l) :
    0 ≤ m + canonicalShift r k l m t ∧ m + canonicalShift r k l m t < (k : ℤ) := by
  have ht := t.2
  have hm_nat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
  have hdiv : r * (m.toNat / r) + m.toNat % r = m.toNat := Nat.div_add_mod m.toNat r
  simp only [canonicalShift, blockShift]
  split_ifs with h1 h2 h3
  · have hrem : m.toNat % r < r := Nat.mod_lt _ (by omega)
    omega
  · have hrem : m.toNat % r < r := Nat.mod_lt _ (by omega)
    omega
  · omega
  · omega

end WeightAlphabetAndShifts

end Papers.arxiv_2210_01554
