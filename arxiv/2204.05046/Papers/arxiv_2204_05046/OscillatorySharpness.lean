module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reuben Wheeler, "Root structures of
   polynomials with sparse exponents", arXiv:2204.05046, https://arxiv.org/abs/2204.05046.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2204_05046.SparsePolyDefs

import PaperLib.Analysis.Fourier.OscillatoryMonotone
import PaperLib.Analysis.HarmonicAnalysis.PhongStein.PolynomialCluster
import PaperLib.Analysis.SpecialFunctions.OscillatoryGamma
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Oscillatory Integral Sharpness Example (`arXiv:2204.05046`, Part III)

Formalization under standard Lean axioms of the sharpness example (`eq:unifEstExt`,
`eq:unifEstExt2`, `prop:oscIntSharpEx`, and the necessity condition `k_m ≥ L - m + 1`) from
Reuben Wheeler, *Root structures of polynomials with sparse exponents*, `arXiv:2204.05046`.
For `Φ(0) = 0` and `Φ'(t) = λ (t^k - 1)^l` (`1 ≤ k`, `1 ≤ l`), non-stationary phase analysis near
`t = 1` combined with oscillatory Gamma asymptotics and first-derivative Van der Corput tail
estimates yields `‖∫_{-∞}^{∞} exp(i Φ(t)) dt‖ ≥ c * λ^{-1/(l+1)}` on an unbounded set `R`
(all `λ ≥ λ₀` when `k` is odd; `{λ ≥ λ₀ | cos(λ Φ₁(1) + θ₀) ≥ 1/2}` when `k` is even).
Source discrepancies: none.
-/

public section

namespace Papers.arxiv_2204_05046

open Finset Polynomial Filter MeasureTheory
open scoped Topology

noncomputable section

section PhasePolynomial

/-- Polynomial phase `Φ(t)` satisfying `Φ(0) = 0` and `Φ'(t) = lam * (t^k - 1)^l`
(`main.tex` lines 964–977, `eq:unifEstExt` and `eq:unifEstExt2`). -/
def sharpOscPhase (k l : ℕ) (lam : ℝ) : ℝ[X] :=
  C lam * ∑ j ∈ Finset.range (l + 1),
    C (((-1 : ℝ) ^ (l - j) * (l.choose j : ℝ)) / ((j * k + 1 : ℕ) : ℝ)) * X ^ (j * k + 1)

theorem sharpOscPhase_def (k l : ℕ) (lam : ℝ) :
    sharpOscPhase k l lam = C lam * ∑ j ∈ Finset.range (l + 1),
      C (((-1 : ℝ) ^ (l - j) * (l.choose j : ℝ)) / ((j * k + 1 : ℕ) : ℝ)) * X ^ (j * k + 1) := by
  rfl

theorem sharpOscPhase_eq_C_mul (k l : ℕ) (lam : ℝ) :
    sharpOscPhase k l lam = C lam * sharpOscPhase k l 1 := by
  simp [sharpOscPhase_def]

@[simp]
theorem eval_sharpOscPhase_zero (k l : ℕ) (lam : ℝ) : (sharpOscPhase k l lam).eval 0 = 0 := by
  simp [sharpOscPhase_def, Polynomial.eval_finsetSum]

theorem eval_sharpOscPhase_eq_mul_one (k l : ℕ) (lam t : ℝ) :
    (sharpOscPhase k l lam).eval t = lam * (sharpOscPhase k l 1).eval t := by
  rw [sharpOscPhase_eq_C_mul, Polynomial.eval_mul, Polynomial.eval_C]

theorem eval_sharpOscPhase_neg_of_even {k : ℕ} (hk : Even k) (l : ℕ) (lam t : ℝ) :
    (sharpOscPhase k l lam).eval (-t) = -(sharpOscPhase k l lam).eval t := by
  simp only [sharpOscPhase_def, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hodd : Odd (j * k + 1) := (hk.mul_left j).add_odd odd_one
  rw [hodd.neg_pow, mul_neg]

theorem derivative_sharpOscPhase (k l : ℕ) (lam : ℝ) :
    (sharpOscPhase k l lam).derivative = C lam * (X ^ k - 1) ^ l := by
  rw [sharpOscPhase_def, Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_sum]
  congr 1
  have hsub : (X ^ k - 1 : ℝ[X]) ^ l = (X ^ k + (-1 : ℝ[X])) ^ l := by ring_nf
  rw [hsub, add_pow]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add,
    Polynomial.derivative_X_pow]
  have hne : ((j * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  rw [← mul_assoc, ← C_eq_natCast, ← C_mul, div_mul_cancel₀ _ hne, ← pow_mul, mul_comm k j]
  simp only [Nat.add_sub_cancel, map_mul, map_pow, map_neg, map_one, C_eq_natCast]
  ring

@[simp]
theorem eval_derivative_sharpOscPhase (k l : ℕ) (lam t : ℝ) :
    (sharpOscPhase k l lam).derivative.eval t = lam * (t ^ k - 1) ^ l := by
  simp [derivative_sharpOscPhase]

theorem sharpOscPhase_deriv_eq_sparsePolyReal (k l : ℕ) (lam : ℝ) :
    (sharpOscPhase k l lam).derivative =
      sparsePolyReal (fun j : Fin (l + 1) ↦ j.1 * k)
        (fun j ↦ lam * (-1 : ℝ) ^ (l - j.1) * (l.choose j.1 : ℝ)) := by
  rw [derivative_sharpOscPhase, sparsePolyReal_def,
    show (∑ j : Fin (l + 1), C (lam * (-1 : ℝ) ^ (l - j.1) * (l.choose j.1 : ℝ)) * X ^ (j.1 * k)) =
      ∑ j ∈ Finset.range (l + 1),
        C (lam * (-1 : ℝ) ^ (l - j) * (l.choose j : ℝ)) * X ^ (j * k) from
      Fin.sum_univ_eq_sum_range
        (fun j ↦ C (lam * (-1 : ℝ) ^ (l - j) * (l.choose j : ℝ)) * X ^ (j * k)) (l + 1)]
  have hsub : (X ^ k - 1 : ℝ[X]) ^ l = (X ^ k + (-1 : ℝ[X])) ^ l := by ring_nf
  rw [hsub, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pow_mul, mul_comm k j]
  simp only [map_mul, map_pow, map_neg, map_one, C_eq_natCast]
  ring

theorem natDegree_derivative_sharpOscPhase {k l : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : lam ≠ 0) :
    (sharpOscPhase k l lam).derivative.natDegree = k * l := by
  have hk_mono : StrictMono (fun j : Fin (l + 1) ↦ j.1 * k) := fun i j hij ↦
    Nat.mul_lt_mul_of_pos_right hij hk
  have hc_last : lam * (-1 : ℝ) ^ (l - (Fin.last l).1) * (l.choose (Fin.last l).1 : ℝ) ≠ 0 := by
    simp [hlam]
  rw [sharpOscPhase_deriv_eq_sparsePolyReal, natDegree_sparsePolyReal hk_mono hc_last,
    Fin.val_last, mul_comm]

theorem leadingCoeff_derivative_sharpOscPhase {k l : ℕ} (hk : 1 ≤ k) {lam : ℝ} (hlam : lam ≠ 0) :
    (sharpOscPhase k l lam).derivative.leadingCoeff = lam := by
  have hk_mono : StrictMono (fun j : Fin (l + 1) ↦ j.1 * k) := fun i j hij ↦
    Nat.mul_lt_mul_of_pos_right hij hk
  have hc_last : lam * (-1 : ℝ) ^ (l - (Fin.last l).1) * (l.choose (Fin.last l).1 : ℝ) ≠ 0 := by
    simp [hlam]
  rw [Polynomial.leadingCoeff, natDegree_derivative_sharpOscPhase hk hlam,
    sharpOscPhase_deriv_eq_sparsePolyReal,
    show k * l = (fun j : Fin (l + 1) ↦ j.1 * k) (Fin.last l) by simp [mul_comm],
    coeff_sparsePolyReal_apply hk_mono]
  simp

theorem sharpOscPhase_coeff_one {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (lam : ℝ) :
    (sharpOscPhase k l lam).derivative.coeff k = lam * (-1 : ℝ) ^ (l - 1) * (l : ℝ) := by
  have hk_mono : StrictMono (fun j : Fin (l + 1) ↦ j.1 * k) := fun i j hij ↦
    Nat.mul_lt_mul_of_pos_right hij hk
  have h1 := coeff_sparsePolyReal_apply hk_mono
    (fun j : Fin (l + 1) ↦ lam * (-1 : ℝ) ^ (l - j.1) * (l.choose j.1 : ℝ)) ⟨1, by omega⟩
  rw [← sharpOscPhase_deriv_eq_sparsePolyReal] at h1
  simpa using h1

theorem abs_sharpOscPhase_coeff_one {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) (lam : ℝ) :
    |(sharpOscPhase k l lam).derivative.coeff k| = (l : ℝ) * |lam| := by
  rw [sharpOscPhase_coeff_one hk hl, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    mul_one, Nat.abs_cast, mul_comm]

/-- Sparse exponent sequence `0 = k_0 < k_1 < ... < k_L` for `prop:oscIntSharpEx` (`m ≤ k`),
with `k_j = (j - m + 1) * k` for `m ≤ j ≤ L` (and dummy strictly increasing `k_j = j` for
`0 ≤ j < m`, where the coefficients `y_1 = ... = y_{m-1} = 0`). -/
def sharpOscExponents (L m k : ℕ) : Fin (L + 1) → ℕ :=
  fun j ↦ if j.1 < m then j.1 else (j.1 - m + 1) * k

theorem sharpOscExponents_def (L m k : ℕ) :
    sharpOscExponents L m k = fun j ↦ if j.1 < m then j.1 else (j.1 - m + 1) * k := by
  rfl

/-- Sparse derivative coefficients for `prop:oscIntSharpEx`, satisfying
`y_1 = ... = y_{m-1} = 0`, `y_m = lam * (-1)^(L - m) * (L - m + 1)`, and `y_L = lam`. -/
def sharpOscCoeffs (L m : ℕ) (lam : ℝ) : Fin (L + 1) → ℝ :=
  fun j ↦
    if m ≤ j.1 then
      lam * (-1 : ℝ) ^ (L - j.1) * ((L - m + 1).choose (j.1 - m + 1) : ℝ)
    else if j.1 = 0 then lam * (-1 : ℝ) ^ (L - m + 1) else 0

theorem sharpOscCoeffs_def (L m : ℕ) (lam : ℝ) :
    sharpOscCoeffs L m lam = fun j ↦
      if m ≤ j.1 then
        lam * (-1 : ℝ) ^ (L - j.1) * ((L - m + 1).choose (j.1 - m + 1) : ℝ)
      else if j.1 = 0 then lam * (-1 : ℝ) ^ (L - m + 1) else 0 := by
  rfl

@[simp]
theorem sharpOscExponents_zero {L m k : ℕ} (hm : 1 ≤ m) : sharpOscExponents L m k 0 = 0 := by
  rw [sharpOscExponents_def]; dsimp only; rw [Fin.val_zero]
  exact ite_eq_left_iff.mpr fun h ↦ False.elim (h (Nat.lt_of_lt_of_le Nat.zero_lt_one hm))

theorem strictMono_sharpOscExponents {L m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) :
    StrictMono (sharpOscExponents L m k) := by
  intro i j hij
  dsimp only [sharpOscExponents]
  split_ifs with hi hj hj
  · exact hij
  · have hge : 1 ≤ j.1 - m + 1 := by omega
    calc i.1 < m := hi
      _ ≤ k := hmk
      _ = 1 * k := (one_mul k).symm
      _ ≤ (j.1 - m + 1) * k := Nat.mul_le_mul_right k hge
  · exfalso; omega
  · exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

theorem sharpOscExponents_of_ge {L m k : ℕ} {j : Fin (L + 1)} (hj : m ≤ j.1) :
    sharpOscExponents L m k j = (j.1 - m + 1) * k := by
  rw [sharpOscExponents_def]; dsimp only; exact ite_eq_right_iff.mpr fun h ↦ by exfalso; omega

theorem sharpOscExponents_at_m {L m k : ℕ} (hmL : m ≤ L) :
    sharpOscExponents L m k ⟨m, Nat.lt_succ_of_le hmL⟩ = k := by
  rw [sharpOscExponents_of_ge (le_refl m)]; simp

theorem sharpOscCoeffs_eq_zero {L m : ℕ} (lam : ℝ) {j : Fin (L + 1)} (hj1 : 1 ≤ j.1)
    (hjm : j.1 < m) : sharpOscCoeffs L m lam j = 0 := by
  rw [sharpOscCoeffs_def]; dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega),
    ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega)]

theorem sharpOscCoeffs_at_m {L m : ℕ} (hmL : m ≤ L) (lam : ℝ) :
    sharpOscCoeffs L m lam ⟨m, Nat.lt_succ_of_le hmL⟩ =
      lam * (-1 : ℝ) ^ (L - m) * ((L - m + 1 : ℕ) : ℝ) := by
  rw [sharpOscCoeffs_def]; dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ by exfalso; exact h le_rfl)]
  simp

theorem sharpOscCoeffs_last {L m : ℕ} (hmL : m ≤ L) (lam : ℝ) :
    sharpOscCoeffs L m lam (Fin.last L) = lam := by
  rw [sharpOscCoeffs_def]; dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ by exfalso; exact h hmL)]
  simp

theorem abs_sharpOscCoeffs_at_m {L m : ℕ} (hmL : m ≤ L) (lam : ℝ) :
    |sharpOscCoeffs L m lam ⟨m, Nat.lt_succ_of_le hmL⟩| = ((L - m + 1 : ℕ) : ℝ) * |lam| := by
  rw [sharpOscCoeffs_at_m hmL, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one,
    Nat.abs_cast, mul_comm]

theorem derivative_sharpOscPhase_eq_sparsePolyReal_offset {L m k : ℕ} (hm1 : 1 ≤ m)
    (hmL : m ≤ L) (lam : ℝ) :
    (sharpOscPhase k (L - m + 1) lam).derivative =
      sparsePolyReal (sharpOscExponents L m k) (sharpOscCoeffs L m lam) := by
  rw [sharpOscPhase_deriv_eq_sparsePolyReal, sparsePolyReal_def, sparsePolyReal_def,
    Fin.sum_univ_succ]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun j : Fin (L + 1) ↦ j.1 = 0 ∨ m ≤ j.1)]
  have hzero : ∑ j ∈ Finset.univ.filter (fun j : Fin (L + 1) ↦ ¬(j.1 = 0 ∨ m ≤ j.1)),
      C (sharpOscCoeffs L m lam j) * X ^ sharpOscExponents L m k j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hnot := (Finset.mem_filter.mp hj).2
    push Not at hnot
    rw [sharpOscCoeffs_eq_zero lam (Nat.one_le_iff_ne_zero.mpr hnot.1) hnot.2]
    simp
  rw [hzero, add_zero]
  have hfilt_eq : Finset.univ.filter (fun j : Fin (L + 1) ↦ j.1 = 0 ∨ m ≤ j.1) =
      insert (0 : Fin (L + 1)) (Finset.univ.filter (fun j : Fin (L + 1) ↦ m ≤ j.1)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, Fin.val_zero]
  have h0not : (0 : Fin (L + 1)) ∉ Finset.univ.filter (fun j : Fin (L + 1) ↦ m ≤ j.1) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero]; omega
  rw [hfilt_eq, Finset.sum_insert h0not]
  congr 1
  · rw [sharpOscCoeffs_def, sharpOscExponents_zero hm1]
    dsimp only
    rw [Fin.val_zero, ite_eq_right_iff.mpr (fun h ↦ by omega)]
    simp
  · refine Finset.sum_bij (fun j _ ↦ ⟨j.1 - m, by omega⟩) ?_ ?_ ?_ ?_
    · intro j hj; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 := (Finset.mem_filter.mp hj₁).2
      have h2 := (Finset.mem_filter.mp hj₂).2
      have hv := congrArg Fin.val h; dsimp at hv
      exact Fin.ext (by omega)
    · intro r _
      refine ⟨⟨r.1 + m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp; omega
    · intro j hj
      have hj_ge := (Finset.mem_filter.mp hj).2
      have hjlt : j.1 ≤ L := Nat.le_of_lt_succ j.isLt
      rw [sharpOscCoeffs_def, sharpOscExponents_def]
      dsimp only
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj_ge h),
        ite_eq_right_iff.mpr (fun h ↦ by exfalso; omega)]
      simp only [Fin.val_succ]
      rw [show L - m + 1 - (j.1 - m + 1) = L - j.1 by omega]

end PhasePolynomial

section RegionAndExistence

/-- Unbounded parameter region `R` for `lam` in `prop:oscIntSharpEx`:
- when `Odd k`, `R = Set.Ici lam₀` (all `lam ≥ lam₀`),
- when `Even k`, `R = {lam : ℝ | lam₀ ≤ lam ∧ 1/2 ≤ cos (lam * Φ₁(1) + θ₀)}`. -/
def sharpOscRegion (k l : ℕ) (lam₀ : ℝ) : Set ℝ :=
  if Odd k then Set.Ici lam₀
  else
    {lam : ℝ | lam₀ ≤ lam ∧
      (1 / 2 : ℝ) ≤ Real.cos (lam * (sharpOscPhase k l 1).eval 1 +
        if Even (l + 1) then Real.pi / (2 * ((l + 1 : ℕ) : ℝ)) else 0)}

theorem sharpOscRegion_def (k l : ℕ) (lam₀ : ℝ) :
    sharpOscRegion k l lam₀ =
      if Odd k then Set.Ici lam₀
      else
        {lam : ℝ | lam₀ ≤ lam ∧
          (1 / 2 : ℝ) ≤ Real.cos (lam * (sharpOscPhase k l 1).eval 1 +
            if Even (l + 1) then Real.pi / (2 * ((l + 1 : ℕ) : ℝ)) else 0)} := by
  rfl

theorem sharpOscRegion_odd {k : ℕ} (hk : Odd k) (l : ℕ) (lam₀ : ℝ) :
    sharpOscRegion k l lam₀ = Set.Ici lam₀ := by
  rw [sharpOscRegion_def, ite_eq_left_iff.mpr (fun h ↦ absurd hk h)]

theorem sharpOscRegion_even {k : ℕ} (hk : Even k) (l : ℕ) (lam₀ : ℝ) :
    sharpOscRegion k l lam₀ =
      {lam : ℝ | lam₀ ≤ lam ∧
        (1 / 2 : ℝ) ≤ Real.cos (lam * (sharpOscPhase k l 1).eval 1 +
          if Even (l + 1) then Real.pi / (2 * ((l + 1 : ℕ) : ℝ)) else 0)} := by
  rw [sharpOscRegion_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_odd_iff_even.mpr hk))]

theorem le_of_mem_sharpOscRegion {k l : ℕ} {lam₀ lam : ℝ} (h : lam ∈ sharpOscRegion k l lam₀) :
    lam₀ ≤ lam := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [sharpOscRegion_even hk] at h; exact h.1
  · rw [sharpOscRegion_odd hk] at h; exact h

theorem sharpOscRegion_subset_of_le {k l : ℕ} {lam₀ lam₁ : ℝ} (h : lam₀ ≤ lam₁) :
    sharpOscRegion k l lam₁ ⊆ sharpOscRegion k l lam₀ := by
  intro lam hlam
  rcases Nat.even_or_odd k with hk | hk
  · rw [sharpOscRegion_even hk] at hlam ⊢; exact ⟨h.trans hlam.1, hlam.2⟩
  · rw [sharpOscRegion_odd hk] at hlam ⊢; exact h.trans hlam

theorem eval_sharpOscPhase_one_at_one_ne_zero {k l : ℕ} (hk : 1 ≤ k) :
    (sharpOscPhase k l 1).eval 1 ≠ 0 := by
  let Φ₁ := sharpOscPhase k l 1
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ Φ₁.eval x) ((t ^ k - 1) ^ l) t := by
    intro t _; simpa [Φ₁, eval_derivative_sharpOscPhase] using Φ₁.hasDerivAt t
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t ^ k - 1) ^ l) volume 0 1 :=
    (Continuous.pow (Continuous.sub (continuous_pow k) continuous_const) l).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [eval_sharpOscPhase_zero, sub_zero] at hftc
  have hfac : ∀ t : ℝ, (t ^ k - 1) ^ l = (-1 : ℝ) ^ l * (1 - t ^ k) ^ l := fun t ↦ by
    rw [show t ^ k - 1 = (-1 : ℝ) * (1 - t ^ k) by ring, mul_pow]
  have heq : Φ₁.eval 1 = (-1 : ℝ) ^ l * ∫ t in (0 : ℝ)..1, (1 - t ^ k) ^ l := by
    rw [← hftc, intervalIntegral.integral_congr (fun t _ ↦ hfac t),
      intervalIntegral.integral_const_mul]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ k) ^ l) volume 0 (1 / 2) :=
    (Continuous.pow (Continuous.sub continuous_const (continuous_pow k)) l).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (1 - t ^ k) ^ l) volume (1 / 2) 1 :=
    (Continuous.pow (Continuous.sub continuous_const (continuous_pow k)) l).intervalIntegrable _ _
  have hsplit : ∫ t in (0 : ℝ)..1, (1 - t ^ k) ^ l =
      (∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - t ^ k) ^ l) +
        ∫ t in (1 / 2 : ℝ)..1, (1 - t ^ k) ^ l :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hpos1 : (1 / 2 : ℝ) ^ (l + 1) ≤ ∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - t ^ k) ^ l := by
    have hconst : (1 / 2 : ℝ) ^ (l + 1) = ∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (1 / 2 : ℝ) ^ l := by
      simp [pow_succ']
    rw [hconst]
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const hint1
      fun t ht ↦ ?_
    have htk : t ^ k ≤ 1 / 2 :=
      (pow_le_pow_left₀ ht.1 ht.2 k).trans (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
    exact pow_le_pow_left₀ (by norm_num) (by linarith) l
  have hpos2 : 0 ≤ ∫ t in (1 / 2 : ℝ)..1, (1 - t ^ k) ^ l := by
    refine intervalIntegral.integral_nonneg (by norm_num) fun t ht ↦ ?_
    exact pow_nonneg (by linarith [pow_le_one₀ (by linarith [ht.1]) ht.2 (n := k)]) l
  have hIpos : 0 < ∫ t in (0 : ℝ)..1, (1 - t ^ k) ^ l := by
    rw [hsplit]; linarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ (l + 1) by positivity]
  rw [heq]; exact mul_ne_zero (pow_ne_zero l (by norm_num)) hIpos.ne'

theorem exists_mem_sharpOscRegion_ge {k l : ℕ} (hk : 1 ≤ k) (lam₀ M : ℝ) :
    ∃ lam ∈ sharpOscRegion k l lam₀, M ≤ lam := by
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · rw [sharpOscRegion_even hk_even]
    set I₀ : ℝ := (sharpOscPhase k l 1).eval 1
    set θ₀ : ℝ := if Even (l + 1) then Real.pi / (2 * ((l + 1 : ℕ) : ℝ)) else 0
    have hI₀ : I₀ ≠ 0 := eval_sharpOscPhase_one_at_one_ne_zero hk
    set T : ℝ := max M lam₀
    rcases lt_or_gt_of_ne hI₀ with hI₀_neg | hI₀_pos
    · obtain ⟨n, hn⟩ := exists_nat_ge (-(T * I₀ + θ₀) / (2 * Real.pi))
      have hT : T ≤ (-(n : ℝ) * (2 * Real.pi) - θ₀) / I₀ := by
        have h1 : -(T * I₀ + θ₀) ≤ (n : ℝ) * (2 * Real.pi) :=
          (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hn
        exact (le_div_iff_of_neg hI₀_neg).mpr (by linarith)
      refine ⟨(-(n : ℝ) * (2 * Real.pi) - θ₀) / I₀, ⟨(le_max_right M lam₀).trans hT, ?_⟩,
        (le_max_left M lam₀).trans hT⟩
      have harg : (-(n : ℝ) * (2 * Real.pi) - θ₀) / I₀ * I₀ + θ₀ =
          -((n : ℝ) * (2 * Real.pi)) := by rw [div_mul_cancel₀ _ hI₀_neg.ne]; ring
      rw [harg, Real.cos_neg, Real.cos_nat_mul_two_pi]; norm_num
    · obtain ⟨n, hn⟩ := exists_nat_ge ((T * I₀ + θ₀) / (2 * Real.pi))
      have hT : T ≤ ((n : ℝ) * (2 * Real.pi) - θ₀) / I₀ := by
        have h1 : T * I₀ + θ₀ ≤ (n : ℝ) * (2 * Real.pi) :=
          (div_le_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hn
        exact (le_div_iff₀ hI₀_pos).mpr (by linarith)
      refine ⟨((n : ℝ) * (2 * Real.pi) - θ₀) / I₀, ⟨(le_max_right M lam₀).trans hT, ?_⟩,
        (le_max_left M lam₀).trans hT⟩
      have harg : ((n : ℝ) * (2 * Real.pi) - θ₀) / I₀ * I₀ + θ₀ =
          (n : ℝ) * (2 * Real.pi) := by rw [div_mul_cancel₀ _ hI₀_pos.ne']; ring
      rw [harg, Real.cos_nat_mul_two_pi]; norm_num
  · rw [sharpOscRegion_odd hk_odd]
    exact ⟨max M lam₀, le_max_right M lam₀, le_max_left M lam₀⟩

theorem exists_improper_integral_sharpOscPhase {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {lam : ℝ}
    (hlam : lam ≠ 0) :
    ∃ I : ℂ, Filter.Tendsto
      (fun p : ℝ × ℝ ↦
        ∫ t in p.1..p.2, Complex.exp (Complex.I * (((sharpOscPhase k l lam).eval t : ℝ) : ℂ)))
      (Filter.atBot ×ˢ Filter.atTop) (𝓝 I) := by
  obtain ⟨z, hz, _⟩ := exists_sorted_isRootEnumeration_real (sharpOscPhase k l lam).derivative
  have hdeg : 1 ≤ (sharpOscPhase k l lam).derivative.natDegree := by
    rw [natDegree_derivative_sharpOscPhase hk hlam]; exact Nat.mul_pos hk hl
  obtain ⟨I, hI, _⟩ := MeasureTheory.exists_improper_integral_exp_I_polynomial hdeg rfl hz
  exact ⟨I, hI⟩

end RegionAndExistence

section AnalyticBounds

private lemma abs_pow_sub_pow_le {a b M : ℝ} (hM : 0 ≤ M) (ha : |a| ≤ M) (hb : |b| ≤ M) :
    ∀ l : ℕ, |a ^ l - b ^ l| ≤ (l : ℝ) * |a - b| * M ^ (l - 1)
  | 0 => by simp
  | l + 1 => by
    have hsplit : a ^ (l + 1) - b ^ (l + 1) = a * (a ^ l - b ^ l) + (a - b) * b ^ l := by ring
    have ih := abs_pow_sub_pow_le hM ha hb l
    calc |a ^ (l + 1) - b ^ (l + 1)|
        = |a * (a ^ l - b ^ l) + (a - b) * b ^ l| := by rw [hsplit]
      _ ≤ |a * (a ^ l - b ^ l)| + |(a - b) * b ^ l| := abs_add_le _ _
      _ = |a| * |a ^ l - b ^ l| + |a - b| * |b| ^ l := by rw [abs_mul, abs_mul, abs_pow]
      _ ≤ M * ((l : ℝ) * |a - b| * M ^ (l - 1)) + |a - b| * M ^ l := by gcongr
      _ = ((l + 1 : ℕ) : ℝ) * |a - b| * M ^ l := by
        cases l with
        | zero => simp
        | succ m => push_cast; simp only [pow_succ']; ring

private lemma abs_one_add_pow_sub_one_sub_mul_le (k : ℕ) {u : ℝ} (hu : |u| ≤ 1) :
    |(1 + u) ^ k - 1 - (k : ℝ) * u| ≤ (2 : ℝ) ^ k * u ^ 2 := by
  rcases k with _ | _ | m
  · rw [pow_zero, Nat.cast_zero, zero_mul, sub_zero, sub_self, abs_zero]; positivity
  · rw [pow_one, Nat.cast_one, one_mul, add_sub_cancel_left, sub_self, abs_zero]; positivity
  · rw [add_comm 1 u, add_pow u 1 (m + 2), Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [one_pow, mul_one, pow_zero, pow_one, Nat.choose_zero_right, Nat.choose_one_right,
      Nat.cast_one, zero_add]
    have hcancel :
        (∑ x ∈ Finset.range (m + 1), u ^ (x + 1 + 1) * ((m + 2).choose (x + 1 + 1) : ℝ) +
          u * ((m + 2 : ℕ) : ℝ) + 1) - 1 - ((m + 1 + 1 : ℕ) : ℝ) * u =
        ∑ x ∈ Finset.range (m + 1), u ^ (x + 2) * ((m + 2).choose (x + 2) : ℝ) := by
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      ring
    rw [hcancel]
    calc |∑ x ∈ Finset.range (m + 1), u ^ (x + 2) * ((m + 2).choose (x + 2) : ℝ)|
        ≤ ∑ x ∈ Finset.range (m + 1), |u ^ (x + 2) * ((m + 2).choose (x + 2) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ Finset.range (m + 1), u ^ 2 * ((m + 2).choose (x + 2) : ℝ) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          rw [abs_mul, Nat.abs_cast, abs_pow, pow_add, sq_abs]
          have hx1 : |u| ^ x ≤ 1 := pow_le_one₀ (abs_nonneg u) hu
          nlinarith [show (0 : ℝ) ≤ u ^ 2 * ((m + 2).choose (x + 2) : ℝ) by positivity,
            sq_nonneg u]
      _ = u ^ 2 * ∑ x ∈ Finset.range (m + 1), ((m + 2).choose (x + 2) : ℝ) := by
          rw [Finset.mul_sum]
      _ ≤ u ^ 2 * ∑ j ∈ Finset.range (m + 3), ((m + 2).choose j : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg u)
          have hsub : Finset.image (· + 2) (Finset.range (m + 1)) ⊆ Finset.range (m + 3) := by
            intro y hy; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
            rw [Finset.mem_range] at hx ⊢; omega
          rw [← Finset.sum_image (f := fun j ↦ ((m + 2).choose j : ℝ))
            (fun a _ b _ h ↦ by omega)]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.cast_nonneg _
      _ = (2 : ℝ) ^ (m + 2) * u ^ 2 := by
          norm_cast; rw [Nat.sum_range_choose (m + 2)]; push_cast; ring

private lemma taylor_sharpOscPhase_one_le {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {u : ℝ}
    (hu : |u| ≤ 1) :
    |(sharpOscPhase k l 1).eval (1 + u) - (sharpOscPhase k l 1).eval 1 -
        ((k : ℝ) ^ l / ((l + 1 : ℕ) : ℝ)) * u ^ (l + 1)| ≤
      ((l : ℝ) * (2 : ℝ) ^ k * ((k : ℝ) + (2 : ℝ) ^ k) ^ (l - 1)) * |u| ^ (l + 2) := by
  let Φ₁ := sharpOscPhase k l 1
  let c₀ : ℝ := (k : ℝ) ^ l / ((l + 1 : ℕ) : ℝ)
  let C₁ : ℝ := (l : ℝ) * (2 : ℝ) ^ k * ((k : ℝ) + (2 : ℝ) ^ k) ^ (l - 1)
  let g : ℝ → ℝ := fun t ↦ Φ₁.eval (1 + t) - Φ₁.eval 1 - c₀ * t ^ (l + 1)
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv_err : ∀ t : ℝ, |t| ≤ 1 →
      |((1 + t) ^ k - 1) ^ l - ((k : ℝ) * t) ^ l| ≤ C₁ * |t| ^ (l + 1) := by
    intro t ht
    have h1 : |(1 + t) ^ k - 1 - (k : ℝ) * t| ≤ (2 : ℝ) ^ k * t ^ 2 :=
      abs_one_add_pow_sub_one_sub_mul_le k ht
    rw [← sq_abs t] at h1
    have ht_sq_le : |t| ^ 2 ≤ |t| := by nlinarith [abs_nonneg t]
    have ha : |(1 + t) ^ k - 1| ≤ ((k : ℝ) + (2 : ℝ) ^ k) * |t| := by
      have htri : |(1 + t) ^ k - 1| ≤ |(1 + t) ^ k - 1 - (k : ℝ) * t| + |(k : ℝ) * t| := by
        simpa [sub_add_cancel] using abs_add_le ((1 + t) ^ k - 1 - (k : ℝ) * t) ((k : ℝ) * t)
      have hkt : |(k : ℝ) * t| = (k : ℝ) * |t| := by rw [abs_mul, Nat.abs_cast]
      nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
    have hb : |(k : ℝ) * t| ≤ ((k : ℝ) + (2 : ℝ) ^ k) * |t| := by
      rw [abs_mul, Nat.abs_cast]
      nlinarith [abs_nonneg t, show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
    have hpow := abs_pow_sub_pow_le (by positivity : 0 ≤ ((k : ℝ) + (2 : ℝ) ^ k) * |t|) ha hb l
    refine hpow.trans ?_
    rw [mul_pow]
    have h_exp : |t| ^ 2 * |t| ^ (l - 1) = |t| ^ (l + 1) := by
      rw [← pow_add, show 2 + (l - 1) = l + 1 by omega]
    calc (l : ℝ) * |(1 + t) ^ k - 1 - (k : ℝ) * t| *
          (((k : ℝ) + (2 : ℝ) ^ k) ^ (l - 1) * |t| ^ (l - 1))
        ≤ (l : ℝ) * ((2 : ℝ) ^ k * |t| ^ 2) *
            (((k : ℝ) + (2 : ℝ) ^ k) ^ (l - 1) * |t| ^ (l - 1)) := by gcongr
      _ = C₁ * (|t| ^ 2 * |t| ^ (l - 1)) := by dsimp only [C₁]; ring
      _ = C₁ * |t| ^ (l + 1) := by rw [h_exp]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt g (((1 + t) ^ k - 1) ^ l - ((k : ℝ) * t) ^ l) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ ↦ Φ₁.eval (1 + x)) (Φ₁.derivative.eval (1 + t)) t :=
      ((Φ₁.hasDerivAt (1 + t)).comp t ((hasDerivAt_id t).const_add 1)).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun x : ℝ ↦ Φ₁.eval (1 + x) - Φ₁.eval 1)
        (Φ₁.derivative.eval (1 + t)) t := h1.sub_const (Φ₁.eval 1)
    have h3 : HasDerivAt (fun x : ℝ ↦ c₀ * x ^ (l + 1)) (((k : ℝ) * t) ^ l) t := by
      convert (hasDerivAt_pow (l + 1) t).const_mul c₀ using 1
      have hne : ((l + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
      dsimp only [c₀]
      rw [← mul_assoc, div_mul_cancel₀ _ hne, mul_pow, Nat.add_sub_cancel]
    have hsub := h2.sub h3
    convert hsub using 1
    rw [show Φ₁.derivative.eval (1 + t) = ((1 + t) ^ k - 1) ^ l by
      dsimp only [Φ₁]; rw [eval_derivative_sharpOscPhase, one_mul]]
  have hcont : Continuous (fun t : ℝ ↦ ((1 + t) ^ k - 1) ^ l - ((k : ℝ) * t) ^ l) := by fun_prop
  have hftc : g u = ∫ t in (0 : ℝ)..u, (((1 + t) ^ k - 1) ^ l - ((k : ℝ) * t) ^ l) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 u),
      hg0, sub_zero]
  have hbd : ‖g u‖ ≤ (C₁ * |u| ^ (l + 1)) * |u - 0| := by
    rw [hftc]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    have htu : |t| ≤ |u| := by
      rw [Set.mem_uIoc] at ht
      rcases ht with ⟨ht0, htu⟩ | ⟨hut, ht0⟩
      · rw [abs_of_pos ht0, abs_of_nonneg (ht0.le.trans htu)]; exact htu
      · rw [abs_of_nonpos ht0, abs_of_neg (hut.trans_le ht0)]; exact neg_le_neg hut.le
    have h2 : |t| ^ (l + 1) ≤ |u| ^ (l + 1) := pow_le_pow_left₀ (abs_nonneg t) htu (l + 1)
    rw [Real.norm_eq_abs]
    exact (hderiv_err t (htu.trans hu)).trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  rw [Real.norm_eq_abs, sub_zero] at hbd
  exact hbd.trans_eq (by dsimp only [c₀, C₁]; rw [pow_succ]; ring)

private lemma norm_exp_I_mul_sub_exp_I_mul_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  let f : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (t : ℂ))
  have hderiv : ∀ t ∈ Set.uIcc b a,
      HasDerivAt f (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ Complex.I * (x : ℂ)) Complex.I t := by
      simpa using ((hasDerivAt_id t).ofReal_comp).const_mul Complex.I
    simpa [f, mul_comm] using h1.cexp
  have hint :
      IntervalIntegrable (fun t : ℝ ↦ Complex.I * Complex.exp (Complex.I * (t : ℂ))) volume b a :=
    (by fun_prop :
      Continuous fun t : ℝ ↦ Complex.I * Complex.exp (Complex.I * (t : ℂ))).intervalIntegrable b a
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
    (a := b) (b := a) (f := fun t : ℝ ↦ Complex.I * Complex.exp (Complex.I * (t : ℂ))) fun t _ ↦ by
      rw [norm_mul, Complex.norm_I, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  simpa using hbd

private lemma lam_mul_delta_pow_succ_eq_one {l : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    lam * (lam ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ))) ^ (l + 1) = 1 := by
  have h1 : (lam ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ))) ^ (l + 1) = lam ^ (-1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    congr 1; field_simp [show ((l + 1 : ℕ) : ℝ) ≠ 0 by positivity]
  rw [h1, Real.rpow_neg_one, mul_inv_cancel₀ hlam.ne']

private lemma local_integral_sharpOscPhase_sub_le {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {lam R₀ : ℝ} (hlam : 0 < lam) (hR₀ : 0 < R₀)
    (h_small : R₀ * lam ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) ≤ 1) :
    let δ : ℝ := lam ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ))
    let c₀ : ℝ := (k : ℝ) ^ l / ((l + 1 : ℕ) : ℝ)
    let C₁ : ℝ := (l : ℝ) * (2 : ℝ) ^ k * ((k : ℝ) + (2 : ℝ) ^ k) ^ (l - 1)
    let A₀ : ℝ :=
      if Even (l + 1) then
        2 / ((l + 1 : ℕ) : ℝ) * c₀ ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) *
          Real.Gamma ((1 : ℝ) / ((l + 1 : ℕ) : ℝ))
      else
        2 / ((l + 1 : ℕ) : ℝ) * c₀ ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) *
          Real.cos (Real.pi / (2 * ((l + 1 : ℕ) : ℝ))) *
          Real.Gamma ((1 : ℝ) / ((l + 1 : ℕ) : ℝ))
    let θ₀ : ℝ := if Even (l + 1) then Real.pi / (2 * ((l + 1 : ℕ) : ℝ)) else 0
    let I₀ : ℝ := (sharpOscPhase k l 1).eval 1
    ‖(∫ t in (1 - R₀ * δ)..(1 + R₀ * δ),
        Complex.exp (Complex.I * (((sharpOscPhase k l lam).eval t : ℝ) : ℂ))) -
      Complex.exp (Complex.I * ((lam * I₀ + θ₀ : ℝ) : ℂ)) * ((A₀ * δ : ℝ) : ℂ)‖ ≤
      (4 / ((l + 1 : ℕ) : ℝ) * c₀⁻¹) * (R₀ ^ l)⁻¹ * δ +
        2 * C₁ * R₀ ^ (l + 3) * δ ^ 2 := by
  intro δ c₀ C₁ A₀ θ₀ I₀
  have hδ : 0 < δ := Real.rpow_pos_of_pos hlam _
  have hc₀ : 0 < c₀ := by positivity
  have hC₁ : 0 ≤ C₁ := by positivity
  have hε : 0 < R₀ * δ := mul_pos hR₀ hδ
  have hlam_δN : lam * δ ^ (l + 1) = 1 := lam_mul_delta_pow_succ_eq_one hlam
  let f : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (((sharpOscPhase k l lam).eval t : ℝ) : ℂ))
  have hshift : ∫ t in (1 - R₀ * δ)..(1 + R₀ * δ), f t =
      ∫ u in (-(R₀ * δ))..(R₀ * δ), f (1 + u) := by
    have hcomp := intervalIntegral.integral_comp_add_left f (a := -(R₀ * δ)) (b := R₀ * δ) (d := 1)
    rw [show 1 + -(R₀ * δ) = 1 - R₀ * δ by ring] at hcomp; exact hcomp.symm
  have hfac : ∀ u : ℝ, f (1 + u) = Complex.exp (Complex.I * ((lam * I₀ : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((lam * ((sharpOscPhase k l 1).eval (1 + u) - I₀) : ℝ) : ℂ)) := by
    intro u; dsimp only [f, I₀]; rw [eval_sharpOscPhase_eq_mul_one, ← Complex.exp_add]
    congr 1; push_cast; ring
  have h_taylor_int :
      ‖(∫ u in (-(R₀ * δ))..(R₀ * δ),
          Complex.exp (Complex.I * ((lam * ((sharpOscPhase k l 1).eval (1 + u) - I₀) : ℝ) : ℂ))) -
        ∫ u in (-(R₀ * δ))..(R₀ * δ),
          Complex.exp (Complex.I * ((c₀ * lam * u ^ (l + 1) : ℝ) : ℂ))‖ ≤
        2 * C₁ * R₀ ^ (l + 3) * δ ^ 2 := by
    have hcont1 : Continuous fun u : ℝ ↦
        Complex.exp (Complex.I * ((lam * ((sharpOscPhase k l 1).eval (1 + u) - I₀) : ℝ) : ℂ)) := by
      fun_prop
    have hcont2 : Continuous fun u : ℝ ↦
        Complex.exp (Complex.I * ((c₀ * lam * u ^ (l + 1) : ℝ) : ℂ)) := by fun_prop
    rw [← intervalIntegral.integral_sub
      (hcont1.intervalIntegrable _ _) (hcont2.intervalIntegrable _ _)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C₁ * lam * (R₀ * δ) ^ (l + 2)) (a := -(R₀ * δ)) (b := R₀ * δ)
      (f := fun u : ℝ ↦
        Complex.exp (Complex.I * ((lam * ((sharpOscPhase k l 1).eval (1 + u) - I₀) : ℝ) : ℂ)) -
        Complex.exp (Complex.I * ((c₀ * lam * u ^ (l + 1) : ℝ) : ℂ)))
      fun u hu ↦ by
        rw [Set.uIoc_of_le (by linarith : -(R₀ * δ) ≤ R₀ * δ), Set.mem_Ioc] at hu
        have hu_abs : |u| ≤ R₀ * δ := abs_le.mpr ⟨hu.1.le, hu.2⟩
        have htay := taylor_sharpOscPhase_one_le hk hl (hu_abs.trans h_small)
        refine (norm_exp_I_mul_sub_exp_I_mul_le _ _).trans ?_
        have hdiff_eq : lam * ((sharpOscPhase k l 1).eval (1 + u) - I₀) - c₀ * lam * u ^ (l + 1) =
            lam * ((sharpOscPhase k l 1).eval (1 + u) - I₀ - c₀ * u ^ (l + 1)) := by ring
        rw [hdiff_eq, abs_mul, abs_of_pos hlam]
        have hu_pow : |u| ^ (l + 2) ≤ (R₀ * δ) ^ (l + 2) :=
          pow_le_pow_left₀ (abs_nonneg u) hu_abs (l + 2)
        calc lam * |(sharpOscPhase k l 1).eval (1 + u) - I₀ - c₀ * u ^ (l + 1)|
            ≤ lam * (C₁ * |u| ^ (l + 2)) := mul_le_mul_of_nonneg_left htay hlam.le
          _ ≤ lam * (C₁ * (R₀ * δ) ^ (l + 2)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_pow hC₁) hlam.le
          _ = C₁ * lam * (R₀ * δ) ^ (l + 2) := by ring
    refine hbd.trans_eq ?_
    rw [show R₀ * δ - -(R₀ * δ) = 2 * (R₀ * δ) by ring, abs_of_pos (by positivity)]
    calc C₁ * lam * (R₀ * δ) ^ (l + 2) * (2 * (R₀ * δ))
        = 2 * C₁ * R₀ ^ (l + 3) * (lam * δ ^ (l + 1)) * δ ^ 2 := by ring
      _ = 2 * C₁ * R₀ ^ (l + 3) * δ ^ 2 := by rw [hlam_δN, mul_one]
  have hN : 2 ≤ l + 1 := by omega
  have h_c_rpow : (c₀ * lam) ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) =
      c₀ ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) * δ := by
    dsimp only [δ]; rw [Real.mul_rpow hc₀.le hlam.le]
  have h_err_eq :
      (4 / ((l + 1 : ℕ) : ℝ)) * (c₀ * lam) ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) *
        ((c₀ * lam) * (R₀ * δ) ^ (l + 1)) ^ ((1 : ℝ) / ((l + 1 : ℕ) : ℝ) - 1) =
      (4 / ((l + 1 : ℕ) : ℝ) * c₀⁻¹) * (R₀ ^ l)⁻¹ * δ := by
    have harg : c₀ * lam * (R₀ * δ) ^ (l + 1) = c₀ * R₀ ^ (l + 1) := by
      rw [mul_pow, mul_assoc, mul_left_comm lam, hlam_δN, mul_one]
    have hR_rpow : (R₀ ^ (l + 1)) ^ ((1 : ℝ) / ((l + 1 : ℕ) : ℝ) - 1) = (R₀ ^ l)⁻¹ := by
      rw [← Real.rpow_natCast R₀ (l + 1), ← Real.rpow_mul hR₀.le]
      have hne : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hexp : ((l + 1 : ℕ) : ℝ) * ((1 : ℝ) / ((l + 1 : ℕ) : ℝ) - 1) = -(l : ℝ) := by
        field_simp [hne]; push_cast; ring
      rw [hexp, Real.rpow_neg hR₀.le, Real.rpow_natCast]
    have hc_comb : c₀ ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) *
        c₀ ^ ((1 : ℝ) / ((l + 1 : ℕ) : ℝ) - 1) = c₀⁻¹ := by
      rw [← Real.rpow_add hc₀,
        show -(1 : ℝ) / ((l + 1 : ℕ) : ℝ) + ((1 : ℝ) / ((l + 1 : ℕ) : ℝ) - 1) = -1 by ring,
        Real.rpow_neg_one]
    rw [harg, h_c_rpow, Real.mul_rpow hc₀.le (pow_nonneg hR₀.le _), hR_rpow]
    calc (4 / ((l + 1 : ℕ) : ℝ)) * (c₀ ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) * δ) *
          (c₀ ^ ((1 : ℝ) / ((l + 1 : ℕ) : ℝ) - 1) * (R₀ ^ l)⁻¹)
        = (4 / ((l + 1 : ℕ) : ℝ) * (c₀ ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) *
            c₀ ^ ((1 : ℝ) / ((l + 1 : ℕ) : ℝ) - 1))) * (R₀ ^ l)⁻¹ * δ := by ring
      _ = (4 / ((l + 1 : ℕ) : ℝ) * c₀⁻¹) * (R₀ ^ l)⁻¹ * δ := by rw [hc_comb]
  have hgamma_err :
      ‖(∫ u in (-(R₀ * δ))..(R₀ * δ),
          Complex.exp (Complex.I * ((c₀ * lam * u ^ (l + 1) : ℝ) : ℂ))) -
        ((A₀ * δ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ))‖ ≤
        (4 / ((l + 1 : ℕ) : ℝ) * c₀⁻¹) * (R₀ ^ l)⁻¹ * δ := by
    rcases Nat.even_or_odd (l + 1) with hl1_even | hl1_odd
    · have hgam := Complex.norm_integral_Icc_exp_I_mul_pow_even_pos_sub_le hN hl1_even
        (mul_pos hc₀ hlam) hε
      have hA_eq : A₀ * δ = 2 / ((l + 1 : ℕ) : ℝ) * (c₀ * lam) ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) *
          Real.Gamma ((1 : ℝ) / ((l + 1 : ℕ) : ℝ)) := by
        dsimp only [A₀]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl1_even h), h_c_rpow]; ring
      have hθ_eq : θ₀ = Real.pi / (2 * ((l + 1 : ℕ) : ℝ)) := by
        dsimp only [θ₀]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hl1_even h)]
      rw [hA_eq, hθ_eq]
      push_cast at hgam h_err_eq ⊢
      exact hgam.trans_eq h_err_eq
    · have hgam := Complex.norm_integral_Icc_exp_I_mul_pow_odd_sub_le hN hl1_odd
        (mul_pos hc₀ hlam).ne' hε
      rw [abs_of_pos (mul_pos hc₀ hlam)] at hgam
      have hA_eq : A₀ * δ = 2 / ((l + 1 : ℕ) : ℝ) * (c₀ * lam) ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) *
          Real.cos (Real.pi / (2 * ((l + 1 : ℕ) : ℝ))) *
          Real.Gamma ((1 : ℝ) / ((l + 1 : ℕ) : ℝ)) := by
        dsimp only [A₀]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hl1_odd)), h_c_rpow]
        ring
      have hθ_eq : θ₀ = 0 := by
        dsimp only [θ₀]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hl1_odd))]
      rw [hA_eq, hθ_eq, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
      push_cast at hgam h_err_eq ⊢
      exact hgam.trans_eq h_err_eq
  have hphase_eq :
      (∫ t in (1 - R₀ * δ)..(1 + R₀ * δ), f t) -
        Complex.exp (Complex.I * ((lam * I₀ + θ₀ : ℝ) : ℂ)) * ((A₀ * δ : ℝ) : ℂ) =
      Complex.exp (Complex.I * ((lam * I₀ : ℝ) : ℂ)) *
        (((∫ u in (-(R₀ * δ))..(R₀ * δ),
            Complex.exp (Complex.I * ((lam * ((sharpOscPhase k l 1).eval (1 + u) - I₀) : ℝ) : ℂ))) -
          ∫ u in (-(R₀ * δ))..(R₀ * δ),
            Complex.exp (Complex.I * ((c₀ * lam * u ^ (l + 1) : ℝ) : ℂ))) +
        ((∫ u in (-(R₀ * δ))..(R₀ * δ),
            Complex.exp (Complex.I * ((c₀ * lam * u ^ (l + 1) : ℝ) : ℂ))) -
          ((A₀ * δ : ℝ) : ℂ) * Complex.exp (Complex.I * (θ₀ : ℂ)))) := by
    rw [hshift]; simp_rw [hfac, intervalIntegral.integral_const_mul]
    rw [show Complex.exp (Complex.I * ((lam * I₀ + θ₀ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((lam * I₀ : ℝ) : ℂ)) * Complex.exp (Complex.I * (θ₀ : ℂ)) by
      rw [← Complex.exp_add]; congr 1; push_cast; ring]
    ring
  rw [hphase_eq, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact (norm_add_le _ _).trans ((add_le_add h_taylor_int hgamma_err).trans_eq (add_comm _ _))

private lemma inv_deriv_le_of_rpow_lb {k l : ℕ} {lam R₀ δ x : ℝ}
    (hlam : 0 < lam) (hR₀ : 0 < R₀) (hδ : 0 < δ)
    (hlam_δl : lam * δ ^ l = δ⁻¹) (h_lb : (R₀ * δ) ^ l ≤ |x ^ k - 1| ^ l) :
    |(sharpOscPhase k l lam).derivative.eval x|⁻¹ ≤ (R₀ ^ l)⁻¹ * δ := by
  rw [eval_derivative_sharpOscPhase, abs_mul, abs_of_pos hlam, abs_pow]
  have hpos_rhs : 0 < lam * |x ^ k - 1| ^ l :=
    mul_pos hlam (lt_of_lt_of_le (pow_pos (mul_pos hR₀ hδ) l) h_lb)
  refine (inv_le_iff_one_le_mul₀ hpos_rhs).mpr ?_
  have hid : 1 = ((R₀ ^ l)⁻¹ * δ) * (lam * (R₀ * δ) ^ l) := by
    calc 1 = ((R₀ ^ l)⁻¹ * δ) * (R₀ ^ l * δ⁻¹) := by
          field_simp [pow_ne_zero l hR₀.ne', hδ.ne']
      _ = ((R₀ ^ l)⁻¹ * δ) * (lam * (R₀ * δ) ^ l) := by rw [← hlam_δl]; ring
  conv_lhs => rw [hid]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_lb hlam.le) (by positivity)

private lemma tail_integral_sharpOscPhase_le {k l : ℕ} {lam R₀ a b : ℝ}
    (hlam : 0 < lam) (hR₀ : 0 < R₀) (hab : a ≤ b)
    (hmono : MonotoneOn (fun t : ℝ ↦ (sharpOscPhase k l lam).derivative.eval t) (Set.Icc a b) ∨
      AntitoneOn (fun t : ℝ ↦ (sharpOscPhase k l lam).derivative.eval t) (Set.Icc a b))
    (hne : ∀ x ∈ Set.Icc a b, (sharpOscPhase k l lam).derivative.eval x ≠ 0)
    (ha_lb : (R₀ * lam ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ))) ^ l ≤ |a ^ k - 1| ^ l)
    (hb_lb : (R₀ * lam ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ))) ^ l ≤ |b ^ k - 1| ^ l) :
    let δ : ℝ := lam ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ))
    ‖∫ t in a..b, Complex.exp (Complex.I * (((sharpOscPhase k l lam).eval t : ℝ) : ℂ))‖ ≤
      2 * (R₀ ^ l)⁻¹ * δ := by
  intro δ
  have hδ : 0 < δ := Real.rpow_pos_of_pos hlam _
  have hlam_δl : lam * δ ^ l = δ⁻¹ := eq_inv_of_mul_eq_one_left
    (by linarith [lam_mul_delta_pow_succ_eq_one (l := l) hlam,
      show lam * δ ^ l * δ = lam * (lam ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ))) ^ (l + 1) by ring])
  have hvdc := MeasureTheory.norm_integral_exp_I_le_of_monotoneOn_deriv_sharp hab
    (fun x _ ↦ (sharpOscPhase k l lam).hasDerivAt x)
    (sharpOscPhase k l lam).derivative.continuous.continuousOn hmono hne
  have ha_bd := inv_deriv_le_of_rpow_lb hlam hR₀ hδ hlam_δl ha_lb
  have hb_bd := inv_deriv_le_of_rpow_lb hlam hR₀ hδ hlam_δl hb_lb
  exact hvdc.trans ((mul_le_mul_of_nonneg_left (max_le ha_bd hb_bd) zero_le_two).trans_eq (by ring))

private lemma mon_deriv_on_left_interval {k l : ℕ} {lam : ℝ} (hlam : 0 < lam)
    {s : Set ℝ} (hsub_lt : ∀ x ∈ s, x ^ k < 1)
    (hmono_pow : ∀ x ∈ s, ∀ y ∈ s, x ≤ y → x ^ k ≤ y ^ k) :
    (MonotoneOn (fun t : ℝ ↦ (sharpOscPhase k l lam).derivative.eval t) s ∨
      AntitoneOn (fun t : ℝ ↦ (sharpOscPhase k l lam).derivative.eval t) s) ∧
    ∀ x ∈ s, (sharpOscPhase k l lam).derivative.eval x ≠ 0 := by
  have hne : ∀ x ∈ s, (sharpOscPhase k l lam).derivative.eval x ≠ 0 := fun x hx ↦ by
    rw [eval_derivative_sharpOscPhase]
    exact mul_ne_zero hlam.ne' (pow_ne_zero l (sub_ne_zero.mpr (hsub_lt x hx).ne))
  refine ⟨?_, hne⟩
  have hanti_pos : AntitoneOn (fun t : ℝ ↦ (1 - t ^ k) ^ l) s := fun x hx y hy hxy ↦
    pow_le_pow_left₀ (sub_nonneg.mpr (hsub_lt y hy).le)
      (sub_le_sub_left (hmono_pow x hx y hy hxy) 1) l
  have hfac : ∀ t : ℝ, (sharpOscPhase k l lam).derivative.eval t =
      lam * (-1 : ℝ) ^ l * (1 - t ^ k) ^ l := fun t ↦ by
    rw [eval_derivative_sharpOscPhase, show t ^ k - 1 = (-1 : ℝ) * (1 - t ^ k) by ring, mul_pow]
    ring
  rcases Nat.even_or_odd l with hl_even | hl_odd
  · right; intro x hx y hy hxy; dsimp only
    rw [hfac x, hfac y, hl_even.neg_one_pow, mul_one]
    exact mul_le_mul_of_nonneg_left (hanti_pos hx hy hxy) hlam.le
  · left; intro x hx y hy hxy; dsimp only
    rw [hfac x, hfac y, hl_odd.neg_one_pow, mul_neg_one, neg_mul, neg_mul, neg_le_neg_iff]
    exact mul_le_mul_of_nonneg_left (hanti_pos hx hy hxy) hlam.le

private lemma rpow_lb_one_sub {k l : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ε ^ l ≤ |(1 - ε) ^ k - 1| ^ l := by
  have hpow : (1 - ε) ^ k ≤ 1 - ε := pow_le_of_le_one (by linarith) (by linarith) (by omega)
  have h1 : (1 - ε) ^ k ≤ 1 := by linarith
  have hsub_ge : ε ≤ |(1 - ε) ^ k - 1| := by
    rw [abs_of_nonpos (sub_nonpos.mpr h1)]
    linarith
  exact pow_le_pow_left₀ hε.le hsub_ge l

private lemma rpow_lb_one_add {k l : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ε ^ l ≤ |(1 + ε) ^ k - 1| ^ l := by
  have hpow : 1 + ε ≤ (1 + ε) ^ k := le_self_pow₀ (by linarith) (by omega)
  have hsub_ge : ε ≤ |(1 + ε) ^ k - 1| := by rw [abs_of_nonneg (by linarith)]; linarith
  exact pow_le_pow_left₀ hε.le hsub_ge l

private lemma tail_integral_right_le {k l : ℕ} (hk : 1 ≤ k) {lam R₀ b : ℝ} (hlam : 0 < lam)
    (hR₀ : 0 < R₀) (hb : 2 ≤ b)
    (h_small : R₀ * lam ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) ≤ 1 / 2) :
    let δ : ℝ := lam ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ))
    ‖∫ t in (1 + R₀ * δ)..b,
        Complex.exp (Complex.I * (((sharpOscPhase k l lam).eval t : ℝ) : ℂ))‖ ≤
      2 * (R₀ ^ l)⁻¹ * δ := by
  intro δ
  have hδ : 0 < δ := Real.rpow_pos_of_pos hlam _
  have hε : 0 < R₀ * δ := mul_pos hR₀ hδ
  have hmono : MonotoneOn (fun t : ℝ ↦ (sharpOscPhase k l lam).derivative.eval t)
      (Set.Icc (1 + R₀ * δ) b) := by
    intro x hx y hy hxy; dsimp only
    rw [eval_derivative_sharpOscPhase, eval_derivative_sharpOscPhase]
    have hxk : 1 ≤ x ^ k := one_le_pow₀ (by linarith [hx.1])
    have hpow : x ^ k ≤ y ^ k := pow_le_pow_left₀ (by linarith [hx.1]) hxy k
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) l) hlam.le
  have hne : ∀ x ∈ Set.Icc (1 + R₀ * δ) b, (sharpOscPhase k l lam).derivative.eval x ≠ 0 := by
    intro x hx; rw [eval_derivative_sharpOscPhase]
    have hxk : 1 < x ^ k := one_lt_pow₀ (by linarith [hx.1]) (by omega)
    exact mul_ne_zero hlam.ne' (pow_ne_zero l (by linarith))
  have hb_lb : (R₀ * δ) ^ l ≤ |b ^ k - 1| ^ l := by
    have h2 : 2 ≤ b ^ k := (by norm_num : (2 : ℝ) ≤ 2).trans
      ((le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)).trans
        (pow_le_pow_left₀ (by norm_num) hb k))
    have h1bl : 1 ≤ |b ^ k - 1| ^ l := one_le_pow₀ (by rw [abs_of_nonneg (by linarith)]; linarith)
    exact (pow_le_one₀ hε.le (by linarith)).trans h1bl
  exact tail_integral_sharpOscPhase_le hlam hR₀ (by linarith) (Or.inl hmono) hne
    (rpow_lb_one_add hk hε) hb_lb

end AnalyticBounds

section MainTheorems

/-- Core non-stationary phase lower bound for `Φ(0) = 0`, `Φ'(t) = lam * (t^k - 1)^l`
(`1 ≤ k`, `1 ≤ l`): on the unbounded set `sharpOscRegion k l lam₀`, the improper oscillatory
integral exists and satisfies `‖I‖ ≥ c * lam^(-1/(l+1))`. -/
theorem oscIntSharpEx_lower_bound {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ c > 0, ∃ lam₀ > 0,
      (∀ lam ∈ sharpOscRegion k l lam₀, 0 < lam) ∧
      (∀ M : ℝ, ∃ lam ∈ sharpOscRegion k l lam₀, M ≤ lam) ∧
      ∀ lam ∈ sharpOscRegion k l lam₀, ∃ I : ℂ,
        Filter.Tendsto
          (fun p : ℝ × ℝ ↦
            ∫ t in p.1..p.2,
              Complex.exp (Complex.I * (((sharpOscPhase k l lam).eval t : ℝ) : ℂ)))
          (Filter.atBot ×ˢ Filter.atTop) (𝓝 I) ∧
        c * lam ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) ≤ ‖I‖ := by
  let c₀ : ℝ := (k : ℝ) ^ l / ((l + 1 : ℕ) : ℝ)
  let C₁ : ℝ := (l : ℝ) * (2 : ℝ) ^ k * ((k : ℝ) + (2 : ℝ) ^ k) ^ (l - 1)
  let A₀ : ℝ :=
    if Even (l + 1) then
      2 / ((l + 1 : ℕ) : ℝ) * c₀ ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) *
        Real.Gamma ((1 : ℝ) / ((l + 1 : ℕ) : ℝ))
    else
      2 / ((l + 1 : ℕ) : ℝ) * c₀ ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) *
        Real.cos (Real.pi / (2 * ((l + 1 : ℕ) : ℝ))) *
        Real.Gamma ((1 : ℝ) / ((l + 1 : ℕ) : ℝ))
  let θ₀ : ℝ := if Even (l + 1) then Real.pi / (2 * ((l + 1 : ℕ) : ℝ)) else 0
  let I₀ : ℝ := (sharpOscPhase k l 1).eval 1
  have hc₀ : 0 < c₀ := by positivity
  have hC₁ : 0 < C₁ := by positivity
  have hA₀ : 0 < A₀ := by
    have hgam : 0 < Real.Gamma ((1 : ℝ) / ((l + 1 : ℕ) : ℝ)) :=
      Real.Gamma_pos_of_pos (by positivity)
    dsimp only [A₀]; split_ifs
    · positivity
    · have hcos : 0 < Real.cos (Real.pi / (2 * ((l + 1 : ℕ) : ℝ))) := by
        refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
        · linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (2 * ((l + 1 : ℕ) : ℝ)) by positivity]
        · have h2 : (2 : ℝ) < 2 * ((l + 1 : ℕ) : ℝ) := by
            have : (2 : ℝ) ≤ ((l + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ l + 1)
            linarith
          exact div_lt_div_of_pos_left Real.pi_pos zero_lt_two h2
      positivity
  let B_tail : ℝ := 4 + 4 / ((l + 1 : ℕ) : ℝ) * c₀⁻¹
  let R₀ : ℝ := max 1 (8 * B_tail / A₀)
  have hR₀_ge1 : 1 ≤ R₀ := le_max_left 1 _
  have hR₀ : 0 < R₀ := lt_of_lt_of_le zero_lt_one hR₀_ge1
  have hR₀_tail : B_tail * (R₀ ^ l)⁻¹ ≤ A₀ / 8 := by
    have h3 : 8 * B_tail / A₀ ≤ R₀ ^ l := (le_max_right 1 _).trans (le_self_pow₀ hR₀_ge1 (by omega))
    have h4 : B_tail ≤ (A₀ / 8) * R₀ ^ l := by linarith [(div_le_iff₀ hA₀).mp h3]
    exact (mul_inv_le_iff₀ (pow_pos hR₀ l)).mpr (by linarith)
  let M₀ : ℝ := max (2 * R₀) (16 * C₁ * R₀ ^ (l + 3) / A₀)
  let lam₀ : ℝ := max 1 (M₀ ^ (l + 1))
  have hlam₀ : 0 < lam₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  refine ⟨A₀ / 2, by linarith, lam₀, hlam₀,
    fun lam hlam ↦ lt_of_lt_of_le hlam₀ (le_of_mem_sharpOscRegion hlam),
    fun M ↦ exists_mem_sharpOscRegion_ge hk lam₀ M, ?_⟩
  intro lam hlam_mem
  have hlam_ge : lam₀ ≤ lam := le_of_mem_sharpOscRegion hlam_mem
  have hlam : 0 < lam := lt_of_lt_of_le hlam₀ hlam_ge
  obtain ⟨I, hI⟩ := exists_improper_integral_sharpOscPhase hk hl hlam.ne'
  refine ⟨I, hI, ?_⟩
  let δ : ℝ := lam ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ))
  have hδ : 0 < δ := Real.rpow_pos_of_pos hlam _
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hδ_le : δ ≤ M₀⁻¹ := by
    have h1 : δ = (lam ^ ((1 : ℝ) / ((l + 1 : ℕ) : ℝ)))⁻¹ := by
      dsimp only [δ]; rw [← Real.rpow_neg hlam.le, neg_div]
    rw [h1]
    refine inv_anti₀ hM₀_pos ?_
    have h2 : (M₀ ^ (l + 1 : ℕ)) ^ ((1 : ℝ) / ((l + 1 : ℕ) : ℝ)) = M₀ := by
      rw [← Real.rpow_natCast M₀ (l + 1), ← Real.rpow_mul hM₀_pos.le,
        mul_one_div_cancel (by positivity : ((l + 1 : ℕ) : ℝ) ≠ 0), Real.rpow_one]
    calc M₀ = (M₀ ^ (l + 1)) ^ ((1 : ℝ) / ((l + 1 : ℕ) : ℝ)) := h2.symm
      _ ≤ lam ^ ((1 : ℝ) / ((l + 1 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (pow_nonneg hM₀_pos.le _) ((le_max_right _ _).trans hlam_ge)
            (by positivity)
  have h_small : R₀ * δ ≤ 1 / 2 := by
    have hle : M₀⁻¹ ≤ (2 * R₀)⁻¹ := inv_anti₀ (by positivity) (le_max_left _ _)
    calc R₀ * δ ≤ R₀ * (2 * R₀)⁻¹ := mul_le_mul_of_nonneg_left (hδ_le.trans hle) hR₀.le
      _ = 1 / 2 := by field_simp [hR₀.ne']
  have h_quad : 2 * C₁ * R₀ ^ (l + 3) * δ ^ 2 ≤ (A₀ / 8) * δ := by
    have hδ_quad : δ ≤ A₀ / (16 * C₁ * R₀ ^ (l + 3)) :=
      (hδ_le.trans (inv_anti₀ (by positivity) (le_max_right _ _))).trans_eq (inv_div _ _)
    have h1 : 2 * C₁ * R₀ ^ (l + 3) * δ ≤ A₀ / 8 := by
      calc 2 * C₁ * R₀ ^ (l + 3) * δ
          ≤ 2 * C₁ * R₀ ^ (l + 3) * (A₀ / (16 * C₁ * R₀ ^ (l + 3))) :=
            mul_le_mul_of_nonneg_left hδ_quad (by positivity)
        _ = A₀ / 8 := by field_simp [hC₁.ne', hR₀.ne']; norm_num
    nlinarith [hδ]
  have hloc := local_integral_sharpOscPhase_sub_le hk hl hlam hR₀ (h_small.trans (by norm_num))
  dsimp only at hloc
  have herr_sum : B_tail * (R₀ ^ l)⁻¹ * δ + 2 * C₁ * R₀ ^ (l + 3) * δ ^ 2 ≤ (A₀ / 4) * δ := by
    nlinarith [mul_le_mul_of_nonneg_right hR₀_tail hδ.le]
  let f : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * (((sharpOscPhase k l lam).eval t : ℝ) : ℂ))
  have hf_cont : Continuous f := by fun_prop
  set Z : ℂ := Complex.exp (Complex.I * ((lam * I₀ + θ₀ : ℝ) : ℂ)) * ((A₀ * δ : ℝ) : ℂ)
  have herr_three : ∀ a b : ℝ,
      ‖∫ t in a..(1 - R₀ * δ), f t‖ ≤ 2 * (R₀ ^ l)⁻¹ * δ →
      2 ≤ b → ‖(∫ t in a..b, f t) - Z‖ ≤ (A₀ / 4) * δ := by
    intro a b hleft hb
    have hsplit : ∫ t in a..b, f t =
        (∫ t in a..(1 - R₀ * δ), f t) + (∫ t in (1 - R₀ * δ)..(1 + R₀ * δ), f t) +
          (∫ t in (1 + R₀ * δ)..b, f t) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) a (1 - R₀ * δ))
        (hf_cont.intervalIntegrable (μ := volume) (1 - R₀ * δ) (1 + R₀ * δ))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) a (1 + R₀ * δ))
        (hf_cont.intervalIntegrable (μ := volume) (1 + R₀ * δ) b)
      rw [← h2, ← h1]
    have hright := tail_integral_right_le hk hlam hR₀ hb h_small
    have hrearr : (∫ t in a..(1 - R₀ * δ), f t) + (∫ t in (1 - R₀ * δ)..(1 + R₀ * δ), f t) +
          (∫ t in (1 + R₀ * δ)..b, f t) - Z =
        (∫ t in a..(1 - R₀ * δ), f t) + ((∫ t in (1 - R₀ * δ)..(1 + R₀ * δ), f t) - Z) +
          (∫ t in (1 + R₀ * δ)..b, f t) := by ring
    rw [hsplit, hrearr]
    calc ‖_‖ ≤ ‖(∫ t in a..(1 - R₀ * δ), f t) +
            ((∫ t in (1 - R₀ * δ)..(1 + R₀ * δ), f t) - Z)‖ +
          ‖∫ t in (1 + R₀ * δ)..b, f t‖ := norm_add_le _ _
      _ ≤ ‖∫ t in a..(1 - R₀ * δ), f t‖ + ‖(∫ t in (1 - R₀ * δ)..(1 + R₀ * δ), f t) - Z‖ +
            ‖∫ t in (1 + R₀ * δ)..b, f t‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 2 * (R₀ ^ l)⁻¹ * δ +
            ((4 / ((l + 1 : ℕ) : ℝ) * c₀⁻¹) * (R₀ ^ l)⁻¹ * δ + 2 * C₁ * R₀ ^ (l + 3) * δ ^ 2) +
            2 * (R₀ ^ l)⁻¹ * δ := by gcongr
      _ = B_tail * (R₀ ^ l)⁻¹ * δ + 2 * C₁ * R₀ ^ (l + 3) * δ ^ 2 := by
          dsimp only [B_tail]; ring
      _ ≤ (A₀ / 4) * δ := herr_sum
  rcases Nat.even_or_odd k with hk_even | hk_odd
  · rw [sharpOscRegion_even hk_even] at hlam_mem
    have hcos : (1 / 2 : ℝ) ≤ Real.cos (lam * I₀ + θ₀) := hlam_mem.2
    have hleft0 : ‖∫ t in (0 : ℝ)..(1 - R₀ * δ), f t‖ ≤ 2 * (R₀ ^ l)⁻¹ * δ := by
      have hsub_lt : ∀ x ∈ Set.Icc (0 : ℝ) (1 - R₀ * δ), x ^ k < 1 := fun x hx ↦
        (pow_le_pow_left₀ hx.1 hx.2 k).trans_lt
          (pow_lt_one₀ (by linarith [mul_pos hR₀ hδ]) (by linarith [mul_pos hR₀ hδ]) (by omega))
      obtain ⟨hmono, hne⟩ := mon_deriv_on_left_interval hlam hsub_lt fun x hx y _ hxy ↦
        pow_le_pow_left₀ hx.1 hxy k
      have h0_lb : (R₀ * δ) ^ l ≤ |(0 : ℝ) ^ k - 1| ^ l := by
        rw [zero_pow (by omega : k ≠ 0), zero_sub, abs_neg, abs_one, one_pow]
        exact pow_le_one₀ (mul_nonneg hR₀.le hδ.le) (by linarith)
      exact tail_integral_sharpOscPhase_le hlam hR₀ (by linarith) hmono hne h0_lb
        (rpow_lb_one_sub hk (mul_pos hR₀ hδ) h_small)
    have h_symm_eq : ∀ b : ℝ, ∫ t in (-b)..b, f t =
        2 * (((∫ t in (0 : ℝ)..b, f t).re : ℝ) : ℂ) := by
      intro b
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable (μ := volume) (-b) 0)
        (hf_cont.intervalIntegrable (μ := volume) 0 b)).symm
      have hneg : ∫ t in (-b)..0, f t = starRingEnd ℂ (∫ t in (0 : ℝ)..b, f t) := by
        have hcomp := (intervalIntegral.integral_comp_neg f (a := (0 : ℝ)) (b := b)).symm
        simp only [neg_zero] at hcomp; rw [hcomp]
        have hconj_eq : ∀ t : ℝ, f (-t) = starRingEnd ℂ (f t) := fun t ↦ by
          dsimp only [f]
          rw [eval_sharpOscPhase_neg_of_even hk_even, ← Complex.exp_conj, map_mul,
            Complex.conj_I, Complex.conj_ofReal]
          push_cast; ring_nf
        rw [intervalIntegral.integral_congr fun t _ ↦ hconj_eq t]
        simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] using
          Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
            (hf_cont.intervalIntegrable (μ := volume) 0 b)
      rw [hsplit, hneg, add_comm, Complex.add_conj]; push_cast; ring
    have h_symm_lb : ∀ b : ℝ, 2 ≤ b → (A₀ / 2) * δ ≤ ‖∫ t in (-b)..b, f t‖ := by
      intro b hb
      rw [h_symm_eq b, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      have hZ_re : Z.re = A₀ * δ * Real.cos (lam * I₀ + θ₀) := by
        dsimp only [Z]
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
        ring
      have hre_sub := (abs_le.mp ((Complex.abs_re_le_norm _).trans (herr_three 0 b hleft0 hb))).1
      simp only [Complex.sub_re] at hre_sub
      have h1 : (A₀ / 2) * δ ≤ Z.re := by rw [hZ_re]; nlinarith [mul_pos hA₀ hδ]
      have hre_lb : (A₀ / 4) * δ ≤ (∫ t in (0 : ℝ)..b, f t).re := by linarith
      linarith [hre_lb.trans (le_abs_self _)]
    have h_tend_symm : Filter.Tendsto (fun b : ℝ ↦ ∫ t in (-b)..b, f t) Filter.atTop (𝓝 I) :=
      hI.comp (Filter.tendsto_neg_atTop_atBot.prodMk Filter.tendsto_id)
    exact ge_of_tendsto h_tend_symm.norm (Filter.eventually_atTop.mpr ⟨2, h_symm_lb⟩)
  · have h_rect : ∀ a b : ℝ, a ≤ 0 → 2 ≤ b → (A₀ / 2) * δ ≤ ‖∫ t in a..b, f t‖ := by
      intro a b ha hb
      have hlefta : ‖∫ t in a..(1 - R₀ * δ), f t‖ ≤ 2 * (R₀ ^ l)⁻¹ * δ := by
        have hsub_lt : ∀ x ∈ Set.Icc a (1 - R₀ * δ), x ^ k < 1 := fun x hx ↦
          (hk_odd.strictMono_pow (by linarith [hx.2, mul_pos hR₀ hδ])).trans_eq (one_pow k)
        obtain ⟨hmono, hne⟩ := mon_deriv_on_left_interval hlam hsub_lt fun x _ y _ hxy ↦
          hk_odd.strictMono_pow.monotone hxy
        have ha_lb : (R₀ * δ) ^ l ≤ |a ^ k - 1| ^ l := by
          have hak : a ^ k ≤ 0 := by
            simpa [zero_pow (by omega : k ≠ 0)] using hk_odd.strictMono_pow.monotone ha
          have h1a : 1 ≤ |a ^ k - 1| ^ l :=
            one_le_pow₀ (by rw [abs_of_neg (by linarith)]; linarith)
          exact (pow_le_one₀ (mul_nonneg hR₀.le hδ.le) (by linarith)).trans h1a
        exact tail_integral_sharpOscPhase_le hlam hR₀ (by linarith) hmono hne ha_lb
          (rpow_lb_one_sub hk (mul_pos hR₀ hδ) h_small)
      have hZ_norm : ‖Z‖ = A₀ * δ := by
        dsimp only [Z]
        rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hA₀.le hδ.le)]
      have htri := norm_sub_norm_le Z (∫ t in a..b, f t)
      rw [norm_sub_rev, hZ_norm] at htri
      have herr := herr_three a b hlefta hb
      have h3 : (A₀ / 2) * δ ≤ A₀ * δ - (A₀ / 4) * δ := by
        have : A₀ * δ - (A₀ / 4) * δ - (A₀ / 2) * δ = (A₀ / 4) * δ := by ring
        linarith [mul_pos hA₀ hδ]
      linarith
    have hev : ∀ᶠ p : ℝ × ℝ in Filter.atBot ×ˢ Filter.atTop, p.1 ≤ 0 ∧ 2 ≤ p.2 :=
      (Filter.eventually_le_atBot (0 : ℝ)).prod_mk (Filter.eventually_ge_atTop (2 : ℝ))
    exact ge_of_tendsto hI.norm (hev.mono fun p hp ↦ h_rect p.1 p.2 hp.1 hp.2)

/-- Equivalent proposition (`main.tex` lines 973–977, `eq:unifEstExt2`) restated in terms of
`|y_1| = |(sharpOscPhase k l lam).derivative.coeff k| = l * |lam|`. -/
theorem prop_oscIntSharpEx_alt {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    ∃ c > 0, ∃ lam₀ > 0,
      (∀ lam ∈ sharpOscRegion k l lam₀, 0 < lam) ∧
      (∀ M : ℝ, ∃ lam ∈ sharpOscRegion k l lam₀,
        M ≤ |(sharpOscPhase k l lam).derivative.coeff k|) ∧
      ∀ lam ∈ sharpOscRegion k l lam₀, ∃ I : ℂ,
        Filter.Tendsto
          (fun p : ℝ × ℝ ↦
            ∫ t in p.1..p.2,
              Complex.exp (Complex.I * (((sharpOscPhase k l lam).eval t : ℝ) : ℂ)))
          (Filter.atBot ×ˢ Filter.atTop) (𝓝 I) ∧
        c * |(sharpOscPhase k l lam).derivative.coeff k| ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) ≤
          ‖I‖ := by
  obtain ⟨c₀, hc₀, lam₀, hlam₀, hpos, hunb, hlb⟩ := oscIntSharpEx_lower_bound hk hl
  have hl_pos : (0 : ℝ) < (l : ℝ) := by positivity
  refine ⟨c₀ * (l : ℝ) ^ ((1 : ℝ) / ((l + 1 : ℕ) : ℝ)), by positivity, lam₀, hlam₀, hpos, ?_, ?_⟩
  · intro M
    obtain ⟨lam, hlam, hge⟩ := hunb (M / (l : ℝ))
    refine ⟨lam, hlam, ?_⟩
    rw [abs_sharpOscPhase_coeff_one hk hl, abs_of_pos (hpos lam hlam)]
    exact (div_le_iff₀' hl_pos).mp hge
  · intro lam hlam
    obtain ⟨I, hI, hle⟩ := hlb lam hlam
    refine ⟨I, hI, ?_⟩
    have hlam_pos : 0 < lam := hpos lam hlam
    rw [abs_sharpOscPhase_coeff_one hk hl, abs_of_pos hlam_pos,
      Real.mul_rpow hl_pos.le hlam_pos.le]
    have hl_cancel : (l : ℝ) ^ ((1 : ℝ) / ((l + 1 : ℕ) : ℝ)) *
        (l : ℝ) ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_add hl_pos,
        show (1 : ℝ) / ((l + 1 : ℕ) : ℝ) + -(1 : ℝ) / ((l + 1 : ℕ) : ℝ) = 0 by ring,
        Real.rpow_zero]
    calc c₀ * (l : ℝ) ^ ((1 : ℝ) / ((l + 1 : ℕ) : ℝ)) *
          ((l : ℝ) ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) *
            lam ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)))
        = c₀ * ((l : ℝ) ^ ((1 : ℝ) / ((l + 1 : ℕ) : ℝ)) *
            (l : ℝ) ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ))) *
            lam ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) := by ring
      _ = c₀ * lam ^ (-(1 : ℝ) / ((l + 1 : ℕ) : ℝ)) := by rw [hl_cancel, mul_one]
      _ ≤ ‖I‖ := hle

/-- Proposition `prop:oscIntSharpEx` (`main.tex` lines 964–968, `eq:unifEstExt`): for
`1 ≤ m ≤ L` and `k ≥ m`, the polynomial phase with `Φ(0) = 0` and
`Φ'(t) = lam * (t^k - 1)^(L - m + 1)` has `y_1 = ... = y_{m-1} = 0` and
`y_m = lam * (-1)^(L - m) * (L - m + 1)`, and satisfies
`‖∫_{-∞}^∞ exp(i Φ(t)) dt‖ ≥ c * |y_m|^{-1/(L - m + 2)}` on `sharpOscRegion k (L - m + 1) lam₀`. -/
theorem prop_oscIntSharpEx {L m k : ℕ} (hm1 : 1 ≤ m) (hmL : m ≤ L) (hmk : m ≤ k) :
    ∃ c > 0, ∃ lam₀ > 0,
      (∀ lam ∈ sharpOscRegion k (L - m + 1) lam₀, 0 < lam) ∧
      (∀ M : ℝ, ∃ lam ∈ sharpOscRegion k (L - m + 1) lam₀,
        M ≤ |sharpOscCoeffs L m lam ⟨m, Nat.lt_succ_of_le hmL⟩|) ∧
      ∀ lam ∈ sharpOscRegion k (L - m + 1) lam₀, ∃ I : ℂ,
        Filter.Tendsto
          (fun p : ℝ × ℝ ↦
            ∫ t in p.1..p.2,
              Complex.exp (Complex.I * (((sharpOscPhase k (L - m + 1) lam).eval t : ℝ) : ℂ)))
          (Filter.atBot ×ˢ Filter.atTop) (𝓝 I) ∧
        c * |sharpOscCoeffs L m lam ⟨m, Nat.lt_succ_of_le hmL⟩| ^
          (-(1 : ℝ) / ((L - m + 2 : ℕ) : ℝ)) ≤ ‖I‖ := by
  have hk : 1 ≤ k := hm1.trans hmk
  have hl : 1 ≤ L - m + 1 := Nat.succ_pos _
  obtain ⟨c, hc, lam₀, hlam₀, hpos, hunb, hlb⟩ := prop_oscIntSharpEx_alt hk hl
  refine ⟨c, hc, lam₀, hlam₀, hpos, ?_, ?_⟩
  · intro M; obtain ⟨lam, hlam, hge⟩ := hunb M; refine ⟨lam, hlam, ?_⟩
    rwa [abs_sharpOscCoeffs_at_m hmL, ← abs_sharpOscPhase_coeff_one hk hl]
  · intro lam hlam; obtain ⟨I, hI, hle⟩ := hlb lam hlam; refine ⟨I, hI, ?_⟩
    rw [abs_sharpOscCoeffs_at_m hmL, ← abs_sharpOscPhase_coeff_one hk hl]
    simpa [show L - m + 1 + 1 = L - m + 2 by omega] using hle

/-- Necessity corollary (`main.tex` lines 967, 969–972): if the estimate
`‖I‖ ≤ C * |y_m|^{-1/(k+1)}` holds on `sharpOscRegion k (L - m + 1) lam₀`, then necessarily
`L - m + 1 ≤ k`. -/
theorem prop_oscIntSharpEx_necessity {L m k : ℕ} (hm1 : 1 ≤ m) (hmL : m ≤ L) (hmk : m ≤ k)
    {C lam₀ : ℝ}
    (h_upper : ∀ lam ∈ sharpOscRegion k (L - m + 1) lam₀, ∀ I : ℂ,
      Filter.Tendsto
        (fun p : ℝ × ℝ ↦
          ∫ t in p.1..p.2,
            Complex.exp (Complex.I * (((sharpOscPhase k (L - m + 1) lam).eval t : ℝ) : ℂ)))
        (Filter.atBot ×ˢ Filter.atTop) (𝓝 I) →
      ‖I‖ ≤ C * |sharpOscCoeffs L m lam ⟨m, Nat.lt_succ_of_le hmL⟩| ^
        (-(1 : ℝ) / ((k + 1 : ℕ) : ℝ))) :
    L - m + 1 ≤ k := by
  by_contra hlt; push Not at hlt
  have hlt' : k + 1 < L - m + 2 := by omega
  obtain ⟨c, hc, lam₁, _, hpos, _, hlb⟩ := prop_oscIntSharpEx hm1 hmL hmk
  let lam₂ := max lam₀ lam₁
  have hk : 1 ≤ k := hm1.trans hmk
  obtain ⟨lam_w, hlam_w, _⟩ := exists_mem_sharpOscRegion_ge hk lam₂ 1
  have hlam₀_w := sharpOscRegion_subset_of_le (le_max_left lam₀ lam₁) hlam_w
  have hlam₁_w := sharpOscRegion_subset_of_le (le_max_right lam₀ lam₁) hlam_w
  obtain ⟨I_w, hI_w, hI_lb_w⟩ := hlb lam_w hlam₁_w
  have hy_w : 0 < |sharpOscCoeffs L m lam_w ⟨m, Nat.lt_succ_of_le hmL⟩| := by
    rw [abs_sharpOscCoeffs_at_m hmL, abs_of_pos (hpos lam_w hlam₁_w)]; positivity
  have hC_pos : 0 < C := by
    have h1 : 0 < c * |sharpOscCoeffs L m lam_w ⟨m, Nat.lt_succ_of_le hmL⟩| ^
        (-(1 : ℝ) / ((L - m + 2 : ℕ) : ℝ)) := mul_pos hc (Real.rpow_pos_of_pos hy_w _)
    exact pos_of_mul_pos_left (lt_of_lt_of_le h1 (hI_lb_w.trans (h_upper lam_w hlam₀_w I_w hI_w)))
      (Real.rpow_nonneg hy_w.le _)
  let α : ℝ := 1 / ((k + 1 : ℕ) : ℝ) - 1 / ((L - m + 2 : ℕ) : ℝ)
  have hα : 0 < α := by
    have hlt_real : ((k + 1 : ℕ) : ℝ) < ((L - m + 2 : ℕ) : ℝ) := by exact_mod_cast hlt'
    linarith [one_div_lt_one_div_of_lt (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hlt_real]
  obtain ⟨M₀, hM₀⟩ :=
    Filter.eventually_atTop.mp ((tendsto_rpow_atTop hα).eventually_gt_atTop (C / c))
  have hcoeff_pos : (0 : ℝ) < ((L - m + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨lam, hlam, hge⟩ :=
    exists_mem_sharpOscRegion_ge hk lam₂ (max 1 M₀ / ((L - m + 1 : ℕ) : ℝ))
  have hlam₀ := sharpOscRegion_subset_of_le (le_max_left lam₀ lam₁) hlam
  have hlam₁ := sharpOscRegion_subset_of_le (le_max_right lam₀ lam₁) hlam
  obtain ⟨I, hI, hI_lb⟩ := hlb lam hlam₁
  set y : ℝ := |sharpOscCoeffs L m lam ⟨m, Nat.lt_succ_of_le hmL⟩|
  have hy_ge : max 1 M₀ ≤ y := by
    dsimp only [y]; rw [abs_sharpOscCoeffs_at_m hmL, abs_of_pos (hpos lam hlam₁)]
    exact (div_le_iff₀' hcoeff_pos).mp hge
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one ((le_max_left 1 M₀).trans hy_ge)
  have hrpow_gt : C / c < y ^ α := hM₀ y ((le_max_right 1 M₀).trans hy_ge)
  have h_le_y : c * y ^ (-(1 : ℝ) / ((L - m + 2 : ℕ) : ℝ)) ≤
      C * y ^ (-(1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := hI_lb.trans (h_upper lam hlam₀ I hI)
  have h_mul : c * y ^ α ≤ C := by
    have hpos_pow : 0 < y ^ (1 / ((k + 1 : ℕ) : ℝ)) := Real.rpow_pos_of_pos hy_pos _
    calc c * y ^ α
        = (c * y ^ (-(1 : ℝ) / ((L - m + 2 : ℕ) : ℝ))) * y ^ (1 / ((k + 1 : ℕ) : ℝ)) := by
          rw [mul_assoc, ← Real.rpow_add hy_pos]; congr 2; dsimp only [α]; ring
      _ ≤ (C * y ^ (-(1 : ℝ) / ((k + 1 : ℕ) : ℝ))) * y ^ (1 / ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right h_le_y hpos_pow.le
      _ = C := by
          rw [mul_assoc, ← Real.rpow_add hy_pos,
            show -(1 : ℝ) / ((k + 1 : ℕ) : ℝ) + 1 / ((k + 1 : ℕ) : ℝ) = 0 by ring,
            Real.rpow_zero, mul_one]
  linarith [(le_div_iff₀' hc).mpr h_mul]

/-- Necessity corollary stated directly for the full minimum over `m ≤ j ≤ L` in `eq:oscIntEstI`. -/
theorem prop_oscIntSharpEx_necessity_min {L m k : ℕ} (hm1 : 1 ≤ m) (hmL : m ≤ L) (hmk : m ≤ k)
    {C lam₀ : ℝ}
    (h_upper : ∀ lam ∈ sharpOscRegion k (L - m + 1) lam₀, ∀ I : ℂ,
      Filter.Tendsto
        (fun p : ℝ × ℝ ↦
          ∫ t in p.1..p.2,
            Complex.exp (Complex.I * (((sharpOscPhase k (L - m + 1) lam).eval t : ℝ) : ℂ)))
        (Filter.atBot ×ˢ Filter.atTop) (𝓝 I) →
      ‖I‖ ≤ C * (Finset.Icc m L).inf' (Finset.nonempty_Icc.mpr hmL) fun j ↦
        if hj : j ≤ L then
          |sharpOscCoeffs L m lam ⟨j, Nat.lt_succ_of_le hj⟩| ^
            (-(1 : ℝ) / ((sharpOscExponents L m k ⟨j, Nat.lt_succ_of_le hj⟩ + 1 : ℕ) : ℝ))
        else 0) :
    L - m + 1 ≤ k := by
  refine prop_oscIntSharpEx_necessity hm1 hmL hmk (C := C) (lam₀ := max lam₀ 1)
    fun lam hlam I hI ↦ ?_
  have h_ub := h_upper lam (sharpOscRegion_subset_of_le (le_max_left lam₀ 1) hlam) I hI
  have hlam1 : 1 ≤ lam := (le_max_right lam₀ 1).trans (le_of_mem_sharpOscRegion hlam)
  set inf_val := (Finset.Icc m L).inf' (Finset.nonempty_Icc.mpr hmL) fun j ↦
    if hj : j ≤ L then
      |sharpOscCoeffs L m lam ⟨j, Nat.lt_succ_of_le hj⟩| ^
        (-(1 : ℝ) / ((sharpOscExponents L m k ⟨j, Nat.lt_succ_of_le hj⟩ + 1 : ℕ) : ℝ))
    else 0
  have hinf_pos : 0 < inf_val := by
    refine (Finset.lt_inf'_iff _).mpr fun j hj ↦ ?_
    obtain ⟨hjm, hjL⟩ := Finset.mem_Icc.mp hj
    rw [dite_eq_left hjL]
    refine Real.rpow_pos_of_pos (abs_pos.mpr ?_) _
    rw [sharpOscCoeffs_def]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjm h)]
    have hch : 0 < (L - m + 1).choose (j - m + 1) := Nat.choose_pos (by omega)
    exact mul_ne_zero (mul_ne_zero (by linarith) (pow_ne_zero _ (by norm_num)))
      (Nat.cast_ne_zero.mpr hch.ne')
  have hC_nn : 0 ≤ C := by
    by_contra hC; push Not at hC
    linarith [mul_neg_of_neg_of_pos hC hinf_pos, norm_nonneg I]
  have hinf_le : inf_val ≤
      |sharpOscCoeffs L m lam ⟨m, Nat.lt_succ_of_le hmL⟩| ^ (-(1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    have hle := Finset.inf'_le (f := fun j ↦
      if hj : j ≤ L then
        |sharpOscCoeffs L m lam ⟨j, Nat.lt_succ_of_le hj⟩| ^
          (-(1 : ℝ) / ((sharpOscExponents L m k ⟨j, Nat.lt_succ_of_le hj⟩ + 1 : ℕ) : ℝ))
      else 0) (Finset.mem_Icc.mpr ⟨le_rfl, hmL⟩)
    rwa [dite_eq_left hmL, sharpOscExponents_at_m hmL] at hle
  exact h_ub.trans (mul_le_mul_of_nonneg_left hinf_le hC_nn)

end MainTheorems

end

end Papers.arxiv_2204_05046
