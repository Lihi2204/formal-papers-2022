module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henri Cohen, "Elementary Continued
   Fractions for Linear Combinations of Zeta and L Values", arXiv:2212.01095,
   https://arxiv.org/abs/2212.01095v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01095.Basic
public import Papers.arxiv_2212_01095.BauerMuir

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.ComputeDegree

/-!
# Iterated Bauer–Muir Accelerated Continued Fractions for $\log 2$, $\pi^2 / 6$, and $\zeta(3)$

Iterated Bauer–Muir continued-fraction families and explicit specializations for $\log 2$,
$\zeta(2) = \pi^2 / 6$ (from both the positive-term and alternating series), and $\zeta(3)$, for
Henri Cohen, *Elementary Continued Fractions for Linear Combinations of Zeta and $L$ Values*
(`arXiv:2212.01095v1`, Section 5, Examples 1, 2, 3, and 5), formalized in Lean under standard
Lean axioms.

## Main declarations

- `logTwoAccelCF`, `hasBidegreeAtMost_logTwoAccelCF`, `bauerMuirCF_logTwoAccelCF`,
  `convergesTo_logTwoAccelCF`: the $k$-fold Bauer–Muir family
  $[[\sum_{1 \le j \le k} (-1)^{j - 1} / j,\, 2k + 1],\, [(-1)^k,\, n^2]]$ converging to $\log 2$
  for every $k \in \mathbb{N}$, together with specializations at $k = 0, 1, 2, 3$.
- `piSqDivSixPosAccelCF`, `hasBidegreeAtMost_piSqDivSixPosAccelCF`,
  `bauerMuirCF_piSqDivSixPosAccelCF`, `convergesTo_piSqDivSixPosAccelCF`: the $k$-fold Bauer–Muir
  family $[[2\sum_{1 \le j \le k} (-1)^{j - 1} / j^2,\, 2n^2 - 2n + k^2 + k + 1],\,
  [(-1)^k,\, -n^4]]$ converging to $\pi^2 / 6$ for every $k \in \mathbb{N}$, with specializations
  at $k = 0, \dots, 6$.
- `piSqDivSixAltAccelCF`, `hasBidegreeAtMost_piSqDivSixAltAccelCF`,
  `bauerMuirCF_piSqDivSixAltAccelCF`, `convergesTo_piSqDivSixAltAccelCF`: the $k$-fold Bauer–Muir
  family $[[\sum_{1 \le j \le k} 1 / j^2,\, (2k + 1)(2n - 1)],\, [2,\, n^4]]$ converging to
  $\pi^2 / 6$ for every $k \in \mathbb{N}$, with specializations at $k = 0, \dots, 5$.
- `zetaThreeAccelCF`, `hasBidegreeAtMost_zetaThreeAccelCF`, `bauerMuirCF_zetaThreeAccelCF`,
  `convergesTo_zetaThreeAccelCF`: the $k$-fold Bauer–Muir family
  $[[\sum_{1 \le j \le k} 1 / j^3,\, (2n - 1)(n^2 - n + 2k^2 + 2k + 1)],\, [1,\, -n^6]]$
  converging to $\zeta(3)$ (`cohenZeta 3`) for every $k \in \mathbb{N}$, with specializations at
  $k = 0, 1, 2, 3$.

## Source correspondence

- `main.tex` lines 496–509 (Section 5, Example 1): `logTwoAccelCF`,
  `hasBidegreeAtMost_logTwoAccelCF`, `bauerMuirCF_logTwoAccelCF`, `convergesTo_logTwoAccelCF`,
  `convergesTo_logTwoAccelCF_zero` through `convergesTo_logTwoAccelCF_three`.
- `main.tex` lines 513–529 (Section 5, Example 2): `piSqDivSixPosAccelCF`,
  `hasBidegreeAtMost_piSqDivSixPosAccelCF`, `bauerMuirCF_piSqDivSixPosAccelCF`,
  `convergesTo_piSqDivSixPosAccelCF`, `convergesTo_piSqDivSixPosAccelCF_zero` through
  `convergesTo_piSqDivSixPosAccelCF_six`.
- `main.tex` lines 533–550 (Section 5, Example 3): `piSqDivSixAltAccelCF`,
  `hasBidegreeAtMost_piSqDivSixAltAccelCF`, `bauerMuirCF_piSqDivSixAltAccelCF`,
  `convergesTo_piSqDivSixAltAccelCF`, `convergesTo_piSqDivSixAltAccelCF_zero` through
  `convergesTo_piSqDivSixAltAccelCF_five`.
- `main.tex` lines 588–603 (Section 5, Example 5): `zetaThreeAccelCF`,
  `hasBidegreeAtMost_zetaThreeAccelCF`, `bauerMuirCF_zetaThreeAccelCF`,
  `convergesTo_zetaThreeAccelCF`, `convergesTo_zetaThreeAccelCF_zero` through
  `convergesTo_zetaThreeAccelCF_three`.

## Formalization Notes

None.
-/

public section

open Filter Finset Polynomial
open scoped Topology

namespace Papers.arxiv_2212_01095

/-! ### Shared Finite-Sum and Continuant Ratio Helpers -/

private lemma sum_Icc_one_zero (f : ℕ → ℝ) : (∑ j ∈ Finset.Icc 1 0, f j) = 0 := by simp

private lemma sum_Icc_one_succ (f : ℕ → ℝ) (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 (k + 1), f j) = (∑ j ∈ Finset.Icc 1 k, f j) + f (k + 1) :=
  Finset.sum_Icc_succ_top (by omega) f

private lemma dens_ratio_lower_bound {q α β c : ℕ → ℝ}
    (hq0 : q 0 = 1) (hc_pos : ∀ j, 0 < c j) (hc0 : c 0 ≤ q 1)
    (hrec : ∀ j, q (j + 2) = α j * q (j + 1) - β j * q j)
    (hstep : ∀ j, c (j + 1) ≤ α j ∧ β j ≤ (α j - c (j + 1)) * c j) :
    ∀ j, 0 < q j ∧ c j * q j ≤ q (j + 1) := by
  intro j
  induction j with
  | zero =>
    rw [hq0, mul_one]
    exact ⟨zero_lt_one, hc0⟩
  | succ j ih =>
    obtain ⟨hqj, hcj⟩ := ih
    have hqj1 : 0 < q (j + 1) := lt_of_lt_of_le (mul_pos (hc_pos j) hqj) hcj
    refine ⟨hqj1, ?_⟩
    obtain ⟨hα, hβ⟩ := hstep j
    have hmul1 : ((α j - c (j + 1)) * c j) * q j ≤ (α j - c (j + 1)) * q (j + 1) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hcj (sub_nonneg.mpr hα)
    have hmul2 : β j * q j ≤ ((α j - c (j + 1)) * c j) * q j :=
      mul_le_mul_of_nonneg_right hβ hqj.le
    rw [hrec j]
    linarith

private lemma dens_prod_lower_bound {q c : ℕ → ℝ} (hq0 : q 0 = 1)
    (hc_nonneg : ∀ j, 0 ≤ c j) (hratio : ∀ j, c j * q j ≤ q (j + 1)) (n : ℕ) :
    (∏ j ∈ Finset.range n, c j) ≤ q n := by
  induction n with
  | zero => simp [hq0]
  | succ n ih =>
    rw [Finset.prod_range_succ, mul_comm]
    exact (mul_le_mul_of_nonneg_left ih (hc_nonneg n)).trans (hratio n)

private lemma tendsto_const_div_nat_succ (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C / ((n : ℝ) + 1)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)

/-! ### 1. Accelerated Continued Fractions for $\log 2$ -/

/-- The $k$-th Bauer–Muir accelerated continued fraction
$[[\sum_{1 \le j \le k} (-1)^{j - 1} / j,\, 2k + 1],\, [(-1)^k,\, n^2]]$ for $\log 2$. -/
noncomputable def logTwoAccelCF (k : ℕ) : GenContFract ℝ :=
  polyCF (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) / (j : ℝ))
    (C (2 * (k : ℝ) + 1)) ((-1 : ℝ) ^ k) (X ^ 2)

/-- Definitional unfolding of `logTwoAccelCF`. -/
theorem logTwoAccelCF_def (k : ℕ) :
    logTwoAccelCF k =
      polyCF (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) / (j : ℝ))
        (C (2 * (k : ℝ) + 1)) ((-1 : ℝ) ^ k) (X ^ 2) := by rfl

/-- `logTwoAccelCF k` has polynomial bidegree at most `(0, 2)` (and hence `(1, 2)`). -/
theorem hasBidegreeAtMost_logTwoAccelCF (k : ℕ) :
    HasBidegreeAtMost (logTwoAccelCF k) 0 2 := by
  rw [logTwoAccelCF_def]
  exact hasBidegreeAtMost_polyCF _ _ (natDegree_C _).le (by compute_degree!)

/-- Every denominator continuant of `logTwoAccelCF k` is strictly positive. -/
theorem logTwoAccelCF_dens_pos (k n : ℕ) : 0 < (logTwoAccelCF k).dens n := by
  rw [logTwoAccelCF_def]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [polyCF_def, seqCF_def, cohenCF_dens_zero]; exact zero_lt_one
    · rw [polyCF_dens_one, eval_C]; positivity
    · rw [polyCF_dens_add_two]
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      simp only [eval_C, eval_pow, eval_X]
      positivity

/-- One step of Bauer–Muir acceleration with $r(n) = n - (k + 1)$ transforms the coefficient
sequences of `logTwoAccelCF k` into `logTwoAccelCF (k + 1)` with constant $d(n) = -(k + 1)^2$. -/
theorem bauerMuirCF_logTwoAccelCF (k : ℕ) :
    bauerMuirCF
      (fun n : ℕ ↦ if n = 0 then ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) / (j : ℝ)
        else 2 * (k : ℝ) + 1)
      (fun n : ℕ ↦ if n = 0 then (-1 : ℝ) ^ k else (n : ℝ) ^ 2)
      (fun n : ℕ ↦ (n : ℝ) - ((k : ℝ) + 1)) =
    logTwoAccelCF (k + 1) := by
  let m : ℝ := (k : ℝ) + 1
  let a : ℕ → ℝ := fun n ↦
    if n = 0 then ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) / (j : ℝ) else 2 * (k : ℝ) + 1
  let b : ℕ → ℝ := fun n ↦ if n = 0 then (-1 : ℝ) ^ k else (n : ℝ) ^ 2
  let r : ℕ → ℝ := fun n ↦ (n : ℝ) - m
  have hm : m ≠ 0 := by dsimp [m]; positivity
  have hR1 : bauerMuirR a r 1 = m := by
    simp only [bauerMuirR_def, a, r, m, one_ne_zero, ↓reduceIte, Nat.cast_one]; ring
  have hc_ne : -(m ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hm)
  have hd : ∀ n ≥ 1, bauerMuirD a b r n = -(m ^ 2) := fun n hn ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [bauerMuirD_def, bauerMuirR_def, a, b, r, m, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte]
    push_cast; ring
  rw [logTwoAccelCF_def]
  refine bauerMuirCF_eq_polyCF_of_const_d hc_ne hd ?_ ?_ (fun j ↦ ?_) ?_ (fun j ↦ ?_)
  · rw [hR1, sum_Icc_one_succ, Nat.add_sub_cancel]
    simp only [a, b, ↓reduceIte]; dsimp [m]; push_cast; rfl
  · rw [hR1]
    simp only [bauerMuirR_def, a, b, r, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte,
      Nat.cast_one, Nat.cast_ofNat, eval_C]
    field_simp [hm]; dsimp [m]; push_cast; ring
  · simp only [bauerMuirR_def, a, r, m, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ↓reduceIte, eval_C]
    push_cast; ring
  · rw [hR1]
    simp only [b, ↓reduceIte, pow_succ]
    field_simp [hm]
  · simp [b]

/-- For every $k \in \mathbb{N}$, `logTwoAccelCF k` converges to $\log 2$. -/
theorem convergesTo_logTwoAccelCF (k : ℕ) :
    ConvergesTo (logTwoAccelCF k) (Real.log 2) := by
  induction k with
  | zero =>
    have halt := tendsto_alternating_sum_cohenZetaStar (le_rfl : 1 ≤ 1)
    rw [cohenZetaStar_one, Nat.sub_self, pow_zero, div_one] at halt
    have hproto := convergesTo_prototypical_alt_of_eval_zero (P := (X : Polynomial ℝ))
      (by simp) (fun n hn ↦ by simp only [eval_X]; positivity)
      (halt.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ by simp)
    have hX : (X - X.comp (X - 1) : Polynomial ℝ) = C (2 * ((0 : ℕ) : ℝ) + 1) := by
      rw [show (2 * ((0 : ℕ) : ℝ) + 1) = 1 by norm_num, map_one, X_comp]; ring
    rw [logTwoAccelCF_def, sum_Icc_one_zero, pow_zero, ← hX]
    exact hproto
  | succ k ih =>
    let a : ℕ → ℝ := fun n ↦
      if n = 0 then ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) / (j : ℝ) else 2 * (k : ℝ) + 1
    let b : ℕ → ℝ := fun n ↦ if n = 0 then (-1 : ℝ) ^ k else (n : ℝ) ^ 2
    let r : ℕ → ℝ := fun n ↦ (n : ℝ) - ((k : ℝ) + 1)
    have hcf : cohenCF a b = logTwoAccelCF k := by
      rw [logTwoAccelCF_def, polyCF_def, seqCF_def]
      exact cohenCF_congr (fun n ↦ by rcases n with _ | _ <;> simp [a])
        (fun n ↦ by rcases n with _ | _ <;> simp [b])
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hR1 : bauerMuirR a r 1 ≠ 0 := by
      have hval : bauerMuirR a r 1 = (k : ℝ) + 1 := by simp [bauerMuirR_def, a, r]; ring
      rw [hval]; exact hk1
    have hd : ∀ n ≥ 1, bauerMuirD a b r n ≠ 0 := fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hval : bauerMuirD a b r (m + 1) = -(((k : ℝ) + 1) ^ 2) := by
        simp only [bauerMuirD_def, bauerMuirR_def, a, b, r, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte]
        push_cast; ring
      rw [hval]; exact neg_ne_zero.mpr (pow_ne_zero 2 hk1)
    rw [← bauerMuirCF_logTwoAccelCF k]
    refine (hcf.symm ▸ ih).bauerMuirCF_of_nonneg hR1 hd ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    refine ⟨by rw [hcf]; exact logTwoAccelCF_dens_pos k n, ?_⟩
    have hnk : (k : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    push_cast; linarith

/-- Base continued fraction `[[0, 1], [1, n^2]]` converging to $\log 2$ ($k = 0$). -/
theorem convergesTo_logTwoAccelCF_zero :
    ConvergesTo (polyCF (0 : ℝ) 1 1 (X ^ 2)) (Real.log 2) := by
  have h := convergesTo_logTwoAccelCF 0
  rw [logTwoAccelCF_def, sum_Icc_one_zero,
    show (2 * ((0 : ℕ) : ℝ) + 1) = 1 by norm_num, map_one, pow_zero] at h
  exact h

/-- First Bauer–Muir accelerated continued fraction `[[1, 3], [-1, n^2]]` for $\log 2$ ($k = 1$). -/
theorem convergesTo_logTwoAccelCF_one :
    ConvergesTo (polyCF (1 : ℝ) 3 (-1) (X ^ 2)) (Real.log 2) := by
  have h := convergesTo_logTwoAccelCF 1
  rw [logTwoAccelCF_def, show (2 * ((1 : ℕ) : ℝ) + 1) = 3 by norm_num, map_ofNat] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2 <;> norm_num

/-- Second Bauer–Muir accelerated continued fraction `[[1/2, 5], [1, n^2]]` for $\log 2$
($k = 2$). -/
theorem convergesTo_logTwoAccelCF_two :
    ConvergesTo (polyCF (1 / 2 : ℝ) 5 1 (X ^ 2)) (Real.log 2) := by
  have h := convergesTo_logTwoAccelCF 2
  rw [logTwoAccelCF_def, show (2 * ((2 : ℕ) : ℝ) + 1) = 5 by norm_num, map_ofNat] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2 <;> norm_num

/-- Third Bauer–Muir accelerated continued fraction `[[5/6, 7], [-1, n^2]]` for $\log 2$
($k = 3$). -/
theorem convergesTo_logTwoAccelCF_three :
    ConvergesTo (polyCF (5 / 6 : ℝ) 7 (-1) (X ^ 2)) (Real.log 2) := by
  have h := convergesTo_logTwoAccelCF 3
  rw [logTwoAccelCF_def, show (2 * ((3 : ℕ) : ℝ) + 1) = 7 by norm_num, map_ofNat] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2 <;> norm_num

/-! ### 2. Accelerated Continued Fractions for $\pi^2 / 6$ (Positive-Term Series) -/

/-- The $k$-th Bauer–Muir accelerated continued fraction
$[[2\sum_{1 \le j \le k} (-1)^{j - 1} / j^2,\, 2n^2 - 2n + k^2 + k + 1],\, [(-1)^k,\, -n^4]]$
for $\pi^2 / 6$. -/
noncomputable def piSqDivSixPosAccelCF (k : ℕ) : GenContFract ℝ :=
  polyCF (2 * ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) / (j : ℝ) ^ 2)
    (2 * X ^ 2 - 2 * X + C ((k : ℝ) ^ 2 + (k : ℝ) + 1)) ((-1 : ℝ) ^ k) (-X ^ 4)

/-- Definitional unfolding of `piSqDivSixPosAccelCF`. -/
theorem piSqDivSixPosAccelCF_def (k : ℕ) :
    piSqDivSixPosAccelCF k =
      polyCF (2 * ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) / (j : ℝ) ^ 2)
        (2 * X ^ 2 - 2 * X + C ((k : ℝ) ^ 2 + (k : ℝ) + 1)) ((-1 : ℝ) ^ k) (-X ^ 4) := by rfl

/-- `piSqDivSixPosAccelCF k` has polynomial bidegree at most `(2, 4)`. -/
theorem hasBidegreeAtMost_piSqDivSixPosAccelCF (k : ℕ) :
    HasBidegreeAtMost (piSqDivSixPosAccelCF k) 2 4 := by
  rw [piSqDivSixPosAccelCF_def]
  refine hasBidegreeAtMost_polyCF _ _ ?_ (by rw [natDegree_neg]; compute_degree!)
  refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C _).le.trans (Nat.zero_le _)))
  compute_degree!

private lemma piSqDivSixPosAccelCF_dens_step (k : ℕ) :
    ∀ j : ℕ, 0 < (piSqDivSixPosAccelCF k).dens j ∧
      ((j : ℝ) + 1) ^ 2 * (piSqDivSixPosAccelCF k).dens j ≤
        (piSqDivSixPosAccelCF k).dens (j + 1) := by
  refine dens_ratio_lower_bound
    (α := fun j ↦ 2 * ((j + 2 : ℕ) : ℝ) ^ 2 - 2 * ((j + 2 : ℕ) : ℝ) +
      ((k : ℝ) ^ 2 + (k : ℝ) + 1))
    (β := fun j ↦ ((j + 1 : ℕ) : ℝ) ^ 4)
    (by rw [piSqDivSixPosAccelCF_def, polyCF_def, seqCF_def, cohenCF_dens_zero])
    (fun j ↦ by positivity)
    (by
      rw [piSqDivSixPosAccelCF_def, polyCF_dens_one]
      simp only [eval_add, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_C]
      push_cast; nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k])
    (fun j ↦ by
      rw [piSqDivSixPosAccelCF_def, polyCF_dens_add_two]
      simp only [eval_add, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_C, eval_neg]
      ring)
    (fun j ↦ ⟨?_, ?_⟩)
  · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]
  · push_cast
    have hk : 0 ≤ (k : ℝ) ^ 2 + (k : ℝ) := by positivity
    nlinarith [mul_nonneg hk (sq_nonneg ((j : ℝ) + 1))]

/-- Every denominator continuant of `piSqDivSixPosAccelCF k` is strictly positive. -/
theorem piSqDivSixPosAccelCF_dens_pos (k n : ℕ) : 0 < (piSqDivSixPosAccelCF k).dens n :=
  (piSqDivSixPosAccelCF_dens_step k n).1

private lemma piSqDivSixPosAccelCF_dens_ge_sq_factorial (k n : ℕ) :
    (n.factorial : ℝ) ^ 2 ≤ (piSqDivSixPosAccelCF k).dens n := by
  have hprod : (∏ j ∈ Finset.range n, ((j : ℝ) + 1) ^ 2) = (n.factorial : ℝ) ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
  rw [← hprod]
  exact dens_prod_lower_bound
    (by rw [piSqDivSixPosAccelCF_def, polyCF_def, seqCF_def, cohenCF_dens_zero])
    (fun j ↦ by positivity) (fun j ↦ (piSqDivSixPosAccelCF_dens_step k j).2) n

private lemma piSqDivSixPosAccelCF_succ_dens_ge (k n : ℕ) :
    ((n : ℝ) + 1) * (n.factorial : ℝ) ^ 2 ≤ (piSqDivSixPosAccelCF (k + 1)).dens n := by
  have hstep : ∀ j : ℕ, 0 < (piSqDivSixPosAccelCF (k + 1)).dens j ∧
      (((j : ℝ) + 1) * ((j : ℝ) + 2)) * (piSqDivSixPosAccelCF (k + 1)).dens j ≤
        (piSqDivSixPosAccelCF (k + 1)).dens (j + 1) := by
    refine dens_ratio_lower_bound
      (α := fun j ↦ 2 * ((j + 2 : ℕ) : ℝ) ^ 2 - 2 * ((j + 2 : ℕ) : ℝ) +
        (((k + 1 : ℕ) : ℝ) ^ 2 + ((k + 1 : ℕ) : ℝ) + 1))
      (β := fun j ↦ ((j + 1 : ℕ) : ℝ) ^ 4)
      (by rw [piSqDivSixPosAccelCF_def, polyCF_def, seqCF_def, cohenCF_dens_zero])
      (fun j ↦ by positivity)
      (by
        rw [piSqDivSixPosAccelCF_def, polyCF_dens_one]
        simp only [eval_add, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_C]
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k])
      (fun j ↦ by
        rw [piSqDivSixPosAccelCF_def, polyCF_dens_add_two]
        simp only [eval_add, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_C, eval_neg]
        ring)
      (fun j ↦ ⟨?_, ?_⟩)
    · push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) k]
    · push_cast
      have hk : 2 ≤ ((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hid : ((j : ℝ) ^ 2 + (j : ℝ) + 1) * (((j : ℝ) + 1) * ((j : ℝ) + 2)) -
          ((j : ℝ) + 1) ^ 4 = (j : ℝ) + 1 := by ring
      have hgap : (j : ℝ) ^ 2 + (j : ℝ) + 1 ≤
          2 * ((j : ℝ) + 2) ^ 2 - 2 * ((j : ℝ) + 2) +
            (((k : ℝ) + 1) ^ 2 + ((k : ℝ) + 1) + 1) -
            (((j : ℝ) + 1 + 1) * ((j : ℝ) + 1 + 2)) := by linarith
      have hmul := mul_le_mul_of_nonneg_right hgap
        (by positivity : 0 ≤ ((j : ℝ) + 1) * ((j : ℝ) + 2))
      linarith [Nat.cast_nonneg (α := ℝ) j]
  have hprod : (∏ j ∈ Finset.range n, (((j : ℝ) + 1) * ((j : ℝ) + 2))) =
      ((n : ℝ) + 1) * (n.factorial : ℝ) ^ 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
  rw [← hprod]
  exact dens_prod_lower_bound
    (by rw [piSqDivSixPosAccelCF_def, polyCF_def, seqCF_def, cohenCF_dens_zero])
    (fun j ↦ by positivity) (fun j ↦ (hstep j).2) n

/-- One step of Bauer–Muir acceleration with
$r(n) = -n^2 + (k + 1)n - (k + 1)^2 / 2$ transforms the coefficient sequences of
`piSqDivSixPosAccelCF k` into `piSqDivSixPosAccelCF (k + 1)` with constant
$d(n) = -(k + 1)^4 / 4$. -/
theorem bauerMuirCF_piSqDivSixPosAccelCF (k : ℕ) :
    bauerMuirCF
      (fun n : ℕ ↦ if n = 0 then 2 * ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) / (j : ℝ) ^ 2
        else 2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + ((k : ℝ) ^ 2 + (k : ℝ) + 1))
      (fun n : ℕ ↦ if n = 0 then (-1 : ℝ) ^ k else -(n : ℝ) ^ 4)
      (fun n : ℕ ↦ -(n : ℝ) ^ 2 + ((k : ℝ) + 1) * (n : ℝ) - ((k : ℝ) + 1) ^ 2 / 2) =
    piSqDivSixPosAccelCF (k + 1) := by
  let m : ℝ := (k : ℝ) + 1
  let a : ℕ → ℝ := fun n ↦
    if n = 0 then 2 * ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) / (j : ℝ) ^ 2
    else 2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + ((k : ℝ) ^ 2 + (k : ℝ) + 1)
  let b : ℕ → ℝ := fun n ↦ if n = 0 then (-1 : ℝ) ^ k else -(n : ℝ) ^ 4
  let r : ℕ → ℝ := fun n ↦ -(n : ℝ) ^ 2 + m * (n : ℝ) - m ^ 2 / 2
  have hm : m ≠ 0 := by dsimp [m]; positivity
  have hR1 : bauerMuirR a r 1 = m ^ 2 / 2 := by
    simp only [bauerMuirR_def, a, r, m, one_ne_zero, ↓reduceIte, Nat.cast_one]; ring
  have hc_ne : -(m ^ 4) / 4 ≠ 0 := by
    have : 0 < m ^ 4 / 4 := by dsimp [m]; positivity
    linarith
  have hd : ∀ n ≥ 1, bauerMuirD a b r n = -(m ^ 4) / 4 := fun n hn ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [bauerMuirD_def, bauerMuirR_def, a, b, r, m, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte]
    push_cast; ring
  rw [piSqDivSixPosAccelCF_def]
  refine bauerMuirCF_eq_polyCF_of_const_d hc_ne hd ?_ ?_ (fun j ↦ ?_) ?_ (fun j ↦ ?_)
  · rw [hR1, sum_Icc_one_succ, Nat.add_sub_cancel]
    simp only [a, b, ↓reduceIte]
    have hm' : ((k + 1 : ℕ) : ℝ) = m := by dsimp [m]; push_cast; rfl
    rw [hm']; field_simp [hm]
  · rw [hR1]
    simp only [bauerMuirR_def, a, b, r, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte,
      Nat.cast_one, Nat.cast_ofNat, eval_add, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X,
      eval_C]
    have hk_eq : (k : ℝ) = m - 1 := by dsimp [m]; ring
    have hk1_eq : ((k + 1 : ℕ) : ℝ) = m := by dsimp [m]; push_cast; rfl
    rw [hk1_eq, hk_eq]; field_simp [hm]; ring
  · simp only [bauerMuirR_def, a, r, m, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ↓reduceIte, eval_add, eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_C]
    push_cast; ring
  · rw [hR1]
    simp only [b, ↓reduceIte, pow_succ]
    field_simp [hm]; ring
  · simp [b]

/-- For every $k \in \mathbb{N}$, `piSqDivSixPosAccelCF k` converges to $\pi^2 / 6$. -/
theorem convergesTo_piSqDivSixPosAccelCF (k : ℕ) :
    ConvergesTo (piSqDivSixPosAccelCF k) (Real.pi ^ 2 / 6) := by
  induction k with
  | zero =>
    have htriv := convergesTo_trivial_cohenZeta (le_rfl : 2 ≤ 2)
    rw [cohenZeta_two] at htriv
    have hA : (X ^ 2 + (X - 1) ^ 2 : Polynomial ℝ) =
        2 * X ^ 2 - 2 * X + C (((0 : ℕ) : ℝ) ^ 2 + ((0 : ℕ) : ℝ) + 1) := by
      rw [show (((0 : ℕ) : ℝ) ^ 2 + ((0 : ℕ) : ℝ) + 1) = 1 by norm_num, map_one]; ring
    rw [piSqDivSixPosAccelCF_def, sum_Icc_one_zero, mul_zero, pow_zero, ← hA]
    exact htriv
  | succ k ih =>
    let m : ℝ := (k : ℝ) + 1
    let a : ℕ → ℝ := fun n ↦
      if n = 0 then 2 * ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j - 1) / (j : ℝ) ^ 2
      else 2 * (n : ℝ) ^ 2 - 2 * (n : ℝ) + ((k : ℝ) ^ 2 + (k : ℝ) + 1)
    let b : ℕ → ℝ := fun n ↦ if n = 0 then (-1 : ℝ) ^ k else -(n : ℝ) ^ 4
    let r : ℕ → ℝ := fun n ↦ -(n : ℝ) ^ 2 + m * (n : ℝ) - m ^ 2 / 2
    have hcf : cohenCF a b = piSqDivSixPosAccelCF k := by
      rw [piSqDivSixPosAccelCF_def, polyCF_def, seqCF_def]
      exact cohenCF_congr (fun n ↦ by rcases n with _ | _ <;> simp [a])
        (fun n ↦ by rcases n with _ | _ <;> simp [b])
    have hm_pos : 0 < m := by dsimp [m]; positivity
    have hR1_eq : bauerMuirR a r 1 = m ^ 2 / 2 := by
      simp only [bauerMuirR_def, a, r, m, one_ne_zero, ↓reduceIte, Nat.cast_one]; ring
    have hR1_pos : 0 < bauerMuirR a r 1 := by rw [hR1_eq]; positivity
    have hd : ∀ n ≥ 1, bauerMuirD a b r n ≠ 0 := fun n hn ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hval : bauerMuirD a b r (j + 1) = -(m ^ 4) / 4 := by
        simp only [bauerMuirD_def, bauerMuirR_def, a, b, r, m, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte]
        push_cast; ring
      rw [hval]
      have : 0 < m ^ 4 / 4 := by positivity
      linarith
    have hb_prod : ∀ n : ℕ, (∏ i ∈ Finset.range (n + 1), b i) =
        (-1 : ℝ) ^ k * (-1 : ℝ) ^ n * (n.factorial : ℝ) ^ 4 := fun n ↦ by
      induction n with
      | zero => simp [b]
      | succ n ihn =>
        rw [Finset.prod_range_succ, ihn, Nat.factorial_succ]
        simp only [b, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ]
        push_cast; ring
    have hBM := bauerMuirCF_piSqDivSixPosAccelCF k
    change bauerMuirCF a b r = piSqDivSixPosAccelCF (k + 1) at hBM
    rw [← hBM]
    refine (convergesTo_bauerMuirCF_iff_of_det_tendsto_zero hR1_pos.ne' hd ?_ ?_).mpr
      (hcf.symm ▸ ih)
    · exact Eventually.of_forall fun n ↦
        ⟨by rw [hcf]; exact (piSqDivSixPosAccelCF_dens_pos k n).ne',
         by rw [hBM]; exact (piSqDivSixPosAccelCF_dens_pos (k + 1) n).ne'⟩
    · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (tendsto_const_div_nat_succ (1 / bauerMuirR a r 1)))
      rw [sub_zero, Real.norm_eq_abs, hcf, hBM, hb_prod n, abs_div]
      have hnum : |(-1 : ℝ) ^ n * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ n * (n.factorial : ℝ) ^ 4)| =
          (n.factorial : ℝ) ^ 4 := by
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      have hq0 := piSqDivSixPosAccelCF_dens_pos k n
      have hq1 := piSqDivSixPosAccelCF_dens_pos (k + 1) n
      have hden_pos : 0 < bauerMuirR a r 1 * (piSqDivSixPosAccelCF k).dens n *
          (piSqDivSixPosAccelCF (k + 1)).dens n := mul_pos (mul_pos hR1_pos hq0) hq1
      rw [hnum, abs_of_pos hden_pos]
      have hlb : bauerMuirR a r 1 * ((n : ℝ) + 1) * (n.factorial : ℝ) ^ 4 ≤
          bauerMuirR a r 1 * (piSqDivSixPosAccelCF k).dens n *
            (piSqDivSixPosAccelCF (k + 1)).dens n := by
        have hmul := mul_le_mul (piSqDivSixPosAccelCF_dens_ge_sq_factorial k n)
          (piSqDivSixPosAccelCF_succ_dens_ge k n) (by positivity) hq0.le
        have hscale := mul_le_mul_of_nonneg_left hmul hR1_pos.le
        linarith [show bauerMuirR a r 1 * ((n.factorial : ℝ) ^ 2 *
            (((n : ℝ) + 1) * (n.factorial : ℝ) ^ 2)) =
            bauerMuirR a r 1 * ((n : ℝ) + 1) * (n.factorial : ℝ) ^ 4 by ring,
          show bauerMuirR a r 1 * ((piSqDivSixPosAccelCF k).dens n *
            (piSqDivSixPosAccelCF (k + 1)).dens n) =
            bauerMuirR a r 1 * (piSqDivSixPosAccelCF k).dens n *
              (piSqDivSixPosAccelCF (k + 1)).dens n by ring]
      have hf4 : (n.factorial : ℝ) ^ 4 ≠ 0 :=
        pow_ne_zero 4 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      refine (div_le_div_of_nonneg_left (by positivity)
        (mul_pos (mul_pos hR1_pos (by positivity)) (by positivity)) hlb).trans_eq ?_
      field_simp [hR1_pos.ne', hf4]

/-- Base continued fraction `[[0, 2n^2 - 2n + 1], [1, -n^4]]` converging to $\pi^2 / 6$ ($k = 0$).
-/
theorem convergesTo_piSqDivSixPosAccelCF_zero :
    ConvergesTo (polyCF (0 : ℝ) (2 * X ^ 2 - 2 * X + 1) 1 (-X ^ 4)) (Real.pi ^ 2 / 6) := by
  have h := convergesTo_piSqDivSixPosAccelCF 0
  rw [piSqDivSixPosAccelCF_def, sum_Icc_one_zero, mul_zero,
    show (((0 : ℕ) : ℝ) ^ 2 + ((0 : ℕ) : ℝ) + 1) = 1 by norm_num, map_one, pow_zero] at h
  exact h

/-- First accelerated continued fraction `[[2, 2n^2 - 2n + 3], [-1, -n^4]]` for $\pi^2 / 6$
($k = 1$). -/
theorem convergesTo_piSqDivSixPosAccelCF_one :
    ConvergesTo (polyCF (2 : ℝ) (2 * X ^ 2 - 2 * X + 3) (-1) (-X ^ 4)) (Real.pi ^ 2 / 6) := by
  have h := convergesTo_piSqDivSixPosAccelCF 1
  rw [piSqDivSixPosAccelCF_def,
    show (((1 : ℕ) : ℝ) ^ 2 + ((1 : ℕ) : ℝ) + 1) = 3 by norm_num, map_ofNat] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2 <;> norm_num

/-- Second accelerated continued fraction `[[3/2, 2n^2 - 2n + 7], [1, -n^4]]` for $\pi^2 / 6$
($k = 2$). -/
theorem convergesTo_piSqDivSixPosAccelCF_two :
    ConvergesTo (polyCF (3 / 2 : ℝ) (2 * X ^ 2 - 2 * X + 7) 1 (-X ^ 4)) (Real.pi ^ 2 / 6) := by
  have h := convergesTo_piSqDivSixPosAccelCF 2
  rw [piSqDivSixPosAccelCF_def,
    show (((2 : ℕ) : ℝ) ^ 2 + ((2 : ℕ) : ℝ) + 1) = 7 by norm_num, map_ofNat] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2 <;> norm_num

/-- Third accelerated continued fraction `[[31/18, 2n^2 - 2n + 13], [-1, -n^4]]` for $\pi^2 / 6$
($k = 3$). -/
theorem convergesTo_piSqDivSixPosAccelCF_three :
    ConvergesTo (polyCF (31 / 18 : ℝ) (2 * X ^ 2 - 2 * X + 13) (-1) (-X ^ 4))
      (Real.pi ^ 2 / 6) := by
  have h := convergesTo_piSqDivSixPosAccelCF 3
  rw [piSqDivSixPosAccelCF_def,
    show (((3 : ℕ) : ℝ) ^ 2 + ((3 : ℕ) : ℝ) + 1) = 13 by norm_num, map_ofNat] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2 <;> norm_num

/-- Fourth accelerated continued fraction `[[115/72, 2n^2 - 2n + 21], [1, -n^4]]` for $\pi^2 / 6$
($k = 4$). -/
theorem convergesTo_piSqDivSixPosAccelCF_four :
    ConvergesTo (polyCF (115 / 72 : ℝ) (2 * X ^ 2 - 2 * X + 21) 1 (-X ^ 4))
      (Real.pi ^ 2 / 6) := by
  have h := convergesTo_piSqDivSixPosAccelCF 4
  rw [piSqDivSixPosAccelCF_def,
    show (((4 : ℕ) : ℝ) ^ 2 + ((4 : ℕ) : ℝ) + 1) = 21 by norm_num, map_ofNat] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2 <;> norm_num

/-- Fifth accelerated continued fraction `[[3019/1800, 2n^2 - 2n + 31], [-1, -n^4]]` for
$\pi^2 / 6$ ($k = 5$). -/
theorem convergesTo_piSqDivSixPosAccelCF_five :
    ConvergesTo (polyCF (3019 / 1800 : ℝ) (2 * X ^ 2 - 2 * X + 31) (-1) (-X ^ 4))
      (Real.pi ^ 2 / 6) := by
  have h := convergesTo_piSqDivSixPosAccelCF 5
  rw [piSqDivSixPosAccelCF_def,
    show (((5 : ℕ) : ℝ) ^ 2 + ((5 : ℕ) : ℝ) + 1) = 31 by norm_num, map_ofNat] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2 <;> norm_num

/-- Sixth accelerated continued fraction `[[973/600, 2n^2 - 2n + 43], [1, -n^4]]` for $\pi^2 / 6$
($k = 6$). -/
theorem convergesTo_piSqDivSixPosAccelCF_six :
    ConvergesTo (polyCF (973 / 600 : ℝ) (2 * X ^ 2 - 2 * X + 43) 1 (-X ^ 4))
      (Real.pi ^ 2 / 6) := by
  have h := convergesTo_piSqDivSixPosAccelCF 6
  rw [piSqDivSixPosAccelCF_def,
    show (((6 : ℕ) : ℝ) ^ 2 + ((6 : ℕ) : ℝ) + 1) = 43 by norm_num, map_ofNat] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2 <;> norm_num

/-! ### 3. Accelerated Continued Fractions for $\pi^2 / 6$ (Alternating Series) -/

/-- The $k$-th Bauer–Muir accelerated continued fraction
$[[\sum_{1 \le j \le k} 1 / j^2,\, (2k + 1)(2n - 1)],\, [2,\, n^4]]$ for $\pi^2 / 6$. -/
noncomputable def piSqDivSixAltAccelCF (k : ℕ) : GenContFract ℝ :=
  polyCF (∑ j ∈ Finset.Icc 1 k, 1 / (j : ℝ) ^ 2)
    (C (2 * (k : ℝ) + 1) * (2 * X - 1)) 2 (X ^ 4)

/-- Definitional unfolding of `piSqDivSixAltAccelCF`. -/
theorem piSqDivSixAltAccelCF_def (k : ℕ) :
    piSqDivSixAltAccelCF k =
      polyCF (∑ j ∈ Finset.Icc 1 k, 1 / (j : ℝ) ^ 2)
        (C (2 * (k : ℝ) + 1) * (2 * X - 1)) 2 (X ^ 4) := by rfl

/-- `piSqDivSixAltAccelCF k` has polynomial bidegree at most `(1, 4)` (and hence `(2, 4)`). -/
theorem hasBidegreeAtMost_piSqDivSixAltAccelCF (k : ℕ) :
    HasBidegreeAtMost (piSqDivSixAltAccelCF k) 1 4 := by
  rw [piSqDivSixAltAccelCF_def]
  refine hasBidegreeAtMost_polyCF _ _ ?_ (by compute_degree!)
  exact natDegree_mul_le.trans (by simp only [natDegree_C, zero_add]; compute_degree!)

/-- Every denominator continuant of `piSqDivSixAltAccelCF k` is strictly positive. -/
theorem piSqDivSixAltAccelCF_dens_pos (k n : ℕ) : 0 < (piSqDivSixAltAccelCF k).dens n := by
  rw [piSqDivSixAltAccelCF_def]
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [polyCF_def, seqCF_def, cohenCF_dens_zero]; exact zero_lt_one
    · rw [polyCF_dens_one]
      simp only [eval_mul, eval_C, eval_sub, eval_ofNat, eval_X, eval_one]
      have hk : 0 < 2 * (k : ℝ) + 1 := by positivity
      linarith
    · rw [polyCF_dens_add_two]
      have h1 := ih (m + 1) (by omega)
      have h0 := ih m (by omega)
      have hm2 : 0 < 2 * ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
      simp only [eval_mul, eval_C, eval_sub, eval_ofNat, eval_X, eval_one, eval_pow]
      positivity

/-- One step of Bauer–Muir acceleration with $r(n) = (n - (k + 1))^2 + (k + 1)^2$ transforms the
coefficient sequences of `piSqDivSixAltAccelCF k` into `piSqDivSixAltAccelCF (k + 1)` with
constant $d(n) = 4(k + 1)^4$. -/
theorem bauerMuirCF_piSqDivSixAltAccelCF (k : ℕ) :
    bauerMuirCF
      (fun n : ℕ ↦ if n = 0 then ∑ j ∈ Finset.Icc 1 k, 1 / (j : ℝ) ^ 2
        else (2 * (k : ℝ) + 1) * (2 * (n : ℝ) - 1))
      (fun n : ℕ ↦ if n = 0 then (2 : ℝ) else (n : ℝ) ^ 4)
      (fun n : ℕ ↦ ((n : ℝ) - ((k : ℝ) + 1)) ^ 2 + ((k : ℝ) + 1) ^ 2) =
    piSqDivSixAltAccelCF (k + 1) := by
  let m : ℝ := (k : ℝ) + 1
  let a : ℕ → ℝ := fun n ↦
    if n = 0 then ∑ j ∈ Finset.Icc 1 k, 1 / (j : ℝ) ^ 2
    else (2 * (k : ℝ) + 1) * (2 * (n : ℝ) - 1)
  let b : ℕ → ℝ := fun n ↦ if n = 0 then (2 : ℝ) else (n : ℝ) ^ 4
  let r : ℕ → ℝ := fun n ↦ ((n : ℝ) - m) ^ 2 + m ^ 2
  have hm : m ≠ 0 := by dsimp [m]; positivity
  have hR1 : bauerMuirR a r 1 = 2 * m ^ 2 := by
    simp only [bauerMuirR_def, a, r, m, one_ne_zero, ↓reduceIte, Nat.cast_one]; ring
  have hc_ne : 4 * m ^ 4 ≠ 0 := by dsimp [m]; positivity
  have hd : ∀ n ≥ 1, bauerMuirD a b r n = 4 * m ^ 4 := fun n hn ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [bauerMuirD_def, bauerMuirR_def, a, b, r, m, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte]
    push_cast; ring
  rw [piSqDivSixAltAccelCF_def]
  refine bauerMuirCF_eq_polyCF_of_const_d hc_ne hd ?_ ?_ (fun j ↦ ?_) ?_ (fun j ↦ ?_)
  · rw [hR1, sum_Icc_one_succ]
    simp only [a, b, ↓reduceIte]
    have hm' : ((k + 1 : ℕ) : ℝ) = m := by dsimp [m]; push_cast; rfl
    rw [hm']; field_simp [hm]
  · rw [hR1]
    simp only [bauerMuirR_def, a, b, r, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte,
      Nat.cast_one, Nat.cast_ofNat, eval_mul, eval_C, eval_sub, eval_ofNat, eval_X, eval_one]
    have hk_eq : (k : ℝ) = m - 1 := by dsimp [m]; ring
    have hk1_eq : ((k + 1 : ℕ) : ℝ) = m := by dsimp [m]; push_cast; rfl
    rw [hk1_eq, hk_eq]; field_simp [hm]; ring
  · simp only [bauerMuirR_def, a, r, m, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ↓reduceIte, eval_mul, eval_C, eval_sub, eval_ofNat, eval_X, eval_one]
    push_cast; ring
  · rw [hR1]
    simp only [b, ↓reduceIte]
    field_simp [hm]; ring
  · simp [b]

/-- For every $k \in \mathbb{N}$, `piSqDivSixAltAccelCF k` converges to $\pi^2 / 6$. -/
theorem convergesTo_piSqDivSixAltAccelCF (k : ℕ) :
    ConvergesTo (piSqDivSixAltAccelCF k) (Real.pi ^ 2 / 6) := by
  induction k with
  | zero =>
    have h := convergesTo_intro_zeta_two
    rw [cohenZeta_two] at h
    rw [piSqDivSixAltAccelCF_def, sum_Icc_one_zero,
      show (2 * ((0 : ℕ) : ℝ) + 1) = 1 by norm_num, map_one, one_mul]
    exact h
  | succ k ih =>
    let m : ℝ := (k : ℝ) + 1
    let a : ℕ → ℝ := fun n ↦
      if n = 0 then ∑ j ∈ Finset.Icc 1 k, 1 / (j : ℝ) ^ 2
      else (2 * (k : ℝ) + 1) * (2 * (n : ℝ) - 1)
    let b : ℕ → ℝ := fun n ↦ if n = 0 then (2 : ℝ) else (n : ℝ) ^ 4
    let r : ℕ → ℝ := fun n ↦ ((n : ℝ) - m) ^ 2 + m ^ 2
    have hcf : cohenCF a b = piSqDivSixAltAccelCF k := by
      rw [piSqDivSixAltAccelCF_def, polyCF_def, seqCF_def]
      exact cohenCF_congr (fun n ↦ by rcases n with _ | _ <;> simp [a])
        (fun n ↦ by rcases n with _ | _ <;> simp [b])
    have hm_pos : 0 < m := by dsimp [m]; positivity
    have hR1 : bauerMuirR a r 1 ≠ 0 := by
      have hval : bauerMuirR a r 1 = 2 * m ^ 2 := by
        simp only [bauerMuirR_def, a, r, m, one_ne_zero, ↓reduceIte, Nat.cast_one]; ring
      rw [hval]; positivity
    have hd : ∀ n ≥ 1, bauerMuirD a b r n ≠ 0 := fun n hn ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hval : bauerMuirD a b r (j + 1) = 4 * m ^ 4 := by
        simp only [bauerMuirD_def, bauerMuirR_def, a, b, r, m, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte]
        push_cast; ring
      rw [hval]; positivity
    rw [← bauerMuirCF_piSqDivSixAltAccelCF k]
    refine (hcf.symm ▸ ih).bauerMuirCF_of_nonneg hR1 hd
      (Eventually.of_forall fun n ↦ ⟨by rw [hcf]; exact piSqDivSixAltAccelCF_dens_pos k n, ?_⟩)
    positivity

/-- Base continued fraction `[[0, 2n - 1], [2, n^4]]` converging to $\pi^2 / 6$ ($k = 0$). -/
theorem convergesTo_piSqDivSixAltAccelCF_zero :
    ConvergesTo (polyCF (0 : ℝ) (2 * X - 1) 2 (X ^ 4)) (Real.pi ^ 2 / 6) := by
  have h := convergesTo_piSqDivSixAltAccelCF 0
  rw [piSqDivSixAltAccelCF_def, sum_Icc_one_zero,
    show (2 * ((0 : ℕ) : ℝ) + 1) = 1 by norm_num, map_one, one_mul] at h
  exact h

/-- First accelerated continued fraction `[[1, 6n - 3], [2, n^4]]` for $\pi^2 / 6$ ($k = 1$). -/
theorem convergesTo_piSqDivSixAltAccelCF_one :
    ConvergesTo (polyCF (1 : ℝ) (6 * X - 3) 2 (X ^ 4)) (Real.pi ^ 2 / 6) := by
  have h := convergesTo_piSqDivSixAltAccelCF 1
  rw [piSqDivSixAltAccelCF_def, show (2 * ((1 : ℕ) : ℝ) + 1) = 3 by norm_num, map_ofNat] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2
  · norm_num
  · ring

/-- Second accelerated continued fraction `[[5/4, 10n - 5], [2, n^4]]` for $\pi^2 / 6$ ($k = 2$). -/
theorem convergesTo_piSqDivSixAltAccelCF_two :
    ConvergesTo (polyCF (5 / 4 : ℝ) (10 * X - 5) 2 (X ^ 4)) (Real.pi ^ 2 / 6) := by
  have h := convergesTo_piSqDivSixAltAccelCF 2
  rw [piSqDivSixAltAccelCF_def, show (2 * ((2 : ℕ) : ℝ) + 1) = 5 by norm_num, map_ofNat] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2
  · norm_num
  · ring

/-- Third accelerated continued fraction `[[49/36, 14n - 7], [2, n^4]]` for $\pi^2 / 6$ ($k = 3$).
-/
theorem convergesTo_piSqDivSixAltAccelCF_three :
    ConvergesTo (polyCF (49 / 36 : ℝ) (14 * X - 7) 2 (X ^ 4)) (Real.pi ^ 2 / 6) := by
  have h := convergesTo_piSqDivSixAltAccelCF 3
  rw [piSqDivSixAltAccelCF_def, show (2 * ((3 : ℕ) : ℝ) + 1) = 7 by norm_num, map_ofNat] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2
  · norm_num
  · ring

/-- Fourth accelerated continued fraction `[[205/144, 18n - 9], [2, n^4]]` for $\pi^2 / 6$
($k = 4$). -/
theorem convergesTo_piSqDivSixAltAccelCF_four :
    ConvergesTo (polyCF (205 / 144 : ℝ) (18 * X - 9) 2 (X ^ 4)) (Real.pi ^ 2 / 6) := by
  have h := convergesTo_piSqDivSixAltAccelCF 4
  rw [piSqDivSixAltAccelCF_def, show (2 * ((4 : ℕ) : ℝ) + 1) = 9 by norm_num, map_ofNat] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2
  · norm_num
  · ring

/-- Fifth accelerated continued fraction `[[5269/3600, 22n - 11], [2, n^4]]` for $\pi^2 / 6$
($k = 5$). -/
theorem convergesTo_piSqDivSixAltAccelCF_five :
    ConvergesTo (polyCF (5269 / 3600 : ℝ) (22 * X - 11) 2 (X ^ 4)) (Real.pi ^ 2 / 6) := by
  have h := convergesTo_piSqDivSixAltAccelCF 5
  rw [piSqDivSixAltAccelCF_def, show (2 * ((5 : ℕ) : ℝ) + 1) = 11 by norm_num, map_ofNat] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2
  · norm_num
  · ring

/-! ### 4. Accelerated Continued Fractions for $\zeta(3)$ -/

/-- The $k$-th Bauer–Muir accelerated continued fraction
$[[\sum_{1 \le j \le k} 1 / j^3,\, (2n - 1)(n^2 - n + 2k^2 + 2k + 1)],\, [1,\, -n^6]]$
for $\zeta(3)$. -/
noncomputable def zetaThreeAccelCF (k : ℕ) : GenContFract ℝ :=
  polyCF (∑ j ∈ Finset.Icc 1 k, 1 / (j : ℝ) ^ 3)
    ((2 * X - 1) * (X ^ 2 - X + C (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1))) 1 (-X ^ 6)

/-- Definitional unfolding of `zetaThreeAccelCF`. -/
theorem zetaThreeAccelCF_def (k : ℕ) :
    zetaThreeAccelCF k =
      polyCF (∑ j ∈ Finset.Icc 1 k, 1 / (j : ℝ) ^ 3)
        ((2 * X - 1) * (X ^ 2 - X + C (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1))) 1 (-X ^ 6) := by rfl

/-- `zetaThreeAccelCF k` has polynomial bidegree at most `(3, 6)`. -/
theorem hasBidegreeAtMost_zetaThreeAccelCF (k : ℕ) :
    HasBidegreeAtMost (zetaThreeAccelCF k) 3 6 := by
  rw [zetaThreeAccelCF_def]
  refine hasBidegreeAtMost_polyCF _ _ ?_ (by rw [natDegree_neg]; compute_degree!)
  have h1 : (2 * X - 1 : Polynomial ℝ).natDegree ≤ 1 := by compute_degree!
  have h2 : (X ^ 2 - X + C (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1)).natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le (by compute_degree!)
      ((natDegree_C _).le.trans (Nat.zero_le _)))
  exact natDegree_mul_le.trans (by omega)

private lemma zetaThreeAccelCF_dens_step (k : ℕ) :
    ∀ j : ℕ, 0 < (zetaThreeAccelCF k).dens j ∧
      ((j : ℝ) + 1) ^ 3 * (zetaThreeAccelCF k).dens j ≤ (zetaThreeAccelCF k).dens (j + 1) := by
  refine dens_ratio_lower_bound
    (α := fun j ↦ (2 * ((j + 2 : ℕ) : ℝ) - 1) *
      (((j + 2 : ℕ) : ℝ) ^ 2 - ((j + 2 : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1)))
    (β := fun j ↦ ((j + 1 : ℕ) : ℝ) ^ 6)
    (by rw [zetaThreeAccelCF_def, polyCF_def, seqCF_def, cohenCF_dens_zero])
    (fun j ↦ by positivity)
    (by
      rw [zetaThreeAccelCF_def, polyCF_dens_one]
      simp only [eval_mul, eval_sub, eval_add, eval_ofNat, eval_X, eval_one, eval_pow, eval_C]
      push_cast; nlinarith [sq_nonneg (k : ℝ), Nat.cast_nonneg (α := ℝ) k])
    (fun j ↦ by
      rw [zetaThreeAccelCF_def, polyCF_dens_add_two]
      simp only [eval_mul, eval_sub, eval_add, eval_ofNat, eval_X, eval_one, eval_pow, eval_C,
        eval_neg]
      ring)
    (fun j ↦ ⟨?_, ?_⟩)
  · push_cast
    have hk : 0 ≤ 2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) := by positivity
    have hid : (2 * ((j : ℝ) + 2) - 1) * (((j : ℝ) + 2) ^ 2 - ((j : ℝ) + 2) + 1) =
        ((j : ℝ) + 2) ^ 3 + ((j : ℝ) + 1) ^ 3 := by ring
    nlinarith [Nat.cast_nonneg (α := ℝ) j, mul_nonneg (by positivity : 0 ≤ 2 * (j : ℝ) + 3) hk,
      pow_nonneg (by positivity : 0 ≤ (j : ℝ) + 1) 3]
  · push_cast
    have hk : 0 ≤ (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ)) * (2 * (j : ℝ) + 3) := by positivity
    have hid : (2 * ((j : ℝ) + 2) - 1) *
          (((j : ℝ) + 2) ^ 2 - ((j : ℝ) + 2) + (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1)) -
        ((j : ℝ) + 1 + 1) ^ 3 =
        ((j : ℝ) + 1) ^ 3 + (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ)) * (2 * (j : ℝ) + 3) := by ring
    rw [hid]
    nlinarith [mul_nonneg hk (pow_nonneg (by positivity : 0 ≤ (j : ℝ) + 1) 3)]

/-- Every denominator continuant of `zetaThreeAccelCF k` is strictly positive. -/
theorem zetaThreeAccelCF_dens_pos (k n : ℕ) : 0 < (zetaThreeAccelCF k).dens n :=
  (zetaThreeAccelCF_dens_step k n).1

private lemma zetaThreeAccelCF_dens_ge_cube_factorial (k n : ℕ) :
    (n.factorial : ℝ) ^ 3 ≤ (zetaThreeAccelCF k).dens n := by
  have hprod : (∏ j ∈ Finset.range n, ((j : ℝ) + 1) ^ 3) = (n.factorial : ℝ) ^ 3 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
  rw [← hprod]
  exact dens_prod_lower_bound
    (by rw [zetaThreeAccelCF_def, polyCF_def, seqCF_def, cohenCF_dens_zero])
    (fun j ↦ by positivity) (fun j ↦ (zetaThreeAccelCF_dens_step k j).2) n

private lemma zetaThreeAccelCF_succ_dens_ge (k n : ℕ) :
    ((n : ℝ) + 1) * (n.factorial : ℝ) ^ 3 ≤ (zetaThreeAccelCF (k + 1)).dens n := by
  have hstep : ∀ j : ℕ, 0 < (zetaThreeAccelCF (k + 1)).dens j ∧
      (((j : ℝ) + 1) ^ 2 * ((j : ℝ) + 2)) * (zetaThreeAccelCF (k + 1)).dens j ≤
        (zetaThreeAccelCF (k + 1)).dens (j + 1) := by
    refine dens_ratio_lower_bound
      (α := fun j ↦ (2 * ((j + 2 : ℕ) : ℝ) - 1) *
        (((j + 2 : ℕ) : ℝ) ^ 2 - ((j + 2 : ℕ) : ℝ) +
          (2 * ((k + 1 : ℕ) : ℝ) ^ 2 + 2 * ((k + 1 : ℕ) : ℝ) + 1)))
      (β := fun j ↦ ((j + 1 : ℕ) : ℝ) ^ 6)
      (by rw [zetaThreeAccelCF_def, polyCF_def, seqCF_def, cohenCF_dens_zero])
      (fun j ↦ by positivity)
      (by
        rw [zetaThreeAccelCF_def, polyCF_dens_one]
        simp only [eval_mul, eval_sub, eval_add, eval_ofNat, eval_X, eval_one, eval_pow, eval_C]
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k])
      (fun j ↦ by
        rw [zetaThreeAccelCF_def, polyCF_dens_add_two]
        simp only [eval_mul, eval_sub, eval_add, eval_ofNat, eval_X, eval_one, eval_pow, eval_C,
          eval_neg]
        ring)
      (fun j ↦ ?_)
    push_cast
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
    have hk_ge : 5 ≤ 2 * ((k : ℝ) + 1) ^ 2 + 2 * ((k : ℝ) + 1) + 1 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have hα_ge : (2 * ((j : ℝ) + 2) - 1) * (((j : ℝ) + 2) ^ 2 - ((j : ℝ) + 2) + 5) ≤
        (2 * ((j : ℝ) + 2) - 1) *
          (((j : ℝ) + 2) ^ 2 - ((j : ℝ) + 2) +
            (2 * ((k : ℝ) + 1) ^ 2 + 2 * ((k : ℝ) + 1) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have hgap : (j : ℝ) ^ 3 + 2 * (j : ℝ) ^ 2 + 7 * (j : ℝ) + 9 ≤
        (2 * ((j : ℝ) + 2) - 1) *
          (((j : ℝ) + 2) ^ 2 - ((j : ℝ) + 2) +
            (2 * ((k : ℝ) + 1) ^ 2 + 2 * ((k : ℝ) + 1) + 1)) -
          (((j : ℝ) + 1 + 1) ^ 2 * ((j : ℝ) + 1 + 2)) := by
      have hid : (2 * ((j : ℝ) + 2) - 1) * (((j : ℝ) + 2) ^ 2 - ((j : ℝ) + 2) + 5) -
          (((j : ℝ) + 1 + 1) ^ 2 * ((j : ℝ) + 1 + 2)) =
          (j : ℝ) ^ 3 + 2 * (j : ℝ) ^ 2 + 7 * (j : ℝ) + 9 := by ring
      linarith
    refine ⟨by linarith [pow_nonneg hj 3, sq_nonneg (j : ℝ)], ?_⟩
    have hmul := mul_le_mul_of_nonneg_right hgap
      (by positivity : 0 ≤ ((j : ℝ) + 1) ^ 2 * ((j : ℝ) + 2))
    have hid2 : ((j : ℝ) ^ 3 + 2 * (j : ℝ) ^ 2 + 7 * (j : ℝ) + 9) *
          (((j : ℝ) + 1) ^ 2 * ((j : ℝ) + 2)) - ((j : ℝ) + 1) ^ 6 =
        ((j : ℝ) + 1) ^ 2 * (5 * (j : ℝ) ^ 2 + 19 * (j : ℝ) + 17) := by ring
    have hrem_pos : 0 ≤ ((j : ℝ) + 1) ^ 2 * (5 * (j : ℝ) ^ 2 + 19 * (j : ℝ) + 17) := by
      positivity
    linarith
  have hprod : (∏ j ∈ Finset.range n, (((j : ℝ) + 1) ^ 2 * ((j : ℝ) + 2))) =
      ((n : ℝ) + 1) * (n.factorial : ℝ) ^ 3 := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ]; push_cast; ring
  rw [← hprod]
  exact dens_prod_lower_bound
    (by rw [zetaThreeAccelCF_def, polyCF_def, seqCF_def, cohenCF_dens_zero])
    (fun j ↦ by positivity) (fun j ↦ (hstep j).2) n

/-- One step of Bauer–Muir acceleration with
$r(n) = -n^3 + 2(k + 1)n^2 - 2(k + 1)^2 n + (k + 1)^3$ transforms the coefficient sequences of
`zetaThreeAccelCF k` into `zetaThreeAccelCF (k + 1)` with constant $d(n) = (k + 1)^6$. -/
theorem bauerMuirCF_zetaThreeAccelCF (k : ℕ) :
    bauerMuirCF
      (fun n : ℕ ↦ if n = 0 then ∑ j ∈ Finset.Icc 1 k, 1 / (j : ℝ) ^ 3
        else (2 * (n : ℝ) - 1) *
          ((n : ℝ) ^ 2 - (n : ℝ) + (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1)))
      (fun n : ℕ ↦ if n = 0 then (1 : ℝ) else -(n : ℝ) ^ 6)
      (fun n : ℕ ↦
        -(n : ℝ) ^ 3 + 2 * ((k : ℝ) + 1) * (n : ℝ) ^ 2 -
          2 * ((k : ℝ) + 1) ^ 2 * (n : ℝ) + ((k : ℝ) + 1) ^ 3) =
    zetaThreeAccelCF (k + 1) := by
  let m : ℝ := (k : ℝ) + 1
  let a : ℕ → ℝ := fun n ↦
    if n = 0 then ∑ j ∈ Finset.Icc 1 k, 1 / (j : ℝ) ^ 3
    else (2 * (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) + (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1))
  let b : ℕ → ℝ := fun n ↦ if n = 0 then (1 : ℝ) else -(n : ℝ) ^ 6
  let r : ℕ → ℝ := fun n ↦ -(n : ℝ) ^ 3 + 2 * m * (n : ℝ) ^ 2 - 2 * m ^ 2 * (n : ℝ) + m ^ 3
  have hm : m ≠ 0 := by dsimp [m]; positivity
  have hR1 : bauerMuirR a r 1 = m ^ 3 := by
    simp only [bauerMuirR_def, a, r, m, one_ne_zero, ↓reduceIte, Nat.cast_one]; ring
  have hc_ne : m ^ 6 ≠ 0 := pow_ne_zero 6 hm
  have hd : ∀ n ≥ 1, bauerMuirD a b r n = m ^ 6 := fun n hn ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [bauerMuirD_def, bauerMuirR_def, a, b, r, m, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte]
    push_cast; ring
  rw [zetaThreeAccelCF_def]
  refine bauerMuirCF_eq_polyCF_of_const_d hc_ne hd ?_ ?_ (fun j ↦ ?_) ?_ (fun j ↦ ?_)
  · rw [hR1, sum_Icc_one_succ]
    simp only [a, b, ↓reduceIte]
    dsimp [m]; push_cast; rfl
  · rw [hR1]
    simp only [bauerMuirR_def, a, b, r, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte,
      Nat.cast_one, Nat.cast_ofNat, eval_mul, eval_sub, eval_add, eval_ofNat, eval_X, eval_one,
      eval_pow, eval_C]
    have hk_eq : (k : ℝ) = m - 1 := by dsimp [m]; ring
    have hk1_eq : ((k + 1 : ℕ) : ℝ) = m := by dsimp [m]; push_cast; rfl
    rw [hk1_eq, hk_eq]; field_simp [hm]; ring
  · simp only [bauerMuirR_def, a, r, m, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
      ↓reduceIte, eval_mul, eval_sub, eval_add, eval_ofNat, eval_X, eval_one, eval_pow, eval_C]
    push_cast; ring
  · rw [hR1]
    simp only [b, ↓reduceIte]
    field_simp [hm]
  · simp [b]

/-- For every $k \in \mathbb{N}$, `zetaThreeAccelCF k` converges to $\zeta(3)$ (`cohenZeta 3`). -/
theorem convergesTo_zetaThreeAccelCF (k : ℕ) :
    ConvergesTo (zetaThreeAccelCF k) (cohenZeta 3) := by
  induction k with
  | zero =>
    have htriv := convergesTo_trivial_cohenZeta (by omega : 2 ≤ 3)
    have hA : (X ^ 3 + (X - 1) ^ 3 : Polynomial ℝ) =
        (2 * X - 1) * (X ^ 2 - X + C (2 * ((0 : ℕ) : ℝ) ^ 2 + 2 * ((0 : ℕ) : ℝ) + 1)) := by
      rw [show (2 * ((0 : ℕ) : ℝ) ^ 2 + 2 * ((0 : ℕ) : ℝ) + 1) = 1 by norm_num, map_one]; ring
    rw [zetaThreeAccelCF_def, sum_Icc_one_zero, ← hA]
    exact htriv
  | succ k ih =>
    let m : ℝ := (k : ℝ) + 1
    let a : ℕ → ℝ := fun n ↦
      if n = 0 then ∑ j ∈ Finset.Icc 1 k, 1 / (j : ℝ) ^ 3
      else (2 * (n : ℝ) - 1) * ((n : ℝ) ^ 2 - (n : ℝ) + (2 * (k : ℝ) ^ 2 + 2 * (k : ℝ) + 1))
    let b : ℕ → ℝ := fun n ↦ if n = 0 then (1 : ℝ) else -(n : ℝ) ^ 6
    let r : ℕ → ℝ := fun n ↦ -(n : ℝ) ^ 3 + 2 * m * (n : ℝ) ^ 2 - 2 * m ^ 2 * (n : ℝ) + m ^ 3
    have hcf : cohenCF a b = zetaThreeAccelCF k := by
      rw [zetaThreeAccelCF_def, polyCF_def, seqCF_def]
      exact cohenCF_congr (fun n ↦ by rcases n with _ | _ <;> simp [a])
        (fun n ↦ by rcases n with _ | _ <;> simp [b])
    have hm_pos : 0 < m := by dsimp [m]; positivity
    have hR1_eq : bauerMuirR a r 1 = m ^ 3 := by
      simp only [bauerMuirR_def, a, r, m, one_ne_zero, ↓reduceIte, Nat.cast_one]; ring
    have hR1_pos : 0 < bauerMuirR a r 1 := by rw [hR1_eq]; positivity
    have hd : ∀ n ≥ 1, bauerMuirD a b r n ≠ 0 := fun n hn ↦ by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have hval : bauerMuirD a b r (j + 1) = m ^ 6 := by
        simp only [bauerMuirD_def, bauerMuirR_def, a, b, r, m, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, ↓reduceIte]
        push_cast; ring
      rw [hval]; positivity
    have hb_prod : ∀ n : ℕ, (∏ i ∈ Finset.range (n + 1), b i) =
        (-1 : ℝ) ^ n * (n.factorial : ℝ) ^ 6 := fun n ↦ by
      induction n with
      | zero => simp [b]
      | succ n ihn =>
        rw [Finset.prod_range_succ, ihn, Nat.factorial_succ]
        simp only [b, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, pow_succ]
        push_cast; ring
    have hBM := bauerMuirCF_zetaThreeAccelCF k
    change bauerMuirCF a b r = zetaThreeAccelCF (k + 1) at hBM
    rw [← hBM]
    refine (convergesTo_bauerMuirCF_iff_of_det_tendsto_zero hR1_pos.ne' hd ?_ ?_).mpr
      (hcf.symm ▸ ih)
    · exact Eventually.of_forall fun n ↦
        ⟨by rw [hcf]; exact (zetaThreeAccelCF_dens_pos k n).ne',
         by rw [hBM]; exact (zetaThreeAccelCF_dens_pos (k + 1) n).ne'⟩
    · refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (tendsto_const_div_nat_succ (1 / bauerMuirR a r 1)))
      rw [sub_zero, Real.norm_eq_abs, hcf, hBM, hb_prod n, abs_div]
      have hnum : |(-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (n.factorial : ℝ) ^ 6)| =
          (n.factorial : ℝ) ^ 6 := by
        simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      have hq0 := zetaThreeAccelCF_dens_pos k n
      have hq1 := zetaThreeAccelCF_dens_pos (k + 1) n
      have hden_pos : 0 < bauerMuirR a r 1 * (zetaThreeAccelCF k).dens n *
          (zetaThreeAccelCF (k + 1)).dens n := mul_pos (mul_pos hR1_pos hq0) hq1
      rw [hnum, abs_of_pos hden_pos]
      have hlb : bauerMuirR a r 1 * ((n : ℝ) + 1) * (n.factorial : ℝ) ^ 6 ≤
          bauerMuirR a r 1 * (zetaThreeAccelCF k).dens n *
            (zetaThreeAccelCF (k + 1)).dens n := by
        have hmul := mul_le_mul (zetaThreeAccelCF_dens_ge_cube_factorial k n)
          (zetaThreeAccelCF_succ_dens_ge k n) (by positivity) hq0.le
        have hscale := mul_le_mul_of_nonneg_left hmul hR1_pos.le
        linarith [show bauerMuirR a r 1 * ((n.factorial : ℝ) ^ 3 *
            (((n : ℝ) + 1) * (n.factorial : ℝ) ^ 3)) =
            bauerMuirR a r 1 * ((n : ℝ) + 1) * (n.factorial : ℝ) ^ 6 by ring,
          show bauerMuirR a r 1 * ((zetaThreeAccelCF k).dens n *
            (zetaThreeAccelCF (k + 1)).dens n) =
            bauerMuirR a r 1 * (zetaThreeAccelCF k).dens n *
              (zetaThreeAccelCF (k + 1)).dens n by ring]
      have hf6 : (n.factorial : ℝ) ^ 6 ≠ 0 :=
        pow_ne_zero 6 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
      refine (div_le_div_of_nonneg_left (by positivity)
        (mul_pos (mul_pos hR1_pos (by positivity)) (by positivity)) hlb).trans_eq ?_
      field_simp [hR1_pos.ne', hf6]

/-- Base continued fraction `[[0, (2n - 1)(n^2 - n + 1)], [1, -n^6]]` converging to $\zeta(3)$
($k = 0$). -/
theorem convergesTo_zetaThreeAccelCF_zero :
    ConvergesTo (polyCF (0 : ℝ) ((2 * X - 1) * (X ^ 2 - X + 1)) 1 (-X ^ 6)) (cohenZeta 3) := by
  have h := convergesTo_zetaThreeAccelCF 0
  rw [zetaThreeAccelCF_def, sum_Icc_one_zero,
    show (2 * ((0 : ℕ) : ℝ) ^ 2 + 2 * ((0 : ℕ) : ℝ) + 1) = 1 by norm_num, map_one] at h
  exact h

/-- First accelerated continued fraction `[[1, (2n - 1)(n^2 - n + 5)], [1, -n^6]]` for $\zeta(3)$
($k = 1$). -/
theorem convergesTo_zetaThreeAccelCF_one :
    ConvergesTo (polyCF (1 : ℝ) ((2 * X - 1) * (X ^ 2 - X + 5)) 1 (-X ^ 6)) (cohenZeta 3) := by
  have h := convergesTo_zetaThreeAccelCF 1
  rw [zetaThreeAccelCF_def,
    show (2 * ((1 : ℕ) : ℝ) ^ 2 + 2 * ((1 : ℕ) : ℝ) + 1) = 5 by norm_num, map_ofNat] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2; norm_num

/-- Second accelerated continued fraction `[[9/8, (2n - 1)(n^2 - n + 13)], [1, -n^6]]` for
$\zeta(3)$ ($k = 2$). -/
theorem convergesTo_zetaThreeAccelCF_two :
    ConvergesTo (polyCF (9 / 8 : ℝ) ((2 * X - 1) * (X ^ 2 - X + 13)) 1 (-X ^ 6))
      (cohenZeta 3) := by
  have h := convergesTo_zetaThreeAccelCF 2
  rw [zetaThreeAccelCF_def,
    show (2 * ((2 : ℕ) : ℝ) ^ 2 + 2 * ((2 : ℕ) : ℝ) + 1) = 13 by norm_num, map_ofNat] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2; norm_num

/-- Third accelerated continued fraction `[[251/216, (2n - 1)(n^2 - n + 25)], [1, -n^6]]` for
$\zeta(3)$ ($k = 3$). -/
theorem convergesTo_zetaThreeAccelCF_three :
    ConvergesTo (polyCF (251 / 216 : ℝ) ((2 * X - 1) * (X ^ 2 - X + 25)) 1 (-X ^ 6))
      (cohenZeta 3) := by
  have h := convergesTo_zetaThreeAccelCF 3
  rw [zetaThreeAccelCF_def,
    show (2 * ((3 : ℕ) : ℝ) ^ 2 + 2 * ((3 : ℕ) : ℝ) + 1) = 25 by norm_num, map_ofNat] at h
  simp only [sum_Icc_one_succ, sum_Icc_one_zero] at h
  convert h using 2; norm_num

end Papers.arxiv_2212_01095
