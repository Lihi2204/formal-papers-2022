module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Athreya, Nitya Gadhiwala, Ritvik R.
   Radhakrishnan, "Elliptic Harnack Inequality for ${\mathbb{Z}}^d$", arXiv:2201.11947 (v3),
   https://arxiv.org/abs/2201.11947, DOI: https://doi.org/10.2140/involve.2022.15.687. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomWalk.LatticeWalk.LocalCLT
public import Papers.arxiv_2201_11947.Defs

/-!
# Local Central Limit Theorem and Gaussian Lower Bound on $\mathbb{Z}^d$

This module establishes the bipartite parity vanishing, local central limit theorem, near-diagonal
estimates, and two-step Gaussian lower bound for the simple symmetric random walk on
$\mathbb{Z}^d$ (`Fin d → ℤ`) for all dimensions $d \ge 1$:
1. **Parity vanishing and local central limit theorem**: odd-parity vanishing
   `srwProb_eq_zero_of_not_even`, the Euclidean-norm local CLT `exists_pos_srwProb_local_clt`,
   the one-dimensional $\ell^1$ coincidence `exists_pos_srwProb_one_local_clt_intL1Dist`, and the
   anisotropy refutation `not_exists_srwProb_local_clt_intL1Dist` for $d \ge 2$.
2. **Near-diagonal bounds**: uniform polynomial upper bound `exists_srwProb_nearDiag_upper` and
   diffusive two-step lower bound `exists_srwProb_nearDiag_lower`.
3. **Parity-sliced ball volume and Gaussian lower bound**: parity-sliced ball cardinality bound
   `card_latticeBall_sub_one_le_two_mul_card_filter_even` and two-step Gaussian lower bound
   `exists_srwProb_gaussian_lower` via parity-coherent ball chaining.

## Main declarations

- `Papers.«arxiv-2201.11947».srwProb_eq_zero_of_not_even`,
  `Papers.«arxiv-2201.11947».exists_pos_srwProb_local_clt`,
  `Papers.«arxiv-2201.11947».exists_pos_srwProb_one_local_clt_intL1Dist`,
  `Papers.«arxiv-2201.11947».not_exists_srwProb_local_clt_intL1Dist`
- `Papers.«arxiv-2201.11947».exists_srwProb_nearDiag_upper`,
  `Papers.«arxiv-2201.11947».exists_srwProb_nearDiag_lower`
- `Papers.«arxiv-2201.11947».card_latticeBall_sub_one_le_two_mul_card_filter_even`,
  `Papers.«arxiv-2201.11947».srwProb_add_eq_sum_latticeBall`,
  `Papers.«arxiv-2201.11947».exists_srwProb_gaussian_lower`

## Source correspondence

- `arXiv:2201.11947v3` (`arxiv_submissionv3.tex`): Proposition 2.1(a)
  (`\label{p:gb}`, `\label{eq:lhkb}`), Section 3.1 (`\label{thm:lclt_lawler}`), and Section 3.2
  (`\label{p:lclt}`, `\label{eq:ulclt}`, `\label{eq:llclt}`). In the proof of `\label{p:gb}`(a)
  Case 3 (lines 515–555), chaining across parity-filtered intermediate balls
  (`card_latticeBall_sub_one_le_two_mul_card_filter_even`) forces matching parity at each step
  and uses the upper bound on $m$ from `\label{eq:cm}` to conclude `\label{eq:lhkb}`.

See `README.md` (`## Formalization Notes`) for details on Theorem 3.1 (Equation (3.1)) and its
Euclidean-norm repair.
-/

public section
noncomputable section
namespace Papers.arxiv_2201_11947

open Combinatorics.Grid Filter Function MeasureTheory PaperLib.ProbabilityTheory ProbabilityTheory
  Set TauCeti.Probability
open scoped ENNReal Finset

/-! ### 1. Bipartite Parity and Local Central Limit Theorem (`\label{thm:lclt_lawler}`) -/

section LocalCLT

/-- Bipartite parity vanishing: for $d \ge 1$, if $n + d(x, y)$ is not even, then
`srwProb d n x y = 0`. -/
theorem srwProb_eq_zero_of_not_even {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (x y : Fin d → ℤ)
    (h : ¬ Even (n + intL1Dist x y)) : srwProb d n x y = 0 := by
  have : NeZero d := ⟨by omega⟩
  rw [srwProb_eq_latticeWalk_pow]
  exact latticeWalk_pow_real_singleton_eq_zero_of_not_even d n x y h

/-- **Local central limit theorem for `srwProb`**: for every dimension $d \ge 1$, there exist
constants $A, B, C > 0$ such that for all $n \ge 1$ and $x, y \in \mathbb{Z}^d$ with
$n + d(x, y)$ even, $p_n(x, y)$ is within $C n^{-d/2 - 1}$ of
$A n^{-d/2} \exp(-B \|y - x\|_2^2 / n)$. -/
theorem exists_pos_srwProb_local_clt {d : ℕ} (hd : 1 ≤ d) :
    ∃ A > 0, ∃ B > 0, ∃ C > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ x y : Fin d → ℤ,
      Even (n + intL1Dist x y) →
      |srwProb d n x y - A / (n : ℝ) ^ ((d : ℝ) / 2) *
          Real.exp (-B * latticeNormSq (y - x) / (n : ℝ))| ≤
        C / (n : ℝ) ^ ((d : ℝ) / 2 + 1) := by
  have : NeZero d := ⟨by omega⟩
  simpa only [srwProb_eq_latticeWalk_pow] using exists_pos_latticeWalk_local_clt d

/-- One-dimensional $\ell^1$ local central limit theorem: on $\mathbb{Z}^1$, $d(x, y)^2$ coincides
with $\|y - x\|_2^2$, so the $\ell^1$-squared local CLT holds literally for $d = 1$. -/
theorem exists_pos_srwProb_one_local_clt_intL1Dist :
    ∃ A > 0, ∃ B > 0, ∃ C > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ x y : Fin 1 → ℤ,
      Even (n + intL1Dist x y) →
      |srwProb 1 n x y - A / (n : ℝ) ^ ((1 : ℝ) / 2) *
          Real.exp (-B * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ))| ≤
        C / (n : ℝ) ^ ((1 : ℝ) / 2 + 1) := by
  obtain ⟨A, hA, B, hB, C, hC, hbound⟩ := exists_pos_srwProb_local_clt (le_refl 1)
  refine ⟨A, hA, B, hB, C, hC, fun {n} hn x y heven ↦ ?_⟩
  have hsq : (intL1Dist x y : ℝ) ^ 2 = latticeNormSq (y - x) := by
    rw [intL1Dist_comm, intL1Dist_def, intL1Norm_def, latticeNormSq_def, Fin.sum_univ_one,
      Fin.sum_univ_one, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  rw [hsq]; simpa only [Nat.cast_one] using hbound hn x y heven

/-- **Anisotropy refutation of the $\ell^1$-squared local CLT for $d \ge 2$**: in dimensions
$d \ge 2$, no positive constants $A, B, C > 0$ can satisfy an $O(n^{-d/2 - 1})$ local central
limit theorem with $d(x, y)^2$ in place of $\|y - x\|_2^2$. -/
theorem not_exists_srwProb_local_clt_intL1Dist {d : ℕ} (hd : 2 ≤ d) :
    ¬ ∃ A > 0, ∃ B > 0, ∃ C > 0, ∀ ⦃n : ℕ⦄, 1 ≤ n → ∀ x y : Fin d → ℤ,
      Even (n + intL1Dist x y) →
      |srwProb d n x y - A / (n : ℝ) ^ ((d : ℝ) / 2) *
          Real.exp (-B * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ))| ≤
        C / (n : ℝ) ^ ((d : ℝ) / 2 + 1) := by
  have : NeZero d := ⟨by omega⟩
  simpa only [srwProb_eq_latticeWalk_pow] using not_exists_latticeWalk_local_clt_intL1Dist hd

end LocalCLT

/-! ### 2. Near-Diagonal Bounds (`\label{p:lclt}`, `\label{eq:ulclt}`, `\label{eq:llclt}`) -/

section NearDiagonal

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma latticeNormSq_sub_le_sq_intL1Dist {d : ℕ} (x y : Fin d → ℤ) :
    latticeNormSq (y - x) ≤ (intL1Dist x y : ℝ) ^ 2 := by
  rw [intL1Dist_comm, intL1Dist_def, intL1Norm_def, Nat.cast_sum, latticeNormSq_def]
  have hterm (j : Fin d) : ((y - x) j : ℝ) ^ 2 = (((y - x) j).natAbs : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
  simp_rw [hterm]
  exact sum_sq_le_sq_sum_of_nonneg Finset.univ fun _ _ ↦ Nat.cast_nonneg _

/-- **Near-diagonal polynomial upper bound**: for every $d \ge 1$, there exists $N_1 > 0$ such that
$p_n(x, y) \le N_1 (\max\{n, 1\})^{-d/2}$ for all $x, y \in \mathbb{Z}^d$ and $n \in \mathbb{N}$. -/
theorem exists_srwProb_nearDiag_upper {d : ℕ} (hd : 1 ≤ d) :
    ∃ N₁ > 0, ∀ (x y : Fin d → ℤ) (n : ℕ),
      srwProb d n x y ≤ N₁ / ((max n 1 : ℕ) : ℝ) ^ ((d : ℝ) / 2) := by
  obtain ⟨A, hA, B, hB, C, hC, hlclt⟩ := exists_pos_srwProb_local_clt hd
  refine ⟨max 1 (A + C), by positivity, fun x y n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.zero_max, Nat.cast_one, Real.one_rpow, div_one]
    exact (srwProb_le_one d 0 x y).trans (le_max_left _ _)
  · have hmax : max n 1 = n := max_eq_left hn
    rw [hmax]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hrpow_pos : 0 < (n : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
    by_cases heven : Even (n + intL1Dist x y)
    · have hb := (abs_sub_le_iff.mp (hlclt hn x y heven)).1
      have hexp_le : Real.exp (-B * latticeNormSq (y - x) / (n : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
          (by nlinarith [latticeNormSq_nonneg (y - x)]) hn_pos.le)
      have hmain : A / (n : ℝ) ^ ((d : ℝ) / 2) *
          Real.exp (-B * latticeNormSq (y - x) / (n : ℝ)) ≤ A / (n : ℝ) ^ ((d : ℝ) / 2) :=
        mul_le_of_le_one_right (by positivity) hexp_le
      have herr : C / (n : ℝ) ^ ((d : ℝ) / 2 + 1) ≤ C / (n : ℝ) ^ ((d : ℝ) / 2) :=
        div_le_div_of_nonneg_left hC.le hrpow_pos
          (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn) (by linarith))
      calc srwProb d n x y
          ≤ (A + C) / (n : ℝ) ^ ((d : ℝ) / 2) := by
            linarith [show A / (n : ℝ) ^ ((d : ℝ) / 2) + C / (n : ℝ) ^ ((d : ℝ) / 2) =
              (A + C) / (n : ℝ) ^ ((d : ℝ) / 2) by ring]
        _ ≤ max 1 (A + C) / (n : ℝ) ^ ((d : ℝ) / 2) :=
            div_le_div_of_nonneg_right (le_max_right _ _) hrpow_pos.le
    · rw [srwProb_eq_zero_of_not_even hd n x y heven]; positivity

/-- **Near-diagonal two-step lower bound**: for every $d \ge 1$, there exist $N_2 > 0$ and
$L \in (0, 1)$ such that $N_2 n^{-d/2} \le p_n(x, y) + p_{n+1}(x, y)$ whenever
$L^{-2} \max\{1, d(x, y)^2\} \le n$. -/
theorem exists_srwProb_nearDiag_lower {d : ℕ} (hd : 1 ≤ d) :
    ∃ N₂ > 0, ∃ L ∈ Set.Ioo (0 : ℝ) 1, ∀ (x y : Fin d → ℤ) ⦃n : ℕ⦄,
      1 / L ^ 2 * max 1 ((intL1Dist x y : ℝ) ^ 2) ≤ (n : ℝ) →
      N₂ / (n : ℝ) ^ ((d : ℝ) / 2) ≤ srwProb d n x y + srwProb d (n + 1) x y := by
  obtain ⟨A, hA, B, hB, C, hC, hlclt⟩ := exists_pos_srwProb_local_clt hd
  let c₁ : ℝ := A / (2 : ℝ) ^ ((d : ℝ) / 2)
  have hc₁_pos : 0 < c₁ := by positivity
  let L : ℝ := min (1 / 2) (min (Real.sqrt (1 / (2 * B))) (Real.sqrt (c₁ / (4 * C))))
  have hL_pos : 0 < L := lt_min (by norm_num)
    (lt_min (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_pos.mpr (by positivity)))
  have hL_lt1 : L < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hL_sq_B : B * L ^ 2 ≤ 1 / 2 := by
    have hsq : L ^ 2 ≤ 1 / (2 * B) :=
      (pow_le_pow_left₀ hL_pos.le ((min_le_right _ _).trans (min_le_left _ _)) 2).trans_eq
        (Real.sq_sqrt (by positivity))
    exact (mul_le_mul_of_nonneg_left hsq hB.le).trans_eq (by field_simp)
  have hL_sq_C : C * L ^ 2 ≤ c₁ / 4 := by
    have hsq : L ^ 2 ≤ c₁ / (4 * C) :=
      (pow_le_pow_left₀ hL_pos.le ((min_le_right _ _).trans (min_le_right _ _)) 2).trans_eq
        (Real.sq_sqrt (by positivity))
    exact (mul_le_mul_of_nonneg_left hsq hC.le).trans_eq (by field_simp)
  refine ⟨c₁ / 4, by positivity, L, ⟨hL_pos, hL_lt1⟩, fun x y n hn_ge ↦ ?_⟩
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
  have hn_gt1 : 1 < (n : ℝ) :=
    calc (1 : ℝ) < 1 / L ^ 2 := (lt_div_iff₀ hL2_pos).mpr (by nlinarith)
      _ ≤ 1 / L ^ 2 * max 1 ((intL1Dist x y : ℝ) ^ 2) :=
          le_mul_of_one_le_right (by positivity) (le_max_left _ _)
      _ ≤ (n : ℝ) := hn_ge
  have hn1 : 1 ≤ n := by exact_mod_cast hn_gt1.le
  have hn_pos : (0 : ℝ) < n := by linarith
  have hinv_n : 1 / (n : ℝ) ≤ L ^ 2 := by
    have h1 : 1 / L ^ 2 ≤ (n : ℝ) :=
      (le_mul_of_one_le_right (by positivity) (le_max_left _ _)).trans hn_ge
    rw [div_le_iff₀ hn_pos]; linarith [(div_le_iff₀ hL2_pos).mp h1, mul_comm (n : ℝ) (L ^ 2)]
  have hdist_n : (intL1Dist x y : ℝ) ^ 2 / (n : ℝ) ≤ L ^ 2 := by
    have h1 : 1 / L ^ 2 * (intL1Dist x y : ℝ) ^ 2 ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)).trans hn_ge
    rw [one_div_mul_eq_div, div_le_iff₀ hL2_pos] at h1
    rwa [div_le_iff₀ hn_pos, mul_comm]
  classical
  obtain ⟨m, hm_even, hm_le_sum, hnm, hm2n⟩ : ∃ m : ℕ, Even (m + intL1Dist x y) ∧
      srwProb d m x y ≤ srwProb d n x y + srwProb d (n + 1) x y ∧ n ≤ m ∧ m ≤ 2 * n := by
    by_cases he : Even (n + intL1Dist x y)
    · exact ⟨n, he, by linarith [srwProb_nonneg d (n + 1) x y], le_rfl, by omega⟩
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
      exact ⟨n + 1, ⟨k + 1, by omega⟩, by linarith [srwProb_nonneg d n x y], by omega, by omega⟩
  have hm1 : 1 ≤ m := hn1.trans hnm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hnm_r : (n : ℝ) ≤ m := Nat.cast_le.mpr hnm
  have hrpow_n : 0 < (n : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  have hrpow_m : 0 < (m : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hm_pos _
  have hrpow_le : (m : ℝ) ^ ((d : ℝ) / 2) ≤ (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) ^ ((d : ℝ) / 2) :=
    (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast hm2n) (by positivity)).trans_eq
      (Real.mul_rpow zero_le_two hn_pos.le)
  have hA_ge : c₁ / (n : ℝ) ^ ((d : ℝ) / 2) ≤ A / (m : ℝ) ^ ((d : ℝ) / 2) := by
    rw [show c₁ / (n : ℝ) ^ ((d : ℝ) / 2) =
        A / ((2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) ^ ((d : ℝ) / 2)) by dsimp [c₁]; ring]
    exact div_le_div_of_nonneg_left hA.le hrpow_m hrpow_le
  have hexp_ge : 1 / 2 ≤ Real.exp (-B * latticeNormSq (y - x) / (m : ℝ)) := by
    have harg : B * latticeNormSq (y - x) / (m : ℝ) ≤ 1 / 2 :=
      calc B * latticeNormSq (y - x) / (m : ℝ)
          ≤ B * ((intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_left
              (div_le_div₀ (sq_nonneg _) (latticeNormSq_sub_le_sq_intL1Dist x y) hn_pos hnm_r) hB.le
        _ ≤ B * L ^ 2 := mul_le_mul_of_nonneg_left hdist_n hB.le
        _ ≤ 1 / 2 := hL_sq_B
    have h1 := Real.add_one_le_exp (-B * latticeNormSq (y - x) / (m : ℝ))
    rw [neg_mul, neg_div] at h1 ⊢; linarith
  have herr_le : C / (m : ℝ) ^ ((d : ℝ) / 2 + 1) ≤ (c₁ / 4) / (n : ℝ) ^ ((d : ℝ) / 2) := by
    have hle1 : C / (m : ℝ) ^ ((d : ℝ) / 2 + 1) ≤ C / (n : ℝ) ^ ((d : ℝ) / 2 + 1) :=
      div_le_div_of_nonneg_left hC.le (Real.rpow_pos_of_pos hn_pos _)
        (Real.rpow_le_rpow hn_pos.le hnm_r (by positivity))
    have heq : C / (n : ℝ) ^ ((d : ℝ) / 2 + 1) =
        (C * (1 / (n : ℝ))) / (n : ℝ) ^ ((d : ℝ) / 2) := by
      rw [Real.rpow_add hn_pos, Real.rpow_one]; field_simp [hrpow_n.ne']
    exact hle1.trans (heq.trans_le (div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hinv_n hC.le).trans hL_sq_C) hrpow_n.le))
  have hl := (abs_sub_le_iff.mp (hlclt hm1 x y hm_even)).2
  have hmain : (c₁ / 2) / (n : ℝ) ^ ((d : ℝ) / 2) ≤
      A / (m : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-B * latticeNormSq (y - x) / (m : ℝ)) := by
    rw [show (c₁ / 2) / (n : ℝ) ^ ((d : ℝ) / 2) = (c₁ / (n : ℝ) ^ ((d : ℝ) / 2)) * (1 / 2) by ring]
    exact mul_le_mul hA_ge hexp_ge (by norm_num) (by positivity)
  have hstep : (c₁ / 4) / (n : ℝ) ^ ((d : ℝ) / 2) ≤ srwProb d m x y := by
    linarith [show (c₁ / 2) / (n : ℝ) ^ ((d : ℝ) / 2) - (c₁ / 4) / (n : ℝ) ^ ((d : ℝ) / 2) =
      (c₁ / 4) / (n : ℝ) ^ ((d : ℝ) / 2) by ring]
  exact hstep.trans hm_le_sum

end NearDiagonal

/-! ### 3. Parity-Sliced Ball Volume and Gaussian Lower Bound (`\label{p:gb}`(a)) -/

section GaussianLower

private lemma two_dvd_natAbs_sub_self (a : ℤ) : (2 : ℤ) ∣ (a.natAbs : ℤ) - a := by
  rcases Int.eq_nat_or_neg a with ⟨m, rfl | rfl⟩
  · simp
  · exact ⟨(m : ℤ), by simp only [Int.natAbs_neg, Int.natAbs_natCast]; ring⟩

private lemma two_dvd_intL1Norm_sub_sum {d : ℕ} (z : Fin d → ℤ) :
    (2 : ℤ) ∣ (intL1Norm z : ℤ) - ∑ j : Fin d, z j := by
  rw [intL1Norm_def, Nat.cast_sum, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun j _ ↦ two_dvd_natAbs_sub_self (z j)

private lemma even_intL1Dist_add_iff {d : ℕ} (x y : Fin d → ℤ) (k : ℕ) :
    Even (intL1Dist x y + k) ↔ (2 : ℤ) ∣ (∑ j : Fin d, (x j - y j)) + (k : ℤ) := by
  rw [even_iff_two_dvd, ← Int.natCast_dvd_natCast, Nat.cast_add, intL1Dist_def]
  have hdvd := two_dvd_intL1Norm_sub_sum (x - y)
  simp only [Pi.sub_apply] at hdvd
  constructor <;> intro h
  · have hsub := dvd_sub h hdvd
    rwa [show (intL1Norm (x - y) : ℤ) + (k : ℤ) -
      ((intL1Norm (x - y) : ℤ) - ∑ j : Fin d, (x j - y j)) =
      (∑ j : Fin d, (x j - y j)) + (k : ℤ) by ring] at hsub
  · have hadd := dvd_add h hdvd
    rwa [show (∑ j : Fin d, (x j - y j)) + (k : ℤ) +
      ((intL1Norm (x - y) : ℤ) - ∑ j : Fin d, (x j - y j)) =
      (intL1Norm (x - y) : ℤ) + (k : ℤ) by ring] at hadd

private lemma even_step_of_even_parity {d : ℕ} {o w v : Fin d → ℤ} {p s : ℕ}
    (hw : Even (intL1Dist o w + p)) (hv : Even (intL1Dist o v + (p + s))) :
    Even (s + intL1Dist w v) := by
  rw [add_comm, even_intL1Dist_add_iff]
  rw [even_intL1Dist_add_iff] at hw hv
  rw [Nat.cast_add] at hv
  have hdiff := dvd_sub hv hw
  have hrew : ((∑ j : Fin d, (o j - v j)) + ((p : ℤ) + (s : ℤ))) -
      ((∑ j : Fin d, (o j - w j)) + (p : ℤ)) = (∑ j : Fin d, (w j - v j)) + (s : ℤ) := by
    have hsum : (∑ j : Fin d, (o j - v j)) - (∑ j : Fin d, (o j - w j)) =
        ∑ j : Fin d, (w j - v j) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  rwa [hrew] at hdiff

/-- **Parity-sliced lattice ball volume inequality**: for $d \ge 1$, any center $x_0$, reference
point $o$, parity offset $k$, and real radius $r$, at least half of $B(x_0, r - 1)$ embeds into the
subset of $B(x_0, r)$ where $d(o, w) + k$ is even. -/
theorem card_latticeBall_sub_one_le_two_mul_card_filter_even {d : ℕ} (hd : 1 ≤ d)
    (x₀ o : Fin d → ℤ) (k : ℕ) (r : ℝ) :
    #(latticeBall x₀ (r - 1)) ≤
      2 * #{w ∈ latticeBall x₀ r | Even (intL1Dist o w + k)} := by
  classical
  let S := latticeBall x₀ (r - 1)
  let T := {w ∈ latticeBall x₀ r | Even (intL1Dist o w + k)}
  have hpart := Finset.card_filter_add_card_filter_not (s := S) (fun w ↦ Even (intL1Dist o w + k))
  have heven_sub : {w ∈ S | Even (intL1Dist o w + k)} ⊆ T := fun w hw ↦ by
    rw [Finset.mem_filter] at hw ⊢; exact ⟨latticeBall_mono x₀ (by linarith) hw.1, hw.2⟩
  let e₀ : Fin d → ℤ := latticeSignedBasis d (⟨0, by omega⟩, true)
  let emb : (Fin d → ℤ) ↪ (Fin d → ℤ) := ⟨fun w ↦ w + e₀, fun _ _ h ↦ add_right_cancel h⟩
  have hodd_sub : ({w ∈ S | ¬ Even (intL1Dist o w + k)}).map emb ⊆ T := by
    intro u hu
    rcases Finset.mem_map.mp hu with ⟨w, hw, rfl⟩
    rw [Finset.mem_filter] at hw ⊢
    have hadj : (SimpleGraph.latticeGraph d).Adj w (w + e₀) := ⟨(⟨0, by omega⟩, true), rfl⟩
    have hstep1 : intL1Dist (w + e₀) w = 1 := by
      rw [← SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one,
        ← latticeGraph_eq_intLatticeGraph]
      exact hadj.symm
    have hball : w + e₀ ∈ latticeBall x₀ r := by
      rw [mem_latticeBall] at hw ⊢
      have htri : (intL1Dist (w + e₀) x₀ : ℝ) ≤ 1 + (intL1Dist w x₀ : ℝ) := by
        exact_mod_cast (intL1Dist_triangle (w + e₀) w x₀).trans (by rw [hstep1])
      linarith [hw.1]
    have hpar : Even (intL1Dist o (w + e₀) + k) := by
      rw [even_intL1Dist_add_iff] at hw ⊢
      have hsum_e : ∑ j : Fin d, e₀ j = 1 := by simp [e₀]
      have hrew : (∑ j : Fin d, (o j - (w + e₀) j)) + (k : ℤ) =
          ((∑ j : Fin d, (o j - w j)) + (k : ℤ)) - 1 := by
        simp_rw [Pi.add_apply, show ∀ j, o j - (w j + e₀ j) = (o j - w j) - e₀ j from
          fun _ ↦ by ring, Finset.sum_sub_distrib, hsum_e]; ring
      rw [hrew]; omega
    exact ⟨hball, hpar⟩
  have hc1 : #{w ∈ S | Even (intL1Dist o w + k)} ≤ #T := Finset.card_le_card heven_sub
  have hc2 : #{w ∈ S | ¬ Even (intL1Dist o w + k)} ≤ #T :=
    (Finset.card_map emb).symm ▸ Finset.card_le_card hodd_sub
  change #S ≤ 2 * #T; omega

/-- Finite-support Chapman–Kolmogorov decomposition of $p_{m+n}(x, y)$ over $B(x, m)$. -/
theorem srwProb_add_eq_sum_latticeBall (d m n : ℕ) (x y : Fin d → ℤ) :
    srwProb d (m + n) x y = ∑ z ∈ latticeBall x (m : ℝ), srwProb d m x z * srwProb d n z y := by
  rw [srwProb_add_eq_tsum]; refine tsum_eq_sum fun z hz ↦ ?_
  rw [mem_latticeBall, not_le, intL1Dist_comm] at hz
  rw [srwProb_eq_zero_of_lt_intL1Dist (Nat.cast_lt.mp hz), zero_mul]

private lemma sum_le_srwProb_add (d m n : ℕ) (x y : Fin d → ℤ) (S : Finset (Fin d → ℤ)) :
    ∑ z ∈ S, srwProb d m x z * srwProb d n z y ≤ srwProb d (m + n) x y := by
  classical
  rw [srwProb_add_eq_sum_latticeBall]
  have hsplit : ∑ z ∈ S, srwProb d m x z * srwProb d n z y =
      ∑ z ∈ S ∩ latticeBall x (m : ℝ), srwProb d m x z * srwProb d n z y :=
    (Finset.sum_subset Finset.inter_subset_left fun z hzS hzI ↦ by
      have hzB : z ∉ latticeBall x (m : ℝ) := fun hb ↦ hzI (Finset.mem_inter.mpr ⟨hzS, hb⟩)
      rw [mem_latticeBall, not_le, intL1Dist_comm] at hzB
      rw [srwProb_eq_zero_of_lt_intL1Dist (Nat.cast_lt.mp hzB), zero_mul]).symm
  rw [hsplit]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
    fun _ _ _ ↦ mul_nonneg (srwProb_nonneg _ _ _ _) (srwProb_nonneg _ _ _ _)

private lemma rpow_sq_half_nat (d : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    (r ^ 2) ^ ((d : ℝ) / 2) = r ^ d := by
  rw [← Real.rpow_two, ← Real.rpow_mul hr, show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring,
    Real.rpow_natCast]

private lemma card_parityBall_ge {d : ℕ} (hd : 1 ≤ d) (z₀ o : Fin d → ℤ) (p : ℕ)
    {r : ℕ} (hr : 2 ≤ r) :
    (1 / 2) * (2 * (d : ℝ)) ^ (-(d : ℤ)) * (r : ℝ) ^ d ≤
      (#{w ∈ latticeBall z₀ (r : ℝ) | Even (intL1Dist o w + p)} : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hr_ge2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hpar : (#(latticeBall z₀ ((r : ℝ) - 1)) : ℝ) ≤
      2 * (#{w ∈ latticeBall z₀ (r : ℝ) | Even (intL1Dist o w + p)} : ℝ) := by
    exact_mod_cast card_latticeBall_sub_one_le_two_mul_card_filter_even hd z₀ o p (r : ℝ)
  have hvol := card_latticeBall_ge hd z₀ (by linarith : (1 : ℝ) ≤ (r : ℝ) - 1)
  have hpow : ((r : ℝ) / 2) ^ d ≤ ((r : ℝ) - 1) ^ d :=
    pow_le_pow_left₀ (by positivity) (by linarith) d
  have halg : (2 * (d : ℝ)) ^ (-(d : ℤ)) * (r : ℝ) ^ d =
      (d : ℝ) ^ (-(d : ℤ)) * ((r : ℝ) / 2) ^ d := by
    rw [zpow_neg, zpow_natCast, zpow_neg, zpow_natCast, mul_pow, div_pow]; field_simp
  linarith [halg.trans_le ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans hvol)]

private lemma exists_chain_params {d : ℕ} (x y : Fin d → ℤ) {n : ℕ} (hun : intL1Dist x y ≤ n)
    {L : ℝ} (hL_pos : 0 < L) (hlin : (256 / L ^ 2) * (intL1Dist x y : ℝ) < (n : ℝ))
    (hdiff : (n : ℝ) < 1 / L ^ 2 * (intL1Dist x y : ℝ) ^ 2) :
    ∃ n' m : ℕ, Even (intL1Dist x y + n') ∧
      srwProb d n' x y ≤ srwProb d n x y + srwProb d (n + 1) x y ∧
      n ≤ n' ∧ n' ≤ 2 * n ∧ 17 ≤ m ∧ 4 * m ≤ intL1Dist x y ∧ 4 * m ≤ n' ∧
      32 * (intL1Dist x y : ℝ) ^ 2 / (L ^ 2 * (n' : ℝ)) ≤ (m : ℝ) ∧
      (m : ℝ) ≤ 64 * (intL1Dist x y : ℝ) ^ 2 / (L ^ 2 * (n' : ℝ)) := by
  let u := intL1Dist x y
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
  have hu_pos_r : (0 : ℝ) < u := by
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have : (n : ℝ) < 0 := by simpa [u, h0] using hdiff
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hu_ne)
  have hn1 : 1 ≤ n := by have : 1 ≤ u := Nat.pos_of_ne_zero (by exact_mod_cast hu_pos_r.ne'); omega
  obtain ⟨n', hn'_even, hn'_le_sum, hnn', hn'2n⟩ : ∃ n' : ℕ, Even (u + n') ∧
      srwProb d n' x y ≤ srwProb d n x y + srwProb d (n + 1) x y ∧ n ≤ n' ∧ n' ≤ 2 * n := by
    by_cases he : Even (n + u)
    · exact ⟨n, by rwa [add_comm], by linarith [srwProb_nonneg d (n + 1) x y], le_rfl, by omega⟩
    · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp he
      exact ⟨n + 1, ⟨k + 1, by omega⟩, by linarith [srwProb_nonneg d n x y], by omega, by omega⟩
  have hn'_pos : (0 : ℝ) < n' := Nat.cast_pos.mpr (by omega)
  have hnn'_r : (n : ℝ) ≤ n' := Nat.cast_le.mpr hnn'
  have hn'2n_r : (n' : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hn'2n
  let X : ℝ := 32 * (u : ℝ) ^ 2 / (L ^ 2 * (n' : ℝ))
  have hX_gt16 : 16 < X := by
    dsimp only [X]; rw [lt_div_iff₀ (by positivity)]
    have hLn : L ^ 2 * (n : ℝ) < (u : ℝ) ^ 2 := by
      have := mul_lt_mul_of_pos_left hdiff hL2_pos
      rwa [← mul_assoc, mul_one_div_cancel hL2_pos.ne', one_mul] at this
    nlinarith
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = ⌈X⌉₊ := ⟨⌈X⌉₊, rfl⟩
  have hX_le_m : X ≤ (m : ℝ) := hm_def ▸ Nat.le_ceil X
  have hm_lt_2X : (m : ℝ) < 2 * X := by
    have hlt : (m : ℝ) < X + 1 := hm_def ▸ Nat.ceil_lt_add_one (by positivity : 0 ≤ X)
    linarith
  have hm_ge17 : 17 ≤ m := by
    have hm16 : 16 < m := by exact_mod_cast hX_gt16.trans_le hX_le_m
    omega
  have h4m_lt_u : 4 * (m : ℝ) < (u : ℝ) := by
    have hLn' : 256 * (u : ℝ) < L ^ 2 * (n' : ℝ) := by
      have h2 := mul_lt_mul_of_pos_left (hlin.trans_le hnn'_r) hL2_pos
      rwa [← mul_assoc, mul_div_cancel₀ _ hL2_pos.ne'] at h2
    have h2X : 2 * X < (u : ℝ) / 4 := by
      dsimp only [X]
      rw [show 2 * (32 * (u : ℝ) ^ 2 / (L ^ 2 * (n' : ℝ))) =
          64 * (u : ℝ) ^ 2 / (L ^ 2 * (n' : ℝ)) by ring,
        div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have h4m_le_u : 4 * m ≤ u := by
    have : ((4 * m : ℕ) : ℝ) < (u : ℝ) := by push_cast; exact h4m_lt_u
    exact (Nat.cast_lt.mp this).le
  refine ⟨n', m, hn'_even, hn'_le_sum, hnn', hn'2n, hm_ge17, h4m_le_u,
    h4m_le_u.trans (hun.trans hnn'), hX_le_m, ?_⟩
  exact hm_lt_2X.le.trans_eq (by dsimp [X]; ring)

private lemma srwProb_add_ge_card_mul {d m n : ℕ} {x y : Fin d → ℤ} {S : Finset (Fin d → ℤ)}
    {a b : ℝ} (hb : 0 ≤ b) (ha_le : ∀ w ∈ S, a ≤ srwProb d m x w)
    (hb_le : ∀ w ∈ S, b ≤ srwProb d n w y) :
    (#S : ℝ) * a * b ≤ srwProb d (m + n) x y := by
  have hsum : ∑ _w ∈ S, a * b ≤ ∑ w ∈ S, srwProb d m x w * srwProb d n w y :=
    Finset.sum_le_sum fun w hw ↦ mul_le_mul (ha_le w hw) (hb_le w hw) hb (srwProb_nonneg d m x w)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc] at hsum
  exact hsum.trans (sum_le_srwProb_add d m n x y S)

private lemma exists_chain_skeleton {d : ℕ} (hd : 1 ≤ d) {N₂ L : ℝ} (hN₂ : 0 < N₂)
    (hL_pos : 0 < L)
    (hnear : ∀ (x y : Fin d → ℤ) ⦃n : ℕ⦄,
      1 / L ^ 2 * max 1 ((intL1Dist x y : ℝ) ^ 2) ≤ (n : ℝ) →
      N₂ / (n : ℝ) ^ ((d : ℝ) / 2) ≤ srwProb d n x y + srwProb d (n + 1) x y)
    (x y : Fin d → ℤ) {n' m : ℕ} (hm17 : 17 ≤ m) (h4mu : 4 * m ≤ intL1Dist x y)
    (h4mn' : 4 * m ≤ n') (hm_lb : 32 * (intL1Dist x y : ℝ) ^ 2 / (L ^ 2 * (n' : ℝ)) ≤ (m : ℝ))
    (hm_ub : (m : ℝ) ≤ 64 * (intL1Dist x y : ℝ) ^ 2 / (L ^ 2 * (n' : ℝ))) :
    let cstep : ℝ := N₂ * (L ^ 2 / 512) ^ ((d : ℝ) / 2)
    ∃ (r : ℕ) (z : Fin (m + 1) → Fin d → ℤ) (s : Fin m → ℕ),
      4 ≤ r ∧ z 0 = x ∧ z (Fin.last m) = y ∧ ∑ i, s i = n' ∧ (∀ i, 0 < s i) ∧
      (∀ (i : Fin m) {w v : Fin d → ℤ}, w ∈ latticeBall (z i.castSucc) (r : ℝ) →
        v ∈ latticeBall (z i.succ) (r : ℝ) → Even (s i + intL1Dist w v) →
        N₂ / (s i : ℝ) ^ ((d : ℝ) / 2) ≤ srwProb d (s i) w v ∧
          cstep / (r : ℝ) ^ d ≤ srwProb d (s i) w v) := by
  intro cstep
  let u := intL1Dist x y
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
  have hm1 : 1 ≤ m := by omega
  have hm_pos_r : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn'_pos : (0 : ℝ) < n' := Nat.cast_pos.mpr (by omega)
  have hu_pos_r : (0 : ℝ) < u := Nat.cast_pos.mpr (by omega)
  obtain ⟨r, hr_def⟩ : ∃ r : ℕ, r = u / m := ⟨u / m, rfl⟩
  have hr_ge4 : 4 ≤ r := hr_def ▸ (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hr_pos_r : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hr_le_um : (r : ℝ) ≤ (u : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos_r, hr_def]; exact_mod_cast Nat.div_mul_le_self u m
  have hum_le_2r : (u : ℝ) / (2 * (m : ℝ)) ≤ (r : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have hdiv := Nat.lt_div_mul_add (a := u) (b := m) (by omega)
    rw [← hr_def] at hdiv; exact_mod_cast (show u ≤ r * (2 * m) by nlinarith)
  have hx_ball : x ∈ latticeBall x (u : ℝ) := self_mem_latticeBall x (by positivity)
  have hy_ball : y ∈ latticeBall x (u : ℝ) := by rw [mem_latticeBall, intL1Dist_comm]
  obtain ⟨z, hz0, hzlast, _, hzstep⟩ := exists_chain_points_in_latticeBall hx_ball hy_ball hm1
  obtain ⟨s, hs_step, hs_sum⟩ := exists_chain_steps hm1 (by omega : m ≤ n')
  have hdiv_n' : 4 ≤ n' / m := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hs_pos (i : Fin m) : 0 < s i := by rcases hs_step i with h | h <;> omega
  have hs_lower (i : Fin m) : (n' : ℝ) / (2 * (m : ℝ)) ≤ (s i : ℝ) := by
    have hsi : n' / m ≤ s i := by rcases hs_step i with h | h <;> omega
    rw [div_le_iff₀ (by positivity)]
    have h1 := Nat.lt_div_mul_add (a := n') (b := m) (by omega)
    exact_mod_cast (show n' ≤ (s i) * (2 * m) by nlinarith)
  have hs_upper_r (i : Fin m) : (s i : ℝ) ≤ (512 / L ^ 2) * (r : ℝ) ^ 2 := by
    have hsi : s i ≤ 2 * (n' / m) := by rcases hs_step i with h | h <;> omega
    have hsi_nm : (s i : ℝ) ≤ 2 * ((n' : ℝ) / (m : ℝ)) := by
      have h1 : (s i : ℝ) ≤ 2 * ((n' / m : ℕ) : ℝ) := by exact_mod_cast hsi
      have h2 : ((n' / m : ℕ) : ℝ) ≤ (n' : ℝ) / (m : ℝ) := by
        rw [le_div_iff₀ hm_pos_r]; exact_mod_cast Nat.div_mul_le_self n' m
      linarith
    have hnm_u : (n' : ℝ) / (m : ℝ) ≤ (64 / L ^ 2) * ((u : ℝ) / (m : ℝ)) ^ 2 := by
      rw [div_le_iff₀ hm_pos_r]
      have hmul := (le_div_iff₀ (by positivity)).mp hm_ub
      rw [show (64 / L ^ 2) * ((u : ℝ) / (m : ℝ)) ^ 2 * (m : ℝ) =
          64 * (u : ℝ) ^ 2 / (L ^ 2 * (m : ℝ)) by field_simp, le_div_iff₀ (by positivity)]
      linarith
    have hu_4r : ((u : ℝ) / (m : ℝ)) ^ 2 ≤ 4 * (r : ℝ) ^ 2 := by
      have h1 : (u : ℝ) / (m : ℝ) ≤ 2 * (r : ℝ) := by
        have := mul_le_mul_of_nonneg_left hum_le_2r zero_le_two
        rwa [show 2 * ((u : ℝ) / (2 * (m : ℝ))) = (u : ℝ) / (m : ℝ) by ring] at this
      nlinarith [div_nonneg hu_pos_r.le hm_pos_r.le]
    calc (s i : ℝ) ≤ 2 * ((n' : ℝ) / (m : ℝ)) := hsi_nm
      _ ≤ 2 * ((64 / L ^ 2) * ((u : ℝ) / (m : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hnm_u zero_le_two
      _ ≤ 2 * ((64 / L ^ 2) * (4 * (r : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu_4r (by positivity)) zero_le_two
      _ = (512 / L ^ 2) * (r : ℝ) ^ 2 := by ring
  refine ⟨r, z, s, hr_ge4, hz0, hzlast, hs_sum, hs_pos, fun i {w v} hw hv heven ↦ ?_⟩
  have hdw : intL1Dist w (z i.castSucc) ≤ r := by exact_mod_cast mem_latticeBall.mp hw
  have hdv : intL1Dist (z i.succ) v ≤ r := by
    rw [intL1Dist_comm]; exact_mod_cast mem_latticeBall.mp hv
  have hdz : intL1Dist (z i.castSucc) (z i.succ) ≤ r + 1 := by
    rcases hzstep i with h | h <;> rw [← hr_def] at h <;> omega
  have hdwv : intL1Dist w v ≤ 4 * r := by
    have ht1 := intL1Dist_triangle w (z i.castSucc) v
    have ht2 := intL1Dist_triangle (z i.castSucc) (z i.succ) v; omega
  have hmax_le : max 1 ((intL1Dist w v : ℝ) ^ 2) ≤ 16 * ((u : ℝ) / (m : ℝ)) ^ 2 := by
    have h1 : (intL1Dist w v : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast hdwv
    have h2 : (intL1Dist w v : ℝ) ^ 2 ≤ 16 * (r : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (intL1Dist w v)]
    have h3 : 16 * (r : ℝ) ^ 2 ≤ 16 * ((u : ℝ) / (m : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr_pos_r.le hr_le_um 2) (by norm_num)
    have hr1_r : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr (by omega)
    exact max_le ((by nlinarith : (1 : ℝ) ≤ 16 * (r : ℝ) ^ 2).trans h3) (h2.trans h3)
  have hXm : 16 * ((u : ℝ) / (m : ℝ)) ^ 2 ≤ L ^ 2 * ((n' : ℝ) / (2 * (m : ℝ))) := by
    have hm1' := (div_le_iff₀ (by positivity)).mp hm_lb
    rw [div_pow, show 16 * ((u : ℝ) ^ 2 / (m : ℝ) ^ 2) =
        (32 * (u : ℝ) ^ 2) / (2 * (m : ℝ) ^ 2) by ring,
      show L ^ 2 * ((n' : ℝ) / (2 * (m : ℝ))) =
        (L ^ 2 * (n' : ℝ) * (m : ℝ)) / (2 * (m : ℝ) ^ 2) by field_simp]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hnear_i : 1 / L ^ 2 * max 1 ((intL1Dist w v : ℝ) ^ 2) ≤ (s i : ℝ) :=
    calc 1 / L ^ 2 * max 1 ((intL1Dist w v : ℝ) ^ 2)
        ≤ 1 / L ^ 2 * (L ^ 2 * ((n' : ℝ) / (2 * (m : ℝ)))) :=
          mul_le_mul_of_nonneg_left (hmax_le.trans hXm) (by positivity)
      _ = (n' : ℝ) / (2 * (m : ℝ)) := by rw [← mul_assoc, one_div_mul_cancel hL2_pos.ne', one_mul]
      _ ≤ (s i : ℝ) := hs_lower i
  have hodd : ¬ Even ((s i + 1) + intL1Dist w v) := by
    obtain ⟨t, ht⟩ := heven; rw [even_iff_two_dvd]; omega
  have hprob : N₂ / (s i : ℝ) ^ ((d : ℝ) / 2) ≤ srwProb d (s i) w v := by
    have hlow := hnear w v hnear_i
    rwa [srwProb_eq_zero_of_not_even hd (s i + 1) w v hodd, add_zero] at hlow
  refine ⟨hprob, ?_⟩
  have hsi_pos : (0 : ℝ) < s i := Nat.cast_pos.mpr (hs_pos i)
  have hrpow_si : (s i : ℝ) ^ ((d : ℝ) / 2) ≤ (512 / L ^ 2) ^ ((d : ℝ) / 2) * (r : ℝ) ^ d :=
    (Real.rpow_le_rpow hsi_pos.le (hs_upper_r i) (by positivity)).trans_eq
      (by rw [Real.mul_rpow (by positivity) (sq_nonneg _), rpow_sq_half_nat d hr_pos_r.le])
  have h1 : cstep / (r : ℝ) ^ d = N₂ / ((512 / L ^ 2) ^ ((d : ℝ) / 2) * (r : ℝ) ^ d) := by
    dsimp only [cstep]
    rw [show L ^ 2 / 512 = (512 / L ^ 2)⁻¹ by field_simp, Real.inv_rpow (by positivity)]; ring
  exact (h1.trans_le (div_le_div_of_nonneg_left hN₂.le
    (Real.rpow_pos_of_pos hsi_pos _) hrpow_si)).trans hprob

private lemma srwProb_ge_of_chain_params {d : ℕ} (hd : 1 ≤ d) {N₂ L : ℝ} (hN₂ : 0 < N₂)
    (hL_pos : 0 < L)
    (hnear : ∀ (x y : Fin d → ℤ) ⦃n : ℕ⦄,
      1 / L ^ 2 * max 1 ((intL1Dist x y : ℝ) ^ 2) ≤ (n : ℝ) →
      N₂ / (n : ℝ) ^ ((d : ℝ) / 2) ≤ srwProb d n x y + srwProb d (n + 1) x y)
    (x y : Fin d → ℤ) {n n' m : ℕ} (hn1 : 1 ≤ n) (hn'_even : Even (intL1Dist x y + n'))
    (hn'2n : n' ≤ 2 * n) (hm17 : 17 ≤ m) (h4mu : 4 * m ≤ intL1Dist x y) (h4mn' : 4 * m ≤ n')
    (hm_lb : 32 * (intL1Dist x y : ℝ) ^ 2 / (L ^ 2 * (n' : ℝ)) ≤ (m : ℝ))
    (hm_ub : (m : ℝ) ≤ 64 * (intL1Dist x y : ℝ) ^ 2 / (L ^ 2 * (n' : ℝ))) :
    let cstep : ℝ := N₂ * (L ^ 2 / 512) ^ ((d : ℝ) / 2)
    let q₀ : ℝ := min (1 / 2) ((1 / 2) * (2 * (d : ℝ)) ^ (-(d : ℤ)) * cstep)
    q₀ ^ (m - 1) * ((N₂ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) ≤
      srwProb d n' x y := by
  intro cstep q₀
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
  have hcstep_pos : 0 < cstep := by positivity
  have hq₀_pos : 0 < q₀ := lt_min (by norm_num) (by positivity)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨r, z, s, hr_ge4, hz0, hzlast, hs_sum, hs_pos, hstep_both⟩ :=
    exists_chain_skeleton hd hN₂ hL_pos hnear x y hm17 h4mu h4mn' hm_lb hm_ub
  have hr_pos_r : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  classical
  let P (k : ℕ) : ℕ := ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k), s j
  have hP_succ {k : ℕ} (hk : k < m) : P (k + 1) = P k + s ⟨k, hk⟩ := by
    have hflt : Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k + 1) =
        insert ⟨k, hk⟩ (Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    have hnot : (⟨k, hk⟩ : Fin m) ∉ Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < k) := by simp
    dsimp only [P]; rw [hflt, Finset.sum_insert hnot, add_comm]
  have hP_m : P m = n' := by
    have hflt : Finset.univ.filter (fun j : Fin m ↦ (j : ℕ) < m) = Finset.univ := by ext j; simp
    simp only [P, hflt, hs_sum]
  let Bstar (k : ℕ) (hk : k ≤ m) : Finset (Fin d → ℤ) :=
    {w ∈ latticeBall (z ⟨k, Nat.lt_succ_of_le hk⟩) (r : ℝ) | Even (intL1Dist x w + P k)}
  have hcard_q₀ (k : ℕ) (hk : k ≤ m) : q₀ ≤ (#(Bstar k hk) : ℝ) * (cstep / (r : ℝ) ^ d) := by
    have hcard := card_parityBall_ge (r := r) hd (z ⟨k, Nat.lt_succ_of_le hk⟩) x (P k) (by omega)
    have hmul := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ cstep / (r : ℝ) ^ d)
    have hcancel : (1 / 2) * (2 * (d : ℝ)) ^ (-(d : ℤ)) * (r : ℝ) ^ d * (cstep / (r : ℝ) ^ d) =
        (1 / 2) * (2 * (d : ℝ)) ^ (-(d : ℤ)) * cstep := by field_simp [hr_pos_r.ne']
    exact (min_le_right _ _).trans (hcancel ▸ hmul)
  have hchain : ∀ k : ℕ, (hk1 : 1 ≤ k) → (hkm : k < m) → ∀ v ∈ Bstar k hkm.le,
      q₀ ^ (k - 1) * (cstep / (r : ℝ) ^ d) ≤ srwProb d (P k) x v := by
    intro k hk1; induction k, hk1 using Nat.le_induction with
    | base =>
      intro h1m v hv; rw [Nat.sub_self, pow_zero, one_mul]
      have h0m : 0 < m := by omega
      have hP1 : P 1 = s ⟨0, h0m⟩ := by rw [hP_succ h0m]; simp [P]
      rw [Finset.mem_filter] at hv
      have hx_z0 : x ∈ latticeBall (z (⟨0, h0m⟩ : Fin m).castSucc) (r : ℝ) := by
        have hz0' : z (⟨0, h0m⟩ : Fin m).castSucc = x := hz0
        rw [hz0']; exact self_mem_latticeBall x hr_pos_r.le
      rw [hP1]; exact (hstep_both ⟨0, h0m⟩ hx_z0 hv.1 (by rw [add_comm, ← hP1]; exact hv.2)).2
    | succ k hk1 ih =>
      intro hk1m v hv; have hkm : k < m := by omega
      rw [Nat.add_sub_cancel, hP_succ hkm]; rw [Finset.mem_filter] at hv
      have hstep_sum := srwProb_add_ge_card_mul (S := Bstar k hkm.le)
        (a := q₀ ^ (k - 1) * (cstep / (r : ℝ) ^ d)) (b := cstep / (r : ℝ) ^ d) (by positivity)
        (fun w hw ↦ ih hkm w hw) fun w hw ↦ by
          rw [Finset.mem_filter] at hw
          exact (hstep_both ⟨k, hkm⟩ hw.1 hv.1
            (even_step_of_even_parity hw.2 (hP_succ hkm ▸ hv.2))).2
      have hk_pow : q₀ ^ k * (cstep / (r : ℝ) ^ d) ≤
          (#(Bstar k hkm.le) : ℝ) * (q₀ ^ (k - 1) * (cstep / (r : ℝ) ^ d)) *
            (cstep / (r : ℝ) ^ d) := by
        rw [show q₀ ^ k = q₀ ^ (k - 1) * q₀ by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ],
          show (#(Bstar k hkm.le) : ℝ) * (q₀ ^ (k - 1) * (cstep / (r : ℝ) ^ d)) =
            q₀ ^ (k - 1) * ((#(Bstar k hkm.le) : ℝ) * (cstep / (r : ℝ) ^ d)) by ring]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hcard_q₀ k hkm.le) (by positivity)) (by positivity)
      exact hk_pow.trans hstep_sum
  obtain ⟨km1, hkm1_def⟩ : ∃ km1 : ℕ, km1 = m - 1 := ⟨m - 1, rfl⟩
  have hkm1_ge1 : 1 ≤ km1 := by omega
  have hkm1_lt : km1 < m := by omega
  have hn'_split : n' = P km1 + s ⟨km1, hkm1_lt⟩ :=
    (show n' = P (km1 + 1) by rw [← hP_m]; congr 1; omega).trans (hP_succ hkm1_lt)
  have hsm_le_2n : (s ⟨km1, hkm1_lt⟩ : ℝ) ≤ 2 * (n : ℝ) := by
    have hle : s ⟨km1, hkm1_lt⟩ ≤ n' :=
      hs_sum ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
    exact (Nat.cast_le.mpr hle).trans (by exact_mod_cast hn'2n)
  have hlast_step : ∀ w ∈ Bstar km1 hkm1_lt.le,
      (N₂ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2) ≤
        srwProb d (s ⟨km1, hkm1_lt⟩) w y := fun w hw ↦ by
    rw [Finset.mem_filter] at hw
    have hy_zm : y ∈ latticeBall (z (⟨km1, hkm1_lt⟩ : Fin m).succ) (r : ℝ) := by
      have hzm : z (⟨km1, hkm1_lt⟩ : Fin m).succ = y := by
        rw [show (⟨km1, hkm1_lt⟩ : Fin m).succ = Fin.last m by ext; simp; omega]; exact hzlast
      rw [hzm]; exact self_mem_latticeBall y hr_pos_r.le
    have hprob := (hstep_both ⟨km1, hkm1_lt⟩ hw.1 hy_zm
      (even_step_of_even_parity hw.2 (by rwa [← hn'_split]))).1
    have hsm_pos : (0 : ℝ) < s ⟨km1, hkm1_lt⟩ := Nat.cast_pos.mpr (hs_pos _)
    have hrpow_sm : (s ⟨km1, hkm1_lt⟩ : ℝ) ^ ((d : ℝ) / 2) ≤
        (2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) ^ ((d : ℝ) / 2) :=
      (Real.rpow_le_rpow hsm_pos.le hsm_le_2n (by positivity)).trans_eq
        (Real.mul_rpow zero_le_two hn_pos.le)
    rw [show (N₂ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2) =
        N₂ / ((2 : ℝ) ^ ((d : ℝ) / 2) * (n : ℝ) ^ ((d : ℝ) / 2)) by ring]
    exact (div_le_div_of_nonneg_left hN₂.le (Real.rpow_pos_of_pos hsm_pos _) hrpow_sm).trans hprob
  rw [← hkm1_def, hn'_split]
  have hfinal := srwProb_add_ge_card_mul (S := Bstar km1 hkm1_lt.le)
    (a := q₀ ^ (km1 - 1) * (cstep / (r : ℝ) ^ d))
    (b := (N₂ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) (by positivity)
    (fun w hw ↦ hchain km1 hkm1_ge1 hkm1_lt w hw) hlast_step
  have hpow : q₀ ^ km1 * ((N₂ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) ≤
      (#(Bstar km1 hkm1_lt.le) : ℝ) * (q₀ ^ (km1 - 1) * (cstep / (r : ℝ) ^ d)) *
        ((N₂ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) := by
    rw [show q₀ ^ km1 = q₀ ^ (km1 - 1) * q₀ by
        conv_lhs => rw [show km1 = (km1 - 1) + 1 by omega, pow_succ],
      show (#(Bstar km1 hkm1_lt.le) : ℝ) * (q₀ ^ (km1 - 1) * (cstep / (r : ℝ) ^ d)) =
        q₀ ^ (km1 - 1) * ((#(Bstar km1 hkm1_lt.le) : ℝ) * (cstep / (r : ℝ) ^ d)) by ring]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hcard_q₀ km1 hkm1_lt.le) (by positivity)) (by positivity)
  exact hpow.trans hfinal

/-- **Two-step Gaussian lower bound**: for every $d \ge 1$, there exist constants $L_1, L_2 > 0$
such that for all $x, y \in \mathbb{Z}^d$ and $n \ge \max\{1, d(x, y)\}$,
$L_1 n^{-d/2} \exp(-L_2 d(x, y)^2 / n) \le p_n(x, y) + p_{n+1}(x, y)$. -/
theorem exists_srwProb_gaussian_lower {d : ℕ} (hd : 1 ≤ d) :
    ∃ L₁ > 0, ∃ L₂ > 0, ∀ (x y : Fin d → ℤ) ⦃n : ℕ⦄,
      max 1 (intL1Dist x y) ≤ n →
      L₁ / (n : ℝ) ^ ((d : ℝ) / 2) *
          Real.exp (-L₂ * (intL1Dist x y : ℝ) ^ 2 / (n : ℝ)) ≤
        srwProb d n x y + srwProb d (n + 1) x y := by
  have : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  obtain ⟨N₂, hN₂, L, ⟨hL_pos, hL_lt1⟩, hnear⟩ := exists_srwProb_nearDiag_lower hd
  have hL2_pos : 0 < L ^ 2 := sq_pos_of_pos hL_pos
  let K : ℕ := ⌈(256 : ℝ) / L ^ 2⌉₊
  have hK_ge : (256 : ℝ) / L ^ 2 ≤ K := Nat.le_ceil _
  let cstep : ℝ := N₂ * (L ^ 2 / 512) ^ ((d : ℝ) / 2)
  have hcstep_pos : 0 < cstep := by positivity
  let q₀ : ℝ := min (1 / 2) ((1 / 2) * (2 * (d : ℝ)) ^ (-(d : ℤ)) * cstep)
  have hq₀_pos : 0 < q₀ := lt_min (by norm_num) (by positivity)
  have hq₀_lt1 : q₀ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  let α : ℝ := -Real.log q₀
  have hα_pos : 0 < α := neg_pos.mpr (Real.log_neg hq₀_pos hq₀_lt1)
  let β : ℝ := 2 * Real.log (2 * (d : ℝ))
  have hβ_pos : 0 < β := mul_pos zero_lt_two (Real.log_pos (by linarith))
  let L₁ : ℝ := min (min 1 ((2 * (d : ℝ)) ^ (-((K + 1 : ℕ) : ℤ))))
    (N₂ / (2 : ℝ) ^ ((d : ℝ) / 2))
  let L₂ : ℝ := max (β * (K : ℝ) ^ 2) (α * 64 / L ^ 2)
  have hL₁_pos : 0 < L₁ := lt_min (lt_min zero_lt_one (by positivity)) (by positivity)
  have hL₂_pos : 0 < L₂ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨L₁, hL₁_pos, L₂, hL₂_pos, fun x y n hn_ge ↦ ?_⟩
  let u : ℕ := intL1Dist x y
  have hn1 : 1 ≤ n := (le_max_left 1 u).trans hn_ge
  have hun : u ≤ n := (le_max_right 1 u).trans hn_ge
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hrpow_n : 0 < (n : ℝ) ^ ((d : ℝ) / 2) := Real.rpow_pos_of_pos hn_pos _
  by_cases hdiff : 1 / L ^ 2 * max 1 ((u : ℝ) ^ 2) ≤ (n : ℝ)
  · have hexp_le1 : Real.exp (-L₂ * (u : ℝ) ^ 2 / (n : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (by nlinarith [sq_nonneg (u : ℝ)]) hn_pos.le)
    have hL₁_le_N₂ : L₁ ≤ N₂ :=
      (min_le_right _ _).trans (div_le_self hN₂.le (Real.one_le_rpow one_le_two (by positivity)))
    exact (mul_le_of_le_one_right (by positivity) hexp_le1).trans
      ((div_le_div_of_nonneg_right hL₁_le_N₂ hrpow_n.le).trans (hnear x y hdiff))
  · by_cases hlin : (n : ℝ) ≤ (K : ℝ) * max 1 (u : ℝ)
    · let R₀ : ℝ := 2 * max 2 (u : ℝ)
      have hR₀ : 2 ≤ R₀ := by dsimp [R₀]; linarith [le_max_left (2 : ℝ) (u : ℝ)]
      have hx_mem : x ∈ latticeBall x (R₀ / 2) :=
        self_mem_latticeBall x (by dsimp [R₀]; positivity)
      have hy_mem : y ∈ latticeBall x (R₀ / 2) := by
        rw [mem_latticeBall, intL1Dist_comm]; dsimp [R₀, u]
        linarith [le_max_right (2 : ℝ) (intL1Dist x y : ℝ)]
      have hwalk : (2 * (d : ℝ)) ^ (-((n + 1 : ℕ) : ℤ)) ≤
          srwProb d n x y + srwProb d (n + 1) x y :=
        (killedSrwProb_add_succ_ge_of_mem_half_latticeBall d hR₀ hx_mem hy_mem hn_ge).trans
          (add_le_add (killedSrwProb_le_srwProb _ _ _ _ _) (killedSrwProb_le_srwProb _ _ _ _ _))
      have hrpow_ge1 : 1 ≤ (n : ℝ) ^ ((d : ℝ) / 2) :=
        Real.one_le_rpow (Nat.one_le_cast.mpr hn1) (by positivity)
      rcases Nat.eq_zero_or_pos u with hu0 | hu_pos
      · have hnK : n ≤ K := by exact_mod_cast (show (n : ℝ) ≤ K by simpa [hu0] using hlin)
        have hzpow : (2 * (d : ℝ)) ^ (-((K + 1 : ℕ) : ℤ)) ≤
            (2 * (d : ℝ)) ^ (-((n + 1 : ℕ) : ℤ)) :=
          zpow_le_zpow_right₀ (by linarith) (by omega)
        rw [show (intL1Dist x y : ℝ) = (u : ℝ) from rfl, hu0]
        simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          mul_zero, zero_div, Real.exp_zero, mul_one]
        exact ((div_le_self hL₁_pos.le hrpow_ge1).trans
          (((min_le_left _ _).trans (min_le_right _ _)).trans hzpow)).trans hwalk
      · have hu1 : (1 : ℝ) ≤ u := Nat.one_le_cast.mpr hu_pos
        have hn_Ku : (n : ℝ) ≤ (K : ℝ) * (u : ℝ) := by rwa [max_eq_right hu1] at hlin
        have hn_sq : (n : ℝ) ≤ (K : ℝ) ^ 2 * (u : ℝ) ^ 2 / (n : ℝ) := by
          rw [le_div_iff₀ hn_pos]; nlinarith [mul_le_mul hn_Ku hn_Ku hn_pos.le (by positivity)]
        have hzpow : Real.exp (-β * (n : ℝ)) ≤ (2 * (d : ℝ)) ^ (-((n + 1 : ℕ) : ℤ)) := by
          have h1 : (2 * (d : ℝ)) ^ (-((2 * n : ℕ) : ℤ)) ≤
              (2 * (d : ℝ)) ^ (-((n + 1 : ℕ) : ℤ)) :=
            zpow_le_zpow_right₀ (by linarith) (by omega)
          have h2 : Real.exp (-β * (n : ℝ)) = (2 * (d : ℝ)) ^ (-((2 * n : ℕ) : ℤ)) := by
            rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast,
              Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 2 * d), ← Real.exp_neg]
            congr 1; dsimp [β]; push_cast; ring
          exact h2.trans_le h1
        have hexp_le : Real.exp (-L₂ * (u : ℝ) ^ 2 / (n : ℝ)) ≤ Real.exp (-β * (n : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : β * (n : ℝ) ≤ (β * (K : ℝ) ^ 2) * ((u : ℝ) ^ 2 / (n : ℝ)) := by
            linarith [mul_le_mul_of_nonneg_left hn_sq hβ_pos.le,
              show β * ((K : ℝ) ^ 2 * (u : ℝ) ^ 2 / (n : ℝ)) =
                (β * (K : ℝ) ^ 2) * ((u : ℝ) ^ 2 / (n : ℝ)) by ring]
          have h2 : (β * (K : ℝ) ^ 2) * ((u : ℝ) ^ 2 / (n : ℝ)) ≤ L₂ * (u : ℝ) ^ 2 / (n : ℝ) := by
            rw [mul_div_assoc]
            exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          rw [neg_mul, neg_mul, neg_div]; linarith
        calc L₁ / (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L₂ * (u : ℝ) ^ 2 / (n : ℝ))
            ≤ 1 * Real.exp (-β * (n : ℝ)) :=
              mul_le_mul ((div_le_self hL₁_pos.le hrpow_ge1).trans
                ((min_le_left _ _).trans (min_le_left _ _))) hexp_le (by positivity) zero_le_one
          _ ≤ srwProb d n x y + srwProb d (n + 1) x y := by rw [one_mul]; exact hzpow.trans hwalk
    · push Not at hdiff hlin
      have hu_gt1 : 1 < u := by
        by_contra! hu_le1
        have hu_r : (u : ℝ) ≤ 1 := by exact_mod_cast hu_le1
        have hu_sq : (u : ℝ) ^ 2 ≤ 1 := by nlinarith [Nat.cast_nonneg (α := ℝ) u]
        rw [max_eq_left hu_r] at hlin; rw [max_eq_left hu_sq] at hdiff
        linarith [(div_lt_div_of_pos_right (by norm_num : (1 : ℝ) < 256) hL2_pos).trans_le hK_ge]
      have hu1_r : (1 : ℝ) ≤ u := by exact_mod_cast hu_gt1.le
      rw [max_eq_right hu1_r] at hlin
      rw [max_eq_right (by nlinarith : (1 : ℝ) ≤ (u : ℝ) ^ 2)] at hdiff
      have hlin256 : (256 / L ^ 2) * (u : ℝ) < (n : ℝ) :=
        (mul_le_mul_of_nonneg_right hK_ge (Nat.cast_nonneg u)).trans_lt hlin
      obtain ⟨n', m, hn'_even, hn'_le_sum, hnn', hn'2n, hm17, h4mu, h4mn', hm_lb, hm_ub⟩ :=
        exists_chain_params x y hun hL_pos hlin256 hdiff
      have hchain_lb := srwProb_ge_of_chain_params hd hN₂ hL_pos hnear x y hn1 hn'_even hn'2n
        hm17 h4mu h4mn' hm_lb hm_ub
      have hq_exp : Real.exp (-L₂ * (u : ℝ) ^ 2 / (n : ℝ)) ≤ q₀ ^ (m - 1) := by
        have hq_pow : q₀ ^ m ≤ q₀ ^ (m - 1) :=
          pow_le_pow_of_le_one hq₀_pos.le hq₀_lt1.le (by omega)
        have hq_eq : q₀ ^ m = Real.exp (-α * (m : ℝ)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq₀_pos]; congr 1; dsimp [α]; ring
        have hm_ub_n : (m : ℝ) ≤ (64 / L ^ 2) * ((u : ℝ) ^ 2 / (n : ℝ)) := by
          have h1 : 64 * (u : ℝ) ^ 2 / (L ^ 2 * (n' : ℝ)) =
              (64 / L ^ 2) * ((u : ℝ) ^ 2 / (n' : ℝ)) := by ring
          have h2 : (u : ℝ) ^ 2 / (n' : ℝ) ≤ (u : ℝ) ^ 2 / (n : ℝ) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hn_pos (Nat.cast_le.mpr hnn')
          exact hm_ub.trans (h1.trans_le (mul_le_mul_of_nonneg_left h2 (by positivity)))
        have hexp_le : Real.exp (-L₂ * (u : ℝ) ^ 2 / (n : ℝ)) ≤ Real.exp (-α * (m : ℝ)) := by
          refine Real.exp_le_exp.mpr ?_
          have h1 : α * (m : ℝ) ≤ (α * 64 / L ^ 2) * ((u : ℝ) ^ 2 / (n : ℝ)) := by
            have := mul_le_mul_of_nonneg_left hm_ub_n hα_pos.le
            rwa [← mul_assoc, mul_div_assoc' α 64 (L ^ 2)] at this
          have h2 : (α * 64 / L ^ 2) * ((u : ℝ) ^ 2 / (n : ℝ)) ≤ L₂ * (u : ℝ) ^ 2 / (n : ℝ) := by
            rw [mul_div_assoc L₂ ((u : ℝ) ^ 2) (n : ℝ)]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg (sq_nonneg _) hn_pos.le)
          rw [neg_mul, neg_mul, neg_div]; linarith
        exact (hexp_le.trans_eq hq_eq.symm).trans hq_pow
      calc L₁ / (n : ℝ) ^ ((d : ℝ) / 2) * Real.exp (-L₂ * (u : ℝ) ^ 2 / (n : ℝ))
          ≤ (N₂ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2) * q₀ ^ (m - 1) :=
            mul_le_mul (div_le_div_of_nonneg_right (min_le_right _ _) hrpow_n.le) hq_exp
              (by positivity) (by positivity)
        _ = q₀ ^ (m - 1) * ((N₂ / (2 : ℝ) ^ ((d : ℝ) / 2)) / (n : ℝ) ^ ((d : ℝ) / 2)) :=
            mul_comm _ _
        _ ≤ srwProb d n' x y := hchain_lb
        _ ≤ srwProb d n x y + srwProb d (n + 1) x y := hn'_le_sum

end GaussianLower

end Papers.arxiv_2201_11947
end
end
