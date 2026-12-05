module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Bennett, Ryan Cushman, Andrzej
   Dudek, Elizabeth Sprangel, "A note on non-isomorphic edge-color classes in random graphs",
   arXiv:2210.02301, https://arxiv.org/abs/2210.02301, DOI:
   https://doi.org/10.1007/s00373-024-02861-x. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2210_02301.Defs
public import Papers.arxiv_2210_02301.VerySparseMoment

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Pi
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Very Sparse Regime: Tree Parameter, Optimization Bound, Packing, and Lower Bound

Formalizes the threshold parameter $\ell(k)$, the Section 4.3 algebraic claim and
completing-the-square optimization inequality, the deterministic isolated-tree box packing lemma,
asymptotic probability helpers, and the general lower bound of Theorem 1.4 for all $k \ge 2$.

## Main declarations

- `Papers.arxiv_2210_02301.verySparseEll`, `Papers.arxiv_2210_02301.verySparseEll_def`,
  `Papers.arxiv_2210_02301.verySparseEll_two`, `Papers.arxiv_2210_02301.verySparseEll_three`,
  `Papers.arxiv_2210_02301.verySparseEll_four`, `Papers.arxiv_2210_02301.verySparseEll_five`,
  `Papers.arxiv_2210_02301.verySparseEll_six`, `Papers.arxiv_2210_02301.verySparseEll_seven`,
  `Papers.arxiv_2210_02301.two_le_verySparseEll`, `Papers.arxiv_2210_02301.verySparseEll_le`,
  `Papers.arxiv_2210_02301.four_le_verySparseEll`,
  `Papers.arxiv_2210_02301.verySparseEll_mul_pred_le`,
  `Papers.arxiv_2210_02301.claim_verySparseEll_quadratic`: the parameter
  $\ell(k) = \lfloor (\sqrt{8k - 7} + 1) / 2 \rfloor$, its exact values for $2 \le k \le 7$, and
  the Section 4.3 quadratic bound $-\ell^2 - \ell + 2k \le 0$.
- `Papers.arxiv_2210_02301.section43_optimization_bound`,
  `Papers.arxiv_2210_02301.section43_optimization_bound_one`: the Section 4.3
  completing-the-square optimization upper bound in dimension $d = \ell - 2$ and for $d = 1$.
- `Papers.arxiv_2210_02301.isTree_pathGraph`,
  `Papers.arxiv_2210_02301.isEmpty_pathGraph_four_iso_starGraph`: path trees $P_r$ and
  non-isomorphism of $P_4$ and $K_{1,3}$.
- `Papers.arxiv_2210_02301.le_maxNonIsoColors_of_isolatedCopyCount_box`: deterministic packing of
  isolated copies of pairwise non-isomorphic trees into pairwise non-isomorphic color classes.
- `Papers.arxiv_2210_02301.tendsto_probReal_iInter_one`,
  `Papers.arxiv_2210_02301.tendsto_probReal_inter_one`,
  `Papers.arxiv_2210_02301.tendsto_probReal_one_of_eventually_subset`,
  `Papers.arxiv_2210_02301.isLittleO_inv_of_verySparse_hi`,
  `Papers.arxiv_2210_02301.tendsto_np_zero_of_verySparse_hi`,
  `Papers.arxiv_2210_02301.eventually_p_pos_of_verySparse_lo`,
  `Papers.arxiv_2210_02301.tendsto_rpow_mul_p_rpow_atTop`,
  `Papers.arxiv_2210_02301.tendsto_scale_atTop`,
  `Papers.arxiv_2210_02301.tendsto_treeCount_div_scale_atTop`,
  `Papers.arxiv_2210_02301.prod_path_counts_eq`,
  `Papers.arxiv_2210_02301.path_box_product_bounds`,
  `Papers.arxiv_2210_02301.path_lower_events`,
  `Papers.arxiv_2210_02301.paths_pairwise_noniso`,
  `Papers.arxiv_2210_02301.path_weighted_sum_le`: shared probability and packing helpers.
- `Papers.arxiv_2210_02301.tendsto_verySparse_lower_bound`: general lower bound of Theorem 1.4
  for every $k \ge 2$.

## Source correspondence

- `main.tex` (`arXiv:2210.02301`), Section 1, Theorem 1.4
  (lines 295–301), Section 4.3 Claim and optimization (lines 769–885), and Section 4.4 lower bound
  (lines 1031–1071).

## Formalization Notes

None in this module; the disproof of the universal Theorem 1.4 upper bound for $k \ge 7$
is formalized in `VerySparseRefutation.lean`.
-/

public section

namespace Papers.arxiv_2210_02301

open Filter MeasureTheory ProbabilityTheory SimpleGraph
open scoped Asymptotics Finset Function ProbabilityTheory Topology unitInterval

/-! ### 1. The Parameter `verySparseEll` and Section 4.3 Claim -/

section VerySparseEll

/-- The threshold tree order $\ell(k) = \lfloor (\sqrt{8k - 7} + 1) / 2 \rfloor$ governing the very
sparse regime $n^{-k/(k-1)} \ll p \ll n^{-(k+1)/k}$. -/
noncomputable def verySparseEll (k : ℕ) : ℕ :=
  Nat.floor ((Real.sqrt (8 * (k : ℝ) - 7) + 1) / 2)

/-- Definitional unfolding of `verySparseEll`. -/
theorem verySparseEll_def (k : ℕ) :
    verySparseEll k = Nat.floor ((Real.sqrt (8 * (k : ℝ) - 7) + 1) / 2) := by
  rw [verySparseEll]

private lemma verySparseEll_ge_iff {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    m ≤ verySparseEll k ↔ (2 * m - 1) ^ 2 ≤ 8 * k - 7 := by
  have hk' : (0 : ℝ) ≤ 8 * (k : ℝ) - 7 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hm' : (0 : ℝ) ≤ 2 * (m : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  rw [verySparseEll_def, Nat.le_floor_iff (by positivity)]
  have h1 : (m : ℝ) ≤ (Real.sqrt (8 * (k : ℝ) - 7) + 1) / 2 ↔
      2 * (m : ℝ) - 1 ≤ Real.sqrt (8 * (k : ℝ) - 7) := by
    constructor <;> intro h <;> linarith
  rw [h1, Real.le_sqrt hm' hk']
  have hcast : ((2 * m - 1 : ℕ) : ℝ) = 2 * (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hcastk : ((8 * k - 7 : ℕ) : ℝ) = 8 * (k : ℝ) - 7 := by
    rw [Nat.cast_sub (by omega : 7 ≤ 8 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_ofNat]
  rw [← hcast, ← hcastk, ← Nat.cast_pow, Nat.cast_le]

private lemma verySparseEll_lt_iff {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    verySparseEll k < m ↔ 8 * k - 7 < (2 * m - 1) ^ 2 := by
  rw [← not_le, verySparseEll_ge_iff hk hm, not_le]

/-- `verySparseEll 2 = 2`. -/
@[simp] theorem verySparseEll_two : verySparseEll 2 = 2 := by
  have h1 : 2 ≤ verySparseEll 2 := (verySparseEll_ge_iff (by omega) (by omega)).mpr (by omega)
  have h2 : verySparseEll 2 < 3 := (verySparseEll_lt_iff (by omega) (by omega)).mpr (by omega)
  omega

/-- `verySparseEll 3 = 2`. -/
@[simp] theorem verySparseEll_three : verySparseEll 3 = 2 := by
  have h1 : 2 ≤ verySparseEll 3 := (verySparseEll_ge_iff (by omega) (by omega)).mpr (by omega)
  have h2 : verySparseEll 3 < 3 := (verySparseEll_lt_iff (by omega) (by omega)).mpr (by omega)
  omega

/-- `verySparseEll 4 = 3`. -/
@[simp] theorem verySparseEll_four : verySparseEll 4 = 3 := by
  have h1 : 3 ≤ verySparseEll 4 := (verySparseEll_ge_iff (by omega) (by omega)).mpr (by omega)
  have h2 : verySparseEll 4 < 4 := (verySparseEll_lt_iff (by omega) (by omega)).mpr (by omega)
  omega

/-- `verySparseEll 5 = 3`. -/
@[simp] theorem verySparseEll_five : verySparseEll 5 = 3 := by
  have h1 : 3 ≤ verySparseEll 5 := (verySparseEll_ge_iff (by omega) (by omega)).mpr (by omega)
  have h2 : verySparseEll 5 < 4 := (verySparseEll_lt_iff (by omega) (by omega)).mpr (by omega)
  omega

/-- `verySparseEll 6 = 3`. -/
@[simp] theorem verySparseEll_six : verySparseEll 6 = 3 := by
  have h1 : 3 ≤ verySparseEll 6 := (verySparseEll_ge_iff (by omega) (by omega)).mpr (by omega)
  have h2 : verySparseEll 6 < 4 := (verySparseEll_lt_iff (by omega) (by omega)).mpr (by omega)
  omega

/-- `verySparseEll 7 = 4`. -/
@[simp] theorem verySparseEll_seven : verySparseEll 7 = 4 := by
  have h1 : 4 ≤ verySparseEll 7 := (verySparseEll_ge_iff (by omega) (by omega)).mpr (by omega)
  have h2 : verySparseEll 7 < 5 := (verySparseEll_lt_iff (by omega) (by omega)).mpr (by omega)
  omega

/-- For all `k ≥ 2`, `2 ≤ verySparseEll k`. -/
theorem two_le_verySparseEll {k : ℕ} (hk : 2 ≤ k) : 2 ≤ verySparseEll k :=
  (verySparseEll_ge_iff (by omega) (by omega)).mpr (by omega)

/-- For all `k ≥ 2`, `verySparseEll k ≤ k`. -/
theorem verySparseEll_le {k : ℕ} (hk : 2 ≤ k) : verySparseEll k ≤ k := by
  have hlt : verySparseEll k < k + 1 := (verySparseEll_lt_iff (by omega) (by omega)).mpr (by
    have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h1]
    have h2 : 8 * k - 7 ≤ 8 * k := Nat.sub_le _ _
    nlinarith)
  omega

/-- For all `k ≥ 7`, `4 ≤ verySparseEll k`. -/
theorem four_le_verySparseEll {k : ℕ} (hk : 7 ≤ k) : 4 ≤ verySparseEll k :=
  (verySparseEll_ge_iff (by omega) (by omega)).mpr (by omega)

/-- Lower-bound exponent inequality: `ℓ * (ℓ - 1) ≤ 2 * (k - 1)` for `ℓ = verySparseEll k`. -/
theorem verySparseEll_mul_pred_le {k : ℕ} (hk : 2 ≤ k) :
    verySparseEll k * (verySparseEll k - 1) ≤ 2 * (k - 1) := by
  set ℓ := verySparseEll k
  have hℓ2 : 2 ≤ ℓ := two_le_verySparseEll hk
  have hsq : (2 * ℓ - 1) ^ 2 ≤ 8 * k - 7 := (verySparseEll_ge_iff (by omega) (by omega)).mp le_rfl
  have hsq_z : ((2 * (ℓ : ℤ) - 1) ^ 2) ≤ 8 * (k : ℤ) - 7 := by
    have : ((2 * ℓ - 1 : ℕ) : ℤ) ^ 2 ≤ ((8 * k - 7 : ℕ) : ℤ) := by exact_mod_cast hsq
    have h1 : ((2 * ℓ - 1 : ℕ) : ℤ) = 2 * (ℓ : ℤ) - 1 := by omega
    have h2 : ((8 * k - 7 : ℕ) : ℤ) = 8 * (k : ℤ) - 7 := by omega
    rw [h1, h2] at this; exact this
  have hmul_z : (ℓ : ℤ) * ((ℓ : ℤ) - 1) ≤ 2 * ((k : ℤ) - 1) := by nlinarith
  have h1 : ((ℓ * (ℓ - 1) : ℕ) : ℤ) = (ℓ : ℤ) * ((ℓ : ℤ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
  have h2 : ((2 * (k - 1) : ℕ) : ℤ) = 2 * ((k : ℤ) - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, Nat.cast_ofNat]
  exact_mod_cast (h1.symm ▸ h2.symm ▸ hmul_z)

/-- **Section 4.3 Claim**: for every integer `k ≥ 2`, with `ℓ = verySparseEll k`,
`-ℓ ^ 2 - ℓ + 2 * k ≤ 0`. -/
theorem claim_verySparseEll_quadratic {k : ℕ} (hk : 2 ≤ k) :
    -((verySparseEll k : ℤ) ^ 2) - (verySparseEll k : ℤ) + 2 * (k : ℤ) ≤ 0 := by
  set ℓ := verySparseEll k
  have hlt : 8 * k - 7 < (2 * (ℓ + 1) - 1) ^ 2 :=
    (verySparseEll_lt_iff (by omega) (by omega)).mp (Nat.lt_succ_self ℓ)
  have hlt_z : 8 * (k : ℤ) - 7 < (2 * (ℓ : ℤ) + 1) ^ 2 := by
    have : ((8 * k - 7 : ℕ) : ℤ) < ((2 * (ℓ + 1) - 1 : ℕ) : ℤ) ^ 2 := by exact_mod_cast hlt
    have h1 : ((8 * k - 7 : ℕ) : ℤ) = 8 * (k : ℤ) - 7 := by omega
    have h2 : ((2 * (ℓ + 1) - 1 : ℕ) : ℤ) = 2 * (ℓ : ℤ) + 1 := by omega
    rw [h1, h2] at this; exact this
  have hstrict : 2 * (k : ℤ) < (ℓ : ℤ) ^ 2 + (ℓ : ℤ) + 2 := by nlinarith
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self ℓ
  have hev : (ℓ : ℤ) ^ 2 + (ℓ : ℤ) = 2 * (t : ℤ) := by
    have hcast : ((ℓ * (ℓ + 1) : ℕ) : ℤ) = ((t + t : ℕ) : ℤ) := by exact_mod_cast ht
    push_cast at hcast; nlinarith
  omega

end VerySparseEll

/-! ### 2. Section 4.3 Completing-the-Square Optimization Inequalities -/

section Optimization

/-- **Section 4.3 completing-the-square optimization bound**: for non-negative variables
`x : (Fin d → ℕ) → ℝ` on a finite index set `X` satisfying linear moment constraints
`∑ t ∈ X, (t i : ℝ) * x t ≤ A i` and quadratic constraint `∑ t ∈ X, (x t) ^ 2 ≤ B`, for every
`r : Fin d → ℝ` with `r i > 0` and every `s > 0`,
`∑ t ∈ X, x t ≤ (B + 2 * ∑ i, r i * A i + s ^ 2 * ∏ i, (s / r i + 1)) / (2 * s)`. -/
theorem section43_optimization_bound {d : ℕ} (X : Finset (Fin d → ℕ))
    (x : (Fin d → ℕ) → ℝ) (hx : ∀ t ∈ X, 0 ≤ x t)
    (r A : Fin d → ℝ) (hr : ∀ i, 0 < r i)
    (hA : ∀ i, ∑ t ∈ X, (t i : ℝ) * x t ≤ A i)
    {B s : ℝ} (hB : ∑ t ∈ X, (x t) ^ 2 ≤ B) (hs : 0 < s) :
    ∑ t ∈ X, x t ≤
      (B + 2 * ∑ i : Fin d, r i * A i + s ^ 2 * ∏ i : Fin d, (s / r i + 1)) / (2 * s) := by
  classical
  let w (t : Fin d → ℕ) : ℝ := s - ∑ i : Fin d, r i * (t i : ℝ)
  let S : Finset (Fin d → ℕ) := X.filter fun t ↦ 0 ≤ w t
  have h1 : ∑ t ∈ X, ((x t) ^ 2 + 2 * (∑ i : Fin d, r i * (t i : ℝ)) * x t - 2 * s * x t) ≤
      B + 2 * ∑ i : Fin d, r i * A i - 2 * s * ∑ t ∈ X, x t := by
    have hlin : ∑ t ∈ X, (∑ i : Fin d, r i * (t i : ℝ)) * x t ≤ ∑ i : Fin d, r i * A i := by
      calc ∑ t ∈ X, (∑ i : Fin d, r i * (t i : ℝ)) * x t
          = ∑ i : Fin d, r i * ∑ t ∈ X, (t i : ℝ) * x t := by
            simp_rw [Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
        _ ≤ ∑ i : Fin d, r i * A i :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hA i) (hr i).le
    have hsplit : ∑ t ∈ X, ((x t) ^ 2 + 2 * (∑ i : Fin d, r i * (t i : ℝ)) * x t - 2 * s * x t) =
        (∑ t ∈ X, (x t) ^ 2) + 2 * (∑ t ∈ X, (∑ i : Fin d, r i * (t i : ℝ)) * x t) -
          2 * s * ∑ t ∈ X, x t := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, mul_assoc]
    linarith
  have hsq : ∑ t ∈ X, ((x t) ^ 2 + 2 * (∑ i : Fin d, r i * (t i : ℝ)) * x t - 2 * s * x t) =
      ∑ t ∈ X, ((x t - w t) ^ 2 - (w t) ^ 2) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    dsimp only [w]; ring
  have hterm_ge : ∀ t ∈ X,
      (if 0 ≤ w t then -(s ^ 2) else 0) ≤ (x t - w t) ^ 2 - (w t) ^ 2 := by
    intro t ht
    have hxt : 0 ≤ x t := hx t ht
    split_ifs with hw
    · have hw_le : w t ≤ s := by
        have hsum_nn : 0 ≤ ∑ i : Fin d, r i * (t i : ℝ) :=
          Finset.sum_nonneg fun i _ ↦ mul_nonneg (hr i).le (Nat.cast_nonneg _)
        dsimp only [w]; linarith
      have hwsq : (w t) ^ 2 ≤ s ^ 2 := by nlinarith
      nlinarith [sq_nonneg (x t - w t)]
    · push Not at hw
      nlinarith [sq_nonneg (x t)]
  have hlow : -((S.card : ℝ) * s ^ 2) ≤ ∑ t ∈ X, ((x t - w t) ^ 2 - (w t) ^ 2) := by
    calc -((S.card : ℝ) * s ^ 2)
        = ∑ t ∈ X, (if 0 ≤ w t then -(s ^ 2) else 0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          dsimp only [S]; ring
      _ ≤ ∑ t ∈ X, ((x t - w t) ^ 2 - (w t) ^ 2) := Finset.sum_le_sum hterm_ge
  let Q : Finset (Fin d → ℕ) :=
    Fintype.piFinset fun i : Fin d ↦ Finset.range (Nat.floor (s / r i) + 1)
  have hSQ : S ⊆ Q := by
    intro t ht
    have hw : 0 ≤ w t := (Finset.mem_filter.mp ht).2
    rw [Fintype.mem_piFinset]; intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have hri_le : r i * (t i : ℝ) ≤ s := by
      have hle : r i * (t i : ℝ) ≤ ∑ j : Fin d, r j * (t j : ℝ) :=
        Finset.single_le_sum (fun j _ ↦ mul_nonneg (hr j).le (Nat.cast_nonneg _))
          (Finset.mem_univ i)
      dsimp only [w] at hw; linarith
    exact Nat.le_floor ((le_div_iff₀ (hr i)).mpr (by linarith))
  have hcardS : (S.card : ℝ) ≤ ∏ i : Fin d, (s / r i + 1) := by
    calc (S.card : ℝ) ≤ (Q.card : ℝ) := by exact_mod_cast Finset.card_le_card hSQ
      _ = ∏ i : Fin d, ((Nat.floor (s / r i) + 1 : ℕ) : ℝ) := by
          simp only [Q, Fintype.card_piFinset, Finset.card_range, Nat.cast_prod]
      _ ≤ ∏ i : Fin d, (s / r i + 1) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ Nat.cast_nonneg _) fun i _ ↦ ?_
          rw [Nat.cast_add, Nat.cast_one]
          exact add_le_add_left (Nat.floor_le (div_nonneg hs.le (hr i).le)) 1
  have hS_bound : -((∏ i : Fin d, (s / r i + 1)) * s ^ 2) ≤ -((S.card : ℝ) * s ^ 2) := by
    nlinarith [sq_nonneg s]
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < 2 * s)]
  linarith

/-- One-dimensional specialization (`ℓ = 3`) of the Section 4.3 optimization bound. -/
theorem section43_optimization_bound_one (X : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ t ∈ X, 0 ≤ x t)
    {r A B s : ℝ} (hr : 0 < r) (hA : ∑ t ∈ X, (t : ℝ) * x t ≤ A)
    (hB : ∑ t ∈ X, (x t) ^ 2 ≤ B) (hs : 0 < s) :
    ∑ t ∈ X, x t ≤ (B + 2 * r * A + s ^ 2 * (s / r + 1)) / (2 * s) := by
  classical
  let emb : ℕ ↪ (Fin 1 → ℕ) := ⟨fun t _ ↦ t, fun _ _ h ↦ congr_fun h 0⟩
  let X' : Finset (Fin 1 → ℕ) := X.map emb
  have hbound := section43_optimization_bound X' (fun f ↦ x (f 0))
    (fun f hf ↦ by rcases Finset.mem_map.mp hf with ⟨t, ht, rfl⟩; exact hx t ht)
    (fun _ ↦ r) (fun _ ↦ A) (fun _ ↦ hr)
    (fun _ ↦ by
      rw [Finset.sum_map]
      exact hA)
    (B := B) (s := s) (by rw [Finset.sum_map]; exact hB) hs
  rw [Finset.sum_map, Fin.sum_univ_one, Fin.prod_univ_one] at hbound
  have hbound' : ∑ t ∈ X, x t ≤ (B + 2 * (r * A) + s ^ 2 * (s / r + 1)) / (2 * s) := hbound
  rwa [← mul_assoc] at hbound'

end Optimization

/-! ### 3. Path Trees `P_r`, Star `K_{1,3}`, and Deterministic Isolated-Tree Packing -/

section TreePacking

/-- Every path graph `SimpleGraph.pathGraph r` with `r ≥ 1` is a tree. -/
theorem isTree_pathGraph {r : ℕ} (hr : 1 ≤ r) : (SimpleGraph.pathGraph r).IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.connected_pathGraph.mpr (by omega), ?_⟩
  have hcard : Nat.card (SimpleGraph.pathGraph r).edgeSet = r - 1 := by
    let f : Fin (r - 1) → (SimpleGraph.pathGraph r).edgeSet := fun i ↦
      ⟨s(⟨i.1, by omega⟩, ⟨i.1 + 1, by omega⟩),
        (SimpleGraph.pathGraph_adj).mpr (Or.inl rfl)⟩
    have hf_bij : Function.Bijective f := by
      refine ⟨?_, ?_⟩
      · intro i j hij
        have heq := congrArg Subtype.val hij
        simp only [f, Sym2.eq_iff, Fin.mk.injEq] at heq
        rcases heq with ⟨h, _⟩ | ⟨h1, h2⟩ <;> exact Fin.ext (by omega)
      · rintro ⟨e, he⟩
        induction e using Sym2.ind with | _ u v =>
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj] at he
        have hu : u.1 < r := u.2
        have hv : v.1 < r := v.2
        rcases he with huv | hvu
        · refine ⟨⟨u.1, by omega⟩, Subtype.ext ?_⟩
          simp only [f, Sym2.eq_iff, Fin.ext_iff]; left; exact ⟨trivial, huv⟩
        · refine ⟨⟨v.1, by omega⟩, Subtype.ext ?_⟩
          simp only [f, Sym2.eq_iff, Fin.ext_iff]; right; exact ⟨trivial, hvu⟩
    rw [← Nat.card_fin (r - 1)]
    exact (Nat.card_congr (Equiv.ofBijective f hf_bij)).symm
  rw [hcard, Nat.card_fin]; omega

/-- The 4-vertex path `P_4` and the 4-vertex star `K_{1,3}` are non-isomorphic (maximum degree 2 vs
3). -/
theorem isEmpty_pathGraph_four_iso_starGraph :
    IsEmpty (SimpleGraph.pathGraph 4 ≃g SimpleGraph.starGraph (0 : Fin 4)) := by
  refine ⟨fun φ ↦ ?_⟩
  have hdeg_star : (SimpleGraph.starGraph (0 : Fin 4)).degree 0 = 3 := by
    rw [SimpleGraph.degree_starGraph_center]; decide
  have hdeg_eq : (SimpleGraph.pathGraph 4).degree (φ.symm 0) =
      (SimpleGraph.starGraph (0 : Fin 4)).degree 0 := by
    have h := (φ.degree_eq (φ.symm 0)).symm
    rw [RelIso.apply_symm_apply] at h; exact h
  have hdeg_path : (SimpleGraph.pathGraph 4).degree (φ.symm 0) = 3 := hdeg_eq.trans hdeg_star
  have hle2 : ∀ v : Fin 4, (SimpleGraph.pathGraph 4).degree v ≤ 2 := by decide
  have := hle2 (φ.symm 0); omega

private lemma ncard_iUnion_le {α ι : Type*} [Fintype ι] (f : ι → Set α) :
    (⋃ i : ι, f i).ncard ≤ ∑ i : ι, (f i).ncard := by
  classical
  have haux : ∀ s : Finset ι, (⋃ i ∈ s, f i).ncard ≤ ∑ i ∈ s, (f i).ncard := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
  simpa using haux Finset.univ

private noncomputable def isolatedCopyFinset {V : Type*} [Fintype V] {r : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph V) : Finset (Finset V) := by
  classical
  exact (Finset.univ.powersetCard r).filter fun S : Finset V ↦
    Nonempty (G.induce (S : Set V) ≃g H) ∧
      Disjoint ((⊤ : SimpleGraph V).between (S : Set V) (S : Set V)ᶜ).edgeSet G.edgeSet

private lemma card_isolatedCopyFinset {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph V) :
    (isolatedCopyFinset H G).card = isolatedCopyCount H G := by
  classical
  rw [isolatedCopyCount_def, ← Set.ncard_coe_finset]
  congr 1; ext S; simp [isolatedCopyFinset, Finset.mem_powersetCard]

private lemma mem_isolatedCopyFinset {V : Type*} [Fintype V] {r : ℕ}
    (H : SimpleGraph (Fin r)) (G : SimpleGraph V) (S : Finset V) :
    S ∈ isolatedCopyFinset H G ↔
      S.card = r ∧ Nonempty (G.induce (S : Set V) ≃g H) ∧
        Disjoint ((⊤ : SimpleGraph V).between (S : Set V) (S : Set V)ᶜ).edgeSet G.edgeSet := by
  classical
  simp [isolatedCopyFinset, Finset.mem_powersetCard]

private lemma subset_of_mem_isolatedCopyFinset_inter {V : Type*} [Fintype V]
    {r₁ r₂ : ℕ} {H₁ : SimpleGraph (Fin r₁)} {H₂ : SimpleGraph (Fin r₂)} {G : SimpleGraph V}
    (hH₁ : H₁.Connected) {S₁ S₂ : Finset V}
    (hS₁ : S₁ ∈ isolatedCopyFinset H₁ G) (hS₂ : S₂ ∈ isolatedCopyFinset H₂ G)
    {x : V} (hx₁ : x ∈ S₁) (hx₂ : x ∈ S₂) : S₁ ⊆ S₂ := by
  obtain ⟨_, ⟨φ₁⟩, _⟩ := (mem_isolatedCopyFinset H₁ G S₁).mp hS₁
  obtain ⟨_, _, hdisj₂⟩ := (mem_isolatedCopyFinset H₂ G S₂).mp hS₂
  intro y hy₁
  obtain ⟨w⟩ := (φ₁.symm.connected_iff.mp hH₁) ⟨x, hx₁⟩ ⟨y, hy₁⟩
  have hwalk : ∀ {a b : (S₁ : Set V)} (p : (G.induce (S₁ : Set V)).Walk a b),
      a.1 ∈ S₂ → b.1 ∈ S₂ := fun p ha₂ ↦ by
    induction p with
    | nil => exact ha₂
    | @cons a z _ hadj _ ih =>
      apply ih; by_contra hz₂
      have he_bet : s(a.1, z.1) ∈
          ((⊤ : SimpleGraph V).between (S₂ : Set V) (S₂ : Set V)ᶜ).edgeSet := by
        rw [SimpleGraph.mem_edgeSet, SimpleGraph.between_adj]
        exact ⟨fun h ↦ hz₂ (h ▸ ha₂), Or.inl ⟨ha₂, hz₂⟩⟩
      exact Set.disjoint_left.mp hdisj₂ he_bet hadj
  exact hwalk w hx₂

private lemma disjoint_of_isolatedCopyFinset_ne {V : Type*} [Fintype V]
    {m : ℕ} {r : Fin m → ℕ} {T : ∀ j : Fin m, SimpleGraph (Fin (r j))}
    (hconn : ∀ j, (T j).Connected)
    (hnoniso : Pairwise fun j₁ j₂ ↦ IsEmpty (T j₁ ≃g T j₂))
    {G : SimpleGraph V} {j₁ j₂ : Fin m} {S₁ S₂ : Finset V}
    (hS₁ : S₁ ∈ isolatedCopyFinset (T j₁) G) (hS₂ : S₂ ∈ isolatedCopyFinset (T j₂) G)
    (hne : j₁ ≠ j₂ ∨ S₁ ≠ S₂) : Disjoint S₁ S₂ := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have h12 : S₁ ⊆ S₂ := subset_of_mem_isolatedCopyFinset_inter (hconn j₁) hS₁ hS₂ hx₁ hx₂
  have h21 : S₂ ⊆ S₁ := subset_of_mem_isolatedCopyFinset_inter (hconn j₂) hS₂ hS₁ hx₂ hx₁
  have hEq : S₁ = S₂ := Finset.Subset.antisymm h12 h21
  rcases hne with hj | hS
  · obtain ⟨_, ⟨φ₁⟩, _⟩ := (mem_isolatedCopyFinset (T j₁) G S₁).mp hS₁
    obtain ⟨_, ⟨φ₂⟩, _⟩ := (mem_isolatedCopyFinset (T j₂) G S₂).mp hS₂
    exact (hnoniso hj).false (φ₁.symm.trans ((hEq ▸ φ₂) : G.induce (S₁ : Set V) ≃g T j₂))
  · exact hS hEq

private lemma spanningCoe_induce_disjoint {V : Type*} {G : SimpleGraph V} {S₁ S₂ : Finset V}
    (hdisj : Disjoint S₁ S₂) :
    Disjoint (G.induce (S₁ : Set V)).spanningCoe (G.induce (S₂ : Set V)).spanningCoe := by
  rw [SimpleGraph.disjoint_left]
  intro u v h₁ h₂
  rw [SimpleGraph.map_adj] at h₁ h₂
  rcases h₁ with ⟨a₁, _, _, rfl, _⟩
  rcases h₂ with ⟨a₂, _, _, ha, _⟩
  have ha' : (a₂ : V) = (a₁ : V) := ha
  exact Finset.disjoint_left.mp hdisj a₁.2 (ha' ▸ a₂.2)

private lemma ncard_edgeSet_spanningCoe_induce_of_iso {V : Type*} {r : ℕ}
    {H : SimpleGraph (Fin r)} {G : SimpleGraph V} {S : Finset V}
    (φ : G.induce (S : Set V) ≃g H) :
    (G.induce (S : Set V)).spanningCoe.edgeSet.ncard = H.edgeSet.ncard := by
  rw [SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _ (Function.Embedding.injective _),
    ← Nat.card_coe_set_eq, Nat.card_congr φ.mapEdgeSet, Nat.card_coe_set_eq]

private lemma iso_connectedComponent_count_eq {V : Type*} {r : ℕ}
    {H₁ H₂ : SimpleGraph V} (φ : H₁ ≃g H₂) (T : SimpleGraph (Fin r)) :
    {c : H₁.ConnectedComponent | Nonempty (c.toSimpleGraph ≃g T)}.ncard =
      {c : H₂.ConnectedComponent | Nonempty (c.toSimpleGraph ≃g T)}.ncard := by
  let f : H₁.ConnectedComponent ≃ H₂.ConnectedComponent :=
    { toFun := ConnectedComponent.map φ.toHom
      invFun := ConnectedComponent.map φ.symm.toHom
      left_inv := fun c ↦ by
        rw [ConnectedComponent.map_comp]
        have hcomp : φ.symm.toHom.comp φ.toHom = SimpleGraph.Hom.id := by
          ext v; exact φ.symm_apply_apply v
        rw [hcomp, ConnectedComponent.map_id]
      right_inv := fun c ↦ by
        rw [ConnectedComponent.map_comp]
        have hcomp : φ.toHom.comp φ.symm.toHom = SimpleGraph.Hom.id := by
          ext v; exact φ.apply_symm_apply v
        rw [hcomp, ConnectedComponent.map_id] }
  have hcomp_iso (c : H₁.ConnectedComponent) : c.toSimpleGraph ≃g (f c).toSimpleGraph := by
    have hmem : ∀ v : V, v ∈ c.supp ↔ φ v ∈ (f c).supp := fun v ↦ by
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff]
      change H₁.connectedComponentMk v = c ↔ H₂.connectedComponentMk (φ.toHom v) = f c
      rw [← ConnectedComponent.map_mk φ.toHom v]
      exact f.injective.eq_iff.symm
    refine {
      toEquiv :=
        { toFun := fun x ↦ ⟨φ x.1, (hmem x.1).mp x.2⟩
          invFun := fun y ↦ ⟨φ.symm y.1, (hmem (φ.symm y.1)).mpr (by simp)⟩
          left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1) }
      map_rel_iff' := fun {a b} ↦ by
        simp only [ConnectedComponent.toSimpleGraph_adj, Equiv.coe_fn_mk]
        exact φ.map_adj_iff }
  have hbij : Set.BijOn f
      {c : H₁.ConnectedComponent | Nonempty (c.toSimpleGraph ≃g T)}
      {c : H₂.ConnectedComponent | Nonempty (c.toSimpleGraph ≃g T)} := by
    refine ⟨fun c hc ↦ ?_, f.injective.injOn, fun d hd ↦ ?_⟩
    · obtain ⟨ψ⟩ := hc; exact ⟨(hcomp_iso c).symm.trans ψ⟩
    · obtain ⟨ψ⟩ := hd
      refine ⟨f.symm d, ⟨(hcomp_iso (f.symm d)).trans ?_⟩, f.apply_symm_apply d⟩
      rw [f.apply_symm_apply]; exact ψ
  exact Set.ncard_congr (fun c _ ↦ f c) (fun _ hc ↦ hbij.mapsTo hc)
    (fun _ _ _ _ h ↦ f.injective h) (fun d hd ↦ by
      obtain ⟨c, hc, hfc⟩ := hbij.surjOn hd; exact ⟨c, hc, hfc⟩)

/-- **Deterministic isolated-tree box packing lower bound**: given `m` pairwise non-isomorphic
trees `T j` of orders `r j ≥ 2` and box dimensions `ξ : Fin m → ℕ`, let
`M = (∏ j, (ξ j + 1)) - 1`. If `G` contains at least `M * ξ j` isolated copies of each `T j`, and
for some `j₀` strictly more than `M * ξ j₀ + ∑ j, ξ j * (r j - 1)` isolated copies of `T j₀`, then
`M ≤ maxNonIsoColors G`. -/
theorem le_maxNonIsoColors_of_isolatedCopyCount_box {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} {r : Fin m → ℕ} (hr : ∀ j, 2 ≤ r j)
    {T : ∀ j : Fin m, SimpleGraph (Fin (r j))}
    (hT : ∀ j, (T j).IsTree) (hnoniso : Pairwise fun j₁ j₂ ↦ IsEmpty (T j₁ ≃g T j₂))
    {G : SimpleGraph V} (ξ : Fin m → ℕ)
    (hcap : ∀ j, ((∏ i : Fin m, (ξ i + 1)) - 1) * ξ j ≤ isolatedCopyCount (T j) G)
    (hrem : ∃ j₀ : Fin m, ((∏ i : Fin m, (ξ i + 1)) - 1) * ξ j₀ +
      ∑ j : Fin m, ξ j * (r j - 1) < isolatedCopyCount (T j₀) G) :
    (∏ j : Fin m, (ξ j + 1)) - 1 ≤ maxNonIsoColors G := by
  classical
  set M : ℕ := (∏ j : Fin m, (ξ j + 1)) - 1
  have hT_edges (j : Fin m) : (T j).edgeSet.ncard = r j - 1 := by
    have he := (hT j).ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at he; omega
  let Box : Finset (Fin m → ℕ) :=
    (Fintype.piFinset fun j : Fin m ↦ Finset.range (ξ j + 1)).erase 0
  have hzero_mem : (0 : Fin m → ℕ) ∈ Fintype.piFinset fun j : Fin m ↦ Finset.range (ξ j + 1) := by
    rw [Fintype.mem_piFinset]; intro j; simp
  have hBox_card : Box.card = M := by
    simp [Box, Finset.card_erase_of_mem hzero_mem, Fintype.card_piFinset, M]
  let eBox : Fin M ≃ Box := (Fintype.equivFinOfCardEq (by simp [hBox_card])).symm
  have ht_le (idx : Fin M) (j : Fin m) : (eBox idx).1 j ≤ ξ j := by
    have hmem := Finset.mem_of_mem_erase (eBox idx).2
    have hlt := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hmem) j)
    omega
  have ht_nz (idx : Fin M) : ∃ j : Fin m, 0 < (eBox idx).1 j := by
    have hne : (eBox idx).1 ≠ 0 := Finset.ne_of_mem_erase (eBox idx).2
    by_contra! hall
    exact hne (funext fun j ↦ Nat.eq_zero_of_le_zero (hall j))
  have hpick_ex (j : Fin m) : Nonempty (Fin M × Fin (ξ j) ↪ isolatedCopyFinset (T j) G) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_coe,
      card_isolatedCopyFinset]
    exact hcap j
  let pick (j : Fin m) : Fin M × Fin (ξ j) ↪ isolatedCopyFinset (T j) G :=
    Classical.choice (hpick_ex j)
  let U (idx : Fin M) (j : Fin m) (k : Fin ((eBox idx).1 j)) : Finset V :=
    (pick j (idx, Fin.castLE (ht_le idx j) k)).1
  have hU_mem (idx : Fin M) (j : Fin m) (k : Fin ((eBox idx).1 j)) :
      U idx j k ∈ isolatedCopyFinset (T j) G :=
    (pick j (idx, Fin.castLE (ht_le idx j) k)).2
  have hU_disj {idx₁ idx₂ : Fin M} {j₁ j₂ : Fin m}
      {k₁ : Fin ((eBox idx₁).1 j₁)} {k₂ : Fin ((eBox idx₂).1 j₂)}
      (hne : j₁ ≠ j₂ ∨ idx₁ ≠ idx₂ ∨ (k₁ : ℕ) ≠ (k₂ : ℕ)) :
      Disjoint (U idx₁ j₁ k₁) (U idx₂ j₂ k₂) := by
    refine disjoint_of_isolatedCopyFinset_ne (fun j ↦ (hT j).connected) hnoniso
      (hU_mem idx₁ j₁ k₁) (hU_mem idx₂ j₂ k₂) ?_
    by_cases hj : j₁ = j₂
    · subst hj; right; intro hEq
      have hinj := (pick j₁).injective (Subtype.ext hEq)
      have hidx := congrArg Prod.fst hinj
      have hk := congrArg (fun p : Fin M × Fin (ξ j₁) ↦ p.2.1) hinj
      rcases hne with h | h | h
      · exact h rfl
      · exact h hidx
      · exact h hk
    · exact Or.inl hj
  let H (idx : Fin M) : SimpleGraph V :=
    ⨆ (j : Fin m) (k : Fin ((eBox idx).1 j)), (G.induce (U idx j k : Set V)).spanningCoe
  have hH_le (idx : Fin M) : H idx ≤ G :=
    iSup_le fun j ↦ iSup_le fun k ↦ SimpleGraph.spanningCoe_induce_le G _
  have hH_ne (idx : Fin M) : H idx ≠ ⊥ := by
    obtain ⟨j, hj⟩ := ht_nz idx
    let k : Fin ((eBox idx).1 j) := ⟨0, hj⟩
    obtain ⟨_, ⟨φ⟩, _⟩ := (mem_isolatedCopyFinset (T j) G (U idx j k)).mp (hU_mem idx j k)
    have hedge_pos : 0 < (G.induce (U idx j k : Set V)).spanningCoe.edgeSet.ncard := by
      rw [ncard_edgeSet_spanningCoe_induce_of_iso φ, hT_edges j]; have := hr j; omega
    intro hbot
    have hsub : (G.induce (U idx j k : Set V)).spanningCoe ≤ H idx :=
      le_iSup_of_le j (le_iSup_of_le k le_rfl)
    rw [hbot, le_bot_iff] at hsub
    rw [hsub, SimpleGraph.edgeSet_bot, Set.ncard_empty] at hedge_pos
    omega
  have hH_disj : Pairwise (Disjoint on H) := by
    intro idx₁ idx₂ hne
    change Disjoint (H idx₁) (H idx₂)
    rw [SimpleGraph.disjoint_left]
    intro u v h₁ h₂
    simp only [H, SimpleGraph.iSup_adj] at h₁ h₂
    rcases h₁ with ⟨j₁, k₁, h₁⟩; rcases h₂ with ⟨j₂, k₂, h₂⟩
    exact SimpleGraph.disjoint_left.mp
      (spanningCoe_induce_disjoint (hU_disj (Or.inr (Or.inl hne)))) u v h₁ h₂
  have hH_induce_eq (idx : Fin M) (j : Fin m) (k : Fin ((eBox idx).1 j)) :
      (H idx).induce (U idx j k : Set V) = G.induce (U idx j k : Set V) := by
    ext a b; refine ⟨fun h ↦ hH_le idx h, fun h ↦ ?_⟩
    simp only [SimpleGraph.induce_adj, H, SimpleGraph.iSup_adj]
    exact ⟨j, k, (SimpleGraph.map_adj _ _ _ _).mpr ⟨a, b, h, rfl, rfl⟩⟩
  have hH_no_cross (idx : Fin M) (j : Fin m) (k : Fin ((eBox idx).1 j)) {u v : V}
      (hu : u ∈ U idx j k) (hv : v ∉ U idx j k) : ¬ (H idx).Adj u v := by
    intro hadj
    have hG : G.Adj u v := hH_le idx hadj
    obtain ⟨_, _, hdisj⟩ := (mem_isolatedCopyFinset (T j) G (U idx j k)).mp (hU_mem idx j k)
    have hbet : s(u, v) ∈ ((⊤ : SimpleGraph V).between
        (U idx j k : Set V) (U idx j k : Set V)ᶜ).edgeSet := by
      rw [SimpleGraph.mem_edgeSet, SimpleGraph.between_adj]
      exact ⟨fun h ↦ hv (h ▸ hu), Or.inl ⟨hu, hv⟩⟩
    exact Set.disjoint_left.mp hdisj hbet hG
  have hH_comp_supp (idx : Fin M) (j : Fin m) (k : Fin ((eBox idx).1 j)) {v : V}
      (hv : v ∈ U idx j k) :
      ((H idx).connectedComponentMk v).supp = (U idx j k : Set V) := by
    obtain ⟨_, ⟨φ⟩, _⟩ := (mem_isolatedCopyFinset (T j) G (U idx j k)).mp (hU_mem idx j k)
    have hconn : ((H idx).induce (U idx j k : Set V)).Connected := by
      rw [hH_induce_eq idx j k]; exact φ.symm.connected_iff.mp (hT j).connected
    ext w
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, SetLike.mem_coe]
    refine ⟨fun hreach ↦ ?_, fun hw ↦ ?_⟩
    · obtain ⟨p⟩ := hreach
      have hstay : ∀ {a b : V} (q : (H idx).Walk a b), a ∈ U idx j k → b ∈ U idx j k := by
        intro a b q ha
        induction q with
        | nil => exact ha
        | @cons a z _ hadj _ ih =>
          apply ih; by_contra hz; exact hH_no_cross idx j k ha hz hadj
      exact hstay p.reverse hv
    · obtain ⟨p⟩ := hconn ⟨w, hw⟩ ⟨v, hv⟩
      exact ⟨p.map (SimpleGraph.Embedding.induce (U idx j k : Set V)).toHom⟩
  have hH_comp_count (idx : Fin M) (j : Fin m) :
      {c : (H idx).ConnectedComponent | Nonempty (c.toSimpleGraph ≃g T j)}.ncard =
        (eBox idx).1 j := by
    have hneU (k : Fin ((eBox idx).1 j)) : (U idx j k).Nonempty := by
      have hcard := ((mem_isolatedCopyFinset (T j) G (U idx j k)).mp (hU_mem idx j k)).1
      have := hr j; exact Finset.card_pos.mp (by omega)
    let f : Fin ((eBox idx).1 j) → (H idx).ConnectedComponent := fun k ↦
      (H idx).connectedComponentMk (hneU k).choose
    have hf_supp (k : Fin ((eBox idx).1 j)) : (f k).supp = (U idx j k : Set V) :=
      hH_comp_supp idx j k (hneU k).choose_spec
    have hf_iso (k : Fin ((eBox idx).1 j)) : Nonempty ((f k).toSimpleGraph ≃g T j) := by
      obtain ⟨_, ⟨φ⟩, _⟩ := (mem_isolatedCopyFinset (T j) G (U idx j k)).mp (hU_mem idx j k)
      let ψ : (f k).toSimpleGraph ≃g (H idx).induce (U idx j k : Set V) :=
        { toEquiv := Equiv.subtypeEquivRight fun v ↦ by rw [← hf_supp k]; rfl
          map_rel_iff' := Iff.rfl }
      exact ⟨ψ.trans (by rw [hH_induce_eq idx j k]; exact φ)⟩
    have hf_inj : Function.Injective f := by
      intro k₁ k₂ hEq
      have hsupp : (U idx j k₁ : Set V) = (U idx j k₂ : Set V) := by
        rw [← hf_supp k₁, ← hf_supp k₂, hEq]
      by_contra hne
      have hdisj := hU_disj (idx₁ := idx) (idx₂ := idx) (j₁ := j) (j₂ := j) (k₁ := k₁) (k₂ := k₂)
        (Or.inr (Or.inr fun h ↦ hne (Fin.ext h)))
      have hmem := (hneU k₁).choose_spec
      exact Finset.disjoint_left.mp hdisj hmem (show (hneU k₁).choose ∈ (U idx j k₂ : Set V) from
        hsupp ▸ hmem)
    have hrange : Set.range f =
        {c : (H idx).ConnectedComponent | Nonempty (c.toSimpleGraph ≃g T j)} := by
      ext c; refine ⟨?_, ?_⟩
      · rintro ⟨k, rfl⟩; exact hf_iso k
      · rintro ⟨ψ⟩
        have hT_ne : ∃ a b : Fin (r j), (T j).Adj a b := by
          have hedge_pos : 0 < (T j).edgeSet.ncard := by rw [hT_edges j]; have := hr j; omega
          obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero hedge_pos.ne'
          induction e using Sym2.ind with | _ a b => exact ⟨a, b, he⟩
        obtain ⟨a, b, hab⟩ := hT_ne
        have hadj : (H idx).Adj (ψ.symm a).1 (ψ.symm b).1 :=
          (c.toSimpleGraph_adj _ _).mp (ψ.symm.map_adj_iff.mpr hab)
        simp only [H, SimpleGraph.iSup_adj, SimpleGraph.map_adj] at hadj
        rcases hadj with ⟨j', k', x, _, _, hx, _⟩
        have hca : c = (H idx).connectedComponentMk (ψ.symm a).1 :=
          ((c.mem_supp_iff _).mp (ψ.symm a).2).symm
        have hcsupp : c.supp = (U idx j' k' : Set V) := by
          rw [hca]; exact hH_comp_supp idx j' k' (hx ▸ x.2)
        obtain ⟨_, ⟨φ'⟩, _⟩ := (mem_isolatedCopyFinset (T j') G (U idx j' k')).mp (hU_mem idx j' k')
        let ψ₁ : c.toSimpleGraph ≃g (H idx).induce (U idx j' k' : Set V) :=
          { toEquiv := Equiv.subtypeEquivRight fun v ↦ by rw [← hcsupp]; rfl
            map_rel_iff' := Iff.rfl }
        have hiso' : c.toSimpleGraph ≃g T j' :=
          ψ₁.trans (by rw [hH_induce_eq idx j' k']; exact φ')
        have hj' : j' = j := by
          by_contra hne; exact (hnoniso hne).false (hiso'.symm.trans ψ)
        subst hj'
        refine ⟨k', ?_⟩
        have hv : (hneU k').choose ∈ c.supp := hcsupp.symm ▸ (hneU k').choose_spec
        exact (c.mem_supp_iff _).mp hv
    rw [← hrange, Set.ncard_range_of_injective hf_inj, Nat.card_fin]
  have hH_noniso : Pairwise fun idx₁ idx₂ : Fin M ↦ IsEmpty (H idx₁ ≃g H idx₂) := by
    intro idx₁ idx₂ hne
    refine ⟨fun φ ↦ hne (eBox.injective (Subtype.ext (funext fun j ↦ ?_)))⟩
    rw [← hH_comp_count idx₁ j, ← hH_comp_count idx₂ j]
    exact iso_connectedComponent_count_eq φ (T j)
  have hH_edges_le (idx : Fin M) : (H idx).edgeSet.ncard ≤ ∑ j : Fin m, ξ j * (r j - 1) := by
    have hsub : (H idx).edgeSet ⊆
        ⋃ (j : Fin m), ⋃ (k : Fin ((eBox idx).1 j)),
          (G.induce (U idx j k : Set V)).spanningCoe.edgeSet := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      simp only [SimpleGraph.mem_edgeSet, H, SimpleGraph.iSup_adj] at he
      rcases he with ⟨j, k, hjk⟩
      exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨k, hjk⟩⟩
    calc (H idx).edgeSet.ncard
        ≤ (⋃ j : Fin m, ⋃ k : Fin ((eBox idx).1 j),
            (G.induce (U idx j k : Set V)).spanningCoe.edgeSet).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ ≤ ∑ j : Fin m, (⋃ k : Fin ((eBox idx).1 j),
            (G.induce (U idx j k : Set V)).spanningCoe.edgeSet).ncard :=
          ncard_iUnion_le _
      _ ≤ ∑ j : Fin m, ∑ k : Fin ((eBox idx).1 j),
            (G.induce (U idx j k : Set V)).spanningCoe.edgeSet.ncard :=
          Finset.sum_le_sum fun _ _ ↦ ncard_iUnion_le _
      _ = ∑ j : Fin m, (eBox idx).1 j * (r j - 1) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hterm : ∀ k : Fin ((eBox idx).1 j),
              (G.induce (U idx j k : Set V)).spanningCoe.edgeSet.ncard = r j - 1 := fun k ↦ by
            obtain ⟨_, ⟨φ⟩, _⟩ := (mem_isolatedCopyFinset (T j) G (U idx j k)).mp (hU_mem idx j k)
            rw [ncard_edgeSet_spanningCoe_induce_of_iso φ, hT_edges j]
          rw [Finset.sum_congr rfl fun k _ ↦ hterm k, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul]
      _ ≤ ∑ j : Fin m, ξ j * (r j - 1) :=
          Finset.sum_le_sum fun j _ ↦ Nat.mul_le_mul_right _ (ht_le idx j)
  obtain ⟨j₀, hj₀⟩ := hrem
  let used₀ : Finset (Finset V) :=
    (Finset.univ : Finset (Fin M × Fin (ξ j₀))).image fun p ↦ (pick j₀ p).1
  let unused₀ : Finset (Finset V) := isolatedCopyFinset (T j₀) G \ used₀
  have hunused_card : ∑ j : Fin m, ξ j * (r j - 1) < unused₀.card := by
    have hused_le : used₀.card ≤ M * ξ j₀ := by
      calc used₀.card ≤ (Finset.univ : Finset (Fin M × Fin (ξ j₀))).card := Finset.card_image_le
        _ = M * ξ j₀ := by simp
    have hsdiff : (isolatedCopyFinset (T j₀) G).card - used₀.card ≤ unused₀.card :=
      Finset.le_card_sdiff used₀ (isolatedCopyFinset (T j₀) G)
    rw [card_isolatedCopyFinset] at hsdiff
    omega
  have hunused_sub_rem : ∀ S ∈ unused₀,
      (G.induce (S : Set V)).spanningCoe.edgeSet ⊆ (G \ ⨆ idx, H idx).edgeSet := by
    intro S hS e he
    have hS_mem : S ∈ isolatedCopyFinset (T j₀) G := (Finset.mem_sdiff.mp hS).1
    have hS_not : S ∉ used₀ := (Finset.mem_sdiff.mp hS).2
    induction e using Sym2.ind with | _ u v =>
    rw [SimpleGraph.mem_edgeSet, SimpleGraph.sdiff_adj, SimpleGraph.iSup_adj]
    refine ⟨SimpleGraph.spanningCoe_induce_le G (S : Set V) he, ?_⟩
    rintro ⟨idx, hadj⟩
    simp only [H, SimpleGraph.iSup_adj] at hadj
    rcases hadj with ⟨j, k, hjk⟩
    have hne : j₀ ≠ j ∨ S ≠ U idx j k := by
      by_cases hj : j₀ = j
      · subst hj; right; intro hEq
        exact hS_not (Finset.mem_image.mpr ⟨(idx, Fin.castLE (ht_le idx j₀) k),
          Finset.mem_univ _, hEq.symm⟩)
      · exact Or.inl hj
    have hdisj := disjoint_of_isolatedCopyFinset_ne (fun i ↦ (hT i).connected) hnoniso
      hS_mem (hU_mem idx j k) hne
    exact SimpleGraph.disjoint_left.mp (spanningCoe_induce_disjoint hdisj) u v he hjk
  have hrem_edges : unused₀.card ≤ (G \ ⨆ idx, H idx).edgeSet.ncard := by
    have hchoose_edge : ∀ S ∈ unused₀, ∃ e : Sym2 V,
        e ∈ (G.induce (S : Set V)).spanningCoe.edgeSet := fun S hS ↦ by
      have hS_mem := (Finset.mem_sdiff.mp hS).1
      obtain ⟨_, ⟨φ⟩, _⟩ := (mem_isolatedCopyFinset (T j₀) G S).mp hS_mem
      have hpos : 0 < (G.induce (S : Set V)).spanningCoe.edgeSet.ncard := by
        rw [ncard_edgeSet_spanningCoe_induce_of_iso φ, hT_edges j₀]; have := hr j₀; omega
      exact Set.nonempty_of_ncard_ne_zero hpos.ne'
    let pickE : unused₀ → Sym2 V := fun S ↦ (hchoose_edge S.1 S.2).choose
    have hpickE_mem (S : unused₀) : pickE S ∈ (G.induce (S.1 : Set V)).spanningCoe.edgeSet :=
      (hchoose_edge S.1 S.2).choose_spec
    have hpickE_inj : Function.Injective pickE := by
      intro S₁ S₂ hEq
      by_contra hne
      have hdisj := disjoint_of_isolatedCopyFinset_ne (fun i ↦ (hT i).connected) hnoniso
        (Finset.mem_sdiff.mp S₁.2).1 (Finset.mem_sdiff.mp S₂.2).1
        (Or.inr fun h ↦ hne (Subtype.ext h))
      have h1 := hpickE_mem S₁
      have h2 := hEq ▸ hpickE_mem S₂
      exact Set.disjoint_left.mp
        (SimpleGraph.disjoint_edgeSet.mpr (spanningCoe_induce_disjoint hdisj)) h1 h2
    calc unused₀.card = (Set.range pickE).ncard := by
          rw [Set.ncard_range_of_injective hpickE_inj, Nat.card_eq_fintype_card, Fintype.card_coe]
      _ ≤ (G \ ⨆ idx, H idx).edgeSet.ncard :=
          Set.ncard_le_ncard (fun e ⟨S, hS⟩ ↦ hS ▸ hunused_sub_rem S.1 S.2 (hpickE_mem S))
            (Set.toFinite _)
  exact le_maxNonIsoColors_of_packing_lt_leftover_edges H hH_le hH_ne hH_disj hH_noniso
    (Or.inr fun idx ↦ lt_of_le_of_lt (hH_edges_le idx) (lt_of_lt_of_le hunused_card hrem_edges))

end TreePacking

/-! ### 4. Asymptotic Probability Helpers and General Lower Bound (All `k ≥ 2`) -/

section LowerBounds

/-- Intersection of finitely many a.a.s. events in `G(Fin n, p n)` holds a.a.s. -/
theorem tendsto_probReal_iInter_one {ι : Type*} [Finite ι] {p : ℕ → unitInterval}
    (E : ι → ∀ n : ℕ, Set (SimpleGraph (Fin n)))
    (hE : ∀ j : ι, Tendsto (fun n ↦ (G(Fin n, p n)).real (E j n)) Filter.atTop (nhds 1)) :
    Tendsto (fun n ↦ (G(Fin n, p n)).real (⋂ j : ι, E j n)) Filter.atTop (nhds 1) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hcompl_zero (j : ι) :
      Tendsto (fun n ↦ (G(Fin n, p n)).real (E j n)ᶜ) Filter.atTop (nhds 0) := by
    simp_rw [fun n ↦ probReal_compl_eq_one_sub (μ := G(Fin n, p n))
      (Set.toFinite (E j n)).measurableSet]
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hE j)
  have hsum_zero : Tendsto (fun n ↦ ∑ j : ι, (G(Fin n, p n)).real (E j n)ᶜ)
      Filter.atTop (nhds 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun j _ ↦ hcompl_zero j
  have hbad : Tendsto (fun n ↦ (G(Fin n, p n)).real (⋂ j : ι, E j n)ᶜ)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun n ↦ ?_) hsum_zero
    rw [Set.compl_iInter]
    have hEq : (⋃ j : ι, (E j n)ᶜ) = ⋃ j ∈ (Finset.univ : Finset ι), (E j n)ᶜ := by simp
    rw [hEq]; exact measureReal_biUnion_finset_le Finset.univ _
  have hcompl (n : ℕ) : (G(Fin n, p n)).real (⋂ j : ι, E j n) =
      1 - (G(Fin n, p n)).real (⋂ j : ι, E j n)ᶜ := by
    linarith [probReal_compl_eq_one_sub (μ := G(Fin n, p n))
      (Set.toFinite (⋂ j : ι, E j n)).measurableSet]
  simp_rw [hcompl]; simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hbad

/-- Intersection of two a.a.s. events in `G(Fin n, p n)` holds a.a.s. -/
theorem tendsto_probReal_inter_one {p : ℕ → unitInterval}
    {E₁ E₂ : ∀ n : ℕ, Set (SimpleGraph (Fin n))}
    (h₁ : Tendsto (fun n ↦ (G(Fin n, p n)).real (E₁ n)) Filter.atTop (nhds 1))
    (h₂ : Tendsto (fun n ↦ (G(Fin n, p n)).real (E₂ n)) Filter.atTop (nhds 1)) :
    Tendsto (fun n ↦ (G(Fin n, p n)).real (E₁ n ∩ E₂ n)) Filter.atTop (nhds 1) := by
  have h := tendsto_probReal_iInter_one (ι := Bool) (fun b n ↦ cond b (E₁ n) (E₂ n))
    (fun b ↦ by cases b <;> assumption)
  refine h.congr fun n ↦ congrArg (G(Fin n, p n)).real ?_
  ext G
  simp only [Set.mem_iInter, Bool.forall_bool, Bool.cond_false, Bool.cond_true, Set.mem_inter_iff]
  exact and_comm

/-- Monotonicity of a.a.s. events in `G(Fin n, p n)` along an eventual inclusion. -/
theorem tendsto_probReal_one_of_eventually_subset {p : ℕ → unitInterval}
    {E F : ∀ n : ℕ, Set (SimpleGraph (Fin n))}
    (hE : Tendsto (fun n ↦ (G(Fin n, p n)).real (E n)) Filter.atTop (nhds 1))
    (hsub : ∀ᶠ n : ℕ in Filter.atTop, E n ⊆ F n) :
    Tendsto (fun n ↦ (G(Fin n, p n)).real (F n)) Filter.atTop (nhds 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' hE tendsto_const_nhds
    (hsub.mono fun _ h ↦ measureReal_mono h (measure_ne_top _ _))
    (Eventually.of_forall fun n ↦ by
      have h := measureReal_mono (Set.subset_univ (F n)) (measure_ne_top (G(Fin n, p n)) _)
      rwa [probReal_univ] at h)

/-- From `p = o(n ^ (-(k + 1) / k))` (`k ≥ 2`), deduce `p = o(n⁻¹)`. -/
theorem isLittleO_inv_of_verySparse_hi {k : ℕ} (hk : 2 ≤ k) {p : ℕ → unitInterval}
    (hp_hi : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / (k : ℝ))))) :
    (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop] (fun n : ℕ ↦ (n : ℝ)⁻¹) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  refine hp_hi.trans_isBigO (Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _),
    Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le), ← Real.rpow_neg_one]
  refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
  rw [neg_le_neg_iff, one_le_div hk_pos]; linarith

/-- From `p = o(n ^ (-(k + 1) / k))` (`k ≥ 2`), deduce `n * p(n) → 0`. -/
theorem tendsto_np_zero_of_verySparse_hi {k : ℕ} (hk : 2 ≤ k) {p : ℕ → unitInterval}
    (hp_hi : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / (k : ℝ))))) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) Filter.atTop (nhds 0) :=
  (isLittleO_inv_of_verySparse_hi hk hp_hi).tendsto_div_nhds_zero.congr'
    (Eventually.of_forall fun _ ↦ by rw [div_inv_eq_mul, mul_comm])

/-- From `n ^ (-k / (k - 1)) = o(p)`, deduce `0 < p(n)` eventually. -/
theorem eventually_p_pos_of_verySparse_lo {k : ℕ} {p : ℕ → unitInterval}
    (hp_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ))) :
    ∀ᶠ n : ℕ in Filter.atTop, 0 < (p n : ℝ) := by
  filter_upwards [hp_lo.def one_pos, eventually_ge_atTop (1 : ℕ)] with n hpn hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), Real.norm_of_nonneg (p n).2.1,
    one_mul] at hpn
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) hpn

/-- Monomial divergence: if `n ^ (-k / (k - 1)) = o(p)`, `b > 0`, and
`a + (-k / (k - 1)) * b ≥ 0`, then `n ^ a * p(n) ^ b → +∞`. -/
theorem tendsto_rpow_mul_p_rpow_atTop {k : ℕ} {p : ℕ → unitInterval}
    (hp_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    {a b : ℝ} (hb : 0 < b) (hexp : 0 ≤ a + (-(k : ℝ) / ((k : ℝ) - 1)) * b) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ a * (p n : ℝ) ^ b) Filter.atTop Filter.atTop := by
  rw [tendsto_atTop]; intro M
  let K : ℝ := max (max M 1 ^ (1 / b)) 1
  have hK_pos : 0 < K := by positivity
  filter_upwards [hp_lo.def (inv_pos.mpr hK_pos), eventually_ge_atTop (1 : ℕ)] with n hpn hn1
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hn_pos.le _), Real.norm_of_nonneg (p n).2.1] at hpn
  have hpn_ge : K * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1)) ≤ (p n : ℝ) := by
    have := mul_le_mul_of_nonneg_left hpn hK_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul] at this
  have hK_pow : max M 1 ≤ K ^ b := by
    calc max M 1 = (max M 1 ^ (1 / b)) ^ b := by
          rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ max M 1), one_div_mul_cancel hb.ne',
            Real.rpow_one]
      _ ≤ K ^ b := Real.rpow_le_rpow (by positivity) (le_max_left _ _) hb.le
  calc M ≤ max M 1 := le_max_left _ _
    _ ≤ K ^ b := hK_pow
    _ ≤ K ^ b * (n : ℝ) ^ (a + (-(k : ℝ) / ((k : ℝ) - 1)) * b) :=
        le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn_ge1 hexp)
    _ = (n : ℝ) ^ a * (K * (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) ^ b := by
        rw [Real.mul_rpow hK_pos.le (Real.rpow_nonneg hn_pos.le _),
          ← Real.rpow_mul hn_pos.le, Real.rpow_add hn_pos]; ring
    _ ≤ (n : ℝ) ^ a * (p n : ℝ) ^ b :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hpn_ge hb.le)
          (Real.rpow_nonneg hn_pos.le _)

/-- Product identity for path-tree abundance powers `∏_{r=2}^ℓ (n ^ r * q ^ (r - 1))`. -/
theorem prod_path_counts_eq (ℓ : ℕ) (hℓ : 2 ≤ ℓ) {n : ℝ} (hn : 0 < n) {q : ℝ} (hq : 0 < q) :
    ∏ i : Fin (ℓ - 1), (n ^ (i.1 + 2) * q ^ (i.1 + 1)) =
      (n ^ ((((ℓ + 2) * (ℓ - 1) : ℝ) / (2 * (ℓ : ℝ)))) * q ^ (((ℓ - 1 : ℝ)) / 2)) ^ ℓ := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hsum_n : ∑ i : Fin (ℓ - 1), (i.1 + 2) = (ℓ + 2) * (ℓ - 1) / 2 := by
    have h0 : 2 * ∑ i : Fin (ℓ - 1), (i.1 + 2) = (ℓ + 2) * (ℓ - 1) := by
      have hlin : ∑ i ∈ Finset.range (ℓ - 1), (i + 2) =
          (∑ i ∈ Finset.range (ℓ - 1), i) + 2 * (ℓ - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      have htri := Finset.sum_range_id_mul_two (ℓ - 1)
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 2), hlin]
      have htwo : 2 * ∑ i ∈ Finset.range (ℓ - 1), i = (ℓ - 1) * (ℓ - 2) := by
        rw [mul_comm, htri, Nat.sub_sub]
      zify [show 1 ≤ ℓ by omega, show 2 ≤ ℓ by omega] at htwo ⊢
      linarith
    omega
  have hsum_q : ∑ i : Fin (ℓ - 1), (i.1 + 1) = ℓ * (ℓ - 1) / 2 := by
    have h0 : 2 * ∑ i : Fin (ℓ - 1), (i.1 + 1) = ℓ * (ℓ - 1) := by
      have hlin : ∑ i ∈ Finset.range (ℓ - 1), (i + 1) =
          (∑ i ∈ Finset.range (ℓ - 1), i) + (ℓ - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have htri := Finset.sum_range_id_mul_two (ℓ - 1)
      rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 1), hlin]
      have htwo : 2 * ∑ i ∈ Finset.range (ℓ - 1), i = (ℓ - 1) * (ℓ - 2) := by
        rw [mul_comm, htri, Nat.sub_sub]
      zify [show 1 ≤ ℓ by omega, show 2 ≤ ℓ by omega] at htwo ⊢
      linarith
    omega
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum,
    hsum_n, hsum_q, mul_pow]
  have hdiv_n : 2 ∣ (ℓ + 2) * (ℓ - 1) := by
    rcases Nat.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact dvd_mul_of_dvd_left ⟨m + 1, by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
  have hdiv_q : 2 ∣ ℓ * (ℓ - 1) := by
    rcases Nat.even_or_odd ℓ with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact dvd_mul_of_dvd_left ⟨m, by omega⟩ _
    · exact dvd_mul_of_dvd_right ⟨m, by omega⟩ _
  congr 1
  · rw [← Real.rpow_natCast n _, ← Real.rpow_natCast (n ^ _) ℓ, ← Real.rpow_mul hn.le]
    congr 1; rw [Nat.cast_div hdiv_n (by norm_num)]; push_cast [show 1 ≤ ℓ by omega]
    field_simp [hℓ_pos.ne']
  · rw [← Real.rpow_natCast q _, ← Real.rpow_natCast (q ^ _) ℓ, ← Real.rpow_mul hq.le]
    congr 1; rw [Nat.cast_div hdiv_q (by norm_num)]; push_cast [show 1 ≤ ℓ by omega]
    field_simp

/-- The Theorem 1.4 scale `n ^ ((ℓ + 2)(ℓ - 1)/(2ℓ)) * p(n) ^ ((ℓ - 1)/2)` diverges to `+∞`. -/
theorem tendsto_scale_atTop {k : ℕ} (hk : 2 ≤ k) {p : ℕ → unitInterval}
    (hp_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ))) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
          (2 * (verySparseEll k : ℝ))) *
        (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2))
      Filter.atTop Filter.atTop := by
  set ℓ := verySparseEll k
  have hℓ2 : 2 ≤ ℓ := two_le_verySparseEll hk
  have hℓk : ℓ ≤ k := verySparseEll_le hk
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hℓ_ge2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
  have hℓk_r : (ℓ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hℓk
  refine tendsto_rpow_mul_p_rpow_atTop hp_lo (by linarith) ?_
  have hrew : (((ℓ : ℝ) + 2) * ((ℓ : ℝ) - 1)) / (2 * (ℓ : ℝ)) +
      (-(k : ℝ) / ((k : ℝ) - 1)) * (((ℓ : ℝ) - 1) / 2) =
      (((ℓ : ℝ) - 1) / (2 * (ℓ : ℝ) * ((k : ℝ) - 1))) * (2 * ((k : ℝ) - 1) - (ℓ : ℝ)) := by
    field_simp [hℓ_pos.ne', hk1_pos.ne']; ring
  rw [hrew]; exact mul_nonneg (div_nonneg (by linarith) (by positivity)) (by linarith)

/-- For every `2 ≤ r ≤ ℓ(k)`, `(n ^ r * p(n) ^ (r - 1)) / scale(n) → +∞`. -/
theorem tendsto_treeCount_div_scale_atTop {k r : ℕ} (hk : 2 ≤ k) (hr2 : 2 ≤ r)
    (hrℓ : r ≤ verySparseEll k) {p : ℕ → unitInterval}
    (hp_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    (hp_hi : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / (k : ℝ))))) :
    Tendsto (fun n : ℕ ↦
      ((n : ℝ) ^ r * (p n : ℝ) ^ (r - 1)) /
        ((n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
            (2 * (verySparseEll k : ℝ))) *
          (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2)))
      Filter.atTop Filter.atTop := by
  set ℓ := verySparseEll k
  have hℓ2 : 2 ≤ ℓ := two_le_verySparseEll hk
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hℓ_ge2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ2
  have hmul_le : (ℓ : ℝ) * ((ℓ : ℝ) - 1) ≤ 2 * ((k : ℝ) - 1) := by
    have hcast : ((ℓ * (ℓ - 1) : ℕ) : ℝ) ≤ ((2 * (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast verySparseEll_mul_pred_le hk
    rwa [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one,
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, Nat.cast_ofNat] at hcast
  have hbase : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ ((ℓ : ℝ) - (((ℓ : ℝ) + 2) * ((ℓ : ℝ) - 1)) / (2 * (ℓ : ℝ))) *
        (p n : ℝ) ^ (((ℓ : ℝ) - 1) / 2)) Filter.atTop Filter.atTop := by
    refine tendsto_rpow_mul_p_rpow_atTop hp_lo (by linarith) ?_
    have hrew : ((ℓ : ℝ) - (((ℓ : ℝ) + 2) * ((ℓ : ℝ) - 1)) / (2 * (ℓ : ℝ))) +
        (-(k : ℝ) / ((k : ℝ) - 1)) * (((ℓ : ℝ) - 1) / 2) =
        (2 * ((k : ℝ) - 1) - (ℓ : ℝ) * ((ℓ : ℝ) - 1)) / (2 * (ℓ : ℝ) * ((k : ℝ) - 1)) := by
      field_simp [hℓ_pos.ne', hk1_pos.ne']; ring
    rw [hrew]; exact div_nonneg (by linarith) (by positivity)
  refine tendsto_atTop_mono' Filter.atTop ?_ hbase
  filter_upwards [(tendsto_order.mp (tendsto_np_zero_of_verySparse_hi hk hp_hi)).2 1 one_pos,
    eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo] with n hnp1 hn1 hp_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr_ge_ℓ : (n : ℝ) ^ ℓ * (p n : ℝ) ^ (ℓ - 1) ≤ (n : ℝ) ^ r * (p n : ℝ) ^ (r - 1) := by
    have hpow_le : ((n : ℝ) * (p n : ℝ)) ^ (ℓ - r) ≤ 1 :=
      pow_le_one₀ (mul_nonneg hn_pos.le hp_pos.le) hnp1.le
    have hfac : (n : ℝ) ^ ℓ * (p n : ℝ) ^ (ℓ - 1) =
        ((n : ℝ) ^ r * (p n : ℝ) ^ (r - 1)) * ((n : ℝ) * (p n : ℝ)) ^ (ℓ - r) := by
      have h1 : r + (ℓ - r) = ℓ := by omega
      have h2 : (r - 1) + (ℓ - r) = ℓ - 1 := by omega
      rw [mul_pow, mul_mul_mul_comm, ← pow_add, ← pow_add, h1, h2]
    rw [hfac]; exact mul_le_of_le_one_right (by positivity) hpow_le
  have hratio_eq : ((n : ℝ) ^ ℓ * (p n : ℝ) ^ (ℓ - 1)) /
      ((n : ℝ) ^ ((((ℓ : ℝ) + 2) * ((ℓ : ℝ) - 1)) / (2 * (ℓ : ℝ))) *
        (p n : ℝ) ^ (((ℓ : ℝ) - 1) / 2)) =
      (n : ℝ) ^ ((ℓ : ℝ) - (((ℓ : ℝ) + 2) * ((ℓ : ℝ) - 1)) / (2 * (ℓ : ℝ))) *
        (p n : ℝ) ^ (((ℓ : ℝ) - 1) / 2) := by
    rw [mul_div_mul_comm, ← Real.rpow_natCast (n : ℝ) ℓ, ← Real.rpow_sub hn_pos,
      ← Real.rpow_natCast (p n : ℝ) (ℓ - 1), ← Real.rpow_sub hp_pos,
      Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
    congr 2; ring
  rw [← hratio_eq]
  exact div_le_div_of_nonneg_right hr_ge_ℓ (by positivity)

/-- Real-arithmetic product bounds for the box dimensions `ξ i = ⌊N i / (4 * S)⌋₊`. -/
theorem path_box_product_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {D_fac S : ℝ}
    (hD : 0 < D_fac) (hS : 0 < S) (N : Fin (ℓ - 1) → ℝ)
    (h4S : ∀ i, 4 * S ≤ N i) (hpow : D_fac * ∏ i : Fin (ℓ - 1), (N i / 2) = S ^ ℓ) :
    (∀ i, ((Nat.floor (N i / (4 * S)) : ℕ) : ℝ) ≤ N i / (4 * S)) ∧
      D_fac * ((∏ i : Fin (ℓ - 1), (Nat.floor (N i / (4 * S)) + 1) : ℕ) : ℝ) ≤ S ∧
      (1 / 2 : ℝ) ^ (ℓ - 1) * S ≤
        D_fac * ((∏ i : Fin (ℓ - 1), (Nat.floor (N i / (4 * S)) + 1) : ℕ) : ℝ) := by
  let ξ (i : Fin (ℓ - 1)) : ℕ := Nat.floor (N i / (4 * S))
  have hN_pos (i : Fin (ℓ - 1)) : 0 < N i := by linarith [h4S i]
  have hξ_ge1 (i : Fin (ℓ - 1)) : 1 ≤ ξ i :=
    Nat.le_floor (by simpa only [Nat.cast_one] using (one_le_div (by positivity)).mpr (h4S i))
  have hξ_le (i : Fin (ℓ - 1)) : (ξ i : ℝ) ≤ N i / (4 * S) :=
    Nat.floor_le (div_nonneg (hN_pos i).le (by positivity))
  have hξ1_le (i : Fin (ℓ - 1)) : ((ξ i + 1 : ℕ) : ℝ) ≤ N i / (2 * S) := by
    have h1 : (1 : ℝ) ≤ (ξ i : ℝ) := by exact_mod_cast hξ_ge1 i
    have h24 : 2 * (N i / (4 * S)) = N i / (2 * S) := by ring
    rw [Nat.cast_add, Nat.cast_one]; linarith [hξ_le i]
  have hdivS : S ^ ℓ / S ^ (ℓ - 1) = S := by
    have hpowS : S ^ ℓ = S ^ (ℓ - 1) * S := by
      conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega]
      rw [pow_succ]
    rw [hpowS, mul_div_cancel_left₀ _ (pow_ne_zero _ hS.ne')]
  refine ⟨hξ_le, ?_, ?_⟩
  · rw [Nat.cast_prod]
    calc D_fac * ∏ i : Fin (ℓ - 1), ((ξ i + 1 : ℕ) : ℝ)
        ≤ D_fac * ∏ i : Fin (ℓ - 1), (N i / (2 * S)) :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun i _ ↦ hξ1_le i) hD.le
      _ = (D_fac * ∏ i : Fin (ℓ - 1), (N i / 2)) / S ^ (ℓ - 1) := by
          simp_rw [div_mul_eq_div_div, Finset.prod_div_distrib, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]; ring
      _ = S := by rw [hpow, hdivS]
  · rw [Nat.cast_prod]
    have hpow2 : (1 / 2 : ℝ) ^ (ℓ - 1) = ∏ _i : Fin (ℓ - 1), (1 / 2 : ℝ) := by simp
    have hpowS : S ^ (ℓ - 1) = ∏ _i : Fin (ℓ - 1), S := by simp
    calc (1 / 2 : ℝ) ^ (ℓ - 1) * S
        = (1 / 2 : ℝ) ^ (ℓ - 1) * ((D_fac * ∏ i : Fin (ℓ - 1), (N i / 2)) / S ^ (ℓ - 1)) := by
          rw [hpow, hdivS]
      _ = D_fac * ∏ i : Fin (ℓ - 1), (N i / (4 * S)) := by
          rw [hpow2, hpowS, mul_div_assoc, mul_left_comm, ← Finset.prod_div_distrib,
            ← Finset.prod_mul_distrib]
          congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_; ring
      _ ≤ D_fac * ∏ i : Fin (ℓ - 1), ((ξ i + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun i _ ↦ div_nonneg (hN_pos i).le (by positivity)) fun i _ ↦ by
              rw [Nat.cast_add, Nat.cast_one]; exact (Nat.lt_floor_add_one _).le) hD.le

/-- Simultaneous a.a.s. lower bounds on isolated path counts `P_2, ..., P_ℓ`. -/
theorem path_lower_events {k : ℕ} (hk : 2 ≤ k) {p : ℕ → unitInterval}
    (hp_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    (hp_hi : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / (k : ℝ))))) :
    ∃ c_lo : Fin (verySparseEll k - 1) → ℝ, (∀ i, 0 < c_lo i) ∧
      Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | ∀ i : Fin (verySparseEll k - 1),
          c_lo i * (n : ℝ) ^ (i.1 + 2) * (p n : ℝ) ^ (i.1 + 1) ≤
            (isolatedCopyCount (SimpleGraph.pathGraph (i.1 + 2)) G : ℝ)})
        Filter.atTop (nhds 1) := by
  set ℓ := verySparseEll k
  have hℓk : ℓ ≤ k := verySparseEll_le hk
  have hp_inv := isLittleO_inv_of_verySparse_hi hk hp_hi
  have hsingle (i : Fin (ℓ - 1)) : ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) | c * (n : ℝ) ^ (i.1 + 2) * (p n : ℝ) ^ (i.1 + 1) ≤
          (isolatedCopyCount (SimpleGraph.pathGraph (i.1 + 2)) G : ℝ)})
        Filter.atTop (nhds 1) := by
    have hch := tendsto_chebyshev_isolatedCopyCount (k := k) (r := i.1 + 2)
      (by omega) (by omega) (isTree_pathGraph (by omega)) hp_lo hp_inv
    obtain ⟨c, _, hc_pos, _, hsand⟩ := hch.1
    refine ⟨c / 2, div_pos hc_pos two_pos, tendsto_probReal_one_of_eventually_subset hch.2 ?_⟩
    filter_upwards [hsand] with n hn G hG
    have h1 := hn.1; have h2 := hG.1
    have hsub : i.1 + 2 - 1 = i.1 + 1 := by omega
    rw [hsub] at h1
    change (c / 2) * (n : ℝ) ^ (i.1 + 2) * (p n : ℝ) ^ (i.1 + 1) ≤
      (isolatedCopyCount (SimpleGraph.pathGraph (i.1 + 2)) G : ℝ)
    linarith
  choose c_lo hc_lo_pos hev using hsingle
  refine ⟨c_lo, hc_lo_pos, ?_⟩
  have hinter := tendsto_probReal_iInter_one (p := p)
    (fun i n ↦ {G : SimpleGraph (Fin n) |
      c_lo i * (n : ℝ) ^ (i.1 + 2) * (p n : ℝ) ^ (i.1 + 1) ≤
        (isolatedCopyCount (SimpleGraph.pathGraph (i.1 + 2)) G : ℝ)}) hev
  refine hinter.congr fun n ↦ congrArg (G(Fin n, p n)).real ?_
  ext G; simp

/-- Path graphs `P_2, ..., P_ℓ` are pairwise non-isomorphic. -/
theorem paths_pairwise_noniso (ℓ : ℕ) :
    Pairwise fun i₁ i₂ : Fin (ℓ - 1) ↦
      IsEmpty (SimpleGraph.pathGraph (i₁.1 + 2) ≃g SimpleGraph.pathGraph (i₂.1 + 2)) := by
  intro i₁ i₂ hne; refine ⟨fun φ ↦ hne (Fin.ext ?_)⟩
  have hc := Fintype.card_congr φ.toEquiv; simp at hc; omega

/-- Weighted edge-count bound for packed path copies relative to `P_2` abundance. -/
theorem path_weighted_sum_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {c_lo : Fin (ℓ - 1) → ℝ}
    (hc : ∀ i, 0 < c_lo i) {n q S : ℝ} (hn : 0 < n) (hq : 0 < q) (hnq : n * q ≤ 1) (hS : 0 < S)
    {ξ : Fin (ℓ - 1) → ℕ}
    (hξ : ∀ i, (ξ i : ℝ) ≤ (c_lo i * n ^ (i.1 + 2) * q ^ (i.1 + 1)) / (4 * S)) :
    (∑ i : Fin (ℓ - 1), ((ξ i * (i.1 + 1) : ℕ) : ℝ)) ≤
      ((c_lo ⟨0, by omega⟩ * n ^ 2 * q) / (4 * S)) *
        ((∑ i : Fin (ℓ - 1), c_lo i / c_lo ⟨0, by omega⟩) *
          (∑ i : Fin (ℓ - 1), ((i.1 + 1 : ℕ) : ℝ))) := by
  let j₀ : Fin (ℓ - 1) := ⟨0, by omega⟩
  let N₀ : ℝ := c_lo j₀ * n ^ 2 * q
  let Rsum : ℝ := ∑ i : Fin (ℓ - 1), ((i.1 + 1 : ℕ) : ℝ)
  have hNi_le (i : Fin (ℓ - 1)) :
      c_lo i * n ^ (i.1 + 2) * q ^ (i.1 + 1) ≤ (c_lo i / c_lo j₀) * N₀ := by
    have hpow : (n * q) ^ i.1 ≤ 1 := pow_le_one₀ (mul_nonneg hn.le hq.le) hnq
    have hfac : c_lo i * n ^ (i.1 + 2) * q ^ (i.1 + 1) =
        (c_lo i / c_lo j₀) * N₀ * (n * q) ^ i.1 := by
      dsimp only [N₀]; rw [mul_pow, pow_add, pow_add, pow_one]
      field_simp [(hc j₀).ne']
    rw [hfac]
    have hnn : 0 ≤ (c_lo i / c_lo j₀) * N₀ := by
      have := hc i; have := hc j₀; dsimp only [N₀]; positivity
    exact mul_le_of_le_one_right hnn hpow
  calc ∑ i : Fin (ℓ - 1), ((ξ i * (i.1 + 1) : ℕ) : ℝ)
      ≤ ∑ i : Fin (ℓ - 1),
          ((c_lo i * n ^ (i.1 + 2) * q ^ (i.1 + 1)) / (4 * S)) * ((i.1 + 1 : ℕ) : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_right (hξ i) (Nat.cast_nonneg _)
    _ ≤ ∑ i : Fin (ℓ - 1), (((c_lo i / c_lo j₀) * N₀) / (4 * S)) * ((i.1 + 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (hNi_le i) (by positivity)) (Nat.cast_nonneg _)
    _ ≤ ∑ i : Fin (ℓ - 1), ((c_lo i / c_lo j₀) * (N₀ / (4 * S))) * Rsum := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [mul_div_assoc]
        refine mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (f := fun i : Fin (ℓ - 1) ↦ ((i.1 + 1 : ℕ) : ℝ))
            (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)) ?_
        have := hc i; have := hc j₀; dsimp only [N₀]; positivity
    _ = (N₀ / (4 * S)) * ((∑ i : Fin (ℓ - 1), c_lo i / c_lo j₀) * Rsum) := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]; ring

/-- **General lower bound of Theorem 1.4 (`main.tex`, Section 4.4)**: for every `k ≥ 2` and every
`p : ℕ → unitInterval` with `n ^ (-k / (k - 1)) ≪ p ≪ n ^ (-(k + 1) / k)`, setting
`ℓ = verySparseEll k`, there exists `c > 0` such that asymptotically almost surely
`c * n ^ ((ℓ + 2)(ℓ - 1) / (2ℓ)) * p(n) ^ ((ℓ - 1) / 2) ≤ maxNonIsoColors G`. -/
theorem tendsto_verySparse_lower_bound {k : ℕ} (hk : 2 ≤ k) {p : ℕ → unitInterval}
    (hp_lo : (fun n : ℕ ↦ (n : ℝ) ^ (-(k : ℝ) / ((k : ℝ) - 1))) =o[Filter.atTop]
      (fun n : ℕ ↦ (p n : ℝ)))
    (hp_hi : (fun n : ℕ ↦ (p n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ ↦ (n : ℝ) ^ (-((k + 1 : ℝ) / (k : ℝ))))) :
    ∃ c : ℝ, 0 < c ∧
      Filter.Tendsto
        (fun n : ℕ ↦ (SimpleGraph.binomialRandom (Fin n) (p n)).real
          {G : SimpleGraph (Fin n) |
            c * (n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
                (2 * (verySparseEll k : ℝ))) *
              (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2) ≤ (maxNonIsoColors G : ℝ)})
        Filter.atTop (nhds 1) := by
  set ℓ := verySparseEll k
  have hℓ2 : 2 ≤ ℓ := two_le_verySparseEll hk
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by positivity
  obtain ⟨c_lo, hc_lo_pos, hev_path⟩ := path_lower_events hk hp_lo hp_hi
  let scale (n : ℕ) : ℝ :=
    (n : ℝ) ^ ((((ℓ : ℝ) + 2) * ((ℓ : ℝ) - 1)) / (2 * (ℓ : ℝ))) *
      (p n : ℝ) ^ (((ℓ : ℝ) - 1) / 2)
  let c_prod : ℝ := (∏ i : Fin (ℓ - 1), (c_lo i / 2)) ^ (1 / (ℓ : ℝ))
  have hc_prod_pos : 0 < c_prod :=
    Real.rpow_pos_of_pos (Finset.prod_pos fun i _ ↦ div_pos (hc_lo_pos i) two_pos) _
  let c₀ : ℝ := (1 / 2 : ℝ) ^ ℓ * c_prod
  have hc₀_pos : 0 < c₀ := by positivity
  let j₀ : Fin (ℓ - 1) := ⟨0, by omega⟩
  let Rsum : ℝ := ∑ i : Fin (ℓ - 1), ((i.1 + 1 : ℕ) : ℝ)
  let Cmax : ℝ := ∑ i : Fin (ℓ - 1), c_lo i / c_lo j₀
  have hratio_top (i : Fin (ℓ - 1)) :
      Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (i.1 + 2) * (p n : ℝ) ^ (i.1 + 1)) / scale n)
        Filter.atTop Filter.atTop := by
    simpa [scale] using tendsto_treeCount_div_scale_atTop hk (r := i.1 + 2) (by omega) (by omega)
      hp_lo hp_hi
  have hall_ratio : ∀ᶠ n : ℕ in Filter.atTop, ∀ i : Fin (ℓ - 1),
      4 * c_prod / c_lo i ≤ ((n : ℝ) ^ (i.1 + 2) * (p n : ℝ) ^ (i.1 + 1)) / scale n := by
    rw [eventually_all]
    exact fun i ↦ (tendsto_atTop.mp (hratio_top i)) (4 * c_prod / c_lo i)
  refine ⟨c₀, hc₀_pos, tendsto_probReal_one_of_eventually_subset hev_path ?_⟩
  filter_upwards [hall_ratio,
    (tendsto_atTop.mp (tendsto_scale_atTop hk hp_lo)) (max (1 / c₀) (Cmax * Rsum / c_prod + 1)),
    (tendsto_order.mp (tendsto_np_zero_of_verySparse_hi hk hp_hi)).2 1 one_pos,
    eventually_ge_atTop (1 : ℕ), eventually_p_pos_of_verySparse_lo hp_lo]
    with n hrat hsc hnp1 hn1 hp_pos G hG
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsc_pos : 0 < scale n := by dsimp only [scale]; positivity
  let S : ℝ := c_prod * scale n
  have hS_pos : 0 < S := mul_pos hc_prod_pos hsc_pos
  let N : Fin (ℓ - 1) → ℝ := fun i ↦ c_lo i * (n : ℝ) ^ (i.1 + 2) * (p n : ℝ) ^ (i.1 + 1)
  have h4S (i : Fin (ℓ - 1)) : 4 * S ≤ N i := by
    have hri := hrat i; rw [div_le_div_iff₀ (hc_lo_pos i) hsc_pos] at hri
    dsimp only [S, N]; linarith
  have hS_pow : 1 * ∏ i : Fin (ℓ - 1), (N i / 2) = S ^ ℓ := by
    rw [one_mul]
    have h1 : ∏ i : Fin (ℓ - 1), (N i / 2) =
        (∏ i : Fin (ℓ - 1), (c_lo i / 2)) *
          ∏ i : Fin (ℓ - 1), ((n : ℝ) ^ (i.1 + 2) * (p n : ℝ) ^ (i.1 + 1)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_; dsimp only [N]; ring
    have hc_pow : c_prod ^ ℓ = ∏ i : Fin (ℓ - 1), (c_lo i / 2) := by
      rw [← Real.rpow_natCast c_prod ℓ, ← Real.rpow_mul
        (Finset.prod_nonneg fun i _ ↦ (div_pos (hc_lo_pos i) two_pos).le),
        one_div_mul_cancel hℓ_pos.ne', Real.rpow_one]
    rw [h1, prod_path_counts_eq ℓ hℓ2 hn_pos hp_pos]
    dsimp only [S, scale]; rw [← hc_pow, ← mul_pow]
  obtain ⟨hξ_le, hprod_le, hprod_ge⟩ := path_box_product_bounds hℓ2 one_pos hS_pos N h4S hS_pow
  rw [one_mul] at hprod_le hprod_ge
  let ξ (i : Fin (ℓ - 1)) : ℕ := Nat.floor (N i / (4 * S))
  set M : ℕ := (∏ i : Fin (ℓ - 1), (ξ i + 1)) - 1
  have hM_le_S : (M : ℝ) ≤ S := (by exact_mod_cast Nat.sub_le _ 1 : (M : ℝ) ≤ _).trans hprod_le
  have hcap (i : Fin (ℓ - 1)) :
      M * ξ i ≤ isolatedCopyCount (SimpleGraph.pathGraph (i.1 + 2)) G := by
    have hreal : ((M * ξ i : ℕ) : ℝ) ≤
        (isolatedCopyCount (SimpleGraph.pathGraph (i.1 + 2)) G : ℝ) := by
      rw [Nat.cast_mul]
      calc (M : ℝ) * (ξ i : ℝ) ≤ S * (N i / (4 * S)) :=
            mul_le_mul hM_le_S (hξ_le i) (Nat.cast_nonneg _) hS_pos.le
        _ = N i / 4 := by field_simp [hS_pos.ne']
        _ ≤ N i := by linarith [h4S i]
        _ ≤ _ := hG i
    exact_mod_cast hreal
  have hrem : M * ξ j₀ + ∑ i : Fin (ℓ - 1), ξ i * (i.1 + 2 - 1) <
      isolatedCopyCount (SimpleGraph.pathGraph (j₀.1 + 2)) G := by
    have hsum_real : ((M * ξ j₀ + ∑ i : Fin (ℓ - 1), ξ i * (i.1 + 2 - 1) : ℕ) : ℝ) < N j₀ := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
      have h1 : (M : ℝ) * (ξ j₀ : ℝ) ≤ N j₀ / 4 := by
        calc (M : ℝ) * (ξ j₀ : ℝ) ≤ S * (N j₀ / (4 * S)) :=
              mul_le_mul hM_le_S (hξ_le j₀) (Nat.cast_nonneg _) hS_pos.le
          _ = N j₀ / 4 := by field_simp [hS_pos.ne']
      have h2 := path_weighted_sum_le hℓ2 hc_lo_pos hn_pos hp_pos hnp1.le hS_pos hξ_le
      have hCR_lt : Cmax * Rsum < 3 * S := by
        have hsc_ge : Cmax * Rsum / c_prod + 1 ≤ scale n := (le_max_right _ _).trans hsc
        have hCR_nn : 0 ≤ Cmax * Rsum := mul_nonneg
          (Finset.sum_nonneg fun i _ ↦ div_nonneg (hc_lo_pos i).le (hc_lo_pos j₀).le)
          (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        have := mul_le_mul_of_nonneg_left hsc_ge hc_prod_pos.le
        rw [mul_add, mul_div_cancel₀ _ hc_prod_pos.ne', mul_one] at this
        linarith
      have hNj₀_pos : 0 < N j₀ := by linarith [h4S j₀]
      have h2_lt : (N j₀ / (4 * S)) * (Cmax * Rsum) < 3 * N j₀ / 4 := by
        calc (N j₀ / (4 * S)) * (Cmax * Rsum)
            < (N j₀ / (4 * S)) * (3 * S) := mul_lt_mul_of_pos_left hCR_lt (by positivity)
          _ = 3 * N j₀ / 4 := by field_simp [hS_pos.ne']
      have hsum_eq : ∑ i : Fin (ℓ - 1), ((ξ i * (i.1 + 2 - 1) : ℕ) : ℝ) =
          ∑ i : Fin (ℓ - 1), ((ξ i * (i.1 + 1) : ℕ) : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [show i.1 + 2 - 1 = i.1 + 1 by omega]
      have hNj₀_eq : c_lo ⟨0, by omega⟩ * (n : ℝ) ^ 2 * (p n : ℝ) = N j₀ := by simp [N, j₀]
      rw [hNj₀_eq] at h2
      rw [hsum_eq]; linarith
    exact_mod_cast hsum_real.trans_le (hG j₀)
  have hpack : M ≤ maxNonIsoColors G :=
    le_maxNonIsoColors_of_isolatedCopyCount_box (r := fun i : Fin (ℓ - 1) ↦ i.1 + 2)
      (fun _ ↦ by omega) (T := fun i ↦ SimpleGraph.pathGraph (i.1 + 2))
      (fun _ ↦ isTree_pathGraph (by omega)) (paths_pairwise_noniso ℓ) ξ hcap ⟨j₀, hrem⟩
  have hpos_prod : 1 ≤ ∏ i : Fin (ℓ - 1), (ξ i + 1) := Finset.one_le_prod fun _ _ ↦ by omega
  have hM_cast : (M : ℝ) = ((∏ i : Fin (ℓ - 1), (ξ i + 1) : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub hpos_prod, Nat.cast_one]
  have h1_le : 1 ≤ c₀ * scale n := by
    have := mul_le_mul_of_nonneg_left ((le_max_left _ _).trans hsc) hc₀_pos.le
    rwa [mul_one_div_cancel hc₀_pos.ne'] at this
  have hhalf : (1 / 2 : ℝ) ^ (ℓ - 1) * S = 2 * (c₀ * scale n) := by
    dsimp only [c₀, S]
    have hpow2 : (1 / 2 : ℝ) ^ ℓ = (1 / 2 : ℝ) ^ (ℓ - 1) * (1 / 2 : ℝ) := by
      conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega]
      rw [pow_succ]
    rw [hpow2]; ring
  have hM_ge : c₀ * scale n ≤ (M : ℝ) := by linarith
  have hfin : c₀ * scale n ≤ (maxNonIsoColors G : ℝ) := hM_ge.trans (by exact_mod_cast hpack)
  change c₀ * (n : ℝ) ^ (((verySparseEll k + 2) * (verySparseEll k - 1) : ℝ) /
      (2 * (verySparseEll k : ℝ))) *
    (p n : ℝ) ^ (((verySparseEll k - 1 : ℝ)) / 2) ≤ (maxNonIsoColors G : ℝ)
  simpa only [scale, mul_assoc] using hfin

end LowerBounds

end Papers.arxiv_2210_02301
