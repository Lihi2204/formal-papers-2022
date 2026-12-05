module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinyoung Park, Huy Tuan Pham, "On a
   conjecture of Talagrand on selector processes and a consequence on positive empirical
   processes", arXiv:2204.10309, https://arxiv.org/abs/2204.10309. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10309.MultisetFragments

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Master Multiset Covering Bound and Multinomial Expectation Lower Bounds

This module formalizes the general-scale multiset tail cover, the minimum-fragment multiset cover,
the master covering cost inequality over bad multisets (Lemma 3.10), and the multinomial
expectation lower bounds (Theorem 3.3) of Jinyoung Park and Huy Tuan Pham, *On a conjecture of
Talagrand on selector processes and a consequence on positive empirical processes*
(`main.tex`, Section 3.3), inside
`namespace Papers.arxiv_2204_10309` without `[DecidableEq X]` or `[MeasurableSpace X]`
assumptions in public signatures:

1. **General-scale tail cover and weight factorization**: sphere bound
   `Papers.arxiv_2204_10309.sum_multisetSphere_multisetTermWeight_const_mul_le_one_eighth`,
   tail cover `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_tail_const_mul`, and
   division-free `Papers.arxiv_2204_10309.multisetTermWeight_mul`.
2. **Multiset covers, bad multisets, and Lemma 3.10**:
   `Papers.arxiv_2204_10309.multisetCover`, `Papers.arxiv_2204_10309.badMultisets`, and
   zero-free bounds `Papers.arxiv_2204_10309.sum_badMultisets_multisetCover_const_mul_le`,
   `Papers.arxiv_2204_10309.sum_badMultisets_multisetCover_exp_mul_le`, and
   `Papers.arxiv_2204_10309.exists_multiset_covering_cost_bound`.
3. **Multinomial expectation bounds (Theorem 3.3) and witnesses**:
   `BddAbove`-guarded Bochner bounds
   (`Papers.arxiv_2204_10309.multiset_multinomial_expectation_ge_of_const_mul`,
   `Papers.arxiv_2204_10309.multiset_multinomial_expectation_ge`,
   `Papers.arxiv_2204_10309.multiset_multinomial_expectation_ge_of_finite`,
   `Papers.arxiv_2204_10309.exists_multiset_multinomial_expectation_ge`), unconditional `ℝ≥0∞`
   Lebesgue integral bounds
   (`Papers.arxiv_2204_10309.multiset_multinomial_lintegral_ge_of_const_mul`,
   `Papers.arxiv_2204_10309.multiset_multinomial_lintegral_ge`), and concrete `[Nontrivial]`
   witnesses on `Fin 2`.

## Main definitions

- `Papers.arxiv_2204_10309.multisetCover`: finite multiset cover
  $\{T(S, W) \mid S \in \mathcal{F}\}$.
- `Papers.arxiv_2204_10309.badMultisets`: size-$M$ multisets $W$ with
  $\sum_i W(i)\lambda^S(i) < 10^{-10}$ for all $S \in \mathcal{F}$.

## Main results

- Tail cover & weights:
  `Papers.arxiv_2204_10309.sum_multisetSphere_multisetTermWeight_const_mul_le_one_eighth`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_tail_const_mul`,
  `Papers.arxiv_2204_10309.multisetTermWeight_mul`.
- Cover & bad-multiset API: `Papers.arxiv_2204_10309.mem_multisetCover_iff`,
  `Papers.arxiv_2204_10309.multisetCover_empty`, `Papers.arxiv_2204_10309.coe_multisetCover`,
  `Papers.arxiv_2204_10309.isMultisetCover_multisetCover`,
  `Papers.arxiv_2204_10309.isMultisetCover_multisetCover_self`,
  `Papers.arxiv_2204_10309.mem_badMultisets_iff`,
  `Papers.arxiv_2204_10309.coe_badMultisets`.
- Master covering cost bounds:
  `Papers.arxiv_2204_10309.sum_badMultisets_multisetCover_const_mul_le`,
  `Papers.arxiv_2204_10309.sum_badMultisets_multisetCover_exp_mul_le`,
  `Papers.arxiv_2204_10309.exists_multiset_covering_cost_bound`.
- Multinomial expectation bounds:
  `Papers.arxiv_2204_10309.multiset_multinomial_expectation_ge_of_const_mul`,
  `Papers.arxiv_2204_10309.multiset_multinomial_expectation_ge`,
  `Papers.arxiv_2204_10309.multiset_multinomial_expectation_ge_of_finite`,
  `Papers.arxiv_2204_10309.multiset_multinomial_lintegral_ge_of_const_mul`,
  `Papers.arxiv_2204_10309.multiset_multinomial_lintegral_ge`,
  `Papers.arxiv_2204_10309.exists_multiset_multinomial_expectation_ge`.
- Witnesses: `Papers.arxiv_2204_10309.mem_multisetCover_double_fin_two`,
  `Papers.arxiv_2204_10309.not_mem_multisetCover_zero_fin_two`,
  `Papers.arxiv_2204_10309.mem_badMultisets_double_one_fin_two`,
  `Papers.arxiv_2204_10309.not_mem_badMultisets_double_zero_fin_two`,
  `Papers.arxiv_2204_10309.multiset_multinomial_expectation_ge_single_fin_two`.

## Source correspondence

Corresponds to `main.tex`, Sections 3.2–3.3:
- `lines 723–729, 783–788`:
  `Papers.arxiv_2204_10309.sum_multisetSphere_multisetTermWeight_const_mul_le_one_eighth`,
  `Papers.arxiv_2204_10309.hasMultisetCoverOfCostLe_tail_const_mul`.
- `lines 877–953`: `Papers.arxiv_2204_10309.multisetCover`,
  `Papers.arxiv_2204_10309.badMultisets`, `Papers.arxiv_2204_10309.multisetTermWeight_mul`,
  `Papers.arxiv_2204_10309.sum_badMultisets_multisetCover_const_mul_le`,
  `Papers.arxiv_2204_10309.sum_badMultisets_multisetCover_exp_mul_le`,
  `Papers.arxiv_2204_10309.exists_multiset_covering_cost_bound`.
- `lines 734–748, 956–973`:
  `Papers.arxiv_2204_10309.multiset_multinomial_expectation_ge`,
  `Papers.arxiv_2204_10309.multiset_multinomial_expectation_ge_of_const_mul`,
  `Papers.arxiv_2204_10309.multiset_multinomial_lintegral_ge`,
  `Papers.arxiv_2204_10309.multiset_multinomial_expectation_ge_of_finite`,
  `Papers.arxiv_2204_10309.exists_multiset_multinomial_expectation_ge`.

## Formalization notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2204_10309

open Convexity MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal Finset NNReal

/-! ### 1. General-Scale Tail-Sphere Cover and Zero-Free Weight Factorization -/

section TailSphereCover
variable {X : Type*} [Fintype X]

/-- Upper bound $\le 1 / 8$ on the `multisetSphere` cover cost at radius
$m = 10 (\lceil \alpha \rceil + 1) N$ for $\nu(x) = \alpha N \mu(x)$, $\alpha \ge 0$, $N \ge 1$. -/
theorem sum_multisetSphere_multisetTermWeight_const_mul_le_one_eighth {α : ℝ} (hα : 0 ≤ α)
    {N : ℕ} (hN : 1 ≤ N) (μ : StdSimplex ℝ≥0 X) :
    ∑ G ∈ multisetSphere X (10 * (Nat.ceil α + 1) * N),
        multisetTermWeight (fun x ↦ α * (N : ℝ) * (μ.weights x : ℝ)) G ≤ 1 / 8 := by
  set m : ℕ := 10 * (Nat.ceil α + 1) * N
  have hm_ge : 10 ≤ m := (by norm_num : 10 = 10 * 1 * 1).trans_le
    (Nat.mul_le_mul (Nat.mul_le_mul_left 10 (by omega)) hN)
  rw [sum_multisetSphere_multisetTermWeight_const_mul (α * (N : ℝ)) m μ]
  have hαN_le : α * (N : ℝ) ≤ (1 / 10 : ℝ) * (m : ℝ) := by
    have hα_le : α ≤ ((Nat.ceil α + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil α]
    have hm_eq : (1 / 10 : ℝ) * (m : ℝ) = ((Nat.ceil α + 1 : ℕ) : ℝ) * (N : ℝ) := by
      simp only [m, Nat.cast_mul, Nat.cast_ofNat]; ring
    exact hm_eq ▸ mul_le_mul_of_nonneg_right hα_le (Nat.cast_nonneg N)
  have hexp_lt : Real.exp 1 / 10 ≤ 3 / 10 := by
    linarith [Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3)]
  calc (α * (N : ℝ)) ^ m / (m.factorial : ℝ)
      ≤ (1 / 10 : ℝ) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
        rw [← mul_div_assoc, ← mul_pow]; gcongr
    _ ≤ (Real.exp 1 / 10) ^ m := by
        refine (mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp (m : ℝ)
          (Nat.cast_nonneg m) m) (by positivity)).trans_eq ?_
        rw [← mul_one (m : ℝ), Real.exp_nat_mul, ← mul_pow]; ring_nf
    _ ≤ (3 / 10 : ℝ) ^ 10 := (pow_le_pow_left₀ (by positivity) hexp_lt m).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm_ge)
    _ ≤ 1 / 8 := by norm_num

/-- For $\alpha \ge 0$ and $N \ge 1$, $\{S : X \to \mathbb{N} \mid 10 (\lceil \alpha \rceil + 1) N
\le \sum_x S(x)\}$ has a finite cover of cost $\le 1 / 8$ wrt $\nu(x) = \alpha N \mu(x)$. -/
theorem hasMultisetCoverOfCostLe_tail_const_mul {α : ℝ} (hα : 0 ≤ α) {N : ℕ} (hN : 1 ≤ N)
    (μ : StdSimplex ℝ≥0 X) :
    HasMultisetCoverOfCostLe (fun x ↦ α * (N : ℝ) * (μ.weights x : ℝ)) (1 / 8)
      {S : X → ℕ | 10 * (Nat.ceil α + 1) * N ≤ ∑ x, S x} :=
  HasMultisetCoverOfCostLe.of_finset
    (fun x ↦ mul_nonneg (mul_nonneg hα (Nat.cast_nonneg N)) (μ.weights x).2)
    (multisetSphere X (10 * (Nat.ceil α + 1) * N))
    (isMultisetCover_multisetSphere X (10 * (Nat.ceil α + 1) * N))
    (sum_multisetSphere_multisetTermWeight_const_mul_le_one_eighth hα hN μ)

/-- Exact division-free binomial factorization of `multisetTermWeight` under multiset addition
`W + U`, valid unconditionally for arbitrary real weights $\nu : X \to \mathbb{R}$. -/
theorem multisetTermWeight_mul (ν : X → ℝ) (W U : X → ℕ) :
    multisetTermWeight ν W * multisetTermWeight ν U =
      (∏ x : X, ((W x + U x).choose (U x) : ℝ)) * multisetTermWeight ν (W + U) := by
  rw [multisetTermWeight_def, multisetTermWeight_def, multisetTermWeight_def,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  simp only [Pi.add_apply]
  have hch : ((W x + U x).choose (U x) : ℝ) * ((U x).factorial : ℝ) * ((W x).factorial : ℝ) =
      ((W x + U x).factorial : ℝ) := by
    exact_mod_cast (Nat.add_sub_cancel_right (W x) (U x) ▸
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (U x) (W x)))
  have ha : ((W x).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hb : ((U x).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hab : ((W x + U x).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_mul_div_comm, ← pow_add, mul_div_assoc', eq_div_iff hab, div_mul_eq_mul_div,
    div_eq_iff (mul_ne_zero ha hb), ← hch]; ring

end TailSphereCover

/-! ### 2. Multiset Cover, Bad Multisets, and Master Covering Cost Bound (Lemma 3.10) -/

section MasterMultisetCoveringLemma
variable {X : Type*} [Fintype X]

/-- Finite multiset cover $\mathcal{U}(W) = \{T(S, W) \mid S \in \mathcal{F}\}$ formed by the
minimum $(S, W)$-fragments of a finite family $\mathcal{F} \subseteq (X \to \mathbb{N})$. -/
def multisetCover (τ : ℕ) {ℱ : Set (X → ℕ)} (hℱ : ℱ.Finite) (lam : (X → ℕ) → X → ℝ)
    (W : X → ℕ) : Finset (X → ℕ) := by
  classical exact hℱ.toFinset.image fun S ↦ minMultisetFragment τ ℱ lam S W
/-- Membership in `multisetCover τ hℱ lam W` holds iff `U = minMultisetFragment τ ℱ lam S W` for
some $S \in \mathcal{F}$. -/
@[simp, grind =]
theorem mem_multisetCover_iff {τ : ℕ} {ℱ : Set (X → ℕ)} {hℱ : ℱ.Finite}
    {lam : (X → ℕ) → X → ℝ} {W U : X → ℕ} :
    U ∈ multisetCover τ hℱ lam W ↔ ∃ S ∈ ℱ, minMultisetFragment τ ℱ lam S W = U := by
  classical simp [multisetCover]
/-- `multisetCover` of the empty family is empty. -/
@[simp, grind =]
theorem multisetCover_empty (τ : ℕ) (hℱ : (∅ : Set (X → ℕ)).Finite) (lam : (X → ℕ) → X → ℝ)
    (W : X → ℕ) : multisetCover τ hℱ lam W = ∅ := by ext U; simp
/-- Coercion of `multisetCover τ hℱ lam W` to `Set (X → ℕ)`. -/
@[simp]
theorem coe_multisetCover (τ : ℕ) {ℱ : Set (X → ℕ)} (hℱ : ℱ.Finite) (lam : (X → ℕ) → X → ℝ)
    (W : X → ℕ) :
    (multisetCover τ hℱ lam W : Set (X → ℕ)) = (fun S ↦ minMultisetFragment τ ℱ lam S W) '' ℱ := by
  ext U; simp
/-- `multisetCover τ hℱ lam W` covers the residual family $\{S - W \mid S \in \mathcal{F}\}$. -/
theorem isMultisetCover_multisetCover (τ : ℕ) {ℱ : Set (X → ℕ)} (hℱ : ℱ.Finite)
    (lam : (X → ℕ) → X → ℝ) (W : X → ℕ) :
    IsMultisetCover (multisetCover τ hℱ lam W : Set (X → ℕ)) ((fun S ↦ S - W) '' ℱ) := by
  rw [isMultisetCover_def]; rintro _ ⟨S, hS, rfl⟩
  exact ⟨minMultisetFragment τ ℱ lam S W, mem_multisetCover_iff.mpr ⟨S, hS, rfl⟩,
    minMultisetFragment_le_sub τ ℱ lam S W⟩
/-- `multisetCover τ hℱ lam W` covers $\mathcal{F}$. -/
theorem isMultisetCover_multisetCover_self (τ : ℕ) {ℱ : Set (X → ℕ)} (hℱ : ℱ.Finite)
    (lam : (X → ℕ) → X → ℝ) (W : X → ℕ) :
    IsMultisetCover (multisetCover τ hℱ lam W : Set (X → ℕ)) ℱ :=
  (isMultisetCover_multisetCover τ hℱ lam W).of_forall_exists_le fun S hS ↦
    ⟨S - W, ⟨S, hS, rfl⟩, fun i ↦ Nat.sub_le (S i) (W i)⟩

/-- Finite set of multisets $W : X \to \mathbb{N}$ of exact size $M$ satisfying
$\sum_{i \in X} W(i) \lambda^S(i) < 10^{-10}$ for all $S \in \mathcal{F}$. -/
def badMultisets (ℱ : Set (X → ℕ)) (lam : (X → ℕ) → X → ℝ) (M : ℕ) : Finset (X → ℕ) := by
  classical exact (multisetSphere X M).filter fun W ↦
    ∀ S ∈ ℱ, ∑ i : X, (W i : ℝ) * lam S i < (10 : ℝ) ^ (-10 : ℤ)
/-- Membership characterization for `badMultisets ℱ lam M`. -/
@[simp, grind =]
theorem mem_badMultisets_iff {ℱ : Set (X → ℕ)} {lam : (X → ℕ) → X → ℝ} {M : ℕ} {W : X → ℕ} :
    W ∈ badMultisets ℱ lam M ↔
      (∑ i : X, W i = M) ∧ ∀ S ∈ ℱ, ∑ i : X, (W i : ℝ) * lam S i < (10 : ℝ) ^ (-10 : ℤ) := by
  classical simp [badMultisets]
/-- Coercion of `badMultisets ℱ lam M` to `Set (X → ℕ)`. -/
@[simp]
theorem coe_badMultisets (ℱ : Set (X → ℕ)) (lam : (X → ℕ) → X → ℝ) (M : ℕ) :
    (badMultisets ℱ lam M : Set (X → ℕ)) =
      {W : X → ℕ | (∑ i : X, W i = M) ∧
        ∀ S ∈ ℱ, ∑ i : X, (W i : ℝ) * lam S i < (10 : ℝ) ^ (-10 : ℤ)} := by ext W; simp

private lemma isMultisetFeasible_congr_profile {τ b : ℕ} (hb : b ≤ τ) {ℱ : Set (X → ℕ)}
    {lam : (X → ℕ) → X → ℝ} {Z : X → ℕ} {s₁ s₂ : ℕ → ℕ} {t : ℕ} {S' : X → ℕ}
    (hs : ∀ j < b + 1, s₁ j = s₂ j) :
    IsMultisetFeasible τ ℱ lam Z (b : ℤ) s₁ t S' ↔
      IsMultisetFeasible τ ℱ lam Z (b : ℤ) s₂ t S' := by
  simp only [isMultisetFeasible_def, filter_range_le_nat hb]
  have hsum : ∑ j ∈ Finset.range (b + 1), (s₁ j : ℝ) = ∑ j ∈ Finset.range (b + 1), (s₂ j : ℝ) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [hs j (Finset.mem_range.mp hj)]
  have hall : (∀ j : ℕ, (j : ℤ) ≤ (b : ℤ) → multisetScaleCard lam S' j = s₁ j) ↔
      (∀ j : ℕ, (j : ℤ) ≤ (b : ℤ) → multisetScaleCard lam S' j = s₂ j) :=
    forall_congr' fun j ↦ imp_congr_right fun hj ↦ by rw [hs j (by omega)]
  rw [hsum, hall]
private lemma factorial_mul_pow_le_factorial_add (M t : ℕ) :
    M.factorial * M ^ t ≤ (M + t).factorial := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc M.factorial * M ^ (t + 1) = (M.factorial * M ^ t) * M := by ring
      _ ≤ (M + t).factorial * (M + t + 1) :=
          (Nat.mul_le_mul_right M ih).trans (Nat.mul_le_mul_left _ (by omega))
      _ = (M + (t + 1)).factorial := by rw [← Nat.add_assoc, Nat.factorial_succ, mul_comm]
private lemma factorial_div_mul_pow_le_inv_pow {K N t : ℕ} {α J : ℝ}
    (hα : 0 ≤ α) (hJ : 0 < J) (hKJ : α * J ≤ (K : ℝ)) :
    (((K * N).factorial : ℝ) / (((K * N) + t).factorial : ℝ)) * (α * (N : ℝ)) ^ t ≤ (J ^ t)⁻¹ := by
  set M := K * N
  have hfac_pos : (0 : ℝ) < ((M + t).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (M + t))
  rw [← one_div, le_div_iff₀ (pow_pos hJ t),
    show (((M.factorial : ℝ) / ((M + t).factorial : ℝ)) * (α * (N : ℝ)) ^ t) * J ^ t =
      ((M.factorial : ℝ) * (α * (N : ℝ) * J) ^ t) / ((M + t).factorial : ℝ) by rw [mul_pow]; ring,
    div_le_one hfac_pos]
  have hle : α * (N : ℝ) * J ≤ (M : ℝ) := by
    simpa only [M, Nat.cast_mul, mul_right_comm α (N : ℝ) J] using
      mul_le_mul_of_nonneg_right hKJ (Nat.cast_nonneg N)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle t)
    (Nat.cast_nonneg _)).trans (by exact_mod_cast factorial_mul_pow_le_factorial_add M t)
private lemma multinomialWeightReal_mul_multisetTermWeight_eq {M N t : ℕ} (α : ℝ)
    (μ : StdSimplex ℝ≥0 X) {W U : X → ℕ} (hW : ∑ x : X, W x = M) (hU : ∑ x : X, U x = t) :
    multinomialWeightReal μ.weights W *
        multisetTermWeight (fun x ↦ α * (N : ℝ) * (μ.weights x : ℝ)) U =
      ((M.factorial : ℝ) / ((M + t).factorial : ℝ)) * (α * (N : ℝ)) ^ t *
        (∏ x : X, ((W x + U x).choose (U x) : ℝ)) *
        multinomialWeightReal μ.weights (W + U) := by
  have hWU : ∑ x : X, (W + U) x = M + t := by simp [Pi.add_apply, Finset.sum_add_distrib, hW, hU]
  have hfac_ne : (((M + t).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [multinomialWeightReal_eq_factorial_mul_multisetTermWeight μ.weights W,
    multinomialWeightReal_eq_factorial_mul_multisetTermWeight μ.weights (W + U),
    multisetTermWeight_const_mul (α * (N : ℝ)) (fun x ↦ (μ.weights x : ℝ)) U, hW, hU, hWU]
  have hmul := multisetTermWeight_mul (fun x : X ↦ (μ.weights x : ℝ)) W U
  calc ((M.factorial : ℝ) * multisetTermWeight (fun x : X ↦ (μ.weights x : ℝ)) W) *
        ((α * (N : ℝ)) ^ t * multisetTermWeight (fun x ↦ (μ.weights x : ℝ)) U)
      = (M.factorial : ℝ) * (α * (N : ℝ)) ^ t * ((∏ x : X, ((W x + U x).choose (U x) : ℝ)) *
          multisetTermWeight (fun x ↦ (μ.weights x : ℝ)) (W + U)) := by rw [← hmul]; ring
    _ = ((M.factorial : ℝ) / ((M + t).factorial : ℝ)) * (α * (N : ℝ)) ^ t *
          (∏ x : X, ((W x + U x).choose (U x) : ℝ)) * (((M + t).factorial : ℝ) *
            multisetTermWeight (fun x ↦ (μ.weights x : ℝ)) (W + U)) := by field_simp [hfac_ne]
private lemma choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hkn : k ≤ n
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)]
private lemma inv_pow_mul_four_pow_le {J : ℝ} (hJ : (10 : ℝ) ^ 16 ≤ J) {S_b t : ℕ}
    (ht1 : 1 ≤ t) (ht9 : 9 * S_b ≤ 10 * t) :
    (J ^ t)⁻¹ * (4 : ℝ) ^ S_b ≤ J ^ (-(1 / 10 : ℝ)) * ((10 : ℝ) ^ (-11 : ℤ)) ^ S_b := by
  have hJ0 : 0 < J := lt_of_lt_of_le (by positivity) hJ
  have hroot : J ^ (1 / 10 : ℝ) * ((10 : ℝ) ^ 12) ^ S_b ≤ J ^ t := by
    refine le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0) (by positivity) ?_
    have hrpow10 : (J ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]; norm_num
    calc (J ^ (1 / 10 : ℝ) * ((10 : ℝ) ^ 12) ^ S_b) ^ 10
        = J * (10 : ℝ) ^ (120 * S_b) := by
          rw [mul_pow, hrpow10, ← pow_mul, ← pow_mul]; congr 1; ring_nf
      _ ≤ J * J ^ (10 * t - 1) := mul_le_mul_of_nonneg_left
          ((pow_le_pow_right₀ (by norm_num) (by omega : 120 * S_b ≤ 16 * (10 * t - 1))).trans
            (by rw [pow_mul]; gcongr)) hJ0.le
      _ = (J ^ t) ^ 10 := by rw [← pow_succ', ← pow_mul]; congr 1; omega
  have hinv : (J ^ t)⁻¹ ≤ J ^ (-(1 / 10 : ℝ)) * ((10 : ℝ) ^ (-12 : ℤ)) ^ S_b := by
    rw [Real.rpow_neg hJ0.le, show (10 : ℝ) ^ (-12 : ℤ) = ((10 : ℝ) ^ 12)⁻¹ by norm_num,
      inv_pow, ← mul_inv]
    exact inv_anti₀ (by positivity) hroot
  refine (mul_le_mul_of_nonneg_right hinv (by positivity)).trans ?_
  rw [mul_assoc, ← mul_pow]; gcongr; norm_num
private lemma sum_multisetSphere_multinomialWeightReal (m : ℕ) (μ : StdSimplex ℝ≥0 X) :
    ∑ Z ∈ multisetSphere X m, multinomialWeightReal μ.weights Z = 1 := by
  classical
  have hEq : multisetSphere X m = Finset.piAntidiag Finset.univ m := by
    ext Z; simp [Finset.mem_piAntidiag]
  rw [hEq, sum_multinomialWeightReal_eq_one m μ]
private noncomputable def multProfSet (b : ℕ) : Finset (Fin (b + 1) → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin (b + 1) ↦
    insert 0 ((Finset.range (b + 1)).image (100 ^ ·))).filter fun prof ↦
      0 < prof ⟨b, Nat.lt_succ_self b⟩ ∧ ∀ j : Fin (b + 1), IsLegalScaleCard j.1 (prof j)
private lemma card_multProfSet_le (b : ℕ) : (multProfSet b).card ≤ (b + 2) ^ (b + 1) := by
  classical
  let choices := insert (0 : ℕ) ((Finset.range (b + 1)).image (100 ^ ·))
  have hc : choices.card ≤ b + 2 := (Finset.card_insert_le _ _).trans (by
    have := Finset.card_image_le (f := (100 ^ ·)) (s := Finset.range (b + 1))
    rw [Finset.card_range] at this; omega)
  calc (multProfSet b).card
      ≤ ∏ _ : Fin (b + 1), choices.card :=
        (Finset.card_filter_le _ _).trans (Fintype.card_piFinset _).le
    _ = choices.card ^ (b + 1) := by simp
    _ ≤ (b + 2) ^ (b + 1) := Nat.pow_le_pow_left hc (b + 1)
private noncomputable def multAVec (τ : ℕ) (ℱ : Set (X → ℕ)) (lam : (X → ℕ) → X → ℝ)
    (b : ℕ) (prof : Fin (b + 1) → ℕ) (t : ℕ) (Z : X → ℕ) : X → ℕ := by
  classical
  let extProf : ℕ → ℕ := fun j ↦ if hj : j < b + 1 then prof ⟨j, hj⟩ else 0
  exact if h : ∃ S' : X → ℕ, IsMultisetFeasible τ ℱ lam Z (b : ℤ) extProf t S' then
    (Finset.range (b + 1)).sup (multisetScaleSlice lam h.choose)
  else 0
private lemma sum_multAVec_le (τ : ℕ) (ℱ : Set (X → ℕ)) (lam : (X → ℕ) → X → ℝ) (b : ℕ)
    (prof : Fin (b + 1) → ℕ) (t : ℕ) (Z : X → ℕ) :
    ∑ i : X, multAVec τ ℱ lam b prof t Z i ≤ ∑ j : Fin (b + 1), prof j := by
  classical
  dsimp [multAVec]; split_ifs with h
  · rw [sum_sup_multisetScaleSlice]
    have h1 : ∑ j : Fin (b + 1), prof j =
        ∑ j : Fin (b + 1), (if hj : j.1 < b + 1 then prof ⟨j.1, hj⟩ else 0) :=
      Finset.sum_congr rfl fun j _ ↦ by simp only [j.2, ↓reduceDIte]
    rw [h1, Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < b + 1 then prof ⟨k, hk⟩ else 0) (b + 1)]
    exact (Finset.sum_congr rfl fun j hj ↦
      ((isMultisetFeasible_def _ _ _ _ _ _ _ _).mp h.choose_spec).2.1 j
        (by have := Finset.mem_range.mp hj; omega)).le
  · simp
private lemma multisetCover_pair_mem_target {τ M : ℕ} {ℱ : Set (X → ℕ)} {hℱ : ℱ.Finite}
    {lam : (X → ℕ) → X → ℝ}
    (hsc : ∀ S ∈ ℱ, ∀ i, S i ≠ 0 → ∃ j ≤ τ, lam S i = (100 : ℝ) ^ (-(j : ℤ)))
    (hnn : ∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i)
    (hlegal : ∀ S ∈ ℱ, ∀ j : ℕ, IsLegalScaleCard j (multisetScaleCard lam S j))
    (hlb : ∀ S ∈ ℱ, (100 : ℝ) ^ (-4 : ℤ) ≤ ∑ i : X, (S i : ℝ) * lam S i)
    {W U : X → ℕ} (hWbad : W ∈ badMultisets ℱ lam M) (hUcov : U ∈ multisetCover τ hℱ lam W) :
    ∃ (b : ℕ) (prof : Fin (b + 1) → ℕ), b ≤ τ ∧ prof ∈ multProfSet b ∧
      1 ≤ ∑ i : X, U i ∧ ∑ i : X, U i ≤ ∑ j : Fin (b + 1), prof j ∧
      9 * (∑ j : Fin (b + 1), prof j) ≤ 10 * (∑ i : X, U i) ∧
      W + U ∈ multisetSphere X (M + ∑ i : X, U i) ∧
      U ≤ multAVec τ ℱ lam b prof (∑ i : X, U i) (W + U) ∧
      ∀ x : X, U x ≠ 0 → (W + U) x = multAVec τ ℱ lam b prof (∑ i : X, U i) (W + U) x := by
  classical
  obtain ⟨hWsum, hWlt⟩ := mem_badMultisets_iff.mp hWbad
  obtain ⟨S, hS, hTU⟩ := mem_multisetCover_iff.mp hUcov
  have hex_frag : ∃ b₀ U₀, IsMultisetFragment τ ℱ lam S W b₀ U₀ :=
    ⟨(τ : ℤ), S - W, isMultisetFragment_sub hS (hsc S hS) W⟩
  have hfrag := (isMultisetFragment_def _ _ _ _ _ _ _).mp
    (isMultisetFragment_minMultisetFragment hex_frag)
  obtain ⟨b, hb_eq⟩ := Int.eq_ofNat_of_zero_le
    (minMultisetFragmentIndex_nonneg_of_bad hS hsc hnn hlb hWlt)
  have hbτ : b ≤ τ := by have := hfrag.2.2.1; omega
  have hsb_pos := multisetScaleCard_pos_of_minMultisetFragmentIndex_eq hex_frag hb_eq
  let prof : Fin (b + 1) → ℕ := fun j ↦ multisetScaleCard lam S j.1
  have hprof_mem : prof ∈ multProfSet b := by
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ ?_, hsb_pos,
      fun j ↦ hlegal S hS j.1⟩
    by_cases h0 : multisetScaleCard lam S j.1 = 0
    · exact Finset.mem_insert.mpr (Or.inl h0)
    · obtain ⟨k, hkj, hkEq⟩ := (hlegal S hS j.1).exists_pow_le_of_pos (Nat.pos_of_ne_zero h0)
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
        ⟨k, Finset.mem_range.mpr (by omega), hkEq.symm⟩))
  let extProf : ℕ → ℕ := fun j ↦ if hj : j < b + 1 then prof ⟨j, hj⟩ else 0
  have hcongr : ∀ Z' t' S', IsMultisetFeasible τ ℱ lam Z' (b : ℤ) extProf t' S' ↔
      IsMultisetFeasible τ ℱ lam Z' (b : ℤ) (multisetScaleCard lam S) t' S' :=
    fun _ _ _ ↦ isMultisetFeasible_congr_profile hbτ fun j hj ↦ by
      simp only [extProf, hj, ↓reduceDIte, prof]
  set t := ∑ i : X, U i
  have hhas : ∃ S' : X → ℕ, IsMultisetFeasible τ ℱ lam (W + U) (b : ℤ) extProf t S' := by
    obtain ⟨S', hfeas⟩ := hfrag.2.2.2; rw [hb_eq, hTU] at hfeas
    exact ⟨S', (hcongr _ _ _).mpr hfeas⟩
  have hfeas_rep : IsMultisetFeasible τ ℱ lam (W + minMultisetFragment τ ℱ lam S W)
      (minMultisetFragmentIndex τ ℱ lam S W) (multisetScaleCard lam S)
      (∑ i : X, minMultisetFragment τ ℱ lam S W i) hhas.choose := by
    rw [hb_eq, hTU]; exact (hcongr _ _ _).mp hhas.choose_spec
  have hobsT := sup_multisetScaleSlice_sub_eq_minMultisetFragment hex_frag hfeas_rep
  rw [hb_eq, filter_range_le_nat hbτ, hTU] at hobsT
  have hA_eq : multAVec τ ℱ lam b prof t (W + U) =
      (Finset.range (b + 1)).sup (multisetScaleSlice lam hhas.choose) := by
    simp only [multAVec, extProf]; rw [dite_eq_left hhas]
  have hU_leA : U ≤ multAVec τ ℱ lam b prof t (W + U) := fun i ↦ by
    have hi := congrFun hobsT i; rw [Pi.sub_apply] at hi; rw [hA_eq, ← hi]; exact Nat.sub_le _ _
  have hWU_x : ∀ x : X, U x ≠ 0 → (W + U) x = multAVec τ ℱ lam b prof t (W + U) x := fun x hx ↦ by
    have hpos : 0 < minMultisetFragment τ ℱ lam S W x := hTU ▸ Nat.pos_of_ne_zero hx
    have hadd := (add_minMultisetFragment_eq_sup_of_pos hex_frag hfeas_rep hpos).1
    rw [hb_eq, filter_range_le_nat hbτ, hTU] at hadd; rw [hA_eq, Pi.add_apply, hadd]
  have hobsT' := nine_tenths_sum_le_sum_minMultisetFragment hex_frag hfeas_rep
  rw [hb_eq, filter_range_le_nat hbτ, hTU] at hobsT'
  have h9 : 9 * (∑ j, prof j) ≤ 10 * t := by
    have hreal : (9 : ℝ) * ((∑ j, prof j : ℕ) : ℝ) ≤ 10 * (t : ℝ) := by
      dsimp only [t, prof]
      rw [Fin.sum_univ_eq_sum_range (multisetScaleCard lam S) (b + 1), Nat.cast_sum, Nat.cast_sum]
      linarith
    exact_mod_cast hreal
  have hprof_pos : 1 ≤ ∑ j, prof j := by
    have := Finset.single_le_sum (f := prof) (fun j _ ↦ Nat.zero_le (prof j))
      (Finset.mem_univ (⟨b, Nat.lt_succ_self b⟩ : Fin (b + 1)))
    have : 0 < prof ⟨b, Nat.lt_succ_self b⟩ := hsb_pos; omega
  have ht_le : t ≤ ∑ j, prof j := (Finset.sum_le_sum fun i _ ↦ hU_leA i).trans
    (sum_multAVec_le τ ℱ lam b prof t (W + U))
  have hZ_mem : W + U ∈ multisetSphere X (M + t) :=
    mem_multisetSphere_iff.mpr (by simp [Pi.add_apply, Finset.sum_add_distrib, hWsum, t])
  exact ⟨b, prof, hbτ, hprof_mem, by omega, ht_le, h9, hZ_mem, hU_leA, hWU_x⟩
private noncomputable def multURange (τ : ℕ) (ℱ : Set (X → ℕ))
    (lam : (X → ℕ) → X → ℝ) (b : ℕ) (prof : Fin (b + 1) → ℕ) (t : ℕ) (Z : X → ℕ) :
    Finset (X → ℕ) := by
  classical
  exact (Fintype.piFinset fun i : X ↦ Finset.range (multAVec τ ℱ lam b prof t Z i + 1)).filter
    fun U ↦ ∑ i : X, U i = t ∧ ∀ x : X, U x ≠ 0 → Z x = multAVec τ ℱ lam b prof t Z x

private lemma mem_multURange {τ : ℕ} {ℱ : Set (X → ℕ)}
    {lam : (X → ℕ) → X → ℝ} {b : ℕ} {prof : Fin (b + 1) → ℕ} {t : ℕ} {Z U : X → ℕ} :
    U ∈ multURange τ ℱ lam b prof t Z ↔
      (∀ i : X, U i ≤ multAVec τ ℱ lam b prof t Z i) ∧
        ∑ i : X, U i = t ∧ ∀ x : X, U x ≠ 0 → Z x = multAVec τ ℱ lam b prof t Z x := by
  dsimp only [multURange]
  simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, Nat.lt_succ_iff]
private lemma multiset_target_sum_le {τ K N : ℕ} {J : ℝ} (hJ : (10 : ℝ) ^ 16 ≤ J)
    (μ : StdSimplex ℝ≥0 X) {ℱ : Set (X → ℕ)} {lam : (X → ℕ) → X → ℝ} :
    let tRange : ∀ b : ℕ, (Fin (b + 1) → ℕ) → Finset ℕ := fun _ prof ↦
      (Finset.Icc 1 (∑ j, prof j)).filter fun t ↦ 9 * (∑ j, prof j) ≤ 10 * t
    ∑ b ∈ Finset.range (τ + 1), ∑ prof ∈ multProfSet b, ∑ t ∈ tRange b prof,
        ∑ Z ∈ multisetSphere X (K * N + t), ∑ _U ∈ multURange τ ℱ lam b prof t Z,
          (J ^ t)⁻¹ * (2 : ℝ) ^ (∑ j : Fin (b + 1), prof j) * multinomialWeightReal μ.weights Z ≤
      J ^ (-(1 / 10 : ℝ)) := by
  classical
  intro tRange
  set M := K * N
  have hU_card : ∀ b (prof : Fin (b + 1) → ℕ) t Z,
      (multURange τ ℱ lam b prof t Z).card ≤ 2 ^ (∑ j : Fin (b + 1), prof j) := fun b prof t Z ↦ by
    have hprod : ∏ i : X, (Finset.range (multAVec τ ℱ lam b prof t Z i + 1)).card ≤
        ∏ i : X, 2 ^ (multAVec τ ℱ lam b prof t Z i) := by
      gcongr with i; rw [Finset.card_range]; exact Nat.lt_two_pow_self
    exact (((Finset.card_filter_le _ _).trans (Fintype.card_piFinset _).le).trans
      (hprod.trans (Finset.prod_pow_eq_pow_sum _ _ _).le)).trans
      (Nat.pow_le_pow_right (by norm_num) (sum_multAVec_le τ ℱ lam b prof t Z))
  have hinner : ∀ b ∈ Finset.range (τ + 1), ∑ prof ∈ multProfSet b, ∑ t ∈ tRange b prof,
      ∑ Z ∈ multisetSphere X (M + t), ∑ _U ∈ multURange τ ℱ lam b prof t Z,
        (J ^ t)⁻¹ * (2 : ℝ) ^ (∑ j : Fin (b + 1), prof j) * multinomialWeightReal μ.weights Z ≤
      J ^ (-(1 / 10 : ℝ)) *
        (if b < 6 then ((b + 2 : ℝ) ^ (b + 1)) * (10 : ℝ) ^ (-10 : ℤ)
         else ((10 : ℝ) ^ (-9 : ℤ)) ^ (b + 1)) := by
    intro b _
    have hprof_step : ∀ prof ∈ multProfSet b, ∑ t ∈ tRange b prof,
        ∑ Z ∈ multisetSphere X (M + t), ∑ _U ∈ multURange τ ℱ lam b prof t Z,
          (J ^ t)⁻¹ * (2 : ℝ) ^ (∑ j : Fin (b + 1), prof j) * multinomialWeightReal μ.weights Z ≤
        J ^ (-(1 / 10 : ℝ)) * ((10 : ℝ) ^ (-10 : ℤ)) ^ (∑ j : Fin (b + 1), prof j) := by
      intro prof _; set S_b := ∑ j : Fin (b + 1), prof j
      have ht_step : ∀ t ∈ tRange b prof,
          ∑ Z ∈ multisetSphere X (M + t), ∑ _U ∈ multURange τ ℱ lam b prof t Z,
            (J ^ t)⁻¹ * (2 : ℝ) ^ S_b * multinomialWeightReal μ.weights Z ≤
          J ^ (-(1 / 10 : ℝ)) * ((10 : ℝ) ^ (-11 : ℤ)) ^ S_b := by
        intro t ht; obtain ⟨htIcc, ht9⟩ := Finset.mem_filter.mp ht
        refine ((Finset.sum_le_sum fun Z _ ↦ ?_).trans_eq (by
          rw [← Finset.mul_sum, sum_multisetSphere_multinomialWeightReal (M + t) μ, mul_one])).trans
          (inv_pow_mul_four_pow_le hJ (Finset.mem_Icc.mp htIcc).1 ht9)
        have hc := Finset.sum_le_card_nsmul (multURange τ ℱ lam b prof t Z)
          (fun _ ↦ (J ^ t)⁻¹ * (2 : ℝ) ^ S_b * multinomialWeightReal μ.weights Z)
          ((J ^ t)⁻¹ * (2 : ℝ) ^ S_b * multinomialWeightReal μ.weights Z) (fun _ _ ↦ le_rfl)
        rw [nsmul_eq_mul] at hc
        have hcard_r : ((multURange τ ℱ lam b prof t Z).card : ℝ) ≤ (2 : ℝ) ^ S_b := by
          exact_mod_cast hU_card b prof t Z
        refine hc.trans ((mul_le_mul_of_nonneg_right hcard_r (mul_nonneg (by positivity)
          (multinomialWeightReal_nonneg μ.weights Z))).trans_eq ?_)
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
      have ht_card : ((tRange b prof).card : ℝ) ≤ (2 : ℝ) ^ S_b := by
        have h1 : (tRange b prof).card ≤ S_b :=
          (Finset.card_filter_le _ _).trans (by simp : (Finset.Icc 1 S_b).card ≤ S_b)
        exact_mod_cast h1.trans Nat.lt_two_pow_self.le
      calc ∑ t ∈ tRange b prof, ∑ Z ∈ multisetSphere X (M + t),
            ∑ _U ∈ multURange τ ℱ lam b prof t Z,
            (J ^ t)⁻¹ * (2 : ℝ) ^ S_b * multinomialWeightReal μ.weights Z
          ≤ J ^ (-(1 / 10 : ℝ)) * (((tRange b prof).card : ℝ) * ((10 : ℝ) ^ (-11 : ℤ)) ^ S_b) := by
            refine (Finset.sum_le_sum ht_step).trans_eq ?_
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ J ^ (-(1 / 10 : ℝ)) * (2 * (10 : ℝ) ^ (-11 : ℤ)) ^ S_b := by rw [mul_pow]; gcongr
        _ ≤ J ^ (-(1 / 10 : ℝ)) * ((10 : ℝ) ^ (-10 : ℤ)) ^ S_b := by gcongr; norm_num
    exact ((Finset.sum_le_sum hprof_step).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left (sum_prof_pow_le (multProfSet b) (card_multProfSet_le b)
        fun prof hp' ↦ (Finset.mem_filter.mp hp').2) (by positivity))
  exact ((Finset.sum_le_sum hinner).trans_eq (Finset.mul_sum _ _ _).symm).trans
    (by simpa using mul_le_mul_of_nonneg_left (sum_scale_cost_le_one τ) (by positivity))

/-- General-scale master multiset covering cost bound: when $\alpha \ge 0$, $J \ge 10^{16}$,
$\alpha J \le K$, and every $S \in \mathcal{F}$ in a finite family $\mathcal{F}$ has nonnegative
dyadic-100 scales at most $\tau$ on its support, legal scale cardinalities `IsLegalScaleCard`, and
total weight at least $100^{-4}$, the multinomial-weighted cover cost of `multisetCover τ hℱ lam W`
wrt $\nu(x) = \alpha N \mu(x)$ summed over bad multisets
$W \in \mathrm{badMultisets}\;\mathcal{F}\;\mathrm{lam}\;(K N)$ is at most $J^{-1/10}$. -/
theorem sum_badMultisets_multisetCover_const_mul_le {τ K N : ℕ} {α J : ℝ}
    (hα : 0 ≤ α) (hJ : (10 : ℝ) ^ 16 ≤ J) (hKJ : α * J ≤ (K : ℝ)) (μ : StdSimplex ℝ≥0 X)
    {ℱ : Set (X → ℕ)} (hℱ : ℱ.Finite) {lam : (X → ℕ) → X → ℝ}
    (hsc : ∀ S ∈ ℱ, ∀ i, S i ≠ 0 → ∃ j ≤ τ, lam S i = (100 : ℝ) ^ (-(j : ℤ)))
    (hnn : ∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i)
    (hlegal : ∀ S ∈ ℱ, ∀ j : ℕ, IsLegalScaleCard j (multisetScaleCard lam S j))
    (hlb : ∀ S ∈ ℱ, (100 : ℝ) ^ (-4 : ℤ) ≤ ∑ i : X, (S i : ℝ) * lam S i) :
    ∑ W ∈ badMultisets ℱ lam (K * N), multinomialWeightReal μ.weights W *
      (∑ U ∈ multisetCover τ hℱ lam W,
        multisetTermWeight (fun x ↦ α * (N : ℝ) * (μ.weights x : ℝ)) U) ≤ J ^ (-(1 / 10 : ℝ)) := by
  classical
  set M := K * N
  let ν_α : X → ℝ := fun x ↦ α * (N : ℝ) * (μ.weights x : ℝ)
  have hJ0 : 0 < J := lt_of_lt_of_le (by positivity) hJ
  let tRange : ∀ b : ℕ, (Fin (b + 1) → ℕ) → Finset ℕ := fun _ prof ↦
    (Finset.Icc 1 (∑ j, prof j)).filter fun t ↦ 9 * (∑ j, prof j) ≤ 10 * t
  have hU_choose : ∀ b (prof : Fin (b + 1) → ℕ) t Z, ∀ U ∈ multURange τ ℱ lam b prof t Z,
      ∏ x : X, ((Z x).choose (U x) : ℝ) ≤ (2 : ℝ) ^ (∑ j : Fin (b + 1), prof j) := by
    intro b prof t Z U hU
    have hZU := (mem_multURange.mp hU).2.2
    have hprod : ∏ x : X, (Z x).choose (U x) ≤ ∏ x : X, 2 ^ (multAVec τ ℱ lam b prof t Z x) := by
      gcongr with x
      by_cases hx : U x = 0
      · rw [hx, Nat.choose_zero_right]; exact Nat.one_le_two_pow
      · rw [hZU x hx]; exact choose_le_two_pow _ _
    exact_mod_cast (hprod.trans (Finset.prod_pow_eq_pow_sum _ _ _).le).trans
      (Nat.pow_le_pow_right (by norm_num) (sum_multAVec_le τ ℱ lam b prof t Z))
  let Dom : Finset (Σ _ : X → ℕ, X → ℕ) :=
    (badMultisets ℱ lam M).sigma fun W ↦ multisetCover τ hℱ lam W
  let Entry := Σ b : ℕ, Σ _ : Fin (b + 1) → ℕ, Σ _ : ℕ, Σ _ : X → ℕ, (X → ℕ)
  let Target : Finset Entry :=
    (Finset.range (τ + 1)).sigma fun b ↦ (multProfSet b).sigma fun prof ↦
      (tRange b prof).sigma fun t ↦ (multisetSphere X (M + t)).sigma fun Z ↦
        multURange τ ℱ lam b prof t Z
  let wtDom : (Σ _ : X → ℕ, X → ℕ) → ℝ := fun q ↦
    multinomialWeightReal μ.weights q.1 * multisetTermWeight ν_α q.2
  let wtEntry : Entry → ℝ := fun e ↦
    (J ^ e.2.2.1)⁻¹ * (2 : ℝ) ^ (∑ j, e.2.1 j) * multinomialWeightReal μ.weights e.2.2.2.1
  have hwtEntry_nn : ∀ e : Entry, 0 ≤ wtEntry e := fun e ↦
    mul_nonneg (by positivity) (multinomialWeightReal_nonneg μ.weights _)
  have hex_map : ∀ q ∈ Dom, ∃ e ∈ Target, e.2.2.2 = ⟨q.1 + q.2, q.2⟩ ∧ wtDom q ≤ wtEntry e := by
    rintro ⟨W, U⟩ hq
    obtain ⟨hWbad, hUcov⟩ : W ∈ badMultisets ℱ lam M ∧ U ∈ multisetCover τ hℱ lam W :=
      Finset.mem_sigma.mp hq
    have hWsum := (mem_badMultisets_iff.mp hWbad).1
    obtain ⟨b, prof, hbτ, hprof_mem, ht1, ht_le, h9, hZ_mem, hU_leA, hWU_x⟩ :=
      multisetCover_pair_mem_target hsc hnn hlegal hlb hWbad hUcov
    set t := ∑ i : X, U i
    have ht_mem : t ∈ tRange b prof :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, ht_le⟩, h9⟩
    have hU_mem : U ∈ multURange τ ℱ lam b prof t (W + U) :=
      mem_multURange.mpr ⟨hU_leA, rfl, hWU_x⟩
    refine ⟨⟨b, prof, t, W + U, U⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr
      (Nat.lt_succ_of_le hbτ), Finset.mem_sigma.mpr ⟨hprof_mem, Finset.mem_sigma.mpr ⟨ht_mem,
        Finset.mem_sigma.mpr ⟨hZ_mem, hU_mem⟩⟩⟩⟩, rfl, ?_⟩
    dsimp only [wtDom, wtEntry]
    rw [multinomialWeightReal_mul_multisetTermWeight_eq α μ hWsum rfl]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (factorial_div_mul_pow_le_inv_pow hα hJ0 hKJ)
        (hU_choose b prof t (W + U) U hU_mem)
        (Finset.prod_nonneg fun x _ ↦ Nat.cast_nonneg _) (by positivity))
      (multinomialWeightReal_nonneg μ.weights (W + U))
  choose f hf_mem hf_ZU hf_wt using fun q (hq : q ∈ Dom) ↦ hex_map q hq
  let fMap : (Σ _ : X → ℕ, X → ℕ) → Entry := fun q ↦
    if hq : q ∈ Dom then f q hq else ⟨0, fun _ ↦ 0, 0, 0, 0⟩
  have hf_inj : Set.InjOn fMap Dom := by
    rintro ⟨W₁, U₁⟩ hq₁ ⟨W₂, U₂⟩ hq₂ hEq
    have hEq' : f ⟨W₁, U₁⟩ (Finset.mem_coe.mp hq₁) = f ⟨W₂, U₂⟩ (Finset.mem_coe.mp hq₂) := by
      simpa only [fMap, Finset.mem_coe.mp hq₁, Finset.mem_coe.mp hq₂, ↓reduceDIte] using hEq
    have hZU := (hf_ZU _ (Finset.mem_coe.mp hq₁)).symm.trans
      ((congrArg (·.2.2.2) hEq').trans (hf_ZU _ (Finset.mem_coe.mp hq₂)))
    have hU : U₁ = U₂ := congrArg Sigma.snd hZU; subst hU
    have hZ : W₁ + U₁ = W₂ + U₁ := congrArg Sigma.fst hZU
    congr 1; ext x; exact Nat.add_right_cancel (congrFun hZ x)
  have hdom_sum : ∑ W ∈ badMultisets ℱ lam M, multinomialWeightReal μ.weights W *
      (∑ U ∈ multisetCover τ hℱ lam W, multisetTermWeight ν_α U) = ∑ q ∈ Dom, wtDom q := by
    simp [Dom, wtDom, Finset.sum_sigma', Finset.mul_sum]
  have hle_T : ∑ q ∈ Dom, wtDom q ≤ ∑ e ∈ Target, wtEntry e :=
    ((Finset.sum_le_sum fun q hq ↦ by simpa [fMap, hq] using hf_wt q hq).trans_eq
      (Finset.sum_image hf_inj).symm).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ by
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
        simpa [fMap, hq] using hf_mem q hq) fun e _ _ ↦ hwtEntry_nn e)
  refine (hdom_sum.le.trans hle_T).trans ?_
  have htarget_eq : ∑ e ∈ Target, wtEntry e =
      ∑ b ∈ Finset.range (τ + 1), ∑ prof ∈ multProfSet b, ∑ t ∈ tRange b prof,
        ∑ Z ∈ multisetSphere X (M + t), ∑ _U ∈ multURange τ ℱ lam b prof t Z,
          (J ^ t)⁻¹ * (2 : ℝ) ^ (∑ j : Fin (b + 1), prof j) *
            multinomialWeightReal μ.weights Z := by
    dsimp only [Target, wtEntry]
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun prof _ ↦ ?_
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_sigma]
  rw [htarget_eq]
  exact multiset_target_sum_le hJ μ

/-- Exponential-scale master multiset covering cost bound: when $J_0 \ge 10^{17}$, $J_0 \le K$,
and every $S \in \mathcal{F}$ in a finite family $\mathcal{F}$ has nonnegative dyadic-100 scales
at most $\tau$ on its support, legal scale cardinalities `IsLegalScaleCard`, and total weight at
least $100^{-4}$, the multinomial-weighted cover cost of `multisetCover τ hℱ lam W` wrt
$\nu(x) = e N \mu(x)$ summed over $W \in \mathrm{badMultisets}\;\mathcal{F}\;\mathrm{lam}\;(K N)$
is at most $J_0^{-1/20}$. -/
theorem sum_badMultisets_multisetCover_exp_mul_le {τ K N : ℕ} {J₀ : ℝ}
    (hJ₀ : (10 : ℝ) ^ 17 ≤ J₀) (hKJ₀ : J₀ ≤ (K : ℝ)) (μ : StdSimplex ℝ≥0 X)
    {ℱ : Set (X → ℕ)} (hℱ : ℱ.Finite) {lam : (X → ℕ) → X → ℝ}
    (hsc : ∀ S ∈ ℱ, ∀ i, S i ≠ 0 → ∃ j ≤ τ, lam S i = (100 : ℝ) ^ (-(j : ℤ)))
    (hnn : ∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i)
    (hlegal : ∀ S ∈ ℱ, ∀ j : ℕ, IsLegalScaleCard j (multisetScaleCard lam S j))
    (hlb : ∀ S ∈ ℱ, (100 : ℝ) ^ (-4 : ℤ) ≤ ∑ i : X, (S i : ℝ) * lam S i) :
    ∑ W ∈ badMultisets ℱ lam (K * N), (multinomialMeasure (K * N) μ).real {W} *
      (∑ U ∈ multisetCover τ hℱ lam W,
        multisetTermWeight (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) U) ≤
      J₀ ^ (-(1 / 20 : ℝ)) := by
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hexp_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have hJ₀_pos : 0 < J₀ := lt_of_lt_of_le (by positivity) hJ₀
  set J : ℝ := J₀ / Real.exp 1
  have hJ : (10 : ℝ) ^ 16 ≤ J := (le_div_iff₀ hexp_pos).mpr
    ((mul_le_mul_of_nonneg_left hexp_lt3.le (by positivity)).trans
      ((by norm_num : (10 : ℝ) ^ 16 * 3 ≤ (10 : ℝ) ^ 17).trans hJ₀))
  have hKJ : Real.exp 1 * J ≤ (K : ℝ) := (mul_div_cancel₀ _ hexp_pos.ne').le.trans hKJ₀
  refine (Finset.sum_congr rfl fun W hW ↦ by
    simp only [measureReal_def, multinomialMeasure_singleton, (mem_badMultisets_iff.mp hW).1,
      ↓reduceIte, multinomialWeight_toReal]).le.trans
    ((sum_badMultisets_multisetCover_const_mul_le hexp_pos.le hJ hKJ μ hℱ hsc hnn hlegal
      hlb).trans ?_)
  have hJ_pos : 0 < J := div_pos hJ₀_pos hexp_pos
  rw [Real.rpow_neg hJ_pos.le, Real.rpow_neg hJ₀_pos.le]
  refine inv_anti₀ (Real.rpow_pos_of_pos hJ₀_pos _)
    (le_of_pow_le_pow_left₀ (by norm_num : 20 ≠ 0) (by positivity) ?_)
  have h20_lhs : (J₀ ^ (1 / 20 : ℝ)) ^ (20 : ℕ) = J₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ₀_pos.le]; norm_num
  have h20_rhs : (J ^ (1 / 10 : ℝ)) ^ (20 : ℕ) = J ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ_pos.le,
      show (1 / 10 : ℝ) * (20 : ℕ) = 2 by norm_num, Real.rpow_two]
  have hexp_sq : Real.exp 1 ^ 2 ≤ J₀ := (by nlinarith : Real.exp 1 ^ 2 ≤ 9).trans
    ((by norm_num : (9 : ℝ) ≤ (10 : ℝ) ^ 17).trans hJ₀)
  rw [h20_lhs, h20_rhs, div_pow, le_div_iff₀ (pow_pos hexp_pos 2), sq J₀]
  exact mul_le_mul_of_nonneg_left hexp_sq hJ₀_pos.le

/-- Existential-constant master multiset covering cost bound: there exist universal constants
$c > 0$ and $J_{\min} > 0$ such that for every $J_0 \ge J_{\min}$, finite type $X$, $K, N, \tau$,
$J_0 \le K$, $\mu \in \Delta(X)$, and finite preprocessed family $\mathcal{F}$ with nonnegative
dyadic-100 weights at scales at most $\tau$, legal scale cardinalities `IsLegalScaleCard`, and
total weight at least $100^{-4}$, the multinomial-weighted cover cost of
`multisetCover τ hℱ lam W` wrt $\nu(x) = e N \mu(x)$ summed over bad multisets
$W \in \mathrm{badMultisets}\;\mathcal{F}\;\mathrm{lam}\;(K N)$ is at most $J_0^{-c}$. -/
theorem exists_multiset_covering_cost_bound :
    ∃ c > (0 : ℝ), ∃ J_min > (0 : ℝ), ∀ (J₀ : ℝ), J_min ≤ J₀ →
      ∀ (X : Type*) [Fintype X] (τ K N : ℕ) (μ : StdSimplex ℝ≥0 X)
        (ℱ : Set (X → ℕ)) (hℱ : ℱ.Finite) (lam : (X → ℕ) → X → ℝ),
        J₀ ≤ (K : ℝ) →
        (∀ S ∈ ℱ, ∀ i, S i ≠ 0 → ∃ j ≤ τ, lam S i = (100 : ℝ) ^ (-(j : ℤ))) →
        (∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i) →
        (∀ S ∈ ℱ, ∀ j : ℕ, IsLegalScaleCard j (multisetScaleCard lam S j)) →
        (∀ S ∈ ℱ, (100 : ℝ) ^ (-4 : ℤ) ≤ ∑ i : X, (S i : ℝ) * lam S i) →
        ∑ W ∈ badMultisets ℱ lam (K * N), (multinomialMeasure (K * N) μ).real {W} *
          (∑ U ∈ multisetCover τ hℱ lam W,
            multisetTermWeight (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) U) ≤ J₀ ^ (-c) :=
  ⟨1 / 20, by norm_num, (10 : ℝ) ^ 17, by positivity,
    fun _ hJ₀ _ _ _ _ _ μ _ hℱ _ hKJ₀ hsc hnn hleg hlb ↦
      sum_badMultisets_multisetCover_exp_mul_le hJ₀ hKJ₀ μ hℱ hsc hnn hleg hlb⟩

end MasterMultisetCoveringLemma

/-! ### 3. Multinomial Expectation Lower Bounds -/

section MultisetMultinomialExpectation
variable {X : Type*} [Fintype X]

private lemma ceil_exp_one_add_one : Nat.ceil (Real.exp 1) + 1 = 4 := by
  have hgt : ((2 : ℕ) : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; norm_num at this ⊢; linarith
  have hle : Real.exp 1 ≤ ((3 : ℕ) : ℝ) := by
    have := Real.exp_one_lt_d9; norm_num at this ⊢; linarith
  have hceil : Nat.ceil (Real.exp 1) = 3 := le_antisymm (Nat.ceil_le.mpr hle) (Nat.lt_ceil.mpr hgt)
  omega
private lemma exists_good_multisets_of_not_hasMultisetCoverOfCostLe
    {α : ℝ} (hα : 0 < α) {K N : ℕ} (hN : 1 ≤ N) (hK : (Nat.ceil α + 1) * 10 ^ 16 ≤ K)
    (μ : StdSimplex ℝ≥0 X) {ℱ : Set (X → ℕ)} {lam : (X → ℕ) → X → ℝ}
    (hnot_cov : ¬ HasMultisetCoverOfCostLe (fun x ↦ α * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ)
    (hlam_nn : ∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, (S i : ℝ) * lam S i) :
    (∃ S₀ ∈ ℱ, True) ∧ ∃ goodW : Finset (X → ℕ), (∀ W ∈ goodW, ∑ i : X, W i = K * N) ∧
      (3 / 5 : ℝ) ≤ ∑ W ∈ goodW, multinomialWeightReal μ.weights W ∧
      ∀ W ∈ goodW, ∃ S ∈ ℱ, (10 : ℝ) ^ (-10 : ℤ) ≤ ∑ i : X, (W i : ℝ) * lam S i := by
  classical
  let ν_α : X → ℝ := fun x ↦ α * (N : ℝ) * (μ.weights x : ℝ)
  have hν_nn : ∀ x, 0 ≤ ν_α x := fun x ↦
    mul_nonneg (mul_nonneg hα.le (Nat.cast_nonneg N)) (μ.weights x).2
  set B_max : ℕ := 10 * (Nat.ceil α + 1) * N
  let ℱ₀ : Set (X → ℕ) := {S ∈ ℱ | ∑ i : X, S i < B_max}
  have hℱ₀_sub : ℱ₀ ⊆ ℱ := fun _ hS ↦ hS.1
  have hℱ₀_bdd : ∀ S ∈ ℱ₀, ∑ i : X, S i ≤ B_max := fun _ hS ↦ hS.2.le
  have hnot_cov₀ : ¬ HasMultisetCoverOfCostLe ν_α (1 / 4) ℱ₀ := by
    intro hcov₀
    have htail : HasMultisetCoverOfCostLe ν_α (1 / 8) {S ∈ ℱ | B_max ≤ ∑ i : X, S i} :=
      (hasMultisetCoverOfCostLe_tail_const_mul hα.le hN μ).mono fun _ hS ↦ hS.2
    refine hnot_cov (((hcov₀.union htail (by norm_num) (by norm_num)).mono_cost
      (by norm_num : (1 / 4 : ℝ) + 1 / 8 ≤ 1 / 2)).mono fun S hS ↦ ?_)
    exact if hlt : ∑ i : X, S i < B_max then Or.inl ⟨hS, hlt⟩ else Or.inr ⟨hS, not_lt.mp hlt⟩
  obtain ⟨ℱ', scale', lam', hℱ'_fin, -, hsub', hsc', hleg', hlb', hsup'⟩ :=
    exists_preprocessed_multiset_family hℱ₀_bdd (fun S hS ↦ hlam_nn S hS.1)
      (fun S hS ↦ hlam_lb S hS.1)
  have hnot_cov' : ¬ HasMultisetCoverOfCostLe ν_α (1 / 4) ℱ' := fun hcov' ↦
    hnot_cov₀ (hcov'.of_forall_exists_le hsub')
  have hℱ₀_ne : ℱ₀.Nonempty := by
    by_contra hne
    exact hnot_cov₀ (Set.not_nonempty_iff_eq_empty.mp hne ▸ hasMultisetCoverOfCostLe_empty ν_α _)
  have ⟨S₀, hS₀⟩ := hℱ₀_ne
  let τ : ℕ := Nat.log 100 B_max + 2
  have hnn' : ∀ S' ∈ ℱ', ∀ i, 0 ≤ lam' S' i := fun S' hS' i ↦ by
    by_cases hi : S' i = 0
    · rw [(hsc' S' hS').2 i hi]
    · rw [((hsc' S' hS').1 i hi).2]; positivity
  set M := K * N
  let J : ℝ := (10 : ℝ) ^ 16
  have hKJ : α * J ≤ (K : ℝ) := by
    have hα_ceil : α ≤ ((Nat.ceil α + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil α]
    exact (mul_le_mul_of_nonneg_right hα_ceil (by positivity)).trans
      (by dsimp [J]; exact_mod_cast hK)
  have hML := sum_badMultisets_multisetCover_const_mul_le (τ := τ) (K := K) (N := N) hα.le
    (le_refl J) hKJ μ hℱ'_fin (fun S' hS' i hi ↦ ⟨scale' S' i, (hsc' S' hS').1 i hi⟩)
    hnn' hleg' hlb'
  have hcov_gt : ∀ W : X → ℕ,
      1 / 4 < ∑ U ∈ multisetCover τ hℱ'_fin lam' W, multisetTermWeight ν_α U := fun W ↦ by
    by_contra hle
    exact hnot_cov' (HasMultisetCoverOfCostLe.of_finset hν_nn (multisetCover τ hℱ'_fin lam' W)
      (isMultisetCover_multisetCover_self τ hℱ'_fin lam' W) (not_lt.mp hle))
  have hJ_inv : J ^ (-(1 / 10 : ℝ)) ≤ 1 / 10 := by
    have hJ0 : 0 < J := by positivity
    have hr10 : (J ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = J := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]; norm_num
    have h10 : (10 : ℝ) ≤ J ^ (1 / 10 : ℝ) := le_of_pow_le_pow_left₀ (by norm_num : 10 ≠ 0)
      (by positivity) (by rw [hr10]; dsimp [J]; norm_num)
    rw [Real.rpow_neg hJ0.le]; exact (inv_anti₀ (by norm_num) h10).trans_eq (by norm_num)
  have hbad_mass : ∑ W ∈ badMultisets ℱ' lam' M, multinomialWeightReal μ.weights W ≤ 2 / 5 := by
    have hq := (Finset.sum_le_sum fun W (_ : W ∈ badMultisets ℱ' lam' M) ↦
      mul_le_mul_of_nonneg_left (hcov_gt W).le (multinomialWeightReal_nonneg μ.weights W)).trans
      (hML.trans hJ_inv)
    rw [← Finset.sum_mul] at hq; linarith
  let goodW : Finset (X → ℕ) := multisetSphere X M \ badMultisets ℱ' lam' M
  have hbad_sub : badMultisets ℱ' lam' M ⊆ multisetSphere X M := fun W hW ↦
    mem_multisetSphere_iff.mpr (mem_badMultisets_iff.mp hW).1
  have hgood_mass : (3 / 5 : ℝ) ≤ ∑ W ∈ goodW, multinomialWeightReal μ.weights W := by
    have hsplit := Finset.sum_sdiff hbad_sub (f := fun W ↦ multinomialWeightReal μ.weights W)
    rw [sum_multisetSphere_multinomialWeightReal M μ] at hsplit; linarith
  have hℱ₀_fin : ℱ₀.Finite := finite_of_forall_sum_le hℱ₀_bdd
  refine ⟨⟨S₀, hℱ₀_sub hS₀, trivial⟩, goodW,
    fun W hW ↦ mem_multisetSphere_iff.mp (Finset.sdiff_subset hW), hgood_mass, fun W hW ↦ ?_⟩
  obtain ⟨hWΩ, hWnot⟩ := Finset.mem_sdiff.mp hW
  rw [mem_badMultisets_iff, not_and_or] at hWnot
  rcases hWnot with hne_M | hnot_all
  · exact False.elim (hne_M (mem_multisetSphere_iff.mp hWΩ))
  · push Not at hnot_all; obtain ⟨S', hS', hge⟩ := hnot_all
    have hsup₀ : (10 : ℝ) ^ (-10 : ℤ) ≤ sSup ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ₀) :=
      (hge.trans (le_csSup (hℱ'_fin.image _).bddAbove
        (Set.mem_image_of_mem (fun S' ↦ ∑ i : X, (W i : ℝ) * lam' S' i) hS'))).trans (hsup' W)
    obtain ⟨S_max, hS_max_mem, hmax⟩ := Finset.exists_max_image hℱ₀_fin.toFinset
      (fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) (hℱ₀_fin.toFinset_nonempty.mpr hℱ₀_ne)
    exact ⟨S_max, hℱ₀_sub (hℱ₀_fin.mem_toFinset.mp hS_max_mem),
      hsup₀.trans (csSup_le (hℱ₀_ne.image _) fun _ ⟨S, hS, hEq⟩ ↦
        hEq ▸ hmax S (hℱ₀_fin.mem_toFinset.mpr hS))⟩

/-- General-scale Bochner multinomial expectation lower bound: for $\alpha > 0$, $N \ge 1$,
$K \ge (\lceil \alpha \rceil + 1) \cdot 10^{16}$, nonnegative weights satisfying
$\sum_i S(i)\lambda^S(i) \ge 1$ on $\mathcal{F}$, pointwise `BddAbove` evaluations, and no
multiset cover of cost at most $1 / 2$ wrt $\nu(x) = \alpha N \mu(x)$, the expected supremum over
$W \sim \mathrm{Mult}(KN, \mu)$ satisfies
$\mathbb{E}[\sup_{S \in \mathcal{F}} \sum_i W(i) \lambda^S(i)] \ge 10^{-11}$. -/
theorem multiset_multinomial_expectation_ge_of_const_mul
    {α : ℝ} (hα : 0 < α) {K N : ℕ} (hN : 1 ≤ N) (hK : (Nat.ceil α + 1) * 10 ^ 16 ≤ K)
    (μ : StdSimplex ℝ≥0 X) {ℱ : Set (X → ℕ)} {lam : (X → ℕ) → X → ℝ}
    (hnot_cov : ¬ HasMultisetCoverOfCostLe (fun x ↦ α * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ)
    (hlam_nn : ∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, (S i : ℝ) * lam S i)
    (hbdd : ∀ W : X → ℕ, BddAbove ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ)) :
    (1 / 10 ^ 11 : ℝ) ≤ ∫ W, sSup ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ)
      ∂multinomialMeasure (K * N) μ := by
  classical
  obtain ⟨⟨S₀, hS₀, -⟩, goodW, hgood_sum, hgood_mass, hgood_val⟩ :=
    exists_good_multisets_of_not_hasMultisetCoverOfCostLe hα hN hK μ hnot_cov hlam_nn hlam_lb
  let g : (X → ℕ) → ℝ := fun W ↦ sSup ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ)
  have hg_nn : ∀ W : X → ℕ, 0 ≤ g W := fun W ↦
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg (W i)) (hlam_nn S₀ hS₀ i)).trans
      (le_csSup (hbdd W) (Set.mem_image_of_mem (fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) hS₀))
  have hg_good : ∀ W ∈ goodW, (10 : ℝ) ^ (-10 : ℤ) ≤ g W := fun W hW ↦
    let ⟨S, hS, hge⟩ := hgood_val W hW
    hge.trans (le_csSup (hbdd W) (Set.mem_image_of_mem (fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) hS))
  have hsub_anti : goodW ⊆ Finset.piAntidiag Finset.univ (K * N) := fun W hW ↦
    Finset.mem_piAntidiag.mpr ⟨hgood_sum W hW, fun _ _ ↦ Finset.mem_univ _⟩
  rw [integral_multinomialMeasure]; simp only [smul_eq_mul]
  refine (((by norm_num : (1 / 10 ^ 11 : ℝ) ≤ (3 / 5 : ℝ) * (10 : ℝ) ^ (-10 : ℤ)).trans
    (mul_le_mul_of_nonneg_right hgood_mass (by positivity))).trans_eq (Finset.sum_mul _ _ _)).trans
    ((Finset.sum_le_sum fun W hW ↦ mul_le_mul_of_nonneg_left (hg_good W hW)
      (multinomialWeightReal_nonneg μ.weights W)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_anti fun W _ _ ↦
        mul_nonneg (multinomialWeightReal_nonneg μ.weights W) (hg_nn W)))

/-- Multinomial expectation lower bound at the exponential scale $\nu(x) = e N \mu(x)$: for
$N \ge 1$, $K \ge 4 \cdot 10^{16}$, $\mu \in \Delta(X)$, nonnegative weights with
$\sum_i S(i)\lambda^S(i) \ge 1$, pointwise `BddAbove` evaluations, and no cover of cost at most
$1 / 2$ wrt $e N \mu$, the expected supremum over $W \sim \mathrm{Mult}(KN, \mu)$ is at least
$10^{-11}$. -/
theorem multiset_multinomial_expectation_ge {K N : ℕ} (hN : 1 ≤ N) (hK : 4 * 10 ^ 16 ≤ K)
    (μ : StdSimplex ℝ≥0 X) {ℱ : Set (X → ℕ)} {lam : (X → ℕ) → X → ℝ}
    (hnot_cov : ¬ HasMultisetCoverOfCostLe
      (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ)
    (hlam_nn : ∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, (S i : ℝ) * lam S i)
    (hbdd : ∀ W : X → ℕ, BddAbove ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ)) :
    (1 / 10 ^ 11 : ℝ) ≤ ∫ W, sSup ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ)
      ∂multinomialMeasure (K * N) μ :=
  multiset_multinomial_expectation_ge_of_const_mul (Real.exp_pos 1) hN
    (by rwa [ceil_exp_one_add_one]) μ hnot_cov hlam_nn hlam_lb hbdd

/-- Finite-family multinomial expectation lower bound at the exponential scale $\nu(x) = e N \mu(x)$
without a `BddAbove` hypothesis: for $N \ge 1$, $K \ge 4 \cdot 10^{16}$, finite $\mathcal{F}$,
nonnegative weights with $\sum_i S(i)\lambda^S(i) \ge 1$, and no cover of cost at most $1 / 2$ wrt
$e N \mu$, the expected supremum over $W \sim \mathrm{Mult}(KN, \mu)$ is at least $10^{-11}$. -/
theorem multiset_multinomial_expectation_ge_of_finite {K N : ℕ} (hN : 1 ≤ N) (hK : 4 * 10 ^ 16 ≤ K)
    (μ : StdSimplex ℝ≥0 X) {ℱ : Set (X → ℕ)} (hℱ : ℱ.Finite) {lam : (X → ℕ) → X → ℝ}
    (hnot_cov : ¬ HasMultisetCoverOfCostLe
      (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ)
    (hlam_nn : ∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, (S i : ℝ) * lam S i) :
    (1 / 10 ^ 11 : ℝ) ≤ ∫ W, sSup ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ)
      ∂multinomialMeasure (K * N) μ :=
  multiset_multinomial_expectation_ge hN hK μ hnot_cov hlam_nn hlam_lb
    fun _ ↦ (hℱ.image _).bddAbove

/-- General-scale unconditional `ℝ≥0∞` Lebesgue integral multinomial lower bound, valid for
arbitrary $\mathcal{F} \subseteq (X \to \mathbb{N})$ without a `BddAbove` hypothesis: whenever
$\alpha > 0$, $N \ge 1$, $K \ge (\lceil \alpha \rceil + 1) \cdot 10^{16}$,
$\sum_i S(i)\lambda^S(i) \ge 1$ with nonnegative weights, and no cover of cost at most $1 / 2$ wrt
$\alpha N \mu$ exists, the `ℝ≥0∞` integral of $\sup_{S \in \mathcal{F}} \sum_i W(i)\lambda^S(i)$
against `multinomialMeasure (K * N) μ` is at least `ENNReal.ofReal (1 / 10 ^ 11)`. -/
theorem multiset_multinomial_lintegral_ge_of_const_mul
    {α : ℝ} (hα : 0 < α) {K N : ℕ} (hN : 1 ≤ N) (hK : (Nat.ceil α + 1) * 10 ^ 16 ≤ K)
    (μ : StdSimplex ℝ≥0 X) {ℱ : Set (X → ℕ)} {lam : (X → ℕ) → X → ℝ}
    (hnot_cov : ¬ HasMultisetCoverOfCostLe (fun x ↦ α * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ)
    (hlam_nn : ∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, (S i : ℝ) * lam S i) :
    ENNReal.ofReal (1 / 10 ^ 11 : ℝ) ≤
      ∫⁻ W, (⨆ S ∈ ℱ, ENNReal.ofReal (∑ i : X, (W i : ℝ) * lam S i))
        ∂multinomialMeasure (K * N) μ := by
  classical
  obtain ⟨-, goodW, hgood_sum, hgood_mass, hgood_val⟩ :=
    exists_good_multisets_of_not_hasMultisetCoverOfCostLe hα hN hK μ hnot_cov hlam_nn hlam_lb
  let f : (X → ℕ) → ℝ≥0∞ := fun W ↦ ⨆ S ∈ ℱ, ENNReal.ofReal (∑ i : X, (W i : ℝ) * lam S i)
  have hf_good : ∀ W ∈ goodW, ENNReal.ofReal ((10 : ℝ) ^ (-10 : ℤ)) ≤ f W := fun W hW ↦
    let ⟨S, hS, hge⟩ := hgood_val W hW
    (ENNReal.ofReal_le_ofReal hge).trans
      (le_biSup (fun S' ↦ ENNReal.ofReal (∑ i : X, (W i : ℝ) * lam S' i)) hS)
  have hsub_anti : goodW ⊆ Finset.piAntidiag Finset.univ (K * N) := fun W hW ↦
    Finset.mem_piAntidiag.mpr ⟨hgood_sum W hW, fun _ _ ↦ Finset.mem_univ _⟩
  have hwt_eq : ∀ W : X → ℕ, multinomialWeight μ.weights W =
      ENNReal.ofReal (multinomialWeightReal μ.weights W) := fun W ↦ by
    rw [← multinomialWeight_toReal, ENNReal.ofReal_toReal (multinomialWeight_ne_top μ.weights W)]
  rw [multinomialMeasure_def, lintegral_finsetSum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac]
  refine ((ENNReal.ofReal_le_ofReal ((by norm_num : (1 / 10 ^ 11 : ℝ) ≤
      (3 / 5 : ℝ) * (10 : ℝ) ^ (-10 : ℤ)).trans
    (mul_le_mul_of_nonneg_right hgood_mass (by positivity)))).trans_eq ?_).trans
    ((Finset.sum_le_sum fun W hW ↦ mul_le_mul_of_nonneg_left (hf_good W hW) bot_le).trans
      (Finset.sum_le_sum_of_subset hsub_anti))
  rw [ENNReal.ofReal_mul (Finset.sum_nonneg fun W _ ↦ multinomialWeightReal_nonneg _ W),
    ENNReal.ofReal_sum_of_nonneg fun W _ ↦ multinomialWeightReal_nonneg _ W, Finset.sum_mul]
  exact Finset.sum_congr rfl fun W _ ↦ by rw [← hwt_eq W]

/-- Unconditional `ℝ≥0∞` Lebesgue integral multinomial lower bound at $\alpha = e$ and
$K \ge 4 \cdot 10^{16}$, valid for arbitrary $\mathcal{F} \subseteq (X \to \mathbb{N})$ without
`BddAbove`. -/
theorem multiset_multinomial_lintegral_ge {K N : ℕ} (hN : 1 ≤ N) (hK : 4 * 10 ^ 16 ≤ K)
    (μ : StdSimplex ℝ≥0 X) {ℱ : Set (X → ℕ)} {lam : (X → ℕ) → X → ℝ}
    (hnot_cov : ¬ HasMultisetCoverOfCostLe
      (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ)
    (hlam_nn : ∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i)
    (hlam_lb : ∀ S ∈ ℱ, 1 ≤ ∑ i : X, (S i : ℝ) * lam S i) :
    ENNReal.ofReal (1 / 10 ^ 11 : ℝ) ≤
      ∫⁻ W, (⨆ S ∈ ℱ, ENNReal.ofReal (∑ i : X, (W i : ℝ) * lam S i))
        ∂multinomialMeasure (K * N) μ :=
  multiset_multinomial_lintegral_ge_of_const_mul (Real.exp_pos 1) hN
    (by rwa [ceil_exp_one_add_one]) μ hnot_cov hlam_nn hlam_lb

/-- Existential-constant Bochner expectation lower bound: there exists a universal integer $K > 0$
such that for every finite type $X$, $N \ge 1$, $\mu \in \Delta(X)$, nonnegative weights with
$\sum_i S(i)\lambda^S(i) \ge 1$, pointwise `BddAbove` evaluations, and no cover of cost at most
$1 / 2$ wrt $e N \mu$, the expected supremum over $W \sim \mathrm{Mult}(KN, \mu)$ is at least
$10^{-11}$. -/
theorem exists_multiset_multinomial_expectation_ge :
    ∃ K : ℕ, 0 < K ∧
      ∀ (X : Type*) [Fintype X] (N : ℕ) (μ : StdSimplex ℝ≥0 X)
        (ℱ : Set (X → ℕ)) (lam : (X → ℕ) → X → ℝ),
        1 ≤ N →
        ¬ HasMultisetCoverOfCostLe
          (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ →
        (∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i) →
        (∀ S ∈ ℱ, 1 ≤ ∑ i : X, (S i : ℝ) * lam S i) →
        (∀ W : X → ℕ, BddAbove ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ)) →
        (1 / 10 ^ 11 : ℝ) ≤ ∫ W, sSup ((fun S ↦ ∑ i : X, (W i : ℝ) * lam S i) '' ℱ)
          ∂multinomialMeasure (K * N) μ :=
  ⟨4 * 10 ^ 16, by positivity, fun _ _ _ μ _ _ hN hnc hnn hlb hbdd ↦
    multiset_multinomial_expectation_ge hN le_rfl μ hnc hnn hlb hbdd⟩

end MultisetMultinomialExpectation

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Hypothesis-Satisfiability Verification -/

section NontrivialWitnesses

/-- Concrete positive `[Nontrivial]` witness on `Fin 2` for `multisetCover` at multiplicity $2$. -/
theorem mem_multisetCover_double_fin_two :
    (fun i : Fin 2 ↦ if i = 0 then 2 else 0) ∈
      multisetCover 0 (Set.finite_singleton (fun i : Fin 2 ↦ if i = 0 then 2 else 0))
        (fun _ _ ↦ 1) 0 := by
  set S₀ : Fin 2 → ℕ := fun i ↦ if i = 0 then 2 else 0
  rw [mem_multisetCover_iff]
  refine ⟨S₀, Set.mem_singleton _, le_antisymm
    (fun i ↦ (minMultisetFragment_le_sub 0 ({S₀} : Set (Fin 2 → ℕ)) (fun _ _ ↦ 1) S₀ 0 i).trans
      (Nat.sub_le _ _)) ?_⟩
  have hsub : S₀ - 0 = S₀ := funext fun _ ↦ Nat.sub_zero _
  have hfrag₀ : IsMultisetFragment 0 ({S₀} : Set (Fin 2 → ℕ)) (fun _ _ ↦ 1) S₀ 0 0 S₀ := by
    have h := isMultisetFragment_sub (τ := 0) (ℱ := ({S₀} : Set (Fin 2 → ℕ))) (lam := fun _ _ ↦ 1)
      (Set.mem_singleton S₀) (fun _ _ ↦ ⟨0, le_rfl, by norm_num⟩) 0
    rwa [Nat.cast_zero, hsub] at h
  have hfrag := isMultisetFragment_minMultisetFragment ⟨0, S₀, hfrag₀⟩
  have hidx : minMultisetFragmentIndex 0 ({S₀} : Set (Fin 2 → ℕ)) (fun _ _ ↦ 1) S₀ 0 = 0 := by
    have hle := minMultisetFragmentIndex_le hfrag₀
    have hnn := minMultisetFragmentIndex_nonneg_of_bad (lam := fun _ _ ↦ 1) (S := S₀) (W := 0)
      (Set.mem_singleton S₀) (fun _ _ _ _ ↦ ⟨0, le_rfl, by norm_num⟩) (fun _ _ _ ↦ zero_le_one)
      (fun S hS ↦ by rw [Set.mem_singleton_iff.mp hS, Fin.sum_univ_two]; norm_num [S₀])
      (fun _ _ ↦ by simp)
    omega
  rw [hidx, isMultisetFragment_def] at hfrag
  obtain ⟨S', hfeas⟩ := hfrag.2.2.2
  obtain ⟨hS', -, hle_slice, -⟩ := (isMultisetFeasible_def _ _ _ _ _ _ _ _).mp hfeas
  rw [Set.mem_singleton_iff.mp hS', zero_add] at hle_slice
  exact fun i ↦ by simpa [multisetScaleSlice_apply] using hle_slice 0 le_rfl i
/-- Concrete negative `[Nontrivial]` witness on `Fin 2` for `multisetCover`. -/
theorem not_mem_multisetCover_zero_fin_two :
    (0 : Fin 2 → ℕ) ∉
      multisetCover 0 (Set.finite_singleton (fun i : Fin 2 ↦ if i = 0 then 2 else 0))
        (fun _ _ ↦ 1) 0 := by
  rw [mem_multisetCover_iff]; rintro ⟨S, hS, hEq⟩; rw [Set.mem_singleton_iff] at hS; subst hS
  obtain ⟨S', hS', hEq'⟩ := mem_multisetCover_iff.mp mem_multisetCover_double_fin_two
  rw [Set.mem_singleton_iff] at hS'; subst hS'
  have h0 := congrFun (hEq'.symm.trans hEq) 0; norm_num at h0
/-- Concrete positive `[Nontrivial]` witness on `Fin 2` for `badMultisets` of size $2$. -/
theorem mem_badMultisets_double_one_fin_two :
    (fun i : Fin 2 ↦ if i = 1 then 2 else 0) ∈
      badMultisets ({fun i : Fin 2 ↦ if i = 0 then 2 else 0} : Set (Fin 2 → ℕ))
        (fun _ i ↦ if i = 0 then 1 else 0) 2 := by
  rw [mem_badMultisets_iff]; refine ⟨by decide, fun _ _ ↦ ?_⟩; rw [Fin.sum_univ_two]; norm_num
/-- Concrete negative `[Nontrivial]` witness on `Fin 2` for `badMultisets` of size $2$. -/
theorem not_mem_badMultisets_double_zero_fin_two :
    (fun i : Fin 2 ↦ if i = 0 then 2 else 0) ∉
      badMultisets ({fun i : Fin 2 ↦ if i = 0 then 2 else 0} : Set (Fin 2 → ℕ))
        (fun _ i ↦ if i = 0 then 1 else 0) 2 := by
  rw [mem_badMultisets_iff]; rintro ⟨-, hall⟩
  have hlt := hall (fun i : Fin 2 ↦ if i = 0 then 2 else 0) (Set.mem_singleton _)
  rw [Fin.sum_univ_two] at hlt; norm_num at hlt

/-- Concrete `[Nontrivial]` witness on `Fin 2` verifying joint satisfiability of all hypotheses of
`multiset_multinomial_expectation_ge` at $N = 1$, $K = 4 \cdot 10^{16}$, uniform interior simplex
weights $\mu = (1 / 2, 1 / 2)$, and $\mathcal{F} = \{\mathrm{Pi.single}\;0\;1\}$. -/
theorem multiset_multinomial_expectation_ge_single_fin_two :
    let N : ℕ := 1; let K : ℕ := 4 * 10 ^ 16
    let μ : StdSimplex ℝ≥0 (Fin 2) :=
      { weights := Finsupp.equivFunOnFinite.symm fun _ : Fin 2 ↦ (1 / 2 : ℝ≥0)
        nonneg := fun _ ↦ bot_le
        total := by rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; norm_num }
    let ℱ : Set (Fin 2 → ℕ) := {Pi.single (0 : Fin 2) 1}
    let lam : (Fin 2 → ℕ) → Fin 2 → ℝ := fun _ _ ↦ 1
    (1 ≤ N ∧ 4 * 10 ^ 16 ≤ K ∧
      ¬ HasMultisetCoverOfCostLe (fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)) (1 / 2) ℱ ∧
      (∀ S ∈ ℱ, ∀ i, 0 ≤ lam S i) ∧ (∀ S ∈ ℱ, 1 ≤ ∑ i : Fin 2, (S i : ℝ) * lam S i) ∧
      (∀ W : Fin 2 → ℕ, BddAbove ((fun S ↦ ∑ i : Fin 2, (W i : ℝ) * lam S i) '' ℱ))) ∧
    (1 / 10 ^ 11 : ℝ) ≤ ∫ W, sSup ((fun S ↦ ∑ i : Fin 2, (W i : ℝ) * lam S i) '' ℱ)
      ∂multinomialMeasure (K * N) μ := by
  intro N K μ ℱ lam
  let ν₀ : Fin 2 → ℝ := fun x ↦ Real.exp 1 * (N : ℝ) * (μ.weights x : ℝ)
  have hν₀_eq : ∀ x : Fin 2, ν₀ x = Real.exp 1 / 2 := fun x ↦ by
    simp only [ν₀, N, μ, Finsupp.coe_equivFunOnFinite_symm, Nat.cast_one, mul_one,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]; ring
  have hν₀_nn : ∀ x : Fin 2, 0 ≤ ν₀ x := fun x ↦ by rw [hν₀_eq x]; positivity
  have hnot_cov : ¬ HasMultisetCoverOfCostLe ν₀ (1 / 2) ℱ := fun hcov ↦ by
    obtain ⟨𝒢, hcovG, hcost⟩ := (hasMultisetCoverOfCostLe_iff_exists_finset_of_finite
      (Set.finite_singleton _) hν₀_nn (by norm_num)).mp hcov
    obtain ⟨G, hG, hle⟩ :=
      (isMultisetCover_def _ _).mp hcovG (Pi.single 0 1) (Set.mem_singleton _)
    have h1_le : (1 : ℝ) ≤ multisetTermWeight ν₀ G := by
      have hG1 : G 1 = 0 := Nat.eq_zero_of_le_zero (by simpa using hle 1)
      rcases (by have h0 := hle 0; simp at h0; omega : G 0 = 0 ∨ G 0 = 1) with h0 | h0
      · rw [show G = 0 from funext fun i ↦ by fin_cases i <;> assumption, multisetTermWeight_zero]
      · rw [multisetTermWeight_def, Fin.prod_univ_two, h0, hG1, hν₀_eq 0, hν₀_eq 1]
        have hgt := Real.exp_one_gt_d9; norm_num at hgt ⊢; linarith
    linarith [Finset.single_le_sum (fun H _ ↦ multisetTermWeight_nonneg hν₀_nn H) hG]
  have hnn : ∀ S ∈ ℱ, ∀ i : Fin 2, 0 ≤ lam S i := fun _ _ _ ↦ zero_le_one
  have hlb : ∀ S ∈ ℱ, (1 : ℝ) ≤ ∑ i : Fin 2, (S i : ℝ) * lam S i := fun S hS ↦ by
    rw [Set.mem_singleton_iff.mp hS, Fin.sum_univ_two]; norm_num [lam]
  have hbdd : ∀ W : Fin 2 → ℕ, BddAbove ((fun S ↦ ∑ i : Fin 2, (W i : ℝ) * lam S i) '' ℱ) :=
    fun _ ↦ ((Set.finite_singleton _).image _).bddAbove
  exact ⟨⟨le_rfl, le_rfl, hnot_cov, hnn, hlb, hbdd⟩,
    multiset_multinomial_expectation_ge le_rfl le_rfl μ hnot_cov hnn hlb hbdd⟩

end NontrivialWitnesses

end Papers.arxiv_2204_10309
