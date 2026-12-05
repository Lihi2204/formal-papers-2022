module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeynep K, Bobak Nazer, "Detecting
   Correlated Gaussian Databases", arXiv:2206.12011 (v1), https://arxiv.org/abs/2206.12011v1.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic
public import Papers.arxiv_2206_12011.CycleDeterminant
public import Papers.arxiv_2206_12011.Model

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

/-!
# Cycle Decomposition and Null Expectation of Likelihood Products

This module formalizes the permutation cycle decomposition of paired likelihood ratios, the exact
null expectation `(1 - \rho^{2|C|})^{-d}` of cycle likelihood products, independence factorization
across disjoint `σ`-invariant subsets, the unconditional second-moment bound
`\mathbb{E}_0[L_\sigma L_1] \le (1 - \rho^2)^{-dn}`, and elementary combinatorial bounds on
binomial coefficients and fixed-point counts under a uniform random permutation, in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2206_12011.rowPairRatio` and
  `Papers.arxiv_2206_12011.cycleLikelihoodProd`: per-row paired likelihood factor `Z_i` and
  cycle orbit likelihood product `Z_C`, with `likelihoodRatio_mul_id_eq_prod_rowPairRatio` and
  `prod_rowPairRatio_eq_prod_orbits`.
* `Papers.arxiv_2206_12011.integral_cycleLikelihood_null`,
  `Papers.arxiv_2206_12011.integral_prod_disjoint_cycleOrbits_null`,
  `Papers.arxiv_2206_12011.integral_likelihoodRatio_mul_id_null`, and
  `Papers.arxiv_2206_12011.integral_likelihoodRatio_mul_id_null_le`: exact null expectation
  `(1 - \rho^{2 |C|})^{-d}`, independence factorization across disjoint invariant subsets, and
  unconditional upper bound `(1 - \rho^2)^{-dn}`.
* `Papers.arxiv_2206_12011.choose_le_exp_div_pow`,
  `Papers.arxiv_2206_12011.inv_factorial_le_exp_div_pow`,
  `Papers.arxiv_2206_12011.uniformPerm_fixedPointCount_le`, and
  `Papers.arxiv_2206_12011.uniformPerm_fixedPointCount_le_exp_div_pow`: binomial upper bound
  `\binom{n}{k} \le (e n / k)^k` and fixed-point probability bounds
  `\mathbb{P}(N_1^\sigma = k) \le 1 / k! \le (e / k)^k` under the uniform permutation measure.

## Source correspondence

* `app-Converse.tex` (Section A.2):
  - `app: perms`: `rowPairRatio`, `cycleLikelihoodProd`,
    `likelihoodRatio_mul_id_eq_prod_rowPairRatio`, `prod_rowPairRatio_eq_prod_orbits`,
    `integral_prod_disjoint_cycleOrbits_null`.
  - `lemma: cycle-exp`: `integral_cycleLikelihood_null`.
  - `app: perms` (Derangements): `choose_le_exp_div_pow`, `uniformPerm_fixedPointCount_le`.
* `app-Converse.tex` (`eq: cycle-exp-result`):
  - `integral_likelihoodRatio_mul_id_null`, `integral_likelihoodRatio_mul_id_null_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2206_12011

/-! ### 1. Row-Pair Likelihood Factors and Cycle Product Decomposition -/

section CycleDecomposition

/-- Product of pair likelihood ratios `(X_i, Y_{\sigma_i})` and `(X_i, Y_i)` for row `i`
and permutation `σ`. -/
def rowPairRatio {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (p : DatabasePair d n) : ℝ :=
  pairLikelihoodRatio ρ (p.1 i) (p.2 (σ i)) * pairLikelihoodRatio ρ (p.1 i) (p.2 i)

/-- Defining formula for `rowPairRatio`. -/
theorem rowPairRatio_def {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (p : DatabasePair d n) :
    rowPairRatio ρ σ i p =
      pairLikelihoodRatio ρ (p.1 i) (p.2 (σ i)) * pairLikelihoodRatio ρ (p.1 i) (p.2 i) :=
  rfl

/-- Evaluation of `rowPairRatio` at a database pair. -/
@[simp, grind =]
theorem rowPairRatio_apply {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (p : DatabasePair d n) :
    rowPairRatio ρ σ i p =
      pairLikelihoodRatio ρ (p.1 i) (p.2 (σ i)) * pairLikelihoodRatio ρ (p.1 i) (p.2 i) :=
  rfl

/-- Nonnegativity of `rowPairRatio`. -/
theorem rowPairRatio_nonneg {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (p : DatabasePair d n) : 0 ≤ rowPairRatio ρ σ i p := by
  rw [rowPairRatio_def]
  exact mul_nonneg (pairLikelihoodRatio_nonneg _ _ _) (pairLikelihoodRatio_nonneg _ _ _)

/-- Positivity of `rowPairRatio` for `|ρ| < 1`. -/
theorem rowPairRatio_pos {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) (σ : Equiv.Perm (Fin n)) (i : Fin n)
    (p : DatabasePair d n) : 0 < rowPairRatio ρ σ i p := by
  rw [rowPairRatio_def]
  exact mul_pos (pairLikelihoodRatio_pos hρ _ _) (pairLikelihoodRatio_pos hρ _ _)

/-- Measurability of `rowPairRatio ρ σ i`. -/
@[fun_prop]
theorem measurable_rowPairRatio (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    Measurable (rowPairRatio (d := d) (n := n) ρ σ i) := by
  have h : rowPairRatio (d := d) (n := n) ρ σ i =
      fun p => pairLikelihoodRatio ρ (p.1 i) (p.2 (σ i)) * pairLikelihoodRatio ρ (p.1 i) (p.2 i) :=
    rfl
  rw [h]
  fun_prop

/-- Exponential formula for `rowPairRatio` when `|ρ| < 1`. -/
theorem rowPairRatio_eq_exp {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) (σ : Equiv.Perm (Fin n))
    (i : Fin n) (p : DatabasePair d n) :
    rowPairRatio ρ σ i p =
      (1 - ρ ^ 2) ^ (-(d : ℝ)) *
        Real.exp (-((ρ ^ 2 * (2 * vecNormSq (p.1 i) + vecNormSq (p.2 (σ i)) +
          vecNormSq (p.2 i)) -
          2 * ρ * (vecInner (p.1 i) (p.2 (σ i)) + vecInner (p.1 i) (p.2 i))) /
          (2 * (1 - ρ ^ 2)))) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  rw [rowPairRatio_def, pairLikelihoodRatio_eq_exp hρ, pairLikelihoodRatio_eq_exp hρ,
    mul_mul_mul_comm, ← Real.rpow_add h1, ← Real.exp_add]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

/-- Product of `rowPairRatio ρ σ i p` over a finite subset `S` of row indices. -/
def cycleLikelihoodProd {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (p : DatabasePair d n) : ℝ :=
  ∏ i ∈ S, rowPairRatio ρ σ i p

/-- Defining formula for `cycleLikelihoodProd`. -/
theorem cycleLikelihoodProd_def {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (p : DatabasePair d n) :
    cycleLikelihoodProd ρ σ S p = ∏ i ∈ S, rowPairRatio ρ σ i p :=
  rfl

/-- Evaluation of `cycleLikelihoodProd` at a database pair. -/
@[simp, grind =]
theorem cycleLikelihoodProd_apply {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (p : DatabasePair d n) :
    cycleLikelihoodProd ρ σ S p = ∏ i ∈ S, rowPairRatio ρ σ i p :=
  rfl

/-- Nonnegativity of `cycleLikelihoodProd`. -/
theorem cycleLikelihoodProd_nonneg {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (p : DatabasePair d n) : 0 ≤ cycleLikelihoodProd ρ σ S p := by
  rw [cycleLikelihoodProd_def]
  exact Finset.prod_nonneg fun i _ => rowPairRatio_nonneg ρ σ i p

/-- Positivity of `cycleLikelihoodProd` for `|ρ| < 1`. -/
theorem cycleLikelihoodProd_pos {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (p : DatabasePair d n) : 0 < cycleLikelihoodProd ρ σ S p := by
  rw [cycleLikelihoodProd_def]
  exact Finset.prod_pos fun i _ => rowPairRatio_pos hρ σ i p

/-- Measurability of `cycleLikelihoodProd ρ σ S`. -/
@[fun_prop]
theorem measurable_cycleLikelihoodProd (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) :
    Measurable (cycleLikelihoodProd (d := d) (n := n) ρ σ S) := by
  have h : cycleLikelihoodProd (d := d) (n := n) ρ σ S =
      fun p => ∏ i ∈ S, rowPairRatio ρ σ i p :=
    rfl
  rw [h]
  fun_prop

/-- Exponential formula for `cycleLikelihoodProd` over an arbitrary finset `S` when `|ρ| < 1`. -/
theorem cycleLikelihoodProd_eq_exp {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (p : DatabasePair d n) :
    cycleLikelihoodProd ρ σ S p =
      (1 - ρ ^ 2) ^ (-((d * S.card : ℕ) : ℝ)) *
        Real.exp (-((∑ i ∈ S, (ρ ^ 2 * (2 * vecNormSq (p.1 i) + vecNormSq (p.2 (σ i)) +
          vecNormSq (p.2 i)) -
          2 * ρ * (vecInner (p.1 i) (p.2 (σ i)) + vecInner (p.1 i) (p.2 i)))) /
          (2 * (1 - ρ ^ 2)))) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  rw [cycleLikelihoodProd_def]
  simp_rw [rowPairRatio_eq_exp hρ]
  rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, ← Real.rpow_natCast,
    ← Real.rpow_mul h1.le, Finset.sum_neg_distrib, ← Finset.sum_div]
  congr 1
  congr 1
  push_cast
  ring

/-- Simplified exponential formula for `cycleLikelihoodProd` over a `σ`-invariant subset `S`. -/
theorem cycleLikelihoodProd_eq_exp_of_invariant {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) (hinv : ∀ i ∈ S, σ i ∈ S)
    (p : DatabasePair d n) :
    cycleLikelihoodProd ρ σ S p =
      (1 - ρ ^ 2) ^ (-((d * S.card : ℕ) : ℝ)) *
        Real.exp (-((∑ i ∈ S, (ρ ^ 2 * vecNormSq (p.1 i) + ρ ^ 2 * vecNormSq (p.2 i) -
          ρ * (vecInner (p.1 i) (p.2 i) + vecInner (p.1 i) (p.2 (σ i))))) /
          (1 - ρ ^ 2))) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have h1ne : 1 - ρ ^ 2 ≠ 0 := h1.ne'
  rw [cycleLikelihoodProd_eq_exp hρ]
  congr 2
  have himg : S.image σ = S := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.mpr hinv) ?_
    rw [Finset.card_image_of_injective S σ.injective]
  have hperm : ∑ i ∈ S, vecNormSq (p.2 (σ i)) = ∑ i ∈ S, vecNormSq (p.2 i) := by
    conv_rhs => rw [← himg]
    exact (Finset.sum_image (f := fun i => vecNormSq (p.2 i))
      (fun i _ j _ hij => σ.injective hij)).symm
  have hsum :
      ∑ i ∈ S, (ρ ^ 2 * (2 * vecNormSq (p.1 i) + vecNormSq (p.2 (σ i)) + vecNormSq (p.2 i)) -
          2 * ρ * (vecInner (p.1 i) (p.2 (σ i)) + vecInner (p.1 i) (p.2 i))) =
        2 * ∑ i ∈ S, (ρ ^ 2 * vecNormSq (p.1 i) + ρ ^ 2 * vecNormSq (p.2 i) -
          ρ * (vecInner (p.1 i) (p.2 i) + vecInner (p.1 i) (p.2 (σ i)))) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hperm]
    ring
  rw [hsum]
  field_simp

/-- Simplified exponential formula for `cycleLikelihoodProd` on `σ.cycleOrbit x`. -/
theorem cycleLikelihoodProd_cycleOrbit_eq_exp {d n : ℕ} {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) (x : Fin n) (p : DatabasePair d n) :
    cycleLikelihoodProd ρ σ (σ.cycleOrbit x) p =
      (1 - ρ ^ 2) ^ (-((d * σ.cycleLength x : ℕ) : ℝ)) *
        Real.exp (-((∑ i ∈ σ.cycleOrbit x, (ρ ^ 2 * vecNormSq (p.1 i) +
          ρ ^ 2 * vecNormSq (p.2 i) -
          ρ * (vecInner (p.1 i) (p.2 i) + vecInner (p.1 i) (p.2 (σ i))))) /
          (1 - ρ ^ 2))) := by
  have hinv : ∀ i ∈ σ.cycleOrbit x, σ i ∈ σ.cycleOrbit x := fun i hi =>
    Equiv.Perm.mem_cycleOrbit_iff.mpr
      (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.mem_cycleOrbit_iff.mp hi))
  rw [cycleLikelihoodProd_eq_exp_of_invariant hρ σ (σ.cycleOrbit x) hinv p,
    Equiv.Perm.card_cycleOrbit]

/-- The product `L_σ(p) * L_1(p)` factors row-by-row as `∏ i, rowPairRatio ρ σ i p`. -/
theorem likelihoodRatio_mul_id_eq_prod_rowPairRatio (d n : ℕ) (ρ : ℝ)
    (σ : Equiv.Perm (Fin n)) (p : DatabasePair d n) :
    likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ 1 p =
      ∏ i : Fin n, rowPairRatio ρ σ i p := by
  simp only [likelihoodRatio_apply, Equiv.Perm.coe_one, id_eq, rowPairRatio_apply,
    Finset.prod_mul_distrib]

private lemma perm_zpow_eq_pow_natMod {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) (k : ℤ) :
    (σ ^ k) x = (σ ^ Int.natMod k (σ.cycleLength x)) x := by
  set r : ℕ := Int.natMod k (σ.cycleLength x)
  have hd_pos : (0 : ℤ) < (σ.cycleLength x : ℤ) := Nat.cast_pos.mpr (σ.cycleLength_pos x)
  have hr_coe : (r : ℤ) = k % (σ.cycleLength x : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k hd_pos.ne')
  have hk_eq : k = (r : ℤ) + (σ.cycleLength x : ℤ) * (k / (σ.cycleLength x : ℤ)) := by
    rw [hr_coe]
    exact (Int.emod_add_mul_ediv k (σ.cycleLength x)).symm
  have hper : (σ ^ ((σ.cycleLength x : ℤ) * (k / (σ.cycleLength x : ℤ)))) x = x := by
    rw [zpow_mul, zpow_natCast]
    exact Function.IsFixedPt.perm_zpow (Equiv.Perm.pow_cycleLength_apply σ x) _
  conv_lhs => rw [hk_eq, zpow_add, Equiv.Perm.mul_apply, hper, zpow_natCast]

/-- Distinct cycle orbits of `σ` are pairwise disjoint. -/
theorem pairwiseDisjoint_image_cycleOrbit {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.image σ.cycleOrbit : Set (Finset (Fin n))).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  rw [Finset.mem_coe, Finset.mem_image] at hC₁ hC₂
  obtain ⟨x₁, -, rfl⟩ := hC₁
  obtain ⟨x₂, -, rfl⟩ := hC₂
  dsimp only [Function.onFun, id_eq]
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  rw [Equiv.Perm.mem_cycleOrbit_iff] at hz₁ hz₂
  exact hne (Equiv.Perm.cycleOrbit_eq_iff_sameCycle.mpr (hz₁.trans hz₂.symm))

/-- The union of all cycle orbits of `σ` is `Finset.univ`. -/
theorem biUnion_image_cycleOrbit {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Finset.univ.image σ.cycleOrbit).biUnion id = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and, id_eq, iff_true]
  exact ⟨σ.cycleOrbit x, ⟨x, rfl⟩, Equiv.Perm.self_mem_cycleOrbit σ x⟩

/-- Every cycle orbit `C ∈ Finset.univ.image σ.cycleOrbit` is `σ`-invariant. -/
theorem invariant_of_mem_image_cycleOrbit {n : ℕ} (σ : Equiv.Perm (Fin n))
    {C : Finset (Fin n)} (hC : C ∈ Finset.univ.image σ.cycleOrbit) {i : Fin n} (hi : i ∈ C) :
    σ i ∈ C := by
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
  exact Equiv.Perm.mem_cycleOrbit_iff.mpr
    (Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.mem_cycleOrbit_iff.mp hi))

/-- Every `σ`-invariant finset `C` is the disjoint union of the cycle orbits of its elements. -/
theorem biUnion_image_cycleOrbit_of_invariant {n : ℕ} (σ : Equiv.Perm (Fin n))
    (C : Finset (Fin n)) (hinv : ∀ i ∈ C, σ i ∈ C) :
    (C.image σ.cycleOrbit).biUnion id = C := by
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
  constructor
  · rintro ⟨O, ⟨x, hx, rfl⟩, hy⟩
    obtain ⟨k, rfl⟩ := Equiv.Perm.mem_cycleOrbit_iff.mp hy
    have hpow : ∀ m : ℕ, ∀ z ∈ C, (σ ^ m) z ∈ C := fun m => by
      induction m with
      | zero => intro z hz; simpa using hz
      | succ m ih => intro z hz; simpa [pow_succ'] using hinv _ (ih z hz)
    rw [perm_zpow_eq_pow_natMod]
    exact hpow _ x hx
  · intro hy
    exact ⟨σ.cycleOrbit y, ⟨y, hy, rfl⟩, Equiv.Perm.self_mem_cycleOrbit σ y⟩

/-- Cycle decomposition of the full row-pair product `∏ i, rowPairRatio ρ σ i p`. -/
theorem prod_rowPairRatio_eq_prod_orbits {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n))
    (p : DatabasePair d n) :
    ∏ i : Fin n, rowPairRatio ρ σ i p =
      ∏ C ∈ Finset.univ.image σ.cycleOrbit, cycleLikelihoodProd ρ σ C p := by
  conv_lhs => rw [← biUnion_image_cycleOrbit σ]
  rw [Finset.prod_biUnion (pairwiseDisjoint_image_cycleOrbit σ)]
  rfl

/-- Cycle decomposition of `likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ 1 p`. -/
theorem likelihoodRatio_mul_id_eq_prod_orbits (d n : ℕ) (ρ : ℝ) (σ : Equiv.Perm (Fin n))
    (p : DatabasePair d n) :
    likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ 1 p =
      ∏ C ∈ Finset.univ.image σ.cycleOrbit, cycleLikelihoodProd ρ σ C p :=
  (likelihoodRatio_mul_id_eq_prod_rowPairRatio d n ρ σ p).trans
    (prod_rowPairRatio_eq_prod_orbits ρ σ p)

private def piSplitEquiv {ι : Type*} [DecidableEq ι] (E : Type*) [MeasurableSpace E]
    (C : Finset ι) :
    (C → E) × ({i : ι // i ∉ C} → E) ≃ᵐ (ι → E) where
  toFun p i := if hi : i ∈ C then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
  invFun x := (fun i => x i.1, fun i => x i.1)
  left_inv p := by ext i <;> simp [i.2]
  right_inv x := by ext i; by_cases hi : i ∈ C <;> simp [hi]
  measurable_toFun := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : i ∈ C
    · have h : (fun p : (C → E) × ({i : ι // i ∉ C} → E) =>
          if hi' : i ∈ C then p.1 ⟨i, hi'⟩ else p.2 ⟨i, hi'⟩) =
          fun p => p.1 (⟨i, hi⟩ : C) :=
        funext fun p => dite_eq_left hi
      change Measurable (fun p : (C → E) × ({i : ι // i ∉ C} → E) =>
          if hi' : i ∈ C then p.1 ⟨i, hi'⟩ else p.2 ⟨i, hi'⟩)
      rw [h]
      exact (measurable_pi_apply (⟨i, hi⟩ : C)).comp measurable_fst
    · have h : (fun p : (C → E) × ({i : ι // i ∉ C} → E) =>
          if hi' : i ∈ C then p.1 ⟨i, hi'⟩ else p.2 ⟨i, hi'⟩) =
          fun p => p.2 (⟨i, hi⟩ : {i : ι // i ∉ C}) :=
        funext fun p => dite_eq_right hi
      change Measurable (fun p : (C → E) × ({i : ι // i ∉ C} → E) =>
          if hi' : i ∈ C then p.1 ⟨i, hi'⟩ else p.2 ⟨i, hi'⟩)
      rw [h]
      exact (measurable_pi_apply (⟨i, hi⟩ : {i : ι // i ∉ C})).comp measurable_snd
  measurable_invFun :=
    (measurable_pi_iff.mpr fun i => measurable_pi_apply i.1).prodMk
      (measurable_pi_iff.mpr fun i => measurable_pi_apply i.1)

private lemma measurePreserving_piSplitEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Type*) [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] (C : Finset ι) :
    MeasurePreserving (piSplitEquiv E C)
      ((Measure.pi fun _ : C => μ).prod (Measure.pi fun _ : {i : ι // i ∉ C} => μ))
      (Measure.pi fun _ : ι => μ) where
  measurable := (piSplitEquiv E C).measurable
  map_eq := by
    refine (Measure.pi_eq fun s _ => ?_).symm
    rw [(piSplitEquiv E C).map_apply]
    have hpre : piSplitEquiv E C ⁻¹' Set.univ.pi s =
        (Set.univ.pi fun i : C => s i.1) ×ˢ
          (Set.univ.pi fun i : {i : ι // i ∉ C} => s i.1) := by
      ext p
      simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
      constructor
      · intro hp
        exact ⟨fun i => by simpa [piSplitEquiv, i.2] using hp i.1,
          fun i => by simpa [piSplitEquiv, i.2] using hp i.1⟩
      · rintro ⟨h1, h2⟩ i
        by_cases hi : i ∈ C
        · change (if hi' : i ∈ C then p.1 ⟨i, hi'⟩ else p.2 ⟨i, hi'⟩) ∈ s i
          rw [dite_eq_left hi]
          exact h1 ⟨i, hi⟩
        · change (if hi' : i ∈ C then p.1 ⟨i, hi'⟩ else p.2 ⟨i, hi'⟩) ∈ s i
          rw [dite_eq_right hi]
          exact h2 ⟨i, hi⟩
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    convert Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ C) (fun i => μ (s i))

private lemma integrable_and_integral_prod_disjoint_pi {ι E : Type*} [Fintype ι]
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (s : Finset (Finset ι)) (hdisj : (s : Set (Finset ι)).PairwiseDisjoint id)
    (F : Finset ι → (ι → E) → ℝ)
    (hlocal : ∀ C ∈ s, ∃ f : (C → E) → ℝ, ∀ x, F C x = f (fun i => x i.1))
    (hint : ∀ C ∈ s, Integrable (F C) (Measure.pi fun _ : ι => μ)) :
    Integrable (fun x => ∏ C ∈ s, F C x) (Measure.pi fun _ : ι => μ) ∧
      ∫ x, (∏ C ∈ s, F C x) ∂(Measure.pi fun _ : ι => μ) =
        ∏ C ∈ s, ∫ x, F C x ∂(Measure.pi fun _ : ι => μ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert C s hCs ih =>
    have hlocal_s : ∀ D ∈ s, ∃ f : (D → E) → ℝ, ∀ x, F D x = f (fun i => x i.1) :=
      fun D hD => hlocal D (Finset.mem_insert_of_mem hD)
    obtain ⟨hprod_int, hprod_eq⟩ := ih (hdisj.subset (Finset.subset_insert C s)) hlocal_s
      (fun D hD => hint D (Finset.mem_insert_of_mem hD))
    obtain ⟨fC, hfC⟩ := hlocal C (Finset.mem_insert_self C s)
    have hC_int : Integrable (F C) (Measure.pi fun _ : ι => μ) :=
      hint C (Finset.mem_insert_self C s)
    have hdisj_union : Disjoint C (s.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro D hD
      exact hdisj (Finset.mem_insert_self C s) (Finset.mem_insert_of_mem hD) (fun h => hCs (h ▸ hD))
    let gs : ({i : ι // i ∉ C} → E) → ℝ := fun y =>
      ∏ D : s, (hlocal_s D.1 D.2).choose
        (fun i : D.1 => y ⟨i.1,
          Finset.disjoint_right.mp hdisj_union (Finset.mem_biUnion.mpr ⟨D.1, D.2, i.2⟩)⟩)
    have hfC_eq : ∀ p : (C → E) × ({i : ι // i ∉ C} → E),
        F C (piSplitEquiv E C p) = fC p.1 := fun p => by
      rw [hfC]
      exact congrArg fC (funext fun i => by simp [piSplitEquiv, i.2])
    have hgs_eq : ∀ p : (C → E) × ({i : ι // i ∉ C} → E),
        (∏ D ∈ s, F D (piSplitEquiv E C p)) = gs p.2 := fun p => by
      rw [← Finset.prod_coe_sort s fun D => F D (piSplitEquiv E C p)]
      refine Finset.prod_congr rfl fun D _ => ?_
      rw [(hlocal_s D.1 D.2).choose_spec]
      refine congrArg _ (funext fun i => ?_)
      have hiC : i.1 ∉ C :=
        Finset.disjoint_right.mp hdisj_union (Finset.mem_biUnion.mpr ⟨D.1, D.2, i.2⟩)
      simp [piSplitEquiv, hiC]
    have hsplit_eq : ∀ p : (C → E) × ({i : ι // i ∉ C} → E),
        (∏ D ∈ insert C s, F D (piSplitEquiv E C p)) = fC p.1 * gs p.2 := fun p => by
      rw [Finset.prod_insert hCs, hfC_eq p, hgs_eq p]
    have hmp := measurePreserving_piSplitEquiv E μ C
    have hfC_int : Integrable fC (Measure.pi fun _ : C => μ) := by
      refine (Integrable.comp_fst_iff
        (IsProbabilityMeasure.ne_zero (Measure.pi fun _ : {i : ι // i ∉ C} => μ))).mp ?_
      have heq_fC : (fun p : (C → E) × ({i : ι // i ∉ C} → E) => fC p.1) =
          F C ∘ piSplitEquiv E C := funext fun p => (hfC_eq p).symm
      rw [heq_fC]
      exact (hmp.integrable_comp_emb (piSplitEquiv E C).measurableEmbedding).mpr hC_int
    have hgs_int : Integrable gs (Measure.pi fun _ : {i : ι // i ∉ C} => μ) := by
      refine (Integrable.comp_snd_iff
        (IsProbabilityMeasure.ne_zero (Measure.pi fun _ : C => μ))).mp ?_
      have heq_gs : (fun p : (C → E) × ({i : ι // i ∉ C} → E) => gs p.2) =
          (fun x => ∏ D ∈ s, F D x) ∘ piSplitEquiv E C :=
        funext fun p => (hgs_eq p).symm
      rw [heq_gs]
      exact (hmp.integrable_comp_emb (piSplitEquiv E C).measurableEmbedding).mpr hprod_int
    refine ⟨?_, ?_⟩
    · have heq_prod : (fun x : ι → E => ∏ D ∈ insert C s, F D x) =
          (fun p : (C → E) × ({i : ι // i ∉ C} → E) => fC p.1 * gs p.2) ∘
            (piSplitEquiv E C).symm := by
        ext x
        simpa only [Function.comp_apply, (piSplitEquiv E C).apply_symm_apply] using
          hsplit_eq ((piSplitEquiv E C).symm x)
      rw [heq_prod]
      exact ((hmp.symm).integrable_comp_emb
        (piSplitEquiv E C).symm.measurableEmbedding).mpr (hfC_int.mul_prod hgs_int)
    have hintC_eq : ∫ x, F C x ∂(Measure.pi fun _ : ι => μ) =
        ∫ y, fC y ∂(Measure.pi fun _ : C => μ) := by
      rw [← hmp.integral_comp' (F C)]
      have hfun : (fun p : (C → E) × ({i : ι // i ∉ C} → E) => F C (piSplitEquiv E C p)) =
          fun p => fC p.1 * (1 : ℝ) := funext fun p => by rw [hfC_eq p, mul_one]
      rw [hfun, integral_prod_mul (f := fC) (g := fun _ : {i : ι // i ∉ C} → E => (1 : ℝ))]
      simp
    have hints_eq : ∫ x, (∏ D ∈ s, F D x) ∂(Measure.pi fun _ : ι => μ) =
        ∫ y, gs y ∂(Measure.pi fun _ : {i : ι // i ∉ C} => μ) := by
      rw [← hmp.integral_comp' (fun x => ∏ D ∈ s, F D x)]
      have hfun : (fun p : (C → E) × ({i : ι // i ∉ C} → E) =>
          ∏ D ∈ s, F D (piSplitEquiv E C p)) =
          fun p => (1 : ℝ) * gs p.2 := funext fun p => by rw [hgs_eq p, one_mul]
      rw [hfun, integral_prod_mul (f := fun _ : C → E => (1 : ℝ)) (g := gs)]
      simp
    rw [← hmp.integral_comp' (fun x => ∏ D ∈ insert C s, F D x)]
    have hfun : (fun p : (C → E) × ({i : ι // i ∉ C} → E) =>
        ∏ D ∈ insert C s, F D (piSplitEquiv E C p)) =
        fun p => fC p.1 * gs p.2 := funext hsplit_eq
    rw [hfun, integral_prod_mul (f := fC) (g := gs), ← hintC_eq, ← hints_eq, hprod_eq,
      Finset.prod_insert hCs]

private def pairDatabaseEquiv (d n : ℕ) :
    (Fin n → FeatureVec d × FeatureVec d) ≃ᵐ DatabasePair d n :=
  MeasurableEquiv.arrowProdEquivProdArrow (FeatureVec d) (FeatureVec d) (Fin n)

private lemma measurePreserving_pairDatabaseEquiv (d n : ℕ) :
    MeasurePreserving (pairDatabaseEquiv d n)
      (Measure.pi fun _ : Fin n => (stdGaussianRow d).prod (stdGaussianRow d))
      (nullMeasure d n) := by
  rw [nullMeasure_def, stdDatabaseMeasure_def]
  exact measurePreserving_arrowProdEquivProdArrow (FeatureVec d) (FeatureVec d) (Fin n)
    (fun _ => stdGaussianRow d) (fun _ => stdGaussianRow d)

/-- Integrability and expectation factorization of `cycleLikelihoodProd` over pairwise disjoint
`σ`-invariant subsets when each factor is integrable under `nullMeasure d n`. -/
theorem integrable_and_integral_prod_disjoint_invariant_null (d n : ℕ) (ρ : ℝ)
    (σ : Equiv.Perm (Fin n)) (s : Finset (Finset (Fin n)))
    (hdisj : (s : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hinv : ∀ C ∈ s, ∀ i ∈ C, σ i ∈ C)
    (hint : ∀ C ∈ s, Integrable (cycleLikelihoodProd ρ σ C) (nullMeasure d n)) :
    Integrable (fun p => ∏ C ∈ s, cycleLikelihoodProd ρ σ C p) (nullMeasure d n) ∧
      ∫ p, (∏ C ∈ s, cycleLikelihoodProd ρ σ C p) ∂(nullMeasure d n) =
        ∏ C ∈ s, ∫ p, cycleLikelihoodProd ρ σ C p ∂(nullMeasure d n) := by
  let μpair : Measure (FeatureVec d × FeatureVec d) := (stdGaussianRow d).prod (stdGaussianRow d)
  let F : Finset (Fin n) → (Fin n → FeatureVec d × FeatureVec d) → ℝ :=
    fun C z => cycleLikelihoodProd ρ σ C (pairDatabaseEquiv d n z)
  have hlocal : ∀ C ∈ s, ∃ f : (C → FeatureVec d × FeatureVec d) → ℝ,
      ∀ z, F C z = f (fun i => z i.1) := by
    intro C hC
    refine ⟨fun w => ∏ i : C, pairLikelihoodRatio ρ (w i).1 (w ⟨σ i.1, hinv C hC i.1 i.2⟩).2 *
      pairLikelihoodRatio ρ (w i).1 (w i).2, fun z => ?_⟩
    simp only [F, cycleLikelihoodProd_apply, rowPairRatio_apply, pairDatabaseEquiv,
      MeasurableEquiv.arrowProdEquivProdArrow, MeasurableEquiv.coe_mk,
      Equiv.arrowProdEquivProdArrow_apply]
    exact (Finset.prod_coe_sort C fun i =>
      pairLikelihoodRatio ρ (z i).1 (z (σ i)).2 * pairLikelihoodRatio ρ (z i).1 (z i).2).symm
  have hmp := measurePreserving_pairDatabaseEquiv d n
  obtain ⟨hpi_int, hpi_eq⟩ := integrable_and_integral_prod_disjoint_pi μpair s hdisj F hlocal
    (fun C hC => (hmp.integrable_comp_emb (pairDatabaseEquiv d n).measurableEmbedding
      (g := cycleLikelihoodProd ρ σ C)).mpr (hint C hC))
  refine ⟨(hmp.integrable_comp_emb (pairDatabaseEquiv d n).measurableEmbedding
    (g := fun p => ∏ C ∈ s, cycleLikelihoodProd ρ σ C p)).mp hpi_int, ?_⟩
  rw [← hmp.integral_comp' (fun p => ∏ C ∈ s, cycleLikelihoodProd ρ σ C p)]
  change ∫ z, (∏ C ∈ s, F C z) ∂(Measure.pi fun _ : Fin n => μpair) = _
  rw [hpi_eq]
  refine Finset.prod_congr rfl fun C _ => ?_
  have hcomp : ∫ z, cycleLikelihoodProd ρ σ C (pairDatabaseEquiv d n z)
      ∂(Measure.pi fun _ : Fin n => μpair) =
      ∫ p, cycleLikelihoodProd ρ σ C p ∂(nullMeasure d n) :=
    hmp.integral_comp' (cycleLikelihoodProd ρ σ C)
  exact hcomp

end CycleDecomposition

/-! ### 2. Exact Cycle Expectation Under Null Hypothesis -/

section CycleExpectation

private lemma gaussianPDFReal_mul_exp_quad {a : ℝ} (ha : 0 ≤ a) (b u : ℝ) :
    gaussianPDFReal 0 1 u • Real.exp (-a * u ^ 2 + b * u) =
      ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (b ^ 2 / (2 * (1 + 2 * a)))) *
        Real.exp (-((1 + 2 * a) / 2) * (u - b / (1 + 2 * a)) ^ 2) := by
  have h1a_ne : 1 + 2 * a ≠ 0 := by linarith
  rw [smul_eq_mul, TauCeti.Probability.gaussianPDFReal_zero_one,
    mul_assoc (Real.sqrt (2 * Real.pi))⁻¹, ← Real.exp_add,
    mul_assoc (Real.sqrt (2 * Real.pi))⁻¹, ← Real.exp_add]
  congr 2
  field_simp
  ring

private lemma integrable_exp_neg_mul_sq_add_gaussianReal {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    Integrable (fun u : ℝ => Real.exp (-a * u ^ 2 + b * u)) (gaussianReal 0 1) := by
  rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero]
  simp_rw [gaussianPDFReal_mul_exp_quad ha b]
  exact ((integrable_exp_neg_mul_sq (by linarith : 0 < (1 + 2 * a) / 2)).comp_sub_right
    (b / (1 + 2 * a))).const_mul _

private lemma integral_exp_neg_mul_sq_add_gaussianReal {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
    ∫ u : ℝ, Real.exp (-a * u ^ 2 + b * u) ∂(gaussianReal 0 1) =
      (1 + 2 * a) ^ (-1 / 2 : ℝ) * Real.exp (b ^ 2 / (2 * (1 + 2 * a))) := by
  have h1a_pos : 0 < 1 + 2 * a := by linarith
  have h1a_ne : 1 + 2 * a ≠ 0 := h1a_pos.ne'
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp_rw [gaussianPDFReal_mul_exp_quad ha b]
  rw [integral_const_mul,
    show (fun u : ℝ => Real.exp (-((1 + 2 * a) / 2) * (u - b / (1 + 2 * a)) ^ 2)) =
      fun u : ℝ => Real.exp (-((1 + 2 * a) / 2) * (u + -(b / (1 + 2 * a))) ^ 2) by
      ext u; ring_nf,
    integral_add_right_eq_self (fun u : ℝ => Real.exp (-((1 + 2 * a) / 2) * u ^ 2))
      (-(b / (1 + 2 * a))),
    integral_gaussian ((1 + 2 * a) / 2)]
  have hdiv : Real.pi / ((1 + 2 * a) / 2) = (2 * Real.pi) / (1 + 2 * a) := by field_simp
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hfactor : (Real.sqrt (2 * Real.pi))⁻¹ * Real.sqrt (Real.pi / ((1 + 2 * a) / 2)) =
      (1 + 2 * a) ^ (-1 / 2 : ℝ) := by
    rw [hdiv, Real.sqrt_div (by positivity),
      show (-1 / 2 : ℝ) = -(1 / 2) from by norm_num, Real.rpow_neg h1a_pos.le,
      ← Real.sqrt_eq_rpow]
    field_simp
  rw [mul_right_comm, hfactor]

private def cycleDriftMatrix (ρ : ℝ) (m : ℕ) [NeZero m] : Matrix (Fin m) (Fin m) ℝ :=
  fun i j : Fin m =>
    (ρ ^ 2 / (1 - ρ ^ 4)) *
      (-2 * ρ ^ 2 * (if i = j then 1 else 0) +
        (if j = i + 1 then 1 else 0) + (if i = j + 1 then 1 else 0))

private lemma isHermitian_cycleDriftMatrix (ρ : ℝ) (m : ℕ) [NeZero m] :
    (cycleDriftMatrix ρ m).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, cycleDriftMatrix,
    eq_comm (a := j) (b := i)]
  ring

private lemma one_sub_smul_cycleDriftMatrix (ρ : ℝ) (m : ℕ) [NeZero m] :
    1 - (2 * (1 / 2 : ℝ)) • cycleDriftMatrix ρ m = cyclePrecisionMatrix ρ m := by
  ext i j
  simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    cycleDriftMatrix, cyclePrecisionMatrix_apply_neZero]
  ring

private lemma quadForm_cycleDriftMatrix (ρ : ℝ) (m : ℕ) [NeZero m] (y : Fin m → ℝ) :
    (1 / 2 : ℝ) * (y ⬝ᵥ (cycleDriftMatrix ρ m).mulVec y) =
      -(ρ ^ 4 / (1 - ρ ^ 4)) * (∑ i : Fin m, y i ^ 2) +
        (ρ ^ 2 / (1 - ρ ^ 4)) * (∑ i : Fin m, y i * y (i + 1)) := by
  have hmat : cycleDriftMatrix ρ m = Matrix.of (fun i j : Fin m =>
      (-2 * ρ ^ 4 / (1 - ρ ^ 4)) * (if i = j then 1 else 0) +
        (ρ ^ 2 / (1 - ρ ^ 4)) *
          ((if j = i + 1 then 1 else 0) + (if i = j + 1 then 1 else 0))) := by
    ext i j
    simp only [cycleDriftMatrix, Matrix.of_apply]
    ring
  rw [hmat, dotProduct_mulVec_tridiagonal]
  ring

private def cycleProd1D (ρ : ℝ) (m : ℕ) [NeZero m] (x y : Fin m → ℝ) : ℝ :=
  (1 - ρ ^ 2) ^ (-(m : ℝ)) *
    Real.exp (-((∑ j : Fin m, (ρ ^ 2 * x j ^ 2 + ρ ^ 2 * y j ^ 2 -
      ρ * x j * (y j + y (j + 1)))) / (1 - ρ ^ 2)))

private lemma cycleProd1D_nonneg {ρ : ℝ} (hρ : |ρ| < 1) (m : ℕ) [NeZero m] (x y : Fin m → ℝ) :
    0 ≤ cycleProd1D ρ m x y := by
  have h1m2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  exact mul_nonneg (Real.rpow_nonneg h1m2 _) (Real.exp_pos _).le

private lemma measurable_cycleProd1D (ρ : ℝ) (m : ℕ) [NeZero m] :
    Measurable (fun p : (Fin m → ℝ) × (Fin m → ℝ) => cycleProd1D ρ m p.1 p.2) := by
  dsimp [cycleProd1D]
  fun_prop

private lemma integrable_and_integral_cycleProd1D {ρ : ℝ} (hρ : |ρ| < 1) {m : ℕ} [NeZero m]
    (hm : 1 ≤ m) :
    Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) => cycleProd1D ρ m p.1 p.2)
      ((Measure.pi fun _ : Fin m => gaussianReal 0 1).prod
        (Measure.pi fun _ : Fin m => gaussianReal 0 1)) ∧
      ∫ p : (Fin m → ℝ) × (Fin m → ℝ), cycleProd1D ρ m p.1 p.2
          ∂((Measure.pi fun _ : Fin m => gaussianReal 0 1).prod
            (Measure.pi fun _ : Fin m => gaussianReal 0 1)) =
        (1 - ρ ^ (2 * m))⁻¹ := by
  let γm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 1
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have h1p2 : 0 < 1 + ρ ^ 2 := by positivity
  have h1m4 : 0 < 1 - ρ ^ 4 := by nlinarith [sq_nonneg ρ]
  have h1m2m : 0 < 1 - ρ ^ (2 * m) := by
    have hpow : ρ ^ (2 * m) < 1 := by
      rw [pow_mul]
      exact pow_lt_one₀ (sq_nonneg ρ) (by nlinarith [abs_lt.1 hρ]) (by omega)
    linarith
  have ha_nonneg : 0 ≤ ρ ^ 2 / (1 - ρ ^ 2) := div_nonneg (sq_nonneg ρ) h1m2.le
  have hsplit_x : ∀ x y : Fin m → ℝ,
      cycleProd1D ρ m x y =
        ((1 - ρ ^ 2) ^ (-(m : ℝ)) *
          Real.exp (-(ρ ^ 2 / (1 - ρ ^ 2)) * ∑ j : Fin m, y j ^ 2)) *
          ∏ j : Fin m, Real.exp (-(ρ ^ 2 / (1 - ρ ^ 2)) * x j ^ 2 +
            (ρ / (1 - ρ ^ 2)) * (y j + y (j + 1)) * x j) := by
    intro x y
    have hpt : ∀ j : Fin m,
        -((ρ ^ 2 * x j ^ 2 + ρ ^ 2 * y j ^ 2 - ρ * x j * (y j + y (j + 1))) / (1 - ρ ^ 2)) =
          -(ρ ^ 2 / (1 - ρ ^ 2)) * y j ^ 2 +
            (-(ρ ^ 2 / (1 - ρ ^ 2)) * x j ^ 2 +
              (ρ / (1 - ρ ^ 2)) * (y j + y (j + 1)) * x j) := fun j => by ring
    dsimp [cycleProd1D]
    rw [← Real.exp_sum, mul_assoc, ← Real.exp_add]
    congr 2
    have hneg_sum : -((∑ j : Fin m, (ρ ^ 2 * x j ^ 2 + ρ ^ 2 * y j ^ 2 -
        ρ * x j * (y j + y (j + 1)))) / (1 - ρ ^ 2)) =
        ∑ j : Fin m, -((ρ ^ 2 * x j ^ 2 + ρ ^ 2 * y j ^ 2 -
          ρ * x j * (y j + y (j + 1))) / (1 - ρ ^ 2)) := by
      rw [← neg_div, ← Finset.sum_neg_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => neg_div _ _
    rw [hneg_sum]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hint_x : ∀ y : Fin m → ℝ, Integrable (fun x : Fin m → ℝ => cycleProd1D ρ m x y) γm := by
    intro y
    simp_rw [hsplit_x _ y]
    exact (Integrable.fintype_prod fun j =>
      integrable_exp_neg_mul_sq_add_gaussianReal ha_nonneg
        ((ρ / (1 - ρ ^ 2)) * (y j + y (j + 1)))).const_mul _
  have hintegral_x : ∀ y : Fin m → ℝ,
      (∫ x : Fin m → ℝ, cycleProd1D ρ m x y ∂γm) =
        (1 - ρ ^ 4) ^ (-(m : ℝ) / 2) *
          Real.exp ((1 / 2 : ℝ) * (y ⬝ᵥ (cycleDriftMatrix ρ m).mulVec y)) := by
    intro y
    simp_rw [hsplit_x _ y]
    rw [integral_const_mul,
      integral_fintype_prod_eq_prod (fun j (u : ℝ) =>
        Real.exp (-(ρ ^ 2 / (1 - ρ ^ 2)) * u ^ 2 + (ρ / (1 - ρ ^ 2)) * (y j + y (j + 1)) * u))]
    simp_rw [integral_exp_neg_mul_sq_add_gaussianReal ha_nonneg]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    have hconst :
        (1 - ρ ^ 2) ^ (-(m : ℝ)) * ((1 + 2 * (ρ ^ 2 / (1 - ρ ^ 2))) ^ (-1 / 2 : ℝ)) ^ m =
          (1 - ρ ^ 4) ^ (-(m : ℝ) / 2) := by
      have h1a : 1 + 2 * (ρ ^ 2 / (1 - ρ ^ 2)) = (1 + ρ ^ 2) / (1 - ρ ^ 2) := by
        have h1m2_ne : 1 - ρ ^ 2 ≠ 0 := h1m2.ne'
        field_simp
        ring
      have hrhs : (1 - ρ ^ 4) ^ (-(m : ℝ) / 2) =
          (((1 - ρ ^ 2) ^ ((m : ℝ) / 2)) * ((1 + ρ ^ 2) ^ ((m : ℝ) / 2)))⁻¹ := by
        rw [show (-(m : ℝ) / 2) = -((m : ℝ) / 2) from by ring, Real.rpow_neg h1m4.le,
          show (1 - ρ ^ 4) = (1 - ρ ^ 2) * (1 + ρ ^ 2) from by ring,
          Real.mul_rpow h1m2.le h1p2.le]
      have hlhs1 : (1 - ρ ^ 2) ^ (-(m : ℝ)) = ((1 - ρ ^ 2) ^ (m : ℝ))⁻¹ :=
        Real.rpow_neg h1m2.le m
      have hlhs2 : ((1 + ρ ^ 2) / (1 - ρ ^ 2)) ^ (-((m : ℝ) / 2)) =
          ((1 + ρ ^ 2) ^ ((m : ℝ) / 2))⁻¹ / ((1 - ρ ^ 2) ^ ((m : ℝ) / 2))⁻¹ := by
        rw [Real.div_rpow h1p2.le h1m2.le, Real.rpow_neg h1p2.le, Real.rpow_neg h1m2.le]
      rw [h1a, ← Real.rpow_natCast (((1 + ρ ^ 2) / (1 - ρ ^ 2)) ^ (-1 / 2 : ℝ)) m,
        ← Real.rpow_mul (div_nonneg h1p2.le h1m2.le),
        show (-1 / 2 : ℝ) * m = -((m : ℝ) / 2) from by ring,
        hlhs1, hlhs2, hrhs]
      have ha_eq : (1 - ρ ^ 2) ^ (m : ℝ) =
          (1 - ρ ^ 2) ^ ((m : ℝ) / 2) * (1 - ρ ^ 2) ^ ((m : ℝ) / 2) := by
        rw [← Real.rpow_add h1m2, add_halves]
      have h1 : (1 - ρ ^ 2) ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1m2 _).ne'
      have h2 : (1 + ρ ^ 2) ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h1p2 _).ne'
      rw [ha_eq]
      field_simp
    have hexp :
        -(ρ ^ 2 / (1 - ρ ^ 2)) * ∑ j : Fin m, y j ^ 2 +
          ∑ j : Fin m, ((ρ / (1 - ρ ^ 2)) * (y j + y (j + 1))) ^ 2 /
            (2 * (1 + 2 * (ρ ^ 2 / (1 - ρ ^ 2)))) =
          (1 / 2 : ℝ) * (y ⬝ᵥ (cycleDriftMatrix ρ m).mulVec y) := by
      have hshift_sq : ∑ j : Fin m, y (j + 1) ^ 2 = ∑ j : Fin m, y j ^ 2 :=
        Equiv.sum_comp (Equiv.addRight (1 : Fin m)) (fun j => y j ^ 2)
      have hpt2 : ∀ j : Fin m,
          ((ρ / (1 - ρ ^ 2)) * (y j + y (j + 1))) ^ 2 /
            (2 * (1 + 2 * (ρ ^ 2 / (1 - ρ ^ 2)))) =
            (ρ ^ 2 / (2 * (1 - ρ ^ 4))) * y j ^ 2 +
              (ρ ^ 2 / (2 * (1 - ρ ^ 4))) * y (j + 1) ^ 2 +
              (ρ ^ 2 / (1 - ρ ^ 4)) * (y j * y (j + 1)) := by
        intro j
        have h1m2_ne : 1 - ρ ^ 2 ≠ 0 := h1m2.ne'
        have h1p2_ne : 1 + ρ ^ 2 ≠ 0 := h1p2.ne'
        have h1m4_ne : 1 - ρ ^ 4 ≠ 0 := h1m4.ne'
        field_simp
        ring
      simp_rw [hpt2, Finset.sum_add_distrib, ← Finset.mul_sum, hshift_sq]
      rw [quadForm_cycleDriftMatrix]
      set S₁ : ℝ := ∑ j : Fin m, y j ^ 2
      set S₂ : ℝ := ∑ j : Fin m, y j * y (j + 1)
      have h1m2_ne : 1 - ρ ^ 2 ≠ 0 := h1m2.ne'
      have h1m4_ne : 1 - ρ ^ 4 ≠ 0 := h1m4.ne'
      field_simp
      ring
    rw [mul_mul_mul_comm, hconst, ← Real.exp_add, hexp]
  let R : Matrix (Fin m) (Fin m) ℝ := cycleDriftMatrix ρ m
  have hR : R.IsHermitian := isHermitian_cycleDriftMatrix ρ m
  have hpos : (1 - (2 * (1 / 2 : ℝ)) • R).PosDef := by
    rw [one_sub_smul_cycleDriftMatrix]
    exact posDef_cyclePrecisionMatrix hρ hm
  have heig_lt : ∀ j : Fin m, 2 * (1 / 2 : ℝ) * hR.eigenvalues j < 1 :=
    (hR.posDef_one_sub_smul_iff (2 * (1 / 2 : ℝ))).mp hpos
  have hmem_exp : (1 / 2 : ℝ) ∈
      integrableExpSet (fun v : EuclideanSpace ℝ (Fin m) => ⟪v, R.toEuclideanLin v⟫)
        (stdGaussian (EuclideanSpace ℝ (Fin m))) :=
    (TauCeti.Probability.mem_integrableExpSet_inner_toEuclideanLin_stdGaussian_iff hR (1 / 2)).mpr
      heig_lt
  have hmgf : mgf (fun v : EuclideanSpace ℝ (Fin m) => ⟪v, R.toEuclideanLin v⟫)
      (stdGaussian (EuclideanSpace ℝ (Fin m))) (1 / 2) =
      (1 - (2 * (1 / 2 : ℝ)) • R).det ^ (-1 / 2 : ℝ) := by
    have hdet := hR.det_one_sub_smul (2 * (1 / 2 : ℝ))
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hdet
    rw [TauCeti.Probability.mgf_inner_toEuclideanLin_stdGaussian hR heig_lt,
      Real.finsetProd_rpow _ _ (fun j _ => by linarith [heig_lt j]) _, ← hdet]
  have hinner_eq : ∀ y : Fin m → ℝ,
      ⟪WithLp.toLp (2 : ℝ≥0∞) y, R.toEuclideanLin (WithLp.toLp (2 : ℝ≥0∞) y)⟫ =
        y ⬝ᵥ R.mulVec y := fun y => by
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      dotProduct_comm]
  have hmap_std : γm.map (WithLp.toLp (2 : ℝ≥0∞) : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) =
      stdGaussian (EuclideanSpace ℝ (Fin m)) :=
    map_pi_eq_stdGaussian
  have hy_int : Integrable (fun y : Fin m → ℝ =>
      (1 - ρ ^ 4) ^ (-(m : ℝ) / 2) * Real.exp ((1 / 2 : ℝ) * (y ⬝ᵥ R.mulVec y))) γm := by
    refine Integrable.const_mul ?_ _
    have h1 : Integrable (fun v : EuclideanSpace ℝ (Fin m) =>
        Real.exp ((1 / 2 : ℝ) * ⟪v, R.toEuclideanLin v⟫))
        (stdGaussian (EuclideanSpace ℝ (Fin m))) := hmem_exp
    rw [← hmap_std, integrable_map_measure (by fun_prop) (by fun_prop)] at h1
    simpa [Function.comp_def, hinner_eq] using h1
  have hy_eq : (∫ y : Fin m → ℝ,
      (1 - ρ ^ 4) ^ (-(m : ℝ) / 2) * Real.exp ((1 / 2 : ℝ) * (y ⬝ᵥ R.mulVec y)) ∂γm) =
      (1 - ρ ^ (2 * m))⁻¹ := by
    rw [integral_const_mul]
    have h2 : (∫ y : Fin m → ℝ, Real.exp ((1 / 2 : ℝ) * (y ⬝ᵥ R.mulVec y)) ∂γm) =
        mgf (fun v : EuclideanSpace ℝ (Fin m) => ⟪v, R.toEuclideanLin v⟫)
          (stdGaussian (EuclideanSpace ℝ (Fin m))) (1 / 2) := by
      dsimp [mgf]
      rw [← hmap_std, integral_map (by fun_prop) (by fun_prop)]
      refine integral_congr_ae (.of_forall fun y => ?_)
      dsimp only
      rw [← hinner_eq y]
    rw [h2, hmgf, one_sub_smul_cycleDriftMatrix, det_cyclePrecisionMatrix_eq hρ hm]
    have hpow4_pos : 0 < (1 - ρ ^ 4) ^ (-m : ℤ) := zpow_pos h1m4 (-m)
    rw [Real.mul_rpow hpow4_pos.le (sq_nonneg _), ← Real.rpow_intCast ((1 - ρ ^ 4)) (-m),
      ← Real.rpow_mul h1m4.le, ← Real.rpow_natCast (1 - ρ ^ (2 * m)) 2,
      ← Real.rpow_mul h1m2m.le, show ((-m : ℤ) : ℝ) * (-1 / 2 : ℝ) = (m : ℝ) / 2 from by
        push_cast; ring,
      show ((2 : ℕ) : ℝ) * (-1 / 2 : ℝ) = -1 from by norm_num, Real.rpow_neg_one, ← mul_assoc,
      ← Real.rpow_add h1m4, show -(m : ℝ) / 2 + (m : ℝ) / 2 = 0 from by ring, Real.rpow_zero,
      one_mul]
  have hjoint_int : Integrable (fun p : (Fin m → ℝ) × (Fin m → ℝ) => cycleProd1D ρ m p.1 p.2)
      (γm.prod γm) := by
    refine ⟨(measurable_cycleProd1D ρ m).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have henorm : (fun p : (Fin m → ℝ) × (Fin m → ℝ) => ‖cycleProd1D ρ m p.1 p.2‖ₑ) =
        fun p => ENNReal.ofReal (cycleProd1D ρ m p.1 p.2) :=
      funext fun p => eNorm_eq_ofReal (cycleProd1D_nonneg hρ m p.1 p.2)
    rw [henorm, lintegral_prod_symm _ (measurable_cycleProd1D ρ m).ennreal_ofReal.aemeasurable]
    have hinner_l : ∀ y : Fin m → ℝ,
        (∫⁻ x : Fin m → ℝ, ENNReal.ofReal (cycleProd1D ρ m x y) ∂γm) =
          ENNReal.ofReal ((1 - ρ ^ 4) ^ (-(m : ℝ) / 2) *
            Real.exp ((1 / 2 : ℝ) * (y ⬝ᵥ R.mulVec y))) := fun y => by
      rw [← ofReal_integral_eq_lintegral_ofReal (hint_x y)
        (.of_forall fun x => cycleProd1D_nonneg hρ m x y), hintegral_x y]
    simp_rw [hinner_l]
    rw [← ofReal_integral_eq_lintegral_ofReal hy_int (.of_forall fun y => by positivity)]
    exact ENNReal.ofReal_lt_top
  refine ⟨hjoint_int, ?_⟩
  rw [integral_prod_symm _ hjoint_int]
  simp_rw [hintegral_x]
  exact hy_eq

private def piCommMeasurableEquiv (α β E : Type*) [MeasurableSpace E] :
    (α → β → E) ≃ᵐ (β → α → E) where
  toEquiv := Equiv.piComm (fun _ _ => E)
  measurable_toFun := measurable_pi_iff.mpr fun b =>
    measurable_pi_iff.mpr fun a => (measurable_pi_apply b).comp (measurable_pi_apply a)
  measurable_invFun := measurable_pi_iff.mpr fun a =>
    measurable_pi_iff.mpr fun b => (measurable_pi_apply a).comp (measurable_pi_apply b)

private lemma measurePreserving_piComm (α β E : Type*) [Fintype α] [Fintype β]
    [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] :
    MeasurePreserving (piCommMeasurableEquiv α β E)
      (Measure.pi fun _ : α => Measure.pi fun _ : β => μ)
      (Measure.pi fun _ : β => Measure.pi fun _ : α => μ) where
  measurable := (piCommMeasurableEquiv α β E).measurable
  map_eq := by
    refine (Measure.pi_eq_generateFrom (fun _ => generateFrom_pi)
      (fun _ => isPiSystem_pi)
      (fun _ => Measure.FiniteSpanningSetsIn.pi fun _ => μ.toFiniteSpanningSetsIn)
      fun s hs => ?_).symm
    have hmem : ∀ b : β, ∃ t : α → Set E, (∀ a, MeasurableSet (t a)) ∧ Set.univ.pi t = s b := by
      intro b
      obtain ⟨t, ht, hst⟩ := hs b
      exact ⟨t, fun a => ht a (Set.mem_univ a), hst⟩
    choose t ht_meas ht_eq using hmem
    rw [(piCommMeasurableEquiv α β E).map_apply]
    have hpre : piCommMeasurableEquiv α β E ⁻¹' Set.univ.pi s =
        Set.univ.pi fun a => Set.univ.pi fun b => t b a := by
      ext f
      simp only [Set.mem_preimage, Set.mem_univ_pi, ← ht_eq, piCommMeasurableEquiv,
        MeasurableEquiv.coe_mk, Equiv.piComm_apply]
      exact forall_comm
    rw [hpre, Measure.pi_pi]
    simp_rw [Measure.pi_pi]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun b _ => ?_
    rw [← ht_eq b, Measure.pi_pi]

private lemma measurePreserving_pi_comp_injective {ι ι' E : Type*} [Fintype ι] [Fintype ι']
    [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (f : ι' → ι) (hf : Function.Injective f) :
    MeasurePreserving (fun (x : ι → E) (j : ι') => x (f j))
      (Measure.pi fun _ : ι => μ) (Measure.pi fun _ : ι' => μ) where
  measurable := by fun_prop
  map_eq := by
    classical
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs)]
    let t : ι → Set E := fun i => if h : ∃ j : ι', f j = i then s h.choose else Set.univ
    have ht_meas : ∀ i, MeasurableSet (t i) := fun i => by
      dsimp [t]
      split_ifs
      · exact hs _
      · exact MeasurableSet.univ
    have hpre : (fun (x : ι → E) (j : ι') => x (f j)) ⁻¹' Set.univ.pi s = Set.univ.pi t := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ_pi, t]
      constructor
      · intro hx i
        split_ifs with h
        · convert hx h.choose using 2
          exact h.choose_spec.symm
        · exact Set.mem_univ _
      · intro hx j
        have h : ∃ j' : ι', f j' = f j := ⟨j, rfl⟩
        have hxj := hx (f j)
        rw [dite_eq_left h, hf h.choose_spec] at hxj
        exact hxj
    rw [hpre, Measure.pi_pi, ← Finset.prod_mul_prod_compl (Finset.univ.image f)]
    have hcompl : (∏ i ∈ (Finset.univ.image f)ᶜ, μ (t i)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      rw [Finset.mem_compl, Finset.mem_image] at hi
      push Not at hi
      have hnot : ¬ ∃ j : ι', f j = i := fun ⟨j, hj⟩ => hi j (Finset.mem_univ j) hj
      simp [t, hnot]
    rw [hcompl, mul_one, Finset.prod_image (fun j₁ _ j₂ _ h => hf h)]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h : ∃ j' : ι', f j' = f j := ⟨j, rfl⟩
    dsimp [t]
    rw [dite_eq_left h, hf h.choose_spec]

private def cycleOrbitEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    Fin (σ.cycleLength x) ≃ σ.cycleOrbit x where
  toFun j := ⟨(σ ^ (j : ℕ)) x, Equiv.Perm.mem_cycleOrbit_iff.mpr ⟨(j : ℕ), rfl⟩⟩
  invFun y :=
    let k := (Equiv.Perm.mem_cycleOrbit_iff.mp y.2).choose
    let r : ℕ := Int.natMod k (σ.cycleLength x)
    have hr : r < σ.cycleLength x := Int.natMod_lt (σ.cycleLength_pos x).ne'
    ⟨r, hr⟩
  left_inv j := by
    apply Fin.ext
    dsimp only
    let m : ℕ := σ.cycleLength x
    have hm_pos : 0 < m := σ.cycleLength_pos x
    have hj_lt : (j : ℕ) < m := j.isLt
    let k : ℤ := (Equiv.Perm.mem_cycleOrbit_iff.mp
      (⟨(σ ^ (j : ℕ)) x, Equiv.Perm.mem_cycleOrbit_iff.mpr ⟨(j : ℕ), rfl⟩⟩ :
        σ.cycleOrbit x).2).choose
    have hk_spec : (σ ^ k) x = (σ ^ (j : ℕ)) x :=
      (Equiv.Perm.mem_cycleOrbit_iff.mp
        (⟨(σ ^ (j : ℕ)) x, Equiv.Perm.mem_cycleOrbit_iff.mpr ⟨(j : ℕ), rfl⟩⟩ :
          σ.cycleOrbit x).2).choose_spec
    let r : ℕ := Int.natMod k m
    have hr_pow : (σ ^ r) x = (σ ^ (j : ℕ)) x :=
      (perm_zpow_eq_pow_natMod σ x k).symm.trans hk_spec
    have hr_lt : r < m := Int.natMod_lt hm_pos.ne'
    have hdiff : (σ ^ (m + r - (j : ℕ))) x = x := by
      have hle : (j : ℕ) ≤ m + r := Nat.le_trans hj_lt.le (Nat.le_add_right m r)
      have h1 : (σ ^ (j : ℕ)) ((σ ^ (m + r - (j : ℕ))) x) = (σ ^ (j : ℕ)) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hle, add_comm m r,
          pow_add, Equiv.Perm.mul_apply, Equiv.Perm.pow_cycleLength_apply, hr_pow]
      exact (σ ^ (j : ℕ)).injective h1
    have hdvd : m ∣ m + r - (j : ℕ) :=
      (Equiv.Perm.pow_apply_eq_self_iff_cycleLength_dvd σ x _).mp hdiff
    obtain ⟨q, hq⟩ := hdvd
    change r = (j : ℕ)
    rcases q with _ | _ | q
    · rw [mul_zero] at hq
      have h1 : m + r - (j : ℕ) = 0 := hq
      have h2 : (j : ℕ) < m + r := Nat.lt_of_lt_of_le hj_lt (Nat.le_add_right m r)
      omega
    · rw [Nat.zero_add, mul_one] at hq
      have hle : (j : ℕ) ≤ m + r := Nat.le_trans hj_lt.le (Nat.le_add_right m r)
      have h1 : m + r - (j : ℕ) = m := hq
      omega
    · have h2m : 2 * m ≤ m * (q + 2) := by
        rw [mul_comm 2 m]
        exact Nat.mul_le_mul_left m (by omega)
      have h_lt : m + r - (j : ℕ) < 2 * m :=
        lt_of_le_of_lt (Nat.sub_le _ _) (by simpa [two_mul] using Nat.add_lt_add_left hr_lt m)
      have h_false : m + r - (j : ℕ) < m * (q + 2) := lt_of_lt_of_le h_lt h2m
      exact absurd hq h_false.ne
  right_inv y := by
    apply Subtype.ext
    dsimp only
    set k := (Equiv.Perm.mem_cycleOrbit_iff.mp y.2).choose
    have hk_spec : (σ ^ k) x = y.1 := (Equiv.Perm.mem_cycleOrbit_iff.mp y.2).choose_spec
    exact (perm_zpow_eq_pow_natMod σ x k).symm.trans hk_spec

private lemma cycleOrbitEquiv_add_one {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n)
    [NeZero (σ.cycleLength x)] (j : Fin (σ.cycleLength x)) :
    σ ((cycleOrbitEquiv σ x j).1) = (cycleOrbitEquiv σ x (j + 1)).1 := by
  change σ ((σ ^ (j : ℕ)) x) = (σ ^ ((j + 1 : Fin (σ.cycleLength x)) : ℕ)) x
  rw [val_add_one_fin]
  by_cases hj : (j : ℕ) + 1 < σ.cycleLength x
  · rw [Nat.mod_eq_of_lt hj, pow_succ', Equiv.Perm.mul_apply]
  · have hj_eq : (j : ℕ) + 1 = σ.cycleLength x := by omega
    rw [hj_eq, Nat.mod_self, pow_zero, Equiv.Perm.coe_one, id_eq]
    calc
      σ ((σ ^ (j : ℕ)) x) = (σ ^ ((j : ℕ) + 1)) x := by rw [pow_succ', Equiv.Perm.mul_apply]
      _ = (σ ^ σ.cycleLength x) x := by rw [hj_eq]
      _ = x := Equiv.Perm.pow_cycleLength_apply σ x

private lemma sum_cycleOrbit_eq_sum_fin {d n : ℕ} (ρ : ℝ) (σ : Equiv.Perm (Fin n)) (x : Fin n)
    [NeZero (σ.cycleLength x)] (p : DatabasePair d n) :
    ∑ i ∈ σ.cycleOrbit x, (ρ ^ 2 * vecNormSq (p.1 i) + ρ ^ 2 * vecNormSq (p.2 i) -
      ρ * (vecInner (p.1 i) (p.2 i) + vecInner (p.1 i) (p.2 (σ i)))) =
      ∑ k : Fin d, ∑ j : Fin (σ.cycleLength x),
        (ρ ^ 2 * p.1 (cycleOrbitEquiv σ x j).1 k ^ 2 +
          ρ ^ 2 * p.2 (cycleOrbitEquiv σ x j).1 k ^ 2 -
          ρ * p.1 (cycleOrbitEquiv σ x j).1 k *
            (p.2 (cycleOrbitEquiv σ x j).1 k + p.2 (cycleOrbitEquiv σ x (j + 1)).1 k)) := by
  let eC := cycleOrbitEquiv σ x
  have h1 :
      ∑ i ∈ σ.cycleOrbit x, (ρ ^ 2 * vecNormSq (p.1 i) + ρ ^ 2 * vecNormSq (p.2 i) -
        ρ * (vecInner (p.1 i) (p.2 i) + vecInner (p.1 i) (p.2 (σ i)))) =
        ∑ j : Fin (σ.cycleLength x),
          (ρ ^ 2 * vecNormSq (p.1 (eC j).1) + ρ ^ 2 * vecNormSq (p.2 (eC j).1) -
            ρ * (vecInner (p.1 (eC j).1) (p.2 (eC j).1) +
              vecInner (p.1 (eC j).1) (p.2 (eC (j + 1)).1))) := by
    rw [← Finset.sum_coe_sort (σ.cycleOrbit x)]
    refine Fintype.sum_equiv eC.symm _ _ fun y => ?_
    have hj : eC (eC.symm y) = y := eC.apply_symm_apply y
    have hnext : σ y.1 = (eC (eC.symm y + 1)).1 := by
      conv_lhs => rw [← hj]
      exact cycleOrbitEquiv_add_one σ x (eC.symm y)
    rw [hj, hnext]
  rw [h1]
  simp only [vecNormSq_apply, vecInner_apply]
  have hterm : ∀ j : Fin (σ.cycleLength x),
      ρ ^ 2 * (∑ k : Fin d, p.1 (eC j).1 k ^ 2) +
        ρ ^ 2 * (∑ k : Fin d, p.2 (eC j).1 k ^ 2) -
        ρ * ((∑ k : Fin d, p.1 (eC j).1 k * p.2 (eC j).1 k) +
          (∑ k : Fin d, p.1 (eC j).1 k * p.2 (eC (j + 1)).1 k)) =
        ∑ k : Fin d, (ρ ^ 2 * p.1 (eC j).1 k ^ 2 + ρ ^ 2 * p.2 (eC j).1 k ^ 2 -
          ρ * p.1 (eC j).1 k * (p.2 (eC j).1 k + p.2 (eC (j + 1)).1 k)) := by
    intro j
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp_rw [hterm]
  exact Finset.sum_comm

private lemma integral_cycleProdFin_null (d m : ℕ) [NeZero m] (hm : 1 ≤ m) {ρ : ℝ}
    (hρ : |ρ| < 1) :
    let cycleProdFin : DatabasePair d m → ℝ := fun q =>
      ∏ k : Fin d, cycleProd1D ρ m (fun j => q.1 j k) (fun j => q.2 j k)
    Integrable cycleProdFin (nullMeasure d m) ∧
      ∫ q, cycleProdFin q ∂(nullMeasure d m) = (1 - ρ ^ (2 * m)) ^ (-(d : ℝ)) := by
  intro cycleProdFin
  have h1m2m : 0 < 1 - ρ ^ (2 * m) := by
    have hpow : ρ ^ (2 * m) < 1 := by
      rw [pow_mul]
      exact pow_lt_one₀ (sq_nonneg ρ) (by nlinarith [abs_lt.1 hρ]) (by omega)
    linarith
  let γm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => gaussianReal 0 1
  let eComm := piCommMeasurableEquiv (Fin m) (Fin d) ℝ
  have hmp_comm : MeasurePreserving eComm (stdDatabaseMeasure d m)
      (Measure.pi fun _ : Fin d => γm) := by
    rw [stdDatabaseMeasure_def]
    simp_rw [stdGaussianRow_eq]
    exact measurePreserving_piComm (Fin m) (Fin d) ℝ (gaussianReal 0 1)
  let ePair := (MeasurableEquiv.arrowProdEquivProdArrow (Fin m → ℝ) (Fin m → ℝ) (Fin d)).symm
  have hmp_pair : MeasurePreserving ePair
      ((Measure.pi fun _ : Fin d => γm).prod (Measure.pi fun _ : Fin d => γm))
      (Measure.pi fun _ : Fin d => γm.prod γm) :=
    (measurePreserving_arrowProdEquivProdArrow (Fin m → ℝ) (Fin m → ℝ) (Fin d)
      (fun _ => γm) (fun _ => γm)).symm
  let eFull : DatabasePair d m ≃ᵐ (Fin d → (Fin m → ℝ) × (Fin m → ℝ)) :=
    (eComm.prodCongr eComm).trans ePair
  have hmp_full : MeasurePreserving eFull (nullMeasure d m)
      (Measure.pi fun _ : Fin d => γm.prod γm) := by
    rw [nullMeasure_def]
    exact hmp_pair.comp (hmp_comm.prod hmp_comm)
  let gFull : (Fin d → (Fin m → ℝ) × (Fin m → ℝ)) → ℝ :=
    fun z => ∏ k : Fin d, cycleProd1D ρ m (z k).1 (z k).2
  have hcycle_eq : ∀ q : DatabasePair d m, cycleProdFin q = gFull (eFull q) := by
    intro q
    rfl
  have heq : cycleProdFin = gFull ∘ eFull := funext hcycle_eq
  obtain ⟨h1d_int, h1d_eq⟩ := integrable_and_integral_cycleProd1D hρ hm
  have hfin_int : Integrable cycleProdFin (nullMeasure d m) := by
    rw [heq]
    exact (hmp_full.integrable_comp_emb eFull.measurableEmbedding).mpr
      (Integrable.fintype_prod fun _ : Fin d => h1d_int)
  refine ⟨hfin_int, ?_⟩
  rw [heq]
  simp only [Function.comp_apply]
  rw [hmp_full.integral_comp' gFull]
  dsimp [gFull]
  rw [integral_fintype_prod_eq_pow (fun p : (Fin m → ℝ) × (Fin m → ℝ) => cycleProd1D ρ m p.1 p.2),
    h1d_eq, Fintype.card_fin, ← Real.rpow_natCast ((1 - ρ ^ (2 * m))⁻¹) d,
    Real.inv_rpow h1m2m.le, ← Real.rpow_neg h1m2m.le]

/-- Exact cycle expectation under the null hypothesis (`lemma: cycle-exp`): for `|ρ| < 1`,
`σ : Equiv.Perm (Fin n)`, and `x : Fin n`, `cycleLikelihoodProd ρ σ (σ.cycleOrbit x)` is
`nullMeasure d n`-integrable with expectation `(1 - ρ ^ (2 * σ.cycleLength x)) ^ (-(d : ℝ))`. -/
theorem integral_cycleLikelihood_null (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    Integrable (cycleLikelihoodProd ρ σ (σ.cycleOrbit x)) (nullMeasure d n) ∧
      ∫ p, cycleLikelihoodProd ρ σ (σ.cycleOrbit x) p ∂(nullMeasure d n) =
        (1 - ρ ^ (2 * σ.cycleLength x)) ^ (-(d : ℝ)) := by
  have hm : 1 ≤ σ.cycleLength x := σ.one_le_cycleLength x
  let : NeZero (σ.cycleLength x) := ⟨by omega⟩
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  let fC : Fin (σ.cycleLength x) → Fin n := fun j => (cycleOrbitEquiv σ x j).1
  have hfC_inj : Function.Injective fC := fun j₁ j₂ h =>
    (cycleOrbitEquiv σ x).injective (Subtype.ext h)
  let proj : DatabasePair d n → DatabasePair d (σ.cycleLength x) :=
    fun p => (fun j => p.1 (fC j), fun j => p.2 (fC j))
  have hmp_row :
      MeasurePreserving (fun (X : Database d n) (j : Fin (σ.cycleLength x)) => X (fC j))
        (stdDatabaseMeasure d n) (stdDatabaseMeasure d (σ.cycleLength x)) := by
    rw [stdDatabaseMeasure_def, stdDatabaseMeasure_def]
    exact measurePreserving_pi_comp_injective (stdGaussianRow d) fC hfC_inj
  have hmp_proj : MeasurePreserving proj (nullMeasure d n) (nullMeasure d (σ.cycleLength x)) := by
    rw [nullMeasure_def, nullMeasure_def]
    exact hmp_row.prod hmp_row
  let cycleProdFin : DatabasePair d (σ.cycleLength x) → ℝ := fun q =>
    ∏ k : Fin d, cycleProd1D ρ (σ.cycleLength x) (fun j => q.1 j k) (fun j => q.2 j k)
  have hcycle_eq : ∀ p : DatabasePair d n,
      cycleLikelihoodProd ρ σ (σ.cycleOrbit x) p = cycleProdFin (proj p) := by
    intro p
    rw [cycleLikelihoodProd_cycleOrbit_eq_exp hρ σ x p]
    dsimp [cycleProdFin, cycleProd1D]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Real.rpow_natCast ((1 - ρ ^ 2) ^ (-(σ.cycleLength x : ℝ))) d,
      ← Real.rpow_mul h1m2.le, Finset.sum_neg_distrib, ← Finset.sum_div,
      ← sum_cycleOrbit_eq_sum_fin ρ σ x p]
    congr 1
    congr 1
    push_cast
    ring
  have heq : cycleLikelihoodProd (d := d) (n := n) ρ σ (σ.cycleOrbit x) = cycleProdFin ∘ proj :=
    funext hcycle_eq
  obtain ⟨hfin_int, hfin_eq⟩ := integral_cycleProdFin_null d (σ.cycleLength x) hm hρ
  refine ⟨?_, ?_⟩
  · rw [heq]
    exact (hmp_proj.integrable_comp hfin_int.aestronglyMeasurable).mpr hfin_int
  · rw [heq]
    change ∫ p, cycleProdFin (proj p) ∂(nullMeasure d n) = _
    calc
      ∫ p, cycleProdFin (proj p) ∂(nullMeasure d n)
        = ∫ q, cycleProdFin q ∂(Measure.map proj (nullMeasure d n)) :=
            (integral_map hmp_proj.measurable.aemeasurable
              (by rw [hmp_proj.map_eq]; exact hfin_int.aestronglyMeasurable)).symm
      _ = ∫ q, cycleProdFin q ∂(nullMeasure d (σ.cycleLength x)) := by rw [hmp_proj.map_eq]
      _ = (1 - ρ ^ (2 * σ.cycleLength x)) ^ (-(d : ℝ)) := hfin_eq

/-- Integrability of `cycleLikelihoodProd ρ σ (σ.cycleOrbit x)` under `nullMeasure d n`. -/
theorem integrable_cycleLikelihood_null (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    Integrable (cycleLikelihoodProd ρ σ (σ.cycleOrbit x)) (nullMeasure d n) :=
  (integral_cycleLikelihood_null d n hρ σ x).1

/-- Expectation formula for `cycleLikelihoodProd ρ σ (σ.cycleOrbit x)` under `nullMeasure d n`. -/
theorem integral_cycleLikelihood_null_eq (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    ∫ p, cycleLikelihoodProd ρ σ (σ.cycleOrbit x) p ∂(nullMeasure d n) =
      (1 - ρ ^ (2 * σ.cycleLength x)) ^ (-(d : ℝ)) :=
  (integral_cycleLikelihood_null d n hρ σ x).2

/-- Any `σ`-invariant subset `C` has `nullMeasure d n`-integrable `cycleLikelihoodProd ρ σ C` for
`|ρ| < 1`. -/
theorem integrable_cycleLikelihoodProd_null (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) (C : Finset (Fin n)) (hinv : ∀ i ∈ C, σ i ∈ C) :
    Integrable (cycleLikelihoodProd ρ σ C) (nullMeasure d n) := by
  have hdisj : (C.image σ.cycleOrbit : Set (Finset (Fin n))).PairwiseDisjoint id :=
    (pairwiseDisjoint_image_cycleOrbit σ).subset
      (Finset.image_subset_iff.mpr fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hinv_orb : ∀ O ∈ C.image σ.cycleOrbit, ∀ i ∈ O, σ i ∈ O := fun O hO i hi =>
    invariant_of_mem_image_cycleOrbit σ
      (Finset.image_subset_iff.mpr (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)) hO) hi
  have hint_orb : ∀ O ∈ C.image σ.cycleOrbit,
      Integrable (cycleLikelihoodProd ρ σ O) (nullMeasure d n) := by
    intro O hO
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hO
    exact integrable_cycleLikelihood_null d n hρ σ x
  have heq : cycleLikelihoodProd (d := d) (n := n) ρ σ C =
      fun p => ∏ O ∈ C.image σ.cycleOrbit, cycleLikelihoodProd ρ σ O p := by
    ext p
    rw [cycleLikelihoodProd_apply]
    conv_lhs => rw [← biUnion_image_cycleOrbit_of_invariant σ C hinv]
    rw [Finset.prod_biUnion hdisj]
    rfl
  rw [heq]
  exact (integrable_and_integral_prod_disjoint_invariant_null d n ρ σ (C.image σ.cycleOrbit)
    hdisj hinv_orb hint_orb).1

/-- For any family `s` of pairwise disjoint `σ`-invariant subsets and `|ρ| < 1`, the cycle
likelihood products `cycleLikelihoodProd ρ σ C` (`C ∈ s`) are jointly integrable and their null
expectation factors as the product of their individual null expectations. -/
theorem integral_prod_disjoint_cycleOrbits_null (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) (s : Finset (Finset (Fin n)))
    (hdisj : (s : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hinv : ∀ C ∈ s, ∀ i ∈ C, σ i ∈ C) :
    Integrable (fun p => ∏ C ∈ s, cycleLikelihoodProd ρ σ C p) (nullMeasure d n) ∧
      ∫ p, (∏ C ∈ s, cycleLikelihoodProd ρ σ C p) ∂(nullMeasure d n) =
        ∏ C ∈ s, ∫ p, cycleLikelihoodProd ρ σ C p ∂(nullMeasure d n) :=
  integrable_and_integral_prod_disjoint_invariant_null d n ρ σ s hdisj hinv
    (fun C hC => integrable_cycleLikelihoodProd_null d n hρ σ C (hinv C hC))

/-- Expectation factorization equation for `cycleLikelihoodProd` over pairwise disjoint
`σ`-invariant subsets under `nullMeasure d n`. -/
theorem integral_prod_disjoint_cycleOrbits_null_eq (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) (s : Finset (Finset (Fin n)))
    (hdisj : (s : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hinv : ∀ C ∈ s, ∀ i ∈ C, σ i ∈ C) :
    ∫ p, (∏ C ∈ s, cycleLikelihoodProd ρ σ C p) ∂(nullMeasure d n) =
      ∏ C ∈ s, ∫ p, cycleLikelihoodProd ρ σ C p ∂(nullMeasure d n) :=
  (integral_prod_disjoint_cycleOrbits_null d n hρ σ s hdisj hinv).2

/-- Factorization of the null expectation across all cycle orbits of `σ`. -/
theorem integral_prod_image_cycleOrbit_null (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) :
    ∫ p, (∏ C ∈ Finset.univ.image σ.cycleOrbit, cycleLikelihoodProd ρ σ C p)
        ∂(nullMeasure d n) =
      ∏ C ∈ Finset.univ.image σ.cycleOrbit,
        ∫ p, cycleLikelihoodProd ρ σ C p ∂(nullMeasure d n) :=
  integral_prod_disjoint_cycleOrbits_null_eq d n hρ σ (Finset.univ.image σ.cycleOrbit)
    (pairwiseDisjoint_image_cycleOrbit σ)
    (fun _ hC _ hi => invariant_of_mem_image_cycleOrbit σ hC hi)

/-- Exact null expectation of `L_σ * L_1` expressed as a product over the cycle orbits of `σ`. -/
theorem integral_likelihoodRatio_mul_id_null (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) :
    ∫ p, likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ 1 p ∂(nullMeasure d n) =
      ∏ C ∈ Finset.univ.image σ.cycleOrbit, (1 - ρ ^ (2 * C.card)) ^ (-(d : ℝ)) := by
  simp_rw [likelihoodRatio_mul_id_eq_prod_orbits d n ρ σ]
  rw [integral_prod_image_cycleOrbit_null d n hρ σ]
  refine Finset.prod_congr rfl fun C hC => ?_
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
  rw [integral_cycleLikelihood_null_eq d n hρ σ x, Equiv.Perm.card_cycleOrbit]

/-- Unconditional second-moment upper bound `\mathbb{E}_0[L_\sigma L_1] \le (1 - \rho^2)^{-dn}`. -/
theorem integral_likelihoodRatio_mul_id_null_le (d n : ℕ) {ρ : ℝ} (hρ : |ρ| < 1)
    (σ : Equiv.Perm (Fin n)) :
    ∫ p, likelihoodRatio d n ρ σ p * likelihoodRatio d n ρ 1 p ∂(nullMeasure d n) ≤
      (1 - ρ ^ 2) ^ (-((d * n : ℕ) : ℝ)) := by
  rw [integral_likelihoodRatio_mul_id_null d n hρ σ]
  have h1m2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.1 hρ]
  have hle : ∀ C ∈ Finset.univ.image σ.cycleOrbit,
      (1 - ρ ^ (2 * C.card)) ^ (-(d : ℝ)) ≤ (1 - ρ ^ 2) ^ (-((d * C.card : ℕ) : ℝ)) := by
    intro C hC
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
    rw [Equiv.Perm.card_cycleOrbit]
    have hm0 : σ.cycleLength x ≠ 0 := (σ.cycleLength_pos x).ne'
    have hpow_le : (1 - ρ ^ 2) ^ (σ.cycleLength x) ≤ 1 - ρ ^ (2 * σ.cycleLength x) := by
      have h1 : (1 - ρ ^ 2) ^ (σ.cycleLength x) ≤ 1 - ρ ^ 2 :=
        pow_le_of_le_one h1m2.le (by linarith [sq_nonneg ρ]) hm0
      have h2 : ρ ^ (2 * σ.cycleLength x) ≤ ρ ^ 2 := by
        rw [pow_mul]
        exact pow_le_of_le_one (sq_nonneg ρ) (by nlinarith [abs_lt.1 hρ]) hm0
      linarith
    have hpow_pos : 0 < (1 - ρ ^ 2) ^ (σ.cycleLength x) := pow_pos h1m2 _
    have hrpow :
        ((1 - ρ ^ 2) ^ (σ.cycleLength x)) ^ (-(d : ℝ)) =
          (1 - ρ ^ 2) ^ (-((d * σ.cycleLength x : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h1m2.le]
      congr 1
      push_cast
      ring
    rw [← hrpow]
    exact Real.rpow_le_rpow_of_nonpos hpow_pos hpow_le (by simp)
  have hprod_le :
      (∏ C ∈ Finset.univ.image σ.cycleOrbit, (1 - ρ ^ (2 * C.card)) ^ (-(d : ℝ))) ≤
        ∏ C ∈ Finset.univ.image σ.cycleOrbit, (1 - ρ ^ 2) ^ (-((d * C.card : ℕ) : ℝ)) := by
    refine Finset.prod_le_prod₀ (fun C hC => Real.rpow_nonneg ?_ _) fun C hC => hle C hC
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hC
    have hpow : ρ ^ (2 * (σ.cycleOrbit x).card) ≤ 1 := by
      rw [pow_mul]
      exact pow_le_one₀ (sq_nonneg ρ) (by nlinarith [abs_lt.1 hρ])
    linarith
  refine hprod_le.trans_eq ?_
  have hsum_card : ∑ C ∈ Finset.univ.image σ.cycleOrbit, C.card = n := by
    have h := Finset.card_biUnion (pairwiseDisjoint_image_cycleOrbit σ)
    simp only [id_eq] at h
    rw [biUnion_image_cycleOrbit, Finset.card_univ, Fintype.card_fin] at h
    exact h.symm
  have hprod_eq :
      (∏ C ∈ Finset.univ.image σ.cycleOrbit, (1 - ρ ^ 2) ^ (-((d * C.card : ℕ) : ℝ))) =
        ∏ C ∈ Finset.univ.image σ.cycleOrbit, ((1 - ρ ^ 2) ^ (-(d : ℝ))) ^ C.card := by
    refine Finset.prod_congr rfl fun C _ => ?_
    rw [← Real.rpow_natCast ((1 - ρ ^ 2) ^ (-(d : ℝ))) C.card, ← Real.rpow_mul h1m2.le]
    congr 1
    push_cast
    ring
  rw [hprod_eq, Finset.prod_pow_eq_pow_sum, hsum_card,
    ← Real.rpow_natCast ((1 - ρ ^ 2) ^ (-(d : ℝ))) n, ← Real.rpow_mul h1m2.le]
  congr 1
  push_cast
  ring

end CycleExpectation

/-! ### 3. Combinatorial Fixed-Point and Rencontre Probability Bounds -/

section CombinatorialBounds

private lemma pow_le_factorial_mul_exp_pow (k : ℕ) :
    (k : ℝ) ^ k ≤ (Nat.factorial k : ℝ) * Real.exp 1 ^ k := by
  have hsum : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤
      ∑ j ∈ Finset.range (k + 1), (k : ℝ) ^ j / (Nat.factorial j : ℝ) :=
    Finset.single_le_sum (f := fun j : ℕ => (k : ℝ) ^ j / (Nat.factorial j : ℝ))
      (fun j _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hexp : ∑ j ∈ Finset.range (k + 1), (k : ℝ) ^ j / (Nat.factorial j : ℝ) ≤
      Real.exp (k : ℝ) :=
    Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
  have hk_exp : Real.exp (k : ℝ) = Real.exp 1 ^ k := by rw [← Real.exp_nat_mul, mul_one]
  have hle := hsum.trans (hexp.trans_eq hk_exp)
  have hfac_pos : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
  exact ((div_le_iff₀ hfac_pos).mp hle).trans_eq (mul_comm _ _)

/-- Standard binomial upper bound `\binom{n}{k} \le (e n / k)^k` for `1 \le k`. -/
theorem choose_le_exp_div_pow {k n : ℕ} (hk : 1 ≤ k) :
    (Nat.choose n k : ℝ) ≤ (Real.exp 1 * n / k) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hfac_pos : (0 : ℝ) < Nat.factorial k := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hdesc_le : (Nat.descFactorial n k : ℝ) ≤ (n : ℝ) ^ k := by
    exact_mod_cast Nat.descFactorial_le_pow n k
  have hchoose_eq : (Nat.choose n k : ℝ) = (Nat.descFactorial n k : ℝ) / (Nat.factorial k : ℝ) := by
    rw [eq_div_iff hfac_pos.ne', mul_comm]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n k).symm
  have hden_pos : (0 : ℝ) < (k : ℝ) ^ k / Real.exp 1 ^ k := by positivity
  have hfac_ge : (k : ℝ) ^ k / Real.exp 1 ^ k ≤ (Nat.factorial k : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (pow_le_factorial_mul_exp_pow k)
  rw [hchoose_eq]
  calc
    (Nat.descFactorial n k : ℝ) / (Nat.factorial k : ℝ)
      ≤ (n : ℝ) ^ k / (Nat.factorial k : ℝ) :=
          div_le_div_of_nonneg_right hdesc_le hfac_pos.le
    _ ≤ (n : ℝ) ^ k / ((k : ℝ) ^ k / Real.exp 1 ^ k) :=
          div_le_div_of_nonneg_left (by positivity) hden_pos hfac_ge
    _ = (Real.exp 1 * n / k) ^ k := by
          rw [div_div_eq_mul_div, mul_comm ((n : ℝ) ^ k), ← mul_pow, div_pow]

/-- Reciprocal factorial bound `1 / k! \le (e / k)^k` for `1 \le k`. -/
theorem inv_factorial_le_exp_div_pow {k : ℕ} (hk : 1 ≤ k) :
    1 / (Nat.factorial k : ℝ) ≤ (Real.exp 1 / k) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hden_pos : (0 : ℝ) < (k : ℝ) ^ k / Real.exp 1 ^ k := by positivity
  have hfac_ge : (k : ℝ) ^ k / Real.exp 1 ^ k ≤ (Nat.factorial k : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (pow_le_factorial_mul_exp_pow k)
  calc
    1 / (Nat.factorial k : ℝ)
      ≤ 1 / ((k : ℝ) ^ k / Real.exp 1 ^ k) :=
          div_le_div_of_nonneg_left zero_le_one hden_pos hfac_ge
    _ = (Real.exp 1 / k) ^ k := by rw [one_div_div, div_pow]

/-- Under the uniform permutation measure on `Fin n`, for `k \le n`, the probability that a
permutation has `k` fixed points is at most `1 / k!`. -/
theorem uniformPerm_fixedPointCount_le {n k : ℕ} (hkn : k ≤ n) :
    (Equiv.Perm.uniformMeasure (Fin n)).real {σ | σ.fixedPointCount = k} ≤
      1 / (Nat.factorial k : ℝ) := by
  classical
  rw [Equiv.Perm.uniformMeasure_real_setOf]
  have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ.fixedPointCount = k) =
      Equiv.Perm.rencontres (Fin n) k := by rw [Equiv.Perm.rencontres_def]
  rw [hfilt, Equiv.Perm.card_rencontres_eq_choose_mul_numDerangements]
  simp only [Fintype.card_fin]
  have hder_le : numDerangements (n - k) ≤ (n - k).factorial := by
    rw [← Equiv.Perm.card_toFinset_derangements_fin]
    exact (Finset.card_le_univ _).trans_eq (by simp [Fintype.card_perm])
  have hnum_le : ((n.choose k * numDerangements (n - k) : ℕ) : ℝ) ≤
      ((n.choose k * (n - k).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left (n.choose k) hder_le
  have hnfac_pos : (0 : ℝ) < n.factorial := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hkfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hchoose_eq : ((n.choose k * (n - k).factorial : ℕ) : ℝ) / (n.factorial : ℝ) =
      1 / (k.factorial : ℝ) := by
    have hnat : n.choose k * (n - k).factorial * k.factorial = n.factorial := by
      rw [mul_right_comm]
      exact Nat.choose_mul_factorial_mul_factorial hkn
    have hreal : ((n.choose k * (n - k).factorial : ℕ) : ℝ) * (k.factorial : ℝ) =
        (n.factorial : ℝ) := by exact_mod_cast hnat
    rw [div_eq_div_iff hnfac_pos.ne' hkfac_pos.ne', one_mul, hreal]
  calc
    ((n.choose k * numDerangements (n - k) : ℕ) : ℝ) / (n.factorial : ℝ)
      ≤ ((n.choose k * (n - k).factorial : ℕ) : ℝ) / (n.factorial : ℝ) :=
          div_le_div_of_nonneg_right hnum_le hnfac_pos.le
    _ = 1 / (k.factorial : ℝ) := hchoose_eq

/-- Under the uniform permutation measure on `Fin n`, for `1 \le k \le n`, the probability that a
permutation has `k` fixed points is at most `(e / k)^k`. -/
theorem uniformPerm_fixedPointCount_le_exp_div_pow {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    (Equiv.Perm.uniformMeasure (Fin n)).real {σ | σ.fixedPointCount = k} ≤
      (Real.exp 1 / k) ^ k :=
  (uniformPerm_fixedPointCount_le hkn).trans (inv_factorial_le_exp_div_pow hk)

end CombinatorialBounds

end Papers.arxiv_2206_12011

end
