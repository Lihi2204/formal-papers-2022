module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph S. Alameda, Caroline Bang, Zachary
   Brennan, David P. Herzog, Jürgen Kritschgau, Elizabeth Sprangel, "Cutoff in the
   Bernoulli-Laplace model with $O(n)$ swaps", arXiv:2203.08647,
   https://arxiv.org/abs/2203.08647. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2203_08647.Defs

import Papers.arxiv_2203_08647.EigenAsymptotics
import TauCeti.Data.Finset.Powerset

/-!
# Coupling, Path Coupling, and Finite-Horizon Path Measures

Formalizes Coupling 1, Proposition 2.1, and finite-horizon Markov path spaces and
coordinate filtrations of `mixing_penultimate.tex`
(`arXiv:2203.08647`):

* `blLeftRedSet`, `blRightRedSet`, `blSingleStep`, `blCoupledStep`, `blCoupledMatrix`: coupled
  $(n, k)$-Bernoulli–Laplace kernel on
  `Fin (n + 1) × Fin (n + 1)`, with both marginals equal to `blMatrix n k`.
* `blCoupledStep_dist_le`, `blCoupledMatrix_expected_dist`,
  `blCoupledMatrix_pow_expected_dist_le`, `blCoupledMatrix_pow_prob_dist_gt_le`,
  `blCoupled_prob_tauCouple_gt_le` (`Proposition 2.1`, ,
  ): path-coupling distance contraction and tail bound for
  $\tau_{\mathrm{couple}}(r)$.
* `blPathWeight`, `blPathPMF`, `blPathMeasure`, `blTruncPath`, `blPathFiltration`, `blFirstHit`,
  `blTauCouple`: finite-horizon path law, coordinate filtration, and first-hitting times.

## Source correspondence

`mixing_penultimate.tex` (`arXiv:2203.08647`):
* Section 2.2 (`Coupling 1`, , , `lines 259–341`).
* Section 2.2 (`Proposition 2.1`, , , `lines 355–364`).
-/

@[expose] public section

open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology
open Filter Finset MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2203_08647

/-! ### 1. Coupling 1 and Marginal Projections -/

/-- Left red-ball index set `{i : Fin n | (i : ℕ) < x}`. -/
def blLeftRedSet (n : ℕ) (x : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter (fun i : Fin n ↦ (i : ℕ) < (x : ℕ))

/-- Right red-ball index set `{j : Fin n | (j : ℕ) < n - x}`. -/
def blRightRedSet (n : ℕ) (x : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < n - (x : ℕ))

private lemma card_fin_filter_Ico (n a b : ℕ) (hb : b ≤ n) :
    #(Finset.univ.filter (fun i : Fin n ↦ a ≤ (i : ℕ) ∧ (i : ℕ) < b)) = b - a := by
  rw [Finset.card_filter, Fin.sum_univ_eq_sum_range (fun i ↦ if a ≤ i ∧ i < b then 1 else 0) n,
    ← Finset.card_filter,
    show (Finset.range n).filter (fun i ↦ a ≤ i ∧ i < b) = Finset.Ico a b by
      ext i; simp; omega,
    Nat.card_Ico]

private lemma card_blLeftRedSet (n : ℕ) (x : Fin (n + 1)) : #(blLeftRedSet n x) = (x : ℕ) := by
  simpa [blLeftRedSet] using card_fin_filter_Ico n 0 x (Nat.lt_succ_iff.mp x.2)

private lemma card_blRightRedSet (n : ℕ) (x : Fin (n + 1)) :
    #(blRightRedSet n x) = n - (x : ℕ) := by
  simpa [blRightRedSet] using card_fin_filter_Ico n 0 (n - x) (Nat.sub_le n x)

/-- Single-urn red count after swapping `AB.1` (left) and `AB.2` (right). -/
def blSingleStep (n : ℕ) (x : Fin (n + 1)) (AB : Finset (Fin n) × Finset (Fin n)) :
    Fin (n + 1) :=
  ⟨(x : ℕ) - #(AB.1 ∩ blLeftRedSet n x) + #(AB.2 ∩ blRightRedSet n x), by
    have hi : #(AB.1 ∩ blLeftRedSet n x) ≤ (x : ℕ) :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_blLeftRedSet n x)
    have hj : #(AB.2 ∩ blRightRedSet n x) ≤ n - (x : ℕ) :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_blRightRedSet n x)
    omega⟩

/-- One coupled transition on `Fin (n + 1) × Fin (n + 1)`: label left red balls
`{i : Fin n | (i : ℕ) < x}` and right red balls `{j : Fin n | (j : ℕ) < n - x}`, then swap the
subsets `AB.1` and `AB.2`. -/
def blCoupledStep (n _k : ℕ) (xy : Fin (n + 1) × Fin (n + 1))
    (AB : Finset (Fin n) × Finset (Fin n)) : Fin (n + 1) × Fin (n + 1) :=
  (blSingleStep n xy.1 AB, blSingleStep n xy.2 AB)

/-- One-step transition matrix of the coupled $(n, k)$-Bernoulli–Laplace chain, averaging uniformly
over `k`-subsets `(A, B)` when `k ≤ n` and defaulting to `1` when `n < k`. -/
noncomputable def blCoupledMatrix (n k : ℕ) :
    Matrix (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1) × Fin (n + 1)) ℝ :=
  if k ≤ n then Matrix.of fun xy zw ↦
    (#(((Finset.univ.powersetCard k) ×ˢ (Finset.univ.powersetCard k)).filter
      (fun AB ↦ blCoupledStep n k xy AB = zw)) : ℝ) / ((n.choose k : ℝ) ^ 2)
  else 1

private lemma blCoupledMatrix_of_le {n k : ℕ} (hk : k ≤ n) (xy zw : Fin (n + 1) × Fin (n + 1)) :
    blCoupledMatrix n k xy zw =
      (#(((Finset.univ.powersetCard k) ×ˢ (Finset.univ.powersetCard k)).filter
        (fun AB ↦ blCoupledStep n k xy AB = zw)) : ℝ) / ((n.choose k : ℝ) ^ 2) := by
  simp [blCoupledMatrix, hk]

private lemma sum_blCoupledMatrix_mul {n k : ℕ} (hk : k ≤ n) (xy : Fin (n + 1) × Fin (n + 1))
    (g : Fin (n + 1) × Fin (n + 1) → ℝ) :
    ∑ zw : Fin (n + 1) × Fin (n + 1), blCoupledMatrix n k xy zw * g zw =
      (∑ AB ∈ (Finset.univ.powersetCard k) ×ˢ (Finset.univ.powersetCard k),
        g (blCoupledStep n k xy AB)) / ((n.choose k : ℝ) ^ 2) := by
  classical
  simp only [blCoupledMatrix_of_le hk, div_mul_eq_mul_div, ← Finset.sum_div]; congr 1
  simp_rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul, Nat.cast_ite, Nat.cast_one,
    Nat.cast_zero]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun AB _ ↦ ?_
  rw [Finset.sum_eq_single (blCoupledStep n k xy AB)]
  · simp
  · intro zw _ hne; simp [Ne.symm hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Symmetry of `blCoupledMatrix` under swapping the two coordinates. -/
theorem blCoupledMatrix_swap (n k : ℕ) (x₀ y₀ x₁ y₁ : Fin (n + 1)) :
    blCoupledMatrix n k (x₀, y₀) (x₁, y₁) = blCoupledMatrix n k (y₀, x₀) (y₁, x₁) := by
  classical
  by_cases hk : k ≤ n
  · simp only [blCoupledMatrix_of_le hk]; congr 1
    rw [Finset.card_filter, Finset.card_filter, Nat.cast_inj]
    refine Finset.sum_congr rfl fun AB _ ↦ ?_
    by_cases h : blCoupledStep n k (x₀, y₀) AB = (x₁, y₁) <;>
      simp_all [blCoupledStep, Prod.mk.injEq, and_comm]
  · simp only [blCoupledMatrix, hk, ↓reduceIte, Matrix.one_apply, Prod.mk.injEq]
    by_cases h : x₀ = x₁ ∧ y₀ = y₁ <;> simp_all [and_comm]

/-- `blCoupledMatrix n k` is row-stochastic. -/
theorem isStochasticMatrix_blCoupledMatrix (n k : ℕ) :
    IsStochasticMatrix (blCoupledMatrix n k) := by
  by_cases hk : k ≤ n
  · refine (isStochasticMatrix_iff _).mpr ⟨fun xy zw ↦ by rw [blCoupledMatrix_of_le hk]; positivity,
      fun xy ↦ ?_⟩
    have h := sum_blCoupledMatrix_mul hk xy (fun _ ↦ (1 : ℝ))
    simp only [mul_one, Finset.sum_const, Finset.card_product, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← sq, Nat.cast_pow] at h
    rw [h]; exact div_self (pow_ne_zero 2
      (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hk) : ((n.choose k : ℕ) : ℝ) ≠ 0))
  · simp only [blCoupledMatrix, hk, ↓reduceIte]; exact isStochasticMatrix_one

private lemma sum_powersetCard_card_inter {n k m : ℕ} (s : Finset (Fin n)) (hm : #s = m)
    (f : ℕ → ℝ) :
    ∑ A ∈ Finset.univ.powersetCard k, f #(A ∩ s) =
      ∑ i ∈ Finset.range (k + 1), ((m.choose i * (n - m).choose (k - i) : ℕ) : ℝ) * f i := by
  classical
  have hsd : #(Finset.univ \ s) = n - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin, hm]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun A : Finset (Fin n) ↦ #(A ∩ s))
    (t := Finset.range (k + 1)) (fun A hA ↦ Finset.mem_range_succ_iff.mpr
      ((Finset.card_le_card Finset.inter_subset_left).trans_eq
        (Finset.mem_powersetCard.mp hA).2))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_congr rfl (fun A hA ↦ by rw [(Finset.mem_filter.mp hA).2]), Finset.sum_const,
    nsmul_eq_mul, Finset.card_filter_powersetCard_card_inter Finset.univ s
      (Finset.mem_range_succ_iff.mp hi), Finset.univ_inter, hm, hsd]

/-- First marginal projection of `blCoupledMatrix` equals `blMatrix`. -/
theorem blCoupledMatrix_marginal_fst (n k : ℕ) (x₀ y₀ x₁ : Fin (n + 1)) :
    ∑ y₁ : Fin (n + 1), blCoupledMatrix n k (x₀, y₀) (x₁, y₁) = blMatrix n k x₀ x₁ := by
  classical
  by_cases hk : k ≤ n
  · have hx₀ : (x₀ : ℕ) ≤ n := Nat.lt_succ_iff.mp x₀.2
    have hsum : ∑ y₁ : Fin (n + 1), blCoupledMatrix n k (x₀, y₀) (x₁, y₁) =
        ∑ zw : Fin (n + 1) × Fin (n + 1),
          blCoupledMatrix n k (x₀, y₀) zw * (if zw.1 = x₁ then (1 : ℝ) else 0) := by
      rw [Fintype.sum_prod_type]; simp_rw [mul_boole]; rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum, sum_blCoupledMatrix_mul hk, Finset.sum_product, blMatrix_apply, blStepProb_of_le hk]
    have heq (A B : Finset (Fin n)) : (blCoupledStep n k (x₀, y₀) (A, B)).1 = x₁ ↔
        (x₀ : ℕ) + #(B ∩ blRightRedSet n x₀) = (x₁ : ℕ) + #(A ∩ blLeftRedSet n x₀) := by
      have : #(A ∩ blLeftRedSet n x₀) ≤ (x₀ : ℕ) :=
        (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_blLeftRedSet n x₀)
      simp only [blCoupledStep, blSingleStep, Fin.ext_iff]; omega
    simp_rw [heq]
    have hB (A : Finset (Fin n)) := sum_powersetCard_card_inter (k := k) (blRightRedSet n x₀)
      (card_blRightRedSet n x₀)
      (fun j ↦ if (x₀ : ℕ) + j = (x₁ : ℕ) + #(A ∩ blLeftRedSet n x₀) then (1 : ℝ) else 0)
    simp_rw [hB, Nat.sub_sub_self hx₀]; rw [Finset.sum_comm]
    have hA (j : ℕ) := sum_powersetCard_card_inter (k := k) (blLeftRedSet n x₀)
      (card_blLeftRedSet n x₀) (fun i ↦ if (x₀ : ℕ) + j = (x₁ : ℕ) + i then (1 : ℝ) else 0)
    simp_rw [← Finset.mul_sum, hA, Finset.mul_sum]; rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_; rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hypergeometricWeight_of_le (Finset.mem_range_succ_iff.mp hi),
      hypergeometricWeight_of_le (Finset.mem_range_succ_iff.mp hj), Nat.sub_sub_self hx₀,
      ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_mul]
    simp only [ENNReal.toReal_natCast, Nat.cast_mul]; split_ifs <;> [ring; simp]
  · rw [blMatrix_apply, blStepProb_def]
    simp only [blCoupledMatrix, hk, ↓reduceIte, Matrix.one_apply]
    by_cases hx : x₀ = x₁ <;> simp [hx]

/-- Second marginal projection of `blCoupledMatrix` equals `blMatrix`. -/
theorem blCoupledMatrix_marginal_snd (n k : ℕ) (x₀ y₀ y₁ : Fin (n + 1)) :
    ∑ x₁ : Fin (n + 1), blCoupledMatrix n k (x₀, y₀) (x₁, y₁) = blMatrix n k y₀ y₁ := by
  simp_rw [blCoupledMatrix_swap n k x₀ y₀ _ y₁]; exact blCoupledMatrix_marginal_fst n k y₀ x₀ y₁

private lemma blCoupledMatrix_pow_swap (n k t : ℕ) (x₀ y₀ x_t y_t : Fin (n + 1)) :
    (blCoupledMatrix n k ^ t) (x₀, y₀) (x_t, y_t) =
      (blCoupledMatrix n k ^ t) (y₀, x₀) (y_t, x_t) := by
  induction t generalizing x₀ y₀ with
  | zero => simp only [pow_zero, Matrix.one_apply, Prod.mk.injEq, and_comm]
  | succ t ih =>
    rw [pow_succ']; simp only [Matrix.mul_apply, Fintype.sum_prod_type]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    rw [blCoupledMatrix_swap, ih a b]

/-- `t`-step first marginal projection of `blCoupledMatrix ^ t` equals `blMatrix ^ t`. -/
theorem blCoupledMatrix_pow_marginal_fst (n k t : ℕ) (x₀ y₀ x_t : Fin (n + 1)) :
    ∑ y_t : Fin (n + 1), (blCoupledMatrix n k ^ t) (x₀, y₀) (x_t, y_t) =
      (blMatrix n k ^ t) x₀ x_t := by
  induction t generalizing x₀ y₀ with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Prod.mk.injEq]; by_cases hx : x₀ = x_t <;> simp [hx]
  | succ t ih =>
    rw [pow_succ', pow_succ']; simp only [Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ih a _, ← Finset.sum_mul,
      blCoupledMatrix_marginal_fst]

/-- `t`-step second marginal projection of `blCoupledMatrix ^ t` equals `blMatrix ^ t`. -/
theorem blCoupledMatrix_pow_marginal_snd (n k t : ℕ) (x₀ y₀ y_t : Fin (n + 1)) :
    ∑ x_t : Fin (n + 1), (blCoupledMatrix n k ^ t) (x₀, y₀) (x_t, y_t) =
      (blMatrix n k ^ t) y₀ y_t := by
  simp_rw [blCoupledMatrix_pow_swap n k t x₀ y₀ _ y_t]
  exact blCoupledMatrix_pow_marginal_fst n k t y₀ x₀ y_t

/-! ### 2. Distance Monotonicity and Path Coupling -/

private lemma blSingleStep_sub_le_of_le {n : ℕ} {x y : Fin (n + 1)} (hxy : (x : ℕ) ≤ (y : ℕ))
    (AB : Finset (Fin n) × Finset (Fin n)) :
    |((blSingleStep n x AB : ℕ) : ℤ) - ((blSingleStep n y AB : ℕ) : ℤ)| ≤ (y : ℤ) - (x : ℤ) := by
  have hy : (y : ℕ) ≤ n := Nat.lt_succ_iff.mp y.2
  have hx_le : #(AB.1 ∩ blLeftRedSet n x) ≤ (x : ℕ) :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_blLeftRedSet n x)
  have hy_le : #(AB.1 ∩ blLeftRedSet n y) ≤ (y : ℕ) :=
    (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_blLeftRedSet n y)
  have hsubL : AB.1 ∩ blLeftRedSet n x ⊆ AB.1 ∩ blLeftRedSet n y :=
    Finset.inter_subset_inter_left fun i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hi).2; omega⟩
  have hsubR : AB.2 ∩ blRightRedSet n y ⊆ AB.2 ∩ blRightRedSet n x :=
    Finset.inter_subset_inter_left fun j hj ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by have := (Finset.mem_filter.mp hj).2; omega⟩
  have hi_le := Finset.card_le_card hsubL; have hj_le := Finset.card_le_card hsubR
  have hi_diff : #(AB.1 ∩ blLeftRedSet n y) - #(AB.1 ∩ blLeftRedSet n x) ≤ (y : ℕ) - (x : ℕ) := by
    rw [← Finset.card_sdiff_of_subset hsubL]
    refine (Finset.card_le_card fun i hi ↦ ?_).trans_eq (card_fin_filter_Ico n x y hy)
    simp only [Finset.mem_sdiff, Finset.mem_inter, blLeftRedSet, Finset.mem_filter,
      Finset.mem_univ, true_and, not_and, not_lt] at hi ⊢; exact ⟨hi.2 hi.1.1, hi.1.2⟩
  have hj_diff : #(AB.2 ∩ blRightRedSet n x) - #(AB.2 ∩ blRightRedSet n y) ≤ (y : ℕ) - (x : ℕ) := by
    rw [← Finset.card_sdiff_of_subset hsubR]; refine (Finset.card_le_card fun j hj ↦ ?_).trans_eq
      ((card_fin_filter_Ico n (n - y) (n - x) (Nat.sub_le n x)).trans (by omega))
    simp only [Finset.mem_sdiff, Finset.mem_inter, blRightRedSet, Finset.mem_filter,
      Finset.mem_univ, true_and, not_and, not_lt] at hj ⊢; exact ⟨hj.2 hj.1.1, hj.1.2⟩
  simp only [blSingleStep, Nat.cast_add, Nat.cast_sub hx_le, Nat.cast_sub hy_le]
  rw [abs_le]; constructor <;> omega

/-- The coupled transition never increases the distance `|X_t - Y_t|` in one step. -/
theorem blCoupledStep_dist_le (n k : ℕ) (xy : Fin (n + 1) × Fin (n + 1))
    (AB : Finset (Fin n) × Finset (Fin n)) :
    |((blCoupledStep n k xy AB).1 : ℤ) - ((blCoupledStep n k xy AB).2 : ℤ)| ≤
      |(xy.1 : ℤ) - (xy.2 : ℤ)| := by
  simp only [blCoupledStep]; rcases le_total (xy.1 : ℕ) (xy.2 : ℕ) with hxy | hyx
  · exact (blSingleStep_sub_le_of_le hxy AB).trans_eq
      (by rw [abs_sub_comm, abs_of_nonneg (by omega)])
  · rw [abs_sub_comm]
    exact (blSingleStep_sub_le_of_le hyx AB).trans_eq (abs_of_nonneg (by omega)).symm

/-- Under `blCoupledMatrix ^ t`, transitions increasing the distance have probability `0`. -/
theorem blCoupledMatrix_pow_dist_eq_zero_of_gt (n k t : ℕ)
    {x₀ y₀ x_t y_t : Fin (n + 1)} (hgt : |(x₀ : ℤ) - (y₀ : ℤ)| < |(x_t : ℤ) - (y_t : ℤ)|) :
    (blCoupledMatrix n k ^ t) (x₀, y₀) (x_t, y_t) = 0 := by
  induction t generalizing x_t y_t with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Prod.mk.injEq]; split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; omega
    · rfl
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun z _ ↦ ?_
    rcases lt_or_ge |(x₀ : ℤ) - (y₀ : ℤ)| |(z.1 : ℤ) - (z.2 : ℤ)| with h1 | h2
    · rw [ih h1, zero_mul]
    · have hstep : blCoupledMatrix n k z (x_t, y_t) = 0 := by
        by_cases hk : k ≤ n
        · rw [blCoupledMatrix_of_le hk, div_eq_zero_iff, Nat.cast_eq_zero, Finset.card_eq_zero]
          left; refine Finset.filter_eq_empty_iff.mpr fun AB _ heq ↦ ?_
          have hd := blCoupledStep_dist_le n k z AB; rw [heq] at hd; dsimp only at hd; omega
        · simp only [blCoupledMatrix, hk, ↓reduceIte, Matrix.one_apply]
          split_ifs with h
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; omega
          · rfl
      rw [hstep, mul_zero]

private lemma sum_powersetCard_mem_ite {n k : ℕ} (hk : k ≤ n) (u : Fin n) :
    ∑ A ∈ Finset.univ.powersetCard k, (if u ∈ A then (1 : ℝ) else 0) =
      (k : ℝ) / (n : ℝ) * ((n.choose k : ℕ) : ℝ) := by
  classical
  have h1 (A : Finset (Fin n)) :
      (if u ∈ A then (1 : ℝ) else 0) = if #(A ∩ {u}) = 1 then (1 : ℝ) else 0 := by
    by_cases hu : u ∈ A <;> simp [hu]
  simp_rw [h1]
  rw [sum_powersetCard_card_inter ({u} : Finset (Fin n)) (Finset.card_singleton u)
    (fun i ↦ if i = 1 then (1 : ℝ) else 0)]
  cases k with
  | zero => simp
  | succ k =>
    have hn1 : 1 ≤ n := by omega
    rw [Finset.sum_eq_single 1]
    · have hchN : n * (n - 1).choose k = (k + 1) * n.choose (k + 1) := by
        have h := Nat.add_one_mul_choose_eq (n := n - 1) (k := k)
        rw [Nat.sub_add_cancel hn1] at h; linarith
      have hchoose : (n : ℝ) * (((n - 1).choose k : ℕ) : ℝ) =
          ((k + 1 : ℕ) : ℝ) * ((n.choose (k + 1) : ℕ) : ℝ) := by exact_mod_cast hchN
      simp only [Nat.choose_self, Nat.add_sub_cancel, one_mul, ↓reduceIte, mul_one]
      rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.mpr (by omega)), mul_comm _ (n : ℝ),
        hchoose]
    · intro i _ hne; simp [hne]
    · intro hmem; exact absurd (Finset.mem_range.mpr (by omega)) hmem

private lemma card_inter_insert_of_notMem {α : Type*} [DecidableEq α] (A S : Finset α) {u : α}
    (hu : u ∉ S) : #(A ∩ insert u S) = #(A ∩ S) + if u ∈ A then 1 else 0 := by
  by_cases huA : u ∈ A
  · rw [Finset.inter_insert_of_mem huA,
      Finset.card_insert_of_notMem (fun h ↦ hu (Finset.mem_inter.mp h).2)]; simp [huA]
  · rw [Finset.inter_insert_of_notMem huA]; simp [huA]

private lemma blSingleStep_adj_expected {n k m : ℕ} (hk : k ≤ n) (hm : m < n) :
    (∑ AB ∈ (Finset.univ.powersetCard k) ×ˢ (Finset.univ.powersetCard k),
      ((|((blSingleStep n ⟨m + 1, by omega⟩ AB : ℕ) : ℤ) -
        ((blSingleStep n ⟨m, by omega⟩ AB : ℕ) : ℤ)| : ℤ) : ℝ)) /
      (((n.choose k : ℕ) : ℝ) ^ 2) = 1 - 2 * (k : ℝ) * ((n : ℝ) - k) / (n : ℝ) ^ 2 := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let u : Fin n := ⟨m, hm⟩; let v : Fin n := ⟨n - 1 - m, by omega⟩
  have hleft : blLeftRedSet n ⟨m + 1, by omega⟩ = insert u (blLeftRedSet n ⟨m, by omega⟩) := by
    ext i; simp only [blLeftRedSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.ext_iff, u]; omega
  have hu_not : u ∉ blLeftRedSet n ⟨m, by omega⟩ := by simp [blLeftRedSet, u]
  have hright : blRightRedSet n ⟨m, by omega⟩ = insert v (blRightRedSet n ⟨m + 1, by omega⟩) := by
    ext j; simp only [blRightRedSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Fin.ext_iff, v]; omega
  have hv_not : v ∉ blRightRedSet n ⟨m + 1, by omega⟩ := by
    simp only [blRightRedSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, v]; omega
  have hterm (AB : Finset (Fin n) × Finset (Fin n)) :
      ((|((blSingleStep n ⟨m + 1, by omega⟩ AB : ℕ) : ℤ) -
        ((blSingleStep n ⟨m, by omega⟩ AB : ℕ) : ℤ)| : ℤ) : ℝ) =
      1 - (if u ∈ AB.1 then (1 : ℝ) else 0) - (if v ∈ AB.2 then (1 : ℝ) else 0) +
        2 * (if u ∈ AB.1 then (1 : ℝ) else 0) * (if v ∈ AB.2 then (1 : ℝ) else 0) := by
    have hi_eq : #(AB.1 ∩ blLeftRedSet n ⟨m + 1, by omega⟩) =
        #(AB.1 ∩ blLeftRedSet n ⟨m, by omega⟩) + if u ∈ AB.1 then 1 else 0 :=
      (congrArg (fun S ↦ #(AB.1 ∩ S)) hleft).trans (card_inter_insert_of_notMem AB.1 _ hu_not)
    have hj_eq : #(AB.2 ∩ blRightRedSet n ⟨m, by omega⟩) =
        #(AB.2 ∩ blRightRedSet n ⟨m + 1, by omega⟩) + if v ∈ AB.2 then 1 else 0 :=
      (congrArg (fun S ↦ #(AB.2 ∩ S)) hright).trans (card_inter_insert_of_notMem AB.2 _ hv_not)
    have hi0 : #(AB.1 ∩ blLeftRedSet n ⟨m, by omega⟩) ≤ m :=
      (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_blLeftRedSet n ⟨m, by omega⟩)
    have hi1' : #(AB.1 ∩ blLeftRedSet n ⟨m, by omega⟩) + (if u ∈ AB.1 then 1 else 0) ≤ m + 1 :=
      (hi_eq.symm.trans_le ((Finset.card_le_card Finset.inter_subset_right).trans_eq
        (card_blLeftRedSet n ⟨m + 1, by omega⟩)))
    have hdiffZ : ((blSingleStep n ⟨m + 1, by omega⟩ AB : ℕ) : ℤ) -
        ((blSingleStep n ⟨m, by omega⟩ AB : ℕ) : ℤ) =
        1 - (if u ∈ AB.1 then (1 : ℤ) else 0) - (if v ∈ AB.2 then (1 : ℤ) else 0) := by
      simp only [blSingleStep, hi_eq, hj_eq, Fin.val_mk]; zify [hi0, hi1']; omega
    rw [Int.cast_abs, hdiffZ]
    by_cases hu : u ∈ AB.1 <;> by_cases hv : v ∈ AB.2 <;> simp [hu, hv]; norm_num
  have hcardK : (#(Finset.univ.powersetCard k : Finset (Finset (Fin n))) : ℝ) =
      ((n.choose k : ℕ) : ℝ) := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let PK := (Finset.univ : Finset (Fin n)).powersetCard k
  have hs1 : ∑ _AB ∈ PK ×ˢ PK, (1 : ℝ) = ((n.choose k : ℕ) : ℝ) ^ 2 := by
    rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, hcardK, ← sq]; ring
  have hsu : ∑ AB ∈ PK ×ˢ PK, (if u ∈ AB.1 then (1 : ℝ) else 0) =
      (k : ℝ) / (n : ℝ) * ((n.choose k : ℕ) : ℝ) ^ 2 := by
    rw [Finset.sum_product,
      Finset.sum_congr rfl fun x _ ↦ Finset.sum_const (if u ∈ x then (1 : ℝ) else 0)]
    dsimp [PK]
    simp only [nsmul_eq_mul, hcardK, ← Finset.mul_sum, sum_powersetCard_mem_ite hk u]; ring
  have hsv : ∑ AB ∈ PK ×ˢ PK, (if v ∈ AB.2 then (1 : ℝ) else 0) =
      (k : ℝ) / (n : ℝ) * ((n.choose k : ℕ) : ℝ) ^ 2 := by
    rw [Finset.sum_product]; dsimp [PK]
    simp only [sum_powersetCard_mem_ite hk v, Finset.sum_const, nsmul_eq_mul, hcardK]; ring
  have hsuv : ∑ AB ∈ PK ×ˢ PK,
      2 * (if u ∈ AB.1 then (1 : ℝ) else 0) * (if v ∈ AB.2 then (1 : ℝ) else 0) =
      2 * ((k : ℝ) / (n : ℝ)) ^ 2 * ((n.choose k : ℕ) : ℝ) ^ 2 := by
    rw [Finset.sum_product]; simp only [mul_assoc, ← Finset.mul_sum]
    rw [(Finset.sum_mul_sum PK PK (fun A ↦ if u ∈ A then (1 : ℝ) else 0)
      (fun B ↦ if v ∈ B then (1 : ℝ) else 0)).symm]
    dsimp [PK]; rw [sum_powersetCard_mem_ite hk u, sum_powersetCard_mem_ite hk v]; ring
  have hchk1 : ((n.choose k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hk)
  change (∑ AB ∈ PK ×ˢ PK, _) / _ = _
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs1, hsu, hsv, hsuv]
  field_simp [hn0, hchk1]; ring

private lemma blMatrix_row_sum_val {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) (z : Fin (n + 1)) :
    ∑ w : Fin (n + 1), blMatrix n k z w * (w : ℝ) =
      (n : ℝ) / 2 * (1 - blEigen1 n k * blEigen1 n z) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show ∑ w : Fin (n + 1), blMatrix n k z w * (w : ℝ) =
      ∑ w : Fin (n + 1), ((n : ℝ) / 2 * blStepProb n k z w -
        (n : ℝ) / 2 * (blStepProb n k z w * blEigen1 n w)) from
      Finset.sum_congr rfl fun w _ ↦ by
        rw [blMatrix_apply, blEigen1_def]; field_simp [hn0]; ring,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_blStepProb, sum_blStepProb_mul_blEigen1 hn hk z]
  ring

private lemma blCoupledMatrix_expected_dist_of_le {n k : ℕ} (hk : k ≤ n)
    {x y : Fin (n + 1)} (hxy : (x : ℕ) ≤ (y : ℕ)) :
    (1 - 2 * (k : ℝ) / n) * ((y : ℝ) - (x : ℝ)) ≤ ∑ zw : Fin (n + 1) × Fin (n + 1),
        blCoupledMatrix n k (x, y) zw * ((|(zw.1 : ℤ) - (zw.2 : ℤ)| : ℤ) : ℝ) ∧
    ∑ zw : Fin (n + 1) × Fin (n + 1),
        blCoupledMatrix n k (x, y) zw * ((|(zw.1 : ℤ) - (zw.2 : ℤ)| : ℤ) : ℝ) ≤
      (1 - 2 * (k : ℝ) * ((n : ℝ) - k) / (n : ℝ) ^ 2) * ((y : ℝ) - (x : ℝ)) := by
  by_cases hn : n = 0
  · subst hn; have hx0 : x = 0 := Fin.ext (by omega); have hy0 : y = 0 := Fin.ext (by omega)
    subst hx0 hy0; simp
  have hn1 : 1 ≤ n := by omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  constructor
  · have hlin : ∑ zw : Fin (n + 1) × Fin (n + 1),
        blCoupledMatrix n k (x, y) zw * (((zw.2 : ℤ) - (zw.1 : ℤ)) : ℝ) =
        (1 - 2 * (k : ℝ) / n) * ((y : ℝ) - (x : ℝ)) := by
      simp_rw [show ∀ zw : Fin (n + 1) × Fin (n + 1),
          blCoupledMatrix n k (x, y) zw * (((zw.2 : ℤ) - (zw.1 : ℤ)) : ℝ) =
          blCoupledMatrix n k (x, y) zw * (zw.2 : ℝ) - blCoupledMatrix n k (x, y) zw * (zw.1 : ℝ)
          from fun _ ↦ by push_cast; ring, Finset.sum_sub_distrib, Fintype.sum_prod_type]
      simp_rw [← Finset.sum_mul, blCoupledMatrix_marginal_fst]
      rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, blCoupledMatrix_marginal_snd]
      rw [blMatrix_row_sum_val hn1 hk y, blMatrix_row_sum_val hn1 hk x,
        blEigen1_def, blEigen1_def, blEigen1_def]; field_simp [hn0]; ring
    rw [← hlin]; refine Finset.sum_le_sum fun zw _ ↦ mul_le_mul_of_nonneg_left ?_
      ((isStochasticMatrix_blCoupledMatrix n k).nonneg _ _)
    exact_mod_cast (by rw [abs_sub_comm]; exact le_abs_self _ :
      (zw.2 : ℤ) - (zw.1 : ℤ) ≤ |(zw.1 : ℤ) - (zw.2 : ℤ)|)
  · rw [sum_blCoupledMatrix_mul hk]
    let d (u v : Fin (n + 1)) (AB : Finset (Fin n) × Finset (Fin n)) : ℝ :=
      ((|((blSingleStep n u AB : ℕ) : ℤ) - ((blSingleStep n v AB : ℕ) : ℤ)| : ℤ) : ℝ)
    have htele (AB : Finset (Fin n) × Finset (Fin n)) :
        d x y AB ≤ ∑ m ∈ Finset.Ico (x : ℕ) (y : ℕ), if hm : m < n then
          d ⟨m + 1, by omega⟩ ⟨m, by omega⟩ AB else 0 := by
      have hy_le : (y : ℕ) ≤ n := Nat.lt_succ_iff.mp y.2
      obtain ⟨hd, _⟩ := Nat.exists_eq_add_of_le hxy
      induction hd generalizing y with
      | zero =>
        have hxy0 : x = y := Fin.ext (by omega)
        subst hxy0; simp [d]
      | succ hd ih =>
        let y' : Fin (n + 1) := ⟨(y : ℕ) - 1, by omega⟩
        have hxy' : (x : ℕ) ≤ (y' : ℕ) := by dsimp [y']; omega
        have hy'_eq : (y' : ℕ) + 1 = (y : ℕ) := by dsimp [y']; omega
        rw [show (y : ℕ) = (y' : ℕ) + 1 from hy'_eq.symm, Finset.sum_Ico_succ_top hxy']
        simp only [show (y' : ℕ) < n by dsimp [y']; omega, ↓reduceDIte,
          show (⟨(y' : ℕ) + 1, by omega⟩ : Fin (n + 1)) = y from Fin.ext hy'_eq]
        have htriR : d x y AB ≤ d x y' AB + d y y' AB := by
          dsimp [d]; simp only [Int.cast_abs]; push_cast
          rw [abs_sub_comm (blSingleStep n y AB : ℝ)]; exact abs_sub_le _ _ _
        exact htriR.trans
          (add_le_add_left (ih hxy' (by dsimp [y']; omega) (by dsimp [y']; omega)) _)
    refine (div_le_div_of_nonneg_right (Finset.sum_le_sum fun AB _ ↦ htele AB)
      (sq_nonneg _)).trans_eq ?_
    have hinner_m (m : ℕ) (hm : m ∈ Finset.Ico (x : ℕ) (y : ℕ)) :
        (∑ AB ∈ (Finset.univ.powersetCard k) ×ˢ (Finset.univ.powersetCard k),
          if hm' : m < n then d ⟨m + 1, by omega⟩ ⟨m, by omega⟩ AB else 0) /
          (((n.choose k : ℕ) : ℝ) ^ 2) = 1 - 2 * (k : ℝ) * ((n : ℝ) - k) / (n : ℝ) ^ 2 := by
      have hmn : m < n := by have := (Finset.mem_Ico.mp hm).2; have := y.2; omega
      simp only [hmn, ↓reduceDIte]; exact blSingleStep_adj_expected hk hmn
    rw [Finset.sum_comm, Finset.sum_div, Finset.sum_congr rfl hinner_m,
      Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hxy]
    field_simp [hn0]

/-- One-step expected distance bounds under the coupled transition when `k ≤ n`. -/
theorem blCoupledMatrix_expected_dist {n k : ℕ} (hk : k ≤ n) (x y : Fin (n + 1)) :
    (1 - 2 * (k : ℝ) / n) * ((|(x : ℤ) - (y : ℤ)| : ℤ) : ℝ) ≤ ∑ zw : Fin (n + 1) × Fin (n + 1),
        blCoupledMatrix n k (x, y) zw * ((|(zw.1 : ℤ) - (zw.2 : ℤ)| : ℤ) : ℝ) ∧
    ∑ zw : Fin (n + 1) × Fin (n + 1),
        blCoupledMatrix n k (x, y) zw * ((|(zw.1 : ℤ) - (zw.2 : ℤ)| : ℤ) : ℝ) ≤
      (1 - 2 * (k : ℝ) * ((n : ℝ) - k) / (n : ℝ) ^ 2) * ((|(x : ℤ) - (y : ℤ)| : ℤ) : ℝ) := by
  rcases le_total (x : ℕ) (y : ℕ) with hxy | hyx
  · rw [show ((|(x : ℤ) - (y : ℤ)| : ℤ) : ℝ) = (y : ℝ) - (x : ℝ) by
      rw [abs_sub_comm, abs_of_nonneg (by omega)]; push_cast; rfl]
    exact blCoupledMatrix_expected_dist_of_le hk hxy
  · have hsum_swap := Fintype.sum_equiv (Equiv.prodComm _ _)
      (fun zw ↦ blCoupledMatrix n k (x, y) zw * ((|(zw.1 : ℤ) - (zw.2 : ℤ)| : ℤ) : ℝ))
      (fun zw ↦ blCoupledMatrix n k (y, x) zw * ((|(zw.1 : ℤ) - (zw.2 : ℤ)| : ℤ) : ℝ))
      fun zw ↦ by
        simp only [Equiv.prodComm_apply, Prod.swap]
        rw [blCoupledMatrix_swap n k x y zw.1 zw.2, abs_sub_comm]
    rw [show ((|(x : ℤ) - (y : ℤ)| : ℤ) : ℝ) = (x : ℝ) - (y : ℝ) by
      rw [abs_of_nonneg (by omega)]; push_cast; rfl, hsum_swap]
    exact blCoupledMatrix_expected_dist_of_le hk hyx

/-- Nonnegativity of the contraction factor `1 - 2 * k * (n - k) / n^2` when `k ≤ n`. -/
theorem one_sub_two_mul_div_sq_nonneg {n k : ℕ} (hk : k ≤ n) :
    0 ≤ 1 - 2 * (k : ℝ) * ((n : ℝ) - k) / (n : ℝ) ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp
  have hkR : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
  rw [sub_nonneg, div_le_one (sq_pos_of_pos (Nat.cast_pos.mpr (by omega)))]
  nlinarith [sq_nonneg ((n : ℝ) - 2 * k)]

/-- `t`-step expected distance contraction under the coupled transition. -/
theorem blCoupledMatrix_pow_expected_dist_le {n k : ℕ} (hk : k ≤ n) (t : ℕ)
    (x₀ y₀ : Fin (n + 1)) :
    ∑ z : Fin (n + 1) × Fin (n + 1),
      (blCoupledMatrix n k ^ t) (x₀, y₀) z * ((|(z.1 : ℤ) - (z.2 : ℤ)| : ℤ) : ℝ) ≤
      (1 - 2 * (k : ℝ) * ((n : ℝ) - k) / (n : ℝ) ^ 2) ^ t * ((|(x₀ : ℤ) - (y₀ : ℤ)| : ℤ) : ℝ) := by
  induction t generalizing x₀ y₀ with
  | zero => simp [pow_zero, Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ']
    have hstep : ∑ z, (blCoupledMatrix n k * blCoupledMatrix n k ^ t) (x₀, y₀) z *
          ((|(z.1 : ℤ) - (z.2 : ℤ)| : ℤ) : ℝ) = ∑ w, blCoupledMatrix n k (x₀, y₀) w *
          ∑ z, (blCoupledMatrix n k ^ t) w z * ((|(z.1 : ℤ) - (z.2 : ℤ)| : ℤ) : ℝ) := by
      simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hstep]; refine (Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (ih w.1 w.2)
      ((isStochasticMatrix_blCoupledMatrix n k).nonneg _ _)).trans ?_
    simp_rw [mul_left_comm (blCoupledMatrix _ _ _ _), ← Finset.mul_sum]
    rw [pow_succ _ t, mul_assoc]
    simpa only [mul_assoc] using
      mul_le_mul_of_nonneg_left (blCoupledMatrix_expected_dist hk x₀ y₀).2
      (pow_nonneg (one_sub_two_mul_div_sq_nonneg hk) t)

/-- Tail probability bound for `|X_t - Y_t| > r` under the coupled transition. -/
theorem blCoupledMatrix_pow_prob_dist_gt_le {n k : ℕ} (hk : k ≤ n) (t : ℕ)
    (x₀ y₀ : Fin (n + 1)) {r : ℝ} (hr : 0 < r) :
    ∑ z ∈ Finset.univ.filter (fun z : Fin (n + 1) × Fin (n + 1) ↦
      r < ((|(z.1 : ℤ) - (z.2 : ℤ)| : ℤ) : ℝ)), (blCoupledMatrix n k ^ t) (x₀, y₀) z ≤
      (1 - 2 * (k : ℝ) * ((n : ℝ) - k) / (n : ℝ) ^ 2) ^ t *
        ((|(x₀ : ℤ) - (y₀ : ℤ)| : ℤ) : ℝ) / r := by
  have hst := (isStochasticMatrix_blCoupledMatrix n k).pow t
  rw [le_div_iff₀ hr, mul_comm _ r, Finset.mul_sum]
  refine (Finset.sum_le_sum fun z hz ↦ ?_).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.filter_subset _ _) fun z _ _ ↦ mul_nonneg (hst.nonneg _ _)
      (Int.cast_nonneg (abs_nonneg _))).trans (blCoupledMatrix_pow_expected_dist_le hk t x₀ y₀))
  rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hz).2.le (hst.nonneg _ _)

/-! ### 3. Finite-Horizon Path Measure, Coordinate Filtration, and Path Coupling -/

/-- Path weight of a finite trajectory `ω : Fin (T + 1) → S` for transition matrix `P` started
at `x₀`. -/
noncomputable def blPathWeight {S : Type*} [DecidableEq S] (P : Matrix S S ℝ) (x₀ : S) (T : ℕ)
    (ω : Fin (T + 1) → S) : ℝ :=
  (if ω 0 = x₀ then 1 else 0) * ∏ i : Fin T, P (ω i.castSucc) (ω i.succ)

/-- Unfolding formula for `blPathWeight`. -/
theorem blPathWeight_def {S : Type*} [DecidableEq S] (P : Matrix S S ℝ) (x₀ : S) (T : ℕ)
    (ω : Fin (T + 1) → S) :
    blPathWeight P x₀ T ω =
      (if ω 0 = x₀ then 1 else 0) * ∏ i : Fin T, P (ω i.castSucc) (ω i.succ) := rfl

/-- Recursion for `blPathWeight` under extending a finite trajectory by `Fin.snoc`. -/
theorem blPathWeight_snoc {S : Type*} [DecidableEq S] (P : Matrix S S ℝ) (x₀ : S) (T : ℕ)
    (ω : Fin (T + 1) → S) (s : S) :
    blPathWeight P x₀ (T + 1) (Fin.snoc ω s) = blPathWeight P x₀ T ω * P (ω (Fin.last T)) s := by
  simp only [blPathWeight, ← Fin.castSucc_zero, Fin.snoc_castSucc, Fin.prod_univ_castSucc,
    ← Fin.castSucc_succ, Fin.succ_last, Fin.snoc_last]; ring

/-- `blPathWeight P x₀ T` is a probability distribution when `P` is row-stochastic. -/
theorem isProbDist_blPathWeight {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x₀ : S) (T : ℕ) :
    IsProbDist (blPathWeight P x₀ T) := by
  refine ⟨fun _ ↦ mul_nonneg (by split_ifs <;> norm_num)
    (Finset.prod_nonneg fun i _ ↦ hP.nonneg _ _), ?_⟩
  induction T with
  | zero =>
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _ (fun s ↦ if s = x₀ then (1 : ℝ) else 0)
      (fun ω ↦ by simp [blPathWeight, Equiv.funUnique])]; simp
  | succ T ih =>
    let e := Fin.snocEquiv (fun _ : Fin (T + 2) ↦ S)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [e, Fin.snocEquiv_apply]; simp_rw [blPathWeight_snoc, ← Finset.mul_sum, hP.row_sum,
      mul_one, ih]

/-- Finite-horizon path `PMF` on `Fin (T + 1) → S` for transition matrix `P` started at `x₀`. -/
noncomputable def blPathPMF {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x₀ : S) (T : ℕ) : PMF (Fin (T + 1) → S) :=
  (isProbDist_blPathWeight hP x₀ T).toPMF

/-- Unfolding formula for `blPathPMF`. -/
theorem blPathPMF_def {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x₀ : S) (T : ℕ) :
    blPathPMF hP x₀ T = (isProbDist_blPathWeight hP x₀ T).toPMF := rfl

/-- Finite-horizon path probability measure on `Fin (T + 1) → S`. -/
noncomputable def blPathMeasure {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x₀ : S) (T : ℕ) : Measure (Fin (T + 1) → S) :=
  (blPathPMF hP x₀ T).toMeasure

/-- Unfolding formula for `blPathMeasure`. -/
theorem blPathMeasure_def {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x₀ : S) (T : ℕ) :
    blPathMeasure hP x₀ T = (blPathPMF hP x₀ T).toMeasure := rfl

/-- `blPathMeasure hP x₀ T` is a probability measure. -/
instance instIsProbMeasure_blPathMeasure {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x₀ : S) (T : ℕ) :
    IsProbabilityMeasure (blPathMeasure hP x₀ T) := PMF.toMeasure.isProbabilityMeasure _

/-- Measure of a finite-horizon path event `E` as `ENNReal.ofReal` of the `blPathWeight` sum. -/
theorem blPathMeasure_apply_eq {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x₀ : S) (T : ℕ)
    (E : Set (Fin (T + 1) → S)) [DecidablePred (· ∈ E)] :
    blPathMeasure hP x₀ T E = ENNReal.ofReal
      (∑ ω : Fin (T + 1) → S, blPathWeight P x₀ T ω * if ω ∈ E then (1 : ℝ) else 0) := by
  rw [blPathMeasure, PMF.toMeasure_apply _ (Set.toFinite E).measurableSet, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun ω _ ↦ mul_nonneg
      ((isProbDist_blPathWeight hP x₀ T).nonneg ω) (by split_ifs <;> norm_num))]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_; simp only [blPathPMF, IsProbDist.toPMF_apply,
    Set.indicator_apply]; by_cases h : ω ∈ E <;> simp [h]

/-- Marginal expectation of `g (ω t)` under `blPathWeight P x₀ T` equals the `t`-step matrix power
expectation. -/
theorem blPathWeight_marginal {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x₀ : S) (T : ℕ) (t : Fin (T + 1)) (g : S → ℝ) :
    ∑ ω : Fin (T + 1) → S, blPathWeight P x₀ T ω * g (ω t) = ∑ y : S, (P ^ (t : ℕ)) x₀ y * g y := by
  induction T generalizing g with
  | zero =>
    have ht0 : t = 0 := Fin.ext (by omega); subst ht0
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) S) _
      (fun s ↦ (if s = x₀ then (1 : ℝ) else 0) * g s)
      (fun ω ↦ by simp [blPathWeight, Equiv.funUnique])]; simp [pow_zero, Matrix.one_apply, eq_comm]
  | succ T ih =>
    let e := Fin.snocEquiv (fun _ : Fin (T + 2) ↦ S)
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [e, Fin.snocEquiv_apply]; simp_rw [blPathWeight_snoc]
    refine Fin.lastCases ?_ (fun i ↦ ?_) t
    · simp_rw [Fin.snoc_last, mul_assoc, ← Finset.mul_sum]
      rw [ih (Fin.last T) (fun y ↦ ∑ s : S, P y s * g s), Fin.val_last, Fin.val_last, pow_succ]
      simp_rw [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ ↦ by ring
    · have hinner (ω : Fin (T + 1) → S) :
          ∑ s : S, blPathWeight P x₀ T ω * P (ω (Fin.last T)) s *
            g ((Fin.snoc ω s : Fin (T + 2) → S) i.castSucc) = blPathWeight P x₀ T ω * g (ω i) := by
        have hsc (s : S) : (Fin.snoc ω s : Fin (T + 2) → S) i.castSucc = ω i :=
          Fin.snoc_castSucc (α := fun _ ↦ S) s ω i
        simp_rw [hsc]; rw [← Finset.sum_mul, ← Finset.mul_sum, hP.row_sum, mul_one]
      simp_rw [hinner, Fin.val_castSucc]; exact ih i g

/-- Measure of a terminal-time predicate `{ω | Q (ω (Fin.last T))}` under `blPathMeasure`. -/
theorem blPathMeasure_last_filter_eq {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x₀ : S) (T : ℕ)
    (Q : S → Prop) [DecidablePred Q] :
    blPathMeasure hP x₀ T {ω | Q (ω (Fin.last T))} =
      ENNReal.ofReal (∑ z ∈ Finset.univ.filter Q, (P ^ T) x₀ z) := by
  rw [blPathMeasure_apply_eq]; simp only [Set.mem_ofPred_eq]
  rw [blPathWeight_marginal hP x₀ T (Fin.last T) (fun z ↦ if Q z then (1 : ℝ) else 0),
    Fin.val_last, Finset.sum_filter]
  refine congrArg ENNReal.ofReal (Finset.sum_congr rfl fun z _ ↦ ?_); split_ifs <;> simp

/-- One-step Markov property for `blPathWeight` against any `ℱ_t`-measurable path functional
`f`. -/
theorem blPathWeight_step_expectation {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (x₀ : S) {T t : ℕ} (ht : t < T)
    {f : (Fin (T + 1) → S) → ℝ}
    (hf : ∀ ω ω', (∀ i : Fin (T + 1), (i : ℕ) ≤ t → ω i = ω' i) → f ω = f ω') (g : S → ℝ) :
    ∑ ω : Fin (T + 1) → S, blPathWeight P x₀ T ω * (f ω * g (ω ⟨t + 1, by omega⟩)) =
      ∑ ω : Fin (T + 1) → S,
        blPathWeight P x₀ T ω * (f ω * ∑ y : S, P (ω ⟨t, by omega⟩) y * g y) := by
  induction T generalizing g with
  | zero => omega
  | succ T ih =>
    have ht1 : t + 1 < T + 2 := by omega
    let e := Fin.snocEquiv (fun _ : Fin (T + 2) ↦ S)
    rw [← Equiv.sum_comp e, ← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := S))]
    simp only [e, Fin.snocEquiv_apply]; simp_rw [blPathWeight_snoc]
    have hf_ind (ω : Fin (T + 1) → S) (s : S) : f (Fin.snoc ω s) = f (Fin.snoc ω x₀) :=
      hf _ _ fun i hi ↦ by
        obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last (x := i) (by
          intro h; rw [h] at hi; simp at hi; omega)
        rw [← hj]; simp
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp ht) with ht' | rfl
    · have hsnoc_step (h : S → ℝ) (idx : ℕ) (hidx : idx < T + 1) (ω : Fin (T + 1) → S) :
          ∑ s : S, blPathWeight P x₀ T ω * P (ω (Fin.last T)) s *
            (f (Fin.snoc ω s) * h ((Fin.snoc ω s : Fin (T + 2) → S) ⟨idx, by omega⟩)) =
          blPathWeight P x₀ T ω * (f (Fin.snoc ω x₀) * h (ω ⟨idx, hidx⟩)) := by
        have hg (s : S) : (Fin.snoc ω s : Fin (T + 2) → S) ⟨idx, by omega⟩ = ω ⟨idx, hidx⟩ :=
          Fin.snoc_castSucc (α := fun _ ↦ S) s ω ⟨idx, hidx⟩
        simp_rw [hf_ind ω, hg]; rw [← Finset.sum_mul, ← Finset.mul_sum, hP.row_sum, mul_one]
      simp_rw [hsnoc_step g (t + 1) (by omega), hsnoc_step (fun y ↦ ∑ z, P y z * g z) t (by omega)]
      exact ih ht' (fun ω ω' hω ↦ hf (Fin.snoc ω x₀) (Fin.snoc ω' x₀) fun i hi ↦ by
        obtain ⟨j, hj⟩ := Fin.eq_castSucc_of_ne_last (x := i) (by
          intro h; rw [h] at hi; simp at hi; omega)
        rw [← hj] at hi ⊢; simp only [Fin.val_castSucc] at hi; simp [hω j hi]) g
    · refine Finset.sum_congr rfl fun ω _ ↦ ?_
      have hg0 (s : S) : (Fin.snoc ω s : Fin (t + 2) → S) ⟨t, by omega⟩ = ω (Fin.last t) :=
        Fin.snoc_castSucc (α := fun _ ↦ S) s ω (Fin.last t)
      have hgl (s : S) : (Fin.snoc ω s : Fin (t + 2) → S) ⟨t + 1, ht1⟩ = s :=
        Fin.snoc_last (α := fun _ ↦ S) s ω
      simp_rw [hf_ind ω, hgl, hg0]
      calc ∑ s : S, blPathWeight P x₀ t ω * P (ω (Fin.last t)) s * (f (Fin.snoc ω x₀) * g s)
          = ∑ s : S, (blPathWeight P x₀ t ω * f (Fin.snoc ω x₀)) * (P (ω (Fin.last t)) s * g s) :=
            Finset.sum_congr rfl fun s _ ↦ by ring
        _ = blPathWeight P x₀ t ω * (f (Fin.snoc ω x₀) * ∑ s : S, P (ω (Fin.last t)) s * g s) := by
            rw [← Finset.mul_sum, mul_assoc]
        _ = ∑ s : S, blPathWeight P x₀ t ω * P (ω (Fin.last t)) s *
              (f (Fin.snoc ω x₀) * ∑ y : S, P (ω (Fin.last t)) y * g y) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum, hP.row_sum, mul_one]

/-- Truncate a finite path `ω` after coordinate `t`, freezing subsequent entries at `ω 0`. -/
def blTruncPath {S : Type*} (T t : ℕ) (ω : Fin (T + 1) → S) (i : Fin (T + 1)) : S :=
  if (i : ℕ) ≤ t then ω i else ω 0

/-- Unfolding formula for `blTruncPath`. -/
theorem blTruncPath_def {S : Type*} (T t : ℕ) (ω : Fin (T + 1) → S) (i : Fin (T + 1)) :
    blTruncPath T t ω i = if (i : ℕ) ≤ t then ω i else ω 0 := rfl

private lemma blTruncPath_comp (S : Type*) (T : ℕ) {s t : ℕ} (hst : s ≤ t) :
    blTruncPath (S := S) T s ∘ blTruncPath T t = blTruncPath T s := by
  ext ω i; simp only [Function.comp_apply, blTruncPath]
  split_ifs with h1 h2 <;> first | rfl | exact absurd (h1.trans hst) h2

/-- Coordinate truncation `blTruncPath T t` is measurable. -/
lemma measurable_blTruncPath (S : Type*) [MeasurableSpace S] (T t : ℕ) :
    Measurable (blTruncPath T t : (Fin (T + 1) → S) → Fin (T + 1) → S) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_; dsimp [blTruncPath]
  split_ifs; exacts [measurable_pi_apply i, measurable_pi_apply 0]

/-- Canonical coordinate filtration `ℱ_t = σ(ω_0, …, ω_{\min(t, T)})` on `Fin (T + 1) → S`. -/
def blPathFiltration (S : Type*) [MeasurableSpace S] (T : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (Fin (T + 1) → S)) where
  seq t := MeasurableSpace.comap (blTruncPath T t) inferInstance
  mono' s t hst := by
    change MeasurableSpace.comap (blTruncPath T s) inferInstance ≤
      MeasurableSpace.comap (blTruncPath T t) inferInstance
    rw [← blTruncPath_comp S T hst, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_blTruncPath S T s).comap_le
  le' t := (measurable_blTruncPath S T t).comap_le

/-- First hitting index `≤ T` for predicate `P` on `Fin (T + 1) → α`, or `T + 1` if unhit. -/
noncomputable def blFirstHit {α : Type*} (T : ℕ) (P : Fin (T + 1) → α → Prop)
    [∀ a, DecidablePred (fun t ↦ P t a)] (a : α) : ℕ :=
  if h : ∃ t : ℕ, ∃ ht : t ≤ T, P ⟨t, Nat.lt_succ_of_le ht⟩ a then Nat.find h else T + 1

/-- `blFirstHit` exceeds `T` iff the predicate fails at every index `t : Fin (T + 1)`. -/
theorem lt_blFirstHit_iff {α : Type*} (T : ℕ) (P : Fin (T + 1) → α → Prop)
    [∀ a, DecidablePred (fun t ↦ P t a)] (a : α) :
    T < blFirstHit T P a ↔ ∀ t : Fin (T + 1), ¬ P t a := by
  dsimp only [blFirstHit]; split_ifs with h
  · have ⟨t, ht, hp⟩ := h
    exact ⟨fun hlt ↦ by have hle : Nat.find h ≤ t := Nat.find_min' h ⟨ht, hp⟩; omega,
      fun hall ↦ absurd hp (hall ⟨t, Nat.lt_succ_of_le ht⟩)⟩
  · push Not at h; exact ⟨fun _ t ↦ h t (Nat.lt_succ_iff.mp t.2), fun _ ↦ Nat.lt_succ_self T⟩

/-- Coupling hitting time $\tau_{\mathrm{couple}}(r) = \min\{t : |X_t - Y_t| \le r\}$ on
finite-horizon coupled paths. -/
noncomputable def blTauCouple (n : ℕ) (r : ℝ) (T : ℕ)
    (ω : Fin (T + 1) → Fin (n + 1) × Fin (n + 1)) : ℕ :=
  blFirstHit T (fun t ω ↦ |((ω t).1 : ℤ) - ((ω t).2 : ℤ)| ≤ r) ω

/-- `blTauCouple` exceeds `t` (for `t ≤ T`) iff `r < |X_s - Y_s|` for every `s ≤ t`. -/
theorem lt_blTauCouple_iff (n : ℕ) (r : ℝ) {T t : ℕ} (ht : t ≤ T)
    (ω : Fin (T + 1) → Fin (n + 1) × Fin (n + 1)) :
    t < blTauCouple n r T ω ↔
      ∀ s : Fin (T + 1), (s : ℕ) ≤ t →
        r < ((|((ω s).1 : ℤ) - ((ω s).2 : ℤ)| : ℤ) : ℝ) := by
  classical
  dsimp only [blTauCouple, blFirstHit]
  split_ifs with h
  · constructor
    · intro hlt s hs
      by_contra hle
      push Not at hle
      have hfind : Nat.find h ≤ (s : ℕ) :=
        Nat.find_min' h ⟨Nat.lt_succ_iff.mp s.2, hle⟩
      omega
    · intro hall
      obtain ⟨hT, hp⟩ := Nat.find_spec h
      by_contra hle
      push Not at hle
      exact absurd hp (not_le.mpr (hall ⟨Nat.find h, Nat.lt_succ_of_le hT⟩ hle))
  · push Not at h
    refine ⟨fun _ s _ ↦ not_le.mp (by simpa using h (s : ℕ) (Nat.lt_succ_iff.mp s.2)),
      fun _ ↦ by omega⟩

/-- Finite-horizon hitting-time tail bound under the coupled chain:
$\mathbb{P}(\tau_{\mathrm{couple}}(r) > t) \le
(1 - 2k(n - k)/n^2)^t |x_0 - y_0| / r$. -/
theorem blCoupled_prob_tauCouple_gt_le {n k T t : ℕ} (hk : k ≤ n) (ht : t ≤ T)
    (x₀ y₀ : Fin (n + 1)) {r : ℝ} (hr : 0 < r) :
    blPathMeasure (isStochasticMatrix_blCoupledMatrix n k) (x₀, y₀) T
      {ω | t < blTauCouple n r T ω} ≤
      ENNReal.ofReal ((1 - 2 * (k : ℝ) * ((n : ℝ) - k) / (n : ℝ) ^ 2) ^ t *
        ((|(x₀ : ℤ) - (y₀ : ℤ)| : ℤ) : ℝ) / r) := by
  classical
  let idx : Fin (T + 1) := ⟨t, Nat.lt_succ_of_le ht⟩
  let E_t : Set (Fin (T + 1) → Fin (n + 1) × Fin (n + 1)) :=
    {ω | r < ((|((ω idx).1 : ℤ) - ((ω idx).2 : ℤ)| : ℤ) : ℝ)}
  have hsub : {ω : Fin (T + 1) → Fin (n + 1) × Fin (n + 1) | t < blTauCouple n r T ω} ⊆ E_t :=
    fun ω hω ↦ (lt_blTauCouple_iff n r ht ω).mp hω idx le_rfl
  refine (measure_mono hsub).trans ?_
  rw [blPathMeasure_apply_eq]
  have hsum :
      ∑ ω : Fin (T + 1) → Fin (n + 1) × Fin (n + 1),
        blPathWeight (blCoupledMatrix n k) (x₀, y₀) T ω *
          (if ω ∈ E_t then (1 : ℝ) else 0) =
      ∑ z ∈ Finset.univ.filter (fun z : Fin (n + 1) × Fin (n + 1) ↦
          r < ((|(z.1 : ℤ) - (z.2 : ℤ)| : ℤ) : ℝ)),
        (blCoupledMatrix n k ^ t) (x₀, y₀) z := by
    let g : Fin (n + 1) × Fin (n + 1) → ℝ :=
      fun z ↦ if r < ((|(z.1 : ℤ) - (z.2 : ℤ)| : ℤ) : ℝ) then 1 else 0
    have hm := blPathWeight_marginal (isStochasticMatrix_blCoupledMatrix n k) (x₀, y₀) T idx g
    simpa [E_t, g, idx, Finset.sum_filter] using hm
  rw [hsum]
  exact ENNReal.ofReal_le_ofReal (blCoupledMatrix_pow_prob_dist_gt_le hk t x₀ y₀ hr)

end Papers.arxiv_2203_08647
