module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
George A. Anastassiou, "Algebraic function based Banach space valued ordinary and fractional
neural network approximations", arXiv:2202.07425 (v1), https://arxiv.org/abs/2202.07425.
Original paper copyright (c) 2022 the author, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2202_07425.CaputoRegularity
public import Papers.arxiv_2202_07425.Operators

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Banach-Space-Valued Caputo Fractional Neural Network Approximations

Formalizes Theorem 30 (, eqs. –) and its uniform and
pointwise convergence theorems from Section 3 of George A. Anastassiou, *"Algebraic function based
Banach space valued ordinary and fractional neural network approximations"* (`arXiv:2202.07425v1`):

- arbitrary non-integer order $\alpha > 0$ ($\alpha \notin \mathbb{N}$) Banach-space-valued
  Caputo fractional neural network approximation rates with Taylor-polynomial subtraction
  (eq. ), vanishing intermediate derivatives (eq. ), general pointwise
  rates (eq. ), uniform rates (eq. ), and uniform/pointwise convergence as
  $n \to \infty$.

## Main declarations

- `Papers.arxiv_2202_07425.norm_intervalNeuralNet_sub_taylor_le_caputo`
- `Papers.arxiv_2202_07425.norm_intervalNeuralNet_sub_le_caputo_of_deriv_eq_zero`
- `Papers.arxiv_2202_07425.norm_intervalNeuralNet_sub_le_caputo`
- `Papers.arxiv_2202_07425.supNormOn_intervalNeuralNet_sub_le_caputo`
- `Papers.arxiv_2202_07425.tendsto_supNormOn_intervalNeuralNet_sub_caputo`
- `Papers.arxiv_2202_07425.tendsto_intervalNeuralNet_caputo`

## Source correspondence

- Theorem 30:
  - eq. : `norm_intervalNeuralNet_sub_taylor_le_caputo`
  - eq. : `norm_intervalNeuralNet_sub_le_caputo_of_deriv_eq_zero`
  - eq. : `norm_intervalNeuralNet_sub_le_caputo`
  - eq. : `supNormOn_intervalNeuralNet_sub_le_caputo`
  - uniform and pointwise convergence: `tendsto_supNormOn_intervalNeuralNet_sub_caputo`,
    `tendsto_intervalNeuralNet_caputo`

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff

namespace Papers.arxiv_2202_07425

/-! ### One-Sided Tail Helpers, Polynomial Moments, and Caputo Remainders -/

section FractionalHelpers

private lemma sum_activation_le_one {m : ℕ} (hm : 1 ≤ m) (y : ℝ) (S : Finset ℤ) :
    ∑ k ∈ S, algebraicActivation m (y - k) ≤ 1 :=
  (summable_algebraicActivation_sub hm y).sum_le_tsum S
    (fun _ _ ↦ algebraicActivation_nonneg hm _) |>.trans_eq
    (tsum_algebraicActivation_sub hm y)

private lemma sum_activation_tail_left {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 2 < r)
    (y : ℝ) (S : Finset ℤ) (hS : ∀ k ∈ S, r < y - (k : ℝ)) :
    ∑ k ∈ S, algebraicActivation m (y - k) ≤ 1 / (4 * (m : ℝ) * (r - 2) ^ (2 * m)) := by
  classical
  let fL : ℤ → ℝ := fun k ↦ if r ≤ y - (k : ℝ) then algebraicActivation m (y - k) else 0
  have hfL : Summable fL := (summable_algebraicActivation_sub hm y).of_nonneg_of_le
    (fun k ↦ by dsimp [fL]; split_ifs <;> simp [algebraicActivation_nonneg hm])
    (fun k ↦ by dsimp [fL]; split_ifs <;> simp [algebraicActivation_nonneg hm])
  have heq : ∑ k ∈ S, algebraicActivation m (y - k) = ∑ k ∈ S, fL k :=
    Finset.sum_congr rfl fun k hk ↦ by
      dsimp [fL]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hS k hk).le)]
  rw [heq]
  exact (hfL.sum_le_tsum S fun k _ ↦ by
    dsimp [fL]; split_ifs <;> simp [algebraicActivation_nonneg hm]).trans
    (tsum_algebraicActivation_tail_one_sided_left hm hr y).le

private lemma sum_activation_tail_right {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 2 < r)
    (y : ℝ) (S : Finset ℤ) (hS : ∀ k ∈ S, r < (k : ℝ) - y) :
    ∑ k ∈ S, algebraicActivation m (y - k) ≤ 1 / (4 * (m : ℝ) * (r - 2) ^ (2 * m)) := by
  let S' : Finset ℤ := S.image Neg.neg
  have heq : ∑ k ∈ S, algebraicActivation m (y - k) =
      ∑ j ∈ S', algebraicActivation m ((-y) - j) := by
    rw [Finset.sum_image fun a _ b _ h ↦ neg_inj.mp h]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← algebraicActivation_neg, Int.cast_neg]
    ring_nf
  rw [heq]
  refine sum_activation_tail_left hm hr (-y) S' fun j hj ↦ ?_
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
  rw [Int.cast_neg]
  linarith [hS k hk]

private lemma sum_mul_activation_filter_le {m : ℕ} (hm : 1 ≤ m) (y : ℝ) (S : Finset ℤ)
    (p : ℤ → Prop) [DecidablePred p] (g : ℤ → ℝ) {C₁ C₂ Q : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hQ : ∑ k ∈ S.filter (fun k ↦ ¬ p k), algebraicActivation m (y - k) ≤ Q)
    (hg₁ : ∀ k ∈ S, p k → g k ≤ C₁) (hg₂ : ∀ k ∈ S, ¬ p k → g k ≤ C₂) :
    ∑ k ∈ S, algebraicActivation m (y - k) * g k ≤ C₁ + C₂ * Q := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not S p
    (fun k ↦ algebraicActivation m (y - k) * g k)).symm
  have hB₁ : ∑ k ∈ S.filter p, algebraicActivation m (y - k) * g k ≤ C₁ := by
    calc ∑ k ∈ S.filter p, algebraicActivation m (y - k) * g k
        ≤ ∑ k ∈ S.filter p, algebraicActivation m (y - k) * C₁ :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (hg₁ k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2)
            (algebraicActivation_nonneg hm _)
      _ = (∑ k ∈ S.filter p, algebraicActivation m (y - k)) * C₁ := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * C₁ := mul_le_mul_of_nonneg_right (sum_activation_le_one hm y _) hC₁
      _ = C₁ := one_mul C₁
  have hB₂ : ∑ k ∈ S.filter (fun k ↦ ¬ p k), algebraicActivation m (y - k) * g k ≤ C₂ * Q := by
    calc ∑ k ∈ S.filter (fun k ↦ ¬ p k), algebraicActivation m (y - k) * g k
        ≤ ∑ k ∈ S.filter (fun k ↦ ¬ p k), algebraicActivation m (y - k) * C₂ :=
          Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (hg₂ k (Finset.mem_filter.mp hk).1 (Finset.mem_filter.mp hk).2)
            (algebraicActivation_nonneg hm _)
      _ = (∑ k ∈ S.filter (fun k ↦ ¬ p k), algebraicActivation m (y - k)) * C₂ :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ Q * C₂ := mul_le_mul_of_nonneg_right hQ hC₂
      _ = C₂ * Q := mul_comm _ _
  linarith

private lemma sum_mul_activation_one_sided_left {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 2 < r)
    (y : ℝ) (S : Finset ℤ) (g : ℤ → ℝ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hg₁ : ∀ k ∈ S, y - (k : ℝ) ≤ r → g k ≤ C₁)
    (hg₂ : ∀ k ∈ S, r < y - (k : ℝ) → g k ≤ C₂) :
    ∑ k ∈ S, algebraicActivation m (y - k) * g k ≤
      C₁ + C₂ / (4 * (m : ℝ) * (r - 2) ^ (2 * m)) := by
  classical
  rw [div_eq_mul_one_div]
  exact sum_mul_activation_filter_le hm y S (fun k ↦ y - (k : ℝ) ≤ r) g hC₁ hC₂
    (sum_activation_tail_left hm hr y _ fun _ hk ↦ lt_of_not_ge (Finset.mem_filter.mp hk).2)
    hg₁ fun k hk hnot ↦ hg₂ k hk (lt_of_not_ge hnot)

private lemma sum_mul_activation_one_sided_right {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 2 < r)
    (y : ℝ) (S : Finset ℤ) (g : ℤ → ℝ) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hg₁ : ∀ k ∈ S, (k : ℝ) - y ≤ r → g k ≤ C₁)
    (hg₂ : ∀ k ∈ S, r < (k : ℝ) - y → g k ≤ C₂) :
    ∑ k ∈ S, algebraicActivation m (y - k) * g k ≤
      C₁ + C₂ / (4 * (m : ℝ) * (r - 2) ^ (2 * m)) := by
  classical
  rw [div_eq_mul_one_div]
  exact sum_mul_activation_filter_le hm y S (fun k ↦ (k : ℝ) - y ≤ r) g hC₁ hC₂
    (sum_activation_tail_right hm hr y _ fun _ hk ↦ lt_of_not_ge (Finset.mem_filter.mp hk).2)
    hg₁ fun k hk hnot ↦ hg₂ k hk (lt_of_not_ge hnot)

private lemma add_pow_le_pow_add {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) {j : ℕ} (hj : 1 ≤ j) :
    u ^ j + v ^ j ≤ (u + v) ^ j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hj) with rfl | hj_pos
    · simp
    · have ih' := ih hj_pos
      have huv1 : 0 ≤ u * v ^ j := mul_nonneg hu (pow_nonneg hv j)
      have huv2 : 0 ≤ v * u ^ j := mul_nonneg hv (pow_nonneg hu j)
      calc u ^ (j + 1) + v ^ (j + 1)
          = u * u ^ j + v * v ^ j := by ring
        _ ≤ (u + v) * (u ^ j + v ^ j) := by linarith
        _ ≤ (u + v) * (u + v) ^ j := mul_le_mul_of_nonneg_left ih' (add_nonneg hu hv)
        _ = (u + v) ^ (j + 1) := by ring

private lemma abs_sub_div_le_one_div_rpow {n : ℕ} (hn_pos : 0 < n) {β x : ℝ} (k : ℤ)
    (hle : |(n : ℝ) * x - (k : ℝ)| ≤ (n : ℝ) ^ (1 - β)) :
    |(k : ℝ) / (n : ℝ) - x| ≤ 1 / (n : ℝ) ^ β := by
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have habs : |(n : ℝ) * x - (k : ℝ)| = (n : ℝ) * |(k : ℝ) / (n : ℝ) - x| := by
    rw [show (n : ℝ) * x - (k : ℝ) = -((n : ℝ) * ((k : ℝ) / (n : ℝ) - x)) by
      field_simp [hn_rpos.ne']; ring, abs_neg, abs_mul, abs_of_pos hn_rpos]
  have hsplit : (n : ℝ) ^ (1 - β) = (n : ℝ) * (1 / (n : ℝ) ^ β) := by
    rw [Real.rpow_sub hn_rpos, Real.rpow_one, div_eq_mul_one_div]
  rw [habs, hsplit, mul_le_mul_iff_right₀ hn_rpos] at hle
  exact hle

private lemma one_div_rpow_pow_nat {n : ℕ} (hn_pos : 0 < n) (β : ℝ) (j : ℕ) :
    (1 / (n : ℝ) ^ β) ^ j = 1 / (n : ℝ) ^ (β * j) := by
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  rw [one_div_pow, ← Real.rpow_natCast ((n : ℝ) ^ β) j, ← Real.rpow_mul hn_rpos.le]

private lemma rpow_le_one_div_rpow_mul {n : ℕ} (hn_pos : 0 < n) {α β u : ℝ}
    (hα_pos : 0 < α) (hu : 0 ≤ u) (hule : u ≤ 1 / (n : ℝ) ^ β) :
    u ^ α ≤ 1 / (n : ℝ) ^ (α * β) := by
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  calc u ^ α ≤ (1 / (n : ℝ) ^ β) ^ α := Real.rpow_le_rpow hu hule hα_pos.le
    _ = ((n : ℝ) ^ (-β)) ^ α := by rw [one_div, ← Real.rpow_neg hn_rpos.le]
    _ = (n : ℝ) ^ ((-β) * α) := (Real.rpow_mul hn_rpos.le (-β) α).symm
    _ = (n : ℝ) ^ (-(α * β)) := by ring_nf
    _ = 1 / (n : ℝ) ^ (α * β) := by rw [Real.rpow_neg hn_rpos.le, one_div]

private lemma abs_intervalNeuralNetNum_sub_pow_le {m n j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j)
    {a b β x : ℝ} (hβ_lt : β < 1) (hn : (2 : ℝ) < (n : ℝ) ^ (1 - β)) (hx : x ∈ Icc a b) :
    |intervalNeuralNetNum m n a b (fun t ↦ (t - x) ^ j) x| ≤
      1 / (n : ℝ) ^ (β * j) +
        (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)) := by
  classical
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_two (nat_pos_of_two_lt_rpow hβ_lt hn)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  let S : Finset ℤ := Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b))
  have habs_sum : |intervalNeuralNetNum m n a b (fun t ↦ (t - x) ^ j) x| ≤
      ∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / n - x| ^ j := by
    rw [intervalNeuralNetNum_def]
    simp_rw [smul_eq_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (algebraicActivation_nonneg hm _), abs_pow]
  let Smid : Finset ℤ := S.filter fun k ↦ |(n : ℝ) * x - (k : ℝ)| ≤ (n : ℝ) ^ (1 - β)
  let Stail : Finset ℤ := S.filter fun k ↦ ¬ (|(n : ℝ) * x - (k : ℝ)| ≤ (n : ℝ) ^ (1 - β))
  let SL : Finset ℤ := Stail.filter fun k ↦ 0 ≤ (n : ℝ) * x - (k : ℝ)
  let SR : Finset ℤ := Stail.filter fun k ↦ ¬ (0 ≤ (n : ℝ) * x - (k : ℝ))
  have hsplit1 : ∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / n - x| ^ j =
      (∑ k ∈ Smid, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / n - x| ^ j) +
      (∑ k ∈ Stail, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / n - x| ^ j) :=
    (Finset.sum_filter_add_sum_filter_not S
      (fun k ↦ |(n : ℝ) * x - (k : ℝ)| ≤ (n : ℝ) ^ (1 - β)) _).symm
  have hsplit2 : ∑ k ∈ Stail, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / n - x| ^ j =
      (∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / n - x| ^ j) +
      (∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / n - x| ^ j) :=
    (Finset.sum_filter_add_sum_filter_not Stail (fun k ↦ 0 ≤ (n : ℝ) * x - (k : ℝ)) _).symm
  have hSmid_le : ∑ k ∈ Smid, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / n - x| ^ j ≤
      1 / (n : ℝ) ^ (β * j) := by
    calc ∑ k ∈ Smid, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / n - x| ^ j
        ≤ ∑ k ∈ Smid, algebraicActivation m ((n : ℝ) * x - k) * (1 / (n : ℝ) ^ (β * j)) := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_
            (algebraicActivation_nonneg hm _)
          have h1 := abs_sub_div_le_one_div_rpow hn_pos k (Finset.mem_filter.mp hk).2
          exact (pow_le_pow_left₀ (abs_nonneg _) h1 j).trans_eq (one_div_rpow_pow_nat hn_pos β j)
      _ = (∑ k ∈ Smid, algebraicActivation m ((n : ℝ) * x - k)) * (1 / (n : ℝ) ^ (β * j)) :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (1 / (n : ℝ) ^ (β * j)) :=
          mul_le_mul_of_nonneg_right (sum_activation_le_one hm _ _) (by positivity)
      _ = 1 / (n : ℝ) ^ (β * j) := one_mul _
  have hSL_tail : ∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) ≤
      1 / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)) :=
    sum_activation_tail_left hm hn ((n : ℝ) * x) SL fun k hk ↦ by
      rw [Finset.mem_filter, Finset.mem_filter] at hk
      have hnot := lt_of_not_ge hk.1.2
      rwa [abs_of_nonneg hk.2] at hnot
  have hSR_tail : ∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) ≤
      1 / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)) :=
    sum_activation_tail_right hm hn ((n : ℝ) * x) SR fun k hk ↦ by
      rw [Finset.mem_filter, Finset.mem_filter] at hk
      have hnot := lt_of_not_ge hk.1.2
      rwa [abs_of_neg (lt_of_not_ge hk.2), neg_sub] at hnot
  have hSL_le : ∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / n - x| ^ j ≤
      (x - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)) := by
    calc ∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / n - x| ^ j
        ≤ ∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) * (x - a) ^ j := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_
            (algebraicActivation_nonneg hm _)
          rw [Finset.mem_filter, Finset.mem_filter] at hk
          have hk_mem := (div_mem_Icc_iff_mem_Icc hn_pos k).mpr hk.1.1
          have hkx : (k : ℝ) / (n : ℝ) ≤ x := (div_le_iff₀ hn_rpos).mpr (by linarith [hk.2])
          have habs_le : |(k : ℝ) / (n : ℝ) - x| ≤ x - a := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hkx)]; linarith [hk_mem.1]
          exact pow_le_pow_left₀ (abs_nonneg _) habs_le j
      _ = (∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k)) * (x - a) ^ j :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) * (x - a) ^ j :=
          mul_le_mul_of_nonneg_right hSL_tail (pow_nonneg (sub_nonneg.mpr hx.1) j)
      _ = (x - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)) := by ring
  have hSR_le : ∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / n - x| ^ j ≤
      (b - x) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)) := by
    calc ∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) * |(k : ℝ) / n - x| ^ j
        ≤ ∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) * (b - x) ^ j := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_
            (algebraicActivation_nonneg hm _)
          rw [Finset.mem_filter, Finset.mem_filter] at hk
          have hk_mem := (div_mem_Icc_iff_mem_Icc hn_pos k).mpr hk.1.1
          have hxk : x ≤ (k : ℝ) / (n : ℝ) :=
            (le_div_iff₀ hn_rpos).mpr (by linarith [lt_of_not_ge hk.2])
          have habs_le : |(k : ℝ) / (n : ℝ) - x| ≤ b - x := by
            rw [abs_of_nonneg (sub_nonneg.mpr hxk)]; linarith [hk_mem.2]
          exact pow_le_pow_left₀ (abs_nonneg _) habs_le j
      _ = (∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k)) * (b - x) ^ j :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) * (b - x) ^ j :=
          mul_le_mul_of_nonneg_right hSR_tail (pow_nonneg (sub_nonneg.mpr hx.2) j)
      _ = (b - x) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)) := by ring
  have hpow_comb : (x - a) ^ j + (b - x) ^ j ≤ (b - a) ^ j := by
    have h := add_pow_le_pow_add (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2) hj
    rwa [show (x - a) + (b - x) = b - a by ring] at h
  have hden_pos : 0 < 4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hr2 : 0 < (n : ℝ) ^ (1 - β) - 2 := sub_pos.mpr hn
    positivity
  have htail_comb :
      (x - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)) +
      (b - x) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)) ≤
      (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hpow_comb hden_pos.le
  linarith

private lemma norm_iteratedDerivWithin_le_supNormOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N j : ℕ} {a b x : ℝ} {f : ℝ → E}
    (hj : j ≤ N) (hf : ContDiffOn ℝ N f (Icc a b)) (hx : x ∈ Icc a b) :
    ‖iteratedDerivWithin j f (Icc a b) x‖ ≤
      supNormOn (iteratedDerivWithin j f (Icc a b)) a b := by
  rcases eq_or_lt_of_le (hx.1.trans hx.2) with rfl | hab
  · obtain rfl : x = a := le_antisymm hx.2 hx.1
    simp [supNormOn_def]
  · exact norm_le_supNormOn
      (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hab)) hx

private lemma iteratedDerivWithin_Icc_eq_of_subset
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N j : ℕ} {a b c d x : ℝ} {f : ℝ → E}
    (hj : j ≤ N) (hsub : Icc c d ⊆ Icc a b) (hcd : c < d)
    (hf : ContDiffOn ℝ N f (Icc a b)) (hx : x ∈ Icc c d) :
    iteratedDerivWithin j f (Icc c d) x = iteratedDerivWithin j f (Icc a b) x := by
  have hab : a < b :=
    lt_of_le_of_lt (hsub ⟨le_rfl, hcd.le⟩).1 (hcd.trans_le (hsub ⟨hcd.le, le_rfl⟩).2)
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
    iteratedFDerivWithin_subset hsub (uniqueDiffOn_Icc hcd) (uniqueDiffOn_Icc hab)
      (hf.of_le (by exact_mod_cast hj)) hx,
    ← iteratedDerivWithin_eq_iteratedFDerivWithin]

private lemma sub_taylor_eq_riemannLiouvilleIntegral_of_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α a b x y : ℝ} {f : ℝ → E}
    (hα_pos : 0 < α)
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc x b) :
    f y - (∑ j ∈ Finset.range (Nat.ceil α),
        ((y - x) ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j f (Icc a b) x) =
      riemannLiouvilleIntegral α x (caputoLeft α x f) y := by
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · obtain rfl : y = x := le_antisymm hy.2 hy.1
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.one_le_iff_ne_zero.mp (Nat.ceil_pos.mpr hα_pos))
    simp [hm, Finset.sum_range_succ']
  · have htay := taylor_left_caputo_within hα_pos
      (hf.mono (Icc_subset_Icc_left hx.1)) hy
    have hsum : (∑ j ∈ Finset.range (Nat.ceil α),
          ((y - x) ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j f (Icc x b) x) =
        ∑ j ∈ Finset.range (Nat.ceil α),
          ((y - x) ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j f (Icc a b) x := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [iteratedDerivWithin_Icc_eq_of_subset (Finset.mem_range.mp hj).le
        (Icc_subset_Icc_left hx.1) hxb hf ⟨le_rfl, hxb.le⟩]
    rw [htay, hsum, add_sub_cancel_left]

private lemma sub_taylor_eq_riemannLiouvilleIntegralRight_of_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {α a b x y : ℝ} {f : ℝ → E}
    (hα_pos : 0 < α)
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a x) :
    f y - (∑ j ∈ Finset.range (Nat.ceil α),
        ((y - x) ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j f (Icc a b) x) =
      riemannLiouvilleIntegralRight α x (caputoRight α x f) y := by
  rcases eq_or_lt_of_le hx.1 with rfl | hax
  · obtain rfl : y = a := le_antisymm hy.2 hy.1
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.one_le_iff_ne_zero.mp (Nat.ceil_pos.mpr hα_pos))
    simp [hm, Finset.sum_range_succ']
  · have htay := taylor_right_caputo_within hα_pos
      (hf.mono (Icc_subset_Icc_right hx.2)) hy
    have hsum : (∑ j ∈ Finset.range (Nat.ceil α),
          ((y - x) ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j f (Icc a x) x) =
        ∑ j ∈ Finset.range (Nat.ceil α),
          ((y - x) ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j f (Icc a b) x := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [iteratedDerivWithin_Icc_eq_of_subset (Finset.mem_range.mp hj).le
        (Icc_subset_Icc_right hx.2) hax hf ⟨hax.le, le_rfl⟩]
    rw [htay, hsum, add_sub_cancel_left]

private lemma norm_riemannLiouvilleIntegral_caputoLeft_supNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α a b x y : ℝ} {f : ℝ → E}
    (hα_pos : 0 < α) (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc x b) :
    ‖riemannLiouvilleIntegral α x (caputoLeft α x f) y‖ ≤
      supNormOn (caputoLeft α x f) x b * (b - x) ^ α / Real.Gamma (α + 1) := by
  have hcont : ContinuousOn (caputoLeft α x f) (Icc x b) :=
    (continuousOn_caputoLeft_prod hα_not_nat hf).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun _ ht ↦ ⟨⟨hx.1.trans ht.1, ht.2⟩, hx⟩
  have h1 := norm_riemannLiouvilleIntegral_le hα_pos hy.1 fun t ht ↦
    norm_le_supNormOn hcont ⟨ht.1.le, ht.2.le.trans hy.2⟩
  have hpow : (y - x) ^ α ≤ (b - x) ^ α :=
    Real.rpow_le_rpow (sub_nonneg.mpr hy.1) (sub_le_sub_right hy.2 x) hα_pos.le
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hS : 0 ≤ supNormOn (caputoLeft α x f) x b := supNormOn_nonneg _ _ _
  exact h1.trans (by gcongr)

private lemma norm_riemannLiouvilleIntegral_caputoLeft_modulus
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn_pos : 0 < n) {α β a b x y : ℝ} {f : ℝ → E}
    (hα_pos : 0 < α) (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc x b) (hyx : y - x ≤ 1 / (n : ℝ) ^ β) :
    ‖riemannLiouvilleIntegral α x (caputoLeft α x f) y‖ ≤
      modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β) /
        (Real.Gamma (α + 1) * (n : ℝ) ^ (α * β)) := by
  have hcont : ContinuousOn (caputoLeft α x f) (Icc x b) :=
    (continuousOn_caputoLeft_prod hα_not_nat hf).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun _ ht ↦ ⟨⟨hx.1.trans ht.1, ht.2⟩, hx⟩
  have h1 := norm_riemannLiouvilleIntegral_le
    (M := modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β)) hα_pos hy.1 fun t ht ↦ by
    have htle : |t - x| ≤ 1 / (n : ℝ) ^ β := by
      rw [abs_of_pos (sub_pos.mpr ht.1)]
      exact (sub_le_sub_right ht.2.le x).trans hyx
    have hsub := norm_sub_le_modulusOn hcont ⟨ht.1.le, ht.2.le.trans hy.2⟩ ⟨le_rfl, hx.2⟩ htle
    rw [caputoLeft_self hα_not_nat, sub_zero] at hsub
    exact hsub
  have hpow := rpow_le_one_div_rpow_mul hn_pos hα_pos (sub_nonneg.mpr hy.1) hyx
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hM : 0 ≤ modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β) :=
    modulusOn_nonneg _ _ _ _
  calc ‖riemannLiouvilleIntegral α x (caputoLeft α x f) y‖
      ≤ modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β) *
          (y - x) ^ α / Real.Gamma (α + 1) := h1
    _ ≤ modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β) *
          (1 / (n : ℝ) ^ (α * β)) / Real.Gamma (α + 1) := by gcongr
    _ = modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β) /
          (Real.Gamma (α + 1) * (n : ℝ) ^ (α * β)) := by ring

private lemma norm_riemannLiouvilleIntegralRight_caputoRight_supNorm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α a b x y : ℝ} {f : ℝ → E}
    (hα_pos : 0 < α) (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a x) :
    ‖riemannLiouvilleIntegralRight α x (caputoRight α x f) y‖ ≤
      supNormOn (caputoRight α x f) a x * (x - a) ^ α / Real.Gamma (α + 1) := by
  have heq : riemannLiouvilleIntegralRight α x (caputoRight α x f) y =
      riemannLiouvilleIntegral α y (fun s ↦ caputoRight α x f (y + x - s)) x := by
    rw [riemannLiouvilleIntegralRight_eq_left_comp_sub α y x (caputoRight α x f) y,
      show y + x - y = x by ring]
  rw [heq]
  have hcont : ContinuousOn (caputoRight α x f) (Icc a x) :=
    (continuousOn_caputoRight_prod hα_not_nat hf).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun _ ht ↦ ⟨⟨ht.1, ht.2.trans hx.2⟩, hx⟩
  have h1 := norm_riemannLiouvilleIntegral_le
    (f := fun s ↦ caputoRight α x f (y + x - s))
    (M := supNormOn (caputoRight α x f) a x) hα_pos hy.2 fun s hs ↦
      norm_le_supNormOn hcont ⟨by linarith [hy.1, hs.2], by linarith [hs.1]⟩
  have hpow : (x - y) ^ α ≤ (x - a) ^ α :=
    Real.rpow_le_rpow (sub_nonneg.mpr hy.2) (sub_le_sub_left hy.1 x) hα_pos.le
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hS : 0 ≤ supNormOn (caputoRight α x f) a x := supNormOn_nonneg _ _ _
  exact h1.trans (by gcongr)

private lemma norm_riemannLiouvilleIntegralRight_caputoRight_modulus
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn_pos : 0 < n) {α β a b x y : ℝ} {f : ℝ → E}
    (hα_pos : 0 < α) (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b))
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a x) (hxy : x - y ≤ 1 / (n : ℝ) ^ β) :
    ‖riemannLiouvilleIntegralRight α x (caputoRight α x f) y‖ ≤
      modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β) /
        (Real.Gamma (α + 1) * (n : ℝ) ^ (α * β)) := by
  have heq : riemannLiouvilleIntegralRight α x (caputoRight α x f) y =
      riemannLiouvilleIntegral α y (fun s ↦ caputoRight α x f (y + x - s)) x := by
    rw [riemannLiouvilleIntegralRight_eq_left_comp_sub α y x (caputoRight α x f) y,
      show y + x - y = x by ring]
  rw [heq]
  have hcont : ContinuousOn (caputoRight α x f) (Icc a x) :=
    (continuousOn_caputoRight_prod hα_not_nat hf).comp
      (continuous_id.prodMk continuous_const).continuousOn
      fun _ ht ↦ ⟨⟨ht.1, ht.2.trans hx.2⟩, hx⟩
  have h1 := norm_riemannLiouvilleIntegral_le
    (f := fun s ↦ caputoRight α x f (y + x - s))
    (M := modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β)) hα_pos hy.2 fun s hs ↦ by
    have htle : |(y + x - s) - x| ≤ 1 / (n : ℝ) ^ β := by
      rw [show (y + x - s) - x = y - s by ring, abs_sub_comm, abs_of_pos (sub_pos.mpr hs.1)]
      exact (sub_le_sub_right hs.2.le y).trans hxy
    have hsub := norm_sub_le_modulusOn hcont
      ⟨by linarith [hy.1, hs.2], by linarith [hs.1]⟩ ⟨hx.1, le_rfl⟩ htle
    rw [caputoRight_self hα_not_nat, sub_zero] at hsub
    exact hsub
  have hpow := rpow_le_one_div_rpow_mul hn_pos hα_pos (sub_nonneg.mpr hy.2) hxy
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hM : 0 ≤ modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β) :=
    modulusOn_nonneg _ _ _ _
  calc ‖riemannLiouvilleIntegral α y (fun s ↦ caputoRight α x f (y + x - s)) x‖
      ≤ modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β) *
          (x - y) ^ α / Real.Gamma (α + 1) := h1
    _ ≤ modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β) *
          (1 / (n : ℝ) ^ (α * β)) / Real.Gamma (α + 1) := by gcongr
    _ = modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β) /
          (Real.Gamma (α + 1) * (n : ℝ) ^ (α * β)) := by ring

private lemma intervalNeuralNet_sub_taylor_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : ℕ} (hm : 1 ≤ m) {a b : ℝ}
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    (N : ℕ) (hN : 1 ≤ N) (f : ℝ → E) {x : ℝ} (hx : x ∈ Icc a b) :
    intervalNeuralNet m n a b f x -
        (∑ j ∈ Finset.Icc 1 (N - 1),
          (intervalNeuralNet m n a b (fun t ↦ (t - x) ^ j) x / (j.factorial : ℝ)) •
            iteratedDerivWithin j f (Icc a b) x) -
        f x =
      (intervalNeuralNetDenom m n a b x)⁻¹ •
        ∑ k ∈ Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b)),
          algebraicActivation m ((n : ℝ) * x - k) •
            (f ((k : ℝ) / n) - ∑ j ∈ Finset.range N,
              (((k : ℝ) / n - x) ^ j / (j.factorial : ℝ)) •
                iteratedDerivWithin j f (Icc a b) x) := by
  let S : Finset ℤ := Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b))
  let D : ℝ := intervalNeuralNetDenom m n a b x
  let g : ℕ → E := fun j ↦
    (intervalNeuralNet m n a b (fun t ↦ (t - x) ^ j) x / (j.factorial : ℝ)) •
      iteratedDerivWithin j f (Icc a b) x
  have hrange : Finset.range N = insert 0 (Finset.Icc 1 (N - 1)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hg0 : g 0 = f x := by dsimp [g]; simp [intervalNeuralNet_const hm n hceil (1 : ℝ) hx]
  have hsum_range : ∑ j ∈ Finset.range N, g j = f x + ∑ j ∈ Finset.Icc 1 (N - 1), g j := by
    rw [hrange, Finset.sum_insert (by simp), hg0]
  have hsub_eq : intervalNeuralNet m n a b f x -
      (∑ j ∈ Finset.Icc 1 (N - 1), g j) - f x =
      intervalNeuralNet m n a b f x - ∑ j ∈ Finset.range N, g j := by rw [hsum_range]; abel
  have hterm_eq : ∀ j : ℕ, g j = D⁻¹ • ∑ k ∈ S,
      algebraicActivation m ((n : ℝ) * x - k) •
        ((((k : ℝ) / n - x) ^ j / (j.factorial : ℝ)) •
          iteratedDerivWithin j f (Icc a b) x) := fun j ↦ by
    dsimp [g, D]
    rw [intervalNeuralNet_def, smul_eq_mul, mul_div_assoc, mul_smul]
    congr 1
    rw [intervalNeuralNetNum_def, Finset.sum_div, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, smul_smul, mul_div_assoc]
  rw [hsub_eq, intervalNeuralNet_def, intervalNeuralNetNum_def]
  simp_rw [hterm_eq]
  rw [← Finset.smul_sum, ← smul_sub]
  congr 1
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.smul_sum, ← smul_sub]

private lemma tendsto_sSup_modulusOn_right
    {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × ℝ → E} {a b : ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc a b)) :
    Tendsto (fun δ : ℝ ↦ sSup ((fun x : ℝ ↦ modulusOn (fun u ↦ F (u, x)) x b δ) '' Icc a b))
      (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF) (ε / 2) (half_pos hε)
  refine ⟨η, hη, fun δ hδ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hδ ⊢
  have hnn : 0 ≤ sSup ((fun x : ℝ ↦ modulusOn (fun u ↦ F (u, x)) x b δ) '' Icc a b) :=
    Real.sSup_nonneg <| by rintro _ ⟨x, _, rfl⟩; exact modulusOn_nonneg _ _ _ _
  have hle : sSup ((fun x : ℝ ↦ modulusOn (fun u ↦ F (u, x)) x b δ) '' Icc a b) ≤ ε / 2 := by
    refine Real.sSup_le ?_ (half_pos hε).le
    rintro _ ⟨x, hx, rfl⟩
    refine modulusOn_le (half_pos hε).le fun u hu v hv huv ↦ ?_
    rw [← dist_eq_norm]
    refine (hunif (u, x) ⟨⟨hx.1.trans hu.1, hu.2⟩, hx⟩ (v, x) ⟨⟨hx.1.trans hv.1, hv.2⟩, hx⟩ ?_).le
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
    exact max_lt (huv.trans_lt ((le_abs_self δ).trans_lt hδ)) hη
  rw [abs_of_nonneg hnn]; linarith [half_lt_self hε]

private lemma tendsto_sSup_modulusOn_left
    {E : Type*} [NormedAddCommGroup E]
    {F : ℝ × ℝ → E} {a b : ℝ} (hF : ContinuousOn F (Icc a b ×ˢ Icc a b)) :
    Tendsto (fun δ : ℝ ↦ sSup ((fun x : ℝ ↦ modulusOn (fun u ↦ F (u, x)) a x δ) '' Icc a b))
      (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF) (ε / 2) (half_pos hε)
  refine ⟨η, hη, fun δ hδ ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hδ ⊢
  have hnn : 0 ≤ sSup ((fun x : ℝ ↦ modulusOn (fun u ↦ F (u, x)) a x δ) '' Icc a b) :=
    Real.sSup_nonneg <| by rintro _ ⟨x, _, rfl⟩; exact modulusOn_nonneg _ _ _ _
  have hle : sSup ((fun x : ℝ ↦ modulusOn (fun u ↦ F (u, x)) a x δ) '' Icc a b) ≤ ε / 2 := by
    refine Real.sSup_le ?_ (half_pos hε).le
    rintro _ ⟨x, hx, rfl⟩
    refine modulusOn_le (half_pos hε).le fun u hu v hv huv ↦ ?_
    rw [← dist_eq_norm]
    refine (hunif (u, x) ⟨⟨hu.1, hu.2.trans hx.2⟩, hx⟩ (v, x) ⟨⟨hv.1, hv.2.trans hx.2⟩, hx⟩ ?_).le
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
    exact max_lt (huv.trans_lt ((le_abs_self δ).trans_lt hδ)) hη
  rw [abs_of_nonneg hnn]; linarith [half_lt_self hε]

private lemma tendsto_one_div_rpow_atTop' {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ p) atTop (𝓝 0) := by
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop
  simp_rw [one_div]
  exact tendsto_inv_atTop_zero.comp hrpow

private lemma tendsto_one_div_four_mul_sub_pow_atTop {m : ℕ} (hm : 1 ≤ m)
    {β : ℝ} (hβ : β < 1) :
    Tendsto (fun n : ℕ ↦ 1 / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)))
      atTop (𝓝 0) := by
  have hrpow : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hβ)).comp tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (1 - β) - 2) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-2 : ℝ) hrpow
  have hpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)) atTop atTop :=
    (tendsto_pow_atTop (by omega : 2 * m ≠ 0)).comp hsub
  have h4m : (0 : ℝ) < 4 * (m : ℝ) := by positivity
  have hmul : Tendsto (fun n : ℕ ↦ 4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))
      atTop atTop :=
    Tendsto.const_mul_atTop h4m hpow
  simp_rw [one_div]
  exact tendsto_inv_atTop_zero.comp hmul

private lemma tendsto_sum_atTop_zero {ι : Type*} (s : Finset ι) (g : ι → ℕ → ℝ)
    (hg : ∀ i ∈ s, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ s, g i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 := hg a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simpa using h1.add h2

end FractionalHelpers

/-! ### Arbitrary-Order Caputo Fractional Neural Network Approximation Theorems -/

section CaputoApproximation

/-- Pointwise Banach-space Caputo fractional approximation rate with Taylor-polynomial subtraction
for order $\alpha > 0$, $\alpha \notin \mathbb{N}$, $N = \lceil \alpha \rceil$,
$f \in C^N([a, b], E)$, $0 < \beta < 1$, $m \ge 1$, $n^{1 - \beta} > 2$,
$\lceil na \rceil \le \lfloor nb \rfloor$, and $x \in [a, b]$. -/
theorem norm_intervalNeuralNet_sub_taylor_le_caputo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m n : ℕ} (hm : 1 ≤ m) {a b α β : ℝ}
    (hα_pos : 0 < α) (hα_not_nat : α ≠ (Nat.ceil α : ℝ)) (hβ_lt : β < 1)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - β))
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    {f : ℝ → E} (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    ‖intervalNeuralNet m n a b f x -
        (∑ j ∈ Finset.Icc 1 (Nat.ceil α - 1),
          (intervalNeuralNet m n a b (fun t ↦ (t - x) ^ j) x / (j.factorial : ℝ)) •
            iteratedDerivWithin j f (Icc a b) x) -
        f x‖ ≤
      (2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) / Real.Gamma (α + 1)) *
        ((modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β) +
          modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β)) / (n : ℝ) ^ (α * β) +
        (1 / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) *
          (supNormOn (caputoRight α x f) a x * (x - a) ^ α +
           supNormOn (caputoLeft α x f) x b * (b - x) ^ α)) := by
  classical
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_two (nat_pos_of_two_lt_rpow hβ_lt hn)
  have hN_pos : 1 ≤ Nat.ceil α := Nat.ceil_pos.mpr hα_pos
  let S : Finset ℤ := Finset.Icc (Int.ceil ((n : ℝ) * a)) (Int.floor ((n : ℝ) * b))
  let R : ℤ → E := fun k ↦ f ((k : ℝ) / n) -
    ∑ j ∈ Finset.range (Nat.ceil α),
      (((k : ℝ) / n - x) ^ j / (j.factorial : ℝ)) • iteratedDerivWithin j f (Icc a b) x
  have hdef := intervalNeuralNet_sub_taylor_eq hm hceil (Nat.ceil α) hN_pos f hx
  have hpos : 0 < intervalNeuralNetDenom m n a b x := by
    rw [intervalNeuralNetDenom_def]
    exact sum_algebraicActivation_pos hm n hceil hx
  have hinv := (inv_sum_algebraicActivation_lt hm n hceil hx).le
  rw [← intervalNeuralNetDenom_def, one_div] at hinv
  have hnorm_eq : ‖intervalNeuralNet m n a b f x -
      (∑ j ∈ Finset.Icc 1 (Nat.ceil α - 1),
        (intervalNeuralNet m n a b (fun t ↦ (t - x) ^ j) x / (j.factorial : ℝ)) •
          iteratedDerivWithin j f (Icc a b) x) -
      f x‖ ≤
      2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
        ‖∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) • R k‖ := by
    rw [hdef, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
  let SL : Finset ℤ := S.filter fun k ↦ k ≤ Int.floor ((n : ℝ) * x)
  let SR : Finset ℤ := S.filter fun k ↦ ¬ (k ≤ Int.floor ((n : ℝ) * x))
  have hsplit : ∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) • R k =
      (∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) • R k) +
      (∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) • R k) :=
    (Finset.sum_filter_add_sum_filter_not S (fun k ↦ k ≤ Int.floor ((n : ℝ) * x))
      (fun k ↦ algebraicActivation m ((n : ℝ) * x - k) • R k)).symm
  have hnorm_split : ‖∑ k ∈ S, algebraicActivation m ((n : ℝ) * x - k) • R k‖ ≤
      (∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) * ‖R k‖) +
      (∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) * ‖R k‖) := by
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (algebraicActivation_nonneg hm _)]
    · refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [norm_smul, Real.norm_of_nonneg (algebraicActivation_nonneg hm _)]
  have hG_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hSL_bound : ∑ k ∈ SL, algebraicActivation m ((n : ℝ) * x - k) * ‖R k‖ ≤
      modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β) /
        (Real.Gamma (α + 1) * (n : ℝ) ^ (α * β)) +
      (supNormOn (caputoRight α x f) a x * (x - a) ^ α / Real.Gamma (α + 1)) /
        (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)) := by
    have hC₁ : 0 ≤ modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β) /
        (Real.Gamma (α + 1) * (n : ℝ) ^ (α * β)) := by
      have := modulusOn_nonneg (caputoRight α x f) a x (1 / (n : ℝ) ^ β)
      positivity
    have hC₂ : 0 ≤ supNormOn (caputoRight α x f) a x * (x - a) ^ α / Real.Gamma (α + 1) := by
      have h1 := supNormOn_nonneg (caputoRight α x f) a x
      have h2 := Real.rpow_nonneg (sub_nonneg.mpr hx.1) α
      positivity
    refine sum_mul_activation_one_sided_left hm hn ((n : ℝ) * x) SL (fun k ↦ ‖R k‖)
      hC₁ hC₂ (fun k hk hle ↦ ?_) (fun k hk _ ↦ ?_)
    · rw [Finset.mem_filter] at hk
      have hk_mem : (k : ℝ) / (n : ℝ) ∈ Icc a b :=
        (div_mem_Icc_iff_mem_Icc hn_pos k).mpr hk.1
      have hkx : (k : ℝ) / (n : ℝ) ≤ x := by
        rw [div_le_iff₀ hn_rpos, mul_comm]
        exact (Int.cast_le.mpr hk.2).trans (Int.floor_le ((n : ℝ) * x))
      have hnn : 0 ≤ (n : ℝ) * x - (k : ℝ) := by
        have h1 := (div_le_iff₀ hn_rpos).mp hkx
        linarith
      have hxy : x - (k : ℝ) / (n : ℝ) ≤ 1 / (n : ℝ) ^ β := by
        have habs := abs_sub_div_le_one_div_rpow hn_pos k (by rwa [abs_of_nonneg hnn])
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hkx)] at habs
      dsimp [R]
      rw [sub_taylor_eq_riemannLiouvilleIntegralRight_of_le hα_pos hf hx ⟨hk_mem.1, hkx⟩]
      exact norm_riemannLiouvilleIntegralRight_caputoRight_modulus hn_pos hα_pos hα_not_nat
        hf hx ⟨hk_mem.1, hkx⟩ hxy
    · rw [Finset.mem_filter] at hk
      have hk_mem : (k : ℝ) / (n : ℝ) ∈ Icc a b :=
        (div_mem_Icc_iff_mem_Icc hn_pos k).mpr hk.1
      have hkx : (k : ℝ) / (n : ℝ) ≤ x := by
        rw [div_le_iff₀ hn_rpos, mul_comm]
        exact (Int.cast_le.mpr hk.2).trans (Int.floor_le ((n : ℝ) * x))
      dsimp [R]
      rw [sub_taylor_eq_riemannLiouvilleIntegralRight_of_le hα_pos hf hx ⟨hk_mem.1, hkx⟩]
      exact norm_riemannLiouvilleIntegralRight_caputoRight_supNorm hα_pos hα_not_nat
        hf hx ⟨hk_mem.1, hkx⟩
  have hSR_bound : ∑ k ∈ SR, algebraicActivation m ((n : ℝ) * x - k) * ‖R k‖ ≤
      modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β) /
        (Real.Gamma (α + 1) * (n : ℝ) ^ (α * β)) +
      (supNormOn (caputoLeft α x f) x b * (b - x) ^ α / Real.Gamma (α + 1)) /
        (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)) := by
    have hD₁ : 0 ≤ modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β) /
        (Real.Gamma (α + 1) * (n : ℝ) ^ (α * β)) := by
      have := modulusOn_nonneg (caputoLeft α x f) x b (1 / (n : ℝ) ^ β)
      positivity
    have hD₂ : 0 ≤ supNormOn (caputoLeft α x f) x b * (b - x) ^ α / Real.Gamma (α + 1) := by
      have h1 := supNormOn_nonneg (caputoLeft α x f) x b
      have h2 := Real.rpow_nonneg (sub_nonneg.mpr hx.2) α
      positivity
    refine sum_mul_activation_one_sided_right hm hn ((n : ℝ) * x) SR (fun k ↦ ‖R k‖)
      hD₁ hD₂ (fun k hk hle ↦ ?_) (fun k hk _ ↦ ?_)
    · rw [Finset.mem_filter] at hk
      have hk_mem : (k : ℝ) / (n : ℝ) ∈ Icc a b :=
        (div_mem_Icc_iff_mem_Icc hn_pos k).mpr hk.1
      have hxk : x ≤ (k : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_rpos, mul_comm]
        have hlt : Int.floor ((n : ℝ) * x) < k := lt_of_not_ge hk.2
        have h1 : (n : ℝ) * x < (Int.floor ((n : ℝ) * x) : ℝ) + 1 :=
          Int.lt_floor_add_one ((n : ℝ) * x)
        have h2 : (Int.floor ((n : ℝ) * x) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        linarith
      have hnp : (n : ℝ) * x - (k : ℝ) ≤ 0 := by
        have h1 := (le_div_iff₀ hn_rpos).mp hxk
        linarith
      have hyx : (k : ℝ) / (n : ℝ) - x ≤ 1 / (n : ℝ) ^ β := by
        have habs := abs_sub_div_le_one_div_rpow hn_pos k
          (by rwa [abs_of_nonpos hnp, neg_sub])
        rwa [abs_of_nonneg (sub_nonneg.mpr hxk)] at habs
      dsimp [R]
      rw [sub_taylor_eq_riemannLiouvilleIntegral_of_le hα_pos hf hx ⟨hxk, hk_mem.2⟩]
      exact norm_riemannLiouvilleIntegral_caputoLeft_modulus hn_pos hα_pos hα_not_nat
        hf hx ⟨hxk, hk_mem.2⟩ hyx
    · rw [Finset.mem_filter] at hk
      have hk_mem : (k : ℝ) / (n : ℝ) ∈ Icc a b :=
        (div_mem_Icc_iff_mem_Icc hn_pos k).mpr hk.1
      have hxk : x ≤ (k : ℝ) / (n : ℝ) := by
        rw [le_div_iff₀ hn_rpos, mul_comm]
        have hlt : Int.floor ((n : ℝ) * x) < k := lt_of_not_ge hk.2
        have h1 : (n : ℝ) * x < (Int.floor ((n : ℝ) * x) : ℝ) + 1 :=
          Int.lt_floor_add_one ((n : ℝ) * x)
        have h2 : (Int.floor ((n : ℝ) * x) : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        linarith
      dsimp [R]
      rw [sub_taylor_eq_riemannLiouvilleIntegral_of_le hα_pos hf hx ⟨hxk, hk_mem.2⟩]
      exact norm_riemannLiouvilleIntegral_caputoLeft_supNorm hα_pos hα_not_nat
        hf hx ⟨hxk, hk_mem.2⟩
  have h2m_nn : 0 ≤ 2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) := by positivity
  have htot := hnorm_eq.trans
    (mul_le_mul_of_nonneg_left (hnorm_split.trans (add_le_add hSL_bound hSR_bound)) h2m_nn)
  refine htot.trans_eq ?_
  ring

/-- Pointwise Banach-space Caputo fractional approximation rate when all intermediate derivatives
$f_{[a, b]}^{(j)}(x)$ vanish for $1 \le j \le \lceil \alpha \rceil - 1$. -/
theorem norm_intervalNeuralNet_sub_le_caputo_of_deriv_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m n : ℕ} (hm : 1 ≤ m) {a b α β : ℝ}
    (hα_pos : 0 < α) (hα_not_nat : α ≠ (Nat.ceil α : ℝ)) (hβ_lt : β < 1)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - β))
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    {f : ℝ → E} (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b)
    (hzero : ∀ j ∈ Finset.Icc 1 (Nat.ceil α - 1), iteratedDerivWithin j f (Icc a b) x = 0) :
    ‖intervalNeuralNet m n a b f x - f x‖ ≤
      (2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) / Real.Gamma (α + 1)) *
        ((modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β) +
          modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β)) / (n : ℝ) ^ (α * β) +
        (1 / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) *
          (supNormOn (caputoRight α x f) a x * (x - a) ^ α +
           supNormOn (caputoLeft α x f) x b * (b - x) ^ α)) := by
  have h := norm_intervalNeuralNet_sub_taylor_le_caputo
    hm hα_pos hα_not_nat hβ_lt hn hceil hf hx
  have hsum_zero : (∑ j ∈ Finset.Icc 1 (Nat.ceil α - 1),
      (intervalNeuralNet m n a b (fun t ↦ (t - x) ^ j) x / (j.factorial : ℝ)) •
        iteratedDerivWithin j f (Icc a b) x) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by rw [hzero j hj, smul_zero]
  rwa [hsum_zero, sub_zero] at h

/-- General pointwise Banach-space Caputo fractional approximation rate for order $\alpha > 0$,
$\alpha \notin \mathbb{N}$, $N = \lceil \alpha \rceil$, $f \in C^N([a, b], E)$, $0 < \beta < 1$,
$m \ge 1$, $n^{1 - \beta} > 2$, $\lceil na \rceil \le \lfloor nb \rfloor$, and $x \in [a, b]$. -/
theorem norm_intervalNeuralNet_sub_le_caputo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m n : ℕ} (hm : 1 ≤ m) {a b α β : ℝ}
    (hα_pos : 0 < α) (hα_not_nat : α ≠ (Nat.ceil α : ℝ)) (hβ_lt : β < 1)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - β))
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    {f : ℝ → E} (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    ‖intervalNeuralNet m n a b f x - f x‖ ≤
      2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
        ((∑ j ∈ Finset.Icc 1 (Nat.ceil α - 1),
          (‖iteratedDerivWithin j f (Icc a b) x‖ / (j.factorial : ℝ)) *
            (1 / (n : ℝ) ^ (β * j) +
              (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)))) +
        (1 / Real.Gamma (α + 1)) *
          ((modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β) +
            modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β)) / (n : ℝ) ^ (α * β) +
          (1 / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) *
            (supNormOn (caputoRight α x f) a x * (x - a) ^ α +
             supNormOn (caputoLeft α x f) x b * (b - x) ^ α))) := by
  let T : E := ∑ j ∈ Finset.Icc 1 (Nat.ceil α - 1),
    (intervalNeuralNet m n a b (fun t ↦ (t - x) ^ j) x / (j.factorial : ℝ)) •
      iteratedDerivWithin j f (Icc a b) x
  have hsplit : intervalNeuralNet m n a b f x - f x =
      (intervalNeuralNet m n a b f x - T - f x) + T := by
    abel
  have hpos : 0 < intervalNeuralNetDenom m n a b x := by
    rw [intervalNeuralNetDenom_def]
    exact sum_algebraicActivation_pos hm n hceil hx
  have hinv := (inv_sum_algebraicActivation_lt hm n hceil hx).le
  rw [← intervalNeuralNetDenom_def, one_div] at hinv
  have h2m_nn : 0 ≤ 2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) := by positivity
  have hT_le : ‖T‖ ≤ 2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
      ∑ j ∈ Finset.Icc 1 (Nat.ceil α - 1),
        (‖iteratedDerivWithin j f (Icc a b) x‖ / (j.factorial : ℝ)) *
          (1 / (n : ℝ) ^ (β * j) +
            (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    have hj_pos : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hfact_pos : (0 : ℝ) < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
    have hterm_norm :
        ‖(intervalNeuralNet m n a b (fun t ↦ (t - x) ^ j) x / (j.factorial : ℝ)) •
          iteratedDerivWithin j f (Icc a b) x‖ =
        (‖iteratedDerivWithin j f (Icc a b) x‖ / (j.factorial : ℝ)) *
          |intervalNeuralNet m n a b (fun t ↦ (t - x) ^ j) x| := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hfact_pos]
      ring
    have hop_le : |intervalNeuralNet m n a b (fun t ↦ (t - x) ^ j) x| ≤
        2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
          (1 / (n : ℝ) ^ (β * j) +
            (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) := by
      rw [intervalNeuralNet_def, smul_eq_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
      exact mul_le_mul hinv (abs_intervalNeuralNetNum_sub_pow_le hm hj_pos hβ_lt hn hx)
        (abs_nonneg _) h2m_nn
    rw [hterm_norm]
    calc (‖iteratedDerivWithin j f (Icc a b) x‖ / (j.factorial : ℝ)) *
          |intervalNeuralNet m n a b (fun t ↦ (t - x) ^ j) x|
        ≤ (‖iteratedDerivWithin j f (Icc a b) x‖ / (j.factorial : ℝ)) *
            (2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
              (1 / (n : ℝ) ^ (β * j) +
                (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)))) :=
          mul_le_mul_of_nonneg_left hop_le (by positivity)
      _ = 2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
            ((‖iteratedDerivWithin j f (Icc a b) x‖ / (j.factorial : ℝ)) *
              (1 / (n : ℝ) ^ (β * j) +
                (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)))) := by
          ring
  have hrem := norm_intervalNeuralNet_sub_taylor_le_caputo
    hm hα_pos hα_not_nat hβ_lt hn hceil hf hx
  have hcomb : ‖intervalNeuralNet m n a b f x - f x‖ ≤
      ‖intervalNeuralNet m n a b f x - T - f x‖ + ‖T‖ := by
    rw [hsplit]
    exact norm_add_le _ _
  calc ‖intervalNeuralNet m n a b f x - f x‖
      ≤ ‖intervalNeuralNet m n a b f x - T - f x‖ + ‖T‖ := hcomb
    _ ≤ (2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) / Real.Gamma (α + 1)) *
          ((modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β) +
            modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β)) / (n : ℝ) ^ (α * β) +
          (1 / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) *
            (supNormOn (caputoRight α x f) a x * (x - a) ^ α +
             supNormOn (caputoLeft α x f) x b * (b - x) ^ α)) +
        2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
          ∑ j ∈ Finset.Icc 1 (Nat.ceil α - 1),
            (‖iteratedDerivWithin j f (Icc a b) x‖ / (j.factorial : ℝ)) *
              (1 / (n : ℝ) ^ (β * j) +
                (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) :=
        add_le_add hrem hT_le
    _ = _ := by ring

/-- Uniform Banach-space Caputo fractional approximation rate on $[a, b]$ for order $\alpha > 0$,
$\alpha \notin \mathbb{N}$, $N = \lceil \alpha \rceil$, $f \in C^N([a, b], E)$, $0 < \beta < 1$,
$m \ge 1$, $n^{1 - \beta} > 2$, and $\lceil na \rceil \le \lfloor nb \rfloor$. -/
theorem supNormOn_intervalNeuralNet_sub_le_caputo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m n : ℕ} (hm : 1 ≤ m) {a b α β : ℝ}
    (hα_pos : 0 < α) (hα_not_nat : α ≠ (Nat.ceil α : ℝ)) (hβ_lt : β < 1)
    (hn : (2 : ℝ) < (n : ℝ) ^ (1 - β))
    (hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b))
    {f : ℝ → E} (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b)) :
    supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b ≤
      2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
        ((∑ j ∈ Finset.Icc 1 (Nat.ceil α - 1),
          (supNormOn (iteratedDerivWithin j f (Icc a b)) a b / (j.factorial : ℝ)) *
            (1 / (n : ℝ) ^ (β * j) +
              (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)))) +
        (1 / Real.Gamma (α + 1)) *
          ((sSup ((fun x : ℝ ↦ modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β)) '' Icc a b) +
            sSup ((fun x : ℝ ↦ modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β)) '' Icc a b)) /
            (n : ℝ) ^ (α * β) +
          ((b - a) ^ α / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) *
            (sSup ((fun x : ℝ ↦ supNormOn (caputoRight α x f) a x) '' Icc a b) +
             sSup ((fun x : ℝ ↦ supNormOn (caputoLeft α x f) x b) '' Icc a b)))) := by
  have hn_pos : 0 < n := lt_of_lt_of_le Nat.zero_lt_two (nat_pos_of_two_lt_rpow hβ_lt hn)
  have hn_rpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hab : a ≤ b := by
    have h1 : (n : ℝ) * a ≤ (Int.ceil ((n : ℝ) * a) : ℝ) := Int.le_ceil _
    have h2 : (Int.ceil ((n : ℝ) * a) : ℝ) ≤ (Int.floor ((n : ℝ) * b) : ℝ) :=
      Int.cast_le.mpr hceil
    have h3 : (Int.floor ((n : ℝ) * b) : ℝ) ≤ (n : ℝ) * b := Int.floor_le _
    exact le_of_mul_le_mul_left (h1.trans (h2.trans h3)) hn_rpos
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hr2 : 0 < (n : ℝ) ^ (1 - β) - 2 := sub_pos.mpr hn
  have hG : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hSmodR_nn :
      0 ≤ sSup ((fun x : ℝ ↦ modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β)) '' Icc a b) :=
    Real.sSup_nonneg <| by rintro _ ⟨x, _, rfl⟩; exact modulusOn_nonneg _ _ _ _
  have hSmodL_nn :
      0 ≤ sSup ((fun x : ℝ ↦ modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β)) '' Icc a b) :=
    Real.sSup_nonneg <| by rintro _ ⟨x, _, rfl⟩; exact modulusOn_nonneg _ _ _ _
  have hSsupR_nn : 0 ≤ sSup ((fun x : ℝ ↦ supNormOn (caputoRight α x f) a x) '' Icc a b) :=
    Real.sSup_nonneg <| by rintro _ ⟨x, _, rfl⟩; exact supNormOn_nonneg _ _ _
  have hSsupL_nn : 0 ≤ sSup ((fun x : ℝ ↦ supNormOn (caputoLeft α x f) x b) '' Icc a b) :=
    Real.sSup_nonneg <| by rintro _ ⟨x, _, rfl⟩; exact supNormOn_nonneg _ _ _
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 (Nat.ceil α - 1),
      (supNormOn (iteratedDerivWithin j f (Icc a b)) a b / (j.factorial : ℝ)) *
        (1 / (n : ℝ) ^ (β * j) +
          (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) :=
    Finset.sum_nonneg fun j _ ↦ by
      have := supNormOn_nonneg (iteratedDerivWithin j f (Icc a b)) a b
      positivity
  have hC_nn : 0 ≤ 2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
      ((∑ j ∈ Finset.Icc 1 (Nat.ceil α - 1),
        (supNormOn (iteratedDerivWithin j f (Icc a b)) a b / (j.factorial : ℝ)) *
          (1 / (n : ℝ) ^ (β * j) +
            (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)))) +
      (1 / Real.Gamma (α + 1)) *
        ((sSup ((fun x : ℝ ↦ modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β)) '' Icc a b) +
          sSup ((fun x : ℝ ↦ modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β)) '' Icc a b)) /
          (n : ℝ) ^ (α * β) +
        ((b - a) ^ α / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) *
          (sSup ((fun x : ℝ ↦ supNormOn (caputoRight α x f) a x) '' Icc a b) +
           sSup ((fun x : ℝ ↦ supNormOn (caputoLeft α x f) x b) '' Icc a b)))) := by
    have hba_α : 0 ≤ (b - a) ^ α := Real.rpow_nonneg hba α
    positivity
  refine supNormOn_le hC_nn fun x hx ↦ ?_
  have hpt := norm_intervalNeuralNet_sub_le_caputo hm hα_pos hα_not_nat hβ_lt hn hceil hf hx
  have h2m_nn : 0 ≤ 2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) := by positivity
  have hsum_le :
      (∑ j ∈ Finset.Icc 1 (Nat.ceil α - 1),
        (‖iteratedDerivWithin j f (Icc a b) x‖ / (j.factorial : ℝ)) *
          (1 / (n : ℝ) ^ (β * j) +
            (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)))) ≤
      ∑ j ∈ Finset.Icc 1 (Nat.ceil α - 1),
        (supNormOn (iteratedDerivWithin j f (Icc a b)) a b / (j.factorial : ℝ)) *
          (1 / (n : ℝ) ^ (β * j) +
            (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_le : j ≤ Nat.ceil α := (Finset.mem_Icc.mp hj).2.trans (Nat.sub_le _ _)
    have hder := norm_iteratedDerivWithin_le_supNormOn hj_le hf hx
    have hfac_nn : 0 ≤ 1 / (n : ℝ) ^ (β * j) +
        (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)) := by positivity
    gcongr
  have hmodR_le : modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β) ≤
      sSup ((fun y : ℝ ↦ modulusOn (caputoRight α y f) a y (1 / (n : ℝ) ^ β)) '' Icc a b) :=
    le_csSup (bddAbove_modulusOn_caputoRight hα_not_nat hf _) ⟨x, hx, rfl⟩
  have hmodL_le : modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β) ≤
      sSup ((fun y : ℝ ↦ modulusOn (caputoLeft α y f) y b (1 / (n : ℝ) ^ β)) '' Icc a b) :=
    le_csSup (bddAbove_modulusOn_caputoLeft hα_not_nat hf _) ⟨x, hx, rfl⟩
  have hsupR_le : supNormOn (caputoRight α x f) a x ≤
      sSup ((fun y : ℝ ↦ supNormOn (caputoRight α y f) a y) '' Icc a b) :=
    le_csSup (bddAbove_supNormOn_caputoRight_of_contDiffOn hα_not_nat hf) ⟨x, hx, rfl⟩
  have hsupL_le : supNormOn (caputoLeft α x f) x b ≤
      sSup ((fun y : ℝ ↦ supNormOn (caputoLeft α y f) y b) '' Icc a b) :=
    le_csSup (bddAbove_supNormOn_caputoLeft_of_contDiffOn hα_not_nat hf) ⟨x, hx, rfl⟩
  have hxa_nn : 0 ≤ (x - a) ^ α := Real.rpow_nonneg (sub_nonneg.mpr hx.1) α
  have hbx_nn : 0 ≤ (b - x) ^ α := Real.rpow_nonneg (sub_nonneg.mpr hx.2) α
  have hxa_le : (x - a) ^ α ≤ (b - a) ^ α :=
    Real.rpow_le_rpow (sub_nonneg.mpr hx.1) (sub_le_sub_right hx.2 a) hα_pos.le
  have hbx_le : (b - x) ^ α ≤ (b - a) ^ α :=
    Real.rpow_le_rpow (sub_nonneg.mpr hx.2) (sub_le_sub_left hx.1 b) hα_pos.le
  have htail_inner :
      supNormOn (caputoRight α x f) a x * (x - a) ^ α +
        supNormOn (caputoLeft α x f) x b * (b - x) ^ α ≤
      (b - a) ^ α *
        (sSup ((fun y : ℝ ↦ supNormOn (caputoRight α y f) a y) '' Icc a b) +
         sSup ((fun y : ℝ ↦ supNormOn (caputoLeft α y f) y b) '' Icc a b)) := by
    have hSR_nn : 0 ≤ supNormOn (caputoRight α x f) a x := supNormOn_nonneg _ _ _
    have hSL_nn : 0 ≤ supNormOn (caputoLeft α x f) x b := supNormOn_nonneg _ _ _
    calc supNormOn (caputoRight α x f) a x * (x - a) ^ α +
          supNormOn (caputoLeft α x f) x b * (b - x) ^ α
        ≤ sSup ((fun y : ℝ ↦ supNormOn (caputoRight α y f) a y) '' Icc a b) * (b - a) ^ α +
          sSup ((fun y : ℝ ↦ supNormOn (caputoLeft α y f) y b) '' Icc a b) * (b - a) ^ α :=
            add_le_add (mul_le_mul hsupR_le hxa_le hxa_nn hSsupR_nn)
              (mul_le_mul hsupL_le hbx_le hbx_nn hSsupL_nn)
      _ = (b - a) ^ α *
            (sSup ((fun y : ℝ ↦ supNormOn (caputoRight α y f) a y) '' Icc a b) +
             sSup ((fun y : ℝ ↦ supNormOn (caputoLeft α y f) y b) '' Icc a b)) := by ring
  refine hpt.trans (mul_le_mul_of_nonneg_left (add_le_add hsum_le ?_) h2m_nn)
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
  · exact div_le_div_of_nonneg_right (add_le_add hmodR_le hmodL_le) (by positivity)
  · calc (1 / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) *
          (supNormOn (caputoRight α x f) a x * (x - a) ^ α +
           supNormOn (caputoLeft α x f) x b * (b - x) ^ α)
        ≤ (1 / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) *
            ((b - a) ^ α *
              (sSup ((fun y : ℝ ↦ supNormOn (caputoRight α y f) a y) '' Icc a b) +
               sSup ((fun y : ℝ ↦ supNormOn (caputoLeft α y f) y b) '' Icc a b))) :=
          mul_le_mul_of_nonneg_left htail_inner (by positivity)
      _ = ((b - a) ^ α / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) *
            (sSup ((fun y : ℝ ↦ supNormOn (caputoRight α y f) a y) '' Icc a b) +
             sSup ((fun y : ℝ ↦ supNormOn (caputoLeft α y f) y b) '' Icc a b)) := by ring

/-- Uniform Banach-space Caputo fractional convergence $\|A_n(f) - f\|_{\infty, [a, b]} \to 0$ as
$n \to \infty$ for $a < b$, $\alpha > 0$, $\alpha \notin \mathbb{N}$, $0 < \beta < 1$, $m \ge 1$,
and $f \in C^{\lceil \alpha \rceil}([a, b], E)$. -/
theorem tendsto_supNormOn_intervalNeuralNet_sub_caputo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (hm : 1 ≤ m) {a b α β : ℝ} (hab : a < b)
    (hα_pos : 0 < α) (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hβ_pos : 0 < β) (hβ_lt : β < 1)
    {f : ℝ → E} (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b)) :
    Tendsto (fun n : ℕ ↦ supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b)
      atTop (𝓝 0) := by
  let SR_sup : ℝ := sSup ((fun x : ℝ ↦ supNormOn (caputoRight α x f) a x) '' Icc a b)
  let SL_sup : ℝ := sSup ((fun x : ℝ ↦ supNormOn (caputoLeft α x f) x b) '' Icc a b)
  let B : ℕ → ℝ := fun n ↦
    2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))) *
      ((∑ j ∈ Finset.Icc 1 (Nat.ceil α - 1),
        (supNormOn (iteratedDerivWithin j f (Icc a b)) a b / (j.factorial : ℝ)) *
          (1 / (n : ℝ) ^ (β * j) +
            (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)))) +
      (1 / Real.Gamma (α + 1)) *
        ((sSup ((fun x : ℝ ↦ modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β)) '' Icc a b) +
          sSup ((fun x : ℝ ↦ modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β)) '' Icc a b)) /
          (n : ℝ) ^ (α * β) +
        ((b - a) ^ α / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) *
          (SR_sup + SL_sup)))
  have hlim_sum : Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.Icc 1 (Nat.ceil α - 1),
      (supNormOn (iteratedDerivWithin j f (Icc a b)) a b / (j.factorial : ℝ)) *
        (1 / (n : ℝ) ^ (β * j) +
          (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))))
      atTop (𝓝 0) := by
    refine tendsto_sum_atTop_zero _ _ fun j hj ↦ ?_
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hj).1
    have h1 := tendsto_one_div_rpow_atTop' (mul_pos hβ_pos hj_pos)
    have h2 : Tendsto (fun n : ℕ ↦
        (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_four_mul_sub_pow_atTop hm hβ_lt).const_mul ((b - a) ^ j)
    simpa using (h1.add h2).const_mul
      (supNormOn (iteratedDerivWithin j f (Icc a b)) a b / (j.factorial : ℝ))
  have hlim_modR : Tendsto (fun n : ℕ ↦
      sSup ((fun x : ℝ ↦ modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β)) '' Icc a b))
      atTop (𝓝 0) :=
    (tendsto_sSup_modulusOn_left (continuousOn_caputoRight_prod hα_not_nat hf)).comp
      (tendsto_one_div_rpow_atTop' hβ_pos)
  have hlim_modL : Tendsto (fun n : ℕ ↦
      sSup ((fun x : ℝ ↦ modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β)) '' Icc a b))
      atTop (𝓝 0) :=
    (tendsto_sSup_modulusOn_right (continuousOn_caputoLeft_prod hα_not_nat hf)).comp
      (tendsto_one_div_rpow_atTop' hβ_pos)
  have hlim_mod_div : Tendsto (fun n : ℕ ↦
      (sSup ((fun x : ℝ ↦ modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β)) '' Icc a b) +
        sSup ((fun x : ℝ ↦ modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β)) '' Icc a b)) /
        (n : ℝ) ^ (α * β)) atTop (𝓝 0) := by
    have hadd : Tendsto (fun n : ℕ ↦
        sSup ((fun x : ℝ ↦ modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β)) '' Icc a b) +
        sSup ((fun x : ℝ ↦ modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β)) '' Icc a b))
        atTop (𝓝 0) := by simpa using hlim_modR.add hlim_modL
    simpa [div_eq_mul_inv] using hadd.mul (tendsto_one_div_rpow_atTop' (mul_pos hα_pos hβ_pos))
  have hlim_tail : Tendsto (fun n : ℕ ↦
      ((b - a) ^ α / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) *
        (SR_sup + SL_sup)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦
        (b - a) ^ α / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_one_div_four_mul_sub_pow_atTop hm hβ_lt).const_mul ((b - a) ^ α)
    simpa using h1.mul_const (SR_sup + SL_sup)
  have hlim_B : Tendsto B atTop (𝓝 0) := by
    have htot : Tendsto (fun n : ℕ ↦
        (∑ j ∈ Finset.Icc 1 (Nat.ceil α - 1),
          (supNormOn (iteratedDerivWithin j f (Icc a b)) a b / (j.factorial : ℝ)) *
            (1 / (n : ℝ) ^ (β * j) +
              (b - a) ^ j / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m)))) +
        (1 / Real.Gamma (α + 1)) *
          ((sSup ((fun x : ℝ ↦ modulusOn (caputoRight α x f) a x (1 / (n : ℝ) ^ β)) '' Icc a b) +
            sSup ((fun x : ℝ ↦ modulusOn (caputoLeft α x f) x b (1 / (n : ℝ) ^ β)) '' Icc a b)) /
            (n : ℝ) ^ (α * β) +
          ((b - a) ^ α / (4 * (m : ℝ) * ((n : ℝ) ^ (1 - β) - 2) ^ (2 * m))) *
            (SR_sup + SL_sup))) atTop (𝓝 0) := by
      simpa using hlim_sum.add ((hlim_mod_div.add hlim_tail).const_mul (1 / Real.Gamma (α + 1)))
    simpa [B] using htot.const_mul (2 * (1 + (4 : ℝ) ^ m) ^ (1 / (2 * (m : ℝ))))
  have hev_rpow : ∀ᶠ n : ℕ in atTop, (2 : ℝ) < (n : ℝ) ^ (1 - β) :=
    ((tendsto_rpow_atTop (sub_pos.mpr hβ_lt)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop 2)
  obtain ⟨N₀, hN₀⟩ := exists_nat_ceil_le_floor hab
  have hev_le : ∀ᶠ n : ℕ in atTop,
      supNormOn (fun x ↦ intervalNeuralNet m n a b f x - f x) a b ≤ B n := by
    filter_upwards [hev_rpow, eventually_ge_atTop N₀] with n hn_rpow hn_N₀
    exact supNormOn_intervalNeuralNet_sub_le_caputo hm hα_pos hα_not_nat hβ_lt hn_rpow
      (hN₀ n hn_N₀) hf
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim_B (Eventually.of_forall fun _ ↦ supNormOn_nonneg _ _ _) hev_le

/-- Pointwise Banach-space Caputo fractional convergence $\lim_{n \to \infty} A_n(f, x) = f(x)$
for $a < b$, $\alpha > 0$, $\alpha \notin \mathbb{N}$, $0 < \beta < 1$, $m \ge 1$,
$f \in C^{\lceil \alpha \rceil}([a, b], E)$, and $x \in [a, b]$. -/
theorem tendsto_intervalNeuralNet_caputo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {m : ℕ} (hm : 1 ≤ m) {a b α β : ℝ} (hab : a < b)
    (hα_pos : 0 < α) (hα_not_nat : α ≠ (Nat.ceil α : ℝ))
    (hβ_pos : 0 < β) (hβ_lt : β < 1)
    {f : ℝ → E} (hf : ContDiffOn ℝ (Nat.ceil α) f (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    Tendsto (fun n : ℕ ↦ intervalNeuralNet m n a b f x) atTop (𝓝 (f x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hf_cont : ContinuousOn f (Icc a b) := hf.continuousOn
  have hcont : ∀ n : ℕ, ContinuousOn (fun y ↦ intervalNeuralNet m n a b f y - f y) (Icc a b) :=
    fun n ↦ by
      by_cases hceil : Int.ceil ((n : ℝ) * a) ≤ Int.floor ((n : ℝ) * b)
      · exact (continuousOn_intervalNeuralNet hm n hceil f).sub hf_cont
      · have hemp := Finset.Icc_eq_empty hceil
        have hzero : (fun y ↦ intervalNeuralNet m n a b f y - f y) = fun y ↦ -f y := by
          ext y; simp [intervalNeuralNet_def, intervalNeuralNetNum_def, hemp]
        rw [hzero]; exact hf_cont.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_supNormOn_intervalNeuralNet_sub_caputo hm hab hα_pos hα_not_nat hβ_pos hβ_lt hf)
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Eventually.of_forall fun n ↦ norm_le_supNormOn (hcont n) hx)

end CaputoApproximation

end Papers.arxiv_2202_07425
