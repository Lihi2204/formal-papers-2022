module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miranda Christ, Mihalis Yannakakis, "The
   Smoothed Complexity of Policy Iteration for Markov Decision Processes", arXiv:2212.00083,
   https://arxiv.org/abs/2212.00083. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import PaperLib.Probability.Control.AbsorbingMDP

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Structured Perturbation Model and Robust Gadgets (`arXiv:2212.00083`)

Formalizes the structured MDP perturbation model from Section 2 (`preliminaries.tex:59-70`) and the
algebraic and perturbation bounds for the five gadgets `g_1`–`g_5` used in Sections 3.3, 4, and 5
(`greedy.tex:545-601`, `reachability.tex:130-157`, `melekopoglou.tex:166-179`).

## Main definitions

* `Papers.arxiv_2212_00083.WithinPerturbationRadius`: structured perturbation of nonzero rewards
  and non-deterministic transition probabilities within radius `σ`.

## Main results

* `Papers.arxiv_2212_00083.g2_chain_value`: exact exit-probability chain identity for `g_2(k)`.
* `Papers.arxiv_2212_00083.g2_largeReward_bounds`: perturbation bounds for `g_2(k)` large rewards
  (`greedy.tex:545-547`).
* `Papers.arxiv_2212_00083.g2_smallProb_bounds`: perturbation bounds for `g_2(k)` small
  probabilities (`greedy.tex:567-570`, `lemma:g2prob`).
* `Papers.arxiv_2212_00083.g3_smallReward_bounds`: perturbation bounds for `g_3(k)` small rewards
  (`greedy.tex:592-594`).
* `Papers.arxiv_2212_00083.g4_reachability_bounds`,
  `Papers.arxiv_2212_00083.g5_reachability_bounds`: reachability gadgets simulating positive and
  negative rewards (`reachability.tex:130-152`).
-/

public section

namespace Papers.arxiv_2212_00083

open PaperLib.Probability.Control

/-- An MDP `M'` lies within structured perturbation radius `σ` of `M` (`preliminaries.tex:59-66`):
it has the same sinks, preserves zero rewards and deterministic (`0`/`1`) transition probabilities,
and perturbs every nonzero reward and every transition probability by at most `σ`. -/
@[expose] def WithinPerturbationRadius {S : Type*} {A : S → Type*} [Fintype S]
    (M M' : AbsorbingMDP S A ℝ) (σ : ℝ) : Prop :=
  M'.sinks = M.sinks ∧
  (∀ s a, M.reward s a = 0 → M'.reward s a = 0) ∧
  (∀ s a, M.reward s a ≠ 0 → |M'.reward s a - M.reward s a| ≤ σ) ∧
  (∀ s a s', M.prob s a s' = 0 → M'.prob s a s' = 0) ∧
  (∀ s a s', M.prob s a s' = 1 → M'.prob s a s' = 1) ∧
  (∀ s a s', |M'.prob s a s' - M.prob s a s'| ≤ σ)

theorem WithinPerturbationRadius.refl {S : Type*} {A : S → Type*} [Fintype S]
    (M : AbsorbingMDP S A ℝ) {σ : ℝ} (hσ : 0 ≤ σ) : WithinPerturbationRadius M M σ :=
  ⟨rfl, fun _ _ h ↦ h, fun _ _ _ ↦ by simpa using hσ, fun _ _ _ h ↦ h, fun _ _ _ h ↦ h,
    fun _ _ _ ↦ by simpa using hσ⟩

theorem WithinPerturbationRadius.mono {S : Type*} {A : S → Type*} [Fintype S]
    {M M' : AbsorbingMDP S A ℝ} {σ₁ σ₂ : ℝ} (h : WithinPerturbationRadius M M' σ₁)
    (hσ : σ₁ ≤ σ₂) : WithinPerturbationRadius M M' σ₂ :=
  ⟨h.1, h.2.1, fun s a hr ↦ le_trans (h.2.2.1 s a hr) hσ, h.2.2.2.1, h.2.2.2.2.1,
    fun s a s' ↦ le_trans (h.2.2.2.2.2 s a s') hσ⟩

/-! ### Chain recurrence identities for gadgets `g_1`, `g_2`, and `g_3` -/

/-- Chain identity for gadgets `g_1` and `g_2`: if a chain of `k` intermediate nodes
`v 0, …, v k` satisfies `v i = q i * v (i + 1) + (1 - q i) * x` for `i < k` and `v k = y`, then
`v 0 = (∏ i, q i) * y + (1 - ∏ i, q i) * x`. -/
theorem chain_loop_eq {k : ℕ} (q : Fin k → ℝ) (v : Fin (k + 1) → ℝ) (x y : ℝ)
    (hstep : ∀ i : Fin k, v i.castSucc = q i * v i.succ + (1 - q i) * x)
    (hend : v (Fin.last k) = y) :
    v 0 = (∏ i : Fin k, q i) * y + (1 - ∏ i : Fin k, q i) * x := by
  induction k with
  | zero =>
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    rw [h0, hend]
    simp
  | succ k ih =>
    have h0 := hstep 0
    have hrest := ih (fun i ↦ q i.succ) (fun i ↦ v i.succ)
      (fun i ↦ hstep i.succ) hend
    have h0' : v 0 = q 0 * v (0 : Fin (k + 1)).succ + (1 - q 0) * x := h0
    have h1 : v (0 : Fin (k + 1)).succ =
        (∏ i : Fin k, q i.succ) * y + (1 - ∏ i : Fin k, q i.succ) * x := hrest
    rw [h0', h1, Fin.prod_univ_succ]
    ring

/-- Effective value equation of gadget `g_2(k)` (`greedy.tex:550-555`): if `x = r + v 0`,
`v i = q i * v (i + 1) + (1 - q i) * x` for `i < k`, `v k = y`, and `∏ q i ≠ 0`, then
`x = y + r / ∏ i, q i`. -/
theorem g2_val_eq {k : ℕ} (q : Fin k → ℝ) (v : Fin (k + 1) → ℝ) (x y r : ℝ)
    (hx : x = r + v 0)
    (hstep : ∀ i : Fin k, v i.castSucc = q i * v i.succ + (1 - q i) * x)
    (hend : v (Fin.last k) = y) (hq : ∏ i : Fin k, q i ≠ 0) :
    x = y + r / ∏ i : Fin k, q i := by
  have hv0 := chain_loop_eq q v x y hstep hend
  rw [hv0] at hx
  have _hmul : (∏ i : Fin k, q i) * (x - y) = r := by linarith
  have hdiv : x - y = r / ∏ i : Fin k, q i := (eq_div_iff hq).mpr (by linarith)
  linarith

/-- Chain identity for gadget `g_3(k)` (`greedy.tex:597`): if `v i = q i * v (i + 1) +
(1 - q i) * y` for `i < k` and `v k = y + r`, then `v 0 = y + r * ∏ i, q i`. -/
theorem g3_val_eq {k : ℕ} (q : Fin k → ℝ) (v : Fin (k + 1) → ℝ) (y r : ℝ)
    (hstep : ∀ i : Fin k, v i.castSucc = q i * v i.succ + (1 - q i) * y)
    (hend : v (Fin.last k) = y + r) :
    v 0 = y + r * ∏ i : Fin k, q i := by
  have hv0 := chain_loop_eq q v y (y + r) hstep hend
  rw [hv0]
  ring

/-! ### Perturbation bounds for gadgets `g_2` and `g_3` -/

/-- Helper: product monotonicity on `ℝ` for nonnegative factors. -/
private theorem prod_le_prod_of_nonneg {ι : Type*} {s : Finset ι} {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  suffices h : 0 ≤ ∏ i ∈ s, f i ∧ ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i from h.2
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa := hf a (Finset.mem_insert_self a s)
    obtain ⟨hprod_nonneg, hprod_le⟩ := ih
      (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
    exact ⟨mul_nonneg hfa hprod_nonneg,
      mul_le_mul (hfg a (Finset.mem_insert_self a s)) hprod_le hprod_nonneg
        (le_trans hfa (hfg a (Finset.mem_insert_self a s)))⟩

/-- Helper: `(1 + 1 / k') ^ k ≤ Real.exp 1` for `0 < k ≤ k'`. -/
private theorem one_add_inv_pow_le_exp {k k' : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k') :
    (1 + (1 : ℝ) / k') ^ k ≤ Real.exp 1 := by
  have hk'_pos : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 + t ≤ Real.exp t := fun t _ ↦ by
    linarith [Real.add_one_le_exp t]
  calc (1 + (1 : ℝ) / k') ^ k
      ≤ (Real.exp ((1 : ℝ) / k')) ^ k :=
        pow_le_pow_left₀ (by positivity) (h1 _ (by positivity)) k
    _ = Real.exp ((k : ℝ) * ((1 : ℝ) / k')) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [mul_one_div, div_le_one hk'_pos]
        exact_mod_cast hkk'

/-- **Gadget `g_2(k)` large-reward perturbation bound** (`greedy.tex:545-547`):
for `k ≥ 2` and `k' ≥ k`, perturbing `r = 1 - 1 / (2k)` and `q_i = 1/2 + 1 / (4k')` by at most
`1 / (4k')` keeps the effective reward `r' / ∏ q'_i` in `[2^(k-2), 2^k]`. -/
theorem g2_largeReward_bounds {k k' : ℕ} (hk : 2 ≤ k) (hkk' : k ≤ k')
    {r' : ℝ} {q' : Fin k → ℝ}
    (hr : |r' - (1 - 1 / (2 * (k : ℝ)))| ≤ 1 / (4 * (k' : ℝ)))
    (hq : ∀ i, |q' i - (1 / 2 + 1 / (4 * (k' : ℝ)))| ≤ 1 / (4 * (k' : ℝ))) :
    (2 : ℝ) ^ (k - 2) ≤ r' / (∏ i : Fin k, q' i) ∧
      r' / (∏ i : Fin k, q' i) ≤ (2 : ℝ) ^ k := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk'_pos : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have hkk'_real : (k : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hkk'
  have hq_lo : ∀ i, (1 / 2 : ℝ) ≤ q' i := fun i ↦ by
    have := (abs_le.mp (hq i)).1
    linarith
  have hq_hi : ∀ i, q' i ≤ 1 / 2 + 1 / (2 * (k' : ℝ)) := fun i ↦ by
    have := (abs_le.mp (hq i)).2
    have hsum : 1 / (4 * (k' : ℝ)) + 1 / (4 * (k' : ℝ)) = 1 / (2 * (k' : ℝ)) := by ring
    linarith
  have hprod_lo : (1 / 2 : ℝ) ^ k ≤ ∏ i : Fin k, q' i := by
    calc (1 / 2 : ℝ) ^ k = ∏ _i : Fin k, (1 / 2 : ℝ) := by simp
      _ ≤ ∏ i : Fin k, q' i := prod_le_prod_of_nonneg (fun _ _ ↦ by norm_num) (fun i _ ↦ hq_lo i)
  have hprod_pos : 0 < ∏ i : Fin k, q' i := lt_of_lt_of_le (by positivity) hprod_lo
  have hprod_hi : ∏ i : Fin k, q' i ≤ (1 / 2 : ℝ) ^ k * (1 + 1 / (k' : ℝ)) ^ k := by
    rw [← mul_pow]
    calc ∏ i : Fin k, q' i ≤ ∏ _i : Fin k, (1 / 2 + 1 / (2 * (k' : ℝ))) :=
          prod_le_prod_of_nonneg (fun i _ ↦ le_trans (by norm_num) (hq_lo i)) (fun i _ ↦ hq_hi i)
      _ = (1 / 2 + 1 / (2 * (k' : ℝ))) ^ k := by simp
      _ = (1 / 2 * (1 + 1 / (k' : ℝ))) ^ k := by congr 1; field_simp
  have hr_hi : r' ≤ 1 := by
    have := (abs_le.mp hr).2
    have hsub : 1 / (4 * (k' : ℝ)) ≤ 1 / (2 * (k : ℝ)) := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      linarith
    linarith
  have hr_lo : 1 - 3 / (4 * (k : ℝ)) ≤ r' := by
    have := (abs_le.mp hr).1
    have hsub : 1 / (4 * (k' : ℝ)) ≤ 1 / (4 * (k : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hsum : 1 / (2 * (k : ℝ)) + 1 / (4 * (k : ℝ)) = 3 / (4 * (k : ℝ)) := by ring
    linarith
  constructor
  · rw [le_div_iff₀ hprod_pos]
    have hpow : (2 : ℝ) ^ (k - 2) * (1 / 2 : ℝ) ^ k = 1 / 4 := by
      calc (2 : ℝ) ^ (k - 2) * (1 / 2 : ℝ) ^ k
          = (2 : ℝ) ^ (k - 2) * (1 / 2 : ℝ) ^ ((k - 2) + 2) := by rw [Nat.sub_add_cancel hk]
        _ = (2 : ℝ) ^ (k - 2) * ((1 / 2 : ℝ) ^ (k - 2) * (1 / 2 : ℝ) ^ 2) := by rw [pow_add]
        _ = ((2 : ℝ) * (1 / 2 : ℝ)) ^ (k - 2) * (1 / 2 : ℝ) ^ 2 := by
            rw [← mul_assoc, ← mul_pow]
        _ = 1 / 4 := by norm_num
    have hle_exp : (2 : ℝ) ^ (k - 2) * ∏ i : Fin k, q' i ≤
        (1 / 4) * (1 + 1 / (k' : ℝ)) ^ k := by
      calc (2 : ℝ) ^ (k - 2) * ∏ i : Fin k, q' i
          ≤ (2 : ℝ) ^ (k - 2) * ((1 / 2 : ℝ) ^ k * (1 + 1 / (k' : ℝ)) ^ k) :=
            mul_le_mul_of_nonneg_left hprod_hi (by positivity)
        _ = ((2 : ℝ) ^ (k - 2) * (1 / 2 : ℝ) ^ k) * (1 + 1 / (k' : ℝ)) ^ k := by ring
        _ = (1 / 4) * (1 + 1 / (k' : ℝ)) ^ k := by rw [hpow]
    refine le_trans hle_exp ?_
    rcases (show k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with rfl | rfl | hk4
    · have h1 : (1 + 1 / (k' : ℝ)) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        have : (1 : ℝ) / k' ≤ 1 / 2 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hkk')
        linarith
      have _h2 : 1 - 3 / (4 * (2 : ℝ)) = 5 / 8 := by norm_num
      linarith
    · have h1 : (1 + 1 / (k' : ℝ)) ^ 3 ≤ (4 / 3 : ℝ) ^ 3 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 3
        have : (1 : ℝ) / k' ≤ 1 / 3 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hkk')
        linarith
      have _h2 : 1 - 3 / (4 * (3 : ℝ)) = 3 / 4 := by norm_num
      linarith
    · have hexp_bound : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have hpow_exp : (1 + 1 / (k' : ℝ)) ^ k ≤ Real.exp 1 :=
        one_add_inv_pow_le_exp (by omega) hkk'
      have h34 : (3 : ℝ) / (4 * k) ≤ 3 / 16 := by
        have hk4r : (4 : ℝ) ≤ k := by exact_mod_cast hk4
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      linarith
  · rw [div_le_iff₀ hprod_pos]
    have hpow : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    calc r' ≤ 1 := hr_hi
      _ = (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k := hpow.symm
      _ ≤ (2 : ℝ) ^ k * ∏ i : Fin k, q' i := mul_le_mul_of_nonneg_left hprod_lo (by positivity)

/-- Negative-reward (cost) counterpart of `g2_largeReward_bounds` (`greedy.tex:563`). -/
theorem g2_largeCost_bounds {k k' : ℕ} (hk : 2 ≤ k) (hkk' : k ≤ k')
    {r' : ℝ} {q' : Fin k → ℝ}
    (hr : |r' - (-(1 - 1 / (2 * (k : ℝ))))| ≤ 1 / (4 * (k' : ℝ)))
    (hq : ∀ i, |q' i - (1 / 2 + 1 / (4 * (k' : ℝ)))| ≤ 1 / (4 * (k' : ℝ))) :
    -((2 : ℝ) ^ k) ≤ r' / (∏ i : Fin k, q' i) ∧
      r' / (∏ i : Fin k, q' i) ≤ -((2 : ℝ) ^ (k - 2)) := by
  have hr' : |(-r') - (1 - 1 / (2 * (k : ℝ)))| ≤ 1 / (4 * (k' : ℝ)) := by
    have : (-r') - (1 - 1 / (2 * (k : ℝ))) = -(r' - (-(1 - 1 / (2 * (k : ℝ))))) := by ring
    rw [this, abs_neg]
    exact hr
  obtain ⟨hlo, hhi⟩ := g2_largeReward_bounds hk hkk' hr' hq
  rw [neg_div] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- **Gadget `g_2(k)` small-probability perturbation bound** (`greedy.tex:567-570`,
`lemma:g2prob`): for `n ≥ 2` and `2 ≤ k ≤ 1000 * n + 2`, perturbing `q_i = 1/n + 1/(1000 n^2)`
by at most `1/(3000 n^2)` keeps `p = ∏ q'_i` in `[n^(-k), n^(-(k-2))]`. -/
theorem g2_smallProb_bounds {n k : ℕ} (hn : 2 ≤ n) (hk2 : 2 ≤ k) (hk : k ≤ 1000 * n + 2)
    {q' : Fin k → ℝ}
    (hq : ∀ i, |q' i - (1 / (n : ℝ) + 1 / (1000 * (n : ℝ) ^ 2))| ≤
      1 / (3000 * (n : ℝ) ^ 2)) :
    ((n : ℝ) ^ k)⁻¹ ≤ ∏ i : Fin k, q' i ∧
      ∏ i : Fin k, q' i ≤ ((n : ℝ) ^ (k - 2))⁻¹ := by
  have _hn_pos : (0 : ℝ) < n := by positivity
  have hq_lo : ∀ i, (n : ℝ)⁻¹ ≤ q' i := fun i ↦ by
    have h1 := (abs_le.mp (hq i)).1
    have h2 : 1 / (3000 * (n : ℝ) ^ 2) ≤ 1 / (1000 * (n : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    simp only [one_div] at h1 h2 ⊢
    linarith
  have hq_hi : ∀ i, q' i ≤ (n : ℝ)⁻¹ * (1 + 4 / (3000 * (n : ℝ))) := fun i ↦ by
    have := (abs_le.mp (hq i)).2
    have hcalc : 1 / (n : ℝ) + 1 / (1000 * (n : ℝ) ^ 2) + 1 / (3000 * (n : ℝ) ^ 2) =
        (n : ℝ)⁻¹ * (1 + 4 / (3000 * (n : ℝ))) := by field_simp; ring
    linarith
  constructor
  · calc ((n : ℝ) ^ k)⁻¹ = ∏ _i : Fin k, (n : ℝ)⁻¹ := by simp
      _ ≤ ∏ i : Fin k, q' i :=
        prod_le_prod_of_nonneg (fun _ _ ↦ by positivity) (fun i _ ↦ hq_lo i)
  · have hprod_hi : ∏ i : Fin k, q' i ≤
        ((n : ℝ) ^ k)⁻¹ * (1 + 4 / (3000 * (n : ℝ))) ^ k := by
      rw [← inv_pow, ← mul_pow]
      calc ∏ i : Fin k, q' i
          ≤ ∏ _i : Fin k, ((n : ℝ)⁻¹ * (1 + 4 / (3000 * (n : ℝ)))) :=
            prod_le_prod_of_nonneg (fun i _ ↦ le_trans (by positivity) (hq_lo i))
              (fun i _ ↦ hq_hi i)
        _ = ((n : ℝ)⁻¹ * (1 + 4 / (3000 * (n : ℝ)))) ^ k := by simp
    have hexp : (1 + 4 / (3000 * (n : ℝ))) ^ k ≤ (n : ℝ) ^ 2 := by
      have h1 : (1 + 4 / (3000 * (n : ℝ))) ^ k ≤ Real.exp ((k : ℝ) * (4 / (3000 * (n : ℝ)))) := by
        calc (1 + 4 / (3000 * (n : ℝ))) ^ k
            ≤ (Real.exp (4 / (3000 * (n : ℝ)))) ^ k :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (4 / (3000 * (n : ℝ)))]) k
          _ = Real.exp ((k : ℝ) * (4 / (3000 * (n : ℝ)))) := by rw [← Real.exp_nat_mul]
      have harg : (k : ℝ) * (4 / (3000 * (n : ℝ))) ≤ 4 / 3 + 8 / 6000 := by
        have hkr : (k : ℝ) ≤ 1000 * (n : ℝ) + 2 := by exact_mod_cast hk
        have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      have he1 : Real.exp (4 / 3 + 8 / 6000) < 4 := by
        -- Tighter: `27/20 = 1.35`, `e < 2.7182818286`, `2.7182818286^27 < 4^20`.
        have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have hpow20 : (Real.exp (27 / 20 : ℝ)) ^ 20 < (4 : ℝ) ^ 20 := by
          rw [← Real.exp_nat_mul]
          have h27 : (20 : ℕ) * (27 / 20 : ℝ) = (27 : ℕ) * (1 : ℝ) := by norm_num
          rw [h27, Real.exp_nat_mul]
          calc (Real.exp 1) ^ 27 < (2.7182818286 : ℝ) ^ 27 :=
                pow_lt_pow_left₀ he_lt (Real.exp_pos 1).le (by norm_num)
            _ < (4 : ℝ) ^ 20 := by norm_num
        have hlt2 : Real.exp (27 / 20 : ℝ) < 4 := by
          by_contra hge
          push Not at hge
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hge 20
          linarith
        exact lt_of_le_of_lt
          (Real.exp_le_exp.mpr (by norm_num : (4 / 3 + 8 / 6000 : ℝ) ≤ 27 / 20)) hlt2
      have h4le : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hnr : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      exact le_trans h1 (le_trans (Real.exp_le_exp.mpr harg) (le_trans he1.le h4le))
    have hsplit : ((n : ℝ) ^ k)⁻¹ * (n : ℝ) ^ 2 = ((n : ℝ) ^ (k - 2))⁻¹ := by
      have hk' : k = (k - 2) + 2 := by omega
      conv_lhs => rw [hk']
      rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    calc ∏ i : Fin k, q' i
        ≤ ((n : ℝ) ^ k)⁻¹ * (1 + 4 / (3000 * (n : ℝ))) ^ k := hprod_hi
      _ ≤ ((n : ℝ) ^ k)⁻¹ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = ((n : ℝ) ^ (k - 2))⁻¹ := hsplit

/-- Variant of `g2_smallProb_bounds` allowing perturbation up to `1 / (2000 * n^2)` (as used in
`greedy.tex:621, 624`) for `n ≥ 3`. -/
theorem g2_smallProb_bounds_2000 {n k : ℕ} (hn : 3 ≤ n) (hk2 : 2 ≤ k) (hk : k ≤ 1000 * n + 2)
    {q' : Fin k → ℝ}
    (hq : ∀ i, |q' i - (1 / (n : ℝ) + 1 / (1000 * (n : ℝ) ^ 2))| ≤
      1 / (2000 * (n : ℝ) ^ 2)) :
    ((n : ℝ) ^ k)⁻¹ ≤ ∏ i : Fin k, q' i ∧
      ∏ i : Fin k, q' i ≤ ((n : ℝ) ^ (k - 2))⁻¹ := by
  have _hn_pos : (0 : ℝ) < n := by positivity
  have hq_lo : ∀ i, (n : ℝ)⁻¹ ≤ q' i := fun i ↦ by
    have h1 := (abs_le.mp (hq i)).1
    have h2 : 1 / (2000 * (n : ℝ) ^ 2) ≤ 1 / (1000 * (n : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    simp only [one_div] at h1 h2 ⊢
    linarith
  have hq_hi : ∀ i, q' i ≤ (n : ℝ)⁻¹ * (1 + 3 / (2000 * (n : ℝ))) := fun i ↦ by
    have := (abs_le.mp (hq i)).2
    have hcalc : 1 / (n : ℝ) + 1 / (1000 * (n : ℝ) ^ 2) + 1 / (2000 * (n : ℝ) ^ 2) =
        (n : ℝ)⁻¹ * (1 + 3 / (2000 * (n : ℝ))) := by field_simp; ring
    linarith
  constructor
  · calc ((n : ℝ) ^ k)⁻¹ = ∏ _i : Fin k, (n : ℝ)⁻¹ := by simp
      _ ≤ ∏ i : Fin k, q' i :=
        prod_le_prod_of_nonneg (fun _ _ ↦ by positivity) (fun i _ ↦ hq_lo i)
  · have hprod_hi : ∏ i : Fin k, q' i ≤
        ((n : ℝ) ^ k)⁻¹ * (1 + 3 / (2000 * (n : ℝ))) ^ k := by
      rw [← inv_pow, ← mul_pow]
      calc ∏ i : Fin k, q' i
          ≤ ∏ _i : Fin k, ((n : ℝ)⁻¹ * (1 + 3 / (2000 * (n : ℝ)))) :=
            prod_le_prod_of_nonneg (fun i _ ↦ le_trans (by positivity) (hq_lo i))
              (fun i _ ↦ hq_hi i)
        _ = ((n : ℝ)⁻¹ * (1 + 3 / (2000 * (n : ℝ)))) ^ k := by simp
    have hexp : (1 + 3 / (2000 * (n : ℝ))) ^ k ≤ (n : ℝ) ^ 2 := by
      have h1 : (1 + 3 / (2000 * (n : ℝ))) ^ k ≤ Real.exp ((k : ℝ) * (3 / (2000 * (n : ℝ)))) := by
        calc (1 + 3 / (2000 * (n : ℝ))) ^ k
            ≤ (Real.exp (3 / (2000 * (n : ℝ)))) ^ k :=
              pow_le_pow_left₀ (by positivity)
                (by linarith [Real.add_one_le_exp (3 / (2000 * (n : ℝ)))]) k
          _ = Real.exp ((k : ℝ) * (3 / (2000 * (n : ℝ)))) := by rw [← Real.exp_nat_mul]
      have harg : (k : ℝ) * (3 / (2000 * (n : ℝ))) ≤ 2 := by
        have hkr : (k : ℝ) ≤ 1000 * (n : ℝ) + 2 := by exact_mod_cast hk
        have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      have he2 : Real.exp 2 ≤ 9 := by
        have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [this]
        nlinarith [Real.exp_pos 1]
      have h9le : (9 : ℝ) ≤ (n : ℝ) ^ 2 := by
        have hnr : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        nlinarith
      exact le_trans h1 (le_trans (Real.exp_le_exp.mpr harg) (le_trans he2 h9le))
    have hsplit : ((n : ℝ) ^ k)⁻¹ * (n : ℝ) ^ 2 = ((n : ℝ) ^ (k - 2))⁻¹ := by
      have hk' : k = (k - 2) + 2 := by omega
      conv_lhs => rw [hk']
      rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    calc ∏ i : Fin k, q' i
        ≤ ((n : ℝ) ^ k)⁻¹ * (1 + 3 / (2000 * (n : ℝ))) ^ k := hprod_hi
      _ ≤ ((n : ℝ) ^ k)⁻¹ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = ((n : ℝ) ^ (k - 2))⁻¹ := hsplit

/-- **Gadget `g_3(k)` small-reward perturbation bound** (`greedy.tex:592-594`):
for `k ≥ 1` and `k' ≥ k`, perturbing `r = 1 + 1 / (4k)` and `q_i = 1/2 + 1 / (4k')` by at most
`1 / (4k')` keeps `r' * ∏ q'_i` in `[2^(-k), 2^(-k + 2)]`. -/
theorem g3_smallReward_bounds {k k' : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k')
    {r' : ℝ} {q' : Fin k → ℝ}
    (hr : |r' - (1 + 1 / (4 * (k : ℝ)))| ≤ 1 / (4 * (k' : ℝ)))
    (hq : ∀ i, |q' i - (1 / 2 + 1 / (4 * (k' : ℝ)))| ≤ 1 / (4 * (k' : ℝ))) :
    (2 : ℝ) ^ (-(k : ℤ)) ≤ r' * (∏ i : Fin k, q' i) ∧
      r' * (∏ i : Fin k, q' i) ≤ (2 : ℝ) ^ (-(k : ℤ) + 2) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk'_pos : (0 : ℝ) < k' := by exact_mod_cast (show 0 < k' by omega)
  have hkk'_real : (k : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hkk'
  have hq_lo : ∀ i, (1 / 2 : ℝ) ≤ q' i := fun i ↦ by
    have := (abs_le.mp (hq i)).1; linarith
  have hq_hi : ∀ i, q' i ≤ 1 / 2 + 1 / (2 * (k' : ℝ)) := fun i ↦ by
    have := (abs_le.mp (hq i)).2
    have hsum : 1 / (4 * (k' : ℝ)) + 1 / (4 * (k' : ℝ)) = 1 / (2 * (k' : ℝ)) := by ring
    linarith
  have hprod_lo : (1 / 2 : ℝ) ^ k ≤ ∏ i : Fin k, q' i := by
    calc (1 / 2 : ℝ) ^ k = ∏ _i : Fin k, (1 / 2 : ℝ) := by simp
      _ ≤ ∏ i : Fin k, q' i := prod_le_prod_of_nonneg (fun _ _ ↦ by norm_num) (fun i _ ↦ hq_lo i)
  have hprod_hi : ∏ i : Fin k, q' i ≤ (1 / 2 : ℝ) ^ k * (1 + 1 / (k' : ℝ)) ^ k := by
    rw [← mul_pow]
    calc ∏ i : Fin k, q' i ≤ ∏ _i : Fin k, (1 / 2 + 1 / (2 * (k' : ℝ))) :=
          prod_le_prod_of_nonneg (fun i _ ↦ le_trans (by norm_num) (hq_lo i)) (fun i _ ↦ hq_hi i)
      _ = (1 / 2 + 1 / (2 * (k' : ℝ))) ^ k := by simp
      _ = (1 / 2 * (1 + 1 / (k' : ℝ))) ^ k := by congr 1; field_simp
  have hr_lo : 1 ≤ r' := by
    have := (abs_le.mp hr).1
    have hsub : 1 / (4 * (k' : ℝ)) ≤ 1 / (4 * (k : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hr_hi : r' ≤ 1 + 1 / (2 * (k : ℝ)) := by
    have := (abs_le.mp hr).2
    have hsub : 1 / (4 * (k' : ℝ)) ≤ 1 / (4 * (k : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    have hsum : 1 / (4 * (k : ℝ)) + 1 / (4 * (k : ℝ)) = 1 / (2 * (k : ℝ)) := by ring
    linarith
  have hpow_neg : (2 : ℝ) ^ (-(k : ℤ)) = (1 / 2 : ℝ) ^ k := by
    rw [zpow_neg, zpow_natCast, one_div, inv_pow]
  have hpow_neg2 : (2 : ℝ) ^ (-(k : ℤ) + 2) = 4 * (1 / 2 : ℝ) ^ k := by
    rw [zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, one_div, inv_pow]
    have h2 : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
    rw [h2, mul_comm]
  rw [hpow_neg, hpow_neg2]
  constructor
  · calc (1 / 2 : ℝ) ^ k = 1 * (1 / 2 : ℝ) ^ k := (one_mul _).symm
      _ ≤ r' * ∏ i : Fin k, q' i := mul_le_mul hr_lo hprod_lo (by positivity) (by linarith)
  · have hcoef : r' * (1 + 1 / (k' : ℝ)) ^ k ≤ 4 := by
      rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | hk3
      · have h1 : (1 + 1 / (k' : ℝ)) ^ 1 ≤ 2 := by
          have : (1 : ℝ) / k' ≤ 1 :=
            div_le_one_of_le₀ (by exact_mod_cast hkk') (by positivity)
          linarith
        have _h2 : r' ≤ 3 / 2 := by norm_num at hr_hi; linarith
        nlinarith
      · have h1 : (1 + 1 / (k' : ℝ)) ^ 2 ≤ (3 / 2 : ℝ) ^ 2 := by
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          have : (1 : ℝ) / k' ≤ 1 / 2 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast hkk')
          linarith
        have _h2 : r' ≤ 5 / 4 := by norm_num at hr_hi; linarith
        nlinarith
      · have he : (1 + 1 / (k' : ℝ)) ^ k ≤ Real.exp 1 := one_add_inv_pow_le_exp hk hkk'
        have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
        have h2 : r' ≤ 7 / 6 := by
          have hk3r : (3 : ℝ) ≤ k := by exact_mod_cast hk3
          have : 1 / (2 * (k : ℝ)) ≤ 1 / 6 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
          linarith
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 + 1 / (k' : ℝ) by positivity) k]
    calc r' * ∏ i : Fin k, q' i
        ≤ r' * ((1 / 2 : ℝ) ^ k * (1 + 1 / (k' : ℝ)) ^ k) :=
          mul_le_mul_of_nonneg_left hprod_hi (by linarith)
      _ = (r' * (1 + 1 / (k' : ℝ)) ^ k) * (1 / 2 : ℝ) ^ k := by ring
      _ ≤ 4 * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hcoef (by positivity)

/-- Negative-reward (small cost) counterpart of `g3_smallReward_bounds` (`greedy.tex:602`). -/
theorem g3_smallCost_bounds {k k' : ℕ} (hk : 1 ≤ k) (hkk' : k ≤ k')
    {r' : ℝ} {q' : Fin k → ℝ}
    (hr : |r' - (-(1 + 1 / (4 * (k : ℝ))))| ≤ 1 / (4 * (k' : ℝ)))
    (hq : ∀ i, |q' i - (1 / 2 + 1 / (4 * (k' : ℝ)))| ≤ 1 / (4 * (k' : ℝ))) :
    -((2 : ℝ) ^ (-(k : ℤ) + 2)) ≤ r' * (∏ i : Fin k, q' i) ∧
      r' * (∏ i : Fin k, q' i) ≤ -((2 : ℝ) ^ (-(k : ℤ))) := by
  have hr' : |(-r') - (1 + 1 / (4 * (k : ℝ)))| ≤ 1 / (4 * (k' : ℝ)) := by
    have : (-r') - (1 + 1 / (4 * (k : ℝ))) = -(r' - (-(1 + 1 / (4 * (k : ℝ))))) := by ring
    rw [this, abs_neg]
    exact hr
  obtain ⟨hlo, hhi⟩ := g3_smallReward_bounds hk hkk' hr' hq
  rw [neg_mul] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-! ### Reachability gadgets `g_4(p)` and `g_5(p)` (`reachability.tex:130-157`) -/

/-- **Gadget `g_4(p)` for simulating positive rewards under reachability**
(`reachability.tex:130-133`): when `val_b ∈ [1/4, 1/2]` and `p ∈ [0, 1]`, `(1 - p) * val_b + p`
equals `val_b + r` with `r ∈ [p / 2, 3 * p / 4]`. -/
theorem g4_reachability_bounds {val_b p : ℝ} (hlo : 1 / 4 ≤ val_b) (hhi : val_b ≤ 1 / 2)
    (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    let r := ((1 - p) * val_b + p) - val_b
    p / 2 ≤ r ∧ r ≤ 3 * p / 4 := by
  dsimp only
  constructor <;> nlinarith

/-- **Gadget `g_5(p)` for simulating negative rewards under reachability**
(`reachability.tex:149-152`): when `val_b ∈ [1/4, 1/2]` and `p ∈ [0, 1]`, `(1 - p) * val_b`
equals `val_b - r` with `r ∈ [p / 4, p / 2]`. -/
theorem g5_reachability_bounds {val_b p : ℝ} (hlo : 1 / 4 ≤ val_b) (hhi : val_b ≤ 1 / 2)
    (hp0 : 0 ≤ p) (_hp1 : p ≤ 1) :
    let r := val_b - (1 - p) * val_b
    p / 4 ≤ r ∧ r ≤ p / 2 := by
  dsimp only
  constructor <;> nlinarith

end Papers.arxiv_2212_00083
