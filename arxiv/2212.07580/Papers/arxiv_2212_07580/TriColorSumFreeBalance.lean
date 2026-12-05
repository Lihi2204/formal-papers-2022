module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov, "Sharp bounds for rainbow matchings in
hypergraphs", arXiv:2212.07580, https://arxiv.org/abs/2212.07580. Original paper copyright (c)
2022–2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2212_07580.LinMapCounting

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Balanced Partitions and Candidate Tuple Counting for Tri-Color Sum-Free Sets

Elementary binomial, balanced-partition, and analytic helpers together with linear-independence
and candidate-functional counting lemmas for `t`-tuples of balanced binary vectors used in
Proposition `prop-t-color-sum-free` of Cosmin Pohoata, Lisa Sauermann, and Dmitrii Zakharov,
*Sharp bounds for rainbow matchings in hypergraphs* (`main.tex`,
Section 4.1).

## Main declarations

* `Papers.arxiv_2212_07580.balancedCount`: multinomial count `(a * m)! / (m!) ^ a` of balanced
  partitions into `a` blocks of size `m`, with log-convexity `balancedCount_logConvex`.
* `Papers.arxiv_2212_07580.tupleSet`: the finite set of binary `t`-tuples on
  `Fin t ⊕ Fin (t * m)` having standard unit prefix on `Fin t`, unique `1` per coordinate on
  `Fin (t * m)`, and weight `m` on `Fin (t * m)`.
* `Papers.arxiv_2212_07580.card_filter_candidate`,
  `Papers.arxiv_2212_07580.card_filter_two_candidates`,
  `Papers.arxiv_2212_07580.finrank_two_tuples_bounds`: exact single-tuple candidate count,
  paired-tuple candidate upper bound, and span rank bounds `t + 1 ≤ pairRank ≤ 2 * t - 1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_07580

open Finset
open scoped BigOperators
open scoped Papers.arxiv_2212_07580

/-! ### Elementary binomial, balanced-partition, and analytic helpers -/

section Helpers

lemma base_gt_nat {t : ℕ} (ht : 3 ≤ t) :
    (t : ℝ) < (t : ℝ) ^ t / ((t - 1 : ℕ) : ℝ) ^ (t - 1) := by
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have htm1_pos : (0 : ℝ) < ((t - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - 1)
  have hpow_lt : ((t - 1 : ℕ) : ℝ) ^ (t - 1) < (t : ℝ) ^ (t - 1) :=
    pow_lt_pow_left₀ (by exact_mod_cast (by omega : t - 1 < t)) htm1_pos.le (by omega)
  rw [lt_div_iff₀ (pow_pos htm1_pos _)]
  calc (t : ℝ) * ((t - 1 : ℕ) : ℝ) ^ (t - 1)
      < (t : ℝ) * (t : ℝ) ^ (t - 1) := mul_lt_mul_of_pos_left hpow_lt ht_pos
    _ = (t : ℝ) ^ t := by rw [← pow_succ', Nat.sub_add_cancel (by omega)]

private lemma unimodal_max_le {N m : ℕ} (T : ℕ → ℕ) (hinc : ∀ k, k < m → T k ≤ T (k + 1))
    (hdec : ∀ k, m ≤ k → k < N → T (k + 1) ≤ T k) : ∀ k ≤ N, T k ≤ T m := fun k _ ↦ by
  by_cases hkm : k ≤ m
  · have hstep : ∀ d, k + d ≤ m → T k ≤ T (k + d) := Nat.rec (fun _ ↦ le_rfl)
      fun d ih hd ↦ (ih (by omega)).trans (hinc (k + d) (by omega))
    simpa [Nat.add_sub_of_le hkm] using hstep (m - k) (by omega)
  · have hstep : ∀ d, m + d ≤ N → T (m + d) ≤ T m := Nat.rec (fun _ ↦ le_rfl)
      fun d ih hd ↦ (hdec (m + d) (by omega) (by omega)).trans (ih (by omega))
    simpa [Nat.add_sub_of_le (by omega : m ≤ k)] using hstep (k - m) (by omega)

lemma nat_pow_le_choose_mul {t m : ℕ} (ht : 2 ≤ t) :
    t ^ (t * m) ≤ (t * m + 1) * Nat.choose (t * m) m * (t - 1) ^ ((t - 1) * m) := by
  let N := t * m; let T : ℕ → ℕ := fun k ↦ Nat.choose N k * (t - 1) ^ (N - k)
  have hbinom : t ^ N = ∑ k ∈ Finset.range (N + 1), T k := by
    conv_lhs => rw [(Nat.add_sub_of_le (by omega : 1 ≤ t)).symm, add_pow]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [T, mul_comm]
  have hkt : ∀ k, (k + 1) * (t - 1) + (k + 1) = (k + 1) * t := fun k ↦ by
    rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ (by omega))]
  have hstep : ∀ k < N, T k * (k + 1) = N.choose k * (t - 1) ^ (N - (k + 1)) * ((k + 1) * (t - 1))
      ∧ T (k + 1) * (k + 1) = N.choose k * (t - 1) ^ (N - (k + 1)) * (N - k) := fun k _ ↦ by
    have hpow : (t - 1) ^ (N - k) = (t - 1) ^ (N - (k + 1)) * (t - 1) := by
      rw [show N - k = N - (k + 1) + 1 by omega, pow_succ]
    refine ⟨by dsimp [T]; rw [hpow]; ring, ?_⟩
    dsimp [T]; rw [mul_right_comm _ _ (k + 1), Nat.choose_succ_right_eq N k]; ring
  have hinc : ∀ k < m, T k ≤ T (k + 1) := fun k hk ↦ by
    have h1 : (k + 1) * t ≤ N := by dsimp [N]; nlinarith
    have ⟨hl, hr⟩ := hstep k (by dsimp [N]; nlinarith); have := hkt k
    exact Nat.le_of_mul_le_mul_right (hl.symm ▸ hr.symm ▸ Nat.mul_le_mul_left _ (by omega))
      (Nat.succ_pos k)
  have hdec : ∀ k, m ≤ k → k < N → T (k + 1) ≤ T k := fun k hk hlt ↦ by
    have h1 : N + t ≤ (k + 1) * t := by dsimp [N]; nlinarith
    have ⟨hl, hr⟩ := hstep k hlt; have := hkt k
    exact Nat.le_of_mul_le_mul_right (hr.symm ▸ hl.symm ▸ Nat.mul_le_mul_left _ (by omega))
      (Nat.succ_pos k)
  have hsum_le : ∑ k ∈ Finset.range (N + 1), T k ≤ (N + 1) * T m :=
    (Finset.sum_le_sum fun k hk ↦ unimodal_max_le T hinc hdec k
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans_eq (by simp)
  rw [← hbinom] at hsum_le
  simpa [N, T, show N - m = (t - 1) * m by dsimp [N]; rw [Nat.sub_mul, one_mul], mul_assoc]
    using hsum_le

/-- Multinomial count `(a * m)! / (m!) ^ a` of balanced partitions into `a` blocks of size `m`. -/
def balancedCount (m a : ℕ) : ℕ := Nat.factorial (a * m) / (Nat.factorial m) ^ a

@[simp]
lemma balancedCount_zero (m : ℕ) : balancedCount m 0 = 1 := by
  simp [balancedCount]

private lemma factorial_pow_dvd_mul_factorial (m : ℕ) :
    ∀ a : ℕ, (Nat.factorial m) ^ a ∣ Nat.factorial (a * m)
  | 0 => by simp
  | a + 1 => by
    obtain ⟨q, hq⟩ := factorial_pow_dvd_mul_factorial m a
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left m (Nat.succ_pos a))
    rw [show (a + 1) * m - m = a * m by rw [add_mul, one_mul, Nat.add_sub_cancel], hq] at hch
    exact ⟨((a + 1) * m).choose m * q, by rw [← hch, pow_succ]; ring⟩

lemma balancedCount_succ (m a : ℕ) :
    balancedCount m (a + 1) = ((a + 1) * m).choose m * balancedCount m a := by
  obtain ⟨q, hq⟩ := factorial_pow_dvd_mul_factorial m a
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_mul_of_pos_left m (Nat.succ_pos a))
  rw [show (a + 1) * m - m = a * m by rw [add_mul, one_mul, Nat.add_sub_cancel], hq] at hch
  rw [balancedCount, balancedCount, hq,
    Nat.mul_div_cancel_left _ (pow_pos (Nat.factorial_pos m) a),
    show ((a + 1) * m).factorial = (m.factorial) ^ (a + 1) * (((a + 1) * m).choose m * q) by
      rw [← hch, pow_succ]; ring,
    Nat.mul_div_cancel_left _ (pow_pos (Nat.factorial_pos m) _)]

lemma balancedCount_eq_prod (m : ℕ) :
    ∀ a : ℕ, balancedCount m a = ∏ j ∈ Finset.range a, ((j + 1) * m).choose m
  | 0 => by simp
  | a + 1 => by rw [Finset.prod_range_succ, balancedCount_succ, balancedCount_eq_prod m a, mul_comm]

lemma balancedCount_pos (m a : ℕ) : 1 ≤ balancedCount m a := by
  rw [balancedCount_eq_prod]
  exact Finset.prod_pos fun j _ ↦ Nat.choose_pos (Nat.le_mul_of_pos_left m (Nat.succ_pos j))

lemma balancedCount_logConvex {m a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    balancedCount m a ^ (b - 1) ≤ balancedCount m b ^ (a - 1) := by
  have hprod_split : balancedCount m b =
      balancedCount m a * ∏ j ∈ Finset.Ico a b, ((j + 1) * m).choose m := by
    rw [balancedCount_eq_prod, balancedCount_eq_prod, ← Finset.prod_range_mul_prod_Ico _ hab]
  have hrange : Finset.range a = insert 0 (Finset.Ico 1 a) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have hle_left : balancedCount m a ≤ (((a + 1) * m).choose m) ^ (a - 1) := by
    rw [balancedCount_eq_prod, hrange, Finset.prod_insert (by simp), Nat.zero_add, one_mul,
      Nat.choose_self, one_mul, ← Nat.card_Ico 1 a, ← Finset.prod_const]
    exact Finset.prod_le_prod fun j hj ↦ Nat.choose_le_choose m
      (Nat.mul_le_mul_right m (by have := (Finset.mem_Ico.mp hj).2; omega))
  have hge_right :
      (((a + 1) * m).choose m) ^ (b - a) ≤ ∏ j ∈ Finset.Ico a b, ((j + 1) * m).choose m := by
    rw [← Nat.card_Ico a b, ← Finset.prod_const]
    exact Finset.prod_le_prod fun j hj ↦
      Nat.choose_le_choose m (Nat.mul_le_mul_right m (by have := (Finset.mem_Ico.mp hj).1; omega))
  have hcross : balancedCount m a ^ (b - a) ≤
      (∏ j ∈ Finset.Ico a b, ((j + 1) * m).choose m) ^ (a - 1) :=
    (Nat.pow_le_pow_left hle_left _).trans <| Eq.trans_le
      (by rw [← pow_mul, ← pow_mul, mul_comm (a - 1) (b - a)]) (Nat.pow_le_pow_left hge_right _)
  calc balancedCount m a ^ (b - 1)
      = balancedCount m a ^ (a - 1) * balancedCount m a ^ (b - a) := by
        rw [show b - 1 = (a - 1) + (b - a) by omega, pow_add]
    _ ≤ balancedCount m a ^ (a - 1) *
          (∏ j ∈ Finset.Ico a b, ((j + 1) * m).choose m) ^ (a - 1) :=
        Nat.mul_le_mul_left _ hcross
    _ = balancedCount m b ^ (a - 1) := by rw [← mul_pow, ← hprod_split]

/-- Balanced partitions of `U : Finset β` into fibers of size `m` indexed by `I : Finset α`,
represented as partial maps `β → Option α` supported on `U`. -/
def balancedFuns {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (U : Finset β) (I : Finset α) (m : ℕ) : Finset (β → Option α) :=
  Finset.univ.filter fun f ↦ (∀ b ∈ U, ∃ i ∈ I, f b = some i) ∧
    (∀ b, b ∉ U → f b = none) ∧ (∀ i ∈ I, (U.filter fun b ↦ f b = some i).card = m)

lemma mem_balancedFuns {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] {U : Finset β} {I : Finset α} {m : ℕ} {f : β → Option α} :
    f ∈ balancedFuns U I m ↔ (∀ b ∈ U, ∃ i ∈ I, f b = some i) ∧
      (∀ b, b ∉ U → f b = none) ∧ (∀ i ∈ I, (U.filter fun b ↦ f b = some i).card = m) :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ f))

private lemma balancedFuns_fiber_card {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (m : ℕ) {i₀ : α} {I' : Finset α} (hi₀ : i₀ ∉ I')
    {U S : Finset β} (hS : S ∈ U.powersetCard m) :
    ((balancedFuns U (insert i₀ I') m).filter fun f ↦
      (U.filter fun b ↦ f b = some i₀) = S).card = (balancedFuns (U \ S) I' m).card := by
  rw [Finset.mem_powersetCard] at hS; symm
  refine Finset.card_bij (fun g _ b ↦ if b ∈ S then some i₀ else g b) ?_ ?_ ?_
  · intro g hg; rw [mem_balancedFuns] at hg
    have hg_ne : ∀ b, g b ≠ some i₀ := fun b hb ↦ by
      by_cases h : b ∈ U \ S
      · obtain ⟨i, hiI', hgi⟩ := hg.1 b h; exact hi₀ ((Option.some.inj (hb.symm.trans hgi)) ▸ hiI')
      · have := hg.2.1 b h; rw [hb] at this; cases this
    have hfilt0 : (U.filter fun b ↦ (if b ∈ S then some i₀ else g b) = some i₀) = S := by
      ext b; simp only [Finset.mem_filter]
      exact ⟨fun ⟨_, hb⟩ ↦ by_cases (fun h : b ∈ S ↦ h) fun h ↦
          absurd (by simpa [h] using hb) (hg_ne b), fun hbS ↦ ⟨hS.1 hbS, by simp [hbS]⟩⟩
    rw [Finset.mem_filter, mem_balancedFuns]
    refine ⟨⟨fun b hbU ↦ ?_, fun b hbU ↦ ?_, fun i hi ↦ ?_⟩, hfilt0⟩
    · by_cases hbS : b ∈ S
      · exact ⟨i₀, Finset.mem_insert_self _ _, by simp [hbS]⟩
      · obtain ⟨i, hiI', hgi⟩ := hg.1 b (Finset.mem_sdiff.mpr ⟨hbU, hbS⟩)
        exact ⟨i, Finset.mem_insert_of_mem hiI', by simp [hbS, hgi]⟩
    · have hbS : b ∉ S := fun h ↦ hbU (hS.1 h)
      simp [hbS, hg.2.1 b fun h ↦ hbU (Finset.mem_sdiff.mp h).1]
    · by_cases hii₀ : i = i₀
      · subst hii₀; rw [hfilt0, hS.2]
      · have hfilt : (U.filter fun b ↦ (if b ∈ S then some i₀ else g b) = some i) =
            (U \ S).filter fun b ↦ g b = some i := by
          ext b; simp only [Finset.mem_filter, Finset.mem_sdiff]
          by_cases hbS : b ∈ S <;> simp [hbS, Ne.symm hii₀]
        change (U.filter fun b ↦ (if b ∈ S then some i₀ else g b) = some i).card = m
        rw [hfilt]; exact hg.2.2 i ((Finset.mem_insert.mp hi).resolve_left hii₀)
  · intro g₁ hg₁ g₂ hg₂ heq; rw [mem_balancedFuns] at hg₁ hg₂; funext b
    by_cases hbS : b ∈ S
    · rw [hg₁.2.1 b (fun h ↦ (Finset.mem_sdiff.mp h).2 hbS),
        hg₂.2.1 b (fun h ↦ (Finset.mem_sdiff.mp h).2 hbS)]
    · simpa [hbS] using congr_fun heq b
  · intro f hf; rw [Finset.mem_filter, mem_balancedFuns] at hf
    obtain ⟨⟨hf_mem, hf_none, hf_card⟩, hf_pi⟩ := hf
    refine ⟨fun b ↦ if b ∈ S then none else f b, ?_, funext fun b ↦ ?_⟩
    · rw [mem_balancedFuns]; refine ⟨fun b hbUS ↦ ?_, fun b hbUS ↦ ?_, fun i hiI' ↦ ?_⟩
      · rw [Finset.mem_sdiff] at hbUS; obtain ⟨i, hi, hfi⟩ := hf_mem b hbUS.1
        rcases Finset.mem_insert.mp hi with rfl | hiI'
        · exact absurd (hf_pi ▸ Finset.mem_filter.mpr ⟨hbUS.1, hfi⟩) hbUS.2
        · exact ⟨i, hiI', by simp [hbUS.2, hfi]⟩
      · by_cases hbS : b ∈ S <;>
          simp [hbS, fun h ↦ hf_none b fun hu ↦ hbUS (Finset.mem_sdiff.mpr ⟨hu, h⟩)]
      · have hfilt : ((U \ S).filter fun b ↦ (if b ∈ S then none else f b) = some i) =
            U.filter fun b ↦ f b = some i := by
          ext b; simp only [Finset.mem_filter, Finset.mem_sdiff]
          refine ⟨fun ⟨⟨hbU, hbS⟩, h⟩ ↦ ⟨hbU, by simpa [hbS] using h⟩, fun ⟨hbU, h⟩ ↦ ?_⟩
          have hbS : b ∉ S := fun hbS ↦ hi₀
            ((Option.some.inj ((Finset.mem_filter.mp (hf_pi ▸ hbS)).2.symm.trans h)).symm ▸ hiI')
          exact ⟨⟨hbU, hbS⟩, by simp [hbS, h]⟩
        change ((U \ S).filter fun b ↦ (if b ∈ S then none else f b) = some i).card = m
        rw [hfilt]; exact hf_card i (Finset.mem_insert_of_mem hiI')
    · by_cases hbS : b ∈ S
      · simp only [hbS, ↓reduceIte]; exact (Finset.mem_filter.mp (hf_pi ▸ hbS)).2.symm
      · simp [hbS]

lemma balancedFuns_card {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (m : ℕ) :
    ∀ (I : Finset α) (U : Finset β), U.card = I.card * m →
      (balancedFuns U I m).card = balancedCount m I.card := by
  intro I; induction I using Finset.induction_on with
  | empty =>
    intro U hU; simp only [Finset.card_empty, zero_mul] at hU
    have hU_empty := Finset.card_eq_zero.mp hU; subst hU_empty
    have huniq : balancedFuns (∅ : Finset β) (∅ : Finset α) m = {fun _ ↦ none} := by
      ext f; rw [mem_balancedFuns, Finset.mem_singleton]
      exact ⟨fun ⟨_, hf_none, _⟩ ↦ funext fun b ↦ hf_none b (Finset.notMem_empty b),
        fun hf ↦ hf ▸ ⟨fun _ h ↦ absurd h (Finset.notMem_empty _),
          fun _ _ ↦ rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩⟩
    rw [huniq, Finset.card_singleton, Finset.card_empty, balancedCount_zero]
  | @insert i₀ I' hi₀ ih =>
    intro U hU; rw [Finset.card_insert_of_notMem hi₀] at hU
    let π : (β → Option α) → Finset β := fun f ↦ U.filter fun b ↦ f b = some i₀
    have hmaps : ∀ f ∈ balancedFuns U (insert i₀ I') m, π f ∈ U.powersetCard m :=
      fun f hf ↦ Finset.mem_powersetCard.mpr ⟨Finset.filter_subset _ _,
        (mem_balancedFuns.mp hf).2.2 i₀ (Finset.mem_insert_self _ _)⟩
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber : ∀ S ∈ U.powersetCard m,
        ((balancedFuns U (insert i₀ I') m).filter fun f ↦ π f = S).card =
          balancedCount m I'.card := fun S hS ↦
      (balancedFuns_fiber_card m hi₀ hS).trans (ih (U \ S) (by
        have hS' := Finset.mem_powersetCard.mp hS
        rw [Finset.card_sdiff_of_subset hS'.1, hU, hS'.2, add_mul, one_mul, Nat.add_sub_cancel]))
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard, hU,
      smul_eq_mul, Finset.card_insert_of_notMem hi₀, balancedCount_succ]

lemma two_mul_le_pow_sqrt {t n : ℕ} (ht : 3 ≤ t) (hn : 1 ≤ n) :
    (n : ℝ) + 1 ≤ (t : ℝ) ^ (2 * Real.sqrt (n : ℝ)) := by
  have hx : 0 ≤ 2 * Real.sqrt (n : ℝ) := by positivity
  have hquad : 2 * (n : ℝ) ≤ Real.exp (2 * Real.sqrt (n : ℝ)) := by
    have hq := Real.quadratic_le_exp_of_nonneg hx
    have hsq : (2 * Real.sqrt (n : ℝ)) ^ 2 / 2 = 2 * (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    linarith
  have hpow : Real.exp (2 * Real.sqrt (n : ℝ)) ≤ (t : ℝ) ^ (2 * Real.sqrt (n : ℝ)) := by
    rw [← Real.exp_one_rpow (2 * Real.sqrt (n : ℝ))]
    exact Real.rpow_le_rpow (Real.exp_pos 1).le
      (Real.exp_one_lt_d9.le.trans (by norm_num) |>.trans (by exact_mod_cast ht : (3 : ℝ) ≤ t)) hx
  linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]

end Helpers

/-! ### Candidate `t`-tuples and linear-map counting -/

section PropSumFreeCore

/-- Binary `t`-tuples on `Fin t ⊕ Fin (t * m)` with standard basis on `Fin t`, unique `1` in
each coordinate of `Fin (t * m)`, and weight `m` on `Fin (t * m)`. -/
def tupleSet (t m : ℕ) : Finset (Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2) :=
  Finset.univ.filter fun z ↦
    (∀ i a, z i (Sum.inl a) = if a = i then 1 else 0) ∧
    (∀ u, ∑ i : Fin t, (z i (Sum.inr u)).val = 1) ∧
    (∀ i, (Finset.univ.filter fun u : Fin (t * m) ↦ z i (Sum.inr u) = 1).card = m)

lemma mem_tupleSet {t m : ℕ} {z : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2} :
    z ∈ tupleSet t m ↔ (∀ i a, z i (Sum.inl a) = if a = i then 1 else 0) ∧
      (∀ u, ∑ i : Fin t, (z i (Sum.inr u)).val = 1) ∧
      (∀ i, (Finset.univ.filter fun u : Fin (t * m) ↦ z i (Sum.inr u) = 1).card = m) :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ z))

lemma mem_tupleSet_sum_val {t m : ℕ} {z : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2}
    (hz : z ∈ tupleSet t m) (s : Fin t ⊕ Fin (t * m)) : ∑ i : Fin t, (z i s).val = 1 := by
  have hz' := mem_tupleSet.mp hz
  cases s with
  | inl a =>
    rw [Finset.sum_eq_single a (fun i _ hne ↦ by simp [hz'.1 i a, hne.symm]) (by simp)]
    simp [hz'.1 a a]
  | inr u => exact hz'.2.1 u

lemma mem_tupleSet_unique_coord {t m : ℕ}
    {z : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2}
    (hz : z ∈ tupleSet t m) (s : Fin t ⊕ Fin (t * m)) : ∃! i : Fin t, z i s = 1 := by
  have hsum := mem_tupleSet_sum_val hz s
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin t, z i s = 1 := by
    by_contra hnone; push Not at hnone
    have : ∑ i : Fin t, (z i s).val = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by have := hnone i; omega
    omega
  refine ⟨i₀, hi₀, fun i₁ hi₁ ↦ ?_⟩; by_contra hne
  have hge : 2 ≤ ∑ i : Fin t, (z i s).val :=
    (show 2 = ∑ i ∈ ({i₀, i₁} : Finset (Fin t)), (z i s).val by
      rw [Finset.sum_pair (Ne.symm hne), hi₀, hi₁]; rfl).trans_le
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _))
  omega

lemma mem_tupleSet_card_inr {t m : ℕ} {z : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2}
    (hz : z ∈ tupleSet t m) (i : Fin t) :
    (Finset.univ.filter fun u : Fin (t * m) ↦ z i (Sum.inr u) = 1).card = m :=
  (mem_tupleSet.mp hz).2.2 i

lemma card_tupleSet (t m : ℕ) : (tupleSet t m).card = balancedCount m t := by
  classical
  have hcard_bal := balancedFuns_card m (Finset.univ : Finset (Fin t))
    (Finset.univ : Finset (Fin (t * m))) (by simp)
  rw [Finset.card_fin] at hcard_bal; rw [← hcard_bal]; symm
  refine Finset.card_bij (fun f _ i s ↦ match s with
      | Sum.inl a => if a = i then 1 else 0
      | Sum.inr u => if f u = some i then 1 else 0) ?_ ?_ ?_
  · intro f hf; obtain ⟨hf_mem, _, hf_card⟩ := mem_balancedFuns.mp hf
    refine mem_tupleSet.mpr ⟨fun _ _ ↦ rfl, fun u ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨i₀, _, hfu⟩ := hf_mem u (Finset.mem_univ u)
      rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by simp [hfu, hne.symm]) (by simp)]
      simp [hfu]
    · rw [show (Finset.univ.filter fun u : Fin (t * m) ↦
          (if f u = some i then (1 : Fin 2) else 0) = 1) =
          Finset.univ.filter fun u : Fin (t * m) ↦ f u = some i by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hfu : f u = some i <;> simp [hfu]]
      exact hf_card i (Finset.mem_univ i)
  · intro f₁ hf₁ f₂ _ heq; funext u
    obtain ⟨i, _, hfi⟩ := (mem_balancedFuns.mp hf₁).1 u (Finset.mem_univ u)
    have h := congr_arg
      (fun g : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2 ↦ g i (Sum.inr u)) heq
    dsimp only at h; rw [hfi] at h; simp only [↓reduceIte] at h
    by_cases hf2u : f₂ u = some i
    · rw [hfi, hf2u]
    · simp only [hf2u, ↓reduceIte] at h; exact absurd h (by decide)
  · intro z hz
    have huniq := fun u ↦ mem_tupleSet_unique_coord hz (Sum.inr u)
    let f : Fin (t * m) → Option (Fin t) := fun u ↦ some (huniq u).choose
    refine ⟨f, mem_balancedFuns.mpr ⟨fun u _ ↦ ⟨(huniq u).choose, Finset.mem_univ _, rfl⟩,
        fun _ h ↦ absurd (Finset.mem_univ _) h, fun i _ ↦ ?_⟩, ?_⟩
    · have hfilt : (Finset.univ.filter fun u : Fin (t * m) ↦ f u = some i) =
          Finset.univ.filter fun u : Fin (t * m) ↦ z i (Sum.inr u) = 1 := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f, Option.some.injEq]
        exact ⟨fun h ↦ h ▸ (huniq u).choose_spec.1, fun h ↦ ((huniq u).choose_spec.2 i h).symm⟩
      rw [hfilt, mem_tupleSet_card_inr hz i]
    · funext i s; cases s with
      | inl a => exact ((mem_tupleSet.mp hz).1 i a).symm
      | inr u =>
        dsimp only [f]
        by_cases hci : (huniq u).choose = i
        · subst hci; simp [(huniq u).choose_spec.1]
        · have hne1 : z i (Sum.inr u) ≠ 1 := fun h ↦ hci ((huniq u).choose_spec.2 i h).symm
          have h0 : z i (Sum.inr u) = 0 := by omega
          simp [Option.some.injEq, hci, h0]

/-- Embed a binary `t`-tuple on `Fin t ⊕ Fin (t * m)` as `t` vectors in `Fin n → ZMod P` via
`e : Fin n ≃ Fin t ⊕ Fin (t * m)`. -/
def toVec {t m n P : ℕ} (e : Fin n ≃ Fin t ⊕ Fin (t * m))
    (z : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2) (i : Fin t) (s : Fin n) : ZMod P :=
  ((z i (e s)).val : ZMod P)

@[simp]
lemma toVec_apply {t m n P : ℕ} (e : Fin n ≃ Fin t ⊕ Fin (t * m))
    (z : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2) (i : Fin t) (s : Fin n) :
    toVec (P := P) e z i s = ((z i (e s)).val : ZMod P) := by
  rw [toVec]

/-- Predicate that `f : zeroOnOnesSubspace (ZMod P) n` maps each vector of `toVec e z` into the
corresponding coordinate family `y i`. -/
abbrev isCand {t m n P R : ℕ} (e : Fin n ≃ Fin t ⊕ Fin (t * m))
    (y : Fin t → Fin R → ZMod P) (z : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2)
    (f : zeroOnOnesSubspace (ZMod P) n) : Prop :=
  ∀ i : Fin t, ∃ h : Fin R, f.1 (toVec (P := P) e z i) = y i h

/-- Dimension over `ZMod P` of the span of the combined `2 * t` vectors from `z` and `z'`. -/
noncomputable abbrev pairRank {t m n P : ℕ} (e : Fin n ≃ Fin t ⊕ Fin (t * m))
    (z z' : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2) : ℕ :=
  Module.finrank (ZMod P) (Submodule.span (ZMod P)
    (Set.range (Sum.elim (toVec (P := P) e z) (toVec (P := P) e z'))))

private lemma toVec_injective {t m n P : ℕ} (hP2 : 2 < P) (e : Fin n ≃ Fin t ⊕ Fin (t * m)) :
    Function.Injective (toVec (P := P) e) := by
  have h01 : (0 : ZMod P) ≠ (1 : ZMod P) := by
    have : Fact (1 < P) := ⟨by omega⟩; exact zero_ne_one
  intro z₁ z₂ heq; funext i s
  have h := congr_fun (congr_fun heq i) (e.symm s)
  dsimp only [toVec] at h; rw [e.apply_symm_apply] at h
  exact Fin.ext <| by
    rcases (by omega : (z₁ i s).val = 0 ∨ (z₁ i s).val = 1) with h1 | h1 <;>
      rcases (by omega : (z₂ i s).val = 0 ∨ (z₂ i s).val = 1) with h2 | h2 <;>
      simp_all [h01.symm]

private lemma sum_toVec_eq_ones {t m n P : ℕ} (e : Fin n ≃ Fin t ⊕ Fin (t * m))
    {z : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2} (hz : z ∈ tupleSet t m) :
    ∑ i : Fin t, toVec (P := P) e z i = fun _ ↦ 1 := by
  ext s; simp only [Finset.sum_apply, toVec]
  rw [← Nat.cast_sum, mem_tupleSet_sum_val hz (e s), Nat.cast_one]

private lemma ones_mem_span_toVec {t m n P : ℕ} (e : Fin n ≃ Fin t ⊕ Fin (t * m))
    {z : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2} (hz : z ∈ tupleSet t m) :
    (fun _ : Fin n ↦ (1 : ZMod P)) ∈ Submodule.span (ZMod P) (Set.range (toVec e z)) := by
  rw [← sum_toVec_eq_ones e hz]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨i, rfl⟩

private lemma linearIndependent_toVec {t m n P : ℕ} [Fact (Nat.Prime P)]
    (e : Fin n ≃ Fin t ⊕ Fin (t * m)) {z : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2}
    (hz : z ∈ tupleSet t m) : LinearIndependent (ZMod P) (toVec (P := P) e z) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have hev := congr_fun hc (e.symm (Sum.inl i))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, toVec,
    e.apply_symm_apply] at hev
  rw [Finset.sum_eq_single i (fun j _ hne ↦ by simp [(mem_tupleSet.mp hz).1 j i, hne.symm])
    (by simp)] at hev
  simpa [(mem_tupleSet.mp hz).1 i i] using hev

private lemma linearIndependent_cons_toVec {t m n P : ℕ} (ht : 3 ≤ t) [Fact (Nat.Prime P)]
    (e : Fin n ≃ Fin t ⊕ Fin (t * m)) {z : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2}
    (hz : z ∈ tupleSet t m) :
    LinearIndependent (ZMod P) (Fin.cons (fun _ : Fin n ↦ (1 : ZMod P))
      fun i : Fin (t - 1) ↦ toVec (P := P) e z ⟨i.1, by omega⟩) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hz_inl := (mem_tupleSet.mp hz).1; let lastIdx : Fin t := ⟨t - 1, by omega⟩
  have h0 : c 0 = 0 := by
    have hev := congr_fun hc (e.symm (Sum.inl lastIdx)); rw [Fin.sum_univ_succ] at hev
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_one, Pi.zero_apply, toVec, e.apply_symm_apply] at hev
    have hsum0 : ∑ i : Fin (t - 1),
        c i.succ * ((z ⟨i.1, by omega⟩ (Sum.inl lastIdx)).val : ZMod P) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [hz_inl ⟨i.1, by omega⟩ lastIdx]
        have hne : lastIdx ≠ ⟨i.1, by omega⟩ :=
          fun h ↦ by have := congr_arg Fin.val h; dsimp only [lastIdx] at this; omega
        simp [hne]
    rwa [hsum0, add_zero] at hev
  intro k; cases k using Fin.cases with
  | zero => exact h0
  | succ j =>
    have hev := congr_fun hc (e.symm (Sum.inl ⟨j.1, by omega⟩)); rw [Fin.sum_univ_succ] at hev
    simp only [Fin.cons_zero, Fin.cons_succ, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_one, Pi.zero_apply, toVec, e.apply_symm_apply, h0, zero_add] at hev
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by
      have hne : (⟨j.1, by omega⟩ : Fin t) ≠ ⟨i.1, by omega⟩ :=
        fun h ↦ hij (Fin.ext (congr_arg Fin.val h).symm)
      simp [hz_inl ⟨i.1, by omega⟩ ⟨j.1, by omega⟩, hne]) (by simp)] at hev
    simpa [hz_inl ⟨j.1, by omega⟩ ⟨j.1, by omega⟩] using hev

lemma card_filter_candidate {t m n P R : ℕ} (ht : 3 ≤ t)
    [Fact (Nat.Prime P)] [NeZero P] (e : Fin n ≃ Fin t ⊕ Fin (t * m)) (hn : n = t * (m + 1))
    {y : Fin t → Fin R → ZMod P}
    (hy : ∀ h : Fin t → Fin R, (∑ i : Fin t, y i (h i) = 0) ↔ ∀ a b : Fin t, h a = h b)
    (hy_inj : ∀ i : Fin t, Function.Injective (y i))
    {z : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2} (hz : z ∈ tupleSet t m) :
    (Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) n ↦
      isCand e y z f).card = R * P ^ (n - t) := by
  classical
  have hn1 : 1 ≤ n := by nlinarith
  have hchar : ∀ f : zeroOnOnesSubspace (ZMod P) n, isCand e y z f ↔
      ∃ h : Fin R, ∀ i : Fin t, f.1 (toVec (P := P) e z i) = y i h := fun f ↦ by
    refine ⟨fun hf ↦ ?_, fun ⟨h, hh⟩ i ↦ ⟨h, hh i⟩⟩
    choose h hh using hf
    have hsum : ∑ i : Fin t, y i (h i) = 0 := by
      rw [Finset.sum_congr rfl fun i _ ↦ (hh i).symm, ← map_sum f.1,
        sum_toVec_eq_ones e hz, zeroOnOnesSubspace_apply_ones f]
    exact ⟨h ⟨0, by omega⟩, fun i ↦ by rw [← (hy h).mp hsum i ⟨0, by omega⟩]; exact hh i⟩
  have hfilt_eq : (Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) n ↦
        isCand e y z f) = Finset.univ.biUnion fun h : Fin R ↦ Finset.univ.filter fun f ↦
      ∀ i : Fin t, f.1 (toVec (P := P) e z i) = y i h := by ext f; simp [hchar f]
  rw [hfilt_eq, Finset.card_biUnion]
  · have hterm : ∀ h : Fin R,
        (Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) n ↦
          ∀ i : Fin t, f.1 (toVec (P := P) e z i) = y i h).card = P ^ (n - t) := fun h ↦ by
      let lastIdx : Fin t := ⟨t - 1, by omega⟩
      have hsub_eq : (Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) n ↦
            ∀ i : Fin t, f.1 (toVec (P := P) e z i) = y i h) =
          Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) n ↦
            ∀ i : Fin (t - 1),
              f.1 (toVec (P := P) e z ⟨i.1, by omega⟩) = y ⟨i.1, by omega⟩ h := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun hf i ↦ hf ⟨i.1, by omega⟩, fun hf i ↦ ?_⟩
        by_cases hi : i.1 < t - 1
        · exact hf ⟨i.1, hi⟩
        · have hilast : i = lastIdx := by ext; simp [lastIdx]; omega
          subst hilast
          have hsum_y : y lastIdx h + ∑ j ∈ Finset.univ.erase lastIdx, y j h = 0 := by
            rw [Finset.add_sum_erase (Finset.univ : Finset (Fin t)) (fun j ↦ y j h)
              (Finset.mem_univ lastIdx)]
            exact (hy fun _ ↦ h).mpr fun _ _ ↦ rfl
          have hsum_f : f.1 (toVec (P := P) e z lastIdx) +
              ∑ j ∈ Finset.univ.erase lastIdx, f.1 (toVec (P := P) e z j) = 0 := by
            rw [Finset.add_sum_erase (Finset.univ : Finset (Fin t))
              (fun j ↦ f.1 (toVec (P := P) e z j)) (Finset.mem_univ lastIdx), ← map_sum f.1,
              sum_toVec_eq_ones e hz, zeroOnOnesSubspace_apply_ones f]
          rw [Finset.sum_congr rfl fun j hj ↦ by
            have hne : j.1 ≠ t - 1 := fun hv ↦ (Finset.mem_erase.mp hj).1 (Fin.ext hv)
            simpa using hf ⟨j.1, by have := j.isLt; omega⟩] at hsum_f
          exact (eq_neg_of_add_eq_zero_left hsum_f).trans (eq_neg_of_add_eq_zero_left hsum_y).symm
      rw [hsub_eq, card_filter_zeroOnOnesSubspace_eq hn1 _
        (linearIndependent_cons_toVec ht e hz) _, ZMod.card, (by omega : n - 1 - (t - 1) = n - t)]
    rw [Finset.sum_congr rfl fun h _ ↦ hterm h, Finset.sum_const, Finset.card_fin, smul_eq_mul]
  · intro h₁ _ h₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]
    intro f hf₁ hf₂; rw [Finset.mem_filter] at hf₁ hf₂
    exact hne (hy_inj ⟨0, by omega⟩ ((hf₁.2 ⟨0, by omega⟩).symm.trans (hf₂.2 ⟨0, by omega⟩)))

lemma card_filter_two_candidates {t m n P R : ℕ}
    [Fact (Nat.Prime P)] [NeZero P] (e : Fin n ≃ Fin t ⊕ Fin (t * m))
    (hn : n = t * (m + 1)) (ht : 3 ≤ t) {y : Fin t → Fin R → ZMod P}
    (hy : ∀ h : Fin t → Fin R, (∑ i : Fin t, y i (h i) = 0) ↔ ∀ a b : Fin t, h a = h b)
    (hy_inj : ∀ i : Fin t, Function.Injective (y i))
    {z z' : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2} (hz : z ∈ tupleSet t m)
    (hz' : z' ∈ tupleSet t m) (hshare : ∃ i₀ : Fin t, z' i₀ = z i₀) :
    (Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) n ↦
      isCand e y z f ∧ isCand e y z' f).card ≤ R * P ^ (n - pairRank (P := P) e z z') := by
  classical
  have hn1 : 1 ≤ n := by nlinarith
  obtain ⟨i₀, hi₀⟩ := hshare
  have hones_mem : (fun _ : Fin n ↦ (1 : ZMod P)) ∈ Submodule.span (ZMod P)
      (Set.range (Sum.elim (toVec (P := P) e z) (toVec (P := P) e z'))) :=
    Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩) (ones_mem_span_toVec e hz)
  let U := Finset.univ.biUnion fun h : Fin R ↦
    Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) n ↦
      ∀ x : Fin t ⊕ Fin t,
        f.1 (Sum.elim (toVec (P := P) e z) (toVec (P := P) e z') x) =
          Sum.elim (fun i ↦ y i h) (fun i ↦ y i h) x
  have hsub_union : (Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) n ↦
      isCand e y z f ∧ isCand e y z' f) ⊆ U := by
    intro f hf; obtain ⟨_, hfz, hfz'⟩ := Finset.mem_filter.mp hf
    choose h hh using hfz; choose h' hh' using hfz'
    have hsum : ∑ i : Fin t, y i (h i) = 0 := by
      rw [Finset.sum_congr rfl fun i _ ↦ (hh i).symm, ← map_sum f.1,
        sum_toVec_eq_ones e hz, zeroOnOnesSubspace_apply_ones f]
    have hsum' : ∑ i : Fin t, y i (h' i) = 0 := by
      rw [Finset.sum_congr rfl fun i _ ↦ (hh' i).symm, ← map_sum f.1,
        sum_toVec_eq_ones e hz', zeroOnOnesSubspace_apply_ones f]
    have h_eq : h i₀ = h' i₀ := hy_inj i₀ <| by
      rw [← hh i₀, ← hh' i₀]; exact congr_arg f.1 (by ext s; simp [toVec, hi₀])
    refine Finset.mem_biUnion.mpr ⟨h i₀, Finset.mem_univ _,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x ↦ ?_⟩⟩
    cases x with
    | inl i => dsimp only [Sum.elim_inl]; rw [← (hy h).mp hsum i i₀]; exact hh i
    | inr i => dsimp only [Sum.elim_inr]; rw [h_eq, ← (hy h').mp hsum' i i₀]; exact hh' i
  have hterm : ∀ h : Fin R, (Finset.univ.filter fun f : zeroOnOnesSubspace (ZMod P) n ↦
      ∀ x : Fin t ⊕ Fin t, f.1 (Sum.elim (toVec (P := P) e z) (toVec (P := P) e z') x) =
        Sum.elim (fun i ↦ y i h) (fun i ↦ y i h) x).card ≤ P ^ (n - pairRank (P := P) e z z') :=
    fun h ↦ by
      have hle := card_filter_zeroOnOnesSubspace_le_of_mem_span_range hn1
        (Sum.elim (toVec (P := P) e z) (toVec (P := P) e z')) hones_mem
        (Sum.elim (fun i ↦ y i h) (fun i ↦ y i h))
      rwa [ZMod.card] at hle
  refine (Finset.card_le_card hsub_union).trans (Finset.card_biUnion_le.trans ?_)
  exact (Finset.sum_le_sum fun h _ ↦ hterm h).trans_eq (by simp)

lemma finrank_two_tuples_bounds {t m n P : ℕ} (ht : 3 ≤ t) [Fact (Nat.Prime P)]
    (hP2 : 2 < P) (e : Fin n ≃ Fin t ⊕ Fin (t * m))
    {z z' : Fin t → (Fin t ⊕ Fin (t * m)) → Fin 2} (hz : z ∈ tupleSet t m)
    (hz' : z' ∈ tupleSet t m) (hne : z ≠ z') :
    t + 1 ≤ pairRank (P := P) e z z' ∧ pairRank (P := P) e z z' ≤ 2 * t - 1 := by
  let S := Submodule.span (ZMod P)
    (Set.range (Sum.elim (toVec (P := P) e z) (toVec (P := P) e z')))
  have hnot_li :
      ¬ LinearIndependent (ZMod P) (Sum.elim (toVec (P := P) e z) (toVec (P := P) e z')) := by
    intro hli; rw [Fintype.linearIndependent_iff] at hli
    let c : Fin t ⊕ Fin t → ZMod P := Sum.elim (fun _ ↦ 1) (fun _ ↦ -1)
    have hsum : ∑ x : Fin t ⊕ Fin t,
        c x • Sum.elim (toVec (P := P) e z) (toVec (P := P) e z') x = 0 := by
      rw [Fintype.sum_sum_type]; simp [c, sum_toVec_eq_ones e hz, sum_toVec_eq_ones e hz']
    have h0 := hli c hsum (Sum.inl ⟨0, by omega⟩); simp [c] at h0
  have hle_2t : Module.finrank (ZMod P) S ≤ 2 * t := by
    have hs := finrank_span_le_card (R := ZMod P)
      (Set.range (Sum.elim (toVec (P := P) e z) (toVec (P := P) e z')))
    rw [show (Set.range (Sum.elim (toVec (P := P) e z) (toVec (P := P) e z'))).toFinset =
      Finset.univ.image (Sum.elim (toVec (P := P) e z) (toVec (P := P) e z')) by ext; simp] at hs
    exact hs.trans (Finset.card_image_le.trans_eq (by simp [two_mul]))
  have hlt_2t : Module.finrank (ZMod P) S < 2 * t := by
    by_contra hge
    have hcard : Fintype.card (Fin t ⊕ Fin t) = 2 * t := by simp [two_mul]
    have hrank : Module.finrank (ZMod P) S = 2 * t := by omega
    exact hnot_li (linearIndependent_iff_card_eq_finrank_span.mpr (hcard.trans hrank.symm))
  have hSz_eq :
      Module.finrank (ZMod P) (Submodule.span (ZMod P) (Set.range (toVec (P := P) e z))) = t := by
    rw [finrank_span_eq_card (linearIndependent_toVec e hz), Fintype.card_fin]
  have hSz_lt : Submodule.span (ZMod P) (Set.range (toVec (P := P) e z)) < S := by
    refine lt_of_le_of_ne
      (Submodule.span_mono (by rintro _ ⟨i, rfl⟩; exact ⟨Sum.inl i, rfl⟩)) fun hEq ↦ hne <|
        toVec_injective (P := P) hP2 e <| funext fun i ↦ ?_
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun (R := ZMod P)).mp
      (hEq ▸ Submodule.subset_span ⟨Sum.inr i, rfl⟩ :
        toVec (P := P) e z' i ∈ Submodule.span (ZMod P) (Set.range (toVec (P := P) e z)))
    have hc_eq : ∀ a : Fin t, c a = if a = i then 1 else 0 := fun a ↦ by
      have hev := congr_fun hc (e.symm (Sum.inl a))
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toVec, e.apply_symm_apply,
        (mem_tupleSet.mp hz').1 i a] at hev
      rw [Finset.sum_eq_single a (fun j _ hne ↦ by simp [(mem_tupleSet.mp hz).1 j a, hne.symm])
        (by simp)] at hev
      simp only [(mem_tupleSet.mp hz).1 a a, ↓reduceIte, Fin.val_one, Nat.cast_one, mul_one]
        at hev
      by_cases hai : a = i
      · subst hai; simpa using hev
      · simpa [hai] using hev
    ext s; have hev := congr_fun hc s
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hev; rw [← hev]; simp [hc_eq]
  have hlt : t < Module.finrank (ZMod P) S := hSz_eq ▸ Submodule.finrank_lt_finrank_of_lt hSz_lt
  change t + 1 ≤ Module.finrank (ZMod P) S ∧ Module.finrank (ZMod P) S ≤ 2 * t - 1; omega

end PropSumFreeCore

end Papers.arxiv_2212_07580

end
