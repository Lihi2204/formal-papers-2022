module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tolson Bell, Alan Frieze, "Rainbow powers
   of a Hamilton cycle in G n,p", arXiv:2210.08534v2, https://arxiv.org/abs/2210.08534v2, DOI:
   https://doi.org/10.1002/jgt.23054. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.Distributions.Binomial
public import Papers.arxiv_2210_08534.Defs

import Mathlib.Data.Nat.Choose.Sum
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Stage 3 Coupling, Monotonicity, and Binomial Concentration

Upward-closed monotonicity of `subsetCardMeasure`, `setBernoulli` containment probabilities,
Chebyshev tail control for `|W₁| > 2 m₀`, and the two-stage `(W₀, W₁) ↔ X_m` coupling bound from
Section 2 of Bell and Frieze (`arXiv:2210.08534`), under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2210.08534».subsetCardMeasure_mono_card`
- `Papers.«arxiv-2210.08534».setBernoulli_real_superset`
- `Papers.«arxiv-2210.08534».setBernoulli_real_ncard_gt_le`
- `Papers.«arxiv-2210.08534».integral_subsetCardMeasure_setBernoulli_card_eq`
- `Papers.«arxiv-2210.08534».integral_subsetCardMeasure_setBernoulli_le`

## Source correspondence
Section 2 (`Proof of Theorem \ref{power}`, line 291, two-stage `(W₀, W₁)` coupling and
concentration to `X_{O(m)}`) of `main.tex` (`arXiv:2210.08534v2`).
-/

public section

namespace Papers.arxiv_2210_08534

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Monotonicity of `subsetCardMeasure` on Upward-Closed Families -/

section SubsetCardMonotonicity

/-- Real measure of `ℱ` under `subsetCardMeasure X m` expressed via filtered `powersetCard`. -/
theorem subsetCardMeasure_real_eq {X : Type*} [Fintype X] (m : ℕ) (ℱ : Set (Finset X))
    [DecidablePred (· ∈ ℱ)] :
    (subsetCardMeasure X m).real ℱ =
      (((univ : Finset X).powersetCard m |>.filter (· ∈ ℱ)).card : ℝ) /
        ((Fintype.card X).choose m : ℝ) := by
  rw [subsetCardMeasure_def, measureReal_def, Measure.uniformOfFinset_apply, ENNReal.toReal_div,
    card_powersetCard, card_univ]
  simp only [ENNReal.toReal_natCast]
  congr 2; apply congrArg Finset.card; ext A; simp

private lemma subsetCardMeasure_mono_step {X : Type*} [Fintype X] {k : ℕ}
    (hk : k + 1 ≤ Fintype.card X) {ℱ : Set (Finset X)}
    (hup : ∀ ⦃A B : Finset X⦄, A ⊆ B → A ∈ ℱ → B ∈ ℱ) :
    (subsetCardMeasure X k).real ℱ ≤ (subsetCardMeasure X (k + 1)).real ℱ := by
  classical
  rw [subsetCardMeasure_real_eq, subsetCardMeasure_real_eq]
  let N := Fintype.card X
  let Fk := (univ : Finset X).powersetCard k |>.filter (· ∈ ℱ)
  let Fk1 := (univ : Finset X).powersetCard (k + 1) |>.filter (· ∈ ℱ)
  let Pairs := (Fk ×ˢ Fk1).filter (fun p ↦ p.1 ⊆ p.2)
  have hlb : (N - k) * Fk.card ≤ Pairs.card := by
    have h1 : (N - k) * Fk.card = ∑ A ∈ Fk, (univ \ A).card := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun A hA ↦ ?_
      rw [card_sdiff_of_subset (subset_univ _), card_univ,
        (mem_powersetCard.mp (mem_filter.mp hA).1).2]
    have h2 : Pairs.card = ∑ A ∈ Fk, (Fk1.filter (fun B ↦ A ⊆ B)).card := by
      simp only [Pairs, card_filter, sum_product]
    rw [h1, h2]
    refine sum_le_sum fun A hA ↦ ?_
    obtain ⟨hAp, hAℱ⟩ := mem_filter.mp hA
    have hAc := (mem_powersetCard.mp hAp).2
    refine card_le_card_of_injOn (fun x ↦ insert x A) (fun x hx ↦ ?_) (fun x hx y _ heq ↦ ?_)
    · have hnx : x ∉ A := (mem_sdiff.mp (mem_coe.mp hx)).2
      exact mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨subset_univ _, by rw [card_insert_of_notMem hnx, hAc]⟩,
        hup (subset_insert x A) hAℱ⟩, subset_insert x A⟩)
    · have hnx : x ∉ A := (mem_sdiff.mp (mem_coe.mp hx)).2
      dsimp only at heq
      have hmem : x ∈ insert y A := by rw [← heq]; exact mem_insert_self x A
      exact (mem_insert.mp hmem).elim id fun hA ↦ absurd hA hnx
  have hub : Pairs.card ≤ (k + 1) * Fk1.card := by
    have h1 : Pairs.card = ∑ B ∈ Fk1, (Fk.filter (fun A ↦ A ⊆ B)).card := by
      simp only [Pairs, card_filter, sum_product]; rw [sum_comm]
    rw [h1]
    refine (sum_le_sum fun B hB ↦ ?_).trans_eq (by rw [sum_const, smul_eq_mul, mul_comm])
    have hBc := (mem_powersetCard.mp (mem_filter.mp hB).1).2
    refine (card_le_card (t := B.powersetCard k) fun A hA ↦ ?_).trans_eq
      (by rw [card_powersetCard, hBc, Nat.choose_succ_self_right])
    obtain ⟨hAFk, hAB⟩ := mem_filter.mp hA
    exact mem_powersetCard.mpr ⟨hAB, (mem_powersetCard.mp (mem_filter.mp hAFk).1).2⟩
  have hbinom : N.choose (k + 1) * (k + 1) = N.choose k * (N - k) :=
    Nat.choose_succ_right_eq N k
  have hc0_pos : (0 : ℝ) < (N.choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega : k ≤ N))
  have hc1_pos : (0 : ℝ) < (N.choose (k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hreal_pairs : ((N - k : ℕ) : ℝ) * (Fk.card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * (Fk1.card : ℝ) := by
    exact_mod_cast hlb.trans hub
  have hreal_binom : (N.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
      (N.choose k : ℝ) * ((N - k : ℕ) : ℝ) := by exact_mod_cast hbinom
  change (Fk.card : ℝ) / (N.choose k : ℝ) ≤ (Fk1.card : ℝ) / (N.choose (k + 1) : ℝ)
  rw [div_le_div_iff₀ hc0_pos hc1_pos]
  have hprod : ((k + 1 : ℕ) : ℝ) * ((Fk.card : ℝ) * (N.choose (k + 1) : ℝ)) ≤
      ((k + 1 : ℕ) : ℝ) * ((Fk1.card : ℝ) * (N.choose k : ℝ)) := calc
    ((k + 1 : ℕ) : ℝ) * ((Fk.card : ℝ) * (N.choose (k + 1) : ℝ))
        = ((N.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) * (Fk.card : ℝ) := by ring
    _ = ((N.choose k : ℝ) * ((N - k : ℕ) : ℝ)) * (Fk.card : ℝ) := by rw [hreal_binom]
    _ = (N.choose k : ℝ) * (((N - k : ℕ) : ℝ) * (Fk.card : ℝ)) := by ring
    _ ≤ (N.choose k : ℝ) * (((k + 1 : ℕ) : ℝ) * (Fk1.card : ℝ)) :=
        mul_le_mul_of_nonneg_left hreal_pairs hc0_pos.le
    _ = ((k + 1 : ℕ) : ℝ) * ((Fk1.card : ℝ) * (N.choose k : ℝ)) := by ring
  exact le_of_mul_le_mul_left hprod hk1_pos

/-- Monotonicity of `subsetCardMeasure X ·` for upward-closed families `ℱ`. -/
theorem subsetCardMeasure_mono_card {X : Type*} [Fintype X] {k m : ℕ}
    (hkm : k ≤ m) (hm : m ≤ Fintype.card X) {ℱ : Set (Finset X)}
    (hup : ∀ ⦃A B : Finset X⦄, A ⊆ B → A ∈ ℱ → B ∈ ℱ) :
    (subsetCardMeasure X k).real ℱ ≤ (subsetCardMeasure X m).real ℱ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  induction d with
  | zero => simp
  | succ n ih =>
    have hstep1 : (subsetCardMeasure X k).real ℱ ≤ (subsetCardMeasure X (k + n)).real ℱ :=
      ih (by omega) (by omega)
    exact hstep1.trans (subsetCardMeasure_mono_step (by omega) hup)

end SubsetCardMonotonicity

/-! ### 2. `setBernoulli` Superset Probabilities and Binomial Variance Bound -/

section SetBernoulliHelpers

/-- On a finite ground set, the `setBernoulli` probability that `W₁` contains a fixed
subset `T ⊆ U` equals `p₁ ^ |T|`. -/
theorem setBernoulli_real_superset {X : Type*}
    {U T : Finset X} (hTU : T ⊆ U) (p₁ : unitInterval) :
    setBer((U : Set X), p₁).real {W₁ : Set X | (T : Set X) ⊆ W₁} = (p₁ : ℝ) ^ T.card := by
  classical
  rw [measureReal_def, setBernoulli_apply']
  have hpre : (fun (q : X → Prop) ↦ {i | q i}) ⁻¹' {W₁ : Set X | (T : Set X) ⊆ W₁} =
      Set.pi (T : Set X) (fun _ ↦ ({True} : Set Prop)) := by
    ext q
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.subset_def, Finset.mem_coe, Set.mem_pi,
      Set.mem_singleton_iff, eq_iff_iff, iff_true]
  rw [hpre, Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hprod : ∏ i ∈ T, Ber(i ∈ (U : Set X), False, p₁) ({True} : Set Prop) =
      ∏ _i ∈ T, (unitInterval.toNNReal p₁ : ℝ≥0∞) := by
    refine prod_congr rfl fun i hi ↦ ?_
    have hiU : (i ∈ (U : Set X)) = True := propext ⟨fun _ ↦ trivial, fun _ ↦ hTU hi⟩
    rw [hiU]
    exact bernoulliMeasure_apply_of_mem_of_notMem p₁ MeasurableSet.of_discrete rfl (by simp)
  rw [hprod, prod_const, ENNReal.toReal_pow]
  simp

/-- On a finite ground set, the `setBernoulli` probability that `W₁` contains `T₁ ∪ T₂`
for `T₁, T₂ ⊆ U` equals `p₁ ^ (T₁ ∪ T₂).card`. -/
theorem setBernoulli_real_union_superset {X : Type*} [DecidableEq X]
    {U T₁ T₂ : Finset X} (hT₁ : T₁ ⊆ U) (hT₂ : T₂ ⊆ U) (p₁ : unitInterval) :
    setBer((U : Set X), p₁).real {W₁ : Set X | (T₁ : Set X) ⊆ W₁ ∧ (T₂ : Set X) ⊆ W₁} =
      (p₁ : ℝ) ^ (T₁ ∪ T₂).card := by
  have heq : {W₁ : Set X | (T₁ : Set X) ⊆ W₁ ∧ (T₂ : Set X) ⊆ W₁} =
      {W₁ : Set X | ((T₁ ∪ T₂ : Finset X) : Set X) ⊆ W₁} := by
    ext W₁; simp [coe_union, Set.union_subset_iff]
  rw [heq]
  exact setBernoulli_real_superset (union_subset hT₁ hT₂) p₁

private lemma sum_binomial_eq_one (m : ℕ) (p : ℝ) :
    ∑ k ∈ range (m + 1), (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k) = 1 := by
  calc ∑ k ∈ range (m + 1), (m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)
      = ∑ k ∈ range (m + 1), p ^ k * (1 - p) ^ (m - k) * (m.choose k : ℝ) :=
        sum_congr rfl fun _ _ ↦ by ring
    _ = (p + (1 - p)) ^ m := (add_pow p (1 - p) m).symm
    _ = 1 := by rw [add_sub_cancel, one_pow]

private lemma binomial_variance_sum_eq (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
        ((k : ℝ) - (n : ℝ) * p) ^ 2 =
      (n : ℝ) * p * (1 - p) := by
  have hsum0 := sum_binomial_eq_one n p
  have hsum1 : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (k : ℝ) =
      (n : ℝ) * p := by
    cases n with
    | zero => simp
    | succ m =>
      rw [sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, add_zero]
      have hterm : ∑ x ∈ range (m + 1), ((m + 1).choose (x + 1) : ℝ) * p ^ (x + 1) *
            (1 - p) ^ (m + 1 - (x + 1)) * ((x + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * p * ∑ x ∈ range (m + 1),
            (m.choose x : ℝ) * p ^ x * (1 - p) ^ (m - x) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        have hch : (m + 1).choose (x + 1) * (x + 1) = (m + 1) * m.choose x := by
          rw [← Nat.add_one_mul_choose_eq m x, Nat.mul_comm]
        have hchR : ((m + 1).choose (x + 1) : ℝ) * ((x + 1 : ℕ) : ℝ) =
            ((m + 1 : ℕ) : ℝ) * (m.choose x : ℝ) := by exact_mod_cast hch
        have hp : p ^ (x + 1) = p * p ^ x := pow_succ' p x
        have hs : m + 1 - (x + 1) = m - x := by omega
        rw [hs, hp]
        calc ((m + 1).choose (x + 1) : ℝ) * (p * p ^ x) * (1 - p) ^ (m - x) * ((x + 1 : ℕ) : ℝ)
            = (((m + 1).choose (x + 1) : ℝ) * ((x + 1 : ℕ) : ℝ)) *
                (p * p ^ x * (1 - p) ^ (m - x)) := by ring
          _ = (((m + 1 : ℕ) : ℝ) * (m.choose x : ℝ)) * (p * p ^ x * (1 - p) ^ (m - x)) := by
                rw [hchR]
          _ = ((m + 1 : ℕ) : ℝ) * p * ((m.choose x : ℝ) * p ^ x * (1 - p) ^ (m - x)) := by ring
      rw [hterm, sum_binomial_eq_one m p, mul_one]
  have hsum2 : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
        ((k : ℝ) * ((k : ℝ) - 1)) =
      (n : ℝ) * ((n : ℝ) - 1) * p ^ 2 := by
    rcases n with _ | _ | m
    · simp
    · simp [sum_range_succ]
    · rw [sum_range_succ', sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, add_zero, zero_mul]
      have hterm : ∑ x ∈ range (m + 1), ((m + 2).choose (x + 2) : ℝ) * p ^ (x + 2) *
            (1 - p) ^ (m + 2 - (x + 2)) *
            (((x + 2 : ℕ) : ℝ) * (((x + 2 : ℕ) : ℝ) - 1)) =
          ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * p ^ 2 *
            ∑ x ∈ range (m + 1), (m.choose x : ℝ) * p ^ x * (1 - p) ^ (m - x) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        have hch1 : (m + 2).choose (x + 2) * (x + 2) = (m + 2) * (m + 1).choose (x + 1) := by
          rw [← Nat.add_one_mul_choose_eq (m + 1) (x + 1), Nat.mul_comm]
        have hch2 : (m + 1).choose (x + 1) * (x + 1) = (m + 1) * m.choose x := by
          rw [← Nat.add_one_mul_choose_eq m x, Nat.mul_comm]
        have hch : (m + 2).choose (x + 2) * (x + 2) * (x + 1) =
            (m + 2) * (m + 1) * m.choose x := by
          calc (m + 2).choose (x + 2) * (x + 2) * (x + 1)
              = (m + 2) * ((m + 1).choose (x + 1) * (x + 1)) := by rw [hch1, Nat.mul_assoc]
            _ = (m + 2) * (m + 1) * m.choose x := by rw [hch2, Nat.mul_assoc]
        have hchR : ((m + 2).choose (x + 2) : ℝ) * ((x + 2 : ℕ) : ℝ) *
            (((x + 2 : ℕ) : ℝ) - 1) =
            ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose x : ℝ) := by
          have : ((x + 2 : ℕ) : ℝ) - 1 = ((x + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [this]; exact_mod_cast hch
        have hp : p ^ (x + 2) = p ^ 2 * p ^ x := by rw [Nat.add_comm x 2, pow_add]
        have hs : m + 2 - (x + 2) = m - x := by omega
        rw [hs, hp]
        calc ((m + 2).choose (x + 2) : ℝ) * (p ^ 2 * p ^ x) * (1 - p) ^ (m - x) *
                (((x + 2 : ℕ) : ℝ) * (((x + 2 : ℕ) : ℝ) - 1))
            = (((m + 2).choose (x + 2) : ℝ) * ((x + 2 : ℕ) : ℝ) *
                (((x + 2 : ℕ) : ℝ) - 1)) * (p ^ 2 * p ^ x * (1 - p) ^ (m - x)) := by ring
          _ = (((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose x : ℝ)) *
                (p ^ 2 * p ^ x * (1 - p) ^ (m - x)) := by rw [hchR]
          _ = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * p ^ 2 *
                ((m.choose x : ℝ) * p ^ x * (1 - p) ^ (m - x)) := by ring
      rw [hterm, sum_binomial_eq_one m p, mul_one]; push_cast; ring
  have hexpand : ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
        ((k : ℝ) - (n : ℝ) * p) ^ 2 =
      (∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
          ((k : ℝ) * ((k : ℝ) - 1))) +
        (1 - 2 * (n : ℝ) * p) *
          (∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (k : ℝ)) +
        ((n : ℝ) * p) ^ 2 *
          (∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun k _ ↦ by ring
  rw [hexpand, hsum2, hsum1, hsum0]
  ring

/-- Chebyshev cardinality bound for `setBernoulli`: for `1 ≤ m₀` and `p₁ = m₀ / |X|`,
the probability that `W₁ ⊆ U` has `|W₁| > 2 m₀` is at most `1 / m₀`. -/
theorem setBernoulli_real_ncard_gt_le {X : Type*} [Fintype X]
    {U : Finset X} {m₀ : ℕ} (hm₀ : 1 ≤ m₀) (p₁ : unitInterval)
    (hp₁ : (p₁ : ℝ) = (m₀ : ℝ) / (Fintype.card X : ℝ)) :
    setBer((U : Set X), p₁).real {W₁ : Set X | W₁ ⊆ (U : Set X) ∧ 2 * m₀ < W₁.ncard} ≤
      1 / (m₀ : ℝ) := by
  classical
  let n := U.card
  let p : ℝ := (p₁ : ℝ)
  have hnp : (n : ℝ) * p ≤ (m₀ : ℝ) := by
    rcases Nat.eq_zero_or_pos (Fintype.card X) with hX0 | hXpos
    · have : n = 0 := (card_le_univ U).trans_eq hX0 |> Nat.le_zero.mp
      simp [this, Nat.cast_nonneg]
    · have hU_le : (n : ℝ) ≤ (Fintype.card X : ℝ) := by exact_mod_cast card_le_univ U
      have hp_nn : 0 ≤ p := p₁.2.1
      calc (n : ℝ) * p ≤ (Fintype.card X : ℝ) * p := mul_le_mul_of_nonneg_right hU_le hp_nn
        _ = (m₀ : ℝ) := by
            dsimp only [p]; rw [hp₁]; have hne : (Fintype.card X : ℝ) ≠ 0 := by positivity
            field_simp
  let F (k : ℕ) : Set (Set X) := {W₁ : Set X | W₁ ⊆ (U : Set X) ∧ W₁.ncard = k}
  have hsub : {W₁ : Set X | W₁ ⊆ (U : Set X) ∧ 2 * m₀ < W₁.ncard} ⊆
      ⋃ k ∈ Ioc (2 * m₀) n, F k := by
    intro W₁ ⟨hWU, hgt⟩
    refine Set.mem_iUnion₂.mpr ⟨W₁.ncard, mem_Ioc.mpr ⟨hgt, ?_⟩, ⟨hWU, rfl⟩⟩
    exact (Set.ncard_le_ncard hWU U.finite_toSet).trans_eq (Set.ncard_coe_finset U)
  have hF_eq : ∀ k : ℕ, setBer((U : Set X), p₁).real (F k) =
      (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := fun k ↦ by
    have hmap := map_ncard_setBernoulli_real_singleton (U.finite_toSet) p₁ k
    rw [measureReal_def, map_ncard_setBernoulli_apply, ← measureReal_def] at hmap
    simpa [F, n, p, Set.ncard_coe_finset] using hmap
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := by positivity
  have hsum_tail : (m₀ : ℝ) ^ 2 *
      setBer((U : Set X), p₁).real {W₁ : Set X | W₁ ⊆ (U : Set X) ∧ 2 * m₀ < W₁.ncard} ≤
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) *
        ((k : ℝ) - (n : ℝ) * p) ^ 2 := by
    have hm1 : setBer((U : Set X), p₁).real {W₁ : Set X | W₁ ⊆ (U : Set X) ∧ 2 * m₀ < W₁.ncard} ≤
        ∑ k ∈ Ioc (2 * m₀) n, (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) := by
      refine (measureReal_mono hsub (measure_ne_top _ _)).trans ?_
      refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
      exact sum_congr rfl fun k _ ↦ hF_eq k
    refine (mul_le_mul_of_nonneg_left hm1 (sq_nonneg _)).trans ?_
    rw [mul_sum]
    have hIoc_sub : Ioc (2 * m₀) n ⊆ range (n + 1) := fun k hk ↦
      mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp hk).2)
    refine (sum_le_sum fun k hk ↦ ?_).trans (sum_le_sum_of_subset_of_nonneg hIoc_sub
      fun k _ _ ↦ mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg p₁.2.1 _)) (pow_nonneg (sub_nonneg.mpr p₁.2.2) _)) (sq_nonneg _))
    have hk_gt : (2 * m₀ : ℝ) < (k : ℝ) := by exact_mod_cast (mem_Ioc.mp hk).1
    have hsq : (m₀ : ℝ) ^ 2 ≤ ((k : ℝ) - (n : ℝ) * p) ^ 2 := by nlinarith
    calc (m₀ : ℝ) ^ 2 * ((n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k))
        = (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (m₀ : ℝ) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsq (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg p₁.2.1 _)) (pow_nonneg (sub_nonneg.mpr p₁.2.2) _))
  have hvar : (m₀ : ℝ) ^ 2 *
      setBer((U : Set X), p₁).real {W₁ : Set X | W₁ ⊆ (U : Set X) ∧ 2 * m₀ < W₁.ncard} ≤
      (m₀ : ℝ) := by
    refine hsum_tail.trans ((binomial_variance_sum_eq n p).le.trans ?_)
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr p₁.2.2
    have h1p1 : 1 - p ≤ 1 := sub_le_self 1 p₁.2.1
    calc (n : ℝ) * p * (1 - p) ≤ (n : ℝ) * p * 1 :=
          mul_le_mul_of_nonneg_left h1p1 (mul_nonneg (Nat.cast_nonneg _) p₁.2.1)
      _ = (n : ℝ) * p := mul_one _
      _ ≤ (m₀ : ℝ) := hnp
  rw [le_div_iff₀ hm₀_pos]
  nlinarith

end SetBernoulliHelpers

/-! ### 3. Two-Stage Coupling `(W₀, W₁) ↔ X_m` -/

section TwoStageCoupling

private lemma card_disjoint_union_pairs {X : Type*} [Fintype X] [DecidableEq X]
    (m₀ j : ℕ) (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    ∑ W₀ ∈ (univ : Finset X).powersetCard m₀,
        (((univ \ W₀).powersetCard j).filter (fun W₁ ↦ W₀ ∪ W₁ ∈ ℱ)).card =
      (m₀ + j).choose m₀ *
        (((univ : Finset X).powersetCard (m₀ + j)).filter (fun Z ↦ Z ∈ ℱ)).card := by
  let LHS := ((univ : Finset X).powersetCard m₀).sigma fun W₀ ↦
    ((univ \ W₀).powersetCard j).filter (fun W₁ ↦ W₀ ∪ W₁ ∈ ℱ)
  let RHS := (((univ : Finset X).powersetCard (m₀ + j)).filter (fun Z ↦ Z ∈ ℱ)).sigma
    fun Z ↦ Z.powersetCard m₀
  have hLHS : LHS.card = ∑ W₀ ∈ (univ : Finset X).powersetCard m₀,
      (((univ \ W₀).powersetCard j).filter (fun W₁ ↦ W₀ ∪ W₁ ∈ ℱ)).card :=
    Finset.card_sigma _ _
  have hRHS : RHS.card = (m₀ + j).choose m₀ *
      (((univ : Finset X).powersetCard (m₀ + j)).filter (fun Z ↦ Z ∈ ℱ)).card := by
    dsimp only [RHS]
    rw [Finset.card_sigma, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun Z hZ ↦ ?_
    rw [card_powersetCard, (mem_powersetCard.mp (mem_filter.mp hZ).1).2]
  rw [← hLHS, ← hRHS]
  refine card_bij (fun p _ ↦ ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_
  · rintro ⟨W₀, W₁⟩ hp
    obtain ⟨hW₀, hW₁⟩ := mem_sigma.mp hp
    obtain ⟨hW₁p, hmem⟩ := mem_filter.mp hW₁
    obtain ⟨hW₁sub, hW₁c⟩ := mem_powersetCard.mp hW₁p
    have hdisj : Disjoint W₀ W₁ := disjoint_left.mpr fun x hxW₀ hxW₁ ↦
      (mem_sdiff.mp (hW₁sub hxW₁)).2 hxW₀
    have hZc : (W₀ ∪ W₁).card = m₀ + j := by
      rw [card_union_of_disjoint hdisj, (mem_powersetCard.mp hW₀).2, hW₁c]
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hZc⟩, hmem⟩,
      mem_powersetCard.mpr ⟨subset_union_left, (mem_powersetCard.mp hW₀).2⟩⟩
  · rintro ⟨W₀, W₁⟩ hp₁ ⟨W₀', W₁'⟩ hp₂ heq
    dsimp only at heq
    obtain ⟨hU, rfl⟩ := Sigma.mk.inj_iff.mp heq
    rw [Sigma.mk.inj_iff]
    refine ⟨rfl, heq_of_eq ?_⟩
    have hdisj₁ : Disjoint W₀ W₁ := disjoint_left.mpr fun x hx₀ hx₁ ↦
      (mem_sdiff.mp ((mem_powersetCard.mp (mem_filter.mp (mem_sigma.mp hp₁).2).1).1 hx₁)).2 hx₀
    have hdisj₂ : Disjoint W₀ W₁' := disjoint_left.mpr fun x hx₀ hx₁ ↦
      (mem_sdiff.mp ((mem_powersetCard.mp (mem_filter.mp (mem_sigma.mp hp₂).2).1).1 hx₁)).2 hx₀
    have hs := congrArg (· \ W₀) hU
    simpa [union_sdiff_left, hdisj₁.sdiff_eq_right, hdisj₂.sdiff_eq_right] using hs
  · rintro ⟨Z, W₀⟩ hq
    obtain ⟨hZ, hW₀⟩ := mem_sigma.mp hq
    obtain ⟨hZp, hZℱ⟩ := mem_filter.mp hZ
    obtain ⟨hW₀Z, hW₀c⟩ := mem_powersetCard.mp hW₀
    have hZc := (mem_powersetCard.mp hZp).2
    refine ⟨⟨W₀, Z \ W₀⟩, mem_sigma.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hW₀c⟩,
      mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, ?_⟩⟩, ?_⟩
    · intro x hx
      obtain ⟨_, hxnot⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_univ _, hxnot⟩
    · rw [card_sdiff_of_subset hW₀Z, hZc, hW₀c]; omega
    · rw [union_sdiff_of_subset hW₀Z]; exact hZℱ
    · dsimp only; rw [union_sdiff_of_subset hW₀Z]

/-- Exact union-measure identity: averaging over `W₀ ~ subsetCardMeasure X m₀` the `setBernoulli`
probability that `W₁ ⊆ univ \ W₀` has size `j` and `W₀ ∪ W₁ ∈ ℱ` equals
`Bin(N - m₀, p₁).real {j} * (subsetCardMeasure X (m₀ + j)).real ℱ`. -/
theorem integral_subsetCardMeasure_setBernoulli_card_eq {X : Type*} [Fintype X] [DecidableEq X]
    {m₀ j : ℕ} (hmj : m₀ + j ≤ Fintype.card X) (p₁ : unitInterval) (ℱ : Set (Finset X)) :
    ∫ W₀ : Finset X,
        setBer(((univ \ W₀ : Finset X) : Set X), p₁).real
          {W₁ : Set X | ∃ W₁f : Finset X,
            (W₁f : Set X) = W₁ ∧ W₁f ⊆ univ \ W₀ ∧ W₁f.card = j ∧ W₀ ∪ W₁f ∈ ℱ}
      ∂(subsetCardMeasure X m₀) =
      Bin(Fintype.card X - m₀, p₁).real {j} * (subsetCardMeasure X (m₀ + j)).real ℱ := by
  classical
  let N := Fintype.card X
  rw [subsetCardMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
    Finset.integral_uniformOn_finset, smul_eq_mul, card_powersetCard, card_univ]
  have hterm : ∀ W₀ ∈ (univ : Finset X).powersetCard m₀,
      setBer(((univ \ W₀ : Finset X) : Set X), p₁).real
        {W₁ : Set X | ∃ W₁f : Finset X,
          (W₁f : Set X) = W₁ ∧ W₁f ⊆ univ \ W₀ ∧ W₁f.card = j ∧ W₀ ∪ W₁f ∈ ℱ} =
      (((univ \ W₀).powersetCard j |>.filter (fun W₁f ↦ W₀ ∪ W₁f ∈ ℱ)).card : ℝ) *
        ((p₁ : ℝ) ^ j * (1 - p₁ : ℝ) ^ (N - m₀ - j)) := fun W₀ hW₀ ↦ by
    let F := (univ \ W₀).powersetCard j |>.filter (fun W₁f ↦ W₀ ∪ W₁f ∈ ℱ)
    have hset : {W₁ : Set X | ∃ W₁f : Finset X,
        (W₁f : Set X) = W₁ ∧ W₁f ⊆ univ \ W₀ ∧ W₁f.card = j ∧ W₀ ∪ W₁f ∈ ℱ} =
        ⋃ W₁f ∈ F, {(W₁f : Set X)} := by
      ext W₁
      simp only [F, Set.mem_ofPred_eq, Set.mem_iUnion, mem_filter, mem_powersetCard,
        Set.mem_singleton_iff, exists_prop]
      exact ⟨fun ⟨W₁f, h1, h2, h3, h4⟩ ↦ ⟨W₁f, ⟨⟨h2, h3⟩, h4⟩, h1.symm⟩,
        fun ⟨W₁f, ⟨⟨h2, h3⟩, h4⟩, h1⟩ ↦ ⟨W₁f, h1.symm, h2, h3, h4⟩⟩
    have hdisj : Set.PairwiseDisjoint (F : Set (Finset X)) fun W₁f ↦ ({(W₁f : Set X)} : Set _) :=
      fun _ _ _ _ hAB ↦ Set.disjoint_singleton.mpr (fun h ↦ hAB (Finset.coe_injective h))
    have hmeas : ∀ W₁f ∈ F, MeasurableSet ({(W₁f : Set X)} : Set (Set X)) := fun _ _ ↦
      (Set.finite_singleton _).measurableSet
    rw [hset, measureReal_biUnion_finset hdisj hmeas (fun _ _ ↦ measure_ne_top _ _)]
    have hsing : ∀ W₁f ∈ F,
        setBer(((univ \ W₀ : Finset X) : Set X), p₁).real {(W₁f : Set X)} =
          (p₁ : ℝ) ^ j * (1 - p₁ : ℝ) ^ (N - m₀ - j) := fun W₁f hW₁f ↦ by
      obtain ⟨hsub, hc⟩ := mem_powersetCard.mp (mem_filter.mp hW₁f).1
      rw [setBernoulli_real_singleton p₁ (Finset.coe_subset.mpr hsub) (univ \ W₀).finite_toSet,
        Set.ncard_coe_finset, hc, ← Finset.coe_sdiff, Set.ncard_coe_finset,
        card_sdiff_of_subset hsub, card_sdiff_of_subset (subset_univ _), card_univ,
        (mem_powersetCard.mp hW₀).2, hc]
    rw [sum_congr rfl hsing, sum_const, nsmul_eq_mul]
  rw [sum_congr rfl hterm, ← sum_mul]
  have hcountF := card_disjoint_union_pairs (X := X) m₀ j ℱ
  have hcountU : N.choose m₀ * (N - m₀).choose j =
      (m₀ + j).choose m₀ * N.choose (m₀ + j) := by
    have h0 := card_disjoint_union_pairs (X := X) m₀ j Set.univ
    have hinner : ∀ W₀ ∈ (univ : Finset X).powersetCard m₀,
        (((univ \ W₀).powersetCard j).filter
          (fun W₁ ↦ W₀ ∪ W₁ ∈ (Set.univ : Set (Finset X)))).card =
        (N - m₀).choose j := fun W₀ hW₀ ↦ by
      simp only [Set.mem_univ, filter_true, card_powersetCard,
        card_sdiff_of_subset (subset_univ _), card_univ, (mem_powersetCard.mp hW₀).2]; rfl
    rw [sum_congr rfl hinner, sum_const, card_powersetCard, card_univ, smul_eq_mul] at h0
    simpa only [Set.mem_univ, filter_true, card_powersetCard, card_univ] using h0
  have hcountF_R : (∑ W₀ ∈ (univ : Finset X).powersetCard m₀,
      (((univ \ W₀).powersetCard j).filter (fun W₁ ↦ W₀ ∪ W₁ ∈ ℱ)).card : ℝ) =
      ((m₀ + j).choose m₀ : ℝ) *
        ((((univ : Finset X).powersetCard (m₀ + j)).filter (fun Z ↦ Z ∈ ℱ)).card : ℝ) := by
    exact_mod_cast hcountF
  have hcountU_R : (N.choose m₀ : ℝ) * ((N - m₀).choose j : ℝ) =
      ((m₀ + j).choose m₀ : ℝ) * (N.choose (m₀ + j) : ℝ) := by
    exact_mod_cast hcountU
  rw [hcountF_R, subsetCardMeasure_real_eq, binomial_real_singleton]
  have hc0 : (N.choose m₀ : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
  have hcm : (N.choose (m₀ + j) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hmj)).ne'
  have hcm0 : ((m₀ + j).choose m₀ : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (Nat.choose_pos (Nat.le_add_right m₀ j))).ne'
  change ((N.choose m₀ : ℝ))⁻¹ * (((m₀ + j).choose m₀ : ℝ) *
      ((((univ : Finset X).powersetCard (m₀ + j)).filter (· ∈ ℱ)).card : ℝ) *
      ((p₁ : ℝ) ^ j * (1 - (p₁ : ℝ)) ^ (N - m₀ - j))) =
    ((N - m₀).choose j : ℝ) * (p₁ : ℝ) ^ j * (1 - (p₁ : ℝ)) ^ (N - m₀ - j) *
      (((((univ : Finset X).powersetCard (m₀ + j)).filter (· ∈ ℱ)).card : ℝ) /
        (N.choose (m₀ + j) : ℝ))
  field_simp [hc0, hcm, hcm0]
  linear_combination -((((univ : Finset X).powersetCard (m₀ + j)).filter (· ∈ ℱ)).card : ℝ) *
    (p₁ : ℝ) ^ j * (1 - (p₁ : ℝ)) ^ (N - m₀ - j) * hcountU_R

/-- Two-stage coupling inequality: for an upward-closed family `ℱ`, `1 ≤ m₀`, `3 * m₀ ≤ m ≤ |X|`,
and `p₁ = m₀ / |X|`, the `subsetCardMeasure X m₀`-average of `setBernoulli` success probabilities
is bounded above by `(subsetCardMeasure X m).real ℱ + 1 / m₀`. -/
theorem integral_subsetCardMeasure_setBernoulli_le {X : Type*} [Fintype X] [DecidableEq X]
    {m₀ m : ℕ} (hm₀ : 1 ≤ m₀) (h3m : 3 * m₀ ≤ m) (hmN : m ≤ Fintype.card X)
    (p₁ : unitInterval) (hp₁ : (p₁ : ℝ) = (m₀ : ℝ) / (Fintype.card X : ℝ))
    {ℱ : Set (Finset X)} (hup : ∀ ⦃A B : Finset X⦄, A ⊆ B → A ∈ ℱ → B ∈ ℱ) :
    ∫ W₀ : Finset X,
        setBer(((univ \ W₀ : Finset X) : Set X), p₁).real
          {W₁ : Set X | W₁ ⊆ ((univ \ W₀ : Finset X) : Set X) ∧
            ∃ W₁f : Finset X, (W₁f : Set X) = W₁ ∧ W₀ ∪ W₁f ∈ ℱ}
      ∂(subsetCardMeasure X m₀) ≤
      (subsetCardMeasure X m).real ℱ + 1 / (m₀ : ℝ) := by
  classical
  have hm₀N : m₀ ≤ Fintype.card X := by omega
  have := isProbabilityMeasure_subsetCardMeasure X hm₀N
  let goodTail (j : ℕ) (W₀ : Finset X) : Set (Set X) :=
    {W₁ : Set X | ∃ W₁f : Finset X,
      (W₁f : Set X) = W₁ ∧ W₁f ⊆ univ \ W₀ ∧ W₁f.card = j ∧ W₀ ∪ W₁f ∈ ℱ}
  let bigTail (W₀ : Finset X) : Set (Set X) :=
    {W₁ : Set X | W₁ ⊆ ((univ \ W₀ : Finset X) : Set X) ∧ 2 * m₀ < W₁.ncard}
  have hpw : ∀ W₀ : Finset X,
      setBer(((univ \ W₀ : Finset X) : Set X), p₁).real
        {W₁ : Set X | W₁ ⊆ ((univ \ W₀ : Finset X) : Set X) ∧
          ∃ W₁f : Finset X, (W₁f : Set X) = W₁ ∧ W₀ ∪ W₁f ∈ ℱ} ≤
      (∑ j ∈ range (2 * m₀ + 1),
          setBer(((univ \ W₀ : Finset X) : Set X), p₁).real (goodTail j W₀)) +
        1 / (m₀ : ℝ) := fun W₀ ↦ by
    have hcov : {W₁ : Set X | W₁ ⊆ ((univ \ W₀ : Finset X) : Set X) ∧
          ∃ W₁f : Finset X, (W₁f : Set X) = W₁ ∧ W₀ ∪ W₁f ∈ ℱ} ⊆
        (⋃ j ∈ range (2 * m₀ + 1), goodTail j W₀) ∪ bigTail W₀ := by
      rintro W₁ ⟨hWU, W₁f, rfl, hmem⟩
      by_cases hc : W₁f.card ≤ 2 * m₀
      · left; exact Set.mem_iUnion₂.mpr ⟨W₁f.card, mem_range.mpr (by omega),
          ⟨W₁f, rfl, Finset.coe_subset.mp hWU, rfl, hmem⟩⟩
      · right; refine ⟨hWU, ?_⟩
        rw [Set.ncard_coe_finset]; omega
    have hdisj : Set.PairwiseDisjoint (range (2 * m₀ + 1) : Set ℕ) (fun j ↦ goodTail j W₀) := by
      intro a _ b _ hab
      rw [Function.onFun, Set.disjoint_left]
      rintro W₁ ⟨W₁a, hWa, _, ha, _⟩ ⟨W₁b, hWb, _, hb, _⟩
      have heq : W₁a = W₁b := Finset.coe_injective (hWa.trans hWb.symm)
      exact hab (ha.symm.trans (heq ▸ hb))
    have hmeas : ∀ j ∈ range (2 * m₀ + 1), MeasurableSet (goodTail j W₀) := fun j _ ↦ by
      refine (Set.Finite.subset (univ \ W₀).finite_toSet.finite_subsets
        fun W₁ (h : W₁ ∈ goodTail j W₀) ↦ ?_).measurableSet
      rcases h with ⟨W₁f, rfl, hsub, _⟩
      exact Finset.coe_subset.mpr hsub
    refine ((measureReal_mono hcov (measure_ne_top _ _)).trans (measureReal_union_le _ _)).trans ?_
    rw [measureReal_biUnion_finset hdisj hmeas (fun _ _ ↦ measure_ne_top _ _)]
    have hbig : setBer(((univ \ W₀ : Finset X) : Set X), p₁).real (bigTail W₀) ≤ 1 / (m₀ : ℝ) :=
      setBernoulli_real_ncard_gt_le (U := univ \ W₀) hm₀ p₁ hp₁
    linarith
  have hint_mono : ∫ W₀, setBer(((univ \ W₀ : Finset X) : Set X), p₁).real
        {W₁ : Set X | W₁ ⊆ ((univ \ W₀ : Finset X) : Set X) ∧
          ∃ W₁f : Finset X, (W₁f : Set X) = W₁ ∧ W₀ ∪ W₁f ∈ ℱ} ∂(subsetCardMeasure X m₀) ≤
      ∫ W₀, (∑ j ∈ range (2 * m₀ + 1),
          setBer(((univ \ W₀ : Finset X) : Set X), p₁).real (goodTail j W₀)) +
        1 / (m₀ : ℝ) ∂(subsetCardMeasure X m₀) :=
    integral_mono Integrable.of_finite Integrable.of_finite hpw
  have hint_add : ∫ W₀, (∑ j ∈ range (2 * m₀ + 1),
          setBer(((univ \ W₀ : Finset X) : Set X), p₁).real (goodTail j W₀)) +
        1 / (m₀ : ℝ) ∂(subsetCardMeasure X m₀) =
      (∑ j ∈ range (2 * m₀ + 1),
        ∫ W₀, setBer(((univ \ W₀ : Finset X) : Set X), p₁).real (goodTail j W₀)
          ∂(subsetCardMeasure X m₀)) + 1 / (m₀ : ℝ) := by
    rw [integral_add Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul]
    congr 1
    simp_rw [subsetCardMeasure_def, ← Finset.uniformOn_coe_finset_eq_uniformOfFinset,
      Finset.integral_uniformOn_finset, smul_eq_mul, mul_sum]
    rw [sum_comm]
  have hsum_j : ∑ j ∈ range (2 * m₀ + 1),
      ∫ W₀, setBer(((univ \ W₀ : Finset X) : Set X), p₁).real (goodTail j W₀)
        ∂(subsetCardMeasure X m₀) ≤
      (subsetCardMeasure X m).real ℱ := by
    have hj_term : ∀ j ∈ range (2 * m₀ + 1),
        ∫ W₀, setBer(((univ \ W₀ : Finset X) : Set X), p₁).real (goodTail j W₀)
          ∂(subsetCardMeasure X m₀) ≤
        Bin(Fintype.card X - m₀, p₁).real {j} * (subsetCardMeasure X m).real ℱ := fun j hj ↦ by
      have hjle : j ≤ 2 * m₀ := Nat.lt_succ_iff.mp (mem_range.mp hj)
      have hmj : m₀ + j ≤ Fintype.card X := by omega
      rw [integral_subsetCardMeasure_setBernoulli_card_eq hmj p₁ ℱ]
      exact mul_le_mul_of_nonneg_left
        (subsetCardMeasure_mono_card (by omega) hmN hup) measureReal_nonneg
    refine (sum_le_sum hj_term).trans ?_
    rw [← sum_mul]
    have hbin_prob : ∑ j ∈ range (2 * m₀ + 1), Bin(Fintype.card X - m₀, p₁).real {j} ≤ 1 := by
      have hdisj : Set.PairwiseDisjoint (range (2 * m₀ + 1) : Set ℕ) fun j ↦ ({j} : Set ℕ) :=
        fun _ _ _ _ hab ↦ Set.disjoint_singleton.mpr hab
      rw [← measureReal_biUnion_finset hdisj (fun _ _ ↦ MeasurableSet.of_discrete)
        (fun _ _ ↦ measure_ne_top _ _)]
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ
    exact mul_le_of_le_one_left measureReal_nonneg hbin_prob
  linarith [hint_mono, hint_add, hsum_j]

end TwoStageCoupling

end Papers.arxiv_2210_08534
