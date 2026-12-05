module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: MohammadTaghi Hajiaghayi, MohammadReza
   Khani, Debmalya Panigrahi, Max Springer, "Online Algorithms for the Santa Claus Problem",
   arXiv:2210.07333, https://arxiv.org/abs/2210.07333. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2210_07333.AdversarialLower
public import Papers.arxiv_2210_07333.WithoutReplacement
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Order Lower Bound Lemmas: Chebyshev Negative Correlation, Lemma 3.3, and Lemma 3.4

This module proves the probabilistic lemmas underlying the random-order impossibility proof (§3) of
Hajiaghayi, Khani, Panigrahi, and Springer (`arXiv:2210.07333`, `main.tex:469-497`):

- **Chebyshev correlation inequalities on `Finset.powersetCard`**: given a partition `B ⊔ Bᶜ` of
  `Fin m`, upward-closed and downward-closed events supported on `B` and `Bᶜ` satisfy exact
  positive/negative correlation (`powersetCard_inter_ge_mul_of_upward_downward`,
  `powersetCard_inter_le_mul_of_downward_downward`), yielding inductive product bounds for both
  hitting all disjoint blocks (`powersetCard_all_blocks_hit_le`) and avoiding full blocks
  (`powersetCard_no_block_full_le`).
- **Lemma 3.3 (`lem:public`, `main.tex:469-480`)**: `lem_public_items`, bounding the probability
  that fewer than `(5 ε / 12) k` public items appear in the `ε`-prefix by `2 exp (-ε k / 8)`.
- **Lemma 3.4 (`lem:private`, `main.tex:482-497`)**: `lem_private_items`, bounding the probability
  that all `n - 1` private item types appear in the `ε`-prefix by
  `exp (-(n - 1) · 4^{-(ε k) / (1 - ε)})` under the proof hypothesis `2 / (1 - ε) ≤ n`
  (`main.tex:489`), paired with the concrete sharpness counterexample
  `lem_private_counterexample_small_n` at `n = 2, k = 5, s = 9`.

## Main results

- `Papers.arxiv_2210_07333.powersetCard_all_blocks_hit_le`
- `Papers.arxiv_2210_07333.powersetCard_no_block_full_le`
- `Papers.arxiv_2210_07333.lem_public_items` (Lemma 3.3 / `lem:public`)
- `Papers.arxiv_2210_07333.lem_private_items` (Lemma 3.4 / `lem:private`)
- `Papers.arxiv_2210_07333.lem_private_counterexample_small_n`
-/

public section

namespace Papers.arxiv_2210_07333

open Finset

/-! ### Chebyshev Correlation Inequalities for Uniform Subsets -/

/-- Weighted Chebyshev sum inequality: if `w ≥ 0`, `∑ w = 1`, and `f, g : ℕ → ℝ` are both
monotone on `{ t ∈ T | 0 < w t }`, then `(∑ w t * f t) * (∑ w t * g t) ≤ ∑ w t * (f t * g t)`. -/
private theorem chebyshev_sum_same_mono {T : Finset ℕ} {w f g : ℕ → ℝ}
    (hw0 : ∀ t ∈ T, 0 ≤ w t) (hw1 : ∑ t ∈ T, w t = 1)
    (hf : ∀ t₁ ∈ T, ∀ t₂ ∈ T, 0 < w t₁ → 0 < w t₂ → t₁ ≤ t₂ → f t₁ ≤ f t₂)
    (hg : ∀ t₁ ∈ T, ∀ t₂ ∈ T, 0 < w t₁ → 0 < w t₂ → t₁ ≤ t₂ → g t₁ ≤ g t₂) :
    (∑ t ∈ T, w t * f t) * (∑ t ∈ T, w t * g t) ≤ ∑ t ∈ T, w t * (f t * g t) := by
  have hnonneg : 0 ≤ ∑ t₁ ∈ T, ∑ t₂ ∈ T, w t₁ * w t₂ * (f t₁ - f t₂) * (g t₁ - g t₂) := by
    refine Finset.sum_nonneg fun t₁ ht₁ ↦ Finset.sum_nonneg fun t₂ ht₂ ↦ ?_
    rcases eq_or_lt_of_le (hw0 t₁ ht₁) with h1 | h1
    · rw [← h1]; simp
    rcases eq_or_lt_of_le (hw0 t₂ ht₂) with h2 | h2
    · rw [← h2]; simp
    have hprod : 0 ≤ (f t₁ - f t₂) * (g t₁ - g t₂) := by
      rcases le_total t₁ t₂ with hle | hle
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hf t₁ ht₁ t₂ ht₂ h1 h2 hle))
          (sub_nonpos.mpr (hg t₁ ht₁ t₂ ht₂ h1 h2 hle))
      · exact mul_nonneg
          (sub_nonneg.mpr (hf t₂ ht₂ t₁ ht₁ h2 h1 hle))
          (sub_nonneg.mpr (hg t₂ ht₂ t₁ ht₁ h2 h1 hle))
    have hw12 : 0 ≤ w t₁ * w t₂ := mul_nonneg h1.le h2.le
    rw [mul_assoc]
    exact mul_nonneg hw12 hprod
  have hexpand : ∑ t₁ ∈ T, ∑ t₂ ∈ T, w t₁ * w t₂ * (f t₁ - f t₂) * (g t₁ - g t₂) =
      2 * (∑ t ∈ T, w t * (f t * g t) - (∑ t ∈ T, w t * f t) * (∑ t ∈ T, w t * g t)) := by
    have hterm : ∀ t₁ t₂ : ℕ,
        w t₁ * w t₂ * (f t₁ - f t₂) * (g t₁ - g t₂) =
          w t₁ * (f t₁ * g t₁) * w t₂ + w t₁ * (w t₂ * (f t₂ * g t₂)) -
          (w t₁ * f t₁) * (w t₂ * g t₂) - (w t₁ * g t₁) * (w t₂ * f t₂) := fun t₁ t₂ ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, hw1]
    ring
  linarith

/-- Weighted Chebyshev sum inequality with opposite monotonicity (`f` antitone, `g` monotone). -/
private theorem chebyshev_sum_opp_mono {T : Finset ℕ} {w f g : ℕ → ℝ}
    (hw0 : ∀ t ∈ T, 0 ≤ w t) (hw1 : ∑ t ∈ T, w t = 1)
    (hf : ∀ t₁ ∈ T, ∀ t₂ ∈ T, 0 < w t₁ → 0 < w t₂ → t₁ ≤ t₂ → f t₂ ≤ f t₁)
    (hg : ∀ t₁ ∈ T, ∀ t₂ ∈ T, 0 < w t₁ → 0 < w t₂ → t₁ ≤ t₂ → g t₁ ≤ g t₂) :
    ∑ t ∈ T, w t * (f t * g t) ≤ (∑ t ∈ T, w t * f t) * (∑ t ∈ T, w t * g t) := by
  have h := chebyshev_sum_same_mono hw0 hw1 (f := fun t ↦ -f t) (g := g)
    (fun t₁ ht₁ t₂ ht₂ h1 h2 hle ↦ neg_le_neg (hf t₁ ht₁ t₂ ht₂ h1 h2 hle)) hg
  simp only [mul_neg, neg_mul, Finset.sum_neg_distrib] at h
  linarith

/-- Density of `t`-subsets of `B` satisfying a predicate `P`. -/
private noncomputable def subsetDensity {m : ℕ} (B : Finset (Fin m)) (P : Finset (Fin m) → Prop)
    [DecidablePred P] (t : ℕ) : ℝ :=
  ((B.card.choose t : ℝ))⁻¹ * (((B.powersetCard t).filter P).card : ℝ)

/-- Step monotonicity of `subsetDensity` for an upward-closed predicate `P` on `B`. -/
private theorem subsetDensity_upward_step {m : ℕ} (B : Finset (Fin m)) (P : Finset (Fin m) → Prop)
    [DecidablePred P] (hP : ∀ A₁ A₂, A₁ ⊆ A₂ → A₂ ⊆ B → P A₁ → P A₂)
    {t : ℕ} (ht : t + 1 ≤ B.card) :
    subsetDensity B P t ≤ subsetDensity B P (t + 1) := by
  -- Double-count pairs `(A, x)` with `A ∈ (B.powersetCard t).filter P` and `x ∈ B \ A`.
  let G := (B.powersetCard t).filter P
  let G' := (B.powersetCard (t + 1)).filter P
  let pairs := G.biUnion (fun A ↦ (B \ A).image (fun x ↦ (A, x)))
  have hpairs_eq : pairs.card = G.card * (B.card - t) := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ A ∈ G, ((B \ A).image (fun x ↦ (A, x))).card = B.card - t := by
        intro A hA
        have hAmem := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA).1
        rw [Finset.card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).2),
          Finset.card_sdiff_of_subset hAmem.1, hAmem.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    · intro A₁ _ A₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨x₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  -- Map `(A, x) ↦ (insert x A, x)` injectively into `pairs'`.
  let pairs' := G'.biUnion (fun A' ↦ A'.image (fun x ↦ (A', x)))
  have hpairs'_eq : pairs'.card = G'.card * (t + 1) := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ A' ∈ G', (A'.image (fun x ↦ (A', x))).card = t + 1 := by
        intro A' hA'
        have hAmem := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hA').1
        rw [Finset.card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).2), hAmem.2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    · intro A₁ _ A₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_image.mp hp₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hp₂ with ⟨x₂, _, heq⟩
      exact hne (Prod.mk.inj heq).1.symm
  have hle_card : pairs.card ≤ pairs'.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ (insert p.2 p.1, p.2)) ?_ ?_
    · intro p hp
      rcases Finset.mem_biUnion.mp hp with ⟨A, hA, hpA⟩
      rcases Finset.mem_image.mp hpA with ⟨x, hx, rfl⟩
      have hA_filt := Finset.mem_filter.mp hA
      have hA_pow := Finset.mem_powersetCard.mp hA_filt.1
      have hx_sdiff := Finset.mem_sdiff.mp hx
      have hsub : insert x A ⊆ B := Finset.insert_subset_iff.mpr ⟨hx_sdiff.1, hA_pow.1⟩
      have hcard : (insert x A).card = t + 1 := by
        rw [Finset.card_insert_of_notMem hx_sdiff.2, hA_pow.2]
      have hPA' : P (insert x A) := hP A (insert x A) (Finset.subset_insert x A) hsub hA_filt.2
      refine Finset.mem_biUnion.mpr ⟨insert x A, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsub, hcard⟩, hPA'⟩
      · exact Finset.mem_image.mpr ⟨x, Finset.mem_insert_self x A, rfl⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_biUnion.mp hp₁ with ⟨A₁, _, hp₁A⟩
      rcases Finset.mem_image.mp hp₁A with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_biUnion.mp hp₂ with ⟨A₂, _, hp₂A⟩
      rcases Finset.mem_image.mp hp₂A with ⟨x₂, hx₂, rfl⟩
      have hx_eq : x₁ = x₂ := (Prod.mk.inj heq).2
      subst hx_eq
      have hins_eq : insert x₁ A₁ = insert x₁ A₂ := (Prod.mk.inj heq).1
      have h1 : x₁ ∉ A₁ := (Finset.mem_sdiff.mp hx₁).2
      have h2 : x₁ ∉ A₂ := (Finset.mem_sdiff.mp hx₂).2
      have hA_eq : A₁ = A₂ := by
        have := congrArg (fun S ↦ S.erase x₁) hins_eq
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      exact Prod.ext hA_eq rfl
  rw [hpairs_eq, hpairs'_eq] at hle_card
  have hleR : (G.card : ℝ) * ((B.card - t : ℕ) : ℝ) ≤ (G'.card : ℝ) * ((t + 1 : ℕ) : ℝ) := by
    exact_mod_cast hle_card
  -- Use `(t + 1) * B.card.choose (t + 1) = (B.card - t) * B.card.choose t`.
  have hbinom : (t + 1) * B.card.choose (t + 1) = (B.card - t) * B.card.choose t := by
    have h := Nat.add_one_mul_choose_eq B.card t
    -- `Nat.choose_succ_right_eq : n.choose (k + 1) * (k + 1) = n.choose k * (n - k)`
    have h2 := Nat.choose_succ_right_eq B.card t
    linarith
  have hbinomR : ((t + 1 : ℕ) : ℝ) * (B.card.choose (t + 1) : ℝ) =
      ((B.card - t : ℕ) : ℝ) * (B.card.choose t : ℝ) := by
    exact_mod_cast hbinom
  have hch1_pos : (0 : ℝ) < (B.card.choose t : ℝ) := by
    have : 0 < B.card.choose t := Nat.choose_pos (by omega)
    positivity
  have hch2_pos : (0 : ℝ) < (B.card.choose (t + 1) : ℝ) := by
    have : 0 < B.card.choose (t + 1) := Nat.choose_pos ht
    positivity
  have hbt_pos : (0 : ℝ) < ((B.card - t : ℕ) : ℝ) := by
    have : 0 < B.card - t := by omega
    positivity
  unfold subsetDensity
  change ((B.card.choose t : ℝ))⁻¹ * (G.card : ℝ) ≤
    ((B.card.choose (t + 1) : ℝ))⁻¹ * (G'.card : ℝ)
  rw [inv_mul_eq_div, inv_mul_eq_div, div_le_div_iff₀ hch1_pos hch2_pos]
  have hmul := mul_le_mul_of_nonneg_right hleR hch2_pos.le
  -- `(G.card * (B - t)) * choose(B, t+1) ≤ G'.card * (B - t) * choose(B, t)`.
  have hstep : (G.card : ℝ) * (B.card.choose (t + 1) : ℝ) * ((B.card - t : ℕ) : ℝ) ≤
      (G'.card : ℝ) * (B.card.choose t : ℝ) * ((B.card - t : ℕ) : ℝ) := by
    calc (G.card : ℝ) * (B.card.choose (t + 1) : ℝ) * ((B.card - t : ℕ) : ℝ)
        = (G.card : ℝ) * ((B.card - t : ℕ) : ℝ) * (B.card.choose (t + 1) : ℝ) := by ring
      _ ≤ (G'.card : ℝ) * ((t + 1 : ℕ) : ℝ) * (B.card.choose (t + 1) : ℝ) := hmul
      _ = (G'.card : ℝ) * (((t + 1 : ℕ) : ℝ) * (B.card.choose (t + 1) : ℝ)) := by ring
      _ = (G'.card : ℝ) * (((B.card - t : ℕ) : ℝ) * (B.card.choose t : ℝ)) := by rw [hbinomR]
      _ = (G'.card : ℝ) * (B.card.choose t : ℝ) * ((B.card - t : ℕ) : ℝ) := by ring
  exact le_of_mul_le_mul_right hstep hbt_pos

private theorem subsetDensity_upward_mono {m : ℕ} (B : Finset (Fin m)) (P : Finset (Fin m) → Prop)
    [DecidablePred P] (hP : ∀ A₁ A₂, A₁ ⊆ A₂ → A₂ ⊆ B → P A₁ → P A₂)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (ht₂ : t₂ ≤ B.card) :
    subsetDensity B P t₁ ≤ subsetDensity B P t₂ := by
  induction t₂ with
  | zero =>
    obtain rfl : t₁ = 0 := Nat.eq_zero_of_le_zero hle
    exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.le_of_lt_succ hlt) (Nat.le_of_succ_le ht₂)).trans
        (subsetDensity_upward_step B P hP ht₂)

private theorem card_filter_add_not {α : Type*} (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x ↦ ¬ p x)).card = s.card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter (fun x ↦ ¬ p x)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : s.filter p ∪ s.filter (fun x ↦ ¬ p x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hp : p x <;> simp [hp]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

private theorem subsetDensity_downward_anti {m : ℕ} (B : Finset (Fin m))
    (P : Finset (Fin m) → Prop) [DecidablePred P]
    (hP : ∀ A₁ A₂, A₁ ⊆ A₂ → A₂ ⊆ B → P A₂ → P A₁)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) (ht₂ : t₂ ≤ B.card) :
    subsetDensity B P t₂ ≤ subsetDensity B P t₁ := by
  have hcomp : ∀ t ≤ B.card, subsetDensity B P t + subsetDensity B (fun A ↦ ¬ P A) t = 1 := by
    intro t ht
    unfold subsetDensity
    rw [← mul_add]
    have hcard_sum : (((B.powersetCard t).filter P).card : ℝ) +
        (((B.powersetCard t).filter (fun A ↦ ¬ P A)).card : ℝ) = (B.card.choose t : ℝ) := by
      have hnat := card_filter_add_not (B.powersetCard t) P
      rw [Finset.card_powersetCard] at hnat
      exact_mod_cast hnat
    rw [hcard_sum, inv_mul_cancel₀]
    have : 0 < B.card.choose t := Nat.choose_pos ht
    positivity
  have hnot_up : ∀ A₁ A₂, A₁ ⊆ A₂ → A₂ ⊆ B → ¬ P A₁ → ¬ P A₂ :=
    fun A₁ A₂ h12 h2B h1 h2 ↦ h1 (hP A₁ A₂ h12 h2B h2)
  have hmono := subsetDensity_upward_mono B (fun A ↦ ¬ P A) hnot_up hle ht₂
  linarith [hcomp t₁ (hle.trans ht₂), hcomp t₂ ht₂]

/-- Splitting a uniform `s`-subset `S ⊆ Fin m` across a partition `B ⊔ Bᶜ` decomposes any
product of `B`- and `Bᶜ`-measurable predicates into a weighted average over `t = |S ∩ B|`. -/
private theorem powersetCard_split_partition {m s : ℕ} (B : Finset (Fin m))
    (P Q : Finset (Fin m) → Prop) [DecidablePred P] [DecidablePred Q] :
    ((m.choose s : ℝ))⁻¹ *
        (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
          (fun S ↦ P (S ∩ B) ∧ Q (S \ B))).card : ℝ) =
      ∑ t ∈ Finset.range (s + 1),
        (((m.choose s : ℝ))⁻¹ * ((B.card.choose t : ℝ) * (Bᶜ.card.choose (s - t) : ℝ))) *
          (subsetDensity B P t * subsetDensity Bᶜ Q (s - t)) := by
  let F := (Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
    (fun S ↦ P (S ∩ B) ∧ Q (S \ B))
  -- Partition `F` by `t = (S ∩ B).card ∈ range (s + 1)`.
  have hpart : F.card = ∑ t ∈ Finset.range (s + 1),
      (F.filter (fun S ↦ (S ∩ B).card = t)).card := by
    have hmaps : ∀ S ∈ F, (S ∩ B).card ∈ Finset.range (s + 1) := by
      intro S hS
      rw [Finset.mem_range, Nat.lt_succ_iff]
      have hScard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
      calc (S ∩ B).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
        _ = s := hScard
    have hfib := Finset.sum_card_fiberwise_eq_card_filter (s := F) (t := Finset.range (s + 1))
      (g := fun S ↦ (S ∩ B).card)
    have hfilt : F.filter (fun S ↦ (S ∩ B).card ∈ Finset.range (s + 1)) = F := by
      ext S
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact hmaps S
    rw [hfilt] at hfib
    exact hfib.symm
  -- For each `t ≤ s`, `(F.filter (|S ∩ B| = t))` bijects with
  -- `((B.powersetCard t).filter P) ×ˢ ((Bᶜ.powersetCard (s - t)).filter Q)`.
  have hfiber : ∀ t ∈ Finset.range (s + 1),
      (F.filter (fun S ↦ (S ∩ B).card = t)).card =
        ((B.powersetCard t).filter P).card * ((Bᶜ.powersetCard (s - t)).filter Q).card := by
    intro t ht
    have hts : t ≤ s := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    rw [← Finset.card_product]
    refine Finset.card_bij (fun S _ ↦ (S ∩ B, S \ B)) ?_ ?_ ?_
    · intro S hS
      have hS1 := Finset.mem_filter.mp hS
      have hS2 := Finset.mem_filter.mp hS1.1
      have hS3 := Finset.mem_powersetCard.mp hS2.1
      have hcard_sdiff : (S \ B).card = s - t := by
        have hadd := Finset.card_sdiff_add_card_inter S B
        rw [hS3.2, hS1.2] at hadd
        omega
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hS1.2⟩, hS2.2.1⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, hcard_sdiff⟩, hS2.2.2⟩
        intro x hx
        exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
    · intro S₁ _ S₂ _ heq
      have h1 : S₁ ∩ B = S₂ ∩ B := (Prod.mk.inj heq).1
      have h2 : S₁ \ B = S₂ \ B := (Prod.mk.inj heq).2
      rw [← Finset.sdiff_union_inter S₁ B, ← Finset.sdiff_union_inter S₂ B, h1, h2]
    · rintro ⟨A₁, A₂⟩ hA
      have hA1 := Finset.mem_filter.mp (Finset.mem_product.mp hA).1
      have hA2 := Finset.mem_filter.mp (Finset.mem_product.mp hA).2
      have hA1p := Finset.mem_powersetCard.mp hA1.1
      have hA2p := Finset.mem_powersetCard.mp hA2.1
      have hdisj : Disjoint A₁ A₂ := by
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact (Finset.mem_compl.mp (hA2p.1 hx₂)) (hA1p.1 hx₁)
      have hinter : (A₁ ∪ A₂) ∩ B = A₁ := by
        ext x
        simp only [Finset.mem_inter, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxB⟩
          · exact hx
          · exact ((Finset.mem_compl.mp (hA2p.1 hx)) hxB).elim
        · intro hx
          exact ⟨Or.inl hx, hA1p.1 hx⟩
      have hsdiff : (A₁ ∪ A₂) \ B = A₂ := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨hx | hx, hxB⟩
          · exact (hxB (hA1p.1 hx)).elim
          · exact hx
        · intro hx
          exact ⟨Or.inr hx, Finset.mem_compl.mp (hA2p.1 hx)⟩
      refine ⟨A₁ ∪ A₂, ?_, Prod.ext hinter hsdiff⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, ?_⟩, ?_⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hA1p.2, hA2p.2]
        omega
      · rw [hinter, hsdiff]
        exact ⟨hA1.2, hA2.2⟩
      · rw [hinter]
        exact hA1p.2
  -- Rewrite the fiber counts in terms of `subsetDensity`.
  have hpartR : (F.card : ℝ) = ∑ t ∈ Finset.range (s + 1),
      ((B.card.choose t : ℝ) * (Bᶜ.card.choose (s - t) : ℝ)) *
        (subsetDensity B P t * subsetDensity Bᶜ Q (s - t)) := by
    rw [hpart, Nat.cast_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    rw [hfiber t ht, Nat.cast_mul]
    by_cases h1 : B.card.choose t = 0
    · have hlt : B.card < t := Nat.choose_eq_zero_iff.mp h1
      have hemp : (B.powersetCard t).filter P = ∅ := by
        rw [Finset.powersetCard_eq_empty.mpr hlt, Finset.filter_empty]
      simp [h1, hemp]
    · by_cases h2 : Bᶜ.card.choose (s - t) = 0
      · have hlt : Bᶜ.card < s - t := Nat.choose_eq_zero_iff.mp h2
        have hemp : (Bᶜ.powersetCard (s - t)).filter Q = ∅ := by
          rw [Finset.powersetCard_eq_empty.mpr hlt, Finset.filter_empty]
        simp [h2, hemp]
      · unfold subsetDensity
        have h1R : (B.card.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1
        have h2R : (Bᶜ.card.choose (s - t) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2
        field_simp [h1R, h2R]
  change ((m.choose s : ℝ))⁻¹ * (F.card : ℝ) = _
  rw [hpartR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ by ring

/-- Positive correlation for upward-closed `P` on `B` and downward-closed `Q` on `Bᶜ`
(`Pr(P ∧ Q) ≥ Pr(P) · Pr(Q)`). -/
theorem powersetCard_inter_ge_mul_of_upward_downward {m s : ℕ} (hs : s ≤ m) (B : Finset (Fin m))
    (P Q : Finset (Fin m) → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ A₁ A₂, A₁ ⊆ A₂ → A₂ ⊆ B → P A₁ → P A₂)
    (hQ : ∀ A₁ A₂, A₁ ⊆ A₂ → A₂ ⊆ Bᶜ → Q A₂ → Q A₁) :
    (((m.choose s : ℝ))⁻¹ *
        (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
          (fun S ↦ P (S ∩ B))).card : ℝ)) *
      (((m.choose s : ℝ))⁻¹ *
        (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
          (fun S ↦ Q (S \ B))).card : ℝ)) ≤
      ((m.choose s : ℝ))⁻¹ *
        (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
          (fun S ↦ P (S ∩ B) ∧ Q (S \ B))).card : ℝ) := by
  let w : ℕ → ℝ := fun t ↦
    ((m.choose s : ℝ))⁻¹ * ((B.card.choose t : ℝ) * (Bᶜ.card.choose (s - t) : ℝ))
  have hw0 : ∀ t ∈ Finset.range (s + 1), 0 ≤ w t := fun t _ ↦ by dsimp [w]; positivity
  have hw1 : ∑ t ∈ Finset.range (s + 1), w t = 1 := by
    have htriv := powersetCard_split_partition (s := s) B (fun _ ↦ True) (fun _ ↦ True)
    have hch_ne : (m.choose s : ℝ) ≠ 0 := by
      have : 0 < m.choose s := Nat.choose_pos hs
      positivity
    have hlhs : ((m.choose s : ℝ))⁻¹ *
        (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
          (fun _ ↦ True ∧ True)).card : ℝ) = 1 := by
      simp [Finset.card_powersetCard, inv_mul_cancel₀ hch_ne]
    rw [hlhs] at htriv
    rw [htriv]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h1 : B.card.choose t = 0
    · simp [w, h1]
    · by_cases h2 : Bᶜ.card.choose (s - t) = 0
      · simp [w, h2]
      · have h1R : (B.card.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1
        have h2R : (Bᶜ.card.choose (s - t) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2
        have hd1 : subsetDensity B (fun _ ↦ True) t = 1 := by
          unfold subsetDensity
          simp [Finset.card_powersetCard, inv_mul_cancel₀ h1R]
        have hd2 : subsetDensity Bᶜ (fun _ ↦ True) (s - t) = 1 := by
          unfold subsetDensity
          simp [Finset.card_powersetCard, inv_mul_cancel₀ h2R]
        simp [w, hd1, hd2]
  have hPeq : ((m.choose s : ℝ))⁻¹ *
      (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
        (fun S ↦ P (S ∩ B))).card : ℝ) =
      ∑ t ∈ Finset.range (s + 1), w t * subsetDensity B P t := by
    have h := powersetCard_split_partition (s := s) B P (fun _ ↦ True)
    have hfilt : (Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
        (fun S ↦ P (S ∩ B) ∧ True) =
      (Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦ P (S ∩ B)) := by
      ext S; simp
    rw [hfilt] at h
    rw [h]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h2 : Bᶜ.card.choose (s - t) = 0
    · simp [w, h2]
    · have h2R : (Bᶜ.card.choose (s - t) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h2
      have hd2 : subsetDensity Bᶜ (fun _ ↦ True) (s - t) = 1 := by
        unfold subsetDensity
        simp [Finset.card_powersetCard, inv_mul_cancel₀ h2R]
      simp [w, hd2]
  have hQeq : ((m.choose s : ℝ))⁻¹ *
      (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
        (fun S ↦ Q (S \ B))).card : ℝ) =
      ∑ t ∈ Finset.range (s + 1), w t * subsetDensity Bᶜ Q (s - t) := by
    have h := powersetCard_split_partition (s := s) B (fun _ ↦ True) Q
    have hfilt : (Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
        (fun S ↦ True ∧ Q (S \ B)) =
      (Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter (fun S ↦ Q (S \ B)) := by
      ext S; simp
    rw [hfilt] at h
    rw [h]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h1 : B.card.choose t = 0
    · simp [w, h1]
    · have h1R : (B.card.choose t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h1
      have hd1 : subsetDensity B (fun _ ↦ True) t = 1 := by
        unfold subsetDensity
        simp [Finset.card_powersetCard, inv_mul_cancel₀ h1R]
      simp [w, hd1]
  rw [hPeq, hQeq, powersetCard_split_partition (s := s) B P Q]
  refine chebyshev_sum_same_mono hw0 hw1 ?_ ?_
  · intro t₁ _ t₂ _ _ h2 hle
    have hpos : B.card.choose t₂ ≠ 0 := by
      intro h0
      simp [w, h0] at h2
    have ht₂ : t₂ ≤ B.card := le_of_not_gt fun hlt ↦ hpos (Nat.choose_eq_zero_of_lt hlt)
    exact subsetDensity_upward_mono B P hP hle ht₂
  · intro t₁ _ t₂ _ h1 _ hle
    have hpos : Bᶜ.card.choose (s - t₁) ≠ 0 := by
      intro h0
      simp [w, h0] at h1
    have ht₁ : s - t₁ ≤ Bᶜ.card := le_of_not_gt fun hlt ↦ hpos (Nat.choose_eq_zero_of_lt hlt)
    exact subsetDensity_downward_anti Bᶜ Q hQ (Nat.sub_le_sub_left hle s) ht₁

/-- Negative correlation for downward-closed `P` on `B` and downward-closed `Q` on `Bᶜ`
(`Pr(P ∧ Q) ≤ Pr(P) · Pr(Q)`). -/
theorem powersetCard_inter_le_mul_of_downward_downward {m s : ℕ} (hs : s ≤ m) (B : Finset (Fin m))
    (P Q : Finset (Fin m) → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ A₁ A₂, A₁ ⊆ A₂ → A₂ ⊆ B → P A₂ → P A₁)
    (hQ : ∀ A₁ A₂, A₁ ⊆ A₂ → A₂ ⊆ Bᶜ → Q A₂ → Q A₁) :
    ((m.choose s : ℝ))⁻¹ *
        (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
          (fun S ↦ P (S ∩ B) ∧ Q (S \ B))).card : ℝ) ≤
      (((m.choose s : ℝ))⁻¹ *
        (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
          (fun S ↦ P (S ∩ B))).card : ℝ)) *
      (((m.choose s : ℝ))⁻¹ *
        (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
          (fun S ↦ Q (S \ B))).card : ℝ)) := by
  have hcomp := powersetCard_inter_ge_mul_of_upward_downward hs B (fun A ↦ ¬ P A) Q
    (fun A₁ A₂ h12 h2B h1 h2 ↦ h1 (hP A₁ A₂ h12 h2B h2)) hQ
  set U := Finset.powersetCard s (Finset.univ : Finset (Fin m))
  have hch_ne : (m.choose s : ℝ) ≠ 0 := by
    have : 0 < m.choose s := Nat.choose_pos hs
    positivity
  have hsumP : ((m.choose s : ℝ))⁻¹ * ((U.filter (fun S ↦ P (S ∩ B))).card : ℝ) +
      ((m.choose s : ℝ))⁻¹ * ((U.filter (fun S ↦ ¬ P (S ∩ B))).card : ℝ) = 1 := by
    rw [← mul_add]
    have hnat := card_filter_add_not U (fun S ↦ P (S ∩ B))
    have hU : U.card = m.choose s := by simp [U, Finset.card_powersetCard]
    rw [hU] at hnat
    have hR : ((U.filter (fun S ↦ P (S ∩ B))).card : ℝ) +
        ((U.filter (fun S ↦ ¬ P (S ∩ B))).card : ℝ) = (m.choose s : ℝ) := by exact_mod_cast hnat
    rw [hR, inv_mul_cancel₀ hch_ne]
  have hsumPQ : ((m.choose s : ℝ))⁻¹ * ((U.filter (fun S ↦ P (S ∩ B) ∧ Q (S \ B))).card : ℝ) +
      ((m.choose s : ℝ))⁻¹ * ((U.filter (fun S ↦ ¬ P (S ∩ B) ∧ Q (S \ B))).card : ℝ) =
      ((m.choose s : ℝ))⁻¹ * ((U.filter (fun S ↦ Q (S \ B))).card : ℝ) := by
    rw [← mul_add]
    congr 1
    have hnat := card_filter_add_not (U.filter (fun S ↦ Q (S \ B))) (fun S ↦ P (S ∩ B))
    have hf1 : (U.filter (fun S ↦ Q (S \ B))).filter (fun S ↦ P (S ∩ B)) =
        U.filter (fun S ↦ P (S ∩ B) ∧ Q (S \ B)) := by
      ext S; simp [and_left_comm, and_comm]
    have hf2 : (U.filter (fun S ↦ Q (S \ B))).filter (fun S ↦ ¬ P (S ∩ B)) =
        U.filter (fun S ↦ ¬ P (S ∩ B) ∧ Q (S \ B)) := by
      ext S; simp [and_left_comm, and_comm]
    rw [hf1, hf2] at hnat
    exact_mod_cast hnat
  set pP := ((m.choose s : ℝ))⁻¹ * ((U.filter (fun S ↦ P (S ∩ B))).card : ℝ)
  set pNP := ((m.choose s : ℝ))⁻¹ * ((U.filter (fun S ↦ ¬ P (S ∩ B))).card : ℝ)
  set pQ := ((m.choose s : ℝ))⁻¹ * ((U.filter (fun S ↦ Q (S \ B))).card : ℝ)
  set pPQ := ((m.choose s : ℝ))⁻¹ * ((U.filter (fun S ↦ P (S ∩ B) ∧ Q (S \ B))).card : ℝ)
  set pNPQ := ((m.choose s : ℝ))⁻¹ * ((U.filter (fun S ↦ ¬ P (S ∩ B) ∧ Q (S \ B))).card : ℝ)
  have hpNP : pNP = 1 - pP := by linarith
  have hpNPQ : pNPQ = pQ - pPQ := by linarith
  change pPQ ≤ pP * pQ
  have hcomp' : pNP * pQ ≤ pNPQ := hcomp
  rw [hpNP, hpNPQ] at hcomp'
  linarith

/-- Negative association for hitting all pairwise-disjoint blocks `D₀, …, D_{r-1}`:
`Pr[∀ j < r, (S ∩ D j).Nonempty] ≤ ∏ j < r, (1 - Pr[Disjoint S (D j)])`. -/
theorem powersetCard_all_blocks_hit_le {m s r : ℕ} (hs : s ≤ m)
    (D : Fin r → Finset (Fin m)) (hdisj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (D j₁) (D j₂)) :
    ((m.choose s : ℝ))⁻¹ *
        (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
          (fun S ↦ ∀ j : Fin r, (S ∩ D j).Nonempty)).card : ℝ) ≤
      ∏ j : Fin r,
        (1 - ((m.choose s : ℝ))⁻¹ *
          (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
            (fun S ↦ Disjoint S (D j))).card : ℝ)) := by
  induction r with
  | zero =>
    have hch_ne : (m.choose s : ℝ) ≠ 0 := by
      have : 0 < m.choose s := Nat.choose_pos hs
      positivity
    simp [Finset.card_powersetCard, inv_mul_cancel₀ hch_ne]
  | succ k ih =>
    let B : Finset (Fin m) := Finset.univ.biUnion (fun j : Fin k ↦ D j.castSucc)
    let P : Finset (Fin m) → Prop := fun A ↦ ∀ j : Fin k, (A ∩ D j.castSucc).Nonempty
    let Q : Finset (Fin m) → Prop := fun A ↦ Disjoint A (D (Fin.last k))
    have hDisjLast : Disjoint B (D (Fin.last k)) := by
      rw [Finset.disjoint_biUnion_left]
      intro j _
      exact hdisj j.castSucc (Fin.last k) (Fin.castSucc_ne_last j)
    have hP_eq : ∀ S : Finset (Fin m), P (S ∩ B) ↔ ∀ j : Fin k, (S ∩ D j.castSucc).Nonempty := by
      intro S
      refine forall_congr' fun j ↦ ?_
      have hsub : D j.castSucc ⊆ B :=
        Finset.subset_biUnion_of_mem (fun j : Fin k ↦ D j.castSucc) (Finset.mem_univ j)
      have hinter : (S ∩ B) ∩ D j.castSucc = S ∩ D j.castSucc := by
        rw [Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]
      rw [hinter]
    have hQ_eq : ∀ S : Finset (Fin m), Q (S \ B) ↔ Disjoint S (D (Fin.last k)) := by
      intro S
      dsimp [Q]
      rw [Finset.disjoint_left, Finset.disjoint_left]
      constructor
      · intro h x hxS hxD
        exact h (Finset.mem_sdiff.mpr ⟨hxS, Finset.disjoint_right.mp hDisjLast hxD⟩) hxD
      · intro h x hxS hxD
        exact h (Finset.mem_sdiff.mp hxS).1 hxD
    have hpos := powersetCard_inter_ge_mul_of_upward_downward hs B P Q
      (fun A₁ A₂ h12 _ h1 j ↦ (h1 j).mono (Finset.inter_subset_inter_right h12))
      (fun A₁ A₂ h12 _ h2 ↦ Disjoint.mono_left h12 h2)
    set U := Finset.powersetCard s (Finset.univ : Finset (Fin m))
    have hsum : ((m.choose s : ℝ))⁻¹ * ((U.filter (fun S ↦ P (S ∩ B) ∧ ¬ Q (S \ B))).card : ℝ) +
        ((m.choose s : ℝ))⁻¹ * ((U.filter (fun S ↦ P (S ∩ B) ∧ Q (S \ B))).card : ℝ) =
        ((m.choose s : ℝ))⁻¹ * ((U.filter (fun S ↦ P (S ∩ B))).card : ℝ) := by
      rw [← mul_add]
      congr 1
      have hnat := card_filter_add_not
        (U.filter (fun S ↦ P (S ∩ B))) (fun S ↦ Q (S \ B))
      have hf1 : (U.filter (fun S ↦ P (S ∩ B))).filter (fun S ↦ Q (S \ B)) =
          U.filter (fun S ↦ P (S ∩ B) ∧ Q (S \ B)) := by ext S; simp [and_assoc]
      have hf2 : (U.filter (fun S ↦ P (S ∩ B))).filter (fun S ↦ ¬ Q (S \ B)) =
          U.filter (fun S ↦ P (S ∩ B) ∧ ¬ Q (S \ B)) := by ext S; simp [and_assoc]
      rw [hf1, hf2] at hnat
      have hR : ((U.filter (fun S ↦ P (S ∩ B) ∧ Q (S \ B))).card : ℝ) +
          ((U.filter (fun S ↦ P (S ∩ B) ∧ ¬ Q (S \ B))).card : ℝ) =
          ((U.filter (fun S ↦ P (S ∩ B))).card : ℝ) := by exact_mod_cast hnat
      linarith
    have hstep : ((m.choose s : ℝ))⁻¹ * ((U.filter (fun S ↦ P (S ∩ B) ∧ ¬ Q (S \ B))).card : ℝ) ≤
        (((m.choose s : ℝ))⁻¹ * ((U.filter (fun S ↦ P (S ∩ B))).card : ℝ)) *
        (1 - ((m.choose s : ℝ))⁻¹ * ((U.filter (fun S ↦ Q (S \ B))).card : ℝ)) := by
      nlinarith
    have hfilt_all : U.filter (fun S ↦ ∀ j : Fin (k + 1), (S ∩ D j).Nonempty) =
        U.filter (fun S ↦ P (S ∩ B) ∧ ¬ Q (S \ B)) := by
      ext S
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      rw [hP_eq, hQ_eq, Fin.forall_fin_succ', Finset.not_disjoint_iff_nonempty_inter]
    have hfilt_P : U.filter (fun S ↦ P (S ∩ B)) =
        U.filter (fun S ↦ ∀ j : Fin k, (S ∩ D j.castSucc).Nonempty) := by
      ext S; simp [hP_eq]
    have hfilt_Q : U.filter (fun S ↦ Q (S \ B)) =
        U.filter (fun S ↦ Disjoint S (D (Fin.last k))) := by
      ext S; simp [hQ_eq]
    rw [hfilt_all, Fin.prod_univ_castSucc]
    rw [hfilt_P, hfilt_Q] at hstep
    have hih := ih (fun j ↦ D j.castSucc)
      (fun j₁ j₂ hne ↦ hdisj _ _ (fun h ↦ hne (Fin.castSucc_injective k h)))
    have h1m_nonneg : 0 ≤ 1 - ((m.choose s : ℝ))⁻¹ *
        ((U.filter (fun S ↦ Disjoint S (D (Fin.last k)))).card : ℝ) := by
      have hcard_le : (U.filter (fun S ↦ Disjoint S (D (Fin.last k)))).card ≤ m.choose s := by
        calc _ ≤ U.card := Finset.card_filter_le _ _
          _ = m.choose s := by simp [U, Finset.card_powersetCard]
      have hleR : ((U.filter (fun S ↦ Disjoint S (D (Fin.last k)))).card : ℝ) ≤ (m.choose s : ℝ) :=
        by exact_mod_cast hcard_le
      have hch_pos : (0 : ℝ) < (m.choose s : ℝ) := by
        have : 0 < m.choose s := Nat.choose_pos hs
        positivity
      have hle1 : ((m.choose s : ℝ))⁻¹ *
          ((U.filter (fun S ↦ Disjoint S (D (Fin.last k)))).card : ℝ) ≤ 1 := by
        rw [inv_mul_eq_div, div_le_one hch_pos]
        exact hleR
      linarith
    exact hstep.trans (mul_le_mul_of_nonneg_right hih h1m_nonneg)

/-- Negative association for avoiding all pairwise-disjoint blocks `D₀, …, D_{r-1}` being fully
contained in `S`:
`Pr[∀ j < r, ¬ D j ⊆ S] ≤ ∏ j < r, (1 - Pr[D j ⊆ S])`. -/
theorem powersetCard_no_block_full_le {m s r : ℕ} (hs : s ≤ m)
    (D : Fin r → Finset (Fin m)) (hdisj : ∀ j₁ j₂ : Fin r, j₁ ≠ j₂ → Disjoint (D j₁) (D j₂)) :
    ((m.choose s : ℝ))⁻¹ *
        (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
          (fun S ↦ ∀ j : Fin r, ¬ D j ⊆ S)).card : ℝ) ≤
      ∏ j : Fin r,
        (1 - ((m.choose s : ℝ))⁻¹ *
          (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
            (fun S ↦ D j ⊆ S)).card : ℝ)) := by
  induction r with
  | zero =>
    have hch_ne : (m.choose s : ℝ) ≠ 0 := by
      have : 0 < m.choose s := Nat.choose_pos hs
      positivity
    simp [Finset.card_powersetCard, inv_mul_cancel₀ hch_ne]
  | succ k ih =>
    let B : Finset (Fin m) := Finset.univ.biUnion (fun j : Fin k ↦ D j.castSucc)
    let P : Finset (Fin m) → Prop := fun A ↦ ∀ j : Fin k, ¬ D j.castSucc ⊆ A
    let Q : Finset (Fin m) → Prop := fun A ↦ ¬ D (Fin.last k) ⊆ A
    have hDisjLast : Disjoint B (D (Fin.last k)) := by
      rw [Finset.disjoint_biUnion_left]
      intro j _
      exact hdisj j.castSucc (Fin.last k) (Fin.castSucc_ne_last j)
    have hP_eq : ∀ S : Finset (Fin m), P (S ∩ B) ↔ ∀ j : Fin k, ¬ D j.castSucc ⊆ S := by
      intro S
      refine forall_congr' fun j ↦ not_congr ?_
      have hsub : D j.castSucc ⊆ B :=
        Finset.subset_biUnion_of_mem (fun j : Fin k ↦ D j.castSucc) (Finset.mem_univ j)
      exact ⟨fun h ↦ h.trans Finset.inter_subset_left, fun h ↦ Finset.subset_inter h hsub⟩
    have hQ_eq : ∀ S : Finset (Fin m), Q (S \ B) ↔ ¬ D (Fin.last k) ⊆ S := by
      intro S
      refine not_congr ?_
      constructor
      · exact fun h ↦ h.trans Finset.sdiff_subset
      · intro h x hx
        exact Finset.mem_sdiff.mpr ⟨h hx, Finset.disjoint_right.mp hDisjLast hx⟩
    have hneg := powersetCard_inter_le_mul_of_downward_downward hs B P Q
      (fun A₁ A₂ h12 _ h2 j h1 ↦ h2 j (h1.trans h12))
      (fun A₁ A₂ h12 _ h2 h1 ↦ h2 (h1.trans h12))
    set U := Finset.powersetCard s (Finset.univ : Finset (Fin m))
    have hfilt_all : U.filter (fun S ↦ ∀ j : Fin (k + 1), ¬ D j ⊆ S) =
        U.filter (fun S ↦ P (S ∩ B) ∧ Q (S \ B)) := by
      ext S
      simp only [Finset.mem_filter, and_congr_right_iff]
      intro _
      rw [hP_eq, hQ_eq, Fin.forall_fin_succ']
    have hfilt_P : U.filter (fun S ↦ P (S ∩ B)) =
        U.filter (fun S ↦ ∀ j : Fin k, ¬ D j.castSucc ⊆ S) := by
      ext S; simp [hP_eq]
    have hfilt_Q : U.filter (fun S ↦ Q (S \ B)) =
        U.filter (fun S ↦ ¬ D (Fin.last k) ⊆ S) := by
      ext S; simp [hQ_eq]
    have hch_ne : (m.choose s : ℝ) ≠ 0 := by
      have : 0 < m.choose s := Nat.choose_pos hs
      positivity
    have hcompQ : ((m.choose s : ℝ))⁻¹ * ((U.filter (fun S ↦ ¬ D (Fin.last k) ⊆ S)).card : ℝ) =
        1 - ((m.choose s : ℝ))⁻¹ * ((U.filter (fun S ↦ D (Fin.last k) ⊆ S)).card : ℝ) := by
      have hnat := card_filter_add_not U (fun S ↦ D (Fin.last k) ⊆ S)
      have hU : U.card = m.choose s := by simp [U, Finset.card_powersetCard]
      rw [hU] at hnat
      have hR : ((U.filter (fun S ↦ D (Fin.last k) ⊆ S)).card : ℝ) +
          ((U.filter (fun S ↦ ¬ D (Fin.last k) ⊆ S)).card : ℝ) = (m.choose s : ℝ) := by
        exact_mod_cast hnat
      have hmul := congrArg (fun x ↦ ((m.choose s : ℝ))⁻¹ * x) hR
      rw [mul_add, inv_mul_cancel₀ hch_ne] at hmul
      linarith
    rw [hfilt_all, Fin.prod_univ_castSucc]
    rw [hfilt_P, hfilt_Q, hcompQ] at hneg
    have hih := ih (fun j ↦ D j.castSucc)
      (fun j₁ j₂ hne ↦ hdisj _ _ (fun h ↦ hne (Fin.castSucc_injective k h)))
    have hQ_nonneg : 0 ≤ 1 - ((m.choose s : ℝ))⁻¹ *
        ((U.filter (fun S ↦ D (Fin.last k) ⊆ S)).card : ℝ) := by
      rw [← hcompQ]
      positivity
    exact hneg.trans (mul_le_mul_of_nonneg_right hih hQ_nonneg)

/-! ### Exact Hypergeometric Marginal Formulas for Single Blocks -/

/-- Exact probability that a uniform `s`-subset `S ⊆ Fin m` is disjoint from a block `D` of
size `k`: `((m - k).choose s) / (m.choose s)`. -/
theorem prob_disjoint_block_eq {m s : ℕ} (D : Finset (Fin m)) :
    ((m.choose s : ℝ))⁻¹ *
        (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
          (fun S ↦ Disjoint S D)).card : ℝ) =
      ((m - D.card).choose s : ℝ) / (m.choose s : ℝ) := by
  have hfilt : (Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
      (fun S ↦ Disjoint S D) = Finset.powersetCard s (Finset.univ \ D) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.subset_sdiff, and_comm]
  rw [hfilt, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ D),
    Finset.card_univ, Fintype.card_fin, inv_mul_eq_div]

/-- Exact probability that a uniform `s`-subset `S ⊆ Fin m` contains a block `D` of size `k`:
`((m - k).choose (s - k)) / (m.choose s)` when `k ≤ s`. -/
theorem prob_subset_block_eq {m s : ℕ} (D : Finset (Fin m)) (hDs : D.card ≤ s) :
    ((m.choose s : ℝ))⁻¹ *
        (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
          (fun S ↦ D ⊆ S)).card : ℝ) =
      ((m - D.card).choose (s - D.card) : ℝ) / (m.choose s : ℝ) := by
  have hbij : ((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
      (fun S ↦ D ⊆ S)).card = (Finset.powersetCard (s - D.card) (Finset.univ \ D)).card := by
    refine Finset.card_bij (fun S _ ↦ S \ D) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢
      exact ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl, by
        rw [Finset.card_sdiff_of_subset hS.2, hS.1]⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
    · intro T hT
      have hTp := Finset.mem_powersetCard.mp hT
      have hdisj : Disjoint T D := Disjoint.mono_left hTp.1 disjoint_sdiff_self_left
      refine ⟨T ∪ D, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hTp.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ D),
    Finset.card_univ, Fintype.card_fin, inv_mul_eq_div]

/-- Lower bound on `((m - k).choose s) / (m.choose s)` by `(1 - k / (m - s)) ^ s`
(`main.tex:487-489`). -/
theorem choose_sub_div_choose_ge_pow_s {m k s : ℕ} (hks : k + s ≤ m) (hsm : s < m) :
    (1 - (k : ℝ) / ((m - s : ℕ) : ℝ)) ^ s ≤ ((m - k).choose s : ℝ) / (m.choose s : ℝ) := by
  -- Induction on `s`: `choose (m - k) (r + 1) / choose m (r + 1) =
  --   ((m - k - r) / (m - r)) * (choose (m - k) r / choose m r)`.
  have hind : ∀ r ≤ s,
      (1 - (k : ℝ) / ((m - s : ℕ) : ℝ)) ^ r ≤ ((m - k).choose r : ℝ) / (m.choose r : ℝ) := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      have hrm : r < m := by omega
      have hmr_pos : (0 : ℝ) < ((m - r : ℕ) : ℝ) := by
        have : 0 < m - r := by omega
        positivity
      have hms_pos : (0 : ℝ) < ((m - s : ℕ) : ℝ) := by
        have : 0 < m - s := by omega
        positivity
      have hstep_eq : ((m - k).choose (r + 1) : ℝ) / (m.choose (r + 1) : ℝ) =
          (((m - k - r : ℕ) : ℝ) / ((m - r : ℕ) : ℝ)) *
            (((m - k).choose r : ℝ) / (m.choose r : ℝ)) := by
        have h1 : ((m - k).choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
            ((m - k).choose r : ℝ) * ((m - k - r : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq (m - k) r
        have h2 : (m.choose (r + 1) : ℝ) * ((r + 1 : ℕ) : ℝ) =
            (m.choose r : ℝ) * ((m - r : ℕ) : ℝ) := by
          exact_mod_cast Nat.choose_succ_right_eq m r
        have hr1 : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hc1 : (m.choose (r + 1) : ℝ) ≠ 0 := by
          have : 0 < m.choose (r + 1) := Nat.choose_pos (by omega)
          positivity
        have hc2 : (m.choose r : ℝ) ≠ 0 := by
          have : 0 < m.choose r := Nat.choose_pos (by omega)
          positivity
        have h1' : ((m - k).choose (r + 1) : ℝ) =
            ((m - k).choose r : ℝ) * ((m - k - r : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) := by
          rw [eq_div_iff hr1]; exact h1
        have h2' : (m.choose (r + 1) : ℝ) =
            (m.choose r : ℝ) * ((m - r : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) := by
          rw [eq_div_iff hr1]; exact h2
        rw [h1', h2']
        field_simp [hr1, hc2, hmr_pos.ne']
      have hfactor : 1 - (k : ℝ) / ((m - s : ℕ) : ℝ) ≤
          ((m - k - r : ℕ) : ℝ) / ((m - r : ℕ) : ℝ) := by
        have hnum : ((m - k - r : ℕ) : ℝ) = ((m - r : ℕ) : ℝ) - (k : ℝ) := by
          have : m - k - r + k = m - r := by omega
          have hR : ((m - k - r : ℕ) : ℝ) + (k : ℝ) = ((m - r : ℕ) : ℝ) := by exact_mod_cast this
          linarith
        rw [hnum, sub_div, div_self hmr_pos.ne']
        have hden_le : ((m - s : ℕ) : ℝ) ≤ ((m - r : ℕ) : ℝ) := by
          exact_mod_cast (show m - s ≤ m - r by omega)
        have hdiv_le : (k : ℝ) / ((m - r : ℕ) : ℝ) ≤ (k : ℝ) / ((m - s : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg k) hms_pos hden_le
        linarith
      have hbase_nonneg : 0 ≤ 1 - (k : ℝ) / ((m - s : ℕ) : ℝ) := by
        have hks' : (k : ℝ) ≤ ((m - s : ℕ) : ℝ) := by exact_mod_cast (show k ≤ m - s by omega)
        rw [sub_nonneg, div_le_one hms_pos]
        exact hks'
      rw [pow_succ', hstep_eq]
      exact mul_le_mul hfactor (ih (Nat.le_of_succ_le hr)) (by positivity)
        (div_nonneg (Nat.cast_nonneg _) hmr_pos.le)
  exact hind s le_rfl

/-- Symmetry-based lower bound `((m - k).choose s) / (m.choose s) ≥ ((m - s - k) / m) ^ k`
and `((m - k).choose (s - k)) / (m.choose s) ≥ ((s - k) / m) ^ k` (used for the multi-block
large-`γ` regime). -/
theorem choose_sub_div_choose_ge_pow_k {m k s : ℕ} (hks : k + s ≤ m) (hm : 0 < m) :
    (((m - s - k : ℕ) : ℝ) / (m : ℝ)) ^ k ≤ ((m - k).choose s : ℝ) / (m.choose s : ℝ) := by
  have hind : ∀ j ≤ k,
      (((m - s - k : ℕ) : ℝ) / (m : ℝ)) ^ j ≤ ((m - j).choose s : ℝ) / (m.choose s : ℝ) := by
    intro j
    induction j with
    | zero =>
      intro _
      have hch : (m.choose s : ℝ) ≠ 0 := by
        have : 0 < m.choose s := Nat.choose_pos (by omega)
        positivity
      simp [div_self hch]
    | succ j ih =>
      intro hj
      have hstep : ((m - (j + 1)).choose s : ℝ) / (m.choose s : ℝ) =
          (((m - s - j : ℕ) : ℝ) / ((m - j : ℕ) : ℝ)) *
            (((m - j).choose s : ℝ) / (m.choose s : ℝ)) := by
        -- `((m - j) - s) * (m - j).choose s = (m - j) * (m - j - 1).choose s`
        have hnat : (m - j - s) * (m - j).choose s = (m - j) * (m - (j + 1)).choose s := by
          have heq1 : m - j - 1 + 1 = m - j := by omega
          have heq2 : m - (j + 1) = m - j - 1 := by omega
          have hsym1 : (m - j).choose s = (m - j).choose (m - j - s) :=
            (Nat.choose_symm (by omega)).symm
          have hsym2 : (m - (j + 1)).choose s = (m - j - 1).choose (m - j - 1 - s) := by
            rw [heq2]
            exact (Nat.choose_symm (by omega)).symm
          rw [hsym1, hsym2]
          have hrec := Nat.add_one_mul_choose_eq (m - j - 1) (m - j - 1 - s)
          have hadd1 : m - j - 1 - s + 1 = m - j - s := by omega
          rw [heq1, hadd1] at hrec
          linarith
        have hR : ((m - s - j : ℕ) : ℝ) * ((m - j).choose s : ℝ) =
            ((m - j : ℕ) : ℝ) * ((m - (j + 1)).choose s : ℝ) := by
          have hsub : m - j - s = m - s - j := by omega
          rw [hsub] at hnat
          exact_mod_cast hnat
        have hmj_ne : ((m - j : ℕ) : ℝ) ≠ 0 := by
          have : 0 < m - j := by omega
          positivity
        have hch_ne : (m.choose s : ℝ) ≠ 0 := by
          have : 0 < m.choose s := Nat.choose_pos (by omega)
          positivity
        have hsol : ((m - (j + 1)).choose s : ℝ) =
            ((m - s - j : ℕ) : ℝ) / ((m - j : ℕ) : ℝ) * ((m - j).choose s : ℝ) := by
          rw [div_mul_eq_mul_div, eq_div_iff hmj_ne, mul_comm]
          exact hR.symm
        rw [hsol]
        ring
      have hfac : ((m - s - k : ℕ) : ℝ) / (m : ℝ) ≤
          ((m - s - j : ℕ) : ℝ) / ((m - j : ℕ) : ℝ) := by
        have hnum : ((m - s - k : ℕ) : ℝ) ≤ ((m - s - j : ℕ) : ℝ) := by
          exact_mod_cast (show m - s - k ≤ m - s - j by omega)
        have hden : ((m - j : ℕ) : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (Nat.sub_le m j)
        have hmj_pos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := by
          have : 0 < m - j := by omega
          positivity
        exact (div_le_div_of_nonneg_right hnum (Nat.cast_nonneg m)).trans
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmj_pos hden)
      rw [pow_succ', hstep]
      exact mul_le_mul hfac (ih (Nat.le_of_succ_le hj)) (by positivity) (by positivity)
  exact hind k le_rfl

/-- Lower bound on `((m - k).choose (s - k)) / (m.choose s) ≥ ((s - k) / m) ^ k`. -/
theorem choose_sub_sub_div_choose_ge_pow_k {m k s : ℕ} (hks : k ≤ s) (hsm : s ≤ m) (hm : 0 < m) :
    (((s - k : ℕ) : ℝ) / (m : ℝ)) ^ k ≤ ((m - k).choose (s - k) : ℝ) / (m.choose s : ℝ) := by
  -- Use symmetry: `(m - k).choose (s - k) = (m - k).choose (m - s)` and
  -- `m.choose s = m.choose (m - s)`.
  have h1 : (m - k).choose (s - k) = (m - k).choose (m - s) := by
    have heq : m - k - (s - k) = m - s := by omega
    rw [← heq]
    exact (Nat.choose_symm (by omega)).symm
  have h2 : m.choose s = m.choose (m - s) := (Nat.choose_symm hsm).symm
  rw [h1, h2]
  have hsub : m - (m - s) - k = s - k := by omega
  rw [← hsub]
  exact choose_sub_div_choose_ge_pow_k (by omega) hm

/-! ### Lemma 3.3 (`lem:public`, `main.tex:469-480`) -/

/-- The set of `k` public items (`t.val < k`) in `Fin (n * k)`. -/
def publicItemSet (n k : ℕ) : Finset (Fin (n * k)) :=
  Finset.univ.filter (fun t : Fin (n * k) ↦ t.val < k)

/-- The set of `k` items belonging to block `j : Fin n` (`t.val / k = j.val`) in `Fin (n * k)`. -/
def blockItemSet (n k : ℕ) (j : Fin n) : Finset (Fin (n * k)) :=
  Finset.univ.filter (fun t : Fin (n * k) ↦ t.val / k = j.val)

theorem mem_publicItemSet_iff {n k : ℕ} {t : Fin (n * k)} :
    t ∈ publicItemSet n k ↔ t.val < k := by
  simp [publicItemSet]

theorem mem_blockItemSet_iff {n k : ℕ} {j : Fin n} {t : Fin (n * k)} :
    t ∈ blockItemSet n k j ↔ t.val / k = j.val := by
  simp [blockItemSet]

theorem card_publicItemSet {n k : ℕ} [NeZero n] : (publicItemSet n k).card = k := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hkm : k ≤ n * k := Nat.le_mul_of_pos_left k (by omega)
  refine (Finset.card_bij (fun t ht ↦
      (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun s _ ↦ ⟨⟨s.val, lt_of_lt_of_le s.isLt hkm⟩, by simp [s.isLt],
      by ext; rfl⟩)).trans (by simp)

theorem card_blockItemSet {n k : ℕ} (hk : 0 < k) (j : Fin n) :
    (blockItemSet n k j).card = k := by
  refine (Finset.card_bij (fun t _ ↦ (⟨t.val % k, Nat.mod_lt _ hk⟩ : Fin k))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_).trans (by simp)
  · intro t₁ ht₁ t₂ ht₂ hmod
    simp only [blockItemSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
    have hmod' : t₁.val % k = t₂.val % k := by simpa using congrArg Fin.val hmod
    have hdiv : t₁.val / k = t₂.val / k := ht₁.trans ht₂.symm
    have h1 := Nat.div_add_mod t₁.val k
    have h2 := Nat.div_add_mod t₂.val k
    exact Fin.ext (by rw [← h1, ← h2, hdiv, hmod'])
  · intro r _
    have hlt : j.val * k + r.val < n * k := by
      have hj : j.val + 1 ≤ n := j.isLt
      calc j.val * k + r.val < j.val * k + k := Nat.add_lt_add_left r.isLt _
        _ = (j.val + 1) * k := by ring
        _ ≤ n * k := Nat.mul_le_mul_right k hj
    refine ⟨⟨j.val * k + r.val, hlt⟩, ?_, ?_⟩
    · simp only [blockItemSet, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [mul_comm, Nat.mul_add_div hk, Nat.div_eq_of_lt r.isLt, add_zero]
    · ext
      simp only [mul_comm j.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]

theorem disjoint_blockItemSet {n k : ℕ} {j₁ j₂ : Fin n} (hne : j₁ ≠ j₂) :
    Disjoint (blockItemSet n k j₁) (blockItemSet n k j₂) := by
  rw [Finset.disjoint_left]
  intro t ht₁ ht₂
  simp only [blockItemSet, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
  exact hne (Fin.ext (ht₁.symm.trans ht₂))

/-- **Lemma 3.3 (`lem:public`, `main.tex:469-480`)**: in a uniform random ordering of the `n * k`
items (`n ≥ 1`, `k ≥ 1`), for a prefix of size `s ≤ n * k` (fraction `ε = s / (n * k)`), the
probability that at most `(5 ε / 12) · k` public items appear in the `ε`-prefix is at most
`2 exp (-ε k / 8)`. -/
theorem lem_public_items {n k s : ℕ} [NeZero n] (hk : 0 < k) (hs : s ≤ n * k) :
    (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
          (((permPrefixSet π s hs ∩ publicItemSet n k).card : ℝ) ≤
            (5 * ((s : ℝ) / ((n * k : ℕ) : ℝ)) / 12) * (k : ℝ)))).card : ℝ) ≤
      2 * Real.exp (-(((s : ℝ) / ((n * k : ℕ) : ℝ)) * (k : ℝ) / 8)) := by
  set eps : ℝ := (s : ℝ) / ((n * k : ℕ) : ℝ)
  set δ : ℝ := 2 * Real.exp (-(eps * (k : ℝ) / 8))
  -- Trivial case when `δ ≥ 1` (probability is always `≤ 1`).
  by_cases hδ1 : 1 ≤ δ
  · have hle1 : (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
          (((permPrefixSet π s hs ∩ publicItemSet n k).card : ℝ) ≤
            (5 * eps / 12) * (k : ℝ)))).card : ℝ) ≤ 1 := by
      have hN : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ) := by
        exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin (n * k)))
      rw [inv_mul_eq_div, div_le_one hN]
      exact_mod_cast Finset.card_filter_le _ _
    exact hle1.trans hδ1
  -- Non-trivial case `0 < δ < 1`: apply Devanur–Hayes Lemma 3.2 (`lem:dh`) to the public indicator.
  push Not at hδ1
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hm : 0 < n * k := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne n)) hk
  let Y : Fin (n * k) → ℝ := fun t ↦ if t.val < k then 1 else 0
  have hY_ne : ∃ j : Fin (n * k), Y j ≠ 0 := ⟨⟨0, hm⟩, by simp [Y, hk]⟩
  have hY_linf : vecLinfNorm hm Y = 1 := by
    apply le_antisymm
    · rw [vecLinfNorm_le_iff]
      intro t
      dsimp [Y]
      split_ifs <;> norm_num
    · have h0 := abs_le_vecLinfNorm hm Y ⟨0, hm⟩
      simpa [Y, hk] using h0
  have hY_sum : ∑ j : Fin (n * k), Y j = k := by
    have : ∑ j : Fin (n * k), Y j = ((publicItemSet n k).card : ℝ) := by
      simp [Y, publicItemSet, Finset.sum_boole]
    rw [this, card_publicItemSet]
  have hY_l2 : vecL2Norm Y = Real.sqrt k := by
    have hsq_sum : ∑ j : Fin (n * k), (Y j) ^ 2 = (k : ℝ) := by
      have hsq : ∀ j : Fin (n * k), (Y j) ^ 2 = Y j := by
        intro j; dsimp [Y]; split_ifs <;> norm_num
      simp_rw [hsq]
      exact hY_sum
    have hsq : (vecL2Norm Y) ^ 2 = (k : ℝ) := by rw [vecL2Norm_sq, hsq_sum]
    rw [← Real.sqrt_sq (vecL2Norm_nonneg Y), hsq]
  have hlog : Real.log (2 / δ) = eps * (k : ℝ) / 8 := by
    dsimp [δ]
    have hdiv : 2 / (2 * Real.exp (-(eps * (k : ℝ) / 8))) = Real.exp (eps * (k : ℝ) / 8) := by
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos _).ne']
    rw [hdiv, Real.log_exp]
  have heps_nonneg : 0 ≤ eps := by dsimp [eps]; positivity
  have hthresh : (2 / 3 : ℝ) * vecLinfNorm hm Y * Real.log (2 / δ) +
      vecL2Norm Y * Real.sqrt (2 * eps * Real.log (2 / δ)) = (7 / 12 : ℝ) * eps * (k : ℝ) := by
    rw [hY_linf, hY_l2, hlog]
    have hsq : Real.sqrt (k : ℝ) * Real.sqrt (2 * eps * (eps * (k : ℝ) / 8)) =
        eps * (k : ℝ) / 2 := by
      rw [← Real.sqrt_mul (Nat.cast_nonneg k)]
      have harg : (k : ℝ) * (2 * eps * (eps * (k : ℝ) / 8)) = (eps * (k : ℝ) / 2) ^ 2 := by ring
      rw [harg, Real.sqrt_sq (by positivity)]
    linarith
  have hdh := devanur_hayes_concentration_perm hs hm Y hY_ne hδ0 hδ1
  have hsub : Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
      (((permPrefixSet π s hs ∩ publicItemSet n k).card : ℝ) ≤ (5 * eps / 12) * (k : ℝ))) ⊆
      Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
        (2 / 3 : ℝ) * vecLinfNorm hm Y * Real.log (2 / δ) +
          vecL2Norm Y * Real.sqrt (2 * eps * Real.log (2 / δ)) ≤
        |(∑ j ∈ permPrefixSet π s hs, Y j) - eps * ∑ j : Fin (n * k), Y j|) := by
    intro π hπ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
    rw [hthresh, hY_sum]
    have hsum_eq : ∑ j ∈ permPrefixSet π s hs, Y j =
        ((permPrefixSet π s hs ∩ publicItemSet n k).card : ℝ) := by
      calc ∑ j ∈ permPrefixSet π s hs, Y j
          = ∑ j ∈ (permPrefixSet π s hs).filter (fun t : Fin (n * k) ↦ t.val < k), (1 : ℝ) := by
            simp [Y, Finset.sum_boole]
        _ = ((permPrefixSet π s hs ∩ publicItemSet n k).card : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one, publicItemSet]
            congr 2
            ext t
            simp
    rw [hsum_eq]
    have hdiff : (7 / 12 : ℝ) * eps * (k : ℝ) ≤
        eps * (k : ℝ) - ((permPrefixSet π s hs ∩ publicItemSet n k).card : ℝ) := by
      linarith
    calc (7 / 12 : ℝ) * eps * (k : ℝ)
        ≤ eps * (k : ℝ) - ((permPrefixSet π s hs ∩ publicItemSet n k).card : ℝ) := hdiff
      _ ≤ |eps * (k : ℝ) - ((permPrefixSet π s hs ∩ publicItemSet n k).card : ℝ)| := le_abs_self _
      _ = |((permPrefixSet π s hs ∩ publicItemSet n k).card : ℝ) - eps * (k : ℝ)| :=
          abs_sub_comm _ _
  have hcard_le : ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
      (((permPrefixSet π s hs ∩ publicItemSet n k).card : ℝ) ≤
        (5 * eps / 12) * (k : ℝ)))).card : ℝ) ≤
      ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
        (2 / 3 : ℝ) * vecLinfNorm hm Y * Real.log (2 / δ) +
          vecL2Norm Y * Real.sqrt (2 * eps * Real.log (2 / δ)) ≤
        |(∑ j ∈ permPrefixSet π s hs, Y j) - eps * ∑ j : Fin (n * k), Y j|)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact (mul_le_mul_of_nonneg_left hcard_le (inv_nonneg.mpr (Nat.cast_nonneg _))).trans hdh

/-! ### Lemma 3.4 (`lem:private`, `main.tex:482-497`) -/

/-- Elementary concavity inequality: `(4 : ℝ) ^ (-x) ≤ 1 - x` for all `x ∈ [0, 1 / 2]`
(`main.tex:489`). -/
private theorem four_rpow_neg_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (4 : ℝ) ^ (-x) ≤ 1 - x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 4 / 2))
    (show 0 ≤ 1 - 2 * x by linarith) (show 0 ≤ 2 * x by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hlhs : Real.exp (2 * x * (-Real.log 4 / 2)) = (4 : ℝ) ^ (-x) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4)]
    congr 1
    ring
  have hrhs : Real.exp (-Real.log 4 / 2) = 1 / 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    have harg : -((2 : ℕ) * Real.log 2) / 2 = -Real.log 2 := by
      push_cast
      ring
    rw [harg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
  rw [hlhs, hrhs] at hconv
  linarith

/-- **Lemma 3.4 (`lem:private`, `main.tex:482-497`)**: under the paper's proof condition
`2 / (1 - ε) ≤ n` (`main.tex:489`), the probability that all `n - 1` private item types appear in
the `ε`-prefix (of size `s`, with `ε = s / (n * k) ∈ (0, 1)`) is at most
`exp (-(n - 1) · 4^{-(ε k) / (1 - ε)})`. -/
theorem lem_private_items {n k s : ℕ} (hn2 : 2 ≤ n) (hk : 0 < k) (hs0 : 0 < s)
    (hsm : s < n * k)
    (hn_large : 2 / (1 - (s : ℝ) / ((n * k : ℕ) : ℝ)) ≤ (n : ℝ)) :
    (Fintype.card (Equiv.Perm (Fin (n * k))) : ℝ)⁻¹ *
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin (n * k)) ↦
          ∀ j : Fin (n - 1),
            (permPrefixSet π s hsm.le ∩
              blockItemSet n k ⟨j.val + 1, by omega⟩).Nonempty)).card : ℝ) ≤
      Real.exp (-((n - 1 : ℕ) : ℝ) *
        (4 : ℝ) ^ (-(((s : ℝ) / ((n * k : ℕ) : ℝ)) * (k : ℝ) /
          (1 - (s : ℝ) / ((n * k : ℕ) : ℝ))))) := by
  set m := n * k
  set eps : ℝ := (s : ℝ) / (m : ℝ)
  have hm_pos : 0 < m := Nat.mul_pos (by omega) hk
  have heps_pos : 0 < eps := div_pos (Nat.cast_pos.mpr hs0) (Nat.cast_pos.mpr hm_pos)
  have heps_lt1 : eps < 1 := by
    dsimp [eps]
    rw [div_lt_one (Nat.cast_pos.mpr hm_pos)]
    exact_mod_cast hsm
  have h1me_pos : 0 < 1 - eps := sub_pos.mpr heps_lt1
  let D : Fin (n - 1) → Finset (Fin m) := fun j ↦ blockItemSet n k ⟨j.val + 1, by omega⟩
  have hD_disj : ∀ j₁ j₂ : Fin (n - 1), j₁ ≠ j₂ → Disjoint (D j₁) (D j₂) := by
    intro j₁ j₂ hne
    refine disjoint_blockItemSet fun heq ↦ hne (Fin.ext ?_)
    have := congrArg Fin.val heq
    dsimp only at this
    omega
  -- Bridge from permutations to uniform `s`-subsets `Finset.powersetCard s Finset.univ`.
  let P : Finset (Fin m) → Prop := fun S ↦ ∀ j : Fin (n - 1), (S ∩ D j).Nonempty
  have hbridge := avg_perm_permPrefixSet hsm.le (fun S ↦ if P S then (1 : ℝ) else 0)
  have hlhs : (∑ π : Equiv.Perm (Fin m), if P (permPrefixSet π s hsm.le) then (1 : ℝ) else 0) =
      ((Finset.univ.filter
        (fun π : Equiv.Perm (Fin m) ↦ P (permPrefixSet π s hsm.le))).card : ℝ) := by
    rw [Finset.sum_boole]
  have hrhs : (∑ A ∈ Finset.powersetCard s (Finset.univ : Finset (Fin m)),
        if P A then (1 : ℝ) else 0) =
      (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter P).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [hlhs, hrhs] at hbridge
  change (Fintype.card (Equiv.Perm (Fin m)) : ℝ)⁻¹ *
      ((Finset.univ.filter
        (fun π : Equiv.Perm (Fin m) ↦ P (permPrefixSet π s hsm.le))).card : ℝ) ≤ _
  rw [hbridge]
  -- Negative correlation over the `n - 1` disjoint private blocks.
  have hneg := powersetCard_all_blocks_hit_le hsm.le D hD_disj
  -- Bound each factor `1 - Pr[Disjoint S (D j)] ≤ 1 - 4^{-(ε k)/(1 - ε)}`.
  set p : ℝ := (4 : ℝ) ^ (-(eps * (k : ℝ) / (1 - eps)))
  have hp_pos : 0 < p := Real.rpow_pos_of_pos (by norm_num) _
  have hks_le : k + s ≤ m := by
    -- From `2 / (1 - eps) ≤ n` we get `1 - eps ≥ 2 / n > 1 / n`, so `m - s ≥ 2 k > k`.
    have h1 : 2 ≤ (n : ℝ) * (1 - eps) := (div_le_iff₀ h1me_pos).mp hn_large
    have h2 : (n : ℝ) * (1 - eps) = ((m - s : ℕ) : ℝ) / (k : ℝ) := by
      dsimp [eps, m]
      have hsub : ((n * k - s : ℕ) : ℝ) = (n : ℝ) * (k : ℝ) - (s : ℝ) := by
        have h1' : (s : ℝ) ≤ ((n * k : ℕ) : ℝ) := by exact_mod_cast hsm.le
        rw [Nat.cast_sub hsm.le, Nat.cast_mul]
      rw [hsub]
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hk_ne, hn_ne]
    rw [h2, le_div_iff₀ (Nat.cast_pos.mpr hk)] at h1
    have hnat : 2 * k ≤ m - s := by exact_mod_cast h1
    omega
  have hfactor : ∀ j : Fin (n - 1),
      p ≤ ((m.choose s : ℝ))⁻¹ *
        (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
          (fun S ↦ Disjoint S (D j))).card : ℝ) := by
    intro j
    rw [prob_disjoint_block_eq (D j), card_blockItemSet hk]
    have hch_ge := choose_sub_div_choose_ge_pow_s hks_le hsm
    -- Compare `(1 - k / (m - s)) ^ s` with `4 ^ (-(eps * k / (1 - eps)))`.
    have hfrac_eq : (k : ℝ) / ((m - s : ℕ) : ℝ) = 1 / ((1 - eps) * (n : ℝ)) := by
      have hsub : ((m - s : ℕ) : ℝ) = (1 - eps) * ((m : ℝ)) := by
        dsimp [eps]
        rw [Nat.cast_sub hsm.le]
        have hm_ne : (m : ℝ) ≠ 0 := by positivity
        field_simp [hm_ne]
      rw [hsub]
      dsimp [m]
      push_cast
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hk_ne, hn_ne, h1me_pos.ne']
    rw [hfrac_eq] at hch_ge
    set x : ℝ := 1 / ((1 - eps) * (n : ℝ))
    have hx0 : 0 ≤ x := by dsimp [x]; positivity
    have hx1 : x ≤ 1 / 2 := by
      dsimp [x]
      have h1 : 2 ≤ (1 - eps) * (n : ℝ) := by
        have := (div_le_iff₀ h1me_pos).mp hn_large
        linarith
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      exact h1
    have h4le := four_rpow_neg_le_one_sub hx0 hx1
    have hpow : ((4 : ℝ) ^ (-x)) ^ s ≤ (1 - x) ^ s :=
      pow_le_pow_left₀ (Real.rpow_pos_of_pos (by norm_num) _).le h4le s
    have hp_eq : ((4 : ℝ) ^ (-x)) ^ s = p := by
      rw [← Real.rpow_natCast ((4 : ℝ) ^ (-x)) s,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      congr 1
      dsimp [x, eps, m]
      push_cast
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      field_simp [hk_ne, hn_ne, h1me_pos.ne']
    rw [hp_eq] at hpow
    exact hpow.trans hch_ge
  have hprod_le : ∏ j : Fin (n - 1),
      (1 - ((m.choose s : ℝ))⁻¹ *
        (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
          (fun S ↦ Disjoint S (D j))).card : ℝ)) ≤
      (1 - p) ^ (n - 1) := by
    calc ∏ j : Fin (n - 1),
          (1 - ((m.choose s : ℝ))⁻¹ *
            (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
              (fun S ↦ Disjoint S (D j))).card : ℝ))
        ≤ ∏ _j : Fin (n - 1), (1 - p) := by
          refine Finset.prod_le_prod₀ ?_ (fun j _ ↦ by linarith [hfactor j])
          intro j _
          have hcard_le : (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
              (fun S ↦ Disjoint S (D j))).card : ℝ) ≤ (m.choose s : ℝ) := by
            have : ((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
                (fun S ↦ Disjoint S (D j))).card ≤ m.choose s := by
              calc _ ≤ (Finset.powersetCard s (Finset.univ : Finset (Fin m))).card :=
                    Finset.card_filter_le _ _
                _ = m.choose s := by simp [Finset.card_powersetCard]
            exact_mod_cast this
          have hch_pos : (0 : ℝ) < (m.choose s : ℝ) := by
            have : 0 < m.choose s := Nat.choose_pos hsm.le
            positivity
          have hle1 : ((m.choose s : ℝ))⁻¹ *
              (((Finset.powersetCard s (Finset.univ : Finset (Fin m))).filter
                (fun S ↦ Disjoint S (D j))).card : ℝ) ≤ 1 := by
            rw [inv_mul_eq_div, div_le_one hch_pos]
            exact hcard_le
          linarith
      _ = (1 - p) ^ (n - 1) := by simp
  have hp_le1 : p ≤ 1 := by
    dsimp [p]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by
      have : 0 ≤ eps * (k : ℝ) / (1 - eps) := by positivity
      linarith)
  have hexp_le : (1 - p) ^ (n - 1) ≤ Real.exp (-((n - 1 : ℕ) : ℝ) * p) := by
    have h1 : 1 - p ≤ Real.exp (-p) := by
      have := Real.add_one_le_exp (-p)
      linarith
    calc (1 - p) ^ (n - 1) ≤ (Real.exp (-p)) ^ (n - 1) :=
          pow_le_pow_left₀ (by linarith) h1 (n - 1)
      _ = Real.exp (-((n - 1 : ℕ) : ℝ) * p) := by
          rw [← Real.exp_nat_mul]
          congr 1
          ring
  exact (hneg.trans hprod_le).trans hexp_le

/-- Sharpness witness for Lemma 3.4 (`lem:private`, `main.tex:482-497`): when `n = 2, k = 5, s = 9`
(so `ε = 9/10` and `n = 2 < 2 / (1 - ε) = 20`, violating the proof condition at `main.tex:489`),
every `9`-element prefix of the `10` items contains at least `4` private items, so the event has
probability `1`, strictly exceeding `exp (-(2 - 1) · 4^{-(9/10 · 5)/(1/10)}) < 1`. -/
theorem lem_private_counterexample_small_n :
    (Fintype.card (Equiv.Perm (Fin (2 * 5))) : ℝ)⁻¹ *
        ((Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * 5)) ↦
          ∀ j : Fin (2 - 1),
            (permPrefixSet π 9 (by decide : 9 ≤ 2 * 5) ∩
              blockItemSet 2 5 ⟨j.val + 1, by omega⟩).Nonempty)).card : ℝ) >
      Real.exp (-((2 - 1 : ℕ) : ℝ) *
        (4 : ℝ) ^ (-(((9 : ℝ) / ((2 * 5 : ℕ) : ℝ)) * (5 : ℝ) /
          (1 - (9 : ℝ) / ((2 * 5 : ℕ) : ℝ))))) := by
  -- Every `9`-element subset of `Fin 10` intersects the `5`-element private block `1`.
  have hall : ∀ π : Equiv.Perm (Fin (2 * 5)), ∀ j : Fin (2 - 1),
      (permPrefixSet π 9 (by decide : 9 ≤ 2 * 5) ∩
        blockItemSet 2 5 ⟨j.val + 1, by omega⟩).Nonempty := by
    intro π j
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint (permPrefixSet π 9 (by decide : 9 ≤ 2 * 5))
        (blockItemSet 2 5 ⟨j.val + 1, by omega⟩) := Finset.disjoint_iff_inter_eq_empty.mpr hemp
    have hcard_union : (permPrefixSet π 9 (by decide : 9 ≤ 2 * 5) ∪
        blockItemSet 2 5 ⟨j.val + 1, by omega⟩).card ≤ 10 := by
      calc _ ≤ (Finset.univ : Finset (Fin (2 * 5))).card := Finset.card_le_univ _
        _ = 10 := by simp
    rw [Finset.card_union_of_disjoint hdisj, card_permPrefixSet,
      card_blockItemSet (by decide : 0 < 5)] at hcard_union
    omega
  have hfilt : Finset.univ.filter (fun π : Equiv.Perm (Fin (2 * 5)) ↦
      ∀ j : Fin (2 - 1),
        (permPrefixSet π 9 (by decide : 9 ≤ 2 * 5) ∩
          blockItemSet 2 5 ⟨j.val + 1, by omega⟩).Nonempty) = Finset.univ := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact hall π
  rw [hfilt, Finset.card_univ]
  have hN : (Fintype.card (Equiv.Perm (Fin (2 * 5))) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Equiv.Perm (Fin (2 * 5)))).ne'
  rw [inv_mul_cancel₀ hN]
  have hneg : -((2 - 1 : ℕ) : ℝ) *
      (4 : ℝ) ^ (-(((9 : ℝ) / ((2 * 5 : ℕ) : ℝ)) * (5 : ℝ) /
        (1 - (9 : ℝ) / ((2 * 5 : ℕ) : ℝ)))) < 0 := by
    have h4pos : (0 : ℝ) < (4 : ℝ) ^ (-(((9 : ℝ) / ((2 * 5 : ℕ) : ℝ)) * (5 : ℝ) /
        (1 - (9 : ℝ) / ((2 * 5 : ℕ) : ℝ)))) := Real.rpow_pos_of_pos (by norm_num) _
    have h1 : ((2 - 1 : ℕ) : ℝ) = 1 := by norm_num
    rw [h1]
    linarith
  exact Real.exp_lt_one_iff.mpr hneg

end Papers.arxiv_2210_07333
