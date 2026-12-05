module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v1),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic
public import Papers.arxiv_2207_00504.BeliefPropagation
public import Papers.arxiv_2207_00504.Model

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Log.SumExp

/-!
# Zero-Temperature Max-Sum Limit, Integrality, and Soft-`J` Cutoff Bounds

This module formalizes the `β → ∞` zero-temperature limit from finite-temperature Belief
Propagation to hard-constraint and soft-`J` Max-Sum (`arXiv:2207.00504v1`, Section II.D,
) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
together with message integrality on acyclic Tanner graphs and sharp soft-`J` message bounds.

## Source correspondence

* `sections/definitions.tex:113-147`: zero-`T` limit `(120)-(122)`, `(135)-(136)`, Max-Sum
  equations `(127)-(128)`, integrality `(140)`, and soft-`J` equations/bounds `(141)-(147)`.

## Formalization Notes

* `sections/definitions.tex:142` (and `sections/cavity_method_equations.tex:258`) write
  `1 + J * (d_{max} + 1)` instead of the sharp upper bound `1 + J * (d_{max} - 1)`, proved in
  `softMS_var_abs_le`, `softMS_var_lt_paper_bound`, and `exists_softMS_var_sharp_bound`.
-/

public section

namespace Papers.arxiv_2207_00504

open CodingTheory Finset Filter Topology

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

private lemma zmod2_sum_univ (f : ZMod 2 → ℝ) : ∑ b : ZMod 2, f b = f 0 + f 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]

private lemma spinOfBit_fintype_sum {α : Type*} [Fintype α] (x : α → ZMod 2) :
    spinOfBit (∑ i : α, x i) = ∏ i : α, spinOfBit (x i) := spinOfBit_sum Finset.univ x

/-- Product-of-signs commutes with finite products over `Finset`. -/
theorem real_sign_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    Real.sign (∏ i ∈ s, f i) = ∏ i ∈ s, Real.sign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih]
    rcases lt_trichotomy (f a) 0 with h1 | h1 | h1 <;>
      rcases lt_trichotomy (∏ i ∈ s, f i) 0 with h2 | h2 | h2 <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, h1, h2, mul_pos_of_neg_of_neg,
        mul_neg_of_neg_of_pos, mul_neg_of_pos_of_neg]

/-- Any finite product of `Real.sign` values belongs to `{0, 1, -1}`. -/
theorem prod_sign_cases {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∏ i ∈ s, Real.sign (f i)) = 0 ∨ (∏ i ∈ s, Real.sign (f i)) = 1 ∨
      (∏ i ∈ s, Real.sign (f i)) = -1 := by
  rw [← real_sign_prod]
  rcases lt_trichotomy (∏ i ∈ s, f i) 0 with h | h | h
  · exact Or.inr (Or.inr (Real.sign_of_neg h))
  · exact Or.inl (by simp [h])
  · exact Or.inr (Or.inl (Real.sign_of_pos h))

private lemma finset_eventually_all {ι α : Type*} {p : Filter α} (S : Finset ι)
    {P : α → ι → Prop} (h : ∀ i ∈ S, ∀ᶠ x in p, P x i) : ∀ᶠ x in p, ∀ i ∈ S, P x i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact Eventually.of_forall fun _ _ h0 ↦ absurd h0 (Finset.notMem_empty _)
  | @insert a s ha ih =>
    filter_upwards [h a (Finset.mem_insert_self a s),
      ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)] with x hxa hxs i hi
    rcases Finset.mem_insert.mp hi with rfl | his; exacts [hxa, hxs i his]

/-! ### 1. Zero-Temperature Limit `β → ∞` to Max-Sum -/

section MaxSumAndZeroT

variable {V F : Type*} [Fintype V] [Fintype F]

/-- Hard-constraint Max-Sum fixed-point equations for variable-to-factor messages `h` and
factor-to-variable messages `u`. -/
def IsMaxSumFixedPoint [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (s : V → ℝ) (h : V → F → ℝ) (u : F → V → ℝ) : Prop :=
  (∀ i a, G.adj i a → h i a = s i + ∑ b ∈ (G.checkNeighbors i).erase a, u b i) ∧
  (∀ a i, G.adj i a → ∀ hne : ((G.vnNeighbors a).erase i).Nonempty,
    u a i = (∏ j ∈ (G.vnNeighbors a).erase i, Real.sign (h j a)) *
      ((G.vnNeighbors a).erase i).inf' hne fun j ↦ |h j a|)

/-- Definitional unfolding of `IsMaxSumFixedPoint`. -/
theorem isMaxSumFixedPoint_def [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    (s : V → ℝ) (h : V → F → ℝ) (u : F → V → ℝ) : IsMaxSumFixedPoint G s h u =
      ((∀ i a, G.adj i a → h i a = s i + ∑ b ∈ (G.checkNeighbors i).erase a, u b i) ∧
      (∀ a i, G.adj i a → ∀ hne : ((G.vnNeighbors a).erase i).Nonempty,
        u a i = (∏ j ∈ (G.vnNeighbors a).erase i, Real.sign (h j a)) *
          ((G.vnNeighbors a).erase i).inf' hne fun j ↦ |h j a|)) := by rfl

/-- Characterization of `IsMaxSumFixedPoint`. -/
@[simp, grind =] theorem isMaxSumFixedPoint_iff [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (s : V → ℝ) (h : V → F → ℝ) (u : F → V → ℝ) :
    IsMaxSumFixedPoint G s h u ↔
      (∀ i a, G.adj i a → h i a = s i + ∑ b ∈ (G.checkNeighbors i).erase a, u b i) ∧
      (∀ a i, G.adj i a → ∀ hne : ((G.vnNeighbors a).erase i).Nonempty,
        u a i = (∏ j ∈ (G.vnNeighbors a).erase i, Real.sign (h j a)) *
          ((G.vnNeighbors a).erase i).inf' hne fun j ↦ |h j a|) := by rfl

/-- Soft-`J` Max-Sum fixed-point equations with penalty cutoff `J`. -/
def IsSoftMSFixedPoint [DecidableEq V] [DecidableEq F] (G : TannerGraph V F) (J : ℝ)
    (s : V → ℝ) (h : V → F → ℝ) (u : F → V → ℝ) : Prop :=
  (∀ i a, G.adj i a → h i a = s i + ∑ b ∈ (G.checkNeighbors i).erase a, u b i) ∧
  (∀ a i, G.adj i a → u a i = if hne : ((G.vnNeighbors a).erase i).Nonempty then
    (∏ j ∈ (G.vnNeighbors a).erase i, Real.sign (h j a)) *
      min (((G.vnNeighbors a).erase i).inf' hne fun j ↦ |h j a|) J else J)

/-- Definitional unfolding of `IsSoftMSFixedPoint`. -/
theorem isSoftMSFixedPoint_def [DecidableEq V] [DecidableEq F] (G : TannerGraph V F) (J : ℝ)
    (s : V → ℝ) (h : V → F → ℝ) (u : F → V → ℝ) : IsSoftMSFixedPoint G J s h u =
      ((∀ i a, G.adj i a → h i a = s i + ∑ b ∈ (G.checkNeighbors i).erase a, u b i) ∧
      (∀ a i, G.adj i a → u a i = if hne : ((G.vnNeighbors a).erase i).Nonempty then
        (∏ j ∈ (G.vnNeighbors a).erase i, Real.sign (h j a)) *
          min (((G.vnNeighbors a).erase i).inf' hne fun j ↦ |h j a|) J else J)) := by rfl

/-- Characterization of `IsSoftMSFixedPoint`. -/
@[simp, grind =] theorem isSoftMSFixedPoint_iff [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (J : ℝ) (s : V → ℝ) (h : V → F → ℝ) (u : F → V → ℝ) :
    IsSoftMSFixedPoint G J s h u ↔
      (∀ i a, G.adj i a → h i a = s i + ∑ b ∈ (G.checkNeighbors i).erase a, u b i) ∧
      (∀ a i, G.adj i a → u a i = if hne : ((G.vnNeighbors a).erase i).Nonempty then
        (∏ j ∈ (G.vnNeighbors a).erase i, Real.sign (h j a)) *
          min (((G.vnNeighbors a).erase i).inf' hne fun j ↦ |h j a|) J else J) := by rfl

/-- Max-Sum single-site belief `h_i = s_i + ∑_{a ∈ ∂i} u_{a → i}`. -/
def maxSumBelief (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ) (i : V) : ℝ :=
  s i + ∑ a ∈ G.checkNeighbors i, u a i

/-- Definitional unfolding of `maxSumBelief`. -/
theorem maxSumBelief_def (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ) :
    maxSumBelief G s u = fun i ↦ s i + ∑ a ∈ G.checkNeighbors i, u a i := by rfl

/-- Pointwise evaluation of `maxSumBelief`. -/
@[simp, grind =] theorem maxSumBelief_apply (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ)
    (i : V) : maxSumBelief G s u i = s i + ∑ a ∈ G.checkNeighbors i, u a i := by rfl

/-- Laplace / log-sum-exp asymptotics at `β → ∞`: `(1 / β) * log ∑ exp(β * g β i) → sup' e`. -/
theorem tendsto_log_sum_exp_atTop {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (e : ι → ℝ) (g : ℝ → ι → ℝ) (hg : ∀ i ∈ S, Tendsto (fun β ↦ g β i) atTop (𝓝 (e i))) :
    Tendsto (fun β ↦ (1 / β) * Real.log (∑ i ∈ S, Real.exp (β * g β i)))
      atTop (𝓝 (S.sup' hS e)) := by
  have hsup : Tendsto (fun β ↦ S.sup' hS (g β)) atTop (𝓝 (S.sup' hS e)) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨B, hB⟩ := eventually_atTop.mp (finset_eventually_all S fun i hi ↦
      eventually_atTop.mpr (Metric.tendsto_atTop.mp (hg i hi) ε hε))
    refine ⟨B, fun β hβ ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_lt_iff]; constructor
    · obtain ⟨i, hi, hmax⟩ := S.exists_mem_eq_sup' hS (g β)
      have hd := hB β hβ i hi; rw [Real.dist_eq, abs_sub_lt_iff] at hd
      rw [hmax]; linarith [Finset.le_sup' e hi]
    · obtain ⟨i, hi, hmax⟩ := S.exists_mem_eq_sup' hS e
      have hd := hB β hβ i hi; rw [Real.dist_eq, abs_sub_lt_iff] at hd
      rw [hmax]; linarith [Finset.le_sup' (g β) hi]
  have hzero : Tendsto (fun β : ℝ ↦ (1 / β) * Real.log (S.card : ℝ)) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_inv_atTop_zero.mul_const (Real.log (S.card : ℝ))
  have hsup_mul : ∀ (β : ℝ), 0 < β →
      S.sup' hS (fun i ↦ β * g β i) = β * S.sup' hS (g β) := fun β hβ ↦ by
    refine le_antisymm (Finset.sup'_le hS _ fun i hi ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' (g β) hi) hβ.le) ?_
    obtain ⟨i, hi, hmax⟩ := S.exists_mem_eq_sup' hS (g β)
    rw [hmax]; exact Finset.le_sup' (fun j ↦ β * g β j) hi
  have hlog : Tendsto (fun β ↦ (1 / β) *
      Real.log (∑ i ∈ S, Real.exp (β * g β i - β * S.sup' hS (g β)))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      refine mul_nonneg (by positivity) (Real.log_nonneg ?_)
      simpa [hsup_mul β hβ] using S.one_le_sum_exp_sub_sup' hS (fun i ↦ β * g β i)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
      refine mul_le_mul_of_nonneg_left (Real.log_le_log
        (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) hS) ?_) (by positivity)
      simpa [hsup_mul β hβ] using S.sum_exp_sub_sup'_le_card hS (fun i ↦ β * g β i)
  have hsum : Tendsto (fun β ↦ S.sup' hS (g β) +
      (1 / β) * Real.log (∑ i ∈ S, Real.exp (β * g β i - β * S.sup' hS (g β))))
      atTop (𝓝 (S.sup' hS e)) := by simpa using hsup.add hlog
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
  rw [Finset.log_sum_exp_eq_add_log_sum_exp_sub S hS (fun i ↦ β * g β i) (β * S.sup' hS (g β))]
  field_simp [hβ.ne']

private lemma tendsto_log_sum_exp_half_atTop {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (e : ι → ℝ) (g : ℝ → ι → ℝ) (hg : ∀ i ∈ S, Tendsto (fun β ↦ g β i) atTop (𝓝 (e i))) :
    Tendsto (fun β ↦ (1 / (2 * β)) *
      Real.log (∑ i ∈ S, Real.exp (2 * β * g β i))) atTop (𝓝 (S.sup' hS e)) := by
  have ht := (tendsto_log_sum_exp_atTop S hS e (fun β i ↦ g (β / 2) i) fun i hi ↦
    (hg i hi).comp (tendsto_id.atTop_div_const zero_lt_two)).comp
    (tendsto_id.const_mul_atTop zero_lt_two)
  refine ht.congr fun β ↦ ?_; dsimp [Function.comp_apply]
  rw [mul_div_cancel_left₀ _ two_ne_zero]

/-- Log-ratio polar decomposition `m(z) = √(m(0) m(1)) exp(log(m(0) / m(1)) / 2 * σ(z))`. -/
theorem msg_ratio_decomp {m : ZMod 2 → ℝ} (hm : ∀ z, 0 < m z) (z : ZMod 2) :
    m z = Real.sqrt (m 0 * m 1) * Real.exp (Real.log (m 0 / m 1) / 2 * spinOfBit z) := by
  have hsq : ∀ a b : ℝ, 0 < a → 0 < b →
      Real.sqrt (a * b) * Real.exp (Real.log (a / b) / 2) = a := fun a b ha hb ↦ by
    have hexp : Real.exp (Real.log (a / b) / 2) = Real.sqrt (a / b) :=
      ((Real.sqrt_eq_iff_mul_self_eq (div_pos ha hb).le (Real.exp_pos _).le).mpr
        (by rw [← Real.exp_add, add_halves, Real.exp_log (div_pos ha hb)])).symm
    rw [hexp, ← Real.sqrt_mul (mul_pos ha hb).le,
      show a * b * (a / b) = a * a by field_simp [hb.ne'], Real.sqrt_mul_self ha.le]
  rcases zmod2_cases z with rfl | rfl
  · rw [spinOfBit_zero, mul_one]; exact (hsq (m 0) (m 1) (hm 0) (hm 1)).symm
  · rw [spinOfBit_one, mul_neg, mul_one, ← neg_div, ← Real.log_inv, inv_div, mul_comm (m 0) (m 1)]
    exact (hsq (m 1) (m 0) (hm 1) (hm 0)).symm

private lemma tendsto_var_ratio_of_factors {ι : Type*} (S : Finset ι)
    (mHat : ℝ → ι → ZMod 2 → ℝ) (u : ι → ℝ) (s_i : ℝ)
    (hpos : ∀ᶠ β in atTop, ∀ b ∈ S, ∀ z, 0 < mHat β b z)
    (hlim : ∀ b ∈ S, Tendsto (fun β ↦ (1 / (2 * β)) * Real.log (mHat β b 0 / mHat β b 1))
      atTop (𝓝 (u b))) :
    Tendsto (fun β ↦ (1 / (2 * β)) * Real.log ((Real.exp (β * s_i * spinOfBit 0) *
        ∏ b ∈ S, mHat β b 0) / (Real.exp (β * s_i * spinOfBit 1) * ∏ b ∈ S, mHat β b 1)))
      atTop (𝓝 (s_i + ∑ b ∈ S, u b)) := by
  refine (tendsto_const_nhds.add (tendsto_finsetSum _ hlim)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hpos] with β hβ hposβ
  rw [spinOfBit_zero, spinOfBit_one, mul_one, mul_neg, mul_one, mul_div_mul_comm, ← Real.exp_sub,
    sub_neg_eq_add, Real.log_mul (Real.exp_pos _).ne' (div_pos (Finset.prod_pos fun b hb ↦
      hposβ b hb 0) (Finset.prod_pos fun b hb ↦ hposβ b hb 1)).ne', Real.log_exp,
    ← Finset.prod_div_distrib,
    Real.log_prod fun b hb ↦ (div_pos (hposβ b hb 0) (hposβ b hb 1)).ne', mul_add, Finset.mul_sum]
  rw [show (1 / (2 * β)) * (β * s_i + β * s_i) = s_i by field_simp [hβ.ne']; ring]

/-- Zero-temperature limit of the variable-to-factor BP step `bpVarStep`. -/
theorem tendsto_bpVarStep_log_ratio [DecidableEq F] (G : TannerGraph V F) (s : V → ℝ)
    (mHat : ℝ → BPFactorMsg V F) (u : F → V → ℝ) (i : V) (a : F)
    (hpos : ∀ᶠ β in atTop, ∀ b ∈ (G.checkNeighbors i).erase a, ∀ z, 0 < mHat β b i z)
    (hlim : ∀ b ∈ (G.checkNeighbors i).erase a,
      Tendsto (fun β ↦ (1 / (2 * β)) * Real.log (mHat β b i 0 / mHat β b i 1))
        atTop (𝓝 (u b i))) :
    Tendsto (fun β ↦ (1 / (2 * β)) *
      Real.log (bpVarStep G β s (mHat β) i a 0 / bpVarStep G β s (mHat β) i a 1))
      atTop (𝓝 (s i + ∑ b ∈ (G.checkNeighbors i).erase a, u b i)) := by
  refine (tendsto_var_ratio_of_factors ((G.checkNeighbors i).erase a)
    (fun β b z ↦ mHat β b i z) (fun b ↦ u b i) (s i) hpos hlim).congr' ?_
  filter_upwards [hpos] with β hposβ
  have hzv : 0 < zVar G β s (mHat β) i a := by
    rw [zVar_apply, zmod2_sum_univ, unnormBPVar_apply, unnormBPVar_apply]
    exact add_pos (mul_pos (Real.exp_pos _) (Finset.prod_pos fun b hb ↦ hposβ b hb 0))
      (mul_pos (Real.exp_pos _) (Finset.prod_pos fun b hb ↦ hposβ b hb 1))
  rw [bpVarStep_apply, bpVarStep_apply, div_div_div_cancel_right₀ hzv.ne',
    unnormBPVar_apply, unnormBPVar_apply]

/-- Zero-temperature limit of the single-site BP marginal `bpMarginal`. -/
theorem tendsto_bpMarginal_log_ratio (G : TannerGraph V F) (s : V → ℝ)
    (mHat : ℝ → BPFactorMsg V F) (u : F → V → ℝ) (i : V)
    (hpos : ∀ᶠ β in atTop, ∀ a ∈ G.checkNeighbors i, ∀ z, 0 < mHat β a i z)
    (hlim : ∀ a ∈ G.checkNeighbors i,
      Tendsto (fun β ↦ (1 / (2 * β)) * Real.log (mHat β a i 0 / mHat β a i 1))
        atTop (𝓝 (u a i))) :
    Tendsto (fun β ↦ (1 / (2 * β)) *
      Real.log (bpMarginal G β s (mHat β) i 0 / bpMarginal G β s (mHat β) i 1))
      atTop (𝓝 (maxSumBelief G s u i)) := by
  have ht := tendsto_var_ratio_of_factors (G.checkNeighbors i)
    (fun β a z ↦ mHat β a i z) (fun a ↦ u a i) (s i) hpos hlim
  rw [← maxSumBelief_apply G s u i] at ht
  refine ht.congr' ?_
  filter_upwards [hpos] with β hposβ
  have hzv : 0 < betheVarZ G β s (mHat β) i := by
    rw [betheVarZ_apply, zmod2_sum_univ, unnormBPMarginal_apply, unnormBPMarginal_apply]
    exact add_pos (mul_pos (Real.exp_pos _) (Finset.prod_pos fun a ha ↦ hposβ a ha 0))
      (mul_pos (Real.exp_pos _) (Finset.prod_pos fun a ha ↦ hposβ a ha 1))
  rw [bpMarginal_apply, bpMarginal_apply, div_div_div_cancel_right₀ hzv.ne',
    unnormBPMarginal_apply, unnormBPMarginal_apply]

/-- Set of binary assignments `y : s → ZMod 2` satisfying `x_i + ∑ j, y j = 0`. -/
def parityConfigs {ι : Type*} [DecidableEq ι] (s : Finset ι) (x_i : ZMod 2) :
    Finset (s → ZMod 2) :=
  Finset.univ.filter fun y : s → ZMod 2 ↦ x_i + ∑ j, y j = 0

/-- Definitional unfolding of `parityConfigs`. -/
theorem parityConfigs_def {ι : Type*} [DecidableEq ι] (s : Finset ι) (x_i : ZMod 2) :
    parityConfigs s x_i = Finset.univ.filter fun y : s → ZMod 2 ↦ x_i + ∑ j, y j = 0 := by rfl

/-- Membership characterization for `parityConfigs`. -/
@[simp, grind =] theorem mem_parityConfigs_iff {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (x_i : ZMod 2) (y : s → ZMod 2) : y ∈ parityConfigs s x_i ↔ x_i + ∑ j, y j = 0 := by
  dsimp only [parityConfigs]
  exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ y))

/-- Whenever `s` is nonempty, `parityConfigs s x_i` is nonempty. -/
theorem parityConfigs_nonempty {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (x_i : ZMod 2) : (parityConfigs s x_i).Nonempty := by
  obtain ⟨j₀, hj₀⟩ := hs
  refine ⟨fun j ↦ if j = ⟨j₀, hj₀⟩ then x_i else 0, (mem_parityConfigs_iff s x_i _).mpr ?_⟩
  rw [Finset.sum_eq_single ⟨j₀, hj₀⟩ (fun j _ hj ↦ by simp [hj]) (by simp)]
  simp only [↓reduceIte]; rcases zmod2_cases x_i with rfl | rfl <;> decide

/-- Exact formula for `sup'` over `parityConfigs s z` of `∑ j : s, h j.1 * spinOfBit (y j)`. -/
theorem sup'_parity_vals {ι : Type*} [DecidableEq ι] (s : Finset ι) (hne : s.Nonempty)
    (h : ι → ℝ) (z : ZMod 2) :
    (parityConfigs s z).sup' (parityConfigs_nonempty s hne z)
      (fun y ↦ ∑ j : s, h j.1 * spinOfBit (y j)) =
      (∑ j : s, |h j.1|) -
        (if (∏ j ∈ s, Real.sign (h j)) = -spinOfBit z then
          2 * (s.inf' hne fun j ↦ |h j|) else 0) := by
  classical
  let yStar : s → ZMod 2 := fun j ↦ if 0 ≤ h j.1 then 0 else 1
  have hyStar : ∀ j : s, h j.1 * spinOfBit (yStar j) = |h j.1| := fun j ↦ by
    dsimp [yStar]; split_ifs with h0
    · rw [spinOfBit_zero, mul_one, abs_of_nonneg h0]
    · rw [spinOfBit_one, mul_neg, mul_one, abs_of_neg (lt_of_not_ge h0)]
  have hval : ∀ y : s → ZMod 2, (∑ j : s, h j.1 * spinOfBit (y j)) =
      (∑ j : s, |h j.1|) -
        2 * ∑ j ∈ Finset.univ.filter (fun j : s ↦ y j ≠ yStar j), |h j.1| := fun y ↦ by
    have hpt : ∀ j : s, h j.1 * spinOfBit (y j) =
        |h j.1| - (if y j ≠ yStar j then 2 * |h j.1| else 0) := fun j ↦ by
      by_cases hy : y j = yStar j
      · rw [hy, ite_eq_right_iff.mpr (fun hne' ↦ absurd rfl hne'), hyStar j, sub_zero]
      · have hy1 : y j = yStar j + 1 := by
          rcases zmod2_cases (y j) with h1 | h1 <;> rcases zmod2_cases (yStar j) with h2 | h2 <;>
            simp_all [show (1 + 1 : ZMod 2) = 0 by decide]
        rw [ite_eq_left_iff.mpr (fun hne' ↦ absurd hy hne'), hy1, spinOfBit_add, spinOfBit_one,
          mul_neg_one, mul_neg, ← hyStar j]; ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      ← Finset.mul_sum]
  obtain ⟨j₀, hj₀_mem, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hne (fun j ↦ |h j|)
  let j₀s : s := ⟨j₀, hj₀_mem⟩
  let parStar : ZMod 2 := ∑ j : s, yStar j
  have hsup_eq : (parityConfigs s z).sup' (parityConfigs_nonempty s hne z)
      (fun y ↦ ∑ j : s, h j.1 * spinOfBit (y j)) =
      (∑ j : s, |h j.1|) - (if z + parStar = 0 then 0 else 2 * |h j₀s.1|) := by
    refine le_antisymm (Finset.sup'_le _ _ fun y hy ↦ ?_) ?_
    · rw [hval y]; by_cases hz : z + parStar = 0
      · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hz h'), sub_zero]
        have hnn : 0 ≤ ∑ j ∈ Finset.univ.filter (fun j : s ↦ y j ≠ yStar j), |h j.1| :=
          Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        linarith
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hz)]
        obtain ⟨k, hk⟩ := Function.ne_iff.mp fun heq : y = yStar ↦
          hz (by simpa [heq, parStar] using (mem_parityConfigs_iff s z y).mp hy)
        have hmin_le : |h j₀s.1| ≤
            ∑ j ∈ Finset.univ.filter (fun j : s ↦ y j ≠ yStar j), |h j.1| := by
          calc |h j₀s.1| = s.inf' hne fun j ↦ |h j| := hj₀_eq.symm
            _ ≤ |h k.1| := Finset.inf'_le (fun i ↦ |h i|) k.2
            _ ≤ ∑ j ∈ Finset.univ.filter (fun j : s ↦ y j ≠ yStar j), |h j.1| :=
              Finset.single_le_sum (f := fun j : s ↦ |h j.1|) (fun _ _ ↦ abs_nonneg _)
                (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
        linarith
    · by_cases hz : z + parStar = 0
      · refine le_trans ?_ (Finset.le_sup' _ ((mem_parityConfigs_iff s z yStar).mpr hz))
        rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hz h'), sub_zero, hval yStar]; simp
      · let yFlip : s → ZMod 2 := fun j ↦ if j = j₀s then yStar j + 1 else yStar j
        have hsum_flip : ∑ j : s, yFlip j = parStar + 1 := by
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j₀s), Finset.sum_congr rfl fun j hj ↦
            ite_eq_right_iff.mpr fun h' ↦ absurd h' (Finset.mem_erase.mp hj).1]
          dsimp [yFlip]; rw [ite_eq_left_iff.mpr (fun h' ↦ absurd rfl h')]
          calc (∑ j ∈ Finset.univ.erase j₀s, yStar j) + (yStar j₀s + 1)
              = (yStar j₀s + ∑ j ∈ Finset.univ.erase j₀s, yStar j) + 1 := by ring
            _ = parStar + 1 := by rw [Finset.add_sum_erase _ _ (Finset.mem_univ j₀s)]
        have hy_mem : yFlip ∈ parityConfigs s z := (mem_parityConfigs_iff s z yFlip).mpr (by
          have hz1 : z + parStar = 1 := (zmod2_cases _).resolve_left hz
          rw [hsum_flip]; calc z + (parStar + 1) = (z + parStar) + 1 := by ring
            _ = 1 + 1 := by rw [hz1]
            _ = 0 := by decide)
        refine le_trans ?_ (Finset.le_sup' _ hy_mem)
        rw [hval yFlip, ite_eq_right_iff.mpr (fun h' ↦ absurd h' hz)]
        have hfil : Finset.univ.filter (fun j : s ↦ yFlip j ≠ yStar j) = {j₀s} := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, yFlip]
          exact ⟨fun hne' ↦ by
            by_contra hj; exact hne' (ite_eq_right_iff.mpr fun h' ↦ absurd h' hj),
            by rintro rfl; simp [show (1 : ZMod 2) ≠ 0 by decide]⟩
        rw [hfil, Finset.sum_singleton]
  rw [hsup_eq, ← hj₀_eq]
  rcases em (∃ j : s, h j.1 = 0) with ⟨i₀, hi₀⟩ | hnz
  · have hinf0 : s.inf' hne (fun j ↦ |h j|) = 0 := le_antisymm
      (le_trans (Finset.inf'_le (fun j ↦ |h j|) i₀.2) (by simp [hi₀]))
      (Finset.le_inf' hne _ fun _ _ ↦ abs_nonneg _)
    rw [hinf0, Finset.prod_eq_zero i₀.2 (by simp [hi₀])]; split_ifs <;> simp
  · have hsign : ∀ j : s, Real.sign (h j.1) = spinOfBit (yStar j) := fun j ↦ by
      dsimp [yStar]; split_ifs with h0
      · exact (Real.sign_of_pos (lt_of_le_of_ne h0 (Ne.symm fun e ↦ hnz ⟨j, e⟩))).trans
          spinOfBit_zero.symm
      · exact (Real.sign_of_neg (lt_of_not_ge h0)).trans spinOfBit_one.symm
    have hprod : (∏ j ∈ s, Real.sign (h j)) = spinOfBit parStar := by
      rw [← Finset.prod_coe_sort s (fun j ↦ Real.sign (h j))]
      simp_rw [hsign, ← spinOfBit_sum]; rfl
    rw [hprod]
    rcases zmod2_cases z with rfl | rfl <;> rcases zmod2_cases parStar with hp | hp <;>
      simp [hp, show (1 + 1 : ZMod 2) = 0 by decide, show (1 : ℝ) ≠ -1 by norm_num,
        show (-1 : ℝ) ≠ 1 by norm_num]

/-- Exact formula for soft-penalty `sup'` over all binary assignments `s → ZMod 2`. -/
theorem sup'_soft_parity_vals {ι : Type*} [DecidableEq ι] (s : Finset ι) (hne : s.Nonempty)
    (h : ι → ℝ) (z : ZMod 2) {p : ℝ} (hp : 0 ≤ p) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun y : s → ZMod 2 ↦ (if z + ∑ j, y j = 0 then (0 : ℝ) else -p) +
        ∑ j : s, h j.1 * spinOfBit (y j)) =
      (∑ j : s, |h j.1|) -
        (if (∏ j ∈ s, Real.sign (h j)) = -spinOfBit z then
          min p (2 * (s.inf' hne fun j ↦ |h j|)) else 0) := by
  let f : (s → ZMod 2) → ℝ := fun y ↦ ∑ j : s, h j.1 * spinOfBit (y j)
  let g : (s → ZMod 2) → ℝ := fun y ↦ (if z + ∑ j, y j = 0 then (0 : ℝ) else -p) + f y
  let S0 := (parityConfigs s z).sup' (parityConfigs_nonempty s hne z) f
  let S1 := (parityConfigs s (z + 1)).sup' (parityConfigs_nonempty s hne (z + 1)) f
  have hmax : Finset.univ.sup' Finset.univ_nonempty g = max S0 (S1 - p) := by
    refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ ?_) (max_le ?_ ?_)
    · by_cases hy : z + ∑ j, y j = 0
      · simp only [g, hy, ↓reduceIte, zero_add]
        exact le_max_of_le_left (Finset.le_sup' f ((mem_parityConfigs_iff s z y).mpr hy))
      · simp only [g, hy, ↓reduceIte]
        have hy1 : z + 1 + ∑ j, y j = 0 := by
          have hz1 := (zmod2_cases _).resolve_left hy
          calc z + 1 + ∑ j, y j = (z + ∑ j, y j) + 1 := by ring
            _ = 1 + 1 := by rw [hz1]
            _ = 0 := by decide
        exact le_max_of_le_right
          (by linarith [Finset.le_sup' f ((mem_parityConfigs_iff s (z + 1) y).mpr hy1)])
    · refine Finset.sup'_le _ _ fun y hy ↦ ?_
      have hle := Finset.le_sup' g (Finset.mem_univ y)
      have hy0 := (mem_parityConfigs_iff s z y).mp hy
      simp only [g, hy0, ↓reduceIte, zero_add] at hle
      exact hle
    · rw [sub_le_iff_le_add]; refine Finset.sup'_le _ _ fun y hy ↦ ?_
      have hne_z : z + ∑ j, y j ≠ 0 := fun h0 ↦ by
        have hz1 := (mem_parityConfigs_iff s (z + 1) y).mp hy
        rw [add_right_comm, h0, zero_add] at hz1; exact one_ne_zero hz1
      have hle := Finset.le_sup' g (Finset.mem_univ y)
      simp only [g, hne_z, ↓reduceIte] at hle
      linarith
  rw [hmax]; simp only [S0, S1, f]
  rw [sup'_parity_vals s hne h z, sup'_parity_vals s hne h (z + 1), spinOfBit_add, spinOfBit_one,
    mul_neg_one, neg_neg]
  have hmin_nn : 0 ≤ s.inf' hne fun j ↦ |h j| := Finset.le_inf' hne _ fun _ _ ↦ abs_nonneg _
  rcases prod_sign_cases s h with hs | hs | hs <;> rcases zmod2_cases z with rfl | rfl <;>
    simp only [hs, spinOfBit_zero, spinOfBit_one, neg_neg, show (0 : ℝ) ≠ -1 by norm_num,
      show (0 : ℝ) ≠ 1 by norm_num, show (-1 : ℝ) ≠ 1 by norm_num, show (1 : ℝ) ≠ -1 by norm_num,
      ↓reduceIte, sub_zero] <;> rw [max_def] <;> (try rw [min_def]) <;>
    split_ifs <;> linarith

private lemma msg_prod_ratio_decomp {ι : Type*} (s : Finset ι) (m : ι → ZMod 2 → ℝ)
    (hm : ∀ j ∈ s, ∀ z, 0 < m j z) {β : ℝ} (hβ : β ≠ 0) (y : s → ZMod 2) :
    (∏ j : s, m j.1 (y j)) = (∏ j : s, Real.sqrt (m j.1 0 * m j.1 1)) *
      Real.exp (2 * β * ((∑ j : s, ((1 / (2 * β)) * Real.log (m j.1 0 / m j.1 1)) *
        spinOfBit (y j)) / 2)) := by
  have hpt : ∀ j : s, m j.1 (y j) = Real.sqrt (m j.1 0 * m j.1 1) *
      Real.exp (2 * β * (((1 / (2 * β)) * Real.log (m j.1 0 / m j.1 1)) *
        spinOfBit (y j) / 2)) := fun j ↦ by
    rw [msg_ratio_decomp (hm j.1 j.2)]; congr 2; field_simp [hβ]
  simp_rw [hpt, Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.mul_sum, ← Finset.sum_div]

private lemma sup'_div_two {α : Type*} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) :
    S.sup' hS (fun y ↦ f y / 2) = S.sup' hS f / 2 := by
  refine le_antisymm (Finset.sup'_le _ _ fun y hy ↦ div_le_div_of_nonneg_right
    (Finset.le_sup' f hy) (by norm_num)) ?_
  obtain ⟨y, hy, hmax⟩ := Finset.exists_mem_eq_sup' hS f
  rw [hmax]; exact Finset.le_sup' (fun y ↦ f y / 2) hy

/-- Zero-temperature limit of the hard-constraint factor-to-variable BP step `bpFactorStep`. -/
theorem tendsto_bpFactorStep_log_ratio [DecidableEq V] (G : TannerGraph V F)
    (m : ℝ → BPVarMsg V F) (h : V → F → ℝ) (a : F) (i : V)
    (hne : ((G.vnNeighbors a).erase i).Nonempty)
    (hpos : ∀ᶠ β in atTop, ∀ j ∈ (G.vnNeighbors a).erase i, ∀ z, 0 < m β j a z)
    (hlim : ∀ j ∈ (G.vnNeighbors a).erase i,
      Tendsto (fun β ↦ (1 / (2 * β)) * Real.log (m β j a 0 / m β j a 1))
        atTop (𝓝 (h j a))) :
    Tendsto (fun β ↦ (1 / (2 * β)) *
      Real.log (bpFactorStep G (m β) a i 0 / bpFactorStep G (m β) a i 1)) atTop
      (𝓝 ((∏ j ∈ (G.vnNeighbors a).erase i, Real.sign (h j a)) *
        ((G.vnNeighbors a).erase i).inf' hne fun j ↦ |h j a|)) := by
  let s := (G.vnNeighbors a).erase i
  let e : (s → ZMod 2) → ℝ := fun y ↦ (∑ j : s, h j.1 a * spinOfBit (y j)) / 2
  let g : ℝ → (s → ZMod 2) → ℝ := fun β y ↦
    (∑ j : s, ((1 / (2 * β)) * Real.log (m β j.1 a 0 / m β j.1 a 1)) * spinOfBit (y j)) / 2
  have hg : ∀ y, Tendsto (fun β ↦ g β y) atTop (𝓝 (e y)) := fun y ↦
    (tendsto_finsetSum _ fun j _ ↦ (hlim j.1 j.2).mul tendsto_const_nhds).div_const 2
  have ht0 := tendsto_log_sum_exp_half_atTop (parityConfigs s 0) (parityConfigs_nonempty s hne 0)
    e g fun y _ ↦ hg y
  have ht1 := tendsto_log_sum_exp_half_atTop (parityConfigs s 1) (parityConfigs_nonempty s hne 1)
    e g fun y _ ↦ hg y
  have hdiff : (parityConfigs s 0).sup' (parityConfigs_nonempty s hne 0) e -
      (parityConfigs s 1).sup' (parityConfigs_nonempty s hne 1) e =
      (∏ j ∈ s, Real.sign (h j a)) * s.inf' hne fun j ↦ |h j a| := by
    rw [sup'_div_two (parityConfigs s 0), sup'_div_two (parityConfigs s 1),
      sup'_parity_vals s hne (fun j ↦ h j a) 0, sup'_parity_vals s hne (fun j ↦ h j a) 1,
      spinOfBit_zero, spinOfBit_one]
    rcases prod_sign_cases s (fun j ↦ h j a) with hs | hs | hs <;>
      simp [hs, show (1 : ℝ) ≠ -1 by norm_num, show (-1 : ℝ) ≠ 1 by norm_num] <;> ring
  have hsub := ht0.sub ht1; rw [hdiff] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hpos] with β hβ hposβ
  let cβ : ℝ := ∏ j : s, Real.sqrt (m β j.1 a 0 * m β j.1 a 1)
  have hcβ_pos : 0 < cβ :=
    Finset.prod_pos fun j _ ↦ Real.sqrt_pos.mpr (mul_pos (hposβ j.1 j.2 0) (hposβ j.1 j.2 1))
  have hun : ∀ x_i : ZMod 2, unnormBPFactor G (m β) a i x_i =
      cβ * ∑ y ∈ parityConfigs s x_i, Real.exp (2 * β * g β y) := fun x_i ↦ by
    rw [unnormBPFactor_apply, Finset.mul_sum]
    have hfil : ∑ y : s → ZMod 2, (if x_i + ∑ j, y j = 0 then ∏ j : s, m β j.1 a (y j) else 0) =
        ∑ y ∈ parityConfigs s x_i, ∏ j : s, m β j.1 a (y j) := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_parityConfigs_iff]
    rw [hfil]; exact Finset.sum_congr rfl fun y _ ↦
      msg_prod_ratio_decomp s (fun j z ↦ m β j a z) hposβ hβ.ne' y
  have hs_pos : ∀ x_i, 0 < ∑ y ∈ parityConfigs s x_i, Real.exp (2 * β * g β y) := fun x_i ↦
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (parityConfigs_nonempty s hne x_i)
  have hzf : 0 < zFactor G (m β) a i := by
    rw [zFactor_apply, zmod2_sum_univ]
    exact add_pos (by rw [hun 0]; exact mul_pos hcβ_pos (hs_pos 0))
      (by rw [hun 1]; exact mul_pos hcβ_pos (hs_pos 1))
  rw [bpFactorStep_apply, bpFactorStep_apply, div_div_div_cancel_right₀ hzf.ne',
    hun 0, hun 1, mul_div_mul_left _ _ hcβ_pos.ne',
    Real.log_div (hs_pos 0).ne' (hs_pos 1).ne', mul_sub]

/-- Zero-temperature limit of the soft-`J` factor-to-variable BP step `softBPFactorStep`. -/
theorem tendsto_softBPFactorStep_log_ratio [DecidableEq V] (G : TannerGraph V F)
    {a : F} {i : V} (hia : G.adj i a) {J : ℝ} (hJ : 0 ≤ J)
    (m : ℝ → BPVarMsg V F) (h : V → F → ℝ)
    (hne : ((G.vnNeighbors a).erase i).Nonempty)
    (hpos : ∀ᶠ β in atTop, ∀ j ∈ (G.vnNeighbors a).erase i, ∀ z, 0 < m β j a z)
    (hlim : ∀ j ∈ (G.vnNeighbors a).erase i,
      Tendsto (fun β ↦ (1 / (2 * β)) * Real.log (m β j a 0 / m β j a 1))
        atTop (𝓝 (h j a))) :
    Tendsto (fun β ↦ (1 / (2 * β)) *
      Real.log (softBPFactorStep G β J (m β) a i 0 / softBPFactorStep G β J (m β) a i 1))
      atTop (𝓝 ((∏ j ∈ (G.vnNeighbors a).erase i, Real.sign (h j a)) *
        min (((G.vnNeighbors a).erase i).inf' hne fun j ↦ |h j a|) J)) := by
  let s := (G.vnNeighbors a).erase i
  let e : ZMod 2 → (s → ZMod 2) → ℝ := fun x_i y ↦
    ((if x_i + ∑ j, y j = 0 then (0 : ℝ) else -(2 * J)) +
      ∑ j : s, h j.1 a * spinOfBit (y j)) / 2
  let g : ZMod 2 → ℝ → (s → ZMod 2) → ℝ := fun x_i β y ↦
    ((if x_i + ∑ j, y j = 0 then (0 : ℝ) else -(2 * J)) +
      ∑ j : s, ((1 / (2 * β)) * Real.log (m β j.1 a 0 / m β j.1 a 1)) * spinOfBit (y j)) / 2
  have hg : ∀ x_i y, Tendsto (fun β ↦ g x_i β y) atTop (𝓝 (e x_i y)) := fun x_i y ↦
    (tendsto_const_nhds.add
      (tendsto_finsetSum _ fun j _ ↦ (hlim j.1 j.2).mul tendsto_const_nhds)).div_const 2
  have ht0 := tendsto_log_sum_exp_half_atTop Finset.univ Finset.univ_nonempty (e 0) (g 0)
    fun y _ ↦ hg 0 y
  have ht1 := tendsto_log_sum_exp_half_atTop Finset.univ Finset.univ_nonempty (e 1) (g 1)
    fun y _ ↦ hg 1 y
  have hdiff : Finset.univ.sup' Finset.univ_nonempty (e 0) -
      Finset.univ.sup' Finset.univ_nonempty (e 1) =
      (∏ j ∈ s, Real.sign (h j a)) * min (s.inf' hne fun j ↦ |h j a|) J := by
    rw [sup'_div_two Finset.univ, sup'_div_two Finset.univ,
      sup'_soft_parity_vals s hne (fun j ↦ h j a) 0 (p := 2 * J) (by linarith),
      sup'_soft_parity_vals s hne (fun j ↦ h j a) 1 (p := 2 * J) (by linarith),
      spinOfBit_zero, spinOfBit_one]
    have hmin_eq : min (2 * J) (2 * s.inf' hne fun j ↦ |h j a|) =
        2 * min (s.inf' hne fun j ↦ |h j a|) J := by
      rw [min_comm, ← mul_min_of_nonneg _ _ zero_le_two]
    rcases prod_sign_cases s (fun j ↦ h j a) with hs | hs | hs <;>
      simp [hs, hmin_eq, show (1 : ℝ) ≠ -1 by norm_num, show (-1 : ℝ) ≠ 1 by norm_num] <;> ring
  have hsub := ht0.sub ht1; rw [hdiff] at hsub
  refine hsub.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hpos] with β hβ hposβ
  let cβ : ℝ := ∏ j : s, Real.sqrt (m β j.1 a 0 * m β j.1 a 1)
  have hcβ_pos : 0 < cβ :=
    Finset.prod_pos fun j _ ↦ Real.sqrt_pos.mpr (mul_pos (hposβ j.1 j.2 0) (hposβ j.1 j.2 1))
  have hpi : i ∈ G.vnNeighbors a := (G.mem_vnNeighbors a i).mpr hia
  have hspin : ∀ (x_i : ZMod 2) (y : s → ZMod 2),
      ((∏ j : ↥(G.vnNeighbors a), spinOfBit
        (if hj : j.1 = i then x_i else y ⟨j.1, Finset.mem_erase.mpr ⟨hj, j.2⟩⟩)) - 1) =
      if x_i + ∑ j, y j = 0 then 0 else -2 := fun x_i y ↦ by
    rw [← spinOfBit_fintype_sum, vnNeighbors_erase_sum G hpi]
    simp only [↓reduceDIte]
    have hys : (∑ j : s, if hj : j.1 = i then x_i else
        y ⟨j.1, Finset.mem_erase.mpr ⟨hj, Finset.mem_of_mem_erase j.2⟩⟩) = ∑ j : s, y j :=
      Finset.sum_congr rfl fun j _ ↦ by simp [(Finset.mem_erase.mp j.2).1]
    rw [hys, spinOfBit_apply]; split_ifs <;> norm_num
  have hun : ∀ x_i : ZMod 2, unnormSoftBPFactor G β J (m β) a i x_i =
      cβ * ∑ y : s → ZMod 2, Real.exp (2 * β * g x_i β y) := fun x_i ↦ by
    rw [unnormSoftBPFactor_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [msg_prod_ratio_decomp s (fun j z ↦ m β j a z) hposβ hβ.ne' y, hspin, mul_left_comm,
      ← Real.exp_add]
    refine congrArg (cβ * Real.exp ·) ?_
    simp only [g]; split_ifs <;> ring
  have hs_pos : ∀ x_i, 0 < ∑ y : s → ZMod 2, Real.exp (2 * β * g x_i β y) := fun x_i ↦
    Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hzf : 0 < zSoftFactor G β J (m β) a i := by
    rw [zSoftFactor_apply, zmod2_sum_univ]
    exact add_pos (by rw [hun 0]; exact mul_pos hcβ_pos (hs_pos 0))
      (by rw [hun 1]; exact mul_pos hcβ_pos (hs_pos 1))
  rw [softBPFactorStep_apply, softBPFactorStep_apply, div_div_div_cancel_right₀ hzf.ne',
    hun 0, hun 1, mul_div_mul_left _ _ hcβ_pos.ne',
    Real.log_div (hs_pos 0).ne' (hs_pos 1).ne', mul_sub]

end MaxSumAndZeroT

/-! ### 2. Integrality and Soft-`J` Message Bounds -/

section IntegralityAndSoftBounds

variable {V F : Type*} [Fintype V] [Fintype F]

private lemma exists_int_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ S, ∃ k : ℤ, f i = k) : ∃ k : ℤ, ∑ i ∈ S, f i = k := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨ka, hka⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨ks, hks⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact ⟨ka + ks, by rw [Finset.sum_insert ha, hka, hks]; push_cast; ring⟩

private lemma exists_int_sign_mul_inf {ι : Type*} (S : Finset ι) (hne : S.Nonempty) {f : ι → ℝ}
    (hf : ∀ i ∈ S, ∃ k : ℤ, f i = k) :
    ∃ k : ℤ, (∏ i ∈ S, Real.sign (f i)) * S.inf' hne (fun i ↦ |f i|) = k := by
  obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_mem_eq_inf' hne fun i ↦ |f i|
  obtain ⟨kj, hkj⟩ := hf j₀ hj₀
  have hinf : ∃ m : ℤ, S.inf' hne (fun i ↦ |f i|) = m :=
    ⟨|kj|, by rw [hmin, hkj, ← Int.cast_abs]⟩
  obtain ⟨m, hm⟩ := hinf
  rcases prod_sign_cases S f with hsg | hsg | hsg
  · exact ⟨0, by rw [hsg, zero_mul, Int.cast_zero]⟩
  · exact ⟨m, by rw [hsg, one_mul, hm]⟩
  · exact ⟨-m, by rw [hsg, neg_one_mul, hm, Int.cast_neg]⟩

/-- On any finite acyclic Tanner graph with check degrees `≥ 2` and integer external fields `s`,
every edge message `(h, u)` of a hard-constraint Max-Sum fixed point is an integer. -/
theorem isMaxSumFixedPoint_int_of_isAcyclic [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (hA : (tannerBipartiteGraph G).IsAcyclic)
    (hdeg : ∀ a : F, 2 ≤ G.checkDegree a) {s : V → ℝ} (hs : ∀ i : V, ∃ k : ℤ, s i = k)
    {h : V → F → ℝ} {u : F → V → ℝ} (hfp : IsMaxSumFixedPoint G s h u) :
    (∀ i a, G.adj i a → ∃ k : ℤ, h i a = k) ∧ (∀ a i, G.adj i a → ∃ k : ℤ, u a i = k) := by
  refine acyclic_edge_prop G hA (P := fun i a ↦ ∃ k : ℤ, h i a = k)
    (Q := fun a i ↦ ∃ k : ℤ, u a i = k) (fun i a hia hall ↦ ?_) (fun a i hia hall ↦ ?_)
  · obtain ⟨ks, hks⟩ := hs i
    obtain ⟨ku, hku⟩ := exists_int_sum _ hall
    exact ⟨ks + ku, by rw [hfp.1 i a hia, hks, hku]; push_cast; ring⟩
  · have hne : ((G.vnNeighbors a).erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ((G.mem_vnNeighbors a i).mpr hia)]
      have hd := hdeg a; rw [G.checkDegree_def] at hd; omega
    rw [hfp.2 a i hia hne]; exact exists_int_sign_mul_inf _ hne hall

/-- Integrality of hard-constraint Max-Sum messages when external fields are binary spins
`s_i = (-1)^{y_i}`. -/
theorem isMaxSumFixedPoint_spinOfBit_int_of_isAcyclic [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (hA : (tannerBipartiteGraph G).IsAcyclic)
    (hdeg : ∀ a : F, 2 ≤ G.checkDegree a) (y : V → ZMod 2)
    {h : V → F → ℝ} {u : F → V → ℝ} (hfp : IsMaxSumFixedPoint G (fun i ↦ spinOfBit (y i)) h u) :
    (∀ i a, G.adj i a → ∃ k : ℤ, h i a = k) ∧ (∀ a i, G.adj i a → ∃ k : ℤ, u a i = k) :=
  isMaxSumFixedPoint_int_of_isAcyclic G hA hdeg
    (fun i ↦ by rcases zmod2_cases (y i) with hy | hy <;>
      [exact ⟨1, by simp [hy]⟩; exact ⟨-1, by simp [hy]⟩]) hfp

/-- Integrality of soft-`J` Max-Sum messages on any finite acyclic Tanner graph when `s` and `J`
take integer values. -/
theorem isSoftMSFixedPoint_int_of_isAcyclic [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (hA : (tannerBipartiteGraph G).IsAcyclic)
    {J : ℝ} (hJ : ∃ k : ℤ, J = k) {s : V → ℝ} (hs : ∀ i : V, ∃ k : ℤ, s i = k)
    {h : V → F → ℝ} {u : F → V → ℝ} (hfp : IsSoftMSFixedPoint G J s h u) :
    (∀ i a, G.adj i a → ∃ k : ℤ, h i a = k) ∧ (∀ a i, G.adj i a → ∃ k : ℤ, u a i = k) := by
  refine acyclic_edge_prop G hA (P := fun i a ↦ ∃ k : ℤ, h i a = k)
    (Q := fun a i ↦ ∃ k : ℤ, u a i = k) (fun i a hia hall ↦ ?_) (fun a i hia hall ↦ ?_)
  · obtain ⟨ks, hks⟩ := hs i
    obtain ⟨ku, hku⟩ := exists_int_sum _ hall
    exact ⟨ks + ku, by rw [hfp.1 i a hia, hks, hku]; push_cast; ring⟩
  · rw [hfp.2 a i hia]; split_ifs with hne
    · obtain ⟨j₀, hj₀, hmin⟩ := Finset.exists_mem_eq_inf' hne fun j ↦ |h j a|
      obtain ⟨kj, hkj⟩ := hall j₀ hj₀
      obtain ⟨kJ, hkJ⟩ := hJ
      have hminJ : ∃ m : ℤ, min (((G.vnNeighbors a).erase i).inf' hne fun j ↦ |h j a|) J = m := by
        rcases le_total |h j₀ a| J with hle | hle
        · exact ⟨|kj|, by rw [hmin, min_eq_left hle, hkj, ← Int.cast_abs]⟩
        · exact ⟨kJ, by rw [hmin, min_eq_right hle, hkJ]⟩
      obtain ⟨m, hm⟩ := hminJ
      rcases prod_sign_cases ((G.vnNeighbors a).erase i) (fun j ↦ h j a) with hsg | hsg | hsg
      · exact ⟨0, by rw [hsg, zero_mul, Int.cast_zero]⟩
      · exact ⟨m, by rw [hsg, one_mul, hm]⟩
      · exact ⟨-m, by rw [hsg, neg_one_mul, hm, Int.cast_neg]⟩
    · exact hJ

/-- In any soft-`J` Max-Sum fixed point with `0 ≤ J`, every factor-to-variable message satisfies
`|u_{a → i}| ≤ J`. -/
theorem softMS_factor_abs_le [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    {J : ℝ} (hJ : 0 ≤ J) {s : V → ℝ} {h : V → F → ℝ} {u : F → V → ℝ}
    (hfp : IsSoftMSFixedPoint G J s h u) {a : F} {i : V} (hia : G.adj i a) :
    |u a i| ≤ J := by
  rw [hfp.2 a i hia]; split_ifs with hne
  · rw [abs_mul]
    have hsg : |∏ j ∈ (G.vnNeighbors a).erase i, Real.sign (h j a)| ≤ 1 := by
      rcases prod_sign_cases ((G.vnNeighbors a).erase i) (fun j ↦ h j a) with hs | hs | hs <;>
        simp [hs]
    have hmin_nn : 0 ≤ min (((G.vnNeighbors a).erase i).inf' hne fun j ↦ |h j a|) J :=
      le_min (Finset.le_inf' hne _ fun _ _ ↦ abs_nonneg _) hJ
    calc |∏ j ∈ (G.vnNeighbors a).erase i, Real.sign (h j a)| *
          |min (((G.vnNeighbors a).erase i).inf' hne fun j ↦ |h j a|) J|
        ≤ 1 * |min (((G.vnNeighbors a).erase i).inf' hne fun j ↦ |h j a|) J| :=
          mul_le_mul_of_nonneg_right hsg (abs_nonneg _)
      _ = min (((G.vnNeighbors a).erase i).inf' hne fun j ↦ |h j a|) J := by
          rw [one_mul, abs_of_nonneg hmin_nn]
      _ ≤ J := min_le_right _ _
  · exact (abs_of_nonneg hJ).le

/-- Sharp soft-`J` variable-to-factor bound `|h_{i → a}| ≤ 1 + J * (d_{max} - 1)` when `0 ≤ J`,
`|s_v| ≤ 1`, `G.adj i a`, and `G.vnDegree i ≤ dMax`. -/
theorem softMS_var_abs_le [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    {J : ℝ} (hJ : 0 ≤ J) {s : V → ℝ} (hs : ∀ v, |s v| ≤ 1) {h : V → F → ℝ} {u : F → V → ℝ}
    (hfp : IsSoftMSFixedPoint G J s h u) {i : V} {a : F} (hia : G.adj i a)
    {dMax : ℕ} (hd : G.vnDegree i ≤ dMax) :
    |h i a| ≤ 1 + J * ((dMax : ℝ) - 1) := by
  have ha_mem : a ∈ G.checkNeighbors i := (G.mem_checkNeighbors i a).mpr hia
  have h1d : 1 ≤ dMax := le_trans (Finset.card_pos.mpr ⟨a, ha_mem⟩) (G.vnDegree_def i ▸ hd)
  have hcard : (((G.checkNeighbors i).erase a).card : ℝ) ≤ (dMax : ℝ) - 1 := by
    have hnat : ((G.checkNeighbors i).erase a).card ≤ dMax - 1 := by
      rw [Finset.card_erase_of_mem ha_mem, ← G.vnDegree_def i]; omega
    have hcast : ((dMax - 1 : ℕ) : ℝ) = (dMax : ℝ) - 1 := by
      rw [Nat.cast_sub h1d, Nat.cast_one]
    rw [← hcast]; exact_mod_cast hnat
  calc |h i a| = |s i + ∑ b ∈ (G.checkNeighbors i).erase a, u b i| := by rw [hfp.1 i a hia]
    _ ≤ |s i| + ∑ b ∈ (G.checkNeighbors i).erase a, |u b i| :=
        (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
    _ ≤ 1 + ∑ _b ∈ (G.checkNeighbors i).erase a, J :=
        add_le_add (hs i) (Finset.sum_le_sum fun b hb ↦ softMS_factor_abs_le G hJ hfp
          ((G.mem_checkNeighbors i b).mp (Finset.mem_erase.mp hb).2))
    _ = 1 + (((G.checkNeighbors i).erase a).card : ℝ) * J := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 + ((dMax : ℝ) - 1) * J := add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard hJ)
    _ = 1 + J * ((dMax : ℝ) - 1) := by ring

/-- Two-sided interval bound `-1 - J * (d_{max} - 1) ≤ h_{i → a} ≤ 1 + J * (d_{max} - 1)`. -/
theorem softMS_var_mem_Icc [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    {J : ℝ} (hJ : 0 ≤ J) {s : V → ℝ} (hs : ∀ v, |s v| ≤ 1) {h : V → F → ℝ} {u : F → V → ℝ}
    (hfp : IsSoftMSFixedPoint G J s h u) {i : V} {a : F} (hia : G.adj i a)
    {dMax : ℕ} (hd : G.vnDegree i ≤ dMax) :
    -1 - J * ((dMax : ℝ) - 1) ≤ h i a ∧ h i a ≤ 1 + J * ((dMax : ℝ) - 1) := by
  have hle := abs_le.mp (softMS_var_abs_le G hJ hs hfp hia hd)
  exact ⟨by linarith [hle.1], hle.2⟩

/-- Strict separation from the `1 + J * (d_{max} + 1)` upper bound by `2 * J` when `0 < J`. -/
theorem softMS_var_lt_paper_bound [DecidableEq V] [DecidableEq F] (G : TannerGraph V F)
    {J : ℝ} (hJ : 0 < J) {s : V → ℝ} (hs : ∀ v, |s v| ≤ 1) {h : V → F → ℝ} {u : F → V → ℝ}
    (hfp : IsSoftMSFixedPoint G J s h u) {i : V} {a : F} (hia : G.adj i a)
    {dMax : ℕ} (hd : G.vnDegree i ≤ dMax) :
    h i a < 1 + J * ((dMax : ℝ) + 1) := by
  linarith [(softMS_var_mem_Icc G hJ.le hs hfp hia hd).2]

/-- Witness showing sharpness of `1 + J * (d_{max} - 1)` on a 3-variable, 2-factor tree with
`d_{max} = 2`, `J = 1`, where `h_{1 → 0} = 2 = 1 + J * (d_{max} - 1) < 1 + J * (d_{max} + 1)`. -/
theorem exists_softMS_var_sharp_bound :
    ∃ (G : TannerGraph (Fin 3) (Fin 2)) (s : Fin 3 → ℝ) (h : Fin 3 → Fin 2 → ℝ)
      (u : Fin 2 → Fin 3 → ℝ), (∀ i, G.vnDegree i ≤ 2) ∧ (∀ i, |s i| ≤ 1) ∧ G.adj 1 0 ∧
        IsSoftMSFixedPoint G 1 s h u ∧
        h 1 0 = 1 + 1 * ((2 : ℝ) - 1) ∧ h 1 0 < 1 + 1 * ((2 : ℝ) + 1) := by
  let G : TannerGraph (Fin 3) (Fin 2) :=
    ⟨fun i a ↦ (a = 0 ∧ (i = 0 ∨ i = 1)) ∨ (a = 1 ∧ (i = 1 ∨ i = 2))⟩
  refine ⟨G, fun _ ↦ 1, fun i _ ↦ if i = 1 then 2 else 1, fun _ _ ↦ 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i
    · have hc : G.checkNeighbors 0 = {0} := by
        ext b; fin_cases b <;> simp [G, G.mem_checkNeighbors]
      simp [G.vnDegree_def, hc]
    · have hc : G.checkNeighbors 1 = {0, 1} := by
        ext b; fin_cases b <;> simp [G, G.mem_checkNeighbors]
      simp [G.vnDegree_def, hc]
    · have hc : G.checkNeighbors 2 = {1} := by
        ext b; fin_cases b <;> simp [G, G.mem_checkNeighbors]
      simp [G.vnDegree_def, hc]
  · intro i; norm_num
  · simp [G]
  · refine ⟨fun i a hia ↦ ?_, fun a i hia ↦ ?_⟩
    · fin_cases i <;> fin_cases a
      · have he : (G.checkNeighbors 0).erase 0 = ∅ := by
          ext b; fin_cases b <;> simp [G, G.mem_checkNeighbors]
        simp [he]
      · exact absurd hia (by simp [G])
      · have he : (G.checkNeighbors 1).erase 0 = {1} := by
          ext b; fin_cases b <;> simp [G, G.mem_checkNeighbors]
        simp [he]; norm_num
      · have he : (G.checkNeighbors 1).erase 1 = {0} := by
          ext b; fin_cases b <;> simp [G, G.mem_checkNeighbors]
        simp [he]; norm_num
      · exact absurd hia (by simp [G])
      · have he : (G.checkNeighbors 2).erase 1 = ∅ := by
          ext b; fin_cases b <;> simp [G, G.mem_checkNeighbors]
        simp [he]
    · fin_cases a <;> fin_cases i
      · have he : (G.vnNeighbors 0).erase 0 = {1} := by
          ext j; fin_cases j <;> simp [G, G.mem_vnNeighbors]
        split_ifs with hne
        · simp [he, Real.sign_of_pos]
        · exact absurd ⟨1, by simp [he]⟩ hne
      · have he : (G.vnNeighbors 0).erase 1 = {0} := by
          ext j; fin_cases j <;> simp [G, G.mem_vnNeighbors]
        split_ifs with hne
        · simp [he, Real.sign_of_pos]
        · exact absurd ⟨0, by simp [he]⟩ hne
      · exact absurd hia (by simp [G])
      · exact absurd hia (by simp [G])
      · have he : (G.vnNeighbors 1).erase 1 = {2} := by
          ext j; fin_cases j <;> simp [G, G.mem_vnNeighbors]
        split_ifs with hne
        · simp [he, Real.sign_of_pos]
        · exact absurd ⟨2, by simp [he]⟩ hne
      · have he : (G.vnNeighbors 1).erase 2 = {1} := by
          ext j; fin_cases j <;> simp [G, G.mem_vnNeighbors]
        split_ifs with hne
        · simp [he, Real.sign_of_pos]
        · exact absurd ⟨1, by simp [he]⟩ hne
  · simp; norm_num

end IntegralityAndSoftBounds

end Papers.arxiv_2207_00504
