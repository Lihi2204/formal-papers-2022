module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Braunstein, Louise Budzynski,
   Stefano Crotti, Federico Ricci-Tersenghi, "The closest vector problem and the
   zero-temperature p-spin landscape for lossy compression", arXiv:2207.00504 (v2),
   https://arxiv.org/abs/2207.00504, DOI: https://doi.org/10.1103/PhysRevE.106.054101. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.TannerGraph.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Basic
public import Papers.arxiv_2207_00504.BeliefPropagation
public import Papers.arxiv_2207_00504.MaxSumLimit
public import Papers.arxiv_2207_00504.Model

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-!
# Bethe Minimal Energy, `β → ∞` Limit, and Uniqueness on Acyclic Tanner Graphs

This module formalizes the hard-constraint and soft-`J` Bethe minimal energies `betheEnergy` and
`softBetheEnergy`, the `β → ∞` convergence of `betheFreeEnergy` and `softBetheFreeEnergy`, the
edge-factor Bethe energy collapse on Max-Sum fixed points, and uniqueness of Max-Sum fixed points
on acyclic Tanner graphs (`arXiv:2207.00504v2`, Section II.D, ) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See `BetheEnergyExactness` for tree
exactness (`E^{Bethe} = E^{min}`) and sign-errata counterexamples.

## Source correspondence

* `sections/definitions.tex:150-167` & `sections/cavity_method_equations.tex:264`: `heaviside`,
  `betheEnergyFactor`, `softBetheEnergyFactor`, `betheEnergyVar`, `betheEnergyEdge`, `betheEnergy`,
  `softBetheEnergy`, `xorsatMinEnergy`, `softMinEnergy`, `tendsto_betheFreeEnergy_atTop`,
  `tendsto_softBetheFreeEnergy_atTop`.

## Formalization Notes

* `sections/definitions.tex:154, 158, 166` write `+ ∑ E_{ia}` and `Θ(∏ h_{i→a})`, whereas
  the zero-temperature limit of `(96)` and `(264)` in `sections/cavity_method_equations.tex`
  require `- ∑ E_{ia}` and `Θ(-∏ h_{i→a})`.
-/

public section

namespace Papers.arxiv_2207_00504

open CodingTheory Finset Filter Topology

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by revert z; decide

private lemma spinOfBit_fintype_sum {α : Type*} [Fintype α] (x : α → ZMod 2) :
    spinOfBit (∑ i : α, x i) = ∏ i : α, spinOfBit (x i) := spinOfBit_sum Finset.univ x

/-! ### 1. Bethe Minimal Energy Definitions -/

section BetheEnergyDefs

variable {V F : Type*} [Fintype V] [Fintype F]

/-- Heaviside step function `Θ(r) = 1` for `0 < r` and `0` for `r ≤ 0`. -/
noncomputable def heaviside (r : ℝ) : ℝ := if 0 < r then 1 else 0
/-- Definitional unfolding of `heaviside`. -/
theorem heaviside_def : (heaviside : ℝ → ℝ) = fun r ↦ if 0 < r then 1 else 0 := by rfl
/-- Pointwise evaluation of `heaviside`. -/
@[simp, grind =] theorem heaviside_apply (r : ℝ) :
    heaviside r = if 0 < r then 1 else 0 := by rfl

/-- Repaired hard-constraint factor Bethe energy `E_a = 2 min|h_{i→a}| Θ(-∏ h_{i→a})`. -/
noncomputable def betheEnergyFactor (G : TannerGraph V F) (h : V → F → ℝ) (a : F) : ℝ :=
  if hne : (G.vnNeighbors a).Nonempty then
    2 * ((G.vnNeighbors a).inf' hne fun i ↦ |h i a|) * heaviside (-∏ i ∈ G.vnNeighbors a, h i a)
  else 0
/-- Definitional unfolding of `betheEnergyFactor`. -/
theorem betheEnergyFactor_def (G : TannerGraph V F) (h : V → F → ℝ) :
    betheEnergyFactor G h = fun a ↦ if hne : (G.vnNeighbors a).Nonempty then
      2 * ((G.vnNeighbors a).inf' hne fun i ↦ |h i a|) *
        heaviside (-∏ i ∈ G.vnNeighbors a, h i a)
    else 0 := by rfl
/-- Pointwise evaluation of `betheEnergyFactor`. -/
@[simp, grind =] theorem betheEnergyFactor_apply (G : TannerGraph V F) (h : V → F → ℝ) (a : F) :
    betheEnergyFactor G h a = if hne : (G.vnNeighbors a).Nonempty then
      2 * ((G.vnNeighbors a).inf' hne fun i ↦ |h i a|) *
        heaviside (-∏ i ∈ G.vnNeighbors a, h i a)
    else 0 := by rfl

/-- Repaired soft-`J` factor Bethe energy `E_a = 2 min(J, min|h_{i→a}|) Θ(-∏ h_{i→a})`. -/
noncomputable def softBetheEnergyFactor (G : TannerGraph V F) (J : ℝ) (h : V → F → ℝ)
    (a : F) : ℝ :=
  if hne : (G.vnNeighbors a).Nonempty then
    2 * min J ((G.vnNeighbors a).inf' hne fun i ↦ |h i a|) *
      heaviside (-∏ i ∈ G.vnNeighbors a, h i a)
  else 0
/-- Definitional unfolding of `softBetheEnergyFactor`. -/
theorem softBetheEnergyFactor_def (G : TannerGraph V F) (J : ℝ) (h : V → F → ℝ) :
    softBetheEnergyFactor G J h = fun a ↦ if hne : (G.vnNeighbors a).Nonempty then
      2 * min J ((G.vnNeighbors a).inf' hne fun i ↦ |h i a|) *
        heaviside (-∏ i ∈ G.vnNeighbors a, h i a)
    else 0 := by rfl
/-- Pointwise evaluation of `softBetheEnergyFactor`. -/
@[simp, grind =] theorem softBetheEnergyFactor_apply (G : TannerGraph V F) (J : ℝ)
    (h : V → F → ℝ) (a : F) : softBetheEnergyFactor G J h a =
      if hne : (G.vnNeighbors a).Nonempty then
        2 * min J ((G.vnNeighbors a).inf' hne fun i ↦ |h i a|) *
          heaviside (-∏ i ∈ G.vnNeighbors a, h i a)
      else 0 := by rfl

/-- Variable-node Bethe energy contribution `E_i = -|s_i + ∑_{a ∈ ∂i} u_{a→i}| + ∑ |u_{a→i}|`. -/
def betheEnergyVar (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ) (i : V) : ℝ :=
  -|s i + ∑ a ∈ G.checkNeighbors i, u a i| + ∑ a ∈ G.checkNeighbors i, |u a i|
/-- Definitional unfolding of `betheEnergyVar`. -/
theorem betheEnergyVar_def (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ) :
    betheEnergyVar G s u = fun i ↦ -|s i + ∑ a ∈ G.checkNeighbors i, u a i| +
      ∑ a ∈ G.checkNeighbors i, |u a i| := by rfl
/-- Pointwise evaluation of `betheEnergyVar`. -/
@[simp, grind =] theorem betheEnergyVar_apply (G : TannerGraph V F) (s : V → ℝ) (u : F → V → ℝ)
    (i : V) : betheEnergyVar G s u i = -|s i + ∑ a ∈ G.checkNeighbors i, u a i| +
      ∑ a ∈ G.checkNeighbors i, |u a i| := by rfl

omit [Fintype V] [Fintype F] in
/-- Edge Bethe energy contribution `E_{ia} = -|u_{a→i} + h_{i→a}| + |u_{a→i}| + |h_{i→a}|`. -/
def betheEnergyEdge (h : V → F → ℝ) (u : F → V → ℝ) (i : V) (a : F) : ℝ :=
  -|u a i + h i a| + |u a i| + |h i a|
omit [Fintype V] [Fintype F] in
/-- Definitional unfolding of `betheEnergyEdge`. -/
theorem betheEnergyEdge_def (h : V → F → ℝ) (u : F → V → ℝ) :
    betheEnergyEdge h u = fun i a ↦ -|u a i + h i a| + |u a i| + |h i a| := by rfl
omit [Fintype V] [Fintype F] in
/-- Pointwise evaluation of `betheEnergyEdge`. -/
@[simp, grind =] theorem betheEnergyEdge_apply (h : V → F → ℝ) (u : F → V → ℝ) (i : V)
    (a : F) : betheEnergyEdge h u i a = -|u a i + h i a| + |u a i| + |h i a| := by rfl

/-- Repaired hard-constraint Bethe minimal energy `E^{Bethe} = ∑ E_a + ∑ E_i - ∑ E_{ia}`. -/
noncomputable def betheEnergy (G : TannerGraph V F) (s : V → ℝ) (h : V → F → ℝ)
    (u : F → V → ℝ) : ℝ :=
  ∑ a : F, betheEnergyFactor G h a + ∑ i : V, betheEnergyVar G s u i -
    ∑ e ∈ G.edgeFinset, betheEnergyEdge h u e.1 e.2
/-- Definitional unfolding of `betheEnergy`. -/
theorem betheEnergy_def (G : TannerGraph V F) (s : V → ℝ) (h : V → F → ℝ) (u : F → V → ℝ) :
    betheEnergy G s h u = ∑ a : F, betheEnergyFactor G h a + ∑ i : V, betheEnergyVar G s u i -
      ∑ e ∈ G.edgeFinset, betheEnergyEdge h u e.1 e.2 := by rfl
/-- Pointwise evaluation of `betheEnergy`. -/
@[simp, grind =] theorem betheEnergy_apply (G : TannerGraph V F) (s : V → ℝ) (h : V → F → ℝ)
    (u : F → V → ℝ) : betheEnergy G s h u = ∑ a : F, betheEnergyFactor G h a +
      ∑ i : V, betheEnergyVar G s u i - ∑ e ∈ G.edgeFinset, betheEnergyEdge h u e.1 e.2 := by rfl

/-- Repaired soft-`J` Bethe minimal energy `E_J^{Bethe} = ∑ E_a^J + ∑ E_i - ∑ E_{ia}`. -/
noncomputable def softBetheEnergy (G : TannerGraph V F) (J : ℝ) (s : V → ℝ) (h : V → F → ℝ)
    (u : F → V → ℝ) : ℝ :=
  ∑ a : F, softBetheEnergyFactor G J h a + ∑ i : V, betheEnergyVar G s u i -
    ∑ e ∈ G.edgeFinset, betheEnergyEdge h u e.1 e.2
/-- Definitional unfolding of `softBetheEnergy`. -/
theorem softBetheEnergy_def (G : TannerGraph V F) (J : ℝ) (s : V → ℝ) (h : V → F → ℝ)
    (u : F → V → ℝ) : softBetheEnergy G J s h u = ∑ a : F, softBetheEnergyFactor G J h a +
      ∑ i : V, betheEnergyVar G s u i - ∑ e ∈ G.edgeFinset, betheEnergyEdge h u e.1 e.2 := by rfl
/-- Pointwise evaluation of `softBetheEnergy`. -/
@[simp, grind =] theorem softBetheEnergy_apply (G : TannerGraph V F) (J : ℝ) (s : V → ℝ)
    (h : V → F → ℝ) (u : F → V → ℝ) : softBetheEnergy G J s h u =
      ∑ a : F, softBetheEnergyFactor G J h a + ∑ i : V, betheEnergyVar G s u i -
        ∑ e ∈ G.edgeFinset, betheEnergyEdge h u e.1 e.2 := by rfl

/-- Minimum hard-constraint XORSAT energy `min_{x ∈ C} xorsatEnergy s x`. -/
noncomputable def xorsatMinEnergy [DecidableEq V] (G : TannerGraph V F) (s : V → ℝ) : ℝ :=
  by classical
     exact (Finset.univ.filter fun x : V → ZMod 2 ↦ x ∈ G.toBinaryMatrix.checkedBy).inf'
       ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, G.toBinaryMatrix.checkedBy.zero_mem⟩⟩
       (xorsatEnergy s)
/-- Definitional unfolding of `xorsatMinEnergy` with explicit codeword decidability. -/
theorem xorsatMinEnergy_def [DecidableEq V] (G : TannerGraph V F) (s : V → ℝ)
    [DecidablePred (· ∈ G.toBinaryMatrix.checkedBy)] :
    xorsatMinEnergy G s = (Finset.univ.filter fun x : V → ZMod 2 ↦
      x ∈ G.toBinaryMatrix.checkedBy).inf' ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0,
        G.toBinaryMatrix.checkedBy.zero_mem⟩⟩ (xorsatEnergy s) := by
  dsimp only [xorsatMinEnergy]
  exact congrArg (fun d : DecidablePred (· ∈ G.toBinaryMatrix.checkedBy) ↦
    (@Finset.filter _ _ d Finset.univ).inf' ⟨0, (@Finset.mem_filter _ _ d _ _).mpr
      ⟨Finset.mem_univ 0, G.toBinaryMatrix.checkedBy.zero_mem⟩⟩ (xorsatEnergy s))
    (Subsingleton.elim _ _)

/-- Minimum soft-`J` XORSAT energy `min_{x} softEnergy G J s x`. -/
noncomputable def softMinEnergy [DecidableEq V] (G : TannerGraph V F) (J : ℝ) (s : V → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (softEnergy G J s)
/-- Definitional unfolding of `softMinEnergy`. -/
theorem softMinEnergy_def [DecidableEq V] (G : TannerGraph V F) (J : ℝ) (s : V → ℝ) :
    softMinEnergy G J s = Finset.univ.inf' Finset.univ_nonempty (softEnergy G J s) := by rfl
/-- Pointwise evaluation of `softMinEnergy`. -/
@[simp, grind =] theorem softMinEnergy_apply [DecidableEq V] (G : TannerGraph V F) (J : ℝ)
    (s : V → ℝ) :
    softMinEnergy G J s = Finset.univ.inf' Finset.univ_nonempty (softEnergy G J s) := by rfl

end BetheEnergyDefs

/-! ### 2. `β → ∞` Limit of Bethe Free Energy, Edge Collapse, and Acyclic Uniqueness -/

section BetheEnergyLimits

variable {V F : Type*} [Fintype V] [Fintype F]

private lemma inf'_abs_eq_zero_of_prod_sign_eq_zero {ι : Type*} (S : Finset ι) (hne : S.Nonempty)
    {f : ι → ℝ} (hz : (∏ i ∈ S, Real.sign (f i)) = 0) : S.inf' hne (fun i ↦ |f i|) = 0 := by
  obtain ⟨j, hj, hs⟩ := Finset.prod_eq_zero_iff.mp hz
  exact le_antisymm (le_trans (Finset.inf'_le (fun i ↦ |f i|) hj)
    (by simp [Real.sign_eq_zero_iff.mp hs])) (Finset.le_inf' hne _ fun _ _ ↦ abs_nonneg _)

private lemma two_mul_min_heaviside_neg_prod {ι : Type*} (S : Finset ι) (h : ι → ℝ) {M : ℝ}
    (hzero : (∏ i ∈ S, Real.sign (h i)) = 0 → M = 0) :
    (if (∏ i ∈ S, Real.sign (h i)) = -1 then 2 * M else 0) =
      2 * M * heaviside (-∏ i ∈ S, h i) := by
  rw [← real_sign_prod]; rcases lt_trichotomy (∏ i ∈ S, h i) 0 with hlt | heq | hgt
  · simp [Real.sign_of_neg hlt, neg_pos.mpr hlt]
  · simp [heq, hzero (by rw [← real_sign_prod, heq, Real.sign_zero])]
  · simp [Real.sign_of_pos hgt, not_lt.mpr (neg_nonpos.mpr hgt.le)]; norm_num

private lemma sup'_zmod2_spin_eq_abs (c : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun z : ZMod 2 ↦ c * spinOfBit z) = |c| := by
  refine le_antisymm (Finset.sup'_le _ _ fun z _ ↦ by
    rcases zmod2_cases z with rfl | rfl <;> [simp [le_abs_self]; simp [neg_le_abs]]) ?_
  rcases le_total 0 c with h | h
  · exact le_trans (by simp [abs_of_nonneg h]) (Finset.le_sup' _ (Finset.mem_univ 0))
  · exact le_trans (by simp [abs_of_nonpos h]) (Finset.le_sup' _ (Finset.mem_univ 1))

private lemma vnNeighbors_msg_prod_decomp (G : TannerGraph V F) (m : ℝ → BPVarMsg V F) {β : ℝ}
    (hβ : 0 < β) (a : F) (hm : ∀ i a, G.adj i a → ∀ z, 0 < m β i a z)
    (y : ↥(G.vnNeighbors a) → ZMod 2) : (∏ j : ↥(G.vnNeighbors a), m β j.1 a (y j)) =
      (∏ i ∈ G.vnNeighbors a, Real.sqrt (m β i a 0 * m β i a 1)) * Real.exp (β *
        ∑ j : ↥(G.vnNeighbors a), (1 / (2 * β) * Real.log (m β j.1 a 0 / m β j.1 a 1)) *
          spinOfBit (y j)) := by
  rw [← Finset.prod_coe_sort (G.vnNeighbors a) (fun i ↦ Real.sqrt (m β i a 0 * m β i a 1)),
    Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [msg_ratio_decomp (hm j.1 a ((G.mem_vnNeighbors a j.1).mp j.2)) (y j)]
  congr 2; field_simp [hβ.ne']

private lemma tendsto_betheFreeEnergy_template (G : TannerGraph V F) (s : V → ℝ)
    (m : ℝ → BPVarMsg V F) (mHat : ℝ → BPFactorMsg V F) (h : V → F → ℝ) (u : F → V → ℝ)
    (facZ facRatio : ℝ → F → ℝ) (facLim facTerm : F → ℝ)
    (hfac_eq : ∀ a : F, facLim a = (∑ i ∈ G.vnNeighbors a, |h i a|) - facTerm a)
    (hpos_m : ∀ᶠ β in atTop, ∀ i a, G.adj i a → ∀ z, 0 < m β i a z)
    (hpos_mHat : ∀ᶠ β in atTop, ∀ a i, G.adj i a → ∀ z, 0 < mHat β a i z)
    (hlim_m : ∀ i a, G.adj i a →
      Tendsto (fun β ↦ (1 / (2 * β)) * Real.log (m β i a 0 / m β i a 1)) atTop (𝓝 (h i a)))
    (hlim_mHat : ∀ a i, G.adj i a →
      Tendsto (fun β ↦ (1 / (2 * β)) * Real.log (mHat β a i 0 / mHat β a i 1)) atTop (𝓝 (u a i)))
    (hfac_decomp : ∀ᶠ β in atTop, ∀ a : F,
      facZ β a = (∏ i ∈ G.vnNeighbors a, Real.sqrt (m β i a 0 * m β i a 1)) * facRatio β a ∧
        0 < facRatio β a)
    (hfac_lim : ∀ a : F,
      Tendsto (fun β ↦ (1 / β) * Real.log (facRatio β a)) atTop (𝓝 (facLim a))) :
    Tendsto (fun β ↦ ∑ e ∈ G.edgeFinset, (1 / β) * Real.log (betheEdgeZ (m β) (mHat β) e.1 e.2) -
        ∑ a : F, (1 / β) * Real.log (facZ β a) -
        ∑ i : V, (1 / β) * Real.log (betheVarZ G β s (mHat β) i))
      atTop (𝓝 (∑ a : F, facTerm a + ∑ i : V, betheEnergyVar G s u i -
        ∑ e ∈ G.edgeFinset, betheEnergyEdge h u e.1 e.2)) := by
  let hβ : ℝ → V → F → ℝ := fun β i a ↦ (1 / (2 * β)) * Real.log (m β i a 0 / m β i a 1)
  let uβ : ℝ → F → V → ℝ := fun β a i ↦ (1 / (2 * β)) * Real.log (mHat β a i 0 / mHat β a i 1)
  have hlim_eq : (∑ e ∈ G.edgeFinset, |h e.1 e.2 + u e.2 e.1|) - ∑ a : F, facLim a -
      ∑ i : V, |s i + ∑ a ∈ G.checkNeighbors i, u a i| = ∑ a : F, facTerm a +
      ∑ i : V, betheEnergyVar G s u i - ∑ e ∈ G.edgeFinset, betheEnergyEdge h u e.1 e.2 := by
    simp_rw [hfac_eq, betheEnergyVar_apply, betheEnergyEdge_apply, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, sum_vnNeighbors_eq_edgeFinset,
      sum_checkNeighbors_eq_edgeFinset, add_comm (h _ _)]; ring
  have hedge : Tendsto (fun β ↦ ∑ e ∈ G.edgeFinset, (1 / β) * Real.log (∑ z : ZMod 2,
      Real.exp (β * ((hβ β e.1 e.2 + uβ β e.2 e.1) * spinOfBit z))))
      atTop (𝓝 (∑ e ∈ G.edgeFinset, |h e.1 e.2 + u e.2 e.1|)) :=
    tendsto_finsetSum _ fun e he ↦ by
      rw [← sup'_zmod2_spin_eq_abs (h e.1 e.2 + u e.2 e.1)]
      exact tendsto_log_sum_exp_atTop Finset.univ Finset.univ_nonempty _ _ fun z _ ↦
        ((hlim_m e.1 e.2 ((G.mem_edgeFinset e).mp he)).add
          (hlim_mHat e.2 e.1 ((G.mem_edgeFinset e).mp he))).mul tendsto_const_nhds
  have hvar : Tendsto (fun β ↦ ∑ i : V, (1 / β) * Real.log (∑ z : ZMod 2,
      Real.exp (β * ((s i + ∑ a ∈ G.checkNeighbors i, uβ β a i) * spinOfBit z))))
      atTop (𝓝 (∑ i : V, |s i + ∑ a ∈ G.checkNeighbors i, u a i|)) :=
    tendsto_finsetSum _ fun i _ ↦ by
      rw [← sup'_zmod2_spin_eq_abs (s i + ∑ a ∈ G.checkNeighbors i, u a i)]
      exact tendsto_log_sum_exp_atTop Finset.univ Finset.univ_nonempty _ _ fun z _ ↦
        (tendsto_const_nhds.add (tendsto_finsetSum _ fun a ha ↦
          hlim_mHat a i ((G.mem_checkNeighbors i a).mp ha))).mul tendsto_const_nhds
  rw [← hlim_eq]
  refine ((hedge.sub (tendsto_finsetSum _ fun a _ ↦ hfac_lim a)).sub hvar).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), hpos_m, hpos_mHat, hfac_decomp]
    with β hβ_pos hm hmH hfd
  let pm : V → F → ℝ := fun i a ↦ Real.sqrt (m β i a 0 * m β i a 1)
  let pu : F → V → ℝ := fun a i ↦ Real.sqrt (mHat β a i 0 * mHat β a i 1)
  have hpm : ∀ {i a}, G.adj i a → 0 < pm i a := fun hia ↦
    Real.sqrt_pos.mpr (mul_pos (hm _ _ hia 0) (hm _ _ hia 1))
  have hpu : ∀ {a i}, G.adj i a → 0 < pu a i := fun hia ↦
    Real.sqrt_pos.mpr (mul_pos (hmH _ _ hia 0) (hmH _ _ hia 1))
  have hm_eq : ∀ {i a}, G.adj i a → ∀ z,
      m β i a z = pm i a * Real.exp (β * (hβ β i a * spinOfBit z)) := fun hia z ↦ by
    rw [msg_ratio_decomp (hm _ _ hia) z]; congr 2; dsimp [hβ]; field_simp [hβ_pos.ne']
  have hu_eq : ∀ {a i}, G.adj i a → ∀ z,
      mHat β a i z = pu a i * Real.exp (β * (uβ β a i * spinOfBit z)) := fun hia z ↦ by
    rw [msg_ratio_decomp (hmH _ _ hia) z]; congr 2; dsimp [uβ]; field_simp [hβ_pos.ne']
  have he_log : ∀ e ∈ G.edgeFinset, (1 / β) * Real.log (betheEdgeZ (m β) (mHat β) e.1 e.2) =
      (1 / β) * Real.log (pm e.1 e.2) + (1 / β) * Real.log (pu e.2 e.1) + (1 / β) * Real.log
        (∑ z : ZMod 2, Real.exp (β * ((hβ β e.1 e.2 + uβ β e.2 e.1) * spinOfBit z))) :=
    fun e he ↦ by
      have hia := (G.mem_edgeFinset e).mp he
      have hs : betheEdgeZ (m β) (mHat β) e.1 e.2 = pm e.1 e.2 * pu e.2 e.1 *
          ∑ z : ZMod 2, Real.exp (β * ((hβ β e.1 e.2 + uβ β e.2 e.1) * spinOfBit z)) := by
        rw [betheEdgeZ_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [hm_eq hia z, hu_eq hia z, mul_mul_mul_comm, ← Real.exp_add]
        exact congrArg (pm e.1 e.2 * pu e.2 e.1 * Real.exp ·) (by ring)
      have hp := Finset.sum_pos (s := Finset.univ)
        (fun z _ ↦ Real.exp_pos (β * ((hβ β e.1 e.2 + uβ β e.2 e.1) * spinOfBit z)))
        Finset.univ_nonempty
      rw [hs, Real.log_mul (mul_pos (hpm hia) (hpu hia)).ne' hp.ne',
        Real.log_mul (hpm hia).ne' (hpu hia).ne']; ring
  have hf_log : ∀ a : F, (1 / β) * Real.log (facZ β a) =
      (∑ i ∈ G.vnNeighbors a, (1 / β) * Real.log (pm i a)) +
        (1 / β) * Real.log (facRatio β a) := fun a ↦ by
    have hpp := Finset.prod_pos (s := G.vnNeighbors a)
      fun i hi ↦ hpm ((G.mem_vnNeighbors a i).mp hi)
    rw [(hfd a).1, Real.log_mul hpp.ne' (hfd a).2.ne',
      Real.log_prod fun i hi ↦ (hpm ((G.mem_vnNeighbors a i).mp hi)).ne', mul_add, Finset.mul_sum]
  have hv_log : ∀ i : V, (1 / β) * Real.log (betheVarZ G β s (mHat β) i) =
      (∑ a ∈ G.checkNeighbors i, (1 / β) * Real.log (pu a i)) + (1 / β) * Real.log
        (∑ z : ZMod 2, Real.exp (β * ((s i + ∑ a ∈ G.checkNeighbors i, uβ β a i) *
          spinOfBit z))) := fun i ↦ by
    have hpp := Finset.prod_pos (s := G.checkNeighbors i)
      fun a ha ↦ hpu ((G.mem_checkNeighbors i a).mp ha)
    have hs : betheVarZ G β s (mHat β) i = (∏ a ∈ G.checkNeighbors i, pu a i) * ∑ z : ZMod 2,
        Real.exp (β * ((s i + ∑ a ∈ G.checkNeighbors i, uβ β a i) * spinOfBit z)) := by
      rw [betheVarZ_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [unnormBPMarginal_apply,
        Finset.prod_congr rfl fun a ha ↦ hu_eq ((G.mem_checkNeighbors i a).mp ha) z,
        Finset.prod_mul_distrib, mul_left_comm, ← Real.exp_sum, ← Real.exp_add]
      refine congrArg ((∏ a ∈ G.checkNeighbors i, pu a i) * Real.exp ·) ?_
      simp_rw [← mul_assoc]; rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    have hp := Finset.sum_pos (s := Finset.univ)
      (fun z _ ↦ Real.exp_pos (β * ((s i + ∑ a ∈ G.checkNeighbors i, uβ β a i) * spinOfBit z)))
      Finset.univ_nonempty
    rw [hs, Real.log_mul hpp.ne' hp.ne',
      Real.log_prod fun a ha ↦ (hpu ((G.mem_checkNeighbors i a).mp ha)).ne', mul_add,
      Finset.mul_sum, add_comm]
  rw [Finset.sum_congr rfl he_log, Finset.sum_congr rfl fun a _ ↦ hf_log a,
    Finset.sum_congr rfl fun i _ ↦ hv_log i]
  simp_rw [Finset.sum_add_distrib, sum_vnNeighbors_eq_edgeFinset, sum_checkNeighbors_eq_edgeFinset]
  ring

/-- Zero-temperature limit of the hard-constraint Bethe free energy to `betheEnergy`. -/
theorem tendsto_betheFreeEnergy_atTop [DecidableEq V] (G : TannerGraph V F) (s : V → ℝ)
    (m : ℝ → BPVarMsg V F) (mHat : ℝ → BPFactorMsg V F) (h : V → F → ℝ) (u : F → V → ℝ)
    (hpos_m : ∀ᶠ β in atTop, ∀ i a, G.adj i a → ∀ z, 0 < m β i a z)
    (hpos_mHat : ∀ᶠ β in atTop, ∀ a i, G.adj i a → ∀ z, 0 < mHat β a i z)
    (hlim_m : ∀ i a, G.adj i a →
      Tendsto (fun β ↦ (1 / (2 * β)) * Real.log (m β i a 0 / m β i a 1)) atTop (𝓝 (h i a)))
    (hlim_mHat : ∀ a i, G.adj i a → Tendsto
      (fun β ↦ (1 / (2 * β)) * Real.log (mHat β a i 0 / mHat β a i 1)) atTop (𝓝 (u a i))) :
    Tendsto (fun β ↦ betheFreeEnergy G β s (m β) (mHat β)) atTop (𝓝 (betheEnergy G s h u)) := by
  classical
  let hβ : ℝ → V → F → ℝ := fun β i a ↦ (1 / (2 * β)) * Real.log (m β i a 0 / m β i a 1)
  let facRatio : ℝ → F → ℝ := fun β a ↦ if hne : (G.vnNeighbors a).Nonempty then
    ∑ y ∈ parityConfigs (G.vnNeighbors a) 0, Real.exp (β * ∑ j : ↥(G.vnNeighbors a),
      hβ β j.1 a * spinOfBit (y j)) else 1
  let facLim : F → ℝ := fun a ↦ if hne : (G.vnNeighbors a).Nonempty then
    (parityConfigs (G.vnNeighbors a) 0).sup' (parityConfigs_nonempty _ hne 0)
      (fun y ↦ ∑ j : ↥(G.vnNeighbors a), h j.1 a * spinOfBit (y j)) else 0
  simp_rw [betheFreeEnergy_apply, betheEnergy_apply]
  refine tendsto_betheFreeEnergy_template G s m mHat h u (fun β a ↦ betheFactorZ G (m β) a)
    facRatio facLim (betheEnergyFactor G h) (fun a ↦ ?_) hpos_m hpos_mHat hlim_m hlim_mHat ?_ ?_
  · by_cases hne : (G.vnNeighbors a).Nonempty
    · simp only [facLim, betheEnergyFactor_apply, hne, ↓reduceDIte]
      rw [sup'_parity_vals (G.vnNeighbors a) hne (fun i ↦ h i a) 0, spinOfBit_zero,
        two_mul_min_heaviside_neg_prod _ _ (inf'_abs_eq_zero_of_prod_sign_eq_zero _ hne),
        Finset.sum_coe_sort (G.vnNeighbors a) (fun i ↦ |h i a|)]
    · simp [facLim, betheEnergyFactor_apply, Finset.not_nonempty_iff_eq_empty.mp hne]
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hpos_m] with β hβ_pos hm a
    by_cases hne : (G.vnNeighbors a).Nonempty
    · simp only [facRatio, hne, ↓reduceDIte]
      refine ⟨?_, Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) (parityConfigs_nonempty _ hne 0)⟩
      rw [betheFactorZ_apply, Finset.mul_sum, ← Finset.sum_filter]
      exact (Finset.sum_congr (by ext y; rw [mem_parityConfigs_iff, Finset.mem_filter]; simp)
        fun y _ ↦ (vnNeighbors_msg_prod_decomp G m hβ_pos a hm y).symm).symm
    · have : IsEmpty ↥(G.vnNeighbors a) := ⟨fun j ↦ hne ⟨j.1, j.2⟩⟩
      simp [betheFactorZ_apply, facRatio, Finset.not_nonempty_iff_eq_empty.mp hne]
  · intro a; by_cases hne : (G.vnNeighbors a).Nonempty
    · simpa [facRatio, facLim, hne] using tendsto_log_sum_exp_atTop
        (parityConfigs (G.vnNeighbors a) 0) (parityConfigs_nonempty _ hne 0)
        (fun y ↦ ∑ j : ↥(G.vnNeighbors a), h j.1 a * spinOfBit (y j))
        (fun β y ↦ ∑ j : ↥(G.vnNeighbors a), hβ β j.1 a * spinOfBit (y j))
        fun y _ ↦ tendsto_finsetSum _ fun j _ ↦
          (hlim_m j.1 a ((G.mem_vnNeighbors a j.1).mp j.2)).mul tendsto_const_nhds
    · simp [facRatio, facLim, hne]

/-- Zero-temperature limit of the soft-`J` Bethe free energy to `softBetheEnergy`. -/
theorem tendsto_softBetheFreeEnergy_atTop [DecidableEq V] (G : TannerGraph V F) {J : ℝ}
    (hJ : 0 ≤ J) (s : V → ℝ) (m : ℝ → BPVarMsg V F) (mHat : ℝ → BPFactorMsg V F)
    (h : V → F → ℝ) (u : F → V → ℝ)
    (hpos_m : ∀ᶠ β in atTop, ∀ i a, G.adj i a → ∀ z, 0 < m β i a z)
    (hpos_mHat : ∀ᶠ β in atTop, ∀ a i, G.adj i a → ∀ z, 0 < mHat β a i z)
    (hlim_m : ∀ i a, G.adj i a →
      Tendsto (fun β ↦ (1 / (2 * β)) * Real.log (m β i a 0 / m β i a 1)) atTop (𝓝 (h i a)))
    (hlim_mHat : ∀ a i, G.adj i a → Tendsto
      (fun β ↦ (1 / (2 * β)) * Real.log (mHat β a i 0 / mHat β a i 1)) atTop (𝓝 (u a i))) :
    Tendsto (fun β ↦ softBetheFreeEnergy G β J s (m β) (mHat β))
      atTop (𝓝 (softBetheEnergy G J s h u)) := by
  classical
  let hβ : ℝ → V → F → ℝ := fun β i a ↦ (1 / (2 * β)) * Real.log (m β i a 0 / m β i a 1)
  let facRatio : ℝ → F → ℝ := fun β a ↦ if hne : (G.vnNeighbors a).Nonempty then
    ∑ y : ↥(G.vnNeighbors a) → ZMod 2, Real.exp (β * ((if ∑ j, y j = 0 then (0 : ℝ) else
      -(2 * J)) + ∑ j : ↥(G.vnNeighbors a), hβ β j.1 a * spinOfBit (y j))) else 1
  let facLim : F → ℝ := fun a ↦ if hne : (G.vnNeighbors a).Nonempty then
    Finset.univ.sup' Finset.univ_nonempty (fun y : ↥(G.vnNeighbors a) → ZMod 2 ↦
      (if ∑ j, y j = 0 then (0 : ℝ) else -(2 * J)) +
        ∑ j : ↥(G.vnNeighbors a), h j.1 a * spinOfBit (y j)) else 0
  simp_rw [softBetheFreeEnergy_apply, softBetheEnergy_apply]
  refine tendsto_betheFreeEnergy_template G s m mHat h u (fun β a ↦ softBetheFactorZ G β J (m β) a)
    facRatio facLim (softBetheEnergyFactor G J h) (fun a ↦ ?_) hpos_m hpos_mHat hlim_m hlim_mHat
    ?_ ?_
  · by_cases hne : (G.vnNeighbors a).Nonempty
    · simp only [facLim, softBetheEnergyFactor_apply, hne, ↓reduceDIte]
      have hs := sup'_soft_parity_vals (G.vnNeighbors a) hne (fun i ↦ h i a) 0 (p := 2 * J)
        (by linarith)
      simp only [zero_add, spinOfBit_zero] at hs
      rw [hs, ← mul_min_of_nonneg _ _ zero_le_two, two_mul_min_heaviside_neg_prod _ _ fun hz ↦ by
        rw [inf'_abs_eq_zero_of_prod_sign_eq_zero _ hne hz, min_eq_right hJ],
        Finset.sum_coe_sort (G.vnNeighbors a) (fun i ↦ |h i a|)]
    · simp [facLim, softBetheEnergyFactor_apply, Finset.not_nonempty_iff_eq_empty.mp hne]
  · filter_upwards [eventually_gt_atTop (0 : ℝ), hpos_m] with β hβ_pos hm a
    by_cases hne : (G.vnNeighbors a).Nonempty
    · simp only [facRatio, hne, ↓reduceDIte]
      refine ⟨?_, Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty⟩
      rw [softBetheFactorZ_apply, Finset.mul_sum]; refine (Finset.sum_congr rfl fun y _ ↦ ?_).symm
      have hsp : ((∏ j : ↥(G.vnNeighbors a), spinOfBit (y j)) - 1) =
          if ∑ j, y j = 0 then 0 else -2 := by
        rw [← spinOfBit_fintype_sum]; split_ifs with h0
        · rw [h0, spinOfBit_zero, sub_self]
        · rw [(zmod2_cases _).resolve_left h0, spinOfBit_one]; norm_num
      rw [hsp, vnNeighbors_msg_prod_decomp G m hβ_pos a hm y, mul_left_comm, ← Real.exp_add]
      exact congrArg (_ * Real.exp ·) (by split_ifs <;> ring)
    · have : IsEmpty ↥(G.vnNeighbors a) := ⟨fun j ↦ hne ⟨j.1, j.2⟩⟩
      simp [softBetheFactorZ_apply, facRatio, Finset.not_nonempty_iff_eq_empty.mp hne]
  · intro a; by_cases hne : (G.vnNeighbors a).Nonempty
    · simpa [facRatio, facLim, hne] using tendsto_log_sum_exp_atTop Finset.univ
        Finset.univ_nonempty (fun y : ↥(G.vnNeighbors a) → ZMod 2 ↦
          (if ∑ j, y j = 0 then (0 : ℝ) else -(2 * J)) +
            ∑ j : ↥(G.vnNeighbors a), h j.1 a * spinOfBit (y j))
        (fun β y ↦ (if ∑ j, y j = 0 then (0 : ℝ) else -(2 * J)) +
          ∑ j : ↥(G.vnNeighbors a), hβ β j.1 a * spinOfBit (y j))
        fun y _ ↦ tendsto_const_nhds.add (tendsto_finsetSum _ fun j _ ↦
          (hlim_m j.1 a ((G.mem_vnNeighbors a j.1).mp j.2)).mul tendsto_const_nhds)
    · simp [facRatio, facLim, hne]

/-- Uniqueness of hard-constraint Max-Sum fixed points on acyclic Tanner graphs with check
degrees `≥ 2`. -/
theorem isMaxSumFixedPoint_unique_of_isAcyclic [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (hA : (tannerBipartiteGraph G).IsAcyclic)
    (hdeg : ∀ a : F, 2 ≤ G.checkDegree a) (s : V → ℝ)
    {h₁ h₂ : V → F → ℝ} {u₁ u₂ : F → V → ℝ}
    (hfp₁ : IsMaxSumFixedPoint G s h₁ u₁) (hfp₂ : IsMaxSumFixedPoint G s h₂ u₂) :
    (∀ i a, G.adj i a → h₁ i a = h₂ i a) ∧ (∀ a i, G.adj i a → u₁ a i = u₂ a i) := by
  refine acyclic_edge_prop G hA (P := fun i a ↦ h₁ i a = h₂ i a) (Q := fun a i ↦ u₁ a i = u₂ a i)
    (fun i a hia hall ↦ ?_) (fun a i hia hall ↦ ?_)
  · rw [((isMaxSumFixedPoint_iff _ _ _ _).mp hfp₁).1 i a hia,
      ((isMaxSumFixedPoint_iff _ _ _ _).mp hfp₂).1 i a hia]
    exact congrArg (s i + ·) (Finset.sum_congr rfl fun b hb ↦ hall b hb)
  · have hne : ((G.vnNeighbors a).erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem ((G.mem_vnNeighbors a i).mpr hia)]
      have hd := hdeg a; rw [G.checkDegree_def] at hd; omega
    rw [((isMaxSumFixedPoint_iff _ _ _ _).mp hfp₁).2 a i hia hne,
      ((isMaxSumFixedPoint_iff _ _ _ _).mp hfp₂).2 a i hia hne]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj ↦ congrArg Real.sign (hall j hj))
      (Finset.inf'_congr hne rfl fun j hj ↦ congrArg abs (hall j hj))

/-- Uniqueness of soft-`J` Max-Sum fixed points on acyclic Tanner graphs. -/
theorem isSoftMSFixedPoint_unique_of_isAcyclic [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (hA : (tannerBipartiteGraph G).IsAcyclic) (J : ℝ) (s : V → ℝ)
    {h₁ h₂ : V → F → ℝ} {u₁ u₂ : F → V → ℝ}
    (hfp₁ : IsSoftMSFixedPoint G J s h₁ u₁) (hfp₂ : IsSoftMSFixedPoint G J s h₂ u₂) :
    (∀ i a, G.adj i a → h₁ i a = h₂ i a) ∧ (∀ a i, G.adj i a → u₁ a i = u₂ a i) := by
  refine acyclic_edge_prop G hA (P := fun i a ↦ h₁ i a = h₂ i a) (Q := fun a i ↦ u₁ a i = u₂ a i)
    (fun i a hia hall ↦ ?_) (fun a i hia hall ↦ ?_)
  · rw [((isSoftMSFixedPoint_iff _ _ _ _ _).mp hfp₁).1 i a hia,
      ((isSoftMSFixedPoint_iff _ _ _ _ _).mp hfp₂).1 i a hia]
    exact congrArg (s i + ·) (Finset.sum_congr rfl fun b hb ↦ hall b hb)
  · rw [((isSoftMSFixedPoint_iff _ _ _ _ _).mp hfp₁).2 a i hia,
      ((isSoftMSFixedPoint_iff _ _ _ _ _).mp hfp₂).2 a i hia]; split_ifs with hne
    · exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj ↦ congrArg Real.sign (hall j hj))
        (congrArg (min · J) (Finset.inf'_congr hne rfl fun j hj ↦ congrArg abs (hall j hj)))
    · rfl

private lemma neg_abs_add_abs_add_abs (x y : ℝ) :
    -|x + y| + |x| + |y| = if Real.sign x * Real.sign y = -1 then 2 * min |x| |y| else 0 := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  · simp [Real.sign_of_neg, hx, hy, abs_of_neg, add_neg, show (1 : ℝ) ≠ -1 by norm_num]
  · simp
  · rw [Real.sign_of_neg hx, Real.sign_of_pos hy, abs_of_neg hx, abs_of_pos hy]
    simp only [neg_one_mul, ↓reduceIte]
    rcases le_total (-x) y with h | h <;>
      [rw [abs_of_nonneg (by linarith), min_eq_left h];
       rw [abs_of_nonpos (by linarith), min_eq_right h]] <;> ring
  · simp
  · simp
  · simp
  · rw [Real.sign_of_pos hx, Real.sign_of_neg hy, abs_of_pos hx, abs_of_neg hy]
    simp only [mul_neg_one, ↓reduceIte]
    rcases le_total x (-y) with h | h <;>
      [rw [abs_of_nonpos (by linarith), min_eq_left h];
       rw [abs_of_nonneg (by linarith), min_eq_right h]] <;> ring
  · simp
  · simp [Real.sign_of_pos, hx, hy, abs_of_pos, add_pos, show (1 : ℝ) ≠ -1 by norm_num]

private lemma betheEnergyEdge_eq_cutoff [DecidableEq V] (G : TannerGraph V F) (h : V → F → ℝ)
    (u : F → V → ℝ) {a : F} {i : V} (hia : G.adj i a) {P M' M : ℝ}
    (hu : u a i = P * M') (hP : P = 0 ∨ P = 1 ∨ P = -1) (hM' : 0 ≤ M')
    (hPs : P = ∏ j ∈ (G.vnNeighbors a).erase i, Real.sign (h j a))
    (hM_eq : min M' |h i a| = M)
    (hzero : (∏ j ∈ G.vnNeighbors a, Real.sign (h j a)) = 0 → M = 0)
    (hPzero : P = 0 → M = 0) :
    betheEnergyEdge h u i a = 2 * M * heaviside (-∏ j ∈ G.vnNeighbors a, h j a) := by
  have hi : i ∈ G.vnNeighbors a := (G.mem_vnNeighbors a i).mpr hia
  have hmin : min |u a i| |h i a| = M := by
    rcases hP with rfl | rfl | rfl
    · rw [hu, zero_mul, abs_zero, min_eq_left (abs_nonneg _), hPzero rfl]
    · rw [hu, one_mul, abs_of_nonneg hM', hM_eq]
    · rw [hu, neg_one_mul, abs_neg, abs_of_nonneg hM', hM_eq]
  rw [betheEnergyEdge_apply, neg_abs_add_abs_add_abs, hmin]
  rcases hP with rfl | rfl | rfl
  · simp [hmin.symm, hu, show (0 : ℝ) ≠ -1 by norm_num]
  · rcases eq_or_lt_of_le hM' with hM0 | hMpos
    · simp [hmin.symm, hu, ← hM0]
    · have hsg : (1 : ℝ) * Real.sign (h i a) = ∏ j ∈ G.vnNeighbors a, Real.sign (h j a) := by
        rw [hPs, Finset.prod_erase_mul (G.vnNeighbors a) (fun j ↦ Real.sign (h j a)) hi]
      rw [hu, one_mul, Real.sign_of_pos hMpos, hsg]
      exact two_mul_min_heaviside_neg_prod (G.vnNeighbors a) (fun j ↦ h j a) hzero
  · rcases eq_or_lt_of_le hM' with hM0 | hMpos
    · simp [hmin.symm, hu, ← hM0]
    · have hsg : (-1 : ℝ) * Real.sign (h i a) = ∏ j ∈ G.vnNeighbors a, Real.sign (h j a) := by
        rw [hPs, Finset.prod_erase_mul (G.vnNeighbors a) (fun j ↦ Real.sign (h j a)) hi]
      rw [hu, neg_one_mul, Real.sign_of_neg (neg_lt_zero.mpr hMpos), hsg]
      exact two_mul_min_heaviside_neg_prod (G.vnNeighbors a) (fun j ↦ h j a) hzero

/-- On any hard-constraint Max-Sum fixed point, `betheEnergyEdge h u i a` equals
`betheEnergyFactor G h a` for every incident edge `(i, a)`. -/
theorem betheEnergyEdge_eq_betheEnergyFactor [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) (hdeg : ∀ a : F, 2 ≤ G.checkDegree a) (s : V → ℝ)
    {h : V → F → ℝ} {u : F → V → ℝ} (hfp : IsMaxSumFixedPoint G s h u)
    {a : F} {i : V} (hia : G.adj i a) :
    betheEnergyEdge h u i a = betheEnergyFactor G h a := by
  have hi : i ∈ G.vnNeighbors a := (G.mem_vnNeighbors a i).mpr hia
  have hne_a : (G.vnNeighbors a).Nonempty := ⟨i, hi⟩
  have hne : ((G.vnNeighbors a).erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hi]
    have hd := hdeg a; rw [G.checkDegree_def] at hd; omega
  have hmin_a : min (((G.vnNeighbors a).erase i).inf' hne fun j ↦ |h j a|) |h i a| =
      (G.vnNeighbors a).inf' hne_a fun j ↦ |h j a| := by
    rw [min_comm, ← Finset.inf'_insert hne (fun j ↦ |h j a|)]
    exact Finset.inf'_congr _ (Finset.insert_erase hi) fun _ _ ↦ rfl
  simp only [betheEnergyFactor_apply, hne_a, ↓reduceDIte]
  refine betheEnergyEdge_eq_cutoff G h u hia
    (((isMaxSumFixedPoint_iff _ _ _ _).mp hfp).2 a i hia hne) (prod_sign_cases _ _)
    (Finset.le_inf' hne _ fun _ _ ↦ abs_nonneg _) rfl hmin_a
    (inf'_abs_eq_zero_of_prod_sign_eq_zero _ hne_a) fun hz ↦ ?_
  rw [← hmin_a, inf'_abs_eq_zero_of_prod_sign_eq_zero _ hne hz, min_eq_left (abs_nonneg _)]

/-- On any soft-`J` Max-Sum fixed point with `0 ≤ J`, `betheEnergyEdge h u i a` equals
`softBetheEnergyFactor G J h a` for every incident edge `(i, a)`. -/
theorem betheEnergyEdge_eq_softBetheEnergyFactor [DecidableEq V] [DecidableEq F]
    (G : TannerGraph V F) {J : ℝ} (hJ : 0 ≤ J) (s : V → ℝ)
    {h : V → F → ℝ} {u : F → V → ℝ} (hfp : IsSoftMSFixedPoint G J s h u)
    {a : F} {i : V} (hia : G.adj i a) :
    betheEnergyEdge h u i a = softBetheEnergyFactor G J h a := by
  have hi : i ∈ G.vnNeighbors a := (G.mem_vnNeighbors a i).mpr hia
  have hne_a : (G.vnNeighbors a).Nonempty := ⟨i, hi⟩
  simp only [softBetheEnergyFactor_apply, hne_a, ↓reduceDIte]
  by_cases hne : ((G.vnNeighbors a).erase i).Nonempty
  · have hmin_a : min (min (((G.vnNeighbors a).erase i).inf' hne fun j ↦ |h j a|) J) |h i a| =
        min J ((G.vnNeighbors a).inf' hne_a fun j ↦ |h j a|) := by
      rw [min_assoc, min_comm J |h i a|, ← min_assoc, min_comm _ |h i a|,
        ← Finset.inf'_insert hne (fun j ↦ |h j a|),
        Finset.inf'_congr _ (Finset.insert_erase hi) fun _ _ ↦ rfl, min_comm]
    refine betheEnergyEdge_eq_cutoff G h u hia
      (by rw [((isSoftMSFixedPoint_iff _ _ _ _ _).mp hfp).2 a i hia]; simp [hne])
      (prod_sign_cases _ _) (le_min (Finset.le_inf' hne _ fun _ _ ↦ abs_nonneg _) hJ) rfl hmin_a
      (fun hz ↦ by rw [inf'_abs_eq_zero_of_prod_sign_eq_zero _ hne_a hz, min_eq_right hJ])
      fun hz ↦ by
        rw [← hmin_a, inf'_abs_eq_zero_of_prod_sign_eq_zero _ hne hz, min_eq_left hJ,
          min_eq_left (abs_nonneg _)]
  · have hemp : (G.vnNeighbors a).erase i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hsing : G.vnNeighbors a = {i} := by rw [← Finset.insert_erase hi, hemp]; simp
    have hinf : ((G.vnNeighbors a).inf' hne_a fun j ↦ |h j a|) = |h i a| := by
      rw [Finset.inf'_congr _ hsing fun _ _ ↦ rfl, Finset.inf'_singleton]
    rw [hinf]
    refine betheEnergyEdge_eq_cutoff G h u hia
      (by rw [((isSoftMSFixedPoint_iff _ _ _ _ _).mp hfp).2 a i hia]; simp [hne])
      (Or.inr (Or.inl rfl)) hJ (by simp [hemp]) rfl
      (fun hz ↦ by
        have h0 : Real.sign (h i a) = 0 := by simpa [hsing] using hz
        rw [Real.sign_eq_zero_iff.mp h0, abs_zero, min_eq_right hJ])
      fun hz ↦ absurd hz one_ne_zero

end BetheEnergyLimits

end Papers.arxiv_2207_00504
