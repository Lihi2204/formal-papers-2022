module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Porras, Concepción Domínguez, Juan
   M. Morales, Salvador Pineda, "Tight and Compact Sample Average Approximation for Joint
   Chance-constrained Problems with Applications to Optimal Power Flow", arXiv:2205.03370,
   https://arxiv.org/abs/2205.03370. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.List.Chain
public import Papers.arxiv_2205_03370.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Basic
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic

/-!
# Geometric-Functional Envelope Equivalence, Envelope Valid Inequalities, and Rider Algorithm

This module formalizes Subsection 2.2 (first half) of Porras, Domínguez, Morales, and Pineda
(`arXiv:2205.03370`, `arXiv.tex` lines 250–305 and 346):

## Source correspondence

- Equivalence between the closure-based geometric $k$-envelopes (Definition 2.2) and the
  order-statistic envelope functions `kUpperEnvelopeFun` and `kLowerEnvelopeFun` when the
  scenario lines are pairwise distinct (`arXiv.tex`, lines 257–262):
  `eq_kUpperEnvelopeFun_of_upperLineScore`, `eq_kLowerEnvelopeFun_of_lowerLineScore`,
  `kUpperEnvelopeSet_subset_graph`, `kLowerEnvelopeSet_subset_graph`,
  `kUpperEnvelopeSet_eq_graph`, `kLowerEnvelopeSet_eq_graph`.
- Proposition 2.3 (`\ref{prop:VVII_versionpiecewise}`, `\eqref{eq:VVII_versionpiecewise}`,
  `arXiv.tex`, lines 270–283): validity of the $(p+1)$-upper envelope inequality
  $U_j^{p+1}(\hat{a}_j^\top x) + x^\top a_j^0 \le 0$ for the rank-one Big-$M$ MIP formulation:
  `RankOneJCCPProblem.upperEnvelope_valid_of_isRowMIPFeasible`,
  `RankOneJCCPProblem.upperEnvelope_valid_of_isMIPFeasible`,
  `RankOneJCCPProblem.upperEnvelope_valid_of_mem_rowFeasibleRegion`,
  `RankOneJCCPProblem.upperEnvelope_valid_of_mem_feasibleRegion`,
  `RankOneJCCPProblem.existsUnique_mem_kUpperEnvelopeSet_and_valid_of_isMIPFeasible`.
- Extension to finite discrete distributions with unequal scenario probabilities
  (`arXiv.tex`, line 346): `weightedUpperLineScore`, `weightedLowerLineScore`,
  `weightedUpperEnvelopeFun`, `weightedLowerEnvelopeFun`,
  `RankOneJCCPProblem.weightedUpperEnvelope_valid`, and uniform-distribution reduction
  `weightedUpperEnvelopeFun_uniform_eq_kUpperEnvelopeFun`.
- Algorithm 2 (`\ref{alg:Rider}`, `arXiv.tex`, lines 288–304): bounded Rider Algorithm
  `riderVertices` constructing the exact piecewise-linear vertex representation of
  `kUpperEnvelopeFun` on $[z_d, z_u]$ under general position `LinesInGeneralPositionOn`.

All results in this module rely only on the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2205_03370

/-! ### Private cardinality and density helpers -/

private lemma ncard_setOf_eq_card_filter_local {S : Type*} [Fintype S]
    (p : S → Prop) [DecidablePred p] :
    Set.ncard {s : S | p s} = (Finset.univ.filter p).card := by
  rw [← Set.ncard_coe_finset (Finset.univ.filter p)]
  congr 1; ext s; simp

private lemma dense_compl_of_finite_real {E : Set ℝ} (hE : E.Finite) : Dense Eᶜ := by
  rw [Metric.dense_iff]
  intro z₀ ε hε
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hsub : Metric.ball z₀ ε ⊆ E := fun w hw ↦ by
    by_contra hwE; exact Set.notMem_empty w (hempty ▸ ⟨hw, hwE⟩)
  have hinf : (Metric.ball z₀ ε).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ ↦ z₀ + ε / ((n : ℝ) + 2)) ?_ ?_
    · intro m n hmn
      dsimp at hmn
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hdiv := (div_eq_div_iff hm2.ne' hn2.ne').mp (by linarith : ε / (m + 2) = ε / (n + 2))
      exact Nat.cast_injective (by nlinarith : (m : ℝ) = (n : ℝ))
    · intro n
      rw [Metric.mem_ball, Real.dist_eq]
      have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      have hpos : 0 < ε / ((n : ℝ) + 2) := by positivity
      rw [show z₀ + ε / ((n : ℝ) + 2) - z₀ = ε / ((n : ℝ) + 2) by ring, abs_of_pos hpos,
        div_lt_iff₀ (by positivity)]
      nlinarith
  exact hinf (hE.subset hsub)

private lemma finite_pairwise_coincidence_set {S : Type*} [Finite S]
    {Ω b : S → ℝ} (hinj : Function.Injective fun s : S ↦ (Ω s, b s)) :
    ({z : ℝ | ¬ Function.Injective (fun s : S ↦ affineLineEval (Ω s) (b s) z)}).Finite := by
  let P := {p : S × S // p.1 ≠ p.2}
  have hsub : {z : ℝ | ¬ Function.Injective (fun s : S ↦ affineLineEval (Ω s) (b s) z)} ⊆
      ⋃ p : P, {z : ℝ |
        affineLineEval (Ω p.1.1) (b p.1.1) z = affineLineEval (Ω p.1.2) (b p.1.2) z} := by
    intro z hz
    change ¬ Function.Injective (fun s : S ↦ affineLineEval (Ω s) (b s) z) at hz
    rcases Function.not_injective_iff.mp hz with ⟨s₁, s₂, heval, hne⟩
    exact Set.mem_iUnion.mpr ⟨⟨(s₁, s₂), hne⟩, heval⟩
  refine (Set.finite_iUnion fun p ↦ Set.Subsingleton.finite fun z₁ hz₁ z₂ hz₂ ↦ ?_).subset hsub
  simp only [Set.mem_ofPred, affineLineEval_apply] at hz₁ hz₂
  by_cases hω : Ω p.1.1 = Ω p.1.2
  · exact absurd (hinj (Prod.ext hω (by rw [hω] at hz₁; linarith))) p.2
  · rcases mul_eq_zero.mp (by linarith : (Ω p.1.1 - Ω p.1.2) * (z₁ - z₂) = 0) with h0 | hz
    · exact absurd h0 (sub_ne_zero.mpr hω)
    · linarith

private lemma eq_graph_of_subset_and_inj {S : Type*} [Finite S] {Ω b : S → ℝ}
    (hinj : Function.Injective fun s : S ↦ (Ω s, b s)) {E : Set (ℝ × ℝ)} {f : ℝ → ℝ}
    (hclosed : IsClosed E) (hcont : Continuous f) (hsub : E ⊆ {pt : ℝ × ℝ | pt.2 = f pt.1})
    (hmem : ∀ z : ℝ, Function.Injective (fun s : S ↦ affineLineEval (Ω s) (b s) z) →
      (z, f z) ∈ E) :
    E = {pt : ℝ × ℝ | pt.2 = f pt.1} := by
  apply Set.Subset.antisymm hsub
  let B : Set ℝ := {z : ℝ | ¬ Function.Injective (fun s : S ↦ affineLineEval (Ω s) (b s) z)}
  have hdense : Dense Bᶜ := dense_compl_of_finite_real (finite_pairwise_coincidence_set hinj)
  have huniv : Set.univ ⊆ (fun z : ℝ ↦ (z, f z)) ⁻¹' E := by
    rw [← hdense.closure_eq]
    exact closure_minimal (fun z hz ↦ hmem z (not_not.mp hz))
      (hclosed.preimage (continuous_id.prodMk hcont))
  rintro ⟨z, t⟩ (rfl : t = f z); exact huniv (Set.mem_univ z)

/-! ### 1. Equivalence of Geometric and Functional k-Envelopes -/

section EnvelopeEquivalence
variable {S : Type*} [Fintype S]

/-- Any point belonging to the line family `(Ω, b)` whose upper score satisfies `score + 1 = k`
lies on the graph of `kUpperEnvelopeFun Ω b k`. -/
theorem eq_kUpperEnvelopeFun_of_upperLineScore (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) {pt : ℝ × ℝ}
    (hmem : PointBelongsToLineFamily Ω b pt) (hscore : upperLineScore Ω b pt + 1 = k) :
    pt.2 = kUpperEnvelopeFun Ω b k pt.1 := by
  apply le_antisymm
  · rw [le_kUpperEnvelopeFun_iff Ω b hk1 hk2]
    rcases (pointBelongsToLineFamily_iff Ω b pt).mp hmem with ⟨s₀, hs₀⟩
    let U : Set S := {s : S | pt.2 < affineLineEval (Ω s) (b s) pt.1}
    have hs₀_not : s₀ ∉ U := by simp [U, hs₀]
    have hins : insert s₀ U ⊆ {s : S | pt.2 ≤ affineLineEval (Ω s) (b s) pt.1} := by
      intro s hs
      rcases Set.mem_insert_iff.mp hs with rfl | (hlt : pt.2 < affineLineEval (Ω s) (b s) pt.1)
      · exact hs₀.le
      · exact le_of_lt hlt
    have hcard : (insert s₀ U).ncard = k := by
      rw [Set.ncard_insert_of_notMem hs₀_not (Set.toFinite U)]
      rw [upperLineScore_apply] at hscore; exact hscore
    exact hcard ▸ Set.ncard_le_ncard hins
  · rw [kUpperEnvelopeFun_le_iff Ω b hk1 hk2]
    rw [upperLineScore_apply] at hscore; omega

/-- Any point belonging to the line family `(Ω, b)` whose lower score satisfies `score + 1 = k`
lies on the graph of `kLowerEnvelopeFun Ω b k`. -/
theorem eq_kLowerEnvelopeFun_of_lowerLineScore (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) {pt : ℝ × ℝ}
    (hmem : PointBelongsToLineFamily Ω b pt) (hscore : lowerLineScore Ω b pt + 1 = k) :
    pt.2 = kLowerEnvelopeFun Ω b k pt.1 := by
  apply le_antisymm
  · rw [le_kLowerEnvelopeFun_iff Ω b hk1 hk2]
    rw [lowerLineScore_apply] at hscore; omega
  · rw [kLowerEnvelopeFun_le_iff Ω b hk1 hk2]
    rcases (pointBelongsToLineFamily_iff Ω b pt).mp hmem with ⟨s₀, hs₀⟩
    let L : Set S := {s : S | affineLineEval (Ω s) (b s) pt.1 < pt.2}
    have hs₀_not : s₀ ∉ L := by simp [L, hs₀]
    have hins : insert s₀ L ⊆ {s : S | affineLineEval (Ω s) (b s) pt.1 ≤ pt.2} := by
      intro s hs
      rcases Set.mem_insert_iff.mp hs with rfl | (hlt : affineLineEval (Ω s) (b s) pt.1 < pt.2)
      · exact hs₀.symm.le
      · exact le_of_lt hlt
    have hcard : (insert s₀ L).ncard = k := by
      rw [Set.ncard_insert_of_notMem hs₀_not (Set.toFinite L)]
      rw [lowerLineScore_apply] at hscore; exact hscore
    exact hcard ▸ Set.ncard_le_ncard hins

/-- For `1 ≤ k ≤ Fintype.card S`, the geometric `k`-upper envelope is contained in the graph of
`kUpperEnvelopeFun Ω b k`. -/
theorem kUpperEnvelopeSet_subset_graph (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) :
    kUpperEnvelopeSet Ω b k ⊆ {pt : ℝ × ℝ | pt.2 = kUpperEnvelopeFun Ω b k pt.1} := by
  rw [kUpperEnvelopeSet_def]
  exact closure_minimal
    (fun _ ⟨hm, hs⟩ ↦ eq_kUpperEnvelopeFun_of_upperLineScore Ω b hk1 hk2 hm hs)
    (isClosed_eq continuous_snd ((continuous_kUpperEnvelopeFun Ω b k).comp continuous_fst))

/-- For `1 ≤ k ≤ Fintype.card S`, the geometric `k`-lower envelope is contained in the graph of
`kLowerEnvelopeFun Ω b k`. -/
theorem kLowerEnvelopeSet_subset_graph (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) :
    kLowerEnvelopeSet Ω b k ⊆ {pt : ℝ × ℝ | pt.2 = kLowerEnvelopeFun Ω b k pt.1} := by
  rw [kLowerEnvelopeSet_def]
  exact closure_minimal
    (fun _ ⟨hm, hs⟩ ↦ eq_kLowerEnvelopeFun_of_lowerLineScore Ω b hk1 hk2 hm hs)
    (isClosed_eq continuous_snd ((continuous_kLowerEnvelopeFun Ω b k).comp continuous_fst))

/-- At any coordinate `z` where all lines take pairwise distinct values, the point
`(z, kUpperEnvelopeFun Ω b k z)` has upper score `k - 1` (`score + 1 = k`). -/
theorem upperLineScore_kUpperEnvelopeFun_of_injective_eval (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) {z : ℝ}
    (hinj : Function.Injective fun s : S ↦ affineLineEval (Ω s) (b s) z) :
    upperLineScore Ω b (z, kUpperEnvelopeFun Ω b k z) + 1 = k := by
  set t := kUpperEnvelopeFun Ω b k z
  obtain ⟨s₀, hs₀⟩ := exists_eq_kUpperEnvelopeFun Ω b hk1 hk2 z
  have hlt : upperLineScore Ω b (z, t) < k := upperLineScore_kUpperEnvelopeFun_lt Ω b hk1 hk2 z
  have hge := (le_kUpperEnvelopeFun_iff Ω b hk1 hk2 z t).mp le_rfl
  have heq_set : {s : S | t ≤ affineLineEval (Ω s) (b s) z} =
      insert s₀ {s : S | t < affineLineEval (Ω s) (b s) z} := by
    ext s; simp only [Set.mem_ofPred, Set.mem_insert_iff]
    exact ⟨fun hle ↦ (eq_or_lt_of_le hle).imp (fun h ↦ hinj (h.symm.trans hs₀)) id,
      fun h ↦ h.elim (fun e ↦ e ▸ hs₀.le) le_of_lt⟩
  have hs₀_not : s₀ ∉ {s : S | t < affineLineEval (Ω s) (b s) z} :=
    fun hm ↦ (lt_irrefl t) (hm.trans_eq hs₀.symm)
  rw [heq_set, Set.ncard_insert_of_notMem hs₀_not (Set.toFinite _)] at hge
  rw [upperLineScore_apply] at hlt ⊢; dsimp at hlt ⊢; omega

/-- At any coordinate `z` where all lines take pairwise distinct values, the point
`(z, kLowerEnvelopeFun Ω b k z)` has lower score `k - 1` (`score + 1 = k`). -/
theorem lowerLineScore_kLowerEnvelopeFun_of_injective_eval (Ω b : S → ℝ) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) {z : ℝ}
    (hinj : Function.Injective fun s : S ↦ affineLineEval (Ω s) (b s) z) :
    lowerLineScore Ω b (z, kLowerEnvelopeFun Ω b k z) + 1 = k := by
  set t := kLowerEnvelopeFun Ω b k z
  obtain ⟨s₀, hs₀⟩ := exists_eq_kLowerEnvelopeFun Ω b hk1 hk2 z
  have hlt : lowerLineScore Ω b (z, t) < k := lowerLineScore_kLowerEnvelopeFun_lt Ω b hk1 hk2 z
  have hge := (kLowerEnvelopeFun_le_iff Ω b hk1 hk2 z t).mp le_rfl
  have heq_set : {s : S | affineLineEval (Ω s) (b s) z ≤ t} =
      insert s₀ {s : S | affineLineEval (Ω s) (b s) z < t} := by
    ext s; simp only [Set.mem_ofPred, Set.mem_insert_iff]
    exact ⟨fun hle ↦ (eq_or_lt_of_le hle).imp (fun h ↦ hinj (h.trans hs₀)) id,
      fun h ↦ h.elim (fun e ↦ e ▸ hs₀.symm.le) le_of_lt⟩
  have hs₀_not : s₀ ∉ {s : S | affineLineEval (Ω s) (b s) z < t} :=
    fun hm ↦ (lt_irrefl t) (hs₀.trans_lt hm)
  rw [heq_set, Set.ncard_insert_of_notMem hs₀_not (Set.toFinite _)] at hge
  rw [lowerLineScore_apply] at hlt ⊢; dsimp at hlt ⊢; omega

/-- When all lines `(Ω s, b s)` are pairwise distinct and `1 ≤ k ≤ Fintype.card S`, the geometric
`k`-upper envelope coincides with the graph of `kUpperEnvelopeFun Ω b k`. -/
theorem kUpperEnvelopeSet_eq_graph (Ω b : S → ℝ)
    (hinj : Function.Injective fun s : S ↦ (Ω s, b s))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) :
    kUpperEnvelopeSet Ω b k = {pt : ℝ × ℝ | pt.2 = kUpperEnvelopeFun Ω b k pt.1} :=
  eq_graph_of_subset_and_inj hinj (isClosed_kUpperEnvelopeSet Ω b k)
    (continuous_kUpperEnvelopeFun Ω b k) (kUpperEnvelopeSet_subset_graph Ω b hk1 hk2) fun z hz ↦
    (mem_kUpperEnvelopeSet_iff Ω b k _).mpr <| subset_closure
      ⟨pointBelongsToLineFamily_kUpperEnvelopeFun Ω b hk1 hk2 z,
        upperLineScore_kUpperEnvelopeFun_of_injective_eval Ω b hk1 hk2 hz⟩

/-- When all lines `(Ω s, b s)` are pairwise distinct and `1 ≤ k ≤ Fintype.card S`, the geometric
`k`-lower envelope coincides with the graph of `kLowerEnvelopeFun Ω b k`. -/
theorem kLowerEnvelopeSet_eq_graph (Ω b : S → ℝ)
    (hinj : Function.Injective fun s : S ↦ (Ω s, b s))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) :
    kLowerEnvelopeSet Ω b k = {pt : ℝ × ℝ | pt.2 = kLowerEnvelopeFun Ω b k pt.1} :=
  eq_graph_of_subset_and_inj hinj (isClosed_kLowerEnvelopeSet Ω b k)
    (continuous_kLowerEnvelopeFun Ω b k) (kLowerEnvelopeSet_subset_graph Ω b hk1 hk2) fun z hz ↦
    (mem_kLowerEnvelopeSet_iff Ω b k _).mpr <| subset_closure
      ⟨pointBelongsToLineFamily_kLowerEnvelopeFun Ω b hk1 hk2 z,
        lowerLineScore_kLowerEnvelopeFun_of_injective_eval Ω b hk1 hk2 hz⟩

theorem mem_kUpperEnvelopeSet_iff_eq_kUpperEnvelopeFun (Ω b : S → ℝ)
    (hinj : Function.Injective fun s : S ↦ (Ω s, b s))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (pt : ℝ × ℝ) :
    pt ∈ kUpperEnvelopeSet Ω b k ↔ pt.2 = kUpperEnvelopeFun Ω b k pt.1 := by
  rw [kUpperEnvelopeSet_eq_graph Ω b hinj hk1 hk2, Set.mem_ofPred]

theorem mem_kLowerEnvelopeSet_iff_eq_kLowerEnvelopeFun (Ω b : S → ℝ)
    (hinj : Function.Injective fun s : S ↦ (Ω s, b s))
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) (pt : ℝ × ℝ) :
    pt ∈ kLowerEnvelopeSet Ω b k ↔ pt.2 = kLowerEnvelopeFun Ω b k pt.1 := by
  rw [kLowerEnvelopeSet_eq_graph Ω b hinj hk1 hk2, Set.mem_ofPred]

end EnvelopeEquivalence

/-! ### 2. Proposition 2.3: Validity of Upper-Envelope Inequalities -/

namespace RankOneJCCPProblem

section EnvelopeValidInequalities
variable {ι J S : Type*} [Fintype ι] [Fintype S]

/-- Single-row form of Proposition 2.3: for any Big-$M$ constants `Mj` (without sign assumptions)
and any `(x, y)` feasible for the single-row MIP relaxation at row `j`,
`kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) (P.aHat j ⬝ᵥ x) + (x ⬝ᵥ P.aZero j) ≤ 0`. -/
theorem upperEnvelope_valid_of_isRowMIPFeasible (P : RankOneJCCPProblem ι J S) (j : J)
    {Mj : S → ℝ} {x : ι → ℝ} {y : S → ℝ}
    (hp : P.p < Fintype.card S) (hfeas : P.IsRowMIPFeasible j Mj x y) :
    kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) (P.aHat j ⬝ᵥ x) + (x ⬝ᵥ P.aZero j) ≤ 0 := by
  classical
  rcases (P.isRowMIPFeasible_iff j Mj x y).mp hfeas with ⟨_, hbigM, hsum, hbin⟩
  by_contra! hgt
  set z := P.aHat j ⬝ᵥ x
  set u := kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) z
  have hcard : P.p + 1 ≤ Set.ncard {s : S | u ≤ affineLineEval (P.Ω j s) (P.b j s) z} :=
    (le_kUpperEnvelopeFun_iff (P.Ω j) (P.b j) (by omega) (by omega) z u).mp le_rfl
  rw [ncard_setOf_eq_card_filter_local] at hcard
  let T : Finset S := Finset.univ.filter (fun s ↦ u ≤ affineLineEval (P.Ω j s) (P.b j s) z)
  have hy_one : ∀ s ∈ T, y s = 1 := fun s hs ↦ by
    have hle : u ≤ P.Ω j s * z - P.b j s := by
      simpa [affineLineEval_apply] using (Finset.mem_filter.mp hs).2
    have hpos : 0 < Mj s * y s := by linarith [hbigM s]
    exact (hbin s).eq_one_of_ne_zero fun hy0 ↦
      lt_irrefl (0 : ℝ) (by rw [hy0, mul_zero] at hpos; exact hpos)
  have hsum_ge : ((P.p + 1 : ℕ) : ℝ) ≤ ∑ s : S, y s := calc
    ((P.p + 1 : ℕ) : ℝ) ≤ (T.card : ℝ) := Nat.cast_le.mpr hcard
    _ = ∑ _s ∈ T, (1 : ℝ) := by simp
    _ = ∑ s ∈ T, y s := Finset.sum_congr rfl fun s hs ↦ (hy_one s hs).symm
    _ ≤ ∑ s : S, y s := Finset.sum_le_univ_sum_of_nonneg fun s ↦ (hbin s).nonneg
  push_cast at hsum_ge; linarith

/-- Proposition 2.3 (`\ref{prop:VVII_versionpiecewise}`): for any Big-$M$ constants `M` and any
feasible solution `(x, y)` of the rank-one MIP formulation, the `(P.p + 1)`-upper envelope valid
inequality holds at row `j`. -/
theorem upperEnvelope_valid_of_isMIPFeasible (P : RankOneJCCPProblem ι J S) (j : J)
    {M : J → S → ℝ} {x : ι → ℝ} {y : S → ℝ}
    (hp : P.p < Fintype.card S) (hfeas : P.IsMIPFeasible M x y) :
    kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) (P.aHat j ⬝ᵥ x) + (x ⬝ᵥ P.aZero j) ≤ 0 := by
  rcases (P.isMIPFeasible_iff M x y).mp hfeas with ⟨hx, hbigM, hsum, hbin⟩
  exact P.upperEnvelope_valid_of_isRowMIPFeasible j hp
    ((P.isRowMIPFeasible_iff j (M j) x y).mpr ⟨hx, fun s ↦ hbigM j s, hsum, hbin⟩)

/-- Proposition 2.3 with `P.p = violationBudget ε (Fintype.card S)` for `ε < 1` on a nonempty
finite scenario set. -/
theorem upperEnvelope_valid_of_violationBudget [Nonempty S] (P : RankOneJCCPProblem ι J S) (j : J)
    {ε : ℝ} (hε : ε < 1) (hp : P.p = violationBudget ε (Fintype.card S))
    {M : J → S → ℝ} {x : ι → ℝ} {y : S → ℝ} (hfeas : P.IsMIPFeasible M x y) :
    kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) (P.aHat j ⬝ᵥ x) + (x ⬝ᵥ P.aZero j) ≤ 0 :=
  P.upperEnvelope_valid_of_isMIPFeasible j
    (hp ▸ violationBudget_lt_of_lt_one hε Fintype.card_pos) hfeas

/-- Every point `x` in the projection `P.mipProjX M` satisfies the `(P.p + 1)`-upper envelope
inequality at row `j`. -/
theorem upperEnvelope_valid_of_mem_mipProjX (P : RankOneJCCPProblem ι J S) (j : J)
    {M : J → S → ℝ} {x : ι → ℝ} (hp : P.p < Fintype.card S) (hx : x ∈ P.mipProjX M) :
    kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) (P.aHat j ⬝ᵥ x) + (x ⬝ᵥ P.aZero j) ≤ 0 := by
  rcases (P.mem_mipProjX_iff M x).mp hx with ⟨y, hy⟩
  exact P.upperEnvelope_valid_of_isMIPFeasible j hp hy

/-- Every point `x` in the single-row feasible region `P.rowFeasibleRegion j` satisfies the
`(P.p + 1)`-upper envelope inequality. -/
theorem upperEnvelope_valid_of_mem_rowFeasibleRegion (P : RankOneJCCPProblem ι J S) (j : J)
    {x : ι → ℝ} (hp : P.p < Fintype.card S) (hx : x ∈ P.rowFeasibleRegion j) :
    kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) (P.aHat j ⬝ᵥ x) + (x ⬝ᵥ P.aZero j) ≤ 0 := by
  rcases (P.mem_rowFeasibleRegion_iff j x).mp hx with ⟨_, hviol⟩
  by_contra! hgt
  set z := P.aHat j ⬝ᵥ x
  set u := kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) z
  have hcard : P.p + 1 ≤ Set.ncard {s : S | u ≤ affineLineEval (P.Ω j s) (P.b j s) z} :=
    (le_kUpperEnvelopeFun_iff (P.Ω j) (P.b j) (by omega) (by omega) z u).mp le_rfl
  have hsub : {s : S | u ≤ affineLineEval (P.Ω j s) (P.b j s) z} ⊆
      {s : S | x ∉ P.rowScenarioSet j s} := fun s hs hmem ↦ by
    rw [mem_rowScenarioSet_iff] at hmem; rw [Set.mem_ofPred, affineLineEval_apply] at hs; linarith
  have := hcard.trans ((Set.ncard_le_ncard hsub).trans hviol)
  omega

/-- Every point `x` in `P.feasibleRegion` satisfies the `(P.p + 1)`-upper envelope inequality for
every row `j`. -/
theorem upperEnvelope_valid_of_mem_feasibleRegion (P : RankOneJCCPProblem ι J S) (j : J)
    {x : ι → ℝ} (hp : P.p < Fintype.card S) (hx : x ∈ P.feasibleRegion) :
    kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) (P.aHat j ⬝ᵥ x) + (x ⬝ᵥ P.aZero j) ≤ 0 :=
  P.upperEnvelope_valid_of_mem_rowFeasibleRegion j hp
    (Set.mem_iInter.mp (P.feasibleRegion_subset_iInter_rowFeasibleRegion hx) j)

/-- Geometric-envelope form of Proposition 2.3: any point `(z, t)` in the geometric
`(P.p + 1)`-upper envelope at `z = P.aHat j ⬝ᵥ x` satisfies `t + (x ⬝ᵥ P.aZero j) ≤ 0`. -/
theorem upperEnvelopeSet_valid_of_isMIPFeasible (P : RankOneJCCPProblem ι J S) (j : J)
    {M : J → S → ℝ} {x : ι → ℝ} {y : S → ℝ}
    (hp : P.p < Fintype.card S) (hfeas : P.IsMIPFeasible M x y)
    {z t : ℝ} (hpt : (z, t) ∈ kUpperEnvelopeSet (P.Ω j) (P.b j) (P.p + 1))
    (hz : z = P.aHat j ⬝ᵥ x) :
    t + (x ⬝ᵥ P.aZero j) ≤ 0 := by
  have ht : t = kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) z :=
    kUpperEnvelopeSet_subset_graph (P.Ω j) (P.b j) (by omega) (by omega) hpt
  rw [ht, hz]; exact P.upperEnvelope_valid_of_isMIPFeasible j hp hfeas

/-- When the row-`j` scenario lines are pairwise distinct, for every MIP-feasible `(x, y)` there
exists a unique vertical coordinate `t` with
`(P.aHat j ⬝ᵥ x, t) ∈ kUpperEnvelopeSet (P.Ω j) (P.b j) (P.p + 1)`, and every point `(z, t)` on
that geometric envelope at `z = P.aHat j ⬝ᵥ x` satisfies `t + (x ⬝ᵥ P.aZero j) ≤ 0`. -/
theorem existsUnique_mem_kUpperEnvelopeSet_and_valid_of_isMIPFeasible
    (P : RankOneJCCPProblem ι J S) (j : J)
    (hinj : Function.Injective fun s : S ↦ (P.Ω j s, P.b j s))
    {M : J → S → ℝ} {x : ι → ℝ} {y : S → ℝ}
    (hp : P.p < Fintype.card S) (hfeas : P.IsMIPFeasible M x y) :
    (∃! t : ℝ, (P.aHat j ⬝ᵥ x, t) ∈ kUpperEnvelopeSet (P.Ω j) (P.b j) (P.p + 1)) ∧
      ∀ z t : ℝ, (z, t) ∈ kUpperEnvelopeSet (P.Ω j) (P.b j) (P.p + 1) →
        z = P.aHat j ⬝ᵥ x → t + (x ⬝ᵥ P.aZero j) ≤ 0 := by
  have hk1 : 1 ≤ P.p + 1 := by omega
  have hk2 : P.p + 1 ≤ Fintype.card S := by omega
  refine ⟨⟨kUpperEnvelopeFun (P.Ω j) (P.b j) (P.p + 1) (P.aHat j ⬝ᵥ x),
    (mem_kUpperEnvelopeSet_iff_eq_kUpperEnvelopeFun (P.Ω j) (P.b j) hinj hk1 hk2 _).mpr rfl,
    fun t ht ↦
      (mem_kUpperEnvelopeSet_iff_eq_kUpperEnvelopeFun (P.Ω j) (P.b j) hinj hk1 hk2 _).mp ht⟩,
    fun z t hpt hz ↦ P.upperEnvelopeSet_valid_of_isMIPFeasible j hp hfeas hpt hz⟩

end EnvelopeValidInequalities

end RankOneJCCPProblem

/-! ### 3. Unequal Discrete Probability Extension -/

section WeightedEnvelopes
variable {S : Type*} [Fintype S]

/-- Probability-weighted upper line score of a planar point `pt`: total probability mass of the
lines lying strictly above `pt`. -/
noncomputable def weightedUpperLineScore (prob Ω b : S → ℝ) (pt : ℝ × ℝ) : ℝ :=
  ∑ s : S, Set.indicator {s : S | pt.2 < affineLineEval (Ω s) (b s) pt.1} prob s

theorem weightedUpperLineScore_def (prob Ω b : S → ℝ) :
    weightedUpperLineScore prob Ω b = fun pt ↦
      ∑ s : S, Set.indicator {s : S | pt.2 < affineLineEval (Ω s) (b s) pt.1} prob s := by rfl

@[simp, grind =]
theorem weightedUpperLineScore_apply (prob Ω b : S → ℝ) (pt : ℝ × ℝ) :
    weightedUpperLineScore prob Ω b pt =
      ∑ s : S, Set.indicator {s : S | pt.2 < affineLineEval (Ω s) (b s) pt.1} prob s := by rfl

/-- Probability-weighted lower line score of a planar point `pt`: total probability mass of the
lines lying strictly below `pt`. -/
noncomputable def weightedLowerLineScore (prob Ω b : S → ℝ) (pt : ℝ × ℝ) : ℝ :=
  ∑ s : S, Set.indicator {s : S | affineLineEval (Ω s) (b s) pt.1 < pt.2} prob s

theorem weightedLowerLineScore_def (prob Ω b : S → ℝ) :
    weightedLowerLineScore prob Ω b = fun pt ↦
      ∑ s : S, Set.indicator {s : S | affineLineEval (Ω s) (b s) pt.1 < pt.2} prob s := by rfl

@[simp, grind =]
theorem weightedLowerLineScore_apply (prob Ω b : S → ℝ) (pt : ℝ × ℝ) :
    weightedLowerLineScore prob Ω b pt =
      ∑ s : S, Set.indicator {s : S | affineLineEval (Ω s) (b s) pt.1 < pt.2} prob s := by rfl

/-- Probability-weighted upper envelope at risk tolerance `ε`: supremum of levels `t` such that
the total probability of lines at or above `t` at `z` strictly exceeds `ε`. -/
noncomputable def weightedUpperEnvelopeFun (prob Ω b : S → ℝ) (ε z : ℝ) : ℝ :=
  sSup {t : ℝ | ε < ∑ s : S, Set.indicator {s : S | t ≤ affineLineEval (Ω s) (b s) z} prob s}

theorem weightedUpperEnvelopeFun_def (prob Ω b : S → ℝ) :
    weightedUpperEnvelopeFun prob Ω b = fun ε z ↦
      sSup {t : ℝ |
        ε < ∑ s : S, Set.indicator {s : S | t ≤ affineLineEval (Ω s) (b s) z} prob s} := by rfl

theorem weightedUpperEnvelopeFun_apply (prob Ω b : S → ℝ) (ε z : ℝ) :
    weightedUpperEnvelopeFun prob Ω b ε z =
      sSup {t : ℝ |
        ε < ∑ s : S, Set.indicator {s : S | t ≤ affineLineEval (Ω s) (b s) z} prob s} := by rfl

/-- Probability-weighted lower envelope at risk tolerance `ε`: infimum of levels `t` such that
the total probability of lines at or below `t` at `z` strictly exceeds `ε`. -/
noncomputable def weightedLowerEnvelopeFun (prob Ω b : S → ℝ) (ε z : ℝ) : ℝ :=
  sInf {t : ℝ | ε < ∑ s : S, Set.indicator {s : S | affineLineEval (Ω s) (b s) z ≤ t} prob s}

theorem weightedLowerEnvelopeFun_def (prob Ω b : S → ℝ) :
    weightedLowerEnvelopeFun prob Ω b = fun ε z ↦
      sInf {t : ℝ |
        ε < ∑ s : S, Set.indicator {s : S | affineLineEval (Ω s) (b s) z ≤ t} prob s} := by rfl

theorem weightedLowerEnvelopeFun_apply (prob Ω b : S → ℝ) (ε z : ℝ) :
    weightedLowerEnvelopeFun prob Ω b ε z =
      sInf {t : ℝ |
        ε < ∑ s : S, Set.indicator {s : S | affineLineEval (Ω s) (b s) z ≤ t} prob s} := by rfl

private lemma exists_isGreatest_weightedUpperSet {prob : S → ℝ}
    (hprob_nonneg : ∀ s : S, 0 ≤ prob s) (hprob_sum : ∑ s : S, prob s = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (v : S → ℝ) :
    ∃ s_max : S, IsGreatest
      {t : ℝ | ε < ∑ s : S, Set.indicator {s : S | t ≤ v s} prob s} (v s_max) := by
  classical
  have hS_ne : (Finset.univ : Finset S).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have : ∑ s : S, prob s = 0 := by simp [hemp]
    linarith
  obtain ⟨s_min, _, hs_min⟩ := Finset.exists_mem_eq_inf' hS_ne v
  let F : Finset S := Finset.univ.filter (fun s₀ : S ↦
    ε < ∑ s : S, Set.indicator {s : S | v s₀ ≤ v s} prob s)
  have hF_ne : F.Nonempty := by
    refine ⟨s_min, Finset.mem_filter.mpr ⟨Finset.mem_univ s_min, ?_⟩⟩
    have hall : ∀ s : S, Set.indicator {s' : S | v s_min ≤ v s'} prob s = prob s := fun s ↦
      Set.indicator_of_mem
        (by rw [Set.mem_ofPred, ← hs_min]; exact Finset.inf'_le v (Finset.mem_univ s)) prob
    simp_rw [hall, hprob_sum]; exact hε1
  obtain ⟨s_max, hs_maxF, hs_max_eq⟩ := Finset.exists_mem_eq_sup' hF_ne v
  refine ⟨s_max, (Finset.mem_filter.mp hs_maxF).2, fun t ht ↦ ?_⟩
  rw [Set.mem_ofPred] at ht
  let U : Finset S := Finset.univ.filter (fun s : S ↦ t ≤ v s)
  have hU_ne : U.Nonempty := by
    by_contra hU_emp; rw [Finset.not_nonempty_iff_eq_empty] at hU_emp
    have hzero : (∑ s : S, Set.indicator {s : S | t ≤ v s} prob s) = 0 :=
      Finset.sum_eq_zero fun s _ ↦ Set.indicator_of_notMem (fun hts ↦ by
        have : s ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hts⟩
        rw [hU_emp] at this; exact Finset.notMem_empty s this) prob
    linarith
  obtain ⟨s₁, hs₁U, hs₁_eq⟩ := Finset.exists_mem_eq_inf' hU_ne v
  have hs₁F : s₁ ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ s₁, lt_of_lt_of_le ht <|
    Finset.sum_le_sum fun s _ ↦ by
      by_cases hts : t ≤ v s
      · have hsU : s ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hts⟩
        rw [Set.indicator_of_mem hts, Set.indicator_of_mem (hs₁_eq ▸ Finset.inf'_le v hsU)]
      · rw [Set.indicator_of_notMem hts]
        exact Set.indicator_nonneg (fun s' _ ↦ hprob_nonneg s') s⟩
  exact (Finset.mem_filter.mp hs₁U).2.trans (hs_max_eq ▸ Finset.le_sup' v hs₁F)

/-- Threshold characterization of `weightedUpperEnvelopeFun`: for any discrete probability
distribution `prob` and `0 ≤ ε < 1`, `t ≤ weightedUpperEnvelopeFun prob Ω b ε z` if and only if
the probability of lines at or above `t` at `z` strictly exceeds `ε`. -/
theorem le_weightedUpperEnvelopeFun_iff {prob : S → ℝ}
    (hprob_nonneg : ∀ s : S, 0 ≤ prob s) (hprob_sum : ∑ s : S, prob s = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (Ω b : S → ℝ) (z t : ℝ) :
    t ≤ weightedUpperEnvelopeFun prob Ω b ε z ↔
      ε < ∑ s : S, Set.indicator {s : S | t ≤ affineLineEval (Ω s) (b s) z} prob s := by
  obtain ⟨s_max, hgreat⟩ := exists_isGreatest_weightedUpperSet hprob_nonneg hprob_sum hε0 hε1
    (fun s ↦ affineLineEval (Ω s) (b s) z)
  rw [weightedUpperEnvelopeFun_apply, hgreat.csSup_eq]
  refine ⟨fun hle ↦ lt_of_lt_of_le hgreat.1 (Finset.sum_le_sum fun s _ ↦ ?_), fun ht ↦
    hgreat.2 ht⟩
  by_cases hmax : affineLineEval (Ω s_max) (b s_max) z ≤ affineLineEval (Ω s) (b s) z
  · rw [Set.indicator_of_mem hmax, Set.indicator_of_mem (hle.trans hmax)]
  · rw [Set.indicator_of_notMem hmax]; exact Set.indicator_nonneg (fun s' _ ↦ hprob_nonneg s') s

/-- Upper-bound characterization of `weightedUpperEnvelopeFun` in terms of
`weightedUpperLineScore`. -/
theorem weightedUpperEnvelopeFun_le_iff {prob : S → ℝ}
    (hprob_nonneg : ∀ s : S, 0 ≤ prob s) (hprob_sum : ∑ s : S, prob s = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1) (Ω b : S → ℝ) (z t : ℝ) :
    weightedUpperEnvelopeFun prob Ω b ε z ≤ t ↔
      weightedUpperLineScore prob Ω b (z, t) ≤ ε := by
  obtain ⟨s_max, hgreat⟩ := exists_isGreatest_weightedUpperSet hprob_nonneg hprob_sum hε0 hε1
    (fun s ↦ affineLineEval (Ω s) (b s) z)
  rw [weightedUpperEnvelopeFun_apply, hgreat.csSup_eq, weightedUpperLineScore_apply]; dsimp
  constructor
  · intro hle; by_contra! hgt; classical
    let U : Finset S := Finset.univ.filter (fun s : S ↦ t < affineLineEval (Ω s) (b s) z)
    have hU_ne : U.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hzero :
          (∑ s : S, Set.indicator {s : S | t < affineLineEval (Ω s) (b s) z} prob s) = 0 :=
        Finset.sum_eq_zero fun s _ ↦ Set.indicator_of_notMem (fun hts ↦ by
          have : s ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hts⟩
          rw [hemp] at this; exact Finset.notMem_empty s this) prob
      linarith
    obtain ⟨s₁, hs₁U, hs₁_eq⟩ := Finset.exists_mem_eq_inf' hU_ne
      (fun s ↦ affineLineEval (Ω s) (b s) z)
    have hs₁_mem : affineLineEval (Ω s₁) (b s₁) z ∈
        {r : ℝ |
          ε < ∑ s : S, Set.indicator {s : S | r ≤ affineLineEval (Ω s) (b s) z} prob s} := by
      rw [Set.mem_ofPred]
      refine lt_of_lt_of_le hgt (Finset.sum_le_sum fun s _ ↦ ?_)
      by_cases hts : t < affineLineEval (Ω s) (b s) z
      · have hsU : s ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_univ s, hts⟩
        rw [Set.indicator_of_mem hts, Set.indicator_of_mem
          (hs₁_eq ▸ Finset.inf'_le (fun s' ↦ affineLineEval (Ω s') (b s') z) hsU)]
      · rw [Set.indicator_of_notMem hts]
        exact Set.indicator_nonneg (fun s' _ ↦ hprob_nonneg s') s
    exact (hle.trans_lt ((Finset.mem_filter.mp hs₁U).2.trans_le (hgreat.2 hs₁_mem))).false
  · intro hscore; by_contra! hlt
    have hgt_max : ε < ∑ s : S, Set.indicator
        {s : S | affineLineEval (Ω s_max) (b s_max) z ≤ affineLineEval (Ω s) (b s) z} prob s :=
      hgreat.1
    have hle_sum : (∑ s : S, Set.indicator
        {s : S | affineLineEval (Ω s_max) (b s_max) z ≤ affineLineEval (Ω s) (b s) z} prob s) ≤
        ∑ s : S, Set.indicator {s : S | t < affineLineEval (Ω s) (b s) z} prob s :=
      Finset.sum_le_sum fun s _ ↦ by
        by_cases hmax : affineLineEval (Ω s_max) (b s_max) z ≤ affineLineEval (Ω s) (b s) z
        · rw [Set.indicator_of_mem hmax, Set.indicator_of_mem (hlt.trans_le hmax)]
        · rw [Set.indicator_of_notMem hmax]
          exact Set.indicator_nonneg (fun s' _ ↦ hprob_nonneg s') s
    linarith

/-- Under uniform weights `prob s = (Fintype.card S)⁻¹` on a finite scenario set, the weighted
upper score equals `(upperLineScore : ℝ) * (Fintype.card S)⁻¹`. -/
theorem weightedUpperLineScore_uniform {prob : S → ℝ}
    (hprob : ∀ s : S, prob s = (Fintype.card S : ℝ)⁻¹) (Ω b : S → ℝ) (pt : ℝ × ℝ) :
    weightedUpperLineScore prob Ω b pt =
      (upperLineScore Ω b pt : ℝ) * (Fintype.card S : ℝ)⁻¹ := by
  classical
  have hsum : weightedUpperLineScore prob Ω b pt =
      ∑ s ∈ Finset.univ.filter (fun s ↦ pt.2 < affineLineEval (Ω s) (b s) pt.1), prob s := by
    rw [weightedUpperLineScore_apply, Finset.sum_filter]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [Set.indicator_apply]
  rw [hsum, upperLineScore_apply, ncard_setOf_eq_card_filter_local]
  simp [hprob]

/-- Under a uniform discrete probability `prob s = (Fintype.card S)⁻¹` on a nonempty finite
scenario set and `0 ≤ ε`, `weightedUpperEnvelopeFun prob Ω b ε` reduces identically to
`kUpperEnvelopeFun Ω b (violationBudget ε (Fintype.card S) + 1)`. -/
theorem weightedUpperEnvelopeFun_uniform_eq_kUpperEnvelopeFun [Nonempty S] {prob : S → ℝ}
    (hprob : ∀ s : S, prob s = (Fintype.card S : ℝ)⁻¹) {ε : ℝ} (hε0 : 0 ≤ ε)
    (Ω b : S → ℝ) (z : ℝ) :
    weightedUpperEnvelopeFun prob Ω b ε z =
      kUpperEnvelopeFun Ω b (violationBudget ε (Fintype.card S) + 1) z := by
  classical
  rw [weightedUpperEnvelopeFun_apply, kUpperEnvelopeFun_apply, violationBudget_apply]
  congr 1; ext t; simp only [Set.mem_ofPred]
  set N : ℕ := Fintype.card S
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (∑ s : S, Set.indicator {s : S | t ≤ affineLineEval (Ω s) (b s) z} prob s) =
      (Set.ncard {s : S | t ≤ affineLineEval (Ω s) (b s) z} : ℝ) * (N : ℝ)⁻¹ := by
    have hfilt : (∑ s : S, Set.indicator {s : S | t ≤ affineLineEval (Ω s) (b s) z} prob s) =
        ∑ s ∈ Finset.univ.filter (fun s ↦ t ≤ affineLineEval (Ω s) (b s) z), prob s := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun s _ ↦ by simp [Set.indicator_apply]
    rw [hfilt, ncard_setOf_eq_card_filter_local]
    simp [hprob, N]
  rw [hsum, ← div_eq_mul_inv, lt_div_iff₀ hNpos, ← not_le,
    ← Nat.le_floor_iff (mul_nonneg hε0 hNpos.le)]
  omega

end WeightedEnvelopes

namespace RankOneJCCPProblem

section WeightedValidInequality
variable {ι J S : Type*} [Fintype ι] [Fintype S]

/-- Feasibility for the rank-one Big-$M$ MIP under general discrete scenario probabilities `prob`
and risk tolerance `ε`. -/
def IsWeightedMIPFeasible (P : RankOneJCCPProblem ι J S) (prob : S → ℝ) (ε : ℝ)
    (M : J → S → ℝ) (x : ι → ℝ) (y : S → ℝ) : Prop :=
  x ∈ P.X ∧
    (∀ j s, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ M j s * y s) ∧
    (∑ s : S, prob s * y s ≤ ε) ∧ (∀ s : S, Optimization.IsBinary (y s))

theorem isWeightedMIPFeasible_def (P : RankOneJCCPProblem ι J S) (prob : S → ℝ) (ε : ℝ)
    (M : J → S → ℝ) :
    P.IsWeightedMIPFeasible prob ε M = fun x y ↦
      x ∈ P.X ∧
        (∀ j s, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ M j s * y s) ∧
        (∑ s : S, prob s * y s ≤ ε) ∧ (∀ s : S, Optimization.IsBinary (y s)) := by rfl

@[simp, grind =]
theorem isWeightedMIPFeasible_iff (P : RankOneJCCPProblem ι J S) (prob : S → ℝ) (ε : ℝ)
    (M : J → S → ℝ) (x : ι → ℝ) (y : S → ℝ) :
    P.IsWeightedMIPFeasible prob ε M x y ↔
      x ∈ P.X ∧
        (∀ j s, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ M j s * y s) ∧
        (∑ s : S, prob s * y s ≤ ε) ∧ (∀ s : S, Optimization.IsBinary (y s)) := by rfl

/-- Single-row probability-weighted MIP feasibility for row `j`. -/
def IsWeightedRowMIPFeasible (P : RankOneJCCPProblem ι J S) (j : J) (prob : S → ℝ) (ε : ℝ)
    (Mj : S → ℝ) (x : ι → ℝ) (y : S → ℝ) : Prop :=
  x ∈ P.X ∧
    (∀ s : S, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ Mj s * y s) ∧
    (∑ s : S, prob s * y s ≤ ε) ∧ (∀ s : S, Optimization.IsBinary (y s))

theorem isWeightedRowMIPFeasible_def (P : RankOneJCCPProblem ι J S) (j : J) (prob : S → ℝ)
    (ε : ℝ) (Mj : S → ℝ) :
    P.IsWeightedRowMIPFeasible j prob ε Mj = fun x y ↦
      x ∈ P.X ∧
        (∀ s : S, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ Mj s * y s) ∧
        (∑ s : S, prob s * y s ≤ ε) ∧ (∀ s : S, Optimization.IsBinary (y s)) := by rfl

@[simp, grind =]
theorem isWeightedRowMIPFeasible_iff (P : RankOneJCCPProblem ι J S) (j : J) (prob : S → ℝ)
    (ε : ℝ) (Mj : S → ℝ) (x : ι → ℝ) (y : S → ℝ) :
    P.IsWeightedRowMIPFeasible j prob ε Mj x y ↔
      x ∈ P.X ∧
        (∀ s : S, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ Mj s * y s) ∧
        (∑ s : S, prob s * y s ≤ ε) ∧ (∀ s : S, Optimization.IsBinary (y s)) := by rfl

/-- Unequal discrete probability extension of Proposition 2.3 (`arXiv.tex`, line 346): for any
discrete probability distribution `prob` (`0 ≤ prob s`, `∑ s, prob s = 1`), any risk level
`0 ≤ ε < 1`, and any `(x, y)` satisfying the probability-weighted Big-$M$ MIP constraints at row
`j`, `weightedUpperEnvelopeFun prob (P.Ω j) (P.b j) ε (P.aHat j ⬝ᵥ x) + (x ⬝ᵥ P.aZero j) ≤ 0`. -/
theorem weightedUpperEnvelope_valid (P : RankOneJCCPProblem ι J S) (j : J)
    {prob : S → ℝ} (hprob_nonneg : ∀ s : S, 0 ≤ prob s) (hprob_sum : ∑ s : S, prob s = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Mj : S → ℝ} {x : ι → ℝ} {y : S → ℝ}
    (hbin : ∀ s : S, Optimization.IsBinary (y s))
    (hbudget : ∑ s : S, prob s * y s ≤ ε)
    (hbigM : ∀ s : S, P.Ω j s * (P.aHat j ⬝ᵥ x) - P.b j s + (x ⬝ᵥ P.aZero j) ≤ Mj s * y s) :
    weightedUpperEnvelopeFun prob (P.Ω j) (P.b j) ε (P.aHat j ⬝ᵥ x) + (x ⬝ᵥ P.aZero j) ≤ 0 := by
  by_contra! hgt
  set z := P.aHat j ⬝ᵥ x
  set u := weightedUpperEnvelopeFun prob (P.Ω j) (P.b j) ε z
  have hprob_gt :=
    (le_weightedUpperEnvelopeFun_iff hprob_nonneg hprob_sum hε0 hε1 (P.Ω j) (P.b j) z u).mp le_rfl
  have hsum_le : (∑ s : S,
      Set.indicator {s : S | u ≤ affineLineEval (P.Ω j s) (P.b j s) z} prob s) ≤
      ∑ s : S, prob s * y s := Finset.sum_le_sum fun s _ ↦ by
    by_cases hs : u ≤ affineLineEval (P.Ω j s) (P.b j s) z
    · rw [Set.indicator_of_mem hs]
      have hle : u ≤ P.Ω j s * z - P.b j s := by simpa [affineLineEval_apply] using hs
      have hpos : 0 < Mj s * y s := by linarith [hbigM s]
      have hy1 : y s = 1 := (hbin s).eq_one_of_ne_zero fun hy0 ↦
        lt_irrefl (0 : ℝ) (by rw [hy0, mul_zero] at hpos; exact hpos)
      rw [hy1, mul_one]
    · rw [Set.indicator_of_notMem hs]; exact mul_nonneg (hprob_nonneg s) (hbin s).nonneg
  linarith

theorem weightedUpperEnvelope_valid_of_isWeightedRowMIPFeasible
    (P : RankOneJCCPProblem ι J S) (j : J)
    {prob : S → ℝ} (hprob_nonneg : ∀ s : S, 0 ≤ prob s) (hprob_sum : ∑ s : S, prob s = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {Mj : S → ℝ} {x : ι → ℝ} {y : S → ℝ}
    (hfeas : P.IsWeightedRowMIPFeasible j prob ε Mj x y) :
    weightedUpperEnvelopeFun prob (P.Ω j) (P.b j) ε (P.aHat j ⬝ᵥ x) + (x ⬝ᵥ P.aZero j) ≤ 0 := by
  rcases (P.isWeightedRowMIPFeasible_iff j prob ε Mj x y).mp hfeas with ⟨_, hbigM, hbudget, hbin⟩
  exact P.weightedUpperEnvelope_valid j hprob_nonneg hprob_sum hε0 hε1 hbin hbudget hbigM

theorem weightedUpperEnvelope_valid_of_isWeightedMIPFeasible
    (P : RankOneJCCPProblem ι J S) (j : J)
    {prob : S → ℝ} (hprob_nonneg : ∀ s : S, 0 ≤ prob s) (hprob_sum : ∑ s : S, prob s = 1)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    {M : J → S → ℝ} {x : ι → ℝ} {y : S → ℝ}
    (hfeas : P.IsWeightedMIPFeasible prob ε M x y) :
    weightedUpperEnvelopeFun prob (P.Ω j) (P.b j) ε (P.aHat j ⬝ᵥ x) + (x ⬝ᵥ P.aZero j) ≤ 0 := by
  rcases (P.isWeightedMIPFeasible_iff prob ε M x y).mp hfeas with ⟨_, hbigM, hbudget, hbin⟩
  exact P.weightedUpperEnvelope_valid j hprob_nonneg hprob_sum hε0 hε1 hbin hbudget
    (fun s ↦ hbigM j s)

end WeightedValidInequality

end RankOneJCCPProblem

/-! ### 4. Algorithm 2: Bounded Rider Algorithm -/

/-- Horizontal intersection coordinate `(b₁ - b₂) / (ω₁ - ω₂)` of two non-parallel affine lines
`t = ω₁ * z - b₁` and `t = ω₂ * z - b₂`. -/
noncomputable def lineInterZ (ω₁ b₁ ω₂ b₂ : ℝ) : ℝ := (b₁ - b₂) / (ω₁ - ω₂)

theorem lineInterZ_def : lineInterZ = fun ω₁ b₁ ω₂ b₂ ↦ (b₁ - b₂) / (ω₁ - ω₂) := by rfl

@[simp, grind =]
theorem lineInterZ_apply (ω₁ b₁ ω₂ b₂ : ℝ) :
    lineInterZ ω₁ b₁ ω₂ b₂ = (b₁ - b₂) / (ω₁ - ω₂) := by rfl

theorem lineInterZ_comm (ω₁ b₁ ω₂ b₂ : ℝ) :
    lineInterZ ω₁ b₁ ω₂ b₂ = lineInterZ ω₂ b₂ ω₁ b₁ := by
  rw [lineInterZ_apply, lineInterZ_apply, ← neg_sub b₁ b₂, ← neg_sub ω₁ ω₂, neg_div_neg_eq]

theorem affineLineEval_lineInterZ {ω₁ ω₂ : ℝ} (hω : ω₁ ≠ ω₂) (b₁ b₂ : ℝ) :
    affineLineEval ω₁ b₁ (lineInterZ ω₁ b₁ ω₂ b₂) =
      affineLineEval ω₂ b₂ (lineInterZ ω₁ b₁ ω₂ b₂) := by
  have : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr hω
  rw [affineLineEval_apply, affineLineEval_apply, lineInterZ_apply]; field_simp; ring

theorem affineLineEval_sub_eq_mul_sub_lineInterZ {ω₁ ω₂ : ℝ} (hω : ω₁ ≠ ω₂) (b₁ b₂ z : ℝ) :
    affineLineEval ω₁ b₁ z - affineLineEval ω₂ b₂ z =
      (ω₁ - ω₂) * (z - lineInterZ ω₁ b₁ ω₂ b₂) := by
  have : ω₁ - ω₂ ≠ 0 := sub_ne_zero.mpr hω
  rw [affineLineEval_apply, affineLineEval_apply, lineInterZ_apply]; field_simp; ring

theorem affineLineEval_eq_iff_eq_lineInterZ {ω₁ ω₂ : ℝ} (hω : ω₁ ≠ ω₂) (b₁ b₂ z : ℝ) :
    affineLineEval ω₁ b₁ z = affineLineEval ω₂ b₂ z ↔ z = lineInterZ ω₁ b₁ ω₂ b₂ := by
  rw [← sub_eq_zero, affineLineEval_sub_eq_mul_sub_lineInterZ hω, mul_eq_zero,
    or_iff_right (sub_ne_zero.mpr hω), sub_eq_zero]

/-- General-position condition for a family of affine lines `(Ω, b)` on `[z_d, z_u]`:
`z_d < z_u`, all lines take distinct values at `z_d`, and no three distinct lines are concurrent
in `(z_d, z_u]`. -/
def LinesInGeneralPositionOn {S : Type*} (Ω b : S → ℝ) (z_d z_u : ℝ) : Prop :=
  z_d < z_u ∧
    Function.Injective (fun s : S ↦ affineLineEval (Ω s) (b s) z_d) ∧
    ∀ s₁ s₂ s₃ : S, s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ → ∀ z ∈ Set.Ioc z_d z_u,
      ¬ (affineLineEval (Ω s₁) (b s₁) z = affineLineEval (Ω s₂) (b s₂) z ∧
        affineLineEval (Ω s₁) (b s₁) z = affineLineEval (Ω s₃) (b s₃) z)

theorem linesInGeneralPositionOn_def {S : Type*} (Ω b : S → ℝ) :
    LinesInGeneralPositionOn Ω b = fun z_d z_u ↦
      z_d < z_u ∧
        Function.Injective (fun s : S ↦ affineLineEval (Ω s) (b s) z_d) ∧
        ∀ s₁ s₂ s₃ : S, s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ → ∀ z ∈ Set.Ioc z_d z_u,
          ¬ (affineLineEval (Ω s₁) (b s₁) z = affineLineEval (Ω s₂) (b s₂) z ∧
            affineLineEval (Ω s₁) (b s₁) z = affineLineEval (Ω s₃) (b s₃) z) := by rfl

@[simp, grind =]
theorem linesInGeneralPositionOn_iff {S : Type*} (Ω b : S → ℝ) (z_d z_u : ℝ) :
    LinesInGeneralPositionOn Ω b z_d z_u ↔
      z_d < z_u ∧
        Function.Injective (fun s : S ↦ affineLineEval (Ω s) (b s) z_d) ∧
        ∀ s₁ s₂ s₃ : S, s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ → ∀ z ∈ Set.Ioc z_d z_u,
          ¬ (affineLineEval (Ω s₁) (b s₁) z = affineLineEval (Ω s₂) (b s₂) z ∧
            affineLineEval (Ω s₁) (b s₁) z = affineLineEval (Ω s₃) (b s₃) z) := by rfl

theorem LinesInGeneralPositionOn.lt {S : Type*} {Ω b : S → ℝ} {z_d z_u : ℝ}
    (h : LinesInGeneralPositionOn Ω b z_d z_u) : z_d < z_u := h.1

theorem LinesInGeneralPositionOn.injective_eval_left {S : Type*} {Ω b : S → ℝ} {z_d z_u : ℝ}
    (h : LinesInGeneralPositionOn Ω b z_d z_u) :
    Function.Injective (fun s : S ↦ affineLineEval (Ω s) (b s) z_d) := h.2.1

theorem LinesInGeneralPositionOn.injective_lines {S : Type*} {Ω b : S → ℝ} {z_d z_u : ℝ}
    (h : LinesInGeneralPositionOn Ω b z_d z_u) :
    Function.Injective (fun s : S ↦ (Ω s, b s)) := fun s₁ s₂ heq ↦ by
  have h1 : Ω s₁ = Ω s₂ := congrArg Prod.fst heq
  have h2 : b s₁ = b s₂ := congrArg Prod.snd heq
  exact h.injective_eval_left (by simp [h1, h2])

theorem LinesInGeneralPositionOn.slope_ne_of_eval_eq {S : Type*} {Ω b : S → ℝ} {z_d z_u : ℝ}
    (h : LinesInGeneralPositionOn Ω b z_d z_u) {s₁ s₂ : S} (hne : s₁ ≠ s₂) {z : ℝ}
    (heq : affineLineEval (Ω s₁) (b s₁) z = affineLineEval (Ω s₂) (b s₂) z) :
    Ω s₁ ≠ Ω s₂ := fun hω ↦ by
  rw [affineLineEval_apply, affineLineEval_apply, hω] at heq
  exact hne (h.injective_lines (Prod.ext hω (by linarith)))

section RiderAlgorithm
variable {S : Type*} [Fintype S]

private noncomputable def remainingCrossings (Ω b : S → ℝ) (z_r z_u : ℝ) : Finset (S × S) := by
  classical
  exact Finset.univ.filter fun p : S × S ↦
    Ω p.1 ≠ Ω p.2 ∧ z_r < lineInterZ (Ω p.1) (b p.1) (Ω p.2) (b p.2) ∧
      lineInterZ (Ω p.1) (b p.1) (Ω p.2) (b p.2) < z_u

private lemma mem_remainingCrossings_iff (Ω b : S → ℝ) (z_r z_u : ℝ) (p : S × S) :
    p ∈ remainingCrossings Ω b z_r z_u ↔
      Ω p.1 ≠ Ω p.2 ∧ z_r < lineInterZ (Ω p.1) (b p.1) (Ω p.2) (b p.2) ∧
        lineInterZ (Ω p.1) (b p.1) (Ω p.2) (b p.2) < z_u := by
  classical
  simp [remainingCrossings]

private noncomputable def riderCandidates (Ω b : S → ℝ) (z_u : ℝ) (s_r : S) (z_r : ℝ) :
    Finset S := by
  classical
  exact Finset.univ.filter fun s : S ↦
    Ω s ≠ Ω s_r ∧ z_r < lineInterZ (Ω s) (b s) (Ω s_r) (b s_r) ∧
      lineInterZ (Ω s) (b s) (Ω s_r) (b s_r) < z_u

private lemma mem_riderCandidates_iff (Ω b : S → ℝ) (z_u : ℝ) (s_r : S) (z_r : ℝ) (s : S) :
    s ∈ riderCandidates Ω b z_u s_r z_r ↔
      Ω s ≠ Ω s_r ∧ z_r < lineInterZ (Ω s) (b s) (Ω s_r) (b s_r) ∧
        lineInterZ (Ω s) (b s) (Ω s_r) (b s_r) < z_u := by
  classical
  simp [riderCandidates]

private noncomputable def riderNextScenario (Ω b : S → ℝ) (z_u : ℝ) (s_r : S) (z_r : ℝ)
    (hne : (riderCandidates Ω b z_u s_r z_r).Nonempty) : S :=
  (Finset.exists_mem_eq_inf' hne fun s ↦ lineInterZ (Ω s) (b s) (Ω s_r) (b s_r)).choose

private lemma riderNextScenario_props (Ω b : S → ℝ) (z_u : ℝ) (s_r : S) (z_r : ℝ)
    (hne : (riderCandidates Ω b z_u s_r z_r).Nonempty) :
    Ω (riderNextScenario Ω b z_u s_r z_r hne) ≠ Ω s_r ∧
      z_r < lineInterZ (Ω (riderNextScenario Ω b z_u s_r z_r hne))
        (b (riderNextScenario Ω b z_u s_r z_r hne)) (Ω s_r) (b s_r) ∧
      lineInterZ (Ω (riderNextScenario Ω b z_u s_r z_r hne))
        (b (riderNextScenario Ω b z_u s_r z_r hne)) (Ω s_r) (b s_r) < z_u ∧
      ∀ s : S, Ω s ≠ Ω s_r → z_r < lineInterZ (Ω s) (b s) (Ω s_r) (b s_r) →
        lineInterZ (Ω (riderNextScenario Ω b z_u s_r z_r hne))
          (b (riderNextScenario Ω b z_u s_r z_r hne)) (Ω s_r) (b s_r) ≤
          lineInterZ (Ω s) (b s) (Ω s_r) (b s_r) := by
  have hspec :=
    (Finset.exists_mem_eq_inf' hne fun s ↦ lineInterZ (Ω s) (b s) (Ω s_r) (b s_r)).choose_spec
  have hmem : riderNextScenario Ω b z_u s_r z_r hne ∈ riderCandidates Ω b z_u s_r z_r := hspec.1
  have hinf : (riderCandidates Ω b z_u s_r z_r).inf' hne
      (fun s ↦ lineInterZ (Ω s) (b s) (Ω s_r) (b s_r)) =
      lineInterZ (Ω (riderNextScenario Ω b z_u s_r z_r hne))
        (b (riderNextScenario Ω b z_u s_r z_r hne)) (Ω s_r) (b s_r) := hspec.2
  have hcand := (mem_riderCandidates_iff Ω b z_u s_r z_r _).mp hmem
  refine ⟨hcand.1, hcand.2.1, hcand.2.2, fun s hω hgt ↦ ?_⟩
  rcases lt_or_ge (lineInterZ (Ω s) (b s) (Ω s_r) (b s_r)) z_u with hlt_u | hge_u
  · rw [← hinf]
    exact Finset.inf'_le _ ((mem_riderCandidates_iff Ω b z_u s_r z_r s).mpr ⟨hω, hgt, hlt_u⟩)
  · exact hcand.2.2.le.trans hge_u

private lemma card_remainingCrossings_lt (Ω b : S → ℝ) (z_u : ℝ) (s_r : S) (z_r : ℝ)
    (hne : (riderCandidates Ω b z_u s_r z_r).Nonempty) :
    (remainingCrossings Ω b (lineInterZ (Ω (riderNextScenario Ω b z_u s_r z_r hne))
      (b (riderNextScenario Ω b z_u s_r z_r hne)) (Ω s_r) (b s_r)) z_u).card <
      (remainingCrossings Ω b z_r z_u).card := by
  obtain ⟨hω, hgt, hlt_u, _⟩ := riderNextScenario_props Ω b z_u s_r z_r hne
  set s_next := riderNextScenario Ω b z_u s_r z_r hne
  set z_next := lineInterZ (Ω s_next) (b s_next) (Ω s_r) (b s_r)
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun p hp ↦ ?_, fun heq ↦ ?_⟩)
  · rw [mem_remainingCrossings_iff] at hp ⊢
    exact ⟨hp.1, hgt.trans hp.2.1, hp.2.2⟩
  · have hmem_r : (s_next, s_r) ∈ remainingCrossings Ω b z_r z_u :=
      (mem_remainingCrossings_iff Ω b z_r z_u _).mpr ⟨hω, hgt, hlt_u⟩
    have hnot : (s_next, s_r) ∉ remainingCrossings Ω b z_next z_u := fun hm ↦
      (lt_irrefl z_next) ((mem_remainingCrossings_iff Ω b z_next z_u _).mp hm).2.1
    exact hnot (heq ▸ hmem_r)

private noncomputable def riderLoop (Ω b : S → ℝ) (z_u : ℝ) (s_r : S) (z_r : ℝ) :
    List (ℝ × ℝ) :=
  if hne : (riderCandidates Ω b z_u s_r z_r).Nonempty then
    let s_next := riderNextScenario Ω b z_u s_r z_r hne
    let z_next := lineInterZ (Ω s_next) (b s_next) (Ω s_r) (b s_r)
    (z_next, affineLineEval (Ω s_r) (b s_r) z_next) :: riderLoop Ω b z_u s_next z_next
  else
    [(z_u, affineLineEval (Ω s_r) (b s_r) z_u)]
termination_by (remainingCrossings Ω b z_r z_u).card
decreasing_by exact card_remainingCrossings_lt Ω b z_u s_r z_r hne

/-- Algorithm 2 (Bounded Rider Algorithm): constructs the ordered polygonal-chain vertices
`[(z^0, t^0), ..., (z^R, t^R)]` describing the `k`-upper envelope of `(Ω, b)` on `[z_d, z_u]`. -/
noncomputable def riderVertices (Ω b : S → ℝ) (k : ℕ) (z_d z_u : ℝ) : List (ℝ × ℝ) :=
  let init := Finset.univ.filter fun s : S ↦
    upperLineScore Ω b (z_d, affineLineEval (Ω s) (b s) z_d) + 1 = k
  if hinit : init.Nonempty then
    let s₀ := hinit.choose
    (z_d, affineLineEval (Ω s₀) (b s₀) z_d) :: riderLoop Ω b z_u s₀ z_d
  else
    []

private lemma riderVertices_def (Ω b : S → ℝ) (k : ℕ) (z_d z_u : ℝ) :
    riderVertices Ω b k z_d z_u =
      let init := Finset.univ.filter fun s : S ↦
        upperLineScore Ω b (z_d, affineLineEval (Ω s) (b s) z_d) + 1 = k
      if hinit : init.Nonempty then
        let s₀ := hinit.choose
        (z_d, affineLineEval (Ω s₀) (b s₀) z_d) :: riderLoop Ω b z_u s₀ z_d
      else
        [] := by rfl

private noncomputable def riderNextEnd (Ω b : S → ℝ) (z_u : ℝ) (s_r : S) (z_r : ℝ) : ℝ :=
  if hne : (riderCandidates Ω b z_u s_r z_r).Nonempty then
    lineInterZ (Ω (riderNextScenario Ω b z_u s_r z_r hne))
      (b (riderNextScenario Ω b z_u s_r z_r hne)) (Ω s_r) (b s_r)
  else
    z_u

private lemma riderLoop_ne_nil (Ω b : S → ℝ) (z_u : ℝ) (s_r : S) (z_r : ℝ) :
    riderLoop Ω b z_u s_r z_r ≠ [] := by
  rw [riderLoop]; split_ifs <;> simp

private lemma riderNextEnd_bounds (Ω b : S → ℝ) {z_u : ℝ} (s_r : S) {z_r : ℝ} (hz : z_r < z_u) :
    z_r < riderNextEnd Ω b z_u s_r z_r ∧ riderNextEnd Ω b z_u s_r z_r ≤ z_u := by
  dsimp [riderNextEnd]; split_ifs with hne
  · obtain ⟨_, hgt, hlt_u, _⟩ := riderNextScenario_props Ω b z_u s_r z_r hne
    exact ⟨hgt, hlt_u.le⟩
  · exact ⟨hz, le_rfl⟩

private lemma no_inter_on_Ioo_riderNextEnd {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u) (s_r : S) {z_r : ℝ} (hz : z_r < z_u)
    {s : S} (hs : s ≠ s_r) {z : ℝ} (hz_mem : z ∈ Set.Ioo z_r (riderNextEnd Ω b z_u s_r z_r)) :
    affineLineEval (Ω s) (b s) z ≠ affineLineEval (Ω s_r) (b s_r) z := by
  intro heq
  have hω : Ω s ≠ Ω s_r := hgp.slope_ne_of_eval_eq hs heq
  have hz_eq : z = lineInterZ (Ω s) (b s) (Ω s_r) (b s_r) :=
    (affineLineEval_eq_iff_eq_lineInterZ hω (b s) (b s_r) z).mp heq
  have hlt_u : lineInterZ (Ω s) (b s) (Ω s_r) (b s_r) < z_u :=
    (hz_eq ▸ hz_mem.2).trans_le (riderNextEnd_bounds Ω b s_r hz).2
  have hgt_r : z_r < lineInterZ (Ω s) (b s) (Ω s_r) (b s_r) := hz_eq ▸ hz_mem.1
  have hne : (riderCandidates Ω b z_u s_r z_r).Nonempty :=
    ⟨s, (mem_riderCandidates_iff Ω b z_u s_r z_r s).mpr ⟨hω, hgt_r, hlt_u⟩⟩
  obtain ⟨_, _, _, hmin⟩ := riderNextScenario_props Ω b z_u s_r z_r hne
  have hle_z : riderNextEnd Ω b z_u s_r z_r ≤ z := by
    simp only [riderNextEnd, hne, ↓reduceDIte]; rw [hz_eq]; exact hmin s hω hgt_r
  exact (hz_mem.2.trans_le hle_z).false

private lemma strict_above_imp_on_no_inter {ω₁ b₁ ω₂ b₂ z₁ z₂ : ℝ}
    (hno : ∀ w ∈ Set.Icc (min z₁ z₂) (max z₁ z₂),
      affineLineEval ω₁ b₁ w ≠ affineLineEval ω₂ b₂ w)
    (hlt : affineLineEval ω₂ b₂ z₁ < affineLineEval ω₁ b₁ z₁) :
    affineLineEval ω₂ b₂ z₂ < affineLineEval ω₁ b₁ z₂ := by
  by_cases hω : ω₁ = ω₂
  · simp only [affineLineEval_apply, hω] at hlt ⊢; linarith
  · set z₀ := lineInterZ ω₁ b₁ ω₂ b₂
    have hz₀_out : z₀ < min z₁ z₂ ∨ max z₁ z₂ < z₀ := by
      by_contra! hin; exact hno z₀ hin (affineLineEval_lineInterZ hω b₁ b₂)
    have h₁ := affineLineEval_sub_eq_mul_sub_lineInterZ hω b₁ b₂ z₁
    have h₂ := affineLineEval_sub_eq_mul_sub_lineInterZ hω b₁ b₂ z₂
    have hsame : 0 < (z₁ - z₀) * (z₂ - z₀) := by
      rcases hz₀_out with h | h
      · exact mul_pos (by linarith [min_le_left z₁ z₂]) (by linarith [min_le_right z₁ z₂])
      · exact mul_pos_of_neg_of_neg
          (by linarith [le_max_left z₁ z₂]) (by linarith [le_max_right z₁ z₂])
    have hp1 : 0 < (ω₁ - ω₂) * (z₁ - z₀) := by linarith
    have hp2 : 0 < (ω₁ - ω₂) * (z₂ - z₀) := by
      rcases lt_or_gt_of_ne (sub_ne_zero.mpr hω) with hneg | hpos
      · exact mul_pos_of_neg_of_neg hneg (by nlinarith)
      · exact mul_pos hpos (by nlinarith)
    linarith

private lemma strict_above_iff_on_no_inter {ω₁ b₁ ω₂ b₂ z₁ z₂ : ℝ}
    (hno : ∀ w ∈ Set.Icc (min z₁ z₂) (max z₁ z₂),
      affineLineEval ω₁ b₁ w ≠ affineLineEval ω₂ b₂ w) :
    affineLineEval ω₂ b₂ z₁ < affineLineEval ω₁ b₁ z₁ ↔
      affineLineEval ω₂ b₂ z₂ < affineLineEval ω₁ b₁ z₂ :=
  ⟨strict_above_imp_on_no_inter hno, strict_above_imp_on_no_inter
    (by rw [min_comm, max_comm]; exact hno)⟩

private lemma upperLineScore_const_at_z_d {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u) (s₀ : S)
    {z : ℝ} (hz : z ∈ Set.Ioo z_d (riderNextEnd Ω b z_u s₀ z_d)) :
    upperLineScore Ω b (z, affineLineEval (Ω s₀) (b s₀) z) =
      upperLineScore Ω b (z_d, affineLineEval (Ω s₀) (b s₀) z_d) := by
  rw [upperLineScore_apply, upperLineScore_apply]; dsimp; congr 1; ext s
  simp only [Set.mem_ofPred]
  by_cases hs : s = s₀
  · subst hs; simp
  · refine (strict_above_iff_on_no_inter ?_).symm
    intro w hw
    rw [min_eq_left hz.1.le, max_eq_right hz.1.le] at hw
    rcases eq_or_lt_of_le hw.1 with rfl | hgt
    · exact fun heq ↦ hs (hgp.injective_eval_left heq)
    · exact no_inter_on_Ioo_riderNextEnd hgp s₀ hgp.lt hs ⟨hgt, hw.2.trans_lt hz.2⟩

private lemma upperLineScore_preserved_across_crossing {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u)
    {s_r : S} {z_r : ℝ} (hz_d : z_d ≤ z_r)
    (hne : (riderCandidates Ω b z_u s_r z_r).Nonempty) {k : ℕ}
    (hscore : ∀ w ∈ Set.Ioo z_r (riderNextEnd Ω b z_u s_r z_r),
      upperLineScore Ω b (w, affineLineEval (Ω s_r) (b s_r) w) + 1 = k)
    {z : ℝ}
    (hz : z ∈ Set.Ioo
      (lineInterZ (Ω (riderNextScenario Ω b z_u s_r z_r hne))
        (b (riderNextScenario Ω b z_u s_r z_r hne)) (Ω s_r) (b s_r))
      (riderNextEnd Ω b z_u (riderNextScenario Ω b z_u s_r z_r hne)
        (lineInterZ (Ω (riderNextScenario Ω b z_u s_r z_r hne))
          (b (riderNextScenario Ω b z_u s_r z_r hne)) (Ω s_r) (b s_r)))) :
    upperLineScore Ω b
      (z, affineLineEval (Ω (riderNextScenario Ω b z_u s_r z_r hne))
        (b (riderNextScenario Ω b z_u s_r z_r hne)) z) + 1 = k := by
  classical
  obtain ⟨hω, hgt, hlt_u, _⟩ := riderNextScenario_props Ω b z_u s_r z_r hne
  set s_next := riderNextScenario Ω b z_u s_r z_r hne
  set z_next := lineInterZ (Ω s_next) (b s_next) (Ω s_r) (b s_r)
  have h_end_r : riderNextEnd Ω b z_u s_r z_r = z_next := by
    simp [riderNextEnd, hne, s_next, z_next]
  have hs_ne : s_next ≠ s_r := fun heq ↦ hω (congrArg Ω heq)
  have heval_eq := affineLineEval_lineInterZ hω (b s_next) (b s_r)
  have hz_next_Ioc : z_next ∈ Set.Ioc z_d z_u := ⟨hz_d.trans_lt hgt, hlt_u.le⟩
  let z_mid := (z_r + z_next) / 2
  have hz_mid_lt : z_r < z_mid ∧ z_mid < z_next :=
    ⟨by dsimp [z_mid]; linarith, by dsimp [z_mid]; linarith⟩
  have hz_mid : z_mid ∈ Set.Ioo z_r (riderNextEnd Ω b z_u s_r z_r) := by
    rw [h_end_r]; exact hz_mid_lt
  suffices heq_score : upperLineScore Ω b (z, affineLineEval (Ω s_next) (b s_next) z) =
      upperLineScore Ω b (z_mid, affineLineEval (Ω s_r) (b s_r) z_mid) by
    rw [heq_score]; exact hscore z_mid hz_mid
  rw [upperLineScore_apply, upperLineScore_apply]; dsimp
  let σ : S ≃ S := Equiv.swap s_r s_next
  have hswap_iff : ∀ s : S,
      affineLineEval (Ω s_next) (b s_next) z < affineLineEval (Ω (σ s)) (b (σ s)) z ↔
        affineLineEval (Ω s_r) (b s_r) z_mid < affineLineEval (Ω s) (b s) z_mid := by
    intro s
    by_cases hsr : s = s_r
    · subst hsr; simp [σ]
    · by_cases hsn : s = s_next
      · subst hsn
        rw [show σ s_next = s_r from Equiv.swap_apply_right s_r s_next]
        have h1 := affineLineEval_sub_eq_mul_sub_lineInterZ hω (b s_next) (b s_r) z_mid
        have h2 := affineLineEval_sub_eq_mul_sub_lineInterZ hω (b s_next) (b s_r) z
        have hneg : z_mid - z_next < 0 := by linarith [hz_mid_lt.2]
        have hpos : 0 < z - z_next := by linarith [hz.1]
        constructor <;> intro h
        · have : Ω s_next - Ω s_r < 0 := by nlinarith
          nlinarith
        · have : Ω s_next - Ω s_r < 0 := by nlinarith
          nlinarith
      · rw [show σ s = s from Equiv.swap_apply_of_ne_of_ne hsr hsn]
        have hnot_cross : affineLineEval (Ω s) (b s) z_next ≠
            affineLineEval (Ω s_r) (b s_r) z_next := fun heq_s ↦
          hgp.2.2 s_r s_next s hs_ne.symm (Ne.symm hsr) (Ne.symm hsn) z_next hz_next_Ioc
            ⟨heval_eq.symm, heq_s.symm⟩
        have hleft : affineLineEval (Ω s_r) (b s_r) z_mid < affineLineEval (Ω s) (b s) z_mid ↔
            affineLineEval (Ω s_r) (b s_r) z_next < affineLineEval (Ω s) (b s) z_next := by
          refine strict_above_iff_on_no_inter fun w hw ↦ ?_
          rw [min_eq_left hz_mid_lt.2.le, max_eq_right hz_mid_lt.2.le] at hw
          rcases eq_or_lt_of_le hw.2 with rfl | hlt_w
          · exact hnot_cross
          · exact no_inter_on_Ioo_riderNextEnd hgp s_r (hgt.trans hlt_u) hsr
              ⟨hz_mid_lt.1.trans_le hw.1, h_end_r ▸ hlt_w⟩
        have hright :
            affineLineEval (Ω s_next) (b s_next) z_next < affineLineEval (Ω s) (b s) z_next ↔
              affineLineEval (Ω s_next) (b s_next) z < affineLineEval (Ω s) (b s) z := by
          refine strict_above_iff_on_no_inter fun w hw ↦ ?_
          rw [min_eq_left hz.1.le, max_eq_right hz.1.le] at hw
          rcases eq_or_lt_of_le hw.1 with rfl | hgt_w
          · exact heval_eq.symm ▸ hnot_cross
          · exact no_inter_on_Ioo_riderNextEnd hgp s_next hlt_u hsn ⟨hgt_w, hw.2.trans_lt hz.2⟩
        rw [← hright, heval_eq, ← hleft]
  let A_left : Set S :=
    {s : S | affineLineEval (Ω s_r) (b s_r) z_mid < affineLineEval (Ω s) (b s) z_mid}
  let A_right : Set S :=
    {s : S | affineLineEval (Ω s_next) (b s_next) z < affineLineEval (Ω s) (b s) z}
  have himg : σ '' A_left = A_right := by
    ext t; simp only [Set.mem_image, A_left, A_right, Set.mem_ofPred]
    exact ⟨fun ⟨s, hs, hst⟩ ↦ hst ▸ (hswap_iff s).mpr hs,
      fun ht ↦ ⟨σ t, (hswap_iff (σ t)).mp (by simpa [σ] using ht), by simp [σ]⟩⟩
  change A_right.ncard = A_left.ncard
  rw [← himg, Set.ncard_image_of_injective A_left σ.injective]

private lemma riderLoop_getLast?_fst (Ω b : S → ℝ) (z_u : ℝ) (s_r : S) (z_r : ℝ) :
    Option.map Prod.fst (riderLoop Ω b z_u s_r z_r).getLast? = some z_u := by
  generalize hcard : (remainingCrossings Ω b z_r z_u).card = n
  induction n using Nat.strong_induction_on generalizing s_r z_r with
  | _ n ih =>
    rw [riderLoop]
    classical
    split_ifs with hne
    · set s_next := riderNextScenario Ω b z_u s_r z_r hne
      set z_next := lineInterZ (Ω s_next) (b s_next) (Ω s_r) (b s_r)
      have hlt_card : (remainingCrossings Ω b z_next z_u).card < n :=
        hcard ▸ card_remainingCrossings_lt Ω b z_u s_r z_r hne
      rw [List.getLast?_cons_of_ne_nil (riderLoop_ne_nil Ω b z_u s_next z_next)]
      exact ih _ hlt_card s_next z_next rfl
    · simp

private lemma riderLoop_isChain_fst_lt (Ω b : S → ℝ) {z_u : ℝ} (s_r : S) {z_r : ℝ}
    (hz : z_r < z_u) (t_r : ℝ) :
    List.IsChain (fun p q ↦ p.1 < q.1) ((z_r, t_r) :: riderLoop Ω b z_u s_r z_r) := by
  generalize hcard : (remainingCrossings Ω b z_r z_u).card = n
  induction n using Nat.strong_induction_on generalizing s_r z_r t_r with
  | _ n ih =>
    rw [riderLoop]
    classical
    split_ifs with hne
    · obtain ⟨_, hgt, hlt_u, _⟩ := riderNextScenario_props Ω b z_u s_r z_r hne
      set s_next := riderNextScenario Ω b z_u s_r z_r hne
      set z_next := lineInterZ (Ω s_next) (b s_next) (Ω s_r) (b s_r)
      have hlt_card : (remainingCrossings Ω b z_next z_u).card < n :=
        hcard ▸ card_remainingCrossings_lt Ω b z_u s_r z_r hne
      rw [List.isChain_cons]
      refine ⟨?_, ih _ hlt_card s_next hlt_u _ rfl⟩
      intro y hy; rw [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      rw [← hy]; exact hgt
    · exact List.isChain_pair.mpr hz

private lemma isChain_rel_getElem {α : Type*} {R : α → α → Prop} :
    ∀ {L : List α}, List.IsChain R L → ∀ (r : ℕ) (hr : r + 1 < L.length), R L[r] L[r + 1]
  | [], _, _, hr => by simp at hr
  | [_], _, _, hr => by simp at hr
  | a :: b :: rest, hchain, 0, _ => by
      have h := (List.isChain_cons.mp hchain).1
      exact h b (by simp)
  | _ :: b :: rest, hchain, r + 1, hr =>
      isChain_rel_getElem (List.isChain_cons.mp hchain).2 r (Nat.lt_of_succ_lt_succ hr)

private lemma riderLoop_segment_exact {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S)
    (s_r : S) {z_r : ℝ} (hz_d : z_d ≤ z_r) (hz_u : z_r < z_u)
    (hscore : ∀ w ∈ Set.Ioo z_r (riderNextEnd Ω b z_u s_r z_r),
      upperLineScore Ω b (w, affineLineEval (Ω s_r) (b s_r) w) + 1 = k)
    (idx : ℕ)
    (hidx : idx + 1 < ((z_r, affineLineEval (Ω s_r) (b s_r) z_r) ::
      riderLoop Ω b z_u s_r z_r).length) :
    ∃ s : S,
      ((z_r, affineLineEval (Ω s_r) (b s_r) z_r) :: riderLoop Ω b z_u s_r z_r)[idx].2 =
        affineLineEval (Ω s) (b s)
          ((z_r, affineLineEval (Ω s_r) (b s_r) z_r) :: riderLoop Ω b z_u s_r z_r)[idx].1 ∧
      ((z_r, affineLineEval (Ω s_r) (b s_r) z_r) :: riderLoop Ω b z_u s_r z_r)[idx + 1].2 =
        affineLineEval (Ω s) (b s)
          ((z_r, affineLineEval (Ω s_r) (b s_r) z_r) :: riderLoop Ω b z_u s_r z_r)[idx + 1].1 ∧
      ∀ z ∈ Set.Icc
        ((z_r, affineLineEval (Ω s_r) (b s_r) z_r) :: riderLoop Ω b z_u s_r z_r)[idx].1
        ((z_r, affineLineEval (Ω s_r) (b s_r) z_r) :: riderLoop Ω b z_u s_r z_r)[idx + 1].1,
        kUpperEnvelopeFun Ω b k z = affineLineEval (Ω s) (b s) z := by
  generalize hcard : (remainingCrossings Ω b z_r z_u).card = n
  induction n using Nat.strong_induction_on generalizing s_r z_r idx with
  | _ n ih =>
    have hsegment0 :
        ∀ z ∈ Set.Icc z_r (riderNextEnd Ω b z_u s_r z_r),
          kUpperEnvelopeFun Ω b k z = affineLineEval (Ω s_r) (b s_r) z := by
      have hopen : Set.Ioo z_r (riderNextEnd Ω b z_u s_r z_r) ⊆
          {w : ℝ | kUpperEnvelopeFun Ω b k w = affineLineEval (Ω s_r) (b s_r) w} := fun w hw ↦
        (eq_kUpperEnvelopeFun_of_upperLineScore Ω b hk1 hk2
          ((pointBelongsToLineFamily_iff Ω b _).mpr ⟨s_r, rfl⟩) (hscore w hw)).symm
      have hcl := (closure_Ioo (riderNextEnd_bounds Ω b s_r hz_u).1.ne).symm
      intro z hz
      exact closure_minimal hopen
        (isClosed_eq (continuous_kUpperEnvelopeFun Ω b k)
          (continuous_affineLineEval (Ω s_r) (b s_r))) (hcl ▸ hz)
    have hloop_eq : riderLoop Ω b z_u s_r z_r =
        if hne : (riderCandidates Ω b z_u s_r z_r).Nonempty then
          let s_next := riderNextScenario Ω b z_u s_r z_r hne
          let z_next := lineInterZ (Ω s_next) (b s_next) (Ω s_r) (b s_r)
          (z_next, affineLineEval (Ω s_r) (b s_r) z_next) :: riderLoop Ω b z_u s_next z_next
        else
          [(z_u, affineLineEval (Ω s_r) (b s_r) z_u)] := by rw [riderLoop]
    cases idx with
    | zero =>
      classical
      refine ⟨s_r, rfl, ?_, ?_⟩
      · split_ifs at hloop_eq with hne <;> simp [hloop_eq]
      · have hp1 : ((z_r, affineLineEval (Ω s_r) (b s_r) z_r) ::
            riderLoop Ω b z_u s_r z_r)[1].1 = riderNextEnd Ω b z_u s_r z_r := by
          split_ifs at hloop_eq with hne <;> simp [hloop_eq, riderNextEnd, hne]
        change ∀ z ∈ Set.Icc z_r ((z_r, affineLineEval (Ω s_r) (b s_r) z_r) ::
            riderLoop Ω b z_u s_r z_r)[1].1,
          kUpperEnvelopeFun Ω b k z = affineLineEval (Ω s_r) (b s_r) z
        rw [hp1]; exact hsegment0
    | succ j =>
      classical
      split_ifs at hloop_eq with hne
      · dsimp only at hloop_eq
        obtain ⟨hω, hgt, hlt_u, _⟩ := riderNextScenario_props Ω b z_u s_r z_r hne
        set s_next := riderNextScenario Ω b z_u s_r z_r hne
        set z_next := lineInterZ (Ω s_next) (b s_next) (Ω s_r) (b s_r)
        have hlt_card : (remainingCrossings Ω b z_next z_u).card < n :=
          hcard ▸ card_remainingCrossings_lt Ω b z_u s_r z_r hne
        have heval_eq : affineLineEval (Ω s_r) (b s_r) z_next =
            affineLineEval (Ω s_next) (b s_next) z_next :=
          (affineLineEval_lineInterZ hω (b s_next) (b s_r)).symm
        have htail_eq : riderLoop Ω b z_u s_r z_r =
            (z_next, affineLineEval (Ω s_next) (b s_next) z_next) ::
              riderLoop Ω b z_u s_next z_next := by
          rw [hloop_eq, heval_eq]
        have hj_lt : j + 1 < ((z_next, affineLineEval (Ω s_next) (b s_next) z_next) ::
            riderLoop Ω b z_u s_next z_next).length := by
          rw [List.length_cons, htail_eq] at hidx
          exact Nat.lt_of_succ_lt_succ hidx
        obtain ⟨s, hs1, hs2, hseg⟩ := ih _ hlt_card s_next (hz_d.trans hgt.le) hlt_u
          (fun w hw ↦ upperLineScore_preserved_across_crossing hgp hz_d hne hscore hw)
          j hj_lt rfl
        simp only [List.getElem_cons_succ, htail_eq]
        exact ⟨s, hs1, hs2, hseg⟩
      · rw [List.length_cons, hloop_eq] at hidx
        simp at hidx

private lemma riderVertices_eq_cons_of_generalPosition {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) :
    ∃ s₀ : S, upperLineScore Ω b (z_d, affineLineEval (Ω s₀) (b s₀) z_d) + 1 = k ∧
      affineLineEval (Ω s₀) (b s₀) z_d = kUpperEnvelopeFun Ω b k z_d ∧
      riderVertices Ω b k z_d z_u =
        (z_d, affineLineEval (Ω s₀) (b s₀) z_d) :: riderLoop Ω b z_u s₀ z_d := by
  classical
  obtain ⟨s_env, hs_env⟩ := exists_eq_kUpperEnvelopeFun Ω b hk1 hk2 z_d
  have hscore_env : upperLineScore Ω b (z_d, affineLineEval (Ω s_env) (b s_env) z_d) + 1 = k := by
    rw [← hs_env]
    exact upperLineScore_kUpperEnvelopeFun_of_injective_eval Ω b hk1 hk2 hgp.injective_eval_left
  let init := Finset.univ.filter fun s : S ↦
    upperLineScore Ω b (z_d, affineLineEval (Ω s) (b s) z_d) + 1 = k
  have hinit : init.Nonempty := ⟨s_env, Finset.mem_filter.mpr ⟨Finset.mem_univ s_env, hscore_env⟩⟩
  let s₀ := hinit.choose
  have hs₀_score : upperLineScore Ω b (z_d, affineLineEval (Ω s₀) (b s₀) z_d) + 1 = k :=
    (Finset.mem_filter.mp hinit.choose_spec).2
  have hs₀_eval : affineLineEval (Ω s₀) (b s₀) z_d = kUpperEnvelopeFun Ω b k z_d :=
    eq_kUpperEnvelopeFun_of_upperLineScore Ω b hk1 hk2
      ((pointBelongsToLineFamily_iff Ω b _).mpr ⟨s₀, rfl⟩) hs₀_score
  refine ⟨s₀, hs₀_score, hs₀_eval, ?_⟩
  rw [riderVertices_def]; dsimp only
  split_ifs with h
  · rfl
  · exact (h hinit).elim

/-- Under `LinesInGeneralPositionOn Ω b z_d z_u` and `1 ≤ k ≤ Fintype.card S`, `riderVertices`
contains at least two vertices. -/
theorem two_le_length_riderVertices {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) :
    2 ≤ (riderVertices Ω b k z_d z_u).length := by
  obtain ⟨s₀, _, _, heq⟩ := riderVertices_eq_cons_of_generalPosition hgp hk1 hk2
  have hpos := List.length_pos_iff.mpr (riderLoop_ne_nil Ω b z_u s₀ z_d)
  rw [heq, List.length_cons]; omega

theorem riderVertices_ne_nil {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) :
    riderVertices Ω b k z_d z_u ≠ [] := by
  have := two_le_length_riderVertices hgp hk1 hk2
  exact List.length_pos_iff.mp (by omega)

/-- The initial vertex of `riderVertices Ω b k z_d z_u` is
`(z_d, kUpperEnvelopeFun Ω b k z_d)`. -/
theorem riderVertices_getElem_zero {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) :
    (riderVertices Ω b k z_d z_u)[0]'(by
      have := two_le_length_riderVertices hgp hk1 hk2; omega) =
      (z_d, kUpperEnvelopeFun Ω b k z_d) := by
  obtain ⟨s₀, _, hs₀_eval, heq⟩ := riderVertices_eq_cons_of_generalPosition hgp hk1 hk2
  simp only [heq, List.getElem_cons_zero, hs₀_eval]

theorem riderVertices_head_fst {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) :
    ((riderVertices Ω b k z_d z_u).head (riderVertices_ne_nil hgp hk1 hk2)).1 = z_d := by
  obtain ⟨s₀, _, _, heq⟩ := riderVertices_eq_cons_of_generalPosition hgp hk1 hk2
  simp [heq]

/-- The final vertex of `riderVertices Ω b k z_d z_u` has horizontal coordinate `z_u`. -/
theorem riderVertices_getLast_fst {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) :
    ((riderVertices Ω b k z_d z_u).getLast (riderVertices_ne_nil hgp hk1 hk2)).1 = z_u := by
  obtain ⟨s₀, _, _, heq⟩ := riderVertices_eq_cons_of_generalPosition hgp hk1 hk2
  have hopt : Option.map Prod.fst (riderVertices Ω b k z_d z_u).getLast? = some z_u := by
    rw [heq, List.getLast?_cons_of_ne_nil (riderLoop_ne_nil Ω b z_u s₀ z_d)]
    exact riderLoop_getLast?_fst Ω b z_u s₀ z_d
  rw [List.getLast?_eq_some_getLast (riderVertices_ne_nil hgp hk1 hk2)] at hopt
  exact Option.some.inj hopt

/-- The vertices produced by `riderVertices Ω b k z_d z_u` have strictly increasing horizontal
coordinates `z^0 < z^1 < ... < z^R`. -/
theorem riderVertices_isChain_fst_lt {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) :
    List.IsChain (fun p q ↦ p.1 < q.1) (riderVertices Ω b k z_d z_u) := by
  obtain ⟨s₀, _, _, heq⟩ := riderVertices_eq_cons_of_generalPosition hgp hk1 hk2
  rw [heq]; exact riderLoop_isChain_fst_lt Ω b s₀ hgp.lt _

theorem riderVertices_fst_lt_succ {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S)
    {r : ℕ} (hr : r + 1 < (riderVertices Ω b k z_d z_u).length) :
    (riderVertices Ω b k z_d z_u)[r].1 < (riderVertices Ω b k z_d z_u)[r + 1].1 :=
  isChain_rel_getElem (riderVertices_isChain_fst_lt hgp hk1 hk2) r hr

/-- On every consecutive segment `[(z^r, t^r), (z^{r+1}, t^{r+1})]` of `riderVertices`, there is a
scenario line `s : S` containing both endpoints and coinciding with `kUpperEnvelopeFun Ω b k` on
`[z^r, z^{r+1}]`. -/
theorem exists_line_on_riderSegment {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S)
    {r : ℕ} (hr : r + 1 < (riderVertices Ω b k z_d z_u).length) :
    let p := (riderVertices Ω b k z_d z_u)[r]
    let q := (riderVertices Ω b k z_d z_u)[r + 1]
    ∃ s : S,
      p.2 = affineLineEval (Ω s) (b s) p.1 ∧
      q.2 = affineLineEval (Ω s) (b s) q.1 ∧
      ∀ z ∈ Set.Icc p.1 q.1, kUpperEnvelopeFun Ω b k z = affineLineEval (Ω s) (b s) z := by
  dsimp only
  obtain ⟨s₀, hs₀_score, _, heq⟩ := riderVertices_eq_cons_of_generalPosition hgp hk1 hk2
  have hscore_init : ∀ w ∈ Set.Ioo z_d (riderNextEnd Ω b z_u s₀ z_d),
      upperLineScore Ω b (w, affineLineEval (Ω s₀) (b s₀) w) + 1 = k := fun w hw ↦ by
    rw [upperLineScore_const_at_z_d hgp s₀ hw]; exact hs₀_score
  have hseg := riderLoop_segment_exact hgp hk1 hk2 s₀ le_rfl hgp.lt hscore_init r (heq ▸ hr)
  simpa [heq] using hseg

/-- Piecewise-linear exactness of Algorithm 2 (`riderVertices`): on every consecutive segment
`[(z^r, t^r), (z^{r+1}, t^{r+1})]` of `riderVertices Ω b k z_d z_u`, `kUpperEnvelopeFun Ω b k`
equals the linear interpolant `t^r + ((t^{r+1} - t^r) / (z^{r+1} - z^r)) * (z - z^r)`. -/
theorem kUpperEnvelopeFun_eq_secant_on_riderSegment {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S)
    {r : ℕ} (hr : r + 1 < (riderVertices Ω b k z_d z_u).length)
    {z : ℝ} (hz : z ∈ Set.Icc (riderVertices Ω b k z_d z_u)[r].1
      (riderVertices Ω b k z_d z_u)[r + 1].1) :
    let p := (riderVertices Ω b k z_d z_u)[r]
    let q := (riderVertices Ω b k z_d z_u)[r + 1]
    kUpperEnvelopeFun Ω b k z = p.2 + ((q.2 - p.2) / (q.1 - p.1)) * (z - p.1) := by
  dsimp only
  obtain ⟨s, hp_eval, hq_eval, hseg⟩ := exists_line_on_riderSegment hgp hk1 hk2 hr
  have hpq_ne : (riderVertices Ω b k z_d z_u)[r + 1].1 -
      (riderVertices Ω b k z_d z_u)[r].1 ≠ 0 :=
    sub_ne_zero.mpr (riderVertices_fst_lt_succ hgp hk1 hk2 hr).ne'
  rw [hseg z hz, hp_eval, hq_eval]
  simp only [affineLineEval_apply]
  field_simp; ring

/-- Every vertex `(z^r, t^r)` of `riderVertices Ω b k z_d z_u` evaluates `kUpperEnvelopeFun Ω b k`
exactly: `t^r = kUpperEnvelopeFun Ω b k z^r`. -/
theorem snd_eq_kUpperEnvelopeFun_of_mem_riderVertices {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S)
    {pt : ℝ × ℝ} (hpt : pt ∈ riderVertices Ω b k z_d z_u) :
    pt.2 = kUpperEnvelopeFun Ω b k pt.1 := by
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hpt
  have hlen := two_le_length_riderVertices hgp hk1 hk2
  rcases lt_or_ge (idx + 1) (riderVertices Ω b k z_d z_u).length with hlt | hge
  · obtain ⟨s, hp_eval, _, hseg⟩ := exists_line_on_riderSegment hgp hk1 hk2 hlt
    rw [hp_eval, ← hseg _ ⟨le_rfl, (riderVertices_fst_lt_succ hgp hk1 hk2 hlt).le⟩]
  · let prev := (riderVertices Ω b k z_d z_u).length - 2
    have hprev : prev + 1 < (riderVertices Ω b k z_d z_u).length := by omega
    have hprev_succ : prev + 1 = idx := by omega
    obtain ⟨s, _, hq_eval, hseg⟩ := exists_line_on_riderSegment hgp hk1 hk2 hprev
    have hq_eq :
        (riderVertices Ω b k z_d z_u)[prev + 1] = (riderVertices Ω b k z_d z_u)[idx] := by
      simp [hprev_succ]
    rw [← hq_eq, hq_eval, ← hseg _ ⟨(riderVertices_fst_lt_succ hgp hk1 hk2 hprev).le, le_rfl⟩]

/-- The final vertex of `riderVertices Ω b k z_d z_u` is `(z_u, kUpperEnvelopeFun Ω b k z_u)`. -/
theorem riderVertices_getLast_eq {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S) :
    (riderVertices Ω b k z_d z_u).getLast (riderVertices_ne_nil hgp hk1 hk2) =
      (z_u, kUpperEnvelopeFun Ω b k z_u) := by
  have hfst := riderVertices_getLast_fst hgp hk1 hk2
  have hsnd := snd_eq_kUpperEnvelopeFun_of_mem_riderVertices hgp hk1 hk2
    (List.getLast_mem (riderVertices_ne_nil hgp hk1 hk2))
  exact Prod.ext hfst (hsnd.trans (congrArg _ hfst))

private lemma exists_segment_of_isChain_lt :
    ∀ (L : List (ℝ × ℝ)) (h2 : 2 ≤ L.length)
      (_hchain : List.IsChain (fun p q ↦ p.1 < q.1) L)
      {z : ℝ}, L[0].1 ≤ z → z ≤ (L.getLast (List.length_pos_iff.mp (by omega))).1 →
      ∃ r : ℕ, ∃ hr : r + 1 < L.length, z ∈ Set.Icc L[r].1 L[r + 1].1
  | [], h2, _, _, _, _ => by simp at h2
  | [_], h2, _, _, _, _ => by simp at h2
  | [_, _], _, _, _, hp, hq => ⟨0, by simp, hp, hq⟩
  | _ :: q :: s :: rest, _, hchain, z, hp, hlast => by
      rcases le_or_gt z q.1 with hzq | hqz
      · exact ⟨0, by simp, hp, hzq⟩
      · obtain ⟨r, hr, hmem⟩ := exists_segment_of_isChain_lt (q :: s :: rest) (by simp)
          (List.isChain_cons.mp hchain).2 hqz.le (by simpa using hlast)
        exact ⟨r + 1, Nat.add_lt_add_right hr 1, hmem⟩

/-- Global piecewise-linear representation on `[z_d, z_u]`: every `z ∈ Set.Icc z_d z_u` belongs to
a consecutive segment `[(z^r, t^r), (z^{r+1}, t^{r+1})]` of `riderVertices Ω b k z_d z_u` on which
`kUpperEnvelopeFun Ω b k z` equals the linear secant. -/
theorem exists_riderSegment_kUpperEnvelopeFun_eq {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S)
    {z : ℝ} (hz : z ∈ Set.Icc z_d z_u) :
    ∃ r : ℕ, ∃ hr : r + 1 < (riderVertices Ω b k z_d z_u).length,
      let p := (riderVertices Ω b k z_d z_u)[r]
      let q := (riderVertices Ω b k z_d z_u)[r + 1]
      z ∈ Set.Icc p.1 q.1 ∧
        kUpperEnvelopeFun Ω b k z = p.2 + ((q.2 - p.2) / (q.1 - p.1)) * (z - p.1) := by
  have h2 := two_le_length_riderVertices hgp hk1 hk2
  have hz0 : (riderVertices Ω b k z_d z_u)[0].1 ≤ z := by
    rw [riderVertices_getElem_zero hgp hk1 hk2]; exact hz.1
  have hzu :
      z ≤ ((riderVertices Ω b k z_d z_u).getLast (riderVertices_ne_nil hgp hk1 hk2)).1 := by
    rw [riderVertices_getLast_fst hgp hk1 hk2]; exact hz.2
  obtain ⟨r, hr, hmem⟩ := exists_segment_of_isChain_lt (riderVertices Ω b k z_d z_u) h2
    (riderVertices_isChain_fst_lt hgp hk1 hk2) hz0 hzu
  exact ⟨r, hr, hmem, kUpperEnvelopeFun_eq_secant_on_riderSegment hgp hk1 hk2 hr hmem⟩

/-- Every vertex produced by `riderVertices Ω b k z_d z_u` has horizontal coordinate in
`Set.Icc z_d z_u`. -/
theorem fst_mem_Icc_of_mem_riderVertices {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S)
    {pt : ℝ × ℝ} (hpt : pt ∈ riderVertices Ω b k z_d z_u) :
    pt.1 ∈ Set.Icc z_d z_u := by
  have hchain := riderVertices_isChain_fst_lt hgp hk1 hk2
  have hne := riderVertices_ne_nil hgp hk1 hk2
  refine ⟨?_, ?_⟩
  · have := List.IsChain.induction (fun q : ℝ × ℝ ↦ z_d ≤ q.1) _ hchain
      (fun _ _ hlt hle ↦ hle.trans hlt.le) (fun _ ↦ by rw [riderVertices_head_fst hgp hk1 hk2])
    exact this pt hpt
  · have := List.IsChain.backwards_induction (fun q : ℝ × ℝ ↦ q.1 ≤ z_u) _ hchain
      (fun _ _ hlt hle ↦ hlt.le.trans hle) (fun _ ↦ by rw [riderVertices_getLast_fst hgp hk1 hk2])
    exact this pt hpt

/-- Every vertex produced by `riderVertices Ω b k z_d z_u` belongs to the geometric `k`-upper
envelope `kUpperEnvelopeSet Ω b k`. -/
theorem mem_kUpperEnvelopeSet_of_mem_riderVertices {Ω b : S → ℝ} {z_d z_u : ℝ}
    (hgp : LinesInGeneralPositionOn Ω b z_d z_u)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card S)
    {pt : ℝ × ℝ} (hpt : pt ∈ riderVertices Ω b k z_d z_u) :
    pt ∈ kUpperEnvelopeSet Ω b k := by
  rw [mem_kUpperEnvelopeSet_iff_eq_kUpperEnvelopeFun Ω b hgp.injective_lines hk1 hk2]
  exact snd_eq_kUpperEnvelopeFun_of_mem_riderVertices hgp hk1 hk2 hpt

end RiderAlgorithm

/-! ### 5. Concrete Non-Vacuity and Non-Convexity Witness -/

/-- Three-line arrangement on `[0, 4]` satisfying `LinesInGeneralPositionOn` whose `2`-upper
envelope `U^2(z) = median(z, -z + 3, 1)` is non-convex (`arXiv.tex`, line 306). -/
theorem exists_linesInGeneralPositionOn_nonconvex_kUpperEnvelopeFun :
    ∃ (Ω b : Fin 3 → ℝ),
      LinesInGeneralPositionOn Ω b 0 4 ∧
        2 ≤ (riderVertices Ω b 2 0 4).length ∧
        ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 4) (kUpperEnvelopeFun Ω b 2) := by
  let Ω : Fin 3 → ℝ := ![1, -1, 0]
  let b : Fin 3 → ℝ := ![0, -3, -1]
  have hgp : LinesInGeneralPositionOn Ω b 0 4 := by
    rw [linesInGeneralPositionOn_iff]
    refine ⟨by norm_num, fun i j hij ↦ ?_, fun i j l hij hil hjl z _ ⟨h1, h2⟩ ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [Ω, b, affineLineEval_apply] at hij ⊢
    · fin_cases i <;> fin_cases j <;> fin_cases l <;>
        simp only [ne_eq, not_true_eq_false] at hij hil hjl
      all_goals simp [Ω, b, affineLineEval_apply] at h1 h2; linarith
  refine ⟨Ω, b, hgp, two_le_length_riderVertices hgp (by decide) (by simp), fun hconv ↦ ?_⟩
  have hpair : ({0, 1} : Set (Fin 3)).ncard = 2 := Set.ncard_pair (by decide)
  have hval1 : kUpperEnvelopeFun Ω b 2 1 = 1 := by
    apply le_antisymm
    · rw [kUpperEnvelopeFun_le_iff Ω b (by decide) (by simp) 1 1]
      have hsub : {s : Fin 3 | 1 < affineLineEval (Ω s) (b s) 1} ⊆ {(1 : Fin 3)} := by
        intro s hs; fin_cases s <;> simp [Ω, b, affineLineEval_apply] at hs ⊢
      exact (Set.ncard_le_ncard hsub).trans_lt (by simp)
    · rw [le_kUpperEnvelopeFun_iff Ω b (by decide) (by simp) 1 1]
      refine hpair.symm.le.trans (Set.ncard_le_ncard fun s hs ↦ ?_)
      rcases hs with rfl | rfl <;> norm_num [Ω, b, affineLineEval_apply]
  have hval2 : kUpperEnvelopeFun Ω b 2 2 = 1 := by
    apply le_antisymm
    · rw [kUpperEnvelopeFun_le_iff Ω b (by decide) (by simp) 2 1]
      have hsub : {s : Fin 3 | 1 < affineLineEval (Ω s) (b s) 2} ⊆ {(0 : Fin 3)} := by
        intro s hs; fin_cases s
        · rfl
        all_goals norm_num [Ω, b, affineLineEval_apply] at hs
      exact (Set.ncard_le_ncard hsub).trans_lt (by simp)
    · rw [le_kUpperEnvelopeFun_iff Ω b (by decide) (by simp) 2 1]
      refine hpair.symm.le.trans (Set.ncard_le_ncard fun s hs ↦ ?_)
      rcases hs with rfl | rfl <;> norm_num [Ω, b, affineLineEval_apply]
  have hval_mid : (3 / 2 : ℝ) ≤ kUpperEnvelopeFun Ω b 2 (3 / 2) := by
    rw [le_kUpperEnvelopeFun_iff Ω b (by decide) (by simp) (3 / 2) (3 / 2)]
    refine hpair.symm.le.trans (Set.ncard_le_ncard fun s hs ↦ ?_)
    rcases hs with rfl | rfl <;> simp [Ω, b, affineLineEval_apply]
  have hmid := hconv.2 (by norm_num : (1 : ℝ) ∈ Set.Icc 0 4) (by norm_num : (2 : ℝ) ∈ Set.Icc 0 4)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * 1 + (1 / 2) * 2 = 3 / 2 by ring, hval1, hval2] at hmid
  linarith

end Papers.arxiv_2205_03370
