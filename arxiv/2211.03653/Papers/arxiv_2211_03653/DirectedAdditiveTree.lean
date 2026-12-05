module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianlorenzo D'Angelo, Esmaeil Delfaraz,
   "Approximation algorithms for Node-weighted Steiner Problems: Digraphs with Additive Prizes
   and Graphs with Submodular Prizes", arXiv:2211.03653, https://arxiv.org/abs/2211.03653.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_03653.DirectedSteinerTree
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5: Directed Rooted Additive Tree Problems (`arXiv:2211.03653`)

Under standard Lean axioms, this module formalizes Section 3.1 (`Summary-Contribution.tex:83-91`)
and Section 5 (`DRAT+QDRAT.tex:1-252`) of Gianlorenzo D'Angelo and Esmaeil Delfaraz
(`arXiv:2211.03653`) for **Budgeted Directed Rooted Additive Tree (`B-DRAT`)** and **Quota Directed
Rooted Additive Tree (`Q-DRAT`)**:

* `lmAdditiveLPOptimality`, `qdrat_lp_le_opt`, `bdrat_opt_le_lp`: Lemma 5.1
  (`\label{lmAdditiveLPOtimpality}`, `DRAT+QDRAT.tex:71-87`).
* `clBoundXv`: Claim 5.1 (`\label{clBoundXv}`, `DRAT+QDRAT.tex:127-147`).
* `thSpanning_Sz`: Lemma 5.2 (`\label{thSpanning-Sz}`, `DRAT+QDRAT.tex:107-170`).
* `th_tree_ratio`: Theorem 5.1 (`\label{th:tree-ratio}`, `DRAT+QDRAT.tex:93-95, 173-196`).
* `coTrimmingProcess` and `lmBateniTrimmingProcess`: Lemma 5.4 and
  Lemma 5.3 (`\label{lmBateniTrimmingProcess}`, `DRAT+QDRAT.tex:231-242`).
* `thDQuotaTree` and `thMainDBudget`: Theorem 3.3 (`\label{thDQuotaTree}`,
  `Summary-Contribution.tex:89-91`, `DRAT+QDRAT.tex:218-219`) and Theorem 3.2
  (`\label{thMainDBudget}`, `Summary-Contribution.tex:83-85`, `DRAT+QDRAT.tex:248-251`), paired
  with intended-domain joint-hypothesis witness `drat_nonvacuous_fin4`.
-/

public section

namespace Papers.arxiv_2211_03653

open PaperLib

section LPOptimalityAndThresholds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma 5.1 (`\label{lmAdditiveLPOtimpality}`, `DRAT+QDRAT.tex:71-78`)**: if an out-tree `T`
rooted at `r` in `D` satisfies `c(T) ≤ B` and `Q ≤ p(T)`, then there exists a feasible solution
`(x, f)` for `(Const-DRAT)` (`\eqref{lpDBudgetQuotaAdditive}`). -/
theorem lmAdditiveLPOptimality {D : _root_.Digraph V} {r : V} {c p : V → ℝ} {B Q : ℝ}
    (T : Digraph.OutSubtree D r) (hcT : T.weight c ≤ B) (hpT : Q ≤ T.weight p) :
    ∃ (x : V → ℝ) (f : ∀ v : V, SimpleDirPath D r v → ℝ),
      IsFeasibleConstDRAT D r c p B Q x f ∧
      ∑ v : V, x v * c v = T.weight c ∧
      ∑ v : V, x v * p v = T.weight p := by
  classical
  let x : V → ℝ := fun v ↦ if v ∈ T.verts then 1 else 0
  have hex_path : ∀ v ∈ T.verts, ∃ P : SimpleDirPath D r v, P.vertSet ⊆ T.verts :=
    fun v hv ↦ exists_simpleDirPath_in_outSubtree T hv
  let P_of : ∀ v ∈ T.verts, SimpleDirPath D r v := fun v hv ↦ Classical.choose (hex_path v hv)
  let f : ∀ v : V, SimpleDirPath D r v → ℝ := fun v P ↦
    if hv : v ∈ T.verts then (if P = P_of v hv then 1 else 0) else 0
  have hsum_ind : ∀ g : V → ℝ, ∑ v : V, x v * g v = T.weight g := by
    intro g
    rw [Digraph.OutSubtree.weight_eq_sum]
    dsimp only [x]
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun v ↦ v ∈ T.verts) = T.verts := by
      ext v
      simp
    rw [hfilt]
  refine ⟨x, f, ⟨(hsum_ind p).symm ▸ hpT, (hsum_ind c).symm ▸ hcT, ?_, ?_, ?_, ?_⟩,
    hsum_ind c, hsum_ind p⟩
  · intro v
    dsimp only [x]
    by_cases hv : v ∈ T.verts <;> simp [hv]
  · intro v _ P
    dsimp only [f]
    by_cases hv : v ∈ T.verts
    · rw [dite_eq_left hv]
      by_cases hP : P = P_of v hv <;> simp [hP]
    · rw [dite_eq_right hv]
      simp
  · intro v _
    dsimp only [f, x]
    by_cases hv : v ∈ T.verts
    · rw [ite_eq_left hv]
      have hrew : ∀ P : SimpleDirPath D r v,
          (if h : v ∈ T.verts then if P = P_of v h then (1 : ℝ) else 0 else 0) =
            if P = P_of v hv then 1 else 0 :=
        fun _ ↦ dite_eq_left hv
      simp_rw [hrew]
      rw [Finset.sum_eq_single (P_of v hv)]
      · simp
      · intro P _ hne
        exact ite_eq_right hne
      · intro habs
        exact absurd (Finset.mem_univ _) habs
    · rw [ite_eq_right hv]
      exact Finset.sum_eq_zero fun P _ ↦ dite_eq_right hv
  · intro v _ w _
    dsimp only [f]
    by_cases hv : v ∈ T.verts
    · have hrew : ∀ P : SimpleDirPath D r v,
          (if h : v ∈ T.verts then if P = P_of v h then (1 : ℝ) else 0 else 0) =
            if P = P_of v hv then 1 else 0 :=
        fun _ ↦ dite_eq_left hv
      simp_rw [hrew]
      by_cases hwP : w ∈ (P_of v hv).vertSet
      · have hwT : w ∈ T.verts := (Classical.choose_spec (hex_path v hv)) hwP
        have hx1 : x w = 1 := ite_eq_left hwT
        rw [hx1, Finset.sum_eq_single (P_of v hv)]
        · simp
        · intro P _ hne
          exact ite_eq_right hne
        · intro habs
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (P_of v hv), hwP⟩) habs
      · have h0 : (∑ P ∈ Finset.univ.filter (fun P : SimpleDirPath D r v ↦ w ∈ P.vertSet),
            if P = P_of v hv then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun P hP ↦ ite_eq_right fun hPP ↦ hwP ?_
          exact hPP ▸ (Finset.mem_filter.mp hP).2
        rw [h0]
        dsimp only [x]
        by_cases hwT : w ∈ T.verts <;> simp [hwT]
    · have h0 : (∑ P ∈ Finset.univ.filter (fun P : SimpleDirPath D r v ↦ w ∈ P.vertSet),
          if h : v ∈ T.verts then if P = P_of v h then (1 : ℝ) else 0 else 0) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ dite_eq_right hv
      rw [h0]
      dsimp only [x]
      by_cases hwT : w ∈ T.verts <;> simp [hwT]

/-- `Q-DRAT-LP` lower bound (`DRAT+QDRAT.tex:82-84`): any feasible `Q-DRAT` solution `T_opt`
induces a feasible `(Const-DRAT)` solution at `B = T_opt.weight I.c` and `Q = I.Q`. -/
theorem qdrat_lp_le_opt (I : QDRATInstance V) (T_opt : Digraph.OutSubtree I.D I.r)
    (hT : I.IsFeasible T_opt) :
    ∃ (x : V → ℝ) (f : ∀ v : V, SimpleDirPath I.D I.r v → ℝ),
      IsFeasibleConstDRAT I.D I.r I.c I.p (T_opt.weight I.c) I.Q x f := by
  obtain ⟨x, f, hfeas, _, _⟩ := lmAdditiveLPOptimality T_opt le_rfl hT
  exact ⟨x, f, hfeas⟩

/-- `B-DRAT-LP` upper bound (`DRAT+QDRAT.tex:85-87`): any feasible `B-DRAT` solution `T_opt`
induces a feasible `(Const-DRAT)` solution at `B = I.B` and `Q = T_opt.weight I.p`. -/
theorem bdrat_opt_le_lp (I : BDRATInstance V) (T_opt : Digraph.OutSubtree I.D I.r)
    (hT : I.IsFeasible T_opt) :
    ∃ (x : V → ℝ) (f : ∀ v : V, SimpleDirPath I.D I.r v → ℝ),
      IsFeasibleConstDRAT I.D I.r I.c I.p I.B (T_opt.weight I.p) x f := by
  obtain ⟨x, f, hfeas, _, _⟩ := lmAdditiveLPOptimality T_opt hT le_rfl
  exact ⟨x, f, hfeas⟩

/-- Support `S = {v ∈ V | 0 < x v}` (`DRAT+QDRAT.tex:101`). -/
noncomputable def dratSupport (x : V → ℝ) : Finset V :=
  Finset.univ.filter fun v ↦ 0 < x v

/-- High-capacity subset `S₁ = {v ∈ S | n^{-1/3} ≤ x v}` (`DRAT+QDRAT.tex:103`). -/
noncomputable def dratS1 (x : V → ℝ) : Finset V :=
  (dratSupport x).filter fun v ↦ 1 / (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) ≤ x v

/-- Low-capacity subset `S₂ = S \ S₁ = {v ∈ S | x v < n^{-1/3}}` (`DRAT+QDRAT.tex:103`). -/
noncomputable def dratS2 (x : V → ℝ) : Finset V :=
  dratSupport x \ dratS1 x

/-- Heavy routing set `U = {v ∈ S | n^{-2/3} ≤ x v}` (`DRAT+QDRAT.tex:111`). -/
noncomputable def dratHeavySet (x : V → ℝ) : Finset V :=
  (dratSupport x).filter fun v ↦ 1 / (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) ≤ x v

/-- Light routing set `U' = S \ U = {w ∈ S | x w < n^{-2/3}}` (`DRAT+QDRAT.tex:121`). -/
noncomputable def dratLightSet (x : V → ℝ) : Finset V :=
  dratSupport x \ dratHeavySet x

/-- Cheap `S₁` vertices `CH ⊆ S₁`: reachable from `r` in `D[U]` (`DRAT+QDRAT.tex:111`). -/
noncomputable def dratCheapS1 (D : _root_.Digraph V) (r : V) (x : V → ℝ) : Finset V :=
  (dratS1 x).filter fun v ↦ Nonempty (SimpleDirPath (induceDigraph D (dratHeavySet x)) r v)

omit [DecidableEq V] in
theorem mem_dratCheapS1_iff {D : _root_.Digraph V} {r : V} {x : V → ℝ} {v : V} :
    v ∈ dratCheapS1 D r x ↔
      v ∈ dratS1 x ∧ Nonempty (SimpleDirPath (induceDigraph D (dratHeavySet x)) r v) := by
  simp [dratCheapS1]

/-- Expensive `S₁` vertices `EX = S₁ \ CH` (`DRAT+QDRAT.tex:111`). -/
noncomputable def dratExpensiveS1 (D : _root_.Digraph V) (r : V) (x : V → ℝ) : Finset V :=
  dratS1 x \ dratCheapS1 D r x

/-- Frontier set `X_v ⊆ U'` for `v ∈ EX` (`DRAT+QDRAT.tex:122`). -/
noncomputable def dratFrontierSet (D : _root_.Digraph V) (x : V → ℝ) (v : V) : Finset V :=
  (dratLightSet x).filter fun w ↦
    Nonempty (SimpleDirPath (induceDigraph D (insert w (dratHeavySet x))) w v)

theorem mem_dratFrontierSet_iff {D : _root_.Digraph V} {x : V → ℝ} {v w : V} :
    w ∈ dratFrontierSet D x v ↔
      w ∈ dratLightSet x ∧
      Nonempty (SimpleDirPath (induceDigraph D (insert w (dratHeavySet x))) w v) := by
  classical
  simp [dratFrontierSet]

omit [DecidableEq V] in
private lemma dratHeavySet_eq_univ_filter (r : V) (x : V → ℝ) :
    dratHeavySet x =
      Finset.univ.filter fun v ↦ 1 / (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) ≤ x v := by
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hτ_pos : 0 < 1 / (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  ext v
  simp only [dratHeavySet, dratSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_lt_of_le hτ_pos h, h⟩⟩

omit [DecidableEq V] in
private lemma dratS1_subset_dratHeavySet (r : V) (x : V → ℝ) :
    dratS1 x ⊆ dratHeavySet x := by
  have hn1 : (1 : ℝ) ≤ Fintype.card V := by
    have hp : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
    exact_mod_cast hp
  have hpow_le :
      (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) ≤ (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have hdiv_le :
      1 / (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) ≤
        1 / (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) :=
    one_div_le_one_div_of_le (by positivity) hpow_le
  intro v hv
  obtain ⟨hvS, hv13⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hvS, hdiv_le.trans hv13⟩

/-- **Claim 5.1 (`\label{clBoundXv}`, `DRAT+QDRAT.tex:127-147`)**: for any feasible `(Const-DRAT)`
solution `(x, f)` and any expensive vertex `v ∈ dratExpensiveS1 D r x`,
`n^{1/3} ≤ (dratFrontierSet D x v).card`. -/
theorem clBoundXv {D : _root_.Digraph V} {r : V} {c p : V → ℝ} {B Q : ℝ} {x : V → ℝ}
    {f : ∀ v : V, SimpleDirPath D r v → ℝ}
    (hfeas : IsFeasibleConstDRAT D r c p B Q x f)
    {v : V} (hv : v ∈ dratExpensiveS1 D r x) :
    (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) ≤ ((dratFrontierSet D x v).card : ℝ) := by
  classical
  obtain ⟨hvS1, hv_notCH⟩ := Finset.mem_sdiff.mp hv
  have hvr : v ≠ r := by
    intro h_eq
    subst v
    exact hv_notCH (mem_dratCheapS1_iff.mpr
      ⟨hvS1, ⟨SimpleDirPath.refl (induceDigraph D (dratHeavySet x)) r⟩⟩)
  have hnotU : ¬ Nonempty (SimpleDirPath (induceDigraph D (dratHeavySet x)) r v) :=
    fun h ↦ hv_notCH (mem_dratCheapS1_iff.mpr ⟨hvS1, h⟩)
  have hU_eq := dratHeavySet_eq_univ_filter r x
  rw [hU_eq] at hnotU
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hn_pos : (0 : ℝ) < Fintype.card V := by positivity
  have hτ_pos : 0 < 1 / (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have hd_le_xv : 1 / (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) ≤ x v :=
    (Finset.mem_filter.mp hvS1).2
  obtain ⟨_, _, _, hf_bounds, hf_tot, hf_cap⟩ := hfeas
  have hflow :
      1 / (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) ≤ ∑ P : SimpleDirPath D r v, f v P :=
    hd_le_xv.trans_eq (hf_tot v hvr).symm
  have hcap_all : ∀ w : V,
      (∑ P ∈ Finset.univ.filter (fun P : SimpleDirPath D r v ↦ w ∈ P.vertSet), f v P) ≤ x w := by
    intro w
    by_cases hwv : w = v
    · subst w
      exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun P _ _ ↦ (hf_bounds v hvr P).1).trans_eq (hf_tot v hvr)
    · exact hf_cap v hvr w hwv
  have hbound := card_frontier_ge_of_flow hτ_pos
    (fun P ↦ (hf_bounds v hvr P).1) hflow hcap_all hnotU
  have hratio_eq :
      (1 / (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3)) /
        (1 / (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3)) =
      (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [div_eq_iff hτ_pos.ne', mul_one_div,
      div_eq_div_iff (by positivity) (by positivity), one_mul, ← Real.rpow_add hn_pos]
    norm_num
  rw [hratio_eq] at hbound
  have hXv_eq :
      ((Finset.univ.filter fun u ↦ 0 < x u) \
        (Finset.univ.filter fun u ↦ 1 / (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) ≤ x u)).filter
          (fun w ↦ Nonempty (SimpleDirPath
            (induceDigraph D
              (insert w (Finset.univ.filter fun u ↦
                1 / (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) ≤ x u)))
            w v)) =
      dratFrontierSet D x v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      mem_dratFrontierSet_iff, dratLightSet, dratSupport, ← hU_eq]
  dsimp only at hbound
  rwa [hXv_eq] at hbound

end LPOptimalityAndThresholds

section SpanningS1AndTreeRatio

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma drat_sum_heavy_cost_le {c : V → ℝ} (hc : ∀ v, 0 ≤ c v) (r : V) {B : ℝ}
    {x : V → ℝ} (hx_nn : ∀ v, 0 ≤ x v) (hbud : ∑ v : V, x v * c v ≤ B) :
    ∑ u ∈ dratHeavySet x, c u ≤ B * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) := by
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  have hpow_pos : 0 < (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  calc
    ∑ u ∈ dratHeavySet x, c u
        ≤ ∑ u ∈ dratHeavySet x, (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * (x u * c u) := by
      refine Finset.sum_le_sum fun u hu ↦ ?_
      have hge : 1 / (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) ≤ x u := (Finset.mem_filter.mp hu).2
      have h1 : 1 ≤ x u * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) := (div_le_iff₀ hpow_pos).mp hge
      calc
        c u = 1 * c u := (one_mul _).symm
        _ ≤ (x u * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3)) * c u :=
          mul_le_mul_of_nonneg_right h1 (hc u)
        _ = (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * (x u * c u) := by ring
    _ = (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * ∑ u ∈ dratHeavySet x, x u * c u := by
      rw [Finset.mul_sum]
    _ ≤ (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * ∑ v : V, x v * c v := by
      refine mul_le_mul_of_nonneg_left ?_ hpow_pos.le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun v _ _ ↦ mul_nonneg (hx_nn v) (hc v)
    _ ≤ (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * B :=
      mul_le_mul_of_nonneg_left hbud hpow_pos.le
    _ = B * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) := mul_comm _ _

private lemma drat_hitting_set_card_le {D : _root_.Digraph V} {r : V} {c p : V → ℝ} {B Q : ℝ}
    {x : V → ℝ} {f : ∀ v : V, SimpleDirPath D r v → ℝ}
    (hfeas : IsFeasibleConstDRAT D r c p B Q x f) :
    let EX := dratExpensiveS1 D r x
    let U_all := EX.biUnion (dratFrontierSet D x)
    let X' := Hypergraph.greedyHittingSet U_all EX (dratFrontierSet D x)
    (X'.card : ℝ) ≤ (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * Real.log (Fintype.card V) := by
  intro EX U_all X'
  let n := Fintype.card V
  change (X'.card : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log n
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨r⟩
  have hn1_r : (1 : ℝ) ≤ n := by exact_mod_cast hn_pos
  rcases EX.eq_empty_or_nonempty with hEX_empty | hEX_ne
  · have hle0 : X'.card ≤ 0 := by
      have h := Hypergraph.card_greedyHittingSet_le_card U_all EX (dratFrontierSet D x)
      simp only [X', hEX_empty, Finset.card_empty] at h ⊢
      exact h
    have h0 : X'.card = 0 := Nat.eq_zero_of_le_zero hle0
    rw [h0, Nat.cast_zero]
    exact mul_nonneg (by positivity) (Real.log_nonneg hn1_r)
  · obtain ⟨v₀, hv₀EX⟩ := hEX_ne
    obtain ⟨hv₀S1, hv₀_notCH⟩ := Finset.mem_sdiff.mp hv₀EX
    have hv₀r : v₀ ≠ r := fun h_eq ↦ by
      subst v₀
      exact hv₀_notCH (mem_dratCheapS1_iff.mpr
        ⟨hv₀S1, ⟨SimpleDirPath.refl (induceDigraph D (dratHeavySet x)) r⟩⟩)
    have ⟨_, _, _, _, hf_tot, hf_cap⟩ := hfeas
    have hr_in_U : r ∈ dratHeavySet x := by
      rw [dratHeavySet_eq_univ_filter r x]
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
      have hcap_r := hf_cap v₀ hv₀r r hv₀r.symm
      have hall : Finset.univ.filter (fun P : SimpleDirPath D r v₀ ↦ r ∈ P.vertSet) =
          Finset.univ :=
        Finset.filter_eq_self.mpr fun P _ ↦ P.start_mem_vertSet
      rw [hall, hf_tot v₀ hv₀r] at hcap_r
      have hv₀U : v₀ ∈ dratHeavySet x := dratS1_subset_dratHeavySet r x hv₀S1
      exact (Finset.mem_filter.mp hv₀U).2.trans hcap_r
    have hr_notEX : r ∉ EX := fun hrEX ↦
      (Finset.mem_sdiff.mp hrEX).2 (mem_dratCheapS1_iff.mpr
        ⟨(Finset.mem_sdiff.mp hrEX).1, ⟨SimpleDirPath.refl _ r⟩⟩)
    have hEX_sub_U : insert r EX ⊆ dratHeavySet x := by
      intro u hu
      rcases Finset.mem_insert.mp hu with rfl | huEX
      · exact hr_in_U
      · exact dratS1_subset_dratHeavySet r x (Finset.mem_sdiff.mp huEX).1
    have hU_all_disj : Disjoint U_all (insert r EX) := by
      rw [Finset.disjoint_left]
      intro w hw hu
      obtain ⟨v, _, hwv⟩ := Finset.mem_biUnion.mp hw
      have hw_notU : w ∉ dratHeavySet x :=
        (Finset.mem_sdiff.mp (mem_dratFrontierSet_iff.mp hwv).1).2
      exact hw_notU (hEX_sub_U hu)
    have hsum_cards : U_all.card + EX.card + 1 ≤ n := by
      have hcard_ins : (insert r EX).card = EX.card + 1 := Finset.card_insert_of_notMem hr_notEX
      have hun_le : (U_all ∪ insert r EX).card ≤ n := by
        simpa only [n, Finset.card_univ] using
          Finset.card_le_card (Finset.subset_univ (U_all ∪ insert r EX))
      rw [Finset.card_union_of_disjoint hU_all_disj, hcard_ins] at hun_le
      omega
    have hEX_pos : 1 ≤ EX.card := Finset.card_pos.mpr ⟨v₀, hv₀EX⟩
    have hn_ge2 : 2 ≤ n := by omega
    have hU_ge2 : 2 ≤ U_all.card := by
      have hge := clBoundXv hfeas hv₀EX
      have hgt1 : (1 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.one_lt_rpow (by exact_mod_cast hn_ge2) (by norm_num)
      have hgt1_nat : 1 < (dratFrontierSet D x v₀).card := by
        by_contra hle1
        have hle1_r : ((dratFrontierSet D x v₀).card : ℝ) ≤ 1 := by
          exact_mod_cast Nat.le_of_not_lt hle1
        linarith
      have hsub0 : dratFrontierSet D x v₀ ⊆ U_all :=
        Finset.subset_biUnion_of_mem (dratFrontierSet D x) hv₀EX
      have hcard0 := Finset.card_le_card hsub0
      omega
    have hn_ge4 : 4 ≤ n := by omega
    have hlog2_gt := Real.log_two_gt_d9
    have hlog2_lt := Real.log_two_lt_d9
    have hlog4_gt1 : 1 < Real.log n := by
      have h4 : (4 : ℝ) ≤ n := by exact_mod_cast hn_ge4
      exact (Real.lt_log_iff_exp_lt (by positivity)).mpr
        (lt_of_lt_of_le Real.exp_one_lt_three (by linarith))
    have hpow23_ge1 : 1 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow hn1_r (by norm_num)
    by_cases hEX_le1 : EX.card ≤ 1
    · have hX'_le1 : X'.card ≤ 1 :=
        (Hypergraph.card_greedyHittingSet_le_card U_all EX (dratFrontierSet D x)).trans hEX_le1
      have hX'_r : (X'.card : ℝ) ≤ 1 := by exact_mod_cast hX'_le1
      nlinarith
    · have hEX_ge2 : 2 ≤ EX.card := by omega
      have hn_ge5 : 5 ≤ n := by omega
      have hcard_inter : ∀ v ∈ EX,
          (n : ℝ) ^ ((1 : ℝ) / 3) ≤ ((dratFrontierSet D x v ∩ U_all).card : ℝ) := by
        intro v hv
        rw [Finset.inter_eq_left.mpr (Finset.subset_biUnion_of_mem (dratFrontierSet D x) hv)]
        exact clBoundXv hfeas hv
      have h2step := Hypergraph.card_greedyHittingSet_le_log_div_two_add_two
        hEX_ge2 (by positivity : (0 : ℝ) < (n : ℝ) ^ ((1 : ℝ) / 3)) hcard_inter
      by_cases hn_ge9 : 9 ≤ n
      · have hn9_r : (9 : ℝ) ≤ n := by exact_mod_cast hn_ge9
        have hpow23_ge4 : 4 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
          have h9_ge : (4 : ℝ) ≤ (9 : ℝ) ^ ((2 : ℝ) / 3) := by
            have hcub : (4 : ℝ) ^ (3 : ℝ) ≤ ((9 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num)]
              norm_num
            exact (Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num)).mp hcub
          exact h9_ge.trans (Real.rpow_le_rpow (by norm_num) hn9_r (by norm_num))
        have hU_le_n : (U_all.card : ℝ) ≤ n := by
          have : U_all.card ≤ n := by omega
          exact_mod_cast this
        have hEX_le_n : (EX.card : ℝ) ≤ n := by
          have : EX.card ≤ n := by omega
          exact_mod_cast this
        have hex_div_pos : 0 < (EX.card : ℝ) / 2 := by
          have h2 : (2 : ℝ) ≤ EX.card := by exact_mod_cast hEX_ge2
          linarith
        have hlog_div_nn : 0 ≤ Real.log ((EX.card : ℝ) / 2) := by
          have h2 : (2 : ℝ) ≤ EX.card := by exact_mod_cast hEX_ge2
          exact Real.log_nonneg (by linarith)
        have hlog_le : Real.log ((EX.card : ℝ) / 2) ≤ Real.log ((n : ℝ) / 2) :=
          Real.log_le_log hex_div_pos (by linarith)
        have hdiv_le : (U_all.card : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
          have hexp : (2 : ℝ) / 3 + 1 / 3 = 1 := by norm_num
          rw [div_le_iff₀ (by positivity), ← Real.rpow_add (by positivity), hexp, Real.rpow_one]
          exact hU_le_n
        have hlog_split : Real.log ((n : ℝ) / 2) = Real.log n - Real.log 2 :=
          Real.log_div (by positivity) (by norm_num)
        have hprod :
            (U_all.card : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log ((EX.card : ℝ) / 2) ≤
              (n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log n - Real.log 2) := by
          calc
            (U_all.card : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) * Real.log ((EX.card : ℝ) / 2)
                ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log ((EX.card : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hdiv_le hlog_div_nn
            _ ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * Real.log ((n : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hlog_le (by positivity)
            _ = (n : ℝ) ^ ((2 : ℝ) / 3) * (Real.log n - Real.log 2) := by rw [hlog_split]
        dsimp only [X']
        nlinarith
      · -- Uniform bound for all `5 ≤ n ≤ 8`: `U_all.card ≤ 5`, `EX.card ≤ 5`, `X'.card ≤ 4`.
        have hn_le8 : n ≤ 8 := by omega
        have hn5_r : (5 : ℝ) ≤ n := by exact_mod_cast hn_ge5
        have hU5 : (U_all.card : ℝ) ≤ 5 := by
          have : U_all.card ≤ 5 := by omega
          exact_mod_cast this
        have hEX5 : (EX.card : ℝ) ≤ 5 := by
          have : EX.card ≤ 5 := by omega
          exact_mod_cast this
        have hpow13_ge : (1.7 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := by
          have h5 : (1.7 : ℝ) ≤ (5 : ℝ) ^ ((1 : ℝ) / 3) := by
            have hcub : (1.7 : ℝ) ^ (3 : ℝ) ≤ ((5 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num)]
              norm_num
            exact (Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num)).mp hcub
          exact h5.trans (Real.rpow_le_rpow (by norm_num) hn5_r (by norm_num))
        have hpow23_ge : (2.9 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
          have h5 : (2.9 : ℝ) ≤ (5 : ℝ) ^ ((2 : ℝ) / 3) := by
            have hcub : (2.9 : ℝ) ^ (3 : ℝ) ≤ ((5 : ℝ) ^ ((2 : ℝ) / 3)) ^ (3 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num)]
              norm_num
            exact (Real.rpow_le_rpow_iff (by norm_num) (by positivity) (by norm_num)).mp hcub
          exact h5.trans (Real.rpow_le_rpow (by norm_num) hn5_r (by norm_num))
        have hex_div_pos : 0 < (EX.card : ℝ) / 2 := by
          have h2 : (2 : ℝ) ≤ EX.card := by exact_mod_cast hEX_ge2
          linarith
        have hlog_div_nn : 0 ≤ Real.log ((EX.card : ℝ) / 2) := by
          have h2 : (2 : ℝ) ≤ EX.card := by exact_mod_cast hEX_ge2
          exact Real.log_nonneg (by linarith)
        have hlog_ex_le : Real.log ((EX.card : ℝ) / 2) ≤ 1 / 4 + Real.log 2 := by
          have hle52 : Real.log ((EX.card : ℝ) / 2) ≤ Real.log (5 / 2) :=
            Real.log_le_log hex_div_pos (by linarith)
          have hrew : (5 : ℝ) / 2 = (5 / 4) * 2 := by norm_num
          rw [hrew, Real.log_mul (by norm_num) (by norm_num)] at hle52
          linarith [Real.log_le_sub_one_of_pos (x := 5 / 4) (by norm_num)]
        have hdiv_le : (U_all.card : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) ≤ 5 / 1.7 :=
          (div_le_iff₀ (by positivity)).mpr (by linarith)
        have hX'_lt5 : (X'.card : ℝ) < 5 := by
          dsimp only [X']
          nlinarith
        have hX'_nat : X'.card < 5 := by exact_mod_cast hX'_lt5
        have hX'_le4 : (X'.card : ℝ) ≤ 4 := by
          have : X'.card ≤ 4 := by omega
          exact_mod_cast this
        have hlog5_ge : 1 / 5 + 2 * Real.log 2 ≤ Real.log n := by
          have hle5 : Real.log 5 ≤ Real.log n := Real.log_le_log (by norm_num) hn5_r
          have hrew : (5 : ℝ) = (5 / 4) * (2 * 2) := by norm_num
          rw [hrew, Real.log_mul (by norm_num) (by norm_num),
            Real.log_mul (by norm_num) (by norm_num)] at hle5
          have hinv : Real.log (4 / 5) = -Real.log (5 / 4) := by
            rw [show (4 : ℝ) / 5 = (5 / 4)⁻¹ by norm_num, Real.log_inv]
          have h45 := Real.log_le_sub_one_of_pos (x := 4 / 5) (by norm_num)
          linarith
        nlinarith

/-- **Lemma 5.2 (`\label{thSpanning-Sz}`, `DRAT+QDRAT.tex:107-170`)**: for `2 ≤ |V|`, any feasible
`(Const-DRAT)` solution `(x, f)`, and root-distance bound `IsBoundedRootDist D c r F`, there exists
an out-tree `T` rooted at `r` spanning `dratS1 x` of cost
`c(T) ≤ 3 * (F + B) * n^{2/3} * ln n`. -/
theorem thSpanning_Sz {D : _root_.Digraph V} {r : V} {c p : V → ℝ} (hc : ∀ v, 0 ≤ c v)
    {B Q F : ℝ} (hcard2 : 2 ≤ Fintype.card V) {x : V → ℝ}
    {f : ∀ v : V, SimpleDirPath D r v → ℝ}
    (hfeas : IsFeasibleConstDRAT D r c p B Q x f)
    (hdist : IsBoundedRootDist D c r F) :
    ∃ T : Digraph.OutSubtree D r,
      dratS1 x ⊆ T.verts ∧
      T.weight c ≤
        3 * (F + B) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * Real.log (Fintype.card V) := by
  let U := dratHeavySet x
  let CH := dratCheapS1 D r x
  let EX := dratExpensiveS1 D r x
  let U_all := EX.biUnion (dratFrontierSet D x)
  let X' := Hypergraph.greedyHittingSet U_all EX (dratFrontierSet D x)
  have hcr_le_F : c r ≤ F := hdist.cost_le hc r
  have hF_nn : 0 ≤ F := (hc r).trans hcr_le_F
  have hB_nn : 0 ≤ B :=
    (Finset.sum_nonneg fun v _ ↦ mul_nonneg (hfeas.2.2.1 v).1 (hc v)).trans hfeas.2.1
  have hn2_r : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard2
  have hpow23_ge1 : 1 ≤ (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log (Fintype.card V) :=
    Real.log_le_log (by norm_num) hn2_r
  have hlog2_gt := Real.log_two_gt_d9
  have hU_wt : ∑ u ∈ U, c u ≤ B * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) :=
    drat_sum_heavy_cost_le hc r (fun v ↦ (hfeas.2.2.1 v).1) hfeas.2.1
  -- Step 1: Span `CH` inside `U` (`c(T_CH) ≤ F + B * n^{2/3} ≤ (F + B) * n^{2/3}`).
  have hex_CH : ∃ T_CH : Digraph.OutSubtree D r,
      CH ⊆ T_CH.verts ∧ T_CH.weight c ≤ (F + B) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) := by
    rcases CH.eq_empty_or_nonempty with hCH_empty | hCH_ne
    · refine ⟨Digraph.OutSubtree.singleton D r, ?_, ?_⟩
      · rw [hCH_empty]
        exact Finset.empty_subset _
      · simp only [Digraph.OutSubtree.weight_singleton]
        nlinarith
    · let P_of : ∀ v : {v // v ∈ CH}, SimpleDirPath (induceDigraph D U) r v.1 :=
        fun v ↦ Classical.choice (mem_dratCheapS1_iff.mp v.2).2
      let V_CH : Finset V :=
        insert r (CH.attach.biUnion fun v ↦ ((P_of v).mono (induceDigraph_le D U)).vertSet)
      have hr_mem : r ∈ V_CH := Finset.mem_insert_self r _
      have hV_sub_rU : V_CH ⊆ insert r U := by
        intro z hz
        rcases Finset.mem_insert.mp hz with hzr | hz'
        · rw [hzr]
          exact Finset.mem_insert_self r U
        · obtain ⟨v, _, hzv⟩ := Finset.mem_biUnion.mp hz'
          let P := P_of v
          have hz_l : z ∈ P.verts := List.mem_toFinset.mp hzv
          rcases hP : P.verts with _ | ⟨a, rest⟩
          · exact absurd hP P.ne_nil
          · rcases rest with _ | ⟨b, rest'⟩
            · have hh := P.head_eq
              simp only [hP, List.mem_singleton, List.head_cons] at hz_l hh
              exact (hz_l.trans hh) ▸ Finset.mem_insert_self r U
            · have hch := P.isChain
              rw [hP] at hch hz_l
              have hall : ∀ (rl : List V) (p₀ q₀ : V),
                  (p₀ :: q₀ :: rl).IsChain (induceDigraph D U).Adj →
                  ∀ w ∈ p₀ :: q₀ :: rl, w ∈ U := by
                intro rl
                induction rl with
                | nil =>
                  intro p₀ q₀ hc' w hw
                  obtain ⟨hpq, _⟩ := List.isChain_cons_cons.mp hc'
                  rcases List.mem_cons.mp hw with rfl | hw'
                  · exact hpq.1
                  · exact (List.mem_singleton.mp hw') ▸ hpq.2.1
                | cons r₂ rl' ih =>
                  intro p₀ q₀ hc' w hw
                  obtain ⟨hpq, hrest⟩ := List.isChain_cons_cons.mp hc'
                  rcases List.mem_cons.mp hw with rfl | hw'
                  · exact hpq.1
                  · exact ih q₀ r₂ hrest w hw'
              exact Finset.mem_insert_of_mem (hall rest' a b hch z hz_l)
      have hreach : ∀ z ∈ V_CH,
          Relation.ReflTransGen (fun a b ↦ a ∈ V_CH ∧ b ∈ V_CH ∧ D.Adj a b) r z := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact .refl
        · obtain ⟨v, _, hzv⟩ := Finset.mem_biUnion.mp hz'
          let P' := (P_of v).mono (induceDigraph_le D U)
          have hsub : P'.vertSet ⊆ V_CH :=
            (Finset.subset_biUnion_of_mem
              (fun s : {v // v ∈ CH} ↦ ((P_of s).mono (induceDigraph_le D U)).vertSet)
              (Finset.mem_attach _ v)).trans (Finset.subset_insert r _)
          have hrtg := P'.reflTransGen_in_vertSet z hzv
          have hmono : ∀ {a b : V},
              Relation.ReflTransGen (fun x y ↦ x ∈ P'.vertSet ∧ y ∈ P'.vertSet ∧ D.Adj x y) a b →
              Relation.ReflTransGen (fun x y ↦ x ∈ V_CH ∧ y ∈ V_CH ∧ D.Adj x y) a b := by
            intro a b hab
            induction hab with
            | refl => exact .refl
            | tail _ hbc ih => exact ih.tail ⟨hsub hbc.1, hsub hbc.2.1, hbc.2.2⟩
          exact hmono hrtg
      obtain ⟨T_CH, hT_verts, _⟩ := Digraph.exists_spanning_outSubtree le_rfl hr_mem hreach
      refine ⟨T_CH, ?_, ?_⟩
      · rw [hT_verts]
        intro v hv
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨⟨v, hv⟩, Finset.mem_attach _ _,
            ((P_of ⟨v, hv⟩).mono (induceDigraph_le D U)).end_mem_vertSet⟩)
      · calc
          T_CH.weight c = ∑ z ∈ V_CH, c z := by rw [Digraph.OutSubtree.weight_eq_sum, hT_verts]
          _ ≤ ∑ z ∈ insert r U, c z :=
            Finset.sum_le_sum_of_subset_of_nonneg hV_sub_rU fun z _ _ ↦ hc z
          _ ≤ c r + ∑ u ∈ U, c u := by
            by_cases hrU : r ∈ U
            · rw [Finset.insert_eq_of_mem hrU]
              linarith [hc r]
            · rw [Finset.sum_insert hrU]
          _ ≤ F + B * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) := add_le_add hcr_le_F hU_wt
          _ ≤ (F + B) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) := by nlinarith
  -- Step 2: Span `EX` via `X'` (`|X'| ≤ n^{2/3} ln n`).
  have hex_EX : ∃ T_EX : Digraph.OutSubtree D r,
      EX ⊆ T_EX.verts ∧
      T_EX.weight c ≤
        (F + B) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) *
          max 1 (Real.log (Fintype.card V)) := by
    have hX'_card : (X'.card : ℝ) ≤
        (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * Real.log (Fintype.card V) :=
      drat_hitting_set_card_le hfeas
    rcases EX.eq_empty_or_nonempty with hEX_empty | hEX_ne
    · refine ⟨Digraph.OutSubtree.singleton D r, ?_, ?_⟩
      · rw [hEX_empty]
        exact Finset.empty_subset _
      · simp only [Digraph.OutSubtree.weight_singleton]
        have hmax1 : 1 ≤ max 1 (Real.log (Fintype.card V)) := le_max_left 1 _
        have hprod1 : 1 ≤ (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) *
            max 1 (Real.log (Fintype.card V)) := by nlinarith
        calc
          c r ≤ (F + B) * 1 := by linarith
          _ ≤ (F + B) * ((Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) *
                max 1 (Real.log (Fintype.card V))) :=
            mul_le_mul_of_nonneg_left hprod1 (by linarith)
          _ = (F + B) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) *
                max 1 (Real.log (Fintype.card V)) := by ring
    · have hhit_mem : ∀ s ∈ EX, (dratFrontierSet D x s ∩ U_all).Nonempty := by
        intro s hs
        have hge := clBoundXv hfeas hs
        have hp : (0 : ℝ) < (dratFrontierSet D x s).card := lt_of_lt_of_le (by positivity) hge
        obtain ⟨w, hw⟩ := Finset.card_pos.mp (by exact_mod_cast hp)
        exact ⟨w, Finset.mem_inter.mpr ⟨hw, Finset.mem_biUnion.mpr ⟨s, hs, hw⟩⟩⟩
      have hhit_all : ∀ v ∈ EX, ∃ w ∈ X',
          Nonempty (SimpleDirPath (induceDigraph D (insert w U)) w v) := by
        intro v hv
        obtain ⟨w, hw⟩ := (Hypergraph.isHittingSetOn_iff.mp
          (Hypergraph.isHittingSetOn_greedyHittingSet hhit_mem)).2 v hv
        obtain ⟨hwXv, hwX'⟩ := Finset.mem_inter.mp hw
        exact ⟨w, hwX', (mem_dratFrontierSet_iff.mp hwXv).2⟩
      obtain ⟨v₀, hv₀⟩ := hEX_ne
      obtain ⟨w₀, hw₀X', _⟩ := hhit_all v₀ hv₀
      obtain ⟨T_EX, hT_sub, hT_wt, _⟩ :=
        exists_outSubtree_of_paths_and_local hc hdist X' U EX hhit_all
      refine ⟨T_EX, hT_sub, ?_⟩
      have hwt1 := hT_wt ⟨w₀, hw₀X'⟩
      have hmax_log : Real.log (Fintype.card V) ≤ max 1 (Real.log (Fintype.card V)) :=
        le_max_right 1 _
      have hmax_one : 1 ≤ max 1 (Real.log (Fintype.card V)) := le_max_left 1 _
      have hterm1 : (X'.card : ℝ) * F ≤
          F * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * max 1 (Real.log (Fintype.card V)) := by
        calc
          (X'.card : ℝ) * F ≤
              ((Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * Real.log (Fintype.card V)) * F :=
            mul_le_mul_of_nonneg_right hX'_card hF_nn
          _ ≤ ((Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) *
                max 1 (Real.log (Fintype.card V))) * F :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmax_log (by positivity)) hF_nn
          _ = F * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) *
                max 1 (Real.log (Fintype.card V)) := by ring
      have hterm2 : ∑ u ∈ U, c u ≤
          B * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * max 1 (Real.log (Fintype.card V)) := by
        calc
          ∑ u ∈ U, c u ≤ (B * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3)) * 1 := by
            linarith
          _ ≤ (B * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3)) *
                max 1 (Real.log (Fintype.card V)) :=
            mul_le_mul_of_nonneg_left hmax_one (by positivity)
      linarith
  obtain ⟨T_CH, hCH_sub, hCH_wt⟩ := hex_CH
  obtain ⟨T_EX, hEX_sub, hEX_wt⟩ := hex_EX
  obtain ⟨T, hT_verts, hT_wt⟩ := merge_outSubtrees T_CH T_EX hc
  refine ⟨T, ?_, ?_⟩
  · rw [hT_verts]
    intro v hv
    by_cases hvCH : v ∈ CH
    · exact Finset.mem_union_left _ (hCH_sub hvCH)
    · exact Finset.mem_union_right _ (hEX_sub (Finset.mem_sdiff.mpr ⟨hv, hvCH⟩))
  · -- Note `(1 + max 1 (ln n)) ≤ 3 * ln n` for all `n ≥ 2` since `ln n ≥ ln 2 > 0.693`.
    have h1max_le : 1 + max 1 (Real.log (Fintype.card V)) ≤ 3 * Real.log (Fintype.card V) := by
      rcases max_cases 1 (Real.log (Fintype.card V)) with ⟨heq, _⟩ | ⟨heq, _⟩ <;> linarith
    have hFB_pow_nn : 0 ≤ (F + B) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1max_le hFB_pow_nn
    linarith

omit [Fintype V] [DecidableEq V] in
private lemma exists_subset_card_eq_sum_ge (A : Finset V) {p : V → ℝ} :
    ∀ k : ℕ, k ≤ A.card →
      ∃ U ⊆ A, U.card = k ∧ (k : ℝ) * ∑ a ∈ A, p a ≤ (A.card : ℝ) * ∑ u ∈ U, p u := by
  classical
  intro k
  induction k generalizing A with
  | zero =>
    intro _
    exact ⟨∅, Finset.empty_subset A, Finset.card_empty, by simp⟩
  | succ k' ih =>
    intro hk
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨a₀, ha₀, hmax⟩ := A.exists_max_image p hAne
    have havg_a₀ : ∑ a ∈ A, p a ≤ (A.card : ℝ) * p a₀ := by
      calc
        ∑ a ∈ A, p a ≤ ∑ _a ∈ A, p a₀ := Finset.sum_le_sum fun a ha ↦ hmax a ha
        _ = (A.card : ℝ) * p a₀ := by simp [nsmul_eq_mul]
    rcases eq_or_ne k' 0 with rfl | hk'_pos
    · refine ⟨{a₀}, Finset.singleton_subset_iff.mpr ha₀, Finset.card_singleton a₀, ?_⟩
      simpa using havg_a₀
    · have hm_ge2 : 2 ≤ A.card := by omega
      have herase_card : (A.erase a₀).card = A.card - 1 := Finset.card_erase_of_mem ha₀
      have hk'_le : k' ≤ (A.erase a₀).card := by omega
      obtain ⟨U', hU'_sub, hU'_card, hU'_sum⟩ := ih (A.erase a₀) hk'_le
      have ha₀_notU' : a₀ ∉ U' := fun h ↦ (Finset.mem_erase.mp (hU'_sub h)).1 rfl
      refine ⟨insert a₀ U', Finset.insert_subset_iff.mpr
        ⟨ha₀, hU'_sub.trans (Finset.erase_subset a₀ A)⟩,
        by rw [Finset.card_insert_of_notMem ha₀_notU', hU'_card], ?_⟩
      rw [Finset.sum_insert ha₀_notU']
      have herase_sum : ∑ a ∈ A.erase a₀, p a + p a₀ = ∑ a ∈ A, p a :=
        Finset.sum_erase_add A p ha₀
      have herase_card_r : ((A.erase a₀).card : ℝ) = (A.card : ℝ) - 1 := by
        have h1 : 1 ≤ A.card := by omega
        rw [herase_card, Nat.cast_sub h1, Nat.cast_one]
      rw [herase_card_r] at hU'_sum
      have hm1_pos : (0 : ℝ) < (A.card : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ A.card := by exact_mod_cast hm_ge2
        linarith
      have hkm_le : (k' : ℝ) ≤ (A.card : ℝ) - 1 := by
        have hr : (k' : ℝ) ≤ (A.erase a₀).card := by exact_mod_cast hk'_le
        linarith
      push_cast
      -- Multiply by `(A.card - 1) > 0` and verify algebraic identity!
      have hmul_ineq :
          ((A.card : ℝ) - 1) * (((k' : ℝ) + 1) * ∑ a ∈ A, p a) ≤
            ((A.card : ℝ) - 1) * ((A.card : ℝ) * (p a₀ + ∑ u ∈ U', p u)) := by
        have hstep1 :
            (A.card : ℝ) * (((A.card : ℝ) - 1) * ∑ u ∈ U', p u) ≥
              (A.card : ℝ) * ((k' : ℝ) * (∑ a ∈ A, p a - p a₀)) := by
          have hm0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
          have hsub_eq : ∑ a ∈ A.erase a₀, p a = ∑ a ∈ A, p a - p a₀ := by linarith
          rw [← hsub_eq]
          exact mul_le_mul_of_nonneg_left hU'_sum hm0
        have hstep2 :
            ((A.card : ℝ) - 1 - (k' : ℝ)) * ∑ a ∈ A, p a ≤
              ((A.card : ℝ) - 1 - (k' : ℝ)) * ((A.card : ℝ) * p a₀) :=
          mul_le_mul_of_nonneg_left havg_a₀ (by linarith)
        nlinarith
      exact le_of_mul_le_mul_left hmul_ineq hm1_pos

/-- **Theorem 5.1 (`\label{th:tree-ratio}`, `DRAT+QDRAT.tex:93-95, 173-196`)**: for `2 ≤ |V|`,
given any feasible solution `(x, f)` to `(Const-DRAT)` (`\eqref{lpDBudgetQuotaAdditive}`) and
root-distance bound `IsBoundedRootDist D c r F`, there exists an out-tree `T` rooted at `r` such
that `c(T) ≤ 3 * (F + B) * n^{2/3} * ln n` and `Q / 2 ≤ p(T)`. -/
theorem th_tree_ratio {D : _root_.Digraph V} {r : V} {c p : V → ℝ}
    (hc : ∀ v, 0 ≤ c v) (hp : ∀ v, 0 ≤ p v) {B Q F : ℝ} (hcard2 : 2 ≤ Fintype.card V)
    {x : V → ℝ} {f : ∀ v : V, SimpleDirPath D r v → ℝ}
    (hfeas : IsFeasibleConstDRAT D r c p B Q x f)
    (hdist : IsBoundedRootDist D c r F) :
    ∃ T : Digraph.OutSubtree D r,
      T.weight c ≤
        3 * (F + B) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * Real.log (Fintype.card V) ∧
      Q / 2 ≤ T.weight p := by
  let S := dratSupport x
  let S₁ := dratS1 x
  let S₂ := dratS2 x
  have hsum_S : ∑ v : V, x v * p v = ∑ v ∈ S, x v * p v := by
    rw [Finset.sum_subset (Finset.subset_univ S)]
    intro v _ hv_notS
    have hx_le0 : x v ≤ 0 := not_lt.mp fun hpos ↦
      hv_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hpos⟩)
    have hx0 : x v = 0 := le_antisymm hx_le0 (hfeas.2.2.1 v).1
    simp [hx0]
  have hpart : S₁ ∪ S₂ = S := Finset.union_sdiff_of_subset (Finset.filter_subset _ S)
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_sdiff
  have hQ_split : Q ≤ (∑ v ∈ S₁, x v * p v) + ∑ v ∈ S₂, x v * p v := by
    have hq := hfeas.1
    rwa [hsum_S, ← hpart, Finset.sum_union hdisj] at hq
  by_cases hcase1 : Q / 2 ≤ ∑ v ∈ S₁, x v * p v
  · -- Case 1: `∑_{v ∈ S₁} x_v p_v ≥ Q / 2` -> apply Lemma 5.2 (`thSpanning_Sz`).
    obtain ⟨T, hS₁_sub, hT_cost⟩ := thSpanning_Sz hc hcard2 hfeas hdist
    refine ⟨T, hT_cost, ?_⟩
    calc
      Q / 2 ≤ ∑ v ∈ S₁, x v * p v := hcase1
      _ ≤ ∑ v ∈ S₁, 1 * p v := Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_right (hfeas.2.2.1 v).2 (hp v)
      _ = ∑ v ∈ S₁, p v := by simp
      _ ≤ T.weight p := Finset.sum_le_sum_of_subset_of_nonneg hS₁_sub fun v _ _ ↦ hp v
  · -- Case 2: `∑_{v ∈ S₂} x_v p_v ≥ Q / 2` -> select heavy prize subset `U_z ⊆ S₂` of size
    -- `≤ 2 n^{2/3}` (`DRAT+QDRAT.tex:178-195`).
    have hcase2 : Q / 2 ≤ ∑ v ∈ S₂, x v * p v := by linarith
    have hn2_r : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard2
    have hn_pos : (0 : ℝ) < Fintype.card V := by positivity
    have hpow13_ge1 : 1 ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hpow23_ge1 : 1 ≤ (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    have hpS₂_ge :
        (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) * (Q / 2) ≤ ∑ v ∈ S₂, p v := by
      calc
        (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) * (Q / 2)
            ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) * ∑ v ∈ S₂, x v * p v :=
          mul_le_mul_of_nonneg_left hcase2 (by positivity)
        _ = ∑ v ∈ S₂, ((Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) * x v) * p v := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun v _ ↦ by ring
        _ ≤ ∑ v ∈ S₂, 1 * p v := by
          refine Finset.sum_le_sum fun v hv ↦ ?_
          have hv_notS₁ : v ∉ S₁ := (Finset.mem_sdiff.mp hv).2
          have hvS : v ∈ S := (Finset.mem_sdiff.mp hv).1
          have hlt : x v < 1 / (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) :=
            not_le.mp fun hge ↦ hv_notS₁ (Finset.mem_filter.mpr ⟨hvS, hge⟩)
          have hmul_le1 : (Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) * x v ≤ 1 := by
            have hm := (lt_div_iff₀ (by positivity)).mp hlt
            linarith
          exact mul_le_mul_of_nonneg_right hmul_le1 (hp v)
        _ = ∑ v ∈ S₂, p v := by simp
    let k : ℕ := ⌊2 * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3)⌋₊
    have hk_le : (k : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) :=
      Nat.floor_le (by positivity)
    have hk_ge : (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) ≤ k := by
      have hgt : 2 * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) - 1 < k :=
        sub_lt_iff_lt_add.mpr (Nat.lt_floor_add_one _)
      linarith
    have hex_Uz : ∃ U_z ⊆ S₂,
        (U_z.card : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) ∧
        Q / 2 ≤ ∑ v ∈ U_z, p v := by
      by_cases hS₂_le : S₂.card ≤ k
      · refine ⟨S₂, Finset.Subset.rfl, ?_, ?_⟩
        · have hr : (S₂.card : ℝ) ≤ k := by exact_mod_cast hS₂_le
          exact hr.trans hk_le
        · by_cases hQ0 : Q ≤ 0
          · exact (div_nonpos_of_nonpos_of_nonneg hQ0 (by norm_num)).trans
              (Finset.sum_nonneg fun v _ ↦ hp v)
          · push Not at hQ0
            nlinarith
      · have hk_le_S₂ : k ≤ S₂.card := by omega
        obtain ⟨U_z, hUz_sub, hUz_card, hUz_sum⟩ := exists_subset_card_eq_sum_ge S₂ k hk_le_S₂
        refine ⟨U_z, hUz_sub, hUz_card ▸ hk_le, ?_⟩
        by_cases hQ0 : Q ≤ 0
        · exact (div_nonpos_of_nonpos_of_nonneg hQ0 (by norm_num)).trans
            (Finset.sum_nonneg fun v _ ↦ hp v)
        · push Not at hQ0
          have hS₂_le_n : (S₂.card : ℝ) ≤ Fintype.card V := by
            exact_mod_cast Finset.card_le_univ S₂
          have hk_lt_S₂_r : (k : ℝ) < S₂.card := by exact_mod_cast not_le.mp hS₂_le
          have hk_pos : 0 < (S₂.card : ℝ) := by linarith
          have hprod_n :
              (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) *
                ((Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) * (Q / 2)) =
              (Fintype.card V : ℝ) * (Q / 2) := by
            rw [← mul_assoc, ← Real.rpow_add hn_pos]
            norm_num
          have hge_prod :
              (S₂.card : ℝ) * (Q / 2) ≤ (S₂.card : ℝ) * ∑ u ∈ U_z, p u := by
            calc
              (S₂.card : ℝ) * (Q / 2)
                  ≤ (Fintype.card V : ℝ) * (Q / 2) :=
                mul_le_mul_of_nonneg_right hS₂_le_n (by positivity)
              _ = (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) *
                    ((Fintype.card V : ℝ) ^ ((1 : ℝ) / 3) * (Q / 2)) := hprod_n.symm
              _ ≤ (k : ℝ) * ∑ a ∈ S₂, p a :=
                mul_le_mul hk_ge hpS₂_ge (by positivity) (by positivity)
              _ ≤ (S₂.card : ℝ) * ∑ u ∈ U_z, p u := hUz_sum
          exact le_of_mul_le_mul_left hge_prod hk_pos
    obtain ⟨U_z, _, hUz_card, hUz_prize⟩ := hex_Uz
    have hcr_le_F : c r ≤ F := hdist.cost_le hc r
    have hF_nn : 0 ≤ F := (hc r).trans hcr_le_F
    have hB_nn : 0 ≤ B :=
      (Finset.sum_nonneg fun v _ ↦ mul_nonneg (hfeas.2.2.1 v).1 (hc v)).trans hfeas.2.1
    have hlog2_le : Real.log 2 ≤ Real.log (Fintype.card V) :=
      Real.log_le_log (by norm_num) hn2_r
    have hlog2_gt := Real.log_two_gt_d9
    obtain ⟨T, hUz_sub_T, hT_ne, hT_empty⟩ :=
      exists_outSubtree_of_paths_and_local hc hdist U_z ∅ U_z
        fun v hv ↦ ⟨v, hv, ⟨SimpleDirPath.refl _ v⟩⟩
    refine ⟨T, ?_,
      hUz_prize.trans (Finset.sum_le_sum_of_subset_of_nonneg hUz_sub_T fun v _ _ ↦ hp v)⟩
    rcases U_z.eq_empty_or_nonempty with hUz_emp | hUz_ne
    · rw [hT_empty hUz_emp hUz_emp]
      have hfactor_ge1 :
          1 ≤ 3 * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * Real.log (Fintype.card V) := by
        nlinarith
      calc
        c r ≤ (F + B) * 1 := by linarith
        _ ≤ (F + B) * (3 * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) *
              Real.log (Fintype.card V)) :=
          mul_le_mul_of_nonneg_left hfactor_ge1 (by linarith)
        _ = 3 * (F + B) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) *
              Real.log (Fintype.card V) := by ring
    · have hw := hT_ne hUz_ne
      simp only [Finset.sum_empty, add_zero] at hw
      have h2F :
          (U_z.card : ℝ) * F ≤ 2 * F * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) := by
        have hm := mul_le_mul_of_nonneg_right hUz_card hF_nn
        linarith
      have h3log : 2 ≤ 3 * Real.log (Fintype.card V) := by linarith
      have hprod_nn : 0 ≤ (F + B) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) := by positivity
      have hstep :
          2 * (F + B) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) ≤
            3 * (F + B) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) *
              Real.log (Fintype.card V) := by
        have hm := mul_le_mul_of_nonneg_left h3log hprod_nn
        linarith
      have hF_FB :
          2 * F * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) ≤
            2 * (F + B) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) := by
        have hm : 2 * F ≤ 2 * (F + B) := by linarith
        exact mul_le_mul_of_nonneg_right hm (by positivity)
      linarith

end SpanningS1AndTreeRatio

section TrimmingAndMainTheorems

variable {V : Type*}

private lemma foldr_disjoint_sum {α : Type*} [DecidableEq α] (f : α → ℝ) :
    ∀ (xs : List (Finset α)), xs.Pairwise Disjoint →
      ∑ a ∈ xs.foldr (· ∪ ·) ∅, f a = (xs.map fun s ↦ ∑ a ∈ s, f a).sum
  | [], _ => by simp
  | s :: xs, hpw => by
    obtain ⟨hd, hpw'⟩ := List.pairwise_cons.mp hpw
    have hdisj_fold : Disjoint s (xs.foldr (· ∪ ·) ∅) := by
      have haux : ∀ (zs : List (Finset α)), (∀ u ∈ zs, Disjoint s u) →
          Disjoint s (zs.foldr (· ∪ ·) ∅) := by
        intro zs hzs
        induction zs with
        | nil => simp
        | cons t zs' ih =>
          simp only [List.foldr_cons, Finset.disjoint_union_right]
          exact ⟨hzs t List.mem_cons_self, ih fun u hu ↦ hzs u (List.mem_cons_of_mem t hu)⟩
      exact haux xs hd
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [Finset.sum_union hdisj_fold, foldr_disjoint_sum f xs hpw']

private lemma list_exists_mem_mul_ge_sum {α : Type*} {xs : List α} (hne : xs ≠ [])
    (g : α → ℝ) :
    ∃ x ∈ xs, (xs.map g).sum ≤ (xs.length : ℝ) * g x := by
  induction xs with
  | nil => exact absurd rfl hne
  | cons a rest ih =>
    rcases rest with _ | ⟨b, rest'⟩
    · exact ⟨a, List.mem_cons_self, by simp⟩
    · obtain ⟨m, hm_mem, hm_ge⟩ := ih (List.cons_ne_nil b rest')
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
        Nat.cast_one] at hm_ge
      by_cases hle : g m ≤ g a
      · refine ⟨a, List.mem_cons_self, ?_⟩
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hlen_nn : (0 : ℝ) ≤ rest'.length := Nat.cast_nonneg _
        nlinarith
      · refine ⟨m, List.mem_cons_of_mem a hm_mem, ?_⟩
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        have hlen_nn : (0 : ℝ) ≤ rest'.length := Nat.cast_nonneg _
        nlinarith

/-- **Lemma 5.4 (`\label{coTrimmingProcess}`, `DRAT+QDRAT.tex:237-242`)**: in any `B`-proper
directed graph `D` (`B > 0`) with nonnegative costs `c` and prizes `p`, given `ε ∈ (0, 1]` and an
out-tree `T` rooted at `r` with `ε * B / 2 ≤ c(T)`, there exists an out-tree `T_hat` rooted at `r`
satisfying `ε * B / 2 ≤ c(T_hat) ≤ (1 + ε) * B` and
`ε * (p(T) / c(T)) / 4 ≤ p(T_hat) / c(T_hat)`. -/
theorem coTrimmingProcess [DecidableEq V] {D : _root_.Digraph V} {r : V} {c p : V → ℝ}
    (hc : ∀ v, 0 ≤ c v) (hp : ∀ v, 0 ≤ p v) {B ε : ℝ} (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hBproper : IsBProper D c r B) (T : Digraph.OutSubtree D r)
    (hcT_lo : ε * B / 2 ≤ T.weight c) :
    ∃ T_hat : Digraph.OutSubtree D r,
      ε * B / 2 ≤ T_hat.weight c ∧
      T_hat.weight c ≤ (1 + ε) * B ∧
      ε * (T.weight p / T.weight c) / 4 ≤ T_hat.weight p / T_hat.weight c := by
  have hcT_pos : 0 < T.weight c := lt_of_lt_of_le (by positivity) hcT_lo
  have hpT_nn : 0 ≤ T.weight p := Finset.sum_nonneg fun v _ ↦ hp v
  by_cases hcT_hi : T.weight c ≤ (1 + ε) * B
  · refine ⟨T, hcT_lo, hcT_hi, ?_⟩
    have hγ_nn : 0 ≤ T.weight p / T.weight c := div_nonneg hpT_nn hcT_pos.le
    nlinarith
  · push Not at hcT_hi
    have hheavy : B + ε * B < T.weight c := by linarith
    obtain ⟨T₀, L, _, _, hT₀_lo, hT₀_hi, hpw, hunion⟩ :=
      Digraph.exists_bhl_partition T (fun v _ ↦ hc v)
        (fun v _ ↦ hBproper.cost_le hc v) (by positivity) (by nlinarith) hheavy
    let allSets : List (Finset V) := T₀.verts :: L.map Digraph.BHLSubtreePiece.piece
    have hunion_eq : allSets.foldr (· ∪ ·) ∅ = T.verts := by
      have hfold : ∀ (ps : List (Digraph.BHLSubtreePiece T c (ε * B))),
          (T₀.verts :: ps.map Digraph.BHLSubtreePiece.piece).foldr (· ∪ ·) ∅ =
            ps.foldr (fun P acc ↦ P.piece ∪ acc) T₀.verts := by
        intro ps
        simp only [List.foldr_cons]
        have haux : ∀ (qs : List (Digraph.BHLSubtreePiece T c (ε * B))),
            T₀.verts ∪ (qs.map Digraph.BHLSubtreePiece.piece).foldr (· ∪ ·) ∅ =
              qs.foldr (fun P acc ↦ P.piece ∪ acc) T₀.verts := by
          intro qs
          induction qs with
          | nil => simp
          | cons q qs' ih =>
            simp only [List.map_cons, List.foldr_cons, ← ih]
            ext x
            simp only [Finset.mem_union]
            exact ⟨fun h ↦ h.elim Or.inl (fun h2 ↦ h2.elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr))
                |> fun h' ↦ match h' with
                  | Or.inl h1 => Or.inr (Or.inl h1)
                  | Or.inr (Or.inl h2) => Or.inl h2
                  | Or.inr (Or.inr h3) => Or.inr (Or.inr h3),
              fun h ↦ match h with
                | Or.inl h2 => Or.inr (Or.inl h2)
                | Or.inr (Or.inl h1) => Or.inl h1
                | Or.inr (Or.inr h3) => Or.inr (Or.inr h3)⟩
        exact haux ps
      exact (hfold L).trans hunion
    have hcost_sum : (allSets.map fun s ↦ ∑ a ∈ s, c a).sum = T.weight c := by
      rw [← foldr_disjoint_sum c allSets hpw, hunion_eq]
      rfl
    have hprize_sum : (allSets.map fun s ↦ ∑ a ∈ s, p a).sum = T.weight p := by
      rw [← foldr_disjoint_sum p allSets hpw, hunion_eq]
      rfl
    have hall_lo : ∀ s ∈ allSets, ε * B / 2 ≤ ∑ a ∈ s, c a := by
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hsL
      · exact hT₀_lo
      · obtain ⟨P, _, rfl⟩ := List.mem_map.mp hsL
        exact P.half_theta_le
    have hlen_bound : (allSets.length : ℝ) * (ε * B / 2) ≤ T.weight c := by
      rw [← hcost_sum]
      have hsum_lo : ∀ (ys : List (Finset V)), (∀ s ∈ ys, ε * B / 2 ≤ ∑ a ∈ s, c a) →
          (ys.length : ℝ) * (ε * B / 2) ≤ (ys.map fun s ↦ ∑ a ∈ s, c a).sum := by
        intro ys hlo
        induction ys with
        | nil => simp
        | cons s rest ih =>
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
          have hs := hlo s List.mem_cons_self
          have hrest := ih fun t ht ↦ hlo t (List.mem_cons_of_mem s ht)
          linarith
      exact hsum_lo allSets hall_lo
    obtain ⟨S_best, hS_mem, hS_max⟩ :=
      list_exists_mem_mul_ge_sum (List.cons_ne_nil T₀.verts _) (fun s ↦ ∑ a ∈ s, p a)
    rw [hprize_sum] at hS_max
    have hS_prize_ge :
        (ε * B / 2) * (T.weight p / T.weight c) ≤ ∑ a ∈ S_best, p a := by
      have hlen_pos : (0 : ℝ) < allSets.length := by
        dsimp only [allSets]
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
        positivity
      have hp_mul :
          (ε * B / 2) * T.weight p ≤ T.weight c * ∑ a ∈ S_best, p a := by
        calc
          (ε * B / 2) * T.weight p
              ≤ (ε * B / 2) * ((allSets.length : ℝ) * ∑ a ∈ S_best, p a) :=
            mul_le_mul_of_nonneg_left hS_max (by positivity)
          _ = ((allSets.length : ℝ) * (ε * B / 2)) * ∑ a ∈ S_best, p a := by ring
          _ ≤ T.weight c * ∑ a ∈ S_best, p a :=
            mul_le_mul_of_nonneg_right hlen_bound (Finset.sum_nonneg fun a _ ↦ hp a)
      rw [mul_div_assoc', div_le_iff₀ hcT_pos, mul_comm (∑ a ∈ S_best, p a)]
      exact hp_mul
    -- Realize `S_best` as a subset of an `OutSubtree D r` `T_hat` with cost in `[εB/2, (1+ε)B]`!
    have hex_That : ∃ T_hat : Digraph.OutSubtree D r,
        S_best ⊆ T_hat.verts ∧
        ε * B / 2 ≤ T_hat.weight c ∧
        T_hat.weight c ≤ (1 + ε) * B := by
      rcases List.mem_cons.mp hS_mem with rfl | hSL
      · exact ⟨T₀, Finset.Subset.rfl, hT₀_lo, by linarith⟩
      · obtain ⟨P, _, rfl⟩ := List.mem_map.mp hSL
        obtain ⟨Sv, hSv_verts, _⟩ := P.exists_subtree
        obtain ⟨Q_r, hQ_cost⟩ := hBproper P.anchor
        obtain ⟨T_hat, _, _, hSv_sub, _, hSv_wt_le, hThat_hi⟩ :=
          attach_path_to_outSubtree Q_r Sv hc
        have hpiece_sub : P.piece ⊆ Sv.verts := hSv_verts ▸ Finset.subset_insert P.anchor P.piece
        have herase_eq : Sv.verts.erase P.anchor = P.piece.erase P.anchor := by
          rw [hSv_verts, Finset.erase_insert_eq_erase]
        refine ⟨T_hat, hpiece_sub.trans hSv_sub, ?_, ?_⟩
        · exact P.half_theta_le.trans
            ((Finset.sum_le_sum_of_subset_of_nonneg hpiece_sub fun x _ _ ↦ hc x).trans hSv_wt_le)
        · rw [herase_eq] at hThat_hi
          linarith [P.erase_le_theta]
    obtain ⟨T_hat, hsub_That, hThat_lo, hThat_hi⟩ := hex_That
    refine ⟨T_hat, hThat_lo, hThat_hi, ?_⟩
    have hThat_pos : 0 < T_hat.weight c := lt_of_lt_of_le (by positivity) hThat_lo
    have hThat_p : (ε * B / 2) * (T.weight p / T.weight c) ≤ T_hat.weight p :=
      hS_prize_ge.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub_That fun x _ _ ↦ hp x)
    rw [le_div_iff₀ hThat_pos]
    have hγ_nn : 0 ≤ T.weight p / T.weight c := div_nonneg hpT_nn hcT_pos.le
    have hThat_le_2B : T_hat.weight c ≤ 2 * B := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hThat_le_2B
      (show 0 ≤ ε * (T.weight p / T.weight c) / 4 by positivity)
    linarith

/-- **Lemma 5.3 (`\label{lmBateniTrimmingProcess}`, `DRAT+QDRAT.tex:231-233`, Lemma 3 in Bateni–
Hajiaghayi–Liaghat 2018)**: undirected specialization of `coTrimmingProcess` on
`UndirRootedTree G r`. -/
theorem lmBateniTrimmingProcess [DecidableEq V] {G : SimpleGraph V} {r : V} {c' p' : V → ℝ}
    (hc : ∀ v, 0 ≤ c' v) (hp : ∀ v, 0 ≤ p' v) {B ε : ℝ} (hB : 0 < B) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hBproper : IsBProper (Digraph.bidirected G) c' r B) (T : UndirRootedTree G r)
    (hcT_lo : ε * B / 2 ≤ T.cost c') :
    ∃ T' : UndirRootedTree G r,
      ε * B / 2 ≤ T'.cost c' ∧
      T'.cost c' ≤ (1 + ε) * B ∧
      ε * ((∑ v ∈ T.verts, p' v) / T.cost c') / 4 ≤
        (∑ v ∈ T'.verts, p' v) / T'.cost c' := by
  obtain ⟨T_dir, hT_verts⟩ := T.exists_outSubtree
  have hc_dir : T_dir.weight c' = T.cost c' := by
    rw [Digraph.OutSubtree.weight_eq_sum, UndirRootedTree.cost_eq_sum, hT_verts]
  have hp_dir : T_dir.weight p' = ∑ v ∈ T.verts, p' v := by
    rw [Digraph.OutSubtree.weight_eq_sum, hT_verts]
  obtain ⟨T_hat, hlo, hhi, hrat⟩ :=
    coTrimmingProcess hc hp hB hε0 hε1 hBproper T_dir (hc_dir ▸ hcT_lo)
  refine ⟨outSubtreeToUndirRootedTree T_hat, ?_, ?_, ?_⟩
  · rwa [outSubtreeToUndirRootedTree_cost]
  · rwa [outSubtreeToUndirRootedTree_cost]
  · rw [outSubtreeToUndirRootedTree_verts, outSubtreeToUndirRootedTree_cost,
      ← hp_dir, ← hc_dir]
    exact (Digraph.OutSubtree.weight_eq_sum T_hat p') ▸ hrat

/-- **Theorem 3.3 (`\label{thDQuotaTree}`, `Summary-Contribution.tex:89-91`,
`DRAT+QDRAT.tex:218-219`)**: for `2 ≤ |V|`, `ε > 0`, any reference feasible `Q-DRAT` solution
`T_opt`, LP solution `(x, f)` feasible for `(Const-DRAT)` at `B = optQ ≤ c(T_opt)` and `Q = I.Q`,
and root-distance bound `(1 + ε) * c(T_opt)`, the algorithm computes an out-tree `T` rooted at
`I.r` with `I.Q / 2 ≤ p(T)` and `c(T) ≤ 6 * (1 + ε) * n^{2/3} * ln n * c(T_opt)`. -/
theorem thDQuotaTree [Fintype V] [DecidableEq V] (I : QDRATInstance V)
    (hcard2 : 2 ≤ Fintype.card V) {ε : ℝ} (hε : 0 < ε)
    (T_opt : Digraph.OutSubtree I.D I.r) {optQ : ℝ}
    {x : V → ℝ} {f : ∀ v : V, SimpleDirPath I.D I.r v → ℝ}
    (hfeas : IsFeasibleConstDRAT I.D I.r I.c I.p optQ I.Q x f)
    (hoptQ_le : optQ ≤ T_opt.weight I.c)
    (hdist : IsBoundedRootDist I.D I.c I.r ((1 + ε) * T_opt.weight I.c)) :
    ∃ T : Digraph.OutSubtree I.D I.r,
      I.Q / 2 ≤ T.weight I.p ∧
      T.weight I.c ≤
        6 * (1 + ε) * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * Real.log (Fintype.card V) *
          T_opt.weight I.c := by
  obtain ⟨T, hcost, hprize⟩ :=
    th_tree_ratio I.c_nonneg I.p_nonneg hcard2 hfeas hdist
  refine ⟨T, hprize, ?_⟩
  have hn2_r : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard2
  have hlog_nn : 0 ≤ Real.log (Fintype.card V) := Real.log_nonneg (by linarith)
  have hprod_nn :
      0 ≤ (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * Real.log (Fintype.card V) := by positivity
  have hFB_le : (1 + ε) * T_opt.weight I.c + optQ ≤ 2 * (1 + ε) * T_opt.weight I.c := by
    have hopt_nn : 0 ≤ T_opt.weight I.c :=
      (I.c_nonneg I.r).trans (Finset.single_le_sum (fun v _ ↦ I.c_nonneg v) T_opt.root_mem)
    nlinarith
  have hmul := mul_le_mul_of_nonneg_right hFB_le hprod_nn
  linarith

/-- **Theorem 3.2 (`\label{thMainDBudget}`, `Summary-Contribution.tex:83-85`,
`DRAT+QDRAT.tex:248-251`)**: for `2 ≤ |V|`, `ε ∈ (0, 1]`, `B`-proper `I.D`, and an optimal
fractional solution `(x, f)` of `B-DRAT-LP` at `(B := I.B, Q := optB)` upper-bounding all feasible
trees (`∀ T_opt, I.IsFeasible T_opt → T_opt.weight I.p ≤ optB`), there exists an out-tree `T_hat`
rooted at `I.r` achieving a bicriteria `(1 + ε, 96 * n^{2/3} * ln n / ε²)`-approximation for
`B-DRAT`. -/
theorem thMainDBudget [Fintype V] [DecidableEq V] (I : BDRATInstance V)
    (hcard2 : 2 ≤ Fintype.card V) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hBproper : IsBProper I.D I.c I.r I.B) {optB : ℝ}
    {x : V → ℝ} {f : ∀ v : V, SimpleDirPath I.D I.r v → ℝ}
    (hfeas : IsFeasibleConstDRAT I.D I.r I.c I.p I.B optB x f)
    (hoptB_ub : ∀ T_opt : Digraph.OutSubtree I.D I.r, I.IsFeasible T_opt →
      T_opt.weight I.p ≤ optB) :
    ∃ T_hat : Digraph.OutSubtree I.D I.r,
      I.IsBicriteriaApprox (1 + ε)
        (96 * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * Real.log (Fintype.card V) / ε ^ 2) T_hat := by
  let α : ℝ := 96 * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * Real.log (Fintype.card V) / ε ^ 2
  have hn2_r : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard2
  have hpow23_ge1 : 1 ≤ (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) :=
    Real.one_le_rpow (by linarith) (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log (Fintype.card V) :=
    Real.log_le_log (by norm_num) hn2_r
  have hlog2_gt := Real.log_two_gt_d9
  have hlog_pos : 0 < Real.log (Fintype.card V) := by linarith
  have hα_pos : 0 < α := by positivity
  have hα_ge2 : 2 ≤ α := by
    have hε2_le1 : ε ^ 2 ≤ 1 := by nlinarith
    have hnum_ge : 2 * ε ^ 2 ≤
        96 * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * Real.log (Fintype.card V) := by
      nlinarith
    exact (le_div_iff₀ (by positivity)).mpr hnum_ge
  obtain ⟨T, hT_cost, hT_prize⟩ :=
    th_tree_ratio I.c_nonneg I.p_nonneg hcard2 hfeas hBproper
  have hT_cost6 :
      T.weight I.c ≤
        6 * I.B * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * Real.log (Fintype.card V) := by
    linarith
  by_cases hT_le_bud : T.weight I.c ≤ (1 + ε) * I.B
  · refine ⟨T, hT_le_bud, fun T_opt hT_opt ↦ ?_⟩
    have hp_opt_nn : 0 ≤ T_opt.weight I.p :=
      Finset.sum_nonneg fun v _ ↦ I.p_nonneg v
    have hle_optB := hoptB_ub T_opt hT_opt
    have hdiv_le2 : T_opt.weight I.p / α ≤ T_opt.weight I.p / 2 :=
      div_le_div_of_nonneg_left hp_opt_nn (by norm_num) hα_ge2
    change T_opt.weight I.p / α ≤ T.weight I.p
    linarith
  · push Not at hT_le_bud
    have hB_pos := I.B_pos
    have hcT_lo : ε * I.B / 2 ≤ T.weight I.c := by nlinarith
    obtain ⟨T_hat, hThat_lo, hThat_hi, hThat_rat⟩ :=
      coTrimmingProcess I.c_nonneg I.p_nonneg hB_pos hε0 hε1 hBproper T hcT_lo
    refine ⟨T_hat, hThat_hi, fun T_opt hT_opt ↦ ?_⟩
    have hle_optB := hoptB_ub T_opt hT_opt
    have hpT_ge : T_opt.weight I.p / 2 ≤ T.weight I.p := by linarith
    have hcT_pos : 0 < T.weight I.c := lt_of_lt_of_le (by positivity) hcT_lo
    have hThat_pos : 0 < T_hat.weight I.c := lt_of_lt_of_le (by positivity) hThat_lo
    have hp_opt_nn : 0 ≤ T_opt.weight I.p :=
      Finset.sum_nonneg fun v _ ↦ I.p_nonneg v
    -- `p(T_hat) ≥ c(T_hat) * ε / 4 * (p(T) / c(T)) ≥ (ε B / 2) * (ε / 4) * (p(T_opt) / 2) / (6 B
    -- n^{2/3} ln n)`
    have h1 :
        (ε * I.B / 2) * (ε * (T.weight I.p / T.weight I.c) / 4) ≤ T_hat.weight I.p := by
      have hm1 := (le_div_iff₀ hThat_pos).mp hThat_rat
      have hrat_nn : 0 ≤ ε * (T.weight I.p / T.weight I.c) / 4 := by
        have hpT_nn : 0 ≤ T.weight I.p := Finset.sum_nonneg fun v _ ↦ I.p_nonneg v
        positivity
      calc
        (ε * I.B / 2) * (ε * (T.weight I.p / T.weight I.c) / 4)
            ≤ (ε * (T.weight I.p / T.weight I.c) / 4) * T_hat.weight I.c := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hThat_lo hrat_nn
        _ ≤ T_hat.weight I.p := hm1
    have hγ_ge :
        (T_opt.weight I.p / 2) /
          (6 * I.B * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * Real.log (Fintype.card V)) ≤
        T.weight I.p / T.weight I.c := by
      rw [div_le_div_iff₀ (by positivity) hcT_pos]
      exact mul_le_mul hpT_ge hT_cost6 hcT_pos.le (Finset.sum_nonneg fun v _ ↦ I.p_nonneg v)
    have h2 :
        T_opt.weight I.p / α =
          (ε * I.B / 2) *
            (ε * ((T_opt.weight I.p / 2) /
              (6 * I.B * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) *
                Real.log (Fintype.card V))) / 4) := by
      dsimp only [α]
      field_simp [hB_pos.ne', hε0.ne', hlog_pos.ne']
      ring
    rw [h2]
    have hm_γ :
        (ε * I.B / 2) *
          (ε * ((T_opt.weight I.p / 2) /
            (6 * I.B * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * Real.log (Fintype.card V))) / 4) ≤
        (ε * I.B / 2) * (ε * (T.weight I.p / T.weight I.c) / 4) := by
      have hinner :
          ε * ((T_opt.weight I.p / 2) /
            (6 * I.B * (Fintype.card V : ℝ) ^ ((2 : ℝ) / 3) * Real.log (Fintype.card V))) / 4 ≤
          ε * (T.weight I.p / T.weight I.c) / 4 := by
        have hm := mul_le_mul_of_nonneg_left hγ_ge hε0.le
        linarith
      exact mul_le_mul_of_nonneg_left hinner (by positivity)
    exact hm_γ.trans h1

/-- Non-degenerate joint-hypothesis witness on `Fin 4` demonstrating simultaneous satisfiability of
all hypotheses of `thMainDBudget` and `thDQuotaTree`. -/
theorem drat_nonvacuous_fin4 :
    let D : _root_.Digraph (Fin 4) := { Adj := fun u v ↦ u = 0 ∧ v ≠ 0 }
    let IB : BDRATInstance (Fin 4) := {
      D := D
      c := fun _ ↦ 1
      p := fun v ↦ if v = 0 then 0 else 2
      c_nonneg := fun _ ↦ by norm_num
      p_nonneg := fun v ↦ by by_cases hv : v = 0 <;> simp [hv]
      r := 0
      B := 4
      B_pos := by norm_num
    }
    IsBProper IB.D IB.c IB.r IB.B ∧
    ∃ T_hat : Digraph.OutSubtree IB.D IB.r,
      IB.IsBicriteriaApprox (1 + 1 / 2)
        (96 * (Fintype.card (Fin 4) : ℝ) ^ ((2 : ℝ) / 3) * Real.log (Fintype.card (Fin 4)) /
          (1 / 2) ^ 2) T_hat := by
  intro D IB
  have hBprop : IsBProper IB.D IB.c IB.r IB.B := by
    intro v
    by_cases hv : v = 0
    · subst v
      exact ⟨SimpleDirPath.refl _ 0, by simp [IB]⟩
    · let P : SimpleDirPath D 0 v := {
        verts := [0, v]
        ne_nil := List.cons_ne_nil 0 [v]
        head_eq := rfl
        getLast_eq := rfl
        nodup := by simp [Ne.symm hv]
        isChain := List.isChain_cons_cons.mpr ⟨⟨rfl, hv⟩, List.isChain_singleton v⟩
      }
      refine ⟨P, ?_⟩
      have hcard : P.vertSet.card ≤ 2 := List.toFinset_card_le [0, v]
      have hcost : P.cost IB.c = (P.vertSet.card : ℝ) := by
        rw [SimpleDirPath.cost_eq_sum]
        simp [IB]
      have h2 : (P.vertSet.card : ℝ) ≤ 2 := by exact_mod_cast hcard
      change P.cost IB.c ≤ 4
      linarith
  refine ⟨hBprop, ?_⟩
  -- Maximizing `∑ x_v p_v` over feasible `(Const-DRAT)` solutions on `Fin 4`: since `x_v ≤ 1` and
  -- `∑ p_v = 6`, `optB := 6` upper-bounds every tree, and the full star tree achieves `c = 4, p =
  -- 6`!
  have hreach_all : ∀ v ∈ (Finset.univ : Finset (Fin 4)),
      Relation.ReflTransGen (fun a b ↦ a ∈ Finset.univ ∧ b ∈ Finset.univ ∧ D.Adj a b) 0 v := by
    intro v _
    by_cases hv : v = 0
    · subst v; exact .refl
    · exact .single ⟨Finset.mem_univ _, Finset.mem_univ _, rfl, hv⟩
  obtain ⟨T_star, hT_verts, _⟩ :=
    Digraph.exists_spanning_outSubtree (D := D) (r := 0) le_rfl (Finset.mem_univ 0) hreach_all
  have hc_star : T_star.weight IB.c ≤ IB.B := by
    rw [Digraph.OutSubtree.weight_eq_sum, hT_verts]
    simp [IB]
  have hp_star : (6 : ℝ) ≤ T_star.weight IB.p := by
    have hsum : ∑ v ∈ (Finset.univ : Finset (Fin 4)), IB.p v = 6 := by
      simp [Fin.sum_univ_four, IB]
      norm_num
    rw [Digraph.OutSubtree.weight_eq_sum, hT_verts, hsum]
  obtain ⟨x, f, hfeas, _, _⟩ := lmAdditiveLPOptimality T_star hc_star hp_star
  have hub : ∀ T_opt : Digraph.OutSubtree IB.D IB.r, IB.IsFeasible T_opt →
      T_opt.weight IB.p ≤ 6 := by
    intro T_opt _
    have hsum : ∑ v ∈ (Finset.univ : Finset (Fin 4)), IB.p v = 6 := by
      simp [Fin.sum_univ_four, IB]
      norm_num
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun v _ _ ↦ IB.p_nonneg v).trans_eq hsum
  exact thMainDBudget IB (by simp) (by norm_num) (by norm_num) hBprop hfeas hub

end TrimmingAndMainTheorems

end Papers.arxiv_2211_03653
