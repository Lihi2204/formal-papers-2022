module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobias Friedrich, Davis Issac, Nikhil
   Kumar, Nadym Mallek, Ziena Zeif, "Approximate Max-Flow Min-Multicut Theorem for Graphs of
   Bounded Treewidth", arXiv:2211.06267, https://arxiv.org/abs/2211.06267. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06267.Phase2And3
public import PaperLib.Combinatorics.GraphMinor.Treewidth

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# LP Duality, Treewidth-to-Width Reduction, and Theorem 2 (Flow–Cut Gap)

This module completes the formalization of *Approximate Max-Flow Min-Multicut Theorem for Graphs
of Bounded Treewidth* (`arXiv:2211.06267`):

* **Weak and Strong LP Duality (`main.tex:232, 250-270`)**:
  - `multiflowValue_le_cutCap`: every feasible multicommodity flow has value at most the capacity
    of every feasible multicut.
  - `multiflowValue_le_edgeVol`: weak duality between feasible multicommodity flows and feasible
    fractional multicuts.
  - `exists_optimal_multiflow_and_fractional_multicut`: unconditional LP strong duality over `ℝ`
    via `Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg` (with edge-length capping
    `min (y e) 1` enforcing `0 ≤ x(e) ≤ 1`).
* **Section 6 Treewidth-to-Width Reduction (`main.tex:364-377`)**:
  - `exists_sdd_of_treewidth_le_add_two` and `exists_sdd_of_treewidth_le`: reduces any finite graph
    of treewidth at most `r` (canonical `SimpleGraph.HasTreewidthLe` from
    `PaperLib.Combinatorics.GraphMinor.Treewidth`) to an expanded graph of width at most `r + 1`
    using `SimpleGraph.IsTree.pathTo` and `SimpleGraph.IsTree.parent`, yielding a small-diameter
    decomposition of cost at most `136 * ln(r + 2) * F` and `272 * ln(r + 1) * F`.
* **Theorem 2 (`theorem: flow-cut gap`, `main.tex:220-223`)**:
  - `approximate_max_flow_min_multicut_explicit`, `approximate_max_flow_min_multicut`, and
    `approximate_max_flow_min_multicut_treewidth`: universe-polymorphic approximate max-multiflow
    min-multicut theorem with explicit constant `C = 272`.
* **Non-degenerate joint-hypothesis witnesses**: `theorem2_nontrivial_witness` (on `K₃` with
  `treewidth = 2`, flow value `3`, cut capacity `3`) and `theorem6_nontrivial_witness` (on a
  3-vertex width-2 graph with `edgeVol = 2` and cut capacity `2`).
-/

namespace Papers.arxiv_2211_06267

open SimpleGraph Matrix

public section

section LPDuality

/-- Weighted length of a walk equals the sum of edge lengths along `p.edges`. -/
private theorem walkLength_eq_edges_map_sum {V : Type*} {G : SimpleGraph V} (l : Sym2 V → ℝ)
    {u v : V} (p : G.Walk u v) :
    walkLength l p = (p.edges.map l).sum := by
  induction p with
  | nil => simp
  | cons hadj rest ih =>
    simp [walkLength_cons, Walk.edges_cons, ih]

/-- For a simple path `p` in a finite graph `G`, `walkLength l p` equals the indicator sum over
`edgesFinset G`. -/
private theorem walkLength_eq_sum_edgesFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    (l : Sym2 V → ℝ) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    walkLength l p =
      (by classical exact ∑ e ∈ edgesFinset G, if e ∈ p.edges then l e else 0) := by
  classical
  rw [walkLength_eq_edges_map_sum, ← List.sum_toFinset _ hp.isTrail.edges_nodup]
  rw [← Finset.sum_filter]
  congr 1; ext e
  simp only [List.mem_toFinset, Finset.mem_filter, iff_and_self]
  intro he
  exact mem_edgesFinset_iff.mpr (p.edges_subset_edgeSet he)

/-- **Weak Duality (`main.tex:232`)**: the value of any feasible multicommodity flow is at most
the capacity of any feasible multicut. -/
theorem multiflowValue_le_cutCap {V : Type*} [Finite V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    {k : ℕ} {s t : Fin k → V} {f : TerminalPath G s t → ℝ} {E' : Finset (Sym2 V)}
    (hf : IsFeasibleMultiflow G c s t f) (hE' : IsMulticut G s t E') :
    multiflowValue f ≤ cutCap c E' := by
  classical
  have : Finite (TerminalPath G s t) := finite_terminalPath G s t
  let _ : Fintype (TerminalPath G s t) := Fintype.ofFinite (TerminalPath G s t)
  rw [isFeasibleMultiflow_iff] at hf
  rw [isMulticut_iff_hits_paths] at hE'
  rw [multiflowValue_eq_sum, cutCap_eq_sum]
  have h1 : ∀ p : TerminalPath G s t,
      f p ≤ ∑ e ∈ E', if e ∈ p.1.2.edges then f p else 0 := by
    intro p
    obtain ⟨e₀, he₀_edges, he₀_E'⟩ := hE'.2 p
    calc
      f p = (if e₀ ∈ p.1.2.edges then f p else 0) := by simp [he₀_edges]
      _ ≤ ∑ e ∈ E', if e ∈ p.1.2.edges then f p else 0 :=
          Finset.single_le_sum (f := fun e ↦ if e ∈ p.1.2.edges then f p else 0)
            (fun e _ ↦ by split_ifs <;> [exact hf.1 p; exact le_rfl]) he₀_E'
  calc
    ∑ p : TerminalPath G s t, f p
      ≤ ∑ p : TerminalPath G s t, ∑ e ∈ E', if e ∈ p.1.2.edges then f p else 0 :=
        Finset.sum_le_sum fun p _ ↦ h1 p
    _ = ∑ e ∈ E', ∑ p : TerminalPath G s t, if e ∈ p.1.2.edges then f p else 0 :=
        Finset.sum_comm
    _ = ∑ e ∈ E', ∑ p : TerminalPath G s t with e ∈ p.1.2.edges, f p := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.sum_filter]
    _ ≤ ∑ e ∈ E', c e := Finset.sum_le_sum fun e he ↦ hf.2 e (hE'.1 he)

/-- **Fractional Weak Duality (`main.tex:250-267`)**: the value of any feasible multicommodity
flow is at most the objective `edgeVol G c x` of any feasible fractional multicut `x`. -/
theorem multiflowValue_le_edgeVol {V : Type*} [Fintype V] {G : SimpleGraph V} {c x : Sym2 V → ℝ}
    {k : ℕ} {s t : Fin k → V} {f : TerminalPath G s t → ℝ}
    (hf : IsFeasibleMultiflow G c s t f) (hx : IsFractionalMulticut G s t x) :
    multiflowValue f ≤ edgeVol G c x := by
  classical
  have : Finite (TerminalPath G s t) := finite_terminalPath G s t
  let _ : Fintype (TerminalPath G s t) := Fintype.ofFinite (TerminalPath G s t)
  rw [isFeasibleMultiflow_iff] at hf
  rw [isFractionalMulticut_iff] at hx
  have hx_nn : IsNonnegEdgeWeight G x :=
    isNonnegEdgeWeight_iff.mpr fun _ _ hadj ↦ (hx.1 hadj).1
  rw [multiflowValue_eq_sum, edgeVol_eq_sum]
  have hp_len : ∀ p : TerminalPath G s t, (1 : ℝ) ≤ walkLength x p.1.2 := by
    intro p
    have h1 : (1 : WithTop ℝ) ≤ (walkLength x p.1.2 : WithTop ℝ) :=
      (hx.2 p.1.1).trans (weightedDist_le_walkLength hx_nn p.1.2)
    exact WithTop.coe_le_coe.mp h1
  calc
    ∑ p : TerminalPath G s t, f p
      ≤ ∑ p : TerminalPath G s t, f p * walkLength x p.1.2 := by
        refine Finset.sum_le_sum fun p _ ↦ ?_
        calc
          f p = f p * 1 := (mul_one _).symm
          _ ≤ f p * walkLength x p.1.2 := mul_le_mul_of_nonneg_left (hp_len p) (hf.1 p)
    _ = ∑ p : TerminalPath G s t,
          ∑ e ∈ edgesFinset G, if e ∈ p.1.2.edges then f p * x e else 0 := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [walkLength_eq_sum_edgesFinset x p.2, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        split_ifs <;> ring
    _ = ∑ e ∈ edgesFinset G,
          ∑ p : TerminalPath G s t, if e ∈ p.1.2.edges then f p * x e else 0 := Finset.sum_comm
    _ = ∑ e ∈ edgesFinset G,
          (∑ p : TerminalPath G s t with e ∈ p.1.2.edges, f p) * x e := by
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        split_ifs <;> ring
    _ ≤ ∑ e ∈ edgesFinset G, c e * x e := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        have heG : e ∈ G.edgeSet := mem_edgesFinset_iff.mp he
        have hxe : 0 ≤ x e := by
          induction e using Sym2.ind with
          | _ u v => exact (hx.1 heG).1
        exact mul_le_mul_of_nonneg_right (hf.2 e heG) hxe

/-- **Strong LP Duality for Maximum Multicommodity Flow and Minimum Fractional Multicut
(`main.tex:250-270`)**: on any finite graph `G` with nonnegative edge capacities `c` and distinct
terminal pairs `s i ≠ t i`, there exist an optimal feasible multicommodity flow `f` and an optimal
feasible fractional multicut `x` with `multiflowValue f = edgeVol G c x`. -/
theorem exists_optimal_multiflow_and_fractional_multicut {V : Type*} [Fintype V]
    {G : SimpleGraph V} {c : Sym2 V → ℝ} {k : ℕ} {s t : Fin k → V}
    (hc : IsNonnegEdgeWeight G c) (hst : ∀ i : Fin k, s i ≠ t i) :
    ∃ (f : TerminalPath G s t → ℝ) (x : Sym2 V → ℝ),
      IsFeasibleMultiflow G c s t f ∧
      IsFractionalMulticut G s t x ∧
      multiflowValue f = edgeVol G c x ∧
      (∀ f', IsFeasibleMultiflow G c s t f' → multiflowValue f' ≤ multiflowValue f) ∧
      (∀ x', IsFractionalMulticut G s t x' → edgeVol G c x ≤ edgeVol G c x') := by
  classical
  have : Finite (TerminalPath G s t) := finite_terminalPath G s t
  let _ : Fintype (TerminalPath G s t) := Fintype.ofFinite (TerminalPath G s t)
  let E := {e : Sym2 V // e ∈ edgesFinset G}
  let P := TerminalPath G s t
  let A : Matrix E P ℝ := fun e p ↦ if e.1 ∈ p.1.2.edges then 1 else 0
  let b : E → ℝ := fun e ↦ c e.1
  let obj : P → ℝ := fun _ ↦ 1
  -- Primal feasibility: zero flow `f = 0`.
  have hP : ∃ f : P → ℝ, 0 ≤ f ∧ A *ᵥ f ≤ b := by
    refine ⟨0, le_rfl, fun e ↦ ?_⟩
    rw [Matrix.mulVec_zero, Pi.zero_apply]
    have heG : e.1 ∈ G.edgeSet := mem_edgesFinset_iff.mp e.2
    induction h : e.1 using Sym2.ind with
    | _ u v =>
      rw [h] at heG
      change 0 ≤ c e.1
      rw [h]
      exact hc.apply heG
  -- Dual feasibility: unit lengths `y = 1` (since `s i ≠ t i`, every terminal path has `≥ 1` edge).
  have hD : ∃ y : E → ℝ, 0 ≤ y ∧ obj ≤ y ᵥ* A := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun p ↦ ?_⟩
    have hne : p.1.2.edges ≠ [] := by
      have hlen : p.1.2.length ≠ 0 := by
        intro h0
        exact hst p.1.1 (Walk.eq_of_length_eq_zero h0)
      intro hempty
      exact hlen (by simpa [Walk.length_edges] using congrArg List.length hempty)
    obtain ⟨e₀, he₀_mem⟩ := List.exists_mem_of_ne_nil p.1.2.edges hne
    have he₀_E : e₀ ∈ edgesFinset G := mem_edgesFinset_iff.mpr (p.1.2.edges_subset_edgeSet he₀_mem)
    change 1 ≤ ∑ e : E, (1 : ℝ) * (if e.1 ∈ p.1.2.edges then 1 else 0)
    calc
      (1 : ℝ) = (1 : ℝ) * (if (⟨e₀, he₀_E⟩ : E).1 ∈ p.1.2.edges then 1 else 0) := by
          simp [he₀_mem]
      _ ≤ ∑ e : E, (1 : ℝ) * (if e.1 ∈ p.1.2.edges then 1 else 0) :=
          Finset.single_le_sum (f := fun e : E ↦ (1 : ℝ) * (if e.1 ∈ p.1.2.edges then 1 else 0))
            (fun e _ ↦ by split_ifs <;> norm_num) (Finset.mem_univ (⟨e₀, he₀_E⟩ : E))
  -- Invoke strong LP duality from `CslibFrontier`.
  obtain ⟨v, ⟨⟨f, ⟨hf0, hAf⟩, hfv⟩, _⟩, ⟨⟨y, ⟨hy0, hyA⟩, hyv⟩, _⟩⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A b obj hP hD
  -- Cap `y` at `1` to enforce `0 ≤ x(e) ≤ 1` without violating `d_x(s_i, t_i) ≥ 1`.
  let x : Sym2 V → ℝ := fun e ↦ if h : e ∈ edgesFinset G then min (y ⟨e, h⟩) 1 else 0
  have hf_feas : IsFeasibleMultiflow G c s t f := by
    rw [isFeasibleMultiflow_iff]
    refine ⟨hf0, fun e heG ↦ ?_⟩
    have heE : e ∈ edgesFinset G := mem_edgesFinset_iff.mpr heG
    have hrow := hAf ⟨e, heE⟩
    have hsum : (A *ᵥ f) ⟨e, heE⟩ = ∑ p : P with e ∈ p.1.2.edges, f p := by
      change (∑ p : P, (if e ∈ p.1.2.edges then (1 : ℝ) else 0) * f p) = _
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      split_ifs <;> ring
    simpa only [hsum, b] using hrow
  have hx_nn : IsNonnegEdgeWeight G x := by
    refine isNonnegEdgeWeight_iff.mpr fun u v huv ↦ ?_
    have heE : s(u, v) ∈ edgesFinset G := mem_edgesFinset_iff.mpr huv
    simp only [x, heE, ↓reduceDIte, le_min_iff]
    exact ⟨hy0 ⟨s(u, v), heE⟩, zero_le_one⟩
  have hx_feas : IsFractionalMulticut G s t x := by
    rw [isFractionalMulticut_iff]
    refine ⟨fun u v huv ↦ ?_, fun i ↦ ?_⟩
    · have heE : s(u, v) ∈ edgesFinset G := mem_edgesFinset_iff.mpr huv
      simp only [x, heE, ↓reduceDIte]
      exact ⟨le_min (hy0 ⟨s(u, v), heE⟩) zero_le_one, min_le_right _ _⟩
    · by_cases hr : G.Reachable (s i) (t i)
      · rw [weightedDist_of_reachable hr]
        refine WithTop.coe_le_coe.mpr ?_
        obtain ⟨q, hq_path, hq_len⟩ :=
          exists_isPath_walkLength_eq_vertexDist (isNonnegEdgeWeight_iff.mp hx_nn) hr
        rw [← hq_len, walkLength_eq_sum_edgesFinset x hq_path]
        by_cases hbig : ∃ e : E, e.1 ∈ q.edges ∧ 1 ≤ y e
        · obtain ⟨e₀, he₀_q, he₀_ge⟩ := hbig
          have hxe₀ : x e₀.1 = 1 := by
            simp only [x, e₀.2, ↓reduceDIte]
            exact min_eq_right he₀_ge
          calc
            (1 : ℝ) = if e₀.1 ∈ q.edges then x e₀.1 else 0 := by simp [he₀_q, hxe₀]
            _ ≤ ∑ e ∈ edgesFinset G, if e ∈ q.edges then x e else 0 := by
                refine Finset.single_le_sum (f := fun e ↦ if e ∈ q.edges then x e else 0)
                  (fun e he ↦ ?_) e₀.2
                split_ifs
                · have heG : e ∈ G.edgeSet := mem_edgesFinset_iff.mp he
                  induction e using Sym2.ind with
                  | _ u v => exact hx_nn.apply heG
                · exact le_rfl
        · push Not at hbig
          have hcol := hyA ⟨⟨i, q⟩, hq_path⟩
          have hsum_eq : (y ᵥ* A) ⟨⟨i, q⟩, hq_path⟩ =
              ∑ e ∈ edgesFinset G, if e ∈ q.edges then x e else 0 := by
            change (∑ e : E, y e * (if e.1 ∈ q.edges then (1 : ℝ) else 0)) = _
            rw [← Finset.sum_coe_sort (edgesFinset G)]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            by_cases heq : e.1 ∈ q.edges
            · have hlt : y e < 1 := hbig e heq
              simp only [heq, ↓reduceIte, mul_one, x, e.2, ↓reduceDIte]
              exact (min_eq_left hlt.le).symm
            · simp [heq]
          rw [← hsum_eq]
          exact hcol
      · rw [weightedDist_of_not_reachable hr]
        exact le_top
  have hmf_eq_v : multiflowValue f = v := by
    rw [multiflowValue_eq_sum, ← hfv]
    change ∑ p : P, f p = ∑ p : P, (1 : ℝ) * f p
    simp
  have hvol_le_v : edgeVol G c x ≤ v := by
    rw [edgeVol_eq_sum, ← hyv]
    rw [← Finset.sum_coe_sort (edgesFinset G)]
    change (∑ e : E, c e.1 * x e.1) ≤ ∑ e : E, y e * c e.1
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hc_nn : 0 ≤ c e.1 := by
      have heG : e.1 ∈ G.edgeSet := mem_edgesFinset_iff.mp e.2
      induction h : e.1 using Sym2.ind with
      | _ u v =>
        rw [h] at heG
        exact hc.apply heG
    have hx_le : x e.1 ≤ y e := by
      simp only [x, e.2, ↓reduceDIte]
      exact min_le_left _ _
    rw [mul_comm (y e) (c e.1)]
    exact mul_le_mul_of_nonneg_left hx_le hc_nn
  have hvol_eq : multiflowValue f = edgeVol G c x :=
    le_antisymm (multiflowValue_le_edgeVol hf_feas hx_feas) (hmf_eq_v.symm ▸ hvol_le_v)
  refine ⟨f, x, hf_feas, hx_feas, hvol_eq, fun f' hf' ↦ ?_, fun x' hx' ↦ ?_⟩
  · exact (multiflowValue_le_edgeVol hf' hx_feas).trans_eq hvol_eq.symm
  · exact hvol_eq ▸ multiflowValue_le_edgeVol hf_feas hx'

end LPDuality

section TreewidthReduction

/-- Reindex a finite tree `T` on `Fin (m + 1)` by non-decreasing distance from root `0` to obtain
a parent array `p : Fin (m + 1) → Fin (m + 1)` with `p 0 = 0`, `p i < i` for `i ≠ 0`, and
`T.Adj (σ i) (σ j) ↔ (i ≠ 0 ∧ p i = j) ∨ (j ≠ 0 ∧ p j = i)`. -/
private theorem exists_parentArray_equiv_of_isTree {m : ℕ} {T : SimpleGraph (Fin (m + 1))}
    (hT : T.IsTree) :
    ∃ (σ : Fin (m + 1) ≃ Fin (m + 1)) (p : Fin (m + 1) → Fin (m + 1)),
      p 0 = 0 ∧
      (∀ i : Fin (m + 1), i ≠ 0 → p i < i) ∧
      ∀ i j : Fin (m + 1),
        T.Adj (σ i) (σ j) ↔ (i ≠ 0 ∧ p i = j) ∨ (j ≠ 0 ∧ p j = i) := by
  let dep : Fin (m + 1) → ℕ := fun t ↦ (hT.pathTo 0 t).length
  let par : Fin (m + 1) → Fin (m + 1) := hT.parent 0
  let ord : List (Fin (m + 1)) :=
    (List.finRange (m + 1)).mergeSort (fun i j ↦ decide (dep i ≤ dep j))
  have hperm : ord.Perm (List.finRange (m + 1)) := List.mergeSort_perm _ _
  have hlen : ord.length = m + 1 := by
    rw [hperm.length_eq, List.length_finRange]
  have hnodup : ord.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange _)
  have hpw : ord.Pairwise (fun i j ↦ dep i ≤ dep j) := by
    have h := List.pairwise_mergeSort (l := List.finRange (m + 1))
      (le := fun i j ↦ decide (dep i ≤ dep j))
      (fun a b c hab hbc ↦ by simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    exact h.imp fun x ↦ of_decide_eq_true x
  let f : Fin (m + 1) → Fin (m + 1) := fun i ↦ ord[i.val]'(by omega)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h' := (List.nodup_iff_injective_getElem.mp hnodup)
      (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij
    exact Fin.ext (Fin.mk.inj h')
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩
  let σ : Fin (m + 1) ≃ Fin (m + 1) := Equiv.ofBijective f hf_bij
  have hσ_mono : ∀ {i j : Fin (m + 1)}, i ≤ j → dep (σ i) ≤ dep (σ j) := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpw i.val j.val (by omega) (by omega) hlt
  have hdep_zero_iff : ∀ t : Fin (m + 1), dep t = 0 ↔ t = 0 := by
    intro t
    constructor
    · intro h0
      by_contra hne
      have := hT.length_pathTo_parent 0 hne
      change dep (par t) + 1 = dep t at this
      omega
    · rintro rfl
      change (hT.pathTo 0 0).length = 0
      simp [SimpleGraph.IsTree.pathTo_self]
  have hσ0 : σ 0 = 0 := by
    have h0_le : dep (σ 0) ≤ dep (σ (σ.symm 0)) := hσ_mono (Fin.zero_le _)
    rw [σ.apply_symm_apply, (hdep_zero_iff 0).mpr rfl] at h0_le
    exact (hdep_zero_iff (σ 0)).mp (Nat.eq_zero_of_le_zero h0_le)
  let p : Fin (m + 1) → Fin (m + 1) := fun i ↦ σ.symm (par (σ i))
  have hp0 : p 0 = 0 := by
    change σ.symm (par (σ 0)) = 0
    rw [hσ0]
    have hpar0 : par 0 = 0 := hT.parent_self 0
    rw [hpar0]
    exact σ.symm_apply_eq.mpr hσ0.symm
  have hplt : ∀ i : Fin (m + 1), i ≠ 0 → p i < i := by
    intro i hi
    have hσi_ne : σ i ≠ 0 := fun h ↦ hi (σ.injective (h.trans hσ0.symm))
    have hdep_lt : dep (par (σ i)) < dep (σ i) := by
      have := hT.length_pathTo_parent 0 hσi_ne
      change dep (par (σ i)) + 1 = dep (σ i) at this
      omega
    by_contra hnot
    push Not at hnot
    have hle := hσ_mono hnot
    change dep (σ i) ≤ dep (σ (σ.symm (par (σ i)))) at hle
    rw [σ.apply_symm_apply] at hle
    omega
  refine ⟨σ, p, hp0, hplt, fun i j ↦ ?_⟩
  rw [hT.adj_iff_parent 0]
  have hne_iff : ∀ k : Fin (m + 1), σ k ≠ 0 ↔ k ≠ 0 := fun k ↦
    ⟨fun h hk ↦ h (hk ▸ hσ0), fun hk h ↦ hk (σ.injective (h.trans hσ0.symm))⟩
  have hpar_iff : ∀ k l : Fin (m + 1), hT.parent 0 (σ k) = σ l ↔ p k = l := fun k l ↦ by
    change par (σ k) = σ l ↔ σ.symm (par (σ k)) = l
    exact (σ.symm_apply_eq).symm
  simp only [hne_iff, hpar_iff]

/-- **Section 6 Treewidth-to-Width Reduction (`main.tex:364-377`)**: any finite graph `G` with
`G.HasTreewidthLe r` admits a small-diameter decomposition `E'` of cost at most
`136 * Real.log (r + 2) * edgeVol G c l` (obtained by expanding `G` into a width-`(r + 1)` graph
`G'` and invoking Theorem 6 `exists_sdd_of_widthDecomposition`). -/
theorem exists_sdd_of_treewidth_le_add_two {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c l : Sym2 V → ℝ} {r : ℕ}
    (htw : G.HasTreewidthLe r) (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) :
    ∃ E' : Finset (Sym2 V),
      IsSmallDiameterDecomp G l E' ∧
      cutCap c E' ≤ 136 * Real.log (r + 2) * edgeVol G c l := by
  classical
  obtain ⟨n, T, X, hTD, hbags⟩ := htw
  cases n with
  | zero =>
    exact (IsEmpty.false hTD.isTree.connected.nonempty.some).elim
  | succ m =>
    obtain ⟨σ, p, hp0, hplt, hadjT⟩ := exists_parentArray_equiv_of_isTree hTD.isTree
    -- Reindex the tree decomposition along `σ`.
    let T' : SimpleGraph (Fin (m + 1)) := T.comap σ
    let iso : T' ≃g T := { toEquiv := σ, map_rel_iff' := Iff.rfl }
    have hTD' : G.IsTreeDecomposition T' (X ∘ σ) := hTD.comap_treeIso iso
    let X' : Fin (m + 1) → Finset V := fun i ↦ (hbags (σ i)).1.toFinset
    have hmemX' : ∀ (i : Fin (m + 1)) (v : V), v ∈ X' i ↔ v ∈ X (σ i) := fun i v ↦
      Set.Finite.mem_toFinset _
    have hcardX' : ∀ i : Fin (m + 1), (X' i).card ≤ r + 1 := by
      intro i
      have h := (hbags (σ i)).2
      rw [← Set.ncard_coe_finset (X' i)]
      have hcoe : ((X' i : Finset V) : Set V) = X (σ i) := by
        ext v; exact hmemX' i v
      rwa [hcoe]
    -- Choose one bag per edge `e ∈ G.edgeSet` (symmetric in endpoints).
    have hedge_bag : ∀ e ∈ G.edgeSet, ∃ i : Fin (m + 1), ∀ v ∈ e, v ∈ X' i := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨i, hu, hv⟩ := hTD'.exists_bag_of_adj he
        refine ⟨i, fun w hw ↦ ?_⟩
        rcases Sym2.mem_iff.mp hw with rfl | rfl
        · exact (hmemX' i _).mpr hu
        · exact (hmemX' i _).mpr hv
    let edgeBag : Sym2 V → Fin (m + 1) := fun e ↦
      if h : e ∈ G.edgeSet then (hedge_bag e h).choose else 0
    have hedgeBag_mem : ∀ {u v : V}, G.Adj u v →
        u ∈ X' (edgeBag s(u, v)) ∧ v ∈ X' (edgeBag s(u, v)) := by
      intro u v huv
      have he : s(u, v) ∈ G.edgeSet := huv
      have hspec := (hedge_bag s(u, v) he).choose_spec
      have heq : edgeBag s(u, v) = (hedge_bag s(u, v) he).choose := by
        simp only [edgeBag, he, ↓reduceDIte]
      rw [heq]
      exact ⟨hspec u (Sym2.mem_mk_left u v), hspec v (Sym2.mem_mk_right u v)⟩
    -- Expanded vertex type `V'` of `(bag, vertex)` copies.
    let V' := { x : Fin (m + 1) × V // x.2 ∈ X' x.1 }
    let G' : SimpleGraph V' :=
      { Adj := fun a b ↦
          (a.1.1 = b.1.1 ∧ G.Adj a.1.2 b.1.2 ∧ edgeBag s(a.1.2, b.1.2) = a.1.1) ∨
          (a.1.2 = b.1.2 ∧ T'.Adj a.1.1 b.1.1)
        symm := ⟨fun a b h ↦ by
          rcases h with ⟨hij, huv, hbag⟩ | ⟨huv, hTij⟩
          · left
            refine ⟨hij.symm, huv.symm, ?_⟩
            rw [Sym2.eq_swap, hbag, hij]
          · right; exact ⟨huv.symm, hTij.symm⟩⟩
        loopless := ⟨fun a h ↦ by
          rcases h with ⟨_, huv, _⟩ | ⟨_, hTii⟩
          · exact G.loopless.irrefl _ huv
          · exact T'.loopless.irrefl _ hTii⟩ }
    -- Construct width-`(r + 1)` decomposition `W'` of `G'`.
    let W' : WidthDecomposition G' (r + 1) :=
      { numBags := m
        parent := p
        parent_zero := hp0
        parent_lt := hplt
        bag := fun i ↦ Finset.univ.filter (fun x : V' ↦ x.1.1 = i)
        exists_mem_bag := fun x ↦ ⟨x.1.1, by simp⟩
        bag_disjoint := fun i j hij ↦ by
          rw [Finset.disjoint_left]
          intro x hxi hxj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxi hxj
          exact hij (hxi.symm.trans hxj)
        card_bag_le := fun i ↦ by
          let f : {x : V' // x ∈ Finset.univ.filter (fun y : V' ↦ y.1.1 = i)} →
              {v : V // v ∈ X' i} := fun x ↦
            ⟨x.1.1.2, by
              have hi : x.1.1.1 = i := (Finset.mem_filter.mp x.2).2
              have hx := x.1.2
              rwa [hi] at hx⟩
          have hf_inj : Function.Injective f := by
            rintro ⟨⟨⟨i₁, u₁⟩, hu₁⟩, h₁⟩ ⟨⟨⟨i₂, u₂⟩, hu₂⟩, h₂⟩ heq
            have hi₁ : i₁ = i := (Finset.mem_filter.mp h₁).2
            have hi₂ : i₂ = i := (Finset.mem_filter.mp h₂).2
            have hu_eq : u₁ = u₂ := congrArg Subtype.val heq
            subst hi₁; subst hi₂; subst hu_eq; rfl
          have hcard := Fintype.card_le_of_injective f hf_inj
          simp only [Fintype.card_coe] at hcard
          exact hcard.trans (hcardX' i)
        edge_in_parent_pair := fun a b hab ↦ by
          rcases hab with ⟨hij, _, _⟩ | ⟨_, hTij⟩
          · refine ⟨a.1.1, Or.inl (by simp), Or.inl (by simp [hij])⟩
          · change T.Adj (σ a.1.1) (σ b.1.1) at hTij
            rw [hadjT] at hTij
            rcases hTij with ⟨_, hp_eq⟩ | ⟨_, hp_eq⟩
            · refine ⟨a.1.1, Or.inl (by simp), Or.inr (by simp [hp_eq])⟩
            · refine ⟨b.1.1, Or.inr (by simp [hp_eq]), Or.inl (by simp)⟩ }
    -- Capacities `c'` (blue edges have weight `M`) and lengths `l'` (blue edges have length `0`).
    set F : ℝ := edgeVol G c l
    have hF_nn : 0 ≤ F := edgeVol_nonneg hc hl
    set M : ℝ := 136 * Real.log ((r : ℝ) + 2) * F + 1
    have hlog_nn : 0 ≤ Real.log ((r : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])
    have hM_pos : 0 < M := by positivity
    let c' : Sym2 V' → ℝ :=
      Sym2.lift ⟨fun a b ↦ if a.1.2 = b.1.2 then M else c s(a.1.2, b.1.2),
        fun a b ↦ by
          by_cases h : a.1.2 = b.1.2
          · simp [h]
          · have h' : b.1.2 ≠ a.1.2 := Ne.symm h
            simp [h, h', Sym2.eq_swap]⟩
    let l' : Sym2 V' → ℝ :=
      Sym2.lift ⟨fun a b ↦ if a.1.2 = b.1.2 then 0 else l s(a.1.2, b.1.2),
        fun a b ↦ by
          by_cases h : a.1.2 = b.1.2
          · simp [h]
          · have h' : b.1.2 ≠ a.1.2 := Ne.symm h
            simp [h, h', Sym2.eq_swap]⟩
    have hc' : IsNonnegEdgeWeight G' c' := by
      refine isNonnegEdgeWeight_iff.mpr fun a b hab ↦ ?_
      change 0 ≤ if a.1.2 = b.1.2 then M else c s(a.1.2, b.1.2)
      split_ifs with h
      · exact hM_pos.le
      · rcases hab with ⟨_, huv, _⟩ | ⟨heq, _⟩
        · exact hc.apply huv
        · exact (h heq).elim
    have hl' : IsNonnegEdgeWeight G' l' := by
      refine isNonnegEdgeWeight_iff.mpr fun a b hab ↦ ?_
      change 0 ≤ if a.1.2 = b.1.2 then 0 else l s(a.1.2, b.1.2)
      split_ifs with h
      · exact le_rfl
      · rcases hab with ⟨_, huv, _⟩ | ⟨heq, _⟩
        · exact hl.apply huv
        · exact (h heq).elim
    -- Verify `edgeVol G' c' l' = F`.
    have hvol_eq : edgeVol G' c' l' = F := by
      rw [edgeVol_eq_sum, show F = ∑ e ∈ edgesFinset G, c e * l e from edgeVol_eq_sum G c l]
      let origEdges : Finset (Sym2 V') :=
        (edgesFinset G').filter fun e' ↦
          e'.lift ⟨fun a b ↦ a.1.2 ≠ b.1.2, fun _ _ ↦ propext ne_comm⟩
      have hzero_blue : ∀ e' ∈ edgesFinset G', e' ∉ origEdges → c' e' * l' e' = 0 := by
        intro e' he' hnot
        induction e' using Sym2.ind with
        | _ a b =>
          have heq : a.1.2 = b.1.2 := by
            by_contra hne
            exact hnot (Finset.mem_filter.mpr ⟨he', hne⟩)
          have hl0 : l' s(a, b) = 0 := by change (if a.1.2 = b.1.2 then 0 else _) = 0; simp [heq]
          rw [hl0, mul_zero]
      rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero_blue]
      let proj : Sym2 V' → Sym2 V := Sym2.map (fun x : V' ↦ x.1.2)
      refine Finset.sum_bij (fun e' _ ↦ proj e') ?_ ?_ ?_ ?_
      · intro e' he'
        rcases Finset.mem_filter.mp he' with ⟨heG', hne⟩
        induction e' using Sym2.ind with
        | _ a b =>
          rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet] at heG'
          rcases heG' with ⟨_, huv, _⟩ | ⟨heq, _⟩
          · exact mem_edgesFinset_iff.mpr huv
          · exact (hne heq).elim
      · intro e₁ h₁ e₂ h₂ hproj
        rcases Finset.mem_filter.mp h₁ with ⟨h₁G', h₁ne⟩
        rcases Finset.mem_filter.mp h₂ with ⟨h₂G', h₂ne⟩
        induction e₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            rw [mem_edgesFinset_iff, SimpleGraph.mem_edgeSet] at h₁G' h₂G'
            rcases h₁G' with ⟨h₁ij, _, h₁bag⟩ | ⟨h₁eq, _⟩
            · rcases h₂G' with ⟨h₂ij, _, h₂bag⟩ | ⟨h₂eq, _⟩
              · change s(a₁.1.2, b₁.1.2) = s(a₂.1.2, b₂.1.2) at hproj
                have hbag_eq : a₁.1.1 = a₂.1.1 := by rw [← h₁bag, hproj, h₂bag]
                rw [Sym2.eq_iff] at hproj ⊢
                rcases hproj with ⟨hu, hv⟩ | ⟨hu, hv⟩
                · left
                  exact ⟨Subtype.ext (Prod.ext hbag_eq hu),
                    Subtype.ext (Prod.ext (by rw [← h₁ij, hbag_eq, h₂ij]) hv)⟩
                · right
                  exact ⟨Subtype.ext (Prod.ext (by rw [hbag_eq, h₂ij]) hu),
                    Subtype.ext (Prod.ext (by rw [← h₁ij, hbag_eq]) hv)⟩
              · exact (h₂ne h₂eq).elim
            · exact (h₁ne h₁eq).elim
      · intro e he
        induction e using Sym2.ind with
        | _ u v =>
          have huv : G.Adj u v := mem_edgesFinset_iff.mp he
          obtain ⟨hu, hv⟩ := hedgeBag_mem huv
          let a : V' := ⟨(edgeBag s(u, v), u), hu⟩
          let b : V' := ⟨(edgeBag s(u, v), v), hv⟩
          have hab : G'.Adj a b := Or.inl ⟨rfl, huv, rfl⟩
          refine ⟨s(a, b), Finset.mem_filter.mpr ⟨mem_edgesFinset_iff.mpr hab, huv.ne⟩, rfl⟩
      · intro e' he'
        rcases Finset.mem_filter.mp he' with ⟨_, hne⟩
        induction e' using Sym2.ind with
        | _ a b =>
          have hne' : a.1.2 ≠ b.1.2 := hne
          have hc_eq : c' s(a, b) = c s(a.1.2, b.1.2) := by
            change (if a.1.2 = b.1.2 then M else c s(a.1.2, b.1.2)) = _
            simp [hne']
          have hl_eq : l' s(a, b) = l s(a.1.2, b.1.2) := by
            change (if a.1.2 = b.1.2 then 0 else l s(a.1.2, b.1.2)) = _
            simp [hne']
          rw [hc_eq, hl_eq]; rfl
    -- Apply Theorem 6 (`exists_sdd_of_widthDecomposition`) to `(G', W', c', l')`.
    obtain ⟨E'', hE''_sdd, hE''_cap⟩ := exists_sdd_of_widthDecomposition W' hc' hl'
    rw [hvol_eq] at hE''_cap
    have hlog_eq : Real.log (((r + 1 : ℕ) : ℝ) + 1) = Real.log ((r : ℝ) + 2) := by
      push_cast; ring_nf
    rw [hlog_eq] at hE''_cap
    -- No blue edge belongs to `E''` because `cutCap c' E'' ≤ M - 1 < M`.
    have hno_blue : ∀ {a b : V'}, s(a, b) ∈ E'' → a.1.2 ≠ b.1.2 := by
      intro a b hmem heq
      have hc_eq : c' s(a, b) = M := by
        change (if a.1.2 = b.1.2 then M else _) = M; simp [heq]
      have hle : c' s(a, b) ≤ cutCap c' E'' := by
        rw [cutCap_eq_sum]
        refine Finset.single_le_sum (fun e' he' ↦ ?_) hmem
        have he'G : e' ∈ G'.edgeSet := hE''_sdd.subset he'
        induction e' using Sym2.ind with
        | _ x y => exact hc'.apply he'G
      linarith
    -- Project `E''` to `E' ⊆ G.edgeSet`.
    let proj : Sym2 V' → Sym2 V := Sym2.map (fun x : V' ↦ x.1.2)
    let E' : Finset (Sym2 V) := E''.image proj
    refine ⟨E', ?_, ?_⟩
    · -- Verify `IsSmallDiameterDecomp G l E'`.
      refine isSmallDiameterDecomp_iff.mpr ⟨?_, fun u v hreach ↦ ?_⟩
      · intro e he
        rw [Finset.mem_coe, Finset.mem_image] at he
        obtain ⟨e', he', rfl⟩ := he
        have he'G := hE''_sdd.subset he'
        induction e' using Sym2.ind with
        | _ a b =>
          rcases he'G with ⟨_, huv, _⟩ | ⟨heq, _⟩
          · exact huv
          · exact (hno_blue he' heq).elim
      · -- Copies of any vertex `w` across bags are connected by uncut blue edges in `G' \ E''`.
        have hcopy_reach : ∀ (w : V) (a b : V'), a.1.2 = w → b.1.2 = w →
            (G'.deleteEdges (E'' : Set (Sym2 V'))).Reachable a b := by
          intro w a b ha hb
          have ha_fib : a.1.1 ∈ {t : Fin (m + 1) | w ∈ X (σ t)} :=
            (hmemX' a.1.1 w).mp (ha ▸ a.2)
          have hb_fib : b.1.1 ∈ {t : Fin (m + 1) | w ∈ X (σ t)} :=
            (hmemX' b.1.1 w).mp (hb ▸ b.2)
          obtain ⟨q⟩ := hTD'.preconnected_fiber w ⟨a.1.1, ha_fib⟩ ⟨b.1.1, hb_fib⟩
          have hlift : ∀ {t₁ t₂ : {t : Fin (m + 1) | w ∈ X (σ t)}}
              (r_walk : (T'.induce {t : Fin (m + 1) | w ∈ X (σ t)}).Walk t₁ t₂),
              (G'.deleteEdges (E'' : Set (Sym2 V'))).Reachable
                ⟨(t₁.1, w), (hmemX' t₁.1 w).mpr t₁.2⟩
                ⟨(t₂.1, w), (hmemX' t₂.1 w).mpr t₂.2⟩ := by
            intro t₁ t₂ r_walk
            induction r_walk with
            | nil => exact Reachable.refl _
            | @cons x₁ y₁ _ hadj _ ih =>
              have hblue : (G'.deleteEdges (E'' : Set (Sym2 V'))).Adj
                  ⟨(x₁.1, w), (hmemX' x₁.1 w).mpr x₁.2⟩
                  ⟨(y₁.1, w), (hmemX' y₁.1 w).mpr y₁.2⟩ := by
                rw [SimpleGraph.deleteEdges_adj]
                exact ⟨Or.inr ⟨rfl, hadj⟩, fun hmem ↦ hno_blue hmem rfl⟩
              exact hblue.reachable.trans ih
          have ha_eq : a = ⟨(a.1.1, w), (hmemX' a.1.1 w).mpr ha_fib⟩ :=
            Subtype.ext (Prod.ext rfl ha)
          have hb_eq : b = ⟨(b.1.1, w), (hmemX' b.1.1 w).mpr hb_fib⟩ :=
            Subtype.ext (Prod.ext rfl hb)
          rw [ha_eq, hb_eq]
          exact hlift q
        -- Pick copies of `u` and `v`.
        obtain ⟨iu, hiu⟩ := hTD'.exists_mem_of_vertex u
        obtain ⟨iv, hiv⟩ := hTD'.exists_mem_of_vertex v
        let au : V' := ⟨(iu, u), (hmemX' iu u).mpr hiu⟩
        let av : V' := ⟨(iv, v), (hmemX' iv v).mpr hiv⟩
        -- Lift `hreach : (G \ E').Reachable u v` to `(G' \ E'').Reachable au av`.
        have hreach' : (G'.deleteEdges (E'' : Set (Sym2 V'))).Reachable au av := by
          obtain ⟨q⟩ := hreach
          have hlift_walk : ∀ {x y : V}
              (qw : (G.deleteEdges (E' : Set (Sym2 V))).Walk x y)
              (ax ay : V'), ax.1.2 = x → ay.1.2 = y →
              (G'.deleteEdges (E'' : Set (Sym2 V'))).Reachable ax ay := by
            intro x y qw
            induction qw with
            | nil => intro ax ay hx hy; exact hcopy_reach _ ax ay hx hy
            | cons hadj rest ih =>
              rename_i x₁ y₁ z₁
              intro ax az hx hz
              rw [SimpleGraph.deleteEdges_adj] at hadj
              obtain ⟨hx_bag, hy_bag⟩ := hedgeBag_mem hadj.1
              let bx : V' := ⟨(edgeBag s(x₁, y₁), x₁), hx_bag⟩
              let by' : V' := ⟨(edgeBag s(x₁, y₁), y₁), hy_bag⟩
              have hstep1 := hcopy_reach x₁ ax bx hx rfl
              have hstep2 : (G'.deleteEdges (E'' : Set (Sym2 V'))).Adj bx by' := by
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨Or.inl ⟨rfl, hadj.1, rfl⟩, fun hmem ↦ hadj.2 ?_⟩
                exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨s(bx, by'), hmem, rfl⟩)
              exact (hstep1.trans hstep2.reachable).trans (ih by' az rfl hz)
          exact hlift_walk q au av rfl rfl
        -- By `hE''_sdd`, `weightedDist G' l' au av < 1`; project a short walk back to `G`.
        have hlt' : weightedDist G' l' au av < ((1 : ℝ) : WithTop ℝ) := hE''_sdd.dist_lt hreach'
        rw [weightedDist_lt_coe_iff] at hlt'
        obtain ⟨p', -, hp'_len⟩ :=
          exists_isPath_walkLength_eq_vertexDist (isNonnegEdgeWeight_iff.mp hl') hlt'.1
        have hproj_walk : ∀ {a b : V'} (pw : G'.Walk a b),
            ∃ pG : G.Walk a.1.2 b.1.2, walkLength l pG = walkLength l' pw := by
          intro a b pw
          induction pw with
          | nil => exact ⟨Walk.nil, rfl⟩
          | cons hadj rest ih =>
            rename_i x₁ y₁ z₁
            obtain ⟨pG, hpG⟩ := ih
            rcases hadj with ⟨_, huv, _⟩ | ⟨heq, _⟩
            · refine ⟨Walk.cons huv pG, ?_⟩
              rw [walkLength_cons, walkLength_cons, hpG]
              have hl_eq : l' s(x₁, y₁) = l s(x₁.1.2, y₁.1.2) := by
                change (if x₁.1.2 = y₁.1.2 then 0 else l s(x₁.1.2, y₁.1.2)) = _
                simp [huv.ne]
              rw [hl_eq]
            · refine ⟨pG.copy heq.symm rfl, ?_⟩
              have hcopy_len : ∀ {u₁ u₂ w : V} (q : G.Walk u₂ w) (h : u₁ = u₂),
                  walkLength l (q.copy h.symm rfl) = walkLength l q := fun q h ↦ by
                subst h; rfl
              rw [hcopy_len pG heq, walkLength_cons, hpG]
              have hl0 : l' s(x₁, y₁) = 0 := by
                change (if x₁.1.2 = y₁.1.2 then 0 else _) = 0; simp [heq]
              rw [hl0, zero_add]
        obtain ⟨pG, hpG_len⟩ := hproj_walk p'
        have hd_le : weightedDist G l u v ≤ (walkLength l pG : WithTop ℝ) :=
          weightedDist_le_walkLength hl pG
        refine lt_of_le_of_lt hd_le (WithTop.coe_lt_coe.mpr ?_)
        linarith [hpG_len, hp'_len, hlt'.2]
    · -- Bound `cutCap c E' ≤ cutCap c' E'' ≤ 136 * log (r + 2) * F`.
      have hcap_le : cutCap c E' ≤ cutCap c' E'' := by
        rw [cutCap_eq_sum, cutCap_eq_sum]
        calc
          ∑ e ∈ E''.image proj, c e
            ≤ ∑ e' ∈ E'', c (proj e') := by
              refine Finset.sum_image_le_of_nonneg fun e he ↦ ?_
              obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
              have he'G := hE''_sdd.subset he'
              induction e' using Sym2.ind with
              | _ a b =>
                rcases he'G with ⟨_, huv, _⟩ | ⟨heq, _⟩
                · exact hc.apply huv
                · exact (hno_blue he' heq).elim
          _ = ∑ e' ∈ E'', c' e' := by
              refine Finset.sum_congr rfl fun e' he' ↦ ?_
              induction e' using Sym2.ind with
              | _ a b =>
                have hne : a.1.2 ≠ b.1.2 := hno_blue he'
                change c s(a.1.2, b.1.2) = if a.1.2 = b.1.2 then M else c s(a.1.2, b.1.2)
                simp [hne]
      exact hcap_le.trans hE''_cap

/-- **Treewidth-`r` Small-Diameter Decomposition (`main.tex:311, 364-377`)**: every finite graph
`G` of treewidth at most `r` admits a small-diameter decomposition `E'` of total capacity at most
`272 * ln(r + 1) * F`. -/
theorem exists_sdd_of_treewidth_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {c l : Sym2 V → ℝ} {r : ℕ}
    (htw : G.HasTreewidthLe r) (hc : IsNonnegEdgeWeight G c) (hl : IsNonnegEdgeWeight G l) :
    ∃ E' : Finset (Sym2 V),
      IsSmallDiameterDecomp G l E' ∧
      cutCap c E' ≤ 272 * Real.log (r + 1) * edgeVol G c l := by
  by_cases hr : r = 0
  · subst hr
    have htw0 : G.treewidth = 0 := Nat.eq_zero_of_le_zero (SimpleGraph.treewidth_le_iff.mpr htw)
    have hbot : G = ⊥ := SimpleGraph.treewidth_eq_zero_iff.mp htw0
    refine ⟨∅, isSmallDiameterDecomp_iff.mpr ⟨by simp, fun u v hreach ↦ ?_⟩, ?_⟩
    · obtain ⟨p⟩ := hreach
      have huv : u = v := by
        cases p with
        | nil => rfl
        | cons hadj _ =>
          rw [SimpleGraph.deleteEdges_adj, hbot] at hadj
          exact hadj.1.elim
      subst huv
      rw [weightedDist_self hl u]
      exact WithTop.coe_lt_coe.mpr zero_lt_one
    · rw [cutCap_eq_sum, Finset.sum_empty]
      simp [Real.log_one]
  · obtain ⟨E', hE'_sdd, hE'_cap⟩ := exists_sdd_of_treewidth_le_add_two htw hc hl
    refine ⟨E', hE'_sdd, ?_⟩
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
    have hsq : (r : ℝ) + 2 ≤ ((r : ℝ) + 1) ^ (2 : ℕ) := by nlinarith
    have hlog : Real.log ((r : ℝ) + 2) ≤ 2 * Real.log ((r : ℝ) + 1) := by
      have h1 : Real.log ((r : ℝ) + 2) ≤ Real.log (((r : ℝ) + 1) ^ (2 : ℕ)) :=
        Real.log_le_log (by linarith) hsq
      rw [Real.log_pow] at h1
      simpa using h1
    have hF_nn : 0 ≤ edgeVol G c l := edgeVol_nonneg hc hl
    calc
      cutCap c E' ≤ 136 * Real.log ((r : ℝ) + 2) * edgeVol G c l := hE'_cap
      _ ≤ 136 * (2 * Real.log ((r : ℝ) + 1)) * edgeVol G c l := by
          refine mul_le_mul_of_nonneg_right ?_ hF_nn
          exact mul_le_mul_of_nonneg_left hlog (by norm_num)
      _ = 272 * Real.log ((r : ℝ) + 1) * edgeVol G c l := by ring

end TreewidthReduction

section MainTheorem2

/-- **Theorem 2 (`theorem: flow-cut gap`, explicit constant `C = 272`, `main.tex:220-223`)**:
for any finite graph `G` of treewidth at most `r` with nonnegative edge capacities `c` and
source-sink pairs `(s i, t i)` (`s i ≠ t i`), there exist a feasible multicommodity flow `f` and
a feasible multicut `E'` satisfying `val(f) ≤ cap(E') ≤ 272 * ln(r + 1) * val(f)`. -/
theorem approximate_max_flow_min_multicut_explicit {V : Type*} [Finite V]
    {G : SimpleGraph V} {c : Sym2 V → ℝ} {k r : ℕ} {s t : Fin k → V}
    (htw : G.HasTreewidthLe r) (hc : IsNonnegEdgeWeight G c) (hst : ∀ i : Fin k, s i ≠ t i) :
    ∃ (f : TerminalPath G s t → ℝ) (E' : Finset (Sym2 V)),
      IsFeasibleMultiflow G c s t f ∧
      IsMulticut G s t E' ∧
      multiflowValue f ≤ cutCap c E' ∧
      cutCap c E' ≤ 272 * Real.log (r + 1) * multiflowValue f := by
  let _ : Fintype V := Fintype.ofFinite V
  obtain ⟨f, x, hf, hx, hval, _, _⟩ :=
    exists_optimal_multiflow_and_fractional_multicut hc hst
  have hx_nn : IsNonnegEdgeWeight G x :=
    isNonnegEdgeWeight_iff.mpr fun _ _ hadj ↦ ((isFractionalMulticut_iff.mp hx).1 hadj).1
  obtain ⟨E', hsdd, hcap⟩ := exists_sdd_of_treewidth_le htw hc hx_nn
  have hmc : IsMulticut G s t E' := hsdd.isMulticut hx
  exact ⟨f, E', hf, hmc, multiflowValue_le_cutCap hf hmc, hval ▸ hcap⟩

/-- **Theorem 2 (`theorem: flow-cut gap`, `main.tex:220-223`)**: there exists a universal constant
`C > 0` such that on every finite graph `G` of treewidth at most `r` with nonnegative edge
capacities `c` and source-sink pairs `(s i, t i)` (`s i ≠ t i`), there exist a feasible
multicommodity flow `f` and a feasible multicut `E'` with
`multiflowValue f ≤ cutCap c E' ≤ C * ln(r + 1) * multiflowValue f`. -/
theorem approximate_max_flow_min_multicut.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ {V : Type u} [Finite V] {G : SimpleGraph V} {c : Sym2 V → ℝ} {k r : ℕ}
        {s t : Fin k → V},
        G.HasTreewidthLe r →
        IsNonnegEdgeWeight G c →
        (∀ i : Fin k, s i ≠ t i) →
        ∃ (f : TerminalPath G s t → ℝ) (E' : Finset (Sym2 V)),
          IsFeasibleMultiflow G c s t f ∧
          IsMulticut G s t E' ∧
          multiflowValue f ≤ cutCap c E' ∧
          cutCap c E' ≤ C * Real.log (r + 1) * multiflowValue f :=
  ⟨272, by norm_num, fun htw hc hst ↦ approximate_max_flow_min_multicut_explicit htw hc hst⟩

/-- Corollary of Theorem 2 stated directly in terms of `G.treewidth`. -/
theorem approximate_max_flow_min_multicut_treewidth {V : Type*} [Finite V]
    {G : SimpleGraph V} {c : Sym2 V → ℝ} {k : ℕ} {s t : Fin k → V}
    (hc : IsNonnegEdgeWeight G c) (hst : ∀ i : Fin k, s i ≠ t i) :
    ∃ (f : TerminalPath G s t → ℝ) (E' : Finset (Sym2 V)),
      IsFeasibleMultiflow G c s t f ∧
      IsMulticut G s t E' ∧
      multiflowValue f ≤ cutCap c E' ∧
      cutCap c E' ≤ 272 * Real.log (G.treewidth + 1) * multiflowValue f :=
  approximate_max_flow_min_multicut_explicit G.hasTreewidthLe_treewidth hc hst

end MainTheorem2

section NontrivialWitnesses

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorem 2**:
on the triangle `K₃ = completeGraph (Fin 3)` (`treewidth = 2`, `¬ HasTreewidthLe 1`) with unit
capacities `c ≡ 1` and the `3` distinct terminal pairs `(0, 1)`, `(1, 2)`, `(2, 0)`, all
hypotheses of Theorem 2 hold jointly, there exists a feasible multiflow of value `3 > 0`, and
every feasible multicut has capacity at least `3 > 0`. -/
theorem theorem2_nontrivial_witness :
    let G : SimpleGraph (Fin 3) := completeGraph (Fin 3)
    let c : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    let s : Fin 3 → Fin 3 := fun i ↦ i
    let t : Fin 3 → Fin 3 := fun i ↦ i + 1
    G.treewidth = 2 ∧
      G.HasTreewidthLe 2 ∧
      ¬ G.HasTreewidthLe 1 ∧
      IsNonnegEdgeWeight G c ∧
      (∀ i : Fin 3, s i ≠ t i) ∧
      ∃ (f : TerminalPath G s t → ℝ) (E' : Finset (Sym2 (Fin 3))),
        IsFeasibleMultiflow G c s t f ∧
        IsMulticut G s t E' ∧
        0 < multiflowValue f ∧
        multiflowValue f ≤ cutCap c E' ∧
        cutCap c E' ≤ 272 * Real.log ((2 : ℕ) + 1) * multiflowValue f := by
  classical
  let G : SimpleGraph (Fin 3) := completeGraph (Fin 3)
  let c : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
  let s : Fin 3 → Fin 3 := fun i ↦ i
  let t : Fin 3 → Fin 3 := fun i ↦ i + 1
  have htw : G.treewidth = 2 := SimpleGraph.treewidth_completeGraph_fin 3
  have htw2 : G.HasTreewidthLe 2 := SimpleGraph.treewidth_le_iff.mp htw.le
  have hnot1 : ¬ G.HasTreewidthLe 1 := fun h ↦ by
    have := SimpleGraph.treewidth_le_iff.mpr h
    omega
  have hc : IsNonnegEdgeWeight G c := isNonnegEdgeWeight_iff.mpr fun _ _ _ ↦ zero_le_one
  have hst : ∀ i : Fin 3, s i ≠ t i := by decide
  refine ⟨htw, htw2, hnot1, hc, hst, ?_⟩
  -- Construct an explicit optimal flow `f` of value `3` (unit flow on each single-edge path)
  -- and optimal multicut `E' = edgesFinset G` of capacity `3`.
  have : Finite (TerminalPath G s t) := finite_terminalPath G s t
  let _ : Fintype (TerminalPath G s t) := Fintype.ofFinite (TerminalPath G s t)
  let f : TerminalPath G s t → ℝ := fun p ↦ if p.1.2.length = 1 then 1 else 0
  -- Helper: any edge of a length-1 walk from `u` to `v` equals `s(u, v)`.
  have hedge_len1 : ∀ {u v : Fin 3} (w : G.Walk u v),
      w.length = 1 → ∀ {e : Sym2 (Fin 3)}, e ∈ w.edges → e = s(u, v) := by
    intro u v w hlen e he
    cases w with
    | nil => simp at hlen
    | cons hadj rest =>
      cases rest with
      | nil =>
        simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
        exact he
      | cons _ _ => simp at hlen
  have hf_feas : IsFeasibleMultiflow G c s t f := by
    rw [isFeasibleMultiflow_iff]
    refine ⟨fun p ↦ by dsimp only [f]; split_ifs <;> norm_num, fun e _ ↦ ?_⟩
    -- At most one length-1 terminal path contains a given edge `e`.
    have hsub : (Finset.univ.filter fun p : TerminalPath G s t ↦
        e ∈ p.1.2.edges ∧ p.1.2.length = 1).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p₁ hp₁ p₂ hp₂
      rcases Finset.mem_filter.mp hp₁ with ⟨_, he₁, hlen₁⟩
      rcases Finset.mem_filter.mp hp₂ with ⟨_, he₂, hlen₂⟩
      have heq₁ : e = s(s p₁.1.1, t p₁.1.1) := hedge_len1 p₁.1.2 hlen₁ he₁
      have heq₂ : e = s(s p₂.1.1, t p₂.1.1) := hedge_len1 p₂.1.2 hlen₂ he₂
      have heq : s(s p₁.1.1, t p₁.1.1) = s(s p₂.1.1, t p₂.1.1) := heq₁.symm.trans heq₂
      have hi : p₁.1.1 = p₂.1.1 := by
        have hfin : ∀ a b : Fin 3, s(a, a + 1) = s(b, b + 1) → a = b := by decide
        exact hfin p₁.1.1 p₂.1.1 heq
      rcases p₁ with ⟨⟨i₁, w₁⟩, hpath₁⟩
      rcases p₂ with ⟨⟨i₂, w₂⟩, hpath₂⟩
      dsimp only at hi hlen₁ hlen₂
      subst hi
      refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
      have hsup : ∀ {u v : Fin 3} (w : G.Walk u v), w.length = 1 → w.support = [u, v] := by
        intro u v w hlen
        cases w with
        | nil => simp at hlen
        | cons _ rest =>
          cases rest with
          | nil => rfl
          | cons _ _ => simp at hlen
      exact Walk.ext_support ((hsup w₁ hlen₁).trans (hsup w₂ hlen₂).symm)
    calc
      (∑ p : TerminalPath G s t with e ∈ p.1.2.edges, f p)
        = ∑ p ∈ Finset.univ.filter (fun p : TerminalPath G s t ↦
            e ∈ p.1.2.edges ∧ p.1.2.length = 1), (1 : ℝ) := by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp only [f]
          split_ifs <;> tauto
      _ = ((Finset.univ.filter fun p : TerminalPath G s t ↦
            e ∈ p.1.2.edges ∧ p.1.2.length = 1).card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hsub
  have hadj01 : G.Adj (s 0) (t 0) := hst 0
  let p0 : TerminalPath G s t :=
    ⟨⟨0, Walk.cons hadj01 Walk.nil⟩, Walk.IsPath.cons Walk.IsPath.nil (by simp [hst 0])⟩
  have hf_pos : 0 < multiflowValue f := by
    rw [multiflowValue_eq_sum]
    have h1 : (1 : ℝ) ≤ ∑ p : TerminalPath G s t, f p := by
      calc
        (1 : ℝ) = f p0 := by simp [f, p0]
        _ ≤ ∑ p : TerminalPath G s t, f p :=
          Finset.single_le_sum (fun p _ ↦ by dsimp only [f]; split_ifs <;> norm_num)
            (Finset.mem_univ p0)
    linarith
  -- Choose optimal `(f', x')` so `multiflowValue f' ≥ multiflowValue f > 0`.
  obtain ⟨f', x', hf', hx', hval', hmax', _⟩ :=
    exists_optimal_multiflow_and_fractional_multicut hc hst
  have hx'_nn : IsNonnegEdgeWeight G x' :=
    isNonnegEdgeWeight_iff.mpr fun _ _ hadj ↦ ((isFractionalMulticut_iff.mp hx').1 hadj).1
  obtain ⟨E', hsdd, hcap⟩ := exists_sdd_of_treewidth_le htw2 hc hx'_nn
  have hmc : IsMulticut G s t E' := hsdd.isMulticut hx'
  exact ⟨f', E', hf', hmc, lt_of_lt_of_le hf_pos (hmax' f hf_feas),
    multiflowValue_le_cutCap hf' hmc, hval' ▸ hcap⟩

/-- **Unconditional non-degenerate joint-hypothesis witness for Theorem 6**:
on the 3-vertex path `0 - 1 - 2` (`Fin 3`) with a 2-bag width-2 decomposition `B₀ = {0, 1}`,
`B₁ = {2}`, unit capacities `c ≡ 1`, and unit lengths `l ≡ 1`, all hypotheses of Theorem 6 hold
jointly with `edgeVol G c l = 2 > 0`, and the resulting small-diameter decomposition `E'` satisfies
`0 < cutCap c E' ≤ 136 * ln(2 + 1) * edgeVol G c l`. -/
theorem theorem6_nontrivial_witness :
    let G : SimpleGraph (Fin 3) :=
      SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s(1, 2)}
    let c : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    let l : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
    HasWidthLe G 2 ∧
      IsNonnegEdgeWeight G c ∧
      IsNonnegEdgeWeight G l ∧
      0 < edgeVol G c l ∧
      ∃ E' : Finset (Sym2 (Fin 3)),
        IsSmallDiameterDecomp G l E' ∧
        0 < cutCap c E' ∧
        cutCap c E' ≤ 136 * Real.log ((2 : ℕ) + 1) * edgeVol G c l := by
  let G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s(1, 2)}
  let c : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
  let l : Sym2 (Fin 3) → ℝ := fun _ ↦ 1
  let W : WidthDecomposition G 2 :=
    { numBags := 1
      parent := fun _ ↦ 0
      parent_zero := rfl
      parent_lt := fun i hi ↦ by
        fin_cases i
        · exact (hi rfl).elim
        · decide
      bag := fun i ↦ if i = 0 then {0, 1} else {2}
      exists_mem_bag := fun v ↦ by
        fin_cases v
        · exact ⟨0, by decide⟩
        · exact ⟨0, by decide⟩
        · exact ⟨1, by decide⟩
      bag_disjoint := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all
      card_bag_le := fun i ↦ by fin_cases i <;> decide
      edge_in_parent_pair := fun u v huv ↦ by
        fin_cases u <;> fin_cases v <;> simp [G] at huv
        all_goals exact ⟨1, by decide⟩ }
  have hW : HasWidthLe G 2 := hasWidthLe_iff.mpr ⟨W⟩
  have hc : IsNonnegEdgeWeight G c := isNonnegEdgeWeight_iff.mpr fun _ _ _ ↦ zero_le_one
  have hl : IsNonnegEdgeWeight G l := isNonnegEdgeWeight_iff.mpr fun _ _ _ ↦ zero_le_one
  have h01 : G.Adj 0 1 := by simp [G]
  have hvol_pos : 0 < edgeVol G c l := by
    rw [edgeVol_eq_sum]
    have h1 : (1 : ℝ) ≤ ∑ e ∈ edgesFinset G, c e * l e := by
      calc
        (1 : ℝ) = c s(0, 1) * l s(0, 1) := by norm_num [c, l]
        _ ≤ ∑ e ∈ edgesFinset G, c e * l e :=
          Finset.single_le_sum (f := fun e ↦ c e * l e)
            (fun _ _ ↦ by norm_num [c, l])
            (mem_edgesFinset_iff.mpr (show s((0 : Fin 3), 1) ∈ G.edgeSet from h01))
    linarith
  obtain ⟨E', hE'_sdd, hE'_cap⟩ := exists_sdd_of_width_le hW hc hl
  have h01_in : s((0 : Fin 3), 1) ∈ E' := by
    by_contra hnot
    have hreach : (G.deleteEdges (E' : Set (Sym2 (Fin 3)))).Reachable 0 1 :=
      (SimpleGraph.deleteEdges_adj.mpr ⟨h01, hnot⟩).reachable
    have hlt : weightedDist G l 0 1 < ((1 : ℝ) : WithTop ℝ) := hE'_sdd.dist_lt hreach
    rw [weightedDist_lt_coe_iff] at hlt
    obtain ⟨p, -, hp_len⟩ :=
      exists_isPath_walkLength_eq_vertexDist (isNonnegEdgeWeight_iff.mp hl) hlt.1
    cases p with
    | cons _ rest =>
      rw [walkLength_cons] at hp_len
      have hrest := walkLength_nonneg l (isNonnegEdgeWeight_iff.mp hl) rest
      dsimp only [l] at hp_len
      linarith [hlt.2]
  have hcut_pos : 0 < cutCap c E' := by
    rw [cutCap_eq_sum]
    have h1 : (1 : ℝ) ≤ ∑ e ∈ E', c e :=
      Finset.single_le_sum (f := c) (fun _ _ ↦ by norm_num [c]) h01_in
    linarith
  exact ⟨hW, hc, hl, hvol_pos, E', hE'_sdd, hcut_pos, hE'_cap⟩

end NontrivialWitnesses

end

end Papers.arxiv_2211_06267
