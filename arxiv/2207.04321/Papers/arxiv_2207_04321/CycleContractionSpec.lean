module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum strongly biconnected
   spanning directed subgraph problem", arXiv:2207.04321, https://arxiv.org/abs/2207.04321.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import Papers.arxiv_2207_04321.Approx17Over6Algo
public import Papers.arxiv_2207_04321.CycleContraction
public import Papers.arxiv_2207_04321.Defs
public import Papers.arxiv_2207_04321.PolyTimeConnectivity

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Correctness and `7/4`-Approximation Proof for `contract3Cycles`

This module proves `contract3Cycles_spec`, establishing that the polynomial-time 3-cycle
contraction algorithm `contract3Cycles` (`Approx17Over6Algo.lean`) outputs a strongly connected
spanning subgraph of any strongly connected input digraph `G` with at most `7/4 * optSCSS G` arcs.

## Main definitions

- `subDigraph`: spanning digraph on `Fin G.distinctVertices.length` induced by an edge list `A`.

## Main results

- `contract3Cycles_spec`: `4 * arcCount (toFinDigraph (contract3Cycles G)) ≤ 7 * optSCSS G`.
-/

public section

namespace Papers.arxiv_2207_04321

/-! ### 3. Correctness and Approximation Guarantee (`11/4 < 17/6`) -/

section Correctness

/-- Helper: digraph of `⟨G.vertices, A⟩` on `Fin G.distinctVertices.length`. -/
abbrev subDigraph (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ)) :
    Digraph (Fin G.distinctVertices.length) :=
  toFinDigraph ⟨G.vertices, A⟩

/-- Adjacency characterization of `subDigraph`. -/
theorem subDigraph_adj (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ))
    (i j : Fin G.distinctVertices.length) :
    (subDigraph G A).Adj i j ↔
      i ≠ j ∧ (G.distinctVertices[i], G.distinctVertices[j]) ∈ A :=
  @toFinDigraph_adj ⟨G.vertices, A⟩ i j

/-- A sublist of `G.edges` defines a spanning subdigraph of `toFinDigraph G`. -/
theorem subDigraph_le_of_sublist {G : Cslib.Complexity.Graph} {A : List (ℕ × ℕ)}
    (hsub : A.Sublist G.edges) : subDigraph G A ≤ toFinDigraph G := by
  intro i j hij
  rw [subDigraph_adj] at hij
  rw [toFinDigraph_adj]
  exact ⟨hij.1, hsub.subset hij.2⟩

/-- `addOptEdge` only adds arcs to `subDigraph G A` when `A` is a sublist of `G.edges`. -/
theorem subDigraph_mono_addOptEdge {G : Cslib.Complexity.Graph} {A : List (ℕ × ℕ)}
    (hsub : A.Sublist G.edges) (opt : Option (ℕ × ℕ)) :
    subDigraph G A ≤ subDigraph G (addOptEdge G A opt) := by
  intro i j hij
  rw [subDigraph_adj] at hij ⊢
  refine ⟨hij.1, ?_⟩
  cases opt with
  | none =>
    simp only [addOptEdge_none, List.mem_filter, decide_eq_true_eq]
    exact ⟨hsub.subset hij.2, hij.2⟩
  | some e₀ =>
    simp only [addOptEdge_some, List.mem_filter, Bool.or_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    exact ⟨hsub.subset hij.2, Or.inl hij.2⟩

/-- `addOptEdge` increases the arc count of `subDigraph G A` by at most `1`. -/
theorem arcCount_addOptEdge_le {G : Cslib.Complexity.Graph} {A : List (ℕ × ℕ)}
    (hsub : A.Sublist G.edges) (opt : Option (ℕ × ℕ)) :
    arcCount (subDigraph G (addOptEdge G A opt)) ≤ arcCount (subDigraph G A) + 1 := by
  classical
  cases opt with
  | none =>
    have hEq : subDigraph G (addOptEdge G A none) = subDigraph G A := by
      ext i j
      rw [subDigraph_adj, subDigraph_adj]
      simp only [addOptEdge_none, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hsub.subset h2, h2⟩⟩
    rw [hEq]; omega
  | some e₀ =>
    by_cases hvalid : e₀.1 ∈ G.distinctVertices ∧ e₀.2 ∈ G.distinctVertices
    · obtain ⟨i₀, hi₀⟩ := exists_fin_getElem_eq hvalid.1
      obtain ⟨j₀, hj₀⟩ := exists_fin_getElem_eq hvalid.2
      rw [arcCount_eq_card_filter, arcCount_eq_card_filter]
      have hinc : (Finset.univ.filter fun p : Fin G.distinctVertices.length ×
            Fin G.distinctVertices.length =>
              (subDigraph G (addOptEdge G A (some e₀))).Adj p.1 p.2) ⊆
          insert (i₀, j₀) (Finset.univ.filter fun p => (subDigraph G A).Adj p.1 p.2) := by
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, subDigraph_adj,
          addOptEdge_some, List.mem_filter, Bool.or_eq_true, decide_eq_true_eq,
          beq_iff_eq] at hp
        rcases hp.2.2 with hA | heq
        · exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (subDigraph_adj G A p.1 p.2).mpr ⟨hp.1, hA⟩⟩)
        · have h1 : p.1 = i₀ := distinctVertices_inj ((Prod.mk.inj heq).1.trans hi₀.symm)
          have h2 : p.2 = j₀ := distinctVertices_inj ((Prod.mk.inj heq).2.trans hj₀.symm)
          exact Finset.mem_insert.mpr (Or.inl (Prod.ext h1 h2))
      exact (Finset.card_le_card hinc).trans (Finset.card_insert_le _ _)
    · have hEq : subDigraph G (addOptEdge G A (some e₀)) = subDigraph G A := by
        ext i j
        rw [subDigraph_adj, subDigraph_adj]
        simp only [addOptEdge_some, List.mem_filter, Bool.or_eq_true,
          decide_eq_true_eq, beq_iff_eq]
        constructor
        · rintro ⟨hne, _, hA | heq⟩
          · exact ⟨hne, hA⟩
          · exfalso
            apply hvalid
            rw [← (Prod.mk.inj heq).1, ← (Prod.mk.inj heq).2]
            exact ⟨List.getElem_mem i.isLt, List.getElem_mem j.isLt⟩
        · rintro ⟨hne, hA⟩
          exact ⟨hne, hsub.subset hA, Or.inl hA⟩
      rw [hEq]; omega

private theorem sameSCCBool_eq_true_iff (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ))
    (i j : Fin G.distinctVertices.length) :
    sameSCCBool ⟨G.vertices, A⟩ G.distinctVertices[i] G.distinctVertices[j] = true ↔
      SameSCC (subDigraph G A) i j := by
  let H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
  simp only [sameSCCBool_eq, Bool.and_eq_true, decide_eq_true_eq, sameSCC_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨(@mem_dirReachFrom_iff H i j).mp h1, (@mem_dirReachFrom_iff H j i).mp h2⟩,
    fun ⟨h1, h2⟩ => ⟨(@mem_dirReachFrom_iff H i j).mpr h1, (@mem_dirReachFrom_iff H j i).mpr h2⟩⟩

private theorem sccRep_mem_distinctVertices (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ))
    (i : Fin G.distinctVertices.length) :
    sccRep ⟨G.vertices, A⟩ G.distinctVertices[i] ∈ G.distinctVertices := by
  let H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
  have hself : G.distinctVertices[i] ∈
      H.distinctVertices.filter fun y => sameSCCBool H G.distinctVertices[i] y := by
    rw [List.mem_filter]
    exact ⟨List.getElem_mem i.isLt,
      (sameSCCBool_eq_true_iff G A i i).mpr (sameSCC_equivalence _ |>.refl i)⟩
  rw [sccRep_eq]
  cases hf : H.distinctVertices.filter fun y => sameSCCBool H G.distinctVertices[i] y with
  | nil => rw [hf] at hself; simp at hself
  | cons r rs =>
    have hr : r ∈ H.distinctVertices.filter fun y => sameSCCBool H G.distinctVertices[i] y := by
      rw [hf]; simp
    exact (List.mem_filter.mp hr).1

private theorem sccRep_sameSCC (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ))
    (i : Fin G.distinctVertices.length) :
    ∃ ir : Fin G.distinctVertices.length,
      G.distinctVertices[ir] = sccRep ⟨G.vertices, A⟩ G.distinctVertices[i] ∧
      SameSCC (subDigraph G A) i ir := by
  let H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
  have hself : G.distinctVertices[i] ∈
      H.distinctVertices.filter fun y => sameSCCBool H G.distinctVertices[i] y := by
    rw [List.mem_filter]
    exact ⟨List.getElem_mem i.isLt,
      (sameSCCBool_eq_true_iff G A i i).mpr (sameSCC_equivalence _ |>.refl i)⟩
  cases hf : H.distinctVertices.filter fun y => sameSCCBool H G.distinctVertices[i] y with
  | nil => rw [hf] at hself; simp at hself
  | cons r rs =>
    have hr : r ∈ H.distinctVertices.filter fun y => sameSCCBool H G.distinctVertices[i] y := by
      rw [hf]; simp
    have hrV : r ∈ G.distinctVertices := (List.mem_filter.mp hr).1
    obtain ⟨ir, hir⟩ := exists_fin_getElem_eq hrV
    have hscc : SameSCC (subDigraph G A) i ir := by
      have hb := (List.mem_filter.mp hr).2
      rw [← hir] at hb
      exact (sameSCCBool_eq_true_iff G A i ir).mp hb
    refine ⟨ir, ?_, hscc⟩
    rw [sccRep_eq]
    rw [hf]
    exact hir

private theorem sccRep_eq_iff_sameSCC (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ))
    (i j : Fin G.distinctVertices.length) :
    sccRep ⟨G.vertices, A⟩ G.distinctVertices[i] =
      sccRep ⟨G.vertices, A⟩ G.distinctVertices[j] ↔ SameSCC (subDigraph G A) i j := by
  let H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
  constructor
  · intro heq
    obtain ⟨ir, hir, h1⟩ := sccRep_sameSCC G A i
    obtain ⟨jr, hjr, h2⟩ := sccRep_sameSCC G A j
    have hijr : ir = jr := distinctVertices_inj (hir.trans (heq.trans hjr.symm))
    subst hijr
    exact (sameSCC_equivalence _).trans h1 ((sameSCC_equivalence _).symm h2)
  · intro hscc
    have hfilt : (H.distinctVertices.filter fun y => sameSCCBool H G.distinctVertices[i] y) =
        (H.distinctVertices.filter fun y => sameSCCBool H G.distinctVertices[j] y) := by
      refine List.filter_congr fun y hy => ?_
      obtain ⟨iy, rfl⟩ := exists_fin_getElem_eq (G := G) hy
      rw [Bool.eq_iff_iff, sameSCCBool_eq_true_iff G A i iy, sameSCCBool_eq_true_iff G A j iy]
      exact ⟨fun h => (sameSCC_equivalence _).trans ((sameSCC_equivalence _).symm hscc) h,
        fun h => (sameSCC_equivalence _).trans hscc h⟩
    have hne : (H.distinctVertices.filter fun y => sameSCCBool H G.distinctVertices[i] y) ≠ [] := by
      apply List.ne_nil_of_mem (a := G.distinctVertices[i])
      rw [List.mem_filter]
      exact ⟨List.getElem_mem i.isLt,
        (sameSCCBool_eq_true_iff G A i i).mpr (sameSCC_equivalence _ |>.refl i)⟩
    simp only [sccRep_eq]
    rw [hfilt]
    cases hf : H.distinctVertices.filter fun y => sameSCCBool H G.distinctVertices[j] y with
    | nil => rw [hfilt] at hne; exact (hne hf).elim
    | cons r rs => rfl

private theorem sccRep_mem_qReps (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ))
    (i : Fin G.distinctVertices.length) :
    sccRep ⟨G.vertices, A⟩ G.distinctVertices[i] ∈ qReps ⟨G.vertices, A⟩ := by
  obtain ⟨ir, hir, hscc⟩ := sccRep_sameSCC G A i
  rw [← hir]
  rw [qReps_eq]
  rw [List.mem_filter, beq_iff_eq]
  refine ⟨List.getElem_mem ir.isLt, ?_⟩
  have hEq := (sccRep_eq_iff_sameSCC G A i ir).mpr hscc
  exact hir.trans hEq

private theorem qAdjBool_eq_true_iff (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ))
    (ir₁ ir₂ : Fin G.distinctVertices.length)
    (hr₁ : G.distinctVertices[ir₁] ∈ qReps ⟨G.vertices, A⟩)
    (hr₂ : G.distinctVertices[ir₂] ∈ qReps ⟨G.vertices, A⟩) :
    qAdjBool G ⟨G.vertices, A⟩ G.distinctVertices[ir₁] G.distinctVertices[ir₂] = true ↔
      (quotDigraph (toFinDigraph G) (subDigraph G A)).Adj
        (Quotient.mk (sameSCCSetoid (subDigraph G A)) ir₁)
        (Quotient.mk (sameSCCSetoid (subDigraph G A)) ir₂) := by
  let H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
  have hfix₁ : G.distinctVertices[ir₁] = sccRep H G.distinctVertices[ir₁] :=
    beq_iff_eq.mp (List.mem_filter.mp hr₁).2
  have hfix₂ : G.distinctVertices[ir₂] = sccRep H G.distinctVertices[ir₂] :=
    beq_iff_eq.mp (List.mem_filter.mp hr₂).2
  simp only [qAdjBool_eq, Bool.and_eq_true, bne_iff_ne, List.any_eq_true, decide_eq_true_eq,
    beq_iff_eq, quotDigraph_adj]
  constructor
  · rintro ⟨hne, e, heG, ⟨⟨he1, he2⟩, hrep1⟩, hrep2⟩
    obtain ⟨iu, hiu⟩ := exists_fin_getElem_eq he1
    obtain ⟨iv, hiv⟩ := exists_fin_getElem_eq he2
    have hq_ne : Quotient.mk (sameSCCSetoid (subDigraph G A)) ir₁ ≠
        Quotient.mk (sameSCCSetoid (subDigraph G A)) ir₂ := by
      intro hEq
      have hscc := (quotient_mk_sameSCC_eq_iff (subDigraph G A) ir₁ ir₂).mp hEq
      have hre := (sccRep_eq_iff_sameSCC G A ir₁ ir₂).mpr hscc
      exact hne (hfix₁.trans (hre.trans hfix₂.symm))
    have hu_eq : Quotient.mk (sameSCCSetoid (subDigraph G A)) iu =
        Quotient.mk (sameSCCSetoid (subDigraph G A)) ir₁ := by
      rw [quotient_mk_sameSCC_eq_iff, ← sccRep_eq_iff_sameSCC G A, hiu, hrep1, ← hfix₁]
    have hv_eq : Quotient.mk (sameSCCSetoid (subDigraph G A)) iv =
        Quotient.mk (sameSCCSetoid (subDigraph G A)) ir₂ := by
      rw [quotient_mk_sameSCC_eq_iff, ← sccRep_eq_iff_sameSCC G A, hiv, hrep2, ← hfix₂]
    have hne_uv : iu ≠ iv := fun h => hq_ne (hu_eq.symm.trans (by rw [h]; exact hv_eq))
    exact ⟨hq_ne, iu, iv, hu_eq, hv_eq, toFinDigraph_adj.mpr ⟨hne_uv, by rw [hiu, hiv]; exact heG⟩⟩
  · rintro ⟨hq_ne, iu, iv, hu_eq, hv_eq, huvG⟩
    rw [toFinDigraph_adj] at huvG
    refine ⟨fun hEq => hq_ne (by rw [distinctVertices_inj hEq]),
      (G.distinctVertices[iu], G.distinctVertices[iv]), huvG.2, ?_⟩
    have h1 : sccRep H G.distinctVertices[iu] = G.distinctVertices[ir₁] :=
      ((sccRep_eq_iff_sameSCC G A iu ir₁).mpr
        ((quotient_mk_sameSCC_eq_iff _ _ _).mp hu_eq)).trans hfix₁.symm
    have h2 : sccRep H G.distinctVertices[iv] = G.distinctVertices[ir₂] :=
      ((sccRep_eq_iff_sameSCC G A iv ir₂).mpr
        ((quotient_mk_sameSCC_eq_iff _ _ _).mp hv_eq)).trans hfix₂.symm
    exact ⟨⟨⟨List.getElem_mem iu.isLt, List.getElem_mem iv.isLt⟩, h1⟩, h2⟩

private theorem witnessEdge_spec (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ))
    (ir₁ ir₂ : Fin G.distinctVertices.length)
    (hr₁ : G.distinctVertices[ir₁] ∈ qReps ⟨G.vertices, A⟩)
    (hr₂ : G.distinctVertices[ir₂] ∈ qReps ⟨G.vertices, A⟩)
    (hadj : qAdjBool G ⟨G.vertices, A⟩ G.distinctVertices[ir₁] G.distinctVertices[ir₂] = true) :
    ∃ e₀ : ℕ × ℕ, witnessEdge G ⟨G.vertices, A⟩
        G.distinctVertices[ir₁] G.distinctVertices[ir₂] = some e₀ ∧
      ∃ iu iv : Fin G.distinctVertices.length,
        G.distinctVertices[iu] = e₀.1 ∧ G.distinctVertices[iv] = e₀.2 ∧
        iu ≠ iv ∧ e₀ ∈ G.edges ∧
        Quotient.mk (sameSCCSetoid (subDigraph G A)) iu =
          Quotient.mk (sameSCCSetoid (subDigraph G A)) ir₁ ∧
        Quotient.mk (sameSCCSetoid (subDigraph G A)) iv =
          Quotient.mk (sameSCCSetoid (subDigraph G A)) ir₂ := by
  let H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
  have hfix₁ : G.distinctVertices[ir₁] = sccRep H G.distinctVertices[ir₁] :=
    beq_iff_eq.mp (List.mem_filter.mp hr₁).2
  have hfix₂ : G.distinctVertices[ir₂] = sccRep H G.distinctVertices[ir₂] :=
    beq_iff_eq.mp (List.mem_filter.mp hr₂).2
  simp only [qAdjBool_eq, Bool.and_eq_true, bne_iff_ne, List.any_eq_true] at hadj
  obtain ⟨hne, e, heG, hpred⟩ := hadj
  cases hfind : witnessEdge G H G.distinctVertices[ir₁] G.distinctVertices[ir₂] with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hfind e heG
    exact hnone (by simp only [Bool.and_eq_true]; exact hpred)
  | some e₀ =>
    have he₀G : e₀ ∈ G.edges := List.mem_of_find?_eq_some hfind
    have hp₀ := List.find?_some hfind
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp₀
    obtain ⟨⟨⟨he1, he2⟩, hr1⟩, hr2⟩ := hp₀
    obtain ⟨iu, hiu⟩ := exists_fin_getElem_eq he1
    obtain ⟨iv, hiv⟩ := exists_fin_getElem_eq he2
    have hu_eq : Quotient.mk (sameSCCSetoid (subDigraph G A)) iu =
        Quotient.mk (sameSCCSetoid (subDigraph G A)) ir₁ := by
      rw [quotient_mk_sameSCC_eq_iff, ← sccRep_eq_iff_sameSCC G A, hiu, hr1, ← hfix₁]
    have hv_eq : Quotient.mk (sameSCCSetoid (subDigraph G A)) iv =
        Quotient.mk (sameSCCSetoid (subDigraph G A)) ir₂ := by
      rw [quotient_mk_sameSCC_eq_iff, ← sccRep_eq_iff_sameSCC G A, hiv, hr2, ← hfix₂]
    have hne_uv : iu ≠ iv := by
      intro hEq; subst hEq
      have : sccRep H e₀.1 = sccRep H e₀.2 := by rw [← hiu, ← hiv]
      exact hne (hr1.symm.trans (this.trans hr2))
    exact ⟨e₀, rfl, iu, iv, hiu, hiv, hne_uv, he₀G, hu_eq, hv_eq⟩

/-- Soundness of `qLayerAvoid`: every step forward preserves membership if `c ∈ qReps H ∧ c ≠ b`. -/
private theorem qLayerAvoid_step_mono (G H : Cslib.Complexity.Graph) (b c : ℕ)
    (hc : c ∈ qReps H) (hcb : c ≠ b) :
    ∀ t x, x ∈ qLayerAvoid G H b c t → x ∈ qLayerAvoid G H b c (t + 1) := by
  intro t x hx
  simp only [qLayerAvoid_succ, qStepAvoid_eq, List.mem_filter,
    Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq]
  cases t with
  | zero =>
    simp only [qLayerAvoid_zero, List.mem_singleton] at hx
    subst hx
    exact ⟨hc, hcb, Or.inl (by simp [qLayerAvoid_zero])⟩
  | succ k =>
    have hx' := hx
    simp only [qLayerAvoid_succ, qStepAvoid_eq, List.mem_filter,
      Bool.and_eq_true, bne_iff_ne] at hx'
    exact ⟨hx'.1, hx'.2.1, Or.inl hx⟩

private theorem qLayerAvoid_step_adj (G H : Cslib.Complexity.Graph) (b c : ℕ)
    {t x y : ℕ} (hx : x ∈ qLayerAvoid G H b c t) (hy : y ∈ qReps H) (hyb : y ≠ b)
    (hadj : qAdjBool G H x y = true) : y ∈ qLayerAvoid G H b c (t + 1) := by
  simp only [qLayerAvoid_succ, qStepAvoid_eq, List.mem_filter,
    Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
  exact ⟨hy, hyb, Or.inr ⟨x, hx, hadj⟩⟩

/-- Soundness of `qLayerAvoid`: every element in `qLayerAvoid G H b c t` is reachable from `c`
in `quotDigraph (toFinDigraph G) (subDigraph G A)` avoiding `b`. -/
private theorem qLayerAvoid_sound (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ))
    (ib ic : Fin G.distinctVertices.length)
    (hb_rep : G.distinctVertices[ib] ∈ qReps ⟨G.vertices, A⟩)
    (hc_rep : G.distinctVertices[ic] ∈ qReps ⟨G.vertices, A⟩)
    (hcb : ic ≠ ib) :
    ∀ t y, y ∈ qLayerAvoid G ⟨G.vertices, A⟩ G.distinctVertices[ib] G.distinctVertices[ic] t →
      ∃ iy : Fin G.distinctVertices.length,
        G.distinctVertices[iy] = y ∧ G.distinctVertices[iy] ∈ qReps ⟨G.vertices, A⟩ ∧
        Relation.ReflTransGen
          (fun X Y => (quotDigraph (toFinDigraph G) (subDigraph G A)).Adj X Y ∧
            X ≠ Quotient.mk (sameSCCSetoid (subDigraph G A)) ib ∧
            Y ≠ Quotient.mk (sameSCCSetoid (subDigraph G A)) ib)
          (Quotient.mk (sameSCCSetoid (subDigraph G A)) ic)
          (Quotient.mk (sameSCCSetoid (subDigraph G A)) iy)
  | 0, y, hy => by
    simp only [qLayerAvoid_zero, List.mem_singleton] at hy
    exact ⟨ic, hy.symm, hc_rep, Relation.ReflTransGen.refl⟩
  | t + 1, y, hy => by
    let H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
    simp only [qLayerAvoid_succ, qStepAvoid_eq, List.mem_filter,
      Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hy
    rcases hy with ⟨hy_rep, hyb, hyPrev | ⟨x, hx, hadj⟩⟩
    · exact qLayerAvoid_sound G A ib ic hb_rep hc_rep hcb t y hyPrev
    · obtain ⟨ix, hix, hx_rep, hreach⟩ := qLayerAvoid_sound G A ib ic hb_rep hc_rep hcb t x hx
      obtain ⟨iy, hiy⟩ := exists_fin_getElem_eq (G := G) (List.mem_filter.mp hy_rep).1
      have hy_rep' : G.distinctVertices[iy] ∈ qReps H := hiy.symm ▸ hy_rep
      have hfix_b : G.distinctVertices[ib] = sccRep H G.distinctVertices[ib] :=
        beq_iff_eq.mp (List.mem_filter.mp hb_rep).2
      have hfix_x : G.distinctVertices[ix] = sccRep H G.distinctVertices[ix] :=
        beq_iff_eq.mp (List.mem_filter.mp hx_rep).2
      have hfix_y : G.distinctVertices[iy] = sccRep H G.distinctVertices[iy] :=
        beq_iff_eq.mp (List.mem_filter.mp hy_rep').2
      have hxb_q : Quotient.mk (sameSCCSetoid (subDigraph G A)) ix ≠
          Quotient.mk (sameSCCSetoid (subDigraph G A)) ib := by
        rcases Relation.ReflTransGen.cases_tail hreach with hEq | ⟨_, _, hstep⟩
        · intro hxb
          have hfix_c : G.distinctVertices[ic] = sccRep H G.distinctVertices[ic] :=
            beq_iff_eq.mp (List.mem_filter.mp hc_rep).2
          have hre := (sccRep_eq_iff_sameSCC G A ic ib).mpr
            ((quotient_mk_sameSCC_eq_iff _ _ _).mp (hEq.symm.trans hxb))
          exact hcb (distinctVertices_inj (hfix_c.trans (hre.trans hfix_b.symm)))
        · exact hstep.2.2
      have hyb_q : Quotient.mk (sameSCCSetoid (subDigraph G A)) iy ≠
          Quotient.mk (sameSCCSetoid (subDigraph G A)) ib := by
        intro hEq
        have hre := (sccRep_eq_iff_sameSCC G A iy ib).mpr
          ((quotient_mk_sameSCC_eq_iff _ _ _).mp hEq)
        exact hyb (hiy.symm.trans (hfix_y.trans (hre.trans hfix_b.symm)))
      have hQadj := (qAdjBool_eq_true_iff G A ix iy hx_rep hy_rep').mp
        (by rw [hix, hiy]; exact hadj)
      exact ⟨iy, hiy, hy_rep', hreach.tail ⟨hQadj, hxb_q, hyb_q⟩⟩

/-- If `NoLongCycle` already holds on `Q(G, A)`, then `findCycleTriple` returns `none`. -/
private theorem findCycleTriple_eq_none_of_noLongCycle (G : Cslib.Complexity.Graph)
    (A : List (ℕ × ℕ)) (hnolc : NoLongCycle (quotDigraph (toFinDigraph G) (subDigraph G A))) :
    findCycleTriple G ⟨G.vertices, A⟩ = none := by
  let H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
  cases hf : findCycleTriple G H with
  | none => rfl
  | some t =>
    exfalso
    rcases t with ⟨a, b, c⟩
    have ht_mem := List.mem_of_find?_eq_some hf
    have ht_ok := List.find?_some hf
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at ht_mem
    obtain ⟨a', ha_rep, b', hb_rep, c', hc_rep, rfl, rfl, rfl⟩ := ht_mem
    simp only [hasLongCycleTriple_eq, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ht_ok
    obtain ⟨⟨⟨⟨⟨hab, hbc⟩, hac⟩, hqab⟩, hqbc⟩, ha_lay⟩ := ht_ok
    obtain ⟨ia, hia⟩ := exists_fin_getElem_eq (G := G) (List.mem_filter.mp ha_rep).1
    obtain ⟨ib, hib⟩ := exists_fin_getElem_eq (G := G) (List.mem_filter.mp hb_rep).1
    obtain ⟨ic, hic⟩ := exists_fin_getElem_eq (G := G) (List.mem_filter.mp hc_rep).1
    have ha_rep' : G.distinctVertices[ia] ∈ qReps H := hia.symm ▸ ha_rep
    have hb_rep' : G.distinctVertices[ib] ∈ qReps H := hib.symm ▸ hb_rep
    have hc_rep' : G.distinctVertices[ic] ∈ qReps H := hic.symm ▸ hc_rep
    have hfix_a : G.distinctVertices[ia] = sccRep H G.distinctVertices[ia] :=
      beq_iff_eq.mp (List.mem_filter.mp ha_rep').2
    have hfix_b : G.distinctVertices[ib] = sccRep H G.distinctVertices[ib] :=
      beq_iff_eq.mp (List.mem_filter.mp hb_rep').2
    have hfix_c : G.distinctVertices[ic] = sccRep H G.distinctVertices[ic] :=
      beq_iff_eq.mp (List.mem_filter.mp hc_rep').2
    have hne_ab : Quotient.mk (sameSCCSetoid (subDigraph G A)) ia ≠
        Quotient.mk (sameSCCSetoid (subDigraph G A)) ib := fun hEq =>
      hab (hia.symm.trans (hfix_a.trans (((sccRep_eq_iff_sameSCC G A ia ib).mpr
        ((quotient_mk_sameSCC_eq_iff _ _ _).mp hEq)).trans (hfix_b.symm.trans hib))))
    have hne_bc : Quotient.mk (sameSCCSetoid (subDigraph G A)) ib ≠
        Quotient.mk (sameSCCSetoid (subDigraph G A)) ic := fun hEq =>
      hbc (hib.symm.trans (hfix_b.trans (((sccRep_eq_iff_sameSCC G A ib ic).mpr
        ((quotient_mk_sameSCC_eq_iff _ _ _).mp hEq)).trans (hfix_c.symm.trans hic))))
    have hne_ac : Quotient.mk (sameSCCSetoid (subDigraph G A)) ia ≠
        Quotient.mk (sameSCCSetoid (subDigraph G A)) ic := fun hEq =>
      hac (hia.symm.trans (hfix_a.trans (((sccRep_eq_iff_sameSCC G A ia ic).mpr
        ((quotient_mk_sameSCC_eq_iff _ _ _).mp hEq)).trans (hfix_c.symm.trans hic))))
    have hQab := (qAdjBool_eq_true_iff G A ia ib ha_rep' hb_rep').mp
      (by rw [hia, hib]; exact hqab)
    have hQbc := (qAdjBool_eq_true_iff G A ib ic hb_rep' hc_rep').mp
      (by rw [hib, hic]; exact hqbc)
    have hcb : ic ≠ ib := fun h =>
      hbc (hib.symm.trans ((congrArg (G.distinctVertices[·]) h.symm).trans hic))
    obtain ⟨ia', hia', -, hreach⟩ := qLayerAvoid_sound G A ib ic hb_rep'
      hc_rep' hcb G.distinctVertices.length a' (by rw [hib, hic]; exact ha_lay)
    have hia_eq : ia' = ia := distinctVertices_inj (hia'.trans hia.symm)
    subst hia_eq
    exact (noLongCycle_iff _).mp hnolc _ _ _ hne_ab hne_bc hne_ac hQab hQbc hreach

/-- When `findCycleTriple` returns `none`, `quotDigraph (toFinDigraph G) (subDigraph G A)` has
no directed cycle of length `≥ 3`. -/
private theorem noLongCycle_of_findCycleTriple_none (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ))
    (hnone : findCycleTriple G ⟨G.vertices, A⟩ = none) :
    NoLongCycle (quotDigraph (toFinDigraph G) (subDigraph G A)) := by
  classical
  let H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
  let Q := quotDigraph (toFinDigraph G) (subDigraph G A)
  rw [noLongCycle_iff]
  intro Xa Xb Xc hab hbc hac hQab hQbc hreach
  -- Replace each quotient class by its canonical representative in `qReps H`.
  have hrep : ∀ X : Quotient (sameSCCSetoid (subDigraph G A)),
      ∃ ir : Fin G.distinctVertices.length,
        Quotient.mk (sameSCCSetoid (subDigraph G A)) ir = X ∧
        G.distinctVertices[ir] ∈ qReps H := by
    intro X
    obtain ⟨v, rfl⟩ := Quotient.exists_rep X
    obtain ⟨ir, hir, hscc⟩ := sccRep_sameSCC G A v
    refine ⟨ir, (quotient_mk_sameSCC_eq_iff _ _ _).mpr ((sameSCC_equivalence _).symm hscc), ?_⟩
    rw [hir]
    exact sccRep_mem_qReps G A v
  obtain ⟨ia, hXa, ha_rep⟩ := hrep Xa
  obtain ⟨ib, hXb, hb_rep⟩ := hrep Xb
  obtain ⟨ic, hXc, hc_rep⟩ := hrep Xc
  subst hXa; subst hXb; subst hXc
  -- Extract a simple chain of length `≤ n` from `Xc` to `Xa` avoiding `Xb`.
  obtain ⟨l, hh, hl, hch, hlen⟩ := exists_short_chain_of_reflTransGen hreach
  have hlen_n : l.length ≤ G.distinctVertices.length := by
    have hcard : Fintype.card (Quotient (sameSCCSetoid (subDigraph G A))) ≤
        G.distinctVertices.length := by
      have hsurj : Function.Surjective (Quotient.mk (sameSCCSetoid (subDigraph G A))) :=
        Quotient.mk_surjective
      simpa using Fintype.card_le_of_surjective _ hsurj
    omega
  -- Prove by induction on `k` that every vertex reachable in `≤ k` steps avoiding `Xb` lies in
  -- `qLayerAvoid G H G.distinctVertices[ib] G.distinctVertices[ic] k`.
  have hlayer : ∀ (k : ℕ) (ir : Fin G.distinctVertices.length),
      G.distinctVertices[ir] ∈ qReps H →
      (∃ q : List (Quotient (sameSCCSetoid (subDigraph G A))),
        q.head? = some (Quotient.mk _ ic) ∧
        q.getLast? = some (Quotient.mk _ ir) ∧
        q.IsChain (fun x y => Q.Adj x y ∧ x ≠ Quotient.mk _ ib ∧ y ≠ Quotient.mk _ ib) ∧
        q.length ≤ k + 1) →
      G.distinctVertices[ir] ∈
        qLayerAvoid G H G.distinctVertices[ib] G.distinctVertices[ic] k := by
    intro k
    induction k with
    | zero =>
      rintro ir hr ⟨q, hhq, hlq, -, hlenq⟩
      cases q with
      | nil => simp at hhq
      | cons x xs =>
        cases xs with
        | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hhq
          simp only [List.getLast?_singleton, Option.some.injEq] at hlq
          have heq_q : Quotient.mk (sameSCCSetoid (subDigraph G A)) ic =
              Quotient.mk (sameSCCSetoid (subDigraph G A)) ir := hhq.symm.trans hlq
          have hfix_c : G.distinctVertices[ic] = sccRep H G.distinctVertices[ic] :=
            beq_iff_eq.mp (List.mem_filter.mp hc_rep).2
          have hfix_r : G.distinctVertices[ir] = sccRep H G.distinctVertices[ir] :=
            beq_iff_eq.mp (List.mem_filter.mp hr).2
          have heq_v : G.distinctVertices[ir] = G.distinctVertices[ic] :=
            hfix_r.trans (((sccRep_eq_iff_sameSCC G A ic ir).mpr
              ((quotient_mk_sameSCC_eq_iff _ _ _).mp heq_q)).symm.trans hfix_c.symm)
          simp [qLayerAvoid_zero, heq_v]
        | cons _ _ => simp at hlenq
    | succ k ih =>
      rintro ir hr ⟨q, hhq, hlq, hchq, hlenq⟩
      have hcb_val : G.distinctVertices[ic] ≠ G.distinctVertices[ib] :=
        fun hEq => hbc (by rw [distinctVertices_inj hEq])
      by_cases hshort : q.length ≤ k + 1
      · exact qLayerAvoid_step_mono G H _ _ hc_rep hcb_val k _
          (ih ir hr ⟨q, hhq, hlq, hchq, hshort⟩)
      · cases hrev : q.reverse with
        | nil =>
          have : q = [] := List.reverse_eq_nil_iff.mp hrev
          rw [this] at hhq; simp at hhq
        | cons last revInit =>
          have hlast_eq : last = Quotient.mk (sameSCCSetoid (subDigraph G A)) ir := by
            have := List.getLast?_eq_head?_reverse (xs := q)
            rw [hrev, hlq] at this
            simpa using this.symm
          subst last
          cases revInit with
          | nil =>
            have hq1 : q = [Quotient.mk _ ir] := by
              have := congrArg List.reverse hrev; simpa using this
            rw [hq1] at hshort; simp at hshort
          | cons prev revRest =>
            let q' := (prev :: revRest).reverse
            have hq_eq : q = q' ++ [Quotient.mk _ ir] := by
              have := congrArg List.reverse hrev; simpa [q'] using this
            rw [hq_eq] at hchq
            have hch_app := List.isChain_append.mp hchq
            have hstep := hch_app.2.2 prev (by simp [q']) (Quotient.mk _ ir) rfl
            obtain ⟨ip, hXp, hp_rep⟩ := hrep prev
            have hh' : q'.head? = some (Quotient.mk _ ic) := by
              rw [hq_eq, List.head?_append_of_ne_nil _ (by simp [q'])] at hhq; exact hhq
            have hl' : q'.getLast? = some (Quotient.mk _ ip) := by simp [q', hXp]
            have hlen' : q'.length ≤ k + 1 := by
              rw [hq_eq, List.length_append] at hlenq; simp at hlenq; omega
            have hprev_mem := ih ip hp_rep ⟨q', hh', hl', hch_app.1, hlen'⟩
            have hrb_val : G.distinctVertices[ir] ≠ G.distinctVertices[ib] :=
              fun hEq => hstep.2.2 (by rw [distinctVertices_inj hEq])
            have hqadj : qAdjBool G H G.distinctVertices[ip] G.distinctVertices[ir] = true :=
              (qAdjBool_eq_true_iff G A ip ir hp_rep hr).mpr (hXp.symm ▸ hstep.1)
            exact qLayerAvoid_step_adj G H _ _ hprev_mem hr hrb_val hqadj
  have ha_mem := hlayer G.distinctVertices.length ia ha_rep ⟨l, hh, hl, hch, by omega⟩
  have htriple_mem : (G.distinctVertices[ia], G.distinctVertices[ib], G.distinctVertices[ic]) ∈
      (qReps H).flatMap fun a => (qReps H).flatMap fun b => (qReps H).map fun c => (a, b, c) := by
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨G.distinctVertices[ia], ha_rep, G.distinctVertices[ib], hb_rep,
      G.distinctVertices[ic], hc_rep, rfl⟩
  have hfalse := List.find?_eq_none.mp hnone _ htriple_mem
  have htrue : hasLongCycleTriple G H
      G.distinctVertices[ia] G.distinctVertices[ib] G.distinctVertices[ic] = true := by
    rw [hasLongCycleTriple_eq]
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨fun h => hab (by rw [distinctVertices_inj h]),
      fun h => hbc (by rw [distinctVertices_inj h])⟩,
      fun h => hac (by rw [distinctVertices_inj h])⟩,
      (qAdjBool_eq_true_iff G A ia ib ha_rep hb_rep).mpr hQab⟩,
      (qAdjBool_eq_true_iff G A ib ic hb_rep hc_rep).mpr hQbc⟩, ha_mem⟩
  exact hfalse htrue

/-- One step of `contract3CycleStep` either finds no `≥ 3`-cycle (leaving `subDigraph G A`
unchanged with `NoLongCycle`) or contracts a simple directed cycle of length `ℓ ≥ 3`, reducing
`sccCount` by at least `2` while maintaining `2 * arcCount + 3 * sccCount`. -/
private theorem contract3CycleStep_spec (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ))
    (hsub : A.Sublist G.edges) :
    let A' := contract3CycleStep G A
    A'.Sublist G.edges ∧
    subDigraph G A ≤ subDigraph G A' ∧
    2 * arcCount (subDigraph G A') + 3 * sccCount (subDigraph G A') ≤
      2 * arcCount (subDigraph G A) + 3 * sccCount (subDigraph G A) ∧
    ((subDigraph G A' = subDigraph G A ∧
        NoLongCycle (quotDigraph (toFinDigraph G) (subDigraph G A'))) ∨
      sccCount (subDigraph G A') + 2 ≤ sccCount (subDigraph G A)) := by
  let H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
  rw [contract3CycleStep_eq]
  dsimp only
  cases hfind : findCycleTriple G H with
  | none =>
    simp only [Option.elim_none]
    have hEq : subDigraph G (G.edges.filter fun e => decide (e ∈ A)) = subDigraph G A := by
      ext i j
      rw [subDigraph_adj, subDigraph_adj, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hsub.subset h2, h2⟩⟩
    refine ⟨List.filter_sublist, hEq.ge, by rw [hEq],
      Or.inl ⟨hEq, by rw [hEq]; exact noLongCycle_of_findCycleTriple_none G A hfind⟩⟩
  | some t =>
    rcases t with ⟨a, b, c⟩
    simp only [Option.elim_some]
    have ht_mem := List.mem_of_find?_eq_some hfind
    have ht_ok := List.find?_some hfind
    simp only [List.mem_flatMap, List.mem_map, Prod.mk.injEq] at ht_mem
    obtain ⟨a', ha_rep, b', hb_rep, c', hc_rep, ha_eq, hb_eq, hc_eq⟩ := ht_mem
    rw [ha_eq] at ha_rep
    rw [hb_eq] at hb_rep
    rw [hc_eq] at hc_rep
    simp only [hasLongCycleTriple_eq, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at ht_ok
    obtain ⟨⟨⟨⟨⟨hab, hbc⟩, hac⟩, hqab⟩, hqbc⟩, ha_lay⟩ := ht_ok
    obtain ⟨ia, hia⟩ := exists_fin_getElem_eq (G := G) (List.mem_filter.mp ha_rep).1
    obtain ⟨ib, hib⟩ := exists_fin_getElem_eq (G := G) (List.mem_filter.mp hb_rep).1
    obtain ⟨ic, hic⟩ := exists_fin_getElem_eq (G := G) (List.mem_filter.mp hc_rep).1
    -- Characterize `d = shortestDistAvoid G H a b c`: `1 ≤ d ≤ n`, `a ∈ L_d`, `∀ t < d, a ∉ L_t`.
    let d := shortestDistAvoid G H a b c
    have hex_t : ∃ t ∈ List.range (G.distinctVertices.length + 1),
        decide (a ∈ qLayerAvoid G H b c t) = true :=
      ⟨G.distinctVertices.length, List.mem_range.mpr (Nat.lt_succ_self _), decide_eq_true ha_lay⟩
    have hd_props : d ≤ G.distinctVertices.length ∧ a ∈ qLayerAvoid G H b c d ∧
        ∀ t < d, a ∉ qLayerAvoid G H b c t := by
      dsimp only [d]; rw [shortestDistAvoid_eq]
      cases hft : (List.range (G.distinctVertices.length + 1)).find?
          (fun t => decide (a ∈ qLayerAvoid G H b c t)) with
      | none =>
        obtain ⟨t₀, ht₀, hok₀⟩ := hex_t
        exact ((List.find?_eq_none.mp hft t₀ ht₀) hok₀).elim
      | some t =>
        simp only [Option.getD_some]
        have ht_rng := List.mem_range.mp (List.mem_of_find?_eq_some hft)
        have ht_dec := List.find?_some hft
        have ht_mem : a ∈ qLayerAvoid G H b c t := decide_eq_true_eq.mp ht_dec
        refine ⟨by omega, ht_mem, fun s hs ha_s => ?_⟩
        have hs_idx : s < (List.range (G.distinctVertices.length + 1)).length := by
          simp; omega
        have hfind_idx := List.find?_eq_some_iff_getElem.mp hft
        obtain ⟨_, i₀, hi₀, hi₀_eq, hmin⟩ := hfind_idx
        have ht_eq_i₀ : t = i₀ := by simpa [List.getElem_range] using hi₀_eq.symm
        have hlt_i₀ : s < i₀ := by omega
        have hnot := hmin s hlt_i₀
        simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not] at hnot
        exact hnot ha_s
    obtain ⟨hd_le, ha_d, ha_min⟩ := hd_props
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0] at ha_d
      simp only [qLayerAvoid_zero, List.mem_singleton] at ha_d
      exact hac ha_d
    -- Build `acc₀` and trace the `d` backtracking steps.
    let acc₀ := addOptEdge G (addOptEdge G A (witnessEdge G H a b)) (witnessEdge G H b c)
    have hacc₀_sub : acc₀.Sublist G.edges := addOptEdge_sublist _ _ _
    have hacc₀_le : subDigraph G A ≤ subDigraph G acc₀ :=
      (subDigraph_mono_addOptEdge hsub _).trans
        (subDigraph_mono_addOptEdge (addOptEdge_sublist _ _ _) _)
    have hacc₀_arc : arcCount (subDigraph G acc₀) ≤ arcCount (subDigraph G A) + 2 := by
      have h1 := arcCount_addOptEdge_le hsub (witnessEdge G H a b)
      have h2 := arcCount_addOptEdge_le (addOptEdge_sublist G A (witnessEdge G H a b))
        (witnessEdge G H b c)
      dsimp only [acc₀]
      omega
    -- Witness edges for `(a, b)` and `(b, c)` are in `acc₀`.
    have hw_ab := witnessEdge_spec G A ia ib (hia.symm ▸ ha_rep) (hib.symm ▸ hb_rep)
      (hia.symm ▸ hib.symm ▸ hqab)
    have hw_bc := witnessEdge_spec G A ib ic (hib.symm ▸ hb_rep) (hic.symm ▸ hc_rep)
      (hib.symm ▸ hic.symm ▸ hqbc)
    -- Pure sequence of backtracked vertices `v k = ((backtrackStep G H b c)^[d - k] ...).1.2`.
    let stOf : ℕ → (ℕ × ℕ) × List (ℕ × ℕ) := fun k => (backtrackStep G H b c)^[k] ((d, a), acc₀)
    have hback_inv : ∀ k ≤ d,
        (stOf k).1.1 = d - k ∧
        (stOf k).1.2 ∈ qLayerAvoid G H b c (d - k) ∧
        (∀ t < d - k, (stOf k).1.2 ∉ qLayerAvoid G H b c t) ∧
        (stOf k).1.2 ∈ qReps H ∧
        (stOf k).1.2 ≠ b ∧
        (stOf k).2.Sublist G.edges ∧
        subDigraph G acc₀ ≤ subDigraph G (stOf k).2 ∧
        arcCount (subDigraph G (stOf k).2) ≤ arcCount (subDigraph G A) + (k + 2) ∧
        ∀ j, j < k →
          ∃ iu iv : Fin G.distinctVertices.length,
            (subDigraph G (stOf k).2).Adj iu iv ∧
            sccRep H G.distinctVertices[iu] = (stOf (j + 1)).1.2 ∧
            sccRep H G.distinctVertices[iv] = (stOf j).1.2 := by
      intro k
      induction k with
      | zero =>
        intro _
        dsimp only [stOf, Function.iterate_zero_apply]
        refine ⟨by omega, ha_d, ha_min, ha_rep, hab, hacc₀_sub, le_rfl, hacc₀_arc,
          fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
      | succ k ih =>
        intro hk
        obtain ⟨hrem, hcur_lay, hcur_min, hcur_rep, hcur_neb, hcur_sub, hcur_le, hcur_arc,
          hcur_edges⟩ := ih (by omega)
        have hstep_eq : stOf (k + 1) = backtrackStep G H b c (stOf k) :=
          Function.iterate_succ_apply' _ k _
        have hrem_pos : (stOf k).1.1 ≠ 0 := by omega
        have hbeq_false : ((stOf k).1.1 == 0) = false := beq_false_of_ne hrem_pos
        -- Since `cur ∈ L_{d-k}` and `cur ∉ L_{d-k-1}`, some `x ∈ L_{d-k-1}` has `qAdj x cur`.
        have hcur_not_prev : (stOf k).1.2 ∉ qLayerAvoid G H b c (d - k - 1) :=
          hcur_min (d - k - 1) (by omega)
        have hcur_in_succ : (stOf k).1.2 ∈ qLayerAvoid G H b c ((d - k - 1) + 1) := by
          rw [show d - k - 1 + 1 = d - k by omega]; exact hcur_lay
        simp only [qLayerAvoid_succ, qStepAvoid_eq, List.mem_filter,
          Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, decide_eq_true_eq,
          List.any_eq_true] at hcur_in_succ
        have hex_prev : ∃ x ∈ qLayerAvoid G H b c (d - k - 1),
            qAdjBool G H x (stOf k).1.2 = true := by
          rcases hcur_in_succ.2.2 with hprev | ⟨x, hx, hadj⟩
          · exact (hcur_not_prev hprev).elim
          · exact ⟨x, hx, hadj⟩
        set prevList := (qLayerAvoid G H b c ((stOf k).1.1 - 1)).filter fun x =>
          qAdjBool G H x (stOf k).1.2
        have hprevList_ne : prevList ≠ [] := by
          obtain ⟨x, hx, hadj⟩ := hex_prev
          apply List.ne_nil_of_mem (a := x)
          rw [List.mem_filter]
          exact ⟨by rwa [hrem], hadj⟩
        have hprev_eq : (stOf (k + 1)).1.2 = prevList.headD c := by
          rw [hstep_eq]; rw [backtrackStep_eq]; rw [ite_eq_right (by simp [hbeq_false])]
        have hprev_mem_list : (stOf (k + 1)).1.2 ∈ prevList := by
          rw [hprev_eq]
          cases hpl : prevList with
          | nil => exact (hprevList_ne hpl).elim
          | cons hd tl => simp
        have hprev_lay : (stOf (k + 1)).1.2 ∈ qLayerAvoid G H b c (d - (k + 1)) := by
          have := (List.mem_filter.mp hprev_mem_list).1
          rwa [hrem, show d - k - 1 = d - (k + 1) by omega] at this
        have hprev_adj : qAdjBool G H (stOf (k + 1)).1.2 (stOf k).1.2 = true :=
          (List.mem_filter.mp hprev_mem_list).2
        have hprev_rep : (stOf (k + 1)).1.2 ∈ qReps H := by
          rcases mem_qLayerAvoid_or G H b c (d - (k + 1)) _ hprev_lay with hEq | hrep
          · exact hEq ▸ hc_rep
          · exact hrep
        have hprev_neb : (stOf (k + 1)).1.2 ≠ b := by
          cases hdk : d - (k + 1) with
          | zero =>
            rw [hdk] at hprev_lay
            simp only [qLayerAvoid_zero, List.mem_singleton] at hprev_lay
            exact hprev_lay ▸ hbc.symm
          | succ m =>
            rw [hdk] at hprev_lay
            simp only [qLayerAvoid_succ, qStepAvoid_eq, List.mem_filter,
              Bool.and_eq_true, bne_iff_ne] at hprev_lay
            exact hprev_lay.2.1
        have hprev_min : ∀ t < d - (k + 1), (stOf (k + 1)).1.2 ∉ qLayerAvoid G H b c t := by
          intro t ht hmem
          have hcur_t1 := qLayerAvoid_step_adj G H b c hmem hcur_rep hcur_neb hprev_adj
          exact hcur_min (t + 1) (by omega) hcur_t1
        have hacc_eq : (stOf (k + 1)).2 =
            addOptEdge G (stOf k).2 (witnessEdge G H (stOf (k + 1)).1.2 (stOf k).1.2) := by
          rw [hprev_eq, hstep_eq]; rw [backtrackStep_eq]; rw [ite_eq_right (by simp [hbeq_false])]
        have hsub' : (stOf (k + 1)).2.Sublist G.edges := hacc_eq ▸ addOptEdge_sublist _ _ _
        have hle_step : subDigraph G (stOf k).2 ≤ subDigraph G (stOf (k + 1)).2 :=
          hacc_eq ▸ subDigraph_mono_addOptEdge hcur_sub _
        have harc' : arcCount (subDigraph G (stOf (k + 1)).2) ≤
            arcCount (subDigraph G A) + (k + 1 + 2) := by
          have := hacc_eq ▸ arcCount_addOptEdge_le hcur_sub
            (witnessEdge G H (stOf (k + 1)).1.2 (stOf k).1.2)
          omega
        refine ⟨by rw [hstep_eq]; rw [backtrackStep_eq]
                   rw [ite_eq_right (by simp [hbeq_false])]; dsimp only; omega,
          hprev_lay, hprev_min, hprev_rep, hprev_neb, hsub', hcur_le.trans hle_step, harc', ?_⟩
        intro j hj
        by_cases hjk : j < k
        · obtain ⟨iu, iv, huv, hru, hrv⟩ := hcur_edges j hjk
          exact ⟨iu, iv, hle_step huv, hru, hrv⟩
        · have hj_eq : j = k := by omega
          rw [hj_eq]
          obtain ⟨ip, hip⟩ := exists_fin_getElem_eq (G := G) (List.mem_filter.mp hprev_rep).1
          obtain ⟨iq, hiq⟩ := exists_fin_getElem_eq (G := G) (List.mem_filter.mp hcur_rep).1
          have hprev_rep' : G.distinctVertices[ip] ∈ qReps H := hip.symm ▸ hprev_rep
          have hcur_rep' : G.distinctVertices[iq] ∈ qReps H := hiq.symm ▸ hcur_rep
          obtain ⟨e₀, he₀_w, iu, iv, hiu, hiv, hne_uv, he₀G, hu_eq, hv_eq⟩ :=
            witnessEdge_spec G A ip iq hprev_rep' hcur_rep'
              (hip.symm ▸ hiq.symm ▸ hprev_adj)
          have hadj_uv : (subDigraph G (stOf (k + 1)).2).Adj iu iv := by
            rw [subDigraph_adj, hacc_eq, ← hip, ← hiq, he₀_w]
            refine ⟨hne_uv, ?_⟩
            simp only [addOptEdge_some, List.mem_filter, Bool.or_eq_true,
              decide_eq_true_eq, beq_iff_eq]
            rw [hiu, hiv]
            exact ⟨he₀G, Or.inr rfl⟩
          have hfix_p : G.distinctVertices[ip] = sccRep H G.distinctVertices[ip] :=
            beq_iff_eq.mp (List.mem_filter.mp hprev_rep').2
          have hfix_q : G.distinctVertices[iq] = sccRep H G.distinctVertices[iq] :=
            beq_iff_eq.mp (List.mem_filter.mp hcur_rep').2
          refine ⟨iu, iv, hadj_uv, ?_, ?_⟩
          · exact ((sccRep_eq_iff_sameSCC G A iu ip).mpr
              ((quotient_mk_sameSCC_eq_iff _ _ _).mp hu_eq)).trans (hfix_p.symm.trans hip)
          · exact ((sccRep_eq_iff_sameSCC G A iv iq).mpr
              ((quotient_mk_sameSCC_eq_iff _ _ _).mp hv_eq)).trans (hfix_q.symm.trans hiq)
    -- Apply invariant at `k = d` to build the simple cycle `C` of length `d + 2 ≥ 3`.
    obtain ⟨hrem_d, hcur_d, -, -, -, hsub_d, hle_d, harc_d, hedges_d⟩ := hback_inv d le_rfl
    have hc_eq_d : (stOf d).1.2 = c := by
      have : d - d = 0 := Nat.sub_self d
      rw [this] at hcur_d
      simp only [qLayerAvoid_zero, List.mem_singleton] at hcur_d
      exact hcur_d
    -- Define the `d + 2` cycle elements in `Quotient (sameSCCSetoid (subDigraph G A))`:
    -- index `j ≤ d` gives `(stOf (d - j)).1.2` (distance `j` from `c`), index `d + 1` gives `b`.
    let vertVal : Fin (d + 2) → ℕ := fun idx =>
      if h : idx.val ≤ d then (stOf (d - idx.val)).1.2 else b
    have hvert_rep : ∀ idx : Fin (d + 2), vertVal idx ∈ qReps H := fun idx => by
      dsimp only [vertVal]
      split_ifs with h
      · exact (hback_inv (d - idx.val) (by omega)).2.2.2.1
      · exact hb_rep
    have hvert_inj : Function.Injective vertVal := by
      intro idx₁ idx₂ hEq
      apply Fin.ext
      dsimp only [vertVal] at hEq
      split_ifs at hEq with h1 h2
      · rcases lt_trichotomy idx₁.val idx₂.val with hlt | heq | hgt
        · have hmem1 := (hback_inv (d - idx₁.val) (by omega)).2.1
          have hmin2 := (hback_inv (d - idx₂.val) (by omega)).2.2.1
          rw [show d - (d - idx₁.val) = idx₁.val by omega] at hmem1
          rw [show d - (d - idx₂.val) = idx₂.val by omega] at hmin2
          exact (hmin2 idx₁.val hlt (hEq ▸ hmem1)).elim
        · exact heq
        · have hmem2 := (hback_inv (d - idx₂.val) (by omega)).2.1
          have hmin1 := (hback_inv (d - idx₁.val) (by omega)).2.2.1
          rw [show d - (d - idx₂.val) = idx₂.val by omega] at hmem2
          rw [show d - (d - idx₁.val) = idx₁.val by omega] at hmin1
          exact (hmin1 idx₂.val hgt (hEq.symm ▸ hmem2)).elim
      · exact ((hback_inv (d - idx₁.val) (by omega)).2.2.2.2.1 hEq).elim
      · exact ((hback_inv (d - idx₂.val) (by omega)).2.2.2.2.1 hEq.symm).elim
      · omega
    let toQ : Fin (d + 2) → Quotient (sameSCCSetoid (subDigraph G A)) := fun idx =>
      Quotient.mk (sameSCCSetoid (subDigraph G A))
        (exists_fin_getElem_eq (G := G) (List.mem_filter.mp (hvert_rep idx)).1).choose
    have htoQ_inj : Function.Injective toQ := by
      intro idx₁ idx₂ hEq
      apply hvert_inj
      have hscc := (quotient_mk_sameSCC_eq_iff _ _ _).mp hEq
      have hre := (sccRep_eq_iff_sameSCC G A _ _).mpr hscc
      have h1_spec :=
        (exists_fin_getElem_eq (G := G) (List.mem_filter.mp (hvert_rep idx₁)).1).choose_spec
      have h2_spec :=
        (exists_fin_getElem_eq (G := G) (List.mem_filter.mp (hvert_rep idx₂)).1).choose_spec
      have hfix1 : vertVal idx₁ = sccRep H (vertVal idx₁) :=
        beq_iff_eq.mp (List.mem_filter.mp (hvert_rep idx₁)).2
      have hfix2 : vertVal idx₂ = sccRep H (vertVal idx₂) :=
        beq_iff_eq.mp (List.mem_filter.mp (hvert_rep idx₂)).2
      rw [h1_spec, h2_spec] at hre
      exact hfix1.trans (hre.trans hfix2.symm)
    let C : List (Quotient (sameSCCSetoid (subDigraph G A))) := (List.finRange (d + 2)).map toQ
    have hC_nd : C.Nodup := List.Nodup.map htoQ_inj (List.nodup_finRange (d + 2))
    have hC_len : C.length = d + 2 := by simp [C]
    have hC_cyc : ∀ i : Fin C.length,
        ∃ u v : Fin G.distinctVertices.length,
          Quotient.mk (sameSCCSetoid (subDigraph G A)) u = C[i] ∧
          Quotient.mk (sameSCCSetoid (subDigraph G A)) v =
            C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) ∧
          (subDigraph G (stOf d).2).Adj u v := by
      intro i
      have hi_lt : i.val < d + 2 := by omega
      have hmk_eq : ∀ (idx : Fin (d + 2)) (u : Fin G.distinctVertices.length),
          sccRep H G.distinctVertices[u] = vertVal idx →
          Quotient.mk (sameSCCSetoid (subDigraph G A)) u = toQ idx := by
        intro idx u hu
        dsimp only [toQ]
        rw [quotient_mk_sameSCC_eq_iff, ← sccRep_eq_iff_sameSCC G A]
        have hspec :=
          (exists_fin_getElem_eq (G := G) (List.mem_filter.mp (hvert_rep idx)).1).choose_spec
        have hfix : vertVal idx = sccRep H (vertVal idx) :=
          beq_iff_eq.mp (List.mem_filter.mp (hvert_rep idx)).2
        rw [hu, hspec, ← hfix]
      have hC_i : C[i] = toQ ⟨i.val, by omega⟩ := by simp [C]
      have hC_get : ∀ (k : ℕ) (hk : k < C.length), C[k]'hk = toQ ⟨k, by omega⟩ := by
        intro k hk; simp [C]
      rw [hC_i, hC_get _ (Nat.mod_lt _ (by omega))]
      by_cases hlt_d : i.val < d
      · -- Backtracked arc from `idx = i.val` to `idx = i.val + 1` (`j = d - 1 - i.val`).
        obtain ⟨iu, iv, huv, hru, hrv⟩ := hedges_d (d - 1 - i.val) (by omega)
        have hnext_mod : (i.val + 1) % C.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        refine ⟨iu, iv, ?_, ?_, huv⟩
        · apply hmk_eq
          dsimp only [vertVal]
          rw [dite_eq_left (by omega)]
          rw [show d - 1 - i.val + 1 = d - i.val by omega] at hru
          exact hru
        · apply hmk_eq
          dsimp only [vertVal]
          simp only [hnext_mod]
          rw [dite_eq_left (by omega), show d - (i.val + 1) = d - 1 - i.val by omega]
          exact hrv
      · by_cases hi_d : i.val = d
        · -- Arc `(a, b)` from `acc₀`!
          obtain ⟨e₀, he₀_w, iu, iv, hiu, hiv, hne_uv, he₀G, hu_eq, hv_eq⟩ := hw_ab
          have hnext_mod : (i.val + 1) % C.length = d + 1 := by
            rw [hi_d, Nat.mod_eq_of_lt (by omega)]
          have huv_acc0 : (subDigraph G acc₀).Adj iu iv := by
            apply subDigraph_mono_addOptEdge (addOptEdge_sublist _ _ _)
            rw [subDigraph_adj, ← hia, ← hib, he₀_w]
            refine ⟨hne_uv, ?_⟩
            simp only [addOptEdge_some, List.mem_filter, Bool.or_eq_true,
              decide_eq_true_eq, beq_iff_eq]
            rw [hiu, hiv]; exact ⟨he₀G, Or.inr rfl⟩
          have ha_rep' : G.distinctVertices[ia] ∈ qReps H := hia.symm ▸ ha_rep
          have hb_rep' : G.distinctVertices[ib] ∈ qReps H := hib.symm ▸ hb_rep
          have hfix_a : G.distinctVertices[ia] = sccRep H G.distinctVertices[ia] :=
            beq_iff_eq.mp (List.mem_filter.mp ha_rep').2
          have hfix_b : G.distinctVertices[ib] = sccRep H G.distinctVertices[ib] :=
            beq_iff_eq.mp (List.mem_filter.mp hb_rep').2
          refine ⟨iu, iv, ?_, ?_, hle_d huv_acc0⟩
          · apply hmk_eq
            dsimp only [vertVal]
            rw [dite_eq_left (by omega), hi_d, Nat.sub_self]
            exact ((sccRep_eq_iff_sameSCC G A iu ia).mpr
              ((quotient_mk_sameSCC_eq_iff _ _ _).mp hu_eq)).trans (hfix_a.symm.trans hia)
          · apply hmk_eq
            dsimp only [vertVal]
            simp only [hnext_mod]
            rw [dite_eq_right (by omega)]
            exact ((sccRep_eq_iff_sameSCC G A iv ib).mpr
              ((quotient_mk_sameSCC_eq_iff _ _ _).mp hv_eq)).trans (hfix_b.symm.trans hib)
        · -- `i.val = d + 1`: arc `(b, c)` from `acc₀`!
          have hi_d1 : i.val = d + 1 := by omega
          obtain ⟨e₀, he₀_w, iu, iv, hiu, hiv, hne_uv, he₀G, hu_eq, hv_eq⟩ := hw_bc
          have hnext_mod : (i.val + 1) % C.length = 0 := by
            rw [hi_d1, show d + 1 + 1 = C.length by omega, Nat.mod_self]
          have huv_acc0 : (subDigraph G acc₀).Adj iu iv := by
            rw [subDigraph_adj]
            refine ⟨hne_uv, ?_⟩
            dsimp only [acc₀]
            rw [← hib, ← hic, he₀_w]
            simp only [addOptEdge_some, List.mem_filter, Bool.or_eq_true, beq_iff_eq]
            rw [hiu, hiv]; exact ⟨he₀G, Or.inr rfl⟩
          have hb_rep' : G.distinctVertices[ib] ∈ qReps H := hib.symm ▸ hb_rep
          have hc_rep' : G.distinctVertices[ic] ∈ qReps H := hic.symm ▸ hc_rep
          have hfix_b : G.distinctVertices[ib] = sccRep H G.distinctVertices[ib] :=
            beq_iff_eq.mp (List.mem_filter.mp hb_rep').2
          have hfix_c : G.distinctVertices[ic] = sccRep H G.distinctVertices[ic] :=
            beq_iff_eq.mp (List.mem_filter.mp hc_rep').2
          refine ⟨iu, iv, ?_, ?_, hle_d huv_acc0⟩
          · apply hmk_eq
            dsimp only [vertVal]
            rw [dite_eq_right (by omega)]
            exact ((sccRep_eq_iff_sameSCC G A iu ib).mpr
              ((quotient_mk_sameSCC_eq_iff _ _ _).mp hu_eq)).trans (hfix_b.symm.trans hib)
          · apply hmk_eq
            dsimp only [vertVal]
            simp only [hnext_mod]
            rw [dite_eq_left (by omega), Nat.sub_zero, hc_eq_d]
            exact ((sccRep_eq_iff_sameSCC G A iv ic).mpr
              ((quotient_mk_sameSCC_eq_iff _ _ _).mp hv_eq)).trans (hfix_c.symm.trans hic)
    have hle_all : subDigraph G A ≤ subDigraph G (stOf d).2 := hacc₀_le.trans hle_d
    have hpot := potential_step_of_cycle_merge hle_all hC_nd (by omega)
      (by omega) hC_cyc
    have hdrop := sccCount_drop_of_cycle_merge hle_all hC_nd
      (List.ne_nil_of_length_pos (by omega)) hC_cyc
    have hdrop2 : sccCount (subDigraph G (stOf d).2) + 2 ≤ sccCount (subDigraph G A) := by omega
    change (stOf d).2.Sublist G.edges ∧ _
    exact ⟨hsub_d, hle_all, hpot, Or.inr hdrop2⟩

/-- Correctness of `qFinishEdges`: adds at most `arcCount (quotDigraph (toFinDigraph G)
(subDigraph G A))` arcs to `subDigraph G A`, making the resulting subgraph strongly connected
whenever `toFinDigraph G` is strongly connected. -/
private theorem qFinishEdges_spec (G : Cslib.Complexity.Graph) (A : List (ℕ × ℕ))
    [Fintype (Quotient (sameSCCSetoid (subDigraph G A)))]
    (hsub : A.Sublist G.edges) (hGsc : IsStronglyConnected (toFinDigraph G)) :
    let A₂ := qFinishEdges G A
    A₂.Sublist G.edges ∧
    subDigraph G A ≤ subDigraph G A₂ ∧
    IsStronglyConnected (subDigraph G A₂) ∧
    arcCount (subDigraph G A₂) ≤
      arcCount (subDigraph G A) + arcCount (quotDigraph (toFinDigraph G) (subDigraph G A)) := by
  classical
  let H : Cslib.Complexity.Graph := ⟨G.vertices, A⟩
  let Q := quotDigraph (toFinDigraph G) (subDigraph G A)
  let reps := qReps H
  let pairs := reps.flatMap fun r₁ => reps.map fun r₂ => (r₁, r₂)
  let step : List (ℕ × ℕ) → (ℕ × ℕ) → List (ℕ × ℕ) := fun acc p =>
    if p.1 != p.2 then addOptEdge G acc (witnessEdge G H p.1 p.2) else acc
  let A₀ := G.edges.filter fun e => decide (e ∈ A)
  have hA₀_sub : A₀.Sublist G.edges := List.filter_sublist
  have hA₀_eq : subDigraph G A₀ = subDigraph G A := by
    ext i j
    rw [subDigraph_adj, subDigraph_adj, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hsub.subset h2, h2⟩⟩
  have hreps_nd : reps.Nodup := List.Nodup.filter _ G.nodup_distinctVertices
  have hpairs_nd : pairs.Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun r₁ _ => List.Nodup.map (fun _ _ h => (Prod.mk.inj h).2) hreps_nd, ?_⟩
    exact hreps_nd.pairwise_of_forall_ne fun r₁ _ r₂ _ hne p hp1 hp2 => by
      simp only [List.mem_map] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, hEq⟩ := hp2
      exact hne (Prod.mk.inj hEq).1.symm
  -- Fold invariant over arbitrary list `l` of pairs in `reps × reps`.
  have hfold : ∀ (l : List (ℕ × ℕ)) (acc : List (ℕ × ℕ)),
      acc.Sublist G.edges → (∀ p ∈ l, p.1 ∈ reps ∧ p.2 ∈ reps) →
      let acc' := l.foldl step acc
      acc'.Sublist G.edges ∧
      subDigraph G acc ≤ subDigraph G acc' ∧
      arcCount (subDigraph G acc') ≤
        arcCount (subDigraph G acc) + (l.filter fun p => qAdjBool G H p.1 p.2).length ∧
      ∀ p ∈ l, qAdjBool G H p.1 p.2 = true →
        ∃ ir₁ ir₂ iu iv : Fin G.distinctVertices.length,
          G.distinctVertices[ir₁] = p.1 ∧ G.distinctVertices[ir₂] = p.2 ∧
          (subDigraph G acc').Adj iu iv ∧
          Quotient.mk (sameSCCSetoid (subDigraph G A)) iu =
            Quotient.mk (sameSCCSetoid (subDigraph G A)) ir₁ ∧
          Quotient.mk (sameSCCSetoid (subDigraph G A)) iv =
            Quotient.mk (sameSCCSetoid (subDigraph G A)) ir₂ := by
    intro l
    induction l with
    | nil =>
      intro acc hacc _
      exact ⟨hacc, le_rfl, by simp, fun _ hp => by simp at hp⟩
    | cons p ps ih =>
      intro acc hacc hmem
      have hp_reps := hmem p (by simp)
      have hps_reps : ∀ q ∈ ps, q.1 ∈ reps ∧ q.2 ∈ reps :=
        fun q hq => hmem q (List.mem_cons_of_mem _ hq)
      have hstep_sub : (step acc p).Sublist G.edges := by
        dsimp only [step]
        split_ifs
        · exact addOptEdge_sublist _ _ _
        · exact hacc
      have hstep_le : subDigraph G acc ≤ subDigraph G (step acc p) := by
        dsimp only [step]
        split_ifs
        · exact subDigraph_mono_addOptEdge hacc _
        · exact le_rfl
      have hstep_arc : arcCount (subDigraph G (step acc p)) ≤
          arcCount (subDigraph G acc) + (if qAdjBool G H p.1 p.2 then 1 else 0) := by
        by_cases hq : qAdjBool G H p.1 p.2 = true
        · simp only [hq, ↓reduceIte]
          dsimp only [step]
          split_ifs
          · exact arcCount_addOptEdge_le hacc _
          · omega
        · simp only [Bool.not_eq_true] at hq
          simp only [hq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          dsimp only [step]
          split_ifs with hne
          · -- `p.1 != p.2`, yet `qAdjBool = false` ⇒ `witnessEdge = none`, so graph unchanged!
            have hw_none : witnessEdge G H p.1 p.2 = none := by
              rw [witnessEdge_eq, List.find?_eq_none]
              intro e he hpred
              have htrue : qAdjBool G H p.1 p.2 = true := by
                rw [qAdjBool_eq]
                simp only [Bool.and_eq_true, List.any_eq_true]
                exact ⟨hne, e, he, by simpa only [Bool.and_eq_true] using hpred⟩
              rw [hq] at htrue; cases htrue
            have hEq : subDigraph G (addOptEdge G acc (witnessEdge G H p.1 p.2)) =
                subDigraph G acc := by
              rw [hw_none]
              ext i j
              rw [subDigraph_adj, subDigraph_adj]
              simp only [addOptEdge_none, List.mem_filter, decide_eq_true_eq]
              exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hacc.subset h2, h2⟩⟩
            rw [hEq]
          · exact le_rfl
      obtain ⟨hf_sub, hf_le, hf_arc, hf_wit⟩ := ih (step acc p) hstep_sub hps_reps
      have hfilt_len : ((p :: ps).filter fun q => qAdjBool G H q.1 q.2).length =
          (if qAdjBool G H p.1 p.2 then 1 else 0) +
            (ps.filter fun q => qAdjBool G H q.1 q.2).length := by
        cases hq : qAdjBool G H p.1 p.2 <;> simp [hq, Nat.add_comm]
      refine ⟨hf_sub, hstep_le.trans hf_le,
        by simp only [List.foldl_cons, hfilt_len]; omega, ?_⟩
      intro q hq hqadj
      rcases List.mem_cons.mp hq with rfl | hqps
      · obtain ⟨ir₁, hir₁⟩ := exists_fin_getElem_eq (G := G) (List.mem_filter.mp hp_reps.1).1
        obtain ⟨ir₂, hir₂⟩ := exists_fin_getElem_eq (G := G) (List.mem_filter.mp hp_reps.2).1
        obtain ⟨e₀, he₀_w, iu, iv, hiu, hiv, hne_uv, he₀G, hu_eq, hv_eq⟩ :=
          witnessEdge_spec G A ir₁ ir₂ (hir₁.symm ▸ hp_reps.1) (hir₂.symm ▸ hp_reps.2)
            (hir₁.symm ▸ hir₂.symm ▸ hqadj)
        have hne_q : (q.1 != q.2) = true := (Bool.and_eq_true _ _ |>.mp hqadj).1
        have hadj_step : (subDigraph G (step acc q)).Adj iu iv := by
          dsimp only [step]
          rw [ite_eq_left hne_q, subDigraph_adj, ← hir₁, ← hir₂, he₀_w]
          refine ⟨hne_uv, ?_⟩
          simp only [addOptEdge_some, List.mem_filter, Bool.or_eq_true,
            decide_eq_true_eq, beq_iff_eq]
          rw [hiu, hiv]; exact ⟨he₀G, Or.inr rfl⟩
        exact ⟨ir₁, ir₂, iu, iv, hir₁, hir₂, hf_le hadj_step, hu_eq, hv_eq⟩
      · exact hf_wit q hqps hqadj
  have hpairs_mem : ∀ p ∈ pairs, p.1 ∈ reps ∧ p.2 ∈ reps := by
    intro p hp
    simp only [pairs, List.mem_flatMap, List.mem_map] at hp
    obtain ⟨r₁, hr₁, r₂, hr₂, rfl⟩ := hp
    exact ⟨hr₁, hr₂⟩
  obtain ⟨hfin_sub, hfin_le, hfin_arc, hfin_wit⟩ := hfold pairs A₀ hA₀_sub hpairs_mem
  have hfin_len : (pairs.filter fun p => qAdjBool G H p.1 p.2).length ≤ arcCount Q := by
    rw [arcCount_eq_card_filter]
    have hnd_filt : (pairs.filter fun p => qAdjBool G H p.1 p.2).Nodup :=
      List.Nodup.filter _ hpairs_nd
    rw [← List.toFinset_card_of_nodup hnd_filt]
    have hle_fin : (pairs.filter fun p => qAdjBool G H p.1 p.2).toFinset.card ≤
        (Finset.univ.filter fun q : Quotient (sameSCCSetoid (subDigraph G A)) ×
          Quotient (sameSCCSetoid (subDigraph G A)) => Q.Adj q.1 q.2).card := by
      -- Map each filtered `(r₁, r₂)` to its quotient pair `(⟦ir₁⟧, ⟦ir₂⟧)` via `Classical.choice`
      -- or directly case-split on empty `G.distinctVertices`.
      by_cases hneV : Nonempty (Fin G.distinctVertices.length)
      · obtain ⟨i₀⟩ := hneV
        let mkQ : ℕ → Quotient (sameSCCSetoid (subDigraph G A)) := fun x =>
          if hx : x ∈ G.distinctVertices then
            Quotient.mk _ (exists_fin_getElem_eq hx).choose
          else Quotient.mk _ i₀
        refine Finset.card_le_card_of_injOn (fun p => (mkQ p.1, mkQ p.2)) ?_ ?_
        · intro p hp
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hp
          obtain ⟨hp_in, hqadj⟩ := hp
          obtain ⟨hr₁, hr₂⟩ := hpairs_mem p hp_in
          have hv1 : p.1 ∈ G.distinctVertices := (List.mem_filter.mp hr₁).1
          have hv2 : p.2 ∈ G.distinctVertices := (List.mem_filter.mp hr₂).1
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mkQ,
            dite_eq_left hv1, dite_eq_left hv2]
          set ir₁ := (exists_fin_getElem_eq hv1).choose
          set ir₂ := (exists_fin_getElem_eq hv2).choose
          have hir₁ : G.distinctVertices[ir₁] = p.1 := (exists_fin_getElem_eq hv1).choose_spec
          have hir₂ : G.distinctVertices[ir₂] = p.2 := (exists_fin_getElem_eq hv2).choose_spec
          exact (qAdjBool_eq_true_iff G A ir₁ ir₂ (hir₁.symm ▸ hr₁) (hir₂.symm ▸ hr₂)).mp
            (by rw [hir₁, hir₂]; exact hqadj)
        · intro p₁ hp₁ p₂ hp₂ hEq
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter] at hp₁ hp₂
          obtain ⟨hr1a, hr1b⟩ := hpairs_mem p₁ hp₁.1
          obtain ⟨hr2a, hr2b⟩ := hpairs_mem p₂ hp₂.1
          have hv1a : p₁.1 ∈ G.distinctVertices := (List.mem_filter.mp hr1a).1
          have hv1b : p₁.2 ∈ G.distinctVertices := (List.mem_filter.mp hr1b).1
          have hv2a : p₂.1 ∈ G.distinctVertices := (List.mem_filter.mp hr2a).1
          have hv2b : p₂.2 ∈ G.distinctVertices := (List.mem_filter.mp hr2b).1
          have hpair1 := (Prod.mk.inj hEq).1
          have hpair2 := (Prod.mk.inj hEq).2
          dsimp only [mkQ] at hpair1 hpair2
          rw [dite_eq_left hv1a, dite_eq_left hv2a] at hpair1
          rw [dite_eq_left hv1b, dite_eq_left hv2b] at hpair2
          have hfix1a : p₁.1 = sccRep H p₁.1 := beq_iff_eq.mp (List.mem_filter.mp hr1a).2
          have hfix1b : p₁.2 = sccRep H p₁.2 := beq_iff_eq.mp (List.mem_filter.mp hr1b).2
          have hfix2a : p₂.1 = sccRep H p₂.1 := beq_iff_eq.mp (List.mem_filter.mp hr2a).2
          have hfix2b : p₂.2 = sccRep H p₂.2 := beq_iff_eq.mp (List.mem_filter.mp hr2b).2
          have h1 : p₁.1 = p₂.1 := by
            have hs := (sccRep_eq_iff_sameSCC G A _ _).mpr
              ((quotient_mk_sameSCC_eq_iff _ _ _).mp hpair1)
            rw [(exists_fin_getElem_eq hv1a).choose_spec,
              (exists_fin_getElem_eq hv2a).choose_spec] at hs
            exact hfix1a.trans (hs.trans hfix2a.symm)
          have h2 : p₁.2 = p₂.2 := by
            have hs := (sccRep_eq_iff_sameSCC G A _ _).mpr
              ((quotient_mk_sameSCC_eq_iff _ _ _).mp hpair2)
            rw [(exists_fin_getElem_eq hv1b).choose_spec,
              (exists_fin_getElem_eq hv2b).choose_spec] at hs
            exact hfix1b.trans (hs.trans hfix2b.symm)
          exact Prod.ext h1 h2
      · have hnil : G.distinctVertices = [] := by
          cases hv : G.distinctVertices with
          | nil => rfl
          | cons x xs =>
            exfalso; apply hneV; exact ⟨⟨0, by rw [hv]; simp⟩⟩
        have hnil' : H.distinctVertices = [] := hnil
        have hreps_nil : reps = [] := by simp [reps, qReps_eq, hnil']
        have hpairs_nil : pairs = [] := by simp [pairs, hreps_nil]
        simp [hpairs_nil]
    exact hle_fin
  -- Prove strong connectivity of `subDigraph G (qFinishEdges G A)`.
  have hA2_le : subDigraph G A ≤ subDigraph G (qFinishEdges G A) := hA₀_eq ▸ hfin_le
  have hA2_sc : IsStronglyConnected (subDigraph G (qFinishEdges G A)) := by
    rw [isStronglyConnected_iff]
    intro i j
    have hQreach := (quotDigraph_isStronglyConnected hGsc).reachable
      (Quotient.mk (sameSCCSetoid (subDigraph G A)) i)
      (Quotient.mk (sameSCCSetoid (subDigraph G A)) j)
    suffices ∀ {X Y : Quotient (sameSCCSetoid (subDigraph G A))},
        Relation.ReflTransGen Q.Adj X Y →
        ∀ a b : Fin G.distinctVertices.length,
          Quotient.mk (sameSCCSetoid (subDigraph G A)) a = X →
          Quotient.mk (sameSCCSetoid (subDigraph G A)) b = Y →
          Relation.ReflTransGen (subDigraph G (qFinishEdges G A)).Adj a b from
      this hQreach i j rfl rfl
    intro X Y hr
    induction hr with
    | refl =>
      intro a b ha hb
      exact Relation.ReflTransGen.mono (fun _ _ h => hA2_le h) _ _
        ((sameSCC_iff _ _ _).mp ((quotient_mk_sameSCC_eq_iff _ _ _).mp (ha.trans hb.symm))).1
    | @tail Z W _ hZW ih =>
      intro a b ha hb
      obtain ⟨z, hz⟩ := Quotient.exists_rep Z
      have h1 := ih a z ha hz
      -- Find canonical reps `ir₁, ir₂` for `Z, W`.
      obtain ⟨ir₁, hir₁, hz_scc⟩ := sccRep_sameSCC G A z
      obtain ⟨ir₂, hir₂, hb_scc⟩ := sccRep_sameSCC G A b
      have hr₁_mem : G.distinctVertices[ir₁] ∈ reps := hir₁ ▸ sccRep_mem_qReps G A z
      have hr₂_mem : G.distinctVertices[ir₂] ∈ reps := hir₂ ▸ sccRep_mem_qReps G A b
      have hZ_eq : Quotient.mk (sameSCCSetoid (subDigraph G A)) ir₁ = Z :=
        ((quotient_mk_sameSCC_eq_iff _ _ _).mpr ((sameSCC_equivalence _).symm hz_scc)).trans hz
      have hW_eq : Quotient.mk (sameSCCSetoid (subDigraph G A)) ir₂ = W :=
        ((quotient_mk_sameSCC_eq_iff _ _ _).mpr ((sameSCC_equivalence _).symm hb_scc)).trans hb
      have hqadj : qAdjBool G H G.distinctVertices[ir₁] G.distinctVertices[ir₂] = true :=
        (qAdjBool_eq_true_iff G A ir₁ ir₂ hr₁_mem hr₂_mem).mpr (hZ_eq.symm ▸ hW_eq.symm ▸ hZW)
      have hpair_mem : (G.distinctVertices[ir₁], G.distinctVertices[ir₂]) ∈ pairs := by
        simp only [pairs, List.mem_flatMap, List.mem_map]
        exact ⟨G.distinctVertices[ir₁], hr₁_mem, G.distinctVertices[ir₂], hr₂_mem, rfl⟩
      obtain ⟨ir₁', ir₂', iu, iv, hir₁', hir₂', huv, hu_eq, hv_eq⟩ :=
        hfin_wit _ hpair_mem hqadj
      have heq1 : ir₁' = ir₁ := distinctVertices_inj hir₁'
      have heq2 : ir₂' = ir₂ := distinctVertices_inj hir₂'
      subst heq1; subst heq2
      have hzu : SameSCC (subDigraph G A) z iu :=
        (quotient_mk_sameSCC_eq_iff _ _ _).mp (hz.trans (hZ_eq.symm.trans hu_eq.symm))
      have hvb : SameSCC (subDigraph G A) iv b :=
        (quotient_mk_sameSCC_eq_iff _ _ _).mp (hv_eq.trans (hW_eq.trans hb.symm))
      have hstep_reach : Relation.ReflTransGen (subDigraph G (qFinishEdges G A)).Adj z b :=
        ((Relation.ReflTransGen.mono (fun _ _ h => hA2_le h) _ _
          ((sameSCC_iff _ _ _).mp hzu).1).tail huv).trans
          (Relation.ReflTransGen.mono (fun _ _ h => hA2_le h) _ _
            ((sameSCC_iff _ _ _).mp hvb).1)
      exact h1.trans hstep_reach
  have hfin_arc' : arcCount (subDigraph G (qFinishEdges G A)) ≤
      arcCount (subDigraph G A) + arcCount Q := by
    rw [hA₀_eq] at hfin_arc
    exact hfin_arc.trans (Nat.add_le_add_left hfin_len _)
  exact ⟨hfin_sub, hA2_le, hA2_sc, hfin_arc'⟩

/-- **Correctness & `7/4`-approximation of `contract3Cycles`**:
Whenever `toFinDigraph G` is strongly connected, `contract3Cycles G` has the same vertices as `G`,
is a strongly connected spanning subgraph of `toFinDigraph G`, and satisfies
`4 * arcCount (toFinDigraph (contract3Cycles G)) ≤ 7 * optSCSS (toFinDigraph G)`. -/
theorem contract3Cycles_spec (G : Cslib.Complexity.Graph)
    (hGsc : IsStronglyConnected (toFinDigraph G)) :
    (contract3Cycles G).vertices = G.vertices ∧
    toFinDigraph (contract3Cycles G) ≤ toFinDigraph G ∧
    IsStronglyConnected (toFinDigraph (contract3Cycles G)) ∧
    4 * arcCount (toFinDigraph (contract3Cycles G)) ≤ 7 * optSCSS (toFinDigraph G) := by
  classical
  let A_of : ℕ → List (ℕ × ℕ) := fun k => (contract3CycleStep G)^[k] []
  have hloop : ∀ k,
      (A_of k).Sublist G.edges ∧
      2 * arcCount (subDigraph G (A_of k)) + 3 * sccCount (subDigraph G (A_of k)) ≤
        3 * G.distinctVertices.length ∧
      (NoLongCycle (quotDigraph (toFinDigraph G) (subDigraph G (A_of k))) ∨
        sccCount (subDigraph G (A_of k)) + 2 * k ≤ G.distinctVertices.length) := by
    intro k
    induction k with
    | zero =>
      have hbot : subDigraph G [] = ⊥ := by
        ext i j; simp [subDigraph_adj]
      have harc0 : arcCount (subDigraph G []) = 0 := by
        rw [hbot, arcCount_eq_card_filter]; simp
      have hscc0 : sccCount (subDigraph G []) = G.distinctVertices.length := by
        rw [hbot, sccCount_bot, Fintype.card_fin]
      dsimp only [A_of, Function.iterate_zero_apply]
      refine ⟨List.nil_sublist _, by omega, Or.inr (by omega)⟩
    | succ k ih =>
      obtain ⟨hsubk, hpotk, htermk⟩ := ih
      have hstep := contract3CycleStep_spec G (A_of k) hsubk
      have hEq : A_of (k + 1) = contract3CycleStep G (A_of k) :=
        Function.iterate_succ_apply' _ k _
      rw [← hEq] at hstep
      obtain ⟨hsub', -, hpot', hdrop'⟩ := hstep
      refine ⟨hsub', by omega, ?_⟩
      rcases htermk with hnolc_k | hbound_k
      · left
        have hnone := findCycleTriple_eq_none_of_noLongCycle G (A_of k) hnolc_k
        have hsub_eq : subDigraph G (A_of (k + 1)) = subDigraph G (A_of k) := by
          ext i j
          rw [hEq, contract3CycleStep_eq, hnone]; simp only [Option.elim_none]
          rw [subDigraph_adj, subDigraph_adj, List.mem_filter, decide_eq_true_eq]
          exact ⟨fun ⟨h1, _, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, hsubk.subset h2, h2⟩⟩
        rwa [hsub_eq]
      · rcases hdrop' with ⟨_, hnolc'⟩ | hdrop
        · exact Or.inl hnolc'
        · exact Or.inr (by omega)
  obtain ⟨hsub1, hpot1, hterm1⟩ := hloop G.distinctVertices.length
  set A₁ := A_of G.distinctVertices.length
  have hnolc1 : NoLongCycle (quotDigraph (toFinDigraph G) (subDigraph G A₁)) := by
    rcases hterm1 with hnolc | hbound
    · exact hnolc
    · by_cases hn0 : G.distinctVertices.length = 0
      · rw [noLongCycle_iff]
        intro Xa
        obtain ⟨i, -⟩ := Quotient.exists_rep Xa
        exact absurd i.isLt (by omega)
      · have : Nonempty (Fin G.distinctVertices.length) := ⟨⟨0, by omega⟩⟩
        have h1 := one_le_sccCount (subDigraph G A₁)
        omega
  obtain ⟨hsub2, -, hsc2, harc2⟩ := qFinishEdges_spec G A₁ hsub1 hGsc
  have hQarc : arcCount (quotDigraph (toFinDigraph G) (subDigraph G A₁)) =
      2 * (sccCount (subDigraph G A₁) - 1) := by
    by_cases hn0 : G.distinctVertices.length = 0
    · have : IsEmpty (Fin G.distinctVertices.length) := ⟨fun i => absurd i.isLt (by omega)⟩
      have : IsEmpty (Quotient (sameSCCSetoid (subDigraph G A₁))) :=
        ⟨fun q => Quotient.inductionOn q isEmptyElim⟩
      have h0 : arcCount (quotDigraph (toFinDigraph G) (subDigraph G A₁)) = 0 := by
        rw [arcCount_eq_card_filter]; simp
      have hs0 : sccCount (subDigraph G A₁) = 0 := by
        rw [sccCount_eq_card]; exact Fintype.card_eq_zero
      omega
    · have : Nonempty (Fin G.distinctVertices.length) := ⟨⟨0, by omega⟩⟩
      have : Nonempty (Quotient (sameSCCSetoid (subDigraph G A₁))) := ⟨Quotient.mk _ ⟨0, by omega⟩⟩
      rw [sccCount_eq_card]
      exact arcCount_eq_two_mul_card_sub_one_of_noLongCycle
        (quotDigraph_isLoopless (toFinDigraph G) (subDigraph G A₁))
        (quotDigraph_isStronglyConnected hGsc) hnolc1
  have hbound74 := seven_quarter_scss_bound (H₁ := subDigraph G A₁)
    (H₂ := subDigraph G (qFinishEdges G A₁)) hGsc (by simpa [Fintype.card_fin] using hpot1)
    (by omega) hnolc1
  exact ⟨rfl, subDigraph_le_of_sublist hsub2, hsc2, hbound74⟩


end Correctness

end Papers.arxiv_2207_04321
