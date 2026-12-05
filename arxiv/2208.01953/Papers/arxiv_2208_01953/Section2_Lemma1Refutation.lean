module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, Saket Saurabh, Shuvam Kant Tripathi, "Maximum Minimal Feedback Vertex Set: A
   Parameterized Perspective", arXiv:2208.01953, https://arxiv.org/abs/2208.01953. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Problems.SAT
public import CslibFrontier.Computability.Complexity.Reduction
public import Papers.arxiv_2208_01953.Defs

import CslibFrontier.Computability.Complexity.Classes.P
import CslibFrontier.Computability.Complexity.Classes.P.Complement
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Logics.Propositional.CNF.ModelCount
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import Papers.arxiv_2208_01953.Section2_Reductions
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Section 2: Refutation of Lemma 1 (NP-Hardness of Extension Max Min FVS at `k = 1, γ(I) = 1`)

Refutes **Lemma 1** (`main.tex:301-303`) of `arXiv:2208.01953`, which claims that
**Extension Max Min FVS** can be solved in time $3^{k + \gamma(I)} n^{O(1)}$.

We construct a polynomial-time many-one reduction `satToExtensionMaxMinFVS` from `SAT` to valid
instances of `ExtensionMaxMinFVS` with constant parameter $k = 1$ and $\gamma(I) = 1$ (so
$k + \gamma(I) = 2$). Consequently, `ExtensionMaxMinFVS` is NP-hard even restricted to
$k = 1, \gamma(I) = 1$, and any FPT algorithm parameterized by $k + \gamma(I)$ (in particular, the
claimed $3^{k + \gamma(I)} n^{O(1)}$ algorithm of Lemma 1) implies $\mathrm{P} = \mathrm{NP}$.

## Main definitions

* `Papers.arxiv_2208_01953.satToExtensionMaxMinFVS`: polynomial-time reduction from `SAT` to
  `ExtensionMaxMinFVS` with $k = 1$ and $\gamma(I) = 1$.

## Main results

* `Papers.arxiv_2208_01953.isValid_satToExtensionMaxMinFVS`,
  `Papers.arxiv_2208_01953.satToExtensionMaxMinFVS_k`,
  `Papers.arxiv_2208_01953.extensionGamma_satToExtensionMaxMinFVS`,
  `Papers.arxiv_2208_01953.satToExtensionMaxMinFVS_mem_iff`,
  `Papers.arxiv_2208_01953.computableInPolyTime_satToExtensionMaxMinFVS`: properties of the
  reduction.
* `Papers.arxiv_2208_01953.extensionMaxMinFVS_k1_gamma1_npHard`,
  `Papers.arxiv_2208_01953.extensionMaxMinFVS_npHard`: NP-hardness of `ExtensionMaxMinFVS` at
  $k = 1, \gamma(I) = 1$.
* `Papers.arxiv_2208_01953.P_eq_NP_of_extensionMaxMinFVS_in_FPT`,
  `Papers.arxiv_2208_01953.P_eq_NP_of_lemma1`,
  `Papers.arxiv_2208_01953.not_lemma1_of_P_ne_NP`: refutation of Lemma 1 unless
  $\mathrm{P} = \mathrm{NP}$.
* `Papers.arxiv_2208_01953.extensionMaxMinFVS_nonvacuity`: concrete YES/NO witnesses at
  $k = 1, \gamma(I) = 1$.
-/

public section

namespace Papers.arxiv_2208_01953

open Cslib.Complexity Cslib.Logic.PL Turing.MultiTapeTM ComputableInPolyTime

/-! ### Reduction `satToExtensionMaxMinFVS` (`k = 1, γ(I) = 1`) -/

section Lemma1Refutation

private lemma graph_induced_adj_iff {G : Graph} {u v : {x // x ∈ G.vertices}} :
    G.induced.Adj u v ↔ u.1 ≠ v.1 ∧ ((u.1, v.1) ∈ G.edges ∨ (v.1, u.1) ∈ G.edges) :=
  Iff.rfl

/-- Nonempty list of distinct variables of `φ` (falling back to `[0]` when `φ` has no variables). -/
private def satVars (φ : CNF ℕ) : List ℕ :=
  if φ.distinctVars.isEmpty then [0] else φ.distinctVars

private lemma satVars_ne_nil (φ : CNF ℕ) : satVars φ ≠ [] := by
  unfold satVars
  split_ifs with h
  · decide
  · intro hemp; simp [hemp] at h

private lemma mem_satVars_of_mem_vars {φ : CNF ℕ} {x : ℕ} (hx : x ∈ φ.vars) :
    x ∈ satVars φ := by
  have hx' : x ∈ φ.distinctVars := CNF.mem_distinctVars.mpr hx
  unfold satVars
  split_ifs with hemp
  · simp [List.isEmpty_iff] at hemp
    simp [hemp] at hx'
  · exact hx'

/-- Fixed valid YES-instance of `ExtensionMaxMinFVS` with `k = 1` and `γ = 1` (`K₄` on `{0,1,2,3}`,
`W₁ = {0}`, `W₂ = {1}`), used as the image of the trivially satisfiable empty formula `[]`. -/
private def emptySatExtInstance : ExtensionMaxMinFVSInstance :=
  { graph := { vertices := [0, 1, 2, 3],
               edges := [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] }
    w1 := [0]
    w2 := [1]
    k := 1 }

/-- Nonempty-formula reduction from `φ : CNF ℕ` to an `ExtensionMaxMinFVSInstance` with `k = 1`
and `γ(I) = 1`. Vertex numbering (all pairwise distinct modulo 5):
`0 = a₁`, `1 = a₂`, `5i + 2 = tᵢ`, `5i + 3 = fᵢ`, `5j + 4 = cⱼ`, `5j + 5 = uⱼ`, `5j + 6 = vⱼ`. -/
private def nonemptySatExtInstance (φ : CNF ℕ) : ExtensionMaxMinFVSInstance :=
  let vs := satVars φ
  let n := vs.length
  let m := φ.length
  let verts : List ℕ :=
    [0, 1] ++
      (List.range n).flatMap (fun i => [5 * i + 2, 5 * i + 3]) ++
      (List.range m).flatMap (fun j => [5 * j + 4, 5 * j + 5, 5 * j + 6])
  let varEdges : List (ℕ × ℕ) :=
    (List.range n).flatMap fun i =>
      [(0, 5 * i + 2), (0, 5 * i + 3), (5 * i + 2, 5 * i + 3)]
  let clauseGadgetEdges : List (ℕ × ℕ) :=
    (List.range m).flatMap fun j =>
      [(5 * j + 5, 5 * j + 6), (0, 5 * j + 5), (0, 5 * j + 6), (1, 5 * j + 5),
        (1, 5 * j + 6), (5 * j + 4, 5 * j + 5), (5 * j + 4, 5 * j + 6), (5 * j + 4, 0)]
  let litEdges : List (ℕ × ℕ) :=
    φ.zipIdx.flatMap fun cj =>
      cj.1.map fun lit =>
        let idx := vs.idxOf lit.1
        if lit.2 then (5 * cj.2 + 4, 5 * idx + 3) else (5 * cj.2 + 4, 5 * idx + 2)
  { graph := { vertices := verts, edges := [(0, 1)] ++ varEdges ++ clauseGadgetEdges ++ litEdges }
    w1 := (List.range m).map fun j => 5 * j + 4
    w2 := [0, 1]
    k := 1 }

/-- Polynomial-time many-one reduction from `SAT` to `ExtensionMaxMinFVS` producing valid instances
with `k = 1` and `γ(I) = 1`. -/
def satToExtensionMaxMinFVS (φ : CNF ℕ) : ExtensionMaxMinFVSInstance :=
  if φ.isEmpty then emptySatExtInstance else nonemptySatExtInstance φ

theorem satToExtensionMaxMinFVS_k (φ : CNF ℕ) : (satToExtensionMaxMinFVS φ).k = 1 := by
  unfold satToExtensionMaxMinFVS
  split_ifs <;> rfl

/-! #### Structural properties of `nonemptySatExtInstance` -/

private lemma nonemptySat_mem_verts_iff (φ : CNF ℕ) (x : ℕ) :
    x ∈ (nonemptySatExtInstance φ).graph.vertices ↔
      x = 0 ∨ x = 1 ∨
      (∃ i < (satVars φ).length, x = 5 * i + 2 ∨ x = 5 * i + 3) ∨
      (∃ j < φ.length, x = 5 * j + 4 ∨ x = 5 * j + 5 ∨ x = 5 * j + 6) := by
  simp only [nonemptySatExtInstance, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range]
  constructor
  · rintro (((h0 | h1) | hvar) | hcl)
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl hvar))
    · exact Or.inr (Or.inr (Or.inr hcl))
  · rintro (h0 | h1 | hvar | hcl)
    · exact Or.inl (Or.inl (Or.inl h0))
    · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inl (Or.inr hvar)
    · exact Or.inr hcl

private lemma nonemptySat_mem_edges_iff (φ : CNF ℕ) (a b : ℕ) :
    (a, b) ∈ (nonemptySatExtInstance φ).graph.edges ↔
      (a = 0 ∧ b = 1) ∨
      (∃ i < (satVars φ).length,
        (a = 0 ∧ b = 5 * i + 2) ∨ (a = 0 ∧ b = 5 * i + 3) ∨
        (a = 5 * i + 2 ∧ b = 5 * i + 3)) ∨
      (∃ j < φ.length,
        (a = 5 * j + 5 ∧ b = 5 * j + 6) ∨ (a = 0 ∧ b = 5 * j + 5) ∨
        (a = 0 ∧ b = 5 * j + 6) ∨ (a = 1 ∧ b = 5 * j + 5) ∨
        (a = 1 ∧ b = 5 * j + 6) ∨ (a = 5 * j + 4 ∧ b = 5 * j + 5) ∨
        (a = 5 * j + 4 ∧ b = 5 * j + 6) ∨ (a = 5 * j + 4 ∧ b = 0)) ∨
      (∃ j < φ.length, ∃ cl, φ[j]? = some cl ∧ ∃ lit ∈ cl,
        a = 5 * j + 4 ∧
        b = if lit.2 then 5 * (satVars φ).idxOf lit.1 + 3
            else 5 * (satVars φ).idxOf lit.1 + 2) := by
  simp only [nonemptySatExtInstance, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (((h01 | ⟨i, hi, h⟩) | ⟨j, hj, h⟩) | ⟨⟨cl, j⟩, hzip, lit, hlit, hpair⟩)
    · exact Or.inl h01
    · exact Or.inr (Or.inl ⟨i, hi, h⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j, hj, h⟩))
    · have hget : φ[j]? = some cl := by
        simpa using List.mem_zipIdx_iff_getElem?.mp hzip
      have hj : j < φ.length := by
        by_contra hlt
        rw [List.getElem?_eq_none (Nat.not_lt.mp hlt)] at hget
        exact nomatch hget
      have hpair' : a = 5 * j + 4 ∧
          b = if lit.2 then 5 * (satVars φ).idxOf lit.1 + 3
              else 5 * (satVars φ).idxOf lit.1 + 2 := by
        split_ifs at hpair ⊢ <;> (rw [Prod.mk.injEq] at hpair; exact ⟨hpair.1.symm, hpair.2.symm⟩)
      exact Or.inr (Or.inr (Or.inr ⟨j, hj, cl, hget, lit, hlit, hpair'⟩))
  · rintro (h01 | ⟨i, hi, h⟩ | ⟨j, hj, h⟩ | ⟨j, _, cl, hget, lit, hlit, ha, hb⟩)
    · exact Or.inl (Or.inl (Or.inl h01))
    · exact Or.inl (Or.inl (Or.inr ⟨i, hi, h⟩))
    · exact Or.inl (Or.inr ⟨j, hj, h⟩)
    · refine Or.inr ⟨(cl, j), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hget),
        lit, hlit, ?_⟩
      split_ifs at hb ⊢ <;> exact Prod.ext ha.symm hb.symm

private lemma emptySat_isValid : IsValidExtensionInstance emptySatExtInstance := by
  rw [isValidExtensionInstance_iff]
  refine ⟨by decide, by decide, by decide, ?_⟩
  rw [isMinimalFeedbackVertexSet_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.isFeedbackVertexSet_iff]
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun a => a.1.1) ?_
    intro a b c hab hac hba hca
    have ha := a.1.2
    have hb := b.1.2
    have hc := c.1.2
    have ha' : a.1.1 ≠ 0 ∧ a.1.1 ≠ 1 :=
      ⟨fun h0 => a.2 (Or.inl (by simp [emptySatExtInstance, h0])),
       fun h1 => a.2 (Or.inr (by simp [emptySatExtInstance, h1]))⟩
    have hb' : b.1.1 ≠ 0 ∧ b.1.1 ≠ 1 :=
      ⟨fun h0 => b.2 (Or.inl (by simp [emptySatExtInstance, h0])),
       fun h1 => b.2 (Or.inr (by simp [emptySatExtInstance, h1]))⟩
    have hc' : c.1.1 ≠ 0 ∧ c.1.1 ≠ 1 :=
      ⟨fun h0 => c.2 (Or.inl (by simp [emptySatExtInstance, h0])),
       fun h1 => c.2 (Or.inr (by simp [emptySatExtInstance, h1]))⟩
    have hab_ne : a.1.1 ≠ b.1.1 := hab.1
    have hac_ne : a.1.1 ≠ c.1.1 := hac.1
    simp only [emptySatExtInstance, List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
    exact Subtype.ext (Subtype.ext (by omega))
  · intro x hx hFVS
    simp only [emptySatExtInstance, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with h0 | h1
    · have h0' : x = ⟨0, by decide⟩ := Subtype.ext h0
      subst h0'
      exact not_isAcyclic_induce_of_graph_triangle (G := emptySatExtInstance.graph)
        (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
        (fun h => h.2 rfl)
        (fun h => by
          rcases h.1 with h1 | h2
          · simp [emptySatExtInstance] at h1
          · simp [emptySatExtInstance] at h2)
        (fun h => by
          rcases h.1 with h1 | h2
          · simp [emptySatExtInstance] at h1
          · simp [emptySatExtInstance] at h2)
        (by decide) (by decide) (by decide)
        (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (by decide)) hFVS
    · have h1' : x = ⟨1, by decide⟩ := Subtype.ext h1
      subst h1'
      exact not_isAcyclic_induce_of_graph_triangle (G := emptySatExtInstance.graph)
        (a := 1) (b := 2) (c := 3) (by decide) (by decide) (by decide)
        (fun h => h.2 rfl)
        (fun h => by
          rcases h.1 with h1 | h2
          · simp [emptySatExtInstance] at h1
          · simp [emptySatExtInstance] at h2)
        (fun h => by
          rcases h.1 with h1 | h2
          · simp [emptySatExtInstance] at h1
          · simp [emptySatExtInstance] at h2)
        (by decide) (by decide) (by decide)
        (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (by decide)) hFVS

private lemma emptySat_mem : emptySatExtInstance ∈ ExtensionMaxMinFVS := by
  rw [mem_ExtensionMaxMinFVS_iff]
  refine ⟨emptySat_isValid, ?_⟩
  let S : Finset {v // v ∈ emptySatExtInstance.graph.vertices} :=
    {⟨0, by decide⟩, ⟨2, by decide⟩}
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · rw [isMinimalFeedbackVertexSet_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.isFeedbackVertexSet_iff]
      refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun a => a.1.1) ?_
      intro a b c hab hac hba hca
      have ha := a.1.2; have ha' := a.2
      have hb := b.1.2; have hb' := b.2
      have hc := c.1.2; have hc' := c.2
      have hab_ne : a.1.1 ≠ b.1.1 := hab.1
      have hac_ne : a.1.1 ≠ c.1.1 := hac.1
      simp only [emptySatExtInstance, List.mem_cons, List.not_mem_nil, or_false] at ha hb hc
      simp only [Set.mem_compl_iff, Finset.mem_coe, S, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff, not_or] at ha' hb' hc'
      exact Subtype.ext (Subtype.ext (by omega))
    · intro x hx hFVS
      have hx' : x = ⟨0, by decide⟩ ∨ x = ⟨2, by decide⟩ := by simpa [S] using hx
      rcases hx' with rfl | rfl
      · exact not_isAcyclic_induce_of_graph_triangle (G := emptySatExtInstance.graph)
          (a := 0) (b := 1) (c := 3) (by decide) (by decide) (by decide)
          (by simp [S, Subtype.ext_iff]) (by simp [S, Subtype.ext_iff])
          (by simp [S, Subtype.ext_iff]) (by decide) (by decide) (by decide)
          (Or.inl (by decide)) (Or.inl (by decide)) (Or.inr (by decide)) hFVS
      · exact not_isAcyclic_induce_of_graph_triangle (G := emptySatExtInstance.graph)
          (a := 2) (b := 1) (c := 3) (by decide) (by decide) (by decide)
          (by simp [S, Subtype.ext_iff]) (by simp [S, Subtype.ext_iff])
          (by simp [S, Subtype.ext_iff]) (by decide) (by decide) (by decide)
          (Or.inr (by decide)) (Or.inl (by decide)) (Or.inr (by decide)) hFVS
  · intro v hv
    have hv0 : v.1 = 0 := by simpa [emptySatExtInstance] using hv
    exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hv0))
  · intro v hv hmem
    have hv1 : v.1 = 1 := by simpa [emptySatExtInstance] using hv
    have : v.1 = 0 ∨ v.1 = 2 := by simpa [S, Subtype.ext_iff] using hmem
    omega
  · have hmem2 : (⟨2, by decide⟩ : {v // v ∈ emptySatExtInstance.graph.vertices}) ∈
        S.filter fun v => v.1 ∉ emptySatExtInstance.w1 :=
      Finset.mem_filter.mpr ⟨by simp [S], by simp [emptySatExtInstance]⟩
    exact Finset.one_le_card.mpr ⟨_, hmem2⟩

/-- Every instance produced by `satToExtensionMaxMinFVS` is valid. -/
theorem isValid_satToExtensionMaxMinFVS (φ : CNF ℕ) :
    IsValidExtensionInstance (satToExtensionMaxMinFVS φ) := by
  unfold satToExtensionMaxMinFVS
  split_ifs with hemp
  · exact emptySat_isValid
  · have hm : 0 < φ.length := List.length_pos_of_ne_nil (by simpa [List.isEmpty_iff] using hemp)
    have hn : 0 < (satVars φ).length := List.length_pos_of_ne_nil (satVars_ne_nil φ)
    let I := nonemptySatExtInstance φ
    have h0 : 0 ∈ I.graph.vertices := (nonemptySat_mem_verts_iff φ 0).mpr (Or.inl rfl)
    have h1 : 1 ∈ I.graph.vertices := (nonemptySat_mem_verts_iff φ 1).mpr (Or.inr (Or.inl rfl))
    rw [isValidExtensionInstance_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      exact (nonemptySat_mem_verts_iff φ _).mpr
        (Or.inr (Or.inr (Or.inr ⟨j, List.mem_range.mp hj, Or.inl rfl⟩)))
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact h0
      · rw [List.mem_singleton.mp hv']; exact h1
    · intro v hv1 hv2
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hv1
      simp only [nonemptySatExtInstance, List.mem_cons, List.not_mem_nil, or_false] at hv2
      omega
    · rw [isMinimalFeedbackVertexSet_iff]
      refine ⟨?_, ?_⟩
      · -- `G - (W₁ ∪ W₂)` is a disjoint union of matching edges `(tᵢ, fᵢ)` and `(uⱼ, vⱼ)`.
        rw [SimpleGraph.isFeedbackVertexSet_iff]
        refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun a => a.1.1) ?_
        intro a b c hab hac hba hca
        have haW : a.1.1 ∉ I.w1 ∧ a.1.1 ∉ I.w2 := by
          simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] using a.2
        have hbW : b.1.1 ∉ I.w1 ∧ b.1.1 ∉ I.w2 := by
          simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] using b.2
        have hcW : c.1.1 ∉ I.w1 ∧ c.1.1 ∉ I.w2 := by
          simpa only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_or] using c.2
        have hedge_only : ∀ {p q : {x // x ∈ I.graph.vertices}},
            p.1 ∉ I.w1 → p.1 ∉ I.w2 → q.1 ∉ I.w1 → q.1 ∉ I.w2 →
            I.graph.induced.Adj p q → q.1 ≤ p.1 →
            p.1 = q.1 + 1 := by
          intro p q hp1 hp2 hq1 hq2 hpq hle
          rw [graph_induced_adj_iff] at hpq
          have hpq_ne : p.1 ≠ q.1 := hpq.1
          have hp0 : p.1 ≠ 0 := fun h => hp2 (by simp [I, nonemptySatExtInstance, h])
          have hp1' : p.1 ≠ 1 := fun h => hp2 (by simp [I, nonemptySatExtInstance, h])
          have hq0 : q.1 ≠ 0 := fun h => hq2 (by simp [I, nonemptySatExtInstance, h])
          have hq1' : q.1 ≠ 1 := fun h => hq2 (by simp [I, nonemptySatExtInstance, h])
          have hp_not_c : ∀ j < φ.length, p.1 ≠ 5 * j + 4 := fun j hj heq =>
            hp1 (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, heq.symm⟩)
          have hq_not_c : ∀ j < φ.length, q.1 ≠ 5 * j + 4 := fun j hj heq =>
            hq1 (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, heq.symm⟩)
          rcases hpq.2 with h | h <;> rw [nonemptySat_mem_edges_iff] at h
          · rcases h with ⟨h1, _⟩ | ⟨i, _, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩⟩ |
              ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
                ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨j, hj, _, _, _, _, h1, _⟩ <;>
              first | exact (hp0 h1).elim | exact (hp1' h1).elim |
                exact (hp_not_c j hj h1).elim | omega
          · rcases h with ⟨h1, _⟩ | ⟨i, _, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩⟩ |
              ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
                ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩ | ⟨j, hj, _, _, _, _, h1, _⟩ <;>
              first | exact (hq0 h1).elim | exact (hq1' h1).elim |
                exact (hq_not_c j hj h1).elim | omega
        have hab' := hedge_only haW.1 haW.2 hbW.1 hbW.2 hab hba
        have hac' := hedge_only haW.1 haW.2 hcW.1 hcW.2 hac hca
        exact Subtype.ext (Subtype.ext (by omega))
      · intro w hw hFVS
        have hnot_in_W : ∀ {x : ℕ} (hx : x ∈ I.graph.vertices),
            (∀ j, x ≠ 5 * j + 4) → x ≠ 0 → x ≠ 1 →
            (⟨x, hx⟩ : {u // u ∈ I.graph.vertices}) ∈
              ({v | v.1 ∈ I.w1 ∨ v.1 ∈ I.w2} \ {w})ᶜ := by
          intro x hx hnc h0' h1' hmem
          rcases hmem.1 with h1 | h2
          · obtain ⟨j', _, heq⟩ := List.mem_map.mp h1
            exact hnc j' heq.symm
          · simp only [I, nonemptySatExtInstance, List.mem_cons, List.not_mem_nil, or_false] at h2
            rcases h2 with h | h
            · exact h0' h
            · exact h1' h
        rcases hw with hw1 | hw2
        · obtain ⟨j, hj, hwc⟩ := List.mem_map.mp hw1
          have hj' : j < φ.length := List.mem_range.mp hj
          have hu_mem : 5 * j + 5 ∈ I.graph.vertices :=
            (nonemptySat_mem_verts_iff φ _).mpr
              (Or.inr (Or.inr (Or.inr ⟨j, hj', Or.inr (Or.inl rfl)⟩)))
          have hv_mem : 5 * j + 6 ∈ I.graph.vertices :=
            (nonemptySat_mem_verts_iff φ _).mpr
              (Or.inr (Or.inr (Or.inr ⟨j, hj', Or.inr (Or.inr rfl)⟩)))
          have hu_out := hnot_in_W hu_mem (fun _ => by omega) (by omega) (by omega)
          have hv_out := hnot_in_W hv_mem (fun _ => by omega) (by omega) (by omega)
          have hw_out : (⟨w.1, w.2⟩ : {x // x ∈ I.graph.vertices}) ∈
              ({v | v.1 ∈ I.w1 ∨ v.1 ∈ I.w2} \ {w})ᶜ := by simp
          exact not_isAcyclic_induce_of_graph_triangle (G := I.graph)
            w.2 hu_mem hv_mem hw_out hu_out hv_out (by omega) (by omega) (by omega)
            (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr
              (Or.inr (Or.inr (Or.inl ⟨j, hj', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inl ⟨hwc.symm, rfl⟩)))))⟩)))))
            (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr
              (Or.inr (Or.inr (Or.inl ⟨j, hj', Or.inl ⟨rfl, rfl⟩⟩)))))
            (Or.inr ((nonemptySat_mem_edges_iff φ _ _).mpr
              (Or.inr (Or.inr (Or.inl ⟨j, hj', Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                (Or.inr (Or.inl ⟨hwc.symm, rfl⟩))))))⟩))))) hFVS
        · simp only [nonemptySatExtInstance, List.mem_cons, List.not_mem_nil, or_false] at hw2
          rcases hw2 with hw0 | hw1'
          · have ht_mem : 2 ∈ I.graph.vertices :=
              (nonemptySat_mem_verts_iff φ 2).mpr (Or.inr (Or.inr (Or.inl ⟨0, hn, Or.inl rfl⟩)))
            have hf_mem : 3 ∈ I.graph.vertices :=
              (nonemptySat_mem_verts_iff φ 3).mpr (Or.inr (Or.inr (Or.inl ⟨0, hn, Or.inr rfl⟩)))
            have ht_out := hnot_in_W ht_mem (fun _ => by omega) (by omega) (by omega)
            have hf_out := hnot_in_W hf_mem (fun _ => by omega) (by omega) (by omega)
            exact not_isAcyclic_induce_of_graph_triangle (G := I.graph)
              w.2 ht_mem hf_mem (by simp) ht_out hf_out (by omega) (by omega) (by omega)
              (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr
                (Or.inr (Or.inl ⟨0, hn, Or.inl ⟨hw0, rfl⟩⟩))))
              (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr
                (Or.inr (Or.inl ⟨0, hn, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))))
              (Or.inr ((nonemptySat_mem_edges_iff φ _ _).mpr
                (Or.inr (Or.inl ⟨0, hn, Or.inr (Or.inl ⟨hw0, rfl⟩)⟩)))) hFVS
          · have hu_mem : 5 ∈ I.graph.vertices :=
              (nonemptySat_mem_verts_iff φ 5).mpr
                (Or.inr (Or.inr (Or.inr ⟨0, hm, Or.inr (Or.inl rfl)⟩)))
            have hv_mem : 6 ∈ I.graph.vertices :=
              (nonemptySat_mem_verts_iff φ 6).mpr
                (Or.inr (Or.inr (Or.inr ⟨0, hm, Or.inr (Or.inr rfl)⟩)))
            have hu_out := hnot_in_W hu_mem (fun _ => by omega) (by omega) (by omega)
            have hv_out := hnot_in_W hv_mem (fun _ => by omega) (by omega) (by omega)
            exact not_isAcyclic_induce_of_graph_triangle (G := I.graph)
              w.2 hu_mem hv_mem (by simp) hu_out hv_out (by omega) (by omega) (by omega)
              (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr
                (Or.inr (Or.inr (Or.inl ⟨0, hm, Or.inr (Or.inr (Or.inr (Or.inl ⟨hw1', rfl⟩)))⟩)))))
              (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr
                (Or.inr (Or.inr (Or.inl ⟨0, hm, Or.inl ⟨rfl, rfl⟩⟩)))))
              (Or.inr ((nonemptySat_mem_edges_iff φ _ _).mpr
                (Or.inr (Or.inr (Or.inl ⟨0, hm, Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl ⟨hw1', rfl⟩))))⟩))))) hFVS

/-- Every instance produced by `satToExtensionMaxMinFVS` has `γ(I) = 1` (single connected component
of `G[W₂]`). -/
theorem extensionGamma_satToExtensionMaxMinFVS (φ : CNF ℕ) :
    extensionGamma (satToExtensionMaxMinFVS φ) = 1 := by
  by_cases hemp : φ.isEmpty
  · have heq : satToExtensionMaxMinFVS φ = emptySatExtInstance := by
      simp [satToExtensionMaxMinFVS, hemp]
    rw [heq, extensionGamma_eq_card_connectedComponent]
    let G0 := emptySatExtInstance.graph.induced.induce
      {v : {u // u ∈ emptySatExtInstance.graph.vertices} | v.1 ∈ emptySatExtInstance.w2}
    let c0 : G0.ConnectedComponent := G0.connectedComponentMk ⟨⟨1, by decide⟩, by decide⟩
    have huniq : ∀ c : G0.ConnectedComponent, c = c0 := by
      intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ x =>
        have hx : x.1.1 = 1 := List.mem_singleton.mp x.2
        have : x = ⟨⟨1, by decide⟩, by decide⟩ := Subtype.ext (Subtype.ext hx)
        rw [this]
    have : Unique G0.ConnectedComponent := ⟨⟨c0⟩, huniq⟩
    exact Nat.card_unique
  · have heq : satToExtensionMaxMinFVS φ = nonemptySatExtInstance φ := by
      simp [satToExtensionMaxMinFVS, hemp]
    rw [heq, extensionGamma_eq_card_connectedComponent]
    let I := nonemptySatExtInstance φ
    have h0 : 0 ∈ I.graph.vertices := (nonemptySat_mem_verts_iff φ 0).mpr (Or.inl rfl)
    have h1 : 1 ∈ I.graph.vertices := (nonemptySat_mem_verts_iff φ 1).mpr (Or.inr (Or.inl rfl))
    let G0 := I.graph.induced.induce {v : {u // u ∈ I.graph.vertices} | v.1 ∈ I.w2}
    let v0 : {v : {u // u ∈ I.graph.vertices} // v.1 ∈ I.w2} :=
      ⟨⟨0, h0⟩, by simp [I, nonemptySatExtInstance]⟩
    let v1 : {v : {u // u ∈ I.graph.vertices} // v.1 ∈ I.w2} :=
      ⟨⟨1, h1⟩, by simp [I, nonemptySatExtInstance]⟩
    have hadj01 : G0.Adj v0 v1 :=
      ⟨by simp [v0, v1], Or.inl ((nonemptySat_mem_edges_iff φ 0 1).mpr (Or.inl ⟨rfl, rfl⟩))⟩
    let c0 : G0.ConnectedComponent := G0.connectedComponentMk v0
    have huniq : ∀ c : G0.ConnectedComponent, c = c0 := by
      intro c
      induction c using SimpleGraph.ConnectedComponent.ind with
      | _ x =>
        have hx : x.1.1 = 0 ∨ x.1.1 = 1 := by
          have h : x.1.1 ∈ I.w2 := x.2
          simpa [I, nonemptySatExtInstance] using h
        rcases hx with h | h
        · have : x = v0 := Subtype.ext (Subtype.ext h); rw [this]
        · have : x = v1 := Subtype.ext (Subtype.ext h)
          rw [this]
          exact SimpleGraph.ConnectedComponent.eq.mpr hadj01.symm.reachable
    have : Unique G0.ConnectedComponent := ⟨⟨c0⟩, huniq⟩
    exact Nat.card_unique

/-- Correctness of the reduction: `satToExtensionMaxMinFVS φ ∈ ExtensionMaxMinFVS ↔ φ ∈ SAT`. -/
theorem satToExtensionMaxMinFVS_mem_iff (φ : CNF ℕ) :
    satToExtensionMaxMinFVS φ ∈ ExtensionMaxMinFVS ↔ φ ∈ SAT := by
  unfold satToExtensionMaxMinFVS
  split_ifs with hemp
  · have hφ : φ = [] := List.isEmpty_iff.mp hemp
    subst hφ
    exact ⟨fun _ => ⟨fun _ => false, rfl⟩, fun _ => emptySat_mem⟩
  · have hm : 0 < φ.length := List.length_pos_of_ne_nil (by simpa [List.isEmpty_iff] using hemp)
    let I := nonemptySatExtInstance φ
    have hvalid : IsValidExtensionInstance I := by
      have h := isValid_satToExtensionMaxMinFVS φ
      simpa [satToExtensionMaxMinFVS, hemp, I] using h
    have h0 : 0 ∈ I.graph.vertices := (nonemptySat_mem_verts_iff φ 0).mpr (Or.inl rfl)
    have h1 : 1 ∈ I.graph.vertices := (nonemptySat_mem_verts_iff φ 1).mpr (Or.inr (Or.inl rfl))
    rw [mem_ExtensionMaxMinFVS_iff, mem_SAT]
    constructor
    · rintro ⟨_, S, hS, hW1, hW2, _⟩
      have hS_fvs := (isMinimalFeedbackVertexSet_iff.mp hS).1
      have h0notS : (⟨0, h0⟩ : {v // v ∈ I.graph.vertices}) ∉ S :=
        hW2 ⟨0, h0⟩ (by simp [nonemptySatExtInstance])
      have h1notS : (⟨1, h1⟩ : {v // v ∈ I.graph.vertices}) ∉ S :=
        hW2 ⟨1, h1⟩ (by simp [nonemptySatExtInstance])
      have hu_in_S : ∀ j (hj : j < φ.length),
          (⟨5 * j + 5, (nonemptySat_mem_verts_iff φ _).mpr
            (Or.inr (Or.inr (Or.inr ⟨j, hj, Or.inr (Or.inl rfl)⟩)))⟩ :
            {v // v ∈ I.graph.vertices}) ∈ S := by
        intro j hj
        by_contra hnot
        exact not_isAcyclic_induce_of_graph_triangle (G := I.graph)
          h0 h1 _ h0notS h1notS hnot (by omega) (by omega) (by omega)
          (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr (Or.inl ⟨rfl, rfl⟩)))
          (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr
            (Or.inr (Or.inr (Or.inl ⟨j, hj, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩)))))
          (Or.inr ((nonemptySat_mem_edges_iff φ _ _).mpr
            (Or.inr (Or.inr (Or.inl ⟨j, hj, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))))) hS_fvs
      have hv_in_S : ∀ j (hj : j < φ.length),
          (⟨5 * j + 6, (nonemptySat_mem_verts_iff φ _).mpr
            (Or.inr (Or.inr (Or.inr ⟨j, hj, Or.inr (Or.inr rfl)⟩)))⟩ :
            {v // v ∈ I.graph.vertices}) ∈ S := by
        intro j hj
        by_contra hnot
        exact not_isAcyclic_induce_of_graph_triangle (G := I.graph)
          h0 h1 _ h0notS h1notS hnot (by omega) (by omega) (by omega)
          (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr (Or.inl ⟨rfl, rfl⟩)))
          (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr
            (Or.inr (Or.inr (Or.inl ⟨j, hj, Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨rfl, rfl⟩))))⟩)))))
          (Or.inr ((nonemptySat_mem_edges_iff φ _ _).mpr
            (Or.inr (Or.inr (Or.inl ⟨j, hj, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩))))) hS_fvs
      have htf_or : ∀ i (hi : i < (satVars φ).length),
          (⟨5 * i + 2, (nonemptySat_mem_verts_iff φ _).mpr
            (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inl rfl⟩)))⟩ :
            {v // v ∈ I.graph.vertices}) ∈ S ∨
          (⟨5 * i + 3, (nonemptySat_mem_verts_iff φ _).mpr
            (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inr rfl⟩)))⟩ :
            {v // v ∈ I.graph.vertices}) ∈ S := by
        intro i hi
        by_contra h
        push Not at h
        exact not_isAcyclic_induce_of_graph_triangle (G := I.graph)
          h0 _ _ h0notS h.1 h.2 (by omega) (by omega) (by omega)
          (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr
            (Or.inr (Or.inl ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩))))
          (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr
            (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩))))
          (Or.inr ((nonemptySat_mem_edges_iff φ _ _).mpr
            (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩)))) hS_fvs
      let σ : ℕ → Bool := fun x =>
        if hx : (satVars φ).idxOf x < (satVars φ).length then
          decide ((⟨5 * (satVars φ).idxOf x + 2, (nonemptySat_mem_verts_iff φ _).mpr
            (Or.inr (Or.inr (Or.inl ⟨(satVars φ).idxOf x, hx, Or.inl rfl⟩)))⟩ :
            {v // v ∈ I.graph.vertices}) ∈ S)
        else false
      refine ⟨σ, ?_⟩
      rw [CNF.eval, List.all_eq_true]
      intro cl hcl
      obtain ⟨j, hj, hcl_eq⟩ := List.mem_iff_getElem.mp hcl
      have hcS : (⟨5 * j + 4, (nonemptySat_mem_verts_iff φ _).mpr
          (Or.inr (Or.inr (Or.inr ⟨j, hj, Or.inl rfl⟩)))⟩ :
          {v // v ∈ I.graph.vertices}) ∈ S :=
        hW1 _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
      have hex_nbr : ∃ w : {v // v ∈ I.graph.vertices}, w ∉ S ∧ w.1 ≠ 0 ∧
          I.graph.induced.Adj ⟨5 * j + 4, (nonemptySat_mem_verts_iff φ _).mpr
            (Or.inr (Or.inr (Or.inr ⟨j, hj, Or.inl rfl⟩)))⟩ w := by
        by_contra hnone
        push Not at hnone
        rw [isMinimalFeedbackVertexSet_iff] at hS
        let cj : {v // v ∈ I.graph.vertices} := ⟨5 * j + 4, (nonemptySat_mem_verts_iff φ _).mpr
          (Or.inr (Or.inr (Or.inr ⟨j, hj, Or.inl rfl⟩)))⟩
        refine hS.2 cj hcS ?_
        rw [SimpleGraph.isFeedbackVertexSet_iff]
        have hcompl : ((S : Set {v // v ∈ I.graph.vertices}) \ {cj})ᶜ =
            insert cj (S : Set {v // v ∈ I.graph.vertices})ᶜ := by
          ext w; simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff,
            Set.mem_insert_iff]; tauto
        rw [hcompl]
        refine isAcyclic_induce_insert_of_deg_le_one hS.1 (fun h => h hcS)
          fun a ha b hb hca hcb => ?_
        have ha0 : a.1 = 0 := by by_contra hne; exact hnone a ha hne hca
        have hb0 : b.1 = 0 := by by_contra hne; exact hnone b hb hne hcb
        exact Subtype.ext (ha0.trans hb0.symm)
      obtain ⟨w, hwS, hw0, hcw⟩ := hex_nbr
      rw [graph_induced_adj_iff] at hcw
      dsimp only at hcw
      have hlit_exists : ∃ lit ∈ cl,
          w.1 = if lit.2 then 5 * (satVars φ).idxOf lit.1 + 3
                else 5 * (satVars φ).idxOf lit.1 + 2 := by
        rcases hcw.2 with h | h <;> rw [nonemptySat_mem_edges_iff] at h
        · rcases h with ⟨h1, _⟩ | ⟨i, _, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩⟩ |
            ⟨j', hj', ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ |
              ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨j', hj', cl', hget, lit, hlit, h1, h2⟩ <;>
            try omega
          · have : j' = j := by omega
            subst this
            exact (hwS ((show w = ⟨5 * j' + 5, _⟩ from Subtype.ext h2) ▸ hu_in_S j' hj')).elim
          · have : j' = j := by omega
            subst this
            exact (hwS ((show w = ⟨5 * j' + 6, _⟩ from Subtype.ext h2) ▸ hv_in_S j' hj')).elim
          · have : j' = j := by omega
            subst this
            have hcl' : cl' = cl := by
              rw [List.getElem?_eq_getElem hj'] at hget
              exact (Option.some.inj hget).symm.trans hcl_eq
            exact ⟨lit, hcl' ▸ hlit, h2⟩
        · rcases h with ⟨_, h2⟩ | ⟨i, _, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩⟩ |
            ⟨j', _, ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ |
              ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩⟩ | ⟨j', _, _, _, lit, _, _, h2⟩ <;>
            first | omega | (split_ifs at h2 <;> omega)
      obtain ⟨lit, hlit, hw_eq⟩ := hlit_exists
      rw [Clause.eval, List.any_eq_true]
      refine ⟨lit, hlit, ?_⟩
      have hvar_mem : lit.1 ∈ satVars φ :=
        mem_satVars_of_mem_vars (CNF.mem_vars.mpr ⟨cl, hcl, lit.2, hlit⟩)
      have hidx_lt : (satVars φ).idxOf lit.1 < (satVars φ).length :=
        List.idxOf_lt_length_iff.mpr hvar_mem
      simp only [Literal.eval, σ, hidx_lt, ↓reduceDIte, beq_iff_eq]
      cases hpol : lit.2
      · simp only [hpol, Bool.false_eq_true, ↓reduceIte] at hw_eq
        simp only [decide_eq_false_iff_not]
        intro htS
        exact hwS ((show w = ⟨5 * (satVars φ).idxOf lit.1 + 2, _⟩ from Subtype.ext hw_eq) ▸ htS)
      · simp only [hpol, ↓reduceIte] at hw_eq
        simp only [decide_eq_true_eq]
        rcases htf_or ((satVars φ).idxOf lit.1) hidx_lt with htS | hfS
        · exact htS
        · exact (hwS ((show w = ⟨5 * (satVars φ).idxOf lit.1 + 3, _⟩ from Subtype.ext hw_eq) ▸
            hfS)).elim
    · rintro ⟨σ, hσ⟩
      refine ⟨hvalid, ?_⟩
      let inS : ℕ → Bool := fun x =>
        if x = 0 || x = 1 then false
        else if x % 5 = 4 || x % 5 = 0 || x % 5 = 1 then true
        else if x % 5 = 2 then σ ((satVars φ).getD (x / 5) 0)
        else !σ ((satVars φ).getD (x / 5) 0)
      let S : Finset {v // v ∈ I.graph.vertices} :=
        Finset.univ.filter fun v => inS v.1 = true
      have hmemS : ∀ v : {u // u ∈ I.graph.vertices}, v ∈ S ↔ inS v.1 = true := by
        intro v; simp [S]
      have h0not : (⟨0, h0⟩ : {v // v ∈ I.graph.vertices}) ∉ S := by simp [S, inS]
      have h1not : (⟨1, h1⟩ : {v // v ∈ I.graph.vertices}) ∉ S := by simp [S, inS]
      have hnotS_star : ∀ a b : {v // v ∈ I.graph.vertices}, a ∉ S → b ∉ S →
          I.graph.induced.Adj a b → a.1 = 0 ∨ b.1 = 0 := by
        intro a b ha hb hab
        have hnot_cuv : ∀ x : {v // v ∈ I.graph.vertices}, x ∉ S →
            x.1 = 0 ∨ x.1 = 1 ∨
            (∃ i < (satVars φ).length,
              (x.1 = 5 * i + 2 ∧ σ ((satVars φ).getD i 0) = false) ∨
              (x.1 = 5 * i + 3 ∧ σ ((satVars φ).getD i 0) = true)) := by
          intro x hx
          have hxv := (nonemptySat_mem_verts_iff φ x.1).mp x.2
          have hxi : inS x.1 = false := by
            cases h : inS x.1
            · rfl
            · exact (hx ((hmemS x).mpr h)).elim
          rcases hxv with h | h | ⟨i, hi, h | h⟩ | ⟨j, _, h | h | h⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · refine Or.inr (Or.inr ⟨i, hi, Or.inl ⟨h, ?_⟩⟩)
            have hmod : (5 * i + 2) % 5 = 2 := by omega
            have hdiv : (5 * i + 2) / 5 = i := by omega
            have : inS (5 * i + 2) = σ ((satVars φ).getD i 0) := by
              unfold inS; simp [hmod, hdiv]
            rw [h, this] at hxi; exact hxi
          · refine Or.inr (Or.inr ⟨i, hi, Or.inr ⟨h, ?_⟩⟩)
            have hmod : (5 * i + 3) % 5 = 3 := by omega
            have hdiv : (5 * i + 3) / 5 = i := by omega
            have : inS (5 * i + 3) = !σ ((satVars φ).getD i 0) := by
              unfold inS; simp [hmod, hdiv]
            rw [h, this, Bool.not_eq_false'] at hxi; exact hxi
          · have hmod : (5 * j + 4) % 5 = 4 := by omega
            have : inS (5 * j + 4) = true := by unfold inS; simp [hmod]
            rw [h, this] at hxi; exact nomatch hxi
          · have hmod : (5 * j + 5) % 5 = 0 := by omega
            have : inS (5 * j + 5) = true := by unfold inS; simp [hmod]
            rw [h, this] at hxi; exact nomatch hxi
          · have hmod : (5 * j + 6) % 5 = 1 := by omega
            have : inS (5 * j + 6) = true := by unfold inS; simp [hmod]
            rw [h, this] at hxi; exact nomatch hxi
        have ha' := hnot_cuv a ha
        have hb' := hnot_cuv b hb
        rw [graph_induced_adj_iff] at hab
        rcases hab.2 with h | h <;> rw [nonemptySat_mem_edges_iff] at h
        · rcases h with ⟨h1, _⟩ | ⟨i, _, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩⟩ |
            ⟨j, _, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
              ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨j, _, _, _, _, _, h1, _⟩
          · exact Or.inl h1
          · exact Or.inl h1
          · exact Or.inl h1
          · rcases ha' with h | h | ⟨i1, _, ⟨h, hσ1⟩ | ⟨h, _⟩⟩ <;> try omega
            rcases hb' with h' | h' | ⟨i2, _, ⟨h', _⟩ | ⟨h', hσ2⟩⟩ <;> try omega
            have : i1 = i2 := by omega
            subst this; rw [hσ1] at hσ2; exact nomatch hσ2
          · rcases ha' with h | h | ⟨i1, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
          · exact Or.inl h1
          · exact Or.inl h1
          · rcases hb' with h | h | ⟨i1, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
          · rcases hb' with h | h | ⟨i1, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
          · rcases ha' with h | h | ⟨i1, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
          · rcases ha' with h | h | ⟨i1, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
          · exact Or.inr h2
          · rcases ha' with h | h | ⟨i1, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
        · rcases h with ⟨h1, _⟩ | ⟨i, _, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩⟩ |
            ⟨j, _, ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ |
              ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩⟩ | ⟨j, _, _, _, _, _, h1, _⟩
          · exact Or.inr h1
          · exact Or.inr h1
          · exact Or.inr h1
          · rcases hb' with h | h | ⟨i1, _, ⟨h, hσ1⟩ | ⟨h, _⟩⟩ <;> try omega
            rcases ha' with h' | h' | ⟨i2, _, ⟨h', _⟩ | ⟨h', hσ2⟩⟩ <;> try omega
            have : i1 = i2 := by omega
            subst this; rw [hσ1] at hσ2; exact nomatch hσ2
          · rcases hb' with h | h | ⟨i1, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
          · exact Or.inr h1
          · exact Or.inr h1
          · rcases ha' with h | h | ⟨i1, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
          · rcases ha' with h | h | ⟨i1, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
          · rcases hb' with h | h | ⟨i1, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
          · rcases hb' with h | h | ⟨i1, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
          · exact Or.inl h2
          · rcases hb' with h | h | ⟨i1, _, ⟨h, _⟩ | ⟨h, _⟩⟩ <;> omega
      refine ⟨S, ?_, ?_, ?_, ?_⟩
      · rw [isMinimalFeedbackVertexSet_iff]
        refine ⟨?_, ?_⟩
        · rw [SimpleGraph.isFeedbackVertexSet_iff]
          refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun a => a.1.1) ?_
          intro a b c hab hac hba hca
          have hab_ne : a.1.1 ≠ b.1.1 := hab.1
          have hac_ne : a.1.1 ≠ c.1.1 := hac.1
          have h1 := hnotS_star a.1 b.1 a.2 b.2 hab
          have h2 := hnotS_star a.1 c.1 a.2 c.2 hac
          rcases h1 with ha0 | hb0
          · omega
          · rcases h2 with ha0 | hc0
            · omega
            · exact Subtype.ext (Subtype.ext (hb0.trans hc0.symm))
        · intro w hw hFVS
          have hwv := (nonemptySat_mem_verts_iff φ w.1).mp w.2
          have hwin : inS w.1 = true := (hmemS w).mp hw
          rcases hwv with h | h | ⟨i, hi, h | h⟩ | ⟨j, hj, h | h | h⟩
          · rw [h] at hwin; simp [inS] at hwin
          · rw [h] at hwin; simp [inS] at hwin
          · have hmod : (5 * i + 2) % 5 = 2 := by omega
            have hdiv : (5 * i + 2) / 5 = i := by omega
            have hσi : σ ((satVars φ).getD i 0) = true := by
              rw [h] at hwin; unfold inS at hwin; simpa [hmod, hdiv] using hwin
            have hf_mem : 5 * i + 3 ∈ I.graph.vertices :=
              (nonemptySat_mem_verts_iff φ _).mpr (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inr rfl⟩)))
            have hf_notS : (⟨5 * i + 3, hf_mem⟩ : {v // v ∈ I.graph.vertices}) ∉ S := by
              rw [hmemS]; dsimp only; unfold inS
              have hm3 : (5 * i + 3) % 5 = 3 := by omega
              have hd3 : (5 * i + 3) / 5 = i := by omega
              have hne0 : 5 * i + 3 ≠ 0 := by omega
              have hne1 : 5 * i + 3 ≠ 1 := by omega
              simp only [hne0, hne1, hm3, hd3, hσi]
              decide
            exact not_isAcyclic_induce_of_graph_triangle (G := I.graph)
              w.2 h0 hf_mem (by simp) (fun h' => h0not h'.1) (fun h' => hf_notS h'.1)
              (by omega) (by omega) (by omega)
              (Or.inr ((nonemptySat_mem_edges_iff φ _ _).mpr
                (Or.inr (Or.inl ⟨i, hi, Or.inl ⟨rfl, h⟩⟩))))
              (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr
                (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))))
              (Or.inr ((nonemptySat_mem_edges_iff φ _ _).mpr
                (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inr ⟨h, rfl⟩)⟩)))) hFVS
          · have hmod : (5 * i + 3) % 5 = 3 := by omega
            have hdiv : (5 * i + 3) / 5 = i := by omega
            have hσi : σ ((satVars φ).getD i 0) = false := by
              rw [h] at hwin; unfold inS at hwin; simpa [hmod, hdiv] using hwin
            have ht_mem : 5 * i + 2 ∈ I.graph.vertices :=
              (nonemptySat_mem_verts_iff φ _).mpr (Or.inr (Or.inr (Or.inl ⟨i, hi, Or.inl rfl⟩)))
            have ht_notS : (⟨5 * i + 2, ht_mem⟩ : {v // v ∈ I.graph.vertices}) ∉ S := by
              rw [hmemS]; dsimp only; unfold inS
              have hm2 : (5 * i + 2) % 5 = 2 := by omega
              have hd2 : (5 * i + 2) / 5 = i := by omega
              have hne0 : 5 * i + 2 ≠ 0 := by omega
              have hne1 : 5 * i + 2 ≠ 1 := by omega
              simp only [hne0, hne1, hm2, hd2, hσi]
              decide
            exact not_isAcyclic_induce_of_graph_triangle (G := I.graph)
              w.2 h0 ht_mem (by simp) (fun h' => h0not h'.1) (fun h' => ht_notS h'.1)
              (by omega) (by omega) (by omega)
              (Or.inr ((nonemptySat_mem_edges_iff φ _ _).mpr
                (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inl ⟨rfl, h⟩)⟩))))
              (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr
                (Or.inr (Or.inl ⟨i, hi, Or.inl ⟨rfl, rfl⟩⟩))))
              (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr
                (Or.inr (Or.inl ⟨i, hi, Or.inr (Or.inr ⟨rfl, h⟩)⟩)))) hFVS
          · have hcl_eval : Clause.eval σ φ[j] = true :=
              (List.all_eq_true.mp hσ) φ[j] (List.getElem_mem hj)
            obtain ⟨lit, hlit, hlit_eval⟩ := List.any_eq_true.mp hcl_eval
            have hvar_mem : lit.1 ∈ satVars φ :=
              mem_satVars_of_mem_vars
                (CNF.mem_vars.mpr ⟨φ[j], List.getElem_mem hj, lit.2, hlit⟩)
            let idx := (satVars φ).idxOf lit.1
            have hidx_lt : idx < (satVars φ).length := List.idxOf_lt_length_iff.mpr hvar_mem
            have hget_idx : (satVars φ).getD idx 0 = lit.1 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt, Option.getD_some,
                List.getElem_idxOf]
            have hσ_lit : σ lit.1 = lit.2 := by simpa [Literal.eval] using hlit_eval
            let target : ℕ := if lit.2 then 5 * idx + 3 else 5 * idx + 2
            have htarget_mem : target ∈ I.graph.vertices := by
              dsimp only [target]
              split_ifs
              · exact (nonemptySat_mem_verts_iff φ _).mpr
                  (Or.inr (Or.inr (Or.inl ⟨idx, hidx_lt, Or.inr rfl⟩)))
              · exact (nonemptySat_mem_verts_iff φ _).mpr
                  (Or.inr (Or.inr (Or.inl ⟨idx, hidx_lt, Or.inl rfl⟩)))
            have htarget_notS : (⟨target, htarget_mem⟩ : {v // v ∈ I.graph.vertices}) ∉ S := by
              rw [hmemS]; dsimp only
              cases hpol : lit.2
              · have ht_eq : target = 5 * idx + 2 := by simp [target, hpol]
                rw [ht_eq]; unfold inS
                have hm2 : (5 * idx + 2) % 5 = 2 := by omega
                have hd2 : (5 * idx + 2) / 5 = idx := by omega
                have hne0 : 5 * idx + 2 ≠ 0 := by omega
                have hne1 : 5 * idx + 2 ≠ 1 := by omega
                simp only [hne0, hne1, hm2, hd2, hget_idx, hσ_lit, hpol]
                decide
              · have ht_eq : target = 5 * idx + 3 := by simp [target, hpol]
                rw [ht_eq]; unfold inS
                have hm3 : (5 * idx + 3) % 5 = 3 := by omega
                have hd3 : (5 * idx + 3) / 5 = idx := by omega
                have hne0 : 5 * idx + 3 ≠ 0 := by omega
                have hne1 : 5 * idx + 3 ≠ 1 := by omega
                simp only [hne0, hne1, hm3, hd3, hget_idx, hσ_lit, hpol]
                decide
            have h0_target : (0, target) ∈ I.graph.edges := by
              dsimp only [target]
              split_ifs
              · exact (nonemptySat_mem_edges_iff φ _ _).mpr
                  (Or.inr (Or.inl ⟨idx, hidx_lt, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩))
              · exact (nonemptySat_mem_edges_iff φ _ _).mpr
                  (Or.inr (Or.inl ⟨idx, hidx_lt, Or.inl ⟨rfl, rfl⟩⟩))
            have hw_target : (w.1, target) ∈ I.graph.edges :=
              (nonemptySat_mem_edges_iff φ _ _).mpr
                (Or.inr (Or.inr (Or.inr ⟨j, hj, φ[j], List.getElem?_eq_getElem hj, lit, hlit,
                  h, rfl⟩)))
            have h0_ne_t : (0 : ℕ) ≠ target := by dsimp only [target]; split_ifs <;> omega
            have ht_ne_w : target ≠ w.1 := by dsimp only [target]; split_ifs <;> omega
            exact not_isAcyclic_induce_of_graph_triangle (G := I.graph)
              w.2 h0 htarget_mem (by simp) (fun h' => h0not h'.1) (fun h' => htarget_notS h'.1)
              (by omega) h0_ne_t ht_ne_w
              (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr
                (Or.inr (Or.inr (Or.inl ⟨j, hj, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inr (Or.inr ⟨h, rfl⟩))))))⟩)))))
              (Or.inl h0_target) (Or.inr hw_target) hFVS
          · exact not_isAcyclic_induce_of_graph_triangle (G := I.graph)
              w.2 h0 h1 (by simp) (fun h' => h0not h'.1) (fun h' => h1not h'.1)
              (by omega) (by omega) (by omega)
              (Or.inr ((nonemptySat_mem_edges_iff φ _ _).mpr
                (Or.inr (Or.inr (Or.inl ⟨j, hj, Or.inr (Or.inl ⟨rfl, h⟩)⟩)))))
              (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr (Or.inl ⟨rfl, rfl⟩)))
              (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr
                (Or.inr (Or.inr (Or.inl ⟨j, hj, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, h⟩)))⟩)))))
              hFVS
          · exact not_isAcyclic_induce_of_graph_triangle (G := I.graph)
              w.2 h0 h1 (by simp) (fun h' => h0not h'.1) (fun h' => h1not h'.1)
              (by omega) (by omega) (by omega)
              (Or.inr ((nonemptySat_mem_edges_iff φ _ _).mpr
                (Or.inr (Or.inr (Or.inl ⟨j, hj, Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))⟩)))))
              (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr (Or.inl ⟨rfl, rfl⟩)))
              (Or.inl ((nonemptySat_mem_edges_iff φ _ _).mpr
                (Or.inr (Or.inr (Or.inl ⟨j, hj, Or.inr (Or.inr (Or.inr (Or.inr
                  (Or.inl ⟨rfl, h⟩))))⟩))))) hFVS
      · intro v hv1
        obtain ⟨j, _, hvj⟩ := List.mem_map.mp hv1
        rw [hmemS, ← hvj]
        unfold inS
        have hm4 : (5 * j + 4) % 5 = 4 := by omega
        simp [hm4]
      · intro v hv2
        simp only [nonemptySatExtInstance, List.mem_cons, List.not_mem_nil, or_false] at hv2
        rw [hmemS]
        rcases hv2 with h | h <;> simp [inS, h]
      · have hu0_mem : 5 ∈ I.graph.vertices :=
          (nonemptySat_mem_verts_iff φ 5).mpr
            (Or.inr (Or.inr (Or.inr ⟨0, hm, Or.inr (Or.inl rfl)⟩)))
        have hu0_in : (⟨5, hu0_mem⟩ : {v // v ∈ I.graph.vertices}) ∈
            S.filter fun v => v.1 ∉ I.w1 := by
          refine Finset.mem_filter.mpr ⟨(hmemS _).mpr (by dsimp only; unfold inS; simp), ?_⟩
          intro hmem
          obtain ⟨j, _, hj⟩ := List.mem_map.mp hmem
          dsimp only at hj
          omega
        exact Finset.one_le_card.mpr ⟨_, hu0_in⟩

/-! #### Polynomial-time computability of `satToExtensionMaxMinFVS` -/

private theorem computableInPolyTime_satVars :
    ComputableInPolyTime satVars encCNF (encList encNat) := by
  unfold satVars
  have hdv : ComputableInPolyTime (CNF.distinctVars (V := ℕ)) encCNF (encList encNat) :=
    SAT.computableInPolyTime_distinctVars
  exact ite' ((listIsEmpty' encNat).comp hdv) (const [0]) hdv

private theorem computableInPolyTime_nonemptySatExtInstance :
    ComputableInPolyTime nonemptySatExtInstance encCNF encExtensionMaxMinFVS := by
  have hvs : ComputableInPolyTime satVars encCNF (encList encNat) :=
    computableInPolyTime_satVars
  have hn : ComputableInPolyTime (fun φ : CNF ℕ => (satVars φ).length) encCNF encUnary :=
    (length_list encNat).comp hvs
  have hm : ComputableInPolyTime (fun φ : CNF ℕ => φ.length) encCNF encUnary :=
    length_list (encList (encPair encNat encBool))
  have hrangeN : ComputableInPolyTime (fun φ : CNF ℕ => List.range (satVars φ).length)
      encCNF (encList encUnary) := range.comp hn
  have hrangeM : ComputableInPolyTime (fun φ : CNF ℕ => List.range φ.length)
      encCNF (encList encUnary) := range.comp hm
  have h5i : ∀ c : ℕ, ComputableInPolyTime (fun i : ℕ => 5 * i + c) encUnary encNat := fun c => by
    have hmul : ComputableInPolyTime (fun i : ℕ => 5 * i) encUnary encUnary :=
      unary_mul.comp ((const 5).prod id')
    exact unary_to_binary.comp (unary_add.comp (hmul.prod (const c)))
  have hverts : ComputableInPolyTime
      (fun φ : CNF ℕ => (nonemptySatExtInstance φ).graph.vertices) encCNF (encList encNat) := by
    unfold nonemptySatExtInstance
    dsimp only
    have hv1 : ComputableInPolyTime
        (fun φ : CNF ℕ => (List.range (satVars φ).length).flatMap fun i => [5 * i + 2, 5 * i + 3])
        encCNF (encList encNat) := by
      refine flatMapWithInput hrangeN ?_
      have h2 := (h5i 2).comp (snd encCNF encUnary)
      have h3 := (h5i 3).comp (snd encCNF encUnary)
      exact cons' h2 (cons' h3 (const []))
    have hv2 : ComputableInPolyTime
        (fun φ : CNF ℕ => (List.range φ.length).flatMap fun j => [5 * j + 4, 5 * j + 5, 5 * j + 6])
        encCNF (encList encNat) := by
      refine flatMapWithInput hrangeM ?_
      have h4 := (h5i 4).comp (snd encCNF encUnary)
      have h5 := (h5i 5).comp (snd encCNF encUnary)
      have h6 := (h5i 6).comp (snd encCNF encUnary)
      exact cons' h4 (cons' h5 (cons' h6 (const [])))
    exact listAppend' (listAppend' (const [0, 1]) hv1) hv2
  have hedges : ComputableInPolyTime
      (fun φ : CNF ℕ => (nonemptySatExtInstance φ).graph.edges)
      encCNF (encList (encPair encNat encNat)) := by
    unfold nonemptySatExtInstance
    dsimp only
    have he1 : ComputableInPolyTime
        (fun φ : CNF ℕ => (List.range (satVars φ).length).flatMap fun i =>
          [(0, 5 * i + 2), (0, 5 * i + 3), (5 * i + 2, 5 * i + 3)])
        encCNF (encList (encPair encNat encNat)) := by
      refine flatMapWithInput hrangeN ?_
      have h2 := (h5i 2).comp (snd encCNF encUnary)
      have h3 := (h5i 3).comp (snd encCNF encUnary)
      exact cons' ((const 0).prod h2) (cons' ((const 0).prod h3) (cons' (h2.prod h3) (const [])))
    have he2 : ComputableInPolyTime
        (fun φ : CNF ℕ => (List.range φ.length).flatMap fun j =>
          [(5 * j + 5, 5 * j + 6), (0, 5 * j + 5), (0, 5 * j + 6), (1, 5 * j + 5),
            (1, 5 * j + 6), (5 * j + 4, 5 * j + 5), (5 * j + 4, 5 * j + 6), (5 * j + 4, 0)])
        encCNF (encList (encPair encNat encNat)) := by
      refine flatMapWithInput hrangeM ?_
      have h4 := (h5i 4).comp (snd encCNF encUnary)
      have h5 := (h5i 5).comp (snd encCNF encUnary)
      have h6 := (h5i 6).comp (snd encCNF encUnary)
      exact cons' (h5.prod h6)
        (cons' ((const 0).prod h5)
        (cons' ((const 0).prod h6)
        (cons' ((const 1).prod h5)
        (cons' ((const 1).prod h6)
        (cons' (h4.prod h5)
        (cons' (h4.prod h6)
        (cons' (h4.prod (const 0)) (const []))))))))
    have he3 : ComputableInPolyTime
        (fun φ : CNF ℕ => φ.zipIdx.flatMap fun cj =>
          cj.1.map fun lit =>
            let idx := (satVars φ).idxOf lit.1
            if lit.2 then (5 * cj.2 + 4, 5 * idx + 3) else (5 * cj.2 + 4, 5 * idx + 2))
        encCNF (encList (encPair encNat encNat)) := by
      let encCl := encList (encPair encNat encBool)
      have hzip : ComputableInPolyTime (fun φ : CNF ℕ => φ.zipIdx)
          encCNF (encList (encPair encCl encUnary)) := zipIdx encCl
      refine flatMapWithInput hzip ?_
      refine mapWithInput ((fst encCl encUnary).comp (snd encCNF (encPair encCl encUnary))) ?_
      let encQ := encPair (encPair encCNF (encPair encCl encUnary)) (encPair encNat encBool)
      have hφ : ComputableInPolyTime
          (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => q.1.1) encQ encCNF :=
        (fst encCNF (encPair encCl encUnary)).comp (fst _ _)
      have hj : ComputableInPolyTime
          (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => q.1.2.2) encQ encUnary :=
        (snd encCl encUnary).comp ((snd encCNF (encPair encCl encUnary)).comp (fst _ _))
      have hlitVar : ComputableInPolyTime
          (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => q.2.1) encQ encNat :=
        (fst encNat encBool).comp (snd _ _)
      have hlitPol : ComputableInPolyTime
          (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => q.2.2) encQ encBool :=
        (snd encNat encBool).comp (snd _ _)
      have hidx : ComputableInPolyTime
          (fun q : (CNF ℕ × (Clause ℕ × ℕ)) × Literal ℕ => (satVars q.1.1).idxOf q.2.1)
          encQ encUnary :=
        idxOfWithInput (hvs.comp hφ) hlitVar
      have hcj := (h5i 4).comp hj
      have ht := (h5i 2).comp hidx
      have hf := (h5i 3).comp hidx
      exact ite' hlitPol (hcj.prod hf) (hcj.prod ht)
    exact listAppend' (listAppend' (listAppend' (const [(0, 1)]) he1) he2) he3
  have hG : ComputableInPolyTime (fun φ : CNF ℕ => (nonemptySatExtInstance φ).graph)
      encCNF encGraph :=
    (encGraph_mk_polyTime hverts hedges).of_enc_eq fun _ => rfl
  have hw1 : ComputableInPolyTime (fun φ : CNF ℕ => (nonemptySatExtInstance φ).w1)
      encCNF (encList encNat) := by
    unfold nonemptySatExtInstance
    exact mapWithInput hrangeM ((h5i 4).comp (snd encCNF encUnary))
  have hw2 : ComputableInPolyTime (fun φ : CNF ℕ => (nonemptySatExtInstance φ).w2)
      encCNF (encList encNat) := const [0, 1]
  have hk : ComputableInPolyTime (fun φ : CNF ℕ => (nonemptySatExtInstance φ).k)
      encCNF encNat := const 1
  exact (encExtensionMaxMinFVS_mk_polyTime hG hw1 hw2 hk).of_enc_eq fun _ => rfl

/-- The reduction `satToExtensionMaxMinFVS` is computable in polynomial time. -/
theorem computableInPolyTime_satToExtensionMaxMinFVS :
    ComputableInPolyTime satToExtensionMaxMinFVS encCNF encExtensionMaxMinFVS := by
  unfold satToExtensionMaxMinFVS
  exact ite' (listIsEmpty' (encList (encPair encNat encBool))) (const emptySatExtInstance)
    computableInPolyTime_nonemptySatExtInstance

/-- **NP-hardness of `ExtensionMaxMinFVS` restricted to `k = 1` and `γ(I) = 1`**:
`SAT` reduces in polynomial time to valid instances of `ExtensionMaxMinFVS` with constant
parameter `k + γ(I) = 2`. -/
theorem extensionMaxMinFVS_k1_gamma1_npHard :
    NPHard encExtensionMaxMinFVS
      {I : ExtensionMaxMinFVSInstance |
        I ∈ ExtensionMaxMinFVS ∧ I.k = 1 ∧ extensionGamma I = 1} := by
  refine CookLevin.SAT_npHard.trans
    ⟨satToExtensionMaxMinFVS, computableInPolyTime_satToExtensionMaxMinFVS, fun φ => ?_⟩
  simp only [Set.mem_ofPred_eq, satToExtensionMaxMinFVS_mem_iff, satToExtensionMaxMinFVS_k,
    extensionGamma_satToExtensionMaxMinFVS, and_self, and_true]

/-- **NP-hardness of `ExtensionMaxMinFVS`**. -/
theorem extensionMaxMinFVS_npHard :
    NPHard encExtensionMaxMinFVS ExtensionMaxMinFVS :=
  CookLevin.SAT_npHard.trans
    ⟨satToExtensionMaxMinFVS, computableInPolyTime_satToExtensionMaxMinFVS,
      fun φ => (satToExtensionMaxMinFVS_mem_iff φ).symm⟩

/-- **Refutation of FPT tractability of `ExtensionMaxMinFVS` parameterized by `k + γ(I)`**:
if `ExtensionMaxMinFVS ∈ FPT` parameterized by `k + γ(I)`, then `P = NP` for every encoding. -/
theorem P_eq_NP_of_extensionMaxMinFVS_in_FPT
    (hFPT : ExtensionMaxMinFVS ∈ FPT encExtensionMaxMinFVS (fun I => I.k + extensionGamma I)) :
    ∀ {β : Type} (e : β ↪ List Bool), P e = NP e := by
  rw [← SAT_mem_P_iff]
  obtain ⟨f, c, hdec⟩ := hFPT
  obtain ⟨g, t, C, hg_inO, hg_spec, ht_bound⟩ := hdec.exists_computableInO
  obtain ⟨dr, _, hr_deg⟩ := computableInPolyTime_satToExtensionMaxMinFVS.exists_degree
  obtain ⟨Cr, Dr, hlen_r⟩ :=
    computableInPolyTime_satToExtensionMaxMinFVS.polyBounded_length.exists_le
  have hcomp_inO := hg_inO.comp hr_deg.inO
  have hcomp_spec : ∀ φ : CNF ℕ, φ ∈ SAT ↔ g (satToExtensionMaxMinFVS φ) = true := fun φ => by
    rw [← satToExtensionMaxMinFVS_mem_iff, hg_spec]
  let D : ℕ := max dr (c * Dr)
  have hpoly : ∃ M : ℕ, ∀ φ : CNF ℕ,
      (((encCNF φ).length + 1) ^ dr + t (satToExtensionMaxMinFVS φ) : ℕ) ≤
        M * ((encCNF φ).length + 1) ^ D + M := by
    let M0 : ℕ := 1 + C * (f 2 * (Cr + 1) ^ c) + C + 1
    refine ⟨M0, fun φ => ?_⟩
    have hk2 : (satToExtensionMaxMinFVS φ).k + extensionGamma (satToExtensionMaxMinFVS φ) = 2 := by
      rw [satToExtensionMaxMinFVS_k, extensionGamma_satToExtensionMaxMinFVS]
    have hlen : (encExtensionMaxMinFVS (satToExtensionMaxMinFVS φ)).length + 1 ≤
        (Cr + 1) * ((encCNF φ).length + 1) ^ Dr := by
      have h1 := hlen_r φ
      have hpos : 1 ≤ ((encCNF φ).length + 1) ^ Dr := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    have hpow : ((encExtensionMaxMinFVS (satToExtensionMaxMinFVS φ)).length + 1) ^ c ≤
        (Cr + 1) ^ c * ((encCNF φ).length + 1) ^ (c * Dr) := by
      calc _ ≤ ((Cr + 1) * ((encCNF φ).length + 1) ^ Dr) ^ c := Nat.pow_le_pow_left hlen c
        _ = (Cr + 1) ^ c * (((encCNF φ).length + 1) ^ Dr) ^ c := Nat.mul_pow _ _ c
        _ = (Cr + 1) ^ c * ((encCNF φ).length + 1) ^ (c * Dr) := by rw [← pow_mul, mul_comm Dr c]
    have ht_nat : t (satToExtensionMaxMinFVS φ) ≤
        C * (f 2 * ((encExtensionMaxMinFVS (satToExtensionMaxMinFVS φ)).length + 1) ^ c) + C := by
      have hr := ht_bound (satToExtensionMaxMinFVS φ)
      dsimp only at hr
      rw [hk2] at hr
      exact_mod_cast hr
    have h1 : ((encCNF φ).length + 1) ^ dr ≤ ((encCNF φ).length + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have h2 : ((encCNF φ).length + 1) ^ (c * Dr) ≤ ((encCNF φ).length + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    have h3 : t (satToExtensionMaxMinFVS φ) ≤
        C * (f 2 * ((Cr + 1) ^ c * ((encCNF φ).length + 1) ^ D)) + C := by
      calc t (satToExtensionMaxMinFVS φ)
          ≤ C * (f 2 * ((encExtensionMaxMinFVS (satToExtensionMaxMinFVS φ)).length + 1) ^ c) + C :=
            ht_nat
        _ ≤ C * (f 2 * ((Cr + 1) ^ c * ((encCNF φ).length + 1) ^ (c * Dr))) + C := by
            gcongr
        _ ≤ C * (f 2 * ((Cr + 1) ^ c * ((encCNF φ).length + 1) ^ D)) + C := by
            gcongr
    have h4 : C * (f 2 * ((Cr + 1) ^ c * ((encCNF φ).length + 1) ^ D)) =
        C * (f 2 * (Cr + 1) ^ c) * ((encCNF φ).length + 1) ^ D := by ring
    rw [h4] at h3
    have h5 : M0 * ((encCNF φ).length + 1) ^ D =
        ((encCNF φ).length + 1) ^ D +
          C * (f 2 * (Cr + 1) ^ c) * ((encCNF φ).length + 1) ^ D +
          (C + 1) * ((encCNF φ).length + 1) ^ D := by
      dsimp only [M0]; ring
    rw [h5]
    dsimp only [M0]
    omega
  obtain ⟨M, hM⟩ := hpoly
  have hSAT_dec : DecidableInTimeO SAT encCNF fun φ => ((encCNF φ).length + 1 : ℝ) ^ D := by
    refine (DecidableInTimeO.of_computableInO hcomp_inO hcomp_spec
      (T := fun φ => (M : ℝ) * ((encCNF φ).length + 1 : ℝ) ^ D + M) fun φ => ?_).mono
      M (fun φ => by linarith) (fun _ => by positivity)
    exact_mod_cast hM φ
  rw [mem_P_iff_exists_mem_DTIME]
  refine ⟨D + 1, ?_⟩
  rw [mem_DTIME_iff_decidableInTimeO]
  refine hSAT_dec.mono (2 ^ D + 1) (fun φ => ?_) (fun _ => by positivity)
  have hle : ((encCNF φ).length + 1) ^ D ≤ 2 ^ D * (encCNF φ).length ^ (D + 1) + 2 ^ D := by
    by_cases h0 : (encCNF φ).length = 0
    · simpa [h0] using (Nat.one_le_two_pow (n := D))
    · have h1 : (encCNF φ).length + 1 ≤ 2 * (encCNF φ).length := by omega
      calc ((encCNF φ).length + 1) ^ D ≤ (2 * (encCNF φ).length) ^ D := Nat.pow_le_pow_left h1 D
        _ = 2 ^ D * (encCNF φ).length ^ D := Nat.mul_pow _ _ D
        _ ≤ 2 ^ D * (encCNF φ).length ^ (D + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.pos_of_ne_zero h0) (Nat.le_succ D))
        _ ≤ _ := Nat.le_add_right _ _
  have hle' : ((encCNF φ).length + 1) ^ D ≤
      (2 ^ D + 1) * (encCNF φ).length ^ (D + 1) + (2 ^ D + 1) :=
    hle.trans (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.le_succ _))
  have hcast : (((encCNF φ).length + 1 : ℕ) : ℝ) ^ D ≤
      (2 ^ D + 1 : ℕ) * (((encCNF φ).length ^ (D + 1) : ℕ) : ℝ) + (2 ^ D + 1 : ℕ) := by
    exact_mod_cast hle'
  simpa using hcast

/-- **Refutation of Lemma 1 (`main.tex:301-303`)**: if `ExtensionMaxMinFVS` is decidable in time
`O(3 ^ (k + γ(I)) * |I|^c)` for some constant `c`, then `P = NP` for every encoding. -/
theorem P_eq_NP_of_lemma1
    (hLemma1 : ∃ c : ℕ, DecidableInTimeO ExtensionMaxMinFVS encExtensionMaxMinFVS
      fun I => (3 : ℝ) ^ ((I.k + extensionGamma I : ℕ) : ℝ) *
        ((encExtensionMaxMinFVS I).length + 1) ^ c) :
    ∀ {β : Type} (e : β ↪ List Bool), P e = NP e := by
  obtain ⟨c, hdec⟩ := hLemma1
  refine P_eq_NP_of_extensionMaxMinFVS_in_FPT ⟨fun m => 3 ^ m, c, ?_⟩
  refine hdec.mono 1 (fun I => ?_) (fun _ => by positivity)
  rw [Real.rpow_natCast]
  push_cast
  linarith

/-- Contrapositive refutation of Lemma 1 (`main.tex:301-303`) under `P ≠ NP`. -/
theorem not_lemma1_of_P_ne_NP (hPneNP : ∃ (β : Type) (e : β ↪ List Bool), P e ≠ NP e) :
    ¬ ∃ c : ℕ, DecidableInTimeO ExtensionMaxMinFVS encExtensionMaxMinFVS
      fun I => (3 : ℝ) ^ ((I.k + extensionGamma I : ℕ) : ℝ) *
        ((encExtensionMaxMinFVS I).length + 1) ^ c := by
  intro hLemma1
  obtain ⟨β, e, hne⟩ := hPneNP
  exact hne (P_eq_NP_of_lemma1 hLemma1 e)

/-- Joint non-vacuity witness for `ExtensionMaxMinFVS` at `k = 1, γ(I) = 1`: exhibits both a
non-trivial valid YES-instance (from a satisfiable formula `[[(0, true)]]`) and a non-trivial valid
NO-instance (from an unsatisfiable formula `[[(0, true)], [(0, false)]]`). -/
theorem extensionMaxMinFVS_nonvacuity :
    let φYes : CNF ℕ := [[(0, true)]]
    let φNo : CNF ℕ := [[(0, true)], [(0, false)]]
    IsValidExtensionInstance (satToExtensionMaxMinFVS φYes) ∧
    (satToExtensionMaxMinFVS φYes).k = 1 ∧
    extensionGamma (satToExtensionMaxMinFVS φYes) = 1 ∧
    satToExtensionMaxMinFVS φYes ∈ ExtensionMaxMinFVS ∧
    IsValidExtensionInstance (satToExtensionMaxMinFVS φNo) ∧
    (satToExtensionMaxMinFVS φNo).k = 1 ∧
    extensionGamma (satToExtensionMaxMinFVS φNo) = 1 ∧
    satToExtensionMaxMinFVS φNo ∉ ExtensionMaxMinFVS := by
  intro φYes φNo
  refine ⟨isValid_satToExtensionMaxMinFVS φYes, satToExtensionMaxMinFVS_k φYes,
    extensionGamma_satToExtensionMaxMinFVS φYes,
    (satToExtensionMaxMinFVS_mem_iff φYes).mpr ⟨fun _ => true, by decide⟩,
    isValid_satToExtensionMaxMinFVS φNo, satToExtensionMaxMinFVS_k φNo,
    extensionGamma_satToExtensionMaxMinFVS φNo, ?_⟩
  rw [satToExtensionMaxMinFVS_mem_iff, mem_SAT]
  rintro ⟨σ, hσ⟩
  simp only [φNo, CNF.eval, Clause.eval, Literal.eval, List.all_cons, List.all_nil,
    List.any_cons, List.any_nil, Bool.or_false, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at hσ
  rw [hσ.1] at hσ
  exact nomatch hσ.2

end Lemma1Refutation

end Papers.arxiv_2208_01953
