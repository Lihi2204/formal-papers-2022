module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lucas Blakeslee,
"On the Genus of Random Regular Graphs", arXiv:2210.15162 (v2),
https://arxiv.org/abs/2210.15162. Original paper copyright (c) 2022 Lucas Blakeslee,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and
formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Papers.arxiv_2210_15162.CycleEnum
public import Papers.arxiv_2210_15162.RotationEuler

import Papers.arxiv_2210_15162.FacialSubcycles

/-!
# Short-Face to Short-Cycle Multiplicity Bound and Triangle Sharpness

Bridge between facial boundary counts on graph rotation systems and unoriented simple cycle counts
for `arXiv:2210.15162v2` (Section 2):

1. **Universal $2$-to-$1$ short-face bound**
   (`Papers.arxiv_2210_15162.shortFaceCount_le_two_mul_shortCycleCount`): on any finite simple
   graph `G` of minimum degree at least $2$ equipped with a graph rotation system `ρ`, assigning to
   each face of degree at most `m` a minimal simple boundary subcycle maps at most two faces to the
   same unoriented cycle edge set (since each undirected edge of a $t$-cycle lifts to at most two
   darts and the chosen subcycle dart sets are pairwise disjoint across distinct faces), yielding
   $c(m) \le 2 X_{\le m}(G)$.
2. **Minimum-genus sharpness on $C_3$**
   (`Papers.arxiv_2210_15162.cycleGraph_three_shortFaceCount_gt_shortCycleCount`): on the
   connected $2$-regular planar graph `SimpleGraph.cycleGraph 3`, the unoriented short-cycle count
   at $m = 3$ is `Papers.arxiv_2210_15162.shortCycleCount (SimpleGraph.cycleGraph 3) 3 = 1`,
   whereas *every* graph rotation system `ρ` on `SimpleGraph.cycleGraph 3` achieves the minimum
   genus `0` with `Papers.arxiv_2210_15162.shortFaceCount (SimpleGraph.cycleGraph 3) ρ 3 = 2`,
   showing that the factor of $2$ in $c(m) \le 2 X_{\le m}(G)$ cannot be omitted.

## Main declarations

* `Papers.arxiv_2210_15162.shortFaceCount_le_two_mul_shortCycleCount`.
* `Papers.arxiv_2210_15162.cycleGraph_three_shortFaceCount_gt_shortCycleCount`.

## Source correspondence

* `arXiv:2210.15162v2`, Section 2 (`\label{thm:two}`, reduction from $c(m)$ to short cycles):
  * Bound on $c(m)$ in terms of cycles of length at most $m$ ->
    `Papers.arxiv_2210_15162.shortFaceCount_le_two_mul_shortCycleCount`,
    `Papers.arxiv_2210_15162.cycleGraph_three_shortFaceCount_gt_shortCycleCount`

## Formalization Notes

* Section 2 (proof of `\label{thm:two}`) states that any upper bound on the number of cycles of
  length at most $m$ directly bounds $c(m)$ because every face is a cycle. Even when every face is
  bounded by a simple cycle, two distinct faces can share the same underlying unoriented cycle edge
  set: on the $2$-regular planar triangle `SimpleGraph.cycleGraph 3` at $m = 3$, there is $1$
  unoriented $3$-cycle while every rotation system has $c(3) = 2$ triangular faces
  (`Papers.arxiv_2210_15162.cycleGraph_three_shortFaceCount_gt_shortCycleCount`). Because each
  undirected edge carries at most two darts, at most two faces can extract the same simple subcycle,
  giving the repaired universal bound $c(m) \le 2 X_{\le m}(G)$
  (`Papers.arxiv_2210_15162.shortFaceCount_le_two_mul_shortCycleCount`), which preserves the
  asymptotic $o(n)$ bound in Section 2.
-/

public section

namespace Papers.arxiv_2210_15162

open SimpleGraph Equiv Equiv.Perm

/-! ### 1. Universal Bound $c(m) \le 2 X_{\le m}(G)$ -/

section ShortFaceBound

private lemma card_darts_edge_eq_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) :
    (Finset.univ.filter (fun d : G.Dart ↦ d.edge = e)).card ≤ 2 := by
  by_cases hne : (Finset.univ.filter (fun d : G.Dart ↦ d.edge = e)).Nonempty
  · obtain ⟨d₀, hd₀⟩ := hne
    have hd₀_eq : d₀.edge = e := (Finset.mem_filter.mp hd₀).2
    have hsub : Finset.univ.filter (fun d : G.Dart ↦ d.edge = e) ⊆ {d₀, d₀.symm} := by
      intro d hd
      have hde : d.edge = d₀.edge := ((Finset.mem_filter.mp hd).2).trans hd₀_eq.symm
      rcases (dart_edge_eq_iff d d₀).mp hde with rfl | rfl <;> simp
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le d₀ {d₀.symm} |>.trans (by simp))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp

private lemma card_darts_edge_mem_le_two_mul {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset (Sym2 V)) :
    (Finset.univ.filter (fun d : G.Dart ↦ d.edge ∈ s)).card ≤ 2 * s.card := by
  have heq : Finset.univ.filter (fun d : G.Dart ↦ d.edge ∈ s) =
      s.biUnion (fun e ↦ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e)) := by
    ext d
    simp
  rw [heq]
  calc (s.biUnion (fun e ↦ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e))).card
      ≤ ∑ e ∈ s, (Finset.univ.filter (fun d : G.Dart ↦ d.edge = e)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ s, 2 := Finset.sum_le_sum fun e _ ↦ card_darts_edge_eq_le_two G e
    _ = 2 * s.card := by simp [mul_comm]

/-- **Universal Short-Face to Short-Cycle Inequality**: on any finite simple graph `G` of minimum
degree at least `2` equipped with a graph rotation system `ρ`, the number of faces of degree at
most `m` is at most twice the number of unoriented simple cycles of length at most `m`:
$$c(m) \le 2 \, X_{\le m}(G).$$ -/
theorem shortFaceCount_le_two_mul_shortCycleCount {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ρ : Perm G.Dart}
    (hρ : IsGraphRotation G ρ) (hmin : ∀ v : V, 2 ≤ G.degree v) (m : ℕ) :
    shortFaceCount G ρ m ≤ 2 * shortCycleCount G m := by
  classical
  let vOf (f : RotationFace G ρ) : V :=
    Classical.choose (exists_isCycle_le_rotationFaceDegree hρ hmin f)
  let walkOf (f : RotationFace G ρ) : G.Walk (vOf f) (vOf f) :=
    Classical.choose (Classical.choose_spec (exists_isCycle_le_rotationFaceDegree hρ hmin f))
  have hwalk_spec (f : RotationFace G ρ) :
      (walkOf f).IsCycle ∧ (walkOf f).length ≤ rotationFaceDegree G ρ f ∧
      ∀ d ∈ (walkOf f).darts, rotationFaceOf G ρ d = f :=
    Classical.choose_spec (Classical.choose_spec (exists_isCycle_le_rotationFaceDegree hρ hmin f))
  let cycSetOf (f : RotationFace G ρ) : Set (Sym2 V) := {e | e ∈ (walkOf f).edges}
  let dartSetOf (f : RotationFace G ρ) : Finset G.Dart := (walkOf f).darts.toFinset
  have hcycSet_isCycle (f : RotationFace G ρ) : IsCycleEdgeSet G (cycSetOf f) :=
    isCycleEdgeSet_iff.mpr ⟨vOf f, walkOf f, (hwalk_spec f).1, rfl⟩
  have hcycSet_ncard (f : RotationFace G ρ) : (cycSetOf f).ncard = (walkOf f).length :=
    IsCycleEdgeSet.ncard_eq_length (hwalk_spec f).1 rfl
  have hdartSet_card (f : RotationFace G ρ) : (dartSetOf f).card = (walkOf f).length := by
    have hnodup : (walkOf f).darts.Nodup := by
      have he := (hwalk_spec f).1.edges_nodup
      rw [Walk.edges_eq_map_darts] at he
      exact he.of_map Dart.edge
    rw [List.toFinset_card_of_nodup hnodup, Walk.length_darts]
  have hdartSet_disj {f₁ f₂ : RotationFace G ρ} (hne : f₁ ≠ f₂) :
      Disjoint (dartSetOf f₁) (dartSetOf f₂) := by
    rw [Finset.disjoint_left]
    intro d hd₁ hd₂
    rw [List.mem_toFinset] at hd₁ hd₂
    exact hne (((hwalk_spec f₁).2.2 d hd₁).symm.trans ((hwalk_spec f₂).2.2 d hd₂))
  let S : Finset (RotationFace G ρ) :=
    Finset.univ.filter (fun f ↦ rotationFaceDegree G ρ f ≤ m)
  let Cset : Set (Set (Sym2 V)) := {s : Set (Sym2 V) | IsCycleEdgeSet G s ∧ s.ncard ≤ m}
  let C : Finset (Set (Sym2 V)) := Cset.toFinite.toFinset
  have hmaps : ∀ f ∈ S, cycSetOf f ∈ C := by
    intro f hf
    have hdeg_le : rotationFaceDegree G ρ f ≤ m := (Finset.mem_filter.mp hf).2
    have hlen_le : (cycSetOf f).ncard ≤ m := by
      rw [hcycSet_ncard f]
      exact (hwalk_spec f).2.1.trans hdeg_le
    exact Set.Finite.mem_toFinset _ |>.mpr ⟨hcycSet_isCycle f, hlen_le⟩
  have hS_sum : S.card = ∑ s ∈ C, (S.filter (fun f ↦ cycSetOf f = s)).card :=
    Finset.card_eq_sum_card_fiberwise hmaps
  have hfiber_le : ∀ s ∈ C, (S.filter (fun f ↦ cycSetOf f = s)).card ≤ 2 := by
    intro s hsC
    have hs : IsCycleEdgeSet G s := ((Set.Finite.mem_toFinset _).mp hsC).1
    let t := s.ncard
    have ht3 : 3 ≤ t := hs.three_le_ncard
    let sFin : Finset (Sym2 V) := s.toFinite.toFinset
    have hsFin_card : sFin.card = t := (Set.ncard_eq_toFinset_card s s.toFinite).symm
    let Fs : Finset (RotationFace G ρ) := S.filter (fun f ↦ cycSetOf f = s)
    let Ds : Finset G.Dart := Finset.univ.filter (fun d : G.Dart ↦ d.edge ∈ sFin)
    have hsub : Fs.biUnion dartSetOf ⊆ Ds := by
      intro d hd
      rw [Finset.mem_biUnion] at hd
      obtain ⟨f, hfFs, hdf⟩ := hd
      have hfs : cycSetOf f = s := (Finset.mem_filter.mp hfFs).2
      rw [List.mem_toFinset] at hdf
      have hedge_mem : d.edge ∈ s := by
        rw [← hfs]
        exact Walk.edge_mem_edges_of_mem_darts hdf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ d, (Set.Finite.mem_toFinset _).mpr hedge_mem⟩
    have hbiUnion_card : (Fs.biUnion dartSetOf).card = Fs.card * t := by
      rw [Finset.card_biUnion fun f₁ _ f₂ _ hne ↦ hdartSet_disj hne]
      have hterm : ∀ f ∈ Fs, (dartSetOf f).card = t := fun f hfFs ↦ by
        have hfs : cycSetOf f = s := (Finset.mem_filter.mp hfFs).2
        rw [hdartSet_card f, ← hcycSet_ncard f, hfs]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    have hDs_le : Ds.card ≤ 2 * t := by
      rw [← hsFin_card]
      exact card_darts_edge_mem_le_two_mul G sFin
    have hmul_le : Fs.card * t ≤ 2 * t := by
      rw [← hbiUnion_card]
      exact (Finset.card_le_card hsub).trans hDs_le
    change Fs.card ≤ 2
    exact Nat.le_of_mul_le_mul_right hmul_le (by omega)
  have hC_card : C.card = shortCycleCount G m := by
    rw [shortCycleCount_def]
    exact (Set.ncard_eq_toFinset_card Cset Cset.toFinite).symm
  rw [shortFaceCount_eq_card_filter, hS_sum, ← hC_card]
  calc ∑ s ∈ C, (S.filter (fun f ↦ cycSetOf f = s)).card
      ≤ ∑ _s ∈ C, 2 := Finset.sum_le_sum hfiber_le
    _ = 2 * C.card := by simp [mul_comm]

end ShortFaceBound

/-! ### 2. Minimum-Genus Sharpness Witness on $C_3$ -/

section TriangleSharpness

/-- **Triangle Minimum-Genus Sharpness Witness**: `SimpleGraph.cycleGraph 3` is a connected
$2$-regular planar simple graph (`SimpleGraph.graphGenus = 0`) with
`Papers.arxiv_2210_15162.shortCycleCount (SimpleGraph.cycleGraph 3) 3 = 1`, while *every* graph
rotation system `ρ` on `SimpleGraph.cycleGraph 3` realizes the minimum genus `0` with
`Papers.arxiv_2210_15162.shortFaceCount (SimpleGraph.cycleGraph 3) ρ 3 = 2 > 1`, refuting the
unmultiplied inequality $c(m) \le X_{\le m}(G)$. -/
theorem cycleGraph_three_shortFaceCount_gt_shortCycleCount :
    (cycleGraph 3).Connected ∧
    (cycleGraph 3).IsRegularOfDegree 2 ∧
    (cycleGraph 3).graphGenus = 0 ∧
    shortCycleCount (cycleGraph 3) 3 = 1 ∧
    (∀ ρ : Perm (cycleGraph 3).Dart,
      IsGraphRotation (cycleGraph 3) ρ →
        rotationGenus (cycleGraph 3) ρ = (cycleGraph 3).graphGenus ∧
        shortFaceCount (cycleGraph 3) ρ 3 = 2 ∧
        ¬ (shortFaceCount (cycleGraph 3) ρ 3 ≤ shortCycleCount (cycleGraph 3) 3)) ∧
    (∃ ρ : Perm (cycleGraph 3).Dart,
      IsGraphRotation (cycleGraph 3) ρ ∧
        rotationGenus (cycleGraph 3) ρ = (cycleGraph 3).graphGenus ∧
        shortFaceCount (cycleGraph 3) ρ 3 = 2 ∧
        shortCycleCount (cycleGraph 3) 3 = 1) := by
  have hconn : (cycleGraph 3).Connected := connected_cycleGraph_add_one (n := 2)
  have hreg : (cycleGraph 3).IsRegularOfDegree 2 :=
    fun v ↦ cycleGraph_degree_three_le (n := 0) (v := v)
  have hggen : (cycleGraph 3).graphGenus = 0 :=
    graphGenus_eq_zero_of_isRegularOfDegree_two hreg
  have hcyc : shortCycleCount (cycleGraph 3) 3 = 1 :=
    shortCycleCount_cycleGraph_three
  have hall : ∀ ρ : Perm (cycleGraph 3).Dart,
      IsGraphRotation (cycleGraph 3) ρ →
        rotationGenus (cycleGraph 3) ρ = (cycleGraph 3).graphGenus ∧
        shortFaceCount (cycleGraph 3) ρ 3 = 2 ∧
        ¬ (shortFaceCount (cycleGraph 3) ρ 3 ≤ shortCycleCount (cycleGraph 3) 3) := by
    intro ρ hρ
    have hadj01 : (cycleGraph 3).Adj 0 1 := by decide
    have hd_ne : Nonempty (cycleGraph 3).Dart := ⟨⟨(0, 1), hadj01⟩⟩
    have h2E := (euler_genus_ratio_eq hconn ⟨0⟩ (by omega) hreg hρ).1
    have hV_card : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3
    have hE_card : (cycleGraph 3).edgeFinset.card = 3 := by omega
    have heuler := euler_formula_of_isGraphRotation hconn hd_ne hρ
    rw [hV_card, hE_card] at heuler
    have hF_pos : 0 < Fintype.card (RotationFace (cycleGraph 3) ρ) := by
      rw [← faceCount_eq_card]
      exact faceCount_pos ρ hd_ne
    have hrgen0 : rotationGenus (cycleGraph 3) ρ = 0 := by omega
    have hF_two : Fintype.card (RotationFace (cycleGraph 3) ρ) = 2 := by omega
    have hmin : ∀ v : Fin 3, 2 ≤ (cycleGraph 3).degree v := fun v ↦ by rw [hreg v]
    have hdeg_sum :
        ∑ f : RotationFace (cycleGraph 3) ρ, rotationFaceDegree (cycleGraph 3) ρ f =
          ∑ _f : RotationFace (cycleGraph 3) ρ, 3 := by
      rw [sum_rotationFaceDegree_eq_two_mul_card_edges, hE_card, Finset.sum_const,
        Finset.card_univ, hF_two]
      rfl
    have hdeg_eq : ∀ f ∈ (Finset.univ : Finset (RotationFace (cycleGraph 3) ρ)),
        3 = rotationFaceDegree (cycleGraph 3) ρ f :=
      (Finset.sum_eq_sum_iff_of_le
        (fun f _ ↦ three_le_rotationFaceDegree hρ hmin f)).mp hdeg_sum.symm
    have hshort : shortFaceCount (cycleGraph 3) ρ 3 = 2 := by
      rw [shortFaceCount_eq_card_filter]
      have hfilt : (Finset.univ.filter
          (fun f : RotationFace (cycleGraph 3) ρ ↦
            rotationFaceDegree (cycleGraph 3) ρ f ≤ 3)) = Finset.univ :=
        Finset.filter_eq_self.mpr fun f hf ↦ (hdeg_eq f hf).symm.le
      rw [hfilt, Finset.card_univ, hF_two]
    exact ⟨hrgen0.trans hggen.symm, hshort, by rw [hshort, hcyc]; omega⟩
  obtain ⟨ρ₀, hρ₀⟩ := exists_isGraphRotation (cycleGraph 3)
  obtain ⟨hrgen₀, hshort₀, -⟩ := hall ρ₀ hρ₀
  exact ⟨hconn, hreg, hggen, hcyc, hall, ⟨ρ₀, hρ₀, hrgen₀, hshort₀, hcyc⟩⟩

end TriangleSharpness

end Papers.arxiv_2210_15162
