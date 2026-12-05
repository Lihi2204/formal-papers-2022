module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bing Yao, Mingjun Zhang, Sihua Yang,
   Guoxing Wang, "New Techniques Based On Odd-Edge Total Colorings In Topological Cryptosystem",
   arXiv:2205.02477, https://arxiv.org/abs/2205.02477. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_02477.Examples
public import Papers.arxiv_2205_02477.UniversalLattices

import Mathlib.Tactic.FinCases

/-!
# Concrete Lattice Witnesses (`CompoundTreeBase`, `CompoundNonTreeBase`, and `IsLobster`)

Concrete non-degenerate witnesses instantiating the definitions and theorems of
`UniversalLattices.lean` and `ComplexLattices.lean`:
* A mixed-kind `CompoundTreeBase.{0} 2` combining `starGraph (0 : Fin 2)` (`.gracefulDifference`,
  `k* = 0`) and `pathGraph 3` (`.edgeMagic`, `k* = 4`), witnessing `linear_graphic_lattice_exists`,
  `InLinearGraphicLatticeColoringFor`, `InLinearGraphicLatticeFor`, `InLinearGraphicLattice`,
  `linearGraphicLattice_wMagic_closure` (`Theorem 16`), and
  `shiftOneColoring_isCompoundMultipleMagic`.
* A sign-mixing `.felicitousDifference` witness on `pathGraph 3` (`![0, 1, 2]`, `0~1 ↦ 3`,
  `1~2 ↦ 1`) showing `IsOddEdgeWMagicTotalSpec` and `IsCompoundMultipleMagicColoring false` hold
  while `shiftOneColoring` fails uniform `.felicitousDifference`, paired with a sign-consistent
  `.felicitousDifference` witness (`![2, 2, 0]`, `e ≤ u + v`, `c = 1`) instantiating
  `shiftOneColoring_isCompoundMultipleMagic`.
* A mixed-kind `CompoundNonTreeBase.{0} 2` combining `pathGraph 3` (`.edgeMagic`, `k* = 4`) and
  `cycleGraph 4` (`.gracefulDifference`, `k* = 0`), witnessing `nonlinear_graphic_lattice_exists`,
  `InNonLinearGraphicLatticeColoringFor`, `InNonLinearGraphicLatticeFor`,
  `InNonLinearGraphicLattice`, and `shiftOneColoring_isCompoundMultipleMagic`.
* A `complexDual` witness on `complexCycle4`, verifying
  `uniformComplementComplexMatching_complexDual`.
* Negative witness `not_isLobster_disjoint_union` showing disconnected
  `completeGraph (Fin 2) ⊕ pathGraph 3` is NOT a lobster (`IsLobster`).

## Main declarations

* `exampleCompoundTreeBase2`, `example_linearGraphicLattice_witness`,
  `example_shiftOne_felicitousGreater_witness`,
  `example_shiftOne_felicitousSignConsistent_witness`, `exampleCompoundNonTreeBase2`,
  `example_nonlinearGraphicLattice_witness`, `example_complexDual_cycle4`,
  `not_isLobster_disjoint_union`.
-/

@[expose] public section

namespace Papers.arxiv_2205_02477

open SimpleGraph

section LatticeWitnesses

/-- Concrete mixed-kind `CompoundTreeBase.{0} 2`:
* `i = 0`: `starGraph (0 : Fin 2)` (`K_2`) with `starDiffLabeling 1` (`.gracefulDifference`,
  `k* = 0`, vertex colors `{0, 1}`).
* `i = 1`: `pathGraph 3` (`P_3`) with `path3MagicLabeling` (`.edgeMagic`, `k* = 4`, vertex colors
  `{0, 1, 3}`). -/
noncomputable def exampleCompoundTreeBase2 : CompoundTreeBase.{0} 2 where
  V := fun i ↦ match i with
    | 0 => Fin 2
    | 1 => Fin 3
  finV := fun i ↦ match i with
    | 0 => inferInstance
    | 1 => inferInstance
  graph := fun i ↦ match i with
    | 0 => starGraph (0 : Fin 2)
    | 1 => pathGraph 3
  conn := fun i ↦ match i with
    | 0 => (isTree_starGraph (0 : Fin 2)).connected
    | 1 => (isTree_pathGraph.mpr (by decide)).connected
  bip := fun i ↦ match i with
    | 0 => (isTree_starGraph (0 : Fin 2)).isBipartite
    | 1 => (isTree_pathGraph.mpr (by decide)).isBipartite
  kind := ![.gracefulDifference, .edgeMagic]
  magicConst := ![0, 4]
  coloring := fun i ↦ match i with
    | 0 => starDiffLabeling 1
    | 1 => path3MagicLabeling
  spec := fun i ↦ match i with
    | 0 => (starDiffLabeling_gracefulDifference 1 le_rfl).1.2.1
    | 1 => path3MagicLabeling_edgeMagic.1.2.1
  isTree := fun i ↦ match i with
    | 0 => isTree_starGraph (0 : Fin 2)
    | 1 => isTree_pathGraph.mpr (by decide)

/-- Positive 2-component witness of `linear_graphic_lattice_exists`,
`InLinearGraphicLatticeColoringFor` (`A = 2`, `idx = id`, `mLeaf = ![1, 2]`),
`InLinearGraphicLatticeFor`, `InLinearGraphicLattice`, `linearGraphicLattice_wMagic_closure`
(`Theorem 16`), and `shiftOneColoring_isCompoundMultipleMagic` on `exampleCompoundTreeBase2`. -/
theorem example_linearGraphicLattice_witness :
    ∃ (W : Type) (_ : Finite W) (T : SimpleGraph W) (F : TotalColoring T)
      (u₀ : ∀ j, exampleCompoundTreeBase2.V (id j))
      (dec : ∀ j, DecidableEq (exampleCompoundTreeBase2.V (id j)))
      (emb : ∀ j : Fin 2,
        (exampleCompoundTreeBase2.graph (id j)).attachPendants
          (@singleVertexCount _ (dec j) (u₀ j) ((![1, 2] : Fin 2 → ℕ) j)) ↪g T),
      InLinearGraphicLatticeColoringFor exampleCompoundTreeBase2 2 (by decide) id
        (fun j ↦ @singleVertexCount _ (dec j) (u₀ j) ((![1, 2] : Fin 2 → ℕ) j)) T F emb ∧
      InLinearGraphicLatticeFor exampleCompoundTreeBase2 2 (by decide) id
        (fun j ↦ @singleVertexCount _ (dec j) (u₀ j) ((![1, 2] : Fin 2 → ℕ) j)) T ∧
      InLinearGraphicLattice exampleCompoundTreeBase2 T ∧ T.IsTree ∧ T.IsBipartite ∧
      IsCompoundMultipleMagicColoring false T emb F ∧
      IsCompoundMultipleMagicColoring true T emb (shiftOneColoring T F) ∧
      ∀ kind : WMagicKind,
        ∃ (f : TotalColoring T) (c : ℕ), IsOddEdgeWMagicTotalColoring kind T f c := by
  have hConsec : ∀ (s : ℕ) (hs : s + 1 < 2),
      ∃ x : exampleCompoundTreeBase2.V (Fin.cast rfl ⟨s, Nat.lt_of_succ_lt hs⟩),
        ∃ y : exampleCompoundTreeBase2.V (Fin.cast rfl ⟨s + 1, hs⟩),
          (exampleCompoundTreeBase2.coloring (Fin.cast rfl ⟨s, Nat.lt_of_succ_lt hs⟩)).vertex x =
            (exampleCompoundTreeBase2.coloring (Fin.cast rfl ⟨s + 1, hs⟩)).vertex y := by
    intro s hs
    have hs0 : s = 0 := by omega
    subst hs0
    exact ⟨(0 : Fin 2), (1 : Fin 3), rfl⟩
  obtain ⟨W, hfinW, T, F, u₀, dec, emb, hColFor, hFor, hMem, hTree, hBip, hComp⟩ :=
    linear_graphic_lattice_exists exampleCompoundTreeBase2 2 (by decide) id ![1, 2] hConsec
  let _ : Finite W := hfinW
  have hShift : IsCompoundMultipleMagicColoring true T emb (shiftOneColoring T F) := by
    obtain ⟨fLeaf, cLeaf, hSpec, _, _, _, _, _, _, _, _, _, hPull⟩ := hColFor
    refine shiftOneColoring_isCompoundMultipleMagic hComp fun j ↦ ?_
    refine ⟨exampleCompoundTreeBase2.kind (id j), cLeaf j, fun a b h ↦ ?_, fun hfel ↦ ?_⟩
    · have hw := (hSpec j).2.2 a b h
      rw [← hPull j] at hw
      exact hw
    · fin_cases j <;> simp [exampleCompoundTreeBase2] at hfel
  exact ⟨W, hfinW, T, F, u₀, dec, emb, hColFor, hFor, hMem, hTree, hBip, hComp, hShift,
    fun kind ↦ (linearGraphicLattice_wMagic_closure hMem kind).2.2⟩

private lemma path3_edge_range_if (fv : Fin 3 → ℕ) :
    Set.range (TotalColoring.mk' (G := pathGraph 3) fv
      (fun u v _ ↦ if u + v = 1 then 3 else 1)
      (fun u v _ ↦ by simp only [add_comm])).edge =
      oddInterval (pathGraph 3).edgeSet.ncard := by
  have hq : (pathGraph 3).edgeSet.ncard = 2 := by
    rw [edgeSet_ncard_eq_card_edgeFinset]
    simpa using (isTree_pathGraph.mpr (by decide : (3 : ℕ) ≠ 0)).card_edgeFinset
  rw [hq]
  ext n
  simp only [mem_oddInterval_iff]
  constructor
  · rintro ⟨⟨e, he⟩, rfl⟩
    induction e using Sym2.inductionOn with | _ u v =>
    have hadj : (pathGraph 3).Adj u v := he
    change (TotalColoring.mk' (G := pathGraph 3) fv
      (fun u v _ ↦ if u + v = 1 then 3 else 1)
      (fun u v _ ↦ by simp only [add_comm])).edgeVal u v hadj ∈ oddInterval 2
    rw [mem_oddInterval_iff, TotalColoring.mk'_edgeVal]
    rw [pathGraph_adj] at hadj
    fin_cases u <;> fin_cases v <;> first | exact absurd hadj (by decide) | decide
  · rintro ⟨⟨k, rfl⟩, hlt⟩
    have hk : k = 0 ∨ k = 1 := by omega
    rcases hk with rfl | rfl
    · refine ⟨⟨s(1, 2), by simp [pathGraph_adj]⟩, ?_⟩
      change (TotalColoring.mk' (G := pathGraph 3) fv
        (fun u v _ ↦ if u + v = 1 then 3 else 1)
        (fun u v _ ↦ by simp only [add_comm])).edgeVal 1 2 (by simp [pathGraph_adj]) = 1
      simp only [TotalColoring.mk'_edgeVal]
      decide
    · refine ⟨⟨s(0, 1), by simp [pathGraph_adj]⟩, ?_⟩
      change (TotalColoring.mk' (G := pathGraph 3) fv
        (fun u v _ ↦ if u + v = 1 then 3 else 1)
        (fun u v _ ↦ by simp only [add_comm])).edgeVal 0 1 (by simp [pathGraph_adj]) = 3
      simp only [TotalColoring.mk'_edgeVal]
      decide

/-- Sign-mixing `.felicitousDifference` witness on `pathGraph 3` (`q = 2`,
`oddInterval 2 = {1, 3}`): with vertex colors `![0, 1, 2]` and edges `0~1 ↦ 3`, `1~2 ↦ 1`, `F`
satisfies `IsOddEdgeWMagicTotalSpec .felicitousDifference (pathGraph 3) F 2` (and hence
`IsCompoundMultipleMagicColoring false`), mixing `e(0,1) = 3 > 0 + 1` and `e(1,2) = 1 ≤ 1 + 2`,
so `shiftOneColoring (pathGraph 3) F` FAILS uniform `.felicitousDifference` (`0~1` yields `0` while
`1~2` yields `4`). -/
theorem example_shiftOne_felicitousGreater_witness :
    let F : TotalColoring (pathGraph 3) :=
      TotalColoring.mk' ![0, 1, 2] (fun u v _ ↦ if u + v = 1 then 3 else 1)
        (fun u v _ ↦ by simp only [add_comm])
    IsOddEdgeWMagicTotalSpec .felicitousDifference (pathGraph 3) F 2 ∧
    IsCompoundMultipleMagicColoring false (pathGraph 3)
      (fun _ : Fin 1 ↦ SimpleGraph.Embedding.refl) F ∧
    ¬ ∃ c : ℕ, ∀ u v (h : (pathGraph 3).Adj u v),
      WMagicEq .felicitousDifference c
        ((shiftOneColoring (pathGraph 3) F).vertex u)
        ((shiftOneColoring (pathGraph 3) F).vertex v)
        ((shiftOneColoring (pathGraph 3) F).edgeVal u v h) := by
  let F : TotalColoring (pathGraph 3) :=
    TotalColoring.mk' ![0, 1, 2] (fun u v _ ↦ if u + v = 1 then 3 else 1)
      (fun u v _ ↦ by simp only [add_comm])
  have hq : (pathGraph 3).edgeSet.ncard = 2 := by
    rw [edgeSet_ncard_eq_card_edgeFinset]
    simpa using (isTree_pathGraph.mpr (by decide : (3 : ℕ) ≠ 0)).card_edgeFinset
  have hSpec : IsOddEdgeWMagicTotalSpec .felicitousDifference (pathGraph 3) F 2 := by
    refine ⟨fun v ↦ by rw [hq]; fin_cases v <;> decide, path3_edge_range_if ![0, 1, 2],
      fun u v huv ↦ ?_⟩
    rw [pathGraph_adj] at huv
    rw [wMagicEq_felicitousDifference]
    dsimp only [F]
    simp only [TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal]
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
  have hComp : IsCompoundMultipleMagicColoring false (pathGraph 3)
      (fun _ : Fin 1 ↦ SimpleGraph.Embedding.refl) F :=
    ⟨by omega, hSpec.1, fun e ↦ by rw [← hSpec.2.1]; exact ⟨e, rfl⟩,
      fun u v huv ↦ ⟨0, u, v, huv, rfl, rfl⟩,
      fun _ ↦ ⟨.felicitousDifference, 2, fun a b hab ↦ hSpec.2.2 a b hab⟩⟩
  refine ⟨hSpec, hComp, ?_⟩
  rintro ⟨c, hc⟩
  have h01 := hc 0 1 (by simp [pathGraph_adj])
  have h12 := hc 1 2 (by simp [pathGraph_adj])
  rw [wMagicEq_felicitousDifference] at h01 h12
  simp only [shiftOneColoring_vertex, shiftOneColoring_edgeVal,
    TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal] at h01 h12
  have h01' : c = 0 := by simpa using h01.symm
  have h12' : c = 4 := by simpa using h12.symm
  omega

/-- Positive sign-consistent `.felicitousDifference` witness for
`shiftOneColoring_isCompoundMultipleMagic`: on `pathGraph 3` (`q = 2`) with vertex colors
`![2, 2, 0]` and edges `0~1 ↦ 3`, `1~2 ↦ 1`, `F` satisfies `IsOddEdgeWMagicTotalSpec` with
`c = 1` and `e ≤ u + v` on every edge, yielding both `IsCompoundMultipleMagicColoring false` and
`IsCompoundMultipleMagicColoring true` (shifted constant `c + 2 = 3`). -/
theorem example_shiftOne_felicitousSignConsistent_witness :
    let F : TotalColoring (pathGraph 3) :=
      TotalColoring.mk' ![2, 2, 0] (fun u v _ ↦ if u + v = 1 then 3 else 1)
        (fun u v _ ↦ by simp only [add_comm])
    IsOddEdgeWMagicTotalSpec .felicitousDifference (pathGraph 3) F 1 ∧
    IsCompoundMultipleMagicColoring false (pathGraph 3)
      (fun _ : Fin 1 ↦ SimpleGraph.Embedding.refl) F ∧
    IsCompoundMultipleMagicColoring true (pathGraph 3)
      (fun _ : Fin 1 ↦ SimpleGraph.Embedding.refl) (shiftOneColoring (pathGraph 3) F) := by
  let F : TotalColoring (pathGraph 3) :=
    TotalColoring.mk' ![2, 2, 0] (fun u v _ ↦ if u + v = 1 then 3 else 1)
      (fun u v _ ↦ by simp only [add_comm])
  have hq : (pathGraph 3).edgeSet.ncard = 2 := by
    rw [edgeSet_ncard_eq_card_edgeFinset]
    simpa using (isTree_pathGraph.mpr (by decide : (3 : ℕ) ≠ 0)).card_edgeFinset
  have hSpec : IsOddEdgeWMagicTotalSpec .felicitousDifference (pathGraph 3) F 1 := by
    refine ⟨fun v ↦ by rw [hq]; fin_cases v <;> decide, path3_edge_range_if ![2, 2, 0],
      fun u v huv ↦ ?_⟩
    rw [pathGraph_adj] at huv
    rw [wMagicEq_felicitousDifference]
    dsimp only [F]
    simp only [TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal]
    fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | decide
  have hComp : IsCompoundMultipleMagicColoring false (pathGraph 3)
      (fun _ : Fin 1 ↦ SimpleGraph.Embedding.refl) F :=
    ⟨by omega, hSpec.1, fun e ↦ by rw [← hSpec.2.1]; exact ⟨e, rfl⟩,
      fun u v huv ↦ ⟨0, u, v, huv, rfl, rfl⟩,
      fun _ ↦ ⟨.felicitousDifference, 1, fun a b hab ↦ hSpec.2.2 a b hab⟩⟩
  have hShift : IsCompoundMultipleMagicColoring true (pathGraph 3)
      (fun _ : Fin 1 ↦ SimpleGraph.Embedding.refl) (shiftOneColoring (pathGraph 3) F) := by
    refine shiftOneColoring_isCompoundMultipleMagic hComp fun _ ↦ ?_
    refine ⟨.felicitousDifference, 1, fun a b hab ↦ hSpec.2.2 a b hab, fun _ ↦ Or.inl ?_⟩
    intro a b hab
    change F.edgeVal a b hab ≤ F.vertex a + F.vertex b
    rw [pathGraph_adj] at hab
    dsimp only [F]
    simp only [TotalColoring.mk'_vertex, TotalColoring.mk'_edgeVal]
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | decide
  exact ⟨hSpec, hComp, hShift⟩

/-- Concrete mixed-kind `CompoundNonTreeBase.{0} 2`:
* `i = 0`: `pathGraph 3` (`P_3`) with `path3MagicLabeling` (`.edgeMagic`, `k* = 4`, vertex colors
  `{0, 1, 3}`).
* `i = 1`: `cycleGraph 4` (`C_4`, non-tree) with `cycle4GracefulDiffLabeling`
  (`.gracefulDifference`, `k* = 0`, vertex colors `{0, 3, 2, 7}`). -/
noncomputable def exampleCompoundNonTreeBase2 : CompoundNonTreeBase.{0} 2 where
  V := fun i ↦ match i with
    | 0 => Fin 3
    | 1 => Fin 4
  finV := fun i ↦ match i with
    | 0 => inferInstance
    | 1 => inferInstance
  graph := fun i ↦ match i with
    | 0 => pathGraph 3
    | 1 => cycleGraph 4
  conn := fun i ↦ match i with
    | 0 => (isTree_pathGraph.mpr (by decide)).connected
    | 1 => connected_cycleGraph_add_one
  bip := fun i ↦ match i with
    | 0 => (isTree_pathGraph.mpr (by decide)).isBipartite
    | 1 => exists_isBipartitePartition_iff.mp ⟨cycle4X, cycle4Y, isBipartitePartition_cycle4⟩
  kind := ![.edgeMagic, .gracefulDifference]
  magicConst := ![4, 0]
  coloring := fun i ↦ match i with
    | 0 => path3MagicLabeling
    | 1 => cycle4GracefulDiffLabeling
  spec := fun i ↦ match i with
    | 0 => path3MagicLabeling_edgeMagic.1.2.1
    | 1 => cycle4GracefulDiffLabeling_spec.1.2.1
  nonTreeIdx := 1
  not_isTree := fun hT ↦ by
    have hcard := hT.card_edgeFinset
    have h4 : (cycleGraph 4).edgeFinset.card = 4 := by
      rw [← edgeSet_ncard_eq_card_edgeFinset (cycleGraph 4), ncard_edgeSet_cycle4]
    simp at hcard
    omega

/-- Positive 2-component witness of `nonlinear_graphic_lattice_exists`,
`InNonLinearGraphicLatticeColoringFor` (`A = 2`, `idx = id`, `mLeaf = ![1, 2]`),
`InNonLinearGraphicLatticeFor`, `InNonLinearGraphicLattice`, and
`shiftOneColoring_isCompoundMultipleMagic` on `exampleCompoundNonTreeBase2`. -/
theorem example_nonlinearGraphicLattice_witness :
    ∃ (W : Type) (_ : Finite W) (G : SimpleGraph W) (F : TotalColoring G)
      (u₀ : ∀ j, exampleCompoundNonTreeBase2.V (id j))
      (dec : ∀ j, DecidableEq (exampleCompoundNonTreeBase2.V (id j)))
      (emb : ∀ j : Fin 2,
        (exampleCompoundNonTreeBase2.graph (id j)).attachPendants
          (@singleVertexCount _ (dec j) (u₀ j) ((![1, 2] : Fin 2 → ℕ) j)) ↪g G),
      InNonLinearGraphicLatticeColoringFor exampleCompoundNonTreeBase2 2 (by decide) id
        (fun j ↦ @singleVertexCount _ (dec j) (u₀ j) ((![1, 2] : Fin 2 → ℕ) j)) G F emb ∧
      InNonLinearGraphicLatticeFor exampleCompoundNonTreeBase2 2 (by decide) id
        (fun j ↦ @singleVertexCount _ (dec j) (u₀ j) ((![1, 2] : Fin 2 → ℕ) j)) G ∧
      InNonLinearGraphicLattice exampleCompoundNonTreeBase2 G ∧
      G.Connected ∧ G.IsBipartite ∧ ¬ G.IsTree ∧
      IsCompoundMultipleMagicColoring false G emb F ∧
      IsCompoundMultipleMagicColoring true G emb (shiftOneColoring G F) := by
  have hConsec : ∀ (s : ℕ) (hs : s + 1 < 2),
      ∃ x : exampleCompoundNonTreeBase2.V (Fin.cast rfl ⟨s, Nat.lt_of_succ_lt hs⟩),
        ∃ y : exampleCompoundNonTreeBase2.V (Fin.cast rfl ⟨s + 1, hs⟩),
          (exampleCompoundNonTreeBase2.coloring (Fin.cast rfl ⟨s, Nat.lt_of_succ_lt hs⟩)).vertex
              x =
            (exampleCompoundNonTreeBase2.coloring (Fin.cast rfl ⟨s + 1, hs⟩)).vertex y := by
    intro s hs
    have hs0 : s = 0 := by omega
    subst hs0
    exact ⟨(1 : Fin 3), (0 : Fin 4), rfl⟩
  obtain ⟨W, hfinW, G, F, u₀, dec, emb, hColFor, hFor, hMem, hConn, hBip, hNotTree, hComp⟩ :=
    nonlinear_graphic_lattice_exists exampleCompoundNonTreeBase2 2 (by decide) id
      ⟨1, rfl⟩ ![1, 2] (fun j ↦ by fin_cases j <;> decide) hConsec
  let _ : Finite W := hfinW
  have hShift : IsCompoundMultipleMagicColoring true G emb (shiftOneColoring G F) := by
    obtain ⟨_, _, fLeaf, cLeaf, hSpec, _, _, _, _, _, _, _, _, _, hPull⟩ := hColFor
    refine shiftOneColoring_isCompoundMultipleMagic hComp fun j ↦ ?_
    refine ⟨exampleCompoundNonTreeBase2.kind (id j), cLeaf j, fun a b h ↦ ?_, fun hfel ↦ ?_⟩
    · have hw := (hSpec j).2.2 a b h
      rw [← hPull j] at hw
      exact hw
    · fin_cases j <;> simp [exampleCompoundNonTreeBase2] at hfel
  exact ⟨W, hfinW, G, F, u₀, dec, emb, hColFor, hFor, hMem, hConn, hBip, hNotTree, hComp, hShift⟩

/-- Concrete `complexDual` witness (`Fact (13)`): `complexCycle4` pairs with its `complexDual`
in a `0`-uniform complement complex graphic matching. -/
theorem example_complexDual_cycle4 :
    ∃ hRealPos : ∀ v ∈ complexCycle4.realSet, (complexCycle4.graph.neighborSet v).Nonempty,
      UniformComplementComplexMatching complexCycle4 (complexDual complexCycle4 hRealPos) 0 := by
  refine ⟨fun v hv ↦ ?_, uniformComplementComplexMatching_complexDual complexCycle4 _⟩
  fin_cases v
  · exact ⟨1, by rw [complexCycle4_graph]; decide⟩
  · exact ⟨0, by rw [complexCycle4_graph]; decide⟩
  · exact ⟨1, by rw [complexCycle4_graph]; decide⟩
  · exact ⟨0, by rw [complexCycle4_graph]; decide⟩

/-- Negative witness verifying that disconnected `completeGraph (Fin 2) ⊕ pathGraph 3` is NOT a
lobster (`IsLobster`), because removing `Set.range Sum.inl` leaves a caterpillar yet the graph
itself is disconnected and not a tree. -/
theorem not_isLobster_disjoint_union :
    ¬ IsLobster ((⊤ : SimpleGraph (Fin 2)) ⊕g pathGraph 3) := by
  rintro ⟨hTree, -⟩
  have hconn := hTree.connected
  obtain ⟨w⟩ := hconn (Sum.inl 0) (Sum.inr 0)
  have hreach : ∀ {a b : Fin 2 ⊕ Fin 3},
      ((⊤ : SimpleGraph (Fin 2)) ⊕g pathGraph 3).Walk a b →
      (∃ u, a = Sum.inl u) → (∃ v, b = Sum.inl v) := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | @cons x y z hxy q' ih =>
      apply ih
      rcases ha with ⟨u, rfl⟩
      rcases y with v | v
      · exact ⟨v, rfl⟩
      · exact False.elim (by cases hxy)
  obtain ⟨v, hv⟩ := hreach w ⟨0, rfl⟩
  cases hv

end LatticeWitnesses

end Papers.arxiv_2205_02477
