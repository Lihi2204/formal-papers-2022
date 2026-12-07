module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renzo Gómez, Juan Gutiérrez, "Path
   eccentricity of graphs", arXiv:2202.02599 (v1), https://arxiv.org/abs/2202.02599. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CactusGraph.Attach
public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.Basic
public import PaperLib.Combinatorics.SimpleGraph.PlanarHamiltonian.Tutte
public import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Blocks
public import PaperLib.Combinatorics.SimpleGraph.Outerplanar.Hamiltonian
public import Papers.arxiv_2202_02599.Defs

/-!
# Longest Paths Versus Central Paths in Cacti, Outerplanar, Planar, and High-Degree Graphs

This module formalizes the planar-hierarchy and connectivity results on `HasCentralLongestPaths`
from Section 4.1 (`longest.tex` lines 82–120) and Section 5 (`remarks.tex` lines 44–50) of Gómez
and Gutiérrez, *Path eccentricity of graphs* (`arXiv:2202.02599v1`). Sections 1–3 and 5 are proved
under standard Lean axioms; Section 4 ($4$-connected planar graphs) invokes Tutte's planar
Hamiltonian megatheorem
(`PaperLib.SimpleGraph.IsWagnerPlanar.tutte_isHamiltonian_of_isVertexConnected_four`).

## Main declarations

- **12-vertex cactus counterexample**: `cactusNonCentralGraph`, `cactusNonCentralGraph_def`,
  `cactusNonCentralGraph_adj`, `isCactus_cactusNonCentralGraph`,
  `connected_cactusNonCentralGraph`, `pathEccent_cactusNonCentralGraph`,
  `IsLongestPath.length_eq_eight_of_cactusNonCentralGraph`,
  `IsLongestPath.walkEccent_eq_three_of_cactusNonCentralGraph`,
  `not_hasCentralLongestPaths_cactusNonCentralGraph`.
- **$2$-connected outerplanar graphs and $2$-connected cacti**:
  `isHamiltonian_of_isOuterplanar_isVertexConnected_two`,
  `hasCentralLongestPaths_of_isOuterplanar_isVertexConnected_two`,
  `pathEccent_eq_zero_of_isOuterplanar_isVertexConnected_two`,
  `isHamiltonian_of_isCactus_isVertexConnected_two`,
  `hasCentralLongestPaths_of_isCactus_isVertexConnected_two`.
- **40-vertex $2$-connected planar counterexample**: `PlanarCounterexampleVert`,
  `planarBiconnectedNonCentralGraph`, `planarBiconnectedNonCentralGraph_def`,
  `connected_planarBiconnectedNonCentralGraph`,
  `isVertexConnected_two_planarBiconnectedNonCentralGraph`,
  `isWagnerPlanar_planarBiconnectedNonCentralGraph`,
  `isKuratowskiPlanar_planarBiconnectedNonCentralGraph`,
  `pathEccent_planarBiconnectedNonCentralGraph`,
  `IsLongestPath.length_eq_thirtyOne_of_planarBiconnectedNonCentralGraph`,
  `IsLongestPath.walkEccent_eq_three_of_planarBiconnectedNonCentralGraph`,
  `not_hasCentralLongestPaths_planarBiconnectedNonCentralGraph`.
- **$4$-connected planar graphs via Tutte's theorem**:
  `hasCentralLongestPaths_of_isWagnerPlanar_isVertexConnected_four`,
  `pathEccent_eq_zero_of_isWagnerPlanar_isVertexConnected_four`,
  `hasCentralLongestPaths_of_isKuratowskiPlanar_isVertexConnected_four`,
  `hasCentralLongestPaths_of_isTopologicallyPlanar_isVertexConnected_four`,
  `hasCentralLongestPaths_of_isStraightLinePlanar_isVertexConnected_four`.
- **Minimum-degree and connectivity threshold via Ore's theorem**:
  `exists_isHamiltonian_walk_of_minDegree_ge_half`,
  `hasCentralLongestPaths_of_minDegree_ge_half`,
  `hasCentralLongestPaths_of_isVertexConnected_ge_half`.

## Source correspondence

- `longest.tex` lines 82–96 (Figure 3(a)): `cactusNonCentralGraph`,
  `isCactus_cactusNonCentralGraph`, `pathEccent_cactusNonCentralGraph`,
  `IsLongestPath.walkEccent_eq_three_of_cactusNonCentralGraph`,
  `not_hasCentralLongestPaths_cactusNonCentralGraph`.
- `longest.tex` lines 98–105 (Sysło 1979; $2$-connected outerplanar graphs and cacti):
  `isHamiltonian_of_isOuterplanar_isVertexConnected_two`,
  `hasCentralLongestPaths_of_isOuterplanar_isVertexConnected_two`,
  `hasCentralLongestPaths_of_isCactus_isVertexConnected_two`.
- `longest.tex` lines 107–116 (Figure 3(b)): `planarBiconnectedNonCentralGraph`,
  `isVertexConnected_two_planarBiconnectedNonCentralGraph`,
  `isWagnerPlanar_planarBiconnectedNonCentralGraph`,
  `pathEccent_planarBiconnectedNonCentralGraph`,
  `IsLongestPath.walkEccent_eq_three_of_planarBiconnectedNonCentralGraph`,
  `not_hasCentralLongestPaths_planarBiconnectedNonCentralGraph`.
- `longest.tex` lines 116–119 (Tutte 1956; $4$-connected planar graphs):
  `hasCentralLongestPaths_of_isWagnerPlanar_isVertexConnected_four`,
  `hasCentralLongestPaths_of_isKuratowskiPlanar_isVertexConnected_four`,
  `hasCentralLongestPaths_of_isTopologicallyPlanar_isVertexConnected_four`,
  `hasCentralLongestPaths_of_isStraightLinePlanar_isVertexConnected_four`.
- `remarks.tex` lines 44–50 (Ore threshold $\delta(G) \ge (n - 1)/2$ and $k^* \le (n - 1)/2$):
  `exists_isHamiltonian_walk_of_minDegree_ge_half`,
  `hasCentralLongestPaths_of_minDegree_ge_half`,
  `hasCentralLongestPaths_of_isVertexConnected_ge_half`.

## Formalization Notes

None in the material formalized in this module.
-/

public section

namespace Papers.arxiv_2202_02599

open SimpleGraph

/-! ### Shared Distance and Component-Partition Helpers -/

section Helpers

private lemma dist_le_one_of_adj {V : Type*} {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    G.dist u v ≤ 1 := by simpa using G.dist_le h.toWalk

private lemma dist_le_two_of_adj {V : Type*} {G : SimpleGraph V} {u w v : V}
    (h1 : G.Adj u w) (h2 : G.Adj w v) : G.dist u v ≤ 2 := by
  simpa using G.dist_le (Walk.cons h1 h2.toWalk)

private lemma dist_le_three_of_adj {V : Type*} {G : SimpleGraph V} {u x y v : V}
    (h1 : G.Adj u x) (h2 : G.Adj x y) (h3 : G.Adj y v) : G.dist u v ≤ 3 := by
  simpa using G.dist_le (Walk.cons h1 (Walk.cons h2 h3.toWalk))

private lemma dist_lower_bound_of_lipschitz {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (f : V → ℕ)
    (hf : ∀ ⦃x y : V⦄, G.Adj x y → f x ≤ f y + 1) (u v : V) :
    f u - f v ≤ G.dist u v := by
  obtain ⟨W, hW⟩ := hconn.exists_walk_length_eq_dist u v
  rw [← hW]
  suffices ∀ {a b : V} (P : G.Walk a b), f a ≤ f b + P.length by
    have hle := this W
    omega
  intro a b P
  induction P with
  | nil => omega
  | cons h _ ih =>
    simp only [Walk.length_cons]
    have hstep := hf h
    omega

private lemma ncard_compl_finset {V : Type*} [Fintype V] (s : Finset V) :
    ((s : Set V)ᶜ).ncard = Fintype.card V - s.card := by
  classical
  rw [← Finset.coe_compl, Set.ncard_coe_finset, Finset.card_compl]

private lemma idx_eq_of_walk {V : Type*} {G : SimpleGraph V} {S : Set V} {m : ℕ}
    (idx : ↑Sᶜ → Fin m) (hadj : ∀ x y : ↑Sᶜ, (G.induce Sᶜ).Adj x y → idx x = idx y)
    {x y : ↑Sᶜ} (p : (G.induce Sᶜ).Walk x y) : idx x = idx y := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hadj _ _ h).trans ih

private def componentEquivOfIdx {V : Type*} {G : SimpleGraph V} {S : Set V} {m : ℕ}
    (idx : ↑Sᶜ → Fin m) (rep : Fin m → ↑Sᶜ) (hrep : ∀ i, idx (rep i) = i)
    (hadj : ∀ x y : ↑Sᶜ, (G.induce Sᶜ).Adj x y → idx x = idx y)
    (hreach : ∀ x : ↑Sᶜ, (G.induce Sᶜ).Reachable x (rep (idx x))) :
    (G.induce Sᶜ).ConnectedComponent ≃ Fin m where
  toFun := ConnectedComponent.lift idx fun _ _ p _ ↦ idx_eq_of_walk idx hadj p
  invFun i := (G.induce Sᶜ).connectedComponentMk (rep i)
  left_inv := ConnectedComponent.ind fun x ↦ ConnectedComponent.sound (hreach x).symm
  right_inv i := hrep i

private lemma mem_supp_componentEquivOfIdx_symm {V : Type*} {G : SimpleGraph V} {S : Set V}
    {m : ℕ} (idx : ↑Sᶜ → Fin m) (rep : Fin m → ↑Sᶜ) (hrep : ∀ i, idx (rep i) = i)
    (hadj : ∀ x y : ↑Sᶜ, (G.induce Sᶜ).Adj x y → idx x = idx y)
    (hreach : ∀ x : ↑Sᶜ, (G.induce Sᶜ).Reachable x (rep (idx x))) (i : Fin m) (x : ↑Sᶜ) :
    x ∈ ((componentEquivOfIdx idx rep hrep hadj hreach).symm i).supp ↔ idx x = i := by
  let e := componentEquivOfIdx idx rep hrep hadj hreach
  rw [ConnectedComponent.mem_supp_iff, ← e.apply_eq_iff_eq, e.apply_symm_apply]
  rfl

private lemma exists_unhit_component_fin {V : Type*} [Finite V] {G : SimpleGraph V} {S : Set V}
    {m : ℕ} (e : (G.induce Sᶜ).ConnectedComponent ≃ Fin m) (hm : S.ncard + 2 ≤ m)
    {u v : V} {P : G.Walk u v} (hP : P.IsPath) :
    ∃ i : Fin m, e.symm i ∉ hitComponents S P := by
  by_contra hall
  push Not at hall
  have huniv : hitComponents S P = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun C ↦ e.symm_apply_apply C ▸ hall (e C)
  have hle := ncard_hitComponents_le_ncard_add_one S hP
  rw [huniv, Set.ncard_univ, Nat.card_congr e, Nat.card_fin] at hle
  omega

private lemma subset_compl_of_notMem_hitComponents {V : Type*} {G : SimpleGraph V} {S : Set V}
    {C : (G.induce Sᶜ).ConnectedComponent} {A : Set V}
    (hA : ∀ z ∈ A, ∃ hz : z ∉ S, (⟨z, hz⟩ : ↑Sᶜ) ∈ C.supp)
    {u v : V} {P : G.Walk u v} (hnot : C ∉ hitComponents S P) :
    walkVertSet P ⊆ Aᶜ := fun z hzP hzA ↦
  let ⟨hzS, hzC⟩ := hA z hzA
  hnot ⟨⟨z, hzS⟩, hzC, mem_walkVertSet.mp hzP⟩

end Helpers

/-! ### 1. Twelve-Vertex Cactus Counterexample -/

section CactusCounterexample

/-- Twelve-vertex cactus graph consisting of two $5$-cycles ($0 - 4 - 5 - 6 - 7 - 0$ and
$0 - 8 - 9 - 10 - 11 - 0$) and a $3$-edge path ($0 - 1 - 2 - 3$) sharing the single cut-vertex `0`,
showing that longest paths in a cactus graph need not be central paths. -/
@[expose] def cactusNonCentralGraph : SimpleGraph (Fin 12) where
  Adj u v :=
    ((u = 0 ∧ (v = 1 ∨ v = 4 ∨ v = 7 ∨ v = 8 ∨ v = 11)) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
      (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 7) ∨
      (u = 8 ∧ v = 9) ∨ (u = 9 ∧ v = 10) ∨ (u = 10 ∧ v = 11)) ∨
    ((v = 0 ∧ (u = 1 ∨ u = 4 ∨ u = 7 ∨ u = 8 ∨ u = 11)) ∨ (v = 1 ∧ u = 2) ∨ (v = 2 ∧ u = 3) ∨
      (v = 4 ∧ u = 5) ∨ (v = 5 ∧ u = 6) ∨ (v = 6 ∧ u = 7) ∨
      (v = 8 ∧ u = 9) ∨ (v = 9 ∧ u = 10) ∨ (v = 10 ∧ u = 11))
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨by decide⟩

/-- Definitional expansion of `cactusNonCentralGraph`. -/
theorem cactusNonCentralGraph_def :
    cactusNonCentralGraph = SimpleGraph.mk
      (fun u v : Fin 12 ↦
        ((u = 0 ∧ (v = 1 ∨ v = 4 ∨ v = 7 ∨ v = 8 ∨ v = 11)) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
          (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 7) ∨
          (u = 8 ∧ v = 9) ∨ (u = 9 ∧ v = 10) ∨ (u = 10 ∧ v = 11)) ∨
        ((v = 0 ∧ (u = 1 ∨ u = 4 ∨ u = 7 ∨ u = 8 ∨ u = 11)) ∨ (v = 1 ∧ u = 2) ∨ (v = 2 ∧ u = 3) ∨
          (v = 4 ∧ u = 5) ∨ (v = 5 ∧ u = 6) ∨ (v = 6 ∧ u = 7) ∨
          (v = 8 ∧ u = 9) ∨ (v = 9 ∧ u = 10) ∨ (v = 10 ∧ u = 11)))
      ⟨fun _ _ h ↦ h.symm⟩ ⟨by decide⟩ := rfl

/-- Adjacency characterization of `cactusNonCentralGraph`. -/
@[simp, grind =]
theorem cactusNonCentralGraph_adj (u v : Fin 12) :
    cactusNonCentralGraph.Adj u v ↔
      ((u = 0 ∧ (v = 1 ∨ v = 4 ∨ v = 7 ∨ v = 8 ∨ v = 11)) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
        (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 6) ∨ (u = 6 ∧ v = 7) ∨
        (u = 8 ∧ v = 9) ∨ (u = 9 ∧ v = 10) ∨ (u = 10 ∧ v = 11)) ∨
      ((v = 0 ∧ (u = 1 ∨ u = 4 ∨ u = 7 ∨ u = 8 ∨ u = 11)) ∨ (v = 1 ∧ u = 2) ∨ (v = 2 ∧ u = 3) ∨
        (v = 4 ∧ u = 5) ∨ (v = 5 ∧ u = 6) ∨ (v = 6 ∧ u = 7) ∨
        (v = 8 ∧ u = 9) ∨ (v = 9 ∧ u = 10) ∨ (v = 10 ∧ u = 11)) := Iff.rfl

/-- Decidable adjacency instance for `cactusNonCentralGraph`. -/
instance instDecidableRelCactusNonCentralGraphAdj : DecidableRel cactusNonCentralGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (cactusNonCentralGraph_adj u v).symm

private def attachPentagonIso {V : Type*} (G : SimpleGraph V) (v₀ : V) :
    (attachGraph G v₀ ({0, 3} : Set (Fin 4)) (pathGraph 4)).induce
      (attachRightSet v₀ (Fin 4)) ≃g cycleGraph 5 where
  toFun x := Sum.elim (fun _ ↦ 0) Fin.succ x.1
  invFun := Fin.cases ⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩
    (fun i ↦ ⟨Sum.inr i, mem_attachRightSet_inr v₀ i⟩)
  left_inv := by
    rintro ⟨y | i, hx⟩
    · obtain rfl := ((mem_attachRightSet_inl v₀ y).mp hx).symm; rfl
    · rfl
  right_inv j := by fin_cases j <;> rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨x | i, ha⟩ <;> rcases b with ⟨y | j, hb⟩
    · obtain rfl := ((mem_attachRightSet_inl v₀ x).mp ha).symm
      obtain rfl := ((mem_attachRightSet_inl v₀ y).mp hb).symm; simp
    · obtain rfl := ((mem_attachRightSet_inl v₀ x).mp ha).symm
      fin_cases j <;> simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, comap_adj,
        Function.Embedding.subtype_apply, attachGraph_adj_inl_inr, Set.mem_insert_iff,
        Set.mem_singleton_iff] <;> decide
    · obtain rfl := ((mem_attachRightSet_inl v₀ y).mp hb).symm
      fin_cases i <;> simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, comap_adj,
        Function.Embedding.subtype_apply, attachGraph_adj_inr_inl, Set.mem_insert_iff,
        Set.mem_singleton_iff] <;> decide
    · fin_cases i <;> fin_cases j <;> simp only [Equiv.coe_fn_mk, Sum.elim_inr, comap_adj,
        Function.Embedding.subtype_apply, attachGraph_adj_inr_inr] <;> decide

private abbrev cactusAttachModel : SimpleGraph ((Fin 4 ⊕ Fin 4) ⊕ Fin 4) :=
  attachGraph (attachGraph (pathGraph 4) 0 ({0, 3} : Set (Fin 4)) (pathGraph 4))
    (Sum.inl 0) ({0, 3} : Set (Fin 4)) (pathGraph 4)

private def cactusNonCentralToAttachIso : cactusNonCentralGraph ≃g cactusAttachModel where
  toFun i :=
    if h1 : i.val < 4 then Sum.inl (Sum.inl ⟨i.val, h1⟩)
    else if h2 : i.val < 8 then Sum.inl (Sum.inr ⟨i.val - 4, by omega⟩)
    else Sum.inr ⟨i.val - 8, by omega⟩
  invFun
    | Sum.inl (Sum.inl a) => ⟨a.val, by omega⟩
    | Sum.inl (Sum.inr b) => ⟨b.val + 4, by omega⟩
    | Sum.inr c => ⟨c.val + 8, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with (a | b) | c <;> [fin_cases a; fin_cases b; fin_cases c] <;> rfl
  map_rel_iff' {u v} := by revert u v; decide

/-- `cactusNonCentralGraph` is a cactus graph. -/
theorem isCactus_cactusNonCentralGraph : cactusNonCentralGraph.IsCactus := by
  have h0 : (pathGraph 4).IsCactus := (isTree_pathGraph_add_one 3).isCactus
  have h1 : (attachGraph (pathGraph 4) 0 ({0, 3} : Set (Fin 4)) (pathGraph 4)).IsCactus :=
    h0.attachGraph_of_iso_cycleGraph (by omega) ⟨attachPentagonIso (pathGraph 4) 0⟩
  have h2 : cactusAttachModel.IsCactus :=
    h1.attachGraph_of_iso_cycleGraph (by omega) ⟨attachPentagonIso _ (Sum.inl 0)⟩
  exact cactusNonCentralToAttachIso.isCactus_iff.mp h2

/-- `cactusNonCentralGraph` is connected. -/
theorem connected_cactusNonCentralGraph : cactusNonCentralGraph.Connected :=
  isCactus_cactusNonCentralGraph.1

private def cactusDistZero : Fin 12 → ℕ := ![0, 1, 2, 3, 1, 2, 2, 1, 1, 2, 2, 1]

private lemma le_dist_zero_cactus (u : Fin 12) :
    cactusDistZero u ≤ cactusNonCentralGraph.dist u 0 := by
  have hlip : ∀ ⦃x y : Fin 12⦄, cactusNonCentralGraph.Adj x y →
      cactusDistZero x ≤ cactusDistZero y + 1 := by decide
  simpa [cactusDistZero] using
    dist_lower_bound_of_lipschitz connected_cactusNonCentralGraph cactusDistZero hlip u 0

private lemma dist_zero_cactus_le (u : Fin 12) : cactusNonCentralGraph.dist u 0 ≤ 3 := by
  have cadj (a b : Fin 12) (h : cactusNonCentralGraph.Adj a b) := h
  fin_cases u <;> dsimp only
  · simp
  · exact (dist_le_one_of_adj (cadj 1 0 (by decide))).trans (by omega)
  · exact (dist_le_two_of_adj (cadj 2 1 (by decide)) (cadj 1 0 (by decide))).trans (by omega)
  · exact dist_le_three_of_adj (cadj 3 2 (by decide)) (cadj 2 1 (by decide)) (cadj 1 0 (by decide))
  · exact (dist_le_one_of_adj (cadj 4 0 (by decide))).trans (by omega)
  · exact (dist_le_two_of_adj (cadj 5 4 (by decide)) (cadj 4 0 (by decide))).trans (by omega)
  · exact (dist_le_two_of_adj (cadj 6 7 (by decide)) (cadj 7 0 (by decide))).trans (by omega)
  · exact (dist_le_one_of_adj (cadj 7 0 (by decide))).trans (by omega)
  · exact (dist_le_one_of_adj (cadj 8 0 (by decide))).trans (by omega)
  · exact (dist_le_two_of_adj (cadj 9 8 (by decide)) (cadj 8 0 (by decide))).trans (by omega)
  · exact (dist_le_two_of_adj (cadj 10 11 (by decide)) (cadj 11 0 (by decide))).trans (by omega)
  · exact (dist_le_one_of_adj (cadj 11 0 (by decide))).trans (by omega)

private abbrev cactusCutSet : Set (Fin 12) := {0}

private def cactusCompIdx (x : ↑cactusCutSetᶜ) : Fin 3 :=
  if x.1.val < 4 then 0 else if x.1.val < 8 then 1 else 2

private def cactusCompRep : Fin 3 → ↑cactusCutSetᶜ
  | 0 => ⟨1, by simp⟩
  | 1 => ⟨4, by simp⟩
  | 2 => ⟨8, by simp⟩

private lemma cactusCompIdx_adj (x y : ↑cactusCutSetᶜ)
    (h : (cactusNonCentralGraph.induce cactusCutSetᶜ).Adj x y) :
    cactusCompIdx x = cactusCompIdx y := by
  rcases x with ⟨u, hu⟩; rcases y with ⟨v, hv⟩
  change cactusNonCentralGraph.Adj u v at h
  change (if u.val < 4 then (0 : Fin 3) else if u.val < 8 then 1 else 2) =
    (if v.val < 4 then 0 else if v.val < 8 then 1 else 2)
  have hu0 : u ≠ 0 := hu; have hv0 : v ≠ 0 := hv
  clear hu hv; revert u v h hu0 hv0; decide

private lemma cactusCompIdx_reach (x : ↑cactusCutSetᶜ) :
    (cactusNonCentralGraph.induce cactusCutSetᶜ).Reachable x (cactusCompRep (cactusCompIdx x)) := by
  have adjH (a b : Fin 12) (ha : a ∈ cactusCutSetᶜ) (hb : b ∈ cactusCutSetᶜ)
      (h : cactusNonCentralGraph.Adj a b) :
      (cactusNonCentralGraph.induce cactusCutSetᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := Adj.reachable h
  rcases x with ⟨u, hu⟩
  fin_cases u
  · exact absurd rfl hu
  · exact Reachable.rfl
  · exact adjH 2 1 hu (by simp) (by decide)
  · exact (adjH 3 2 hu (by simp) (by decide)).trans (adjH 2 1 (by simp) (by simp) (by decide))
  · exact Reachable.rfl
  · exact adjH 5 4 hu (by simp) (by decide)
  · exact (adjH 6 5 hu (by simp) (by decide)).trans (adjH 5 4 (by simp) (by simp) (by decide))
  · exact (adjH 7 6 hu (by simp) (by decide)).trans
      ((adjH 6 5 (by simp) (by simp) (by decide)).trans (adjH 5 4 (by simp) (by simp) (by decide)))
  · exact Reachable.rfl
  · exact adjH 9 8 hu (by simp) (by decide)
  · exact (adjH 10 9 hu (by simp) (by decide)).trans (adjH 9 8 (by simp) (by simp) (by decide))
  · exact (adjH 11 10 hu (by simp) (by decide)).trans
      ((adjH 10 9 (by simp) (by simp) (by decide)).trans (adjH 9 8 (by simp) (by simp) (by decide)))

private def cactusCompEquiv :
    (cactusNonCentralGraph.induce cactusCutSetᶜ).ConnectedComponent ≃ Fin 3 :=
  componentEquivOfIdx cactusCompIdx cactusCompRep (fun i ↦ by fin_cases i <;> rfl)
    cactusCompIdx_adj cactusCompIdx_reach

private lemma mem_cactusComp_supp (i : Fin 3) (x : ↑cactusCutSetᶜ) :
    x ∈ (cactusCompEquiv.symm i).supp ↔ cactusCompIdx x = i :=
  mem_supp_componentEquivOfIdx_symm cactusCompIdx cactusCompRep (fun j ↦ by fin_cases j <;> rfl)
    cactusCompIdx_adj cactusCompIdx_reach i x

/-- The path eccentricity of `cactusNonCentralGraph` equals `2`. -/
theorem pathEccent_cactusNonCentralGraph : pathEccent cactusNonCentralGraph = 2 := by
  have cadj (a b : Fin 12) (h : cactusNonCentralGraph.Adj a b) := h
  apply le_antisymm
  · rw [pathEccent_le_iff]
    let Q : cactusNonCentralGraph.Walk 1 7 :=
      Walk.cons (cadj 1 0 (by decide)) (Walk.cons (cadj 0 4 (by decide))
        (Walk.cons (cadj 4 5 (by decide)) (Walk.cons (cadj 5 6 (by decide))
          (Walk.cons (cadj 6 7 (by decide)) Walk.nil))))
    refine ⟨1, 7, Q, by simp [Q, Walk.cons_isPath_iff], ?_⟩
    rw [walkEccent_le_iff_exists_mem]
    intro w; fin_cases w <;> dsimp only
    · exact ⟨0, by simp [Q], by simp⟩
    · exact ⟨1, by simp [Q], by simp⟩
    · exact ⟨1, by simp [Q], (dist_le_one_of_adj (cadj 2 1 (by decide))).trans (by omega)⟩
    · exact ⟨1, by simp [Q], dist_le_two_of_adj (cadj 3 2 (by decide)) (cadj 2 1 (by decide))⟩
    · exact ⟨4, by simp [Q], by simp⟩
    · exact ⟨5, by simp [Q], by simp⟩
    · exact ⟨6, by simp [Q], by simp⟩
    · exact ⟨7, by simp [Q], by simp⟩
    · exact ⟨0, by simp [Q], (dist_le_one_of_adj (cadj 8 0 (by decide))).trans (by omega)⟩
    · exact ⟨0, by simp [Q], dist_le_two_of_adj (cadj 9 8 (by decide)) (cadj 8 0 (by decide))⟩
    · exact ⟨0, by simp [Q], dist_le_two_of_adj (cadj 10 11 (by decide)) (cadj 11 0 (by decide))⟩
    · exact ⟨0, by simp [Q], (dist_le_one_of_adj (cadj 11 0 (by decide))).trans (by omega)⟩
  · have hS : cactusCutSet.ncard + 2 ≤
        Nat.card (cactusNonCentralGraph.induce cactusCutSetᶜ).ConnectedComponent := by
      rw [Set.ncard_singleton 0, Nat.card_congr cactusCompEquiv, Nat.card_fin]
    refine le_pathEccent_of_forall_compEccent connected_cactusNonCentralGraph hS fun C ↦ ?_
    obtain ⟨i, rfl⟩ : ∃ i : Fin 3, cactusCompEquiv.symm i = C :=
      ⟨cactusCompEquiv C, cactusCompEquiv.symm_apply_apply C⟩
    rw [le_compEccent_iff]
    fin_cases i
    · refine ⟨⟨3, by simp⟩, (mem_cactusComp_supp 0 _).mpr rfl, ?_⟩
      rw [distToSet_singleton]
      exact (by decide : 2 ≤ cactusDistZero 3).trans (le_dist_zero_cactus 3)
    · refine ⟨⟨5, by simp⟩, (mem_cactusComp_supp 1 _).mpr rfl, ?_⟩
      rw [distToSet_singleton]
      exact (by decide : 2 ≤ cactusDistZero 5).trans (le_dist_zero_cactus 5)
    · refine ⟨⟨9, by simp⟩, (mem_cactusComp_supp 2 _).mpr rfl, ?_⟩
      rw [distToSet_singleton]
      exact (by decide : 2 ≤ cactusDistZero 9).trans (le_dist_zero_cactus 9)

private def cactusLongestWitness : cactusNonCentralGraph.Walk 4 11 :=
  Walk.cons (by decide : cactusNonCentralGraph.Adj 4 5)
    (Walk.cons (by decide : cactusNonCentralGraph.Adj 5 6)
      (Walk.cons (by decide : cactusNonCentralGraph.Adj 6 7)
        (Walk.cons (by decide : cactusNonCentralGraph.Adj 7 0)
          (Walk.cons (by decide : cactusNonCentralGraph.Adj 0 8)
            (Walk.cons (by decide : cactusNonCentralGraph.Adj 8 9)
              (Walk.cons (by decide : cactusNonCentralGraph.Adj 9 10)
                (Walk.cons (by decide : cactusNonCentralGraph.Adj 10 11) Walk.nil)))))))

private lemma isPath_cactusLongestWitness : cactusLongestWitness.IsPath := by
  simp [cactusLongestWitness, Walk.cons_isPath_iff]

private lemma cactus_path_length_le_and_unhit {u v : Fin 12} {P : cactusNonCentralGraph.Walk u v}
    (hP : P.IsPath) :
    P.length ≤ 8 ∧
      (8 ≤ P.length → cactusCompEquiv.symm 0 ∉ hitComponents cactusCutSet P ∧
        walkVertSet P ⊆ (({1, 2, 3} : Finset (Fin 12)) : Set (Fin 12))ᶜ) := by
  have hm : cactusCutSet.ncard + 2 ≤ 3 := by rw [Set.ncard_singleton 0]
  obtain ⟨i, hi⟩ := exists_unhit_component_fin cactusCompEquiv hm hP
  have hcardP := ncard_walkVertSet_of_isPath hP
  have bound_of (s : Finset (Fin 12)) (j : Fin 3)
      (hs : ∀ z ∈ s, ∃ hz : z ∉ cactusCutSet, cactusCompIdx ⟨z, hz⟩ = j)
      (hj : cactusCompEquiv.symm j ∉ hitComponents cactusCutSet P) :
      walkVertSet P ⊆ (s : Set (Fin 12))ᶜ ∧ P.length + 1 ≤ 12 - s.card := by
    have hsub := subset_compl_of_notMem_hitComponents
      (fun z hz ↦ let ⟨hzS, hzj⟩ := hs z hz; ⟨hzS, (mem_cactusComp_supp j _).mpr hzj⟩) hj
    have hle := Set.ncard_le_ncard hsub
    rw [ncard_compl_finset, Fintype.card_fin] at hle
    exact ⟨hsub, by omega⟩
  fin_cases i
  · obtain ⟨hsub, hle⟩ := bound_of {1, 2, 3} 0
      (by intro z hz; fin_cases hz <;> exact ⟨by simp, rfl⟩) hi
    have hc : ({1, 2, 3} : Finset (Fin 12)).card = 3 := by decide
    exact ⟨by omega, fun _ ↦ ⟨hi, hsub⟩⟩
  · obtain ⟨_, hle⟩ := bound_of {4, 5, 6, 7} 1
      (by intro z hz; fin_cases hz <;> exact ⟨by simp, rfl⟩) hi
    have hc : ({4, 5, 6, 7} : Finset (Fin 12)).card = 4 := by decide
    omega
  · obtain ⟨_, hle⟩ := bound_of {8, 9, 10, 11} 2
      (by intro z hz; fin_cases hz <;> exact ⟨by simp, rfl⟩) hi
    have hc : ({8, 9, 10, 11} : Finset (Fin 12)).card = 4 := by decide
    omega

/-- Every longest path in `cactusNonCentralGraph` has length `8` ($9$ vertices). -/
theorem IsLongestPath.length_eq_eight_of_cactusNonCentralGraph {u v : Fin 12}
    {P : cactusNonCentralGraph.Walk u v} (hP : IsLongestPath cactusNonCentralGraph P) :
    P.length = 8 := by
  rw [isLongestPath_iff] at hP
  have hle := (cactus_path_length_le_and_unhit hP.1).1
  have hge : 8 ≤ P.length := hP.2 4 11 cactusLongestWitness isPath_cactusLongestWitness
  omega

/-- Every longest path in `cactusNonCentralGraph` has walk eccentricity `3`. -/
theorem IsLongestPath.walkEccent_eq_three_of_cactusNonCentralGraph {u v : Fin 12}
    {P : cactusNonCentralGraph.Walk u v} (hP : IsLongestPath cactusNonCentralGraph P) :
    walkEccent cactusNonCentralGraph P = 3 := by
  have hlen := hP.length_eq_eight_of_cactusNonCentralGraph
  rw [isLongestPath_iff] at hP
  obtain ⟨hnot0, hsub⟩ := (cactus_path_length_le_and_unhit hP.1).2 hlen.ge
  apply le_antisymm
  · have hnc : ((({1, 2, 3} : Finset (Fin 12)) : Set (Fin 12))ᶜ).ncard = 9 := by
      rw [ncard_compl_finset]; decide
    have heq_set : walkVertSet P = (({1, 2, 3} : Finset (Fin 12)) : Set (Fin 12))ᶜ :=
      Set.eq_of_subset_of_ncard_le hsub (by rw [ncard_walkVertSet_of_isPath hP.1, hlen, hnc])
    have h0_mem : (0 : Fin 12) ∈ P.support := by rw [← mem_walkVertSet, heq_set]; simp
    rw [walkEccent_le_iff_exists_mem]
    exact fun w ↦ ⟨0, h0_mem, dist_zero_cactus_le w⟩
  · have hcomp : 3 ≤ compEccent cactusNonCentralGraph cactusCutSet (cactusCompEquiv.symm 0) := by
      rw [le_compEccent_iff]
      refine ⟨⟨3, by simp⟩, (mem_cactusComp_supp 0 _).mpr rfl, ?_⟩
      rw [distToSet_singleton]
      exact le_dist_zero_cactus 3
    exact hcomp.trans
      (compEccent_le_walkEccent_of_disjoint connected_cactusNonCentralGraph P hnot0)

/-- Not every longest path in `cactusNonCentralGraph` is a central path. -/
theorem not_hasCentralLongestPaths_cactusNonCentralGraph :
    ¬ HasCentralLongestPaths cactusNonCentralGraph := by
  intro hcentral
  have hlong : IsLongestPath cactusNonCentralGraph cactusLongestWitness :=
    isLongestPath_iff.mpr ⟨isPath_cactusLongestWitness,
      fun _ _ _ hQ ↦ (cactus_path_length_le_and_unhit hQ).1⟩
  have hcent := hcentral cactusLongestWitness hlong
  have hecc := hlong.walkEccent_eq_three_of_cactusNonCentralGraph
  rw [isCentralPath_iff, pathEccent_cactusNonCentralGraph] at hcent
  omega

end CactusCounterexample

/-! ### 2. $2$-Connected Outerplanar Graphs and $2$-Connected Cacti -/

section OuterplanarAndCactus

/-- **Sysło's theorem**: every finite $2$-vertex-connected outerplanar simple graph is
Hamiltonian. -/
theorem isHamiltonian_of_isOuterplanar_isVertexConnected_two {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} (hO : G.IsOuterplanar) (h2 : G.IsVertexConnected 2) :
    G.IsHamiltonian := by
  have hm3_nat : 3 ≤ Nat.card V := h2.add_one_le_natCard
  have hcard_eq : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hm3 : 3 ≤ Fintype.card V := hcard_eq ▸ hm3_nat
  obtain ⟨v₀⟩ := h2.nonempty
  obtain ⟨e, _, hNI, hclose⟩ := hO.exists_noncrossingInterval_equiv_of_isVertexConnected h2 v₀
  rw [isNoncrossingInterval_iff] at hNI
  have hstep : ∀ a b : Fin (Nat.card V), (b - a).val = 1 →
      (G.comap e.toEmbedding).Adj a b := fun a b hsub ↦ by
    by_cases hle : a ≤ b
    · have hb : b.val = a.val + 1 := by rw [Fin.sub_val_of_le hle] at hsub; omega
      have ha_lt : a.val + 1 < Nat.card V := hb ▸ b.isLt
      exact (Fin.ext hb : b = ⟨a.val + 1, ha_lt⟩) ▸ hNI.2.2 a ha_lt
    · have hlt : b.val < a.val := Nat.lt_of_not_ge hle
      rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega : Nat.card V - a.val + b.val < Nat.card V)]
        at hsub
      have ha_eq : a = ⟨Nat.card V - 1, by omega⟩ := by apply Fin.ext; dsimp; omega
      have hb_eq : b = ⟨0, by omega⟩ := by apply Fin.ext; dsimp; omega
      exact ha_eq ▸ hb_eq ▸ hclose.symm
  have hcont : cycleGraph (Nat.card V) ⊑ G :=
    ⟨{ toHom :=
        { toFun := e
          map_rel' := @fun i j hij ↦ by
            rw [cycleGraph_adj'] at hij
            exact hij.elim (fun h1 ↦ (hstep j i h1).symm) (hstep i j) }
       injective' := e.injective }⟩
  exact (isHamiltonian_iff_cycleGraph_isContained hm3).mpr (hcard_eq ▸ hcont)

/-- Every finite $2$-vertex-connected outerplanar simple graph has path eccentricity `0`. -/
theorem pathEccent_eq_zero_of_isOuterplanar_isVertexConnected_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hO : G.IsOuterplanar) (h2 : G.IsVertexConnected 2) :
    pathEccent G = 0 := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hH := isHamiltonian_of_isOuterplanar_isVertexConnected_two hO h2
  exact (pathEccent_eq_zero_iff hH.connected).mpr (exists_isHamiltonian_walk_of_isHamiltonian hH)

/-- Every finite $2$-vertex-connected outerplanar simple graph satisfies
`HasCentralLongestPaths`. -/
theorem hasCentralLongestPaths_of_isOuterplanar_isVertexConnected_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hO : G.IsOuterplanar) (h2 : G.IsVertexConnected 2) :
    HasCentralLongestPaths G := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  exact hasCentralLongestPaths_of_isHamiltonian
    (isHamiltonian_of_isOuterplanar_isVertexConnected_two hO h2)

/-- Every finite $2$-vertex-connected cactus graph is Hamiltonian. -/
theorem isHamiltonian_of_isCactus_isVertexConnected_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hC : G.IsCactus) (h2 : G.IsVertexConnected 2) :
    G.IsHamiltonian :=
  isHamiltonian_of_isOuterplanar_isVertexConnected_two hC.isOuterplanar h2

/-- Every finite $2$-vertex-connected cactus graph satisfies `HasCentralLongestPaths`. -/
theorem hasCentralLongestPaths_of_isCactus_isVertexConnected_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hC : G.IsCactus) (h2 : G.IsVertexConnected 2) :
    HasCentralLongestPaths G :=
  hasCentralLongestPaths_of_isOuterplanar_isVertexConnected_two hC.isOuterplanar h2

end OuterplanarAndCactus

/-! ### 3. Forty-Vertex $2$-Connected Planar Counterexample -/

section PlanarBiconnectedCounterexample

/-- Forty-vertex carrier `Fin 2 ⊕ ((Fin 3 × Fin 10) ⊕ Fin 8)` consisting of two separator vertices
(`Sum.inl 0`, `Sum.inl 1`), three $10$-vertex path components (`Sum.inr (Sum.inl (r, i))`), and an
$8$-cycle component (`Sum.inr (Sum.inr w)`). -/
abbrev PlanarCounterexampleVert : Type := Fin 2 ⊕ ((Fin 3 × Fin 10) ⊕ Fin 8)

/-- Forty-vertex $2$-vertex-connected planar graph whose deletion of `{Sum.inl 0, Sum.inl 1}`
leaves three $10$-vertex paths and one $8$-cycle, witnessing that $2$-connected planar graphs need
not satisfy `HasCentralLongestPaths`. -/
@[expose] def planarBiconnectedNonCentralGraph : SimpleGraph PlanarCounterexampleVert where
  Adj
    | Sum.inl _, Sum.inl _ => False
    | Sum.inl x, Sum.inr (Sum.inl (_, i)) =>
        (x = 0 ∧ (i = 0 ∨ i = 3 ∨ i = 6 ∨ i = 9)) ∨ (x = 1 ∧ i = 9)
    | Sum.inr (Sum.inl (_, i)), Sum.inl x =>
        (x = 0 ∧ (i = 0 ∨ i = 3 ∨ i = 6 ∨ i = 9)) ∨ (x = 1 ∧ i = 9)
    | Sum.inl x, Sum.inr (Sum.inr w) => (x = 0 ∧ w = 0) ∨ (x = 1 ∧ w = 4)
    | Sum.inr (Sum.inr w), Sum.inl x => (x = 0 ∧ w = 0) ∨ (x = 1 ∧ w = 4)
    | Sum.inr (Sum.inl (r, i)), Sum.inr (Sum.inl (r', j)) => r = r' ∧ (pathGraph 10).Adj i j
    | Sum.inr (Sum.inr w), Sum.inr (Sum.inr w') => (cycleGraph 8).Adj w w'
    | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => False
    | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => False
  symm := ⟨by rintro (x | (⟨r, i⟩ | w)) (y | (⟨r', j⟩ | w')) h <;> simp_all [adj_comm]⟩
  loopless := ⟨by
    rintro (x | (⟨r, i⟩ | w)) h
    · exact h
    · exact (pathGraph 10).irrefl h.2
    · exact (cycleGraph 8).irrefl h⟩

/-- Definitional characterization of adjacency in `planarBiconnectedNonCentralGraph`. -/
theorem planarBiconnectedNonCentralGraph_def (a b : PlanarCounterexampleVert) :
    planarBiconnectedNonCentralGraph.Adj a b ↔
      match a, b with
      | Sum.inl _, Sum.inl _ => False
      | Sum.inl x, Sum.inr (Sum.inl (_, i)) =>
          (x = 0 ∧ (i = 0 ∨ i = 3 ∨ i = 6 ∨ i = 9)) ∨ (x = 1 ∧ i = 9)
      | Sum.inr (Sum.inl (_, i)), Sum.inl x =>
          (x = 0 ∧ (i = 0 ∨ i = 3 ∨ i = 6 ∨ i = 9)) ∨ (x = 1 ∧ i = 9)
      | Sum.inl x, Sum.inr (Sum.inr w) => (x = 0 ∧ w = 0) ∨ (x = 1 ∧ w = 4)
      | Sum.inr (Sum.inr w), Sum.inl x => (x = 0 ∧ w = 0) ∨ (x = 1 ∧ w = 4)
      | Sum.inr (Sum.inl (r, i)), Sum.inr (Sum.inl (r', j)) => r = r' ∧ (pathGraph 10).Adj i j
      | Sum.inr (Sum.inr w), Sum.inr (Sum.inr w') => (cycleGraph 8).Adj w w'
      | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => False
      | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => False := by
  rcases a with x | (p | w) <;> rcases b with y | (q | w') <;> rfl

@[simp] theorem planarBiconnected_adj_inl_inl (x y : Fin 2) :
    ¬ planarBiconnectedNonCentralGraph.Adj (Sum.inl x) (Sum.inl y) := id

@[simp, grind =] theorem planarBiconnected_adj_inl_path (x : Fin 2) (r : Fin 3) (i : Fin 10) :
    planarBiconnectedNonCentralGraph.Adj (Sum.inl x) (Sum.inr (Sum.inl (r, i))) ↔
      (x = 0 ∧ (i = 0 ∨ i = 3 ∨ i = 6 ∨ i = 9)) ∨ (x = 1 ∧ i = 9) := Iff.rfl

@[simp, grind =] theorem planarBiconnected_adj_path_inl (r : Fin 3) (i : Fin 10) (x : Fin 2) :
    planarBiconnectedNonCentralGraph.Adj (Sum.inr (Sum.inl (r, i))) (Sum.inl x) ↔
      (x = 0 ∧ (i = 0 ∨ i = 3 ∨ i = 6 ∨ i = 9)) ∨ (x = 1 ∧ i = 9) := Iff.rfl

@[simp, grind =] theorem planarBiconnected_adj_inl_cycle (x : Fin 2) (w : Fin 8) :
    planarBiconnectedNonCentralGraph.Adj (Sum.inl x) (Sum.inr (Sum.inr w)) ↔
      (x = 0 ∧ w = 0) ∨ (x = 1 ∧ w = 4) := Iff.rfl

@[simp, grind =] theorem planarBiconnected_adj_cycle_inl (w : Fin 8) (x : Fin 2) :
    planarBiconnectedNonCentralGraph.Adj (Sum.inr (Sum.inr w)) (Sum.inl x) ↔
      (x = 0 ∧ w = 0) ∨ (x = 1 ∧ w = 4) := Iff.rfl

@[simp, grind =] theorem planarBiconnected_adj_path_path (r r' : Fin 3) (i j : Fin 10) :
    planarBiconnectedNonCentralGraph.Adj (Sum.inr (Sum.inl (r, i))) (Sum.inr (Sum.inl (r', j))) ↔
      r = r' ∧ (pathGraph 10).Adj i j := Iff.rfl

@[simp, grind =] theorem planarBiconnected_adj_cycle_cycle (w w' : Fin 8) :
    planarBiconnectedNonCentralGraph.Adj (Sum.inr (Sum.inr w)) (Sum.inr (Sum.inr w')) ↔
      (cycleGraph 8).Adj w w' := Iff.rfl

@[simp] theorem planarBiconnected_adj_path_cycle (p : Fin 3 × Fin 10) (w : Fin 8) :
    ¬ planarBiconnectedNonCentralGraph.Adj (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inr w)) := id

@[simp] theorem planarBiconnected_adj_cycle_path (w : Fin 8) (p : Fin 3 × Fin 10) :
    ¬ planarBiconnectedNonCentralGraph.Adj (Sum.inr (Sum.inr w)) (Sum.inr (Sum.inl p)) := id

/-- Decidable adjacency instance for `planarBiconnectedNonCentralGraph`. -/
instance instDecidableRelPlanarBiconnectedAdj :
    DecidableRel planarBiconnectedNonCentralGraph.Adj := fun a b ↦ by
  rcases a with x | (⟨r, i⟩ | w) <;> rcases b with y | (⟨r', j⟩ | w')
  · exact isFalse id
  · exact inferInstanceAs (Decidable ((x = 0 ∧ _) ∨ (x = 1 ∧ _)))
  · exact inferInstanceAs (Decidable ((x = 0 ∧ _) ∨ (x = 1 ∧ _)))
  · exact inferInstanceAs (Decidable ((y = 0 ∧ _) ∨ (y = 1 ∧ _)))
  · exact inferInstanceAs (Decidable (r = r' ∧ (pathGraph 10).Adj i j))
  · exact isFalse id
  · exact inferInstanceAs (Decidable ((y = 0 ∧ _) ∨ (y = 1 ∧ _)))
  · exact isFalse id
  · exact inferInstanceAs (Decidable ((cycleGraph 8).Adj w w'))

private lemma adj_planar_path (r : Fin 3) (i j : Fin 10) (h : (pathGraph 10).Adj i j) :
    planarBiconnectedNonCentralGraph.Adj
      (Sum.inr (Sum.inl (r, i))) (Sum.inr (Sum.inl (r, j))) :=
  (planarBiconnected_adj_path_path r r i j).mpr ⟨rfl, h⟩

private lemma adj_planar_cycle (w w' : Fin 8) (h : (cycleGraph 8).Adj w w') :
    planarBiconnectedNonCentralGraph.Adj (Sum.inr (Sum.inr w)) (Sum.inr (Sum.inr w')) :=
  (planarBiconnected_adj_cycle_cycle w w').mpr h

private def attachPathRightIso {V : Type*} (H : SimpleGraph V) (v₀ : V) (n : ℕ) :
    (attachGraph H v₀ ({0} : Set (Fin (n + 1))) (pathGraph (n + 1))).induce
      (attachRightSet v₀ (Fin (n + 1))) ≃g pathGraph (n + 2) where
  toFun x := Sum.elim (fun _ ↦ 0) Fin.succ x.1
  invFun := Fin.cases ⟨Sum.inl v₀, (mem_attachRightSet_inl v₀ v₀).mpr rfl⟩
    (fun i ↦ ⟨Sum.inr i, mem_attachRightSet_inr v₀ i⟩)
  left_inv := by
    rintro ⟨y | i, hx⟩
    · obtain rfl := ((mem_attachRightSet_inl v₀ y).mp hx).symm; rfl
    · rfl
  right_inv j := Fin.cases rfl (fun _ ↦ by simp) j
  map_rel_iff' {a b} := by
    rcases a with ⟨x | i, ha⟩ <;> rcases b with ⟨y | j, hb⟩
    · obtain rfl := ((mem_attachRightSet_inl v₀ x).mp ha).symm
      obtain rfl := ((mem_attachRightSet_inl v₀ y).mp hb).symm; simp
    · obtain rfl := ((mem_attachRightSet_inl v₀ x).mp ha).symm
      simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, comap_adj,
        Function.Embedding.subtype_apply, attachGraph_adj_inl_inr, Set.mem_singleton_iff, true_and,
        pathGraph_adj, Fin.val_zero, Fin.val_succ, zero_add, Fin.ext_iff]; omega
    · obtain rfl := ((mem_attachRightSet_inl v₀ y).mp hb).symm
      simp only [Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, comap_adj,
        Function.Embedding.subtype_apply, attachGraph_adj_inr_inl, Set.mem_singleton_iff, true_and,
        pathGraph_adj, Fin.val_zero, Fin.val_succ, zero_add, Fin.ext_iff]; omega
    · simp only [Equiv.coe_fn_mk, Sum.elim_inr, comap_adj, Function.Embedding.subtype_apply,
        attachGraph_adj_inr_inr, pathGraph_adj, Fin.val_succ]; omega

private lemma isOuterplanar_attach_path {V : Type*} {H : SimpleGraph V} (v₀ : V) (n : ℕ)
    (hH : H.IsOuterplanar) :
    (attachGraph H v₀ ({0} : Set (Fin (n + 1))) (pathGraph (n + 1))).IsOuterplanar := by
  let S₁ := attachLeftSet V (Fin (n + 1))
  let S₂ := attachRightSet v₀ (Fin (n + 1))
  have hcov : S₁ ∪ S₂ = Set.univ := by ext (x | i) <;> simp [S₁, S₂]
  have hint : S₁ ∩ S₂ = {Sum.inl v₀} := by ext (x | i) <;> simp [S₁, S₂]
  have hno_cross : ∀ x ∈ S₁ \ {Sum.inl v₀}, ∀ y ∈ S₂ \ {Sum.inl v₀},
      ¬ (attachGraph H v₀ ({0} : Set (Fin (n + 1))) (pathGraph (n + 1))).Adj x y := by
    rintro (x | i) ⟨hx1, hx2⟩ (y | j) ⟨hy1, hy2⟩ hadj
    · exact hy2 (by simp [(mem_attachRightSet_inl v₀ y).mp hy1])
    · exact hx2 (by simp [(attachGraph_adj_inl_inr v₀ _ x j).mp hadj |>.1])
    · exact mem_attachLeftSet_inr i hx1
    · exact mem_attachLeftSet_inr i hx1
  rw [isOuterplanar_of_vertex_cut_union hcov hint hno_cross]
  exact ⟨(attachLeftIso H v₀ _ _).isOuterplanar_iff.mp hH,
    (attachPathRightIso H v₀ n).isOuterplanar_iff.mpr (isAcyclic_pathGraph (n + 2)).isOuterplanar⟩

/-- `planarBiconnectedNonCentralGraph` is Wagner-planar. -/
theorem isWagnerPlanar_planarBiconnectedNonCentralGraph :
    planarBiconnectedNonCentralGraph.IsWagnerPlanar := by
  let H₀ := cycleGraph 8
  let H₁ := attachGraph H₀ 4 ({0} : Set (Fin 1)) (pathGraph 1)
  let H₂ := attachGraph H₁ (Sum.inr 0) ({0} : Set (Fin 10)) (pathGraph 10)
  let H₃ := attachGraph H₂ (Sum.inl (Sum.inr 0)) ({0} : Set (Fin 10)) (pathGraph 10)
  let H₄ := attachGraph H₃ (Sum.inl (Sum.inl (Sum.inr 0))) ({0} : Set (Fin 10)) (pathGraph 10)
  have hO₄ : H₄.IsOuterplanar :=
    isOuterplanar_attach_path _ 9 (isOuterplanar_attach_path _ 9
      (isOuterplanar_attach_path _ 9 (isOuterplanar_attach_path _ 0 (isOuterplanar_cycleGraph 8))))
  have hW : (H₄.join (⊥ : SimpleGraph Unit)).IsWagnerPlanar :=
    (isOuterplanar_iff_isWagnerPlanar_join_bot H₄).mp hO₄
  let embFun : PlanarCounterexampleVert →
      (((((Fin 8 ⊕ Fin 1) ⊕ Fin 10) ⊕ Fin 10) ⊕ Fin 10) ⊕ Unit)
    | Sum.inl x => if x = 0 then Sum.inr () else
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr 0))))
    | Sum.inr (Sum.inr w) => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl w))))
    | Sum.inr (Sum.inl (r, i)) =>
        if r = 0 then Sum.inl (Sum.inl (Sum.inl (Sum.inr i.rev)))
        else if r = 1 then Sum.inl (Sum.inl (Sum.inr i.rev))
        else Sum.inl (Sum.inr i.rev)
  have hinj : Function.Injective embFun := by
    rintro (x | (⟨r, i⟩ | w)) (y | (⟨r', j⟩ | w')) heq
    · fin_cases x <;> fin_cases y <;> simp_all [embFun]
    · fin_cases x <;> fin_cases r' <;> simp_all [embFun]
    · fin_cases x <;> simp_all [embFun]
    · fin_cases r <;> fin_cases y <;> simp_all [embFun]
    · fin_cases r <;> fin_cases r' <;> simp_all [embFun, Fin.rev_inj]
    · fin_cases r <;> simp_all [embFun]
    · fin_cases y <;> simp_all [embFun]
    · fin_cases r' <;> simp_all [embFun]
    · simp_all [embFun]
  have hrev_adj : ∀ i j : Fin 10, (pathGraph 10).Adj i j → (pathGraph 10).Adj i.rev j.rev := by
    decide
  have hadj : ∀ {a b}, planarBiconnectedNonCentralGraph.Adj a b →
      (H₄.join (⊥ : SimpleGraph Unit)).Adj (embFun a) (embFun b) := by
    rintro (x | (⟨r, i⟩ | w)) (y | (⟨r', j⟩ | w')) h
    · exact False.elim h
    · fin_cases x
      · fin_cases r' <;> simp [embFun]
      · have hj : j = 9 := by simpa using h
        subst hj; fin_cases r' <;> simp [embFun, H₄, H₃, H₂]
    · fin_cases x
      · simp [embFun]
      · have hw : w' = 4 := by simpa using h
        subst hw; simp [embFun, H₄, H₃, H₂, H₁]
    · fin_cases y
      · fin_cases r <;> simp [embFun]
      · have hi : i = 9 := by simpa using h
        subst hi; fin_cases r <;> simp [embFun, H₄, H₃, H₂]
    · obtain ⟨rfl, hij⟩ := h
      have hrev := hrev_adj i j hij
      fin_cases r <;> simp [embFun, H₄, H₃, H₂, hrev]
    · exact False.elim h
    · fin_cases y
      · simp [embFun]
      · have hw : w = 4 := by simpa using h
        subst hw; simp [embFun, H₄, H₃, H₂, H₁]
    · exact False.elim h
    · exact Embedding.joinInl.map_adj_iff.mpr h
  exact hW.of_isMinor (Copy.mk ⟨embFun, hadj⟩ hinj).isMinor

/-- `planarBiconnectedNonCentralGraph` is Kuratowski-planar. -/
theorem isKuratowskiPlanar_planarBiconnectedNonCentralGraph :
    planarBiconnectedNonCentralGraph.IsKuratowskiPlanar :=
  isWagnerPlanar_planarBiconnectedNonCentralGraph.isKuratowskiPlanar

private lemma path10_prefix_reachable {S : Set PlanarCounterexampleVert} (r : Fin 3)
    (i : Fin 10) (hmem : ∀ k : Fin 10, k ≤ i → Sum.inr (Sum.inl (r, k)) ∈ S) :
    (planarBiconnectedNonCentralGraph.induce S).Reachable
      ⟨Sum.inr (Sum.inl (r, 0)), hmem 0 (Fin.zero_le i)⟩
      ⟨Sum.inr (Sum.inl (r, i)), hmem i le_rfl⟩ := by
  rcases i with ⟨val, hlt⟩
  induction val with
  | zero => exact Reachable.rfl
  | succ n ih =>
    have hn_lt : n < 10 := by omega
    have hstep := ih hn_lt fun k hk ↦ hmem k (Fin.le_def.mpr (by
      have hk' : k.val ≤ n := hk; dsimp; omega))
    have hadj : (planarBiconnectedNonCentralGraph.induce S).Adj
        ⟨Sum.inr (Sum.inl (r, ⟨n, hn_lt⟩)), hmem ⟨n, hn_lt⟩ (Fin.le_def.mpr (by dsimp; omega))⟩
        ⟨Sum.inr (Sum.inl (r, ⟨n + 1, hlt⟩)), hmem ⟨n + 1, hlt⟩ le_rfl⟩ :=
      induce_adj.mpr (adj_planar_path r ⟨n, hn_lt⟩ ⟨n + 1, hlt⟩ (pathGraph_adj.mpr (Or.inl rfl)))
    exact hstep.trans hadj.reachable

private lemma path10_suffix_reachable {S : Set PlanarCounterexampleVert} (r : Fin 3)
    (i : Fin 10) (hmem : ∀ k : Fin 10, i ≤ k → Sum.inr (Sum.inl (r, k)) ∈ S) :
    (planarBiconnectedNonCentralGraph.induce S).Reachable
      ⟨Sum.inr (Sum.inl (r, i)), hmem i le_rfl⟩
      ⟨Sum.inr (Sum.inl (r, 9)), hmem 9 (Fin.le_def.mpr (by have := i.isLt; omega))⟩ := by
  suffices ∀ d : ℕ, ∀ (j : Fin 10), 9 - j.val = d →
      ∀ (hmem' : ∀ k : Fin 10, j ≤ k → Sum.inr (Sum.inl (r, k)) ∈ S),
        (planarBiconnectedNonCentralGraph.induce S).Reachable
          ⟨Sum.inr (Sum.inl (r, j)), hmem' j le_rfl⟩
          ⟨Sum.inr (Sum.inl (r, 9)), hmem' 9 (Fin.le_def.mpr (by have := j.isLt; omega))⟩ from
    this (9 - i.val) i rfl hmem
  intro d; induction d with
  | zero =>
    intro j hj hmem'
    obtain rfl : j = 9 := Fin.ext (by have := j.isLt; omega)
    exact Reachable.rfl
  | succ d ih =>
    intro j hj hmem'
    have hj_lt : j.val + 1 < 10 := by omega
    let j1 : Fin 10 := ⟨j.val + 1, hj_lt⟩
    have hadj : (planarBiconnectedNonCentralGraph.induce S).Adj
        ⟨Sum.inr (Sum.inl (r, j)), hmem' j le_rfl⟩
        ⟨Sum.inr (Sum.inl (r, j1)), hmem' j1 (Fin.le_def.mpr (by dsimp [j1]; omega))⟩ :=
      induce_adj.mpr (adj_planar_path r j j1 (pathGraph_adj.mpr (Or.inl rfl)))
    exact hadj.reachable.trans
      (ih j1 (by dsimp [j1]; omega) fun k hk ↦
        hmem' k (Fin.le_def.mpr (by have : j.val + 1 ≤ k.val := hk; omega)))

private lemma cycle8_all_reachable {S : Set PlanarCounterexampleVert}
    (hmem : ∀ w : Fin 8, Sum.inr (Sum.inr w) ∈ S) (w₁ w₂ : Fin 8) :
    (planarBiconnectedNonCentralGraph.induce S).Reachable
      ⟨Sum.inr (Sum.inr w₁), hmem w₁⟩ ⟨Sum.inr (Sum.inr w₂), hmem w₂⟩ := by
  let φ : cycleGraph 8 →g planarBiconnectedNonCentralGraph.induce S :=
    { toFun := fun w ↦ ⟨Sum.inr (Sum.inr w), hmem w⟩, map_rel' := fun h ↦ h }
  exact ((connected_cycleGraph_add_one (n := 7)).preconnected w₁ w₂).map φ

private lemma reach_s_of_full_path10 {S : Set PlanarCounterexampleVert} (hs : Sum.inl 0 ∈ S)
    (r : Fin 3) (i : Fin 10) (hmem : ∀ k : Fin 10, Sum.inr (Sum.inl (r, k)) ∈ S) :
    (planarBiconnectedNonCentralGraph.induce S).Reachable
      ⟨Sum.inr (Sum.inl (r, i)), hmem i⟩ ⟨Sum.inl 0, hs⟩ :=
  (path10_prefix_reachable (S := S) r i (fun k _ ↦ hmem k)).symm.trans
    (induce_adj.mpr (by simp) : (planarBiconnectedNonCentralGraph.induce S).Adj
      ⟨Sum.inr (Sum.inl (r, 0)), hmem 0⟩ ⟨Sum.inl 0, hs⟩).reachable

private lemma reach_s_of_full_cycle8 {S : Set PlanarCounterexampleVert} (hs : Sum.inl 0 ∈ S)
    (w : Fin 8) (hmem : ∀ v : Fin 8, Sum.inr (Sum.inr v) ∈ S) :
    (planarBiconnectedNonCentralGraph.induce S).Reachable
      ⟨Sum.inr (Sum.inr w), hmem w⟩ ⟨Sum.inl 0, hs⟩ :=
  (cycle8_all_reachable hmem w 0).trans
    (induce_adj.mpr (by simp) : (planarBiconnectedNonCentralGraph.induce S).Adj
      ⟨Sum.inr (Sum.inr 0), hmem 0⟩ ⟨Sum.inl 0, hs⟩).reachable

private lemma preconnected_delete_one_planarBiconnected (z : PlanarCounterexampleVert) :
    (planarBiconnectedNonCentralGraph.induce ({z}ᶜ : Set PlanarCounterexampleVert)).Preconnected :=
  by
  let S : Set PlanarCounterexampleVert := {z}ᶜ
  rcases z with z0 | (⟨r₀, i₀⟩ | w₀)
  · fin_cases z0
    · have ht : Sum.inl 1 ∈ S := by simp [S]
      have to_t : ∀ u : ↑S, (planarBiconnectedNonCentralGraph.induce S).Reachable u
          ⟨Sum.inl 1, ht⟩ := by
        rintro ⟨x | (⟨r, i⟩ | w), hu⟩
        · fin_cases x <;> [exact absurd rfl hu; exact Reachable.rfl]
        · exact (path10_suffix_reachable (S := S) r i (fun _ _ ↦ by simp [S])).trans
            (induce_adj.mpr (by simp) : (planarBiconnectedNonCentralGraph.induce S).Adj
              ⟨Sum.inr (Sum.inl (r, 9)), by simp [S]⟩ ⟨Sum.inl 1, ht⟩).reachable
        · exact (cycle8_all_reachable (S := S) (fun _ ↦ by simp [S]) w 4).trans
            (induce_adj.mpr (by simp) : (planarBiconnectedNonCentralGraph.induce S).Adj
              ⟨Sum.inr (Sum.inr 4), by simp [S]⟩ ⟨Sum.inl 1, ht⟩).reachable
      exact fun u v ↦ (to_t u).trans (to_t v).symm
    · have hs : Sum.inl 0 ∈ S := by simp [S]
      have to_s : ∀ u : ↑S, (planarBiconnectedNonCentralGraph.induce S).Reachable u
          ⟨Sum.inl 0, hs⟩ := by
        rintro ⟨x | (⟨r, i⟩ | w), hu⟩
        · fin_cases x <;> [exact Reachable.rfl; exact absurd rfl hu]
        · exact reach_s_of_full_path10 hs r i (fun _ ↦ by simp [S])
        · exact reach_s_of_full_cycle8 hs w (fun _ ↦ by simp [S])
      exact fun u v ↦ (to_s u).trans (to_s v).symm
  · have hs : Sum.inl 0 ∈ S := by simp [S]
    have ht : Sum.inl 1 ∈ S := by simp [S]
    let r₁ : Fin 3 := r₀ + 1
    have hr₁_ne : r₁ ≠ r₀ := by fin_cases r₀ <;> decide
    have hst : (planarBiconnectedNonCentralGraph.induce S).Reachable
        ⟨Sum.inl 1, ht⟩ ⟨Sum.inl 0, hs⟩ :=
      (induce_adj.mpr (by simp) : (planarBiconnectedNonCentralGraph.induce S).Adj
          ⟨Sum.inl 1, ht⟩ ⟨Sum.inr (Sum.inl (r₁, 9)), by simp [S, hr₁_ne]⟩).reachable.trans
        (induce_adj.mpr (by simp) : (planarBiconnectedNonCentralGraph.induce S).Adj
          ⟨Sum.inr (Sum.inl (r₁, 9)), by simp [S, hr₁_ne]⟩ ⟨Sum.inl 0, hs⟩).reachable
    have to_s : ∀ u : ↑S, (planarBiconnectedNonCentralGraph.induce S).Reachable u
        ⟨Sum.inl 0, hs⟩ := by
      rintro ⟨x | (⟨r, i⟩ | w), hu⟩
      · fin_cases x <;> [exact Reachable.rfl; exact hst]
      · by_cases hr : r = r₀
        · subst hr
          have hi_ne : i ≠ i₀ := fun heq ↦ hu (by simp [heq])
          rcases lt_or_gt_of_ne hi_ne with hlt | hgt
          · have hmem : ∀ k : Fin 10, k ≤ i → Sum.inr (Sum.inl (r, k)) ∈ S := fun k hk h ↦
              ne_of_lt (lt_of_le_of_lt hk hlt) (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2
            exact (path10_prefix_reachable r i hmem).symm.trans
              (induce_adj.mpr (by simp) : (planarBiconnectedNonCentralGraph.induce S).Adj
                ⟨Sum.inr (Sum.inl (r, 0)), hmem 0 (Fin.zero_le i)⟩ ⟨Sum.inl 0, hs⟩).reachable
          · have hmem : ∀ k : Fin 10, i ≤ k → Sum.inr (Sum.inl (r, k)) ∈ S := fun k hk h ↦
              ne_of_gt (lt_of_lt_of_le hgt hk) (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2
            exact (path10_suffix_reachable r i hmem).trans
              ((induce_adj.mpr (by simp) : (planarBiconnectedNonCentralGraph.induce S).Adj
                ⟨Sum.inr (Sum.inl (r, 9)), hmem 9 (Fin.le_def.mpr (by have := i.isLt; omega))⟩
                ⟨Sum.inl 1, ht⟩).reachable.trans hst)
        · exact reach_s_of_full_path10 hs r i (fun _ ↦ by simp [S, hr])
      · exact reach_s_of_full_cycle8 hs w (fun _ ↦ by simp [S])
    exact fun u v ↦ (to_s u).trans (to_s v).symm
  · have hs : Sum.inl 0 ∈ S := by simp [S]
    have ht : Sum.inl 1 ∈ S := by simp [S]
    have hst : (planarBiconnectedNonCentralGraph.induce S).Reachable
        ⟨Sum.inl 1, ht⟩ ⟨Sum.inl 0, hs⟩ :=
      (induce_adj.mpr (by simp) : (planarBiconnectedNonCentralGraph.induce S).Adj
          ⟨Sum.inl 1, ht⟩ ⟨Sum.inr (Sum.inl (0, 9)), by simp [S]⟩).reachable.trans
        (induce_adj.mpr (by simp) : (planarBiconnectedNonCentralGraph.induce S).Adj
          ⟨Sum.inr (Sum.inl (0, 9)), by simp [S]⟩ ⟨Sum.inl 0, hs⟩).reachable
    have liftC8 : ∀ {a b : Fin 8} (p : (cycleGraph 8).Walk a b), w₀ ∉ p.support →
        ∀ (ha : Sum.inr (Sum.inr a) ∈ S) (hb : Sum.inr (Sum.inr b) ∈ S),
          (planarBiconnectedNonCentralGraph.induce S).Reachable
            ⟨Sum.inr (Sum.inr a), ha⟩ ⟨Sum.inr (Sum.inr b), hb⟩ := fun p hp _ _ ↦ by
      let fC8 : cycleGraph 8 →g planarBiconnectedNonCentralGraph :=
        { toFun := fun v ↦ Sum.inr (Sum.inr v), map_rel' := fun h ↦ h }
      exact ((p.map fC8).induce S fun z hz h ↦ by
        rw [Walk.support_map, List.mem_map] at hz
        obtain ⟨v, hv, rfl⟩ := hz
        exact hp ((Sum.inr.inj (Sum.inr.inj h)) ▸ hv)).reachable
    have to_s : ∀ u : ↑S, (planarBiconnectedNonCentralGraph.induce S).Reachable u
        ⟨Sum.inl 0, hs⟩ := by
      rintro ⟨x | (⟨r, i⟩ | w), hu⟩
      · fin_cases x <;> [exact Reachable.rfl; exact hst]
      · exact reach_s_of_full_path10 hs r i (fun _ ↦ by simp [S])
      · have hw_ne : w ≠ w₀ := fun heq ↦ hu (by simp [heq])
        by_cases hw0_zero : w₀ = 0
        · subst hw0_zero
          have h4_ne : (4 : Fin 8) ≠ 0 := by decide
          obtain ⟨p, hp⟩ := ((connected_cycleGraph_add_one (n := 7)).preconnected w 4)
            |>.exists_walk_notMem_support_of_not_isCutVertex
              (not_isCutVertex_cycleGraph (by omega) 0) hw_ne h4_ne
          exact (liftC8 p hp hu (by simp [S, h4_ne])).trans
            ((induce_adj.mpr (by simp) : (planarBiconnectedNonCentralGraph.induce S).Adj
              ⟨Sum.inr (Sum.inr 4), by simp [S, h4_ne]⟩ ⟨Sum.inl 1, ht⟩).reachable.trans hst)
        · obtain ⟨p, hp⟩ := ((connected_cycleGraph_add_one (n := 7)).preconnected w 0)
            |>.exists_walk_notMem_support_of_not_isCutVertex
              (not_isCutVertex_cycleGraph (by omega) w₀) hw_ne (Ne.symm hw0_zero)
          exact (liftC8 p hp hu (by simp [S, Ne.symm hw0_zero])).trans
            (induce_adj.mpr (by simp) : (planarBiconnectedNonCentralGraph.induce S).Adj
              ⟨Sum.inr (Sum.inr 0), by simp [S, Ne.symm hw0_zero]⟩ ⟨Sum.inl 0, hs⟩).reachable
    exact fun u v ↦ (to_s u).trans (to_s v).symm

/-- `planarBiconnectedNonCentralGraph` is $2$-vertex-connected. -/
theorem isVertexConnected_two_planarBiconnectedNonCentralGraph :
    planarBiconnectedNonCentralGraph.IsVertexConnected 2 := by
  have hconn : planarBiconnectedNonCentralGraph.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have z_ex : ∃ z : PlanarCounterexampleVert, u ≠ z ∧ v ≠ z := by
      let c0 : PlanarCounterexampleVert := Sum.inr (Sum.inr 0)
      let c1 : PlanarCounterexampleVert := Sum.inr (Sum.inr 1)
      let c2 : PlanarCounterexampleVert := Sum.inr (Sum.inr 2)
      by_cases hu0 : u = c0
      · exact if hv1 : v = c1 then ⟨c2, hu0 ▸ by decide, hv1 ▸ by decide⟩
          else ⟨c1, hu0 ▸ by decide, hv1⟩
      · exact if hv0 : v = c0 then
          if hu1 : u = c1 then ⟨c2, hu1 ▸ by decide, hv0 ▸ by decide⟩
          else ⟨c1, hu1, hv0 ▸ by decide⟩
        else ⟨c0, hu0, hv0⟩
    obtain ⟨z, huz, hvz⟩ := z_ex
    exact (preconnected_delete_one_planarBiconnected z ⟨u, huz⟩ ⟨v, hvz⟩).map
      (Embedding.induce _).toHom
  rw [isVertexConnected_two_iff]
  refine ⟨?_, hconn, fun v ↦
    not_isCutVertex_of_preconnected_induce_compl (preconnected_delete_one_planarBiconnected v)⟩
  rw [ENat.card_eq_coe_fintype_card]; decide

/-- `planarBiconnectedNonCentralGraph` is connected. -/
theorem connected_planarBiconnectedNonCentralGraph :
    planarBiconnectedNonCentralGraph.Connected :=
  isVertexConnected_two_planarBiconnectedNonCentralGraph.connected (by decide)

private abbrev planarCutSet : Set PlanarCounterexampleVert := {Sum.inl 0, Sum.inl 1}

private lemma ncard_planarCutSet : planarCutSet.ncard = 2 := Set.ncard_pair (by decide)

private def planarDistSep : PlanarCounterexampleVert → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl (_, i)) => ![1, 2, 2, 1, 2, 2, 1, 2, 2, 1] i
  | Sum.inr (Sum.inr w) => ![1, 2, 3, 2, 1, 2, 3, 2] w

private lemma le_distToSet_planarCutSet (u : PlanarCounterexampleVert) :
    planarDistSep u ≤ distToSet planarBiconnectedNonCentralGraph u planarCutSet := by
  have hp : ∀ i j : Fin 10, (pathGraph 10).Adj i j →
      (![1, 2, 2, 1, 2, 2, 1, 2, 2, 1] : Fin 10 → ℕ) i ≤
        (![1, 2, 2, 1, 2, 2, 1, 2, 2, 1] : Fin 10 → ℕ) j + 1 := by decide
  have hc : ∀ w w' : Fin 8, (cycleGraph 8).Adj w w' →
      (![1, 2, 3, 2, 1, 2, 3, 2] : Fin 8 → ℕ) w ≤
        (![1, 2, 3, 2, 1, 2, 3, 2] : Fin 8 → ℕ) w' + 1 := by decide
  have hlip : ∀ ⦃a b : PlanarCounterexampleVert⦄, planarBiconnectedNonCentralGraph.Adj a b →
      planarDistSep a ≤ planarDistSep b + 1 := by
    rintro (x | (⟨r, i⟩ | w)) (y | (⟨r', j⟩ | w')) h
    · exact False.elim h
    · simp [planarDistSep]
    · simp [planarDistSep]
    · fin_cases y <;> fin_cases i <;> simp_all [planarDistSep]
    · exact hp i j h.2
    · exact False.elim h
    · fin_cases y <;> fin_cases w <;> simp_all [planarDistSep]
    · exact False.elim h
    · exact hc w w' h
  rw [le_distToSet_iff ⟨Sum.inl 0, by simp⟩]
  rintro v (rfl | rfl)
  · simpa [planarDistSep] using dist_lower_bound_of_lipschitz
      connected_planarBiconnectedNonCentralGraph planarDistSep hlip u (Sum.inl 0)
  · simpa [planarDistSep] using dist_lower_bound_of_lipschitz
      connected_planarBiconnectedNonCentralGraph planarDistSep hlip u (Sum.inl 1)

private def planarCompIdx (x : ↑planarCutSetᶜ) : Fin 4 :=
  match hx : x.1 with
  | Sum.inl i => False.elim (x.2 (by fin_cases i <;> simp [hx]))
  | Sum.inr (Sum.inl (r, _)) => ⟨r.val, by omega⟩
  | Sum.inr (Sum.inr _) => 3

private def planarCompRep : Fin 4 → ↑planarCutSetᶜ
  | 0 => ⟨Sum.inr (Sum.inl (0, 0)), by simp⟩
  | 1 => ⟨Sum.inr (Sum.inl (1, 0)), by simp⟩
  | 2 => ⟨Sum.inr (Sum.inl (2, 0)), by simp⟩
  | 3 => ⟨Sum.inr (Sum.inr 0), by simp⟩

private lemma planarCompIdx_adj (x y : ↑planarCutSetᶜ)
    (h : (planarBiconnectedNonCentralGraph.induce planarCutSetᶜ).Adj x y) :
    planarCompIdx x = planarCompIdx y := by
  rcases x with ⟨a | (⟨r, i⟩ | w), hx⟩ <;> rcases y with ⟨b | (⟨r', j⟩ | w'), hy⟩
  · exact False.elim h
  · exact False.elim (hx (by fin_cases a <;> simp))
  · exact False.elim (hx (by fin_cases a <;> simp))
  · exact False.elim (hy (by fin_cases b <;> simp))
  · change r = r' ∧ _ at h; simp [planarCompIdx, h.1]
  · exact False.elim h
  · exact False.elim (hy (by fin_cases b <;> simp))
  · exact False.elim h
  · rfl

private lemma planarCompIdx_reach (x : ↑planarCutSetᶜ) :
    (planarBiconnectedNonCentralGraph.induce planarCutSetᶜ).Reachable x
      (planarCompRep (planarCompIdx x)) := by
  rcases x with ⟨a | (⟨r, i⟩ | w), hx⟩
  · exact False.elim (hx (by fin_cases a <;> simp))
  · have hr0 := (path10_prefix_reachable (S := planarCutSetᶜ) r i (fun _ _ ↦ by simp)).symm
    fin_cases r <;> exact hr0
  · exact cycle8_all_reachable (S := planarCutSetᶜ) (fun _ ↦ by simp) w 0

private def planarCompEquiv :
    (planarBiconnectedNonCentralGraph.induce planarCutSetᶜ).ConnectedComponent ≃ Fin 4 :=
  componentEquivOfIdx planarCompIdx planarCompRep (fun k ↦ by fin_cases k <;> rfl)
    planarCompIdx_adj planarCompIdx_reach

private lemma mem_planarComp_supp (k : Fin 4) (x : ↑planarCutSetᶜ) :
    x ∈ (planarCompEquiv.symm k).supp ↔ planarCompIdx x = k :=
  mem_supp_componentEquivOfIdx_symm planarCompIdx planarCompRep (fun j ↦ by fin_cases j <;> rfl)
    planarCompIdx_adj planarCompIdx_reach k x

private lemma dist_to_s_planar_path (r : Fin 3) (i : Fin 10) :
    planarBiconnectedNonCentralGraph.dist (Sum.inr (Sum.inl (r, i))) (Sum.inl 0) ≤ 2 := by
  have hs0 : planarBiconnectedNonCentralGraph.Adj (Sum.inr (Sum.inl (r, 0))) (Sum.inl 0) := by simp
  have hs3 : planarBiconnectedNonCentralGraph.Adj (Sum.inr (Sum.inl (r, 3))) (Sum.inl 0) := by simp
  have hs6 : planarBiconnectedNonCentralGraph.Adj (Sum.inr (Sum.inl (r, 6))) (Sum.inl 0) := by simp
  have hs9 : planarBiconnectedNonCentralGraph.Adj (Sum.inr (Sum.inl (r, 9))) (Sum.inl 0) := by simp
  fin_cases i <;> dsimp only
  · exact (dist_le_one_of_adj hs0).trans (by omega)
  · exact dist_le_two_of_adj (adj_planar_path r 1 0 (by decide)) hs0
  · exact dist_le_two_of_adj (adj_planar_path r 2 3 (by decide)) hs3
  · exact (dist_le_one_of_adj hs3).trans (by omega)
  · exact dist_le_two_of_adj (adj_planar_path r 4 3 (by decide)) hs3
  · exact dist_le_two_of_adj (adj_planar_path r 5 6 (by decide)) hs6
  · exact (dist_le_one_of_adj hs6).trans (by omega)
  · exact dist_le_two_of_adj (adj_planar_path r 7 6 (by decide)) hs6
  · exact dist_le_two_of_adj (adj_planar_path r 8 9 (by decide)) hs9
  · exact (dist_le_one_of_adj hs9).trans (by omega)

/-- The path eccentricity of `planarBiconnectedNonCentralGraph` equals `2`. -/
theorem pathEccent_planarBiconnectedNonCentralGraph :
    pathEccent planarBiconnectedNonCentralGraph = 2 := by
  apply le_antisymm
  · rw [pathEccent_le_iff]
    let Q : planarBiconnectedNonCentralGraph.Walk (Sum.inl 0) (Sum.inl 1) :=
      Walk.cons (by simp : planarBiconnectedNonCentralGraph.Adj (Sum.inl 0) (Sum.inr (Sum.inr 0)))
        (Walk.cons (adj_planar_cycle 0 1 (by decide))
          (Walk.cons (adj_planar_cycle 1 2 (by decide))
            (Walk.cons (adj_planar_cycle 2 3 (by decide))
              (Walk.cons (adj_planar_cycle 3 4 (by decide))
                (Walk.cons
                  (by simp : planarBiconnectedNonCentralGraph.Adj (Sum.inr (Sum.inr 4)) (Sum.inl 1))
                  Walk.nil)))))
    refine ⟨Sum.inl 0, Sum.inl 1, Q, by simp [Q, Walk.cons_isPath_iff], ?_⟩
    rw [walkEccent_le_iff_exists_mem]
    rintro (x | (⟨r, i⟩ | w))
    · fin_cases x <;> dsimp only <;> [exact ⟨Sum.inl 0, by simp [Q], by simp⟩;
        exact ⟨Sum.inl 1, by simp [Q], by simp⟩]
    · exact ⟨Sum.inl 0, by simp [Q], dist_to_s_planar_path r i⟩
    · fin_cases w <;> dsimp only
      · exact ⟨Sum.inr (Sum.inr 0), by simp [Q], by simp⟩
      · exact ⟨Sum.inr (Sum.inr 1), by simp [Q], by simp⟩
      · exact ⟨Sum.inr (Sum.inr 2), by simp [Q], by simp⟩
      · exact ⟨Sum.inr (Sum.inr 3), by simp [Q], by simp⟩
      · exact ⟨Sum.inr (Sum.inr 4), by simp [Q], by simp⟩
      · exact ⟨Sum.inr (Sum.inr 4), by simp [Q],
          (dist_le_one_of_adj (adj_planar_cycle 5 4 (by decide))).trans (by omega)⟩
      · exact ⟨Sum.inr (Sum.inr 0), by simp [Q],
          dist_le_two_of_adj (adj_planar_cycle 6 7 (by decide)) (adj_planar_cycle 7 0 (by decide))⟩
      · exact ⟨Sum.inr (Sum.inr 0), by simp [Q],
          (dist_le_one_of_adj (adj_planar_cycle 7 0 (by decide))).trans (by omega)⟩
  · have hS : planarCutSet.ncard + 2 ≤
        Nat.card (planarBiconnectedNonCentralGraph.induce planarCutSetᶜ).ConnectedComponent := by
      rw [ncard_planarCutSet, Nat.card_congr planarCompEquiv, Nat.card_fin]
    refine le_pathEccent_of_forall_compEccent connected_planarBiconnectedNonCentralGraph hS
      fun C ↦ ?_
    obtain ⟨k, rfl⟩ : ∃ k : Fin 4, planarCompEquiv.symm k = C :=
      ⟨planarCompEquiv C, planarCompEquiv.symm_apply_apply C⟩
    rw [le_compEccent_iff]
    fin_cases k
    · exact ⟨⟨Sum.inr (Sum.inl (0, 1)), by simp⟩, (mem_planarComp_supp 0 _).mpr rfl,
        le_distToSet_planarCutSet (Sum.inr (Sum.inl (0, 1)))⟩
    · exact ⟨⟨Sum.inr (Sum.inl (1, 1)), by simp⟩, (mem_planarComp_supp 1 _).mpr rfl,
        le_distToSet_planarCutSet (Sum.inr (Sum.inl (1, 1)))⟩
    · exact ⟨⟨Sum.inr (Sum.inl (2, 1)), by simp⟩, (mem_planarComp_supp 2 _).mpr rfl,
        le_distToSet_planarCutSet (Sum.inr (Sum.inl (2, 1)))⟩
    · exact ⟨⟨Sum.inr (Sum.inr 2), by simp⟩, (mem_planarComp_supp 3 _).mpr rfl,
        (by decide : 2 ≤ planarDistSep (Sum.inr (Sum.inr 2))).trans
          (le_distToSet_planarCutSet (Sum.inr (Sum.inr 2)))⟩

private def suffixPath10 (r : Fin 3) :
    ∀ (k : ℕ) (hk : k < 10),
      planarBiconnectedNonCentralGraph.Walk
        (Sum.inr (Sum.inl (r, ⟨9 - k, by omega⟩))) (Sum.inr (Sum.inl (r, 9)))
  | 0, _ => Walk.nil
  | k + 1, hk =>
      Walk.cons
        (adj_planar_path r ⟨9 - (k + 1), by omega⟩ ⟨9 - k, by omega⟩
          (pathGraph_adj.mpr (Or.inl (by dsimp; omega))))
        (suffixPath10 r k (by omega))

private def planarLongestWitness :
    planarBiconnectedNonCentralGraph.Walk
      (Sum.inr (Sum.inl (0, 0))) (Sum.inr (Sum.inl (2, 9))) :=
  let P₀ := suffixPath10 0 9 (by omega)
  let P₁ := (suffixPath10 1 9 (by omega)).reverse
  let P₂ := suffixPath10 2 9 (by omega)
  let ht0 : planarBiconnectedNonCentralGraph.Adj (Sum.inr (Sum.inl (0, 9))) (Sum.inl 1) := by simp
  let ht1 : planarBiconnectedNonCentralGraph.Adj (Sum.inl 1) (Sum.inr (Sum.inl (1, 9))) := by simp
  let hs1 : planarBiconnectedNonCentralGraph.Adj (Sum.inr (Sum.inl (1, 0))) (Sum.inl 0) := by simp
  let hs2 : planarBiconnectedNonCentralGraph.Adj (Sum.inl 0) (Sum.inr (Sum.inl (2, 0))) := by simp
  P₀.append (Walk.cons ht0 (Walk.cons ht1 (P₁.append (Walk.cons hs1 (Walk.cons hs2 P₂)))))

private lemma isPath_planarLongestWitness : planarLongestWitness.IsPath := by
  rw [Walk.isPath_def]
  decide

private lemma length_planarLongestWitness : planarLongestWitness.length = 31 := rfl

private def planarCompFinset (r : Fin 3) : Finset PlanarCounterexampleVert :=
  Finset.univ.map ⟨fun i : Fin 10 ↦ Sum.inr (Sum.inl (r, i)),
    fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2⟩

private def planarCycleFinset : Finset PlanarCounterexampleVert :=
  Finset.univ.map ⟨fun w : Fin 8 ↦ Sum.inr (Sum.inr w),
    fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj h)⟩

private lemma ncard_compl_planarCycleFinset :
    ((planarCycleFinset : Set PlanarCounterexampleVert)ᶜ).ncard = 32 := by
  rw [ncard_compl_finset, planarCycleFinset, Finset.card_map, Finset.card_fin]
  have hc : Fintype.card PlanarCounterexampleVert = 40 := by decide
  omega

private lemma planar_path_length_le_and_unhit {u v : PlanarCounterexampleVert}
    {P : planarBiconnectedNonCentralGraph.Walk u v} (hP : P.IsPath) :
    P.length ≤ 31 ∧
      (31 ≤ P.length → planarCompEquiv.symm 3 ∉ hitComponents planarCutSet P ∧
        walkVertSet P ⊆ (planarCycleFinset : Set PlanarCounterexampleVert)ᶜ) := by
  have hm : planarCutSet.ncard + 2 ≤ 4 := by rw [ncard_planarCutSet]
  obtain ⟨k, hk⟩ := exists_unhit_component_fin planarCompEquiv hm hP
  have hcardP := ncard_walkVertSet_of_isPath hP
  have hc40 : Fintype.card PlanarCounterexampleVert = 40 := by decide
  have path_case (r : Fin 3)
      (hr : planarCompEquiv.symm ⟨r.val, by omega⟩ ∉ hitComponents planarCutSet P) :
      P.length ≤ 29 := by
    have hsub : walkVertSet P ⊆ (planarCompFinset r : Set PlanarCounterexampleVert)ᶜ := by
      refine subset_compl_of_notMem_hitComponents ?_ hr
      intro z hz; simp only [planarCompFinset, Finset.mem_coe, Finset.mem_map, Finset.mem_univ,
        true_and] at hz
      obtain ⟨i, rfl⟩ := hz; exact ⟨by simp, (mem_planarComp_supp _ _).mpr rfl⟩
    have hle := Set.ncard_le_ncard hsub
    rw [ncard_compl_finset, hc40, planarCompFinset, Finset.card_map, Finset.card_fin] at hle
    omega
  fin_cases k
  · have h29 := path_case 0 hk; omega
  · have h29 := path_case 1 hk; omega
  · have h29 := path_case 2 hk; omega
  · have hsub : walkVertSet P ⊆ (planarCycleFinset : Set PlanarCounterexampleVert)ᶜ := by
      refine subset_compl_of_notMem_hitComponents ?_ hk
      intro z hz; simp only [planarCycleFinset, Finset.mem_coe, Finset.mem_map, Finset.mem_univ,
        true_and] at hz
      obtain ⟨w, rfl⟩ := hz; exact ⟨by simp, (mem_planarComp_supp 3 _).mpr rfl⟩
    have hle := ncard_compl_planarCycleFinset ▸ Set.ncard_le_ncard hsub
    exact ⟨by omega, fun _ ↦ ⟨hk, hsub⟩⟩

/-- Every longest path in `planarBiconnectedNonCentralGraph` has length `31` ($32$ vertices). -/
theorem IsLongestPath.length_eq_thirtyOne_of_planarBiconnectedNonCentralGraph
    {u v : PlanarCounterexampleVert} {P : planarBiconnectedNonCentralGraph.Walk u v}
    (hP : IsLongestPath planarBiconnectedNonCentralGraph P) :
    P.length = 31 := by
  rw [isLongestPath_iff] at hP
  have hle := (planar_path_length_le_and_unhit hP.1).1
  have hge :=
    length_planarLongestWitness ▸ hP.2 _ _ planarLongestWitness isPath_planarLongestWitness
  omega

/-- Every longest path in `planarBiconnectedNonCentralGraph` has walk eccentricity `3`. -/
theorem IsLongestPath.walkEccent_eq_three_of_planarBiconnectedNonCentralGraph
    {u v : PlanarCounterexampleVert} {P : planarBiconnectedNonCentralGraph.Walk u v}
    (hP : IsLongestPath planarBiconnectedNonCentralGraph P) :
    walkEccent planarBiconnectedNonCentralGraph P = 3 := by
  have hlen := hP.length_eq_thirtyOne_of_planarBiconnectedNonCentralGraph
  rw [isLongestPath_iff] at hP
  obtain ⟨hnot3, hsub⟩ := (planar_path_length_le_and_unhit hP.1).2 hlen.ge
  apply le_antisymm
  · have heq_set : walkVertSet P = (planarCycleFinset : Set PlanarCounterexampleVert)ᶜ :=
      Set.eq_of_subset_of_ncard_le hsub
        (by rw [ncard_walkVertSet_of_isPath hP.1, hlen, ncard_compl_planarCycleFinset])
    have hs_mem : Sum.inl 0 ∈ P.support := by
      rw [← mem_walkVertSet, heq_set]; simp [planarCycleFinset]
    have ht_mem : Sum.inl 1 ∈ P.support := by
      rw [← mem_walkVertSet, heq_set]; simp [planarCycleFinset]
    rw [walkEccent_le_iff_exists_mem]
    rintro (x | (⟨r, i⟩ | w))
    · fin_cases x <;> dsimp only <;> [exact ⟨Sum.inl 0, hs_mem, by simp⟩;
        exact ⟨Sum.inl 1, ht_mem, by simp⟩]
    · exact ⟨Sum.inl 0, hs_mem, (dist_to_s_planar_path r i).trans (by omega)⟩
    · have hw0 : planarBiconnectedNonCentralGraph.Adj (Sum.inr (Sum.inr 0)) (Sum.inl 0) := by simp
      have hw4 : planarBiconnectedNonCentralGraph.Adj (Sum.inr (Sum.inr 4)) (Sum.inl 1) := by simp
      fin_cases w <;> dsimp only
      · exact ⟨Sum.inl 0, hs_mem, (dist_le_one_of_adj hw0).trans (by omega)⟩
      · exact ⟨Sum.inl 0, hs_mem,
          (dist_le_two_of_adj (adj_planar_cycle 1 0 (by decide)) hw0).trans (by omega)⟩
      · exact ⟨Sum.inl 0, hs_mem,
          dist_le_three_of_adj (adj_planar_cycle 2 1 (by decide))
            (adj_planar_cycle 1 0 (by decide)) hw0⟩
      · exact ⟨Sum.inl 1, ht_mem,
          (dist_le_two_of_adj (adj_planar_cycle 3 4 (by decide)) hw4).trans (by omega)⟩
      · exact ⟨Sum.inl 1, ht_mem, (dist_le_one_of_adj hw4).trans (by omega)⟩
      · exact ⟨Sum.inl 1, ht_mem,
          (dist_le_two_of_adj (adj_planar_cycle 5 4 (by decide)) hw4).trans (by omega)⟩
      · exact ⟨Sum.inl 0, hs_mem,
          dist_le_three_of_adj (adj_planar_cycle 6 7 (by decide))
            (adj_planar_cycle 7 0 (by decide)) hw0⟩
      · exact ⟨Sum.inl 0, hs_mem,
          (dist_le_two_of_adj (adj_planar_cycle 7 0 (by decide)) hw0).trans (by omega)⟩
  · have hcomp : 3 ≤ compEccent planarBiconnectedNonCentralGraph planarCutSet
        (planarCompEquiv.symm 3) := by
      rw [le_compEccent_iff]
      exact ⟨⟨Sum.inr (Sum.inr 2), by simp⟩, (mem_planarComp_supp 3 _).mpr rfl,
        le_distToSet_planarCutSet (Sum.inr (Sum.inr 2))⟩
    exact hcomp.trans
      (compEccent_le_walkEccent_of_disjoint connected_planarBiconnectedNonCentralGraph P hnot3)

/-- Not every longest path in `planarBiconnectedNonCentralGraph` is a central path. -/
theorem not_hasCentralLongestPaths_planarBiconnectedNonCentralGraph :
    ¬ HasCentralLongestPaths planarBiconnectedNonCentralGraph := by
  intro hcentral
  have hlong : IsLongestPath planarBiconnectedNonCentralGraph planarLongestWitness :=
    isLongestPath_iff.mpr ⟨isPath_planarLongestWitness,
      fun _ _ _ hQ ↦ length_planarLongestWitness ▸ (planar_path_length_le_and_unhit hQ).1⟩
  have hcent := hcentral planarLongestWitness hlong
  have hecc := hlong.walkEccent_eq_three_of_planarBiconnectedNonCentralGraph
  rw [isCentralPath_iff, pathEccent_planarBiconnectedNonCentralGraph] at hcent
  omega

end PlanarBiconnectedCounterexample

/-! ### 4. $4$-Connected Planar Graphs via Tutte's Theorem -/

section FourConnectedPlanar

/-- By Tutte's planar Hamiltonian theorem, every finite $4$-vertex-connected Wagner-planar simple
graph satisfies `HasCentralLongestPaths`. -/
theorem hasCentralLongestPaths_of_isWagnerPlanar_isVertexConnected_four {V : Type*} [Finite V]
    {G : SimpleGraph V} (hpl : G.IsWagnerPlanar) (h4 : G.IsVertexConnected 4) :
    HasCentralLongestPaths G := by
  classical
  exact hasCentralLongestPaths_of_exists_isHamiltonian (h4.connected (by decide))
    (PaperLib.SimpleGraph.IsWagnerPlanar.tutte_exists_isHamiltonian_walk_of_isVertexConnected_four
      hpl h4)

/-- Every finite $4$-vertex-connected Wagner-planar simple graph has path eccentricity `0`. -/
theorem pathEccent_eq_zero_of_isWagnerPlanar_isVertexConnected_four {V : Type*} [Finite V]
    {G : SimpleGraph V} (hpl : G.IsWagnerPlanar) (h4 : G.IsVertexConnected 4) :
    pathEccent G = 0 := by
  classical
  exact (pathEccent_eq_zero_iff (h4.connected (by decide))).mpr
    (PaperLib.SimpleGraph.IsWagnerPlanar.tutte_exists_isHamiltonian_walk_of_isVertexConnected_four
      hpl h4)

/-- Every finite $4$-vertex-connected Kuratowski-planar simple graph satisfies
`HasCentralLongestPaths`. -/
theorem hasCentralLongestPaths_of_isKuratowskiPlanar_isVertexConnected_four {V : Type*} [Finite V]
    {G : SimpleGraph V} (hpl : G.IsKuratowskiPlanar) (h4 : G.IsVertexConnected 4) :
    HasCentralLongestPaths G :=
  hasCentralLongestPaths_of_isWagnerPlanar_isVertexConnected_four hpl.isWagnerPlanar h4

/-- Every finite $4$-vertex-connected topologically planar simple graph satisfies
`HasCentralLongestPaths`. -/
theorem hasCentralLongestPaths_of_isTopologicallyPlanar_isVertexConnected_four {V : Type*}
    [Finite V] {G : SimpleGraph V} (hpl : G.IsTopologicallyPlanar) (h4 : G.IsVertexConnected 4) :
    HasCentralLongestPaths G :=
  hasCentralLongestPaths_of_isKuratowskiPlanar_isVertexConnected_four hpl.isKuratowskiPlanar h4

/-- Every finite $4$-vertex-connected straight-line planar simple graph satisfies
`HasCentralLongestPaths`. -/
theorem hasCentralLongestPaths_of_isStraightLinePlanar_isVertexConnected_four {V : Type*}
    [Finite V] {G : SimpleGraph V} (hpl : G.IsStraightLinePlanar) (h4 : G.IsVertexConnected 4) :
    HasCentralLongestPaths G :=
  hasCentralLongestPaths_of_isTopologicallyPlanar_isVertexConnected_four
    hpl.isTopologicallyPlanar h4

end FourConnectedPlanar

/-! ### 5. Minimum-Degree and Connectivity Thresholds via Ore's Theorem -/

section OreThreshold

/-- By Ore's Hamiltonian path theorem, every nonempty finite simple graph in which every vertex `v`
has neighborhood cardinality at least `(Nat.card V - 1 : ℝ) / 2` admits a Hamiltonian path. -/
theorem exists_isHamiltonian_walk_of_minDegree_ge_half {V : Type*} [Finite V] [Nonempty V]
    [DecidableEq V] {G : SimpleGraph V}
    (hdeg : ∀ v : V, (Nat.card V - 1 : ℝ) / 2 ≤ ((G.neighborSet v).ncard : ℝ)) :
    ∃ (u v : V) (P : G.Walk u v), P.IsHamiltonian := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hcard : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  refine exists_isHamiltonian_walk_of_ore hpos fun u v _ _ ↦ ?_
  have hu := hdeg u; have hv := hdeg v
  rw [hcard, G.ncard_neighborSet u] at hu
  rw [hcard, G.ncard_neighborSet v] at hv
  have hsum : ((Fintype.card V - 1 : ℕ) : ℝ) ≤ ((G.degree u + G.degree v : ℕ) : ℝ) := by
    rw [Nat.cast_sub hpos, Nat.cast_one, Nat.cast_add]; linarith
  exact Nat.cast_le.mp hsum

/-- Every nonempty finite simple graph with minimum degree at least `(Nat.card V - 1 : ℝ) / 2`
satisfies `HasCentralLongestPaths`. -/
theorem hasCentralLongestPaths_of_minDegree_ge_half {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V}
    (hdeg : ∀ v : V, (Nat.card V - 1 : ℝ) / 2 ≤ ((G.neighborSet v).ncard : ℝ)) :
    HasCentralLongestPaths G := by
  classical
  obtain ⟨u, v, P, hP⟩ := exists_isHamiltonian_walk_of_minDegree_ge_half hdeg
  exact hasCentralLongestPaths_of_exists_isHamiltonian hP.connected ⟨u, v, P, hP⟩

/-- Every finite $k$-vertex-connected simple graph satisfying `(Nat.card V - 1 : ℝ) / 2 ≤ k`
satisfies `HasCentralLongestPaths`. -/
theorem hasCentralLongestPaths_of_isVertexConnected_ge_half {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (hk : G.IsVertexConnected k)
    (hbound : (Nat.card V - 1 : ℝ) / 2 ≤ k) :
    HasCentralLongestPaths G := by
  have := hk.nonempty
  let _ : Fintype V := Fintype.ofFinite V
  classical
  refine hasCentralLongestPaths_of_minDegree_ge_half fun v ↦ ?_
  by_cases hnt : Nontrivial V
  · have hmin : (k : ℕ∞) ≤ G.minDegree := hk.isEdgeConnected.le_minDegree
    have hk_le_min : k ≤ G.minDegree := by exact_mod_cast hmin
    have hk_le_deg : k ≤ (G.neighborSet v).ncard := by
      rw [G.ncard_neighborSet v]; exact hk_le_min.trans (G.minDegree_le_degree v)
    exact hbound.trans (Nat.cast_le.mpr hk_le_deg)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Nat.card_unique]; norm_num

end OreThreshold

end Papers.arxiv_2202_02599
