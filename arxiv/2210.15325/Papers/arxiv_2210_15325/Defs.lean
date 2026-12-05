module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, Boštjan Brešar, Sandi Klavžar,
   "Geodesic packing in graphs", arXiv:2210.15325v3, https://arxiv.org/abs/2210.15325. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.GeodesicTransversal
public import PaperLib.Combinatorics.SimpleGraph.BoxProductMetric
public import PaperLib.Combinatorics.GraphConvexity.ChordalPaths

import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Geodesic Packing in Graphs: Core Definitions, Benchmark Families, and Derived Graph

This module sets up the paper-specific definitions, general bounds, benchmark graph evaluations,
derived graph construction, and uniform geodesic graph predicate used throughout the formalization
of *Geodesic packing in graphs* (Manuel, Brešar, Klavžar, `arXiv:2210.15325v3`):

1. **Packing/transversal helpers and general bounds**: `IsGpackSet`, `IsGtSet`,
   `minMaximalGeodesicLength`, the shortest-maximal-geodesic packing upper bound (Lemma 2.3),
   weak duality (`geodesicPackingNum_le_geodesicTransversalNum_paper`, Lemma 2.4), exact packing
   and transversal evaluations on paths `pathGraph n`, stars `starGraph r`, complete graphs
   `⊤ : SimpleGraph (Fin n)`, and balanced complete bipartite graphs
   `completeBipartiteGraph (Fin n) (Fin n)`, plus Problem 2.5 (`RatioBoundProblem`) and its lower
   bound `2 ≤ C` from odd complete graphs.
2. **Derived graph `G'`**: `derivedGraph G` on `V ⊕ Fin 3`, adjacency API, the canonical `x-z-y`
   maximal geodesic `derivedGraphXzyWalk G`, diameter bound `dist ≤ 2`, and maximal-geodesic lift
   of induced length-`2` paths from `G`.
3. **Uniform geodesic graphs**: `IsUniformGeodesic G` (via `G.ediam`), isomorphism invariance,
   connectedness and finite diameter consequences on finite nonempty graphs, and verification for
   complete graphs, path graphs (`1 ≤ n`), and cycle graphs (`3 ≤ n`).
-/

public section

namespace Papers.arxiv_2210_15325

open SimpleGraph

/-! ### 1. Packing/Transversal Helpers, General Bounds, and Benchmark Graphs -/

section HelpersAndBounds

variable {V : Type*}

/-- A finite family `ℱ` of walks in `G` is a **$\mathrm{gpack}$-set** of `G` if it is a geodesic
packing of cardinality `G.geodesicPackingNum`. -/
def IsGpackSet (G : SimpleGraph V) (ℱ : Finset (Σ u v : V, G.Walk u v)) : Prop :=
  G.IsGeodesicPacking (ℱ : Set _) ∧ ℱ.card = G.geodesicPackingNum

/-- Definitional characterization of `IsGpackSet`. -/
theorem isGpackSet_def (G : SimpleGraph V) (ℱ : Finset (Σ u v : V, G.Walk u v)) :
    IsGpackSet G ℱ ↔ G.IsGeodesicPacking (ℱ : Set _) ∧ ℱ.card = G.geodesicPackingNum := Iff.rfl

/-- Characterization of `IsGpackSet` for rewriting with `simp`. -/
@[simp]
theorem isGpackSet_iff (G : SimpleGraph V) (ℱ : Finset (Σ u v : V, G.Walk u v)) :
    IsGpackSet G ℱ ↔ G.IsGeodesicPacking (ℱ : Set _) ∧ ℱ.card = G.geodesicPackingNum := Iff.rfl

/-- A finite vertex set `S` is a **$\mathrm{gt}$-set** of `G` if it is a geodesic transversal of
`G` of cardinality `G.geodesicTransversalNum`. -/
def IsGtSet (G : SimpleGraph V) (S : Finset V) : Prop :=
  G.IsGeodesicTransversal (S : Set V) ∧ S.card = G.geodesicTransversalNum

/-- Definitional characterization of `IsGtSet`. -/
theorem isGtSet_def (G : SimpleGraph V) (S : Finset V) :
    IsGtSet G S ↔ G.IsGeodesicTransversal (S : Set V) ∧ S.card = G.geodesicTransversalNum :=
  Iff.rfl

/-- Characterization of `IsGtSet` for rewriting with `simp`. -/
@[simp]
theorem isGtSet_iff (G : SimpleGraph V) (S : Finset V) :
    IsGtSet G S ↔ G.IsGeodesicTransversal (S : Set V) ∧ S.card = G.geodesicTransversalNum :=
  Iff.rfl

/-- The minimum length `d` of a maximal geodesic in `G`. -/
noncomputable def minMaximalGeodesicLength (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | ∃ u v : V, ∃ p : G.Walk u v, p.IsMaximalGeodesic ∧ p.length = k}

/-- Definitional expansion of `minMaximalGeodesicLength`. -/
theorem minMaximalGeodesicLength_def (G : SimpleGraph V) :
    minMaximalGeodesicLength G =
      sInf {k : ℕ | ∃ u v : V, ∃ p : G.Walk u v, p.IsMaximalGeodesic ∧ p.length = k} := by
  rfl

/-- Every maximal geodesic in `G` has length at least `minMaximalGeodesicLength G`. -/
theorem minMaximalGeodesicLength_le_length {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsMaximalGeodesic) : minMaximalGeodesicLength G ≤ p.length :=
  Nat.sInf_le ⟨u, v, p, hp, rfl⟩

/-- If every maximal geodesic of a finite graph `G` has length at least `d`, then
`G.geodesicPackingNum ≤ Fintype.card V / (d + 1)`. -/
theorem geodesicPackingNum_le_card_div_of_forall_length [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hd : ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsMaximalGeodesic → d ≤ p.length) :
    G.geodesicPackingNum ≤ Fintype.card V / (d + 1) := by
  classical
  obtain ⟨ℱ, hℱcard, hℱ⟩ := G.exists_finset_card_eq_geodesicPackingNum
  have hdisj : (ℱ : Set _).PairwiseDisjoint
      (fun p : Σ u v : V, G.Walk u v ↦ p.2.2.support.toFinset) :=
    fun p hp q hq hpq ↦ Finset.disjoint_left.mpr fun w hwp hwq ↦
      hℱ.2 hp hq hpq w (List.mem_toFinset.mp hwp) (List.mem_toFinset.mp hwq)
  have hcard_each : ∀ p ∈ ℱ, d + 1 ≤ p.2.2.support.toFinset.card := fun p hp ↦ by
    have hmax := hℱ.1 p hp
    rw [List.toFinset_card_of_nodup hmax.isPath.support_nodup, Walk.length_support]
    exact Nat.succ_le_succ (hd p.2.2 hmax)
  have hmul : (d + 1) * G.geodesicPackingNum ≤ Fintype.card V := by
    calc (d + 1) * G.geodesicPackingNum
        = ∑ _ ∈ ℱ, (d + 1) := by
          rw [← hℱcard, Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ p ∈ ℱ, p.2.2.support.toFinset.card := Finset.sum_le_sum hcard_each
      _ = (ℱ.biUnion fun p ↦ p.2.2.support.toFinset).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr (by rw [mul_comm]; exact hmul)

/-- On a finite graph `G`, `G.geodesicPackingNum` is at most
`Fintype.card V / (minMaximalGeodesicLength G + 1)`. -/
theorem geodesicPackingNum_le_card_div_minMaximalGeodesicLength [Fintype V]
    (G : SimpleGraph V) :
    G.geodesicPackingNum ≤ Fintype.card V / (minMaximalGeodesicLength G + 1) :=
  geodesicPackingNum_le_card_div_of_forall_length fun _ _ _ hp ↦
    minMaximalGeodesicLength_le_length hp

/-- Weak duality in a finite graph: `G.geodesicPackingNum ≤ G.geodesicTransversalNum`. -/
theorem geodesicPackingNum_le_geodesicTransversalNum_paper [Finite V] (G : SimpleGraph V) :
    G.geodesicPackingNum ≤ G.geodesicTransversalNum :=
  G.geodesicPackingNum_le_geodesicTransversalNum

end HelpersAndBounds

section BenchmarkGraphs

private lemma endpoints_of_isMaximalGeodesic_pathGraph {n : ℕ} (hn : 1 ≤ n)
    {u v : Fin n} {p : (pathGraph n).Walk u v} (hp : p.IsMaximalGeodesic) :
    (u.val = 0 ∧ v.val = n - 1) ∨ (u.val = n - 1 ∧ v.val = 0) := by
  have hfa := (Walk.isMaximalGeodesic_iff_forall_adj p).mp hp
  have hu := u.isLt
  have hv := v.isLt
  rcases le_total u.val v.val with huv | hvu
  · left; refine ⟨?_, ?_⟩
    · by_contra hu0
      have hle := hfa.2.1 ⟨u.val - 1, by omega⟩ (by rw [pathGraph_adj]; left; dsimp; omega)
      rw [dist_pathGraph, dist_pathGraph] at hle; dsimp at hle; omega
    · by_contra hvn
      have hle := hfa.2.2 ⟨v.val + 1, by omega⟩ (by rw [pathGraph_adj]; left; dsimp)
      rw [dist_pathGraph, dist_pathGraph] at hle; dsimp at hle; omega
  · right; refine ⟨?_, ?_⟩
    · by_contra hun
      have hle := hfa.2.1 ⟨u.val + 1, by omega⟩ (by rw [pathGraph_adj]; right; dsimp)
      rw [dist_pathGraph, dist_pathGraph] at hle; dsimp at hle; omega
    · by_contra hv0
      have hle := hfa.2.2 ⟨v.val - 1, by omega⟩ (by rw [pathGraph_adj]; right; dsimp; omega)
      rw [dist_pathGraph, dist_pathGraph] at hle; dsimp at hle; omega

/-- On `pathGraph n` with `1 ≤ n`, `{⟨0, hn⟩}` is a geodesic transversal. -/
private lemma isGeodesicTransversal_pathGraph_zero {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).IsGeodesicTransversal {(⟨0, hn⟩ : Fin n)} := by
  intro u v p hp
  rcases endpoints_of_isMaximalGeodesic_pathGraph hn hp with ⟨hu, _⟩ | ⟨_, hv⟩
  · exact ⟨u, p.start_mem_support, Fin.ext hu⟩
  · exact ⟨v, p.end_mem_support, Fin.ext hv⟩

/-- For `1 ≤ n`, `(pathGraph n).geodesicTransversalNum = 1`. -/
theorem geodesicTransversalNum_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).geodesicTransversalNum = 1 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm ?_ (one_le_geodesicTransversalNum (pathGraph n))
  simpa using geodesicTransversalNum_le_of_isGeodesicTransversal
    (S := ({⟨0, hn⟩} : Finset (Fin n)))
    (by simpa using isGeodesicTransversal_pathGraph_zero hn)

/-- For `1 ≤ n`, `(pathGraph n).geodesicPackingNum = 1`. -/
theorem geodesicPackingNum_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    (pathGraph n).geodesicPackingNum = 1 := by
  have _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_antisymm ?_ (one_le_geodesicPackingNum (pathGraph n))
  exact (geodesicPackingNum_le_geodesicTransversalNum (pathGraph n)).trans_eq
    (geodesicTransversalNum_pathGraph hn)

/-- For any finite vertex type `V` and center `r : V`, `(starGraph r).geodesicPackingNum = 1`. -/
theorem geodesicPackingNum_starGraph {V : Type*} [Finite V] (r : V) :
    (starGraph r).geodesicPackingNum = 1 := by
  have _ : Nonempty V := ⟨r⟩
  refine le_antisymm ?_ (one_le_geodesicPackingNum (starGraph r))
  exact (geodesicPackingNum_le_geodesicTransversalNum (starGraph r)).trans_eq
    (geodesicTransversalNum_starGraph r)

/-- Specialization of `geodesicPackingNum_starGraph` to `K_{1, n}` on `Fin (n + 1)`. -/
theorem geodesicPackingNum_starGraph_fin_succ (n : ℕ) :
    (starGraph (0 : Fin (n + 1))).geodesicPackingNum = 1 :=
  geodesicPackingNum_starGraph (0 : Fin (n + 1))

/-- Specialization of `geodesicTransversalNum_starGraph` to `K_{1, n}` on `Fin (n + 1)`. -/
theorem geodesicTransversalNum_starGraph_fin_succ (n : ℕ) :
    (starGraph (0 : Fin (n + 1))).geodesicTransversalNum = 1 :=
  geodesicTransversalNum_starGraph (0 : Fin (n + 1))

private lemma length_eq_one_of_isMaximalGeodesic_top {V : Type*} [Nontrivial V]
    {u v : V} {p : (⊤ : SimpleGraph V).Walk u v} (hp : p.IsMaximalGeodesic) :
    p.length = 1 := by
  classical
  have hfa := (Walk.isMaximalGeodesic_iff_forall_adj p).mp hp
  have hne : u ≠ v := by
    intro heq
    subst heq
    obtain ⟨w, hw⟩ := exists_ne u
    have hadj : (⊤ : SimpleGraph V).Adj u w := hw.symm
    have hle := hfa.2.2 w hadj
    rw [dist_top_of_ne hw.symm, dist_self] at hle
    omega
  rw [Walk.isGeodesic_iff.mp hfa.1, dist_top_of_ne hne]

private lemma isMaximalGeodesic_cons_nil_top {V : Type*} {u v : V} (hne : u ≠ v) :
    (Walk.cons ((top_adj u v).mpr hne) .nil).IsMaximalGeodesic := by
  classical
  rw [Walk.isMaximalGeodesic_iff_forall_adj]
  refine ⟨Walk.isGeodesic_cons_nil ((top_adj u v).mpr hne), ?_, ?_⟩
  · intro u' _
    rw [dist_top_of_ne hne, dist_top]
    split_ifs <;> omega
  · intro v' _
    rw [dist_top_of_ne hne, dist_top]
    split_ifs <;> omega

/-- For `2 ≤ n`, `(⊤ : SimpleGraph (Fin n)).geodesicPackingNum = n / 2`. -/
theorem geodesicPackingNum_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).geodesicPackingNum = n / 2 := by
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine le_antisymm ?_ ?_
  · have hmul := mul_geodesicPackingNum_le_card_of_forall_length_eq
      (G := (⊤ : SimpleGraph (Fin n))) (k := 1)
      (fun _ _ p hp ↦ length_eq_one_of_isMaximalGeodesic_top hp)
    rw [Fintype.card_fin] at hmul
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; exact hmul)
  · classical
    let walkFn (i : Fin (n / 2)) :
        Σ u v : Fin n, (⊤ : SimpleGraph (Fin n)).Walk u v :=
      ⟨⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩,
        Walk.cons (by simp [Fin.ext_iff]) .nil⟩
    have hdisj : ∀ {i j : Fin (n / 2)}, i ≠ j →
        ∀ w, w ∈ (walkFn i).2.2.support → w ∉ (walkFn j).2.2.support := by
      intro i j hij w hwi hwj
      simp only [walkFn, Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hwi hwj
      rcases hwi with rfl | rfl <;> rcases hwj with hwj | hwj <;>
        simp only [Fin.ext_iff] at hwj <;>
        exact hij (Fin.ext (by omega))
    have hinj : Function.Injective walkFn := by
      intro i j heq
      by_contra hij
      exact hdisj hij (walkFn i).1 (Walk.start_mem_support _)
        (heq ▸ Walk.start_mem_support _)
    let ℱ := Finset.univ.image walkFn
    have hpack : (⊤ : SimpleGraph (Fin n)).IsGeodesicPacking (ℱ : Set _) := by
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [ℱ, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hp
        obtain ⟨i, rfl⟩ := hp
        exact isMaximalGeodesic_cons_nil_top (by simp [walkFn, Fin.ext_iff])
      · intro p hp q hq hpq w hwp hwq
        simp only [ℱ, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
        obtain ⟨i, rfl⟩ := hp
        obtain ⟨j, rfl⟩ := hq
        have hij : i ≠ j := fun h ↦ hpq (congrArg walkFn h)
        exact hdisj hij w hwp hwq
    have hcard : ℱ.card = n / 2 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
    exact hcard ▸ (⊤ : SimpleGraph (Fin n)).card_le_geodesicPackingNum hpack

/-- For `2 ≤ n`, `(⊤ : SimpleGraph (Fin n)).geodesicTransversalNum = n - 1`. -/
theorem geodesicTransversalNum_completeGraph {n : ℕ} (hn : 2 ≤ n) :
    (⊤ : SimpleGraph (Fin n)).geodesicTransversalNum = n - 1 := by
  classical
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  refine le_antisymm ?_ ?_
  · let z : Fin n := ⟨0, by omega⟩
    let S : Finset (Fin n) := Finset.univ.erase z
    have hS : (⊤ : SimpleGraph (Fin n)).IsGeodesicTransversal (S : Set (Fin n)) := by
      intro u v p hp
      have hlen := length_eq_one_of_isMaximalGeodesic_top hp
      have huv : u ≠ v := by
        intro heq; subst heq
        rw [Walk.isGeodesic_iff.mp hp.isGeodesic, dist_self] at hlen
        omega
      by_cases huz : u = z
      · refine ⟨v, p.end_mem_support, ?_⟩
        simp [S, huz ▸ huv.symm]
      · refine ⟨u, p.start_mem_support, ?_⟩
        simp [S, huz]
    have hle := geodesicTransversalNum_le_of_isGeodesicTransversal hS
    simpa [S] using hle
  · obtain ⟨S, hScard, hS⟩ :=
      (⊤ : SimpleGraph (Fin n)).exists_finset_card_eq_geodesicTransversalNum
    rw [← hScard]
    by_contra! hlt
    have hcomp : 2 ≤ (Finset.univ \ S).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ S).card)
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hu hv
    let p : (⊤ : SimpleGraph (Fin n)).Walk u v := Walk.cons huv .nil
    obtain ⟨w, hwp, hwS⟩ := hS p (isMaximalGeodesic_cons_nil_top huv)
    simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hwp
    rcases hwp with rfl | rfl
    · exact hu hwS
    · exact hv hwS

private lemma completeBipartiteGraph_dist_le_two {n : ℕ} (hn : 2 ≤ n)
    (u v : Fin n ⊕ Fin n) :
    (completeBipartiteGraph (Fin n) (Fin n)).dist u v ≤ 2 := by
  let z : Fin n := ⟨0, by omega⟩
  rcases u with i | i <;> rcases v with j | j
  · by_cases hij : i = j
    · subst hij; simp
    · exact dist_le (Walk.cons (v := .inr z) (by simp) (Walk.cons (by simp) .nil) :
        (completeBipartiteGraph (Fin n) (Fin n)).Walk (.inl i) (.inl j))
  · exact (dist_le (Walk.cons (by simp) .nil :
      (completeBipartiteGraph (Fin n) (Fin n)).Walk (.inl i) (.inr j))).trans (by simp)
  · exact (dist_le (Walk.cons (by simp) .nil :
      (completeBipartiteGraph (Fin n) (Fin n)).Walk (.inr i) (.inl j))).trans (by simp)
  · by_cases hij : i = j
    · subst hij; simp
    · exact dist_le (Walk.cons (v := .inl z) (by simp) (Walk.cons (by simp) .nil) :
        (completeBipartiteGraph (Fin n) (Fin n)).Walk (.inr i) (.inr j))

private lemma length_eq_two_of_isMaximalGeodesic_completeBipartiteGraph {n : ℕ} (hn : 2 ≤ n)
    {u v : Fin n ⊕ Fin n} {p : (completeBipartiteGraph (Fin n) (Fin n)).Walk u v}
    (hp : p.IsMaximalGeodesic) : p.length = 2 := by
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hfa := (Walk.isMaximalGeodesic_iff_forall_adj p).mp hp
  have hdist_le : (completeBipartiteGraph (Fin n) (Fin n)).dist u v ≤ 2 :=
    completeBipartiteGraph_dist_le_two hn u v
  have hlen_eq : p.length = (completeBipartiteGraph (Fin n) (Fin n)).dist u v :=
    Walk.isGeodesic_iff.mp hfa.1
  have hne : u ≠ v := by
    intro heq; subst heq
    rcases u with i | i
    · have hadj : (completeBipartiteGraph (Fin n) (Fin n)).Adj (.inl i) (.inr ⟨0, by omega⟩) :=
        by simp
      have hle := hfa.2.2 (.inr ⟨0, by omega⟩) hadj
      rw [dist_eq_one_iff_adj.mpr hadj, dist_self] at hle; omega
    · have hadj : (completeBipartiteGraph (Fin n) (Fin n)).Adj (.inr i) (.inl ⟨0, by omega⟩) :=
        by simp
      have hle := hfa.2.2 (.inl ⟨0, by omega⟩) hadj
      rw [dist_eq_one_iff_adj.mpr hadj, dist_self] at hle; omega
  have hnot_adj : ¬ (completeBipartiteGraph (Fin n) (Fin n)).Adj u v := by
    intro hadj
    have hd : (completeBipartiteGraph (Fin n) (Fin n)).dist u v = 1 :=
      dist_eq_one_iff_adj.mpr hadj
    rcases u with i | i <;> rcases v with j | j
    · simp at hadj
    · obtain ⟨k, hk⟩ := exists_ne i
      have hadj' : (completeBipartiteGraph (Fin n) (Fin n)).Adj (.inr j) (.inl k) := by simp
      have hle := hfa.2.2 (.inl k) hadj'
      have hreach : (completeBipartiteGraph (Fin n) (Fin n)).Reachable (.inl i) (.inl k) :=
        ⟨Walk.cons hadj (Walk.cons hadj' .nil)⟩
      have hlt :=
        SimpleGraph.Reachable.one_lt_dist_of_ne_of_not_adj hreach (by simp [hk.symm]) (by simp)
      omega
    · obtain ⟨k, hk⟩ := exists_ne i
      have hadj' : (completeBipartiteGraph (Fin n) (Fin n)).Adj (.inl j) (.inr k) := by simp
      have hle := hfa.2.2 (.inr k) hadj'
      have hreach : (completeBipartiteGraph (Fin n) (Fin n)).Reachable (.inr i) (.inr k) :=
        ⟨Walk.cons hadj (Walk.cons hadj' .nil)⟩
      have hlt :=
        SimpleGraph.Reachable.one_lt_dist_of_ne_of_not_adj hreach (by simp [hk.symm]) (by simp)
      omega
    · simp at hadj
  have hlt : 1 < (completeBipartiteGraph (Fin n) (Fin n)).dist u v :=
    SimpleGraph.Reachable.one_lt_dist_of_ne_of_not_adj ⟨p⟩ hne hnot_adj
  omega

private lemma isMaximalGeodesic_completeBipartiteGraph_of_length_two {n : ℕ} (hn : 2 ≤ n)
    {u v : Fin n ⊕ Fin n} {p : (completeBipartiteGraph (Fin n) (Fin n)).Walk u v}
    (hne : u ≠ v) (hnadj : ¬ (completeBipartiteGraph (Fin n) (Fin n)).Adj u v)
    (hlen : p.length = 2) : p.IsMaximalGeodesic := by
  rw [Walk.isMaximalGeodesic_iff_forall_adj]
  have h1 : 1 < (completeBipartiteGraph (Fin n) (Fin n)).dist u v :=
    SimpleGraph.Reachable.one_lt_dist_of_ne_of_not_adj ⟨p⟩ hne hnadj
  have h2 : (completeBipartiteGraph (Fin n) (Fin n)).dist u v ≤ 2 :=
    completeBipartiteGraph_dist_le_two hn u v
  have hd : (completeBipartiteGraph (Fin n) (Fin n)).dist u v = 2 := by omega
  refine ⟨Walk.isGeodesic_iff.mpr (by omega), ?_, ?_⟩
  · intro u' _; exact (completeBipartiteGraph_dist_le_two hn u' v).trans_eq hd.symm
  · intro v' _; exact (completeBipartiteGraph_dist_le_two hn u v').trans_eq hd.symm

/-- For `2 ≤ n`, `(completeBipartiteGraph (Fin n) (Fin n)).geodesicPackingNum = 2 * n / 3`. -/
theorem geodesicPackingNum_completeBipartiteGraph {n : ℕ} (hn : 2 ≤ n) :
    (completeBipartiteGraph (Fin n) (Fin n)).geodesicPackingNum = 2 * n / 3 := by
  classical
  let G := completeBipartiteGraph (Fin n) (Fin n)
  refine le_antisymm ?_ ?_
  · have hmul := mul_geodesicPackingNum_le_card_of_forall_length_eq (G := G) (k := 2)
      (fun _ _ p hp ↦ length_eq_two_of_isMaximalGeodesic_completeBipartiteGraph hn hp)
    dsimp only [G] at hmul
    rw [Fintype.card_sum, Fintype.card_fin] at hmul
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [mul_comm]; omega)
  · let m := 2 * n / 3
    let a := (m + 1) / 2
    let b := m / 2
    have hm3 : 3 * m ≤ 2 * n := by rw [mul_comm]; exact Nat.div_mul_le_self (2 * n) 3
    have hab_sum : a + b = m := by omega
    have h2ab : 2 * a + b ≤ n := by omega
    have ha2b : a + 2 * b ≤ n := by omega
    let walkFn : Fin a ⊕ Fin b → Σ u v : Fin n ⊕ Fin n, G.Walk u v
      | .inl i =>
        ⟨.inl ⟨2 * i.val, by omega⟩, .inl ⟨2 * i.val + 1, by omega⟩,
          Walk.cons (v := .inr ⟨i.val, by omega⟩) (by simp [G]) (Walk.cons (by simp [G]) .nil)⟩
      | .inr j =>
        ⟨.inr ⟨a + 2 * j.val, by omega⟩, .inr ⟨a + 2 * j.val + 1, by omega⟩,
          Walk.cons (v := .inl ⟨2 * a + j.val, by omega⟩) (by simp [G])
            (Walk.cons (by simp [G]) .nil)⟩
    have hdisj : ∀ {s₁ s₂ : Fin a ⊕ Fin b}, s₁ ≠ s₂ →
        ∀ w, w ∈ (walkFn s₁).2.2.support → w ∉ (walkFn s₂).2.2.support := by
      intro s₁ s₂ hs w hw₁ hw₂
      rcases s₁ with i₁ | j₁ <;> rcases s₂ with i₂ | j₂ <;>
        simp only [walkFn, Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hw₁ hw₂ <;>
        rcases hw₁ with rfl | rfl | rfl <;> rcases hw₂ with hw₂ | hw₂ | hw₂ <;>
        simp only [Sum.inl.injEq, Sum.inr.injEq, Fin.ext_iff, reduceCtorEq] at hw₂
      all_goals
        first
        | omega
        | exact hs (congrArg Sum.inl (Fin.ext (by omega)))
        | exact hs (congrArg Sum.inr (Fin.ext (by omega)))
    have hinj : Function.Injective walkFn := by
      intro s₁ s₂ heq; by_contra hs
      exact hdisj hs (walkFn s₁).1 (Walk.start_mem_support _)
        (heq ▸ Walk.start_mem_support _)
    let ℱ := Finset.univ.image walkFn
    have hpack : G.IsGeodesicPacking (ℱ : Set _) := by
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [ℱ, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hp
        obtain ⟨s, rfl⟩ := hp
        rcases s with i | j
        · exact isMaximalGeodesic_completeBipartiteGraph_of_length_two hn
            (by simp [walkFn, Fin.ext_iff]) (by simp [walkFn]) rfl
        · exact isMaximalGeodesic_completeBipartiteGraph_of_length_two hn
            (by simp [walkFn, Fin.ext_iff]) (by simp [walkFn]) rfl
      · intro p hp q hq hpq w hwp hwq
        simp only [ℱ, Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
        obtain ⟨s₁, rfl⟩ := hp; obtain ⟨s₂, rfl⟩ := hq
        exact hdisj (fun h ↦ hpq (congrArg walkFn h)) w hwp hwq
    have hcard : ℱ.card = 2 * n / 3 := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum,
        Fintype.card_fin, Fintype.card_fin, hab_sum]
    exact hcard ▸ G.card_le_geodesicPackingNum hpack

/-- For `2 ≤ n`, `(completeBipartiteGraph (Fin n) (Fin n)).geodesicTransversalNum = n`. -/
theorem geodesicTransversalNum_completeBipartiteGraph {n : ℕ} (hn : 2 ≤ n) :
    (completeBipartiteGraph (Fin n) (Fin n)).geodesicTransversalNum = n := by
  classical
  let G := completeBipartiteGraph (Fin n) (Fin n)
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin n ⊕ Fin n) := Finset.univ.image Sum.inl
    have hS : G.IsGeodesicTransversal (S : Set (Fin n ⊕ Fin n)) := by
      intro u v p hp
      have hlen := length_eq_two_of_isMaximalGeodesic_completeBipartiteGraph hn hp
      cases p with
      | nil => simp at hlen
      | @cons _ b _ hadj p' =>
        rcases u with i | i
        · exact ⟨.inl i, Walk.start_mem_support _, by simp [S]⟩
        · rcases b with j | j
          · exact ⟨.inl j, by simp, by simp [S]⟩
          · simp [G] at hadj
    have hle := geodesicTransversalNum_le_of_isGeodesicTransversal hS
    have hcard : S.card = n := by
      rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_fin]
    exact hle.trans_eq hcard
  · obtain ⟨S, hScard, hS⟩ := G.exists_finset_card_eq_geodesicTransversalNum
    rw [← hScard]
    by_contra! hlt
    let L : Finset (Fin n) := Finset.univ.filter fun i ↦ Sum.inl i ∉ S
    let R : Finset (Fin n) := Finset.univ.filter fun j ↦ Sum.inr j ∉ S
    have hdisj : Disjoint (L.image Sum.inl) (R.image Sum.inr) := by
      rw [Finset.disjoint_left]; simp [L, R]
    have hunion : (L.image Sum.inl) ∪ (R.image Sum.inr) = Finset.univ \ S := by
      ext x; rcases x with i | j <;> simp [L, R]
    have hsum : L.card + R.card = 2 * n - S.card := by
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_sum, Fintype.card_fin, Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective] at hc
      omega
    have hLle : L.card ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
    have hRle : R.card ≤ n := (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
    have hLpos : 1 ≤ L.card := by omega
    have hRpos : 1 ≤ R.card := by omega
    rcases le_or_gt 2 L.card with hL2 | hL1
    · obtain ⟨i₁, hi₁, i₂, hi₂, hi⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hRpos
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      let p : G.Walk (.inl i₁) (.inl i₂) :=
        Walk.cons (v := .inr j) (by simp [G]) (Walk.cons (by simp [G]) .nil)
      obtain ⟨w, hwp, hwS⟩ := hS p (isMaximalGeodesic_completeBipartiteGraph_of_length_two hn
        (by simp [hi]) (by simp) rfl)
      simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hwp
      rcases hwp with rfl | rfl | rfl <;> tauto
    · obtain ⟨j₁, hj₁, j₂, hj₂, hj⟩ := Finset.one_lt_card.mp (by omega : 1 < R.card)
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hLpos
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      simp only [L, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      let p : G.Walk (.inr j₁) (.inr j₂) :=
        Walk.cons (v := .inl i) (by simp [G]) (Walk.cons (by simp [G]) .nil)
      obtain ⟨w, hwp, hwS⟩ := hS p (isMaximalGeodesic_completeBipartiteGraph_of_length_two hn
        (by simp [hj]) (by simp) rfl)
      simp only [p, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hwp
      rcases hwp with rfl | rfl | rfl <;> tauto

/-- Open problem asking whether the ratio `gt(G) / gpack(G)` admits a uniform constant upper
bound across all finite nonempty simple graphs. -/
def RatioBoundProblem : Prop :=
  ∃ C : ℝ, ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
    (G.geodesicTransversalNum : ℝ) / (G.geodesicPackingNum : ℝ) ≤ C

/-- Definitional expansion of `RatioBoundProblem`. -/
theorem ratioBoundProblem_def :
    RatioBoundProblem ↔
      ∃ C : ℝ, ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
        (G.geodesicTransversalNum : ℝ) / (G.geodesicPackingNum : ℝ) ≤ C :=
  Iff.rfl

/-- Characterization of `RatioBoundProblem`. -/
theorem ratioBoundProblem_iff :
    RatioBoundProblem ↔
      ∃ C : ℝ, ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
        (G.geodesicTransversalNum : ℝ) / (G.geodesicPackingNum : ℝ) ≤ C :=
  Iff.rfl

/-- For every `m ≥ 1`, the odd complete graph `K_{2m+1}` has `gt / gpack = 2`. -/
theorem geodesicTransversalNum_div_geodesicPackingNum_completeGraph_odd {m : ℕ} (hm : 1 ≤ m) :
    ((⊤ : SimpleGraph (Fin (2 * m + 1))).geodesicTransversalNum : ℝ) /
      ((⊤ : SimpleGraph (Fin (2 * m + 1))).geodesicPackingNum : ℝ) = 2 := by
  have hn : 2 ≤ 2 * m + 1 := by omega
  rw [geodesicTransversalNum_completeGraph hn, geodesicPackingNum_completeGraph hn]
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  have hdiv : (2 * m + 1) / 2 = m := by omega
  rw [hsub, hdiv]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast
  field_simp [hm0]

/-- Any uniform upper bound `C` on `gt(G) / gpack(G)` over finite nonempty graphs satisfies
`2 ≤ C`, witnessed by odd complete graphs `K_{2m+1}`. -/
theorem two_le_ratio_of_completeGraph {C : ℝ}
    (h : ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      (G.geodesicTransversalNum : ℝ) / (G.geodesicPackingNum : ℝ) ≤ C) :
    2 ≤ C := by
  have h3 := h (Fin (2 * 1 + 1)) (⊤ : SimpleGraph (Fin (2 * 1 + 1)))
  rwa [geodesicTransversalNum_div_geodesicPackingNum_completeGraph_odd le_rfl] at h3

end BenchmarkGraphs

/-! ### 2. Derived Graph `G'` -/

section DerivedGraph

variable {V : Type*}

/-- The derived graph `G'` on `V ⊕ Fin 3` obtained from `G` by adjoining three vertices
`x = .inr 0`, `z = .inr 1`, `y = .inr 2` with edges `x—z`, `z—y`, and `z—v` for every `v : V`.
-/
def derivedGraph (G : SimpleGraph V) : SimpleGraph (V ⊕ Fin 3) where
  Adj a b := match a, b with
    | .inl u, .inl v => G.Adj u v
    | .inl _, .inr j => j = 1
    | .inr i, .inl _ => i = 1
    | .inr i, .inr j => (pathGraph 3).Adj i j
  symm := ⟨by
    rintro (u | i) (v | j) h
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact (pathGraph 3).adj_symm h⟩
  loopless := ⟨by
    rintro (u | i) h
    · exact G.loopless.irrefl u h
    · exact (pathGraph 3).loopless.irrefl i h⟩

/-- Definitional characterization of `derivedGraph`. -/
theorem derivedGraph_def (G : SimpleGraph V) (a b : V ⊕ Fin 3) :
    (derivedGraph G).Adj a b ↔
      match a, b with
      | .inl u, .inl v => G.Adj u v
      | .inl _, .inr j => j = 1
      | .inr i, .inl _ => i = 1
      | .inr i, .inr j => (pathGraph 3).Adj i j :=
  Iff.rfl

/-- Adjacency between two original vertices in `derivedGraph G`. -/
@[simp]
theorem derivedGraph_adj_inl_inl (G : SimpleGraph V) (u v : V) :
    (derivedGraph G).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl

/-- Adjacency from an original vertex to an auxiliary vertex in `derivedGraph G`. -/
@[simp]
theorem derivedGraph_adj_inl_inr (G : SimpleGraph V) (u : V) (j : Fin 3) :
    (derivedGraph G).Adj (.inl u) (.inr j) ↔ j = 1 := Iff.rfl

/-- Adjacency from an auxiliary vertex to an original vertex in `derivedGraph G`. -/
@[simp]
theorem derivedGraph_adj_inr_inl (G : SimpleGraph V) (i : Fin 3) (v : V) :
    (derivedGraph G).Adj (.inr i) (.inl v) ↔ i = 1 := Iff.rfl

/-- Adjacency between two auxiliary vertices in `derivedGraph G`. -/
@[simp]
theorem derivedGraph_adj_inr_inr (G : SimpleGraph V) (i j : Fin 3) :
    (derivedGraph G).Adj (.inr i) (.inr j) ↔ (pathGraph 3).Adj i j := Iff.rfl

/-- Canonical embedding of `G` into `derivedGraph G` as an induced subgraph. -/
def derivedGraphInlEmbedding (G : SimpleGraph V) : G ↪g derivedGraph G where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- Evaluation of `derivedGraphInlEmbedding G`. -/
@[simp]
theorem derivedGraphInlEmbedding_apply (G : SimpleGraph V) (v : V) :
    derivedGraphInlEmbedding G v = .inl v := by rfl

/-- Evaluation of `(derivedGraphInlEmbedding G).toHom`. -/
@[simp]
theorem derivedGraphInlEmbedding_toHom_apply (G : SimpleGraph V) (v : V) :
    (derivedGraphInlEmbedding G).toHom v = .inl v := by rfl

/-- Every vertex of `derivedGraph G` has extended distance at most `2` from every other vertex. -/
theorem edist_derivedGraph_le_two (G : SimpleGraph V) (a b : V ⊕ Fin 3) :
    (derivedGraph G).edist a b ≤ 2 := by
  let z : V ⊕ Fin 3 := .inr 1
  have hadj_z : ∀ c : V ⊕ Fin 3, c ≠ z → (derivedGraph G).Adj c z := by
    rintro (u | i) hc <;> dsimp only [z]
    · simp
    · fin_cases i
      · simp [pathGraph_adj]
      · exact absurd rfl hc
      · simp [pathGraph_adj]
  by_cases hab : a = b
  · subst hab; simp
  · by_cases haz : a = z
    · subst haz
      exact (edist_le (Walk.cons (hadj_z b (Ne.symm hab)).symm .nil)).trans (by simp)
    · by_cases hbz : b = z
      · subst hbz
        exact (edist_le (Walk.cons (hadj_z a haz) .nil)).trans (by simp)
      · exact (edist_le (Walk.cons (hadj_z a haz)
          (Walk.cons (hadj_z b hbz).symm .nil))).trans (by simp)

/-- `derivedGraph G` is connected for every graph `G`. -/
theorem connected_derivedGraph (G : SimpleGraph V) : (derivedGraph G).Connected :=
  connected_of_ediam_ne_top (ne_top_of_le_ne_top (by simp)
    (ediam_le_of_edist_le (edist_derivedGraph_le_two G)))

/-- Every pair of vertices in `derivedGraph G` has distance at most `2`. -/
theorem dist_derivedGraph_le_two (G : SimpleGraph V) (a b : V ⊕ Fin 3) :
    (derivedGraph G).dist a b ≤ 2 := by
  have hed : (derivedGraph G).edist a b ≤ (2 : ℕ) := edist_derivedGraph_le_two G a b
  rw [← (connected_derivedGraph G a b).coe_dist_eq_edist, Nat.cast_le] at hed
  exact hed

/-- The canonical length-`2` walk `x — z — y` in `derivedGraph G`. -/
def derivedGraphXzyWalk (G : SimpleGraph V) : (derivedGraph G).Walk (.inr 0) (.inr 2) :=
  Walk.cons (v := .inr 1) (by simp [pathGraph_adj]) (Walk.cons (by simp [pathGraph_adj]) .nil)

/-- The length of `derivedGraphXzyWalk G` is `2`. -/
@[simp]
theorem length_derivedGraphXzyWalk (G : SimpleGraph V) :
    (derivedGraphXzyWalk G).length = 2 := by rfl

/-- The support of `derivedGraphXzyWalk G` is `[.inr 0, .inr 1, .inr 2]`. -/
@[simp]
theorem support_derivedGraphXzyWalk (G : SimpleGraph V) :
    (derivedGraphXzyWalk G).support = [.inr 0, .inr 1, .inr 2] := by rfl

private lemma isMaximalGeodesic_derivedGraph_of_length_two {G : SimpleGraph V}
    {a b : V ⊕ Fin 3} {q : (derivedGraph G).Walk a b}
    (hne : a ≠ b) (hnadj : ¬ (derivedGraph G).Adj a b) (hlen : q.length = 2) :
    q.IsMaximalGeodesic := by
  rw [Walk.isMaximalGeodesic_iff_forall_adj]
  have h1 : 1 < (derivedGraph G).dist a b :=
    (connected_derivedGraph G).one_lt_dist_of_ne_of_not_adj hne hnadj
  have h2 : (derivedGraph G).dist a b ≤ 2 := dist_derivedGraph_le_two G a b
  have hd : (derivedGraph G).dist a b = 2 := by omega
  refine ⟨Walk.isGeodesic_iff.mpr (by omega), ?_, ?_⟩
  · intro a' _; exact (dist_derivedGraph_le_two G a' b).trans_eq hd.symm
  · intro b' _; exact (dist_derivedGraph_le_two G a b').trans_eq hd.symm

/-- The walk `x — z — y` is a maximal geodesic in `derivedGraph G`. -/
theorem isMaximalGeodesic_derivedGraphXzyWalk (G : SimpleGraph V) :
    (derivedGraphXzyWalk G).IsMaximalGeodesic :=
  isMaximalGeodesic_derivedGraph_of_length_two (by simp [Fin.ext_iff])
    (by simp [pathGraph_adj]) (length_derivedGraphXzyWalk G)

/-- Every induced path $P_3$ (length `2`) in `G` maps into `derivedGraph G` as a maximal geodesic.
-/
theorem inducedPath_map_derivedGraph_isMaximalGeodesic {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsInducedPath) (hlen : p.length = 2) :
    (p.map (derivedGraphInlEmbedding G).toHom).IsMaximalGeodesic := by
  have hget : Function.Injective (fun i : Fin (p.length + 1) ↦ p.getVert i.val) :=
    (Walk.isInducedPath_iff_getVert.mp hp).1
  have hu0 : p.getVert 0 = u := Walk.getVert_zero p
  have hv2 : p.getVert 2 = v := hlen ▸ Walk.getVert_length p
  have huv : u ≠ v := by
    have hneq : p.getVert 0 ≠ p.getVert 2 :=
      hget.ne (a₁ := ⟨0, by omega⟩) (a₂ := ⟨2, by omega⟩) (by simp [Fin.ext_iff])
    rwa [hu0, hv2] at hneq
  have hnadj : ¬ G.Adj u v := by
    have hna : ¬ G.Adj (p.getVert 0) (p.getVert 2) := by
      rw [hp.adj_getVert_iff (by omega) (by omega)]
      omega
    rwa [hu0, hv2] at hna
  refine isMaximalGeodesic_derivedGraph_of_length_two ?_ ?_ ?_
  · simp [huv]
  · simp [hnadj]
  · simp [hlen]

end DerivedGraph

/-! ### 3. Uniform Geodesic Graphs -/

section UniformGeodesic

variable {V W : Type*}

/-- A graph `G` is **uniform geodesic** if every maximal geodesic in `G` has length equal to
`G.ediam`. Using `G.ediam` ensures disconnected graphs with nontrivial components (such as
`⊥ : SimpleGraph (Fin 2)`) are not uniform geodesic. -/
def IsUniformGeodesic (G : SimpleGraph V) : Prop :=
  ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsMaximalGeodesic → (p.length : ℕ∞) = G.ediam

/-- Definitional characterization of `IsUniformGeodesic`. -/
theorem isUniformGeodesic_def (G : SimpleGraph V) :
    IsUniformGeodesic G ↔
      ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsMaximalGeodesic → (p.length : ℕ∞) = G.ediam :=
  Iff.rfl

/-- Equivalence characterization of `IsUniformGeodesic`. -/
theorem isUniformGeodesic_iff (G : SimpleGraph V) :
    IsUniformGeodesic G ↔
      ∀ ⦃u v : V⦄ (p : G.Walk u v), p.IsMaximalGeodesic → (p.length : ℕ∞) = G.ediam :=
  Iff.rfl

/-- Every maximal geodesic in a uniform geodesic graph has extended length `G.ediam`. -/
theorem IsUniformGeodesic.length_eq_ediam {G : SimpleGraph V} (hG : IsUniformGeodesic G)
    {u v : V} {p : G.Walk u v} (hp : p.IsMaximalGeodesic) : (p.length : ℕ∞) = G.ediam :=
  hG p hp

private lemma iso_ediam_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.ediam = H.ediam := by
  refine le_antisymm ?_ ?_
  · refine ediam_le_of_edist_le fun u v ↦ ?_
    rw [← e.edist_eq]
    exact edist_le_ediam
  · refine ediam_le_of_edist_le fun x y ↦ ?_
    rw [← e.symm.edist_eq]
    exact edist_le_ediam

/-- Graph isomorphisms preserve and reflect `IsUniformGeodesic`. -/
theorem Iso.isUniformGeodesic_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsUniformGeodesic H ↔ IsUniformGeodesic G := by
  refine ⟨fun hH u v p hp ↦ ?_, fun hG x y q hq ↦ ?_⟩
  · have hlen := hH.length_eq_ediam (hp.map_iso e)
    rwa [Walk.length_map, ← iso_ediam_eq e] at hlen
  · have hlen := hG.length_eq_ediam (hq.map_iso e.symm)
    rwa [Walk.length_map, iso_ediam_eq e] at hlen

/-- Every finite nonempty uniform geodesic graph is connected. -/
theorem IsUniformGeodesic.connected [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : IsUniformGeodesic G) : G.Connected := by
  obtain ⟨u, v, p, hp⟩ := G.exists_isMaximalGeodesic_of_nonempty
  have hed : G.ediam ≠ ⊤ := by
    rw [← hG.length_eq_ediam hp]
    exact ENat.natCast_ne_top _
  exact connected_of_ediam_ne_top hed

/-- On a finite nonempty uniform geodesic graph, every maximal geodesic has length `G.diam`. -/
theorem IsUniformGeodesic.length_eq_diam [Finite V] [Nonempty V] {G : SimpleGraph V}
    (hG : IsUniformGeodesic G) {u v : V} {p : G.Walk u v} (hp : p.IsMaximalGeodesic) :
    p.length = G.diam := by
  rw [← Nat.cast_inj (R := ℕ∞), hG.length_eq_ediam hp,
    natCast_diam_eq_ediam_iff.mpr (connected_iff_ediam_ne_top.mp hG.connected)]

/-- Every complete graph is uniform geodesic. -/
theorem isUniformGeodesic_completeGraph {V : Type*} :
    IsUniformGeodesic (⊤ : SimpleGraph V) := by
  intro u v p hp
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain rfl : u = v := Subsingleton.elim u v
    have hlen : p.length = 0 := by simpa [Walk.isGeodesic_iff] using hp.isGeodesic
    rw [hlen, ediam_eq_zero_of_subsingleton, Nat.cast_zero]
  · rw [length_eq_one_of_isMaximalGeodesic_top hp, ediam_top, Nat.cast_one]

/-- Every path graph `pathGraph n` with `1 ≤ n` is uniform geodesic. -/
theorem isUniformGeodesic_pathGraph {n : ℕ} (hn : 1 ≤ n) :
    IsUniformGeodesic (pathGraph n) := by
  intro u v p hp
  have hlen : p.length = n - 1 := by
    rw [Walk.isGeodesic_iff.mp hp.isGeodesic, dist_pathGraph]
    rcases endpoints_of_isMaximalGeodesic_pathGraph hn hp with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      omega
  rw [hlen, ediam_pathGraph]

private lemma fin_neg_val_of_ne_zero {m : ℕ} {x : Fin (m + 3)} (hx : x.val ≠ 0) :
    (-x).val = m + 3 - x.val := by
  have hxlt : x.val < m + 3 := x.isLt
  rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega)]

private lemma fin_add_one_val_of_lt {m : ℕ} {x : Fin (m + 3)} (hx : x.val + 1 < m + 3) :
    (x + 1).val = x.val + 1 := by
  have h1 : (1 : Fin (m + 3)).val = 1 := Fin.val_one' _
  rw [Fin.val_add, h1, Nat.mod_eq_of_lt hx]

private lemma fin_sub_one_val_of_pos {m : ℕ} {x : Fin (m + 3)} (hx : 0 < x.val) :
    (x - 1).val = x.val - 1 := by
  have h1 : (1 : Fin (m + 3)).val = 1 := Fin.val_one' _
  have hle : (1 : Fin (m + 3)) ≤ x := by rw [Fin.le_iff_val_le_val, h1]; omega
  rw [Fin.sub_val_of_le hle, h1]

private lemma ediam_cycleGraph_add_three (m : ℕ) :
    (cycleGraph (m + 3)).ediam = (((m + 3) / 2 : ℕ) : ℕ∞) := by
  refine le_antisymm (ediam_le_of_edist_le fun u v ↦ ?_) ?_
  · rw [edist_cycleGraph, Nat.cast_le]
    let x : Fin (m + 3) := v - u
    rw [show v - u = x from rfl, show u - v = -x from by dsimp [x]; abel]
    by_cases hx0 : x.val = 0
    · have hx0' : x = 0 := Fin.ext hx0
      rw [hx0']; simp
    · have hnx := fin_neg_val_of_ne_zero hx0; have hxlt := x.isLt; rw [hnx]; omega
  · let v : Fin (m + 3) := ⟨(m + 3) / 2, by omega⟩
    refine le_trans (le_of_eq ?_) (edist_le_ediam (G := cycleGraph (m + 3)) (u := 0) (v := v))
    rw [edist_cycleGraph, sub_zero, zero_sub,
      fin_neg_val_of_ne_zero (by dsimp [v]; omega), min_eq_right (by dsimp [v]; omega)]

/-- Every cycle graph `cycleGraph n` with `3 ≤ n` is uniform geodesic. -/
theorem isUniformGeodesic_cycleGraph {n : ℕ} (hn : 3 ≤ n) :
    IsUniformGeodesic (cycleGraph n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  intro u v p hp
  have hfa := (Walk.isMaximalGeodesic_iff_forall_adj p).mp hp
  have hle_succ := hfa.2.2 (v + 1) (by rw [cycleGraph_adj]; right; exact add_sub_cancel_left v 1)
  have hle_pred := hfa.2.2 (v - 1) (by rw [cycleGraph_adj]; left; exact sub_sub_cancel v 1)
  rw [dist_cycleGraph, dist_cycleGraph] at hle_succ hle_pred
  let x : Fin (m + 3) := v - u
  have hxv : v - u = x := rfl
  have hx_opp : u - v = -x := by dsimp [x]; abel
  rw [hxv, hx_opp, show u - (v + 1) = -(x + 1) from by dsimp [x]; abel,
    show (v + 1) - u = x + 1 from by dsimp [x]; abel] at hle_succ
  rw [hxv, hx_opp, show u - (v - 1) = -(x - 1) from by dsimp [x]; abel,
    show (v - 1) - u = x - 1 from by dsimp [x]; abel] at hle_pred
  have hxlt : x.val < m + 3 := x.isLt
  have hd_eq : (cycleGraph (m + 3)).dist u v = (m + 3) / 2 := by
    rw [dist_cycleGraph, hxv, hx_opp]
    by_cases hx0 : x.val = 0
    · have hxeq0 : x = 0 := Fin.ext hx0
      have hxs1 : (x + 1).val = 1 := by rw [hxeq0, zero_add]; exact Fin.val_one' _
      have hns : (-(x + 1)).val = m + 2 := by
        rw [fin_neg_val_of_ne_zero (by omega), hxs1]; omega
      rw [hns, hxs1, hxeq0, neg_zero, Fin.val_zero] at hle_succ
      omega
    · have hnx : (-x).val = m + 3 - x.val := fin_neg_val_of_ne_zero hx0
      rw [hnx] at hle_succ hle_pred ⊢
      by_cases hx1 : x.val = 1
      · have hxs2 : (x + 1).val = 2 := by rw [fin_add_one_val_of_lt (by omega), hx1]
        have hns : (-(x + 1)).val = m + 1 := by
          rw [fin_neg_val_of_ne_zero (by omega), hxs2]; omega
        rw [hns, hxs2] at hle_succ; omega
      · by_cases hxm : x.val = m + 2
        · have hxp1 : (x - 1).val = m + 1 := by rw [fin_sub_one_val_of_pos (by omega), hxm]; omega
          have hnp : (-(x - 1)).val = 2 := by
            rw [fin_neg_val_of_ne_zero (by omega), hxp1]; omega
          rw [hnp, hxp1] at hle_pred; omega
        · have hxs' : (x + 1).val = x.val + 1 := fin_add_one_val_of_lt (by omega)
          have hns : (-(x + 1)).val = m + 3 - (x.val + 1) := by
            rw [fin_neg_val_of_ne_zero (by omega), hxs']
          have hxp' : (x - 1).val = x.val - 1 := fin_sub_one_val_of_pos (by omega)
          have hnp : (-(x - 1)).val = m + 3 - (x.val - 1) := by
            rw [fin_neg_val_of_ne_zero (by omega), hxp']
          rw [hns, hxs'] at hle_succ; rw [hnp, hxp'] at hle_pred; omega
  rw [Walk.isGeodesic_iff.mp hp.isGeodesic, hd_eq, ediam_cycleGraph_add_three m]

end UniformGeodesic

end Papers.arxiv_2210_15325
