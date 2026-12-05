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

public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Papers.arxiv_2210_15325.Defs

/-!
# Geodesic Packing in Graphs: Rook's Graphs and Uniform Geodesic Products

This module formalizes the rook's graph ratio bound (Proposition 2.6 / `prop:gt-2dim-rook`) and
the Cartesian product theorem for uniform geodesic graphs (Proposition 2.7 /
`prp:CP-uniform-geodesic-graphs` and Corollary 2.8) from *Geodesic packing in graphs* (Manuel,
Brešar, Klavžar, `arXiv:2210.15325v3`):

1. **Rook's graphs $K_n \square K_n$ (`rookGraph n`)**: exact distance formula, characterization
   and uniform length `2` of maximal geodesics for `2 ≤ n`, exact geodesic transversal number
   `n * n + 2 - 2 * n = (n - 1) ^ 2 + 1` for `1 ≤ n`, packing upper bound `n * n / 3` for
   `2 ≤ n`, and the asymptotic ratio lower bound `3 ≤ C`.
2. **Cartesian products of uniform geodesic graphs**: closure of `IsUniformGeodesic` under binary
   (`SimpleGraph.boxProd`) and finite indexed (`SimpleGraph.piBoxProd`) Cartesian products, and
   the resulting geodesic packing upper bounds in terms of factor vertex counts and diameters.
-/

public section

namespace Papers.arxiv_2210_15325

open SimpleGraph

/-! ### 1. Rook's Graphs `K_n □ K_n` and the Ratio Lower Bound `3 ≤ C` -/

section RookGraph

private lemma dist_boxProd_of_reachable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {x y : V × W} (hG : G.Reachable x.1 y.1) (hH : H.Reachable x.2 y.2) :
    (G □ H).dist x y = G.dist x.1 y.1 + H.dist x.2 y.2 := by
  have hGH : (G □ H).Reachable x y := reachable_boxProd.mpr ⟨hG, hH⟩
  exact Nat.cast_injective (R := ℕ∞) <| by
    rw [hGH.coe_dist_eq_edist, edist_boxProd, Nat.cast_add, hG.coe_dist_eq_edist,
      hH.coe_dist_eq_edist]

/-- The $n \times n$ rook's graph `K_n □ K_n` on `Fin n × Fin n`. -/
def rookGraph (n : ℕ) : SimpleGraph (Fin n × Fin n) :=
  (⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin n))

/-- Definitional expansion of `rookGraph`. -/
theorem rookGraph_def (n : ℕ) :
    rookGraph n = (⊤ : SimpleGraph (Fin n)) □ (⊤ : SimpleGraph (Fin n)) := by rfl

/-- Adjacency characterization in `rookGraph n`: two grid vertices are adjacent iff they share a
row or a column and are distinct. -/
@[simp, grind =]
theorem rookGraph_adj {n : ℕ} {x y : Fin n × Fin n} :
    (rookGraph n).Adj x y ↔ (x.1 ≠ y.1 ∧ x.2 = y.2) ∨ (x.2 ≠ y.2 ∧ x.1 = y.1) := by
  rw [rookGraph_def, boxProd_adj, top_adj, top_adj]

/-- Exact distance formula in `rookGraph n`. -/
theorem dist_rookGraph {n : ℕ} (x y : Fin n × Fin n) :
    (rookGraph n).dist x y =
      (if x.1 = y.1 then 0 else 1) + (if x.2 = y.2 then 0 else 1) := by
  classical
  have h1 : (⊤ : SimpleGraph (Fin n)).Reachable x.1 y.1 := by
    by_cases h : x.1 = y.1
    · rw [h]
    · exact Adj.reachable ((top_adj x.1 y.1).mpr h)
  have h2 : (⊤ : SimpleGraph (Fin n)).Reachable x.2 y.2 := by
    by_cases h : x.2 = y.2
    · rw [h]
    · exact Adj.reachable ((top_adj x.2 y.2).mpr h)
  rw [rookGraph_def, dist_boxProd_of_reachable h1 h2, dist_top, dist_top]

/-- For `2 ≤ n`, a walk `p : (rookGraph n).Walk x y` is a maximal geodesic iff it is a geodesic
whose endpoints differ in both coordinates. -/
theorem isMaximalGeodesic_rookGraph_iff {n : ℕ} (hn : 2 ≤ n) {x y : Fin n × Fin n}
    (p : (rookGraph n).Walk x y) :
    p.IsMaximalGeodesic ↔ p.IsGeodesic ∧ x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  rw [Walk.isMaximalGeodesic_iff_forall_adj]
  refine ⟨fun ⟨hp, hleft, hright⟩ ↦ ⟨hp, ?_, ?_⟩, fun ⟨hp, _, _⟩ ↦ ⟨hp, ?_, ?_⟩⟩
  · by_contra h1
    obtain ⟨a, ha⟩ := exists_ne x.1
    have hle := hleft (a, x.2) (rookGraph_adj.mpr (Or.inl ⟨ha, rfl⟩))
    rw [dist_rookGraph, dist_rookGraph] at hle
    dsimp only at hle
    split_ifs at hle <;> omega
  · by_contra h2
    obtain ⟨b, hb⟩ := exists_ne y.2
    have hle := hright (y.1, b) (rookGraph_adj.mpr (Or.inr ⟨hb.symm, rfl⟩))
    rw [dist_rookGraph, dist_rookGraph] at hle
    dsimp only at hle
    split_ifs at hle <;> omega
  · intro x' _
    rw [dist_rookGraph, dist_rookGraph]
    split_ifs <;> omega
  · intro y' _
    rw [dist_rookGraph, dist_rookGraph]
    split_ifs <;> omega

/-- For `2 ≤ n`, every maximal geodesic in `rookGraph n` has length `2`. -/
theorem length_eq_two_of_isMaximalGeodesic_rookGraph {n : ℕ} (hn : 2 ≤ n)
    {x y : Fin n × Fin n} {p : (rookGraph n).Walk x y} (hp : p.IsMaximalGeodesic) :
    p.length = 2 := by
  obtain ⟨hgeo, h1, h2⟩ := (isMaximalGeodesic_rookGraph_iff hn p).mp hp
  simp [Walk.isGeodesic_iff.mp hgeo, dist_rookGraph, h1, h2]

private lemma exists_L_triple_of_isMaximalGeodesic_rookGraph {n : ℕ} (hn : 2 ≤ n)
    {x y : Fin n × Fin n} {p : (rookGraph n).Walk x y} (hp : p.IsMaximalGeodesic) :
    ∃ g g' h h' : Fin n, g ≠ g' ∧ h ≠ h' ∧
      (g, h) ∈ p.support ∧ (g', h) ∈ p.support ∧ (g, h') ∈ p.support := by
  obtain ⟨_, h1, h2⟩ := (isMaximalGeodesic_rookGraph_iff hn p).mp hp
  have hlen := length_eq_two_of_isMaximalGeodesic_rookGraph hn hp
  cases p with
  | nil => simp at hlen
  | @cons _ z _ hxz q =>
    cases q with
    | nil => simp at hlen
    | @cons _ _ _ hzy r =>
      cases r with
      | cons _ _ => simp at hlen
      | nil =>
        rcases rookGraph_adj.mp hxz with ⟨hxz1, hxz2⟩ | ⟨hxz2, hxz1⟩ <;>
          rcases rookGraph_adj.mp hzy with ⟨hzy1, hzy2⟩ | ⟨hzy2, hzy1⟩
        · exact absurd (hxz2.trans hzy2) h2
        · refine ⟨z.1, x.1, z.2, y.2, hxz1.symm, hzy2, ?_, ?_, ?_⟩
          · simp [Prod.ext_iff]
          · rw [show (x.1, z.2) = x from Prod.ext rfl hxz2.symm]; exact List.mem_cons_self
          · rw [show (z.1, y.2) = y from Prod.ext hzy1 rfl]; simp
        · refine ⟨z.1, y.1, z.2, x.2, hzy1, hxz2.symm, ?_, ?_, ?_⟩
          · simp [Prod.ext_iff]
          · rw [show (y.1, z.2) = y from Prod.ext rfl hzy2]; simp
          · rw [show (z.1, x.2) = x from Prod.ext hxz1.symm rfl]; exact List.mem_cons_self
        · exact absurd (hxz1.trans hzy1) h1

private lemma isMaximalGeodesic_rookGraph_L_walk {n : ℕ} (hn : 2 ≤ n)
    {g g' h h' : Fin n} (hg : g ≠ g') (hh : h ≠ h') :
    (Walk.cons (v := (g, h)) (rookGraph_adj.mpr (Or.inl ⟨hg.symm, rfl⟩))
      (Walk.cons (v := (g, h')) (rookGraph_adj.mpr (Or.inr ⟨hh, rfl⟩)) .nil) :
        (rookGraph n).Walk (g', h) (g, h')).IsMaximalGeodesic := by
  rw [isMaximalGeodesic_rookGraph_iff hn]
  refine ⟨Walk.isGeodesic_iff.mpr ?_, hg.symm, hh⟩
  simp [dist_rookGraph, hg.symm, hh]

/-- For `2 ≤ n`, the complement of `S_0 = {(0, j) | j < n - 1} ∪ {(i, n - 1) | 0 < i}` is a
geodesic transversal of `rookGraph n` of cardinality `(n - 1) ^ 2 + 1`. -/
private lemma geodesicTransversalNum_rookGraph_le {n : ℕ} (hn : 2 ≤ n) :
    (rookGraph n).geodesicTransversalNum ≤ n * n + 2 - 2 * n := by
  classical
  let f : Fin (n - 1) × Fin (n - 1) ↪ Fin n × Fin n :=
    { toFun := fun p ↦ (⟨p.1.val + 1, by omega⟩, ⟨p.2.val, by omega⟩)
      inj' := fun p q h ↦ by
        simp only [Prod.mk.injEq, Fin.ext_iff] at h
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext h.2) }
  let corner : Fin n × Fin n := (⟨0, by omega⟩, ⟨n - 1, by omega⟩)
  let T₀ : Finset (Fin n × Fin n) := insert corner (Finset.univ.map f)
  have hcorner_notMem : corner ∉ Finset.univ.map f := by
    simp only [Finset.mem_map, Finset.mem_univ, true_and, not_exists]
    intro x h
    have hx := congrArg (fun q : Fin n × Fin n ↦ q.1.val) h
    change x.1.val + 1 = 0 at hx
    omega
  have hmem : ∀ p : Fin n × Fin n,
      p ∈ T₀ ↔ (p.1.val = 0 ∧ p.2.val = n - 1) ∨ (0 < p.1.val ∧ p.2.val < n - 1) := by
    intro p
    simp only [T₀, Finset.mem_insert, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨q, hq⟩)
      · exact Or.inl ⟨rfl, rfl⟩
      · have h1 := congrArg (fun r : Fin n × Fin n ↦ r.1.val) hq
        have h2 := congrArg (fun r : Fin n × Fin n ↦ r.2.val) hq
        change q.1.val + 1 = p.1.val at h1
        change q.2.val = p.2.val at h2
        have hq2 := q.2.isLt
        exact Or.inr ⟨by omega, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))
      · refine Or.inr ⟨(⟨p.1.val - 1, by have := p.1.isLt; omega⟩, ⟨p.2.val, by omega⟩), ?_⟩
        apply Prod.ext <;> apply Fin.ext
        · change (p.1.val - 1) + 1 = p.1.val; omega
        · change p.2.val = p.2.val; rfl
  have hnotMem : ∀ p : Fin n × Fin n,
      p ∉ T₀ ↔ (p.1.val = 0 ∧ p.2.val < n - 1) ∨ (0 < p.1.val ∧ p.2.val = n - 1) := by
    intro p
    rw [hmem]
    have hp1 := p.1.isLt
    have hp2 := p.2.isLt
    omega
  have hT₀ : (rookGraph n).IsGeodesicTransversal (T₀ : Set (Fin n × Fin n)) := by
    intro u v p hp
    obtain ⟨g, g', h, h', hg, hh, hgh, hg'h, hgh'⟩ :=
      exists_L_triple_of_isMaximalGeodesic_rookGraph hn hp
    by_contra! hnone
    have h1 := (hnotMem (g, h)).mp (hnone (g, h) hgh)
    have h2 := (hnotMem (g', h)).mp (hnone (g', h) hg'h)
    have h3 := (hnotMem (g, h')).mp (hnone (g, h') hgh')
    dsimp at h1 h2 h3
    have hgv : g.val ≠ g'.val := fun h' ↦ hg (Fin.ext h')
    have hhv : h.val ≠ h'.val := fun h' ↦ hh (Fin.ext h')
    omega
  have hcard : T₀.card = n * n + 2 - 2 * n := by
    rw [Finset.card_insert_of_notMem hcorner_notMem, Finset.card_map, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : (m + 1) * (m + 1) + 2 - 2 * (m + 1) = m * m + 1 := by
      have hmul : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
      omega
    simpa [Nat.add_sub_cancel] using hm.symm
  exact (geodesicTransversalNum_le_of_isGeodesicTransversal hT₀).trans_eq hcard

private lemma card_sdiff_geodesicTransversal_rookGraph_le {n : ℕ} (hn : 2 ≤ n)
    {T : Finset (Fin n × Fin n)} (hT : (rookGraph n).IsGeodesicTransversal (T : Set _)) :
    (Finset.univ \ T).card ≤ 2 * n - 2 := by
  classical
  let S : Finset (Fin n × Fin n) := Finset.univ \ T
  have hnoL : ∀ g g' h h' : Fin n,
      (g, h) ∈ S → (g', h) ∈ S → (g, h') ∈ S → g = g' ∨ h = h' := by
    intro g g' h h' hgh hg'h hgh'
    by_contra! hne
    obtain ⟨w, hwp, hwT⟩ :=
      hT _ (isMaximalGeodesic_rookGraph_L_walk hn hne.1 hne.2)
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hwp
    rcases hwp with rfl | rfl | rfl
    · exact (Finset.mem_sdiff.mp hg'h).2 hwT
    · exact (Finset.mem_sdiff.mp hgh).2 hwT
    · exact (Finset.mem_sdiff.mp hgh').2 hwT
  let row (i : Fin n) : Finset (Fin n) := Finset.univ.filter fun j ↦ (i, j) ∈ S
  let Rmulti : Finset (Fin n) := Finset.univ.filter fun i ↦ 2 ≤ (row i).card
  let Cmulti : Finset (Fin n) := Finset.univ.filter fun j ↦ ∃ i ∈ Rmulti, (i, j) ∈ S
  let Smulti : Finset (Fin n × Fin n) := S.filter fun p ↦ p.1 ∈ Rmulti
  let Srest : Finset (Fin n × Fin n) := S.filter fun p ↦ p.1 ∉ Rmulti
  have hS_split : S.card = Smulti.card + Srest.card :=
    (Finset.card_filter_add_card_filter_not (s := S) (fun p : Fin n × Fin n ↦ p.1 ∈ Rmulti)).symm
  have hSmulti_le : Smulti.card ≤ Cmulti.card := by
    refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
    · intro p hp
      simp only [Smulti, Finset.mem_coe, Finset.mem_filter] at hp
      simp only [Cmulti, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨p.1, hp.2, hp.1⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Smulti, Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have hcard : 1 < (row p₁.1).card := by
        simp only [Rmulti, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁
        omega
      obtain ⟨j', hj', hj'ne⟩ := Finset.exists_mem_ne hcard p₁.2
      simp only [row, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      have hp₂' : (p₂.1, p₁.2) ∈ S := heq ▸ hp₂.1
      rcases hnoL p₁.1 p₂.1 p₁.2 j' hp₁.1 hp₂' hj' with h1 | h2
      · exact Prod.ext h1 heq
      · exact absurd h2.symm hj'ne
  have hSrest_le : Srest.card ≤ (Finset.univ \ Rmulti).card := by
    refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
    · intro p hp
      simp only [Srest, Finset.mem_coe, Finset.mem_filter] at hp
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hp.2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Srest, Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      have hcard : (row p₁.1).card ≤ 1 := by
        simp only [Rmulti, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁
        omega
      have hp₁row : p₁.2 ∈ row p₁.1 := by
        simp only [row, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hp₁.1
      have hp₂row : p₂.2 ∈ row p₁.1 := by
        simp only [row, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [heq]
        exact hp₂.1
      exact Prod.ext heq (Finset.card_le_one.mp hcard _ hp₁row _ hp₂row)
  have hC_le : Cmulti.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hR_le : Rmulti.card ≤ n := (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hdiff_R : (Finset.univ \ Rmulti).card = n - Rmulti.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  by_cases hCfull : Cmulti.card = n
  · have hCuniv : Cmulti = Finset.univ := Finset.eq_univ_of_card Cmulti (by simpa using hCfull)
    have hSrest_empty : Srest = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      have hpC : p.2 ∈ Cmulti := hCuniv ▸ Finset.mem_univ p.2
      simp only [Cmulti, Finset.mem_filter, Finset.mem_univ, true_and] at hpC
      obtain ⟨i, hiR, hiS⟩ := hpC
      have hcard : 1 < (row i).card := by
        simp only [Rmulti, Finset.mem_filter, Finset.mem_univ, true_and] at hiR
        omega
      obtain ⟨j', hj', hj'ne⟩ := Finset.exists_mem_ne hcard p.2
      simp only [row, Finset.mem_filter, Finset.mem_univ, true_and] at hj'
      simp only [Srest, Finset.mem_filter] at hp
      rcases hnoL i p.1 p.2 j' hiS hp.1 hj' with h1 | h2
      · exact hp.2 (h1 ▸ hiR)
      · exact hj'ne h2.symm
    rw [hS_split, hSrest_empty, Finset.card_empty]
    omega
  · by_cases hR0 : Rmulti.card = 0
    · have hRempty : Rmulti = ∅ := Finset.card_eq_zero.mp hR0
      have hSmulti_empty : Smulti = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        simp only [Smulti, Finset.mem_filter, hRempty, Finset.notMem_empty, and_false] at hp
      rw [hS_split, hSmulti_empty, Finset.card_empty]
      omega
    · have hS_eq : (Finset.univ \ T).card = Smulti.card + Srest.card := hS_split
      have hR_pos : 1 ≤ Rmulti.card := Nat.pos_of_ne_zero hR0
      have hC_lt : Cmulti.card < n := lt_of_le_of_ne hC_le hCfull
      omega

/-- For `1 ≤ n`, the geodesic transversal number of the rook's graph `rookGraph n` equals
`n * n + 2 - 2 * n`. -/
theorem geodesicTransversalNum_rookGraph {n : ℕ} (hn : 1 ≤ n) :
    (rookGraph n).geodesicTransversalNum = n * n + 2 - 2 * n := by
  by_cases hn1 : n = 1
  · subst hn1
    have _ : Nonempty (Fin 1 × Fin 1) := ⟨(0, 0)⟩
    have h1 := one_le_geodesicTransversalNum (rookGraph 1)
    have h2 : (rookGraph 1).geodesicTransversalNum ≤ 1 := by
      simpa using (rookGraph 1).geodesicTransversalNum_le_card
    omega
  · have hn2 : 2 ≤ n := by omega
    refine le_antisymm (geodesicTransversalNum_rookGraph_le hn2) ?_
    obtain ⟨T, hTcard, hT⟩ := (rookGraph n).exists_finset_card_eq_geodesicTransversalNum
    have hS_le := card_sdiff_geodesicTransversal_rookGraph_le hn2 hT
    have hcard : (Finset.univ \ T).card = n * n - T.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin]
    have hT_le : T.card ≤ n * n := by
      simpa [Fintype.card_prod, Fintype.card_fin] using Finset.card_le_univ T
    omega

/-- For `1 ≤ n`, `(rookGraph n).geodesicTransversalNum = (n - 1) ^ 2 + 1`. -/
theorem geodesicTransversalNum_rookGraph_eq_sq {n : ℕ} (hn : 1 ≤ n) :
    (rookGraph n).geodesicTransversalNum = (n - 1) ^ 2 + 1 := by
  rw [geodesicTransversalNum_rookGraph hn]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hmul : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by ring
  have hsq : m ^ 2 = m * m := by ring
  rw [Nat.add_sub_cancel, hsq]
  omega

/-- For `2 ≤ n`, `(rookGraph n).geodesicPackingNum ≤ n * n / 3`. -/
theorem geodesicPackingNum_rookGraph_le {n : ℕ} (hn : 2 ≤ n) :
    (rookGraph n).geodesicPackingNum ≤ n * n / 3 := by
  have hle := geodesicPackingNum_le_card_div_of_forall_length (G := rookGraph n) (d := 2)
    fun _ _ p hp ↦ (length_eq_two_of_isMaximalGeodesic_rookGraph hn hp).ge
  simpa [Fintype.card_prod, Fintype.card_fin] using hle

/-- Every uniform upper bound `C` on `gt(G) / gpack(G)` over finite nonempty graphs satisfies
`3 ≤ C`, witnessed by the rook's graphs `rookGraph n` as `n → ∞`. -/
theorem three_le_ratio_of_rookGraph {C : ℝ}
    (h : ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V),
      (G.geodesicTransversalNum : ℝ) / (G.geodesicPackingNum : ℝ) ≤ C) :
    3 ≤ C := by
  by_contra! hlt
  have hδ : 0 < 3 - C := sub_pos.mpr hlt
  obtain ⟨m, hm⟩ := exists_nat_gt (6 / (3 - C))
  let n : ℕ := m + 2
  have hn2 : 2 ≤ n := by omega
  have _ : Nonempty (Fin n × Fin n) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_lt : 6 / (3 - C) < (n : ℝ) := by
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (by omega)
    linarith
  have hC_lt : C < 3 - 6 / (n : ℝ) := by
    have h6 : 6 / (n : ℝ) < 3 - C := by
      rw [div_lt_iff₀ hn_pos]
      have := (div_lt_iff₀ hδ).mp hm_lt
      linarith
    linarith
  have hratio := h (Fin n × Fin n) (rookGraph n)
  have hgt_eq : ((rookGraph n).geodesicTransversalNum : ℝ) = (n : ℝ) * n - 2 * n + 2 := by
    rw [geodesicTransversalNum_rookGraph (by omega)]
    have h2n_le : 2 * n ≤ n * n := by
      have : 2 ≤ n := hn2
      nlinarith
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  have hgp_pos : (0 : ℝ) < ((rookGraph n).geodesicPackingNum : ℝ) :=
    Nat.cast_pos.mpr (one_le_geodesicPackingNum (rookGraph n))
  have hgp_le : ((rookGraph n).geodesicPackingNum : ℝ) ≤ (n : ℝ) * n / 3 := by
    have h1 : 3 * (rookGraph n).geodesicPackingNum ≤ n * n := by
      have h2 := geodesicPackingNum_rookGraph_le hn2
      have h3 : 3 * (n * n / 3) ≤ n * n := Nat.mul_div_le (n * n) 3
      nlinarith
    have h1r : (3 : ℝ) * ((rookGraph n).geodesicPackingNum : ℝ) ≤ (n : ℝ) * n := by
      exact_mod_cast h1
    linarith
  have hlow : 3 - 6 / (n : ℝ) < ((rookGraph n).geodesicTransversalNum : ℝ) /
      ((rookGraph n).geodesicPackingNum : ℝ) := by
    have hdiv_le : ((n : ℝ) * n - 2 * n + 2) / ((n : ℝ) * n / 3) ≤
        ((rookGraph n).geodesicTransversalNum : ℝ) / ((rookGraph n).geodesicPackingNum : ℝ) := by
      rw [hgt_eq]
      have hnum_nonneg : 0 ≤ (n : ℝ) * n - 2 * n + 2 := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
        nlinarith
      exact div_le_div_of_nonneg_left hnum_nonneg hgp_pos hgp_le
    have hstrict : 3 - 6 / (n : ℝ) < ((n : ℝ) * n - 2 * n + 2) / ((n : ℝ) * n / 3) := by
      have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
      have hdiff : ((n : ℝ) * n - 2 * n + 2) / ((n : ℝ) * n / 3) - (3 - 6 / (n : ℝ)) =
          6 / ((n : ℝ) * n) := by
        field_simp [hne]
        ring
      have hpos : 0 < 6 / ((n : ℝ) * n) := by positivity
      linarith
    exact lt_of_lt_of_le hstrict hdiv_le
  linarith

end RookGraph

/-! ### 2. Cartesian Products of Uniform Geodesic Graphs -/

section UniformGeodesicProducts

/-- For `1 ≤ n`, the rook's graph `rookGraph n` is uniform geodesic. -/
theorem isUniformGeodesic_rookGraph {n : ℕ} (hn : 1 ≤ n) :
    IsUniformGeodesic (rookGraph n) := by
  rw [isUniformGeodesic_iff]
  rcases eq_or_lt_of_le hn with rfl | hn2
  · intro u v p hp
    obtain rfl : u = v := Subsingleton.elim u v
    have hlen : p.length = 0 := by simpa [Walk.isGeodesic_iff] using hp.isGeodesic
    rw [hlen, ediam_eq_zero_of_subsingleton, Nat.cast_zero]
  · intro u v p hp
    have hlen : p.length = 2 := length_eq_two_of_isMaximalGeodesic_rookGraph hn2 hp
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hconn_top : (⊤ : SimpleGraph (Fin n)).Connected :=
      ⟨fun a b ↦ by
        by_cases hab : a = b
        · rw [hab]
        · exact Adj.reachable ((top_adj a b).mpr hab)⟩
    have hreach : ∀ x y : Fin n × Fin n, (rookGraph n).Reachable x y := fun x y ↦
      reachable_boxProd.mpr ⟨hconn_top x.1 y.1, hconn_top x.2 y.2⟩
    have hed : (rookGraph n).ediam = 2 := by
      refine le_antisymm (ediam_le_of_edist_le fun x y ↦ ?_) ?_
      · rw [← (hreach x y).coe_dist_eq_edist, dist_rookGraph,
          show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl, Nat.cast_le]
        split_ifs <;> omega
      · let x : Fin n × Fin n := (⟨0, by omega⟩, ⟨0, by omega⟩)
        let y : Fin n × Fin n := (⟨1, by omega⟩, ⟨1, by omega⟩)
        have hxy : (rookGraph n).edist x y = 2 := by
          rw [← (hreach x y).coe_dist_eq_edist, dist_rookGraph]
          simp [x, y, Fin.ext_iff]
        exact hxy ▸ edist_le_ediam
    rw [hlen, hed, Nat.cast_ofNat]

private lemma ediam_boxProd {V W : Type*} [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G □ H).ediam = G.ediam + H.ediam := by
  refine le_antisymm ?_ ?_
  · refine ediam_le_of_edist_le fun x y ↦ ?_
    rw [edist_boxProd]
    exact add_le_add edist_le_ediam edist_le_ediam
  · by_cases htopG : G.ediam = ⊤
    · have hprod_top : (G □ H).ediam = ⊤ := by
        rw [ediam_eq_top]
        intro b hb
        obtain ⟨u₁, v₁, hlt⟩ := (ediam_eq_top.mp htopG) b hb
        obtain ⟨h₀⟩ := ‹Nonempty W›
        refine ⟨(u₁, h₀), (v₁, h₀), ?_⟩
        rw [edist_boxProd, edist_self, add_zero]
        exact hlt
      rw [hprod_top]
      exact le_top
    · by_cases htopH : H.ediam = ⊤
      · have hprod_top : (G □ H).ediam = ⊤ := by
          rw [ediam_eq_top]
          intro b hb
          obtain ⟨u₂, v₂, hlt⟩ := (ediam_eq_top.mp htopH) b hb
          obtain ⟨g₀⟩ := ‹Nonempty V›
          refine ⟨(g₀, u₂), (g₀, v₂), ?_⟩
          rw [edist_boxProd, edist_self, zero_add]
          exact hlt
        rw [hprod_top]
        exact le_top
      · obtain ⟨u₁, v₁, hu₁v₁⟩ := exists_edist_eq_ediam_of_ne_top htopG
        obtain ⟨u₂, v₂, hu₂v₂⟩ := exists_edist_eq_ediam_of_ne_top htopH
        calc G.ediam + H.ediam
            = G.edist u₁ v₁ + H.edist u₂ v₂ := by rw [hu₁v₁, hu₂v₂]
          _ = (G □ H).edist (u₁, u₂) (v₁, v₂) :=
            (edist_boxProd (G := G) (H := H) (u₁, u₂) (v₁, v₂)).symm
          _ ≤ (G □ H).ediam := edist_le_ediam

/-- Binary Cartesian products of uniform geodesic graphs are uniform geodesic. -/
theorem isUniformGeodesic_boxProd {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsUniformGeodesic G) (hH : IsUniformGeodesic H) :
    IsUniformGeodesic (G □ H) := by
  rw [isUniformGeodesic_iff]
  intro x y p hp
  have : Nonempty V := ⟨x.1⟩
  have : Nonempty W := ⟨x.2⟩
  have hp_fa := (Walk.isMaximalGeodesic_iff_forall_adj p).mp hp
  have hreachGH : (G □ H).Reachable x y := ⟨p⟩
  obtain ⟨hreachG, hreachH⟩ := reachable_boxProd.mp hreachGH
  obtain ⟨qG, hqG_len⟩ := hreachG.exists_walk_length_eq_dist
  obtain ⟨qH, hqH_len⟩ := hreachH.exists_walk_length_eq_dist
  have hqG_max : qG.IsMaximalGeodesic := by
    rw [Walk.isMaximalGeodesic_iff_forall_adj]
    refine ⟨Walk.isGeodesic_iff.mpr hqG_len, fun x' hx' ↦ ?_, fun y' hy' ↦ ?_⟩
    · have hle := hp_fa.2.1 (x', x.2) (boxProd_adj.mpr (Or.inl ⟨hx', rfl⟩))
      rw [dist_boxProd_of_reachable (x := (x', x.2)) (hx'.reachable.trans hreachG) hreachH,
        dist_boxProd_of_reachable hreachG hreachH] at hle
      dsimp at hle
      omega
    · have hle := hp_fa.2.2 (y', y.2) (boxProd_adj.mpr (Or.inl ⟨hy', rfl⟩))
      rw [dist_boxProd_of_reachable hreachG hreachH,
        dist_boxProd_of_reachable (y := (y', y.2)) (hreachG.trans hy'.reachable) hreachH] at hle
      dsimp at hle
      omega
  have hqH_max : qH.IsMaximalGeodesic := by
    rw [Walk.isMaximalGeodesic_iff_forall_adj]
    refine ⟨Walk.isGeodesic_iff.mpr hqH_len, fun x' hx' ↦ ?_, fun y' hy' ↦ ?_⟩
    · have hle := hp_fa.2.1 (x.1, x') (boxProd_adj.mpr (Or.inr ⟨hx', rfl⟩))
      rw [dist_boxProd_of_reachable (x := (x.1, x')) hreachG (hx'.reachable.trans hreachH),
        dist_boxProd_of_reachable hreachG hreachH] at hle
      dsimp at hle
      omega
    · have hle := hp_fa.2.2 (y.1, y') (boxProd_adj.mpr (Or.inr ⟨hy', rfl⟩))
      rw [dist_boxProd_of_reachable hreachG hreachH,
        dist_boxProd_of_reachable (y := (y.1, y')) hreachG (hreachH.trans hy'.reachable)] at hle
      dsimp at hle
      omega
  have hedG : G.edist x.1 y.1 = G.ediam := by
    rw [← hreachG.coe_dist_eq_edist, ← hqG_len]
    exact hG.length_eq_ediam hqG_max
  have hedH : H.edist x.2 y.2 = H.ediam := by
    rw [← hreachH.coe_dist_eq_edist, ← hqH_len]
    exact hH.length_eq_ediam hqH_max
  rw [Walk.isGeodesic_iff.mp hp_fa.1, hreachGH.coe_dist_eq_edist,
    edist_boxProd, hedG, hedH, ediam_boxProd]

/-- Finite indexed Cartesian products `SimpleGraph.piBoxProd G` of uniform geodesic graphs are
uniform geodesic (`prp:CP-uniform-geodesic-graphs`, specializing to `ι = Fin r` for `1 ≤ r`). -/
theorem isUniformGeodesic_piBoxProd {ι : Type*} [Finite ι] {V : ι → Type*}
    {G : ∀ i, SimpleGraph (V i)} (hG : ∀ i, IsUniformGeodesic (G i)) :
    IsUniformGeodesic (piBoxProd G) := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  rw [isUniformGeodesic_iff]
  intro x y p hp
  have : ∀ i, Nonempty (V i) := fun i ↦ ⟨x i⟩
  have hp_fa := (Walk.isMaximalGeodesic_iff_forall_adj p).mp hp
  have hreachP : (piBoxProd G).Reachable x y := ⟨p⟩
  have hreach : ∀ i, (G i).Reachable (x i) (y i) := reachable_piBoxProd_iff.mp hreachP
  have hcoord : ∀ i, (G i).edist (x i) (y i) = (G i).ediam := fun i ↦ by
    obtain ⟨q, hq_len⟩ := (hreach i).exists_walk_length_eq_dist
    have hq_max : q.IsMaximalGeodesic := by
      rw [Walk.isMaximalGeodesic_iff_forall_adj]
      refine ⟨Walk.isGeodesic_iff.mpr hq_len, fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · have hle := hp_fa.2.1 (Function.update x i a)
          (piBoxProd_adj.mpr ⟨i, by simpa using ha, fun j hj ↦ Function.update_of_ne hj a x⟩)
        have hr : ∀ j, (G j).Reachable (Function.update x i a j) (y j) := fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa using ha.reachable.trans (hreach j)
          · rw [Function.update_of_ne hji]; exact hreach j
        rw [dist_piBoxProd_of_reachable hr, dist_piBoxProd_of_reachable hreach] at hle
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (G j).dist (Function.update x i a j) (y j))
            (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ (fun j ↦ (G j).dist (x j) (y j))
            (Finset.mem_univ i)] at hle
        have hsum_eq : ∑ j ∈ Finset.univ.erase i, (G j).dist (Function.update x i a j) (y j) =
            ∑ j ∈ Finset.univ.erase i, (G j).dist (x j) (y j) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp only [Function.update_self] at hle
        omega
      · have hle := hp_fa.2.2 (Function.update y i b)
          (piBoxProd_adj.mpr ⟨i, by simpa using hb,
            fun j hj ↦ (Function.update_of_ne hj b y).symm⟩)
        have hr : ∀ j, (G j).Reachable (x j) (Function.update y i b j) := fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa using (hreach j).trans hb.reachable
          · rw [Function.update_of_ne hji]; exact hreach j
        rw [dist_piBoxProd_of_reachable hreach, dist_piBoxProd_of_reachable hr] at hle
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ (G j).dist (x j) (y j))
            (Finset.mem_univ i),
          ← Finset.add_sum_erase Finset.univ
            (fun j ↦ (G j).dist (x j) (Function.update y i b j)) (Finset.mem_univ i)] at hle
        have hsum_eq : ∑ j ∈ Finset.univ.erase i, (G j).dist (x j) (Function.update y i b j) =
            ∑ j ∈ Finset.univ.erase i, (G j).dist (x j) (y j) :=
          Finset.sum_congr rfl fun j hj ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp only [Function.update_self] at hle
        omega
    rw [← (hreach i).coe_dist_eq_edist, ← hq_len]
    exact (hG i).length_eq_ediam hq_max
  rw [Walk.isGeodesic_iff.mp hp_fa.1, hreachP.coe_dist_eq_edist,
    edist_piBoxProd, ediam_piBoxProd]
  exact Finset.sum_congr rfl fun i _ ↦ hcoord i

/-- Packing upper bound for the binary Cartesian product of finite nonempty uniform geodesic
graphs. -/
theorem geodesicPackingNum_boxProd_le {V W : Type*} [Fintype V] [Nonempty V]
    [Fintype W] [Nonempty W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hG : IsUniformGeodesic G) (hH : IsUniformGeodesic H) :
    (G □ H).geodesicPackingNum ≤
      (Fintype.card V * Fintype.card W) / (G.diam + H.diam + 1) := by
  have hGH : IsUniformGeodesic (G □ H) := isUniformGeodesic_boxProd hG hH
  have hd : (G □ H).diam = G.diam + H.diam := by
    have hfinG := connected_iff_ediam_ne_top.mp hG.connected
    have hfinH := connected_iff_ediam_ne_top.mp hH.connected
    have hed : (G □ H).ediam = ((G.diam + H.diam : ℕ) : ℕ∞) := by
      rw [ediam_boxProd, Nat.cast_add, natCast_diam_eq_ediam_iff.mpr hfinG,
        natCast_diam_eq_ediam_iff.mpr hfinH]
    rw [diam, hed, ENat.toNat_natCast]
  have hle := geodesicPackingNum_le_card_div_of_forall_length (G := G □ H)
    (d := G.diam + H.diam) fun _ _ p hp ↦ by
      rw [← hd, hGH.length_eq_diam hp]
  simpa [Fintype.card_prod] using hle

/-- Packing upper bound for finite Cartesian products of finite nonempty uniform geodesic graphs
(`prp:CP-uniform-geodesic-graphs` Corollary, specializing to `ι = Fin r` for `1 ≤ r`). -/
theorem geodesicPackingNum_piBoxProd_le {ι : Type*} [Fintype ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {G : ∀ i, SimpleGraph (V i)}
    (hG : ∀ i, IsUniformGeodesic (G i)) :
    (piBoxProd G).geodesicPackingNum ≤
      (∏ i, Fintype.card (V i)) / ((∑ i, (G i).diam) + 1) := by
  let := Classical.decEq ι
  have hprod : IsUniformGeodesic (piBoxProd G) := isUniformGeodesic_piBoxProd hG
  have hd : (piBoxProd G).diam = ∑ i, (G i).diam :=
    diam_piBoxProd_of_connected fun i ↦ (hG i).connected
  have hle := geodesicPackingNum_le_card_div_of_forall_length (G := piBoxProd G)
    (d := ∑ i, (G i).diam) fun _ _ p hp ↦ by
      rw [← hd, hprod.length_eq_diam hp]
  simpa [Fintype.card_pi] using hle

end UniformGeodesicProducts

end Papers.arxiv_2210_15325
