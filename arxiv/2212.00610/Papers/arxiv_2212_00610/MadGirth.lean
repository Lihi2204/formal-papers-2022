module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel W. Cranston, Hudson LaFayette, "The
   $t$-Tone Chromatic Number of Classes of Sparse Graphs", arXiv:2212.00610v1,
   https://arxiv.org/abs/2212.00610. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00610.MadThreads
public import Papers.arxiv_2212_00610.Planar
public import Papers.arxiv_2212_00610.PlanarGirth

import Mathlib.Tactic

/-!
# $2$-Tone Chromatic Number of Sparse Graphs and Girth-$12$ Planar Graphs

This module proves that every finite graph $G$ with $\mathrm{mad}(G) < 12/5$ satisfies
$\tau_2(G) \le \max\{7, \lceil \sqrt{2\Delta(G) + 1/4} + 5/2 \rceil\}$ (`thm3_5_mad`), and
deduces that every finite topologically planar graph $G$ of girth at least $12$ and maximum degree
$\Delta(G) \ge 7$ has exact $2$-tone chromatic number
$\tau_2(G) = \lceil \sqrt{2\Delta(G) + 1/4} + 5/2 \rceil$ (`thm3_5_planar_girth_twelve`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2212_00610.thm3_5_mad`: upper bound on `G.tToneChromaticNumber 2` for finite
  graphs with `G.maxAverageDegree < 12 / 5`.
* `Papers.arxiv_2212_00610.thm3_5_planar_girth_twelve`: exact formula for
  `G.tToneChromaticNumber 2` on finite topologically planar graphs of girth at least `12` with
  `7 ≤ G.maxDegree`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2212.00610v1`):
- Section 3, Theorem 3.5 (`\label{thm:mad}` / `\label{thm: 2-tone coloring girth 12 graphs}`,
  lines 621–793): `thm3_5_mad` and `thm3_5_planar_girth_twelve`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2212_00610

open SimpleGraph

/-! ### 1. Arithmetic and Degree-Bound Helpers -/

private noncomputable def madBound (d : ℕ) : ℕ :=
  max 7 ⌈Real.sqrt (2 * (d : ℝ) + 1 / 4) + 5 / 2⌉₊

private lemma seven_le_madBound (d : ℕ) : 7 ≤ madBound d :=
  le_max_left _ _

private lemma madBound_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : madBound d₁ ≤ madBound d₂ := by
  refine max_le_max_left 7 (Nat.ceil_mono ?_)
  have hd : (d₁ : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast h
  have hsq : Real.sqrt (2 * (d₁ : ℝ) + 1 / 4) ≤ Real.sqrt (2 * (d₂ : ℝ) + 1 / 4) :=
    Real.sqrt_le_sqrt (by linarith)
  linarith

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  rw [Nat.choose_two_right]
  have heven : Even (m * (m - 1)) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · refine ⟨(2 * k + 1) * k, ?_⟩
      have hsub : 2 * k + 1 - 1 = 2 * k := by omega
      rw [hsub]; ring
  rcases heven with ⟨q, hq⟩
  omega

private lemma le_choose_two_madBound_sub_two (d : ℕ) : d ≤ (madBound d - 2).choose 2 := by
  set k := madBound d
  have hk7 : 7 ≤ k := seven_le_madBound d
  have hk_ge : Real.sqrt (2 * (d : ℝ) + 1 / 4) + 5 / 2 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 7 _))
  set m := k - 2
  have hm_ge : 5 ≤ m := by omega
  have hm_cast : (m : ℝ) = (k : ℝ) - 2 := by
    simpa [m] using Nat.cast_sub (by omega : 2 ≤ k) (R := ℝ)
  have hsq_le : Real.sqrt (2 * (d : ℝ) + 1 / 4) ≤ (m : ℝ) - 1 / 2 := by linarith
  have hsq_nonneg : 0 ≤ Real.sqrt (2 * (d : ℝ) + 1 / 4) := Real.sqrt_nonneg _
  have hmul : 2 * (d : ℝ) + 1 / 4 ≤ ((m : ℝ) - 1 / 2) ^ 2 := by
    have h1 := sq_le_sq' (by linarith) hsq_le
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hreal : 2 * (d : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 1) := by linarith
  have hm1_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    simpa using Nat.cast_sub (by omega : 1 ≤ m) (R := ℝ)
  have hnat : 2 * d ≤ m * (m - 1) := by
    exact_mod_cast (by rwa [← hm1_cast] at hreal : (2 * d : ℝ) ≤ (m : ℝ) * ((m - 1 : ℕ) : ℝ))
  have hch := two_mul_choose_two m
  omega

private lemma seven_le_ceil_sqrt_of_seven_le {d : ℕ} (hd : 7 ≤ d) :
    7 ≤ ⌈Real.sqrt (2 * (d : ℝ) + 1 / 4) + 5 / 2⌉₊ := by
  have hd_real : (7 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hsqrt : (7 / 2 : ℝ) < Real.sqrt (2 * (d : ℝ) + 1 / 4) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hlt : (6 : ℝ) < Real.sqrt (2 * (d : ℝ) + 1 / 4) + 5 / 2 := by linarith
  have h6 : 6 < ⌈Real.sqrt (2 * (d : ℝ) + 1 / 4) + 5 / 2⌉₊ :=
    Nat.lt_ceil.mpr (by norm_num; linarith)
  omega

private lemma star_lower_bound_local {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hΔ : 1 ≤ G.maxDegree) :
    ⌈Real.sqrt (2 * (G.maxDegree : ℝ) + 1 / 4) + 5 / 2⌉₊ ≤ G.tToneChromaticNumber 2 := by
  classical
  set k := G.tToneChromaticNumber 2
  obtain ⟨f, hf⟩ := (G.tToneChromaticNumber_spec 2).exists_isTToneColoring
  have hf' := isTToneColoring_iff.mp hf
  have hneV : Nonempty V := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have : G.maxDegree = 0 := by
      rw [SimpleGraph.maxDegree_eq_zero_iff]
      ext u v
      exact isEmptyElim u
    omega
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hsub : (G.neighborFinset v).image f ⊆ (Finset.univ \ f v).powersetCard 2 := by
    intro S hS
    rcases Finset.mem_image.mp hS with ⟨u, hu, rfl⟩
    have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have hinter : (f v ∩ f u).card < 1 := by
      have hlt := hf'.2 (G.ne_of_adj hadj)
      rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj] at hlt
      exact_mod_cast hlt
    refine Finset.mem_powersetCard.mpr ⟨fun c hc ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, ?_⟩,
      hf'.1 u⟩
    intro hcv
    have hpos : 0 < (f v ∩ f u).card := Finset.card_pos.mpr ⟨c, Finset.mem_inter.mpr ⟨hcv, hc⟩⟩
    omega
  have hinj : Set.InjOn f (G.neighborFinset v : Set V) := by
    intro u₁ hu₁ u₂ hu₂ heq
    by_contra hne
    have h1 : G.Adj u₁ v := ((G.mem_neighborFinset v u₁).mp hu₁).symm
    have h2 : G.Adj v u₂ := (G.mem_neighborFinset v u₂).mp hu₂
    have hed : G.edist u₁ u₂ ≤ 2 := by
      simpa using G.edist_le (Walk.cons h1 (Walk.cons h2 Walk.nil))
    have hlt := lt_of_lt_of_le (hf'.2 hne) hed
    rw [heq, Finset.inter_self, hf'.1 u₂] at hlt
    exact lt_irrefl _ hlt
  have hΔ_le : G.maxDegree ≤ (k - 2).choose 2 := by
    calc
      G.maxDegree = G.degree v := hv
      _ = #(G.neighborFinset v) := (G.card_neighborFinset_eq_degree v).symm
      _ = #((G.neighborFinset v).image f) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #((Finset.univ \ f v).powersetCard 2) := Finset.card_le_card hsub
      _ = (#(Finset.univ \ f v)).choose 2 := Finset.card_powersetCard 2 _
      _ = (k - 2).choose 2 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hf'.1 v]
  have hk4 : 4 ≤ k := by
    by_contra hklt
    have hch0 : (k - 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    omega
  have h2Δ : 2 * G.maxDegree ≤ (k - 2) * (k - 3) := by
    have hch := two_mul_choose_two (k - 2)
    have hsub3 : k - 2 - 1 = k - 3 := by omega
    rw [hsub3] at hch
    omega
  have hreal : 2 * (G.maxDegree : ℝ) ≤ ((k : ℝ) - 2) * ((k : ℝ) - 3) := by
    have hc : (2 * G.maxDegree : ℝ) ≤ ((k - 2 : ℕ) : ℝ) * ((k - 3 : ℕ) : ℝ) := by
      exact_mod_cast h2Δ
    rwa [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 3 ≤ k),
      Nat.cast_ofNat, Nat.cast_ofNat] at hc
  have hsq : 2 * (G.maxDegree : ℝ) + 1 / 4 ≤ ((k : ℝ) - 5 / 2) ^ 2 := by linarith
  have hk5 : (0 : ℝ) ≤ (k : ℝ) - 5 / 2 := by
    have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4
    linarith
  have hsqrt : Real.sqrt (2 * (G.maxDegree : ℝ) + 1 / 4) ≤ (k : ℝ) - 5 / 2 :=
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hk5)
  exact Nat.ceil_le.mpr (by linarith)

/-! ### 2. Induced Subgraph Pullback and Neighborhood Helpers -/

private lemma isTToneColoring_of_partial {V : Type*} {G : SimpleGraph V} {t : ℕ}
    {C : Type*} [DecidableEq C] {φ : V → Finset C}
    (hφ : G.IsPartialTToneColoring t φ) (hne : ∀ v : V, φ v ≠ ∅) :
    G.IsTToneColoring t φ := by
  have h := isPartialTToneColoring_iff.mp hφ
  exact isTToneColoring_iff.mpr ⟨fun v ↦ (h.1 v).resolve_right (hne v), h.2⟩

private lemma isTToneColorable_of_two_updates {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {k : ℕ} {φ : V → Finset (Fin k)} {a b : V} {A B : Finset (Fin k)}
    (hA : A.card = 2) (hB : B.card = 2) (hcol : ∀ u : V, u ≠ a → u ≠ b → φ u ≠ ∅)
    (hφ : G.IsPartialTToneColoring 2 (Function.update (Function.update φ a A) b B)) :
    G.IsTToneColorable 2 k := by
  refine isTToneColorable_iff.mpr ⟨Function.update (Function.update φ a A) b B,
    isTToneColoring_of_partial hφ fun u ↦ ?_⟩
  by_cases hub : u = b
  · rw [hub, Function.update_self]
    intro h0; rw [h0, Finset.card_empty] at hB; omega
  · rw [Function.update_of_ne hub]
    by_cases hua : u = a
    · rw [hua, Function.update_self]
      intro h0; rw [h0, Finset.card_empty] at hA; omega
    · rw [Function.update_of_ne hua]
      exact hcol u hua hub

private lemma maxDegree_induce_le {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Set V) [Fintype s] [DecidableRel (G.induce s).Adj] :
    (G.induce s).maxDegree ≤ G.maxDegree := by
  refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v ↦ ?_
  have hsub : ((G.induce s).neighborFinset v).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆
      G.neighborFinset v.1 := by
    intro w hw
    rcases Finset.mem_map.mp hw with ⟨u, hu, rfl⟩
    exact (G.mem_neighborFinset v.1 u.1).mpr (((G.induce s).mem_neighborFinset v u).mp hu)
  have hdeg : (G.induce s).degree v ≤ G.degree v.1 := by
    calc
      (G.induce s).degree v = #((G.induce s).neighborFinset v) :=
        ((G.induce s).card_neighborFinset_eq_degree v).symm
      _ = #(((G.induce s).neighborFinset v).map ⟨Subtype.val, Subtype.val_injective⟩) :=
        (Finset.card_map _).symm
      _ ≤ #(G.neighborFinset v.1) := Finset.card_le_card hsub
      _ = G.degree v.1 := G.card_neighborFinset_eq_degree v.1
  exact hdeg.trans (G.degree_le_maxDegree v.1)

private lemma card_secondNeighborFinset_le_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #(secondNeighborFinset G v) ≤ ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
  have hsub : secondNeighborFinset G v ⊆
      (G.neighborFinset v).biUnion fun u ↦ (G.neighborFinset u).erase v := by
    intro w hw
    rcases mem_secondNeighborFinset.mp hw with ⟨hwv, _, u, hvu, huw⟩
    exact Finset.mem_biUnion.mpr ⟨u, (G.mem_neighborFinset v u).mpr hvu,
      Finset.mem_erase.mpr ⟨hwv, (G.mem_neighborFinset u w).mpr huw⟩⟩
  calc
    #(secondNeighborFinset G v)
      ≤ #((G.neighborFinset v).biUnion fun u ↦ (G.neighborFinset u).erase v) :=
        Finset.card_le_card hsub
    _ ≤ ∑ u ∈ G.neighborFinset v, #((G.neighborFinset u).erase v) := Finset.card_biUnion_le
    _ = ∑ u ∈ G.neighborFinset v, (G.degree u - 1) := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hvu : v ∈ G.neighborFinset u :=
          (G.mem_neighborFinset u v).mpr ((G.mem_neighborFinset v u).mp hu).symm
        rw [Finset.card_erase_of_mem hvu, G.card_neighborFinset_eq_degree]

private lemma card_sdiff_pair_le_one {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {a b p q : V}
    (hNa : G.neighborFinset a = {p, b}) (hNb : G.neighborFinset b = {a, q}) :
    ∀ z ∈ ({a, b} : Finset V), #(G.neighborFinset z \ {a, b}) ≤ 1 := by
  intro z hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with hza | hzb
  · rw [hza]
    have hsub : G.neighborFinset a \ {a, b} ⊆ {p} := by
      intro u hu
      rw [Finset.mem_sdiff, hNa] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      tauto
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton p)
  · rw [hzb]
    have hsub : G.neighborFinset b \ {a, b} ⊆ {q} := by
      intro u hu
      rw [Finset.mem_sdiff, hNb] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      tauto
    exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton q)

/-- Pulling back a $2$-tone $k$-coloring of `G - D` to a partial $2$-tone $k$-coloring of `G`
whenever every vertex in `D` has at most one neighbor outside `D`. -/
private lemma isPartialTToneColoring_induce_pullback {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {D : Finset V} {k : ℕ}
    (hD : ∀ z ∈ D, #(G.neighborFinset z \ D) ≤ 1)
    {ψ : ({u : V | u ∉ D} : Set V) → Finset (Fin k)}
    (hψ : (G.induce ({u : V | u ∉ D} : Set V)).IsTToneColoring 2 ψ) :
    G.IsPartialTToneColoring 2 (fun u ↦ if hu : u ∉ D then ψ ⟨u, hu⟩ else ∅) := by
  have hψ' := isTToneColoring_iff.mp hψ
  refine isPartialTToneColoring_iff.mpr ⟨fun u ↦ ?_, fun u v huv ↦ ?_⟩
  · by_cases hu : u ∉ D
    · left; simp [hu, hψ'.1 ⟨u, hu⟩]
    · right; simp [hu]
  · by_cases hu : u ∉ D
    · by_cases hv : v ∉ D
      · simp only [hu, hv]
        have hne_sub : (⟨u, hu⟩ : ({z : V | z ∉ D} : Set V)) ≠ ⟨v, hv⟩ := fun h ↦
          huv (congrArg Subtype.val h)
        cases hdist : G.edist u v with
        | top => exact WithTop.coe_lt_top _
        | coe d =>
          have hd0 : d ≠ 0 := fun h0 ↦
            huv (SimpleGraph.edist_eq_zero_iff.mp (h0 ▸ hdist))
          by_cases hd1 : d = 1
          · subst hd1
            have hadj : G.Adj u v := SimpleGraph.edist_eq_one_iff_adj.mp hdist
            have hadj' : (G.induce ({z : V | z ∉ D} : Set V)).Adj ⟨u, hu⟩ ⟨v, hv⟩ := hadj
            have hlt := hψ'.2 hne_sub
            rwa [SimpleGraph.edist_eq_one_iff_adj.mpr hadj'] at hlt
          · by_cases hd2 : d = 2
            · subst hd2
              rcases (mem_secondNeighborFinset.mp
                (mem_secondNeighborFinset_iff_edist_eq_two.mpr hdist)).2.2 with ⟨w, huw, hwv⟩
              have hw : w ∉ D := by
                intro hwD
                have hpair : ({u, v} : Finset V) ⊆ G.neighborFinset w \ D := by
                  intro z hz
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                  rcases hz with hzu | hzv
                  · rw [hzu]
                    exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w u).mpr huw.symm, hu⟩
                  · rw [hzv]
                    exact Finset.mem_sdiff.mpr ⟨(G.mem_neighborFinset w v).mpr hwv, hv⟩
                have hle := (Finset.card_le_card hpair).trans (hD w hwD)
                rw [Finset.card_pair huv] at hle
                omega
              have hed : (G.induce ({z : V | z ∉ D} : Set V)).edist ⟨u, hu⟩ ⟨v, hv⟩ ≤ 2 := by
                have h1 : (G.induce ({z : V | z ∉ D} : Set V)).Adj ⟨u, hu⟩ ⟨w, hw⟩ := huw
                have h2 : (G.induce ({z : V | z ∉ D} : Set V)).Adj ⟨w, hw⟩ ⟨v, hv⟩ := hwv
                simpa using (G.induce ({z : V | z ∉ D} : Set V)).edist_le
                  (Walk.cons h1 (Walk.cons h2 Walk.nil))
              exact lt_of_lt_of_le (hψ'.2 hne_sub) hed
            · have hle2 : (ψ ⟨u, hu⟩ ∩ ψ ⟨v, hv⟩).card ≤ 2 :=
                (Finset.card_le_card Finset.inter_subset_left).trans_eq (hψ'.1 ⟨u, hu⟩)
              exact_mod_cast (show (ψ ⟨u, hu⟩ ∩ ψ ⟨v, hv⟩).card < d by omega)
      · simp only [hv, ↓reduceDIte, Finset.inter_empty, Finset.card_empty, Nat.cast_zero]
        exact pos_iff_ne_zero.mpr fun h0 ↦ huv (SimpleGraph.edist_eq_zero_iff.mp h0)
    · simp only [hu, ↓reduceDIte, Finset.empty_inter, Finset.card_empty, Nat.cast_zero]
      exact pos_iff_ne_zero.mpr fun h0 ↦ huv (SimpleGraph.edist_eq_zero_iff.mp h0)

/-! ### 3. $\ell$-Thread Neighborhood Characterization -/

private lemma walk_edges_getElem_local {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (w : G.Walk x y) (k : ℕ) (hk : k < w.length),
      w.edges[k]'(by simpa using hk) = s(w.getVert k, w.getVert (k + 1))
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons _ _, 0, _ => by simp
  | _, _, .cons _ p, k + 1, hk => by
    simp only [Walk.edges_cons, List.getElem_cons_succ, Walk.getVert_cons_succ]
    exact walk_edges_getElem_local p k (by simpa using hk)

private lemma walk_adj_getVert_local {V : Type*} {G : SimpleGraph V} :
    ∀ {x y : V} (w : G.Walk x y) (k : ℕ), k < w.length →
      G.Adj (w.getVert k) (w.getVert (k + 1))
  | _, _, .nil, _, hk => by simp at hk
  | _, _, .cons h _, 0, _ => by simpa using h
  | _, _, .cons _ p, k + 1, hk => by
    simp only [Walk.getVert_cons_succ]
    exact walk_adj_getVert_local p k (by simpa using hk)

private lemma isLThread_neighborFinset_internal {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {ℓ : ℕ} {x y : V} {w : G.Walk x y}
    (hw : IsLThread G ℓ w) {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i ≤ ℓ) :
    G.neighborFinset (w.getVert i) = {w.getVert (i - 1), w.getVert (i + 1)} := by
  have hw' := isLThread_def G ℓ w ▸ hw
  rcases hw' with ⟨htrail, hlen, hdeg⟩
  have h1 : G.Adj (w.getVert i) (w.getVert (i - 1)) := by
    have h := walk_adj_getVert_local w (i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega] at h
    exact h.symm
  have h2 : G.Adj (w.getVert i) (w.getVert (i + 1)) := walk_adj_getVert_local w i (by omega)
  have hne : w.getVert (i - 1) ≠ w.getVert (i + 1) := by
    intro heq
    have he1 := walk_edges_getElem_local w (i - 1) (by omega)
    have he2 := walk_edges_getElem_local w i (by omega)
    have hsame : w.edges[i - 1]'(by simpa using (by omega : i - 1 < w.length)) =
        w.edges[i]'(by simpa using (by omega : i < w.length)) := by
      rw [he1, he2, show i - 1 + 1 = i by omega, heq]
      exact Sym2.eq_swap
    have hinj := (htrail.edges_nodup.getElem_inj_iff).mp hsame
    omega
  have hsub : ({w.getVert (i - 1), w.getVert (i + 1)} : Finset V) ⊆
      G.neighborFinset (w.getVert i) := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact (G.mem_neighborFinset _ _).mpr h1
    · exact (G.mem_neighborFinset _ _).mpr h2
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [Finset.card_pair hne, G.card_neighborFinset_eq_degree, hdeg i hi1 hi2]

/-! ### 4. Combinatorial Helper for $k = 7$ in the $2$-Thread Case -/

private lemma biUnion_powersetCard_two_of_card_three {α : Type*} [DecidableEq α]
    {R : Finset α} (hR : R.card = 3) :
    (R.powersetCard 2).biUnion id = R := by
  ext c
  simp only [Finset.mem_biUnion, Finset.mem_powersetCard, id_eq]
  constructor
  · rintro ⟨S, ⟨hSR, _⟩, hcS⟩
    exact hSR hcS
  · intro hcR
    have hcard : (R.erase c).card = 2 := by rw [Finset.card_erase_of_mem hcR, hR]
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < (R.erase c).card)
    rcases Finset.mem_erase.mp hd with ⟨hdc, hdR⟩
    refine ⟨{c, d}, ⟨?_, Finset.card_pair hdc.symm⟩, Finset.mem_insert_self c {d}⟩
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption

private lemma card_inter_lt_two_of_ne_local {C : Type*} [DecidableEq C] {S T : Finset C}
    (hS : S.card = 2) (hT : T.card = 2) (hne : S ≠ T) :
    (S ∩ T).card < 2 := by
  by_contra hge
  push Not at hge
  have hST : S ∩ T = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  have hTS : S ∩ T = T := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  exact hne (hST.symm.trans hTS)

private lemma two_thread_recolor_extend {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk7 : 7 ≤ k)
    {x y v₁ v₂ : V} (hv₁₂ : v₁ ≠ v₂) (hv₁x : v₁ ≠ x) (hv₁y : v₁ ≠ y)
    (hv₂x : v₂ ≠ x) (hv₂y : v₂ ≠ y)
    (hd₁ : G.degree v₁ = 2) (hd₂ : G.degree v₂ = 2)
    (hN₁ : G.neighborFinset v₁ = {x, v₂}) (hN₂ : G.neighborFinset v₂ = {v₁, y})
    (hdx : G.degree x ≤ 3) (hdy : G.degree y ≤ 5)
    {φ : V → Finset (Fin k)} (hφ : G.IsPartialTToneColoring 2 φ)
    (hφv₁ : φ v₁ = ∅) (hφv₂ : φ v₂ = ∅)
    (hcol : ∀ u : V, u ≠ v₁ → u ≠ v₂ → φ u ≠ ∅) :
    G.IsTToneColorable 2 k := by
  have hφ' := isPartialTToneColoring_iff.mp hφ
  have hx_card : (φ x).card = 2 := (hφ'.1 x).resolve_right (hcol x hv₁x.symm hv₂x.symm)
  have hy_card : (φ y).card = 2 := (hφ'.1 y).resolve_right (hcol y hv₁y.symm hv₂y.symm)
  have hv₂_not_N₁ : v₂ ∉ secondNeighborFinset G v₁ := fun h ↦
    (mem_secondNeighborFinset.mp h).2.1 ((G.mem_neighborFinset v₁ v₂).mp (by rw [hN₁]; simp))
  have hN₁_card : #(secondNeighborFinset G v₁) ≤ 3 := by
    calc
      #(secondNeighborFinset G v₁)
        ≤ ∑ u ∈ G.neighborFinset v₁, (G.degree u - 1) := card_secondNeighborFinset_le_sum G v₁
      _ = (G.degree x - 1) + (G.degree v₂ - 1) := by rw [hN₁, Finset.sum_pair hv₂x.symm]
      _ ≤ 3 := by omega
  have hN₂_card : #(secondNeighborFinset G v₂) ≤ 5 := by
    calc
      #(secondNeighborFinset G v₂)
        ≤ ∑ u ∈ G.neighborFinset v₂, (G.degree u - 1) := card_secondNeighborFinset_le_sum G v₂
      _ = (G.degree v₁ - 1) + (G.degree y - 1) := by rw [hN₂, Finset.sum_pair hv₁y]
      _ ≤ 5 := by omega
  let Avail₂ : Finset (Finset (Fin k)) :=
    (Finset.univ \ φ y).powersetCard 2 \ (secondNeighborFinset G v₂).image φ
  have hAvail₂_ge : 5 ≤ Avail₂.card := by
    have hpow : ((Finset.univ \ φ y).powersetCard 2).card = (k - 2).choose 2 := by
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hy_card]
    have h10 : 10 ≤ (k - 2).choose 2 :=
      (by decide : 10 ≤ (5 : ℕ).choose 2).trans (Nat.choose_le_choose 2 (by omega))
    have himg : ((secondNeighborFinset G v₂).image φ).card ≤ 5 :=
      Finset.card_image_le.trans hN₂_card
    have hsdiff :
        ((Finset.univ \ φ y).powersetCard 2).card -
          ((secondNeighborFinset G v₂).image φ).card ≤ Avail₂.card :=
      Finset.le_card_sdiff _ _
    omega
  have hvalid₂ : ∀ A ∈ Avail₂,
      A.card = 2 ∧ G.IsPartialTToneColoring 2 (Function.update φ v₂ A) := by
    intro A hA
    rcases Finset.mem_sdiff.mp hA with ⟨hApow, hAnot⟩
    rcases Finset.mem_powersetCard.mp hApow with ⟨hAsub, hAcard⟩
    refine ⟨hAcard, isPartialTToneColoring_iff.mpr ⟨fun u ↦ ?_, ?_⟩⟩
    · by_cases hu : u = v₂
      · subst hu; left; simpa using hAcard
      · simp only [Function.update_of_ne hu]; exact hφ'.1 u
    · have haux : ∀ w : V, w ≠ v₂ → ((A ∩ φ w).card : ℕ∞) < G.edist v₂ w := by
        intro w hwv₂
        by_cases hwv₁ : w = v₁
        · rw [hwv₁, hφv₁, Finset.inter_empty, Finset.card_empty, Nat.cast_zero]
          exact pos_iff_ne_zero.mpr fun h0 ↦ hv₁₂ (SimpleGraph.edist_eq_zero_iff.mp h0).symm
        · have hφw_card : (φ w).card = 2 := (hφ'.1 w).resolve_right (hcol w hwv₁ hwv₂)
          cases hdist : G.edist v₂ w with
          | top => exact WithTop.coe_lt_top _
          | coe d =>
            have hd0 : d ≠ 0 := fun h0 ↦
              hwv₂ (SimpleGraph.edist_eq_zero_iff.mp (h0 ▸ hdist)).symm
            by_cases hd1 : d = 1
            · subst hd1
              have hw_mem : w ∈ G.neighborFinset v₂ :=
                (G.mem_neighborFinset v₂ w).mpr (SimpleGraph.edist_eq_one_iff_adj.mp hdist)
              rw [hN₂, Finset.mem_insert, Finset.mem_singleton] at hw_mem
              have hwy : w = y := hw_mem.resolve_left hwv₁
              have hinter : A ∩ φ w = ∅ := by
                rw [hwy]
                exact Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦
                  (Finset.mem_sdiff.mp (hAsub (Finset.mem_inter.mp hc).1)).2
                    (Finset.mem_inter.mp hc).2
              rw [hinter, Finset.card_empty]
              exact_mod_cast Nat.zero_lt_one
            · by_cases hd2 : d = 2
              · subst hd2
                have hwN₂ : w ∈ secondNeighborFinset G v₂ :=
                  mem_secondNeighborFinset_iff_edist_eq_two.mpr hdist
                have hne : A ≠ φ w := fun h ↦ hAnot (Finset.mem_image.mpr ⟨w, hwN₂, h.symm⟩)
                exact_mod_cast card_inter_lt_two_of_ne_local hAcard hφw_card hne
              · have hle2 : (A ∩ φ w).card ≤ 2 :=
                  (Finset.card_le_card Finset.inter_subset_left).trans_eq hAcard
                exact_mod_cast (show (A ∩ φ w).card < d by omega)
      intro a b hab
      by_cases ha : a = v₂
      · subst ha
        simp only [Function.update_self, Function.update_of_ne hab.symm]
        exact haux b hab.symm
      · by_cases hb : b = v₂
        · subst hb
          simp only [Function.update_self, Function.update_of_ne ha]
          rw [Finset.inter_comm, G.edist_comm]
          exact haux a ha
        · simp only [Function.update_of_ne ha, Function.update_of_ne hb]
          exact hφ'.2 hab
  by_cases hk8 : 8 ≤ k
  · obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < Avail₂.card)
    obtain ⟨hAcard, hφ₁⟩ := hvalid₂ A hA
    have hφ₁v₁ : Function.update φ v₂ A v₁ = ∅ := by
      rw [Function.update_of_ne hv₁₂, hφv₁]
    have hlt : #(secondNeighborFinset G v₁) < (k - 2 * G.degree v₁).choose 2 := by
      have h6 : 6 ≤ (k - 2 * G.degree v₁).choose 2 :=
        (by decide : 6 ≤ (4 : ℕ).choose 2).trans (Nat.choose_le_choose 2 (by omega))
      omega
    obtain ⟨B, hBcard, hφ₂⟩ := lemma3_1_extend_partial_two_tone hφ₁ hφ₁v₁ hlt
    exact isTToneColorable_of_two_updates hAcard hBcard (fun u hu2 hu1 ↦ hcol u hu1 hu2) hφ₂
  · have hk_eq : k = 7 := by omega
    let F₁ : Finset (Finset (Fin k)) := (secondNeighborFinset G v₁).image φ
    have hF₁_card : F₁.card ≤ 3 := Finset.card_image_le.trans hN₁_card
    by_cases hex : ∃ A ∈ Avail₂, ∃ B ∈ (Finset.univ \ (φ x ∪ A)).powersetCard 2, B ∉ F₁
    · rcases hex with ⟨A, hA, B, hBpow, hBnot⟩
      obtain ⟨hAcard, hφ₁⟩ := hvalid₂ A hA
      have hφ₁' := isPartialTToneColoring_iff.mp hφ₁
      rcases Finset.mem_powersetCard.mp hBpow with ⟨hBsub, hBcard⟩
      let φ₁ := Function.update φ v₂ A
      have hφ₂ : G.IsPartialTToneColoring 2 (Function.update φ₁ v₁ B) := by
        refine isPartialTToneColoring_iff.mpr ⟨fun u ↦ ?_, ?_⟩
        · by_cases hu : u = v₁
          · subst hu; left; simpa using hBcard
          · simp only [Function.update_of_ne hu]; exact hφ₁'.1 u
        · have haux : ∀ w : V, w ≠ v₁ → ((B ∩ φ₁ w).card : ℕ∞) < G.edist v₁ w := by
            intro w hwv₁
            have hφ₁w_card : (φ₁ w).card = 2 := by
              by_cases hwv₂ : w = v₂
              · rw [hwv₂]; simpa [φ₁] using hAcard
              · rw [show φ₁ w = φ w from Function.update_of_ne hwv₂ A φ]
                exact (hφ'.1 w).resolve_right (hcol w hwv₁ hwv₂)
            cases hdist : G.edist v₁ w with
            | top => exact WithTop.coe_lt_top _
            | coe d =>
              have hd0 : d ≠ 0 := fun h0 ↦
                hwv₁ (SimpleGraph.edist_eq_zero_iff.mp (h0 ▸ hdist)).symm
              by_cases hd1 : d = 1
              · subst hd1
                have hw_mem : w ∈ G.neighborFinset v₁ :=
                  (G.mem_neighborFinset v₁ w).mpr (SimpleGraph.edist_eq_one_iff_adj.mp hdist)
                rw [hN₁, Finset.mem_insert, Finset.mem_singleton] at hw_mem
                have hinter : B ∩ φ₁ w = ∅ := by
                  refine Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ ?_
                  have hcnot := (Finset.mem_sdiff.mp (hBsub (Finset.mem_inter.mp hc).1)).2
                  have hcw := (Finset.mem_inter.mp hc).2
                  rcases hw_mem with hwx | hwv₂
                  · rw [hwx, show φ₁ x = φ x from Function.update_of_ne hv₂x.symm A φ] at hcw
                    exact hcnot (Finset.mem_union_left _ hcw)
                  · rw [hwv₂, show φ₁ v₂ = A from Function.update_self v₂ A φ] at hcw
                    exact hcnot (Finset.mem_union_right _ hcw)
                rw [hinter, Finset.card_empty]
                exact_mod_cast Nat.zero_lt_one
              · by_cases hd2 : d = 2
                · subst hd2
                  have hwN₁ : w ∈ secondNeighborFinset G v₁ :=
                    mem_secondNeighborFinset_iff_edist_eq_two.mpr hdist
                  have hwv₂ : w ≠ v₂ := fun h ↦ hv₂_not_N₁ (h ▸ hwN₁)
                  have hφ₁w_eq : φ₁ w = φ w := Function.update_of_ne hwv₂ A φ
                  have hne : B ≠ φ₁ w := fun h ↦
                    hBnot (Finset.mem_image.mpr ⟨w, hwN₁, (h.trans hφ₁w_eq).symm⟩)
                  exact_mod_cast card_inter_lt_two_of_ne_local hBcard hφ₁w_card hne
                · have hle2 : (B ∩ φ₁ w).card ≤ 2 :=
                    (Finset.card_le_card Finset.inter_subset_left).trans_eq hBcard
                  exact_mod_cast (show (B ∩ φ₁ w).card < d by omega)
          intro a b hab
          by_cases ha : a = v₁
          · subst ha
            simp only [Function.update_self, Function.update_of_ne hab.symm]
            exact haux b hab.symm
          · by_cases hb : b = v₁
            · subst hb
              simp only [Function.update_self, Function.update_of_ne ha]
              rw [Finset.inter_comm, G.edist_comm]
              exact haux a ha
            · simp only [Function.update_of_ne ha, Function.update_of_ne hb]
              exact hφ₁'.2 hab
      exact isTToneColorable_of_two_updates hAcard hBcard (fun u hu2 hu1 ↦ hcol u hu1 hu2) hφ₂
    · exfalso
      push Not at hex
      have huniq : ∀ A ∈ Avail₂, A = (Finset.univ \ F₁.biUnion id) \ φ x := by
        intro A hA
        have hAcard : A.card = 2 := (hvalid₂ A hA).1
        let R : Finset (Fin k) := Finset.univ \ (φ x ∪ A)
        have hsub : R.powersetCard 2 ⊆ F₁ := fun B hB ↦ hex A hA B hB
        have hR_ge : 3 ≤ R.card := by
          have hun : (φ x ∪ A).card ≤ 4 :=
            (Finset.card_union_le (φ x) A).trans (by omega)
          rw [show R.card = k - (φ x ∪ A).card by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin]]
          omega
        have hR_choose : R.card.choose 2 ≤ 3 := by
          calc
            R.card.choose 2 = (R.powersetCard 2).card := (Finset.card_powersetCard 2 R).symm
            _ ≤ F₁.card := Finset.card_le_card hsub
            _ ≤ 3 := hF₁_card
        have hR_eq3 : R.card = 3 := by
          by_contra hne3
          have hge4 : 4 ≤ R.card := by omega
          have h6 : 6 ≤ R.card.choose 2 :=
            (by decide : 6 ≤ (4 : ℕ).choose 2).trans (Nat.choose_le_choose 2 hge4)
          omega
        have hpow_eq : R.powersetCard 2 = F₁ := by
          refine Finset.eq_of_subset_of_card_le hsub ?_
          rw [Finset.card_powersetCard, hR_eq3]
          have h32 : (3 : ℕ).choose 2 = 3 := by decide
          omega
        have hR_eq : R = F₁.biUnion id := by
          rw [← hpow_eq, biUnion_powersetCard_two_of_card_three hR_eq3]
        have hun_card : (φ x ∪ A).card = 4 := by
          have hRc : R.card = k - (φ x ∪ A).card := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
              Finset.card_univ, Fintype.card_fin]
          omega
        have hdisj : Disjoint (φ x) A := by
          have hci := Finset.card_union_add_card_inter (φ x) A
          have hinter0 : (φ x ∩ A).card = 0 := by omega
          exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)
        ext c
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, ← hR_eq, R,
          Finset.mem_union, not_or]
        constructor
        · intro hcA
          exact ⟨fun h ↦ h.2 hcA, Finset.disjoint_right.mp hdisj hcA⟩
        · rintro ⟨hnot, hcnotx⟩
          by_contra hcnotA
          exact hnot ⟨hcnotx, hcnotA⟩
      have hsub : Avail₂ ⊆ {(Finset.univ \ F₁.biUnion id) \ φ x} := fun A hA ↦
        Finset.mem_singleton.mpr (huniq A hA)
      have hle1 : Avail₂.card ≤ 1 :=
        (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
      omega

/-! ### 5. Main Induction and Theorem 3.5 -/

private lemma isTToneColorable_two_of_mad_lt_aux.{u} :
    ∀ (n : ℕ) {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Fintype.card V = n →
      G.maxAverageDegree < 12 / 5 →
      G.IsTToneColorable 2 (madBound G.maxDegree) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G _ hcard hmad
    classical
    set k := madBound G.maxDegree
    have hk7 : 7 ≤ k := seven_le_madBound G.maxDegree
    by_cases hemp : IsEmpty V
    · exact isTToneColorable_iff.mpr
        ⟨fun v ↦ isEmptyElim v, isTToneColoring_iff.mpr
          ⟨fun v ↦ isEmptyElim v, fun u _ _ ↦ isEmptyElim u⟩⟩
    · rw [not_isEmpty_iff] at hemp
      have hpull : ∀ (D : Finset V), D.Nonempty →
          (∀ z ∈ D, #(G.neighborFinset z \ D) ≤ 1) →
          ∃ φ : V → Finset (Fin k),
            G.IsPartialTToneColoring 2 φ ∧
            (∀ u ∈ D, φ u = ∅) ∧
            (∀ u ∉ D, φ u ≠ ∅) := by
        intro D hDne hD
        let S : Set V := {u : V | u ∉ D}
        have hlt : Fintype.card S < n := by
          rw [← hcard]
          obtain ⟨z, hz⟩ := hDne
          have hsub : (Finset.univ.filter fun u : V ↦ u ∉ D) ⊂ Finset.univ := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ ?_⟩
            have : z ∈ Finset.univ.filter fun u : V ↦ u ∉ D := by
              rw [h]
              exact Finset.mem_univ z
            exact (Finset.mem_filter.mp this).2 hz
          have hcs : Fintype.card S = (Finset.univ.filter fun u : V ↦ u ∉ D).card :=
            Fintype.card_subtype _
          rw [hcs]
          exact (Finset.card_lt_card hsub).trans_eq Finset.card_univ
        have hmadS : (G.induce S).maxAverageDegree < 12 / 5 :=
          (G.maxAverageDegree_induce_le S).trans_lt hmad
        have hcolS : (G.induce S).IsTToneColorable 2 k :=
          (ih (Fintype.card S) hlt (G.induce S) rfl hmadS).mono
            (madBound_mono (maxDegree_induce_le G S))
        obtain ⟨ψ, hψ⟩ := hcolS.exists_isTToneColoring
        have hψ' := isTToneColoring_iff.mp hψ
        refine ⟨fun u ↦ if hu : u ∉ D then ψ ⟨u, hu⟩ else ∅,
          isPartialTToneColoring_induce_pullback hD hψ,
          fun u hu ↦ by simp [hu],
          fun u hu ↦ ?_⟩
        dsimp only
        split_ifs
        intro h0
        have hc := hψ'.1 ⟨u, hu⟩
        rw [h0, Finset.card_empty] at hc
        omega
      by_cases hdeg1 : ∃ v : V, G.degree v ≤ 1
      · rcases hdeg1 with ⟨v, hv⟩
        have hD : ∀ z ∈ ({v} : Finset V), #(G.neighborFinset z \ {v}) ≤ 1 := by
          intro z hz
          rw [Finset.mem_singleton.mp hz]
          exact ((Finset.card_le_card Finset.sdiff_subset).trans_eq
            (G.card_neighborFinset_eq_degree v)).trans hv
        obtain ⟨φ, hφ, hφD, hφout⟩ := hpull {v} (Finset.singleton_nonempty v) hD
        have h2nd : #(secondNeighborFinset G v) < (k - 2 * G.degree v).choose 2 := by
          by_cases hv0 : G.degree v = 0
          · have h0 : #(secondNeighborFinset G v) = 0 := by
              have hle := card_secondNeighborFinset_le_sum G v
              have hempN : G.neighborFinset v = ∅ :=
                Finset.card_eq_zero.mp ((G.card_neighborFinset_eq_degree v).trans hv0)
              rw [hempN, Finset.sum_empty] at hle
              omega
            rw [h0, hv0, mul_zero, Nat.sub_zero]
            exact lt_of_lt_of_le (by decide : 0 < (7 : ℕ).choose 2) (Nat.choose_le_choose 2 hk7)
          · have hv1 : G.degree v = 1 := by omega
            have hΔ1 : 1 ≤ G.maxDegree := hv1 ▸ G.degree_le_maxDegree v
            have hle : #(secondNeighborFinset G v) ≤ G.maxDegree - 1 := by
              calc
                #(secondNeighborFinset G v)
                  ≤ ∑ u ∈ G.neighborFinset v, (G.degree u - 1) :=
                    card_secondNeighborFinset_le_sum G v
                _ ≤ ∑ _u ∈ G.neighborFinset v, (G.maxDegree - 1) :=
                    Finset.sum_le_sum fun u _ ↦ Nat.sub_le_sub_right (G.degree_le_maxDegree u) 1
                _ = G.degree v * (G.maxDegree - 1) := by simp [G.card_neighborFinset_eq_degree]
                _ = G.maxDegree - 1 := by rw [hv1, one_mul]
            have hch : G.maxDegree ≤ (k - 2).choose 2 :=
              le_choose_two_madBound_sub_two G.maxDegree
            rw [hv1, mul_one]
            omega
        obtain ⟨S, hScard, hφ₁⟩ :=
          lemma3_1_extend_partial_two_tone hφ (hφD v (Finset.mem_singleton_self v)) h2nd
        refine isTToneColorable_iff.mpr
          ⟨Function.update φ v S, isTToneColoring_of_partial hφ₁ fun u ↦ ?_⟩
        by_cases huv : u = v
        · rw [huv, Function.update_self]
          intro h0; rw [h0, Finset.card_empty] at hScard; omega
        · rw [Function.update_of_ne huv]
          exact hφout u (by simp [huv])
      · push Not at hdeg1
        have hδ : ∀ v : V, 2 ≤ G.degree v := fun v ↦ by have := hdeg1 v; omega
        rcases lemma3_4_mad_threads G hδ hmad with
          ⟨x, y, w, hw⟩ | ⟨x, y, w, hw, hdy⟩ | ⟨x, y, w, hw, hdx, hdy⟩
        · -- Case 1: 4-thread x - v₁ - v₂ - v₃ - v₄ - y
          have hw' := isLThread_def G 4 w ▸ hw
          set v₁ := w.getVert 1
          set v₂ := w.getVert 2
          set v₃ := w.getVert 3
          set v₄ := w.getVert 4
          have hd₁ : G.degree v₁ = 2 := hw'.2.2 1 (by omega) (by omega)
          have hd₂ : G.degree v₂ = 2 := hw'.2.2 2 (by omega) (by omega)
          have hd₃ : G.degree v₃ = 2 := hw'.2.2 3 (by omega) (by omega)
          have hd₄ : G.degree v₄ = 2 := hw'.2.2 4 (by omega) (by omega)
          have hN₂ : G.neighborFinset v₂ = {v₁, v₃} :=
            isLThread_neighborFinset_internal hw (i := 2) (by omega) (by omega)
          have hN₃ : G.neighborFinset v₃ = {v₂, v₄} :=
            isLThread_neighborFinset_internal hw (i := 3) (by omega) (by omega)
          have hv₁₃ : v₁ ≠ v₃ :=
            hw.getVert_ne_of_internal (by omega) (by omega) (by omega) (by omega)
          have hv₂₃ : v₂ ≠ v₃ :=
            hw.getVert_ne_of_internal (by omega) (by omega) (by omega) (by omega)
          have hv₂₄ : v₂ ≠ v₄ :=
            hw.getVert_ne_of_internal (by omega) (by omega) (by omega) (by omega)
          obtain ⟨φ, hφ, hφD, hφout⟩ :=
            hpull {v₂, v₃} (by simp) (card_sdiff_pair_le_one hN₂ hN₃)
          have h2nd₂ : #(secondNeighborFinset G v₂) < (k - 2 * G.degree v₂).choose 2 := by
            have hle : #(secondNeighborFinset G v₂) ≤ 2 := by
              calc
                #(secondNeighborFinset G v₂)
                  ≤ ∑ u ∈ G.neighborFinset v₂, (G.degree u - 1) :=
                    card_secondNeighborFinset_le_sum G v₂
                _ = (G.degree v₁ - 1) + (G.degree v₃ - 1) := by rw [hN₂, Finset.sum_pair hv₁₃]
                _ = 2 := by omega
            have h3 : 3 ≤ (k - 2 * G.degree v₂).choose 2 :=
              (by decide : 3 ≤ (3 : ℕ).choose 2).trans (Nat.choose_le_choose 2 (by omega))
            omega
          obtain ⟨S₂, hS₂card, hφ₁⟩ :=
            lemma3_1_extend_partial_two_tone hφ (hφD v₂ (by simp)) h2nd₂
          have h2nd₃ : #(secondNeighborFinset G v₃) < (k - 2 * G.degree v₃).choose 2 := by
            have hle : #(secondNeighborFinset G v₃) ≤ 2 := by
              calc
                #(secondNeighborFinset G v₃)
                  ≤ ∑ u ∈ G.neighborFinset v₃, (G.degree u - 1) :=
                    card_secondNeighborFinset_le_sum G v₃
                _ = (G.degree v₂ - 1) + (G.degree v₄ - 1) := by rw [hN₃, Finset.sum_pair hv₂₄]
                _ = 2 := by omega
            have h3 : 3 ≤ (k - 2 * G.degree v₃).choose 2 :=
              (by decide : 3 ≤ (3 : ℕ).choose 2).trans (Nat.choose_le_choose 2 (by omega))
            omega
          have hφ₁v₃ : Function.update φ v₂ S₂ v₃ = ∅ := by
            rw [Function.update_of_ne hv₂₃.symm, hφD v₃ (by simp)]
          obtain ⟨S₃, hS₃card, hφ₂⟩ := lemma3_1_extend_partial_two_tone hφ₁ hφ₁v₃ h2nd₃
          exact isTToneColorable_of_two_updates hS₂card hS₃card
            (fun u hu2 hu3 ↦ hφout u (by simp [hu2, hu3])) hφ₂
        · -- Case 2: 3-thread x - v₁ - v₂ - v₃ - y with d(y) ≤ 5
          have hw' := isLThread_def G 3 w ▸ hw
          set v₁ := w.getVert 1
          set v₂ := w.getVert 2
          set v₃ := w.getVert 3
          have hy_eq : w.getVert 4 = y := by simpa [hw'.2.1] using Walk.getVert_length w
          have hd₁ : G.degree v₁ = 2 := hw'.2.2 1 (by omega) (by omega)
          have hd₂ : G.degree v₂ = 2 := hw'.2.2 2 (by omega) (by omega)
          have hd₃ : G.degree v₃ = 2 := hw'.2.2 3 (by omega) (by omega)
          have hN₂ : G.neighborFinset v₂ = {v₁, v₃} :=
            isLThread_neighborFinset_internal hw (i := 2) (by omega) (by omega)
          have hN₃ : G.neighborFinset v₃ = {v₂, y} := by
            simpa [hy_eq] using
              isLThread_neighborFinset_internal hw (i := 3) (by omega) (by omega)
          have hv₁₃ : v₁ ≠ v₃ :=
            hw.getVert_ne_of_internal (by omega) (by omega) (by omega) (by omega)
          have hv₂₃ : v₂ ≠ v₃ :=
            hw.getVert_ne_of_internal (by omega) (by omega) (by omega) (by omega)
          have hv₂y : v₂ ≠ y := (hw.internal_ne_endpoints (i := 2) (by omega) (by omega)).2
          obtain ⟨φ, hφ, hφD, hφout⟩ :=
            hpull {v₂, v₃} (by simp) (card_sdiff_pair_le_one hN₂ hN₃)
          have hcolN₃ : #((G.neighborFinset v₃).filter fun u ↦ φ u ≠ ∅) ≤ 1 := by
            have hsub : ((G.neighborFinset v₃).filter fun u ↦ φ u ≠ ∅) ⊆ {y} := by
              intro u hu
              rcases Finset.mem_filter.mp hu with ⟨huN, huφ⟩
              rw [hN₃, Finset.mem_insert, Finset.mem_singleton] at huN
              rcases huN with huv₂ | huy
              · exact (huφ (huv₂ ▸ hφD v₂ (by simp))).elim
              · exact Finset.mem_singleton.mpr huy
            exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton y)
          have h2nd₃ :
              #((secondNeighborFinset G v₃).filter fun u ↦ φ u ≠ ∅) <
                (k - 2 * #((G.neighborFinset v₃).filter fun u ↦ φ u ≠ ∅)).choose 2 := by
            have hle : #(secondNeighborFinset G v₃) ≤ 5 := by
              calc
                #(secondNeighborFinset G v₃)
                  ≤ ∑ u ∈ G.neighborFinset v₃, (G.degree u - 1) :=
                    card_secondNeighborFinset_le_sum G v₃
                _ = (G.degree v₂ - 1) + (G.degree y - 1) := by rw [hN₃, Finset.sum_pair hv₂y]
                _ ≤ 5 := by omega
            have hf_le : #((secondNeighborFinset G v₃).filter fun u ↦ φ u ≠ ∅) ≤ 5 :=
              (Finset.card_filter_le _ _).trans hle
            have h10 : 10 ≤ (k - 2 * #((G.neighborFinset v₃).filter fun u ↦ φ u ≠ ∅)).choose 2 :=
              (by decide : 10 ≤ (5 : ℕ).choose 2).trans (Nat.choose_le_choose 2 (by omega))
            omega
          obtain ⟨S₃, hS₃card, hφ₁⟩ :=
            extend_partial_two_tone_of_colored_bounds hφ (hφD v₃ (by simp)) h2nd₃
          have h2nd₂ : #(secondNeighborFinset G v₂) < (k - 2 * G.degree v₂).choose 2 := by
            have hle : #(secondNeighborFinset G v₂) ≤ 2 := by
              calc
                #(secondNeighborFinset G v₂)
                  ≤ ∑ u ∈ G.neighborFinset v₂, (G.degree u - 1) :=
                    card_secondNeighborFinset_le_sum G v₂
                _ = (G.degree v₁ - 1) + (G.degree v₃ - 1) := by rw [hN₂, Finset.sum_pair hv₁₃]
                _ = 2 := by omega
            have h3 : 3 ≤ (k - 2 * G.degree v₂).choose 2 :=
              (by decide : 3 ≤ (3 : ℕ).choose 2).trans (Nat.choose_le_choose 2 (by omega))
            omega
          have hφ₁v₂ : Function.update φ v₃ S₃ v₂ = ∅ := by
            rw [Function.update_of_ne hv₂₃, hφD v₂ (by simp)]
          obtain ⟨S₂, hS₂card, hφ₂⟩ := lemma3_1_extend_partial_two_tone hφ₁ hφ₁v₂ h2nd₂
          exact isTToneColorable_of_two_updates hS₃card hS₂card
            (fun u hu3 hu2 ↦ hφout u (by simp [hu2, hu3])) hφ₂
        · -- Case 3: 2-thread x - v₁ - v₂ - y with d(x) ≤ 3 and d(y) ≤ 5
          have hw' := isLThread_def G 2 w ▸ hw
          set v₁ := w.getVert 1
          set v₂ := w.getVert 2
          have hx_eq : w.getVert 0 = x := Walk.getVert_zero w
          have hy_eq : w.getVert 3 = y := by simpa [hw'.2.1] using Walk.getVert_length w
          have hd₁ : G.degree v₁ = 2 := hw'.2.2 1 (by omega) (by omega)
          have hd₂ : G.degree v₂ = 2 := hw'.2.2 2 (by omega) (by omega)
          have hN₁ : G.neighborFinset v₁ = {x, v₂} := by
            simpa [hx_eq] using
              isLThread_neighborFinset_internal hw (i := 1) (by omega) (by omega)
          have hN₂ : G.neighborFinset v₂ = {v₁, y} := by
            simpa [hy_eq] using
              isLThread_neighborFinset_internal hw (i := 2) (by omega) (by omega)
          have hv₁₂ : v₁ ≠ v₂ :=
            hw.getVert_ne_of_internal (by omega) (by omega) (by omega) (by omega)
          have hv₁x : v₁ ≠ x := (hw.internal_ne_endpoints (i := 1) (by omega) (by omega)).1
          have hv₁y : v₁ ≠ y := (hw.internal_ne_endpoints (i := 1) (by omega) (by omega)).2
          have hv₂x : v₂ ≠ x := (hw.internal_ne_endpoints (i := 2) (by omega) (by omega)).1
          have hv₂y : v₂ ≠ y := (hw.internal_ne_endpoints (i := 2) (by omega) (by omega)).2
          obtain ⟨φ, hφ, hφD, hφout⟩ :=
            hpull {v₁, v₂} (by simp) (card_sdiff_pair_le_one hN₁ hN₂)
          exact two_thread_recolor_extend hk7 hv₁₂ hv₁x hv₁y hv₂x hv₂y hd₁ hd₂ hN₁ hN₂ hdx hdy
            hφ (hφD v₁ (by simp)) (hφD v₂ (by simp))
            (fun u hu1 hu2 ↦ hφout u (by simp [hu1, hu2]))

/-- Every finite graph `G` with `G.maxAverageDegree < 12 / 5` satisfies
`G.tToneChromaticNumber 2 ≤ max 7 ⌈Real.sqrt (2 * (G.maxDegree : ℝ) + 1 / 4) + 5 / 2⌉₊`. -/
theorem thm3_5_mad {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmad : G.maxAverageDegree < 12 / 5) :
    G.tToneChromaticNumber 2 ≤
      max 7 ⌈Real.sqrt (2 * (G.maxDegree : ℝ) + 1 / 4) + 5 / 2⌉₊ :=
  G.tToneChromaticNumber_le (isTToneColorable_two_of_mad_lt_aux (Fintype.card V) G rfl hmad)

/-- Every finite topologically planar graph `G` of girth at least `12` and maximum degree at least
`7` satisfies
`G.tToneChromaticNumber 2 = ⌈Real.sqrt (2 * (G.maxDegree : ℝ) + 1 / 4) + 5 / 2⌉₊`. -/
theorem thm3_5_planar_girth_twelve {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hpl : G.IsTopologicallyPlanar) (hg : (12 : ℕ∞) ≤ G.egirth)
    (hΔ : 7 ≤ G.maxDegree) :
    G.tToneChromaticNumber 2 =
      ⌈Real.sqrt (2 * (G.maxDegree : ℝ) + 1 / 4) + 5 / 2⌉₊ := by
  have hmad : G.maxAverageDegree < 12 / 5 :=
    IsTopologicallyPlanar.maxAverageDegree_lt_twelve_fifths hpl hg
  have hupper : G.tToneChromaticNumber 2 ≤
      ⌈Real.sqrt (2 * (G.maxDegree : ℝ) + 1 / 4) + 5 / 2⌉₊ := by
    have h := thm3_5_mad G hmad
    rwa [max_eq_right (seven_le_ceil_sqrt_of_seven_le hΔ)] at h
  exact le_antisymm hupper (star_lower_bound_local G (by omega))

end Papers.arxiv_2212_00610
