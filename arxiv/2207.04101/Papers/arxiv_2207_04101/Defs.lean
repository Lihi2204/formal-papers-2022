module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akbar Ali, Abeer M. Albalahi, Abdulaziz M.
   Alanazi, Akhlaq A. Bhatti, Amjad E. Hamza, "On the Maximum Sigma Index of k-Cyclic Graphs",
   arXiv:2207.04101, https://arxiv.org/abs/2207.04101. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.TopologicalIndex.Irregularity
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Extremal Graphs for arXiv:2207.04101

Defines the graph families appearing in Ali, Albalahi, Alanazi, Bhatti, and Hamza,
*On the Maximum Sigma Index of $k$-Cyclic Graphs* (`arXiv:2207.04101`):

- `IsConnectedKCyclic`: connected finite simple graphs of order $n$ and size $n + k - 1$.
- `starPlusIsolated n m`: the star $S_{m+1}$ together with $n - m - 1$ isolated vertices on `Fin n`
  (edgeless for $m = 0$).
- `trianglePlusIsolated n`: the triangle $K_3$ together with $n - 3$ isolated vertices on `Fin n`
  (needed for the sharp equality characterization of Lemma 3).
- `extremalGraph n k`: the $k$-cyclic graph $H_{n,k}$ obtained from the star $S_n$ by adding $k$
  edges between a fixed pendent vertex and $k$ other pendent vertices ($H_{n,0} = S_n$).

Provides exact edge counts, vertex degrees, $\sigma$-irregularity and first Zagreb index
evaluations, and isomorphism characterizations for each family.
-/

public section

namespace Papers.arxiv_2207_04101

open SimpleGraph Finset

section BasicPredicates

variable {V : Type*} [Fintype V]

/-- A finite simple graph `G` on `V` is **connected `k`-cyclic** if it is connected and has size
`|E(G)| = |V| + k - 1` (written without natural-number subtraction as
`#G.edgeFinset + 1 = Fintype.card V + k`). -/
def IsConnectedKCyclic (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  G.Connected ∧ #G.edgeFinset + 1 = Fintype.card V + k

theorem isConnectedKCyclic_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    IsConnectedKCyclic G k ↔ G.Connected ∧ #G.edgeFinset + 1 = Fintype.card V + k :=
  Iff.rfl

@[simp]
theorem isConnectedKCyclic_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    IsConnectedKCyclic G k ↔ G.Connected ∧ #G.edgeFinset + 1 = Fintype.card V + k :=
  Iff.rfl

theorem isConnectedKCyclic_iff_card_edgeFinset_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    IsConnectedKCyclic G k ↔ G.Connected ∧ #G.edgeFinset = Fintype.card V + k - 1 := by
  constructor
  · rintro ⟨hconn, hcard⟩
    have : Nonempty V := hconn.nonempty
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    exact ⟨hconn, by omega⟩
  · rintro ⟨hconn, hcard⟩
    have : Nonempty V := hconn.nonempty
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    exact ⟨hconn, by omega⟩

theorem IsConnectedKCyclic.connected {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (h : IsConnectedKCyclic G k) : G.Connected :=
  h.1

theorem IsConnectedKCyclic.card_edgeFinset {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    (h : IsConnectedKCyclic G k) : #G.edgeFinset = Fintype.card V + k - 1 :=
  ((isConnectedKCyclic_iff_card_edgeFinset_eq G k).mp h).2

end BasicPredicates

section StarPlusIsolated

/-- The graph on `Fin n` consisting of the star $S_{m+1}$ (centered at `0` with leaves
`1, …, m`) together with `n - m - 1` isolated vertices (edgeless when `m = 0`). -/
def starPlusIsolated (n m : ℕ) : SimpleGraph (Fin n) where
  Adj u v := (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ m) ∨ (v.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ m)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ <;> omega⟩

@[simp]
theorem starPlusIsolated_adj (n m : ℕ) (u v : Fin n) :
    (starPlusIsolated n m).Adj u v ↔
      (u.val = 0 ∧ 1 ≤ v.val ∧ v.val ≤ m) ∨ (v.val = 0 ∧ 1 ≤ u.val ∧ u.val ≤ m) :=
  Iff.rfl

instance instDecidableRelStarPlusIsolatedAdj (n m : ℕ) :
    DecidableRel (starPlusIsolated n m).Adj :=
  fun u v => decidable_of_iff _ (starPlusIsolated_adj n m u v).symm

theorem starPlusIsolated_zero (n : ℕ) : starPlusIsolated n 0 = ⊥ := by
  ext u v
  simp only [starPlusIsolated_adj, bot_adj, iff_false]
  rintro (⟨_, h1, h2⟩ | ⟨_, h1, h2⟩) <;> omega

theorem starPlusIsolated_pred {n : ℕ} (hn : 1 ≤ n) :
    starPlusIsolated n (n - 1) = SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n) := by
  ext u v
  simp only [starPlusIsolated_adj, SimpleGraph.starGraph_adj]
  constructor
  · rintro (⟨hu, hv1, _⟩ | ⟨hv, hu1, _⟩)
    · refine ⟨fun h => by subst h; omega, Or.inl (Fin.ext hu)⟩
    · refine ⟨fun h => by subst h; omega, Or.inr (Fin.ext hv)⟩
  · rintro ⟨hne, rfl | rfl⟩
    · have hv0 : v.val ≠ 0 := fun h => hne (Fin.ext h.symm)
      exact Or.inl ⟨rfl, by omega, by omega⟩
    · have hu0 : u.val ≠ 0 := fun h => hne (Fin.ext h)
      exact Or.inr ⟨rfl, by omega, by omega⟩

private lemma card_fin_filter_Icc {n m : ℕ} (hm : m ≤ n - 1) :
    #(Finset.univ.filter (fun v : Fin n => 1 ≤ v.val ∧ v.val ≤ m)) = m := by
  have hbij : #(Finset.univ.filter (fun v : Fin n => 1 ≤ v.val ∧ v.val ≤ m)) =
      #(Finset.Icc 1 m) := by
    refine Finset.card_bij (fun v _ => v.val) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      exact Finset.mem_Icc.mpr hv
    · intro u _ v _ huv
      exact Fin.ext huv
    · intro k hk
      rw [Finset.mem_Icc] at hk
      exact ⟨⟨k, by omega⟩, by simpa using hk, rfl⟩
  rw [hbij, Nat.card_Icc]
  omega

theorem degree_starPlusIsolated_zero {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n - 1) :
    (starPlusIsolated n m).degree ⟨0, by omega⟩ = m := by
  rw [← card_neighborFinset_eq_degree]
  have hsub : (starPlusIsolated n m).neighborFinset ⟨0, by omega⟩ =
      Finset.univ.filter (fun v : Fin n => 1 ≤ v.val ∧ v.val ≤ m) := by
    ext v
    simp only [mem_neighborFinset, starPlusIsolated_adj, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro (h | ⟨_, h1, _⟩)
      · exact h
      · simp at h1
    · intro h
      exact Or.inl h
  rw [hsub, card_fin_filter_Icc hm]

theorem degree_starPlusIsolated_leaf {n m : ℕ} (v : Fin n) (h1 : 1 ≤ v.val) (h2 : v.val ≤ m) :
    (starPlusIsolated n m).degree v = 1 := by
  have hn : 0 < n := by omega
  rw [← card_neighborFinset_eq_degree]
  have hsub : (starPlusIsolated n m).neighborFinset v = {⟨0, hn⟩} := by
    ext w
    simp only [mem_neighborFinset, starPlusIsolated_adj, Finset.mem_singleton]
    constructor
    · rintro (⟨h0, _, _⟩ | ⟨h0, _, _⟩)
      · omega
      · exact Fin.ext h0
    · rintro rfl
      exact Or.inr ⟨rfl, h1, h2⟩
  rw [hsub, Finset.card_singleton]

theorem degree_starPlusIsolated_isolated {n m : ℕ} (v : Fin n) (hv : m < v.val) :
    (starPlusIsolated n m).degree v = 0 := by
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [mem_neighborFinset, starPlusIsolated_adj] at hw
  rcases hw with ⟨h0, _, _⟩ | ⟨_, _, hle⟩ <;> omega

theorem card_edgeFinset_starPlusIsolated {n m : ℕ} (hm : m ≤ n - 1) :
    #(starPlusIsolated n m).edgeFinset = m := by
  by_cases hn : n = 0
  · subst hn
    have hm0 : m = 0 := by omega
    subst hm0
    simp [starPlusIsolated_zero]
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (starPlusIsolated n m)
  have hdegsum : ∑ v : Fin n, (starPlusIsolated n m).degree v = 2 * m := by
    let S₁ := Finset.univ.filter (fun v : Fin n => 1 ≤ v.val ∧ v.val ≤ m)
    let S₂ := Finset.univ.filter (fun v : Fin n => m < v.val)
    have hsplit : (Finset.univ : Finset (Fin n)) = {⟨0, by omega⟩} ∪ (S₁ ∪ S₂) := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, S₁, S₂,
        Finset.mem_filter, true_and, true_iff]
      by_cases h0 : v.val = 0
      · exact Or.inl (Fin.ext h0)
      · by_cases hle : v.val ≤ m
        · exact Or.inr (Or.inl ⟨by omega, hle⟩)
        · exact Or.inr (Or.inr (by omega))
    have hd1 : Disjoint ({⟨0, by omega⟩} : Finset (Fin n)) (S₁ ∪ S₂) := by
      rw [Finset.disjoint_singleton_left]
      simp only [Finset.mem_union, S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
      constructor <;> omega
    have hd2 : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_filter]; intro v _ h1 h2; omega
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton,
      degree_starPlusIsolated_zero (by omega) hm]
    have hleaves : ∑ v ∈ S₁, (starPlusIsolated n m).degree v = m := by
      calc ∑ v ∈ S₁, (starPlusIsolated n m).degree v
          = ∑ _v ∈ S₁, 1 := Finset.sum_congr rfl fun v hv => by
              simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hv
              exact degree_starPlusIsolated_leaf v hv.1 hv.2
        _ = #S₁ := by simp
        _ = m := card_fin_filter_Icc hm
    have hiso : ∑ v ∈ S₂, (starPlusIsolated n m).degree v = 0 :=
      Finset.sum_eq_zero fun v hv => by
        simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact degree_starPlusIsolated_isolated v hv
    rw [hleaves, hiso]
    omega
  omega

theorem sigmaIrregularity_starPlusIsolated {n m : ℕ} (hm : m ≤ n - 1) :
    (starPlusIsolated n m).sigmaIrregularity = (m : ℝ) * ((m : ℝ) - 1) ^ 2 := by
  by_cases hm0 : m = 0
  · subst hm0
    simp [starPlusIsolated_zero]
  have hn : 1 ≤ n := by omega
  rw [SimpleGraph.sigmaIrregularity_eq_sum_edgeFinset]
  have hconst : ∀ e ∈ (starPlusIsolated n m).edgeFinset,
      Sym2.lift ⟨fun u v =>
        (((starPlusIsolated n m).degree u : ℝ) - ((starPlusIsolated n m).degree v : ℝ)) ^ 2,
        fun _ _ => by ring⟩ e = ((m : ℝ) - 1) ^ 2 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, starPlusIsolated_adj] at he
      simp only [Sym2.lift_mk]
      rcases he with ⟨hu, hv1, hv2⟩ | ⟨hv, hu1, hu2⟩
      · have hu' : u = ⟨0, by omega⟩ := Fin.ext hu
        rw [hu', degree_starPlusIsolated_zero hn hm, degree_starPlusIsolated_leaf v hv1 hv2]
        simp
      · have hv' : v = ⟨0, by omega⟩ := Fin.ext hv
        rw [hv', degree_starPlusIsolated_zero hn hm, degree_starPlusIsolated_leaf u hu1 hu2]
        simp only [Nat.cast_one]
        ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    card_edgeFinset_starPlusIsolated hm]

theorem firstZagrebIndex_starPlusIsolated {n m : ℕ} (hm : m ≤ n - 1) :
    (starPlusIsolated n m).firstZagrebIndex = (m : ℝ) * ((m : ℝ) + 1) := by
  by_cases hm0 : m = 0
  · subst hm0
    simp [starPlusIsolated_zero]
  have hn : 1 ≤ n := by omega
  rw [SimpleGraph.firstZagrebIndex_def, SimpleGraph.edgeDegreeSum_def,
    SimpleGraph.edgeWeightSum_def]
  have hconst : ∀ e ∈ (starPlusIsolated n m).edgeFinset,
      Sym2.lift ⟨fun u v =>
        ((starPlusIsolated n m).degree u : ℝ) + ((starPlusIsolated n m).degree v : ℝ),
        fun _ _ => add_comm _ _⟩ e = (m : ℝ) + 1 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, starPlusIsolated_adj] at he
      simp only [Sym2.lift_mk]
      rcases he with ⟨hu, hv1, hv2⟩ | ⟨hv, hu1, hu2⟩
      · have hu' : u = ⟨0, by omega⟩ := Fin.ext hu
        rw [hu', degree_starPlusIsolated_zero hn hm, degree_starPlusIsolated_leaf v hv1 hv2]
        simp
      · have hv' : v = ⟨0, by omega⟩ := Fin.ext hv
        rw [hv', degree_starPlusIsolated_zero hn hm, degree_starPlusIsolated_leaf u hu1 hu2]
        simp only [Nat.cast_one]
        ring
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    card_edgeFinset_starPlusIsolated hm]

/-- If a vertex `c` has degree equal to the total number of edges of `G`, then every edge of `G`
is incident to `c`. -/
theorem adj_imp_eq_of_degree_eq_card_edgeFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {c : V}
    (hc : G.degree c = #G.edgeFinset) {u v : V} (huv : G.Adj u v) :
    u = c ∨ v = c := by
  classical
  let inc : Finset (Sym2 V) := (G.neighborFinset c).image (fun w => s(c, w))
  have hsub : inc ⊆ G.edgeFinset := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨w, hw, rfl⟩
    exact G.mem_edgeFinset.mpr ((G.mem_neighborFinset c w).mp hw)
  have hcard_inc : #inc = #G.edgeFinset := by
    rw [Finset.card_image_of_injective]
    · rw [card_neighborFinset_eq_degree, hc]
    · intro w₁ w₂ h
      rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
  have heq : inc = G.edgeFinset := Finset.eq_of_subset_of_card_le hsub (by omega)
  have hmem : s(u, v) ∈ inc := by
    rw [heq]
    exact G.mem_edgeFinset.mpr huv
  rcases Finset.mem_image.mp hmem with ⟨w, _, hw⟩
  rcases Sym2.eq_iff.mp hw with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl h1.symm
  · exact Or.inr h1.symm

/-- Isomorphism characterization of `starPlusIsolated`: a graph `G` of size `m` (`1 ≤ m ≤ n - 1`)
is isomorphic to `starPlusIsolated n m` if and only if some vertex has degree `m`. -/
theorem iso_starPlusIsolated_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m ≤ Fintype.card V - 1) (hcard : #G.edgeFinset = m) :
    Nonempty (G ≃g starPlusIsolated (Fintype.card V) m) ↔ ∃ c : V, G.degree c = m := by
  classical
  set n := Fintype.card V
  have hn : 1 ≤ n := by omega
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm ⟨0, by omega⟩, ?_⟩
    rw [e.symm.degree_eq ⟨0, by omega⟩, degree_starPlusIsolated_zero hn hm2]
  · rintro ⟨c, hc⟩
    have hdeg_card : #(G.neighborFinset c) = m := by
      rw [card_neighborFinset_eq_degree, hc]
    let N : Finset V := G.neighborFinset c
    let R : Finset V := (Finset.univ.erase c) \ N
    have hc_not_N : c ∉ N := by
      simp [N, SimpleGraph.mem_neighborFinset]
    have hN_sub : N ⊆ Finset.univ.erase c := by
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun h => hc_not_N (h ▸ hx), Finset.mem_univ x⟩
    have hcard_R : #R = n - 1 - m := by
      rw [Finset.card_sdiff_of_subset hN_sub, Finset.card_erase_of_mem (Finset.mem_univ c),
        Finset.card_univ, hdeg_card]
    let eN : {x : V // x ∈ N} ≃ Fin m :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hdeg_card)
    let eR : {x : V // x ∈ R} ≃ Fin (n - 1 - m) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hcard_R)
    let f : V → Fin n := fun x =>
      if hx : x = c then ⟨0, by omega⟩
      else if hN : x ∈ N then ⟨(eN ⟨x, hN⟩).val + 1, by omega⟩
      else ⟨(eR ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hx, Finset.mem_univ x⟩, hN⟩⟩).val
        + m + 1, by omega⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      dsimp only [f] at hxy
      by_cases hx1 : x = c <;> by_cases hy1 : y = c
      · exact hx1.trans hy1.symm
      · simp only [hx1, ↓reduceDIte, hy1] at hxy
        split_ifs at hxy <;> (have := congrArg Fin.val hxy; dsimp at this; omega)
      · simp only [hx1, ↓reduceDIte, hy1] at hxy
        split_ifs at hxy <;> (have := congrArg Fin.val hxy; dsimp at this; omega)
      · simp only [hx1, ↓reduceDIte, hy1] at hxy
        by_cases hx2 : x ∈ N <;> by_cases hy2 : y ∈ N
        · simp only [hx2, ↓reduceDIte, hy2] at hxy
          have hv : (eN ⟨x, hx2⟩).val = (eN ⟨y, hy2⟩).val := by
            have := congrArg Fin.val hxy; dsimp at this; omega
          exact congrArg Subtype.val (eN.injective (Fin.ext hv))
        · simp only [hx2, ↓reduceDIte, hy2] at hxy
          have := congrArg Fin.val hxy; dsimp at this; omega
        · simp only [hx2, ↓reduceDIte, hy2] at hxy
          have := congrArg Fin.val hxy; dsimp at this; omega
        · simp only [hx2, ↓reduceDIte, hy2] at hxy
          have hxR : x ∈ R :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ x⟩, hx2⟩
          have hyR : y ∈ R :=
            Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hy1, Finset.mem_univ y⟩, hy2⟩
          have hv : (eR ⟨x, hxR⟩).val = (eR ⟨y, hyR⟩).val := by
            have := congrArg Fin.val hxy; dsimp at this; omega
          exact congrArg Subtype.val (eR.injective (Fin.ext hv))
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [n]⟩
    refine ⟨⟨Equiv.ofBijective f hf_bij, ?_⟩⟩
    intro u v
    change (starPlusIsolated n m).Adj (f u) (f v) ↔ G.Adj u v
    have hval_zero : ∀ x : V, (f x).val = 0 ↔ x = c := by
      intro x
      dsimp only [f]
      split_ifs with hx1 hx2
      · simp [hx1]
      · exact ⟨fun h => by simp at h, fun h => False.elim (hx1 h)⟩
      · exact ⟨fun h => by simp at h, fun h => False.elim (hx1 h)⟩
    have hval_leaf : ∀ x : V, (1 ≤ (f x).val ∧ (f x).val ≤ m) ↔ x ∈ N := by
      intro x
      dsimp only [f]
      split_ifs with hx1 hx2
      · subst hx1; exact ⟨fun h => by dsimp at h; omega, fun h => False.elim (hc_not_N h)⟩
      · exact ⟨fun _ => hx2, fun _ => by dsimp; omega⟩
      · exact ⟨fun h => by dsimp at h; omega, fun h => False.elim (hx2 h)⟩
    rw [starPlusIsolated_adj, hval_zero u, hval_zero v, hval_leaf u, hval_leaf v]
    constructor
    · rintro (⟨rfl, hv⟩ | ⟨rfl, hu⟩)
      · exact (G.mem_neighborFinset u v).mp hv
      · exact ((G.mem_neighborFinset v u).mp hu).symm
    · intro huv
      rcases adj_imp_eq_of_degree_eq_card_edgeFinset (hc.trans hcard.symm) huv with rfl | rfl
      · exact Or.inl ⟨rfl, (G.mem_neighborFinset u v).mpr huv⟩
      · exact Or.inr ⟨rfl, (G.mem_neighborFinset v u).mpr huv.symm⟩

end StarPlusIsolated

section TrianglePlusIsolated

/-- The graph on `Fin n` consisting of a triangle $K_3$ on `{0, 1, 2}` together with `n - 3`
isolated vertices. -/
def trianglePlusIsolated (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ u.val < 3 ∧ v.val < 3
  symm := ⟨fun _ _ ⟨hne, hu, hv⟩ => ⟨hne.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ => hne rfl⟩

@[simp]
theorem trianglePlusIsolated_adj (n : ℕ) (u v : Fin n) :
    (trianglePlusIsolated n).Adj u v ↔ u ≠ v ∧ u.val < 3 ∧ v.val < 3 :=
  Iff.rfl

instance instDecidableRelTrianglePlusIsolatedAdj (n : ℕ) :
    DecidableRel (trianglePlusIsolated n).Adj :=
  fun u v => decidable_of_iff _ (trianglePlusIsolated_adj n u v).symm

private lemma card_fin_filter_lt3 {n : ℕ} (hn : 3 ≤ n) :
    #(Finset.univ.filter (fun w : Fin n => w.val < 3)) = 3 := by
  have hbij : #(Finset.univ.filter (fun w : Fin n => w.val < 3)) = #(Finset.range 3) := by
    refine Finset.card_bij (fun w _ => w.val) ?_ ?_ ?_
    · intro w hw; exact Finset.mem_range.mpr (by simpa using hw)
    · intro a _ b _ hab; exact Fin.ext hab
    · intro k hk; rw [Finset.mem_range] at hk
      exact ⟨⟨k, by omega⟩, by simpa using hk, rfl⟩
  rw [hbij, Finset.card_range]

theorem degree_trianglePlusIsolated_lt {n : ℕ} (hn : 3 ≤ n) (v : Fin n) (hv : v.val < 3) :
    (trianglePlusIsolated n).degree v = 2 := by
  rw [← card_neighborFinset_eq_degree]
  have hsub : (trianglePlusIsolated n).neighborFinset v =
      (Finset.univ.filter (fun w : Fin n => w.val < 3)).erase v := by
    ext w
    simp only [mem_neighborFinset, trianglePlusIsolated_adj, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hne, _, hw⟩ => ⟨hne.symm, hw⟩, fun ⟨hne, hw⟩ => ⟨hne.symm, hv, hw⟩⟩
  rw [hsub, Finset.card_erase_of_mem (by simpa using hv), card_fin_filter_lt3 hn]

theorem degree_trianglePlusIsolated_ge {n : ℕ} (v : Fin n) (hv : 3 ≤ v.val) :
    (trianglePlusIsolated n).degree v = 0 := by
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  rw [mem_neighborFinset, trianglePlusIsolated_adj] at hw
  omega

theorem card_edgeFinset_trianglePlusIsolated {n : ℕ} (hn : 3 ≤ n) :
    #(trianglePlusIsolated n).edgeFinset = 3 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (trianglePlusIsolated n)
  let S₁ := Finset.univ.filter (fun v : Fin n => v.val < 3)
  let S₂ := Finset.univ.filter (fun v : Fin n => 3 ≤ v.val)
  have hdegsum : ∑ v : Fin n, (trianglePlusIsolated n).degree v = 6 := by
    have hsplit : (Finset.univ : Finset (Fin n)) = S₁ ∪ S₂ := by
      ext v; simp only [Finset.mem_univ, Finset.mem_union, S₁, S₂, Finset.mem_filter, true_and,
        true_iff]; omega
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_filter]; intro v _ h1 h2; omega
    conv_lhs => rw [hsplit]
    rw [Finset.sum_union hdisj]
    have h1 : ∑ v ∈ S₁, (trianglePlusIsolated n).degree v = 6 := by
      calc ∑ v ∈ S₁, (trianglePlusIsolated n).degree v
          = ∑ _v ∈ S₁, 2 := Finset.sum_congr rfl fun v hv =>
              degree_trianglePlusIsolated_lt hn v (by simpa [S₁] using hv)
        _ = #S₁ * 2 := by simp
        _ = 6 := by rw [card_fin_filter_lt3 hn]
    have h2 : ∑ v ∈ S₂, (trianglePlusIsolated n).degree v = 0 :=
      Finset.sum_eq_zero fun v hv => degree_trianglePlusIsolated_ge v (by simpa [S₂] using hv)
    omega
  omega

theorem firstZagrebIndex_trianglePlusIsolated {n : ℕ} (hn : 3 ≤ n) :
    (trianglePlusIsolated n).firstZagrebIndex = 12 := by
  rw [SimpleGraph.firstZagrebIndex_def, SimpleGraph.edgeDegreeSum_def,
    SimpleGraph.edgeWeightSum_def]
  have hconst : ∀ e ∈ (trianglePlusIsolated n).edgeFinset,
      Sym2.lift ⟨fun u v =>
        ((trianglePlusIsolated n).degree u : ℝ) + ((trianglePlusIsolated n).degree v : ℝ),
        fun _ _ => add_comm _ _⟩ e = 4 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, trianglePlusIsolated_adj] at he
      simp only [Sym2.lift_mk]
      rw [degree_trianglePlusIsolated_lt hn u he.2.1, degree_trianglePlusIsolated_lt hn v he.2.2]
      norm_num
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    card_edgeFinset_trianglePlusIsolated hn]
  norm_num

theorem sigmaIrregularity_trianglePlusIsolated {n : ℕ} (hn : 3 ≤ n) :
    (trianglePlusIsolated n).sigmaIrregularity = 0 := by
  rw [SimpleGraph.sigmaIrregularity_eq_zero_iff]
  intro u v huv
  rw [trianglePlusIsolated_adj] at huv
  rw [degree_trianglePlusIsolated_lt hn u huv.2.1, degree_trianglePlusIsolated_lt hn v huv.2.2]

/-- Isomorphism characterization of `trianglePlusIsolated`: a graph `G` on `n ≥ 3` vertices with
`3` edges is isomorphic to `trianglePlusIsolated n` iff `G` contains a triangle. -/
theorem iso_trianglePlusIsolated_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 3 ≤ Fintype.card V) (hcard : #G.edgeFinset = 3) :
    Nonempty (G ≃g trianglePlusIsolated (Fintype.card V)) ↔
      ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
  classical
  set n := Fintype.card V
  constructor
  · rintro ⟨e⟩
    refine ⟨e.symm ⟨0, by omega⟩, e.symm ⟨1, by omega⟩, e.symm ⟨2, by omega⟩, ?_, ?_, ?_⟩
    · exact e.symm.map_rel_iff.mpr (by simp [trianglePlusIsolated_adj])
    · exact e.symm.map_rel_iff.mpr (by simp [trianglePlusIsolated_adj])
    · exact e.symm.map_rel_iff.mpr (by simp [trianglePlusIsolated_adj])
  · rintro ⟨a, b, c, hab, hbc, hac⟩
    have hne_ab : a ≠ b := hab.ne
    have hne_bc : b ≠ c := hbc.ne
    have hne_ac : a ≠ c := hac.ne
    let T : Finset (Sym2 V) := {s(a, b), s(b, c), s(a, c)}
    have hT_sub : T ⊆ G.edgeFinset := by
      intro e he
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · exact G.mem_edgeFinset.mpr hab
      · exact G.mem_edgeFinset.mpr hbc
      · exact G.mem_edgeFinset.mpr hac
    have hT_card : #T = 3 := by
      have h1 : s(a, b) ≠ s(b, c) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> contradiction
      have h2 : s(a, b) ≠ s(a, c) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> contradiction
      have h3 : s(b, c) ≠ s(a, c) := by
        intro h; rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> contradiction
      rw [Finset.card_insert_of_notMem (by simp [h1, h2]),
        Finset.card_insert_of_notMem (by simp [h3]), Finset.card_singleton]
    have hE_eq : T = G.edgeFinset := Finset.eq_of_subset_of_card_le hT_sub (by omega)
    let V3 : Finset V := {a, b, c}
    have hV3_card : #V3 = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac]),
        Finset.card_insert_of_notMem (by simp [hne_bc]), Finset.card_singleton]
    let R : Finset V := Finset.univ \ V3
    have hR_card : #R = n - 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ V3), Finset.card_univ, hV3_card]
    let eR : {x : V // x ∈ R} ≃ Fin (n - 3) :=
      Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hR_card)
    let f : V → Fin n := fun x =>
      if hx1 : x = a then ⟨0, by omega⟩
      else if hx2 : x = b then ⟨1, by omega⟩
      else if hx3 : x = c then ⟨2, by omega⟩
      else ⟨(eR ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [V3, hx1, hx2, hx3]⟩⟩).val
        + 3, by omega⟩
    have hf_inj : Function.Injective f := by
      intro x y hxy
      dsimp only [f] at hxy
      split_ifs at hxy with ha1 hb1 hc1 ha2 hb2 hc2 ha3 hb3 hc3 ha4 hb4 hc4
      all_goals
        try (exact (by assumption : x = _).trans (by assumption : y = _).symm)
        try (exfalso; have := congrArg Fin.val hxy; dsimp at this; omega)
      have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, by simp [V3, *]⟩
      have hyR : y ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, by simp [V3, *]⟩
      have hv : (eR ⟨x, hxR⟩).val = (eR ⟨y, hyR⟩).val := by
        have := congrArg Fin.val hxy; dsimp at this; omega
      exact congrArg Subtype.val (eR.injective (Fin.ext hv))
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [n]⟩
    refine ⟨⟨Equiv.ofBijective f hf_bij, ?_⟩⟩
    intro u v
    change (trianglePlusIsolated n).Adj (f u) (f v) ↔ G.Adj u v
    have hlt3 : ∀ x : V, (f x).val < 3 ↔ x = a ∨ x = b ∨ x = c := by
      intro x
      dsimp only [f]
      split_ifs with h1 h2 h3
      · simp [h1]
      · simp [h2]
      · simp [h3]
      · simp only [h1, h2, h3, or_self, iff_false]; omega
    rw [trianglePlusIsolated_adj, hf_inj.ne_iff, hlt3 u, hlt3 v]
    constructor
    · rintro ⟨hne, (rfl | rfl | rfl), (rfl | rfl | rfl)⟩
      · exact False.elim (hne rfl)
      · exact hab
      · exact hac
      · exact hab.symm
      · exact False.elim (hne rfl)
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact False.elim (hne rfl)
    · intro huv
      have hmem : s(u, v) ∈ T := by rw [hE_eq]; exact G.mem_edgeFinset.mpr huv
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hmem
      refine ⟨huv.ne, ?_, ?_⟩
      · rcases hmem with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp
      · rcases hmem with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp

end TrianglePlusIsolated

section ExtremalGraph

/-- The connected $k$-cyclic extremal graph $H_{n,k}$ on `Fin n` (for `4 ≤ n` and `k ≤ n - 2`):
obtained from the star $S_n$ centered at `0` by adding `k` edges between the fixed pendent vertex
`1` and the `k` pendent vertices `2, …, k + 1`. When `k = 0`, `extremalGraph n 0 = S_n`. -/
def extremalGraph (n k : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    (u ≠ v ∧ (u.val = 0 ∨ v.val = 0)) ∨
    (u.val = 1 ∧ 2 ≤ v.val ∧ v.val < k + 2) ∨
    (v.val = 1 ∧ 2 ≤ u.val ∧ u.val < k + 2)
  symm := ⟨fun _ _ h => by
    rcases h with ⟨hne, h0⟩ | h1 | h2
    · exact Or.inl ⟨hne.symm, h0.symm⟩
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)⟩
  loopless := ⟨fun _ h => by
    rcases h with ⟨hne, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
    · exact hne rfl
    · omega
    · omega⟩

@[simp]
theorem extremalGraph_adj (n k : ℕ) (u v : Fin n) :
    (extremalGraph n k).Adj u v ↔
      (u ≠ v ∧ (u.val = 0 ∨ v.val = 0)) ∨
      (u.val = 1 ∧ 2 ≤ v.val ∧ v.val < k + 2) ∨
      (v.val = 1 ∧ 2 ≤ u.val ∧ u.val < k + 2) :=
  Iff.rfl

instance instDecidableRelExtremalGraphAdj (n k : ℕ) :
    DecidableRel (extremalGraph n k).Adj :=
  fun u v => decidable_of_iff _ (extremalGraph_adj n k u v).symm

theorem extremalGraph_zero_eq_starGraph {n : ℕ} (hn : 1 ≤ n) :
    extremalGraph n 0 = SimpleGraph.starGraph (⟨0, by omega⟩ : Fin n) := by
  ext u v
  simp only [extremalGraph_adj, SimpleGraph.starGraph_adj]
  constructor
  · rintro (⟨hne, hu | hv⟩ | ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩)
    · exact ⟨hne, Or.inl (Fin.ext hu)⟩
    · exact ⟨hne, Or.inr (Fin.ext hv)⟩
    · omega
    · omega
  · rintro ⟨hne, rfl | rfl⟩
    · exact Or.inl ⟨hne, Or.inl rfl⟩
    · exact Or.inl ⟨hne, Or.inr rfl⟩

theorem extremalGraph_connected {n k : ℕ} (hn : 1 ≤ n) :
    (extremalGraph n k).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun u v => ?_
  have h0 : ∀ w : Fin n, (extremalGraph n k).Reachable ⟨0, by omega⟩ w := by
    intro w
    by_cases hw : w = ⟨0, by omega⟩
    · subst hw; exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨Ne.symm hw, Or.inl rfl⟩)
  exact (h0 u).symm.trans (h0 v)

theorem degree_extremalGraph_zero {n k : ℕ} (hn : 1 ≤ n) :
    (extremalGraph n k).degree ⟨0, by omega⟩ = n - 1 := by
  rw [← card_neighborFinset_eq_degree]
  have hsub : (extremalGraph n k).neighborFinset ⟨0, by omega⟩ =
      Finset.univ.erase ⟨0, by omega⟩ := by
    ext v
    simp only [mem_neighborFinset, extremalGraph_adj, Finset.mem_erase, Finset.mem_univ,
      and_true]
    constructor
    · rintro (⟨hne, _⟩ | ⟨h1, _, _⟩ | ⟨_, h2, _⟩)
      · exact hne.symm
      · simp at h1
      · simp at h2
    · intro hv
      exact Or.inl ⟨hv.symm, Or.inl trivial⟩
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

/-- Deleting the universal vertex `0` from `extremalGraph n k` yields a graph isomorphic to
`starPlusIsolated (n - 1) k`. -/
def extremalGraphInduceNeZeroIso {n k : ℕ} (hn : 1 ≤ n) :
    (extremalGraph n k).induce {w : Fin n | w ≠ ⟨0, by omega⟩} ≃g
      starPlusIsolated (n - 1) k where
  toFun x := ⟨x.val.val - 1, by
    have hx0 : x.val.val ≠ 0 := fun h => x.property (Fin.ext h)
    omega⟩
  invFun y := ⟨⟨y.val + 1, by omega⟩, by
    intro h; have := congrArg Fin.val h; dsimp at this; omega⟩
  left_inv x := by
    ext
    have hx0 : x.val.val ≠ 0 := fun h => x.property (Fin.ext h)
    dsimp; omega
  right_inv y := by ext; simp
  map_rel_iff' := by
    intro x y
    change (starPlusIsolated (n - 1) k).Adj
      ⟨x.val.val - 1, _⟩ ⟨y.val.val - 1, _⟩ ↔ (extremalGraph n k).Adj x.val y.val
    have hx0 : x.val.val ≠ 0 := fun h => x.property (Fin.ext h)
    have hy0 : y.val.val ≠ 0 := fun h => y.property (Fin.ext h)
    simp only [starPlusIsolated_adj, extremalGraph_adj]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
    · rintro (⟨_, hx | hy⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact False.elim (hx0 hx)
      · exact False.elim (hy0 hy)
      · exact Or.inl ⟨by omega, by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega, by omega⟩

theorem card_edgeFinset_induce_ne {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) [Fintype {w : V | w ≠ v}] :
    #(G.induce {w : V | w ≠ v}).edgeFinset + G.degree v = #G.edgeFinset := by
  classical
  let S : Finset (Sym2 V) := (G.neighborFinset v).image (fun w => s(v, w))
  let T : Finset (Sym2 V) :=
    (G.induce {w : V | w ≠ v}).edgeFinset.image (Sym2.map Subtype.val)
  have hS_card : #S = G.degree v := by
    rw [Finset.card_image_of_injective]
    · exact card_neighborFinset_eq_degree G v
    · intro w₁ w₂ h
      rcases Sym2.eq_iff.mp h with ⟨_, h⟩ | ⟨h1, h2⟩
      · exact h
      · exact h2.trans h1
  have hT_card : #T = #(G.induce {w : V | w ≠ v}).edgeFinset :=
    Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hdisj : Disjoint T S := by
    rw [Finset.disjoint_left]
    intro e heT heS
    rcases Finset.mem_image.mp heT with ⟨e', _, rfl⟩
    rcases Finset.mem_image.mp heS with ⟨w, _, hw⟩
    induction e' using Sym2.ind with
    | _ a b =>
      change s(v, w) = s(a.val, b.val) at hw
      rcases Sym2.eq_iff.mp hw with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact a.property h1.symm
      · exact b.property h2.symm
  have hunion : T ∪ S = G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Finset.mem_union, T, S, Finset.mem_image, SimpleGraph.mem_edgeFinset,
        SimpleGraph.mem_edgeSet]
      constructor
      · rintro (⟨e', he', heq⟩ | ⟨w, hw, heq⟩)
        · induction e' using Sym2.ind with
          | _ x y =>
            change s(x.val, y.val) = s(a, b) at heq
            rw [SimpleGraph.mem_edgeSet] at he'
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact he'
            · exact he'.symm
        · rw [G.mem_neighborFinset] at hw
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hw
          · exact hw.symm
      · intro hab
        by_cases ha : a = v
        · subst ha
          exact Or.inr ⟨b, (G.mem_neighborFinset a b).mpr hab, rfl⟩
        · by_cases hb : b = v
          · subst hb
            exact Or.inr ⟨a, (G.mem_neighborFinset b a).mpr hab.symm, Sym2.eq_swap⟩
          · refine Or.inl ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
            exact (G.induce _).mem_edgeSet.mpr hab
  rw [← hT_card, ← hS_card, ← Finset.card_union_of_disjoint hdisj, hunion]

theorem card_edgeFinset_extremalGraph {n k : ℕ} (hn : 4 ≤ n) (hk : k ≤ n - 2) :
    #(extremalGraph n k).edgeFinset = n + k - 1 := by
  have h1 := card_edgeFinset_induce_ne (extremalGraph n k) ⟨0, by omega⟩
  have hiso := extremalGraphInduceNeZeroIso (n := n) (k := k) (by omega)
  have hcard_ind : #((extremalGraph n k).induce {w : Fin n | w ≠ ⟨0, by omega⟩}).edgeFinset =
      #(starPlusIsolated (n - 1) k).edgeFinset :=
    Finset.card_bij (fun e _ => Sym2.map hiso e)
      (fun e he => by
        induction e using Sym2.ind with
        | _ a b =>
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          rw [SimpleGraph.mem_edgeFinset]
          exact (starPlusIsolated (n - 1) k).mem_edgeSet.mpr (hiso.map_rel_iff.mpr he))
      (fun e₁ _ e₂ _ h => Sym2.map.injective hiso.injective h)
      (fun e he => by
        induction e using Sym2.ind with
        | _ a b =>
          refine ⟨s(hiso.symm a, hiso.symm b), ?_, by simp⟩
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
          exact hiso.symm.map_rel_iff.mpr he)
  rw [hcard_ind, card_edgeFinset_starPlusIsolated (by omega),
    degree_extremalGraph_zero (by omega)] at h1
  omega

theorem extremalGraph_isConnectedKCyclic {n k : ℕ} (hn : 4 ≤ n) (hk : k ≤ n - 2) :
    IsConnectedKCyclic (extremalGraph n k) k := by
  rw [isConnectedKCyclic_iff_card_edgeFinset_eq]
  exact ⟨extremalGraph_connected (by omega), by
    rw [card_edgeFinset_extremalGraph hn hk, Fintype.card_fin]⟩

/-- Isomorphism characterization of `extremalGraph n k`: a graph `G` on `V` (`n = |V| ≥ 4`)
is isomorphic to `extremalGraph n k` iff `G` has a universal vertex `v` whose deleted subgraph
`G - v` is isomorphic to `starPlusIsolated (n - 1) k`. -/
theorem iso_extremalGraph_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hn : 4 ≤ Fintype.card V) :
    Nonempty (G ≃g extremalGraph (Fintype.card V) k) ↔
      ∃ v : V, G.degree v = Fintype.card V - 1 ∧
        Nonempty ((G.induce {w : V | w ≠ v}) ≃g starPlusIsolated (Fintype.card V - 1) k) := by
  classical
  set n := Fintype.card V
  constructor
  · rintro ⟨e⟩
    let v : V := e.symm ⟨0, by omega⟩
    refine ⟨v, ?_, ?_⟩
    · rw [SimpleGraph.Iso.degree_eq e.symm ⟨0, by omega⟩, degree_extremalGraph_zero (by omega)]
    · let eSub : (G.induce {w : V | w ≠ v}) ≃g
          (extremalGraph n k).induce {w : Fin n | w ≠ ⟨0, by omega⟩} :=
        { toFun := fun x => ⟨e x.val, fun h => x.property (by
            have : e.symm (e x.val) = e.symm ⟨0, by omega⟩ := congrArg e.symm h
            simpa [v] using this)⟩
          invFun := fun y => ⟨e.symm y.val, fun h => y.property (by
            have : e (e.symm y.val) = e v := congrArg e h
            simpa [v] using this)⟩
          left_inv := fun x => by ext; simp
          right_inv := fun y => by ext; simp
          map_rel_iff' := fun {a b} => e.map_rel_iff }
      exact ⟨eSub.trans (extremalGraphInduceNeZeroIso (by omega))⟩
  · rintro ⟨v, hv, ⟨eSub⟩⟩
    have hv_adj : ∀ w : V, w ≠ v → G.Adj v w := by
      have hsub : G.neighborFinset v = Finset.univ.erase v := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          exact Finset.mem_erase.mpr
            ⟨((G.mem_neighborFinset v x).mp hx).ne.symm, Finset.mem_univ x⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
            card_neighborFinset_eq_degree, hv]
      intro w hw
      have hmem : w ∈ G.neighborFinset v := by
        rw [hsub]; exact Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩
      exact (G.mem_neighborFinset v w).mp hmem
    let eH := eSub.trans (extremalGraphInduceNeZeroIso (n := n) (k := k) (by omega)).symm
    let f : V → Fin n := fun x =>
      if hx : x = v then ⟨0, by omega⟩ else (eH ⟨x, hx⟩).val
    have hf_inj : Function.Injective f := by
      intro x y hxy
      dsimp only [f] at hxy
      by_cases hx : x = v <;> by_cases hy : y = v
      · exact hx.trans hy.symm
      · simp only [hx, ↓reduceDIte, hy] at hxy; exact False.elim ((eH ⟨y, hy⟩).property hxy.symm)
      · simp only [hx, ↓reduceDIte, hy] at hxy; exact False.elim ((eH ⟨x, hx⟩).property hxy)
      · simp only [hx, ↓reduceDIte, hy] at hxy
        exact congrArg Subtype.val (eH.injective (Subtype.ext hxy))
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp [n]⟩
    refine ⟨⟨Equiv.ofBijective f hf_bij, ?_⟩⟩
    intro a b
    change (extremalGraph n k).Adj (f a) (f b) ↔ G.Adj a b
    dsimp only [f]
    by_cases ha : a = v <;> by_cases hb : b = v
    · subst ha hb; simp
    · subst ha
      simp only [↓reduceDIte, hb]
      have hne : (⟨0, by omega⟩ : Fin n) ≠ (eH ⟨b, hb⟩).val := Ne.symm (eH ⟨b, hb⟩).property
      exact ⟨fun _ => hv_adj b hb, fun _ => Or.inl ⟨hne, Or.inl rfl⟩⟩
    · subst hb
      simp only [ha, ↓reduceDIte]
      have hne : (eH ⟨a, ha⟩).val ≠ (⟨0, by omega⟩ : Fin n) := (eH ⟨a, ha⟩).property
      exact ⟨fun _ => (hv_adj a ha).symm, fun _ => Or.inl ⟨hne, Or.inr rfl⟩⟩
    · simp only [ha, ↓reduceDIte, hb]
      exact eH.map_rel_iff

end ExtremalGraph

end Papers.arxiv_2207_04101
