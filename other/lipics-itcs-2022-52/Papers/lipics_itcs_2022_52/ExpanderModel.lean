module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Dawar and Gregory Wilsenach, "Lower
   Bounds for Symmetric Circuits for the Determinant", lipics-itcs-2022-52, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2022.52. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2022_52.CFIGadget
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Derangements.Finite
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-!
# Section 5.2 (Part 1a): Expander Model, Disjoint Matchings, and `𝔽₂`-Rank (Lemma 26)

This module defines edge expansion, balanced separators, `k`-well-connectedness, and the
union-of-3-disjoint-matchings random graph model `disjointTripleFinset n`, and proves:

* `isWellConnected_of_isAlphaExpander`: `α`-expanders are `k`-well-connected for
  `k < (2α / (9 + α)) * n`.
* `card_disjointTripleFinset_ge`: `|disjointTripleFinset n| * (6 * n * (n - 1)) ≥ (n!)³`.
* `card_perm_miss_mul_choose` & `tripleGraph_edgeBoundary_card`: exact counting helpers.
* **Lemma 26** (`sum_card_f2Ker_le`, `card_highRank_triples_ge_half`,
  `random_triple_rank_prob_ge_half`): `Pr[rk_{𝔽₂}(A_𝒢) ≥ n - O(log n)] ≥ 1 / 2`.
-/

namespace Papers.lipics_itcs_2022_52

open Equiv Equiv.Perm Finset Matrix

public section

/-! ### Undirected Adjacency, Expansion, Balanced Separators, and Well-Connectedness -/

/-- Undirected adjacency predicate of a 3-regular bipartite graph `Γ` on `Fin n ⊕ Fin n`. -/
@[expose] def CubicBipartiteGraph.bipAdj {n : ℕ} (Γ : CubicBipartiteGraph n)
    (x y : Fin n ⊕ Fin n) : Bool :=
  match x, y with
  | Sum.inl u, Sum.inr v => Γ.adj u v
  | Sum.inr v, Sum.inl u => Γ.adj u v
  | _, _ => false

theorem CubicBipartiteGraph.bipAdj_symm {n : ℕ} (Γ : CubicBipartiteGraph n)
    (x y : Fin n ⊕ Fin n) : Γ.bipAdj x y = Γ.bipAdj y x := by
  cases x <;> cases y <;> rfl

theorem CubicBipartiteGraph.bipAdj_irrefl {n : ℕ} (Γ : CubicBipartiteGraph n)
    (x : Fin n ⊕ Fin n) : Γ.bipAdj x x = false := by
  cases x <;> rfl

/-- Every vertex of `Γ` has degree 3 in `Γ.bipAdj`. -/
theorem CubicBipartiteGraph.deg_bipAdj {n : ℕ} (Γ : CubicBipartiteGraph n)
    (x : Fin n ⊕ Fin n) : (Finset.univ.filter fun y => Γ.bipAdj x y = true).card = 3 := by
  rcases x with u | v
  · have hEq : (Finset.univ.filter fun y : Fin n ⊕ Fin n => Γ.bipAdj (Sum.inl u) y = true) =
        (Finset.univ.filter fun w : Fin n => Γ.adj u w = true).image Sum.inr := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rcases y with w | w <;> simp [CubicBipartiteGraph.bipAdj]
    rw [hEq, Finset.card_image_of_injective _ Sum.inr_injective, Γ.deg_left u]
  · have hEq : (Finset.univ.filter fun y : Fin n ⊕ Fin n => Γ.bipAdj (Sum.inr v) y = true) =
        (Finset.univ.filter fun w : Fin n => Γ.adj w v = true).image Sum.inl := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      rcases y with w | w <;> simp [CubicBipartiteGraph.bipAdj]
    rw [hEq, Finset.card_image_of_injective _ Sum.inl_injective, Γ.deg_right v]

/-- The edge boundary `∂S` of `S ⊆ Fin n ⊕ Fin n`: ordered edges `(x, y)` with `x ∈ S`, `y ∉ S`. -/
@[expose] def CubicBipartiteGraph.edgeBoundary {n : ℕ} (Γ : CubicBipartiteGraph n)
    (S : Finset (Fin n ⊕ Fin n)) : Finset ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) :=
  Finset.univ.filter fun p => p.1 ∈ S ∧ p.2 ∉ S ∧ Γ.bipAdj p.1 p.2 = true

/-- `Γ` is an `α`-expander if every vertex subset `S` of size `≤ n` (`|V(Γ)| / 2`) has edge
boundary at least `α * |S|`. -/
@[expose] def IsAlphaExpander {n : ℕ} (Γ : CubicBipartiteGraph n) (α : ℝ) : Prop :=
  ∀ S : Finset (Fin n ⊕ Fin n), S.card ≤ n → α * (S.card : ℝ) ≤ ((Γ.edgeBoundary S).card : ℝ)

/-- Reachability inside an induced subgraph `T ⊆ Fin n ⊕ Fin n`. -/
@[expose] def CubicBipartiteGraph.ReachableIn {n : ℕ} (Γ : CubicBipartiteGraph n)
    (T : Finset (Fin n ⊕ Fin n)) (x y : Fin n ⊕ Fin n) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ T ∧ b ∈ T ∧ Γ.bipAdj a b = true) x y

theorem CubicBipartiteGraph.reachableIn_refl {n : ℕ} (Γ : CubicBipartiteGraph n)
    (T : Finset (Fin n ⊕ Fin n)) (x : Fin n ⊕ Fin n) : Γ.ReachableIn T x x :=
  Relation.ReflTransGen.refl

theorem CubicBipartiteGraph.reachableIn_trans {n : ℕ} (Γ : CubicBipartiteGraph n)
    (T : Finset (Fin n ⊕ Fin n)) {x y z : Fin n ⊕ Fin n}
    (h1 : Γ.ReachableIn T x y) (h2 : Γ.ReachableIn T y z) : Γ.ReachableIn T x z :=
  Relation.ReflTransGen.trans h1 h2

theorem CubicBipartiteGraph.reachableIn_symm {n : ℕ} (Γ : CubicBipartiteGraph n)
    (T : Finset (Fin n ⊕ Fin n)) {x y : Fin n ⊕ Fin n}
    (h : Γ.ReachableIn T x y) : Γ.ReachableIn T y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    refine Relation.ReflTransGen.head ?_ ih
    exact ⟨hstep.2.1, hstep.1, by rw [Γ.bipAdj_symm]; exact hstep.2.2⟩

/-- A vertex subset `S` is a *balanced separator* of `Γ` if every connected component of `Γ \ S`
has at most `n = |V(Γ)| / 2` vertices. -/
@[expose] def IsBalancedSeparator {n : ℕ} (Γ : CubicBipartiteGraph n)
    (S : Finset (Fin n ⊕ Fin n)) : Prop :=
  ∀ x ∈ Sᶜ, (@Finset.filter _ (fun y => Γ.ReachableIn Sᶜ x y) (Classical.decPred _) Sᶜ).card ≤ n

/-- `Γ` is `k`-well-connected if every balanced separator of `Γ` has strictly more than `k`
vertices. -/
@[expose] def IsWellConnected {n : ℕ} (Γ : CubicBipartiteGraph n) (k : ℕ) : Prop :=
  ∀ S : Finset (Fin n ⊕ Fin n), IsBalancedSeparator Γ S → k < S.card

/-- Greedy partition lemma: any pairwise-disjoint family `L` of finsets each of size `≤ n` whose
union has size `M ≤ 2 * n` admits a subfamily `L' ⊆ L` whose union has size in `[M / 3, n]`. -/
private theorem exists_subfamily_card_between {α : Type*} [DecidableEq α] {n : ℕ}
    (L : Finset (Finset α)) (hdisj : (L : Set (Finset α)).PairwiseDisjoint id)
    (hle : ∀ c ∈ L, c.card ≤ n) (hsum : (L.biUnion id).card ≤ 2 * n) :
    ∃ L' ⊆ L,
      ((L.biUnion id).card : ℝ) / 3 ≤ ((L'.biUnion id).card : ℝ) ∧
      (L'.biUnion id).card ≤ n := by
  classical
  set M := (L.biUnion id).card
  have hcard_union : ∀ K ⊆ L, (K.biUnion id).card = ∑ c ∈ K, c.card := fun K hKL =>
    Finset.card_biUnion fun x hx y hy hxy => hdisj (hKL hx) (hKL hy) hxy
  by_cases hex : ∃ c ∈ L, (M : ℝ) / 3 ≤ (c.card : ℝ)
  · obtain ⟨c, hcL, hcge⟩ := hex
    refine ⟨{c}, Finset.singleton_subset_iff.mpr hcL, ?_, ?_⟩
    · simpa using hcge
    · simpa using hle c hcL
  · push Not at hex
    let good := L.powerset.filter fun K => (M : ℝ) / 3 ≤ ((K.biUnion id).card : ℝ)
    have hLgood : L ∈ good := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Subset.refl _), ?_⟩
      change (M : ℝ) / 3 ≤ (M : ℝ)
      have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
      linarith
    obtain ⟨L', hL'good, hL'min⟩ := Finset.exists_min_image good Finset.card ⟨L, hLgood⟩
    have hL'sub : L' ⊆ L := Finset.mem_powerset.mp (Finset.mem_filter.mp hL'good).1
    have hL'ge : (M : ℝ) / 3 ≤ ((L'.biUnion id).card : ℝ) := (Finset.mem_filter.mp hL'good).2
    by_cases hL'le : (L'.biUnion id).card ≤ n
    · exact ⟨L', hL'sub, hL'ge, hL'le⟩
    · have hL'ne : L'.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        subst hemp; simp at hL'le
      obtain ⟨c, hcL'⟩ := hL'ne
      have herase_not : L'.erase c ∉ good := fun hg => by
        have h1 := hL'min (L'.erase c) hg
        have h2 := Finset.card_erase_lt_of_mem hcL'
        omega
      have herase_lt : (((L'.erase c).biUnion id).card : ℝ) < (M : ℝ) / 3 := by
        by_contra hge
        push Not at hge
        exact herase_not (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr ((Finset.erase_subset c L').trans hL'sub), hge⟩)
      have hL'split : (L'.biUnion id).card = ((L'.erase c).biUnion id).card + c.card := by
        rw [hcard_union L' hL'sub,
          hcard_union (L'.erase c) ((Finset.erase_subset c L').trans hL'sub),
          add_comm, Finset.add_sum_erase _ _ hcL']
      have hL'lt : ((L'.biUnion id).card : ℝ) < 2 * (M : ℝ) / 3 := by
        have h1 : (c.card : ℝ) < (M : ℝ) / 3 := hex c (hL'sub hcL')
        have h2 : ((L'.biUnion id).card : ℝ) =
            (((L'.erase c).biUnion id).card : ℝ) + (c.card : ℝ) := by
          exact_mod_cast hL'split
        linarith
      have hcompl_card : ((L \ L').biUnion id).card + (L'.biUnion id).card = M := by
        rw [hcard_union (L \ L') Finset.sdiff_subset, hcard_union L' hL'sub,
          Finset.sum_sdiff hL'sub, ← hcard_union L (Subset.refl _)]
      refine ⟨L \ L', Finset.sdiff_subset, ?_, ?_⟩
      · have hcast : (((L \ L').biUnion id).card : ℝ) + ((L'.biUnion id).card : ℝ) = (M : ℝ) := by
          exact_mod_cast hcompl_card
        linarith
      · omega

/-- Every `α`-expander (`α > 0`) on `(n, n)` vertices is `k`-well-connected whenever
`(k : ℝ) < (2 * α / (9 + α)) * n`. -/
theorem isWellConnected_of_isAlphaExpander {n k : ℕ} {α : ℝ} (hα : 0 < α)
    (Γ : CubicBipartiteGraph n) (hexp : IsAlphaExpander Γ α)
    (hk : (k : ℝ) < (2 * α / (9 + α)) * (n : ℝ)) : IsWellConnected Γ k := by
  classical
  intro S hS
  set T := Sᶜ
  let comp : Fin n ⊕ Fin n → Finset (Fin n ⊕ Fin n) := fun x =>
    T.filter fun y => Γ.ReachableIn T x y
  let L : Finset (Finset (Fin n ⊕ Fin n)) := T.image comp
  have hdisj : (L : Set (Finset (Fin n ⊕ Fin n))).PairwiseDisjoint id := by
    intro c₁ hc₁ c₂ hc₂ hne
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hc₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hc₂
    rw [Function.onFun, id, id, Finset.disjoint_left]
    intro z hz₁ hz₂
    apply hne
    have hr₁ : Γ.ReachableIn T x₁ z := (Finset.mem_filter.mp hz₁).2
    have hr₂ : Γ.ReachableIn T x₂ z := (Finset.mem_filter.mp hz₂).2
    have h12 : Γ.ReachableIn T x₁ x₂ := Γ.reachableIn_trans T hr₁ (Γ.reachableIn_symm T hr₂)
    ext w
    simp only [comp, Finset.mem_filter]
    exact ⟨fun ⟨hw, hr⟩ => ⟨hw, Γ.reachableIn_trans T (Γ.reachableIn_symm T h12) hr⟩,
      fun ⟨hw, hr⟩ => ⟨hw, Γ.reachableIn_trans T h12 hr⟩⟩
  have hunion : L.biUnion id = T := by
    ext x
    simp only [L, Finset.mem_biUnion, Finset.mem_image, id]
    constructor
    · rintro ⟨_, ⟨_, _, rfl⟩, hx⟩; exact (Finset.mem_filter.mp hx).1
    · intro hx; exact ⟨comp x, ⟨x, hx, rfl⟩, Finset.mem_filter.mpr ⟨hx, Γ.reachableIn_refl T x⟩⟩
  have hle : ∀ c ∈ L, c.card ≤ n := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact hS x hx
  have hTcard : T.card + S.card = 2 * n := by
    have h : T.card + S.card = Fintype.card (Fin n ⊕ Fin n) := Finset.card_compl_add_card S
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    omega
  obtain ⟨L', hL'sub, hAge, hAle⟩ :=
    exists_subfamily_card_between L hdisj hle (by rw [hunion]; omega)
  set A := L'.biUnion id
  have hA_sub_T : A ⊆ T := by
    rw [← hunion]; exact Finset.biUnion_subset_biUnion_of_subset_left id hL'sub
  have hA_closed : ∀ x ∈ A, ∀ y ∈ T, Γ.bipAdj x y = true → y ∈ A := by
    intro x hx y hy hadj
    obtain ⟨c, hcL', hxc⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_image.mp (hL'sub hcL')
    have hxT : x ∈ T := (Finset.mem_filter.mp hxc).1
    have hrx : Γ.ReachableIn T x₀ x := (Finset.mem_filter.mp hxc).2
    have hry : Γ.ReachableIn T x₀ y := Relation.ReflTransGen.tail hrx ⟨hxT, hy, hadj⟩
    exact Finset.mem_biUnion.mpr ⟨comp x₀, hcL', Finset.mem_filter.mpr ⟨hy, hry⟩⟩
  -- Every edge in `∂A` has its second endpoint in `S`.
  have hbd_sub : Γ.edgeBoundary A ⊆
      S.biUnion fun y =>
        (Finset.univ.filter fun x => Γ.bipAdj y x = true).image fun x => (x, y) := by
    intro ⟨x, y⟩ hp
    rw [CubicBipartiteGraph.edgeBoundary, Finset.mem_filter] at hp
    obtain ⟨_, hxA, hyA, hadj⟩ := hp
    have hyS : y ∈ S := by
      by_contra hnot
      exact hyA (hA_closed x hxA y (Finset.mem_compl.mpr hnot) hadj)
    refine Finset.mem_biUnion.mpr ⟨y, hyS, Finset.mem_image.mpr ⟨x, ?_, rfl⟩⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [Γ.bipAdj_symm]; exact hadj⟩
  have hbd_le : (Γ.edgeBoundary A).card ≤ 3 * S.card := by
    calc (Γ.edgeBoundary A).card
        ≤ (S.biUnion fun y =>
            (Finset.univ.filter fun x => Γ.bipAdj y x = true).image fun x => (x, y)).card :=
          Finset.card_le_card hbd_sub
      _ ≤ ∑ y ∈ S, ((Finset.univ.filter fun x => Γ.bipAdj y x = true).image fun x => (x, y)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ y ∈ S, (Finset.univ.filter fun x => Γ.bipAdj y x = true).card :=
          Finset.sum_le_sum fun y _ => Finset.card_image_le
      _ = ∑ _y ∈ S, 3 := Finset.sum_congr rfl fun y _ => Γ.deg_bipAdj y
      _ = 3 * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hexpA : α * (A.card : ℝ) ≤ ((Γ.edgeBoundary A).card : ℝ) := hexp A hAle
  have hbd_le_r : ((Γ.edgeBoundary A).card : ℝ) ≤ 3 * (S.card : ℝ) := by exact_mod_cast hbd_le
  have hT_r : (T.card : ℝ) + (S.card : ℝ) = 2 * (n : ℝ) := by exact_mod_cast hTcard
  rw [hunion] at hAge
  have h9pos : 0 < 9 + α := by linarith
  have hS_ge : (2 * α / (9 + α)) * (n : ℝ) ≤ (S.card : ℝ) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h9pos]
    nlinarith
  have hk_lt_S : (k : ℝ) < (S.card : ℝ) := lt_of_lt_of_le hk hS_ge
  exact_mod_cast hk_lt_S

/-! ### Random Union of 3 Disjoint Matchings (`disjointTripleFinset n`) -/

/-- The finite set of triples `(π₁, π₂, π₃)` of pairwise disjoint permutations of `Fin n`. -/
@[expose] def disjointTripleFinset (n : ℕ) :
    Finset (Perm (Fin n) × Perm (Fin n) × Perm (Fin n)) :=
  Finset.univ.filter fun t =>
    ∀ u : Fin n, t.1 u ≠ t.2.1 u ∧ t.1 u ≠ t.2.2 u ∧ t.2.1 u ≠ t.2.2 u

/-- The 3-regular bipartite graph formed by a triple of pairwise disjoint permutations. -/
@[expose] def tripleGraph {n : ℕ}
    (t : Perm (Fin n) × Perm (Fin n) × Perm (Fin n))
    (ht : t ∈ disjointTripleFinset n) : CubicBipartiteGraph n where
  adj u v := decide (t.1 u = v ∨ t.2.1 u = v ∨ t.2.2 u = v)
  deg_left u := by
    have hdisj := (Finset.mem_filter.mp ht).2 u
    have hEq : (Finset.univ.filter fun v : Fin n =>
        decide (t.1 u = v ∨ t.2.1 u = v ∨ t.2.2 u = v) = true) =
        {t.1 u, t.2.1 u, t.2.2 u} := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => h.elim (fun e => Or.inl e.symm)
          (fun h' => h'.elim (fun e => Or.inr (Or.inl e.symm))
            (fun e => Or.inr (Or.inr e.symm))),
        fun h => h.elim (fun e => Or.inl e.symm)
          (fun h' => h'.elim (fun e => Or.inr (Or.inl e.symm))
            (fun e => Or.inr (Or.inr e.symm)))⟩
    rw [hEq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hdisj.2.2]
    · simp [hdisj.1, hdisj.2.1]
  deg_right v := by
    have happ : ∀ (σ : Perm (Fin n)) (x : Fin n), σ (σ⁻¹ x) = x := fun σ x => σ.apply_symm_apply x
    have hinv : ∀ (σ : Perm (Fin n)) (x : Fin n), σ⁻¹ (σ x) = x := fun σ x => σ.symm_apply_apply x
    have hdisj_inv : t.1⁻¹ v ≠ t.2.1⁻¹ v ∧ t.1⁻¹ v ≠ t.2.2⁻¹ v ∧ t.2.1⁻¹ v ≠ t.2.2⁻¹ v := by
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have h1 := (Finset.mem_filter.mp ht).2 (t.1⁻¹ v)
        exact h1.1 (by rw [happ, h, happ])
      · have h1 := (Finset.mem_filter.mp ht).2 (t.1⁻¹ v)
        exact h1.2.1 (by rw [happ, h, happ])
      · have h1 := (Finset.mem_filter.mp ht).2 (t.2.1⁻¹ v)
        exact h1.2.2 (by rw [happ, h, happ])
    have hEq : (Finset.univ.filter fun u : Fin n =>
        decide (t.1 u = v ∨ t.2.1 u = v ∨ t.2.2 u = v) = true) =
        {t.1⁻¹ v, t.2.1⁻¹ v, t.2.2⁻¹ v} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | h | h)
        · left; rw [← h, hinv]
        · right; left; rw [← h, hinv]
        · right; right; rw [← h, hinv]
      · rintro (rfl | rfl | rfl)
        · exact Or.inl (happ _ _)
        · exact Or.inr (Or.inl (happ _ _))
        · exact Or.inr (Or.inr (happ _ _))
    rw [hEq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]; exact hdisj_inv.2.2
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hdisj_inv.1, hdisj_inv.2.1⟩

/-- For `n ≥ 3`, `3 * numDerangements n ≥ n!`. -/
private theorem three_mul_numDerangements_ge : ∀ n : ℕ, 3 ≤ n →
    n.factorial ≤ 3 * numDerangements n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    match n with
    | 0 | 1 | 2 => omega
    | 3 => decide
    | 4 => decide
    | k + 5 =>
      have h1 := ih (k + 4) (by omega) (by omega)
      have h2 := ih (k + 3) (by omega) (by omega)
      rw [show k + 5 = (k + 3) + 2 from rfl, numDerangements_add_two]
      have hfac : ((k + 3) + 2).factorial = (k + 4) * ((k + 4).factorial + (k + 3).factorial) := by
        have hA : (k + 4).factorial = (k + 4) * (k + 3).factorial := Nat.factorial_succ (k + 3)
        have hB : (k + 5).factorial = (k + 5) * (k + 4).factorial := Nat.factorial_succ (k + 4)
        nlinarith
      rw [hfac]
      nlinarith

/-- For any fixed derangement `σ` of `Fin n` (`n ≥ 4`), at least `(n - 2)! / 2` permutations of
`Fin n` avoid both `id` and `σ`. -/
private theorem card_avoid_two_ge {n : ℕ} (hn : 4 ≤ n) (σ : Perm (Fin n))
    (_hσ : ∀ i, σ i ≠ i) :
    (n - 2).factorial ≤
      2 * (Finset.univ.filter fun τ : Perm (Fin n) => ∀ i, τ i ≠ i ∧ τ i ≠ σ i).card := by
  classical
  -- Step 1: Count valid injective prefixes of length `k ≤ n - 4`.
  let Pref (k : ℕ) (hk : k ≤ n) : Finset (Fin k → Fin n) :=
    Finset.univ.filter fun f =>
      Function.Injective f ∧ ∀ i : Fin k, f i ≠ i.castLE hk ∧ f i ≠ σ (i.castLE hk)
  have hPref_step : ∀ k (hk : k + 1 ≤ n),
      (n - k - 2) * (Pref k (by omega)).card ≤ (Pref (k + 1) hk).card := by
    intro k hk
    let restrict : (Fin (k + 1) → Fin n) → (Fin k → Fin n) := fun g i => g i.castSucc
    have hmap : ∀ g ∈ Pref (k + 1) hk, restrict g ∈ Pref k (by omega) := by
      intro g hg
      obtain ⟨_, hinj, hav⟩ := Finset.mem_filter.mp hg
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij =>
        Fin.castSucc_injective k (hinj hij), fun i => hav i.castSucc⟩
    have hfib : ∀ f ∈ Pref k (by omega),
        n - k - 2 ≤ ((Pref (k + 1) hk).filter fun g => restrict g = f).card := by
      intro f hf
      obtain ⟨_, hinj, hav⟩ := Finset.mem_filter.mp hf
      let last : Fin n := ⟨k, by omega⟩
      let bad : Finset (Fin n) := Finset.univ.image f ∪ {last, σ last}
      have hbad_le : bad.card ≤ k + 2 := by
        dsimp only [bad]
        have h1 := Finset.card_union_le (Finset.univ.image f) {last, σ last}
        have h2 : (Finset.univ.image f).card ≤ k :=
          Finset.card_image_le.trans (by simp)
        have h3 : ({last, σ last} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        omega
      have hgood_ge : n - k - 2 ≤ badᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]; omega
      refine hgood_ge.trans ?_
      let extF (v : Fin n) : Fin (k + 1) → Fin n := Fin.snoc f v
      refine Finset.card_le_card_of_injOn extF ?_ ?_
      · intro v hv
        have hv' : v ∉ bad := Finset.mem_compl.mp hv
        have hv_img : ∀ i : Fin k, f i ≠ v := fun i hi =>
          hv' (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩))
        have hv_ne1 : v ≠ last := fun h => hv' (Finset.mem_union_right _ (by simp [h]))
        have hv_ne2 : v ≠ σ last := fun h => hv' (Finset.mem_union_right _ (by simp [h]))
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
        · intro i j
          refine Fin.lastCases ?_ (fun i' => ?_) i <;>
            refine Fin.lastCases ?_ (fun j' => ?_) j <;> intro hij
          · rfl
          · exfalso; simp only [extF, Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact hv_img j' hij.symm
          · exfalso; simp only [extF, Fin.snoc_last, Fin.snoc_castSucc] at hij
            exact hv_img i' hij
          · simp only [extF, Fin.snoc_castSucc] at hij
            exact congrArg Fin.castSucc (hinj hij)
        · intro i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp only [extF, Fin.snoc_last]
            exact ⟨hv_ne1, hv_ne2⟩
          · simp only [extF, Fin.snoc_castSucc]
            exact hav i'
        · ext i; simp [restrict, extF]
      · intro v₁ _ v₂ _ h
        have := congrFun h (Fin.last k)
        simpa [extF] using this
    calc (n - k - 2) * (Pref k (by omega)).card
        = ∑ _f ∈ Pref k (by omega), (n - k - 2) := by
            rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ f ∈ Pref k (by omega), ((Pref (k + 1) hk).filter fun g => restrict g = f).card :=
          Finset.sum_le_sum hfib
      _ = (Pref (k + 1) hk).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext g; simp only [Finset.mem_biUnion, Finset.mem_filter]
            exact ⟨fun ⟨_, _, hg, _⟩ => hg, fun hg => ⟨restrict g, hmap g hg, hg, rfl⟩⟩
          · intro f₁ _ f₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
            intro g h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  -- Induct from `k = 0` to `k = n - 4`.
  have hPref_ge : (n - 2).factorial ≤ 2 * (Pref (n - 4) (by omega)).card := by
    suffices ∀ k (hk : k ≤ n - 4),
        (n - 2).factorial ≤ (n - 2 - k).factorial * (Pref k (by omega)).card by
      have h := this (n - 4) (le_refl _)
      have heq : n - 2 - (n - 4) = 2 := by omega
      rw [heq] at h; simpa using h
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : (Pref 0 (by omega)).card = 1 := by
        have : Pref 0 (by omega) = Finset.univ := by
          ext f; simp only [Pref, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact ⟨fun i => i.elim0, fun i => i.elim0⟩
        rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_zero]
      simp [h0]
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hstep := hPref_step k (by omega)
      have hfac : (n - 2 - k).factorial = (n - k - 2) * (n - 2 - (k + 1)).factorial := by
        have heq : n - 2 - k = (n - 2 - (k + 1)) + 1 := by omega
        rw [heq, Nat.factorial_succ]
        have : n - 2 - (k + 1) + 1 = n - k - 2 := by omega
        rw [this]
      calc (n - 2).factorial
          ≤ (n - 2 - k).factorial * (Pref k (by omega)).card := hprev
        _ = (n - 2 - (k + 1)).factorial * ((n - k - 2) * (Pref k (by omega)).card) := by
            rw [hfac]; ring
        _ ≤ (n - 2 - (k + 1)).factorial * (Pref (k + 1) (by omega)).card :=
            Nat.mul_le_mul_left _ hstep
  -- Step 2: Every valid `(n - 4)`-prefix extends to a full valid permutation via `4 × 4` Hall.
  have hext : ∀ f ∈ Pref (n - 4) (by omega),
      ∃ τ : Perm (Fin n), (∀ i, τ i ≠ i ∧ τ i ≠ σ i) ∧
        ∀ i : Fin (n - 4), τ (i.castLE (by omega)) = f i := by
    intro f hf
    obtain ⟨_, hinj, hav⟩ := Finset.mem_filter.mp hf
    let R : Finset (Fin n) := Finset.univ.filter fun i => n - 4 ≤ i.val
    let T : Finset (Fin n) := (Finset.univ.image f)ᶜ
    have hRcard : R.card = 4 := by
      have hcompl : Rᶜ = Finset.univ.image (Fin.castLE (by omega : n - 4 ≤ n)) := by
        ext i; simp only [R, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le, Finset.mem_image]
        exact ⟨fun hi => ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
      have h1 := Finset.card_compl_add_card R
      rw [hcompl, Finset.card_image_of_injective _ (Fin.castLE_injective _),
        Finset.card_univ, Fintype.card_fin, Fintype.card_fin] at h1
      omega
    have hTcard : T.card = 4 := by
      rw [Finset.card_compl, Finset.card_image_of_injective _ hinj,
        Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
      omega
    let nbr (i : R) : Finset (Fin n) := T.filter fun j => j ≠ i.1 ∧ j ≠ σ i.1
    have hdegR : ∀ i : R, 2 ≤ (nbr i).card := by
      intro i
      have hsub : T \ {i.1, σ i.1} ⊆ nbr i := by
        intro j hj
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hj
        exact Finset.mem_filter.mpr ⟨hj.1, fun h => hj.2 (Or.inl h), fun h => hj.2 (Or.inr h)⟩
      have h1 : T.card - ({i.1, σ i.1} : Finset (Fin n)).card ≤ (T \ {i.1, σ i.1}).card :=
        Finset.le_card_sdiff _ _
      have h2 : ({i.1, σ i.1} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      have h3 := Finset.card_le_card hsub
      omega
    have hdegT : ∀ j ∈ T, 2 ≤ (R.filter fun i => j ≠ i ∧ j ≠ σ i).card := by
      intro j hj
      have hsub : R \ {j, σ⁻¹ j} ⊆ R.filter fun i => j ≠ i ∧ j ≠ σ i := by
        intro i hi
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hi
        refine Finset.mem_filter.mpr
          ⟨hi.1, fun h => hi.2 (Or.inl h.symm), fun h => hi.2 (Or.inr ?_)⟩
        rw [h]; exact (σ.symm_apply_apply i).symm
      have h1 : R.card - ({j, σ⁻¹ j} : Finset (Fin n)).card ≤ (R \ {j, σ⁻¹ j}).card :=
        Finset.le_card_sdiff _ _
      have h2 : ({j, σ⁻¹ j} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
      have h3 := Finset.card_le_card hsub
      omega
    have hHall : ∀ S : Finset R, S.card ≤ (S.biUnion nbr).card := by
      intro S
      have hSle4 : S.card ≤ 4 := by
        calc S.card ≤ (Finset.univ : Finset R).card := Finset.card_le_univ S
          _ = R.card := Fintype.card_coe R
          _ = 4 := hRcard
      have hsubT : S.biUnion nbr ⊆ T := fun j hj => by
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hj
        exact (Finset.mem_filter.mp hi).1
      by_cases hS0 : S.card = 0
      · omega
      · by_cases hS2 : S.card ≤ 2
        · obtain ⟨i, hiS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          have h1 : (nbr i).card ≤ (S.biUnion nbr).card :=
            Finset.card_le_card (Finset.subset_biUnion_of_mem nbr hiS)
          have h2 := hdegR i
          omega
        · -- `S.card = 3` or `S.card = 4`.
          by_contra hlt
          push Not at hlt
          have hmiss : (T \ S.biUnion nbr).Nonempty := by
            refine Finset.card_pos.mp ?_
            have := Finset.le_card_sdiff (S.biUnion nbr) T
            omega
          obtain ⟨j, hj⟩ := hmiss
          have hjT : j ∈ T := (Finset.mem_sdiff.mp hj).1
          have hjNot : j ∉ S.biUnion nbr := (Finset.mem_sdiff.mp hj).2
          have hnbr_j_sub : (R.filter fun i => j ≠ i ∧ j ≠ σ i) ⊆
              R \ S.image Subtype.val := by
            intro i hi
            rw [Finset.mem_filter] at hi
            refine Finset.mem_sdiff.mpr ⟨hi.1, fun him => ?_⟩
            obtain ⟨i', hi'S, rfl⟩ := Finset.mem_image.mp him
            exact hjNot (Finset.mem_biUnion.mpr ⟨i', hi'S, Finset.mem_filter.mpr ⟨hjT, hi.2⟩⟩)
          have h1 := hdegT j hjT
          have h2 := Finset.card_le_card hnbr_j_sub
          have h3 : (R \ S.image Subtype.val).card = R.card - S.card := by
            rw [Finset.card_sdiff_of_subset (fun x hx => by
              obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx; exact y.2),
              Finset.card_image_of_injective _ Subtype.val_injective]
          omega
    obtain ⟨g, hginj, hgmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective nbr).mp hHall
    -- Glue `f` on `< n - 4` and `g` on `≥ n - 4` into a bijection `τ : Perm (Fin n)`.
    let fn (i : Fin n) : Fin n :=
      if h : i.val < n - 4 then f ⟨i.val, h⟩
      else g ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    have hfn_inj : Function.Injective fn := by
      intro i₁ i₂ heq
      dsimp only [fn] at heq
      split_ifs at heq with h1 h2 h2
      · exact Fin.ext (by simpa using congrArg Fin.val (hinj heq))
      · exfalso
        have hgT : g ⟨i₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩ ∈ T :=
          (Finset.mem_filter.mp (hgmem _)).1
        rw [← heq] at hgT
        exact Finset.mem_compl.mp hgT (Finset.mem_image_of_mem f (Finset.mem_univ _))
      · exfalso
        have hgT : g ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩ ∈ T :=
          (Finset.mem_filter.mp (hgmem _)).1
        rw [heq] at hgT
        exact Finset.mem_compl.mp hgT (Finset.mem_image_of_mem f (Finset.mem_univ _))
      · exact congrArg Subtype.val (hginj heq)
    refine ⟨Equiv.ofBijective fn ((Finite.injective_iff_bijective).mp hfn_inj), ?_, ?_⟩
    · intro i
      change fn i ≠ i ∧ fn i ≠ σ i
      dsimp only [fn]
      split_ifs with h
      · exact hav ⟨i.val, h⟩
      · exact (Finset.mem_filter.mp
          (hgmem ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩)).2
    · intro i
      change fn (i.castLE _) = f i
      simp only [fn, Fin.val_castLE, i.isLt, ↓reduceDIte]
  -- Distinct prefixes extend to distinct valid permutations.
  refine hPref_ge.trans (Nat.mul_le_mul_left 2 ?_)
  let extFn (f : Fin (n - 4) → Fin n) : Perm (Fin n) :=
    if hf : f ∈ Pref (n - 4) (by omega) then (hext f hf).choose else 1
  refine Finset.card_le_card_of_injOn extFn ?_ ?_
  · intro f hf
    have hmem : f ∈ Pref (n - 4) (by omega) := hf
    have heqF : extFn f = (hext f hmem).choose := by dsimp only [extFn]; split_ifs; rfl
    rw [Finset.mem_coe, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, heqF ▸ (hext f hmem).choose_spec.1⟩
  · intro f₁ hf₁ f₂ hf₂ heq
    have hm1 : f₁ ∈ Pref (n - 4) (by omega) := hf₁
    have hm2 : f₂ ∈ Pref (n - 4) (by omega) := hf₂
    have heq' : (hext f₁ hm1).choose = (hext f₂ hm2).choose := by
      have h1 : extFn f₁ = (hext f₁ hm1).choose := by dsimp only [extFn]; split_ifs; rfl
      have h2 : extFn f₂ = (hext f₂ hm2).choose := by dsimp only [extFn]; split_ifs; rfl
      rw [← h1, ← h2, heq]
    ext i
    rw [← (hext f₁ hm1).choose_spec.2 i, heq', (hext f₂ hm2).choose_spec.2 i]

/-- **Triple-Model Denominator Bound**: for `n ≥ 4`, the number of pairwise disjoint triples of
permutations of `Fin n` satisfies `|disjointTripleFinset n| * (6 * n * (n - 1)) ≥ (n!)³`. -/
theorem card_disjointTripleFinset_ge {n : ℕ} (hn : 4 ≤ n) :
    (n.factorial) ^ 3 ≤ (disjointTripleFinset n).card * (6 * n * (n - 1)) := by
  classical
  -- Biject `disjointTripleFinset n` with `(π₁, σ, τ)` (`σ` a derangement, `τ` avoiding `1, σ`).
  let derang : Finset (Perm (Fin n)) := Finset.univ.filter fun σ => ∀ i, σ i ≠ i
  have hderang_card : n.factorial ≤ 3 * derang.card := by
    have hEq : derang.card = Fintype.card (derangements (Fin n)) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun σ hσ => ⟨σ, (Finset.mem_filter.mp hσ).2⟩)
        (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
        (fun σ _ => ⟨σ.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ.2⟩, rfl⟩)
    rw [hEq, card_derangements_fin_eq_numDerangements]
    exact three_mul_numDerangements_ge n (by omega)
  let avoid (σ : Perm (Fin n)) : Finset (Perm (Fin n)) :=
    Finset.univ.filter fun τ => ∀ i, τ i ≠ i ∧ τ i ≠ σ i
  let S : Finset (Perm (Fin n) × Perm (Fin n) × Perm (Fin n)) :=
    (Finset.univ : Finset (Perm (Fin n))).biUnion fun π₁ =>
      derang.biUnion fun σ => (avoid σ).image fun τ => (π₁, π₁ * σ, π₁ * τ)
  have hS_eq : S = disjointTripleFinset n := by
    ext ⟨π₁, π₂, π₃⟩
    simp only [S, disjointTripleFinset, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_image, Finset.mem_filter, Prod.mk.injEq, derang, avoid]
    constructor
    · rintro ⟨π₁', σ, hσ, τ, hτ, rfl, rfl, rfl⟩ u
      refine ⟨fun h => hσ u (Equiv.injective π₁' h).symm,
        fun h => (hτ u).1 (Equiv.injective π₁' h).symm,
        fun h => (hτ u).2 (Equiv.injective π₁' h).symm⟩
    · intro h
      refine ⟨π₁, π₁⁻¹ * π₂, fun u heq => (h u).1 (by
        have := congrArg π₁ heq; simpa using this.symm),
        π₁⁻¹ * π₃, fun u => ⟨fun heq => (h u).2.1 (by
          have := congrArg π₁ heq; simpa using this.symm),
        fun heq => (h u).2.2 (by
          have := congrArg π₁ heq; simpa using this.symm)⟩,
        rfl, mul_inv_cancel_left _ _, mul_inv_cancel_left _ _⟩
  have hS_card : S.card = ∑ _π₁ : Perm (Fin n), ∑ σ ∈ derang, (avoid σ).card := by
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun π₁ _ => ?_
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun σ _ => Finset.card_image_of_injective _ ?_
        intro τ₁ τ₂ h
        have h3 : π₁ * τ₁ = π₁ * τ₂ := (Prod.mk.inj (Prod.mk.inj h).2).2
        exact mul_left_cancel h3
      · intro σ₁ _ σ₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
        intro t h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
        exact hne (mul_left_cancel (Prod.mk.inj (Prod.mk.inj hEq).2).1).symm
    · intro π₁ _ π₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro t h1 h2
      obtain ⟨_, _, h1'⟩ := Finset.mem_biUnion.mp h1
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1'
      obtain ⟨_, _, h2'⟩ := Finset.mem_biUnion.mp h2
      obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2'
      exact hne (Prod.mk.inj hEq).1.symm
  have hsum_ge :
      n.factorial * (derang.card * (n - 2).factorial) ≤ 2 * (disjointTripleFinset n).card := by
    rw [← hS_eq, hS_card, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      smul_eq_mul, mul_left_comm 2]
    refine Nat.mul_le_mul_left _ ?_
    rw [Finset.mul_sum]
    calc derang.card * (n - 2).factorial
        = ∑ _σ ∈ derang, (n - 2).factorial := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ σ ∈ derang, 2 * (avoid σ).card :=
          Finset.sum_le_sum fun σ hσ => card_avoid_two_ge hn σ (Finset.mem_filter.mp hσ).2
  have hfac_rel : n.factorial = n * (n - 1) * (n - 2).factorial := by
    have h1 : n = (n - 1) + 1 := by omega
    have h2 : n - 1 = (n - 2) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ, ← h1]
    conv_lhs => rw [h2, Nat.factorial_succ, ← h2]
    ring
  calc (n.factorial) ^ 3
      = n.factorial * n.factorial * (n * (n - 1) * (n - 2).factorial) := by
          rw [← hfac_rel]; ring
    _ ≤ n.factorial * (3 * derang.card) * (n * (n - 1) * (n - 2).factorial) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hderang_card)
    _ = 3 * n * (n - 1) * (n.factorial * (derang.card * (n - 2).factorial)) := by ring
    _ ≤ 3 * n * (n - 1) * (2 * (disjointTripleFinset n).card) := Nat.mul_le_mul_left _ hsum_ge
    _ = (disjointTripleFinset n).card * (6 * n * (n - 1)) := by ring

theorem card_disjointTripleFinset_pos {n : ℕ} (hn : 4 ≤ n) :
    0 < (disjointTripleFinset n).card := by
  have h := card_disjointTripleFinset_ge hn
  have hfac : 0 < (n.factorial) ^ 3 := pow_pos (Nat.factorial_pos n) 3
  by_contra h0
  have : (disjointTripleFinset n).card = 0 := by omega
  rw [this, zero_mul] at h
  omega

/-! ### Lemma 25: First-Moment Expander Bound on `disjointTripleFinset n` -/

/-- Hypergeometric permutation count: for `A, B ⊆ Fin n` with `|A| = a ≥ |B| = b` and `r ≤ b`,
the number of permutations `π` with `|{v ∈ B : π⁻¹ v ∉ A}| = r` satisfies
`count * C(n, b) = C(a, a - b + r) * C(n - a, r) * n!`. -/
theorem card_perm_miss_mul_choose {n : ℕ} (A B : Finset (Fin n))
    (hab : B.card ≤ A.card) (r : ℕ) :
    (Finset.univ.filter fun π : Perm (Fin n) => (B.filter fun v => π⁻¹ v ∉ A).card = r).card *
        n.choose B.card =
      A.card.choose (A.card - B.card + r) * (n - A.card).choose r * n.factorial := by
  classical
  set a := A.card
  set b := B.card
  -- Map `π` to `S = π⁻¹(B)`, which has `|S| = b`, `|S ∩ A| = b - r`, `|S \ A| = r`.
  let preB (π : Perm (Fin n)) : Finset (Fin n) := B.image (π⁻¹ : Perm (Fin n))
  let goodS : Finset (Finset (Fin n)) :=
    (Finset.univ.powersetCard b).filter fun S => (S \ A).card = r
  have hpreB_card : ∀ π : Perm (Fin n), (preB π).card = b := fun π =>
    Finset.card_image_of_injective B π⁻¹.injective
  have hpreB_diff : ∀ π : Perm (Fin n),
      (preB π \ A).card = (B.filter fun v => π⁻¹ v ∉ A).card := fun π => by
    have hEq : preB π \ A = (B.filter fun v => π⁻¹ v ∉ A).image (π⁻¹ : Perm (Fin n)) := by
      ext u; simp only [preB, Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨⟨v, hv, rfl⟩, hu⟩; exact ⟨v, ⟨hv, hu⟩, rfl⟩
      · rintro ⟨v, ⟨hv, hu⟩, rfl⟩; exact ⟨⟨v, hv, rfl⟩, hu⟩
    rw [hEq, Finset.card_image_of_injective _ π⁻¹.injective]
  -- For each `S ∈ goodS`, the fiber `{π | preB π = S}` has cardinality `b! * (n - b)!`.
  have hfib_card : ∀ S : Finset (Fin n), S.card = b →
      (Finset.univ.filter fun π : Perm (Fin n) => preB π = S).card =
        b.factorial * (n - b).factorial := by
    intro S hScard
    have hEq : ∀ π : Perm (Fin n), preB π = S ↔ ∀ u, u ∈ S ↔ π u ∈ B := fun π => by
      have happ : ∀ v, π (π⁻¹ v) = v := fun v => π.apply_symm_apply v
      constructor
      · intro h u; rw [← h]; simp only [preB, Finset.mem_image]
        exact ⟨fun ⟨v, hv, hv'⟩ => by rw [← hv', happ]; exact hv,
          fun hu => ⟨π u, hu, π.symm_apply_apply u⟩⟩
      · intro h; ext u; simp only [preB, Finset.mem_image]
        exact ⟨fun ⟨v, hv, hv'⟩ => (h u).mpr (by rw [← hv', happ]; exact hv),
          fun hu => ⟨π u, (h u).mp hu, π.symm_apply_apply u⟩⟩
    -- Biject with `(S ≃ B) × (↥(Sᶜ) ≃ ↥(Bᶜ))`.
    let fib := Finset.univ.filter fun π : Perm (Fin n) => preB π = S
    have hbij : fib.card = Fintype.card ((S ≃ B) × (↥(Sᶜ) ≃ ↥(Bᶜ))) := by
      rw [← Finset.card_univ]
      refine Finset.card_bij
        (fun π hπ =>
          let h := (hEq π).mp (Finset.mem_filter.mp hπ).2
          (⟨fun x => ⟨π x.1, (h x.1).mp x.2⟩,
            fun y => ⟨π⁻¹ y.1, (h (π⁻¹ y.1)).mpr (by simp [y.2])⟩,
            fun x => Subtype.ext (π.symm_apply_apply x.1),
            fun y => Subtype.ext (π.apply_symm_apply y.1)⟩,
           ⟨fun x => ⟨π x.1, Finset.mem_compl.mpr fun hm =>
              Finset.mem_compl.mp x.2 ((h x.1).mpr hm)⟩,
            fun y => ⟨π⁻¹ y.1, Finset.mem_compl.mpr fun hm =>
              Finset.mem_compl.mp y.2 (by simpa using (h (π⁻¹ y.1)).mp hm)⟩,
            fun x => Subtype.ext (π.symm_apply_apply x.1),
            fun y => Subtype.ext (π.apply_symm_apply y.1)⟩))
        (fun _ _ => Finset.mem_univ _)
        (fun π₁ hπ₁ π₂ hπ₂ heq => by
          ext u
          by_cases hu : u ∈ S
          · exact congrArg Fin.val
              (congrArg Subtype.val (Equiv.ext_iff.mp (Prod.mk.inj heq).1 ⟨u, hu⟩))
          · exact congrArg Fin.val (congrArg Subtype.val
              (Equiv.ext_iff.mp (Prod.mk.inj heq).2 ⟨u, Finset.mem_compl.mpr hu⟩)))
        (fun ⟨e₁, e₂⟩ _ => by
          let toF : Fin n → Fin n := fun u =>
            if h : u ∈ S then (e₁ ⟨u, h⟩).1 else (e₂ ⟨u, Finset.mem_compl.mpr h⟩).1
          let invF : Fin n → Fin n := fun v =>
            if h : v ∈ B then (e₁.symm ⟨v, h⟩).1 else (e₂.symm ⟨v, Finset.mem_compl.mpr h⟩).1
          have hL : Function.LeftInverse invF toF := fun u => by
            dsimp only [toF, invF]; split_ifs with hu hb hb
            · exact congrArg Subtype.val (e₁.symm_apply_apply ⟨u, hu⟩)
            · exact absurd (e₁ ⟨u, hu⟩).2 hb
            · exact absurd hb (Finset.mem_compl.mp (e₂ ⟨u, Finset.mem_compl.mpr hu⟩).2)
            · exact congrArg Subtype.val (e₂.symm_apply_apply ⟨u, Finset.mem_compl.mpr hu⟩)
          have hR : Function.RightInverse invF toF := fun v => by
            dsimp only [toF, invF]; split_ifs with hv hs hs
            · exact congrArg Subtype.val (e₁.apply_symm_apply ⟨v, hv⟩)
            · exact absurd (e₁.symm ⟨v, hv⟩).2 hs
            · exact absurd hs (Finset.mem_compl.mp (e₂.symm ⟨v, Finset.mem_compl.mpr hv⟩).2)
            · exact congrArg Subtype.val (e₂.apply_symm_apply ⟨v, Finset.mem_compl.mpr hv⟩)
          let π : Perm (Fin n) := ⟨toF, invF, hL, hR⟩
          have hπmem : π ∈ fib := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hEq π).mpr fun u => ?_⟩
            change u ∈ S ↔ toF u ∈ B
            dsimp only [toF]; split_ifs with hu
            · exact iff_of_true hu (e₁ ⟨u, hu⟩).2
            · exact iff_of_false hu (Finset.mem_compl.mp (e₂ ⟨u, Finset.mem_compl.mpr hu⟩).2)
          refine ⟨π, hπmem, Prod.ext (Equiv.ext fun x => ?_) (Equiv.ext fun x => ?_)⟩
          · exact Subtype.ext (by change toF x.1 = _; simp [toF, x.2])
          · exact Subtype.ext (by change toF x.1 = _; simp [toF, Finset.mem_compl.mp x.2]))
    have hSc : Sᶜ.card = n - b := by rw [Finset.card_compl, Fintype.card_fin, hScard]
    have hBc : Bᶜ.card = n - b := by rw [Finset.card_compl, Fintype.card_fin]
    have eSB : S ≃ B := Fintype.equivOfCardEq (by simp [hScard, b])
    have eScBc : ↥(Sᶜ) ≃ ↥(Bᶜ) :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hSc, hBc])
    rw [hbij, Fintype.card_prod, Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eSB.symm),
      Fintype.card_congr (Equiv.equivCongr (Equiv.refl _) eScBc.symm),
      Fintype.card_perm, Fintype.card_perm, Fintype.card_coe, Fintype.card_coe, hScard, hSc]
  -- Count `goodS`: `S ↦ (S ∩ A, S \ A)` bijects with `A.powersetCard (b - r) × Aᶜ.powersetCard r`
  -- when `r ≤ b`, and `goodS = ∅` when `b < r`.
  have hgoodS_card : goodS.card = a.choose (a - b + r) * (n - a).choose r := by
    by_cases hrb : r ≤ b
    · have hchoose_symm : a.choose (b - r) = a.choose (a - b + r) := by
        rw [← Nat.choose_symm (by omega : b - r ≤ a)]
        congr 1; omega
      rw [← hchoose_symm]
      have hAc : Aᶜ.card = n - a := by rw [Finset.card_compl, Fintype.card_fin]
      rw [← hAc, ← Finset.card_powersetCard (b - r) A, ← Finset.card_powersetCard r (Aᶜ),
        ← Finset.card_product]
      refine Finset.card_bij (fun S _ => (S ∩ A, S \ A)) ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSmem, hdiff⟩ := Finset.mem_filter.mp hS
        obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hSmem
        have hinter : (S ∩ A).card = b - r := by
          have := Finset.card_sdiff_add_card_inter S A; omega
        exact Finset.mem_product.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right, hinter⟩,
           Finset.mem_powersetCard.mpr ⟨fun x hx => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2,
             hdiff⟩⟩
      · intro S₁ _ S₂ _ heq
        have h1 : S₁ ∩ A = S₂ ∩ A := (Prod.mk.inj heq).1
        have h2 : S₁ \ A = S₂ \ A := (Prod.mk.inj heq).2
        rw [← Finset.sdiff_union_inter S₁ A, h1, h2, Finset.sdiff_union_inter]
      · rintro ⟨S₁, S₂⟩ hP
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hP
        obtain ⟨h1sub, h1c⟩ := Finset.mem_powersetCard.mp h1
        obtain ⟨h2sub, h2c⟩ := Finset.mem_powersetCard.mp h2
        have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun x hx1 hx2 =>
          Finset.mem_compl.mp (h2sub hx2) (h1sub hx1)
        have hinter : (S₁ ∪ S₂) ∩ A = S₁ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_union]
          exact ⟨fun ⟨hx, hxA⟩ =>
              hx.elim id fun hx2 => absurd hxA (Finset.mem_compl.mp (h2sub hx2)),
            fun hx1 => ⟨Or.inl hx1, h1sub hx1⟩⟩
        have hdiff : (S₁ ∪ S₂) \ A = S₂ := by
          ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
          exact ⟨fun ⟨hx, hxA⟩ => hx.elim (fun hx1 => absurd (h1sub hx1) hxA) id,
            fun hx2 => ⟨Or.inr hx2, Finset.mem_compl.mp (h2sub hx2)⟩⟩
        refine ⟨S₁ ∪ S₂, Finset.mem_filter.mpr
          ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
            rw [Finset.card_union_of_disjoint hdisj, h1c, h2c]; omega⟩, by rw [hdiff, h2c]⟩,
          Prod.ext hinter hdiff⟩
    · have hzero1 : goodS.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro S hS
        obtain ⟨hSmem, hdiff⟩ := Finset.mem_filter.mp hS
        have hScard := (Finset.mem_powersetCard.mp hSmem).2
        have := Finset.card_le_card (Finset.sdiff_subset (s := S) (t := A))
        omega
      have hzero2 : a.choose (a - b + r) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hzero1, hzero2, zero_mul]
  -- Combine fibers over `goodS` and multiply by `C(n, b)`.
  have htotal : (Finset.univ.filter fun π : Perm (Fin n) =>
      (B.filter fun v => π⁻¹ v ∉ A).card = r).card =
        goodS.card * (b.factorial * (n - b).factorial) := by
    have hpart : (Finset.univ.filter fun π : Perm (Fin n) =>
        (B.filter fun v => π⁻¹ v ∉ A).card = r) =
        goodS.biUnion fun S => Finset.univ.filter fun π : Perm (Fin n) => preB π = S := by
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, goodS,
        Finset.mem_powersetCard, Finset.subset_univ]
      constructor
      · intro h; exact ⟨preB π, ⟨hpreB_card π, by rw [hpreB_diff, h]⟩, rfl⟩
      · rintro ⟨S, ⟨_, hdiff⟩, rfl⟩; rwa [← hpreB_diff]
    rw [hpart, Finset.card_biUnion]
    · calc ∑ S ∈ goodS, (Finset.univ.filter fun π : Perm (Fin n) => preB π = S).card
          = ∑ _S ∈ goodS, (b.factorial * (n - b).factorial) :=
            Finset.sum_congr rfl fun S hS =>
              hfib_card S (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
        _ = goodS.card * (b.factorial * (n - b).factorial) := by rw [Finset.sum_const, smul_eq_mul]
    · intro S₁ _ S₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro π h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hbn : b ≤ n := (Finset.card_le_univ B).trans (by simp)
  have hch : n.choose b * (b.factorial * (n - b).factorial) = n.factorial := by
    rw [← Nat.choose_mul_factorial_mul_factorial hbn]; ring
  calc (Finset.univ.filter fun π : Perm (Fin n) => (B.filter fun v => π⁻¹ v ∉ A).card = r).card *
          n.choose b
      = goodS.card * (n.choose b * (b.factorial * (n - b).factorial)) := by rw [htotal]; ring
    _ = a.choose (a - b + r) * (n - a).choose r * n.factorial := by rw [hgoodS_card, hch]

/-- Exact boundary size identity in `tripleGraph t`: for `S = A ⊕ B` with `|A| ≥ |B|`,
`|(tripleGraph t ht).edgeBoundary S| = 3 * (|A| - |B|) + 2 * (r₁ + r₂ + r₃)`. -/
theorem tripleGraph_edgeBoundary_card {n : ℕ}
    (t : Perm (Fin n) × Perm (Fin n) × Perm (Fin n)) (ht : t ∈ disjointTripleFinset n)
    (S : Finset (Fin n ⊕ Fin n)) :
    let A := Finset.univ.filter fun u : Fin n => Sum.inl u ∈ S
    let B := Finset.univ.filter fun v : Fin n => Sum.inr v ∈ S
    B.card ≤ A.card →
    ((tripleGraph t ht).edgeBoundary S).card =
      3 * (A.card - B.card) +
      2 * ((B.filter fun v => t.1⁻¹ v ∉ A).card +
           (B.filter fun v => t.2.1⁻¹ v ∉ A).card +
           (B.filter fun v => t.2.2⁻¹ v ∉ A).card) := by
  intro A B hBA
  have hdisj := (Finset.mem_filter.mp ht).2
  -- Split `edgeBoundary S` into left-to-right and right-to-left edges.
  let E_LR := ((tripleGraph t ht).edgeBoundary S).filter fun p => p.1.isLeft
  let E_RL := ((tripleGraph t ht).edgeBoundary S).filter fun p => !p.1.isLeft
  have hsplit : ((tripleGraph t ht).edgeBoundary S).card = E_LR.card + E_RL.card := by
    have h1 := Finset.card_filter_add_card_filter_not
      (s := (tripleGraph t ht).edgeBoundary S) (p := fun p => p.1.isLeft = true)
    simpa [E_LR, E_RL] using h1.symm
  -- For any single permutation `π`, `|{u ∈ A : π u ∉ B}| = |A| - |B| + |{v ∈ B : π⁻¹ v ∉ A}|`.
  have hperm_bal : ∀ π : Perm (Fin n),
      (A.filter fun u => π u ∉ B).card =
        (A.card - B.card) + (B.filter fun v => π⁻¹ v ∉ A).card := fun π => by
    have h1 : (A.filter fun u => π u ∈ B).card = (B.filter fun v => π⁻¹ v ∈ A).card :=
      Finset.card_bij (fun u _ => π u)
        (fun u hu => Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hu).2, by
            have : π⁻¹ (π u) = u := π.symm_apply_apply u
            rw [this]; exact (Finset.mem_filter.mp hu).1⟩)
        (fun _ _ _ _ h => π.injective h)
        (fun v hv => ⟨π⁻¹ v, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hv).2, by
            have : π (π⁻¹ v) = v := π.apply_symm_apply v
            rw [this]; exact (Finset.mem_filter.mp hv).1⟩,
          π.apply_symm_apply v⟩)
    have hA := Finset.card_filter_add_card_filter_not (s := A) (p := fun u => π u ∈ B)
    have hB := Finset.card_filter_add_card_filter_not (s := B) (p := fun v => π⁻¹ v ∈ A)
    omega
  -- `E_LR` is the disjoint union of the 3 matching contributions from `A` to `Bᶜ`.
  have hELR : E_LR.card = (A.filter fun u => t.1 u ∉ B).card +
      (A.filter fun u => t.2.1 u ∉ B).card + (A.filter fun u => t.2.2 u ∉ B).card := by
    let F1 : Finset ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) :=
      (A.filter fun u => t.1 u ∉ B).image fun u => (Sum.inl u, Sum.inr (t.1 u))
    let F2 : Finset ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) :=
      (A.filter fun u => t.2.1 u ∉ B).image fun u => (Sum.inl u, Sum.inr (t.2.1 u))
    let F3 : Finset ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) :=
      (A.filter fun u => t.2.2 u ∉ B).image fun u => (Sum.inl u, Sum.inr (t.2.2 u))
    have hEq : E_LR = F1 ∪ F2 ∪ F3 := by
      ext ⟨x, y⟩
      simp only [E_LR, CubicBipartiteGraph.edgeBoundary, F1, F2, F3, A, B]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      simp only [tripleGraph, CubicBipartiteGraph.bipAdj]
      rcases x with u | v <;> rcases y with u' | v'
      · simp
      · simp only [Sum.isLeft_inl, decide_eq_true_eq, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
          and_true]
        constructor
        · rintro ⟨hu, hv, (h | h | h)⟩
          · exact Or.inl (Or.inl ⟨u, ⟨hu, fun hv' => hv (h ▸ hv')⟩, rfl, h⟩)
          · exact Or.inl (Or.inr ⟨u, ⟨hu, fun hv' => hv (h ▸ hv')⟩, rfl, h⟩)
          · exact Or.inr ⟨u, ⟨hu, fun hv' => hv (h ▸ hv')⟩, rfl, h⟩
        · rintro ((⟨_, ⟨hu, hv⟩, rfl, rfl⟩ | ⟨_, ⟨hu, hv⟩, rfl, rfl⟩) | ⟨_, ⟨hu, hv⟩, rfl, rfl⟩)
          · exact ⟨hu, hv, Or.inl rfl⟩
          · exact ⟨hu, hv, Or.inr (Or.inl rfl)⟩
          · exact ⟨hu, hv, Or.inr (Or.inr rfl)⟩
      · simp
      · simp
    have hd12 : Disjoint F1 F2 := Finset.disjoint_left.mpr fun p h1 h2 => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨u', _, heq⟩ := Finset.mem_image.mp h2
      have hu : u' = u := Sum.inl.inj (Prod.mk.inj heq).1
      subst hu; exact (hdisj u').1 (Sum.inr.inj (Prod.mk.inj heq).2).symm
    have hd13 : Disjoint F1 F3 := Finset.disjoint_left.mpr fun p h1 h2 => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨u', _, heq⟩ := Finset.mem_image.mp h2
      have hu : u' = u := Sum.inl.inj (Prod.mk.inj heq).1
      subst hu; exact (hdisj u').2.1 (Sum.inr.inj (Prod.mk.inj heq).2).symm
    have hd23 : Disjoint F2 F3 := Finset.disjoint_left.mpr fun p h1 h2 => by
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨u', _, heq⟩ := Finset.mem_image.mp h2
      have hu : u' = u := Sum.inl.inj (Prod.mk.inj heq).1
      subst hu; exact (hdisj u').2.2 (Sum.inr.inj (Prod.mk.inj heq).2).symm
    rw [hEq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12,
      Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Prod.mk.inj h).1),
      Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Prod.mk.inj h).1),
      Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Prod.mk.inj h).1)]
  -- `E_RL` is the disjoint union of the 3 matching contributions from `B` to `Aᶜ`.
  have hERL : E_RL.card = (B.filter fun v => t.1⁻¹ v ∉ A).card +
      (B.filter fun v => t.2.1⁻¹ v ∉ A).card + (B.filter fun v => t.2.2⁻¹ v ∉ A).card := by
    have happ : ∀ (σ : Perm (Fin n)) (x : Fin n), σ (σ⁻¹ x) = x := fun σ x => σ.apply_symm_apply x
    have hinv : ∀ (σ : Perm (Fin n)) (x : Fin n), σ⁻¹ (σ x) = x := fun σ x => σ.symm_apply_apply x
    let G1 : Finset ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) :=
      (B.filter fun v => t.1⁻¹ v ∉ A).image fun v => (Sum.inr v, Sum.inl (t.1⁻¹ v))
    let G2 : Finset ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) :=
      (B.filter fun v => t.2.1⁻¹ v ∉ A).image fun v => (Sum.inr v, Sum.inl (t.2.1⁻¹ v))
    let G3 : Finset ((Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)) :=
      (B.filter fun v => t.2.2⁻¹ v ∉ A).image fun v => (Sum.inr v, Sum.inl (t.2.2⁻¹ v))
    have hEq : E_RL = G1 ∪ G2 ∪ G3 := by
      ext ⟨x, y⟩
      simp only [E_RL, CubicBipartiteGraph.edgeBoundary, G1, G2, G3, A, B]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image]
      simp only [tripleGraph, CubicBipartiteGraph.bipAdj]
      rcases x with u | v <;> rcases y with u' | v'
      · simp
      · simp
      · simp only [Sum.isLeft_inr, Bool.not_false, decide_eq_true_eq, Prod.mk.injEq,
          Sum.inr.injEq, Sum.inl.injEq, and_true]
        constructor
        · rintro ⟨hv, hu, (h | h | h)⟩
          · exact Or.inl (Or.inl ⟨v, ⟨hv, by rw [← h, hinv]; exact hu⟩, rfl, by rw [← h, hinv]⟩)
          · exact Or.inl (Or.inr ⟨v, ⟨hv, by rw [← h, hinv]; exact hu⟩, rfl, by rw [← h, hinv]⟩)
          · exact Or.inr ⟨v, ⟨hv, by rw [← h, hinv]; exact hu⟩, rfl, by rw [← h, hinv]⟩
        · rintro ((⟨_, ⟨hv, hu⟩, rfl, rfl⟩ | ⟨_, ⟨hv, hu⟩, rfl, rfl⟩) | ⟨_, ⟨hv, hu⟩, rfl, rfl⟩)
          · exact ⟨hv, hu, Or.inl (happ _ _)⟩
          · exact ⟨hv, hu, Or.inr (Or.inl (happ _ _))⟩
          · exact ⟨hv, hu, Or.inr (Or.inr (happ _ _))⟩
      · simp
    have hd12 : Disjoint G1 G2 := Finset.disjoint_left.mpr fun p h1 h2 => by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨v', _, heq⟩ := Finset.mem_image.mp h2
      have hv : v' = v := Sum.inr.inj (Prod.mk.inj heq).1
      subst hv
      have hu : t.2.1⁻¹ v' = t.1⁻¹ v' := Sum.inl.inj (Prod.mk.inj heq).2
      exact (hdisj (t.1⁻¹ v')).1 (by rw [happ, ← hu, happ])
    have hd13 : Disjoint G1 G3 := Finset.disjoint_left.mpr fun p h1 h2 => by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨v', _, heq⟩ := Finset.mem_image.mp h2
      have hv : v' = v := Sum.inr.inj (Prod.mk.inj heq).1
      subst hv
      have hu : t.2.2⁻¹ v' = t.1⁻¹ v' := Sum.inl.inj (Prod.mk.inj heq).2
      exact (hdisj (t.1⁻¹ v')).2.1 (by rw [happ, ← hu, happ])
    have hd23 : Disjoint G2 G3 := Finset.disjoint_left.mpr fun p h1 h2 => by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨v', _, heq⟩ := Finset.mem_image.mp h2
      have hv : v' = v := Sum.inr.inj (Prod.mk.inj heq).1
      subst hv
      have hu : t.2.2⁻¹ v' = t.2.1⁻¹ v' := Sum.inl.inj (Prod.mk.inj heq).2
      exact (hdisj (t.2.1⁻¹ v')).2.2 (by rw [happ, ← hu, happ])
    rw [hEq, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
      Finset.card_union_of_disjoint hd12,
      Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Prod.mk.inj h).1),
      Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Prod.mk.inj h).1),
      Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Prod.mk.inj h).1)]
  rw [hsplit, hELR, hERL, hperm_bal t.1, hperm_bal t.2.1, hperm_bal t.2.2]
  omega

/-! ### Lemma 26: `𝔽₂`-Biadjacency Matrix, Nullspace First Moment, and Near-Full Rank -/

/-- The `𝔽₂`-biadjacency matrix `A_Γ : Matrix (Fin n) (Fin n) (ZMod 2)` of `Γ`. -/
@[expose] def f2Matrix {n : ℕ} (Γ : CubicBipartiteGraph n) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun u v => if Γ.adj u v then 1 else 0

/-- The `𝔽₂`-rank of the biadjacency matrix `A_Γ`. -/
@[expose] noncomputable def f2Rank {n : ℕ} (Γ : CubicBipartiteGraph n) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range (f2Matrix Γ).mulVecLin)

/-- The number of vectors in the `𝔽₂`-nullspace `ker(A_Γ)`. -/
@[expose] def f2KerCard {n : ℕ} (Γ : CubicBipartiteGraph n) : ℕ :=
  (Finset.univ.filter fun x : Fin n → ZMod 2 => (f2Matrix Γ).mulVec x = 0).card

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  match a with
  | ⟨0, _⟩ => left; rfl
  | ⟨1, _⟩ => right; rfl

private theorem zmod2_add_eq_zero_iff (a b : ZMod 2) : a + b = 0 ↔ (a = 1 ↔ b = 1) := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

private theorem zmod2_eq_of_eq_one_iff {a b : ZMod 2} (h : a = 1 ↔ b = 1) : a = b := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp_all

/-- Rank-nullity over `𝔽₂`: `|ker(A_Γ)| = 2^(n - f2Rank Γ)`. -/
theorem f2KerCard_eq_two_pow {n : ℕ} (Γ : CubicBipartiteGraph n) :
    f2KerCard Γ = 2 ^ (n - f2Rank Γ) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let K := LinearMap.ker (f2Matrix Γ).mulVecLin
  have hcard : f2KerCard Γ = Nat.card K := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2⟩)
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun x _ => ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, rfl⟩)
  have hrn := LinearMap.finrank_range_add_finrank_ker (f2Matrix Γ).mulVecLin
  rw [Module.finrank_pi (ZMod 2), Fintype.card_fin] at hrn
  have hker_dim : Module.finrank (ZMod 2) K = n - f2Rank Γ := by
    change Module.finrank (ZMod 2) (LinearMap.ker (f2Matrix Γ).mulVecLin) = n - f2Rank Γ
    unfold f2Rank; omega
  rw [hcard, Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_eq_fintype_card,
    ZMod.card, hker_dim]

/-- First moment of `|ker(A_Γ)|` over `disjointTripleFinset n`:
`∑ t ∈ disjointTripleFinset n, |ker(A_t)| ≤ (n + 1) * (n!)³`. -/
theorem sum_card_f2Ker_le (n : ℕ) :
    ∑ t ∈ disjointTripleFinset n,
      (if ht : t ∈ disjointTripleFinset n then f2KerCard (tripleGraph t ht) else 0) ≤
      (n + 1) * (n.factorial) ^ 3 := by
  classical
  -- Extend `A_t x = 0` to `x (π₁ u) + x (π₂ u) + x (π₃ u) = 0` on ALL triples `(Perm (Fin n))³`.
  let kerPred (t : Perm (Fin n) × Perm (Fin n) × Perm (Fin n)) (x : Fin n → ZMod 2) : Prop :=
    ∀ u : Fin n, x (t.1 u) + x (t.2.1 u) + x (t.2.2 u) = 0
  have hker_eq : ∀ t (ht : t ∈ disjointTripleFinset n) (x : Fin n → ZMod 2),
      (f2Matrix (tripleGraph t ht)).mulVec x = 0 ↔ kerPred t x := by
    intro t ht x
    have hdisj := (Finset.mem_filter.mp ht).2
    have hmul_row : ∀ u : Fin n,
        (f2Matrix (tripleGraph t ht)).mulVec x u = x (t.1 u) + x (t.2.1 u) + x (t.2.2 u) := by
      intro u
      have hS : (Finset.univ.filter fun v : Fin n => (tripleGraph t ht).adj u v = true) =
          {t.1 u, t.2.1 u, t.2.2 u} := by
        ext v
        simp only [tripleGraph, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
          Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.elim (fun e => Or.inl e.symm)
            (fun h' => h'.elim (fun e => Or.inr (Or.inl e.symm))
              (fun e => Or.inr (Or.inr e.symm))),
          fun h => h.elim (fun e => Or.inl e.symm)
            (fun h' => h'.elim (fun e => Or.inr (Or.inl e.symm))
              (fun e => Or.inr (Or.inr e.symm)))⟩
      simp only [Matrix.mulVec, dotProduct, f2Matrix, ite_mul, one_mul, zero_mul,
        ← Finset.sum_filter, hS]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
      · simp [(hdisj u).2.2]
      · simp [(hdisj u).1, (hdisj u).2.1]
    constructor
    · intro h u; rw [← hmul_row u, h]; rfl
    · intro h; ext u; rw [hmul_row u, h u]; rfl
  -- Bound by sum over all triples in `(Perm (Fin n))³` and swap summations.
  have hle_all : ∑ t ∈ disjointTripleFinset n,
      (if ht : t ∈ disjointTripleFinset n then f2KerCard (tripleGraph t ht) else 0) ≤
      ∑ x : Fin n → ZMod 2,
        (Finset.univ.filter fun t : Perm (Fin n) × Perm (Fin n) × Perm (Fin n) =>
          kerPred t x).card := by
    calc ∑ t ∈ disjointTripleFinset n,
            (if ht : t ∈ disjointTripleFinset n then f2KerCard (tripleGraph t ht) else 0)
        = ∑ t ∈ disjointTripleFinset n,
            (Finset.univ.filter fun x : Fin n → ZMod 2 => kerPred t x).card := by
          refine Finset.sum_congr rfl fun t ht => ?_
          simp only [ht, ↓reduceDIte]; unfold f2KerCard; congr 1; ext x; simp [hker_eq t ht x]
      _ ≤ ∑ t : Perm (Fin n) × Perm (Fin n) × Perm (Fin n),
            (Finset.univ.filter fun x : Fin n → ZMod 2 => kerPred t x).card :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = ∑ x : Fin n → ZMod 2,
            (Finset.univ.filter fun t : Perm (Fin n) × Perm (Fin n) × Perm (Fin n) =>
              kerPred t x).card := by
          simp_rw [Finset.card_filter]
          exact Finset.sum_comm
  refine hle_all.trans ?_
  -- Group `x : Fin n → ZMod 2` by its support weight `k = |{v | x v = 1}|`.
  let wt (x : Fin n → ZMod 2) : ℕ := (Finset.univ.filter fun v => x v = 1).card
  have hfix_x : ∀ x : Fin n → ZMod 2,
      (Finset.univ.filter fun t : Perm (Fin n) × Perm (Fin n) × Perm (Fin n) => kerPred t x).card *
        n.choose (wt x) ≤ (n.factorial) ^ 3 := by
    intro x
    set X1 := Finset.univ.filter fun v : Fin n => x v = 1
    -- For fixed `(π₁, π₂)`, `π₃` must map `T = {u | x (π₁ u) + x (π₂ u) = 1}` bijectively to `X1`.
    have hfib_π3 : ∀ π₁ π₂ : Perm (Fin n),
        (Finset.univ.filter fun π₃ : Perm (Fin n) => kerPred (π₁, π₂, π₃) x).card *
          n.choose (wt x) ≤ n.factorial := by
      intro π₁ π₂
      let T := Finset.univ.filter fun u : Fin n => x (π₁ u) + x (π₂ u) = 1
      have hpred : ∀ π₃ : Perm (Fin n),
          kerPred (π₁, π₂, π₃) x ↔ ∀ u, u ∈ T ↔ π₃ u ∈ X1 := fun π₃ => by
        constructor <;> intro h u
        · simp only [T, X1, Finset.mem_filter, Finset.mem_univ, true_and]
          exact (zmod2_add_eq_zero_iff _ _).mp (h u)
        · have hu := h u
          simp only [T, X1, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact (zmod2_add_eq_zero_iff _ _).mpr hu
      by_cases hTk : T.card = X1.card
      · have hsub : (Finset.univ.filter fun π₃ : Perm (Fin n) => kerPred (π₁, π₂, π₃) x) ⊆
            (Finset.univ.filter fun π₃ : Perm (Fin n) =>
              (X1.filter fun v => π₃⁻¹ v ∉ T).card = 0) := by
          intro π₃ hπ₃
          have hp := (hpred π₃).mp (Finset.mem_filter.mp hπ₃).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_eq_zero.mpr ?_⟩
          rw [Finset.eq_empty_iff_forall_notMem]
          intro v hv
          obtain ⟨hvX, hvT⟩ := Finset.mem_filter.mp hv
          exact hvT ((hp (π₃⁻¹ v)).mpr (by simpa using hvX))
        have hcount := card_perm_miss_mul_choose T X1 (le_of_eq hTk.symm) 0
        rw [hTk, Nat.sub_self, zero_add, Nat.choose_zero_right, Nat.choose_zero_right,
          one_mul, one_mul] at hcount
        exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsub)).trans (le_of_eq hcount)
      · have hemp :
            (Finset.univ.filter fun π₃ : Perm (Fin n) => kerPred (π₁, π₂, π₃) x).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro π₃ hπ₃
          have hp := (hpred π₃).mp (Finset.mem_filter.mp hπ₃).2
          have hcard : T.card = X1.card := Finset.card_bij (fun u _ => π₃ u)
            (fun u hu => (hp u).mp hu) (fun _ _ _ _ h => π₃.injective h)
            (fun v hv => ⟨π₃⁻¹ v, (hp _).mpr (by simpa using hv), π₃.apply_symm_apply v⟩)
          exact hTk hcard
        rw [hemp, zero_mul]; exact Nat.zero_le _
    have hsplit : (Finset.univ.filter fun t : Perm (Fin n) × Perm (Fin n) × Perm (Fin n) =>
        kerPred t x).card =
        ∑ p : Perm (Fin n) × Perm (Fin n),
          (Finset.univ.filter fun π₃ : Perm (Fin n) => kerPred (p.1, p.2, π₃) x).card := by
      have hbi : (Finset.univ.filter fun t : Perm (Fin n) × Perm (Fin n) × Perm (Fin n) =>
          kerPred t x) =
          (Finset.univ : Finset (Perm (Fin n) × Perm (Fin n))).biUnion fun p =>
            (Finset.univ.filter fun π₃ : Perm (Fin n) => kerPred (p.1, p.2, π₃) x).image
              fun π₃ => (p.1, p.2, π₃) := by
        ext ⟨a, b, c⟩; simp
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun p _ => Finset.card_image_of_injective _ fun _ _ h =>
          (Prod.mk.inj (Prod.mk.inj h).2).2
      · intro p₁ _ p₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
        intro t h1 h2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp h2
        exact hne (Prod.ext (Prod.mk.inj hEq).1 (Prod.mk.inj (Prod.mk.inj hEq).2).1).symm
    rw [hsplit, Finset.sum_mul]
    calc ∑ p : Perm (Fin n) × Perm (Fin n),
            (Finset.univ.filter fun π₃ : Perm (Fin n) => kerPred (p.1, p.2, π₃) x).card *
              n.choose (wt x)
        ≤ ∑ _p : Perm (Fin n) × Perm (Fin n), n.factorial :=
          Finset.sum_le_sum fun p _ => hfib_π3 p.1 p.2
      _ = (n.factorial) ^ 3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
            Fintype.card_fin, smul_eq_mul]; ring
  -- Sum over `k = 0 .. n`.
  have hgroup_k : ∑ x : Fin n → ZMod 2,
      (Finset.univ.filter fun t : Perm (Fin n) × Perm (Fin n) × Perm (Fin n) => kerPred t x).card =
      ∑ k ∈ Finset.range (n + 1), ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => wt x = k),
        (Finset.univ.filter fun t : Perm (Fin n) × Perm (Fin n) × Perm (Fin n) =>
          kerPred t x).card := by
    rw [← Finset.sum_biUnion]
    · congr 1; ext x; simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_range,
        Finset.mem_filter, true_and, true_iff]
      exact ⟨wt x, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp)), rfl⟩
    · intro k₁ _ k₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro x h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [hgroup_k]
  calc ∑ k ∈ Finset.range (n + 1),
          ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => wt x = k),
            (Finset.univ.filter fun t : Perm (Fin n) × Perm (Fin n) × Perm (Fin n) =>
              kerPred t x).card
      ≤ ∑ _k ∈ Finset.range (n + 1), (n.factorial) ^ 3 := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hch_pos : 0 < n.choose k := Nat.choose_pos hkn
        have hcnt_k :
            (Finset.univ.filter fun x : Fin n → ZMod 2 => wt x = k).card = n.choose k := by
          rw [show n.choose k = ((Finset.univ : Finset (Fin n)).powersetCard k).card by
            rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]]
          refine Finset.card_bij (fun x _ => Finset.univ.filter fun v => x v = 1) ?_ ?_ ?_
          · intro x hx
            exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hx).2⟩
          · intro x₁ _ x₂ _ heq
            ext v
            have hv := Finset.ext_iff.mp heq v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
            exact zmod2_eq_of_eq_one_iff hv
          · intro S hS
            refine ⟨fun v => if v ∈ S then 1 else 0,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · have hEq :
                  (Finset.univ.filter fun v : Fin n => (if v ∈ S then (1 : ZMod 2) else 0) = 1) =
                    S := by
                ext v; by_cases hv : v ∈ S <;> simp [hv]
              dsimp only [wt]; rw [hEq]; exact (Finset.mem_powersetCard.mp hS).2
            · ext v; by_cases hv : v ∈ S <;> simp [hv]
        refine Nat.le_of_mul_le_mul_right ?_ hch_pos
        rw [Finset.sum_mul]
        calc ∑ x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => wt x = k),
                (Finset.univ.filter fun t : Perm (Fin n) × Perm (Fin n) × Perm (Fin n) =>
                  kerPred t x).card * n.choose k
            ≤ ∑ _x ∈ Finset.univ.filter (fun x : Fin n → ZMod 2 => wt x = k),
                (n.factorial) ^ 3 :=
              Finset.sum_le_sum fun x hx => by
                rw [← (Finset.mem_filter.mp hx).2]; exact hfix_x x
          _ = (n.factorial) ^ 3 * n.choose k := by
              rw [Finset.sum_const, hcnt_k, smul_eq_mul, mul_comm]
    _ = (n + 1) * (n.factorial) ^ 3 := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Explicit Markov form of Lemma 26: for all `n ≥ 4`, at least half of all triples in
`disjointTripleFinset n` have `f2Rank ≥ n - (3 * Nat.log 2 n + 7)`. -/
theorem card_highRank_triples_ge_half {n : ℕ} (hn : 4 ≤ n) :
    ((disjointTripleFinset n).card : ℝ) / 2 ≤
      (((disjointTripleFinset n).filter fun t =>
        ∃ h : t ∈ disjointTripleFinset n,
          n - (3 * Nat.log 2 n + 7) ≤ f2Rank (tripleGraph t h)).card : ℝ) := by
  classical
  let Good := (disjointTripleFinset n).filter fun t =>
    ∃ h : t ∈ disjointTripleFinset n, n - (3 * Nat.log 2 n + 7) ≤ f2Rank (tripleGraph t h)
  let Bad := (disjointTripleFinset n).filter fun t =>
    ∃ h : t ∈ disjointTripleFinset n, f2Rank (tripleGraph t h) < n - (3 * Nat.log 2 n + 7)
  have hpart : Good.card + Bad.card = (disjointTripleFinset n).card := by
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]; intro t h1 h2
      have a := (Finset.mem_filter.mp h1).2.choose_spec
      have b := (Finset.mem_filter.mp h2).2.choose_spec
      omega
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext t; simp only [Good, Bad, Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => h.elim (fun x => x.1) (fun x => x.1), fun ht =>
      (le_or_gt (n - (3 * Nat.log 2 n + 7)) (f2Rank (tripleGraph t ht))).imp
        (fun h => ⟨ht, ht, h⟩) (fun h => ⟨ht, ht, h⟩)⟩
  -- For `t ∈ Bad`, `|ker(A_t)| = 2^(n - rk) ≥ 2^(3 log₂ n + 8) > 12 * n * (n - 1) * (n + 1)`.
  have hbad_ker : ∀ t ∈ Bad,
      12 * n * (n - 1) * (n + 1) <
        (if ht : t ∈ disjointTripleFinset n then f2KerCard (tripleGraph t ht) else 0) := by
    intro t ht
    obtain ⟨htd, htd', hrk⟩ := Finset.mem_filter.mp ht
    simp only [htd, ↓reduceDIte]
    rw [f2KerCard_eq_two_pow]
    have hpow_ge : 3 * Nat.log 2 n + 8 ≤ n - f2Rank (tripleGraph t htd') := by omega
    have hn_lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    have h1 : 12 * n * (n - 1) * (n + 1) < 16 * n ^ 3 := by
      have : (n - 1) * (n + 1) ≤ n ^ 2 := by
        have h1 : n - 1 + 1 = n := by omega
        nlinarith
      nlinarith
    have h2 : 16 * n ^ 3 < 2 ^ (3 * Nat.log 2 n + 8) := by
      have h3 : n ^ 3 < (2 ^ (Nat.log 2 n + 1)) ^ 3 := Nat.pow_lt_pow_left hn_lt (by norm_num)
      calc 16 * n ^ 3 < 16 * (2 ^ (Nat.log 2 n + 1)) ^ 3 :=
            Nat.mul_lt_mul_of_pos_left h3 (by norm_num)
        _ = 2 ^ 4 * 2 ^ (3 * (Nat.log 2 n + 1)) := by
            rw [← pow_mul, mul_comm (Nat.log 2 n + 1)]; norm_num
        _ = 2 ^ (3 * Nat.log 2 n + 7) := by rw [← pow_add]; congr 1; omega
        _ ≤ 2 ^ (3 * Nat.log 2 n + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact (h1.trans h2).trans_le (Nat.pow_le_pow_right (by norm_num) hpow_ge)
  -- Markov's inequality: `Bad.card * (12 n (n - 1) (n + 1)) ≤ ∑ ker ≤ (n + 1) * (n!)³`.
  have hmarkov : Bad.card * (12 * n * (n - 1) * (n + 1)) ≤
      (disjointTripleFinset n).card * (6 * n * (n - 1) * (n + 1)) := by
    have h1 : Bad.card * (12 * n * (n - 1) * (n + 1)) ≤
        ∑ t ∈ Bad,
          (if ht : t ∈ disjointTripleFinset n then f2KerCard (tripleGraph t ht) else 0) := by
      calc Bad.card * (12 * n * (n - 1) * (n + 1))
          = ∑ _t ∈ Bad, (12 * n * (n - 1) * (n + 1)) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ t ∈ Bad,
              (if ht : t ∈ disjointTripleFinset n then f2KerCard (tripleGraph t ht) else 0) :=
            Finset.sum_le_sum fun t ht => le_of_lt (hbad_ker t ht)
    have h2 :
        ∑ t ∈ Bad, (if ht : t ∈ disjointTripleFinset n then f2KerCard (tripleGraph t ht) else 0) ≤
        ∑ t ∈ disjointTripleFinset n,
          (if ht : t ∈ disjointTripleFinset n then f2KerCard (tripleGraph t ht) else 0) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h3 := sum_card_f2Ker_le n
    have h4 := card_disjointTripleFinset_ge hn
    calc Bad.card * (12 * n * (n - 1) * (n + 1))
        ≤ (n + 1) * (n.factorial) ^ 3 := h1.trans (h2.trans h3)
      _ ≤ (n + 1) * ((disjointTripleFinset n).card * (6 * n * (n - 1))) :=
          Nat.mul_le_mul_left _ h4
      _ = (disjointTripleFinset n).card * (6 * n * (n - 1) * (n + 1)) := by ring
  have hfac_pos : 0 < 6 * n * (n - 1) * (n + 1) := by
    have : 1 ≤ n - 1 := by omega
    positivity
  have hBad_le : 2 * Bad.card ≤ (disjointTripleFinset n).card := by
    refine Nat.le_of_mul_le_mul_right ?_ hfac_pos
    calc 2 * Bad.card * (6 * n * (n - 1) * (n + 1))
        = Bad.card * (12 * n * (n - 1) * (n + 1)) := by ring
      _ ≤ (disjointTripleFinset n).card * (6 * n * (n - 1) * (n + 1)) := hmarkov
  have hGood_ge : (disjointTripleFinset n).card ≤ 2 * Good.card := by omega
  have hGood_r : ((disjointTripleFinset n).card : ℝ) ≤ 2 * (Good.card : ℝ) := by
    exact_mod_cast hGood_ge
  linarith

/-- **Lemma 26**: There exists a constant `ε > 0` such that for all sufficiently large `n`,
`Pr[rk_{𝔽₂}(A_𝒢) ≥ n - ε log n] ≥ 1 / 2` in the disjoint-3-matching model `𝒢`. -/
theorem random_triple_rank_prob_ge_half :
    ∃ ε : ℝ, 0 < ε ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (1 / 2 : ℝ) ≤
        (((disjointTripleFinset n).filter fun t =>
          ∃ h : t ∈ disjointTripleFinset n,
            (n : ℝ) - ε * Real.log (n : ℝ) ≤ (f2Rank (tripleGraph t h) : ℝ)).card : ℝ) /
        ((disjointTripleFinset n).card : ℝ) := by
  classical
  refine ⟨13, by norm_num, 4, fun n hn => ?_⟩
  have hpos : (0 : ℝ) < ((disjointTripleFinset n).card : ℝ) := by
    exact_mod_cast card_disjointTripleFinset_pos hn
  rw [le_div_iff₀ hpos]
  have hhalf := card_highRank_triples_ge_half hn
  have hsub :
      ((disjointTripleFinset n).filter fun t =>
        ∃ h : t ∈ disjointTripleFinset n,
          n - (3 * Nat.log 2 n + 7) ≤ f2Rank (tripleGraph t h)) ⊆
      ((disjointTripleFinset n).filter fun t =>
        ∃ h : t ∈ disjointTripleFinset n,
          (n : ℝ) - 13 * Real.log (n : ℝ) ≤ (f2Rank (tripleGraph t h) : ℝ)) := by
    intro t ht
    obtain ⟨htd, htd', hrk⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨htd, htd', ?_⟩
    have hlog2 : ((Nat.log 2 n : ℕ) : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h1 : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have h2 := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at h2
    have hlog2_ge : (1 / 2 : ℝ) < Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hlogn_ge : (1 : ℝ) < Real.log (n : ℝ) := by
      have h1 : Real.exp 1 < (n : ℝ) := by
        have := Real.exp_one_lt_d9
        have hn_r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have h2 := Real.log_lt_log (by positivity) h1
      rwa [Real.log_exp] at h2
    have hbound : ((3 * Nat.log 2 n + 7 : ℕ) : ℝ) ≤ 13 * Real.log (n : ℝ) := by
      push_cast
      have hln : (Nat.log 2 n : ℝ) ≤ 2 * Real.log (n : ℝ) := by nlinarith
      linarith
    have hrk_r :
        (n : ℝ) - ((3 * Nat.log 2 n + 7 : ℕ) : ℝ) ≤ (f2Rank (tripleGraph t htd') : ℝ) := by
      by_cases hle : 3 * Nat.log 2 n + 7 ≤ n
      · have hcast :
            ((n - (3 * Nat.log 2 n + 7) : ℕ) : ℝ) ≤ (f2Rank (tripleGraph t htd') : ℝ) := by
          exact_mod_cast hrk
        rwa [Nat.cast_sub hle] at hcast
      · have : (n : ℝ) ≤ ((3 * Nat.log 2 n + 7 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : n ≤ 3 * Nat.log 2 n + 7)
        have h0 : (0 : ℝ) ≤ (f2Rank (tripleGraph t htd') : ℝ) := Nat.cast_nonneg _
        linarith
    linarith
  have hcard_le :
      (((disjointTripleFinset n).filter fun t =>
        ∃ h : t ∈ disjointTripleFinset n,
          n - (3 * Nat.log 2 n + 7) ≤ f2Rank (tripleGraph t h)).card : ℝ) ≤
      (((disjointTripleFinset n).filter fun t =>
        ∃ h : t ∈ disjointTripleFinset n,
          (n : ℝ) - 13 * Real.log (n : ℝ) ≤ (f2Rank (tripleGraph t h) : ℝ)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

/-! ### Public API Lemmas for `ExpanderModel` -/

@[simp] theorem CubicBipartiteGraph.bipAdj_inl_inr {n : ℕ} (Γ : CubicBipartiteGraph n)
    (u v : Fin n) : Γ.bipAdj (Sum.inl u) (Sum.inr v) = Γ.adj u v := rfl

@[simp] theorem CubicBipartiteGraph.bipAdj_inr_inl {n : ℕ} (Γ : CubicBipartiteGraph n)
    (v u : Fin n) : Γ.bipAdj (Sum.inr v) (Sum.inl u) = Γ.adj u v := rfl

@[simp] theorem CubicBipartiteGraph.bipAdj_inl_inl {n : ℕ} (Γ : CubicBipartiteGraph n)
    (u u' : Fin n) : Γ.bipAdj (Sum.inl u) (Sum.inl u') = false := rfl

@[simp] theorem CubicBipartiteGraph.bipAdj_inr_inr {n : ℕ} (Γ : CubicBipartiteGraph n)
    (v v' : Fin n) : Γ.bipAdj (Sum.inr v) (Sum.inr v') = false := rfl

theorem CubicBipartiteGraph.mem_edgeBoundary {n : ℕ} (Γ : CubicBipartiteGraph n)
    {S : Finset (Fin n ⊕ Fin n)} {p : (Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)} :
    p ∈ Γ.edgeBoundary S ↔ p.1 ∈ S ∧ p.2 ∉ S ∧ Γ.bipAdj p.1 p.2 = true := by
  simp [CubicBipartiteGraph.edgeBoundary]

theorem isAlphaExpander_iff {n : ℕ} {Γ : CubicBipartiteGraph n} {α : ℝ} :
    IsAlphaExpander Γ α ↔
      ∀ S : Finset (Fin n ⊕ Fin n), S.card ≤ n → α * (S.card : ℝ) ≤ ((Γ.edgeBoundary S).card : ℝ) :=
  Iff.rfl

theorem isBalancedSeparator_iff {n : ℕ} (Γ : CubicBipartiteGraph n)
    (S : Finset (Fin n ⊕ Fin n))
    [∀ x, DecidablePred fun y => Γ.ReachableIn Sᶜ x y] :
    IsBalancedSeparator Γ S ↔
      ∀ x ∈ Sᶜ, (Sᶜ.filter fun y => Γ.ReachableIn Sᶜ x y).card ≤ n := by
  constructor <;> intro h x hx <;> convert h x hx

theorem tripleGraph_adj {n : ℕ} (t : Perm (Fin n) × Perm (Fin n) × Perm (Fin n))
    (ht : t ∈ disjointTripleFinset n) (u v : Fin n) :
    (tripleGraph t ht).adj u v = decide (t.1 u = v ∨ t.2.1 u = v ∨ t.2.2 u = v) := rfl

theorem f2Matrix_apply {n : ℕ} (Γ : CubicBipartiteGraph n) (u v : Fin n) :
    f2Matrix Γ u v = if Γ.adj u v then 1 else 0 := rfl

theorem f2Rank_def {n : ℕ} (Γ : CubicBipartiteGraph n) :
    f2Rank Γ = Module.finrank (ZMod 2) (LinearMap.range (f2Matrix Γ).mulVecLin) := rfl

end

end Papers.lipics_itcs_2022_52
