module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sylvain Guillemot, "Alternative
   polynomial-time algorithm for Bipartite Matching", arXiv:2211.00711,
   https://arxiv.org/abs/2211.00711. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2211_00711.BalancedHypergraph

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The Berge–Las Vergnas Characterization of Balanced Hypergraphs (Theorem 3)

This module proves Theorem 3 (`\label{thm3}`, `main.tex:256-257`) of Sylvain Guillemot,
*"Alternative polynomial-time algorithm for Bipartite Matching"* (`arXiv:2211.00711`)
unconditionally under standard Lean axioms, combining:

1. **Strong `k`-coloring** of balanced hypergraphs (`exists_strongColoring_of_isBalanced`),
   deduced from Berge's Bicoloring Theorem (`exists_bicoloring_on`).
2. **Vertex-duplication invariance** of balanced hypergraphs (`isBalanced_dupVertsGraph`).
3. **Rational linear-programming strong duality** via
   `Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg` from
   `CslibFrontier.Foundations.LinearAlgebra.Matrix.LinearProgramming`.

## Main results

* `Papers.«arxiv-2211.00711».exists_strongColoring_of_isBalanced`: every finite balanced
  hypergraph admits a strong `k`-coloring (`k ≥ 1`).
* `Papers.«arxiv-2211.00711».matchingNum_eq_transversalNum_of_isBalanced`: every finite balanced
  hypergraph with nonempty hyperedges satisfies `ν(H) = τ(H)`.
* `Papers.«arxiv-2211.00711».thm3` (`\label{thm3}`, `main.tex:256-257`): a finite hypergraph `H`
  is balanced iff every partial subhypergraph `H'` (with nonempty induced hyperedges) satisfies
  `ν(H') = τ(H')`.
-/

public section

namespace Papers.arxiv_2211_00711

section StrongColoring

variable {W : Type*}

/-- **Berge's Strong `k`-Coloring Theorem**: for any `k ≥ 1`, every finite balanced hypergraph
admits a `k`-coloring `c : W → Fin k` such that every hyperedge `e ∈ E` receives at least
`min |N_H(e)| k` distinct colors. -/
theorem exists_strongColoring_of_isBalanced [Finite W] {H : SimpleGraph W} {V E : Set W}
    (hH : H.IsBipartiteWith V E) (hBal : IsBalanced H) {k : ℕ} (hk : 1 ≤ k) :
    ∃ c : W → Fin k, ∀ e ∈ E, min (H.neighborSet e).ncard k ≤ (c '' H.neighborSet e).ncard := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  have _ : Nonempty (W → Fin k) := ⟨fun _ ↦ ⟨0, hk⟩⟩
  let Efin : Finset W := E.toFinset
  let score : (W → Fin k) → ℕ := fun c ↦ ∑ e ∈ Efin, (c '' H.neighborSet e).ncard
  obtain ⟨c, _, hc_max⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
  refine ⟨c, fun e₀ he₀ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  have hlt_k : (c '' H.neighborSet e₀).ncard < k := lt_of_lt_of_le hlt (min_le_right _ _)
  have hlt_deg : (c '' H.neighborSet e₀).ncard < (H.neighborSet e₀).ncard :=
    lt_of_lt_of_le hlt (min_le_left _ _)
  -- Missing color `β ∉ c '' N_H(e₀)`.
  have hex_β : ∃ β : Fin k, β ∉ c '' H.neighborSet e₀ := by
    by_contra hall
    push Not at hall
    have huniv : c '' H.neighborSet e₀ = Set.univ := Set.eq_univ_iff_forall.mpr hall
    rw [huniv, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hlt_k
    omega
  obtain ⟨β, hβ_not⟩ := hex_β
  -- Repeated color `α = c u₁ = c u₂` on distinct `u₁, u₂ ∈ N_H(e₀)`.
  have hex_rep : ∃ u₁ ∈ H.neighborSet e₀, ∃ u₂ ∈ H.neighborSet e₀, c u₁ = c u₂ ∧ u₁ ≠ u₂ := by
    by_contra hinj
    push Not at hinj
    have hInjOn : Set.InjOn c (H.neighborSet e₀) := hinj
    rw [hInjOn.ncard_image] at hlt_deg
    exact lt_irrefl _ hlt_deg
  obtain ⟨u₁, hu₁, u₂, hu₂, hcu, hu_ne⟩ := hex_rep
  set α := c u₁
  have hαβ : α ≠ β := fun h ↦ hβ_not ⟨u₁, hu₁, h⟩
  let S : Set W := {v ∈ V | c v = α ∨ c v = β}
  obtain ⟨b, hb⟩ := exists_bicoloring_on hH hBal S.ncard S (fun _ h ↦ h.1) rfl
  let c' : W → Fin k := fun v ↦ if v ∈ S then (if b v then α else β) else c v
  -- Helper: split image into outside `{α, β}` and inside `{α, β}`.
  have hout : ∀ e ∈ E, (c '' H.neighborSet e) \ {α, β} = (c' '' H.neighborSet e) \ {α, β} := by
    intro e heE
    ext γ
    simp only [Set.mem_sdiff, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨v, hvN, rfl⟩, hnot⟩
      have hvS : v ∉ S := fun h ↦ hnot h.2
      exact ⟨⟨v, hvN, by simp [c', hvS]⟩, hnot⟩
    · rintro ⟨⟨v, hvN, rfl⟩, hnot⟩
      have hvS : v ∉ S := by
        intro h; apply hnot
        simp only [c', h, ↓reduceIte]
        split_ifs <;> simp
      refine ⟨⟨v, hvN, ?_⟩, hnot⟩
      simp [c', hvS]
  have hdecomp : ∀ (f : W → Fin k) (e : W),
      (f '' H.neighborSet e).ncard =
        ((f '' H.neighborSet e) \ {α, β}).ncard + ((f '' H.neighborSet e) ∩ {α, β}).ncard := by
    intro f e
    have hunion : (f '' H.neighborSet e) \ {α, β} ∪ (f '' H.neighborSet e) ∩ {α, β} =
        f '' H.neighborSet e := Set.sdiff_union_inter _ _
    have hdisj : Disjoint ((f '' H.neighborSet e) \ {α, β}) ((f '' H.neighborSet e) ∩ {α, β}) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2 h2.2
    rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion]
  have hle_edge : ∀ e ∈ E, (c '' H.neighborSet e).ncard ≤ (c' '' H.neighborSet e).ncard := by
    intro e heE
    rw [hdecomp c e, hdecomp c' e, hout e heE]
    refine Nat.add_le_add_left ?_ _
    by_cases h0 : (H.neighborSet e ∩ S).ncard = 0
    · have hempty : H.neighborSet e ∩ S = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp h0
      have hleft : (c '' H.neighborSet e) ∩ {α, β} = ∅ := by
        ext γ; simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨v, hvN, rfl⟩, hγ⟩
        have hvS : v ∈ S := ⟨hH.symm.mem_of_mem_adj heE hvN, hγ⟩
        exact Set.eq_empty_iff_forall_notMem.mp hempty v ⟨hvN, hvS⟩
      rw [hleft, Set.ncard_empty]; exact Nat.zero_le _
    · by_cases h1 : (H.neighborSet e ∩ S).ncard = 1
      · obtain ⟨v, hvEq⟩ := Set.ncard_eq_one.mp h1
        have hvN : v ∈ H.neighborSet e := (hvEq.symm ▸ Set.mem_singleton v).1
        have hvS : v ∈ S := (hvEq.symm ▸ Set.mem_singleton v).2
        have hsub1 : (c '' H.neighborSet e) ∩ {α, β} ⊆ {c v} := by
          rintro γ ⟨⟨w, hwN, rfl⟩, hγ⟩
          have hwS : w ∈ S := ⟨hH.symm.mem_of_mem_adj heE hwN, hγ⟩
          have hw_eq : w = v := by
            have : w ∈ H.neighborSet e ∩ S := ⟨hwN, hwS⟩
            rwa [hvEq, Set.mem_singleton_iff] at this
          rw [hw_eq]; rfl
        have hmem2 : c' v ∈ (c' '' H.neighborSet e) ∩ {α, β} := by
          refine ⟨⟨v, hvN, rfl⟩, ?_⟩
          simp only [c', hvS, ↓reduceIte]; split_ifs <;> simp
        have hle1 : ((c '' H.neighborSet e) ∩ {α, β}).ncard ≤ 1 := by
          calc ((c '' H.neighborSet e) ∩ {α, β}).ncard
              ≤ ({c v} : Set (Fin k)).ncard := Set.ncard_le_ncard hsub1 (Set.toFinite _)
            _ = 1 := Set.ncard_singleton _
        have hge1 : 1 ≤ ((c' '' H.neighborSet e) ∩ {α, β}).ncard :=
          Nat.succ_le_of_lt ((Set.ncard_pos (Set.toFinite _)).mpr ⟨c' v, hmem2⟩)
        omega
      · have hge2 : 2 ≤ (H.neighborSet e ∩ S).ncard := by omega
        obtain ⟨⟨v₁, hv₁S, hv₁N, hv₁T⟩, ⟨v₂, hv₂S, hv₂N, hv₂F⟩⟩ := hb e heE hge2
        have heq2 : (c' '' H.neighborSet e) ∩ {α, β} = {α, β} := by
          ext γ; constructor
          · exact fun h ↦ h.2
          · rintro (rfl | rfl)
            · exact ⟨⟨v₁, hv₁N, by simp [c', hv₁S, hv₁T]⟩, Set.mem_insert _ _⟩
            · exact ⟨⟨v₂, hv₂N, by simp [c', hv₂S, hv₂F]⟩, Set.mem_insert_of_mem _ rfl⟩
        rw [heq2]
        exact Set.ncard_le_ncard Set.inter_subset_right (Set.toFinite _)
  have hlt_e₀ : (c '' H.neighborSet e₀).ncard < (c' '' H.neighborSet e₀).ncard := by
    rw [hdecomp c e₀, hdecomp c' e₀, hout e₀ he₀]
    refine Nat.add_lt_add_left ?_ _
    have hu₁S : u₁ ∈ S := ⟨hH.symm.mem_of_mem_adj he₀ hu₁, Or.inl rfl⟩
    have hu₂S : u₂ ∈ S := ⟨hH.symm.mem_of_mem_adj he₀ hu₂, Or.inl hcu.symm⟩
    have hge2 : 2 ≤ (H.neighborSet e₀ ∩ S).ncard := by
      have hsub : ({u₁, u₂} : Set W) ⊆ H.neighborSet e₀ ∩ S := by
        rintro x (rfl | rfl)
        · exact ⟨hu₁, hu₁S⟩
        · exact ⟨hu₂, hu₂S⟩
      calc 2 = ({u₁, u₂} : Set W).ncard := (Set.ncard_pair hu_ne).symm
        _ ≤ (H.neighborSet e₀ ∩ S).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    obtain ⟨⟨v₁, hv₁S, hv₁N, hv₁T⟩, ⟨v₂, hv₂S, hv₂N, hv₂F⟩⟩ := hb e₀ he₀ hge2
    have heq2 : (c' '' H.neighborSet e₀) ∩ {α, β} = {α, β} := by
      ext γ; constructor
      · exact fun h ↦ h.2
      · rintro (rfl | rfl)
        · exact ⟨⟨v₁, hv₁N, by simp [c', hv₁S, hv₁T]⟩, Set.mem_insert _ _⟩
        · exact ⟨⟨v₂, hv₂N, by simp [c', hv₂S, hv₂F]⟩, Set.mem_insert_of_mem _ rfl⟩
    have hsub1 : (c '' H.neighborSet e₀) ∩ {α, β} ⊆ {α} := by
      rintro γ ⟨hγ, rfl | rfl⟩
      · rfl
      · exact False.elim (hβ_not hγ)
    rw [heq2, Set.ncard_pair hαβ]
    calc ((c '' H.neighborSet e₀) ∩ {α, β}).ncard
        ≤ ({α} : Set (Fin k)).ncard := Set.ncard_le_ncard hsub1 (Set.toFinite _)
      _ = 1 := Set.ncard_singleton _
      _ < 2 := by omega
  have hscore_lt : score c < score c' :=
    Finset.sum_lt_sum (fun e he ↦ hle_edge e (Set.mem_toFinset.mp he))
      ⟨e₀, Set.mem_toFinset.mpr he₀, hlt_e₀⟩
  exact not_lt_of_ge (hc_max c' (Finset.mem_univ c')) hscore_lt

end StrongColoring

section VertexDuplicationAndLP

open Matrix

variable {W : Type*}

/-- Vertex type of the hypergraph obtained by duplicating each hypervertex `v ∈ V` into `m v`
twin copies while keeping `E` intact. -/
private abbrev DupNode (V E : Set W) (m : W → ℕ) :=
  (Σ v : V, Fin (m v.1)) ⊕ E

private def dupProj {V E : Set W} {m : W → ℕ} : DupNode V E m → W
  | .inl ⟨v, _⟩ => v.1
  | .inr e => e.1

private def dupVertsGraph (H : SimpleGraph W) (V E : Set W) (m : W → ℕ) :
    SimpleGraph (DupNode V E m) where
  Adj x y :=
    match x, y with
    | .inl ⟨v, _⟩, .inr e => H.Adj v.1 e.1
    | .inr e, .inl ⟨v, _⟩ => H.Adj e.1 v.1
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> first | exact h | exact h.symm⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

private theorem dupVertsGraph_isBipartiteWith (H : SimpleGraph W) (V E : Set W) (m : W → ℕ) :
    (dupVertsGraph H V E m).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, rfl⟩ ⟨_, h⟩; cases h
  mem_of_adj x y h := by
    cases x <;> cases y
    · exact False.elim h
    · left; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · right; exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩
    · exact False.elim h

private theorem dupVertsGraph_adj_iff {H : SimpleGraph W} {V E : Set W}
    (hH : H.IsBipartiteWith V E) (m : W → ℕ) (x y : DupNode V E m) :
    (dupVertsGraph H V E m).Adj x y ↔ H.Adj (dupProj x) (dupProj y) := by
  cases x with
  | inl u =>
    cases y with
    | inl v =>
      simp only [dupVertsGraph, dupProj, false_iff]
      intro hadj
      exact Set.disjoint_left.mp hH.disjoint v.1.2 (hH.mem_of_mem_adj u.1.2 hadj)
    | inr e => rfl
  | inr e =>
    cases y with
    | inl v => rfl
    | inr f =>
      simp only [dupVertsGraph, dupProj, false_iff]
      intro hadj
      exact Set.disjoint_left.mp hH.disjoint (hH.symm.mem_of_mem_adj e.2 hadj) f.2

/-- Duplicating hypervertices with arbitrary nonnegative multiplicities preserves balancedness. -/
private theorem isBalanced_dupVertsGraph {H : SimpleGraph W} {V E : Set W}
    (hH : H.IsBipartiteWith V E) (hBal : IsBalanced H) (m : W → ℕ) :
    IsBalanced (dupVertsGraph H V E m) := by
  rw [isBalanced_iff]
  intro k hk hcyc
  obtain ⟨C, hC⟩ := hasStrongCycle_iff.mp hcyc
  obtain ⟨hL, hinj, hadj⟩ := isStrongCycle_iff.mp hC
  have hproj_inj : Function.Injective (dupProj ∘ C) := by
    intro i j heq
    by_contra hne
    have hsame : ∀ t : Fin (4 * k + 2),
        (dupVertsGraph H V E m).Adj (C i) (C t) ↔ (dupVertsGraph H V E m).Adj (C j) (C t) := by
      intro t
      rw [dupVertsGraph_adj_iff hH, dupVertsGraph_adj_iff hH]
      have heq' : dupProj (C i) = dupProj (C j) := heq
      rw [heq']
    let ip : Fin (4 * k + 2) := ⟨(i.1 + 1) % (4 * k + 2), Nat.mod_lt _ (by omega)⟩
    let im : Fin (4 * k + 2) := ⟨(i.1 + (4 * k + 2) - 1) % (4 * k + 2), Nat.mod_lt _ (by omega)⟩
    have hip_eq : i.1 + 1 = ip.1 ∨ (i.1 + 1 = 4 * k + 2 ∧ ip.1 = 0) :=
      (mod_succ_eq_iff i.2 ip.2).mp rfl
    have him_mod : (im.1 + 1) % (4 * k + 2) = i.1 := by
      dsimp only [im]
      by_cases h0 : i.1 = 0
      · rw [h0]; simp only [Nat.zero_add]
        rw [Nat.mod_eq_of_lt (by omega : 4 * k + 2 - 1 < 4 * k + 2)]
        have : 4 * k + 2 - 1 + 1 = 4 * k + 2 := by omega
        rw [this, Nat.mod_self]
      · have hrew : i.1 + (4 * k + 2) - 1 = (i.1 - 1) + (4 * k + 2) := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < 4 * k + 2)]
        have : i.1 - 1 + 1 = i.1 := by omega
        rw [this, Nat.mod_eq_of_lt i.2]
    have him_eq : im.1 + 1 = i.1 ∨ (im.1 + 1 = 4 * k + 2 ∧ i.1 = 0) :=
      (mod_succ_eq_iff im.2 i.2).mp him_mod
    have hip : (dupVertsGraph H V E m).Adj (C i) (C ip) := (hadj i ip).mpr (Or.inl rfl)
    have him : (dupVertsGraph H V E m).Adj (C i) (C im) := (hadj i im).mpr (Or.inr him_mod)
    have hjp := (hadj j ip).mp ((hsame ip).mp hip)
    have hjm := (hadj j im).mp ((hsame im).mp him)
    rw [mod_succ_eq_iff j.2 ip.2, mod_succ_eq_iff ip.2 j.2] at hjp
    rw [mod_succ_eq_iff j.2 im.2, mod_succ_eq_iff im.2 j.2] at hjm
    have hij_ne : i.1 ≠ j.1 := fun h ↦ hne (Fin.ext h)
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    rcases hip_eq with hp | ⟨hp1, hp2⟩ <;> rcases him_eq with hm | ⟨hm1, hm2⟩ <;>
      rcases hjp with (h | ⟨h1, h2⟩) | (h | ⟨h1, h2⟩) <;>
      rcases hjm with (h' | ⟨h1', h2'⟩) | (h' | ⟨h1', h2'⟩) <;> omega
  refine isBalanced_iff.mp hBal k hk (hasStrongCycle_iff.mpr ⟨dupProj ∘ C,
    isStrongCycle_iff.mpr ⟨hL, hproj_inj, fun i j ↦ ?_⟩⟩)
  rw [Function.comp_apply, Function.comp_apply, ← dupVertsGraph_adj_iff hH]
  exact hadj i j

/-- Neighbor count of `.inr e` in `dupVertsGraph H V E m` equals `∑_{v ∈ V, H.Adj e v} m v`. -/
private theorem dupVertsGraph_ncard_neighborSet [Finite W] {H : SimpleGraph W} [DecidableRel H.Adj]
    {V E : Set W} (m : W → ℕ) [Fintype V] (e : E) :
    ((dupVertsGraph H V E m).neighborSet (.inr e)).ncard =
      ∑ v : V, if H.Adj e.1 v.1 then m v.1 else 0 := by
  classical
  have _ : Fintype E := Fintype.ofFinite E
  let P : Set (Σ v : V, Fin (m v.1)) := {p | H.Adj e.1 p.1.1}
  have hImg : (dupVertsGraph H V E m).neighborSet (.inr e) = Sum.inl '' P := by
    ext x
    cases x with
    | inl p =>
      simp only [SimpleGraph.mem_neighborSet, dupVertsGraph, Set.mem_image, Sum.inl.injEq,
        exists_eq_right, P, Set.mem_ofPred_eq]
    | inr f =>
      simp only [SimpleGraph.mem_neighborSet, dupVertsGraph, Set.mem_image, reduceCtorEq,
        and_false, exists_false]
  rw [hImg, Set.ncard_image_of_injective _ Sum.inl_injective]
  rw [Set.ncard_eq_toFinset_card']
  have hpart : P.toFinset =
      Finset.univ.biUnion (fun v : V ↦
        if H.Adj e.1 v.1 then Finset.univ.map ⟨fun r : Fin (m v.1) ↦ ⟨v, r⟩,
          fun r₁ r₂ h ↦ by cases h; rfl⟩ else ∅) := by
    ext ⟨v, r⟩
    simp only [Set.mem_toFinset, P, Set.mem_ofPred_eq, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    constructor
    · intro hadj
      refine ⟨v, ?_⟩
      simp only [hadj, ↓reduceIte, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨r, rfl⟩
    · rintro ⟨v', hv'⟩
      split_ifs at hv' with hadj
      · simp only [Finset.mem_map, Finset.mem_univ, true_and] at hv'
        obtain ⟨r', hr'⟩ := hv'
        cases hr'; exact hadj
      · simp at hv'
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp [Finset.card_map, Fintype.card_fin]
  · intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    by_cases h1 : H.Adj e.1 v₁.1 <;> by_cases h2 : H.Adj e.1 v₂.1
    · simp only [h1, h2, ↓reduceIte, Finset.mem_map, Finset.mem_univ, true_and] at hp₁ hp₂
      obtain ⟨r₁, rfl⟩ := hp₁
      obtain ⟨r₂, h2'⟩ := hp₂
      exact hne (congrArg Sigma.fst h2').symm
    · simp [h2] at hp₂
    · simp [h1] at hp₁
    · simp [h1] at hp₁

/-- Helper: clearing a denominator `D` for a nonnegative rational `q` with `q.den ∣ D`. -/
private theorem rat_mul_nat_eq_nat {D : ℕ} {q : ℚ} (hq : 0 ≤ q) (hdvd : q.den ∣ D) :
    ∃ m : ℕ, (m : ℚ) = (D : ℚ) * q := by
  obtain ⟨k, hk⟩ := hdvd
  have hnum0 : 0 ≤ q.num := Rat.num_nonneg.mpr hq
  refine ⟨k * q.num.toNat, ?_⟩
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hnum_cast : (q.num.toNat : ℚ) = (q.num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum0
  calc
    ((k * q.num.toNat : ℕ) : ℚ) = (k : ℚ) * (q.num : ℚ) := by push_cast; rw [hnum_cast]
    _ = ((q.den : ℚ) * (k : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) := by field_simp [hden_ne]
    _ = (D : ℚ) * q := by rw [hk, Rat.num_div_den]; push_cast; ring

/-- **Kőnig–Berge–Las Vergnas Duality for Balanced Hypergraphs**: every finite balanced hypergraph
with nonempty hyperedges (`Covers H V E`) satisfies `ν(H) = τ(H)`. -/
theorem matchingNum_eq_transversalNum_of_isBalanced [Finite W] {H : SimpleGraph W} {V E : Set W}
    (hH : H.IsBipartiteWith V E) (hBal : IsBalanced H) (hcov : Covers H V E) :
    matchingNum H V E = transversalNum H V E := by
  classical
  have _ : Fintype W := Fintype.ofFinite W
  have _ : Fintype V := Fintype.ofFinite V
  have _ : Fintype E := Fintype.ofFinite E
  -- Set up the rational incidence matrix `A : Matrix V E ℚ`.
  let A : Matrix V E ℚ := fun v e ↦ if H.Adj v.1 e.1 then 1 else 0
  let b : V → ℚ := fun _ ↦ 1
  let c : E → ℚ := fun _ ↦ 1
  have hP : ∃ x : E → ℚ, 0 ≤ x ∧ A *ᵥ x ≤ b := by
    refine ⟨0, le_rfl, fun v ↦ ?_⟩
    simp [b]
  have hD : ∃ y : V → ℚ, 0 ≤ y ∧ c ≤ y ᵥ* A := by
    refine ⟨fun _ ↦ 1, fun _ ↦ zero_le_one, fun e ↦ ?_⟩
    obtain ⟨v, hvN, hvV⟩ := covers_iff.mp hcov e.1 e.2
    have hterm : (1 : ℚ) ≤ A ⟨v, hvV⟩ e := by
      simp [A, hvN.symm]
    have hnonneg : ∀ u : V, (0 : ℚ) ≤ (1 : ℚ) * A u e := fun u ↦ by
      simp only [one_mul, A]; split_ifs <;> norm_num
    calc c e = 1 := rfl
      _ ≤ (1 : ℚ) * A ⟨v, hvV⟩ e := by simpa using hterm
      _ ≤ ∑ u : V, (1 : ℚ) * A u e :=
          Finset.single_le_sum (fun u _ ↦ hnonneg u) (Finset.mem_univ (⟨v, hvV⟩ : V))
      _ = ((fun _ ↦ (1 : ℚ)) ᵥ* A) e := by simp [Matrix.vecMul, dotProduct]
  obtain ⟨val, ⟨⟨x, ⟨hx0, hAx⟩, hval_x⟩, _⟩, ⟨⟨y, ⟨hy0, hcy⟩, hval_y⟩, _⟩⟩ :=
    Matrix.exists_isGreatest_isLeast_dotProduct_of_nonneg A b c hP hD
  -- Common positive denominator `D`.
  let D : ℕ := (∏ e : E, (x e).den) * (∏ v : V, (y v).den)
  have hDpos : 1 ≤ D := by
    have h1 : 0 < ∏ e : E, (x e).den := Finset.prod_pos fun e _ ↦ (x e).den_pos
    have h2 : 0 < ∏ v : V, (y v).den := Finset.prod_pos fun v _ ↦ (y v).den_pos
    exact Nat.mul_pos h1 h2
  have hD_qpos : (0 : ℚ) < (D : ℚ) := Nat.cast_pos.mpr (by omega)
  have hmE_ex : ∀ e : E, ∃ m : ℕ, (m : ℚ) = (D : ℚ) * x e := fun e ↦
    rat_mul_nat_eq_nat (hx0 e)
      (dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun e' : E ↦ (x e').den) (Finset.mem_univ e)) _)
  have hmV_ex : ∀ v : V, ∃ m : ℕ, (m : ℚ) = (D : ℚ) * y v := fun v ↦
    rat_mul_nat_eq_nat (hy0 v) (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun v' : V ↦ (y v').den) (Finset.mem_univ v)) _)
  let mE : W → ℕ := fun w ↦ if hw : w ∈ E then (hmE_ex ⟨w, hw⟩).choose else 0
  let mV : W → ℕ := fun w ↦ if hw : w ∈ V then (hmV_ex ⟨w, hw⟩).choose else 0
  have hmE_eq : ∀ e : E, (mE e.1 : ℚ) = (D : ℚ) * x e := fun e ↦ by
    simp only [mE, e.2, ↓reduceDIte]; exact (hmE_ex e).choose_spec
  have hmV_eq : ∀ v : V, (mV v.1 : ℚ) = (D : ℚ) * y v := fun v ↦ by
    simp only [mV, v.2, ↓reduceDIte]; exact (hmV_ex v).choose_spec
  -- Step 1: `val ≤ matchingNum H V E` via strong `D`-coloring of edge-duplicated transpose `H_E`.
  have hval_le_nu : val ≤ (matchingNum H V E : ℚ) := by
    let HE := dupVertsGraph H E V mE
    have hHE_bip := dupVertsGraph_isBipartiteWith H E V mE
    have hHE_bal := isBalanced_dupVertsGraph hH.symm hBal mE
    obtain ⟨col, hcol⟩ := exists_strongColoring_of_isBalanced hHE_bip hHE_bal hDpos
    have hdeg_le : ∀ v : V, (HE.neighborSet (.inr v)).ncard ≤ D := by
      intro v
      rw [dupVertsGraph_ncard_neighborSet mE v]
      have hq : ((∑ e : E, if H.Adj v.1 e.1 then mE e.1 else 0 : ℕ) : ℚ) ≤ (D : ℚ) := by
        push_cast
        calc ∑ e : E, (if H.Adj v.1 e.1 then (mE e.1 : ℚ) else 0)
            = ∑ e : E, A v e * ((D : ℚ) * x e) := by
              refine Finset.sum_congr rfl fun e _ ↦ ?_
              simp only [A, hmE_eq e]; split_ifs <;> ring
          _ = (D : ℚ) * ((A *ᵥ x) v) := by
              simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ ↦ by ring
          _ ≤ (D : ℚ) * 1 := mul_le_mul_of_nonneg_left (hAx v) hD_qpos.le
          _ = (D : ℚ) := mul_one _
      exact_mod_cast hq
    have hcol_inj_v : ∀ v : V, Set.InjOn col (HE.neighborSet (.inr v)) := by
      intro v
      have hle := hcol (.inr v) ⟨v, rfl⟩
      rw [min_eq_left (hdeg_le v)] at hle
      exact (Set.ncard_image_iff (Set.toFinite _)).mp
        (le_antisymm (Set.ncard_image_le (Set.toFinite _)) hle)
    -- Each color class `c : Fin D` gives a matching of `H` of size `|col⁻¹(c) ∩ E'|`.
    let rawClass : Fin D → Set (Σ e : E, Fin (mE e.1)) := fun γ ↦ {p | col (.inl p) = γ}
    have hclass_le : ∀ γ : Fin D, (rawClass γ).ncard ≤ matchingNum H V E := by
      intro γ
      let M : Set W := (fun p : (Σ e : E, Fin (mE e.1)) ↦ p.1.1) '' rawClass γ
      have hM_match : IsHyperMatching H V E M := by
        refine isHyperMatching_iff.mpr ⟨by rintro _ ⟨p, _, rfl⟩; exact p.1.2,
          splits_iff.mpr fun v hvV ↦ ?_⟩
        rintro e₁ ⟨h1N, ⟨p₁, hp₁, rfl⟩⟩ e₂ ⟨h2N, ⟨p₂, hp₂, rfl⟩⟩
        have ha₁ : HE.Adj (.inr ⟨v, hvV⟩) (.inl p₁) := h1N
        have ha₂ : HE.Adj (.inr ⟨v, hvV⟩) (.inl p₂) := h2N
        have heq_in := hcol_inj_v ⟨v, hvV⟩ ha₁ ha₂ (hp₁.trans hp₂.symm)
        cases heq_in; rfl
      have hproj_inj : Set.InjOn (fun p : (Σ e : E, Fin (mE e.1)) ↦ p.1.1) (rawClass γ) := by
        intro p₁ hp₁ p₂ hp₂ heq_e
        obtain ⟨v, hvN, hvV⟩ := covers_iff.mp hcov p₁.1.1 p₁.1.2
        have ha₁ : HE.Adj (.inr ⟨v, hvV⟩) (.inl p₁) := hvN.symm
        have ha₂ : HE.Adj (.inr ⟨v, hvV⟩) (.inl p₂) := by
          change H.Adj v p₂.1.1
          have heq' : p₁.1.1 = p₂.1.1 := heq_e
          rw [← heq']; exact hvN.symm
        have heq_in := hcol_inj_v ⟨v, hvV⟩ ha₁ ha₂ (hp₁.trans hp₂.symm)
        cases heq_in; rfl
      rw [← hproj_inj.ncard_image]
      exact card_le_matchingNum hM_match
    -- Sum sizes of all `D` color classes = `∑ e : E, mE e`.
    have hsum_classes : ∑ γ : Fin D, (rawClass γ).ncard = ∑ e : E, mE e.1 := by
      have htot : (∑ γ : Fin D, (rawClass γ).ncard) = Fintype.card (Σ e : E, Fin (mE e.1)) := by
        have h1 : ∀ γ : Fin D, (rawClass γ).ncard =
            (Finset.univ.filter fun p : (Σ e : E, Fin (mE e.1)) ↦ col (.inl p) = γ).card := by
          intro γ
          rw [Set.ncard_eq_toFinset_card']
          congr 1; ext p; simp [rawClass]
        simp_rw [h1]
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp
        · intro γ₁ _ γ₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      rw [htot, Fintype.card_sigma]
      simp
    have hnat_le : ∑ e : E, mE e.1 ≤ D * matchingNum H V E := by
      calc ∑ e : E, mE e.1 = ∑ γ : Fin D, (rawClass γ).ncard := hsum_classes.symm
        _ ≤ ∑ _γ : Fin D, matchingNum H V E := Finset.sum_le_sum fun γ _ ↦ hclass_le γ
        _ = D * matchingNum H V E := by simp
    have hq_le : (D : ℚ) * val ≤ (D : ℚ) * (matchingNum H V E : ℚ) := by
      have hsum_val : (D : ℚ) * val = ((∑ e : E, mE e.1 : ℕ) : ℚ) := by
        rw [← hval_x]
        simp only [dotProduct, c, one_mul, Finset.mul_sum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun e _ ↦ (hmE_eq e).symm
      rw [hsum_val]
      exact_mod_cast hnat_le
    exact le_of_mul_le_mul_left hq_le hD_qpos
  -- Step 2: `transversalNum H V E ≤ val` via strong `D`-coloring of vertex-duplicated `H_V`.
  have htau_le_val : (transversalNum H V E : ℚ) ≤ val := by
    let HV := dupVertsGraph H V E mV
    have hHV_bip := dupVertsGraph_isBipartiteWith H V E mV
    have hHV_bal := isBalanced_dupVertsGraph hH hBal mV
    obtain ⟨col, hcol⟩ := exists_strongColoring_of_isBalanced hHV_bip hHV_bal hDpos
    have hdeg_ge : ∀ e : E, D ≤ (HV.neighborSet (.inr e)).ncard := by
      intro e
      rw [dupVertsGraph_ncard_neighborSet mV e]
      have hq : (D : ℚ) ≤ ((∑ v : V, if H.Adj e.1 v.1 then mV v.1 else 0 : ℕ) : ℚ) := by
        push_cast
        calc (D : ℚ) = (D : ℚ) * c e := by simp [c]
          _ ≤ (D : ℚ) * ((y ᵥ* A) e) := mul_le_mul_of_nonneg_left (hcy e) hD_qpos.le
          _ = ∑ v : V, ((D : ℚ) * y v) * A v e := by
              simp only [Matrix.vecMul, dotProduct, Finset.mul_sum]
              refine Finset.sum_congr rfl fun v _ ↦ by ring
          _ = ∑ v : V, (if H.Adj e.1 v.1 then (mV v.1 : ℚ) else 0) := by
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              simp only [A, hmV_eq v, SimpleGraph.adj_comm (G := H)]
              split_ifs <;> ring
      exact_mod_cast hq
    have hcol_surj_e : ∀ e : E, ∀ γ : Fin D, ∃ p : (Σ v : V, Fin (mV v.1)),
        H.Adj e.1 p.1.1 ∧ col (.inl p) = γ := by
      intro e γ
      have hle := hcol (.inr e) ⟨e, rfl⟩
      rw [min_eq_right (hdeg_ge e)] at hle
      have huniv : col '' HV.neighborSet (.inr e) = Set.univ := by
        refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_ (Set.toFinite _)
        rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
        exact hle
      have hmem : γ ∈ col '' HV.neighborSet (.inr e) := huniv.symm ▸ Set.mem_univ γ
      obtain ⟨x, hxN, hxcol⟩ := hmem
      cases x with
      | inl p => exact ⟨p, hxN, hxcol⟩
      | inr f => exact False.elim hxN
    let rawClass : Fin D → Set (Σ v : V, Fin (mV v.1)) := fun γ ↦ {p | col (.inl p) = γ}
    have htau_le_class : ∀ γ : Fin D, transversalNum H V E ≤ (rawClass γ).ncard := by
      intro γ
      let T : Set W := (fun p : (Σ v : V, Fin (mV v.1)) ↦ p.1.1) '' rawClass γ
      have hT_trans : IsHyperTransversal H V E T := by
        refine isHyperTransversal_iff.mpr ⟨by rintro _ ⟨p, _, rfl⟩; exact p.1.2,
          covers_iff.mpr fun e heE ↦ ?_⟩
        obtain ⟨p, hpAdj, hpCol⟩ := hcol_surj_e ⟨e, heE⟩ γ
        exact ⟨p.1.1, hpAdj, ⟨p, hpCol, rfl⟩⟩
      exact (transversalNum_le_card hT_trans).trans (Set.ncard_image_le (Set.toFinite _))
    have hsum_classes : ∑ γ : Fin D, (rawClass γ).ncard = ∑ v : V, mV v.1 := by
      have htot : (∑ γ : Fin D, (rawClass γ).ncard) = Fintype.card (Σ v : V, Fin (mV v.1)) := by
        have h1 : ∀ γ : Fin D, (rawClass γ).ncard =
            (Finset.univ.filter fun p : (Σ v : V, Fin (mV v.1)) ↦ col (.inl p) = γ).card := by
          intro γ
          rw [Set.ncard_eq_toFinset_card']
          congr 1; ext p; simp [rawClass]
        simp_rw [h1]
        rw [← Finset.card_biUnion]
        · congr 1; ext p; simp
        · intro γ₁ _ γ₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      rw [htot, Fintype.card_sigma]
      simp
    have hnat_le : D * transversalNum H V E ≤ ∑ v : V, mV v.1 := by
      calc D * transversalNum H V E = ∑ _γ : Fin D, transversalNum H V E := by simp
        _ ≤ ∑ γ : Fin D, (rawClass γ).ncard := Finset.sum_le_sum fun γ _ ↦ htau_le_class γ
        _ = ∑ v : V, mV v.1 := hsum_classes
    have hq_le : (D : ℚ) * (transversalNum H V E : ℚ) ≤ (D : ℚ) * val := by
      have hsum_val : (D : ℚ) * val = ((∑ v : V, mV v.1 : ℕ) : ℚ) := by
        rw [← hval_y]
        simp only [dotProduct, b, mul_one, Finset.mul_sum, Nat.cast_sum]
        refine Finset.sum_congr rfl fun v _ ↦ (hmV_eq v).symm
      rw [hsum_val]
      exact_mod_cast hnat_le
    exact le_of_mul_le_mul_left hq_le hD_qpos
  have htau_le_nu : transversalNum H V E ≤ matchingNum H V E := by
    exact_mod_cast htau_le_val.trans hval_le_nu
  exact le_antisymm (matchingNum_le_transversalNum hcov) htau_le_nu

end VertexDuplicationAndLP

section BergeLasVergnasTheorem

variable {W : Type*}

/-- **Theorem 3** (Berge–Las Vergnas, 1970; `\label{thm3}`, `main.tex:256-257`): a finite
hypergraph `(H, V, E)` is balanced iff every partial subhypergraph `H'` (induced subgraph on
`W' ⊆ W` whose hyperedges are nonempty, i.e., `Covers (H.induce W') V' E'`) satisfies
`ν(H') = τ(H')`. -/
theorem thm3 [Finite W] {H : SimpleGraph W} {V E : Set W} (hH : H.IsBipartiteWith V E) :
    IsBalanced H ↔
      ∀ W' : Set W,
        let H' := H.induce W'
        let V' : Set W' := {x | x.1 ∈ V}
        let E' : Set W' := {x | x.1 ∈ E}
        Covers H' V' E' → matchingNum H' V' E' = transversalNum H' V' E' := by
  classical
  constructor
  · intro hBal W' H' V' E' hcov
    have hH' : H'.IsBipartiteWith V' E' :=
      ⟨Set.disjoint_left.mpr fun x hxV hxE ↦ Set.disjoint_left.mp hH.disjoint hxV hxE,
        fun u v hadj ↦ hH.mem_of_adj hadj⟩
    exact matchingNum_eq_transversalNum_of_isBalanced hH' (isBalanced_induce hBal W') hcov
  · intro hall
    rw [isBalanced_iff]
    intro k hk hcyc
    obtain ⟨C, hC⟩ := hasStrongCycle_iff.mp hcyc
    obtain ⟨hL, hinj, hadj⟩ := isStrongCycle_iff.mp hC
    -- Shift `C` by 1 if necessary so `C₀ 0 ∈ V`.
    have hC01 : H.Adj (C ⟨0, by omega⟩) (C ⟨1, by omega⟩) :=
      (hadj ⟨0, by omega⟩ ⟨1, by omega⟩).mpr
        (Or.inl (by dsimp only; exact Nat.mod_eq_of_lt (by omega)))
    have hex_C0 : ∃ C₀ : Fin (4 * k + 2) → W, IsStrongCycle H C₀ ∧ C₀ ⟨0, by omega⟩ ∈ V := by
      rcases hH.mem_of_adj hC01 with ⟨h0V, _⟩ | ⟨_, h1V⟩
      · exact ⟨C, isStrongCycle_iff.mpr ⟨hL, hinj, hadj⟩, h0V⟩
      · let C₁ : Fin (4 * k + 2) → W :=
          fun t ↦ C ⟨(t.1 + 1) % (4 * k + 2), Nat.mod_lt _ (by omega)⟩
        refine ⟨C₁, isStrongCycle_iff.mpr ⟨hL, ?_, ?_⟩, ?_⟩
        · intro i j heq
          have hval := congrArg Fin.val (hinj heq)
          dsimp only at hval
          have hi_val : (i.1 + 1) % (4 * k + 2) =
              if i.1 + 1 < 4 * k + 2 then i.1 + 1 else 0 := by
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have : i.1 + 1 = 4 * k + 2 := by omega
              rw [this, Nat.mod_self]
          have hj_val : (j.1 + 1) % (4 * k + 2) =
              if j.1 + 1 < 4 * k + 2 then j.1 + 1 else 0 := by
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have : j.1 + 1 = 4 * k + 2 := by omega
              rw [this, Nat.mod_self]
          rw [hi_val, hj_val] at hval
          split_ifs at hval <;> exact Fin.ext (by omega)
        · intro i j
          dsimp only [C₁]
          rw [hadj]
          have hshift : ∀ {a b : ℕ}, a < 4 * k + 2 → b < 4 * k + 2 →
              (((a + 1) % (4 * k + 2) + 1) % (4 * k + 2) = (b + 1) % (4 * k + 2) ↔
                (a + 1) % (4 * k + 2) = b) := by
            intro a b ha hb
            set ax := (a + 1) % (4 * k + 2)
            set bx := (b + 1) % (4 * k + 2)
            have hax_lt : ax < 4 * k + 2 := Nat.mod_lt _ (by omega)
            have hbx_lt : bx < 4 * k + 2 := Nat.mod_lt _ (by omega)
            have hax : a + 1 = ax ∨ (a + 1 = 4 * k + 2 ∧ ax = 0) :=
              (mod_succ_eq_iff ha hax_lt).mp rfl
            have hbx : b + 1 = bx ∨ (b + 1 = 4 * k + 2 ∧ bx = 0) :=
              (mod_succ_eq_iff hb hbx_lt).mp rfl
            rw [mod_succ_eq_iff hax_lt hbx_lt, mod_succ_eq_iff ha hb]
            rcases hax with ha1 | ⟨ha1, ha2⟩ <;> rcases hbx with hb1 | ⟨hb1, hb2⟩ <;>
              constructor <;> rintro (h | ⟨h1, h2⟩) <;>
              first | exact Or.inl (by omega) | exact Or.inr ⟨by omega, by omega⟩
          exact or_congr (hshift i.2 j.2) (hshift j.2 i.2)
        · simp only [C₁, Nat.zero_add, Nat.mod_eq_of_lt (by omega : 1 < 4 * k + 2)]
          exact h1V
    obtain ⟨C₀, hC₀_cyc, hC₀_0V⟩ := hex_C0
    obtain ⟨_, hC₀_inj, hC₀_adj⟩ := isStrongCycle_iff.mp hC₀_cyc
    -- Parity of `C₀`: even indices lie in `V`, odd indices lie in `E`.
    have hpar : ∀ (t : ℕ) (ht : t < 4 * k + 2),
        (t % 2 = 0 → C₀ ⟨t, ht⟩ ∈ V) ∧ (t % 2 = 1 → C₀ ⟨t, ht⟩ ∈ E) := by
      intro t
      induction t with
      | zero => intro ht; exact ⟨fun _ ↦ hC₀_0V, fun h ↦ by omega⟩
      | succ r ih =>
        intro ht
        have hprev := ih (by omega)
        have hstep : H.Adj (C₀ ⟨r, by omega⟩) (C₀ ⟨r + 1, ht⟩) :=
          (hC₀_adj ⟨r, by omega⟩ ⟨r + 1, ht⟩).mpr
            (Or.inl (by dsimp only; exact Nat.mod_eq_of_lt ht))
        constructor
        · intro hev
          exact hH.symm.mem_of_mem_adj (hprev.2 (by omega)) hstep
        · intro hodd
          exact hH.mem_of_mem_adj (hprev.1 (by omega)) hstep
    -- Restrict to the induced odd-cycle partial subhypergraph on `W' = Set.range C₀`.
    let W' : Set W := Set.range C₀
    let H' := H.induce W'
    let V' : Set W' := {x | x.1 ∈ V}
    let E' : Set W' := {x | x.1 ∈ E}
    let liftC : Fin (4 * k + 2) → W' := fun t ↦ ⟨C₀ t, ⟨t, rfl⟩⟩
    have hlift_inj : Function.Injective liftC := fun i j h ↦ hC₀_inj (congrArg Subtype.val h)
    have hlift_surj : Function.Surjective liftC := fun ⟨w, t, ht⟩ ↦ ⟨t, Subtype.ext ht⟩
    have hV'_eq : V' = (fun r : Fin (2 * k + 1) ↦ liftC ⟨2 * r.1, by omega⟩) '' Set.univ := by
      ext x
      obtain ⟨t, rfl⟩ := hlift_surj x
      simp only [V', Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, liftC,
        Subtype.ext_iff, hC₀_inj.eq_iff, Fin.ext_iff]
      constructor
      · intro hV
        have hev : t.1 % 2 = 0 := by
          by_contra hodd
          exact Set.disjoint_left.mp hH.disjoint hV ((hpar t.1 t.2).2 (by omega))
        exact ⟨⟨t.1 / 2, by omega⟩, by dsimp only; omega⟩
      · rintro ⟨r, hr⟩
        exact (hpar t.1 t.2).1 (by omega)
    have hE'_eq : E' = (fun r : Fin (2 * k + 1) ↦ liftC ⟨2 * r.1 + 1, by omega⟩) '' Set.univ := by
      ext x
      obtain ⟨t, rfl⟩ := hlift_surj x
      simp only [E', Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ, true_and, liftC,
        Subtype.ext_iff, hC₀_inj.eq_iff, Fin.ext_iff]
      constructor
      · intro hE
        have hodd : t.1 % 2 = 1 := by
          by_contra hev
          exact Set.disjoint_left.mp hH.disjoint ((hpar t.1 t.2).1 (by omega)) hE
        exact ⟨⟨t.1 / 2, by omega⟩, by dsimp only; omega⟩
      · rintro ⟨r, hr⟩
        exact (hpar t.1 t.2).2 (by omega)
    have hV'_card : V'.ncard = 2 * k + 1 := by
      rw [hV'_eq, Set.ncard_image_of_injective]
      · simp [Set.ncard_univ]
      · intro r₁ r₂ h
        have hv := congrArg Fin.val (hlift_inj h)
        exact Fin.ext (by dsimp only at hv; omega)
    have hE'_card : E'.ncard = 2 * k + 1 := by
      rw [hE'_eq, Set.ncard_image_of_injective]
      · simp [Set.ncard_univ]
      · intro r₁ r₂ h
        have hv := congrArg Fin.val (hlift_inj h)
        exact Fin.ext (by dsimp only at hv; omega)
    have hcov' : Covers H' V' E' := by
      rw [covers_iff]
      intro x hxE
      rw [hE'_eq] at hxE
      obtain ⟨r, _, rfl⟩ := hxE
      refine ⟨liftC ⟨2 * r.1, by omega⟩, ?_, ?_⟩
      · exact (hC₀_adj ⟨2 * r.1 + 1, by omega⟩ ⟨2 * r.1, by omega⟩).mpr
          (Or.inr (by dsimp only; exact Nat.mod_eq_of_lt (by omega)))
      · exact (hpar (2 * r.1) (by omega)).1 (by omega)
    -- `ν(H') ≤ k` via `M × Bool ↪ V'`.
    have hnu_le : matchingNum H' V' E' ≤ k := by
      obtain ⟨M, hM, hMc⟩ := exists_max_matching H' V' E'
      obtain ⟨hM_sub, hM_splits⟩ := isHyperMatching_iff.mp hM
      rw [← hMc]
      have hpick_r : ∀ e : M, ∃ r : Fin (2 * k + 1), e.1 = liftC ⟨2 * r.1 + 1, by omega⟩ := by
        intro e
        have heE : e.1 ∈ E' := hM_sub e.2
        rw [hE'_eq] at heE
        obtain ⟨r, _, hr⟩ := heE
        exact ⟨r, hr.symm⟩
      let idx : M → Fin (2 * k + 1) := fun e ↦ (hpick_r e).choose
      have hidx_eq : ∀ e : M, e.1 = liftC ⟨2 * (idx e).1 + 1, by omega⟩ :=
        fun e ↦ (hpick_r e).choose_spec
      let φ : M × Bool → V' := fun ⟨e, dir⟩ ↦
        if dir then
          ⟨liftC ⟨(2 * (idx e).1 + 2) % (4 * k + 2), Nat.mod_lt _ (by omega)⟩, by
            refine (hpar _ _).1 ?_
            have hmod : (2 * (idx e).1 + 2) % (4 * k + 2) =
                if 2 * (idx e).1 + 2 < 4 * k + 2 then 2 * (idx e).1 + 2 else 0 := by
              split_ifs with h
              · exact Nat.mod_eq_of_lt h
              · have : 2 * (idx e).1 + 2 = 4 * k + 2 := by omega
                rw [this, Nat.mod_self]
            rw [hmod]; split_ifs <;> omega⟩
        else
          ⟨liftC ⟨2 * (idx e).1, by omega⟩, (hpar (2 * (idx e).1) (by omega)).1 (by omega)⟩
      have hφ_adj : ∀ p : M × Bool, H'.Adj (φ p).1 p.1.1 := by
        rintro ⟨e, dir⟩
        have he_val : e.1.1 = C₀ ⟨2 * (idx e).1 + 1, by omega⟩ :=
          congrArg Subtype.val (hidx_eq e)
        change H.Adj (φ (e, dir)).1.1 e.1.1
        rw [he_val]
        cases dir
        · exact (hC₀_adj ⟨2 * (idx e).1, by omega⟩ ⟨2 * (idx e).1 + 1, by omega⟩).mpr
            (Or.inl (by dsimp only; exact Nat.mod_eq_of_lt (by omega)))
        · exact (hC₀_adj ⟨(2 * (idx e).1 + 2) % (4 * k + 2), Nat.mod_lt _ (by omega)⟩
            ⟨2 * (idx e).1 + 1, by omega⟩).mpr (Or.inr rfl)
      have hφ_inj : Function.Injective φ := by
        rintro ⟨e₁, d₁⟩ ⟨e₂, d₂⟩ heq
        have he_eq : e₁ = e₂ := by
          have ha₁ : H'.Adj (φ (e₁, d₁)).1 e₁.1 := hφ_adj (e₁, d₁)
          have ha₂ : H'.Adj (φ (e₁, d₁)).1 e₂.1 := heq ▸ hφ_adj (e₂, d₂)
          exact Subtype.ext (splits_iff.mp hM_splits (φ (e₁, d₁)).1 (φ (e₁, d₁)).2
            ⟨ha₁, e₁.2⟩ ⟨ha₂, e₂.2⟩)
        subst he_eq
        cases d₁ <;> cases d₂
        · rfl
        · have hv := congrArg Fin.val (hlift_inj (congrArg Subtype.val heq))
          dsimp only at hv
          have hmod : (2 * (idx e₁).1 + 2) % (4 * k + 2) =
              if 2 * (idx e₁).1 + 2 < 4 * k + 2 then 2 * (idx e₁).1 + 2 else 0 := by
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have : 2 * (idx e₁).1 + 2 = 4 * k + 2 := by omega
              rw [this, Nat.mod_self]
          rw [hmod] at hv; split_ifs at hv <;> omega
        · have hv := congrArg Fin.val (hlift_inj (congrArg Subtype.val heq))
          dsimp only at hv
          have hmod : (2 * (idx e₁).1 + 2) % (4 * k + 2) =
              if 2 * (idx e₁).1 + 2 < 4 * k + 2 then 2 * (idx e₁).1 + 2 else 0 := by
            split_ifs with h
            · exact Nat.mod_eq_of_lt h
            · have : 2 * (idx e₁).1 + 2 = 4 * k + 2 := by omega
              rw [this, Nat.mod_self]
          rw [hmod] at hv; split_ifs at hv <;> omega
        · rfl
      have hcard := Nat.card_le_card_of_injective φ hφ_inj
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hcard
      have hV'c : Nat.card V' = 2 * k + 1 := by rwa [Set.ncard_def] at hV'_card
      have hMc' : Nat.card M = M.ncard := (Set.ncard_def M).symm
      omega
    -- `k + 1 ≤ τ(H')` via `E' ↪ T × Bool`.
    have htau_ge : k + 1 ≤ transversalNum H' V' E' := by
      obtain ⟨T, hT, hTc⟩ := exists_min_transversal hcov'
      obtain ⟨hT_sub, hT_cov⟩ := isHyperTransversal_iff.mp hT
      rw [← hTc]
      have hpick_v : ∀ e : E', ∃ v : T, H'.Adj e.1 v.1 := by
        intro e
        obtain ⟨v, hvN, hvT⟩ := covers_iff.mp hT_cov e.1 e.2
        exact ⟨⟨v, hvT⟩, hvN⟩
      let pickV : E' → T := fun e ↦ (hpick_v e).choose
      have hidx_e : ∀ e : E', ∃ r : Fin (2 * k + 1), e.1 = liftC ⟨2 * r.1 + 1, by omega⟩ := by
        intro e
        obtain ⟨r, _, hr⟩ := (Set.ext_iff.mp hE'_eq e.1).mp e.2
        exact ⟨r, hr.symm⟩
      have hidx_v : ∀ v : T, ∃ r : Fin (2 * k + 1), v.1 = liftC ⟨2 * r.1, by omega⟩ := by
        intro v
        obtain ⟨r, _, hr⟩ := (Set.ext_iff.mp hV'_eq v.1).mp (hT_sub v.2)
        exact ⟨r, hr.symm⟩
      let ψ : E' → T × Bool := fun e ↦
        (pickV e, decide ((hidx_e e).choose.1 = (hidx_v (pickV e)).choose.1))
      have hψ_inj : Function.Injective ψ := by
        intro e₁ e₂ heq
        have hv_eq : pickV e₁ = pickV e₂ := congrArg Prod.fst heq
        have hb_eq : decide ((hidx_e e₁).choose.1 = (hidx_v (pickV e₁)).choose.1) =
            decide ((hidx_e e₂).choose.1 = (hidx_v (pickV e₂)).choose.1) := congrArg Prod.snd heq
        have hrv_eq : (hidx_v (pickV e₂)).choose = (hidx_v (pickV e₁)).choose := by rw [hv_eq]
        rw [hrv_eq] at hb_eq
        set r₁ := (hidx_e e₁).choose
        set r₂ := (hidx_e e₂).choose
        set rv := (hidx_v (pickV e₁)).choose
        have he₁_val : e₁.1.1 = C₀ ⟨2 * r₁.1 + 1, by omega⟩ :=
          congrArg Subtype.val (hidx_e e₁).choose_spec
        have he₂_val : e₂.1.1 = C₀ ⟨2 * r₂.1 + 1, by omega⟩ :=
          congrArg Subtype.val (hidx_e e₂).choose_spec
        have hv₁_val : (pickV e₁).1.1 = C₀ ⟨2 * rv.1, by omega⟩ :=
          congrArg Subtype.val (hidx_v (pickV e₁)).choose_spec
        have hv₂_val : (pickV e₂).1.1 = C₀ ⟨2 * rv.1, by omega⟩ := hv_eq ▸ hv₁_val
        have hadj1 : H.Adj (C₀ ⟨2 * r₁.1 + 1, by omega⟩) (C₀ ⟨2 * rv.1, by omega⟩) :=
          he₁_val ▸ hv₁_val ▸ (hpick_v e₁).choose_spec
        have hadj2 : H.Adj (C₀ ⟨2 * r₂.1 + 1, by omega⟩) (C₀ ⟨2 * rv.1, by omega⟩) :=
          he₂_val ▸ hv₂_val ▸ (hpick_v e₂).choose_spec
        rw [hC₀_adj, mod_succ_eq_iff (by omega) (by omega),
          mod_succ_eq_iff (by omega) (by omega)] at hadj1 hadj2
        dsimp only at hadj1 hadj2
        have hr1_lt := r₁.isLt
        have hr2_lt := r₂.isLt
        have hrv_lt := rv.isLt
        have hr1_eq_r2 : r₁ = r₂ := by
          by_cases h1 : r₁.1 = rv.1 <;> by_cases h2 : r₂.1 = rv.1
          · exact Fin.ext (by omega)
          · simp [h1, h2] at hb_eq
          · simp [h1, h2] at hb_eq
          · exact Fin.ext (by omega)
        have h1s : e₁.1 = liftC ⟨2 * r₁.1 + 1, by omega⟩ := (hidx_e e₁).choose_spec
        have h2s : e₂.1 = liftC ⟨2 * r₂.1 + 1, by omega⟩ := (hidx_e e₂).choose_spec
        have hlift_eq : liftC ⟨2 * r₁.1 + 1, by omega⟩ = liftC ⟨2 * r₂.1 + 1, by omega⟩ :=
          congrArg (fun r : Fin (2 * k + 1) ↦ liftC ⟨2 * r.1 + 1, by omega⟩) hr1_eq_r2
        exact Subtype.ext (h1s.trans (hlift_eq.trans h2s.symm))
      have hcard := Nat.card_le_card_of_injective ψ hψ_inj
      rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool] at hcard
      have hE'c : Nat.card E' = 2 * k + 1 := by rwa [Set.ncard_def] at hE'_card
      have hTc' : Nat.card T = T.ncard := (Set.ncard_def T).symm
      omega
    have heq_nt := hall W' hcov'
    dsimp only [H', V', E'] at hnu_le htau_ge
    omega

end BergeLasVergnasTheorem

end Papers.arxiv_2211_00711
