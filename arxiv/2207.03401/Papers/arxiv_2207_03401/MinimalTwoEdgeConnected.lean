module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raed Jaberi, "Minimum $2$-edge strongly
   biconnected spanning directed subgraph problem", arXiv:2207.03401,
   https://arxiv.org/abs/2207.03401. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_03401.Defs

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Edmonds' Disjoint Branchings and Minimal `k`-Edge-Connected Bound (`arXiv:2207.03401`)

This module proves Edmonds' Disjoint Branchings Theorem (Edmonds 1972/1973) unconditionally under
standard Lean axioms via Lovász's (1976) submodular peeling argument, and derives the
Edmonds–Mader upper bound `arcCount H ≤ 2 * k * (|V| - 1) ≤ 2 * k * |V|` for every minimal
`k`-edge-connected directed graph `H` (cited in Section 1, Section 2 Theorem 2.5, and Section 3 of
`arXiv:2207.03401` via Cheriyan–Thurimella 2000). For `k = 2`, this yields `arcCount H ≤ 4 * |V|`.

## Main definitions

* `Papers.arxiv_2207_03401.cutInDeg`: number of arcs entering a vertex subset `S`.
* `Papers.arxiv_2207_03401.IsPartialOutArborescence`: a rooted partial out-arborescence on `R`.
* `Papers.arxiv_2207_03401.IsSpanningOutArborescence`: a rooted spanning out-arborescence on `V`.

## Main results

* `Papers.arxiv_2207_03401.cutInDeg_inter_add_union_le`: submodularity of directed cut in-degree.
* `Papers.arxiv_2207_03401.exists_peel_step`: Lovász's single-arc peeling step (also used by our
  executable `O(n² m)` minimal `2`-edge-connected subgraph algorithm).
* `Papers.arxiv_2207_03401.exists_arcDisjoint_outArborescences`: **Edmonds' Disjoint Branchings
  Theorem** on finite digraphs.
* `Papers.arxiv_2207_03401.arcCount_le_two_mul_k_mul_card_sub_one_of_isMinimalKEdgeConnected` and
  `arcCount_le_four_mul_card_of_isMinimalTwoEdgeConnected`: **Edmonds–Mader minimal
  `k`-edge-connected digraph edge bound** (`≤ 2 * k * (n - 1)` and `≤ 4 * n` for `k = 2`).
-/

public section

open Finset Relation Set

namespace Papers.arxiv_2207_03401

universe u

section CutInDegree

variable {V : Type u}

/-- The number of arcs of `D` entering a finite vertex set `S` (i.e., from `Sᶜ` into `S`). -/
noncomputable def cutInDeg (D : Digraph V) (S : Finset V) : ℕ :=
  Set.ncard { e : V × V | D.Adj e.1 e.2 ∧ e.1 ∉ S ∧ e.2 ∈ S }

/-- Cardinality formula for `cutInDeg`. -/
theorem cutInDeg_eq_ncard (D : Digraph V) (S : Finset V) :
    cutInDeg D S = Set.ncard { e : V × V | D.Adj e.1 e.2 ∧ e.1 ∉ S ∧ e.2 ∈ S } := by rfl

/-- Finset formula for `cutInDeg` on a finite vertex type. -/
theorem cutInDeg_eq_card_filter [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    [DecidableEq V] (S : Finset V) :
    cutInDeg D S = (Finset.univ.filter fun e : V × V ↦ D.Adj e.1 e.2 ∧ e.1 ∉ S ∧ e.2 ∈ S).card := by
  rw [cutInDeg_eq_ncard, ← Set.ncard_coe_finset]
  congr 1
  ext ⟨u, v⟩
  simp

/-- Submodularity of directed cut in-degree: `δ⁻(S ∩ T) + δ⁻(S ∪ T) ≤ δ⁻(S) + δ⁻(T)`. -/
theorem cutInDeg_inter_add_union_le [Finite V] [DecidableEq V] (D : Digraph V) (S T : Finset V) :
    cutInDeg D (S ∩ T) + cutInDeg D (S ∪ T) ≤ cutInDeg D S + cutInDeg D T := by
  classical
  let _ := Fintype.ofFinite V
  simp only [cutInDeg_eq_card_filter, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  rcases e with ⟨x, y⟩
  by_cases hxy : D.Adj x y <;> by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T <;>
    by_cases hyS : y ∈ S <;> by_cases hyT : y ∈ T <;> simp [hxy, hxS, hxT, hyS, hyT]

/-- Deleting a set of arcs `A` whose heads all avoid `S` leaves `cutInDeg D S` unchanged. -/
theorem cutInDeg_deleteEdges_of_heads_notMem (D : Digraph V) {A : Set (V × V)}
    {S : Finset V} (hA : ∀ e ∈ A, e.2 ∉ S) :
    cutInDeg (deleteEdges D A) S = cutInDeg D S := by
  simp only [cutInDeg_eq_ncard]
  congr 1
  ext ⟨u, v⟩
  simp only [Set.mem_ofPred_eq, deleteEdges_adj]
  constructor
  · rintro ⟨⟨huv, _⟩, hu, hv⟩
    exact ⟨huv, hu, hv⟩
  · rintro ⟨huv, hu, hv⟩
    exact ⟨⟨huv, fun hmem ↦ hA (u, v) hmem hv⟩, hu, hv⟩

/-- Deleting a single arc `e` reduces `cutInDeg D S` by at most `1`. -/
theorem cutInDeg_le_deleteEdge_add_one [Finite V] (D : Digraph V) (e : V × V) (S : Finset V) :
    cutInDeg D S ≤ cutInDeg (deleteEdge D e) S + 1 := by
  classical
  let _ := Fintype.ofFinite V
  simp only [cutInDeg_eq_card_filter]
  let E₁ := Finset.univ.filter fun p : V × V ↦ D.Adj p.1 p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S
  let E₂ := Finset.univ.filter fun p : V × V ↦ (deleteEdge D e).Adj p.1 p.2 ∧ p.1 ∉ S ∧ p.2 ∈ S
  have hsub : E₁ ⊆ insert e E₂ := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨_, hp1, hp2, hp3⟩
    by_cases hpe : p = e
    · exact hpe ▸ Finset.mem_insert_self e E₂
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (deleteEdge_adj D e p.1 p.2).mpr ⟨hp1, hpe⟩, hp2, hp3⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

/-- Deleting an arc `e` that does not enter `S` does not decrease `cutInDeg D S`. -/
theorem cutInDeg_le_deleteEdge_of_not_entering [Finite V] (D : Digraph V) {e : V × V}
    {S : Finset V} (he : ¬ (e.1 ∉ S ∧ e.2 ∈ S)) :
    cutInDeg D S ≤ cutInDeg (deleteEdge D e) S := by
  classical
  let _ := Fintype.ofFinite V
  simp only [cutInDeg_eq_card_filter]
  refine Finset.card_le_card fun p hp ↦ ?_
  rcases Finset.mem_filter.mp hp with ⟨_, hp1, hp2, hp3⟩
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (deleteEdge_adj D e p.1 p.2).mpr ⟨hp1, fun hpe ↦ he (hpe ▸ ⟨hp2, hp3⟩)⟩, hp2, hp3⟩

/-- Adding a new arc `e` to a deleted set `A` equals deleting `e` from `deleteEdges D A`. -/
theorem deleteEdges_insert_eq (D : Digraph V) (e : V × V) (A : Set (V × V)) :
    deleteEdges D (insert e A) = deleteEdge (deleteEdges D A) e := by
  ext u v
  simp only [deleteEdges_adj, deleteEdge_adj, Set.mem_insert_iff, not_or]
  tauto

/-- Every `k`-edge-connected finite digraph has `k ≤ cutInDeg D S` for every nonempty proper
subset `S` avoiding a root `r`. -/
theorem k_le_cutInDeg_of_isKEdgeConnected [Finite V] {D : Digraph V} {k : ℕ}
    (hk : IsKEdgeConnected D k) {r : V} {S : Finset V} (hSne : S.Nonempty) (hr : r ∉ S) :
    k ≤ cutInDeg D S := by
  classical
  let _ := Fintype.ofFinite V
  by_contra hlt
  push Not at hlt
  let L : Finset (V × V) :=
    Finset.univ.filter fun e : V × V ↦ D.Adj e.1 e.2 ∧ e.1 ∉ S ∧ e.2 ∈ S
  have hLcard : L.card < k := by
    rw [cutInDeg_eq_card_filter] at hlt
    exact hlt
  have hsc := (isKEdgeConnected_iff_deleteEdges D k).mp hk L hLcard
  obtain ⟨w, hwS⟩ := hSne
  have hreach : ReflTransGen (deleteEdges D (L : Set (V × V))).Adj r w :=
    (isStronglyConnected_iff _).mp hsc r w
  have hstay : ∀ {x y : V}, ReflTransGen (deleteEdges D (L : Set (V × V))).Adj x y →
      x ∉ S → y ∉ S := by
    intro x y hxy hx
    induction hxy with
    | refl => exact hx
    | @tail a b _ hab ih =>
      intro hbS
      rcases (deleteEdges_adj D (L : Set (V × V)) a b).mp hab with ⟨habD, habL⟩
      apply habL
      simp only [Finset.mem_coe, L, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨habD, ih, hbS⟩
  exact hstay hreach hr hwS

/-- Every vertex is reachable from `r` in `D` iff every nonempty vertex set `S` avoiding `r` has
`1 ≤ cutInDeg D S`. -/
theorem forall_reachable_from_iff_one_le_cutInDeg [Finite V] (D : Digraph V) (r : V) :
    (∀ v : V, ReflTransGen D.Adj r v) ↔
      ∀ S : Finset V, S.Nonempty → r ∉ S → 1 ≤ cutInDeg D S := by
  classical
  let _ := Fintype.ofFinite V
  constructor
  · intro hall S ⟨w, hwS⟩ hr
    have hreach := hall w
    have hcross : ∀ {x y : V}, ReflTransGen D.Adj x y → x ∉ S → y ∈ S →
        ∃ a b : V, D.Adj a b ∧ a ∉ S ∧ b ∈ S := by
      intro x y hxy hx hy
      induction hxy with
      | refl => exact (hx hy).elim
      | @tail a b _ hab ih =>
        by_cases haS : a ∈ S
        · exact ih haS
        · exact ⟨a, b, hab, haS, hy⟩
    obtain ⟨a, b, hab, ha, hb⟩ := hcross hreach hr hwS
    rw [cutInDeg_eq_ncard]
    exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨(a, b), hab, ha, hb⟩
  · intro hcut v
    let X : Finset V := Finset.univ.filter fun u : V ↦ ReflTransGen D.Adj r u
    by_contra hv
    have hvX : v ∉ X := by simp [X, hv]
    let S : Finset V := Finset.univ \ X
    have hvS : v ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvX⟩
    have hrS : r ∉ S := by simp [S, X, ReflTransGen.refl]
    have hpos := hcut S ⟨v, hvS⟩ hrS
    rw [cutInDeg_eq_ncard] at hpos
    obtain ⟨⟨a, b⟩, hab, haS, hbS⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    have haX : a ∈ X := by
      by_contra ha
      exact haS (Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, ha⟩)
    have hbX : b ∉ X := (Finset.mem_sdiff.mp hbS).2
    have hreach_a : ReflTransGen D.Adj r a := (Finset.mem_filter.mp haX).2
    exact hbX (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hreach_a.tail hab⟩)

end CutInDegree

section ArborescencesAndLovaszPeeling

variable {V : Type u}

/-- A partial out-arborescence of `D` rooted at `r` spanning `R ⊆ V`: `r ∈ R`, all arcs of `A` lie
in `D` with endpoints in `R`, `A.card + 1 = R.card`, and every vertex in `R` is reachable from `r`
along `A`. -/
def IsPartialOutArborescence (D : Digraph V) (r : V) (R : Finset V) (A : Finset (V × V)) : Prop :=
  r ∈ R ∧ (∀ e ∈ A, D.Adj e.1 e.2 ∧ e.1 ∈ R ∧ e.2 ∈ R) ∧
    A.card + 1 = R.card ∧ ∀ v ∈ R, ReflTransGen (fun x y ↦ (x, y) ∈ A) r v

/-- Characterization of `IsPartialOutArborescence`. -/
theorem isPartialOutArborescence_iff (D : Digraph V) (r : V) (R : Finset V) (A : Finset (V × V)) :
    IsPartialOutArborescence D r R A ↔
      r ∈ R ∧ (∀ e ∈ A, D.Adj e.1 e.2 ∧ e.1 ∈ R ∧ e.2 ∈ R) ∧
        A.card + 1 = R.card ∧ ∀ v ∈ R, ReflTransGen (fun x y ↦ (x, y) ∈ A) r v := by
  rfl

/-- A spanning out-arborescence of `D` rooted at `r` on finite `V`. -/
def IsSpanningOutArborescence [Fintype V] (D : Digraph V) (r : V) (A : Finset (V × V)) : Prop :=
  IsPartialOutArborescence D r Finset.univ A

/-- Characterization of `IsSpanningOutArborescence`. -/
theorem isSpanningOutArborescence_iff [Fintype V] (D : Digraph V) (r : V) (A : Finset (V × V)) :
    IsSpanningOutArborescence D r A ↔ IsPartialOutArborescence D r Finset.univ A := by
  rfl

/-- Extending a partial out-arborescence by an arc `(u, v)` from `u ∈ R` to `v ∉ R`. -/
theorem IsPartialOutArborescence.insert_arc [DecidableEq V] {D : Digraph V} {r : V}
    {R : Finset V} {A : Finset (V × V)} (hF : IsPartialOutArborescence D r R A)
    {u v : V} (hu : u ∈ R) (hv : v ∉ R) (huv : D.Adj u v) :
    IsPartialOutArborescence D r (insert v R) (insert (u, v) A) := by
  rcases (isPartialOutArborescence_iff _ _ _ _).mp hF with ⟨hrR, hA, hcard, hreach⟩
  have hnotA : (u, v) ∉ A := fun hmem ↦ hv (hA (u, v) hmem).2.2
  rw [isPartialOutArborescence_iff]
  refine ⟨Finset.mem_insert_of_mem hrR, ?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact ⟨huv, Finset.mem_insert_of_mem hu, Finset.mem_insert_self v R⟩
    · rcases hA e he' with ⟨h1, h2, h3⟩
      exact ⟨h1, Finset.mem_insert_of_mem h2, Finset.mem_insert_of_mem h3⟩
  · rw [Finset.card_insert_of_notMem hnotA, Finset.card_insert_of_notMem hv]
    omega
  · intro w hw
    rcases Finset.mem_insert.mp hw with hwv | hwR
    · subst hwv
      have hru : ReflTransGen (fun x y ↦ (x, y) ∈ A) r u := hreach u hu
      have hru' : ReflTransGen (fun x y ↦ (x, y) ∈ insert (u, w) A) r u :=
        ReflTransGen.mono (fun _ _ h ↦ Finset.mem_insert_of_mem h) r u hru
      exact hru'.tail (Finset.mem_insert_self _ _)
    · exact ReflTransGen.mono (fun _ _ h ↦ Finset.mem_insert_of_mem h) r w (hreach w hwR)

/-- **Lovász's Peeling Step (1976)**: Given `D` with `cutInDeg D S ≥ k` for all nonempty
`S ⊆ V \ {r}`, and a proper partial out-arborescence `(R, A)` rooted at `r` whose deletion leaves
`cutInDeg ≥ k - 1`, there exists an arc `(u, v)` from `R` to `V \ R` whose deletion from `D \ A`
still preserves `cutInDeg ≥ k - 1` for all nonempty `S ⊆ V \ {r}`. -/
theorem exists_peel_step [Finite V] {D : Digraph V} {r : V} {k : ℕ} (hk : 1 ≤ k)
    (hD : ∀ S : Finset V, S.Nonempty → r ∉ S → k ≤ cutInDeg D S)
    {R : Finset V} {A : Finset (V × V)}
    (hF : IsPartialOutArborescence D r R A)
    (hinv : ∀ S : Finset V, S.Nonempty → r ∉ S →
      k - 1 ≤ cutInDeg (deleteEdges D (A : Set (V × V))) S)
    (hproper : ∃ w : V, w ∉ R) :
    ∃ u v : V, u ∈ R ∧ v ∉ R ∧ D.Adj u v ∧
      ∀ S : Finset V, S.Nonempty → r ∉ S →
        k - 1 ≤ cutInDeg (deleteEdges D ((insert (u, v) (A : Set (V × V))))) S := by
  classical
  let _ := Fintype.ofFinite V
  rcases (isPartialOutArborescence_iff _ _ _ _).mp hF with ⟨hrR, hA, _, _⟩
  let D' : Digraph V := deleteEdges D (A : Set (V × V))
  have hD'_eq_disj : ∀ S : Finset V, Disjoint S R → cutInDeg D' S = cutInDeg D S := by
    intro S hdisj
    apply cutInDeg_deleteEdges_of_heads_notMem
    intro e he
    have heR : e.2 ∈ R := (hA e (Finset.mem_coe.mp he)).2.2
    exact Finset.disjoint_right.mp hdisj heR
  -- A crossing tight set `T` has `r ∉ T`, `T ∩ R` and `T \ R` nonempty, `cutInDeg D' T = k - 1`.
  let CrossTight (T : Finset V) : Prop :=
    r ∉ T ∧ (T ∩ R).Nonempty ∧ (T \ R).Nonempty ∧ cutInDeg D' T = k - 1
  by_cases hcross : ∃ T : Finset V, CrossTight T
  · -- Case 2: pick a cardinality-minimal crossing tight set `T`.
    let Cset : Finset (Finset V) := Finset.univ.filter CrossTight
    have hCne : Cset.Nonempty := by
      obtain ⟨T, hT⟩ := hcross
      exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩⟩
    obtain ⟨T, hTC, hTmin⟩ := Cset.exists_min_image Finset.card hCne
    rcases (Finset.mem_filter.mp hTC).2 with ⟨hrT, hTR_ne, hTdiff_ne, hTtight⟩
    -- Compare `cutInDeg D' (T \ R) ≥ k` with `cutInDeg D' T = k - 1` to find `(u, v)` from
    -- `T ∩ R` to `T \ R`.
    have hdiff_ge : k ≤ cutInDeg D' (T \ R) := by
      rw [hD'_eq_disj (T \ R) Finset.sdiff_disjoint]
      exact hD (T \ R) hTdiff_ne fun h ↦ hrT (Finset.mem_sdiff.mp h).1
    have hex_arc : ∃ u v : V, u ∈ T ∩ R ∧ v ∈ T \ R ∧ D'.Adj u v := by
      by_contra hno
      push Not at hno
      have hle : cutInDeg D' (T \ R) ≤ cutInDeg D' T := by
        simp only [cutInDeg_eq_card_filter]
        refine Finset.card_le_card fun p hp ↦ ?_
        rcases Finset.mem_filter.mp hp with ⟨_, hp1, hp2, hp3⟩
        have hpT : p.2 ∈ T := (Finset.mem_sdiff.mp hp3).1
        have hp1_notT : p.1 ∉ T := by
          intro hp1T
          have hp1R : p.1 ∈ R := by
            by_contra hp1notR
            exact hp2 (Finset.mem_sdiff.mpr ⟨hp1T, hp1notR⟩)
          exact hno p.1 p.2 (Finset.mem_inter.mpr ⟨hp1T, hp1R⟩) hp3 hp1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, hp1_notT, hpT⟩
      omega
    obtain ⟨u, v, huTR, hvdiff, huvD'⟩ := hex_arc
    have huR : u ∈ R := (Finset.mem_inter.mp huTR).2
    have huT : u ∈ T := (Finset.mem_inter.mp huTR).1
    have hvT : v ∈ T := (Finset.mem_sdiff.mp hvdiff).1
    have hvR : v ∉ R := (Finset.mem_sdiff.mp hvdiff).2
    have huvD : D.Adj u v := ((deleteEdges_adj D (A : Set (V × V)) u v).mp huvD').1
    refine ⟨u, v, huR, hvR, huvD, fun S hSne hrS ↦ ?_⟩
    rw [deleteEdges_insert_eq]
    have hinv_S : k - 1 ≤ cutInDeg D' S := hinv S hSne hrS
    by_cases hcut : u ∉ S ∧ v ∈ S
    · by_cases hSk : k ≤ cutInDeg D' S
      · have hdel := cutInDeg_le_deleteEdge_add_one D' (u, v) S
        change k - 1 ≤ cutInDeg (deleteEdge D' (u, v)) S
        omega
      · have hStight : cutInDeg D' S = k - 1 := by omega
        have hsubmod := cutInDeg_inter_add_union_le D' S T
        have hST_ne : (S ∩ T).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨hcut.2, hvT⟩⟩
        have hST_nr : r ∉ S ∩ T := fun h ↦ hrS (Finset.mem_inter.mp h).1
        have hSU_ne : (S ∪ T).Nonempty := ⟨v, Finset.mem_union_left _ hcut.2⟩
        have hSU_nr : r ∉ S ∪ T := fun h ↦ (Finset.mem_union.mp h).elim hrS hrT
        have hST_ge : k - 1 ≤ cutInDeg D' (S ∩ T) := hinv (S ∩ T) hST_ne hST_nr
        have hSU_ge : k - 1 ≤ cutInDeg D' (S ∪ T) := hinv (S ∪ T) hSU_ne hSU_nr
        have hST_tight : cutInDeg D' (S ∩ T) = k - 1 := by omega
        have hST_interR : ((S ∩ T) ∩ R).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hdisj : Disjoint (S ∩ T) R := Finset.disjoint_iff_inter_eq_empty.mpr hemp
          have hge_k := hD (S ∩ T) hST_ne hST_nr
          rw [hD'_eq_disj (S ∩ T) hdisj] at hST_tight
          omega
        have hST_diffR : ((S ∩ T) \ R).Nonempty :=
          ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hcut.2, hvT⟩, hvR⟩⟩
        have hST_mem : S ∩ T ∈ Cset := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hST_nr, hST_interR, hST_diffR, hST_tight⟩
        have hcard_le : T.card ≤ (S ∩ T).card := hTmin (S ∩ T) hST_mem
        have hcard_lt : (S ∩ T).card < T.card := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset Finset.inter_subset_right]
          exact ⟨u, huT, fun h ↦ hcut.1 (Finset.mem_inter.mp h).1⟩
        omega
    · exact hinv_S.trans (cutInDeg_le_deleteEdge_of_not_entering D' hcut)
  · -- Case 1: no crossing tight set exists, so ANY arc leaving `R` works!
    obtain ⟨w, hwR⟩ := hproper
    let Rc : Finset V := Finset.univ \ R
    have hwRc : w ∈ Rc := Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwR⟩
    have hrRc : r ∉ Rc := fun h ↦ (Finset.mem_sdiff.mp h).2 hrR
    have hpos : 1 ≤ cutInDeg D Rc := hk.trans (hD Rc ⟨w, hwRc⟩ hrRc)
    rw [cutInDeg_eq_ncard] at hpos
    obtain ⟨⟨u, v⟩, huvD, huRc, hvRc⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    have huR : u ∈ R := by
      by_contra h
      exact huRc (Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, h⟩)
    have hvR : v ∉ R := (Finset.mem_sdiff.mp hvRc).2
    refine ⟨u, v, huR, hvR, huvD, fun S hSne hrS ↦ ?_⟩
    rw [deleteEdges_insert_eq]
    have hinv_S : k - 1 ≤ cutInDeg D' S := hinv S hSne hrS
    by_cases hcut : u ∉ S ∧ v ∈ S
    · by_cases hSk : k ≤ cutInDeg D' S
      · have hdel := cutInDeg_le_deleteEdge_add_one D' (u, v) S
        change k - 1 ≤ cutInDeg (deleteEdge D' (u, v)) S
        omega
      · exfalso
        have hStight : cutInDeg D' S = k - 1 := by omega
        have hSR_ne : (S ∩ R).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hdisj : Disjoint S R := Finset.disjoint_iff_inter_eq_empty.mpr hemp
          have hge_k := hD S hSne hrS
          rw [hD'_eq_disj S hdisj] at hStight
          omega
        have hSdiff_ne : (S \ R).Nonempty := ⟨v, Finset.mem_sdiff.mpr ⟨hcut.2, hvR⟩⟩
        exact hcross ⟨S, hrS, hSR_ne, hSdiff_ne, hStight⟩
    · exact hinv_S.trans (cutInDeg_le_deleteEdge_of_not_entering D' hcut)

/-- Peeling one complete spanning out-arborescence rooted at `r` from a digraph with
`cutInDeg D S ≥ k` (`k ≥ 1`), leaving `cutInDeg (D \ A) S ≥ k - 1`. -/
theorem exists_peel_one_outArborescence [Fintype V] {D : Digraph V} {r : V} {k : ℕ} (hk : 1 ≤ k)
    (hD : ∀ S : Finset V, S.Nonempty → r ∉ S → k ≤ cutInDeg D S) :
    ∃ A : Finset (V × V), IsSpanningOutArborescence D r A ∧
      ∀ S : Finset V, S.Nonempty → r ∉ S →
        k - 1 ≤ cutInDeg (deleteEdges D (A : Set (V × V))) S := by
  classical
  suffices ∀ m : ℕ, ∀ (R : Finset V) (A : Finset (V × V)),
      Fintype.card V - R.card = m →
      IsPartialOutArborescence D r R A →
      (∀ S : Finset V, S.Nonempty → r ∉ S →
        k - 1 ≤ cutInDeg (deleteEdges D (A : Set (V × V))) S) →
      ∃ A' : Finset (V × V), IsSpanningOutArborescence D r A' ∧
        ∀ S : Finset V, S.Nonempty → r ∉ S →
          k - 1 ≤ cutInDeg (deleteEdges D (A' : Set (V × V))) S by
    have hinit : IsPartialOutArborescence D r {r} ∅ := by
      rw [isPartialOutArborescence_iff]
      refine ⟨Finset.mem_singleton_self r, by simp, by simp, fun v hv ↦ ?_⟩
      rw [Finset.mem_singleton.mp hv]
    exact this (Fintype.card V - ({r} : Finset V).card) {r} ∅ rfl hinit
      (fun S hSne hrS ↦ by
        rw [Finset.coe_empty, deleteEdges_empty]
        exact (Nat.sub_le k 1).trans (hD S hSne hrS))
  intro m
  induction m with
  | zero =>
    intro R A hm hF hinv
    have hRuniv : R = Finset.univ := by
      apply Finset.eq_univ_of_card
      have hle : R.card ≤ Fintype.card V := Finset.card_le_univ R
      omega
    subst hRuniv
    exact ⟨A, hF, hinv⟩
  | succ m ih =>
    intro R A hm hF hinv
    have hRlt : R.card < Fintype.card V := by
      have hle : R.card ≤ Fintype.card V := Finset.card_le_univ R
      omega
    have hproper : ∃ w : V, w ∉ R := by
      by_contra hall
      push Not at hall
      have hRuniv : R = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      rw [hRuniv, Finset.card_univ] at hRlt
      exact lt_irrefl _ hRlt
    obtain ⟨u, v, huR, hvR, huv, hinv'⟩ := exists_peel_step hk hD hF hinv hproper
    have hF' : IsPartialOutArborescence D r (insert v R) (insert (u, v) A) :=
      hF.insert_arc huR hvR huv
    have hm' : Fintype.card V - (insert v R).card = m := by
      rw [Finset.card_insert_of_notMem hvR]
      omega
    exact ih (insert v R) (insert (u, v) A) hm' hF' (by simpa only [Finset.coe_insert] using hinv')

/-- **Edmonds' Disjoint Branchings Theorem (1972/1973)**: If every nonempty vertex set `S ⊆ V \ {r}`
has `k ≤ cutInDeg D S`, then `D` contains `k` pairwise arc-disjoint spanning out-arborescences
rooted at `r`. -/
theorem exists_arcDisjoint_outArborescences [Fintype V] (D : Digraph V) (r : V) :
    ∀ k : ℕ,
      (∀ S : Finset V, S.Nonempty → r ∉ S → k ≤ cutInDeg D S) →
      ∃ T : Fin k → Finset (V × V),
        (∀ i : Fin k, IsSpanningOutArborescence D r (T i)) ∧
        Pairwise fun i j : Fin k ↦ Disjoint (T i) (T j) := by
  classical
  intro k
  induction k generalizing D with
  | zero =>
    intro _
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | succ k ih =>
    intro hD
    obtain ⟨A, hA, hrem⟩ := exists_peel_one_outArborescence (Nat.succ_pos k) hD
    have hrem' : ∀ S : Finset V, S.Nonempty → r ∉ S →
        k ≤ cutInDeg (deleteEdges D (A : Set (V × V))) S := by
      simpa only [Nat.succ_sub_one] using hrem
    obtain ⟨T, hT, hdisj⟩ := ih (deleteEdges D (A : Set (V × V))) hrem'
    let T' : Fin (k + 1) → Finset (V × V) := Fin.cons A T
    refine ⟨T', ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ ?_ i
      · exact hA
      · intro j
        rcases (isPartialOutArborescence_iff _ _ _ _).mp (hT j) with ⟨hr, hTj, hcard, hreach⟩
        rw [IsSpanningOutArborescence, isPartialOutArborescence_iff]
        exact ⟨hr, fun e he ↦
          ⟨((deleteEdges_adj D (A : Set (V × V)) e.1 e.2).mp (hTj e he).1).1, (hTj e he).2⟩,
          hcard, hreach⟩
    · intro i j hij
      refine Fin.cases (motive := fun i ↦ ∀ j, i ≠ j → Disjoint (T' i) (T' j)) ?_ ?_ i j hij
      · intro j hj
        refine Fin.cases ?_ ?_ j hj
        · intro h; exact (h rfl).elim
        · intro j' _
          simp only [T', Fin.cons_zero, Fin.cons_succ]
          rw [Finset.disjoint_left]
          intro e heA heT
          have hadj := ((isPartialOutArborescence_iff _ _ _ _).mp (hT j')).2.1 e heT |>.1
          exact ((deleteEdges_adj D (A : Set (V × V)) e.1 e.2).mp hadj).2 (Finset.mem_coe.mpr heA)
      · intro i' j hj
        refine Fin.cases ?_ ?_ j hj
        · intro _
          simp only [T', Fin.cons_zero, Fin.cons_succ]
          rw [Finset.disjoint_right]
          intro e heA heT
          have hadj := ((isPartialOutArborescence_iff _ _ _ _).mp (hT i')).2.1 e heT |>.1
          exact ((deleteEdges_adj D (A : Set (V × V)) e.1 e.2).mp hadj).2 (Finset.mem_coe.mpr heA)
        · intro j' hij'
          simp only [T', Fin.cons_succ]
          exact hdisj fun h ↦ hij' (congrArg Fin.succ h)

end ArborescencesAndLovaszPeeling

section EdmondsMaderBound

variable {V : Type u}

/-- Reversing all arcs of a digraph `D`. -/
def reverseDigraph (D : Digraph V) : Digraph V where
  Adj u v := D.Adj v u

/-- Adjacency in `reverseDigraph`. -/
@[simp]
theorem reverseDigraph_adj (D : Digraph V) (u v : V) :
    (reverseDigraph D).Adj u v ↔ D.Adj v u := Iff.rfl

/-- `reverseDigraph` preserves `k`-edge-connectedness. -/
theorem isKEdgeConnected_reverse {D : Digraph V} {k : ℕ} (hk : IsKEdgeConnected D k) :
    IsKEdgeConnected (reverseDigraph D) k := by
  classical
  rw [isKEdgeConnected_iff_deleteEdges] at hk ⊢
  intro L hL
  rw [isStronglyConnected_iff]
  intro s t
  let L' : Finset (V × V) := L.image Prod.swap
  have hL' : L'.card < k := (Finset.card_image_le).trans_lt hL
  have hsc := (isStronglyConnected_iff _).mp (hk L' hL') t s
  induction hsc with
  | refl => exact ReflTransGen.refl
  | @tail a b _ hab ih =>
    rcases (deleteEdges_adj D (L' : Set (V × V)) a b).mp hab with ⟨habD, habL'⟩
    have hstep : (deleteEdges (reverseDigraph D) (L : Set (V × V))).Adj b a := by
      rw [deleteEdges_adj]
      refine ⟨habD, fun hmem ↦ habL' ?_⟩
      simp only [Finset.mem_coe, L', Finset.mem_image]
      exact ⟨(b, a), hmem, rfl⟩
    exact ReflTransGen.head hstep ih

/-- **Edmonds–Mader Minimal `k`-Edge-Connected Digraph Bound** (Edmonds 1972, Mader 1985,
Cheriyan–Thurimella 2000): Every minimal `k`-edge-connected spanning subgraph `H` on `n` vertices
has at most `2 * k * (n - 1)` arcs. -/
theorem arcCount_le_two_mul_k_mul_card_sub_one_of_isMinimalKEdgeConnected [Fintype V]
    {G H : Digraph V} {k : ℕ} (hmin : IsMinimalKEdgeConnectedSubgraph G H k) :
    arcCount H ≤ 2 * k * (Fintype.card V - 1) := by
  classical
  by_cases hne : Nonempty V
  · obtain ⟨r⟩ := hne
    have hH_k : IsKEdgeConnected H k := hmin.isKEdgeConnected
    have hHrev_k : IsKEdgeConnected (reverseDigraph H) k := isKEdgeConnected_reverse hH_k
    obtain ⟨Tplus, hTplus, hdisj_plus⟩ := exists_arcDisjoint_outArborescences H r k
      fun S hSne hrS ↦ k_le_cutInDeg_of_isKEdgeConnected hH_k hSne hrS
    obtain ⟨Tminus, hTminus, hdisj_minus⟩ :=
      exists_arcDisjoint_outArborescences (reverseDigraph H) r k
        fun S hSne hrS ↦ k_le_cutInDeg_of_isKEdgeConnected hHrev_k hSne hrS
    let TminusRev : Fin k → Finset (V × V) := fun i ↦ (Tminus i).image Prod.swap
    let U' : Finset (V × V) :=
      (Finset.univ.biUnion Tplus) ∪ (Finset.univ.biUnion TminusRev)
    let H' : Digraph V := { Adj := fun u v ↦ (u, v) ∈ U' }
    have hH'_le : H' ≤ H := by
      intro u v huv
      rcases Finset.mem_union.mp huv with h1 | h2
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h1
        exact ((isPartialOutArborescence_iff _ _ _ _).mp (hTplus i)).2.1 (u, v) hi |>.1
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp hi
        have hadj := ((isPartialOutArborescence_iff _ _ _ _).mp (hTminus i)).2.1 (a, b) hab |>.1
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hadj
    -- Show `H'` is `k`-edge-connected by pigeonhole on the `k` out- and `k` in-arborescences.
    have hH'_k : IsKEdgeConnected H' k := by
      rw [isKEdgeConnected_iff_deleteEdges]
      intro L hL
      rw [isStronglyConnected_iff]
      intro s t
      -- Find an out-arborescence `Tplus j` disjoint from `L`.
      have hex_plus : ∃ j : Fin k, Disjoint (Tplus j) L := by
        by_contra hall
        push Not at hall
        have hpick : ∀ j : Fin k, ∃ e : V × V, e ∈ Tplus j ∧ e ∈ L := by
          intro j
          have hnd := hall j
          rw [Finset.not_disjoint_iff] at hnd
          exact hnd
        let f : Fin k → V × V := fun j ↦ (hpick j).choose
        have hf_mem : ∀ j : Fin k, f j ∈ L := fun j ↦ (hpick j).choose_spec.2
        have hf_inj : Function.Injective f := by
          intro i j hij
          by_contra hne_ij
          have hi : f i ∈ Tplus i := (hpick i).choose_spec.1
          have hj : f i ∈ Tplus j := hij ▸ (hpick j).choose_spec.1
          exact Finset.disjoint_left.mp (hdisj_plus hne_ij) hi hj
        have hle : k ≤ L.card := by
          have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin k)))
            f (fun j _ ↦ hf_mem j) (fun i _ j _ h ↦ hf_inj h)
          simpa using this
        omega
      -- Find an in-arborescence `TminusRev i` disjoint from `L`.
      have hex_minus : ∃ i : Fin k, Disjoint (TminusRev i) L := by
        by_contra hall
        push Not at hall
        have hpick : ∀ i : Fin k, ∃ e : V × V, e ∈ TminusRev i ∧ e ∈ L := by
          intro i
          have hnd := hall i
          rw [Finset.not_disjoint_iff] at hnd
          exact hnd
        let f : Fin k → V × V := fun i ↦ (hpick i).choose
        have hf_mem : ∀ i : Fin k, f i ∈ L := fun i ↦ (hpick i).choose_spec.2
        have hf_inj : Function.Injective f := by
          intro i j hij
          by_contra hne_ij
          have hi : f i ∈ TminusRev i := (hpick i).choose_spec.1
          have hj : f i ∈ TminusRev j := hij ▸ (hpick j).choose_spec.1
          obtain ⟨p₁, hp₁, h1⟩ := Finset.mem_image.mp hi
          obtain ⟨p₂, hp₂, h2⟩ := Finset.mem_image.mp hj
          have hp_eq : p₁ = p₂ := Prod.swap_injective (h1.trans h2.symm)
          exact Finset.disjoint_left.mp (hdisj_minus hne_ij) hp₁ (hp_eq ▸ hp₂)
        have hle : k ≤ L.card := by
          have := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin k)))
            f (fun i _ ↦ hf_mem i) (fun i _ j _ h ↦ hf_inj h)
          simpa using this
        omega
      obtain ⟨j, hj_disj⟩ := hex_plus
      obtain ⟨i, hi_disj⟩ := hex_minus
      -- Walk `r ⇝ t` along `Tplus j`, which survives deletion of `L`.
      have hrt : ReflTransGen (deleteEdges H' (L : Set (V × V))).Adj r t := by
        have hreach :=
          ((isPartialOutArborescence_iff _ _ _ _).mp (hTplus j)).2.2.2 t (Finset.mem_univ t)
        refine ReflTransGen.mono (fun a b hab ↦ ?_) r t hreach
        rw [deleteEdges_adj]
        refine ⟨Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hab⟩), ?_⟩
        exact fun hmem ↦ Finset.disjoint_left.mp hj_disj hab (Finset.mem_coe.mp hmem)
      -- Walk `s ⇝ r` along reversed `Tminus i`, which survives deletion of `L`.
      have hsr : ReflTransGen (deleteEdges H' (L : Set (V × V))).Adj s r := by
        have hreach :=
          ((isPartialOutArborescence_iff _ _ _ _).mp (hTminus i)).2.2.2 s (Finset.mem_univ s)
        induction hreach with
        | refl => exact ReflTransGen.refl
        | @tail a b _ hab ih =>
          have hba : (b, a) ∈ TminusRev i := Finset.mem_image.mpr ⟨(a, b), hab, rfl⟩
          have hstep : (deleteEdges H' (L : Set (V × V))).Adj b a := by
            rw [deleteEdges_adj]
            refine ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hba⟩),
              ?_⟩
            exact fun hmem ↦ Finset.disjoint_left.mp hi_disj hba (Finset.mem_coe.mp hmem)
          exact ReflTransGen.head hstep ih
      exact hsr.trans hrt
    have hEq : H' = H := hmin.eq_of_le hH'_le hH'_k
    have harc_H' : arcCount H' = U'.card := by
      rw [arcCount_eq_card_filter]
      congr 1
      ext e
      simp [H']
    have hcard_plus : ∀ i : Fin k, (Tplus i).card = Fintype.card V - 1 := by
      intro i
      have h := ((isPartialOutArborescence_iff _ _ _ _).mp (hTplus i)).2.2.1
      rw [Finset.card_univ] at h
      omega
    have hcard_minus : ∀ i : Fin k, (TminusRev i).card ≤ Fintype.card V - 1 := by
      intro i
      have h := ((isPartialOutArborescence_iff _ _ _ _).mp (hTminus i)).2.2.1
      rw [Finset.card_univ] at h
      exact (Finset.card_image_le).trans (by omega)
    have hU'_le : U'.card ≤ 2 * k * (Fintype.card V - 1) := by
      have h1 : (Finset.univ.biUnion Tplus).card ≤ k * (Fintype.card V - 1) := by
        calc (Finset.univ.biUnion Tplus).card
            ≤ ∑ i : Fin k, (Tplus i).card := Finset.card_biUnion_le
          _ = ∑ _i : Fin k, (Fintype.card V - 1) := Finset.sum_congr rfl fun i _ ↦ hcard_plus i
          _ = k * (Fintype.card V - 1) := by simp
      have h2 : (Finset.univ.biUnion TminusRev).card ≤ k * (Fintype.card V - 1) := by
        calc (Finset.univ.biUnion TminusRev).card
            ≤ ∑ i : Fin k, (TminusRev i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i : Fin k, (Fintype.card V - 1) := Finset.sum_le_sum fun i _ ↦ hcard_minus i
          _ = k * (Fintype.card V - 1) := by simp
      calc U'.card ≤ (Finset.univ.biUnion Tplus).card + (Finset.univ.biUnion TminusRev).card :=
            Finset.card_union_le _ _
        _ ≤ k * (Fintype.card V - 1) + k * (Fintype.card V - 1) := Nat.add_le_add h1 h2
        _ = 2 * k * (Fintype.card V - 1) := by rw [← two_mul, mul_assoc]
    rw [← hEq, harc_H']
    exact hU'_le
  · rw [not_nonempty_iff] at hne
    rw [arcCount_eq_card_filter]
    have hempty : (Finset.univ.filter fun e : V × V ↦ H.Adj e.1 e.2) = ∅ := by
      ext ⟨u, _⟩
      exact isEmptyElim u
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le _

/-- **Edmonds–Mader Bound for `k = 2`** (used in Theorem 2.5 of `arXiv:2207.03401`): Every minimal
`2`-edge-connected spanning subgraph `H` of `G` has at most `4 * |V|` edges (in fact at most
`4 * (|V| - 1)`). -/
theorem arcCount_le_four_mul_card_of_isMinimalTwoEdgeConnected [Fintype V]
    {G H : Digraph V} (hmin : IsMinimalTwoEdgeConnectedSubgraph G H) :
    arcCount H ≤ 4 * Fintype.card V := by
  have h1 := arcCount_le_two_mul_k_mul_card_sub_one_of_isMinimalKEdgeConnected
    ((isMinimalTwoEdgeConnectedSubgraph_iff G H).mp hmin)
  have h2 : Fintype.card V - 1 ≤ Fintype.card V := Nat.sub_le _ _
  calc arcCount H ≤ 2 * 2 * (Fintype.card V - 1) := h1
    _ ≤ 4 * Fintype.card V := by omega

end EdmondsMaderBound

end Papers.arxiv_2207_03401
