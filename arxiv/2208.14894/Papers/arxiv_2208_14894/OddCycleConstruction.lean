module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronica Phan, "Quasiperfect graph",
   arXiv:2208.14894, https://arxiv.org/abs/2208.14894. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_14894.PerfectSubsumption
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Algebra.Group.Fin.Basic

/-!
# Quasiperfect Graphs Constructed from Odd Cycles

This module formalizes Subsection 3.2 of Veronica Phan, *"Quasiperfect graph"* (`arXiv:2208.14894`,
`main.tex`), constructing an infinite family of imperfect
quasiperfect graphs from odd cycles `cycleGraph n` (`n ≥ 5`, `Odd n`) by attaching pendant
triangles along a nonempty subset `K : Finset (Fin n)` of cycle edges:

1. **Graph construction (`oddCycleWithTriangles`)**:
   - `Papers.arxiv_2208_14894.oddCycleWithTriangles`: simple graph on `Fin n ⊕ ↥K` combining
     `cycleGraph n` on `Sum.inl` with new vertices `Sum.inr k` (`k : ↥K`) adjacent to
     `Sum.inl k.1` and `Sum.inl (k.1 + 1)`.
   - Full adjacency and decidability API (`oddCycleWithTriangles_def`,
     `oddCycleWithTriangles_adj_inl_inl`, `oddCycleWithTriangles_adj_inl_inr`,
     `oddCycleWithTriangles_adj_inr_inl`, `oddCycleWithTriangles_adj_inr_inr`,
     `instDecidableRelOddCycleWithTriangles`, and `oddCycleWithTrianglesInlEmbedding`).
2. **Imperfection, maximum cliques, and vertex-deletion chordality**:
   - `Papers.arxiv_2208_14894.not_isPerfect_oddCycleWithTriangles`: `oddCycleWithTriangles n K`
     is not Berge-perfect whenever `Odd n` and `5 ≤ n`.
   - `Papers.arxiv_2208_14894.isMaximumClique_oddCycleWithTriangles_iff`: for `5 ≤ n` and
     nonempty `K`, the maximum cliques are precisely the attached triangles
     `{.inr k, .inl k.1, .inl (k.1 + 1)}`.
   - `Papers.arxiv_2208_14894.isChordal_oddCycleWithTriangles_induce_compl_inl`: deleting any
     cycle vertex `.inl v₀` leaves a chordal induced subgraph.
3. **Prime independent sets, prime cliques, and quasiperfection**:
   - `Papers.arxiv_2208_14894.exists_isPrimeIndepSet_and_isAcyclic_oddCycleWithTriangles`:
     existence of a prime independent set `PI` whose complement induces an acyclic subgraph.
   - `Papers.arxiv_2208_14894.exists_isPrimeClique_oddCycleWithTriangles`: existence of a prime
     clique `PK` meeting `Sum.inl` when `K ≠ Finset.univ` and consisting of a single `Sum.inr`
     vertex when `K = Finset.univ`.
   - `Papers.arxiv_2208_14894.isQuasiperfect_oddCycleWithTriangles` and
     `Papers.arxiv_2208_14894.exists_isQuasiperfect_not_isPerfect`.

## Main declarations

- `Papers.arxiv_2208_14894.oddCycleWithTriangles`
- `Papers.arxiv_2208_14894.not_isPerfect_oddCycleWithTriangles`
- `Papers.arxiv_2208_14894.isMaximumClique_oddCycleWithTriangles_iff`
- `Papers.arxiv_2208_14894.isChordal_oddCycleWithTriangles_induce_compl_inl`
- `Papers.arxiv_2208_14894.exists_isPrimeIndepSet_and_isAcyclic_oddCycleWithTriangles`
- `Papers.arxiv_2208_14894.exists_isPrimeClique_oddCycleWithTriangles`
- `Papers.arxiv_2208_14894.isQuasiperfect_oddCycleWithTriangles`
- `Papers.arxiv_2208_14894.exists_isQuasiperfect_not_isPerfect`

## Source correspondence

- `main.tex` (Subsection 3.2, lines 63–74):
  - Construction of `G` from `C_n` (`n ≥ 5` odd) and `K = {k₁, …, k_o}`: `oddCycleWithTriangles`,
    `not_isPerfect_oddCycleWithTriangles`, `isMaximumClique_oddCycleWithTriangles_iff`,
    `isChordal_oddCycleWithTriangles_induce_compl_inl`.
  - Prime independent set `PI` and acyclicity of `G[V - PI]`:
    `exists_isPrimeIndepSet_and_isAcyclic_oddCycleWithTriangles`.
  - Prime clique `PK` and quasiperfection of `G`:
    `exists_isPrimeClique_oddCycleWithTriangles`, `isQuasiperfect_oddCycleWithTriangles`,
    `exists_isQuasiperfect_not_isPerfect`.

## Formalization Notes

- In `main.tex` (Subsection 3.2, line 64), `o ≥ 1` (`K.Nonempty`)
  is implicitly assumed so that attached triangles exist and maximum cliques have size `3` (when
  `K = ∅`, maximum cliques are cycle edges of size `2`).
- In line 66, the paper states that `PK = {w_{k₁}, v_{k₁}, v_{k₁+1}}` is always a prime clique;
  however, when `n = 5` and `K = {0}`, the unique maximum independent set is `{w₀, v₂, v₄}` of
  size `3`, so neither `v₀` nor `v₁` belongs to any maximum independent set, and when `K = V(C_n)`,
  the unique maximum independent set is `{w₀, …, w_{n-1}}` of size `n`, so `{w₀}` is a prime
  clique whereas `{w₀, v₀, v₁}` is not. Intersecting `{w_k, v_k, v_{k+1}}` with the union of
  all maximum independent sets (or taking `{v_{k+2}}` when no cycle vertex of any attached
  triangle lies in a maximum independent set, or `{w₀}` when `K = V(C_n)`) produces a valid prime
  clique in all cases.
- In line 72 (`o < n`), the iterative deletion rule for `P = {v_{k₁}, …, v_{k_o}}` is stated for
  three consecutive vertices `v_{l-1}, v_l, v_{l+1} ∈ P` with `v_l, v_{l-1}` non-adjacent;
  greedily selecting alternating vertices along the path obtained by opening `C_n` after an
  uncovered vertex `r₀ ∉ K` yields a valid prime independent set `PI` whose complement induces a
  forest.
-/

public section

namespace Papers.arxiv_2208_14894

open SimpleGraph
open scoped Fin.NatCast

section GraphConstruction

/-! ### Graph construction and adjacency API -/

/-- Simple graph on `Fin n ⊕ ↥K` obtained from the `n`-cycle `cycleGraph n` by attaching a new
vertex `.inr k` adjacent to `.inl k.1` and `.inl (k.1 + 1)` for each `k : ↥K`. -/
@[expose, nolint defsWithUnderscore]
def oddCycleWithTriangles (n : ℕ) (K : Finset (Fin n)) : SimpleGraph (Fin n ⊕ ↥K) where
  Adj x y := match x, y with
    | .inl i, .inl j => (cycleGraph n).Adj i j
    | .inl i, .inr k => let _ := k.1.neZero; i = k.1 ∨ i = k.1 + 1
    | .inr k, .inl i => let _ := k.1.neZero; i = k.1 ∨ i = k.1 + 1
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (i | k₁) (j | k₂) h
    · exact (cycleGraph n).symm.symm _ _ h
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (i | k) h
    · exact (cycleGraph n).loopless.irrefl i h
    · exact h⟩

/-- Definitional expansion of `oddCycleWithTriangles`. -/
lemma oddCycleWithTriangles_def (n : ℕ) (K : Finset (Fin n)) :
    oddCycleWithTriangles n K =
      { Adj := fun x y ↦ match x, y with
          | .inl i, .inl j => (cycleGraph n).Adj i j
          | .inl i, .inr k => let _ := k.1.neZero; i = k.1 ∨ i = k.1 + 1
          | .inr k, .inl i => let _ := k.1.neZero; i = k.1 ∨ i = k.1 + 1
          | .inr _, .inr _ => False
        symm := ⟨by
          rintro (i | k₁) (j | k₂) h
          · exact (cycleGraph n).symm.symm _ _ h
          · exact h
          · exact h
          · exact h⟩
        loopless := ⟨by
          rintro (i | k) h
          · exact (cycleGraph n).loopless.irrefl i h
          · exact h⟩ } :=
  rfl

/-- Adjacency between two cycle vertices `.inl i` and `.inl j` in `oddCycleWithTriangles n K`. -/
@[simp, grind =]
theorem oddCycleWithTriangles_adj_inl_inl {n : ℕ} {K : Finset (Fin n)} {i j : Fin n} :
    (oddCycleWithTriangles n K).Adj (.inl i) (.inl j) ↔ (cycleGraph n).Adj i j :=
  Iff.rfl

/-- Adjacency between a cycle vertex `.inl i` and an apex vertex `.inr k` in
`oddCycleWithTriangles n K`. -/
@[simp, grind =]
theorem oddCycleWithTriangles_adj_inl_inr {n : ℕ} [NeZero n] {K : Finset (Fin n)}
    {i : Fin n} {k : ↥K} :
    (oddCycleWithTriangles n K).Adj (.inl i) (.inr k) ↔ i = k.1 ∨ i = k.1 + 1 :=
  Iff.rfl

/-- Adjacency between an apex vertex `.inr k` and a cycle vertex `.inl i` in
`oddCycleWithTriangles n K`. -/
@[simp, grind =]
theorem oddCycleWithTriangles_adj_inr_inl {n : ℕ} [NeZero n] {K : Finset (Fin n)}
    {k : ↥K} {i : Fin n} :
    (oddCycleWithTriangles n K).Adj (.inr k) (.inl i) ↔ i = k.1 ∨ i = k.1 + 1 :=
  Iff.rfl

/-- Non-adjacency between any two apex vertices `.inr k₁` and `.inr k₂` in
`oddCycleWithTriangles n K`. -/
@[simp, grind =]
theorem oddCycleWithTriangles_adj_inr_inr {n : ℕ} {K : Finset (Fin n)} {k₁ k₂ : ↥K} :
    (oddCycleWithTriangles n K).Adj (.inr k₁) (.inr k₂) ↔ False :=
  Iff.rfl

/-- Decidable adjacency instance for `oddCycleWithTriangles`. -/
@[nolint defsWithUnderscore]
instance instDecidableRelOddCycleWithTriangles (n : ℕ) (K : Finset (Fin n)) :
    DecidableRel (oddCycleWithTriangles n K).Adj
  | .inl i, .inl j => inferInstanceAs (Decidable ((cycleGraph n).Adj i j))
  | .inl i, .inr k =>
      let _ := k.1.neZero
      inferInstanceAs (Decidable (i = k.1 ∨ i = k.1 + 1))
  | .inr k, .inl i =>
      let _ := k.1.neZero
      inferInstanceAs (Decidable (i = k.1 ∨ i = k.1 + 1))
  | .inr _, .inr _ => inferInstanceAs (Decidable False)

/-- Canonical induced graph embedding of `cycleGraph n` into `oddCycleWithTriangles n K` via
`Sum.inl`. -/
@[expose, nolint defsWithUnderscore]
def oddCycleWithTrianglesInlEmbedding (n : ℕ) (K : Finset (Fin n)) :
    cycleGraph n ↪g oddCycleWithTriangles n K where
  toFun := Sum.inl
  inj' := Sum.inl_injective
  map_rel_iff' := Iff.rfl

/-- Evaluation of `oddCycleWithTrianglesInlEmbedding` at a cycle vertex. -/
@[simp]
theorem oddCycleWithTrianglesInlEmbedding_apply (n : ℕ) (K : Finset (Fin n)) (i : Fin n) :
    oddCycleWithTrianglesInlEmbedding n K i = .inl i :=
  rfl

end GraphConstruction

section Imperfection

/-! ### Imperfection of `oddCycleWithTriangles` -/

private lemma fin_natCast_ne_zero {n k : ℕ} [NeZero n] (hk0 : 0 < k) (hkn : k < n) :
    (k : Fin n) ≠ 0 := by
  intro h
  have hv : ((k : Fin n)).val = (0 : Fin n).val := congrArg Fin.val h
  rw [Fin.val_natCast, Nat.mod_eq_of_lt hkn, Fin.val_zero] at hv
  omega

private lemma fin_add_one_ne_self {n : ℕ} [NeZero n] (hn2 : 2 ≤ n) (x : Fin n) : x + 1 ≠ x := by
  intro h
  have h1 : (1 : Fin n) = 0 := by
    calc (1 : Fin n) = (x + 1) - x := (add_sub_cancel_left x 1).symm
      _ = x - x := by rw [h]
      _ = 0 := sub_self x
  exact fin_natCast_ne_zero (k := 1) (by omega) (by omega) h1

private lemma fin_sub_one_ne_add_one {n : ℕ} [NeZero n] (hn3 : 3 ≤ n) (x : Fin n) :
    x - 1 ≠ x + 1 := by
  intro h
  have h2 : (1 + 1 : Fin n) = 0 := by
    calc (1 + 1 : Fin n) = ((x + 1) - x) + (x - (x - 1)) := by
          rw [add_sub_cancel_left, sub_sub_cancel]
      _ = (x + 1) - (x - 1) := sub_add_sub_cancel (x + 1) x (x - 1)
      _ = (x - 1) - (x - 1) := by rw [← h]
      _ = 0 := sub_self (x - 1)
  rw [one_add_one_eq_two] at h2
  exact fin_natCast_ne_zero (k := 2) (by omega) (by omega) h2

private lemma not_cycleGraph_adj_sub_one_add_one {n : ℕ} [NeZero n] (hn4 : 4 ≤ n) (x : Fin n) :
    ¬ (cycleGraph n).Adj (x - 1) (x + 1) := by
  intro hadj
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h1 | h2
  · rw [sub_add_cancel] at h1
    exact fin_add_one_ne_self (by omega) x h1
  · have h3 : (1 + 1 + 1 : Fin n) = 0 := by
      calc (1 + 1 + 1 : Fin n) = (x + (1 + 1) - x) + (x - (x - 1)) := by
            rw [add_sub_cancel_left, sub_sub_cancel, add_comm (1 + 1) 1]
        _ = (x + (1 + 1)) - (x - 1) := sub_add_sub_cancel (x + (1 + 1)) x (x - 1)
        _ = (x + 1 + 1) - (x - 1) := by rw [add_assoc]
        _ = (x - 1) - (x - 1) := by rw [← h2]
        _ = 0 := sub_self (x - 1)
    have h3' : ((3 : ℕ) : Fin n) = 0 := by
      rw [show (3 : ℕ) = 1 + 1 + 1 from rfl, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      exact h3
    exact fin_natCast_ne_zero (k := 3) (by omega) (by omega) h3'

private lemma cycleGraph_clique_card_le_two {n : ℕ} (hn4 : 4 ≤ n) {C : Finset (Fin n)}
    (hC : (cycleGraph n).IsClique (C : Set (Fin n))) : C.card ≤ 2 := by
  rcases C.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · simp
  · have : NeZero n := ⟨by omega⟩
    have hsub : ∀ b ∈ C, b = a ∨ b = a + 1 ∨ b = a - 1 := by
      intro b hb
      rcases eq_or_ne b a with rfl | hba
      · exact .inl rfl
      · rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj
            (hC ha hb hba.symm) with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (eq_sub_of_add_eq h.symm))
    by_cases hp : a + 1 ∈ C
    · have hm : a - 1 ∉ C := fun hm ↦
        not_cycleGraph_adj_sub_one_add_one hn4 a
          (hC hm hp (fin_sub_one_ne_add_one (by omega) a))
      have hsub' : C ⊆ {a, a + 1} := fun b hb ↦ by
        rcases hsub b hb with rfl | rfl | rfl
        · simp
        · simp
        · exact absurd hb hm
      exact (Finset.card_le_card hsub').trans Finset.card_le_two
    · have hsub' : C ⊆ {a, a - 1} := fun b hb ↦ by
        rcases hsub b hb with rfl | rfl | rfl
        · simp
        · exact absurd hb hp
        · simp
      exact (Finset.card_le_card hsub').trans Finset.card_le_two

private lemma cycleGraph_cliqueNum_eq_two {n : ℕ} (hn4 : 4 ≤ n) :
    (cycleGraph n).cliqueNum = 2 := by
  have : NeZero n := ⟨by omega⟩
  apply le_antisymm
  · obtain ⟨C, hC⟩ := (cycleGraph n).exists_isNClique_cliqueNum
    exact hC.card_eq ▸ cycleGraph_clique_card_le_two hn4 hC.isClique
  · have hadj : (cycleGraph n).Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := by
      have h := TauCeti.cycleGraph_adj_add_one (m := n) (by omega) ⟨0, by omega⟩
      have heq : (⟨0, by omega⟩ : Fin n) + 1 = ⟨1, by omega⟩ := by
        ext
        rw [Fin.val_add, Fin.val_one', zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      rwa [heq] at h
    have hcl : (cycleGraph n).IsClique
        (({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)) : Set (Fin n)) := by
      rw [Finset.coe_insert, Finset.coe_singleton, isClique_insert]
      exact ⟨isClique_singleton _, fun w hw _ ↦ (Set.mem_singleton_iff.mp hw) ▸ hadj⟩
    have hcard : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin n)).card = 2 :=
      Finset.card_pair (by simp)
    simpa [hcard] using hcl.card_le_cliqueNum

/-- For every odd `n ≥ 5` and every `K : Finset (Fin n)`, the graph `oddCycleWithTriangles n K`
contains `cycleGraph n` as an induced subgraph and is therefore not Berge-perfect. -/
theorem not_isPerfect_oddCycleWithTriangles {n : ℕ} (hodd : Odd n) (hn5 : 5 ≤ n)
    (K : Finset (Fin n)) : ¬ (oddCycleWithTriangles n K).IsPerfect := by
  intro hperf
  have hcyc : (cycleGraph n).IsPerfect :=
    (oddCycleWithTrianglesInlEmbedding n K).isPerfect hperf
  have huniv := isPerfect_iff_forall_set.mp hcyc Set.univ
  rw [chromaticNumber_congr (induceUnivIso _), cliqueNum_congr (induceUnivIso _),
    chromaticNumber_cycleGraph_of_odd n (by omega) hodd,
    cycleGraph_cliqueNum_eq_two (by omega)] at huniv
  exact absurd (congrArg ENat.toNat huniv) (by decide)

end Imperfection

section MaximumCliquesAndChordality

/-! ### Maximum cliques and chordality after deleting a cycle vertex -/

private def triangleFinset {n : ℕ} [NeZero n] {K : Finset (Fin n)} (k : ↥K) :
    Finset (Fin n ⊕ ↥K) :=
  {.inr k, .inl k.1, .inl (k.1 + 1)}

private lemma isClique_triangleFinset {n : ℕ} [NeZero n] (hn3 : 3 ≤ n)
    {K : Finset (Fin n)} (k : ↥K) :
    (oddCycleWithTriangles n K).IsClique (triangleFinset k : Set (Fin n ⊕ ↥K)) := by
  have hadj : (cycleGraph n).Adj k.1 (k.1 + 1) := TauCeti.cycleGraph_adj_add_one hn3 k.1
  rw [triangleFinset, Finset.coe_insert, Finset.coe_insert, Finset.coe_singleton,
    isClique_insert, isClique_insert]
  refine ⟨⟨isClique_singleton _, fun b hb _ ↦ ?_⟩, fun b hb _ ↦ ?_⟩
  · rw [Set.mem_singleton_iff.mp hb]
    exact hadj
  · rcases hb with rfl | hb
    · exact Or.inl rfl
    · rw [Set.mem_singleton_iff.mp hb]
      exact Or.inr rfl

private lemma card_triangleFinset {n : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    {K : Finset (Fin n)} (k : ↥K) :
    (triangleFinset k).card = 3 := by
  have h1 : (.inr k : Fin n ⊕ ↥K) ∉ ({.inl k.1, .inl (k.1 + 1)} : Finset (Fin n ⊕ ↥K)) := by
    simp
  have h2 : (.inl k.1 : Fin n ⊕ ↥K) ≠ .inl (k.1 + 1) := fun h ↦
    fin_add_one_ne_self hn2 k.1 (Sum.inl.inj h).symm
  rw [triangleFinset, Finset.card_insert_of_notMem h1, Finset.card_pair h2]

private lemma clique_card_le_three_and_eq_of_oddCycleWithTriangles {n : ℕ} [NeZero n]
    (hn5 : 5 ≤ n) (K : Finset (Fin n)) {C : Finset (Fin n ⊕ ↥K)}
    (hC : (oddCycleWithTriangles n K).IsClique (C : Set (Fin n ⊕ ↥K))) :
    C.card ≤ 3 ∧ (C.card = 3 → ∃ k : ↥K, C = triangleFinset k) := by
  classical
  let fL : Fin n ↪ Fin n ⊕ ↥K := ⟨Sum.inl, Sum.inl_injective⟩
  let fR : ↥K ↪ Fin n ⊕ ↥K := ⟨Sum.inr, Sum.inr_injective⟩
  let CL : Finset (Fin n) := C.preimage Sum.inl Sum.inl_injective.injOn
  let CR : Finset ↥K := C.preimage Sum.inr Sum.inr_injective.injOn
  have hCL_cl : (cycleGraph n).IsClique (CL : Set (Fin n)) := by
    intro i hi j hj hij
    exact (oddCycleWithTriangles_adj_inl_inl).mp
      (hC (Finset.mem_preimage.mp hi) (Finset.mem_preimage.mp hj) (fun h ↦ hij (Sum.inl.inj h)))
  have hCL_card : CL.card ≤ 2 := cycleGraph_clique_card_le_two (by omega) hCL_cl
  have hCR_card : CR.card ≤ 1 := by
    refine Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ ?_
    by_contra hne
    exact (oddCycleWithTriangles_adj_inr_inr).mp
      (hC (Finset.mem_preimage.mp hk₁) (Finset.mem_preimage.mp hk₂) (fun h ↦ hne (Sum.inr.inj h)))
  have hC_sub : C ⊆ CL.map fL ∪ CR.map fR := by
    rintro (i | k) hx
    · exact Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨i, Finset.mem_preimage.mpr hx, rfl⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨k, Finset.mem_preimage.mpr hx, rfl⟩)
  have hC_le : C.card ≤ CL.card + CR.card := by
    calc C.card ≤ (CL.map fL ∪ CR.map fR).card := Finset.card_le_card hC_sub
      _ ≤ (CL.map fL).card + (CR.map fR).card := Finset.card_union_le _ _
      _ = CL.card + CR.card := by rw [Finset.card_map, Finset.card_map]
  refine ⟨by omega, fun hcard3 ↦ ?_⟩
  have hCR_eq : CR.card = 1 := by omega
  have hCL_eq : CL.card = 2 := by omega
  obtain ⟨k, hkCR⟩ := Finset.card_eq_one.mp hCR_eq
  have hkC : (.inr k : Fin n ⊕ ↥K) ∈ C :=
    Finset.mem_preimage.mp (hkCR ▸ Finset.mem_singleton_self k)
  have hCL_sub : CL ⊆ {k.1, k.1 + 1} := by
    intro i hi
    have hadj := hC hkC (Finset.mem_preimage.mp hi) (by simp)
    rw [oddCycleWithTriangles_adj_inr_inl] at hadj
    rcases hadj with rfl | rfl <;> simp
  have hCL_eq_pair : CL = {k.1, k.1 + 1} :=
    Finset.eq_of_subset_of_card_le hCL_sub (hCL_eq ▸ Finset.card_le_two)
  have hk1C : (.inl k.1 : Fin n ⊕ ↥K) ∈ C :=
    Finset.mem_preimage.mp (hCL_eq_pair ▸ Finset.mem_insert_self _ _)
  have hk2C : (.inl (k.1 + 1) : Fin n ⊕ ↥K) ∈ C :=
    Finset.mem_preimage.mp (hCL_eq_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have htri_sub : triangleFinset k ⊆ C := by
    intro x hx
    rw [triangleFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hkC
    · exact hk1C
    · exact hk2C
  refine ⟨k, (Finset.eq_of_subset_of_card_le htri_sub ?_).symm⟩
  rw [card_triangleFinset (by omega) k, hcard3]

/-- For `5 ≤ n` and nonempty `K : Finset (Fin n)`, a vertex subset `C` is a maximum clique of
`oddCycleWithTriangles n K` if and only if `C = {.inr k, .inl k.1, .inl (k.1 + 1)}` for some
`k : ↥K`. -/
theorem isMaximumClique_oddCycleWithTriangles_iff {n : ℕ} [NeZero n] (hn5 : 5 ≤ n)
    {K : Finset (Fin n)} (hK : K.Nonempty) (C : Finset (Fin n ⊕ ↥K)) :
    (oddCycleWithTriangles n K).IsMaximumClique C ↔
      ∃ k : ↥K, C = {.inr k, .inl k.1, .inl (k.1 + 1)} := by
  rw [isMaximumClique_iff]
  constructor
  · rintro ⟨hCcl, hCmax⟩
    obtain ⟨k₀, hk₀⟩ := hK
    have h3 : 3 ≤ C.card := by
      have hle := hCmax (triangleFinset ⟨k₀, hk₀⟩) (isClique_triangleFinset (by omega) ⟨k₀, hk₀⟩)
      rwa [card_triangleFinset (by omega)] at hle
    obtain ⟨hle3, hEq3⟩ := clique_card_le_three_and_eq_of_oddCycleWithTriangles hn5 K hCcl
    obtain ⟨k, hk⟩ := hEq3 (le_antisymm hle3 h3)
    exact ⟨k, hk⟩
  · rintro ⟨k, rfl⟩
    refine ⟨isClique_triangleFinset (by omega) k, fun t ht ↦ ?_⟩
    have hle := (clique_card_le_three_and_eq_of_oddCycleWithTriangles hn5 K ht).1
    rwa [← card_triangleFinset (by omega) k] at hle

private lemma fin_sub_val_pos {n : ℕ} {a b : Fin n} (hne : a ≠ b) : 0 < (a - b).val := by
  rw [Fin.val_sub]
  have ha := a.isLt
  have hb := b.isLt
  have hne' : a.val ≠ b.val := Fin.val_ne_of_ne hne
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · exact (hne' heq).elim
  · rw [show n - b.val + a.val = (a.val - b.val) + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

private lemma fin_sub_val_inj {n : ℕ} {a b c : Fin n}
    (h : (a - c).val = (b - c).val) : a = b := by
  rw [Fin.val_sub, Fin.val_sub] at h
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  rcases lt_or_ge a.val c.val with hac | hca <;> rcases lt_or_ge b.val c.val with hbc | hcb
  · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact Fin.ext (by omega)
  · rw [Nat.mod_eq_of_lt (by omega),
      show n - c.val + b.val = (b.val - c.val) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
    exact Fin.ext (by omega)
  · rw [show n - c.val + a.val = (a.val - c.val) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at h
    exact Fin.ext (by omega)
  · rw [show n - c.val + a.val = (a.val - c.val) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
      show n - c.val + b.val = (b.val - c.val) + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h
    exact Fin.ext (by omega)

private def complSingletonToPath (n : ℕ) (v₀ : Fin n) (x : ↥({v₀}ᶜ : Set (Fin n))) : Fin (n - 1) :=
  ⟨(x.1 - v₀).val - 1, by
    have hpos : 0 < (x.1 - v₀).val := fin_sub_val_pos (Set.mem_compl_singleton_iff.mp x.2)
    omega⟩

private lemma complSingletonToPath_inj (n : ℕ) (v₀ : Fin n) :
    Function.Injective (complSingletonToPath n v₀) := by
  intro x y h
  have hval : (x.1 - v₀).val = (y.1 - v₀).val := by
    have hx : 0 < (x.1 - v₀).val := fin_sub_val_pos (Set.mem_compl_singleton_iff.mp x.2)
    have hy : 0 < (y.1 - v₀).val := fin_sub_val_pos (Set.mem_compl_singleton_iff.mp y.2)
    have hv := congrArg Fin.val h
    change (x.1 - v₀).val - 1 = (y.1 - v₀).val - 1 at hv
    omega
  exact Subtype.ext (fin_sub_val_inj hval)

private def complSingletonEmb (n : ℕ) (v₀ : Fin n) : ↥({v₀}ᶜ : Set (Fin n)) ↪ Fin (n - 1) :=
  ⟨complSingletonToPath n v₀, complSingletonToPath_inj n v₀⟩

private def cycleGraphComplSingletonEmb (n : ℕ) (hn3 : 3 ≤ n) (v₀ : Fin n) :
    (cycleGraph n).induce {v₀}ᶜ ↪g pathGraph (n - 1) where
  toEmbedding := complSingletonEmb n v₀
  map_rel_iff' {x y} := by
    have hcoe : ∀ z : ↥({v₀}ᶜ : Set (Fin n)),
        (complSingletonEmb n v₀ z).val = (z.1 - v₀).val - 1 := fun _ ↦ rfl
    have : NeZero n := ⟨by omega⟩
    have hxne : x.1 ≠ v₀ := Set.mem_compl_singleton_iff.mp x.2
    have hyne : y.1 ≠ v₀ := Set.mem_compl_singleton_iff.mp y.2
    have hx : 0 < (x.1 - v₀).val := fin_sub_val_pos hxne
    have hy : 0 < (y.1 - v₀).val := fin_sub_val_pos hyne
    have h1 : (1 : Fin n).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have step {a b : Fin n} (hb : b ≠ v₀) :
        b = a + 1 ↔ (a - v₀).val + 1 = (b - v₀).val := by
      constructor
      · rintro rfl
        have hlt : (a - v₀).val + 1 < n := by
          by_contra! hge
          have heq : (a - v₀).val + 1 = n := by omega
          have hz : ((a + 1) - v₀).val = 0 := by
            rw [add_sub_right_comm, Fin.val_add, h1, heq, Nat.mod_self]
          exact hb (sub_eq_zero.mp (Fin.ext hz))
        rw [add_sub_right_comm, Fin.val_add, h1, Nat.mod_eq_of_lt hlt]
      · intro hval
        have hlt : (a - v₀).val + 1 < n := hval ▸ (b - v₀).isLt
        have hsub : (a + 1) - v₀ = b - v₀ := by
          apply Fin.ext
          rw [add_sub_right_comm, Fin.val_add, h1, Nat.mod_eq_of_lt hlt, hval]
        exact (sub_left_inj.mp hsub).symm
    have hsub_iff : ∀ a b : ℕ, 0 < b → (a = b - 1 ↔ a + 1 = b) := fun a b hb ↦ by omega
    simp only [pathGraph_adj, induce_adj]
    rw [hcoe x, hcoe y, Nat.sub_add_cancel hx, Nat.sub_add_cancel hy,
      hsub_iff _ _ hy, hsub_iff _ _ hx, ← step hyne, ← step hxne]
    exact ⟨fun h ↦ h.elim (fun hxy ↦ hxy ▸ TauCeti.cycleGraph_adj_add_one hn3 x.1)
        (fun hyx ↦ (hyx ▸ TauCeti.cycleGraph_adj_add_one hn3 y.1).symm),
      fun h ↦ TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj h⟩

private lemma isAcyclic_oddCycleWithTriangles_induce_of_subset_compl_inl {n : ℕ} (hn3 : 3 ≤ n)
    (K : Finset (Fin n)) {U : Set (Fin n ⊕ ↥K)} (v₀ : Fin n) (hv₀ : .inl v₀ ∉ U)
    (hno_inr : ∀ k : ↥K, (.inr k : Fin n ⊕ ↥K) ∉ U) :
    ((oddCycleWithTriangles n K).induce U).IsAcyclic := by
  classical
  have extract : ∀ x : ↥U, ∃ i : Fin n, x.1 = .inl i := fun x ↦ by
    rcases hx : x.1 with i | k
    · exact ⟨i, rfl⟩
    · exact (hno_inr k (hx ▸ x.2)).elim
  let f : (oddCycleWithTriangles n K).induce U ↪g (cycleGraph n).induce {v₀}ᶜ :=
    { toFun := fun x ↦ ⟨(extract x).choose, fun h ↦ hv₀ (h ▸ (extract x).choose_spec ▸ x.2)⟩
      inj' := fun x y h ↦ by
        have hij : (extract x).choose = (extract y).choose := Subtype.mk.inj h
        exact Subtype.ext ((extract x).choose_spec.trans
          ((congrArg Sum.inl hij).trans (extract y).choose_spec.symm))
      map_rel_iff' := fun {x y} ↦ by
        rw [induce_adj, induce_adj, (extract x).choose_spec, (extract y).choose_spec,
          oddCycleWithTriangles_adj_inl_inl]
        rfl }
  have h1 : ((cycleGraph n).induce {v₀}ᶜ).IsAcyclic :=
    (isAcyclic_pathGraph (n - 1)).embedding (cycleGraphComplSingletonEmb n hn3 v₀)
  exact h1.embedding f

private lemma isCycle_not_adj_snd_penultimate_of_isChordless {V : Type*} {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) (hlen : 4 ≤ c.length) (hcl : c.IsChordless) :
    ¬ G.Adj c.snd c.penultimate := by
  intro hadj
  have hsnd : c.snd = c.getVert 1 := by simp [Walk.snd]
  have hpen : c.penultimate = c.getVert (c.length - 1) := rfl
  have hmem := hcl.mem_edges (hsnd ▸ c.getVert_mem_support 1)
    (hpen ▸ c.getVert_mem_support (c.length - 1)) hadj
  obtain ⟨k, hk, heq⟩ := c.mk_mem_edges_iff_exists.mp hmem
  rw [hsnd, hpen] at heq
  have hmem_inj : ∀ i ≤ c.length - 1, i ∈ {j | j ≤ c.length - 1} :=
    fun i hi ↦ by rw [Set.mem_ofPred_eq]; exact hi
  have hk1_lt : k + 1 < c.length := by
    by_contra! hge
    have hlast : k + 1 = c.length := by omega
    have hvert0 : c.getVert (k + 1) = c.getVert 0 :=
      hlast ▸ (c.getVert_length.trans c.getVert_zero.symm)
    rw [hvert0] at heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h0⟩ | ⟨_, h0⟩
    · have h0' := hc.getVert_injOn' (hmem_inj 0 (by omega)) (hmem_inj (c.length - 1) le_rfl) h0
      omega
    · have h0' := hc.getVert_injOn' (hmem_inj 0 (by omega)) (hmem_inj 1 (by omega)) h0
      omega
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ha := hc.getVert_injOn' (hmem_inj k (by omega)) (hmem_inj 1 (by omega)) h1
    have hb := hc.getVert_injOn'
      (hmem_inj (k + 1) (by omega)) (hmem_inj (c.length - 1) le_rfl) h2
    omega
  · have ha := hc.getVert_injOn'
      (hmem_inj k (by omega)) (hmem_inj (c.length - 1) le_rfl) h1
    have hb := hc.getVert_injOn' (hmem_inj (k + 1) (by omega)) (hmem_inj 1 (by omega)) h2
    omega

private lemma isChordless_rotate {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {u : V} {c : G.Walk u u} (hcl : c.IsChordless) (w : V) (hw : w ∈ c.support) :
    (c.rotate w hw).IsChordless := by
  rw [Walk.isChordless_iff_forall_mem_edges]
  intro a b ha hb hadj
  rw [Walk.mem_support_rotate_iff] at ha hb
  exact (c.rotate_edges w hw).mem_iff.mpr (hcl.mem_edges ha hb hadj)

/-- Deleting any cycle vertex `.inl v₀` from `oddCycleWithTriangles n K` leaves a chordal induced
subgraph. -/
theorem isChordal_oddCycleWithTriangles_induce_compl_inl {n : ℕ} (hn5 : 5 ≤ n)
    (K : Finset (Fin n)) (v₀ : Fin n) :
    ((oddCycleWithTriangles n K).induce {x : Fin n ⊕ ↥K | x ≠ .inl v₀}).IsChordal := by
  classical
  have : NeZero n := ⟨by omega⟩
  let S : Set (Fin n ⊕ ↥K) := {x | x ≠ .inl v₀}
  let H := (oddCycleWithTriangles n K).induce S
  intro u c hc hlen hcl
  have hno_inr : ∀ z ∈ c.support, ∀ k : ↥K, z.1 ≠ .inr k := by
    intro z hz k hzk
    let w : S := ⟨.inr k, by simp [S]⟩
    have hzw : z = w := Subtype.ext hzk
    have hw : w ∈ c.support := hzw ▸ hz
    let c' := c.rotate w hw
    have hc' : c'.IsCycle := hc.rotate hw
    have hlen' : 4 ≤ c'.length := (c.length_rotate w hw).symm ▸ hlen
    have hcl' : c'.IsChordless := isChordless_rotate hcl w hw
    have hadj1 : (oddCycleWithTriangles n K).Adj (.inr k) c'.snd.1 :=
      c'.adj_snd hc'.not_nil
    have hadj2 : (oddCycleWithTriangles n K).Adj (.inr k) c'.penultimate.1 :=
      (c'.adj_penultimate hc'.not_nil).symm
    have hadj_sp : H.Adj c'.snd c'.penultimate := by
      have hne := hc'.snd_ne_penultimate
      rcases hx : c'.snd.1 with i | k₁ <;> rcases hy : c'.penultimate.1 with j | k₂
      · rw [hx, oddCycleWithTriangles_adj_inr_inl] at hadj1
        rw [hy, oddCycleWithTriangles_adj_inr_inl] at hadj2
        have hij : i ≠ j := fun h ↦
          hne (Subtype.ext (hx.trans ((congrArg Sum.inl h).trans hy.symm)))
        change (oddCycleWithTriangles n K).Adj c'.snd.1 c'.penultimate.1
        rw [hx, hy, oddCycleWithTriangles_adj_inl_inl]
        rcases hadj1 with rfl | rfl <;> rcases hadj2 with rfl | rfl
        · exact (hij rfl).elim
        · exact TauCeti.cycleGraph_adj_add_one (by omega) k.1
        · exact (TauCeti.cycleGraph_adj_add_one (by omega) k.1).symm
        · exact (hij rfl).elim
      · simp [hy] at hadj2
      · simp [hx] at hadj1
      · simp [hx] at hadj1
    exact isCycle_not_adj_snd_penultimate_of_isChordless hc' hlen' hcl' hadj_sp
  let U : Set (Fin n ⊕ ↥K) := {x | x ≠ .inl v₀ ∧ ∀ k : ↥K, x ≠ .inr k}
  let S' : Set S := {z | ∀ k : ↥K, z.1 ≠ .inr k}
  let cS := c.induce S' hno_inr
  have hmap : cS.map (Embedding.induce S').toHom = c := Walk.map_induce c hno_inr
  have hcS : cS.IsCycle := Walk.IsCycle.of_map (by rwa [hmap])
  let emb : H.induce S' ↪g (oddCycleWithTriangles n K).induce U :=
    { toFun := fun z ↦ ⟨z.1.1, z.1.2, z.2⟩
      inj' := fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      map_rel_iff' := Iff.rfl }
  have hacyc : ((oddCycleWithTriangles n K).induce U).IsAcyclic :=
    isAcyclic_oddCycleWithTriangles_induce_of_subset_compl_inl (by omega) K v₀
      (fun h ↦ h.1 rfl) (fun k h ↦ h.2 k rfl)
  exact (hacyc.embedding emb) cS hcS

end MaximumCliquesAndChordality

section PrimeSets

/-! ### Prime independent sets and prime cliques -/

private lemma isAcyclic_oddCycleWithTriangles_induce_compl_of_hit {n : ℕ} [NeZero n]
    (hn5 : 5 ≤ n) (K : Finset (Fin n)) {PI : Finset (Fin n ⊕ ↥K)}
    (hhit : ∀ k : ↥K, .inr k ∈ PI ∨ .inl k.1 ∈ PI ∨ .inl (k.1 + 1) ∈ PI)
    (hv₀ : ∃ v₀ : Fin n, .inl v₀ ∈ PI) :
    ((oddCycleWithTriangles n K).induce (PI : Set (Fin n ⊕ ↥K))ᶜ).IsAcyclic := by
  classical
  let S : Set (Fin n ⊕ ↥K) := (PI : Set (Fin n ⊕ ↥K))ᶜ
  let H := (oddCycleWithTriangles n K).induce S
  intro u c hc
  have hno_inr : ∀ z ∈ c.support, ∀ k : ↥K, z.1 ≠ .inr k := by
    intro z hz k hzk
    have hkin : (.inr k : Fin n ⊕ ↥K) ∈ S := by
      rw [← hzk]
      exact z.2
    let w : S := ⟨.inr k, hkin⟩
    have hzw : z = w := Subtype.ext hzk
    have hw : w ∈ c.support := hzw ▸ hz
    let c' := c.rotate w hw
    have hc' : c'.IsCycle := hc.rotate hw
    have hadj1 : (oddCycleWithTriangles n K).Adj (.inr k) c'.snd.1 :=
      c'.adj_snd hc'.not_nil
    have hadj2 : (oddCycleWithTriangles n K).Adj (.inr k) c'.penultimate.1 :=
      (c'.adj_penultimate hc'.not_nil).symm
    have hne := hc'.snd_ne_penultimate
    rcases hx : c'.snd.1 with i | k₁ <;> rcases hy : c'.penultimate.1 with j | k₂
    · rw [hx, oddCycleWithTriangles_adj_inr_inl] at hadj1
      rw [hy, oddCycleWithTriangles_adj_inr_inl] at hadj2
      have hij : i ≠ j := fun h ↦
        hne (Subtype.ext (hx.trans ((congrArg Sum.inl h).trans hy.symm)))
      have hk1 : (.inl k.1 : Fin n ⊕ ↥K) ∈ S := by
        rcases hadj1 with rfl | rfl <;> rcases hadj2 with rfl | rfl
        · exact (hij rfl).elim
        · exact hx ▸ c'.snd.2
        · exact hy ▸ c'.penultimate.2
        · exact (hij rfl).elim
      have hk2 : (.inl (k.1 + 1) : Fin n ⊕ ↥K) ∈ S := by
        rcases hadj1 with rfl | rfl <;> rcases hadj2 with rfl | rfl
        · exact (hij rfl).elim
        · exact hy ▸ c'.penultimate.2
        · exact hx ▸ c'.snd.2
        · exact (hij rfl).elim
      rcases hhit k with hkPI | hk1PI | hk2PI
      · exact hkin hkPI
      · exact hk1 hk1PI
      · exact hk2 hk2PI
    · simp [hy] at hadj2
    · simp [hx] at hadj1
    · simp [hx] at hadj1
  obtain ⟨v₀, hv₀PI⟩ := hv₀
  let U : Set (Fin n ⊕ ↥K) := S ∩ {x | ∀ k : ↥K, x ≠ .inr k}
  let S' : Set S := {z | ∀ k : ↥K, z.1 ≠ .inr k}
  let cS := c.induce S' hno_inr
  have hmap : cS.map (Embedding.induce S').toHom = c := Walk.map_induce c hno_inr
  have hcS : cS.IsCycle := Walk.IsCycle.of_map (by rwa [hmap])
  let emb : H.induce S' ↪g (oddCycleWithTriangles n K).induce U :=
    { toFun := fun z ↦ ⟨z.1.1, z.1.2, z.2⟩
      inj' := fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      map_rel_iff' := Iff.rfl }
  have hacyc : ((oddCycleWithTriangles n K).induce U).IsAcyclic :=
    isAcyclic_oddCycleWithTriangles_induce_of_subset_compl_inl (by omega) K v₀
      (fun h ↦ h.1 hv₀PI) (fun k h ↦ h.2 k rfl)
  exact (hacyc.embedding emb) cS hcS

private lemma exists_isPrimeIndepSet_oddCycleWithTriangles_univ {n : ℕ}
    (hodd : Odd n) (hn5 : 5 ≤ n) :
    ∃ PI : Finset (Fin n ⊕ ↥(Finset.univ : Finset (Fin n))),
      IsPrimeIndepSet (oddCycleWithTriangles n Finset.univ) PI ∧
      (∃ v₀ : Fin n, .inl v₀ ∈ PI) := by
  classical
  obtain ⟨m, rfl⟩ := hodd
  have hm2 : 2 ≤ m := by omega
  let k_last : ↥(Finset.univ : Finset (Fin (2 * m + 1))) := ⟨⟨2 * m, by omega⟩, Finset.mem_univ _⟩
  let PI : Finset (Fin (2 * m + 1) ⊕ ↥(Finset.univ : Finset (Fin (2 * m + 1)))) :=
    insert (.inr k_last)
      ((Finset.range m).attach.image fun j ↦
        .inl ⟨2 * j.1 + 1, by have := Finset.mem_range.mp j.2; omega⟩)
  have hmem_iff : ∀ x : Fin (2 * m + 1) ⊕ ↥(Finset.univ : Finset (Fin (2 * m + 1))),
      x ∈ PI ↔ x = .inr k_last ∨ ∃ (j : ℕ) (hj : j < m), x = .inl ⟨2 * j + 1, by omega⟩ := by
    intro x
    simp only [PI, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists, Finset.mem_range]
    simp [eq_comm]
  have hind : (oddCycleWithTriangles (2 * m + 1) Finset.univ).IsIndepSet (PI : Set _) := by
    have h1 : (1 : Fin (2 * m + 1)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    have hklast_add : k_last.1 + 1 = ⟨0, by omega⟩ := by
      ext
      rw [Fin.val_add, h1]
      simp [k_last]
    intro x hx y hy hne hadj
    rw [Finset.mem_coe, hmem_iff] at hx hy
    rcases hx with rfl | ⟨j₁, hj₁, rfl⟩ <;> rcases hy with rfl | ⟨j₂, hj₂, rfl⟩
    · exact hne rfl
    · rw [oddCycleWithTriangles_adj_inr_inl, hklast_add] at hadj
      rcases hadj with h | h
      · have hv := congrArg Fin.val h
        simp [k_last] at hv
        omega
      · have hv := congrArg Fin.val h
        simp at hv
    · rw [oddCycleWithTriangles_adj_inl_inr, hklast_add] at hadj
      rcases hadj with h | h
      · have hv := congrArg Fin.val h
        simp [k_last] at hv
        omega
      · have hv := congrArg Fin.val h
        simp at hv
    · rw [oddCycleWithTriangles_adj_inl_inl] at hadj
      have hstep : ∀ (a b : ℕ) (ha : a < m) (hb : b < m),
          (⟨2 * a + 1, by omega⟩ : Fin (2 * m + 1)) + 1 ≠ ⟨2 * b + 1, by omega⟩ := by
        intro a b ha hb h
        have hv := congrArg Fin.val h
        rw [Fin.val_add, h1] at hv
        change (2 * a + 1 + 1) % (2 * m + 1) = 2 * b + 1 at hv
        rw [Nat.mod_eq_of_lt (by omega)] at hv
        omega
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
      · exact hstep j₁ j₂ hj₁ hj₂ h.symm
      · exact hstep j₂ j₁ hj₂ hj₁ h.symm
  have hhit : ∀ k : ↥(Finset.univ : Finset (Fin (2 * m + 1))),
      .inr k ∈ PI ∨ .inl k.1 ∈ PI ∨ .inl (k.1 + 1) ∈ PI := by
    intro k
    have h1 : (1 : Fin (2 * m + 1)).val = 1 := by
      rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    rcases Nat.lt_or_ge k.1.val (2 * m) with hlt | hge
    · rcases Nat.even_or_odd k.1.val with ⟨j, hj⟩ | ⟨j, hj⟩
      · right; right
        have hj_lt : j < m := by omega
        have hk1_lt : 2 * j + 1 < 2 * m + 1 := by omega
        have heq : k.1 + 1 = ⟨2 * j + 1, hk1_lt⟩ := by
          ext
          rw [Fin.val_add, h1, hj, ← two_mul, Nat.mod_eq_of_lt hk1_lt]
        rw [heq, hmem_iff]
        exact .inr ⟨j, hj_lt, rfl⟩
      · right; left
        have hj_lt : j < m := by omega
        have heq : k.1 = ⟨2 * j + 1, by omega⟩ := Fin.ext hj
        rw [heq, hmem_iff]
        exact .inr ⟨j, hj_lt, rfl⟩
    · left
      have hval : k.1.val = 2 * m := by have := k.1.isLt; omega
      have hk_eq : k = k_last := Subtype.ext (Fin.ext hval)
      rw [hk_eq, hmem_iff]
      exact .inl rfl
  refine ⟨PI, (isPrimeIndepSet_iff _ PI).mpr ⟨hind, fun C hC ↦ ?_, fun v hv ↦ ?_⟩,
    ⟨⟨1, by omega⟩, (hmem_iff _).mpr (.inr ⟨0, by omega, rfl⟩)⟩⟩
  · obtain ⟨k, rfl⟩ :=
      (isMaximumClique_oddCycleWithTriangles_iff hn5 ⟨0, Finset.mem_univ _⟩ C).mp hC
    rcases hhit k with h | h | h
    · exact ⟨.inr k, h, by simp⟩
    · exact ⟨.inl k.1, h, by simp⟩
    · exact ⟨.inl (k.1 + 1), h, by simp⟩
  · rw [hmem_iff] at hv
    rcases hv with rfl | ⟨j, hj, rfl⟩
    · refine ⟨triangleFinset k_last,
        (isMaximumClique_oddCycleWithTriangles_iff hn5 ⟨0, Finset.mem_univ _⟩ _).mpr
          ⟨k_last, rfl⟩,
        by simp [triangleFinset]⟩
    · let k : ↥(Finset.univ : Finset (Fin (2 * m + 1))) :=
        ⟨⟨2 * j + 1, by omega⟩, Finset.mem_univ _⟩
      refine ⟨triangleFinset k,
        (isMaximumClique_oddCycleWithTriangles_iff hn5 ⟨0, Finset.mem_univ _⟩ _).mpr ⟨k, rfl⟩,
        by simp [triangleFinset, k]⟩

private lemma exists_isPrimeIndepSet_oddCycleWithTriangles_ne_univ {n : ℕ} (hn5 : 5 ≤ n)
    {K : Finset (Fin n)} (hK : K.Nonempty) (hK_ne : K ≠ Finset.univ) :
    ∃ PI : Finset (Fin n ⊕ ↥K),
      IsPrimeIndepSet (oddCycleWithTriangles n K) PI ∧ (∃ v₀ : Fin n, .inl v₀ ∈ PI) := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin n, r₀ ∉ K := by
    by_contra! hall
    exact hK_ne (Finset.eq_univ_iff_forall.mpr hall)
  let r : Fin n := r₀ + 1
  let v : ℕ → Fin n := fun t ↦ r + (t : Fin n)
  let f : ℕ → Bool := Nat.rec (motive := fun _ ↦ Bool) false fun t acc ↦ decide (v t ∈ K) && !acc
  let PI : Finset (Fin n ⊕ ↥K) :=
    ((Finset.range n).filter fun t ↦ f t = true).image fun t ↦ .inl (v t)
  have hv_succ : ∀ t : ℕ, v (t + 1) = v t + 1 := fun t ↦ by
    simp only [v, Nat.cast_add, Nat.cast_one, add_assoc]
  have hv_last : v (n - 1) = r₀ := by
    have hn0 : ((n : ℕ) : Fin n) = 0 := by
      ext
      simp
    calc v (n - 1) = r₀ + (1 + ((n - 1 : ℕ) : Fin n)) := by
          simp only [v, r, add_assoc]
      _ = r₀ + ((n : ℕ) : Fin n) := by
          rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_of_le (by omega)]
      _ = r₀ := by rw [hn0, add_zero]
  have hf_succ : ∀ t, f (t + 1) = true ↔ v t ∈ K ∧ f t = false := by
    intro t
    change (decide (v t ∈ K) && !(f t)) = true ↔ v t ∈ K ∧ f t = false
    simp
  have hind : (oddCycleWithTriangles n K).IsIndepSet (PI : Set _) := by
    intro x hx y hy hne hadj
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨t₁, ht₁, rfl⟩ := hx
    obtain ⟨t₂, ht₂, rfl⟩ := hy
    rw [Finset.mem_filter, Finset.mem_range] at ht₁ ht₂
    have ht1_pos : 0 < t₁ := by
      by_contra! h0
      have : t₁ = 0 := by omega
      subst this
      change _ ∧ false = true at ht₁
      exact Bool.false_ne_true ht₁.2
    have ht2_pos : 0 < t₂ := by
      by_contra! h0
      have : t₂ = 0 := by omega
      subst this
      change _ ∧ false = true at ht₂
      exact Bool.false_ne_true ht₂.2
    have hdiff_ne_one : ∀ a b : ℕ, 0 < a → a < b → b < n → f a = true → f b = true →
        ¬ (cycleGraph n).Adj (v a) (v b) := by
      intro a b ha0 hab hbn hfa hfb hadj'
      have hab2 : a + 1 < b := by
        by_contra! hle
        have hba : b = a + 1 := by omega
        rw [hba, hf_succ] at hfb
        rw [hfa] at hfb
        exact Bool.false_ne_true hfb.2.symm
      have hva : (a : Fin n).val = a := by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hvb : (b : Fin n).val = b := by rw [Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hlt_ab : (a : Fin n) < (b : Fin n) := Fin.lt_def.mpr (by rw [hva, hvb]; exact hab)
      have hsub : (v b - v a).val = b - a := by
        rw [show v b - v a = (b : Fin n) - (a : Fin n) by simp [v, add_sub_add_left_eq_sub],
          Fin.sub_val_of_le hlt_ab.le, hva, hvb]
      have hsub' : (v a - v b).val = n - (b - a) := by
        rw [show v a - v b = (a : Fin n) - (b : Fin n) by simp [v, add_sub_add_left_eq_sub],
          Fin.coe_sub_iff_lt.mpr hlt_ab, hva, hvb]
        omega
      rw [cycleGraph_adj'] at hadj'
      rcases hadj' with h | h
      · rw [hsub'] at h
        omega
      · rw [hsub] at h
        omega
    rw [oddCycleWithTriangles_adj_inl_inl] at hadj
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact hdiff_ne_one t₁ t₂ ht1_pos hlt ht₂.1 ht₁.2 ht₂.2 hadj
    · exact hne rfl
    · exact hdiff_ne_one t₂ t₁ ht2_pos hgt ht₁.1 ht₂.2 ht₁.2 hadj.symm
  have hhit : ∀ k : ↥K, .inr k ∈ PI ∨ .inl k.1 ∈ PI ∨ .inl (k.1 + 1) ∈ PI := by
    intro k
    let t := (k.1 - r).val
    have ht_lt : t < n := (k.1 - r).isLt
    have hvt : v t = k.1 := by
      have hcast : ((t : ℕ) : Fin n) = k.1 - r := Fin.cast_val_eq_self (k.1 - r)
      rw [show v t = r + ((t : ℕ) : Fin n) from rfl, hcast, add_sub_cancel]
    have ht_ne_last : t ≠ n - 1 := by
      intro hlast
      rw [hlast, hv_last] at hvt
      exact hr₀ (hvt ▸ k.2)
    have ht1_lt : t + 1 < n := by omega
    by_cases hft : f t = true
    · right; left
      rw [← hvt]
      exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht_lt, hft⟩, rfl⟩
    · right; right
      have hft_false : f t = false := Bool.eq_false_iff.mpr hft
      have hft1 : f (t + 1) = true := (hf_succ t).mpr ⟨hvt ▸ k.2, hft_false⟩
      have hvt1 : v (t + 1) = k.1 + 1 := by rw [hv_succ t, hvt]
      rw [← hvt1]
      exact Finset.mem_image.mpr
        ⟨t + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht1_lt, hft1⟩, rfl⟩
  obtain ⟨k₀, hk₀⟩ := id hK
  have hv₀ : ∃ v₀ : Fin n, .inl v₀ ∈ PI := by
    rcases hhit ⟨k₀, hk₀⟩ with h | h | h
    · simp [PI] at h
    · exact ⟨k₀, h⟩
    · exact ⟨k₀ + 1, h⟩
  refine ⟨PI, (isPrimeIndepSet_iff _ PI).mpr ⟨hind, fun C hC ↦ ?_, fun x hx ↦ ?_⟩, hv₀⟩
  · obtain ⟨k, rfl⟩ := (isMaximumClique_oddCycleWithTriangles_iff hn5 hK C).mp hC
    rcases hhit k with h | h | h
    · exact ⟨.inr k, h, by simp⟩
    · exact ⟨.inl k.1, h, by simp⟩
    · exact ⟨.inl (k.1 + 1), h, by simp⟩
  · rw [Finset.mem_image] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [Finset.mem_filter, Finset.mem_range] at ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := by
      cases t with
      | zero =>
        change _ ∧ false = true at ht
        exact (Bool.false_ne_true ht.2).elim
      | succ t' => exact ⟨t', rfl⟩
    obtain ⟨hvt'K, _⟩ := (hf_succ t').mp ht.2
    let k : ↥K := ⟨v t', hvt'K⟩
    refine ⟨triangleFinset k,
      (isMaximumClique_oddCycleWithTriangles_iff hn5 hK _).mpr ⟨k, rfl⟩, ?_⟩
    rw [hv_succ t']
    simp [triangleFinset, k]

/-- For every odd `n ≥ 5` and nonempty `K : Finset (Fin n)`, `oddCycleWithTriangles n K` admits
a prime independent set `PI` whose complement induces an acyclic subgraph. -/
theorem exists_isPrimeIndepSet_and_isAcyclic_oddCycleWithTriangles
    {n : ℕ} (hodd : Odd n) (hn5 : 5 ≤ n) {K : Finset (Fin n)} (hK : K.Nonempty) :
    ∃ PI : Finset (Fin n ⊕ ↥K),
      IsPrimeIndepSet (oddCycleWithTriangles n K) PI ∧
      ((oddCycleWithTriangles n K).induce (PI : Set (Fin n ⊕ ↥K))ᶜ).IsAcyclic := by
  have : NeZero n := ⟨by omega⟩
  by_cases hK_univ : K = Finset.univ
  · subst hK_univ
    obtain ⟨PI, hPI, hv₀⟩ := exists_isPrimeIndepSet_oddCycleWithTriangles_univ hodd hn5
    refine ⟨PI, hPI, isAcyclic_oddCycleWithTriangles_induce_compl_of_hit hn5 Finset.univ
      (fun k ↦ ?_) hv₀⟩
    obtain ⟨v, hvPI, hvC⟩ :=
      hPI.2.1 (triangleFinset k)
        ((isMaximumClique_oddCycleWithTriangles_iff hn5 ⟨0, Finset.mem_univ _⟩ _).mpr ⟨k, rfl⟩)
    rw [triangleFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hvC
    rcases hvC with rfl | rfl | rfl
    · exact .inl hvPI
    · exact .inr (.inl hvPI)
    · exact .inr (.inr hvPI)
  · obtain ⟨PI, hPI, hv₀⟩ := exists_isPrimeIndepSet_oddCycleWithTriangles_ne_univ hn5 hK hK_univ
    refine ⟨PI, hPI, isAcyclic_oddCycleWithTriangles_induce_compl_of_hit hn5 K (fun k ↦ ?_) hv₀⟩
    obtain ⟨v, hvPI, hvC⟩ :=
      hPI.2.1 (triangleFinset k)
        ((isMaximumClique_oddCycleWithTriangles_iff hn5 hK _).mpr ⟨k, rfl⟩)
    rw [triangleFinset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hvC
    rcases hvC with rfl | rfl | rfl
    · exact .inl hvPI
    · exact .inr (.inl hvPI)
    · exact .inr (.inr hvPI)

private lemma exists_isPrimeClique_oddCycleWithTriangles_univ {n : ℕ} (hn5 : 5 ≤ n) :
    ∃ PK : Finset (Fin n ⊕ ↥(Finset.univ : Finset (Fin n))),
      IsPrimeClique (oddCycleWithTriangles n Finset.univ) PK ∧
      ∃ k₀ : ↥(Finset.univ : Finset (Fin n)), PK = {.inr k₀} := by
  classical
  have : NeZero n := ⟨by omega⟩
  let G := oddCycleWithTriangles n Finset.univ
  let k₀ : ↥(Finset.univ : Finset (Fin n)) := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  let IR : Finset (Fin n ⊕ ↥(Finset.univ : Finset (Fin n))) := Finset.univ.image Sum.inr
  have hIR_ind : G.IsIndepSet (IR : Set _) := by
    intro x hx y hy _ hadj
    rw [Finset.mem_coe, Finset.mem_image] at hx hy
    obtain ⟨k₁, _, rfl⟩ := hx
    obtain ⟨k₂, _, rfl⟩ := hy
    exact hadj
  have hIR_card : IR.card = n := by
    rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_coe,
      Finset.card_univ, Fintype.card_fin]
  let φ : Fin n ⊕ ↥(Finset.univ : Finset (Fin n)) → Fin n
    | .inl i => i
    | .inr k => k.1
  have hφ_inj : ∀ {I : Finset (Fin n ⊕ ↥(Finset.univ : Finset (Fin n)))},
      G.IsIndepSet (I : Set _) → Set.InjOn φ (I : Set _) := by
    intro I hI x hx y hy hxy
    rcases x with i | k₁ <;> rcases y with j | k₂
    · exact congrArg Sum.inl hxy
    · exfalso
      exact hI hx hy (by simp) ((oddCycleWithTriangles_adj_inl_inr).mpr (.inl hxy))
    · exfalso
      exact hI hx hy (by simp) ((oddCycleWithTriangles_adj_inr_inl).mpr (.inl hxy.symm))
    · exact congrArg Sum.inr (Subtype.ext hxy)
  have hIR_max : G.IsMaximumIndepSet IR := by
    refine ⟨hIR_ind, fun I hI ↦ ?_⟩
    have hle := Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) (hφ_inj hI)
    simpa [hIR_card] using hle
  let ψ : Fin n ⊕ ↥(Finset.univ : Finset (Fin n)) → Fin n
    | .inl i => i - 1
    | .inr k => k.1
  have hψ_inj : ∀ {I : Finset (Fin n ⊕ ↥(Finset.univ : Finset (Fin n)))},
      G.IsIndepSet (I : Set _) → Set.InjOn ψ (I : Set _) := by
    intro I hI x hx y hy hxy
    rcases x with i | k₁ <;> rcases y with j | k₂
    · exact congrArg Sum.inl (sub_left_inj.mp hxy)
    · exfalso
      exact hI hx hy (by simp)
        ((oddCycleWithTriangles_adj_inl_inr).mpr (.inr (eq_add_of_sub_eq hxy)))
    · exfalso
      exact hI hx hy (by simp)
        ((oddCycleWithTriangles_adj_inr_inl).mpr (.inr (eq_add_of_sub_eq hxy.symm)))
    · exact congrArg Sum.inr (Subtype.ext hxy)
  have hmem_IR : ∀ {I : Finset (Fin n ⊕ ↥(Finset.univ : Finset (Fin n)))},
      G.IsMaximumIndepSet I → (.inr k₀ : Fin n ⊕ _) ∈ I := by
    intro I hI
    have hI_card : I.card = n := by
      have h1 : I.card ≤ n := by
        have hle := Finset.card_le_card_of_injOn φ (fun _ _ ↦ Finset.mem_univ _) (hφ_inj hI.1)
        simpa using hle
      have h2 : IR.card ≤ I.card := hI.2 IR hIR_ind
      omega
    have hno_inl : ∀ i : Fin n, (.inl i : Fin n ⊕ _) ∉ I := by
      intro i hi
      have himg_ψ : I.image ψ = Finset.univ := Finset.eq_univ_of_card _ (by
        rw [Finset.card_image_of_injOn (hψ_inj hI.1), hI_card, Fintype.card_fin])
      have hi_mem : i ∈ I.image ψ := by
        rw [himg_ψ]
        exact Finset.mem_univ i
      obtain ⟨y, hyI, hy_eq⟩ := Finset.mem_image.mp hi_mem
      rcases y with j | k
      · have hj : j = i + 1 := eq_add_of_sub_eq hy_eq
        rw [hj] at hyI
        exact hI.1 hi hyI (fun h ↦ fin_add_one_ne_self (by omega) i (Sum.inl.inj h).symm)
          ((oddCycleWithTriangles_adj_inl_inl).mpr (TauCeti.cycleGraph_adj_add_one (by omega) i))
      · exact hI.1 hi hyI (by simp) ((oddCycleWithTriangles_adj_inl_inr).mpr (.inl hy_eq.symm))
    have himg_φ : I.image φ = Finset.univ := Finset.eq_univ_of_card _ (by
      rw [Finset.card_image_of_injOn (hφ_inj hI.1), hI_card, Fintype.card_fin])
    have hk0_mem : k₀.1 ∈ I.image φ := by
      rw [himg_φ]
      exact Finset.mem_univ k₀.1
    obtain ⟨x, hxI, hx_eq⟩ := Finset.mem_image.mp hk0_mem
    rcases x with i | k
    · exact (hno_inl i hxI).elim
    · have hk : k = k₀ := Subtype.ext hx_eq
      rw [← hk]
      exact hxI
  refine ⟨{.inr k₀}, (isPrimeClique_iff G {.inr k₀}).mpr ⟨by simp, fun I hI ↦ ?_, fun v hv ↦ ?_⟩,
    ⟨k₀, rfl⟩⟩
  · exact ⟨.inr k₀, Finset.mem_singleton_self _, hmem_IR hI⟩
  · rw [Finset.mem_singleton.mp hv]
    exact ⟨IR, hIR_max, Finset.mem_image.mpr ⟨k₀, Finset.mem_univ k₀, rfl⟩⟩

private lemma exists_mem_triangleFinset_of_isMaximumIndepSet {n : ℕ} [NeZero n]
    {K : Finset (Fin n)} {I : Finset (Fin n ⊕ ↥K)}
    (hI : (oddCycleWithTriangles n K).IsMaximumIndepSet I) (k : ↥K) :
    .inr k ∈ I ∨ .inl k.1 ∈ I ∨ .inl (k.1 + 1) ∈ I := by
  by_contra! hnot
  rcases hnot with ⟨hk, hk1, hk2⟩
  have hind : (oddCycleWithTriangles n K).IsIndepSet
      ((insert (.inr k) I : Finset (Fin n ⊕ ↥K)) : Set (Fin n ⊕ ↥K)) := by
    simp only [IsIndepSet, Finset.coe_insert, Set.pairwise_insert]
    refine ⟨hI.1, fun y hy _ ↦ ?_⟩
    suffices h : ¬ (oddCycleWithTriangles n K).Adj (.inr k) y from
      ⟨h, fun hadj ↦ h hadj.symm⟩
    intro hadj
    rcases y with i | k'
    · rw [oddCycleWithTriangles_adj_inr_inl] at hadj
      rcases hadj with rfl | rfl
      · exact hk1 hy
      · exact hk2 hy
    · simp at hadj
  have hle := hI.2 (insert (.inr k) I) hind
  rw [Finset.card_insert_of_notMem hk] at hle
  omega

private lemma exists_mem_erase_add_one_notMem {n : ℕ} [NeZero n] {K : Finset (Fin n)}
    (hK : K.Nonempty) (hK_ne : K ≠ Finset.univ) : ∃ k : ↥K, k.1 + 1 ∉ K := by
  by_contra! hall
  obtain ⟨x₀, hx₀⟩ := hK
  have hstep : ∀ t : ℕ, x₀ + (t : Fin n) ∈ K := by
    intro t
    induction t with
    | zero => simpa using hx₀
    | succ t ih =>
      rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact hall ⟨x₀ + (t : Fin n), ih⟩
  apply hK_ne
  rw [Finset.eq_univ_iff_forall]
  intro y
  have hy : x₀ + (((y - x₀).val : ℕ) : Fin n) = y := by
    rw [Fin.cast_val_eq_self, add_sub_cancel]
  exact hy ▸ hstep (y - x₀).val

private lemma exists_isPrimeClique_oddCycleWithTriangles_ne_univ {n : ℕ} (hn5 : 5 ≤ n)
    {K : Finset (Fin n)} (hK : K.Nonempty) (hK_ne : K ≠ Finset.univ) :
    ∃ PK : Finset (Fin n ⊕ ↥K),
      IsPrimeClique (oddCycleWithTriangles n K) PK ∧ (∃ v₀ : Fin n, .inl v₀ ∈ PK) := by
  classical
  have : NeZero n := ⟨by omega⟩
  let G := oddCycleWithTriangles n K
  let U_max : Finset (Fin n ⊕ ↥K) :=
    Finset.univ.filter fun v ↦ ∃ I : Finset (Fin n ⊕ ↥K), G.IsMaximumIndepSet I ∧ v ∈ I
  have hmem_U : ∀ v : Fin n ⊕ ↥K, v ∈ U_max ↔ ∃ I, G.IsMaximumIndepSet I ∧ v ∈ I := by
    intro v
    simp [U_max]
  by_cases hex : ∃ k : ↥K, .inl k.1 ∈ U_max ∨ .inl (k.1 + 1) ∈ U_max
  · obtain ⟨k, hk⟩ := hex
    let PK : Finset (Fin n ⊕ ↥K) := triangleFinset k ∩ U_max
    refine ⟨PK, (isPrimeClique_iff G PK).mpr ⟨?_, fun I hI ↦ ?_, fun v hv ↦ ?_⟩, ?_⟩
    · exact (isClique_triangleFinset (by omega) k).subset
        (Finset.coe_subset.mpr Finset.inter_subset_left)
    · rcases exists_mem_triangleFinset_of_isMaximumIndepSet hI k with h | h | h
      · exact ⟨.inr k, Finset.mem_inter.mpr
          ⟨by simp [triangleFinset], (hmem_U _).mpr ⟨I, hI, h⟩⟩, h⟩
      · exact ⟨.inl k.1, Finset.mem_inter.mpr
          ⟨by simp [triangleFinset], (hmem_U _).mpr ⟨I, hI, h⟩⟩, h⟩
      · exact ⟨.inl (k.1 + 1), Finset.mem_inter.mpr
          ⟨by simp [triangleFinset], (hmem_U _).mpr ⟨I, hI, h⟩⟩, h⟩
    · exact (hmem_U v).mp (Finset.mem_inter.mp hv).2
    · rcases hk with hk1 | hk2
      · exact ⟨k.1, Finset.mem_inter.mpr ⟨by simp [triangleFinset], hk1⟩⟩
      · exact ⟨k.1 + 1, Finset.mem_inter.mpr ⟨by simp [triangleFinset], hk2⟩⟩
  · push Not at hex
    obtain ⟨k, hk_notMem⟩ := exists_mem_erase_add_one_notMem hK hK_ne
    have hmem_all : ∀ {I : Finset (Fin n ⊕ ↥K)}, G.IsMaximumIndepSet I →
        (.inl (k.1 + 1 + 1) : Fin n ⊕ ↥K) ∈ I := by
      intro I hI
      have hinr_all : ∀ k' : ↥K, (.inr k' : Fin n ⊕ ↥K) ∈ I := by
        intro k'
        rcases exists_mem_triangleFinset_of_isMaximumIndepSet hI k' with h | h | h
        · exact h
        · exact absurd ((hmem_U _).mpr ⟨I, hI, h⟩) (hex k').1
        · exact absurd ((hmem_U _).mpr ⟨I, hI, h⟩) (hex k').2
      by_contra hk2_notMem
      have hk0_notMem : (.inl k.1 : Fin n ⊕ ↥K) ∉ I :=
        fun h ↦ (hex k).1 ((hmem_U _).mpr ⟨I, hI, h⟩)
      have hk1_notMem : (.inl (k.1 + 1) : Fin n ⊕ ↥K) ∉ I :=
        fun h ↦ (hex k).2 ((hmem_U _).mpr ⟨I, hI, h⟩)
      let I' : Finset (Fin n ⊕ ↥K) := insert (.inl (k.1 + 1)) (I.erase (.inr k))
      have hI'_ind : G.IsIndepSet (I' : Set (Fin n ⊕ ↥K)) := by
        simp only [I', IsIndepSet, Finset.coe_insert, Set.pairwise_insert]
        refine ⟨hI.1.mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)), fun y hy _ ↦ ?_⟩
        suffices h : ¬ G.Adj (.inl (k.1 + 1)) y from ⟨h, fun hadj ↦ h hadj.symm⟩
        intro hadj
        rw [Finset.mem_coe, Finset.mem_erase] at hy
        rcases y with j | k'
        · rw [oddCycleWithTriangles_adj_inl_inl] at hadj
          rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | hj
          · exact hk2_notMem hy.2
          · have hjk : j = k.1 := add_right_cancel hj.symm
            rw [hjk] at hy
            exact hk0_notMem hy.2
        · rw [oddCycleWithTriangles_adj_inl_inr] at hadj
          rcases hadj with hk' | hk'
          · exact hk_notMem (hk' ▸ k'.2)
          · exact hy.1 (congrArg Sum.inr (Subtype.ext (add_right_cancel hk').symm))
      have hI'_card : I'.card = I.card := by
        have hnot : (.inl (k.1 + 1) : Fin n ⊕ ↥K) ∉ I.erase (.inr k) :=
          fun h ↦ hk1_notMem (Finset.erase_subset _ _ h)
        rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem (hinr_all k)]
        have hpos : 0 < I.card := Finset.card_pos.mpr ⟨.inr k, hinr_all k⟩
        omega
      have hI'_max : G.IsMaximumIndepSet I' :=
        ⟨hI'_ind, fun J hJ ↦ hI'_card ▸ hI.2 J hJ⟩
      exact (hex k).2 ((hmem_U _).mpr ⟨I', hI'_max, Finset.mem_insert_self _ _⟩)
    let PK : Finset (Fin n ⊕ ↥K) := {.inl (k.1 + 1 + 1)}
    refine ⟨PK, (isPrimeClique_iff G PK).mpr ⟨?_, fun I hI ↦ ?_, fun v hv ↦ ?_⟩,
      ⟨k.1 + 1 + 1, Finset.mem_singleton_self _⟩⟩
    · rw [Finset.coe_singleton]
      exact isClique_singleton _
    · exact ⟨.inl (k.1 + 1 + 1), Finset.mem_singleton_self _, hmem_all hI⟩
    · obtain ⟨I₀, hI₀⟩ := G.maximumIndepSet_exists
      rw [Finset.mem_singleton.mp hv]
      exact ⟨I₀, hI₀, hmem_all hI₀⟩

/-- For every `5 ≤ n` and nonempty `K : Finset (Fin n)`, `oddCycleWithTriangles n K` admits a
prime clique `PK` containing a cycle vertex `.inl v₀` when `K ≠ Finset.univ` and consisting of a
single apex vertex `{.inr k₀}` when `K = Finset.univ`. -/
theorem exists_isPrimeClique_oddCycleWithTriangles
    {n : ℕ} (hn5 : 5 ≤ n) {K : Finset (Fin n)} (hK : K.Nonempty) :
    ∃ PK : Finset (Fin n ⊕ ↥K),
      IsPrimeClique (oddCycleWithTriangles n K) PK ∧
      ((K ≠ Finset.univ ∧ ∃ v₀ : Fin n, .inl v₀ ∈ PK) ∨
        (K = Finset.univ ∧ ∃ k₀ : ↥K, PK = {.inr k₀})) := by
  by_cases hK_univ : K = Finset.univ
  · subst hK_univ
    obtain ⟨PK, hPK, hk₀⟩ := exists_isPrimeClique_oddCycleWithTriangles_univ hn5
    exact ⟨PK, hPK, .inr ⟨rfl, hk₀⟩⟩
  · obtain ⟨PK, hPK, hv₀⟩ := exists_isPrimeClique_oddCycleWithTriangles_ne_univ hn5 hK hK_univ
    exact ⟨PK, hPK, .inl ⟨hK_univ, hv₀⟩⟩

end PrimeSets

section MainTheorem

/-! ### Quasiperfection of `oddCycleWithTriangles` and separation witness -/

private lemma isQuasiperfect_oddCycleWithTriangles_ne_univ
    {n : ℕ} (hodd : Odd n) (hn5 : 5 ≤ n) {K : Finset (Fin n)} (hK : K.Nonempty)
    (hK_ne : K ≠ Finset.univ) :
    IsQuasiperfect (oddCycleWithTriangles n K) := by
  have : Nonempty (Fin n ⊕ ↥K) := ⟨.inl ⟨0, by omega⟩⟩
  rw [isQuasiperfect_iff_exists_isPrime]
  obtain ⟨PI, hPI, hacyc⟩ := exists_isPrimeIndepSet_and_isAcyclic_oddCycleWithTriangles hodd hn5 hK
  obtain ⟨PK, hPK, hdisj⟩ := exists_isPrimeClique_oddCycleWithTriangles hn5 hK
  rcases hdisj with ⟨_, v₀, hv₀⟩ | ⟨huniv, _⟩
  · refine ⟨⟨PI, hPI, isQuasiperfect_of_isAcyclic hacyc⟩,
      ⟨PK, hPK, isQuasiperfect_of_isChordal ?_⟩⟩
    have hsub : (PK : Set (Fin n ⊕ ↥K))ᶜ ⊆ {x | x ≠ .inl v₀} := fun x hx heq ↦ hx (heq ▸ hv₀)
    let emb : (oddCycleWithTriangles n K).induce (PK : Set (Fin n ⊕ ↥K))ᶜ ↪g
        (oddCycleWithTriangles n K).induce {x : Fin n ⊕ ↥K | x ≠ .inl v₀} :=
      { toFun := fun x ↦ ⟨x.1, hsub x.2⟩
        inj' := fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
        map_rel_iff' := Iff.rfl }
    exact emb.isChordal (isChordal_oddCycleWithTriangles_induce_compl_inl hn5 K v₀)
  · exact (hK_ne huniv).elim

private def induceComplInrUnivIso {n : ℕ} (k₀ : ↥(Finset.univ : Finset (Fin n))) :
    (oddCycleWithTriangles n Finset.univ).induce
      (({.inr k₀} : Finset (Fin n ⊕ ↥(Finset.univ : Finset (Fin n)))) : Set _)ᶜ ≃g
      oddCycleWithTriangles n ((Finset.univ : Finset (Fin n)).erase k₀.1) where
  toFun
    | ⟨.inl i, _⟩ => .inl i
    | ⟨.inr k, hk⟩ => .inr ⟨k.1, Finset.mem_erase.mpr
        ⟨fun heq ↦ hk (by simp [Subtype.ext heq]), Finset.mem_univ _⟩⟩
  invFun
    | .inl i => ⟨.inl i, by simp⟩
    | .inr k' => ⟨.inr ⟨k'.1, Finset.mem_univ _⟩, by
        simp only [Finset.coe_singleton, Set.mem_compl_iff, Set.mem_singleton_iff,
          Sum.inr.injEq, Subtype.ext_iff]
        exact Finset.ne_of_mem_erase k'.2⟩
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, _⟩ => rfl
  right_inv
    | .inl _ => rfl
    | .inr _ => rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨i | k₁, hx⟩ <;> rcases y with ⟨j | k₂, hy⟩ <;> rfl

/-- For every odd `n ≥ 5` and every nonempty `K : Finset (Fin n)`, `oddCycleWithTriangles n K` is
quasiperfect. -/
theorem isQuasiperfect_oddCycleWithTriangles
    {n : ℕ} (hodd : Odd n) (hn5 : 5 ≤ n) {K : Finset (Fin n)} (hK : K.Nonempty) :
    IsQuasiperfect (oddCycleWithTriangles n K) := by
  by_cases hK_ne : K = Finset.univ
  · subst hK_ne
    have : Nonempty (Fin n ⊕ ↥(Finset.univ : Finset (Fin n))) := ⟨.inl ⟨0, by omega⟩⟩
    rw [isQuasiperfect_iff_exists_isPrime]
    obtain ⟨PI, hPI, hacyc⟩ :=
      exists_isPrimeIndepSet_and_isAcyclic_oddCycleWithTriangles hodd hn5 hK
    obtain ⟨PK, hPK, hdisj⟩ :=
      exists_isPrimeClique_oddCycleWithTriangles hn5 hK
    rcases hdisj with ⟨hne, _⟩ | ⟨_, k₀, rfl⟩
    · exact (hne rfl).elim
    · refine ⟨⟨PI, hPI, isQuasiperfect_of_isAcyclic hacyc⟩,
        ⟨{.inr k₀}, hPK, ?_⟩⟩
      let K' : Finset (Fin n) := (Finset.univ : Finset (Fin n)).erase k₀.1
      have hK'_card : K'.card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      have hK'_ne : K'.Nonempty := Finset.card_pos.mp (by omega)
      have hK'_not_univ : K' ≠ Finset.univ :=
        (Finset.erase_ssubset (Finset.mem_univ k₀.1)).ne
      exact (Iso.isQuasiperfect_iff (induceComplInrUnivIso k₀)).mpr
        (isQuasiperfect_oddCycleWithTriangles_ne_univ hodd hn5 hK'_ne hK'_not_univ)
  · exact isQuasiperfect_oddCycleWithTriangles_ne_univ hodd hn5 hK hK_ne

/-- Existence of a finite quasiperfect simple graph that is not Berge-perfect, witnessed by
attaching a pendant triangle to one edge of the `5`-cycle. -/
theorem exists_isQuasiperfect_not_isPerfect :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V), IsQuasiperfect G ∧ ¬ G.IsPerfect :=
  ⟨Fin 5 ⊕ ↥({0} : Finset (Fin 5)), inferInstance, oddCycleWithTriangles 5 {0},
    isQuasiperfect_oddCycleWithTriangles (by decide) le_rfl ⟨0, by simp⟩,
    not_isPerfect_oddCycleWithTriangles (by decide) le_rfl {0}⟩

end MainTheorem

end Papers.arxiv_2208_14894
