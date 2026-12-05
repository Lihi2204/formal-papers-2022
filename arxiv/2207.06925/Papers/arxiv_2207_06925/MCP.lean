module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Paul Doignon, Kota Saito, "Adjacencies
   on random ordering polytopes and flow polytopes", arXiv:2207.06925v1,
   https://arxiv.org/abs/2207.06925. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_06925.MCPFacets
public import Mathlib.Data.List.TFAE

/-!
# The Multiple Choice Polytope, Identifiability, and Section 3/8 Errata

Umbrella module for Sections 3 and 8 (`SEC_MCP`, `SE_MCP_flows`, and `subs_identifiability`) of
Jean-Paul Doignon and Kota Saito, *Adjacencies on random ordering polytopes and flow polytopes*
(`arXiv:2207.06925v1`), re-exporting `MCPFacets` (and transitively `MCPAdjacency` and `MCPBase`),
formalizing Turansick's identifiability characterization and its geometric vertex-adjacency TFAE,
and recording formal counterexamples for the Section 3/8 errata.

## Main declarations

- `Papers.«arxiv-2207.06925».IsIdentifiedDistribution`,
  `Papers.«arxiv-2207.06925».TuransickCond2`: identifiability in the Multiple Choice Model and
  Turansick's condition (2).
- `Papers.«arxiv-2207.06925».prop_Turansick_TFAE`,
  `Papers.«arxiv-2207.06925».turansickCond2_iff_ne_and_not_adjacent`: equivalence of Turansick's
  condition (2), the common beginning-set non-coincidence condition, and non-adjacency on
  $\mathcal{P}_{\mathrm{MC}}^{\mathcal{C}}$.
- `Papers.«arxiv-2207.06925».prop_Turansick`,
  `Papers.«arxiv-2207.06925».isIdentifiedDistribution_iff_pairwise_adj`: Turansick's
  identifiability characterization and its vertex-adjacency form.
- `Papers.«arxiv-2207.06925».erratum_EQ_path_for_L`,
  `Papers.«arxiv-2207.06925».erratum_cor_diam_mcp_proof`: explicit counterexamples for the
  beginning-set vs. ending-set reversal in `EQ_path_for_L` / `EQ_path_for_L_rep` and the
  disjoint-internal-nodes claim in the proof of the diameter-`2` corollary.

## Source correspondence

- `SEC_MCP`: via `MCPBase`.
- `SE_MCP_flows`: via `MCPAdjacency` and `MCPFacets`.
- `subs_identifiability`: `IsIdentifiedDistribution`, `TuransickCond2`, `prop_Turansick_TFAE`,
  `prop_Turansick`, `isIdentifiedDistribution_iff_pairwise_adj`.
-/

@[expose] public section

open Set Finset Function Relation TauCeti

namespace Papers.arxiv_2207_06925

/-! ### Identifiability in the Multiple Choice Model (`subs_identifiability`) -/

section Identifiability

/-- A probability distribution `Pr` on `LinearOrdering C` is *identified* in the Multiple Choice
Model if it is uniquely determined among `probSimplex (LinearOrdering C)` by `mcmLinearMap C Pr`. -/
def IsIdentifiedDistribution (C : Type*) [Fintype C] [DecidableEq C]
    (Pr : LinearOrdering C → ℝ) : Prop :=
  Pr ∈ probSimplex (LinearOrdering C) ∧
    ∀ Pr' ∈ probSimplex (LinearOrdering C), mcmLinearMap C Pr' = mcmLinearMap C Pr → Pr' = Pr

/-- Unfolding lemma for `IsIdentifiedDistribution`. -/
lemma isIdentifiedDistribution_def (C : Type*) [Fintype C] [DecidableEq C]
    (Pr : LinearOrdering C → ℝ) :
    IsIdentifiedDistribution C Pr =
      (Pr ∈ probSimplex (LinearOrdering C) ∧
        ∀ Pr' ∈ probSimplex (LinearOrdering C),
          mcmLinearMap C Pr' = mcmLinearMap C Pr → Pr' = Pr) := rfl

/-- Characterization of `IsIdentifiedDistribution`. -/
@[simp, grind =] theorem isIdentifiedDistribution_iff {C : Type*} [Fintype C] [DecidableEq C]
    {Pr : LinearOrdering C → ℝ} :
    IsIdentifiedDistribution C Pr ↔
      Pr ∈ probSimplex (LinearOrdering C) ∧
        ∀ Pr' ∈ probSimplex (LinearOrdering C),
          mcmLinearMap C Pr' = mcmLinearMap C Pr → Pr' = Pr := Iff.rfl

/-- Turansick's condition (2) on two linear orderings `L` and `L'`: there exist `i, j, k` with
`i >_L k`, `j >_L k`, `i >_{L'} k`, `j >_{L'} k`, `i ≠ j`, `L⁻(k) ≠ L'⁻(k)`, and
`L⁻(i) = L'⁻(j)`. -/
def TuransickCond2 {C : Type*} [Fintype C] (L L' : LinearOrdering C) : Prop :=
  ∃ i j k : C, L.gt i k ∧ L.gt j k ∧ L'.gt i k ∧ L'.gt j k ∧
    i ≠ j ∧ L.beginningSet k ≠ L'.beginningSet k ∧ L.beginningSet i = L'.beginningSet j

/-- Unfolding lemma for `TuransickCond2`. -/
lemma turansickCond2_def {C : Type*} [Fintype C] (L L' : LinearOrdering C) :
    TuransickCond2 L L' =
      (∃ i j k : C, L.gt i k ∧ L.gt j k ∧ L'.gt i k ∧ L'.gt j k ∧
        i ≠ j ∧ L.beginningSet k ≠ L'.beginningSet k ∧ L.beginningSet i = L'.beginningSet j) := rfl

private lemma gt_of_isBeginningSet_mem_notMem {C : Type*} (L : LinearOrdering C)
    {U : Finset C} (hU : L.IsBeginningSet U) {x y : C} (hx : x ∈ U) (hy : y ∉ U) :
    L.gt x y := by
  rcases L.trichotomous_or x y with hxy | rfl | hyx
  · exact hxy
  · exact absurd hx hy
  · exact absurd (hU x hx y (Or.inr hyx)) hy

private lemma exists_min_of_nonempty_finset {C : Type*} (L : LinearOrdering C)
    {U : Finset C} (hU : U.Nonempty) : ∃ m ∈ U, ∀ x ∈ U, L.ge x m := by
  have ⟨m, hm, _⟩ := L.rev.existsUnique_max_of_nonempty hU
  exact ⟨m, hm.1, fun x hx ↦ (hm.2 x hx).elim (fun h ↦ Or.inl h.symm) Or.inr⟩

private lemma isBeginningSet_iff_eq_beginningSet_of_nonempty {C : Type*} [Fintype C]
    (L : LinearOrdering C) {U : Finset C} (hU : U.Nonempty) :
    L.IsBeginningSet U ↔ ∃ m ∈ U, U = L.beginningSet m := by
  constructor
  · intro hbeg
    obtain ⟨m, hmU, hmmin⟩ := exists_min_of_nonempty_finset L hU
    refine ⟨m, hmU, Finset.ext fun x ↦ ?_⟩
    rw [LinearOrdering.mem_beginningSet_iff]
    exact ⟨fun hx ↦ hmmin x hx, fun hxm ↦ hbeg m hmU x hxm⟩
  · rintro ⟨m, _, rfl⟩ x hx y hyx
    rw [LinearOrdering.mem_beginningSet_iff] at hx ⊢
    exact L.ge_trans hyx hx

/-- Equivalence between Turansick's condition (2) and existence of a nontrivial common beginning
set `U` on which `L` and `L'` do not coincide on `U` nor on `C \ U`. -/
theorem turansickCond2_iff_exists_beginningSet {C : Type*} [Fintype C] [DecidableEq C]
    (L L' : LinearOrdering C) :
    TuransickCond2 L L' ↔
      ∃ U : Finset C, U.Nonempty ∧ U ≠ Finset.univ ∧
        L.IsBeginningSet U ∧ L'.IsBeginningSet U ∧
        ¬ L.CoincideOn L' U ∧ ¬ L.CoincideOn L' (Finset.univ \ U) := by
  classical
  constructor
  · rintro ⟨i, j, k, hik, hjk, hik', hjk', hij, hbk, hbij⟩
    let U := L.beginningSet i
    have hUi : U.Nonempty := ⟨i, L.self_mem_beginningSet i⟩
    have hk_not : k ∉ U := fun hk ↦ by
      rw [LinearOrdering.mem_beginningSet_iff] at hk
      exact absurd hik (L.ge_iff_not_gt.mp hk)
    have hUu : U ≠ Finset.univ := fun h ↦ hk_not (h ▸ Finset.mem_univ k)
    have hUL : L.IsBeginningSet U :=
      (isBeginningSet_iff_eq_beginningSet_of_nonempty L hUi).mpr ⟨i, L.self_mem_beginningSet i, rfl⟩
    have hjU : j ∈ U := by
      change j ∈ L.beginningSet i; rw [hbij]; exact L'.self_mem_beginningSet j
    have hUL' : L'.IsBeginningSet U :=
      (isBeginningSet_iff_eq_beginningSet_of_nonempty L' ⟨j, hjU⟩).mpr ⟨j, hjU, hbij⟩
    have hncU : ¬ L.CoincideOn L' U := fun hc ↦ by
      have h1 : L.gt j i := by
        have hm := (LinearOrdering.mem_beginningSet_iff L i j).mp hjU
        exact hm.resolve_left hij.symm
      have h2 : L'.gt j i := (hc j hjU i (L.self_mem_beginningSet i)).mp h1
      have h2' := (LinearOrdering.mem_beginningSet_iff L' j i).mp
        (by rw [← hbij]; exact L.self_mem_beginningSet i)
      exact absurd h2 (L'.ge_iff_not_gt.mp h2')
    have hncUc : ¬ L.CoincideOn L' (Finset.univ \ U) := fun hc ↦ hbk <| Finset.ext fun x ↦ by
      rw [LinearOrdering.mem_beginningSet_iff, LinearOrdering.mem_beginningSet_iff]
      by_cases hxU : x ∈ U
      · have hL : L.gt x k := gt_of_isBeginningSet_mem_notMem L hUL hxU hk_not
        have hL' : L'.gt x k := gt_of_isBeginningSet_mem_notMem L' hUL' hxU hk_not
        exact iff_of_true (Or.inr hL) (Or.inr hL')
      · have hxk : x ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxU⟩
        have hkU' : k ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk_not⟩
        by_cases hxk_eq : x = k
        · subst hxk_eq; exact iff_of_true (L.ge_refl x) (L'.ge_refl x)
        · simp only [LinearOrdering.ge_def, hxk_eq, false_or]
          exact hc x hxk k hkU'
    exact ⟨U, hUi, hUu, hUL, hUL', hncU, hncUc⟩
  · rintro ⟨U, hUne, hUu, hUL, hUL', hncU, hncUc⟩
    let P : Finset C → Prop := fun V ↦
      V.Nonempty ∧ V ≠ Finset.univ ∧ L.IsBeginningSet V ∧ L'.IsBeginningSet V ∧
        ¬ L.CoincideOn L' V ∧ ¬ L.CoincideOn L' (Finset.univ \ V)
    let Cands := Finset.univ.filter (fun V : Finset C ↦ P V)
    have hU_mem : U ∈ Cands := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hUne, hUu, hUL, hUL', hncU, hncUc⟩
    obtain ⟨V, hVP_mem, hVmin⟩ := Cands.exists_min_image Finset.card ⟨U, hU_mem⟩
    obtain ⟨hVne, hVu, hVL, hVL', hVnc, hVncc⟩ := (Finset.mem_filter.mp hVP_mem).2
    obtain ⟨i, hiV, hVi⟩ := (isBeginningSet_iff_eq_beginningSet_of_nonempty L hVne).mp hVL
    obtain ⟨j, hjV, hVj⟩ := (isBeginningSet_iff_eq_beginningSet_of_nonempty L' hVne).mp hVL'
    have hij : i ≠ j := by
      intro hij_eq; rw [← hij_eq] at hVj
      let V' := V.erase i
      have hV'ne : V'.Nonempty := by
        by_contra hEmp
        rw [Finset.not_nonempty_iff_eq_empty] at hEmp
        have hVeq : V = {i} := by
          ext x; simp only [Finset.mem_singleton]
          constructor
          · intro hx; by_contra hxi
            exact Finset.notMem_empty x (hEmp ▸ Finset.mem_erase.mpr ⟨hxi, hx⟩)
          · rintro rfl; exact hiV
        exact hVnc (hVeq ▸ LinearOrdering.coincideOn_subsingleton (by simp))
      have hV'u : V' ≠ Finset.univ := fun h ↦ by
        have : i ∈ V' := h ▸ Finset.mem_univ i
        exact (Finset.mem_erase.mp this).1 rfl
      have hV'L : L.IsBeginningSet V' := fun x hx y hyx ↦ by
        obtain ⟨hxi, hxV⟩ := Finset.mem_erase.mp hx
        have hyV : y ∈ V := hVL x hxV y hyx
        refine Finset.mem_erase.mpr ⟨fun hyi ↦ ?_, hyV⟩
        rw [hyi] at hyx
        have hxi' : L.ge x i := (LinearOrdering.mem_beginningSet_iff L i x).mp (hVi ▸ hxV)
        exact hxi (L.ge_antisymm hxi' hyx)
      have hV'L' : L'.IsBeginningSet V' := fun x hx y hyx ↦ by
        obtain ⟨hxi, hxV⟩ := Finset.mem_erase.mp hx
        have hyV : y ∈ V := hVL' x hxV y hyx
        refine Finset.mem_erase.mpr ⟨fun hyi ↦ ?_, hyV⟩
        rw [hyi] at hyx
        have hxi' : L'.ge x i := (LinearOrdering.mem_beginningSet_iff L' i x).mp (hVj ▸ hxV)
        exact hxi (L'.ge_antisymm hxi' hyx)
      have hV'nc : ¬ L.CoincideOn L' V' := fun hc ↦ hVnc fun x hx y hy ↦ by
        by_cases hxi : x = i <;> by_cases hyi : y = i
        · rw [hxi, hyi]; simp [irrefl_of L.gt, irrefl_of L'.gt]
        · rw [hxi]
          have h1 : ¬ L.gt i y := by
            have := (LinearOrdering.mem_beginningSet_iff L i y).mp (hVi ▸ hy)
            exact L.ge_iff_not_gt.mp this
          have h2 : ¬ L'.gt i y := by
            have := (LinearOrdering.mem_beginningSet_iff L' i y).mp (hVj ▸ hy)
            exact L'.ge_iff_not_gt.mp this
          exact iff_of_false h1 h2
        · rw [hyi]
          have h1 : L.gt x i :=
            ((LinearOrdering.mem_beginningSet_iff L i x).mp (hVi ▸ hx)).resolve_left hxi
          have h2 : L'.gt x i :=
            ((LinearOrdering.mem_beginningSet_iff L' i x).mp (hVj ▸ hx)).resolve_left hxi
          exact iff_of_true h1 h2
        · exact hc x (Finset.mem_erase.mpr ⟨hxi, hx⟩) y (Finset.mem_erase.mpr ⟨hyi, hy⟩)
      have hV'ncc : ¬ L.CoincideOn L' (Finset.univ \ V') := fun hc ↦ hVncc fun x hx y hy ↦
        hc x (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hx' ↦
          (Finset.mem_sdiff.mp hx).2 (Finset.mem_erase.mp hx').2⟩)
          y (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hy' ↦
          (Finset.mem_sdiff.mp hy).2 (Finset.mem_erase.mp hy').2⟩)
      have hV'_mem : V' ∈ Cands := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hV'ne, hV'u, hV'L, hV'L', hV'nc, hV'ncc⟩
      have hle := hVmin V' hV'_mem
      rw [Finset.card_erase_of_mem hiV] at hle
      have hpos : 0 < V.card := Finset.card_pos.mpr hVne
      omega
    have hdiff : ∃ k₁ ∈ Finset.univ \ V, ∃ k₂ ∈ Finset.univ \ V,
        L.gt k₁ k₂ ∧ L'.gt k₂ k₁ := by
      by_contra hnone; push Not at hnone
      apply hVncc; intro x hx y hy
      constructor
      · intro hxy
        by_contra hnxy
        rcases L'.trichotomous_or x y with h' | rfl | hyx
        · exact hnxy h'
        · exact irrefl_of L.gt x hxy
        · exact hnone x hx y hy hxy hyx
      · intro hxy'
        by_contra hnxy
        rcases L.trichotomous_or x y with h' | rfl | hyx
        · exact hnxy h'
        · exact irrefl_of L'.gt x hxy'
        · exact hnone y hy x hx hyx hxy'
    obtain ⟨k₁, hk1, k₂, hk2, hk12, hk21⟩ := hdiff
    have hk2_not : k₂ ∉ V := (Finset.mem_sdiff.mp hk2).2
    have hik2 : L.gt i k₂ := gt_of_isBeginningSet_mem_notMem L hVL hiV hk2_not
    have hjk2 : L.gt j k₂ := gt_of_isBeginningSet_mem_notMem L hVL hjV hk2_not
    have hik2' : L'.gt i k₂ := gt_of_isBeginningSet_mem_notMem L' hVL' hiV hk2_not
    have hjk2' : L'.gt j k₂ := gt_of_isBeginningSet_mem_notMem L' hVL' hjV hk2_not
    have hbk : L.beginningSet k₂ ≠ L'.beginningSet k₂ := fun h ↦ by
      have hm : k₁ ∈ L.beginningSet k₂ := (LinearOrdering.mem_beginningSet_iff L k₂ k₁).mpr
        (Or.inr hk12)
      rw [h, LinearOrdering.mem_beginningSet_iff] at hm
      exact absurd hk21 (L'.ge_iff_not_gt.mp hm)
    exact ⟨i, j, k₂, hik2, hjk2, hik2', hjk2', hij, hbk, hVi.symm.trans hVj⟩

/-- Characterization of Turansick's condition (2) as `L ≠ L'` and non-adjacency of `p^L` and
`p^{L'}` in `mcp C`. -/
theorem turansickCond2_iff_ne_and_not_adjacent {C : Type*} [Fintype C] [DecidableEq C]
    (L L' : LinearOrdering C) :
    TuransickCond2 L L' ↔
      L ≠ L' ∧ ¬ IsAdjacentVertices (mcp C) (pointOfLinearOrdering C L)
        (pointOfLinearOrdering C L') := by
  rw [turansickCond2_iff_exists_beginningSet]
  by_cases hne : L = L'
  · subst hne; simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_exists, not_and]
    intro _ _ _ _ _ hnc _; exact hnc (fun _ _ _ _ ↦ Iff.rfl)
  · simp only [ne_eq, hne, not_false_eq_true, true_and, prop_MCP_vertex_adj hne]
    constructor
    · rintro ⟨U, h1, h2, h3, h4, h5, h6⟩ hall
      exact (hall U h1 h2 h3 h4).elim h5 h6
    · intro h
      push Not at h
      exact h

/-- **Geometric equivalence for Turansick's condition** (`prop_Turansick_TFAE`): for any two
distinct linear orderings `L ≠ L'`, Turansick's condition (2), the common beginning-set
non-coincidence condition, and non-adjacency of `p^L` and `p^{L'}` on `mcp C` are equivalent. -/
theorem prop_Turansick_TFAE {C : Type*} [Fintype C] [DecidableEq C]
    {L L' : LinearOrdering C} (hne : L ≠ L') :
    List.TFAE [
      TuransickCond2 L L',
      ∃ U : Finset C, U.Nonempty ∧ U ≠ Finset.univ ∧
        L.IsBeginningSet U ∧ L'.IsBeginningSet U ∧
        ¬ L.CoincideOn L' U ∧ ¬ L.CoincideOn L' (Finset.univ \ U),
      ¬ IsAdjacentVertices (mcp C) (pointOfLinearOrdering C L)
        (pointOfLinearOrdering C L')] := by
  have h12 := turansickCond2_iff_exists_beginningSet L L'
  have h13 : TuransickCond2 L L' ↔
      ¬ IsAdjacentVertices (mcp C) (pointOfLinearOrdering C L) (pointOfLinearOrdering C L') := by
    simpa [hne] using turansickCond2_iff_ne_and_not_adjacent L L'
  intro a ha b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact Iff.rfl
  · exact h12
  · exact h13
  · exact h12.symm
  · exact Iff.rfl
  · exact h12.symm.trans h13
  · exact h13.symm
  · exact h13.symm.trans h12
  · exact Iff.rfl

private def spliceOrder {C : Type*} (L L' : LinearOrdering C) (U : Finset C) :
    LinearOrdering C :=
  ⟨fun x y ↦ (x ∈ U ∧ y ∉ U) ∨ (x ∈ U ∧ y ∈ U ∧ L.gt x y) ∨ (x ∉ U ∧ y ∉ U ∧ L'.gt x y),
    { irrefl := fun x h ↦ by
        rcases h with ⟨h1, h2⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact h2 h1
        · exact irrefl_of L.gt x h
        · exact irrefl_of L'.gt x h
      trans := fun x y z hxy hyz ↦ by
        rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy, hxy⟩ | ⟨hx, hy, hxy⟩ <;>
          rcases hyz with ⟨hy', hz⟩ | ⟨hy', hz, hyz⟩ | ⟨hy', hz, hyz⟩
        · exact absurd hy' hy
        · exact absurd hy' hy
        · exact Or.inl ⟨hx, hz⟩
        · exact Or.inl ⟨hx, hz⟩
        · exact Or.inr (Or.inl ⟨hx, hz, _root_.trans hxy hyz⟩)
        · exact absurd hy hy'
        · exact absurd hy' hy
        · exact absurd hy' hy
        · exact Or.inr (Or.inr ⟨hx, hz, _root_.trans hxy hyz⟩)
      trichotomous := fun x y hxy hyx ↦ by
        by_cases hx : x ∈ U <;> by_cases hy : y ∈ U
        · exact Std.Trichotomous.trichotomous x y
            (fun h ↦ hxy (Or.inr (Or.inl ⟨hx, hy, h⟩)))
            (fun h ↦ hyx (Or.inr (Or.inl ⟨hy, hx, h⟩)))
        · exact absurd (Or.inl ⟨hx, hy⟩) hxy
        · exact absurd (Or.inl ⟨hy, hx⟩) hyx
        · exact Std.Trichotomous.trichotomous x y
            (fun h ↦ hxy (Or.inr (Or.inr ⟨hx, hy, h⟩)))
            (fun h ↦ hyx (Or.inr (Or.inr ⟨hy, hx, h⟩))) }⟩

private lemma pointOfLinearOrdering_spliceOrder_sum {C : Type*} [DecidableEq C]
    {L L' : LinearOrdering C} {U : Finset C}
    (hUL : L.IsBeginningSet U) (hUL' : L'.IsBeginningSet U) :
    pointOfLinearOrdering C (spliceOrder L L' U) +
      pointOfLinearOrdering C (spliceOrder L' L U) =
      pointOfLinearOrdering C L + pointOfLinearOrdering C L' := by
  classical
  have hite : ∀ {P Q : Prop} (dP : Decidable P) (dQ : Decidable Q), (P ↔ Q) →
      (@ite ℝ P dP 1 0) = @ite ℝ Q dQ 1 0 := fun {P Q} dP dQ h ↦ by
    by_cases hp : P
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hp hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd (h.mp hp) hn]
    · rw [ite_eq_right_iff.mpr fun hp' ↦ absurd hp' hp,
        ite_eq_right_iff.mpr fun hq ↦ absurd (h.mpr hq) hp]
  ext ⟨⟨i, S⟩, hiS⟩
  simp only [Pi.add_apply, pointOfLinearOrdering_def]
  by_cases hSU : (S ∩ U).Nonempty
  · obtain ⟨u, hu⟩ := hSU
    obtain ⟨huS, huU⟩ := Finset.mem_inter.mp hu
    by_cases hiU : i ∈ U
    · have h1 : (∀ j ∈ S \ {i}, (spliceOrder L L' U).gt i j) ↔ ∀ j ∈ S \ {i}, L.gt i j := by
        refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
        · have hj1 := h j hj
          rcases hj1 with ⟨_, hjU⟩ | ⟨_, _, hgt⟩ | ⟨hiU', _⟩
          · exact gt_of_isBeginningSet_mem_notMem L hUL hiU hjU
          · exact hgt
          · exact absurd hiU hiU'
        · by_cases hjU : j ∈ U
          · exact Or.inr (Or.inl ⟨hiU, hjU, h j hj⟩)
          · exact Or.inl ⟨hiU, hjU⟩
      have h2 : (∀ j ∈ S \ {i}, (spliceOrder L' L U).gt i j) ↔ ∀ j ∈ S \ {i}, L'.gt i j := by
        refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
        · have hj1 := h j hj
          rcases hj1 with ⟨_, hjU⟩ | ⟨_, _, hgt⟩ | ⟨hiU', _⟩
          · exact gt_of_isBeginningSet_mem_notMem L' hUL' hiU hjU
          · exact hgt
          · exact absurd hiU hiU'
        · by_cases hjU : j ∈ U
          · exact Or.inr (Or.inl ⟨hiU, hjU, h j hj⟩)
          · exact Or.inl ⟨hiU, hjU⟩
      rw [hite _ _ h1, hite _ _ h2]
    · have hui : u ≠ i := fun h ↦ hiU (h ▸ huU)
      have hum : u ∈ S \ {i} := Finset.mem_sdiff.mpr ⟨huS, Finset.notMem_singleton.mpr hui⟩
      have hn1 : ¬ ∀ j ∈ S \ {i}, (spliceOrder L L' U).gt i j := fun h ↦ by
        rcases h u hum with ⟨hi', _⟩ | ⟨hi', _, _⟩ | ⟨_, hu', _⟩
        · exact hiU hi'
        · exact hiU hi'
        · exact hu' huU
      have hn2 : ¬ ∀ j ∈ S \ {i}, (spliceOrder L' L U).gt i j := fun h ↦ by
        rcases h u hum with ⟨hi', _⟩ | ⟨hi', _, _⟩ | ⟨_, hu', _⟩
        · exact hiU hi'
        · exact hiU hi'
        · exact hu' huU
      have hnL : ¬ ∀ j ∈ S \ {i}, L.gt i j := fun h ↦
        asymm_of L.gt (h u hum) (gt_of_isBeginningSet_mem_notMem L hUL huU hiU)
      have hnL' : ¬ ∀ j ∈ S \ {i}, L'.gt i j := fun h ↦
        asymm_of L'.gt (h u hum) (gt_of_isBeginningSet_mem_notMem L' hUL' huU hiU)
      simp only [hn1, hn2, hnL, hnL', ↓reduceIte]
  · have hnot : ∀ x ∈ S, x ∉ U := fun x hxS hxU ↦
      hSU ⟨x, Finset.mem_inter.mpr ⟨hxS, hxU⟩⟩
    have hiU : i ∉ U := hnot i hiS
    have h1 : (∀ j ∈ S \ {i}, (spliceOrder L L' U).gt i j) ↔ ∀ j ∈ S \ {i}, L'.gt i j := by
      refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
      · rcases h j hj with ⟨hi', _⟩ | ⟨hi', _, _⟩ | ⟨_, _, hgt⟩
        · exact absurd hi' hiU
        · exact absurd hi' hiU
        · exact hgt
      · exact Or.inr (Or.inr ⟨hiU, hnot j (Finset.mem_sdiff.mp hj).1, h j hj⟩)
    have h2 : (∀ j ∈ S \ {i}, (spliceOrder L' L U).gt i j) ↔ ∀ j ∈ S \ {i}, L.gt i j := by
      refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
      · rcases h j hj with ⟨hi', _⟩ | ⟨hi', _, _⟩ | ⟨_, _, hgt⟩
        · exact absurd hi' hiU
        · exact absurd hi' hiU
        · exact hgt
      · exact Or.inr (Or.inr ⟨hiU, hnot j (Finset.mem_sdiff.mp hj).1, h j hj⟩)
    rw [hite _ _ h1, hite _ _ h2, add_comm]

private lemma qCoord_mcmLinearMap {C : Type*} [Fintype C] [DecidableEq C]
    (d : LinearOrdering C → ℝ) {i : C} {T : Finset C} (hi : i ∈ T) :
    qCoord C (mcmLinearMap C d) ⟨(i, T), hi⟩ =
      ∑ L ∈ Finset.univ.filter (fun L : LinearOrdering C ↦ L.endingSet i = T), d L := by
  classical
  have hm : mcmLinearMap C d = ∑ L : LinearOrdering C, d L • pointOfLinearOrdering C L := by
    ext e; rw [mcmLinearMap_apply]; simp [Finset.sum_apply, smul_eq_mul]
  have hrho : rhoMap C (mcmLinearMap C d) (dloArc C T hi) =
      ∑ L : LinearOrdering C, d L * charVec (endingSetPath C L) (dloArc C T hi) := by
    rw [hm, map_sum]
    simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul,
      rhoMap_pointOfLinearOrdering]
  have hq : qCoord C (mcmLinearMap C d) ⟨(i, T), hi⟩ =
      rhoMap C (mcmLinearMap C d) (dloArc C T hi) := by
    rw [rhoMap_apply]
    have heq : (⟨(dloArcElem (dloArc C T hi), (dloArc C T hi).1.2), dloArcElem_mem _⟩ :
        ChoicePair C) = ⟨(i, T), hi⟩ :=
      Subtype.ext (Prod.ext (dloArcElem_dloArc T hi) rfl)
    exact congrArg (qCoord C (mcmLinearMap C d)) heq.symm
  rw [hq, hrho]
  simp_rw [charVec_apply, dloArc_mem_endingSetPath_iff]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun L _ ↦ by
    by_cases hL : L.endingSet i = T
    · simp [hL]
    · simp [hL, Ne.symm]

private lemma eq_zero_of_clique_mcmLinearMap_eq_zero {C : Type*} [Fintype C] [DecidableEq C]
    {S : Finset (LinearOrdering C)}
    (hclique : ∀ L₁ ∈ S, ∀ L₂ ∈ S, L₁ ≠ L₂ →
      IsAdjacentVertices (mcp C) (pointOfLinearOrdering C L₁) (pointOfLinearOrdering C L₂))
    {d : LinearOrdering C → ℝ} (hsupp : ∀ L ∉ S, d L = 0)
    (hsum0 : ∑ L : LinearOrdering C, d L = 0) (hmcm0 : mcmLinearMap C d = 0) :
    ∀ L, d L = 0 := by
  classical
  by_contra hex; push Not at hex
  obtain ⟨M, hMd⟩ := hex
  have hMS : M ∈ S := by_contra fun h ↦ hMd (hsupp M h)
  have hq0 : ∀ (i : C) (T : Finset C) (hi : i ∈ T),
      ∑ L ∈ Finset.univ.filter (fun L : LinearOrdering C ↦ L.endingSet i = T), d L = 0 :=
    fun i T hi ↦ by
      rw [← qCoord_mcmLinearMap d hi, hmcm0, qCoord_def]; simp
  let n := Fintype.card C
  have hpos_c : 0 < n := by
    by_contra h0; push Not at h0
    have hcard0 : n = 0 := Nat.le_zero.mp h0
    have hsub : Subsingleton (LinearOrdering C) := ⟨fun L₁ L₂ ↦ by
      ext x
      have hx : IsEmpty C := Fintype.card_eq_zero_iff.mp hcard0
      exact hx.elim x⟩
    rw [Finset.sum_eq_single M (fun L _ hne ↦ absurd (Subsingleton.elim L M) hne)
      (fun hm ↦ (hm (Finset.mem_univ M)).elim)] at hsum0
    exact hMd hsum0
  have hbe_lt : ∀ {x y : C}, M.gt x y →
      (M.beginningSet x).card < (M.beginningSet y).card := fun {x y} hxy ↦
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ by
      rw [LinearOrdering.mem_beginningSet_iff] at hz ⊢
      exact M.ge_trans hz (Or.inr hxy), fun heq ↦ by
        have hm : y ∈ M.beginningSet x := heq ▸ M.self_mem_beginningSet y
        rw [LinearOrdering.mem_beginningSet_iff] at hm
        exact absurd hxy (M.ge_iff_not_gt.mp hm)⟩)
  let pos (x : C) : Fin n := ⟨(M.beginningSet x).card - 1, by
    have h1 : 1 ≤ (M.beginningSet x).card := Finset.card_pos.mpr ⟨x, M.self_mem_beginningSet x⟩
    have h2 : (M.beginningSet x).card ≤ n := Finset.card_le_univ _
    omega⟩
  have hpos_inj : Injective pos := fun x y hxy ↦ by
    have hce : (M.beginningSet x).card = (M.beginningSet y).card := by
      have h1 : 1 ≤ (M.beginningSet x).card := Finset.card_pos.mpr ⟨x, M.self_mem_beginningSet x⟩
      have h2 : 1 ≤ (M.beginningSet y).card := Finset.card_pos.mpr ⟨y, M.self_mem_beginningSet y⟩
      have := congrArg Fin.val hxy
      dsimp only [pos] at this
      omega
    rcases M.trichotomous_or x y with h | rfl | h
    · exact absurd hce (Nat.ne_of_lt (hbe_lt h))
    · rfl
    · exact absurd hce.symm (Nat.ne_of_lt (hbe_lt h))
  have hpos_bij : Bijective pos :=
    (Fintype.bijective_iff_injective_and_card pos).mpr ⟨hpos_inj, by simp [n]⟩
  let e : Fin n ≃ C := (Equiv.ofBijective pos hpos_bij).symm
  have he_pos : ∀ a : Fin n, pos (e a) = a := (Equiv.ofBijective pos hpos_bij).right_inv
  have he_pos_val : ∀ (a : ℕ) (ha : a < n), (pos (e ⟨a, ha⟩)).1 = a := fun a ha ↦
    congrArg Fin.val (he_pos ⟨a, ha⟩)
  have he_left : ∀ x : C, e (pos x) = x := (Equiv.ofBijective pos hpos_bij).left_inv
  have he_gt : ∀ a b : Fin n, M.gt (e a) (e b) ↔ a < b := fun a b ↦ by
    constructor
    · intro h
      have hlt := hbe_lt h
      have h1 : 1 ≤ (M.beginningSet (e a)).card :=
        Finset.card_pos.mpr ⟨e a, M.self_mem_beginningSet _⟩
      have h2 : 1 ≤ (M.beginningSet (e b)).card :=
        Finset.card_pos.mpr ⟨e b, M.self_mem_beginningSet _⟩
      have ha : (pos (e a)).1 < (pos (e b)).1 := by dsimp [pos]; omega
      simpa [he_pos a, he_pos b] using ha
    · intro h
      rcases M.trichotomous_or (e a) (e b) with hgt | heq | hlt
      · exact hgt
      · have := congrArg pos heq; simp only [he_pos] at this; exact absurd (this ▸ h) (lt_irrefl _)
      · have hlt' := hbe_lt hlt
        have h1 : 1 ≤ (M.beginningSet (e a)).card :=
          Finset.card_pos.mpr ⟨e a, M.self_mem_beginningSet _⟩
        have h2 : 1 ≤ (M.beginningSet (e b)).card :=
          Finset.card_pos.mpr ⟨e b, M.self_mem_beginningSet _⟩
        have ha : (pos (e b)).1 < (pos (e a)).1 := by dsimp [pos]; omega
        have ha1 : (pos (e b)).1 < (pos (e a)).1 := ha
        rw [congrArg Fin.val (he_pos a), congrArg Fin.val (he_pos b)] at ha1
        exact absurd h (not_lt_of_gt ha1)
  have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
  rcases hn_cases with hn1 | hn2 | hn3 | hn4
  · have hsub : Subsingleton (LinearOrdering C) := ⟨fun L₁ L₂ ↦ by
      ext x y
      have hxy : x = y := Fintype.card_le_one_iff.mp (by omega) x y; subst hxy
      exact ⟨fun h ↦ absurd h (irrefl_of L₁.gt x), fun h ↦ absurd h (irrefl_of L₂.gt x)⟩⟩
    rw [Finset.sum_eq_single M (fun L _ hne ↦ absurd (Subsingleton.elim L M) hne)
      (fun hm ↦ (hm (Finset.mem_univ M)).elim)] at hsum0
    exact hMd hsum0
  · let x₀ := e ⟨0, by omega⟩
    let x₁ := e ⟨1, by omega⟩
    have hq := hq0 x₀ Finset.univ (Finset.mem_univ x₀)
    have hflt : Finset.univ.filter (fun L : LinearOrdering C ↦ L.endingSet x₀ = Finset.univ) =
        {M} := by
      ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hL
        have hgt1 : M.gt x₀ x₁ :=
          (he_gt ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Fin.mk_lt_mk.mpr (by decide))
        have hL1 : L.gt x₀ x₁ := by
          have hm : x₁ ∈ L.endingSet x₀ := hL ▸ Finset.mem_univ x₁
          have hge := (LinearOrdering.mem_endingSet_iff L x₀ x₁).mp hm
          exact hge.resolve_left (fun heq ↦ (asymm_of M.gt hgt1) (heq ▸ hgt1))
        ext a b
        have ha : a = x₀ ∨ a = x₁ := by
          have : (pos a).1 = 0 ∨ (pos a).1 = 1 := by omega
          rcases this with h0 | h1
          · left; exact hpos_inj (by rw [he_pos]; exact Fin.ext h0)
          · right; exact hpos_inj (by rw [he_pos]; exact Fin.ext h1)
        have hb : b = x₀ ∨ b = x₁ := by
          have : (pos b).1 = 0 ∨ (pos b).1 = 1 := by omega
          rcases this with h0 | h1
          · left; exact hpos_inj (by rw [he_pos]; exact Fin.ext h0)
          · right; exact hpos_inj (by rw [he_pos]; exact Fin.ext h1)
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · simp [irrefl_of L.gt, irrefl_of M.gt]
        · exact iff_of_true hL1 hgt1
        · exact iff_of_false (asymm_of L.gt hL1) (asymm_of M.gt hgt1)
        · simp [irrefl_of L.gt, irrefl_of M.gt]
      · intro hLM; rw [hLM]
        ext x; simp only [LinearOrdering.mem_endingSet_iff, Finset.mem_univ, iff_true]
        have hx : x = x₀ ∨ x = x₁ := by
          have : (pos x).1 = 0 ∨ (pos x).1 = 1 := by omega
          rcases this with h0 | h1
          · left; exact hpos_inj (by rw [he_pos]; exact Fin.ext h0)
          · right; exact hpos_inj (by rw [he_pos]; exact Fin.ext h1)
        rcases hx with rfl | rfl
        · exact M.ge_refl x₀
        · exact Or.inr ((he_gt ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Fin.mk_lt_mk.mpr (by decide)))
    rw [hflt, Finset.sum_singleton] at hq
    exact hMd hq
  · let x₀ := e ⟨0, by omega⟩
    let x₁ := e ⟨1, by omega⟩
    let x₂ := e ⟨2, by omega⟩
    have h01 : M.gt x₀ x₁ := (he_gt ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Fin.mk_lt_mk.mpr (by decide))
    have h12 : M.gt x₁ x₂ := (he_gt ⟨1, by omega⟩ ⟨2, by omega⟩).mpr (Fin.mk_lt_mk.mpr (by decide))
    have h02 : M.gt x₀ x₂ := _root_.trans h01 h12
    have hq := hq0 x₁ {x₁, x₂} (Finset.mem_insert_self x₁ _)
    have hflt : Finset.univ.filter (fun L : LinearOrdering C ↦ L.endingSet x₁ = {x₁, x₂}) =
        {M} := by
      ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hL
        have hL01 : L.gt x₀ x₁ := by
          by_contra hnot
          have hge : L.ge x₁ x₀ := L.ge_iff_not_gt.mpr hnot
          have hm : x₀ ∈ L.endingSet x₁ := (LinearOrdering.mem_endingSet_iff L x₁ x₀).mpr hge
          rw [hL, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h
          · exact asymm_of M.gt h01 (h ▸ h01)
          · exact asymm_of M.gt h02 (h ▸ h02)
        have hL12 : L.gt x₁ x₂ := by
          have hm : x₂ ∈ L.endingSet x₁ := hL ▸ Finset.mem_insert_of_mem
            (Finset.mem_singleton_self _)
          have hge := (LinearOrdering.mem_endingSet_iff L x₁ x₂).mp hm
          exact hge.resolve_left (fun heq ↦ (asymm_of M.gt h12) (heq ▸ h12))
        have hL02 : L.gt x₀ x₂ := _root_.trans hL01 hL12
        have h3 : ∀ x : C, x = x₀ ∨ x = x₁ ∨ x = x₂ := fun x ↦ by
          have : (pos x).1 = 0 ∨ (pos x).1 = 1 ∨ (pos x).1 = 2 := by omega
          rcases this with h0 | h1 | h2
          · left; exact hpos_inj (by rw [he_pos]; exact Fin.ext h0)
          · right; left; exact hpos_inj (by rw [he_pos]; exact Fin.ext h1)
          · right; right; exact hpos_inj (by rw [he_pos]; exact Fin.ext h2)
        ext a b
        rcases h3 a with rfl | rfl | rfl <;> rcases h3 b with rfl | rfl | rfl
        · simp [irrefl_of L.gt, irrefl_of M.gt]
        · exact iff_of_true hL01 h01
        · exact iff_of_true hL02 h02
        · exact iff_of_false (asymm_of L.gt hL01) (asymm_of M.gt h01)
        · simp [irrefl_of L.gt, irrefl_of M.gt]
        · exact iff_of_true hL12 h12
        · exact iff_of_false (asymm_of L.gt hL02) (asymm_of M.gt h02)
        · exact iff_of_false (asymm_of L.gt hL12) (asymm_of M.gt h12)
        · simp [irrefl_of L.gt, irrefl_of M.gt]
      · intro hLM; rw [hLM]
        ext x; simp only [LinearOrdering.mem_endingSet_iff, Finset.mem_insert,
          Finset.mem_singleton]
        have hx : x = x₀ ∨ x = x₁ ∨ x = x₂ := by
          have : (pos x).1 = 0 ∨ (pos x).1 = 1 ∨ (pos x).1 = 2 := by omega
          rcases this with h0 | h1 | h2
          · left; exact hpos_inj (by rw [he_pos]; exact Fin.ext h0)
          · right; left; exact hpos_inj (by rw [he_pos]; exact Fin.ext h1)
          · right; right; exact hpos_inj (by rw [he_pos]; exact Fin.ext h2)
        rcases hx with rfl | rfl | rfl
        · exact iff_of_false (fun h ↦ absurd h01 (M.ge_iff_not_gt.mp h)) (by
              rintro (h | h)
              · exact asymm_of M.gt h01 (h ▸ h01)
              · exact asymm_of M.gt h02 (h ▸ h02))
        · simp [M.ge_refl]
        · exact iff_of_true (Or.inr h12) (Or.inr rfl)
    rw [hflt, Finset.sum_singleton] at hq
    exact hMd hq
  · let U (k : ℕ) : Finset C := Finset.univ.filter (fun x ↦ (pos x).1 < k)
    let SU (k : ℕ) : Finset (LinearOrdering C) :=
      S.filter (fun L ↦ L.IsBeginningSet (U k) ∧ L.CoincideOn M (U k))
    let SC (k : ℕ) : Finset (LinearOrdering C) :=
      S.filter (fun L ↦ L.IsBeginningSet (U k) ∧ L.CoincideOn M (Finset.univ \ U k))
    let F (k : ℕ) : ℝ := ∑ L ∈ SU k, d L
    let G (k : ℕ) : ℝ := ∑ L ∈ SC k, d L
    have hUM : ∀ k, M.IsBeginningSet (U k) := fun k x hx y hyx ↦ by
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hyx with rfl | hgt
      · exact hx.2
      · have h1 : 1 ≤ (M.beginningSet y).card :=
          Finset.card_pos.mpr ⟨y, M.self_mem_beginningSet y⟩
        have h2 : 1 ≤ (M.beginningSet x).card :=
          Finset.card_pos.mpr ⟨x, M.self_mem_beginningSet x⟩
        have hlt := hbe_lt hgt
        have hypos : (pos y).1 < (pos x).1 := by dsimp [pos]; omega
        omega
    have hU_nonempty : ∀ k, 1 ≤ k → (U k).Nonempty := fun k hk ↦
      ⟨e ⟨0, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [he_pos_val 0 (by omega)]; exact hk⟩⟩
    have hU_ne_univ : ∀ k, k ≤ n - 1 → U k ≠ Finset.univ := fun k hk h ↦ by
      have hm : e ⟨n - 1, by omega⟩ ∈ U k := h ▸ Finset.mem_univ _
      rw [Finset.mem_filter, he_pos_val (n - 1) (by omega)] at hm; omega
    have hU_succ : ∀ k (hk : k < n), U (k + 1) = insert (e ⟨k, hk⟩) (U k) := fun k hk ↦ by
      ext x; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hxk
        by_cases hlt : (pos x).1 < k
        · exact Or.inr hlt
        · left; have heq : pos x = ⟨k, hk⟩ := Fin.ext (show (pos x).1 = k from by omega)
          exact he_left x ▸ congrArg e heq
      · rintro (rfl | hlt)
        · rw [he_pos_val k hk]; omega
        · omega
    have hSU_sub : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → SU k₂ ⊆ SU k₁ := fun {k₁ k₂} hle L hL ↦ by
      rw [Finset.mem_filter] at hL ⊢
      have hsub1 : U k₁ ⊆ U k₂ := fun z hz ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_lt_of_le (Finset.mem_filter.mp hz).2 hle⟩
      refine ⟨hL.1, fun x hx y hyx ↦ ?_, fun x hx y hy ↦ hL.2.2 x (hsub1 hx) y (hsub1 hy)⟩
      have hy2 : y ∈ U k₂ := hL.2.1 x (hsub1 hx) y hyx
      have hMyx : M.ge y x := by
        rcases hyx with rfl | hgt
        · exact M.ge_refl y
        · exact Or.inr ((hL.2.2 y hy2 x (hsub1 hx)).mp hgt)
      exact hUM k₁ x hx y hMyx
    have h_eq_M : ∀ (k : ℕ) {L : LinearOrdering C},
        L.IsBeginningSet (U k) → L.CoincideOn M (U k) →
        L.CoincideOn M (Finset.univ \ U k) → L = M := fun k {L} hLU hCU hCC ↦ by
      ext a b
      by_cases ha : a ∈ U k <;> by_cases hb : b ∈ U k
      · exact hCU a ha b hb
      · exact iff_of_true (gt_of_isBeginningSet_mem_notMem L hLU ha hb)
          (gt_of_isBeginningSet_mem_notMem M (hUM k) ha hb)
      · exact iff_of_false (asymm_of L.gt (gt_of_isBeginningSet_mem_notMem L hLU hb ha))
          (asymm_of M.gt (gt_of_isBeginningSet_mem_notMem M (hUM k) hb ha))
      · exact hCC a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩)
          b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩)
    have hinter : ∀ k, SU (k + 1) ∩ SC k = {M} := fun k ↦ by
      ext L; simp only [Finset.mem_inter, Finset.mem_singleton, SU, SC, Finset.mem_filter]
      constructor
      · rintro ⟨⟨_, hL1, hC1⟩, ⟨_, hL2, hC2⟩⟩
        have hsub : U k ⊆ U (k + 1) := fun z hz ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.lt_succ_of_lt (Finset.mem_filter.mp hz).2⟩
        exact h_eq_M k hL2 (fun x hx y hy ↦ hC1 x (hsub hx) y (hsub hy)) hC2
      · rintro rfl
        exact ⟨⟨hMS, hUM _, fun _ _ _ _ ↦ Iff.rfl⟩, ⟨hMS, hUM _, fun _ _ _ _ ↦ Iff.rfl⟩⟩
    have hF2 : F 2 = 0 := by
      let x₀ := e ⟨0, by omega⟩
      let x₁ := e ⟨1, by omega⟩
      have hx01_ne : x₀ ≠ x₁ := fun h ↦ by
        have := congrArg pos h; simp [x₀, x₁, he_pos] at this
      have h01 : M.gt x₀ x₁ :=
        (he_gt ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Fin.mk_lt_mk.mpr (by decide))
      have hU2_eq : U 2 = {x₀, x₁} := by
        ext x; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro hx
          have h01' : (pos x).1 = 0 ∨ (pos x).1 = 1 := by omega
          rcases h01' with h0 | h1
          · left; exact hpos_inj (by rw [he_pos]; exact Fin.ext h0)
          · right; exact hpos_inj (by rw [he_pos]; exact Fin.ext h1)
        · rintro (rfl | rfl) <;> simp [x₀, x₁, he_pos]
      have hflt_eq : SU 2 = S ∩ Finset.univ.filter
          (fun L : LinearOrdering C ↦ L.endingSet x₁ = Finset.univ \ {x₀}) := by
        ext L; simp only [SU, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and]
        refine and_congr_right fun _ ↦ ⟨fun ⟨hL, hC⟩ ↦ ?_, fun hL ↦ ?_⟩
        · ext y; simp only [LinearOrdering.mem_endingSet_iff, Finset.mem_sdiff, Finset.mem_univ,
            Finset.mem_singleton, true_and]
          have hL01 : L.gt x₀ x₁ :=
            (hC x₀ (hU2_eq ▸ Finset.mem_insert_self x₀ _)
              x₁ (hU2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₁))).mpr h01
          constructor
          · intro hy h0; subst h0; exact absurd hL01 (L.ge_iff_not_gt.mp hy)
          · intro hy0
            by_cases hyU : y ∈ U 2
            · rw [hU2_eq, Finset.mem_insert, Finset.mem_singleton] at hyU
              rcases hyU with rfl | rfl
              · exact absurd rfl hy0
              · exact L.ge_refl x₁
            · exact Or.inr (gt_of_isBeginningSet_mem_notMem L hL
                (hU2_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self x₁)) hyU)
        · have hL01 : L.gt x₀ x₁ := by
            by_contra hnot
            have hm : x₀ ∈ L.endingSet x₁ := (LinearOrdering.mem_endingSet_iff L x₁ x₀).mpr
              (L.ge_iff_not_gt.mpr hnot)
            rw [hL, Finset.mem_sdiff, Finset.mem_singleton] at hm
            exact hm.2 rfl
          have hL_beg : L.IsBeginningSet (U 2) := fun x hx y hyx ↦ by
            rw [hU2_eq, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            by_contra hyU; push Not at hyU
            have hy_mem : y ∈ Finset.univ \ ({x₀} : Finset C) :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr hyU.1⟩
            rw [← hL, LinearOrdering.mem_endingSet_iff] at hy_mem
            have hL1y : L.gt x₁ y := hy_mem.resolve_left (fun h ↦ hyU.2 h.symm)
            rcases hx with rfl | rfl
            · exact absurd (_root_.trans hL01 hL1y) (L.ge_iff_not_gt.mp hyx)
            · exact absurd hL1y (L.ge_iff_not_gt.mp hyx)
          refine ⟨hL_beg, fun a ha b hb ↦ ?_⟩
          rw [hU2_eq, Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · simp [irrefl_of L.gt, irrefl_of M.gt]
          · exact iff_of_true hL01 h01
          · exact iff_of_false (asymm_of L.gt hL01) (asymm_of M.gt h01)
          · simp [irrefl_of L.gt, irrefl_of M.gt]
      have hx1_mem : x₁ ∈ Finset.univ \ ({x₀} : Finset C) :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, Finset.notMem_singleton.mpr hx01_ne.symm⟩
      calc F 2 = ∑ L ∈ S ∩ Finset.univ.filter
            (fun L : LinearOrdering C ↦ L.endingSet x₁ = Finset.univ \ {x₀}), d L := by
            dsimp only [F]; rw [hflt_eq]
        _ = ∑ L ∈ Finset.univ.filter
            (fun L : LinearOrdering C ↦ L.endingSet x₁ = Finset.univ \ {x₀}), d L := by
            rw [Finset.inter_comm]
            exact Finset.sum_subset Finset.inter_subset_left fun L hL hnot ↦
              hsupp L fun hLS ↦ hnot (Finset.mem_inter.mpr ⟨hL, hLS⟩)
        _ = 0 := hq0 x₁ (Finset.univ \ {x₀}) hx1_mem
    have hSU_ending_union : ∀ k (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2),
        S ∩ Finset.univ.filter (fun L : LinearOrdering C ↦
            L.endingSet (e ⟨k, by omega⟩) = Finset.univ \ U k) =
          SU (k + 1) ∪ SC k := by
      intro k hk1 hk2
      let xk := e ⟨k, by omega⟩
      let Tk := Finset.univ \ U k
      have hxk_not : xk ∉ U k := fun hm ↦ by
        rw [Finset.mem_filter, he_pos_val k (by omega)] at hm; omega
      have hxk_M : ∀ y ∈ Tk, M.ge xk y := fun y hy ↦ by
        have hyU : y ∉ U k := (Finset.mem_sdiff.mp hy).2
        rw [Finset.mem_filter] at hyU; push Not at hyU
        have hle : k ≤ (pos y).1 := hyU (Finset.mem_univ _)
        by_cases heq : (pos y).1 = k
        · left; exact (hpos_inj (by rw [he_pos]; exact Fin.ext heq)).symm
        · right
          have hlt : ⟨k, by omega⟩ < pos y :=
            Fin.mk_lt_mk.mpr (Nat.lt_of_le_of_ne hle (Ne.symm heq))
          have := (he_gt ⟨k, by omega⟩ (pos y)).mpr hlt
          change M.gt xk (e (pos y)) at this
          rwa [he_left y] at this
      ext L; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_union, SU, SC]
      constructor
      · rintro ⟨hLS, hLend⟩
        have hLUk : L.IsBeginningSet (U k) := fun u hu v hvu ↦ by
          by_contra hvU
          have hvTk : v ∈ Finset.univ \ U k := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvU⟩
          rw [← hLend, LinearOrdering.mem_endingSet_iff] at hvTk
          have hu_not : u ∉ L.endingSet xk := by
            rw [hLend]; exact fun hm ↦ (Finset.mem_sdiff.mp hm).2 hu
          rw [LinearOrdering.mem_endingSet_iff] at hu_not
          have hu_gt : L.gt u xk := (L.trichotomous_or u xk).elim id fun h ↦
            absurd (h.elim (· ▸ L.ge_refl xk) Or.inr) hu_not
          exact absurd hu_gt (L.ge_iff_not_gt.mp (L.ge_trans hvTk hvu))
        have hLxk : ∀ y ∈ Tk, L.ge xk y := fun y hy ↦
          (LinearOrdering.mem_endingSet_iff L xk y).mp (hLend ▸ hy)
        by_cases hLM : L = M
        · subst hLM; exact Or.inl ⟨hLS, hUM _, fun _ _ _ _ ↦ Iff.rfl⟩
        · have hadj := hclique L hLS M hMS hLM
          rw [prop_MCP_vertex_adj hLM] at hadj
          rcases hadj (U k) (hU_nonempty k hk1) (hU_ne_univ k (by omega)) hLUk (hUM k) with
            hCU | hCC
          · left; refine ⟨hLS, ?_, ?_⟩
            · rw [hU_succ k (by omega)]
              intro u hu v hvu
              rw [Finset.mem_insert] at hu ⊢
              rcases hu with rfl | huU
              · by_cases hvU : v ∈ U k
                · exact Or.inr hvU
                · left
                  have hvTk : v ∈ Tk := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvU⟩
                  exact L.ge_antisymm hvu (hLxk v hvTk)
              · exact Or.inr (hLUk u huU v hvu)
            · rw [hU_succ k (by omega)]
              intro a ha b hb
              rw [Finset.mem_insert] at ha hb
              rcases ha with rfl | haU <;> rcases hb with rfl | hbU
              · simp [irrefl_of L.gt, irrefl_of M.gt]
              · exact iff_of_false
                  (asymm_of L.gt (gt_of_isBeginningSet_mem_notMem L hLUk hbU hxk_not))
                  (asymm_of M.gt (gt_of_isBeginningSet_mem_notMem M (hUM k) hbU hxk_not))
              · exact iff_of_true (gt_of_isBeginningSet_mem_notMem L hLUk haU hxk_not)
                  (gt_of_isBeginningSet_mem_notMem M (hUM k) haU hxk_not)
              · exact hCU a haU b hbU
          · right; exact ⟨hLS, hLUk, hCC⟩
      · rintro (⟨hLS, hLU1, hCU1⟩ | ⟨hLS, hLUk, hCC⟩)
        · refine ⟨hLS, Finset.ext fun y ↦ ?_⟩
          simp only [LinearOrdering.mem_endingSet_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
          have hxk_in : xk ∈ U (k + 1) := hU_succ k (by omega) ▸ Finset.mem_insert_self _ _
          by_cases hyU : y ∈ U k
          · have hsub : U k ⊆ U (k + 1) := fun z hz ↦
              hU_succ k (by omega) ▸ Finset.mem_insert_of_mem hz
            have hMgt : M.gt y xk := gt_of_isBeginningSet_mem_notMem M (hUM k) hyU hxk_not
            have hLgt : L.gt y xk := (hCU1 y (hsub hyU) xk hxk_in).mpr hMgt
            exact iff_of_false (fun h ↦ absurd hLgt (L.ge_iff_not_gt.mp h)) (fun h ↦ h hyU)
          · constructor
            · intro _; exact hyU
            · intro _
              by_cases hyx : y = xk
              · subst hyx; exact L.ge_refl xk
              · have hyU1 : y ∉ U (k + 1) := fun hm ↦ by
                  rw [hU_succ k (by omega), Finset.mem_insert] at hm
                  exact hm.elim hyx hyU
                exact Or.inr (gt_of_isBeginningSet_mem_notMem L hLU1 hxk_in hyU1)
        · refine ⟨hLS, Finset.ext fun y ↦ ?_⟩
          simp only [LinearOrdering.mem_endingSet_iff, Finset.mem_sdiff, Finset.mem_univ, true_and]
          by_cases hyU : y ∈ U k
          · have hLgt : L.gt y xk := gt_of_isBeginningSet_mem_notMem L hLUk hyU hxk_not
            exact iff_of_false (fun h ↦ absurd hLgt (L.ge_iff_not_gt.mp h)) (fun h ↦ h hyU)
          · have hyTk : y ∈ Tk := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hyU⟩
            have hxkTk : xk ∈ Tk := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxk_not⟩
            refine iff_of_true ?_ hyU
            rcases hxk_M y hyTk with hxy | hgt
            · rw [← hxy]; exact L.ge_refl xk
            · exact Or.inr ((hCC xk hxkTk y hyTk).mpr hgt)
    have hFG_eq : ∀ k, 1 ≤ k → k ≤ n - 2 → F (k + 1) + G k = d M := fun k hk1 hk2 ↦ by
      let xk := e ⟨k, by omega⟩
      let Tk := Finset.univ \ U k
      have hxk_Tk : xk ∈ Tk := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm ↦ by
        rw [Finset.mem_filter, he_pos_val k (by omega)] at hm; omega⟩
      have hsum_flt :
          ∑ L ∈ S ∩ Finset.univ.filter (fun L : LinearOrdering C ↦ L.endingSet xk = Tk), d L =
            0 := by
        calc ∑ L ∈ S ∩ Finset.univ.filter
              (fun L : LinearOrdering C ↦ L.endingSet xk = Tk), d L
            = ∑ L ∈ Finset.univ.filter
              (fun L : LinearOrdering C ↦ L.endingSet xk = Tk), d L := by
              rw [Finset.inter_comm]
              exact Finset.sum_subset Finset.inter_subset_left fun L hL hnot ↦
                hsupp L fun hLS ↦ hnot (Finset.mem_inter.mpr ⟨hL, hLS⟩)
          _ = 0 := hq0 xk Tk hxk_Tk
      have huni := Finset.sum_union_inter (f := d) (s₁ := SU (k + 1)) (s₂ := SC k)
      rw [← hSU_ending_union k hk1 hk2, hsum_flt, hinter k, Finset.sum_singleton] at huni
      change 0 + d M = F (k + 1) + G k at huni
      linarith
    have hstep : ∀ k, 2 ≤ k → k ≤ n - 2 → F (k + 1) = 0 ∨ F (k + 1) = F k := by
      intro k hk2 hkn
      by_contra hbad; push Not at hbad
      obtain ⟨hFk1_ne0, hFk1_ne⟩ := hbad
      have hG_ne : G k ≠ d M := fun h ↦ hFk1_ne0 (by linarith [hFG_eq k (by omega) hkn])
      have hMS_SC : M ∈ SC k := Finset.mem_filter.mpr
        ⟨hMS, hUM k, fun _ _ _ _ ↦ Iff.rfl⟩
      have hSC_sum : ∑ L ∈ SC k \ {M}, d L ≠ 0 := fun h ↦ hG_ne <| by
        have hadd := Finset.add_sum_erase (SC k) d hMS_SC
        have hser : (SC k).erase M = SC k \ {M} := Finset.erase_eq (SC k) M
        rw [hser, h, add_zero] at hadd
        exact hadd.symm
      obtain ⟨L₂, hL₂_mem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSC_sum
      obtain ⟨hL₂_SC, hL₂_neM⟩ := Finset.mem_sdiff.mp hL₂_mem
      have hL₂_neM' : L₂ ≠ M := fun h ↦ hL₂_neM (Finset.mem_singleton.mpr h)
      obtain ⟨hL₂S, hL₂U, hL₂C⟩ := Finset.mem_filter.mp hL₂_SC
      have hSU_diff : ∑ L ∈ SU k \ SU (k + 1), d L ≠ 0 := fun h ↦ hFk1_ne <| by
        have hadd := Finset.sum_sdiff (hSU_sub (Nat.le_succ k)) (f := d)
        rw [h, zero_add] at hadd
        exact hadd
      obtain ⟨L₁, hL₁_mem, _⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSU_diff
      obtain ⟨hL₁_SU, hL₁_nSU1⟩ := Finset.mem_sdiff.mp hL₁_mem
      obtain ⟨hL₁S, hL₁U, hL₁C⟩ := Finset.mem_filter.mp hL₁_SU
      have hL₁_neM : L₁ ≠ M := fun h ↦ hL₁_nSU1 (h ▸ Finset.mem_filter.mpr
        ⟨hMS, hUM _, fun _ _ _ _ ↦ Iff.rfl⟩)
      have hL₁_ne_L₂ : L₁ ≠ L₂ := fun h ↦ hL₂_neM' <| by
        rw [← h]
        exact h_eq_M k hL₁U hL₁C (h ▸ hL₂C)
      have hncU : ¬ L₁.CoincideOn L₂ (U k) := fun hc ↦ hL₂_neM' <|
        h_eq_M k hL₂U (fun a ha b hb ↦ (hc a ha b hb).symm.trans (hL₁C a ha b hb)) hL₂C
      have hncUc : ¬ L₁.CoincideOn L₂ (Finset.univ \ U k) := fun hc ↦ hL₁_neM <|
        h_eq_M k hL₁U hL₁C (fun a ha b hb ↦ (hc a ha b hb).trans (hL₂C a ha b hb))
      have hadj := hclique L₁ hL₁S L₂ hL₂S hL₁_ne_L₂
      rw [prop_MCP_vertex_adj hL₁_ne_L₂] at hadj
      rcases hadj (U k) (hU_nonempty k (by omega)) (hU_ne_univ k (by omega)) hL₁U hL₂U with
        hc1 | hc2
      · exact hncU hc1
      · exact hncUc hc2
    have hFall0 : ∀ k, 2 ≤ k → k ≤ n - 1 → F k = 0 := by
      intro k hk2 hkn
      induction k, hk2 using Nat.le_induction with
      | base => exact hF2
      | succ k hk ih =>
        have hih := ih (by omega)
        rcases hstep k hk (by omega) with hz | heq
        · exact hz
        · exact heq.trans hih
    have hFn1_zero : F (n - 1) = 0 := hFall0 (n - 1) (by omega) le_rfl
    have hSU_n1 : SU (n - 1) = {M} := by
      ext L; simp only [SU, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hLU, hCU⟩
        have hc1 : (Finset.univ \ U (n - 1)).card ≤ 1 := by
          have hsub : Finset.univ \ U (n - 1) ⊆ {e ⟨n - 1, by omega⟩} := fun z hz ↦ by
            rw [Finset.mem_sdiff, Finset.mem_filter] at hz
            have hnot : ¬ (pos z).1 < n - 1 := fun hlt ↦ hz.2 ⟨Finset.mem_univ _, hlt⟩
            have hzlt := (pos z).2
            have heq : pos z = ⟨n - 1, by omega⟩ :=
              Fin.ext (show (pos z).1 = n - 1 from by omega)
            rw [Finset.mem_singleton]
            exact he_left z ▸ congrArg e heq
          exact (Finset.card_le_card hsub).trans (by simp)
        exact h_eq_M (n - 1) hLU hCU (LinearOrdering.coincideOn_subsingleton hc1)
      · rintro rfl; exact ⟨hMS, hUM _, fun _ _ _ _ ↦ Iff.rfl⟩
    have hFn1_dM : F (n - 1) = d M := by dsimp only [F]; rw [hSU_n1, Finset.sum_singleton]
    exact hMd (hFn1_dM.symm.trans hFn1_zero)

private lemma supp_subset_of_mcmLinearMap_eq {C : Type*} [Fintype C] [DecidableEq C]
    {Pr Pr' : LinearOrdering C → ℝ} (hPr : Pr ∈ probSimplex (LinearOrdering C))
    (hPr' : Pr' ∈ probSimplex (LinearOrdering C))
    (hmcm : mcmLinearMap C Pr' = mcmLinearMap C Pr)
    (hclique : ∀ L₁ L₂ : LinearOrdering C, 0 < Pr L₁ → 0 < Pr L₂ → L₁ ≠ L₂ →
      IsAdjacentVertices (mcp C) (pointOfLinearOrdering C L₁) (pointOfLinearOrdering C L₂))
    {M : LinearOrdering C} (hM' : 0 < Pr' M) : 0 < Pr M := by
  classical
  by_contra hnotM; push Not at hnotM
  have hzeroM : Pr M = 0 := le_antisymm hnotM (hPr.1 M)
  let S : Finset (LinearOrdering C) := Finset.univ.filter (fun L ↦ 0 < Pr L)
  have hMS : M ∉ S := fun hm ↦ by simp [S, hzeroM] at hm
  have hSne : S.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hall0 : ∀ L : LinearOrdering C, Pr L = 0 := fun L ↦ le_antisymm (by
      by_contra hpos; push Not at hpos
      have hm : L ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
      rw [hEmp] at hm; exact Finset.notMem_empty L hm) (hPr.1 L)
    have hs := hPr.2
    simp [hall0] at hs
  have hcov : ∀ i : C, ∃ L ∈ S, L.endingSet i = M.endingSet i := fun i ↦ by
    have hqeq := congrArg (fun p ↦ qCoord C p ⟨(i, M.endingSet i), M.self_mem_endingSet i⟩) hmcm
    rw [qCoord_mcmLinearMap, qCoord_mcmLinearMap] at hqeq
    have hpos_sum :
        0 < ∑ L ∈ Finset.univ.filter (fun L : LinearOrdering C ↦ L.endingSet i = M.endingSet i),
          Pr' L := by
      have hterm : M ∈ Finset.univ.filter (fun L : LinearOrdering C ↦
          L.endingSet i = M.endingSet i) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      exact lt_of_lt_of_le hM' (Finset.single_le_sum (fun L _ ↦ hPr'.1 L) hterm)
    rw [hqeq] at hpos_sum
    by_contra hnone; push Not at hnone
    have hle0 :
        ∑ L ∈ Finset.univ.filter (fun L : LinearOrdering C ↦ L.endingSet i = M.endingSet i),
          Pr L ≤ 0 := Finset.sum_nonpos fun L hL ↦ by
      have hLeq := (Finset.mem_filter.mp hL).2
      by_contra hpos; push Not at hpos
      exact hnone L (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩) hLeq
    linarith
  let n := Fintype.card C
  by_cases hn1 : n ≤ 1
  · have hsub : Subsingleton (LinearOrdering C) := ⟨fun L₁ L₂ ↦ by
      ext x y
      have hxy : x = y := Fintype.card_le_one_iff.mp hn1 x y; subst hxy
      exact ⟨fun h ↦ absurd h (irrefl_of L₁.gt x), fun h ↦ absurd h (irrefl_of L₂.gt x)⟩⟩
    obtain ⟨L₀, hL₀⟩ := hSne
    have hmeq : M = L₀ := Subsingleton.elim M L₀
    have hpos0 := (Finset.mem_filter.mp hL₀).2
    rw [hmeq] at hzeroM; linarith
  · have h2n : 2 ≤ n := by omega
    have hbe_lt : ∀ {x y : C}, M.gt x y →
        (M.beginningSet x).card < (M.beginningSet y).card := fun {x y} hxy ↦
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ by
        rw [LinearOrdering.mem_beginningSet_iff] at hz ⊢
        exact M.ge_trans hz (Or.inr hxy), fun heq ↦ by
          have hm : y ∈ M.beginningSet x := heq ▸ M.self_mem_beginningSet y
          rw [LinearOrdering.mem_beginningSet_iff] at hm
          exact absurd hxy (M.ge_iff_not_gt.mp hm)⟩)
    let pos (x : C) : Fin n := ⟨(M.beginningSet x).card - 1, by
      have h1 : 1 ≤ (M.beginningSet x).card := Finset.card_pos.mpr ⟨x, M.self_mem_beginningSet x⟩
      have h2 : (M.beginningSet x).card ≤ n := Finset.card_le_univ _
      omega⟩
    have hpos_inj : Injective pos := fun x y hxy ↦ by
      have hce : (M.beginningSet x).card = (M.beginningSet y).card := by
        have h1 : 1 ≤ (M.beginningSet x).card :=
          Finset.card_pos.mpr ⟨x, M.self_mem_beginningSet x⟩
        have h2 : 1 ≤ (M.beginningSet y).card :=
          Finset.card_pos.mpr ⟨y, M.self_mem_beginningSet y⟩
        have := congrArg Fin.val hxy
        dsimp only [pos] at this
        omega
      rcases M.trichotomous_or x y with h | rfl | h
      · exact absurd hce (Nat.ne_of_lt (hbe_lt h))
      · rfl
      · exact absurd hce.symm (Nat.ne_of_lt (hbe_lt h))
    have hpos_bij : Bijective pos :=
      (Fintype.bijective_iff_injective_and_card pos).mpr ⟨hpos_inj, by simp [n]⟩
    let e : Fin n ≃ C := (Equiv.ofBijective pos hpos_bij).symm
    have he_pos : ∀ a : Fin n, pos (e a) = a := (Equiv.ofBijective pos hpos_bij).right_inv
    have he_pos_val : ∀ (a : ℕ) (ha : a < n), (pos (e ⟨a, ha⟩)).1 = a := fun a ha ↦
      congrArg Fin.val (he_pos ⟨a, ha⟩)
    have he_left : ∀ x : C, e (pos x) = x := (Equiv.ofBijective pos hpos_bij).left_inv
    have he_gt : ∀ a b : Fin n, M.gt (e a) (e b) ↔ a < b := fun a b ↦ by
      constructor
      · intro h
        have hlt := hbe_lt h
        have h1 : 1 ≤ (M.beginningSet (e a)).card :=
          Finset.card_pos.mpr ⟨e a, M.self_mem_beginningSet _⟩
        have h2 : 1 ≤ (M.beginningSet (e b)).card :=
          Finset.card_pos.mpr ⟨e b, M.self_mem_beginningSet _⟩
        have ha : (pos (e a)).1 < (pos (e b)).1 := by dsimp [pos]; omega
        simpa [he_pos a, he_pos b] using ha
      · intro h
        rcases M.trichotomous_or (e a) (e b) with hgt | heq | hlt
        · exact hgt
        · have := congrArg pos heq; simp only [he_pos] at this
          exact absurd (this ▸ h) (lt_irrefl _)
        · have hlt' := hbe_lt hlt
          have h1 : 1 ≤ (M.beginningSet (e a)).card :=
            Finset.card_pos.mpr ⟨e a, M.self_mem_beginningSet _⟩
          have h2 : 1 ≤ (M.beginningSet (e b)).card :=
            Finset.card_pos.mpr ⟨e b, M.self_mem_beginningSet _⟩
          have ha : (pos (e b)).1 < (pos (e a)).1 := by dsimp [pos]; omega
          have ha1 : (pos (e b)).1 < (pos (e a)).1 := ha
          rw [congrArg Fin.val (he_pos a), congrArg Fin.val (he_pos b)] at ha1
          exact absurd h (not_lt_of_gt ha1)
    let U (k : ℕ) : Finset C := Finset.univ.filter (fun x ↦ (pos x).1 < k)
    have hUM : ∀ k, M.IsBeginningSet (U k) := fun k x hx y hyx ↦ by
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases hyx with rfl | hgt
      · exact hx.2
      · have h1 : 1 ≤ (M.beginningSet y).card :=
          Finset.card_pos.mpr ⟨y, M.self_mem_beginningSet y⟩
        have h2 : 1 ≤ (M.beginningSet x).card :=
          Finset.card_pos.mpr ⟨x, M.self_mem_beginningSet x⟩
        have hlt := hbe_lt hgt
        have hypos : (pos y).1 < (pos x).1 := by dsimp [pos]; omega
        omega
    have hU_succ : ∀ k (hk : k < n), U (k + 1) = insert (e ⟨k, hk⟩) (U k) := fun k hk ↦ by
      ext x; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hxk
        by_cases hlt : (pos x).1 < k
        · exact Or.inr hlt
        · left; have heq : pos x = ⟨k, hk⟩ := Fin.ext (show (pos x).1 = k from by omega)
          exact he_left x ▸ congrArg e heq
      · rintro (rfl | hlt)
        · rw [he_pos_val k hk]; omega
        · omega
    let K : Finset ℕ := (Finset.range (n + 1)).filter (fun k ↦
      ∃ L ∈ S, L.IsBeginningSet (U k) ∧ L.CoincideOn M (U k))
    have hK0 : 0 ∈ K := by
      obtain ⟨L₀, hL₀⟩ := hSne
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), L₀, hL₀, ?_, ?_⟩
      · intro x hx; rw [Finset.mem_filter] at hx; omega
      · intro x hx; rw [Finset.mem_filter] at hx; omega
    obtain ⟨k, hkK, hkmax⟩ := K.exists_max_image id ⟨0, hK0⟩
    obtain ⟨hkn_le, L, hLS, hLU, hCU⟩ := Finset.mem_filter.mp hkK
    rw [Finset.mem_range] at hkn_le
    have hk_lt : k < n := by
      by_contra hge
      have hkn : k = n := by omega
      have hU_univ : U k = Finset.univ := by
        ext x; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        rw [hkn]; exact (pos x).2
      rw [hU_univ, LinearOrdering.coincideOn_univ_iff] at hCU
      exact hMS (hCU ▸ hLS)
    let xk := e ⟨k, hk_lt⟩
    obtain ⟨Lx, hLxS, hLx_end⟩ := hcov xk
    have hMend_xk : M.endingSet xk = Finset.univ \ U k := by
      ext y
      dsimp only [U]
      simp only [LinearOrdering.mem_endingSet_iff, Finset.mem_sdiff, Finset.mem_univ,
        Finset.mem_filter, true_and, not_lt]
      constructor
      · intro hy
        rcases hy with rfl | hgt
        · rw [he_pos_val k hk_lt]
        · by_contra hlt; push Not at hlt
          have := hUM k y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) xk (Or.inr hgt)
          rw [Finset.mem_filter, he_pos_val k hk_lt] at this; omega
      · intro hle
        by_cases heq : (pos y).1 = k
        · left; exact hpos_inj (by rw [he_pos]; exact Fin.ext heq.symm)
        · right
          have hlt : ⟨k, hk_lt⟩ < pos y :=
            Fin.mk_lt_mk.mpr (Nat.lt_of_le_of_ne hle (Ne.symm heq))
          have := (he_gt ⟨k, hk_lt⟩ (pos y)).mpr hlt
          change M.gt xk (e (pos y)) at this
          rwa [he_left y] at this
    rw [hMend_xk] at hLx_end
    have hxk_not : xk ∉ U k := fun hm ↦ by
      rw [Finset.mem_filter, he_pos_val k hk_lt] at hm; omega
    have hLx_beg : Lx.IsBeginningSet (U k) := fun u hu v hvu ↦ by
      by_contra hvU
      have hvTk : v ∈ Finset.univ \ U k := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvU⟩
      rw [← hLx_end, LinearOrdering.mem_endingSet_iff] at hvTk
      have hu_not : u ∉ Lx.endingSet xk := by
        rw [hLx_end]; exact fun hm ↦ (Finset.mem_sdiff.mp hm).2 hu
      rw [LinearOrdering.mem_endingSet_iff] at hu_not
      have hu_gt : Lx.gt u xk := (Lx.trichotomous_or u xk).elim id fun h ↦
        absurd (h.elim (· ▸ Lx.ge_refl xk) Or.inr) hu_not
      exact absurd hu_gt (Lx.ge_iff_not_gt.mp (Lx.ge_trans hvTk hvu))
    have hLx_top : ∀ y ∈ Finset.univ \ U k, Lx.ge xk y := fun y hy ↦
      (LinearOrdering.mem_endingSet_iff Lx xk y).mp (hLx_end ▸ hy)
    have hextend : ∀ (L' : LinearOrdering C), L' ∈ S → L'.IsBeginningSet (U k) →
        L'.CoincideOn M (U k) → (∀ y ∈ Finset.univ \ U k, L'.ge xk y) → False :=
      fun L' hL'S hL'U hL'C hL'top ↦ by
        have hk1K : k + 1 ∈ K := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), L', hL'S, ?_, ?_⟩
          · rw [hU_succ k hk_lt]; intro u hu v hvu
            rw [Finset.mem_insert] at hu ⊢
            rcases hu with rfl | huU
            · by_cases hvU : v ∈ U k
              · exact Or.inr hvU
              · left; exact L'.ge_antisymm hvu
                  (hL'top v (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvU⟩))
            · exact Or.inr (hL'U u huU v hvu)
          · rw [hU_succ k hk_lt]; intro a ha b hb
            rw [Finset.mem_insert] at ha hb
            rcases ha with rfl | haU <;> rcases hb with rfl | hbU
            · simp [irrefl_of L'.gt, irrefl_of M.gt]
            · exact iff_of_false
                (asymm_of L'.gt (gt_of_isBeginningSet_mem_notMem L' hL'U hbU hxk_not))
                (asymm_of M.gt (gt_of_isBeginningSet_mem_notMem M (hUM k) hbU hxk_not))
            · exact iff_of_true (gt_of_isBeginningSet_mem_notMem L' hL'U haU hxk_not)
                (gt_of_isBeginningSet_mem_notMem M (hUM k) haU hxk_not)
            · exact hL'C a haU b hbU
        have hle := hkmax (k + 1) hk1K
        dsimp only [id_eq] at hle
        omega
    by_cases hk0 : k = 0
    · have hU0 : U k = ∅ := by ext x; simp [U, hk0]
      exact hextend Lx hLxS hLx_beg (fun x hx ↦ absurd hx (by simp [hU0])) hLx_top
    · have hUne : (U k).Nonempty := ⟨e ⟨0, by omega⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by rw [he_pos_val 0 (by omega)]; exact Nat.pos_of_ne_zero hk0⟩⟩
      have hUu : U k ≠ Finset.univ := fun h ↦ hxk_not (h ▸ Finset.mem_univ xk)
      have hLx_ncM : ¬ Lx.CoincideOn M (U k) := fun hc ↦ hextend Lx hLxS hLx_beg hc hLx_top
      have hL_ne_Lx : L ≠ Lx := fun h ↦ hLx_ncM (h ▸ hCU)
      have hncU : ¬ L.CoincideOn Lx (U k) := fun hc ↦ hLx_ncM fun a ha b hb ↦
        (hc a ha b hb).symm.trans (hCU a ha b hb)
      have hadj := hclique L Lx (Finset.mem_filter.mp hLS).2 (Finset.mem_filter.mp hLxS).2
        hL_ne_Lx
      rw [prop_MCP_vertex_adj hL_ne_Lx] at hadj
      rcases hadj (U k) hUne hUu hLU hLx_beg with hcu | hcc
      · exact hncU hcu
      · refine hextend L hLS hLU hCU fun y hy ↦ ?_
        have hxk_in : xk ∈ Finset.univ \ U k := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxk_not⟩
        rcases hLx_top y hy with hxy | hgt
        · rw [← hxy]; exact L.ge_refl xk
        · exact Or.inr ((hcc xk hxk_in y hy).mpr hgt)

/-- **Turansick's identifiability theorem** (`prop_Turansick`): a distribution `Pr ∈ probSimplex`
on `LinearOrdering C` is identified in the Multiple Choice Model iff there is no pair `L, L'` with
`Pr L > 0`, `Pr L' > 0`, and `TuransickCond2 L L'`. -/
theorem prop_Turansick {C : Type*} [Fintype C] [DecidableEq C]
    {Pr : LinearOrdering C → ℝ} (hPr : Pr ∈ probSimplex (LinearOrdering C)) :
    IsIdentifiedDistribution C Pr ↔
      ¬ ∃ L L' : LinearOrdering C, 0 < Pr L ∧ 0 < Pr L' ∧ TuransickCond2 L L' := by
  classical
  constructor
  · intro hid ⟨L, L', hL, hL', hT⟩
    obtain ⟨U, hUne, hUu, hUL, hUL', hncU, hncUc⟩ :=
      (turansickCond2_iff_exists_beginningSet L L').mp hT
    let M₁ := spliceOrder L L' U
    let M₂ := spliceOrder L' L U
    have hM₁_ne_L : M₁ ≠ L := fun h ↦ hncUc fun x hx y hy ↦ by
      have hx' : x ∉ U := (Finset.mem_sdiff.mp hx).2
      have hy' : y ∉ U := (Finset.mem_sdiff.mp hy).2
      have h1 : M₁.gt x y ↔ L'.gt x y := by
        simp only [M₁, spliceOrder]; constructor
        · rintro (⟨hU, _⟩ | ⟨hU, _⟩ | ⟨_, _, hgt⟩) <;> [exact absurd hU hx'; exact absurd hU hx';
            exact hgt]
        · intro hgt; exact Or.inr (Or.inr ⟨hx', hy', hgt⟩)
      rw [← h1, h]
    have hM₂_ne_L : M₂ ≠ L := fun h ↦ hncU fun x hx y hy ↦ by
      have h1 : M₂.gt x y ↔ L'.gt x y := by
        simp only [M₂, spliceOrder]; constructor
        · rintro (⟨_, hy'⟩ | ⟨_, _, hgt⟩ | ⟨hx', _⟩) <;>
            [exact absurd hy hy'; exact hgt; exact absurd hx hx']
        · intro hgt; exact Or.inr (Or.inl ⟨hx, hy, hgt⟩)
      rw [← h1, h]
    let ε : ℝ := min (Pr L) (Pr L')
    have hε : 0 < ε := lt_min hL hL'
    let d : LinearOrdering C → ℝ := fun X ↦
      (if X = M₁ then ε else 0) + (if X = M₂ then ε else 0) -
        ((if X = L then ε else 0) + (if X = L' then ε else 0))
    let Pr' : LinearOrdering C → ℝ := fun X ↦ Pr X + d X
    have hPr'_mem : Pr' ∈ probSimplex (LinearOrdering C) := by
      refine ⟨fun X ↦ ?_, ?_⟩
      · dsimp only [Pr', d]
        have hX : 0 ≤ Pr X := hPr.1 X
        have hεL : ε ≤ Pr L := min_le_left _ _
        have hεL' : ε ≤ Pr L' := min_le_right _ _
        by_cases h1 : X = L <;> by_cases h2 : X = L'
        · subst h1; subst h2; exfalso; exact hncU fun _ _ _ _ ↦ Iff.rfl
        · subst h1; split_ifs <;> linarith
        · subst h2; split_ifs <;> linarith
        · split_ifs <;> linarith
      · simp only [Pr', d, Finset.sum_add_distrib, Finset.sum_sub_distrib, hPr.2]
        simp [Finset.sum_ite_eq']
    have hmcm_eq : mcmLinearMap C Pr' = mcmLinearMap C Pr := by
      have hd_eq : mcmLinearMap C d = 0 := by
        have hsplit : d = ε • (Pi.single M₁ (1 : ℝ) + Pi.single M₂ (1 : ℝ) -
            (Pi.single L (1 : ℝ) + Pi.single L' (1 : ℝ))) := by
          ext X
          simp only [d, Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, Pi.single_apply]
          split_ifs <;> ring
        rw [hsplit, LinearMap.map_smul, map_sub, map_add, map_add, mcmLinearMap_single,
          mcmLinearMap_single, mcmLinearMap_single, mcmLinearMap_single,
          pointOfLinearOrdering_spliceOrder_sum hUL hUL', sub_self, smul_zero]
      have hPr'_eq : Pr' = Pr + d := rfl
      rw [hPr'_eq, map_add, hd_eq, add_zero]
    have hPr'_ne : Pr' ≠ Pr := fun heq ↦ by
      have hval := congrFun heq L
      have hLL' : L ≠ L' := fun h ↦ by subst h; exact hncU fun _ _ _ _ ↦ Iff.rfl
      dsimp only [Pr', d] at hval
      simp only [hM₁_ne_L.symm, hM₂_ne_L.symm, ↓reduceIte, hLL', add_zero] at hval
      linarith
    exact hPr'_ne (hid.2 Pr' hPr'_mem hmcm_eq)
  · intro hnot
    push Not at hnot
    refine ⟨hPr, fun Pr' hPr' hmcm ↦ ?_⟩
    have hclique : ∀ L₁ L₂ : LinearOrdering C, 0 < Pr L₁ → 0 < Pr L₂ → L₁ ≠ L₂ →
        IsAdjacentVertices (mcp C) (pointOfLinearOrdering C L₁) (pointOfLinearOrdering C L₂) :=
      fun L₁ L₂ h1 h2 hne ↦ by
        have hnt := hnot L₁ L₂ h1 h2
        rw [turansickCond2_iff_ne_and_not_adjacent] at hnt
        exact not_not.mp fun hn ↦ hnt ⟨hne, hn⟩
    let S : Finset (LinearOrdering C) := Finset.univ.filter (fun L ↦ 0 < Pr L)
    let d : LinearOrdering C → ℝ := Pr' - Pr
    have hd_supp : ∀ L ∉ S, d L = 0 := fun L hLS ↦ by
      have hPrL0 : Pr L = 0 := le_antisymm (by
        by_contra hpos; push Not at hpos
        exact hLS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)) (hPr.1 L)
      have hPrL'0 : Pr' L = 0 := le_antisymm (by
        by_contra hpos; push Not at hpos
        have := supp_subset_of_mcmLinearMap_eq hPr hPr' hmcm hclique hpos
        exact absurd this (by linarith)) (hPr'.1 L)
      simp [d, hPrL0, hPrL'0]
    have hsum0 : ∑ L : LinearOrdering C, d L = 0 := by
      simp [d, Finset.sum_sub_distrib, hPr.2, hPr'.2]
    have hmcm0 : mcmLinearMap C d = 0 := by
      change mcmLinearMap C (Pr' - Pr) = 0
      rw [map_sub, hmcm, sub_self]
    have hd0 := eq_zero_of_clique_mcmLinearMap_eq_zero
      (fun L₁ h1 L₂ h2 hne ↦ hclique L₁ L₂ (Finset.mem_filter.mp h1).2
        (Finset.mem_filter.mp h2).2 hne) hd_supp hsum0 hmcm0
    ext L; exact sub_eq_zero.mp (hd0 L)

/-- **Geometric Turansick characterization** (`subs_identifiability`): `Pr ∈ probSimplex` is
identified iff any two distinct orderings in `supp(Pr)` yield adjacent vertices of `mcp C`. -/
theorem isIdentifiedDistribution_iff_pairwise_adj {C : Type*} [Fintype C] [DecidableEq C]
    {Pr : LinearOrdering C → ℝ} (hPr : Pr ∈ probSimplex (LinearOrdering C)) :
    IsIdentifiedDistribution C Pr ↔
      ∀ L L' : LinearOrdering C, 0 < Pr L → 0 < Pr L' →
        L = L' ∨ IsAdjacentVertices (mcp C) (pointOfLinearOrdering C L)
          (pointOfLinearOrdering C L') := by
  rw [prop_Turansick hPr]
  push Not
  refine ⟨fun h L L' hL hL' ↦ ?_, fun h L L' hL hL' hT ↦ ?_⟩
  · have hnt := h L L' hL hL'
    rw [turansickCond2_iff_ne_and_not_adjacent, not_and, not_not] at hnt
    exact or_iff_not_imp_left.mpr hnt
  · rcases h L L' hL hL' with rfl | hadj
    · exact ((turansickCond2_iff_ne_and_not_adjacent L L).mp hT).1 rfl
    · exact ((turansickCond2_iff_ne_and_not_adjacent L L').mp hT).2 hadj

/-- Unconditional non-degenerate witness for `prop_Turansick`: a uniform mixture of two distinct
linear orderings on `Fin 3` is identified, whereas a uniform mixture of two non-adjacent linear
orderings on `Fin 4` satisfies `TuransickCond2` and fails identifiability. -/
theorem prop_Turansick_witness :
    (∃ (L₁ L₂ : LinearOrdering (Fin 3)) (Pr₁ : LinearOrdering (Fin 3) → ℝ),
      L₁ ≠ L₂ ∧ Pr₁ ∈ probSimplex (LinearOrdering (Fin 3)) ∧
      0 < Pr₁ L₁ ∧ 0 < Pr₁ L₂ ∧ IsIdentifiedDistribution (Fin 3) Pr₁) ∧
    (∃ (M₁ M₂ : LinearOrdering (Fin 4)) (Pr₂ : LinearOrdering (Fin 4) → ℝ),
      M₁ ≠ M₂ ∧ Pr₂ ∈ probSimplex (LinearOrdering (Fin 4)) ∧
      0 < Pr₂ M₁ ∧ 0 < Pr₂ M₂ ∧ TuransickCond2 M₁ M₂ ∧
      ¬ IsIdentifiedDistribution (Fin 4) Pr₂) := by
  classical
  have hmix : ∀ {C : Type} [Fintype C] {A B : LinearOrdering C} (hAB : A ≠ B),
      let P : LinearOrdering C → ℝ := fun X ↦ if X = A then 1 / 2 else if X = B then 1 / 2 else 0
      P ∈ probSimplex (LinearOrdering C) ∧ 0 < P A ∧ 0 < P B := by
    intro C _ A B hAB P
    refine ⟨⟨fun X ↦ by dsimp [P]; split_ifs <;> norm_num, ?_⟩,
      by simp [P], by simp [P, hAB.symm]⟩
    have hs : ∑ X : LinearOrdering C, P X = ∑ X : LinearOrdering C,
        ((if X = A then (1 / 2 : ℝ) else 0) + (if X = B then (1 / 2 : ℝ) else 0)) :=
      Finset.sum_congr rfl fun X _ ↦ by
        by_cases h1 : X = A <;> by_cases h2 : X = B
        · exact absurd (h1.symm.trans h2) hAB
        all_goals simp [P, h1, h2, hAB, hAB.symm]
    rw [hs, Finset.sum_add_distrib]; simp [Finset.sum_ite_eq']; norm_num
  obtain ⟨⟨L₁, L₂, hL12, _⟩, ⟨M₁, M₂, hM12, hnadjM⟩⟩ := prop_MCP_vertex_adj_witness
  obtain ⟨hPr₁_mem, hPr₁_A, hPr₁_B⟩ := hmix hL12
  obtain ⟨hPr₂_mem, hPr₂_A, hPr₂_B⟩ := hmix hM12
  have hPr₁_id : IsIdentifiedDistribution (Fin 3)
      (fun X ↦ if X = L₁ then 1 / 2 else if X = L₂ then 1 / 2 else 0) := by
    rw [isIdentifiedDistribution_iff_pairwise_adj hPr₁_mem]; intro A B _ _
    by_cases hAB : A = B
    · exact Or.inl hAB
    · right
      have hadj := congrArg (fun G ↦ G.Adj
        ⟨pointOfLinearOrdering (Fin 3) A, by rw [extremePoints_mcp]; exact ⟨A, rfl⟩⟩
        ⟨pointOfLinearOrdering (Fin 3) B, by rw [extremePoints_mcp]; exact ⟨B, rfl⟩⟩)
        (vertexGraph_mcp_eq_top_of_le_three (C := Fin 3) (by decide))
      change IsAdjacentVertices (mcp (Fin 3))
        (pointOfLinearOrdering (Fin 3) A) (pointOfLinearOrdering (Fin 3) B) =
        ((⟨pointOfLinearOrdering (Fin 3) A, _⟩ : (mcp (Fin 3)).extremePoints ℝ) ≠
          ⟨pointOfLinearOrdering (Fin 3) B, _⟩) at hadj
      exact hadj.mpr fun h ↦ hAB (pointOfLinearOrdering_injective (Fin 3) (congrArg Subtype.val h))
  have hT2 : TuransickCond2 M₁ M₂ :=
    (turansickCond2_iff_ne_and_not_adjacent M₁ M₂).mpr ⟨hM12, hnadjM⟩
  have hPr₂_nid : ¬ IsIdentifiedDistribution (Fin 4)
      (fun X ↦ if X = M₁ then 1 / 2 else if X = M₂ then 1 / 2 else 0) := by
    rw [prop_Turansick hPr₂_mem, not_not]; exact ⟨M₁, M₂, hPr₂_A, hPr₂_B, hT2⟩
  exact ⟨⟨L₁, L₂, _, hL12, hPr₁_mem, hPr₁_A, hPr₁_B, hPr₁_id⟩,
    ⟨M₁, M₂, _, hM12, hPr₂_mem, hPr₂_A, hPr₂_B, hT2, hPr₂_nid⟩⟩

end Identifiability

/-! ### Formal errata counterexamples (Section 3 and Section 8) -/

section Section3And8Errata

/-- Explicit counterexample to `EQ_path_for_L` / `EQ_path_for_L_rep` on `C = Fin 2`: for the
linear ordering `0 >_L 1`, `ρ(p^L)` vanishes on `(∅, {0})` and equals `1` on `(∅, {1})`, because
`ρ(p^L)` is the characteristic vector of the ending-set path rather than the beginning-set path. -/
theorem erratum_EQ_path_for_L :
    ∃ L : LinearOrdering (Fin 2),
      L.gt 0 1 ∧
      rhoMap (Fin 2) (pointOfLinearOrdering (Fin 2) L)
        (dloArc (Fin 2) {0} (Finset.mem_singleton_self 0)) = 0 ∧
      rhoMap (Fin 2) (pointOfLinearOrdering (Fin 2) L)
        (dloArc (Fin 2) {1} (Finset.mem_singleton_self 1)) = 1 := by
  let L : LinearOrdering (Fin 2) :=
    ⟨fun i j ↦ i < j,
      { irrefl := fun _ h ↦ lt_irrefl _ h
        trans := fun _ _ _ h1 h2 ↦ lt_trans h1 h2
        trichotomous := fun a b h1 h2 ↦ le_antisymm (not_lt.mp h2) (not_lt.mp h1) }⟩
  have hgt : L.gt 0 1 := by rw [LinearOrdering.gt_def]; decide
  have h0 : L.endingSet 0 = Finset.univ := by
    ext x
    simp only [LinearOrdering.mem_endingSet_iff, Finset.mem_univ, iff_true, LinearOrdering.ge_def,
      L, LinearOrdering.gt_def]
    fin_cases x <;> [left; right] <;> decide
  have h1 : L.endingSet 1 = {1} := by
    ext x
    simp only [LinearOrdering.mem_endingSet_iff, Finset.mem_singleton, LinearOrdering.ge_def,
      L, LinearOrdering.gt_def]
    fin_cases x
    · exact iff_of_false
        (by rintro (h | h) <;> [exact absurd h (by decide); exact absurd h (by decide)])
        (by decide)
    · exact iff_of_true (Or.inl rfl) rfl
  refine ⟨L, hgt, ?_, ?_⟩
  · rw [rhoMap_pointOfLinearOrdering, charVec_apply, dloArc_mem_endingSetPath_iff]
    split_ifs with hs
    · exfalso; have := hs; rw [h0] at this; have := congrArg Finset.card this; simp at this
    · rfl
  · rw [rhoMap_pointOfLinearOrdering, charVec_apply, dloArc_mem_endingSetPath_iff, h1]; simp

/-- Explicit counterexample to the intermediate-node disjointness claim in the proof of the
diameter-`2` corollary (`SE_MCP_flows`) on `C = Fin 4`: for `P` starting with `(∅, {0})`, `Q`
starting with `(∅, {1})`, and `R` ending with `(univ \ {0, 1}, univ \ {0})` and
`(univ \ {0}, univ)`, the nontrivial node `univ \ {0} = {1, 2, 3}` lies on both `R` and `Q`. -/
theorem erratum_cor_diam_mcp_proof :
    ∃ (L_P L_Q L_R : LinearOrdering (Fin 4)),
      dloArc (Fin 4) {0} (Finset.mem_singleton_self 0) ∈ endingSetPath (Fin 4) L_P ∧
      dloArc (Fin 4) {1} (Finset.mem_singleton_self 1) ∈ endingSetPath (Fin 4) L_Q ∧
      @dloArc (Fin 4) _ (Finset.univ \ {0}) 1 (by decide) ∈ endingSetPath (Fin 4) L_R ∧
      @dloArc (Fin 4) _ (Finset.univ \ {0, 1}) 2 (by decide) ∈ endingSetPath (Fin 4) L_R ∧
      ∃ a_Q ∈ endingSetPath (Fin 4) L_Q, ∃ a_R ∈ endingSetPath (Fin 4) L_R,
        a_Q.1.2 ≠ ∅ ∧ a_Q.1.2 ≠ Finset.univ ∧ a_Q.1.2 = a_R.1.2 := by
  let L_P : LinearOrdering (Fin 4) :=
    ⟨fun i j ↦ j < i,
      { irrefl := fun _ h ↦ lt_irrefl _ h
        trans := fun _ _ _ h1 h2 ↦ lt_trans h2 h1
        trichotomous := fun a b h1 h2 ↦ le_antisymm (not_lt.mp h1) (not_lt.mp h2) }⟩
  let L_Q : LinearOrdering (Fin 4) :=
    ⟨fun i j ↦
        (if i = 0 then (0 : ℕ) else if i = 2 then 1 else if i = 3 then 2 else 3) <
        (if j = 0 then (0 : ℕ) else if j = 2 then 1 else if j = 3 then 2 else 3),
      { irrefl := fun _ h ↦ lt_irrefl _ h
        trans := fun _ _ _ h1 h2 ↦ lt_trans h1 h2
        trichotomous := fun a b h1 h2 ↦ by
          fin_cases a <;> fin_cases b <;> revert h1 h2 <;> decide }⟩
  let L_R : LinearOrdering (Fin 4) :=
    ⟨fun i j ↦ i < j,
      { irrefl := fun _ h ↦ lt_irrefl _ h
        trans := fun _ _ _ h1 h2 ↦ lt_trans h1 h2
        trichotomous := fun a b h1 h2 ↦ le_antisymm (not_lt.mp h2) (not_lt.mp h1) }⟩
  have hP0 : dloArc (Fin 4) {0} (Finset.mem_singleton_self 0) ∈ endingSetPath (Fin 4) L_P := by
    rw [dloArc_mem_endingSetPath_iff]; ext x
    simp only [LinearOrdering.mem_endingSet_iff, LinearOrdering.ge_def, Finset.mem_singleton,
      L_P, LinearOrdering.gt_def]
    fin_cases x <;> decide
  have hQ1 : dloArc (Fin 4) {1} (Finset.mem_singleton_self 1) ∈ endingSetPath (Fin 4) L_Q := by
    rw [dloArc_mem_endingSetPath_iff]; ext x
    simp only [LinearOrdering.mem_endingSet_iff, LinearOrdering.ge_def, Finset.mem_singleton,
      L_Q, LinearOrdering.gt_def]
    fin_cases x <;> decide
  have hR0 : @dloArc (Fin 4) _ (Finset.univ \ {0}) 1 (by decide) ∈ endingSetPath (Fin 4) L_R := by
    rw [dloArc_mem_endingSetPath_iff]; ext x
    simp only [LinearOrdering.mem_endingSet_iff, LinearOrdering.ge_def, Finset.mem_sdiff,
      Finset.mem_univ, Finset.mem_singleton, true_and, L_R, LinearOrdering.gt_def]
    fin_cases x <;> decide
  have hR01 :
      @dloArc (Fin 4) _ (Finset.univ \ {0, 1}) 2 (by decide) ∈ endingSetPath (Fin 4) L_R := by
    rw [dloArc_mem_endingSetPath_iff]; ext x
    simp only [LinearOrdering.mem_endingSet_iff, LinearOrdering.ge_def, Finset.mem_sdiff,
      Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and, L_R,
        LinearOrdering.gt_def]
    fin_cases x <;> decide
  have hQ0 : @dloArc (Fin 4) _ (Finset.univ \ {0}) 2 (by decide) ∈ endingSetPath (Fin 4) L_Q := by
    rw [dloArc_mem_endingSetPath_iff]; ext x
    simp only [LinearOrdering.mem_endingSet_iff, LinearOrdering.ge_def, Finset.mem_sdiff,
      Finset.mem_univ, Finset.mem_singleton, true_and, L_Q, LinearOrdering.gt_def]
    fin_cases x <;> decide
  exact ⟨L_P, L_Q, L_R, hP0, hQ1, hR0, hR01,
    @dloArc (Fin 4) _ (Finset.univ \ {0}) 2 (by decide), hQ0,
    @dloArc (Fin 4) _ (Finset.univ \ {0}) 1 (by decide), hR0,
    by decide, by decide, rfl⟩

end Section3And8Errata

end Papers.arxiv_2207_06925
