module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Dunajski, "Maximising the number of
   regions when embedding a N-cycle graph", arXiv:2208.02324, https://arxiv.org/abs/2208.02324.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2208_02324.PlanarizationEuler

/-!
# Intersecting Edge Pairs, Universal Upper Bounds, and General-Position Exact Formulas

Defines `intersectingEdgePairs` (unordered pairs of distinct cycle edges whose segments meet),
proves the unconditional intersection bound `F + N ≤ |intersectingEdgePairs| + 1` (holding even
with higher-multiplicity intersections), derives the universal bound `F ≤ (N - 1) * (N - 2) / 2`
and `BddAbove`, and proves the exact `SimpleGraph.IsSimpleDrawing` (general-position) formulas for
vertices, subedges, regions, splitters, and one-off splitters from `arXiv:2208.02324`.

## Main declarations

- Intersecting edge pairs and unconditional upper bounds:
  `intersectingEdgePairs`, `intersectingEdgePairs_def`, `mem_intersectingEdgePairs_iff`,
  `twice_ncard_intersectingEdgePairs`, `ncard_edgeSet_inter_le`,
  `ncard_edgeSet_inter_le_of_not_isSplitter`,
  `IsStraightLineCycleDrawing.ncard_edgeVertices_le_inter`,
  `IsStraightLineCycleDrawing.ncard_subdivisionVertices_le`,
  `IsStraightLineCycleDrawing.enclosedRegionCount_add_le_intersectingEdgePairs`,
  `IsStraightLineCycleDrawing.ncard_intersectingEdgePairs_le`,
  `IsStraightLineCycleDrawing.enclosedRegionCount_le_choose_two`,
  `bddAbove_enclosedRegionCount_set`, `IsStraightLineCycleDrawing.le_maxCycleRegions'`.
- Exact general-position (`SimpleGraph.IsSimpleDrawing`) formulas and strict triple-crossing loss:
  `IsStraightLineCycleDrawing.ncard_incident_edges_eq_two`,
  `IsStraightLineCycleDrawing.isSimpleDrawing_iff_forall_ncard_incident_edges_eq_two`,
  `IsStraightLineCycleDrawing.enclosedRegionCount_add_lt_intersectingEdgePairs_of_not_isSimple`,
  `IsStraightLineCycleDrawing.two_mul_ncard_subdivisionVertices_of_isSimple`,
  `IsStraightLineCycleDrawing.ncard_subdivisionVertices_eq_intersectingEdgePairs`,
  `IsStraightLineCycleDrawing.ncard_subdivisionGraph_edgeSet_of_isSimple`,
  `IsStraightLineCycleDrawing.enclosedRegionCount_of_isSimple`,
  `IsStraightLineCycleDrawing.ncard_edgeVertices_of_isSimple`,
  `IsSplitter.ncard_edgeVertices_of_isSimple`, `IsSplitter.ncard_edgeSubedges_of_isSimple`,
  `IsOneOffSplitter.ncard_edgeVertices_of_isSimple`,
  `IsOneOffSplitter.ncard_edgeSubedges_of_isSimple`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.02324`):
- Lines 70–76: `intersectingEdgePairs`, `twice_ncard_intersectingEdgePairs`,
  `IsStraightLineCycleDrawing.enclosedRegionCount_add_le_intersectingEdgePairs`, and
  `IsStraightLineCycleDrawing.enclosedRegionCount_of_isSimple`.
- Lines 81–82: `ncard_edgeSet_inter_le`, `ncard_edgeSet_inter_le_of_not_isSplitter`,
  `IsSplitter.ncard_edgeVertices_of_isSimple`, `IsSplitter.ncard_edgeSubedges_of_isSimple`,
  `IsOneOffSplitter.ncard_edgeVertices_of_isSimple`, and
  `IsOneOffSplitter.ncard_edgeSubedges_of_isSimple`.
- Lines 93–105 and 136–148: `IsStraightLineCycleDrawing.ncard_incident_edges_eq_two`,
  `IsStraightLineCycleDrawing.two_mul_ncard_subdivisionVertices_of_isSimple`,
  `IsStraightLineCycleDrawing.ncard_subdivisionVertices_eq_intersectingEdgePairs`,
  `IsStraightLineCycleDrawing.ncard_subdivisionGraph_edgeSet_of_isSimple`, and
  `IsStraightLineCycleDrawing.enclosedRegionCount_le_choose_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02324

open SimpleGraph Complex Function Set
open scoped unitInterval

/-! ### 1. Intersecting Edge Pairs and Unconditional Region Upper Bounds -/

section UnconditionalBounds

/-- Unordered pairs of distinct cycle edges whose straight-line segments intersect in `ℂ`
(either at a shared cycle corner or at an interior crossing). -/
noncomputable def intersectingEdgePairs (N : ℕ) (ν : Fin N → ℂ) :
    Set (Sym2 (Sym2 (Fin N))) :=
  {q | ∃ e₁ ∈ (cycleGraph N).edgeSet, ∃ e₂ ∈ (cycleGraph N).edgeSet,
    e₁ ≠ e₂ ∧ q = s(e₁, e₂) ∧ (edgeSegment ν e₁ ∩ edgeSegment ν e₂).Nonempty}

/-- Definitional expansion of `intersectingEdgePairs`. -/
theorem intersectingEdgePairs_def (N : ℕ) (ν : Fin N → ℂ) :
    intersectingEdgePairs N ν =
      {q | ∃ e₁ ∈ (cycleGraph N).edgeSet, ∃ e₂ ∈ (cycleGraph N).edgeSet,
        e₁ ≠ e₂ ∧ q = s(e₁, e₂) ∧ (edgeSegment ν e₁ ∩ edgeSegment ν e₂).Nonempty} := by
  rfl

/-- Membership characterization for `intersectingEdgePairs`. -/
@[simp, grind =]
theorem mem_intersectingEdgePairs_iff {N : ℕ} {ν : Fin N → ℂ}
    {q : Sym2 (Sym2 (Fin N))} :
    q ∈ intersectingEdgePairs N ν ↔
      ∃ e₁ ∈ (cycleGraph N).edgeSet, ∃ e₂ ∈ (cycleGraph N).edgeSet,
        e₁ ≠ e₂ ∧ q = s(e₁, e₂) ∧ (edgeSegment ν e₁ ∩ edgeSegment ν e₂).Nonempty :=
  Iff.rfl

private lemma card_filter_prod_eq_two_mul_card_image_sym2 {α : Type*} [DecidableEq α]
    (s : Finset α) (R : α → α → Prop) [DecidableRel R]
    (hsymm : ∀ a b, R a b → R b a) (hirrefl : ∀ a, ¬ R a a) :
    ((s ×ˢ s).filter fun x ↦ R x.1 x.2).card =
      2 * (((s ×ˢ s).filter fun x ↦ R x.1 x.2).image fun x ↦ s(x.1, x.2)).card := by
  let P := (s ×ˢ s).filter fun x ↦ R x.1 x.2
  let π : α × α → Sym2 α := fun x ↦ s(x.1, x.2)
  rw [Finset.card_eq_sum_card_image π P]
  have hfib : ∀ q ∈ P.image π, (P.filter fun x ↦ π x = q).card = 2 := by
    intro q hq
    obtain ⟨⟨a, b⟩, habP, hq_eq⟩ := Finset.mem_image.mp hq
    subst hq_eq
    obtain ⟨hab_mem, habR⟩ := Finset.mem_filter.mp habP
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab_mem
    have hab_ne : a ≠ b := fun h ↦ hirrefl a (h ▸ habR)
    have hset : P.filter (fun x ↦ π x = s(a, b)) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Sym2.eq_iff, P, π]
      constructor
      · rintro ⟨-, hsym⟩
        exact hsym
      · rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · rw [hx, hy]
          exact ⟨⟨⟨ha, hb⟩, habR⟩, Or.inl ⟨rfl, rfl⟩⟩
        · rw [hx, hy]
          exact ⟨⟨⟨hb, ha⟩, hsymm a b habR⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [hset, Finset.card_pair]
    intro heq
    exact hab_ne (Prod.mk.inj heq).1
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Double-counting unordered intersecting edge pairs across all cycle edges. -/
theorem twice_ncard_intersectingEdgePairs (N : ℕ) (ν : Fin N → ℂ) :
    2 * (intersectingEdgePairs N ν).ncard =
      ∑ e ∈ (cycleGraph N).edgeFinset,
        {e' ∈ (cycleGraph N).edgeSet |
          e' ≠ e ∧ (edgeSegment ν e ∩ edgeSegment ν e').Nonempty}.ncard := by
  classical
  let E_fin := (cycleGraph N).edgeFinset
  let R : Sym2 (Fin N) → Sym2 (Fin N) → Prop :=
    fun e₁ e₂ ↦ e₁ ≠ e₂ ∧ (edgeSegment ν e₁ ∩ edgeSegment ν e₂).Nonempty
  have hsymm : ∀ a b, R a b → R b a := fun a b ⟨hne, h⟩ ↦
    ⟨hne.symm, by rwa [inter_comm]⟩
  have hirrefl : ∀ a, ¬ R a a := fun _ h ↦ h.1 rfl
  let P := (E_fin ×ˢ E_fin).filter fun x ↦ R x.1 x.2
  have himg : ((P.image fun x ↦ s(x.1, x.2) : Finset _) : Set _) = intersectingEdgePairs N ν := by
    ext q
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      mem_edgeFinset, Prod.exists, mem_intersectingEdgePairs_iff, P, E_fin, R]
    constructor
    · rintro ⟨e₁, e₂, ⟨⟨he₁, he₂⟩, hne, hint⟩, rfl⟩
      exact ⟨e₁, he₁, e₂, he₂, hne, rfl, hint⟩
    · rintro ⟨e₁, he₁, e₂, he₂, hne, rfl, hint⟩
      exact ⟨e₁, e₂, ⟨⟨he₁, he₂⟩, hne, hint⟩, rfl⟩
  have hcard_img : (intersectingEdgePairs N ν).ncard =
      (P.image fun x ↦ s(x.1, x.2)).card := by
    rw [← himg, Set.ncard_coe_finset]
  rw [hcard_img, ← card_filter_prod_eq_two_mul_card_image_sym2 E_fin R hsymm hirrefl]
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := E_fin)
    (fun x hx ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).1)]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hbij : (P.filter fun x ↦ x.1 = e) =
      (E_fin.filter fun e' ↦ e' ≠ e ∧ (edgeSegment ν e ∩ edgeSegment ν e').Nonempty).image
        (fun e' ↦ (e, e')) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq, P, R]
    constructor
    · rintro ⟨⟨⟨_, hb⟩, hne, hint⟩, rfl⟩
      exact ⟨b, ⟨hb, hne.symm, hint⟩, rfl, rfl⟩
    · rintro ⟨e', ⟨he', hne, hint⟩, rfl, rfl⟩
      exact ⟨⟨⟨he, he'⟩, hne.symm, hint⟩, rfl⟩
  rw [hbij, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
  rw [← Set.ncard_coe_finset]
  congr 1
  ext e'
  simp [E_fin]

/-- Any cycle edge in `cycleGraph N` (`3 ≤ N`) intersects at most `N - 1` other cycle edges. -/
theorem ncard_edgeSet_inter_le {N : ℕ} (hN : 3 ≤ N) (ν : Fin N → ℂ) {e : Sym2 (Fin N)}
    (he : e ∈ (cycleGraph N).edgeSet) :
    {e' ∈ (cycleGraph N).edgeSet |
      e' ≠ e ∧ (edgeSegment ν e ∩ edgeSegment ν e').Nonempty}.ncard ≤ N - 1 := by
  have hsub : {e' ∈ (cycleGraph N).edgeSet |
      e' ≠ e ∧ (edgeSegment ν e ∩ edgeSegment ν e').Nonempty} ⊆
      (cycleGraph N).edgeSet \ {e} := fun _ ⟨he', hne, _⟩ ↦ ⟨he', hne⟩
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hadd := Set.ncard_sdiff_singleton_add_one he (Set.toFinite (cycleGraph N).edgeSet)
  rw [ncard_edgeSet_cycleGraph hN] at hadd
  omega

/-- Any cycle edge in `cycleGraph N` (`3 ≤ N`) that is not a splitter intersects at most `N - 2`
other cycle edges. -/
theorem ncard_edgeSet_inter_le_of_not_isSplitter {N : ℕ} (hN : 3 ≤ N) {ν : Fin N → ℂ}
    {e : Sym2 (Fin N)} (he : e ∈ (cycleGraph N).edgeSet) (hns : ¬ IsSplitter ν e) :
    {e' ∈ (cycleGraph N).edgeSet |
      e' ≠ e ∧ (edgeSegment ν e ∩ edgeSegment ν e').Nonempty}.ncard ≤ N - 2 := by
  rw [isSplitter_iff, not_and, not_forall] at hns
  obtain ⟨e₀, he₀_prop⟩ := hns he
  push Not at he₀_prop
  obtain ⟨he₀, hne₀, hempty⟩ := he₀_prop
  have hsub : {e' ∈ (cycleGraph N).edgeSet |
      e' ≠ e ∧ (edgeSegment ν e ∩ edgeSegment ν e').Nonempty} ⊆
      ((cycleGraph N).edgeSet \ {e}) \ {e₀} := by
    rintro e' ⟨he', hne, hint⟩
    refine ⟨⟨he', hne⟩, ?_⟩
    rintro rfl
    exact hint.ne_empty hempty
  have hfin : (cycleGraph N).edgeSet.Finite := Set.toFinite _
  have h1 := Set.ncard_sdiff_singleton_add_one he hfin
  rw [ncard_edgeSet_cycleGraph hN] at h1
  have he₀_mem : e₀ ∈ (cycleGraph N).edgeSet \ {e} := ⟨he₀, hne₀⟩
  have h2 := Set.ncard_sdiff_singleton_add_one he₀_mem hfin.sdiff
  have hle := Set.ncard_le_ncard hsub hfin.sdiff.sdiff
  omega

private lemma sum_incident_other_eq_ncard_inter {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) {e : Sym2 (Fin N)}
    (he : e ∈ (cycleGraph N).edgeSet) :
    ∑ p ∈ (finite_edgeVertices N ν e).toFinset,
      ({e' ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e'}.ncard - 1) =
      {e' ∈ (cycleGraph N).edgeSet |
        e' ≠ e ∧ (edgeSegment ν e ∩ edgeSegment ν e').Nonempty}.ncard := by
  classical
  let A_fin := (finite_edgeVertices N ν e).toFinset
  let B_set := {e' ∈ (cycleGraph N).edgeSet |
    e' ≠ e ∧ (edgeSegment ν e ∩ edgeSegment ν e').Nonempty}
  let B_fin := (Set.toFinite B_set).toFinset
  have hB_card : B_fin.card = B_set.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  have hdouble : ∑ p ∈ A_fin, (B_fin.filter fun e' ↦ p ∈ edgeSegment ν e').card =
      ∑ e' ∈ B_fin, (A_fin.filter fun p ↦ p ∈ edgeSegment ν e').card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    exact Finset.sum_comm
  have hR_one : ∀ e' ∈ B_fin, (A_fin.filter fun p ↦ p ∈ edgeSegment ν e').card = 1 := by
    intro e' he'
    obtain ⟨he'E, hne, p₀, hp₀⟩ := (Set.Finite.mem_toFinset _).mp he'
    have hsing : A_fin.filter (fun p ↦ p ∈ edgeSegment ν e') = {p₀} := by
      ext p
      simp only [Finset.mem_filter, Set.Finite.mem_toFinset, mem_edgeVertices_iff,
        Finset.mem_singleton, A_fin]
      exact ⟨fun ⟨⟨_, hpe⟩, hpe'⟩ ↦
        hD.subsingleton_inter_edgeSegment he he'E hne.symm ⟨hpe, hpe'⟩ hp₀,
        fun h ↦ h ▸ ⟨⟨hD.mem_subdivisionVertices_of_inter he he'E hne.symm hp₀, hp₀.1⟩, hp₀.2⟩⟩
    rw [hsing, Finset.card_singleton]
  have hL_eq : ∀ p ∈ A_fin,
      ({e' ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e'}.ncard - 1) =
        (B_fin.filter fun e' ↦ p ∈ edgeSegment ν e').card := by
    intro p hp
    obtain ⟨_, hpe⟩ := mem_edgeVertices_iff.mp ((Set.Finite.mem_toFinset _).mp hp)
    let I_set := {e' ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e'}
    have hset : ((B_fin.filter fun e' ↦ p ∈ edgeSegment ν e' : Finset _) : Set _) =
        I_set \ {e} := by
      ext e'
      simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, mem_sdiff,
        mem_singleton_iff, mem_ofPred_eq, B_fin, B_set, I_set]
      exact ⟨fun ⟨⟨he'E, hne, _⟩, hpe'⟩ ↦ ⟨⟨he'E, hpe'⟩, hne⟩,
        fun ⟨⟨he'E, hpe'⟩, hne⟩ ↦ ⟨⟨he'E, hne, p, hpe, hpe'⟩, hpe'⟩⟩
    have hadd := Set.ncard_sdiff_singleton_add_one (⟨he, hpe⟩ : e ∈ I_set) (Set.toFinite I_set)
    rw [← hset, Set.ncard_coe_finset] at hadd
    dsimp only [I_set] at hadd
    omega
  rw [← hB_card, Finset.sum_congr rfl hL_eq, hdouble, Finset.sum_congr rfl hR_one,
    Finset.sum_const, smul_eq_mul, mul_one]

/-- Along any cycle edge `e` in a straight-line cycle drawing, the number of planarization
vertices on `e` is at most the number of other cycle edges intersecting `e`. -/
theorem IsStraightLineCycleDrawing.ncard_edgeVertices_le_inter {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) {e : Sym2 (Fin N)}
    (he : e ∈ (cycleGraph N).edgeSet) :
    (edgeVertices N ν e).ncard ≤
      {e' ∈ (cycleGraph N).edgeSet |
        e' ≠ e ∧ (edgeSegment ν e ∩ edgeSegment ν e').Nonempty}.ncard := by
  rw [← sum_incident_other_eq_ncard_inter hD he,
    Set.ncard_eq_toFinset_card _ (finite_edgeVertices N ν e)]
  calc
    (finite_edgeVertices N ν e).toFinset.card
      = ∑ _p ∈ (finite_edgeVertices N ν e).toFinset, 1 := by
          rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ p ∈ (finite_edgeVertices N ν e).toFinset,
          ({e' ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e'}.ncard - 1) := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have h2 := hD.two_le_ncard_incident_edges
            (mem_edgeVertices_iff.mp ((Set.Finite.mem_toFinset _).mp hp)).1
          omega

private noncomputable def pairsAtPoint (N : ℕ) (ν : Fin N → ℂ) (p : ℂ) :
    Set (Sym2 (Sym2 (Fin N))) :=
  {q | ∃ e₁ ∈ (cycleGraph N).edgeSet, ∃ e₂ ∈ (cycleGraph N).edgeSet,
    e₁ ≠ e₂ ∧ q = s(e₁, e₂) ∧ p ∈ edgeSegment ν e₁ ∩ edgeSegment ν e₂}

private lemma ncard_intersectingEdgePairs_eq_sum_pairsAtPoint {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) :
    (intersectingEdgePairs N ν).ncard =
      ∑ p ∈ (finite_subdivisionVertices N ν).toFinset, (pairsAtPoint N ν p).ncard := by
  classical
  let V_fin := (finite_subdivisionVertices N ν).toFinset
  let pf : ℂ → Finset (Sym2 (Sym2 (Fin N))) := fun p ↦ (Set.toFinite (pairsAtPoint N ν p)).toFinset
  have hdisj : (V_fin : Set ℂ).PairwiseDisjoint pf := by
    intro p₁ _ p₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq₁ hq₂
    obtain ⟨e₁, he₁, e₂, he₂, hne_e, rfl, hp₁⟩ := (Set.Finite.mem_toFinset _).mp hq₁
    obtain ⟨e₁', he₁', e₂', he₂', -, hsym, hp₂⟩ := (Set.Finite.mem_toFinset _).mp hq₂
    have hp₂' : p₂ ∈ edgeSegment ν e₁ ∩ edgeSegment ν e₂ := by
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp₂
      · exact hp₂.symm
    exact hne (hD.subsingleton_inter_edgeSegment he₁ he₂ hne_e hp₁ hp₂')
  have hunion : ((V_fin.biUnion pf : Finset _) : Set _) = intersectingEdgePairs N ν := by
    ext q
    simp only [Finset.mem_coe, Finset.mem_biUnion, Set.Finite.mem_toFinset,
      mem_intersectingEdgePairs_iff, mem_ofPred_eq, V_fin, pf, pairsAtPoint]
    constructor
    · rintro ⟨p, -, e₁, he₁, e₂, he₂, hne, rfl, hp⟩
      exact ⟨e₁, he₁, e₂, he₂, hne, rfl, p, hp⟩
    · rintro ⟨e₁, he₁, e₂, he₂, hne, rfl, p, hp⟩
      exact ⟨p, hD.mem_subdivisionVertices_of_inter he₁ he₂ hne hp,
        e₁, he₁, e₂, he₂, hne, rfl, hp⟩
  rw [← hunion, Set.ncard_coe_finset, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

private lemma two_mul_ncard_pairsAtPoint (N : ℕ) (ν : Fin N → ℂ) (p : ℂ) :
    2 * (pairsAtPoint N ν p).ncard =
      {e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard *
        ({e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard - 1) := by
  classical
  let I_set := {e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}
  let F := (Set.toFinite I_set).toFinset
  have hF_card : F.card = I_set.ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  let P := (F ×ˢ F).filter fun x ↦ x.1 ≠ x.2
  have hP_eq : P = F.offDiag := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_offDiag, P]
    tauto
  have himg : ((P.image fun x ↦ s(x.1, x.2) : Finset _) : Set _) = pairsAtPoint N ν p := by
    ext q
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
      Set.Finite.mem_toFinset, Prod.exists, mem_ofPred_eq, P, F, I_set, pairsAtPoint]
    constructor
    · rintro ⟨e₁, e₂, ⟨⟨⟨he₁, hp₁⟩, ⟨he₂, hp₂⟩⟩, hne⟩, rfl⟩
      exact ⟨e₁, he₁, e₂, he₂, hne, rfl, hp₁, hp₂⟩
    · rintro ⟨e₁, he₁, e₂, he₂, hne, rfl, hp₁, hp₂⟩
      exact ⟨e₁, e₂, ⟨⟨⟨he₁, hp₁⟩, ⟨he₂, hp₂⟩⟩, hne⟩, rfl⟩
  have hcard_img : (pairsAtPoint N ν p).ncard = (P.image fun x ↦ s(x.1, x.2)).card := by
    rw [← himg, Set.ncard_coe_finset]
  rw [hcard_img, ← card_filter_prod_eq_two_mul_card_image_sym2 F (· ≠ ·)
    (fun _ _ h ↦ h.symm) (fun _ h ↦ h rfl)]
  change P.card = _
  rw [hP_eq, Finset.offDiag_card, hF_card, ← Nat.mul_sub_one]

/-- In any straight-line cycle drawing, the number of planarization vertices is at most the number
of intersecting cycle edge pairs. -/
theorem IsStraightLineCycleDrawing.ncard_subdivisionVertices_le {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) :
    (subdivisionVertices N ν).ncard ≤ (intersectingEdgePairs N ν).ncard := by
  let V_fin := (finite_subdivisionVertices N ν).toFinset
  have hV_card : (subdivisionVertices N ν).ncard = V_fin.card := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [hV_card, ncard_intersectingEdgePairs_eq_sum_pairsAtPoint hD]
  calc
    V_fin.card = ∑ _p ∈ V_fin, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ p ∈ V_fin, (pairsAtPoint N ν p).ncard := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hμ := hD.two_le_ncard_incident_edges ((Set.Finite.mem_toFinset _).mp hp)
          have hmul := two_mul_ncard_pairsAtPoint N ν p
          have hge2 : 2 * 1 ≤ {e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard *
              ({e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard - 1) :=
            Nat.mul_le_mul hμ (by omega)
          rw [← hmul] at hge2
          omega

/-- **Unconditional Intersection Upper Bound on Enclosed Regions**: in any straight-line drawing
`ν` of `cycleGraph N` (with or without triple crossings), `enclosedRegionCount + N` is at most
`(intersectingEdgePairs N ν).ncard + 1`. -/
theorem IsStraightLineCycleDrawing.enclosedRegionCount_add_le_intersectingEdgePairs {N : ℕ}
    {ν : Fin N → ℂ} (hD : IsStraightLineCycleDrawing N ν) :
    enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) + N ≤
      (intersectingEdgePairs N ν).ncard + 1 := by
  rw [hD.enclosedRegionCount_add_eq_sum, ncard_intersectingEdgePairs_eq_sum_pairsAtPoint hD]
  refine Nat.add_le_add_right (Finset.sum_le_sum fun p hp ↦ ?_) 1
  have hμ := hD.two_le_ncard_incident_edges ((Set.Finite.mem_toFinset _).mp hp)
  have hmul := two_mul_ncard_pairsAtPoint N ν p
  have h2le : 2 * ({e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard - 1) ≤
      {e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard *
        ({e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard - 1) :=
    Nat.mul_le_mul_right _ hμ
  rw [← hmul] at h2le
  omega

/-- Every straight-line drawing of `cycleGraph N` has at most `N.choose 2` intersecting pairs of
distinct cycle edges. -/
theorem IsStraightLineCycleDrawing.ncard_intersectingEdgePairs_le {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) :
    (intersectingEdgePairs N ν).ncard ≤ N.choose 2 := by
  have h2 := twice_ncard_intersectingEdgePairs N ν
  have hsum : ∑ e ∈ (cycleGraph N).edgeFinset,
      {e' ∈ (cycleGraph N).edgeSet |
        e' ≠ e ∧ (edgeSegment ν e ∩ edgeSegment ν e').Nonempty}.ncard ≤ N * (N - 1) := by
    have hE_card : (cycleGraph N).edgeFinset.card = N := by
      rw [← Set.ncard_coe_finset, coe_edgeFinset, ncard_edgeSet_cycleGraph hD.three_le]
    calc
      ∑ e ∈ (cycleGraph N).edgeFinset,
          {e' ∈ (cycleGraph N).edgeSet |
            e' ≠ e ∧ (edgeSegment ν e ∩ edgeSegment ν e').Nonempty}.ncard
        ≤ ∑ _e ∈ (cycleGraph N).edgeFinset, (N - 1) :=
          Finset.sum_le_sum fun e he ↦
            ncard_edgeSet_inter_le hD.three_le ν (mem_edgeFinset.mp he)
      _ = N * (N - 1) := by rw [Finset.sum_const, smul_eq_mul, hE_card]
  rw [Nat.choose_two_right]
  omega

/-- Universal upper bound `enclosedRegionCount + N ≤ N.choose 2 + 1` (equivalently
`enclosedRegionCount ≤ (N - 1) * (N - 2) / 2`) for any straight-line drawing of `cycleGraph N`. -/
theorem IsStraightLineCycleDrawing.enclosedRegionCount_le_choose_two {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) :
    enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) + N ≤ N.choose 2 + 1 ∧
      enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) ≤ (N - 1) * (N - 2) / 2 := by
  have h1 := hD.enclosedRegionCount_add_le_intersectingEdgePairs.trans
    (Nat.add_le_add_right hD.ncard_intersectingEdgePairs_le 1)
  refine ⟨h1, ?_⟩
  have h3 := hD.three_le
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  rw [Nat.choose_two_right] at h1
  have hsub1 : m + 3 - 1 = m + 2 := rfl
  have hsub2 : m + 3 - 2 = m + 1 := rfl
  rw [hsub1] at h1 ⊢
  rw [hsub2]
  have hdiv1 : (m + 3) * (m + 2) / 2 * 2 = (m + 3) * (m + 2) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have : (k + k + 3) * (k + k + 2) = 2 * ((k + k + 3) * (k + 1)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
      ring
    · have : (2 * k + 1 + 3) * (2 * k + 1 + 2) = 2 * ((k + 2) * (2 * k + 3)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
      ring
  have hdiv2 : (m + 2) * (m + 1) / 2 * 2 = (m + 2) * (m + 1) := by
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have : (k + k + 2) * (k + k + 1) = 2 * ((k + 1) * (2 * k + 1)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
      ring
    · have : (2 * k + 1 + 2) * (2 * k + 1 + 1) = 2 * ((2 * k + 3) * (k + 1)) := by ring
      rw [this, Nat.mul_div_cancel_left _ (by omega)]
      ring
  have hrel : (m + 3) * (m + 2) = (m + 2) * (m + 1) + 2 * (m + 2) := by ring
  omega

/-- The set of enclosed region counts achieved by straight-line drawings of `cycleGraph N` is
bounded above for every `N : ℕ`. -/
theorem bddAbove_enclosedRegionCount_set (N : ℕ) :
    BddAbove {F : ℕ | ∃ ν : Fin N → ℂ, IsStraightLineCycleDrawing N ν ∧
      enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) = F} := by
  refine ⟨N.choose 2, ?_⟩
  rintro _ ⟨ν, hD, rfl⟩
  have h := hD.enclosedRegionCount_le_choose_two.1
  have h3 := hD.three_le
  omega

/-- Every straight-line drawing of `cycleGraph N` encloses at most `maxCycleRegions N` regions. -/
theorem IsStraightLineCycleDrawing.le_maxCycleRegions' {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) :
    enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) ≤ maxCycleRegions N :=
  hD.le_maxCycleRegions (bddAbove_enclosedRegionCount_set N)

end UnconditionalBounds

/-! ### 2. Exact Formulas for Simple (General-Position) Cycle Drawings -/

section SimpleCycleDrawings

/-- In a simple (general-position) straight-line cycle drawing, every planarization vertex lies on
exactly `2` cycle edge segments. -/
theorem IsStraightLineCycleDrawing.ncard_incident_edges_eq_two {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν)
    (hS : (cycleGraph N).IsSimpleDrawing ν (straightLineArc ν))
    {p : ℂ} (hp : p ∈ subdivisionVertices N ν) :
    {e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard = 2 := by
  by_cases hcorner : p ∈ range ν
  · obtain ⟨w, rfl⟩ := hcorner
    exact hD.ncard_incident_edges_corner w
  · let S := {e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}
    have hge2 : 2 ≤ S.ncard := hD.two_le_ncard_incident_edges hp
    by_contra hne2
    change ¬ S.ncard = 2 at hne2
    have hgt2 : 2 < S.ncard := by omega
    have hS_fin : S.Finite := Set.toFinite _
    obtain ⟨e₁, he₁⟩ := (Set.ncard_pos hS_fin).mp (by omega : 0 < S.ncard)
    have hrem := Set.ncard_sdiff_singleton_add_one he₁ hS_fin
    obtain ⟨e₂, he₂, e₃, he₃, hne23⟩ :=
      (Set.one_lt_ncard hS_fin.sdiff).mp (by omega : 1 < (S \ {e₁}).ncard)
    have hne12 : e₁ ≠ e₂ := fun h ↦ he₂.2 (h.symm ▸ rfl)
    have hne13 : e₁ ≠ e₃ := fun h ↦ he₃.2 (h.symm ▸ rfl)
    have hopen : ∀ {e : Sym2 (Fin N)}, e ∈ S →
        ∀ u v : Fin N, e = s(u, v) → (h : (cycleGraph N).Adj u v) →
          p ∈ straightLineArc ν h '' Ioo (0 : I) 1 := by
      rintro _ ⟨_, hp_mem⟩ u v rfl h
      rw [straightLineArc_image_Ioo]
      rcases (mem_edgeSegment_iff_endpoints_or_openEdgeSegment ν u v p).mp hp_mem with
        rfl | rfl | hioo
      · exact (hcorner ⟨u, rfl⟩).elim
      · exact (hcorner ⟨v, rfl⟩).elim
      · exact hioo
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    induction e₃ using Sym2.ind with | _ u₃ v₃ =>
    have hadj₁ : (cycleGraph N).Adj u₁ v₁ := he₁.1
    have hadj₂ : (cycleGraph N).Adj u₂ v₂ := he₂.1.1
    have hadj₃ : (cycleGraph N).Adj u₃ v₃ := he₃.1.1
    have hempty := (isSimpleDrawing_iff.mp hS).2.2 hadj₁ hadj₂ hadj₃ hne12 hne13 hne23
    have hmem3 : p ∈ (straightLineArc ν hadj₁ '' Ioo (0 : I) 1) ∩
        (straightLineArc ν hadj₂ '' Ioo (0 : I) 1) ∩
        (straightLineArc ν hadj₃ '' Ioo (0 : I) 1) :=
      ⟨⟨hopen he₁ u₁ v₁ rfl hadj₁, hopen he₂.1 u₂ v₂ rfl hadj₂⟩,
        hopen he₃.1 u₃ v₃ rfl hadj₃⟩
    rw [hempty] at hmem3
    exact hmem3

/-- A straight-line cycle drawing is simple (`SimpleGraph.IsSimpleDrawing`) if and only if every
planarization vertex lies on exactly `2` cycle edge segments. -/
theorem IsStraightLineCycleDrawing.isSimpleDrawing_iff_forall_ncard_incident_edges_eq_two {N : ℕ}
    {ν : Fin N → ℂ} (hD : IsStraightLineCycleDrawing N ν) :
    (cycleGraph N).IsSimpleDrawing ν (straightLineArc ν) ↔
      ∀ p ∈ subdivisionVertices N ν,
        {e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard = 2 := by
  refine ⟨fun hS p hp ↦ hD.ncard_incident_edges_eq_two hS hp, fun hall ↦ ?_⟩
  rw [isSimpleDrawing_iff]
  refine ⟨hD.isGoodDrawing, ?_, ?_⟩
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    have hsub : (straightLineArc ν h₁ '' Ioo (0 : I) 1) ∩
        (straightLineArc ν h₂ '' Ioo (0 : I) 1) ⊆
        edgeSegment ν s(u₁, v₁) ∩ edgeSegment ν s(u₂, v₂) := by
      rw [straightLineArc_image_Ioo, straightLineArc_image_Ioo, edgeSegment_mk, edgeSegment_mk]
      exact Set.inter_subset_inter (openSegment_subset_segment ℝ _ _)
        (openSegment_subset_segment ℝ _ _)
    exact (hD.subsingleton_inter_edgeSegment h₁ h₂ hne).finite.subset hsub
  · intro u₁ v₁ u₂ v₂ u₃ v₃ h₁ h₂ h₃ h12 h13 h23
    rw [Set.eq_empty_iff_forall_notMem]
    rintro p ⟨⟨hp₁, hp₂⟩, hp₃⟩
    have hm₁ : p ∈ edgeSegment ν s(u₁, v₁) := by
      rw [edgeSegment_mk]
      exact openSegment_subset_segment ℝ _ _ (by rwa [← straightLineArc_image_Ioo])
    have hm₂ : p ∈ edgeSegment ν s(u₂, v₂) := by
      rw [edgeSegment_mk]
      exact openSegment_subset_segment ℝ _ _ (by rwa [← straightLineArc_image_Ioo])
    have hm₃ : p ∈ edgeSegment ν s(u₃, v₃) := by
      rw [edgeSegment_mk]
      exact openSegment_subset_segment ℝ _ _ (by rwa [← straightLineArc_image_Ioo])
    have hpV : p ∈ subdivisionVertices N ν :=
      hD.mem_subdivisionVertices_of_inter h₁ h₂ h12 ⟨hm₁, hm₂⟩
    let T : Set (Sym2 (Fin N)) := {s(u₁, v₁), s(u₂, v₂), s(u₃, v₃)}
    have hT_sub : T ⊆ {e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e} := by
      rintro e (rfl | rfl | rfl)
      · exact ⟨h₁, hm₁⟩
      · exact ⟨h₂, hm₂⟩
      · exact ⟨h₃, hm₃⟩
    have hT_card : T.ncard = 3 := by
      dsimp only [T]
      rw [Set.ncard_insert_of_notMem (by simp [h12, h13]), Set.ncard_pair h23]
    have hle := Set.ncard_le_ncard hT_sub (Set.toFinite _)
    rw [hT_card, hall p hpV] at hle
    omega

/-- Any straight-line cycle drawing with a triple (or higher-multiplicity) interior crossing
satisfies the strict inequality `enclosedRegionCount + N < |intersectingEdgePairs| + 1`
(`main.tex:58, 122`). -/
theorem IsStraightLineCycleDrawing.enclosedRegionCount_add_lt_intersectingEdgePairs_of_not_isSimple
    {N : ℕ} {ν : Fin N → ℂ} (hD : IsStraightLineCycleDrawing N ν)
    (hnot : ¬ (cycleGraph N).IsSimpleDrawing ν (straightLineArc ν)) :
    enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) + N <
      (intersectingEdgePairs N ν).ncard + 1 := by
  rw [hD.isSimpleDrawing_iff_forall_ncard_incident_edges_eq_two] at hnot
  push Not at hnot
  obtain ⟨p₀, hp₀, hne2⟩ := hnot
  rw [hD.enclosedRegionCount_add_eq_sum, ncard_intersectingEdgePairs_eq_sum_pairsAtPoint hD]
  refine Nat.add_lt_add_right (Finset.sum_lt_sum (fun p hp ↦ ?_) ⟨p₀,
    (Set.Finite.mem_toFinset _).mpr hp₀, ?_⟩) 1
  · have hμ := hD.two_le_ncard_incident_edges ((Set.Finite.mem_toFinset _).mp hp)
    have hmul := two_mul_ncard_pairsAtPoint N ν p
    have h2le : 2 * ({e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard - 1) ≤
        {e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard *
          ({e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard - 1) :=
      Nat.mul_le_mul_right _ hμ
    rw [← hmul] at h2le
    omega
  · have hμ := hD.two_le_ncard_incident_edges hp₀
    have h3 : 3 ≤ {e ∈ (cycleGraph N).edgeSet | p₀ ∈ edgeSegment ν e}.ncard := by omega
    have hmul := two_mul_ncard_pairsAtPoint N ν p₀
    have h2lt : 2 * ({e ∈ (cycleGraph N).edgeSet | p₀ ∈ edgeSegment ν e}.ncard - 1) <
        {e ∈ (cycleGraph N).edgeSet | p₀ ∈ edgeSegment ν e}.ncard *
          ({e ∈ (cycleGraph N).edgeSet | p₀ ∈ edgeSegment ν e}.ncard - 1) :=
      Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    rw [← hmul] at h2lt
    omega

/-- In a simple straight-line cycle drawing, twice the number of planarization vertices equals the
sum of planarization vertex counts across all cycle edges. -/
theorem IsStraightLineCycleDrawing.two_mul_ncard_subdivisionVertices_of_isSimple {N : ℕ}
    {ν : Fin N → ℂ} (hD : IsStraightLineCycleDrawing N ν)
    (hS : (cycleGraph N).IsSimpleDrawing ν (straightLineArc ν)) :
    2 * (subdivisionVertices N ν).ncard =
      ∑ e ∈ (cycleGraph N).edgeFinset, (edgeVertices N ν e).ncard := by
  rw [sum_ncard_edgeVertices_eq]
  have hcongr : ∑ p ∈ (finite_subdivisionVertices N ν).toFinset,
      {e ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e}.ncard =
      ∑ _p ∈ (finite_subdivisionVertices N ν).toFinset, 2 :=
    Finset.sum_congr rfl fun p hp ↦
      hD.ncard_incident_edges_eq_two hS ((Set.Finite.mem_toFinset _).mp hp)
  rw [hcongr, Finset.sum_const, smul_eq_mul, mul_comm,
    ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- In a simple straight-line cycle drawing, planarization vertices are in one-to-one
correspondence with intersecting pairs of distinct cycle edges. -/
theorem IsStraightLineCycleDrawing.ncard_subdivisionVertices_eq_intersectingEdgePairs {N : ℕ}
    {ν : Fin N → ℂ} (hD : IsStraightLineCycleDrawing N ν)
    (hS : (cycleGraph N).IsSimpleDrawing ν (straightLineArc ν)) :
    (subdivisionVertices N ν).ncard = (intersectingEdgePairs N ν).ncard := by
  rw [ncard_intersectingEdgePairs_eq_sum_pairsAtPoint hD]
  have hcongr : ∑ p ∈ (finite_subdivisionVertices N ν).toFinset, (pairsAtPoint N ν p).ncard =
      ∑ _p ∈ (finite_subdivisionVertices N ν).toFinset, 1 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have h2 := two_mul_ncard_pairsAtPoint N ν p
    rw [hD.ncard_incident_edges_eq_two hS ((Set.Finite.mem_toFinset _).mp hp)] at h2
    omega
  rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one,
    ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

/-- In a simple straight-line cycle drawing, `(subdivisionGraph N ν).edgeSet.ncard + N` equals
`2 * (subdivisionVertices N ν).ncard`. -/
theorem IsStraightLineCycleDrawing.ncard_subdivisionGraph_edgeSet_of_isSimple {N : ℕ}
    {ν : Fin N → ℂ} (hD : IsStraightLineCycleDrawing N ν)
    (hS : (cycleGraph N).IsSimpleDrawing ν (straightLineArc ν)) :
    (subdivisionGraph N ν).edgeSet.ncard + N = 2 * (subdivisionVertices N ν).ncard := by
  rw [hD.ncard_subdivisionGraph_edgeSet_add, hD.two_mul_ncard_subdivisionVertices_of_isSimple hS]

/-- In a simple straight-line cycle drawing, `enclosedRegionCount + N` equals
`(intersectingEdgePairs N ν).ncard + 1`. -/
theorem IsStraightLineCycleDrawing.enclosedRegionCount_of_isSimple {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν)
    (hS : (cycleGraph N).IsSimpleDrawing ν (straightLineArc ν)) :
    enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) + N =
      (intersectingEdgePairs N ν).ncard + 1 := by
  have heuler := hD.euler_formula
  have hE := hD.ncard_subdivisionGraph_edgeSet_of_isSimple hS
  have hV := hD.ncard_subdivisionVertices_eq_intersectingEdgePairs hS
  omega

/-- Along any cycle edge `e` in a simple straight-line cycle drawing, `(edgeVertices N ν e).ncard`
equals the number of other cycle edges intersecting `e`. -/
theorem IsStraightLineCycleDrawing.ncard_edgeVertices_of_isSimple {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν)
    (hS : (cycleGraph N).IsSimpleDrawing ν (straightLineArc ν))
    {e : Sym2 (Fin N)} (he : e ∈ (cycleGraph N).edgeSet) :
    (edgeVertices N ν e).ncard =
      {e' ∈ (cycleGraph N).edgeSet |
        e' ≠ e ∧ (edgeSegment ν e ∩ edgeSegment ν e').Nonempty}.ncard := by
  rw [← sum_incident_other_eq_ncard_inter hD he,
    Set.ncard_eq_toFinset_card _ (finite_edgeVertices N ν e)]
  have hcongr : ∑ p ∈ (finite_edgeVertices N ν e).toFinset,
      ({e' ∈ (cycleGraph N).edgeSet | p ∈ edgeSegment ν e'}.ncard - 1) =
      ∑ _p ∈ (finite_edgeVertices N ν e).toFinset, 1 := by
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [hD.ncard_incident_edges_eq_two hS
      (mem_edgeVertices_iff.mp ((Set.Finite.mem_toFinset _).mp hp)).1]
  rw [hcongr, Finset.sum_const, smul_eq_mul, mul_one]

/-- A splitter in a simple straight-line cycle drawing contains exactly `N - 1` planarization
vertices. -/
theorem IsSplitter.ncard_edgeVertices_of_isSimple {N : ℕ} {ν : Fin N → ℂ} {e : Sym2 (Fin N)}
    (hs : IsSplitter ν e) (hD : IsStraightLineCycleDrawing N ν)
    (hS : (cycleGraph N).IsSimpleDrawing ν (straightLineArc ν)) :
    (edgeVertices N ν e).ncard = N - 1 := by
  rw [hD.ncard_edgeVertices_of_isSimple hS hs.mem_edgeSet, hs.ncard_edgeSet_inter_eq hD.three_le]

/-- A splitter in a simple straight-line cycle drawing contains exactly `N - 2` planarization
subedges. -/
theorem IsSplitter.ncard_edgeSubedges_of_isSimple {N : ℕ} {ν : Fin N → ℂ} {e : Sym2 (Fin N)}
    (hs : IsSplitter ν e) (hD : IsStraightLineCycleDrawing N ν)
    (hS : (cycleGraph N).IsSimpleDrawing ν (straightLineArc ν)) :
    (edgeSubedges N ν e).ncard = N - 2 := by
  have h1 := hD.ncard_edgeSubedges_add_one hs.mem_edgeSet
  have h2 := hs.ncard_edgeVertices_of_isSimple hD hS
  have h3 := hD.three_le
  omega

/-- A one-off splitter in a simple straight-line cycle drawing contains exactly `N - 2`
planarization vertices. -/
theorem IsOneOffSplitter.ncard_edgeVertices_of_isSimple {N : ℕ} {ν : Fin N → ℂ}
    {e : Sym2 (Fin N)} (ho : IsOneOffSplitter ν e) (hD : IsStraightLineCycleDrawing N ν)
    (hS : (cycleGraph N).IsSimpleDrawing ν (straightLineArc ν)) :
    (edgeVertices N ν e).ncard = N - 2 := by
  rw [hD.ncard_edgeVertices_of_isSimple hS ho.mem_edgeSet, ho.ncard_edgeSet_inter_eq]

/-- A one-off splitter in a simple straight-line cycle drawing contains exactly `N - 3`
planarization subedges. -/
theorem IsOneOffSplitter.ncard_edgeSubedges_of_isSimple {N : ℕ} {ν : Fin N → ℂ}
    {e : Sym2 (Fin N)} (ho : IsOneOffSplitter ν e) (hD : IsStraightLineCycleDrawing N ν)
    (hS : (cycleGraph N).IsSimpleDrawing ν (straightLineArc ν)) :
    (edgeSubedges N ν e).ncard = N - 3 := by
  have h1 := hD.ncard_edgeSubedges_add_one ho.mem_edgeSet
  have h2 := ho.ncard_edgeVertices_of_isSimple hD hS
  have h4 := ho.four_le
  omega

end SimpleCycleDrawings

end Papers.arxiv_2208_02324

end
