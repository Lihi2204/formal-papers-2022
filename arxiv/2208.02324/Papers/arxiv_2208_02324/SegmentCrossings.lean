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

public import Papers.arxiv_2208_02324.Defs

/-!
# Edge-Segment Intersections, Cycle Counts, and Splitter Bounds

Proves pairwise intersection uniqueness
(`IsStraightLineCycleDrawing.subsingleton_inter_edgeSegment`),
cycle edge-count and unit-circle drawing existence lemmas, basic `maxCycleRegions` bounds, and
splitter / one-off splitter intersection-count bounds for `arXiv:2208.02324`.

## Main declarations

- Pairwise segment intersection and cycle drawing properties:
  `IsStraightLineCycleDrawing.subsingleton_inter_edgeSegment`, `ncard_edgeSet_cycleGraph`,
  `isStraightLineCycleDrawing_of_norm_eq_one`, `IsStraightLineCycleDrawing.exists`.
- Region-set and splitter counting lemmas:
  `nonempty_enclosedRegionCount_set`, `maxCycleRegions_le_of_forall`,
  `IsStraightLineCycleDrawing.le_maxCycleRegions`, `IsOneOffSplitter.four_le`,
  `IsSplitter.ncard_edgeSet_inter_eq`, `IsOneOffSplitter.ncard_edgeSet_inter_eq`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.02324`):
- Line 77: `IsStraightLineCycleDrawing.subsingleton_inter_edgeSegment`.
- Lines 81–82: `IsOneOffSplitter.four_le`, `IsSplitter.ncard_edgeSet_inter_eq`,
  `IsOneOffSplitter.ncard_edgeSet_inter_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02324

open SimpleGraph Complex Function Set
open scoped unitInterval

/-! ### 1. At-Most-One Intersection Per Cycle Edge Pair -/

section SubsingletonInter

private lemma subsingleton_inter_segment_of_no_endpoint_in_open
    {a₁ b₁ a₂ b₂ : ℂ} (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂)
    (ha₁₂ : a₁ ≠ a₂) (ha₁b₂ : a₁ ≠ b₂) (hb₁a₂ : b₁ ≠ a₂) (hb₁₂ : b₁ ≠ b₂)
    (ha₁ : a₁ ∉ openSegment ℝ a₂ b₂) (hb₁ : b₁ ∉ openSegment ℝ a₂ b₂)
    (ha₂ : a₂ ∉ openSegment ℝ a₁ b₁) :
    (openSegment ℝ a₁ b₁ ∩ openSegment ℝ a₂ b₂).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have line_coords : ∀ p, p ∈ segment ℝ a₁ b₁ ∪ segment ℝ a₂ b₂ →
      ∃ r : ℝ, p = x + r • (y - x) := by
    obtain ⟨s₁, hs₁, hxs₁⟩ := (openSegment_eq_image' ℝ a₁ b₁).subset hx.1
    obtain ⟨t₁, ht₁, hyt₁⟩ := (openSegment_eq_image' ℝ a₁ b₁).subset hy.1
    obtain ⟨s₂, hs₂, hxs₂⟩ := (openSegment_eq_image' ℝ a₂ b₂).subset hx.2
    obtain ⟨t₂, ht₂, hyt₂⟩ := (openSegment_eq_image' ℝ a₂ b₂).subset hy.2
    have hst₁ : t₁ - s₁ ≠ 0 := fun h ↦ hxy (by rw [← hxs₁, ← hyt₁, sub_eq_zero.mp h])
    have hst₂ : t₂ - s₂ ≠ 0 := fun h ↦ hxy (by rw [← hxs₂, ← hyt₂, sub_eq_zero.mp h])
    have line₁ : ∀ c : ℝ, a₁ + c • (b₁ - a₁) = x + ((c - s₁) / (t₁ - s₁)) • (y - x) := by
      intro c
      have hdiff : y - x = (t₁ - s₁) • (b₁ - a₁) := by
        rw [← hxs₁, ← hyt₁]; module
      rw [hdiff, smul_smul, div_mul_cancel₀ _ hst₁, ← hxs₁]
      module
    have line₂ : ∀ c : ℝ, a₂ + c • (b₂ - a₂) = x + ((c - s₂) / (t₂ - s₂)) • (y - x) := by
      intro c
      have hdiff : y - x = (t₂ - s₂) • (b₂ - a₂) := by
        rw [← hxs₂, ← hyt₂]; module
      rw [hdiff, smul_smul, div_mul_cancel₀ _ hst₂, ← hxs₂]
      module
    intro p hp
    rcases hp with hp | hp
    · obtain ⟨c, -, rfl⟩ := (segment_eq_image' ℝ a₁ b₁).subset hp
      exact ⟨_, line₁ c⟩
    · obtain ⟨c, -, rfl⟩ := (segment_eq_image' ℝ a₂ b₂).subset hp
      exact ⟨_, line₂ c⟩
  obtain ⟨ra₁, hra₁⟩ := line_coords a₁ (Or.inl (left_mem_segment ℝ a₁ b₁))
  obtain ⟨rb₁, hrb₁⟩ := line_coords b₁ (Or.inl (right_mem_segment ℝ a₁ b₁))
  obtain ⟨ra₂, hra₂⟩ := line_coords a₂ (Or.inr (left_mem_segment ℝ a₂ b₂))
  obtain ⟨rb₂, hrb₂⟩ := line_coords b₂ (Or.inr (right_mem_segment ℝ a₂ b₂))
  let φ : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap x y
  have hφ_inj : Injective φ := AffineMap.lineMap_injective ℝ hxy
  have hφ_apply : ∀ r : ℝ, φ r = x + r • (y - x) := fun r ↦ by
    rw [AffineMap.lineMap_apply_module]
    module
  have hopen₁ : openSegment ℝ a₁ b₁ = φ '' openSegment ℝ ra₁ rb₁ := by
    rw [image_openSegment, hφ_apply, hφ_apply, ← hra₁, ← hrb₁]
  have hopen₂ : openSegment ℝ a₂ b₂ = φ '' openSegment ℝ ra₂ rb₂ := by
    rw [image_openSegment, hφ_apply, hφ_apply, ← hra₂, ← hrb₂]
  have hrab₁ : ra₁ ≠ rb₁ := fun h ↦ hab₁ (by rw [hra₁, hrb₁, h])
  have hrab₂ : ra₂ ≠ rb₂ := fun h ↦ hab₂ (by rw [hra₂, hrb₂, h])
  have hra₁₂ : ra₁ ≠ ra₂ := fun h ↦ ha₁₂ (by rw [hra₁, hra₂, h])
  have hra₁b₂ : ra₁ ≠ rb₂ := fun h ↦ ha₁b₂ (by rw [hra₁, hrb₂, h])
  have hrb₁a₂ : rb₁ ≠ ra₂ := fun h ↦ hb₁a₂ (by rw [hrb₁, hra₂, h])
  have hrb₁₂ : rb₁ ≠ rb₂ := fun h ↦ hb₁₂ (by rw [hrb₁, hrb₂, h])
  have hna₁ : ra₁ ∉ openSegment ℝ ra₂ rb₂ := fun h ↦
    ha₁ (hopen₂ ▸ hra₁ ▸ hφ_apply ra₁ ▸ mem_image_of_mem φ h)
  have hnb₁ : rb₁ ∉ openSegment ℝ ra₂ rb₂ := fun h ↦
    hb₁ (hopen₂ ▸ hrb₁ ▸ hφ_apply rb₁ ▸ mem_image_of_mem φ h)
  have hna₂ : ra₂ ∉ openSegment ℝ ra₁ rb₁ := fun h ↦
    ha₂ (hopen₁ ▸ hra₂ ▸ hφ_apply ra₂ ▸ mem_image_of_mem φ h)
  rw [openSegment_eq_Ioo' hrab₁, mem_Ioo] at hna₂
  rw [openSegment_eq_Ioo' hrab₂, mem_Ioo] at hna₁ hnb₁
  have hx₀ : φ 0 = x := by simp [hφ_apply]
  have hx₁ : (0 : ℝ) ∈ Ioo (min ra₁ rb₁) (max ra₁ rb₁) := by
    rw [← openSegment_eq_Ioo' hrab₁]
    have hx' : φ 0 ∈ φ '' openSegment ℝ ra₁ rb₁ := by rw [hx₀, ← hopen₁]; exact hx.1
    exact (hφ_inj.mem_set_image).mp hx'
  have hx₂ : (0 : ℝ) ∈ Ioo (min ra₂ rb₂) (max ra₂ rb₂) := by
    rw [← openSegment_eq_Ioo' hrab₂]
    have hx' : φ 0 ∈ φ '' openSegment ℝ ra₂ rb₂ := by rw [hx₀, ← hopen₂]; exact hx.2
    exact (hφ_inj.mem_set_image).mp hx'
  have hne_min₁ : ∀ r ∈ ({ra₁, rb₁} : Set ℝ), r ≠ min ra₂ rb₂ ∧ r ≠ max ra₂ rb₂ := by
    rintro r (rfl | rfl)
    · exact ⟨by rcases min_choice ra₂ rb₂ with h | h <;> rw [h] <;> assumption,
        by rcases max_choice ra₂ rb₂ with h | h <;> rw [h] <;> assumption⟩
    · exact ⟨by rcases min_choice ra₂ rb₂ with h | h <;> rw [h] <;> assumption,
        by rcases max_choice ra₂ rb₂ with h | h <;> rw [h] <;> assumption⟩
  have hsplit : ∀ r ∈ ({ra₁, rb₁} : Set ℝ), r ∉ Ioo (min ra₂ rb₂) (max ra₂ rb₂) →
      r < min ra₂ rb₂ ∨ max ra₂ rb₂ < r := by
    intro r hr hnot
    obtain ⟨h1, h2⟩ := hne_min₁ r hr
    rcases le_or_gt r (min ra₂ rb₂) with hle | hgt
    · exact Or.inl (lt_of_le_of_ne hle h1)
    · exact Or.inr (lt_of_le_of_ne (not_lt.mp fun hlt ↦ hnot ⟨hgt, hlt⟩) h2.symm)
  have ha₁_lt_gt := hsplit ra₁ (Or.inl rfl) hna₁
  have hb₁_lt_gt := hsplit rb₁ (Or.inr rfl) hnb₁
  have hL₁_lt_L₂ : min ra₁ rb₁ < min ra₂ rb₂ := by
    rcases ha₁_lt_gt with h1 | h1 <;> rcases hb₁_lt_gt with h2 | h2
    · exact min_lt_of_left_lt h1
    · exact min_lt_of_left_lt h1
    · exact min_lt_of_right_lt h2
    · exfalso
      have hL := lt_min h1 h2
      linarith [hx₁.1, hx₂.2]
  have hR₂_lt_R₁ : max ra₂ rb₂ < max ra₁ rb₁ := by
    rcases ha₁_lt_gt with h1 | h1 <;> rcases hb₁_lt_gt with h2 | h2
    · exfalso
      have hR := max_lt h1 h2
      linarith [hx₁.2, hx₂.1]
    · exact lt_max_of_lt_right h2
    · exact lt_max_of_lt_left h1
    · exact lt_max_of_lt_left h1
  exact hna₂ ⟨lt_of_lt_of_le hL₁_lt_L₂ (min_le_left _ _),
    lt_of_le_of_lt (le_max_left _ _) hR₂_lt_R₁⟩

/-- **At most one intersection per pair of cycle edges**: any two distinct edges of `cycleGraph N`
in a straight-line cycle drawing intersect in at most one point. -/
theorem IsStraightLineCycleDrawing.subsingleton_inter_edgeSegment {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν) {e₁ e₂ : Sym2 (Fin N)}
    (he₁ : e₁ ∈ (cycleGraph N).edgeSet) (he₂ : e₂ ∈ (cycleGraph N).edgeSet) (hne : e₁ ≠ e₂) :
    (edgeSegment ν e₁ ∩ edgeSegment ν e₂).Subsingleton := by
  by_cases hinc : ∃ w : Fin N, w ∈ e₁ ∧ w ∈ e₂
  · obtain ⟨w, hw₁, hw₂⟩ := hinc
    rw [hD.inter_edgeSegment_eq_of_mem he₁ he₂ hne hw₁ hw₂]
    exact Set.subsingleton_singleton
  · have hinc' : ∀ w : Fin N, ¬ (w ∈ e₁ ∧ w ∈ e₂) := fun w h ↦ hinc ⟨w, h⟩
    have hsub : edgeSegment ν e₁ ∩ edgeSegment ν e₂ ⊆
        openEdgeSegment ν e₁ ∩ openEdgeSegment ν e₂ :=
      hD.inter_edgeSegment_subset_open he₁ he₂ hinc'
    induction e₁ using Sym2.ind with | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with | _ u₂ v₂ =>
    have hu₁₂ : u₁ ≠ u₂ := fun h ↦ hinc' u₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
    have hu₁v₂ : u₁ ≠ v₂ := fun h ↦ hinc' u₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_right _ _⟩
    have hv₁u₂ : v₁ ≠ u₂ := fun h ↦ hinc' v₁ ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩
    have hv₁₂ : v₁ ≠ v₂ := fun h ↦ hinc' v₁ ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩
    have hopen : (openEdgeSegment ν s(u₁, v₁) ∩ openEdgeSegment ν s(u₂, v₂)).Subsingleton := by
      rw [openEdgeSegment_mk, openEdgeSegment_mk]
      exact subsingleton_inter_segment_of_no_endpoint_in_open
        (hD.injective_vertex.ne he₁.ne) (hD.injective_vertex.ne he₂.ne)
        (hD.injective_vertex.ne hu₁₂) (hD.injective_vertex.ne hu₁v₂)
        (hD.injective_vertex.ne hv₁u₂) (hD.injective_vertex.ne hv₁₂)
        (hD.vertex_notMem_openSegment he₂ u₁) (hD.vertex_notMem_openSegment he₂ v₁)
        (hD.vertex_notMem_openSegment he₁ u₂)
    exact hopen.anti hsub

end SubsingletonInter

/-! ### 2. Cycle Edge Count, Unit-Circle Drawings, and Bounds on `maxCycleRegions` -/

section CycleDrawingCounts

/-- An `N`-cycle graph (`3 ≤ N`) has exactly `N` edges. -/
theorem ncard_edgeSet_cycleGraph {N : ℕ} (hN : 3 ≤ N) : (cycleGraph N).edgeSet.ncard = N := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
  have hsum := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∀ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 := fun _ ↦
    cycleGraph_degree_three_le
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_comm _ 2] at hsum
  have hcard : (cycleGraph (m + 3)).edgeFinset.card = m + 3 := by omega
  rw [← (cycleGraph (m + 3)).coe_edgeFinset, Set.ncard_coe_finset, hcard]

/-- Any injective placement of `Fin N` (`3 ≤ N`) on the unit circle `S¹ ⊆ ℂ` gives a
straight-line cycle drawing. -/
theorem isStraightLineCycleDrawing_of_norm_eq_one {N : ℕ} (hN : 3 ≤ N) {ν : Fin N → ℂ}
    (hν : Injective ν) (hnorm : ∀ v, ‖ν v‖ = 1) :
    IsStraightLineCycleDrawing N ν := by
  refine isStraightLineCycleDrawing_iff.mpr ⟨hN, ?_⟩
  have heq : straightLineArc (G := cycleGraph N) ν =
      fun u v _ ↦ _root_.Path.segment (ν u) (ν v) :=
    straightLineArc_def _ ν
  rw [heq]
  exact (cycleGraph N).isGoodDrawing_segment_of_norm_eq_one hν hnorm

/-- Every `N`-cycle graph (`3 ≤ N`) admits a straight-line cycle drawing in `ℂ`. -/
theorem IsStraightLineCycleDrawing.exists {N : ℕ} (hN : 3 ≤ N) :
    ∃ ν : Fin N → ℂ, IsStraightLineCycleDrawing N ν := by
  let ν : Fin N → ℂ := fun i ↦ unitCirclePoint (i : ℕ)
  refine ⟨ν, isStraightLineCycleDrawing_of_norm_eq_one hN ?_ (fun _ ↦ norm_unitCirclePoint _)⟩
  intro i j hij
  exact Fin.ext (Nat.cast_injective (unitCirclePoint_injective hij))

/-- For `3 ≤ N`, the set of enclosed region counts of straight-line `N`-cycle drawings is
nonempty. -/
theorem nonempty_enclosedRegionCount_set {N : ℕ} (hN : 3 ≤ N) :
    {F : ℕ | ∃ ν : Fin N → ℂ, IsStraightLineCycleDrawing N ν ∧
      enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) = F}.Nonempty := by
  obtain ⟨ν, hν⟩ := IsStraightLineCycleDrawing.exists hN
  exact ⟨_, ν, hν, rfl⟩

/-- Any uniform upper bound on `enclosedRegionCount` over straight-line drawings of `cycleGraph N`
(`3 ≤ N`) bounds `maxCycleRegions N`. -/
theorem maxCycleRegions_le_of_forall {N M : ℕ} (hN : 3 ≤ N)
    (hM : ∀ ν : Fin N → ℂ, IsStraightLineCycleDrawing N ν →
      enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) ≤ M) :
    maxCycleRegions N ≤ M := by
  rw [maxCycleRegions_def]
  refine csSup_le (nonempty_enclosedRegionCount_set hN) ?_
  rintro _ ⟨ν, hD, rfl⟩
  exact hM ν hD

/-- Provided the set of achievable region counts is bounded above, every straight-line cycle drawing
encloses at most `maxCycleRegions N` regions. -/
theorem IsStraightLineCycleDrawing.le_maxCycleRegions {N : ℕ} {ν : Fin N → ℂ}
    (hD : IsStraightLineCycleDrawing N ν)
    (hbdd : BddAbove {F : ℕ | ∃ ν' : Fin N → ℂ, IsStraightLineCycleDrawing N ν' ∧
      enclosedRegionCount (cycleGraph N) ν' (straightLineArc ν') = F}) :
    enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) ≤ maxCycleRegions N := by
  rw [maxCycleRegions_def]
  exact le_csSup hbdd ⟨ν, hD, rfl⟩

end CycleDrawingCounts

/-! ### 3. Splitter and One-Off Splitter Intersection Counts -/

section SplitterCounts

/-- A one-off splitter can only exist in a cycle graph on at least `4` vertices. -/
theorem IsOneOffSplitter.four_le {N : ℕ} {ν : Fin N → ℂ} {e : Sym2 (Fin N)}
    (ho : IsOneOffSplitter ν e) : 4 ≤ N := by
  by_contra hlt
  have hlt4 : N < 4 := Nat.lt_of_not_le hlt
  obtain ⟨he, e', ⟨he', hne, hdisj⟩, -⟩ := isOneOffSplitter_iff.mp ho
  have h_le2 : N ≤ 2 → False := by
    intro hle2
    match N, hle2 with
    | 0, _ =>
      induction e using Sym2.ind with | _ a _ =>
      exact a.elim0
    | 1, _ =>
      induction e using Sym2.ind with | _ a b =>
      have hadj : (cycleGraph 1).Adj a b := he
      exact cycleGraph_one_adj hadj
    | 2, _ =>
      have hu : ∀ a b : Fin 2, (cycleGraph 2).Adj a b → s(a, b) = s(0, 1) := by decide
      induction e using Sym2.ind with | _ a b =>
      induction e' using Sym2.ind with | _ c d =>
      exact hne ((hu c d he').trans (hu a b he).symm)
  rcases Nat.lt_or_ge N 3 with hle2 | hge3
  · exact h_le2 (Nat.lt_succ_iff.mp hle2)
  · have hN3 : N = 3 := by omega
    subst hN3
    induction e using Sym2.ind with | _ a b =>
    induction e' using Sym2.ind with | _ c d =>
    have hab_adj : (cycleGraph 3).Adj a b := he
    have hcd_adj : (cycleGraph 3).Adj c d := he'
    have hshare : ∃ w : Fin 3, w ∈ s(a, b) ∧ w ∈ s(c, d) := by
      by_contra hno
      have hno' : ∀ w : Fin 3, ¬ (w ∈ s(a, b) ∧ w ∈ s(c, d)) := fun w h ↦ hno ⟨w, h⟩
      have hab : a ≠ b := hab_adj.ne
      have hcd : c ≠ d := hcd_adj.ne
      have hac : a ≠ c := fun h ↦ hno' a ⟨Sym2.mem_mk_left a b, h ▸ Sym2.mem_mk_left c d⟩
      have had : a ≠ d := fun h ↦ hno' a ⟨Sym2.mem_mk_left a b, h ▸ Sym2.mem_mk_right c d⟩
      have hbc : b ≠ c := fun h ↦ hno' b ⟨Sym2.mem_mk_right a b, h ▸ Sym2.mem_mk_left c d⟩
      have hbd : b ≠ d := fun h ↦ hno' b ⟨Sym2.mem_mk_right a b, h ▸ Sym2.mem_mk_right c d⟩
      have hcard : ({a, b, c, d} : Finset (Fin 3)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hcd]
        · simp [hbc, hbd]
        · simp [hab, hac, had]
      have hle3 : ({a, b, c, d} : Finset (Fin 3)).card ≤ 3 :=
        (Finset.card_le_univ _).trans_eq (Fintype.card_fin 3)
      omega
    obtain ⟨w, hw₁, hw₂⟩ := hshare
    exact Set.disjoint_left.mp hdisj (mem_edgeSegment_of_mem hw₁) (mem_edgeSegment_of_mem hw₂)

/-- A splitter intersects exactly `N - 1` other cycle edges (`3 ≤ N`). -/
theorem IsSplitter.ncard_edgeSet_inter_eq {N : ℕ} {ν : Fin N → ℂ} {e : Sym2 (Fin N)}
    (hs : IsSplitter ν e) (hN : 3 ≤ N) :
    {e' ∈ (cycleGraph N).edgeSet | e' ≠ e ∧ (edgeSegment ν e ∩ edgeSegment ν e').Nonempty}.ncard =
      N - 1 := by
  have hset : {e' ∈ (cycleGraph N).edgeSet |
      e' ≠ e ∧ (edgeSegment ν e ∩ edgeSegment ν e').Nonempty} = (cycleGraph N).edgeSet \ {e} := by
    ext e'
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨he', hne, _⟩ ↦ ⟨he', hne⟩,
      fun ⟨he', hne⟩ ↦ ⟨he', hne, hs.inter_nonempty he' hne⟩⟩
  have hadd := Set.ncard_sdiff_singleton_add_one hs.mem_edgeSet
    (Set.toFinite (cycleGraph N).edgeSet)
  rw [ncard_edgeSet_cycleGraph hN] at hadd
  rw [hset]
  omega

/-- A one-off splitter intersects exactly `N - 2` other cycle edges. -/
theorem IsOneOffSplitter.ncard_edgeSet_inter_eq {N : ℕ} {ν : Fin N → ℂ} {e : Sym2 (Fin N)}
    (ho : IsOneOffSplitter ν e) :
    {e' ∈ (cycleGraph N).edgeSet | e' ≠ e ∧ (edgeSegment ν e ∩ edgeSegment ν e').Nonempty}.ncard =
      N - 2 := by
  have hN4 : 4 ≤ N := ho.four_le
  have hN3 : 3 ≤ N := by omega
  obtain ⟨he, e₀, ⟨he₀, hne₀, hdisj₀⟩, huniq⟩ := isOneOffSplitter_iff.mp ho
  have hset : {e' ∈ (cycleGraph N).edgeSet |
      e' ≠ e ∧ (edgeSegment ν e ∩ edgeSegment ν e').Nonempty} =
      ((cycleGraph N).edgeSet \ {e}) \ {e₀} := by
    ext e'
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨he', hne, hinter⟩
      refine ⟨⟨he', hne⟩, ?_⟩
      rintro rfl
      exact Set.not_disjoint_iff_nonempty_inter.mpr hinter hdisj₀
    · rintro ⟨⟨he', hne⟩, hne'₀⟩
      refine ⟨he', hne, ?_⟩
      rw [← Set.not_disjoint_iff_nonempty_inter]
      intro hdisj'
      exact hne'₀ (huniq e' ⟨he', hne, hdisj'⟩)
  have hfin : (cycleGraph N).edgeSet.Finite := Set.toFinite _
  have h1 := Set.ncard_sdiff_singleton_add_one he hfin
  rw [ncard_edgeSet_cycleGraph hN3] at h1
  have he₀_mem : e₀ ∈ (cycleGraph N).edgeSet \ {e} := ⟨he₀, hne₀⟩
  have h2 := Set.ncard_sdiff_singleton_add_one he₀_mem hfin.sdiff
  rw [hset]
  omega

end SplitterCounts

end Papers.arxiv_2208_02324

end
