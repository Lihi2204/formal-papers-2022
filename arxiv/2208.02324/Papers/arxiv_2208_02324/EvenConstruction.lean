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

public import Papers.arxiv_2208_02324.EvenPerm
public import Papers.arxiv_2208_02324.EvenSplitters

/-!
# Optimal Even-Cycle Drawing, Splitter Counts, and Even Optimality

Constructs the optimal even-`N` (`N = 2 * k`, `2 ≤ k`) straight-line cycle drawing
`evenOptPlacement` from Adam Dunajski, "Maximising the number of regions when embedding a N-cycle
graph" (`arXiv:2208.02324`), placing corners along `SimpleGraph.unitCirclePoint` at strictly
increasing general-position parameters permuted by `evenOptPerm`. Proves that `evenOptPlacement`
defines a simple straight-line cycle drawing with exactly `2` splitters and `2 * k - 2` one-off
splitters, establishes the exact planarization vertex, subedge, and enclosed-region counts, and
combines this lower bound with `maxCycleRegions_le_of_even` to prove `maxCycleRegions_even` in both
`ℕ` and `ℝ`.

## Main declarations

- General-position unit-circle drawing:
  `evenOptParams`, `strictMono_evenOptParams`, `noTriple_evenOptParams`,
  `evenOptPlacement`, `evenOptPlacement_def`, `evenOptPlacement_apply`,
  `isStraightLineCycleDrawing_evenOptPlacement`, `isSimpleDrawing_evenOptPlacement`.
- Exact splitter and one-off splitter classification and counts:
  `isSplitter_first_evenOptPlacement`, `isSplitter_second_evenOptPlacement`,
  `isOneOffSplitter_of_ne_evenOptPlacement`, `ncard_splitters_evenOptPlacement`,
  `ncard_oneOffSplitters_evenOptPlacement`.
- Exact planarization counts and even-cycle optimality:
  `ncard_subdivisionVertices_evenOptPlacement`,
  `ncard_subdivisionGraph_edgeSet_evenOptPlacement`,
  `enclosedRegionCount_evenOptPlacement`, `enclosedRegionCount_evenOptPlacement_real`,
  `exists_even_optimal_drawing`, `maxCycleRegions_even`, `maxCycleRegions_even_real`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.02324`):
- Subsection "$N$ is even." (lines 120–149) and Theorem  (line 65):
  `evenOptPlacement`, `isSimpleDrawing_evenOptPlacement`, `ncard_splitters_evenOptPlacement`,
  `ncard_oneOffSplitters_evenOptPlacement`, `ncard_subdivisionVertices_evenOptPlacement`,
  `ncard_subdivisionGraph_edgeSet_evenOptPlacement`, `enclosedRegionCount_evenOptPlacement`,
  `maxCycleRegions_even`, and `maxCycleRegions_even_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_02324

open SimpleGraph Complex Function Set
open scoped unitInterval

/-! ### 1. General-Position Placement on `unitCirclePoint` -/

section EvenOptDrawing

/-- Strictly increasing real parameters on `SimpleGraph.unitCirclePoint` in general position (no
three distinct chords share an interior point) for `2 * k` vertices. -/
noncomputable def evenOptParams (k : ℕ) : Fin (2 * k) → ℝ :=
  Classical.choose (exists_strictMono_generalPosition_unitCircle (2 * k))

/-- `evenOptParams k` is strictly monotone. -/
theorem strictMono_evenOptParams (k : ℕ) : StrictMono (evenOptParams k) :=
  (Classical.choose_spec (exists_strictMono_generalPosition_unitCircle (2 * k))).1

/-- No three distinct chords of `unitCirclePoint ∘ evenOptParams k` share an interior point. -/
theorem noTriple_evenOptParams (k : ℕ) ⦃u₁ v₁ u₂ v₂ u₃ v₃ : Fin (2 * k)⦄
    (h1 : u₁ ≠ v₁) (h2 : u₂ ≠ v₂) (h3 : u₃ ≠ v₃)
    (h12 : s(u₁, v₁) ≠ s(u₂, v₂)) (h13 : s(u₁, v₁) ≠ s(u₃, v₃))
    (h23 : s(u₂, v₂) ≠ s(u₃, v₃)) :
    (_root_.Path.segment (unitCirclePoint (evenOptParams k u₁))
        (unitCirclePoint (evenOptParams k v₁)) '' Ioo (0 : I) 1) ∩
      (_root_.Path.segment (unitCirclePoint (evenOptParams k u₂))
        (unitCirclePoint (evenOptParams k v₂)) '' Ioo (0 : I) 1) ∩
      (_root_.Path.segment (unitCirclePoint (evenOptParams k u₃))
        (unitCirclePoint (evenOptParams k v₃)) '' Ioo (0 : I) 1) = ∅ :=
  (Classical.choose_spec (exists_strictMono_generalPosition_unitCircle (2 * k))).2
    h1 h2 h3 h12 h13 h23

/-- General-position unit-circle corner placement realizing the optimal even-`N` cycle drawing
for `N = 2 * k` (`2 ≤ k`). -/
noncomputable def evenOptPlacement (k : ℕ) (hk : 2 ≤ k) : Fin (2 * k) → ℂ :=
  fun i ↦ unitCirclePoint (evenOptParams k (evenOptPerm k hk i))

/-- Definitional expansion of `evenOptPlacement`. -/
theorem evenOptPlacement_def (k : ℕ) (hk : 2 ≤ k) :
    evenOptPlacement k hk = fun i ↦ unitCirclePoint (evenOptParams k (evenOptPerm k hk i)) := by
  rfl

/-- Pointwise evaluation of `evenOptPlacement`. -/
@[grind =]
theorem evenOptPlacement_apply (k : ℕ) (hk : 2 ≤ k) (i : Fin (2 * k)) :
    evenOptPlacement k hk i = unitCirclePoint (evenOptParams k (evenOptPerm k hk i)) := by
  rfl

/-- `evenOptPlacement k hk` defines a straight-line cycle drawing of `cycleGraph (2 * k)`. -/
theorem isStraightLineCycleDrawing_evenOptPlacement (k : ℕ) (hk : 2 ≤ k) :
    IsStraightLineCycleDrawing (2 * k) (evenOptPlacement k hk) := by
  refine isStraightLineCycleDrawing_of_norm_eq_one (by omega) ?_ ?_
  · intro i j hij
    exact (evenOptPerm k hk).injective
      ((strictMono_evenOptParams k).injective (unitCirclePoint_injective hij))
  · intro i
    exact norm_unitCirclePoint _

private lemma sym2_map_ne_of_injective {α β : Type*} {f : α → β} (hf : Injective f)
    {a b c d : α} (h : s(a, b) ≠ s(c, d)) : s(f a, f b) ≠ s(f c, f d) := by
  intro heq
  apply h
  rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hf h1, hf h2]
  · rw [hf h1, hf h2, Sym2.eq_swap]

/-- `evenOptPlacement k hk` is a simple (general-position) drawing of `cycleGraph (2 * k)`. -/
theorem isSimpleDrawing_evenOptPlacement (k : ℕ) (hk : 2 ≤ k) :
    (cycleGraph (2 * k)).IsSimpleDrawing (evenOptPlacement k hk)
      (straightLineArc (evenOptPlacement k hk)) := by
  have hD := isStraightLineCycleDrawing_evenOptPlacement k hk
  rw [isSimpleDrawing_iff]
  refine ⟨hD.isGoodDrawing, ?_, ?_⟩
  · intro u₁ v₁ u₂ v₂ h₁ h₂ hne
    have hsub : (straightLineArc (evenOptPlacement k hk) h₁ '' Ioo (0 : I) 1) ∩
        (straightLineArc (evenOptPlacement k hk) h₂ '' Ioo (0 : I) 1) ⊆
        edgeSegment (evenOptPlacement k hk) s(u₁, v₁) ∩
          edgeSegment (evenOptPlacement k hk) s(u₂, v₂) := by
      rw [straightLineArc_image_Ioo, straightLineArc_image_Ioo, ← openEdgeSegment_mk,
        ← openEdgeSegment_mk]
      exact Set.inter_subset_inter
        (openEdgeSegment_subset_edgeSegment _ _) (openEdgeSegment_subset_edgeSegment _ _)
    exact (hD.subsingleton_inter_edgeSegment h₁ h₂ hne).finite.subset hsub
  · intro u₁ v₁ u₂ v₂ u₃ v₃ h₁ h₂ h₃ h12 h13 h23
    have hpi := (evenOptPerm k hk).injective
    simp only [straightLineArc_eq]
    exact noTriple_evenOptParams k
      (hpi.ne h₁.ne) (hpi.ne h₂.ne) (hpi.ne h₃.ne)
      (sym2_map_ne_of_injective hpi h12)
      (sym2_map_ne_of_injective hpi h13)
      (sym2_map_ne_of_injective hpi h23)

end EvenOptDrawing

/-! ### 2. Exact Splitter and One-Off Splitter Classification -/

section EvenOptSplitters

private noncomputable def circleSeg (k : ℕ) (e : Sym2 (Fin (2 * k))) : Set ℂ :=
  edgeSegment (fun i ↦ unitCirclePoint (evenOptParams k i)) e

private lemma edgeSegment_evenOptPlacement_eq (k : ℕ) (hk : 2 ≤ k) (e : Sym2 (Fin (2 * k))) :
    edgeSegment (evenOptPlacement k hk) e = circleSeg k (Sym2.map (evenOptPerm k hk) e) := by
  induction e using Sym2.ind with | _ u v =>
  rw [Sym2.map_mk, circleSeg, edgeSegment_mk, edgeSegment_mk,
    evenOptPlacement_apply, evenOptPlacement_apply]

private lemma sym2_mk_fin_eq' {n : ℕ} {a b c d : Fin n} (h : a.val = c.val ∧ b.val = d.val) :
    s(a, b) = s(c, d) := by
  rw [Fin.ext h.1, Fin.ext h.2]

private lemma inter_circleSeg_of_lt {k : ℕ} {a b c d : Fin (2 * k)}
    (hab : a < b) (hcd : c < d) (hdisj : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) :
    (circleSeg k s(a, b) ∩ circleSeg k s(c, d)).Nonempty ↔
      (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
  simp only [circleSeg, edgeSegment_mk]
  exact inter_segment_unitCirclePoint_iff (strictMono_evenOptParams k)
    hab hcd hdisj.1 hdisj.2.1 hdisj.2.2.1 hdisj.2.2.2

private lemma inter_circleSeg_of_share {k : ℕ} {a b c d : Fin (2 * k)}
    (h : a = c ∨ a = d ∨ b = c ∨ b = d) :
    (circleSeg k s(a, b) ∩ circleSeg k s(c, d)).Nonempty := by
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨_, left_mem_edgeSegment _ a b, left_mem_edgeSegment _ a d⟩
  · exact ⟨_, left_mem_edgeSegment _ a b, right_mem_edgeSegment _ c a⟩
  · exact ⟨_, right_mem_edgeSegment _ a b, left_mem_edgeSegment _ b d⟩
  · exact ⟨_, right_mem_edgeSegment _ a b, right_mem_edgeSegment _ c b⟩

private lemma inter_circleSeg_splitter_first (k : ℕ) (hk : 2 ≤ k) {f : Sym2 (Fin (2 * k))}
    (hf : isEvenOptChord k hk f) (hne : f ≠ s(⟨0, by omega⟩, ⟨k, by omega⟩)) :
    (circleSeg k s(⟨0, by omega⟩, ⟨k, by omega⟩) ∩ circleSeg k f).Nonempty := by
  rcases isEvenOptChord_iff.mp hf with rfl | rfl | ⟨c, d, rfl, hcd, hdiff, hne1, hne2⟩
  · exact (hne rfl).elim
  · rw [inter_circleSeg_of_lt (by rw [Fin.lt_def]; change 0 < k; omega)
      (by rw [Fin.lt_def]; change k - 1 < 2 * k - 1; omega)
      ⟨by intro h; have := congrArg Fin.val h; change 0 = k - 1 at this; omega,
       by intro h; have := congrArg Fin.val h; change 0 = 2 * k - 1 at this; omega,
       by intro h; have := congrArg Fin.val h; change k = k - 1 at this; omega,
       by intro h; have := congrArg Fin.val h; change k = 2 * k - 1 at this; omega⟩]
    exact Or.inl ⟨by rw [Fin.lt_def]; change 0 < k - 1; omega,
      by rw [Fin.lt_def]; change k - 1 < k; omega,
      by rw [Fin.lt_def]; change k < 2 * k - 1; omega⟩
  · by_cases hsh : (⟨0, by omega⟩ : Fin (2 * k)) = c ∨
        (⟨0, by omega⟩ : Fin (2 * k)) = d ∨
        (⟨k, by omega⟩ : Fin (2 * k)) = c ∨
        (⟨k, by omega⟩ : Fin (2 * k)) = d
    · exact inter_circleSeg_of_share hsh
    · push Not at hsh
      have hc0 : c.val ≠ 0 := fun h ↦ hsh.1 (Fin.ext h.symm)
      have hck : c.val ≠ k := fun h ↦ hsh.2.2.1 (Fin.ext h.symm)
      have hdk : d.val ≠ k := fun h ↦ hsh.2.2.2 (Fin.ext h.symm)
      have hcd_val : c.val < d.val := Fin.lt_def.mp hcd
      have hd_lt : d.val < 2 * k := d.isLt
      have hlt_c : c.val < k := by omega
      have hgt_d : k < d.val := by omega
      rw [inter_circleSeg_of_lt (by rw [Fin.lt_def]; change 0 < k; omega) hcd hsh]
      exact Or.inl ⟨by rw [Fin.lt_def]; change 0 < c.val; omega,
        by rw [Fin.lt_def]; exact hlt_c,
        by rw [Fin.lt_def]; exact hgt_d⟩

private lemma inter_circleSeg_splitter_second (k : ℕ) (hk : 2 ≤ k) {f : Sym2 (Fin (2 * k))}
    (hf : isEvenOptChord k hk f) (hne : f ≠ s(⟨k - 1, by omega⟩, ⟨2 * k - 1, by omega⟩)) :
    (circleSeg k s(⟨k - 1, by omega⟩, ⟨2 * k - 1, by omega⟩) ∩ circleSeg k f).Nonempty := by
  rcases isEvenOptChord_iff.mp hf with rfl | rfl | ⟨c, d, rfl, hcd, hdiff, hne1, hne2⟩
  · rw [inter_circleSeg_of_lt (by rw [Fin.lt_def]; change k - 1 < 2 * k - 1; omega)
      (by rw [Fin.lt_def]; change 0 < k; omega)
      ⟨by intro h; have := congrArg Fin.val h; change k - 1 = 0 at this; omega,
       by intro h; have := congrArg Fin.val h; change k - 1 = k at this; omega,
       by intro h; have := congrArg Fin.val h; change 2 * k - 1 = 0 at this; omega,
       by intro h; have := congrArg Fin.val h; change 2 * k - 1 = k at this; omega⟩]
    exact Or.inr ⟨by rw [Fin.lt_def]; change 0 < k - 1; omega,
      by rw [Fin.lt_def]; change k - 1 < k; omega,
      by rw [Fin.lt_def]; change k < 2 * k - 1; omega⟩
  · exact (hne rfl).elim
  · by_cases hsh : (⟨k - 1, by omega⟩ : Fin (2 * k)) = c ∨
        (⟨k - 1, by omega⟩ : Fin (2 * k)) = d ∨
        (⟨2 * k - 1, by omega⟩ : Fin (2 * k)) = c ∨
        (⟨2 * k - 1, by omega⟩ : Fin (2 * k)) = d
    · exact inter_circleSeg_of_share hsh
    · push Not at hsh
      have hc1 : c.val ≠ k - 1 := fun h ↦ hsh.1 (Fin.ext h.symm)
      have hd1 : d.val ≠ k - 1 := fun h ↦ hsh.2.1 (Fin.ext h.symm)
      have hc2 : c.val ≠ 2 * k - 1 := fun h ↦ hsh.2.2.1 (Fin.ext h.symm)
      have hd2 : d.val ≠ 2 * k - 1 := fun h ↦ hsh.2.2.2 (Fin.ext h.symm)
      have hcd_val : c.val < d.val := Fin.lt_def.mp hcd
      have hd_lt : d.val < 2 * k := d.isLt
      have hlt_c : c.val < k - 1 := by omega
      have hgt_d : k - 1 < d.val := by
        rcases hdiff with hd | hd
        · have hc_pos : 0 < c.val := by
            by_contra hc0'
            exact hne1 (sym2_mk_fin_eq' ⟨by change c.val = 0; omega,
              by change d.val = k - 1; omega⟩)
          omega
        · omega
      have hlt_d : d.val < 2 * k - 1 := by omega
      rw [inter_circleSeg_of_lt (by rw [Fin.lt_def]; change k - 1 < 2 * k - 1; omega) hcd hsh]
      exact Or.inr ⟨by rw [Fin.lt_def]; exact hlt_c,
        by rw [Fin.lt_def]; exact hgt_d,
        by rw [Fin.lt_def]; exact hlt_d⟩

private lemma inter_circleSeg_mid_ne (k : ℕ) (hk : 2 ≤ k) {a b : Fin (2 * k)}
    (hab : a < b) (hdiff : b.val - a.val = k - 1 ∨ b.val - a.val = k + 1)
    (hne1 : s(a, b) ≠ s(⟨0, by omega⟩, ⟨k - 1, by omega⟩))
    (hne2 : s(a, b) ≠ s(⟨k, by omega⟩, ⟨2 * k - 1, by omega⟩)) :
    ∃ p : Fin (2 * k) × Fin (2 * k), p.1 < p.2 ∧
      isEvenOptChord k hk s(p.1, p.2) ∧
      s(p.1, p.2) ≠ s(a, b) ∧
      Disjoint (circleSeg k s(a, b)) (circleSeg k s(p.1, p.2)) ∧
      ∀ g, isEvenOptChord k hk g → g ≠ s(a, b) → g ≠ s(p.1, p.2) →
        (circleSeg k s(a, b) ∩ circleSeg k g).Nonempty := by
  have hab_val : a.val < b.val := Fin.lt_def.mp hab
  have ha_lt : a.val < 2 * k := a.isLt
  have hb_lt : b.val < 2 * k := b.isLt
  rcases hdiff with hd | hd
  · have ha_ne0 : a.val ≠ 0 := fun ha0 ↦
      hne1 (sym2_mk_fin_eq' ⟨ha0, by change b.val = k - 1; omega⟩)
    have ha_nek : a.val ≠ k := fun hak ↦
      hne2 (sym2_mk_fin_eq' ⟨hak, by change b.val = 2 * k - 1; omega⟩)
    let p₁ : Fin (2 * k) := ⟨a.val - 1, by omega⟩
    let p₂ : Fin (2 * k) := ⟨b.val + 1, by omega⟩
    refine ⟨(p₁, p₂), by rw [Fin.lt_def]; change a.val - 1 < b.val + 1; omega, ?_, ?_, ?_, ?_⟩
    · refine isEvenOptChord_iff.mpr (Or.inr (Or.inr ⟨p₁, p₂, rfl,
        by rw [Fin.lt_def]; change a.val - 1 < b.val + 1; omega,
        Or.inr (by change (b.val + 1) - (a.val - 1) = k + 1; omega), ?_, ?_⟩))
      · intro h
        rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · have := congrArg Fin.val h2; change b.val + 1 = k - 1 at this; omega
        · have := congrArg Fin.val h1; change a.val - 1 = k - 1 at this; omega
      · intro h
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · have := congrArg Fin.val h1; change a.val - 1 = k at this; omega
        · have := congrArg Fin.val h1; change a.val - 1 = 2 * k - 1 at this; omega
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := congrArg Fin.val h1; change a.val - 1 = a.val at this; omega
      · have := congrArg Fin.val h1; change a.val - 1 = b.val at this; omega
    · rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
        inter_circleSeg_of_lt hab (by rw [Fin.lt_def]; change a.val - 1 < b.val + 1; omega)
          ⟨by intro h; have := congrArg Fin.val h; change a.val = a.val - 1 at this; omega,
           by intro h; have := congrArg Fin.val h; change a.val = b.val + 1 at this; omega,
           by intro h; have := congrArg Fin.val h; change b.val = a.val - 1 at this; omega,
           by intro h; have := congrArg Fin.val h; change b.val = b.val + 1 at this; omega⟩]
      rintro (⟨h1, _, _⟩ | ⟨_, _, h3⟩)
      · rw [Fin.lt_def] at h1; change a.val < a.val - 1 at h1; omega
      · rw [Fin.lt_def] at h3; change b.val + 1 < b.val at h3; omega
    · intro g hg hne_ab hne_p
      rcases isEvenOptChord_iff.mp hg with rfl | rfl | ⟨c, d, rfl, hcd, hcd_diff, hcd1, hcd2⟩
      · rw [inter_comm]
        exact inter_circleSeg_splitter_first k hk
          (isEvenOptChord_iff.mpr (Or.inr (Or.inr ⟨a, b, rfl, hab, Or.inl hd, hne1, hne2⟩)))
          hne_ab.symm
      · rw [inter_comm]
        exact inter_circleSeg_splitter_second k hk
          (isEvenOptChord_iff.mpr (Or.inr (Or.inr ⟨a, b, rfl, hab, Or.inl hd, hne1, hne2⟩)))
          hne_ab.symm
      · by_cases hsh : a = c ∨ a = d ∨ b = c ∨ b = d
        · exact inter_circleSeg_of_share hsh
        · push Not at hsh
          have hac : a.val ≠ c.val := fun h ↦ hsh.1 (Fin.ext h)
          have had : a.val ≠ d.val := fun h ↦ hsh.2.1 (Fin.ext h)
          have hbc : b.val ≠ c.val := fun h ↦ hsh.2.2.1 (Fin.ext h)
          have hbd : b.val ≠ d.val := fun h ↦ hsh.2.2.2 (Fin.ext h)
          have hcd_val : c.val < d.val := Fin.lt_def.mp hcd
          have hd_lt : d.val < 2 * k := d.isLt
          rw [inter_circleSeg_of_lt hab hcd hsh]
          rcases hcd_diff with hcd_d | hcd_d
          · have hc0 : c.val ≠ 0 := fun h0 ↦
              hcd1 (sym2_mk_fin_eq' ⟨h0, by change d.val = k - 1; omega⟩)
            have hck : c.val ≠ k := fun hk' ↦
              hcd2 (sym2_mk_fin_eq' ⟨hk', by change d.val = 2 * k - 1; omega⟩)
            rcases lt_or_gt_of_ne hac with hlt | hgt
            · exact Or.inl ⟨by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega,
                by rw [Fin.lt_def]; omega⟩
            · exact Or.inr ⟨by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega,
                by rw [Fin.lt_def]; omega⟩
          · have hcp : c.val ≠ a.val - 1 := fun hcp ↦
              hne_p (sym2_mk_fin_eq' ⟨hcp.symm, by change b.val + 1 = d.val; omega⟩).symm
            rcases lt_or_gt_of_ne hac with hlt | hgt
            · exact Or.inl ⟨by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega,
                by rw [Fin.lt_def]; omega⟩
            · exact Or.inr ⟨by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega,
                by rw [Fin.lt_def]; omega⟩
  · let p₁ : Fin (2 * k) := ⟨a.val + 1, by omega⟩
    let p₂ : Fin (2 * k) := ⟨b.val - 1, by omega⟩
    refine ⟨(p₁, p₂), by rw [Fin.lt_def]; change a.val + 1 < b.val - 1; omega, ?_, ?_, ?_, ?_⟩
    · refine isEvenOptChord_iff.mpr (Or.inr (Or.inr ⟨p₁, p₂, rfl,
        by rw [Fin.lt_def]; change a.val + 1 < b.val - 1; omega,
        Or.inl (by change (b.val - 1) - (a.val + 1) = k - 1; omega), ?_, ?_⟩))
      · intro h
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · have := congrArg Fin.val h1; change a.val + 1 = 0 at this; omega
        · have := congrArg Fin.val h2; change b.val - 1 = 0 at this; omega
      · intro h
        rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
        · have := congrArg Fin.val h1; change a.val + 1 = k at this; omega
        · have := congrArg Fin.val h1; change a.val + 1 = 2 * k - 1 at this; omega
    · intro h
      rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := congrArg Fin.val h1; change a.val + 1 = a.val at this; omega
      · have := congrArg Fin.val h1; change a.val + 1 = b.val at this; omega
    · rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty,
        inter_circleSeg_of_lt hab (by rw [Fin.lt_def]; change a.val + 1 < b.val - 1; omega)
          ⟨by intro h; have := congrArg Fin.val h; change a.val = a.val + 1 at this; omega,
           by intro h; have := congrArg Fin.val h; change a.val = b.val - 1 at this; omega,
           by intro h; have := congrArg Fin.val h; change b.val = a.val + 1 at this; omega,
           by intro h; have := congrArg Fin.val h; change b.val = b.val - 1 at this; omega⟩]
      rintro (⟨_, _, h3⟩ | ⟨h1, _, _⟩)
      · rw [Fin.lt_def] at h3; change b.val < b.val - 1 at h3; omega
      · rw [Fin.lt_def] at h1; change a.val + 1 < a.val at h1; omega
    · intro g hg hne_ab hne_p
      rcases isEvenOptChord_iff.mp hg with rfl | rfl | ⟨c, d, rfl, hcd, hcd_diff, hcd1, hcd2⟩
      · rw [inter_comm]
        exact inter_circleSeg_splitter_first k hk
          (isEvenOptChord_iff.mpr (Or.inr (Or.inr ⟨a, b, rfl, hab, Or.inr hd, hne1, hne2⟩)))
          hne_ab.symm
      · rw [inter_comm]
        exact inter_circleSeg_splitter_second k hk
          (isEvenOptChord_iff.mpr (Or.inr (Or.inr ⟨a, b, rfl, hab, Or.inr hd, hne1, hne2⟩)))
          hne_ab.symm
      · by_cases hsh : a = c ∨ a = d ∨ b = c ∨ b = d
        · exact inter_circleSeg_of_share hsh
        · push Not at hsh
          have hac : a.val ≠ c.val := fun h ↦ hsh.1 (Fin.ext h)
          have had : a.val ≠ d.val := fun h ↦ hsh.2.1 (Fin.ext h)
          have hbc : b.val ≠ c.val := fun h ↦ hsh.2.2.1 (Fin.ext h)
          have hbd : b.val ≠ d.val := fun h ↦ hsh.2.2.2 (Fin.ext h)
          have hcd_val : c.val < d.val := Fin.lt_def.mp hcd
          have hd_lt : d.val < 2 * k := d.isLt
          rw [inter_circleSeg_of_lt hab hcd hsh]
          rcases hcd_diff with hcd_d | hcd_d
          · have hc0 : c.val ≠ 0 := fun h0 ↦
              hcd1 (sym2_mk_fin_eq' ⟨h0, by change d.val = k - 1; omega⟩)
            have hck : c.val ≠ k := fun hk' ↦
              hcd2 (sym2_mk_fin_eq' ⟨hk', by change d.val = 2 * k - 1; omega⟩)
            have hcp : c.val ≠ a.val + 1 := fun hcp ↦
              hne_p (sym2_mk_fin_eq' ⟨hcp.symm, by change b.val - 1 = d.val; omega⟩).symm
            rcases lt_or_gt_of_ne hac with hlt | hgt
            · exact Or.inl ⟨by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega,
                by rw [Fin.lt_def]; omega⟩
            · exact Or.inr ⟨by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega,
                by rw [Fin.lt_def]; omega⟩
          · rcases lt_or_gt_of_ne hac with hlt | hgt
            · exact Or.inl ⟨by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega,
                by rw [Fin.lt_def]; omega⟩
            · exact Or.inr ⟨by rw [Fin.lt_def]; omega, by rw [Fin.lt_def]; omega,
                by rw [Fin.lt_def]; omega⟩

/-- The first swapped edge `s(π⁻¹ 0, π⁻¹ k)` is a splitter under `evenOptPlacement`. -/
theorem isSplitter_first_evenOptPlacement (k : ℕ) (hk : 2 ≤ k) :
    IsSplitter (evenOptPlacement k hk)
      s((evenOptPerm k hk).symm ⟨0, by omega⟩, (evenOptPerm k hk).symm ⟨k, by omega⟩) := by
  let e₁ := s((evenOptPerm k hk).symm ⟨0, by omega⟩, (evenOptPerm k hk).symm ⟨k, by omega⟩)
  have he₁_eq : Sym2.map (evenOptPerm k hk) e₁ = s(⟨0, by omega⟩, ⟨k, by omega⟩) := by
    dsimp only [e₁]
    rw [Sym2.map_mk, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have he₁_mem : e₁ ∈ (cycleGraph (2 * k)).edgeSet :=
    (mem_cycleGraph_edgeSet_iff_isEvenOptChord k hk).mpr (isEvenOptChord_iff.mpr (Or.inl he₁_eq))
  refine isSplitter_iff.mpr ⟨he₁_mem, fun e' he' hne ↦ ?_⟩
  rw [edgeSegment_evenOptPlacement_eq, edgeSegment_evenOptPlacement_eq, he₁_eq]
  refine inter_circleSeg_splitter_first k hk
    ((mem_cycleGraph_edgeSet_iff_isEvenOptChord k hk).mp he') ?_
  intro heq
  apply hne
  exact sym2_map_injective (evenOptPerm k hk).injective (heq.trans he₁_eq.symm)

/-- The second swapped edge `s(π⁻¹ (k - 1), π⁻¹ (2k - 1))` is a splitter under
`evenOptPlacement`. -/
theorem isSplitter_second_evenOptPlacement (k : ℕ) (hk : 2 ≤ k) :
    IsSplitter (evenOptPlacement k hk)
      s((evenOptPerm k hk).symm ⟨k - 1, by omega⟩,
        (evenOptPerm k hk).symm ⟨2 * k - 1, by omega⟩) := by
  let e₂ := s((evenOptPerm k hk).symm ⟨k - 1, by omega⟩,
    (evenOptPerm k hk).symm ⟨2 * k - 1, by omega⟩)
  have he₂_eq : Sym2.map (evenOptPerm k hk) e₂ =
      s(⟨k - 1, by omega⟩, ⟨2 * k - 1, by omega⟩) := by
    dsimp only [e₂]
    rw [Sym2.map_mk, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have he₂_mem : e₂ ∈ (cycleGraph (2 * k)).edgeSet :=
    (mem_cycleGraph_edgeSet_iff_isEvenOptChord k hk).mpr
      (isEvenOptChord_iff.mpr (Or.inr (Or.inl he₂_eq)))
  refine isSplitter_iff.mpr ⟨he₂_mem, fun e' he' hne ↦ ?_⟩
  rw [edgeSegment_evenOptPlacement_eq, edgeSegment_evenOptPlacement_eq, he₂_eq]
  refine inter_circleSeg_splitter_second k hk
    ((mem_cycleGraph_edgeSet_iff_isEvenOptChord k hk).mp he') ?_
  intro heq
  apply hne
  exact sym2_map_injective (evenOptPerm k hk).injective (heq.trans he₂_eq.symm)

/-- Every cycle edge other than the two swapped splitters is a one-off splitter under
`evenOptPlacement`. -/
theorem isOneOffSplitter_of_ne_evenOptPlacement (k : ℕ) (hk : 2 ≤ k)
    {e : Sym2 (Fin (2 * k))} (he : e ∈ (cycleGraph (2 * k)).edgeSet)
    (h1 : e ≠ s((evenOptPerm k hk).symm ⟨0, by omega⟩,
      (evenOptPerm k hk).symm ⟨k, by omega⟩))
    (h2 : e ≠ s((evenOptPerm k hk).symm ⟨k - 1, by omega⟩,
      (evenOptPerm k hk).symm ⟨2 * k - 1, by omega⟩)) :
    IsOneOffSplitter (evenOptPlacement k hk) e := by
  have he₁_eq : Sym2.map (evenOptPerm k hk)
      s((evenOptPerm k hk).symm ⟨0, by omega⟩, (evenOptPerm k hk).symm ⟨k, by omega⟩) =
      s(⟨0, by omega⟩, ⟨k, by omega⟩) := by
    rw [Sym2.map_mk, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have he₂_eq : Sym2.map (evenOptPerm k hk)
      s((evenOptPerm k hk).symm ⟨k - 1, by omega⟩,
        (evenOptPerm k hk).symm ⟨2 * k - 1, by omega⟩) =
      s(⟨k - 1, by omega⟩, ⟨2 * k - 1, by omega⟩) := by
    rw [Sym2.map_mk, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hmem := isEvenOptChord_iff.mp ((mem_cycleGraph_edgeSet_iff_isEvenOptChord k hk).mp he)
  rcases hmem with hfirst | hsecond | ⟨a, b, he_map, hab, hdiff, hne1, hne2⟩
  · exact (h1 (sym2_map_injective (evenOptPerm k hk).injective (hfirst.trans he₁_eq.symm))).elim
  · exact (h2 (sym2_map_injective (evenOptPerm k hk).injective (hsecond.trans he₂_eq.symm))).elim
  · obtain ⟨p, _, hp_mem, hp_ne, hp_disj, hp_inter⟩ :=
      inter_circleSeg_mid_ne k hk hab hdiff hne1 hne2
    let e₀ := Sym2.map (evenOptPerm k hk).symm s(p.1, p.2)
    have he₀_map : Sym2.map (evenOptPerm k hk) e₀ = s(p.1, p.2) := by
      dsimp only [e₀]
      rw [Sym2.map_map]
      simp
    refine isOneOffSplitter_iff.mpr ⟨he, e₀,
      ⟨(mem_cycleGraph_edgeSet_iff_isEvenOptChord k hk).mpr (he₀_map ▸ hp_mem), ?_, ?_⟩, ?_⟩
    · intro heq
      apply hp_ne
      rw [← he₀_map, heq, he_map]
    · rw [edgeSegment_evenOptPlacement_eq, edgeSegment_evenOptPlacement_eq, he_map, he₀_map]
      exact hp_disj
    · rintro e' ⟨he', hne', hdisj'⟩
      by_contra hne₀
      have hne_ab' : Sym2.map (evenOptPerm k hk) e' ≠ s(a, b) := fun eq' ↦
        hne' (sym2_map_injective (evenOptPerm k hk).injective (eq'.trans he_map.symm))
      have hne_p' : Sym2.map (evenOptPerm k hk) e' ≠ s(p.1, p.2) := fun eq' ↦
        hne₀ (sym2_map_injective (evenOptPerm k hk).injective (eq'.trans he₀_map.symm))
      have hinter := hp_inter _
        ((mem_cycleGraph_edgeSet_iff_isEvenOptChord k hk).mp he') hne_ab' hne_p'
      rw [← he_map, ← edgeSegment_evenOptPlacement_eq, ← edgeSegment_evenOptPlacement_eq] at hinter
      exact Set.not_disjoint_iff_nonempty_inter.mpr hinter hdisj'

private lemma splitter_first_ne_second (k : ℕ) (hk : 2 ≤ k) :
    s((evenOptPerm k hk).symm ⟨0, by omega⟩, (evenOptPerm k hk).symm ⟨k, by omega⟩) ≠
      s((evenOptPerm k hk).symm ⟨k - 1, by omega⟩,
        (evenOptPerm k hk).symm ⟨2 * k - 1, by omega⟩) := by
  rw [evenOptPerm_symm_splitter_first, evenOptPerm_symm_splitter_second]
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
  · have := congrArg Fin.val h1; change 0 = k at this; omega
  · have := congrArg Fin.val h1; change 0 = k + 1 at this; omega

/-- `evenOptPlacement k hk` has exactly `2` splitter edges (`main.tex:120`). -/
theorem ncard_splitters_evenOptPlacement (k : ℕ) (hk : 2 ≤ k) :
    {e ∈ (cycleGraph (2 * k)).edgeSet | IsSplitter (evenOptPlacement k hk) e}.ncard = 2 := by
  let e₁ := s((evenOptPerm k hk).symm ⟨0, by omega⟩, (evenOptPerm k hk).symm ⟨k, by omega⟩)
  let e₂ := s((evenOptPerm k hk).symm ⟨k - 1, by omega⟩,
    (evenOptPerm k hk).symm ⟨2 * k - 1, by omega⟩)
  have hs₁ := isSplitter_first_evenOptPlacement k hk
  have hs₂ := isSplitter_second_evenOptPlacement k hk
  have hne := splitter_first_ne_second k hk
  have hset : {e ∈ (cycleGraph (2 * k)).edgeSet | IsSplitter (evenOptPlacement k hk) e} =
      ({e₁, e₂} : Set (Sym2 (Fin (2 * k)))) := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨he, hs⟩
      by_contra hnot
      push Not at hnot
      exact hs.not_isOneOffSplitter
        (isOneOffSplitter_of_ne_evenOptPlacement k hk he hnot.1 hnot.2)
    · rintro (rfl | rfl)
      · exact ⟨hs₁.mem_edgeSet, hs₁⟩
      · exact ⟨hs₂.mem_edgeSet, hs₂⟩
  rw [hset, Set.ncard_pair hne]

/-- `evenOptPlacement k hk` has exactly `2 * k - 2` one-off splitter edges (`main.tex:120`). -/
theorem ncard_oneOffSplitters_evenOptPlacement (k : ℕ) (hk : 2 ≤ k) :
    {e ∈ (cycleGraph (2 * k)).edgeSet |
      IsOneOffSplitter (evenOptPlacement k hk) e}.ncard = 2 * k - 2 := by
  let e₁ := s((evenOptPerm k hk).symm ⟨0, by omega⟩, (evenOptPerm k hk).symm ⟨k, by omega⟩)
  let e₂ := s((evenOptPerm k hk).symm ⟨k - 1, by omega⟩,
    (evenOptPerm k hk).symm ⟨2 * k - 1, by omega⟩)
  have hs₁ : IsSplitter (evenOptPlacement k hk) e₁ := isSplitter_first_evenOptPlacement k hk
  have hs₂ : IsSplitter (evenOptPlacement k hk) e₂ := isSplitter_second_evenOptPlacement k hk
  have hne : e₁ ≠ e₂ := splitter_first_ne_second k hk
  have hset : {e ∈ (cycleGraph (2 * k)).edgeSet | IsOneOffSplitter (evenOptPlacement k hk) e} =
      ((cycleGraph (2 * k)).edgeSet \ {e₁}) \ {e₂} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨he, ho⟩
      refine ⟨⟨he, ?_⟩, ?_⟩
      · rintro rfl; exact hs₁.not_isOneOffSplitter ho
      · rintro rfl; exact hs₂.not_isOneOffSplitter ho
    · rintro ⟨⟨he, h1⟩, h2⟩
      exact ⟨he, isOneOffSplitter_of_ne_evenOptPlacement k hk he h1 h2⟩
  have he₂_mem : e₂ ∈ (cycleGraph (2 * k)).edgeSet \ {e₁} := ⟨hs₂.mem_edgeSet, hne.symm⟩
  rw [hset, Set.ncard_sdiff_singleton_of_mem he₂_mem,
    Set.ncard_sdiff_singleton_of_mem hs₁.mem_edgeSet, ncard_edgeSet_cycleGraph (by omega)]
  omega

end EvenOptSplitters

/-! ### 3. Planarization Counts and Even-Cycle Optimality -/

section EvenOptCounts

/-- Exact planarization vertex count `v(2k) = ((2k - 2)(2k - 2) + 2(2k - 1)) / 2` for
`evenOptPlacement k hk` (`main.tex:138`). -/
theorem ncard_subdivisionVertices_evenOptPlacement (k : ℕ) (hk : 2 ≤ k) :
    (subdivisionVertices (2 * k) (evenOptPlacement k hk)).ncard =
      ((2 * k - 2) * (2 * k - 2) + 2 * (2 * k - 1)) / 2 := by
  classical
  have hD := isStraightLineCycleDrawing_evenOptPlacement k hk
  have hS := isSimpleDrawing_evenOptPlacement k hk
  have h2V := hD.two_mul_ncard_subdivisionVertices_of_isSimple hS
  let e₁ := s((evenOptPerm k hk).symm ⟨0, by omega⟩, (evenOptPerm k hk).symm ⟨k, by omega⟩)
  let e₂ := s((evenOptPerm k hk).symm ⟨k - 1, by omega⟩,
    (evenOptPerm k hk).symm ⟨2 * k - 1, by omega⟩)
  have hs₁ : IsSplitter (evenOptPlacement k hk) e₁ := isSplitter_first_evenOptPlacement k hk
  have hs₂ : IsSplitter (evenOptPlacement k hk) e₂ := isSplitter_second_evenOptPlacement k hk
  have hne₁₂ : e₁ ≠ e₂ := splitter_first_ne_second k hk
  let S : Finset (Sym2 (Fin (2 * k))) := {e₁, e₂}
  have hS_sub : S ⊆ (cycleGraph (2 * k)).edgeFinset := by
    intro e he
    rw [mem_edgeFinset]
    rcases Finset.mem_insert.mp he with rfl | he
    · exact hs₁.mem_edgeSet
    · rw [Finset.mem_singleton.mp he]
      exact hs₂.mem_edgeSet
  have hE_card : (cycleGraph (2 * k)).edgeFinset.card = 2 * k := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset, ncard_edgeSet_cycleGraph hD.three_le]
  have hS_card : S.card = 2 := Finset.card_pair hne₁₂
  have hdiff_card : ((cycleGraph (2 * k)).edgeFinset \ S).card = 2 * k - 2 := by
    rw [Finset.card_sdiff_of_subset hS_sub, hE_card, hS_card]
  have hsum_split : ∑ e ∈ (cycleGraph (2 * k)).edgeFinset,
      (edgeVertices (2 * k) (evenOptPlacement k hk) e).ncard =
      (∑ e ∈ (cycleGraph (2 * k)).edgeFinset \ S,
        (edgeVertices (2 * k) (evenOptPlacement k hk) e).ncard) +
        (∑ e ∈ S, (edgeVertices (2 * k) (evenOptPlacement k hk) e).ncard) := by
    rw [← Finset.sum_sdiff hS_sub]
  have hsum_diff : ∑ e ∈ (cycleGraph (2 * k)).edgeFinset \ S,
      (edgeVertices (2 * k) (evenOptPlacement k hk) e).ncard =
      (2 * k - 2) * (2 * k - 2) := by
    have hcongr : ∑ e ∈ (cycleGraph (2 * k)).edgeFinset \ S,
        (edgeVertices (2 * k) (evenOptPlacement k hk) e).ncard =
        ∑ _e ∈ (cycleGraph (2 * k)).edgeFinset \ S, (2 * k - 2) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      rw [Finset.mem_sdiff, mem_edgeFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at he
      exact (isOneOffSplitter_of_ne_evenOptPlacement k hk he.1 he.2.1
        he.2.2).ncard_edgeVertices_of_isSimple hD hS
    rw [hcongr, Finset.sum_const, smul_eq_mul, hdiff_card]
  have hsum_S : ∑ e ∈ S, (edgeVertices (2 * k) (evenOptPlacement k hk) e).ncard =
      2 * (2 * k - 1) := by
    dsimp only [S]
    rw [Finset.sum_pair hne₁₂, hs₁.ncard_edgeVertices_of_isSimple hD hS,
      hs₂.ncard_edgeVertices_of_isSimple hD hS]
    ring
  rw [hsum_split, hsum_diff, hsum_S] at h2V
  omega

/-- Exact planarization subedge count `e(2k) = (2k - 2)(2k - 3) + 2(2k - 2)` for
`evenOptPlacement k hk` (`main.tex:142`). -/
theorem ncard_subdivisionGraph_edgeSet_evenOptPlacement (k : ℕ) (hk : 2 ≤ k) :
    (subdivisionGraph (2 * k) (evenOptPlacement k hk)).edgeSet.ncard =
      (2 * k - 2) * (2 * k - 3) + 2 * (2 * k - 2) := by
  have hD := isStraightLineCycleDrawing_evenOptPlacement k hk
  have hS := isSimpleDrawing_evenOptPlacement k hk
  have hE := hD.ncard_subdivisionGraph_edgeSet_of_isSimple hS
  have hV := ncard_subdivisionVertices_evenOptPlacement k hk
  have h2 : ((2 * k - 2) * (2 * k - 2) + 2 * (2 * k - 1)) =
      2 * (2 * k ^ 2 - 2 * k + 1) := by
    zify [show 2 ≤ 2 * k by omega, show 1 ≤ 2 * k by omega,
      show 2 * k ≤ 2 * k ^ 2 by nlinarith]
    ring
  have heq : (2 * k - 2) * (2 * k - 3) + 2 * (2 * k - 2) + 2 * k =
      2 * (2 * k ^ 2 - 2 * k + 1) := by
    zify [show 2 ≤ 2 * k by omega, show 3 ≤ 2 * k by omega,
      show 2 * k ≤ 2 * k ^ 2 by nlinarith]
    ring
  rw [h2, Nat.mul_div_cancel_left _ (by omega)] at hV
  omega

/-- Exact enclosed region count `f(2k) = (2k)^2 / 2 - 2 * (2k) + 2` for `evenOptPlacement k hk`
(`main.tex:145–148`). -/
theorem enclosedRegionCount_evenOptPlacement (k : ℕ) (hk : 2 ≤ k) :
    enclosedRegionCount (cycleGraph (2 * k)) (evenOptPlacement k hk)
      (straightLineArc (evenOptPlacement k hk)) = (2 * k) ^ 2 / 2 - 2 * (2 * k) + 2 := by
  have hD := isStraightLineCycleDrawing_evenOptPlacement k hk
  have hF := hD.enclosedRegionCount_eq_sub.2
  have hV := ncard_subdivisionVertices_evenOptPlacement k hk
  have hE := ncard_subdivisionGraph_edgeSet_evenOptPlacement k hk
  have h2 : ((2 * k - 2) * (2 * k - 2) + 2 * (2 * k - 1)) =
      2 * (2 * k ^ 2 - 2 * k + 1) := by
    zify [show 2 ≤ 2 * k by omega, show 1 ≤ 2 * k by omega,
      show 2 * k ≤ 2 * k ^ 2 by nlinarith]
    ring
  have hE_simp : (2 * k - 2) * (2 * k - 3) + 2 * (2 * k - 2) = 4 * k ^ 2 - 6 * k + 2 := by
    zify [show 2 ≤ 2 * k by omega, show 3 ≤ 2 * k by omega,
      show 6 * k ≤ 4 * k ^ 2 by nlinarith]
    ring
  have hsq : (2 * k) ^ 2 / 2 = 2 * k ^ 2 := by
    have h4 : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
    rw [h4, Nat.mul_div_cancel_left _ (by omega)]
  rw [h2, Nat.mul_div_cancel_left _ (by omega)] at hV
  rw [hE_simp] at hE
  rw [hF, hE, hV, hsq]
  have h4k : 4 * k ≤ 2 * k ^ 2 := by nlinarith
  have h2k : 2 * k ≤ 2 * k ^ 2 := by nlinarith
  have h6k : 6 * k ≤ 4 * k ^ 2 := by nlinarith
  omega

/-- Real-valued enclosed region count `f(2k) = (1 / 2) * (2k)^2 - 2 * (2k) + 2` for
`evenOptPlacement k hk` (`main.tex:65, 147`). -/
theorem enclosedRegionCount_evenOptPlacement_real (k : ℕ) (hk : 2 ≤ k) :
    (enclosedRegionCount (cycleGraph (2 * k)) (evenOptPlacement k hk)
      (straightLineArc (evenOptPlacement k hk)) : ℝ) =
      (1 / 2 : ℝ) * ((2 * k : ℕ) : ℝ) ^ 2 - 2 * ((2 * k : ℕ) : ℝ) + 2 := by
  rw [enclosedRegionCount_evenOptPlacement k hk]
  have hsq : (2 * k) ^ 2 / 2 = 2 * k ^ 2 := by
    have h4 : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
    rw [h4, Nat.mul_div_cancel_left _ (by omega)]
  rw [hsq]
  have h4k : 2 * (2 * k) ≤ 2 * k ^ 2 := by nlinarith
  zify [h4k]
  ring

/-- Existence of a simple straight-line drawing achieving `N ^ 2 / 2 - 2 * N + 2` enclosed regions
(with `2` splitters and `N - 2` one-off splitters) for every even `N ≥ 4`. -/
theorem exists_even_optimal_drawing {N : ℕ} (hEven : Even N) (hN : 4 ≤ N) :
    ∃ ν : Fin N → ℂ, IsStraightLineCycleDrawing N ν ∧
      (cycleGraph N).IsSimpleDrawing ν (straightLineArc ν) ∧
      {e ∈ (cycleGraph N).edgeSet | IsSplitter ν e}.ncard = 2 ∧
      {e ∈ (cycleGraph N).edgeSet | IsOneOffSplitter ν e}.ncard = N - 2 ∧
      enclosedRegionCount (cycleGraph N) ν (straightLineArc ν) = N ^ 2 / 2 - 2 * N + 2 := by
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hEven
  have hk2 : 2 ≤ k := by omega
  exact ⟨evenOptPlacement k hk2, isStraightLineCycleDrawing_evenOptPlacement k hk2,
    isSimpleDrawing_evenOptPlacement k hk2, ncard_splitters_evenOptPlacement k hk2,
    ncard_oneOffSplitters_evenOptPlacement k hk2, enclosedRegionCount_evenOptPlacement k hk2⟩

/-- **Even-Cycle Optimality (, `ℕ` form)**: for every even `N ≥ 4`,
`maxCycleRegions N = N ^ 2 / 2 - 2 * N + 2`. -/
theorem maxCycleRegions_even {N : ℕ} (hEven : Even N) (hN : 4 ≤ N) :
    maxCycleRegions N = N ^ 2 / 2 - 2 * N + 2 := by
  refine le_antisymm (maxCycleRegions_le_of_even hEven hN) ?_
  obtain ⟨ν, hD, -, -, -, hF⟩ := exists_even_optimal_drawing hEven hN
  simpa only [hF] using hD.le_maxCycleRegions'

/-- **Even-Cycle Optimality (, `ℝ` form)**: for every even `N ≥ 4`,
`(maxCycleRegions N : ℝ) = (1 / 2 : ℝ) * (N : ℝ) ^ 2 - 2 * (N : ℝ) + 2`. -/
theorem maxCycleRegions_even_real {N : ℕ} (hEven : Even N) (hN : 4 ≤ N) :
    (maxCycleRegions N : ℝ) = (1 / 2 : ℝ) * (N : ℝ) ^ 2 - 2 * (N : ℝ) + 2 := by
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hEven
  have hk2 : 2 ≤ k := by omega
  rw [maxCycleRegions_even ⟨k, by omega⟩ hN, ← enclosedRegionCount_evenOptPlacement k hk2,
    enclosedRegionCount_evenOptPlacement_real k hk2]

end EvenOptCounts

end Papers.arxiv_2208_02324

end
