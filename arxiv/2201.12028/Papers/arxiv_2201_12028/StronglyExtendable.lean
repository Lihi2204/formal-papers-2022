module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huan Zhou, Xuding Zhu, "Multiple
   DP-coloring of planar graphs without 3-cycles and normally adjacent 4-cycles",
   arXiv:2201.12028, https://arxiv.org/abs/2201.12028, DOI:
   https://doi.org/10.1007/s00373-022-02575-y. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DpColoring.ChromaticNumber
public import Papers.arxiv_2201_12028.Defs
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fin.VecNotation

/-!
# Strongly Extendable DP-Colorings and Cut-Reduction Lemmas

Formalization of Section 1 observations and open question, along with Section 2 (Lemmas 2.3–2.6
and Corollaries 2.7–2.8) of Zhou–Zhu, including explicit counterexamples and sharp repairs for two
overstated lemmas in Section 2.

## Main declarations

* `Papers.arxiv_2201_12028.StrongChoiceLeChoiceQuestion`,
  `Papers.arxiv_2201_12028.observation_section1_hierarchy`: Section 1 open question and coloring
  invariant hierarchy.
* `Papers.arxiv_2201_12028.stronglyExtendable_cut_dpColorable`: Lemma 2.3 (`lem-BB`).
* `Papers.arxiv_2201_12028.stronglyExtendable_mono_h`,
  `Papers.arxiv_2201_12028.stronglyExtendable_subset`,
  `Papers.arxiv_2201_12028.not_lemB_part2_completeGraph_fin_two`: Lemma 2.4 (`lemB`) and
  `K₂` counterexample to the unguarded subset statement.
* `Papers.arxiv_2201_12028.stronglyExtendable_cut_union`,
  `Papers.arxiv_2201_12028.stronglyExtendable_cut_union_of_isIndepSet`,
  `Papers.arxiv_2201_12028.not_lemC_pathGraph_four`: Lemma 2.5 (`lemC`) and `P₄`
  counterexample to the unguarded cut-union statement.
* `Papers.arxiv_2201_12028.stronglyExtendable_threePath`,
  `Papers.arxiv_2201_12028.pathGraphThreeEquivInduce`,
  `Papers.arxiv_2201_12028.stronglyExtendable_induce_threePath`: Lemma 2.6 (`lem-key`) on `P₃`
  and induced 3-paths.
* `Papers.arxiv_2201_12028.threePathReduceListSize`,
  `Papers.arxiv_2201_12028.threePathReduceTargetSize`,
  `Papers.arxiv_2201_12028.isMultiDpColorable_of_threePath_reduce`: Corollary 2.7 (`cor-key`).
* `Papers.arxiv_2201_12028.stronglyExtendable_threePath_mid_two`,
  `Papers.arxiv_2201_12028.stronglyExtendable_threePath_mid_one`,
  `Papers.arxiv_2201_12028.stronglyExtendable_induce_threePath_mid_two`,
  `Papers.arxiv_2201_12028.stronglyExtendable_induce_threePath_mid_one`,
  `Papers.arxiv_2201_12028.stronglyExtendable_threePath_3m4m3m`,
  `stronglyExtendable_threePath_3m5m3m`: Corollary 2.8 in both `(3m, 4m, 3m)`/`(3m, 5m, 3m)` and
  unified `(a, b)` forms.

## Source correspondence

Corresponds to `2021-10-16.tex`:
* Section 1 observations and open question: lines 88–189.
* Lemma 2.3, Lemma 2.4, Lemma 2.5,
  Lemma 2.6, Corollary 2.7, and Corollary 2.8: lines 264–442.

## Formalization notes

See `Papers/arxiv_2201_12028/README.md` (`## Formalization Notes`) for counterexamples and sharp
repairs to Lemma 2.4 part 2 and Lemma 2.5.
-/

public section

namespace Papers.arxiv_2201_12028

open SimpleGraph

/-! ### Section 1: Open Question and Coloring Invariant Hierarchy -/

section Section1

/-- Open question from Section 1: does `ch_f*(G) ≤ ch(G)` hold for every finite simple graph
`G`? -/
def StrongChoiceLeChoiceQuestion : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.strongFractionalChoiceNumber ≤ (G.listChromaticNumber : ℝ)

@[simp] theorem strongChoiceLeChoiceQuestion_iff :
    StrongChoiceLeChoiceQuestion ↔
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        G.strongFractionalChoiceNumber ≤ (G.listChromaticNumber : ℝ) :=
  Iff.rfl

theorem strongChoiceLeChoiceQuestion_def :
    StrongChoiceLeChoiceQuestion =
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
        G.strongFractionalChoiceNumber ≤ (G.listChromaticNumber : ℝ) :=
  propext strongChoiceLeChoiceQuestion_iff

/-- Section 1 hierarchy of graph coloring, list coloring, and DP-coloring invariants for a finite
graph `G`. -/
theorem observation_section1_hierarchy {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.fractionalChoiceNumber ≤ G.fractionalDpChromaticNumber ∧
      G.fractionalDpChromaticNumber ≤ G.strongFractionalDpChromaticNumber ∧
      G.fractionalChoiceNumber ≤ G.strongFractionalChoiceNumber ∧
      G.strongFractionalChoiceNumber ≤ G.strongFractionalDpChromaticNumber ∧
      G.chromaticNumber ≤ G.listChromaticNumber ∧
      G.listChromaticNumber ≤ G.dpChromaticNumber ∧
      (G.listChromaticNumber : ℝ) - 1 ≤ G.strongFractionalChoiceNumber ∧
      (G.dpChromaticNumber : ℝ) - 1 ≤ G.strongFractionalDpChromaticNumber ∧
      G.fractionalDpChromaticNumber ≤ (G.dpChromaticNumber : ℝ) :=
  ⟨G.fractionalChoiceNumber_le_fractionalDpChromaticNumber,
    G.fractionalDpChromaticNumber_le_strongFractionalDpChromaticNumber,
    G.fractionalChoiceNumber_le_strongFractionalChoiceNumber,
    G.strongFractionalChoiceNumber_le_strongFractionalDpChromaticNumber,
    G.chromaticNumber_le_listChromaticNumber,
    G.listChromaticNumber_le_dpChromaticNumber,
    G.strongFractionalChoiceNumber_ge_listChromaticNumber_sub_one,
    G.strongFractionalDpChromaticNumber_ge_dpChromaticNumber_sub_one,
    G.fractionalDpChromaticNumber_le_dpChromaticNumber⟩

end Section1

/-! ### Lemma 2.3: Gluing Strongly Extendable and Reduced DP-Colorable Parts -/

section Lemma23

/-- Lemma 2.3: if `X` separates `G` into `V₁` and `V₂`, `(f, h)` is strongly
`(f, g)`-extendable from `X` to `G[V₁]`, and `G[V₂]` is `(f', g')`-DP-colorable for the
cut-reduced sizes `f'` and `g'`, then `G` is `(f, g)`-DP-colorable. -/
theorem stronglyExtendable_cut_dpColorable {V : Type*} [Finite V] {G : SimpleGraph V}
    {X V₁ V₂ : Set V} {f g h : V → ℕ} (hsep : IsCutSeparation G X V₁ V₂)
    (hhg : ∀ v ∈ X, h v ≤ g v)
    (hSE : StronglyExtendable (G.induce V₁) (Subtype.val ⁻¹' X)
      (fun u ↦ f u.1) (fun u ↦ g u.1) (fun u ↦ h u.1))
    (hG₂ : (G.induce V₂).IsMultiDpColorable
      (fun u ↦ cutReducedListSize G X V₂ f h u.1)
      (fun u ↦ cutReducedTargetSize X g h u.1)) :
    G.IsMultiDpColorable f g := by
  classical
  have := Fintype.ofFinite V
  intro C ℋ hf
  obtain ⟨φ, hφ_part, _, hext⟩ := hSE.induce_exists_partial hsep.subset_left ℋ hf
  let ℋ₂ := (ℋ.subcover (crossBlockSet ℋ φ)).induce V₂
  have hf₂ : ∀ u : V₂, cutReducedListSize G X V₂ f h u.1 ≤ (ℋ₂.list u).card := fun u ↦ by
    rw [cutReducedListSize_of_mem u.2, DpCover.card_induce_list]
    have hcard := card_subcover_crossBlockSet_on_ge ℋ φ hφ_part.subset X
      (fun v hv ↦ hφ_part.eq_empty_of_notMem hv) u.1
    rw [hf u.1] at hcard
    have hself : (if u.1 ∈ X then (φ u.1).card else 0) = if u.1 ∈ X then h u.1 else 0 := by
      split_ifs with hu <;> [exact hφ_part.card_eq hu; rfl]
    have hsum : ∑ w ∈ (G.neighborFinset u.1).filter (· ∈ X), (φ w).card =
        ∑ w ∈ (G.neighborFinset u.1).filter (· ∈ X), h w :=
      Finset.sum_congr rfl fun w hw ↦ hφ_part.card_eq (Finset.mem_filter.mp hw).2
    simpa only [hself, hsum] using hcard
  have hcol₂ : ℋ₂.IsColorable (fun u : V₂ ↦ cutReducedTargetSize X g h u.1) :=
    (hG₂.mono_left hf₂) ℋ₂ (fun _ ↦ rfl)
  obtain ⟨ψ₂, hψ₂⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp hcol₂
  have hψ₂' : ℋ₂.IsVertexColoring (fun u : V₂ ↦ if u.1 ∈ X then g u.1 - h u.1 else g u.1) ψ₂ := by
    convert hψ₂ using 2
    exact (cutReducedTargetSize_def X g h _).symm
  let lift := liftSubcoverInduce ℋ (crossBlockSet ℋ φ) V₂ ψ₂
  obtain ⟨hpart₂, hsub₂⟩ := isPartialColoring_union_subcover_crossBlockSet_induce
    hsep.subset_right hφ_part hψ₂' hhg
  let φ' : V → Finset C := fun v ↦ if v ∈ X then φ v ∪ lift v else ∅
  have haug : IsAugmentation ℋ X g φ φ' :=
    isAugmentation_iff.mpr ⟨hpart₂.mono_subset hsep.subset_right, fun v hv ↦ by
      simp only [φ', hv, ↓reduceIte]; exact hsub₂ v hv⟩
  obtain ⟨ψ₁, hψ₁, hagree₁⟩ := hext φ' haug
  have hagree : ∀ v ∈ X, ψ₁ v = φ v ∪ lift v := fun v hv ↦ by
    simpa only [φ', hv, ↓reduceIte] using hagree₁ v hv
  exact (hsep.isVertexColoring_of_partial hψ₁ hpart₂ hagree).toIsColorable

end Lemma23

/-! ### Lemma 2.4: Monotonicity and Sharp Subset Restriction -/

section Lemma24

private lemma finset_exists_between {α : Type*} {A B : Finset α}
    (hAB : A ⊆ B) {m : ℕ} (hm₁ : A.card ≤ m) (hm₂ : m ≤ B.card) :
    ∃ S : Finset α, A ⊆ S ∧ S ⊆ B ∧ S.card = m := by
  classical
  have hdiff_le : m - A.card ≤ (B \ A).card := by
    rw [Finset.card_sdiff_of_subset hAB]
    omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff_le
  refine ⟨A ∪ T, Finset.subset_union_left,
    Finset.union_subset hAB (hTsub.trans Finset.sdiff_subset), ?_⟩
  have hdisj : Disjoint A T := Finset.disjoint_left.mpr fun x hxA hxT ↦
    (Finset.mem_sdiff.mp (hTsub hxT)).2 hxA
  rw [Finset.card_union_of_disjoint hdisj, hTcard]
  omega

/-- Lemma 2.4, part 1: increasing `h` toward `g` preserves strong
extendability. -/
theorem stronglyExtendable_mono_h {V : Type*} {G : SimpleGraph V} {X : Set V}
    {f g h h' : V → ℕ} (hhh' : ∀ v ∈ X, h v ≤ h' v ∧ h' v ≤ g v)
    (hSE : StronglyExtendable G X f g h) : StronglyExtendable G X f g h' := by
  classical
  rw [stronglyExtendable_iff] at hSE ⊢
  intro C ℋ hf
  obtain ⟨φ, hφ⟩ := hSE ℋ hf
  obtain ⟨φ₀, haug₀⟩ := hφ.exists_augmentation
  have hex : ∀ v : V, ∃ S : Finset C,
      (v ∈ X → φ v ⊆ S ∧ S ⊆ φ₀ v ∧ S.card = h' v) ∧ (v ∉ X → S = ∅) := by
    intro v
    by_cases hv : v ∈ X
    · have hcard := hhh' v hv
      have hsub : φ v ⊆ φ₀ v := haug₀.subset hv
      have hm₁ : (φ v).card ≤ h' v := by rw [hφ.partialColoring.card_eq hv]; exact hcard.1
      have hm₂ : h' v ≤ (φ₀ v).card := by rw [haug₀.partialColoring.card_eq hv]; exact hcard.2
      obtain ⟨S, h₁, h₂, h₃⟩ := finset_exists_between hsub hm₁ hm₂
      exact ⟨S, fun _ ↦ ⟨h₁, h₂, h₃⟩, fun hnv ↦ absurd hv hnv⟩
    · exact ⟨∅, fun hv' ↦ absurd hv' hv, fun _ ↦ rfl⟩
  let φ' : V → Finset C := fun v ↦ (hex v).choose
  have hpart' : IsPartialColoring ℋ X h' φ' := by
    refine isPartialColoring_iff.mpr
      ⟨fun v ↦ ?_, fun v hv ↦ ((hex v).choose_spec.1 hv).2.2,
      fun v hv ↦ (hex v).choose_spec.2 hv, fun u v hu hv huv x hx y hy ↦ ?_⟩
    · by_cases hv : v ∈ X
      · exact ((hex v).choose_spec.1 hv).2.1.trans (haug₀.partialColoring.subset v)
      · dsimp only [φ']; rw [(hex v).choose_spec.2 hv]; exact Finset.empty_subset _
    · exact haug₀.partialColoring.not_adj hu hv huv
        (((hex u).choose_spec.1 hu).2.1 hx) (((hex v).choose_spec.1 hv).2.1 hy)
  have haug₀' : IsAugmentation ℋ X g φ' φ₀ :=
    isAugmentation_iff.mpr ⟨haug₀.partialColoring, fun v hv ↦ ((hex v).choose_spec.1 hv).2.1⟩
  have hφ'φ₀ : IsAugmentation ℋ X h' φ φ' :=
    isAugmentation_iff.mpr ⟨hpart', fun v hv ↦ ((hex v).choose_spec.1 hv).1⟩
  exact ⟨φ', isStronglyExtendableColoring_iff.mpr
    ⟨hpart', ⟨φ₀, haug₀'⟩, fun ψ haugψ ↦ hφ.extend (hφ'φ₀.trans haugψ)⟩⟩

/-- Sharp repair of Lemma 2.4, part 2: restricting `X` to `X' ⊆ X` preserves
strong extendability when no edge of `G` joins `X'` to `X \ X'`. -/
theorem stronglyExtendable_subset {V : Type*} {G : SimpleGraph V} {X X' : Set V}
    {f g h : V → ℕ} (hXX' : X' ⊆ X)
    (hiso : ∀ u ∈ X', ∀ v ∈ X \ X', ¬ G.Adj u v)
    (hSE : StronglyExtendable G X f g h) : StronglyExtendable G X' f g h := by
  classical
  rw [stronglyExtendable_iff] at hSE ⊢
  intro C ℋ hf
  obtain ⟨φ, hφ⟩ := hSE ℋ hf
  obtain ⟨φ₀, haug₀⟩ := hφ.exists_augmentation
  let φ' : V → Finset C := fun v ↦ if v ∈ X' then φ v else ∅
  have hpart' : IsPartialColoring ℋ X' h φ' := hφ.partialColoring.mono_subset hXX'
  have haug₀' : IsAugmentation ℋ X' g φ' (fun v ↦ if v ∈ X' then φ₀ v else ∅) := by
    refine isAugmentation_iff.mpr ⟨haug₀.partialColoring.mono_subset hXX', fun v hv ↦ ?_⟩
    simp only [φ', hv, ↓reduceIte]
    exact haug₀.subset (hXX' hv)
  refine ⟨φ', isStronglyExtendableColoring_iff.mpr ⟨hpart', ⟨_, haug₀'⟩, fun ψ haugψ ↦ ?_⟩⟩
  let ψ_ext : V → Finset C := fun v ↦ if v ∈ X' then ψ v else φ₀ v
  have haug_ext : IsAugmentation ℋ X g φ ψ_ext := by
    refine isAugmentation_iff.mpr ⟨isPartialColoring_iff.mpr ⟨fun v ↦ ?_, fun v hv ↦ ?_,
        fun v hv ↦ ?_, fun u v hu hv huv x hx y hy ↦ ?_⟩, fun v hv ↦ ?_⟩
    · dsimp only [ψ_ext]; split_ifs
      exacts [haugψ.partialColoring.subset v, haug₀.partialColoring.subset v]
    · dsimp only [ψ_ext]; split_ifs with hv'
      exacts [haugψ.partialColoring.card_eq hv', haug₀.partialColoring.card_eq hv]
    · have hv' : v ∉ X' := fun h ↦ hv (hXX' h)
      simpa [ψ_ext, hv'] using haug₀.partialColoring.eq_empty_of_notMem hv
    · dsimp only [ψ_ext] at hx hy
      by_cases hu' : u ∈ X' <;> by_cases hv' : v ∈ X'
      · simp only [hu', hv', ↓reduceIte] at hx hy
        exact haugψ.partialColoring.not_adj hu' hv' huv hx hy
      · exact absurd huv (hiso u hu' v ⟨hv, hv'⟩)
      · exact absurd huv.symm (hiso v hv' u ⟨hu, hu'⟩)
      · simp only [hu', hv', ↓reduceIte] at hx hy
        exact haug₀.partialColoring.not_adj hu hv huv hx hy
    · dsimp only [ψ_ext]; split_ifs with hv'
      · simpa only [φ', hv', ↓reduceIte] using haugψ.subset hv'
      · exact haug₀.subset hv
  obtain ⟨χ, hχ, hagree⟩ := hφ.extend haug_ext
  exact ⟨χ, hχ, fun v hv' ↦ by rw [hagree v (hXX' hv')]; simp only [ψ_ext, hv', ↓reduceIte]⟩

private lemma exists_mem_list_not_adj {V C : Type*} {G : SimpleGraph V}
    (ℋ : DpCover G C) {u v : V} (hne : u ≠ v) {c : C} (hc : c ∈ ℋ.list u)
    (hv : 2 ≤ (ℋ.list v).card) : ∃ d ∈ ℋ.list v, ¬ ℋ.graph.Adj c d := by
  classical
  let B := (ℋ.list v).filter fun d ↦ ℋ.graph.Adj c d
  have hB : B.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
    have ha' := Finset.mem_filter.mp ha
    have hb' := Finset.mem_filter.mp hb
    rcases ℋ.adj_imp ha'.2 hc ha'.1 with rfl | huv
    · exact absurd rfl hne
    · exact ℋ.matching_between huv hc ha'.1 hb'.1 ha'.2 hb'.2
  have hsum := Finset.card_filter_add_card_filter_not (s := ℋ.list v)
    (p := fun d ↦ ℋ.graph.Adj c d)
  change B.card + ((ℋ.list v).filter fun d ↦ ¬ ℋ.graph.Adj c d).card =
    (ℋ.list v).card at hsum
  have hpos : 0 < ((ℋ.list v).filter fun d ↦ ¬ ℋ.graph.Adj c d).card := by omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
  exact ⟨d, (Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2⟩

/-- Explicit counterexample to Lemma 2.4, part 2 without an isolation hypothesis:
on `K₂` with `X = univ`, `X' = {0}`, `f = (2, 1)`, `g = (1, 1)`, `h = (0, 0)`, `(f, h)` is
strongly `(f, g)`-extendable from `X` to `K₂`, but NOT from `X'` to `K₂`. -/
theorem not_lemB_part2_completeGraph_fin_two :
    let G := completeGraph (Fin 2)
    let X : Set (Fin 2) := Set.univ
    let X' : Set (Fin 2) := {(0 : Fin 2)}
    let f : Fin 2 → ℕ := ![2, 1]
    let g : Fin 2 → ℕ := ![1, 1]
    let h : Fin 2 → ℕ := ![0, 0]
    X' ⊆ X ∧ (∀ v, h v ≤ g v ∧ g v ≤ f v) ∧
      StronglyExtendable G X f g h ∧ ¬ StronglyExtendable G X' f g h := by
  dsimp only
  rw [stronglyExtendable_iff, stronglyExtendable_iff]
  refine ⟨Set.subset_univ _, fun v ↦ by fin_cases v <;> decide, ?_, ?_⟩
  · intro C ℋ hf
    classical
    obtain ⟨c₁, hc₁_eq⟩ := Finset.card_eq_one.mp (by simpa using hf 1)
    have hc₁ : c₁ ∈ ℋ.list 1 := hc₁_eq ▸ Finset.mem_singleton_self c₁
    obtain ⟨c₀, hc₀, hnadj⟩ := exists_mem_list_not_adj ℋ (by decide : (1 : Fin 2) ≠ 0) hc₁
      (by simpa using (hf 0).ge)
    let ψ : Fin 2 → Finset C := fun i ↦ if i = 0 then {c₀} else {c₁}
    have hψ : ℋ.IsVertexColoring (![1, 1]) ψ := by
      refine DpCover.isVertexColoring_iff.mpr ⟨fun v ↦ ?_, fun v ↦ ?_, fun u v huv x hx y hy ↦ ?_⟩
      · fin_cases v <;> simp [ψ, hc₀, hc₁]
      · fin_cases v <;> simp [ψ]
      · fin_cases u <;> fin_cases v
        · exact absurd huv (by decide)
        · have hx0 : x = c₀ := Finset.mem_singleton.mp (by simpa [ψ] using hx)
          have hy1 : y = c₁ := Finset.mem_singleton.mp (by simpa [ψ] using hy)
          subst hx0 hy1; exact fun h ↦ hnadj h.symm
        · have hx1 : x = c₁ := Finset.mem_singleton.mp (by simpa [ψ] using hx)
          have hy0 : y = c₀ := Finset.mem_singleton.mp (by simpa [ψ] using hy)
          subst hx1 hy0; exact hnadj
        · exact absurd huv (by decide)
    have hφ_part : IsPartialColoring ℋ Set.univ (![0, 0]) (fun _ ↦ ∅) :=
      isPartialColoring_iff.mpr ⟨fun _ ↦ Finset.empty_subset _, fun v _ ↦ by fin_cases v <;> rfl,
        fun _ hv ↦ absurd (Set.mem_univ _) hv,
        fun _ _ _ _ _ x hx _ _ ↦ (Finset.notMem_empty x hx).elim⟩
    refine ⟨fun _ ↦ ∅, isStronglyExtendableColoring_iff.mpr ⟨hφ_part,
      ⟨ψ, isAugmentation_iff.mpr
        ⟨isPartialColoring_univ_iff.mpr hψ, fun _ _ ↦ Finset.empty_subset _⟩⟩,
      fun φ' haug ↦ ⟨φ', isPartialColoring_univ_iff.mp haug.partialColoring, fun _ _ ↦ rfl⟩⟩⟩
  · intro hSE
    let Gc : SimpleGraph (Fin 3) :=
      SimpleGraph.fromRel (fun a b : Fin 3 ↦ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2))
    let ℋ : DpCover (completeGraph (Fin 2)) (Fin 3) :=
      { graph := Gc
        list := fun v ↦ if v = 0 then {0, 1} else {2}
        existsUnique_mem := fun x ↦ by
          fin_cases x <;> [exact ⟨0, by decide, fun v hv ↦ by fin_cases v <;> simp_all⟩;
            exact ⟨0, by decide, fun v hv ↦ by fin_cases v <;> simp_all⟩;
            exact ⟨1, by decide, fun v hv ↦ by fin_cases v <;> simp_all⟩]
        adj_imp := fun x y u v hxy hxu hyv ↦ by
          fin_cases x <;> fin_cases y <;> fin_cases u <;> fin_cases v <;>
            revert hxy hxu hyv <;> decide
        complete_part := fun u x y hxu hyu hne ↦ by
          fin_cases u <;> fin_cases x <;> fin_cases y <;> revert hxu hyu hne <;> decide
        matching_between := fun u v huv x y₁ y₂ hxu hy₁ hy₂ hx₁ hx₂ ↦ by
          fin_cases u <;> fin_cases v <;> fin_cases x <;> fin_cases y₁ <;> fin_cases y₂ <;>
            revert huv hxu hy₁ hy₂ hx₁ hx₂ <;> decide }
    obtain ⟨φ, hφ⟩ := hSE ℋ (fun v ↦ by fin_cases v <;> decide)
    have hφ0 : φ 0 = ∅ :=
      Finset.card_eq_zero.mp (hφ.partialColoring.card_eq (Set.mem_singleton 0))
    let φ' : Fin 2 → Finset (Fin 3) := fun v ↦ if v = 0 then {0} else ∅
    have haug : IsAugmentation ℋ {0} ![1, 1] φ φ' := by
      refine isAugmentation_iff.mpr ⟨isPartialColoring_iff.mpr
        ⟨fun v ↦ by fin_cases v <;> decide, fun v hv ↦ ?_, fun v hv ↦ ?_,
          fun u v hu hv huv ↦ ?_⟩, fun v hv ↦ ?_⟩
      · rcases Set.mem_singleton_iff.mp hv with rfl; decide
      · have hv0 : v ≠ 0 := fun h0 ↦ hv (Set.mem_singleton_iff.mpr h0)
        simp [φ', hv0]
      · rcases Set.mem_singleton_iff.mp hu with rfl
        rcases Set.mem_singleton_iff.mp hv with rfl
        exact absurd huv (by decide)
      · rcases Set.mem_singleton_iff.mp hv with rfl; rw [hφ0]; exact Finset.empty_subset _
    obtain ⟨ψ, hψ, hagree⟩ := hφ.extend haug
    have h0 : (0 : Fin 3) ∈ ψ 0 := by
      have hψ0 : ψ 0 = {0} := by simpa [φ'] using hagree 0 (Set.mem_singleton 0)
      rw [hψ0]; exact Finset.mem_singleton_self 0
    have h2 : (2 : Fin 3) ∈ ψ 1 := by
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hψ.2.1 1)
      have hc2 : c = 2 := Finset.mem_singleton.mp (hψ.1 1 (hc ▸ Finset.mem_singleton_self c))
      rw [hc, hc2]; exact Finset.mem_singleton_self 2
    exact hψ.2.2 (by decide : (completeGraph (Fin 2)).Adj 0 1) 0 h0 2 h2 (by decide)

end Lemma24

/-! ### Lemma 2.5: Gluing Across a Cut Separation and `P₄` Counterexample -/

section Lemma25

private lemma isPartialColoring_cut_piecewise {V C : Type*} {G : SimpleGraph V}
    {X V₁ V₂ X₁ X₂ : Set V} (hsep : IsCutSeparation G X V₁ V₂)
    (hX₁V₁ : X₁ ⊆ V₁) (hX₂V₂ : X₂ ⊆ V₂) (hno : ∀ u ∈ X, ∀ v ∈ X₁ ∪ X₂, ¬ G.Adj u v)
    {ℋ : DpCover G C} {k k₁ k₂ : V → ℕ} {φ φ₁ φ₂ : V → Finset C}
    (h₁ : IsPartialColoring ℋ X₁ k₁ φ₁) (h₂ : IsPartialColoring ℋ X₂ k₂ φ₂)
    (hXsub : ∀ v ∈ X, φ v ⊆ ℋ.list v ∧ (φ v).card = k v)
    (hk₁ : ∀ v ∈ X₁ \ X, k v = k₁ v) (hk₂ : ∀ v ∈ X₂ \ X, k v = k₂ v)
    (hφ₁ : ∀ v ∈ X₁ \ X, φ v = φ₁ v) (hφ₂ : ∀ v ∈ X₂ \ X, φ v = φ₂ v)
    (hφ0 : ∀ v ∉ X₁ ∪ X₂, φ v = ∅) :
    IsPartialColoring ℋ (X₁ ∪ X₂) k φ := by
  refine isPartialColoring_iff.mpr ⟨fun v ↦ ?_, fun v hv ↦ ?_, hφ0,
      fun u v hu hv huv x hx y hy ↦ ?_⟩
  · by_cases hvX : v ∈ X
    · exact (hXsub v hvX).1
    · by_cases hv₁ : v ∈ X₁
      · rw [hφ₁ v ⟨hv₁, hvX⟩]; exact h₁.subset v
      · by_cases hv₂ : v ∈ X₂
        · rw [hφ₂ v ⟨hv₂, hvX⟩]; exact h₂.subset v
        · rw [hφ0 v (fun h ↦ h.elim hv₁ hv₂)]; exact Finset.empty_subset _
  · by_cases hvX : v ∈ X
    · exact (hXsub v hvX).2
    · rcases hv with hv₁ | hv₂
      · rw [hφ₁ v ⟨hv₁, hvX⟩, hk₁ v ⟨hv₁, hvX⟩]; exact h₁.card_eq hv₁
      · rw [hφ₂ v ⟨hv₂, hvX⟩, hk₂ v ⟨hv₂, hvX⟩]; exact h₂.card_eq hv₂
  · have huX : u ∉ X := fun h ↦ hno u h v hv huv
    have hvX : v ∉ X := fun h ↦ hno v h u hu huv.symm
    rcases hu with hu₁ | hu₂ <;> rcases hv with hv₁ | hv₂
    · rw [hφ₁ u ⟨hu₁, huX⟩] at hx; rw [hφ₁ v ⟨hv₁, hvX⟩] at hy
      exact h₁.not_adj hu₁ hv₁ huv hx hy
    · exact absurd huv (hsep.not_adj_sdiff ⟨hX₁V₁ hu₁, huX⟩ ⟨hX₂V₂ hv₂, hvX⟩)
    · exact absurd huv.symm (hsep.not_adj_sdiff ⟨hX₁V₁ hv₁, hvX⟩ ⟨hX₂V₂ hu₂, huX⟩)
    · rw [hφ₂ u ⟨hu₂, huX⟩] at hx; rw [hφ₂ v ⟨hv₂, hvX⟩] at hy
      exact h₂.not_adj hu₂ hv₂ huv hx hy

/-- Sharp repair of Lemma 2.5: gluing strongly extendable partial colorings on
`V₁` and `V₂` along a cut separation `X` requires that no edge of `G` connects `X` to `X₁ ∪ X₂`.
-/
theorem stronglyExtendable_cut_union {V : Type*} {G : SimpleGraph V} {X V₁ V₂ X₁ X₂ : Set V}
    {f g h₁ h₂ : V → ℕ} (hsep : IsCutSeparation G X V₁ V₂)
    (hX₁V₁ : X₁ ⊆ V₁) (hX₂V₂ : X₂ ⊆ V₂) (hXX₁ : X ⊆ X₁) (hXX₂ : X ⊆ X₂)
    (hh₁ : ∀ v ∉ X₁, h₁ v = 0) (hh₂ : ∀ v ∉ X₂, h₂ v = 0)
    (hsumg : ∀ v ∈ X₁ ∪ X₂, h₁ v + h₂ v ≤ g v)
    (hno : ∀ u ∈ X, ∀ v ∈ X₁ ∪ X₂, ¬ G.Adj u v)
    (hSE₁ : StronglyExtendable (G.induce V₁) (Subtype.val ⁻¹' X₁)
      (fun u ↦ f u.1) (fun u ↦ g u.1) (fun u ↦ h₁ u.1))
    (hSE₂ : StronglyExtendable (G.induce V₂) (Subtype.val ⁻¹' X₂)
      (fun u ↦ f u.1) (fun u ↦ g u.1) (fun u ↦ h₂ u.1)) :
    StronglyExtendable G (X₁ ∪ X₂) f g (h₁ + h₂) := by
  classical
  rw [stronglyExtendable_iff]
  intro C ℋ hf
  obtain ⟨φ₁, hφ₁_part, ⟨φ₁', haug₁'⟩, hext₁⟩ := hSE₁.induce_exists_partial hX₁V₁ ℋ hf
  obtain ⟨φ₂, hφ₂_part, ⟨φ₂', haug₂'⟩, hext₂⟩ := hSE₂.induce_exists_partial hX₂V₂ ℋ hf
  have hnot₂ : ∀ {v : V}, v ∈ X₁ → v ∉ X → v ∉ X₂ := fun hv₁ hvX hv₂ ↦
    hvX (hsep.mem_inter_of_mem (hX₁V₁ hv₁) (hX₂V₂ hv₂))
  have hnot₁ : ∀ {v : V}, v ∈ X₂ → v ∉ X → v ∉ X₁ := fun hv₂ hvX hv₁ ↦
    hvX (hsep.mem_inter_of_mem (hX₁V₁ hv₁) (hX₂V₂ hv₂))
  have hex_X : ∀ v : V, v ∈ X →
      ∃ S : Finset C, φ₁ v ∪ φ₂ v ⊆ S ∧ S ⊆ ℋ.list v ∧ S.card = h₁ v + h₂ v := fun v hv ↦ by
    have hm₁ : (φ₁ v ∪ φ₂ v).card ≤ h₁ v + h₂ v := (Finset.card_union_le _ _).trans
      (by rw [hφ₁_part.card_eq (hXX₁ hv), hφ₂_part.card_eq (hXX₂ hv)])
    have hm₂ : h₁ v + h₂ v ≤ (ℋ.list v).card := (hsumg v (Set.mem_union_left _ (hXX₁ hv))).trans
      (by rw [← haug₁'.partialColoring.card_eq (hXX₁ hv)]
          exact Finset.card_le_card (haug₁'.partialColoring.subset v))
    exact finset_exists_between (Finset.union_subset (hφ₁_part.subset v) (hφ₂_part.subset v))
      hm₁ hm₂
  let φ : V → Finset C := fun v ↦
    if hv : v ∈ X then (hex_X v hv).choose else if v ∈ X₁ then φ₁ v else φ₂ v
  have hφ_part : IsPartialColoring ℋ (X₁ ∪ X₂) (h₁ + h₂) φ :=
    isPartialColoring_cut_piecewise hsep hX₁V₁ hX₂V₂ hno hφ₁_part hφ₂_part
      (fun v hv ↦ by
        simp only [φ, hv, ↓reduceDIte]
        exact ⟨(hex_X v hv).choose_spec.2.1, (hex_X v hv).choose_spec.2.2⟩)
      (fun v ⟨hv₁, hvX⟩ ↦ by simp [hh₂ v (hnot₂ hv₁ hvX)])
      (fun v ⟨hv₂, hvX⟩ ↦ by simp [hh₁ v (hnot₁ hv₂ hvX)])
      (fun v ⟨hv₁, hvX⟩ ↦ by simp [φ, hvX, hv₁])
      (fun v ⟨hv₂, hvX⟩ ↦ by simp [φ, hvX, hnot₁ hv₂ hvX])
      (fun v hv ↦ by
        have hvX : v ∉ X := fun h ↦ hv (Set.mem_union_left _ (hXX₁ h))
        have hv₁ : v ∉ X₁ := fun h ↦ hv (Set.mem_union_left _ h)
        have hv₂ : v ∉ X₂ := fun h ↦ hv (Set.mem_union_right _ h)
        simp [φ, hvX, hv₁, hφ₂_part.eq_empty_of_notMem hv₂])
  have hex_aug : ∀ v : V, v ∈ X →
      ∃ S : Finset C, φ v ⊆ S ∧ S ⊆ ℋ.list v ∧ S.card = g v := fun v hv ↦ by
    have hm₁ : (φ v).card ≤ g v := by
      rw [hφ_part.card_eq (Set.mem_union_left _ (hXX₁ hv))]
      exact hsumg v (Set.mem_union_left _ (hXX₁ hv))
    have hm₂ : g v ≤ (ℋ.list v).card := by
      rw [← haug₁'.partialColoring.card_eq (hXX₁ hv)]
      exact Finset.card_le_card (haug₁'.partialColoring.subset v)
    exact finset_exists_between (hφ_part.subset v) hm₁ hm₂
  let φ₀ : V → Finset C := fun v ↦
    if hv : v ∈ X then (hex_aug v hv).choose else if v ∈ X₁ then φ₁' v else φ₂' v
  have haug₀ : IsAugmentation ℋ (X₁ ∪ X₂) g φ φ₀ := by
    refine isAugmentation_iff.mpr ⟨isPartialColoring_cut_piecewise hsep hX₁V₁ hX₂V₂ hno
        haug₁'.partialColoring haug₂'.partialColoring
        (fun v hv ↦ by
          simp only [φ₀, hv, ↓reduceDIte]
          exact ⟨(hex_aug v hv).choose_spec.2.1, (hex_aug v hv).choose_spec.2.2⟩)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
        (fun v ⟨hv₁, hvX⟩ ↦ by simp [φ₀, hvX, hv₁])
        (fun v ⟨hv₂, hvX⟩ ↦ by simp [φ₀, hvX, hnot₁ hv₂ hvX])
        (fun v hv ↦ by
          have hvX : v ∉ X := fun h ↦ hv (Set.mem_union_left _ (hXX₁ h))
          have hv₁ : v ∉ X₁ := fun h ↦ hv (Set.mem_union_left _ h)
          have hv₂ : v ∉ X₂ := fun h ↦ hv (Set.mem_union_right _ h)
          simp [φ₀, hvX, hv₁, haug₂'.partialColoring.eq_empty_of_notMem hv₂]),
      fun v hv ↦ ?_⟩
    by_cases hvX : v ∈ X
    · simp only [φ₀, hvX, ↓reduceDIte]; exact (hex_aug v hvX).choose_spec.1
    · by_cases hv₁ : v ∈ X₁
      · simp only [φ, φ₀, hvX, hv₁, ↓reduceDIte, ↓reduceIte]; exact haug₁'.subset hv₁
      · simp only [φ, φ₀, hvX, hv₁, ↓reduceDIte, ↓reduceIte]
        exact haug₂'.subset (hv.resolve_left hv₁)
  refine ⟨φ, isStronglyExtendableColoring_iff.mpr ⟨hφ_part, ⟨φ₀, haug₀⟩, fun ψ haugψ ↦ ?_⟩⟩
  let ψ₁ : V → Finset C := fun v ↦ if v ∈ X₁ then ψ v else ∅
  let ψ₂ : V → Finset C := fun v ↦ if v ∈ X₂ then ψ v else ∅
  have haug₁ : IsAugmentation ℋ X₁ g φ₁ ψ₁ := by
    refine isAugmentation_iff.mpr
      ⟨haugψ.partialColoring.mono_subset Set.subset_union_left, fun v hv₁ ↦ ?_⟩
    simp only [ψ₁, hv₁, ↓reduceIte]
    refine Finset.Subset.trans ?_ (haugψ.subset (Set.mem_union_left _ hv₁))
    by_cases hvX : v ∈ X
    · simp only [φ, hvX, ↓reduceDIte]
      exact Finset.subset_union_left.trans (hex_X v hvX).choose_spec.1
    · simp only [φ, hvX, hv₁, ↓reduceDIte, ↓reduceIte, Finset.Subset.rfl]
  have haug₂ : IsAugmentation ℋ X₂ g φ₂ ψ₂ := by
    refine isAugmentation_iff.mpr
      ⟨haugψ.partialColoring.mono_subset Set.subset_union_right, fun v hv₂ ↦ ?_⟩
    simp only [ψ₂, hv₂, ↓reduceIte]
    refine Finset.Subset.trans ?_ (haugψ.subset (Set.mem_union_right _ hv₂))
    by_cases hvX : v ∈ X
    · simp only [φ, hvX, ↓reduceDIte]
      exact Finset.subset_union_right.trans (hex_X v hvX).choose_spec.1
    · simp only [φ, hvX, hnot₁ hv₂ hvX, ↓reduceDIte, ↓reduceIte, Finset.Subset.rfl]
  obtain ⟨χ₁, hχ₁, hagree₁⟩ := hext₁ ψ₁ haug₁
  obtain ⟨χ₂, hχ₂, hagree₂⟩ := hext₂ ψ₂ haug₂
  have hagree : ∀ v ∈ X, χ₁ v = χ₂ v := fun v hv ↦ by
    rw [hagree₁ v (hXX₁ hv), hagree₂ v (hXX₂ hv)]
    simp [ψ₁, ψ₂, hXX₁ hv, hXX₂ hv]
  refine ⟨fun v ↦ if v ∈ V₁ then χ₁ v else χ₂ v,
    hsep.isVertexColoring_of_partial hχ₁ hχ₂ hagree, fun v hv ↦ ?_⟩
  by_cases hv₁ : v ∈ V₁
  · have hvX₁ : v ∈ X₁ := hv.elim id fun hv₂ ↦ hXX₁ (hsep.mem_inter_of_mem hv₁ (hX₂V₂ hv₂))
    simp only [hv₁, ↓reduceIte, hagree₁ v hvX₁, ψ₁, hvX₁]
  · have hvX₂ : v ∈ X₂ := hv.resolve_left fun h ↦ hv₁ (hX₁V₁ h)
    simp only [hv₁, ↓reduceIte, hagree₂ v hvX₂, ψ₂, hvX₂]

/-- Corollary of `stronglyExtendable_cut_union` when `X₁ ∪ X₂` is an independent set in `G`. -/
theorem stronglyExtendable_cut_union_of_isIndepSet {V : Type*} {G : SimpleGraph V}
    {X V₁ V₂ X₁ X₂ : Set V} {f g h₁ h₂ : V → ℕ} (hsep : IsCutSeparation G X V₁ V₂)
    (hX₁V₁ : X₁ ⊆ V₁) (hX₂V₂ : X₂ ⊆ V₂) (hXX₁ : X ⊆ X₁) (hXX₂ : X ⊆ X₂)
    (hh₁ : ∀ v ∉ X₁, h₁ v = 0) (hh₂ : ∀ v ∉ X₂, h₂ v = 0)
    (hsumg : ∀ v ∈ X₁ ∪ X₂, h₁ v + h₂ v ≤ g v)
    (hind : G.IsIndepSet (X₁ ∪ X₂))
    (hSE₁ : StronglyExtendable (G.induce V₁) (Subtype.val ⁻¹' X₁)
      (fun u ↦ f u.1) (fun u ↦ g u.1) (fun u ↦ h₁ u.1))
    (hSE₂ : StronglyExtendable (G.induce V₂) (Subtype.val ⁻¹' X₂)
      (fun u ↦ f u.1) (fun u ↦ g u.1) (fun u ↦ h₂ u.1)) :
    StronglyExtendable G (X₁ ∪ X₂) f g (h₁ + h₂) :=
  stronglyExtendable_cut_union hsep hX₁V₁ hX₂V₂ hXX₁ hXX₂ hh₁ hh₂ hsumg
    (fun _ hu _ hv hadj ↦ hind (Set.mem_union_left _ (hXX₁ hu)) hv
      (fun heq ↦ G.ne_of_adj hadj heq) hadj)
    hSE₁ hSE₂

private lemma stronglyExtendable_path3_half {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v₀ v₁ v₂ : V} (hv₀₁ : v₀ ≠ v₁) (hv₀₂ : v₀ ≠ v₂) (hv₁₂ : v₁ ≠ v₂)
    (hnadj₀₂ : ¬ G.Adj v₀ v₂) {X : Set V} (hX : ∀ v, v ∈ X ↔ v = v₁ ∨ v = v₂) {f : V → ℕ}
    (hf₀ : 1 ≤ f v₀) (hf₁ : 2 ≤ f v₁) (hf₂ : 2 ≤ f v₂)
    (hsub : ∀ v, v = v₀ ∨ v = v₁ ∨ v = v₂) :
    StronglyExtendable G X f (fun _ ↦ 1) (fun v ↦ if v = v₁ then 1 else 0) := by
  classical
  rw [stronglyExtendable_iff]
  intro C ℋ hf
  obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by rw [hf v₀]; omega : 0 < (ℋ.list v₀).card)
  obtain ⟨c₁, hc₁, hnadj₀₁⟩ := exists_mem_list_not_adj ℋ hv₀₁ hc₀ (by rw [hf v₁]; exact hf₁)
  obtain ⟨c₂, hc₂, hnadj₁₂⟩ := exists_mem_list_not_adj ℋ hv₁₂ hc₁ (by rw [hf v₂]; exact hf₂)
  let φ : V → Finset C := fun v ↦ if v = v₁ then {c₁} else ∅
  let φ₀ : V → Finset C := fun v ↦ if v = v₁ then {c₁} else if v = v₂ then {c₂} else ∅
  have hφ_part : IsPartialColoring ℋ X (fun v ↦ if v = v₁ then 1 else 0) φ := by
    refine isPartialColoring_iff.mpr ⟨fun v ↦ ?_, fun v _ ↦ by dsimp only [φ]; split_ifs <;> simp,
        fun v hv ↦ by
          have hv₁ : v ≠ v₁ := fun h ↦ hv ((hX v).mpr (Or.inl h))
          simp [φ, hv₁],
        fun u v _ _ huv x hx y hy ↦ ?_⟩
    · dsimp only [φ]; split_ifs with h₁
      exacts [Finset.singleton_subset_iff.mpr (h₁ ▸ hc₁), Finset.empty_subset _]
    · dsimp only [φ] at hx hy; split_ifs at hx hy with hu₁ hv₁
      · exact absurd (hu₁.trans hv₁.symm) huv.ne
      all_goals simp at hx hy
  have haug₀ : IsAugmentation ℋ X (fun _ ↦ 1) φ φ₀ := by
    refine isAugmentation_iff.mpr ⟨isPartialColoring_iff.mpr
      ⟨fun v ↦ ?_, fun v hv ↦ ?_, fun v hv ↦ ?_, fun u v hu hv huv x hx y hy ↦ ?_⟩,
        fun v _ ↦ by dsimp only [φ, φ₀]; split_ifs <;> simp⟩
    · dsimp only [φ₀]; split_ifs with h₁ h₂
      exacts [Finset.singleton_subset_iff.mpr (h₁ ▸ hc₁),
        Finset.singleton_subset_iff.mpr (h₂ ▸ hc₂), Finset.empty_subset _]
    · rcases (hX v).mp hv with rfl | rfl <;> simp [φ₀, hv₁₂.symm]
    · have hv₁ : v ≠ v₁ := fun h ↦ hv ((hX v).mpr (Or.inl h))
      have hv₂ : v ≠ v₂ := fun h ↦ hv ((hX v).mpr (Or.inr h))
      simp [φ₀, hv₁, hv₂]
    · rcases (hX u).mp hu with rfl | rfl <;> rcases (hX v).mp hv with rfl | rfl <;>
        try exact absurd rfl huv.ne
      · simp only [φ₀, ↓reduceIte, hv₁₂.symm, Finset.mem_singleton] at hx hy
        subst hx hy; exact hnadj₁₂
      · simp only [φ₀, ↓reduceIte, hv₁₂.symm, Finset.mem_singleton] at hx hy
        subst hx hy; exact fun h ↦ hnadj₁₂ h.symm
  refine ⟨φ, isStronglyExtendableColoring_iff.mpr ⟨hφ_part, ⟨φ₀, haug₀⟩, fun ψ haugψ ↦ ?_⟩⟩
  have hψ₁ : ψ v₁ = {c₁} := (Finset.eq_of_subset_of_card_le
    (by simpa [φ] using haugψ.subset ((hX v₁).mpr (Or.inl rfl)))
    (by rw [Finset.card_singleton,
      haugψ.partialColoring.card_eq ((hX v₁).mpr (Or.inl rfl))])).symm
  let χ : V → Finset C := fun v ↦ if v = v₀ then {c₀} else ψ v
  have hv₀X : v₀ ∉ X := fun h ↦ ((hX v₀).mp h).elim hv₀₁ hv₀₂
  refine ⟨χ, DpCover.isVertexColoring_iff.mpr ⟨fun v ↦ ?_, fun v ↦ ?_,
      fun u v huv x hx y hy ↦ ?_⟩, fun v hv ↦ by
    have hv₀ : v ≠ v₀ := fun h ↦ hv₀X (h ▸ hv)
    simp [χ, hv₀]⟩
  · dsimp only [χ]; split_ifs with h₀
    exacts [Finset.singleton_subset_iff.mpr (h₀ ▸ hc₀), haugψ.partialColoring.subset v]
  · rcases hsub v with rfl | rfl | rfl
    · simp [χ]
    · simp [χ, hv₀₁.symm, haugψ.partialColoring.card_eq ((hX _).mpr (Or.inl rfl))]
    · simp [χ, hv₀₂.symm, haugψ.partialColoring.card_eq ((hX _).mpr (Or.inr rfl))]
  · rcases hsub u with rfl | rfl | rfl <;> rcases hsub v with rfl | rfl | rfl <;>
      try exact absurd rfl huv.ne
    · simp only [χ, ↓reduceIte, hv₀₁.symm, hψ₁, Finset.mem_singleton] at hx hy
      subst hx hy; exact hnadj₀₁
    · exact absurd huv hnadj₀₂
    · simp only [χ, hv₀₁.symm, ↓reduceIte, hψ₁, Finset.mem_singleton] at hx hy
      subst hx hy; exact fun h ↦ hnadj₀₁ h.symm
    · simp only [χ, hv₀₁.symm, hv₀₂.symm, ↓reduceIte] at hx hy
      exact haugψ.partialColoring.not_adj ((hX _).mpr (Or.inl rfl))
        ((hX _).mpr (Or.inr rfl)) huv hx hy
    · exact absurd huv.symm hnadj₀₂
    · simp only [χ, hv₀₁.symm, hv₀₂.symm, ↓reduceIte] at hx hy
      exact haugψ.partialColoring.not_adj ((hX _).mpr (Or.inr rfl))
        ((hX _).mpr (Or.inl rfl)) huv hx hy

/-- Explicit counterexample to Lemma 2.5 without independence/isolation of `X`:
on `P₄ = pathGraph 4` with `X = X₁ = X₂ = {1, 2}`, `V₁ = {0, 1, 2}`, `V₂ = {1, 2, 3}`,
`f = (1, 2, 2, 1)`, `g = (1, 1, 1, 1)`, `h₁ = (0, 1, 0, 0)`, `h₂ = (0, 0, 1, 0)`, both induced
subgraphs are strongly extendable, yet `P₄` is not even `(f, g)`-DP-colorable. -/
theorem not_lemC_pathGraph_four :
    let G := SimpleGraph.pathGraph 4
    let X : Set (Fin 4) := {1, 2}
    let V₁ : Set (Fin 4) := {0, 1, 2}
    let V₂ : Set (Fin 4) := {1, 2, 3}
    let X₁ : Set (Fin 4) := {1, 2}
    let X₂ : Set (Fin 4) := {1, 2}
    let f : Fin 4 → ℕ := ![1, 2, 2, 1]
    let g : Fin 4 → ℕ := ![1, 1, 1, 1]
    let h₁ : Fin 4 → ℕ := ![0, 1, 0, 0]
    let h₂ : Fin 4 → ℕ := ![0, 0, 1, 0]
    IsCutSeparation G X V₁ V₂ ∧ X ⊆ X₁ ∧ X₁ ⊆ V₁ ∧ X ⊆ X₂ ∧ X₂ ⊆ V₂ ∧
      (∀ v ∉ X₁, h₁ v = 0) ∧ (∀ v ∉ X₂, h₂ v = 0) ∧
      (∀ v, h₁ v + h₂ v ≤ g v ∧ g v ≤ f v) ∧
      StronglyExtendable (G.induce V₁) (Subtype.val ⁻¹' X₁)
        (fun u ↦ f u.1) (fun u ↦ g u.1) (fun u ↦ h₁ u.1) ∧
      StronglyExtendable (G.induce V₂) (Subtype.val ⁻¹' X₂)
        (fun u ↦ f u.1) (fun u ↦ g u.1) (fun u ↦ h₂ u.1) ∧
      ¬ StronglyExtendable G (X₁ ∪ X₂) f g (h₁ + h₂) := by
  dsimp only
  have hsep : IsCutSeparation (pathGraph 4) {1, 2} {0, 1, 2} {1, 2, 3} := by
    refine isCutSeparation_iff.mpr ⟨?_, ?_, fun u v huv ↦ ?_⟩
    · ext x; fin_cases x <;> simp
    · ext x; fin_cases x <;> simp
    · rw [pathGraph_adj] at huv; fin_cases u <;> fin_cases v <;> simp_all
  refine ⟨hsep, Set.Subset.rfl, fun x hx ↦ by fin_cases x <;> simp_all, Set.Subset.rfl,
      fun x hx ↦ by fin_cases x <;> simp_all, fun v hv ↦ by fin_cases v <;> simp_all,
      fun v hv ↦ by fin_cases v <;> simp_all, fun v ↦ by fin_cases v <;> decide, ?_, ?_, ?_⟩
  · have hSE := stronglyExtendable_path3_half (G := (pathGraph 4).induce {0, 1, 2})
      (v₀ := ⟨0, by simp⟩) (v₁ := ⟨1, by simp⟩) (v₂ := ⟨2, by simp⟩)
      (by decide) (by decide) (by decide) (by simp [pathGraph_adj])
      (X := Subtype.val ⁻¹' {1, 2}) (fun ⟨v, hv⟩ ↦ by fin_cases v <;> simp at hv ⊢)
      (f := fun u ↦ (![1, 2, 2, 1] : Fin 4 → ℕ) u.1) (by decide) (by decide) (by decide)
      (fun ⟨v, hv⟩ ↦ by fin_cases v <;> simp at hv ⊢)
    have hEqg : (fun _ : ({0, 1, 2} : Set (Fin 4)) ↦ 1) =
        (fun u ↦ (![1, 1, 1, 1] : Fin 4 → ℕ) u.1) := by funext ⟨v, hv⟩; fin_cases v <;> rfl
    have hEqh : (fun v : ({0, 1, 2} : Set (Fin 4)) ↦ if v = ⟨1, by simp⟩ then 1 else 0) =
        (fun u ↦ (![0, 1, 0, 0] : Fin 4 → ℕ) u.1) := by
      funext ⟨v, hv⟩; fin_cases v <;> simp at hv ⊢
    rwa [hEqg, hEqh] at hSE
  · have hSE := stronglyExtendable_path3_half (G := (pathGraph 4).induce {1, 2, 3})
      (v₀ := ⟨3, by simp⟩) (v₁ := ⟨2, by simp⟩) (v₂ := ⟨1, by simp⟩)
      (by decide) (by decide) (by decide) (by simp [pathGraph_adj])
      (X := Subtype.val ⁻¹' {1, 2}) (fun ⟨v, hv⟩ ↦ by fin_cases v <;> simp at hv ⊢)
      (f := fun u ↦ (![1, 2, 2, 1] : Fin 4 → ℕ) u.1) (by decide) (by decide) (by decide)
      (fun ⟨v, hv⟩ ↦ by fin_cases v <;> simp at hv ⊢)
    have hEqg : (fun _ : ({1, 2, 3} : Set (Fin 4)) ↦ 1) =
        (fun u ↦ (![1, 1, 1, 1] : Fin 4 → ℕ) u.1) := by funext ⟨v, hv⟩; fin_cases v <;> rfl
    have hEqh : (fun v : ({1, 2, 3} : Set (Fin 4)) ↦ if v = ⟨2, by simp⟩ then 1 else 0) =
        (fun u ↦ (![0, 0, 1, 0] : Fin 4 → ℕ) u.1) := by
      funext ⟨v, hv⟩; fin_cases v <;> simp at hv ⊢
    rwa [hEqg, hEqh] at hSE
  · intro hSE
    let adjFn : Fin 6 → Fin 6 → Bool := fun a b ↦ a.1 + 1 == b.1 || b.1 + 1 == a.1
    let Gc : SimpleGraph (Fin 6) :=
      { Adj a b := adjFn a b = true
        symm := ⟨fun a b h ↦ by revert a b h; decide⟩
        loopless := ⟨fun a h ↦ by revert a h; decide⟩ }
    let partFn : Fin 6 → Fin 4 := ![0, 1, 1, 2, 2, 3]
    let L : Fin 4 → Finset (Fin 6) := fun u ↦ Finset.univ.filter (fun x ↦ partFn x = u)
    have hmem : ∀ x u, x ∈ L u ↔ partFn x = u := fun x u ↦ by simp [L]
    let ℋ : DpCover (pathGraph 4) (Fin 6) :=
      { graph := Gc
        list := L
        existsUnique_mem := fun x ↦
          ⟨partFn x, (hmem x _).mpr rfl, fun v hv ↦ ((hmem x v).mp hv).symm⟩
        adj_imp := fun x y u v hxy hxu hyv ↦ by
          rw [pathGraph_adj]; rw [hmem] at hxu hyv
          change adjFn x y = true at hxy; revert x y u v hxy hxu hyv; decide
        complete_part := fun u x y hxu hyu hne ↦ by
          rw [hmem] at hxu hyu; change adjFn x y = true; revert u x y hxu hyu hne; decide
        matching_between := fun u v huv x y₁ y₂ hxu hy₁ hy₂ hx₁ hx₂ ↦ by
          rw [pathGraph_adj] at huv; rw [hmem] at hxu hy₁ hy₂
          change adjFn x y₁ = true at hx₁; change adjFn x y₂ = true at hx₂
          revert u v huv x y₁ y₂ hxu hy₁ hy₂ hx₁ hx₂; decide }
    obtain ⟨ψ, hψ⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp
      (hSE.isMultiDpColorable ℋ (fun v ↦ by dsimp only [ℋ, L]; revert v; decide))
    have force : ∀ u c₀, (∀ c, partFn c = u → c = c₀) → c₀ ∈ ψ u := fun u c₀ hc ↦ by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ((hψ.2.1 u).trans (by fin_cases u <;> rfl))
      have ha' : a = c₀ := hc a ((hmem a u).mp (hψ.1 u (ha ▸ Finset.mem_singleton_self a)))
      rw [ha, ha']; exact Finset.mem_singleton_self c₀
    have h0 : (0 : Fin 6) ∈ ψ 0 := force 0 0 (by decide)
    have h5 : (5 : Fin 6) ∈ ψ 3 := force 3 5 (by decide)
    have h2 : (2 : Fin 6) ∈ ψ 1 := by
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hψ.2.1 1)
      have hmem1 : partFn c = 1 := (hmem c 1).mp (hψ.1 1 (hc ▸ Finset.mem_singleton_self c))
      rcases (by clear hc; revert c hmem1; decide : c = 1 ∨ c = 2) with rfl | rfl
      · exact absurd (by decide : Gc.Adj 0 1)
          (hψ.2.2 (by rw [pathGraph_adj]; decide) 0 h0 1 (hc ▸ Finset.mem_singleton_self 1))
      · rw [hc]; exact Finset.mem_singleton_self 2
    have h4 : (4 : Fin 6) ∈ ψ 2 := by
      obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (hψ.2.1 2)
      have hmem2 : partFn c = 2 := (hmem c 2).mp (hψ.1 2 (hc ▸ Finset.mem_singleton_self c))
      rcases (by clear hc; revert c hmem2; decide : c = 3 ∨ c = 4) with rfl | rfl
      · exact absurd (by decide : Gc.Adj 2 3)
          (hψ.2.2 (by rw [pathGraph_adj]; decide) 2 h2 3 (hc ▸ Finset.mem_singleton_self 3))
      · rw [hc]; exact Finset.mem_singleton_self 4
    exact absurd (by decide : Gc.Adj 4 5)
      (hψ.2.2 (by rw [pathGraph_adj]; decide) 4 h4 5 h5)

end Lemma25

/-! ### Lemma 2.6: Strongly Extendable Colorings on a 3-Path -/

section Lemma26

private def pathGraphThreeRev : pathGraph 3 ≃g pathGraph 3 where
  toFun i := ⟨2 - i.1, by omega⟩
  invFun i := ⟨2 - i.1, by omega⟩
  left_inv i := by fin_cases i <;> decide
  right_inv i := by fin_cases i <;> decide
  map_rel_iff' {a b} := by
    rw [pathGraph_adj, pathGraph_adj]
    revert a b
    decide

private lemma card_matched_to_subset_le {V C : Type*} {G : SimpleGraph V}
    (ℋ : DpCover G C) {u v : V} (huv : G.Adj u v) (A : Finset C) (hA : A ⊆ ℋ.list u) :
    (by classical exact ((ℋ.list v).filter fun y ↦ ∃ x ∈ A, ℋ.graph.Adj x y).card) ≤
      A.card := by
  classical
  refine Finset.card_le_card_of_injOn
    (fun y ↦ if hy : ∃ x ∈ A, ℋ.graph.Adj x y then hy.choose else y) ?_ ?_
  · intro y hy
    have hex : ∃ x ∈ A, ℋ.graph.Adj x y := (Finset.mem_filter.mp hy).2
    simpa [hex] using hex.choose_spec.1
  · intro y₁ hy₁ y₂ hy₂ heq
    have h₁ := Finset.mem_filter.mp hy₁
    have h₂ := Finset.mem_filter.mp hy₂
    simp only [h₁.2, h₂.2, ↓reduceDIte] at heq
    exact ℋ.matching_between huv (hA h₁.2.choose_spec.1) h₁.1 h₂.1
      h₁.2.choose_spec.2 (heq ▸ h₂.2.choose_spec.2)

private lemma threePath_exists_common_blocked_le_sat {C : Type*} [DecidableEq C]
    (ℋ : DpCover (pathGraph 3) C) {a₀ a₁ a₂ p : ℕ}
    (h0 : (ℋ.list 0).card = a₀) (h1 : (ℋ.list 1).card = a₁) (h2 : (ℋ.list 2).card = a₂)
    (ha₀ : a₀ ≤ a₁) (ha₂ : a₂ ≤ a₁) (hsum : a₁ + p ≤ a₀ + a₂) :
    ∃ A₀ A₂ : Finset C, A₀ ⊆ ℋ.list 0 ∧ A₂ ⊆ ℋ.list 2 ∧ A₀.card = p ∧ A₂.card = p ∧
      (by classical exact
        ((ℋ.list 1).filter fun y ↦ ∃ x ∈ A₀ ∪ A₂, ℋ.graph.Adj x y).card) ≤ p := by
  classical
  obtain ⟨ℋ', hle, hlist, _, hsat⟩ := ℋ.exists_saturating_supercover
  have h0' : (ℋ'.list 0).card = a₀ := by rw [hlist, h0]
  have h1' : (ℋ'.list 1).card = a₁ := by rw [hlist, h1]
  have h2' : (ℋ'.list 2).card = a₂ := by rw [hlist, h2]
  have hadj01 : (pathGraph 3).Adj 0 1 := by rw [pathGraph_adj]; decide
  have hadj21 : (pathGraph 3).Adj 2 1 := by rw [pathGraph_adj]; decide
  obtain ⟨_, hM0⟩ := hsat hadj01 (by rw [h0', h1']; exact ha₀)
  obtain ⟨_, hM2⟩ := hsat hadj21 (by rw [h2', h1']; exact ha₂)
  let M₀ : Finset C := (ℋ'.list 1).filter fun y ↦ ∃ x ∈ ℋ'.list 0, ℋ'.graph.Adj x y
  let M₂ : Finset C := (ℋ'.list 1).filter fun y ↦ ∃ x ∈ ℋ'.list 2, ℋ'.graph.Adj x y
  have hM0_card : M₀.card = a₀ := by
    have hcoe : (M₀ : Set C) =
        (ℋ'.list 1 : Set C) ∩ {y | ∃ x ∈ ℋ'.list 0, ℋ'.graph.Adj x y} := by ext y; simp [M₀]
    rw [← Set.ncard_coe_finset, hcoe, hM0, h0']
  have hM2_card : M₂.card = a₂ := by
    have hcoe : (M₂ : Set C) =
        (ℋ'.list 1 : Set C) ∩ {y | ∃ x ∈ ℋ'.list 2, ℋ'.graph.Adj x y} := by ext y; simp [M₂]
    rw [← Set.ncard_coe_finset, hcoe, hM2, h2']
  have hunion_le : (M₀ ∪ M₂).card ≤ a₁ := by
    rw [← h1']; exact Finset.card_le_card (Finset.union_subset
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hinter_ge : p ≤ (M₀ ∩ M₂).card := by
    have h := Finset.card_union_add_card_inter M₀ M₂
    omega
  obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hinter_ge
  have hx0_ex : ∀ y : C, y ∈ U → ∃ x ∈ ℋ'.list 0, ℋ'.graph.Adj x y := fun y hy ↦
    (Finset.mem_filter.mp (Finset.mem_inter.mp (hUsub hy)).1).2
  have hx2_ex : ∀ y : C, y ∈ U → ∃ x ∈ ℋ'.list 2, ℋ'.graph.Adj x y := fun y hy ↦
    (Finset.mem_filter.mp (Finset.mem_inter.mp (hUsub hy)).2).2
  let x₀ : C → C := fun y ↦ if hy : y ∈ U then (hx0_ex y hy).choose else y
  let x₂ : C → C := fun y ↦ if hy : y ∈ U then (hx2_ex y hy).choose else y
  let A₀ : Finset C := U.image x₀
  let A₂ : Finset C := U.image x₂
  have hU1 : ∀ {y : C}, y ∈ U → y ∈ ℋ'.list 1 := fun hy ↦
    (Finset.mem_filter.mp (Finset.mem_inter.mp (hUsub hy)).1).1
  have hx0_mem : ∀ y ∈ U, x₀ y ∈ ℋ'.list 0 := fun y hy ↦ by
    simpa [x₀, hy] using (hx0_ex y hy).choose_spec.1
  have hx0_adj : ∀ y ∈ U, ℋ'.graph.Adj (x₀ y) y := fun y hy ↦ by
    simpa [x₀, hy] using (hx0_ex y hy).choose_spec.2
  have hx2_mem : ∀ y ∈ U, x₂ y ∈ ℋ'.list 2 := fun y hy ↦ by
    simpa [x₂, hy] using (hx2_ex y hy).choose_spec.1
  have hx2_adj : ∀ y ∈ U, ℋ'.graph.Adj (x₂ y) y := fun y hy ↦ by
    simpa [x₂, hy] using (hx2_ex y hy).choose_spec.2
  refine ⟨A₀, A₂, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hlist ▸ hx0_mem y hy
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact hlist ▸ hx2_mem y hy
  · rw [Finset.card_image_of_injOn ?_, hUcard]
    intro y₁ hy₁ y₂ hy₂ heq
    exact ℋ'.matching_between hadj01 (hx0_mem y₁ hy₁) (hU1 hy₁) (hU1 hy₂)
      (hx0_adj y₁ hy₁) (heq ▸ hx0_adj y₂ hy₂)
  · rw [Finset.card_image_of_injOn ?_, hUcard]
    intro y₁ hy₁ y₂ hy₂ heq
    exact ℋ'.matching_between hadj21 (hx2_mem y₁ hy₁) (hU1 hy₁) (hU1 hy₂)
      (hx2_adj y₁ hy₁) (heq ▸ hx2_adj y₂ hy₂)
  · refine (Finset.card_le_card (s := (ℋ.list 1).filter fun y ↦ ∃ x ∈ A₀ ∪ A₂, ℋ.graph.Adj x y)
      (t := U) fun y hy ↦ ?_).trans hUcard.le
    rcases Finset.mem_filter.mp hy with ⟨hy1, x, hxU, hxy⟩
    have hy1' : y ∈ ℋ'.list 1 := hlist ▸ hy1
    rcases Finset.mem_union.mp hxU with hx0 | hx2
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hx0
      exact (ℋ'.matching_between hadj01 (hx0_mem y' hy') hy1' (hU1 hy')
        (hle hxy) (hx0_adj y' hy')) ▸ hy'
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hx2
      exact (ℋ'.matching_between hadj21 (hx2_mem y' hy') hy1' (hU1 hy')
        (hle hxy) (hx2_adj y' hy')) ▸ hy'

private lemma threePath_exists_common_blocked_le.{u_c} :
    ∀ (p : ℕ) {C : Type u_c} (ℋ : DpCover (pathGraph 3) C) (a₀ a₁ a₂ : ℕ),
      (ℋ.list 0).card = a₀ → (ℋ.list 1).card = a₁ → (ℋ.list 2).card = a₂ →
      p ≤ a₀ → p ≤ a₂ → a₁ + p ≤ a₀ + a₂ →
      ∃ A₀ A₂ : Finset C, A₀ ⊆ ℋ.list 0 ∧ A₂ ⊆ ℋ.list 2 ∧ A₀.card = p ∧ A₂.card = p ∧
        (by classical exact
          ((ℋ.list 1).filter fun y ↦ ∃ x ∈ A₀ ∪ A₂, ℋ.graph.Adj x y).card) ≤ p := by
  classical
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro C ℋ a₀ a₁ a₂ h0 h1 h2 hp0 hp2 hsum
    rcases eq_or_lt_of_le (Nat.zero_le p) with rfl | hp_pos
    · refine ⟨∅, ∅, Finset.empty_subset _, Finset.empty_subset _, rfl, rfl, ?_⟩
      simp
    · by_cases ha1_le : a₁ ≤ p
      · obtain ⟨A₀, hA₀sub, hA₀card⟩ := Finset.exists_subset_card_eq (hp0.trans_eq h0.symm)
        obtain ⟨A₂, hA₂sub, hA₂card⟩ := Finset.exists_subset_card_eq (hp2.trans_eq h2.symm)
        refine ⟨A₀, A₂, hA₀sub, hA₂sub, hA₀card, hA₂card, ?_⟩
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (h1.symm ▸ ha1_le)
      · have hp_lt_a1 : p < a₁ := lt_of_not_ge ha1_le
        by_cases hsat : a₀ ≤ a₁ ∧ a₂ ≤ a₁
        · exact threePath_exists_common_blocked_le_sat ℋ h0 h1 h2 hsat.1 hsat.2 hsum
        · have step_left : ∀ {D : Type u_c} (𝒦 : DpCover (pathGraph 3) D) {b₀ b₁ b₂ : ℕ},
              (𝒦.list 0).card = b₀ → (𝒦.list 1).card = b₁ → (𝒦.list 2).card = b₂ →
              p ≤ b₀ → p ≤ b₂ → b₁ + p ≤ b₀ + b₂ → p < b₁ → b₁ < b₀ →
              ∃ A₀ A₂ : Finset D, A₀ ⊆ 𝒦.list 0 ∧ A₂ ⊆ 𝒦.list 2 ∧ A₀.card = p ∧ A₂.card = p ∧
                ((𝒦.list 1).filter fun y ↦ ∃ x ∈ A₀ ∪ A₂, 𝒦.graph.Adj x y).card ≤ p := by
            intro D 𝒦 b₀ b₁ b₂ hb0 hb1 hb2 hpb0 hpb2 hbsum hpb1 hb10
            let s := min (b₀ - b₁) p
            have hs_pos : 0 < s := lt_min (Nat.sub_pos_of_lt hb10) hp_pos
            have hs_le_p : s ≤ p := min_le_right _ _
            have hs_le_diff : s ≤ b₀ - b₁ := min_le_left _ _
            let matched0 : Finset D := (𝒦.list 0).filter fun x ↦
              ∃ y ∈ 𝒦.list 1, 𝒦.graph.Adj x y
            have hmatched0_le : matched0.card ≤ b₁ := by
              have hadj10 : (pathGraph 3).Adj 1 0 := by rw [pathGraph_adj]; decide
              simpa [matched0, SimpleGraph.adj_comm, hb1] using
                card_matched_to_subset_le 𝒦 hadj10 (𝒦.list 1) Finset.Subset.rfl
            let unm0 : Finset D := (𝒦.list 0).filter fun x ↦
              ¬ ∃ y ∈ 𝒦.list 1, 𝒦.graph.Adj x y
            have hunm0_ge : s ≤ unm0.card := by
              have hpart0 := Finset.card_filter_add_card_filter_not (s := 𝒦.list 0)
                (p := fun x ↦ ∃ y ∈ 𝒦.list 1, 𝒦.graph.Adj x y)
              change matched0.card + unm0.card = (𝒦.list 0).card at hpart0
              omega
            obtain ⟨S₀, hS₀sub, hS₀card⟩ := Finset.exists_subset_card_eq hunm0_ge
            have hS₀_list : S₀ ⊆ 𝒦.list 0 := hS₀sub.trans (Finset.filter_subset _ _)
            have hS₀_noadj : ∀ x ∈ S₀, ∀ y ∈ 𝒦.list 1, ¬ 𝒦.graph.Adj x y := fun x hx y hy hxy ↦
              (Finset.mem_filter.mp (hS₀sub hx)).2 ⟨y, hy, hxy⟩
            obtain ⟨S₂, hS₂sub, hS₂card⟩ := Finset.exists_subset_card_eq
              (hs_le_p.trans (hpb2.trans_eq hb2.symm))
            let N₂ : Finset D := (𝒦.list 1).filter fun y ↦ ∃ x ∈ S₂, 𝒦.graph.Adj x y
            have hN₂_le : N₂.card ≤ s :=
              (card_matched_to_subset_le 𝒦 (by rw [pathGraph_adj]; decide) S₂ hS₂sub).trans_eq
                hS₂card
            obtain ⟨S₁, hN₂S₁, hS₁list, hS₁card⟩ := finset_exists_between
              (Finset.filter_subset _ _) hN₂_le (hs_le_p.trans (hpb1.le.trans_eq hb1.symm))
            let K : Finset D := S₀ ∪ S₁ ∪ S₂
            let 𝒦' := 𝒦.subcover (K : Set D)
            have hnot : ∀ {i j : Fin 3} {Sj : Finset D}, i ≠ j → Sj ⊆ 𝒦.list j →
                ∀ x ∈ 𝒦.list i, x ∉ Sj := fun hij hSj x hxi hxS ↦
              Finset.disjoint_left.mp (𝒦.pairwise_disjoint hij) hxi (hSj hxS)
            have hcard' : ∀ (i : Fin 3) (Si : Finset D), Si ⊆ 𝒦.list i → Si.card = s →
                (∀ x ∈ 𝒦.list i, x ∈ K ↔ x ∈ Si) →
                (𝒦'.list i).card = (𝒦.list i).card - s := by
              intro i Si hSil hSic hKeq
              have hbij : (𝒦'.list i).card = ((𝒦.list i) \ Si).card :=
                Finset.card_bij (fun y _ ↦ y.1)
                  (fun y hy ↦ Finset.mem_sdiff.mpr
                    ⟨DpCover.mem_subcover_list_iff.mp hy, fun hySi ↦
                      y.2 ((hKeq y.1 (DpCover.mem_subcover_list_iff.mp hy)).mpr hySi)⟩)
                  (fun _ _ _ _ h ↦ Subtype.ext h)
                  (fun x hx ↦ let hx' := Finset.mem_sdiff.mp hx
                    ⟨⟨x, fun hxK ↦ hx'.2 ((hKeq x hx'.1).mp hxK)⟩,
                      DpCover.mem_subcover_list_iff.mpr hx'.1, rfl⟩)
              rw [hbij, Finset.card_sdiff_of_subset hSil, hSic]
            have hb0' : (𝒦'.list 0).card = b₀ - s := hb0 ▸ hcard' 0 S₀ hS₀_list hS₀card
              fun x hx ↦ by simp [K, hnot (by decide : (0 : Fin 3) ≠ 1) hS₁list x hx,
                hnot (by decide : (0 : Fin 3) ≠ 2) hS₂sub x hx]
            have hb1' : (𝒦'.list 1).card = b₁ - s := hb1 ▸ hcard' 1 S₁ hS₁list hS₁card
              fun x hx ↦ by simp [K, hnot (by decide : (1 : Fin 3) ≠ 0) hS₀_list x hx,
                hnot (by decide : (1 : Fin 3) ≠ 2) hS₂sub x hx]
            have hb2' : (𝒦'.list 2).card = b₂ - s := hb2 ▸ hcard' 2 S₂ hS₂sub hS₂card
              fun x hx ↦ by simp [K, hnot (by decide : (2 : Fin 3) ≠ 0) hS₀_list x hx,
                hnot (by decide : (2 : Fin 3) ≠ 1) hS₁list x hx]
            obtain ⟨A₀', A₂', hA₀'sub, hA₂'sub, hA₀'card, hA₂'card, hfilt'⟩ :=
              ih (p - s) (Nat.sub_lt hp_pos hs_pos) 𝒦' (b₀ - s) (b₁ - s) (b₂ - s)
                hb0' hb1' hb2' (Nat.sub_le_sub_right hpb0 s) (Nat.sub_le_sub_right hpb2 s)
                (by omega)
            let lift0 := A₀'.map ⟨Subtype.val, Subtype.val_injective⟩
            let lift2 := A₂'.map ⟨Subtype.val, Subtype.val_injective⟩
            have hdisj0 : Disjoint lift0 S₀ := Finset.disjoint_left.mpr fun x hx hy ↦ by
              obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
              exact a.2 (Finset.mem_union_left _ (Finset.mem_union_left _ hy))
            have hdisj2 : Disjoint lift2 S₂ := Finset.disjoint_left.mpr fun x hx hy ↦ by
              obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
              exact a.2 (Finset.mem_union_right _ hy)
            refine ⟨lift0 ∪ S₀, lift2 ∪ S₂, Finset.union_subset (fun x hx ↦ ?_) hS₀_list,
                Finset.union_subset (fun x hx ↦ ?_) hS₂sub, ?_, ?_, ?_⟩
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
              exact DpCover.mem_subcover_list_iff.mp (hA₀'sub ha)
            · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
              exact DpCover.mem_subcover_list_iff.mp (hA₂'sub ha)
            · rw [Finset.card_union_of_disjoint hdisj0, Finset.card_map, hA₀'card, hS₀card]
              exact Nat.sub_add_cancel hs_le_p
            · rw [Finset.card_union_of_disjoint hdisj2, Finset.card_map, hA₂'card, hS₂card]
              exact Nat.sub_add_cancel hs_le_p
            · let F' : Finset {c : D // c ∉ (K : Set D)} :=
                (𝒦'.list 1).filter fun y ↦ ∃ x ∈ A₀' ∪ A₂', 𝒦'.graph.Adj x y
              let F : Finset D := (𝒦.list 1).filter fun y ↦
                ∃ x ∈ (lift0 ∪ S₀) ∪ (lift2 ∪ S₂), 𝒦.graph.Adj x y
              have hF_sub : F ⊆ S₁ ∪ F'.map ⟨Subtype.val, Subtype.val_injective⟩ := by
                intro y hy
                rcases Finset.mem_filter.mp hy with ⟨hy1, x, hxU, hxy⟩
                by_cases hyS₁ : y ∈ S₁
                · exact Finset.mem_union_left _ hyS₁
                · refine Finset.mem_union_right _ (Finset.mem_map.mpr ?_)
                  have hyK : y ∉ (K : Set D) := by
                    simp [K, hyS₁, hnot (by decide : (1 : Fin 3) ≠ 0) hS₀_list y hy1,
                      hnot (by decide : (1 : Fin 3) ≠ 2) hS₂sub y hy1]
                  refine ⟨⟨y, hyK⟩, Finset.mem_filter.mpr
                    ⟨DpCover.mem_subcover_list_iff.mpr hy1, ?_⟩, rfl⟩
                  rcases Finset.mem_union.mp hxU with hx0 | hx2
                  · rcases Finset.mem_union.mp hx0 with hxL | hxS
                    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxL
                      exact ⟨a, Finset.mem_union_left _ ha, hxy⟩
                    · exact absurd hxy (hS₀_noadj x hxS y hy1)
                  · rcases Finset.mem_union.mp hx2 with hxL | hxS
                    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hxL
                      exact ⟨a, Finset.mem_union_right _ ha, hxy⟩
                    · exact absurd (hN₂S₁ (Finset.mem_filter.mpr ⟨hy1, x, hxS, hxy⟩)) hyS₁
              have hF'_le : F'.card ≤ p - s := by convert hfilt'
              refine (Finset.card_le_card hF_sub).trans ((Finset.card_union_le _ _).trans ?_)
              rw [hS₁card, Finset.card_map]
              omega
          rcases not_and_or.mp hsat with hlt0 | hlt2
          · exact step_left ℋ h0 h1 h2 hp0 hp2 hsum hp_lt_a1 (lt_of_not_ge hlt0)
          · let ℋr := ℋ.comapIso pathGraphThreeRev
            have hrev0 : pathGraphThreeRev 0 = 2 := by decide
            have hrev1 : pathGraphThreeRev 1 = 1 := by decide
            have hrev2 : pathGraphThreeRev 2 = 0 := by decide
            obtain ⟨A₂, A₀, hA₂, hA₀, hA₂c, hA₀c, hfilt⟩ := step_left ℋr
              (by simpa [ℋr, hrev0] using h2) (by simpa [ℋr, hrev1] using h1)
              (by simpa [ℋr, hrev2] using h0) hp2 hp0 (by omega) hp_lt_a1 (lt_of_not_ge hlt2)
            refine ⟨A₀, A₂, by simpa [ℋr, hrev2] using hA₀,
              by simpa [ℋr, hrev0] using hA₂, hA₀c, hA₂c, ?_⟩
            simpa [ℋr, hrev1, Finset.union_comm] using hfilt

/-- Lemma 2.6: on the 3-path `0 — 1 — 2`, `(f, h)` with `h = (p, 0, p)` is
strongly `(f, g)`-extendable from `{0, 2}` to `pathGraph 3` whenever `p ≤ g 0, g 2`, `g ≤ f`,
`f 1 + p ≤ f 0 + f 2`, and `g 0 + g 1 + g 2 ≤ f 1 + p`. -/
theorem stronglyExtendable_threePath {f g h : Fin 3 → ℕ} {p : ℕ}
    (hh0 : h 0 = p) (_hh1 : h 1 = 0) (hh2 : h 2 = p)
    (hp0 : p ≤ g 0) (hp2 : p ≤ g 2) (hgf : ∀ i, g i ≤ f i)
    (hsumf : f 1 + p ≤ f 0 + f 2) (hsumg : g 0 + g 1 + g 2 ≤ f 1 + p) :
    StronglyExtendable (pathGraph 3) ({0, 2} : Set (Fin 3)) f g h := by
  classical
  rw [stronglyExtendable_iff]
  intro C ℋ hf
  obtain ⟨A₀, A₂, hA₀sub, hA₂sub, hA₀c, hA₂c, hblock⟩ :=
    threePath_exists_common_blocked_le p ℋ (f 0) (f 1) (f 2)
      (hf 0) (hf 1) (hf 2) (hp0.trans (hgf 0)) (hp2.trans (hgf 2)) hsumf
  let φ : Fin 3 → Finset C := fun i ↦ if i = 0 then A₀ else if i = 2 then A₂ else ∅
  have hno02 : ∀ u ∈ ({0, 2} : Set (Fin 3)), ∀ v ∈ ({0, 2} : Set (Fin 3)),
      ¬ (pathGraph 3).Adj u v := by
    rintro u (rfl | rfl) v (rfl | rfl) huv <;>
      rw [pathGraph_adj] at huv <;> revert huv <;> decide
  have hφ_part : IsPartialColoring ℋ {0, 2} h φ :=
    isPartialColoring_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [φ, hA₀sub, hA₂sub],
        fun i hi ↦ by rcases hi with rfl | rfl <;> simp [φ, hA₀c, hA₂c, hh0, hh2],
        fun i hi ↦ by fin_cases i <;> [exact absurd (by simp) hi; simp [φ];
          exact absurd (by simp) hi],
        fun u v hu hv huv _ _ _ _ ↦ False.elim (hno02 u hu v hv huv)⟩
  obtain ⟨S₀, hA₀S₀, hS₀sub, hS₀c⟩ :=
    finset_exists_between hA₀sub (hA₀c.symm ▸ hp0) ((hgf 0).trans_eq (hf 0).symm)
  obtain ⟨S₂, hA₂S₂, hS₂sub, hS₂c⟩ :=
    finset_exists_between hA₂sub (hA₂c.symm ▸ hp2) ((hgf 2).trans_eq (hf 2).symm)
  let φ₀ : Fin 3 → Finset C := fun i ↦ if i = 0 then S₀ else if i = 2 then S₂ else ∅
  have haug₀ : IsAugmentation ℋ {0, 2} g φ φ₀ :=
    isAugmentation_iff.mpr ⟨isPartialColoring_iff.mpr
      ⟨fun i ↦ by fin_cases i <;> simp [φ₀, hS₀sub, hS₂sub],
        fun i hi ↦ by rcases hi with rfl | rfl <;> simp [φ₀, hS₀c, hS₂c],
        fun i hi ↦ by fin_cases i <;> [exact absurd (by simp) hi; simp [φ₀];
          exact absurd (by simp) hi],
        fun u v hu hv huv _ _ _ _ ↦ False.elim (hno02 u hu v hv huv)⟩,
      fun i hi ↦ by rcases hi with rfl | rfl <;> simp [φ, φ₀, hA₀S₀, hA₂S₂]⟩
  refine ⟨φ, isStronglyExtendableColoring_iff.mpr ⟨hφ_part, ⟨φ₀, haug₀⟩, fun ψ haugψ ↦ ?_⟩⟩
  have hA₀ψ : A₀ ⊆ ψ 0 := by
    simpa [φ] using haugψ.subset (by simp : (0 : Fin 3) ∈ ({0, 2} : Set _))
  have hA₂ψ : A₂ ⊆ ψ 2 := by
    simpa [φ] using haugψ.subset (by simp : (2 : Fin 3) ∈ ({0, 2} : Set _))
  let F₀ := (ℋ.list 1).filter fun y ↦ ∃ x ∈ A₀ ∪ A₂, ℋ.graph.Adj x y
  let F₁ := (ℋ.list 1).filter fun y ↦ ∃ x ∈ ψ 0 \ A₀, ℋ.graph.Adj x y
  let F₂ := (ℋ.list 1).filter fun y ↦ ∃ x ∈ ψ 2 \ A₂, ℋ.graph.Adj x y
  have hF₀_le : F₀.card ≤ p := by convert hblock
  have hF₁_le : F₁.card ≤ g 0 - p := by
    have hcard := card_matched_to_subset_le ℋ
      (by rw [pathGraph_adj]; decide : (pathGraph 3).Adj 0 1)
      (ψ 0 \ A₀) (Finset.sdiff_subset.trans (haugψ.partialColoring.subset 0))
    rwa [Finset.card_sdiff_of_subset hA₀ψ, haugψ.partialColoring.card_eq (by simp), hA₀c] at hcard
  have hF₂_le : F₂.card ≤ g 2 - p := by
    have hcard := card_matched_to_subset_le ℋ
      (by rw [pathGraph_adj]; decide : (pathGraph 3).Adj 2 1)
      (ψ 2 \ A₂) (Finset.sdiff_subset.trans (haugψ.partialColoring.subset 2))
    rwa [Finset.card_sdiff_of_subset hA₂ψ, haugψ.partialColoring.card_eq (by simp), hA₂c] at hcard
  let rem := (ℋ.list 1) \ (F₀ ∪ F₁ ∪ F₂)
  have hrem_ge : g 1 ≤ rem.card := by
    have hrem_eq : rem.card = f 1 - (F₀ ∪ F₁ ∪ F₂).card := by
      dsimp only [rem]
      rw [Finset.card_sdiff_of_subset (Finset.union_subset
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _)), hf 1]
    have hU := (Finset.card_union_le (F₀ ∪ F₁) F₂).trans
      (Nat.add_le_add_right (Finset.card_union_le F₀ F₁) _)
    omega
  obtain ⟨S₁, hS₁rem, hS₁card⟩ := Finset.exists_subset_card_eq hrem_ge
  have hS₁list : S₁ ⊆ ℋ.list 1 := hS₁rem.trans Finset.sdiff_subset
  let χ : Fin 3 → Finset C := fun i ↦ if i = 1 then S₁ else ψ i
  refine ⟨χ, DpCover.isVertexColoring_iff.mpr ⟨fun i ↦ ?_, fun i ↦ ?_,
      fun u v huv x hx y hy ↦ ?_⟩, fun i hi ↦ by rcases hi with rfl | rfl <;> simp [χ]⟩
  · fin_cases i
    exacts [haugψ.partialColoring.subset 0, hS₁list, haugψ.partialColoring.subset 2]
  · fin_cases i
    exacts [haugψ.partialColoring.card_eq (by simp), hS₁card,
      haugψ.partialColoring.card_eq (by simp)]
  · have hnot_mem : ∀ y ∈ S₁,
        (∀ x ∈ ψ 0, ¬ ℋ.graph.Adj x y) ∧ (∀ x ∈ ψ 2, ¬ ℋ.graph.Adj x y) := by
      intro y hy
      have hy_not := (Finset.mem_sdiff.mp (hS₁rem hy)).2
      have hy1 : y ∈ ℋ.list 1 := hS₁list hy
      refine ⟨fun x hx hxy ↦ hy_not ?_, fun x hx hxy ↦ hy_not ?_⟩ <;>
        simp only [F₀, F₁, F₂, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
      · by_cases hxA : x ∈ A₀
        · exact Or.inl (Or.inl ⟨hy1, x, Or.inl hxA, hxy⟩)
        · exact Or.inl (Or.inr ⟨hy1, x, ⟨hx, hxA⟩, hxy⟩)
      · by_cases hxA : x ∈ A₂
        · exact Or.inl (Or.inl ⟨hy1, x, Or.inr hxA, hxy⟩)
        · exact Or.inr ⟨hy1, x, ⟨hx, hxA⟩, hxy⟩
    fin_cases u <;> fin_cases v <;> try exact absurd huv (by decide)
    · exact (hnot_mem y (by simpa [χ] using hy)).1 x (by simpa [χ] using hx)
    · exact fun h ↦ (hnot_mem x (by simpa [χ] using hx)).1 y (by simpa [χ] using hy) h.symm
    · exact fun h ↦ (hnot_mem x (by simpa [χ] using hx)).2 y (by simpa [χ] using hy) h.symm
    · exact (hnot_mem y (by simpa [χ] using hy)).2 x (by simpa [χ] using hx)

/-- Graph isomorphism between `pathGraph 3` and the induced subgraph on an induced 3-path
`v₁ — v₂ — v₃`. -/
noncomputable def pathGraphThreeEquivInduce {V : Type*} {G : SimpleGraph V} {v₁ v₂ v₃ : V}
    (h₁₂ : v₁ ≠ v₂) (h₂₃ : v₂ ≠ v₃) (h₁₃ : v₁ ≠ v₃)
    (hadj₁₂ : G.Adj v₁ v₂) (hadj₂₃ : G.Adj v₂ v₃) (hnadj₁₃ : ¬ G.Adj v₁ v₃) :
    pathGraph 3 ≃g G.induce ({v₁, v₂, v₃} : Set V) := by
  classical
  have hnadj₃₁ : ¬ G.Adj v₃ v₁ := fun h ↦ hnadj₁₃ h.symm
  refine
    { toFun := fun i ↦ if i = 0 then ⟨v₁, by simp⟩ else if i = 1 then ⟨v₂, by simp⟩
        else ⟨v₃, by simp⟩
      invFun := fun u ↦ if u.1 = v₁ then 0 else if u.1 = v₂ then 1 else 2
      left_inv := fun i ↦ by fin_cases i <;> simp [h₁₂.symm, h₁₃.symm, h₂₃.symm]
      right_inv := fun u ↦ by
        rcases u with ⟨x, hx⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | rfl <;> simp [h₁₂.symm, h₁₃.symm, h₂₃.symm]
      map_rel_iff' := fun {a b} ↦ by
        rw [pathGraph_adj]
        fin_cases a <;> fin_cases b <;>
          simp [hadj₁₂, hadj₁₂.symm, hadj₂₃, hadj₂₃.symm, hnadj₁₃, hnadj₃₁] }

@[simp] theorem pathGraphThreeEquivInduce_zero {V : Type*} {G : SimpleGraph V} {v₁ v₂ v₃ : V}
    (h₁₂ : v₁ ≠ v₂) (h₂₃ : v₂ ≠ v₃) (h₁₃ : v₁ ≠ v₃)
    (hadj₁₂ : G.Adj v₁ v₂) (hadj₂₃ : G.Adj v₂ v₃) (hnadj₁₃ : ¬ G.Adj v₁ v₃) :
    (pathGraphThreeEquivInduce h₁₂ h₂₃ h₁₃ hadj₁₂ hadj₂₃ hnadj₁₃ 0).1 = v₁ := by
  classical simp [pathGraphThreeEquivInduce]

@[simp] theorem pathGraphThreeEquivInduce_one {V : Type*} {G : SimpleGraph V} {v₁ v₂ v₃ : V}
    (h₁₂ : v₁ ≠ v₂) (h₂₃ : v₂ ≠ v₃) (h₁₃ : v₁ ≠ v₃)
    (hadj₁₂ : G.Adj v₁ v₂) (hadj₂₃ : G.Adj v₂ v₃) (hnadj₁₃ : ¬ G.Adj v₁ v₃) :
    (pathGraphThreeEquivInduce h₁₂ h₂₃ h₁₃ hadj₁₂ hadj₂₃ hnadj₁₃ 1).1 = v₂ := by
  classical simp [pathGraphThreeEquivInduce]

@[simp] theorem pathGraphThreeEquivInduce_two {V : Type*} {G : SimpleGraph V} {v₁ v₂ v₃ : V}
    (h₁₂ : v₁ ≠ v₂) (h₂₃ : v₂ ≠ v₃) (h₁₃ : v₁ ≠ v₃)
    (hadj₁₂ : G.Adj v₁ v₂) (hadj₂₃ : G.Adj v₂ v₃) (hnadj₁₃ : ¬ G.Adj v₁ v₃) :
    (pathGraphThreeEquivInduce h₁₂ h₂₃ h₁₃ hadj₁₂ hadj₂₃ hnadj₁₃ 2).1 = v₃ := by
  classical simp [pathGraphThreeEquivInduce]

/-- Lift of Lemma 2.6 to any induced 3-path `v₁ — v₂ — v₃` in `G`. -/
theorem stronglyExtendable_induce_threePath {V : Type*} {G : SimpleGraph V} {v₁ v₂ v₃ : V}
    (h₁₂ : v₁ ≠ v₂) (h₂₃ : v₂ ≠ v₃) (h₁₃ : v₁ ≠ v₃)
    (hadj₁₂ : G.Adj v₁ v₂) (hadj₂₃ : G.Adj v₂ v₃) (hnadj₁₃ : ¬ G.Adj v₁ v₃)
    {f g h : V → ℕ} {p : ℕ}
    (hh1 : h v₁ = p) (hh2 : h v₂ = 0) (hh3 : h v₃ = p)
    (hp1 : p ≤ g v₁) (hp3 : p ≤ g v₃)
    (hgf : ∀ v ∈ ({v₁, v₂, v₃} : Set V), g v ≤ f v)
    (hsumf : f v₂ + p ≤ f v₁ + f v₃) (hsumg : g v₁ + g v₂ + g v₃ ≤ f v₂ + p) :
    StronglyExtendable (G.induce ({v₁, v₂, v₃} : Set V)) (Subtype.val ⁻¹' ({v₁, v₃} : Set V))
      (fun u ↦ f u.1) (fun u ↦ g u.1) (fun u ↦ h u.1) := by
  let e := pathGraphThreeEquivInduce h₁₂ h₂₃ h₁₃ hadj₁₂ hadj₂₃ hnadj₁₃
  have hSE := stronglyExtendable_threePath
    (f := fun i ↦ f (e i).1) (g := fun i ↦ g (e i).1) (h := fun i ↦ h (e i).1)
    hh1 hh2 hh3 hp1 hp3 (fun i ↦ hgf (e i).1 (e i).2) hsumf hsumg
  have hpre : e ⁻¹' (Subtype.val ⁻¹' ({v₁, v₃} : Set V)) = ({0, 2} : Set (Fin 3)) := by
    ext i
    fin_cases i <;> simp [e, h₂₃, h₁₂.symm]
  exact (Iso.stronglyExtendable_iff e).mp (hpre ▸ hSE)

end Lemma26

/-! ### Corollary 2.7: Reducing Along an Induced 3-Path -/

section Corollary27

/-- Reduced list sizes on `G` for Corollary 2.7: subtracts `k` at `v₂` and
`k * |N_G[v] ∩ {v₁, v₃}|` at `v ≠ v₂`. -/
noncomputable def threePathReduceListSize {V : Type*} (G : SimpleGraph V) (v₁ v₂ v₃ : V)
    (k : ℕ) (f : V → ℕ) (v : V) : ℕ := by
  classical
  exact if v = v₂ then f v - k
    else f v - k * ((if v = v₁ ∨ G.Adj v v₁ then 1 else 0) +
      (if v = v₃ ∨ G.Adj v v₃ then 1 else 0))

theorem threePathReduceListSize_def {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v₁ v₂ v₃ : V) (k : ℕ) (f : V → ℕ) (v : V) :
    threePathReduceListSize G v₁ v₂ v₃ k f v =
      if v = v₂ then f v - k
      else f v - k * ((if v = v₁ ∨ G.Adj v v₁ then 1 else 0) +
        (if v = v₃ ∨ G.Adj v v₃ then 1 else 0)) := by
  classical
  by_cases h2 : v = v₂ <;> by_cases h1 : v = v₁ ∨ G.Adj v v₁ <;>
    by_cases h3 : v = v₃ ∨ G.Adj v v₃ <;> simp [threePathReduceListSize, h2, h1, h3]

@[simp] theorem threePathReduceListSize_mid {V : Type*} {G : SimpleGraph V} {v₁ v₂ v₃ : V}
    {k : ℕ} {f : V → ℕ} : threePathReduceListSize G v₁ v₂ v₃ k f v₂ = f v₂ - k := by
  classical simp [threePathReduceListSize]

@[simp] theorem threePathReduceListSize_left {V : Type*} {G : SimpleGraph V} {v₁ v₂ v₃ : V}
    (h₁₂ : v₁ ≠ v₂) (h₁₃ : v₁ ≠ v₃) (hnadj₁₃ : ¬ G.Adj v₁ v₃) {k : ℕ} {f : V → ℕ} :
    threePathReduceListSize G v₁ v₂ v₃ k f v₁ = f v₁ - k := by
  classical simp [threePathReduceListSize, h₁₂, h₁₃, hnadj₁₃]

@[simp] theorem threePathReduceListSize_right {V : Type*} {G : SimpleGraph V} {v₁ v₂ v₃ : V}
    (h₃₂ : v₃ ≠ v₂) (h₃₁ : v₃ ≠ v₁) (hnadj₃₁ : ¬ G.Adj v₃ v₁) {k : ℕ} {f : V → ℕ} :
    threePathReduceListSize G v₁ v₂ v₃ k f v₃ = f v₃ - k := by
  classical simp [threePathReduceListSize, h₃₂, h₃₁, hnadj₃₁]

theorem threePathReduceListSize_of_ne_mid {V : Type*} {G : SimpleGraph V} {v₁ v₂ v₃ : V}
    {k : ℕ} {f : V → ℕ} {v : V} (hv : v ≠ v₂) [Decidable (v = v₁ ∨ G.Adj v v₁)]
    [Decidable (v = v₃ ∨ G.Adj v v₃)] :
    threePathReduceListSize G v₁ v₂ v₃ k f v =
      f v - k * ((if v = v₁ ∨ G.Adj v v₁ then 1 else 0) +
        (if v = v₃ ∨ G.Adj v v₃ then 1 else 0)) := by
  classical
  by_cases h1 : v = v₁ ∨ G.Adj v v₁ <;> by_cases h3 : v = v₃ ∨ G.Adj v v₃ <;>
    simp [threePathReduceListSize, hv, h1, h3]

/-- Reduced target multiplicities on `G` for Corollary 2.7: subtracts `k` at
`v₁` and `v₃` and leaves `g` unchanged elsewhere. -/
noncomputable def threePathReduceTargetSize {V : Type*} (v₁ v₃ : V) (k : ℕ)
    (g : V → ℕ) (v : V) : ℕ := by
  classical exact if v = v₁ ∨ v = v₃ then g v - k else g v

theorem threePathReduceTargetSize_def {V : Type*} [DecidableEq V] (v₁ v₃ : V) (k : ℕ)
    (g : V → ℕ) (v : V) :
    threePathReduceTargetSize v₁ v₃ k g v = if v = v₁ ∨ v = v₃ then g v - k else g v := by
  classical by_cases h : v = v₁ ∨ v = v₃ <;> simp [threePathReduceTargetSize, h]

@[simp] theorem threePathReduceTargetSize_left {V : Type*} (v₁ v₃ : V) (k : ℕ) (g : V → ℕ) :
    threePathReduceTargetSize v₁ v₃ k g v₁ = g v₁ - k := by
  classical simp [threePathReduceTargetSize]

@[simp] theorem threePathReduceTargetSize_right {V : Type*} (v₁ v₃ : V) (k : ℕ) (g : V → ℕ) :
    threePathReduceTargetSize v₁ v₃ k g v₃ = g v₃ - k := by
  classical simp [threePathReduceTargetSize]

@[simp] theorem threePathReduceTargetSize_of_ne {V : Type*} {v₁ v₃ : V} {k : ℕ}
    {g : V → ℕ} {v : V} (hv₁ : v ≠ v₁) (hv₃ : v ≠ v₃) :
    threePathReduceTargetSize v₁ v₃ k g v = g v := by
  classical simp [threePathReduceTargetSize, hv₁, hv₃]

/-- Corollary 2.7: if `v₁ — v₂ — v₃` is an induced 3-path in `G`, `k ≤ g v₁`,
`k ≤ g v₃`, `g ≤ f`, `f v₂ + k ≤ f v₁ + f v₃`, and `G` is `(f', g')`-DP-colorable for the reduced
sizes, then `G` is `(f, g)`-DP-colorable. -/
theorem isMultiDpColorable_of_threePath_reduce {V : Type*} [Finite V] {G : SimpleGraph V}
    {v₁ v₂ v₃ : V} (h₁₂ : v₁ ≠ v₂) (h₂₃ : v₂ ≠ v₃) (h₁₃ : v₁ ≠ v₃)
    (hadj₁₂ : G.Adj v₁ v₂) (hadj₂₃ : G.Adj v₂ v₃) (hnadj₁₃ : ¬ G.Adj v₁ v₃)
    {k : ℕ} {f g : V → ℕ} (hk₁ : k ≤ g v₁) (hk₃ : k ≤ g v₃) (hgf : ∀ v, g v ≤ f v)
    (hsumf : f v₂ + k ≤ f v₁ + f v₃)
    (hred : G.IsMultiDpColorable (threePathReduceListSize G v₁ v₂ v₃ k f)
      (threePathReduceTargetSize v₁ v₃ k g)) :
    G.IsMultiDpColorable f g := by
  classical
  have := Fintype.ofFinite V
  intro C ℋ hf
  let e := pathGraphThreeEquivInduce h₁₂ h₂₃ h₁₃ hadj₁₂ hadj₂₃ hnadj₁₃
  let ℋ₃ := (ℋ.induce ({v₁, v₂, v₃} : Set V)).comapIso e
  have hc0 : (ℋ₃.list 0).card = f v₁ := by
    rw [DpCover.comapIso_list, DpCover.card_induce_list, pathGraphThreeEquivInduce_zero, hf v₁]
  have hc1 : (ℋ₃.list 1).card = f v₂ := by
    rw [DpCover.comapIso_list, DpCover.card_induce_list, pathGraphThreeEquivInduce_one, hf v₂]
  have hc2 : (ℋ₃.list 2).card = f v₃ := by
    rw [DpCover.comapIso_list, DpCover.card_induce_list, pathGraphThreeEquivInduce_two, hf v₃]
  obtain ⟨B₁, B₃, hB₁sub, hB₃sub, hB₁c, hB₃c, hblock⟩ :=
    threePath_exists_common_blocked_le k ℋ₃ (f v₁) (f v₂) (f v₃)
      hc0 hc1 hc2 (hk₁.trans (hgf v₁)) (hk₃.trans (hgf v₃)) hsumf
  let A₁ : Finset C := B₁.map ⟨fun x ↦ x.1, Subtype.val_injective⟩
  let A₃ : Finset C := B₃.map ⟨fun x ↦ x.1, Subtype.val_injective⟩
  have hA₁sub : A₁ ⊆ ℋ.list v₁ := fun c hc ↦
    let ⟨_, hx, h⟩ := Finset.mem_map.mp hc; h ▸ DpCover.mem_induce_list_iff.mp (hB₁sub hx)
  have hA₃sub : A₃ ⊆ ℋ.list v₃ := fun c hc ↦
    let ⟨_, hx, h⟩ := Finset.mem_map.mp hc; h ▸ DpCover.mem_induce_list_iff.mp (hB₃sub hx)
  have hA₁c : A₁.card = k := (Finset.card_map _).trans hB₁c
  have hA₃c : A₃.card = k := (Finset.card_map _).trans hB₃c
  let A : V → Finset C := fun v ↦ if v = v₁ then A₁ else if v = v₃ then A₃ else ∅
  have hAsub : ∀ v, A v ⊆ ℋ.list v := fun v ↦ by
    dsimp only [A]; split_ifs with h1 h3
    exacts [h1 ▸ hA₁sub, h3 ▸ hA₃sub, Finset.empty_subset _]
  let K := crossBlockSet ℋ A
  let ℋ' := ℋ.subcover K
  have hf' : ∀ v : V, threePathReduceListSize G v₁ v₂ v₃ k f v ≤ (ℋ'.list v).card := by
    intro v
    by_cases hv₂ : v = v₂
    · subst v
      rw [threePathReduceListSize_mid]
      have hbij : (ℋ'.list v₂).card = ((ℋ.list v₂).filter (· ∉ K)).card :=
        Finset.card_bij (fun y _ ↦ y.1)
          (fun y hy ↦ Finset.mem_filter.mpr ⟨DpCover.mem_subcover_list_iff.mp hy, y.2⟩)
          (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun c hc ↦ let hc' := Finset.mem_filter.mp hc
            ⟨⟨c, hc'.2⟩, DpCover.mem_subcover_list_iff.mpr hc'.1, rfl⟩)
      have hsum := Finset.card_filter_add_card_filter_not (s := ℋ.list v₂) (p := (· ∈ K))
      let M₂ := (ℋ.list v₂).filter fun y ↦ ∃ x ∈ A₁ ∪ A₃, ℋ.graph.Adj x y
      have hK_sub : (ℋ.list v₂).filter (· ∈ K) ⊆ M₂ := by
        intro y hy
        rcases Finset.mem_filter.mp hy with ⟨hy2, hyK⟩
        have hpart : ℋ.partOf y = v₂ := DpCover.partOf_eq_iff.mpr hy2
        rcases mem_crossBlockSet_iff.mp hyK with hyA | ⟨u, _, x, hxA, hxy⟩
        · simp [A, hpart, h₁₂.symm, h₂₃] at hyA
        · refine Finset.mem_filter.mpr ⟨hy2, x, ?_, hxy⟩
          dsimp only [A] at hxA; split_ifs at hxA
          exacts [Finset.mem_union_left _ hxA, Finset.mem_union_right _ hxA,
            (Finset.notMem_empty _ hxA).elim]
      have hM₂_eq : M₂.card = ((ℋ₃.list 1).filter fun y ↦
          ∃ x ∈ B₁ ∪ B₃, ℋ₃.graph.Adj x y).card := by
        refine Finset.card_bij
          (fun y hy ↦ ⟨y, v₂, by simp, (Finset.mem_filter.mp hy).1⟩)
          (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun y hy ↦ ?_)
        · rcases Finset.mem_filter.mp hy with ⟨hy2, x, hxA, hxy⟩
          refine Finset.mem_filter.mpr ⟨DpCover.mem_induce_list_iff.mpr hy2, ?_⟩
          rcases Finset.mem_union.mp hxA with hx1 | hx3
          · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx1
            exact ⟨b, Finset.mem_union_left _ hb, hxy⟩
          · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hx3
            exact ⟨b, Finset.mem_union_right _ hb, hxy⟩
        · rcases Finset.mem_filter.mp hy with ⟨hy2, x, hxB, hxy⟩
          refine ⟨y.1, Finset.mem_filter.mpr ⟨DpCover.mem_induce_list_iff.mp hy2, x.1, ?_, hxy⟩,
            Subtype.ext rfl⟩
          rcases Finset.mem_union.mp hxB with hx1 | hx3
          exacts [Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x, hx1, rfl⟩),
            Finset.mem_union_right _ (Finset.mem_map.mpr ⟨x, hx3, rfl⟩)]
      have hK_le : ((ℋ.list v₂).filter (· ∈ K)).card ≤ k :=
        (Finset.card_le_card hK_sub).trans (hM₂_eq.le.trans (by convert hblock))
      rw [hf v₂] at hsum; rw [hbij]; omega
    · have hcard := card_subcover_crossBlockSet_on_ge ℋ A hAsub ({v₁, v₃} : Set V)
        (fun u hu ↦ by simp [A, show u ≠ v₁ from fun h ↦ hu (h ▸ Set.mem_insert _ _),
          show u ≠ v₃ from fun h ↦ hu (h ▸ Set.mem_insert_of_mem _ (Set.mem_singleton _))]) v
      rw [hf v] at hcard; rw [threePathReduceListSize_of_ne_mid hv₂]
      refine le_trans (Nat.sub_le_sub_left ?_ (f v)) hcard
      have hself : (if v ∈ ({v₁, v₃} : Set V) then (A v).card else 0) ≤
          k * ((if v = v₁ then 1 else 0) + (if v = v₃ then 1 else 0)) := by
        by_cases h1 : v = v₁
        · subst h1; simp [A, h₁₃, hA₁c]
        · by_cases h3 : v = v₃
          · subst h3; simp [A, h₁₃.symm, hA₃c]
          · simp [h1, h3]
      let S := (G.neighborFinset v).filter (· ∈ ({v₁, v₃} : Set V))
      have hScard : S.card ≤ (if G.Adj v v₁ then 1 else 0) + (if G.Adj v v₃ then 1 else 0) := by
        refine (Finset.card_le_card (t := (if G.Adj v v₁ then {v₁} else ∅) ∪
            (if G.Adj v v₃ then {v₃} else ∅)) fun u hu ↦ ?_).trans ?_
        · rcases Finset.mem_filter.mp hu with ⟨hadj, rfl | rfl⟩ <;>
            simp [(mem_neighborFinset G v _).mp hadj]
        · refine (Finset.card_union_le _ _).trans ?_
          by_cases h1 : G.Adj v v₁ <;> by_cases h3 : G.Adj v v₃ <;> simp [h1, h3]
      have hnbr : ∑ u ∈ S, (A u).card ≤
          k * ((if G.Adj v v₁ then 1 else 0) + (if G.Adj v v₃ then 1 else 0)) := by
        have hle_k : ∀ u ∈ S, (A u).card ≤ k := fun u _ ↦ by
          dsimp only [A]; split_ifs; exacts [hA₁c.le, hA₃c.le, Nat.zero_le k]
        refine (Finset.sum_le_sum hle_k).trans ?_
        rw [Finset.sum_const, smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_left k hScard
      have hsum_ite : ∀ w : V, (if v = w then 1 else 0) + (if G.Adj v w then 1 else 0) =
          if v = w ∨ G.Adj v w then 1 else 0 := fun w ↦ by
        by_cases h1 : v = w
        · simp [h1]
        · by_cases h2 : G.Adj v w <;> simp [h1, h2]
      have hm : k * ((if v = v₁ then 1 else 0) + (if v = v₃ then 1 else 0)) +
          k * ((if G.Adj v v₁ then 1 else 0) + (if G.Adj v v₃ then 1 else 0)) =
          k * ((if v = v₁ ∨ G.Adj v v₁ then 1 else 0) +
            (if v = v₃ ∨ G.Adj v v₃ then 1 else 0)) := by
        rw [← Nat.mul_add, ← hsum_ite v₁, ← hsum_ite v₃]; ring
      exact (Nat.add_le_add hself hnbr).trans_eq hm
  have hcol' : ℋ'.IsColorable (threePathReduceTargetSize v₁ v₃ k g) :=
    (hred.mono_left hf') ℋ' (fun _ ↦ rfl)
  obtain ⟨ψ', hψ'⟩ := DpCover.isColorable_iff_exists_isVertexColoring.mp hcol'
  let lift : V → Finset C := fun v ↦ (ψ' v).map ⟨Subtype.val, Subtype.val_injective⟩
  let φ : V → Finset C := fun v ↦ A v ∪ lift v
  have hdisj : ∀ v, Disjoint (A v) (lift v) := fun v ↦ Finset.disjoint_left.mpr fun c hcA hcl ↦ by
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hcl
    have hpart : ℋ.partOf y.1 = v := DpCover.partOf_eq_iff.mpr (hAsub v hcA)
    exact y.2 (mem_crossBlockSet_iff.mpr (Or.inl (hpart ▸ hcA)))
  have hAu : ∀ {u x}, x ∈ A u → u = v₁ ∨ u = v₃ := fun {u x} hx ↦ by
    dsimp only [A] at hx; split_ifs at hx with h1 h3
    exacts [Or.inl h1, Or.inr h3, (Finset.notMem_empty _ hx).elim]
  have hpart_mem : ∀ {w y'}, y' ∈ ψ' w → ℋ.partOf y'.1 = w := fun hy' ↦
    DpCover.partOf_eq_iff.mpr (DpCover.mem_subcover_list_iff.mp (hψ'.1 _ hy'))
  refine DpCover.IsVertexColoring.toIsColorable (φ := φ)
    (DpCover.isVertexColoring_iff.mpr ⟨fun v ↦ Finset.union_subset (hAsub v) fun c hc ↦ ?_,
      fun v ↦ ?_, fun u v huv x hx y hy ↦ ?_⟩)
  · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hc
    exact DpCover.mem_subcover_list_iff.mp (hψ'.1 v hy)
  · rw [Finset.card_union_of_disjoint (hdisj v)]
    simp only [lift, Finset.card_map, hψ'.2.1 v]
    by_cases h1 : v = v₁
    · subst h1; simp [A, hA₁c, Nat.add_sub_cancel' hk₁]
    · by_cases h3 : v = v₃
      · subst h3; simp [A, h₁₃.symm, hA₃c, Nat.add_sub_cancel' hk₃]
      · simp [A, h1, h3]
  · rcases Finset.mem_union.mp hx with hxA | hxL <;> rcases Finset.mem_union.mp hy with hyA | hyL
    · rcases hAu hxA with rfl | rfl <;> rcases hAu hyA with rfl | rfl
      · exact absurd huv (G.loopless.irrefl _)
      · exact absurd huv hnadj₁₃
      · exact absurd huv.symm hnadj₁₃
      · exact absurd huv (G.loopless.irrefl _)
    · obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hyL
      exact fun hadj ↦ y'.2 (mem_crossBlockSet_iff.mpr (Or.inr
        ⟨u, hpart_mem hy' ▸ huv.ne.symm, x, hxA, hadj⟩))
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hxL
      exact fun hadj ↦ x'.2 (mem_crossBlockSet_iff.mpr (Or.inr
        ⟨v, hpart_mem hx' ▸ huv.ne, y, hyA, hadj.symm⟩))
    · obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hxL
      obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hyL
      exact hψ'.2.2 huv x' hx' y' hy'

end Corollary27

/-! ### Corollary 2.8: `(a - 2b, 2b, a - 2b)` and `(a - 2b, a - b, a - 2b)` 3-Paths -/

section Corollary28

/-- Unified `(a, b)` Corollary 2.8, part 1: for `7 * b ≤ 2 * a`,
`(![a - 2 * b, 2 * b, a - 2 * b], ![b, 0, b])` is strongly `![b, b, b]`-extendable from `{0, 2}`
to `pathGraph 3`. -/
theorem stronglyExtendable_threePath_mid_two {a b : ℕ} (hab : 7 * b ≤ 2 * a) :
    StronglyExtendable (pathGraph 3) ({0, 2} : Set (Fin 3))
      ![a - 2 * b, 2 * b, a - 2 * b] ![b, b, b] ![b, 0, b] :=
  stronglyExtendable_threePath (p := b) rfl rfl rfl le_rfl le_rfl
    (fun i ↦ by fin_cases i <;> simp <;> omega) (by simp; omega) (by simp; omega)

/-- Unified `(a, b)` Corollary 2.8, part 2: for `7 * b ≤ 2 * a`,
`(![a - 2 * b, a - b, a - 2 * b], ![b / 2, 0, b / 2])` is strongly `![b, b, b]`-extendable from
`{0, 2}` to `pathGraph 3`. -/
theorem stronglyExtendable_threePath_mid_one {a b : ℕ} (hab : 7 * b ≤ 2 * a) :
    StronglyExtendable (pathGraph 3) ({0, 2} : Set (Fin 3))
      ![a - 2 * b, a - b, a - 2 * b] ![b, b, b] ![b / 2, 0, b / 2] :=
  stronglyExtendable_threePath (p := b / 2) rfl rfl rfl (Nat.div_le_self b 2)
    (Nat.div_le_self b 2) (fun i ↦ by fin_cases i <;> simp <;> omega)
    (by simp; omega) (by simp; omega)

/-- Induced 3-path lift of `stronglyExtendable_threePath_mid_two` for `7 * b ≤ 2 * a`. -/
theorem stronglyExtendable_induce_threePath_mid_two {V : Type*} {G : SimpleGraph V}
    {v₁ v₂ v₃ : V} (h₁₂ : v₁ ≠ v₂) (h₂₃ : v₂ ≠ v₃) (h₁₃ : v₁ ≠ v₃)
    (hadj₁₂ : G.Adj v₁ v₂) (hadj₂₃ : G.Adj v₂ v₃) (hnadj₁₃ : ¬ G.Adj v₁ v₃)
    {a b : ℕ} (hab : 7 * b ≤ 2 * a) {f g h : V → ℕ}
    (hf1 : f v₁ = a - 2 * b) (hf2 : f v₂ = 2 * b) (hf3 : f v₃ = a - 2 * b)
    (hg1 : g v₁ = b) (hg2 : g v₂ = b) (hg3 : g v₃ = b)
    (hh1 : h v₁ = b) (hh2 : h v₂ = 0) (hh3 : h v₃ = b) :
    StronglyExtendable (G.induce ({v₁, v₂, v₃} : Set V)) (Subtype.val ⁻¹' ({v₁, v₃} : Set V))
      (fun u ↦ f u.1) (fun u ↦ g u.1) (fun u ↦ h u.1) :=
  stronglyExtendable_induce_threePath h₁₂ h₂₃ h₁₃ hadj₁₂ hadj₂₃ hnadj₁₃
    hh1 hh2 hh3 (by omega) (by omega)
    (fun v hv ↦ by
      rcases hv with rfl | rfl | rfl <;> simp_all <;> omega)
    (by omega) (by omega)

/-- Induced 3-path lift of `stronglyExtendable_threePath_mid_one` for `7 * b ≤ 2 * a`. -/
theorem stronglyExtendable_induce_threePath_mid_one {V : Type*} {G : SimpleGraph V}
    {v₁ v₂ v₃ : V} (h₁₂ : v₁ ≠ v₂) (h₂₃ : v₂ ≠ v₃) (h₁₃ : v₁ ≠ v₃)
    (hadj₁₂ : G.Adj v₁ v₂) (hadj₂₃ : G.Adj v₂ v₃) (hnadj₁₃ : ¬ G.Adj v₁ v₃)
    {a b : ℕ} (hab : 7 * b ≤ 2 * a) {f g h : V → ℕ}
    (hf1 : f v₁ = a - 2 * b) (hf2 : f v₂ = a - b) (hf3 : f v₃ = a - 2 * b)
    (hg1 : g v₁ = b) (hg2 : g v₂ = b) (hg3 : g v₃ = b)
    (hh1 : h v₁ = b / 2) (hh2 : h v₂ = 0) (hh3 : h v₃ = b / 2) :
    StronglyExtendable (G.induce ({v₁, v₂, v₃} : Set V)) (Subtype.val ⁻¹' ({v₁, v₃} : Set V))
      (fun u ↦ f u.1) (fun u ↦ g u.1) (fun u ↦ h u.1) :=
  stronglyExtendable_induce_threePath h₁₂ h₂₃ h₁₃ hadj₁₂ hadj₂₃ hnadj₁₃
    hh1 hh2 hh3 (by omega) (by omega)
    (fun v hv ↦ by
      rcases hv with rfl | rfl | rfl <;> simp_all <;> omega)
    (by omega) (by omega)

/-- Exact Corollary 2.8, part 1: on `pathGraph 3`,
`(![3 * m, 4 * m, 3 * m], ![2 * m, 0, 2 * m])` is strongly `![2 * m, 2 * m, 2 * m]`-extendable
from `{0, 2}`. -/
theorem stronglyExtendable_threePath_3m4m3m (m : ℕ) :
    StronglyExtendable (pathGraph 3) ({0, 2} : Set (Fin 3))
      ![3 * m, 4 * m, 3 * m] ![2 * m, 2 * m, 2 * m] ![2 * m, 0, 2 * m] := by
  have hf : (![3 * m, 4 * m, 3 * m] : Fin 3 → ℕ) =
      ![7 * m - 2 * (2 * m), 2 * (2 * m), 7 * m - 2 * (2 * m)] := by
    funext i; fin_cases i <;> simp <;> omega
  rw [hf]
  exact stronglyExtendable_threePath_mid_two (a := 7 * m) (b := 2 * m) (by omega)

/-- Exact Corollary 2.8, part 2: on `pathGraph 3`,
`(![3 * m, 5 * m, 3 * m], ![m, 0, m])` is strongly `![2 * m, 2 * m, 2 * m]`-extendable from
`{0, 2}`. -/
theorem stronglyExtendable_threePath_3m5m3m (m : ℕ) :
    StronglyExtendable (pathGraph 3) ({0, 2} : Set (Fin 3))
      ![3 * m, 5 * m, 3 * m] ![2 * m, 2 * m, 2 * m] ![m, 0, m] := by
  have hf : (![3 * m, 5 * m, 3 * m] : Fin 3 → ℕ) =
      ![7 * m - 2 * (2 * m), 7 * m - 2 * m, 7 * m - 2 * (2 * m)] := by
    funext i; fin_cases i <;> simp <;> omega
  have hh : (![m, 0, m] : Fin 3 → ℕ) = ![2 * m / 2, 0, 2 * m / 2] := by
    funext i; fin_cases i <;> simp
  rw [hf, hh]
  exact stronglyExtendable_threePath_mid_one (a := 7 * m) (b := 2 * m) (by omega)

end Corollary28

end Papers.arxiv_2201_12028
