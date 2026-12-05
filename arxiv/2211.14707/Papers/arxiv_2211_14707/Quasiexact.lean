module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaorong He, Zhongqiang Yang, Dongsheng
   Zhao, "Quasiexact posets and the moderate meet-continuity", arXiv:2211.14707v2,
   https://arxiv.org/abs/2211.14707, DOI: https://doi.org/10.46298/entics.10383. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_14707.Defs

/-!
# Weak Way-Below Relation Between Subsets and Quasiexact Posets (`arXiv:2211.14707v2`)

This module formalizes the Preliminaries recalls and Section 3 ("Quasiexact dcpos") of
Zhaorong He, Zhongqiang Yang, and Dongsheng Zhao, *Quasiexact posets and the moderate
meet-continuity* (ENTICS, 2023; `arXiv:2211.14707v2`), under standard Lean axioms.

## Main declarations

- `lemma_2_1`, `lemma_2_1_bot`, `prop_2_2`, `rudin_lemma`: recalls of basic properties of
  `Order.WeakWayBelow` and exact preorders, plus Rudin's Lemma (`D ∩ F ≠ ∅`).
- `WeakWayBelowSet` ($G \ll_w H$) basic properties: `weakWayBelowSet_singleton_iff`,
  `WeakWayBelowSet.of_setWayBelow`, singleton/upper-closure equivalences, and monotonicity.
- `WeakWayBelowSet.mem_upperClosure_of_singleton`, `FinWeakWayBelow.nonempty`,
  `remark_3_1_subset`, `weakWayBelowSet_singleton_iff_Iic_inter`, `filtered_inter_Iic`:
  basic properties of $\mathrm{fin}_w(x)$ and upward-closure intersections.
- `exists_subset_upperClosure_of_weakWayBelowSet`, `isQuasiexact_iff_exists_filtered`,
  `finBelowWeakWayBelow_eq_image`, `isQuasiexact_iff_finBelowWeakWayBelow`, and
  `isQuasiexact_tfae`: Rudin-lemma selection and equivalent characterizations of quasiexact
  preorders.
- `isDirectedComplete_pi` and `isQuasiexact_pi`: Cartesian products of directed-complete and
  quasiexact preorders.
- `IsQuasiexact.of_isExact`, `IsQuasiexact.of_isWeakDomain`,
  `IsQuasiexact.of_isQuasicontinuous`: inclusions into quasiexact preorders.
-/

public section

namespace Papers.arxiv_2211_14707

open Set Order PaperLib PaperLib.Order

section Preliminaries

/-- Basic properties of the weak way-below relation on a preorder: way-below implies weak
way-below, weak way-below implies the order relation, and weak way-below is downward closed on the
left. -/
theorem lemma_2_1 {P : Type*} [Preorder P] :
    (∀ {x y : P}, Order.WayBelow x y → Order.WeakWayBelow x y) ∧
    (∀ {x y : P}, Order.WeakWayBelow x y → x ≤ y) ∧
    (∀ {x y z : P}, x ≤ y → Order.WeakWayBelow y z → Order.WeakWayBelow x z) :=
  ⟨fun h ↦ h.weakWayBelow, fun h ↦ h.le, fun hxy hyz ↦ hyz.mono_left hxy⟩

/-- In a preorder with a bottom element, `⊥` is weakly way below every element. -/
theorem lemma_2_1_bot {P : Type*} [Preorder P] [OrderBot P] (x : P) :
    Order.WeakWayBelow (⊥ : P) x :=
  Order.bot_weakWayBelow x

/-- A preorder `P` is exact if and only if every `x : P` is the least upper bound of a nonempty
directed subset of `Order.weakWayBelowIio x`. -/
theorem prop_2_2 {P : Type*} [Preorder P] :
    Order.IsExact P ↔
      ∀ x : P, ∃ D : Set P, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧
        D ⊆ Order.weakWayBelowIio x ∧ IsLUB D x :=
  Order.isExact_iff_exists_directedOn_subset_weakWayBelowIio

end Preliminaries

section WeakWayBelowSet

variable {P : Type*} [Preorder P]

/-- For singletons `{y}` and `{x}`, `WeakWayBelowSet {y} {x}` coincides with
`Order.WeakWayBelow y x`. -/
theorem weakWayBelowSet_singleton_iff {y x : P} :
    WeakWayBelowSet ({y} : Set P) {x} ↔ Order.WeakWayBelow y x := by
  simp only [weakWayBelowSet_iff, weakWayBelow_iff, mem_singleton_iff, forall_eq,
    upperClosure_singleton, UpperSet.coe_Ici, mem_Ici]

/-- If `G` is way below `H`, then `G` is weakly way below `H`. -/
theorem WeakWayBelowSet.of_setWayBelow {G H : Set P} (h : Order.SetWayBelow G H) :
    WeakWayBelowSet G H :=
  fun _ hDne hDdir u huH hDlub ↦ h u hDne hDdir hDlub ⟨u, huH, le_rfl⟩

/-- `WeakWayBelowSet G H` holds if and only if `WeakWayBelowSet G {x}` holds for every `x ∈ H`. -/
theorem weakWayBelowSet_iff_forall_singleton {G H : Set P} :
    WeakWayBelowSet G H ↔ ∀ x ∈ H, WeakWayBelowSet G {x} := by
  refine ⟨fun h x hxH D hDne hDdir u hu hDlub ↦ ?_, fun h D hDne hDdir u huH hDlub ↦ ?_⟩
  · exact h hDne hDdir u ((mem_singleton_iff.mp hu).symm ▸ hxH) hDlub
  · exact h u huH hDne hDdir u (mem_singleton u) hDlub

/-- `WeakWayBelowSet` is monotone in its left argument. -/
theorem WeakWayBelowSet.mono_left {G G' H : Set P} (h : WeakWayBelowSet G H) (hGG' : G ⊆ G') :
    WeakWayBelowSet G' H :=
  fun _ hDne hDdir u huH hDlub ↦
    let ⟨d, hdD, hdG⟩ := h hDne hDdir u huH hDlub
    ⟨d, hdD, upperClosure_anti hGG' hdG⟩

/-- `WeakWayBelowSet` is antitone in its right argument. -/
theorem WeakWayBelowSet.mono_right {G H H' : Set P} (h : WeakWayBelowSet G H) (hH'H : H' ⊆ H) :
    WeakWayBelowSet G H' :=
  fun _ hDne hDdir u huH' hDlub ↦ h hDne hDdir u (hH'H huH') hDlub

/-- Replacing `G` by its upward closure `↑G` leaves `WeakWayBelowSet G H` unchanged. -/
theorem weakWayBelowSet_upperClosure_left_iff {G H : Set P} :
    WeakWayBelowSet (upperClosure G : Set P) H ↔ WeakWayBelowSet G H := by
  refine ⟨fun h D hDne hDdir u huH hDlub ↦ ?_,
    fun h ↦ WeakWayBelowSet.mono_left h subset_upperClosure⟩
  obtain ⟨d, hdD, hd⟩ := h hDne hDdir u huH hDlub
  obtain ⟨y, hy, hyd⟩ := mem_upperClosure.mp hd
  obtain ⟨g, hgG, hgy⟩ := mem_upperClosure.mp hy
  exact ⟨d, hdD, mem_upperClosure.mpr ⟨g, hgG, hgy.trans hyd⟩⟩

end WeakWayBelowSet

section QuasiexactDefs

variable {P : Type*} [Preorder P]

/-- If `WeakWayBelowSet F {x}`, then `x` lies in the upward closure `↑F`. -/
theorem WeakWayBelowSet.mem_upperClosure_of_singleton {F : Set P} {x : P}
    (h : WeakWayBelowSet F {x}) : x ∈ (upperClosure F : Set P) := by
  obtain ⟨d, hd, hdF⟩ :=
    (weakWayBelowSet_iff.mp h) (singleton_nonempty x) (directedOn_singleton x) x
      (mem_singleton x) isLUB_singleton
  rwa [mem_singleton_iff.mp hd] at hdF

/-- Every member `F ∈ finWeakWayBelow x` is nonempty. -/
theorem FinWeakWayBelow.nonempty {F : Set P} {x : P} (hF : F ∈ finWeakWayBelow x) : F.Nonempty := by
  obtain ⟨y, hyF, _⟩ := mem_upperClosure.mp hF.2.mem_upperClosure_of_singleton
  exact ⟨y, hyF⟩

end QuasiexactDefs

section QuasiexactProps

variable {P : Type*} [Preorder P]

/-- For any `x : P` and any subcollection `ℱ ⊆ finWeakWayBelow x`, the upward cone `Set.Ici x`
is contained in `⋂ F ∈ ℱ, ↑F`. -/
theorem remark_3_1_subset (x : P) (ℱ : Set (Set P)) (hℱ : ℱ ⊆ finWeakWayBelow x) :
    Set.Ici x ⊆ ⋂ F ∈ ℱ, (upperClosure F : Set P) := by
  intro y hy
  simp only [mem_iInter]
  intro F hF
  exact (upperClosure F).upper hy (hℱ hF).2.mem_upperClosure_of_singleton

/-- `WeakWayBelowSet F {x}` holds if and only if `WeakWayBelowSet (Set.Iic x ∩ F) {x}`. -/
theorem weakWayBelowSet_singleton_iff_Iic_inter {F : Set P} {x : P} :
    WeakWayBelowSet F {x} ↔ WeakWayBelowSet (Set.Iic x ∩ F) {x} := by
  refine ⟨fun h D hDne hDdir u hu hDlub ↦ ?_, fun h ↦ h.mono_left inter_subset_right⟩
  have hux : u = x := mem_singleton_iff.mp hu
  subst hux
  obtain ⟨d, hdD, hdF⟩ := h hDne hDdir u (mem_singleton u) hDlub
  obtain ⟨f, hfF, hfd⟩ := mem_upperClosure.mp hdF
  have hfx : f ≤ u := hfd.trans (hDlub.1 hdD)
  exact ⟨d, hdD, mem_upperClosure.mpr ⟨f, ⟨hfx, hfF⟩, hfd⟩⟩

/-- Intersecting each member of a filtered family `ℱ` with `Set.Iic x` yields a nonempty filtered
family of nonempty subsets whenever each intersection is nonempty. -/
theorem filtered_inter_Iic {ℱ : Set (Set P)} {x : P} (hℱne : ℱ.Nonempty)
    (hℱfilt : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∃ F₃ ∈ ℱ,
      F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P))
    (hℱsub : ∀ F ∈ ℱ, (F ∩ Set.Iic x).Nonempty) :
    let ℱ' := (fun F ↦ F ∩ Set.Iic x) '' ℱ
    ℱ'.Nonempty ∧ (∀ A ∈ ℱ', A.Nonempty) ∧ ∀ A₁ ∈ ℱ', ∀ A₂ ∈ ℱ', ∃ A₃ ∈ ℱ',
      A₃ ⊆ (upperClosure A₁ : Set P) ∩ (upperClosure A₂ : Set P) := by
  refine ⟨hℱne.image _, ?_, ?_⟩
  · rintro _ ⟨F, hF, rfl⟩
    exact hℱsub F hF
  · rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
    obtain ⟨F₃, hF₃, hsub⟩ := hℱfilt F₁ hF₁ F₂ hF₂
    refine ⟨F₃ ∩ Set.Iic x, ⟨F₃, hF₃, rfl⟩, fun y ⟨hyF₃, hyx⟩ ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨f₁, hf₁, hf₁y⟩ := mem_upperClosure.mp (hsub hyF₃).1
      exact mem_upperClosure.mpr ⟨f₁, ⟨hf₁, hf₁y.trans hyx⟩, hf₁y⟩
    · obtain ⟨f₂, hf₂, hf₂y⟩ := mem_upperClosure.mp (hsub hyF₃).2
      exact mem_upperClosure.mpr ⟨f₂, ⟨hf₂, hf₂y.trans hyx⟩, hf₂y⟩

/-- **Rudin's Lemma**: for any nonempty filtered family `ℱ` of nonempty finite subsets of a
preorder `P`, there exists a nonempty directed subset `D ⊆ ⋃₀ ℱ` meeting `F` for every `F ∈ ℱ`. -/
theorem rudin_lemma {ℱ : Set (Set P)} (hℱne : ℱ.Nonempty) (hℱfin : ∀ F ∈ ℱ, F.Finite)
    (hℱfilt : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∃ F₃ ∈ ℱ,
      F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P))
    (hFne : ∀ F ∈ ℱ, F.Nonempty) :
    ∃ D : Set P, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧ D ⊆ ⋃₀ ℱ ∧
      ∀ F ∈ ℱ, (D ∩ F).Nonempty := by
  obtain ⟨D, hDne, hDdir, hDsub, hDhit⟩ :=
    Order.exists_directedOn_of_filtered_finite hℱne hℱfin hℱfilt hFne
  let D' : Set P := {y ∈ ⋃₀ ℱ | ∃ d ∈ D, y ≤ d}
  refine ⟨D', ?_, ?_, fun _ hy ↦ hy.1, fun F hF ↦ ?_⟩
  · obtain ⟨d, hdD⟩ := hDne
    exact ⟨d, hDsub hdD, d, hdD, le_rfl⟩
  · rintro y₁ ⟨_, d₁, hd₁, hy₁⟩ y₂ ⟨_, d₂, hd₂, hy₂⟩
    obtain ⟨d₃, hd₃, hd₁₃, hd₂₃⟩ := hDdir d₁ hd₁ d₂ hd₂
    exact ⟨d₃, ⟨hDsub hd₃, d₃, hd₃, le_rfl⟩, hy₁.trans hd₁₃, hy₂.trans hd₂₃⟩
  · obtain ⟨d, hdD, hdF⟩ := hDhit F hF
    obtain ⟨f, hfF, hfd⟩ := mem_upperClosure.mp hdF
    exact ⟨f, ⟨mem_sUnion.mpr ⟨F, hF, hfF⟩, d, hdD, hfd⟩, hfF⟩

end QuasiexactProps

section Characterizations

/-- **Rudin-Lemma Selection Principle for `WeakWayBelowSet`**: in a preorder `P`, if `G` is weakly
way below `{x}` and `ℱ` is a filtered family of nonempty finite subsets of `Set.Iic x` whose upward
closures intersect into `Set.Ici x`, then some `F₀ ∈ ℱ` is contained in `↑G`. -/
theorem exists_subset_upperClosure_of_weakWayBelowSet {P : Type*} [Preorder P]
    {G : Set P} {x : P} (hGx : WeakWayBelowSet G {x})
    {ℱ : Set (Set P)} (hℱne : ℱ.Nonempty) (hℱfin : ∀ F ∈ ℱ, F.Finite)
    (hℱsub : ∀ F ∈ ℱ, F.Nonempty ∧ F ⊆ Set.Iic x)
    (hℱfilt : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∃ F₃ ∈ ℱ,
      F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P))
    (hℱinter : (⋂ F ∈ ℱ, (upperClosure F : Set P)) ⊆ Set.Ici x) :
    ∃ F₀ ∈ ℱ, F₀ ⊆ (upperClosure G : Set P) := by
  by_contra! hnot
  let ℱ' : Set (Set P) := (fun F ↦ F \ (upperClosure G : Set P)) '' ℱ
  have hℱ'ne : ℱ'.Nonempty := hℱne.image _
  have hℱ'fin : ∀ A ∈ ℱ', A.Finite := by
    rintro _ ⟨F, hF, rfl⟩
    exact (hℱfin F hF).sdiff
  have hℱ'subne : ∀ A ∈ ℱ', A.Nonempty := by
    rintro _ ⟨F, hF, rfl⟩
    exact Set.sdiff_nonempty.mpr (hnot F hF)
  have hℱ'filt : ∀ A₁ ∈ ℱ', ∀ A₂ ∈ ℱ', ∃ A₃ ∈ ℱ',
      A₃ ⊆ (upperClosure A₁ : Set P) ∩ (upperClosure A₂ : Set P) := by
    rintro _ ⟨F₁, hF₁, rfl⟩ _ ⟨F₂, hF₂, rfl⟩
    obtain ⟨F₃, hF₃, hsub⟩ := hℱfilt F₁ hF₁ F₂ hF₂
    refine ⟨F₃ \ (upperClosure G : Set P), ⟨F₃, hF₃, rfl⟩, fun y ⟨hyF₃, hyG⟩ ↦ ⟨?_, ?_⟩⟩
    · obtain ⟨f₁, hf₁, hf₁y⟩ := mem_upperClosure.mp (hsub hyF₃).1
      refine mem_upperClosure.mpr ⟨f₁, ⟨hf₁, fun hf₁G ↦ hyG ?_⟩, hf₁y⟩
      exact (upperClosure G).upper hf₁y hf₁G
    · obtain ⟨f₂, hf₂, hf₂y⟩ := mem_upperClosure.mp (hsub hyF₃).2
      refine mem_upperClosure.mpr ⟨f₂, ⟨hf₂, fun hf₂G ↦ hyG ?_⟩, hf₂y⟩
      exact (upperClosure G).upper hf₂y hf₂G
  obtain ⟨D, hDne, hDdir, hDsub, hDhit⟩ :=
    rudin_lemma hℱ'ne hℱ'fin hℱ'filt hℱ'subne
  have hDlub : IsLUB D x := by
    refine ⟨fun d hdD ↦ ?_, fun u hu ↦ hℱinter (mem_iInter₂.mpr fun F hF ↦ ?_)⟩
    · obtain ⟨_, ⟨F, hF, rfl⟩, hdF⟩ := mem_sUnion.mp (hDsub hdD)
      exact (hℱsub F hF).2 hdF.1
    · obtain ⟨d, hdD, hdA⟩ := hDhit (F \ (upperClosure G : Set P)) ⟨F, hF, rfl⟩
      exact (upperClosure F).upper (hu hdD) (subset_upperClosure hdA.1)
  obtain ⟨d, hdD, hdG⟩ := hGx hDne hDdir x (mem_singleton x) hDlub
  obtain ⟨_, ⟨F, _, rfl⟩, hdF⟩ := mem_sUnion.mp (hDsub hdD)
  exact hdF.2 hdG

/-- A preorder `P` is quasiexact if and only if for every `x : P` there exists a nonempty filtered
subfamily `ℱ ⊆ finWeakWayBelow x` with `⋂ F ∈ ℱ, ↑F = Set.Ici x`. -/
theorem isQuasiexact_iff_exists_filtered {P : Type*} [Preorder P] :
    IsQuasiexact P ↔
      ∀ x : P, ∃ ℱ : Set (Set P),
        ℱ.Nonempty ∧ ℱ ⊆ finWeakWayBelow x ∧
        (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∃ F₃ ∈ ℱ,
          F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P)) ∧
        (⋂ F ∈ ℱ, (upperClosure F : Set P)) = Set.Ici x := by
  refine ⟨fun hQ x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨hne, hfilt, hinter⟩ := hQ x
    exact ⟨finWeakWayBelow x, hne, Subset.rfl, hfilt, hinter⟩
  · obtain ⟨ℱ, hℱne, hℱsub, hℱfilt, hℱinter⟩ := h x
    refine ⟨hℱne.mono hℱsub, fun G₁ hG₁ G₂ hG₂ ↦ ?_, ?_⟩
    · have hG₁' : WeakWayBelowSet (Set.Iic x ∩ G₁) {x} :=
        weakWayBelowSet_singleton_iff_Iic_inter.mp hG₁.2
      have hG₂' : WeakWayBelowSet (Set.Iic x ∩ G₂) {x} :=
        weakWayBelowSet_singleton_iff_Iic_inter.mp hG₂.2
      have hF_below : ∀ F ∈ ℱ, WeakWayBelowSet (Set.Iic x ∩ F) {x} := fun F hF ↦
        weakWayBelowSet_singleton_iff_Iic_inter.mp (hℱsub hF).2
      have hF_inter_ne : ∀ F ∈ ℱ, (F ∩ Set.Iic x).Nonempty := fun F hF ↦ by
        rw [inter_comm]
        exact FinWeakWayBelow.nonempty ⟨(hℱsub hF).1.inter_of_right _, hF_below F hF⟩
      obtain ⟨hℱ'ne, hℱ'subne, hℱ'filt⟩ := filtered_inter_Iic hℱne hℱfilt hF_inter_ne
      let ℱ' : Set (Set P) := (fun F ↦ F ∩ Set.Iic x) '' ℱ
      have hℱ'fin : ∀ A ∈ ℱ', A.Finite := by
        rintro _ ⟨F, hF, rfl⟩
        exact (hℱsub hF).1.inter_of_left _
      have hℱ'sub : ∀ A ∈ ℱ', A.Nonempty ∧ A ⊆ Set.Iic x := by
        intro A hA
        refine ⟨hℱ'subne A hA, ?_⟩
        obtain ⟨_, _, rfl⟩ := hA
        exact inter_subset_right
      have hℱ'inter : (⋂ A ∈ ℱ', (upperClosure A : Set P)) ⊆ Set.Ici x := by
        intro z hz
        rw [← hℱinter]
        simp only [mem_iInter] at hz ⊢
        intro F hF
        exact upperClosure_anti inter_subset_left (hz (F ∩ Set.Iic x) ⟨F, hF, rfl⟩)
      obtain ⟨A₁, hA₁, hA₁G₁⟩ :=
        exists_subset_upperClosure_of_weakWayBelowSet hG₁' hℱ'ne hℱ'fin hℱ'sub hℱ'filt hℱ'inter
      obtain ⟨A₂, hA₂, hA₂G₂⟩ :=
        exists_subset_upperClosure_of_weakWayBelowSet hG₂' hℱ'ne hℱ'fin hℱ'sub hℱ'filt hℱ'inter
      obtain ⟨A₃, hA₃, hA₃sub⟩ := hℱ'filt A₁ hA₁ A₂ hA₂
      obtain ⟨F₃, hF₃, rfl⟩ := hA₃
      have hA₃_mem : F₃ ∩ Set.Iic x ∈ finWeakWayBelow x := by
        refine ⟨(hℱsub hF₃).1.inter_of_left _, ?_⟩
        rw [inter_comm]
        exact hF_below F₃ hF₃
      refine ⟨F₃ ∩ Set.Iic x, hA₃_mem, hA₃sub.trans (inter_subset_inter ?_ ?_)⟩
      · exact upperClosure_min (hA₁G₁.trans (upperClosure_anti inter_subset_right))
          (UpperSet.upper _)
      · exact upperClosure_min (hA₂G₂.trans (upperClosure_anti inter_subset_right))
          (UpperSet.upper _)
    · refine Subset.antisymm ?_ (remark_3_1_subset x _ Subset.rfl)
      rw [← hℱinter]
      exact biInter_subset_biInter_left hℱsub

/-- `finBelowWeakWayBelow x` equals the image of `finWeakWayBelow x` under `F ↦ Set.Iic x ∩ F`. -/
theorem finBelowWeakWayBelow_eq_image {P : Type*} [Preorder P] (x : P) :
    finBelowWeakWayBelow x = (fun F ↦ Set.Iic x ∩ F) '' finWeakWayBelow x := by
  ext F
  simp only [mem_finBelowWeakWayBelow_iff, mem_image, mem_finWeakWayBelow_iff]
  refine ⟨fun ⟨⟨hfin, hwb⟩, hsub⟩ ↦ ⟨F, ⟨hfin, hwb⟩, inter_eq_right.mpr hsub⟩, ?_⟩
  rintro ⟨G, ⟨hGfin, hGwb⟩, rfl⟩
  exact ⟨⟨hGfin.inter_of_right _, weakWayBelowSet_singleton_iff_Iic_inter.mp hGwb⟩,
    inter_subset_left⟩

/-- A preorder `P` is quasiexact if and only if for every `x : P`, `finBelowWeakWayBelow x` is
nonempty, filtered with respect to upward closures, and intersects in upward closures to
`Set.Ici x`. -/
theorem isQuasiexact_iff_finBelowWeakWayBelow {P : Type*} [Preorder P] :
    IsQuasiexact P ↔
      ∀ x : P, (finBelowWeakWayBelow x).Nonempty ∧
        (∀ F₁ ∈ finBelowWeakWayBelow x, ∀ F₂ ∈ finBelowWeakWayBelow x,
          ∃ F₃ ∈ finBelowWeakWayBelow x,
            F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P)) ∧
        (⋂ F ∈ finBelowWeakWayBelow x, (upperClosure F : Set P)) = Set.Ici x := by
  refine ⟨fun hQ x ↦ ?_, fun h ↦ isQuasiexact_iff_exists_filtered.mpr fun x ↦ ?_⟩
  · obtain ⟨hne, hfilt, hinter⟩ := hQ x
    have heq : finBelowWeakWayBelow x = (fun F ↦ F ∩ Set.Iic x) '' finWeakWayBelow x := by
      rw [finBelowWeakWayBelow_eq_image]
      ext F
      simp only [mem_image]
      exact exists_congr fun G ↦ and_congr_right fun _ ↦ by rw [inter_comm]
    have hF_inter_ne : ∀ F ∈ finWeakWayBelow x, (F ∩ Set.Iic x).Nonempty := fun F hF ↦ by
      rw [inter_comm]
      exact FinWeakWayBelow.nonempty
        ⟨hF.1.inter_of_right _, weakWayBelowSet_singleton_iff_Iic_inter.mp hF.2⟩
    obtain ⟨hbl_ne, _, hbl_filt⟩ := filtered_inter_Iic hne hfilt hF_inter_ne
    rw [← heq] at hbl_ne hbl_filt
    refine ⟨hbl_ne, hbl_filt, Subset.antisymm ?_
      (remark_3_1_subset x _ fun _ hF ↦ hF.1)⟩
    intro z hz
    rw [← hinter]
    simp only [mem_iInter] at hz ⊢
    intro G hG
    have hG' : Set.Iic x ∩ G ∈ finBelowWeakWayBelow x := by
      rw [finBelowWeakWayBelow_eq_image]
      exact ⟨G, hG, rfl⟩
    exact upperClosure_anti inter_subset_right (hz (Set.Iic x ∩ G) hG')
  · obtain ⟨hne, hfilt, hinter⟩ := h x
    exact ⟨finBelowWeakWayBelow x, hne, fun _ hF ↦ hF.1, hfilt, hinter⟩

/-- Four equivalent characterizations of quasiexact preorders. -/
theorem isQuasiexact_tfae {P : Type*} [Preorder P] :
    List.TFAE
      [ IsQuasiexact P,
        ∀ x : P, (finBelowWeakWayBelow x).Nonempty ∧
          (∀ F₁ ∈ finBelowWeakWayBelow x, ∀ F₂ ∈ finBelowWeakWayBelow x,
            ∃ F₃ ∈ finBelowWeakWayBelow x,
              F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P)) ∧
          (⋂ F ∈ finBelowWeakWayBelow x, (upperClosure F : Set P)) = Set.Ici x,
        ∀ x : P, ∃ ℱ : Set (Set P),
          ℱ.Nonempty ∧ ℱ ⊆ finWeakWayBelow x ∧
          (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∃ F₃ ∈ ℱ,
            F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P)) ∧
          (⋂ F ∈ ℱ, (upperClosure F : Set P)) = Set.Ici x,
        ∀ x : P, ∃ ℱ : Set (Set P),
          ℱ.Nonempty ∧ ℱ ⊆ finBelowWeakWayBelow x ∧
          (∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, ∃ F₃ ∈ ℱ,
            F₃ ⊆ (upperClosure F₁ : Set P) ∩ (upperClosure F₂ : Set P)) ∧
          (⋂ F ∈ ℱ, (upperClosure F : Set P)) = Set.Ici x ] := by
  tfae_have 1 → 2 := isQuasiexact_iff_finBelowWeakWayBelow.mp
  tfae_have 2 → 4 := fun h x ↦
    let ⟨hne, hfilt, hinter⟩ := h x
    ⟨finBelowWeakWayBelow x, hne, Subset.rfl, hfilt, hinter⟩
  tfae_have 4 → 3 := fun h x ↦
    let ⟨ℱ, hℱne, hℱsub, hℱfilt, hℱinter⟩ := h x
    ⟨ℱ, hℱne, hℱsub.trans fun _ hF ↦ hF.1, hℱfilt, hℱinter⟩
  tfae_have 3 → 1 := isQuasiexact_iff_exists_filtered.mpr
  tfae_finish

end Characterizations

section ProductsAndImplies

/-- The Cartesian product of a family of directed-complete preorders is directed-complete. -/
theorem isDirectedComplete_pi {I : Type*} {P : I → Type*} [∀ i, Preorder (P i)]
    [∀ i, Order.IsDirectedComplete (P i)] : Order.IsDirectedComplete (∀ i, P i) where
  exists_isLUB D hDne hDdir := by
    have hex : ∀ i : I, ∃ u : P i, IsLUB ((fun f : ∀ j, P j ↦ f i) '' D) u := by
      intro i
      refine Order.IsDirectedComplete.exists_isLUB (hDne.image _) ?_
      rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
      obtain ⟨h, hh, hfh, hgh⟩ := hDdir f hf g hg
      exact ⟨h i, ⟨h, hh, rfl⟩, hfh i, hgh i⟩
    choose u hu using hex
    refine ⟨u, fun f hf i ↦ (hu i).1 ⟨f, hf, rfl⟩, fun v hv i ↦ (hu i).2 ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    exact hv hf i

/-- The Cartesian product of a family of quasiexact preorders is quasiexact, provided all but
finitely many factors possess a bottom element. -/
theorem isQuasiexact_pi {I : Type*} {P : I → Type*} [∀ i, Preorder (P i)]
    (hQ : ∀ i, IsQuasiexact (P i))
    (hBot : {i : I | ¬ ∃ b : P i, ∀ y : P i, b ≤ y}.Finite) :
    IsQuasiexact (∀ i, P i) := by
  classical
  refine isQuasiexact_iff_exists_filtered.mpr fun x ↦ ?_
  let I₀ : Set I := {i : I | ¬ ∃ b : P i, ∀ y : P i, b ≤ y}
  let botOf : ∀ i : I, P i := fun i ↦
    if h : ∃ b : P i, ∀ y : P i, b ≤ y then h.choose else x i
  have hbotOf_le : ∀ {i : I} (hi : i ∉ I₀) (y : P i), botOf i ≤ y := by
    intro i hi y
    have hex : ∃ b : P i, ∀ z : P i, b ≤ z := by simpa [I₀] using hi
    dsimp only [botOf]
    split_ifs
    exact hex.choose_spec y
  let Γ : Set (Set I) := {J : Set I | I₀ ⊆ J ∧ J.Finite}
  let cyl : ∀ (J : Set I), (∀ i : I, Set (P i)) → Set (∀ i, P i) := fun J F ↦
    {y : ∀ i, P i | (∀ j ∈ J, y j ∈ F j) ∧ (∀ i ∉ J, y i = botOf i)}
  have hcyl_mem : ∀ {J : Set I}, J ∈ Γ → ∀ {F : ∀ i : I, Set (P i)},
      (∀ j ∈ J, F j ∈ finWeakWayBelow (x j)) → cyl J F ∈ finWeakWayBelow x := by
    intro J hJ F hF
    refine ⟨?_, ?_⟩
    · have : Finite J := hJ.2.to_subtype
      have : ∀ j : J, Finite (F j) := fun j ↦ (hF j.1 j.2).1.to_subtype
      let φ : (∀ j : J, F j) → ∀ i : I, P i := fun g i ↦
        if hi : i ∈ J then (g ⟨i, hi⟩).1 else botOf i
      refine (Set.finite_range φ).subset fun y hy ↦ ?_
      refine ⟨fun j ↦ ⟨y j.1, hy.1 j.1 j.2⟩, funext fun i ↦ ?_⟩
      dsimp only [φ]
      split_ifs with hi
      · rfl
      · exact (hy.2 i hi).symm
    · intro D hDne hDdir u hu hDlub
      have hux : u = x := mem_singleton_iff.mp hu
      subst hux
      have hj_hit : ∀ j ∈ J, ∃ d ∈ D, d j ∈ (upperClosure (F j) : Set (P j)) := by
        intro j hj
        let Dj : Set (P j) := (fun y : ∀ i, P i ↦ y j) '' D
        have hDj_ne : Dj.Nonempty := hDne.image _
        have hDj_dir : DirectedOn (· ≤ ·) Dj := by
          rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
          obtain ⟨y₃, hy₃, h₁₃, h₂₃⟩ := hDdir y₁ hy₁ y₂ hy₂
          exact ⟨y₃ j, ⟨y₃, hy₃, rfl⟩, h₁₃ j, h₂₃ j⟩
        have hDj_lub : IsLUB Dj (u j) := by
          refine ⟨?_, fun b hb ↦ ?_⟩
          · rintro _ ⟨y, hy, rfl⟩
            exact hDlub.1 hy j
          · let u' : ∀ i, P i := Function.update u j b
            have hu' : u ≤ u' := hDlub.2 fun y hy i ↦ by
              dsimp only [u', Function.update]
              split_ifs with hij
              · subst hij
                exact hb ⟨y, hy, rfl⟩
              · exact hDlub.1 hy i
            simpa [u'] using hu' j
        obtain ⟨_, ⟨d, hdD, rfl⟩, hdj⟩ :=
          (hF j hj).2 hDj_ne hDj_dir (u j) (mem_singleton (u j)) hDj_lub
        exact ⟨d, hdD, hdj⟩
      have hJ_ub : ∀ S : Set I, S.Finite → S ⊆ J → ∃ d ∈ D, ∀ j ∈ S,
          d j ∈ (upperClosure (F j) : Set (P j)) := by
        intro S hSfin
        induction S, hSfin using Set.Finite.induction_on with
        | empty =>
          intro _
          obtain ⟨d₀, hd₀⟩ := hDne
          exact ⟨d₀, hd₀, fun _ h ↦ h.elim⟩
        | @insert a S' haS _ ih =>
          intro hSub
          obtain ⟨d₁, hd₁D, hd₁⟩ := ih ((subset_insert a S').trans hSub)
          obtain ⟨d₂, hd₂D, hd₂⟩ := hj_hit a (hSub (mem_insert a S'))
          obtain ⟨d, hdD, hd₁d, hd₂d⟩ := hDdir d₁ hd₁D d₂ hd₂D
          refine ⟨d, hdD, fun j hj ↦ ?_⟩
          rcases mem_insert_iff.mp hj with rfl | hjS'
          · exact (upperClosure (F j)).upper (hd₂d j) hd₂
          · exact (upperClosure (F j)).upper (hd₁d j) (hd₁ j hjS')
      obtain ⟨d, hdD, hdJ⟩ := hJ_ub J hJ.2 Subset.rfl
      have h_ex_f : ∀ j ∈ J, ∃ a ∈ F j, a ≤ d j := fun j hj ↦ mem_upperClosure.mp (hdJ j hj)
      let f : ∀ i, P i := fun i ↦
        if hi : i ∈ J then (h_ex_f i hi).choose else botOf i
      refine ⟨d, hdD, mem_upperClosure.mpr ⟨f, ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩, fun i ↦ ?_⟩⟩
      · dsimp only [f]
        split_ifs
        exact (h_ex_f j hj).choose_spec.1
      · dsimp only [f]
        split_ifs
        rfl
      · dsimp only [f]
        split_ifs with hi
        · exact (h_ex_f i hi).choose_spec.2
        · exact hbotOf_le (fun hiI₀ ↦ hi (hJ.1 hiI₀)) (d i)
  let ℱ : Set (Set (∀ i, P i)) :=
    {K : Set (∀ i, P i) | ∃ J ∈ Γ, ∃ F : ∀ i : I, Set (P i),
      (∀ j ∈ J, F j ∈ finWeakWayBelow (x j)) ∧ K = cyl J F}
  have hℱ_sub : ℱ ⊆ finWeakWayBelow x := by
    rintro _ ⟨J, hJ, F, hF, rfl⟩
    exact hcyl_mem hJ hF
  have hF_def_ex : ∀ i : I, ∃ F : Set (P i), F ∈ finWeakWayBelow (x i) :=
    fun i ↦ (hQ i (x i)).1
  choose F_def hF_def using hF_def_ex
  refine ⟨ℱ, ⟨cyl I₀ F_def, ⟨I₀, ⟨Subset.rfl, hBot⟩, F_def, fun j _ ↦ hF_def j, rfl⟩⟩,
    hℱ_sub, ?_, ?_⟩
  · rintro _ ⟨J₁, hJ₁, F₁, hF₁, rfl⟩ _ ⟨J₂, hJ₂, F₂, hF₂, rfl⟩
    let J₃ : Set I := J₁ ∪ J₂
    have hJ₃ : J₃ ∈ Γ := ⟨hJ₁.1.trans subset_union_left, hJ₁.2.union hJ₂.2⟩
    have hF₃_ex : ∀ i : I, ∃ F : Set (P i), F ∈ finWeakWayBelow (x i) ∧
        (∀ h₁ : i ∈ J₁, F ⊆ (upperClosure (F₁ i) : Set (P i))) ∧
        (∀ h₂ : i ∈ J₂, F ⊆ (upperClosure (F₂ i) : Set (P i))) := by
      intro i
      by_cases hi₁ : i ∈ J₁
      · by_cases hi₂ : i ∈ J₂
        · obtain ⟨F₃i, hF₃i, hsub⟩ := (hQ i (x i)).2.1 (F₁ i) (hF₁ i hi₁) (F₂ i) (hF₂ i hi₂)
          exact ⟨F₃i, hF₃i, fun _ ↦ hsub.trans inter_subset_left,
            fun _ ↦ hsub.trans inter_subset_right⟩
        · exact ⟨F₁ i, hF₁ i hi₁, fun _ ↦ subset_upperClosure, fun h ↦ absurd h hi₂⟩
      · by_cases hi₂ : i ∈ J₂
        · exact ⟨F₂ i, hF₂ i hi₂, fun h ↦ absurd h hi₁, fun _ ↦ subset_upperClosure⟩
        · exact ⟨F_def i, hF_def i, fun h ↦ absurd h hi₁, fun h ↦ absurd h hi₂⟩
    choose F₃ hF₃ hF₃_1 hF₃_2 using hF₃_ex
    refine ⟨cyl J₃ F₃, ⟨J₃, hJ₃, F₃, fun j _ ↦ hF₃ j, rfl⟩, fun z hz ↦ ⟨?_, ?_⟩⟩
    · have h_ex₁ : ∀ j ∈ J₁, ∃ a ∈ F₁ j, a ≤ z j := fun j hj ↦
        mem_upperClosure.mp (hF₃_1 j hj (hz.1 j (mem_union_left _ hj)))
      let a₁ : ∀ i, P i := fun i ↦ if hi : i ∈ J₁ then (h_ex₁ i hi).choose else botOf i
      refine mem_upperClosure.mpr ⟨a₁, ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩, fun i ↦ ?_⟩
      · dsimp only [a₁]
        split_ifs
        exact (h_ex₁ j hj).choose_spec.1
      · dsimp only [a₁]
        split_ifs
        rfl
      · dsimp only [a₁]
        split_ifs with hi
        · exact (h_ex₁ i hi).choose_spec.2
        · exact hbotOf_le (fun hiI₀ ↦ hi (hJ₁.1 hiI₀)) (z i)
    · have h_ex₂ : ∀ j ∈ J₂, ∃ a ∈ F₂ j, a ≤ z j := fun j hj ↦
        mem_upperClosure.mp (hF₃_2 j hj (hz.1 j (mem_union_right _ hj)))
      let a₂ : ∀ i, P i := fun i ↦ if hi : i ∈ J₂ then (h_ex₂ i hi).choose else botOf i
      refine mem_upperClosure.mpr ⟨a₂, ⟨fun j hj ↦ ?_, fun i hi ↦ ?_⟩, fun i ↦ ?_⟩
      · dsimp only [a₂]
        split_ifs
        exact (h_ex₂ j hj).choose_spec.1
      · dsimp only [a₂]
        split_ifs
        rfl
      · dsimp only [a₂]
        split_ifs with hi
        · exact (h_ex₂ i hi).choose_spec.2
        · exact hbotOf_le (fun hiI₀ ↦ hi (hJ₂.1 hiI₀)) (z i)
  · refine Subset.antisymm (fun y hy i ↦ ?_) (remark_3_1_subset x ℱ hℱ_sub)
    by_contra hxy
    have hy_not_Ici : y i ∉ Set.Ici (x i) := hxy
    rw [← (hQ i (x i)).2.2] at hy_not_Ici
    simp only [mem_iInter] at hy_not_Ici
    push Not at hy_not_Ici
    obtain ⟨F₀, hF₀, hyF₀⟩ := hy_not_Ici
    let J₀ : Set I := insert i I₀
    have hJ₀ : J₀ ∈ Γ := ⟨subset_insert i I₀, hBot.insert i⟩
    let F : ∀ k : I, Set (P k) := Function.update F_def i F₀
    have hF : ∀ j ∈ J₀, F j ∈ finWeakWayBelow (x j) := by
      intro j _
      dsimp only [F, Function.update]
      split_ifs with hji
      · subst hji
        exact hF₀
      · exact hF_def j
    have hy_cyl : y ∈ (upperClosure (cyl J₀ F) : Set (∀ k, P k)) :=
      (mem_iInter₂.mp hy) (cyl J₀ F) ⟨J₀, hJ₀, F, hF, rfl⟩
    obtain ⟨f, hf, hfy⟩ := mem_upperClosure.mp hy_cyl
    have hfi : f i ∈ F₀ := by
      have := hf.1 i (mem_insert i I₀)
      simpa [F] using this
    exact hyF₀ (mem_upperClosure.mpr ⟨f i, hfi, hfy i⟩)

/-- Every exact preorder is quasiexact. -/
theorem IsQuasiexact.of_isExact (P : Type*) [Preorder P] [Order.IsExact P] :
    IsQuasiexact P := by
  intro x
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := Order.IsExact.nonempty_weakWayBelow x
    exact ⟨{d}, finite_singleton d, weakWayBelowSet_singleton_iff.mpr hd⟩
  · intro F₁ hF₁ F₂ hF₂
    obtain ⟨d₁, hd₁, hd₁F₁⟩ := hF₁.2 (Order.IsExact.nonempty_weakWayBelow x)
      (Order.IsExact.directedOn_weakWayBelow x) x (mem_singleton x)
      (Order.IsExact.isLUB_weakWayBelow x)
    obtain ⟨d₂, hd₂, hd₂F₂⟩ := hF₂.2 (Order.IsExact.nonempty_weakWayBelow x)
      (Order.IsExact.directedOn_weakWayBelow x) x (mem_singleton x)
      (Order.IsExact.isLUB_weakWayBelow x)
    obtain ⟨d₃, hd₃, hd₁₃, hd₂₃⟩ := Order.IsExact.directedOn_weakWayBelow x d₁ hd₁ d₂ hd₂
    refine ⟨{d₃}, ⟨finite_singleton d₃, weakWayBelowSet_singleton_iff.mpr hd₃⟩, ?_⟩
    rw [singleton_subset_iff]
    exact ⟨(upperClosure F₁).upper hd₁₃ hd₁F₁, (upperClosure F₂).upper hd₂₃ hd₂F₂⟩
  · refine Subset.antisymm (fun z hz ↦ (Order.IsExact.isLUB_weakWayBelow x).2 fun x' hx' ↦ ?_)
      (remark_3_1_subset x _ Subset.rfl)
    have h_mem : ({x'} : Set P) ∈ finWeakWayBelow x :=
      ⟨finite_singleton x', weakWayBelowSet_singleton_iff.mpr hx'⟩
    have hz_x' := (mem_iInter₂.mp hz) {x'} h_mem
    rwa [upperClosure_singleton, UpperSet.coe_Ici, mem_Ici] at hz_x'

/-- Every weak domain is quasiexact. -/
theorem IsQuasiexact.of_isWeakDomain (P : Type*) [PartialOrder P] [Order.IsWeakDomain P] :
    IsQuasiexact P :=
  IsQuasiexact.of_isExact P

/-- Every quasicontinuous preorder is quasiexact. -/
theorem IsQuasiexact.of_isQuasicontinuous (P : Type*) [Preorder P] [Order.IsQuasicontinuous P] :
    IsQuasiexact P :=
  isQuasiexact_iff_exists_filtered.mpr fun x ↦ by
    obtain ⟨ℱ, hℱne, hℱprop, hℱfilt, hℱinter⟩ :=
      Order.IsQuasicontinuous.exists_filtered_finite x
    have hℱsub : ℱ ⊆ finWeakWayBelow x := fun F hF ↦
      ⟨(hℱprop F hF).2.1, WeakWayBelowSet.of_setWayBelow (hℱprop F hF).2.2⟩
    exact ⟨ℱ, hℱne, hℱsub, hℱfilt, Subset.antisymm hℱinter (remark_3_1_subset x ℱ hℱsub)⟩

/-- Joint non-degenerate witness for `isDirectedComplete_pi` and `isQuasiexact_pi` on `ℕ → Bool`. -/
theorem isQuasiexact_pi_witness_nat_bool :
    Nontrivial (ℕ → Bool) ∧ Order.IsDirectedComplete (ℕ → Bool) ∧ IsQuasiexact (ℕ → Bool) := by
  have hEx : Order.IsExact Bool := Order.isExact_bool
  have hQ : IsQuasiexact Bool := IsQuasiexact.of_isExact Bool
  have hDC : Order.IsDirectedComplete Bool := Order.isWeakDomain_bool.toIsDirectedComplete
  refine ⟨⟨⟨fun _ ↦ false, fun _ ↦ true, fun h ↦ by simpa using congrFun h 0⟩⟩,
    isDirectedComplete_pi, isQuasiexact_pi (fun _ ↦ hQ) ?_⟩
  simp

end ProductsAndImplies

end Papers.arxiv_2211_14707
