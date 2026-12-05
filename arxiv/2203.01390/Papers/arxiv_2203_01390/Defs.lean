module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Farida Kachapova and Ilias Kachapov, "Formalizing Elements of Probabilistic Mechanics",
arXiv:2203.01390 (v1, 2022-03-02), https://arxiv.org/abs/2203.01390. Original paper copyright (c)
2022 Farida Kachapova and Ilias Kachapov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.MeasureTheory.Constructions.Basic

/-!
# Sample Space, Event Algebra, Hyperplanes, and Planes

This module formalizes the trajectory sample space `ℕ → Fin 7`, coordinate hyperplanes, the
generated event algebra `eventAlgebra` and $\sigma$-algebra `eventSigma`, prefix planes `plane`,
and their intersection and finite-union decomposition properties.

## Main declarations

- `Papers.arxiv_2203_01390.hyperplane`: coordinate cylinder fixing step `n` to `i : Fin 7`, with
  disjointness, full-space union, and complement decompositions.
- `Papers.arxiv_2203_01390.hyperplaneSet`, `Papers.arxiv_2203_01390.eventAlgebra`,
  `Papers.arxiv_2203_01390.eventSigma`: the family of hyperplanes, the set algebra it generates,
  and the generated $\sigma$-algebra (proved equal to the product $\sigma$-algebra).
- `Papers.arxiv_2203_01390.plane`, `Papers.arxiv_2203_01390.IsPlane`,
  `Papers.arxiv_2203_01390.planeLength`, `Papers.arxiv_2203_01390.planeCode`: prefix planes
  matching `PiNat.wordCylinder`, with unique length and code extraction.
- `Papers.arxiv_2203_01390.plane_inter_nonempty_same`,
  `Papers.arxiv_2203_01390.plane_inter_nonempty_lt`,
  `Papers.arxiv_2203_01390.subset_or_subset_of_isPlane_inter_nonempty`,
  `Papers.arxiv_2203_01390.inter_eq_empty_or_isPlane_of_isPlane`: structural intersection laws for
  planes.
- `Papers.arxiv_2203_01390.eq_empty_or_exists_iUnion_plane_of_mem_eventAlgebra`,
  `Papers.arxiv_2203_01390.eq_empty_or_exists_pairwise_disjoint_iUnion_plane_of_mem_eventAlgebra`:
  finite union and pairwise-disjoint finite union representations of events in `eventAlgebra`.

## Source correspondence

Formalized from `arXiv:2203.01390v1` (`Ilias12.tex`, Sections 2.1
and 2.2.1):

- Definition 2.3 and : `hyperplane`, `hyperplane_inter_eq_empty_of_ne`,
  `disjoint_hyperplane_of_ne`, `iUnion_hyperplane`, `compl_hyperplane`,
  `compl_hyperplane_eq_iUnion_ne`.
- Definition 2.5: `hyperplaneSet`, `eventAlgebra`, `eventSigma`, `eventSigma_eq_pi`.
- Definition 2.6: `plane`, `IsPlane`, `planeLength`, `planeCode`.
- : `plane_inter_nonempty_same`, `plane_inter_nonempty_lt`,
  `subset_or_subset_of_isPlane_inter_nonempty`, `inter_eq_empty_or_isPlane_of_isPlane`.
- : `hyperplane_eq_iUnion_plane`,
  `eq_empty_or_exists_iUnion_plane_of_mem_eventAlgebra`,
  `eq_empty_or_exists_pairwise_disjoint_iUnion_plane_of_mem_eventAlgebra`.

## Formalization Notes

None.
-/

@[expose] public section

open Function MeasureTheory Set

namespace Papers.arxiv_2203_01390

/-! ### Hyperplanes and the event algebra -/

/-- The coordinate hyperplane at step `n` with value `i : Fin 7`, consisting of all trajectories
`ω : ℕ → Fin 7` satisfying `ω n = i`. -/
def hyperplane (n : ℕ) (i : Fin 7) : Set (ℕ → Fin 7) :=
  {ω | ω n = i}

/-- Definitional unfolding of `hyperplane`. -/
theorem hyperplane_def (n : ℕ) (i : Fin 7) :
    hyperplane n i = {ω : ℕ → Fin 7 | ω n = i} :=
  rfl

@[simp, grind =]
theorem mem_hyperplane_iff {n : ℕ} {i : Fin 7} {ω : ℕ → Fin 7} :
    ω ∈ hyperplane n i ↔ ω n = i :=
  Iff.rfl

/-- Every coordinate hyperplane is nonempty. -/
theorem hyperplane_nonempty (n : ℕ) (i : Fin 7) : (hyperplane n i).Nonempty :=
  ⟨fun _ ↦ i, rfl⟩

/-- Every coordinate hyperplane is measurable for the product $\sigma$-algebra on `ℕ → Fin 7`. -/
@[measurability]
theorem measurableSet_hyperplane (n : ℕ) (i : Fin 7) : MeasurableSet (hyperplane n i) := by
  have hpre : hyperplane n i = (fun ω : ℕ → Fin 7 ↦ ω n) ⁻¹' {i} := rfl
  rw [hpre]
  exact (measurableSet_singleton i).preimage (measurable_pi_apply n)

/-- Distinct values at the same step yield empty hyperplane intersections. -/
theorem hyperplane_inter_eq_empty_of_ne {n : ℕ} {i j : Fin 7} (hij : i ≠ j) :
    hyperplane n i ∩ hyperplane n j = ∅ := by
  ext ω
  simp only [mem_inter_iff, mem_hyperplane_iff, mem_empty_iff_false, iff_false, not_and]
  intro h1 h2
  exact hij (h1.symm.trans h2)

/-- Distinct values at the same step yield disjoint hyperplanes. -/
theorem disjoint_hyperplane_of_ne {n : ℕ} {i j : Fin 7} (hij : i ≠ j) :
    Disjoint (hyperplane n i) (hyperplane n j) :=
  Set.disjoint_iff_inter_eq_empty.mpr (hyperplane_inter_eq_empty_of_ne hij)

/-- The seven hyperplanes at step `n` cover the sample space `ℕ → Fin 7`. -/
theorem iUnion_hyperplane (n : ℕ) : (⋃ j : Fin 7, hyperplane n j) = Set.univ := by
  ext ω
  simp

/-- The complement of `hyperplane n i` is the union of `hyperplane n j` over `j ∈ univ.erase i`.
-/
theorem compl_hyperplane (n : ℕ) (i : Fin 7) :
    (hyperplane n i)ᶜ = ⋃ j ∈ Finset.univ.erase i, hyperplane n j := by
  ext ω
  simp [eq_comm]

/-- The complement of `hyperplane n i` is the union of `hyperplane n j` over all `j ≠ i`. -/
theorem compl_hyperplane_eq_iUnion_ne (n : ℕ) (i : Fin 7) :
    (hyperplane n i)ᶜ = ⋃ (j : Fin 7) (_ : j ≠ i), hyperplane n j := by
  ext ω
  simp [eq_comm]

/-- The collection of all coordinate hyperplanes in `ℕ → Fin 7`. -/
def hyperplaneSet : Set (Set (ℕ → Fin 7)) :=
  {s | ∃ (n : ℕ) (i : Fin 7), s = hyperplane n i}

/-- Definitional unfolding of `hyperplaneSet`. -/
theorem hyperplaneSet_def :
    hyperplaneSet = {s | ∃ (n : ℕ) (i : Fin 7), s = hyperplane n i} :=
  rfl

/-- Membership characterization for `hyperplaneSet`. -/
theorem mem_hyperplaneSet_iff {s : Set (ℕ → Fin 7)} :
    s ∈ hyperplaneSet ↔ ∃ (n : ℕ) (i : Fin 7), s = hyperplane n i :=
  Iff.rfl

/-- Every hyperplane belongs to `hyperplaneSet`. -/
theorem hyperplane_mem_hyperplaneSet (n : ℕ) (i : Fin 7) : hyperplane n i ∈ hyperplaneSet :=
  ⟨n, i, rfl⟩

/-- The algebra of sets generated by all coordinate hyperplanes. -/
def eventAlgebra : Set (Set (ℕ → Fin 7)) :=
  MeasureTheory.generateSetAlgebra hyperplaneSet

/-- Definitional unfolding of `eventAlgebra`. -/
theorem eventAlgebra_def :
    eventAlgebra = MeasureTheory.generateSetAlgebra hyperplaneSet :=
  rfl

/-- `eventAlgebra` is an algebra of sets on `ℕ → Fin 7`. -/
theorem isSetAlgebra_eventAlgebra : MeasureTheory.IsSetAlgebra eventAlgebra :=
  MeasureTheory.isSetAlgebra_generateSetAlgebra

/-- Every coordinate hyperplane belongs to `eventAlgebra`. -/
theorem hyperplane_mem_eventAlgebra (n : ℕ) (i : Fin 7) : hyperplane n i ∈ eventAlgebra :=
  MeasureTheory.self_subset_generateSetAlgebra (hyperplane_mem_hyperplaneSet n i)

/-- The $\sigma$-algebra on `ℕ → Fin 7` generated by `eventAlgebra`. -/
@[instance_reducible]
def eventSigma : MeasurableSpace (ℕ → Fin 7) :=
  MeasurableSpace.generateFrom eventAlgebra

/-- Definitional unfolding of `eventSigma`. -/
theorem eventSigma_def : eventSigma = MeasurableSpace.generateFrom eventAlgebra :=
  rfl

/-- The generated $\sigma$-algebra `eventSigma` coincides with the product $\sigma$-algebra on
`ℕ → Fin 7`. -/
theorem eventSigma_eq_pi : eventSigma = (inferInstance : MeasurableSpace (ℕ → Fin 7)) := by
  rw [eventSigma_def, eventAlgebra_def, MeasureTheory.generateFrom_generateSetAlgebra_eq]
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ ⟨n, i, rfl⟩
    exact measurableSet_hyperplane n i
  · refine iSup_le fun n ↦ MeasurableSpace.comap_le_iff_le_map.mpr fun s _ ↦ ?_
    rw [MeasurableSpace.map_def]
    have hpre : (fun ω : ℕ → Fin 7 ↦ ω n) ⁻¹' s = ⋃ i ∈ s, hyperplane n i := by
      ext ω
      simp
    rw [hpre]
    exact @MeasurableSet.biUnion _ _ (MeasurableSpace.generateFrom hyperplaneSet) _ _
      s.to_countable fun i _ ↦ MeasurableSpace.measurableSet_generateFrom ⟨n, i, rfl⟩

/-! ### Prefix planes and their intersection properties -/

/-- The prefix plane determined by `code : Fin (n + 1) → Fin 7`, defined as the finite
intersection `⋂ k : Fin (n + 1), hyperplane k.1 (code k)`. -/
def plane {n : ℕ} (code : Fin (n + 1) → Fin 7) : Set (ℕ → Fin 7) :=
  ⋂ k : Fin (n + 1), hyperplane k.1 (code k)

/-- Definitional unfolding of `plane`. -/
theorem plane_def {n : ℕ} (code : Fin (n + 1) → Fin 7) :
    plane code = ⋂ k : Fin (n + 1), hyperplane k.1 (code k) :=
  rfl

@[simp, grind =]
theorem mem_plane_iff {n : ℕ} {code : Fin (n + 1) → Fin 7} {ω : ℕ → Fin 7} :
    ω ∈ plane code ↔ ∀ k : Fin (n + 1), ω k.1 = code k := by
  simp [plane_def]

/-- A prefix plane coincides with the word cylinder `PiNat.wordCylinder (List.ofFn code)`. -/
theorem plane_eq_wordCylinder {n : ℕ} (code : Fin (n + 1) → Fin 7) :
    plane code = PiNat.wordCylinder (List.ofFn code) := by
  ext ω
  rw [mem_plane_iff, PiNat.mem_wordCylinder_iff]
  constructor
  · intro h i hi
    rw [List.length_ofFn] at hi
    rw [List.getElem_ofFn]
    exact h ⟨i, hi⟩
  · intro h k
    have hk : k.1 < (List.ofFn code).length := by
      rw [List.length_ofFn]
      exact k.2
    have hk' := h k.1 hk
    rwa [List.getElem_ofFn] at hk'

/-- A length-zero plane coincides with the coordinate hyperplane at step `0`. -/
theorem plane_zero_eq_hyperplane (code : Fin 1 → Fin 7) :
    plane code = hyperplane 0 (code 0) := by
  ext ω
  simp [Fin.forall_fin_one]

/-- Every prefix plane is nonempty. -/
theorem plane_nonempty {n : ℕ} (code : Fin (n + 1) → Fin 7) : (plane code).Nonempty := by
  rw [plane_eq_wordCylinder]
  exact PiNat.wordCylinder_nonempty (List.ofFn code)

/-- Every prefix plane belongs to `eventAlgebra`. -/
theorem plane_mem_eventAlgebra {n : ℕ} (code : Fin (n + 1) → Fin 7) :
    plane code ∈ eventAlgebra := by
  have hbi : plane code = ⋂ k ∈ (Finset.univ : Finset (Fin (n + 1))), hyperplane k.1 (code k) := by
    ext ω
    simp
  rw [hbi]
  exact isSetAlgebra_eventAlgebra.biInter_mem Finset.univ fun k _ ↦
    hyperplane_mem_eventAlgebra k.1 (code k)

/-- Every prefix plane is measurable for the product $\sigma$-algebra on `ℕ → Fin 7`. -/
@[measurability]
theorem measurableSet_plane {n : ℕ} (code : Fin (n + 1) → Fin 7) :
    MeasurableSet (plane code) := by
  rw [plane_eq_wordCylinder]
  exact PiNat.measurableSet_wordCylinder (List.ofFn code)

/-- Predicate asserting that a subset `D : Set (ℕ → Fin 7)` is a prefix plane. -/
def IsPlane (D : Set (ℕ → Fin 7)) : Prop :=
  ∃ (n : ℕ) (code : Fin (n + 1) → Fin 7), D = plane code

/-- Definitional equivalence for `IsPlane`. -/
theorem isPlane_def (D : Set (ℕ → Fin 7)) :
    IsPlane D ↔ ∃ (n : ℕ) (code : Fin (n + 1) → Fin 7), D = plane code :=
  Iff.rfl

@[simp, grind =]
theorem isPlane_iff (D : Set (ℕ → Fin 7)) :
    IsPlane D ↔ ∃ (n : ℕ) (code : Fin (n + 1) → Fin 7), D = plane code :=
  Iff.rfl

/-- Every `plane code` satisfies `IsPlane`. -/
theorem isPlane_plane {n : ℕ} (code : Fin (n + 1) → Fin 7) : IsPlane (plane code) :=
  ⟨n, code, rfl⟩

/-- Every plane is nonempty. -/
theorem IsPlane.nonempty {D : Set (ℕ → Fin 7)} (hD : IsPlane D) : D.Nonempty := by
  obtain ⟨_, code, rfl⟩ := hD
  exact plane_nonempty code

/-- Every plane belongs to `eventAlgebra`. -/
theorem IsPlane.mem_eventAlgebra {D : Set (ℕ → Fin 7)} (hD : IsPlane D) : D ∈ eventAlgebra := by
  obtain ⟨_, code, rfl⟩ := hD
  exact plane_mem_eventAlgebra code

/-- Every plane is measurable for the product $\sigma$-algebra on `ℕ → Fin 7`. -/
theorem IsPlane.measurableSet {D : Set (ℕ → Fin 7)} (hD : IsPlane D) : MeasurableSet D := by
  obtain ⟨_, code, rfl⟩ := hD
  exact measurableSet_plane code

/-- Two prefix planes of equal length coincide if and only if their codes are equal. -/
theorem plane_eq_plane_iff_of_eq {n : ℕ} {c₁ c₂ : Fin (n + 1) → Fin 7} :
    plane c₁ = plane c₂ ↔ c₁ = c₂ := by
  constructor
  · intro h
    obtain ⟨ω, hω₁⟩ := plane_nonempty c₁
    have hω₂ : ω ∈ plane c₂ := h ▸ hω₁
    ext k
    exact congrArg Fin.val ((mem_plane_iff.mp hω₁ k).symm.trans (mem_plane_iff.mp hω₂ k))
  · rintro rfl
    rfl

/-- Equal prefix planes necessarily have the same length index. -/
theorem eq_of_plane_eq_plane {n₁ n₂ : ℕ} {c₁ : Fin (n₁ + 1) → Fin 7}
    {c₂ : Fin (n₂ + 1) → Fin 7} (h : plane c₁ = plane c₂) : n₁ = n₂ := by
  rw [plane_eq_wordCylinder, plane_eq_wordCylinder] at h
  have h₁ : List.ofFn c₂ <+: List.ofFn c₁ := PiNat.wordCylinder_subset_wordCylinder_iff.mp h.subset
  have h₂ : List.ofFn c₁ <+: List.ofFn c₂ :=
    PiNat.wordCylinder_subset_wordCylinder_iff.mp h.symm.subset
  have hlen : (List.ofFn c₁).length = (List.ofFn c₂).length :=
    le_antisymm h₂.length_le h₁.length_le
  simpa using hlen

/-- The unique length index `n` of a plane `D = plane code` (`0` if `D` is not a plane). -/
noncomputable def planeLength (D : Set (ℕ → Fin 7)) : ℕ := by
  classical
  exact if h : IsPlane D then h.choose else 0

/-- The length index of `plane code` is `n`. -/
@[simp]
theorem planeLength_plane {n : ℕ} (code : Fin (n + 1) → Fin 7) :
    planeLength (plane code) = n := by
  classical
  have h : IsPlane (plane code) := isPlane_plane code
  rw [planeLength, dite_eq_left h]
  obtain ⟨c', hc'⟩ := h.choose_spec
  exact (eq_of_plane_eq_plane hc').symm

/-- Existence of a defining code of length `planeLength D + 1` for any plane `D`. -/
theorem exists_code_of_isPlane {D : Set (ℕ → Fin 7)} (hD : IsPlane D) :
    ∃ code : Fin (planeLength D + 1) → Fin 7, D = plane code := by
  obtain ⟨n, code, rfl⟩ := hD
  rw [planeLength_plane]
  exact ⟨code, rfl⟩

/-- The unique defining code `Fin (planeLength D + 1) → Fin 7` of a plane `D`. -/
noncomputable def planeCode {D : Set (ℕ → Fin 7)} (hD : IsPlane D) :
    Fin (planeLength D + 1) → Fin 7 :=
  (exists_code_of_isPlane hD).choose

/-- Reconstructing a plane from `planeCode hD` recovers `D`. -/
@[simp]
theorem plane_planeCode {D : Set (ℕ → Fin 7)} (hD : IsPlane D) :
    plane (planeCode hD) = D :=
  (exists_code_of_isPlane hD).choose_spec.symm

/-- Any code of length `planeLength D + 1` generating `D` equals `planeCode hD`. -/
theorem planeCode_unique {D : Set (ℕ → Fin 7)} (hD : IsPlane D)
    {code : Fin (planeLength D + 1) → Fin 7} (hc : plane code = D) :
    code = planeCode hD :=
  plane_eq_plane_iff_of_eq.mp (hc.trans (plane_planeCode hD).symm)

/-- If two planes of equal length intersect, their codes and sets coincide. -/
theorem plane_inter_nonempty_same {n : ℕ} {c₁ c₂ : Fin (n + 1) → Fin 7}
    (h : (plane c₁ ∩ plane c₂).Nonempty) : c₁ = c₂ ∧ plane c₁ = plane c₂ := by
  obtain ⟨ω, hω₁, hω₂⟩ := h
  have hc : c₁ = c₂ := by
    ext k
    exact congrArg Fin.val ((mem_plane_iff.mp hω₁ k).symm.trans (mem_plane_iff.mp hω₂ k))
  exact ⟨hc, congrArg plane hc⟩

/-- If `m < n` and a longer plane `plane c₁` intersects a shorter plane `plane c₂`, then `c₁`
extends `c₂` and `plane c₁ ⊆ plane c₂`. -/
theorem plane_inter_nonempty_lt {m n : ℕ} {c₁ : Fin (n + 1) → Fin 7}
    {c₂ : Fin (m + 1) → Fin 7} (hmn : m < n) (h : (plane c₁ ∩ plane c₂).Nonempty) :
    (∀ k : Fin (m + 1), c₁ ⟨k.1, by omega⟩ = c₂ k) ∧ plane c₁ ⊆ plane c₂ := by
  obtain ⟨ω, hω₁, hω₂⟩ := h
  have hpre : ∀ k : Fin (m + 1), c₁ ⟨k.1, by omega⟩ = c₂ k := by
    intro k
    exact (mem_plane_iff.mp hω₁ ⟨k.1, by omega⟩).symm.trans (mem_plane_iff.mp hω₂ k)
  refine ⟨hpre, fun x hx ↦ mem_plane_iff.mpr fun k ↦ ?_⟩
  rw [← hpre k]
  exact mem_plane_iff.mp hx ⟨k.1, by omega⟩

/-- If two planes have nonempty intersection, then one is contained in the other. -/
theorem subset_or_subset_of_isPlane_inter_nonempty {D₁ D₂ : Set (ℕ → Fin 7)}
    (h₁ : IsPlane D₁) (h₂ : IsPlane D₂) (h : (D₁ ∩ D₂).Nonempty) :
    D₁ ⊆ D₂ ∨ D₂ ⊆ D₁ := by
  obtain ⟨n₁, c₁, rfl⟩ := h₁
  obtain ⟨n₂, c₂, rfl⟩ := h₂
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · exact Or.inr (plane_inter_nonempty_lt hlt (by rwa [Set.inter_comm])).2
  · exact Or.inl (le_of_eq (plane_inter_nonempty_same h).2)
  · exact Or.inl (plane_inter_nonempty_lt hgt h).2

/-- The intersection of two planes is either empty or a plane. -/
theorem inter_eq_empty_or_isPlane_of_isPlane {D₁ D₂ : Set (ℕ → Fin 7)}
    (h₁ : IsPlane D₁) (h₂ : IsPlane D₂) :
    D₁ ∩ D₂ = ∅ ∨ IsPlane (D₁ ∩ D₂) := by
  by_cases hne : (D₁ ∩ D₂).Nonempty
  · rcases subset_or_subset_of_isPlane_inter_nonempty h₁ h₂ hne with hsub | hsub
    · rw [Set.inter_eq_left.mpr hsub]; exact Or.inr h₁
    · rw [Set.inter_eq_right.mpr hsub]; exact Or.inr h₂
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

/-! ### Finite union representations in the event algebra -/

/-- Distinct planes of the same length index `n` are pairwise disjoint. -/
theorem pairwise_disjoint_plane (n : ℕ) :
    Pairwise (Disjoint on fun c : Fin (n + 1) → Fin 7 ↦ plane c) := by
  intro c₁ c₂ hne
  refine Set.disjoint_iff.mpr fun ω ⟨h₁, h₂⟩ ↦ hne ?_
  exact (plane_inter_nonempty_same ⟨ω, h₁, h₂⟩).1

/-- Every hyperplane `hyperplane n i` is the disjoint union of the length-`n` planes whose
`n`-th coordinate equals `i`. -/
theorem hyperplane_eq_iUnion_plane (n : ℕ) (i : Fin 7) :
    hyperplane n i =
      ⋃ c : {c : Fin (n + 1) → Fin 7 // c ⟨n, Nat.lt_succ_self n⟩ = i}, plane c.1 := by
  ext ω
  simp only [mem_hyperplane_iff, mem_iUnion, mem_plane_iff, Subtype.exists]
  constructor
  · intro hω
    refine ⟨fun k ↦ ω k.1, hω, fun k ↦ rfl⟩
  · rintro ⟨c, hc, hω⟩
    have h := hω ⟨n, Nat.lt_succ_self n⟩
    exact h.trans hc

private def IsFiniteUnionPlanes (A : Set (ℕ → Fin 7)) : Prop :=
  A = ∅ ∨ ∃ (k : ℕ) (D : Fin (k + 1) → Set (ℕ → Fin 7)),
    (∀ j, IsPlane (D j)) ∧ A = ⋃ j, D j

private lemma isFiniteUnionPlanes_of_finite {ι : Type*} [Finite ι] [Nonempty ι]
    (f : ι → Set (ℕ → Fin 7)) (hf : ∀ x, IsPlane (f x)) :
    IsFiniteUnionPlanes (⋃ x, f x) := by
  have := Fintype.ofFinite ι
  let k := Fintype.card ι - 1
  have hk : Fintype.card ι = k + 1 := (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm
  let e : ι ≃ Fin (k + 1) := Fintype.equivFinOfCardEq hk
  refine Or.inr ⟨k, fun j ↦ f (e.symm j), fun j ↦ hf (e.symm j), ?_⟩
  ext ω
  simp only [mem_iUnion]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨e x, by simpa using hx⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, hj⟩⟩

private lemma isFiniteUnionPlanes_of_finset {α : Type*} (s : Finset α)
    (f : α → Set (ℕ → Fin 7)) (hf : ∀ x ∈ s, IsPlane (f x)) :
    IsFiniteUnionPlanes (⋃ x ∈ s, f x) := by
  classical
  by_cases hs : s.Nonempty
  · have : Nonempty ↥s := hs.to_subtype
    have hu : (⋃ x ∈ s, f x) = ⋃ x : ↥s, f x.1 := by
      ext ω
      simp
    rw [hu]
    exact isFiniteUnionPlanes_of_finite (fun x : ↥s ↦ f x.1) fun x ↦ hf x.1 x.2
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp [IsFiniteUnionPlanes]

private lemma isFiniteUnionPlanes_empty : IsFiniteUnionPlanes ∅ :=
  Or.inl rfl

private lemma isFiniteUnionPlanes_univ : IsFiniteUnionPlanes Set.univ := by
  have hu : (Set.univ : Set (ℕ → Fin 7)) = ⋃ j : Fin 7, plane (fun _ : Fin 1 ↦ j) := by
    rw [← iUnion_hyperplane 0]
    refine iUnion_congr fun j ↦ ?_
    exact (plane_zero_eq_hyperplane (fun _ : Fin 1 ↦ j)).symm
  rw [hu]
  exact isFiniteUnionPlanes_of_finite _ fun j ↦ isPlane_plane (fun _ : Fin 1 ↦ j)

private lemma isFiniteUnionPlanes_union {A B : Set (ℕ → Fin 7)}
    (hA : IsFiniteUnionPlanes A) (hB : IsFiniteUnionPlanes B) :
    IsFiniteUnionPlanes (A ∪ B) := by
  rcases hA with rfl | ⟨k₁, D₁, hD₁, rfl⟩
  · simpa using hB
  rcases hB with rfl | ⟨k₂, D₂, hD₂, rfl⟩
  · rw [Set.union_empty]
    exact Or.inr ⟨k₁, D₁, hD₁, rfl⟩
  have hu : (⋃ i, D₁ i) ∪ (⋃ j, D₂ j) = ⋃ x : Fin (k₁ + 1) ⊕ Fin (k₂ + 1), Sum.elim D₁ D₂ x := by
    ext ω
    simp
  rw [hu]
  refine isFiniteUnionPlanes_of_finite _ ?_
  rintro (i | j)
  · exact hD₁ i
  · exact hD₂ j

private lemma isFiniteUnionPlanes_finset_biUnion {α : Type*} (s : Finset α)
    (f : α → Set (ℕ → Fin 7)) (hf : ∀ x ∈ s, IsFiniteUnionPlanes (f x)) :
    IsFiniteUnionPlanes (⋃ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFiniteUnionPlanes_empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert]
    exact isFiniteUnionPlanes_union (hf a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma isFiniteUnionPlanes_inter {A B : Set (ℕ → Fin 7)}
    (hA : IsFiniteUnionPlanes A) (hB : IsFiniteUnionPlanes B) :
    IsFiniteUnionPlanes (A ∩ B) := by
  classical
  rcases hA with rfl | ⟨k₁, D₁, hD₁, rfl⟩
  · simpa using isFiniteUnionPlanes_empty
  rcases hB with rfl | ⟨k₂, D₂, hD₂, rfl⟩
  · simpa using isFiniteUnionPlanes_empty
  let S : Finset (Fin (k₁ + 1) × Fin (k₂ + 1)) :=
    Finset.univ.filter fun p ↦ (D₁ p.1 ∩ D₂ p.2).Nonempty
  have hi : (⋃ i, D₁ i) ∩ (⋃ j, D₂ j) = ⋃ p ∈ S, (D₁ p.1 ∩ D₂ p.2) := by
    ext ω
    simp only [mem_inter_iff, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      exists_prop, S]
    exact ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ ↦ ⟨(i, j), ⟨ω, hi, hj⟩, hi, hj⟩,
      fun ⟨⟨i, j⟩, _, hi, hj⟩ ↦ ⟨⟨i, hi⟩, ⟨j, hj⟩⟩⟩
  rw [hi]
  refine isFiniteUnionPlanes_of_finset S (fun p ↦ D₁ p.1 ∩ D₂ p.2) fun p hp ↦ ?_
  have hne : (D₁ p.1 ∩ D₂ p.2).Nonempty := (Finset.mem_filter.mp hp).2
  rcases inter_eq_empty_or_isPlane_of_isPlane (hD₁ p.1) (hD₂ p.2) with hemp | hpl
  · exact absurd hemp hne.ne_empty
  · exact hpl

private lemma isFiniteUnionPlanes_finset_biInter {α : Type*} (s : Finset α)
    (f : α → Set (ℕ → Fin 7)) (hf : ∀ x ∈ s, IsFiniteUnionPlanes (f x)) :
    IsFiniteUnionPlanes (⋂ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isFiniteUnionPlanes_univ
  | insert a s ha ih =>
    rw [Finset.set_biInter_insert]
    exact isFiniteUnionPlanes_inter (hf a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private lemma isFiniteUnionPlanes_hyperplane (n : ℕ) (i : Fin 7) :
    IsFiniteUnionPlanes (hyperplane n i) := by
  have : Nonempty {c : Fin (n + 1) → Fin 7 // c ⟨n, Nat.lt_succ_self n⟩ = i} :=
    ⟨⟨fun _ ↦ i, rfl⟩⟩
  rw [hyperplane_eq_iUnion_plane n i]
  exact isFiniteUnionPlanes_of_finite _ fun c ↦ isPlane_plane c.1

private lemma isFiniteUnionPlanes_compl_plane {D : Set (ℕ → Fin 7)} (hD : IsPlane D) :
    IsFiniteUnionPlanes Dᶜ := by
  obtain ⟨n, code, rfl⟩ := hD
  have hc : (plane code)ᶜ =
      ⋃ k ∈ (Finset.univ : Finset (Fin (n + 1))), (hyperplane k.1 (code k))ᶜ := by
    rw [plane_def, compl_iInter]
    ext ω
    simp
  rw [hc]
  refine isFiniteUnionPlanes_finset_biUnion Finset.univ _ fun k _ ↦ ?_
  rw [compl_hyperplane]
  exact isFiniteUnionPlanes_finset_biUnion (Finset.univ.erase (code k)) _ fun j _ ↦
    isFiniteUnionPlanes_hyperplane k.1 j

/-- Every set in `eventAlgebra` is either empty or a finite union of planes. -/
theorem eq_empty_or_exists_iUnion_plane_of_mem_eventAlgebra {A : Set (ℕ → Fin 7)}
    (hA : A ∈ eventAlgebra) :
    A = ∅ ∨ ∃ (k : ℕ) (D : Fin (k + 1) → Set (ℕ → Fin 7)),
      (∀ j, IsPlane (D j)) ∧ A = ⋃ j, D j := by
  change IsFiniteUnionPlanes A
  rw [eventAlgebra_def] at hA
  induction hA using MeasureTheory.generateSetAlgebra_induction with
  | base u hu =>
    obtain ⟨n, i, rfl⟩ := hu
    exact isFiniteUnionPlanes_hyperplane n i
  | empty => exact isFiniteUnionPlanes_empty
  | compl u _ ihu =>
    rcases ihu with rfl | ⟨k, D, hD, rfl⟩
    · rw [compl_empty]
      exact isFiniteUnionPlanes_univ
    · have hc : (⋃ j : Fin (k + 1), D j)ᶜ =
          ⋂ j ∈ (Finset.univ : Finset (Fin (k + 1))), (D j)ᶜ := by
        rw [compl_iUnion]
        ext ω
        simp
      rw [hc]
      exact isFiniteUnionPlanes_finset_biInter Finset.univ _ fun j _ ↦
        isFiniteUnionPlanes_compl_plane (hD j)
  | union u v _ _ ihu ihv => exact isFiniteUnionPlanes_union ihu ihv

private lemma exists_pairwise_disjoint_iUnion_plane :
    ∀ (k : ℕ) (D : Fin (k + 1) → Set (ℕ → Fin 7)), (∀ j, IsPlane (D j)) →
      ∃ (m : ℕ) (E : Fin (m + 1) → Set (ℕ → Fin 7)),
        (∀ i, IsPlane (E i)) ∧ Pairwise (Disjoint on E) ∧ (⋃ j, D j) = ⋃ i, E i
  | 0, D, hD => ⟨0, D, hD, fun i j hij ↦ absurd (Fin.ext (by omega)) hij, rfl⟩
  | k + 1, D, hD => by
    classical
    obtain ⟨m, E, hE, hEdisj, hEu⟩ :=
      exists_pairwise_disjoint_iUnion_plane k (fun j : Fin (k + 1) ↦ D j.castSucc)
        fun j ↦ hD j.castSucc
    let P := D (Fin.last (k + 1))
    have hP : IsPlane P := hD (Fin.last (k + 1))
    have hsplit : (⋃ j : Fin (k + 2), D j) = (⋃ i, E i) ∪ P := by
      rw [← hEu]
      ext ω
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨j, hj⟩
        by_cases hlt : j.1 < k + 1
        · exact Or.inl ⟨⟨j.1, hlt⟩, hj⟩
        · have hjlt := j.isLt
          have hjlast : j = Fin.last (k + 1) := Fin.ext (by simp [Fin.last]; omega)
          exact Or.inr (by dsimp only [P]; rwa [← hjlast])
      · rintro (⟨i, hi⟩ | hp)
        · exact ⟨i.castSucc, hi⟩
        · exact ⟨Fin.last (k + 1), hp⟩
    by_cases hcov : ∃ i : Fin (m + 1), P ⊆ E i
    · obtain ⟨i₀, hi₀⟩ := hcov
      refine ⟨m, E, hE, hEdisj, ?_⟩
      rw [hsplit, Set.union_eq_left.mpr (hi₀.trans (Set.subset_iUnion E i₀))]
    · push Not at hcov
      let S : Finset (Fin (m + 1)) := Finset.univ.filter fun i ↦ Disjoint (E i) P
      have hnotS : ∀ i : Fin (m + 1), i ∉ S → E i ⊆ P := by
        intro i hi
        have hnd : ¬ Disjoint (E i) P := fun hd ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hd⟩)
        have hne : (E i ∩ P).Nonempty := Set.not_disjoint_iff_nonempty_inter.mp hnd
        rcases subset_or_subset_of_isPlane_inter_nonempty (hE i) hP hne with hsub | hsub
        · exact hsub
        · exact absurd hsub (hcov i)
      let F : ↥S ⊕ Unit → Set (ℕ → Fin 7) := Sum.elim (fun i ↦ E i.1) (fun _ ↦ P)
      have hF : ∀ x, IsPlane (F x) := by
        rintro (i | ⟨⟩)
        · exact hE i.1
        · exact hP
      have hFdisj : Pairwise (Disjoint on F) := by
        rintro (i₁ | ⟨⟩) (i₂ | ⟨⟩) hne
        · exact hEdisj fun h ↦ hne (congrArg Sum.inl (Subtype.ext h))
        · exact (Finset.mem_filter.mp i₁.2).2
        · exact (Finset.mem_filter.mp i₂.2).2.symm
        · exact absurd rfl hne
      have hFu : (⋃ j, D j) = ⋃ x, F x := by
        rw [hsplit]
        ext ω
        simp only [mem_union, mem_iUnion, Sum.exists, F, Sum.elim_inl, Sum.elim_inr,
          exists_const, Subtype.exists]
        constructor
        · rintro (⟨i, hi⟩ | hp)
          · by_cases hiS : i ∈ S
            · exact Or.inl ⟨i, hiS, hi⟩
            · exact Or.inr (hnotS i hiS hi)
          · exact Or.inr hp
        · rintro (⟨i, _, hi⟩ | hp)
          · exact Or.inl ⟨i, hi⟩
          · exact Or.inr hp
      let r := Fintype.card (↥S ⊕ Unit) - 1
      have hr : Fintype.card (↥S ⊕ Unit) = r + 1 :=
        (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm
      let e : (↥S ⊕ Unit) ≃ Fin (r + 1) := Fintype.equivFinOfCardEq hr
      refine ⟨r, fun j ↦ F (e.symm j), fun j ↦ hF (e.symm j),
        fun j₁ j₂ hne ↦ hFdisj (e.symm.injective.ne hne), ?_⟩
      rw [hFu]
      ext ω
      simp only [mem_iUnion]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨e x, by simpa using hx⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, hj⟩⟩

/-- Every set in `eventAlgebra` is either empty or a finite union of pairwise disjoint planes. -/
theorem eq_empty_or_exists_pairwise_disjoint_iUnion_plane_of_mem_eventAlgebra
    {A : Set (ℕ → Fin 7)} (hA : A ∈ eventAlgebra) :
    A = ∅ ∨ ∃ (k : ℕ) (D : Fin (k + 1) → Set (ℕ → Fin 7)),
      (∀ j, IsPlane (D j)) ∧ Pairwise (Disjoint on D) ∧ A = ⋃ j, D j := by
  rcases eq_empty_or_exists_iUnion_plane_of_mem_eventAlgebra hA with rfl | ⟨k, D, hD, rfl⟩
  · exact Or.inl rfl
  · obtain ⟨m, E, hE, hEdisj, hEq⟩ := exists_pairwise_disjoint_iUnion_plane k D hD
    exact Or.inr ⟨m, E, hE, hEdisj, hEq⟩

end Papers.arxiv_2203_01390
