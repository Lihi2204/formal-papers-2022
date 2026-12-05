module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. Fabian, A. Ioffe, and J. P. Revalski,
"A general scheme for separably reducible properties", arXiv:2205.01599 (v1),
https://arxiv.org/abs/2205.01599. Original paper copyright (c) 2022 M. Fabian, A. Ioffe, and
J. P. Revalski, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of CC BY 4.0; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.RichFamily
public import Mathlib.Analysis.Normed.Lp.lpSpace

import Mathlib.Analysis.Real.Cardinality

/-!
# Rich Families of Closed Separable Subspaces

This module recalls the paper-independent rich-family and rational-span foundation from
`PaperLib.Topology.MetricSpace.RichFamily` into `namespace Papers.arxiv_2205_01599` and
exhibits the concrete non-separable Banach space witness `lp (fun _ : ℝ ↦ ℝ) 2` on which every
member of any rich subset or subspace family is proper. All results are proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2205_01599.IsRichFamily`, `Papers.arxiv_2205_01599.isRichFamily_iff`:
  rich families of closed separable subsets of a topological space.
- `Papers.arxiv_2205_01599.isRichFamily_closedSeparable`,
  `Papers.arxiv_2205_01599.richFamily_sUnion_eq_univ`,
  `Papers.arxiv_2205_01599.richFamily_iInter`,
  `Papers.arxiv_2205_01599.richFamily_iInter_nat`,
  `Papers.arxiv_2205_01599.richFamily_inter`: covering property and countable/binary intersection
  permanence for rich families.
- `Papers.arxiv_2205_01599.IsRichSubspaceFamily`,
  `Papers.arxiv_2205_01599.isRichSubspaceFamily_iff`,
  `Papers.arxiv_2205_01599.isRichSubspaceFamily_closedSeparable`,
  `Papers.arxiv_2205_01599.richSubspaceFamily_iSup_eq_top`,
  `Papers.arxiv_2205_01599.richSubspaceFamily_iInter`,
  `Papers.arxiv_2205_01599.richSubspaceFamily_iInter_nat`,
  `Papers.arxiv_2205_01599.richSubspaceFamily_inter`: rich families of closed separable linear
  subspaces and their countable/binary intersection permanence.
- `Papers.arxiv_2205_01599.qSpanSet`, `Papers.arxiv_2205_01599.qSpanSet_countable`,
  `Papers.arxiv_2205_01599.exists_mem_qSpanSet_norm_sub_lt`,
  `Papers.arxiv_2205_01599.closure_qSpanSet`,
  `Papers.arxiv_2205_01599.isSeparable_topologicalClosure_span`: countable rational linear
  combinations and density in the closure of the real linear span.
- `Papers.arxiv_2205_01599.not_separableSpace_lp_real_two`,
  `Papers.arxiv_2205_01599.ne_univ_of_mem_isRichFamily_lp_real_two`,
  `Papers.arxiv_2205_01599.ne_top_of_mem_isRichSubspaceFamily_lp_real_two`: non-separability of
  `ℓ²(ℝ)` and properness of every member of any rich subset or subspace family on `ℓ²(ℝ)`.

## Source correspondence

Anchored to M. Fabian, A. Ioffe, and J. P. Revalski, *A general scheme for separably reducible
properties*, `arXiv:2205.01599v1`:

- Section 1, lines 92–99 (covering property and definition of rich family):
  `Papers.arxiv_2205_01599.IsRichFamily`,
  `Papers.arxiv_2205_01599.richFamily_sUnion_eq_univ`,
  `Papers.arxiv_2205_01599.isRichFamily_closedSeparable`.
- Section 1, Proposition 1.1 (, lines 102–104):
  `Papers.arxiv_2205_01599.richFamily_iInter`,
  `Papers.arxiv_2205_01599.richFamily_iInter_nat`,
  `Papers.arxiv_2205_01599.richFamily_inter`.
- Section 1, line 106 & Section 2, Remark 2.2 (lines 228–231, closed separable linear subspaces
  and rational linear combinations): `Papers.arxiv_2205_01599.IsRichSubspaceFamily`,
  `Papers.arxiv_2205_01599.richSubspaceFamily_iInter`,
  `Papers.arxiv_2205_01599.qSpanSet`,
  `Papers.arxiv_2205_01599.exists_mem_qSpanSet_norm_sub_lt`,
  `Papers.arxiv_2205_01599.isSeparable_topologicalClosure_span`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2205_01599

/-- A family `ℛ` of subsets of a topological space `X` is a *rich family* of closed separable
subsets if every member of `ℛ` is closed and separable, every separable subset of `X` is contained
in some member of `ℛ`, and `ℛ` is closed under closures of unions of monotone sequences in `ℛ`. -/
public abbrev IsRichFamily := @TopologicalSpace.IsRichFamily

/-- A family `ℛ` of real linear subspaces of a real seminormed space `E` is a *rich subspace
family* if every member of `ℛ` is closed and separable, every separable linear subspace of `E` is
contained in some member of `ℛ`, and `ℛ` is closed under taking the topological closure of the
supremum of any monotone sequence in `ℛ`. -/
public abbrev IsRichSubspaceFamily := @Submodule.IsRichSubspaceFamily

/-- The set of all finite `ℚ`-linear combinations of elements of a subset `B` of a real seminormed
space `E`. -/
public abbrev qSpanSet := @Submodule.qSpanSet

/-- Definitional equality characterizing `qSpanSet`. -/
public theorem qSpanSet_def {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Set E) :
    qSpanSet B = Set.range fun f : B →₀ ℚ ↦ f.sum fun x q ↦ (q : ℝ) • x.1 :=
  Submodule.qSpanSet_def B

/-- Characterization of `IsRichFamily` in terms of closedness, separability, cofinality, and
`σ`-closedness. -/
public theorem isRichFamily_iff {X : Type*} [TopologicalSpace X] {ℛ : Set (Set X)} :
    IsRichFamily ℛ ↔
      (∀ Y ∈ ℛ, IsClosed Y ∧ TopologicalSpace.IsSeparable Y) ∧
      (∀ Y₀ : Set X, TopologicalSpace.IsSeparable Y₀ → ∃ Y ∈ ℛ, Y₀ ⊆ Y) ∧
      (∀ Y : ℕ → Set X, Monotone Y → (∀ n, Y n ∈ ℛ) → closure (⋃ n, Y n) ∈ ℛ) :=
  TopologicalSpace.isRichFamily_iff

/-- Characterization of `IsRichSubspaceFamily` in terms of closedness, separability, cofinality,
and `σ`-closedness. -/
public theorem isRichSubspaceFamily_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ℛ : Set (Submodule ℝ E)} :
    IsRichSubspaceFamily ℛ ↔
      (∀ W ∈ ℛ, IsClosed (W : Set E) ∧ TopologicalSpace.IsSeparable (W : Set E)) ∧
      (∀ W₀ : Submodule ℝ E, TopologicalSpace.IsSeparable (W₀ : Set E) → ∃ W ∈ ℛ, W₀ ≤ W) ∧
      (∀ W : ℕ → Submodule ℝ E, Monotone W → (∀ n, W n ∈ ℛ) →
        (⨆ n, W n).topologicalClosure ∈ ℛ) :=
  Submodule.isRichSubspaceFamily_iff

/-- The family of all closed separable subsets of a topological space is a rich family. -/
public theorem isRichFamily_closedSeparable {X : Type*} [TopologicalSpace X] :
    IsRichFamily {Y : Set X | IsClosed Y ∧ TopologicalSpace.IsSeparable Y} :=
  TopologicalSpace.isRichFamily_closedSeparable

/-- Every rich family of closed separable subsets covers the ambient space `X`. -/
public theorem richFamily_sUnion_eq_univ {X : Type*} [TopologicalSpace X] {ℛ : Set (Set X)}
    (h : IsRichFamily ℛ) : ⋃₀ ℛ = Set.univ :=
  TopologicalSpace.IsRichFamily.sUnion_eq_univ h

/-- The intersection of a nonempty countable collection of rich families of closed separable
subsets of `X` is again a rich family. -/
public theorem richFamily_iInter {X : Type*} [TopologicalSpace X] {ι : Type*} [Countable ι]
    [Nonempty ι] {ℛ : ι → Set (Set X)} (hℛ : ∀ i, IsRichFamily (ℛ i)) :
    IsRichFamily (⋂ i, ℛ i) :=
  TopologicalSpace.IsRichFamily.iInter hℛ

/-- The intersection of a sequence of rich families of closed separable subsets of `X` is a rich
family. -/
public theorem richFamily_iInter_nat {X : Type*} [TopologicalSpace X] {ℛ : ℕ → Set (Set X)}
    (hℛ : ∀ n, IsRichFamily (ℛ n)) : IsRichFamily (⋂ n, ℛ n) :=
  TopologicalSpace.IsRichFamily.iInter_nat hℛ

/-- The intersection of two rich families of closed separable subsets of `X` is a rich family. -/
public theorem richFamily_inter {X : Type*} [TopologicalSpace X] {ℛ₁ ℛ₂ : Set (Set X)}
    (h₁ : IsRichFamily ℛ₁) (h₂ : IsRichFamily ℛ₂) : IsRichFamily (ℛ₁ ∩ ℛ₂) :=
  TopologicalSpace.IsRichFamily.inter h₁ h₂

/-- The family of all closed separable real linear subspaces of `E` is a rich subspace family. -/
public theorem isRichSubspaceFamily_closedSeparable {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] :
    IsRichSubspaceFamily
      {W : Submodule ℝ E | IsClosed (W : Set E) ∧ TopologicalSpace.IsSeparable (W : Set E)} :=
  Submodule.isRichSubspaceFamily_closedSeparable

/-- Every rich subspace family spans the entire space `E`. -/
public theorem richSubspaceFamily_iSup_eq_top {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {ℛ : Set (Submodule ℝ E)} (h : IsRichSubspaceFamily ℛ) :
    ⨆ W ∈ ℛ, W = ⊤ :=
  Submodule.IsRichSubspaceFamily.iSup_eq_top h

/-- The intersection of a nonempty countable collection of rich subspace families on `E` is again a
rich subspace family. -/
public theorem richSubspaceFamily_iInter {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Countable ι] [Nonempty ι] {ℛ : ι → Set (Submodule ℝ E)}
    (hℛ : ∀ i, IsRichSubspaceFamily (ℛ i)) : IsRichSubspaceFamily (⋂ i, ℛ i) :=
  Submodule.IsRichSubspaceFamily.iInter hℛ

/-- The intersection of a sequence of rich subspace families on `E` is a rich subspace
family. -/
public theorem richSubspaceFamily_iInter_nat {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {ℛ : ℕ → Set (Submodule ℝ E)} (hℛ : ∀ n, IsRichSubspaceFamily (ℛ n)) :
    IsRichSubspaceFamily (⋂ n, ℛ n) :=
  Submodule.IsRichSubspaceFamily.iInter_nat hℛ

/-- The intersection of two rich subspace families on `E` is a rich subspace family. -/
public theorem richSubspaceFamily_inter {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ℛ₁ ℛ₂ : Set (Submodule ℝ E)} (h₁ : IsRichSubspaceFamily ℛ₁) (h₂ : IsRichSubspaceFamily ℛ₂) :
    IsRichSubspaceFamily (ℛ₁ ∩ ℛ₂) :=
  Submodule.IsRichSubspaceFamily.inter h₁ h₂

/-- If `B` is countable, then the set `qSpanSet B` of finite `ℚ`-linear combinations over `B` is
countable. -/
public theorem qSpanSet_countable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Set E} (hB : B.Countable) : (qSpanSet B).Countable :=
  Submodule.qSpanSet_countable hB

/-- Every vector in the topological closure of `Submodule.span ℝ B` can be approximated arbitrarily
closely in seminorm by elements of `qSpanSet B`. -/
public theorem exists_mem_qSpanSet_norm_sub_lt {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {B : Set E} {x : E} (hx : x ∈ (Submodule.span ℝ B).topologicalClosure)
    {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ qSpanSet B, ‖x - y‖ < ε :=
  Submodule.exists_mem_qSpanSet_norm_sub_lt hx hε

/-- The closure of `qSpanSet B` coincides with the underlying set of the topological closure of
`Submodule.span ℝ B`. -/
public theorem closure_qSpanSet {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Set E) :
    closure (qSpanSet B) =
      (((Submodule.span ℝ B).topologicalClosure : Submodule ℝ E) : Set E) :=
  Submodule.closure_qSpanSet B

/-- If `B` is a countable subset of `E`, then the topological closure of `Submodule.span ℝ B` is a
separable subset of `E`. -/
public theorem isSeparable_topologicalClosure_span {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {B : Set E} (hB : B.Countable) :
    TopologicalSpace.IsSeparable
      (((Submodule.span ℝ B).topologicalClosure : Submodule ℝ E) : Set E) :=
  Submodule.isSeparable_topologicalClosure_span hB

/-- The uncountably-indexed real Banach space `ℓ²(ℝ)` is not separable. -/
public theorem not_separableSpace_lp_real_two :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℝ ↦ ℝ) 2) := by
  rintro ⟨D, hD_cnt, hD_dense⟩
  let e : ℝ → lp (fun _ : ℝ ↦ ℝ) 2 := fun t ↦ lp.single 2 t (1 : ℝ)
  have hdist : ∀ {s t : ℝ}, s ≠ t → (1 : ℝ) ≤ dist (e s) (e t) := by
    intro s t hst
    have hcoord : (e s - e t) s = 1 := by
      simp [e, lp.single_apply, Pi.single_eq_same, Pi.single_eq_of_ne hst]
    have hle := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (e s - e t) s
    rw [dist_eq_norm]
    simpa only [hcoord, norm_one] using hle
  have hex : ∀ t : ℝ, ∃ d : D, dist (e t) d.1 < 1 / 2 := fun t ↦ by
    obtain ⟨d, hdball, hdD⟩ := Metric.dense_iff.mp hD_dense (e t) (1 / 2) (by norm_num)
    exact ⟨⟨d, hdD⟩, by simpa only [Metric.mem_ball, dist_comm] using hdball⟩
  choose f hf using hex
  have hfinj : Function.Injective f := by
    intro s t hst_eq
    by_contra hne
    have h1 : (1 : ℝ) ≤ dist (e s) (e t) := hdist hne
    have htri : dist (e s) (e t) ≤ dist (e s) (f s).1 + dist (f s).1 (e t) :=
      dist_triangle (e s) (f s).1 (e t)
    have hft : dist (f s).1 (e t) < 1 / 2 := by
      rw [hst_eq, dist_comm]
      exact hf t
    linarith [hf s]
  have : Countable D := hD_cnt.to_subtype
  exact not_countable hfinj.countable

/-- On the non-separable Banach space `ℓ²(ℝ)`, every member of any rich family of closed separable
subsets is a proper subset of `ℓ²(ℝ)`. -/
public theorem ne_univ_of_mem_isRichFamily_lp_real_two
    {ℛ : Set (Set (lp (fun _ : ℝ ↦ ℝ) 2))} (hℛ : IsRichFamily ℛ)
    {Y : Set (lp (fun _ : ℝ ↦ ℝ) 2)} (hY : Y ∈ ℛ) : Y ≠ Set.univ := by
  rintro rfl
  exact not_separableSpace_lp_real_two
    (TopologicalSpace.isSeparable_univ_iff.mp
      (TopologicalSpace.IsRichFamily.isSeparable hℛ hY))

/-- On the non-separable Banach space `ℓ²(ℝ)`, every member of any rich family of closed separable
linear subspaces is a proper subspace of `ℓ²(ℝ)`. -/
public theorem ne_top_of_mem_isRichSubspaceFamily_lp_real_two
    {ℛ : Set (Submodule ℝ (lp (fun _ : ℝ ↦ ℝ) 2))} (hℛ : IsRichSubspaceFamily ℛ)
    {W : Submodule ℝ (lp (fun _ : ℝ ↦ ℝ) 2)} (hW : W ∈ ℛ) : W ≠ ⊤ := by
  rintro rfl
  have hsep : TopologicalSpace.IsSeparable (Set.univ : Set (lp (fun _ : ℝ ↦ ℝ) 2)) := by
    simpa only [Submodule.top_coe] using Submodule.IsRichSubspaceFamily.isSeparable hℛ hW
  exact not_separableSpace_lp_real_two (TopologicalSpace.isSeparable_univ_iff.mp hsep)

end Papers.arxiv_2205_01599
