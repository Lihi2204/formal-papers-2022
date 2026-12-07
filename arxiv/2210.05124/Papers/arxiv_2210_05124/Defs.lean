module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram Bundles: A
Multidimensional Generalization of Vineyards", arXiv:2210.05124 (v2),
https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.AlgebraicTopology.PersistentHomology.BoundedInterleaving.PersistentBetti
public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialDiagram
public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.ContinuousAffineMap
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic

import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.LocallyFinite
import PaperLib.AlgebraicTopology.PersistentHomology.FiberedBarcode
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic

/-!
# Persistence Diagram Bundles: Core Definitions, Cellular Sheaves, and Stratifications

Foundational definitions and constructions of Hickok (`arXiv:2210.05124v2`, Sections 2.1–2.3, 2.5,
3, 4.0, and 5.0): Vietoris–Rips weights, simplex orders and compatible indexings, homological
persistence diagrams in `EReal × EReal` over `ZMod 2`, cell complexes and cellular sheaves, fibered
filtration functions and PD bundles, base-space stratifications, and bundle sections.

## Main declarations
- `Papers.arxiv_2210_05124.vietorisRipsWeight`, `Papers.arxiv_2210_05124.simplexOrder`,
  `Papers.arxiv_2210_05124.IsCompatibleSimplexIndexing`,
  `Papers.arxiv_2210_05124.inducedSimplexIndexing`, `Papers.arxiv_2210_05124.prefixComplex`.
- `Papers.arxiv_2210_05124.homologicalMultiplicity`,
  `Papers.arxiv_2210_05124.offDiagPersistenceMultiset`,
  `Papers.arxiv_2210_05124.persistenceDiagramSet`, `Papers.arxiv_2210_05124.CellComplex`,
  `Papers.arxiv_2210_05124.SetCellularSheaf`, `Papers.arxiv_2210_05124.FiberedFiltration`,
  `Papers.arxiv_2210_05124.PDBundle`, `Papers.arxiv_2210_05124.IsPiecewiseLinearFiltration`,
  `Papers.arxiv_2210_05124.ManifoldStratification`, `Papers.arxiv_2210_05124.GlobalSection`,
  `Papers.arxiv_2210_05124.HasVineDecomposition`,
  `Papers.arxiv_2210_05124.HasMultisetVineDecomposition`.

## Source correspondence
- Source file: `theory.tex` (`arXiv:2210.05124v2`)
- Section 2, Section 2.2: `vietorisRipsWeight`, `diagramDiagonal`,
  `strictWeightSublevel`, `inclusionBetti`, `homologicalMultiplicity`, `offDiagPersistenceMultiset`,
  `persistenceDiagramSet`.
- Definition 2.1, Definition 2.2: `simplexOrder`, `simplexOrder_eq_iff`,
  `IsFaceCompatibleOrder`, `exists_faceCompatibleIndexing`, `IsCompatibleSimplexIndexing`,
  `inducedSimplexIndexing`, `inducedSimplexIndexing_unique`, `isCompatibleSimplexIndexing_induced`,
  `prefixComplex`, `weightSublevel_eq_prefixComplex`,
  `inducedSimplexIndexing_eq_of_simplexOrder_eq`.
- Eq. (5), Definition 3.4:
  `CellComplex`, `CellularSheaf`, `SetCellularSheaf`, `FiberedFiltration`, `TotalSpace`,
  `bundleProj`, `PDBundle`, `IsPiecewiseLinearFiltration`.
- Example 3.5, Eq. (3): `vietorisRipsFiberedFiltration`,
  `rgbWeightComplex`, `mem_rgbWeightComplex_space_iff`, `rgbSinglePixelFiltration`,
  `isPiecewiseLinearFiltration_rgbSinglePixel`,
  `lowerStarFiberedFiltration`, `Multifiltration`, `exists_fiberedFiltration_not_jointlyMonotone`,
  `fiberedBarcodeFiltration`, `ManifoldStratification`, `LocalSection`, `GlobalSection`,
  `HasVineDecomposition`, `HasMultisetVineDecomposition`,
  `HasMultisetVineDecomposition.hasVineDecomposition`,
  `exists_nontrivialGlobalSection_of_hasVineDecomposition`.

## Formalization notes
None.
-/

public section
namespace Papers.arxiv_2210_05124
open CategoryTheory Set Topology
open scoped ContDiff Manifold
universe u v

/-! ### 1. Vietoris–Rips weights, simplex orders, and compatible simplex indexings -/

/-- Vietoris–Rips filtration weight `(1 / 2) * max_{j, k ∈ σ} dist (pts j) (pts k)` on `Fin M`. -/
noncomputable def vietorisRipsWeight {X : Type*} [PseudoMetricSpace X] {M : ℕ} (pts : Fin M → X)
    (σ : Finset (Fin M)) : ℝ :=
  (1 / 2 : ℝ) * if h : (σ ×ˢ σ).Nonempty then
    ((σ ×ˢ σ).image fun jk ↦ dist (pts jk.1) (pts jk.2)).max' (h.image _) else 0

/-- The Vietoris–Rips weight is face-monotone on `(⊤ : PreAbstractSimplicialComplex (Fin M))`. -/
theorem isFaceMonotone_vietorisRipsWeight {X : Type*} [PseudoMetricSpace X] {M : ℕ}
    (pts : Fin M → X) :
    (⊤ : PreAbstractSimplicialComplex (Fin M)).IsFaceMonotone (vietorisRipsWeight pts) := by
  intro σ τ _ hτ hτσ
  rw [vietorisRipsWeight, vietorisRipsWeight, dite_eq_left (hτ.product hτ),
    dite_eq_left ((hτ.mono hτσ).product (hτ.mono hτσ))]
  refine mul_le_mul_of_nonneg_left (Finset.max'_le _ _ _ fun y hy ↦ ?_) (by norm_num)
  exact Finset.le_max' _ y (Finset.image_subset_image (Finset.product_subset_product hτσ hτσ) hy)

private lemma finset_max'_image_eq_sup' {α : Type*} (s : Finset α) (hs : s.Nonempty) (g : α → ℝ) :
    (s.image g).max' (hs.image g) = s.sup' hs g := by
  refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_)
    (Finset.sup'_le hs g fun x hx ↦ Finset.le_max' _ _ (Finset.mem_image_of_mem g hx))
  rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩; exact Finset.le_sup' g hx

private lemma continuous_finset_sup'_real {B α : Type*} [TopologicalSpace B] (s : Finset α)
    (hs : s.Nonempty) {g : α → B → ℝ} (hg : ∀ a ∈ s, Continuous (g a)) :
    Continuous fun p ↦ s.sup' hs (fun a ↦ g a p) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    have h_eq : (fun p ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun x ↦ g x p)) =
        fun p ↦ max (g a p) (t.sup' ht (fun x ↦ g x p)) := funext fun _ ↦ Finset.sup'_cons ht _
    exact h_eq ▸ (hg a (Finset.mem_cons_self a t)).max
      (ih fun x hx ↦ hg x (Finset.mem_cons_of_mem hx))

/-- Continuity of `p ↦ vietorisRipsWeight (pts p) σ` for continuous trajectories `pts`. -/
theorem continuous_vietorisRipsWeight {B X : Type*} [TopologicalSpace B] [PseudoMetricSpace X]
    {M : ℕ} {pts : B → Fin M → X} (hpts : ∀ j : Fin M, Continuous fun p ↦ pts p j)
    (σ : Finset (Fin M)) : Continuous fun p ↦ vietorisRipsWeight (pts p) σ := by
  by_cases h : (σ ×ˢ σ).Nonempty
  · have h_eq : (fun p ↦ vietorisRipsWeight (pts p) σ) =
        fun p ↦ (1 / 2 : ℝ) * (σ ×ˢ σ).sup' h (fun jk ↦ dist (pts p jk.1) (pts p jk.2)) := by
      ext p; rw [vietorisRipsWeight, dite_eq_left h, finset_max'_image_eq_sup']
    exact h_eq ▸ continuous_const.mul
      (continuous_finset_sup'_real (σ ×ˢ σ) h fun jk _ ↦ (hpts jk.1).dist (hpts jk.2))
  · have h_eq : (fun p ↦ vietorisRipsWeight (pts p) σ) = fun _ ↦ 0 := by
      ext p; simp [vietorisRipsWeight, h]
    exact h_eq ▸ continuous_const

section SimplexOrdersAndIndexings
variable {V : Type*} {N : ℕ} {K : PreAbstractSimplicialComplex V}

/-- Strict partial order `≺_f` on `Face K` induced by `f : Finset V → ℝ` (`σ ≺_f τ ↔ f σ < f τ`). -/
@[expose] def simplexOrder (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ)
    (σ τ : TauCeti.SetLike.Face K) : Prop := f σ.1 < f τ.1
lemma simplexOrder_def (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ)
    (σ τ : TauCeti.SetLike.Face K) : simplexOrder K f σ τ = (f σ.1 < f τ.1) := by rfl
@[simp, grind =] lemma simplexOrder_iff {f : Finset V → ℝ} {σ τ : TauCeti.SetLike.Face K} :
    simplexOrder K f σ τ ↔ f σ.1 < f τ.1 := Iff.rfl

/-- Every `simplexOrder K f` is a strict weak order on `TauCeti.SetLike.Face K`. -/
theorem isStrictWeakOrder_simplexOrder (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ) :
    IsStrictWeakOrder (TauCeti.SetLike.Face K) (simplexOrder K f) where
  irrefl σ := lt_irrefl (f σ.1)
  trans _ _ _ := lt_trans
  incomp_trans _ _ _ h₁ h₂ := by
    simp only [simplexOrder_iff, not_lt] at h₁ h₂ ⊢; exact ⟨by linarith, by linarith⟩

/-- Two functions have equal `simplexOrder` iff they agree on all `<` and `=` relations on `K`. -/
theorem simplexOrder_eq_iff {f₁ f₂ : Finset V → ℝ} :
    simplexOrder K f₁ = simplexOrder K f₂ ↔
      (∀ σ τ : TauCeti.SetLike.Face K, f₁ σ.1 < f₁ τ.1 ↔ f₂ σ.1 < f₂ τ.1) ∧
        (∀ σ τ : TauCeti.SetLike.Face K, f₁ σ.1 = f₁ τ.1 ↔ f₂ σ.1 = f₂ τ.1) := by
  refine ⟨fun h ↦ ?_, fun ⟨hlt, _⟩ ↦ funext fun σ ↦ funext fun τ ↦ propext (hlt σ τ)⟩
  have hlt : ∀ σ τ : TauCeti.SetLike.Face K, f₁ σ.1 < f₁ τ.1 ↔ f₂ σ.1 < f₂ τ.1 := fun σ τ ↦ by
    simpa only [simplexOrder_iff] using Iff.of_eq (congrFun (congrFun h σ) τ)
  refine ⟨hlt, fun σ τ ↦ ?_⟩
  rw [eq_iff_le_not_lt, eq_iff_le_not_lt, ← not_lt, ← not_lt, hlt σ τ, hlt τ σ]

/-- An indexing `idx : Face K ≃ Fin N` is face-compatible if `σ.1 ⊂ τ.1 → idx σ < idx τ`. -/
@[expose] def IsFaceCompatibleOrder (K : PreAbstractSimplicialComplex V)
    (idx : TauCeti.SetLike.Face K ≃ Fin N) : Prop :=
  ∀ σ τ : TauCeti.SetLike.Face K, σ.1 ⊂ τ.1 → idx σ < idx τ

/-- Compatible simplex indexing for `f`: `idx σ < idx τ` whenever `f σ < f τ` or `σ ⊂ τ`. -/
@[expose] def IsCompatibleSimplexIndexing (K : PreAbstractSimplicialComplex V) (f : Finset V → ℝ)
    (idx : TauCeti.SetLike.Face K ≃ Fin N) : Prop :=
  ∀ σ τ : TauCeti.SetLike.Face K, (simplexOrder K f σ τ ∨ σ.1 ⊂ τ.1) → idx σ < idx τ

/-- Every compatible simplex indexing is face-compatible. -/
theorem IsCompatibleSimplexIndexing.isFaceCompatibleOrder {f : Finset V → ℝ}
    {idx : TauCeti.SetLike.Face K ≃ Fin N} (h : IsCompatibleSimplexIndexing K f idx) :
    IsFaceCompatibleOrder K idx := fun σ τ hστ ↦ h σ τ (Or.inr hστ)

/-- Induced simplex indexing ordering faces by `f` and breaking ties via `idx₀`. -/
noncomputable def inducedSimplexIndexing (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → ℝ) : TauCeti.SetLike.Face K ≃ Fin N :=
  idx₀.trans (Tuple.sort fun i : Fin N ↦ f (idx₀.symm i).1).symm

/-- Lexicographic order characterization of `inducedSimplexIndexing idx₀ f`. -/
theorem inducedSimplexIndexing_lt_iff (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → ℝ)
    (σ τ : TauCeti.SetLike.Face K) :
    inducedSimplexIndexing idx₀ f σ < inducedSimplexIndexing idx₀ f τ ↔
      f σ.1 < f τ.1 ∨ (f σ.1 = f τ.1 ∧ idx₀ σ < idx₀ τ) := by
  let g : Fin N → ℝ := fun i ↦ f (idx₀.symm i).1
  let π : Equiv.Perm (Fin N) := Tuple.sort g
  have hsm : StrictMono (π.trans (Tuple.graphEquiv₁ g)) := Tuple.eq_sort_iff'.mp rfl
  change π.symm (idx₀ σ) < π.symm (idx₀ τ) ↔ _; rw [← hsm.lt_iff_lt]
  change toLex (g (π (π.symm (idx₀ σ))), π (π.symm (idx₀ σ))) <
    toLex (g (π (π.symm (idx₀ τ))), π (π.symm (idx₀ τ))) ↔ _
  simp only [Prod.Lex.toLex_lt_toLex, g, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- Uniqueness of `inducedSimplexIndexing` from its lexicographic order characterization. -/
theorem inducedSimplexIndexing_unique (idx₀ idx : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → ℝ) (h : ∀ σ τ : TauCeti.SetLike.Face K,
      idx σ < idx τ ↔ f σ.1 < f τ.1 ∨ (f σ.1 = f τ.1 ∧ idx₀ σ < idx₀ τ)) :
    idx = inducedSimplexIndexing idx₀ f := by
  let e : Equiv.Perm (Fin N) := (inducedSimplexIndexing idx₀ f).symm.trans idx
  have hmono : Monotone e := StrictMono.monotone fun i j hij ↦ by
    change idx ((inducedSimplexIndexing idx₀ f).symm i) <
      idx ((inducedSimplexIndexing idx₀ f).symm j)
    rw [h, ← inducedSimplexIndexing_lt_iff idx₀ f]; simpa using hij
  have he : e = 1 := (_root_.Equiv.Perm.monotone_iff e).mp hmono
  exact Equiv.ext fun σ ↦ by simpa [e] using Equiv.congr_fun he (inducedSimplexIndexing idx₀ f σ)

/-- Every finite simplicial precomplex admits an intrinsic face-compatible indexing. -/
theorem exists_faceCompatibleIndexing (hK : K.faces.Finite) :
    ∃ idx : TauCeti.SetLike.Face K ≃ Fin hK.toFinset.card, IsFaceCompatibleOrder K idx := by
  classical
  let eFace : TauCeti.SetLike.Face K ≃ {σ : Finset V // σ ∈ hK.toFinset} :=
    ⟨fun σ ↦ ⟨σ.1, hK.mem_toFinset.mpr σ.2⟩, fun σ ↦ ⟨σ.1, hK.mem_toFinset.mp σ.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  let e₀ := eFace.trans (Fintype.equivFinOfCardEq (Fintype.card_coe hK.toFinset))
  exact ⟨inducedSimplexIndexing e₀ (fun σ ↦ (σ.card : ℝ)), fun _ _ hστ ↦
    (inducedSimplexIndexing_lt_iff _ _ _ _).mpr
      (Or.inl (Nat.cast_lt.mpr (Finset.card_lt_card hστ)))⟩

/-- Compatibility of `inducedSimplexIndexing idx₀ f` for face-compatible `idx₀` and monotone `f`. -/
theorem isCompatibleSimplexIndexing_induced {idx₀ : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) {f : Finset V → ℝ} (hf : K.IsFaceMonotone f) :
    IsCompatibleSimplexIndexing K f (inducedSimplexIndexing idx₀ f) := by
  intro σ τ h; rw [inducedSimplexIndexing_lt_iff]
  exact h.elim Or.inl fun hsub ↦
    (hf τ.2 (K.isRelLowerSet_faces σ.2).1 hsub.subset).lt_or_eq.imp id fun heq ↦
      ⟨heq, hidx₀ σ τ hsub⟩

/-- Face-compatibility of `inducedSimplexIndexing idx₀ f`. -/
theorem isFaceCompatibleOrder_induced {idx₀ : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) {f : Finset V → ℝ} (hf : K.IsFaceMonotone f) :
    IsFaceCompatibleOrder K (inducedSimplexIndexing idx₀ f) :=
  (isCompatibleSimplexIndexing_induced hidx₀ hf).isFaceCompatibleOrder

/-- Equal simplex orders induce the exact same `inducedSimplexIndexing`. -/
theorem inducedSimplexIndexing_eq_of_simplexOrder_eq (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {f₀ f₁ : Finset V → ℝ} (h : simplexOrder K f₀ = simplexOrder K f₁) :
    inducedSimplexIndexing idx₀ f₀ = inducedSimplexIndexing idx₀ f₁ := by
  rcases simplexOrder_eq_iff.mp h with ⟨hlt, heq⟩
  refine inducedSimplexIndexing_unique idx₀ (inducedSimplexIndexing idx₀ f₀) f₁ fun σ τ ↦ ?_
  rw [inducedSimplexIndexing_lt_iff, hlt σ τ, heq σ τ]

/-- Prefix subcomplex `K'_m = {σ ∈ K | idx σ < m}` under a face-compatible indexing `idx`. -/
def prefixComplex {idx : TauCeti.SetLike.Face K ≃ Fin N} (hidx : IsFaceCompatibleOrder K idx)
    (m : ℕ) : PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | ∃ hσ : σ ∈ K, (idx ⟨σ, hσ⟩ : ℕ) < m}
  isRelLowerSet_faces := fun {σ} ⟨hσ, hm⟩ ↦ ⟨(K.isRelLowerSet_faces hσ).1, fun τ hτσ hτne ↦ by
    have hτ : τ ∈ K := (K.isRelLowerSet_faces hσ).2 hτσ hτne
    rcases eq_or_ssubset_of_subset hτσ with rfl | hss
    exacts [⟨hτ, hm⟩, ⟨hτ, Nat.lt_trans (hidx ⟨τ, hτ⟩ ⟨σ, hσ⟩ hss) hm⟩]⟩
@[simp, grind =] lemma mem_prefixComplex_iff {idx : TauCeti.SetLike.Face K ≃ Fin N}
    {hidx : IsFaceCompatibleOrder K idx} {m : ℕ} {σ : Finset V} :
    σ ∈ prefixComplex hidx m ↔ ∃ hσ : σ ∈ K, (idx ⟨σ, hσ⟩ : ℕ) < m := Iff.rfl
@[grind =] lemma face_mem_prefixComplex_iff {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (m : ℕ) (σ : TauCeti.SetLike.Face K) :
    σ.1 ∈ prefixComplex hidx m ↔ (idx σ : ℕ) < m := ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨σ.2, hm⟩⟩

/-- At step `m = 0`, `prefixComplex hidx 0` is `⊥`. -/
@[simp] theorem prefixComplex_zero {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) : prefixComplex hidx 0 = ⊥ :=
  le_bot_iff.mp fun _ ⟨_, hm⟩ ↦ (Nat.not_lt_zero _ hm).elim

/-- Every `prefixComplex hidx m` is a subcomplex of `K`. -/
theorem prefixComplex_le_self {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) (m : ℕ) : prefixComplex hidx m ≤ K := fun _ ⟨hσ, _⟩ ↦ hσ

/-- Monotonicity of `prefixComplex` in `m₁ ≤ m₂`. -/
theorem prefixComplex_mono {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    prefixComplex hidx m₁ ≤ prefixComplex hidx m₂ :=
  fun _ ⟨hσ, hlt⟩ ↦ ⟨hσ, Nat.lt_of_lt_of_le hlt hm⟩

/-- Whenever `N ≤ m`, `prefixComplex hidx m` coincides with `K`. -/
theorem prefixComplex_eq_self {idx : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx : IsFaceCompatibleOrder K idx) {m : ℕ} (hm : N ≤ m) : prefixComplex hidx m = K := by
  refine SetLike.ext fun σ ↦ ?_; rw [mem_prefixComplex_iff]
  exact ⟨fun ⟨hσ, _⟩ ↦ hσ, fun hσ ↦ ⟨hσ, Nat.lt_of_lt_of_le (idx ⟨σ, hσ⟩).2 hm⟩⟩

/-- Number of faces of `K` with filtration value `≤ r`. -/
@[expose] noncomputable def sublevelFaceCount (idx : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → ℝ) (r : ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin N ↦ f (idx.symm i).1 ≤ r).card

/-- Strict weight sublevel precomplex `K_{< r}(f) = {σ ∈ K | f σ < r}`. -/
def strictWeightSublevel (K : PreAbstractSimplicialComplex V) {f : Finset V → ℝ}
    (hf : K.IsFaceMonotone f) (r : ℝ) : PreAbstractSimplicialComplex V where
  faces := {σ ∈ K.faces | f σ < r}
  isRelLowerSet_faces := fun {_} ⟨hσ, hfr⟩ ↦
    ⟨(K.isRelLowerSet_faces hσ).1, fun _ hτσ hτ ↦
      ⟨(K.isRelLowerSet_faces hσ).2 hτσ hτ, (hf hσ hτ hτσ).trans_lt hfr⟩⟩
@[simp, grind =] lemma mem_strictWeightSublevel_iff {f : Finset V → ℝ} {hf : K.IsFaceMonotone f}
    {r : ℝ} {σ : Finset V} : σ ∈ strictWeightSublevel K hf r ↔ σ ∈ K ∧ f σ < r := Iff.rfl

/-- Under a compatible simplex indexing, `K.weightSublevel hf r` equals `prefixComplex` at
`sublevelFaceCount idx f r`. -/
theorem weightSublevel_eq_prefixComplex_of_compatible {f : Finset V → ℝ} (hf : K.IsFaceMonotone f)
    {idx : TauCeti.SetLike.Face K ≃ Fin N} (hcompat : IsCompatibleSimplexIndexing K f idx)
    (r : ℝ) : K.weightSublevel hf r =
      prefixComplex hcompat.isFaceCompatibleOrder (sublevelFaceCount idx f r) := by
  classical
  have himp : ∀ i j : Fin N, j ≤ i → f (idx.symm i).1 ≤ r → f (idx.symm j).1 ≤ r := by
    intro i j hji hi; by_contra hnot
    have hord : simplexOrder K f (idx.symm i) (idx.symm j) := lt_of_le_of_lt hi (not_le.mp hnot)
    exact not_lt_of_ge hji (by simpa using hcompat (idx.symm i) (idx.symm j) (Or.inl hord))
  refine SetLike.ext fun σ ↦ ?_
  rw [PreAbstractSimplicialComplex.mem_weightSublevel_iff, mem_prefixComplex_iff, sublevelFaceCount]
  exact ⟨fun ⟨hσ, hle⟩ ↦ ⟨hσ,
    (Fin.lt_card_filter_univ_iff_apply_of_imp _ himp (j := idx ⟨σ, hσ⟩)).mpr (by simpa using hle)⟩,
    fun ⟨hσ, hlt⟩ ↦ ⟨hσ, by
      simpa using (Fin.lt_card_filter_univ_iff_apply_of_imp _ himp (j := idx ⟨σ, hσ⟩)).mp hlt⟩⟩

/-- Refinement: `K.weightSublevel hf r` equals `prefixComplex` of `inducedSimplexIndexing`. -/
theorem weightSublevel_eq_prefixComplex {idx₀ : TauCeti.SetLike.Face K ≃ Fin N}
    (hidx₀ : IsFaceCompatibleOrder K idx₀) {f : Finset V → ℝ} (hf : K.IsFaceMonotone f) (r : ℝ) :
    K.weightSublevel hf r =
      prefixComplex (isFaceCompatibleOrder_induced hidx₀ hf) (sublevelFaceCount idx₀ f r) := by
  classical
  let π : Equiv.Perm (Fin N) := Tuple.sort fun i : Fin N ↦ f (idx₀.symm i).1
  have hcard : sublevelFaceCount (inducedSimplexIndexing idx₀ f) f r =
      sublevelFaceCount idx₀ f r := by
    rw [sublevelFaceCount, sublevelFaceCount]
    refine Finset.card_bij (fun i _ ↦ π i) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ π.injective h)
      fun j hj ↦ ⟨π.symm j, ?_, π.apply_symm_apply j⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      simpa [inducedSimplexIndexing, π] using hi
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      simpa [inducedSimplexIndexing, π] using hj
  exact hcard ▸ weightSublevel_eq_prefixComplex_of_compatible hf
    (isCompatibleSimplexIndexing_induced hidx₀ hf) r
end SimplexOrdersAndIndexings

/-! ### 2. Homological persistence diagrams in `EReal × EReal` -/

section PersistenceDiagram
variable {V : Type u} {K : PreAbstractSimplicialComplex V}

/-- Diagonal `Δ = {(x, y) ∈ EReal × EReal | x = y}` of the extended persistence plane. -/
@[expose] def diagramDiagonal : Set (EReal × EReal) := {z | z.1 = z.2}
@[simp, grind =] lemma mem_diagramDiagonal_iff {z : EReal × EReal} :
    z ∈ diagramDiagonal ↔ z.1 = z.2 := Iff.rfl

/-- Finite set of critical filtration values `{f σ | σ ∈ K}` of a finite simplicial precomplex. -/
noncomputable abbrev critVals (hK : K.faces.Finite) (f : Finset V → ℝ) : Finset ℝ :=
  K.critValues hK f
lemma mem_critVals_iff (hK : K.faces.Finite) (f : Finset V → ℝ) {r : ℝ} :
    r ∈ critVals hK f ↔ ∃ σ ∈ K, f σ = r :=
  PreAbstractSimplicialComplex.mem_critValues_iff

/-- Dimension over `ZMod 2` of `im(H_q(L; ZMod 2) → H_q(M; ZMod 2))` induced by `L ≤ M`. -/
@[expose] noncomputable def inclusionBetti {L M : PreAbstractSimplicialComplex V}
    (hLM : L ≤ M) (q : ℕ) : ℕ :=
  Module.finrank (ZMod 2) (LinearMap.range
    (((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V q).map (homOfLE hLM)).hom))

/-- Unfolding definition of `inclusionBetti`. -/
theorem inclusionBetti_def {L M : PreAbstractSimplicialComplex V} (hLM : L ≤ M) (q : ℕ) :
    inclusionBetti hLM q = Module.finrank (ZMod 2) (LinearMap.range
      (((PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V q).map
        (homOfLE hLM)).hom)) := by rfl

/-- On weight sublevels, `inclusionBetti` agrees with `K.persistentSimplicialBetti`. -/
theorem inclusionBetti_weightSublevel_eq (K : PreAbstractSimplicialComplex V) {f : Finset V → ℝ}
    (hf : K.IsFaceMonotone f) (q : ℕ) {a b : ℝ} (hab : a ≤ b) :
    inclusionBetti (K.weightSublevel_mono hf hab) q = K.persistentSimplicialBetti hf q hab := by rfl

/-- On finite `K`, `strictWeightSublevel K hf r` equals `K.weightSublevel hf r'` (`r' < r`). -/
theorem exists_weightSublevel_eq_strictWeightSublevel (hK : K.faces.Finite)
    {f : Finset V → ℝ} (hf : K.IsFaceMonotone f) (r : ℝ) :
    ∃ r' < r, K.weightSublevel hf r' = strictWeightSublevel K hf r := by
  classical
  let S := (critVals hK f).filter (· < r)
  by_cases hS : S.Nonempty
  · have hmax : S.max' hS < r := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
    refine ⟨(S.max' hS + r) / 2, by linarith, SetLike.ext fun σ ↦ ?_⟩
    rw [PreAbstractSimplicialComplex.mem_weightSublevel_iff, mem_strictWeightSublevel_iff]
    refine ⟨fun ⟨hσ, hle⟩ ↦ ⟨hσ, by linarith⟩, fun ⟨hσ, hlt⟩ ↦ ⟨hσ, ?_⟩⟩
    have := Finset.le_max' S (f σ)
      (Finset.mem_filter.mpr ⟨(mem_critVals_iff hK f).mpr ⟨σ, hσ, rfl⟩, hlt⟩); linarith
  · refine ⟨r - 1, by linarith, SetLike.ext fun σ ↦ ?_⟩
    rw [PreAbstractSimplicialComplex.mem_weightSublevel_iff, mem_strictWeightSublevel_iff]
    exact ⟨fun ⟨hσ, hle⟩ ↦ ⟨hσ, by linarith⟩, fun ⟨hσ, hlt⟩ ↦
      (hS ⟨f σ, Finset.mem_filter.mpr ⟨(mem_critVals_iff hK f).mpr ⟨σ, hσ, rfl⟩, hlt⟩⟩).elim⟩

lemma strictWeightSublevel_le_weightSublevel (K : PreAbstractSimplicialComplex V)
    {f : Finset V → ℝ} (hf : K.IsFaceMonotone f) {a b : ℝ} (hab : a ≤ b) :
    strictWeightSublevel K hf a ≤ K.weightSublevel hf b := fun _ ⟨hσ, hlt⟩ ↦ ⟨hσ, hlt.le.trans hab⟩
lemma weightSublevel_le_strictWeightSublevel (K : PreAbstractSimplicialComplex V)
    {f : Finset V → ℝ} (hf : K.IsFaceMonotone f) {a b : ℝ} (hab : a < b) :
    K.weightSublevel hf a ≤ strictWeightSublevel K hf b := fun _ ⟨hσ, hle⟩ ↦ ⟨hσ, hle.trans_lt hab⟩
lemma strictWeightSublevel_mono (K : PreAbstractSimplicialComplex V)
    {f : Finset V → ℝ} (hf : K.IsFaceMonotone f) {a b : ℝ} (hab : a ≤ b) :
    strictWeightSublevel K hf a ≤ strictWeightSublevel K hf b :=
  fun _ ⟨hσ, hlt⟩ ↦ ⟨hσ, hlt.trans_le hab⟩
lemma strictWeightSublevel_le_self (K : PreAbstractSimplicialComplex V)
    {f : Finset V → ℝ} (hf : K.IsFaceMonotone f) (a : ℝ) :
    strictWeightSublevel K hf a ≤ K := fun _ ⟨hσ, _⟩ ↦ hσ

/-- Off-diagonal homological persistence multiplicity `μ_q(z)` at `z ∈ EReal × EReal`. -/
@[expose] noncomputable def homologicalMultiplicity (hK : K.faces.Finite) {f : Finset V → ℝ}
    (hf : K.IsFaceMonotone f) (q : ℕ) (z : EReal × EReal) : ℕ := by
  classical exact if z.1 ≠ ⊥ ∧ z.1 ≠ ⊤ then
    if z.2 = ⊤ then
      if z.1.toReal ∈ critVals hK f then inclusionBetti (K.weightSublevel_le_self hf z.1.toReal) q -
        inclusionBetti (strictWeightSublevel_le_self K hf z.1.toReal) q else 0
    else if z.2 ≠ ⊥ ∧ z.2 ≠ ⊤ then
      if hbd : z.1.toReal < z.2.toReal ∧
          z.1.toReal ∈ critVals hK f ∧ z.2.toReal ∈ critVals hK f then
        (inclusionBetti (weightSublevel_le_strictWeightSublevel K hf hbd.1) q -
          inclusionBetti (strictWeightSublevel_mono K hf hbd.1.le) q) -
        (inclusionBetti (K.weightSublevel_mono hf hbd.1.le) q -
          inclusionBetti (strictWeightSublevel_le_weightSublevel K hf hbd.1.le) q) else 0
    else 0 else 0

@[simp] lemma homologicalMultiplicity_coe_coe (hK : K.faces.Finite) {f : Finset V → ℝ}
    (hf : K.IsFaceMonotone f) (q : ℕ) (b d : ℝ) :
    homologicalMultiplicity hK hf q ((b : EReal), (d : EReal)) =
      if hbd : b < d ∧ b ∈ critVals hK f ∧ d ∈ critVals hK f then
        (inclusionBetti (weightSublevel_le_strictWeightSublevel K hf hbd.1) q -
          inclusionBetti (strictWeightSublevel_mono K hf hbd.1.le) q) -
        (inclusionBetti (K.weightSublevel_mono hf hbd.1.le) q -
          inclusionBetti (strictWeightSublevel_le_weightSublevel K hf hbd.1.le) q) else 0 := by
  classical
  have hb : ((b : EReal) ≠ ⊥ ∧ (b : EReal) ≠ ⊤) := ⟨EReal.coe_ne_bot b, EReal.coe_ne_top b⟩
  have hd : ((d : EReal) ≠ ⊥ ∧ (d : EReal) ≠ ⊤) := ⟨EReal.coe_ne_bot d, EReal.coe_ne_top d⟩
  rw [homologicalMultiplicity, ite_eq_left hb, ite_eq_right (EReal.coe_ne_top d), ite_eq_left hd]
  simp only [EReal.toReal_coe]; congr

@[simp] lemma homologicalMultiplicity_coe_top (hK : K.faces.Finite) {f : Finset V → ℝ}
    (hf : K.IsFaceMonotone f) (q : ℕ) (b : ℝ) :
    homologicalMultiplicity hK hf q ((b : EReal), ⊤) = if b ∈ critVals hK f then
        inclusionBetti (K.weightSublevel_le_self hf b) q -
          inclusionBetti (strictWeightSublevel_le_self K hf b) q else 0 := by
  classical
  have hb : ((b : EReal) ≠ ⊥ ∧ (b : EReal) ≠ ⊤) := ⟨EReal.coe_ne_bot b, EReal.coe_ne_top b⟩
  have htop : (⊤ : EReal) = ⊤ := rfl
  rw [homologicalMultiplicity, ite_eq_left hb, ite_eq_left htop]
  simp only [EReal.toReal_coe]; congr

/-- Every point `z` with positive `homologicalMultiplicity` satisfies `z.1 < z.2`. -/
theorem lt_of_homologicalMultiplicity_pos {hK : K.faces.Finite} {f : Finset V → ℝ}
    {hf : K.IsFaceMonotone f} {q : ℕ} {z : EReal × EReal}
    (hz : 0 < homologicalMultiplicity hK hf q z) : z.1 < z.2 := by
  classical
  rw [homologicalMultiplicity] at hz
  split_ifs at hz with h₁ htop hb h₂ hbd
  all_goals try omega
  · rw [← EReal.coe_toReal h₁.2 h₁.1, htop]; exact EReal.coe_lt_top _
  · rw [← EReal.coe_toReal h₁.2 h₁.1, ← EReal.coe_toReal h₂.2 h₂.1]
    exact EReal.coe_lt_coe_iff.mpr hbd.1

/-- Finite candidate set of off-diagonal points in `(critVals × critVals) ∪ (critVals × {⊤})`. -/
noncomputable def candidateDiagramPoints (hK : K.faces.Finite) (f : Finset V → ℝ) :
    Finset (EReal × EReal) := by
  classical
  let C := critVals hK f
  exact ((C ×ˢ C).image fun bd : ℝ × ℝ ↦ ((bd.1 : EReal), (bd.2 : EReal))) ∪
    (C.image fun b : ℝ ↦ ((b : EReal), (⊤ : EReal)))

/-- Off-diagonal persistence diagram multiset over `candidateDiagramPoints hK f`. -/
noncomputable def offDiagPersistenceMultiset (hK : K.faces.Finite) {f : Finset V → ℝ}
    (hf : K.IsFaceMonotone f) (q : ℕ) : Multiset (EReal × EReal) := by
  classical exact (candidateDiagramPoints hK f).val.bind fun z ↦
    Multiset.replicate (homologicalMultiplicity hK hf q z) z

/-- Exact multiplicity characterization of `offDiagPersistenceMultiset`. -/
theorem count_offDiagPersistenceMultiset (hK : K.faces.Finite) {f : Finset V → ℝ}
    (hf : K.IsFaceMonotone f) (q : ℕ) (z : EReal × EReal) :
    (offDiagPersistenceMultiset hK hf q).count z = homologicalMultiplicity hK hf q z := by
  classical
  rw [offDiagPersistenceMultiset, Multiset.count_bind]
  change (∑ w ∈ candidateDiagramPoints hK f,
      Multiset.count z (Multiset.replicate (homologicalMultiplicity hK hf q w) w)) = _
  by_cases hz : z ∈ candidateDiagramPoints hK f
  · rw [Finset.sum_eq_single z]
    · simp
    · intro w _ hwz; rw [Multiset.count_replicate, ite_eq_right hwz]
    · exact fun hnot ↦ (hnot hz).elim
  · have hzero : homologicalMultiplicity hK hf q z = 0 := by
      by_contra hne; apply hz; rw [homologicalMultiplicity] at hne
      split_ifs at hne with h₁ htop hb h₂ hbd
      all_goals try exact (hne rfl).elim
      · have hzeq : z = ((z.1.toReal : EReal), (⊤ : EReal)) :=
          Prod.ext (EReal.coe_toReal h₁.2 h₁.1).symm htop
        rw [hzeq]; simp only [candidateDiagramPoints, Finset.mem_union, Finset.mem_image]
        exact Or.inr ⟨z.1.toReal, hb, rfl⟩
      · have hzeq : z = ((z.1.toReal : EReal), (z.2.toReal : EReal)) :=
          Prod.ext (EReal.coe_toReal h₁.2 h₁.1).symm (EReal.coe_toReal h₂.2 h₂.1).symm
        rw [hzeq]
        simp only [candidateDiagramPoints, Finset.mem_union, Finset.mem_image, Finset.mem_product]
        exact Or.inl ⟨(z.1.toReal, z.2.toReal), ⟨hbd.2.1, hbd.2.2⟩, rfl⟩
    rw [hzero]; refine Finset.sum_eq_zero fun w hw ↦ ?_
    rw [Multiset.count_replicate, ite_eq_right (fun h : w = z ↦ hz (h ▸ hw))]

/-- Underlying set `PD_q(f) = Δ ∪ {z | 0 < μ_q(z)}` of the `q`th persistence diagram. -/
@[expose] def persistenceDiagramSet (hK : K.faces.Finite) {f : Finset V → ℝ}
    (hf : K.IsFaceMonotone f) (q : ℕ) : Set (EReal × EReal) :=
  diagramDiagonal ∪ {z | 0 < homologicalMultiplicity hK hf q z}
@[simp, grind =] lemma mem_persistenceDiagramSet_iff {hK : K.faces.Finite} {f : Finset V → ℝ}
    {hf : K.IsFaceMonotone f} {q : ℕ} {z : EReal × EReal} :
    z ∈ persistenceDiagramSet hK hf q ↔
      z ∈ diagramDiagonal ∨ 0 < homologicalMultiplicity hK hf q z := Iff.rfl

end PersistenceDiagram

/-! ### 3. Cell complexes and cellular sheaves -/

/-- Regular cell complex decomposition `{cell α}_{α ∈ P}` of a topological space `Y`
(`theory.tex:221-228`, where item 2 specifies closed-ball homeomorphisms onto cell closures). -/
structure CellComplex (Y : Type*) [TopologicalSpace Y] (P : Type*) where
  /-- Dimension `k_α ≥ 0` of each cell `α : P`. -/
  dim : P → ℕ
  /-- Underlying subspace `Y_α ⊆ Y` of each cell `α : P`. -/
  cell : P → Set Y
  /-- Distinct indices correspond to disjoint cells. -/
  pairwise_disjoint : Pairwise fun α β ↦ Disjoint (cell α) (cell β)
  /-- The cells cover the ambient space `Y`. -/
  iUnion_cell : (⋃ α, cell α) = Set.univ
  /-- Every `k_α`-cell `Y_α` is homeomorphic to `ℝ^{k_α}`. -/
  nonempty_homeomorph : ∀ α : P, Nonempty (cell α ≃ₜ (Fin (dim α) → ℝ))
  /-- Characteristic closed-ball homeomorphism sending the open unit ball onto `cell α`. -/
  characteristic_map : ∀ α : P,
    ∃ φ : Metric.closedBall (0 : EuclideanSpace ℝ (Fin (dim α))) 1 ≃ₜ closure (cell α),
      (Subtype.val ∘ φ) ''
        {x | x.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (dim α))) 1} = cell α
  /-- Axiom of the Frontier: `(closure (cell β) ∩ cell α).Nonempty → cell α ⊆ closure (cell β)`. -/
  frontier_axiom : ∀ α β : P, (closure (cell β) ∩ cell α).Nonempty → cell α ⊆ closure (cell β)
  /-- Local finiteness of the cell cover. -/
  locallyFinite_cell : LocallyFinite cell

/-- Face relation `α ≤ β ↔ cell α ⊆ closure (cell β)` on the cell index type `P`. -/
@[expose, instance_reducible] def CellComplex.facePreorder {Y P : Type*} [TopologicalSpace Y]
    (C : CellComplex Y P) : Preorder P where
  le α β := C.cell α ⊆ closure (C.cell β)
  le_refl _ := subset_closure
  le_trans _ _ _ h₁ h₂ := h₁.trans (closure_minimal h₂ isClosed_closure)

/-- Category-valued cellular sheaf `P ⥤ D` over a cell-face preorder `P`. -/
abbrev CellularSheaf (P : Type*) [Preorder P] (D : Type*) [Category* D] := P ⥤ D

/-- Concrete `Set`-valued cellular sheaf over a preordered cell index set `P`. -/
structure SetCellularSheaf (P : Type u) [Preorder P] : Type (max u (v + 1)) where
  /-- Stalk set `F(Y_α)` at cell `α : P`. -/
  stalk : P → Type v
  /-- Restriction map `F_{α ≤ β} : F(Y_α) → F(Y_β)` for `α ≤ β`. -/
  restrict : ∀ {α β : P}, α ≤ β → stalk α → stalk β
  /-- Identity restriction law `F_{α ≤ α} = id`. -/
  restrict_refl : ∀ (α : P) (x : stalk α), restrict (le_refl α) x = x
  /-- Composition law `F_{β ≤ γ} ∘ F_{α ≤ β} = F_{α ≤ γ}` for `α ≤ β ≤ γ`. -/
  restrict_trans : ∀ {α β γ : P} (h₁ : α ≤ β) (h₂ : β ≤ γ) (x : stalk α),
    restrict h₂ (restrict h₁ x) = restrict (h₁.trans h₂) x

/-- Global section of a `Set`-valued cellular sheaf `F`. -/
@[ext] structure SetCellularSheaf.GlobalSection {P : Type u} [Preorder P]
    (F : SetCellularSheaf.{u, v} P) where
  /-- Stalk element `s(Y_α)` at each cell `α : P`. -/
  val : (α : P) → F.stalk α
  /-- Compatibility condition `s(Y_β) = F_{α ≤ β}(s(Y_α))` whenever `α ≤ β`. -/
  compat : ∀ {α β : P} (h : α ≤ β), val β = F.restrict h (val α)

/-- Canonical `Type v`-valued functor `P ⥤ Type v` associated to a `SetCellularSheaf`. -/
def SetCellularSheaf.toFunctor {P : Type u} [Preorder P] (F : SetCellularSheaf.{u, v} P) :
    CellularSheaf P (Type v) where
  obj := F.stalk
  map h := TypeCat.ofHom (F.restrict h.le)
  map_id α := ConcreteCategory.hom_ext _ _ (F.restrict_refl α)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun x ↦ (F.restrict_trans f.le g.le x).symm

/-! ### 4. Fibered filtration functions, PD bundles, examples, and multifiltrations -/

/-- Fibered filtration function `{f_p : K^p → ℝ}_{p ∈ B}` over a topological base space `B`. -/
structure FiberedFiltration (B : Type*) [TopologicalSpace B] (V : Type u) where
  /-- Simplicial precomplex `K^p` at base point `p : B`. -/
  complex : B → PreAbstractSimplicialComplex V
  /-- Finiteness of `(complex p).faces` at every `p : B`. -/
  finite_faces : ∀ p : B, (complex p).faces.Finite
  /-- Filtration function `f_p : Finset V → ℝ` at `p : B`. -/
  val : B → Finset V → ℝ
  /-- Face-monotonicity of `val p` on `complex p` at every `p : B`. -/
  isFaceMonotone : ∀ p : B, (complex p).IsFaceMonotone (val p)

section BaseSpace
variable {B : Type*} [TopologicalSpace B] {V : Type u}

/-- Constant-complex constructor for `FiberedFiltration B V` on a fixed finite complex `K`. -/
@[expose] def FiberedFiltration.ofConst (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite)
    (f : Finset V → B → ℝ) (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) :
    FiberedFiltration B V := ⟨fun _ ↦ K, fun _ ↦ hK, fun p σ ↦ f σ p, hf⟩
@[simp] lemma FiberedFiltration.ofConst_complex (K : PreAbstractSimplicialComplex V)
    (hK : K.faces.Finite) (f : Finset V → B → ℝ)
    (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) (p : B) :
    (FiberedFiltration.ofConst K hK f hf).complex p = K := by rfl
@[simp] lemma FiberedFiltration.ofConst_val (K : PreAbstractSimplicialComplex V)
    (hK : K.faces.Finite) (f : Finset V → B → ℝ)
    (hf : ∀ p : B, K.IsFaceMonotone (fun σ ↦ f σ p)) (p : B) (σ : Finset V) :
    (FiberedFiltration.ofConst K hK f hf).val p σ = f σ p := by rfl

/-- Continuity predicate `∀ σ ∈ K, Continuous (fun p ↦ f σ p)` for a constant-complex filtration. -/
@[expose] def IsContinuousFiltration (K : PreAbstractSimplicialComplex V) (f : Finset V → B → ℝ) :
    Prop :=
  ∀ σ ∈ K, Continuous fun p ↦ f σ p

/-- Continuity of a `FiberedFiltration` in the base parameter `p : B`. -/
@[expose] def FiberedFiltration.IsContinuous (F : FiberedFiltration B V) : Prop :=
  ∀ p₀ : B, ∀ σ ∈ F.complex p₀, Continuous fun p ↦ F.val p σ

/-- Total space `E = {(p, z) ∈ B × (EReal × EReal) | z ∈ PD_q(f_p)}` with subspace topology. -/
abbrev TotalSpace (F : FiberedFiltration B V) (q : ℕ) : Type _ :=
  {pz : B × (EReal × EReal) //
    pz.2 ∈ persistenceDiagramSet (F.finite_faces pz.1) (F.isFaceMonotone pz.1) q}

/-- Bundle projection `π : TotalSpace F q → B` sending `(p, z) ↦ p`. -/
@[expose] def bundleProj (F : FiberedFiltration B V) (q : ℕ) : TotalSpace F q → B := fun pz ↦ pz.1.1
@[simp, grind =] lemma bundleProj_apply (F : FiberedFiltration B V) (q : ℕ) (pz : TotalSpace F q) :
    bundleProj F q pz = pz.1.1 := by rfl

/-- Continuity of `bundleProj F q : TotalSpace F q → B`. -/
theorem continuous_bundleProj (F : FiberedFiltration B V) (q : ℕ) : Continuous (bundleProj F q) :=
  continuous_fst.comp continuous_subtype_val
end BaseSpace

/-- Smoothness (`C^∞`) predicate for a constant-complex filtration on `(B, I)`. -/
@[expose] def IsSmoothFiltration {E H B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace B] [ChartedSpace H B]
    (K : PreAbstractSimplicialComplex V) (f : Finset V → B → ℝ) : Prop :=
  ∀ σ ∈ K, ContMDiff I 𝓘(ℝ, ℝ) ∞ fun p ↦ f σ p

/-- Every smooth constant-complex filtration is continuous. -/
theorem IsSmoothFiltration.isContinuousFiltration {E H B V : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace B]
    [ChartedSpace H B] {K : PreAbstractSimplicialComplex V} {f : Finset V → B → ℝ}
    (hf : IsSmoothFiltration I K f) : IsContinuousFiltration K f := fun σ hσ ↦ (hf σ hσ).continuous

/-- Bundled persistence diagram bundle `(E, B, π)`. -/
structure PDBundle (B : Type*) [TopologicalSpace B] (V : Type u) where
  /-- Underlying fibered filtration function on `B`. -/
  filtration : FiberedFiltration B V
  /-- Homological degree `q : ℕ`. -/
  degree : ℕ

/-- Total space `E` of a `PDBundle`. -/
abbrev PDBundle.totalSpace {B : Type*} [TopologicalSpace B] {V : Type u} (P : PDBundle B V) :
    Type _ := TotalSpace P.filtration P.degree

/-- Projection map `π : E → B` of a `PDBundle`. -/
@[expose] def PDBundle.proj {B : Type*} [TopologicalSpace B] {V : Type u} (P : PDBundle B V) :
    P.totalSpace → B := bundleProj P.filtration P.degree

/-- Piecewise-linear filtration predicate over a geometric simplicial complex `B`. -/
@[expose] def IsPiecewiseLinearFiltration {V E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : PreAbstractSimplicialComplex V) (B : Geometry.SimplicialComplex ℝ E)
    (f : Finset V → B.space → ℝ) : Prop :=
  ∀ s ∈ B.faces, ∀ σ ∈ K, ∃ A : E →ᴬ[ℝ] ℝ,
    ∀ p : B.space, p.1 ∈ convexHull ℝ (s : Set E) → f σ p = A p.1

/-! #### Concrete Examples and Comparison to Multiparameter Persistent Homology -/

/-- Dynamic / parameter-varying Vietoris–Rips fibered filtration on `pts : B → Fin M → X`. -/
noncomputable def vietorisRipsFiberedFiltration {B X : Type*} [TopologicalSpace B]
    [PseudoMetricSpace X] {M : ℕ} (pts : B → Fin M → X) : FiberedFiltration B (Fin M) :=
  FiberedFiltration.ofConst ⊤ (Set.toFinite _) (fun σ p ↦ vietorisRipsWeight (pts p) σ)
    fun p ↦ isFaceMonotone_vietorisRipsWeight (pts p)

/-- Continuity of `vietorisRipsFiberedFiltration pts` when each point trajectory is continuous. -/
theorem isContinuous_vietorisRipsFiberedFiltration {B X : Type*} [TopologicalSpace B]
    [PseudoMetricSpace X] {M : ℕ} {pts : B → Fin M → X}
    (hpts : ∀ j : Fin M, Continuous fun p ↦ pts p j) :
    (vietorisRipsFiberedFiltration pts).IsContinuous :=
  fun _ σ _ ↦ continuous_vietorisRipsWeight hpts σ

/-- Affine RGB weighted-average map `w ↦ w₀ r + w₁ g + (1 - w₀ - w₁) b` on `Fin 2 → ℝ`. -/
def rgbAffineMap (r g b : ℝ) : (Fin 2 → ℝ) →ᴬ[ℝ] ℝ :=
  ContinuousLinearMap.toContinuousAffineMap
    ((r - b) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0 +
      (g - b) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1) +
    ContinuousAffineMap.const ℝ (Fin 2 → ℝ) b
@[simp] lemma rgbAffineMap_apply (r g b : ℝ) (w : Fin 2 → ℝ) :
    rgbAffineMap r g b w = w 0 * r + w 1 * g + (1 - w 0 - w 1) * b := by
  simp only [rgbAffineMap, ContinuousAffineMap.add_apply,
    ContinuousLinearMap.coe_toContinuousAffineMap, add_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  change (r - b) * w 0 + (g - b) * w 1 + b = w 0 * r + w 1 * g + (1 - w 0 - w 1) * b; ring

/-- Geometric 2-simplex complex `B ⊆ Fin 2 → ℝ` spanned by `0`, `(1, 0)`, and `(0, 1)`. -/
noncomputable def rgbWeightComplex : Geometry.SimplicialComplex ℝ (Fin 2 → ℝ) := by
  classical
  let p : Fin 3 → Fin 2 → ℝ := ![0, Pi.single 0 1, Pi.single 1 1]
  have hind_p : AffineIndependent ℝ p := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ p 0]
    refine Fintype.linearIndependent_iff.mpr fun c hc ⟨⟨i, _⟩, hi_ne⟩ ↦ ?_
    have huniv : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [huniv, Finset.sum_pair (by decide)] at hc
    interval_cases i <;> [exact (hi_ne rfl).elim; simpa [p] using congrFun hc 0;
      simpa [p] using congrFun hc 1]
  let V : Finset (Fin 2 → ℝ) := Finset.univ.image p
  have hV : (V : Set (Fin 2 → ℝ)) = Set.range p := by simp [V]
  have hind : AffineIndependent ℝ ((↑) : ↥(V : Set (Fin 2 → ℝ)) → (Fin 2 → ℝ)) := hV ▸ hind_p.range
  exact Geometry.SimplicialComplex.ofAffineIndependent (PreAbstractSimplicialComplex.simplex V)
    (hind.mono (Set.iUnion₂_subset fun _ hs ↦
      Finset.coe_subset.mpr (PreAbstractSimplicialComplex.mem_simplex.mp hs).2))

/-- Membership characterization `w ∈ rgbWeightComplex.space ↔ 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ w 0 + w 1 ≤ 1`. -/
theorem mem_rgbWeightComplex_space_iff (w : Fin 2 → ℝ) :
    w ∈ rgbWeightComplex.space ↔ 0 ≤ w 0 ∧ 0 ≤ w 1 ∧ w 0 + w 1 ≤ 1 := by
  let p : Fin 3 → Fin 2 → ℝ := ![0, Pi.single 0 1, Pi.single 1 1]
  let V₀ : Finset (Fin 2 → ℝ) := Finset.univ.image p
  have hfaces : rgbWeightComplex.faces = (PreAbstractSimplicialComplex.simplex V₀).faces := rfl
  have hsp : rgbWeightComplex.space = convexHull ℝ (V₀ : Set (Fin 2 → ℝ)) := by
    rw [Geometry.SimplicialComplex.space, hfaces]
    refine Subset.antisymm (Set.iUnion₂_subset fun s hs ↦ ?_) (Set.subset_iUnion₂_of_subset
      V₀ (PreAbstractSimplicialComplex.mem_simplex.mpr ⟨Finset.univ_nonempty.image _,
        Subset.rfl⟩) Subset.rfl)
    exact convexHull_mono
      (Finset.coe_subset.mpr (PreAbstractSimplicialComplex.mem_simplex.mp hs).2)
  have h01 : (0 : Fin 2 → ℝ) ≠ Pi.single 0 1 := fun h ↦ by simpa using congrFun h 0
  have h02 : (0 : Fin 2 → ℝ) ≠ Pi.single 1 1 := fun h ↦ by simpa using congrFun h 1
  have h12 : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) ≠ Pi.single 1 1 := fun h ↦ by
    simpa using congrFun h 0
  have hV₀_list : V₀ = {0, Pi.single 0 1, Pi.single 1 1} := by
    ext y
    simp only [V₀, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false,
      Finset.mem_insert, Finset.mem_singleton, p]
    tauto
  have hsum_V₀_r : ∀ (g : (Fin 2 → ℝ) → ℝ),
      ∑ y ∈ V₀, g y = g 0 + (g (Pi.single 0 1) + g (Pi.single 1 1)) := fun g ↦ by
    rw [hV₀_list, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
  have hsum_V₀_v : ∀ (g : (Fin 2 → ℝ) → Fin 2 → ℝ),
      ∑ y ∈ V₀, g y = g 0 + (g (Pi.single 0 1) + g (Pi.single 1 1)) := fun g ↦ by
    rw [hV₀_list, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
  rw [hsp, Finset.mem_convexHull']
  constructor
  · rintro ⟨c, hc0, hc1, hcw⟩
    rw [hV₀_list] at hc0
    rw [hsum_V₀_r c] at hc1
    rw [hsum_V₀_v (fun y ↦ c y • y)] at hcw
    have h01' : (Pi.single 0 (1 : ℝ) : Fin 2 → ℝ) 1 = 0 := by simp
    have h10' : (Pi.single 1 (1 : ℝ) : Fin 2 → ℝ) 0 = 0 := by simp
    have hw0 : w 0 = c (Pi.single 0 1) := by
      have h := congrFun hcw 0
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, zero_add,
        Pi.single_eq_same, mul_one, h10', add_zero] at h
      exact h.symm
    have hw1 : w 1 = c (Pi.single 1 1) := by
      have h := congrFun hcw 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, zero_add,
        h01', Pi.single_eq_same, mul_one] at h
      exact h.symm
    refine ⟨hw0 ▸ hc0 (Pi.single 0 1) (by simp), hw1 ▸ hc0 (Pi.single 1 1) (by simp), ?_⟩
    linarith [hc0 0 (by simp)]
  · rintro ⟨hw0, hw1, hw01⟩
    let c : (Fin 2 → ℝ) → ℝ := fun y ↦
      if y = 0 then 1 - w 0 - w 1 else if y = Pi.single 0 1 then w 0
      else if y = Pi.single 1 1 then w 1 else 0
    refine ⟨c, fun y hy ↦ ?_, ?_, ?_⟩
    · rw [hV₀_list] at hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · simp [c]; linarith
      · rcases Finset.mem_insert.mp hy with rfl | hy
        · simp [c, h01.symm, hw0]
        · rw [Finset.mem_singleton.mp hy]; simp [c, h02.symm, h12.symm, hw1]
    · rw [hsum_V₀_r c]; simp [c, h01.symm, h02.symm, h12.symm]
    · rw [hsum_V₀_v (fun y ↦ c y • y)]
      simp only [c, ↓reduceIte, smul_zero, zero_add, h01.symm, h02.symm, h12.symm]
      ext j; fin_cases j <;> simp

/-- Single-pixel RGB weighted-average filtration function over `rgbWeightComplex.space`. -/
noncomputable def rgbSinglePixelFiltration {V : Type*} (r g b : ℝ) :
    Finset V → rgbWeightComplex.space → ℝ := fun _ w ↦ rgbAffineMap r g b w.1

/-- `rgbSinglePixelFiltration r g b` is face-monotone and piecewise-linear on `rgbWeightComplex`. -/
theorem isPiecewiseLinearFiltration_rgbSinglePixel {V : Type*}
    (K : PreAbstractSimplicialComplex V) (r g b : ℝ) :
    (∀ w : rgbWeightComplex.space, K.IsFaceMonotone (fun σ ↦ rgbSinglePixelFiltration r g b σ w)) ∧
      IsPiecewiseLinearFiltration K rgbWeightComplex (rgbSinglePixelFiltration r g b) :=
  ⟨fun _ _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ ↦ ⟨rgbAffineMap r g b, fun _ _ ↦ rfl⟩⟩

/-- Lower-star (vertex-sublevel) filtration weight `max_{v ∈ σ} ρ(v)`, equal to `0` on `∅`. -/
noncomputable abbrev lowerStarWeight {V : Type*} (ρ : V → ℝ) (σ : Finset V) : ℝ :=
  PreAbstractSimplicialComplex.vertexMaxWeight ρ σ

/-- Every `lowerStarWeight ρ` is face-monotone on any simplicial precomplex `K`. -/
theorem isFaceMonotone_lowerStarWeight {V : Type*} (K : PreAbstractSimplicialComplex V)
    (ρ : V → ℝ) : K.IsFaceMonotone (lowerStarWeight ρ) :=
  K.isFaceMonotone_vertexMaxWeight ρ

/-- Lower-star fibered filtration induced by `ρ : B → V → ℝ` on a finite triangulation `K`. -/
@[expose] noncomputable def lowerStarFiberedFiltration {B V : Type*} [TopologicalSpace B]
    (K : PreAbstractSimplicialComplex V) (hK : K.faces.Finite) (ρ : B → V → ℝ) :
    FiberedFiltration B V :=
  FiberedFiltration.ofConst K hK (fun σ p ↦ lowerStarWeight (ρ p) σ)
    fun p ↦ isFaceMonotone_lowerStarWeight K (ρ p)

/-- Multifiltration `{K_u}_{u ∈ ℤ^n}` as an order-preserving map `(Fin n → ℤ) →o ...`. -/
abbrev Multifiltration (n : ℕ) (V : Type u) := (Fin n → ℤ) →o PreAbstractSimplicialComplex V

/-- Induced `ZMod 2`-homology transition morphism `H_q(K_u) ⟶ H_q(K_v)` for `u ≤ v`. -/
noncomputable def multifiltrationHomologyMap {n : ℕ} {V : Type u} (M : Multifiltration n V)
    (q : ℕ) {u v : Fin n → ℤ} (huv : u ≤ v) :
    (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V q).obj (M u) ⟶
      (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V q).obj (M v) :=
  (PreAbstractSimplicialComplex.zmodTwoHomologyFunctor V q).map (homOfLE (M.monotone huv))

/-- Witness that a continuous fibered filtration need not be jointly monotone in `(p, r)`. -/
theorem exists_fiberedFiltration_not_jointlyMonotone :
    ∃ (F : FiberedFiltration ℝ (Fin 1)) (_ : F.IsContinuous) (p₁ p₂ r₁ r₂ : ℝ),
      p₁ ≤ p₂ ∧ r₁ ≤ r₂ ∧ ¬ ((F.complex p₁).weightSublevel (F.isFaceMonotone p₁) r₁ ≤
        (F.complex p₂).weightSublevel (F.isFaceMonotone p₂) r₂) := by
  let K := PreAbstractSimplicialComplex.ofVertex (0 : Fin 1)
  let F : FiberedFiltration ℝ (Fin 1) :=
    FiberedFiltration.ofConst K (PreAbstractSimplicialComplex.finite_faces_ofVertex 0)
      (fun _ p ↦ p) fun p ↦ PreAbstractSimplicialComplex.isFaceMonotone_const K p
  refine ⟨F, fun _ _ _ ↦ continuous_id, 0, 2, 0, 1, by norm_num, by norm_num, fun hle ↦ ?_⟩
  have hmem2 : ({0} : Finset (Fin 1)) ∈ (F.complex 2).weightSublevel (F.isFaceMonotone 2) 1 :=
    hle ⟨PreAbstractSimplicialComplex.mem_ofVertex_iff.mpr rfl, le_rfl⟩
  rw [PreAbstractSimplicialComplex.mem_weightSublevel_iff] at hmem2
  change _ ∧ (2 : ℝ) ≤ 1 at hmem2; linarith [hmem2.2]

/-- Positively-sloped unit-direction affine line `r ↦ b + r • v` in `ℝ^n`. -/
@[ext] structure PositiveSlopeLine (n : ℕ) where
  /-- Nonnegative unit direction vector `v` in Euclidean `n`-space. -/
  dir : EuclideanSpace ℝ (Fin n)
  /-- Basepoint `b ∈ ℝ^n`. -/
  base : Fin n → ℝ
  /-- Nonnegativity of every coordinate of `dir`. -/
  dir_nonneg : ∀ i : Fin n, 0 ≤ dir i
  /-- Unit Euclidean norm `‖dir‖ = 1`. -/
  norm_dir : ‖dir‖ = 1

/-- Subspace topology on `PositiveSlopeLine n` induced from `EuclideanSpace ℝ (Fin n) × ℝ^n`. -/
instance instTopologicalSpacePositiveSlopeLine (n : ℕ) : TopologicalSpace (PositiveSlopeLine n) :=
  TopologicalSpace.induced (fun L ↦ (L.dir, L.base)) inferInstance

/-- Point evaluation `L(r) = b + r • v` via `CategoryTheory.Preorder.affineLine`. -/
def PositiveSlopeLine.eval {n : ℕ} (L : PositiveSlopeLine n) (r : ℝ) : Fin n → ℝ :=
  PaperLib.CategoryTheory.Preorder.affineLine (fun i ↦ L.dir i) L.base r

/-- Coordinatewise monotonicity of `L.eval : ℝ → (Fin n → ℝ)`. -/
theorem PositiveSlopeLine.monotone_eval {n : ℕ} (L : PositiveSlopeLine n) : Monotone L.eval :=
  PaperLib.CategoryTheory.Preorder.monotone_affineLine L.dir_nonneg L.base

/-- Union simplicial precomplex `K^L = ⋃_{r ∈ ℝ} M(L(r))` along `L`. -/
def lineUnionComplex {n : ℕ} {V : Type u} (M : (Fin n → ℝ) →o PreAbstractSimplicialComplex V)
    (L : PositiveSlopeLine n) : PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | ∃ r : ℝ, σ ∈ M (L.eval r)}
  isRelLowerSet_faces := fun {_} ⟨r, hr⟩ ↦ ⟨((M (L.eval r)).isRelLowerSet_faces hr).1,
    fun _ hτσ hτ ↦ ⟨r, ((M (L.eval r)).isRelLowerSet_faces hr).2 hτσ hτ⟩⟩

/-- Entry filtration value `f_L(σ) = inf {r ∈ ℝ | σ ∈ M(L(r))}` along `L`. -/
noncomputable def lineEntryWeight {n : ℕ} {V : Type u}
    (M : (Fin n → ℝ) →o PreAbstractSimplicialComplex V) (L : PositiveSlopeLine n)
    (σ : Finset V) : ℝ := sInf {r : ℝ | σ ∈ M (L.eval r)}

/-- Fibered barcode realized as a `FiberedFiltration` over `PositiveSlopeLine n`. -/
noncomputable def fiberedBarcodeFiltration {n : ℕ} {V : Type u}
    (M : (Fin n → ℝ) →o PreAbstractSimplicialComplex V)
    (hfin : ∀ L : PositiveSlopeLine n, (lineUnionComplex M L).faces.Finite)
    (hmin : ∀ (L : PositiveSlopeLine n) ⦃σ : Finset V⦄, σ ∈ lineUnionComplex M L →
      IsLeast {r : ℝ | σ ∈ M (L.eval r)} (lineEntryWeight M L σ)) :
    FiberedFiltration (PositiveSlopeLine n) V :=
  ⟨lineUnionComplex M, hfin, lineEntryWeight M, fun L σ _ hσ hτ hτσ ↦ by
    have hτ_mem := ((M (L.eval (lineEntryWeight M L σ))).isRelLowerSet_faces (hmin L hσ).1).2 hτσ hτ
    exact (hmin L ⟨lineEntryWeight M L σ, hτ_mem⟩).2 hτ_mem⟩

/-- The `r`-sublevel of `fiberedBarcodeFiltration` at line `L` recovers `M (L.eval r)`. -/
theorem weightSublevel_fiberedBarcodeFiltration {n : ℕ} {V : Type u}
    (M : (Fin n → ℝ) →o PreAbstractSimplicialComplex V)
    (hfin : ∀ L : PositiveSlopeLine n, (lineUnionComplex M L).faces.Finite)
    (hmin : ∀ (L : PositiveSlopeLine n) ⦃σ : Finset V⦄, σ ∈ lineUnionComplex M L →
      IsLeast {r : ℝ | σ ∈ M (L.eval r)} (lineEntryWeight M L σ))
    (L : PositiveSlopeLine n) (r : ℝ) :
    ((fiberedBarcodeFiltration M hfin hmin).complex L).weightSublevel
        ((fiberedBarcodeFiltration M hfin hmin).isFaceMonotone L) r = M (L.eval r) := by
  refine SetLike.ext fun σ ↦ ?_; rw [PreAbstractSimplicialComplex.mem_weightSublevel_iff]
  change (σ ∈ lineUnionComplex M L ∧ lineEntryWeight M L σ ≤ r) ↔ σ ∈ M (L.eval r)
  exact ⟨fun ⟨hσL, hle⟩ ↦ M.monotone (L.monotone_eval hle) (hmin L hσL).1,
    fun hσr ↦ ⟨⟨r, hσr⟩, (hmin L ⟨r, hσr⟩).2 hσr⟩⟩

/-! ### 5. Base-space stratifications and sections of PD bundles -/

/-- Set of connected components `{connectedComponentIn S x | x ∈ S}` of a subset `S ⊆ B`. -/
@[expose] noncomputable def connectedComponentsOf {B : Type*} [TopologicalSpace B] (S : Set B) :
    Set (Set B) := connectedComponentIn S '' S
@[simp] lemma mem_connectedComponentsOf_iff {B : Type*} [TopologicalSpace B] {S Y : Set B} :
    Y ∈ connectedComponentsOf S ↔ ∃ x ∈ S, connectedComponentIn S x = Y := Iff.rfl

/-- Difference `B^m \ B^{m - 1}` of consecutive skeletons (`B^0` for `m = 0`). -/
@[expose] def diffSkeleton {B : Type*} {n : ℕ} (skeleton : Fin (n + 1) → Set B) (m : Fin (n + 1)) :
    Set B := if _ : m.1 = 0 then skeleton m else skeleton m \ skeleton ⟨m.1 - 1, by omega⟩
@[simp] lemma diffSkeleton_zero {B : Type*} {n : ℕ} (skeleton : Fin (n + 1) → Set B) :
    diffSkeleton skeleton 0 = skeleton 0 := dite_eq_left rfl
@[simp] lemma diffSkeleton_succ {B : Type*} {n : ℕ} (skeleton : Fin (n + 1) → Set B) (k : Fin n) :
    diffSkeleton skeleton k.succ = skeleton k.succ \ skeleton k.castSucc :=
  dite_eq_right (Nat.succ_ne_zero k.1)

/-- Collection of strata `{Y ⊆ B | ∃ m, Y ∈ connectedComponentsOf (diffSkeleton skeleton m)}`. -/
@[expose] def strataSets {B : Type*} [TopologicalSpace B] {n : ℕ}
    (skeleton : Fin (n + 1) → Set B) :
    Set (Set B) := {Y | ∃ m, Y ∈ connectedComponentsOf (diffSkeleton skeleton m)}

/-- Unfolding definition of `strataSets`. -/
theorem strataSets_def {B : Type*} [TopologicalSpace B] {n : ℕ}
    (skeleton : Fin (n + 1) → Set B) :
    strataSets skeleton = {Y | ∃ m, Y ∈ connectedComponentsOf (diffSkeleton skeleton m)} := by rfl

/-- Membership characterization for `strataSets`. -/
theorem mem_strataSets_iff {B : Type*} [TopologicalSpace B] {n : ℕ}
    {skeleton : Fin (n + 1) → Set B} {Y : Set B} :
    Y ∈ strataSets skeleton ↔ ∃ m, Y ∈ connectedComponentsOf (diffSkeleton skeleton m) :=
  Iff.rfl

/-- Smooth manifold stratification `B^0 ⊆ B^1 ⊆ ⋯ ⊆ B^n = B` of `(B, I)` by closed skeletons. -/
structure ManifoldStratification {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (B : Type*) [TopologicalSpace B]
    [ChartedSpace H B] (n : ℕ) where
  /-- Closed `m`-skeletons `B^0 ⊆ ⋯ ⊆ B^n = B`. -/
  skeleton : Fin (n + 1) → Set B
  /-- Closedness of each skeleton `skeleton m`. -/
  isClosed_skeleton : ∀ m : Fin (n + 1), IsClosed (skeleton m)
  /-- Monotonicity `skeleton m₁ ⊆ skeleton m₂` for `m₁ ≤ m₂`. -/
  skeleton_mono : Monotone skeleton
  /-- Top skeleton covers `B`. -/
  skeleton_last : skeleton (Fin.last n) = Set.univ
  /-- Each difference `diffSkeleton skeleton m` is a smooth `m`-dimensional embedded submanifold. -/
  isEmbeddedSubmanifold_diff :
    ∀ m : Fin (n + 1), Manifold.IsEmbeddedSubmanifold I ∞ m.1 (diffSkeleton skeleton m)
  /-- Local finiteness of the family of strata. -/
  locallyFinite_strata : LocallyFinite (fun Y : {Y : Set B // Y ∈ strataSets skeleton} ↦ Y.1)
  /-- Axiom of the Frontier: `(Y₂ ∩ closure Y₁).Nonempty → Y₂ ⊆ closure Y₁`. -/
  frontier_axiom : ∀ ⦃Y₁ Y₂ : Set B⦄, Y₁ ∈ strataSets skeleton → Y₂ ∈ strataSets skeleton →
    (Y₂ ∩ closure Y₁).Nonempty → Y₂ ⊆ closure Y₁

/-- Closed-cover pasting lemma for any locally finite family `{C i}` whose closures cover `B`. -/
theorem continuous_of_locallyFinite_continuousOn_closure {B X ι : Type*} [TopologicalSpace B]
    [TopologicalSpace X] {C : ι → Set B} (hLF : LocallyFinite C)
    (hcov : (⋃ i, closure (C i)) = Set.univ) {g : B → X}
    (hg : ∀ i : ι, ContinuousOn g (closure (C i))) : Continuous g := by
  refine continuous_iff_isClosed.mpr fun F hF ↦ ?_
  have hpre : g ⁻¹' F = ⋃ i, closure (C i) ∩ g ⁻¹' F := by
    rw [← Set.iUnion_inter, hcov, Set.univ_inter]
  exact hpre ▸ (hLF.closure.subset fun _ ↦ Set.inter_subset_left).isClosed_iUnion fun i ↦
    (hg i).preimage_isClosed_of_isClosed isClosed_closure hF

private lemma disjoint_diffSkeleton_of_lt {B : Type*} {n : ℕ} {skeleton : Fin (n + 1) → Set B}
    (hmono : Monotone skeleton) {m₁ m₂ : Fin (n + 1)} (hlt : m₁ < m₂) :
    Disjoint (diffSkeleton skeleton m₁) (diffSkeleton skeleton m₂) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  have hx_skel : x ∈ skeleton m₁ := by
    unfold diffSkeleton at hx₁; split_ifs at hx₁; exacts [hx₁, hx₁.1]
  have hm₂_ne : m₂.1 ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) hlt)
  unfold diffSkeleton at hx₂; rw [dite_eq_right hm₂_ne] at hx₂
  exact hx₂.2 (hmono (Fin.le_def.mpr (Nat.le_sub_one_of_lt hlt)) hx_skel)

section ManifoldStratificationAPI
variable {E H B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B] {n : ℕ}

/-- Set of strata of a `ManifoldStratification`. -/
@[expose] def ManifoldStratification.strata (S : ManifoldStratification I B n) : Set (Set B) :=
  strataSets S.skeleton

/-- Unfolding definition of `ManifoldStratification.strata`. -/
theorem ManifoldStratification.strata_def (S : ManifoldStratification I B n) :
    S.strata = strataSets S.skeleton := by rfl

/-- Bundled subtype of strata `{Y : Set B // Y ∈ S.strata}`. -/
abbrev ManifoldStratification.Stratum (S : ManifoldStratification I B n) : Type _ :=
  {Y : Set B // Y ∈ S.strata}

/-- Every stratum `Y ∈ S.strata` is nonempty and connected. -/
theorem ManifoldStratification.isConnected_of_mem_strata (S : ManifoldStratification I B n)
    {Y : Set B} (hY : Y ∈ S.strata) : IsConnected Y := by
  rcases hY with ⟨m, x, hx, rfl⟩
  exact ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩

/-- Distinct strata of a `ManifoldStratification` are pairwise disjoint. -/
theorem ManifoldStratification.pairwiseDisjoint_strata (S : ManifoldStratification I B n) :
    S.strata.PairwiseDisjoint id := by
  rintro Y₁ ⟨m₁, x₁, hx₁, rfl⟩ Y₂ ⟨m₂, x₂, hx₂, rfl⟩ hne
  change Disjoint (connectedComponentIn _ x₁) (connectedComponentIn _ x₂)
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact (disjoint_diffSkeleton_of_lt S.skeleton_mono hlt).mono
      (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)
  · exact Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦
      hne ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)
  · exact (disjoint_diffSkeleton_of_lt S.skeleton_mono hgt).symm.mono
      (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)

/-- The strata of a `ManifoldStratification` cover `Set.univ`. -/
theorem ManifoldStratification.iUnion_stratum (S : ManifoldStratification I B n) :
    (⋃ Y : S.Stratum, Y.1) = Set.univ := by
  classical
  refine Set.eq_univ_of_forall fun p ↦ ?_
  let A : Finset (Fin (n + 1)) := Finset.univ.filter fun m ↦ p ∈ S.skeleton m
  have hA : A.Nonempty :=
    ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.skeleton_last ▸ Set.mem_univ p⟩⟩
  let m₀ := A.min' hA
  have hp_skel : p ∈ S.skeleton m₀ := (Finset.mem_filter.mp (Finset.min'_mem A hA)).2
  have hp_diff : p ∈ diffSkeleton S.skeleton m₀ := by
    unfold diffSkeleton; split_ifs with hm₀
    · exact hp_skel
    · refine ⟨hp_skel, fun hp_prev ↦ ?_⟩
      have hle := Fin.le_def.mp
        (Finset.min'_le A ⟨m₀.1 - 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_prev⟩))
      change m₀.1 ≤ m₀.1 - 1 at hle; omega
  exact Set.mem_iUnion.mpr ⟨⟨connectedComponentIn (diffSkeleton S.skeleton m₀) p,
    ⟨m₀, p, hp_diff, rfl⟩⟩, mem_connectedComponentIn hp_diff⟩

/-- Every point `p : B` belongs to a unique stratum `Y : S.Stratum`. -/
theorem ManifoldStratification.existsUnique_stratum (S : ManifoldStratification I B n) (p : B) :
    ∃! Y : S.Stratum, p ∈ Y.1 := by
  obtain ⟨Y, hpY⟩ := Set.mem_iUnion.mp (S.iUnion_stratum.symm ▸ Set.mem_univ p)
  exact ⟨Y, hpY, fun Y' hpY' ↦ Subtype.ext (by_contra fun hne ↦
    Set.disjoint_left.mp (S.pairwiseDisjoint_strata Y'.2 Y.2 hne) hpY' hpY)⟩

/-- The closures `{closure Y | Y ∈ S.strata}` form a locally finite family in `B`. -/
theorem ManifoldStratification.locallyFinite_closure_strata (S : ManifoldStratification I B n) :
    LocallyFinite (fun Y : S.Stratum ↦ closure Y.1) := S.locallyFinite_strata.closure

/-- Stratification closed-cover pasting lemma across `{closure Y.1 | Y : S.Stratum}`. -/
theorem ManifoldStratification.continuous_of_continuousOn_closure (S : ManifoldStratification I B n)
    {X : Type*} [TopologicalSpace X] {g : B → X}
    (hg : ∀ Y : S.Stratum, ContinuousOn g (closure Y.1)) : Continuous g := by
  refine continuous_of_locallyFinite_continuousOn_closure S.locallyFinite_strata ?_ hg
  refine Set.eq_univ_iff_forall.mpr fun p ↦ ?_
  obtain ⟨Y, hpY⟩ := Set.mem_iUnion.mp (S.iUnion_stratum.symm ▸ Set.mem_univ p)
  exact Set.mem_iUnion.mpr ⟨Y, subset_closure hpY⟩
end ManifoldStratificationAPI

section BundleSections
variable {B : Type*} [TopologicalSpace B] {V : Type u}

/-- Local section `s : U → TotalSpace F q` of a PD bundle over an open set `U ⊆ B`. -/
@[ext] structure LocalSection (F : FiberedFiltration B V) (q : ℕ) (U : Set B) where
  /-- Openness of the domain `U ⊆ B`. -/
  isOpen_domain : IsOpen U
  /-- Underlying map `U → TotalSpace F q`. -/
  toFun : U → TotalSpace F q
  /-- Continuity of `toFun`. -/
  continuous_toFun : Continuous toFun
  /-- Section identity `π(s(p)) = p` on `U`. -/
  proj_apply : ∀ p : U, bundleProj F q (toFun p) = p.1
/-- Coercion of a `LocalSection` to `U → TotalSpace F q`. -/
instance instCoeFunLocalSection (F : FiberedFiltration B V) (q : ℕ) (U : Set B) :
    CoeFun (LocalSection F q U) (fun _ ↦ U → TotalSpace F q) := ⟨LocalSection.toFun⟩

/-- Global section `s : B → TotalSpace F q` of a PD bundle satisfying `π ∘ s = id`. -/
@[ext] structure GlobalSection (F : FiberedFiltration B V) (q : ℕ) where
  /-- Underlying continuous map `B → TotalSpace F q`. -/
  toFun : B → TotalSpace F q
  /-- Continuity of `toFun`. -/
  continuous_toFun : Continuous toFun
  /-- Section identity `π(s(p)) = p` for every `p : B`. -/
  proj_apply : ∀ p : B, bundleProj F q (toFun p) = p
/-- Coercion of a `GlobalSection` to `B → TotalSpace F q`. -/
instance instCoeFunGlobalSection (F : FiberedFiltration B V) (q : ℕ) :
    CoeFun (GlobalSection F q) (fun _ ↦ B → TotalSpace F q) := ⟨GlobalSection.toFun⟩
@[simp] lemma GlobalSection.fst_val {F : FiberedFiltration B V} {q : ℕ} (s : GlobalSection F q)
    (p : B) : (s p).1.1 = p := s.proj_apply p

/-- Every global section restricts to a `LocalSection` over any open subset `U ⊆ B`. -/
def GlobalSection.restrict {F : FiberedFiltration B V} {q : ℕ} (s : GlobalSection F q) {U : Set B}
    (hU : IsOpen U) : LocalSection F q U :=
  ⟨hU, fun p ↦ s p.1, s.continuous_toFun.comp continuous_subtype_val, fun p ↦ s.proj_apply p.1⟩

/-- A global section `s` is nontrivial if `s(p)` lies off the diagonal at some `p : B`. -/
@[expose] def IsNontrivialGlobalSection {F : FiberedFiltration B V} {q : ℕ}
    (s : GlobalSection F q) : Prop :=
  ∃ p : B, (s p).1.2 ∉ diagramDiagonal

/-- Vine decomposition: finitely many global sections cover all off-diagonal points. -/
@[expose] def HasVineDecomposition (F : FiberedFiltration B V) (q : ℕ) : Prop :=
  ∃ (m : ℕ) (γ : Fin m → GlobalSection F q), ∀ p : B,
    persistenceDiagramSet (F.finite_faces p) (F.isFaceMonotone p) q =
      diagramDiagonal ∪ Set.range fun i : Fin m ↦ (γ i p).1.2

/-- Any vine decomposition of a PD bundle with an off-diagonal point has a nontrivial vine. -/
theorem exists_nontrivialGlobalSection_of_hasVineDecomposition {F : FiberedFiltration B V} {q : ℕ}
    (h : HasVineDecomposition F q) (hoff : ∃ (p : B) (z : EReal × EReal),
      z ∈ persistenceDiagramSet (F.finite_faces p) (F.isFaceMonotone p) q ∧ z ∉ diagramDiagonal) :
    ∃ s : GlobalSection F q, IsNontrivialGlobalSection s := by
  rcases h with ⟨m, γ, hγ⟩; rcases hoff with ⟨p, z, hz_mem, hz_not_diag⟩
  rw [hγ p] at hz_mem; rcases hz_mem with hd | ⟨i, rfl⟩
  exacts [(hz_not_diag hd).elim, ⟨γ i, p, hz_not_diag⟩]

/-- Multiset-level vine decomposition (`theory.tex:92-95`): finitely many global sections whose
off-diagonal values recover `offDiagPersistenceMultiset` with exact multiplicities at every
`p : B`. -/
@[expose] def HasMultisetVineDecomposition (F : FiberedFiltration B V) (q : ℕ) : Prop := by
  classical
  exact ∃ (m : ℕ) (γ : Fin m → GlobalSection F q), ∀ p : B,
    ((Finset.univ.val.map fun i ↦ (γ i p).1.2).filter (· ∉ diagramDiagonal)) =
      offDiagPersistenceMultiset (F.finite_faces p) (F.isFaceMonotone p) q

/-- Any multiset-level vine decomposition yields a set-level `HasVineDecomposition`. -/
theorem HasMultisetVineDecomposition.hasVineDecomposition {F : FiberedFiltration B V} {q : ℕ}
    (h : HasMultisetVineDecomposition F q) : HasVineDecomposition F q := by
  classical
  rcases h with ⟨m, γ, hγ⟩
  refine ⟨m, γ, fun p ↦ Set.ext fun z ↦ ?_⟩
  rw [mem_persistenceDiagramSet_iff, Set.mem_union, Set.mem_range]
  constructor
  · rintro (hz | hz)
    · exact Or.inl hz
    · have hcnt : 0 < (offDiagPersistenceMultiset (F.finite_faces p) (F.isFaceMonotone p) q).count
          z := by
        rw [count_offDiagPersistenceMultiset]; exact hz
      have hmem : z ∈ offDiagPersistenceMultiset (F.finite_faces p) (F.isFaceMonotone p) q :=
        Multiset.count_pos.mp hcnt
      rw [← hγ p, Multiset.mem_filter, Multiset.mem_map] at hmem
      rcases hmem.1 with ⟨i, _, hi⟩
      exact Or.inr ⟨i, hi⟩
  · rintro (hz | ⟨i, rfl⟩)
    · exact Or.inl hz
    · have hprop := (γ i p).2
      simp only [(γ i).fst_val p] at hprop
      exact mem_persistenceDiagramSet_iff.mp hprop
end BundleSections

end Papers.arxiv_2210_05124

end
