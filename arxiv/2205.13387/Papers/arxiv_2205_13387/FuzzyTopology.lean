module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Litan Kumar Das, Kumar Sankar Ray, Prakash
   Chandra Mali, "Coalgebraic Fuzzy geometric logic", arXiv:2205.13387,
   https://arxiv.org/abs/2205.13387. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.CategoryTheory.Endofunctor.Algebra
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Order.Category.Frm
public import Mathlib.Topology.UnitInterval

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Hom.CompleteLattice

/-!
# Fuzzy Topology, Frames, Coalgebras, and Sobriety Duality

This module formalizes Section 2 (Preliminaries) of Litan Kumar Das, Kumar Sankar Ray, and
Prakash Chandra Mali, *Coalgebraic Fuzzy geometric logic* (`arXiv:2205.13387`, `main.tex`
lines 149–363).

## Main definitions

* `FuzzySet`: membership functions `S → unitInterval`, together with complement, direct image,
  and inverse image (`FuzzySet.compl`, `FuzzySet.directImage`, `FuzzySet.preimage`).
* `FuzzyTopologicalSpace`, `FuzzyOpens`: Chang fuzzy topological spaces and their frames of
  fuzzy open sets, with bases, subbases, Kolmogorov (`T₀`) separation, and fuzzy continuity.
* `FuzzySetCat`, `FuzzyTop`, `QFunctor`, `PFunctor`: the categories **FS** and **Fuzzy-Top**
  and the contravariant functors `Q : FuzzyTopᵒᵖ ⥤ FS` and `P : FuzzyTopᵒᵖ ⥤ Frm`.
* `FrameExpr`, `IsFramePresentation`: frame presentations by generators and relations.
* `IsSpatialFrame`, `SpatialFrm`, `PTFunctor`, `IsSober`, `SFuzzyTop`: Kotzé fuzzy sobriety
  and spatial frames.
* `CoalgebraBehavEquiv`, `IsCoalgebraBisim`: behavioural equivalence and coalgebraic
  bisimulations for endofunctors on `FuzzyTop`, reusing `CategoryTheory.Endofunctor.Coalgebra`.

## Main results

* `FuzzySet.preimage_iSup`, `FuzzySet.preimage_iInf`: preservation of arbitrary joins and meets
  by inverse image (`main.tex` Definition `\label{IVP}`).
* `ptsFuzzyTop_isSober`: `PT(F)` is sober for every frame `F`.
* `spatialFrmDualEquivSFuzzyTop`: **Theorem 1** (`main.tex` `\label{s0}`), the dual equivalence
  between the category **S-FRM** of spatial frames and the category **SFuzzy-Top** of sober
  fuzzy topological spaces.
-/

public section

namespace Papers.arxiv_2205_13387

open CategoryTheory unitInterval

universe u v

/-! ### Fuzzy sets and image operators -/

/-- A fuzzy set on `S` is a membership function `S → [0, 1]`. -/
public abbrev FuzzySet (S : Type u) : Type u := S → I

namespace FuzzySet

/-- Grade of membership `gr(s ∈ μ)` of a point `s` in a fuzzy set `μ`. -/
public abbrev grade {S : Type u} (s : S) (μ : FuzzySet S) : I := μ s

/-- Complement `μᶜ(s) = 1 - μ(s)` of a fuzzy set `μ` on `S`. -/
@[expose]
public def compl {S : Type u} (μ : FuzzySet S) : FuzzySet S :=
  fun s ↦ unitInterval.symm (μ s)

@[simp]
theorem compl_apply {S : Type u} (μ : FuzzySet S) (s : S) :
    compl μ s = unitInterval.symm (μ s) := rfl

@[simp]
theorem compl_compl {S : Type u} (μ : FuzzySet S) : compl (compl μ) = μ := by
  funext s
  simp [compl]

/-- Direct image `f(μ)(s) = ⋁ { μ(t) | f t = s }` of a fuzzy set `μ` along `f : S₁ → S₂`. -/
@[expose]
public noncomputable def directImage {S₁ S₂ : Type u} (f : S₁ → S₂) (μ : FuzzySet S₁) :
    FuzzySet S₂ :=
  fun s ↦ ⨆ (t : S₁) (_ : f t = s), μ t

theorem directImage_apply {S₁ S₂ : Type u} (f : S₁ → S₂) (μ : FuzzySet S₁) (s : S₂) :
    directImage f μ s = ⨆ (t : S₁) (_ : f t = s), μ t := rfl

/-- Inverse image `f⁻¹(μ) = μ ∘ f` of a fuzzy set `μ` along `f : S₁ → S₂`. -/
@[expose]
public def preimage {S₁ S₂ : Type u} (f : S₁ → S₂) (μ : FuzzySet S₂) : FuzzySet S₁ :=
  μ ∘ f

@[simp]
theorem preimage_apply {S₁ S₂ : Type u} (f : S₁ → S₂) (μ : FuzzySet S₂) (s : S₁) :
    preimage f μ s = μ (f s) := rfl

@[simp]
theorem preimage_id {S : Type u} (μ : FuzzySet S) : preimage id μ = μ := rfl

theorem preimage_comp {S₁ S₂ S₃ : Type u} (g : S₂ → S₃) (f : S₁ → S₂) (μ : FuzzySet S₃) :
    preimage (g ∘ f) μ = preimage f (preimage g μ) := rfl

@[simp]
theorem preimage_bot {S₁ S₂ : Type u} (f : S₁ → S₂) :
    preimage f (⊥ : FuzzySet S₂) = ⊥ := rfl

@[simp]
theorem preimage_top {S₁ S₂ : Type u} (f : S₁ → S₂) :
    preimage f (⊤ : FuzzySet S₂) = ⊤ := rfl

@[simp]
theorem preimage_inf {S₁ S₂ : Type u} (f : S₁ → S₂) (μ η : FuzzySet S₂) :
    preimage f (μ ⊓ η) = preimage f μ ⊓ preimage f η := rfl

@[simp]
theorem preimage_sup {S₁ S₂ : Type u} (f : S₁ → S₂) (μ η : FuzzySet S₂) :
    preimage f (μ ⊔ η) = preimage f μ ⊔ preimage f η := rfl

@[gcongr]
theorem preimage_mono {S₁ S₂ : Type u} (f : S₁ → S₂) {μ η : FuzzySet S₂} (h : μ ≤ η) :
    preimage f μ ≤ preimage f η :=
  fun s ↦ h (f s)

/-- Preservation of arbitrary joins by inverse image (`main.tex` Definition `\label{IVP}`(i)). -/
theorem preimage_iSup {S₁ S₂ : Type u} {ι : Sort*} (f : S₁ → S₂) (μ : ι → FuzzySet S₂) :
    preimage f (⨆ i, μ i) = ⨆ i, preimage f (μ i) := by
  funext s
  simp [preimage, iSup_apply]

/-- Preservation of arbitrary meets by inverse image (`main.tex` Definition `\label{IVP}`(ii)). -/
theorem preimage_iInf {S₁ S₂ : Type u} {ι : Sort*} (f : S₁ → S₂) (μ : ι → FuzzySet S₂) :
    preimage f (⨅ i, μ i) = ⨅ i, preimage f (μ i) := by
  funext s
  simp [preimage, iInf_apply]

theorem preimage_sSup {S₁ S₂ : Type u} (f : S₁ → S₂) (C : Set (FuzzySet S₂)) :
    preimage f (sSup C) = sSup (preimage f '' C) := by
  funext s
  apply le_antisymm
  · rw [preimage_apply, sSup_apply]
    refine iSup_le fun g ↦ ?_
    have hmem : preimage f g.1 ∈ preimage f '' C := ⟨g.1, g.2, rfl⟩
    exact le_sSup (α := FuzzySet S₁) hmem s
  · rw [sSup_apply]
    refine iSup_le fun g ↦ ?_
    rcases g.2 with ⟨μ, hμ, hgf⟩
    rw [← hgf]
    exact le_sSup (α := FuzzySet S₂) hμ (f s)

theorem preimage_finset_inf {S₁ S₂ : Type u} {α : Type*} (f : S₁ → S₂)
    (F : Finset α) (μ : α → FuzzySet S₂) :
    preimage f (F.inf μ) = F.inf (fun a ↦ preimage f (μ a)) := by
  classical
  refine Finset.induction_on F (by simp) (fun a s _ ih ↦ ?_)
  simp [Finset.inf_insert, ih]

@[gcongr]
theorem directImage_mono {S₁ S₂ : Type u} (f : S₁ → S₂) {μ η : FuzzySet S₁} (h : μ ≤ η) :
    directImage f μ ≤ directImage f η := by
  intro s
  refine iSup₂_le fun t ht ↦ le_trans (h t) ?_
  exact le_iSup₂_of_le t ht le_rfl

/-- Adjunction between direct image and inverse image of fuzzy sets: `f(μ) ≤ η ↔ μ ≤ f⁻¹(η)`. -/
theorem directImage_le_iff {S₁ S₂ : Type u} (f : S₁ → S₂) (μ : FuzzySet S₁) (η : FuzzySet S₂) :
    directImage f μ ≤ η ↔ μ ≤ preimage f η := by
  constructor
  · intro h t
    have hle : μ t ≤ directImage f μ (f t) :=
      le_iSup₂_of_le t (rfl : f t = f t) (le_rfl : μ t ≤ μ t)
    exact le_trans hle (h (f t))
  · intro h s
    refine iSup₂_le fun t ht ↦ ?_
    subst ht
    exact h t

theorem le_preimage_directImage {S₁ S₂ : Type u} (f : S₁ → S₂) (μ : FuzzySet S₁) :
    μ ≤ preimage f (directImage f μ) :=
  (directImage_le_iff f μ (directImage f μ)).mp le_rfl

theorem directImage_preimage_le {S₁ S₂ : Type u} (f : S₁ → S₂) (η : FuzzySet S₂) :
    directImage f (preimage f η) ≤ η :=
  (directImage_le_iff f (preimage f η) η).mpr le_rfl

end FuzzySet

/-! ### Fuzzy topological spaces -/

/-- A Chang fuzzy topology on a set `S` (`main.tex` lines 181–188). -/
@[ext]
public structure FuzzyTopologicalSpace (S : Type u) where
  /-- The collection of fuzzy open sets on `S`. -/
  IsOpen : Set (FuzzySet S)
  /-- The constant-`0` fuzzy set is fuzzy open. -/
  isOpen_bot : (⊥ : FuzzySet S) ∈ IsOpen
  /-- The constant-`1` fuzzy set is fuzzy open. -/
  isOpen_top : (⊤ : FuzzySet S) ∈ IsOpen
  /-- Fuzzy open sets are closed under binary meets. -/
  isOpen_inf : ∀ {μ η}, μ ∈ IsOpen → η ∈ IsOpen → μ ⊓ η ∈ IsOpen
  /-- Fuzzy open sets are closed under arbitrary joins. -/
  isOpen_sSup : ∀ {C : Set (FuzzySet S)}, (∀ μ ∈ C, μ ∈ IsOpen) → sSup C ∈ IsOpen

namespace FuzzyTopologicalSpace

theorem isOpen_sup {S : Type u} (τ : FuzzyTopologicalSpace S) {μ η : FuzzySet S}
    (hμ : μ ∈ τ.IsOpen) (hη : η ∈ τ.IsOpen) : μ ⊔ η ∈ τ.IsOpen := by
  have h : μ ⊔ η = sSup ({μ, η} : Set (FuzzySet S)) := by simp
  rw [h]
  refine τ.isOpen_sSup fun x hx ↦ ?_
  rcases hx with rfl | rfl
  · exact hμ
  · exact hη

theorem isOpen_iSup {S : Type u} {ι : Sort*} (τ : FuzzyTopologicalSpace S)
    {μ : ι → FuzzySet S} (hμ : ∀ i, μ i ∈ τ.IsOpen) : (⨆ i, μ i) ∈ τ.IsOpen := by
  rw [← sSup_range]
  refine τ.isOpen_sSup ?_
  rintro _ ⟨i, rfl⟩
  exact hμ i

theorem isOpen_finset_inf {S : Type u} {α : Type*} (τ : FuzzyTopologicalSpace S)
    (F : Finset α) {μ : α → FuzzySet S} (hμ : ∀ a ∈ F, μ a ∈ τ.IsOpen) :
    F.inf μ ∈ τ.IsOpen := by
  classical
  refine Finset.induction_on F (by simpa using τ.isOpen_top) (fun a s _ ih h ↦ ?_) hμ
  rw [Finset.inf_insert]
  exact τ.isOpen_inf (h a (Finset.mem_insert_self a s))
    (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb))

/-- A subset `B ⊆ τ` is a basis for `(S, τ)` if it is closed under binary meets and every fuzzy
open set is a join of members of `B` (`main.tex` lines 190–196). -/
@[expose]
public def IsBasis {S : Type u} (τ : FuzzyTopologicalSpace S) (B : Set (FuzzySet S)) : Prop :=
  B ⊆ τ.IsOpen ∧
    (∀ b₁ ∈ B, ∀ b₂ ∈ B, b₁ ⊓ b₂ ∈ B) ∧
    ∀ t ∈ τ.IsOpen, ∃ C : Set (FuzzySet S), C ⊆ B ∧ t = sSup C

/-- The collection of all finite meets (including the empty meet `⊤`) of members of `G`. -/
@[expose]
public def finiteMeets {S : Type u} (G : Set (FuzzySet S)) : Set (FuzzySet S) :=
  { μ | ∃ F : Finset (FuzzySet S), (↑F : Set (FuzzySet S)) ⊆ G ∧ μ = F.inf id }

theorem finiteMeets_subset_isOpen {S : Type u} (τ : FuzzyTopologicalSpace S)
    {G : Set (FuzzySet S)} (hG : G ⊆ τ.IsOpen) :
    finiteMeets G ⊆ τ.IsOpen := by
  rintro μ ⟨F, hF, rfl⟩
  exact τ.isOpen_finset_inf F fun g hg ↦ hG (hF hg)

theorem finiteMeets_inf_mem {S : Type u} {G : Set (FuzzySet S)}
    {b₁ b₂ : FuzzySet S} (hb₁ : b₁ ∈ finiteMeets G) (hb₂ : b₂ ∈ finiteMeets G) :
    b₁ ⊓ b₂ ∈ finiteMeets G := by
  classical
  rcases hb₁ with ⟨F₁, hF₁, rfl⟩
  rcases hb₂ with ⟨F₂, hF₂, rfl⟩
  refine ⟨F₁ ∪ F₂, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with h | h
    · exact hF₁ h
    · exact hF₂ h
  · rw [Finset.inf_union]

/-- A subset `G ⊆ τ` is a subbasis for `(S, τ)` iff the finite meets of `G` form a basis
(`main.tex` lines 197–199). -/
@[expose]
public def IsSubbasis {S : Type u} (τ : FuzzyTopologicalSpace S) (G : Set (FuzzySet S)) : Prop :=
  G ⊆ τ.IsOpen ∧ τ.IsBasis (finiteMeets G)

/-- A fuzzy topological space `(S, τ)` is Kolmogorov (`T₀`) if distinct points are separated by
some fuzzy open set (`main.tex` lines 200–202). -/
@[expose]
public def IsKolmogorov {S : Type u} (τ : FuzzyTopologicalSpace S) : Prop :=
  ∀ x y : S, x ≠ y → ∃ g ∈ τ.IsOpen, g x ≠ g y

/-- Two points of a Kolmogorov fuzzy topological space that agree on a subbasis are equal. -/
theorem eq_of_agree_on_subbasis {S : Type u} {τ : FuzzyTopologicalSpace S}
    (hK : τ.IsKolmogorov) {G : Set (FuzzySet S)} (hG : τ.IsSubbasis G)
    {x y : S} (hxy : ∀ g ∈ G, g x = g y) : x = y := by
  by_contra hne
  obtain ⟨t, ht, htxy⟩ := hK x y hne
  obtain ⟨C, hC, rfl⟩ := hG.2.2.2 t ht
  apply htxy
  have hCeq : ∀ c ∈ C, c x = c y := by
    intro c hc
    obtain ⟨F, hF, rfl⟩ := hC hc
    classical
    refine Finset.induction_on F (by simp) (fun a s _ ih hsub ↦ ?_) hF
    simp only [Finset.inf_insert, id_eq, Pi.inf_apply]
    rw [hxy a (hsub (Finset.mem_insert_self a s)),
      ih fun b hb ↦ hsub (Finset.mem_insert_of_mem hb)]
  rw [sSup_apply, sSup_apply]
  refine iSup_congr fun ⟨c, hc⟩ ↦ hCeq c hc

/-- The fuzzy topology generated by an arbitrary subbasis `G` of fuzzy sets on `S`. -/
@[expose]
public def generateFrom {S : Type u} (G : Set (FuzzySet S)) : FuzzyTopologicalSpace S where
  IsOpen := { t | ∃ C : Set (FuzzySet S), C ⊆ finiteMeets G ∧ t = sSup C }
  isOpen_bot := ⟨∅, Set.empty_subset _, by simp⟩
  isOpen_top := ⟨{⊤}, by
    rintro _ rfl
    exact ⟨∅, by simp, by simp⟩, by simp⟩
  isOpen_inf := by
    rintro μ η ⟨C₁, hC₁, rfl⟩ ⟨C₂, hC₂, rfl⟩
    refine ⟨{ b | ∃ b₁ ∈ C₁, ∃ b₂ ∈ C₂, b = b₁ ⊓ b₂ }, ?_, ?_⟩
    · rintro _ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      exact finiteMeets_inf_mem (hC₁ hb₁) (hC₂ hb₂)
    · rw [inf_sSup_eq]
      apply le_antisymm
      · refine iSup₂_le fun b₂ hb₂ ↦ ?_
        rw [sSup_inf_eq]
        refine iSup₂_le fun b₁ hb₁ ↦ ?_
        exact le_sSup ⟨b₁, hb₁, b₂, hb₂, rfl⟩
      · refine sSup_le ?_
        rintro _ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
        exact le_iSup₂_of_le b₂ hb₂ (inf_le_inf_right b₂ (le_sSup hb₁))
  isOpen_sSup := by
    rintro D hD
    refine ⟨⋃ μ ∈ D, { b ∈ finiteMeets G | b ≤ μ }, ?_, ?_⟩
    · intro b hb
      rcases Set.mem_iUnion₂.mp hb with ⟨_, _, hb', _⟩
      exact hb'
    · apply le_antisymm
      · refine sSup_le fun μ hμ ↦ ?_
        obtain ⟨C, hC, rfl⟩ := hD μ hμ
        refine sSup_le fun b hb ↦ le_sSup ?_
        exact Set.mem_iUnion₂.mpr ⟨sSup C, hμ, hC hb, le_sSup hb⟩
      · refine sSup_le fun b hb ↦ ?_
        rcases Set.mem_iUnion₂.mp hb with ⟨μ, hμ, _, hbμ⟩
        exact le_trans hbμ (le_sSup hμ)

theorem mem_generateFrom_of_mem {S : Type u} {G : Set (FuzzySet S)} {g : FuzzySet S}
    (hg : g ∈ G) : g ∈ (generateFrom G).IsOpen := by
  refine ⟨{g}, ?_, by simp⟩
  intro x hx
  have hx' : x = g := Set.mem_singleton_iff.mp hx
  subst hx'
  exact ⟨{x}, by simpa using hg, by simp⟩

end FuzzyTopologicalSpace

/-- A mapping `f : S₁ → S₂` is fuzzy continuous iff preimages of fuzzy open sets are fuzzy open
(`main.tex` lines 203–205). -/
@[expose]
public def IsFuzzyContinuous {S₁ S₂ : Type u} (τ₁ : FuzzyTopologicalSpace S₁)
    (τ₂ : FuzzyTopologicalSpace S₂) (f : S₁ → S₂) : Prop :=
  ∀ g ∈ τ₂.IsOpen, FuzzySet.preimage f g ∈ τ₁.IsOpen

theorem IsFuzzyContinuous.id {S : Type u} (τ : FuzzyTopologicalSpace S) :
    IsFuzzyContinuous τ τ id :=
  fun _ hg ↦ hg

theorem IsFuzzyContinuous.comp {S₁ S₂ S₃ : Type u}
    {τ₁ : FuzzyTopologicalSpace S₁} {τ₂ : FuzzyTopologicalSpace S₂} {τ₃ : FuzzyTopologicalSpace S₃}
    {g : S₂ → S₃} {f : S₁ → S₂}
    (hg : IsFuzzyContinuous τ₂ τ₃ g) (hf : IsFuzzyContinuous τ₁ τ₂ f) :
    IsFuzzyContinuous τ₁ τ₃ (g ∘ f) :=
  fun μ hμ ↦ hf _ (hg μ hμ)

/-- Checking fuzzy continuity on a subbasis suffices. -/
theorem IsFuzzyContinuous.of_subbasis {S₁ S₂ : Type u}
    {τ₁ : FuzzyTopologicalSpace S₁} {τ₂ : FuzzyTopologicalSpace S₂}
    {G : Set (FuzzySet S₂)} (hG : τ₂.IsSubbasis G) {f : S₁ → S₂}
    (hf : ∀ g ∈ G, FuzzySet.preimage f g ∈ τ₁.IsOpen) :
    IsFuzzyContinuous τ₁ τ₂ f := by
  intro t ht
  obtain ⟨C, hC, rfl⟩ := hG.2.2.2 t ht
  rw [FuzzySet.preimage_sSup]
  refine τ₁.isOpen_sSup ?_
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨F, hF, rfl⟩ := hC hb
  rw [FuzzySet.preimage_finset_inf]
  exact τ₁.isOpen_finset_inf F fun g hg ↦ hf g (hF hg)

/-! ### Categories `FS` and `Fuzzy-Top` -/

/-- The category **FS** of fuzzy sets (`main.tex` lines 220–226). -/
public structure FuzzySetCat where
  /-- Underlying carrier set. -/
  carrier : Type u
  /-- Membership function of the fuzzy set. -/
  mem : FuzzySet carrier

namespace FuzzySetCat

public instance : CoeSort FuzzySetCat.{u} (Type u) := ⟨FuzzySetCat.carrier⟩

/-- Morphisms in **FS**: functions `f : X → Y` satisfying `μ_X ≤ f⁻¹(μ_Y)`. -/
@[ext]
public structure Hom (X Y : FuzzySetCat.{u}) where
  /-- Underlying function. -/
  toFun : X → Y
  /-- Monotonicity with respect to membership grades. -/
  le_preimage : X.mem ≤ FuzzySet.preimage toFun Y.mem

public instance : Category.{u} FuzzySetCat.{u} where
  Hom := Hom
  id _ := ⟨id, le_rfl⟩
  comp f g :=
    ⟨g.toFun ∘ f.toFun, le_trans f.le_preimage (FuzzySet.preimage_mono f.toFun g.le_preimage)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp]
theorem id_toFun (X : FuzzySetCat.{u}) : (𝟙 X : X ⟶ X).toFun = id := rfl

@[simp]
theorem comp_toFun {X Y Z : FuzzySetCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).toFun = g.toFun ∘ f.toFun := rfl

/-- Finite product in **FS** of `n` copies of an object, with pointwise infimum membership. -/
@[expose]
public noncomputable def powObj (X : FuzzySetCat.{u}) (n : ℕ) : FuzzySetCat.{u} where
  carrier := Fin n → X
  mem v := ⨅ i : Fin n, X.mem (v i)

/-- The `n`-th power endofunctor on **FS**. -/
@[expose]
public noncomputable def powFunctor (n : ℕ) : FuzzySetCat.{u} ⥤ FuzzySetCat.{u} where
  obj X := powObj X n
  map {X _} f :=
    { toFun := fun (v : Fin n → X) i ↦ f.toFun (v i)
      le_preimage := fun v ↦ le_iInf fun i ↦
        le_trans (iInf_le (fun j ↦ X.mem (v j)) i) (f.le_preimage (v i)) }
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

end FuzzySetCat

/-- The category **Fuzzy-Top** of fuzzy topological spaces and fuzzy continuous maps
(`main.tex` lines 228–234). -/
public structure FuzzyTop where
  /-- Underlying set of points. -/
  carrier : Type u
  /-- Fuzzy topology on the carrier. -/
  top : FuzzyTopologicalSpace carrier

namespace FuzzyTop

public instance : CoeSort FuzzyTop.{u} (Type u) := ⟨FuzzyTop.carrier⟩

/-- Morphisms in **Fuzzy-Top**: fuzzy continuous mappings. -/
@[ext]
public structure Hom (X Y : FuzzyTop.{u}) where
  /-- Underlying function. -/
  toFun : X → Y
  /-- Fuzzy continuity condition. -/
  continuous : IsFuzzyContinuous X.top Y.top toFun

public instance {X Y : FuzzyTop.{u}} : FunLike (Hom X Y) X Y where
  coe := Hom.toFun
  coe_injective _ _ h := Hom.ext h

public instance : Category.{u} FuzzyTop.{u} where
  Hom := Hom
  id X := ⟨id, IsFuzzyContinuous.id X.top⟩
  comp f g := ⟨g.toFun ∘ f.toFun, g.continuous.comp f.continuous⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

@[simp]
theorem id_toFun (X : FuzzyTop.{u}) (x : X) : (𝟙 X : X ⟶ X).toFun x = x := rfl

@[simp]
theorem comp_toFun {X Y Z : FuzzyTop.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f ≫ g).toFun x = g.toFun (f.toFun x) := rfl

theorem hom_ext {X Y : FuzzyTop.{u}} {f g : X ⟶ Y} (h : ∀ x, f.toFun x = g.toFun x) : f = g :=
  Hom.ext (funext h)

end FuzzyTop

/-! ### Frame of fuzzy open sets -/

/-- The type of fuzzy open sets on a fuzzy topological space `X`. -/
@[ext]
public structure FuzzyOpens (X : FuzzyTop.{u}) where
  /-- Underlying membership function `X → [0, 1]`. -/
  val : FuzzySet X
  /-- Witness that `val` belongs to the fuzzy topology on `X`. -/
  isOpen : val ∈ X.top.IsOpen

namespace FuzzyOpens

public instance (X : FuzzyTop.{u}) : FunLike (FuzzyOpens X) X I where
  coe u := u.val
  coe_injective _ _ h := FuzzyOpens.ext h

@[simp]
theorem coe_mk {X : FuzzyTop.{u}} (μ : FuzzySet X) (h : μ ∈ X.top.IsOpen) (x : X) :
    (⟨μ, h⟩ : FuzzyOpens X) x = μ x := rfl

/-- The fuzzy topology on `X` forms a complete lattice (joins and finite meets are pointwise;
arbitrary meets are taken inside the fuzzy topology). -/
public noncomputable instance instCompleteLattice (X : FuzzyTop.{u}) :
    CompleteLattice (FuzzyOpens X) where
  le u v := u.val ≤ v.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := FuzzyOpens.ext (le_antisymm h₁ h₂)
  sup u v := ⟨u.val ⊔ v.val, X.top.isOpen_sup u.isOpen v.isOpen⟩
  le_sup_left _ _ := le_sup_left
  le_sup_right _ _ := le_sup_right
  sup_le _ _ _ := sup_le
  inf u v := ⟨u.val ⊓ v.val, X.top.isOpen_inf u.isOpen v.isOpen⟩
  inf_le_left _ _ := inf_le_left
  inf_le_right _ _ := inf_le_right
  le_inf _ _ _ := le_inf
  top := ⟨⊤, X.top.isOpen_top⟩
  le_top _ := le_top
  bot := ⟨⊥, X.top.isOpen_bot⟩
  bot_le _ := bot_le
  sSup S := ⟨sSup (FuzzyOpens.val '' S), X.top.isOpen_sSup (by
    rintro _ ⟨u, _, rfl⟩
    exact u.isOpen)⟩
  isLUB_sSup S := by
    constructor
    · intro u hu
      change u.val ≤ sSup (FuzzyOpens.val '' S)
      exact le_sSup (Set.mem_image_of_mem FuzzyOpens.val hu)
    · intro v hv
      change sSup (FuzzyOpens.val '' S) ≤ v.val
      refine sSup_le ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hv hu
  sInf S := ⟨sSup (FuzzyOpens.val '' { u : FuzzyOpens X | ∀ v ∈ S, u.val ≤ v.val }),
    X.top.isOpen_sSup (by
      rintro _ ⟨u, _, rfl⟩
      exact u.isOpen)⟩
  isGLB_sInf S := by
    constructor
    · intro v hv
      change sSup (FuzzyOpens.val '' { u : FuzzyOpens X | ∀ w ∈ S, u.val ≤ w.val }) ≤ v.val
      refine sSup_le ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hu v hv
    · intro w hw
      change w.val ≤ sSup (FuzzyOpens.val '' { u : FuzzyOpens X | ∀ v ∈ S, u.val ≤ v.val })
      exact le_sSup (Set.mem_image_of_mem FuzzyOpens.val hw)

theorem le_def {X : FuzzyTop.{u}} {u v : FuzzyOpens X} : u ≤ v ↔ u.val ≤ v.val := Iff.rfl

@[simp]
theorem val_sSup {X : FuzzyTop.{u}} (S : Set (FuzzyOpens X)) :
    (sSup S).val = sSup (FuzzyOpens.val '' S) := rfl

theorem val_iSup {X : FuzzyTop.{u}} {ι : Sort*} (u : ι → FuzzyOpens X) :
    (⨆ i, u i).val = ⨆ i, (u i).val := by
  change sSup (FuzzyOpens.val '' Set.range u) = ⨆ i, (u i).val
  rw [← Set.range_comp, sSup_range]
  rfl

@[simp]
theorem val_top {X : FuzzyTop.{u}} : (⊤ : FuzzyOpens X).val = ⊤ := rfl

@[simp]
theorem val_bot {X : FuzzyTop.{u}} : (⊥ : FuzzyOpens X).val = ⊥ := rfl

@[simp]
theorem val_sup {X : FuzzyTop.{u}} (u v : FuzzyOpens X) :
    (u ⊔ v).val = u.val ⊔ v.val := rfl

@[simp]
theorem val_inf {X : FuzzyTop.{u}} (u v : FuzzyOpens X) :
    (u ⊓ v).val = u.val ⊓ v.val := rfl

theorem val_finset_inf {X : FuzzyTop.{u}} {α : Type*} (F : Finset α) (u : α → FuzzyOpens X) :
    (F.inf u).val = F.inf (fun a ↦ (u a).val) := by
  classical
  refine Finset.induction_on F (by simp) (fun a s _ ih ↦ ?_)
  simp [Finset.inf_insert, ih]

/-- The fuzzy topology on `X` is a frame (`main.tex` Note at lines 247–250). -/
public noncomputable instance instFrame (X : FuzzyTop.{u}) : Order.Frame (FuzzyOpens X) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun u S ↦ by
        rw [le_def, val_inf, val_sSup, inf_sSup_eq]
        refine iSup₂_le ?_
        rintro _ ⟨v, hv, rfl⟩
        have hle : u ⊓ v ≤ ⨆ w ∈ S, u ⊓ w := le_iSup₂_of_le v hv le_rfl
        simpa [le_def, val_inf] using hle }

/-- Evaluation of fuzzy open sets at a point `x : X` defines a frame homomorphism
`FuzzyOpens X → [0, 1]`. -/
@[expose]
public def evalFrameHom (X : FuzzyTop.{u}) (x : X) : FrameHom (FuzzyOpens X) I where
  toFun u := u.val x
  map_inf' _ _ := by simp [val_inf]
  map_top' := by simp [val_top]
  map_sSup' S := by
    rw [val_sSup]
    apply le_antisymm
    · rw [sSup_apply]
      refine iSup_le fun g ↦ ?_
      rcases g.2 with ⟨u, hu, hgu⟩
      rw [← hgu]
      exact le_sSup ⟨u, hu, rfl⟩
    · refine sSup_le ?_
      rintro _ ⟨u, hu, rfl⟩
      exact le_sSup (α := FuzzySet X) (Set.mem_image_of_mem FuzzyOpens.val hu) x

@[simp]
theorem evalFrameHom_apply (X : FuzzyTop.{u}) (x : X) (u : FuzzyOpens X) :
    evalFrameHom X x u = u.val x := rfl

end FuzzyOpens

/-- Inverse image along a fuzzy continuous map defines a frame homomorphism
`FuzzyOpens Y → FuzzyOpens X`. -/
@[expose]
public def FuzzyTop.Hom.frameHom {X Y : FuzzyTop.{u}} (f : X ⟶ Y) :
    FrameHom (FuzzyOpens Y) (FuzzyOpens X) where
  toFun u := ⟨FuzzySet.preimage f.toFun u.val, f.continuous u.val u.isOpen⟩
  map_inf' _ _ := FuzzyOpens.ext (by simp [FuzzyOpens.val_inf])
  map_top' := FuzzyOpens.ext (by simp [FuzzyOpens.val_top])
  map_sSup' S := FuzzyOpens.ext (by
    change FuzzySet.preimage f.toFun (sSup (FuzzyOpens.val '' S)) =
      sSup (FuzzyOpens.val '' ((fun u : FuzzyOpens Y ↦
        (⟨FuzzySet.preimage f.toFun u.val, f.continuous u.val u.isOpen⟩ : FuzzyOpens X)) '' S))
    rw [FuzzySet.preimage_sSup, ← Set.image_comp, ← Set.image_comp]
    rfl)

@[simp]
theorem FuzzyTop.Hom.frameHom_apply {X Y : FuzzyTop.{u}} (f : X ⟶ Y) (u : FuzzyOpens Y) :
    (f.frameHom u).val = FuzzySet.preimage f.toFun u.val := rfl

/-- The contravariant functor `Q : FuzzyTopᵒᵖ ⥤ FS` (`main.tex` Definition `\label{p1}`),
sending a fuzzy topological space `S` to its set of fuzzy open sets as a crisp object in **FS**
and a fuzzy continuous map `φ` to inverse image `φ⁻¹`. -/
@[expose]
public def QFunctor : FuzzyTop.{u}ᵒᵖ ⥤ FuzzySetCat.{u} where
  obj X := ⟨FuzzyOpens X.unop, ⊤⟩
  map f := ⟨fun u ↦ f.unop.frameHom u, fun _ ↦ le_rfl⟩
  map_id _ := FuzzySetCat.Hom.ext (funext fun _ ↦ FuzzyOpens.ext rfl)
  map_comp _ _ := FuzzySetCat.Hom.ext (funext fun _ ↦ FuzzyOpens.ext rfl)

/-- The contravariant functor `P : FuzzyTopᵒᵖ ⥤ Frm` sending a fuzzy topological space to its
frame of fuzzy open sets (`main.tex` lines 323–329). -/
@[expose]
public noncomputable def PFunctor : FuzzyTop.{u}ᵒᵖ ⥤ Frm.{u} where
  obj X := Frm.of (FuzzyOpens X.unop)
  map f := Frm.ofHom f.unop.frameHom
  map_id _ := Frm.ext fun _ ↦ FuzzyOpens.ext rfl
  map_comp _ _ := Frm.ext fun _ ↦ FuzzyOpens.ext rfl

/-! ### Frame presentations (`main.tex` Note `\label{fpr}` and Remark `\label{spr}`) -/

/-- Formal frame expressions generated by a set `G` using `⊤`, binary meets, and joins. -/
public inductive FrameExpr (G : Type u) : Type (u + 1)
  | gen : G → FrameExpr G
  | top : FrameExpr G
  | inf : FrameExpr G → FrameExpr G → FrameExpr G
  | iSup : {J : Type u} → (J → FrameExpr G) → FrameExpr G

namespace FrameExpr

/-- Evaluation of a frame expression in a frame `F` along an assignment `h : G → F`. -/
@[expose]
public noncomputable def eval {G : Type u} {F : Type v} [Order.Frame F] (h : G → F) :
    FrameExpr G → F
  | .gen g => h g
  | .top => ⊤
  | .inf e₁ e₂ => eval h e₁ ⊓ eval h e₂
  | .iSup f => ⨆ j, eval h (f j)

theorem map_eval {G : Type u} {F₁ F₂ : Type v} [Order.Frame F₁] [Order.Frame F₂]
    (φ : FrameHom F₁ F₂) (h : G → F₁) :
    ∀ e : FrameExpr G, φ (eval h e) = eval (φ ∘ h) e
  | .gen _ => rfl
  | .top => map_top φ
  | .inf e₁ e₂ => by simp [eval, map_inf, map_eval φ h e₁, map_eval φ h e₂]
  | .iSup f => by simp [eval, map_iSup, fun j ↦ map_eval φ h (f j)]

end FrameExpr

/-- A presentation `⟨G | R⟩` of a frame `F` via an assignment `h : G → F` (`main.tex` Note
`\label{fpr}`, lines 256–274). -/
@[expose]
public def IsFramePresentation (F : Frm.{u}) (G : Type u)
    (R : Set (FrameExpr G × FrameExpr G)) (h : G → F) : Prop :=
  (∀ r ∈ R, FrameExpr.eval h r.1 = FrameExpr.eval h r.2) ∧
    ∀ (F₂ : Frm.{u}) (h' : G → F₂),
      (∀ r ∈ R, FrameExpr.eval h' r.1 = FrameExpr.eval h' r.2) →
      ∃! g : F ⟶ F₂, ∀ x : G, g (h x) = h' x

/-- Remark `\label{spr}` (`main.tex` lines 275–277): defining a frame homomorphism out of a
presented frame from an assignment respecting the relations `R`. -/
public noncomputable def IsFramePresentation.lift {F F₂ : Frm.{u}} {G : Type u}
    {R : Set (FrameExpr G × FrameExpr G)} {h : G → F}
    (hp : IsFramePresentation F G R h) (h' : G → F₂)
    (hR : ∀ r ∈ R, FrameExpr.eval h' r.1 = FrameExpr.eval h' r.2) : F ⟶ F₂ :=
  (hp.2 F₂ h' hR).choose

theorem IsFramePresentation.lift_gen {F F₂ : Frm.{u}} {G : Type u}
    {R : Set (FrameExpr G × FrameExpr G)} {h : G → F}
    (hp : IsFramePresentation F G R h) (h' : G → F₂)
    (hR : ∀ r ∈ R, FrameExpr.eval h' r.1 = FrameExpr.eval h' r.2) (x : G) :
    hp.lift h' hR (h x) = h' x :=
  (hp.2 F₂ h' hR).choose_spec.1 x

theorem IsFramePresentation.lift_unique {F F₂ : Frm.{u}} {G : Type u}
    {R : Set (FrameExpr G × FrameExpr G)} {h : G → F}
    (hp : IsFramePresentation F G R h) (h' : G → F₂)
    (hR : ∀ r ∈ R, FrameExpr.eval h' r.1 = FrameExpr.eval h' r.2)
    {g : F ⟶ F₂} (hg : ∀ x : G, g (h x) = h' x) :
    g = hp.lift h' hR :=
  (hp.2 F₂ h' hR).choose_spec.2 g hg

/-! ### Spatial frames, `PT`, Kotzé sobriety, and Theorem 1 -/

/-- A frame `F` is spatial if it is isomorphic to `P(S)` for some fuzzy topological space `S`
(`main.tex` Note at lines 330–333). -/
@[expose]
public def IsSpatialFrame : ObjectProperty Frm.{u} :=
  fun F ↦ ∃ X : FuzzyTop.{u}, Nonempty (F ≅ PFunctor.obj (Opposite.op X))

/-- The full subcategory **S-FRM** of spatial frames (`main.tex` line 334). -/
public abbrev SpatialFrm : Type (u + 1) :=
  (IsSpatialFrame : ObjectProperty Frm.{u}).FullSubcategory

/-- The fuzzy set `Ψ(a) : PT(F) → [0, 1]` defined by `Ψ(a)(h) = h(a)` (`main.tex` lines
334–337). -/
@[expose]
public def Psi (F : Frm.{u}) (a : F) : FuzzySet (FrameHom F I) :=
  fun h ↦ h a

@[simp]
theorem Psi_apply (F : Frm.{u}) (a : F) (h : FrameHom F I) : Psi F a h = h a := rfl

theorem Psi_bot (F : Frm.{u}) : Psi F ⊥ = ⊥ := by
  funext h
  exact map_bot h

theorem Psi_top (F : Frm.{u}) : Psi F ⊤ = ⊤ := by
  funext h
  exact map_top h

theorem Psi_inf (F : Frm.{u}) (a b : F) : Psi F (a ⊓ b) = Psi F a ⊓ Psi F b := by
  funext h
  exact map_inf h a b

theorem Psi_sSup (F : Frm.{u}) (S : Set F) : Psi F (sSup S) = sSup (Psi F '' S) := by
  funext h
  rw [Psi_apply, map_sSup]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨a, ha, rfl⟩
    exact le_sSup (α := FuzzySet (FrameHom F I)) (Set.mem_image_of_mem (Psi F) ha) h
  · rw [sSup_apply]
    refine iSup_le fun g ↦ ?_
    rcases g.2 with ⟨a, ha, hga⟩
    rw [← hga]
    exact le_sSup (Set.mem_image_of_mem h ha)

/-- The fuzzy topological space `PT(F)` of frame homomorphisms `F → [0, 1]` equipped with the
fuzzy topology `{ Ψ(a) | a ∈ F }` (`main.tex` lines 334–338). -/
@[expose]
public def ptsFuzzyTop (F : Frm.{u}) : FuzzyTop.{u} where
  carrier := FrameHom F I
  top :=
    { IsOpen := Set.range (Psi F)
      isOpen_bot := ⟨⊥, Psi_bot F⟩
      isOpen_top := ⟨⊤, Psi_top F⟩
      isOpen_inf := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact ⟨a ⊓ b, Psi_inf F a b⟩
      isOpen_sSup := by
        rintro C hC
        classical
        refine ⟨sSup { a : F | Psi F a ∈ C }, ?_⟩
        rw [Psi_sSup]
        congr 1
        ext μ
        constructor
        · rintro ⟨a, ha, rfl⟩
          exact ha
        · intro hμ
          obtain ⟨a, rfl⟩ := hC μ hμ
          exact ⟨a, hμ, rfl⟩ }

/-- The open fuzzy set `Ψ(a)` as an element of `FuzzyOpens (ptsFuzzyTop F)`. -/
@[expose]
public def psiOpen (F : Frm.{u}) (a : F) : FuzzyOpens (ptsFuzzyTop F) :=
  ⟨Psi F a, ⟨a, rfl⟩⟩

@[simp]
theorem psiOpen_apply (F : Frm.{u}) (a : F) (h : FrameHom F I) :
    psiOpen F a h = h a := rfl

/-- The contravariant functor `PT : Frmᵒᵖ ⥤ FuzzyTop` (`main.tex` lines 343–350). -/
@[expose]
public noncomputable def PTFunctor : Frm.{u}ᵒᵖ ⥤ FuzzyTop.{u} where
  obj F := ptsFuzzyTop F.unop
  map {F₁ _} f :=
    { toFun := fun (h : FrameHom F₁.unop I) ↦ h.comp f.unop.hom
      continuous := by
        rintro _ ⟨a, rfl⟩
        exact ⟨f.unop a, rfl⟩ }
  map_id _ := FuzzyTop.hom_ext fun _ ↦ FrameHom.ext fun _ ↦ rfl
  map_comp _ _ := FuzzyTop.hom_ext fun _ ↦ FrameHom.ext fun _ ↦ rfl

/-- Evaluate a point `h ∈ PT(F)` (a frame homomorphism `F → [0, 1]`) at an element `a ∈ F`. -/
public abbrev ptsApply {F : Frm.{u}} (h : ptsFuzzyTop F) (a : F) : I :=
  @DFunLike.coe (FrameHom F I) F (fun _ ↦ I) _ h a

@[simp]
theorem PTFunctor_map_apply {F₁ F₂ : Frm.{u}ᵒᵖ} (f : F₁ ⟶ F₂) (h : FrameHom F₁.unop I)
    (a : F₂.unop) : ptsApply ((PTFunctor.map f).toFun h) a = h (f.unop a) := rfl

/-- The unit map `η_X : X → PT(P(X))` given by `η_X(x)(u) = u(x)` (`main.tex` lines 339–341). -/
@[expose]
public noncomputable def etaMap (X : FuzzyTop.{u}) :
    X ⟶ ptsFuzzyTop (Frm.of (FuzzyOpens X)) where
  toFun x := FuzzyOpens.evalFrameHom X x
  continuous := by
    rintro _ ⟨u, rfl⟩
    exact u.isOpen

@[simp]
theorem etaMap_apply (X : FuzzyTop.{u}) (x : X) (u : FuzzyOpens X) :
    ptsApply ((etaMap X).toFun x) u = u.val x := rfl

/-- A fuzzy topological space `(X, τ)` is sober (Kotzé 1997) iff `η_X : X → PT(τ)` is bijective
(`main.tex` Corollary at lines 339–341). -/
@[expose]
public def IsSober : ObjectProperty FuzzyTop.{u} :=
  fun X ↦ Function.Bijective (etaMap X).toFun

/-- Every sober fuzzy topological space is Kolmogorov (`T₀`). -/
theorem IsSober.isKolmogorov {X : FuzzyTop.{u}} (hS : IsSober X) : X.top.IsKolmogorov := by
  intro x y hne
  by_contra h
  push Not at h
  apply hne
  apply hS.1
  exact FrameHom.ext fun u ↦ h u.val u.isOpen

/-- The frame homomorphism `ζ_F : F → P(PT(F))` sending `a ↦ Ψ(a)` (`main.tex` line 360). -/
@[expose]
public noncomputable def zetaMap (F : Frm.{u}) :
    F ⟶ Frm.of (FuzzyOpens (ptsFuzzyTop F)) :=
  Frm.ofHom
    { toFun := psiOpen F
      map_inf' := fun a b ↦ FuzzyOpens.ext (Psi_inf F a b)
      map_top' := FuzzyOpens.ext (Psi_top F)
      map_sSup' := fun S ↦ FuzzyOpens.ext (by
        change Psi F (sSup S) = sSup (FuzzyOpens.val '' (psiOpen F '' S))
        rw [Psi_sSup, ← Set.image_comp]
        rfl) }

@[simp]
theorem zetaMap_apply (F : Frm.{u}) (a : F) (h : FrameHom F I) :
    (zetaMap F a : FuzzyOpens (ptsFuzzyTop F)).val h = h a := rfl

theorem zetaMap_surjective (F : Frm.{u}) : Function.Surjective (zetaMap F) := by
  rintro ⟨_, ⟨a, rfl⟩⟩
  exact ⟨a, FuzzyOpens.ext rfl⟩

/-- `PT(F)` is sober for every frame `F`. -/
theorem ptsFuzzyTop_isSober (F : Frm.{u}) : IsSober (ptsFuzzyTop F) := by
  constructor
  · intro (h₁ : FrameHom F I) (h₂ : FrameHom F I) heq
    exact FrameHom.ext fun a ↦ congrArg (fun k ↦ ptsApply k (psiOpen F a)) heq
  · intro (k : FrameHom (Frm.of (FuzzyOpens (ptsFuzzyTop F))) I)
    refine ⟨k.comp (zetaMap F).hom, ?_⟩
    exact FrameHom.ext fun ⟨_, ⟨a, rfl⟩⟩ ↦ rfl

/-- A frame `F` is spatial iff `ζ_F : F → P(PT(F))` is bijective. -/
theorem isSpatialFrame_iff_zetaMap_bijective (F : Frm.{u}) :
    IsSpatialFrame F ↔ Function.Bijective (zetaMap F) := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩
    refine ⟨fun a b hab ↦ ?_, zetaMap_surjective F⟩
    have hX : e.hom a = e.hom b := by
      apply FuzzyOpens.ext
      funext x
      let h : FrameHom F I := (FuzzyOpens.evalFrameHom X x).comp e.hom.hom
      have hh : (psiOpen F a).val h = (psiOpen F b).val h :=
        congrFun (FuzzyOpens.ext_iff.mp hab) h
      exact hh
    have hinv := congrArg e.inv hX
    simpa using hinv
  · intro hbij
    refine ⟨ptsFuzzyTop F, ⟨?_⟩⟩
    let e : F ≃o FuzzyOpens (ptsFuzzyTop F) :=
      OrderIso.ofRelIsoLT
        { toEquiv := Equiv.ofBijective (zetaMap F) hbij
          map_rel_iff' := by
            intro a b
            constructor
            · intro hlt
              have hle : a ≤ b := by
                have hinf : zetaMap F (a ⊓ b) = zetaMap F a := by
                  rw [map_inf]
                  exact inf_eq_left.mpr hlt.le
                have hab : a ⊓ b = a := hbij.1 hinf
                exact inf_eq_left.mp hab
              exact lt_of_le_of_ne hle (fun h ↦ hlt.ne (congrArg (zetaMap F) h))
            · intro hlt
              have hle : zetaMap F a ≤ zetaMap F b := OrderHomClass.mono (zetaMap F).hom hlt.le
              exact lt_of_le_of_ne hle (fun h ↦ hlt.ne (hbij.1 h)) }
    exact Frm.Iso.mk e

/-- For a spatial frame `F`, `ζ_F : F ≅ P(PT(F))` is an isomorphism in `Frm`. -/
@[expose]
public noncomputable def zetaIso (F : Frm.{u}) (hF : IsSpatialFrame F) :
    F ≅ Frm.of (FuzzyOpens (ptsFuzzyTop F)) := by
  have hbij : Function.Bijective (zetaMap F).hom := (isSpatialFrame_iff_zetaMap_bijective F).mp hF
  let e : F ≃ FuzzyOpens (ptsFuzzyTop F) := Equiv.ofBijective (zetaMap F).hom hbij
  have hright : ∀ u, (zetaMap F).hom (e.symm u) = u := e.apply_symm_apply
  refine
    { hom := zetaMap F
      inv := Frm.ofHom
        { toFun := e.symm
          map_inf' := fun u v ↦ hbij.1 (by
            rw [hright, map_inf, hright, hright])
          map_top' := hbij.1 (by
            rw [hright, map_top])
          map_sSup' := fun S ↦ hbij.1 (by
            rw [hright, map_sSup]
            congr 1
            ext u
            simp only [Set.mem_image]
            constructor
            · intro hu
              exact ⟨e.symm u, ⟨u, hu, rfl⟩, hright u⟩
            · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
              simpa [hright] using hw) }
      hom_inv_id := Frm.ext e.symm_apply_apply
      inv_hom_id := Frm.ext e.apply_symm_apply }

/-- For a sober fuzzy topological space `X`, `η_X : X ≅ PT(P(X))` is an isomorphism in
`FuzzyTop` (`main.tex` line 361). -/
@[expose]
public noncomputable def etaIso (X : FuzzyTop.{u}) (hS : IsSober X) :
    X ≅ ptsFuzzyTop (Frm.of (FuzzyOpens X)) := by
  let e : X ≃ FrameHom (Frm.of (FuzzyOpens X)) I := Equiv.ofBijective (etaMap X).toFun hS
  refine
    { hom := etaMap X
      inv :=
        { toFun := e.symm
          continuous := by
            intro μ hμ
            refine ⟨⟨μ, hμ⟩, ?_⟩
            funext h
            have hη : (etaMap X).toFun (e.symm h) = h := e.apply_symm_apply h
            calc
              h ⟨μ, hμ⟩ = ptsApply ((etaMap X).toFun (e.symm h)) ⟨μ, hμ⟩ := by rw [hη]
              _ = μ (e.symm h) := rfl }
      hom_inv_id := FuzzyTop.hom_ext e.symm_apply_apply
      inv_hom_id := FuzzyTop.hom_ext e.apply_symm_apply }

@[simp]
theorem etaIso_hom (X : FuzzyTop.{u}) (hS : IsSober X) :
    (etaIso X hS).hom = etaMap X := rfl

/-- The category **SFuzzy-Top** of sober fuzzy topological spaces (`main.tex` line 342). -/
public abbrev SFuzzyTop : Type (u + 1) :=
  (IsSober : ObjectProperty FuzzyTop.{u}).FullSubcategory

/-- Forgetful inclusion `SFuzzyTop ⥤ FuzzyTop`. -/
public abbrev SFuzzyTop.toFuzzyTop : SFuzzyTop.{u} ⥤ FuzzyTop.{u} :=
  (IsSober : ObjectProperty FuzzyTop.{u}).ι

/-- Restricted functor `P : SFuzzyTopᵒᵖ ⥤ SpatialFrm`. -/
@[expose]
public noncomputable def soberPFunctor : SFuzzyTop.{u}ᵒᵖ ⥤ SpatialFrm.{u} where
  obj X := ⟨PFunctor.obj (Opposite.op X.unop.obj), ⟨X.unop.obj, ⟨Iso.refl _⟩⟩⟩
  map f := ObjectProperty.homMk (PFunctor.map f.unop.hom.op)
  map_id _ := ObjectProperty.hom_ext IsSpatialFrame (Frm.ext fun _ ↦ FuzzyOpens.ext rfl)
  map_comp _ _ := ObjectProperty.hom_ext IsSpatialFrame (Frm.ext fun _ ↦ FuzzyOpens.ext rfl)

/-- Restricted functor `PT : SpatialFrmᵒᵖ ⥤ SFuzzyTop`. -/
@[expose]
public noncomputable def spatialPTFunctor : SpatialFrm.{u}ᵒᵖ ⥤ SFuzzyTop.{u} where
  obj F := ⟨PTFunctor.obj (Opposite.op F.unop.obj), ptsFuzzyTop_isSober F.unop.obj⟩
  map f := ObjectProperty.homMk (PTFunctor.map f.unop.hom.op)
  map_id _ := ObjectProperty.hom_ext IsSober
    (FuzzyTop.hom_ext fun _ ↦ FrameHom.ext fun _ ↦ rfl)
  map_comp _ _ := ObjectProperty.hom_ext IsSober
    (FuzzyTop.hom_ext fun _ ↦ FrameHom.ext fun _ ↦ rfl)

/-- Natural isomorphism `ζ : 𝟭 SpatialFrm ≅ spatialPTFunctor.rightOp ⋙ soberPFunctor`. -/
public noncomputable def zetaNatIso :
    𝟭 SpatialFrm.{u} ≅ spatialPTFunctor.rightOp ⋙ soberPFunctor :=
  NatIso.ofComponents
    (fun F ↦ ObjectProperty.isoMk IsSpatialFrame (zetaIso F.obj F.property))
    (fun {_ _} _ ↦ ObjectProperty.hom_ext IsSpatialFrame
      (Frm.ext fun _ ↦ FuzzyOpens.ext rfl))

/-- Natural isomorphism `η : 𝟭 SFuzzyTop ≅ soberPFunctor.rightOp ⋙ spatialPTFunctor`. -/
public noncomputable def etaNatIso :
    𝟭 SFuzzyTop.{u} ≅ soberPFunctor.rightOp ⋙ spatialPTFunctor :=
  NatIso.ofComponents
    (fun X ↦ ObjectProperty.isoMk IsSober (etaIso X.obj X.property))
    (fun {_ _} _ ↦ ObjectProperty.hom_ext IsSober
      (FuzzyTop.hom_ext fun _ ↦ FrameHom.ext fun _ ↦ rfl))

/-- **Theorem 1** (`main.tex` Theorem `\label{s0}`, lines 355–363): the category **S-FRM** of
spatial frames is dually equivalent to the category **SFuzzy-Top** of sober fuzzy topological
spaces. -/
public noncomputable def spatialFrmDualEquivSFuzzyTop :
    SpatialFrm.{u}ᵒᵖ ≌ SFuzzyTop.{u} where
  functor := spatialPTFunctor
  inverse := soberPFunctor.rightOp
  unitIso := NatIso.ofComponents
    (fun F ↦ (zetaNatIso.app F.unop).op.symm)
    (fun {F₁ F₂} f ↦ by
      apply Quiver.Hom.unop_inj
      exact (zetaNatIso.inv.naturality f.unop).symm)
  counitIso := etaNatIso.symm
  functor_unitIso_comp F := by
    apply ObjectProperty.hom_ext IsSober
    apply FuzzyTop.hom_ext
    intro (h : FrameHom F.unop.obj I)
    have hstep :
        (PTFunctor.map (zetaIso F.unop.obj F.unop.property).inv.op).toFun h =
          (etaMap (ptsFuzzyTop F.unop.obj)).toFun h := by
      apply FrameHom.ext
      rintro ⟨_, ⟨a, rfl⟩⟩
      change h ((zetaIso F.unop.obj F.unop.property).inv (zetaMap F.unop.obj a)) = h a
      have hleft : (zetaIso F.unop.obj F.unop.property).inv (zetaMap F.unop.obj a) = a :=
        congrArg (fun k : F.unop.obj ⟶ F.unop.obj ↦ k a)
          (zetaIso F.unop.obj F.unop.property).hom_inv_id
      rw [hleft]
    change (etaIso (ptsFuzzyTop F.unop.obj) (ptsFuzzyTop_isSober F.unop.obj)).inv.toFun
      ((PTFunctor.map (zetaIso F.unop.obj F.unop.property).inv.op).toFun h) = h
    rw [hstep]
    exact congrArg (fun k : ptsFuzzyTop F.unop.obj ⟶ ptsFuzzyTop F.unop.obj ↦ k.toFun h)
      (etaIso (ptsFuzzyTop F.unop.obj) (ptsFuzzyTop_isSober F.unop.obj)).hom_inv_id

/-! ### Coalgebras, behavioural equivalence, and coalgebraic bisimulations (`main.tex` lines
279–318) -/

/-- Behavioural equivalence of states in `T`-coalgebras over `FuzzyTop` (`main.tex` lines
301–304), reusing `CategoryTheory.Endofunctor.Coalgebra`. -/
@[expose]
public def CoalgebraBehavEquiv {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}}
    (A B : Endofunctor.Coalgebra T) (a : A.V) (b : B.V) : Prop :=
  ∃ (C : Endofunctor.Coalgebra T) (g : A ⟶ C) (h : B ⟶ C), g.f.toFun a = h.f.toFun b

/-- Subspace fuzzy topology on a relation `R : X → Y → Prop` induced by the two projections
`π₁ : R → X` and `π₂ : R → Y` (`main.tex` lines 306–318, 659–660). -/
@[expose]
public def relSubspaceSpace {X Y : FuzzyTop.{u}} (R : X → Y → Prop) : FuzzyTop.{u} where
  carrier := { p : X × Y // R p.1 p.2 }
  top := FuzzyTopologicalSpace.generateFrom
    ((fun μ ↦ FuzzySet.preimage (fun p : { p : X × Y // R p.1 p.2 } ↦ p.1.1) μ) '' X.top.IsOpen ∪
     (fun η ↦ FuzzySet.preimage (fun p : { p : X × Y // R p.1 p.2 } ↦ p.1.2) η) '' Y.top.IsOpen)

/-- First projection `π₁ : R → X` in `FuzzyTop`. -/
@[expose]
public def relFst {X Y : FuzzyTop.{u}} (R : X → Y → Prop) : relSubspaceSpace R ⟶ X where
  toFun p := p.1.1
  continuous μ hμ :=
    FuzzyTopologicalSpace.mem_generateFrom_of_mem (Or.inl ⟨μ, hμ, rfl⟩)

/-- Second projection `π₂ : R → Y` in `FuzzyTop`. -/
@[expose]
public def relSnd {X Y : FuzzyTop.{u}} (R : X → Y → Prop) : relSubspaceSpace R ⟶ Y where
  toFun p := p.1.2
  continuous η hη :=
    FuzzyTopologicalSpace.mem_generateFrom_of_mem (Or.inr ⟨η, hη, rfl⟩)

@[simp]
theorem relFst_toFun {X Y : FuzzyTop.{u}} (R : X → Y → Prop) (p : relSubspaceSpace R) :
    (relFst R).toFun p = p.1.1 := rfl

@[simp]
theorem relSnd_toFun {X Y : FuzzyTop.{u}} (R : X → Y → Prop) (p : relSubspaceSpace R) :
    (relSnd R).toFun p = p.1.2 := rfl

/-- Aczel–Mendler coalgebraic bisimulation between `T`-coalgebras in `FuzzyTop` (`main.tex` lines
306–318). -/
@[expose]
public def IsCoalgebraBisim {T : FuzzyTop.{u} ⥤ FuzzyTop.{u}}
    (A B : Endofunctor.Coalgebra T) (R : A.V → B.V → Prop) : Prop :=
  ∃ γ : relSubspaceSpace R ⟶ T.obj (relSubspaceSpace R),
    γ ≫ T.map (relFst R) = relFst R ≫ A.str ∧
    γ ≫ T.map (relSnd R) = relSnd R ≫ B.str

end Papers.arxiv_2205_13387
