module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucio Guerra, "Note about holomorphic maps
   on a compact Riemann surface", arXiv:2201.09289, https://arxiv.org/abs/2201.09289. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Analysis.Complex.RiemannSurface.Differential.Pullback

import TauCeti.Analysis.Complex.RiemannSurface.Differential.FiniteDimensional
import TauCeti.Analysis.Complex.RiemannSurface.Differential.IdentityTheorem
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Twist
import TauCeti.Analysis.Complex.RiemannSurface.Divisor.FiniteDimensional

/-!
# Marked Holomorphic Maps and Classifying Correspondences on a Compact Riemann Surface

Definitions of holomorphic maps `f : X → Y` from a compact connected Riemann surface `X` to a
compact connected Riemann surface `Y` of genus `≥ 2`, marked maps `(f, ω)` with a nonzero
holomorphic `1`-form `ω ∈ H^{1,0}(Y)`, and doubly marked maps `(f, ω, y)` with `y ∈ |div(ω)|`,
together with their isomorphism quotients, unconditional surjectivity of the natural forgetful
maps, the classifying diagram into `H^{1,0}(X) × Div⁺(X)` and `H^{1,0}(X) × ℕ`, and the
equivalence relation `(f, ω, y) ≈ (f', ω', y')` of shared pullback structure.

## Main declarations

* `Papers.«arxiv-2201.09289».SurjectiveRiemannMap`, `MarkedMap₁`, `MarkedMap₁.divisor_nonneg`,
  `MarkedMap₂`: the collections `\mathcal{F}(X)`, `\mathcal{F}^\bullet(X)`, and
  `\mathcal{F}^{\bullet\bullet}(X)`.
* `Papers.«arxiv-2201.09289».MapIsoClass`, `MarkedIsoClass₁`, `MarkedIsoClass₂`: isomorphism
  classes under target biholomorphisms.
* `Papers.«arxiv-2201.09289».forget₂₁`, `forget₁₀`, `surjective_forget₂₁`, `surjective_forget₁₀`:
  natural forgetful maps and their unconditional surjectivity.
* `Papers.«arxiv-2201.09289».classifyingMap₂`, `classifyingMap₁`,
  `classifyingDiagram_comm`: the classifying diagram and its commutativity.
* `Papers.«arxiv-2201.09289».MarkedEquiv₂`, `MarkedEquiv₂.vanishingOrder_eq`: equivalence of
  marked maps and equality of orders `ord_y(ω) = ord_{y'}(ω')`.

## Source correspondence

* `main.tex` (`arXiv:2201.09289`), Sections 1.1–1.3 and 3.1.
-/

@[expose] public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace Papers.arxiv_2201_09289

open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface

universe u

section Collections

variable (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [ConnectedSpace X] [T2Space X]

/-- A surjective finite holomorphic map `f : X → Y` from `X` to a compact connected Hausdorff
Riemann surface `Y` of genus `≥ 2` (encoded via its geometric genus `dim_ℂ H^{1,0}(Y) ≥ 2`). -/
structure SurjectiveRiemannMap where
  /-- The target compact connected Riemann surface. -/
  Y : Type u
  /-- Topology on the target surface. -/
  [topologicalSpace : TopologicalSpace Y]
  /-- Complex chart structure on the target surface. -/
  [chartedSpace : ChartedSpace ℂ Y]
  /-- Complex manifold structure on the target surface. -/
  [isManifold : IsManifold 𝓘(ℂ) 1 Y]
  /-- Compactness of the target surface. -/
  [compactSpace : CompactSpace Y]
  /-- Connectedness of the target surface. -/
  [connectedSpace : ConnectedSpace Y]
  /-- Hausdorff separation of the target surface. -/
  [t2Space : T2Space Y]
  /-- Genus bound `g(Y) = dim_ℂ H^{1,0}(Y) ≥ 2`. -/
  two_le_genus : 2 ≤ Module.finrank ℂ (holomorphicOneForms Y)
  /-- The finite holomorphic map `f : X → Y`. -/
  map : FiniteHolomorphicMap X Y

instance (f : SurjectiveRiemannMap X) : TopologicalSpace f.Y := f.topologicalSpace
instance (f : SurjectiveRiemannMap X) : ChartedSpace ℂ f.Y := f.chartedSpace
instance (f : SurjectiveRiemannMap X) : IsManifold 𝓘(ℂ) 1 f.Y := f.isManifold
instance (f : SurjectiveRiemannMap X) : CompactSpace f.Y := f.compactSpace
instance (f : SurjectiveRiemannMap X) : ConnectedSpace f.Y := f.connectedSpace
instance (f : SurjectiveRiemannMap X) : T2Space f.Y := f.t2Space

/-- A marked holomorphic map `(f, ω)` consisting of `f : X → Y` and a nonzero holomorphic
`1`-form `ω ∈ H^{1,0}(Y)`. -/
structure MarkedMap₁ extends SurjectiveRiemannMap X where
  /-- The holomorphic `1`-form on the target surface. -/
  form : OneForm Y
  /-- Holomorphy of `form` everywhere on `Y`. -/
  holomorphic : form ∈ holomorphicOneForms Y
  /-- Non-vanishing of `form`. -/
  ne_zero : form ≠ 0

/-- A doubly marked holomorphic map `(f, ω, y)` consisting of `(f, ω)` and a point `y ∈ |div(ω)|`
in the support of the divisor of `ω`. -/
structure MarkedMap₂ extends MarkedMap₁ X where
  /-- The marked zero `y ∈ Y` of `form`. -/
  point : Y
  /-- Membership of `point` in the support of `div(form)`. -/
  mem_support : point ∈ form.divisor.support

end Collections

section BasicProperties

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Every map in `SurjectiveRiemannMap X` is surjective onto its target surface. -/
theorem SurjectiveRiemannMap.surjective [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X]
    (f : SurjectiveRiemannMap X) : Surjective f.map :=
  f.map.surjective

/-- The degree `deg(f)` of a map in `SurjectiveRiemannMap X` is positive. -/
theorem SurjectiveRiemannMap.degree_pos [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X]
    (f : SurjectiveRiemannMap X) : 0 < degree f.map :=
  TauCeti.RiemannSurface.degree_pos f.map

/-- Every marked `1`-form `ω` on `Y` has finite order at every point of `Y`. -/
theorem MarkedMap₁.order_ne_top (m : MarkedMap₁ X) (y : m.Y) : m.form.order y ≠ ⊤ := by
  intro htop
  exact m.ne_zero ((OneForm.order_eq_top_iff_eq_zero (mem_holomorphicOneForms.1 m.holomorphic) y).1
    htop)

/-- The divisor of a marked `1`-form `ω` is effective. -/
theorem MarkedMap₁.divisor_nonneg (m : MarkedMap₁ X) : 0 ≤ m.form.divisor :=
  OneForm.divisor_nonneg (mem_holomorphicOneForms.1 m.holomorphic)

/-- The vanishing order `n = ord_y(ω)` at the marked point `y ∈ |div(ω)|` as a natural number. -/
noncomputable def MarkedMap₂.vanishingOrder (m : MarkedMap₂ X) : ℕ :=
  (WeilDivisor.coeff m.form.divisor m.point).toNat

/-- At the marked point `y ∈ |div(ω)|`, the coefficient of `div(ω)` is positive. -/
theorem MarkedMap₂.coeff_divisor_pos (m : MarkedMap₂ X) :
    0 < WeilDivisor.coeff m.form.divisor m.point := by
  have hne : WeilDivisor.coeff m.form.divisor m.point ≠ 0 :=
    WeilDivisor.mem_support_iff.1 m.mem_support
  have hnn : 0 ≤ WeilDivisor.coeff m.form.divisor m.point :=
    WeilDivisor.coeff_nonneg m.toMarkedMap₁.divisor_nonneg m.point
  omega

/-- The vanishing order `n = ord_y(ω)` is at least `1`. -/
theorem MarkedMap₂.one_le_vanishingOrder (m : MarkedMap₂ X) : 1 ≤ m.vanishingOrder := by
  have hpos := m.coeff_divisor_pos
  simp only [MarkedMap₂.vanishingOrder]
  omega

/-- The `WithTop ℤ` order of `ω` at the marked point `y` equals `(m.vanishingOrder : ℤ)`. -/
theorem MarkedMap₂.order_point_eq (m : MarkedMap₂ X) :
    m.form.order m.point = (m.vanishingOrder : ℤ) := by
  have hmer : ∀ y, m.form.MeromorphicAt y := fun y ↦
    (mem_holomorphicOneForms.1 m.holomorphic y).meromorphicAt
  have hcoe := OneForm.coe_coeff_divisor hmer (m.toMarkedMap₁.order_ne_top m.point)
  have hpos := m.coeff_divisor_pos
  rw [← hcoe]
  simp only [MarkedMap₂.vanishingOrder, WithTop.coe_inj]
  omega

end BasicProperties

section Isomorphism

section Relations

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Two maps `f : X → Y` and `f' : X → Y'` are isomorphic if there is a biholomorphism
`g : Y ≃ₘ Y'` with `g ∘ f = f'`. -/
def MapIso (f f' : SurjectiveRiemannMap X) : Prop :=
  ∃ g : f.Y ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ f'.Y, ∀ x : X, g (f.map x) = f'.map x

/-- Reflexivity of `MapIso`. -/
theorem MapIso.refl (f : SurjectiveRiemannMap X) : MapIso f f :=
  ⟨Diffeomorph.refl 𝓘(ℂ) f.Y ∞, fun _ ↦ rfl⟩

/-- Symmetry of `MapIso`. -/
theorem MapIso.symm {f f' : SurjectiveRiemannMap X} (h : MapIso f f') : MapIso f' f := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g.symm, fun x ↦ ?_⟩
  rw [← hg x, g.symm_apply_apply]

/-- Transitivity of `MapIso`. -/
theorem MapIso.trans {f₁ f₂ f₃ : SurjectiveRiemannMap X} (h₁₂ : MapIso f₁ f₂)
    (h₂₃ : MapIso f₂ f₃) : MapIso f₁ f₃ := by
  obtain ⟨g₁₂, hg₁₂⟩ := h₁₂
  obtain ⟨g₂₃, hg₂₃⟩ := h₂₃
  refine ⟨g₁₂.trans g₂₃, fun x ↦ ?_⟩
  change g₂₃ (g₁₂ (f₁.map x)) = f₃.map x
  rw [hg₁₂ x, hg₂₃ x]

/-- Two marked maps `(f, ω)` and `(f', ω')` are isomorphic if there is a biholomorphism
`g : Y ≃ₘ Y'` with `g ∘ f = f'` and `g^*(ω') = ω`. -/
def MarkedIso₁ (m m' : MarkedMap₁ X) : Prop :=
  ∃ g : m.Y ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ m'.Y,
    (∀ x : X, g (m.map x) = m'.map x) ∧ m'.form.pullback g = m.form

/-- Reflexivity of `MarkedIso₁`. -/
theorem MarkedIso₁.refl (m : MarkedMap₁ X) : MarkedIso₁ m m :=
  ⟨Diffeomorph.refl 𝓘(ℂ) m.Y ∞, fun _ ↦ rfl, OneForm.pullback_id m.form⟩

/-- Symmetry of `MarkedIso₁`. -/
theorem MarkedIso₁.symm {m m' : MarkedMap₁ X} (h : MarkedIso₁ m m') : MarkedIso₁ m' m := by
  obtain ⟨g, hgf, hgω⟩ := h
  refine ⟨g.symm, fun x ↦ ?_, ?_⟩
  · rw [← hgf x, g.symm_apply_apply]
  · rw [← hgω, ← OneForm.pullback_comp m'.form
      (g.symm.mdifferentiable (by simp)) (g.mdifferentiable (by simp))]
    have hcomp : (g : m.Y → m'.Y) ∘ (g.symm : m'.Y → m.Y) = id := by
      funext y
      exact g.apply_symm_apply y
    rw [hcomp, OneForm.pullback_id]

/-- Transitivity of `MarkedIso₁`. -/
theorem MarkedIso₁.trans {m₁ m₂ m₃ : MarkedMap₁ X} (h₁₂ : MarkedIso₁ m₁ m₂)
    (h₂₃ : MarkedIso₁ m₂ m₃) : MarkedIso₁ m₁ m₃ := by
  obtain ⟨g₁₂, hgf₁₂, hgω₁₂⟩ := h₁₂
  obtain ⟨g₂₃, hgf₂₃, hgω₂₃⟩ := h₂₃
  refine ⟨g₁₂.trans g₂₃, fun x ↦ ?_, ?_⟩
  · change g₂₃ (g₁₂ (m₁.map x)) = m₃.map x
    rw [hgf₁₂ x, hgf₂₃ x]
  · change m₃.form.pullback (g₂₃ ∘ g₁₂) = m₁.form
    rw [OneForm.pullback_comp m₃.form
      (g₁₂.mdifferentiable (by simp)) (g₂₃.mdifferentiable (by simp)), hgω₂₃, hgω₁₂]

/-- Two doubly marked maps `(f, ω, y)` and `(f', ω', y')` are isomorphic if there is a
biholomorphism `g : Y ≃ₘ Y'` with `g ∘ f = f'`, `g^*(ω') = ω`, and `g(y) = y'`. -/
def MarkedIso₂ (m m' : MarkedMap₂ X) : Prop :=
  ∃ g : m.Y ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ m'.Y,
    (∀ x : X, g (m.map x) = m'.map x) ∧ m'.form.pullback g = m.form ∧ g m.point = m'.point

/-- Reflexivity of `MarkedIso₂`. -/
theorem MarkedIso₂.refl (m : MarkedMap₂ X) : MarkedIso₂ m m :=
  ⟨Diffeomorph.refl 𝓘(ℂ) m.Y ∞, fun _ ↦ rfl, OneForm.pullback_id m.form, rfl⟩

/-- Symmetry of `MarkedIso₂`. -/
theorem MarkedIso₂.symm {m m' : MarkedMap₂ X} (h : MarkedIso₂ m m') : MarkedIso₂ m' m := by
  obtain ⟨g, hgf, hgω, hgy⟩ := h
  refine ⟨g.symm, fun x ↦ ?_, ?_, ?_⟩
  · rw [← hgf x, g.symm_apply_apply]
  · rw [← hgω, ← OneForm.pullback_comp m'.form
      (g.symm.mdifferentiable (by simp)) (g.mdifferentiable (by simp))]
    have hcomp : (g : m.Y → m'.Y) ∘ (g.symm : m'.Y → m.Y) = id := by
      funext y
      exact g.apply_symm_apply y
    rw [hcomp, OneForm.pullback_id]
  · rw [← hgy, g.symm_apply_apply]

/-- Transitivity of `MarkedIso₂`. -/
theorem MarkedIso₂.trans {m₁ m₂ m₃ : MarkedMap₂ X} (h₁₂ : MarkedIso₂ m₁ m₂)
    (h₂₃ : MarkedIso₂ m₂ m₃) : MarkedIso₂ m₁ m₃ := by
  obtain ⟨g₁₂, hgf₁₂, hgω₁₂, hgy₁₂⟩ := h₁₂
  obtain ⟨g₂₃, hgf₂₃, hgω₂₃, hgy₂₃⟩ := h₂₃
  refine ⟨g₁₂.trans g₂₃, fun x ↦ ?_, ?_, ?_⟩
  · change g₂₃ (g₁₂ (m₁.map x)) = m₃.map x
    rw [hgf₁₂ x, hgf₂₃ x]
  · change m₃.form.pullback (g₂₃ ∘ g₁₂) = m₁.form
    rw [OneForm.pullback_comp m₃.form
      (g₁₂.mdifferentiable (by simp)) (g₂₃.mdifferentiable (by simp)), hgω₂₃, hgω₁₂]
  · change g₂₃ (g₁₂ m₁.point) = m₃.point
    rw [hgy₁₂, hgy₂₃]

end Relations

section Quotients

variable (X : Type u) [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Setoid of isomorphic maps on `SurjectiveRiemannMap X`. -/
def mapSetoid : Setoid (SurjectiveRiemannMap X) where
  r := MapIso
  iseqv := ⟨MapIso.refl, MapIso.symm, MapIso.trans⟩

/-- The collection `\overline{\mathcal{F}(X)}` of isomorphism classes of maps. -/
abbrev MapIsoClass := Quotient (mapSetoid X)

/-- Setoid of isomorphic singly marked maps on `MarkedMap₁ X`. -/
def markedSetoid₁ : Setoid (MarkedMap₁ X) where
  r := MarkedIso₁
  iseqv := ⟨MarkedIso₁.refl, MarkedIso₁.symm, MarkedIso₁.trans⟩

/-- The collection `\overline{\mathcal{F}^\bullet(X)}` of isomorphism classes of singly marked
maps. -/
abbrev MarkedIsoClass₁ := Quotient (markedSetoid₁ X)

/-- Setoid of isomorphic doubly marked maps on `MarkedMap₂ X`. -/
def markedSetoid₂ : Setoid (MarkedMap₂ X) where
  r := MarkedIso₂
  iseqv := ⟨MarkedIso₂.refl, MarkedIso₂.symm, MarkedIso₂.trans⟩

/-- The collection `\overline{\mathcal{F}^{\bullet\bullet}(X)}` of isomorphism classes of
doubly marked maps. -/
abbrev MarkedIsoClass₂ := Quotient (markedSetoid₂ X)

end Quotients

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The forgetful map from `\overline{\mathcal{F}^{\bullet\bullet}(X)}` to
`\overline{\mathcal{F}^\bullet(X)}` dropping the marked point `y`. -/
def forget₂₁ : MarkedIsoClass₂ X → MarkedIsoClass₁ X :=
  Quotient.lift (fun m ↦ ⟦m.toMarkedMap₁⟧) fun _ _ ⟨g, hgf, hgω, _⟩ ↦
    Quotient.sound ⟨g, hgf, hgω⟩

/-- The forgetful map `\overline{\mathcal{F}^\bullet(X)} → \overline{\mathcal{F}(X)}`
dropping the marked `1`-form `ω`. -/
def forget₁₀ : MarkedIsoClass₁ X → MapIsoClass X :=
  Quotient.lift (fun m ↦ ⟦m.toSurjectiveRiemannMap⟧) fun _ _ ⟨g, hgf, _⟩ ↦
    Quotient.sound ⟨g, hgf⟩

/-- Every marked `1`-form `ω` on a target surface `Y` of genus `≥ 2` has positive divisor
degree `deg(div ω) ≥ 1`. -/
theorem MarkedMap₁.degree_divisor_pos (m : MarkedMap₁ X) :
    0 < WeilDivisor.degree m.form.divisor := by
  classical
  have hmer : ∀ y, m.form.MeromorphicAt y := fun y ↦
    (mem_holomorphicOneForms.1 m.holomorphic y).meromorphicAt
  have heq := (holomorphicOneFormsEquivDivisorSections m.form hmer m.order_ne_top).finrank_eq
  have hle := divisorSections.finrank_le_one_add_sum_toNat m.form.divisor
  have hgen := m.two_le_genus
  have hsum : ((∑ y ∈ m.form.divisor.support, (m.form.divisor y).toNat : ℕ) : ℤ) =
      WeilDivisor.degree m.form.divisor := by
    rw [WeilDivisor.degree_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    exact Int.toNat_of_nonneg (WeilDivisor.coeff_nonneg m.divisor_nonneg y)
  omega

/-- The natural forgetful map `\overline{\mathcal{F}^\bullet(X)} → \overline{\mathcal{F}(X)}`
is surjective. -/
theorem surjective_forget₁₀ : Surjective (forget₁₀ (X := X)) := by
  intro c
  induction c using Quotient.ind with
  | _ f =>
    have hpos : 0 < Module.finrank ℂ (holomorphicOneForms f.Y) :=
      lt_of_lt_of_le (by omega) f.two_le_genus
    have hnt : Nontrivial (holomorphicOneForms f.Y) := Module.finrank_pos_iff.1 hpos
    obtain ⟨eta, heta⟩ := exists_ne (0 : holomorphicOneForms f.Y)
    have heta_ne : eta.1 ≠ 0 := fun h ↦ heta (Subtype.ext h)
    refine ⟨⟦⟨f, eta.1, eta.2, heta_ne⟩⟧, rfl⟩

/-- The natural forgetful map
`\overline{\mathcal{F}^{\bullet\bullet}(X)} → \overline{\mathcal{F}^\bullet(X)}` is
surjective. -/
theorem surjective_forget₂₁ : Surjective (forget₂₁ (X := X)) := by
  intro c
  induction c using Quotient.ind with
  | _ m =>
    have hne0 : m.form.divisor ≠ 0 := by
      intro h0
      have hd := m.degree_divisor_pos
      rw [h0, map_zero] at hd
      omega
    obtain ⟨y, hy⟩ := Finsupp.support_nonempty_iff.2 hne0
    exact ⟨⟦⟨m, y, hy⟩⟧, rfl⟩

end Isomorphism

section ClassifyingDiagram

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- Pullback of a holomorphic `1`-form by a finite holomorphic map is holomorphic. -/
theorem pullback_mem_holomorphicOneForms (m : MarkedMap₁ X) :
    m.form.pullback m.map ∈ holomorphicOneForms X := by
  rw [mem_holomorphicOneForms]
  intro x
  exact (mem_holomorphicOneForms.1 m.holomorphic (m.map x)).pullback
    (Eventually.of_forall m.map.holomorphic)

/-- Pullback of a nonzero holomorphic `1`-form by a finite holomorphic map is nonzero. -/
theorem pullback_ne_zero [Nonempty X] (m : MarkedMap₁ X) : m.form.pullback m.map ≠ 0 := by
  intro hzero
  obtain ⟨x⟩ : Nonempty X := inferInstance
  have hord : (m.form.pullback m.map).order x = ⊤ := by
    rw [hzero]
    exact OneForm.order_zero x
  have hpb := OneForm.order_pullback
    ((mem_holomorphicOneForms.1 m.holomorphic (m.map x)).meromorphicAt)
    (Eventually.of_forall m.map.holomorphic) (m.map.not_eventuallyConst x)
  rw [hord] at hpb
  have hfin := m.order_ne_top (m.map x)
  lift m.form.order (m.map x) to ℤ using hfin with k
  norm_cast at hpb

/-- Pullback of holomorphic `1`-forms along a finite holomorphic map `f : X → Y` is injective. -/
theorem pullback_holomorphicOneForms_injective [Nonempty X] (f : SurjectiveRiemannMap X) :
    Injective (fun (η : holomorphicOneForms f.Y) ↦
      (⟨η.1.pullback f.map, by
        rw [mem_holomorphicOneForms]
        intro x
        exact (mem_holomorphicOneForms.1 η.2 (f.map x)).pullback
          (Eventually.of_forall f.map.holomorphic)⟩ : holomorphicOneForms X)) := by
  intro η₁ η₂ h
  by_contra hne
  have hsub_ne : (η₁ - η₂).1 ≠ 0 := fun h0 ↦ hne (sub_eq_zero.1 (Subtype.ext h0))
  let m : MarkedMap₁ X := ⟨f, (η₁ - η₂).1, (η₁ - η₂).2, hsub_ne⟩
  apply pullback_ne_zero m
  have h12 : η₁.1.pullback f.map = η₂.1.pullback f.map := congrArg Subtype.val h
  change (η₁.1 - η₂.1).pullback f.map = 0
  rw [OneForm.pullback_sub, h12, sub_self]

/-- Existence of a map `f ∈ \mathcal{F}(X)` implies `2 ≤ dim_ℂ H^{1,0}(X)`. -/
theorem SurjectiveRiemannMap.two_le_finrank_source [CompactSpace X] [ConnectedSpace X]
    (f : SurjectiveRiemannMap X) : 2 ≤ Module.finrank ℂ (holomorphicOneForms X) := by
  let L : holomorphicOneForms f.Y →ₗ[ℂ] holomorphicOneForms X :=
    { toFun := fun η ↦ ⟨η.1.pullback f.map, by
        rw [mem_holomorphicOneForms]
        intro x
        exact (mem_holomorphicOneForms.1 η.2 (f.map x)).pullback
          (Eventually.of_forall f.map.holomorphic)⟩
      map_add' := fun η₁ η₂ ↦ Subtype.ext (OneForm.pullback_add η₁.1 η₂.1 f.map)
      map_smul' := fun c η ↦ Subtype.ext (OneForm.pullback_const_smul c η.1 f.map) }
  exact f.two_le_genus.trans (LinearMap.finrank_le_finrank_of_injective (f := L)
    (pullback_holomorphicOneForms_injective f))

/-- Composing a finite holomorphic map with a target biholomorphism preserves local
multiplicities. -/
theorem localMultiplicity_diffeomorph_comp {Y Y' : Type u} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [IsManifold 𝓘(ℂ) 1 Y] [TopologicalSpace Y'] [ChartedSpace ℂ Y'] [IsManifold 𝓘(ℂ) 1 Y']
    (f : FiniteHolomorphicMap X Y) (g : Y ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Y') (x : X) :
    localMultiplicity (g ∘ f) x = localMultiplicity f x := by
  have hg_diff : ∀ y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g : Y → Y') y := g.mdifferentiable (by simp)
  have hg_one : localMultiplicity (g : Y → Y') (f x) = 1 :=
    (localMultiplicity_eq_one_iff (Eventually.of_forall hg_diff)).2
      ⟨univ, univ_mem, g.injective.injOn⟩
  rw [localMultiplicity_comp_of_eventually_mdifferentiableAt
    (Eventually.of_forall hg_diff) (Eventually.of_forall f.holomorphic), hg_one, one_mul]

/-- Isomorphic doubly marked maps have equal pullback `1`-forms and pullback point divisors. -/
theorem MarkedIso₂.pullback_eq {m m' : MarkedMap₂ X} (h : MarkedIso₂ m m') :
    m.form.pullback m.map = m'.form.pullback m'.map ∧
      divisorPullback m.map (WeilDivisor.ofPoint m.point) =
        divisorPullback m'.map (WeilDivisor.ofPoint m'.point) := by
  obtain ⟨g, hgf, hgω, hgy⟩ := h
  have hcomp_map : (g : m.Y → m'.Y) ∘ m.map = m'.map := funext hgf
  refine ⟨?_, ?_⟩
  · rw [← hgω, ← OneForm.pullback_comp m'.form m.map.holomorphic
      (g.mdifferentiable (by simp)), hcomp_map]
  · apply WeilDivisor.ext
    intro x
    rw [coeff_divisorPullback, coeff_divisorPullback, ← hgy, ← hgf x]
    by_cases hfx : m.map x = m.point
    · rw [hfx, WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_self, mul_one, mul_one]
      have hloc := localMultiplicity_diffeomorph_comp m.map g x
      rw [hcomp_map] at hloc
      exact congrArg Nat.cast hloc.symm
    · have hgne : g (m.map x) ≠ g m.point := fun h ↦ hfx (g.injective h)
      rw [WeilDivisor.coeff_ofPoint_of_ne hfx, WeilDivisor.coeff_ofPoint_of_ne hgne,
        mul_zero, mul_zero]

section CompactDiagram

variable [CompactSpace X] [T2Space X]

/-- For `(f, ω, y) ∈ \mathcal{F}^{\bullet\bullet}(X)`, the pullback divisor `f^*(y)` satisfies
`0 < f^*(y) ≤ div(f^*(ω))`. -/
theorem divisorPullback_point_pos_and_le_divisor_pullback (m : MarkedMap₂ X) :
    0 < divisorPullback m.map (WeilDivisor.ofPoint m.point) ∧
      divisorPullback m.map (WeilDivisor.ofPoint m.point) ≤
        (m.form.pullback m.map).divisor := by
  have hnn : 0 ≤ divisorPullback m.map (WeilDivisor.ofPoint m.point) :=
    divisorPullback_nonneg (WeilDivisor.ofPoint_nonneg m.point) m.map
  have hne : divisorPullback m.map (WeilDivisor.ofPoint m.point) ≠ 0 := by
    intro h0
    have hdeg := degree_divisorPullback_ofPoint m.map m.point
    rw [h0, map_zero] at hdeg
    have hdpos := m.toSurjectiveRiemannMap.degree_pos
    omega
  refine ⟨lt_of_le_of_ne hnn (Ne.symm hne), ?_⟩
  have hmerY : ∀ y, m.form.MeromorphicAt y := fun y ↦
    (mem_holomorphicOneForms.1 m.holomorphic y).meromorphicAt
  rw [OneForm.divisor_pullback m.form m.map hmerY m.toMarkedMap₁.order_ne_top]
  have hle : WeilDivisor.ofPoint m.point ≤ m.form.divisor := by
    rw [Finsupp.le_def]
    intro z
    change WeilDivisor.coeff (WeilDivisor.ofPoint m.point) z ≤ WeilDivisor.coeff m.form.divisor z
    by_cases hzy : z = m.point
    · subst hzy
      rw [WeilDivisor.coeff_ofPoint_self]
      exact m.coeff_divisor_pos
    · rw [WeilDivisor.coeff_ofPoint_of_ne hzy]
      exact WeilDivisor.coeff_nonneg m.toMarkedMap₁.divisor_nonneg z
  have hpb_le : divisorPullback m.map (WeilDivisor.ofPoint m.point) ≤
      divisorPullback m.map m.form.divisor := by
    rw [Finsupp.le_def]
    intro x
    change WeilDivisor.coeff (divisorPullback m.map (WeilDivisor.ofPoint m.point)) x ≤
      WeilDivisor.coeff (divisorPullback m.map m.form.divisor) x
    rw [coeff_divisorPullback, coeff_divisorPullback]
    exact mul_le_mul_of_nonneg_left (Finsupp.le_def.1 hle (m.map x))
      (Int.natCast_nonneg _)
  have hram_nn : 0 ≤ ramificationDivisor m.map := by
    rw [WeilDivisor.nonneg_iff]
    intro x
    rw [coeff_ramificationDivisor]
    have hm := localMultiplicity_pos m.map x
    omega
  exact le_add_of_le_of_nonneg hpb_le hram_nn

/-- Isomorphic singly marked maps have equal pullback `1`-forms and degrees. -/
theorem MarkedIso₁.pullback_eq [Nonempty X] {m m' : MarkedMap₁ X} (h : MarkedIso₁ m m') :
    m.form.pullback m.map = m'.form.pullback m'.map ∧ degree m.map = degree m'.map := by
  obtain ⟨g, hgf, hgω⟩ := h
  have hcomp_map : (g : m.Y → m'.Y) ∘ m.map = m'.map := funext hgf
  refine ⟨?_, ?_⟩
  · rw [← hgω, ← OneForm.pullback_comp m'.form m.map.holomorphic
      (g.mdifferentiable (by simp)), hcomp_map]
  · obtain ⟨x₀⟩ : Nonempty X := inferInstance
    rw [degree_eq_fiber_sum m.map (m.map x₀), degree_eq_fiber_sum m'.map (m'.map x₀)]
    have hfin_eq : (m.map.finite_fiber (m.map x₀)).toFinset =
        (m'.map.finite_fiber (m'.map x₀)).toFinset := by
      ext x
      simp only [Set.Finite.mem_toFinset, mem_preimage, mem_singleton_iff, ← hgf x₀, ← hgf x]
      exact ⟨fun h ↦ congrArg g h, fun h ↦ g.injective h⟩
    rw [hfin_eq]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hloc := localMultiplicity_diffeomorph_comp m.map g x
    rw [hcomp_map] at hloc
    exact hloc.symm

/-- The classifying map `\overline{\mathcal{F}^{\bullet\bullet}(X)} → H^{1,0}(X) × Div(X)`
sending `[(f, ω, y)]` to `(f^*(ω), f^*(y))`. -/
noncomputable def classifyingMap₂ :
    MarkedIsoClass₂ X → holomorphicOneForms X × WeilDivisor X :=
  Quotient.lift
    (fun m ↦ (⟨m.form.pullback m.map, pullback_mem_holomorphicOneForms m.toMarkedMap₁⟩,
      divisorPullback m.map (WeilDivisor.ofPoint m.point)))
    fun _ _ h ↦ by
      obtain ⟨h1, h2⟩ := h.pullback_eq
      exact Prod.ext (Subtype.ext h1) h2

omit [CompactSpace X] [T2Space X] in
/-- Evaluation of `classifyingMap₂` on a representative `⟦m⟧`. -/
@[simp]
theorem classifyingMap₂_mk (m : MarkedMap₂ X) :
    classifyingMap₂ ⟦m⟧ =
      (⟨m.form.pullback m.map, pullback_mem_holomorphicOneForms m.toMarkedMap₁⟩,
        divisorPullback m.map (WeilDivisor.ofPoint m.point)) :=
  rfl

/-- The image of `classifyingMap₂` lies in `{ (θ, D) | θ ≠ 0 ∧ 0 < D ≤ div(θ) }`. -/
theorem classifyingMap₂_spec [Nonempty X] (m : MarkedMap₂ X) :
    (classifyingMap₂ ⟦m⟧).1 ≠ 0 ∧
      0 < (classifyingMap₂ ⟦m⟧).2 ∧
      (classifyingMap₂ ⟦m⟧).2 ≤ (classifyingMap₂ ⟦m⟧).1.1.divisor := by
  refine ⟨?_, divisorPullback_point_pos_and_le_divisor_pullback m⟩
  intro h0
  exact pullback_ne_zero m.toMarkedMap₁ (congrArg Subtype.val h0)

/-- The classifying map `\overline{\mathcal{F}^\bullet(X)} → H^{1,0}(X) × ℕ` sending `[(f, ω)]`
to `(f^*(ω), deg(f))`. -/
noncomputable def classifyingMap₁ [Nonempty X] :
    MarkedIsoClass₁ X → holomorphicOneForms X × ℕ :=
  Quotient.lift
    (fun m ↦ (⟨m.form.pullback m.map, pullback_mem_holomorphicOneForms m⟩, degree m.map))
    fun _ _ h ↦ by
      obtain ⟨h1, h2⟩ := h.pullback_eq
      exact Prod.ext (Subtype.ext h1) h2

/-- Evaluation of `classifyingMap₁` on a representative `⟦m⟧`. -/
@[simp]
theorem classifyingMap₁_mk [Nonempty X] (m : MarkedMap₁ X) :
    classifyingMap₁ ⟦m⟧ =
      (⟨m.form.pullback m.map, pullback_mem_holomorphicOneForms m⟩, degree m.map) :=
  rfl

/-- Commutativity of the classifying diagram relating `forget₂₁`, `classifyingMap₂`,
`classifyingMap₁`, and `(θ, D) ↦ (θ, deg(D).toNat)`. -/
theorem classifyingDiagram_comm [Nonempty X] (c : MarkedIsoClass₂ X) :
    classifyingMap₁ (forget₂₁ c) =
      ((classifyingMap₂ c).1, (WeilDivisor.degree (classifyingMap₂ c).2).toNat) := by
  induction c using Quotient.ind with
  | _ m =>
    simp only [forget₂₁, Quotient.lift_mk, classifyingMap₁_mk, classifyingMap₂_mk,
      degree_divisorPullback_ofPoint, Int.toNat_natCast]

end CompactDiagram

end ClassifyingDiagram

section Equivalence

variable {X : Type u} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Two doubly marked maps `(f, ω, y)` and `(f', ω', y')` are equivalent (`≈`) when
`f^*(ω) = f'^*(ω')` and `f^*(y) = f'^*(y')`. -/
def MarkedEquiv₂ (m m' : MarkedMap₂ X) : Prop :=
  m.form.pullback m.map = m'.form.pullback m'.map ∧
    divisorPullback m.map (WeilDivisor.ofPoint m.point) =
      divisorPullback m'.map (WeilDivisor.ofPoint m'.point)

/-- Reflexivity of `MarkedEquiv₂`. -/
theorem MarkedEquiv₂.refl (m : MarkedMap₂ X) : MarkedEquiv₂ m m :=
  ⟨rfl, rfl⟩

/-- Symmetry of `MarkedEquiv₂`. -/
theorem MarkedEquiv₂.symm {m m' : MarkedMap₂ X} (h : MarkedEquiv₂ m m') :
    MarkedEquiv₂ m' m :=
  ⟨h.1.symm, h.2.symm⟩

/-- Transitivity of `MarkedEquiv₂`. -/
theorem MarkedEquiv₂.trans {m₁ m₂ m₃ : MarkedMap₂ X} (h₁₂ : MarkedEquiv₂ m₁ m₂)
    (h₂₃ : MarkedEquiv₂ m₂ m₃) : MarkedEquiv₂ m₁ m₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

/-- Isomorphism `≃` implies equivalence `≈` on doubly marked maps. -/
theorem MarkedIso₂.markedEquiv₂ [IsManifold 𝓘(ℂ) 1 X] {m m' : MarkedMap₂ X}
    (h : MarkedIso₂ m m') : MarkedEquiv₂ m m' :=
  h.pullback_eq

/-- Equivalent doubly marked maps have the same map degree `deg(f) = deg(f')`. -/
theorem MarkedEquiv₂.degree_eq [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X]
    {m m' : MarkedMap₂ X} (h : MarkedEquiv₂ m m') :
    degree m.map = degree m'.map := by
  have hdeg := congrArg WeilDivisor.degree h.2
  rw [degree_divisorPullback_ofPoint, degree_divisorPullback_ofPoint] at hdeg
  exact Int.ofNat.inj hdeg

/-- Equivalent doubly marked maps have the same vanishing order `ord_y(ω) = ord_{y'}(ω')`. -/
theorem MarkedEquiv₂.vanishingOrder_eq [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X]
    {m m' : MarkedMap₂ X} (h : MarkedEquiv₂ m m') :
    m.vanishingOrder = m'.vanishingOrder := by
  obtain ⟨x, hx⟩ := m.toSurjectiveRiemannMap.surjective m.point
  have hcoeff := congrArg (fun D : WeilDivisor X ↦ WeilDivisor.coeff D x) h.2
  rw [coeff_divisorPullback, coeff_divisorPullback, hx, WeilDivisor.coeff_ofPoint_self, mul_one]
    at hcoeff
  have hpos_m : 0 < (localMultiplicity m.map x : ℤ) :=
    Int.natCast_pos.2 (localMultiplicity_pos m.map x)
  have hx' : m'.map x = m'.point := by
    by_contra hne
    rw [WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero] at hcoeff
    omega
  rw [hx', WeilDivisor.coeff_ofPoint_self, mul_one] at hcoeff
  have hloc_eq : localMultiplicity m.map x = localMultiplicity m'.map x :=
    Int.ofNat.inj hcoeff
  have hord_pb := congrArg (fun θ : OneForm X ↦ θ.order x) h.1
  rw [OneForm.order_pullback
      ((mem_holomorphicOneForms.1 m.holomorphic (m.map x)).meromorphicAt)
      (Eventually.of_forall m.map.holomorphic) (m.map.not_eventuallyConst x),
    OneForm.order_pullback
      ((mem_holomorphicOneForms.1 m'.holomorphic (m'.map x)).meromorphicAt)
      (Eventually.of_forall m'.map.holomorphic) (m'.map.not_eventuallyConst x),
    hx, hx', m.order_point_eq, m'.order_point_eq, hloc_eq] at hord_pb
  norm_cast at hord_pb
  have hloc_pos : 0 < localMultiplicity m'.map x := localMultiplicity_pos m'.map x
  have hmul : (m.vanishingOrder + 1) * localMultiplicity m'.map x =
      (m'.vanishingOrder + 1) * localMultiplicity m'.map x := by
    zify at hord_pb ⊢
    linarith
  exact Nat.add_right_cancel (Nat.mul_right_cancel hloc_pos hmul)

section Fibres

variable [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X]

/-- The fibre in `\overline{\mathcal{F}^{\bullet\bullet}(X)}` containing `[(f, ω, y)]`, i.e.,
all isomorphism classes `[(f', ω', y')]` with `(f', ω', y') ≈ (f, ω, y)`. -/
def EquivFibre₂ (m : MarkedMap₂ X) : Type (u + 1) :=
  { c : MarkedIsoClass₂ X // classifyingMap₂ c = classifyingMap₂ ⟦m⟧ }

omit [CompactSpace X] [T2Space X] in
/-- Membership in `EquivFibre₂ m` characterized via `MarkedEquiv₂`. -/
theorem mk_mem_equivFibre₂_iff (m m' : MarkedMap₂ X) :
    classifyingMap₂ ⟦m'⟧ = classifyingMap₂ ⟦m⟧ ↔ MarkedEquiv₂ m m' := by
  simp only [classifyingMap₂_mk, Prod.mk.injEq, Subtype.mk.injEq, MarkedEquiv₂]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩

/-- The fibre in `\overline{\mathcal{F}^\bullet(X)}` containing `[(f, ω)]`, i.e., all
isomorphism classes `[(f', ω')]` with `f'^*(ω') = f^*(ω)` and `deg(f') = deg(f)`. -/
def EquivFibre₁ [Nonempty X] (m : MarkedMap₁ X) : Type (u + 1) :=
  { c : MarkedIsoClass₁ X // classifyingMap₁ c = classifyingMap₁ ⟦m⟧ }

/-- Forgetting the marked point sends `EquivFibre₂ m` into `EquivFibre₁ m.toMarkedMap₁`. -/
theorem forget₂₁_mem_equivFibre₁ [Nonempty X] (m : MarkedMap₂ X) (c : EquivFibre₂ m) :
    classifyingMap₁ (forget₂₁ c.1) = classifyingMap₁ ⟦m.toMarkedMap₁⟧ := by
  rw [classifyingDiagram_comm, c.2, ← classifyingDiagram_comm]
  rfl

end Fibres

end Equivalence

end Papers.arxiv_2201_09289

end
