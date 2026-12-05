module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jyoti, Lalit Kumar Vashisht, Uttam Kumar
   Sinha, "Matrix-Valued Gabor Frames over LCA Groups for Operators", arXiv:2209.08551,
   https://arxiv.org/abs/2209.08551. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.Group.PontryaginDuality
public import Papers.arxiv_2209_08551.MatrixL2
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

import Mathlib.MeasureTheory.Group.Integral

/-!
# LCA Lattices and Matrix-Valued Gabor Systems, Frames, and Operators

Formalization of LCA group lattices, Pontryagin annihilators, fundamental domains, translation and
modulation operators on $L^2(G, \mathbb{C}^{n\times n})$, matrix-valued Gabor systems and frames,
and the associated analysis, synthesis, and frame operators.

## Main declarations

- Section 2.0: `IsLCALattice`, `IsLCALattice.isClosed`, `IsLCALattice.countable`,
  `IsLCALattice.pontryaginAnnihilator`, `IsLatticeFundamentalDomain`.
- Section 2.2: `lcaTranslate`, `lcaModulate`, `lcaModulate_lcaTranslate_comm`,
  `entryLp_lcaTranslate`, `entryLp_lcaModulate`, `lcaTranslate_ofEntryLp`, `lcaModulate_ofEntryLp`,
  `matrixGaborAtom`, `IsMatrixBesselFamily`, `IsMatrixFrame`, `IsMatrixTightFrame`,
  `IsMatrixGaborFrame`, `matrixAnalysisCLM`, `matrixSynthesisCLM`, `matrixFrameCLM`,
  `IsMatrixFrame.frameEquiv`.

## Source correspondence

Formalizes Section 2 (LCA lattices, Pontryagin annihilators, fundamental domains) and Section 2.2
(translation, modulation, Definition 2.2 of matrix-valued Gabor frames, analysis operator $W$,
synthesis operator $V$, and invertible frame operator $S = VW$) of `arXiv:2209.08551`.
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal lp
open scoped Papers.arxiv_2209_08551.FrobeniusScope

namespace Papers.arxiv_2209_08551

/-! ### Section 2.0: LCA Lattices, Pontryagin Annihilators, and Fundamental Domains -/

section LCALattices

/-- A subgroup `Λ ≤ G` of a topological group `G` is a **lattice** if `Λ` is discrete and the
quotient `G ⧸ Λ` is compact. -/
class IsLCALattice {G : Type*} [Group G] [TopologicalSpace G] (Λ : Subgroup G) : Prop where
  discreteTopology : DiscreteTopology Λ
  compactSpace_quotient : CompactSpace (G ⧸ Λ)

theorem isLCALattice_def {G : Type*} [Group G] [TopologicalSpace G] (Λ : Subgroup G) :
    IsLCALattice Λ = (DiscreteTopology Λ ∧ CompactSpace (G ⧸ Λ)) := by
  ext
  exact ⟨fun h ↦ ⟨h.discreteTopology, h.compactSpace_quotient⟩, fun h ↦ ⟨h.1, h.2⟩⟩

@[simp, grind =]
theorem isLCALattice_iff {G : Type*} [Group G] [TopologicalSpace G] (Λ : Subgroup G) :
    IsLCALattice Λ ↔ DiscreteTopology Λ ∧ CompactSpace (G ⧸ Λ) :=
  ⟨fun h ↦ ⟨h.discreteTopology, h.compactSpace_quotient⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Every lattice in a T1 topological group is closed. -/
theorem IsLCALattice.isClosed {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T1Space G] (Λ : Subgroup G) [hΛ : IsLCALattice Λ] : IsClosed (Λ : Set G) :=
  @Subgroup.isClosed_of_discreteTopology G _ _ _ _ Λ hΛ.discreteTopology

/-- Every lattice in a second-countable topological group is countable. -/
theorem IsLCALattice.countable {G : Type*} [Group G] [TopologicalSpace G]
    [SecondCountableTopology G] (Λ : Subgroup G) [hΛ : IsLCALattice Λ] : Countable Λ := by
  have _ : DiscreteTopology Λ := hΛ.discreteTopology
  exact TopologicalSpace.separableSpace_iff_countable.mp inferInstance

/-- The Pontryagin annihilator `Λ.pontryaginAnnihilator` of a lattice `Λ ≤ G` in a locally compact
Hausdorff abelian group `G` is a lattice in `PontryaginDual G`. -/
theorem IsLCALattice.pontryaginAnnihilator {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G] (Λ : Subgroup G)
    [hΛ : IsLCALattice Λ] : IsLCALattice Λ.pontryaginAnnihilator := by
  have hclosed : IsClosed (Λ : Set G) := hΛ.isClosed
  have _ : DiscreteTopology Λ := hΛ.discreteTopology
  have _ : CompactSpace (G ⧸ Λ) := hΛ.compactSpace_quotient
  exact ⟨(PontryaginDual.quotientDualEquivAnnihilator Λ hclosed).toHomeomorph.discreteTopology,
    (PontryaginDual.subgroupDualEquivQuotientAnnihilator Λ hclosed).toHomeomorph.compactSpace⟩

/-- A Borel measurable relatively compact set `V ⊆ G` is a **fundamental domain** for a subgroup
`Λ ≤ G` if its `Λ`-translates pairwise disjointly cover `G`. -/
def IsLatticeFundamentalDomain {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (Λ : Subgroup G) (V : Set G) : Prop :=
  MeasurableSet V ∧ IsCompact (closure V) ∧
    (∀ w₁ ∈ Λ, ∀ w₂ ∈ Λ, w₁ ≠ w₂ →
      Disjoint ((fun x ↦ w₁ * x) '' V) ((fun x ↦ w₂ * x) '' V)) ∧
    (⋃ w ∈ Λ, (fun x ↦ w * x) '' V) = Set.univ

theorem isLatticeFundamentalDomain_def {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] (Λ : Subgroup G) (V : Set G) :
    IsLatticeFundamentalDomain Λ V =
      (MeasurableSet V ∧ IsCompact (closure V) ∧
        (∀ w₁ ∈ Λ, ∀ w₂ ∈ Λ, w₁ ≠ w₂ →
          Disjoint ((fun x ↦ w₁ * x) '' V) ((fun x ↦ w₂ * x) '' V)) ∧
        (⋃ w ∈ Λ, (fun x ↦ w * x) '' V) = Set.univ) := rfl

end LCALattices

/-! ### Section 2.2: LCA Translation, Modulation, Gabor Systems, and Matrix Frame Operators -/

section GaborOperators

/-- Translation operator `(T_a f)(x) = f(x * a⁻¹)` on `Lp E 2 μ`. -/
def lcaTranslate {G E : Type*} [MeasurableSpace G] [Group G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulRightInvariant] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : G) : Lp E 2 μ ≃ₗᵢ[ℂ] Lp E 2 μ :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ (measurePreserving_mul_right μ a⁻¹)
    (measurePreserving_mul_right μ a) (Eventually.of_forall fun x ↦ by simp [Function.comp_apply])

theorem coeFn_lcaTranslate {G E : Type*} [MeasurableSpace G] [Group G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulRightInvariant] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : G) (f : Lp E 2 μ) : lcaTranslate μ a f =ᵐ[μ] fun x ↦ f (x * a⁻¹) := by
  simpa only [lcaTranslate, Function.comp_def] using
    Lp.coeFn_compMeasurePreservingₗᵢEquiv (𝕜 := ℂ) (measurePreserving_mul_right μ a⁻¹)
      (measurePreserving_mul_right μ a)
      (Eventually.of_forall fun x ↦ by simp [Function.comp_apply]) f

@[simp]
theorem lcaTranslate_one {G E : Type*} [MeasurableSpace G] [Group G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulRightInvariant] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Lp E 2 μ) : lcaTranslate μ (1 : G) f = f := by
  ext1; filter_upwards [coeFn_lcaTranslate μ 1 f] with x hx
  rw [hx, inv_one, mul_one]

@[simp]
theorem lcaTranslate_symm {G E : Type*} [MeasurableSpace G] [Group G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulRightInvariant] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : G) (f : Lp E 2 μ) : (lcaTranslate μ a).symm f = lcaTranslate μ a⁻¹ f := by
  ext1
  have h1 := Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm (𝕜 := ℂ) (E := E) (p := 2)
    (measurePreserving_mul_right μ a⁻¹) (measurePreserving_mul_right μ a)
    (Eventually.of_forall fun x ↦ by simp [Function.comp_apply]) f
  filter_upwards [h1, coeFn_lcaTranslate μ a⁻¹ f] with x hx1 hx2
  have hx1' : ((lcaTranslate μ a).symm f) x = (f ∘ fun x ↦ x * a) x := hx1
  rw [hx1', Function.comp_apply, hx2, inv_inv]

theorem lcaTranslate_mul {G E : Type*} [MeasurableSpace G] [CommGroup G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulRightInvariant] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a b : G) (f : Lp E 2 μ) :
    lcaTranslate μ (a * b) f = lcaTranslate μ a (lcaTranslate μ b f) := by
  ext1
  filter_upwards [coeFn_lcaTranslate μ (a * b) f, coeFn_lcaTranslate μ a (lcaTranslate μ b f),
    (measurePreserving_mul_right μ a⁻¹).quasiMeasurePreserving.ae_eq_comp
      (coeFn_lcaTranslate μ b f)] with x h1 h2 h3
  rw [h1, h2]
  change f (x * (a * b)⁻¹) = (lcaTranslate μ b f) (x * a⁻¹)
  have h3x : (lcaTranslate μ b f) (x * a⁻¹) = f ((x * a⁻¹) * b⁻¹) := h3
  rw [h3x, mul_inv_rev, mul_comm b⁻¹ a⁻¹, mul_assoc]

/-- The `L^∞` character multiplier `x ↦ (η x : ℂ)` on `G`. -/
def charLinfty {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G]
    [Monoid G] (μ : Measure G) (η : PontryaginDual G) : Lp ℂ ∞ μ :=
  MemLp.toLp (fun x ↦ (η x : ℂ))
    (memLp_top_of_bound ((continuous_subtype_val.comp (map_continuous η)).aestronglyMeasurable) 1
      (Eventually.of_forall fun x ↦ by rw [Circle.norm_coe]))

theorem coeFn_charLinfty {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G]
    [Monoid G] (μ : Measure G) (η : PontryaginDual G) :
    charLinfty μ η =ᵐ[μ] fun x ↦ (η x : ℂ) :=
  MemLp.coeFn_toLp _

/-- Modulation operator `(E_η f)(x) = η(x) • f(x)` on `Lp E 2 μ`. -/
def lcaModulate {G E : Type*} [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G]
    [Monoid G] (μ : Measure G) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (η : PontryaginDual G) : Lp E 2 μ ≃ₗᵢ[ℂ] Lp E 2 μ := by
  have heq : ∀ (φ ψ : PontryaginDual G) (f : Lp E 2 μ), φ * ψ = 1 →
      Lp.multiplicationOperator (charLinfty μ φ)
        (Lp.multiplicationOperator (charLinfty μ ψ) f) = f := fun φ ψ f hmul ↦ by
    ext1
    filter_upwards [Lp.multiplicationOperator_ae (charLinfty μ φ)
      (Lp.multiplicationOperator (charLinfty μ ψ) f),
      Lp.multiplicationOperator_ae (charLinfty μ ψ) f,
      coeFn_charLinfty μ φ, coeFn_charLinfty μ ψ] with x h1 h2 h3 h4
    rw [h1, h2, h3, h4, smul_smul]
    have hmul' : ((φ x : ℂ) * (ψ x : ℂ)) = ((1 : Circle) : ℂ) := by
      rw [← Circle.coe_mul, show φ x * ψ x = (φ * ψ) x from rfl, hmul]; rfl
    rw [hmul', Circle.coe_one, one_smul]
  have hnorm : ∀ (φ : PontryaginDual G) (f : Lp E 2 μ),
      ‖Lp.multiplicationOperator (charLinfty μ φ) f‖ = ‖f‖ := fun φ f ↦
    Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
      (by filter_upwards [coeFn_charLinfty μ φ] with x hx; rw [hx, Circle.norm_coe]) f
  exact LinearIsometryEquiv.ofLinearIsometry
    { toLinearMap := (Lp.multiplicationOperator (charLinfty μ η)).toLinearMap
      norm_map' := hnorm η }
    (Lp.multiplicationOperator (charLinfty μ η⁻¹)).toLinearMap
    (LinearMap.ext fun f ↦ heq η η⁻¹ f (mul_inv_cancel η))
    (LinearMap.ext fun f ↦ heq η⁻¹ η f (inv_mul_cancel η))

theorem coeFn_lcaModulate {G E : Type*} [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G]
    [Monoid G] (μ : Measure G) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (η : PontryaginDual G) (f : Lp E 2 μ) :
    lcaModulate μ η f =ᵐ[μ] fun x ↦ (η x : ℂ) • f x := by
  change Lp.multiplicationOperator (charLinfty μ η) f =ᵐ[μ] fun x ↦ (η x : ℂ) • f x
  filter_upwards [Lp.multiplicationOperator_ae (charLinfty μ η) f,
    coeFn_charLinfty μ η] with x h1 h2
  rw [h1, h2]

@[simp]
theorem lcaModulate_one {G E : Type*} [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G]
    [Monoid G] (μ : Measure G) [NormedAddCommGroup E] [NormedSpace ℂ E] (f : Lp E 2 μ) :
    lcaModulate μ (1 : PontryaginDual G) f = f := by
  ext1; filter_upwards [coeFn_lcaModulate μ 1 f] with x hx; simp [hx]

@[simp]
theorem lcaModulate_symm {G E : Type*} [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G]
    [Monoid G] (μ : Measure G) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (η : PontryaginDual G) (f : Lp E 2 μ) : (lcaModulate μ η).symm f = lcaModulate μ η⁻¹ f := rfl

theorem lcaModulate_mul {G E : Type*} [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G]
    [Monoid G] (μ : Measure G) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (η₁ η₂ : PontryaginDual G) (f : Lp E 2 μ) :
    lcaModulate μ (η₁ * η₂) f = lcaModulate μ η₁ (lcaModulate μ η₂ f) := by
  ext1
  filter_upwards [coeFn_lcaModulate μ (η₁ * η₂) f,
    coeFn_lcaModulate μ η₁ (lcaModulate μ η₂ f), coeFn_lcaModulate μ η₂ f] with x h1 h2 h3
  rw [h1, h2, h3, smul_smul, show ((η₁ * η₂) x : ℂ) = ((η₁ x * η₂ x : Circle) : ℂ) from rfl,
    Circle.coe_mul]

/-- Commutation relation `E_η T_a f = η(a) • T_a E_η f` on an LCA group. -/
theorem lcaModulate_lcaTranslate_comm {G E : Type*} [MeasurableSpace G] [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (η : PontryaginDual G) (a : G) (f : Lp E 2 μ) :
    lcaModulate μ η (lcaTranslate μ a f) = (η a : ℂ) • lcaTranslate μ a (lcaModulate μ η f) := by
  ext1
  filter_upwards [coeFn_lcaModulate μ η (lcaTranslate μ a f), coeFn_lcaTranslate μ a f,
    Lp.coeFn_smul (η a : ℂ) (lcaTranslate μ a (lcaModulate μ η f)),
    coeFn_lcaTranslate μ a (lcaModulate μ η f),
    (measurePreserving_mul_right μ a⁻¹).quasiMeasurePreserving.ae_eq_comp
      (coeFn_lcaModulate μ η f)] with x hxL hxT hxR1 hxR2 hxR3
  rw [hxL, hxT, hxR1, Pi.smul_apply, hxR2]
  have hxR3' : (lcaModulate μ η f) (x * a⁻¹) = (η (x * a⁻¹) : ℂ) • f (x * a⁻¹) := hxR3
  rw [hxR3', smul_smul]
  have hmul : (η a : ℂ) * (η (x * a⁻¹) : ℂ) = (η x : ℂ) := by
    rw [← Circle.coe_mul, ← _root_.map_mul]
    congr 1; exact Circle.ext (by
      rw [show a * (x * a⁻¹) = x from by rw [mul_comm a, inv_mul_cancel_right]])
  rw [hmul]

/-- `lcaTranslate` commutes with `entryLp`. -/
theorem entryLp_lcaTranslate {G : Type*} [MeasurableSpace G] [Group G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulRightInvariant] {n : ℕ} (a : G)
    (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (i j : Fin n) :
    entryLp (lcaTranslate μ a f) i j = lcaTranslate μ a (entryLp f i j) := by
  ext1
  filter_upwards [coeFn_entryLp (lcaTranslate μ a f) i j, coeFn_lcaTranslate μ a f,
    coeFn_lcaTranslate μ a (entryLp f i j),
    (measurePreserving_mul_right μ a⁻¹).quasiMeasurePreserving.ae_eq_comp
      (coeFn_entryLp f i j)] with x h1 h2 h3 h4
  have h4' : (entryLp f i j) (x * a⁻¹) = f (x * a⁻¹) i j := h4
  rw [h1, h2, h3, h4']

/-- `lcaModulate` commutes with `entryLp`. -/
theorem entryLp_lcaModulate {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G]
    [Monoid G] (μ : Measure G) {n : ℕ} (η : PontryaginDual G)
    (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (i j : Fin n) :
    entryLp (lcaModulate μ η f) i j = lcaModulate μ η (entryLp f i j) := by
  ext1
  filter_upwards [coeFn_entryLp (lcaModulate μ η f) i j, coeFn_lcaModulate μ η f,
    coeFn_lcaModulate μ η (entryLp f i j), coeFn_entryLp f i j] with x h1 h2 h3 h4
  rw [h1, h2, h3, h4]; rfl

/-- `lcaTranslate` commutes with `ofEntryLp`. -/
theorem lcaTranslate_ofEntryLp {G : Type*} [MeasurableSpace G] [Group G] [MeasurableMul G]
    (μ : Measure G) [μ.IsMulRightInvariant] {n : ℕ} (a : G)
    (F : Matrix (Fin n) (Fin n) (Lp ℂ 2 μ)) :
    lcaTranslate μ a (ofEntryLp F) = ofEntryLp (Matrix.of fun i j ↦ lcaTranslate μ a (F i j)) := by
  rw [← ofEntryLp_entryLp (lcaTranslate μ a (ofEntryLp F))]
  congr 1; ext i j
  rw [Matrix.of_apply, entryLp_lcaTranslate, entryLp_ofEntryLp, Matrix.of_apply]

/-- `lcaModulate` commutes with `ofEntryLp`. -/
theorem lcaModulate_ofEntryLp {G : Type*} [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G]
    [Monoid G] (μ : Measure G) {n : ℕ} (η : PontryaginDual G)
    (F : Matrix (Fin n) (Fin n) (Lp ℂ 2 μ)) :
    lcaModulate μ η (ofEntryLp F) = ofEntryLp (Matrix.of fun i j ↦ lcaModulate μ η (F i j)) := by
  rw [← ofEntryLp_entryLp (lcaModulate μ η (ofEntryLp F))]
  congr 1; ext i j
  rw [Matrix.of_apply, entryLp_lcaModulate, entryLp_ofEntryLp, Matrix.of_apply]

/-- Matrix-valued Gabor atom `E_{C m} T_{B k} Φ_l` indexed by `(l, k, m) : ι₀ × Λ × Λ'`. -/
def matrixGaborAtom {G : Type*} [MeasurableSpace G] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G) [μ.IsMulRightInvariant] {n : ℕ}
    {ι₀ : Type*} (Λ : Subgroup G) (Λ' : Subgroup (PontryaginDual G))
    (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (p : ι₀ × Λ × Λ') :
    Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ :=
  lcaModulate μ (C p.2.2.1) (lcaTranslate μ (B p.2.1.1) (Φ p.1))

theorem matrixGaborAtom_def {G : Type*} [MeasurableSpace G] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G) [μ.IsMulRightInvariant] {n : ℕ}
    {ι₀ : Type*} (Λ : Subgroup G) (Λ' : Subgroup (PontryaginDual G))
    (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (p : ι₀ × Λ × Λ') :
    matrixGaborAtom μ Λ Λ' B C Φ p =
      lcaModulate μ (C p.2.2.1) (lcaTranslate μ (B p.2.1.1) (Φ p.1)) := rfl

@[simp, grind =]
theorem matrixGaborAtom_apply {G : Type*} [MeasurableSpace G] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G) [μ.IsMulRightInvariant] {n : ℕ}
    {ι₀ : Type*} (Λ : Subgroup G) (Λ' : Subgroup (PontryaginDual G))
    (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (l : ι₀) (k : Λ) (m : Λ') :
    matrixGaborAtom μ Λ Λ' B C Φ (l, k, m) =
      lcaModulate μ (C m.1) (lcaTranslate μ (B k.1) (Φ l)) := rfl

/-- A family `Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ` is a matrix-valued `b₀`-Bessel family
if `0 ≤ b₀` and `∑' p, ‖⟨Ψ p, f⟩‖_F^2 ≤ b₀ * ‖f‖^2` for all `f`. -/
def IsMatrixBesselFamily {G : Type*} [MeasurableSpace G] (μ : Measure G) {n : ℕ} {ι : Type*}
    (Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (b₀ : ℝ) : Prop :=
  0 ≤ b₀ ∧ ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ,
    Summable (fun p ↦ ‖matrixInner (Ψ p) f‖ ^ 2) ∧
      (∑' p, ‖matrixInner (Ψ p) f‖ ^ 2) ≤ b₀ * ‖f‖ ^ 2

theorem isMatrixBesselFamily_def {G : Type*} [MeasurableSpace G] (μ : Measure G) {n : ℕ}
    {ι : Type*} (Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (b₀ : ℝ) :
    IsMatrixBesselFamily μ Ψ b₀ =
      (0 ≤ b₀ ∧ ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ,
        Summable (fun p ↦ ‖matrixInner (Ψ p) f‖ ^ 2) ∧
          (∑' p, ‖matrixInner (Ψ p) f‖ ^ 2) ≤ b₀ * ‖f‖ ^ 2) := rfl

@[simp, grind =]
theorem isMatrixBesselFamily_iff {G : Type*} [MeasurableSpace G] (μ : Measure G) {n : ℕ}
    {ι : Type*} (Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (b₀ : ℝ) :
    IsMatrixBesselFamily μ Ψ b₀ ↔
      0 ≤ b₀ ∧ ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ,
        Summable (fun p ↦ ‖matrixInner (Ψ p) f‖ ^ 2) ∧
          (∑' p, ‖matrixInner (Ψ p) f‖ ^ 2) ≤ b₀ * ‖f‖ ^ 2 := Iff.rfl

/-- A family `Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ` is a matrix-valued `(a₀, b₀)`-frame
if `0 < a₀ ≤ b₀` and `a₀ * ‖f‖^2 ≤ ∑' p, ‖⟨Ψ p, f⟩‖_F^2 ≤ b₀ * ‖f‖^2` for all `f`. -/
def IsMatrixFrame {G : Type*} [MeasurableSpace G] (μ : Measure G) {n : ℕ} {ι : Type*}
    (Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (a₀ b₀ : ℝ) : Prop :=
  0 < a₀ ∧ a₀ ≤ b₀ ∧ ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ,
    Summable (fun p ↦ ‖matrixInner (Ψ p) f‖ ^ 2) ∧
      a₀ * ‖f‖ ^ 2 ≤ (∑' p, ‖matrixInner (Ψ p) f‖ ^ 2) ∧
      (∑' p, ‖matrixInner (Ψ p) f‖ ^ 2) ≤ b₀ * ‖f‖ ^ 2

theorem isMatrixFrame_def {G : Type*} [MeasurableSpace G] (μ : Measure G) {n : ℕ} {ι : Type*}
    (Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (a₀ b₀ : ℝ) :
    IsMatrixFrame μ Ψ a₀ b₀ =
      (0 < a₀ ∧ a₀ ≤ b₀ ∧ ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ,
        Summable (fun p ↦ ‖matrixInner (Ψ p) f‖ ^ 2) ∧
          a₀ * ‖f‖ ^ 2 ≤ (∑' p, ‖matrixInner (Ψ p) f‖ ^ 2) ∧
          (∑' p, ‖matrixInner (Ψ p) f‖ ^ 2) ≤ b₀ * ‖f‖ ^ 2) := rfl

@[simp, grind =]
theorem isMatrixFrame_iff {G : Type*} [MeasurableSpace G] (μ : Measure G) {n : ℕ} {ι : Type*}
    (Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (a₀ b₀ : ℝ) :
    IsMatrixFrame μ Ψ a₀ b₀ ↔
      0 < a₀ ∧ a₀ ≤ b₀ ∧ ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ,
        Summable (fun p ↦ ‖matrixInner (Ψ p) f‖ ^ 2) ∧
          a₀ * ‖f‖ ^ 2 ≤ (∑' p, ‖matrixInner (Ψ p) f‖ ^ 2) ∧
          (∑' p, ‖matrixInner (Ψ p) f‖ ^ 2) ≤ b₀ * ‖f‖ ^ 2 := Iff.rfl

theorem IsMatrixFrame.isBesselFamily {G : Type*} [MeasurableSpace G] {μ : Measure G} {n : ℕ}
    {ι : Type*} {Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ} {a₀ b₀ : ℝ}
    (h : IsMatrixFrame μ Ψ a₀ b₀) : IsMatrixBesselFamily μ Ψ b₀ :=
  ⟨(h.1.trans_le h.2.1).le, fun f ↦ ⟨(h.2.2 f).1, (h.2.2 f).2.2⟩⟩

/-- A matrix-valued `a₀`-tight frame is a matrix-valued `(a₀, a₀)`-frame. -/
def IsMatrixTightFrame {G : Type*} [MeasurableSpace G] (μ : Measure G) {n : ℕ} {ι : Type*}
    (Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (a₀ : ℝ) : Prop :=
  IsMatrixFrame μ Ψ a₀ a₀

theorem isMatrixTightFrame_def {G : Type*} [MeasurableSpace G] (μ : Measure G) {n : ℕ}
    {ι : Type*} (Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (a₀ : ℝ) :
    IsMatrixTightFrame μ Ψ a₀ = IsMatrixFrame μ Ψ a₀ a₀ := rfl

@[simp, grind =]
theorem isMatrixTightFrame_iff {G : Type*} [MeasurableSpace G] (μ : Measure G) {n : ℕ}
    {ι : Type*} (Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (a₀ : ℝ) :
    IsMatrixTightFrame μ Ψ a₀ ↔ IsMatrixFrame μ Ψ a₀ a₀ := Iff.rfl

/-- A matrix-valued Gabor system `matrixGaborAtom μ Λ Λ' B C Φ` is a matrix-valued Gabor frame
with bounds `a₀, b₀` if it is a matrix-valued `(a₀, b₀)`-frame for
`Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ`. -/
def IsMatrixGaborFrame {G : Type*} [MeasurableSpace G] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G) [μ.IsMulRightInvariant] {n : ℕ}
    {ι₀ : Type*} (Λ : Subgroup G) (Λ' : Subgroup (PontryaginDual G))
    (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (a₀ b₀ : ℝ) : Prop :=
  IsMatrixFrame μ (matrixGaborAtom μ Λ Λ' B C Φ) a₀ b₀

theorem isMatrixGaborFrame_def {G : Type*} [MeasurableSpace G] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G) [μ.IsMulRightInvariant] {n : ℕ}
    {ι₀ : Type*} (Λ : Subgroup G) (Λ' : Subgroup (PontryaginDual G))
    (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (a₀ b₀ : ℝ) :
    IsMatrixGaborFrame μ Λ Λ' B C Φ a₀ b₀ =
      IsMatrixFrame μ (matrixGaborAtom μ Λ Λ' B C Φ) a₀ b₀ := rfl

@[simp, grind =]
theorem isMatrixGaborFrame_iff {G : Type*} [MeasurableSpace G] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G) [μ.IsMulRightInvariant] {n : ℕ}
    {ι₀ : Type*} (Λ : Subgroup G) (Λ' : Subgroup (PontryaginDual G))
    (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (a₀ b₀ : ℝ) :
    IsMatrixGaborFrame μ Λ Λ' B C Φ a₀ b₀ ↔
      IsMatrixFrame μ (matrixGaborAtom μ Λ Λ' B C Φ) a₀ b₀ := Iff.rfl

/-- A family `Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ` is a matrix-valued `(Θ, Θ^*)`-frame
with bounds `α₀, β₀ > 0` if `α₀ * ‖Θ^* f‖^2 ≤ ∑' p, ‖⟨Ψ p, f⟩‖_F^2 ≤ β₀ * ‖Θ f‖^2` for all `f`. -/
def IsMatrixThetaFrame {G : Type*} [MeasurableSpace G] (μ : Measure G) {n : ℕ} {ι : Type*}
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (α₀ β₀ : ℝ) : Prop :=
  0 < α₀ ∧ 0 < β₀ ∧ ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ,
    Summable (fun p ↦ ‖matrixInner (Ψ p) f‖ ^ 2) ∧
      α₀ * ‖Θ.adjoint f‖ ^ 2 ≤ (∑' p, ‖matrixInner (Ψ p) f‖ ^ 2) ∧
      (∑' p, ‖matrixInner (Ψ p) f‖ ^ 2) ≤ β₀ * ‖Θ f‖ ^ 2

theorem isMatrixThetaFrame_def {G : Type*} [MeasurableSpace G] (μ : Measure G) {n : ℕ} {ι : Type*}
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (α₀ β₀ : ℝ) :
    IsMatrixThetaFrame μ Θ Ψ α₀ β₀ =
      (0 < α₀ ∧ 0 < β₀ ∧ ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ,
        Summable (fun p ↦ ‖matrixInner (Ψ p) f‖ ^ 2) ∧
          α₀ * ‖Θ.adjoint f‖ ^ 2 ≤ (∑' p, ‖matrixInner (Ψ p) f‖ ^ 2) ∧
          (∑' p, ‖matrixInner (Ψ p) f‖ ^ 2) ≤ β₀ * ‖Θ f‖ ^ 2) := rfl

@[simp, grind =]
theorem isMatrixThetaFrame_iff {G : Type*} [MeasurableSpace G] (μ : Measure G) {n : ℕ} {ι : Type*}
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (α₀ β₀ : ℝ) :
    IsMatrixThetaFrame μ Θ Ψ α₀ β₀ ↔
      0 < α₀ ∧ 0 < β₀ ∧ ∀ f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ,
        Summable (fun p ↦ ‖matrixInner (Ψ p) f‖ ^ 2) ∧
          α₀ * ‖Θ.adjoint f‖ ^ 2 ≤ (∑' p, ‖matrixInner (Ψ p) f‖ ^ 2) ∧
          (∑' p, ‖matrixInner (Ψ p) f‖ ^ 2) ≤ β₀ * ‖Θ f‖ ^ 2 := Iff.rfl

/-- Definition 3.1: a matrix-valued Gabor system
`matrixGaborAtom μ Λ Λ' B C Φ` is a matrix-valued `(Θ, Θ^*)`-Gabor frame with bounds `α₀, β₀ > 0`
if `α₀ * ‖Θ^* f‖^2 ≤ ∑' p, ‖⟨E_{C m} T_{B k} Φ_l, f⟩‖_F^2 ≤ β₀ * ‖Θ f‖^2` for all `f`. -/
def IsMatrixThetaGaborFrame {G : Type*} [MeasurableSpace G] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G) [μ.IsMulRightInvariant] {n : ℕ}
    {ι₀ : Type*} (Λ : Subgroup G) (Λ' : Subgroup (PontryaginDual G))
    (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (α₀ β₀ : ℝ) : Prop :=
  IsMatrixThetaFrame μ Θ (matrixGaborAtom μ Λ Λ' B C Φ) α₀ β₀

theorem isMatrixThetaGaborFrame_def {G : Type*} [MeasurableSpace G] [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {n : ℕ} {ι₀ : Type*}
    (Λ : Subgroup G) (Λ' : Subgroup (PontryaginDual G))
    (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (α₀ β₀ : ℝ) :
    IsMatrixThetaGaborFrame μ Λ Λ' B C Θ Φ α₀ β₀ =
      IsMatrixThetaFrame μ Θ (matrixGaborAtom μ Λ Λ' B C Φ) α₀ β₀ := rfl

@[simp, grind =]
theorem isMatrixThetaGaborFrame_iff {G : Type*} [MeasurableSpace G] [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {n : ℕ} {ι₀ : Type*}
    (Λ : Subgroup G) (Λ' : Subgroup (PontryaginDual G))
    (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (α₀ β₀ : ℝ) :
    IsMatrixThetaGaborFrame μ Λ Λ' B C Θ Φ α₀ β₀ ↔
      IsMatrixThetaFrame μ Θ (matrixGaborAtom μ Λ Λ' B C Φ) α₀ β₀ := Iff.rfl

/-- An `α₀`-`(Θ, Θ^*)`-tight matrix-valued Gabor frame (`α₀ = β₀`). -/
def IsMatrixThetaTightGaborFrame {G : Type*} [MeasurableSpace G] [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {n : ℕ} {ι₀ : Type*}
    (Λ : Subgroup G) (Λ' : Subgroup (PontryaginDual G))
    (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (α₀ : ℝ) : Prop :=
  IsMatrixThetaGaborFrame μ Λ Λ' B C Θ Φ α₀ α₀

theorem isMatrixThetaTightGaborFrame_def {G : Type*} [MeasurableSpace G] [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {n : ℕ} {ι₀ : Type*}
    (Λ : Subgroup G) (Λ' : Subgroup (PontryaginDual G))
    (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (α₀ : ℝ) :
    IsMatrixThetaTightGaborFrame μ Λ Λ' B C Θ Φ α₀ =
      IsMatrixThetaGaborFrame μ Λ Λ' B C Θ Φ α₀ α₀ := rfl

@[simp, grind =]
theorem isMatrixThetaTightGaborFrame_iff {G : Type*} [MeasurableSpace G] [CommGroup G]
    [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] (μ : Measure G)
    [μ.IsMulRightInvariant] {n : ℕ} {ι₀ : Type*}
    (Λ : Subgroup G) (Λ' : Subgroup (PontryaginDual G))
    (B : G ≃ₜ* G) (C : PontryaginDual G ≃ₜ* PontryaginDual G)
    (Θ : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ)
    (Φ : ι₀ → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (α₀ : ℝ) :
    IsMatrixThetaTightGaborFrame μ Λ Λ' B C Θ Φ α₀ ↔
      IsMatrixThetaGaborFrame μ Λ Λ' B C Θ Φ α₀ α₀ := Iff.rfl

section MatrixFrameOperators

variable {G : Type*} [MeasurableSpace G] {μ : Measure G} {n : ℕ} {ι : Type*}
  {Ψ : ι → Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ} {b₀ : ℝ}

theorem memℓp_of_isMatrixBesselFamily (hΨ : IsMatrixBesselFamily μ Ψ b₀)
    (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) : Memℓp (fun p ↦ matrixInner f (Ψ p)) 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  refine memℓp_gen ?_
  rw [h2]
  simpa only [Real.rpow_two, frobenius_norm_matrixInner_comm] using (hΨ.2 f).1

/-- Matrix-valued analysis operator `W : f ↦ {⟨f, Ψ_p⟩}_p` from `L²(G, ℂ^{n×n})` to
`ℓ²(ι, M_n(ℂ))`. -/
def matrixAnalysisCLM (hΨ : IsMatrixBesselFamily μ Ψ b₀) :
    Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] lp (fun _ : ι ↦ Matrix (Fin n) (Fin n) ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun p ↦ matrixInner f (Ψ p), memℓp_of_isMatrixBesselFamily hΨ f⟩
      map_add' := fun f₁ f₂ ↦ by ext1; funext p; exact matrixInner_add_left f₁ f₂ (Ψ p)
      map_smul' := fun c f ↦ by ext1; funext p; exact matrixInner_smul_left c f (Ψ p) }
    (√b₀) fun f ↦ by
      refine lp.norm_le_of_tsum_le (by norm_num) (by positivity) ?_
      have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
      rw [h2]; simp_rw [Real.rpow_two]
      change (∑' p, ‖matrixInner f (Ψ p)‖ ^ 2) ≤ (√b₀ * ‖f‖) ^ 2
      have hcomm : (fun p ↦ ‖matrixInner f (Ψ p)‖ ^ 2) =
          fun p ↦ ‖matrixInner (Ψ p) f‖ ^ 2 :=
        funext fun p ↦ by rw [frobenius_norm_matrixInner_comm]
      rw [hcomm]
      exact (hΨ.2 f).2.trans_eq (by rw [mul_pow, Real.sq_sqrt hΨ.1])

@[simp, grind =]
theorem matrixAnalysisCLM_apply (hΨ : IsMatrixBesselFamily μ Ψ b₀)
    (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) (p : ι) :
    (matrixAnalysisCLM hΨ f : ι → Matrix (Fin n) (Fin n) ℂ) p = matrixInner f (Ψ p) := rfl

theorem norm_matrixAnalysisCLM_apply_sq (hΨ : IsMatrixBesselFamily μ Ψ b₀)
    (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    ‖matrixAnalysisCLM hΨ f‖ ^ 2 = ∑' p, ‖matrixInner (Ψ p) f‖ ^ 2 := by
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have h := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (matrixAnalysisCLM hΨ f)
  rw [h2] at h
  simp only [Real.rpow_two] at h
  rw [h]
  refine tsum_congr fun p ↦ ?_
  rw [matrixAnalysisCLM_apply, frobenius_norm_matrixInner_comm]

theorem norm_matrixAnalysisCLM_le (hΨ : IsMatrixBesselFamily μ Ψ b₀) :
    ‖matrixAnalysisCLM hΨ‖ ≤ √b₀ :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg b₀) _

/-- Matrix-valued synthesis operator `V := W^* : ℓ²(ι, M_n(ℂ)) →L[ℂ] L²(G, ℂ^{n×n})`. -/
def matrixSynthesisCLM (hΨ : IsMatrixBesselFamily μ Ψ b₀) :
    lp (fun _ : ι ↦ Matrix (Fin n) (Fin n) ℂ) 2 →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ :=
  (matrixAnalysisCLM hΨ).adjoint

theorem matrixSynthesisCLM_def (hΨ : IsMatrixBesselFamily μ Ψ b₀) :
    matrixSynthesisCLM hΨ = (matrixAnalysisCLM hΨ).adjoint := rfl

@[simp]
theorem adjoint_matrixSynthesisCLM (hΨ : IsMatrixBesselFamily μ Ψ b₀) :
    (matrixSynthesisCLM hΨ).adjoint = matrixAnalysisCLM hΨ :=
  (matrixAnalysisCLM hΨ).adjoint_adjoint

theorem norm_matrixSynthesisCLM_le (hΨ : IsMatrixBesselFamily μ Ψ b₀) :
    ‖matrixSynthesisCLM hΨ‖ ≤ √b₀ := by
  rw [matrixSynthesisCLM_def, LinearIsometryEquiv.norm_map]; exact norm_matrixAnalysisCLM_le hΨ

@[simp, grind =]
theorem matrixSynthesisCLM_single [DecidableEq ι] (hΨ : IsMatrixBesselFamily μ Ψ b₀)
    (p : ι) (M : Matrix (Fin n) (Fin n) ℂ) :
    matrixSynthesisCLM hΨ (lp.single 2 p M) = leftMulCLM μ M (Ψ p) := by
  refine ext_inner_right ℂ fun f ↦ ?_
  rw [matrixSynthesisCLM_def, ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left,
    matrixAnalysisCLM_apply, frobenius_inner_eq_trace_conjTranspose_mul_eq,
    inner_eq_trace_matrixInner]
  calc (Mᴴ * matrixInner f (Ψ p)).trace
      = (matrixInner f (Ψ p) * Mᴴ).trace := Matrix.trace_mul_comm _ _
    _ = ((M * matrixInner (Ψ p) f)ᴴ).trace := by
        rw [Matrix.conjTranspose_mul, matrixInner_conjTranspose]
    _ = (matrixInner (leftMulCLM μ M (Ψ p)) f)ᴴ.trace := by rw [matrixInner_leftMulCLM_left]
    _ = (matrixInner f (leftMulCLM μ M (Ψ p))).trace := by rw [matrixInner_conjTranspose]

theorem hasSum_matrixSynthesisCLM (hΨ : IsMatrixBesselFamily μ Ψ b₀)
    (M : lp (fun _ : ι ↦ Matrix (Fin n) (Fin n) ℂ) 2) :
    HasSum (fun p ↦ leftMulCLM μ (M p) (Ψ p)) (matrixSynthesisCLM hΨ M) := by
  classical
  simpa using (matrixSynthesisCLM hΨ).hasSum
    (lp.hasSum_single (E := fun _ : ι ↦ Matrix (Fin n) (Fin n) ℂ) (p := 2) (by norm_num) M)

/-- Matrix-valued frame operator `S := V ∘ W : L²(G, ℂ^{n×n}) →L[ℂ] L²(G, ℂ^{n×n})`. -/
def matrixFrameCLM (hΨ : IsMatrixBesselFamily μ Ψ b₀) :
    Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ :=
  (matrixSynthesisCLM hΨ).comp (matrixAnalysisCLM hΨ)

theorem matrixFrameCLM_def (hΨ : IsMatrixBesselFamily μ Ψ b₀) :
    matrixFrameCLM hΨ = (matrixSynthesisCLM hΨ).comp (matrixAnalysisCLM hΨ) := rfl

theorem hasSum_matrixFrameCLM (hΨ : IsMatrixBesselFamily μ Ψ b₀)
    (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    HasSum (fun p ↦ leftMulCLM μ (matrixInner f (Ψ p)) (Ψ p)) (matrixFrameCLM hΨ f) := by
  simpa only [matrixFrameCLM_def, ContinuousLinearMap.comp_apply, matrixAnalysisCLM_apply] using
    hasSum_matrixSynthesisCLM hΨ (matrixAnalysisCLM hΨ f)

theorem inner_matrixFrameCLM_self (hΨ : IsMatrixBesselFamily μ Ψ b₀)
    (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    ⟪matrixFrameCLM hΨ f, f⟫_ℂ = ((∑' p, ‖matrixInner (Ψ p) f‖ ^ 2 : ℝ) : ℂ) := by
  rw [matrixFrameCLM_def, ContinuousLinearMap.comp_apply, matrixSynthesisCLM_def,
    ContinuousLinearMap.adjoint_inner_left, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    norm_matrixAnalysisCLM_apply_sq]
  rfl

theorem re_inner_matrixFrameCLM_self (hΨ : IsMatrixBesselFamily μ Ψ b₀)
    (f : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) :
    RCLike.re ⟪matrixFrameCLM hΨ f, f⟫_ℂ = ∑' p, ‖matrixInner (Ψ p) f‖ ^ 2 := by
  rw [inner_matrixFrameCLM_self, RCLike.re_eq_complex_re, Complex.ofReal_re]

theorem isSelfAdjoint_matrixFrameCLM (hΨ : IsMatrixBesselFamily μ Ψ b₀) :
    IsSelfAdjoint (matrixFrameCLM hΨ) :=
  (ContinuousLinearMap.isPositive_adjoint_comp_self (matrixAnalysisCLM hΨ)).isSelfAdjoint

theorem isPositive_matrixFrameCLM (hΨ : IsMatrixBesselFamily μ Ψ b₀) :
    ContinuousLinearMap.IsPositive (matrixFrameCLM hΨ) :=
  ContinuousLinearMap.isPositive_adjoint_comp_self (matrixAnalysisCLM hΨ)

theorem norm_matrixFrameCLM_le (hΨ : IsMatrixBesselFamily μ Ψ b₀) :
    ‖matrixFrameCLM hΨ‖ ≤ b₀ := by
  rw [matrixFrameCLM_def, matrixSynthesisCLM_def, ContinuousLinearMap.norm_adjoint_comp_self]
  exact (mul_le_mul (norm_matrixAnalysisCLM_le hΨ) (norm_matrixAnalysisCLM_le hΨ)
    (norm_nonneg _) (Real.sqrt_nonneg b₀)).trans_eq (Real.mul_self_sqrt hΨ.1)

/-- For a matrix-valued `(a₀, b₀)`-frame, the frame operator `matrixFrameCLM` is a continuous
linear equivalence `L²(G, ℂ^{n×n}) ≃L[ℂ] L²(G, ℂ^{n×n})`. -/
def IsMatrixFrame.frameEquiv {a₀ : ℝ} (hf : IsMatrixFrame μ Ψ a₀ b₀) :
    Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ ≃L[ℂ] Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ := by
  have hu : IsUnit (matrixFrameCLM hf.isBesselFamily) :=
    ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map (matrixFrameCLM hf.isBesselFamily)
      (c := ⟨a₀, hf.1.le⟩) (by exact_mod_cast hf.1) fun f ↦ by
      calc ‖f‖ ^ 2 * (⟨a₀, hf.1.le⟩ : ℝ≥0) = a₀ * ‖f‖ ^ 2 := by simp [mul_comm]
        _ ≤ ∑' p, ‖matrixInner (Ψ p) f‖ ^ 2 := (hf.2.2 f).2.1
        _ = RCLike.re ⟪matrixFrameCLM hf.isBesselFamily f, f⟫_ℂ :=
            (re_inner_matrixFrameCLM_self hf.isBesselFamily f).symm
        _ ≤ ‖⟪matrixFrameCLM hf.isBesselFamily f, f⟫_ℂ‖ := RCLike.re_le_norm _
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hu
  exact ContinuousLinearEquiv.ofBijective (matrixFrameCLM hf.isBesselFamily)
    (LinearMap.ker_eq_bot.mpr hbij.1) (LinearMap.range_eq_top.mpr hbij.2)

@[simp]
theorem IsMatrixFrame.coe_frameEquiv {a₀ : ℝ} (hf : IsMatrixFrame μ Ψ a₀ b₀) :
    (IsMatrixFrame.frameEquiv hf : Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ →L[ℂ]
      Lp (Matrix (Fin n) (Fin n) ℂ) 2 μ) = matrixFrameCLM hf.isBesselFamily := by
  ext f; rfl

end MatrixFrameOperators

end GaborOperators

end Papers.arxiv_2209_08551

end
