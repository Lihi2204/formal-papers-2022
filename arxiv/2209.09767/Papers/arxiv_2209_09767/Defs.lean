module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Adriaensen, Simeon Ball, "On additive
   MDS codes with linear projections", arXiv:2209.09767, https://arxiv.org/abs/2209.09767, DOI:
   https://doi.org/10.1016/j.ffa.2023.102255. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.LinearAlgebra.Projectivization.PlanarConic
public import PaperLib.LinearAlgebra.Projectivization.PseudoArc
public import PaperLib.LinearAlgebra.Projectivization.Spread
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.RestrictScalars
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Puncture.Basic

/-!
# Definitions for Additive MDS Codes with Linear Projections

Foundational definitions and `@[simp]`/`_def`/`_iff` API for Sam Adriaensen and Simeon Ball,
*"On additive MDS codes with linear projections"* (`arXiv:2209.09767`, Sections 1–5):

1. **`F`-linear codes and `F`-equivalence (`DefEq`)**: `FLinearCode`, `coordMap`,
   `IsFqEquivalent` (`refl`, `symm`, `trans`), `IsEquivalentToSubfieldLinear`, and
   `IsEquivalentToLinear`.
2. **Additive MDS codes**: `IsAdditiveMDS`.
3. **Code projections / shortening**: `codeProjSet` (and agreement with
   `TauCeti.AdditiveCode.shorten`) and `codeProj`.
4. **Projective `h`-systems, pseudo-arcs, Desarguesian spreads, projections, and generalized
   quadrangles**: `IsHyperplane`, `projSystemMinDist`, `IsProjectiveHSystem`, `IsPGLEquivalent`,
   `IsPseudoArc`, `stdDesarguesianSpread`, `IsDesarguesianSpread`, `projSystemProjSet`,
   `projSystemProj`, `IsGeneralizedQuadrangleOfOrder`, and `IsPseudoOval`.
5. **Standard form, `n_q(k)`, semilinearity, `Prop_m`, and monomial endomorphisms**:
   `standardFormGraphMap`, `standardFormCode`, `IsStandardFormMap`, `componentMap`,
   `IsInStandardForm`, `maxLinearMDSLength`, `IsSubfieldSemilinear`, `HasPropM`, and
   `IsMonomialEndo`.
-/

public section

noncomputable section

namespace Papers.arxiv_2209_09767

/-! ### 1. Additive / `F`-Linear Codes and Equivalence -/

section CodeEquivalence

/-- An `F`-linear code of length `ι` over `E` is an `F`-submodule of `ι → E`. -/
abbrev FLinearCode (F E ι : Type*) [Semiring F] [AddCommMonoid E] [Module F E] : Type _ :=
  Submodule F (ι → E)

variable {F E ι κ μ : Type*} [Field F] [Field E] [Algebra F E]

/-- Coordinatewise `F`-linear equivalence `coordMap σ φ : (ι → E) ≃ₗ[F] (κ → E)` permuting
coordinates by `σ : κ ≃ ι` and applying `φ i : E ≃ₗ[F] E` in coordinate `i`. -/
@[expose]
def coordMap (σ : κ ≃ ι) (φ : κ → (E ≃ₗ[F] E)) : (ι → E) ≃ₗ[F] (κ → E) where
  toFun x i := φ i (x (σ i))
  invFun y j := (φ (σ.symm j)).symm (y (σ.symm j))
  left_inv x := by
    ext j
    simp only [Equiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
  right_inv y := by
    ext i
    simp only [Equiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, map_add]
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, map_smul]

/-- Definitional unfolding of `coordMap`. -/
theorem coordMap_def (σ : κ ≃ ι) (φ : κ → (E ≃ₗ[F] E)) :
    coordMap σ φ =
      { toFun := fun x i ↦ φ i (x (σ i))
        invFun := fun y j ↦ (φ (σ.symm j)).symm (y (σ.symm j))
        left_inv := fun x ↦ by
          ext j
          simp only [Equiv.apply_symm_apply, LinearEquiv.symm_apply_apply]
        right_inv := fun y ↦ by
          ext i
          simp only [Equiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
        map_add' := fun x y ↦ by
          ext i
          simp only [Pi.add_apply, map_add]
        map_smul' := fun c x ↦ by
          ext i
          simp only [Pi.smul_apply, RingHom.id_apply, map_smul] } := rfl

/-- Evaluation of `coordMap σ φ` at coordinate `i`. -/
@[simp, grind =]
theorem coordMap_apply (σ : κ ≃ ι) (φ : κ → (E ≃ₗ[F] E)) (x : ι → E) (i : κ) :
    coordMap σ φ x i = φ i (x (σ i)) := rfl

/-- Evaluation of `(coordMap σ φ).symm` at coordinate `j`. -/
@[simp, grind =]
theorem coordMap_symm_apply (σ : κ ≃ ι) (φ : κ → (E ≃ₗ[F] E)) (y : κ → E) (j : ι) :
    (coordMap σ φ).symm y j = (φ (σ.symm j)).symm (y (σ.symm j)) := rfl

/-- Two `F`-linear codes `C ≤ ι → E` and `D ≤ κ → E` are `F`-equivalent (`DefEq`) if `D` is
obtained from `C` by a coordinate bijection `σ : κ ≃ ι` and coordinatewise `F`-linear
automorphisms `φ : κ → (E ≃ₗ[F] E)`. -/
def IsFqEquivalent (C : Submodule F (ι → E)) (D : Submodule F (κ → E)) : Prop :=
  ∃ (σ : κ ≃ ι) (φ : κ → (E ≃ₗ[F] E)), C.map (coordMap σ φ).toLinearMap = D

/-- Definitional unfolding of `IsFqEquivalent`. -/
theorem isFqEquivalent_def (C : Submodule F (ι → E)) (D : Submodule F (κ → E)) :
    IsFqEquivalent C D =
      (∃ (σ : κ ≃ ι) (φ : κ → (E ≃ₗ[F] E)), C.map (coordMap σ φ).toLinearMap = D) := by
  unfold IsFqEquivalent
  rfl

/-- Explicit characterization of `IsFqEquivalent`. -/
@[simp, grind =]
theorem isFqEquivalent_iff {C : Submodule F (ι → E)} {D : Submodule F (κ → E)} :
    IsFqEquivalent C D ↔
      ∃ (σ : κ ≃ ι) (φ : κ → (E ≃ₗ[F] E)), C.map (coordMap σ φ).toLinearMap = D := by
  rw [isFqEquivalent_def]

/-- `IsFqEquivalent` is reflexive. -/
theorem IsFqEquivalent.refl (C : Submodule F (ι → E)) : IsFqEquivalent C C := by
  refine ⟨Equiv.refl ι, fun _ ↦ LinearEquiv.refl F E, ?_⟩
  have hid : (coordMap (Equiv.refl ι) (fun _ ↦ LinearEquiv.refl F E)).toLinearMap =
      LinearMap.id := by
    ext x i
    simp
  rw [hid, Submodule.map_id]

/-- `IsFqEquivalent` is symmetric. -/
theorem IsFqEquivalent.symm {C : Submodule F (ι → E)} {D : Submodule F (κ → E)}
    (h : IsFqEquivalent C D) : IsFqEquivalent D C := by
  obtain ⟨σ, φ, rfl⟩ := h
  refine ⟨σ.symm, fun j ↦ (φ (σ.symm j)).symm, ?_⟩
  rw [← Submodule.map_comp]
  have hcomp : (coordMap σ.symm (fun j ↦ (φ (σ.symm j)).symm)).toLinearMap.comp
      (coordMap σ φ).toLinearMap = LinearMap.id := by
    ext x j
    simp
  rw [hcomp, Submodule.map_id]

/-- `IsFqEquivalent` is transitive. -/
theorem IsFqEquivalent.trans {C₁ : Submodule F (ι → E)} {C₂ : Submodule F (κ → E)}
    {C₃ : Submodule F (μ → E)} (h₁₂ : IsFqEquivalent C₁ C₂) (h₂₃ : IsFqEquivalent C₂ C₃) :
    IsFqEquivalent C₁ C₃ := by
  obtain ⟨σ₁, φ₁, rfl⟩ := h₁₂
  obtain ⟨σ₂, φ₂, rfl⟩ := h₂₃
  refine ⟨σ₂.trans σ₁, fun m ↦ (φ₁ (σ₂ m)).trans (φ₂ m), ?_⟩
  rw [← Submodule.map_comp]
  congr 1

/-- An `F`-linear code `C` over `E` is `F`-equivalent to a `K`-linear code for an intermediate
field `K : IntermediateField F E`. -/
def IsEquivalentToSubfieldLinear (K : IntermediateField F E) (C : Submodule F (ι → E)) : Prop :=
  ∃ D : Submodule K (ι → E), IsFqEquivalent C (D.restrictScalars F)

/-- Definitional unfolding of `IsEquivalentToSubfieldLinear`. -/
theorem isEquivalentToSubfieldLinear_def (K : IntermediateField F E)
    (C : Submodule F (ι → E)) :
    IsEquivalentToSubfieldLinear K C =
      (∃ D : Submodule K (ι → E), IsFqEquivalent C (D.restrictScalars F)) := by
  unfold IsEquivalentToSubfieldLinear
  rfl

/-- Explicit characterization of `IsEquivalentToSubfieldLinear`. -/
@[simp, grind =]
theorem isEquivalentToSubfieldLinear_iff {K : IntermediateField F E}
    {C : Submodule F (ι → E)} :
    IsEquivalentToSubfieldLinear K C ↔
      ∃ D : Submodule K (ι → E), IsFqEquivalent C (D.restrictScalars F) := by
  rw [isEquivalentToSubfieldLinear_def]

/-- An `F`-linear code `C` over `E` is `F`-equivalent to an `E`-linear code. -/
def IsEquivalentToLinear (C : Submodule F (ι → E)) : Prop :=
  ∃ D : TauCeti.LinearCode E ι, IsFqEquivalent C (D.restrictScalars F)

/-- Definitional unfolding of `IsEquivalentToLinear`. -/
theorem isEquivalentToLinear_def (C : Submodule F (ι → E)) :
    IsEquivalentToLinear C =
      (∃ D : TauCeti.LinearCode E ι, IsFqEquivalent C (D.restrictScalars F)) := by
  unfold IsEquivalentToLinear
  rfl

/-- Explicit characterization of `IsEquivalentToLinear`. -/
@[simp, grind =]
theorem isEquivalentToLinear_iff {C : Submodule F (ι → E)} :
    IsEquivalentToLinear C ↔
      ∃ D : TauCeti.LinearCode E ι, IsFqEquivalent C (D.restrictScalars F) := by
  rw [isEquivalentToLinear_def]

/-- Equivalence to an `E`-linear code agrees with equivalence to a `(⊤ : IntermediateField F E)`-
linear code. -/
theorem isEquivalentToLinear_iff_top (C : Submodule F (ι → E)) :
    IsEquivalentToLinear C ↔ IsEquivalentToSubfieldLinear (⊤ : IntermediateField F E) C := by
  constructor
  · rintro ⟨D, hD⟩
    refine ⟨{ carrier := D
              add_mem' := fun ha hb ↦ D.add_mem ha hb
              zero_mem' := D.zero_mem
              smul_mem' := fun c x hx ↦ D.smul_mem (c : E) hx }, ?_⟩
    simpa [Submodule.restrictScalars] using hD
  · rintro ⟨D, hD⟩
    refine ⟨{ carrier := D
              add_mem' := fun ha hb ↦ D.add_mem ha hb
              zero_mem' := D.zero_mem
              smul_mem' := fun c x hx ↦ ?_ }, ?_⟩
    · have hsmul : (⟨c, trivial⟩ : (⊤ : IntermediateField F E)) • x = c • x := rfl
      rw [← hsmul]
      exact D.smul_mem ⟨c, trivial⟩ hx
    · simpa [Submodule.restrictScalars] using hD

end CodeEquivalence

/-! ### 2. Additive MDS Codes -/

section AdditiveMDS

/-- An `F`-linear code `C ≤ ι → E` is an additive `(n, q^{hk}, n - k + 1)_{q^h}` MDS code if
`Module.finrank F C = k * Module.finrank F E` and `(C : Set (ι → E)).hammingMinDist =
Fintype.card ι - k + 1`. -/
def IsAdditiveMDS {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq E] (C : Submodule F (ι → E)) (k : ℕ) : Prop :=
  Module.finrank F C = k * Module.finrank F E ∧
    (C : Set (ι → E)).hammingMinDist = Fintype.card ι - k + 1

/-- Definitional unfolding of `IsAdditiveMDS`. -/
theorem isAdditiveMDS_def {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq E] (C : Submodule F (ι → E)) (k : ℕ) :
    IsAdditiveMDS C k =
      (Module.finrank F C = k * Module.finrank F E ∧
        (C : Set (ι → E)).hammingMinDist = Fintype.card ι - k + 1) := by
  unfold IsAdditiveMDS
  rfl

/-- Explicit characterization of `IsAdditiveMDS`. -/
@[simp, grind =]
theorem isAdditiveMDS_iff {F E ι : Type*} [Field F] [Field E] [Algebra F E]
    [Fintype ι] [DecidableEq E] {C : Submodule F (ι → E)} {k : ℕ} :
    IsAdditiveMDS C k ↔
      Module.finrank F C = k * Module.finrank F E ∧
        (C : Set (ι → E)).hammingMinDist = Fintype.card ι - k + 1 := by
  rw [isAdditiveMDS_def]

end AdditiveMDS

/-! ### 3. Projections / Shortening of Additive Codes -/

section CodeProjection

variable {F E ι : Type*} [Field F] [AddCommGroup E] [Module F E]

/-- The projection (shortening) of an `F`-linear code `C ≤ ι → E` from a subset `A : Set ι` of
coordinate positions: codewords vanishing on `A`, restricted to `{j : ι // j ∉ A}`. -/
def codeProjSet (C : Submodule F (ι → E)) (A : Set ι) :
    Submodule F ({j : ι // j ∉ A} → E) :=
  (C ⊓ Submodule.pi A (fun _ ↦ (⊥ : Submodule F E))).map
    (LinearMap.funLeft F E Subtype.val)

/-- Definitional unfolding of `codeProjSet`. -/
theorem codeProjSet_def (C : Submodule F (ι → E)) (A : Set ι) :
    codeProjSet C A =
      (C ⊓ Submodule.pi A (fun _ ↦ (⊥ : Submodule F E))).map
        (LinearMap.funLeft F E Subtype.val) := by
  unfold codeProjSet
  rfl

/-- Membership in `codeProjSet C A`. -/
@[simp, grind =]
theorem mem_codeProjSet {C : Submodule F (ι → E)} {A : Set ι}
    {y : {j : ι // j ∉ A} → E} :
    y ∈ codeProjSet C A ↔
      ∃ x ∈ C, (∀ i ∈ A, x i = 0) ∧ ∀ j : {j : ι // j ∉ A}, x j.1 = y j := by
  simp only [codeProjSet, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi,
    Submodule.mem_bot, LinearMap.funLeft_apply, funext_iff, and_assoc]

/-- The underlying additive subgroup of `codeProjSet C A` coincides with
`TauCeti.AdditiveCode.shorten C.toAddSubgroup Aᶜ`. -/
theorem codeProjSet_toAddSubgroup (C : Submodule F (ι → E)) (A : Set ι) :
    (codeProjSet C A).toAddSubgroup = TauCeti.AdditiveCode.shorten C.toAddSubgroup Aᶜ := by
  ext y
  rw [Submodule.mem_toAddSubgroup, mem_codeProjSet, TauCeti.AdditiveCode.mem_shorten]
  simp only [Submodule.mem_toAddSubgroup, Set.mem_compl_iff, not_not, Subtype.forall]

/-- The projection (shortening) of an `F`-linear code `C ≤ ι → E` from coordinate `i : ι`. -/
def codeProj (C : Submodule F (ι → E)) (i : ι) :
    Submodule F ({j : ι // j ≠ i} → E) :=
  (C ⊓ Submodule.pi {i} (fun _ ↦ (⊥ : Submodule F E))).map
    (LinearMap.funLeft F E Subtype.val)

/-- Definitional unfolding of `codeProj`. -/
theorem codeProj_def (C : Submodule F (ι → E)) (i : ι) :
    codeProj C i =
      (C ⊓ Submodule.pi {i} (fun _ ↦ (⊥ : Submodule F E))).map
        (LinearMap.funLeft F E Subtype.val) := by
  unfold codeProj
  rfl

/-- Membership in `codeProj C i`. -/
@[simp, grind =]
theorem mem_codeProj {C : Submodule F (ι → E)} {i : ι} {y : {j : ι // j ≠ i} → E} :
    y ∈ codeProj C i ↔ ∃ x ∈ C, x i = 0 ∧ ∀ j : {j : ι // j ≠ i}, x j.1 = y j := by
  simp only [codeProj, Submodule.mem_map, Submodule.mem_inf, Submodule.mem_pi,
    Submodule.mem_bot, LinearMap.funLeft_apply, funext_iff, Set.mem_singleton_iff, forall_eq,
    and_assoc]

end CodeProjection

/-! ### 4. Projective `h`-Systems, Pseudo-Arcs, Spreads, and Generalized Quadrangles -/

section ProjectiveSystems

variable {F V W ι κ : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W]

/-- A submodule `H ≤ V` is a *hyperplane* if `Module.finrank F H + 1 = Module.finrank F V`. -/
def IsHyperplane (H : Submodule F V) : Prop :=
  Module.finrank F H + 1 = Module.finrank F V

/-- Definitional unfolding of `IsHyperplane`. -/
theorem isHyperplane_def (H : Submodule F V) :
    IsHyperplane H = (Module.finrank F H + 1 = Module.finrank F V) := by
  unfold IsHyperplane
  rfl

/-- Explicit characterization of `IsHyperplane`. -/
@[simp, grind =]
theorem isHyperplane_iff {H : Submodule F V} :
    IsHyperplane H ↔ Module.finrank F H + 1 = Module.finrank F V := by
  rw [isHyperplane_def]

/-- Minimum distance `d` of a projective system `π : ι → Submodule F V`, defined as the minimum
number of subspaces `π j` not contained in a hyperplane `H` of `V`. -/
def projSystemMinDist [Fintype ι] (π : ι → Submodule F V) : ℕ :=
  let _ := Classical.propDecidable
  sInf {d : ℕ | ∃ H : Submodule F V,
    IsHyperplane H ∧ (Finset.univ.filter fun j ↦ ¬ π j ≤ H).card = d}

/-- Definitional unfolding of `projSystemMinDist`. -/
theorem projSystemMinDist_def [Fintype ι] (π : ι → Submodule F V) :
    projSystemMinDist π =
      let _ := Classical.propDecidable
      sInf {d : ℕ | ∃ H : Submodule F V,
        IsHyperplane H ∧ (Finset.univ.filter fun j ↦ ¬ π j ≤ H).card = d} := by
  unfold projSystemMinDist
  rfl

/-- A family `π : ι → Submodule F V` is a *projective `h`-system* with minimum distance `d` if
each `π j` has `F`-dimension at most `h`, the family spans `V`, and `projSystemMinDist π = d`. -/
def IsProjectiveHSystem [Fintype ι] (h d : ℕ) (π : ι → Submodule F V) : Prop :=
  (∀ j, Module.finrank F (π j) ≤ h) ∧ (⨆ j, π j) = ⊤ ∧ projSystemMinDist π = d

/-- Definitional unfolding of `IsProjectiveHSystem`. -/
theorem isProjectiveHSystem_def [Fintype ι] (h d : ℕ) (π : ι → Submodule F V) :
    IsProjectiveHSystem h d π =
      ((∀ j, Module.finrank F (π j) ≤ h) ∧ (⨆ j, π j) = ⊤ ∧ projSystemMinDist π = d) := by
  unfold IsProjectiveHSystem
  rfl

/-- Explicit characterization of `IsProjectiveHSystem`. -/
@[simp, grind =]
theorem isProjectiveHSystem_iff [Fintype ι] {h d : ℕ} {π : ι → Submodule F V} :
    IsProjectiveHSystem h d π ↔
      (∀ j, Module.finrank F (π j) ≤ h) ∧ (⨆ j, π j) = ⊤ ∧ projSystemMinDist π = d := by
  rw [isProjectiveHSystem_def]

/-- Two indexed families of subspaces `π : ι → Submodule F V` and `ρ : κ → Submodule F W` are
`PGL`-equivalent if there exist `e : V ≃ₗ[F] W` and `σ : κ ≃ ι` mapping `π (σ j)` to `ρ j`. -/
def IsPGLEquivalent (π : ι → Submodule F V) (ρ : κ → Submodule F W) : Prop :=
  ∃ (e : V ≃ₗ[F] W) (σ : κ ≃ ι), ∀ j, (π (σ j)).map e.toLinearMap = ρ j

/-- Definitional unfolding of `IsPGLEquivalent`. -/
theorem isPGLEquivalent_def (π : ι → Submodule F V) (ρ : κ → Submodule F W) :
    IsPGLEquivalent π ρ =
      (∃ (e : V ≃ₗ[F] W) (σ : κ ≃ ι), ∀ j, (π (σ j)).map e.toLinearMap = ρ j) := by
  unfold IsPGLEquivalent
  rfl

/-- Explicit characterization of `IsPGLEquivalent`. -/
@[simp, grind =]
theorem isPGLEquivalent_iff {π : ι → Submodule F V} {ρ : κ → Submodule F W} :
    IsPGLEquivalent π ρ ↔
      ∃ (e : V ≃ₗ[F] W) (σ : κ ≃ ι), ∀ j, (π (σ j)).map e.toLinearMap = ρ j := by
  rw [isPGLEquivalent_def]

/-- A *pseudo-arc* of `(h - 1)`-spaces in `PG(kh - 1, q)` is an injective family `π : ι → Submodule
F V` of `h`-dimensional subspaces in a `kh`-dimensional space `V` such that every `k`-element subset
spans `V`. Recalls `Projectivization.IsPseudoArc`. -/
abbrev IsPseudoArc (h k : ℕ) (π : ι → Submodule F V) : Prop :=
  Projectivization.IsPseudoArc h k π

/-- Definitional unfolding of `IsPseudoArc`. -/
theorem isPseudoArc_def (h k : ℕ) (π : ι → Submodule F V) :
    IsPseudoArc h k π =
      (Module.finrank F V = k * h ∧ (∀ j, Module.finrank F (π j) = h) ∧
        Function.Injective π ∧ ∀ s : Finset ι, s.card = k → (⨆ j ∈ s, π j) = ⊤) :=
  Projectivization.isPseudoArc_def h k π

/-- Explicit characterization of `IsPseudoArc`. -/
theorem isPseudoArc_iff {h k : ℕ} {π : ι → Submodule F V} :
    IsPseudoArc h k π ↔
      Module.finrank F V = k * h ∧ (∀ j, Module.finrank F (π j) = h) ∧
        Function.Injective π ∧ ∀ s : Finset ι, s.card = k → (⨆ j ∈ s, π j) = ⊤ :=
  Projectivization.isPseudoArc_iff

end ProjectiveSystems

section DesarguesianSpread

/-- The standard Desarguesian `(h - 1)`-spread in `Fin k → E` viewed over `F`: the set of
`1`-dimensional `E`-subspaces `E ∙ v` (`v ≠ 0`) restricted to `F`-submodules. Recalls
`Projectivization.stdDesarguesianSpread`. -/
abbrev stdDesarguesianSpread (F E : Type*) [Field F] [Field E] [Algebra F E] (k : ℕ) :
    Set (Submodule F (Fin k → E)) :=
  Projectivization.stdDesarguesianSpread F E k

/-- Definitional unfolding of `stdDesarguesianSpread`. -/
theorem stdDesarguesianSpread_def (F E : Type*) [Field F] [Field E] [Algebra F E] (k : ℕ) :
    stdDesarguesianSpread F E k =
      {U | ∃ v : Fin k → E, v ≠ 0 ∧ U = (Submodule.span E {v}).restrictScalars F} :=
  Projectivization.stdDesarguesianSpread_def F E k

/-- Membership in `stdDesarguesianSpread F E k`. -/
theorem mem_stdDesarguesianSpread {F E : Type*} [Field F] [Field E] [Algebra F E] {k : ℕ}
    {U : Submodule F (Fin k → E)} :
    U ∈ stdDesarguesianSpread F E k ↔
      ∃ v : Fin k → E, v ≠ 0 ∧ U = (Submodule.span E {v}).restrictScalars F :=
  Projectivization.mem_stdDesarguesianSpread

/-- A set `S : Set (Submodule F V)` is a *Desarguesian spread* (modeled on `Fin k → E`) if it is
the image of `stdDesarguesianSpread F E k` under an `F`-linear isomorphism `(Fin k → E) ≃ₗ[F] V`.
Recalls `Projectivization.IsDesarguesianSpread`. -/
abbrev IsDesarguesianSpread {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (E : Type*) [Field E] [Algebra F E] (k : ℕ) (S : Set (Submodule F V)) : Prop :=
  Projectivization.IsDesarguesianSpread E k S

/-- Definitional unfolding of `IsDesarguesianSpread`. -/
theorem isDesarguesianSpread_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (E : Type*) [Field E] [Algebra F E] (k : ℕ) (S : Set (Submodule F V)) :
    IsDesarguesianSpread E k S =
      (∃ e : (Fin k → E) ≃ₗ[F] V,
        S = (Submodule.map e.toLinearMap) '' stdDesarguesianSpread F E k) :=
  Projectivization.isDesarguesianSpread_def E k S

/-- Explicit characterization of `IsDesarguesianSpread`. -/
theorem isDesarguesianSpread_iff {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (E : Type*) [Field E] [Algebra F E] {k : ℕ} {S : Set (Submodule F V)} :
    IsDesarguesianSpread E k S ↔
      ∃ e : (Fin k → E) ≃ₗ[F] V,
        S = (Submodule.map e.toLinearMap) '' stdDesarguesianSpread F E k :=
  Projectivization.isDesarguesianSpread_iff E

end DesarguesianSpread

section ProjectiveSystems2

variable {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Projection of a subspace family `π : ι → Submodule F V` from a subset `A : Set ι` of indices,
taking images in `V ⧸ (⨆ i ∈ A, π i)`. Recalls `Projectivization.projSystemProjSet`. -/
abbrev projSystemProjSet (π : ι → Submodule F V) (A : Set ι) :
    {j : ι // j ∉ A} → Submodule F (V ⧸ (⨆ i ∈ A, π i)) :=
  Projectivization.projSystemProjSet π A

/-- Definitional unfolding of `projSystemProjSet`. -/
theorem projSystemProjSet_def (π : ι → Submodule F V) (A : Set ι) :
    projSystemProjSet π A = fun j : {j : ι // j ∉ A} ↦ (π j.1).map (⨆ i ∈ A, π i).mkQ :=
  Projectivization.projSystemProjSet_def π A

/-- Evaluation of `projSystemProjSet π A` at `j`. -/
@[simp, grind =]
theorem projSystemProjSet_apply (π : ι → Submodule F V) (A : Set ι) (j : {j : ι // j ∉ A}) :
    projSystemProjSet π A j = (π j.1).map (⨆ i ∈ A, π i).mkQ :=
  Projectivization.projSystemProjSet_apply π A j

/-- Projection of a subspace family `π : ι → Submodule F V` from `π i`, taking images in
`V ⧸ π i`. Recalls `Projectivization.projSystemProj`. -/
abbrev projSystemProj (π : ι → Submodule F V) (i : ι) :
    {j : ι // j ≠ i} → Submodule F (V ⧸ π i) :=
  Projectivization.projSystemProj π i

/-- Definitional unfolding of `projSystemProj`. -/
theorem projSystemProj_def (π : ι → Submodule F V) (i : ι) :
    projSystemProj π i = fun j : {j : ι // j ≠ i} ↦ (π j.1).map (π i).mkQ :=
  Projectivization.projSystemProj_def π i

/-- Evaluation of `projSystemProj π i` at `j`. -/
@[simp, grind =]
theorem projSystemProj_apply (π : ι → Submodule F V) (i : ι) (j : {j : ι // j ≠ i}) :
    projSystemProj π i j = (π j.1).map (π i).mkQ :=
  Projectivization.projSystemProj_apply π i j

/-- A point-line incidence geometry `(P, L)` with `[Membership P L]` is a *generalized quadrangle
of order `(s, t)`* (`1 ≤ s`, `1 ≤ t`) if distinct lines meet in at most one point, every line is
incident with `s + 1` points, every point is incident with `t + 1` lines, and for any non-incident
point `p ∉ l` there is a unique point `q ∈ l` collinear with `p`. -/
def IsGeneralizedQuadrangleOfOrder (P L : Type*) [Membership P L] (s t : ℕ) : Prop :=
  1 ≤ s ∧ 1 ≤ t ∧
    (∀ ⦃l₁ l₂ : L⦄, l₁ ≠ l₂ → ({p : P | p ∈ l₁} ∩ {p : P | p ∈ l₂}).Subsingleton) ∧
    (∀ l : L, {p : P | p ∈ l}.ncard = s + 1) ∧
    (∀ p : P, {l : L | p ∈ l}.ncard = t + 1) ∧
    (∀ ⦃p : P⦄ ⦃l : L⦄, p ∉ l → ∃! q : P, q ∈ l ∧ ∃ m : L, p ∈ m ∧ q ∈ m)

/-- Definitional unfolding of `IsGeneralizedQuadrangleOfOrder`. -/
theorem isGeneralizedQuadrangleOfOrder_def (P L : Type*) [Membership P L] (s t : ℕ) :
    IsGeneralizedQuadrangleOfOrder P L s t =
      (1 ≤ s ∧ 1 ≤ t ∧
        (∀ ⦃l₁ l₂ : L⦄, l₁ ≠ l₂ → ({p : P | p ∈ l₁} ∩ {p : P | p ∈ l₂}).Subsingleton) ∧
        (∀ l : L, {p : P | p ∈ l}.ncard = s + 1) ∧
        (∀ p : P, {l : L | p ∈ l}.ncard = t + 1) ∧
        (∀ ⦃p : P⦄ ⦃l : L⦄, p ∉ l → ∃! q : P, q ∈ l ∧ ∃ m : L, p ∈ m ∧ q ∈ m)) := by
  unfold IsGeneralizedQuadrangleOfOrder
  rfl

/-- Explicit characterization of `IsGeneralizedQuadrangleOfOrder`. -/
@[simp, grind =]
theorem isGeneralizedQuadrangleOfOrder_iff {P L : Type*} [Membership P L] {s t : ℕ} :
    IsGeneralizedQuadrangleOfOrder P L s t ↔
      1 ≤ s ∧ 1 ≤ t ∧
        (∀ ⦃l₁ l₂ : L⦄, l₁ ≠ l₂ → ({p : P | p ∈ l₁} ∩ {p : P | p ∈ l₂}).Subsingleton) ∧
        (∀ l : L, {p : P | p ∈ l}.ncard = s + 1) ∧
        (∀ p : P, {l : L | p ∈ l}.ncard = t + 1) ∧
        (∀ ⦃p : P⦄ ⦃l : L⦄, p ∉ l → ∃! q : P, q ∈ l ∧ ∃ m : L, p ∈ m ∧ q ∈ m) := by
  rw [isGeneralizedQuadrangleOfOrder_def]

/-- A *pseudo-oval* of `(h - 1)`-spaces in `PG(3h - 1, q)` is a pseudo-arc of size `q^h + 1`.
Recalls `Projectivization.IsPseudoOval`. -/
abbrev IsPseudoOval [Finite F] [Fintype ι] (h : ℕ) (π : ι → Submodule F V) : Prop :=
  Projectivization.IsPseudoOval h π

/-- Definitional unfolding of `IsPseudoOval`. -/
theorem isPseudoOval_def [Finite F] [Fintype ι] (h : ℕ) (π : ι → Submodule F V) :
    IsPseudoOval h π = (IsPseudoArc h 3 π ∧ Fintype.card ι = Nat.card F ^ h + 1) :=
  Projectivization.isPseudoOval_def h π

/-- Explicit characterization of `IsPseudoOval`. -/
theorem isPseudoOval_iff [Finite F] [Fintype ι] {h : ℕ} {π : ι → Submodule F V} :
    IsPseudoOval h π ↔ IsPseudoArc h 3 π ∧ Fintype.card ι = Nat.card F ^ h + 1 :=
  Projectivization.isPseudoOval_iff

/-- Explicit `Fintype.card` characterization of `IsPseudoOval`. -/
theorem isPseudoOval_fintype_iff [Fintype F] [Fintype ι] {h : ℕ} {π : ι → Submodule F V} :
    IsPseudoOval h π ↔ IsPseudoArc h 3 π ∧ Fintype.card ι = Fintype.card F ^ h + 1 := by
  rw [isPseudoOval_iff, Nat.card_eq_fintype_card]

end ProjectiveSystems2

/-! ### 5. Standard Form, `n_q(k)`, Semilinearity, `Prop_m`, and Monomial Endomorphisms -/

section StandardFormAndMaps

variable {F E : Type*} [Field F] [Field E] [Algebra F E]

/-- Graph embedding `(Fin k → E) →ₗ[F] (Fin n → E)` associated to an `F`-linear map
`f : (Fin k → E) →ₗ[F] (Fin (n - k) → E)`, sending `x` to `(x, f x)`. -/
@[expose]
def standardFormGraphMap {k n : ℕ} (f : (Fin k → E) →ₗ[F] (Fin (n - k) → E)) :
    (Fin k → E) →ₗ[F] (Fin n → E) where
  toFun x i := if h : i.1 < k then x ⟨i.1, h⟩ else f x ⟨i.1 - k, by omega⟩
  map_add' x y := by
    ext i
    by_cases h : i.1 < k <;> simp [h]
  map_smul' c x := by
    ext i
    by_cases h : i.1 < k <;> simp [h]

/-- Definitional unfolding of `standardFormGraphMap`. -/
theorem standardFormGraphMap_def {k n : ℕ} (f : (Fin k → E) →ₗ[F] (Fin (n - k) → E)) :
    standardFormGraphMap f =
      { toFun := fun x i ↦ if h : i.1 < k then x ⟨i.1, h⟩ else f x ⟨i.1 - k, by omega⟩
        map_add' := fun x y ↦ by
          ext i
          by_cases h : i.1 < k <;> simp [h]
        map_smul' := fun c x ↦ by
          ext i
          by_cases h : i.1 < k <;> simp [h] } := rfl

/-- Evaluation of `standardFormGraphMap f x` at an index `i` with `i.1 < k`. -/
@[simp, grind =]
theorem standardFormGraphMap_apply_lt {k n : ℕ} (f : (Fin k → E) →ₗ[F] (Fin (n - k) → E))
    (x : Fin k → E) (i : Fin n) (h : i.1 < k) :
    standardFormGraphMap f x i = x ⟨i.1, h⟩ := by
  change (if h' : i.1 < k then x ⟨i.1, h'⟩ else f x ⟨i.1 - k, by omega⟩) = x ⟨i.1, h⟩
  simp [h]

/-- Evaluation of `standardFormGraphMap f x` at an index `i` with `¬ i.1 < k`. -/
@[simp, grind =]
theorem standardFormGraphMap_apply_ge {k n : ℕ} (f : (Fin k → E) →ₗ[F] (Fin (n - k) → E))
    (x : Fin k → E) (i : Fin n) (h : ¬ i.1 < k) :
    standardFormGraphMap f x i = f x ⟨i.1 - k, by omega⟩ := by
  change (if h' : i.1 < k then x ⟨i.1, h'⟩ else f x ⟨i.1 - k, by omega⟩) =
    f x ⟨i.1 - k, by omega⟩
  simp [h]

/-- The `F`-linear code `{(x, f x) | x : Fin k → E}` determined by `f`. -/
def standardFormCode {k n : ℕ} (f : (Fin k → E) →ₗ[F] (Fin (n - k) → E)) :
    Submodule F (Fin n → E) :=
  LinearMap.range (standardFormGraphMap f)

/-- Definitional unfolding of `standardFormCode`. -/
theorem standardFormCode_def {k n : ℕ} (f : (Fin k → E) →ₗ[F] (Fin (n - k) → E)) :
    standardFormCode f = LinearMap.range (standardFormGraphMap f) := by
  unfold standardFormCode
  rfl

/-- Membership in `standardFormCode f`. -/
@[simp, grind =]
theorem mem_standardFormCode {k n : ℕ} {f : (Fin k → E) →ₗ[F] (Fin (n - k) → E)}
    {y : Fin n → E} :
    y ∈ standardFormCode f ↔ ∃ x : Fin k → E, standardFormGraphMap f x = y := by
  rw [standardFormCode_def, LinearMap.mem_range]

/-- Predicate asserting that `f : (Fin k → E) →ₗ[F] (Fin (n - k) → E)` is in standard form:
its first output coordinate is `∑ j, x j`, and its response to the first basis direction
`Pi.single ⟨0, hk⟩ x` is `(x, …, x)`. -/
def IsStandardFormMap {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (f : (Fin k → E) →ₗ[F] (Fin (n - k) → E)) : Prop :=
  (∀ x : Fin k → E, f x ⟨0, by omega⟩ = ∑ j : Fin k, x j) ∧
    (∀ (r : Fin (n - k)) (x : E), f (Pi.single ⟨0, hk⟩ x) r = x)

/-- Definitional unfolding of `IsStandardFormMap`. -/
theorem isStandardFormMap_def {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (f : (Fin k → E) →ₗ[F] (Fin (n - k) → E)) :
    IsStandardFormMap hk hkn f =
      ((∀ x : Fin k → E, f x ⟨0, by omega⟩ = ∑ j : Fin k, x j) ∧
        (∀ (r : Fin (n - k)) (x : E), f (Pi.single ⟨0, hk⟩ x) r = x)) := by
  unfold IsStandardFormMap
  rfl

/-- Explicit characterization of `IsStandardFormMap`. -/
@[simp, grind =]
theorem isStandardFormMap_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    {f : (Fin k → E) →ₗ[F] (Fin (n - k) → E)} :
    IsStandardFormMap hk hkn f ↔
      (∀ x : Fin k → E, f x ⟨0, by omega⟩ = ∑ j : Fin k, x j) ∧
        (∀ (r : Fin (n - k)) (x : E), f (Pi.single ⟨0, hk⟩ x) r = x) := by
  rw [isStandardFormMap_def]

/-- The `(r, j)` component map `E →ₗ[F] E` of an `F`-linear map
`f : (Fin k → E) →ₗ[F] (Fin m → E)`. -/
@[expose]
def componentMap {k m : ℕ} (f : (Fin k → E) →ₗ[F] (Fin m → E)) (r : Fin m) (j : Fin k) :
    E →ₗ[F] E :=
  (LinearMap.proj r).comp (f.comp (LinearMap.single F (fun _ : Fin k ↦ E) j))

/-- Definitional unfolding of `componentMap`. -/
theorem componentMap_def {k m : ℕ} (f : (Fin k → E) →ₗ[F] (Fin m → E)) (r : Fin m) (j : Fin k) :
    componentMap f r j =
      (LinearMap.proj r).comp (f.comp (LinearMap.single F (fun _ : Fin k ↦ E) j)) := rfl

/-- Evaluation of `componentMap f r j` at `x : E`. -/
@[simp, grind =]
theorem componentMap_apply {k m : ℕ} (f : (Fin k → E) →ₗ[F] (Fin m → E)) (r : Fin m) (j : Fin k)
    (x : E) :
    componentMap f r j x = f (Pi.single j x) r := rfl

/-- Decomposition of `f x r` into the sum of its `componentMap f r j (x j)` terms. -/
theorem apply_eq_sum_componentMap {k m : ℕ} (f : (Fin k → E) →ₗ[F] (Fin m → E))
    (x : Fin k → E) (r : Fin m) :
    f x r = ∑ j : Fin k, componentMap f r j (x j) := by
  have hx : x = ∑ j : Fin k, Pi.single j (x j) := by
    ext i
    simp
  conv_lhs => rw [hx, map_sum, Finset.sum_apply]
  rfl

/-- An `F`-linear code `C ≤ Fin n → E` is in *standard form* if it equals `standardFormCode f` for
some `f` satisfying `IsStandardFormMap hk hkn f`. -/
def IsInStandardForm {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n) (C : Submodule F (Fin n → E)) :
    Prop :=
  ∃ f : (Fin k → E) →ₗ[F] (Fin (n - k) → E),
    IsStandardFormMap hk hkn f ∧ C = standardFormCode f

/-- Definitional unfolding of `IsInStandardForm`. -/
theorem isInStandardForm_def {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    (C : Submodule F (Fin n → E)) :
    IsInStandardForm hk hkn C =
      (∃ f : (Fin k → E) →ₗ[F] (Fin (n - k) → E),
        IsStandardFormMap hk hkn f ∧ C = standardFormCode f) := by
  unfold IsInStandardForm
  rfl

/-- Explicit characterization of `IsInStandardForm`. -/
@[simp, grind =]
theorem isInStandardForm_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k + 1 ≤ n)
    {C : Submodule F (Fin n → E)} :
    IsInStandardForm hk hkn C ↔
      ∃ f : (Fin k → E) →ₗ[F] (Fin (n - k) → E),
        IsStandardFormMap hk hkn f ∧ C = standardFormCode f := by
  rw [isInStandardForm_def]

/-- An `F`-linear map `f : E →ₗ[F] E` is *`K`-semilinear* for `K : IntermediateField F E` if there
exists `σ : E ≃ₐ[F] E` such that `f (α * x) = σ α * f x` for all `α ∈ K` and `x : E`. -/
def IsSubfieldSemilinear (K : IntermediateField F E) (f : E →ₗ[F] E) : Prop :=
  ∃ σ : E ≃ₐ[F] E, ∀ α ∈ K, ∀ x : E, f (α * x) = σ α * f x

/-- Definitional unfolding of `IsSubfieldSemilinear`. -/
theorem isSubfieldSemilinear_def (K : IntermediateField F E) (f : E →ₗ[F] E) :
    IsSubfieldSemilinear K f =
      (∃ σ : E ≃ₐ[F] E, ∀ α ∈ K, ∀ x : E, f (α * x) = σ α * f x) := by
  unfold IsSubfieldSemilinear
  rfl

/-- Explicit characterization of `IsSubfieldSemilinear`. -/
@[simp, grind =]
theorem isSubfieldSemilinear_iff {K : IntermediateField F E} {f : E →ₗ[F] E} :
    IsSubfieldSemilinear K f ↔
      ∃ σ : E ≃ₐ[F] E, ∀ α ∈ K, ∀ x : E, f (α * x) = σ α * f x := by
  rw [isSubfieldSemilinear_def]

/-- Property `(Prop_m)` (Definition `DfProp`): there exist injective families
`a, b, c : Fin m → Eˣ` such that `a j * f (b j * f.symm x) = g (c j * g.symm x)` for all
`j : Fin m` and `x : E`. -/
def HasPropM (m : ℕ) (f g : E ≃ₗ[F] E) : Prop :=
  ∃ a b c : Fin m → Eˣ, Function.Injective a ∧ Function.Injective b ∧ Function.Injective c ∧
    ∀ j : Fin m, ∀ x : E, (a j : E) * f ((b j : E) * f.symm x) = g ((c j : E) * g.symm x)

/-- Definitional unfolding of `HasPropM`. -/
theorem hasPropM_def (m : ℕ) (f g : E ≃ₗ[F] E) :
    HasPropM m f g =
      (∃ a b c : Fin m → Eˣ, Function.Injective a ∧ Function.Injective b ∧ Function.Injective c ∧
        ∀ j : Fin m, ∀ x : E,
          (a j : E) * f ((b j : E) * f.symm x) = g ((c j : E) * g.symm x)) := by
  unfold HasPropM
  rfl

/-- Explicit characterization of `HasPropM`. -/
@[simp, grind =]
theorem hasPropM_iff {m : ℕ} {f g : E ≃ₗ[F] E} :
    HasPropM m f g ↔
      ∃ a b c : Fin m → Eˣ, Function.Injective a ∧ Function.Injective b ∧ Function.Injective c ∧
        ∀ j : Fin m, ∀ x : E,
          (a j : E) * f ((b j : E) * f.symm x) = g ((c j : E) * g.symm x) := by
  rw [hasPropM_def]

/-- An `F`-linear endomorphism `f : E →ₗ[F] E` is a *monomial* `F`-linearized endomorphism if it
has the form `x ↦ c * x ^ (Nat.card F ^ r)` for some `c : E` and `r : ℕ`. -/
def IsMonomialEndo (f : E →ₗ[F] E) : Prop :=
  ∃ (c : E) (r : ℕ), ∀ x : E, f x = c * x ^ (Nat.card F ^ r)

/-- Definitional unfolding of `IsMonomialEndo`. -/
theorem isMonomialEndo_def (f : E →ₗ[F] E) :
    IsMonomialEndo (F := F) f =
      (∃ (c : E) (r : ℕ), ∀ x : E, f x = c * x ^ (Nat.card F ^ r)) := by
  unfold IsMonomialEndo
  rfl

/-- Explicit characterization of `IsMonomialEndo`. -/
@[simp, grind =]
theorem isMonomialEndo_iff {f : E →ₗ[F] E} :
    IsMonomialEndo (F := F) f ↔ ∃ (c : E) (r : ℕ), ∀ x : E, f x = c * x ^ (Nat.card F ^ r) := by
  rw [isMonomialEndo_def]

end StandardFormAndMaps

section MaxLinearMDSLength

/-- `maxLinearMDSLength F k` (`n_q(k)`): the supremum of lengths `n` for which a `k`-dimensional
linear MDS code over `F` exists. -/
def maxLinearMDSLength (F : Type*) [Field F] [DecidableEq F] (k : ℕ) : ℕ :=
  sSup {n : ℕ | ∃ C : TauCeti.LinearCode F (Fin n),
    TauCeti.IsMDS C ∧ Module.finrank F C = k}

/-- Definitional unfolding of `maxLinearMDSLength`. -/
theorem maxLinearMDSLength_def (F : Type*) [Field F] [DecidableEq F] (k : ℕ) :
    maxLinearMDSLength F k =
      sSup {n : ℕ | ∃ C : TauCeti.LinearCode F (Fin n),
        TauCeti.IsMDS C ∧ Module.finrank F C = k} := by
  unfold maxLinearMDSLength
  rfl

end MaxLinearMDSLength

end Papers.arxiv_2209_09767
