module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Brandenburg, "A simple proof of the
   fundamental theorem of Galois theory", arXiv:2211.07508, https://arxiv.org/abs/2211.07508.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_07508.Normal
public import Papers.arxiv_2211_07508.SubgroupClassification
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic

import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Normal.Basic

/-!
# Fundamental Theorem of Galois Theory (`arXiv:2211.07508`, Section 7)

Formalizes Section 7 (*Fundamental theorem of Galois theory*) of Martin Brandenburg, *A simple
proof of the fundamental theorem of Galois theory* (`arXiv:2211.07508`) directly on Mathlib's
canonical carriers (`IsGalois`, `IntermediateField`, `Subgroup (L ≃ₐ[K] L)`,
`IntermediateField.fixingSubgroup`, `IntermediateField.fixedField`, `Normal`, `Subgroup.Normal`,
`Module.finrank`, `Subgroup.index`, and quotient groups), proving every theorem strictly through
Brandenburg's proof chain.

## Main declarations

- `Papers.«arxiv-2211.07508».IsGaloisExt`, `Papers.«arxiv-2211.07508».isGaloisExt_iff_isGalois`:
  normal separable algebraic extensions and equivalence with Mathlib's `IsGalois K L`.
- `Papers.«arxiv-2211.07508».isGalois_intermediateField_top`: for a Galois extension `L / K` and
  an intermediate field `E`, `L / E` is Galois.
- `Papers.«arxiv-2211.07508».finite_galoisGroup`,
  `Papers.«arxiv-2211.07508».natCard_galoisGroup_eq_finrank`: for a finite Galois extension
  `L / K`, `L ≃ₐ[K] L` is finite of order `[L : K]`.
- `Papers.«arxiv-2211.07508».galoisCorrespondence`, `Papers.«arxiv-2211.07508».galoisOrderIso`,
  `Papers.«arxiv-2211.07508».finrank_eq_index_fixingSubgroup`,
  `Papers.«arxiv-2211.07508».fixingSubgroup_inf`, `Papers.«arxiv-2211.07508».fixingSubgroup_sup`,
  `Papers.«arxiv-2211.07508».fixedField_inf`, `Papers.«arxiv-2211.07508».fixedField_sup`,
  `Papers.«arxiv-2211.07508».normalRestrictionHom`,
  `Papers.«arxiv-2211.07508».normal_intermediateField_iff_fixingSubgroup_normal`,
  `Papers.«arxiv-2211.07508».quotientFixingSubgroupMulEquiv`,
  `Papers.«arxiv-2211.07508».normalIntermediateFieldEquivNormalSubgroup`,
  `Papers.«arxiv-2211.07508».fundamental_theorem_of_galois_theory`: all six parts of the
  Fundamental Theorem of Galois Theory for finite Galois extensions.

## Source correspondence

- `proof-galois-theorem.tex` (`arXiv:2211.07508v2`):
  - Section 7 definition of Galois extension: `IsGaloisExt`, `isGaloisExt_iff_isGalois`.
  - `\label{galoissup}`: `isGalois_intermediateField_top`.
  - `\label{order}`: `finite_galoisGroup`, `natCard_galoisGroup_eq_finrank`.
  - `\label{fundamental}` (`\label{correspondence}`, parts (1)–(6)):
    - Part (1): `fixedField_fixingSubgroup_of_isGalois`, `fixingSubgroup_fixedField_of_isGalois`,
      `galoisCorrespondence`.
    - Part (2): `fixingSubgroup_antitone_of_le`, `fixedField_antitone_of_le`, `galoisOrderIso`.
    - Part (3): `finrank_eq_index_fixingSubgroup`.
    - Part (4): `fixingSubgroup_inf`, `fixingSubgroup_sup`, `fixedField_inf`, `fixedField_sup`.
    - Part (5): `normalRestrictionHom`, `normal_intermediateField_iff_fixingSubgroup_normal`,
      `isGalois_intermediateField_of_normal`, `quotientFixingSubgroupMulEquiv`.
    - Part (6): `normalIntermediateFieldEquivNormalSubgroup`.
    - Combined statement: `fundamental_theorem_of_galois_theory`.
-/

public section

namespace Papers.arxiv_2211_07508

open Polynomial Module
open scoped IntermediateField

section GaloisDefinition

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- A Galois extension (following Brandenburg's definitions) is a field extension `L / K` that is
both normal (in the transitive right-action sense) and separable (in the simple-root sense), hence
also algebraic. -/
def IsGaloisExt : Prop :=
  IsTransitiveNormal K L ∧ IsSimpleRootSeparable K L

theorem isGaloisExt_def :
    IsGaloisExt K L ↔ IsTransitiveNormal K L ∧ IsSimpleRootSeparable K L := by
  rfl

variable {K L}

/-- Equivalence between `IsGaloisExt K L` and Mathlib's canonical `IsGalois K L`. -/
@[simp]
theorem isGaloisExt_iff_isGalois : IsGaloisExt K L ↔ IsGalois K L := by
  rw [isGaloisExt_def, isGalois_iff, isTransitiveNormal_iff_normal,
    isSimpleRootSeparable_iff_algebra_isSeparable, and_comm]

/-- For a Galois extension `L / K` and any intermediate field `E`, the top extension `L / E` is
Galois (derived from the tower lemmas for normality and separability). -/
theorem isGalois_intermediateField_top [hG : IsGalois K L] (E : IntermediateField K L) :
    IsGalois E L := by
  have ⟨hN, hS⟩ := isGaloisExt_iff_isGalois.mpr hG
  exact isGaloisExt_iff_isGalois.mp
    ⟨isTransitiveNormal_tower_top hN, isSimpleRootSeparable_tower_top hS⟩

end GaloisDefinition

section Order

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

/-- For a finite Galois extension `L / K`, the automorphism group `L ≃ₐ[K] L` is finite. -/
theorem finite_galoisGroup [FiniteDimensional K L] [hG : IsGalois K L] :
    Finite (L ≃ₐ[K] L) := by
  have hN : IsTransitiveNormal K L := (isGaloisExt_iff_isGalois.mpr hG).1
  have _ : Algebra.IsAlgebraic K L := (isTransitiveNormal_def K L |>.mp hN).1
  obtain ⟨σ⟩ := nonempty_algHom_algebraicClosure K L
  have _ : Finite (L →ₐ[K] AlgebraicClosure K) :=
    finite_algHom_of_finiteDimensional K L (AlgebraicClosure K)
  exact Finite.of_equiv _ (algEquivEquivAlgHomAlgebraicClosure hN σ).symm

/-- For a finite Galois extension `L / K`, the Galois group `L ≃ₐ[K] L` has order `[L : K]`,
proved directly from the normality bijection `Aut_K(L) ≃ Hom_K(L, AlgebraicClosure K)` and the
separable homomorphism count `#Hom_K(L, AlgebraicClosure K) = [L : K]`. -/
theorem natCard_galoisGroup_eq_finrank [FiniteDimensional K L] [hG : IsGalois K L] :
    Nat.card (L ≃ₐ[K] L) = Module.finrank K L := by
  have hN : IsTransitiveNormal K L := (isGaloisExt_iff_isGalois.mpr hG).1
  have _ : Algebra.IsAlgebraic K L := (isTransitiveNormal_def K L |>.mp hN).1
  obtain ⟨σ⟩ := nonempty_algHom_algebraicClosure K L
  rw [Nat.card_congr (algEquivEquivAlgHomAlgebraicClosure hN σ)]
  exact natCard_algHom_algebraicClosure_eq_finrank K L

end Order

section Antitone

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Part (2a): `E ↦ E.fixingSubgroup` reverses inclusions. -/
theorem fixingSubgroup_antitone_of_le {E E' : IntermediateField K L} (h : E ≤ E') :
    E'.fixingSubgroup ≤ E.fixingSubgroup :=
  fun σ hσ ↦ (IntermediateField.mem_fixingSubgroup_iff E σ).mpr fun a ha ↦
    (IntermediateField.mem_fixingSubgroup_iff E' σ).mp hσ a (h ha)

/-- Part (2b): `H ↦ IntermediateField.fixedField H` reverses inclusions. -/
theorem fixedField_antitone_of_le {H H' : Subgroup (L ≃ₐ[K] L)} (h : H ≤ H') :
    IntermediateField.fixedField H' ≤ IntermediateField.fixedField H :=
  fun a ha ↦ (IntermediateField.mem_fixedField_iff H a).mpr fun σ hσ ↦
    (IntermediateField.mem_fixedField_iff H' a).mp ha σ (h hσ)

end Antitone

section GaloisGeneral

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [hG : IsGalois K L]

/-- For every intermediate field `E` of a Galois extension `L / K`,
`IntermediateField.fixedField E.fixingSubgroup = E`. -/
theorem fixedField_fixingSubgroup_of_isGalois (E : IntermediateField K L) :
    IntermediateField.fixedField E.fixingSubgroup = E :=
  fixedField_fixingSubgroup_eq (isGaloisExt_iff_isGalois.mpr hG).1 E

/-- Every normal intermediate field `E` of a Galois extension `L / K` is itself Galois over `K`. -/
theorem isGalois_intermediateField_of_normal (E : IntermediateField K L) [Normal K E] :
    IsGalois K E :=
  isGalois_iff.mpr ⟨algebra_isSeparable_tower_bot (L := L), inferInstance⟩

/-- For a normal intermediate field `E` of a Galois extension `L / K`, every `φ : L ≃ₐ[K] L`
preserves `E`, proved via embedding into `AlgebraicClosure K`. -/
private lemma map_mem_of_normal (E : IntermediateField K L) [hNE : Normal K E]
    (φ : L ≃ₐ[K] L) {x : L} (hx : x ∈ E) : φ x ∈ E := by
  have hNE_tr : IsTransitiveNormal K E := isTransitiveNormal_iff_normal.mpr hNE
  have hNL_tr : IsTransitiveNormal K L := (isGaloisExt_iff_isGalois.mpr hG).1
  have _ : Algebra.IsAlgebraic K L := (isTransitiveNormal_def K L |>.mp hNL_tr).1
  obtain ⟨σ⟩ := nonempty_algHom_algebraicClosure K L
  let σE : E →ₐ[K] AlgebraicClosure K := σ.comp E.val
  let τE : E →ₐ[K] AlgebraicClosure K := (σ.comp φ.toAlgHom).comp E.val
  obtain ⟨ψ, hψ⟩ := (isTransitiveNormal_def K E |>.mp hNE_tr).2.2 σE τE
  have heq : σ (φ x) = σ (ψ ⟨x, hx⟩ : L) := AlgHom.congr_fun hψ ⟨x, hx⟩
  have hφx : φ x = (ψ ⟨x, hx⟩ : L) := σ.injective heq
  exact hφx ▸ (ψ ⟨x, hx⟩).2

/-- Restriction group homomorphism `Aut_K(L) →* Aut_K(E)` for a normal intermediate field `E` of
a Galois extension `L / K`. -/
noncomputable def normalRestrictionHom (E : IntermediateField K L) [Normal K E] :
    (L ≃ₐ[K] L) →* (E ≃ₐ[K] E) where
  toFun φ :=
    { toFun := fun x ↦ ⟨φ x, map_mem_of_normal E φ x.2⟩
      invFun := fun x ↦ ⟨φ.symm x, map_mem_of_normal E φ.symm x.2⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun x ↦ Subtype.ext (φ.apply_symm_apply x.1)
      map_mul' := fun x y ↦ Subtype.ext (map_mul φ x.1 y.1)
      map_add' := fun x y ↦ Subtype.ext (map_add φ x.1 y.1)
      commutes' := fun k ↦ Subtype.ext (φ.commutes k) }
  map_one' := AlgEquiv.ext fun _ ↦ Subtype.ext rfl
  map_mul' _ _ := AlgEquiv.ext fun _ ↦ Subtype.ext rfl

@[simp]
theorem normalRestrictionHom_apply (E : IntermediateField K L) [Normal K E] (φ : L ≃ₐ[K] L)
    (x : E) : (normalRestrictionHom E φ x : L) = φ x := by
  rfl

/-- Surjectivity of `normalRestrictionHom E`, proved by extending `σ|_E ∘ ψ` from `E` to `L`
into `AlgebraicClosure K` and using normality of `L / K`. -/
theorem normalRestrictionHom_surjective (E : IntermediateField K L) [Normal K E] :
    Function.Surjective (normalRestrictionHom E) := by
  intro ψ
  have hNL_tr : IsTransitiveNormal K L := (isGaloisExt_iff_isGalois.mpr hG).1
  have _ : Algebra.IsAlgebraic K L := (isTransitiveNormal_def K L |>.mp hNL_tr).1
  obtain ⟨σ⟩ := nonempty_algHom_algebraicClosure K L
  let f : E →ₐ[K] AlgebraicClosure K := (σ.comp E.val).comp ψ.toAlgHom
  obtain ⟨τ, hτ⟩ := exists_algHom_extension_of_isAlgClosed f
  obtain ⟨φ, hφ⟩ := (isTransitiveNormal_def K L |>.mp hNL_tr).2.2 σ τ
  refine ⟨φ, AlgEquiv.ext fun x ↦ Subtype.ext (σ.injective ?_)⟩
  have h1 : τ x = σ (φ x) := AlgHom.congr_fun hφ x.1
  have h2 : τ x = σ (ψ x : L) := AlgHom.congr_fun hτ x
  rw [normalRestrictionHom_apply]
  exact h1.symm.trans h2

/-- The kernel of `normalRestrictionHom E` is `E.fixingSubgroup`. -/
theorem normalRestrictionHom_ker (E : IntermediateField K L) [Normal K E] :
    (normalRestrictionHom E).ker = E.fixingSubgroup := by
  ext φ
  rw [MonoidHom.mem_ker, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hker a ha
    have h1 := AlgEquiv.congr_fun hker ⟨a, ha⟩
    exact congrArg Subtype.val h1
  · intro hfix
    refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
    exact hfix x.1 x.2

/-- If `H` is a normal subgroup of `L ≃ₐ[K] L`, then `IntermediateField.fixedField H` is a normal
extension of `K`, proved via conjugation in `AlgebraicClosure K`. -/
theorem normal_fixedField_of_normal_subgroup {H : Subgroup (L ≃ₐ[K] L)} [hHN : H.Normal] :
    Normal K (IntermediateField.fixedField H) := by
  have hNL_tr : IsTransitiveNormal K L := (isGaloisExt_iff_isGalois.mpr hG).1
  have _ : Algebra.IsAlgebraic K L := (isTransitiveNormal_def K L |>.mp hNL_tr).1
  have _ : Algebra.IsAlgebraic K (IntermediateField.fixedField H) := by
    refine ⟨fun x ↦ ?_⟩
    have hxL : IsIntegral K (x : L) := Algebra.IsIntegral.isIntegral (x : L)
    exact (isIntegral_algebraMap_iff.mp hxL).isAlgebraic
  rw [← isTransitiveNormal_iff_normal, isTransitiveNormal_iff_range_subset]
  rintro τ σ _ ⟨a, rfl⟩
  obtain ⟨σ', hσ'⟩ := exists_algHom_extension_of_isAlgClosed σ
  obtain ⟨τ', hτ'⟩ := exists_algHom_extension_of_isAlgClosed τ
  obtain ⟨φ, hφ⟩ := (isTransitiveNormal_def K L |>.mp hNL_tr).2.2 τ' σ'
  have hφ_mem : φ a.1 ∈ IntermediateField.fixedField H := by
    rw [IntermediateField.mem_fixedField_iff]
    intro ψ hψ
    have hconj : φ⁻¹ * ψ * φ ∈ H := by
      simpa [inv_inv] using hHN.conj_mem ψ hψ φ⁻¹
    have hfix : (φ⁻¹ * ψ * φ) a.1 = a.1 :=
      (IntermediateField.mem_fixedField_iff H a.1).mp a.2 (φ⁻¹ * ψ * φ) hconj
    have hstep : φ.symm (ψ (φ a.1)) = a.1 := hfix
    have := congrArg φ hstep
    simpa [AlgEquiv.apply_symm_apply] using this
  refine ⟨⟨φ a.1, hφ_mem⟩, ?_⟩
  have h1 : τ ⟨φ a.1, hφ_mem⟩ = τ' (φ a.1) :=
    (AlgHom.congr_fun hτ' ⟨φ a.1, hφ_mem⟩).symm
  have h2 : σ' a.1 = τ' (φ a.1) := AlgHom.congr_fun hφ a.1
  have h3 : σ' a.1 = σ a := AlgHom.congr_fun hσ' a
  exact h1.trans (h2.symm.trans h3)

/-- An intermediate field `E` of a Galois extension `L / K` is normal over `K` if and only if
`E.fixingSubgroup` is a normal subgroup of `L ≃ₐ[K] L`. -/
theorem normal_intermediateField_iff_fixingSubgroup_normal (E : IntermediateField K L) :
    Normal K E ↔ E.fixingSubgroup.Normal := by
  constructor
  · intro hNE
    rw [← normalRestrictionHom_ker E]
    exact MonoidHom.normal_ker (normalRestrictionHom E)
  · intro hHN
    have hN_ff : Normal K (IntermediateField.fixedField E.fixingSubgroup) :=
      normal_fixedField_of_normal_subgroup
    have hEq : IntermediateField.fixedField E.fixingSubgroup = E :=
      fixedField_fixingSubgroup_of_isGalois E
    exact Normal.of_algEquiv (IntermediateField.equivOfEq hEq)

/-- When `E.fixingSubgroup` is a normal subgroup of `L ≃ₐ[K] L` (equivalently `Normal K E`), the
quotient group `(L ≃ₐ[K] L) ⧸ E.fixingSubgroup` is canonically isomorphic to `E ≃ₐ[K] E`. -/
noncomputable def quotientFixingSubgroupMulEquiv (E : IntermediateField K L)
    [hHN : E.fixingSubgroup.Normal] :
    ((L ≃ₐ[K] L) ⧸ E.fixingSubgroup) ≃* (E ≃ₐ[K] E) :=
  let _ : Normal K E := (normal_intermediateField_iff_fixingSubgroup_normal E).mpr hHN
  (QuotientGroup.quotientMulEquivOfEq (normalRestrictionHom_ker E).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective (normalRestrictionHom E)
      (normalRestrictionHom_surjective E))

@[simp]
theorem quotientFixingSubgroupMulEquiv_mk (E : IntermediateField K L)
    [hHN : E.fixingSubgroup.Normal] (φ : L ≃ₐ[K] L) (x : E) :
    (quotientFixingSubgroupMulEquiv E (QuotientGroup.mk φ) x : L) = φ x := by
  let _ : Normal K E := (normal_intermediateField_iff_fixingSubgroup_normal E).mpr hHN
  rfl

end GaloisGeneral

section FundamentalTheorem

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
  [hG : IsGalois K L]

/-- For every subgroup `H ≤ (L ≃ₐ[K] L)` of a finite Galois extension `L / K`,
`(IntermediateField.fixedField H).fixingSubgroup = H`, proved by finiteness of `L ≃ₐ[K] L` and
subgroup classification via subfield finite-union avoidance. -/
theorem fixingSubgroup_fixedField_of_isGalois (H : Subgroup (L ≃ₐ[K] L)) :
    (IntermediateField.fixedField H).fixingSubgroup = H := by
  have _ : Finite (L ≃ₐ[K] L) := by
    have _ : Finite (L →ₐ[K] L) := finite_algHom_of_finiteDimensional K L L
    exact Finite.of_equiv _ algEquivEquivAlgHom.symm
  exact fixingSubgroup_fixedField_of_finite H

/-- The mutually inverse bijections `E ↦ E.fixingSubgroup` and
`H ↦ IntermediateField.fixedField H` between intermediate fields of a finite Galois extension
`L / K` and subgroups of `L ≃ₐ[K] L`. -/
noncomputable def galoisCorrespondence : IntermediateField K L ≃ Subgroup (L ≃ₐ[K] L) where
  toFun := IntermediateField.fixingSubgroup
  invFun := IntermediateField.fixedField
  left_inv := fixedField_fixingSubgroup_of_isGalois
  right_inv := fixingSubgroup_fixedField_of_isGalois

@[simp]
theorem galoisCorrespondence_apply (E : IntermediateField K L) :
    galoisCorrespondence E = E.fixingSubgroup := by
  rfl

@[simp]
theorem galoisCorrespondence_symm_apply (H : Subgroup (L ≃ₐ[K] L)) :
    galoisCorrespondence.symm H = IntermediateField.fixedField H := by
  rfl

/-- The Galois correspondence as an anti-isomorphism of partial orders
`IntermediateField K L ≃o (Subgroup (L ≃ₐ[K] L))ᵒᵈ`. -/
noncomputable def galoisOrderIso :
    IntermediateField K L ≃o (Subgroup (L ≃ₐ[K] L))ᵒᵈ where
  toEquiv := galoisCorrespondence.trans OrderDual.toDual
  map_rel_iff' {E₁ E₂} := by
    constructor
    · intro h
      have hle : E₂.fixingSubgroup ≤ E₁.fixingSubgroup := h
      have hff := fixedField_antitone_of_le hle
      rwa [fixedField_fixingSubgroup_of_isGalois, fixedField_fixingSubgroup_of_isGalois] at hff
    · intro h
      exact fixingSubgroup_antitone_of_le h

@[simp]
theorem galoisOrderIso_apply (E : IntermediateField K L) :
    galoisOrderIso E = OrderDual.toDual E.fixingSubgroup := by
  rfl

@[simp]
theorem galoisOrderIso_symm_apply (H : (Subgroup (L ≃ₐ[K] L))ᵒᵈ) :
    galoisOrderIso.symm H = IntermediateField.fixedField (OrderDual.ofDual H) := by
  rfl

/-- The degree `[E : K]` of an intermediate field of a finite Galois extension `L / K` equals the
subgroup index `[Aut_K(L) : Aut_E(L)]`. -/
theorem finrank_eq_index_fixingSubgroup (E : IntermediateField K L) :
    Module.finrank K E = E.fixingSubgroup.index := by
  have _ : FiniteDimensional E L := Module.Finite.of_restrictScalars_finite K E L
  have _ : IsGalois E L := isGalois_intermediateField_top E
  have hord_K : Nat.card (L ≃ₐ[K] L) = Module.finrank K L :=
    natCard_galoisGroup_eq_finrank K L
  have hord_E : Nat.card E.fixingSubgroup = Module.finrank E L := by
    rw [Nat.card_congr (IntermediateField.fixingSubgroupEquiv E).toEquiv]
    exact natCard_galoisGroup_eq_finrank E L
  have hlagrange : E.fixingSubgroup.index * Nat.card E.fixingSubgroup = Nat.card (L ≃ₐ[K] L) :=
    Subgroup.index_mul_card E.fixingSubgroup
  have htower : Module.finrank K E * Module.finrank E L = Module.finrank K L :=
    Module.finrank_mul_finrank K E L
  have hpos : 0 < Module.finrank E L := Module.finrank_pos
  have heq : Module.finrank K E * Module.finrank E L =
      E.fixingSubgroup.index * Module.finrank E L := by
    rw [htower, ← hord_K, ← hlagrange, hord_E]
  exact Nat.eq_of_mul_eq_mul_right hpos heq

/-- `Aut_{E ∩ E'}(L) = ⟨Aut_E(L), Aut_{E'}(L)⟩` via the order anti-isomorphism. -/
theorem fixingSubgroup_inf (E E' : IntermediateField K L) :
    (E ⊓ E').fixingSubgroup = E.fixingSubgroup ⊔ E'.fixingSubgroup :=
  congrArg OrderDual.ofDual (galoisOrderIso.map_inf E E')

/-- `Aut_{E ⊔ E'}(L) = Aut_E(L) ∩ Aut_{E'}(L)` via the order anti-isomorphism. -/
theorem fixingSubgroup_sup (E E' : IntermediateField K L) :
    (E ⊔ E').fixingSubgroup = E.fixingSubgroup ⊓ E'.fixingSubgroup :=
  congrArg OrderDual.ofDual (galoisOrderIso.map_sup E E')

/-- `L^{H ∩ H'} = L^H ⊔ L^{H'}` via the order anti-isomorphism. -/
theorem fixedField_inf (H H' : Subgroup (L ≃ₐ[K] L)) :
    IntermediateField.fixedField (H ⊓ H') =
      IntermediateField.fixedField H ⊔ IntermediateField.fixedField H' :=
  galoisOrderIso.symm.map_sup (OrderDual.toDual H) (OrderDual.toDual H')

/-- `L^{⟨H, H'⟩} = L^H ∩ L^{H'}` via the order anti-isomorphism. -/
theorem fixedField_sup (H H' : Subgroup (L ≃ₐ[K] L)) :
    IntermediateField.fixedField (H ⊔ H') =
      IntermediateField.fixedField H ⊓ IntermediateField.fixedField H' :=
  galoisOrderIso.symm.map_inf (OrderDual.toDual H) (OrderDual.toDual H')

/-- The Galois correspondence restricts to a bijection between normal intermediate fields of
`L / K` and normal subgroups of `L ≃ₐ[K] L`. -/
noncomputable def normalIntermediateFieldEquivNormalSubgroup :
    {E : IntermediateField K L // Normal K E} ≃ {H : Subgroup (L ≃ₐ[K] L) // H.Normal} where
  toFun E := ⟨E.1.fixingSubgroup,
    (normal_intermediateField_iff_fixingSubgroup_normal E.1).mp E.2⟩
  invFun H := ⟨IntermediateField.fixedField H.1,
    @normal_fixedField_of_normal_subgroup _ _ _ _ _ _ H.1 H.2⟩
  left_inv E := Subtype.ext (fixedField_fixingSubgroup_of_isGalois E.1)
  right_inv H := Subtype.ext (fixingSubgroup_fixedField_of_isGalois H.1)

@[simp]
theorem normalIntermediateFieldEquivNormalSubgroup_apply
    (E : {E : IntermediateField K L // Normal K E}) :
    (normalIntermediateFieldEquivNormalSubgroup (K := K) (L := L) E).1 = E.1.fixingSubgroup := by
  rfl

@[simp]
theorem normalIntermediateFieldEquivNormalSubgroup_symm_apply
    (H : {H : Subgroup (L ≃ₐ[K] L) // H.Normal}) :
    ((normalIntermediateFieldEquivNormalSubgroup (K := K) (L := L)).symm H).1 =
      IntermediateField.fixedField H.1 := by
  rfl

/-- Combined statement of all six parts of the Fundamental Theorem of Galois Theory for a finite
Galois extension `L / K`. -/
theorem fundamental_theorem_of_galois_theory :
    ((∀ E : IntermediateField K L, IntermediateField.fixedField E.fixingSubgroup = E) ∧
      ∀ H : Subgroup (L ≃ₐ[K] L), (IntermediateField.fixedField H).fixingSubgroup = H) ∧
    ((∀ E E' : IntermediateField K L, E ≤ E' → E'.fixingSubgroup ≤ E.fixingSubgroup) ∧
      ∀ H H' : Subgroup (L ≃ₐ[K] L), H ≤ H' →
        IntermediateField.fixedField H' ≤ IntermediateField.fixedField H) ∧
    (∀ E : IntermediateField K L, Module.finrank K E = E.fixingSubgroup.index) ∧
    ((∀ E E' : IntermediateField K L,
        (E ⊓ E').fixingSubgroup = E.fixingSubgroup ⊔ E'.fixingSubgroup ∧
        (E ⊔ E').fixingSubgroup = E.fixingSubgroup ⊓ E'.fixingSubgroup) ∧
      ∀ H H' : Subgroup (L ≃ₐ[K] L),
        IntermediateField.fixedField (H ⊓ H') =
          IntermediateField.fixedField H ⊔ IntermediateField.fixedField H' ∧
        IntermediateField.fixedField (H ⊔ H') =
          IntermediateField.fixedField H ⊓ IntermediateField.fixedField H') ∧
    (∀ E : IntermediateField K L,
      (Normal K E ↔ E.fixingSubgroup.Normal) ∧
      (∀ [E.fixingSubgroup.Normal],
        IsGalois K E ∧ Nonempty (((L ≃ₐ[K] L) ⧸ E.fixingSubgroup) ≃* (E ≃ₐ[K] E)))) ∧
    (∃ e : {E : IntermediateField K L // Normal K E} ≃ {H : Subgroup (L ≃ₐ[K] L) // H.Normal},
      (∀ E, (e E).1 = E.1.fixingSubgroup) ∧
      (∀ H, (e.symm H).1 = IntermediateField.fixedField H.1)) := by
  refine ⟨⟨fixedField_fixingSubgroup_of_isGalois, fixingSubgroup_fixedField_of_isGalois⟩,
    ⟨fun _ _ h ↦ fixingSubgroup_antitone_of_le h, fun _ _ h ↦ fixedField_antitone_of_le h⟩,
    finrank_eq_index_fixingSubgroup,
    ⟨fun E E' ↦ ⟨fixingSubgroup_inf E E', fixingSubgroup_sup E E'⟩,
      fun H H' ↦ ⟨fixedField_inf H H', fixedField_sup H H'⟩⟩,
    fun E ↦ ⟨normal_intermediateField_iff_fixingSubgroup_normal E, ?_⟩,
    ⟨normalIntermediateFieldEquivNormalSubgroup, fun _ ↦ rfl, fun _ ↦ rfl⟩⟩
  intro hHN
  let _ : Normal K E := (normal_intermediateField_iff_fixingSubgroup_normal E).mpr hHN
  exact ⟨isGalois_intermediateField_of_normal E, ⟨quotientFixingSubgroupMulEquiv E⟩⟩

end FundamentalTheorem

end Papers.arxiv_2211_07508
