module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andy R. Magid, "The Complete Picard Vessiot
   Closure", arXiv:2203.00705 (arXiv:2203.00705v1), https://arxiv.org/abs/2203.00705. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2203_00705.PicardVessiotFoundations

/-!
# Iterated and Locally Iterated Picard--Vessiot Extensions

Iterated Picard--Vessiot (IPV) towers, locally iterated Picard--Vessiot (LIPV) extensions,
compositum closure properties, and normal LIPV extensions for the complete Picard--Vessiot closure,
formalized in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2203.00705».IsPVSubfieldStep`,
  `Papers.«arxiv-2203.00705».IsPicardVessiotSubfield`,
  `Papers.«arxiv-2203.00705».isPicardVessiotExt_of_diffAlgEquiv`,
  `Papers.«arxiv-2203.00705».isPVStep_sup_baseChange`,
  `Papers.«arxiv-2203.00705».isPVStep_sup`: Picard--Vessiot subfield steps, isomorphism transport,
  base-change compositum closure, and binary compositum closure.
- `Papers.«arxiv-2203.00705».IsIPVDefiningTower`, `Papers.«arxiv-2203.00705».IsIPV`,
  `Papers.«arxiv-2203.00705».IsIPVSubfield`, `Papers.«arxiv-2203.00705».IsIPV.hasNoNewConstants`,
  `Papers.«arxiv-2203.00705».IsIPV.fg`, `Papers.«arxiv-2203.00705».isIPVSubfield_sup`,
  `Papers.«arxiv-2203.00705».isIPVSubfield_finset_sup`: iterated Picard--Vessiot towers, no-new-
  constants and finite generation, and finite compositum closure.
- `Papers.«arxiv-2203.00705».IsLIPV`, `Papers.«arxiv-2203.00705».IsLIPVSubfield`,
  `Papers.«arxiv-2203.00705».IsLIPV.hasNoNewConstants`,
  `Papers.«arxiv-2203.00705».isLIPVSubfield_sSup`,
  `Papers.«arxiv-2203.00705».isLIPVSubfield_iSup`,
  `Papers.«arxiv-2203.00705».isLIPVSubfield_sup`: locally iterated Picard--Vessiot extensions and
  arbitrary compositum closure.
- `Papers.«arxiv-2203.00705».IsNormalLIPV`,
  `Papers.«arxiv-2203.00705».IsPicardVessiotExt.isNormalLIPV`: normal locally iterated
  Picard--Vessiot extensions.

## Source correspondence

Corresponds to Andy R. Magid, *The Complete Picard Vessiot Closure* (`arXiv:2203.00705v1`),
Section 5 (`\label{S:intchar}`):
- Definition 2 (`\label{D:IPV}`): `IsIPVDefiningTower`, `IsIPV`, `IsIPVSubfield`,
  `IsIPV.hasNoNewConstants`, `IsIPV.fg`, `isIPVSubfield_of_isPVSubfieldStep`.
- Definition 3 (`\label{D:LIPV}`): `IsLIPV`, `IsLIPVSubfield`, `IsLIPV.hasNoNewConstants`,
  `IsIPV.isLIPV`.
- Lemma 2 (`\label{L:compIPV}`): `isIPVSubfield_sup`, `isIPVSubfield_finset_sup`,
  `isLIPVSubfield_sSup`, `isLIPVSubfield_iSup`, `isLIPVSubfield_sup`.
- Definition 4 (`\label{D:NormalLIPV}`): `IsNormalLIPV`, `IsPicardVessiotExt.isNormalLIPV`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Matrix Polynomial IntermediateField

namespace Papers.arxiv_2203_00705

/-! ### Section 3: PV subfield steps, IPV towers, LIPV extensions, composita, and normal LIPV -/

section SubfieldStepsAndIPV

/-- Predicate asserting that `M ≤ N` are differential intermediate fields of `(K, D_K)` over `F`
and `N` is a scalar Picard--Vessiot extension of `M` under the restricted derivations. -/
def IsPVSubfieldStep {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D_K : Derivation ℤ K K) (M N : IntermediateField F K) : Prop :=
  ∃ (hMN : M ≤ N) (hM : M.IsDifferentialIntermediateField D_K)
    (hN : N.IsDifferentialIntermediateField D_K),
    let _ : Algebra M N := (IntermediateField.inclusion hMN).toRingHom.toAlgebra
    IsPicardVessiotExt hM.restrictDerivation hN.restrictDerivation

/-- Definitional formula for `IsPVSubfieldStep`. -/
theorem isPVSubfieldStep_def {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D_K : Derivation ℤ K K) (M N : IntermediateField F K) :
    IsPVSubfieldStep D_K M N =
      ∃ (hMN : M ≤ N) (hM : M.IsDifferentialIntermediateField D_K)
        (hN : N.IsDifferentialIntermediateField D_K),
        let _ : Algebra M N := (IntermediateField.inclusion hMN).toRingHom.toAlgebra
        IsPicardVessiotExt hM.restrictDerivation hN.restrictDerivation := rfl

/-- Unfolding characterization of `IsPVSubfieldStep`. -/
@[grind =]
theorem isPVSubfieldStep_iff {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D_K : Derivation ℤ K K} {M N : IntermediateField F K} :
    IsPVSubfieldStep D_K M N ↔
      ∃ (hMN : M ≤ N) (hM : M.IsDifferentialIntermediateField D_K)
        (hN : N.IsDifferentialIntermediateField D_K),
        let _ : Algebra M N := (IntermediateField.inclusion hMN).toRingHom.toAlgebra
        IsPicardVessiotExt hM.restrictDerivation hN.restrictDerivation := Iff.rfl

/-- Predicate asserting that `M : IntermediateField F K` is a Picard--Vessiot subfield over
`(F, D_F)`, i.e., `⊥ ≤ M` is a Picard--Vessiot subfield step inside `(K, D_K)`. -/
def IsPicardVessiotSubfield {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D_F : Derivation ℤ F F) (D_K : Derivation ℤ K K) (M : IntermediateField F K) : Prop :=
  IsDiffExtension D_F D_K ∧ IsPVSubfieldStep D_K ⊥ M

/-- Definitional formula for `IsPicardVessiotSubfield`. -/
theorem isPicardVessiotSubfield_def {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D_F : Derivation ℤ F F) (D_K : Derivation ℤ K K) (M : IntermediateField F K) :
    IsPicardVessiotSubfield D_F D_K M = (IsDiffExtension D_F D_K ∧ IsPVSubfieldStep D_K ⊥ M) :=
  rfl

/-- Unfolding characterization of `IsPicardVessiotSubfield`. -/
@[grind =]
theorem isPicardVessiotSubfield_iff {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} {D_K : Derivation ℤ K K} {M : IntermediateField F K} :
    IsPicardVessiotSubfield D_F D_K M ↔ IsDiffExtension D_F D_K ∧ IsPVSubfieldStep D_K ⊥ M :=
  Iff.rfl

/-- Every differential field `(F, D_F)` is a Picard--Vessiot extension of itself (via the order-`0`
operator). -/
theorem IsPicardVessiotExt.refl {F : Type*} [Field F] (D_F : Derivation ℤ F F) :
    IsPicardVessiotExt D_F D_F := by
  refine ⟨0, Fin.elim0, IsDiffExtension.refl D_F, hasNoNewConstants_refl D_F, ?_, ?_⟩
  · rw [hasFullSolutionSet_iff, solutionSpace_zero_eq_bot D_F Fin.elim0, finrank_bot]
  · rw [eq_top_iff]
    intro x _
    exact (diffAdjoin F D_F _).algebraMap_mem x

/-- Transport of `IsPicardVessiotExt` along compatible differential field ring equivalences
`eF : F₁ ≃+* F₂` and `eE : E₁ ≃+* E₂`. -/
private theorem isPicardVessiotExt_of_ringEquiv {F₁ F₂ E₁ E₂ : Type*}
    [Field F₁] [Field F₂] [Field E₁] [Field E₂] [Algebra F₁ E₁] [Algebra F₂ E₂]
    {D_F₁ : Derivation ℤ F₁ F₁} {D_F₂ : Derivation ℤ F₂ F₂}
    {D_E₁ : Derivation ℤ E₁ E₁} {D_E₂ : Derivation ℤ E₂ E₂}
    (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (heF : ∀ x : F₁, eF (D_F₁ x) = D_F₂ (eF x))
    (heE : ∀ y : E₁, eE (D_E₁ y) = D_E₂ (eE y))
    (hcomm : ∀ f : F₁, eE (algebraMap F₁ E₁ f) = algebraMap F₂ E₂ (eF f))
    (hPV : IsPicardVessiotExt D_F₁ D_E₁) :
    IsPicardVessiotExt D_F₂ D_E₂ := by
  obtain ⟨n, a, ha⟩ := hPV
  refine ⟨n, eF ∘ a, (isPicardVessiotExtFor_iff_companion (eF ∘ a)).mpr ?_⟩
  obtain ⟨Z, h_ext, hZ, hgen, h_nnc⟩ := (isPicardVessiotExtFor_iff_companion a).mp ha
  let Z₂ : Matrix.GeneralLinearGroup (Fin n) E₂ := Matrix.GeneralLinearGroup.map eE.toRingHom Z
  refine ⟨Z₂, fun f₂ => ?_, ?_, ?_, fun c hc => ?_⟩
  · have h1 := hcomm (eF.symm f₂)
    rw [eF.apply_symm_apply] at h1
    rw [← h1, ← heE, h_ext, hcomm, heF, eF.apply_symm_apply]
  · rw [Derivation.isFundamentalMatrix_iff, Derivation.isMatrixSolution_iff] at hZ ⊢
    ext i j
    simp only [Z₂, Matrix.map_apply, Matrix.GeneralLinearGroup.map_apply,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, Matrix.mul_apply]
    rw [← heE]
    have hij := congrArg eE (congrFun (congrFun hZ i) j)
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul] at hij
    rw [hij]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    have hcomp : (Derivation.diffCompanion (-(eF ∘ a))) i k =
        eF (Derivation.diffCompanion (-a) i k) := by
      by_cases hi : i.val + 1 < n
      · simp only [Derivation.diffCompanion_apply_of_lt _ k hi]
        split_ifs <;> simp
      · simp [Derivation.diffCompanion_apply_of_not_lt _ k hi]
    rw [hcomp, hcomm]
  · let L₂ := IntermediateField.adjoin F₂
      (Set.range fun ij : Fin n × Fin n => (Z₂ : Matrix (Fin n) (Fin n) E₂) ij.1 ij.2)
    let L₁ : IntermediateField F₁ E₁ :=
      { carrier := {x : E₁ | eE x ∈ L₂}
        zero_mem' := by change eE 0 ∈ L₂; rw [map_zero]; exact L₂.zero_mem
        one_mem' := by change eE 1 ∈ L₂; rw [map_one]; exact L₂.one_mem
        add_mem' := fun {u v} hu hv => by
          change eE (u + v) ∈ L₂; rw [map_add]; exact L₂.add_mem hu hv
        mul_mem' := fun {u v} hu hv => by
          change eE (u * v) ∈ L₂; rw [map_mul]; exact L₂.mul_mem hu hv
        inv_mem' := fun {u} hu => by
          change eE u⁻¹ ∈ L₂; rw [map_inv₀]; exact L₂.inv_mem hu
        algebraMap_mem' := fun f => by
          change eE (algebraMap F₁ E₁ f) ∈ L₂; rw [hcomm]; exact L₂.algebraMap_mem (eF f) }
    have hL₁_top : IntermediateField.adjoin F₁
        (Set.range fun ij : Fin n × Fin n => (Z : Matrix (Fin n) (Fin n) E₁) ij.1 ij.2) ≤ L₁ := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨⟨i, j⟩, rfl⟩
      exact IntermediateField.subset_adjoin F₂ _ ⟨(i, j), rfl⟩
    rw [hgen, top_le_iff] at hL₁_top
    rw [eq_top_iff]
    intro y _
    have hy : eE.symm y ∈ L₁ := hL₁_top ▸ IntermediateField.mem_top
    change eE (eE.symm y) ∈ L₂ at hy
    rwa [eE.apply_symm_apply] at hy
  · have hc₁ : eE.symm c ∈ D_E₁.constantSubring := by
      rw [Derivation.mem_constantSubring_iff]
      apply eE.injective
      rw [heE, eE.apply_symm_apply, map_zero, Derivation.mem_constantSubring_iff.mp hc]
    obtain ⟨c₀, hc₀, hc₀_eq⟩ := h_nnc (eE.symm c) hc₁
    refine ⟨eF c₀, ?_, ?_⟩
    · rw [Derivation.mem_constantSubfield_iff, ← heF,
        Derivation.mem_constantSubfield_iff.mp hc₀, map_zero]
    · rw [← hcomm, hc₀_eq, eE.apply_symm_apply]

/-- Transport of `IsPicardVessiotExt` along a differential `F`-algebra isomorphism. -/
theorem isPicardVessiotExt_of_diffAlgEquiv {F E₁ E₂ : Type*} [Field F] [Field E₁] [Field E₂]
    [Algebra F E₁] [Algebra F E₂] {D_F : Derivation ℤ F F}
    {D₁ : Derivation ℤ E₁ E₁} {D₂ : Derivation ℤ E₂ E₂}
    (e : E₁ ≃ₐ[F] E₂) (he : Derivation.IsDifferentialAlgEquiv D₁ D₂ e)
    (hPV : IsPicardVessiotExt D_F D₁) :
    IsPicardVessiotExt D_F D₂ :=
  isPicardVessiotExt_of_ringEquiv (RingEquiv.refl F) e.toRingEquiv
    (fun _ => rfl) he (fun f => e.commutes f) hPV

/-- Reflexivity of `IsPVSubfieldStep` for any differential intermediate field `M`. -/
theorem IsPVSubfieldStep.refl {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D_K : Derivation ℤ K K} {M : IntermediateField F K}
    (hM : M.IsDifferentialIntermediateField D_K) :
    IsPVSubfieldStep D_K M M := by
  refine ⟨le_rfl, hM, hM, ?_⟩
  let _ : Algebra M M := (IntermediateField.inclusion (le_refl M)).toRingHom.toAlgebra
  exact @isPicardVessiotExt_of_ringEquiv M M M M _ _ _ _ (Algebra.id M) _
    hM.restrictDerivation hM.restrictDerivation hM.restrictDerivation hM.restrictDerivation
    (RingEquiv.refl M) (RingEquiv.refl M) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (IsPicardVessiotExt.refl hM.restrictDerivation)

/-- **Base-Change Compositum Closure of Picard--Vessiot Steps**: inside a differential extension
`(K, D_K)` of `(F, D_F)` with no new constants (over characteristic zero with algebraically closed
constant field), if `N₁ ≤ N₂` is a Picard--Vessiot subfield step and `M` is a differential
intermediate field, then `M ⊔ N₁ ≤ M ⊔ N₂` is a Picard--Vessiot subfield step. -/
theorem isPVStep_sup_baseChange {F K : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield] {D_K : Derivation ℤ K K}
    (h_ext : IsDiffExtension D_F D_K) (h_nnc : Derivation.HasNoNewConstants D_F D_K)
    {M N₁ N₂ : IntermediateField F K} (hM : M.IsDifferentialIntermediateField D_K)
    (hstep : IsPVSubfieldStep D_K N₁ N₂) :
    IsPVSubfieldStep D_K (M ⊔ N₁) (M ⊔ N₂) := by
  obtain ⟨hN₁₂, hN₁, hN₂, hPV⟩ := hstep
  have hMN₁ : (M ⊔ N₁).IsDifferentialIntermediateField D_K :=
    isDifferentialIntermediateField_sup hM hN₁
  have hMN₂ : (M ⊔ N₂).IsDifferentialIntermediateField D_K :=
    isDifferentialIntermediateField_sup hM hN₂
  have hle : M ⊔ N₁ ≤ M ⊔ N₂ := sup_le_sup_left hN₁₂ M
  refine ⟨hle, hMN₁, hMN₂, ?_⟩
  let _ : Algebra N₁ N₂ := (IntermediateField.inclusion hN₁₂).toRingHom.toAlgebra
  let _ : Algebra (M ⊔ N₁ : IntermediateField F K) (M ⊔ N₂ : IntermediateField F K) :=
    (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have hCharN₁ : CharZero N₁ := charZero_of_injective_algebraMap (algebraMap F N₁).injective
  have hCharMN₁ : CharZero (M ⊔ N₁ : IntermediateField F K) :=
    charZero_of_injective_algebraMap (algebraMap F (M ⊔ N₁ : IntermediateField F K)).injective
  have hN₁_nnc : Derivation.HasNoNewConstants D_F hN₁.restrictDerivation :=
    (hasNoNewConstants_of_tower (isDiffExtension_restrictDerivation_left h_ext hN₁)
      (isDiffExtension_restrictDerivation_right hN₁) h_nnc).1
  have hMN₁_nnc : Derivation.HasNoNewConstants D_F hMN₁.restrictDerivation :=
    (hasNoNewConstants_of_tower (isDiffExtension_restrictDerivation_left h_ext hMN₁)
      (isDiffExtension_restrictDerivation_right hMN₁) h_nnc).1
  have hMN₂_nnc : Derivation.HasNoNewConstants D_F hMN₂.restrictDerivation :=
    (hasNoNewConstants_of_tower (isDiffExtension_restrictDerivation_left h_ext hMN₂)
      (isDiffExtension_restrictDerivation_right hMN₂) h_nnc).1
  have hstep_nnc :
      Derivation.HasNoNewConstants hMN₁.restrictDerivation hMN₂.restrictDerivation := by
    have htower :
        IsScalarTower F (M ⊔ N₁ : IntermediateField F K) (M ⊔ N₂ : IntermediateField F K) :=
      IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact (hasNoNewConstants_of_tower (isDiffExtension_restrictDerivation_left h_ext hMN₁)
      (isDiffExtension_restrictDerivation_of_le hle hMN₁ hMN₂) hMN₂_nnc).2
  have : IsAlgClosed hN₁.restrictDerivation.constantSubfield :=
    isAlgClosed_constantSubfield_of_hasNoNewConstants
      (isDiffExtension_restrictDerivation_left h_ext hN₁) hN₁_nnc
  have : IsAlgClosed hMN₁.restrictDerivation.constantSubfield :=
    isAlgClosed_constantSubfield_of_hasNoNewConstants
      (isDiffExtension_restrictDerivation_left h_ext hMN₁) hMN₁_nnc
  obtain ⟨n, A, Z, _, hZ, hgen, _⟩ := isPicardVessiotExt_iff_exists_matrix.mp hPV
  let incN₁ : N₁ →ₐ[F] (M ⊔ N₁ : IntermediateField F K) :=
    IntermediateField.inclusion (le_sup_right : N₁ ≤ M ⊔ N₁)
  let incN₂ : N₂ →ₐ[F] (M ⊔ N₂ : IntermediateField F K) :=
    IntermediateField.inclusion (le_sup_right : N₂ ≤ M ⊔ N₂)
  let A' : Matrix (Fin n) (Fin n) (M ⊔ N₁ : IntermediateField F K) := A.map incN₁.toRingHom
  let Z' : Matrix.GeneralLinearGroup (Fin n) (M ⊔ N₂ : IntermediateField F K) :=
    Matrix.GeneralLinearGroup.map incN₂.toRingHom Z
  refine isPicardVessiotExt_iff_exists_matrix.mpr ⟨n, A', Z',
    isDiffExtension_restrictDerivation_of_le hle hMN₁ hMN₂, ?_, ?_, hstep_nnc⟩
  · rw [Derivation.isFundamentalMatrix_iff, Derivation.isMatrixSolution_iff] at hZ ⊢
    refine Matrix.ext fun i j => Subtype.ext ?_
    have h0 := congrArg Subtype.val (congrFun (congrFun hZ i) j)
    simp only [Matrix.map_apply, Matrix.mul_apply, IntermediateField.coe_sum,
      MulMemClass.coe_mul] at h0
    change D_K ((Z : Matrix (Fin n) (Fin n) N₂) i j).1 = _
    simp only [Z', A', Matrix.mul_apply, Matrix.map_apply, IntermediateField.coe_sum,
      MulMemClass.coe_mul]
    exact h0
  · let P₂ : IntermediateField F K := M ⊔ N₂
    let L := IntermediateField.adjoin (M ⊔ N₁ : IntermediateField F K)
      (Set.range fun ij : Fin n × Fin n => (Z' : Matrix (Fin n) (Fin n) P₂) ij.1 ij.2)
    let L_K : IntermediateField F K :=
      { carrier := {x : K | ∃ hx : x ∈ P₂, (⟨x, hx⟩ : P₂) ∈ L}
        zero_mem' := ⟨P₂.zero_mem, L.zero_mem⟩
        one_mem' := ⟨P₂.one_mem, L.one_mem⟩
        add_mem' := fun {_ _} ⟨hx, hxL⟩ ⟨hy, hyL⟩ => ⟨P₂.add_mem hx hy, L.add_mem hxL hyL⟩
        mul_mem' := fun {_ _} ⟨hx, hxL⟩ ⟨hy, hyL⟩ => ⟨P₂.mul_mem hx hy, L.mul_mem hxL hyL⟩
        inv_mem' := fun {_} ⟨hx, hxL⟩ => ⟨P₂.inv_mem hx, L.inv_mem hxL⟩
        algebraMap_mem' := fun f =>
          ⟨P₂.algebraMap_mem f,
            L.algebraMap_mem (algebraMap F (M ⊔ N₁ : IntermediateField F K) f)⟩ }
    have hM_le : M ≤ L_K := fun x hx =>
      ⟨(le_sup_left : M ≤ M ⊔ N₂) hx,
        L.algebraMap_mem ⟨x, (le_sup_left : M ≤ M ⊔ N₁) hx⟩⟩
    have hN₂_le : N₂ ≤ L_K := by
      let LN₂ : IntermediateField N₁ N₂ :=
        { carrier := {y : N₂ | y.1 ∈ L_K}
          zero_mem' := L_K.zero_mem
          one_mem' := L_K.one_mem
          add_mem' := fun {_ _} hx hy => L_K.add_mem hx hy
          mul_mem' := fun {_ _} hx hy => L_K.mul_mem hx hy
          inv_mem' := fun {_} hx => L_K.inv_mem hx
          algebraMap_mem' := fun y =>
            ⟨(le_sup_right : N₂ ≤ M ⊔ N₂) (hN₁₂ y.2),
              L.algebraMap_mem ⟨y.1, (le_sup_right : N₁ ≤ M ⊔ N₁) y.2⟩⟩ }
      have hLN₂_top : IntermediateField.adjoin N₁
          (Set.range fun ij : Fin n × Fin n =>
            (Z : Matrix (Fin n) (Fin n) N₂) ij.1 ij.2) ≤ LN₂ := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨⟨i, j⟩, rfl⟩
        exact ⟨(le_sup_right : N₂ ≤ M ⊔ N₂) ((Z : Matrix (Fin n) (Fin n) N₂) i j).2,
          IntermediateField.subset_adjoin _ _ ⟨(i, j), rfl⟩⟩
      rw [hgen, top_le_iff] at hLN₂_top
      intro x hx
      have hx' : (⟨x, hx⟩ : N₂) ∈ LN₂ := hLN₂_top ▸ IntermediateField.mem_top
      exact hx'
    have hsup_le : M ⊔ N₂ ≤ L_K := sup_le hM_le hN₂_le
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    obtain ⟨_, hxL⟩ := hsup_le hx
    exact hxL

/-- **Compositum of Two Picard--Vessiot Steps over a Common Subfield**: inside a no-new-constants
differential extension `(K, D_K)` of `(F, D_F)` (over characteristic zero with algebraically closed
constant field), if `M ≤ N₁` and `M ≤ N₂` are Picard--Vessiot subfield steps, then `M ≤ N₁ ⊔ N₂`
is a Picard--Vessiot subfield step! -/
theorem isPVStep_sup {F K : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield] {D_K : Derivation ℤ K K}
    (h_ext : IsDiffExtension D_F D_K) (h_nnc : Derivation.HasNoNewConstants D_F D_K)
    {M N₁ N₂ : IntermediateField F K}
    (hstep₁ : IsPVSubfieldStep D_K M N₁) (hstep₂ : IsPVSubfieldStep D_K M N₂) :
    IsPVSubfieldStep D_K M (N₁ ⊔ N₂) := by
  obtain ⟨hMN₁, hM, hN₁, hPV₁⟩ := hstep₁
  obtain ⟨hMN₂, _, hN₂, hPV₂⟩ := hstep₂
  have hN₁₂ : (N₁ ⊔ N₂).IsDifferentialIntermediateField D_K :=
    isDifferentialIntermediateField_sup hN₁ hN₂
  have hle : M ≤ N₁ ⊔ N₂ := hMN₁.trans le_sup_left
  refine ⟨hle, hM, hN₁₂, ?_⟩
  let P₁₂ : IntermediateField F K := N₁ ⊔ N₂
  let _ : Algebra M N₁ := (IntermediateField.inclusion hMN₁).toRingHom.toAlgebra
  let _ : Algebra M N₂ := (IntermediateField.inclusion hMN₂).toRingHom.toAlgebra
  let _ : Algebra M P₁₂ := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have hCharM : CharZero M := charZero_of_injective_algebraMap (algebraMap F M).injective
  have hM_nnc : Derivation.HasNoNewConstants D_F hM.restrictDerivation :=
    (hasNoNewConstants_of_tower (isDiffExtension_restrictDerivation_left h_ext hM)
      (isDiffExtension_restrictDerivation_right hM) h_nnc).1
  have hN₁₂_nnc : Derivation.HasNoNewConstants D_F hN₁₂.restrictDerivation :=
    (hasNoNewConstants_of_tower (isDiffExtension_restrictDerivation_left h_ext hN₁₂)
      (isDiffExtension_restrictDerivation_right hN₁₂) h_nnc).1
  have hstep_nnc : Derivation.HasNoNewConstants hM.restrictDerivation hN₁₂.restrictDerivation := by
    have htower : IsScalarTower F M P₁₂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact (hasNoNewConstants_of_tower (isDiffExtension_restrictDerivation_left h_ext hM)
      (isDiffExtension_restrictDerivation_of_le hle hM hN₁₂) hN₁₂_nnc).2
  have : IsAlgClosed hM.restrictDerivation.constantSubfield :=
    isAlgClosed_constantSubfield_of_hasNoNewConstants
      (isDiffExtension_restrictDerivation_left h_ext hM) hM_nnc
  obtain ⟨n₁, A₁, Z₁, _, hZ₁, hgen₁, _⟩ := isPicardVessiotExt_iff_exists_matrix.mp hPV₁
  obtain ⟨n₂, A₂, Z₂, _, hZ₂, hgen₂, _⟩ := isPicardVessiotExt_iff_exists_matrix.mp hPV₂
  let eSum : Fin n₁ ⊕ Fin n₂ ≃ Fin (n₁ + n₂) := finSumFinEquiv
  let A_sum : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) M := Matrix.fromBlocks A₁ 0 0 A₂
  let A : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) M := Matrix.reindex eSum eSum A_sum
  let inc₁ : N₁ →+* P₁₂ := (IntermediateField.inclusion (le_sup_left : N₁ ≤ N₁ ⊔ N₂)).toRingHom
  let inc₂ : N₂ →+* P₁₂ := (IntermediateField.inclusion (le_sup_right : N₂ ≤ N₁ ⊔ N₂)).toRingHom
  let Z_blk : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) P₁₂ :=
    Matrix.fromBlocks ((Z₁ : Matrix (Fin n₁) (Fin n₁) N₁).map inc₁) 0 0
      ((Z₂ : Matrix (Fin n₂) (Fin n₂) N₂).map inc₂)
  let Z_blk_inv : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) P₁₂ :=
    Matrix.fromBlocks ((↑Z₁⁻¹ : Matrix (Fin n₁) (Fin n₁) N₁).map inc₁) 0 0
      ((↑Z₂⁻¹ : Matrix (Fin n₂) (Fin n₂) N₂).map inc₂)
  have hmul₁ : Z_blk * Z_blk_inv = 1 := by
    have hm1 : ((Z₁ : Matrix (Fin n₁) (Fin n₁) N₁) * (↑Z₁⁻¹ : Matrix (Fin n₁) (Fin n₁) N₁)).map
        inc₁ = 1 := by
      rw [Units.mul_inv, Matrix.map_one inc₁ (map_zero inc₁) (map_one inc₁)]
    have hm2 : ((Z₂ : Matrix (Fin n₂) (Fin n₂) N₂) * (↑Z₂⁻¹ : Matrix (Fin n₂) (Fin n₂) N₂)).map
        inc₂ = 1 := by
      rw [Units.mul_inv, Matrix.map_one inc₂ (map_zero inc₂) (map_one inc₂)]
    simp only [Z_blk, Z_blk_inv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, ← Matrix.map_mul, hm1, hm2, Matrix.fromBlocks_one]
  have hmul₂ : Z_blk_inv * Z_blk = 1 := by
    have hm1 : ((↑Z₁⁻¹ : Matrix (Fin n₁) (Fin n₁) N₁) * (Z₁ : Matrix (Fin n₁) (Fin n₁) N₁)).map
        inc₁ = 1 := by
      rw [Units.inv_mul, Matrix.map_one inc₁ (map_zero inc₁) (map_one inc₁)]
    have hm2 : ((↑Z₂⁻¹ : Matrix (Fin n₂) (Fin n₂) N₂) * (Z₂ : Matrix (Fin n₂) (Fin n₂) N₂)).map
        inc₂ = 1 := by
      rw [Units.inv_mul, Matrix.map_one inc₂ (map_zero inc₂) (map_one inc₂)]
    simp only [Z_blk, Z_blk_inv, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
      add_zero, zero_add, ← Matrix.map_mul, hm1, hm2, Matrix.fromBlocks_one]
  let Z₀ : Matrix.GeneralLinearGroup (Fin n₁ ⊕ Fin n₂) P₁₂ := ⟨Z_blk, Z_blk_inv, hmul₁, hmul₂⟩
  let Z : Matrix.GeneralLinearGroup (Fin (n₁ + n₂)) P₁₂ := eSum.reindexGL _ Z₀
  refine isPicardVessiotExt_iff_exists_matrix.mpr ⟨n₁ + n₂, A, Z,
    isDiffExtension_restrictDerivation_of_le hle hM hN₁₂, ?_, ?_, hstep_nnc⟩
  · rw [Derivation.isFundamentalMatrix_iff, Derivation.isMatrixSolution_iff] at hZ₁ hZ₂ ⊢
    refine Matrix.ext fun i j => Subtype.ext ?_
    have hlhs : ((((Z : Matrix _ _ P₁₂).map hN₁₂.restrictDerivation i j : P₁₂) : K)) =
        D_K (Z_blk (eSum.symm i) (eSum.symm j)).1 := by
      simp only [Z, Equiv.coe_reindexGL, Matrix.map_apply, Matrix.submatrix_apply]
      rfl
    have hrhs :
        ((((A.map (algebraMap M P₁₂) *
          (Z : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) P₁₂)) i j : P₁₂) : K)) =
        ∑ l : Fin n₁ ⊕ Fin n₂,
          ((algebraMap M P₁₂ (A_sum (eSum.symm i) l) * Z_blk l (eSum.symm j) : P₁₂) : K) := by
      simp only [A, Z, Z₀, Equiv.coe_reindexGL, Matrix.reindex_apply, Matrix.submatrix_apply,
        Matrix.map_apply, Matrix.mul_apply, IntermediateField.coe_sum]
      exact eSum.symm.sum_comp (fun l : Fin n₁ ⊕ Fin n₂ =>
        ((algebraMap M P₁₂ (A_sum (eSum.symm i) l) * Z_blk l (eSum.symm j) : P₁₂) : K))
    rw [hlhs, hrhs]
    rcases hp : eSum.symm i with i₁ | i₂ <;> rcases hq : eSum.symm j with j₁ | j₂
    · have h0 := congrArg Subtype.val (congrFun (congrFun hZ₁ i₁) j₁)
      simp only [Matrix.map_apply, Matrix.mul_apply, IntermediateField.coe_sum,
        MulMemClass.coe_mul] at h0
      simp only [Z_blk, A_sum, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.map_apply, Matrix.zero_apply,
        mul_zero, MulMemClass.coe_mul, ZeroMemClass.coe_zero, Finset.sum_const_zero,
        add_zero]
      exact h0
    · simp [Z_blk, A_sum, Fintype.sum_sum_type]
    · simp [Z_blk, A_sum, Fintype.sum_sum_type]
    · have h0 := congrArg Subtype.val (congrFun (congrFun hZ₂ i₂) j₂)
      simp only [Matrix.map_apply, Matrix.mul_apply, IntermediateField.coe_sum,
        MulMemClass.coe_mul] at h0
      simp only [Z_blk, A_sum, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₂,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.map_apply, Matrix.zero_apply,
        mul_zero, MulMemClass.coe_mul, ZeroMemClass.coe_zero, Finset.sum_const_zero,
        zero_add]
      exact h0
  · let L := IntermediateField.adjoin M
      (Set.range fun ij : Fin (n₁ + n₂) × Fin (n₁ + n₂) =>
        (Z : Matrix (Fin (n₁ + n₂)) (Fin (n₁ + n₂)) P₁₂) ij.1 ij.2)
    let L_K : IntermediateField F K :=
      { carrier := {x : K | ∃ hx : x ∈ P₁₂, (⟨x, hx⟩ : P₁₂) ∈ L}
        zero_mem' := ⟨P₁₂.zero_mem, L.zero_mem⟩
        one_mem' := ⟨P₁₂.one_mem, L.one_mem⟩
        add_mem' := fun {_ _} ⟨hx, hxL⟩ ⟨hy, hyL⟩ => ⟨P₁₂.add_mem hx hy, L.add_mem hxL hyL⟩
        mul_mem' := fun {_ _} ⟨hx, hxL⟩ ⟨hy, hyL⟩ => ⟨P₁₂.mul_mem hx hy, L.mul_mem hxL hyL⟩
        inv_mem' := fun {_} ⟨hx, hxL⟩ => ⟨P₁₂.inv_mem hx, L.inv_mem hxL⟩
        algebraMap_mem' := fun f =>
          ⟨P₁₂.algebraMap_mem f, L.algebraMap_mem (algebraMap F M f)⟩ }
    have hN₁_le : N₁ ≤ L_K := by
      let LN₁ : IntermediateField M N₁ :=
        { carrier := {y : N₁ | y.1 ∈ L_K}
          zero_mem' := L_K.zero_mem
          one_mem' := L_K.one_mem
          add_mem' := fun {_ _} hx hy => L_K.add_mem hx hy
          mul_mem' := fun {_ _} hx hy => L_K.mul_mem hx hy
          inv_mem' := fun {_} hx => L_K.inv_mem hx
          algebraMap_mem' := fun m => ⟨hle m.2, L.algebraMap_mem m⟩ }
      have htop : IntermediateField.adjoin M
          (Set.range fun ij : Fin n₁ × Fin n₁ =>
            (Z₁ : Matrix (Fin n₁) (Fin n₁) N₁) ij.1 ij.2) ≤ LN₁ := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨⟨i, j⟩, rfl⟩
        refine ⟨(le_sup_left : N₁ ≤ N₁ ⊔ N₂) ((Z₁ : Matrix (Fin n₁) (Fin n₁) N₁) i j).2,
          IntermediateField.subset_adjoin M _ ⟨(eSum (Sum.inl i), eSum (Sum.inl j)), ?_⟩⟩
        apply Subtype.ext
        simp [Z, Z₀, Z_blk, inc₁]
      rw [hgen₁, top_le_iff] at htop
      intro x hx
      have hx' : (⟨x, hx⟩ : N₁) ∈ LN₁ := htop ▸ IntermediateField.mem_top
      exact hx'
    have hN₂_le : N₂ ≤ L_K := by
      let LN₂ : IntermediateField M N₂ :=
        { carrier := {y : N₂ | y.1 ∈ L_K}
          zero_mem' := L_K.zero_mem
          one_mem' := L_K.one_mem
          add_mem' := fun {_ _} hx hy => L_K.add_mem hx hy
          mul_mem' := fun {_ _} hx hy => L_K.mul_mem hx hy
          inv_mem' := fun {_} hx => L_K.inv_mem hx
          algebraMap_mem' := fun m => ⟨hle m.2, L.algebraMap_mem m⟩ }
      have htop : IntermediateField.adjoin M
          (Set.range fun ij : Fin n₂ × Fin n₂ =>
            (Z₂ : Matrix (Fin n₂) (Fin n₂) N₂) ij.1 ij.2) ≤ LN₂ := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨⟨i, j⟩, rfl⟩
        refine ⟨(le_sup_right : N₂ ≤ N₁ ⊔ N₂) ((Z₂ : Matrix (Fin n₂) (Fin n₂) N₂) i j).2,
          IntermediateField.subset_adjoin M _ ⟨(eSum (Sum.inr i), eSum (Sum.inr j)), ?_⟩⟩
        apply Subtype.ext
        simp [Z, Z₀, Z_blk, inc₂]
      rw [hgen₂, top_le_iff] at htop
      intro x hx
      have hx' : (⟨x, hx⟩ : N₂) ∈ LN₂ := htop ▸ IntermediateField.mem_top
      exact hx'
    have hsup_le : N₁ ⊔ N₂ ≤ L_K := sup_le hN₁_le hN₂_le
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    obtain ⟨_, hxL⟩ := hsup_le hx
    exact hxL

/-- **Defining Tower for Iterated Picard--Vessiot Extensions**: a chain `T : Fin (n + 1) →
IntermediateField F E` from `⊥` to `⊤` in which each consecutive step `T i.castSucc ≤ T i.succ`
is a Picard--Vessiot subfield step. -/
def IsIPVDefiningTower {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E)
    (n : ℕ) (T : Fin (n + 1) → IntermediateField F E) : Prop :=
  IsDiffExtension D_F D_E ∧ T 0 = ⊥ ∧ T (Fin.last n) = ⊤ ∧
    ∀ i : Fin n, IsPVSubfieldStep D_E (T i.castSucc) (T i.succ)

/-- Definitional formula for `IsIPVDefiningTower`. -/
theorem isIPVDefiningTower_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E)
    (n : ℕ) (T : Fin (n + 1) → IntermediateField F E) :
    IsIPVDefiningTower D_F D_E n T =
      (IsDiffExtension D_F D_E ∧ T 0 = ⊥ ∧ T (Fin.last n) = ⊤ ∧
        ∀ i : Fin n, IsPVSubfieldStep D_E (T i.castSucc) (T i.succ)) := rfl

/-- Unfolding characterization of `IsIPVDefiningTower`. -/
@[grind =]
theorem isIPVDefiningTower_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E}
    {n : ℕ} {T : Fin (n + 1) → IntermediateField F E} :
    IsIPVDefiningTower D_F D_E n T ↔
      IsDiffExtension D_F D_E ∧ T 0 = ⊥ ∧ T (Fin.last n) = ⊤ ∧
        ∀ i : Fin n, IsPVSubfieldStep D_E (T i.castSucc) (T i.succ) := Iff.rfl

/-- **Iterated Picard--Vessiot (IPV) Extension**: `(E, D_E)` is an iterated Picard--Vessiot
extension of `(F, D_F)` if `D_E` extends `D_F` and admits an `IsIPVDefiningTower`. -/
def IsIPV {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E) : Prop :=
  IsDiffExtension D_F D_E ∧
    ∃ (n : ℕ) (T : Fin (n + 1) → IntermediateField F E), IsIPVDefiningTower D_F D_E n T

/-- Definitional formula for `IsIPV`. -/
theorem isIPV_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E) :
    IsIPV D_F D_E =
      (IsDiffExtension D_F D_E ∧
        ∃ (n : ℕ) (T : Fin (n + 1) → IntermediateField F E), IsIPVDefiningTower D_F D_E n T) :=
  rfl

/-- Unfolding characterization of `IsIPV`. -/
@[grind =]
theorem isIPV_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} :
    IsIPV D_F D_E ↔
      IsDiffExtension D_F D_E ∧
        ∃ (n : ℕ) (T : Fin (n + 1) → IntermediateField F E), IsIPVDefiningTower D_F D_E n T :=
  Iff.rfl

/-- Predicate asserting that `M : IntermediateField F K` is a differential intermediate field that
is an iterated Picard--Vessiot extension of `(F, D_F)`. -/
def IsIPVSubfield {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D_F : Derivation ℤ F F) (D_K : Derivation ℤ K K) (M : IntermediateField F K) : Prop :=
  ∃ hM : M.IsDifferentialIntermediateField D_K, IsIPV D_F hM.restrictDerivation

/-- Definitional formula for `IsIPVSubfield`. -/
theorem isIPVSubfield_def {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D_F : Derivation ℤ F F) (D_K : Derivation ℤ K K) (M : IntermediateField F K) :
    IsIPVSubfield D_F D_K M =
      ∃ hM : M.IsDifferentialIntermediateField D_K, IsIPV D_F hM.restrictDerivation := rfl

/-- Unfolding characterization of `IsIPVSubfield`. -/
@[grind =]
theorem isIPVSubfield_iff {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} {D_K : Derivation ℤ K K} {M : IntermediateField F K} :
    IsIPVSubfield D_F D_K M ↔
      ∃ hM : M.IsDifferentialIntermediateField D_K, IsIPV D_F hM.restrictDerivation := Iff.rfl

/-- Every iterated Picard--Vessiot extension introduces no new constants over `(F, D_F)`. -/
theorem IsIPV.hasNoNewConstants {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} (hIPV : IsIPV D_F D_E) :
    Derivation.HasNoNewConstants D_F D_E := by
  obtain ⟨h_ext, n, T, _, hT0, hTlast, hsteps⟩ := hIPV
  have hk : ∀ (k : ℕ) (hk : k ≤ n),
      ∃ hTk : (T ⟨k, Nat.lt_succ_of_le hk⟩).IsDifferentialIntermediateField D_E,
        Derivation.HasNoNewConstants D_F hTk.restrictDerivation := by
    intro k hk
    induction k with
    | zero =>
      have h0 : (T 0).IsDifferentialIntermediateField D_E := by
        rw [hT0]; exact IntermediateField.isDifferentialIntermediateField_bot h_ext
      refine ⟨h0, fun c hc => ?_⟩
      have hc' : c.1 ∈ (⊥ : IntermediateField F E) := hT0 ▸ c.2
      obtain ⟨f, hf⟩ := IntermediateField.mem_bot.mp hc'
      refine ⟨f, ?_, Subtype.ext hf⟩
      rw [Derivation.mem_constantSubfield_iff]
      apply (algebraMap F E).injective
      rw [← h_ext f, hf, map_zero]
      exact congrArg Subtype.val (Derivation.mem_constantSubring_iff.mp hc)
    | succ k ih =>
      let idx : Fin n := ⟨k, hk⟩
      have hprev : ∃ hTk : (T idx.castSucc).IsDifferentialIntermediateField D_E,
          Derivation.HasNoNewConstants D_F hTk.restrictDerivation :=
        ih (Nat.le_of_succ_le hk)
      obtain ⟨hprev_diff, ih_nnc⟩ := hprev
      obtain ⟨hle, hM, hN, hPV⟩ := hsteps idx
      let algStep : Algebra (T idx.castSucc) (T idx.succ) :=
        (IntermediateField.inclusion hle).toRingHom.toAlgebra
      have htower : @IsScalarTower F (T idx.castSucc) (T idx.succ) _ algStep.toSMul _ :=
        @IsScalarTower.of_algebraMap_eq F (T idx.castSucc) (T idx.succ) _ _ _ _ algStep _
          fun _ => rfl
      obtain ⟨_, _, _, hstep_nnc, _, _⟩ := hPV
      exact ⟨hN, @hasNoNewConstants_trans F (T idx.castSucc) (T idx.succ) _ _ _ _ algStep _ htower
        D_F hM.restrictDerivation hN.restrictDerivation ih_nnc hstep_nnc⟩
  obtain ⟨hTn, hTn_nnc⟩ := hk n le_rfl
  intro c hc
  have hc_top : (⟨c, hTlast.symm ▸ IntermediateField.mem_top⟩ : T (Fin.last n)) ∈
      hTn.restrictDerivation.constantSubring :=
    Derivation.mem_constantSubring_iff.mpr (Subtype.ext (Derivation.mem_constantSubring_iff.mp hc))
  obtain ⟨c₀, hc₀, hc₀_eq⟩ := hTn_nnc _ hc_top
  exact ⟨c₀, hc₀, congrArg Subtype.val hc₀_eq⟩

/-- Every iterated Picard--Vessiot extension is finitely generated as an intermediate field
over `F`. -/
theorem IsIPV.fg {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} (hIPV : IsIPV D_F D_E) :
    (⊤ : IntermediateField F E).FG := by
  obtain ⟨_, n, T, _, hT0, hTlast, hsteps⟩ := hIPV
  have hk : ∀ (k : ℕ) (hk : k ≤ n), (T ⟨k, Nat.lt_succ_of_le hk⟩).FG := by
    intro k hk
    induction k with
    | zero =>
      change (T 0).FG
      rw [hT0]
      exact IntermediateField.fg_bot
    | succ k ih =>
      classical
      let idx : Fin n := ⟨k, hk⟩
      have hprev : (T idx.castSucc).FG := ih (Nat.le_of_succ_le hk)
      obtain ⟨hle, hM, hN, hPV⟩ := hsteps idx
      let _ : Algebra (T idx.castSucc) (T idx.succ) :=
        (IntermediateField.inclusion hle).toRingHom.toAlgebra
      obtain ⟨s_step, hs_step⟩ := hPV.fg
      obtain ⟨s_prev, hs_prev⟩ := hprev
      let s_lift : Finset E := s_prev ∪ s_step.image Subtype.val
      let A_lift : IntermediateField F E := IntermediateField.adjoin F (s_lift : Set E)
      refine ⟨s_lift, le_antisymm ?_ ?_⟩
      · rw [IntermediateField.adjoin_le_iff]
        intro x hx
        rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hx₁ | hx₂
        · have hx_prev : x ∈ T idx.castSucc :=
            hs_prev ▸ IntermediateField.subset_adjoin F (s_prev : Set E) hx₁
          exact hle hx_prev
        · obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx₂
          exact y.2
      · intro x hx
        let L_sub : IntermediateField (T idx.castSucc) (T idx.succ) :=
          { carrier := {y : T idx.succ | y.1 ∈ A_lift}
            zero_mem' := A_lift.zero_mem
            one_mem' := A_lift.one_mem
            add_mem' := fun {_ _} hu hv => A_lift.add_mem hu hv
            mul_mem' := fun {_ _} hu hv => A_lift.mul_mem hu hv
            inv_mem' := fun {_} hu => A_lift.inv_mem hu
            algebraMap_mem' := fun u => by
              have hu_prev : u.1 ∈ IntermediateField.adjoin F (s_prev : Set E) :=
                (SetLike.ext_iff.mp hs_prev u.1).mpr u.2
              exact (IntermediateField.adjoin_le_iff.mpr fun z hz =>
                IntermediateField.subset_adjoin F (s_lift : Set E)
                  (Finset.mem_coe.mpr (Finset.mem_union_left _ hz))) hu_prev }
        have hL_top : IntermediateField.adjoin (T idx.castSucc) (s_step : Set (T idx.succ)) ≤
            L_sub := by
          rw [IntermediateField.adjoin_le_iff]
          intro y hy
          exact IntermediateField.subset_adjoin F (s_lift : Set E)
            (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hy)))
        rw [hs_step, top_le_iff] at hL_top
        have hx' : (⟨x, hx⟩ : T idx.succ) ∈ L_sub := hL_top ▸ IntermediateField.mem_top
        exact hx'
  rw [← hTlast]
  exact hk n le_rfl

/-- Every differential field `(F, D_F)` is an iterated Picard--Vessiot extension of itself
(`n = 0`). -/
theorem IsIPV.refl {F : Type*} [Field F] (D_F : Derivation ℤ F F) :
    IsIPV D_F D_F := by
  have htop_bot : (⊥ : IntermediateField F F) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    exact (⊥ : IntermediateField F F).algebraMap_mem x
  exact ⟨IsDiffExtension.refl D_F, 0, fun _ => ⊥, IsDiffExtension.refl D_F, rfl, htop_bot,
    fun i => Fin.elim0 i⟩

/-- Every scalar Picard--Vessiot extension is an iterated Picard--Vessiot extension (`n = 1`). -/
theorem IsPicardVessiotExt.isIPV {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} (hPV : IsPicardVessiotExt D_F D_E) :
    IsIPV D_F D_E := by
  have h_ext : IsDiffExtension D_F D_E := hPV.choose_spec.choose_spec.1
  have hbot : (⊥ : IntermediateField F E).IsDifferentialIntermediateField D_E :=
    IntermediateField.isDifferentialIntermediateField_bot h_ext
  have htop : (⊤ : IntermediateField F E).IsDifferentialIntermediateField D_E :=
    IntermediateField.isDifferentialIntermediateField_top D_E
  let T : Fin 2 → IntermediateField F E := Fin.cases ⊥ (fun _ => ⊤)
  refine ⟨h_ext, 1, T, h_ext, rfl, rfl, fun i => ?_⟩
  rcases Fin.eq_zero i with rfl
  change IsPVSubfieldStep D_E ⊥ ⊤
  refine ⟨bot_le, hbot, htop, ?_⟩
  let _ : Algebra (⊥ : IntermediateField F E) (⊤ : IntermediateField F E) :=
    (IntermediateField.inclusion (bot_le : (⊥ : IntermediateField F E) ≤ ⊤)).toRingHom.toAlgebra
  let eF : F ≃+* (⊥ : IntermediateField F E) :=
    RingEquiv.ofBijective (algebraMap F (⊥ : IntermediateField F E))
      ⟨(algebraMap F (⊥ : IntermediateField F E)).injective, fun y => by
        obtain ⟨f, hf⟩ := IntermediateField.mem_bot.mp y.2
        exact ⟨f, Subtype.ext hf⟩⟩
  let eE : E ≃+* (⊤ : IntermediateField F E) := IntermediateField.topEquiv.symm.toRingEquiv
  exact isPicardVessiotExt_of_ringEquiv eF eE
    (fun f => Subtype.ext (h_ext f).symm) (fun _ => rfl) (fun _ => rfl) hPV

private lemma isPVSubfieldStep_map_algEquiv {F E₁ E₂ : Type*} [Field F] [Field E₁] [Field E₂]
    [Algebra F E₁] [Algebra F E₂] {D₁ : Derivation ℤ E₁ E₁} {D₂ : Derivation ℤ E₂ E₂}
    (e : E₁ ≃ₐ[F] E₂) (he : Derivation.IsDifferentialAlgEquiv D₁ D₂ e)
    {M N : IntermediateField F E₁} (hstep : IsPVSubfieldStep D₁ M N) :
    IsPVSubfieldStep D₂ (M.map e.toAlgHom) (N.map e.toAlgHom) := by
  obtain ⟨hMN, hM, hN, hPV⟩ := hstep
  have hMN' : M.map e.toAlgHom ≤ N.map e.toAlgHom := IntermediateField.map_mono e.toAlgHom hMN
  have hM' : (M.map e.toAlgHom).IsDifferentialIntermediateField D₂ :=
    isDifferentialIntermediateField_map he.toAlgHom hM
  have hN' : (N.map e.toAlgHom).IsDifferentialIntermediateField D₂ :=
    isDifferentialIntermediateField_map he.toAlgHom hN
  refine ⟨hMN', hM', hN', ?_⟩
  let _ : Algebra M N := (IntermediateField.inclusion hMN).toRingHom.toAlgebra
  let _ : Algebra (M.map e.toAlgHom) (N.map e.toAlgHom) :=
    (IntermediateField.inclusion hMN').toRingHom.toAlgebra
  let eM : M ≃+* M.map e.toAlgHom := (IntermediateField.intermediateFieldMap e M).toRingEquiv
  let eN : N ≃+* N.map e.toAlgHom := (IntermediateField.intermediateFieldMap e N).toRingEquiv
  exact @isPicardVessiotExt_of_ringEquiv M (M.map e.toAlgHom) N (N.map e.toAlgHom) _ _ _ _ _ _
    hM.restrictDerivation hM'.restrictDerivation hN.restrictDerivation hN'.restrictDerivation
    eM eN (fun x => Subtype.ext (he x.1)) (fun x => Subtype.ext (he x.1)) (fun _ => rfl) hPV

/-- Transport of `IsIPV` along a differential `F`-algebra isomorphism `e : E₁ ≃ₐ[F] E₂`. -/
theorem isIPV_of_diffAlgEquiv {F E₁ E₂ : Type*} [Field F] [Field E₁] [Field E₂]
    [Algebra F E₁] [Algebra F E₂] {D_F : Derivation ℤ F F}
    {D₁ : Derivation ℤ E₁ E₁} {D₂ : Derivation ℤ E₂ E₂}
    (e : E₁ ≃ₐ[F] E₂) (he : Derivation.IsDifferentialAlgEquiv D₁ D₂ e)
    (hIPV : IsIPV D_F D₁) :
    IsIPV D_F D₂ := by
  obtain ⟨h_ext₁, n, T, _, hT0, hTlast, hsteps⟩ := hIPV
  have h_ext₂ : IsDiffExtension D_F D₂ := fun f => by
    rw [← e.commutes f, ← he, h_ext₁, e.commutes]
  refine ⟨h_ext₂, n, fun i => (T i).map e.toAlgHom, h_ext₂, ?_, ?_, fun i =>
    isPVSubfieldStep_map_algEquiv e he (hsteps i)⟩
  · change (T 0).map e.toAlgHom = ⊥
    rw [hT0]; ext y; simp [IntermediateField.mem_bot]
  · change (T (Fin.last n)).map e.toAlgHom = ⊤
    rw [hTlast, eq_top_iff]
    intro y _
    exact ⟨e.symm y, IntermediateField.mem_top, e.apply_symm_apply y⟩

/-- The bottom intermediate field `⊥ : IntermediateField F K` is an IPV subfield of any
differential extension `(K, D_K)` of `(F, D_F)`. -/
theorem isIPVSubfield_bot {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} {D_K : Derivation ℤ K K} (h_ext : IsDiffExtension D_F D_K) :
    IsIPVSubfield D_F D_K ⊥ := by
  have hbot : (⊥ : IntermediateField F K).IsDifferentialIntermediateField D_K :=
    IntermediateField.isDifferentialIntermediateField_bot h_ext
  refine ⟨hbot, ?_⟩
  let e : F ≃ₐ[F] (⊥ : IntermediateField F K) :=
    { RingEquiv.ofBijective (algebraMap F (⊥ : IntermediateField F K))
        ⟨(algebraMap F (⊥ : IntermediateField F K)).injective, fun y => by
          obtain ⟨f, hf⟩ := IntermediateField.mem_bot.mp y.2
          exact ⟨f, Subtype.ext hf⟩⟩ with
      commutes' := fun _ => rfl }
  exact isIPV_of_diffAlgEquiv e (fun f => Subtype.ext (h_ext f).symm) (IsIPV.refl D_F)

private lemma isPVSubfieldStep_lift_intermediateField {F K : Type*} [Field F] [Field K]
    [Algebra F K] {D_K : Derivation ℤ K K} {N : IntermediateField F K}
    (hN : N.IsDifferentialIntermediateField D_K)
    {A B : IntermediateField F N}
    (hstep : IsPVSubfieldStep hN.restrictDerivation A B) :
    IsPVSubfieldStep D_K (A.map N.val) (B.map N.val) := by
  obtain ⟨hAB, hA, hB, hPV⟩ := hstep
  have hAB' : A.map N.val ≤ B.map N.val := IntermediateField.map_mono N.val hAB
  have hA' : (A.map N.val).IsDifferentialIntermediateField D_K :=
    isDifferentialIntermediateField_map (fun _ => rfl) hA
  have hB' : (B.map N.val).IsDifferentialIntermediateField D_K :=
    isDifferentialIntermediateField_map (fun _ => rfl) hB
  refine ⟨hAB', hA', hB', ?_⟩
  let _ : Algebra A B := (IntermediateField.inclusion hAB).toRingHom.toAlgebra
  let _ : Algebra (A.map N.val) (B.map N.val) :=
    (IntermediateField.inclusion hAB').toRingHom.toAlgebra
  let eA : A ≃+* A.map N.val := (IntermediateField.liftAlgEquiv A).toRingEquiv
  let eB : B ≃+* B.map N.val := (IntermediateField.liftAlgEquiv B).toRingEquiv
  exact isPicardVessiotExt_of_ringEquiv eA eB (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hPV

private lemma isPVSubfieldStep_comap_intermediateField {F K : Type*} [Field F] [Field K]
    [Algebra F K] {D_K : Derivation ℤ K K} {P A B : IntermediateField F K}
    (hP : P.IsDifferentialIntermediateField D_K) (hBP : B ≤ P)
    (hstep : IsPVSubfieldStep D_K A B) :
    IsPVSubfieldStep hP.restrictDerivation (A.comap P.val) (B.comap P.val) := by
  obtain ⟨hAB, hA, hB, hPV⟩ := hstep
  have hAP : A ≤ P := hAB.trans hBP
  have hAB' : A.comap P.val ≤ B.comap P.val := fun x hx => hAB hx
  have hA' : (A.comap P.val).IsDifferentialIntermediateField hP.restrictDerivation :=
    isDifferentialIntermediateField_comap (fun _ => rfl) hA
  have hB' : (B.comap P.val).IsDifferentialIntermediateField hP.restrictDerivation :=
    isDifferentialIntermediateField_comap (fun _ => rfl) hB
  refine ⟨hAB', hA', hB', ?_⟩
  let _ : Algebra A B := (IntermediateField.inclusion hAB).toRingHom.toAlgebra
  let _ : Algebra (A.comap P.val) (B.comap P.val) :=
    (IntermediateField.inclusion hAB').toRingHom.toAlgebra
  let eA : A ≃+* A.comap P.val :=
    { toFun := fun x => ⟨⟨x.1, hAP x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let eB : B ≃+* B.comap P.val :=
    { toFun := fun x => ⟨⟨x.1, hBP x.2⟩, x.2⟩
      invFun := fun y => ⟨y.1.1, y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact isPicardVessiotExt_of_ringEquiv eA eB (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) hPV

private lemma tower_le_last {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D_K : Derivation ℤ K K} {n : ℕ} {T : Fin (n + 1) → IntermediateField F K}
    (hsteps : ∀ i : Fin n, IsPVSubfieldStep D_K (T i.castSucc) (T i.succ)) :
    ∀ r : Fin (n + 1), T r ≤ T (Fin.last n) := by
  have hrec : ∀ (d k : ℕ) (hk : k ≤ n), n - k = d →
      T ⟨k, Nat.lt_succ_of_le hk⟩ ≤ T (Fin.last n) := by
    intro d
    induction d with
    | zero =>
      intro k hk hsub
      have hkn : k = n := Nat.le_antisymm hk (Nat.sub_eq_zero_iff_le.mp hsub)
      subst hkn; exact le_rfl
    | succ d ih =>
      intro k hk hsub
      have hlt : k < n := by omega
      exact (hsteps ⟨k, hlt⟩).choose.trans (ih (k + 1) (Nat.succ_le_of_lt hlt) (by omega))
  exact fun r => hrec (n - r.val) r.val (Nat.le_of_lt_succ r.isLt) rfl

private lemma comap_bot_val {F K : Type*} [Field F] [Field K] [Algebra F K]
    (M : IntermediateField F K) :
    (⊥ : IntermediateField F K).comap M.val = ⊥ := by
  ext ⟨x, hx⟩
  change x ∈ (⊥ : IntermediateField F K) ↔ ⟨x, hx⟩ ∈ (⊥ : IntermediateField F M)
  rw [IntermediateField.mem_bot, IntermediateField.mem_bot]
  exact ⟨fun ⟨f, hf⟩ => ⟨f, Subtype.ext hf⟩, fun ⟨f, hf⟩ => ⟨f, congrArg Subtype.val hf⟩⟩

/-- Characterization of `IsIPVSubfield D_F D_K M` via an ambient tower of differential intermediate
fields inside `K` from `⊥` to `M`. -/
theorem isIPVSubfield_iff_exists_ambient_tower {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} {D_K : Derivation ℤ K K} (h_ext : IsDiffExtension D_F D_K)
    {M : IntermediateField F K} :
    IsIPVSubfield D_F D_K M ↔
      M.IsDifferentialIntermediateField D_K ∧
        ∃ (n : ℕ) (T : Fin (n + 1) → IntermediateField F K),
          T 0 = ⊥ ∧ T (Fin.last n) = M ∧
          ∀ i : Fin n, IsPVSubfieldStep D_K (T i.castSucc) (T i.succ) := by
  constructor
  · rintro ⟨hM, _, n, T, _, hT0, hTlast, hsteps⟩
    refine ⟨hM, n, fun r => (T r).map M.val, ?_, ?_, fun i =>
      isPVSubfieldStep_lift_intermediateField hM (hsteps i)⟩
    · change (T 0).map M.val = ⊥
      rw [hT0]; ext x; simp [IntermediateField.mem_bot]
    · change (T (Fin.last n)).map M.val = M
      rw [hTlast]
      ext x
      simp only [IntermediateField.mem_map]
      exact ⟨fun ⟨y, _, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, IntermediateField.mem_top, rfl⟩⟩
  · rintro ⟨hM, n, T, hT0, hTlast, hsteps⟩
    have hT_le : ∀ r : Fin (n + 1), T r ≤ M := fun r => hTlast ▸ tower_le_last hsteps r
    have hM_ext : IsDiffExtension D_F hM.restrictDerivation :=
      isDiffExtension_restrictDerivation_left h_ext hM
    refine ⟨hM, hM_ext, n, fun r => (T r).comap M.val, hM_ext, ?_, ?_, fun i =>
      isPVSubfieldStep_comap_intermediateField hM (hT_le i.succ) (hsteps i)⟩
    · change (T 0).comap M.val = ⊥
      rw [hT0, comap_bot_val]
    · change (T (Fin.last n)).comap M.val = ⊤
      rw [hTlast, eq_top_iff]
      rintro ⟨x, hx⟩ _
      exact hx

/-- Extending an IPV subfield `M` by a single Picard--Vessiot subfield step `M ≤ N` produces an IPV
subfield `N`. -/
theorem isIPVSubfield_of_isPVSubfieldStep {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} {D_K : Derivation ℤ K K} (h_ext : IsDiffExtension D_F D_K)
    {M N : IntermediateField F K} (hM : IsIPVSubfield D_F D_K M)
    (hstep : IsPVSubfieldStep D_K M N) :
    IsIPVSubfield D_F D_K N := by
  obtain ⟨_, n, T, hT0, hTlast, hsteps⟩ := (isIPVSubfield_iff_exists_ambient_tower h_ext).mp hM
  have hN_diff : N.IsDifferentialIntermediateField D_K := hstep.2.2.1
  refine (isIPVSubfield_iff_exists_ambient_tower h_ext).mpr
    ⟨hN_diff, n + 1, Fin.snoc T N, ?_, Fin.snoc_last _ _, fun i => ?_⟩
  · rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, Fin.snoc_castSucc, hT0]
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · have h1 : (Fin.last n).castSucc = (Fin.last n : Fin (n + 1)).castSucc := rfl
      rw [h1, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hTlast]
      exact hstep
    · have h1 : j.castSucc.castSucc = (j.castSucc : Fin (n + 1)).castSucc := rfl
      rw [h1, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact hsteps j

/-- **Binary Compositum of IPV Subfields**: inside a differential extension `(K, D_K)` of `(F, D_F)`
with no new constants (over characteristic zero with algebraically closed constant field), the
compositum `M ⊔ N` of two IPV subfields is an IPV subfield. -/
theorem isIPVSubfield_sup {F K : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield] {D_K : Derivation ℤ K K}
    (h_ext : IsDiffExtension D_F D_K) (h_nnc : Derivation.HasNoNewConstants D_F D_K)
    {M N : IntermediateField F K} (hM : IsIPVSubfield D_F D_K M)
    (hN : IsIPVSubfield D_F D_K N) :
    IsIPVSubfield D_F D_K (M ⊔ N) := by
  have hM_diff : M.IsDifferentialIntermediateField D_K := hM.1
  obtain ⟨_, n, T, hT0, hTlast, hsteps⟩ := (isIPVSubfield_iff_exists_ambient_tower h_ext).mp hN
  have hk : ∀ (k : ℕ) (hk : k ≤ n), IsIPVSubfield D_F D_K (M ⊔ T ⟨k, Nat.lt_succ_of_le hk⟩) := by
    intro k hk
    induction k with
    | zero =>
      change IsIPVSubfield D_F D_K (M ⊔ T 0)
      rw [hT0, sup_bot_eq]
      exact hM
    | succ k ih =>
      have prev := ih (Nat.le_of_succ_le hk)
      have hstep := isPVStep_sup_baseChange h_ext h_nnc hM_diff (hsteps ⟨k, hk⟩)
      exact isIPVSubfield_of_isPVSubfieldStep h_ext prev hstep
  rw [← hTlast]
  exact hk n le_rfl

/-- **Finite Compositum of IPV Subfields**: inside a differential extension `(K, D_K)` of `(F, D_F)`
with no new constants (over characteristic zero with algebraically closed constant field), any
`Finset.sup` of IPV subfields is an IPV subfield. -/
theorem isIPVSubfield_finset_sup {F K ι : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield] {D_K : Derivation ℤ K K}
    (h_ext : IsDiffExtension D_F D_K) (h_nnc : Derivation.HasNoNewConstants D_F D_K)
    (s : Finset ι) (M : ι → IntermediateField F K)
    (hM : ∀ i ∈ s, IsIPVSubfield D_F D_K (M i)) :
    IsIPVSubfield D_F D_K (s.sup M) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    exact isIPVSubfield_bot h_ext
  | insert a t _ ih =>
    rw [Finset.sup_insert]
    exact isIPVSubfield_sup h_ext h_nnc (hM a (Finset.mem_insert_self a t))
      (ih fun i hi => hM i (Finset.mem_insert_of_mem hi))

/-- **Locally Iterated Picard--Vessiot (LIPV) Extension**: `(E, D_E)` is a locally iterated
Picard--Vessiot extension of `(F, D_F)` if `D_E` extends `D_F` and every finite subset of `E`
is contained in an IPV subfield of `E` over `F`. -/
def IsLIPV {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E) : Prop :=
  IsDiffExtension D_F D_E ∧
    ∀ S : Finset E, ∃ M : IntermediateField F E, IsIPVSubfield D_F D_E M ∧ (S : Set E) ⊆ (M : Set E)

/-- Definitional formula for `IsLIPV`. -/
theorem isLIPV_def {F E : Type*} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E) :
    IsLIPV D_F D_E =
      (IsDiffExtension D_F D_E ∧
        ∀ S : Finset E, ∃ M : IntermediateField F E,
          IsIPVSubfield D_F D_E M ∧ (S : Set E) ⊆ (M : Set E)) := rfl

/-- Unfolding characterization of `IsLIPV`. -/
@[grind =]
theorem isLIPV_iff {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} :
    IsLIPV D_F D_E ↔
      IsDiffExtension D_F D_E ∧
        ∀ S : Finset E, ∃ M : IntermediateField F E,
          IsIPVSubfield D_F D_E M ∧ (S : Set E) ⊆ (M : Set E) := Iff.rfl

/-- Predicate asserting that `M : IntermediateField F K` is a differential intermediate field that
is a locally iterated Picard--Vessiot extension of `(F, D_F)`. -/
def IsLIPVSubfield {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D_F : Derivation ℤ F F) (D_K : Derivation ℤ K K) (M : IntermediateField F K) : Prop :=
  ∃ hM : M.IsDifferentialIntermediateField D_K, IsLIPV D_F hM.restrictDerivation

/-- Definitional formula for `IsLIPVSubfield`. -/
theorem isLIPVSubfield_def {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D_F : Derivation ℤ F F) (D_K : Derivation ℤ K K) (M : IntermediateField F K) :
    IsLIPVSubfield D_F D_K M =
      ∃ hM : M.IsDifferentialIntermediateField D_K, IsLIPV D_F hM.restrictDerivation := rfl

/-- Unfolding characterization of `IsLIPVSubfield`. -/
@[grind =]
theorem isLIPVSubfield_iff {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} {D_K : Derivation ℤ K K} {M : IntermediateField F K} :
    IsLIPVSubfield D_F D_K M ↔
      ∃ hM : M.IsDifferentialIntermediateField D_K, IsLIPV D_F hM.restrictDerivation := Iff.rfl

/-- Every locally iterated Picard--Vessiot extension introduces no new constants over `(F, D_F)`. -/
theorem IsLIPV.hasNoNewConstants {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} (hLIPV : IsLIPV D_F D_E) :
    Derivation.HasNoNewConstants D_F D_E := by
  intro c hc
  obtain ⟨M, ⟨hM_diff, hM_IPV⟩, hcM⟩ := hLIPV.2 {c}
  have hc' : c ∈ M := hcM (Finset.mem_coe.mpr (Finset.mem_singleton_self c))
  have hc_sub : (⟨c, hc'⟩ : M) ∈ hM_diff.restrictDerivation.constantSubring :=
    Derivation.mem_constantSubring_iff.mpr (Subtype.ext (Derivation.mem_constantSubring_iff.mp hc))
  obtain ⟨c₀, hc₀, hc₀_eq⟩ := hM_IPV.hasNoNewConstants _ hc_sub
  exact ⟨c₀, hc₀, congrArg Subtype.val hc₀_eq⟩

/-- Every iterated Picard--Vessiot extension is a locally iterated Picard--Vessiot extension. -/
theorem IsIPV.isLIPV {F E : Type*} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} (hIPV : IsIPV D_F D_E) :
    IsLIPV D_F D_E := by
  refine ⟨hIPV.1, fun S => ⟨⊤, ?_, fun _ _ => IntermediateField.mem_top⟩⟩
  have htop : (⊤ : IntermediateField F E).IsDifferentialIntermediateField D_E :=
    IntermediateField.isDifferentialIntermediateField_top D_E
  refine ⟨htop, isIPV_of_diffAlgEquiv IntermediateField.topEquiv.symm (fun _ => rfl) hIPV⟩

/-- Every IPV subfield is a LIPV subfield. -/
theorem IsIPVSubfield.isLIPVSubfield {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} {D_K : Derivation ℤ K K} {M : IntermediateField F K}
    (hM : IsIPVSubfield D_F D_K M) : IsLIPVSubfield D_F D_K M :=
  let ⟨hM_diff, hIPV⟩ := hM
  ⟨hM_diff, hIPV.isLIPV⟩

/-- Transport of `IsLIPV` along a differential `F`-algebra isomorphism `e : E₁ ≃ₐ[F] E₂`. -/
theorem isLIPV_of_diffAlgEquiv {F E₁ E₂ : Type*} [Field F] [Field E₁] [Field E₂]
    [Algebra F E₁] [Algebra F E₂] {D_F : Derivation ℤ F F}
    {D₁ : Derivation ℤ E₁ E₁} {D₂ : Derivation ℤ E₂ E₂}
    (e : E₁ ≃ₐ[F] E₂) (he : Derivation.IsDifferentialAlgEquiv D₁ D₂ e)
    (hLIPV : IsLIPV D_F D₁) :
    IsLIPV D_F D₂ := by
  classical
  have h_ext₂ : IsDiffExtension D_F D₂ := fun f => by
    rw [← e.commutes f, ← he, hLIPV.1, e.commutes]
  refine ⟨h_ext₂, fun S => ?_⟩
  obtain ⟨M, ⟨hM_diff, hM_IPV⟩, hSM⟩ := hLIPV.2 (S.image e.symm)
  have hmap_diff : (M.map e.toAlgHom).IsDifferentialIntermediateField D₂ :=
    isDifferentialIntermediateField_map he.toAlgHom hM_diff
  let eM : M ≃ₐ[F] M.map e.toAlgHom := IntermediateField.intermediateFieldMap e M
  have heM_diff : Derivation.IsDifferentialAlgEquiv
      hM_diff.restrictDerivation hmap_diff.restrictDerivation eM :=
    fun x => Subtype.ext (he x.1)
  refine ⟨M.map e.toAlgHom, ⟨hmap_diff, isIPV_of_diffAlgEquiv eM heM_diff hM_IPV⟩, fun y hy => ?_⟩
  have hsymm : e.symm y ∈ M :=
    hSM (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hy)))
  exact ⟨e.symm y, hsymm, e.apply_symm_apply y⟩

/-- The bottom intermediate field `⊥ : IntermediateField F K` is a LIPV subfield of any
differential extension `(K, D_K)` of `(F, D_F)`. -/
theorem isLIPVSubfield_bot {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} {D_K : Derivation ℤ K K} (h_ext : IsDiffExtension D_F D_K) :
    IsLIPVSubfield D_F D_K ⊥ :=
  (isIPVSubfield_bot h_ext).isLIPVSubfield

/-- Characterization of `IsLIPVSubfield D_F D_K M` via IPV subfields contained in `M`. -/
theorem isLIPVSubfield_iff_forall_finset {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} {D_K : Derivation ℤ K K} (h_ext : IsDiffExtension D_F D_K)
    {M : IntermediateField F K} :
    IsLIPVSubfield D_F D_K M ↔
      M.IsDifferentialIntermediateField D_K ∧
        ∀ S : Finset K, (S : Set K) ⊆ (M : Set K) →
          ∃ N : IntermediateField F K, IsIPVSubfield D_F D_K N ∧ N ≤ M ∧
            (S : Set K) ⊆ (N : Set K) := by
  classical
  constructor
  · rintro ⟨hM_diff, _, hfin⟩
    refine ⟨hM_diff, fun S hSM => ?_⟩
    let S_M : Finset M := S.attach.image fun x => ⟨x.1, hSM x.2⟩
    obtain ⟨N₀, hN₀_IPV, hSN₀⟩ := hfin S_M
    obtain ⟨hN₀_diff, _, n, T, _, hT0, hTlast, hsteps⟩ := hN₀_IPV
    have hmap_IPV : IsIPVSubfield D_F D_K (N₀.map M.val) := by
      refine (isIPVSubfield_iff_exists_ambient_tower h_ext).mpr
        ⟨isDifferentialIntermediateField_map (fun _ => rfl) hN₀_diff,
          n, fun r => ((T r).map N₀.val).map M.val, ?_, ?_, fun i => ?_⟩
      · change ((T 0).map N₀.val).map M.val = ⊥
        rw [hT0]; ext x; simp [IntermediateField.mem_bot]
      · change ((T (Fin.last n)).map N₀.val).map M.val = N₀.map M.val
        rw [hTlast]
        ext x
        simp only [IntermediateField.mem_map]
        exact ⟨by rintro ⟨_, ⟨y, _, rfl⟩, rfl⟩; exact ⟨y, y.2, rfl⟩,
          by rintro ⟨y, hy, rfl⟩; exact ⟨y, ⟨⟨y, hy⟩, IntermediateField.mem_top, rfl⟩, rfl⟩⟩
      · exact isPVSubfieldStep_lift_intermediateField hM_diff
          (isPVSubfieldStep_lift_intermediateField hN₀_diff (hsteps i))
    refine ⟨N₀.map M.val, hmap_IPV, ?_, ?_⟩
    · rintro _ ⟨y, _, rfl⟩; exact y.2
    · intro x hx
      have hx_att : (⟨x, hSM hx⟩ : M) ∈ (S_M : Set M) :=
        Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨x, Finset.mem_coe.mp hx⟩,
          Finset.mem_attach _ _, rfl⟩)
      exact ⟨⟨x, hSM hx⟩, hSN₀ hx_att, rfl⟩
  · rintro ⟨hM_diff, hall⟩
    refine ⟨hM_diff, isDiffExtension_restrictDerivation_left h_ext hM_diff, fun S_M => ?_⟩
    let S : Finset K := S_M.image Subtype.val
    have hSM : (S : Set K) ⊆ (M : Set K) := by
      rintro _ hx
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      exact y.2
    obtain ⟨N, hN_IPV, hNM, hSN⟩ := hall S hSM
    obtain ⟨hN_diff, n, T, hT0, hTlast, hsteps⟩ :=
      (isIPVSubfield_iff_exists_ambient_tower h_ext).mp hN_IPV
    have hT_le : ∀ r : Fin (n + 1), T r ≤ M :=
      fun r => (hTlast ▸ tower_le_last hsteps r).trans hNM
    have hN_sub : IsIPVSubfield D_F hM_diff.restrictDerivation (N.comap M.val) := by
      refine (isIPVSubfield_iff_exists_ambient_tower
        (isDiffExtension_restrictDerivation_left h_ext hM_diff)).mpr
        ⟨isDifferentialIntermediateField_comap (fun _ => rfl) hN_diff,
          n, fun r => (T r).comap M.val, ?_, ?_, fun i =>
            isPVSubfieldStep_comap_intermediateField hM_diff (hT_le i.succ) (hsteps i)⟩
      · change (T 0).comap M.val = ⊥
        rw [hT0, comap_bot_val]
      · change (T (Fin.last n)).comap M.val = N.comap M.val
        rw [hTlast]
    refine ⟨N.comap M.val, hN_sub, fun y hy => ?_⟩
    exact hSN (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_coe.mp hy)))

/-- **Compositum Lemma for LIPV Subextensions**: over a characteristic-zero differential field
`(F, D_F)` with algebraically closed constant field, inside any differential extension `(K, D_K)` of
`(F, D_F)` with no new constants, the supremum `sSup ℐ` of any family `ℐ` of LIPV subextensions is
locally iterated Picard--Vessiot. -/
theorem isLIPVSubfield_sSup {F K : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield] {D_K : Derivation ℤ K K}
    (h_ext : IsDiffExtension D_F D_K) (h_nnc : Derivation.HasNoNewConstants D_F D_K)
    {ℐ : Set (IntermediateField F K)} (hℐ : ∀ M ∈ ℐ, IsLIPVSubfield D_F D_K M) :
    IsLIPVSubfield D_F D_K (sSup ℐ) := by
  classical
  have hdiff_all : ∀ M ∈ ℐ, M.IsDifferentialIntermediateField D_K := fun M hM => (hℐ M hM).1
  have hsSup_diff : (sSup ℐ).IsDifferentialIntermediateField D_K :=
    isDifferentialIntermediateField_sSup h_ext hdiff_all
  refine (isLIPVSubfield_iff_forall_finset h_ext).mpr ⟨hsSup_diff, fun S hS => ?_⟩
  let 𝒜 : Set (IntermediateField F K) := {N | IsIPVSubfield D_F D_K N ∧ N ≤ sSup ℐ}
  have hdir : DirectedOn (· ≤ ·) 𝒜 := by
    rintro N₁ ⟨hN₁, hle₁⟩ N₂ ⟨hN₂, hle₂⟩
    exact ⟨N₁ ⊔ N₂, ⟨isIPVSubfield_sup h_ext h_nnc hN₁ hN₂, sup_le hle₁ hle₂⟩,
      le_sup_left, le_sup_right⟩
  let U : IntermediateField F K :=
    { carrier := {x : K | ∃ N ∈ 𝒜, x ∈ N}
      zero_mem' := ⟨⊥, ⟨isIPVSubfield_bot h_ext, bot_le⟩, zero_mem _⟩
      one_mem' := ⟨⊥, ⟨isIPVSubfield_bot h_ext, bot_le⟩, one_mem _⟩
      add_mem' := fun {_ _} ⟨N₁, hN₁, hx⟩ ⟨N₂, hN₂, hy⟩ =>
        let ⟨N₃, hN₃, h₁₃, h₂₃⟩ := hdir N₁ hN₁ N₂ hN₂
        ⟨N₃, hN₃, N₃.add_mem (h₁₃ hx) (h₂₃ hy)⟩
      mul_mem' := fun {_ _} ⟨N₁, hN₁, hx⟩ ⟨N₂, hN₂, hy⟩ =>
        let ⟨N₃, hN₃, h₁₃, h₂₃⟩ := hdir N₁ hN₁ N₂ hN₂
        ⟨N₃, hN₃, N₃.mul_mem (h₁₃ hx) (h₂₃ hy)⟩
      inv_mem' := fun {_} ⟨N₁, hN₁, hx⟩ => ⟨N₁, hN₁, N₁.inv_mem hx⟩
      algebraMap_mem' := fun f => ⟨⊥, ⟨isIPVSubfield_bot h_ext, bot_le⟩, algebraMap_mem _ f⟩ }
  have hℐ_le_U : sSup ℐ ≤ U := by
    refine sSup_le fun M hM x hx => ?_
    obtain ⟨_, hall⟩ := (isLIPVSubfield_iff_forall_finset h_ext).mp (hℐ M hM)
    have hsing : (({x} : Finset K) : Set K) ⊆ (M : Set K) := by
      rw [Finset.coe_singleton, Set.singleton_subset_iff]; exact hx
    obtain ⟨N, hN_IPV, hNM, hxN⟩ := hall {x} hsing
    exact ⟨N, ⟨hN_IPV, hNM.trans (le_sSup hM)⟩,
      hxN (Finset.mem_coe.mpr (Finset.mem_singleton_self x))⟩
  have hexists_fin : ∀ T : Finset K, (T : Set K) ⊆ (U : Set K) →
      ∃ N ∈ 𝒜, (T : Set K) ⊆ (N : Set K) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨⊥, ⟨isIPVSubfield_bot h_ext, bot_le⟩, by simp⟩
    | insert a t _ ih =>
      intro hsub
      have haU : a ∈ U := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self a t))
      have htU : (t : Set K) ⊆ (U : Set K) := fun x hx =>
        hsub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
      obtain ⟨N₁, hN₁, htN₁⟩ := ih htU
      obtain ⟨N₂, hN₂, haN₂⟩ := haU
      obtain ⟨N₃, hN₃, h₁₃, h₂₃⟩ := hdir N₁ hN₁ N₂ hN₂
      refine ⟨N₃, hN₃, fun x hx => ?_⟩
      rcases Finset.mem_insert.mp (Finset.mem_coe.mp hx) with rfl | hxt
      · exact h₂₃ haN₂
      · exact h₁₃ (htN₁ hxt)
  obtain ⟨N, ⟨hN_IPV, hN_le⟩, hSN⟩ := hexists_fin S (hS.trans hℐ_le_U)
  exact ⟨N, hN_IPV, hN_le, hSN⟩

/-- Indexed supremum version of the LIPV compositum lemma (`⨆ i, M i`). -/
theorem isLIPVSubfield_iSup {F K : Type*} {ι : Sort*} [Field F] [CharZero F] [Field K]
    [Algebra F K] {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_K : Derivation ℤ K K} (h_ext : IsDiffExtension D_F D_K)
    (h_nnc : Derivation.HasNoNewConstants D_F D_K) {M : ι → IntermediateField F K}
    (hM : ∀ i, IsLIPVSubfield D_F D_K (M i)) :
    IsLIPVSubfield D_F D_K (⨆ i, M i) := by
  rw [iSup]
  refine isLIPVSubfield_sSup h_ext h_nnc ?_
  rintro _ ⟨i, rfl⟩
  exact hM i

/-- Binary supremum version of the LIPV compositum lemma (`M ⊔ N`). -/
theorem isLIPVSubfield_sup {F K : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield] {D_K : Derivation ℤ K K}
    (h_ext : IsDiffExtension D_F D_K) (h_nnc : Derivation.HasNoNewConstants D_F D_K)
    {M N : IntermediateField F K} (hM : IsLIPVSubfield D_F D_K M)
    (hN : IsLIPVSubfield D_F D_K N) :
    IsLIPVSubfield D_F D_K (M ⊔ N) := by
  have hpair : M ⊔ N = sSup ({M, N} : Set (IntermediateField F K)) := by simp
  rw [hpair]
  refine isLIPVSubfield_sSup h_ext h_nnc ?_
  rintro P (rfl | rfl)
  · exact hM
  · exact hN

/-- **Normal Locally Iterated Picard--Vessiot Extension**: a locally iterated Picard--Vessiot
extension `(E, D_E)` of `(F, D_F)` (`F : Type u`, `E : Type v`) is normal if for every differential
extension `(K, D_K)` (`K : Type (max u v)`) of `(F, D_F)` with no new constants, all differential
`F`-embeddings `E →ₐ[F] K` have the same image `fieldRange`. -/
def IsNormalLIPV.{u, v} {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E) : Prop :=
  IsLIPV D_F D_E ∧
    ∀ (K : Type (max u v)) [Field K] [Algebra F K] (D_K : Derivation ℤ K K),
      IsDiffExtension D_F D_K → Derivation.HasNoNewConstants D_F D_K →
      ∀ (τ₁ τ₂ : E →ₐ[F] K),
        Derivation.IsDifferentialAlgHom D_E D_K τ₁ →
        Derivation.IsDifferentialAlgHom D_E D_K τ₂ →
        τ₁.fieldRange = τ₂.fieldRange

/-- Definitional formula for `IsNormalLIPV`. -/
theorem isNormalLIPV_def.{u, v} {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    (D_F : Derivation ℤ F F) (D_E : Derivation ℤ E E) :
    IsNormalLIPV D_F D_E =
      (IsLIPV D_F D_E ∧
        ∀ (K : Type (max u v)) [Field K] [Algebra F K] (D_K : Derivation ℤ K K),
          IsDiffExtension D_F D_K → Derivation.HasNoNewConstants D_F D_K →
          ∀ (τ₁ τ₂ : E →ₐ[F] K),
            Derivation.IsDifferentialAlgHom D_E D_K τ₁ →
            Derivation.IsDifferentialAlgHom D_E D_K τ₂ →
            τ₁.fieldRange = τ₂.fieldRange) := rfl

/-- Unfolding characterization of `IsNormalLIPV`. -/
@[grind =]
theorem isNormalLIPV_iff.{u, v} {F : Type u} {E : Type v} [Field F] [Field E] [Algebra F E]
    {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E} :
    IsNormalLIPV D_F D_E ↔
      IsLIPV D_F D_E ∧
        ∀ (K : Type (max u v)) [Field K] [Algebra F K] (D_K : Derivation ℤ K K),
          IsDiffExtension D_F D_K → Derivation.HasNoNewConstants D_F D_K →
          ∀ (τ₁ τ₂ : E →ₐ[F] K),
            Derivation.IsDifferentialAlgHom D_E D_K τ₁ →
            Derivation.IsDifferentialAlgHom D_E D_K τ₂ →
            τ₁.fieldRange = τ₂.fieldRange := Iff.rfl

/-- Every scalar Picard--Vessiot extension is a normal locally iterated Picard--Vessiot
extension. -/
theorem IsPicardVessiotExt.isNormalLIPV.{u, v} {F : Type u} {E : Type v}
    [Field F] [Field E] [Algebra F E] {D_F : Derivation ℤ F F} {D_E : Derivation ℤ E E}
    (hPV : IsPicardVessiotExt D_F D_E) :
    IsNormalLIPV D_F D_E :=
  ⟨hPV.isIPV.isLIPV, fun _ _ _ _ _ hK_nnc _ _ hτ₁ hτ₂ =>
    diffEmbedding_fieldRange_eq_of_isPicardVessiotExt hPV hK_nnc hτ₁ hτ₂⟩

end SubfieldStepsAndIPV

end Papers.arxiv_2203_00705
