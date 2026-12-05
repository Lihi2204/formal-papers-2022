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

public import Papers.arxiv_2203_00705.CompleteClosure
public import Mathlib.Algebra.Colimit.Ring

/-!
# Complete Picard--Vessiot Closure Tower

Inductive tower $F_0 \subseteq F_1 \subseteq \cdots$ (`PVTower D_F i`) of single-step
Picard--Vessiot closures, its direct limit $F_\infty$ (`CompletePVClosure D_F`), extending
derivation (`completePVClosureDeriv D_F`), canonical tower subfields (`pvTowerSubfield D_F i`),
full solution sets (`hasFullSolutionSet_completePVClosure`), and locally iterated
Picard--Vessiot structure (`isLIPV_completePVClosure`), formalized in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2203.00705».PVTower`, `Papers.«arxiv-2203.00705».pvTowerDeriv`,
  `Papers.«arxiv-2203.00705».pvTowerZeroEquiv`, `Papers.«arxiv-2203.00705».pvTowerStepEquiv`,
  `Papers.«arxiv-2203.00705».pvTowerStepMap`, `Papers.«arxiv-2203.00705».pvTowerMap`:
  the inductive tower of single-step Picard--Vessiot closures with connecting differential
  embeddings and `isPVClosure_pvTowerStep`.
- `Papers.«arxiv-2203.00705».CompletePVClosure`,
  `Papers.«arxiv-2203.00705».completePVClosureDeriv`,
  `Papers.«arxiv-2203.00705».pvTowerInfty`,
  `Papers.«arxiv-2203.00705».completePVClosure_lift`,
  `Papers.«arxiv-2203.00705».completePVClosure_hom_ext`,
  `Papers.«arxiv-2203.00705».completePVClosure_lift_deriv`: direct-limit construction of
  $F_\infty$, extending derivation, and universal colimit property.
- `Papers.«arxiv-2203.00705».pvTowerSubfield`,
  `Papers.«arxiv-2203.00705».iSup_pvTowerSubfield_eq_top`,
  `Papers.«arxiv-2203.00705».isPVClosure_pvTowerSubfield_succ`,
  `Papers.«arxiv-2203.00705».isDiffExtension_completePVClosure`,
  `Papers.«arxiv-2203.00705».hasNoNewConstants_completePVClosure`,
  `Papers.«arxiv-2203.00705».hasFullSolutionSet_completePVClosure`,
  `Papers.«arxiv-2203.00705».exists_isPVSubfieldStep_finset_pvTowerSubfield`,
  `Papers.«arxiv-2203.00705».isLIPV_completePVClosure`: canonical tower subfields inside
  $F_\infty$, full solution sets for monic operators over $F_\infty$, and locally iterated
  Picard--Vessiot structure.

(The universal property and characterization of $F_\infty$ are developed in
`Papers.«arxiv-2203.00705».CompleteClosureUniversal`, and the projective-limit differential
Galois structure in `Papers.«arxiv-2203.00705».CompleteClosureGalois`.)

## Source correspondence

Corresponds to Andy R. Magid, *The Complete Picard Vessiot Closure* (`arXiv:2203.00705v1`):
- Section 1 (Introduction, lines 74--81) and Section 2 (lines 147--175): inductive tower $F_i$,
  union $F_\infty = \bigcup F_i$, constant-field preservation, and full solution sets over
  $F_\infty$.
- Section 5 (proof of finite-subset containment, lines 425--433): locally iterated Picard--Vessiot
  structure of $F_\infty$ via finite-subset exhaustion inside the tower $F_i$.
-/

public section

open scoped Matrix Polynomial IntermediateField

namespace Papers.arxiv_2203_00705

universe u v w z

section TowerConstruction

/-! ### Section 1a: Inductive tower `PVTower` of single-step Picard--Vessiot closures -/

private structure PVStage : Type (u + 1) where
  carrier : Type u
  field : Field carrier
  charZero : CharZero carrier
  deriv : Derivation ℤ carrier carrier
  algClosed : @IsAlgClosed _ (@Subfield.toField carrier field deriv.constantSubfield)

private noncomputable def pvStage {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] : ℕ → PVStage.{u}
  | 0 => ⟨F, inferInstance, inferInstance, D_F, inferInstance⟩
  | k + 1 =>
    let prev := pvStage D_F k
    let _ : Field prev.carrier := prev.field
    let _ : CharZero prev.carrier := prev.charZero
    let _ : IsAlgClosed prev.deriv.constantSubfield := prev.algClosed
    ⟨PVClosure prev.deriv, inferInstance, inferInstance, pvClosureDeriv prev.deriv,
      isAlgClosed_constantSubfield_pvClosure prev.deriv⟩

/-- Inductive tower `F_i` (`PVTower D_F i`) of single-step Picard--Vessiot closures starting
from `(F, D_F)` at stage `i = 0`. -/
@[nolint structureInType]
structure PVTower {F : Type u} [Field F] [CharZero F] (D_F : Derivation ℤ F F)
    [IsAlgClosed D_F.constantSubfield] (i : ℕ) : Type u where
  private mk ::
  private val : (pvStage D_F i).carrier

private def pvTowerEquiv {F : Type u} [Field F] [CharZero F] (D_F : Derivation ℤ F F)
    [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    PVTower D_F i ≃ (pvStage D_F i).carrier where
  toFun := PVTower.val
  invFun := PVTower.mk
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instFieldPVStage {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    Field (pvStage D_F i).carrier :=
  (pvStage D_F i).field

private instance instCharZeroPVStage {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    CharZero (pvStage D_F i).carrier :=
  (pvStage D_F i).charZero

private instance instIsAlgClosedPVStage {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    IsAlgClosed (pvStage D_F i).deriv.constantSubfield :=
  (pvStage D_F i).algClosed

/-- Field structure on `PVTower D_F i`. -/
@[no_expose] noncomputable instance instFieldPVTower {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    Field (PVTower D_F i) :=
  (pvTowerEquiv D_F i).field

private noncomputable def pvTowerRingEquiv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    (pvStage D_F i).carrier ≃+* PVTower D_F i where
  toEquiv := (pvTowerEquiv D_F i).symm
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Characteristic zero instance for `PVTower D_F i`. -/
instance instCharZeroPVTower {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    CharZero (PVTower D_F i) :=
  (pvTowerRingEquiv D_F i).symm.toRingHom.charZero

/-- Canonical extending derivation on stage `i` of `PVTower D_F`. -/
noncomputable def pvTowerDeriv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    Derivation ℤ (PVTower D_F i) (PVTower D_F i) :=
  let e := pvTowerRingEquiv D_F i
  let d := (pvStage D_F i).deriv
  { toFun := fun x => e (d (e.symm x))
    map_add' := fun x y => by rw [map_add, d.map_add, map_add]
    map_smul' := fun m x => by
      let hadd : (pvStage D_F i).carrier →+ (pvStage D_F i).carrier :=
        d.toLinearMap.toAddMonoidHom
      rw [map_zsmul, show d (m • e.symm x) = hadd (m • e.symm x) from rfl,
        hadd.map_zsmul, map_zsmul]
      rfl
    map_one_eq_zero' := by dsimp; rw [map_one, d.map_one_eq_zero, map_zero]
    leibniz' := fun x y => by
      dsimp; rw [map_mul, d.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul,
        e.apply_symm_apply, e.apply_symm_apply] }

private lemma pvTowerDeriv_apply_ringEquiv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ)
    (x : (pvStage D_F i).carrier) :
    pvTowerDeriv D_F i (pvTowerRingEquiv D_F i x) =
      pvTowerRingEquiv D_F i ((pvStage D_F i).deriv x) := by
  dsimp [pvTowerDeriv]
  rw [(pvTowerRingEquiv D_F i).symm_apply_apply]

/-- Algebraic closure of the constant subfield of `PVTower D_F i`. -/
instance instIsAlgClosedConstantSubfieldPVTower {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    IsAlgClosed (pvTowerDeriv D_F i).constantSubfield :=
  isAlgClosed_constantSubfield_of_ringEquiv (pvTowerRingEquiv D_F i)
    (fun x => (pvTowerDeriv_apply_ringEquiv D_F i x).symm)

/-- Canonical differential ring equivalence `F ≃+* PVTower D_F 0`. -/
noncomputable def pvTowerZeroEquiv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    F ≃+* PVTower D_F 0 :=
  pvTowerRingEquiv D_F 0

/-- Compatibility of `pvTowerZeroEquiv` with the derivations `D_F` and `pvTowerDeriv D_F 0`. -/
@[simp]
theorem pvTowerZeroEquiv_deriv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (x : F) :
    pvTowerDeriv D_F 0 (pvTowerZeroEquiv D_F x) = pvTowerZeroEquiv D_F (D_F x) :=
  pvTowerDeriv_apply_ringEquiv D_F 0 x

/-- One-step differential embedding `PVTower D_F i →+* PVTower D_F (i + 1)`. -/
noncomputable def pvTowerStepMap {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    PVTower D_F i →+* PVTower D_F (i + 1) :=
  (pvTowerRingEquiv D_F (i + 1)).toRingHom.comp
    ((algebraMap (pvStage D_F i).carrier (PVClosure (pvStage D_F i).deriv)).comp
      (pvTowerRingEquiv D_F i).symm.toRingHom)

/-- `pvTowerStepMap D_F i` is injective. -/
theorem pvTowerStepMap_injective {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    Function.Injective (pvTowerStepMap D_F i) :=
  RingHom.injective _

/-- Compatibility of `pvTowerStepMap` with derivations. -/
@[simp]
theorem pvTowerStepMap_deriv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) (x : PVTower D_F i) :
    pvTowerDeriv D_F (i + 1) (pvTowerStepMap D_F i x) =
      pvTowerStepMap D_F i (pvTowerDeriv D_F i x) := by
  let y : (pvStage D_F (i + 1)).carrier :=
    algebraMap (pvStage D_F i).carrier (PVClosure (pvStage D_F i).deriv)
      ((pvTowerRingEquiv D_F i).symm x)
  have hlhs : pvTowerStepMap D_F i x = pvTowerRingEquiv D_F (i + 1) y := rfl
  rw [hlhs, pvTowerDeriv_apply_ringEquiv]
  have hdiff : (pvStage D_F (i + 1)).deriv y =
      algebraMap (pvStage D_F i).carrier (PVClosure (pvStage D_F i).deriv)
        ((pvStage D_F i).deriv ((pvTowerRingEquiv D_F i).symm x)) :=
    isDiffExtension_pvClosure (pvStage D_F i).deriv ((pvTowerRingEquiv D_F i).symm x)
  have hsymm : (pvTowerRingEquiv D_F i).symm (pvTowerDeriv D_F i x) =
      (pvStage D_F i).deriv ((pvTowerRingEquiv D_F i).symm x) := by
    apply (pvTowerRingEquiv D_F i).injective
    conv_lhs => rw [(pvTowerRingEquiv D_F i).apply_symm_apply]
    conv_rhs => rw [← pvTowerDeriv_apply_ringEquiv, (pvTowerRingEquiv D_F i).apply_symm_apply]
  rw [hdiff, ← hsymm]
  rfl

private lemma diffAdjoin_eq_top_of_ringEquiv {F₁ F₂ E₁ E₂ : Type*}
    [Field F₁] [Field F₂] [Field E₁] [Field E₂] [Algebra F₁ E₁] [Algebra F₂ E₂]
    {D_F₁ : Derivation ℤ F₁ F₁} {D_F₂ : Derivation ℤ F₂ F₂}
    {D_E₁ : Derivation ℤ E₁ E₁} {D_E₂ : Derivation ℤ E₂ E₂}
    (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (heF : ∀ x : F₁, eF (D_F₁ x) = D_F₂ (eF x))
    (heE : ∀ y : E₁, eE (D_E₁ y) = D_E₂ (eE y))
    (hcomm : ∀ f : F₁, eE (algebraMap F₁ E₁ f) = algebraMap F₂ E₂ (eF f))
    (h_ext₁ : IsDiffExtension D_F₁ D_E₁) {S₁ : Set E₁} {S₂ : Set E₂}
    (hS : ∀ x ∈ S₁, eE x ∈ S₂) (hgen₁ : diffAdjoin F₁ D_E₁ S₁ = ⊤) :
    diffAdjoin F₂ D_E₂ S₂ = ⊤ := by
  let L₂ := diffAdjoin F₂ D_E₂ S₂
  let L₁ : IntermediateField F₁ E₁ :=
    { carrier := {x : E₁ | eE x ∈ L₂}
      zero_mem' := by change eE 0 ∈ L₂; rw [map_zero]; exact L₂.zero_mem
      one_mem' := by change eE 1 ∈ L₂; rw [map_one]; exact L₂.one_mem
      add_mem' := fun {u v} hu hv => by change eE (u + v) ∈ L₂; rw [map_add]; exact L₂.add_mem hu hv
      mul_mem' := fun {u v} hu hv => by change eE (u * v) ∈ L₂; rw [map_mul]; exact L₂.mul_mem hu hv
      inv_mem' := fun {u} hu => by change eE u⁻¹ ∈ L₂; rw [map_inv₀]; exact L₂.inv_mem hu
      algebraMap_mem' := fun f => by
        change eE (algebraMap F₁ E₁ f) ∈ L₂; rw [hcomm]; exact L₂.algebraMap_mem (eF f) }
  have hL₁_diff : L₁.IsDifferentialIntermediateField D_E₁ := fun x hx => by
    change eE (D_E₁ x) ∈ L₂
    rw [heE]
    exact isDifferentialIntermediateField_diffAdjoin (fun f₂ => by
      have h1 := hcomm (eF.symm f₂)
      rw [eF.apply_symm_apply] at h1
      rw [← h1, ← heE, h_ext₁, hcomm, heF, eF.apply_symm_apply]) S₂ hx
  have hS₁_le : diffAdjoin F₁ D_E₁ S₁ ≤ L₁ :=
    (diffAdjoin_le_iff hL₁_diff).mpr fun x hx => subset_diffAdjoin D_E₂ S₂ (hS x hx)
  rw [hgen₁, top_le_iff] at hS₁_le
  rw [eq_top_iff]
  intro y _
  have hy : eE.symm y ∈ L₁ := hS₁_le ▸ IntermediateField.mem_top
  change eE (eE.symm y) ∈ L₂ at hy
  rwa [eE.apply_symm_apply] at hy

private lemma isPVClosure_of_ringEquiv {F₁ F₂ E₁ E₂ : Type*} [Field F₁] [Field F₂] [Field E₁]
    [Field E₂] [Algebra F₁ E₁] [Algebra F₂ E₂] {D_F₁ : Derivation ℤ F₁ F₁}
    {D_F₂ : Derivation ℤ F₂ F₂} {D_E₁ : Derivation ℤ E₁ E₁} {D_E₂ : Derivation ℤ E₂ E₂}
    (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (heF : ∀ x : F₁, eF (D_F₁ x) = D_F₂ (eF x))
    (heE : ∀ y : E₁, eE (D_E₁ y) = D_E₂ (eE y))
    (hcomm : ∀ f : F₁, eE (algebraMap F₁ E₁ f) = algebraMap F₂ E₂ (eF f))
    (hPV : IsPVClosure D_F₁ D_E₁) : IsPVClosure D_F₂ D_E₂ := by
  obtain ⟨h_ext₁, h_nnc₁, hfull₁, hgen₁⟩ := isPVClosure_iff.mp hPV
  rw [isPVClosure_iff]
  refine ⟨fun f₂ => ?_, fun c hc => ?_, fun {n} a => ?_, ?_⟩
  · have h1 := hcomm (eF.symm f₂)
    rw [eF.apply_symm_apply] at h1
    rw [← h1, ← heE, h_ext₁, hcomm, heF, eF.apply_symm_apply]
  · have hc₁ : eE.symm c ∈ D_E₁.constantSubring := by
      rw [Derivation.mem_constantSubring_iff]
      apply eE.injective
      rw [heE, eE.apply_symm_apply, map_zero, Derivation.mem_constantSubring_iff.mp hc]
    obtain ⟨c₀, hc₀, hc₀_eq⟩ := h_nnc₁ (eE.symm c) hc₁
    refine ⟨eF c₀, ?_, ?_⟩
    · rw [Derivation.mem_constantSubfield_iff, ← heF,
        Derivation.mem_constantSubfield_iff.mp hc₀, map_zero]
    · rw [← hcomm, hc₀_eq, eE.apply_symm_apply]
  · have hfull_comp := hasFullSolutionSet_of_ringEquiv eE heE
      (a := fun j => algebraMap F₁ E₁ (eF.symm (a j))) ?_
    · have hsol_eq : solutionSpace (F := F₂) D_E₂ a =
          solutionSpace (F := E₂) D_E₂ (eE ∘ fun j => algebraMap F₁ E₁ (eF.symm (a j))) := by
        ext y
        simp only [mem_solutionSpace_iff, monicLinearDiffOp_apply, Function.comp_apply,
          Algebra.algebraMap_self, RingHom.id_apply, hcomm, eF.apply_symm_apply]
      rw [hasFullSolutionSet_iff, hsol_eq]
      exact hfull_comp
    · have hsol_eq : solutionSpace (F := E₁) D_E₁ (fun j => algebraMap F₁ E₁ (eF.symm (a j))) =
          solutionSpace (F := F₁) D_E₁ (eF.symm ∘ a) := by
        ext y
        simp [mem_solutionSpace_iff, monicLinearDiffOp_apply]
      rw [hasFullSolutionSet_iff, hsol_eq]
      exact hfull₁ (eF.symm ∘ a)
  · refine diffAdjoin_eq_top_of_ringEquiv eF eE heF heE hcomm h_ext₁ ?_ hgen₁
    rintro x ⟨n, a, hx⟩
    refine ⟨n, eF ∘ a, ?_⟩
    have hiter : ∀ (k : ℕ) (z : E₁),
        eE ((D_E₁ : E₁ → E₁)^[k] z) = (D_E₂ : E₂ → E₂)^[k] (eE z) := fun k z => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heE, ih]
    rw [mem_solutionSpace_iff, monicLinearDiffOp_apply] at hx ⊢
    simpa only [map_zero, map_add, map_sum, map_mul, hcomm, hiter, Function.comp_apply] using
      congrArg eE hx

private noncomputable def pvTowerSuccRingEquiv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    PVClosure (pvStage D_F i).deriv ≃+* PVTower D_F (i + 1) :=
  pvTowerRingEquiv D_F (i + 1)

/-- Stage `i + 1` of `PVTower D_F` is a single-step Picard--Vessiot closure of stage `i`. -/
theorem isPVClosure_pvTowerStep {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    let _ : Algebra (PVTower D_F i) (PVTower D_F (i + 1)) := (pvTowerStepMap D_F i).toAlgebra
    IsPVClosure (pvTowerDeriv D_F i) (pvTowerDeriv D_F (i + 1)) := by
  let _ : Algebra (PVTower D_F i) (PVTower D_F (i + 1)) := (pvTowerStepMap D_F i).toAlgebra
  exact isPVClosure_of_ringEquiv (pvTowerRingEquiv D_F i) (pvTowerSuccRingEquiv D_F i)
    (fun x => (pvTowerDeriv_apply_ringEquiv D_F i x).symm)
    (fun y => (pvTowerDeriv_apply_ringEquiv D_F (i + 1) y).symm)
    (fun f => by
      change (pvTowerRingEquiv D_F (i + 1))
          (algebraMap (pvStage D_F i).carrier (PVClosure (pvStage D_F i).deriv) f) =
        (pvTowerRingEquiv D_F (i + 1))
          (algebraMap (pvStage D_F i).carrier (PVClosure (pvStage D_F i).deriv)
            ((pvTowerRingEquiv D_F i).symm (pvTowerRingEquiv D_F i f)))
      rw [(pvTowerRingEquiv D_F i).symm_apply_apply])
    (isPVClosure_pvClosure (pvStage D_F i).deriv)

/-- `pvTowerStepMap D_F i` makes `(PVTower D_F (i + 1), pvTowerDeriv D_F (i + 1))` a differential
extension of `(PVTower D_F i, pvTowerDeriv D_F i)`. -/
theorem isDiffExtension_pvTowerStep {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    let _ : Algebra (PVTower D_F i) (PVTower D_F (i + 1)) := (pvTowerStepMap D_F i).toAlgebra
    IsDiffExtension (pvTowerDeriv D_F i) (pvTowerDeriv D_F (i + 1)) := by
  intro _
  exact (isPVClosure_iff.mp (isPVClosure_pvTowerStep D_F i)).1

/-- `pvTowerStepMap D_F i` introduces no new constants. -/
theorem hasNoNewConstants_pvTowerStep {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    let _ : Algebra (PVTower D_F i) (PVTower D_F (i + 1)) := (pvTowerStepMap D_F i).toAlgebra
    Derivation.HasNoNewConstants (pvTowerDeriv D_F i) (pvTowerDeriv D_F (i + 1)) := by
  intro _
  exact (isPVClosure_iff.mp (isPVClosure_pvTowerStep D_F i)).2.1

/-- Canonical differential ring equivalence between `PVClosure (pvTowerDeriv D_F i)` and
`PVTower D_F (i + 1)`. -/
noncomputable def pvTowerStepEquiv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    PVClosure (pvTowerDeriv D_F i) ≃+* PVTower D_F (i + 1) :=
  let _ : Algebra (PVTower D_F i) (PVTower D_F (i + 1)) := (pvTowerStepMap D_F i).toAlgebra
  (exists_ringEquiv_of_isPVClosure (RingEquiv.refl (PVTower D_F i)) (fun _ => rfl)
    (isPVClosure_pvClosure (pvTowerDeriv D_F i)) (isPVClosure_pvTowerStep D_F i)).choose

/-- Compatibility of `pvTowerStepEquiv` with derivations. -/
@[simp]
theorem pvTowerStepEquiv_deriv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ)
    (x : PVClosure (pvTowerDeriv D_F i)) :
    pvTowerDeriv D_F (i + 1) (pvTowerStepEquiv D_F i x) =
      pvTowerStepEquiv D_F i (pvClosureDeriv (pvTowerDeriv D_F i) x) := by
  let _ : Algebra (PVTower D_F i) (PVTower D_F (i + 1)) := (pvTowerStepMap D_F i).toAlgebra
  exact ((exists_ringEquiv_of_isPVClosure (RingEquiv.refl (PVTower D_F i)) (fun _ => rfl)
    (isPVClosure_pvClosure (pvTowerDeriv D_F i)) (isPVClosure_pvTowerStep D_F i)).choose_spec.1
    x).symm

/-- Compatibility of `pvTowerStepEquiv` with the canonical inclusions from `PVTower D_F i`. -/
@[simp]
theorem pvTowerStepEquiv_algebraMap {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) (x : PVTower D_F i) :
    pvTowerStepEquiv D_F i (algebraMap (PVTower D_F i) (PVClosure (pvTowerDeriv D_F i)) x) =
      pvTowerStepMap D_F i x := by
  let _ : Algebra (PVTower D_F i) (PVTower D_F (i + 1)) := (pvTowerStepMap D_F i).toAlgebra
  exact (exists_ringEquiv_of_isPVClosure (RingEquiv.refl (PVTower D_F i)) (fun _ => rfl)
    (isPVClosure_pvClosure (pvTowerDeriv D_F i)) (isPVClosure_pvTowerStep D_F i)).choose_spec.2 x

private noncomputable def pvTowerEqRingHom {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {a b : ℕ} (h : a = b) :
    PVTower D_F a →+* PVTower D_F b := by
  subst h
  exact RingHom.id _

private lemma pvTowerEqRingHom_rfl {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (a : ℕ) :
    pvTowerEqRingHom D_F (rfl : a = a) = RingHom.id (PVTower D_F a) := rfl

/-- Connecting differential embeddings `PVTower D_F i →+* PVTower D_F j` for `i ≤ j`. -/
noncomputable def pvTowerMap {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    ∀ (i j : ℕ), i ≤ j → PVTower D_F i →+* PVTower D_F j
  | 0, 0, _ => RingHom.id (PVTower D_F 0)
  | i + 1, 0, hij => absurd hij (Nat.not_succ_le_zero i)
  | i, j + 1, hij =>
    if h : i = j + 1 then pvTowerEqRingHom D_F h
    else (pvTowerStepMap D_F j).comp
      (pvTowerMap D_F i j (Nat.le_of_lt_succ (lt_of_le_of_ne hij h)))

/-- Self-transition map `pvTowerMap D_F i i h` is the identity ring homomorphism. -/
theorem pvTowerMap_self {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) (h : i ≤ i) :
    pvTowerMap D_F i i h = RingHom.id (PVTower D_F i) := by
  cases i with
  | zero => rfl
  | succ j => simp [pvTowerMap, pvTowerEqRingHom_rfl]

/-- Evaluation of `pvTowerMap D_F i i h` is the identity. -/
@[simp]
theorem pvTowerMap_self_apply {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) (h : i ≤ i)
    (x : PVTower D_F i) :
    pvTowerMap D_F i i h x = x := by
  rw [pvTowerMap_self, RingHom.id_apply]

/-- Successor-right transition law for `pvTowerMap`. -/
theorem pvTowerMap_succ_right {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {i j : ℕ} (hij : i ≤ j)
    (x : PVTower D_F i) :
    pvTowerMap D_F i (j + 1) (hij.trans (Nat.le_succ j)) x =
      pvTowerStepMap D_F j (pvTowerMap D_F i j hij x) := by
  have hne : i ≠ j + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hij)
  simp [pvTowerMap, hne]

/-- One-step transition `pvTowerMap D_F i (i + 1) (Nat.le_succ i)` coincides with
`pvTowerStepMap D_F i`. -/
theorem pvTowerMap_succ {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    pvTowerMap D_F i (i + 1) (Nat.le_succ i) = pvTowerStepMap D_F i := by
  ext x
  rw [pvTowerMap_succ_right D_F le_rfl x, pvTowerMap_self_apply]

/-- Composition compatibility of `pvTowerMap` along `i ≤ j ≤ k`. -/
@[simp]
theorem pvTowerMap_comp {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (x : PVTower D_F i) :
    pvTowerMap D_F j k hjk (pvTowerMap D_F i j hij x) =
      pvTowerMap D_F i k (hij.trans hjk) x := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp (hij.trans hjk)
    obtain rfl : j = 0 := Nat.le_zero.mp hjk
    rfl
  | succ k ih =>
    by_cases hjk_eq : j = k + 1
    · subst hjk_eq
      rw [pvTowerMap_self_apply]
    · have hjk' : j ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hjk hjk_eq)
      rw [pvTowerMap_succ_right D_F hjk', pvTowerMap_succ_right D_F (hij.trans hjk'), ih hjk']

/-- `pvTowerMap D_F i j hij` is injective. -/
theorem pvTowerMap_injective {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {i j : ℕ} (hij : i ≤ j) :
    Function.Injective (pvTowerMap D_F i j hij) :=
  RingHom.injective _

/-- Compatibility of `pvTowerMap` with derivations. -/
@[simp]
theorem pvTowerMap_deriv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {i j : ℕ} (hij : i ≤ j)
    (x : PVTower D_F i) :
    pvTowerDeriv D_F j (pvTowerMap D_F i j hij x) =
      pvTowerMap D_F i j hij (pvTowerDeriv D_F i x) := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hij
    simp
  | succ j ih =>
    by_cases hij_eq : i = j + 1
    · subst hij_eq
      simp
    · have hij' : i ≤ j := Nat.le_of_lt_succ (lt_of_le_of_ne hij hij_eq)
      rw [pvTowerMap_succ_right D_F hij', pvTowerMap_succ_right D_F hij',
        pvTowerStepMap_deriv, ih hij']

/-- `F`-algebra structure on `PVTower D_F i` induced by `pvTowerMap D_F 0 i` and
`pvTowerZeroEquiv D_F`. -/
@[no_expose] noncomputable instance instAlgebraPVTower {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    Algebra F (PVTower D_F i) :=
  ((pvTowerMap D_F 0 i (Nat.zero_le i)).comp (pvTowerZeroEquiv D_F).toRingHom).toAlgebra

/-- Formula for `algebraMap F (PVTower D_F i)`. -/
theorem algebraMap_pvTower_apply {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) (f : F) :
    algebraMap F (PVTower D_F i) f =
      pvTowerMap D_F 0 i (Nat.zero_le i) (pvTowerZeroEquiv D_F f) := by rfl

/-- `pvTowerMap` preserves the base `F`-algebra structure. -/
@[simp]
theorem pvTowerMap_algebraMap {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {i j : ℕ} (hij : i ≤ j) (f : F) :
    pvTowerMap D_F i j hij (algebraMap F (PVTower D_F i) f) =
      algebraMap F (PVTower D_F j) f := by
  rw [algebraMap_pvTower_apply, algebraMap_pvTower_apply, pvTowerMap_comp]

/-- `pvTowerStepMap` preserves the base `F`-algebra structure. -/
@[simp]
theorem pvTowerStepMap_algebraMap {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) (f : F) :
    pvTowerStepMap D_F i (algebraMap F (PVTower D_F i) f) =
      algebraMap F (PVTower D_F (i + 1)) f := by
  rw [← pvTowerMap_succ, pvTowerMap_algebraMap]

/-- Stage `i` of `PVTower D_F` is a differential extension of `(F, D_F)`. -/
theorem isDiffExtension_pvTower {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    IsDiffExtension D_F (pvTowerDeriv D_F i) := fun f => by
  rw [algebraMap_pvTower_apply, algebraMap_pvTower_apply, pvTowerMap_deriv, pvTowerZeroEquiv_deriv]

/-- `pvTowerMap D_F i j hij` introduces no new constants from stage `i` to stage `j`. -/
theorem hasNoNewConstants_pvTowerMap {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {i j : ℕ} (hij : i ≤ j) :
    let _ : Algebra (PVTower D_F i) (PVTower D_F j) := (pvTowerMap D_F i j hij).toAlgebra
    Derivation.HasNoNewConstants (pvTowerDeriv D_F i) (pvTowerDeriv D_F j) := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.mp hij
    intro _ c hc
    refine ⟨c, Derivation.mem_constantSubfield_iff.mpr (Derivation.mem_constantSubring_iff.mp hc),
      ?_⟩
    change pvTowerMap D_F 0 0 hij c = c
    rw [pvTowerMap_self_apply]
  | succ j ih =>
    by_cases hij_eq : i = j + 1
    · subst hij_eq
      intro _ c hc
      refine ⟨c, Derivation.mem_constantSubfield_iff.mpr (Derivation.mem_constantSubring_iff.mp hc),
        ?_⟩
      change pvTowerMap D_F (j + 1) (j + 1) hij c = c
      rw [pvTowerMap_self_apply]
    · intro _
      have hij' : i ≤ j := Nat.le_of_lt_succ (lt_of_le_of_ne hij hij_eq)
      let algij : Algebra (PVTower D_F i) (PVTower D_F j) := (pvTowerMap D_F i j hij').toAlgebra
      let algj1 : Algebra (PVTower D_F j) (PVTower D_F (j + 1)) :=
        (pvTowerStepMap D_F j).toAlgebra
      let algi1 : Algebra (PVTower D_F i) (PVTower D_F (j + 1)) :=
        (pvTowerMap D_F i (j + 1) hij).toAlgebra
      have htower : @IsScalarTower (PVTower D_F i) (PVTower D_F j) (PVTower D_F (j + 1))
          algij.toSMul algj1.toSMul algi1.toSMul :=
        @IsScalarTower.of_algebraMap_eq _ _ _ _ _ _ _ algj1 algi1 fun x => by
          change pvTowerMap D_F i (j + 1) hij x = pvTowerStepMap D_F j (pvTowerMap D_F i j hij' x)
          exact pvTowerMap_succ_right D_F hij' x
      exact @hasNoNewConstants_trans (PVTower D_F i) (PVTower D_F j) (PVTower D_F (j + 1))
        _ _ _ algij algj1 algi1 htower
        (pvTowerDeriv D_F i) (pvTowerDeriv D_F j) (pvTowerDeriv D_F (j + 1))
        (ih hij') (hasNoNewConstants_pvTowerStep D_F j)

/-- Stage `i` of `PVTower D_F` introduces no new constants over `(F, D_F)`. -/
theorem hasNoNewConstants_pvTower {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    Derivation.HasNoNewConstants D_F (pvTowerDeriv D_F i) := by
  intro c hc
  obtain ⟨c₀, hc₀, hc₀_eq⟩ := hasNoNewConstants_pvTowerMap D_F (Nat.zero_le i) c hc
  refine ⟨(pvTowerZeroEquiv D_F).symm c₀, ?_, ?_⟩
  · rw [Derivation.mem_constantSubfield_iff]
    apply (pvTowerZeroEquiv D_F).injective
    rw [map_zero, ← pvTowerZeroEquiv_deriv, (pvTowerZeroEquiv D_F).apply_symm_apply,
      Derivation.mem_constantSubfield_iff.mp hc₀]
  · change pvTowerMap D_F 0 i (Nat.zero_le i)
        (pvTowerZeroEquiv D_F ((pvTowerZeroEquiv D_F).symm c₀)) = c
    rw [(pvTowerZeroEquiv D_F).apply_symm_apply]
    exact hc₀_eq

end TowerConstruction

section CompletePVClosureConstruction

/-! ### Section 1b: Colimit `CompletePVClosure` ($F_\infty$) and its tower subfields -/

private noncomputable instance instDirectedSystemPVTower {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    DirectedSystem (PVTower D_F) (fun i j h x => pvTowerMap D_F i j h x) where
  map_self i x := pvTowerMap_self_apply D_F i le_rfl x
  map_map _ _ _ hij hjk x := pvTowerMap_comp D_F hij hjk x

private abbrev PVDirectLimit {F : Type u} [Field F] [CharZero F] (D_F : Derivation ℤ F F)
    [IsAlgClosed D_F.constantSubfield] : Type u :=
  Ring.DirectLimit (PVTower D_F)
    (fun i j h => (pvTowerMap D_F i j h : PVTower D_F i → PVTower D_F j))

/-- The complete Picard--Vessiot closure $F_\infty$ of `(F, D_F)`, constructed as an opaque
wrapper around the direct limit of `PVTower D_F`. -/
@[nolint structureInType]
structure CompletePVClosure {F : Type u} [Field F] [CharZero F] (D_F : Derivation ℤ F F)
    [IsAlgClosed D_F.constantSubfield] : Type u where
  private mk ::
  private val : PVDirectLimit D_F

private def completePVClosureEquiv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    CompletePVClosure D_F ≃ PVDirectLimit D_F where
  toFun := CompletePVClosure.val
  invFun := CompletePVClosure.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- Field structure on `CompletePVClosure D_F`. -/
@[no_expose] noncomputable instance instFieldCompletePVClosure {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    Field (CompletePVClosure D_F) :=
  @Equiv.field (CompletePVClosure D_F) (PVDirectLimit D_F) (completePVClosureEquiv D_F)
    (Field.DirectLimit.field (PVTower D_F) (pvTowerMap D_F))

private noncomputable def completePVClosureRingEquiv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    PVDirectLimit D_F ≃+* CompletePVClosure D_F where
  toEquiv := (completePVClosureEquiv D_F).symm
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- `F`-algebra structure on `CompletePVClosure D_F`. -/
@[no_expose] noncomputable instance instAlgebraCompletePVClosure {F : Type u} [Field F]
    [CharZero F] (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    Algebra F (CompletePVClosure D_F) :=
  ((completePVClosureRingEquiv D_F).toRingHom.comp
    ((Ring.DirectLimit.of (PVTower D_F)
      (fun i j h => (pvTowerMap D_F i j h : PVTower D_F i → PVTower D_F j)) 0).comp
      (pvTowerZeroEquiv D_F).toRingHom)).toAlgebra

/-- Characteristic zero instance for `CompletePVClosure D_F`. -/
instance instCharZeroCompletePVClosure {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    CharZero (CompletePVClosure D_F) :=
  charZero_of_injective_algebraMap (algebraMap F (CompletePVClosure D_F)).injective

/-- Canonical differential `F`-algebra embedding `PVTower D_F i →ₐ[F] CompletePVClosure D_F`. -/
noncomputable def pvTowerInfty {F : Type u} [Field F] [CharZero F] (D_F : Derivation ℤ F F)
    [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    PVTower D_F i →ₐ[F] CompletePVClosure D_F where
  toRingHom := (completePVClosureRingEquiv D_F).toRingHom.comp
    (Ring.DirectLimit.of (PVTower D_F)
      (fun a b h => (pvTowerMap D_F a b h : PVTower D_F a → PVTower D_F b)) i)
  commutes' f := by
    change completePVClosureRingEquiv D_F
        (Ring.DirectLimit.of (PVTower D_F)
          (fun a b h => (pvTowerMap D_F a b h : PVTower D_F a → PVTower D_F b)) i
          (pvTowerMap D_F 0 i (Nat.zero_le i) (pvTowerZeroEquiv D_F f))) = _
    rw [Ring.DirectLimit.of_f]
    rfl

/-- `pvTowerInfty D_F i` is injective. -/
theorem pvTowerInfty_injective {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    Function.Injective (pvTowerInfty D_F i) :=
  RingHom.injective _

/-- Compatibility of `pvTowerInfty` with connecting maps `pvTowerMap`. -/
@[simp]
theorem pvTowerInfty_comp_map {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {i j : ℕ} (hij : i ≤ j)
    (x : PVTower D_F i) :
    pvTowerInfty D_F j (pvTowerMap D_F i j hij x) = pvTowerInfty D_F i x := by
  change completePVClosureRingEquiv D_F
      (Ring.DirectLimit.of (PVTower D_F)
        (fun a b h => (pvTowerMap D_F a b h : PVTower D_F a → PVTower D_F b)) j
        (pvTowerMap D_F i j hij x)) = _
  rw [Ring.DirectLimit.of_f]
  rfl

/-- Compatibility of `pvTowerInfty` with one-step maps `pvTowerStepMap`. -/
@[simp]
theorem pvTowerInfty_step {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) (x : PVTower D_F i) :
    pvTowerInfty D_F (i + 1) (pvTowerStepMap D_F i x) = pvTowerInfty D_F i x := by
  rw [← pvTowerMap_succ, pvTowerInfty_comp_map]

/-- Compatibility of `pvTowerInfty D_F 0` with `pvTowerZeroEquiv` and `algebraMap`. -/
@[simp]
theorem pvTowerInfty_zero {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (f : F) :
    pvTowerInfty D_F 0 (pvTowerZeroEquiv D_F f) = algebraMap F (CompletePVClosure D_F) f := by
  rfl

/-- Every element of `CompletePVClosure D_F` comes from some stage `i` of `PVTower D_F`. -/
theorem exists_of_completePVClosure {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield]
    (z : CompletePVClosure D_F) :
    ∃ (i : ℕ) (x : PVTower D_F i), pvTowerInfty D_F i x = z := by
  obtain ⟨i, x, hx⟩ := Ring.DirectLimit.exists_of ((completePVClosureRingEquiv D_F).symm z)
  refine ⟨i, x, ?_⟩
  change completePVClosureRingEquiv D_F (Ring.DirectLimit.of _ _ i x) = z
  rw [hx, (completePVClosureRingEquiv D_F).apply_symm_apply]

private lemma pvTowerInfty_deriv_wellDef {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {i j : ℕ}
    {x : PVTower D_F i} {y : PVTower D_F j}
    (hxy : pvTowerInfty D_F i x = pvTowerInfty D_F j y) :
    pvTowerInfty D_F i (pvTowerDeriv D_F i x) = pvTowerInfty D_F j (pvTowerDeriv D_F j y) := by
  let k := max i j
  let xk := pvTowerMap D_F i k (le_max_left i j) x
  let yk := pvTowerMap D_F j k (le_max_right i j) y
  have hzero : Ring.DirectLimit.of (PVTower D_F)
      (fun a b h => (pvTowerMap D_F a b h : PVTower D_F a → PVTower D_F b)) k (xk - yk) = 0 := by
    apply (completePVClosureRingEquiv D_F).injective
    rw [map_zero]
    change pvTowerInfty D_F k (xk - yk) = 0
    rw [map_sub, pvTowerInfty_comp_map, pvTowerInfty_comp_map, hxy, sub_self]
  obtain ⟨m, hkm, hm⟩ := Ring.DirectLimit.of.zero_exact (f' := pvTowerMap D_F) hzero
  rw [map_sub, sub_eq_zero, pvTowerMap_comp, pvTowerMap_comp] at hm
  have hdm := congrArg (pvTowerDeriv D_F m) hm
  rw [pvTowerMap_deriv, pvTowerMap_deriv] at hdm
  have hin := congrArg (pvTowerInfty D_F m) hdm
  rwa [pvTowerInfty_comp_map, pvTowerInfty_comp_map] at hin

/-- Canonical extending derivation on `CompletePVClosure D_F`, defined from the tower derivations
via `Ring.DirectLimit.exists_of` and `Ring.DirectLimit.of.zero_exact`. -/
noncomputable def completePVClosureDeriv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    Derivation ℤ (CompletePVClosure D_F) (CompletePVClosure D_F) where
  toFun z :=
    let h := exists_of_completePVClosure D_F z
    pvTowerInfty D_F h.choose (pvTowerDeriv D_F h.choose h.choose_spec.choose)
  map_add' z₁ z₂ := by
    obtain ⟨i, x, hx⟩ := exists_of_completePVClosure D_F z₁
    obtain ⟨j, y, hy⟩ := exists_of_completePVClosure D_F z₂
    let k := max i j
    have hz₁ : pvTowerInfty D_F k (pvTowerMap D_F i k (le_max_left i j) x) = z₁ := by
      rw [pvTowerInfty_comp_map, hx]
    have hz₂ : pvTowerInfty D_F k (pvTowerMap D_F j k (le_max_right i j) y) = z₂ := by
      rw [pvTowerInfty_comp_map, hy]
    have h1 := pvTowerInfty_deriv_wellDef D_F
      ((exists_of_completePVClosure D_F z₁).choose_spec.choose_spec.trans hz₁.symm)
    have h2 := pvTowerInfty_deriv_wellDef D_F
      ((exists_of_completePVClosure D_F z₂).choose_spec.choose_spec.trans hz₂.symm)
    have h12_eq : pvTowerInfty D_F k
        (pvTowerMap D_F i k (le_max_left i j) x +
          pvTowerMap D_F j k (le_max_right i j) y) = z₁ + z₂ := by
      rw [map_add, hz₁, hz₂]
    have h12 := pvTowerInfty_deriv_wellDef D_F
      ((exists_of_completePVClosure D_F (z₁ + z₂)).choose_spec.choose_spec.trans h12_eq.symm)
    change pvTowerInfty D_F _ _ = pvTowerInfty D_F _ _ + pvTowerInfty D_F _ _
    rw [h12, h1, h2, map_add, map_add]
  map_smul' m z := by
    obtain ⟨i, x, hx⟩ := exists_of_completePVClosure D_F z
    have h1 := pvTowerInfty_deriv_wellDef D_F
      ((exists_of_completePVClosure D_F z).choose_spec.choose_spec.trans hx.symm)
    have h2_eq : pvTowerInfty D_F i (m • x) = m • z := by
      rw [map_zsmul, hx]
    have h2 := pvTowerInfty_deriv_wellDef D_F
      ((exists_of_completePVClosure D_F (m • z)).choose_spec.choose_spec.trans h2_eq.symm)
    change pvTowerInfty D_F _ _ = m • pvTowerInfty D_F _ _
    rw [h2, h1, map_zsmul, map_zsmul]
  map_one_eq_zero' := by
    have h1 := pvTowerInfty_deriv_wellDef D_F
      ((exists_of_completePVClosure D_F 1).choose_spec.choose_spec.trans
        (map_one (pvTowerInfty D_F 0)).symm)
    change pvTowerInfty D_F _ _ = 0
    rw [h1, (pvTowerDeriv D_F 0).map_one_eq_zero, map_zero]
  leibniz' z₁ z₂ := by
    obtain ⟨i, x, hx⟩ := exists_of_completePVClosure D_F z₁
    obtain ⟨j, y, hy⟩ := exists_of_completePVClosure D_F z₂
    let k := max i j
    have hz₁ : pvTowerInfty D_F k (pvTowerMap D_F i k (le_max_left i j) x) = z₁ := by
      rw [pvTowerInfty_comp_map, hx]
    have hz₂ : pvTowerInfty D_F k (pvTowerMap D_F j k (le_max_right i j) y) = z₂ := by
      rw [pvTowerInfty_comp_map, hy]
    have h1 := pvTowerInfty_deriv_wellDef D_F
      ((exists_of_completePVClosure D_F z₁).choose_spec.choose_spec.trans hz₁.symm)
    have h2 := pvTowerInfty_deriv_wellDef D_F
      ((exists_of_completePVClosure D_F z₂).choose_spec.choose_spec.trans hz₂.symm)
    have h12_eq : pvTowerInfty D_F k
        (pvTowerMap D_F i k (le_max_left i j) x *
          pvTowerMap D_F j k (le_max_right i j) y) = z₁ * z₂ := by
      rw [map_mul, hz₁, hz₂]
    have h12 := pvTowerInfty_deriv_wellDef D_F
      ((exists_of_completePVClosure D_F (z₁ * z₂)).choose_spec.choose_spec.trans h12_eq.symm)
    change pvTowerInfty D_F _ _ = z₁ • pvTowerInfty D_F _ _ + z₂ • pvTowerInfty D_F _ _
    rw [h12, h1, h2, (pvTowerDeriv D_F k).leibniz]
    simp only [smul_eq_mul, map_add, map_mul, hz₁, hz₂]

/-- Compatibility of `pvTowerInfty` with derivations. -/
@[simp]
theorem pvTowerInfty_deriv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) (x : PVTower D_F i) :
    completePVClosureDeriv D_F (pvTowerInfty D_F i x) =
      pvTowerInfty D_F i (pvTowerDeriv D_F i x) :=
  pvTowerInfty_deriv_wellDef D_F
    (exists_of_completePVClosure D_F (pvTowerInfty D_F i x)).choose_spec.choose_spec

/-- Universal colimit ring homomorphism out of `CompletePVClosure D_F` induced by a compatible
family `g : ∀ i, PVTower D_F i →+* P`. -/
noncomputable def completePVClosure_lift {F : Type u} {P : Type*} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] [CommRing P]
    (g : ∀ i : ℕ, PVTower D_F i →+* P)
    (hg : ∀ i j (hij : i ≤ j) x, g j (pvTowerMap D_F i j hij x) = g i x) :
    CompletePVClosure D_F →+* P :=
  (Ring.DirectLimit.lift (PVTower D_F)
    (fun i j h => (pvTowerMap D_F i j h : PVTower D_F i → PVTower D_F j)) P g hg).comp
    (completePVClosureRingEquiv D_F).symm.toRingHom

/-- Evaluating `completePVClosure_lift` on `pvTowerInfty D_F i x` gives `g i x`. -/
@[simp]
theorem completePVClosure_lift_of {F : Type u} {P : Type*} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] [CommRing P]
    (g : ∀ i : ℕ, PVTower D_F i →+* P)
    (hg : ∀ i j (hij : i ≤ j) x, g j (pvTowerMap D_F i j hij x) = g i x)
    (i : ℕ) (x : PVTower D_F i) :
    completePVClosure_lift D_F g hg (pvTowerInfty D_F i x) = g i x := by
  change Ring.DirectLimit.lift _ _ P g hg ((completePVClosureRingEquiv D_F).symm
    (completePVClosureRingEquiv D_F (Ring.DirectLimit.of _ _ i x))) = g i x
  rw [(completePVClosureRingEquiv D_F).symm_apply_apply, Ring.DirectLimit.lift_of]

/-- Extensionality for ring homomorphisms out of `CompletePVClosure D_F`. -/
theorem completePVClosure_hom_ext {F : Type u} {P : Type*} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] [CommRing P]
    {φ₁ φ₂ : CompletePVClosure D_F →+* P}
    (h : ∀ i : ℕ, φ₁.comp (pvTowerInfty D_F i).toRingHom =
      φ₂.comp (pvTowerInfty D_F i).toRingHom) :
    φ₁ = φ₂ := by
  ext z
  obtain ⟨i, x, rfl⟩ := exists_of_completePVClosure D_F z
  exact congrArg (fun f : PVTower D_F i →+* P => f x) (h i)

/-- A compatible family of differential ring homomorphisms lifts to a differential ring
homomorphism out of `CompletePVClosure D_F`. -/
theorem completePVClosure_lift_deriv {F : Type u} {P : Type*} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] [CommRing P]
    {D_P : Derivation ℤ P P} (g : ∀ i : ℕ, PVTower D_F i →+* P)
    (hg : ∀ i j (hij : i ≤ j) x, g j (pvTowerMap D_F i j hij x) = g i x)
    (hg_diff : ∀ i x, g i (pvTowerDeriv D_F i x) = D_P (g i x)) (z : CompletePVClosure D_F) :
    completePVClosure_lift D_F g hg (completePVClosureDeriv D_F z) =
      D_P (completePVClosure_lift D_F g hg z) := by
  obtain ⟨i, x, rfl⟩ := exists_of_completePVClosure D_F z
  rw [pvTowerInfty_deriv, completePVClosure_lift_of, completePVClosure_lift_of, hg_diff]

/-- Stage `i` viewed as an intermediate field `pvTowerSubfield D_F i` inside
`CompletePVClosure D_F`. -/
noncomputable def pvTowerSubfield {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    IntermediateField F (CompletePVClosure D_F) :=
  (pvTowerInfty D_F i).fieldRange

/-- Definitional formula for `pvTowerSubfield D_F i`. -/
theorem pvTowerSubfield_def {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    pvTowerSubfield D_F i = (pvTowerInfty D_F i).fieldRange := by rfl

/-- Membership characterization for `pvTowerSubfield D_F i`. -/
@[simp, grind =]
theorem mem_pvTowerSubfield_iff {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield] {i : ℕ}
    {z : CompletePVClosure D_F} :
    z ∈ pvTowerSubfield D_F i ↔ ∃ x : PVTower D_F i, pvTowerInfty D_F i x = z := by
  exact Iff.rfl

/-- Stage `0` inside `CompletePVClosure D_F` is the bottom intermediate field `⊥`. -/
@[simp]
theorem pvTowerSubfield_zero {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    pvTowerSubfield D_F 0 = ⊥ := by
  ext z
  rw [mem_pvTowerSubfield_iff, IntermediateField.mem_bot]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨(pvTowerZeroEquiv D_F).symm x, ?_⟩
    rw [← pvTowerInfty_zero, (pvTowerZeroEquiv D_F).apply_symm_apply]
  · rintro ⟨f, rfl⟩
    exact ⟨pvTowerZeroEquiv D_F f, pvTowerInfty_zero D_F f⟩

/-- The tower subfields `pvTowerSubfield D_F i` are monotone in `i`. -/
theorem pvTowerSubfield_mono {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {i j : ℕ} (hij : i ≤ j) :
    pvTowerSubfield D_F i ≤ pvTowerSubfield D_F j := by
  rintro z hz
  obtain ⟨x, rfl⟩ := mem_pvTowerSubfield_iff.mp hz
  exact mem_pvTowerSubfield_iff.mpr ⟨pvTowerMap D_F i j hij x, pvTowerInfty_comp_map D_F hij x⟩

/-- Every stage `pvTowerSubfield D_F i` is a differential intermediate field of
`(CompletePVClosure D_F, completePVClosureDeriv D_F)`. -/
theorem isDifferentialIntermediateField_pvTowerSubfield {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    (pvTowerSubfield D_F i).IsDifferentialIntermediateField (completePVClosureDeriv D_F) := by
  rintro z hz
  obtain ⟨x, rfl⟩ := mem_pvTowerSubfield_iff.mp hz
  exact mem_pvTowerSubfield_iff.mpr ⟨pvTowerDeriv D_F i x, (pvTowerInfty_deriv D_F i x).symm⟩

/-- `CompletePVClosure D_F` is the union (supremum) of the tower subfields
`pvTowerSubfield D_F i`. -/
theorem iSup_pvTowerSubfield_eq_top {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    ⨆ i : ℕ, pvTowerSubfield D_F i = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨i, x, rfl⟩ := exists_of_completePVClosure D_F z
  exact le_iSup (pvTowerSubfield D_F) i (mem_pvTowerSubfield_iff.mpr ⟨x, rfl⟩)

/-- Every finite subset of `CompletePVClosure D_F` is contained in some tower stage
`pvTowerSubfield D_F k`. -/
theorem exists_tower_stage_finset_completePVClosure {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield]
    (X : Finset (CompletePVClosure D_F)) :
    ∃ k : ℕ, (X : Set (CompletePVClosure D_F)) ⊆
      (pvTowerSubfield D_F k : Set (CompletePVClosure D_F)) := by
  classical
  induction X using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert x s _ ih =>
    obtain ⟨k₁, x₀, hx⟩ := exists_of_completePVClosure D_F x
    obtain ⟨k₂, hs⟩ := ih
    refine ⟨max k₁ k₂, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hy) with rfl | hys
    · exact pvTowerSubfield_mono D_F (le_max_left k₁ k₂) (mem_pvTowerSubfield_iff.mpr ⟨x₀, hx⟩)
    · exact pvTowerSubfield_mono D_F (le_max_right k₁ k₂) (hs hys)

private noncomputable def pvTowerInftyRangeEquiv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    PVTower D_F i ≃+* pvTowerSubfield D_F i :=
  RingEquiv.ofBijective
    ((pvTowerInfty D_F i).toRingHom.codRestrict (pvTowerSubfield D_F i).toSubring fun x =>
      mem_pvTowerSubfield_iff.mpr ⟨x, rfl⟩)
    ⟨fun _ _ h => pvTowerInfty_injective D_F i (congrArg Subtype.val h),
     fun ⟨_, hz⟩ => let ⟨x, hx⟩ := mem_pvTowerSubfield_iff.mp hz; ⟨x, Subtype.ext hx⟩⟩

/-- Each stage `pvTowerSubfield D_F (i + 1)` is a single-step Picard--Vessiot closure of
`pvTowerSubfield D_F i`. -/
theorem isPVClosure_pvTowerSubfield_succ {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    let h_i := isDifferentialIntermediateField_pvTowerSubfield D_F i
    let h_succ := isDifferentialIntermediateField_pvTowerSubfield D_F (i + 1)
    let _ : Algebra (pvTowerSubfield D_F i) (pvTowerSubfield D_F (i + 1)) :=
      (IntermediateField.inclusion (pvTowerSubfield_mono D_F (Nat.le_succ i))).toRingHom.toAlgebra
    IsPVClosure h_i.restrictDerivation h_succ.restrictDerivation := by
  let h_i := isDifferentialIntermediateField_pvTowerSubfield D_F i
  let h_succ := isDifferentialIntermediateField_pvTowerSubfield D_F (i + 1)
  let _ : Algebra (PVTower D_F i) (PVTower D_F (i + 1)) := (pvTowerStepMap D_F i).toAlgebra
  let _ : Algebra (pvTowerSubfield D_F i) (pvTowerSubfield D_F (i + 1)) :=
    (IntermediateField.inclusion (pvTowerSubfield_mono D_F (Nat.le_succ i))).toRingHom.toAlgebra
  exact isPVClosure_of_ringEquiv
    (pvTowerInftyRangeEquiv D_F i) (pvTowerInftyRangeEquiv D_F (i + 1))
    (fun x => Subtype.ext (pvTowerInfty_deriv D_F i x).symm)
    (fun y => Subtype.ext (pvTowerInfty_deriv D_F (i + 1) y).symm)
    (fun x => Subtype.ext (pvTowerInfty_step D_F i x))
    (isPVClosure_pvTowerStep D_F i)

/-- `(CompletePVClosure D_F, completePVClosureDeriv D_F)` is a differential extension of
`(F, D_F)`. -/
theorem isDiffExtension_completePVClosure {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    IsDiffExtension D_F (completePVClosureDeriv D_F) := fun f => by
  rw [← pvTowerInfty_zero, pvTowerInfty_deriv, pvTowerZeroEquiv_deriv, pvTowerInfty_zero]

/-- `CompletePVClosure D_F` introduces no new constants over `(F, D_F)`. -/
theorem hasNoNewConstants_completePVClosure {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    Derivation.HasNoNewConstants D_F (completePVClosureDeriv D_F) := fun c hc => by
  obtain ⟨i, x, rfl⟩ := exists_of_completePVClosure D_F c
  have hx : x ∈ (pvTowerDeriv D_F i).constantSubring := by
    rw [Derivation.mem_constantSubring_iff]
    apply pvTowerInfty_injective D_F i
    rw [map_zero, ← pvTowerInfty_deriv]
    exact Derivation.mem_constantSubring_iff.mp hc
  obtain ⟨c₀, hc₀, hc₀_eq⟩ := hasNoNewConstants_pvTower D_F i x hx
  refine ⟨c₀, hc₀, ?_⟩
  rw [← hc₀_eq]
  exact ((pvTowerInfty D_F i).commutes c₀).symm

/-- The constant subfield of `CompletePVClosure D_F` is algebraically closed. -/
theorem isAlgClosed_constantSubfield_completePVClosure {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    IsAlgClosed (completePVClosureDeriv D_F).constantSubfield :=
  isAlgClosed_constantSubfield_of_hasNoNewConstants
    (isDiffExtension_completePVClosure D_F) (hasNoNewConstants_completePVClosure D_F)

/-- Every monic homogeneous linear differential equation over `CompletePVClosure D_F` has a full
solution set in `CompletePVClosure D_F`. -/
theorem hasFullSolutionSet_completePVClosure {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield]
    {n : ℕ} (a : Fin n → CompletePVClosure D_F) :
    HasFullSolutionSet (completePVClosureDeriv D_F) a := by
  classical
  let X : Finset (CompletePVClosure D_F) := Finset.univ.image a
  obtain ⟨k, hk⟩ := exists_tower_stage_finset_completePVClosure D_F X
  have ha_mem : ∀ j : Fin n, a j ∈ pvTowerSubfield D_F k := fun j =>
    hk (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  let a' : Fin n → PVTower D_F k := fun j => (mem_pvTowerSubfield_iff.mp (ha_mem j)).choose
  have ha' : ∀ j : Fin n, pvTowerInfty D_F k (a' j) = a j := fun j =>
    (mem_pvTowerSubfield_iff.mp (ha_mem j)).choose_spec
  let _ : Algebra (PVTower D_F k) (PVTower D_F (k + 1)) := (pvTowerStepMap D_F k).toAlgebra
  have hfull_k1 : HasFullSolutionSet (pvTowerDeriv D_F (k + 1)) a' :=
    (isPVClosure_iff.mp (isPVClosure_pvTowerStep D_F k)).2.2.1 a'
  rw [hasFullSolutionSet_iff] at hfull_k1 ⊢
  let φ := pvTowerInfty D_F (k + 1)
  have hiter : ∀ (r : ℕ) (x : PVTower D_F (k + 1)),
      φ ((pvTowerDeriv D_F (k + 1) : PVTower D_F (k + 1) → PVTower D_F (k + 1))^[r] x) =
        (completePVClosureDeriv D_F : CompletePVClosure D_F → CompletePVClosure D_F)^[r]
          (φ x) := fun r x => by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      dsimp only [φ]
      rw [← pvTowerInfty_deriv]
      exact congrArg (completePVClosureDeriv D_F) ih
  have hsol : ∀ x : PVTower D_F (k + 1),
      x ∈ solutionSpace (pvTowerDeriv D_F (k + 1)) a' →
        φ x ∈ solutionSpace (completePVClosureDeriv D_F) a := fun x hx => by
    rw [mem_solutionSpace_iff, monicLinearDiffOp_apply] at hx ⊢
    have hcoeff : ∀ j : Fin n, φ (algebraMap (PVTower D_F k) (PVTower D_F (k + 1)) (a' j)) =
        a j := fun j => by
      change pvTowerInfty D_F (k + 1) (pvTowerStepMap D_F k (a' j)) = a j
      rw [pvTowerInfty_step, ha' j]
    simpa only [map_zero, map_add, map_sum, map_mul, hiter, hcoeff,
      Algebra.algebraMap_self, RingHom.id_apply] using congrArg φ hx
  have := finiteDimensional_solutionSpace (pvTowerDeriv D_F (k + 1)) a'
  let b := Module.finBasisOfFinrankEq (pvTowerDeriv D_F (k + 1)).constantSubfield
    (solutionSpace (pvTowerDeriv D_F (k + 1)) a') hfull_k1
  let v : Fin n → solutionSpace (completePVClosureDeriv D_F) a :=
    fun j => ⟨φ (b j : PVTower D_F (k + 1)), hsol _ (b j).2⟩
  have hv_li : LinearIndependent (completePVClosureDeriv D_F).constantSubfield v := by
    rw [linearIndependent_iff']; intro s g hsum j hj
    have hg_all : ∀ i, ∃ c₀ : D_F.constantSubfield,
        algebraMap F (CompletePVClosure D_F) c₀.1 = (g i : CompletePVClosure D_F) := fun i =>
      let ⟨c₀, hc₀, hc₀_eq⟩ := hasNoNewConstants_completePVClosure D_F (g i : CompletePVClosure D_F)
        (Derivation.mem_constantSubring_iff.mpr (Derivation.mem_constantSubfield_iff.mp (g i).2))
      ⟨⟨c₀, hc₀⟩, hc₀_eq⟩
    choose c₀ hc₀ using hg_all
    let c₁ : Fin n → (pvTowerDeriv D_F (k + 1)).constantSubfield := fun i =>
      ⟨algebraMap F (PVTower D_F (k + 1)) (c₀ i).1, by
        rw [Derivation.mem_constantSubfield_iff, isDiffExtension_pvTower,
          Derivation.mem_constantSubfield_iff.mp (c₀ i).2, map_zero]⟩
    have hsum₁ : ∑ i ∈ s, c₁ i • b i = 0 := Subtype.ext <| pvTowerInfty_injective D_F (k + 1) <| by
      rw [ZeroMemClass.coe_zero, map_zero]
      have h0 := congrArg (fun x : solutionSpace (completePVClosureDeriv D_F) a =>
        (x : CompletePVClosure D_F)) hsum
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero] at h0
      rw [Submodule.coe_sum, map_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans h0
      change φ (algebraMap F (PVTower D_F (k + 1)) (c₀ i).1 * (b i : PVTower D_F (k + 1))) =
        (g i : CompletePVClosure D_F) * φ (b i : PVTower D_F (k + 1))
      rw [map_mul, φ.commutes, hc₀ i]
    have hlin := linearIndependent_iff'.mp b.linearIndependent s c₁ hsum₁ j hj
    exact Subtype.ext <| by
      rw [← hc₀ j]
      have h := congrArg (fun c : (pvTowerDeriv D_F (k + 1)).constantSubfield =>
        φ (c : PVTower D_F (k + 1))) hlin
      simpa only [c₁, ZeroMemClass.coe_zero, map_zero, AlgHom.commutes] using h
  have := finiteDimensional_solutionSpace (completePVClosureDeriv D_F) a
  exact le_antisymm (finrank_solutionSpace_le (completePVClosureDeriv D_F) a)
    (by simpa using hv_li.fintype_card_le_finrank)

private lemma isPicardVessiotExtFor_of_ringEquiv {F₁ F₂ E₁ E₂ : Type*}
    [Field F₁] [Field F₂] [Field E₁] [Field E₂] [Algebra F₁ E₁] [Algebra F₂ E₂]
    {D_F₁ : Derivation ℤ F₁ F₁} {D_F₂ : Derivation ℤ F₂ F₂}
    {D_E₁ : Derivation ℤ E₁ E₁} {D_E₂ : Derivation ℤ E₂ E₂}
    (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (heF : ∀ x : F₁, eF (D_F₁ x) = D_F₂ (eF x))
    (heE : ∀ y : E₁, eE (D_E₁ y) = D_E₂ (eE y))
    (hcomm : ∀ f : F₁, eE (algebraMap F₁ E₁ f) = algebraMap F₂ E₂ (eF f))
    {n : ℕ} {a : Fin n → F₁} (hPV : IsPicardVessiotExtFor D_F₁ D_E₁ a) :
    IsPicardVessiotExtFor D_F₂ D_E₂ (eF ∘ a) := by
  obtain ⟨h_ext₁, h_nnc₁, hfull₁, hgen₁⟩ := isPicardVessiotExtFor_iff.mp hPV
  rw [isPicardVessiotExtFor_iff]
  refine ⟨fun f₂ => ?_, fun c hc => ?_, ?_, ?_⟩
  · have h1 := hcomm (eF.symm f₂)
    rw [eF.apply_symm_apply] at h1
    rw [← h1, ← heE, h_ext₁, hcomm, heF, eF.apply_symm_apply]
  · have hc₁ : eE.symm c ∈ D_E₁.constantSubring := by
      rw [Derivation.mem_constantSubring_iff]
      apply eE.injective
      rw [heE, eE.apply_symm_apply, map_zero, Derivation.mem_constantSubring_iff.mp hc]
    obtain ⟨c₀, hc₀, hc₀_eq⟩ := h_nnc₁ (eE.symm c) hc₁
    refine ⟨eF c₀, ?_, ?_⟩
    · rw [Derivation.mem_constantSubfield_iff, ← heF,
        Derivation.mem_constantSubfield_iff.mp hc₀, map_zero]
    · rw [← hcomm, hc₀_eq, eE.apply_symm_apply]
  · have hfull_comp := hasFullSolutionSet_of_ringEquiv eE heE
      (a := fun j => algebraMap F₁ E₁ (a j)) ?_
    · have hsol_eq : solutionSpace (F := F₂) D_E₂ (eF ∘ a) =
          solutionSpace (F := E₂) D_E₂ (eE ∘ fun j => algebraMap F₁ E₁ (a j)) := by
        ext y
        simp only [mem_solutionSpace_iff, monicLinearDiffOp_apply, Function.comp_apply,
          Algebra.algebraMap_self, RingHom.id_apply, hcomm]
      rw [hasFullSolutionSet_iff, hsol_eq]
      exact hfull_comp
    · have hsol_eq : solutionSpace (F := E₁) D_E₁ (fun j => algebraMap F₁ E₁ (a j)) =
          solutionSpace (F := F₁) D_E₁ a := by
        ext y; simp [mem_solutionSpace_iff, monicLinearDiffOp_apply]
      rw [hasFullSolutionSet_iff, hsol_eq]
      exact hfull₁
  · refine diffAdjoin_eq_top_of_ringEquiv eF eE heF heE hcomm h_ext₁ ?_ hgen₁
    intro x hx
    have hiter : ∀ (k : ℕ) (z : E₁),
        eE ((D_E₁ : E₁ → E₁)^[k] z) = (D_E₂ : E₂ → E₂)^[k] (eE z) := fun k z => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heE, ih]
    rw [SetLike.mem_coe, mem_solutionSpace_iff, monicLinearDiffOp_apply] at hx ⊢
    simpa only [map_zero, map_add, map_sum, map_mul, hcomm, hiter, Function.comp_apply] using
      congrArg eE hx

/-- Every finite subset of `pvTowerSubfield D_F (k + 1)` lies in a Picard--Vessiot intermediate
subfield between `pvTowerSubfield D_F k` and `pvTowerSubfield D_F (k + 1)`. -/
theorem exists_isPVSubfieldStep_finset_pvTowerSubfield {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {k : ℕ}
    (X : Finset (CompletePVClosure D_F))
    (hX : (X : Set (CompletePVClosure D_F)) ⊆
      (pvTowerSubfield D_F (k + 1) : Set (CompletePVClosure D_F))) :
    ∃ M : IntermediateField F (CompletePVClosure D_F),
      pvTowerSubfield D_F k ≤ M ∧ M ≤ pvTowerSubfield D_F (k + 1) ∧
      IsPVSubfieldStep (completePVClosureDeriv D_F) (pvTowerSubfield D_F k) M ∧
      (X : Set (CompletePVClosure D_F)) ⊆ (M : Set (CompletePVClosure D_F)) := by
  classical
  let e_succ : PVClosure (pvTowerDeriv D_F k) ≃+* pvTowerSubfield D_F (k + 1) :=
    (pvTowerStepEquiv D_F k).trans (pvTowerInftyRangeEquiv D_F (k + 1))
  have he_succ_deriv : ∀ y : PVClosure (pvTowerDeriv D_F k),
      (isDifferentialIntermediateField_pvTowerSubfield D_F (k + 1)).restrictDerivation
        (e_succ y) = e_succ (pvClosureDeriv (pvTowerDeriv D_F k) y) := fun y => Subtype.ext <| by
    change completePVClosureDeriv D_F (pvTowerInfty D_F (k + 1) (pvTowerStepEquiv D_F k y)) =
      pvTowerInfty D_F (k + 1) (pvTowerStepEquiv D_F k (pvClosureDeriv (pvTowerDeriv D_F k) y))
    rw [pvTowerInfty_deriv, pvTowerStepEquiv_deriv]
  have he_succ_alg : ∀ x : PVTower D_F k,
      (e_succ (algebraMap (PVTower D_F k) (PVClosure (pvTowerDeriv D_F k)) x)).1 =
        pvTowerInfty D_F k x := fun x => by
    change pvTowerInfty D_F (k + 1) (pvTowerStepEquiv D_F k
        (algebraMap (PVTower D_F k) (PVClosure (pvTowerDeriv D_F k)) x)) =
      pvTowerInfty D_F k x
    rw [pvTowerStepEquiv_algebraMap, pvTowerInfty_step]
  let S : Finset (PVClosure (pvTowerDeriv D_F k)) :=
    X.attach.image fun z => e_succ.symm ⟨z.1, hX z.2⟩
  obtain ⟨M₀, hM₀_PV, hSM₀⟩ :=
    exists_isPicardVessiotSubfield_finset_pvClosure (pvTowerDeriv D_F k) S
  obtain ⟨_, hbot, _, hM₀_diff, n, a, hPV₀⟩ := isPicardVessiotSubfield_iff.mp hM₀_PV
  let M : IntermediateField F (CompletePVClosure D_F) :=
    { carrier := {z : CompletePVClosure D_F |
        ∃ hz : z ∈ pvTowerSubfield D_F (k + 1), e_succ.symm ⟨z, hz⟩ ∈ M₀}
      zero_mem' := ⟨(pvTowerSubfield D_F (k + 1)).zero_mem, by
        rw [show (⟨0, (pvTowerSubfield D_F (k + 1)).zero_mem⟩ :
          pvTowerSubfield D_F (k + 1)) = 0 from rfl, map_zero]; exact M₀.zero_mem⟩
      one_mem' := ⟨(pvTowerSubfield D_F (k + 1)).one_mem, by
        rw [show (⟨1, (pvTowerSubfield D_F (k + 1)).one_mem⟩ :
          pvTowerSubfield D_F (k + 1)) = 1 from rfl, map_one]; exact M₀.one_mem⟩
      add_mem' := fun {u v} ⟨hu, huM⟩ ⟨hv, hvM⟩ =>
        ⟨(pvTowerSubfield D_F (k + 1)).add_mem hu hv, by
          rw [show (⟨u + v, (pvTowerSubfield D_F (k + 1)).add_mem hu hv⟩ :
            pvTowerSubfield D_F (k + 1)) = ⟨u, hu⟩ + ⟨v, hv⟩ from rfl, map_add]
          exact M₀.add_mem huM hvM⟩
      mul_mem' := fun {u v} ⟨hu, huM⟩ ⟨hv, hvM⟩ =>
        ⟨(pvTowerSubfield D_F (k + 1)).mul_mem hu hv, by
          rw [show (⟨u * v, (pvTowerSubfield D_F (k + 1)).mul_mem hu hv⟩ :
            pvTowerSubfield D_F (k + 1)) = ⟨u, hu⟩ * ⟨v, hv⟩ from rfl, map_mul]
          exact M₀.mul_mem huM hvM⟩
      inv_mem' := fun {u} ⟨hu, huM⟩ =>
        ⟨(pvTowerSubfield D_F (k + 1)).inv_mem hu, by
          rw [show (⟨u⁻¹, (pvTowerSubfield D_F (k + 1)).inv_mem hu⟩ :
            pvTowerSubfield D_F (k + 1)) = (⟨u, hu⟩)⁻¹ from rfl, map_inv₀]
          exact M₀.inv_mem huM⟩
      algebraMap_mem' := fun f =>
        ⟨(pvTowerSubfield D_F (k + 1)).algebraMap_mem f, by
          have heq : (⟨algebraMap F (CompletePVClosure D_F) f,
              (pvTowerSubfield D_F (k + 1)).algebraMap_mem f⟩ :
              pvTowerSubfield D_F (k + 1)) =
              e_succ (algebraMap (PVTower D_F k) (PVClosure (pvTowerDeriv D_F k))
                (algebraMap F (PVTower D_F k) f)) := Subtype.ext <| by
            rw [he_succ_alg, AlgHom.commutes]
          rw [heq, e_succ.symm_apply_apply]
          exact M₀.algebraMap_mem _⟩ }
  have hk_le_M : pvTowerSubfield D_F k ≤ M := fun z hz => by
    obtain ⟨x, rfl⟩ := mem_pvTowerSubfield_iff.mp hz
    refine ⟨pvTowerSubfield_mono D_F (Nat.le_succ k) hz, ?_⟩
    have heq : (⟨pvTowerInfty D_F k x, pvTowerSubfield_mono D_F (Nat.le_succ k) hz⟩ :
        pvTowerSubfield D_F (k + 1)) =
        e_succ (algebraMap (PVTower D_F k) (PVClosure (pvTowerDeriv D_F k)) x) :=
      Subtype.ext (he_succ_alg x).symm
    rw [heq, e_succ.symm_apply_apply]
    exact M₀.algebraMap_mem x
  have hM_diff : M.IsDifferentialIntermediateField (completePVClosureDeriv D_F) := by
    rintro z ⟨hz, hzM⟩
    refine ⟨isDifferentialIntermediateField_pvTowerSubfield D_F (k + 1) hz, ?_⟩
    have heq : (⟨completePVClosureDeriv D_F z,
        isDifferentialIntermediateField_pvTowerSubfield D_F (k + 1) hz⟩ :
        pvTowerSubfield D_F (k + 1)) =
        (isDifferentialIntermediateField_pvTowerSubfield D_F (k + 1)).restrictDerivation
          ⟨z, hz⟩ := rfl
    rw [heq, ← e_succ.apply_symm_apply ⟨z, hz⟩, he_succ_deriv, e_succ.symm_apply_apply]
    exact hM₀_diff hzM
  refine ⟨M, hk_le_M, fun _ ⟨hz, _⟩ => hz,
    ⟨hk_le_M, isDifferentialIntermediateField_pvTowerSubfield D_F k, hM_diff, ?_⟩,
    fun z hz => ⟨hX hz, hSM₀ (Finset.mem_coe.mpr (Finset.mem_image.mpr
      ⟨⟨z, Finset.mem_coe.mp hz⟩, Finset.mem_attach _ _, rfl⟩))⟩⟩
  let _ : Algebra (pvTowerSubfield D_F k) M :=
    (IntermediateField.inclusion hk_le_M).toRingHom.toAlgebra
  let _ : Algebra (⊥ : IntermediateField (PVTower D_F k) (PVClosure (pvTowerDeriv D_F k))) M₀ :=
    (IntermediateField.inclusion (bot_le :
      (⊥ : IntermediateField (PVTower D_F k) (PVClosure (pvTowerDeriv D_F k))) ≤
        M₀)).toRingHom.toAlgebra
  let eBot : (⊥ : IntermediateField (PVTower D_F k) (PVClosure (pvTowerDeriv D_F k))) ≃+*
      pvTowerSubfield D_F k :=
    RingEquiv.ofBijective
      ({ toFun := fun u => ⟨(e_succ u.1).1, by
           obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp u.2
           rw [← hx, he_succ_alg]
           exact mem_pvTowerSubfield_iff.mpr ⟨x, rfl⟩⟩
         map_one' := Subtype.ext (by simp)
         map_mul' := fun _ _ => Subtype.ext (by simp)
         map_zero' := Subtype.ext (by simp)
         map_add' := fun _ _ => Subtype.ext (by simp) } :
        (⊥ : IntermediateField (PVTower D_F k) (PVClosure (pvTowerDeriv D_F k))) →+*
          pvTowerSubfield D_F k)
      ⟨fun _ _ h => Subtype.ext <| e_succ.injective <| Subtype.ext <|
         congrArg (Subtype.val : pvTowerSubfield D_F k → CompletePVClosure D_F) h,
       fun ⟨_, hz⟩ => by
         obtain ⟨x, rfl⟩ := mem_pvTowerSubfield_iff.mp hz
         refine ⟨⟨algebraMap _ _ x, (⊥ : IntermediateField _ _).algebraMap_mem x⟩,
           Subtype.ext (he_succ_alg x)⟩⟩
  let eM : M₀ ≃+* M :=
    RingEquiv.ofBijective
      ({ toFun := fun u => ⟨(e_succ u.1).1, ⟨(e_succ u.1).2, by
           rw [e_succ.symm_apply_apply]; exact u.2⟩⟩
         map_one' := Subtype.ext (by simp)
         map_mul' := fun _ _ => Subtype.ext (by simp)
         map_zero' := Subtype.ext (by simp)
         map_add' := fun _ _ => Subtype.ext (by simp) } : M₀ →+* M)
      ⟨fun _ _ h => Subtype.ext <| e_succ.injective <| Subtype.ext <|
         congrArg (Subtype.val : M → CompletePVClosure D_F) h,
       fun ⟨z, hz, hzM⟩ => ⟨⟨e_succ.symm ⟨z, hz⟩, hzM⟩,
         Subtype.ext (congrArg (Subtype.val : pvTowerSubfield D_F (k + 1) → CompletePVClosure D_F)
           (e_succ.apply_symm_apply ⟨z, hz⟩))⟩⟩
  have heBot_val : ∀ u : (⊥ : IntermediateField (PVTower D_F k) (PVClosure (pvTowerDeriv D_F k))),
      (eBot u).1 = (e_succ u.1).1 := fun _ => rfl
  have heM_val : ∀ u : M₀, (eM u).1 = (e_succ u.1).1 := fun _ => rfl
  have heBot_deriv : ∀ u : (⊥ : IntermediateField (PVTower D_F k)
      (PVClosure (pvTowerDeriv D_F k))),
      eBot (‹(⊥ : IntermediateField (PVTower D_F k)
        (PVClosure (pvTowerDeriv D_F k))).IsDifferentialIntermediateField
        (pvClosureDeriv (pvTowerDeriv D_F k))›.restrictDerivation u) =
        (isDifferentialIntermediateField_pvTowerSubfield D_F k).restrictDerivation (eBot u) :=
    fun u => Subtype.ext <| by
      rw [heBot_val, IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply,
        IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply, heBot_val]
      exact congrArg (Subtype.val : pvTowerSubfield D_F (k + 1) → CompletePVClosure D_F)
        (he_succ_deriv u.1).symm
  have heM_deriv : ∀ u : M₀,
      eM (hM₀_diff.restrictDerivation u) = hM_diff.restrictDerivation (eM u) := fun u =>
    Subtype.ext <| by
      rw [heM_val, IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply,
        IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply, heM_val]
      exact congrArg (Subtype.val : pvTowerSubfield D_F (k + 1) → CompletePVClosure D_F)
        (he_succ_deriv u.1).symm
  exact ⟨n, eBot ∘ a, isPicardVessiotExtFor_of_ringEquiv eBot eM heBot_deriv heM_deriv
    (fun f => Subtype.ext (show (eM (algebraMap _ M₀ f)).1 =
      (algebraMap (pvTowerSubfield D_F k) M (eBot f)).1 from rfl))
    hPV₀⟩

private lemma exists_isIPVSubfield_finset_pvTowerSubfield {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    ∀ (k : ℕ) (S : Finset (CompletePVClosure D_F)),
      (S : Set (CompletePVClosure D_F)) ⊆
        (pvTowerSubfield D_F k : Set (CompletePVClosure D_F)) →
      ∃ M : IntermediateField F (CompletePVClosure D_F),
        IsIPVSubfield D_F (completePVClosureDeriv D_F) M ∧
          M ≤ pvTowerSubfield D_F k ∧
          (S : Set (CompletePVClosure D_F)) ⊆ (M : Set (CompletePVClosure D_F)) := by
  classical
  intro k
  induction k with
  | zero =>
    intro S hS
    refine ⟨⊥, isIPVSubfield_bot (isDiffExtension_completePVClosure D_F), ?_, ?_⟩
    · rw [pvTowerSubfield_zero]
    · rwa [pvTowerSubfield_zero] at hS
  | succ k ih =>
    intro S hS
    obtain ⟨M, hk_le_M, hM_le_succ, hstep, hSM⟩ :=
      exists_isPVSubfieldStep_finset_pvTowerSubfield D_F S hS
    obtain ⟨_, hFk, hM, n, a, hPV⟩ := hstep
    let _ : Algebra (pvTowerSubfield D_F k) M :=
      (IntermediateField.inclusion hk_le_M).toRingHom.toAlgebra
    let a_ext : Fin n → CompletePVClosure D_F := fun j => (a j).1
    let L : IntermediateField F (CompletePVClosure D_F) :=
      diffAdjoin F (completePVClosureDeriv D_F)
        (solutionSpace (completePVClosureDeriv D_F) a_ext : Set (CompletePVClosure D_F))
    have ha_M : ∀ j : Fin n, a_ext j ∈ M := fun j => hk_le_M (a j).2
    have hfull_M : HasFullSolutionSet hM.restrictDerivation
        (fun j => (⟨a_ext j, ha_M j⟩ : M)) := by
      have hsol_eq : solutionSpace (F := ↥M) hM.restrictDerivation
          (fun j => (⟨a_ext j, ha_M j⟩ : M)) =
          solutionSpace (F := ↥(pvTowerSubfield D_F k)) hM.restrictDerivation a := by
        ext y; rfl
      rw [hasFullSolutionSet_iff, hsol_eq]
      exact (isPicardVessiotExtFor_iff.mp hPV).2.2.1
    have hL_diff := isDifferentialIntermediateField_diffAdjoin
      (isDiffExtension_completePVClosure D_F)
      (solutionSpace (completePVClosureDeriv D_F) a_ext : Set (CompletePVClosure D_F))
    have hL_le_M : L ≤ M := (diffAdjoin_le_iff hM).mpr <|
      solutionSpace_sub_of_hasFullSolutionSet (isDiffExtension_completePVClosure D_F)
        (hasNoNewConstants_completePVClosure D_F) hM ha_M hfull_M
    have hM_eq : M = pvTowerSubfield D_F k ⊔ L := by
      refine le_antisymm ?_ (sup_le hk_le_M hL_le_M)
      let K_M : IntermediateField (pvTowerSubfield D_F k) M :=
        { carrier := {y : M | y.1 ∈ pvTowerSubfield D_F k ⊔ L}
          zero_mem' := (pvTowerSubfield D_F k ⊔ L).zero_mem
          one_mem' := (pvTowerSubfield D_F k ⊔ L).one_mem
          add_mem' := fun {u v} hu hv => (pvTowerSubfield D_F k ⊔ L).add_mem hu hv
          mul_mem' := fun {u v} hu hv => (pvTowerSubfield D_F k ⊔ L).mul_mem hu hv
          inv_mem' := fun {u} hu => (pvTowerSubfield D_F k ⊔ L).inv_mem hu
          algebraMap_mem' := fun y =>
            (le_sup_left : pvTowerSubfield D_F k ≤ pvTowerSubfield D_F k ⊔ L) y.2 }
      have hKM_diff : K_M.IsDifferentialIntermediateField hM.restrictDerivation := fun y hy =>
        isDifferentialIntermediateField_sup hFk hL_diff hy
      have hsol_le_KM : diffAdjoin (pvTowerSubfield D_F k) hM.restrictDerivation
          (solutionSpace hM.restrictDerivation a : Set M) ≤ K_M := by
        refine (diffAdjoin_le_iff hKM_diff).mpr fun y hy =>
          (le_sup_right : L ≤ pvTowerSubfield D_F k ⊔ L)
            (subset_diffAdjoin (completePVClosureDeriv D_F) _ ?_)
        rw [SetLike.mem_coe, mem_solutionSpace_iff, monicLinearDiffOp_apply] at hy ⊢
        have hiter : ∀ (r : ℕ) (z : M),
            ((hM.restrictDerivation : M → M)^[r] z : CompletePVClosure D_F) =
              (completePVClosureDeriv D_F :
                CompletePVClosure D_F → CompletePVClosure D_F)^[r] z.1 := fun r =>
          Nat.rec (fun _ => rfl) (fun _ ihr z => by
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihr z]; rfl) r
        have ha_alg : ∀ j : Fin n,
            ((algebraMap (pvTowerSubfield D_F k) M (a j) : M) : CompletePVClosure D_F) =
              a_ext j := fun _ => rfl
        simpa [IntermediateField.coe_sum, hiter, ha_alg] using congrArg Subtype.val hy
      rw [(isPicardVessiotExtFor_iff.mp hPV).2.2.2, top_le_iff] at hsol_le_KM
      intro z hz
      exact (hsol_le_KM ▸ IntermediateField.mem_top : (⟨z, hz⟩ : M) ∈ K_M)
    let S_a : Finset (CompletePVClosure D_F) := Finset.univ.image a_ext
    have hS_a : (S_a : Set (CompletePVClosure D_F)) ⊆
        (pvTowerSubfield D_F k : Set (CompletePVClosure D_F)) := fun z hz => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz); exact (a j).2
    obtain ⟨N₀, hN₀_IPV, hN₀_le, hS_a_N₀⟩ := ih S_a hS_a
    let 𝒜 : Set (IntermediateField F (CompletePVClosure D_F)) :=
      {N | IsIPVSubfield D_F (completePVClosureDeriv D_F) N ∧
        N ≤ pvTowerSubfield D_F k ∧ N₀ ≤ N}
    have hdir : DirectedOn (· ≤ ·) 𝒜 := fun N₁ ⟨h1, hle1, h01⟩ N₂ ⟨h2, hle2, h02⟩ =>
      ⟨N₁ ⊔ N₂, ⟨isIPVSubfield_sup (isDiffExtension_completePVClosure D_F)
        (hasNoNewConstants_completePVClosure D_F) h1 h2, sup_le hle1 hle2, le_sup_of_le_left h01⟩,
        le_sup_left, le_sup_right⟩
    let U : IntermediateField F (CompletePVClosure D_F) :=
      { carrier := {z : CompletePVClosure D_F | ∃ N ∈ 𝒜, z ∈ N ⊔ L}
        zero_mem' := ⟨N₀, ⟨hN₀_IPV, hN₀_le, le_rfl⟩, (N₀ ⊔ L).zero_mem⟩
        one_mem' := ⟨N₀, ⟨hN₀_IPV, hN₀_le, le_rfl⟩, (N₀ ⊔ L).one_mem⟩
        add_mem' := fun {u v} ⟨N₁, hN₁, hu⟩ ⟨N₂, hN₂, hv⟩ =>
          let ⟨N₃, hN₃, h13, h23⟩ := hdir N₁ hN₁ N₂ hN₂
          ⟨N₃, hN₃, (N₃ ⊔ L).add_mem (sup_le_sup_right h13 L hu) (sup_le_sup_right h23 L hv)⟩
        mul_mem' := fun {u v} ⟨N₁, hN₁, hu⟩ ⟨N₂, hN₂, hv⟩ =>
          let ⟨N₃, hN₃, h13, h23⟩ := hdir N₁ hN₁ N₂ hN₂
          ⟨N₃, hN₃, (N₃ ⊔ L).mul_mem (sup_le_sup_right h13 L hu) (sup_le_sup_right h23 L hv)⟩
        inv_mem' := fun {u} ⟨N₁, hN₁, hu⟩ => ⟨N₁, hN₁, (N₁ ⊔ L).inv_mem hu⟩
        algebraMap_mem' := fun f => ⟨N₀, ⟨hN₀_IPV, hN₀_le, le_rfl⟩, (N₀ ⊔ L).algebraMap_mem f⟩ }
    have hFk_U : pvTowerSubfield D_F k ≤ U := fun y hy => by
      obtain ⟨Ny, hNy_IPV, hNy_le, hyNy⟩ := ih {y} (by simpa using hy)
      refine ⟨N₀ ⊔ Ny, ⟨isIPVSubfield_sup (isDiffExtension_completePVClosure D_F)
        (hasNoNewConstants_completePVClosure D_F) hN₀_IPV hNy_IPV,
        sup_le hN₀_le hNy_le, le_sup_left⟩, ?_⟩
      exact (le_sup_left : N₀ ⊔ Ny ≤ (N₀ ⊔ Ny) ⊔ L)
        ((le_sup_right : Ny ≤ N₀ ⊔ Ny) (hyNy (Finset.mem_coe.mpr (Finset.mem_singleton_self y))))
    have hL_U : L ≤ U := fun y hy =>
      ⟨N₀, ⟨hN₀_IPV, hN₀_le, le_rfl⟩, (le_sup_right : L ≤ N₀ ⊔ L) hy⟩
    have hex_N : ∀ T : Finset (CompletePVClosure D_F),
        (T : Set (CompletePVClosure D_F)) ⊆ (U : Set (CompletePVClosure D_F)) →
        ∃ N ∈ 𝒜, (T : Set (CompletePVClosure D_F)) ⊆
          ((N ⊔ L : IntermediateField F (CompletePVClosure D_F)) :
            Set (CompletePVClosure D_F)) := fun T => by
      induction T using Finset.induction_on with
      | empty => exact fun _ => ⟨N₀, ⟨hN₀_IPV, hN₀_le, le_rfl⟩, by simp⟩
      | insert z t _ iht =>
        intro hsub
        obtain ⟨N₁, hN₁, htN₁⟩ := iht fun w hw =>
          hsub (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hw)))
        obtain ⟨N₂, hN₂, hzN₂⟩ := hsub (Finset.mem_coe.mpr (Finset.mem_insert_self z t))
        obtain ⟨N₃, hN₃, h13, h23⟩ := hdir N₁ hN₁ N₂ hN₂
        refine ⟨N₃, hN₃, fun w hw => ?_⟩
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp hw) with rfl | hwt
        · exact sup_le_sup_right h23 L hzN₂
        · exact sup_le_sup_right h13 L (htN₁ hwt)
    obtain ⟨N, ⟨hN_IPV, hN_le, hN₀N⟩, hSN⟩ := hex_N S (hSM.trans (hM_eq ▸ sup_le hFk_U hL_U))
    have hN_diff := hN_IPV.1
    have hNL_diff := isDifferentialIntermediateField_sup hN_diff hL_diff
    let _ : Algebra N (N ⊔ L : IntermediateField F (CompletePVClosure D_F)) :=
      (IntermediateField.inclusion (le_sup_left : N ≤ N ⊔ L)).toRingHom.toAlgebra
    let a_N : Fin n → N := fun j =>
      ⟨a_ext j, hN₀N (hS_a_N₀ (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ j))))⟩
    have hPV_step : IsPicardVessiotExtFor hN_diff.restrictDerivation
        hNL_diff.restrictDerivation a_N :=
      isPicardVessiotExtFor_sup_diffAdjoin_solutionSpace (isDiffExtension_completePVClosure D_F)
        (hasNoNewConstants_completePVClosure D_F) hN_diff hNL_diff le_sup_left a_N
        (hasFullSolutionSet_completePVClosure D_F a_ext) rfl
    refine ⟨N ⊔ L, isIPVSubfield_of_isPVSubfieldStep (isDiffExtension_completePVClosure D_F)
      hN_IPV ⟨le_sup_left, hN_diff, hNL_diff, n, a_N, hPV_step⟩, ?_, hSN⟩
    exact (sup_le_sup_right hN_le L).trans (hM_eq ▸ hM_le_succ)

/-- `CompletePVClosure D_F` is a locally iterated Picard--Vessiot extension of `(F, D_F)`. -/
theorem isLIPV_completePVClosure {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    IsLIPV D_F (completePVClosureDeriv D_F) := by
  refine ⟨isDiffExtension_completePVClosure D_F, fun S => ?_⟩
  obtain ⟨k, hk⟩ := exists_tower_stage_finset_completePVClosure D_F S
  obtain ⟨M, hM, -, hSM⟩ := exists_isIPVSubfield_finset_pvTowerSubfield D_F k S hk
  exact ⟨M, hM, hSM⟩

end CompletePVClosureConstruction

end Papers.arxiv_2203_00705
