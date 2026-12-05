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

public import Papers.arxiv_2203_00705.CompleteClosureTower

/-!
# Universal Property and Characterization of the Complete Picard--Vessiot Closure

Intrinsic characterization (`IsCompletePVClosure`), universal extension property
(`exists_ringHom_of_completePVClosure`), uniqueness up to differential isomorphism (Theorem 1,
`\label{T:charFinfty}`), relativization to differential intermediate fields (Corollary 1,
`\label{C:EinftyIsFinfty}`), and embedded local Picard--Vessiot realization (Lemma 1,
`\label{L:PVofK}`), formalized in Lean with standard axioms.

## Main declarations

- `Papers.«arxiv-2203.00705».IsCompletePVClosure`,
  `Papers.«arxiv-2203.00705».isCompletePVClosure_def`,
  `Papers.«arxiv-2203.00705».isCompletePVClosure_iff`,
  `Papers.«arxiv-2203.00705».isCompletePVClosure_of_ringEquiv`,
  `Papers.«arxiv-2203.00705».isCompletePVClosure_completePVClosure`: intrinsic characterization of
  the complete Picard--Vessiot closure $F_\infty$ and verification for `CompletePVClosure D_F`.
- `Papers.«arxiv-2203.00705».exists_ringHom_of_completePVClosure`: universal extension of a
  differential ring homomorphism $f_0 : F_1 \to F_2$ to `CompletePVClosure D_F₁ →+* K` whenever
  $(K, D_K)$ is a no-new-constants extension of $F_2$ in which every monic linear differential
  equation over $K$ has a full solution set.
- `Papers.«arxiv-2203.00705».completePVClosure_diffAlgEquiv_of_isCompletePVClosure`,
  `Papers.«arxiv-2203.00705».exists_ringEquiv_of_completePVClosure`,
  `Papers.«arxiv-2203.00705».exists_diffAlgEquiv_of_isCompletePVClosure`: differential
  $F$-isomorphism with any complete Picard--Vessiot closure and transport of base differential
  isomorphisms.
- `Papers.«arxiv-2203.00705».isCompletePVClosure_of_intermediateField`,
  `Papers.«arxiv-2203.00705».diffAlgEquiv_completePVClosure_of_intermediateField`,
  `Papers.«arxiv-2203.00705».pvTowerSubfield_over_intermediateField`: relativization $E_\infty =
  F_\infty$ for differential intermediate fields $E \subseteq F_\infty$ and embedded relative tower
  stages $E_i \subseteq F_\infty$.
- `Papers.«arxiv-2203.00705».exists_isPVSubfieldStep_of_completePVClosure`,
  `Papers.«arxiv-2203.00705».exists_isPVSubfieldStep_of_isCompletePVClosure`: realization of a
  Picard--Vessiot extension $E_L \subseteq F_\infty$ over a differential intermediate field $E$
  for any monic linear differential operator over $E$.

## Source correspondence

Corresponds to Andy R. Magid, *The Complete Picard Vessiot Closure* (`arXiv:2203.00705v1`),
Section 2 (`\label{S:universal}`, lines 131--234):
- Theorem 1 (`\label{T:charFinfty}`, lines 147--206):
  `isCompletePVClosure_completePVClosure`, `completePVClosure_diffAlgEquiv_of_isCompletePVClosure`,
  `exists_ringEquiv_of_completePVClosure`, `exists_diffAlgEquiv_of_isCompletePVClosure`.
- Corollary 1 (`\label{C:EinftyIsFinfty}`, lines 215--219):
  `isCompletePVClosure_of_intermediateField`, `diffAlgEquiv_completePVClosure_of_intermediateField`,
  `pvTowerSubfield_over_intermediateField`.
- Lemma 1 (`\label{L:PVofK}`, lines 224--233):
  `exists_isPVSubfieldStep_of_completePVClosure`, `exists_isPVSubfieldStep_of_isCompletePVClosure`.
-/

public section

open scoped Matrix Polynomial IntermediateField

namespace Papers.arxiv_2203_00705

universe u v w z

section IntrinsicCharacterization

private lemma isDiffExtension_of_ringEquiv {F₁ F₂ E₁ E₂ : Type*}
    [Field F₁] [Field F₂] [Field E₁] [Field E₂] [Algebra F₁ E₁] [Algebra F₂ E₂]
    {D_F₁ : Derivation ℤ F₁ F₁} {D_F₂ : Derivation ℤ F₂ F₂}
    {D_E₁ : Derivation ℤ E₁ E₁} {D_E₂ : Derivation ℤ E₂ E₂}
    (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (heF : ∀ x : F₁, eF (D_F₁ x) = D_F₂ (eF x))
    (heE : ∀ y : E₁, eE (D_E₁ y) = D_E₂ (eE y))
    (hcomm : ∀ f : F₁, eE (algebraMap F₁ E₁ f) = algebraMap F₂ E₂ (eF f))
    (h_ext₁ : IsDiffExtension D_F₁ D_E₁) : IsDiffExtension D_F₂ D_E₂ := fun f₂ => by
  have h1 := hcomm (eF.symm f₂)
  rw [eF.apply_symm_apply] at h1
  rw [← h1, ← heE, h_ext₁, hcomm, heF, eF.apply_symm_apply]

private lemma hasNoNewConstants_of_ringEquiv {F₁ F₂ E₁ E₂ : Type*}
    [Field F₁] [Field F₂] [Field E₁] [Field E₂] [Algebra F₁ E₁] [Algebra F₂ E₂]
    {D_F₁ : Derivation ℤ F₁ F₁} {D_F₂ : Derivation ℤ F₂ F₂}
    {D_E₁ : Derivation ℤ E₁ E₁} {D_E₂ : Derivation ℤ E₂ E₂}
    (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (heF : ∀ x : F₁, eF (D_F₁ x) = D_F₂ (eF x))
    (heE : ∀ y : E₁, eE (D_E₁ y) = D_E₂ (eE y))
    (hcomm : ∀ f : F₁, eE (algebraMap F₁ E₁ f) = algebraMap F₂ E₂ (eF f))
    (h_nnc₁ : Derivation.HasNoNewConstants D_F₁ D_E₁) :
    Derivation.HasNoNewConstants D_F₂ D_E₂ := fun c hc => by
  have hc₁ : eE.symm c ∈ D_E₁.constantSubring := by
    rw [Derivation.mem_constantSubring_iff]
    apply eE.injective
    rw [heE, eE.apply_symm_apply, map_zero, Derivation.mem_constantSubring_iff.mp hc]
  obtain ⟨c₀, hc₀, hc₀_eq⟩ := h_nnc₁ (eE.symm c) hc₁
  refine ⟨eF c₀, ?_, ?_⟩
  · rw [Derivation.mem_constantSubfield_iff, ← heF,
      Derivation.mem_constantSubfield_iff.mp hc₀, map_zero]
  · rw [← hcomm, hc₀_eq, eE.apply_symm_apply]

private lemma diffAdjoin_eq_top_of_ringEquiv_local {F₁ F₂ E₁ E₂ : Type*}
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
    exact isDifferentialIntermediateField_diffAdjoin
      (isDiffExtension_of_ringEquiv eF eE heF heE hcomm h_ext₁) S₂ hx
  have hS₁_le : diffAdjoin F₁ D_E₁ S₁ ≤ L₁ :=
    (diffAdjoin_le_iff hL₁_diff).mpr fun x hx => subset_diffAdjoin D_E₂ S₂ (hS x hx)
  rw [hgen₁, top_le_iff] at hS₁_le
  rw [eq_top_iff]
  intro y _
  have hy : eE.symm y ∈ L₁ := hS₁_le ▸ IntermediateField.mem_top
  change eE (eE.symm y) ∈ L₂ at hy
  rwa [eE.apply_symm_apply] at hy

/-- Intrinsic predicate characterizing a complete Picard--Vessiot closure `(K, D_K)` of
`(F, D_F)`: `D_K` extends `D_F`, introduces no new constants, every monic homogeneous linear
differential equation over `K` has a full solution set in `K`, and no proper differential
intermediate field `E` of `K` over `F` shares this closure property. -/
def IsCompletePVClosure {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D_F : Derivation ℤ F F) (D_K : Derivation ℤ K K) : Prop :=
  IsDiffExtension D_F D_K ∧
    Derivation.HasNoNewConstants D_F D_K ∧
    (∀ {n : ℕ} (a : Fin n → K), HasFullSolutionSet D_K a) ∧
    ∀ (E : IntermediateField F K) (hE : E.IsDifferentialIntermediateField D_K),
      (∀ {n : ℕ} (a : Fin n → E), HasFullSolutionSet hE.restrictDerivation a) → E = ⊤

/-- Definitional formula for `IsCompletePVClosure`. -/
theorem isCompletePVClosure_def {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D_F : Derivation ℤ F F) (D_K : Derivation ℤ K K) :
    IsCompletePVClosure D_F D_K =
      (IsDiffExtension D_F D_K ∧
        Derivation.HasNoNewConstants D_F D_K ∧
        (∀ {n : ℕ} (a : Fin n → K), HasFullSolutionSet D_K a) ∧
        ∀ (E : IntermediateField F K) (hE : E.IsDifferentialIntermediateField D_K),
          (∀ {n : ℕ} (a : Fin n → E), HasFullSolutionSet hE.restrictDerivation a) → E = ⊤) := by
  rfl

/-- Unfolding characterization of `IsCompletePVClosure`. -/
@[simp, grind =]
theorem isCompletePVClosure_iff {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} {D_K : Derivation ℤ K K} :
    IsCompletePVClosure D_F D_K ↔
      IsDiffExtension D_F D_K ∧
        Derivation.HasNoNewConstants D_F D_K ∧
        (∀ {n : ℕ} (a : Fin n → K), HasFullSolutionSet D_K a) ∧
        ∀ (E : IntermediateField F K) (hE : E.IsDifferentialIntermediateField D_K),
          (∀ {n : ℕ} (a : Fin n → E), HasFullSolutionSet hE.restrictDerivation a) → E = ⊤ := by
  rfl

/-- Transport of `IsCompletePVClosure` across compatible differential ring isomorphisms. -/
theorem isCompletePVClosure_of_ringEquiv {F₁ F₂ K₁ K₂ : Type*}
    [Field F₁] [Field F₂] [Field K₁] [Field K₂] [Algebra F₁ K₁] [Algebra F₂ K₂]
    {D_F₁ : Derivation ℤ F₁ F₁} {D_F₂ : Derivation ℤ F₂ F₂}
    {D_K₁ : Derivation ℤ K₁ K₁} {D_K₂ : Derivation ℤ K₂ K₂}
    (eF : F₁ ≃+* F₂) (eK : K₁ ≃+* K₂)
    (heF : ∀ x : F₁, eF (D_F₁ x) = D_F₂ (eF x))
    (heK : ∀ y : K₁, eK (D_K₁ y) = D_K₂ (eK y))
    (hcomm : ∀ f : F₁, eK (algebraMap F₁ K₁ f) = algebraMap F₂ K₂ (eF f))
    (hComp : IsCompletePVClosure D_F₁ D_K₁) : IsCompletePVClosure D_F₂ D_K₂ := by
  obtain ⟨h_ext₁, h_nnc₁, hfull₁, hmin₁⟩ := isCompletePVClosure_iff.mp hComp
  rw [isCompletePVClosure_iff]
  refine ⟨isDiffExtension_of_ringEquiv eF eK heF heK hcomm h_ext₁,
    hasNoNewConstants_of_ringEquiv eF eK heF heK hcomm h_nnc₁, fun {n} a => ?_,
    fun E₂ hE₂ hfullE₂ => ?_⟩
  · have hcomp : eK ∘ (eK.symm ∘ a) = a := funext fun j => eK.apply_symm_apply (a j)
    exact hcomp ▸ hasFullSolutionSet_of_ringEquiv eK heK (hfull₁ (eK.symm ∘ a))
  · let E₁ : IntermediateField F₁ K₁ :=
      { carrier := {x : K₁ | eK x ∈ E₂}
        zero_mem' := by change eK 0 ∈ E₂; rw [map_zero]; exact E₂.zero_mem
        one_mem' := by change eK 1 ∈ E₂; rw [map_one]; exact E₂.one_mem
        add_mem' := fun {_ _} hx hy => by
          change eK _ ∈ E₂; rw [map_add]; exact E₂.add_mem hx hy
        mul_mem' := fun {_ _} hx hy => by
          change eK _ ∈ E₂; rw [map_mul]; exact E₂.mul_mem hx hy
        inv_mem' := fun {_} hx => by
          change eK _ ∈ E₂; rw [map_inv₀]; exact E₂.inv_mem hx
        algebraMap_mem' := fun f => by
          change eK (algebraMap F₁ K₁ f) ∈ E₂; rw [hcomm]; exact E₂.algebraMap_mem (eF f) }
    have hE₁ : E₁.IsDifferentialIntermediateField D_K₁ := fun x hx => by
      change eK (D_K₁ x) ∈ E₂
      rw [heK]
      exact hE₂ hx
    let eE : E₂ ≃+* E₁ :=
      RingEquiv.ofBijective
        ((eK.symm.toRingHom.comp E₂.subtype).codRestrict E₁.toSubring fun y => by
          change eK (eK.symm y.1) ∈ E₂
          rw [eK.apply_symm_apply]
          exact y.2)
        ⟨fun _ _ h => Subtype.ext (eK.symm.injective (congrArg Subtype.val h)),
         fun ⟨x, hx⟩ => ⟨⟨eK x, hx⟩, Subtype.ext (eK.symm_apply_apply x)⟩⟩
    have heE : ∀ y : E₂, eE (hE₂.restrictDerivation y) = hE₁.restrictDerivation (eE y) :=
      fun y => Subtype.ext <| eK.injective <| by
        have hlhs : (eE (hE₂.restrictDerivation y)).1 = eK.symm (D_K₂ y.1) := by
          change eK.symm ((hE₂.restrictDerivation y : E₂) : K₂) = _
          rw [IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply]
        have hrhs : (hE₁.restrictDerivation (eE y)).1 = D_K₁ (eK.symm y.1) := by
          rw [IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply]
          rfl
        rw [hlhs, hrhs, eK.apply_symm_apply, heK, eK.apply_symm_apply]
    have hfullE₁ : ∀ {n : ℕ} (a : Fin n → E₁), HasFullSolutionSet hE₁.restrictDerivation a :=
      fun {n} a => by
        have hcomp : eE ∘ (eE.symm ∘ a) = a := funext fun j => eE.apply_symm_apply (a j)
        exact hcomp ▸ hasFullSolutionSet_of_ringEquiv eE heE (hfullE₂ (eE.symm ∘ a))
    have hE₁_top := hmin₁ E₁ hE₁ hfullE₁
    rw [eq_top_iff]
    intro y _
    have hy : eK.symm y ∈ E₁ := hE₁_top ▸ IntermediateField.mem_top
    change eK (eK.symm y) ∈ E₂ at hy
    rwa [eK.apply_symm_apply] at hy

private lemma coe_restrictDerivation_iterate {F K : Type*} [Field F] [Field K] [Algebra F K]
    {D_K : Derivation ℤ K K} {E : IntermediateField F K}
    (hE : E.IsDifferentialIntermediateField D_K) (r : ℕ) (x : E) :
    ((hE.restrictDerivation : E → E)^[r] x : K) = (D_K : K → K)^[r] x.1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply, ih]

/-- The constructed direct limit `(CompletePVClosure D_F, completePVClosureDeriv D_F)` satisfies
`IsCompletePVClosure`. -/
theorem isCompletePVClosure_completePVClosure {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    IsCompletePVClosure D_F (completePVClosureDeriv D_F) := by
  refine ⟨isDiffExtension_completePVClosure D_F, hasNoNewConstants_completePVClosure D_F,
    fun {n} a => hasFullSolutionSet_completePVClosure D_F a, fun E hE hfullE => ?_⟩
  have hstage : ∀ i : ℕ, pvTowerSubfield D_F i ≤ E := fun i => by
    induction i with
    | zero =>
      rw [pvTowerSubfield_zero]
      exact bot_le
    | succ i ih =>
      let h_i := isDifferentialIntermediateField_pvTowerSubfield D_F i
      let h_succ := isDifferentialIntermediateField_pvTowerSubfield D_F (i + 1)
      let _ : Algebra (pvTowerSubfield D_F i) (pvTowerSubfield D_F (i + 1)) :=
        (IntermediateField.inclusion (pvTowerSubfield_mono D_F (Nat.le_succ i))).toRingHom.toAlgebra
      let E_succ : IntermediateField (pvTowerSubfield D_F i) (pvTowerSubfield D_F (i + 1)) :=
        { carrier := {x : pvTowerSubfield D_F (i + 1) | x.1 ∈ E}
          zero_mem' := E.zero_mem
          one_mem' := E.one_mem
          add_mem' := fun {_ _} hx hy => E.add_mem hx hy
          mul_mem' := fun {_ _} hx hy => E.mul_mem hx hy
          inv_mem' := fun {_} hx => E.inv_mem hx
          algebraMap_mem' := fun x => ih x.2 }
      have hE_succ_diff : E_succ.IsDifferentialIntermediateField h_succ.restrictDerivation :=
        fun x hx => by
          change ((h_succ.restrictDerivation x : pvTowerSubfield D_F (i + 1)) :
            CompletePVClosure D_F) ∈ E
          rw [IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply]
          exact hE hx
      have hsol_sub : {x : pvTowerSubfield D_F (i + 1) |
          ∃ (n : ℕ) (a : Fin n → pvTowerSubfield D_F i),
            x ∈ solutionSpace h_succ.restrictDerivation a} ⊆ (E_succ : Set _) := by
        rintro x ⟨n, a, hx⟩
        let aK : Fin n → CompletePVClosure D_F := fun j => (a j).1
        have haE : ∀ j, aK j ∈ E := fun j => ih (a j).2
        have hxK : x.1 ∈ solutionSpace (completePVClosureDeriv D_F) aK := by
          rw [mem_solutionSpace_iff, monicLinearDiffOp_apply] at hx ⊢
          have h0 := congrArg (Subtype.val : pvTowerSubfield D_F (i + 1) → CompletePVClosure D_F) hx
          have ha_alg : ∀ j : Fin n,
              ((algebraMap (pvTowerSubfield D_F i) (pvTowerSubfield D_F (i + 1)) (a j) :
                pvTowerSubfield D_F (i + 1)) : CompletePVClosure D_F) = aK j := fun _ => rfl
          simpa only [ZeroMemClass.coe_zero, IntermediateField.coe_add,
            IntermediateField.coe_sum, MulMemClass.coe_mul, Algebra.algebraMap_self,
            RingHom.id_apply, coe_restrictDerivation_iterate, ha_alg] using h0
        exact solutionSpace_sub_of_hasFullSolutionSet (isDiffExtension_completePVClosure D_F)
          (hasNoNewConstants_completePVClosure D_F) hE haE
          (hfullE (fun j => ⟨aK j, haE j⟩)) x.1 hxK
      have htop_le : (⊤ : IntermediateField (pvTowerSubfield D_F i)
          (pvTowerSubfield D_F (i + 1))) ≤ E_succ :=
        (isPVClosure_iff.mp (isPVClosure_pvTowerSubfield_succ D_F i)).2.2.2 ▸
          (diffAdjoin_le_iff hE_succ_diff).mpr hsol_sub
      intro z hz
      exact (htop_le IntermediateField.mem_top : (⟨z, hz⟩ : pvTowerSubfield D_F (i + 1)) ∈ E_succ)
  exact eq_top_iff.mpr (iSup_pvTowerSubfield_eq_top D_F ▸ iSup_le hstage)

end IntrinsicCharacterization

section UniversalPropertyAndUniqueness

/-- **Universal Extension Property of `CompletePVClosure`**: over characteristic zero with
algebraically closed constant fields, any differential ring homomorphism `f₀ : F₁ →+* F₂` into a
no-new-constants differential extension `(K, D_K)` of `(F₂, D_F₂)` in which every monic linear
differential equation over `K` has a full solution set extends to a differential ring homomorphism
`CompletePVClosure D_F₁ →+* K`. -/
theorem exists_ringHom_of_completePVClosure
    {F₁ : Type u} {F₂ : Type w} {K : Type z}
    [Field F₁] [CharZero F₁] [Field F₂] [Field K] [Algebra F₂ K]
    {D_F₁ : Derivation ℤ F₁ F₁} [IsAlgClosed D_F₁.constantSubfield]
    {D_F₂ : Derivation ℤ F₂ F₂} [IsAlgClosed D_F₂.constantSubfield] {D_K : Derivation ℤ K K}
    (h_ext₂ : IsDiffExtension D_F₂ D_K) (h_nnc₂ : Derivation.HasNoNewConstants D_F₂ D_K)
    (h_full : ∀ {n : ℕ} (a : Fin n → K), HasFullSolutionSet D_K a)
    (f₀ : F₁ →+* F₂) (hf₀ : ∀ x : F₁, f₀ (D_F₁ x) = D_F₂ (f₀ x)) :
    ∃ φ : CompletePVClosure D_F₁ →+* K,
      (∀ x : CompletePVClosure D_F₁, φ (completePVClosureDeriv D_F₁ x) = D_K (φ x)) ∧
      (∀ f : F₁, φ (algebraMap F₁ (CompletePVClosure D_F₁) f) = algebraMap F₂ K (f₀ f)) := by
  classical
  have : IsAlgClosed D_K.constantSubfield :=
    isAlgClosed_constantSubfield_of_hasNoNewConstants h_ext₂ h_nnc₂
  let P (i : ℕ) :=
    { g : PVTower D_F₁ i →+* K // ∀ x : PVTower D_F₁ i, g (pvTowerDeriv D_F₁ i x) = D_K (g x) }
  let g₀_hom : PVTower D_F₁ 0 →+* K :=
    ((algebraMap F₂ K).comp f₀).comp (pvTowerZeroEquiv D_F₁).symm.toRingHom
  have hg₀_apply : ∀ y : PVTower D_F₁ 0,
      g₀_hom y = algebraMap F₂ K (f₀ ((pvTowerZeroEquiv D_F₁).symm y)) := fun _ => rfl
  have hg₀_diff : ∀ x : PVTower D_F₁ 0, g₀_hom (pvTowerDeriv D_F₁ 0 x) = D_K (g₀_hom x) :=
    fun x => by
      obtain ⟨f, rfl⟩ := (pvTowerZeroEquiv D_F₁).surjective x
      rw [pvTowerZeroEquiv_deriv, hg₀_apply, hg₀_apply, (pvTowerZeroEquiv D_F₁).symm_apply_apply,
        (pvTowerZeroEquiv D_F₁).symm_apply_apply, hf₀ f, h_ext₂]
  let p₀ : P 0 := ⟨g₀_hom, hg₀_diff⟩
  let step : ∀ (i : ℕ) (p : P i),
      { q : P (i + 1) // ∀ x : PVTower D_F₁ i, q.1 (pvTowerStepMap D_F₁ i x) = p.1 x } :=
    fun i p =>
      let _ : Algebra (PVTower D_F₁ i) (PVTower D_F₁ (i + 1)) := (pvTowerStepMap D_F₁ i).toAlgebra
      let h := exists_ringHom_of_isPVClosure (isPVClosure_pvTowerStep D_F₁ i)
        (IsDiffExtension.refl D_K) (hasNoNewConstants_refl D_K) h_full p.1 p.2
      ⟨⟨h.choose, h.choose_spec.1⟩, fun x => (h.choose_spec.2 x).trans rfl⟩
  let seq : ∀ i : ℕ, P i := Nat.rec p₀ fun i p => (step i p).1
  have hstep : ∀ (i : ℕ) (x : PVTower D_F₁ i),
      (seq (i + 1)).1 (pvTowerStepMap D_F₁ i x) = (seq i).1 x :=
    fun i x => (step i (seq i)).2 x
  have hcompat : ∀ (i j : ℕ) (hij : i ≤ j) (x : PVTower D_F₁ i),
      (seq j).1 (pvTowerMap D_F₁ i j hij x) = (seq i).1 x := by
    intro i j hij x
    induction j with
    | zero =>
      obtain rfl : i = 0 := Nat.le_zero.mp hij
      rw [pvTowerMap_self_apply]
    | succ j ih =>
      by_cases hij_eq : i = j + 1
      · subst hij_eq
        rw [pvTowerMap_self_apply]
      · have hij' : i ≤ j := Nat.le_of_lt_succ (lt_of_le_of_ne hij hij_eq)
        rw [pvTowerMap_succ_right D_F₁ hij', hstep j, ih hij']
  refine ⟨completePVClosure_lift D_F₁ (fun i => (seq i).1) hcompat,
    completePVClosure_lift_deriv D_F₁ (fun i => (seq i).1) hcompat (fun i => (seq i).2),
    fun f => ?_⟩
  rw [← pvTowerInfty_zero, completePVClosure_lift_of]
  change g₀_hom (pvTowerZeroEquiv D_F₁ f) = algebraMap F₂ K (f₀ f)
  rw [hg₀_apply, (pvTowerZeroEquiv D_F₁).symm_apply_apply]

/-- Every complete Picard--Vessiot closure `(K, D_K)` of `(F, D_F)` is differentially
`F`-isomorphic to `(CompletePVClosure D_F, completePVClosureDeriv D_F)`. -/
theorem completePVClosure_diffAlgEquiv_of_isCompletePVClosure {F : Type u} {K : Type*}
    [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_K : Derivation ℤ K K} (hComp : IsCompletePVClosure D_F D_K) :
    ∃ e : CompletePVClosure D_F ≃ₐ[F] K,
      Derivation.IsDifferentialAlgEquiv (completePVClosureDeriv D_F) D_K e := by
  obtain ⟨φ, hφ_diff, hφ_base⟩ :=
    exists_ringHom_of_completePVClosure hComp.1 hComp.2.1 hComp.2.2.1 (RingHom.id F) (fun _ => rfl)
  let φ_alg : CompletePVClosure D_F →ₐ[F] K := { toRingHom := φ, commutes' := hφ_base }
  let E := φ_alg.fieldRange
  have hE_diff : E.IsDifferentialIntermediateField D_K := fun x hx =>
    isDifferentialAlgHom_fieldRange_mem_deriv φ hφ_diff ⟨x, hx⟩
  let eR : CompletePVClosure D_F ≃+* E :=
    RingEquiv.ofBijective (φ.codRestrict E.toSubring fun x => ⟨x, rfl⟩)
      ⟨fun _ _ h => φ.injective (congrArg Subtype.val h), fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
  have heR : ∀ x : CompletePVClosure D_F,
      eR (completePVClosureDeriv D_F x) = hE_diff.restrictDerivation (eR x) := fun x =>
    Subtype.ext (hφ_diff x)
  have hfullE : ∀ {n : ℕ} (a : Fin n → E), HasFullSolutionSet hE_diff.restrictDerivation a :=
    fun {n} a => by
      have hcomp : eR ∘ (eR.symm ∘ a) = a := funext fun j => eR.apply_symm_apply (a j)
      exact hcomp ▸ hasFullSolutionSet_of_ringEquiv eR heR
        (hasFullSolutionSet_completePVClosure D_F (eR.symm ∘ a))
  have hE_top : E = ⊤ := hComp.2.2.2 E hE_diff hfullE
  refine ⟨AlgEquiv.ofBijective φ_alg ⟨φ_alg.injective, fun y => ?_⟩, hφ_diff⟩
  have hy : y ∈ E := hE_top ▸ IntermediateField.mem_top
  obtain ⟨x, hx⟩ := hy
  exact ⟨x, hx⟩

/-- Any differential ring isomorphism `f₀ : F₁ ≃+* F₂` extends to a differential ring isomorphism
`CompletePVClosure D_F₁ ≃+* CompletePVClosure D_F₂`. -/
theorem exists_ringEquiv_of_completePVClosure {F₁ : Type u} {F₂ : Type v}
    [Field F₁] [CharZero F₁] [Field F₂] [CharZero F₂]
    {D_F₁ : Derivation ℤ F₁ F₁} [IsAlgClosed D_F₁.constantSubfield]
    {D_F₂ : Derivation ℤ F₂ F₂} [IsAlgClosed D_F₂.constantSubfield]
    (f₀ : F₁ ≃+* F₂) (hf₀ : ∀ x : F₁, f₀ (D_F₁ x) = D_F₂ (f₀ x)) :
    ∃ φ : CompletePVClosure D_F₁ ≃+* CompletePVClosure D_F₂,
      (∀ x : CompletePVClosure D_F₁,
        φ (completePVClosureDeriv D_F₁ x) = completePVClosureDeriv D_F₂ (φ x)) ∧
      (∀ f : F₁,
        φ (algebraMap F₁ (CompletePVClosure D_F₁) f) =
          algebraMap F₂ (CompletePVClosure D_F₂) (f₀ f)) := by
  let alg₁₂ : Algebra F₁ (CompletePVClosure D_F₂) :=
    ((algebraMap F₂ (CompletePVClosure D_F₂)).comp f₀.toRingHom).toAlgebra
  have hComp₂ : @IsCompletePVClosure F₁ (CompletePVClosure D_F₂) _ _ alg₁₂
      D_F₁ (completePVClosureDeriv D_F₂) :=
    @isCompletePVClosure_of_ringEquiv F₂ F₁ (CompletePVClosure D_F₂) (CompletePVClosure D_F₂)
      _ _ _ _ _ alg₁₂ D_F₂ D_F₁ (completePVClosureDeriv D_F₂) (completePVClosureDeriv D_F₂)
      f₀.symm (RingEquiv.refl (CompletePVClosure D_F₂))
      (fun x => f₀.injective (by simp [hf₀]))
      (fun _ => rfl)
      (fun f₂ => by
        change algebraMap F₂ (CompletePVClosure D_F₂) f₂ =
          algebraMap F₂ (CompletePVClosure D_F₂) (f₀ (f₀.symm f₂))
        rw [f₀.apply_symm_apply])
      (isCompletePVClosure_completePVClosure D_F₂)
  obtain ⟨e, he⟩ := @completePVClosure_diffAlgEquiv_of_isCompletePVClosure
    F₁ (CompletePVClosure D_F₂) _ _ _ alg₁₂ D_F₁ _ (completePVClosureDeriv D_F₂) hComp₂
  exact ⟨e.toRingEquiv, he, fun f => e.commutes f⟩

/-- Any two complete Picard--Vessiot closures of `(F, D_F)` are differentially `F`-isomorphic. -/
theorem exists_diffAlgEquiv_of_isCompletePVClosure {F : Type u} {K₁ K₂ : Type*}
    [Field F] [CharZero F] [Field K₁] [Field K₂] [Algebra F K₁] [Algebra F K₂]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D₁ : Derivation ℤ K₁ K₁} {D₂ : Derivation ℤ K₂ K₂}
    (hComp₁ : IsCompletePVClosure D_F D₁) (hComp₂ : IsCompletePVClosure D_F D₂) :
    ∃ e : K₁ ≃ₐ[F] K₂, Derivation.IsDifferentialAlgEquiv D₁ D₂ e := by
  obtain ⟨e₁, he₁⟩ := completePVClosure_diffAlgEquiv_of_isCompletePVClosure hComp₁
  obtain ⟨e₂, he₂⟩ := completePVClosure_diffAlgEquiv_of_isCompletePVClosure hComp₂
  exact ⟨e₁.symm.trans e₂, he₁.symm.trans he₂⟩

end UniversalPropertyAndUniqueness

section RelativizationAndLocalPV

private lemma isPVClosure_of_ringEquiv_local {F₁ F₂ E₁ E₂ : Type*} [Field F₁] [Field F₂] [Field E₁]
    [Field E₂] [Algebra F₁ E₁] [Algebra F₂ E₂] {D_F₁ : Derivation ℤ F₁ F₁}
    {D_F₂ : Derivation ℤ F₂ F₂} {D_E₁ : Derivation ℤ E₁ E₁} {D_E₂ : Derivation ℤ E₂ E₂}
    (eF : F₁ ≃+* F₂) (eE : E₁ ≃+* E₂)
    (heF : ∀ x : F₁, eF (D_F₁ x) = D_F₂ (eF x))
    (heE : ∀ y : E₁, eE (D_E₁ y) = D_E₂ (eE y))
    (hcomm : ∀ f : F₁, eE (algebraMap F₁ E₁ f) = algebraMap F₂ E₂ (eF f))
    (hPV : IsPVClosure D_F₁ D_E₁) : IsPVClosure D_F₂ D_E₂ := by
  obtain ⟨h_ext₁, h_nnc₁, hfull₁, hgen₁⟩ := isPVClosure_iff.mp hPV
  rw [isPVClosure_iff]
  refine ⟨isDiffExtension_of_ringEquiv eF eE heF heE hcomm h_ext₁,
    hasNoNewConstants_of_ringEquiv eF eE heF heE hcomm h_nnc₁, fun {n} a => ?_, ?_⟩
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
  · refine diffAdjoin_eq_top_of_ringEquiv_local eF eE heF heE hcomm h_ext₁ ?_ hgen₁
    rintro x ⟨n, a, hx⟩
    have hiter : ∀ (k : ℕ) (z : E₁),
        eE ((D_E₁ : E₁ → E₁)^[k] z) = (D_E₂ : E₂ → E₂)^[k] (eE z) := fun k z => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heE, ih]
    refine ⟨n, eF ∘ a, ?_⟩
    rw [mem_solutionSpace_iff, monicLinearDiffOp_apply] at hx ⊢
    simpa only [map_zero, map_add, map_sum, map_mul, hcomm, hiter, Function.comp_apply] using
      congrArg eE hx

private lemma isPicardVessiotExtFor_of_ringEquiv_local {F₁ F₂ E₁ E₂ : Type*}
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
  refine ⟨isDiffExtension_of_ringEquiv eF eE heF heE hcomm h_ext₁,
    hasNoNewConstants_of_ringEquiv eF eE heF heE hcomm h_nnc₁, ?_, ?_⟩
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
        ext y
        simp [mem_solutionSpace_iff, monicLinearDiffOp_apply]
      rw [hasFullSolutionSet_iff, hsol_eq]
      exact hfull₁
  · refine diffAdjoin_eq_top_of_ringEquiv_local eF eE heF heE hcomm h_ext₁ ?_ hgen₁
    intro x hx
    have hiter : ∀ (k : ℕ) (z : E₁),
        eE ((D_E₁ : E₁ → E₁)^[k] z) = (D_E₂ : E₂ → E₂)^[k] (eE z) := fun k z => by
      induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', heE, ih]
    rw [SetLike.mem_coe, mem_solutionSpace_iff, monicLinearDiffOp_apply] at hx ⊢
    simpa only [map_zero, map_add, map_sum, map_mul, hcomm, hiter, Function.comp_apply] using
      congrArg eE hx

/-- Algebraic closure of the constant subfield of any differential intermediate field inside
`CompletePVClosure D_F`. -/
theorem isAlgClosed_constantSubfield_of_intermediateField {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)}
    (hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F)) :
    IsAlgClosed hE.restrictDerivation.constantSubfield :=
  isAlgClosed_constantSubfield_of_hasNoNewConstants
    (isDiffExtension_restrictDerivation_left (isDiffExtension_completePVClosure D_F) hE)
    (hasNoNewConstants_of_tower
      (isDiffExtension_restrictDerivation_left (isDiffExtension_completePVClosure D_F) hE)
      (isDiffExtension_restrictDerivation_right hE)
      (hasNoNewConstants_completePVClosure D_F)).1

/-- Any complete Picard--Vessiot closure `(K, D_K)` of `(F, D_F)` is also a complete
Picard--Vessiot closure of every differential intermediate field `E` of `K` over `F`. -/
theorem isCompletePVClosure_of_intermediateField_of_isCompletePVClosure {F K : Type*}
    [Field F] [Field K] [Algebra F K] {D_F : Derivation ℤ F F} {D_K : Derivation ℤ K K}
    (hComp : IsCompletePVClosure D_F D_K) (E : IntermediateField F K)
    (hE : E.IsDifferentialIntermediateField D_K) :
    IsCompletePVClosure hE.restrictDerivation D_K := by
  refine ⟨isDiffExtension_restrictDerivation_right hE,
    (hasNoNewConstants_of_tower (isDiffExtension_restrictDerivation_left hComp.1 hE)
      (isDiffExtension_restrictDerivation_right hE) hComp.2.1).2,
    hComp.2.2.1, fun L hL hfullL => ?_⟩
  let L_F : IntermediateField F K := L.restrictScalars F
  have hLF : L_F.IsDifferentialIntermediateField D_K := hL
  have hfullLF : ∀ {n : ℕ} (a : Fin n → L_F), HasFullSolutionSet hLF.restrictDerivation a :=
    fun {n} a => hfullL a
  have hLF_top : L_F = ⊤ := hComp.2.2.2 L_F hLF hfullLF
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ L_F := hLF_top ▸ IntermediateField.mem_top
  exact hx

/-- `CompletePVClosure D_F` is a complete Picard--Vessiot closure of every differential
intermediate field `E` over `F`. -/
theorem isCompletePVClosure_of_intermediateField {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    (E : IntermediateField F (CompletePVClosure D_F))
    (hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F)) :
    IsCompletePVClosure hE.restrictDerivation (completePVClosureDeriv D_F) :=
  isCompletePVClosure_of_intermediateField_of_isCompletePVClosure
    (isCompletePVClosure_completePVClosure D_F) E hE

/-- Every differential intermediate field `E` of `CompletePVClosure D_F` satisfies $E_\infty \simeq
F_\infty$ as differential `E`-algebras. -/
theorem diffAlgEquiv_completePVClosure_of_intermediateField {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    (E : IntermediateField F (CompletePVClosure D_F))
    (hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F)) :
    let _ : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
    let _ : IsAlgClosed hE.restrictDerivation.constantSubfield :=
      isAlgClosed_constantSubfield_of_intermediateField hE
    ∃ e : CompletePVClosure hE.restrictDerivation ≃ₐ[E] CompletePVClosure D_F,
      Derivation.IsDifferentialAlgEquiv
        (completePVClosureDeriv hE.restrictDerivation) (completePVClosureDeriv D_F) e := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have : IsAlgClosed hE.restrictDerivation.constantSubfield :=
    isAlgClosed_constantSubfield_of_intermediateField hE
  exact completePVClosure_diffAlgEquiv_of_isCompletePVClosure
    (isCompletePVClosure_of_intermediateField E hE)

private noncomputable def relPVTowerSubfield {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)}
    (hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F))
    [CharZero E] [IsAlgClosed hE.restrictDerivation.constantSubfield]
    (e : CompletePVClosure hE.restrictDerivation ≃ₐ[E] CompletePVClosure D_F)
    (i : ℕ) : IntermediateField F (CompletePVClosure D_F) :=
  ((pvTowerSubfield hE.restrictDerivation i).map e.toAlgHom).restrictScalars F

private lemma mem_relPVTowerSubfield_iff {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)}
    {hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F)}
    [CharZero E] [IsAlgClosed hE.restrictDerivation.constantSubfield]
    (e : CompletePVClosure hE.restrictDerivation ≃ₐ[E] CompletePVClosure D_F)
    (i : ℕ) (z : CompletePVClosure D_F) :
    z ∈ relPVTowerSubfield hE e i ↔ ∃ x : PVTower hE.restrictDerivation i,
      e (pvTowerInfty hE.restrictDerivation i x) = z := by
  change z ∈ (pvTowerSubfield hE.restrictDerivation i).map e.toAlgHom ↔ _
  rw [IntermediateField.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨x, rfl⟩ := mem_pvTowerSubfield_iff.mp hw
    exact ⟨x, rfl⟩
  · rintro ⟨x, rfl⟩
    exact ⟨pvTowerInfty hE.restrictDerivation i x, mem_pvTowerSubfield_iff.mpr ⟨x, rfl⟩, rfl⟩

private lemma le_relPVTowerSubfield {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)}
    (hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F))
    [CharZero E] [IsAlgClosed hE.restrictDerivation.constantSubfield]
    (e : CompletePVClosure hE.restrictDerivation ≃ₐ[E] CompletePVClosure D_F)
    (i : ℕ) : E ≤ relPVTowerSubfield hE e i := fun z hz => by
  rw [mem_relPVTowerSubfield_iff]
  refine ⟨algebraMap E (PVTower hE.restrictDerivation i) ⟨z, hz⟩, ?_⟩
  rw [AlgHom.commutes, e.commutes]
  rfl

private lemma isDiff_relPVTowerSubfield {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)}
    {hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F)}
    [CharZero E] [IsAlgClosed hE.restrictDerivation.constantSubfield]
    (e : CompletePVClosure hE.restrictDerivation ≃ₐ[E] CompletePVClosure D_F)
    (he : Derivation.IsDifferentialAlgEquiv
      (completePVClosureDeriv hE.restrictDerivation) (completePVClosureDeriv D_F) e)
    (i : ℕ) :
    (relPVTowerSubfield hE e i).IsDifferentialIntermediateField (completePVClosureDeriv D_F) :=
  fun z hz => by
    obtain ⟨x, rfl⟩ := (mem_relPVTowerSubfield_iff e i z).mp hz
    rw [mem_relPVTowerSubfield_iff]
    refine ⟨pvTowerDeriv hE.restrictDerivation i x, ?_⟩
    rw [← pvTowerInfty_deriv, he]

private noncomputable def relPVTowerEquiv {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)}
    (hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F))
    [CharZero E] [IsAlgClosed hE.restrictDerivation.constantSubfield]
    (e : CompletePVClosure hE.restrictDerivation ≃ₐ[E] CompletePVClosure D_F)
    (i : ℕ) : PVTower hE.restrictDerivation i ≃+* relPVTowerSubfield hE e i :=
  RingEquiv.ofBijective
    ((e.toRingHom.comp (pvTowerInfty hE.restrictDerivation i).toRingHom).codRestrict
      (relPVTowerSubfield hE e i).toSubring fun x =>
        (mem_relPVTowerSubfield_iff e i _).mpr ⟨x, rfl⟩)
    ⟨fun _ _ h => pvTowerInfty_injective hE.restrictDerivation i
       (e.injective (congrArg Subtype.val h)),
     fun ⟨_, hz⟩ =>
       let ⟨x, hx⟩ := (mem_relPVTowerSubfield_iff e i _).mp hz
       ⟨x, Subtype.ext hx⟩⟩

private lemma coe_relPVTowerEquiv {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)}
    (hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F))
    [CharZero E] [IsAlgClosed hE.restrictDerivation.constantSubfield]
    (e : CompletePVClosure hE.restrictDerivation ≃ₐ[E] CompletePVClosure D_F)
    (i : ℕ) (x : PVTower hE.restrictDerivation i) :
    (relPVTowerEquiv hE e i x : CompletePVClosure D_F) =
      e (pvTowerInfty hE.restrictDerivation i x) :=
  rfl

private lemma relPVTowerSubfield_zero {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)}
    (hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F))
    [CharZero E] [IsAlgClosed hE.restrictDerivation.constantSubfield]
    (e : CompletePVClosure hE.restrictDerivation ≃ₐ[E] CompletePVClosure D_F) :
    relPVTowerSubfield hE e 0 = E := by
  apply le_antisymm _ (le_relPVTowerSubfield hE e 0)
  intro z hz
  obtain ⟨x, rfl⟩ := (mem_relPVTowerSubfield_iff e 0 z).mp hz
  obtain ⟨m, hm⟩ := (pvTowerZeroEquiv hE.restrictDerivation).surjective x
  rw [← hm, pvTowerInfty_zero, e.commutes]
  exact m.2

private lemma relPVTowerSubfield_mono {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)}
    (hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F))
    [CharZero E] [IsAlgClosed hE.restrictDerivation.constantSubfield]
    (e : CompletePVClosure hE.restrictDerivation ≃ₐ[E] CompletePVClosure D_F)
    {i j : ℕ} (hij : i ≤ j) : relPVTowerSubfield hE e i ≤ relPVTowerSubfield hE e j :=
  fun z hz => by
    obtain ⟨x, rfl⟩ := (mem_relPVTowerSubfield_iff e i z).mp hz
    exact (mem_relPVTowerSubfield_iff e j _).mpr ⟨pvTowerMap hE.restrictDerivation i j hij x,
      by rw [pvTowerInfty_comp_map]⟩

private lemma iSup_relPVTowerSubfield_eq_top {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)}
    (hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F))
    [CharZero E] [IsAlgClosed hE.restrictDerivation.constantSubfield]
    (e : CompletePVClosure hE.restrictDerivation ≃ₐ[E] CompletePVClosure D_F) :
    (⨆ i : ℕ, relPVTowerSubfield hE e i) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨i, x, hx⟩ := exists_of_completePVClosure hE.restrictDerivation (e.symm z)
  refine le_iSup (relPVTowerSubfield hE e) i ((mem_relPVTowerSubfield_iff e i z).mpr ⟨x, ?_⟩)
  rw [hx, e.apply_symm_apply]

private lemma relPVTowerEquiv_deriv {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)}
    {hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F)}
    [CharZero E] [IsAlgClosed hE.restrictDerivation.constantSubfield]
    (e : CompletePVClosure hE.restrictDerivation ≃ₐ[E] CompletePVClosure D_F)
    (he : Derivation.IsDifferentialAlgEquiv
      (completePVClosureDeriv hE.restrictDerivation) (completePVClosureDeriv D_F) e)
    (i : ℕ) (x : PVTower hE.restrictDerivation i) :
    relPVTowerEquiv hE e i (pvTowerDeriv hE.restrictDerivation i x) =
      (isDiff_relPVTowerSubfield e he i).restrictDerivation (relPVTowerEquiv hE e i x) :=
  Subtype.ext <| by
    rw [coe_relPVTowerEquiv hE e i,
      IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply,
      coe_relPVTowerEquiv hE e i, ← pvTowerInfty_deriv, he]

private lemma coe_relPVTowerEquiv_algebraMap {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)}
    (hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F))
    [CharZero E] [IsAlgClosed hE.restrictDerivation.constantSubfield]
    (e : CompletePVClosure hE.restrictDerivation ≃ₐ[E] CompletePVClosure D_F)
    (i : ℕ) (m : E) :
    ((relPVTowerEquiv hE e i (algebraMap E (PVTower hE.restrictDerivation i) m) :
      relPVTowerSubfield hE e i) : CompletePVClosure D_F) = m.1 := by
  rw [coe_relPVTowerEquiv hE e i, AlgHom.commutes, e.commutes]
  rfl

private lemma isPVClosure_relPVTowerSubfield_one {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {E : IntermediateField F (CompletePVClosure D_F)}
    {hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F)}
    [CharZero E] [IsAlgClosed hE.restrictDerivation.constantSubfield]
    (e : CompletePVClosure hE.restrictDerivation ≃ₐ[E] CompletePVClosure D_F)
    (he : Derivation.IsDifferentialAlgEquiv
      (completePVClosureDeriv hE.restrictDerivation) (completePVClosureDeriv D_F) e) :
    let _ : Algebra E (relPVTowerSubfield hE e 1) :=
      (IntermediateField.inclusion (le_relPVTowerSubfield hE e 1)).toRingHom.toAlgebra
    IsPVClosure hE.restrictDerivation (isDiff_relPVTowerSubfield e he 1).restrictDerivation := by
  let _ : Algebra E (relPVTowerSubfield hE e 1) :=
    (IntermediateField.inclusion (le_relPVTowerSubfield hE e 1)).toRingHom.toAlgebra
  let _ : Algebra (PVTower hE.restrictDerivation 0) (PVTower hE.restrictDerivation 1) :=
    (pvTowerStepMap hE.restrictDerivation 0).toAlgebra
  let e0 : PVTower hE.restrictDerivation 0 ≃+* E :=
    (pvTowerZeroEquiv hE.restrictDerivation).symm
  have he0 : ∀ x : PVTower hE.restrictDerivation 0,
      e0 (pvTowerDeriv hE.restrictDerivation 0 x) = hE.restrictDerivation (e0 x) := fun x => by
    obtain ⟨m, rfl⟩ := (pvTowerZeroEquiv hE.restrictDerivation).surjective x
    rw [pvTowerZeroEquiv_deriv]
    simp only [e0, RingEquiv.symm_apply_apply]
  have hcomm01 : ∀ x : PVTower hE.restrictDerivation 0,
      relPVTowerEquiv hE e 1 (algebraMap (PVTower hE.restrictDerivation 0)
        (PVTower hE.restrictDerivation 1) x) =
        algebraMap E (relPVTowerSubfield hE e 1) (e0 x) := fun x => by
    obtain ⟨m, rfl⟩ := (pvTowerZeroEquiv hE.restrictDerivation).surjective x
    apply Subtype.ext
    have halgL : algebraMap (PVTower hE.restrictDerivation 0)
        (PVTower hE.restrictDerivation 1) (pvTowerZeroEquiv hE.restrictDerivation m) =
        pvTowerStepMap hE.restrictDerivation 0 (pvTowerZeroEquiv hE.restrictDerivation m) := rfl
    have he0m : e0 (pvTowerZeroEquiv hE.restrictDerivation m) = m :=
      (pvTowerZeroEquiv hE.restrictDerivation).symm_apply_apply m
    have halgR : ((algebraMap E (relPVTowerSubfield hE e 1) m :
        relPVTowerSubfield hE e 1) : CompletePVClosure D_F) = m.1 := rfl
    rw [halgL, coe_relPVTowerEquiv hE e 1, he0m, halgR, pvTowerInfty_step, pvTowerInfty_zero,
      e.commutes]
    rfl
  exact isPVClosure_of_ringEquiv_local e0 (relPVTowerEquiv hE e 1) he0
    (relPVTowerEquiv_deriv e he 1) hcomm01 (isPVClosure_pvTowerStep hE.restrictDerivation 0)

private theorem pvTowerSubfield_over_intermediateField_aux {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    (E : IntermediateField F (CompletePVClosure D_F))
    (hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F))
    [CharZero E] [IsAlgClosed hE.restrictDerivation.constantSubfield] :
    ∃ (E_seq : ℕ → IntermediateField F (CompletePVClosure D_F))
      (hE_le : ∀ i, E ≤ E_seq i)
      (hE_diff : ∀ i, (E_seq i).IsDifferentialIntermediateField (completePVClosureDeriv D_F))
      (e_seq : ∀ i, PVTower hE.restrictDerivation i ≃+* E_seq i),
      E_seq 0 = E ∧
      (∀ {i j : ℕ}, i ≤ j → E_seq i ≤ E_seq j) ∧
      (⨆ i : ℕ, E_seq i) = ⊤ ∧
      (∀ i, ∀ x : PVTower hE.restrictDerivation i,
        e_seq i (pvTowerDeriv hE.restrictDerivation i x) =
          (hE_diff i).restrictDerivation (e_seq i x)) ∧
      (∀ i, ∀ m : E,
        (e_seq i (algebraMap E (PVTower hE.restrictDerivation i) m) : CompletePVClosure D_F) =
          m.1) ∧
      let _ : Algebra E (E_seq 1) := (IntermediateField.inclusion (hE_le 1)).toRingHom.toAlgebra
      IsPVClosure hE.restrictDerivation (hE_diff 1).restrictDerivation := by
  obtain ⟨e, he⟩ := completePVClosure_diffAlgEquiv_of_isCompletePVClosure
    (isCompletePVClosure_of_intermediateField E hE)
  exact ⟨relPVTowerSubfield hE e, le_relPVTowerSubfield hE e, isDiff_relPVTowerSubfield e he,
    relPVTowerEquiv hE e, relPVTowerSubfield_zero hE e, relPVTowerSubfield_mono hE e,
    iSup_relPVTowerSubfield_eq_top hE e, relPVTowerEquiv_deriv e he,
    coe_relPVTowerEquiv_algebraMap hE e, isPVClosure_relPVTowerSubfield_one e he⟩

/-- Every differential intermediate field `E` of `CompletePVClosure D_F` admits an embedded copy of
its entire Picard--Vessiot closure tower `E_i` inside `CompletePVClosure D_F`. -/
theorem pvTowerSubfield_over_intermediateField {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    (E : IntermediateField F (CompletePVClosure D_F))
    (hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F)) :
    let _ : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
    let _ : IsAlgClosed hE.restrictDerivation.constantSubfield :=
      isAlgClosed_constantSubfield_of_intermediateField hE
    ∃ (E_seq : ℕ → IntermediateField F (CompletePVClosure D_F))
      (hE_le : ∀ i, E ≤ E_seq i)
      (hE_diff : ∀ i, (E_seq i).IsDifferentialIntermediateField (completePVClosureDeriv D_F))
      (e_seq : ∀ i, PVTower hE.restrictDerivation i ≃+* E_seq i),
      E_seq 0 = E ∧
      (∀ {i j : ℕ}, i ≤ j → E_seq i ≤ E_seq j) ∧
      (⨆ i : ℕ, E_seq i) = ⊤ ∧
      (∀ i, ∀ x : PVTower hE.restrictDerivation i,
        e_seq i (pvTowerDeriv hE.restrictDerivation i x) =
          (hE_diff i).restrictDerivation (e_seq i x)) ∧
      (∀ i, ∀ m : E,
        (e_seq i (algebraMap E (PVTower hE.restrictDerivation i) m) : CompletePVClosure D_F) =
          m.1) ∧
      let _ : Algebra E (E_seq 1) := (IntermediateField.inclusion (hE_le 1)).toRingHom.toAlgebra
      IsPVClosure hE.restrictDerivation (hE_diff 1).restrictDerivation := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have : IsAlgClosed hE.restrictDerivation.constantSubfield :=
    isAlgClosed_constantSubfield_of_intermediateField hE
  exact pvTowerSubfield_over_intermediateField_aux E hE

/-- Every monic homogeneous linear differential equation over a differential intermediate field
`E` of `CompletePVClosure D_F` has an embedded Picard--Vessiot extension `M` inside
`CompletePVClosure D_F` with `E ≤ M`. -/
theorem exists_isPVSubfieldStep_of_completePVClosure {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    (E : IntermediateField F (CompletePVClosure D_F))
    (hE : E.IsDifferentialIntermediateField (completePVClosureDeriv D_F))
    {n : ℕ} (a : Fin n → E) :
    ∃ (M : IntermediateField F (CompletePVClosure D_F)) (hEM : E ≤ M)
      (hM : M.IsDifferentialIntermediateField (completePVClosureDeriv D_F)),
      IsPVSubfieldStep (completePVClosureDeriv D_F) E M ∧
        let _ : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
        IsPicardVessiotExtFor hE.restrictDerivation hM.restrictDerivation a := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  have : IsAlgClosed hE.restrictDerivation.constantSubfield :=
    isAlgClosed_constantSubfield_of_intermediateField hE
  obtain ⟨E_seq, hE_le, hE_diff, _, -, -, -, -, -, hPV₁⟩ :=
    pvTowerSubfield_over_intermediateField E hE
  let E₁ := E_seq 1
  have hEE₁ : E ≤ E₁ := hE_le 1
  have hE₁_diff : E₁.IsDifferentialIntermediateField (completePVClosureDeriv D_F) := hE_diff 1
  let _ : Algebra E E₁ := (IntermediateField.inclusion hEE₁).toRingHom.toAlgebra
  have hE₁_nnc : Derivation.HasNoNewConstants hE.restrictDerivation hE₁_diff.restrictDerivation :=
    (isPVClosure_iff.mp hPV₁).2.1
  have : IsAlgClosed hE₁_diff.restrictDerivation.constantSubfield :=
    isAlgClosed_constantSubfield_of_hasNoNewConstants (isPVClosure_iff.mp hPV₁).1 hE₁_nnc
  obtain ⟨N, _, _, D_N, hPV_N⟩ := exists_isPicardVessiotExtFor hE.restrictDerivation a
  obtain ⟨ψ, hψ_diff, hψ_base⟩ := exists_diffRingHom_of_isPicardVessiotExtFor
    (isPVClosure_iff.mp hPV₁).1 (RingEquiv.refl E) (fun _ => rfl) hPV_N
    ((isPVClosure_iff.mp hPV₁).2.2.1 a)
  let ψ_infty : N →+* CompletePVClosure D_F := E₁.subtype.comp ψ
  have hψ_infty_diff : ∀ x : N, ψ_infty (D_N x) = completePVClosureDeriv D_F (ψ_infty x) :=
    fun x => by
      dsimp only [ψ_infty, RingHom.coe_comp, Function.comp_apply]
      change (ψ (D_N x) : CompletePVClosure D_F) =
        completePVClosureDeriv D_F (ψ x : CompletePVClosure D_F)
      rw [hψ_diff x]
      rfl
  have hψ_infty_base : ∀ m : E, ψ_infty (algebraMap E N m) = m.1 := fun m => by
    dsimp only [ψ_infty, RingHom.coe_comp, Function.comp_apply]
    change (ψ (algebraMap E N m) : CompletePVClosure D_F) = m.1
    rw [hψ_base m]
    rfl
  let M : IntermediateField F (CompletePVClosure D_F) :=
    { ψ_infty.fieldRange with
      algebraMap_mem' := fun f =>
        ⟨algebraMap E N (algebraMap F E f), hψ_infty_base (algebraMap F E f)⟩ }
  have hEM : E ≤ M := fun x hx => ⟨algebraMap E N ⟨x, hx⟩, hψ_infty_base ⟨x, hx⟩⟩
  have hM_diff : M.IsDifferentialIntermediateField (completePVClosureDeriv D_F) := by
    rintro _ ⟨x, rfl⟩
    exact ⟨D_N x, hψ_infty_diff x⟩
  let _ : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
  let eM : N ≃+* M :=
    RingEquiv.ofBijective
      (ψ_infty.codRestrict M.toSubring fun x => ⟨x, rfl⟩)
      ⟨fun _ _ h => ψ_infty.injective (congrArg (fun z : M => (z : CompletePVClosure D_F)) h),
       fun y => by
         obtain ⟨x, hx⟩ := (y.2 : y.1 ∈ ψ_infty.fieldRange)
         exact ⟨x, Subtype.ext hx⟩⟩
  have heM : ∀ x : N, eM (D_N x) = hM_diff.restrictDerivation (eM x) := fun x => Subtype.ext <| by
    have hlhs : (eM (D_N x) : CompletePVClosure D_F) = ψ_infty (D_N x) := rfl
    have hrhs : (hM_diff.restrictDerivation (eM x) : CompletePVClosure D_F) =
        completePVClosureDeriv D_F (ψ_infty x) := by
      rw [IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply]
      rfl
    rw [hlhs, hrhs, hψ_infty_diff x]
  have hPV_M : IsPicardVessiotExtFor hE.restrictDerivation hM_diff.restrictDerivation a := by
    have hcomp : RingEquiv.refl E ∘ a = a := rfl
    exact hcomp ▸ isPicardVessiotExtFor_of_ringEquiv_local (RingEquiv.refl E) eM
      (fun _ => rfl) heM (fun m => Subtype.ext (hψ_infty_base m)) hPV_N
  exact ⟨M, hEM, hM_diff, ⟨hEM, hE, hM_diff, n, a, hPV_M⟩, hPV_M⟩

/-- Every monic homogeneous linear differential equation over a differential intermediate field
`E` of an arbitrary complete Picard--Vessiot closure `(K, D_K)` of `(F, D_F)` has an embedded
Picard--Vessiot extension `M` inside `K` with `E ≤ M`. -/
theorem exists_isPVSubfieldStep_of_isCompletePVClosure {F : Type u} {K : Type*}
    [Field F] [CharZero F] [Field K] [Algebra F K]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {D_K : Derivation ℤ K K} (hComp : IsCompletePVClosure D_F D_K)
    (E : IntermediateField F K) (hE : E.IsDifferentialIntermediateField D_K)
    {n : ℕ} (a : Fin n → E) :
    ∃ (M : IntermediateField F K) (hEM : E ≤ M) (hM : M.IsDifferentialIntermediateField D_K),
      IsPVSubfieldStep D_K E M ∧
        let _ : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
        IsPicardVessiotExtFor hE.restrictDerivation hM.restrictDerivation a := by
  obtain ⟨e, he⟩ := completePVClosure_diffAlgEquiv_of_isCompletePVClosure hComp
  let E' : IntermediateField F (CompletePVClosure D_F) := E.map e.symm.toAlgHom
  have hE' : E'.IsDifferentialIntermediateField (completePVClosureDeriv D_F) :=
    isDifferentialIntermediateField_map he.symm.toAlgHom hE
  let eE : E' ≃+* E :=
    RingEquiv.ofBijective
      ((e.toRingHom.comp E'.subtype).codRestrict E.toSubring fun y => by
        obtain ⟨x, hx, hxy⟩ := y.2
        have h_eq : e y.1 = x := by
          rw [← hxy]
          exact e.apply_symm_apply x
        exact h_eq.symm ▸ hx)
      ⟨fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)),
       fun ⟨x, hx⟩ => ⟨⟨e.symm x, x, hx, rfl⟩, Subtype.ext (e.apply_symm_apply x)⟩⟩
  have heE : ∀ y : E', eE (hE'.restrictDerivation y) = hE.restrictDerivation (eE y) :=
    fun y => Subtype.ext <| by
      have hlhs : (eE (hE'.restrictDerivation y) : K) = e (completePVClosureDeriv D_F y.1) := by
        change e ((hE'.restrictDerivation y : E') : CompletePVClosure D_F) = _
        rw [IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply]
      have hrhs : (hE.restrictDerivation (eE y) : K) = D_K (e y.1) := by
        rw [IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply]
        rfl
      rw [hlhs, hrhs, he y.1]
  let a' : Fin n → E' := fun j => eE.symm (a j)
  obtain ⟨M', hE'M', hM', -, hPV'⟩ :=
    exists_isPVSubfieldStep_of_completePVClosure E' hE' a'
  let M : IntermediateField F K := M'.map e.toAlgHom
  have hEM : E ≤ M := fun x hx => by
    have hx' : e.symm x ∈ E' := ⟨x, hx, rfl⟩
    exact ⟨e.symm x, hE'M' hx', e.apply_symm_apply x⟩
  have hM : M.IsDifferentialIntermediateField D_K :=
    isDifferentialIntermediateField_map he.toAlgHom hM'
  let _ : Algebra E' M' := (IntermediateField.inclusion hE'M').toRingHom.toAlgebra
  let _ : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
  let eM : M' ≃+* M :=
    RingEquiv.ofBijective
      ((e.toRingHom.comp M'.subtype).codRestrict M.toSubring fun y => ⟨y.1, y.2, rfl⟩)
      ⟨fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)),
       fun ⟨_, y, hy, rfl⟩ => ⟨⟨y, hy⟩, Subtype.ext rfl⟩⟩
  have heM : ∀ y : M', eM (hM'.restrictDerivation y) = hM.restrictDerivation (eM y) :=
    fun y => Subtype.ext <| by
      have hlhs : (eM (hM'.restrictDerivation y) : K) = e (completePVClosureDeriv D_F y.1) := by
        change e ((hM'.restrictDerivation y : M') : CompletePVClosure D_F) = _
        rw [IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply]
      have hrhs : (hM.restrictDerivation (eM y) : K) = D_K (e y.1) := by
        rw [IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply]
        rfl
      rw [hlhs, hrhs, he y.1]
  have hcomm : ∀ y : E', eM (algebraMap E' M' y) = algebraMap E M (eE y) :=
    fun _ => Subtype.ext rfl
  have hPV : IsPicardVessiotExtFor hE.restrictDerivation hM.restrictDerivation a := by
    have hcomp : eE ∘ a' = a := funext fun j => eE.apply_symm_apply (a j)
    exact hcomp ▸ isPicardVessiotExtFor_of_ringEquiv_local eE eM heE heM hcomm hPV'
  exact ⟨M, hEM, hM, ⟨hEM, hE, hM, n, a, hPV⟩, hPV⟩

end RelativizationAndLocalPV

end Papers.arxiv_2203_00705
