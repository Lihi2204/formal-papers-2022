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

public import Papers.arxiv_2203_00705.CompleteClosureUniversal

/-!
# Differential Galois Group and Inverse Limit of the Complete Picard--Vessiot Closure

Setwise invariance of the tower stages `pvTowerSubfield D_F i` under
`Derivation.diffGal F (completePVClosureDeriv D_F)`, compatible differential Galois group
restriction homomorphisms `pvTowerDiffGalRestrict` and `pvTowerInftyDiffGalRestrict` with
surjectivity, identification of one-step restriction kernels `kerPvTowerDiffGalRestrictSuccEquiv`
with `Derivation.diffGal (PVTower D_F i) (pvTowerDeriv D_F (i + 1))`, and the inverse-limit
group isomorphism `diffGalCompletePVClosureEquivLimit` between
`Derivation.diffGal F (completePVClosureDeriv D_F)` and `PVTowerDiffGalLimit D_F`, formalized
with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2203.00705».map_pvTowerSubfield_eq_self`,
  `Papers.«arxiv-2203.00705».mem_pvTowerSubfield_map_iff`,
  `Papers.«arxiv-2203.00705».pvTowerDiffGalEquivSubfield`: setwise invariance of every tower stage
  `pvTowerSubfield D_F i` under $G(F_\infty / F)$ and differential Galois group transport across
  `PVTower D_F i ≃ₐ[F] pvTowerSubfield D_F i`.
- `Papers.«arxiv-2203.00705».pvTowerInftyDiffGalRestrict`,
  `Papers.«arxiv-2203.00705».pvTowerInftyDiffGalRestrict_surjective`,
  `Papers.«arxiv-2203.00705».pvTowerDiffGalRestrict`,
  `Papers.«arxiv-2203.00705».pvTowerDiffGalRestrict_self`,
  `Papers.«arxiv-2203.00705».pvTowerDiffGalRestrict_comp`,
  `Papers.«arxiv-2203.00705».pvTowerDiffGalRestrict_comp_infty`,
  `Papers.«arxiv-2203.00705».pvTowerDiffGalRestrict_surjective`: surjective restriction
  homomorphisms $G(F_\infty / F) \to G(F_i / F)$ and $G(F_j / F) \to G(F_i / F)$ for $i \le j$
  and their functoriality.
- `Papers.«arxiv-2203.00705».kerPvTowerDiffGalRestrictSuccEquiv`: isomorphism
  $\ker(G(F_{i+1} / F) \to G(F_i / F)) \simeq G(F_{i+1} / F_i)$.
- `Papers.«arxiv-2203.00705».PVTowerDiffGalLimit`,
  `Papers.«arxiv-2203.00705».diffGalCompletePVClosureEquivLimit`: realization of
  $G(F_\infty / F)$ as the inverse limit $\varprojlim_i G(F_i / F)$.

## Source correspondence

Corresponds to Andy R. Magid, *The Complete Picard Vessiot Closure* (`arXiv:2203.00705v1`),
Section 1 (Introduction, lines 96--101): inverse-limit identification
$G(F_\infty / F) \simeq \varprojlim_i G(F_i / F)$, surjectivity of restriction
$G(F_i / F) \to G(F_{i-1} / F)$, and kernel identification with $G(F_i / F_{i-1})$.
-/

public section

open scoped Matrix Polynomial IntermediateField

namespace Papers.arxiv_2203_00705

universe u

section Helpers

private noncomputable def diffGalCongr {F E₁ E₂ : Type*} [Field F] [Field E₁] [Field E₂]
    [Algebra F E₁] [Algebra F E₂] {D₁ : Derivation ℤ E₁ E₁} {D₂ : Derivation ℤ E₂ E₂}
    (e : E₁ ≃ₐ[F] E₂) (he : Derivation.IsDifferentialAlgEquiv D₁ D₂ e) :
    Derivation.diffGal F D₁ ≃* Derivation.diffGal F D₂ where
  toFun σ :=
    ⟨e.symm.trans ((σ : E₁ ≃ₐ[F] E₁).trans e), fun y => by
      change e ((σ : E₁ ≃ₐ[F] E₁) (e.symm (D₂ y))) = D₂ (e ((σ : E₁ ≃ₐ[F] E₁) (e.symm y)))
      rw [he.symm y, σ.2 (e.symm y), he]⟩
  invFun τ :=
    ⟨e.trans ((τ : E₂ ≃ₐ[F] E₂).trans e.symm), fun x => by
      change e.symm ((τ : E₂ ≃ₐ[F] E₂) (e (D₁ x))) = D₁ (e.symm ((τ : E₂ ≃ₐ[F] E₂) (e x)))
      rw [he x, τ.2 (e x), he.symm]⟩
  left_inv σ := Subtype.ext <| AlgEquiv.ext fun x => by
    change e.symm (e ((σ : E₁ ≃ₐ[F] E₁) (e.symm (e x)))) = (σ : E₁ ≃ₐ[F] E₁) x
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv τ := Subtype.ext <| AlgEquiv.ext fun y => by
    change e (e.symm ((τ : E₂ ≃ₐ[F] E₂) (e (e.symm y)))) = (τ : E₂ ≃ₐ[F] E₂) y
    rw [e.apply_symm_apply, e.apply_symm_apply]
  map_mul' σ₁ σ₂ := Subtype.ext <| AlgEquiv.ext fun y => by
    change e ((σ₁ * σ₂ : E₁ ≃ₐ[F] E₁) (e.symm y)) =
      e ((σ₁ : E₁ ≃ₐ[F] E₁) (e.symm (e ((σ₂ : E₁ ≃ₐ[F] E₁) (e.symm y)))))
    rw [e.symm_apply_apply, AlgEquiv.mul_apply]

private noncomputable def pvTowerInftyAlgEquiv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    PVTower D_F i ≃ₐ[F] pvTowerSubfield D_F i :=
  AlgEquiv.ofBijective
    ({ toFun := fun x => ⟨pvTowerInfty D_F i x, mem_pvTowerSubfield_iff.mpr ⟨x, rfl⟩⟩
       map_one' := Subtype.ext (map_one (pvTowerInfty D_F i))
       map_mul' := fun x y => Subtype.ext (map_mul (pvTowerInfty D_F i) x y)
       map_zero' := Subtype.ext (map_zero (pvTowerInfty D_F i))
       map_add' := fun x y => Subtype.ext (map_add (pvTowerInfty D_F i) x y)
       commutes' := fun f => Subtype.ext ((pvTowerInfty D_F i).commutes f) } :
      PVTower D_F i →ₐ[F] pvTowerSubfield D_F i)
    ⟨fun _ _ h => pvTowerInfty_injective D_F i (congrArg Subtype.val h),
     fun ⟨_, hz⟩ => let ⟨x, hx⟩ := mem_pvTowerSubfield_iff.mp hz; ⟨x, Subtype.ext hx⟩⟩

private lemma coe_pvTowerInftyAlgEquiv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) (x : PVTower D_F i) :
    (pvTowerInftyAlgEquiv D_F i x : CompletePVClosure D_F) = pvTowerInfty D_F i x := rfl

private lemma pvTowerInftyAlgEquiv_deriv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    Derivation.IsDifferentialAlgEquiv (pvTowerDeriv D_F i)
      (isDifferentialIntermediateField_pvTowerSubfield D_F i).restrictDerivation
      (pvTowerInftyAlgEquiv D_F i) := fun x =>
  Subtype.ext (pvTowerInfty_deriv D_F i x).symm

end Helpers

section TowerStageInvariance

/-! ### Part 1: Tower stage invariance under `G(F_∞ / F)` -/

private lemma map_pvTowerSubfield_le_self {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    ∀ (i : ℕ) (σ : Derivation.diffGal F (completePVClosureDeriv D_F)),
      (pvTowerSubfield D_F i).map
        ((σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) :
          CompletePVClosure D_F →ₐ[F] CompletePVClosure D_F) ≤
        pvTowerSubfield D_F i
  | 0, σ => by
    rw [pvTowerSubfield_zero]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨f, rfl⟩ := IntermediateField.mem_bot.mp hy
    change (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
      (algebraMap F (CompletePVClosure D_F) f) ∈ (⊥ : IntermediateField F (CompletePVClosure D_F))
    rw [(σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).commutes]
    exact IntermediateField.algebraMap_mem _ f
  | i + 1, σ => by
    have ih := map_pvTowerSubfield_le_self D_F i σ
    let h_i := isDifferentialIntermediateField_pvTowerSubfield D_F i
    let h_succ := isDifferentialIntermediateField_pvTowerSubfield D_F (i + 1)
    let _ : Algebra (pvTowerSubfield D_F i) (pvTowerSubfield D_F (i + 1)) :=
      (IntermediateField.inclusion (pvTowerSubfield_mono D_F (Nat.le_succ i))).toRingHom.toAlgebra
    let L : IntermediateField (pvTowerSubfield D_F i) (pvTowerSubfield D_F (i + 1)) :=
      { carrier := {x : pvTowerSubfield D_F (i + 1) |
          (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x.1 ∈ pvTowerSubfield D_F (i + 1)}
        zero_mem' := by
          change (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
            ((0 : pvTowerSubfield D_F (i + 1)) : CompletePVClosure D_F) ∈
            pvTowerSubfield D_F (i + 1)
          rw [ZeroMemClass.coe_zero, map_zero]
          exact (pvTowerSubfield D_F (i + 1)).zero_mem
        one_mem' := by
          change (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
            ((1 : pvTowerSubfield D_F (i + 1)) : CompletePVClosure D_F) ∈
            pvTowerSubfield D_F (i + 1)
          rw [OneMemClass.coe_one, map_one]
          exact (pvTowerSubfield D_F (i + 1)).one_mem
        add_mem' := fun {u v} hu hv => by
          change (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
            ((u + v : pvTowerSubfield D_F (i + 1)) : CompletePVClosure D_F) ∈
            pvTowerSubfield D_F (i + 1)
          rw [IntermediateField.coe_add, map_add]
          exact (pvTowerSubfield D_F (i + 1)).add_mem hu hv
        mul_mem' := fun {u v} hu hv => by
          change (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
            ((u * v : pvTowerSubfield D_F (i + 1)) : CompletePVClosure D_F) ∈
            pvTowerSubfield D_F (i + 1)
          rw [IntermediateField.coe_mul, map_mul]
          exact (pvTowerSubfield D_F (i + 1)).mul_mem hu hv
        inv_mem' := fun {u} hu => by
          change (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
            ((u⁻¹ : pvTowerSubfield D_F (i + 1)) : CompletePVClosure D_F) ∈
            pvTowerSubfield D_F (i + 1)
          rw [IntermediateField.coe_inv, map_inv₀]
          exact (pvTowerSubfield D_F (i + 1)).inv_mem hu
        algebraMap_mem' := fun y =>
          pvTowerSubfield_mono D_F (Nat.le_succ i)
            (ih ⟨y.1, y.2, rfl⟩) }
    have hL_diff : L.IsDifferentialIntermediateField h_succ.restrictDerivation := fun x hx => by
      change (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
        (h_succ.restrictDerivation x).1 ∈ pvTowerSubfield D_F (i + 1)
      rw [IntermediateField.IsDifferentialIntermediateField.coe_restrictDerivation_apply, σ.2]
      exact h_succ hx
    have hPV := isPVClosure_pvTowerSubfield_succ D_F i
    have hiter_coe : ∀ (r : ℕ) (z : pvTowerSubfield D_F (i + 1)),
        ((h_succ.restrictDerivation :
          pvTowerSubfield D_F (i + 1) → pvTowerSubfield D_F (i + 1))^[r] z :
          CompletePVClosure D_F) =
          (completePVClosureDeriv D_F :
            CompletePVClosure D_F → CompletePVClosure D_F)^[r] z.1 := fun r =>
      Nat.rec (fun _ => rfl) (fun _ ihr z => by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ihr z]; rfl) r
    have hiter_σ : ∀ (r : ℕ) (z : CompletePVClosure D_F),
        (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
          ((completePVClosureDeriv D_F :
            CompletePVClosure D_F → CompletePVClosure D_F)^[r] z) =
          (completePVClosureDeriv D_F :
            CompletePVClosure D_F → CompletePVClosure D_F)^[r]
            ((σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) z) := fun r z => by
      induction r with
      | zero => rfl
      | succ r ihr => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', σ.2, ihr]
    have hsol_sub : {x : pvTowerSubfield D_F (i + 1) |
        ∃ (n : ℕ) (a : Fin n → pvTowerSubfield D_F i),
          x ∈ solutionSpace h_succ.restrictDerivation a} ⊆ (L : Set _) := by
      rintro x ⟨n, a, hx⟩
      let b : Fin n → pvTowerSubfield D_F i := fun j =>
        ⟨(σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) (a j).1,
          ih ⟨(a j).1, (a j).2, rfl⟩⟩
      have hb_succ : ∀ j : Fin n, (b j : CompletePVClosure D_F) ∈ pvTowerSubfield D_F (i + 1) :=
        fun j => pvTowerSubfield_mono D_F (Nat.le_succ i) (b j).2
      have hfull_b : HasFullSolutionSet h_succ.restrictDerivation
          (fun j =>
            (⟨(b j : CompletePVClosure D_F), hb_succ j⟩ : pvTowerSubfield D_F (i + 1))) := by
        have hsol_eq : solutionSpace (F := pvTowerSubfield D_F (i + 1)) h_succ.restrictDerivation
            (fun j => ⟨(b j : CompletePVClosure D_F), hb_succ j⟩) =
            solutionSpace (F := pvTowerSubfield D_F i) h_succ.restrictDerivation b := by
          ext y; rfl
        rw [hasFullSolutionSet_iff, hsol_eq]
        exact (isPVClosure_iff.mp hPV).2.2.1 b
      have hx_sol : (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) x.1 ∈
          solutionSpace (completePVClosureDeriv D_F) (fun j => (b j : CompletePVClosure D_F)) := by
        rw [mem_solutionSpace_iff, monicLinearDiffOp_apply] at hx ⊢
        have h0 := congrArg (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
          (congrArg (Subtype.val : pvTowerSubfield D_F (i + 1) → CompletePVClosure D_F) hx)
        have ha_alg : ∀ j : Fin n,
            ((algebraMap (pvTowerSubfield D_F i) (pvTowerSubfield D_F (i + 1)) (a j) :
              pvTowerSubfield D_F (i + 1)) : CompletePVClosure D_F) = (a j).1 := fun _ => rfl
        simpa only [ZeroMemClass.coe_zero, IntermediateField.coe_add, IntermediateField.coe_sum,
          MulMemClass.coe_mul, Algebra.algebraMap_self, RingHom.id_apply, hiter_coe, ha_alg,
          map_zero, map_add, map_sum, map_mul, hiter_σ] using h0
      exact solutionSpace_sub_of_hasFullSolutionSet (isDiffExtension_completePVClosure D_F)
        (hasNoNewConstants_completePVClosure D_F) h_succ hb_succ hfull_b _ hx_sol
    have htop_le : (⊤ : IntermediateField (pvTowerSubfield D_F i) (pvTowerSubfield D_F (i + 1))) ≤
        L :=
      (isPVClosure_iff.mp hPV).2.2.2 ▸ (diffAdjoin_le_iff hL_diff).mpr hsol_sub
    rintro _ ⟨z, hz, rfl⟩
    exact (htop_le IntermediateField.mem_top : (⟨z, hz⟩ : pvTowerSubfield D_F (i + 1)) ∈ L)

/-- Every tower subfield `pvTowerSubfield D_F i` is setwise invariant under every element of
`Derivation.diffGal F (completePVClosureDeriv D_F)`. -/
theorem map_pvTowerSubfield_eq_self {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ)
    (σ : Derivation.diffGal F (completePVClosureDeriv D_F)) :
    (pvTowerSubfield D_F i).map
        ((σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) :
          CompletePVClosure D_F →ₐ[F] CompletePVClosure D_F) =
      pvTowerSubfield D_F i := by
  refine le_antisymm (map_pvTowerSubfield_le_self D_F i σ) fun z hz => ?_
  have hw : (σ⁻¹ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) z ∈
      pvTowerSubfield D_F i :=
    map_pvTowerSubfield_le_self D_F i σ⁻¹ ⟨z, hz, rfl⟩
  refine ⟨(σ⁻¹ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) z, hw, ?_⟩
  change ((σ * σ⁻¹ : Derivation.diffGal F (completePVClosureDeriv D_F)) :
    CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) z = z
  rw [mul_inv_cancel]
  rfl

/-- Membership invariance of `pvTowerSubfield D_F i` under differential automorphisms of
`CompletePVClosure D_F` over `F`. -/
theorem mem_pvTowerSubfield_map_iff {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield] {i : ℕ}
    (σ : Derivation.diffGal F (completePVClosureDeriv D_F)) {z : CompletePVClosure D_F} :
    (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) z ∈ pvTowerSubfield D_F i ↔
      z ∈ pvTowerSubfield D_F i := by
  refine ⟨fun hz => ?_, fun hz => map_pvTowerSubfield_le_self D_F i σ ⟨z, hz, rfl⟩⟩
  have hinv := map_pvTowerSubfield_le_self D_F i σ⁻¹ ⟨_, hz, rfl⟩
  have hmul : (σ⁻¹ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
      ((σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) z) =
      ((σ⁻¹ * σ : Derivation.diffGal F (completePVClosureDeriv D_F)) :
        CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) z := rfl
  change (σ⁻¹ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
    ((σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) z) ∈ pvTowerSubfield D_F i at hinv
  rwa [hmul, inv_mul_cancel] at hinv

/-- Canonical group isomorphism identifying `Derivation.diffGal F (pvTowerDeriv D_F i)` with the
differential Galois group of `pvTowerSubfield D_F i` over `F`. -/
noncomputable def pvTowerDiffGalEquivSubfield {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    Derivation.diffGal F (pvTowerDeriv D_F i) ≃*
      Derivation.diffGal F
        (isDifferentialIntermediateField_pvTowerSubfield D_F i).restrictDerivation :=
  diffGalCongr (pvTowerInftyAlgEquiv D_F i) (pvTowerInftyAlgEquiv_deriv D_F i)

/-- Evaluation of `pvTowerDiffGalEquivSubfield` on embedded tower elements. -/
@[simp]
theorem coe_pvTowerDiffGalEquivSubfield_apply {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ)
    (σ : Derivation.diffGal F (pvTowerDeriv D_F i)) (x : PVTower D_F i) :
    ((pvTowerDiffGalEquivSubfield D_F i σ :
        pvTowerSubfield D_F i ≃ₐ[F] pvTowerSubfield D_F i)
      ⟨pvTowerInfty D_F i x, mem_pvTowerSubfield_iff.mpr ⟨x, rfl⟩⟩ : CompletePVClosure D_F) =
      pvTowerInfty D_F i ((σ : PVTower D_F i ≃ₐ[F] PVTower D_F i) x) := by
  change (pvTowerInftyAlgEquiv D_F i
    ((σ : PVTower D_F i ≃ₐ[F] PVTower D_F i)
      ((pvTowerInftyAlgEquiv D_F i).symm ⟨pvTowerInfty D_F i x, _⟩)) :
      CompletePVClosure D_F) = _
  rw [show (⟨pvTowerInfty D_F i x, mem_pvTowerSubfield_iff.mpr ⟨x, rfl⟩⟩ :
      pvTowerSubfield D_F i) = pvTowerInftyAlgEquiv D_F i x from rfl,
    (pvTowerInftyAlgEquiv D_F i).symm_apply_apply]
  rfl

/-- Compatibility of `(pvTowerDiffGalEquivSubfield D_F i).symm` with `pvTowerInfty`. -/
@[simp]
theorem pvTowerInfty_pvTowerDiffGalEquivSubfield_symm {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ)
    (τ : Derivation.diffGal F
      (isDifferentialIntermediateField_pvTowerSubfield D_F i).restrictDerivation)
    (x : PVTower D_F i) :
    pvTowerInfty D_F i
      (((pvTowerDiffGalEquivSubfield D_F i).symm τ : PVTower D_F i ≃ₐ[F] PVTower D_F i) x) =
      ((τ : pvTowerSubfield D_F i ≃ₐ[F] pvTowerSubfield D_F i)
        ⟨pvTowerInfty D_F i x, mem_pvTowerSubfield_iff.mpr ⟨x, rfl⟩⟩ : CompletePVClosure D_F) := by
  rw [← coe_pvTowerInftyAlgEquiv]
  change (pvTowerInftyAlgEquiv D_F i
    ((pvTowerInftyAlgEquiv D_F i).symm ((τ : pvTowerSubfield D_F i ≃ₐ[F] pvTowerSubfield D_F i)
      (pvTowerInftyAlgEquiv D_F i x))) : CompletePVClosure D_F) = _
  rw [(pvTowerInftyAlgEquiv D_F i).apply_symm_apply]
  rfl

end TowerStageInvariance

section RestrictionAndSurjectivity

/-! ### Part 2: Restriction homomorphisms and surjectivity -/

private noncomputable def restrictToPVTowerSubfield {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    Derivation.diffGal F (completePVClosureDeriv D_F) →*
      Derivation.diffGal F
        (isDifferentialIntermediateField_pvTowerSubfield D_F i).restrictDerivation where
  toFun σ :=
    ⟨AlgEquiv.ofBijective
      ({ toFun := fun y =>
          ⟨(σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) y.1,
            (mem_pvTowerSubfield_map_iff σ).mpr y.2⟩
         map_one' := Subtype.ext (map_one _)
         map_mul' := fun _ _ => Subtype.ext (map_mul _ _ _)
         map_zero' := Subtype.ext (map_zero _)
         map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
         commutes' := fun f => Subtype.ext
           ((σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).commutes f) } :
        pvTowerSubfield D_F i →ₐ[F] pvTowerSubfield D_F i)
      ⟨fun _ _ h => Subtype.ext <|
        (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).injective
          (congrArg Subtype.val h :
            (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) _ =
              (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) _),
       fun y =>
         ⟨⟨(σ⁻¹ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) y.1,
            (mem_pvTowerSubfield_map_iff σ⁻¹).mpr y.2⟩,
          Subtype.ext <| by
            have hmul : (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
                ((σ⁻¹ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) y.1) =
                ((σ * σ⁻¹ : Derivation.diffGal F (completePVClosureDeriv D_F)) :
                  CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) y.1 := rfl
            change (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)
              ((σ⁻¹ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) y.1) = y.1
            rw [hmul, mul_inv_cancel]
            rfl⟩⟩,
     fun y => Subtype.ext (σ.2 y.1)⟩
  map_one' := Subtype.ext <| AlgEquiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := Subtype.ext <| AlgEquiv.ext fun _ => Subtype.ext rfl

/-- Restriction homomorphism `G(F_∞ / F) →* G(F_i / F)` induced by the setwise invariance of
`pvTowerSubfield D_F i`. -/
noncomputable def pvTowerInftyDiffGalRestrict {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    Derivation.diffGal F (completePVClosureDeriv D_F) →*
      Derivation.diffGal F (pvTowerDeriv D_F i) :=
  (pvTowerDiffGalEquivSubfield D_F i).symm.toMonoidHom.comp (restrictToPVTowerSubfield D_F i)

/-- Compatibility of `pvTowerInftyDiffGalRestrict D_F i` with the canonical embedding
`pvTowerInfty D_F i`. -/
@[simp]
theorem pvTowerInfty_pvTowerInftyDiffGalRestrict {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ)
    (σ : Derivation.diffGal F (completePVClosureDeriv D_F)) (x : PVTower D_F i) :
    pvTowerInfty D_F i
      ((pvTowerInftyDiffGalRestrict D_F i σ : PVTower D_F i ≃ₐ[F] PVTower D_F i) x) =
      (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) (pvTowerInfty D_F i x) := by
  rw [pvTowerInftyDiffGalRestrict, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    pvTowerInfty_pvTowerDiffGalEquivSubfield_symm]
  rfl

/-- Uniqueness characterization of `pvTowerInftyDiffGalRestrict D_F i`. -/
theorem pvTowerInftyDiffGalRestrict_unique {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ)
    (σ : Derivation.diffGal F (completePVClosureDeriv D_F))
    (τ : Derivation.diffGal F (pvTowerDeriv D_F i))
    (hτ : ∀ x : PVTower D_F i,
      pvTowerInfty D_F i ((τ : PVTower D_F i ≃ₐ[F] PVTower D_F i) x) =
        (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) (pvTowerInfty D_F i x)) :
    τ = pvTowerInftyDiffGalRestrict D_F i σ :=
  Subtype.ext <| AlgEquiv.ext fun x => pvTowerInfty_injective D_F i <|
    (hτ x).trans (pvTowerInfty_pvTowerInftyDiffGalRestrict D_F i σ x).symm

/-- Every differential automorphism of stage `F_i` over `F` extends to a differential automorphism
of `CompletePVClosure D_F` over `F`. -/
theorem pvTowerInftyDiffGalRestrict_surjective {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    Function.Surjective (pvTowerInftyDiffGalRestrict D_F i) := by
  intro σ_i
  let E := pvTowerSubfield D_F i
  let hE := isDifferentialIntermediateField_pvTowerSubfield D_F i
  let τ_i := pvTowerDiffGalEquivSubfield D_F i σ_i
  let _ : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  let _ : IsAlgClosed hE.restrictDerivation.constantSubfield :=
    isAlgClosed_constantSubfield_of_intermediateField hE
  obtain ⟨e, he⟩ := diffAlgEquiv_completePVClosure_of_intermediateField E hE
  obtain ⟨φ, hφ_diff, hφ_base⟩ :=
    exists_ringEquiv_of_completePVClosure (τ_i : E ≃ₐ[F] E).toRingEquiv τ_i.2
  let ψ : CompletePVClosure D_F ≃+* CompletePVClosure D_F :=
    e.symm.toRingEquiv.trans (φ.trans e.toRingEquiv)
  have hψ_E : ∀ m : E, ψ m.1 = ((τ_i : E ≃ₐ[F] E) m).1 := fun m => by
    change e (φ (e.symm (algebraMap E (CompletePVClosure D_F) m))) =
      algebraMap E (CompletePVClosure D_F) ((τ_i : E ≃ₐ[F] E) m)
    rw [e.symm.commutes m, hφ_base m, e.commutes]
    rfl
  have hψ_F : ∀ f : F, ψ (algebraMap F (CompletePVClosure D_F) f) =
      algebraMap F (CompletePVClosure D_F) f := fun f => by
    have hf : algebraMap F (CompletePVClosure D_F) f = (algebraMap F E f : E).1 := rfl
    rw [hf, hψ_E (algebraMap F E f), (τ_i : E ≃ₐ[F] E).commutes f]
  let σ_alg : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F :=
    { ψ with commutes' := hψ_F }
  have hσ_diff : σ_alg ∈ Derivation.diffGal F (completePVClosureDeriv D_F) := fun z => by
    change e (φ (e.symm (completePVClosureDeriv D_F z))) =
      completePVClosureDeriv D_F (e (φ (e.symm z)))
    rw [he.symm z, hφ_diff, he]
  refine ⟨⟨σ_alg, hσ_diff⟩, (pvTowerInftyDiffGalRestrict_unique D_F i ⟨σ_alg, hσ_diff⟩ σ_i
    fun x => ?_).symm⟩
  let m : E := ⟨pvTowerInfty D_F i x, mem_pvTowerSubfield_iff.mpr ⟨x, rfl⟩⟩
  change pvTowerInfty D_F i ((σ_i : PVTower D_F i ≃ₐ[F] PVTower D_F i) x) = ψ m.1
  rw [hψ_E m]
  exact (coe_pvTowerDiffGalEquivSubfield_apply D_F i σ_i x).symm

private lemma exists_pvTowerMap_eq_diffGal_apply {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {i j : ℕ} (hij : i ≤ j)
    (σ : Derivation.diffGal F (pvTowerDeriv D_F j)) (x : PVTower D_F i) :
    ∃ y : PVTower D_F i,
      pvTowerMap D_F i j hij y =
        (σ : PVTower D_F j ≃ₐ[F] PVTower D_F j) (pvTowerMap D_F i j hij x) := by
  obtain ⟨σ_infty, hσ⟩ := pvTowerInftyDiffGalRestrict_surjective D_F j σ
  refine ⟨(pvTowerInftyDiffGalRestrict D_F i σ_infty : PVTower D_F i ≃ₐ[F] PVTower D_F i) x, ?_⟩
  apply pvTowerInfty_injective D_F j
  rw [pvTowerInfty_comp_map, pvTowerInfty_pvTowerInftyDiffGalRestrict, ← hσ,
    pvTowerInfty_pvTowerInftyDiffGalRestrict, pvTowerInfty_comp_map]

/-- Restriction homomorphism `G(F_j / F) →* G(F_i / F)` for `i ≤ j`. -/
noncomputable def pvTowerDiffGalRestrict {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {i j : ℕ} (hij : i ≤ j) :
    Derivation.diffGal F (pvTowerDeriv D_F j) →* Derivation.diffGal F (pvTowerDeriv D_F i) where
  toFun σ :=
    let f : PVTower D_F i → PVTower D_F i := fun x =>
      (exists_pvTowerMap_eq_diffGal_apply D_F hij σ x).choose
    let g : PVTower D_F i → PVTower D_F i := fun x =>
      (exists_pvTowerMap_eq_diffGal_apply D_F hij σ⁻¹ x).choose
    have hf : ∀ x, pvTowerMap D_F i j hij (f x) =
        (σ : PVTower D_F j ≃ₐ[F] PVTower D_F j) (pvTowerMap D_F i j hij x) := fun x =>
      (exists_pvTowerMap_eq_diffGal_apply D_F hij σ x).choose_spec
    have hg : ∀ x, pvTowerMap D_F i j hij (g x) =
        (σ⁻¹ : PVTower D_F j ≃ₐ[F] PVTower D_F j) (pvTowerMap D_F i j hij x) := fun x =>
      (exists_pvTowerMap_eq_diffGal_apply D_F hij σ⁻¹ x).choose_spec
    ⟨{ toFun := f
       invFun := g
       left_inv := fun x => pvTowerMap_injective D_F hij <| by
         rw [hg, hf]
         have hmul : (σ⁻¹ : PVTower D_F j ≃ₐ[F] PVTower D_F j)
             ((σ : PVTower D_F j ≃ₐ[F] PVTower D_F j) (pvTowerMap D_F i j hij x)) =
             ((σ⁻¹ * σ : Derivation.diffGal F (pvTowerDeriv D_F j)) :
               PVTower D_F j ≃ₐ[F] PVTower D_F j) (pvTowerMap D_F i j hij x) := rfl
         rw [hmul, inv_mul_cancel]
         rfl
       right_inv := fun x => pvTowerMap_injective D_F hij <| by
         rw [hf, hg]
         have hmul : (σ : PVTower D_F j ≃ₐ[F] PVTower D_F j)
             ((σ⁻¹ : PVTower D_F j ≃ₐ[F] PVTower D_F j) (pvTowerMap D_F i j hij x)) =
             ((σ * σ⁻¹ : Derivation.diffGal F (pvTowerDeriv D_F j)) :
               PVTower D_F j ≃ₐ[F] PVTower D_F j) (pvTowerMap D_F i j hij x) := rfl
         rw [hmul, mul_inv_cancel]
         rfl
       map_mul' := fun x y => pvTowerMap_injective D_F hij <| by
         rw [hf, map_mul, map_mul, map_mul, hf, hf]
       map_add' := fun x y => pvTowerMap_injective D_F hij <| by
         rw [hf, map_add, map_add, map_add, hf, hf]
       commutes' := fun a => pvTowerMap_injective D_F hij <| by
         rw [hf, pvTowerMap_algebraMap, (σ : PVTower D_F j ≃ₐ[F] PVTower D_F j).commutes] },
     fun x => pvTowerMap_injective D_F hij <| by
       change pvTowerMap D_F i j hij (f (pvTowerDeriv D_F i x)) =
         pvTowerMap D_F i j hij (pvTowerDeriv D_F i (f x))
       rw [hf, ← pvTowerMap_deriv, σ.2, ← hf]
       exact pvTowerMap_deriv D_F hij (f x)⟩
  map_one' := Subtype.ext <| AlgEquiv.ext fun x => pvTowerMap_injective D_F hij <| by
    change pvTowerMap D_F i j hij
      ((exists_pvTowerMap_eq_diffGal_apply D_F hij (1 : Derivation.diffGal F _) x).choose) =
      pvTowerMap D_F i j hij x
    rw [(exists_pvTowerMap_eq_diffGal_apply D_F hij (1 : Derivation.diffGal F _) x).choose_spec]
    rfl
  map_mul' σ τ := Subtype.ext <| AlgEquiv.ext fun x => pvTowerMap_injective D_F hij <| by
    have hmul : ∀ (η : Derivation.diffGal F (pvTowerDeriv D_F j)) (z : PVTower D_F i),
        pvTowerMap D_F i j hij
          ((exists_pvTowerMap_eq_diffGal_apply D_F hij η z).choose) =
          (η : PVTower D_F j ≃ₐ[F] PVTower D_F j) (pvTowerMap D_F i j hij z) := fun η z =>
      (exists_pvTowerMap_eq_diffGal_apply D_F hij η z).choose_spec
    change pvTowerMap D_F i j hij ((exists_pvTowerMap_eq_diffGal_apply D_F hij (σ * τ) x).choose) =
      pvTowerMap D_F i j hij ((exists_pvTowerMap_eq_diffGal_apply D_F hij σ
        ((exists_pvTowerMap_eq_diffGal_apply D_F hij τ x).choose)).choose)
    rw [hmul (σ * τ) x, hmul σ _, hmul τ x]
    rfl

/-- Compatibility of `pvTowerDiffGalRestrict D_F hij` with `pvTowerMap D_F i j hij`. -/
@[simp]
theorem pvTowerMap_pvTowerDiffGalRestrict {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {i j : ℕ} (hij : i ≤ j)
    (σ : Derivation.diffGal F (pvTowerDeriv D_F j)) (x : PVTower D_F i) :
    pvTowerMap D_F i j hij
      ((pvTowerDiffGalRestrict D_F hij σ : PVTower D_F i ≃ₐ[F] PVTower D_F i) x) =
      (σ : PVTower D_F j ≃ₐ[F] PVTower D_F j) (pvTowerMap D_F i j hij x) := by
  exact (exists_pvTowerMap_eq_diffGal_apply D_F hij σ x).choose_spec

/-- Compatibility of one-step restriction with `pvTowerStepMap D_F i`. -/
@[simp]
theorem pvTowerStepMap_pvTowerDiffGalRestrict {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ)
    (σ : Derivation.diffGal F (pvTowerDeriv D_F (i + 1))) (x : PVTower D_F i) :
    pvTowerStepMap D_F i
      ((pvTowerDiffGalRestrict D_F (Nat.le_succ i) σ : PVTower D_F i ≃ₐ[F] PVTower D_F i) x) =
      (σ : PVTower D_F (i + 1) ≃ₐ[F] PVTower D_F (i + 1)) (pvTowerStepMap D_F i x) := by
  rw [← pvTowerMap_succ, pvTowerMap_pvTowerDiffGalRestrict]

/-- Uniqueness characterization of `pvTowerDiffGalRestrict D_F hij`. -/
theorem pvTowerDiffGalRestrict_unique {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {i j : ℕ} (hij : i ≤ j)
    (σ : Derivation.diffGal F (pvTowerDeriv D_F j))
    (τ : Derivation.diffGal F (pvTowerDeriv D_F i))
    (hτ : ∀ x : PVTower D_F i,
      pvTowerMap D_F i j hij ((τ : PVTower D_F i ≃ₐ[F] PVTower D_F i) x) =
        (σ : PVTower D_F j ≃ₐ[F] PVTower D_F j) (pvTowerMap D_F i j hij x)) :
    τ = pvTowerDiffGalRestrict D_F hij σ :=
  Subtype.ext <| AlgEquiv.ext fun x => pvTowerMap_injective D_F hij <|
    (hτ x).trans (pvTowerMap_pvTowerDiffGalRestrict D_F hij σ x).symm

/-- Restricting from stage `i` to stage `i` is the identity. -/
@[simp]
theorem pvTowerDiffGalRestrict_self {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {i : ℕ} (h : i ≤ i)
    (σ : Derivation.diffGal F (pvTowerDeriv D_F i)) :
    pvTowerDiffGalRestrict D_F h σ = σ :=
  (pvTowerDiffGalRestrict_unique D_F h σ σ fun x => by
    rw [pvTowerMap_self_apply, pvTowerMap_self_apply]).symm

/-- Functoriality of `pvTowerDiffGalRestrict` along `i ≤ j ≤ k`. -/
theorem pvTowerDiffGalRestrict_comp {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) (σ : Derivation.diffGal F (pvTowerDeriv D_F k)) :
    pvTowerDiffGalRestrict D_F hij (pvTowerDiffGalRestrict D_F hjk σ) =
      pvTowerDiffGalRestrict D_F (hij.trans hjk) σ :=
  pvTowerDiffGalRestrict_unique D_F (hij.trans hjk) σ _ fun x => by
    rw [← pvTowerMap_comp D_F hij hjk, pvTowerMap_pvTowerDiffGalRestrict,
      pvTowerMap_pvTowerDiffGalRestrict, pvTowerMap_comp]

/-- Compatibility of `pvTowerDiffGalRestrict` with `pvTowerInftyDiffGalRestrict`. -/
@[simp]
theorem pvTowerDiffGalRestrict_comp_infty {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {i j : ℕ} (hij : i ≤ j)
    (σ : Derivation.diffGal F (completePVClosureDeriv D_F)) :
    pvTowerDiffGalRestrict D_F hij (pvTowerInftyDiffGalRestrict D_F j σ) =
      pvTowerInftyDiffGalRestrict D_F i σ :=
  (pvTowerDiffGalRestrict_unique D_F hij (pvTowerInftyDiffGalRestrict D_F j σ)
    (pvTowerInftyDiffGalRestrict D_F i σ) fun x => pvTowerInfty_injective D_F j <| by
      rw [pvTowerInfty_comp_map, pvTowerInfty_pvTowerInftyDiffGalRestrict,
        pvTowerInfty_pvTowerInftyDiffGalRestrict, pvTowerInfty_comp_map]).symm

/-- Every differential automorphism of stage `F_i` over `F` extends to any higher stage `F_j`. -/
theorem pvTowerDiffGalRestrict_surjective {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] {i j : ℕ} (hij : i ≤ j) :
    Function.Surjective (pvTowerDiffGalRestrict D_F hij) := fun σ_i => by
  obtain ⟨σ_infty, hσ⟩ := pvTowerInftyDiffGalRestrict_surjective D_F i σ_i
  exact ⟨pvTowerInftyDiffGalRestrict D_F j σ_infty,
    (pvTowerDiffGalRestrict_comp_infty D_F hij σ_infty).trans hσ⟩

end RestrictionAndSurjectivity

section KernelIdentification

/-! ### Part 3: Identification of the one-step restriction kernel -/

/-- Membership characterization for the kernel of the one-step restriction
`pvTowerDiffGalRestrict D_F (Nat.le_succ i)`. -/
theorem mem_ker_pvTowerDiffGalRestrictSucc_iff {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ)
    (σ : Derivation.diffGal F (pvTowerDeriv D_F (i + 1))) :
    σ ∈ (pvTowerDiffGalRestrict D_F (Nat.le_succ i)).ker ↔
      ∀ x : PVTower D_F i,
        (σ : PVTower D_F (i + 1) ≃ₐ[F] PVTower D_F (i + 1)) (pvTowerStepMap D_F i x) =
          pvTowerStepMap D_F i x := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro hσ x
    have hx := congrArg
      (fun τ : Derivation.diffGal F (pvTowerDeriv D_F i) =>
        (τ : PVTower D_F i ≃ₐ[F] PVTower D_F i) x) hσ
    rw [← pvTowerStepMap_pvTowerDiffGalRestrict D_F i σ x, hx]
    rfl
  · intro hσ
    refine (pvTowerDiffGalRestrict_unique D_F (Nat.le_succ i) σ 1 fun x => ?_).symm
    have hstep : pvTowerMap D_F i (i + 1) (Nat.le_succ i) x = pvTowerStepMap D_F i x :=
      congrArg (fun f : PVTower D_F i →+* PVTower D_F (i + 1) => f x) (pvTowerMap_succ D_F i)
    have h1 : ((1 : Derivation.diffGal F (pvTowerDeriv D_F i)) :
        PVTower D_F i ≃ₐ[F] PVTower D_F i) x = x := rfl
    rw [h1, hstep, hσ x]

/-- Canonical group isomorphism identifying the kernel of the one-step restriction
`G(F_{i+1} / F) →* G(F_i / F)` with `G(F_{i+1} / F_i)`. -/
noncomputable def kerPvTowerDiffGalRestrictSuccEquiv {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    let _ : Algebra (PVTower D_F i) (PVTower D_F (i + 1)) := (pvTowerStepMap D_F i).toAlgebra
    (pvTowerDiffGalRestrict D_F (Nat.le_succ i)).ker ≃*
      Derivation.diffGal (PVTower D_F i) (pvTowerDeriv D_F (i + 1)) := by
  let _ : Algebra (PVTower D_F i) (PVTower D_F (i + 1)) := (pvTowerStepMap D_F i).toAlgebra
  refine
    { toFun := fun ⟨σ, hσ⟩ =>
        ⟨{ (σ : PVTower D_F (i + 1) ≃ₐ[F] PVTower D_F (i + 1)).toRingEquiv with
           commutes' := (mem_ker_pvTowerDiffGalRestrictSucc_iff D_F i σ).mp hσ },
         σ.2⟩
      invFun := fun τ =>
        ⟨⟨{ (τ : PVTower D_F (i + 1) ≃ₐ[PVTower D_F i] PVTower D_F (i + 1)).toRingEquiv with
            commutes' := fun f => by
              change (τ : PVTower D_F (i + 1) ≃ₐ[PVTower D_F i] PVTower D_F (i + 1))
                (algebraMap F (PVTower D_F (i + 1)) f) =
                algebraMap F (PVTower D_F (i + 1)) f
              rw [← pvTowerStepMap_algebraMap D_F i f]
              exact (τ : PVTower D_F (i + 1) ≃ₐ[PVTower D_F i]
                PVTower D_F (i + 1)).commutes (algebraMap F (PVTower D_F i) f) },
          τ.2⟩,
         (mem_ker_pvTowerDiffGalRestrictSucc_iff D_F i _).mpr fun x =>
           (τ : PVTower D_F (i + 1) ≃ₐ[PVTower D_F i] PVTower D_F (i + 1)).commutes x⟩
      left_inv := fun ⟨σ, hσ⟩ => Subtype.ext <| Subtype.ext <| AlgEquiv.ext fun _ => rfl
      right_inv := fun τ => Subtype.ext <| AlgEquiv.ext fun _ => rfl
      map_mul' := fun ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ => Subtype.ext <| AlgEquiv.ext fun _ => rfl }

/-- Evaluation formula for `kerPvTowerDiffGalRestrictSuccEquiv`. -/
theorem coe_kerPvTowerDiffGalRestrictSuccEquiv_apply {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ)
    (σ : (pvTowerDiffGalRestrict D_F (Nat.le_succ i)).ker) (y : PVTower D_F (i + 1)) :
    let _ : Algebra (PVTower D_F i) (PVTower D_F (i + 1)) := (pvTowerStepMap D_F i).toAlgebra
    ((kerPvTowerDiffGalRestrictSuccEquiv D_F i σ :
        PVTower D_F (i + 1) ≃ₐ[PVTower D_F i] PVTower D_F (i + 1)) y) =
      ((σ : Derivation.diffGal F (pvTowerDeriv D_F (i + 1))) :
        PVTower D_F (i + 1) ≃ₐ[F] PVTower D_F (i + 1)) y := by
  rfl

/-- Evaluation formula for `(kerPvTowerDiffGalRestrictSuccEquiv D_F i).symm`. -/
theorem coe_kerPvTowerDiffGalRestrictSuccEquiv_symm_apply {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] (i : ℕ) :
    let _ : Algebra (PVTower D_F i) (PVTower D_F (i + 1)) := (pvTowerStepMap D_F i).toAlgebra
    ∀ (τ : Derivation.diffGal (PVTower D_F i) (pvTowerDeriv D_F (i + 1)))
      (y : PVTower D_F (i + 1)),
      (((kerPvTowerDiffGalRestrictSuccEquiv D_F i).symm τ :
          Derivation.diffGal F (pvTowerDeriv D_F (i + 1))) :
          PVTower D_F (i + 1) ≃ₐ[F] PVTower D_F (i + 1)) y =
        (τ : PVTower D_F (i + 1) ≃ₐ[PVTower D_F i] PVTower D_F (i + 1)) y := by
  intro _ _ _
  rfl

end KernelIdentification

section InverseLimit

/-! ### Part 4: Inverse limit isomorphism `G(F_∞ / F) ≃* lim_i G(F_i / F)` -/

/-- Inverse limit $\varprojlim_i G(F_i / F)$ realized as the subgroup of compatible families in
`∀ i : ℕ, Derivation.diffGal F (pvTowerDeriv D_F i)`. -/
noncomputable def PVTowerDiffGalLimit {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    Subgroup (∀ i : ℕ, Derivation.diffGal F (pvTowerDeriv D_F i)) where
  carrier := {f | ∀ {i j : ℕ} (hij : i ≤ j), pvTowerDiffGalRestrict D_F hij (f j) = f i}
  one_mem' := fun {_ _} _ => map_one _
  mul_mem' {f g} hf hg := fun {_ _} hij => by
    change pvTowerDiffGalRestrict D_F hij (f _ * g _) = f _ * g _
    rw [map_mul, hf hij, hg hij]
  inv_mem' {f} hf := fun {_ _} hij => by
    change pvTowerDiffGalRestrict D_F hij (f _)⁻¹ = (f _)⁻¹
    rw [map_inv, hf hij]

/-- Definitional formula for `PVTowerDiffGalLimit D_F`. -/
theorem pvTowerDiffGalLimit_def {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    (PVTowerDiffGalLimit D_F :
        Set (∀ i : ℕ, Derivation.diffGal F (pvTowerDeriv D_F i))) =
      {f | ∀ {i j : ℕ} (hij : i ≤ j), pvTowerDiffGalRestrict D_F hij (f j) = f i} := by
  rfl

/-- Membership characterization for `PVTowerDiffGalLimit D_F`. -/
@[simp, grind =]
theorem mem_pvTowerDiffGalLimit_iff {F : Type u} [Field F] [CharZero F]
    {D_F : Derivation ℤ F F} [IsAlgClosed D_F.constantSubfield]
    {f : ∀ i : ℕ, Derivation.diffGal F (pvTowerDeriv D_F i)} :
    f ∈ PVTowerDiffGalLimit D_F ↔
      ∀ {i j : ℕ} (hij : i ≤ j), pvTowerDiffGalRestrict D_F hij (f j) = f i := by
  exact Iff.rfl

private noncomputable def pvTowerDiffGalLimitLiftHom {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield]
    (f : PVTowerDiffGalLimit D_F) :
    CompletePVClosure D_F →+* CompletePVClosure D_F :=
  completePVClosure_lift D_F
    (fun i => (pvTowerInfty D_F i).toRingHom.comp
      ((f : ∀ k : ℕ, Derivation.diffGal F (pvTowerDeriv D_F k)) i :
        PVTower D_F i ≃ₐ[F] PVTower D_F i).toRingHom)
    fun i j hij x => by
      change pvTowerInfty D_F j
        (((f : ∀ k : ℕ, Derivation.diffGal F (pvTowerDeriv D_F k)) j :
          PVTower D_F j ≃ₐ[F] PVTower D_F j) (pvTowerMap D_F i j hij x)) =
        pvTowerInfty D_F i
          (((f : ∀ k : ℕ, Derivation.diffGal F (pvTowerDeriv D_F k)) i :
            PVTower D_F i ≃ₐ[F] PVTower D_F i) x)
      rw [← pvTowerMap_pvTowerDiffGalRestrict D_F hij _ x, mem_pvTowerDiffGalLimit_iff.mp f.2 hij,
        pvTowerInfty_comp_map]

private lemma pvTowerDiffGalLimitLiftHom_of {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield]
    (f : PVTowerDiffGalLimit D_F) (i : ℕ) (x : PVTower D_F i) :
    pvTowerDiffGalLimitLiftHom D_F f (pvTowerInfty D_F i x) =
      pvTowerInfty D_F i
        (((f : ∀ k : ℕ, Derivation.diffGal F (pvTowerDeriv D_F k)) i :
          PVTower D_F i ≃ₐ[F] PVTower D_F i) x) := by
  exact completePVClosure_lift_of D_F _ _ i x

private noncomputable def pvTowerDiffGalLimitToDiffGal {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield]
    (f : PVTowerDiffGalLimit D_F) :
    Derivation.diffGal F (completePVClosureDeriv D_F) :=
  let φ := pvTowerDiffGalLimitLiftHom D_F f
  let ψ := pvTowerDiffGalLimitLiftHom D_F f⁻¹
  have hψφ : ψ.comp φ = RingHom.id _ :=
    completePVClosure_hom_ext D_F fun i => RingHom.ext fun x => by
      change ψ (φ (pvTowerInfty D_F i x)) = pvTowerInfty D_F i x
      rw [pvTowerDiffGalLimitLiftHom_of, pvTowerDiffGalLimitLiftHom_of]
      have hmul : (((f⁻¹ : PVTowerDiffGalLimit D_F) :
            ∀ k : ℕ, Derivation.diffGal F (pvTowerDeriv D_F k)) i :
            PVTower D_F i ≃ₐ[F] PVTower D_F i)
          (((f : ∀ k : ℕ, Derivation.diffGal F (pvTowerDeriv D_F k)) i :
            PVTower D_F i ≃ₐ[F] PVTower D_F i) x) =
          ((((f : ∀ k : ℕ, Derivation.diffGal F (pvTowerDeriv D_F k)) i)⁻¹ *
            (f : ∀ k : ℕ, Derivation.diffGal F (pvTowerDeriv D_F k)) i :
              Derivation.diffGal F (pvTowerDeriv D_F i)) :
            PVTower D_F i ≃ₐ[F] PVTower D_F i) x := rfl
      rw [hmul, inv_mul_cancel]
      rfl
  have hφψ : φ.comp ψ = RingHom.id _ :=
    completePVClosure_hom_ext D_F fun i => RingHom.ext fun x => by
      change φ (ψ (pvTowerInfty D_F i x)) = pvTowerInfty D_F i x
      rw [pvTowerDiffGalLimitLiftHom_of, pvTowerDiffGalLimitLiftHom_of]
      have hmul : ((f : ∀ k : ℕ, Derivation.diffGal F (pvTowerDeriv D_F k)) i :
            PVTower D_F i ≃ₐ[F] PVTower D_F i)
          ((((f⁻¹ : PVTowerDiffGalLimit D_F) :
            ∀ k : ℕ, Derivation.diffGal F (pvTowerDeriv D_F k)) i :
            PVTower D_F i ≃ₐ[F] PVTower D_F i) x) =
          (((f : ∀ k : ℕ, Derivation.diffGal F (pvTowerDeriv D_F k)) i *
            ((f : ∀ k : ℕ, Derivation.diffGal F (pvTowerDeriv D_F k)) i)⁻¹ :
              Derivation.diffGal F (pvTowerDeriv D_F i)) :
            PVTower D_F i ≃ₐ[F] PVTower D_F i) x := rfl
      rw [hmul, mul_inv_cancel]
      rfl
  ⟨{ toFun := φ
     invFun := ψ
     left_inv := fun z => RingHom.congr_fun hψφ z
     right_inv := fun z => RingHom.congr_fun hφψ z
     map_mul' := φ.map_mul
     map_add' := φ.map_add
     commutes' := fun a => by
       have ha : algebraMap F (CompletePVClosure D_F) a =
           pvTowerInfty D_F 0 (algebraMap F (PVTower D_F 0) a) :=
         ((pvTowerInfty D_F 0).commutes a).symm
       rw [ha]
       change φ (pvTowerInfty D_F 0 (algebraMap F (PVTower D_F 0) a)) = _
       rw [pvTowerDiffGalLimitLiftHom_of, AlgEquiv.commutes] },
   fun z => completePVClosure_lift_deriv D_F _ _
     (fun i x => by
       change pvTowerInfty D_F i
         (((f : ∀ k, Derivation.diffGal F (pvTowerDeriv D_F k)) i :
           PVTower D_F i ≃ₐ[F] PVTower D_F i) (pvTowerDeriv D_F i x)) =
         completePVClosureDeriv D_F (pvTowerInfty D_F i
           (((f : ∀ k, Derivation.diffGal F (pvTowerDeriv D_F k)) i :
             PVTower D_F i ≃ₐ[F] PVTower D_F i) x))
       rw [((f : ∀ k, Derivation.diffGal F (pvTowerDeriv D_F k)) i).2 x, pvTowerInfty_deriv]) z⟩

/-- Canonical group isomorphism identifying `Derivation.diffGal F (completePVClosureDeriv D_F)`
with the inverse limit `PVTowerDiffGalLimit D_F`. -/
noncomputable def diffGalCompletePVClosureEquivLimit {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield] :
    Derivation.diffGal F (completePVClosureDeriv D_F) ≃* PVTowerDiffGalLimit D_F where
  toFun σ :=
    ⟨fun i => pvTowerInftyDiffGalRestrict D_F i σ,
     mem_pvTowerDiffGalLimit_iff.mpr fun {i j} hij => pvTowerDiffGalRestrict_comp_infty D_F hij σ⟩
  invFun f := pvTowerDiffGalLimitToDiffGal D_F f
  left_inv σ := by
    refine Subtype.ext <| AlgEquiv.ext fun z => ?_
    have hhom : ((pvTowerDiffGalLimitToDiffGal D_F
        ⟨fun i => pvTowerInftyDiffGalRestrict D_F i σ,
         mem_pvTowerDiffGalLimit_iff.mpr fun {i j} hij =>
           pvTowerDiffGalRestrict_comp_infty D_F hij σ⟩ :
          CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F)).toRingHom =
        (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F).toRingHom :=
      completePVClosure_hom_ext D_F fun i => RingHom.ext fun x => by
        change pvTowerDiffGalLimitLiftHom D_F _ (pvTowerInfty D_F i x) =
          (σ : CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) (pvTowerInfty D_F i x)
        rw [pvTowerDiffGalLimitLiftHom_of]
        exact pvTowerInfty_pvTowerInftyDiffGalRestrict D_F i σ x
    exact RingHom.congr_fun hhom z
  right_inv f := Subtype.ext <| funext fun i =>
    (pvTowerInftyDiffGalRestrict_unique D_F i (pvTowerDiffGalLimitToDiffGal D_F f)
      ((f : ∀ k : ℕ, Derivation.diffGal F (pvTowerDeriv D_F k)) i) fun x =>
        (pvTowerDiffGalLimitLiftHom_of D_F f i x).symm).symm
  map_mul' σ τ := Subtype.ext <| funext fun i =>
    map_mul (pvTowerInftyDiffGalRestrict D_F i) σ τ

/-- Coordinate evaluation of `diffGalCompletePVClosureEquivLimit`. -/
@[simp]
theorem diffGalCompletePVClosureEquivLimit_apply_coe {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield]
    (σ : Derivation.diffGal F (completePVClosureDeriv D_F)) (i : ℕ) :
    ((diffGalCompletePVClosureEquivLimit D_F σ :
        ∀ k : ℕ, Derivation.diffGal F (pvTowerDeriv D_F k)) i) =
      pvTowerInftyDiffGalRestrict D_F i σ := by
  rfl

/-- Evaluation of `(diffGalCompletePVClosureEquivLimit D_F).symm` on `pvTowerInfty D_F i x`. -/
@[simp]
theorem diffGalCompletePVClosureEquivLimit_symm_pvTowerInfty {F : Type u} [Field F] [CharZero F]
    (D_F : Derivation ℤ F F) [IsAlgClosed D_F.constantSubfield]
    (f : PVTowerDiffGalLimit D_F) (i : ℕ) (x : PVTower D_F i) :
    (((diffGalCompletePVClosureEquivLimit D_F).symm f :
        Derivation.diffGal F (completePVClosureDeriv D_F)) :
        CompletePVClosure D_F ≃ₐ[F] CompletePVClosure D_F) (pvTowerInfty D_F i x) =
      pvTowerInfty D_F i
        (((f : ∀ k : ℕ, Derivation.diffGal F (pvTowerDeriv D_F k)) i :
          PVTower D_F i ≃ₐ[F] PVTower D_F i) x) := by
  exact pvTowerDiffGalLimitLiftHom_of D_F f i x

end InverseLimit

end Papers.arxiv_2203_00705
