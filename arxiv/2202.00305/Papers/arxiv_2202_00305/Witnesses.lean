module

public import PaperLib.Algebra.NonAssociative.Leibniz.LeviDecomposition
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2202_00305.MainTheorem
public import TauCeti.Algebra.Lie.Sl2.Standard

import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Semisimple.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Basic
import TauCeti.Algebra.Lie.GeneralLinear.Finrank
import TauCeti.Algebra.Lie.GeneralLinear.Radical
import TauCeti.Algebra.Lie.Sl2.Basic

/-!
# Concrete Witnesses and Errata Counterexamples (Sections 1–2)

This module constructs concrete complex semisimple non-Lie Leibniz algebra witnesses, the nilpotent
sharpness witness, and compiling counterexamples to three flawed structural assertions in Ivan
Kaygorodov, Karimbergen Kudaybergenov, and Inomjon Yuldashev, *Local derivations of semisimple
Leibniz algebras* (`arXiv:2202.00305v2`):

1. **Simplicity of `sl (Fin (n + 2)) K`** over characteristic-zero fields
   (`isSimple_specialLinear`).
2. **Concrete non-Lie semisimple witnesses & nilpotent sharpness witness**:
   - `nonLie_semisimple_witness_sl2_self`: `sl₂(ℂ) ⋉ sl₂(ℂ)`.
   - `nonLie_semisimple_witness_sl2_std`: non-adjoint `sl₂(ℂ) ⋉ V₁`.
   - `nilpotent_sharpness_witness`: the 2-dimensional nilpotent algebra `RightLeibnizWitness ℂ`,
     which is non-semisimple and admits a proper local derivation.
3. **Erratum 1** (`arXiv:2202.00305v2`, Theorem in Section 1.1, lines 123–125):
   `not_exists_isCompl_leibnizKernel_rightLeibnizWitness` refutes the claim that every
   finite-dimensional Leibniz algebra over a field of characteristic zero splits as `S ⋉ I` where
   `I` is the Leibniz kernel.
4. **Erratum 2** (`arXiv:2202.00305v2`, lines 152–156):
   `L₃ := (sl₂(ℂ) × sl₂(ℂ)) ⋉ (Sl2LeftAdj ⊕ Sl2TensorSq)` is semisimple and indecomposable, yet
   its first summand `(sl₂(ℂ) × sl₂(ℂ)) ⋉ Sl2LeftAdj` is decomposable
   (`isDecomposable_sl2LeftAdj_semiDirect`).
5. **Erratum 3** (`arXiv:2202.00305v2`, `\eqref{derirred}`, lines 158–167):
   On the same indecomposable semisimple algebra `L₃`, neither irreducible summand is isomorphic to
   `sl₂(ℂ) × sl₂(ℂ)` as a module (`Γ_S = ∅`), yet projecting the first `sl₂(ℂ)` factor onto
   `Sl2LeftAdj` yields a global derivation not of the form `semiDirectDerivOfParts a 0 π`
   (`exists_derivation_not_eq_zero_theta_sl2ProdWitness`).

All declarations in this module use only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2202_00305

open RightLeibnizAlgebra LieAlgebra LieModule TauCeti
open scoped Papers.arxiv_2202_00305

/-! ### Simplicity of `sl (Fin (n + 2)) K` and product radical helper -/

section SpecialLinearSimplicity

section AssocMatrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Over any characteristic-zero field `K`, `SpecialLinear.sl (Fin (n + 2)) K` is a simple Lie
algebra. -/
theorem isSimple_specialLinear {K : Type*} [Field K] [CharZero K] (n : ℕ) :
    LieAlgebra.IsSimple K (SpecialLinear.sl (Fin (n + 2)) K) := by
  let L := SpecialLinear.sl (Fin (n + 2)) K
  have hnonab : ¬ IsLieAbelian L :=
    SpecialLinear.sl_non_abelian (n := Fin (n + 2)) (R := K) (by simp)
  refine ⟨fun I ↦ ?_, hnonab⟩
  · by_cases hI : I = ⊥
    · exact Or.inl hI
    · refine Or.inr ?_
      obtain ⟨X, hXI, hX0⟩ : ∃ X : L, X ∈ I ∧ X ≠ 0 := by
        by_contra! hall
        exact hI (eq_bot_iff.mpr fun x hx ↦ by rw [LieSubmodule.mem_bot]; exact hall x hx)
      let c : K := ((n + 2 : ℕ) : K)
      have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      let I_mat : LieIdeal K (Matrix (Fin (n + 2)) (Fin (n + 2)) K) :=
        { carrier := {M | M - (c⁻¹ * M.trace) • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) K) ∈
            I.toSubmodule.map L.subtype}
          zero_mem' := ⟨0, I.zero_mem, by simp⟩
          add_mem' := fun {M₁ M₂} h₁ h₂ ↦ by
            change (M₁ + M₂) - (c⁻¹ * (M₁ + M₂).trace) • 1 ∈ I.toSubmodule.map L.subtype
            have hsub : (M₁ + M₂) - (c⁻¹ * (M₁ + M₂).trace) • 1 =
                (M₁ - (c⁻¹ * M₁.trace) • 1) + (M₂ - (c⁻¹ * M₂.trace) • 1) := by
              rw [Matrix.trace_add, mul_add, add_smul]
              abel
            rw [hsub]
            exact Submodule.add_mem _ h₁ h₂
          smul_mem' := fun r M hM ↦ by
            change (r • M) - (c⁻¹ * (r • M).trace) • 1 ∈ I.toSubmodule.map L.subtype
            have hsub : (r • M) - (c⁻¹ * (r • M).trace) • 1 =
                r • (M - (c⁻¹ * M.trace) • 1) := by
              rw [Matrix.trace_smul, smul_eq_mul, smul_sub, smul_smul]
              congr 2
              ring
            rw [hsub]
            exact Submodule.smul_mem _ r hM
          lie_mem := fun {Y M} hM ↦ by
            change ⁅Y, M⁆ - (c⁻¹ * (⁅Y, M⁆ : Matrix (Fin (n + 2)) (Fin (n + 2)) K).trace) • 1 ∈
              I.toSubmodule.map L.subtype
            obtain ⟨M', hM', hM'eq⟩ := hM
            have htrYM : (⁅Y, M⁆ : Matrix (Fin (n + 2)) (Fin (n + 2)) K).trace = 0 := by
              change (Y * M - M * Y).trace = 0
              rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]
            rw [htrYM, mul_zero, zero_smul, sub_zero]
            let Y' : L :=
              ⟨Y - (c⁻¹ * Y.trace) • (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) K), by
                change Y - (c⁻¹ * Y.trace) • 1 ∈ SpecialLinear.sl (Fin (n + 2)) K
                rw [SpecialLinear.mem_sl_iff, Matrix.trace_sub,
                  Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
                change Y.trace - c⁻¹ * Y.trace * c = 0
                rw [mul_comm c⁻¹ Y.trace, mul_assoc, inv_mul_cancel₀ hc, mul_one, sub_self]⟩
            have hM_eq : M = (M' : Matrix (Fin (n + 2)) (Fin (n + 2)) K) + (c⁻¹ * M.trace) • 1 :=
              eq_add_of_sub_eq hM'eq.symm
            have hY_eq : Y = (Y' : Matrix (Fin (n + 2)) (Fin (n + 2)) K) + (c⁻¹ * Y.trace) • 1 :=
              by dsimp [Y']; abel
            have h1L : ∀ Z : Matrix (Fin (n + 2)) (Fin (n + 2)) K,
                ⁅(1 : Matrix (Fin (n + 2)) (Fin (n + 2)) K), Z⁆ = 0 := fun Z ↦ by
              change 1 * Z - Z * 1 = 0
              simp
            have hR1 : ∀ Z : Matrix (Fin (n + 2)) (Fin (n + 2)) K,
                ⁅Z, (1 : Matrix (Fin (n + 2)) (Fin (n + 2)) K)⁆ = 0 := fun Z ↦ by
              change Z * 1 - 1 * Z = 0
              simp
            have hcomm : ⁅Y, M⁆ = (⁅Y', M'⁆ : L).val := by
              conv_lhs => rw [hY_eq, hM_eq, add_lie, lie_add, lie_add, smul_lie, lie_smul,
                lie_smul, h1L, hR1, hR1, smul_zero, smul_zero, add_zero, add_zero]
              simp only [add_zero]
              rfl
            rw [hcomm]
            exact ⟨⁅Y', M'⁆, I.lie_mem hM', rfl⟩ }
      have hX_mem : X.val ∈ I_mat := by
        have htr : X.val.trace = 0 := SpecialLinear.mem_sl_iff.mp X.2
        change X.val - (c⁻¹ * X.val.trace) • 1 ∈ I.toSubmodule.map L.subtype
        rw [htr, mul_zero, zero_smul, sub_zero]
        exact ⟨X, hXI, rfl⟩
      have hX_not_center : X.val ∉ LieAlgebra.center K (Matrix (Fin (n + 2)) (Fin (n + 2)) K) := by
        intro hcen
        obtain ⟨r, hr⟩ := (TauCeti.mem_center_matrix_iff).mp hcen
        have htr0 : X.val.trace = 0 := SpecialLinear.mem_sl_iff.mp X.2
        have htr_r : X.val.trace = r * c := by
          rw [hr, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
        have hr0 : r = 0 := (mul_eq_zero.mp (htr_r.symm.trans htr0)).resolve_right hc
        apply hX0
        ext i j
        rw [hr, hr0, zero_smul]
        rfl
      have hle : TauCeti.slIdeal K (Fin (n + 2)) ≤ I_mat :=
        TauCeti.slIdeal_le_of_notMem_center I_mat (two_ne_zero : (2 : K) ≠ 0) hX_mem hX_not_center
      rw [eq_top_iff]
      intro Y _
      have hY_sl : Y.val ∈ TauCeti.slIdeal K (Fin (n + 2)) :=
        (TauCeti.mem_slIdeal_iff).mpr (SpecialLinear.mem_sl_iff.mp Y.2)
      have hY_mat : Y.val ∈ I_mat := hle hY_sl
      have htrY : Y.val.trace = 0 := SpecialLinear.mem_sl_iff.mp Y.2
      change Y.val - (c⁻¹ * Y.val.trace) • 1 ∈ I.toSubmodule.map L.subtype at hY_mat
      rw [htrY, mul_zero, zero_smul, sub_zero] at hY_mat
      obtain ⟨Y', hY'I, hY'eq⟩ := hY_mat
      have heq : Y' = Y := Subtype.ext hY'eq
      exact heq ▸ hY'I

end AssocMatrix

private lemma hasTrivialRadical_prod {K L₁ L₂ : Type*} [Field K]
    [LieRing L₁] [LieAlgebra K L₁] [LieRing L₂] [LieAlgebra K L₂]
    (h₁ : LieAlgebra.HasTrivialRadical K L₁) (h₂ : LieAlgebra.HasTrivialRadical K L₂) :
    LieAlgebra.HasTrivialRadical K (L₁ × L₂) := by
  rw [LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals] at h₁ h₂ ⊢
  intro I hI
  let I₁ : LieIdeal K L₁ :=
    { toSubmodule := I.toSubmodule.map (LinearMap.fst K L₁ L₂)
      lie_mem := fun {x y} ⟨p, hp, hpx⟩ ↦ by
        refine ⟨⁅(x, (0 : L₂)), p⁆, I.lie_mem hp, ?_⟩
        simpa using congrArg (fun u ↦ ⁅x, u⁆) hpx }
  let I₂ : LieIdeal K L₂ :=
    { toSubmodule := I.toSubmodule.map (LinearMap.snd K L₁ L₂)
      lie_mem := fun {x y} ⟨p, hp, hpx⟩ ↦ by
        refine ⟨⁅((0 : L₁), x), p⁆, I.lie_mem hp, ?_⟩
        simpa using congrArg (fun u ↦ ⁅x, u⁆) hpx }
  have hI₁ : IsLieAbelian I₁ :=
    ⟨fun ⟨x₁, p, hp, hpx⟩ ⟨y₁, q, hq, hqy⟩ ↦ Subtype.ext <| by
      have htr := trivial_lie_zero I I ⟨p, hp⟩ ⟨q, hq⟩
      have hpq : ⁅p.1, q.1⁆ = 0 := congrArg (fun u : I ↦ (u : L₁ × L₂).1) htr
      change ⁅x₁, y₁⁆ = 0
      rw [← hpx, ← hqy]
      exact hpq⟩
  have hI₂ : IsLieAbelian I₂ :=
    ⟨fun ⟨x₂, p, hp, hpx⟩ ⟨y₂, q, hq, hqy⟩ ↦ Subtype.ext <| by
      have htr := trivial_lie_zero I I ⟨p, hp⟩ ⟨q, hq⟩
      have hpq : ⁅p.2, q.2⁆ = 0 := congrArg (fun u : I ↦ (u : L₁ × L₂).2) htr
      change ⁅x₂, y₂⁆ = 0
      rw [← hpx, ← hqy]
      exact hpq⟩
  rw [eq_bot_iff]
  rintro ⟨x₁, x₂⟩ hx
  have hx₁ : x₁ ∈ I₁ := ⟨(x₁, x₂), hx, rfl⟩
  have hx₂ : x₂ ∈ I₂ := ⟨(x₁, x₂), hx, rfl⟩
  rw [h₁ I₁ hI₁, LieSubmodule.mem_bot] at hx₁
  rw [h₂ I₂ hI₂, LieSubmodule.mem_bot] at hx₂
  exact Prod.ext hx₁ hx₂

end SpecialLinearSimplicity

/-! ### Concrete Non-Lie Semisimple Witnesses and Nilpotent Sharpness -/

section ConcreteWitnesses

/-- Non-Lie semisimple witness `sl₂(ℂ) ⋉ sl₂(ℂ)`: it is semisimple, genuinely non-Lie
(`∃ x, ⁅x, x⁆ ≠ 0`), and every local derivation on it is a global right Leibniz derivation. -/
theorem nonLie_semisimple_witness_sl2_self :
    IsSemisimple ℂ (SemiDirect ℂ (SpecialLinear.sl (Fin 2) ℂ) (SpecialLinear.sl (Fin 2) ℂ)) ∧
    (∃ x : SemiDirect ℂ (SpecialLinear.sl (Fin 2) ℂ) (SpecialLinear.sl (Fin 2) ℂ),
      ⁅x, x⁆ ≠ 0) ∧
    (∀ Δ : SemiDirect ℂ (SpecialLinear.sl (Fin 2) ℂ) (SpecialLinear.sl (Fin 2) ℂ) →ₗ[ℂ]
        SemiDirect ℂ (SpecialLinear.sl (Fin 2) ℂ) (SpecialLinear.sl (Fin 2) ℂ),
      IsLocalDerivation ℂ _ Δ →
        ∃ D : RightLeibnizDerivation ℂ
          (SemiDirect ℂ (SpecialLinear.sl (Fin 2) ℂ) (SpecialLinear.sl (Fin 2) ℂ)),
          (D : _ →ₗ[ℂ] _) = Δ) := by
  let _ : LieAlgebra.IsSimple ℂ (SpecialLinear.sl (Fin 2) ℂ) := isSimple_specialLinear 0
  have hss : IsSemisimple ℂ
      (SemiDirect ℂ (SpecialLinear.sl (Fin 2) ℂ) (SpecialLinear.sl (Fin 2) ℂ)) :=
    isSemisimple_semiDirect_self
  have hnonlie : ∃ x : SemiDirect ℂ (SpecialLinear.sl (Fin 2) ℂ) (SpecialLinear.sl (Fin 2) ℂ),
      ⁅x, x⁆ ≠ 0 := by
    let e01 : SpecialLinear.sl (Fin 2) ℂ := SpecialLinear.single 0 1 zero_ne_one 1
    let e10 : SpecialLinear.sl (Fin 2) ℂ := SpecialLinear.single 1 0 one_ne_zero 1
    refine ⟨⟨e01, e10⟩, fun h0 ↦ ?_⟩
    have hsnd := congrArg SemiDirect.snd h0
    rw [SemiDirect.bracket_snd, SemiDirect.rightAct_self, SemiDirect.zero_snd] at hsnd
    have hbr : ⁅e10, e01⁆ = -SpecialLinear.singleSubSingle 0 1 (1 : ℂ) := by
      rw [← lie_skew e10 e01, TauCeti.lie_single_single_eq_singleSubSingle]
    have hval := congrArg (fun X : SpecialLinear.sl (Fin 2) ℂ ↦ X.val 0 0) (hsnd ▸ hbr)
    simp [SpecialLinear.val_singleSubSingle] at hval
  exact ⟨hss, hnonlie, fun _ hΔ ↦ exists_derivation_of_isLocalDerivation_complex hss hΔ⟩

/-- Non-Lie non-adjoint semisimple witness `sl₂(ℂ) ⋉ Sl2Std ℂ 1`: it is semisimple, genuinely
non-Lie, `Sl2Std ℂ 1` is non-isomorphic to `sl₂(ℂ)`, and every local derivation is a global
derivation. -/
theorem nonLie_semisimple_witness_sl2_std :
    IsSemisimple ℂ (SemiDirect ℂ (SpecialLinear.sl (Fin 2) ℂ) (Sl2Std ℂ 1)) ∧
    (∃ x : SemiDirect ℂ (SpecialLinear.sl (Fin 2) ℂ) (Sl2Std ℂ 1), ⁅x, x⁆ ≠ 0) ∧
    IsEmpty (SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ Sl2Std ℂ 1) ∧
    (∀ Δ : SemiDirect ℂ (SpecialLinear.sl (Fin 2) ℂ) (Sl2Std ℂ 1) →ₗ[ℂ]
        SemiDirect ℂ (SpecialLinear.sl (Fin 2) ℂ) (Sl2Std ℂ 1),
      IsLocalDerivation ℂ _ Δ →
        ∃ D : RightLeibnizDerivation ℂ
          (SemiDirect ℂ (SpecialLinear.sl (Fin 2) ℂ) (Sl2Std ℂ 1)),
          (D : _ →ₗ[ℂ] _) = Δ) := by
  let _ : LieAlgebra.IsSimple ℂ (SpecialLinear.sl (Fin 2) ℂ) := isSimple_specialLinear 0
  have hNtriv : ¬ LieModule.IsTrivial (SpecialLinear.sl (Fin 2) ℂ) (Sl2Std ℂ 1) := by
    intro htriv
    have h0 : ⁅TauCeti.slFinTwoBasis ℂ 2, TauCeti.Sl2Std.basis ℂ 1 0⁆ = 0 :=
      htriv.trivial _ _
    rw [TauCeti.Sl2Std.lie_slFinTwoBasis_two, TauCeti.Sl2Std.diag_basis] at h0
    have hv := congrArg (fun v : Sl2Std ℂ 1 ↦ v 0) h0
    simp [TauCeti.Sl2Std.basis_apply] at hv
  have htriv :
      LieModule.maxTrivSubmodule ℂ (SpecialLinear.sl (Fin 2) ℂ) (Sl2Std ℂ 1) = ⊥ :=
    maxTrivSubmodule_eq_bot_of_isIrreducible hNtriv
  have hss : IsSemisimple ℂ (SemiDirect ℂ (SpecialLinear.sl (Fin 2) ℂ) (Sl2Std ℂ 1)) :=
    isSemisimple_semiDirect_iff.mpr ⟨inferInstance, htriv⟩
  have hnonlie :
      ∃ x : SemiDirect ℂ (SpecialLinear.sl (Fin 2) ℂ) (Sl2Std ℂ 1), ⁅x, x⁆ ≠ 0 := by
    refine ⟨⟨TauCeti.slFinTwoBasis ℂ 1, TauCeti.Sl2Std.basis ℂ 1 0⟩, fun h0 ↦ ?_⟩
    have hsnd := congrArg SemiDirect.snd h0
    rw [SemiDirect.bracket_snd, SemiDirect.rightAct_def, SemiDirect.zero_snd, neg_eq_zero,
      TauCeti.Sl2Std.lie_slFinTwoBasis_one, TauCeti.Sl2Std.lower_basis (0 : Fin 2) (by decide)]
      at hsnd
    have hv := congrArg (fun v : Sl2Std ℂ 1 ↦ v 1) hsnd
    simp [TauCeti.Sl2Std.basis_apply] at hv
  have hempty :
      IsEmpty (SpecialLinear.sl (Fin 2) ℂ ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ Sl2Std ℂ 1) :=
    ⟨fun e ↦ by
      have hdim := e.toLinearEquiv.finrank_eq
      rw [TauCeti.finrank_sl, Fintype.card_fin, TauCeti.Sl2Std.finrank_eq] at hdim
      norm_num at hdim⟩
  exact ⟨hss, hnonlie, hempty, fun _ hΔ ↦ exists_derivation_of_isLocalDerivation_complex hss hΔ⟩

/-- Sharpness witness: `RightLeibnizWitness ℂ` is nilpotent, is not semisimple, and admits a
proper local derivation. -/
theorem nilpotent_sharpness_witness :
    IsNilpotent ℂ (RightLeibnizWitness ℂ) ∧
    ¬ IsSemisimple ℂ (RightLeibnizWitness ℂ) ∧
    ∃ Δ : RightLeibnizWitness ℂ →ₗ[ℂ] RightLeibnizWitness ℂ,
      IsProperLocalDerivation ℂ (RightLeibnizWitness ℂ) Δ :=
  ⟨RightLeibnizWitness.isNilpotent,
    RightLeibnizAlgebra.not_isSemisimple_rightLeibnizWitness,
    RightLeibnizWitness.exists_isProperLocalDerivation (two_ne_zero : (2 : ℂ) ≠ 0)⟩

end ConcreteWitnesses

/-! ### Erratum 1 Counterexample: Splitting `leibnizKernel` fails without semisimplicity -/

section Erratum1

private lemma rightLeibnizWitness_mem_kernel_fst_zero
    {k : RightLeibnizWitness ℂ} (hk : k ∈ leibnizKernel ℂ (RightLeibnizWitness ℂ)) :
    k.fst = 0 := by
  rw [leibnizKernel_def] at hk
  induction hk using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨y, rfl⟩ := hy
    exact RightLeibnizWitness.bracket_fst y y
  | zero => exact RightLeibnizWitness.zero_fst
  | add _ _ _ _ hu hv => rw [RightLeibnizWitness.add_fst, hu, hv, add_zero]
  | smul _ _ _ hu => rw [RightLeibnizWitness.smul_fst, hu, mul_zero]

/-- Counterexample to the unrestricted claim of Barnes's theorem with `I = leibnizKernel`: in
`RightLeibnizWitness ℂ`, no right Leibniz subalgebra `S` complements `leibnizKernel`. -/
theorem not_exists_isCompl_leibnizKernel_rightLeibnizWitness :
    ¬ ∃ S : RightLeibnizSubalgebra ℂ (RightLeibnizWitness ℂ),
      IsCompl (leibnizKernel ℂ (RightLeibnizWitness ℂ)) S.toSubmodule := by
  rintro ⟨S, hcompl⟩
  have htop : (⟨1, 0⟩ : RightLeibnizWitness ℂ) ∈
      leibnizKernel ℂ (RightLeibnizWitness ℂ) ⊔ S.toSubmodule :=
    hcompl.codisjoint.eq_top.symm ▸ Submodule.mem_top
  rw [Submodule.mem_sup] at htop
  obtain ⟨k, hk, s, hs, hks⟩ := htop
  have hkfst : k.fst = 0 := rightLeibnizWitness_mem_kernel_fst_zero hk
  have hsfst : s.fst = 1 := by
    have h1 := congrArg RightLeibnizWitness.fst hks
    rw [RightLeibnizWitness.add_fst, hkfst, zero_add] at h1
    exact h1
  have hss_mem : ⁅s, s⁆ ∈ leibnizKernel ℂ (RightLeibnizWitness ℂ) ⊓ S.toSubmodule :=
    ⟨lie_self_mem_leibnizKernel s, S.lie_mem hs hs⟩
  rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hss_mem
  have hsnd := congrArg RightLeibnizWitness.snd hss_mem
  rw [RightLeibnizWitness.bracket_snd, hsfst, mul_one, RightLeibnizWitness.zero_snd] at hsnd
  exact one_ne_zero hsnd

end Erratum1

/-! ### Errata 2 & 3 Counterexample: `(sl₂(ℂ) × sl₂(ℂ)) ⋉ (Sl2LeftAdj ⊕ Sl2TensorSq)` -/

section Errata2And3

/-- Product Lie algebra `sl₂(ℂ) × sl₂(ℂ)`. -/
abbrev Sl2Prod : Type := SpecialLinear.sl (Fin 2) ℂ × SpecialLinear.sl (Fin 2) ℂ

/-- Adjoint `sl₂(ℂ)`-module promoted to an `(sl₂(ℂ) × sl₂(ℂ))`-module with trivial right factor
action. -/
@[ext]
structure Sl2LeftAdj where
  /-- Underlying element of `sl₂(ℂ)`. -/
  val : SpecialLinear.sl (Fin 2) ℂ

instance Sl2LeftAdj.instZero : Zero Sl2LeftAdj where zero := ⟨0⟩
instance Sl2LeftAdj.instAdd : Add Sl2LeftAdj where add a b := ⟨a.val + b.val⟩
instance Sl2LeftAdj.instNeg : Neg Sl2LeftAdj where neg a := ⟨-a.val⟩
instance Sl2LeftAdj.instSub : Sub Sl2LeftAdj where sub a b := ⟨a.val - b.val⟩
instance Sl2LeftAdj.instSMulNat : SMul ℕ Sl2LeftAdj where smul n a := ⟨n • a.val⟩
instance Sl2LeftAdj.instSMulInt : SMul ℤ Sl2LeftAdj where smul z a := ⟨z • a.val⟩
instance Sl2LeftAdj.instSMul : SMul ℂ Sl2LeftAdj where smul r a := ⟨r • a.val⟩

@[simp] theorem Sl2LeftAdj.val_zero : (0 : Sl2LeftAdj).val = 0 := rfl
@[simp] theorem Sl2LeftAdj.val_add (a b : Sl2LeftAdj) : (a + b).val = a.val + b.val := rfl
@[simp] theorem Sl2LeftAdj.val_neg (a : Sl2LeftAdj) : (-a).val = -a.val := rfl
@[simp] theorem Sl2LeftAdj.val_smul (r : ℂ) (a : Sl2LeftAdj) : (r • a).val = r • a.val := rfl

instance Sl2LeftAdj.instAddCommGroup : AddCommGroup Sl2LeftAdj where
  add_assoc a b c := Sl2LeftAdj.ext (add_assoc a.val b.val c.val)
  zero_add a := Sl2LeftAdj.ext (zero_add a.val)
  add_zero a := Sl2LeftAdj.ext (add_zero a.val)
  nsmul n a := n • a
  nsmul_zero a := Sl2LeftAdj.ext (zero_nsmul a.val)
  nsmul_succ n a := Sl2LeftAdj.ext (succ_nsmul a.val n)
  zsmul z a := z • a
  zsmul_zero' a := Sl2LeftAdj.ext (zero_zsmul a.val)
  zsmul_succ' n a := Sl2LeftAdj.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := Sl2LeftAdj.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := Sl2LeftAdj.ext (neg_add_cancel a.val)
  add_comm a b := Sl2LeftAdj.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := Sl2LeftAdj.ext (sub_eq_add_neg a.val b.val)

instance Sl2LeftAdj.instModule : Module ℂ Sl2LeftAdj where
  one_smul a := Sl2LeftAdj.ext (one_smul ℂ a.val)
  mul_smul r s a := Sl2LeftAdj.ext (mul_smul r s a.val)
  smul_zero r := Sl2LeftAdj.ext (smul_zero r)
  smul_add r a b := Sl2LeftAdj.ext (smul_add r a.val b.val)
  add_smul r s a := Sl2LeftAdj.ext (add_smul r s a.val)
  zero_smul a := Sl2LeftAdj.ext (zero_smul ℂ a.val)

instance Sl2LeftAdj.instBracket : Bracket Sl2Prod Sl2LeftAdj where
  bracket x a := ⟨⁅x.1, a.val⁆⟩

@[simp]
theorem Sl2LeftAdj.bracket_val (x : Sl2Prod) (a : Sl2LeftAdj) :
    (⁅x, a⁆ : Sl2LeftAdj).val = ⁅x.1, a.val⁆ := rfl

instance Sl2LeftAdj.instLieRingModule : LieRingModule Sl2Prod Sl2LeftAdj where
  add_lie x y a := Sl2LeftAdj.ext (add_lie x.1 y.1 a.val)
  lie_add x a b := Sl2LeftAdj.ext (lie_add x.1 a.val b.val)
  leibniz_lie x y a := Sl2LeftAdj.ext (leibniz_lie x.1 y.1 a.val)

instance Sl2LeftAdj.instLieModule : LieModule ℂ Sl2Prod Sl2LeftAdj where
  smul_lie r x a := Sl2LeftAdj.ext (smul_lie r x.1 a.val)
  lie_smul r x a := Sl2LeftAdj.ext (lie_smul r x.1 a.val)

private def sl2LeftAdjLinearEquiv : Sl2LeftAdj ≃ₗ[ℂ] SpecialLinear.sl (Fin 2) ℂ where
  toFun := Sl2LeftAdj.val
  invFun x := ⟨x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance Sl2LeftAdj.instFiniteDimensional : FiniteDimensional ℂ Sl2LeftAdj :=
  sl2LeftAdjLinearEquiv.symm.finiteDimensional

theorem Sl2LeftAdj.finrank_eq : Module.finrank ℂ Sl2LeftAdj = 3 := by
  rw [sl2LeftAdjLinearEquiv.finrank_eq, TauCeti.finrank_sl, Fintype.card_fin]
  norm_num

theorem Sl2LeftAdj.isIrreducible : LieModule.IsIrreducible ℂ Sl2Prod Sl2LeftAdj := by
  let _ : LieAlgebra.IsSimple ℂ (SpecialLinear.sl (Fin 2) ℂ) := isSimple_specialLinear 0
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ ?_⟩, eq_bot_or_eq_top := fun N ↦ ?_ }
  · have hmem : (⟨SpecialLinear.single 0 1 zero_ne_one 1⟩ : Sl2LeftAdj) ∈
        (⊥ : LieSubmodule ℂ Sl2Prod Sl2LeftAdj) := h ▸ trivial
    rw [LieSubmodule.mem_bot] at hmem
    have hv := congrArg (fun a : Sl2LeftAdj ↦ a.val.val 0 1) hmem
    simp [SpecialLinear.val_single] at hv
  · let N' : LieIdeal ℂ (SpecialLinear.sl (Fin 2) ℂ) :=
      { toSubmodule :=
          { carrier := {x | (⟨x⟩ : Sl2LeftAdj) ∈ N}
            add_mem' := fun ha hb ↦ N.add_mem ha hb
            zero_mem' := N.zero_mem
            smul_mem' := fun r _ hx ↦ N.smul_mem r hx }
        lie_mem := fun {x y} hy ↦ N.lie_mem (x := (x, 0)) hy }
    rcases (eq_bot_or_eq_top N') with hbot | htop
    · refine Or.inl (eq_bot_iff.mpr fun a ha ↦ ?_)
      have hm : a.val ∈ N' := ha
      rw [hbot, LieSubmodule.mem_bot] at hm
      rw [LieSubmodule.mem_bot]
      exact Sl2LeftAdj.ext hm
    · refine Or.inr (eq_top_iff.mpr fun a _ ↦ ?_)
      have hm : a.val ∈ N' := htop ▸ trivial
      exact hm

theorem Sl2LeftAdj.not_isTrivial : ¬ LieModule.IsTrivial Sl2Prod Sl2LeftAdj := by
  intro htriv
  have h0 : ⁅(SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ),
      (0 : SpecialLinear.sl (Fin 2) ℂ)),
      (⟨SpecialLinear.single 0 1 zero_ne_one 1⟩ : Sl2LeftAdj)⁆ = 0 := htriv.trivial _ _
  have hv := congrArg (fun a : Sl2LeftAdj ↦ a.val.val 0 1) h0
  rw [Sl2LeftAdj.bracket_val, TauCeti.lie_singleSubSingle_single] at hv
  simp [SpecialLinear.val_single] at hv

/-- Tensor square `ℂ² ⊗ (ℂ²)dual ≅ M₂(ℂ)` as an `(sl₂(ℂ) × sl₂(ℂ))`-module via
`⁅(A, B), M⁆ = A * M - M * B`. -/
@[ext]
structure Sl2TensorSq where
  /-- Underlying `2 × 2` complex matrix. -/
  val : Matrix (Fin 2) (Fin 2) ℂ

instance Sl2TensorSq.instZero : Zero Sl2TensorSq where zero := ⟨0⟩
instance Sl2TensorSq.instAdd : Add Sl2TensorSq where add a b := ⟨a.val + b.val⟩
instance Sl2TensorSq.instNeg : Neg Sl2TensorSq where neg a := ⟨-a.val⟩
instance Sl2TensorSq.instSub : Sub Sl2TensorSq where sub a b := ⟨a.val - b.val⟩
instance Sl2TensorSq.instSMulNat : SMul ℕ Sl2TensorSq where smul n a := ⟨n • a.val⟩
instance Sl2TensorSq.instSMulInt : SMul ℤ Sl2TensorSq where smul z a := ⟨z • a.val⟩
instance Sl2TensorSq.instSMul : SMul ℂ Sl2TensorSq where smul r a := ⟨r • a.val⟩

@[simp] theorem Sl2TensorSq.val_zero : (0 : Sl2TensorSq).val = 0 := rfl
@[simp] theorem Sl2TensorSq.val_add (a b : Sl2TensorSq) : (a + b).val = a.val + b.val := rfl
@[simp] theorem Sl2TensorSq.val_neg (a : Sl2TensorSq) : (-a).val = -a.val := rfl
@[simp] theorem Sl2TensorSq.val_smul (r : ℂ) (a : Sl2TensorSq) : (r • a).val = r • a.val := rfl

instance Sl2TensorSq.instAddCommGroup : AddCommGroup Sl2TensorSq where
  add_assoc a b c := Sl2TensorSq.ext (add_assoc a.val b.val c.val)
  zero_add a := Sl2TensorSq.ext (zero_add a.val)
  add_zero a := Sl2TensorSq.ext (add_zero a.val)
  nsmul n a := n • a
  nsmul_zero a := Sl2TensorSq.ext (zero_nsmul a.val)
  nsmul_succ n a := Sl2TensorSq.ext (succ_nsmul a.val n)
  zsmul z a := z • a
  zsmul_zero' a := Sl2TensorSq.ext (zero_zsmul a.val)
  zsmul_succ' n a := Sl2TensorSq.ext (SubNegMonoid.zsmul_succ' n a.val)
  zsmul_neg' n a := Sl2TensorSq.ext (SubNegMonoid.zsmul_neg' n a.val)
  neg_add_cancel a := Sl2TensorSq.ext (neg_add_cancel a.val)
  add_comm a b := Sl2TensorSq.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := Sl2TensorSq.ext (sub_eq_add_neg a.val b.val)

instance Sl2TensorSq.instModule : Module ℂ Sl2TensorSq where
  one_smul a := Sl2TensorSq.ext (one_smul ℂ a.val)
  mul_smul r s a := Sl2TensorSq.ext (mul_smul r s a.val)
  smul_zero r := Sl2TensorSq.ext (smul_zero r)
  smul_add r a b := Sl2TensorSq.ext (smul_add r a.val b.val)
  add_smul r s a := Sl2TensorSq.ext (add_smul r s a.val)
  zero_smul a := Sl2TensorSq.ext (zero_smul ℂ a.val)

instance Sl2TensorSq.instBracket : Bracket Sl2Prod Sl2TensorSq where
  bracket x m := ⟨x.1.val * m.val - m.val * x.2.val⟩

@[simp]
theorem Sl2TensorSq.bracket_val (x : Sl2Prod) (m : Sl2TensorSq) :
    (⁅x, m⁆ : Sl2TensorSq).val = x.1.val * m.val - m.val * x.2.val := rfl

instance Sl2TensorSq.instLieRingModule : LieRingModule Sl2Prod Sl2TensorSq where
  add_lie x y m := Sl2TensorSq.ext <| by
    change (x.1.val + y.1.val) * m.val - m.val * (x.2.val + y.2.val) =
      (x.1.val * m.val - m.val * x.2.val) + (y.1.val * m.val - m.val * y.2.val)
    rw [Matrix.add_mul, Matrix.mul_add]
    abel
  lie_add x m n := Sl2TensorSq.ext <| by
    change x.1.val * (m.val + n.val) - (m.val + n.val) * x.2.val =
      (x.1.val * m.val - m.val * x.2.val) + (x.1.val * n.val - n.val * x.2.val)
    rw [Matrix.mul_add, Matrix.add_mul]
    abel
  leibniz_lie x y m := Sl2TensorSq.ext <| by
    have h1 : (⁅x, y⁆ : Sl2Prod).1.val = x.1.val * y.1.val - y.1.val * x.1.val :=
      SpecialLinear.sl_bracket (Fin 2) ℂ x.1 y.1
    have h2 : (⁅x, y⁆ : Sl2Prod).2.val = x.2.val * y.2.val - y.2.val * x.2.val :=
      SpecialLinear.sl_bracket (Fin 2) ℂ x.2 y.2
    change x.1.val * (y.1.val * m.val - m.val * y.2.val) -
        (y.1.val * m.val - m.val * y.2.val) * x.2.val =
      (⁅x, y⁆.1.val * m.val - m.val * ⁅x, y⁆.2.val) +
        (y.1.val * (x.1.val * m.val - m.val * x.2.val) -
          (x.1.val * m.val - m.val * x.2.val) * y.2.val)
    rw [h1, h2]
    noncomm_ring

instance Sl2TensorSq.instLieModule : LieModule ℂ Sl2Prod Sl2TensorSq where
  smul_lie r x m := Sl2TensorSq.ext <| by
    change (r • x.1.val) * m.val - m.val * (r • x.2.val) =
      r • (x.1.val * m.val - m.val * x.2.val)
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_sub]
  lie_smul r x m := Sl2TensorSq.ext <| by
    change x.1.val * (r • m.val) - (r • m.val) * x.2.val =
      r • (x.1.val * m.val - m.val * x.2.val)
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_sub]

private def sl2TensorSqLinearEquiv : Sl2TensorSq ≃ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := Sl2TensorSq.val
  invFun m := ⟨m⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance Sl2TensorSq.instFiniteDimensional : FiniteDimensional ℂ Sl2TensorSq :=
  sl2TensorSqLinearEquiv.symm.finiteDimensional

theorem Sl2TensorSq.finrank_eq : Module.finrank ℂ Sl2TensorSq = 4 := by
  rw [sl2TensorSqLinearEquiv.finrank_eq, Module.finrank_matrix, Fintype.card_fin]
  norm_num

private lemma sl2TensorSq_mem_left_single (N : LieSubmodule ℂ Sl2Prod Sl2TensorSq)
    (a b : Fin 2) {X : Sl2TensorSq} (hX : X ∈ N) :
    (⟨Matrix.single a b (1 : ℂ) * X.val⟩ : Sl2TensorSq) ∈ N := by
  by_cases hab : a = b
  · subst hab
    fin_cases a <;> dsimp
    · have h1 : (⟨Matrix.single 1 0 (1 : ℂ) * X.val⟩ : Sl2TensorSq) =
          ⁅((SpecialLinear.single 1 0 one_ne_zero (1 : ℂ),
            (0 : SpecialLinear.sl (Fin 2) ℂ)) : Sl2Prod), X⁆ := by
        apply Sl2TensorSq.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [SpecialLinear.val_single, Matrix.mul_apply, Matrix.single_apply]
      have h2 : (⟨Matrix.single 0 0 (1 : ℂ) * X.val⟩ : Sl2TensorSq) =
          ⁅((SpecialLinear.single 0 1 zero_ne_one (1 : ℂ),
            (0 : SpecialLinear.sl (Fin 2) ℂ)) : Sl2Prod),
            (⟨Matrix.single 1 0 (1 : ℂ) * X.val⟩ : Sl2TensorSq)⁆ := by
        apply Sl2TensorSq.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [SpecialLinear.val_single, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]
      rw [h2]
      exact N.lie_mem (h1 ▸ N.lie_mem hX)
    · have h1 : (⟨Matrix.single 0 1 (1 : ℂ) * X.val⟩ : Sl2TensorSq) =
          ⁅((SpecialLinear.single 0 1 zero_ne_one (1 : ℂ),
            (0 : SpecialLinear.sl (Fin 2) ℂ)) : Sl2Prod), X⁆ := by
        apply Sl2TensorSq.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [SpecialLinear.val_single, Matrix.mul_apply, Matrix.single_apply]
      have h2 : (⟨Matrix.single 1 1 (1 : ℂ) * X.val⟩ : Sl2TensorSq) =
          ⁅((SpecialLinear.single 1 0 one_ne_zero (1 : ℂ),
            (0 : SpecialLinear.sl (Fin 2) ℂ)) : Sl2Prod),
            (⟨Matrix.single 0 1 (1 : ℂ) * X.val⟩ : Sl2TensorSq)⁆ := by
        apply Sl2TensorSq.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [SpecialLinear.val_single, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]
      rw [h2]
      exact N.lie_mem (h1 ▸ N.lie_mem hX)
  · have h1 : (⟨Matrix.single a b (1 : ℂ) * X.val⟩ : Sl2TensorSq) =
        ⁅((SpecialLinear.single a b hab (1 : ℂ),
          (0 : SpecialLinear.sl (Fin 2) ℂ)) : Sl2Prod), X⁆ := by
      apply Sl2TensorSq.ext
      ext i j
      simp [SpecialLinear.val_single]
    exact h1 ▸ N.lie_mem hX

private lemma sl2TensorSq_mem_right_single (N : LieSubmodule ℂ Sl2Prod Sl2TensorSq)
    (a b : Fin 2) {X : Sl2TensorSq} (hX : X ∈ N) :
    (⟨X.val * Matrix.single a b (1 : ℂ)⟩ : Sl2TensorSq) ∈ N := by
  by_cases hab : a = b
  · subst hab
    fin_cases a <;> dsimp
    · have h1 : (⟨X.val * Matrix.single 0 1 (1 : ℂ)⟩ : Sl2TensorSq) =
          -⁅(((0 : SpecialLinear.sl (Fin 2) ℂ),
            SpecialLinear.single 0 1 zero_ne_one (1 : ℂ)) : Sl2Prod), X⁆ := by
        apply Sl2TensorSq.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [SpecialLinear.val_single, Matrix.mul_apply, Matrix.single_apply]
      have h2 : (⟨X.val * Matrix.single 0 0 (1 : ℂ)⟩ : Sl2TensorSq) =
          -⁅(((0 : SpecialLinear.sl (Fin 2) ℂ),
            SpecialLinear.single 1 0 one_ne_zero (1 : ℂ)) : Sl2Prod),
            (⟨X.val * Matrix.single 0 1 (1 : ℂ)⟩ : Sl2TensorSq)⁆ := by
        apply Sl2TensorSq.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [SpecialLinear.val_single, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]
      rw [h2]
      exact N.neg_mem (N.lie_mem (h1 ▸ N.neg_mem (N.lie_mem hX)))
    · have h1 : (⟨X.val * Matrix.single 1 0 (1 : ℂ)⟩ : Sl2TensorSq) =
          -⁅(((0 : SpecialLinear.sl (Fin 2) ℂ),
            SpecialLinear.single 1 0 one_ne_zero (1 : ℂ)) : Sl2Prod), X⁆ := by
        apply Sl2TensorSq.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [SpecialLinear.val_single, Matrix.mul_apply, Matrix.single_apply]
      have h2 : (⟨X.val * Matrix.single 1 1 (1 : ℂ)⟩ : Sl2TensorSq) =
          -⁅(((0 : SpecialLinear.sl (Fin 2) ℂ),
            SpecialLinear.single 0 1 zero_ne_one (1 : ℂ)) : Sl2Prod),
            (⟨X.val * Matrix.single 1 0 (1 : ℂ)⟩ : Sl2TensorSq)⁆ := by
        apply Sl2TensorSq.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [SpecialLinear.val_single, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two]
      rw [h2]
      exact N.neg_mem (N.lie_mem (h1 ▸ N.neg_mem (N.lie_mem hX)))
  · have h1 : (⟨X.val * Matrix.single a b (1 : ℂ)⟩ : Sl2TensorSq) =
        -⁅(((0 : SpecialLinear.sl (Fin 2) ℂ),
          SpecialLinear.single a b hab (1 : ℂ)) : Sl2Prod), X⁆ := by
      apply Sl2TensorSq.ext
      ext i j
      simp [SpecialLinear.val_single]
    exact h1 ▸ N.neg_mem (N.lie_mem hX)

theorem Sl2TensorSq.isIrreducible : LieModule.IsIrreducible ℂ Sl2Prod Sl2TensorSq := by
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h ↦ ?_⟩, eq_bot_or_eq_top := fun N ↦ ?_ }
  · have hmem : (⟨1⟩ : Sl2TensorSq) ∈ (⊥ : LieSubmodule ℂ Sl2Prod Sl2TensorSq) := h ▸ trivial
    rw [LieSubmodule.mem_bot] at hmem
    have hv := congrArg (fun m : Sl2TensorSq ↦ m.val 0 0) hmem
    simp at hv
  · by_cases hN : N = ⊥
    · exact Or.inl hN
    · refine Or.inr (eq_top_iff.mpr fun Y _ ↦ ?_)
      obtain ⟨M, hMN, hM0⟩ : ∃ M : Sl2TensorSq, M ∈ N ∧ M ≠ 0 := by
        by_contra! hall
        exact hN (eq_bot_iff.mpr fun m hm ↦ by rw [LieSubmodule.mem_bot]; exact hall m hm)
      have hex : ∃ i₀ j₀ : Fin 2, M.val i₀ j₀ ≠ 0 := by
        by_contra! hall
        exact hM0 (Sl2TensorSq.ext (Matrix.ext hall))
      obtain ⟨i₀, j₀, hij0⟩ := hex
      have hunit : ∀ a b : Fin 2, (⟨Matrix.single a b (1 : ℂ)⟩ : Sl2TensorSq) ∈ N := by
        intro a b
        have hmul := sl2TensorSq_mem_left_single N a i₀
          (sl2TensorSq_mem_right_single N j₀ b hMN)
        have hmat : Matrix.single a i₀ (1 : ℂ) * (M.val * Matrix.single j₀ b (1 : ℂ)) =
            M.val i₀ j₀ • Matrix.single a b (1 : ℂ) := by
          ext i j
          fin_cases i₀ <;> fin_cases j₀
          all_goals
            simp only [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two, Matrix.smul_apply,
              smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
            split_ifs <;> simp_all
        have hsmul : (M.val i₀ j₀)⁻¹ •
            (⟨Matrix.single a i₀ (1 : ℂ) * (M.val * Matrix.single j₀ b 1)⟩ : Sl2TensorSq) =
            ⟨Matrix.single a b (1 : ℂ)⟩ := by
          apply Sl2TensorSq.ext
          change (M.val i₀ j₀)⁻¹ •
            (Matrix.single a i₀ (1 : ℂ) * (M.val * Matrix.single j₀ b 1)) =
            Matrix.single a b (1 : ℂ)
          rw [hmat, smul_smul, inv_mul_cancel₀ hij0, one_smul]
        exact hsmul ▸ N.smul_mem (M.val i₀ j₀)⁻¹ hmul
      have hdecomp : Y = ∑ a : Fin 2, ∑ b : Fin 2,
          Y.val a b • (⟨Matrix.single a b (1 : ℂ)⟩ : Sl2TensorSq) := by
        apply Sl2TensorSq.ext
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Fin.sum_univ_two]
      rw [hdecomp]
      exact N.toSubmodule.sum_mem fun a _ ↦ N.toSubmodule.sum_mem fun b _ ↦
        N.smul_mem (Y.val a b) (hunit a b)

theorem Sl2TensorSq.not_isTrivial : ¬ LieModule.IsTrivial Sl2Prod Sl2TensorSq := by
  intro htriv
  have h0 : ⁅((SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : ℂ),
      (0 : SpecialLinear.sl (Fin 2) ℂ)) : Sl2Prod),
      (⟨1⟩ : Sl2TensorSq)⁆ = 0 := htriv.trivial _ _
  have hv := congrArg (fun m : Sl2TensorSq ↦ m.val 0 0) h0
  simp [SpecialLinear.val_singleSubSingle] at hv

/-- Two-element family of irreducible `Sl2Prod`-modules: `Sl2LeftAdj` at `false` and `Sl2TensorSq`
at `true`. -/
@[expose] def Sl2ProdMod : Bool → Type
  | false => Sl2LeftAdj
  | true => Sl2TensorSq

instance instAddCommGroupSl2ProdMod : ∀ k : Bool, AddCommGroup (Sl2ProdMod k)
  | false => Sl2LeftAdj.instAddCommGroup
  | true => Sl2TensorSq.instAddCommGroup

instance instModuleSl2ProdMod : ∀ k : Bool, Module ℂ (Sl2ProdMod k)
  | false => Sl2LeftAdj.instModule
  | true => Sl2TensorSq.instModule

instance instLieRingModuleSl2ProdMod : ∀ k : Bool, LieRingModule Sl2Prod (Sl2ProdMod k)
  | false => Sl2LeftAdj.instLieRingModule
  | true => Sl2TensorSq.instLieRingModule

instance instLieModuleSl2ProdMod : ∀ k : Bool, LieModule ℂ Sl2Prod (Sl2ProdMod k)
  | false => Sl2LeftAdj.instLieModule
  | true => Sl2TensorSq.instLieModule

instance instFiniteDimensionalSl2ProdMod : ∀ k : Bool, FiniteDimensional ℂ (Sl2ProdMod k)
  | false => Sl2LeftAdj.instFiniteDimensional
  | true => Sl2TensorSq.instFiniteDimensional

theorem Sl2ProdMod.isIrreducible : ∀ k : Bool, LieModule.IsIrreducible ℂ Sl2Prod (Sl2ProdMod k)
  | false => Sl2LeftAdj.isIrreducible
  | true => Sl2TensorSq.isIrreducible

theorem Sl2ProdMod.not_isTrivial : ∀ k : Bool, ¬ LieModule.IsTrivial Sl2Prod (Sl2ProdMod k)
  | false => Sl2LeftAdj.not_isTrivial
  | true => Sl2TensorSq.not_isTrivial

private lemma hasTrivialRadical_sl2Prod : LieAlgebra.HasTrivialRadical ℂ Sl2Prod :=
  hasTrivialRadical_prod
    (TauCeti.instHasTrivialRadicalSl (K := ℂ) (n := Fin 2))
    (TauCeti.instHasTrivialRadicalSl (K := ℂ) (n := Fin 2))

private lemma isSemisimple_sl2Prod : LieAlgebra.IsSemisimple ℂ Sl2Prod := by
  let _ : LieAlgebra.HasTrivialRadical ℂ Sl2Prod := hasTrivialRadical_sl2Prod
  have _ : LieAlgebra.IsKilling ℂ Sl2Prod := inferInstance
  exact inferInstance

/-- `SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k)` is a semisimple right Leibniz algebra. -/
theorem isSemisimple_sl2ProdWitness :
    IsSemisimple ℂ (SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k)) := by
  let _ := isSemisimple_sl2Prod
  exact isSemisimple_semiDirect_iff.mpr
    ⟨isSemisimple_sl2Prod,
      maxTrivSubmodule_pi_eq_bot Sl2ProdMod.isIrreducible Sl2ProdMod.not_isTrivial⟩

private lemma eq_zero_of_forall_lie_eq_zero_sl2Prod {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieAlgebra.HasTrivialRadical ℂ L] {a : L} (ha : ∀ x : L, ⁅x, a⁆ = 0) : a = 0 := by
  let I : LieIdeal ℂ L :=
    { toSubmodule := Submodule.span ℂ {a}
      lie_mem := fun {x y} hy ↦ by
        change y ∈ Submodule.span ℂ {a} at hy
        rw [Submodule.mem_span_singleton] at hy
        obtain ⟨r, rfl⟩ := hy
        rw [lie_smul, ha x, smul_zero]
        exact Submodule.zero_mem _ }
  have hI : IsLieAbelian I :=
    ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ Subtype.ext <| by
      change u ∈ Submodule.span ℂ {a} at hu
      change v ∈ Submodule.span ℂ {a} at hv
      rw [Submodule.mem_span_singleton] at hu hv
      obtain ⟨r, rfl⟩ := hu
      obtain ⟨s, rfl⟩ := hv
      change ⁅r • a, s • a⁆ = 0
      rw [lie_smul, ha, smul_zero]⟩
  have hbot := (LieAlgebra.hasTrivialRadical_iff_no_abelian_ideals ℂ L).mp inferInstance I hI
  have ha_mem : a ∈ I := Submodule.subset_span (Set.mem_singleton a)
  rw [hbot, LieSubmodule.mem_bot] at ha_mem
  exact ha_mem

private lemma prod_sl_ideal_cases (P : LieIdeal ℂ Sl2Prod) :
    (∀ x : Sl2Prod, x ∈ P ↔ x = 0) ∨
    (∀ x : Sl2Prod, x ∈ P) ∨
    (∀ x : Sl2Prod, x ∈ P ↔ x.2 = 0) ∨
    (∀ x : Sl2Prod, x ∈ P ↔ x.1 = 0) := by
  let _ : LieAlgebra.IsSimple ℂ (SpecialLinear.sl (Fin 2) ℂ) := isSimple_specialLinear 0
  let L₁ : LieIdeal ℂ (SpecialLinear.sl (Fin 2) ℂ) :=
    { toSubmodule :=
        { carrier := {a | (a, (0 : SpecialLinear.sl (Fin 2) ℂ)) ∈ P}
          add_mem' := fun {a b} ha hb ↦ by
            change (a + b, (0 : SpecialLinear.sl (Fin 2) ℂ)) ∈ P
            simpa using P.add_mem ha hb
          zero_mem' := P.zero_mem
          smul_mem' := fun r a ha ↦ by
            change (r • a, (0 : SpecialLinear.sl (Fin 2) ℂ)) ∈ P
            simpa using P.smul_mem r ha }
      lie_mem := fun {x y} hy ↦ by
        change (⁅x, y⁆, (0 : SpecialLinear.sl (Fin 2) ℂ)) ∈ P
        simpa using P.lie_mem (x := (x, 0)) hy }
  let L₂ : LieIdeal ℂ (SpecialLinear.sl (Fin 2) ℂ) :=
    { toSubmodule :=
        { carrier := {b | ((0 : SpecialLinear.sl (Fin 2) ℂ), b) ∈ P}
          add_mem' := fun {a b} ha hb ↦ by
            change ((0 : SpecialLinear.sl (Fin 2) ℂ), a + b) ∈ P
            simpa using P.add_mem ha hb
          zero_mem' := P.zero_mem
          smul_mem' := fun r a ha ↦ by
            change ((0 : SpecialLinear.sl (Fin 2) ℂ), r • a) ∈ P
            simpa using P.smul_mem r ha }
      lie_mem := fun {x y} hy ↦ by
        change ((0 : SpecialLinear.sl (Fin 2) ℂ), ⁅x, y⁆) ∈ P
        simpa using P.lie_mem (x := (0, x)) hy }
  have hL₁_mem : ∀ {a b : SpecialLinear.sl (Fin 2) ℂ}, (a, b) ∈ P →
      L₁ = ⊤ ∨ a = 0 := by
    intro a b hab
    rcases (eq_bot_or_eq_top L₁) with hbot | htop
    · refine Or.inr (eq_zero_of_forall_lie_eq_zero_sl2Prod fun x ↦ ?_)
      have hmem : (⁅x, a⁆, (0 : SpecialLinear.sl (Fin 2) ℂ)) ∈ P := by
        simpa using P.lie_mem (x := (x, 0)) hab
      have hmem1 : ⁅x, a⁆ ∈ L₁ := hmem
      rw [hbot, LieSubmodule.mem_bot] at hmem1
      exact hmem1
    · exact Or.inl htop
  have hL₂_mem : ∀ {a b : SpecialLinear.sl (Fin 2) ℂ}, (a, b) ∈ P →
      L₂ = ⊤ ∨ b = 0 := by
    intro a b hab
    rcases (eq_bot_or_eq_top L₂) with hbot | htop
    · refine Or.inr (eq_zero_of_forall_lie_eq_zero_sl2Prod fun y ↦ ?_)
      have hmem : ((0 : SpecialLinear.sl (Fin 2) ℂ), ⁅y, b⁆) ∈ P := by
        simpa using P.lie_mem (x := (0, y)) hab
      have hmem2 : ⁅y, b⁆ ∈ L₂ := hmem
      rw [hbot, LieSubmodule.mem_bot] at hmem2
      exact hmem2
    · exact Or.inl htop
  rcases (eq_bot_or_eq_top L₁) with h1 | h1 <;> rcases (eq_bot_or_eq_top L₂) with h2 | h2
  · refine Or.inl fun ⟨a, b⟩ ↦ ⟨fun hab ↦ ?_, fun h0 ↦ h0 ▸ P.zero_mem⟩
    have ha := (hL₁_mem hab).resolve_left (by rw [h1]; exact bot_ne_top)
    have hb := (hL₂_mem hab).resolve_left (by rw [h2]; exact bot_ne_top)
    exact Prod.ext ha hb
  · refine Or.inr (Or.inr (Or.inr fun ⟨a, b⟩ ↦ ⟨fun hab ↦ ?_, fun ha ↦ ?_⟩))
    · exact (hL₁_mem hab).resolve_left (by rw [h1]; exact bot_ne_top)
    · have hb : ((0 : SpecialLinear.sl (Fin 2) ℂ), b) ∈ P := by change b ∈ L₂; rw [h2]; trivial
      dsimp only at ha; rw [ha]; exact hb
  · refine Or.inr (Or.inr (Or.inl fun ⟨a, b⟩ ↦ ⟨fun hab ↦ ?_, fun hb ↦ ?_⟩))
    · exact (hL₂_mem hab).resolve_left (by rw [h2]; exact bot_ne_top)
    · have ha : (a, (0 : SpecialLinear.sl (Fin 2) ℂ)) ∈ P := by change a ∈ L₁; rw [h1]; trivial
      dsimp only at hb; rw [hb]; exact ha
  · refine Or.inr (Or.inl fun ⟨a, b⟩ ↦ ?_)
    have ha : (a, (0 : SpecialLinear.sl (Fin 2) ℂ)) ∈ P := by change a ∈ L₁; rw [h1]; trivial
    have hb : ((0 : SpecialLinear.sl (Fin 2) ℂ), b) ∈ P := by change b ∈ L₂; rw [h2]; trivial
    simpa using P.add_mem ha hb

private lemma ideal_fst_compl_cases
    {W : Type*} [AddCommGroup W] [Module ℂ W] [LieRingModule Sl2Prod W] [LieModule ℂ Sl2Prod W]
    (hW : LieModule.maxTrivSubmodule ℂ Sl2Prod W = ⊥)
    {I₁ I₂ : RightLeibnizIdeal ℂ (SemiDirect ℂ Sl2Prod W)}
    (hcompl : IsCompl I₁.toSubmodule I₂.toSubmodule) :
    ((∀ x : I₁, x.1.fst = 0) → I₁ = ⊥) ∧
    (∃ (P₁ P₂ : LieIdeal ℂ Sl2Prod),
      (∀ s : Sl2Prod, s ∈ P₁ ↔ ∃ x ∈ I₁, x.fst = s) ∧
      (∀ s : Sl2Prod, s ∈ P₂ ↔ ∃ x ∈ I₂, x.fst = s) ∧
      (∀ s₁ ∈ P₁, ∀ s₂ ∈ P₂, ⁅s₁, s₂⁆ = 0) ∧
      ∀ s : Sl2Prod, ∃ s₁ ∈ P₁, ∃ s₂ ∈ P₂, s₁ + s₂ = s) := by
  let P₁ : LieIdeal ℂ Sl2Prod :=
    { toSubmodule := I₁.toSubmodule.map (SemiDirect.fstHom ℂ Sl2Prod W).toLinearMap
      lie_mem := fun {s t} ⟨x, hx, hxs⟩ ↦ by
        refine ⟨⁅⟨s, 0⟩, x⁆, I₁.lie_mem_right hx, ?_⟩
        change x.fst = t at hxs
        change ⁅s, x.fst⁆ = ⁅s, t⁆
        rw [hxs] }
  let P₂ : LieIdeal ℂ Sl2Prod :=
    { toSubmodule := I₂.toSubmodule.map (SemiDirect.fstHom ℂ Sl2Prod W).toLinearMap
      lie_mem := fun {s t} ⟨x, hx, hxs⟩ ↦ by
        refine ⟨⁅⟨s, 0⟩, x⁆, I₂.lie_mem_right hx, ?_⟩
        change x.fst = t at hxs
        change ⁅s, x.fst⁆ = ⁅s, t⁆
        rw [hxs] }
  have h12 : ∀ s₁ ∈ P₁, ∀ s₂ ∈ P₂, ⁅s₁, s₂⁆ = 0 := by
    rintro s₁ ⟨x₁, hx₁, rfl⟩ s₂ ⟨x₂, hx₂, rfl⟩
    have hmem : ⁅x₁, x₂⁆ ∈ I₁.toSubmodule ⊓ I₂.toSubmodule :=
      ⟨I₁.lie_mem_left hx₁, I₂.lie_mem_right hx₂⟩
    rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
    exact congrArg SemiDirect.fst hmem
  have hsup : ∀ s : Sl2Prod, ∃ s₁ ∈ P₁, ∃ s₂ ∈ P₂, s₁ + s₂ = s := by
    intro s
    have hs : (⟨s, 0⟩ : SemiDirect ℂ Sl2Prod W) ∈ I₁.toSubmodule ⊔ I₂.toSubmodule :=
      hcompl.codisjoint.eq_top.symm ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hs
    obtain ⟨x₁, hx₁, x₂, hx₂, hsum⟩ := hs
    refine ⟨x₁.fst, ⟨x₁, hx₁, rfl⟩, x₂.fst, ⟨x₂, hx₂, rfl⟩, ?_⟩
    exact congrArg SemiDirect.fst hsum
  refine ⟨?_, P₁, P₂, fun _ ↦ Iff.rfl, fun _ ↦ Iff.rfl, h12, hsup⟩
  intro hzero
  rw [eq_bot_iff]
  intro x hx
  have hxfst : x.fst = 0 := hzero ⟨x, hx⟩
  have hw : x.snd ∈ LieModule.maxTrivSubmodule ℂ Sl2Prod W := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro s
    have hs : (⟨s, 0⟩ : SemiDirect ℂ Sl2Prod W) ∈ I₁.toSubmodule ⊔ I₂.toSubmodule :=
      hcompl.codisjoint.eq_top.symm ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hs
    obtain ⟨y₁, hy₁, y₂, hy₂, hsum⟩ := hs
    have hy1_fst : y₁.fst = 0 := hzero ⟨y₁, hy₁⟩
    have hy2_fst : y₂.fst = s := by
      have hf := congrArg SemiDirect.fst hsum
      rw [SemiDirect.add_fst, hy1_fst, zero_add] at hf
      exact hf
    have hmem : ⁅x, y₂⁆ ∈ I₁.toSubmodule ⊓ I₂.toSubmodule :=
      ⟨I₁.lie_mem_left hx, I₂.lie_mem_right hy₂⟩
    rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem
    have hsnd := congrArg SemiDirect.snd hmem
    rw [SemiDirect.bracket_snd, SemiDirect.rightAct_def, hy2_fst, SemiDirect.zero_snd] at hsnd
    exact neg_eq_zero.mp hsnd
  rw [hW, LieSubmodule.mem_bot] at hw
  exact SemiDirect.ext hxfst hw

/-- `SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k)` is an indecomposable semisimple right Leibniz
algebra. -/
theorem isIndecomposable_sl2ProdWitness :
    IsIndecomposable ℂ (SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k)) := by
  have hV : LieModule.maxTrivSubmodule ℂ Sl2Prod (∀ k, Sl2ProdMod k) = ⊥ :=
    maxTrivSubmodule_pi_eq_bot Sl2ProdMod.isIrreducible Sl2ProdMod.not_isTrivial
  refine ⟨⟨⟨0, ⟨0, fun k ↦ match k with
      | false => (⟨SpecialLinear.single 0 1 zero_ne_one 1⟩ : Sl2LeftAdj)
      | true => 0⟩, fun h ↦ ?_⟩⟩, ?_⟩
  · have h0 := congrArg
      (fun z : SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k) ↦ (z.snd false).val.val 0 1) h
    have hrhs : (SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ)).val 0 1 = 1 := by
      simp [SpecialLinear.val_single]
    change (0 : ℂ) = (SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ)).val 0 1 at h0
    rw [hrhs] at h0
    exact zero_ne_one h0
  · rintro ⟨I₁, I₂, hI₁, hI₂, hcompl⟩
    obtain ⟨hk1, P₁, P₂, hP₁, hP₂, h12, hsup⟩ := ideal_fst_compl_cases hV hcompl
    obtain ⟨hk2, _, _, _, _, _, _⟩ := ideal_fst_compl_cases hV hcompl.symm
    have hP1_ne_bot : ¬ ∀ x : Sl2Prod, x ∈ P₁ ↔ x = 0 := by
      intro hbot
      apply hI₁
      apply hk1
      rintro ⟨x, hx⟩
      exact (hbot x.fst).mp ((hP₁ x.fst).mpr ⟨x, hx, rfl⟩)
    have hP2_ne_bot : ¬ ∀ x : Sl2Prod, x ∈ P₂ ↔ x = 0 := by
      intro hbot
      apply hI₂
      apply hk2
      rintro ⟨x, hx⟩
      exact (hbot x.fst).mp ((hP₂ x.fst).mpr ⟨x, hx, rfl⟩)
    have hP1_ne_top : ¬ ∀ x : Sl2Prod, x ∈ P₁ := by
      intro htop
      have hcomm : ∀ s ∈ P₂, s = 0 := by
        intro s hs
        let _ : LieAlgebra.HasTrivialRadical ℂ Sl2Prod := hasTrivialRadical_sl2Prod
        exact eq_zero_of_forall_lie_eq_zero_sl2Prod fun t ↦ h12 t (htop t) s hs
      exact hP2_ne_bot fun s ↦ ⟨hcomm s, fun h0 ↦ h0 ▸ P₂.zero_mem⟩
    have hP2_ne_top : ¬ ∀ x : Sl2Prod, x ∈ P₂ := by
      intro htop
      have hcomm : ∀ s ∈ P₁, s = 0 := by
        intro s hs
        let _ : LieAlgebra.HasTrivialRadical ℂ Sl2Prod := hasTrivialRadical_sl2Prod
        exact eq_zero_of_forall_lie_eq_zero_sl2Prod fun t ↦ by
          rw [← lie_skew, h12 s hs t (htop t), neg_zero]
      exact hP1_ne_bot fun s ↦ ⟨hcomm s, fun h0 ↦ h0 ▸ P₁.zero_mem⟩
    let m₀ : Sl2TensorSq := ⟨Matrix.single 0 0 1⟩
    let v₀ : ∀ k, Sl2ProdMod k := Pi.single true m₀
    have hv_mem : (⟨0, v₀⟩ : SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k)) ∈
        I₁.toSubmodule ⊔ I₂.toSubmodule :=
      hcompl.codisjoint.eq_top.symm ▸ Submodule.mem_top
    rw [Submodule.mem_sup] at hv_mem
    obtain ⟨x₁, hx₁, x₂, hx₂, hxsum⟩ := hv_mem
    let m₁ : Sl2TensorSq := x₁.snd true
    let m₂ : Sl2TensorSq := x₂.snd true
    let H : SpecialLinear.sl (Fin 2) ℂ := SpecialLinear.singleSubSingle 0 1 1
    have hH2 : H.val * H.val = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [H, SpecialLinear.val_singleSubSingle, Matrix.mul_apply, Fin.sum_univ_two]
    have hkill_LR :
        (∀ x : Sl2Prod, x ∈ P₁ ↔ x.2 = 0) →
        (∀ x : Sl2Prod, x ∈ P₂ ↔ x.1 = 0) → False := by
      intro hP1L hP2R
      obtain ⟨y₁, hy₁, hy₁_fst⟩ := (hP₁ (H, 0)).mp ((hP1L (H, 0)).mpr rfl)
      obtain ⟨y₂, hy₂, hy₂_fst⟩ := (hP₂ (0, H)).mp ((hP2R (0, H)).mpr rfl)
      have hmem21 : ⁅x₂, y₁⁆ ∈ I₁.toSubmodule ⊓ I₂.toSubmodule :=
        ⟨I₁.lie_mem_right hy₁, I₂.lie_mem_left hx₂⟩
      rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem21
      have hsnd21 := congrArg
        (fun z : SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k) ↦ (z.snd true).val) hmem21
      change -(y₁.fst.1.val * m₂.val - m₂.val * y₁.fst.2.val) = 0 at hsnd21
      rw [hy₁_fst] at hsnd21
      simp only [ZeroMemClass.coe_zero, Matrix.mul_zero, sub_zero, neg_eq_zero] at hsnd21
      have hx2_zero : m₂.val = 0 := by
        calc
          m₂.val = (H.val * H.val) * m₂.val := by rw [hH2, one_mul]
          _ = H.val * (H.val * m₂.val) := Matrix.mul_assoc _ _ _
          _ = 0 := by rw [hsnd21, Matrix.mul_zero]
      have hmem12 : ⁅x₁, y₂⁆ ∈ I₁.toSubmodule ⊓ I₂.toSubmodule :=
        ⟨I₁.lie_mem_left hx₁, I₂.lie_mem_right hy₂⟩
      rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem12
      have hsnd12 := congrArg
        (fun z : SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k) ↦ (z.snd true).val) hmem12
      change -(y₂.fst.1.val * m₁.val - m₁.val * y₂.fst.2.val) = 0 at hsnd12
      rw [hy₂_fst] at hsnd12
      simp only [ZeroMemClass.coe_zero, Matrix.zero_mul, zero_sub, neg_neg] at hsnd12
      have hx1_zero : m₁.val = 0 := by
        calc
          m₁.val = m₁.val * (H.val * H.val) := by rw [hH2, mul_one]
          _ = (m₁.val * H.val) * H.val := (Matrix.mul_assoc _ _ _).symm
          _ = 0 := by rw [hsnd12, Matrix.zero_mul]
      have hm0 : m₀.val = 0 := by
        have hsum1 := congrArg
          (fun z : SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k) ↦ (z.snd true).val) hxsum
        rw [SemiDirect.add_snd, Pi.add_apply] at hsum1
        change m₁.val + m₂.val = m₀.val at hsum1
        rw [hx1_zero, hx2_zero, add_zero] at hsum1
        exact hsum1.symm
      have hm0_00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hm0
      simp [m₀] at hm0_00
    have hkill_RL :
        (∀ x : Sl2Prod, x ∈ P₁ ↔ x.1 = 0) →
        (∀ x : Sl2Prod, x ∈ P₂ ↔ x.2 = 0) → False := by
      intro hP1R hP2L
      obtain ⟨y₁, hy₁, hy₁_fst⟩ := (hP₁ (0, H)).mp ((hP1R (0, H)).mpr rfl)
      obtain ⟨y₂, hy₂, hy₂_fst⟩ := (hP₂ (H, 0)).mp ((hP2L (H, 0)).mpr rfl)
      have hmem12 : ⁅x₁, y₂⁆ ∈ I₁.toSubmodule ⊓ I₂.toSubmodule :=
        ⟨I₁.lie_mem_left hx₁, I₂.lie_mem_right hy₂⟩
      rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem12
      have hsnd12 := congrArg
        (fun z : SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k) ↦ (z.snd true).val) hmem12
      change -(y₂.fst.1.val * m₁.val - m₁.val * y₂.fst.2.val) = 0 at hsnd12
      rw [hy₂_fst] at hsnd12
      simp only [ZeroMemClass.coe_zero, Matrix.mul_zero, sub_zero, neg_eq_zero] at hsnd12
      have hx1_zero : m₁.val = 0 := by
        calc
          m₁.val = (H.val * H.val) * m₁.val := by rw [hH2, one_mul]
          _ = H.val * (H.val * m₁.val) := Matrix.mul_assoc _ _ _
          _ = 0 := by rw [hsnd12, Matrix.mul_zero]
      have hmem21 : ⁅x₂, y₁⁆ ∈ I₁.toSubmodule ⊓ I₂.toSubmodule :=
        ⟨I₁.lie_mem_right hy₁, I₂.lie_mem_left hx₂⟩
      rw [hcompl.disjoint.eq_bot, Submodule.mem_bot] at hmem21
      have hsnd21 := congrArg
        (fun z : SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k) ↦ (z.snd true).val) hmem21
      change -(y₁.fst.1.val * m₂.val - m₂.val * y₁.fst.2.val) = 0 at hsnd21
      rw [hy₁_fst] at hsnd21
      simp only [ZeroMemClass.coe_zero, Matrix.zero_mul, zero_sub, neg_neg] at hsnd21
      have hx2_zero : m₂.val = 0 := by
        calc
          m₂.val = m₂.val * (H.val * H.val) := by rw [hH2, mul_one]
          _ = (m₂.val * H.val) * H.val := (Matrix.mul_assoc _ _ _).symm
          _ = 0 := by rw [hsnd21, Matrix.zero_mul]
      have hm0 : m₀.val = 0 := by
        have hsum1 := congrArg
          (fun z : SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k) ↦ (z.snd true).val) hxsum
        rw [SemiDirect.add_snd, Pi.add_apply] at hsum1
        change m₁.val + m₂.val = m₀.val at hsum1
        rw [hx1_zero, hx2_zero, add_zero] at hsum1
        exact hsum1.symm
      have hm0_00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hm0
      simp [m₀] at hm0_00
    rcases prod_sl_ideal_cases P₁ with h1 | h1 | hP1L | hP1R
    · exact hP1_ne_bot h1
    · exact hP1_ne_top h1
    · rcases prod_sl_ideal_cases P₂ with h2 | h2 | hP2L | hP2R
      · exact hP2_ne_bot h2
      · exact hP2_ne_top h2
      · obtain ⟨u, hu, v, hv, huv⟩ := hsup (0, H)
        have hu2 : u.2 = 0 := (hP1L u).mp hu
        have hv2 : v.2 = 0 := (hP2L v).mp hv
        have huv2 := congrArg Prod.snd huv
        rw [Prod.snd_add, hu2, hv2, add_zero] at huv2
        have h00 := congrArg (fun X : SpecialLinear.sl (Fin 2) ℂ ↦ X.val 0 0) huv2
        simp [H, SpecialLinear.val_singleSubSingle] at h00
      · exact hkill_LR hP1L hP2R
    · rcases prod_sl_ideal_cases P₂ with h2 | h2 | hP2L | hP2R
      · exact hP2_ne_bot h2
      · exact hP2_ne_top h2
      · exact hkill_RL hP1R hP2L
      · obtain ⟨u, hu, v, hv, huv⟩ := hsup (H, 0)
        have hu1 : u.1 = 0 := (hP1R u).mp hu
        have hv1 : v.1 = 0 := (hP2R v).mp hv
        have huv1 := congrArg Prod.fst huv
        rw [Prod.fst_add, hu1, hv1, add_zero] at huv1
        have h00 := congrArg (fun X : SpecialLinear.sl (Fin 2) ℂ ↦ X.val 0 0) huv1
        simp [H, SpecialLinear.val_singleSubSingle] at h00

/-- Counterexample to the claim that every direct summand `S ⋉ V_k` of an indecomposable semisimple
Leibniz algebra is indecomposable: `SemiDirect ℂ Sl2Prod Sl2LeftAdj` is decomposable, even though
`SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k)` is semisimple and indecomposable. -/
theorem isDecomposable_sl2LeftAdj_semiDirect :
    IsDecomposable ℂ (SemiDirect ℂ Sl2Prod Sl2LeftAdj) := by
  let I₁ : RightLeibnizIdeal ℂ (SemiDirect ℂ Sl2Prod Sl2LeftAdj) :=
    { carrier := {x : SemiDirect ℂ Sl2Prod Sl2LeftAdj | x.fst.2 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb ↦ by
        change a.fst.2 + b.fst.2 = 0
        rw [ha, hb, add_zero]
      smul_mem' := fun r a ha ↦ by
        change r • a.fst.2 = 0
        rw [ha, smul_zero]
      lie_mem_left' := fun {x y} hx ↦ by
        change ⁅x.fst.2, y.fst.2⁆ = 0
        rw [hx, zero_lie]
      lie_mem_right' := fun {x y} hy ↦ by
        change ⁅x.fst.2, y.fst.2⁆ = 0
        rw [hy, lie_zero] }
  let I₂ : RightLeibnizIdeal ℂ (SemiDirect ℂ Sl2Prod Sl2LeftAdj) :=
    { carrier := {x : SemiDirect ℂ Sl2Prod Sl2LeftAdj | x.fst.1 = 0 ∧ x.snd = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {a b} ha hb ↦
        ⟨by change a.fst.1 + b.fst.1 = 0; rw [ha.1, hb.1, add_zero],
         by change a.snd + b.snd = 0; rw [ha.2, hb.2, add_zero]⟩
      smul_mem' := fun r a ha ↦
        ⟨by change r • a.fst.1 = 0; rw [ha.1, smul_zero],
         by change r • a.snd = 0; rw [ha.2, smul_zero]⟩
      lie_mem_left' := fun {x y} hx ↦ by
        refine ⟨by change ⁅x.fst.1, y.fst.1⁆ = 0; rw [hx.1, zero_lie], ?_⟩
        change -⁅y.fst, x.snd⁆ = 0
        rw [hx.2, lie_zero, neg_zero]
      lie_mem_right' := fun {x y} hy ↦ by
        refine ⟨by change ⁅x.fst.1, y.fst.1⁆ = 0; rw [hy.1, lie_zero], ?_⟩
        change -⁅y.fst, x.snd⁆ = 0
        apply Sl2LeftAdj.ext
        change -⁅y.fst.1, x.snd.val⁆ = 0
        rw [hy.1, zero_lie, neg_zero] }
  refine ⟨I₁, I₂, ?_, ?_, ?_⟩
  · intro hbot
    let e01 := SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ)
    have hmem : (⟨(e01, 0), 0⟩ : SemiDirect ℂ Sl2Prod Sl2LeftAdj) ∈ I₁ := rfl
    rw [hbot, RightLeibnizIdeal.mem_bot] at hmem
    have h0 := congrArg (fun x : SemiDirect ℂ Sl2Prod Sl2LeftAdj ↦ x.fst.1.val 0 1) hmem
    simp [e01, SpecialLinear.val_single] at h0
  · intro hbot
    let e01 := SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ)
    have hmem : (⟨(0, e01), 0⟩ : SemiDirect ℂ Sl2Prod Sl2LeftAdj) ∈ I₂ := ⟨rfl, rfl⟩
    rw [hbot, RightLeibnizIdeal.mem_bot] at hmem
    have h0 := congrArg (fun x : SemiDirect ℂ Sl2Prod Sl2LeftAdj ↦ x.fst.2.val 0 1) hmem
    simp [e01, SpecialLinear.val_single] at h0
  · refine ⟨Submodule.disjoint_def.mpr fun x hx₁ hx₂ ↦ ?_,
      codisjoint_iff.mpr (Submodule.eq_top_iff'.mpr fun x ↦ ?_)⟩
    · have h1 : x.fst.2 = 0 := hx₁
      have h2 : x.fst.1 = 0 ∧ x.snd = 0 := hx₂
      exact SemiDirect.ext (Prod.ext h2.1 h1) h2.2
    · refine Submodule.mem_sup.mpr ⟨⟨(x.fst.1, 0), x.snd⟩, rfl, ⟨(0, x.fst.2), 0⟩, ⟨rfl, rfl⟩, ?_⟩
      ext <;> simp

/-- `Sl2LeftAdj` is not isomorphic to `Sl2Prod` as an `Sl2Prod`-module. -/
theorem isEmpty_sl2Prod_self_equiv_leftAdj :
    IsEmpty (Sl2Prod ≃ₗ⁅ℂ, Sl2Prod⁆ Sl2LeftAdj) :=
  ⟨fun e ↦ by
    have hdim := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, TauCeti.finrank_sl, Sl2LeftAdj.finrank_eq, Fintype.card_fin] at hdim
    norm_num at hdim⟩

/-- `Sl2TensorSq` is not isomorphic to `Sl2Prod` as an `Sl2Prod`-module. -/
theorem isEmpty_sl2Prod_self_equiv_tensorSq :
    IsEmpty (Sl2Prod ≃ₗ⁅ℂ, Sl2Prod⁆ Sl2TensorSq) :=
  ⟨fun e ↦ by
    have hdim := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_prod, TauCeti.finrank_sl, Sl2TensorSq.finrank_eq, Fintype.card_fin] at hdim
    norm_num at hdim⟩

/-- `Sl2LeftAdj` and `Sl2TensorSq` are non-isomorphic `Sl2Prod`-modules. -/
theorem isEmpty_sl2LeftAdj_equiv_tensorSq :
    IsEmpty (Sl2LeftAdj ≃ₗ⁅ℂ, Sl2Prod⁆ Sl2TensorSq) :=
  ⟨fun e ↦ by
    have hdim := e.toLinearEquiv.finrank_eq
    rw [Sl2LeftAdj.finrank_eq, Sl2TensorSq.finrank_eq] at hdim
    norm_num at hdim⟩

/-- Counterexample to `\eqref{derirred}`: on the indecomposable semisimple algebra
`SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k)`, `Γ_S` is empty (every `Sl2Prod ≃ₗ⁅ℂ, Sl2Prod⁆
Sl2ProdMod k` is empty), yet projecting onto the first `sl₂(ℂ)` factor defines a global right
Leibniz derivation `D` not of the form `semiDirectDerivOfParts a 0 π`. -/
theorem exists_derivation_not_eq_zero_theta_sl2ProdWitness :
    (∀ k : Bool, IsEmpty (Sl2Prod ≃ₗ⁅ℂ, Sl2Prod⁆ Sl2ProdMod k)) ∧
    ∃ D : RightLeibnizDerivation ℂ (SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k)),
      ¬ ∃ (a : Sl2Prod)
          (π : (∀ k, Sl2ProdMod k) →ₗ⁅ℂ, Sl2Prod⁆ (∀ k, Sl2ProdMod k)),
        D = semiDirectDerivOfParts a 0 π := by
  refine ⟨fun k ↦ by
    cases k
    · exact isEmpty_sl2Prod_self_equiv_leftAdj
    · exact isEmpty_sl2Prod_self_equiv_tensorSq, ?_⟩
  let θ_proj : Sl2Prod →ₗ⁅ℂ, Sl2Prod⁆ (∀ k, Sl2ProdMod k) :=
    { toFun := fun x k ↦ match k with | false => (⟨x.1⟩ : Sl2LeftAdj) | true => 0
      map_add' := fun _ _ ↦ funext fun k ↦ by
        cases k
        · rfl
        · simp
      map_smul' := fun _ _ ↦ funext fun k ↦ by
        cases k
        · rfl
        · simp
      map_lie' := fun {_ _} ↦ funext fun k ↦ by
        cases k
        · rfl
        · simp }
  refine ⟨semiDirectDerivOfParts 0 θ_proj 0, ?_⟩
  rintro ⟨a, π, heq⟩
  let e01 := SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : ℂ)
  have hval := congrArg
    (fun D : RightLeibnizDerivation ℂ (SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k)) ↦
      ((D ⟨(e01, 0), 0⟩).snd false).val.val 0 1) heq
  have hlhs : ((semiDirectDerivOfParts 0 θ_proj 0 ⟨(e01, 0), 0⟩).snd false).val.val 0 1 = 1 := by
    simp [θ_proj, e01, SpecialLinear.val_single]
  have hrhs : ((semiDirectDerivOfParts a (0 : Sl2Prod →ₗ⁅ℂ,Sl2Prod⁆ (∀ k, Sl2ProdMod k)) π
      ⟨(e01, 0), 0⟩).snd false).val.val 0 1 = 0 := by
    simp only [semiDirectDerivOfParts_snd, lie_zero, neg_zero, add_zero,
      FunLike.coe_zero, Pi.zero_apply, map_zero]
    rfl
  rw [hlhs, hrhs] at hval
  exact one_ne_zero hval

/-- Every local derivation on the indecomposable non-Lie semisimple algebra
`SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k)` is a global derivation. -/
theorem forall_derivation_of_isLocalDerivation_sl2ProdWitness
    {Δ : SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k) →ₗ[ℂ]
      SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k)}
    (hΔ : IsLocalDerivation ℂ _ Δ) :
    ∃ D : RightLeibnizDerivation ℂ (SemiDirect ℂ Sl2Prod (∀ k, Sl2ProdMod k)),
      (D : _ →ₗ[ℂ] _) = Δ :=
  let _ := isSemisimple_sl2Prod
  exists_derivation_of_isLocalDerivation_semiDirect_complex
    Sl2ProdMod.isIrreducible Sl2ProdMod.not_isTrivial hΔ

end Errata2And3

end Papers.arxiv_2202_00305
