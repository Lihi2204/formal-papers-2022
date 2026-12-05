module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno S. V. Araújo, Reginaldo Demarque,
   Luiz Viana, "Regularity results for degenerate wave equations in a neighborhood of the
   boundary", arXiv:2209.02108, https://arxiv.org/abs/2209.02108. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02108.WeightedSobolev
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Analysis.Sobolev.W1p.Basic

/-!
# Energy Norm, Dual Space `H^{-1}_\alpha`, and `H^2_\alpha`

This module formalizes:
- The coercive energy bilinear form `a(u, v) = ∫_0^1 x^\alpha u_x v_x dx` on `H^1_\alpha`.
- The equivalent Hilbert space `EnergyH1` carrying the energy inner product `a(u, v)`.
- The dual Hilbert space `WeightedHNeg1` (`H^{-1}_\alpha = (H^1_\alpha)'`) with the exact
  Lax-Milgram inner product `(u, v)_{H^{-1}_\alpha} = ∫_0^1 x^\alpha \tilde{u}_x \tilde{v}_x dx`
  (`arXiv:2209.02108`, lines 387-389).
- Definition 1(III) (`H^2_\alpha`, lines 378-384).
-/

public section

noncomputable section

namespace Papers.arxiv_2209_02108

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProductSpace

/-! ### Energy Bilinear Form and Lax-Milgram Riesz Map -/

/-- The energy bilinear form `a(u, v) = ∫_0^1 x^\alpha u_x v_x dx` on `H^1_\alpha`. -/
def energyBilin (α : ℝ) : WeightedH1 α →L[ℝ] WeightedH1 α →L[ℝ] ℝ :=
  ContinuousLinearMap.bilinearComp (innerSL ℝ) WeightedH1.wDerivL WeightedH1.wDerivL

@[simp]
theorem energyBilin_apply {α : ℝ} (u v : WeightedH1 α) :
    energyBilin α u v = ⟪u.wDeriv, v.wDeriv⟫_ℝ := by
  simp [energyBilin]

theorem energyBilin_symm {α : ℝ} (u v : WeightedH1 α) :
    energyBilin α u v = energyBilin α v u := by
  simp only [energyBilin_apply]
  exact real_inner_comm v.wDeriv u.wDeriv

theorem energyBilin_self {α : ℝ} (u : WeightedH1 α) :
    energyBilin α u u = ‖u.wDeriv‖ ^ 2 := by
  simp only [energyBilin_apply]
  exact real_inner_self_eq_norm_sq u.wDeriv

/-- Coercivity of `a(u, v)` on `H^1_\alpha` for `α ∈ (0, 2)` (constant `(2 - α) / (3 - α)`). -/
theorem energyBilin_isCoercive {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    IsCoercive (energyBilin α) := by
  have h2 : 0 < 2 - α := by linarith
  have h3 : 0 < 3 - α := by linarith
  have hpos : 0 < (2 - α) / (3 - α) := div_pos h2 h3
  refine ⟨(2 - α) / (3 - α), hpos, fun u => ?_⟩
  rw [energyBilin_self, mul_assoc, ← sq]
  have h := u.norm_sq_le_wDeriv_sq hα0 hα2
  have h1 : 1 + (2 - α)⁻¹ = (3 - α) / (2 - α) := by
    field_simp [h2.ne']; ring
  rw [h1] at h
  calc (2 - α) / (3 - α) * ‖u‖ ^ 2
      ≤ (2 - α) / (3 - α) * ((3 - α) / (2 - α) * ‖u.wDeriv‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h hpos.le
    _ = ‖u.wDeriv‖ ^ 2 := by field_simp [h2.ne', h3.ne']

/-- The Lax-Milgram Riesz map `u ↦ \tilde{u}` from `(H^1_\alpha)'` to `H^1_\alpha` satisfying
`⟨ℓ, v⟩ = ∫_0^1 x^\alpha \tilde{u}_x v_x dx` (`arXiv:2209.02108`, lines 387-388). -/
def rieszLaxMilgram {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    StrongDual ℝ (WeightedH1 α) →L[ℝ] WeightedH1 α :=
  let _ : CompleteSpace (WeightedH1 α) := WeightedH1.completeSpace hα0 hα2
  (energyBilin_isCoercive hα0 hα2).solutionOfFunctional

theorem rieszLaxMilgram_spec {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ℓ : StrongDual ℝ (WeightedH1 α)) (v : WeightedH1 α) :
    energyBilin α (rieszLaxMilgram hα0 hα2 ℓ) v = ℓ v := by
  let _ : CompleteSpace (WeightedH1 α) := WeightedH1.completeSpace hα0 hα2
  exact (energyBilin_isCoercive hα0 hα2).apply_solutionOfFunctional_eq ℓ v

theorem eq_rieszLaxMilgram {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    {ℓ : StrongDual ℝ (WeightedH1 α)} {u : WeightedH1 α}
    (hu : ∀ v : WeightedH1 α, energyBilin α u v = ℓ v) :
    u = rieszLaxMilgram hα0 hα2 ℓ := by
  let _ : CompleteSpace (WeightedH1 α) := WeightedH1.completeSpace hα0 hα2
  exact (energyBilin_isCoercive hα0 hα2).eq_solutionOfFunctional hu

theorem existsUnique_rieszLaxMilgram {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (ℓ : StrongDual ℝ (WeightedH1 α)) :
    ∃! u : WeightedH1 α, ∀ v : WeightedH1 α, energyBilin α u v = ℓ v := by
  let _ : CompleteSpace (WeightedH1 α) := WeightedH1.completeSpace hα0 hα2
  exact (energyBilin_isCoercive hα0 hα2).existsUnique_forall_eq ℓ

/-! ### `EnergyH1`: `H^1_\alpha` with the Equivalent Energy Inner Product -/

/-- `EnergyH1 α hα0 hα2` is `H^1_\alpha` endowed with the equivalent energy inner product
`⟪u, v⟫ = ∫_0^1 x^\alpha u_x v_x dx`. -/
structure EnergyH1 (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) where
  /-- The underlying element of `H^1_\alpha`. -/
  toH1 : WeightedH1 α

namespace EnergyH1

variable {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}

@[ext]
theorem ext {u v : EnergyH1 α hα0 hα2} (h : u.toH1 = v.toH1) : u = v := by
  cases u; cases v; congr

theorem toH1_injective : Function.Injective (toH1 (α := α) (hα0 := hα0) (hα2 := hα2)) :=
  fun _ _ h => ext h

instance instZero : Zero (EnergyH1 α hα0 hα2) := ⟨⟨0⟩⟩
instance instAdd : Add (EnergyH1 α hα0 hα2) := ⟨fun u v => ⟨u.toH1 + v.toH1⟩⟩
instance instNeg : Neg (EnergyH1 α hα0 hα2) := ⟨fun u => ⟨-u.toH1⟩⟩
instance instSub : Sub (EnergyH1 α hα0 hα2) := ⟨fun u v => ⟨u.toH1 - v.toH1⟩⟩
instance instSMulNat : SMul ℕ (EnergyH1 α hα0 hα2) := ⟨fun n u => ⟨n • u.toH1⟩⟩
instance instSMulInt : SMul ℤ (EnergyH1 α hα0 hα2) := ⟨fun n u => ⟨n • u.toH1⟩⟩
instance instSMulReal : SMul ℝ (EnergyH1 α hα0 hα2) := ⟨fun c u => ⟨c • u.toH1⟩⟩

@[simp] theorem toH1_zero : (0 : EnergyH1 α hα0 hα2).toH1 = 0 := by rfl
@[simp] theorem toH1_add (u v : EnergyH1 α hα0 hα2) : (u + v).toH1 = u.toH1 + v.toH1 := by rfl
@[simp] theorem toH1_sub (u v : EnergyH1 α hα0 hα2) : (u - v).toH1 = u.toH1 - v.toH1 := by rfl
@[simp] theorem toH1_neg (u : EnergyH1 α hα0 hα2) : (-u).toH1 = -u.toH1 := by rfl
@[simp] theorem toH1_smul (c : ℝ) (u : EnergyH1 α hα0 hα2) :
    (c • u).toH1 = c • u.toH1 := by rfl

instance instAddCommGroup : AddCommGroup (EnergyH1 α hα0 hα2) :=
  toH1_injective.addCommGroup _ toH1_zero toH1_add toH1_neg toH1_sub
    (fun _ _ => rfl) (fun _ _ => rfl)

instance instModuleReal : Module ℝ (EnergyH1 α hα0 hα2) :=
  toH1_injective.module ℝ
    { toFun := toH1, map_zero' := toH1_zero, map_add' := toH1_add } toH1_smul

/-- The energy inner-product core on `EnergyH1`. -/
@[instance_reducible]
def innerCore (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    InnerProductSpace.Core ℝ (EnergyH1 α hα0 hα2) where
  inner u v := ⟪u.toH1.wDeriv, v.toH1.wDeriv⟫_ℝ
  conj_inner_symm u v := by simp [real_inner_comm]
  re_inner_nonneg u := by rw [RCLike.re_to_real]; exact real_inner_self_nonneg
  definite u hu := by
    apply ext
    apply WeightedH1.ext_wDeriv hα0 hα2
    rw [toH1_zero, WeightedH1.wDeriv_zero]
    exact inner_self_eq_zero.mp hu
  add_left u v w := by simp [inner_add_left]
  smul_left u v c := by simp [inner_smul_left]

instance instNormedAddCommGroup :
    NormedAddCommGroup (EnergyH1 α hα0 hα2) :=
  (innerCore α hα0 hα2).toNormedAddCommGroup

instance instInnerProductSpace :
    InnerProductSpace ℝ (EnergyH1 α hα0 hα2) :=
  InnerProductSpace.ofCore (innerCore α hα0 hα2).toCore

theorem inner_eq (u v : EnergyH1 α hα0 hα2) :
    ⟪u, v⟫_ℝ = ⟪u.toH1.wDeriv, v.toH1.wDeriv⟫_ℝ := by rfl

theorem norm_eq (u : EnergyH1 α hα0 hα2) :
    ‖u‖ = ‖u.toH1.wDeriv‖ := by
  have h1 : ‖u‖ ^ 2 = ‖u.toH1.wDeriv‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg u, norm_nonneg u.toH1.wDeriv]

/-- Linear homeomorphism between `EnergyH1` and `WeightedH1`. -/
def toWeightedH1CLE : EnergyH1 α hα0 hα2 ≃L[ℝ] WeightedH1 α := by
  let e : EnergyH1 α hα0 hα2 ≃ₗ[ℝ] WeightedH1 α :=
    { toFun := toH1
      invFun := EnergyH1.mk
      map_add' := toH1_add
      map_smul' := fun c u => toH1_smul c u
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine e.toContinuousLinearEquivOfBounds (Real.sqrt (1 + (2 - α)⁻¹)) 1 ?_ ?_
  · intro u
    change ‖u.toH1‖ ≤ Real.sqrt (1 + (2 - α)⁻¹) * ‖u‖
    have h := u.toH1.norm_sq_le_wDeriv_sq hα0 hα2
    rw [← norm_eq u] at h
    have hsq : ‖u.toH1‖ ^ 2 ≤ (Real.sqrt (1 + (2 - α)⁻¹) * ‖u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact h
    exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  · intro u
    change ‖(⟨u⟩ : EnergyH1 α hα0 hα2)‖ ≤ 1 * ‖u‖
    rw [one_mul, norm_eq]
    exact u.norm_wDeriv_le

@[simp] theorem toWeightedH1CLE_apply (u : EnergyH1 α hα0 hα2) :
    toWeightedH1CLE u = u.toH1 := by rfl

@[simp] theorem toWeightedH1CLE_symm_apply (u : WeightedH1 α) :
    (toWeightedH1CLE (α := α) (hα0 := hα0) (hα2 := hα2)).symm u = ⟨u⟩ := by rfl

instance instCompleteSpace : CompleteSpace (EnergyH1 α hα0 hα2) := by
  let _ : CompleteSpace (WeightedH1 α) := WeightedH1.completeSpace hα0 hα2
  let e : EnergyH1 α hα0 hα2 ≃ᵤ WeightedH1 α :=
    { toEquiv := toWeightedH1CLE.toEquiv
      uniformContinuous_toFun := toWeightedH1CLE.toContinuousLinearMap.uniformContinuous
      uniformContinuous_invFun := toWeightedH1CLE.symm.toContinuousLinearMap.uniformContinuous }
  exact e.completeSpace_iff.mpr inferInstance

end EnergyH1

/-! ### `WeightedHNeg1`: The Dual Hilbert Space `H^{-1}_\alpha` -/

/-- The dual Hilbert space `H^{-1}_\alpha = (H^1_\alpha)'` equipped with the Lax-Milgram inner
product `(u, v)_{H^{-1}_\alpha} = ∫_0^1 x^\alpha \tilde{u}_x \tilde{v}_x dx`
(`arXiv:2209.02108`, lines 387-389). -/
structure WeightedHNeg1 (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) where
  /-- The underlying continuous linear functional in `(H^1_\alpha)'`. -/
  toDual : StrongDual ℝ (WeightedH1 α)

namespace WeightedHNeg1

variable {α : ℝ} {hα0 : 0 < α} {hα2 : α < 2}

@[ext]
theorem ext {u v : WeightedHNeg1 α hα0 hα2} (h : u.toDual = v.toDual) : u = v := by
  cases u; cases v; congr

theorem toDual_injective : Function.Injective (toDual (α := α) (hα0 := hα0) (hα2 := hα2)) :=
  fun _ _ h => ext h

instance instZero : Zero (WeightedHNeg1 α hα0 hα2) := ⟨⟨0⟩⟩
instance instAdd : Add (WeightedHNeg1 α hα0 hα2) := ⟨fun u v => ⟨u.toDual + v.toDual⟩⟩
instance instNeg : Neg (WeightedHNeg1 α hα0 hα2) := ⟨fun u => ⟨-u.toDual⟩⟩
instance instSub : Sub (WeightedHNeg1 α hα0 hα2) := ⟨fun u v => ⟨u.toDual - v.toDual⟩⟩
instance instSMulNat : SMul ℕ (WeightedHNeg1 α hα0 hα2) := ⟨fun n u => ⟨n • u.toDual⟩⟩
instance instSMulInt : SMul ℤ (WeightedHNeg1 α hα0 hα2) := ⟨fun n u => ⟨n • u.toDual⟩⟩
instance instSMulReal : SMul ℝ (WeightedHNeg1 α hα0 hα2) := ⟨fun c u => ⟨c • u.toDual⟩⟩

@[simp] theorem toDual_zero : (0 : WeightedHNeg1 α hα0 hα2).toDual = 0 := by rfl
@[simp] theorem toDual_add (u v : WeightedHNeg1 α hα0 hα2) :
    (u + v).toDual = u.toDual + v.toDual := by rfl
@[simp] theorem toDual_sub (u v : WeightedHNeg1 α hα0 hα2) :
    (u - v).toDual = u.toDual - v.toDual := by rfl
@[simp] theorem toDual_neg (u : WeightedHNeg1 α hα0 hα2) : (-u).toDual = -u.toDual := by rfl
@[simp] theorem toDual_smul (c : ℝ) (u : WeightedHNeg1 α hα0 hα2) :
    (c • u).toDual = c • u.toDual := by rfl

instance instAddCommGroup : AddCommGroup (WeightedHNeg1 α hα0 hα2) :=
  toDual_injective.addCommGroup _ toDual_zero toDual_add toDual_neg toDual_sub
    (fun _ _ => rfl) (fun _ _ => rfl)

instance instModuleReal : Module ℝ (WeightedHNeg1 α hα0 hα2) :=
  toDual_injective.module ℝ
    { toFun := toDual, map_zero' := toDual_zero, map_add' := toDual_add } toDual_smul

/-- The duality pairing `⟨u, v⟩_{H^{-1}_\alpha, H^1_\alpha}`. -/
def pair (u : WeightedHNeg1 α hα0 hα2) (v : WeightedH1 α) : ℝ := u.toDual v

@[simp] theorem pair_apply (u : WeightedHNeg1 α hα0 hα2) (v : WeightedH1 α) :
    u.pair v = u.toDual v := by rfl

/-- The unique Lax-Milgram representative `\tilde{u} ∈ H^1_\alpha` of `u ∈ H^{-1}_\alpha`. -/
def rieszRep (u : WeightedHNeg1 α hα0 hα2) : WeightedH1 α :=
  rieszLaxMilgram hα0 hα2 u.toDual

theorem rieszRep_spec (u : WeightedHNeg1 α hα0 hα2) (v : WeightedH1 α) :
    energyBilin α u.rieszRep v = u.pair v :=
  rieszLaxMilgram_spec hα0 hα2 u.toDual v

@[simp] theorem rieszRep_zero : (0 : WeightedHNeg1 α hα0 hα2).rieszRep = 0 := by
  change rieszLaxMilgram hα0 hα2 0 = 0
  exact map_zero (rieszLaxMilgram hα0 hα2)

@[simp] theorem rieszRep_add (u v : WeightedHNeg1 α hα0 hα2) :
    (u + v).rieszRep = u.rieszRep + v.rieszRep := by
  change rieszLaxMilgram hα0 hα2 (u.toDual + v.toDual) = _
  exact map_add (rieszLaxMilgram hα0 hα2) u.toDual v.toDual

@[simp] theorem rieszRep_smul (c : ℝ) (u : WeightedHNeg1 α hα0 hα2) :
    (c • u).rieszRep = c • u.rieszRep := by
  change rieszLaxMilgram hα0 hα2 (c • u.toDual) = _
  exact map_smul (rieszLaxMilgram hα0 hα2) c u.toDual

/-- The Lax-Milgram inner product `(u, v)_{H^{-1}_\alpha} = ∫_0^1 x^\alpha \tilde{u}_x \tilde{v}_x`
(`arXiv:2209.02108`, line 389). -/
@[instance_reducible]
def innerCore (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2) :
    InnerProductSpace.Core ℝ (WeightedHNeg1 α hα0 hα2) where
  inner u v := ⟪u.rieszRep.wDeriv, v.rieszRep.wDeriv⟫_ℝ
  conj_inner_symm u v := by simp [real_inner_comm]
  re_inner_nonneg u := by rw [RCLike.re_to_real]; exact real_inner_self_nonneg
  definite u hu := by
    have hw : u.rieszRep.wDeriv = 0 := inner_self_eq_zero.mp hu
    have hrep : u.rieszRep = 0 := WeightedH1.ext_wDeriv hα0 hα2 (by simpa using hw)
    apply ext
    ext v
    have h := u.rieszRep_spec v
    rw [hrep, map_zero, zero_apply] at h
    exact h.symm
  add_left u v w := by simp [inner_add_left]
  smul_left u v c := by simp [inner_smul_left]

instance instNormedAddCommGroup :
    NormedAddCommGroup (WeightedHNeg1 α hα0 hα2) :=
  (innerCore α hα0 hα2).toNormedAddCommGroup

instance instInnerProductSpace :
    InnerProductSpace ℝ (WeightedHNeg1 α hα0 hα2) :=
  InnerProductSpace.ofCore (innerCore α hα0 hα2).toCore

theorem inner_eq (u v : WeightedHNeg1 α hα0 hα2) :
    ⟪u, v⟫_ℝ = ⟪u.rieszRep.wDeriv, v.rieszRep.wDeriv⟫_ℝ := by rfl

theorem norm_eq (u : WeightedHNeg1 α hα0 hα2) :
    ‖u‖ = ‖u.rieszRep.wDeriv‖ := by
  have h1 : ‖u‖ ^ 2 = ‖u.rieszRep.wDeriv‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_eq, real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg u, norm_nonneg u.rieszRep.wDeriv]

/-- Linear isometry equivalence `H^{-1}_\alpha ≃ₗᵢ[ℝ] EnergyH1`. -/
def toEnergyH1LI : WeightedHNeg1 α hα0 hα2 ≃ₗᵢ[ℝ] EnergyH1 α hα0 hα2 where
  toFun u := ⟨u.rieszRep⟩
  invFun w := ⟨energyBilin α w.toH1⟩
  map_add' u v := EnergyH1.ext (rieszRep_add u v)
  map_smul' c u := EnergyH1.ext (rieszRep_smul c u)
  left_inv u := by
    apply ext; ext v
    exact u.rieszRep_spec v
  right_inv w := by
    apply EnergyH1.ext
    exact (eq_rieszLaxMilgram hα0 hα2 (fun _ => rfl)).symm
  norm_map' u := by
    change ‖(⟨u.rieszRep⟩ : EnergyH1 α hα0 hα2)‖ = ‖u‖
    rw [EnergyH1.norm_eq, norm_eq]

@[simp] theorem toEnergyH1LI_apply (u : WeightedHNeg1 α hα0 hα2) :
    (toEnergyH1LI u).toH1 = u.rieszRep := by rfl

@[simp] theorem toEnergyH1LI_symm_apply (w : EnergyH1 α hα0 hα2) :
    (toEnergyH1LI (α := α) (hα0 := hα0) (hα2 := hα2)).symm w = ⟨energyBilin α w.toH1⟩ := by rfl

instance instCompleteSpace : CompleteSpace (WeightedHNeg1 α hα0 hα2) := by
  let e : WeightedHNeg1 α hα0 hα2 ≃ᵤ EnergyH1 α hα0 hα2 :=
    { toEquiv := toEnergyH1LI.toEquiv
      uniformContinuous_toFun := toEnergyH1LI.isometry.uniformContinuous
      uniformContinuous_invFun := toEnergyH1LI.symm.isometry.uniformContinuous }
  exact e.completeSpace_iff.mpr inferInstance

/-- Canonical continuous linear embedding `L^2(0, 1) →L[ℝ] H^{-1}_\alpha` via
`f ↦ (v ↦ ⟪f, v.val⟫_{L^2(0,1)})`. -/
def ofL2L : L2Unit →L[ℝ] WeightedHNeg1 α hα0 hα2 := by
  let L : L2Unit →ₗ[ℝ] WeightedHNeg1 α hα0 hα2 :=
    { toFun := fun f => ⟨(innerSL ℝ f).comp WeightedH1.valL⟩
      map_add' := fun f g => by apply ext; ext v; simp
      map_smul' := fun c f => by apply ext; ext v; simp }
  refine L.mkContinuous (Real.sqrt (2 - α)⁻¹) fun f => ?_
  let u : WeightedHNeg1 α hα0 hα2 := ⟨(innerSL ℝ f).comp WeightedH1.valL⟩
  change ‖u‖ ≤ Real.sqrt (2 - α)⁻¹ * ‖f‖
  rw [norm_eq]
  have hspec : ‖u.rieszRep.wDeriv‖ ^ 2 = ⟪f, u.rieszRep.val⟫_ℝ := by
    rw [← energyBilin_self, u.rieszRep_spec]; simp [u]
  have hcs : ⟪f, u.rieszRep.val⟫_ℝ ≤ ‖f‖ * ‖u.rieszRep.val‖ :=
    real_inner_le_norm f u.rieszRep.val
  have hhp : ‖u.rieszRep.val‖ ≤ Real.sqrt (2 - α)⁻¹ * ‖u.rieszRep.wDeriv‖ := by
    have h1 : ‖u.rieszRep.val‖ ^ 2 ≤ (Real.sqrt (2 - α)⁻¹ * ‖u.rieszRep.wDeriv‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; exact u.rieszRep.hardy_poincare hα0 hα2
    exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  have hle : ‖u.rieszRep.wDeriv‖ ^ 2 ≤
      (Real.sqrt (2 - α)⁻¹ * ‖f‖) * ‖u.rieszRep.wDeriv‖ := by
    calc ‖u.rieszRep.wDeriv‖ ^ 2 = ⟪f, u.rieszRep.val⟫_ℝ := hspec
      _ ≤ ‖f‖ * ‖u.rieszRep.val‖ := hcs
      _ ≤ ‖f‖ * (Real.sqrt (2 - α)⁻¹ * ‖u.rieszRep.wDeriv‖) :=
        mul_le_mul_of_nonneg_left hhp (norm_nonneg f)
      _ = (Real.sqrt (2 - α)⁻¹ * ‖f‖) * ‖u.rieszRep.wDeriv‖ := by ring
  by_cases h0 : ‖u.rieszRep.wDeriv‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖u.rieszRep.wDeriv‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

theorem pair_ofL2L (f : L2Unit) (v : WeightedH1 α) :
    (ofL2L (α := α) (hα0 := hα0) (hα2 := hα2) f).pair v = ⟪f, v.val⟫_ℝ := by
  simp [ofL2L]

theorem pair_le_norm_mul_wDeriv (u : WeightedHNeg1 α hα0 hα2) (v : WeightedH1 α) :
    |u.pair v| ≤ ‖u‖ * ‖v.wDeriv‖ := by
  rw [← u.rieszRep_spec v, energyBilin_apply, norm_eq]
  exact abs_real_inner_le_norm u.rieszRep.wDeriv v.wDeriv

/-- Linear homeomorphism between `WeightedHNeg1` (Lax-Milgram norm) and
`StrongDual ℝ (WeightedH1 α)` (operator norm). -/
def toStrongDualCLE :
    WeightedHNeg1 α hα0 hα2 ≃L[ℝ] StrongDual ℝ (WeightedH1 α) := by
  let e : WeightedHNeg1 α hα0 hα2 ≃ₗ[ℝ] StrongDual ℝ (WeightedH1 α) :=
    { toFun := toDual
      invFun := WeightedHNeg1.mk
      map_add' := toDual_add
      map_smul' := fun c u => toDual_smul c u
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine e.toContinuousLinearEquivOfBounds 1 (Real.sqrt (1 + (2 - α)⁻¹)) ?_ ?_
  · intro u
    change ‖u.toDual‖ ≤ 1 * ‖u‖
    rw [one_mul]
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v => ?_
    calc ‖u.toDual v‖ = |u.pair v| := rfl
      _ ≤ ‖u‖ * ‖v.wDeriv‖ := u.pair_le_norm_mul_wDeriv v
      _ ≤ ‖u‖ * ‖v‖ := mul_le_mul_of_nonneg_left v.norm_wDeriv_le (norm_nonneg u)
  · intro ℓ
    let u : WeightedHNeg1 α hα0 hα2 := ⟨ℓ⟩
    change ‖u‖ ≤ Real.sqrt (1 + (2 - α)⁻¹) * ‖ℓ‖
    rw [norm_eq]
    have hspec : ‖u.rieszRep.wDeriv‖ ^ 2 = ℓ u.rieszRep := by
      rw [← energyBilin_self, u.rieszRep_spec]; rfl
    have hbd : ℓ u.rieszRep ≤ ‖ℓ‖ * ‖u.rieszRep‖ :=
      le_trans (le_abs_self _) (ℓ.le_opNorm u.rieszRep)
    have hnorm : ‖u.rieszRep‖ ≤ Real.sqrt (1 + (2 - α)⁻¹) * ‖u.rieszRep.wDeriv‖ := by
      have h1 : ‖u.rieszRep‖ ^ 2 ≤
          (Real.sqrt (1 + (2 - α)⁻¹) * ‖u.rieszRep.wDeriv‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        exact u.rieszRep.norm_sq_le_wDeriv_sq hα0 hα2
      exact le_of_sq_le_sq h1 (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    have hle : ‖u.rieszRep.wDeriv‖ ^ 2 ≤
        (Real.sqrt (1 + (2 - α)⁻¹) * ‖ℓ‖) * ‖u.rieszRep.wDeriv‖ := by
      calc ‖u.rieszRep.wDeriv‖ ^ 2 = ℓ u.rieszRep := hspec
        _ ≤ ‖ℓ‖ * ‖u.rieszRep‖ := hbd
        _ ≤ ‖ℓ‖ * (Real.sqrt (1 + (2 - α)⁻¹) * ‖u.rieszRep.wDeriv‖) :=
          mul_le_mul_of_nonneg_left hnorm (norm_nonneg ℓ)
        _ = (Real.sqrt (1 + (2 - α)⁻¹) * ‖ℓ‖) * ‖u.rieszRep.wDeriv‖ := by ring
    by_cases h0 : ‖u.rieszRep.wDeriv‖ = 0
    · rw [h0]; positivity
    · have hpos : 0 < ‖u.rieszRep.wDeriv‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith

@[simp] theorem toStrongDualCLE_apply (u : WeightedHNeg1 α hα0 hα2) :
    toStrongDualCLE u = u.toDual := by rfl

end WeightedHNeg1

/-! ### Definition 1(III): `H^2_\alpha` -/

/-- Definition 1(III) (`arXiv:2209.02108`, lines 378-384): `u ∈ H^2_\alpha` iff `u ∈ H^1_\alpha`
and `x^{\alpha/2} u_x ∈ H^1(0, 1)`. -/
def IsWeightedH2 (α : ℝ) (u : WeightedH1 α) : Prop :=
  ∃ w : TauCeti.W1p volume unitOpens 2, TauCeti.W1p.value w = u.wDeriv

@[simp]
theorem isWeightedH2_iff {α : ℝ} {u : WeightedH1 α} :
    IsWeightedH2 α u ↔ ∃ w : TauCeti.W1p volume unitOpens 2, TauCeti.W1p.value w = u.wDeriv :=
  Iff.rfl

/-- The `H^2_\alpha` norm `(‖u‖_{H^1_\alpha}^2 + ‖(x^{\alpha/2} u_x)_x‖_{L^2(0,1)}^2)^{1/2}`
from Definition 1(III) (`arXiv:2209.02108`, line 383), canonically coupled to the unique
`H^1(0, 1)` lift of `x^{\alpha/2} u_x`. -/
def weightedH2Norm {α : ℝ} (u : WeightedH1 α) (hu : IsWeightedH2 α u) : ℝ :=
  Real.sqrt (‖u‖ ^ 2 + ‖TauCeti.W1p.gradient (isWeightedH2_iff.mp hu).choose‖ ^ 2)

theorem weightedH2Norm_eq {α : ℝ} {u : WeightedH1 α} (hu : IsWeightedH2 α u)
    {w : TauCeti.W1p volume unitOpens 2} (hw : TauCeti.W1p.value w = u.wDeriv) :
    weightedH2Norm u hu = Real.sqrt (‖u‖ ^ 2 + ‖TauCeti.W1p.gradient w‖ ^ 2) := by
  have heq : (isWeightedH2_iff.mp hu).choose = w :=
    TauCeti.W1p.ext_value ((isWeightedH2_iff.mp hu).choose_spec.trans hw.symm)
  simp [weightedH2Norm, heq]

end Papers.arxiv_2209_02108
