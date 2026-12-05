module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Plymen, "$2$-Spinors via Linear
   Algebra", arXiv:2204.12842 (v1), https://arxiv.org/abs/2204.12842. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import Papers.arxiv_2204_12842.ConjugateSpace
public import Papers.arxiv_2204_12842.DiracBundle
public import Papers.arxiv_2204_12842.MassShell
public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.Geometry.Manifold.FiberBundle.Principal
public import TauCeti.Geometry.Manifold.Instances.SpecialLinearGroup
public import TauCeti.Geometry.Manifold.Instances.Unitary
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Manifold.VectorBundle.Associated.Basic
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary
public import TauCeti.RepresentationTheory.SU2.Basic
public import TauCeti.Topology.Algebra.Quaternion.Unitary
public import TauCeti.Topology.FiberBundle.Principal.Basic
public import TauCeti.Topology.VectorBundle.Associated.Basic

import TauCeti.Analysis.Matrix.Normed
import TauCeti.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic

/-!
# Principal $\mathrm{SU}_2$-Bundle over $X_m$ and Smooth Associated Fibers

Formalization of the principal $\mathrm{SU}_2$-bundle $P_m \to X_m$, the quotient
$\mathrm{SL}_2(\mathbb{C}) / \mathrm{SU}_2 \simeq_t X_m$, and smooth associated vector bundle
structures (`Section 3.2`, lines 860--875) of Roger Plymen, "$2$-Spinors via Linear Algebra"
(`arXiv:2204.12842v1`).

## Main declarations

- `Papers.arxiv_2204_12842.MassShellPrincipal`,
  `Papers.arxiv_2204_12842.MassShellPrincipal.instPrincipalBundle`,
  `Papers.arxiv_2204_12842.MassShellPrincipal.manifoldTotalSpaceDiffeomorphSL2`: the principal
  $\mathrm{SU}_2$-bundle over $X_m$ with total space diffeomorphic to $\mathrm{SL}_2(\mathbb{C})$.
- `Papers.arxiv_2204_12842.sl2QuotientHomeomorphMassShell`: homeomorphism
  $\mathrm{SL}_2(\mathbb{C}) / \mathrm{SU}_2 \simeq_t X_m$.
- `Papers.arxiv_2204_12842.SU2RepFiber`,
  `Papers.arxiv_2204_12842.associatedBundle_contMDiffVectorBundle`: smooth fiber and associated
  vector bundle structures for $\mathrm{SU}_2$-representations on $S$, $\overline{S}$, and
  $\mathfrak{S}_+$.

## Source correspondence

- `main.tex` lines 860--875.
-/

public section

open scoped Manifold ContDiff Matrix MatrixGroups Quaternion
open Bundle MulOpposite TauCeti Topology

namespace Papers.arxiv_2204_12842

open ConjugateSpace

/-! ### 1. Principal $\mathrm{SU}_2$-bundle & $\mathrm{SL}_2(\mathbb{C})/\mathrm{SU}_2$ -/

section PrincipalSU2
/-- Non-instance smooth charted space on $\mathrm{SU}_2$ pulled back from `unitary ℍ[ℝ]`. -/
@[expose, instance_reducible] noncomputable def su2ChartedSpace :=
  @Homeomorph.pullbackChartedSpace _ _ _ _ (Unitary.instChartedSpace (R := ℍ[ℝ])) _ _
    Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm.toHomeomorph

lemma su2IsManifold :
    let _ := su2ChartedSpace; IsManifold (Unitary.model ℍ[ℝ]) ∞ TauCeti.SU2 :=
  Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm.toHomeomorph.pullback_isManifold
    (Unitary.model ℍ[ℝ]) ∞

lemma su2LieGroup :
    let _ := su2ChartedSpace; LieGroup (Unitary.model ℍ[ℝ]) ∞ TauCeti.SU2 :=
  Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm.lieGroup_pullbackChartedSpace

section SU2Smoothness
private noncomputable def su2Diffeo : let _ := su2ChartedSpace
    TauCeti.SU2 ≃ₘ^∞⟮Unitary.model ℍ[ℝ], Unitary.model ℍ[ℝ]⟯ unitary ℍ[ℝ] :=
  let _ := su2ChartedSpace
  Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm.toHomeomorph.pullbackDiffeomorph
    (Unitary.model ℍ[ℝ]) ∞
private lemma su2Diffeo_coe (T : TauCeti.SU2) : (su2Diffeo T : unitary ℍ[ℝ]) =
    Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm T :=
  congrFun (Homeomorph.coe_pullbackDiffeomorph (Unitary.model ℍ[ℝ]) ∞ _) T

theorem contMDiff_su2_toSL : let _ := su2ChartedSpace
    ContMDiff (Unitary.model ℍ[ℝ]) 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) ∞
      (Matrix.specialUnitaryGroup.toSL : TauCeti.SU2 → Matrix.SpecialLinearGroup (Fin 2) ℂ) := by
  let _ := su2ChartedSpace; have _ := su2IsManifold
  refine contMDiff_sl_of_quat (Units.contMDiff_val.comp
    (Unitary.contMDiff_toUnits.comp su2Diffeo.contMDiff)) fun T ↦ ?_
  rw [Matrix.specialUnitaryGroup.coe_toSL]
  change (T : Matrix (Fin 2) (Fin 2) ℂ) =
    Quaternion.toComplexMatrix ((su2Diffeo T : unitary ℍ[ℝ]) : ℍ[ℝ])
  rw [su2Diffeo_coe, Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup_symm_apply]
  exact (Quaternion.coe_unitaryEquivSpecialUnitaryGroup_symm_apply T).symm

private theorem contMDiff_su2_of_comp_sl {EM HM M : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M]
    [ChartedSpace HM M] {f : M → TauCeti.SU2}
    (hf_sl : ContMDiff IM 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) ∞
      (fun x ↦ Matrix.specialUnitaryGroup.toSL (f x))) :
    let _ := su2ChartedSpace; ContMDiff IM (Unitary.model ℍ[ℝ]) ∞ f := by
  let _ := su2ChartedSpace; have _ := su2IsManifold
  have hq : ContMDiff IM 𝓘(ℝ, ℍ[ℝ]) ∞ (fun x ↦ ((su2Diffeo (f x) : unitary ℍ[ℝ]) : ℍ[ℝ])) :=
    (contMDiff_quat_of_sl hf_sl).congr fun x ↦ by
      rw [su2Diffeo_coe, Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup_symm_apply,
        Matrix.specialUnitaryGroup.coe_toSL,
        ← Quaternion.coe_unitaryEquivSpecialUnitaryGroup_symm_apply (f x),
        complexMatrixToQuaternionLM_toComplexMatrix]
  have hf_cont : Continuous f := continuous_induced_rng.mpr <| (continuous_sl_coe.comp
    hf_sl.continuous).congr fun x ↦ Matrix.specialUnitaryGroup.coe_toSL (f x)
  have hunit : ContMDiff IM (Unitary.model ℍ[ℝ]) ∞ (fun x ↦ su2Diffeo (f x)) :=
    (ContMDiff.iff_comp_isImmersion Unitary.isImmersion_toUnits).mpr
      ⟨su2Diffeo.continuous.comp hf_cont, ContMDiff.of_comp_isOpenEmbedding
        Units.isOpenEmbedding_val hq⟩
  exact (su2Diffeo.symm.contMDiff.comp hunit).congr fun x ↦ (su2Diffeo.symm_apply_apply _).symm
end SU2Smoothness

theorem contMDiff_sl2OrbitMap {S : Type*} [AddCommGroup S] [Module ℂ S]
    [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
    [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
    {m : ℝ} [Fact (0 < m)] (e : Module.Basis (Fin 2) ℂ S) {n : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) (𝓡 3) n
      (fun M : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦
        (⟨sl2MomentumRep e M • massShellBasepoint m e,
          mem_massShellSet_orbit_iff.mpr ⟨M, rfl⟩⟩ : MassShell S m e)) :=
  let p₀ : MassShell S m e := ⟨massShellBasepoint m e, massShellBasepoint_mem_massShellSet m e⟩
  (contMDiff_id.smul (contMDiff_const (c := p₀))).congr fun M ↦
    MassShell.ext (MassShell.coe_smul M p₀)

/-- Dedicated principal $\mathrm{SU}_2$-bundle over $X_m$ whose fiber over $p \in X_m$ is
$\{A \in \mathrm{SL}_2(\mathbb{C}) : A \cdot p_0 = p\}$. -/
@[ext] structure MassShellPrincipal (S : Type*) [AddCommGroup S] [Module ℂ S]
    [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
    [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
    (m : ℝ) (e : Module.Basis (Fin 2) ℂ S) (p : MassShell S m e) where
  /-- The Lorentz matrix $A \in \mathrm{SL}_2(\mathbb{C})$. -/
  val : Matrix.SpecialLinearGroup (Fin 2) ℂ
  /-- Orbit relation $A \cdot p_0 = p$. -/
  smul_basepoint : sl2MomentumRep e val • massShellBasepoint m e = p.val

namespace MassShellPrincipal
section AlgebraicAndTop
variable {S : Type*} [AddCommGroup S] [Module ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
  {m : ℝ} {e : Module.Basis (Fin 2) ℂ S}

theorem val_injective {p : MassShell S m e} :
    Function.Injective (val : MassShellPrincipal S m e p → Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
  fun _ _ h ↦ MassShellPrincipal.ext h
instance instNonempty {p : MassShell S m e} : Nonempty (MassShellPrincipal S m e p) :=
  let h := mem_massShellSet_orbit_iff.mp p.mem; ⟨⟨h.choose, h.choose_spec⟩⟩
instance instMulActionOpposite [Fact (0 < m)] {p : MassShell S m e} :
    MulAction TauCeti.SU2ᵐᵒᵖ (MassShellPrincipal S m e p) where
  smul T a := ⟨a.val * Matrix.specialUnitaryGroup.toSL (unop T), by
    rw [map_mul, mul_smul,
      (sl2_stabilizer_massShellBasepoint (Fact.out : 0 < m).ne' e _).mpr ⟨unop T, rfl⟩,
      a.smul_basepoint]⟩
  one_smul _ := val_injective (by
    change _ * Matrix.specialUnitaryGroup.toSL (unop 1) = _
    rw [unop_one, map_one, mul_one])
  mul_smul _ _ _ := val_injective (by
    change _ * Matrix.specialUnitaryGroup.toSL (unop (_ * _)) = _
    rw [unop_mul, map_mul, ← mul_assoc]; rfl)
@[simp] theorem val_op_smul [Fact (0 < m)] {p : MassShell S m e} (T : TauCeti.SU2)
    (a : MassShellPrincipal S m e p) :
    (op T • a).val = a.val * Matrix.specialUnitaryGroup.toSL T := by rfl
noncomputable instance instTopologicalSpaceFiber {p : MassShell S m e} :
    TopologicalSpace (MassShellPrincipal S m e p) := TopologicalSpace.induced val inferInstance
theorem isEmbedding_val {p : MassShell S m e} :
    IsEmbedding (val : MassShellPrincipal S m e p → Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
  ⟨⟨rfl⟩, val_injective⟩
lemma totalVal_injective :
    Function.Injective (fun x : TotalSpace TauCeti.SU2 (MassShellPrincipal S m e) ↦ x.2.val) := by
  rintro ⟨p, a⟩ ⟨q, b⟩ h; dsimp only at h
  have hpq : p = q := MassShell.ext (a.smul_basepoint.symm.trans (h ▸ b.smul_basepoint))
  subst hpq; exact congrArg (TotalSpace.mk p) (val_injective h)
noncomputable instance instTopologicalSpaceTotalSpace :
    TopologicalSpace (TotalSpace TauCeti.SU2 (MassShellPrincipal S m e)) :=
  TopologicalSpace.induced (fun x : TotalSpace TauCeti.SU2 (MassShellPrincipal S m e) ↦ x.2.val)
    inferInstance

/-- Homeomorphism between `TotalSpace TauCeti.SU2 (MassShellPrincipal S m e)` and
$\mathrm{SL}_2(\mathbb{C})$. -/
noncomputable def totalSpaceHomeomorphSL2 (m : ℝ) (e : Module.Basis (Fin 2) ℂ S) :
    TotalSpace TauCeti.SU2 (MassShellPrincipal S m e) ≃ₜ Matrix.SpecialLinearGroup (Fin 2) ℂ where
  toFun x := x.2.val
  invFun A := ⟨⟨sl2MomentumRep e A • massShellBasepoint m e,
    mem_massShellSet_orbit_iff.mpr ⟨A, rfl⟩⟩, ⟨A, rfl⟩⟩
  left_inv _ := totalVal_injective rfl; right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id
@[simp] theorem totalSpaceHomeomorphSL2_apply
    (x : TotalSpace TauCeti.SU2 (MassShellPrincipal S m e)) :
    totalSpaceHomeomorphSL2 m e x = x.2.val := by rfl
@[simp] theorem totalSpaceHomeomorphSL2_symm_apply (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (totalSpaceHomeomorphSL2 m e).symm A =
      ⟨⟨sl2MomentumRep e A • massShellBasepoint m e, mem_massShellSet_orbit_iff.mpr ⟨A, rfl⟩⟩,
        ⟨A, rfl⟩⟩ := by rfl

/-- Explicit $\mathrm{SU}_2$-factor $L(p)^{-1} a \in \mathrm{SU}_2$ comparing $a$ with $L(p)$. -/
noncomputable def su2Factor (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S)
    {p : MassShell S m e} (a : MassShellPrincipal S m e p) : TauCeti.SU2 :=
  let M := (MassShell.boostSection hm e p)⁻¹ * a.val
  ⟨M.1, Matrix.specialUnitaryGroup.mem_range_toSL_iff.mp <| by
    obtain ⟨T, hT⟩ := (sl2_orbit_eq_iff hm.ne' e (MassShell.boostSection hm e p) a.val).mp
      ((MassShell.boostSection_smul_basepoint hm e p).trans a.smul_basepoint.symm)
    exact ⟨T, by dsimp [M]; rw [hT, inv_mul_cancel_left]⟩, M.2⟩
@[simp] theorem toSL_su2Factor (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S)
    {p : MassShell S m e} (a : MassShellPrincipal S m e p) :
    Matrix.specialUnitaryGroup.toSL (su2Factor hm e a) =
      (MassShell.boostSection hm e p)⁻¹ * a.val := by
  ext i j; rw [Matrix.specialUnitaryGroup.coe_toSL]; rfl
theorem boostSection_mul_toSL_su2Factor (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S)
    {p : MassShell S m e} (a : MassShellPrincipal S m e p) :
    MassShell.boostSection hm e p * Matrix.specialUnitaryGroup.toSL (su2Factor hm e a) = a.val := by
  rw [toSL_su2Factor, mul_inv_cancel_left]
@[simp] theorem su2Factor_op_smul [Fact (0 < m)] (e : Module.Basis (Fin 2) ℂ S)
    {p : MassShell S m e} (T : TauCeti.SU2) (a : MassShellPrincipal S m e p) :
    su2Factor (Fact.out : 0 < m) e (op T • a) = su2Factor Fact.out e a * T := by
  apply Matrix.specialUnitaryGroup.toSL_injective
  rw [map_mul, toSL_su2Factor, toSL_su2Factor, val_op_smul, mul_assoc]

/-- Left multiplication of $\mathrm{SL}_2(\mathbb{C})$ on `MassShellPrincipal S m e`. -/
def leftMul (B : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : MassShell S m e)
    (a : MassShellPrincipal S m e p) : MassShellPrincipal S m e (B • p) :=
  ⟨B * a.val, by rw [MassShell.coe_smul, map_mul, mul_smul, a.smul_basepoint]⟩
@[simp] theorem val_leftMul (B : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : MassShell S m e)
    (a : MassShellPrincipal S m e p) : (leftMul B p a).val = B * a.val := by rfl
theorem leftMul_op_smul [Fact (0 < m)] (B : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : MassShell S m e) (T : TauCeti.SU2) (a : MassShellPrincipal S m e p) :
    leftMul B p (op T • a) = op T • leftMul B p a := val_injective (by simp [mul_assoc])
/-- Canonical fiber lift of `MassShell.boostSection` into `MassShellPrincipal S m e p`. -/
noncomputable def liftBoost (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S) (p : MassShell S m e) :
    MassShellPrincipal S m e p :=
  ⟨MassShell.boostSection hm e p, MassShell.boostSection_smul_basepoint hm e p⟩
@[simp] theorem val_liftBoost (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S) (p : MassShell S m e) :
    (liftBoost hm e p).val = MassShell.boostSection hm e p := by rfl
@[simp] theorem su2Factor_liftBoost (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S)
    (p : MassShell S m e) : su2Factor hm e (liftBoost hm e p) = 1 :=
  Matrix.specialUnitaryGroup.toSL_injective <| by simp
end AlgebraicAndTop

section PrincipalBundleStructure
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
  {m : ℝ} {e : Module.Basis (Fin 2) ℂ S}

/-- Global equivariant trivialization of `MassShellPrincipal S m e` over $X_m$. -/
noncomputable def globalTriv (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S) :
    Trivialization TauCeti.SU2 (π TauCeti.SU2 (MassShellPrincipal S m e)) where
  toFun x := (x.proj, su2Factor hm e x.2)
  invFun y := ⟨y.1, ⟨MassShell.boostSection hm e y.1 * Matrix.specialUnitaryGroup.toSL y.2, by
    rw [map_mul, mul_smul, (sl2_stabilizer_massShellBasepoint hm.ne' e _).mpr ⟨y.2, rfl⟩,
      MassShell.boostSection_smul_basepoint]⟩⟩
  source := Set.univ; target := Set.univ
  map_source' _ _ := Set.mem_univ _; map_target' _ _ := Set.mem_univ _
  left_inv' _ _ := TotalSpace.ext rfl (heq_of_eq (val_injective (by simp)))
  right_inv' _ _ := Prod.ext rfl <| Matrix.specialUnitaryGroup.toSL_injective <| by simp
  open_source := isOpen_univ; open_target := isOpen_univ
  continuousOn_toFun := by
    rw [continuousOn_univ]; have hxval := (totalSpaceHomeomorphSL2 m e).continuous
    have hproj : Continuous (fun x : TotalSpace TauCeti.SU2 (MassShellPrincipal S m e) ↦
        x.proj) := by
      rw [show (fun x : TotalSpace TauCeti.SU2 (MassShellPrincipal S m e) ↦ x.proj) =
          fun x ↦ x.2.val • (⟨massShellBasepoint m e,
            massShellBasepoint_mem_massShellSet m e⟩ : MassShell S m e) from
        funext fun x ↦ MassShell.ext x.2.smul_basepoint.symm]
      exact hxval.smul continuous_const
    have _ : Fact (0 < m) := ⟨hm⟩
    exact hproj.prodMk (continuous_induced_rng.mpr <| (continuous_sl_coe.comp ((continuous_inv.comp
      ((MassShell.contMDiff_boostSection e (n := 0)).continuous.comp hproj)).mul hxval)).congr
      fun x ↦ (Matrix.specialUnitaryGroup.coe_toSL (su2Factor hm e x.2)).symm.trans <|
        congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ (A : Matrix (Fin 2) (Fin 2) ℂ))
          (toSL_su2Factor hm e x.2))
  continuousOn_invFun := by
    rw [continuousOn_univ]; have _ : Fact (0 < m) := ⟨hm⟩
    have htoSL : Continuous (Matrix.specialUnitaryGroup.toSL :
        TauCeti.SU2 → Matrix.SpecialLinearGroup (Fin 2) ℂ) := by
      let _ := su2ChartedSpace; exact contMDiff_su2_toSL.continuous
    exact ((totalSpaceHomeomorphSL2 m e).symm.continuous.comp
      ((((MassShell.contMDiff_boostSection e (n := 0)).continuous.comp continuous_fst).mul
        (htoSL.comp continuous_snd)))).congr fun _ ↦ totalVal_injective rfl
  baseSet := Set.univ; open_baseSet := isOpen_univ
  source_eq := rfl; target_eq := Set.univ_prod_univ.symm; proj_toFun _ _ := rfl

@[simp] theorem globalTriv_baseSet (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S) :
    (globalTriv hm e).baseSet = Set.univ := by rfl
@[simp] theorem globalTriv_source (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S) :
    (globalTriv hm e).source = Set.univ := by rfl
@[simp] theorem globalTriv_target (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S) :
    (globalTriv hm e).target = Set.univ := by rfl
@[simp] theorem globalTriv_apply (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S)
    (x : TotalSpace TauCeti.SU2 (MassShellPrincipal S m e)) :
    globalTriv hm e x = (x.proj, su2Factor hm e x.2) := by rfl

noncomputable instance instFiberBundle [Fact (0 < m)] :
    FiberBundle TauCeti.SU2 (MassShellPrincipal S m e) where
  totalSpaceMk_isInducing' p := (totalSpaceHomeomorphSL2 m e).isInducing.of_comp_iff.mp <| by
    rw [show totalSpaceHomeomorphSL2 m e ∘ TotalSpace.mk p =
      (val : MassShellPrincipal S m e p → Matrix.SpecialLinearGroup (Fin 2) ℂ) from rfl]
    exact (isEmbedding_val (S := S) (m := m) (e := e) (p := p)).isInducing
  trivializationAtlas' := {globalTriv Fact.out e}; trivializationAt' _ := globalTriv Fact.out e
  mem_baseSet_trivializationAt' _ := by rw [globalTriv_baseSet]; exact Set.mem_univ _
  trivialization_mem_atlas' _ := Set.mem_singleton _

@[simp] theorem trivializationAt_eq [Fact (0 < m)] (p : MassShell S m e) :
    trivializationAt TauCeti.SU2 (MassShellPrincipal S m e) p = globalTriv Fact.out e := by rfl
theorem mem_trivializationAtlas_iff [Fact (0 < m)]
    {tr : Trivialization TauCeti.SU2 (π TauCeti.SU2 (MassShellPrincipal S m e))} :
    tr ∈ trivializationAtlas TauCeti.SU2 (MassShellPrincipal S m e) ↔
      tr = globalTriv Fact.out e := by
  rfl

noncomputable instance instPrincipalBundle [Fact (0 < m)] :
    PrincipalBundle TauCeti.SU2 (MassShellPrincipal S m e) where
  isEquivariant_trivialization' tr htr := by
    have h := htr.out; rw [mem_trivializationAtlas_iff] at h; subst h; exact ⟨fun _ _ _ _ ↦ by simp⟩

theorem contMDiffFiberBundle [Fact (0 < m)] (e : Module.Basis (Fin 2) ℂ S) {n : ℕ∞ω} :
    let _ := su2ChartedSpace
    ContMDiffFiberBundle n TauCeti.SU2 (MassShellPrincipal S m e) (𝓡 3) (Unitary.model ℍ[ℝ]) := by
  let _ := su2ChartedSpace; refine ⟨fun tr₁ tr₂ htr₁ htr₂ ↦ ?_⟩
  have h₁ := htr₁.out; have h₂ := htr₂.out; rw [mem_trivializationAtlas_iff] at h₁ h₂
  subst h₁; subst h₂
  refine contMDiffOn_snd.congr fun ⟨p, g⟩ hpg ↦ ?_
  change (globalTriv Fact.out e).coordChange (globalTriv Fact.out e) p g = g
  exact (globalTriv Fact.out e).coordChange_same_apply hpg.1.1 g

@[simp] theorem division_liftBoost_eq_su2Factor [Fact (0 < m)] (e : Module.Basis (Fin 2) ℂ S)
    {p : MassShell S m e} (a : MassShellPrincipal S m e p) :
    PrincipalBundle.division TauCeti.SU2 (liftBoost Fact.out e p) a = su2Factor Fact.out e a :=
  PrincipalBundle.division_eq_iff.mpr (val_injective (by simp))

/-- Smooth $C^\infty$ diffeomorphism between
`ManifoldTotalSpace TauCeti.SU2 (MassShellPrincipal S m e)` and $\mathrm{SL}_2(\mathbb{C})$. -/
noncomputable def manifoldTotalSpaceDiffeomorphSL2 [Fact (0 < m)] (e : Module.Basis (Fin 2) ℂ S) :
    let _ := su2ChartedSpace
    ManifoldTotalSpace TauCeti.SU2 (MassShellPrincipal S m e) ≃ₘ^∞⟮
      (𝓡 3).prod (Unitary.model ℍ[ℝ]), 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ)⟯
      Matrix.SpecialLinearGroup (Fin 2) ℂ := by
  let _ := su2ChartedSpace; have _ := su2IsManifold; have _ := su2LieGroup
  have _ := contMDiffFiberBundle (m := m) e (n := ∞); let _ := sl2LieGroupReal (n := ∞)
  let Φ := (ManifoldTotalSpace.homeomorph TauCeti.SU2 (MassShellPrincipal S m e)).symm.trans
    (totalSpaceHomeomorphSL2 m e)
  refine { __ := Φ, contMDiff_toFun := fun x₀ ↦ ?_, contMDiff_invFun := fun A₀ ↦ ?_ }
  · let y₀ := (ManifoldTotalSpace.homeomorph TauCeti.SU2 (MassShellPrincipal S m e)).symm x₀
    have hproj := ManifoldTotalSpace.contMDiff_proj ∞ TauCeti.SU2 (MassShellPrincipal S m e)
      (𝓡 3) (Unitary.model ℍ[ℝ])
    have hsnd := ManifoldTotalSpace.contMDiffAt_trivializationAt_snd ∞ (𝓡 3) (Unitary.model ℍ[ℝ]) x₀
    have heq : ⇑Φ.toEquiv = fun x ↦ MassShell.boostSection (Fact.out : 0 < m) e
        ((ManifoldTotalSpace.homeomorph TauCeti.SU2 (MassShellPrincipal S m e)).symm x).proj *
        Matrix.specialUnitaryGroup.toSL (trivializationAt TauCeti.SU2 (MassShellPrincipal S m e)
          y₀.proj ((ManifoldTotalSpace.homeomorph TauCeti.SU2
            (MassShellPrincipal S m e)).symm x)).2 :=
      funext fun _ ↦ by simp [Φ, trivializationAt_eq]
    rw [heq]; exact ((MassShell.contMDiff_boostSection e).comp hproj x₀).mul
      (contMDiff_su2_toSL.contMDiffAt.comp x₀ hsnd)
  · have hp := contMDiff_sl2OrbitMap (m := m) e (n := ∞)
    have hsu2 : ContMDiff 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) (Unitary.model ℍ[ℝ]) ∞
        (fun A ↦ su2Factor (Fact.out : 0 < m) e (⟨A, rfl⟩ : MassShellPrincipal S m e
          ⟨sl2MomentumRep e A • massShellBasepoint m e,
            mem_massShellSet_orbit_iff.mpr ⟨A, rfl⟩⟩)) :=
      contMDiff_su2_of_comp_sl <|
        ((((MassShell.contMDiff_boostSection e).comp hp).inv).mul contMDiff_id).congr
          fun _ ↦ by simp
    let tr := globalTriv (Fact.out : 0 < m) e
    have _ : MemTrivializationAtlas tr := ⟨mem_trivializationAtlas_iff.mpr rfl⟩
    refine ((ManifoldTotalSpace.contMDiffOn_trivialization_symm tr (n := ∞) (IB := 𝓡 3)
      (IF := Unitary.model ℍ[ℝ])).comp_contMDiff (hp.prodMk hsu2)
      fun _ ↦ by rw [globalTriv_target]; exact Set.mem_univ _).congr
        (fun A ↦ congrArg (ManifoldTotalSpace.homeomorph TauCeti.SU2
          (MassShellPrincipal S m e)) (tr.left_inv (show _ ∈ tr.source by
          rw [globalTriv_source]; exact Set.mem_univ ((totalSpaceHomeomorphSL2 m e).symm A))).symm)
        A₀

@[simp] theorem manifoldTotalSpaceDiffeomorphSL2_symm_apply [Fact (0 < m)]
    (e : Module.Basis (Fin 2) ℂ S) (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    let _ := su2ChartedSpace
    (manifoldTotalSpaceDiffeomorphSL2 (m := m) e).symm A =
      ManifoldTotalSpace.homeomorph TauCeti.SU2 (MassShellPrincipal S m e)
        ((totalSpaceHomeomorphSL2 m e).symm A) := by
  rfl
end PrincipalBundleStructure
end MassShellPrincipal

/-- The subgroup $\mathrm{SU}_2 \subset \mathrm{SL}_2(\mathbb{C})$ fixing $p_0$. -/
noncomputable def su2Subgroup : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℂ) :=
  (Matrix.specialUnitaryGroup.toSL :
    Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.SpecialLinearGroup (Fin 2) ℂ).range

/-- Quotient homeomorphism $\mathrm{SL}_2(\mathbb{C}) / \mathrm{SU}_2 \simeq_t X_m$. -/
noncomputable def sl2QuotientHomeomorphMassShell {S : Type*} [NormedAddCommGroup S]
    [NormedSpace ℂ S] [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
    [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
    {m : ℝ} (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S) :
    (Matrix.SpecialLinearGroup (Fin 2) ℂ ⧸ su2Subgroup) ≃ₜ MassShell S m e where
  toFun := Quotient.lift
    (fun M ↦ ⟨sl2MomentumRep e M • massShellBasepoint m e, mem_massShellSet_orbit_iff.mpr ⟨M, rfl⟩⟩)
    (fun M₁ M₂ hrel ↦ MassShell.ext <| by
      obtain ⟨T, hT⟩ := QuotientGroup.leftRel_apply.mp hrel
      exact (sl2_orbit_eq_iff hm.ne' e M₁ M₂).mpr ⟨T, by rw [hT, mul_inv_cancel_left]⟩)
  invFun p := QuotientGroup.mk (MassShell.boostSection hm e p)
  left_inv q := Quotient.inductionOn q fun M ↦ QuotientGroup.eq.mpr <| by
    let p : MassShell S m e :=
      ⟨sl2MomentumRep e M • massShellBasepoint m e, mem_massShellSet_orbit_iff.mpr ⟨M, rfl⟩⟩
    obtain ⟨T, hT⟩ := (sl2_orbit_eq_iff hm.ne' e (MassShell.boostSection hm e p) M).mp
      (MassShell.boostSection_smul_basepoint hm e p)
    exact ⟨T, by change _ = (MassShell.boostSection hm e p)⁻¹ * M; rw [hT, inv_mul_cancel_left]⟩
  right_inv p := MassShell.ext (MassShell.boostSection_smul_basepoint hm e p)
  continuous_toFun := by
    rw [(QuotientGroup.isQuotientMap_mk su2Subgroup).continuous_iff]
    let p₀ : MassShell S m e := ⟨massShellBasepoint m e, massShellBasepoint_mem_massShellSet m e⟩
    exact (continuous_id.smul (continuous_const (y := p₀))).congr fun M ↦
      MassShell.ext (MassShell.coe_smul M p₀)
  continuous_invFun := by
    have _ : Fact (0 < m) := ⟨hm⟩
    exact QuotientGroup.continuous_mk.comp (MassShell.contMDiff_boostSection e (n := 0)).continuous
end PrincipalSU2

/-! ### 2. Associated $\mathrm{SU}_2$-fiber carrier and smooth representations -/

section AssociatedFibers

/-- Fiber carrier equipping a continuous $\mathrm{SU}_2$-representation $\rho$ on $V$ with
compatible $\mathbb{C}$- and $\mathbb{R}$-normed space structures and `ContinuousSMul`. -/
@[ext] structure SU2RepFiber {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : ContRepresentation ℂ TauCeti.SU2 V) (hρ : Continuous ρ) where
  /-- The underlying vector in $V$. -/
  val : V

namespace SU2RepFiber
section Instances
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {ρ : ContRepresentation ℂ TauCeti.SU2 V} {hρ : Continuous ρ}
theorem val_injective : Function.Injective (val : SU2RepFiber ρ hρ → V) :=
  fun _ _ h ↦ SU2RepFiber.ext h
instance instZero : Zero (SU2RepFiber ρ hρ) := ⟨⟨0⟩⟩
instance instAdd : Add (SU2RepFiber ρ hρ) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg : Neg (SU2RepFiber ρ hρ) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub : Sub (SU2RepFiber ρ hρ) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instNSMul : SMul ℕ (SU2RepFiber ρ hρ) := ⟨fun n x ↦ ⟨n • x.val⟩⟩
instance instZSMul : SMul ℤ (SU2RepFiber ρ hρ) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
instance instSMulComplex : SMul ℂ (SU2RepFiber ρ hρ) := ⟨fun c x ↦ ⟨c • x.val⟩⟩
instance instSMulReal : SMul ℝ (SU2RepFiber ρ hρ) := ⟨fun r x ↦ ⟨(r : ℂ) • x.val⟩⟩
@[simp] theorem val_zero : (0 : SU2RepFiber ρ hρ).val = 0 := by rfl
@[simp] theorem val_add (x y : SU2RepFiber ρ hρ) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem val_neg (x : SU2RepFiber ρ hρ) : (-x).val = -x.val := by rfl
@[simp] theorem val_sub (x y : SU2RepFiber ρ hρ) : (x - y).val = x.val - y.val := by rfl
@[simp] theorem val_smul (c : ℂ) (x : SU2RepFiber ρ hρ) : (c • x).val = c • x.val := by rfl
@[simp] theorem val_real_smul (r : ℝ) (x : SU2RepFiber ρ hρ) : (r • x).val = r • x.val := by
  change (r : ℂ) • x.val = r • x.val; rw [← algebraMap_smul ℂ r x.val, Complex.coe_algebraMap]
instance instAddCommGroup : AddCommGroup (SU2RepFiber ρ hρ) :=
  val_injective.addCommGroup _ val_zero val_add val_neg val_sub (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
noncomputable instance instNorm : Norm (SU2RepFiber ρ hρ) := ⟨fun x ↦ ‖x.val‖⟩
@[simp] theorem norm_def (x : SU2RepFiber ρ hρ) : ‖x‖ = ‖x.val‖ := by rfl
noncomputable instance instMetricSpace : MetricSpace (SU2RepFiber ρ hρ) :=
  MetricSpace.induced val val_injective inferInstance
@[simp] theorem dist_def (x y : SU2RepFiber ρ hρ) : dist x y = dist x.val y.val := by rfl
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (SU2RepFiber ρ hρ) where
  toAddCommGroup := instAddCommGroup; toMetricSpace := instMetricSpace
  dist_eq x y := by rw [dist_def, norm_def, val_add, val_neg, dist_eq_norm_neg_add]
noncomputable instance instNormedSpaceComplex : NormedSpace ℂ (SU2RepFiber ρ hρ) where
  one_smul _ := val_injective (one_smul ℂ _); mul_smul _ _ _ := val_injective (mul_smul _ _ _)
  smul_zero _ := val_injective (smul_zero _); smul_add _ _ _ := val_injective (smul_add _ _ _)
  add_smul _ _ _ := val_injective (add_smul _ _ _); zero_smul _ := val_injective (zero_smul ℂ _)
  norm_smul_le c x := by rw [norm_def, val_smul]; exact norm_smul_le c x.val
noncomputable instance instNormedSpaceReal : NormedSpace ℝ (SU2RepFiber ρ hρ) where
  one_smul _ := val_injective (by rw [val_real_smul, one_smul])
  mul_smul _ _ _ := val_injective (by simp only [val_real_smul]; exact mul_smul _ _ _)
  smul_zero _ := val_injective (by rw [val_real_smul, val_zero, smul_zero])
  smul_add _ _ _ := val_injective (by simp only [val_real_smul, val_add, smul_add])
  add_smul _ _ _ := val_injective (by simp only [val_real_smul, val_add, add_smul])
  zero_smul _ := val_injective (by simp only [val_zero, zero_smul])
  norm_smul_le r x := by rw [norm_def, val_real_smul]; exact norm_smul_le r x.val
instance instIsScalarTowerRealComplex : IsScalarTower ℝ ℂ (SU2RepFiber ρ hρ) where
  smul_assoc _ _ _ := val_injective (by rw [val_smul, val_real_smul, val_smul, smul_assoc])

/-- Continuous $\mathbb{C}$-linear identification `SU2RepFiber ρ hρ ≃L[ℂ] V`. -/
noncomputable def valCLE (ρ : ContRepresentation ℂ TauCeti.SU2 V) (hρ : Continuous ρ) :
    SU2RepFiber ρ hρ ≃L[ℂ] V where
  toFun := val; invFun v := ⟨v⟩; map_add' _ _ := rfl; map_smul' _ _ := rfl
  left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id
@[simp] theorem valCLE_apply (ρ : ContRepresentation ℂ TauCeti.SU2 V) (hρ : Continuous ρ)
    (x : SU2RepFiber ρ hρ) : valCLE ρ hρ x = x.val := by rfl
@[simp] theorem valCLE_symm_apply (ρ : ContRepresentation ℂ TauCeti.SU2 V) (hρ : Continuous ρ)
    (v : V) : (valCLE ρ hρ).symm v = ⟨v⟩ := by rfl
instance instFiniteDimensionalComplex [FiniteDimensional ℂ V] :
    FiniteDimensional ℂ (SU2RepFiber ρ hρ) := Module.Finite.equiv (valCLE ρ hρ).symm.toLinearEquiv
instance instFiniteDimensionalReal [FiniteDimensional ℂ V] :
    FiniteDimensional ℝ (SU2RepFiber ρ hρ) := Module.Finite.trans ℂ (SU2RepFiber ρ hρ)
instance instDistribMulAction : DistribMulAction TauCeti.SU2 (SU2RepFiber ρ hρ) where
  smul T x := ⟨ρ T x.val⟩
  one_smul _ := val_injective (by change ρ 1 _ = _; simp)
  mul_smul _ _ _ := val_injective (by change ρ (_ * _) _ = ρ _ (ρ _ _); simp)
  smul_zero _ := val_injective (by change ρ _ 0 = 0; simp)
  smul_add _ _ _ := val_injective (by change ρ _ (_ + _) = ρ _ _ + ρ _ _; simp)
@[simp] theorem val_su2_smul (T : TauCeti.SU2) (x : SU2RepFiber ρ hρ) :
    (T • x).val = ρ T x.val := by rfl
instance instSMulCommClassComplex : SMulCommClass TauCeti.SU2 ℂ (SU2RepFiber ρ hρ) :=
  ⟨fun _ _ _ ↦ val_injective (by simp only [val_su2_smul, val_smul, map_smul])⟩
instance instSMulCommClassReal : SMulCommClass TauCeti.SU2 ℝ (SU2RepFiber ρ hρ) :=
  ⟨fun T r x ↦ val_injective (by
    change ρ T ((r : ℂ) • x.val) = (r : ℂ) • ρ T x.val; exact map_smul _ _ _)⟩
instance instContinuousSMul : ContinuousSMul TauCeti.SU2 (SU2RepFiber ρ hρ) where
  continuous_smul := (valCLE ρ hρ).toHomeomorph.isEmbedding.continuous_iff.mpr <|
    (hρ.comp continuous_fst).clm_apply ((valCLE ρ hρ).continuous.comp continuous_snd)
end Instances

theorem contMDiffSMul_su2RepFiber_of_contMDiff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : ContRepresentation ℂ TauCeti.SU2 V) (hρ : Continuous ρ)
    (hρ_diff : let _ := su2ChartedSpace
      ContMDiff (Unitary.model ℍ[ℝ]) 𝓘(ℝ, V →L[ℂ] V) ∞ (fun T : TauCeti.SU2 ↦ ρ T)) :
    let _ := su2ChartedSpace
    ContMDiffSMul (Unitary.model ℍ[ℝ]) 𝓘(ℝ, SU2RepFiber ρ hρ) ∞ TauCeti.SU2 (SU2RepFiber ρ hρ) := by
  let _ := su2ChartedSpace; have _ := su2IsManifold
  let toV : SU2RepFiber ρ hρ →L[ℝ] V := (valCLE ρ hρ : SU2RepFiber ρ hρ →L[ℂ] V).restrictScalars ℝ
  let fromV : V →L[ℝ] SU2RepFiber ρ hρ :=
    ((valCLE ρ hρ).symm : V →L[ℂ] SU2RepFiber ρ hρ).restrictScalars ℝ
  let rest := (ContinuousLinearMap.restrictScalarsIsometry ℂ V V ℝ ℝ).toContinuousLinearMap
  refine ⟨(fromV.contDiff.contMDiff.of_le le_top).comp <|
    ((rest.contDiff.contMDiff.of_le le_top).comp (hρ_diff.comp contMDiff_fst)).clm_apply
      ((toV.contDiff.contMDiff.of_le le_top).comp contMDiff_snd)⟩
end SU2RepFiber

section SmoothReps
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]

theorem contMDiff_su2SpinorContRep (e : Module.Basis (Fin 2) ℂ S) : let _ := su2ChartedSpace
    ContMDiff (Unitary.model ℍ[ℝ]) 𝓘(ℝ, S →L[ℂ] S) ∞ (fun T ↦ su2SpinorContRep e T) := by
  let _ := su2ChartedSpace
  open scoped Matrix.Norms.Operator in
  let _ := Matrix.linftyOpTopologicalSpace (m := Fin 2) (n := Fin 2) (α := ℂ)
  rw [show (fun T : TauCeti.SU2 ↦ su2SpinorContRep e T) = fun T ↦
      sl2SpinorMatrixMap e (Matrix.specialUnitaryGroup.toSL T : Matrix (Fin 2) (Fin 2) ℂ) from
    funext fun T ↦ ContinuousLinearMap.ext fun v ↦ by
      rw [su2SpinorContRep_apply, su2SpinorRep_smul, ← sl2SpinorMatrixMap_apply]]
  exact ((sl2SpinorMatrixMap e).toContinuousLinearMap.contDiff.contMDiff.comp
    contMDiff_sl_subtypeVal_real).comp contMDiff_su2_toSL

theorem contMDiff_su2ConjSpinorContRep (e : Module.Basis (Fin 2) ℂ S) : let _ := su2ChartedSpace
    ContMDiff (Unitary.model ℍ[ℝ]) 𝓘(ℝ, ConjugateSpace S →L[ℂ] ConjugateSpace S) ∞
      (fun T ↦ su2ConjSpinorContRep e T) := by
  let _ := su2ChartedSpace
  open scoped Matrix.Norms.Operator in
  let _ := Matrix.linftyOpTopologicalSpace (m := Fin 2) (n := Fin 2) (α := ℂ)
  rw [show (fun T : TauCeti.SU2 ↦ su2ConjSpinorContRep e T) = fun T ↦
      sl2ConjMatrixMap e (Matrix.specialUnitaryGroup.toSL T : Matrix (Fin 2) (Fin 2) ℂ) from
    funext fun T ↦ ContinuousLinearMap.ext fun w ↦ by
      rw [su2ConjSpinorContRep_apply, su2ConjSpinorRep_smul, ← sl2ConjMatrixMap_apply]]
  exact ((sl2ConjMatrixMap e).toContinuousLinearMap.contDiff.contMDiff.comp
    contMDiff_sl_subtypeVal_real).comp contMDiff_su2_toSL

variable [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]

theorem contMDiff_su2DiracPlusContRep (e : Module.Basis (Fin 2) ℂ S) : let _ := su2ChartedSpace
    ContMDiff (Unitary.model ℍ[ℝ]) 𝓘(ℝ, diracPlusSubspace e →L[ℂ] diracPlusSubspace e) ∞
      (fun T ↦ su2DiracPlusContRep e T) := by
  let _ := su2ChartedSpace; let φ := diracPlusEquivSpinorCLE e
  let K : (S →L[ℂ] S) →L[ℝ] (diracPlusSubspace e →L[ℂ] diracPlusSubspace e) :=
    ((ContinuousLinearMap.compL ℂ _ _ _ φ.symm.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℂ _ _ _).flip φ.toContinuousLinearMap)).restrictScalars ℝ
  rw [show (fun T : TauCeti.SU2 ↦ su2DiracPlusContRep e T) =
      fun T ↦ K (su2SpinorContRep e T) from funext fun T ↦ ContinuousLinearMap.ext fun Ψ ↦
    φ.injective <| by
      change φ (su2DiracPlusContRep e T Ψ) = φ (φ.symm (su2SpinorContRep e T (φ Ψ)))
      rw [φ.apply_symm_apply]
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        diracPlusEquivSpinorContRep_toContinuousLinearEquiv] using
        DFunLike.congr_fun ((diracPlusEquivSpinorContRep e).isIntertwining T) Ψ]
  exact (K.contDiff.contMDiff.of_le le_top).comp (contMDiff_su2SpinorContRep e)

/-- Smooth vector bundle structure on `AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e)
(SU2RepFiber ρ hρ)`. -/
theorem associatedBundle_contMDiffVectorBundle {m : ℝ} [Fact (0 < m)] (e : Module.Basis (Fin 2) ℂ S)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : ContRepresentation ℂ TauCeti.SU2 V) (hρ : Continuous ρ)
    (hρ_diff : let _ := su2ChartedSpace
      ContMDiff (Unitary.model ℍ[ℝ]) 𝓘(ℝ, V →L[ℂ] V) ∞ (fun T : TauCeti.SU2 ↦ ρ T)) :
    ContMDiffVectorBundle ∞ (SU2RepFiber ρ hρ)
      (AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e) (SU2RepFiber ρ hρ)) (𝓡 3) := by
  let _ := su2ChartedSpace
  have _ := MassShellPrincipal.contMDiffFiberBundle (S := S) (m := m) e (n := ∞)
  have _ := SU2RepFiber.contMDiffSMul_su2RepFiber_of_contMDiff ρ hρ hρ_diff
  exact TauCeti.AssociatedBundle.contMDiffVectorBundle (Unitary.model ℍ[ℝ])

lemma associatedBundle_isScalarTower {m : ℝ} [Fact (0 < m)] (e : Module.Basis (Fin 2) ℂ S)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (ρ : ContRepresentation ℂ TauCeti.SU2 V) (hρ : Continuous ρ) (p : MassShell S m e) :
    IsScalarTower ℝ ℂ
      (AssociatedBundle TauCeti.SU2 (MassShellPrincipal S m e) (SU2RepFiber ρ hρ) p) :=
  ⟨fun r c (x : SU2RepFiber ρ hρ) ↦ smul_assoc r c x⟩
end SmoothReps
end AssociatedFibers

end Papers.arxiv_2204_12842
