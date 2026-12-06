module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Aristov, "The structure of the
   linearizer of a connected complex Lie group", arXiv:2203.04145 (v4),
   https://arxiv.org/abs/2203.04145, DOI: https://doi.org/10.1134/S0037446623020039. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.SpecialLinear
public import TauCeti.Geometry.Lie.UniversalCover
public import TauCeti.Geometry.Manifold.Topology

import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Algebra.Lie.Sl2.Basic
import TauCeti.Algebra.Lie.Sl2.Spectrum
import TauCeti.AlgebraicTopology.FundamentalGroup.Product

/-!
# Disconnectedness of the Real Linearizer of the Universal Cover of $\mathrm{SL}(2, \mathbb{R})$

This module formalizes Remark 7 following Proposition 6 in Oleg Aristov, "The structure of the
linearizer of a connected complex Lie group" (`arXiv:2203.04145v4`,
`main.tex` lines 150--153): the real linearizer of a connected real
Lie group need not be connected; specifically, the real linearizer of the universal covering group
of $\mathrm{SL}(2, \mathbb{R})$ is isomorphic to $\mathbb{Z}$ and hence disconnected.

## Main declarations

* `Papers.arxiv_2203_04145.realLinearizer`, `mem_realLinearizer_iff_forall_finiteDimensional`.
* `Papers.arxiv_2203_04145.SL2R`, `SL2UniversalCover`, `sl2IwasawaHomeomorph`,
  `sl2FundamentalGroupMulEquivInt`.
* `Papers.arxiv_2203_04145.realLinearizer_sl2UniversalCover_eq_ker`,
  `realLinearizerSL2UniversalCoverMulEquivInt`, `realLinearizer_sl2UniversalCover_mulEquiv_int`,
  `not_isConnected_realLinearizer_sl2UniversalCover`,
  `exists_connected_realLieGroup_not_isConnected_realLinearizer`.

## Source correspondence

* `main.tex`, lines 150--153 (Remark 7, `\begin{rem}...\end{rem}`
  after Proposition 6, `arXiv:2203.04145v4`): `Papers.arxiv_2203_04145.realLinearizer`,
  `Papers.arxiv_2203_04145.realLinearizer_sl2UniversalCover_eq_ker`,
  `Papers.arxiv_2203_04145.realLinearizer_sl2UniversalCover_mulEquiv_int`,
  `Papers.arxiv_2203_04145.not_isConnected_realLinearizer_sl2UniversalCover`,
  `Papers.arxiv_2203_04145.exists_connected_realLieGroup_not_isConnected_realLinearizer`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2203_04145

open Manifold Matrix NormedSpace TauCeti Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace TauCeti.normedAlgebraRatOfReal
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

/-! ### 1. The real linearizer of a real Lie group -/

section RealLinearizer

universe u v w

private def conjEndCLM {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃L[ℝ] W) : (V →L[ℝ] V) →L[ℝ] (W →L[ℝ] W) :=
  (e.arrowCongr e).toContinuousLinearMap

private def conjUnitsMulEquiv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃L[ℝ] W) : (V →L[ℝ] V)ˣ ≃* (W →L[ℝ] W)ˣ :=
  Units.mapEquiv e.conjContinuousAlgEquiv.toMulEquiv

variable (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (G : Type v) [TopologicalSpace G] [ChartedSpace E G] [Group G]

/-- The real linearizer of a real Lie group `G` modeled on `E`: the intersection of the kernels
of all smooth group homomorphisms into `((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))ˣ`. -/
def realLinearizer : Subgroup G :=
  ⨅ (n : ℕ) (ρ : G →* ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))ˣ)
    (_ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) ∞
      (fun g ↦ (ρ g : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))), ρ.ker

/-- Unfolding lemma for `realLinearizer`. -/
theorem realLinearizer_def :
    realLinearizer E G =
      ⨅ (n : ℕ) (ρ : G →* ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))ˣ)
        (_ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) ∞
          (fun g ↦ (ρ g : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)))), ρ.ker := by
  rw [realLinearizer]

/-- Membership in `realLinearizer E G` iff trivial on all smooth `Fin n → ℝ` representations. -/
theorem mem_realLinearizer_iff {g : G} :
    g ∈ realLinearizer E G ↔
      ∀ (n : ℕ) (ρ : G →* ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ))ˣ),
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) ∞
          (fun x ↦ (ρ x : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) → ρ g = 1 := by
  simp [realLinearizer_def, Subgroup.mem_iInf, MonoidHom.mem_ker]

/-- The real linearizer is a normal subgroup, being an intersection of homomorphism kernels. -/
instance instNormalRealLinearizer : (realLinearizer E G).Normal :=
  ⟨fun g hg x ↦ (mem_realLinearizer_iff E G).mpr fun n ρ hρ ↦ by
    simp [(mem_realLinearizer_iff E G).mp hg n ρ hρ]⟩

/-- The real linearizer is a closed subgroup of `G`. -/
theorem isClosed_realLinearizer : IsClosed (realLinearizer E G : Set G) := by
  rw [realLinearizer_def]; simp only [Subgroup.coe_iInf]
  refine isClosed_iInter fun n ↦ isClosed_iInter fun ρ ↦ isClosed_iInter fun hρ ↦ ?_
  exact (show (ρ.ker : Set G) = (fun g ↦ (ρ g : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))) ⁻¹' {1} from
    Set.ext fun _ ↦ Units.ext_iff) ▸ isClosed_singleton.preimage hρ.continuous

private lemma apply_eq_one_of_equiv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (e : V ≃L[ℝ] W) {g : G} {ρ : G →* (V →L[ℝ] V)ˣ}
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞ (fun x ↦ (ρ x : V →L[ℝ] V)))
    (hW : ∀ ρ' : G →* (W →L[ℝ] W)ˣ,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W →L[ℝ] W) ∞ (fun x ↦ (ρ' x : W →L[ℝ] W)) → ρ' g = 1) :
    ρ g = 1 := by
  let ρ' : G →* (W →L[ℝ] W)ˣ := (conjUnitsMulEquiv e).toMonoidHom.comp ρ
  have hval : (fun x ↦ (ρ' x : W →L[ℝ] W)) = conjEndCLM e ∘ fun x ↦ (ρ x : V →L[ℝ] V) := by
    ext x y; simp [ρ', conjUnitsMulEquiv, conjEndCLM, ContinuousLinearEquiv.arrowCongr]
  exact (conjUnitsMulEquiv e).injective
    (by simpa [ρ'] using hW ρ' (hval ▸ (conjEndCLM e).contDiff.contMDiff.comp hρ))

/-- Membership in `realLinearizer E G` is equivalent to lying in the kernel of every smooth
representation `G →* (V →L[ℝ] V)ˣ` on every finite-dimensional real normed space `V`. -/
theorem mem_realLinearizer_iff_forall_finiteDimensional {g : G} :
    g ∈ realLinearizer E G ↔
      ∀ (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
        (ρ : G →* (V →L[ℝ] V)ˣ),
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V →L[ℝ] V) ∞ (fun x ↦ (ρ x : V →L[ℝ] V)) → ρ g = 1 := by
  refine ⟨fun hg V _ _ _ ρ hρ ↦ ?_, fun hg ↦ (mem_realLinearizer_iff E G).mpr fun n ρ hρ ↦ ?_⟩
  · obtain ⟨e⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
      (show Module.finrank ℝ V = Module.finrank ℝ (Fin (Module.finrank ℝ V) → ℝ) by simp)
    exact apply_eq_one_of_equiv E G e hρ ((mem_realLinearizer_iff E G).mp hg _)
  · let e : (Fin n → ℝ) ≃L[ℝ] ULift.{w} (Fin n → ℝ) :=
      { toFun := ULift.up, invFun := ULift.down, left_inv _ := rfl, right_inv _ := rfl
        map_add' _ _ := rfl, map_smul' _ _ := rfl
        continuous_toFun := continuous_uliftUp, continuous_invFun := continuous_uliftDown }
    exact apply_eq_one_of_equiv E G e hρ (hg (ULift.{w} (Fin n → ℝ)))

end RealLinearizer

/-! ### 2. Complexified $\mathfrak{sl}_2$ integer spectrum for matrix exponentials -/

private lemma matrix_pow_mulVec_eigenvector {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (v : Fin n → ℂ) (hv : M.mulVec v = c • v) : ∀ k : ℕ, (M ^ k).mulVec v = (c ^ k) • v
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, matrix_pow_mulVec_eigenvector M c v hv k,
      Matrix.mulVec_smul, hv, smul_smul, pow_succ]

private lemma matrix_exp_mulVec_eigenvector {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (c : ℂ)
    (v : Fin n → ℂ) (hv : M.mulVec v = c • v) :
    (NormedSpace.exp M).mulVec v = Complex.exp c • v := by
  let evalV : Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin n → ℂ) :=
    ({ toFun A := A.mulVec v, map_add' A B := Matrix.add_mulVec A B v,
       map_smul' a A := Matrix.smul_mulVec a A v } :
      Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] (Fin n → ℂ)).toContinuousLinearMap
  let smulV : ℂ →L[ℝ] (Fin n → ℂ) :=
    ({ toFun w := w • v, map_add' a b := add_smul a b v,
       map_smul' r w := by simp [Complex.real_smul, mul_smul] } :
      ℂ →ₗ[ℝ] (Fin n → ℂ)).toContinuousLinearMap
  have h1 := evalV.hasSum (by simpa [NormedSpace.expSeries_apply_eq] using
    NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (𝔸 := Matrix (Fin n) (Fin n) ℂ) M)
  have hc : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • c ^ k) (Complex.exp c) := by
    rw [Complex.exp_eq_exp_ℂ]
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) c
  have hfun : (fun k : ℕ ↦ evalV ((k.factorial⁻¹ : ℝ) • M ^ k)) =
      fun k : ℕ ↦ smulV ((k.factorial⁻¹ : ℝ) • c ^ k) := by
    ext k i; change (Matrix.mulVec ((k.factorial⁻¹ : ℝ) • M ^ k) v) i =
      (((k.factorial⁻¹ : ℝ) • c ^ k) • v) i
    rw [Matrix.smul_mulVec, matrix_pow_mulVec_eigenvector M c v hv k, Complex.real_smul, mul_smul]
    rfl
  exact (hfun ▸ h1).unique (smulV.hasSum hc)

private def matrixRealToComplexAlgHom (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  { toFun M := Matrix.of fun i j ↦ (M i j : ℂ), map_zero' := by ext; simp
    map_one' := by ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    map_mul' M N := by ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum]
    map_add' M N := by ext; simp
    commutes' r := by
      ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij] }

private lemma exp_two_pi_smul_eq_one_of_sl2_commutators {n : ℕ} (A B C : Matrix (Fin n) (Fin n) ℝ)
    (hAB : ⁅A, B⁆ = -((2 : ℕ) • C)) (hAC : ⁅A, C⁆ = (2 : ℕ) • B)
    (hBC : ⁅B, C⁆ = (2 : ℕ) • A) : NormedSpace.exp ((2 * Real.pi) • A) = 1 := by
  let ι := matrixRealToComplexAlgHom n
  apply (show Function.Injective ι from fun X Y hXY ↦ by
    ext i j; exact Complex.ofReal_injective (congrFun (congrFun hXY i) j))
  rw [map_one, NormedSpace.map_exp ι ι.toLinearMap.continuous_of_finiteDimensional, map_smul]
  set Aℂ := ι A; set Bℂ := ι B; set Cℂ := ι C
  have hABℂ : ⁅Aℂ, Bℂ⁆ = -((2 : ℕ) • Cℂ) := by
    simpa only [Aℂ, Bℂ, Cℂ, LieRing.of_associative_ring_bracket, map_sub, map_mul, map_neg,
      map_nsmul] using congrArg ι hAB
  have hACℂ : ⁅Aℂ, Cℂ⁆ = (2 : ℕ) • Bℂ := by
    simpa only [Aℂ, Bℂ, Cℂ, LieRing.of_associative_ring_bracket, map_sub, map_mul,
      map_nsmul] using congrArg ι hAC
  have hBCℂ : ⁅Bℂ, Cℂ⁆ = (2 : ℕ) • Aℂ := by
    simpa only [Aℂ, Bℂ, Cℂ, LieRing.of_associative_ring_bracket, map_sub, map_mul,
      map_nsmul] using congrArg ι hBC
  have hCBℂ : ⁅Cℂ, Bℂ⁆ = -((2 : ℕ) • Aℂ) := by rw [← lie_skew Cℂ Bℂ, hBCℂ]
  let hMat : Matrix (Fin n) (Fin n) ℂ := (-Complex.I) • Aℂ
  let eMat : Matrix (Fin n) (Fin n) ℂ := (2⁻¹ : ℂ) • (Bℂ + Complex.I • Cℂ)
  let fMat : Matrix (Fin n) (Fin n) ℂ := (2⁻¹ : ℂ) • (Bℂ - Complex.I • Cℂ)
  let φEnd := Matrix.toLinAlgEquiv' (n := Fin n) (R := ℂ)
  let hEnd : Module.End ℂ (Fin n → ℂ) := φEnd hMat
  by_cases hh0 : hEnd = 0
  · have hMat0 : hMat = 0 := φEnd.injective (hh0.trans (map_zero φEnd).symm)
    have hA0 : Aℂ = 0 := by simpa [hMat, smul_smul] using congrArg (Complex.I • ·) hMat0
    rw [hA0, smul_zero, NormedSpace.exp_zero]
  · have hef_mat : ⁅eMat, fMat⁆ = hMat := by
      simp only [eMat, fMat, hMat, lie_smul, smul_lie, add_lie, lie_sub, lie_self, hBCℂ, hCBℂ]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.zero_apply,
        Matrix.smul_apply, two_nsmul, smul_eq_mul]; ring_nf
    have hhe_mat : ⁅hMat, eMat⁆ = (2 : ℕ) • eMat := by
      simp only [hMat, eMat, lie_smul, smul_lie, lie_add, hABℂ, hACℂ]
      ext i j; simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, two_nsmul,
        smul_eq_mul]; ring_nf; rw [Complex.I_sq]; ring
    have hhf_mat : ⁅hMat, fMat⁆ = -((2 : ℕ) • fMat) := by
      simp only [hMat, fMat, lie_smul, smul_lie, lie_sub, hABℂ, hACℂ]
      ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        two_nsmul, smul_eq_mul]; ring_nf; rw [Complex.I_sq]; ring
    let tTriple : IsSl2Triple hEnd (φEnd eMat) (φEnd fMat) :=
      { h_ne_zero := hh0
        lie_e_f := (φEnd.toLieEquiv.map_lie eMat fMat).symm.trans (congrArg φEnd hef_mat)
        lie_h_e_nsmul := (φEnd.toLieEquiv.map_lie hMat eMat).symm.trans
          ((congrArg φEnd hhe_mat).trans (map_nsmul φEnd 2 eMat))
        lie_h_f_nsmul := (φEnd.toLieEquiv.map_lie hMat fMat).symm.trans
          ((congrArg φEnd hhf_mat).trans ((map_neg φEnd _).trans
            (congrArg Neg.neg (map_nsmul φEnd 2 fMat)))) }
    have hspan : ⨆ z : ℤ, hEnd.eigenspace (z : ℂ) = ⊤ := by
      simpa only [LieModule.toEnd_module_end, LieHom.id_apply] using
        TauCeti.iSup_eigenspace_toEnd_intCast_eq_top
          (K := ℂ) (L := Module.End ℂ (Fin n → ℂ)) (M := Fin n → ℂ) tTriple
    have hA_eq : ((2 * Real.pi : ℝ) • Aℂ) = ((2 * (Real.pi : ℂ) * Complex.I) • hMat) := by
      ext i j; simp only [hMat, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    let expLin : Module.End ℂ (Fin n → ℂ) := φEnd (NormedSpace.exp ((2 * Real.pi : ℝ) • Aℂ))
    suffices hexp_id : expLin = 1 by exact φEnd.injective (hexp_id.trans (map_one φEnd).symm)
    have hker : ⊤ ≤ LinearMap.ker (expLin - 1) := by
      rw [← hspan, iSup_le_iff]; intro z v hv
      rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero]
      have hv_mul : hMat.mulVec v = (z : ℂ) • v := by
        simpa [hEnd, φEnd, Matrix.toLinAlgEquiv'_apply] using Module.End.mem_eigenspace_iff.mp hv
      have hv_scaled : ((2 * Real.pi : ℝ) • Aℂ).mulVec v =
          ((z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) • v := by
        rw [hA_eq, Matrix.smul_mulVec, hv_mul, smul_smul]; congr 1; ring
      change (NormedSpace.exp ((2 * Real.pi : ℝ) • Aℂ)).mulVec v = v
      rw [matrix_exp_mulVec_eigenvector _ _ v hv_scaled,
        Complex.exp_int_mul_two_pi_mul_I z, one_smul]
    exact LinearMap.ext fun v ↦ sub_eq_zero.mp (LinearMap.mem_ker.mp (hker Submodule.mem_top))

/-! ### 3. The real Lie group $\mathrm{SL}(2, \mathbb{R})$ and its universal cover -/

/-- The special linear group $\mathrm{SL}(2, \mathbb{R})$ realized as the closed subgroup
`Matrix.SpecialLinearGroup.toGL.range` inside `GL (Fin 2) ℝ = (Matrix (Fin 2) (Fin 2) ℝ)ˣ`. -/
def sl2Subgroup : Subgroup (GL (Fin 2) ℝ) :=
  (Matrix.SpecialLinearGroup.toGL : Matrix.SpecialLinearGroup (Fin 2) ℝ →* GL (Fin 2) ℝ).range

/-- An invertible $2 \times 2$ real matrix lies in `sl2Subgroup` iff its determinant is `1`. -/
@[simp]
theorem mem_sl2Subgroup_iff {g : GL (Fin 2) ℝ} :
    g ∈ sl2Subgroup ↔ (g : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
  change g ∈ (Matrix.SpecialLinearGroup.toGL :
    Matrix.SpecialLinearGroup (Fin 2) ℝ →* GL (Fin 2) ℝ).range ↔ _
  rw [Matrix.SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker, Units.ext_iff,
    Matrix.GeneralLinearGroup.val_det_apply, Units.val_one]

/-- The real Lie group carrier $\mathrm{SL}(2, \mathbb{R})$ inside `GL (Fin 2) ℝ`. -/
abbrev SL2R : Type := sl2Subgroup

/-- The model normed real vector space of $\mathrm{SL}(2, \mathbb{R})$. -/
abbrev SL2ModelSpace : Type :=
  (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := modelWithCornersSelf ℝ (Matrix (Fin 2) (Fin 2) ℝ)) sl2Subgroup).toSubmodule

/-- Completeness of `SL2ModelSpace`. -/
instance instCompleteSpaceSL2ModelSpace : CompleteSpace SL2ModelSpace :=
  let _ : SeminormedAddCommGroup SL2ModelSpace := Submodule.seminormedAddCommGroup _
  let _ : FiniteDimensional ℝ SL2ModelSpace :=
    TauCeti.Lie.finiteDimensional_lieSubalgebraOfSubgroup sl2Subgroup
  FiniteDimensional.completeSpace ℝ SL2ModelSpace

/-- Embedded real Lie subgroup data for `SL2R` inside `GL (Fin 2) ℝ` obtained from Cartan's
closed-subgroup theorem. -/
def sl2EmbeddedData :
    TauCeti.Lie.EmbeddedLieSubgroupData (modelWithCornersSelf ℝ (Matrix (Fin 2) (Fin 2) ℝ))
      sl2Subgroup SL2ModelSpace :=
  TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed
    (I := modelWithCornersSelf ℝ (Matrix (Fin 2) (Fin 2) ℝ)) TauCeti.Lie.isClosed_range_toGL

/-- Smooth manifold charts on `SL2R` modeled on `SL2ModelSpace`. -/
instance instChartedSpaceSL2R : ChartedSpace SL2ModelSpace SL2R := sl2EmbeddedData.chartedSpace
/-- Real Lie group structure on `SL2R` modeled on `SL2ModelSpace`. -/
instance instLieGroupSL2R : LieGroup 𝓘(ℝ, SL2ModelSpace) ∞ SL2R := sl2EmbeddedData.lieGroup

/-- Local path-connectedness of `SL2R` as a finite-dimensional real manifold. -/
instance instLocallyPathConnectedSpaceSL2R : LocallyPathConnectedSpace SL2R :=
  let _ := (modelWithCornersSelf ℝ SL2ModelSpace).locallyPathConnectedSpace
  ChartedSpace.locallyPathConnectedSpace SL2ModelSpace SL2R

/-- Semilocal simple connectedness of `SL2R` as a finite-dimensional real manifold. -/
instance instSemilocallySimplyConnectedSpaceSL2R : SemilocallySimplyConnectedSpace SL2R :=
  (modelWithCornersSelf ℝ SL2ModelSpace).semilocallySimplyConnectedSpace SL2R

/-- The universal covering group of $\mathrm{SL}(2, \mathbb{R})$, based at `1 : SL2R`. -/
abbrev SL2UniversalCover : Type := TauCeti.UniversalCover (1 : SL2R)
/-- Hausdorffness of `SL2UniversalCover`. -/
instance instT2SpaceSL2UniversalCover : T2Space SL2UniversalCover :=
  (modelWithCornersSelf ℝ SL2ModelSpace).t2Space_of_lieGroup ∞

/-! ### 4. Iwasawa homeomorphism and fundamental group of $\mathrm{SL}(2, \mathbb{R})$ -/

private def sl2AdjMatrix (M : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![M 1 1, -M 0 1], ![-M 1 0, M 0 0]]

private def mkSL2R (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det = 1) : SL2R :=
  have hd : M 0 0 * M 1 1 - M 0 1 * M 1 0 = 1 := by simpa [Matrix.det_fin_two] using hM
  ⟨⟨M, sl2AdjMatrix M,
    by
      ext i j; revert i j
      simp only [sl2AdjMatrix, Fin.isValue, Matrix.mul_apply, of_apply, cons_val',
        cons_val_fin_one, Fin.sum_univ_two, cons_val_zero, cons_val_one, Fin.forall_fin_two,
        mul_neg, one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne, one_ne_zero]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith,
    by
      ext i j; revert i j
      simp only [sl2AdjMatrix, Fin.isValue, Matrix.mul_apply, of_apply, cons_val',
        cons_val_fin_one, Fin.sum_univ_two, cons_val_zero, cons_val_one, Fin.forall_fin_two,
        neg_mul, one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, one_apply_ne, one_ne_zero]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith⟩,
    mem_sl2Subgroup_iff.mpr hM⟩

@[simp] private lemma coe_mkSL2R (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det = 1) :
    (((mkSL2R M hM : SL2R) : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = M := rfl
private lemma sl2R_ext {g₁ g₂ : SL2R}
    (h : (((g₁ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) =
      (((g₂ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ))) : g₁ = g₂ := Subtype.ext (Units.ext h)
private lemma circle_re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Complex.normSq_eq_norm_sq (z : ℂ)
  rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h; linarith

private def sl2IwasawaMatrix (z : Circle) (s x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![(z : ℂ).re * Real.exp s, (z : ℂ).re * x + (z : ℂ).im * Real.exp (-s)],
      ![-(z : ℂ).im * Real.exp s, -(z : ℂ).im * x + (z : ℂ).re * Real.exp (-s)]]
@[simp] private lemma sl2IwasawaMatrix_00 (z : Circle) (s x : ℝ) :
    sl2IwasawaMatrix z s x 0 0 = (z : ℂ).re * Real.exp s := rfl
@[simp] private lemma sl2IwasawaMatrix_01 (z : Circle) (s x : ℝ) :
    sl2IwasawaMatrix z s x 0 1 = (z : ℂ).re * x + (z : ℂ).im * Real.exp (-s) := rfl
@[simp] private lemma sl2IwasawaMatrix_10 (z : Circle) (s x : ℝ) :
    sl2IwasawaMatrix z s x 1 0 = -(z : ℂ).im * Real.exp s := rfl
@[simp] private lemma sl2IwasawaMatrix_11 (z : Circle) (s x : ℝ) :
    sl2IwasawaMatrix z s x 1 1 = -(z : ℂ).im * x + (z : ℂ).re * Real.exp (-s) := rfl

private lemma det_sl2IwasawaMatrix (z : Circle) (s x : ℝ) : (sl2IwasawaMatrix z s x).det = 1 := by
  have hexp : Real.exp s * Real.exp (-s) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [Matrix.det_fin_two, sl2IwasawaMatrix_00, sl2IwasawaMatrix_01, sl2IwasawaMatrix_10,
    sl2IwasawaMatrix_11]
  linear_combination (Real.exp s * Real.exp (-s)) * circle_re_sq_add_im_sq z + hexp

private def sl2Entry (i j : Fin 2) (g : SL2R) : ℝ :=
  (((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) i j
@[simp] private lemma sl2Entry_mkSL2R (M : Matrix (Fin 2) (Fin 2) ℝ) (hM : M.det = 1)
    (i j : Fin 2) : sl2Entry i j (mkSL2R M hM) = M i j := rfl
private lemma continuous_sl2Entry (i j : Fin 2) : Continuous (sl2Entry i j) :=
  (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j

private lemma sl2_col_sq_pos (g : SL2R) : 0 < sl2Entry 0 0 g ^ 2 + sl2Entry 1 0 g ^ 2 := by
  have hd : sl2Entry 0 0 g * sl2Entry 1 1 g - sl2Entry 0 1 g * sl2Entry 1 0 g = 1 := by
    simpa [sl2Entry, Matrix.det_fin_two] using mem_sl2Subgroup_iff.mp g.2
  by_contra hle; push Not at hle
  have h0 : sl2Entry 0 0 g = 0 := by
    nlinarith [sq_nonneg (sl2Entry 0 0 g), sq_nonneg (sl2Entry 1 0 g)]
  have h1 : sl2Entry 1 0 g = 0 := by
    nlinarith [sq_nonneg (sl2Entry 0 0 g), sq_nonneg (sl2Entry 1 0 g)]
  rw [h0, h1] at hd; norm_num at hd

private def sl2ColRadius (g : SL2R) : ℝ := Real.sqrt (sl2Entry 0 0 g ^ 2 + sl2Entry 1 0 g ^ 2)
private lemma sl2ColRadius_pos (g : SL2R) : 0 < sl2ColRadius g :=
  Real.sqrt_pos.mpr (sl2_col_sq_pos g)
private lemma sl2ColRadius_sq (g : SL2R) :
    sl2ColRadius g ^ 2 = sl2Entry 0 0 g ^ 2 + sl2Entry 1 0 g ^ 2 :=
  Real.sq_sqrt (sl2_col_sq_pos g).le
private lemma sl2ColRadius_mkSL2R (z : Circle) (s x : ℝ) :
    sl2ColRadius (mkSL2R (sl2IwasawaMatrix z s x) (det_sl2IwasawaMatrix z s x)) = Real.exp s := by
  rw [sl2ColRadius, sl2Entry_mkSL2R, sl2Entry_mkSL2R, sl2IwasawaMatrix_00, sl2IwasawaMatrix_10]
  have hsq : ((z : ℂ).re * Real.exp s) ^ 2 + (-(z : ℂ).im * Real.exp s) ^ 2 = Real.exp s ^ 2 := by
    linear_combination Real.exp s ^ 2 * circle_re_sq_add_im_sq z
  rw [hsq, Real.sqrt_sq (Real.exp_pos s).le]

private def sl2IwasawaCircle (g : SL2R) : Circle :=
  ⟨(sl2Entry 0 0 g / sl2ColRadius g : ℝ) +
      ((-sl2Entry 1 0 g / sl2ColRadius g : ℝ) : ℂ) * Complex.I, by
    change _ ∈ Metric.sphere (0 : ℂ) 1; rw [mem_sphere_zero_iff_norm, Complex.norm_def]
    have hr : sl2ColRadius g ≠ 0 := (sl2ColRadius_pos g).ne'
    have hsq := sl2ColRadius_sq g
    have hns : Complex.normSq ((sl2Entry 0 0 g / sl2ColRadius g : ℝ) +
        ((-sl2Entry 1 0 g / sl2ColRadius g : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.normSq_apply]
      simp only [Fin.isValue, Complex.ofReal_div, Complex.ofReal_neg, Complex.add_re,
        Complex.div_ofReal_re, Complex.ofReal_re, Complex.mul_re, Complex.neg_re, Complex.I_re,
        mul_zero, Complex.div_ofReal_im, Complex.neg_im, Complex.ofReal_im, neg_zero, zero_div,
        Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im, zero_add]
      field_simp [hr]; linarith
    rw [hns, Real.sqrt_one]⟩
@[simp] private lemma sl2IwasawaCircle_re (g : SL2R) :
    (sl2IwasawaCircle g : ℂ).re = sl2Entry 0 0 g / sl2ColRadius g := by simp [sl2IwasawaCircle]
@[simp] private lemma sl2IwasawaCircle_im (g : SL2R) :
    (sl2IwasawaCircle g : ℂ).im = -sl2Entry 1 0 g / sl2ColRadius g := by simp [sl2IwasawaCircle]

private lemma continuous_matrix_linfty {X : Type*} [TopologicalSpace X]
    {f : X → Matrix (Fin 2) (Fin 2) ℝ} (hf : ∀ i j, Continuous fun x ↦ f x i j) : Continuous f :=
  Matrix.linftyOpTopologicalSpace_eq (Fin 2) (Fin 2) ℝ ▸
    continuous_pi fun i ↦ continuous_pi fun j ↦ hf i j

/-- Explicit Iwasawa homeomorphism `Circle × ℝ × ℝ ≃ₜ SL2R`. -/
def sl2IwasawaHomeomorph : Circle × ℝ × ℝ ≃ₜ SL2R where
  toFun p := mkSL2R (sl2IwasawaMatrix p.1 p.2.1 p.2.2) (det_sl2IwasawaMatrix p.1 p.2.1 p.2.2)
  invFun g := (sl2IwasawaCircle g, (Real.log (sl2ColRadius g),
    (sl2Entry 0 0 g * sl2Entry 0 1 g + sl2Entry 1 0 g * sl2Entry 1 1 g) / sl2ColRadius g))
  left_inv := by
    rintro ⟨z, s, x⟩
    have hz := circle_re_sq_add_im_sq z; have he : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
    refine Prod.ext (Subtype.ext (Complex.ext ?_ ?_)) (Prod.ext ?_ ?_)
    · change (sl2IwasawaCircle (mkSL2R _ _) : ℂ).re = (z : ℂ).re
      rw [sl2IwasawaCircle_re, sl2ColRadius_mkSL2R, sl2Entry_mkSL2R, sl2IwasawaMatrix_00]
      exact mul_div_cancel_right₀ _ he
    · change (sl2IwasawaCircle (mkSL2R _ _) : ℂ).im = (z : ℂ).im
      rw [sl2IwasawaCircle_im, sl2ColRadius_mkSL2R, sl2Entry_mkSL2R, sl2IwasawaMatrix_10]
      field_simp [he]
    · change Real.log (sl2ColRadius (mkSL2R _ _)) = s; rw [sl2ColRadius_mkSL2R, Real.log_exp]
    · change (sl2Entry 0 0 (mkSL2R _ _) * sl2Entry 0 1 (mkSL2R _ _) +
          sl2Entry 1 0 (mkSL2R _ _) * sl2Entry 1 1 (mkSL2R _ _)) / sl2ColRadius (mkSL2R _ _) = x
      rw [sl2ColRadius_mkSL2R, sl2Entry_mkSL2R, sl2Entry_mkSL2R, sl2Entry_mkSL2R, sl2Entry_mkSL2R,
        sl2IwasawaMatrix_00, sl2IwasawaMatrix_01, sl2IwasawaMatrix_10, sl2IwasawaMatrix_11]
      field_simp [he]; linear_combination x * hz
  right_inv g := by
    apply sl2R_ext
    change sl2IwasawaMatrix _ _ _ = ((g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)
    have hr_pos := sl2ColRadius_pos g; have hr : sl2ColRadius g ≠ 0 := hr_pos.ne'
    have hsq := sl2ColRadius_sq g
    have hd : sl2Entry 0 0 g * sl2Entry 1 1 g - sl2Entry 0 1 g * sl2Entry 1 0 g = 1 := by
      simpa [sl2Entry, Matrix.det_fin_two] using mem_sl2Subgroup_iff.mp g.2
    have hexp : Real.exp (Real.log (sl2ColRadius g)) = sl2ColRadius g := Real.exp_log hr_pos
    have hexp_neg : Real.exp (-Real.log (sl2ColRadius g)) = (sl2ColRadius g)⁻¹ := by
      rw [Real.exp_neg, hexp]
    ext i j; change sl2IwasawaMatrix _ _ _ i j = sl2Entry i j g
    revert i j; rw [Fin.forall_fin_two]
    simp only [Fin.forall_fin_two, sl2IwasawaMatrix_00, sl2IwasawaMatrix_01, sl2IwasawaMatrix_10,
      sl2IwasawaMatrix_11, sl2IwasawaCircle_re, sl2IwasawaCircle_im, hexp, hexp_neg]
    refine ⟨⟨div_mul_cancel₀ _ hr, ?_⟩, ⟨by field_simp [hr], ?_⟩⟩
    · field_simp [hr]; linear_combination -sl2Entry 0 1 g * hsq + sl2Entry 1 0 g * hd
    · field_simp [hr]; linear_combination -sl2Entry 1 1 g * hsq - sl2Entry 0 0 g * hd
  continuous_toFun := by
    have hre : Continuous fun p : Circle × ℝ × ℝ ↦ (p.1 : ℂ).re :=
      Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
    have him : Continuous fun p : Circle × ℝ × ℝ ↦ (p.1 : ℂ).im :=
      Complex.continuous_im.comp (continuous_subtype_val.comp continuous_fst)
    have hs : Continuous fun p : Circle × ℝ × ℝ ↦ p.2.1 := continuous_fst.comp continuous_snd
    have hx : Continuous fun p : Circle × ℝ × ℝ ↦ p.2.2 := continuous_snd.comp continuous_snd
    have hM : Continuous fun p : Circle × ℝ × ℝ ↦ sl2IwasawaMatrix p.1 p.2.1 p.2.2 :=
      continuous_matrix_linfty <| Fin.forall_fin_two.mpr
        ⟨Fin.forall_fin_two.mpr ⟨hre.mul (Real.continuous_exp.comp hs),
          (hre.mul hx).add (him.mul (Real.continuous_exp.comp hs.neg))⟩,
        Fin.forall_fin_two.mpr ⟨him.neg.mul (Real.continuous_exp.comp hs),
          (him.neg.mul hx).add (hre.mul (Real.continuous_exp.comp hs.neg))⟩⟩
    have hAdj : Continuous fun p : Circle × ℝ × ℝ ↦
        sl2AdjMatrix (sl2IwasawaMatrix p.1 p.2.1 p.2.2) :=
      continuous_matrix_linfty <| Fin.forall_fin_two.mpr
        ⟨Fin.forall_fin_two.mpr ⟨hM.matrix_elem 1 1, (hM.matrix_elem 0 1).neg⟩,
        Fin.forall_fin_two.mpr ⟨(hM.matrix_elem 1 0).neg, hM.matrix_elem 0 0⟩⟩
    exact Continuous.subtype_mk (Units.continuous_iff.mpr ⟨hM, hAdj⟩) _
  continuous_invFun := by
    have h00 := continuous_sl2Entry 0 0; have h01 := continuous_sl2Entry 0 1
    have h10 := continuous_sl2Entry 1 0; have h11 := continuous_sl2Entry 1 1
    have hrad : Continuous sl2ColRadius := Real.continuous_sqrt.comp ((h00.pow 2).add (h10.pow 2))
    have hne : ∀ g : SL2R, sl2ColRadius g ≠ 0 := fun g ↦ (sl2ColRadius_pos g).ne'
    have hcirc : Continuous sl2IwasawaCircle :=
      Continuous.subtype_mk ((Complex.continuous_ofReal.comp (h00.div hrad hne)).add
        ((Complex.continuous_ofReal.comp (h10.neg.div hrad hne)).mul continuous_const)) _
    exact hcirc.prodMk ((hrad.log hne).prodMk (((h00.mul h01).add (h10.mul h11)).div hrad hne))

/-- Path-connectedness of `SL2R`, transported from `Circle × ℝ × ℝ` via `sl2IwasawaHomeomorph`. -/
instance instPathConnectedSpaceSL2R : PathConnectedSpace SL2R :=
  sl2IwasawaHomeomorph.surjective.pathConnectedSpace sl2IwasawaHomeomorph.continuous
/-- Connectedness of `SL2R`. -/
instance instConnectedSpaceSL2R : ConnectedSpace SL2R := inferInstance
/-- Connectedness of `SL2UniversalCover`. -/
instance instConnectedSpaceSL2UniversalCover : ConnectedSpace SL2UniversalCover := inferInstance

private def sl2ToCircle : C(SL2R, Circle) :=
  ContinuousMap.fst.comp ⟨sl2IwasawaHomeomorph.symm, sl2IwasawaHomeomorph.symm.continuous⟩
private def fstProdSubsingletonMulEquiv {A B : Type*} [Group A] [Group B] [Subsingleton B] :
    A × B ≃* A :=
  { toFun p := p.1, invFun a := (a, 1), right_inv _ := rfl, map_mul' _ _ := rfl
    left_inv p := Prod.ext rfl (Subsingleton.elim 1 p.2) }

/-- Isomorphism between `FundamentalGroup SL2R 1` and `Multiplicative ℤ`. -/
def sl2FundamentalGroupMulEquivInt : FundamentalGroup SL2R 1 ≃* Multiplicative ℤ :=
  let x₀ := sl2IwasawaHomeomorph.symm (1 : SL2R)
  ((FundamentalGroup.homeomorphMulEquiv sl2IwasawaHomeomorph.symm (1 : SL2R)).trans
    ((_root_.FundamentalGroup.prodMulEquiv x₀.1 x₀.2).trans fstProdSubsingletonMulEquiv)).trans
      (Circle.fundamentalGroupMulEquiv x₀.1)

private lemma injective_map_sl2ToCircle :
    Function.Injective (FundamentalGroup.map sl2ToCircle (1 : SL2R)) := by
  let x₀ := sl2IwasawaHomeomorph.symm (1 : SL2R)
  let e : FundamentalGroup SL2R 1 ≃* FundamentalGroup Circle x₀.1 :=
    (FundamentalGroup.homeomorphMulEquiv sl2IwasawaHomeomorph.symm (1 : SL2R)).trans
      ((_root_.FundamentalGroup.prodMulEquiv x₀.1 x₀.2).trans fstProdSubsingletonMulEquiv)
  have heq : ∀ γ : FundamentalGroup SL2R 1,
      FundamentalGroup.map sl2ToCircle (1 : SL2R) γ = e γ := fun γ ↦ by
    have he : e γ = FundamentalGroup.map ContinuousMap.fst x₀
        (FundamentalGroup.mapOfEq
          ⟨sl2IwasawaHomeomorph.symm, sl2IwasawaHomeomorph.symm.continuous⟩ rfl γ) := by
      dsimp only [e]
      rw [MulEquiv.trans_apply, MulEquiv.trans_apply, FundamentalGroup.homeomorphMulEquiv_apply,
        _root_.FundamentalGroup.prodMulEquiv_apply]
      rfl
    rw [he, FundamentalGroup.mapOfEq_rfl]
    exact DFunLike.congr_fun (FundamentalGroup.map_comp ContinuousMap.fst
      ⟨sl2IwasawaHomeomorph.symm, sl2IwasawaHomeomorph.symm.continuous⟩ 1) γ
  exact fun γ₁ γ₂ hγ ↦ e.injective ((heq γ₁).symm.trans (hγ.trans (heq γ₂)))

/-! ### 5. Generator of $\ker(\mathrm{projHom})$ and the real linearizer of `SL2UniversalCover` -/

private def rotMatrixJ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![-1, 0]]
private lemma rotMatrixJ_mem_sl : rotMatrixJ ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ := by
  change rotMatrixJ.trace = 0; simp [rotMatrixJ, Matrix.trace_fin_two]

private def complexToMat2AlgHom : ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  { toFun z := Matrix.of ![![z.re, z.im], ![-z.im, z.re]]
    map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
    map_mul' z w := by
      ext i j; revert i j
      simp only [Complex.mul_re, Complex.mul_im, neg_add_rev, of_apply, cons_val',
        cons_val_fin_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, cons_val_zero,
        cons_val_one, Fin.forall_fin_two, mul_neg, and_true, neg_mul, true_and]
      exact ⟨by ring, by ring⟩
    map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
    map_add' z w := by ext i j; revert i j; simp [Fin.forall_fin_two, add_comm]
    commutes' r := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one] }

private lemma exp_smul_rotMatrixJ (θ : ℝ) :
    NormedSpace.exp (θ • rotMatrixJ) =
      Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]] := by
  have hI : complexToMat2AlgHom (θ • Complex.I) = θ • rotMatrixJ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [complexToMat2AlgHom, rotMatrixJ]
  rw [← hI, ← NormedSpace.map_exp complexToMat2AlgHom
    complexToMat2AlgHom.toLinearMap.continuous_of_finiteDimensional (θ • Complex.I),
    ← Complex.exp_eq_exp_ℂ, Complex.real_smul, Complex.exp_ofReal_mul_I]
  ext i j; fin_cases i <;> fin_cases j <;>
    dsimp only [complexToMat2AlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

private def sl2SubalgebraEquiv :
    TauCeti.Lie.lieSubalgebraOfSubgroup
      (I := modelWithCornersSelf ℝ (Matrix (Fin 2) (Fin 2) ℝ)) sl2Subgroup ≃ₗ⁅ℝ⁆
      LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  let e := TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin 2) (Fin 2) ℝ)
  have hmem : ∀ X, X ∈ TauCeti.Lie.lieSubalgebraOfSubgroup
      (I := modelWithCornersSelf ℝ (Matrix (Fin 2) (Fin 2) ℝ)) sl2Subgroup ↔
      e X ∈ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ := fun X ↦ by
    have h := TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff_mem_sl
      (n := Fin 2) (𝕂 := ℝ) (e X)
    unfold sl2Subgroup; rwa [e.symm_apply_apply] at h
  { toFun X := ⟨e X.1, (hmem X.1).mp X.2⟩
    invFun A := ⟨e.symm A.1, (hmem (e.symm A.1)).mpr (by rw [e.apply_symm_apply]; exact A.2)⟩
    left_inv X := Subtype.ext (e.symm_apply_apply X.1)
    right_inv A := Subtype.ext (e.apply_symm_apply A.1)
    map_add' X Y := Subtype.ext (map_add e X.1 Y.1)
    map_smul' c X := Subtype.ext (map_smul e c X.1), map_lie' := Subtype.ext (e.map_lie _ _) }

/-- Canonical Lie algebra isomorphism between `LeftInvariantDerivation 𝓘(ℝ, SL2ModelSpace) SL2R`
and `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`. -/
def sl2LieEquiv : LeftInvariantDerivation 𝓘(ℝ, SL2ModelSpace) SL2R ≃ₗ⁅ℝ⁆
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  sl2EmbeddedData.lieEquivLieSubalgebraOfSubgroup.trans sl2SubalgebraEquiv

private def sl2CoverLieEquiv :
    LeftInvariantDerivation 𝓘(ℝ, SL2ModelSpace) SL2UniversalCover ≃ₗ⁅ℝ⁆
      LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
  (TauCeti.UniversalCover.lieEquivProjHom 𝓘(ℝ, SL2ModelSpace) SL2R).trans sl2LieEquiv
private def coverGenJ : LeftInvariantDerivation 𝓘(ℝ, SL2ModelSpace) SL2UniversalCover :=
  sl2CoverLieEquiv.symm ⟨rotMatrixJ, rotMatrixJ_mem_sl⟩
private def coverCenterGenerator : SL2UniversalCover := lieExp ((2 * Real.pi) • coverGenJ)

private lemma coe_proj_lieExp_smul_coverGenJ (θ : ℝ) :
    (((TauCeti.UniversalCover.projHom (lieExp (θ • coverGenJ)) : SL2R) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![Real.cos θ, Real.sin θ], ![-Real.sin θ, Real.cos θ]] := by
  let q := (TauCeti.UniversalCover.projHom : SL2UniversalCover →ₜ* SL2R).toContMDiffMonoidMorphism
    𝓘(ℝ, SL2ModelSpace) 𝓘(ℝ, SL2ModelSpace)
  have hlie : lieMap q (θ • coverGenJ) =
      θ • sl2LieEquiv.symm ⟨rotMatrixJ, rotMatrixJ_mem_sl⟩ := by
    rw [map_smul]; congr 1
    exact TauCeti.UniversalCover.lieMap_projHom_lieEquivProjHom_symm_apply
      (sl2LieEquiv.symm ⟨rotMatrixJ, rotMatrixJ_mem_sl⟩)
  have hproj : TauCeti.UniversalCover.projHom (lieExp (θ • coverGenJ)) =
      lieExp (θ • sl2LieEquiv.symm ⟨rotMatrixJ, rotMatrixJ_mem_sl⟩) := by
    simpa only [q, ContinuousMonoidHom.coe_toContMDiffMonoidMorphism] using
      (map_lieExp q (θ • coverGenJ)).trans (congrArg lieExp hlie)
  have hsub := sl2EmbeddedData.coe_lieExp_smul
    (sl2LieEquiv.symm ⟨rotMatrixJ, rotMatrixJ_mem_sl⟩) θ
  rw [sl2EmbeddedData.subtypeVal_apply] at hsub
  have h2 : TauCeti.Lie.unitsLieAlgebraLieEquiv
      (sl2EmbeddedData.lieEquivLieSubalgebraOfSubgroup
        (sl2LieEquiv.symm ⟨rotMatrixJ, rotMatrixJ_mem_sl⟩) : LeftInvariantDerivation _ _) =
      rotMatrixJ :=
    congrArg Subtype.val (sl2LieEquiv.apply_symm_apply ⟨rotMatrixJ, rotMatrixJ_mem_sl⟩)
  rw [TauCeti.Lie.EmbeddedLieSubgroupData.lieEquivLieSubalgebraOfSubgroup_apply,
    TauCeti.Lie.unitsLieAlgebraLieEquiv_apply] at h2
  rw [hproj, hsub, h2, exp_smul_rotMatrixJ]

private lemma proj_lieExp_smul_coverGenJ_eq_iwasawa (θ : ℝ) :
    TauCeti.UniversalCover.projHom (lieExp (θ • coverGenJ)) =
      sl2IwasawaHomeomorph (Circle.exp θ, (0, 0)) := by
  apply sl2R_ext; rw [coe_proj_lieExp_smul_coverGenJ]
  change _ = sl2IwasawaMatrix (Circle.exp θ) 0 0; ext i j; revert i j; simp [Fin.forall_fin_two]

private lemma zpowers_coverCenterGenerator_eq_ker :
    Subgroup.zpowers coverCenterGenerator =
      (TauCeti.UniversalCover.projHom (G := SL2R)).toMonoidHom.ker := by
  open scoped unitInterval in
  have h0_eq : sl2IwasawaHomeomorph (1, (0, 0)) = 1 := by
    simpa [zero_smul, lieExp_zero] using (proj_lieExp_smul_coverGenJ_eq_iwasawa 0).symm
  let γLoop : Path (1 : SL2R) 1 :=
    { toFun t := sl2IwasawaHomeomorph (Circle.exp (2 * Real.pi * (t : ℝ)), (0, 0))
      continuous_toFun := sl2IwasawaHomeomorph.continuous.comp ((Circle.exp.continuous.comp
        (continuous_const.mul continuous_subtype_val)).prodMk continuous_const)
      source' := by simpa using h0_eq, target' := by simpa [Circle.exp_two_pi] using h0_eq }
  have hg_proj : ∀ t : I, (oneParameterSubgroup ((2 * Real.pi) • coverGenJ)
      (Multiplicative.ofAdd (t : ℝ))).proj = γLoop t := fun t ↦ by
    rw [← TauCeti.UniversalCover.coe_projHom]
    change TauCeti.UniversalCover.projHom (oneParameterSubgroup _ _) = _
    rw [oneParameterSubgroup_apply, smul_smul, mul_comm (t : ℝ) (2 * Real.pi)]
    exact proj_lieExp_smul_coverGenJ_eq_iwasawa (2 * Real.pi * (t : ℝ))
  have hg1 : coverCenterGenerator =
      TauCeti.UniversalCover.mk 1 (Path.Homotopic.Quotient.mk γLoop) := by
    simpa [coverCenterGenerator, TauCeti.UniversalCover.ofBasedPath_ofPath] using
      TauCeti.UniversalCover.apply_one_eq_ofBasedPath
        (hg := (oneParameterSubgroup ((2 * Real.pi) • coverGenJ)).continuous.comp
          (Continuous.comp continuous_ofAdd continuous_subtype_val))
        (BasedPath.ofPath γLoop) hg_proj (by
          change oneParameterSubgroup ((2 * Real.pi) • coverGenJ)
            (Multiplicative.ofAdd (0 : ℝ)) = _
          rw [oneParameterSubgroup_apply, zero_smul, lieExp_zero,
            TauCeti.UniversalCover.one_eq_ofBasedPath_refl])
  let K := (TauCeti.UniversalCover.projHom (G := SL2R)).toMonoidHom.ker
  let z₀ : K := TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup.symm
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γLoop))
  have hz₀_val : (z₀ : SL2UniversalCover) = coverCenterGenerator :=
    (TauCeti.UniversalCover.coe_kerProjHomEquivFundamentalGroup_symm_apply _).trans hg1.symm
  have hdeg : Circle.degree (γLoop.map sl2ToCircle.continuous) = 1 := by
    rw [Circle.degree_congr (γLoop.map sl2ToCircle.continuous) Circle.expLoop]
    · exact Circle.degree_expLoop
    · intro t; change (sl2IwasawaHomeomorph.symm (sl2IwasawaHomeomorph _)).1 = Circle.expLoop t
      rw [Homeomorph.symm_apply_apply]; simp
  have hzpow_fg := Circle.zpowers_fromPath_eq_top_of_degree_map_eq_one injective_map_sl2ToCircle
    hdeg
  refine le_antisymm (Subgroup.zpowers_le.mpr (hz₀_val ▸ z₀.2)) fun x hx ↦ ?_
  rcases Subgroup.mem_zpowers_iff.mp (hzpow_fg.symm ▸ Subgroup.mem_top
    (x := TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup (⟨x, hx⟩ : K))) with ⟨k, hk⟩
  have hy_z₀ : (⟨x, hx⟩ : K) = z₀ ^ k :=
    TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup.injective
      (by rw [map_zpow]; simpa [z₀] using hk.symm)
  exact (show x = coverCenterGenerator ^ k by simpa [hz₀_val] using congrArg Subtype.val hy_z₀) ▸
    zpow_mem (Subgroup.mem_zpowers coverCenterGenerator) k

private def endRealToMatrixAlgEquiv (n : ℕ) :
    ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) ≃ₐ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  { toFun T := LinearMap.toMatrix' T.toLinearMap, right_inv M := LinearMap.toMatrix'_toLin' M
    invFun M := (Matrix.toLin' M).toContinuousLinearMap
    left_inv T := by
      ext v i; change (Matrix.toLin' (LinearMap.toMatrix' T.toLinearMap)) v i = T v i
      rw [Matrix.toLin'_toMatrix']; rfl
    map_mul' T₁ T₂ := LinearMap.toMatrix'_comp T₁.toLinearMap T₂.toLinearMap
    map_add' T₁ T₂ := map_add LinearMap.toMatrix' T₁.toLinearMap T₂.toLinearMap
    commutes' r := by
      ext i j; by_cases hij : i = j <;> simp [Algebra.algebraMap_eq_smul_one, hij] }

private lemma ker_projHom_le_realLinearizer :
    (TauCeti.UniversalCover.projHom (G := SL2R)).toMonoidHom.ker ≤
      realLinearizer SL2ModelSpace SL2UniversalCover := by
  rw [← zpowers_coverCenterGenerator_eq_ker, Subgroup.zpowers_le, mem_realLinearizer_iff]
  intro n ρ hρ
  let EndR := (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)
  let ρSmooth :
      ContMDiffMonoidMorphism 𝓘(ℝ, SL2ModelSpace) 𝓘(ℝ, EndR) ∞ SL2UniversalCover EndRˣ :=
    ⟨ρ, ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val hρ⟩
  have hexp_map : ρ coverCenterGenerator =
      TauCeti.expUnit (unitsLieAlgebraEquiv (lieMap ρSmooth ((2 * Real.pi) • coverGenJ))) := by
    change ρSmooth coverCenterGenerator = _
    unfold coverCenterGenerator; rw [map_lieExp ρSmooth, lieExp_eq_expUnit]
  let eAlg := endRealToMatrixAlgEquiv n
  let dρMat : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ :=
    ((eAlg.toLieEquiv.toLieHom.comp
      (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := EndR)).toLieHom).comp
        (lieMap ρSmooth)).comp sl2CoverLieEquiv.symm.toLieHom
  let J_sl : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ := ⟨rotMatrixJ, rotMatrixJ_mem_sl⟩
  let H_sl : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
    ⟨Matrix.of ![![1, 0], ![0, -1]], by
      change (Matrix.of ![![(1 : ℝ), 0], ![0, -1]]).trace = 0; simp⟩
  let S_sl : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
    ⟨Matrix.of ![![0, 1], ![1, 0]], by
      change (Matrix.of ![![(0 : ℝ), 1], ![1, 0]]).trace = 0; simp⟩
  have hJH : ⁅J_sl, H_sl⁆ = -((2 : ℕ) • S_sl) := Subtype.ext <| by
    ext i j; revert i j
    simp only [rotMatrixJ, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
      cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons, zero_smul, tail_cons,
      one_smul, empty_vecMul, add_zero, zero_add, Matrix.symm_of, neg_smul, neg_cons, neg_zero,
      neg_empty, empty_mul, coe_rowEquiv, row_of, neg_neg, Matrix.sub_apply, of_apply, cons_val',
      cons_val_fin_one, SetLike.mk_smul_of_tower_mk, smul_of, smul_cons, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one, smul_empty, NegMemClass.coe_neg, Matrix.neg_apply,
      Fin.forall_fin_two, Fin.isValue, cons_val_zero, cons_val_one, sub_self, J_sl, H_sl, S_sl]
    norm_num
  have hJS : ⁅J_sl, S_sl⁆ = (2 : ℕ) • H_sl := Subtype.ext <| by
    ext i j; revert i j
    simp only [rotMatrixJ, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
      cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons, zero_smul, tail_cons,
      one_smul, empty_vecMul, add_zero, zero_add, Matrix.symm_of, neg_smul, neg_cons, neg_zero,
      neg_empty, empty_mul, coe_rowEquiv, row_of, Matrix.sub_apply, of_apply, cons_val',
      cons_val_fin_one, SetLike.mk_smul_of_tower_mk, smul_of, smul_cons, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one, smul_empty, smul_neg, Fin.forall_fin_two, Fin.isValue,
      cons_val_zero, cons_val_one, sub_neg_eq_add, sub_self, J_sl, S_sl, H_sl]
    norm_num
  have hHS : ⁅H_sl, S_sl⁆ = (2 : ℕ) • J_sl := Subtype.ext <| by
    ext i j; revert i j
    simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, cons_mul,
      Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons, head_cons, one_smul, tail_cons, zero_smul,
      empty_vecMul, add_zero, Matrix.symm_of, neg_smul, neg_cons, neg_zero, neg_empty, zero_add,
      empty_mul, coe_rowEquiv, row_of, Matrix.sub_apply, of_apply, cons_val', cons_val_fin_one,
      rotMatrixJ, SetLike.mk_smul_of_tower_mk, smul_of, smul_cons, nsmul_eq_mul, Nat.cast_ofNat,
      mul_one, smul_empty, smul_neg, Fin.forall_fin_two, Fin.isValue, cons_val_zero, cons_val_one,
      sub_self, sub_neg_eq_add, H_sl, S_sl, J_sl]
    norm_num
  have hexp_mat : NormedSpace.exp ((2 * Real.pi) • dρMat J_sl) = 1 :=
    exp_two_pi_smul_eq_one_of_sl2_commutators (dρMat J_sl) (dρMat H_sl) (dρMat S_sl)
      (by simpa using congrArg dρMat hJH) (by simpa using congrArg dρMat hJS)
      (by simpa using congrArg dρMat hHS)
  have harg : eAlg.toAlgHom (unitsLieAlgebraEquiv (lieMap ρSmooth ((2 * Real.pi) • coverGenJ))) =
      (2 * Real.pi) • dρMat J_sl := by
    rw [map_smul, map_smul, map_smul]; congr 1
    simp only [dρMat, coverGenJ, LieHom.comp_apply, LieEquiv.coe_toLieHom,
      TauCeti.Lie.unitsLieAlgebraLieEquiv_apply, AlgEquiv.toLieEquiv_apply]; rfl
  apply Units.ext; rw [hexp_map, TauCeti.expUnit_coe, Units.val_one]; apply eAlg.injective
  change eAlg.toAlgHom (NormedSpace.exp
    (unitsLieAlgebraEquiv (lieMap ρSmooth ((2 * Real.pi) • coverGenJ)))) = eAlg.toAlgHom 1
  rw [NormedSpace.map_exp eAlg.toAlgHom eAlg.toAlgHom.toLinearMap.continuous_of_finiteDimensional,
    harg, hexp_mat, map_one]

private lemma realLinearizer_le_ker_projHom :
    realLinearizer SL2ModelSpace SL2UniversalCover ≤
      (TauCeti.UniversalCover.projHom (G := SL2R)).toMonoidHom.ker := by
  intro g hg
  let End2 := (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)
  let mat2ToEnd := (endRealToMatrixAlgEquiv 2).symm
  let eUnits : GL (Fin 2) ℝ ≃* End2ˣ := Units.mapEquiv mat2ToEnd.toMulEquiv
  let ρ : SL2UniversalCover →* End2ˣ := (eUnits.toMonoidHom.comp sl2Subgroup.subtype).comp
    (TauCeti.UniversalCover.projHom (G := SL2R)).toMonoidHom
  let matCLM : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] End2 := mat2ToEnd.toLinearMap.toContinuousLinearMap
  have hρ_smooth : ContMDiff 𝓘(ℝ, SL2ModelSpace) 𝓘(ℝ, End2) ∞ (fun x ↦ (ρ x : End2)) :=
    (show (fun x : SL2UniversalCover ↦ (ρ x : End2)) =
      matCLM ∘ (fun x : SL2R ↦ ((x : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) ∘
        TauCeti.UniversalCover.projHom (G := SL2R) by ext x v i; rfl) ▸
      matCLM.contDiff.contMDiff.comp ((Units.contMDiff_val.comp
        sl2EmbeddedData.contMDiff_subtypeVal).comp
          (TauCeti.UniversalCover.coe_projHom (G := SL2R) ▸
            TauCeti.UniversalCover.contMDiff_proj (1 : SL2R)))
  exact MonoidHom.mem_ker.mpr (Subtype.ext (eUnits.injective (by
    simpa [ρ] using
      (mem_realLinearizer_iff SL2ModelSpace SL2UniversalCover).mp hg 2 ρ hρ_smooth)))

/-- The real linearizer of `SL2UniversalCover` equals the kernel of the universal covering
projection `SL2UniversalCover → SL2R`. -/
theorem realLinearizer_sl2UniversalCover_eq_ker :
    realLinearizer SL2ModelSpace SL2UniversalCover =
      (TauCeti.UniversalCover.projHom (G := SL2R)).toMonoidHom.ker :=
  le_antisymm realLinearizer_le_ker_projHom ker_projHom_le_realLinearizer

/-- Explicit multiplicative isomorphism between the real linearizer of `SL2UniversalCover` and
`Multiplicative ℤ` (i.e. `(ℤ, +)`). -/
def realLinearizerSL2UniversalCoverMulEquivInt :
    realLinearizer SL2ModelSpace SL2UniversalCover ≃* Multiplicative ℤ :=
  ((MulEquiv.subgroupCongr realLinearizer_sl2UniversalCover_eq_ker).trans
    TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup).trans sl2FundamentalGroupMulEquivInt

/-- The real linearizer of the universal covering group of $\mathrm{SL}(2, \mathbb{R})$ is
isomorphic to $\mathbb{Z}$ (`main.tex`, Remark 7, lines 150--153).
-/
theorem realLinearizer_sl2UniversalCover_mulEquiv_int :
    Nonempty (realLinearizer SL2ModelSpace SL2UniversalCover ≃* Multiplicative ℤ) :=
  ⟨realLinearizerSL2UniversalCoverMulEquivInt⟩

/-- The real linearizer of the connected real Lie group `SL2UniversalCover` is disconnected
(`main.tex`, Remark 7, lines 150--153). -/
theorem not_isConnected_realLinearizer_sl2UniversalCover :
    ¬ IsConnected (realLinearizer SL2ModelSpace SL2UniversalCover : Set SL2UniversalCover) := by
  rw [realLinearizer_sl2UniversalCover_eq_ker, isConnected_iff_connectedSpace]; intro hconn
  let K := (TauCeti.UniversalCover.projHom (G := SL2R)).toMonoidHom.ker
  have : ConnectedSpace K := hconn
  have : DiscreteTopology K := TauCeti.UniversalCover.discreteTopology_ker_projHom
  let e : K ≃* Multiplicative ℤ :=
    TauCeti.UniversalCover.kerProjHomEquivFundamentalGroup.trans sl2FundamentalGroupMulEquivInt
  have hconst : e (e.symm (Multiplicative.ofAdd 0)) = e (e.symm (Multiplicative.ofAdd 1)) :=
    isPreconnected_univ.constant (Y := Multiplicative ℤ)
      (continuous_of_discreteTopology (f := e)).continuousOn trivial trivial
  rw [e.apply_symm_apply, e.apply_symm_apply] at hconst
  exact zero_ne_one (Multiplicative.ofAdd.injective hconst)

/-- There exists a connected finite-dimensional real Lie group whose real linearizer is not
connected (`main.tex`, Remark 7, lines 150--153). -/
theorem exists_connected_realLieGroup_not_isConnected_realLinearizer :
    ∃ (E G : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : FiniteDimensional ℝ E)
      (_ : TopologicalSpace G) (_ : ChartedSpace E G) (_ : Group G) (_ : LieGroup 𝓘(ℝ, E) ∞ G),
      ConnectedSpace G ∧ ¬ IsConnected (realLinearizer E G : Set G) :=
  ⟨SL2ModelSpace, SL2UniversalCover, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    not_isConnected_realLinearizer_sl2UniversalCover⟩

end

end Papers.arxiv_2203_04145
