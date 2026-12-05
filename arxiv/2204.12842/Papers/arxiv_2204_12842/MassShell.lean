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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RepresentationTheory.Continuous.Basic
public import Papers.arxiv_2204_12842.CliffordAlgebra
public import Papers.arxiv_2204_12842.CliffordSpinors
public import Papers.arxiv_2204_12842.ConjugateSpace
public import Papers.arxiv_2204_12842.MomentumSpace
public import Papers.arxiv_2204_12842.SymplecticForm
public import Papers.arxiv_2204_12842.WorldMetric
public import TauCeti.Geometry.Manifold.Instances.SpecialLinearGroup
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.SpecialUnitary
public import TauCeti.RepresentationTheory.Continuous.Character
public import TauCeti.RepresentationTheory.SU2.Basic

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.Module.Equiv.Basic
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-!
# Mass Shell $X_m$, Lorentz Boost Section, and the Spin-$1/2$ Representation

Formalization of Section 2.2 (`\label{Cliff}` and `V ↪ S ⊗ S̄`, lines 695--758) and Section 3.1
(lines 761--866 and 929--947) of Roger Plymen, "$2$-Spinors via Linear Algebra"
(`arXiv:2204.12842v1`).

## Source correspondence
- `main.tex` lines 695--758, 761--866, and 929--947.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct Matrix MatrixGroups Manifold ContDiff
namespace Papers.arxiv_2204_12842
open ConjugateSpace

/-! ### 1. Clifford equivariance on $\mathbb{P}^4$ and commutative diagram -/
section CliffordEquivariance
variable {S : Type*} [AddCommGroup S] [Module ℂ S]
/-- $V \hookrightarrow S \otimes_\mathbb{C} \overline{S}$ commutes with `worldRep` and
`spinorTensorRep` (`main.tex` lines 750--758). -/
theorem worldSubspace_subtype_comm_worldRep (A : SpecialLinearS S) :
    (spinorTensorRep S A : S ⊗[ℂ] ConjugateSpace S →ₗ[ℂ] _).restrictScalars ℝ ∘ₗ
        (worldSubspace S).subtype =
      (worldSubspace S).subtype ∘ₗ (worldRep S A : worldSubspace S →ₗ[ℝ] _) := by
  ext v; exact (coe_worldRep_smul A v).symm
/-- $V \hookrightarrow S \otimes_\mathbb{C} \overline{S}$ commutes with `sl2WorldRep` and
`sl2TensorRep`. -/
theorem worldSubspace_subtype_comm_sl2WorldRep (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    (sl2TensorRep e M : S ⊗[ℂ] ConjugateSpace S →ₗ[ℂ] _).restrictScalars ℝ ∘ₗ
        (worldSubspace S).subtype =
      (worldSubspace S).subtype ∘ₗ (sl2WorldRep e M : worldSubspace S →ₗ[ℝ] _) := by
  simpa only [sl2TensorRep_apply, sl2WorldRep_apply] using
    worldSubspace_subtype_comm_worldRep (sl2EquivSpecialLinearS e M)
variable [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
/-- Equivariance $\phi(\pi(A) p) = \tau(A) \phi(p) \tau(A^{-1})$ on $\mathbb{P}^4$ (`L695`). -/
theorem momentumCliffordMap_momentumRep (hS : Module.finrank ℂ S = 2)
    (φ : (⋀[ℂ]^2 S) ≃ₗ[ℂ] ℂ) (A : SpecialLinearS S) (p : MomentumSpace S) :
    momentumCliffordMap hS φ (momentumRep hS A • p) =
      (diracSpinorRep S A : Module.End ℂ (DiracSpinorSpace S)) * momentumCliffordMap hS φ p *
        (diracSpinorRep S A⁻¹ : Module.End ℂ (DiracSpinorSpace S)) := by
  let E := worldToMomentumEquiv hS φ
  rw [momentumCliffordMap_apply, momentumCliffordMap_apply,
    show E.symm (momentumRep hS A • p) = worldRep S A • E.symm p from E.injective <| by
      rw [worldToMomentumEquiv_worldRep, E.apply_symm_apply, E.apply_symm_apply],
    coe_worldRep_smul]
  exact cliffordMapComplex_spinorTensorRep hS φ A _
/-- Equivariance of $\phi$ on $\mathbb{P}^4$ under $\mathrm{SL}_2(\mathbb{C})$. -/
theorem momentumCliffordMap_sl2MomentumRep (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : MomentumSpace S) :
    momentumCliffordMap (finrank_eq_two_of_basis e) (basisSymplecticIso e)
        (sl2MomentumRep e M • p) =
      (sl2DiracRep e M : Module.End ℂ (DiracSpinorSpace S)) *
        momentumCliffordMap (finrank_eq_two_of_basis e) (basisSymplecticIso e) p *
        (sl2DiracRep e M⁻¹ : Module.End ℂ (DiracSpinorSpace S)) := by
  simpa only [sl2MomentumRep_apply, sl2DiracRep_apply, map_inv] using
    momentumCliffordMap_momentumRep (finrank_eq_two_of_basis e) (basisSymplecticIso e)
      (sl2EquivSpecialLinearS e M) p
/-- $\mathrm{SL}_2(\mathbb{C})$ preserves the Lorentz quadratic form $Q$ on $\mathbb{P}^4$. -/
theorem momentumQuadraticForm_sl2MomentumRep (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : MomentumSpace S) :
    momentumQuadraticForm (finrank_eq_two_of_basis e) (basisSymplecticIso e)
        (sl2MomentumRep e M • p) =
      momentumQuadraticForm (finrank_eq_two_of_basis e) (basisSymplecticIso e) p := by
  rw [sl2MomentumRep_apply]
  exact momentumQuadraticForm_momentumRep _ (basisSymplecticIso e) (sl2EquivSpecialLinearS e M) p
end CliffordEquivariance

/-! ### 2. Hermitian $2 \times 2$ matrix model and $\mathrm{SL}_2(\mathbb{C})$ action -/
section HermitianCoords
/-- The $2 \times 2$ Hermitian matrix for $(p_0, p_1, p_2, p_3)$ (`main.tex` L474-480, 761-771). -/
noncomputable def coordsToHermitian (p : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of
  ![![((p 0 + p 3 : ℝ) : ℂ) / Real.sqrt 2, ((p 1 : ℂ) + Complex.I * p 2) / Real.sqrt 2],
    ![((p 1 : ℂ) - Complex.I * p 2) / Real.sqrt 2, ((p 0 - p 3 : ℝ) : ℂ) / Real.sqrt 2]]
@[simp] theorem coordsToHermitian_conjTranspose (p : Fin 4 → ℝ) :
    (coordsToHermitian p)ᴴ = coordsToHermitian p := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [coordsToHermitian, Matrix.conjTranspose_apply, div_eq_mul_inv, sub_eq_add_neg]
theorem coordsToHermitian_det (p : Fin 4 → ℝ) :
    (coordsToHermitian p).det = (((p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2) / 2 : ℝ) : ℂ) := by
  rw [Matrix.det_fin_two]; simp only [coordsToHermitian, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [Complex.ofReal_ne_zero.mpr (by positivity : Real.sqrt 2 ≠ 0)]; push_cast; ring_nf
  rw [show (Real.sqrt 2 : ℂ) ^ 2 = 2 by exact_mod_cast Real.sq_sqrt (by norm_num), Complex.I_sq]
  ring
theorem coordsToHermitian_trace (p : Fin 4 → ℝ) :
    (coordsToHermitian p).trace = ((Real.sqrt 2 * p 0 : ℝ) : ℂ) := by
  rw [Matrix.trace_fin_two]; simp only [coordsToHermitian, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  field_simp [Complex.ofReal_ne_zero.mpr (by positivity : Real.sqrt 2 ≠ 0)]; push_cast; ring_nf
  rw [show (Real.sqrt 2 : ℂ) ^ 2 = 2 by exact_mod_cast Real.sq_sqrt (by norm_num)]
/-- Inverse coordinate extraction from $2 \times 2$ complex matrices to $\mathbb{R}^4$. -/
noncomputable def hermitianToCoordsLM : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 4 → ℝ) where
  toFun H
    | 0 => (H 0 0 + H 1 1).re / Real.sqrt 2 | 1 => (H 0 1 + H 1 0).re / Real.sqrt 2
    | 2 => (H 0 1 - H 1 0).im / Real.sqrt 2 | 3 => (H 0 0 - H 1 1).re / Real.sqrt 2
  map_add' _ _ := by ext i; fin_cases i <;> simp [Matrix.add_apply, add_div] <;> ring
  map_smul' _ _ := by ext i; fin_cases i <;> simp [Matrix.smul_apply, Complex.real_smul] <;> ring
@[simp] theorem hermitianToCoordsLM_coordsToHermitian (p : Fin 4 → ℝ) :
    hermitianToCoordsLM (coordsToHermitian p) = p := by
  have hs2 : Real.sqrt 2 ≠ 0 := by positivity
  ext i; fin_cases i <;> simp [hermitianToCoordsLM, coordsToHermitian] <;>
    field_simp [hs2] <;> rw [Real.sq_sqrt (by norm_num)] <;> ring
theorem coordsToHermitian_injective : Function.Injective coordsToHermitian :=
  Function.LeftInverse.injective hermitianToCoordsLM_coordsToHermitian
/-- Expansion of any world vector $x \in V$ in $\{e_i \otimes \overline{e_j}\}$. -/
theorem worldSubspace_eq_sum_coordsToHermitian {S : Type*} [AddCommGroup S] [Module ℂ S]
    (e : Module.Basis (Fin 2) ℂ S) (x : worldSubspace S) :
    (x : S ⊗[ℂ] ConjugateSpace S) = ∑ i : Fin 2, ∑ j : Fin 2,
      coordsToHermitian (worldCoordsEquiv e x) i j • (e i ⊗ₜ[ℂ] toConj (e j)) := by
  have hx : x = ∑ μ : Fin 4, worldCoordsEquiv e x μ • worldBasis e μ := by
    simpa [worldCoordsEquiv_apply] using ((worldBasis e).sum_repr x).symm
  conv_lhs => rw [hx]; simp only [Submodule.coe_sum, Submodule.coe_smul,
    ← algebraMap_smul ℂ (worldCoordsEquiv e x _), Complex.coe_algebraMap, worldBasis_apply,
    coe_worldTetrad]
  rw [Fin.sum_univ_four]; simp only [worldTetradTensor_zero, worldTetradTensor_one,
    worldTetradTensor_two, worldTetradTensor_three, smul_smul, Fin.sum_univ_two, coordsToHermitian,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.ofReal_inv, div_eq_mul_inv, smul_add, smul_sub]; module
/-- $\mathrm{SL}_2(\mathbb{C})$ acts on world coordinates by $H \mapsto M H M^*$ (`L769`). -/
theorem coordsToHermitian_sl2WorldRep {S : Type*} [AddCommGroup S] [Module ℂ S]
    (e : Module.Basis (Fin 2) ℂ S) (M : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (x : worldSubspace S) : coordsToHermitian (worldCoordsEquiv e (sl2WorldRep e M • x)) =
      M.1 * coordsToHermitian (worldCoordsEquiv e x) * M.1ᴴ := by
  let b := e.tensorProduct (conjBasis e)
  have hb (i j : Fin 2) : b (i, j) = e i ⊗ₜ[ℂ] toConj (e j) := by simp [b, conjBasis_apply]
  have hact (j l : Fin 2) : sl2TensorRep e M • b (j, l) =
      ∑ i : Fin 2, ∑ k : Fin 2, (M.1 i j * starRingEnd ℂ (M.1 k l)) • b (i, k) := by
    rw [hb, sl2TensorRep_apply, spinorTensorRep_tmul_toConj, sl2EquivSpecialLinearS_apply_basis,
      sl2EquivSpecialLinearS_apply_basis]
    simp only [Fin.sum_univ_two, toConj_add, toConj_smul, TensorProduct.add_tmul,
      TensorProduct.tmul_add, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, hb]; module
  have heq : (∑ i : Fin 2, ∑ j : Fin 2, coordsToHermitian
      (worldCoordsEquiv e (sl2WorldRep e M • x)) i j • (e i ⊗ₜ[ℂ] toConj (e j))) =
      ∑ j : Fin 2, ∑ l : Fin 2, coordsToHermitian (worldCoordsEquiv e x) j l •
        (sl2TensorRep e M • (e j ⊗ₜ[ℂ] toConj (e l))) := by
    rw [← worldSubspace_eq_sum_coordsToHermitian, sl2WorldRep_apply, coe_worldRep_smul,
      ← sl2TensorRep_apply, worldSubspace_eq_sum_coordsToHermitian e x]; simp only [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      LinearEquiv.map_smul (sl2TensorRep e M).toLinearEquiv _ _
  simp_rw [← hb, hact] at heq
  ext i k; have h12 := congrArg (fun u ↦ b.repr u (i, k)) heq
  simp only [Fin.sum_univ_two, map_add, map_smul, Module.Basis.repr_self,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul] at h12
  fin_cases i <;> fin_cases k <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at h12 ⊢ <;>
    linear_combination h12
/-- $\mathrm{SL}_2(\mathbb{C})$ acts on momentum coordinates by $H \mapsto M H M^*$ (`L769`). -/
theorem coordsToHermitian_sl2MomentumRep {S : Type*} [AddCommGroup S] [Module ℂ S]
    [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
    [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
    (e : Module.Basis (Fin 2) ℂ S) (M : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (p : MomentumSpace S) : coordsToHermitian (momentumCoordsEquiv e (sl2MomentumRep e M • p)) =
      M.1 * coordsToHermitian (momentumCoordsEquiv e p) * M.1ᴴ := by
  obtain ⟨x, rfl⟩ :=
    (worldToMomentumEquiv (finrank_eq_two_of_basis e) (basisSymplecticIso e)).surjective p
  rw [sl2MomentumRep_apply, ← worldToMomentumEquiv_worldRep,
    momentumCoordsEquiv_worldToMomentumEquiv, momentumCoordsEquiv_worldToMomentumEquiv,
    ← sl2WorldRep_apply, coordsToHermitian_sl2WorldRep]
end HermitianCoords

/-! ### 3. Mass shell $X_m$, explicit Lorentz boost $L(p)$, and $\mathrm{SU}_2$ isotropy -/
section MassShellOrbit
variable {S : Type*} [AddCommGroup S] [Module ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
/-- Rest-frame momentum $p_0 = m v_0 \in \mathbb{P}^4$ (`main.tex` lines 763--766). -/
noncomputable def massShellBasepoint (m : ℝ) (e : Module.Basis (Fin 2) ℂ S) : MomentumSpace S :=
  m • momentumBasis e 0
theorem massShellBasepoint_def (m : ℝ) (e : Module.Basis (Fin 2) ℂ S) :
    massShellBasepoint m e = m • momentumBasis e 0 := by rfl
@[simp] theorem momentumCoordsEquiv_massShellBasepoint (m : ℝ) (e : Module.Basis (Fin 2) ℂ S) :
    momentumCoordsEquiv e (massShellBasepoint m e) = ![m, 0, 0, 0] := by
  ext i; rw [massShellBasepoint, momentumCoordsEquiv_apply, map_smul, Module.Basis.repr_self,
    Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]; fin_cases i <;> simp
theorem momentumQuadraticForm_massShellBasepoint (m : ℝ) (e : Module.Basis (Fin 2) ℂ S) :
    momentumQuadraticForm (finrank_eq_two_of_basis e) (basisSymplecticIso e)
      (massShellBasepoint m e) = m ^ 2 := by
  rw [momentumQuadraticForm_coords, momentumCoordsEquiv_massShellBasepoint]; norm_num
theorem coordsToHermitian_massShellBasepoint (m : ℝ) (e : Module.Basis (Fin 2) ℂ S) :
    coordsToHermitian (momentumCoordsEquiv e (massShellBasepoint m e)) =
      ((m / Real.sqrt 2 : ℝ) : ℂ) • 1 := by
  rw [momentumCoordsEquiv_massShellBasepoint]
  ext i j; fin_cases i <;> fin_cases j <;> simp [coordsToHermitian, div_eq_mul_inv]
/-- Mass shell orbit $X_m := \mathrm{SL}_2(\mathbb{C}) \cdot p_0 \subset \mathbb{P}^4$ (`L769`). -/
def massShellSet (m : ℝ) (e : Module.Basis (Fin 2) ℂ S) : Set (MomentumSpace S) :=
  {p | ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℂ, sl2MomentumRep e M • massShellBasepoint m e = p}
theorem mem_massShellSet_orbit_iff {m : ℝ} {e : Module.Basis (Fin 2) ℂ S} {p : MomentumSpace S} :
    p ∈ massShellSet m e ↔ ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℂ,
      sl2MomentumRep e M • massShellBasepoint m e = p := by rfl
theorem massShellBasepoint_mem_massShellSet (m : ℝ) (e : Module.Basis (Fin 2) ℂ S) :
    massShellBasepoint m e ∈ massShellSet m e := ⟨1, by rw [map_one, one_smul]⟩
theorem sl2MomentumRep_mem_massShellSet {m : ℝ} {e : Module.Basis (Fin 2) ℂ S}
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) {p : MomentumSpace S}
    (hp : p ∈ massShellSet m e) : sl2MomentumRep e M • p ∈ massShellSet m e := by
  rcases hp with ⟨N, rfl⟩; exact ⟨M * N, by rw [map_mul, mul_smul]⟩
/-- Underlying $2 \times 2$ Hermitian matrix of the explicit Lorentz boost $L(p)$. -/
noncomputable def massShellBoostMatrix (m : ℝ) (p : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((Real.sqrt (2 * m * (p 0 + m)))⁻¹ : ℝ) : ℂ) • Matrix.of
    ![![((p 0 + m + p 3 : ℝ) : ℂ), ((p 1 : ℂ) + Complex.I * p 2)],
      ![((p 1 : ℂ) - Complex.I * p 2), ((p 0 + m - p 3 : ℝ) : ℂ)]]
@[simp] theorem massShellBoostMatrix_conjTranspose (m : ℝ) (p : Fin 4 → ℝ) :
    (massShellBoostMatrix m p)ᴴ = massShellBoostMatrix m p := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [massShellBoostMatrix, Matrix.conjTranspose_apply, sub_eq_add_neg]
theorem massShellBoostMatrix_det {m : ℝ} (hm : 0 < m) {p : Fin 4 → ℝ}
    (hq : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 = m ^ 2) (hp0 : 0 < p 0) :
    (massShellBoostMatrix m p).det = 1 := by
  have hden : 0 < 2 * m * (p 0 + m) := by positivity
  have hne : ((2 * m * (p 0 + m) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden.ne'
  have hqC : (p 0 : ℂ) ^ 2 - (p 1 : ℂ) ^ 2 - (p 2 : ℂ) ^ 2 - (p 3 : ℂ) ^ 2 = (m : ℂ) ^ 2 := by
    exact_mod_cast hq
  rw [massShellBoostMatrix, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.ofReal_inv, inv_pow]
  rw [show (Real.sqrt (2 * m * (p 0 + m)) : ℂ) ^ 2 = ((2 * m * (p 0 + m) : ℝ) : ℂ) by
    exact_mod_cast Real.sq_sqrt hden.le]
  field_simp [hne]; push_cast; linear_combination hqC + (p 2 : ℂ) ^ 2 * Complex.I_sq
/-- Explicit Hermitian Lorentz boost $L(p) \in \mathrm{SL}_2(\mathbb{C})$ mapping $p_0$ to $p$. -/
noncomputable def massShellBoost (m : ℝ) (hm : 0 < m) (p : Fin 4 → ℝ)
    (hp : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 = m ^ 2 ∧ 0 < p 0) :
    Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  ⟨massShellBoostMatrix m p, massShellBoostMatrix_det hm hp.1 hp.2⟩
@[simp] theorem coe_massShellBoost (m : ℝ) (hm : 0 < m) (p : Fin 4 → ℝ)
    (hp : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 = m ^ 2 ∧ 0 < p 0) :
    (massShellBoost m hm p hp : Matrix (Fin 2) (Fin 2) ℂ) = massShellBoostMatrix m p := by rfl
theorem massShellBoost_conjTranspose (m : ℝ) (hm : 0 < m) (p : Fin 4 → ℝ)
    (hp : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 = m ^ 2 ∧ 0 < p 0) :
    (massShellBoost m hm p hp).1ᴴ = (massShellBoost m hm p hp).1 := by
  rw [coe_massShellBoost, massShellBoostMatrix_conjTranspose]
theorem massShellBoost_sq_eq (m : ℝ) (hm : 0 < m) (p : Fin 4 → ℝ)
    (hp : p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 = m ^ 2 ∧ 0 < p 0) :
    (massShellBoost m hm p hp).1 * (massShellBoost m hm p hp).1ᴴ =
      (((Real.sqrt 2 / m : ℝ) : ℂ)) • coordsToHermitian p := by
  have hden : 0 < 2 * m * (p 0 + m) := by have := hp.2; positivity
  have hne : ((2 * m * (p 0 + m) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden.ne'
  have hm_ne : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
  have hqC : (p 0 : ℂ) ^ 2 - (p 1 : ℂ) ^ 2 - (p 2 : ℂ) ^ 2 - (p 3 : ℂ) ^ 2 = (m : ℂ) ^ 2 := by
    exact_mod_cast hp.1
  have hrhs : (((Real.sqrt 2 / m : ℝ) : ℂ)) • coordsToHermitian p = (m : ℂ)⁻¹ • Matrix.of
      ![![((p 0 + p 3 : ℝ) : ℂ), (p 1 : ℂ) + Complex.I * p 2],
        ![(p 1 : ℂ) - Complex.I * p 2, ((p 0 - p 3 : ℝ) : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coordsToHermitian, div_eq_inv_mul, mul_assoc]
  rw [massShellBoost_conjTranspose, coe_massShellBoost, massShellBoostMatrix, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, show (((Real.sqrt (2 * m * (p 0 + m)))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (2 * m * (p 0 + m)))⁻¹ : ℝ) : ℂ) = ((2 * m * (p 0 + m) : ℝ) : ℂ)⁻¹ by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hden.le, Complex.ofReal_inv],
    hrhs, inv_smul_eq_iff₀ hne, smul_comm, eq_inv_smul_iff₀ hm_ne]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.smul_apply,
      smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat] <;>
    first | ring1 | (ring_nf; rw [Complex.I_sq]; linear_combination -(m : ℂ) * hqC)
theorem sl2MomentumRep_massShellBoost (e : Module.Basis (Fin 2) ℂ S) {m : ℝ} (hm : 0 < m)
    {p : MomentumSpace S} (hp : momentumCoordsEquiv e p 0 ^ 2 - momentumCoordsEquiv e p 1 ^ 2 -
      momentumCoordsEquiv e p 2 ^ 2 - momentumCoordsEquiv e p 3 ^ 2 = m ^ 2 ∧
      0 < momentumCoordsEquiv e p 0) :
    sl2MomentumRep e (massShellBoost m hm (momentumCoordsEquiv e p) hp) • massShellBasepoint m e =
      p := by
  apply (momentumCoordsEquiv e).injective; apply coordsToHermitian_injective
  rw [coordsToHermitian_sl2MomentumRep, coordsToHermitian_massShellBasepoint, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, massShellBoost_sq_eq, smul_smul,
    show ((m / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 / m : ℝ) : ℂ) = 1 by
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hm.ne',
        Complex.ofReal_ne_zero.mpr (by positivity : Real.sqrt 2 ≠ 0)], one_smul]
theorem massShellBoost_basepoint (m : ℝ) (hm : 0 < m)
    (hp : (![m, 0, 0, 0] : Fin 4 → ℝ) 0 ^ 2 - (![m, 0, 0, 0] : Fin 4 → ℝ) 1 ^ 2 -
      (![m, 0, 0, 0] : Fin 4 → ℝ) 2 ^ 2 - (![m, 0, 0, 0] : Fin 4 → ℝ) 3 ^ 2 = m ^ 2 ∧
      0 < (![m, 0, 0, 0] : Fin 4 → ℝ) 0) : massShellBoost m hm ![m, 0, 0, 0] hp = 1 := by
  have hden : Real.sqrt (2 * m * (m + m)) = 2 * m := by
    rw [show 2 * m * (m + m) = (2 * m) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  ext i j; fin_cases i <;> fin_cases j <;> simp [massShellBoostMatrix, hden] <;>
    field_simp [Complex.ofReal_ne_zero.mpr hm.ne'] <;> ring
/-- **Orbit characterization (`main.tex` line 769)**: $p \in X_m \iff Q(p) = m^2 \wedge p_0 > 0$. -/
theorem mem_massShellSet_iff {m : ℝ} (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S)
    (p : MomentumSpace S) : p ∈ massShellSet m e ↔
      momentumQuadraticForm (finrank_eq_two_of_basis e) (basisSymplecticIso e) p = m ^ 2 ∧
        0 < momentumCoordsEquiv e p 0 := by
  constructor
  · rintro ⟨M, rfl⟩
    refine ⟨by rw [momentumQuadraticForm_sl2MomentumRep, momentumQuadraticForm_massShellBasepoint],
      ?_⟩
    have htr := congrArg Matrix.trace
      (coordsToHermitian_sl2MomentumRep e M (massShellBasepoint m e))
    rw [coordsToHermitian_trace, coordsToHermitian_massShellBasepoint, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at htr
    have htr_mm : (M.1 * M.1ᴴ).trace =
        ((∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (M.1 i j) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, ← starRingEnd_apply, Complex.mul_conj, Complex.ofReal_add]
    have hre : Real.sqrt 2 * momentumCoordsEquiv e (sl2MomentumRep e M • massShellBasepoint m e) 0 =
        (m / Real.sqrt 2) * (∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (M.1 i j)) := by
      exact_mod_cast (htr_mm ▸ htr)
    have hsum_pos : 0 < ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (M.1 i j) := by
      by_contra hle; simp only [Fin.sum_univ_two, not_lt] at hle
      have hn := Complex.normSq_nonneg
      have hz (i j : Fin 2) : M.1 i j = 0 := Complex.normSq_eq_zero.mp <| by
        fin_cases i <;> fin_cases j <;> dsimp <;>
          linarith [hn (M.1 0 0), hn (M.1 0 1), hn (M.1 1 0), hn (M.1 1 1)]
      have hd := M.det_coe.symm; rw [Matrix.det_fin_two, hz 0 0, hz 0 1] at hd; norm_num at hd
    exact pos_of_mul_pos_right (by rw [hre]; positivity : 0 < Real.sqrt 2 * _) (by positivity)
  · rintro ⟨hq, hp0⟩; rw [momentumQuadraticForm_coords] at hq
    exact ⟨massShellBoost m hm (momentumCoordsEquiv e p) ⟨hq, hp0⟩,
      sl2MomentumRep_massShellBoost e hm ⟨hq, hp0⟩⟩
/-- **$\mathrm{SU}_2$ isotropy (`main.tex` line 830)**: stabilizer of $p_0$ is $\mathrm{SU}_2$. -/
theorem sl2_stabilizer_massShellBasepoint {m : ℝ} (hm : m ≠ 0) (e : Module.Basis (Fin 2) ℂ S)
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2MomentumRep e M • massShellBasepoint m e = massShellBasepoint m e ↔
      M ∈ (Matrix.specialUnitaryGroup.toSL :
        Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.SpecialLinearGroup (Fin 2) ℂ).range := by
  rw [Matrix.specialUnitaryGroup.mem_range_toSL_iff]; constructor
  · intro hfix
    have hmat := coordsToHermitian_sl2MomentumRep e M (massShellBasepoint m e)
    rw [hfix, coordsToHermitian_massShellBasepoint, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one] at hmat; rw [Matrix.mem_unitaryGroup_iff]
    exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr (div_ne_zero hm (by positivity)))
      hmat.symm
  · intro hU; apply (momentumCoordsEquiv e).injective; apply coordsToHermitian_injective
    rw [coordsToHermitian_sl2MomentumRep, coordsToHermitian_massShellBasepoint, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, ← Matrix.star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff.mp hU]
/-- Orbit equality in $X_m$ holds modulo right multiplication by $\mathrm{SU}_2$ (`L864`). -/
theorem sl2_orbit_eq_iff {m : ℝ} (hm : m ≠ 0) (e : Module.Basis (Fin 2) ℂ S)
    (M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    sl2MomentumRep e M₁ • massShellBasepoint m e =
        sl2MomentumRep e M₂ • massShellBasepoint m e ↔
      ∃ T : TauCeti.SU2, M₂ = M₁ * Matrix.specialUnitaryGroup.toSL T := by
  constructor
  · intro h; obtain ⟨T, hT⟩ := (sl2_stabilizer_massShellBasepoint hm e (M₁⁻¹ * M₂)).mp <| by
      rw [map_mul, mul_smul, ← h, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]
    exact ⟨T, by rw [hT, mul_inv_cancel_left]⟩
  · rintro ⟨T, rfl⟩
    rw [map_mul, mul_smul, (sl2_stabilizer_massShellBasepoint hm e _).mpr ⟨T, rfl⟩]
theorem sl2_orbit_unique_su2 {m : ℝ} (hm : m ≠ 0) (e : Module.Basis (Fin 2) ℂ S)
    {M₁ M₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ} (h : sl2MomentumRep e M₁ •
      massShellBasepoint m e = sl2MomentumRep e M₂ • massShellBasepoint m e) :
    ∃! T : TauCeti.SU2, M₂ = M₁ * Matrix.specialUnitaryGroup.toSL T := by
  obtain ⟨T, hT⟩ := (sl2_orbit_eq_iff hm e M₁ M₂).mp h
  exact ⟨T, hT, fun _ hT' ↦
    Matrix.specialUnitaryGroup.toSL_injective (mul_left_cancel (hT'.symm.trans hT))⟩
end MassShellOrbit

/-! ### 4. Smooth $3$-manifold `MassShell S m e` and smooth boost section -/
section MassShellManifold
private noncomputable def coordsToHermitianLM : (Fin 4 → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := coordsToHermitian
  map_add' _ _ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coordsToHermitian, add_div] <;> ring
  map_smul' _ _ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [coordsToHermitian, Complex.real_smul] <;> ring
private noncomputable def conjTransposeLM :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun := Matrix.conjTranspose
  map_add' := Matrix.conjTranspose_add
  map_smul' _ _ := by ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]
/-- Coordinate lift $\mathbb{R}^3 \to \mathbb{R}^4$, $q \mapsto (\sqrt{m^2 + \|q\|^2}, q)$. -/
noncomputable def massShellLift (m : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : Fin 4 → ℝ :=
  ![Real.sqrt (m ^ 2 + ‖q‖ ^ 2), q 0, q 1, q 2]
theorem massShellLift_spec {m : ℝ} (hm : 0 < m) (q : EuclideanSpace ℝ (Fin 3)) :
    massShellLift m q 0 ^ 2 - massShellLift m q 1 ^ 2 - massShellLift m q 2 ^ 2 -
      massShellLift m q 3 ^ 2 = m ^ 2 ∧ 0 < massShellLift m q 0 := by
  have hpos : 0 < m ^ 2 + ‖q‖ ^ 2 := by positivity
  refine ⟨?_, Real.sqrt_pos.mpr hpos⟩
  simp only [massShellLift, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_fin_one, Matrix.vecHead, Matrix.vecTail,
    Function.comp_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  rw [Real.sq_sqrt hpos.le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; ring
theorem contDiff_massShellLift {m : ℝ} (hm : 0 < m) : ContDiff ℝ ω (massShellLift m) := by
  have hp (j : Fin 3) : ContDiff ℝ ω (fun q : EuclideanSpace ℝ (Fin 3) ↦ q j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).contDiff
  have h0 : ContDiff ℝ ω (fun q : EuclideanSpace ℝ (Fin 3) ↦ Real.sqrt (m ^ 2 + ‖q‖ ^ 2)) := by
    have hsq : ContDiff ℝ ω (fun q : EuclideanSpace ℝ (Fin 3) ↦ ∑ j : Fin 3, q j ^ 2) :=
      .sum fun j _ ↦ (hp j).pow 2
    simpa only [← EuclideanSpace.real_norm_sq_eq] using
      (contDiff_const.add hsq).sqrt fun _ ↦ by positivity
  rw [contDiff_pi]; intro i; fin_cases i <;> dsimp [massShellLift]
  exacts [h0, hp 0, hp 1, hp 2]
/-- Smooth boost section $q \mapsto L(\mathrm{lift}(q)) \in \mathrm{SL}_2(\mathbb{C})$. -/
noncomputable def massShellBoostSection (m : ℝ) (hm : 0 < m)
    (q : EuclideanSpace ℝ (Fin 3)) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  massShellBoost m hm (massShellLift m q) (massShellLift_spec hm q)
section BoostSmoothness
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace
private theorem isSmoothEmbedding_sl_subtypeVal_real :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ)
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ω
      (fun A : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ (A : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hC := Matrix.SpecialLinearGroup.isSmoothEmbedding_subtypeVal (n := (Fin 2)) (𝕜 := ℂ)
  let F := hC.isImmersion.complement; have hF := hC.isImmersion.isImmersionOfComplement_complement
  let _ : NormedSpace ℝ F := NormedSpace.restrictScalars ℝ ℂ F
  let eA (A : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      (Matrix.SpecialLinearGroup.Model (Fin 2) ℂ × F) ≃L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    let g := (hF A).equiv
    { toFun := g, invFun := g.symm, map_add' := g.map_add, left_inv := g.left_inv,
      right_inv := g.right_inv, continuous_toFun := g.continuous,
      continuous_invFun := g.symm.continuous,
      map_smul' := fun r x ↦ (g.toLinearMap.restrictScalars ℝ).map_smul r x }
  have himm : Manifold.IsImmersionOfComplement F 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ)
      𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ω _ := fun A ↦ Manifold.IsImmersionAtOfComplement.mk_of_charts
    (eA A) (hF A).domChart (hF A).codChart (hF A).mem_domChart_source (hF A).mem_codChart_source
    (IsManifold.maximalAtlas_subset_restrictScalars ℝ (hF A).domChart_mem_maximalAtlas)
    (IsManifold.maximalAtlas_subset_restrictScalars ℝ (hF A).codChart_mem_maximalAtlas)
    (hF A).source_subset_preimage_source fun y hy ↦ by
      have h := (hF A).writtenInCharts hy; simp only [OpenPartialHomeomorph.extend] at h; exact h
  exact ⟨himm.isImmersion, hC.isEmbedding⟩
theorem contMDiff_massShellBoostSection (m : ℝ) (hm : 0 < m) :
    ContMDiff (𝓡 3) 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) ω
      (massShellBoostSection m hm) := by
  rw [isSmoothEmbedding_sl_subtypeVal_real.contMDiff_iff_comp, contMDiff_iff_contDiff]
  have hpos q : 0 < 2 * m * (massShellLift m q 0 + m) :=
    by have := (massShellLift_spec hm q).2; positivity
  have hden : ContDiff ℝ ω (fun q ↦ (Real.sqrt (2 * m * (massShellLift m q 0 + m)))⁻¹) :=
    ((contDiff_const.mul (((contDiff_pi.mp (contDiff_massShellLift hm)) 0).add contDiff_const)).sqrt
      fun q ↦ (hpos q).ne').inv fun q ↦ by have := hpos q; positivity
  have hmul_s2 (z : ℂ) : (Real.sqrt 2 : ℂ) * (z / (Real.sqrt 2 : ℂ)) = z :=
    mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (by positivity))
  rw [show ((fun M : Matrix.SpecialLinearGroup (Fin 2) ℂ ↦ (M : Matrix (Fin 2) (Fin 2) ℂ)) ∘
      massShellBoostSection m hm) = fun q ↦ (Real.sqrt (2 * m * (massShellLift m q 0 + m)))⁻¹ •
        ((Real.sqrt 2 : ℝ) • coordsToHermitianLM.toContinuousLinearMap (massShellLift m q) +
          m • (1 : Matrix (Fin 2) (Fin 2) ℂ)) from funext fun q ↦ by
    ext i j; simp only [Function.comp_apply, massShellBoostSection, coe_massShellBoost,
      massShellBoostMatrix, Matrix.smul_apply, Matrix.add_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.coe_toContinuousLinearMap', coordsToHermitianLM, Complex.real_smul,
      Complex.ofReal_inv]
    congr 1; fin_cases i <;> fin_cases j <;> simp [coordsToHermitian, hmul_s2] <;> ring]
  exact hden.smul (((contDiff_const (c := (Real.sqrt 2 : ℝ))).smul
    (coordsToHermitianLM.toContinuousLinearMap.contDiff.comp (contDiff_massShellLift hm))).add
    (contDiff_const (c := m • (1 : Matrix (Fin 2) (Fin 2) ℂ))))
end BoostSmoothness
private lemma finite_worldSubspace {S : Type*} [AddCommGroup S] [Module ℂ S]
    (e : Module.Basis (Fin 2) ℂ S) : FiniteDimensional ℝ (worldSubspace S) :=
  Module.finite_of_finrank_pos (by rw [finrank_worldSubspace S (finrank_eq_two_of_basis e)]; decide)
/-- Smooth $3$-manifold carrier for $X_m = \mathrm{SL}_2(\mathbb{C}) \cdot p_0 \subset \mathbb{P}^4$
(`main.tex` line 769). -/
@[ext] structure MassShell (S : Type*) [AddCommGroup S] [Module ℂ S]
    [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
    [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
    (m : ℝ) (e : Module.Basis (Fin 2) ℂ S) where
  /-- Underlying momentum vector in $\mathbb{P}^4$. -/
  val : MomentumSpace S
  /-- Orbit membership witness $p \in X_m$. -/
  mem : val ∈ massShellSet m e
namespace MassShell
variable {S : Type*} [AddCommGroup S] [Module ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
theorem val_injective {m : ℝ} {e : Module.Basis (Fin 2) ℂ S} :
    Function.Injective (val : MassShell S m e → MomentumSpace S) := fun _ _ h ↦ MassShell.ext h
noncomputable instance instTopologicalSpace {m : ℝ} {e : Module.Basis (Fin 2) ℂ S} :
    TopologicalSpace (MassShell S m e) := TopologicalSpace.induced val inferInstance
theorem continuous_val {m : ℝ} {e : Module.Basis (Fin 2) ℂ S} :
    Continuous (val : MassShell S m e → MomentumSpace S) := continuous_induced_dom
theorem isEmbedding_val {m : ℝ} {e : Module.Basis (Fin 2) ℂ S} :
    Topology.IsEmbedding (val : MassShell S m e → MomentumSpace S) := ⟨⟨rfl⟩, val_injective⟩
instance instT2Space {m : ℝ} {e : Module.Basis (Fin 2) ℂ S} : T2Space (MassShell S m e) :=
  T2Space.of_injective_continuous val_injective continuous_val
/-- Coordinate homeomorphism $\mathbb{P}^4 \simeq_t \mathbb{R}^4$ induced by $e$. -/
noncomputable def momentumCoordsHomeomorph (e : Module.Basis (Fin 2) ℂ S) :
    MomentumSpace S ≃ₜ (Fin 4 → ℝ) :=
  let _ := finite_worldSubspace e
  let _ : IsModuleTopology ℝ (worldSubspace S) := isModuleTopologyOfFiniteDimensional
  (worldToMomentumCLE (finrank_eq_two_of_basis e) (basisSymplecticIso e)).toHomeomorph.symm.trans
    (TauCeti.ModuleTopology.equivFunHomeomorph (worldBasis e))
@[simp] theorem momentumCoordsHomeomorph_apply (e : Module.Basis (Fin 2) ℂ S)
    (p : MomentumSpace S) : momentumCoordsHomeomorph e p = momentumCoordsEquiv e p := by
  have _ := finite_worldSubspace e
  have _ : IsModuleTopology ℝ (worldSubspace S) := isModuleTopologyOfFiniteDimensional
  let hS := finrank_eq_two_of_basis e; let φ := basisSymplecticIso e
  have hsymm : (worldToMomentumCLE hS φ).symm p = (worldToMomentumEquiv hS φ).symm p := by
    apply (worldToMomentumEquiv hS φ).injective
    rw [LinearEquiv.apply_symm_apply, ← show ∀ x, worldToMomentumCLE hS φ x =
        worldToMomentumEquiv hS φ x from fun x ↦
      congrArg (fun f : worldSubspace S ≃ₗ[ℝ] MomentumSpace S ↦ f x) (coe_worldToMomentumCLE hS φ),
      (worldToMomentumCLE hS φ).apply_symm_apply]
  dsimp [momentumCoordsHomeomorph]; rw [TauCeti.ModuleTopology.equivFunHomeomorph_apply, hsymm]
  ext j; (conv_rhs => rw [← (worldToMomentumEquiv hS φ).apply_symm_apply p,
    momentumCoordsEquiv_worldToMomentumEquiv, worldCoordsEquiv_apply])
  rw [Module.Basis.equivFun_apply]
@[simp] theorem momentumCoordsHomeomorph_symm_apply (e : Module.Basis (Fin 2) ℂ S)
    (c : Fin 4 → ℝ) : (momentumCoordsHomeomorph e).symm c = (momentumCoordsEquiv e).symm c := by
  apply (momentumCoordsHomeomorph e).injective
  rw [Homeomorph.apply_symm_apply, momentumCoordsHomeomorph_apply, LinearEquiv.apply_symm_apply]
/-- Spatial-momentum bijection $X_m \simeq \mathbb{R}^3$, $p \mapsto (p_1, p_2, p_3)$. -/
noncomputable def massShellSpatialEquiv {m : ℝ} (hm : 0 < m)
    (e : Module.Basis (Fin 2) ℂ S) : MassShell S m e ≃ EuclideanSpace ℝ (Fin 3) where
  toFun p := WithLp.toLp 2 (fun i : Fin 3 ↦ momentumCoordsEquiv e p.val i.succ)
  invFun q := ⟨(momentumCoordsEquiv e).symm (massShellLift m q),
    (mem_massShellSet_iff hm e _).mpr <| by
      rw [momentumQuadraticForm_coords, LinearEquiv.apply_symm_apply]
      exact massShellLift_spec hm q⟩
  left_inv p := MassShell.ext <| (momentumCoordsEquiv e).injective <| by
    rw [LinearEquiv.apply_symm_apply]
    obtain ⟨hq, hp0⟩ := (mem_massShellSet_iff hm e p.val).mp p.mem
    rw [momentumQuadraticForm_coords] at hq; set c := momentumCoordsEquiv e p.val
    have h0 : Real.sqrt (m ^ 2 + ‖WithLp.toLp 2 (fun i : Fin 3 ↦ c i.succ)‖ ^ 2) = c 0 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      change Real.sqrt (m ^ 2 + (c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2)) = c 0
      rw [show m ^ 2 + (c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2) = c 0 ^ 2 by linarith, Real.sqrt_sq hp0.le]
    ext i; fin_cases i <;> first | exact h0 | rfl
  right_inv q := by
    ext i; change momentumCoordsEquiv e ((momentumCoordsEquiv e).symm _) i.succ = q i
    rw [LinearEquiv.apply_symm_apply]; fin_cases i <;> rfl
@[simp] theorem massShellSpatialEquiv_apply {m : ℝ} (hm : 0 < m)
    (e : Module.Basis (Fin 2) ℂ S) (p : MassShell S m e) (i : Fin 3) :
    massShellSpatialEquiv hm e p i = momentumCoordsEquiv e p.val i.succ := by rfl
@[simp] theorem massShellSpatialEquiv_symm_val {m : ℝ} (hm : 0 < m)
    (e : Module.Basis (Fin 2) ℂ S) (q : EuclideanSpace ℝ (Fin 3)) :
    ((massShellSpatialEquiv hm e).symm q).val =
      (momentumCoordsEquiv e).symm (massShellLift m q) := by rfl
private lemma massShellLift_massShellSpatialEquiv {m : ℝ} (hm : 0 < m)
    (e : Module.Basis (Fin 2) ℂ S) (p : MassShell S m e) :
    massShellLift m (massShellSpatialEquiv hm e p) = momentumCoordsEquiv e p.val := by
  simpa only [massShellSpatialEquiv_symm_val, LinearEquiv.apply_symm_apply] using
    congrArg (fun x : MassShell S m e ↦ momentumCoordsEquiv e x.val)
      ((massShellSpatialEquiv hm e).symm_apply_apply p)
/-- Spatial-momentum homeomorphism $X_m \simeq_t \mathbb{R}^3$. -/
noncomputable def massShellSpatialHomeomorph {m : ℝ} (hm : 0 < m)
    (e : Module.Basis (Fin 2) ℂ S) : MassShell S m e ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toEquiv := massShellSpatialEquiv hm e
  continuous_toFun := by
    rw [show (massShellSpatialEquiv hm e).toFun =
        fun p ↦ (EuclideanSpace.equiv (Fin 3) ℝ).symm
          (fun i : Fin 3 ↦ momentumCoordsHomeomorph e p.val i.succ) from
      funext fun p ↦ by ext i; dsimp [massShellSpatialEquiv]; simp]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp <| continuous_pi fun i ↦
      (continuous_apply i.succ).comp ((momentumCoordsHomeomorph e).continuous.comp continuous_val)
  continuous_invFun := by
    rw [isEmbedding_val.continuous_iff, show (MassShell.val ∘ (massShellSpatialEquiv hm e).invFun) =
        fun q ↦ (momentumCoordsHomeomorph e).symm (massShellLift m q) from funext fun _ ↦ by
      change ((massShellSpatialEquiv hm e).symm _).val = _; simp]
    exact (momentumCoordsHomeomorph e).symm.continuous.comp (contDiff_massShellLift hm).continuous
@[simp] theorem massShellSpatialHomeomorph_apply {m : ℝ} (hm : 0 < m)
    (e : Module.Basis (Fin 2) ℂ S) (p : MassShell S m e) :
    massShellSpatialHomeomorph hm e p = massShellSpatialEquiv hm e p := by rfl
@[simp] theorem massShellSpatialHomeomorph_symm_apply {m : ℝ} (hm : 0 < m)
    (e : Module.Basis (Fin 2) ℂ S) (q : EuclideanSpace ℝ (Fin 3)) :
    (massShellSpatialHomeomorph hm e).symm q = (massShellSpatialEquiv hm e).symm q := by rfl
@[instance_reducible]
noncomputable instance instChartedSpace {m : ℝ} [Fact (0 < m)] {e : Module.Basis (Fin 2) ℂ S} :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) (MassShell S m e) :=
  (massShellSpatialHomeomorph (Fact.out : 0 < m) e).pullbackChartedSpace
noncomputable instance instIsManifold {m : ℝ} [Fact (0 < m)] {e : Module.Basis (Fin 2) ℂ S}
    {n : ℕ∞ω} : IsManifold (𝓡 3) n (MassShell S m e) :=
  (massShellSpatialHomeomorph (Fact.out : 0 < m) e).pullback_isManifold (𝓡 3) n
/-- Global $C^n$-diffeomorphism $X_m \simeq \mathbb{R}^3$. -/
noncomputable def massShellSpatialDiffeomorph {m : ℝ} [Fact (0 < m)]
    (e : Module.Basis (Fin 2) ℂ S) {n : ℕ∞ω} :
    MassShell S m e ≃ₘ^n⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3) :=
  (massShellSpatialHomeomorph (Fact.out : 0 < m) e).pullbackDiffeomorph (𝓡 3) n
@[simp] theorem massShellSpatialDiffeomorph_apply {m : ℝ} [Fact (0 < m)]
    (e : Module.Basis (Fin 2) ℂ S) {n : ℕ∞ω} (p : MassShell S m e) :
    massShellSpatialDiffeomorph (m := m) e (n := n) p =
      massShellSpatialEquiv (Fact.out : 0 < m) e p := by
  rw [massShellSpatialDiffeomorph, Homeomorph.coe_pullbackDiffeomorph,
    massShellSpatialHomeomorph_apply]
@[simp] theorem massShellSpatialDiffeomorph_symm_apply {m : ℝ} [Fact (0 < m)]
    (e : Module.Basis (Fin 2) ℂ S) {n : ℕ∞ω} (q : EuclideanSpace ℝ (Fin 3)) :
    (massShellSpatialDiffeomorph (m := m) e (n := n)).symm q =
      (massShellSpatialEquiv (Fact.out : 0 < m) e).symm q := by
  rw [massShellSpatialDiffeomorph, Homeomorph.coe_pullbackDiffeomorph_symm,
    massShellSpatialHomeomorph_symm_apply]
/-- Coordinate inclusion $X_m \to \mathbb{R}^4$ in momentum coordinates. -/
noncomputable def coordsInclusion {m : ℝ} (e : Module.Basis (Fin 2) ℂ S)
    (p : MassShell S m e) : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 (momentumCoordsEquiv e p.val)
theorem coordsInclusion_apply {m : ℝ} (e : Module.Basis (Fin 2) ℂ S) (p : MassShell S m e) :
    coordsInclusion e p = WithLp.toLp 2 (momentumCoordsEquiv e p.val) := by rfl
theorem contMDiff_coordsInclusion {m : ℝ} [Fact (0 < m)] (e : Module.Basis (Fin 2) ℂ S)
    {n : ℕ∞ω} : ContMDiff (𝓡 3) (𝓡 4) n (coordsInclusion (m := m) e) := by
  rw [show coordsInclusion (m := m) e =
      (fun q : EuclideanSpace ℝ (Fin 3) ↦ WithLp.toLp 2 (massShellLift m q)) ∘
        (massShellSpatialDiffeomorph (m := m) e (n := n)) from funext fun p ↦ by
    ext i; dsimp [coordsInclusion]; rw [massShellSpatialDiffeomorph_apply,
      massShellLift_massShellSpatialEquiv (Fact.out : 0 < m) e p]]
  exact (contMDiff_iff_contDiff.mpr (((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp
    (contDiff_massShellLift (Fact.out : 0 < m))).of_le le_top)).comp
    (massShellSpatialDiffeomorph (m := m) e (n := n)).contMDiff
/-- Smooth section $p \in X_m \mapsto L(p) \in \mathrm{SL}_2(\mathbb{C})$ with $L(p) p_0 = p$. -/
noncomputable def boostSection {m : ℝ} (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S)
    (p : MassShell S m e) : Matrix.SpecialLinearGroup (Fin 2) ℂ :=
  massShellBoostSection m hm (massShellSpatialEquiv hm e p)
theorem boostSection_def {m : ℝ} (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S)
    (p : MassShell S m e) :
    boostSection hm e p = massShellBoostSection m hm (massShellSpatialEquiv hm e p) := by rfl
theorem boostSection_smul_basepoint {m : ℝ} (hm : 0 < m) (e : Module.Basis (Fin 2) ℂ S)
    (p : MassShell S m e) :
    sl2MomentumRep e (boostSection hm e p) • massShellBasepoint m e = p.val := by
  have heq := massShellLift_massShellSpatialEquiv hm e p
  obtain ⟨hq, hp0⟩ := (mem_massShellSet_iff hm e p.val).mp p.mem
  rw [momentumQuadraticForm_coords] at hq
  rw [show boostSection hm e p = massShellBoost m hm (momentumCoordsEquiv e p.val) ⟨hq, hp0⟩ by
    ext i j; simp [boostSection, massShellBoostSection, massShellBoostMatrix, heq]]
  exact sl2MomentumRep_massShellBoost e hm ⟨hq, hp0⟩
theorem contMDiff_boostSection {m : ℝ} [Fact (0 < m)] (e : Module.Basis (Fin 2) ℂ S) {n : ℕ∞ω} :
    ContMDiff (𝓡 3) 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) n
      (boostSection (Fact.out : 0 < m) e) := by
  rw [show boostSection (Fact.out : 0 < m) e =
      massShellBoostSection m Fact.out ∘ (massShellSpatialDiffeomorph (m := m) e (n := n)) from
    funext fun _ ↦ by dsimp [boostSection, massShellSpatialDiffeomorph]; rw [
      Homeomorph.coe_pullbackDiffeomorph, massShellSpatialHomeomorph_apply]]
  exact ((contMDiff_massShellBoostSection m Fact.out).of_le le_top).comp
    (massShellSpatialDiffeomorph (m := m) e (n := n)).contMDiff
noncomputable instance instMulActionSL2 {m : ℝ} {e : Module.Basis (Fin 2) ℂ S} :
    MulAction (Matrix.SpecialLinearGroup (Fin 2) ℂ) (MassShell S m e) where
  smul M p := ⟨sl2MomentumRep e M • p.val, sl2MomentumRep_mem_massShellSet M p.mem⟩
  one_smul p := MassShell.ext <| by change sl2MomentumRep e 1 • p.val = _; rw [map_one, one_smul]
  mul_smul M N p := MassShell.ext <| by
    change sl2MomentumRep e (M * N) • p.val = sl2MomentumRep e M • (sl2MomentumRep e N • p.val)
    rw [map_mul, mul_smul]
theorem coe_smul {m : ℝ} {e : Module.Basis (Fin 2) ℂ S}
    (M : Matrix.SpecialLinearGroup (Fin 2) ℂ) (p : MassShell S m e) :
    (M • p).val = sl2MomentumRep e M • p.val := by rfl
/-- The action of $\mathrm{SL}_2(\mathbb{C})$ on $X_m$ is transitive (`main.tex` line 769). -/
theorem mulAction_transitive {m : ℝ} {e : Module.Basis (Fin 2) ℂ S}
    (p q : MassShell S m e) : ∃ M : Matrix.SpecialLinearGroup (Fin 2) ℂ, M • p = q := by
  obtain ⟨M₁, h₁⟩ := p.mem; obtain ⟨M₂, h₂⟩ := q.mem; refine ⟨M₂ * M₁⁻¹, MassShell.ext ?_⟩
  rw [coe_smul, ← h₁, ← mul_smul, ← map_mul, mul_assoc, inv_mul_cancel, mul_one, h₂]
section SmoothAction
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace
private noncomputable def hermitianToSpatialCLM :
    Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ({ toFun := fun H ↦ WithLp.toLp 2 (fun i : Fin 3 ↦ hermitianToCoordsLM H i.succ)
     map_add' := fun _ _ ↦ by ext i; simp [map_add]
     map_smul' := fun _ _ ↦ by ext i; simp [map_smul] } :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] _).toContinuousLinearMap
noncomputable instance instContinuousSMulSL2 {m : ℝ} {e : Module.Basis (Fin 2) ℂ S} :
    ContinuousSMul (Matrix.SpecialLinearGroup (Fin 2) ℂ) (MassShell S m e) where
  continuous_smul := by
    have hM := continuous_subtype_val (p := fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M.det = 1)
    have hcont : Continuous (fun x : Matrix.SpecialLinearGroup (Fin 2) ℂ × MassShell S m e ↦
        (momentumCoordsHomeomorph e).symm (hermitianToCoordsLM
          (x.1.1 * coordsToHermitian (momentumCoordsHomeomorph e x.2.val) * x.1.1ᴴ))) :=
      (momentumCoordsHomeomorph e).symm.continuous.comp <|
        hermitianToCoordsLM.continuous_of_finiteDimensional.comp <|
          ((hM.comp continuous_fst).mul ((coordsToHermitianLM.toContinuousLinearMap.continuous.comp
            ((momentumCoordsHomeomorph e).continuous.comp continuous_val)).comp continuous_snd)).mul
            (conjTransposeLM.toContinuousLinearMap.continuous.comp (hM.comp continuous_fst))
    rw [isEmbedding_val.continuous_iff]; refine hcont.congr fun x ↦ ?_; change _ = (x.1 • x.2).val
    rw [coe_smul, momentumCoordsHomeomorph_apply, ← coordsToHermitian_sl2MomentumRep,
      hermitianToCoordsLM_coordsToHermitian, momentumCoordsHomeomorph_symm_apply,
      LinearEquiv.symm_apply_apply]
noncomputable instance instContMDiffSMulSL2 {m : ℝ} [Fact (0 < m)] {e : Module.Basis (Fin 2) ℂ S} :
    ContMDiffSMul 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) (𝓡 3) ω
      (Matrix.SpecialLinearGroup (Fin 2) ℂ) (MassShell S m e) := by
  constructor
  let SL2 := Matrix.SpecialLinearGroup (Fin 2) ℂ; let M2 := Matrix (Fin 2) (Fin 2) ℂ
  let hdiff := massShellSpatialDiffeomorph (m := m) e (n := ω)
  let g : SL2 × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x ↦
    hermitianToSpatialCLM (x.1.1 * coordsToHermitian (massShellLift m x.2) * x.1.1ᴴ)
  have hid : (fun p : SL2 × MassShell S m e ↦ p.1 • p.2) =
      hdiff.symm ∘ g ∘ fun p ↦ (p.1, hdiff p.2) := funext fun ⟨M, p⟩ ↦ by
    have hc : g (M, hdiff p) = massShellSpatialEquiv (Fact.out : 0 < m) e (M • p) := by
      ext j; change hermitianToCoordsLM _ j.succ = momentumCoordsEquiv e (M • p).val j.succ
      dsimp [g, hdiff, massShellSpatialDiffeomorph]
      rw [Homeomorph.coe_pullbackDiffeomorph, massShellSpatialHomeomorph_apply,
        massShellLift_massShellSpatialEquiv, coe_smul, ← coordsToHermitian_sl2MomentumRep,
        hermitianToCoordsLM_coordsToHermitian]
    dsimp only [Function.comp_def, hdiff, massShellSpatialDiffeomorph] at hc ⊢
    rw [Homeomorph.coe_pullbackDiffeomorph_symm, massShellSpatialHomeomorph_symm_apply, hc,
      (massShellSpatialEquiv (Fact.out : 0 < m) e).symm_apply_apply]
  have hM : ContMDiff (𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ).prod (𝓡 3))
      𝓘(ℝ, M2) ω (fun x : SL2 × EuclideanSpace ℝ (Fin 3) ↦ x.1.1) := by
    have hs := (Matrix.SpecialLinearGroup.contMDiff_subtypeVal (n := (Fin 2)) (𝕜 := ℂ)
      (k := ω)).restrictScalars ℝ
    rw [modelWithCornersSelf_restrictScalars, modelWithCornersSelf_restrictScalars] at hs
    exact hs.comp contMDiff_fst
  have hcm := (contDiff_mul (𝕜 := ℝ) (𝔸 := M2) (n := ω)).contMDiff
  have hg : ContMDiff _ (𝓡 3) ω g := hermitianToSpatialCLM.contDiff.contMDiff.comp <|
    hcm.comp ((hcm.comp (hM.prodMk_space
      (coordsToHermitianLM.toContinuousLinearMap.contDiff.contMDiff.comp
        ((contDiff_massShellLift Fact.out).contMDiff.comp contMDiff_snd)))).prodMk_space
      (conjTransposeLM.toContinuousLinearMap.contDiff.contMDiff.comp hM))
  rw [hid]; exact hdiff.symm.contMDiff.comp
    (hg.comp (contMDiff_fst.prodMk (hdiff.contMDiff.comp contMDiff_snd)))
end SmoothAction
end MassShell
end MassShellManifold

/-! ### 5. Eigenspaces $\mathfrak{S}_+, \mathfrak{S}_-$ of $\gamma_0$, spin-$1/2$ character, and
$\mathrm{SU}_2$-isomorphisms (`main.tex` L820-858, L929-947) -/
section DiracEigenspaces
section AlgebraicSU2Reps
variable {S : Type*} [AddCommGroup S] [Module ℂ S]
/-- Natural $\mathrm{SU}_2$-representation on $S$ (`main.tex` line 942). -/
noncomputable def su2SpinorRep (e : Module.Basis (Fin 2) ℂ S) :
    TauCeti.SU2 →* LinearMap.GeneralLinearGroup ℂ S :=
  (SpecialLinearS S).subtype.comp
    ((sl2EquivSpecialLinearS e).toMonoidHom.comp Matrix.specialUnitaryGroup.toSL)
@[simp] theorem su2SpinorRep_smul (e : Module.Basis (Fin 2) ℂ S) (T : TauCeti.SU2) (v : S) :
    su2SpinorRep e T • v =
      sl2EquivSpecialLinearS e (Matrix.specialUnitaryGroup.toSL T) • v := by rfl
/-- Natural $\mathrm{SU}_2$-representation on $\overline{S}$ (`main.tex` line 944). -/
noncomputable def su2ConjSpinorRep (e : Module.Basis (Fin 2) ℂ S) :
    TauCeti.SU2 →* LinearMap.GeneralLinearGroup ℂ (ConjugateSpace S) :=
  (SpecialLinearS (ConjugateSpace S)).subtype.comp
    ((conjSL S).comp ((sl2EquivSpecialLinearS e).toMonoidHom.comp Matrix.specialUnitaryGroup.toSL))
@[simp] theorem su2ConjSpinorRep_smul (e : Module.Basis (Fin 2) ℂ S) (T : TauCeti.SU2)
    (w : ConjugateSpace S) : su2ConjSpinorRep e T • w =
      conjSL S (sl2EquivSpecialLinearS e (Matrix.specialUnitaryGroup.toSL T)) • w := by rfl
theorem su2_torusExp_diracBasis (e : Module.Basis (Fin 2) ℂ S) (t : ℝ) :
    sl2DiracRep e (Matrix.specialUnitaryGroup.toSL (TauCeti.SU2.torusExp t)) •
        (e 0, (0 : ConjugateSpace S)) =
      Complex.exp (t * Complex.I) • (e 0, (0 : ConjugateSpace S)) ∧
    sl2DiracRep e (Matrix.specialUnitaryGroup.toSL (TauCeti.SU2.torusExp t)) •
        (e 1, (0 : ConjugateSpace S)) =
      Complex.exp (-(t * Complex.I)) • (e 1, (0 : ConjugateSpace S)) ∧
    sl2DiracRep e (Matrix.specialUnitaryGroup.toSL (TauCeti.SU2.torusExp t)) •
        ((0 : S), toConj (e 0)) =
      Complex.exp (-(t * Complex.I)) • ((0 : S), toConj (e 0)) ∧
    sl2DiracRep e (Matrix.specialUnitaryGroup.toSL (TauCeti.SU2.torusExp t)) •
        ((0 : S), toConj (e 1)) =
      Complex.exp (t * Complex.I) • ((0 : S), toConj (e 1)) := by
  set U := Matrix.specialUnitaryGroup.toSL (TauCeti.SU2.torusExp t)
  have hM0 : sl2EquivSpecialLinearS e U • e 0 = Complex.exp (t * Complex.I) • e 0 := by
    rw [sl2EquivSpecialLinearS_apply_basis, Fin.sum_univ_two]
    simp [U, Matrix.specialUnitaryGroup.coe_toSL, TauCeti.SU2.coe_torusExp]
  have hM1 : sl2EquivSpecialLinearS e U • e 1 = Complex.exp (-(t * Complex.I)) • e 1 := by
    rw [sl2EquivSpecialLinearS_apply_basis, Fin.sum_univ_two]
    simp [U, Matrix.specialUnitaryGroup.coe_toSL, TauCeti.SU2.coe_torusExp]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [sl2DiracRep_apply, diracSpinorRep_smul]
  · rw [hM0, smul_zero]; ext <;> simp
  · rw [hM1, smul_zero]; ext <;> simp
  · rw [smul_zero, conjSL_smul_toConj, hM0, toConj_smul, ← Complex.exp_conj]; ext <;> simp
  · rw [smul_zero, conjSL_smul_toConj, hM1, toConj_smul, ← Complex.exp_conj]; ext <;> simp
end AlgebraicSU2Reps

section EigenspaceTheory
variable {S : Type*} [AddCommGroup S] [Module ℂ S]
  [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
private lemma gammaMatrix_zero_diracBasis (e : Module.Basis (Fin 2) ℂ S) :
    gammaMatrix e 0 (diracBasis e 0) = -diracBasis e 3 ∧
      gammaMatrix e 0 (diracBasis e 1) = diracBasis e 2 ∧
      gammaMatrix e 0 (diracBasis e 2) = diracBasis e 1 ∧
      gammaMatrix e 0 (diracBasis e 3) = -diracBasis e 0 := by
  simp [gammaMatrix_eq_cliffordMapComplex, symplecticForm_self, -Complex.coe_smul,
    Complex.ofReal_inv, smul_smul]
theorem gammaMatrix_zero_action_plus_one (e : Module.Basis (Fin 2) ℂ S) :
    gammaMatrix e 0 (e 0, -toConj (e 1)) = (e 0, -toConj (e 1)) := by
  rw [show (e 0, -toConj (e 1)) = diracBasis e 0 - diracBasis e 3 by
    rw [diracBasis_zero, diracBasis_three]; ext <;> simp, map_sub,
    (gammaMatrix_zero_diracBasis e).1, (gammaMatrix_zero_diracBasis e).2.2.2]; abel
theorem gammaMatrix_zero_action_plus_two (e : Module.Basis (Fin 2) ℂ S) :
    gammaMatrix e 0 (e 1, toConj (e 0)) = (e 1, toConj (e 0)) := by
  rw [show (e 1, toConj (e 0)) = diracBasis e 1 + diracBasis e 2 by
    rw [diracBasis_one, diracBasis_two]; ext <;> simp, map_add,
    (gammaMatrix_zero_diracBasis e).2.1, (gammaMatrix_zero_diracBasis e).2.2.1]; abel
theorem gammaMatrix_zero_action_minus_one (e : Module.Basis (Fin 2) ℂ S) :
    gammaMatrix e 0 (e 0, toConj (e 1)) = -(e 0, toConj (e 1)) := by
  rw [show (e 0, toConj (e 1)) = diracBasis e 0 + diracBasis e 3 by
    rw [diracBasis_zero, diracBasis_three]; ext <;> simp, map_add,
    (gammaMatrix_zero_diracBasis e).1, (gammaMatrix_zero_diracBasis e).2.2.2]; abel
theorem gammaMatrix_zero_action_minus_two (e : Module.Basis (Fin 2) ℂ S) :
    gammaMatrix e 0 (e 1, -toConj (e 0)) = -(e 1, -toConj (e 0)) := by
  rw [show (e 1, -toConj (e 0)) = diracBasis e 1 - diracBasis e 2 by
    rw [diracBasis_one, diracBasis_two]; ext <;> simp, map_sub,
    (gammaMatrix_zero_diracBasis e).2.1, (gammaMatrix_zero_diracBasis e).2.2.1]; abel
/-- The $+1$-eigenspace $\mathfrak{S}_+ = \ker(\gamma_0 - I)$ (`main.tex` lines 821--826). -/
noncomputable def diracPlusSubspace (e : Module.Basis (Fin 2) ℂ S) :
    Submodule ℂ (DiracSpinorSpace S) := Module.End.eigenspace (gammaMatrix e 0) 1
/-- The $-1$-eigenspace $\mathfrak{S}_- = \ker(\gamma_0 + I)$ (`main.tex` line 826). -/
noncomputable def diracMinusSubspace (e : Module.Basis (Fin 2) ℂ S) :
    Submodule ℂ (DiracSpinorSpace S) := Module.End.eigenspace (gammaMatrix e 0) (-1)
@[simp] theorem mem_diracPlusSubspace_iff (e : Module.Basis (Fin 2) ℂ S)
    {Ψ : DiracSpinorSpace S} : Ψ ∈ diracPlusSubspace e ↔ gammaMatrix e 0 Ψ = Ψ := by
  rw [diracPlusSubspace, Module.End.mem_eigenspace_iff, one_smul]
@[simp] theorem mem_diracMinusSubspace_iff (e : Module.Basis (Fin 2) ℂ S)
    {Ψ : DiracSpinorSpace S} : Ψ ∈ diracMinusSubspace e ↔ gammaMatrix e 0 Ψ = -Ψ := by
  rw [diracMinusSubspace, Module.End.mem_eigenspace_iff, neg_one_smul]
private lemma gammaMatrix_zero_eig_span (e : Module.Basis (Fin 2) ℂ S) {s : ℂ}
    (hs : s = 1 ∨ s = -1) : Module.End.eigenspace (gammaMatrix e 0) s =
      Submodule.span ℂ {(e 0, -(s • toConj (e 1))), (e 1, s • toConj (e 0))} := by
  apply le_antisymm
  · intro Ψ hΨ; rw [Module.End.mem_eigenspace_iff] at hΨ
    have hs0 := ((diracBasis e).sum_repr Ψ).symm; rw [Fin.sum_univ_four] at hs0
    have hγ := gammaMatrix_zero_diracBasis e
    have hact : gammaMatrix e 0 Ψ = (-((diracBasis e).repr Ψ 3)) • diracBasis e 0 +
        (diracBasis e).repr Ψ 2 • diracBasis e 1 + (diracBasis e).repr Ψ 1 • diracBasis e 2 +
        (-((diracBasis e).repr Ψ 0)) • diracBasis e 3 := by
      conv_lhs => rw [hs0]
      simp only [map_add, map_smul, hγ.1, hγ.2.1, hγ.2.2.1, hγ.2.2.2, smul_neg]; module
    have h01 : (diracBasis e).repr (gammaMatrix e 0 Ψ) 0 = -((diracBasis e).repr Ψ 3) ∧
        (diracBasis e).repr (gammaMatrix e 0 Ψ) 1 = (diracBasis e).repr Ψ 2 := by
      rw [hact]; simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.coe_add,
        Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul,
        Fin.ext_iff]; constructor <;> norm_num
    have h1 : (diracBasis e).repr Ψ 2 = s * (diracBasis e).repr Ψ 1 := by
      simpa [h01.2] using congrArg (fun x ↦ (diracBasis e).repr x 1) hΨ
    have h0 : (diracBasis e).repr Ψ 3 = -(s * (diracBasis e).repr Ψ 0) := by
      have h := congrArg (fun x ↦ (diracBasis e).repr x 0) hΨ
      rw [h01.1, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at h; linear_combination -h
    rw [show Ψ = (diracBasis e).repr Ψ 0 • (e 0, -(s • toConj (e 1))) +
        (diracBasis e).repr Ψ 1 • (e 1, s • toConj (e 0)) from by
      conv_lhs => rw [hs0, h1, h0, diracBasis_zero, diracBasis_one, diracBasis_two,
        diracBasis_three]
      ext <;> simp [smul_smul]; ring_nf; module]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]; rintro _ (rfl | rfl) <;> rcases hs with rfl | rfl <;>
      simp [gammaMatrix_zero_action_plus_one, gammaMatrix_zero_action_plus_two,
        gammaMatrix_zero_action_minus_one, gammaMatrix_zero_action_minus_two]
/-- $\mathfrak{S}_+ = \mathrm{span}_\mathbb{C}\{e_1 - \overline{e_2}, e_2 + \overline{e_1}\}$
(`main.tex` line 850). -/
theorem diracPlusSubspace_eq_span (e : Module.Basis (Fin 2) ℂ S) :
    diracPlusSubspace e = Submodule.span ℂ {(e 0, -toConj (e 1)), (e 1, toConj (e 0))} := by
  rw [diracPlusSubspace]; simpa using gammaMatrix_zero_eig_span e (Or.inl rfl)
/-- $\mathfrak{S}_- = \mathrm{span}_\mathbb{C}\{e_1 + \overline{e_2}, e_2 - \overline{e_1}\}$. -/
theorem diracMinusSubspace_eq_span (e : Module.Basis (Fin 2) ℂ S) :
    diracMinusSubspace e = Submodule.span ℂ {(e 0, toConj (e 1)), (e 1, -toConj (e 0))} := by
  rw [diracMinusSubspace]; simpa using gammaMatrix_zero_eig_span e (Or.inr rfl)
/-- $\mathfrak{S} = \mathfrak{S}_+ \oplus \mathfrak{S}_-$ (`main.tex` line 826). -/
theorem diracPlusMinus_isCompl (e : Module.Basis (Fin 2) ℂ S) :
    IsCompl (diracPlusSubspace e) (diracMinusSubspace e) := by
  have hsq (Ψ : DiracSpinorSpace S) : gammaMatrix e 0 (gammaMatrix e 0 Ψ) = Ψ := by
    change (gammaMatrix e 0 * gammaMatrix e 0) Ψ = Ψ; rw [gammaMatrix_zero_sq]; rfl
  refine ⟨disjoint_iff_inf_le.mpr fun Ψ ⟨hp, hm⟩ ↦ ?_, codisjoint_iff_le_sup.mpr fun Ψ _ ↦ ?_⟩
  · rw [SetLike.mem_coe, mem_diracPlusSubspace_iff] at hp
    rw [SetLike.mem_coe, mem_diracMinusSubspace_iff] at hm
    exact (smul_eq_zero.mp (by rw [two_smul]; nth_rw 2 [hp.symm.trans hm]; simp :
      (2 : ℂ) • Ψ = 0)).resolve_left (by norm_num)
  · rw [show Ψ = (2 : ℂ)⁻¹ • (Ψ + gammaMatrix e 0 Ψ) + (2 : ℂ)⁻¹ • (Ψ - gammaMatrix e 0 Ψ) by
      rw [← smul_add, add_add_sub_cancel, ← two_smul ℂ Ψ, smul_smul]; norm_num]
    exact Submodule.add_mem_sup
      (by rw [mem_diracPlusSubspace_iff]; simp only [map_smul, map_add, hsq, add_comm])
      (by rw [mem_diracMinusSubspace_iff]; simp only [map_smul, map_sub, hsq, ← smul_neg, neg_sub])
private lemma mem_diracPlus_pair (e : Module.Basis (Fin 2) ℂ S) (c₀ c₁ : ℂ) :
    c₀ • (e 0, -toConj (e 1)) + c₁ • (e 1, toConj (e 0)) ∈ diracPlusSubspace e := by
  rw [mem_diracPlusSubspace_iff, map_add, map_smul, map_smul,
    gammaMatrix_zero_action_plus_one, gammaMatrix_zero_action_plus_two]
private lemma diracPlus_decomp {e : Module.Basis (Fin 2) ℂ S} {Ψ : DiracSpinorSpace S}
    (hΨ : Ψ ∈ diracPlusSubspace e) : ∃ c₀ c₁ : ℂ,
      Ψ.1 = c₀ • e 0 + c₁ • e 1 ∧ Ψ.2 = c₁ • toConj (e 0) - c₀ • toConj (e 1) := by
  obtain ⟨c₀, c₁, hc⟩ := Submodule.mem_span_pair.mp
    (by rw [← diracPlusSubspace_eq_span e]; exact hΨ)
  exact ⟨c₀, c₁, by rw [← hc]; rfl, by rw [← hc]; simp [add_comm, sub_eq_add_neg]⟩
/-- $\mathbb{C}$-linear isomorphism $\mathfrak{S}_+ \simeq_\mathbb{C} S$ (`main.tex` line 946). -/
noncomputable def diracPlusEquivSpinor (e : Module.Basis (Fin 2) ℂ S) :
    diracPlusSubspace e ≃ₗ[ℂ] S where
  toFun Ψ := Ψ.1.1
  invFun a := ⟨(a, e.repr a 1 • toConj (e 0) - e.repr a 0 • toConj (e 1)), by
    have ha := (e.sum_repr a).symm; rw [Fin.sum_univ_two] at ha
    rw [show (a, e.repr a 1 • toConj (e 0) - e.repr a 0 • toConj (e 1)) =
        e.repr a 0 • (e 0, -toConj (e 1)) + e.repr a 1 • (e 1, toConj (e 0)) by
      (conv_lhs => arg 1; rw [ha]); ext <;> simp; abel]
    exact mem_diracPlus_pair e _ _⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; right_inv _ := rfl
  left_inv Ψ := Subtype.ext <| Prod.ext rfl <| by
    dsimp only; obtain ⟨_, _, hf, hs⟩ := diracPlus_decomp Ψ.2
    rw [hf, hs]; simp [map_add, map_smul, e.repr_self]
@[simp] theorem diracPlusEquivSpinor_apply (e : Module.Basis (Fin 2) ℂ S)
    (Ψ : diracPlusSubspace e) : diracPlusEquivSpinor e Ψ = Ψ.1.1 := by rfl
/-- $\mathbb{C}$-linear isomorphism $\mathfrak{S}_+ \simeq_\mathbb{C} \overline{S}$ (`L946`). -/
noncomputable def diracPlusEquivConjSpinor (e : Module.Basis (Fin 2) ℂ S) :
    diracPlusSubspace e ≃ₗ[ℂ] ConjugateSpace S where
  toFun Ψ := Ψ.1.2
  invFun b := ⟨(-(conjBasis e).repr b 1 • e 0 + (conjBasis e).repr b 0 • e 1, b), by
    have hb := ((conjBasis e).sum_repr b).symm; rw [Fin.sum_univ_two] at hb
    rw [show (-(conjBasis e).repr b 1 • e 0 + (conjBasis e).repr b 0 • e 1, b) =
        (-(conjBasis e).repr b 1) • (e 0, -toConj (e 1)) +
          (conjBasis e).repr b 0 • (e 1, toConj (e 0)) by
      (conv_lhs => arg 2; rw [hb]); ext <;> simp [conjBasis_apply]; abel]
    exact mem_diracPlus_pair e _ _⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl; right_inv _ := rfl
  left_inv Ψ := Subtype.ext <| Prod.ext (by
    dsimp only; obtain ⟨_, _, hf, hs⟩ := diracPlus_decomp Ψ.2
    rw [hs, hf, ← conjBasis_apply, ← conjBasis_apply]; simp) rfl
@[simp] theorem diracPlusEquivConjSpinor_apply (e : Module.Basis (Fin 2) ℂ S)
    (Ψ : diracPlusSubspace e) : diracPlusEquivConjSpinor e Ψ = Ψ.1.2 := by rfl
/-- Natural basis $\{(e_1, -\overline{e_2}), (e_2, \overline{e_1})\}$ of $\mathfrak{S}_+$ (`L850`).
-/
noncomputable def diracPlusBasis (e : Module.Basis (Fin 2) ℂ S) :
    Module.Basis (Fin 2) ℂ (diracPlusSubspace e) := e.map (diracPlusEquivSpinor e).symm
theorem diracPlusBasis_zero (e : Module.Basis (Fin 2) ℂ S) :
    ((diracPlusBasis e 0 : diracPlusSubspace e) : DiracSpinorSpace S) = (e 0, -toConj (e 1)) := by
  rw [diracPlusBasis, Module.Basis.map_apply]; simp [diracPlusEquivSpinor, e.repr_self]
theorem diracPlusBasis_one (e : Module.Basis (Fin 2) ℂ S) :
    ((diracPlusBasis e 1 : diracPlusSubspace e) : DiracSpinorSpace S) = (e 1, toConj (e 0)) := by
  rw [diracPlusBasis, Module.Basis.map_apply]; simp [diracPlusEquivSpinor, e.repr_self]
theorem finrank_diracPlusSubspace (e : Module.Basis (Fin 2) ℂ S) :
    Module.finrank ℂ (diracPlusSubspace e) = 2 := by
  rw [(diracPlusEquivSpinor e).finrank_eq, finrank_eq_two_of_basis e]
theorem finrank_diracMinusSubspace (e : Module.Basis (Fin 2) ℂ S) :
    Module.finrank ℂ (diracMinusSubspace e) = 2 := by
  have : FiniteDimensional ℂ S :=
    Module.finite_of_finrank_pos (by rw [finrank_eq_two_of_basis e]; decide)
  have : FiniteDimensional ℂ (ConjugateSpace S) :=
    (finite_iff_finite_conjugateSpace).mpr inferInstance
  have h := Submodule.finrank_add_eq_of_isCompl (diracPlusMinus_isCompl e)
  rw [finrank_diracPlusSubspace, finrank_diracSpinorSpace (finrank_eq_two_of_basis e)] at h; omega
/-- For $T \in \mathrm{SU}_2$, $\tau(T)$ commutes with $\gamma_0$ (`main.tex` line 832). -/
theorem su2_comm_gammaZero (e : Module.Basis (Fin 2) ℂ S) (T : TauCeti.SU2) :
    (sl2DiracRep e (Matrix.specialUnitaryGroup.toSL T) : Module.End ℂ (DiracSpinorSpace S)) *
        gammaMatrix e 0 = gammaMatrix e 0 *
      (sl2DiracRep e (Matrix.specialUnitaryGroup.toSL T) : Module.End ℂ (DiracSpinorSpace S)) := by
  let U := Matrix.specialUnitaryGroup.toSL T
  have hcliff := momentumCliffordMap_sl2MomentumRep e U (momentumBasis e 0)
  rw [show sl2MomentumRep e U • momentumBasis e 0 = momentumBasis e 0 from by
      simpa [massShellBasepoint] using
        (sl2_stabilizer_massShellBasepoint one_ne_zero e U).mpr ⟨T, rfl⟩,
    show momentumCliffordMap (finrank_eq_two_of_basis e) (basisSymplecticIso e)
      (momentumBasis e 0) = gammaMatrix e 0 from by
      rw [gammaMatrix_eq_cliffordMapComplex, momentumCliffordMap_apply]
      simp [momentumBasis_apply, worldBasis_apply]] at hcliff
  change (sl2DiracRep e U : Module.End ℂ _) * gammaMatrix e 0 =
    gammaMatrix e 0 * (sl2DiracRep e U : Module.End ℂ _)
  (conv_rhs => rw [hcliff])
  rw [mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one, mul_one]
theorem su2_mem_diracPlusSubspace (e : Module.Basis (Fin 2) ℂ S) (T : TauCeti.SU2)
    {Ψ : DiracSpinorSpace S} (hΨ : Ψ ∈ diracPlusSubspace e) :
    sl2DiracRep e (Matrix.specialUnitaryGroup.toSL T) • Ψ ∈ diracPlusSubspace e := by
  rw [mem_diracPlusSubspace_iff] at hΨ ⊢
  exact (LinearMap.congr_fun (su2_comm_gammaZero e T) Ψ).symm.trans (congrArg _ hΨ)
theorem su2_mem_diracMinusSubspace (e : Module.Basis (Fin 2) ℂ S) (T : TauCeti.SU2)
    {Ψ : DiracSpinorSpace S} (hΨ : Ψ ∈ diracMinusSubspace e) :
    sl2DiracRep e (Matrix.specialUnitaryGroup.toSL T) • Ψ ∈ diracMinusSubspace e := by
  rw [mem_diracMinusSubspace_iff] at hΨ ⊢
  have hcomm := LinearMap.congr_fun (su2_comm_gammaZero e T) Ψ
  change sl2DiracRep e _ • gammaMatrix e 0 Ψ = gammaMatrix e 0 (sl2DiracRep e _ • Ψ) at hcomm
  rw [← hcomm, hΨ, smul_neg]
/-- Spin-$1/2$ representation of $\mathrm{SU}_2$ on $\mathfrak{S}_+$ (`main.tex` line 856). -/
noncomputable def su2DiracPlusRep (e : Module.Basis (Fin 2) ℂ S) :
    TauCeti.SU2 →* LinearMap.GeneralLinearGroup ℂ (diracPlusSubspace e) where
  toFun T := LinearMap.GeneralLinearGroup.ofLinearEquiv <| LinearEquiv.ofLinearMap
    ((sl2DiracRep e (Matrix.specialUnitaryGroup.toSL T) :
      DiracSpinorSpace S →ₗ[ℂ] _).restrict fun _ ↦ su2_mem_diracPlusSubspace e T)
    ((sl2DiracRep e (Matrix.specialUnitaryGroup.toSL T⁻¹) :
      DiracSpinorSpace S →ₗ[ℂ] _).restrict fun _ ↦ su2_mem_diracPlusSubspace e T⁻¹)
    (LinearMap.ext fun Ψ ↦ Subtype.ext <| by
      change sl2DiracRep e _ • (sl2DiracRep e _ • Ψ.1) = Ψ.1
      rw [← mul_smul, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, one_smul])
    (LinearMap.ext fun Ψ ↦ Subtype.ext <| by
      change sl2DiracRep e _ • (sl2DiracRep e _ • Ψ.1) = Ψ.1
      rw [← mul_smul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one, one_smul])
  map_one' := Units.ext <| LinearMap.ext fun Ψ ↦ Subtype.ext <| by
    change sl2DiracRep e (Matrix.specialUnitaryGroup.toSL 1) • Ψ.1 = Ψ.1
    rw [map_one, map_one, one_smul]
  map_mul' T₁ T₂ := Units.ext <| LinearMap.ext fun Ψ ↦ Subtype.ext <| by
    change sl2DiracRep e (Matrix.specialUnitaryGroup.toSL (T₁ * T₂)) • Ψ.1 =
      sl2DiracRep e _ • (sl2DiracRep e _ • Ψ.1)
    rw [map_mul, map_mul, mul_smul]
theorem coe_su2DiracPlusRep_smul (e : Module.Basis (Fin 2) ℂ S) (T : TauCeti.SU2)
    (Ψ : diracPlusSubspace e) : ((su2DiracPlusRep e T • Ψ : diracPlusSubspace e) :
      DiracSpinorSpace S) = sl2DiracRep e (Matrix.specialUnitaryGroup.toSL T) •
        (Ψ : DiracSpinorSpace S) := by rfl
/-- $\mathrm{SU}_2$-equivariance of $\mathfrak{S}_+ \simeq S$ (`main.tex` line 946). -/
theorem diracPlusEquivSpinor_su2 (e : Module.Basis (Fin 2) ℂ S) (T : TauCeti.SU2)
    (Ψ : diracPlusSubspace e) : diracPlusEquivSpinor e (su2DiracPlusRep e T • Ψ) =
      su2SpinorRep e T • diracPlusEquivSpinor e Ψ := by
  rw [diracPlusEquivSpinor_apply, diracPlusEquivSpinor_apply, coe_su2DiracPlusRep_smul,
    su2SpinorRep_smul, sl2DiracRep_apply, diracSpinorRep_smul]
/-- $\mathrm{SU}_2$-equivariance of $\mathfrak{S}_+ \simeq \overline{S}$ (`main.tex` line 946). -/
theorem diracPlusEquivConjSpinor_su2 (e : Module.Basis (Fin 2) ℂ S) (T : TauCeti.SU2)
    (Ψ : diracPlusSubspace e) : diracPlusEquivConjSpinor e (su2DiracPlusRep e T • Ψ) =
      su2ConjSpinorRep e T • diracPlusEquivConjSpinor e Ψ := by
  rw [diracPlusEquivConjSpinor_apply, diracPlusEquivConjSpinor_apply, coe_su2DiracPlusRep_smul,
    su2ConjSpinorRep_smul, sl2DiracRep_apply, diracSpinorRep_smul]
/-- Diagonal torus action on $(e_1, -\overline{e_2})$ (`main.tex` line 855). -/
theorem su2_torusExp_plus_one (e : Module.Basis (Fin 2) ℂ S) (t : ℝ) :
    su2DiracPlusRep e (TauCeti.SU2.torusExp t) • diracPlusBasis e 0 =
      Complex.exp (t * Complex.I) • diracPlusBasis e 0 := by
  apply Subtype.ext; have h := su2_torusExp_diracBasis e t
  rw [coe_su2DiracPlusRep_smul, SetLike.val_smul, diracPlusBasis_zero, show (e 0, -toConj (e 1)) =
    (e 0, (0 : ConjugateSpace S)) - ((0 : S), toConj (e 1)) by ext <;> simp, smul_sub, h.1,
    h.2.2.2, ← smul_sub]
/-- Diagonal torus action on $(e_2, \overline{e_1})$ (`main.tex` line 855). -/
theorem su2_torusExp_plus_two (e : Module.Basis (Fin 2) ℂ S) (t : ℝ) :
    su2DiracPlusRep e (TauCeti.SU2.torusExp t) • diracPlusBasis e 1 =
      Complex.exp (-(t * Complex.I)) • diracPlusBasis e 1 := by
  apply Subtype.ext; have h := su2_torusExp_diracBasis e t
  rw [coe_su2DiracPlusRep_smul, SetLike.val_smul, diracPlusBasis_one, show (e 1, toConj (e 0)) =
    (e 1, (0 : ConjugateSpace S)) + ((0 : S), toConj (e 0)) by ext <;> simp, smul_add, h.2.1,
    h.2.2.1, ← smul_add]
theorem su2DiracPlusRep_trace_torusExp (e : Module.Basis (Fin 2) ℂ S) (t : ℝ) :
    LinearMap.trace ℂ (diracPlusSubspace e)
        (su2DiracPlusRep e (TauCeti.SU2.torusExp t) : Module.End ℂ (diracPlusSubspace e)) =
      Complex.exp (t * Complex.I) + Complex.exp (-(t * Complex.I)) := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (diracPlusBasis e), Matrix.trace_fin_two]
  have hdiag (i : Fin 2) (c : ℂ) (hc : su2DiracPlusRep e (TauCeti.SU2.torusExp t) •
      diracPlusBasis e i = c • diracPlusBasis e i) : LinearMap.toMatrix (diracPlusBasis e)
      (diracPlusBasis e) (su2DiracPlusRep e (TauCeti.SU2.torusExp t) : Module.End ℂ _) i i = c := by
    rw [LinearMap.toMatrix_apply, show (su2DiracPlusRep e (TauCeti.SU2.torusExp t) :
      Module.End ℂ _) (diracPlusBasis e i) = c • diracPlusBasis e i from hc, map_smul,
      Module.Basis.repr_self]; simp
  rw [hdiag 0 _ (su2_torusExp_plus_one e t), hdiag 1 _ (su2_torusExp_plus_two e t)]
end EigenspaceTheory

section NormedSU2
private noncomputable def mkFiniteContRep {G V : Type*} [Group G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : G →* LinearMap.GeneralLinearGroup ℂ V) : ContRepresentation ℂ G V where
  toMonoidHom :=
    { toFun := fun g ↦ ((ρ g : LinearMap.GeneralLinearGroup ℂ V) : V →ₗ[ℂ] V).toContinuousLinearMap
      map_one' := ContinuousLinearMap.ext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp }
private lemma continuous_su2_of_basis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] (b : Module.Basis (Fin 2) ℂ V) (f : TauCeti.SU2 → (V →L[ℂ] V))
    (a : TauCeti.SU2 → Fin 2 → Fin 2 → ℂ) (ha : ∀ i j, Continuous (fun T ↦ a T i j))
    (hact : ∀ T j, f T (b j) = a T 0 j • b 0 + a T 1 j • b 1) : Continuous f := by
  let c (i j : Fin 2) : V →L[ℂ] V := (b.coord j).toContinuousLinearMap.smulRight (b i)
  rw [show f = fun T ↦ a T 0 0 • c 0 0 + a T 0 1 • c 0 1 + (a T 1 0 • c 1 0 + a T 1 1 • c 1 1)
    from funext fun T ↦ ContinuousLinearMap.ext fun v ↦ by
      have hv := (b.sum_repr v).symm; rw [Fin.sum_univ_two] at hv
      conv_lhs => rw [hv, map_add, map_smul, map_smul, hact T 0, hact T 1]
      simp only [c, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply]; module]
  exact (((ha 0 0).smul continuous_const).add ((ha 0 1).smul continuous_const)).add
    (((ha 1 0).smul continuous_const).add ((ha 1 1).smul continuous_const))
variable {S : Type*} [NormedAddCommGroup S] [NormedSpace ℂ S]
private lemma finite_spinor (e : Module.Basis (Fin 2) ℂ S) : FiniteDimensional ℂ S :=
  Module.finite_of_finrank_pos (by rw [finrank_eq_two_of_basis e]; decide)
private lemma finite_conjSpinor (e : Module.Basis (Fin 2) ℂ S) :
    FiniteDimensional ℂ (ConjugateSpace S) :=
  have := finite_spinor e; (finite_iff_finite_conjugateSpace).mpr inferInstance
/-- Continuous $\mathrm{SU}_2$-representation on $S$. -/
noncomputable def su2SpinorContRep (e : Module.Basis (Fin 2) ℂ S) :
    ContRepresentation ℂ TauCeti.SU2 S := have := finite_spinor e; mkFiniteContRep (su2SpinorRep e)
@[simp] theorem su2SpinorContRep_apply (e : Module.Basis (Fin 2) ℂ S) (T : TauCeti.SU2) (v : S) :
    su2SpinorContRep e T v = su2SpinorRep e T • v := by rfl
/-- Continuous $\mathrm{SU}_2$-representation on $\overline{S}$. -/
noncomputable def su2ConjSpinorContRep (e : Module.Basis (Fin 2) ℂ S) :
    ContRepresentation ℂ TauCeti.SU2 (ConjugateSpace S) :=
  have := finite_conjSpinor e; mkFiniteContRep (su2ConjSpinorRep e)
@[simp] theorem su2ConjSpinorContRep_apply (e : Module.Basis (Fin 2) ℂ S) (T : TauCeti.SU2)
    (w : ConjugateSpace S) : su2ConjSpinorContRep e T w = su2ConjSpinorRep e T • w := by rfl
theorem continuous_su2SpinorContRep (e : Module.Basis (Fin 2) ℂ S) :
    Continuous (su2SpinorContRep e) := by
  have := finite_spinor e
  refine continuous_su2_of_basis e _ (fun T i j ↦ (T : Matrix (Fin 2) (Fin 2) ℂ) i j)
    (fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val))
    fun T j ↦ by
      change su2SpinorRep e T • e j = _
      rw [su2SpinorRep_smul, sl2EquivSpecialLinearS_apply_basis, Fin.sum_univ_two]
      simp [Matrix.specialUnitaryGroup.coe_toSL]
theorem continuous_su2ConjSpinorContRep (e : Module.Basis (Fin 2) ℂ S) :
    Continuous (su2ConjSpinorContRep e) := by
  have := finite_conjSpinor e
  refine continuous_su2_of_basis (conjBasis e) _
    (fun T i j ↦ starRingEnd ℂ ((T : Matrix (Fin 2) (Fin 2) ℂ) i j))
    (fun i j ↦ continuous_star.comp ((continuous_apply j).comp
      ((continuous_apply i).comp continuous_subtype_val))) fun T j ↦ by
      change su2ConjSpinorRep e T • conjBasis e j = _
      simp [su2ConjSpinorRep_smul, conjBasis_apply, conjSL_smul_toConj, toConj_add, toConj_smul,
        sl2EquivSpecialLinearS_apply_basis, Matrix.specialUnitaryGroup.coe_toSL, Fin.sum_univ_two]
variable [TopologicalSpace (worldSubspace S)] [IsTopologicalAddGroup (worldSubspace S)]
  [ContinuousSMul ℝ (worldSubspace S)] [T2Space (worldSubspace S)]
private lemma finite_diracPlus (e : Module.Basis (Fin 2) ℂ S) :
    FiniteDimensional ℂ (diracPlusSubspace e) :=
  Module.finite_of_finrank_pos (by rw [finrank_diracPlusSubspace e]; decide)
/-- Continuous linear isomorphism $\mathfrak{S}_+ \simeq_L S$. -/
noncomputable def diracPlusEquivSpinorCLE (e : Module.Basis (Fin 2) ℂ S) :
    diracPlusSubspace e ≃L[ℂ] S :=
  have := finite_spinor e; have := finite_diracPlus e
  (diracPlusEquivSpinor e).toContinuousLinearEquiv
@[simp] theorem diracPlusEquivSpinorCLE_apply (e : Module.Basis (Fin 2) ℂ S)
    (Ψ : diracPlusSubspace e) : diracPlusEquivSpinorCLE e Ψ = diracPlusEquivSpinor e Ψ := by rfl
/-- Continuous linear isomorphism $\mathfrak{S}_+ \simeq_L \overline{S}$. -/
noncomputable def diracPlusEquivConjSpinorCLE (e : Module.Basis (Fin 2) ℂ S) :
    diracPlusSubspace e ≃L[ℂ] ConjugateSpace S :=
  have := finite_conjSpinor e; have := finite_diracPlus e
  (diracPlusEquivConjSpinor e).toContinuousLinearEquiv
@[simp] theorem diracPlusEquivConjSpinorCLE_apply (e : Module.Basis (Fin 2) ℂ S)
    (Ψ : diracPlusSubspace e) :
    diracPlusEquivConjSpinorCLE e Ψ = diracPlusEquivConjSpinor e Ψ := by rfl
/-- Continuous spin-$1/2$ $\mathrm{SU}_2$-representation on $\mathfrak{S}_+$. -/
noncomputable def su2DiracPlusContRep (e : Module.Basis (Fin 2) ℂ S) :
    ContRepresentation ℂ TauCeti.SU2 (diracPlusSubspace e) :=
  have := finite_diracPlus e; mkFiniteContRep (su2DiracPlusRep e)
@[simp] theorem su2DiracPlusContRep_apply (e : Module.Basis (Fin 2) ℂ S) (T : TauCeti.SU2)
    (Ψ : diracPlusSubspace e) : su2DiracPlusContRep e T Ψ = su2DiracPlusRep e T • Ψ := by rfl
/-- Isomorphism of continuous $\mathrm{SU}_2$-representations $\mathfrak{S}_+ \simeq S$ (`L946`). -/
noncomputable def diracPlusEquivSpinorContRep (e : Module.Basis (Fin 2) ℂ S) :
    (su2DiracPlusContRep e).Equiv (su2SpinorContRep e) :=
  ContRepresentation.Equiv.mk (diracPlusEquivSpinorCLE e) fun T ↦
    ContinuousLinearMap.ext fun Ψ ↦ diracPlusEquivSpinor_su2 e T Ψ
@[simp] theorem diracPlusEquivSpinorContRep_toContinuousLinearEquiv (e : Module.Basis (Fin 2) ℂ S) :
    (diracPlusEquivSpinorContRep e).toContinuousLinearEquiv = diracPlusEquivSpinorCLE e := by rfl
/-- Isomorphism of continuous $\mathrm{SU}_2$-representations $\mathfrak{S}_+ \simeq \overline{S}$
(`main.tex` line 946). -/
noncomputable def diracPlusEquivConjSpinorContRep (e : Module.Basis (Fin 2) ℂ S) :
    (su2DiracPlusContRep e).Equiv (su2ConjSpinorContRep e) :=
  ContRepresentation.Equiv.mk (diracPlusEquivConjSpinorCLE e) fun T ↦
    ContinuousLinearMap.ext fun Ψ ↦ diracPlusEquivConjSpinor_su2 e T Ψ
@[simp] theorem diracPlusEquivConjSpinorContRep_toContinuousLinearEquiv
    (e : Module.Basis (Fin 2) ℂ S) : (diracPlusEquivConjSpinorContRep e).toContinuousLinearEquiv =
      diracPlusEquivConjSpinorCLE e := by rfl
theorem continuous_su2DiracPlusContRep (e : Module.Basis (Fin 2) ℂ S) :
    Continuous (su2DiracPlusContRep e) := by
  let φ := diracPlusEquivSpinorCLE e
  rw [show (su2DiracPlusContRep e : TauCeti.SU2 → (diracPlusSubspace e →L[ℂ] diracPlusSubspace e)) =
      fun T ↦ (φ.symm.toContinuousLinearMap.comp (su2SpinorContRep e T)).comp
        φ.toContinuousLinearMap from funext fun T ↦ ContinuousLinearMap.ext fun Ψ ↦ φ.injective <|
    by simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply]
       exact DFunLike.congr_fun ((diracPlusEquivSpinorContRep e).isIntertwining T) Ψ]
  exact ((ContinuousLinearMap.compL ℂ _ _ _).flip φ.toContinuousLinearMap).continuous.comp
    ((ContinuousLinearMap.compL ℂ _ _ _ φ.symm.toContinuousLinearMap).continuous.comp
      (continuous_su2SpinorContRep e))
/-- **Spin-$1/2$ character on the maximal torus (`main.tex` lines 853--856)**:
$\chi_{\mathfrak{S}_+}(\mathrm{diag}(e^{it}, e^{-it})) = e^{it} + e^{-it}$. -/
theorem su2DiracPlusContRep_character_torusExp (e : Module.Basis (Fin 2) ℂ S) (t : ℝ) :
    (@ContRepresentation.character ℂ TauCeti.SU2 (diracPlusSubspace e) _ _ _ _ _ _
        (Module.finite_of_finrank_pos (by rw [finrank_diracPlusSubspace e]; decide))
        (su2DiracPlusContRep e) (continuous_su2DiracPlusContRep e))
      (TauCeti.SU2.torusExp t) = Complex.exp (t * Complex.I) + Complex.exp (-(t * Complex.I)) := by
  have := finite_diracPlus e
  rw [ContRepresentation.character_apply]; exact su2DiracPlusRep_trace_torusExp e t
theorem su2DiracPlusContRep_character_torusExp_eq_two_cos (e : Module.Basis (Fin 2) ℂ S) (t : ℝ) :
    (@ContRepresentation.character ℂ TauCeti.SU2 (diracPlusSubspace e) _ _ _ _ _ _
        (Module.finite_of_finrank_pos (by rw [finrank_diracPlusSubspace e]; decide))
        (su2DiracPlusContRep e) (continuous_su2DiracPlusContRep e))
      (TauCeti.SU2.torusExp t) = 2 * (Real.cos t : ℂ) := by
  rw [su2DiracPlusContRep_character_torusExp]; have htr := TauCeti.SU2.trace_torusExp t
  rw [TauCeti.SU2.coe_torusExp, Matrix.trace_diagonal, Fin.sum_univ_two] at htr; exact htr
end NormedSU2
end DiracEigenspaces

/-! ### 6. Joint non-vacuity check on `Fin 2 → ℂ` -/
section NonVacuity
private lemma massShell_fin2_nonvacuous :
    let _ : TopologicalSpace (worldSubspace (Fin 2 → ℂ)) := moduleTopology ℝ _
    have _ : IsModuleTopology ℝ (worldSubspace (Fin 2 → ℂ)) := ⟨rfl⟩
    have _ : IsTopologicalAddGroup (worldSubspace (Fin 2 → ℂ)) :=
      IsModuleTopology.isTopologicalAddGroup ℝ _
    have _ : ContinuousSMul ℝ (worldSubspace (Fin 2 → ℂ)) := IsModuleTopology.toContinuousSMul ℝ _
    have _ : T2Space (worldSubspace (Fin 2 → ℂ)) := TauCeti.t2Space_moduleTopology
    have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
    let e := Pi.basisFun ℂ (Fin 2)
    IsManifold (𝓡 3) ∞ (MassShell (Fin 2 → ℂ) 1 e) ∧
      ContMDiffSMul 𝓘(ℝ, Matrix.SpecialLinearGroup.Model (Fin 2) ℂ) (𝓡 3) ω
        (Matrix.SpecialLinearGroup (Fin 2) ℂ) (MassShell (Fin 2 → ℂ) 1 e) ∧
      Module.finrank ℂ (diracPlusSubspace e) = 2 ∧
      Nonempty ((su2DiracPlusContRep e).Equiv (su2SpinorContRep e)) ∧
      Nonempty ((su2DiracPlusContRep e).Equiv (su2ConjSpinorContRep e)) := by
  let _ : TopologicalSpace (worldSubspace (Fin 2 → ℂ)) := moduleTopology ℝ _
  have _ : IsModuleTopology ℝ (worldSubspace (Fin 2 → ℂ)) := ⟨rfl⟩
  have _ : IsTopologicalAddGroup (worldSubspace (Fin 2 → ℂ)) :=
    IsModuleTopology.isTopologicalAddGroup ℝ _
  have _ : ContinuousSMul ℝ (worldSubspace (Fin 2 → ℂ)) := IsModuleTopology.toContinuousSMul ℝ _
  have _ : T2Space (worldSubspace (Fin 2 → ℂ)) := TauCeti.t2Space_moduleTopology
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let e := Pi.basisFun ℂ (Fin 2)
  exact ⟨inferInstance, inferInstance, finrank_diracPlusSubspace e,
    ⟨diracPlusEquivSpinorContRep e⟩, ⟨diracPlusEquivConjSpinorContRep e⟩⟩
end NonVacuity

end Papers.arxiv_2204_12842
