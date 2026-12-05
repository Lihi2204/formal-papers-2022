module

/- Source paper attribution (adapted work):
Muriel Felipe Pérez-Ortiz, Tyron Lardy, Rianne de Heide, Peter D. Grünwald,
"E-statistics, group invariance and anytime valid testing",
arXiv:2208.07610 (https://arxiv.org/abs/2208.07610, DOI: https://doi.org/10.1214/24-aos2394).
Copyright © 2022–2024 the authors. Licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/,
legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
Provided without warranty (CC BY 4.0 Section 5). Adapted as an AI-generated Lean 4 formalization;
no endorsement by the authors is implied. -/

public import Mathlib.GroupTheory.Solvable
public import TauCeti.GroupTheory.Amenable.Basic
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Topology
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Basic
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Cholesky
public import TauCeti.Probability.Distributions.Wishart.Bartlett

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.GroupTheory.Amenable.Discrete
import TauCeti.GroupTheory.Amenable.Extension
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Solvable
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# The Positive-Diagonal Lower-Triangular Group, Haar Measure, and Bartlett Law

This module formalizes the group-theoretic, Haar-measure, and Bartlett-Cholesky foundations
underlying Section 6.1 and Appendix A of Pérez-Ortiz, Lardy, de Heide, and Grünwald
(arXiv:2208.07610):

1. **The positive-diagonal lower-triangular group `LT⁺(d)` (`TauCeti.PosDiagLowerTriangular d`)**:
   its topological group structure, solvability (`Group.IsSolvable`), and amenability
   (`TauCeti.Amenable`).
2. **Explicit left Haar measure, modular function, and maximal invariant parameter**:
   the linear maps `ltPosLeftMulLinear` and `ltPosRightMulLinear` with their explicit
   determinants, the left Haar measure `ltPosLeftHaar d` on lower-triangular coordinates with
   density `∏ i, L_{ii}^{-(i+1)}`, its left-invariance (`ltPosLeftHaar_map_leftMul`) and
   right-multiplication modular factor `ltPosModularFactor A = ∏ i, A_{ii}^{2i + 1 - d}`
   (`ltPosLeftHaar_map_rightMul`, `lintegral_ltPosLeftHaar_rightMul_inv`,
   `ltPosLeftHaar_map_rightMul_inv`), and maximal invariance of `δ(μ, Λ) = Λ⁻¹ *ᵥ μ`
   under `(L, (μ, Λ)) ↦ (L *ᵥ μ, L * Λ)`.
3. **Bartlett law Haar density and Cholesky factor of `I + M Mᵀ`**:
   the Bartlett law `bartlettLaw d n`, its rescaled version `scaledBartlettLaw d n`, its exact
   density `bartlettHaarDensity d n` with respect to `ltPosLeftHaar d`
   (`bartlettLaw_eq_withDensity_ltPosLeftHaar`), positive definiteness of `I + M Mᵀ`
   (`posDef_one_add_vecMulVec`), and its Cholesky factor `choleskyOneAddOuter M`.

## Main declarations

* `Papers.«arxiv-2208.07610».instGroupPosDiagLowerTriangular`,
  `Papers.«arxiv-2208.07610».instIsTopologicalGroupPosDiagLowerTriangular`,
  `Papers.«arxiv-2208.07610».instIsSolvablePosDiagLowerTriangular`,
  `Papers.«arxiv-2208.07610».instAmenablePosDiagLowerTriangular`.
* `Papers.«arxiv-2208.07610».ltPosLeftMulLinear`, `Papers.«arxiv-2208.07610».ltPosRightMulLinear`,
  `Papers.«arxiv-2208.07610».det_ltPosLeftMulLinear`,
  `Papers.«arxiv-2208.07610».det_ltPosRightMulLinear`.
* `Papers.«arxiv-2208.07610».ltPosLeftHaarWeight`, `Papers.«arxiv-2208.07610».ltPosLeftHaar`,
  `Papers.«arxiv-2208.07610».ltPosModularFactor`,
  `Papers.«arxiv-2208.07610».ltPosLeftHaar_map_leftMul`,
  `Papers.«arxiv-2208.07610».ltPosLeftHaar_map_rightMul`,
  `Papers.«arxiv-2208.07610».lintegral_ltPosLeftHaar_rightMul_inv`,
  `Papers.«arxiv-2208.07610».ltPosLeftHaar_map_rightMul_inv`.
* `Papers.«arxiv-2208.07610».ltPosParamAction`, `Papers.«arxiv-2208.07610».ltPosMaxInvParam`,
  `Papers.«arxiv-2208.07610».ltPosMaxInvParam_isMaximalInvariant`.
* `Papers.«arxiv-2208.07610».bartlettLaw`, `Papers.«arxiv-2208.07610».scaledBartlettLaw`,
  `Papers.«arxiv-2208.07610».bartlettHaarDensity`,
  `Papers.«arxiv-2208.07610».bartlettLaw_eq_withDensity_ltPosLeftHaar`,
  `Papers.«arxiv-2208.07610».posDef_one_add_vecMulVec`,
  `Papers.«arxiv-2208.07610».choleskyOneAddOuter`,
  `Papers.«arxiv-2208.07610».choleskyOneAddOuter_mul_transpose`.

## Source correspondence

* `HaarPaper.tex`:
  - `sec:lower_triang`, `eq:lowertriangulargroupaction`:
    `instGroupPosDiagLowerTriangular`,
    `instIsTopologicalGroupPosDiagLowerTriangular`,
    `instIsSolvablePosDiagLowerTriangular`,
    `instAmenablePosDiagLowerTriangular`,
    `ltPosParamAction`, `ltPosMaxInvParam`,
    `ltPosMaxInvParam_isMaximalInvariant`.
  - `sec:deriv-likel-ratios`, `prop:triangular_maxinv_distr` (Haar measure, modular factor,
    Bartlett law density, and Cholesky setup):
    `ltPosLeftHaar`, `ltPosLeftHaar_map_leftMul`,
    `ltPosLeftHaar_map_rightMul`,
    `lintegral_ltPosLeftHaar_rightMul_inv`,
    `ltPosLeftHaar_map_rightMul_inv`,
    `bartlettLaw`, `scaledBartlettLaw`,
    `bartlettLaw_eq_withDensity_ltPosLeftHaar`,
    `choleskyOneAddOuter`,
    `choleskyOneAddOuter_mul_transpose`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Matrix Nat

namespace Papers.arxiv_2208_07610

/-! ### Part 1: Topological Group Structure, Solvability, and Amenability of `LT⁺(d)` -/

section GroupStructure

variable {d : ℕ}

/-- Group structure on `TauCeti.PosDiagLowerTriangular d` (`LT⁺(d)`) under matrix multiplication. -/
scoped instance instGroupPosDiagLowerTriangular : Group (PosDiagLowerTriangular d) where
  one := ⟨1, Matrix.blockTriangular_one, fun _ ↦ by simp⟩
  mul A B := ⟨A.1 * B.1, A.2.1.mul B.2.1, fun i ↦ by
    rw [Matrix.mul_apply_diag_of_isLowerTriangular A.2.1 B.2.1]
    exact mul_pos (A.2.2 i) (B.2.2 i)⟩
  inv A :=
    have hdet : IsUnit A.1.det := by
      rw [Matrix.det_of_isLowerTriangular A.1 A.2.1, isUnit_iff_ne_zero]
      exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (A.2.2 i).ne'
    let _ : Invertible A.1 := Matrix.invertibleOfIsUnitDet A.1 hdet
    ⟨A.1⁻¹, Matrix.blockTriangular_inv_of_blockTriangular A.2.1, fun i ↦ by
      have hinv_tri : A.1⁻¹.IsLowerTriangular :=
        Matrix.blockTriangular_inv_of_blockTriangular A.2.1
      have hmul : A.1⁻¹ i i * A.1 i i = 1 := by
        rw [← Matrix.mul_apply_diag_of_isLowerTriangular hinv_tri A.2.1,
          Matrix.nonsing_inv_mul A.1 hdet, Matrix.one_apply_eq]
      rw [eq_inv_of_mul_eq_one_left hmul]
      exact inv_pos.mpr (A.2.2 i)⟩
  mul_assoc A B C := Subtype.ext (Matrix.mul_assoc A.1 B.1 C.1)
  one_mul A := Subtype.ext (Matrix.one_mul A.1)
  mul_one A := Subtype.ext (Matrix.mul_one A.1)
  inv_mul_cancel A := Subtype.ext <| Matrix.nonsing_inv_mul A.1 <| by
    rw [Matrix.det_of_isLowerTriangular A.1 A.2.1, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (A.2.2 i).ne'

@[scoped simp]
theorem coe_one_ltPos : ((1 : PosDiagLowerTriangular d).1 : Matrix (Fin d) (Fin d) ℝ) = 1 :=
  rfl

@[scoped simp, scoped grind =]
theorem coe_mul_ltPos (A B : PosDiagLowerTriangular d) : (A * B).1 = A.1 * B.1 :=
  rfl

@[scoped simp, scoped grind =]
theorem coe_inv_ltPos (A : PosDiagLowerTriangular d) : A⁻¹.1 = A.1⁻¹ :=
  rfl

/-- Every element of `PosDiagLowerTriangular d` has strictly positive determinant. -/
theorem det_pos_ltPos (A : PosDiagLowerTriangular d) : 0 < A.1.det := by
  rw [Matrix.det_of_isLowerTriangular A.1 A.2.1]
  exact Finset.prod_pos fun i _ ↦ A.2.2 i

/-- Every element of `PosDiagLowerTriangular d` has unit determinant. -/
theorem isUnit_det_ltPos (A : PosDiagLowerTriangular d) : IsUnit A.1.det :=
  isUnit_iff_ne_zero.mpr (det_pos_ltPos A).ne'

/-- Entrywise diagonal formula for the inverse in `LT⁺(d)`. -/
@[scoped simp, scoped grind =]
theorem inv_apply_diag_ltPos (A : PosDiagLowerTriangular d) (i : Fin d) :
    A⁻¹.1 i i = (A.1 i i)⁻¹ := by
  have hmul : A⁻¹.1 i i * A.1 i i = 1 := by
    rw [← Matrix.mul_apply_diag_of_isLowerTriangular A⁻¹.2.1 A.2.1, ← coe_mul_ltPos,
      inv_mul_cancel, coe_one_ltPos, Matrix.one_apply_eq]
  exact eq_inv_of_mul_eq_one_left hmul

/-- Continuous topological group structure on `TauCeti.PosDiagLowerTriangular d`. -/
scoped instance instIsTopologicalGroupPosDiagLowerTriangular :
    IsTopologicalGroup (PosDiagLowerTriangular d) where
  continuous_mul := by
    refine continuous_induced_rng.2 ?_
    exact (continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)
  continuous_inv := by
    refine continuous_induced_rng.2 ?_
    have hdet : ∀ A : PosDiagLowerTriangular d, A.1.det ≠ 0 :=
      fun A ↦ (det_pos_ltPos A).ne'
    have hcont : Continuous (fun A : PosDiagLowerTriangular d ↦ (A.1.det)⁻¹ • A.1.adjugate) :=
      (continuous_subtype_val.matrix_det.inv₀ hdet).smul continuous_subtype_val.matrix_adjugate
    refine hcont.congr fun A ↦ ?_
    change (A.1.det)⁻¹ • A.1.adjugate = A⁻¹.1
    rw [coe_inv_ltPos, Matrix.inv_def, Ring.inverse_eq_inv']

/-- Injective group homomorphism embedding `LT⁺(d)` into the upper-triangular group `B_d(ℝ)`
by sending `L ↦ (L⁻¹)ᵀ`. -/
def toUpperTriangularGroup (d : ℕ) :
    PosDiagLowerTriangular d →* upperTriangularGroup (Fin d) ℝ where
  toFun L :=
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (L⁻¹.1ᵀ) (by
        rw [Matrix.det_transpose]; exact (det_pos_ltPos L⁻¹).ne'),
      UpperTriangularGroup.mem_iff.mpr fun i j hij ↦ L⁻¹.2.1 hij⟩
  map_one' := by
    ext i j
    simp [Matrix.GeneralLinearGroup.mkOfDetNeZero, Matrix.one_apply, eq_comm]
  map_mul' A B := by
    ext i j
    change ((A * B)⁻¹.1ᵀ) i j = (A⁻¹.1ᵀ * B⁻¹.1ᵀ) i j
    have hmul : (A * B)⁻¹.1 = B⁻¹.1 * A⁻¹.1 := by rw [mul_inv_rev, coe_mul_ltPos]
    rw [hmul, Matrix.transpose_mul]

/-- The embedding `toUpperTriangularGroup` is injective. -/
theorem toUpperTriangularGroup_injective (d : ℕ) :
    Function.Injective (toUpperTriangularGroup d) := by
  intro A B h
  have hmat : A⁻¹.1ᵀ = B⁻¹.1ᵀ := by
    ext i j
    simpa [toUpperTriangularGroup, Matrix.GeneralLinearGroup.mkOfDetNeZero] using
      congrArg (fun g : upperTriangularGroup (Fin d) ℝ ↦
        ((g : Matrix.GeneralLinearGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) i j) h
  have hinv : A⁻¹ = B⁻¹ := Subtype.ext (Matrix.transpose_injective hmat)
  exact inv_injective hinv

/-- `LT⁺(d)` is a solvable group (it embeds into the solvable upper-triangular group `B_d(ℝ)`). -/
scoped instance instIsSolvablePosDiagLowerTriangular :
    Group.IsSolvable (PosDiagLowerTriangular d) :=
  Group.isSolvable_of_isSolvable_injective (toUpperTriangularGroup_injective d)

/-- Every solvable abstract group is amenable in the discrete topology. -/
private lemma amenable_discrete_of_isSolvable {G : Type*} [Group G] [Group.IsSolvable G] :
    let _ : TopologicalSpace G := ⊥
    let _ := discreteTopology_bot G
    Amenable G := by
  obtain ⟨n, hn⟩ := ‹Group.IsSolvable G›.solvable
  have hstep : ∀ k : ℕ, k ≤ n →
      let _ : TopologicalSpace (Subgroup.derivedSeries G (n - k)) := ⊥
      let _ := discreteTopology_bot (Subgroup.derivedSeries G (n - k))
      Amenable (Subgroup.derivedSeries G (n - k)) := by
    intro k hk
    induction k with
    | zero =>
      let _ : TopologicalSpace (Subgroup.derivedSeries G (n - 0)) := ⊥
      let _ := discreteTopology_bot (Subgroup.derivedSeries G (n - 0))
      have hsub : Subsingleton (Subgroup.derivedSeries G (n - 0)) := by
        rw [Nat.sub_zero, hn]
        exact ⟨fun a b ↦ Subtype.ext (by
          rw [Subgroup.mem_bot.mp a.2, Subgroup.mem_bot.mp b.2])⟩
      let _ : CommGroup (Subgroup.derivedSeries G (n - 0)) :=
        { mul_comm := fun _ _ ↦ Subsingleton.elim _ _ }
      exact Amenable.of_commGroup
    | succ k ih =>
      have hk' : k ≤ n := Nat.le_of_succ_le hk
      let H := Subgroup.derivedSeries G (n - (k + 1))
      let K := Subgroup.derivedSeries G (n - k)
      have hsucc : n - k = n - (k + 1) + 1 := by omega
      have hKle : K ≤ H := by
        dsimp only [K, H]; rw [hsucc]; exact Subgroup.commutator_le_self _
      let N : Subgroup H := K.subgroupOf H
      have hNnorm : N.Normal := by
        constructor
        intro a ha g
        change (g * a * g⁻¹ : H).1 ∈ K
        have hKnorm : K.Normal := Subgroup.derivedSeries_normal G (n - k)
        exact hKnorm.conj_mem a.1 ha g.1
      have hK_am :
          let _ : TopologicalSpace K := ⊥
          let _ := discreteTopology_bot K
          Amenable K := ih hk'
      let _ : TopologicalSpace H := ⊥
      let _ := discreteTopology_bot H
      let _ : TopologicalSpace K := ⊥
      let _ := discreteTopology_bot K
      let _ : TopologicalSpace (H ⧸ N) := ⊥
      let _ := discreteTopology_bot (H ⧸ N)
      have hQcomm : ∀ x y : H ⧸ N, x * y = y * x := by
        intro x y
        induction x using QuotientGroup.induction_on with
        | H a =>
          induction y using QuotientGroup.induction_on with
          | H b =>
            rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq]
            change ((a * b)⁻¹ * (b * a) : H).1 ∈ K
            have hcomm : b.1⁻¹ * a.1⁻¹ * (b.1⁻¹)⁻¹ * (a.1⁻¹)⁻¹ ∈ ⁅H, H⁆ :=
              Subgroup.commutator_mem_commutator (inv_mem b.2) (inv_mem a.2)
            have hKeq : ⁅H, H⁆ = K := by
              dsimp only [K, H]; rw [hsucc, Subgroup.derivedSeries_succ]
            rw [hKeq] at hcomm
            have heq : ((a * b)⁻¹ * (b * a) : H).1 = b.1⁻¹ * a.1⁻¹ * (b.1⁻¹)⁻¹ * (a.1⁻¹)⁻¹ := by
              simp only [Subgroup.coe_mul, InvMemClass.coe_inv, mul_inv_rev, inv_inv, mul_assoc]
            rw [heq]
            exact hcomm
      let _ : CommGroup (H ⧸ N) := { mul_comm := hQcomm }
      have hQ_am : Amenable (H ⧸ N) := Amenable.of_commGroup
      let ψ : K →* H := Subgroup.inclusion hKle
      have hker : (QuotientGroup.mk' N).ker ≤ ψ.range := by
        intro x hx
        rw [QuotientGroup.ker_mk'] at hx
        exact ⟨⟨x.1, hx⟩, rfl⟩
      exact Amenable.of_ker_le_range ψ (QuotientGroup.mk' N) hker
  have htop := hstep n le_rfl
  rw [Nat.sub_self, Subgroup.derivedSeries_zero] at htop
  let _ : TopologicalSpace G := ⊥
  let _ := discreteTopology_bot G
  let _ : TopologicalSpace (⊤ : Subgroup G) := ⊥
  let _ := discreteTopology_bot (⊤ : Subgroup G)
  let e : (⊤ : Subgroup G) →ₜ* G :=
    ⟨(Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toMonoidHom, continuous_of_discreteTopology⟩
  exact Amenable.of_denseRange e (Subgroup.topEquiv.surjective.denseRange)

/-- `LT⁺(d)` is an amenable topological group. -/
scoped instance instAmenablePosDiagLowerTriangular : Amenable (PosDiagLowerTriangular d) :=
  Amenable.of_discrete amenable_discrete_of_isSolvable

end GroupStructure

/-! ### Part 2: Explicit Left Haar Measure, Modular Function, and Maximal Invariant Parameter -/

section HaarMeasureAndAction

variable {d : ℕ}

/-- Coordinatewise left multiplication `x ↦ lowerTriangleCoords (A * lowerTriangleMatrix x)`
for `A ∈ LT⁺(d)`, as a linear endomorphism of `lowerTriangle d → ℝ`. -/
def ltPosLeftMulLinear (A : PosDiagLowerTriangular d) :
    (lowerTriangle d → ℝ) →ₗ[ℝ] (lowerTriangle d → ℝ) where
  toFun x ij := (A.1 * lowerTriangleMatrix d x) ij.1.1 ij.1.2
  map_add' x y := by
    funext ij
    simp only [map_add, Matrix.mul_add, Matrix.add_apply, Pi.add_apply]
  map_smul' c x := by
    funext ij
    simp only [map_smul, Matrix.mul_smul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]

/-- Coordinatewise right multiplication `x ↦ lowerTriangleCoords (lowerTriangleMatrix x * A)`
for `A ∈ LT⁺(d)`, as a linear endomorphism of `lowerTriangle d → ℝ`. -/
def ltPosRightMulLinear (A : PosDiagLowerTriangular d) :
    (lowerTriangle d → ℝ) →ₗ[ℝ] (lowerTriangle d → ℝ) where
  toFun x ij := (lowerTriangleMatrix d x * A.1) ij.1.1 ij.1.2
  map_add' x y := by
    funext ij
    simp only [map_add, Matrix.add_mul, Matrix.add_apply, Pi.add_apply]
  map_smul' c x := by
    funext ij
    simp only [map_smul, Matrix.smul_mul, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul,
      RingHom.id_apply]

@[simp, grind =]
theorem ltPosLeftMulLinear_apply (A : PosDiagLowerTriangular d)
    (x : lowerTriangle d → ℝ) (ij : lowerTriangle d) :
    ltPosLeftMulLinear A x ij = (A.1 * lowerTriangleMatrix d x) ij.1.1 ij.1.2 := by
  rfl

@[simp, grind =]
theorem ltPosRightMulLinear_apply (A : PosDiagLowerTriangular d)
    (x : lowerTriangle d → ℝ) (ij : lowerTriangle d) :
    ltPosRightMulLinear A x ij = (lowerTriangleMatrix d x * A.1) ij.1.1 ij.1.2 := by
  rfl

@[simp]
theorem lowerTriangleMatrix_ltPosLeftMulLinear (A : PosDiagLowerTriangular d)
    (x : lowerTriangle d → ℝ) :
    lowerTriangleMatrix d (ltPosLeftMulLinear A x) = A.1 * lowerTriangleMatrix d x :=
  lowerTriangleMatrix_entries (A.2.1.mul (isLowerTriangular_lowerTriangleMatrix x))

@[simp]
theorem lowerTriangleMatrix_ltPosRightMulLinear (A : PosDiagLowerTriangular d)
    (x : lowerTriangle d → ℝ) :
    lowerTriangleMatrix d (ltPosRightMulLinear A x) = lowerTriangleMatrix d x * A.1 :=
  lowerTriangleMatrix_entries ((isLowerTriangular_lowerTriangleMatrix x).mul A.2.1)

theorem ltPosLeftMulLinear_diag (A : PosDiagLowerTriangular d)
    (x : lowerTriangle d → ℝ) (i : Fin d) :
    ltPosLeftMulLinear A x ⟨(i, i), le_rfl⟩ = A.1 i i * x ⟨(i, i), le_rfl⟩ := by
  rw [ltPosLeftMulLinear_apply,
    Matrix.mul_apply_diag_of_isLowerTriangular A.2.1 (isLowerTriangular_lowerTriangleMatrix x),
    lowerTriangleMatrix_apply_of_le x le_rfl]

theorem ltPosRightMulLinear_diag (A : PosDiagLowerTriangular d)
    (x : lowerTriangle d → ℝ) (i : Fin d) :
    ltPosRightMulLinear A x ⟨(i, i), le_rfl⟩ = x ⟨(i, i), le_rfl⟩ * A.1 i i := by
  rw [ltPosRightMulLinear_apply,
    Matrix.mul_apply_diag_of_isLowerTriangular (isLowerTriangular_lowerTriangleMatrix x) A.2.1,
    lowerTriangleMatrix_apply_of_le x le_rfl]

theorem ltPosLeftMulLinear_comp (A B : PosDiagLowerTriangular d) :
    (ltPosLeftMulLinear A).comp (ltPosLeftMulLinear B) = ltPosLeftMulLinear (A * B) := by
  ext x ij
  simp only [LinearMap.comp_apply, ltPosLeftMulLinear_apply,
    lowerTriangleMatrix_ltPosLeftMulLinear, coe_mul_ltPos, Matrix.mul_assoc]

theorem ltPosRightMulLinear_comp (A B : PosDiagLowerTriangular d) :
    (ltPosRightMulLinear A).comp (ltPosRightMulLinear B) = ltPosRightMulLinear (B * A) := by
  ext x ij
  simp only [LinearMap.comp_apply, ltPosRightMulLinear_apply,
    lowerTriangleMatrix_ltPosRightMulLinear, coe_mul_ltPos, Matrix.mul_assoc]

@[simp]
theorem ltPosLeftMulLinear_one :
    ltPosLeftMulLinear (1 : PosDiagLowerTriangular d) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ funext fun ij ↦ ?_
  simp only [ltPosLeftMulLinear_apply, coe_one_ltPos, Matrix.one_mul,
    lowerTriangleMatrix_apply_of_le x ij.2, LinearMap.id_apply]

@[simp]
theorem ltPosRightMulLinear_one :
    ltPosRightMulLinear (1 : PosDiagLowerTriangular d) = LinearMap.id := by
  refine LinearMap.ext fun x ↦ funext fun ij ↦ ?_
  simp only [ltPosRightMulLinear_apply, coe_one_ltPos, Matrix.mul_one,
    lowerTriangleMatrix_apply_of_le x ij.2, LinearMap.id_apply]

/-- Linear automorphism `x ↦ A * x` on lower-triangular coordinates. -/
def ltPosLeftMulEquiv (A : PosDiagLowerTriangular d) :
    (lowerTriangle d → ℝ) ≃ₗ[ℝ] (lowerTriangle d → ℝ) :=
  LinearEquiv.ofLinearMap (ltPosLeftMulLinear A) (ltPosLeftMulLinear A⁻¹)
    (by rw [ltPosLeftMulLinear_comp, mul_inv_cancel, ltPosLeftMulLinear_one])
    (by rw [ltPosLeftMulLinear_comp, inv_mul_cancel, ltPosLeftMulLinear_one])

/-- Linear automorphism `x ↦ x * A` on lower-triangular coordinates. -/
def ltPosRightMulEquiv (A : PosDiagLowerTriangular d) :
    (lowerTriangle d → ℝ) ≃ₗ[ℝ] (lowerTriangle d → ℝ) :=
  LinearEquiv.ofLinearMap (ltPosRightMulLinear A) (ltPosRightMulLinear A⁻¹)
    (by rw [ltPosRightMulLinear_comp, inv_mul_cancel, ltPosRightMulLinear_one])
    (by rw [ltPosRightMulLinear_comp, mul_inv_cancel, ltPosRightMulLinear_one])

private lemma lowerTriangleMatrix_pi_single' (kl : lowerTriangle d) :
    lowerTriangleMatrix d (Pi.single kl (1 : ℝ)) = Matrix.single kl.1.1 kl.1.2 1 := by
  refine Matrix.ext fun a b ↦ ?_
  by_cases h : b ≤ a
  · rw [lowerTriangleMatrix_apply_of_le _ h, Pi.single_apply, Matrix.single_apply]
    refine if_congr ?_ rfl rfl
    rw [Subtype.ext_iff]
    exact ⟨fun hc ↦ ⟨(Prod.ext_iff.1 hc).1.symm, (Prod.ext_iff.1 hc).2.symm⟩,
      fun hc ↦ Prod.ext hc.1.symm hc.2.symm⟩
  · rw [lowerTriangleMatrix_apply_of_lt _ (not_le.1 h), Matrix.single_apply, ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact h kl.2

/-- Determinant of left multiplication by `A ∈ LT⁺(d)` on lower-triangular coordinates:
`det(T ↦ A * T) = ∏ i : Fin d, (A i i) ^ (i + 1)`. -/
theorem det_ltPosLeftMulLinear (A : PosDiagLowerTriangular d) :
    LinearMap.det (ltPosLeftMulLinear A) = ∏ i : Fin d, A.1 i i ^ (i.1 + 1) := by
  classical
  let b := Pi.basisFun ℝ (lowerTriangle d)
  have hM : ∀ ij kl : lowerTriangle d,
      LinearMap.toMatrix b b (ltPosLeftMulLinear A) ij kl =
        if kl.1.2 = ij.1.2 then A.1 ij.1.1 kl.1.1 else 0 := by
    intro ij kl
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, ltPosLeftMulLinear_apply,
      lowerTriangleMatrix_pi_single', Matrix.mul_apply]
    simp only [Matrix.single_apply, mul_ite, mul_one, mul_zero, ite_and]
    by_cases hc : kl.1.2 = ij.1.2
    · simp [hc, Finset.sum_ite_eq]
    · simp [hc]
  let key : lowerTriangle d → Fin d ×ₗ Fin d := fun ij ↦ toLex (ij.1.2, ij.1.1)
  have hkey_inj : Function.Injective key := by
    rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩ h
    simp only [key, toLex_inj, Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.2 h.1)
  have htri : (LinearMap.toMatrix b b (ltPosLeftMulLinear A)).BlockTriangular
      (OrderDual.toDual ∘ key) := by
    intro ij kl h
    simp only [Function.comp_apply, OrderDual.toDual_lt_toDual, key,
      Prod.Lex.toLex_lt_toLex] at h
    rw [hM]
    rcases h with hcol | ⟨_, hrow⟩
    · rw [ite_eq_right hcol.ne']
    · split_ifs
      · exact A.2.1 hrow
      · rfl
  rw [← LinearMap.det_toMatrix b, htri.det_eq_prod_diag (OrderDual.toDual.injective.comp hkey_inj)]
  have hdiag : ∀ ij : lowerTriangle d,
      LinearMap.toMatrix b b (ltPosLeftMulLinear A) ij ij = A.1 ij.1.1 ij.1.1 := fun ij ↦ by
    rw [hM, ite_eq_left rfl]
  rw [Finset.prod_congr rfl fun ij _ ↦ hdiag ij]
  have hrow : (∏ ij : lowerTriangle d, A.1 ij.1.1 ij.1.1) =
      ∏ ij : lowerTriangle d, (if ij.1.1 = ij.1.2 then A.1 ij.1.1 ij.1.1 else A.1 ij.1.1 ij.1.1) :=
    Finset.prod_congr rfl fun _ _ ↦ by simp
  rw [hrow, prod_lowerTriangle_ite (fun i ↦ A.1 i i) (fun i ↦ A.1 i i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [pow_succ']

/-- Determinant of right multiplication by `A ∈ LT⁺(d)` on lower-triangular coordinates:
`det(T ↦ T * A) = ∏ i : Fin d, (A i i) ^ (d - i)`. -/
theorem det_ltPosRightMulLinear (A : PosDiagLowerTriangular d) :
    LinearMap.det (ltPosRightMulLinear A) = ∏ i : Fin d, A.1 i i ^ (d - i.1) := by
  classical
  let b := Pi.basisFun ℝ (lowerTriangle d)
  have hM : ∀ ij kl : lowerTriangle d,
      LinearMap.toMatrix b b (ltPosRightMulLinear A) ij kl =
        if kl.1.1 = ij.1.1 then A.1 kl.1.2 ij.1.2 else 0 := by
    intro ij kl
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, ltPosRightMulLinear_apply,
      lowerTriangleMatrix_pi_single', Matrix.mul_apply]
    simp only [Matrix.single_apply, ite_mul, one_mul, zero_mul, ite_and]
    by_cases hr : kl.1.1 = ij.1.1
    · simp [hr]
    · simp [hr]
  let key : lowerTriangle d → Fin d ×ₗ Fin d := fun ij ↦ toLex (ij.1.1, ij.1.2)
  have hkey_inj : Function.Injective key := by
    rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩ h
    simp only [key, toLex_inj, Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  have htri : (LinearMap.toMatrix b b (ltPosRightMulLinear A)).BlockTriangular key := by
    intro ij kl h
    simp only [key, Prod.Lex.toLex_lt_toLex] at h
    rw [hM]
    rcases h with hrow | ⟨hrow, hcol⟩
    · rw [ite_eq_right hrow.ne]
    · rw [ite_eq_left hrow]
      exact A.2.1 hcol
  rw [← LinearMap.det_toMatrix b, htri.det_eq_prod_diag hkey_inj]
  have hdiag : ∀ ij : lowerTriangle d,
      LinearMap.toMatrix b b (ltPosRightMulLinear A) ij ij = A.1 ij.1.2 ij.1.2 := fun ij ↦ by
    rw [hM, ite_eq_left rfl]
  rw [Finset.prod_congr rfl fun ij _ ↦ hdiag ij,
    ← Finset.prod_subtype ({q : Fin d × Fin d | q.2 ≤ q.1} : Finset _) (fun _ ↦ by simp)
      (fun q : Fin d × Fin d ↦ A.1 q.2 q.2),
    Finset.prod_filter, Fintype.prod_prod_type_right]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  simp only [← Finset.prod_filter, Finset.prod_const, Finset.filter_le_eq_Ici, Fin.card_Ici]

/-- Weight `∏ i : Fin d, (x_{ii}) ^ (-(i + 1))` of the left Haar measure on `LT⁺(d)` in
lower-triangular coordinates. -/
def ltPosLeftHaarWeight (d : ℕ) (x : lowerTriangle d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (∏ i : Fin d, (x ⟨(i, i), le_rfl⟩) ^ (-((i.1 : ℝ) + 1)))

theorem ltPosLeftHaarWeight_def (d : ℕ) (x : lowerTriangle d → ℝ) :
    ltPosLeftHaarWeight d x =
      ENNReal.ofReal (∏ i : Fin d, (x ⟨(i, i), le_rfl⟩) ^ (-((i.1 : ℝ) + 1))) := by
  rfl

@[fun_prop]
theorem measurable_ltPosLeftHaarWeight (d : ℕ) : Measurable (ltPosLeftHaarWeight d) :=
  ENNReal.measurable_ofReal.comp <|
    Finset.measurable_prod _ fun _ _ ↦ (measurable_pi_apply _).pow_const _

/-- Explicit left Haar measure on `LT⁺(d)` in lower-triangular coordinates:
`dν(T) = (∏ i : Fin d, T_{ii} ^ (-(i + 1))) dT` restricted to `posDiagLowerRegion d`. -/
def ltPosLeftHaar (d : ℕ) : Measure (lowerTriangle d → ℝ) :=
  (volume.restrict (posDiagLowerRegion d)).withDensity (ltPosLeftHaarWeight d)

theorem ltPosLeftHaar_def (d : ℕ) :
    ltPosLeftHaar d =
      (volume.restrict (posDiagLowerRegion d)).withDensity (ltPosLeftHaarWeight d) := by
  rfl

instance instSigmaFinite_ltPosLeftHaar (d : ℕ) : SigmaFinite (ltPosLeftHaar d) := by
  rw [ltPosLeftHaar_def]
  exact SigmaFinite.withDensity_of_ne_top (.of_forall fun _ ↦ ENNReal.ofReal_ne_top)

/-- The right-multiplication modular factor `∏ i : Fin d, (A i i) ^ (2 * i + 1 - d)` appearing
in the change of variables `T ↦ T * A⁻¹`: `∫ f(T) dν(T) = ltPosModularFactor A * ∫ f(T * A⁻¹) dν(T)`
and equivalently `map (T ↦ T * A) ν = ltPosModularFactor A • ν`. -/
def ltPosModularFactor (A : PosDiagLowerTriangular d) : ℝ :=
  ∏ i : Fin d, (A.1 i i) ^ (2 * (i.1 : ℝ) + 1 - (d : ℝ))

theorem ltPosModularFactor_def (A : PosDiagLowerTriangular d) :
    ltPosModularFactor A = ∏ i : Fin d, (A.1 i i) ^ (2 * (i.1 : ℝ) + 1 - (d : ℝ)) := by
  rfl

theorem ltPosModularFactor_pos (A : PosDiagLowerTriangular d) : 0 < ltPosModularFactor A :=
  Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (A.2.2 i) _

theorem ltPosModularFactor_inv (A : PosDiagLowerTriangular d) :
    ltPosModularFactor A⁻¹ = (ltPosModularFactor A)⁻¹ := by
  rw [ltPosModularFactor_def, ltPosModularFactor_def, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [inv_apply_diag_ltPos, Real.inv_rpow (A.2.2 i).le]

private lemma ltPosLeftMulEquiv_preimage_region (A : PosDiagLowerTriangular d) :
    (ltPosLeftMulLinear A) ⁻¹' posDiagLowerRegion d = posDiagLowerRegion d := by
  ext x
  simp only [Set.mem_preimage, mem_posDiagLowerRegion, ltPosLeftMulLinear_diag]
  exact ⟨fun h i ↦ pos_of_mul_pos_right (h i) (A.2.2 i).le, fun h i ↦ mul_pos (A.2.2 i) (h i)⟩

private lemma ltPosRightMulEquiv_preimage_region (A : PosDiagLowerTriangular d) :
    (ltPosRightMulLinear A) ⁻¹' posDiagLowerRegion d = posDiagLowerRegion d := by
  ext x
  simp only [Set.mem_preimage, mem_posDiagLowerRegion, ltPosRightMulLinear_diag]
  exact ⟨fun h i ↦ pos_of_mul_pos_left (h i) (A.2.2 i).le, fun h i ↦ mul_pos (h i) (A.2.2 i)⟩

private lemma map_restrict_of_continuousLinearEquiv
    (e : (lowerTriangle d → ℝ) ≃L[ℝ] (lowerTriangle d → ℝ))
    (hpre : e ⁻¹' posDiagLowerRegion d = posDiagLowerRegion d) :
    (volume.restrict (posDiagLowerRegion d)).map e =
      ENNReal.ofReal |(LinearMap.det (e : (lowerTriangle d → ℝ) →ₗ[ℝ] _))⁻¹| •
        volume.restrict (posDiagLowerRegion d) := by
  have hdet : LinearMap.det (e : (lowerTriangle d → ℝ) →ₗ[ℝ] _) ≠ 0 :=
    (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  have hmap_vol : (volume : Measure (lowerTriangle d → ℝ)).map e =
      ENNReal.ofReal |(LinearMap.det (e : (lowerTriangle d → ℝ) →ₗ[ℝ] _))⁻¹| • volume :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet
  have hpre' : e.toHomeomorph.toMeasurableEquiv ⁻¹' posDiagLowerRegion d =
      posDiagLowerRegion d := hpre
  calc (volume.restrict (posDiagLowerRegion d)).map e
      = (volume.restrict (e.toHomeomorph.toMeasurableEquiv ⁻¹' posDiagLowerRegion d)).map
          e.toHomeomorph.toMeasurableEquiv := by rw [hpre']; rfl
    _ = ((volume : Measure (lowerTriangle d → ℝ)).map e.toHomeomorph.toMeasurableEquiv).restrict
          (posDiagLowerRegion d) :=
        (e.toHomeomorph.toMeasurableEquiv.measurableEmbedding.restrict_map _ _).symm
    _ = (ENNReal.ofReal |(LinearMap.det (e : (lowerTriangle d → ℝ) →ₗ[ℝ] _))⁻¹| • volume).restrict
          (posDiagLowerRegion d) := by rw [← hmap_vol]; rfl
    _ = _ := Measure.restrict_smul _ _ _

/-- Left invariance of `ltPosLeftHaar d` under left multiplication `T ↦ A * T` for `A ∈ LT⁺(d)`. -/
theorem ltPosLeftHaar_map_leftMul (A : PosDiagLowerTriangular d) :
    (ltPosLeftHaar d).map (ltPosLeftMulLinear A) = ltPosLeftHaar d := by
  let e : (lowerTriangle d → ℝ) ≃L[ℝ] (lowerTriangle d → ℝ) :=
    (ltPosLeftMulEquiv A).toContinuousLinearEquiv
  have hdet_pos : 0 < LinearMap.det (ltPosLeftMulLinear A) := by
    rw [det_ltPosLeftMulLinear]
    exact Finset.prod_pos fun i _ ↦ pow_pos (A.2.2 i) _
  have hmap_res : (volume.restrict (posDiagLowerRegion d)).map e =
      ENNReal.ofReal |(LinearMap.det (ltPosLeftMulLinear A))⁻¹| •
        volume.restrict (posDiagLowerRegion d) :=
    map_restrict_of_continuousLinearEquiv e (ltPosLeftMulEquiv_preimage_region A)
  have heq : (ltPosLeftHaar d).map (ltPosLeftMulLinear A) =
      ((volume.restrict (posDiagLowerRegion d)).withDensity (ltPosLeftHaarWeight d)).map
        e.toHomeomorph.toMeasurableEquiv := rfl
  rw [heq, MeasurableEquiv.map_withDensity, ltPosLeftHaar_def]
  change ((volume.restrict (posDiagLowerRegion d)).map e).withDensity
      (fun y ↦ ltPosLeftHaarWeight d (ltPosLeftMulLinear A⁻¹ y)) = _
  rw [hmap_res, withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_posDiagLowerRegion d)] with y hy
  have hypos : ∀ i : Fin d, 0 < y ⟨(i, i), le_rfl⟩ := (mem_posDiagLowerRegion d).mp hy
  simp only [Pi.smul_apply, smul_eq_mul, ltPosLeftHaarWeight_def]
  rw [abs_of_pos (inv_pos.mpr hdet_pos), ← ENNReal.ofReal_mul (inv_pos.mpr hdet_pos).le]
  congr 1
  rw [det_ltPosLeftMulLinear, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ltPosLeftMulLinear_diag, inv_apply_diag_ltPos,
    Real.mul_rpow (inv_pos.mpr (A.2.2 i)).le (hypos i).le,
    Real.inv_rpow (A.2.2 i).le, Real.rpow_neg (A.2.2 i).le, inv_inv,
    ← Real.rpow_natCast (A.1 i i) (i.1 + 1), Nat.cast_add, Nat.cast_one]
  have hpos : 0 < A.1 i i ^ ((i.1 : ℝ) + 1) := Real.rpow_pos_of_pos (A.2.2 i) _
  field_simp [hpos.ne']

/-- Right-multiplication modular transformation of `ltPosLeftHaar d`:
pushing forward `ltPosLeftHaar d` along `T ↦ T * A` multiplies it by
`ltPosModularFactor A = ∏ i : Fin d, (A i i) ^ (2 * i + 1 - d)`.
Equivalently, substituting `T ↦ T * A⁻¹` multiplies `dν(T)` by `ltPosModularFactor A`
(`∫ f(T) dν(T) = ltPosModularFactor A * ∫ f(T * A⁻¹) dν(T)`). -/
theorem ltPosLeftHaar_map_rightMul (A : PosDiagLowerTriangular d) :
    (ltPosLeftHaar d).map (ltPosRightMulLinear A) =
      ENNReal.ofReal (ltPosModularFactor A) • ltPosLeftHaar d := by
  let e : (lowerTriangle d → ℝ) ≃L[ℝ] (lowerTriangle d → ℝ) :=
    (ltPosRightMulEquiv A).toContinuousLinearEquiv
  have hdet_pos : 0 < LinearMap.det (ltPosRightMulLinear A) := by
    rw [det_ltPosRightMulLinear]
    exact Finset.prod_pos fun i _ ↦ pow_pos (A.2.2 i) _
  have hmap_res : (volume.restrict (posDiagLowerRegion d)).map e =
      ENNReal.ofReal |(LinearMap.det (ltPosRightMulLinear A))⁻¹| •
        volume.restrict (posDiagLowerRegion d) :=
    map_restrict_of_continuousLinearEquiv e (ltPosRightMulEquiv_preimage_region A)
  have heq : (ltPosLeftHaar d).map (ltPosRightMulLinear A) =
      ((volume.restrict (posDiagLowerRegion d)).withDensity (ltPosLeftHaarWeight d)).map
        e.toHomeomorph.toMeasurableEquiv := rfl
  rw [heq, MeasurableEquiv.map_withDensity, ltPosLeftHaar_def]
  change ((volume.restrict (posDiagLowerRegion d)).map e).withDensity
      (fun y ↦ ltPosLeftHaarWeight d (ltPosRightMulLinear A⁻¹ y)) = _
  rw [hmap_res, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_posDiagLowerRegion d)] with y hy
  have hypos : ∀ i : Fin d, 0 < y ⟨(i, i), le_rfl⟩ := (mem_posDiagLowerRegion d).mp hy
  simp only [Pi.smul_apply, smul_eq_mul, ltPosLeftHaarWeight_def, ltPosModularFactor_def]
  rw [abs_of_pos (inv_pos.mpr hdet_pos),
    ← ENNReal.ofReal_mul (inv_pos.mpr hdet_pos).le,
    ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (A.2.2 i) _).le)]
  congr 1
  rw [det_ltPosRightMulLinear, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [ltPosRightMulLinear_diag, inv_apply_diag_ltPos,
    Real.mul_rpow (hypos i).le (inv_pos.mpr (A.2.2 i)).le,
    Real.inv_rpow (A.2.2 i).le, Real.rpow_neg (A.2.2 i).le, inv_inv,
    ← Real.rpow_natCast (A.1 i i) (d - i.1), ← Real.rpow_neg (A.2.2 i).le,
    Nat.cast_sub i.2.le]
  have h1 : A.1 i i ^ (-((d : ℝ) - (i.1 : ℝ))) *
      (y ⟨(i, i), le_rfl⟩ ^ (-((i.1 : ℝ) + 1)) * A.1 i i ^ ((i.1 : ℝ) + 1)) =
      (A.1 i i ^ (-((d : ℝ) - (i.1 : ℝ))) * A.1 i i ^ ((i.1 : ℝ) + 1)) *
        y ⟨(i, i), le_rfl⟩ ^ (-((i.1 : ℝ) + 1)) := by ring
  rw [h1, ← Real.rpow_add (A.2.2 i)]
  have hexp : -((d : ℝ) - (i.1 : ℝ)) + ((i.1 : ℝ) + 1) = 2 * (i.1 : ℝ) + 1 - (d : ℝ) := by ring
  rw [hexp]

/-- Integral form of the right-multiplication change of variables `T ↦ T * A⁻¹` on
`ltPosLeftHaar d`: `∫ f(T) dν(T) = ltPosModularFactor A * ∫ f(T * A⁻¹) dν(T)`. -/
theorem lintegral_ltPosLeftHaar_rightMul_inv (A : PosDiagLowerTriangular d)
    {f : (lowerTriangle d → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂ltPosLeftHaar d =
      ENNReal.ofReal (ltPosModularFactor A) *
        ∫⁻ x, f (ltPosRightMulLinear A⁻¹ x) ∂ltPosLeftHaar d := by
  have hlin : Measurable (ltPosRightMulLinear A) :=
    (ltPosRightMulLinear A).continuous_of_finiteDimensional.measurable
  have hcomp : Measurable fun x ↦ f (ltPosRightMulLinear A⁻¹ x) :=
    hf.comp (ltPosRightMulLinear A⁻¹).continuous_of_finiteDimensional.measurable
  have h1 : ∫⁻ y, f (ltPosRightMulLinear A⁻¹ y) ∂(ltPosLeftHaar d).map (ltPosRightMulLinear A) =
      ∫⁻ x, f x ∂ltPosLeftHaar d := by
    rw [lintegral_map hcomp hlin]
    refine lintegral_congr fun x ↦ ?_
    have : ltPosRightMulLinear A⁻¹ (ltPosRightMulLinear A x) = x := by
      have hc := ltPosRightMulLinear_comp A⁻¹ A
      have hx := LinearMap.congr_fun hc x
      simpa [mul_inv_cancel] using hx
    rw [this]
  rw [← h1, ltPosLeftHaar_map_rightMul, lintegral_smul_measure, smul_eq_mul]

/-- Right-multiplication pushforward of `ltPosLeftHaar d` along `T ↦ T * A⁻¹` scales by
`(ltPosModularFactor A)⁻¹ = ∏ i : Fin d, (A i i) ^ (d - 2 * i - 1)`. -/
theorem ltPosLeftHaar_map_rightMul_inv (A : PosDiagLowerTriangular d) :
    (ltPosLeftHaar d).map (ltPosRightMulLinear A⁻¹) =
      ENNReal.ofReal (ltPosModularFactor A)⁻¹ • ltPosLeftHaar d := by
  rw [ltPosLeftHaar_map_rightMul A⁻¹, ltPosModularFactor_inv]

/-- The `LT⁺(d)` action on the parameter space `Θ = (Fin d → ℝ) × LT⁺(d)` from
`eq:lowertriangulargroupaction`: `(L, (μ, Λ)) ↦ (L *ᵥ μ, L * Λ)`. -/
def ltPosParamAction (L : PosDiagLowerTriangular d)
    (θ : (Fin d → ℝ) × PosDiagLowerTriangular d) :
    (Fin d → ℝ) × PosDiagLowerTriangular d :=
  (L.1 *ᵥ θ.1, L * θ.2)

theorem ltPosParamAction_def (L : PosDiagLowerTriangular d)
    (θ : (Fin d → ℝ) × PosDiagLowerTriangular d) :
    ltPosParamAction L θ = (L.1 *ᵥ θ.1, L * θ.2) := by
  rfl

@[simp, grind =]
theorem ltPosParamAction_one (θ : (Fin d → ℝ) × PosDiagLowerTriangular d) :
    ltPosParamAction 1 θ = θ := by
  rcases θ with ⟨μ, Λ⟩
  simp [ltPosParamAction]

@[simp, grind =]
theorem ltPosParamAction_mul (L₁ L₂ : PosDiagLowerTriangular d)
    (θ : (Fin d → ℝ) × PosDiagLowerTriangular d) :
    ltPosParamAction (L₁ * L₂) θ = ltPosParamAction L₁ (ltPosParamAction L₂ θ) := by
  rcases θ with ⟨μ, Λ⟩
  simp [ltPosParamAction, Matrix.mulVec_mulVec, mul_assoc]

/-- The invariant parameter `δ(μ, Λ) = Λ⁻¹ *ᵥ μ` on `Θ = (Fin d → ℝ) × LT⁺(d)`. -/
def ltPosMaxInvParam (θ : (Fin d → ℝ) × PosDiagLowerTriangular d) : Fin d → ℝ :=
  θ.2⁻¹.1 *ᵥ θ.1

theorem ltPosMaxInvParam_def (θ : (Fin d → ℝ) × PosDiagLowerTriangular d) :
    ltPosMaxInvParam θ = θ.2⁻¹.1 *ᵥ θ.1 := by
  rfl

@[simp, grind =]
theorem ltPosMaxInvParam_apply (μ : Fin d → ℝ) (Λ : PosDiagLowerTriangular d) :
    ltPosMaxInvParam (μ, Λ) = Λ⁻¹.1 *ᵥ μ := by
  rfl

/-- `δ(μ, Λ) = Λ⁻¹ *ᵥ μ` is maximally invariant under `ltPosParamAction`:
two parameters have the same value of `δ` if and only if they lie in the same `LT⁺(d)`-orbit. -/
theorem ltPosMaxInvParam_isMaximalInvariant
    (θ₁ θ₂ : (Fin d → ℝ) × PosDiagLowerTriangular d) :
    ltPosMaxInvParam θ₁ = ltPosMaxInvParam θ₂ ↔
      ∃ L : PosDiagLowerTriangular d, ltPosParamAction L θ₁ = θ₂ := by
  rcases θ₁ with ⟨μ₁, Λ₁⟩
  rcases θ₂ with ⟨μ₂, Λ₂⟩
  constructor
  · intro h
    refine ⟨Λ₂ * Λ₁⁻¹, ?_⟩
    simp only [ltPosParamAction, Prod.mk.injEq, mul_assoc, inv_mul_cancel, mul_one, and_true]
    rw [coe_mul_ltPos, ← Matrix.mulVec_mulVec]
    have h' : Λ₁⁻¹.1 *ᵥ μ₁ = Λ₂⁻¹.1 *ᵥ μ₂ := h
    rw [h', Matrix.mulVec_mulVec, ← coe_mul_ltPos, mul_inv_cancel, coe_one_ltPos,
      Matrix.one_mulVec]
  · rintro ⟨L, hL⟩
    simp only [ltPosParamAction, Prod.mk.injEq] at hL
    rcases hL with ⟨hμ, hΛ⟩
    subst hμ; subst hΛ
    simp only [ltPosMaxInvParam_apply, mul_inv_rev, coe_mul_ltPos, Matrix.mulVec_mulVec]
    rw [Matrix.mul_assoc, ← coe_mul_ltPos, inv_mul_cancel, coe_one_ltPos, Matrix.mul_one]

end HaarMeasureAndAction

/-! ### Part 3: Bartlett Law Haar Density and Cholesky Factor of `I + M Mᵀ` -/

section BartlettAndCholesky

variable {d : ℕ}

/-- The Bartlett law `bartlettLaw d n` on `lowerTriangle d → ℝ`: the distribution of the
Cholesky coordinates of `W ~ W(n, I_d)` (product of independent chi and standard Gaussian laws). -/
def bartlettLaw (d : ℕ) (n : ℝ) : Measure (lowerTriangle d → ℝ) :=
  Measure.pi (bartlettCoordinateMeasure (p := d) n)

theorem bartlettLaw_def (d : ℕ) (n : ℝ) :
    bartlettLaw d n = Measure.pi (bartlettCoordinateMeasure (p := d) n) := by
  rfl

/-- `bartlettLaw d n` is a probability measure whenever `(d : ℝ) - 1 < n`. -/
theorem isProbabilityMeasure_bartlettLaw {n : ℝ} (hn : (d : ℝ) - 1 < n) :
    IsProbabilityMeasure (bartlettLaw d n) := by
  rw [bartlettLaw_def]
  have _ := isProbabilityMeasure_bartlettCoordinateMeasure (p := d) hn
  infer_instance

/-- The rescaled Bartlett law `scaledBartlettLaw d n` on `lowerTriangle d → ℝ` for `0 < n`:
the pushforward of `bartlettLaw d n` under `T ↦ (√n)⁻¹ • T`, so `n * T * Tᵀ ~ W(n, I_d)`. -/
def scaledBartlettLaw (d : ℕ) (n : ℝ) : Measure (lowerTriangle d → ℝ) :=
  (bartlettLaw d n).map fun x ↦ (Real.sqrt n)⁻¹ • x

theorem scaledBartlettLaw_def (d : ℕ) (n : ℝ) :
    scaledBartlettLaw d n = (bartlettLaw d n).map fun x ↦ (Real.sqrt n)⁻¹ • x := by
  rfl

/-- The Gram image of `bartlettLaw d n` is the standard Wishart law `W(n, I_d)`. -/
theorem map_lowerTriangleGram_bartlettLaw {n : ℝ} (hn : (d : ℝ) - 1 < n) :
    (bartlettLaw d n).map (lowerTriangleGram d) =
      nonsingularWishartMeasure n (1 : Matrix (Fin d) (Fin d) ℝ) :=
  (nonsingularWishartMeasure_one_eq_map_lowerTriangleGram hn).symm

/-- Density of `bartlettLaw d n` with respect to the left Haar measure `ltPosLeftHaar d`:
`(2^d / (2^{nd/2} Γ_d(n/2))) * det(T)^n * exp(-tr(T Tᵀ)/2)`. -/
def bartlettHaarDensity (d : ℕ) (n : ℝ) (x : lowerTriangle d → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal
    ((2 : ℝ) ^ d / ((2 : ℝ) ^ (n * (d : ℝ) / 2) * multivariateGamma d (n / 2)) *
      (lowerTriangleMatrix d x).det ^ n *
      Real.exp (-(lowerTriangleMatrix d x * (lowerTriangleMatrix d x)ᵀ).trace / 2))

theorem bartlettHaarDensity_def (d : ℕ) (n : ℝ) (x : lowerTriangle d → ℝ) :
    bartlettHaarDensity d n x =
      ENNReal.ofReal
        ((2 : ℝ) ^ d / ((2 : ℝ) ^ (n * (d : ℝ) / 2) * multivariateGamma d (n / 2)) *
          (lowerTriangleMatrix d x).det ^ n *
          Real.exp (-(lowerTriangleMatrix d x * (lowerTriangleMatrix d x)ᵀ).trace / 2)) := by
  rfl

@[fun_prop]
theorem measurable_bartlettHaarDensity (d : ℕ) (n : ℝ) : Measurable (bartlettHaarDensity d n) := by
  have hmat : Measurable (fun x : lowerTriangle d → ℝ ↦ lowerTriangleMatrix d x) :=
    continuous_lowerTriangleMatrix.measurable
  refine ENNReal.measurable_ofReal.comp ?_
  have hdet : Measurable (fun x : lowerTriangle d → ℝ ↦ (lowerTriangleMatrix d x).det ^ n) :=
    (continuous_lowerTriangleMatrix.matrix_det.measurable).pow_const n
  have htr : Measurable (fun x : lowerTriangle d → ℝ ↦
      Real.exp (-(lowerTriangleMatrix d x * (lowerTriangleMatrix d x)ᵀ).trace / 2)) :=
    ((continuous_lowerTriangleMatrix.matrix_mul
      continuous_lowerTriangleMatrix.matrix_transpose).matrix_trace.neg.div_const 2).rexp.measurable
  exact (measurable_const.mul hdet).mul htr

/-- **Haar-density representation of the Bartlett law**: for `(d : ℝ) - 1 < n`,
`bartlettLaw d n = (ltPosLeftHaar d).withDensity (bartlettHaarDensity d n)`. -/
theorem bartlettLaw_eq_withDensity_ltPosLeftHaar {n : ℝ} (hn : (d : ℝ) - 1 < n) :
    bartlettLaw d n = (ltPosLeftHaar d).withDensity (bartlettHaarDensity d n) := by
  have hgram_eq : ((ltPosLeftHaar d).withDensity (bartlettHaarDensity d n)).map
        (lowerTriangleGram d) = (bartlettLaw d n).map (lowerTriangleGram d) := by
    rw [map_lowerTriangleGram_bartlettLaw hn,
      nonsingularWishartMeasure_one_eq_map_lowerTriangleGram hn,
      map_lowerTriangleGram_pi_bartlettCoordinateMeasure (Or.inr hn),
      ltPosLeftHaar_def, ← withDensity_mul _ (measurable_ltPosLeftHaarWeight d)
        (measurable_bartlettHaarDensity d n)]
    refine Measure.map_withDensity_eq_withDensity (measurable_lowerTriangleGram d)
      (measurable_choleskyJacobianDensity d) ?_ (map_cholesky_symmetricLebesgue d) ?_
    · have hcoe : Continuous fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          (A : Matrix (Fin d) (Fin d) ℝ) := continuous_subtype_val
      exact ENNReal.measurable_ofReal.comp <| (((hcoe.matrix_det.measurable.pow_const _).mul
        (hcoe.matrix_trace.neg.div_const _).rexp.measurable)).div_const _
    · filter_upwards [ae_restrict_mem (measurableSet_posDiagLowerRegion d)] with x hx
      have hpos : ∀ i : Fin d, 0 < x ⟨(i, i), le_rfl⟩ := (mem_posDiagLowerRegion d).mp hx
      have hdet_pos : 0 < (lowerTriangleMatrix d x).det := by
        rw [det_lowerTriangleMatrix]; exact Finset.prod_pos fun i _ ↦ hpos i
      have hgram_det : (lowerTriangleMatrix d x * (lowerTriangleMatrix d x)ᵀ).det =
          (lowerTriangleMatrix d x).det ^ 2 := by
        rw [Matrix.det_mul, Matrix.det_transpose, sq]
      have hΓ_pos : 0 < multivariateGamma d (n / 2) := multivariateGamma_pos (by linarith)
      simp only [choleskyJacobianDensity_def, coe_lowerTriangleGram, ltPosLeftHaarWeight_def,
        bartlettHaarDensity_def, Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (mul_nonneg (by positivity)
            (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hpos i).le _)),
          ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ (Real.rpow_pos_of_pos (hpos i) _).le)]
      congr 1
      rw [hgram_det, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hdet_pos.le, Nat.cast_ofNat,
        show (2 : ℝ) * ((n - (d : ℝ) - 1) / 2) = n - ((d : ℝ) + 1) by ring,
        Real.rpow_sub hdet_pos, det_lowerTriangleMatrix]
      have hden_rpow : (∏ i : Fin d, x ⟨(i, i), le_rfl⟩) ^ ((d : ℝ) + 1) =
          ∏ i : Fin d, x ⟨(i, i), le_rfl⟩ ^ ((d : ℝ) + 1) :=
        (Real.finsetProd_rpow _ _ (fun i _ ↦ (hpos i).le) _).symm
      rw [hden_rpow]
      have hprod_eq : (∏ i : Fin d, x ⟨(i, i), le_rfl⟩ ^ (d - i.1)) /
            (∏ i : Fin d, x ⟨(i, i), le_rfl⟩ ^ ((d : ℝ) + 1)) =
          ∏ i : Fin d, x ⟨(i, i), le_rfl⟩ ^ (-((i.1 : ℝ) + 1)) := by
        rw [← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← Real.rpow_natCast _ (d - i.1), ← Real.rpow_sub (hpos i), Nat.cast_sub i.2.le]
        congr 1; ring
      have hden_ne : (∏ i : Fin d, x ⟨(i, i), le_rfl⟩ ^ ((d : ℝ) + 1)) ≠ 0 :=
        (Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hpos i) _).ne'
      have hconst_ne : (2 : ℝ) ^ (n * (d : ℝ) / 2) * multivariateGamma d (n / 2) ≠ 0 :=
        (mul_pos (Real.rpow_pos_of_pos two_pos _) hΓ_pos).ne'
      rw [← hprod_eq]
      field_simp [hden_ne, hconst_ne]
  -- Both measures live on `posDiagLowerRegion d`, where `lowerTriangleGram d` is injective,
  -- inverted by `choleskyLowerCoordinates d`.
  have hmem_lhs : (bartlettLaw d n).restrict (posDiagLowerRegion d) = bartlettLaw d n :=
    Measure.restrict_eq_self_of_ae_mem <| by
      rw [ae_iff]; exact pi_bartlettCoordinateMeasure_compl_posDiagLowerRegion
  have hmem_rhs : ((ltPosLeftHaar d).withDensity (bartlettHaarDensity d n)).restrict
        (posDiagLowerRegion d) = (ltPosLeftHaar d).withDensity (bartlettHaarDensity d n) := by
    rw [ltPosLeftHaar_def, restrict_withDensity (measurableSet_posDiagLowerRegion d),
      restrict_withDensity (measurableSet_posDiagLowerRegion d),
      Measure.restrict_restrict (measurableSet_posDiagLowerRegion d), Set.inter_self]
  ext s hs
  have hset : ∀ (μ : Measure (lowerTriangle d → ℝ)),
      μ.restrict (posDiagLowerRegion d) = μ →
      μ s = (μ.map (lowerTriangleGram d))
        (Subtype.val '' (choleskyLowerCoordinates d ⁻¹' s)) := by
    intro μ hμ
    have hemb : MeasurableEmbedding
        (Subtype.val : PosDefMatrix d → selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :=
      MeasurableEmbedding.subtype_coe (measurableSet_posDefMatrix d)
    have hE : MeasurableSet (Subtype.val '' (choleskyLowerCoordinates d ⁻¹' s)) :=
      hemb.measurableSet_image.2 (measurable_choleskyLowerCoordinates d hs)
    have hpre : lowerTriangleGram d ⁻¹' (Subtype.val '' (choleskyLowerCoordinates d ⁻¹' s)) ∩
        posDiagLowerRegion d = s ∩ posDiagLowerRegion d := by
      ext x
      constructor
      · rintro ⟨⟨A, hAs, hA⟩, hx⟩
        have hAeq : A = ⟨lowerTriangleGram d x, posDef_lowerTriangleGram d hx⟩ := Subtype.ext hA
        rw [hAeq, Set.mem_preimage, choleskyLowerCoordinates_lowerTriangleGram d hx] at hAs
        exact ⟨hAs, hx⟩
      · rintro ⟨hxs, hx⟩
        refine ⟨⟨⟨lowerTriangleGram d x, posDef_lowerTriangleGram d hx⟩, ?_, rfl⟩, hx⟩
        rw [Set.mem_preimage, choleskyLowerCoordinates_lowerTriangleGram d hx]
        exact hxs
    rw [Measure.map_apply (measurable_lowerTriangleGram d) hE, ← hμ,
      Measure.restrict_apply (measurable_lowerTriangleGram d hE), Measure.restrict_apply hs, hpre]
  rw [hset _ hmem_lhs, hset _ hmem_rhs, hgram_eq]

/-- The matrix `1 + M Mᵀ` is positive definite for every `M : Fin d → ℝ`. -/
theorem posDef_one_add_vecMulVec (M : Fin d → ℝ) :
    (1 + Matrix.vecMulVec M M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · have h1 : (1 : Matrix (Fin d) (Fin d) ℝ).IsHermitian := Matrix.isHermitian_one
    have h2 : (Matrix.vecMulVec M M).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    exact h1.add h2
  · simp only [star_trivial, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    have hxx : 0 < dotProduct x x := by
      have hne : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
      obtain ⟨i, hi⟩ := hne
      refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, ?_⟩
      exact mul_self_pos.mpr hi
    have houter : 0 ≤ dotProduct x (Matrix.vecMulVec M M *ᵥ x) := by
      have hcalc : dotProduct x (Matrix.vecMulVec M M *ᵥ x) = (dotProduct M x) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      rw [hcalc]
      exact sq_nonneg _
    linarith

/-- The Cholesky factor `A ∈ LT⁺(d)` of `I + M Mᵀ` for `M : Fin d → ℝ`. -/
def choleskyOneAddOuter (M : Fin d → ℝ) : PosDiagLowerTriangular d :=
  cholesky ⟨⟨1 + Matrix.vecMulVec M M,
    Matrix.isHermitian_iff_isSelfAdjoint.mp (posDef_one_add_vecMulVec M).1⟩,
    posDef_one_add_vecMulVec M⟩

theorem choleskyOneAddOuter_mul_transpose (M : Fin d → ℝ) :
    (choleskyOneAddOuter M).1 * (choleskyOneAddOuter M).1ᵀ = 1 + Matrix.vecMulVec M M :=
  cholesky_mul_transpose _

end BartlettAndCholesky

end Papers.arxiv_2208_07610
