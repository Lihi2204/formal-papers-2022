module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Barvinok, "Computing the theta
   function", arXiv:2208.05405, https://arxiv.org/abs/2208.05405. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import TauCeti.Algebra.Module.ZLattice.Covolume

/-!
# Core Definitions and Spectral Ranges for Computing the Theta Function

This module formalizes the foundational carriers, quadratic forms, Loewner matrix ordering,
spectral eigenvalue ranges, and Jacobi cosine integrand factors from Sections 1–3 of
Alexander Barvinok, *Computing the theta function* (`arXiv:2208.05405`).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

namespace Papers.arxiv_2208_05405

open Matrix MeasureTheory
open scoped Real InnerProductSpace Matrix.Norms.L2Operator

public section

/-! ## Section 1: Standard Integer Embedding and Standard Lattice -/

/-- Embedding of an integer tuple `x : Fin n → ℤ` into `EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
def zVec {n : ℕ} (x : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i ↦ (x i : ℝ))

theorem zVec_def {n : ℕ} :
    (@zVec n) = fun x : Fin n → ℤ ↦ WithLp.toLp 2 (fun i ↦ (x i : ℝ)) := by
  rfl

@[simp, grind =]
theorem zVec_apply {n : ℕ} (x : Fin n → ℤ) (i : Fin n) :
    (zVec x) i = (x i : ℝ) := by
  rfl

@[simp, grind =]
theorem ofLp_zVec {n : ℕ} (x : Fin n → ℤ) :
    WithLp.ofLp (zVec x) = fun i ↦ (x i : ℝ) := by
  rfl

@[simp, grind =]
theorem zVec_zero {n : ℕ} : zVec (0 : Fin n → ℤ) = 0 := by
  ext i
  simp

@[simp, grind =]
theorem zVec_add {n : ℕ} (x y : Fin n → ℤ) :
    zVec (x + y) = zVec x + zVec y := by
  ext i
  simp

@[simp, grind =]
theorem zVec_neg {n : ℕ} (x : Fin n → ℤ) :
    zVec (-x) = -zVec x := by
  ext i
  simp

@[simp, grind =]
theorem zVec_sub {n : ℕ} (x y : Fin n → ℤ) :
    zVec (x - y) = zVec x - zVec y := by
  ext i
  simp

theorem zVec_zsmul {n : ℕ} (k : ℤ) (x : Fin n → ℤ) :
    zVec (k • x) = k • zVec x := by
  ext i
  simp [zsmul_eq_mul]

theorem zVec_injective {n : ℕ} : Function.Injective (@zVec n) := by
  intro x y h
  ext i
  have hi : (zVec x) i = (zVec y) i := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h
  simpa using hi

@[simp, grind =]
theorem zVec_inj {n : ℕ} {x y : Fin n → ℤ} :
    zVec x = zVec y ↔ x = y :=
  zVec_injective.eq_iff

theorem norm_zVec_sq {n : ℕ} (x : Fin n → ℤ) :
    ‖zVec x‖ ^ 2 = ∑ i : Fin n, (x i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

theorem inner_zVec_right {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) (x : Fin n → ℤ) :
    ⟪v, zVec x⟫_ℝ = ∑ i : Fin n, v i * (x i : ℝ) := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

theorem inner_zVec_left {n : ℕ} (x : Fin n → ℤ) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪zVec x, v⟫_ℝ = ∑ i : Fin n, (x i : ℝ) * v i := by
  rw [real_inner_comm, inner_zVec_right]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- The standard integer lattice `ℤⁿ ⊂ ℝⁿ` inside `EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
noncomputable def stdZLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)

theorem stdZLattice_def (n : ℕ) :
    stdZLattice n =
      Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) := by
  rfl

instance instDiscreteTopologyStdZLattice (n : ℕ) : DiscreteTopology (stdZLattice n) := by
  exact inferInstanceAs
    (DiscreteTopology (Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)))

instance instIsZLatticeStdZLattice (n : ℕ) : IsZLattice ℝ (stdZLattice n) where
  span_top := by
    let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
    exact (instIsZLatticeRealSpan b).span_top

theorem zVec_mem_stdZLattice {n : ℕ} (x : Fin n → ℤ) : zVec x ∈ stdZLattice n := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hx : zVec x = ∑ i : Fin n, x i • b i := by
    ext j
    simp [b, EuclideanSpace.basisFun_apply, Pi.single_apply, zsmul_eq_mul]
  rw [hx, stdZLattice]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (x i) (Submodule.subset_span ⟨i, rfl⟩)

@[simp, grind =]
theorem mem_stdZLattice_iff {n : ℕ} {v : EuclideanSpace ℝ (Fin n)} :
    v ∈ stdZLattice n ↔ ∃ x : Fin n → ℤ, zVec x = v := by
  constructor
  · intro hv
    rw [stdZLattice, Submodule.mem_span_range_iff_exists_fun] at hv
    rcases hv with ⟨x, rfl⟩
    refine ⟨x, ?_⟩
    ext j
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply, zsmul_eq_mul]
  · rintro ⟨x, rfl⟩
    exact zVec_mem_stdZLattice x

/-- Equivalence between integer tuples `Fin n → ℤ` and elements of `stdZLattice n`. -/
@[nolint defsWithUnderscore]
noncomputable def zVecEquivStdZLattice (n : ℕ) : (Fin n → ℤ) ≃ stdZLattice n :=
  Equiv.ofBijective (fun x ↦ ⟨zVec x, zVec_mem_stdZLattice x⟩)
    ⟨fun _ _ h ↦ zVec_injective (Subtype.ext_iff.mp h),
      fun ⟨_, hv⟩ ↦ (mem_stdZLattice_iff.mp hv).imp fun _ hx ↦ Subtype.ext hx⟩

@[simp, grind =]
theorem coe_zVecEquivStdZLattice {n : ℕ} (x : Fin n → ℤ) :
    (zVecEquivStdZLattice n x : EuclideanSpace ℝ (Fin n)) = zVec x := by
  rfl

@[simp]
theorem covolume_stdZLattice (n : ℕ) : ZLattice.covolume (stdZLattice n) = 1 := by
  let o := EuclideanSpace.basisFun (Fin n) ℝ
  have hfund : IsAddFundamentalDomain (stdZLattice n) (ZSpan.fundamentalDomain o.toBasis) volume :=
    ZSpan.isAddFundamentalDomain o.toBasis volume
  rw [ZLattice.covolume_eq_measure_fundamentalDomain (stdZLattice n) volume hfund]
  exact o.volume_real_fundamentalDomain

/-! ## Section 2.1: Quadratic Form, Loewner Order, and Spectral Ranges -/

/-- The quadratic form `x ↦ ⟨B x, x⟩` on `EuclideanSpace ℝ (Fin n)` associated with an `n × n`
real matrix `B`. -/
@[nolint defsWithUnderscore]
noncomputable def quadForm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪x, Matrix.toEuclideanLin B x⟫_ℝ

theorem quadForm_def {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm B x = ⟪x, Matrix.toEuclideanLin B x⟫_ℝ := by
  rfl

theorem quadForm_eq_inner_left {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm B x = ⟪Matrix.toEuclideanLin B x, x⟫_ℝ :=
  real_inner_comm _ _

theorem quadForm_eq_dotProduct {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm B x = WithLp.ofLp x ⬝ᵥ (B *ᵥ WithLp.ofLp x) := by
  have h : Matrix.toEuclideanLin B x = Matrix.toEuclideanCLM (𝕜 := ℝ) B x := by
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    rfl
  rw [quadForm_def, h, Matrix.inner_toEuclideanCLM]

@[simp, grind =]
theorem quadForm_zVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℤ) :
    quadForm B (zVec x) = (fun i ↦ (x i : ℝ)) ⬝ᵥ (B *ᵥ fun i ↦ (x i : ℝ)) :=
  quadForm_eq_dotProduct B (zVec x)

@[simp, grind =]
theorem quadForm_zero {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : quadForm B 0 = 0 := by
  simp [quadForm_def]

@[simp, grind =]
theorem quadForm_neg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm B (-x) = quadForm B x := by
  simp [quadForm_def]

@[simp, grind =]
theorem quadForm_one {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (1 : Matrix (Fin n) (Fin n) ℝ) x = ‖x‖ ^ 2 := by
  rw [quadForm_eq_dotProduct, one_mulVec, EuclideanSpace.norm_sq_eq]
  simp [dotProduct, sq]

@[simp, grind =]
theorem quadForm_smul {n : ℕ} (c : ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (c • B) x = c * quadForm B x := by
  rw [quadForm_def, quadForm_def, map_smul, LinearMap.smul_apply, inner_smul_right]

@[simp, grind =]
theorem quadForm_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (A + B) x = quadForm A x + quadForm B x := by
  rw [quadForm_def, quadForm_def, quadForm_def, map_add, LinearMap.add_apply, inner_add_right]

theorem quadForm_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (A - B) x = quadForm A x - quadForm B x := by
  rw [quadForm_def, quadForm_def, quadForm_def, map_sub, LinearMap.sub_apply, inner_sub_right]

theorem quadForm_transpose_mul_self {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    quadForm (Aᵀ * A) x = ‖Matrix.toEuclideanLin A x‖ ^ 2 := by
  rw [quadForm_eq_dotProduct, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose,
    EuclideanSpace.norm_sq_eq]
  change (A *ᵥ x.ofLp) ⬝ᵥ (A *ᵥ x.ofLp) = ∑ i : Fin m, ‖(WithLp.toLp 2 (A *ᵥ x.ofLp)) i‖ ^ 2
  simp [dotProduct, sq]

theorem quadForm_nonneg_of_posSemidef {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ quadForm B x := by
  rw [quadForm_eq_dotProduct]
  simpa using hB.re_dotProduct_nonneg x.ofLp

theorem quadForm_pos_of_posDef {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < quadForm B x := by
  rw [quadForm_eq_dotProduct]
  have hx' : x.ofLp ≠ 0 := by
    intro h0
    apply hx
    exact WithLp.ofLp_injective 2 h0
  simpa using hB.re_dotProduct_pos hx'

/-- The Loewner order `A ≼ B` on `n × n` real matrices, defined by positive semidefiniteness of
`B - A`. -/
@[nolint defsWithUnderscore]
def loewnerLE {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (B - A).PosSemidef

theorem loewnerLE_def {n : ℕ} :
    (@loewnerLE n) = fun A B : Matrix (Fin n) (Fin n) ℝ ↦ (B - A).PosSemidef := by
  rfl

@[simp, grind =]
theorem loewnerLE_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} :
    loewnerLE A B ↔ (B - A).PosSemidef := by
  rfl

theorem loewnerLE_refl {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : loewnerLE A A := by
  simp [PosSemidef.zero]

theorem loewnerLE_trans {n : ℕ} {A B C : Matrix (Fin n) (Fin n) ℝ}
    (hAB : loewnerLE A B) (hBC : loewnerLE B C) : loewnerLE A C := by
  rw [loewnerLE_iff] at hAB hBC ⊢
  have hEq : C - A = (C - B) + (B - A) := by abel
  rw [hEq]
  exact hBC.add hAB

theorem quadForm_le_of_loewnerLE {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAB : loewnerLE A B) (x : EuclideanSpace ℝ (Fin n)) :
    quadForm A x ≤ quadForm B x := by
  have h := quadForm_nonneg_of_posSemidef hAB x
  rw [quadForm_sub] at h
  linarith

theorem loewnerLE_iff_forall_quadForm_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    loewnerLE A B ↔ ∀ x : EuclideanSpace ℝ (Fin n), quadForm A x ≤ quadForm B x := by
  constructor
  · exact quadForm_le_of_loewnerLE
  · intro h
    rw [loewnerLE_iff, posSemidef_iff_dotProduct_mulVec]
    refine ⟨hB.sub hA, fun v ↦ ?_⟩
    have hv := h (WithLp.toLp 2 v)
    rw [quadForm_eq_dotProduct, quadForm_eq_dotProduct] at hv
    have hsub : star v ⬝ᵥ ((B - A) *ᵥ v) = v ⬝ᵥ (B *ᵥ v) - v ⬝ᵥ (A *ᵥ v) := by
      simp [sub_mulVec, dotProduct_sub]
    linarith

theorem loewnerLE_smul_one {n : ℕ} {a b : ℝ} (hab : a ≤ b) :
    loewnerLE (a • (1 : Matrix (Fin n) (Fin n) ℝ)) (b • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
  have ha : (a • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by simp [IsHermitian]
  have hb : (b • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by simp [IsHermitian]
  rw [loewnerLE_iff_forall_quadForm_le ha hb]
  intro x
  rw [quadForm_smul, quadForm_smul, quadForm_one]
  exact mul_le_mul_of_nonneg_right hab (sq_nonneg ‖x‖)

private lemma opNorm_unitary_le_one {n : ℕ} (U : unitaryGroup (Fin n) ℝ) :
    ‖(U : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
  have hmul : ‖(U : Matrix (Fin n) (Fin n) ℝ)‖ * ‖(U : Matrix (Fin n) (Fin n) ℝ)‖ =
      ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ := by
    rw [← l2_opNorm_conjTranspose_mul_self, ← star_eq_conjTranspose, Unitary.coe_star_mul_self]
  have hone : ‖(1 : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ ?_
    simp
  nlinarith [norm_nonneg (U : Matrix (Fin n) (Fin n) ℝ)]

private lemma eigenvalues_le_of_loewnerLE_smul_one {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsHermitian) {α : ℝ} (hCα : loewnerLE C (α • 1)) (i : Fin n) :
    hC.eigenvalues i ≤ α := by
  let v := hC.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hC.eigenvectorBasis.orthonormal.1 i
  have hq : quadForm C v ≤ quadForm (α • 1) v := quadForm_le_of_loewnerLE hCα v
  have hCv : quadForm C v = hC.eigenvalues i := by
    rw [quadForm_eq_dotProduct, hC.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]
    have hv2 : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have := congrArg (fun r : ℝ ↦ r ^ 2) hv_norm
      rw [EuclideanSpace.norm_sq_eq] at this
      simpa [dotProduct, sq] using this
    rw [hv2, mul_one]
  rw [hCv, quadForm_smul, quadForm_one, hv_norm, one_pow, mul_one] at hq
  exact hq

private lemma le_eigenvalues_of_smul_one_loewnerLE {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : C.IsHermitian) {α : ℝ} (hαC : loewnerLE (α • 1) C) (i : Fin n) :
    α ≤ hC.eigenvalues i := by
  let v := hC.eigenvectorBasis i
  have hv_norm : ‖v‖ = 1 := hC.eigenvectorBasis.orthonormal.1 i
  have hq : quadForm (α • 1) v ≤ quadForm C v := quadForm_le_of_loewnerLE hαC v
  have hCv : quadForm C v = hC.eigenvalues i := by
    rw [quadForm_eq_dotProduct, hC.mulVec_eigenvectorBasis, dotProduct_smul, smul_eq_mul]
    have hv2 : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have := congrArg (fun r : ℝ ↦ r ^ 2) hv_norm
      rw [EuclideanSpace.norm_sq_eq] at this
      simpa [dotProduct, sq] using this
    rw [hv2, mul_one]
  rw [hCv, quadForm_smul, quadForm_one, hv_norm, one_pow, mul_one] at hq
  exact hq

/-- If `C` is positive semidefinite and `C ≼ α I` with `0 ≤ α`, then `‖C‖ ≤ α` in the operator
norm. -/
theorem opNorm_le_of_posSemidef_of_loewnerLE_smul_one {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    {α : ℝ} (hC : C.PosSemidef) (hCα : loewnerLE C (α • 1)) (hα : 0 ≤ α) :
    ‖C‖ ≤ α := by
  let hH := hC.isHermitian
  let U := hH.eigenvectorUnitary
  have hspec : C = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal hH.eigenvalues *
      star (U : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hdiag : ‖(diagonal hH.eigenvalues : Matrix (Fin n) (Fin n) ℝ)‖ ≤ α := by
    rw [l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hα).mpr fun i ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hC.eigenvalues_nonneg i)]
    exact eigenvalues_le_of_loewnerLE_smul_one hH hCα i
  have hU : ‖(U : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := opNorm_unitary_le_one U
  have hUstar : ‖star (U : Matrix (Fin n) (Fin n) ℝ)‖ ≤ 1 := by
    rw [star_eq_conjTranspose, l2_opNorm_conjTranspose]
    exact hU
  rw [hspec]
  calc
    ‖(U : Matrix (Fin n) (Fin n) ℝ) * diagonal hH.eigenvalues *
        star (U : Matrix (Fin n) (Fin n) ℝ)‖
      ≤ ‖(U : Matrix (Fin n) (Fin n) ℝ) * diagonal hH.eigenvalues‖ *
          ‖star (U : Matrix (Fin n) (Fin n) ℝ)‖ := l2_opNorm_mul _ _
    _ ≤ (‖(U : Matrix (Fin n) (Fin n) ℝ)‖ *
          ‖(diagonal hH.eigenvalues : Matrix (Fin n) (Fin n) ℝ)‖) * 1 := by
        gcongr
        exact l2_opNorm_mul _ _
    _ ≤ (1 * α) * 1 := by gcongr
    _ = α := by ring

/-- Inversion reverses scalar Loewner bounds on a positive definite matrix. -/
theorem loewnerLE_inv_of_posDef {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {a b : ℝ}
    (hB : B.PosDef) (ha : 0 < a) (hlo : loewnerLE (a • 1) B) (hhi : loewnerLE B (b • 1)) :
    loewnerLE (b⁻¹ • 1) B⁻¹ ∧ loewnerLE B⁻¹ (a⁻¹ • 1) := by
  let hH := hB.isHermitian
  let U := hH.eigenvectorUnitary
  let d := hH.eigenvalues
  have hd_pos : ∀ i, 0 < d i := hB.eigenvalues_pos
  have hspec : B = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal d *
      star (U : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [d, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hUUstar : (U : Matrix (Fin n) (Fin n) ℝ) * star (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  have hUstarU : star (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hBinv : B⁻¹ = (U : Matrix (Fin n) (Fin n) ℝ) * diagonal d⁻¹ *
      star (U : Matrix (Fin n) (Fin n) ℝ) := by
    apply inv_eq_right_inv
    rw [hspec]
    have hdd : diagonal d * diagonal d⁻¹ = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      ext i
      exact mul_inv_cancel₀ (hd_pos i).ne'
    calc
      (U : Matrix (Fin n) (Fin n) ℝ) * diagonal d * star (U : Matrix (Fin n) (Fin n) ℝ) *
          ((U : Matrix (Fin n) (Fin n) ℝ) * diagonal d⁻¹ * star (U : Matrix (Fin n) (Fin n) ℝ))
        = (U : Matrix (Fin n) (Fin n) ℝ) * (diagonal d *
            (star (U : Matrix (Fin n) (Fin n) ℝ) * (U : Matrix (Fin n) (Fin n) ℝ)) *
            diagonal d⁻¹) * star (U : Matrix (Fin n) (Fin n) ℝ) := by
            simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [hUstarU, Matrix.mul_one, hdd, Matrix.mul_one, hUUstar]
  have hU_unit : IsUnit (U : Matrix (Fin n) (Fin n) ℝ) :=
    isUnit_iff_exists_inv.mpr ⟨star (U : Matrix (Fin n) (Fin n) ℝ), hUUstar⟩
  have hscalar : ∀ c : ℝ, c • (1 : Matrix (Fin n) (Fin n) ℝ) =
      (U : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun _ ↦ c) *
        star (U : Matrix (Fin n) (Fin n) ℝ) := fun c ↦ by
    have hdiagc : diagonal (fun _ : Fin n ↦ c) = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiagc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUstar]
  constructor
  · rw [loewnerLE_iff, hBinv, hscalar b⁻¹]
    have hdiff :
        (U : Matrix (Fin n) (Fin n) ℝ) * diagonal d⁻¹ * star (U : Matrix (Fin n) (Fin n) ℝ) -
          (U : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun _ ↦ b⁻¹) *
            star (U : Matrix (Fin n) (Fin n) ℝ) =
        (U : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun i ↦ (d i)⁻¹ - b⁻¹) *
          star (U : Matrix (Fin n) (Fin n) ℝ) := by
      rw [← sub_mul, ← mul_sub, diagonal_sub]
      rfl
    rw [hdiff, hU_unit.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff]
    intro i
    have hdi_le : d i ≤ b := eigenvalues_le_of_loewnerLE_smul_one hH hhi i
    exact sub_nonneg.mpr (inv_anti₀ (hd_pos i) hdi_le)
  · rw [loewnerLE_iff, hBinv, hscalar a⁻¹]
    have hdiff :
        (U : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun _ ↦ a⁻¹) *
            star (U : Matrix (Fin n) (Fin n) ℝ) -
          (U : Matrix (Fin n) (Fin n) ℝ) * diagonal d⁻¹ * star (U : Matrix (Fin n) (Fin n) ℝ) =
        (U : Matrix (Fin n) (Fin n) ℝ) * diagonal (fun i ↦ a⁻¹ - (d i)⁻¹) *
          star (U : Matrix (Fin n) (Fin n) ℝ) := by
      rw [← sub_mul, ← mul_sub, diagonal_sub]
      rfl
    rw [hdiff, hU_unit.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff]
    intro i
    have ha_le : a ≤ d i := le_eigenvalues_of_smul_one_loewnerLE hH hlo i
    exact sub_nonneg.mpr (inv_anti₀ ha ha_le)

/-- The exact upper eigenvalue bound `s + (e^s / 4) (1 - e^{-s})^2 (1 - e^{-2s})` from `(2.1.1)`. -/
@[nolint defsWithUnderscore]
noncomputable def directThetaUpper (s : ℝ) : ℝ :=
  s + Real.exp s / 4 * (1 - Real.exp (-s)) ^ 2 * (1 - Real.exp (-2 * s))

theorem directThetaUpper_def :
    directThetaUpper = fun s : ℝ ↦
      s + Real.exp s / 4 * (1 - Real.exp (-s)) ^ 2 * (1 - Real.exp (-2 * s)) := by
  rfl

@[simp, grind =]
theorem directThetaUpper_apply (s : ℝ) :
    directThetaUpper s =
      s + Real.exp s / 4 * (1 - Real.exp (-s)) ^ 2 * (1 - Real.exp (-2 * s)) := by
  rfl

/-- The simplified upper eigenvalue bound `s + e^s / 5` from `(2.1.2)`. -/
@[nolint defsWithUnderscore]
noncomputable def simpleDirectThetaUpper (s : ℝ) : ℝ :=
  s + Real.exp s / 5

theorem simpleDirectThetaUpper_def :
    simpleDirectThetaUpper = fun s : ℝ ↦ s + Real.exp s / 5 := by
  rfl

@[simp, grind =]
theorem simpleDirectThetaUpper_apply (s : ℝ) :
    simpleDirectThetaUpper s = s + Real.exp s / 5 := by
  rfl

/-- Spectral condition `(2.1.1)` for direct log-concave approximation of `Θ(B)`. -/
@[nolint defsWithUnderscore]
def InDirectThetaRange {n : ℕ} (s : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  1 ≤ s ∧ B.PosDef ∧ loewnerLE (s • 1) B ∧ loewnerLE B (directThetaUpper s • 1)

theorem inDirectThetaRange_def {n : ℕ} :
    (@InDirectThetaRange n) = fun s B ↦
      1 ≤ s ∧ B.PosDef ∧ loewnerLE (s • 1) B ∧ loewnerLE B (directThetaUpper s • 1) := by
  rfl

@[simp, grind =]
theorem inDirectThetaRange_iff {n : ℕ} {s : ℝ} {B : Matrix (Fin n) (Fin n) ℝ} :
    InDirectThetaRange s B ↔
      1 ≤ s ∧ B.PosDef ∧ loewnerLE (s • 1) B ∧ loewnerLE B (directThetaUpper s • 1) := by
  rfl

/-- Simplified spectral condition `(2.1.2)` for direct log-concave approximation of `Θ(B)`. -/
@[nolint defsWithUnderscore]
def InSimpleDirectThetaRange {n : ℕ} (s : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  3 ≤ s ∧ B.PosDef ∧ loewnerLE (s • 1) B ∧ loewnerLE B (simpleDirectThetaUpper s • 1)

theorem inSimpleDirectThetaRange_def {n : ℕ} :
    (@InSimpleDirectThetaRange n) = fun s B ↦
      3 ≤ s ∧ B.PosDef ∧ loewnerLE (s • 1) B ∧ loewnerLE B (simpleDirectThetaUpper s • 1) := by
  rfl

@[simp, grind =]
theorem inSimpleDirectThetaRange_iff {n : ℕ} {s : ℝ} {B : Matrix (Fin n) (Fin n) ℝ} :
    InSimpleDirectThetaRange s B ↔
      3 ≤ s ∧ B.PosDef ∧ loewnerLE (s • 1) B ∧ loewnerLE B (simpleDirectThetaUpper s • 1) := by
  rfl

/-- Spectral condition `(2.1.3)` for approximating `Θ(B, y)` via theta reciprocity. -/
@[nolint defsWithUnderscore]
def InReciprocalThetaRange {n : ℕ} (s : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  1 ≤ s ∧ B.PosDef ∧ loewnerLE ((Real.pi ^ 2 * (directThetaUpper s)⁻¹) • 1) B ∧
    loewnerLE B ((Real.pi ^ 2 * s⁻¹) • 1)

theorem inReciprocalThetaRange_def {n : ℕ} :
    (@InReciprocalThetaRange n) = fun s B ↦
      1 ≤ s ∧ B.PosDef ∧ loewnerLE ((Real.pi ^ 2 * (directThetaUpper s)⁻¹) • 1) B ∧
        loewnerLE B ((Real.pi ^ 2 * s⁻¹) • 1) := by
  rfl

@[simp, grind =]
theorem inReciprocalThetaRange_iff {n : ℕ} {s : ℝ} {B : Matrix (Fin n) (Fin n) ℝ} :
    InReciprocalThetaRange s B ↔
      1 ≤ s ∧ B.PosDef ∧ loewnerLE ((Real.pi ^ 2 * (directThetaUpper s)⁻¹) • 1) B ∧
        loewnerLE B ((Real.pi ^ 2 * s⁻¹) • 1) := by
  rfl

/-- Simplified spectral condition `(2.1.4)` for approximating `Θ(B, y)` via theta reciprocity. -/
@[nolint defsWithUnderscore]
def InSimpleReciprocalThetaRange {n : ℕ} (s : ℝ) (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  3 ≤ s ∧ B.PosDef ∧ loewnerLE ((Real.pi ^ 2 * (simpleDirectThetaUpper s)⁻¹) • 1) B ∧
    loewnerLE B ((Real.pi ^ 2 * s⁻¹) • 1)

theorem inSimpleReciprocalThetaRange_def {n : ℕ} :
    (@InSimpleReciprocalThetaRange n) = fun s B ↦
      3 ≤ s ∧ B.PosDef ∧ loewnerLE ((Real.pi ^ 2 * (simpleDirectThetaUpper s)⁻¹) • 1) B ∧
        loewnerLE B ((Real.pi ^ 2 * s⁻¹) • 1) := by
  rfl

@[simp, grind =]
theorem inSimpleReciprocalThetaRange_iff {n : ℕ} {s : ℝ} {B : Matrix (Fin n) (Fin n) ℝ} :
    InSimpleReciprocalThetaRange s B ↔
      3 ≤ s ∧ B.PosDef ∧ loewnerLE ((Real.pi ^ 2 * (simpleDirectThetaUpper s)⁻¹) • 1) B ∧
        loewnerLE B ((Real.pi ^ 2 * s⁻¹) • 1) := by
  rfl

theorem lt_directThetaUpper_of_pos {s : ℝ} (hs : 0 < s) : s < directThetaUpper s := by
  rw [directThetaUpper_apply]
  have h1 : 0 < 1 - Real.exp (-s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h2 : 0 < 1 - Real.exp (-2 * s) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hexp : 0 < Real.exp s / 4 := div_pos (Real.exp_pos s) (by norm_num)
  linarith [mul_pos (mul_pos hexp (sq_pos_of_pos h1)) h2]

theorem directThetaUpper_pos {s : ℝ} (hs : 0 < s) : 0 < directThetaUpper s :=
  lt_trans hs (lt_directThetaUpper_of_pos hs)

theorem simpleDirectThetaUpper_pos {s : ℝ} (hs : 0 ≤ s) : 0 < simpleDirectThetaUpper s := by
  rw [simpleDirectThetaUpper_apply]
  linarith [Real.exp_pos s]

private lemma exp_three_ge : (729 / 64 : ℝ) ≤ Real.exp 3 := by
  have h12 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2) := by
    linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
  have hpow : Real.exp (1 / 2) ^ 6 = Real.exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  calc
    (729 / 64 : ℝ) = (3 / 2 : ℝ) ^ 6 := by norm_num
    _ ≤ Real.exp (1 / 2) ^ 6 := pow_le_pow_left₀ (by norm_num) h12 6
    _ = Real.exp 3 := hpow

theorem simpleDirectThetaUpper_le_directThetaUpper {s : ℝ} (hs : 3 ≤ s) :
    simpleDirectThetaUpper s ≤ directThetaUpper s := by
  rw [simpleDirectThetaUpper_apply, directThetaUpper_apply]
  have hexps : (729 / 64 : ℝ) ≤ Real.exp s :=
    exp_three_ge.trans (Real.exp_le_exp.mpr hs)
  have hns : Real.exp (-s) ≤ 64 / 729 := by
    rw [Real.exp_neg]
    calc
      (Real.exp s)⁻¹ ≤ (729 / 64 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hexps
      _ = 64 / 729 := by norm_num
  have hn2s : Real.exp (-2 * s) ≤ (64 / 729 : ℝ) ^ 2 := by
    have hsq : Real.exp (-2 * s) = Real.exp (-s) ^ 2 := by
      rw [← Real.exp_nat_mul]
      ring_nf
    rw [hsq]
    exact pow_le_pow_left₀ (Real.exp_pos (-s)).le hns 2
  have h1 : (665 / 729 : ℝ) ≤ 1 - Real.exp (-s) := by linarith
  have h2 : 1 - (64 / 729 : ℝ) ^ 2 ≤ 1 - Real.exp (-2 * s) := by linarith
  have hprod :
      (1 / 5 : ℝ) ≤ (1 / 4 : ℝ) * (1 - Real.exp (-s)) ^ 2 * (1 - Real.exp (-2 * s)) := by
    calc
      (1 / 5 : ℝ) ≤ (1 / 4 : ℝ) * (665 / 729 : ℝ) ^ 2 * (1 - (64 / 729 : ℝ) ^ 2) := by norm_num
      _ ≤ (1 / 4 : ℝ) * (1 - Real.exp (-s)) ^ 2 * (1 - Real.exp (-2 * s)) := by
        have hsq : (665 / 729 : ℝ) ^ 2 ≤ (1 - Real.exp (-s)) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) h1 2
        have h2_nn : (0 : ℝ) ≤ 1 - (64 / 729 : ℝ) ^ 2 := by norm_num
        have h14_le : (1 / 4 : ℝ) * (665 / 729 : ℝ) ^ 2 ≤
            (1 / 4 : ℝ) * (1 - Real.exp (-s)) ^ 2 := by linarith
        exact mul_le_mul h14_le h2 h2_nn (by positivity)
  have hexp_pos : 0 ≤ Real.exp s := (Real.exp_pos s).le
  have hmul := mul_le_mul_of_nonneg_left hprod hexp_pos
  linarith

theorem inDirectThetaRange_of_inSimpleDirectThetaRange {n : ℕ} {s : ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (h : InSimpleDirectThetaRange s B) :
    InDirectThetaRange s B := by
  rcases h with ⟨hs, hB, hlo, hhi⟩
  refine ⟨by linarith, hB, hlo, loewnerLE_trans hhi ?_⟩
  exact loewnerLE_smul_one (simpleDirectThetaUpper_le_directThetaUpper hs)

theorem inReciprocalThetaRange_of_inSimpleReciprocalThetaRange {n : ℕ} {s : ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (h : InSimpleReciprocalThetaRange s B) :
    InReciprocalThetaRange s B := by
  rcases h with ⟨hs, hB, hlo, hhi⟩
  refine ⟨by linarith, hB, loewnerLE_trans ?_ hlo, hhi⟩
  apply loewnerLE_smul_one
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg Real.pi)
  exact inv_anti₀ (simpleDirectThetaUpper_pos (by linarith))
    (simpleDirectThetaUpper_le_directThetaUpper hs)

theorem loewnerLE_smul_pos {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hAB : loewnerLE A B) :
    loewnerLE (c • A) (c • B) := by
  rw [loewnerLE_iff, ← smul_sub]
  exact hAB.smul hc

theorem inDirectThetaRange_pi_sq_inv_of_inReciprocalThetaRange {n : ℕ} {s : ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (h : InReciprocalThetaRange s B) :
    InDirectThetaRange s (Real.pi ^ 2 • B⁻¹) := by
  rcases h with ⟨hs, hB, hlo, hhi⟩
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hu_pos : 0 < directThetaUpper s := directThetaUpper_pos (by linarith)
  have ha_pos : 0 < Real.pi ^ 2 * (directThetaUpper s)⁻¹ :=
    mul_pos hpi (inv_pos.mpr hu_pos)
  obtain ⟨hinv_lo, hinv_hi⟩ := loewnerLE_inv_of_posDef hB ha_pos hlo hhi
  refine ⟨hs, hB.inv.smul hpi, ?_, ?_⟩
  · have h1 := loewnerLE_smul_pos hpi.le hinv_lo
    rw [smul_smul] at h1
    have h2 : Real.pi ^ 2 * (Real.pi ^ 2 * s⁻¹)⁻¹ = s := by
      field_simp [hpi.ne']
    rwa [h2] at h1
  · have h1 := loewnerLE_smul_pos hpi.le hinv_hi
    rw [smul_smul] at h1
    have h2 : Real.pi ^ 2 * (Real.pi ^ 2 * (directThetaUpper s)⁻¹)⁻¹ = directThetaUpper s := by
      field_simp [hpi.ne', hu_pos.ne']
    rwa [h2] at h1

theorem inReciprocalThetaRange_pi_sq_inv_of_inDirectThetaRange {n : ℕ} {s : ℝ}
    {B : Matrix (Fin n) (Fin n) ℝ} (h : InDirectThetaRange s B) :
    InReciprocalThetaRange s (Real.pi ^ 2 • B⁻¹) := by
  rcases h with ⟨hs, hB, hlo, hhi⟩
  have hs_pos : 0 < s := by linarith
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  obtain ⟨hinv_lo, hinv_hi⟩ := loewnerLE_inv_of_posDef hB hs_pos hlo hhi
  refine ⟨hs, hB.inv.smul hpi, ?_, ?_⟩
  · simpa [smul_smul] using loewnerLE_smul_pos hpi.le hinv_lo
  · simpa [smul_smul] using loewnerLE_smul_pos hpi.le hinv_hi

/-- Non-scalar anisotropic positive definite matrix witness in `InSimpleDirectThetaRange` for all
`n ≥ 2`, showing non-vacuity of the spectral hypotheses `(2.1.1)`–`(2.1.4)`. -/
theorem exists_anisotropic_inSimpleDirectThetaRange (n : ℕ) :
    ∃ B : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ,
      InSimpleDirectThetaRange 3 B ∧ B (0 : Fin (n + 2)) 0 ≠ B (1 : Fin (n + 2)) 1 := by
  refine ⟨diagonal (fun i : Fin (n + 2) ↦ if i = 0 then (3 : ℝ) else 4), ?_, ?_⟩
  · refine ⟨le_rfl, posDef_diagonal_iff.mpr fun i ↦ ?_, ?_, ?_⟩
    · split_ifs <;> norm_num
    · rw [loewnerLE_iff, ← diagonal_one, ← Matrix.diagonal_smul, diagonal_sub,
        posSemidef_diagonal_iff]
      intro i
      simp only [Pi.smul_apply, smul_eq_mul, mul_one]
      split_ifs <;> norm_num
    · rw [loewnerLE_iff, ← diagonal_one, ← Matrix.diagonal_smul, diagonal_sub,
        posSemidef_diagonal_iff]
      intro i
      simp only [Pi.smul_apply, smul_eq_mul, mul_one, simpleDirectThetaUpper_apply]
      have hexp3 := exp_three_ge
      split_ifs <;> linarith
  · simp

/-! ## Section 3: Jacobi Cosine Factors and Log-Concave Integrands -/

/-- The `k`-th (`0`-indexed, corresponding to `k + 1` in the paper's `1`-indexed product) Jacobi
cosine factor `1 + 2 q^{2k+1} cos θ + q^{4k+2}`. -/
@[nolint defsWithUnderscore]
noncomputable def jacobiCosFactor (q θ : ℝ) (k : ℕ) : ℝ :=
  1 + 2 * q ^ (2 * k + 1) * Real.cos θ + q ^ (4 * k + 2)

theorem jacobiCosFactor_def :
    jacobiCosFactor = fun (q θ : ℝ) (k : ℕ) ↦
      1 + 2 * q ^ (2 * k + 1) * Real.cos θ + q ^ (4 * k + 2) := by
  rfl

@[simp, grind =]
theorem jacobiCosFactor_apply (q θ : ℝ) (k : ℕ) :
    jacobiCosFactor q θ k = 1 + 2 * q ^ (2 * k + 1) * Real.cos θ + q ^ (4 * k + 2) := by
  rfl

theorem sq_one_sub_le_jacobiCosFactor {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) (k : ℕ) :
    (1 - q ^ (2 * k + 1)) ^ 2 ≤ jacobiCosFactor q θ k := by
  rw [jacobiCosFactor_apply]
  have hpow : q ^ (4 * k + 2) = (q ^ (2 * k + 1)) ^ 2 := by
    rw [← pow_mul]
    ring_nf
  rw [hpow]
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hqpow : 0 ≤ q ^ (2 * k + 1) := pow_nonneg hq _
  nlinarith

theorem jacobiCosFactor_le_sq_one_add {q : ℝ} (hq : 0 ≤ q) (θ : ℝ) (k : ℕ) :
    jacobiCosFactor q θ k ≤ (1 + q ^ (2 * k + 1)) ^ 2 := by
  rw [jacobiCosFactor_apply]
  have hpow : q ^ (4 * k + 2) = (q ^ (2 * k + 1)) ^ 2 := by
    rw [← pow_mul]
    ring_nf
  rw [hpow]
  have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hqpow : 0 ≤ q ^ (2 * k + 1) := pow_nonneg hq _
  nlinarith

theorem jacobiCosFactor_pos {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (θ : ℝ) (k : ℕ) :
    0 < jacobiCosFactor q θ k := by
  have hlt : q ^ (2 * k + 1) < 1 := pow_lt_one₀ hq₀ hq₁ (by omega)
  exact lt_of_lt_of_le (sq_pos_of_pos (sub_pos.mpr hlt)) (sq_one_sub_le_jacobiCosFactor hq₀ θ k)

/-- The affine phase `β_j + ∑_i a_{ij} τ_i` appearing in the `j`-th coordinate of Theorem 3.1. -/
@[nolint defsWithUnderscore]
noncomputable def phaseAngle {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (t : EuclideanSpace ℝ (Fin m)) (j : Fin n) : ℝ :=
  b j + ∑ i : Fin m, A i j * t i

theorem phaseAngle_def {m n : ℕ} :
    (@phaseAngle m n) = fun A b t j ↦ b j + ∑ i : Fin m, A i j * t i := by
  rfl

@[simp, grind =]
theorem phaseAngle_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (t : EuclideanSpace ℝ (Fin m)) (j : Fin n) :
    phaseAngle A b t j = b j + ∑ i : Fin m, A i j * t i := by
  rfl

/-- The infinite-product factor `F_{A,b,s}(t)` from Theorem 3.1. -/
@[nolint defsWithUnderscore]
noncomputable def thetaIntegrandFactor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (s : ℝ) (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∏ j : Fin n, ∏' k : ℕ, jacobiCosFactor (Real.exp (-s)) (phaseAngle A b t j) k

theorem thetaIntegrandFactor_def {m n : ℕ} :
    (@thetaIntegrandFactor m n) = fun A b s t ↦
      ∏ j : Fin n, ∏' k : ℕ, jacobiCosFactor (Real.exp (-s)) (phaseAngle A b t j) k := by
  rfl

@[simp, grind =]
theorem thetaIntegrandFactor_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (s : ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    thetaIntegrandFactor A b s t =
      ∏ j : Fin n, ∏' k : ℕ, jacobiCosFactor (Real.exp (-s)) (phaseAngle A b t j) k := by
  rfl

/-- The `K`-truncated product factor `F̂(t)` from Section 3.2. -/
@[nolint defsWithUnderscore]
noncomputable def truncThetaIntegrandFactor {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (s : ℝ) (K : ℕ) (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∏ j : Fin n, ∏ k ∈ Finset.range K, jacobiCosFactor (Real.exp (-s)) (phaseAngle A b t j) k

theorem truncThetaIntegrandFactor_def {m n : ℕ} :
    (@truncThetaIntegrandFactor m n) = fun A b s K t ↦
      ∏ j : Fin n, ∏ k ∈ Finset.range K,
        jacobiCosFactor (Real.exp (-s)) (phaseAngle A b t j) k := by
  rfl

@[simp, grind =]
theorem truncThetaIntegrandFactor_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (s : ℝ) (K : ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    truncThetaIntegrandFactor A b s K t =
      ∏ j : Fin n, ∏ k ∈ Finset.range K,
        jacobiCosFactor (Real.exp (-s)) (phaseAngle A b t j) k := by
  rfl

/-- The `K`-truncated log-concave integrand `G_{A,b,s,K}(t) = e^{-‖t‖²/2} F̂(t)` from
Theorem 3.1(2). -/
@[nolint defsWithUnderscore]
noncomputable def truncLogConcaveIntegrand {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (s : ℝ) (K : ℕ) (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  Real.exp (-‖t‖ ^ 2 / 2) * truncThetaIntegrandFactor A b s K t

theorem truncLogConcaveIntegrand_def {m n : ℕ} :
    (@truncLogConcaveIntegrand m n) = fun A b s K t ↦
      Real.exp (-‖t‖ ^ 2 / 2) * truncThetaIntegrandFactor A b s K t := by
  rfl

@[simp, grind =]
theorem truncLogConcaveIntegrand_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (s : ℝ) (K : ℕ) (t : EuclideanSpace ℝ (Fin m)) :
    truncLogConcaveIntegrand A b s K t =
      Real.exp (-‖t‖ ^ 2 / 2) * truncThetaIntegrandFactor A b s K t := by
  rfl

/-- The full un-truncated log-concave integrand `F_{A,b,s}(t) e^{-‖t‖²/2}` from Theorem 3.1. -/
@[nolint defsWithUnderscore]
noncomputable def fullLogConcaveIntegrand {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (s : ℝ) (t : EuclideanSpace ℝ (Fin m)) : ℝ :=
  thetaIntegrandFactor A b s t * Real.exp (-‖t‖ ^ 2 / 2)

theorem fullLogConcaveIntegrand_def {m n : ℕ} :
    (@fullLogConcaveIntegrand m n) = fun A b s t ↦
      thetaIntegrandFactor A b s t * Real.exp (-‖t‖ ^ 2 / 2) := by
  rfl

@[simp, grind =]
theorem fullLogConcaveIntegrand_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) (s : ℝ) (t : EuclideanSpace ℝ (Fin m)) :
    fullLogConcaveIntegrand A b s t =
      thetaIntegrandFactor A b s t * Real.exp (-‖t‖ ^ 2 / 2) := by
  rfl

/-- The normalizing infinite product `∏_{k=1}^∞ (1 - q^{2k})^n` in Theorem 3.1(1). -/
@[nolint defsWithUnderscore]
noncomputable def qEvenProd (q : ℝ) (n : ℕ) : ℝ :=
  ∏' k : ℕ, (1 - q ^ (2 * (k + 1))) ^ n

theorem qEvenProd_def :
    qEvenProd = fun (q : ℝ) (n : ℕ) ↦ ∏' k : ℕ, (1 - q ^ (2 * (k + 1))) ^ n := by
  rfl

@[simp, grind =]
theorem qEvenProd_apply (q : ℝ) (n : ℕ) :
    qEvenProd q n = ∏' k : ℕ, (1 - q ^ (2 * (k + 1))) ^ n := by
  rfl

/-- The `K`-truncated normalizing product `∏_{k=1}^K (1 - q^{2k})^n` in Section 3.2. -/
@[nolint defsWithUnderscore]
def truncQEvenProd (q : ℝ) (n K : ℕ) : ℝ :=
  ∏ k ∈ Finset.range K, (1 - q ^ (2 * (k + 1))) ^ n

theorem truncQEvenProd_def :
    truncQEvenProd = fun (q : ℝ) (n K : ℕ) ↦
      ∏ k ∈ Finset.range K, (1 - q ^ (2 * (k + 1))) ^ n := by
  rfl

@[simp, grind =]
theorem truncQEvenProd_apply (q : ℝ) (n K : ℕ) :
    truncQEvenProd q n K = ∏ k ∈ Finset.range K, (1 - q ^ (2 * (k + 1))) ^ n := by
  rfl

theorem truncThetaIntegrandFactor_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) (K : ℕ)
    (t : EuclideanSpace ℝ (Fin m)) :
    0 < truncThetaIntegrandFactor A b s K t := by
  rw [truncThetaIntegrandFactor_apply]
  refine Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k _ ↦ ?_
  exact jacobiCosFactor_pos (Real.exp_pos (-s)).le (Real.exp_lt_one_iff.mpr (by linarith)) _ k

theorem truncLogConcaveIntegrand_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : 0 < s) (K : ℕ)
    (t : EuclideanSpace ℝ (Fin m)) :
    0 < truncLogConcaveIntegrand A b s K t := by
  rw [truncLogConcaveIntegrand_apply]
  exact mul_pos (Real.exp_pos _) (truncThetaIntegrandFactor_pos A b hs K t)

theorem truncQEvenProd_pos {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) (n K : ℕ) :
    0 < truncQEvenProd q n K := by
  rw [truncQEvenProd_apply]
  refine Finset.prod_pos fun k _ ↦ pow_pos ?_ n
  exact sub_pos.mpr (pow_lt_one₀ hq₀ hq₁ (by omega))

end

end Papers.arxiv_2208_05405
