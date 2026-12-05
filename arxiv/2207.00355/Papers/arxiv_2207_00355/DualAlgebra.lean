module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayed Kossentini,
   "Radix form in Hyperbolic and Dual numbers", arXiv:2207.00355 (v1),
   https://arxiv.org/abs/2207.00355. Original paper copyright (c) 2022
   Sayed Kossentini, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized
   in Lean 4; no endorsement by the original author is implied.
   See README.md. -/

public import Papers.arxiv_2207_00355.DualOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Instances.TrivSqZeroExt

/-!
# Real Dual Numbers: Euclidean Operator Norm, Banach Lattice Algebra, and Dual Gaussian Integers

This module formalizes the Banach-lattice-algebraic norm and dual Gaussian integer foundations for
real dual numbers `ℝ[ε]` (`DualNumber ℝ`) and `ℤ[ε]` (`DualNumber ℤ`) from Sayed Kossentini,
*Radix form in Hyperbolic and Dual numbers* (`arXiv:2207.00355v1`, Section 2.2 lines 168–186,
eqs. (2.8)–(2.9), and Section 5 norm/lattice preliminaries), proved under standard Lean axioms:

1. **Matrix representation and Euclidean operator norm**: `toMatrix2`, `toMatrix2AlgHom`,
   `toEuclideanCLM`, `rieszNorm`, and the unit-sphere and `[0, 2π]` trigonometric supremum
   formulas (eq. (2.8)).
2. **Banach lattice algebra (`RieszDualNumber`)**: complete solid normed commutative `ℝ`-algebra
   `(𝔸, P_0^∞, ‖·‖_𝔸)` (`BanachLattice.IsVectorLatticeAlgebra`) homeomorphic to `DualNumber ℝ`
   and isomorphic to `ConePosDual 0`, plus the proof `not_isFAlgebra_rieszDualNumber` that
   `RieszDualNumber` is not an `f`-algebra.
3. **Inverse norm bounds**: `rieszNorm (1 ± ε) ≤ √3` and `rieszNorm ((a ± ε)⁻¹) ≤ √3 / |a| < 1`
   for every integer `a ≤ -2`.
4. **Dual Gaussian integers (`dualGaussianSubring`)**: quadratic identity (eq. (2.9)) on `ℤ[ε]`,
   injective embedding `castDualNumberIntRingHom : DualNumber ℤ →+* DualNumber ℝ`, isomorphism
   `dualNumberIntEquivGaussian`, closedness in `DualNumber ℝ`, and fundamental-parallelepiped
   decomposition with remainder norm at most `√3`.

## Source correspondence

- Section 2.2 (lines 168–177) and eq. (2.8): `toMatrix2`, `toMatrix2AlgHom`,
  `toEuclideanCLM`, `rieszNorm`, `rieszNorm_eq_sSup_sphere`, `rieszNorm_eq_sSup_trig`,
  `nonempty_trigImage`, `bddAbove_trigImage`, `RieszDualNumber`,
  `RieszDualNumber.instIsVectorLatticeAlgebra`, `not_isFAlgebra_rieszDualNumber`.
- Section 2.2 (lines 178–186) and eq. (2.9):
  `sq_sub_two_fst_mul_add_norm_int`, `castDualNumberIntRingHom`, `dualGaussianSubring`,
  `dualNumberIntEquivGaussian`.
- Section 5 norm and lattice preliminaries ( proof): `rieszNorm_one_add_eps_le`,
  `rieszNorm_one_sub_eps_le`, `rieszNorm_inv_add_eps_le`, `rieszNorm_inv_add_eps_lt_one`,
  `rieszNorm_inv_sub_eps_le`, `rieszNorm_inv_sub_eps_lt_one`, `isClosed_dualGaussianSubring`,
  `exists_mem_dualGaussianSubring_and_sub_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_00355.Dual

open TrivSqZeroExt DualNumber
open scoped Papers.arxiv_2207_00355.Dual

/-! ### 1. Euclidean operator norm, trigonometric supremum, and Banach lattice algebra -/

/-- Left-multiplication `2 × 2` real matrix `[[z.fst, 0], [z.snd, z.fst]]` representing `z` in the
standard basis `(1, ε)`. -/
def toMatrix2 (z : DualNumber ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![z.fst, 0], ![z.snd, z.fst]]

/-- Explicit `2 × 2` matrix formula for `toMatrix2`. -/
theorem toMatrix2_def (z : DualNumber ℝ) :
    toMatrix2 z = Matrix.of ![![z.fst, 0], ![z.snd, z.fst]] := rfl

/-- `toMatrix2` agrees with `Algebra.leftMulMatrix (TauCeti.dualNumberBasis ℝ)`. -/
theorem toMatrix2_eq_leftMulMatrix (z : DualNumber ℝ) :
    toMatrix2 z = Algebra.leftMulMatrix (TauCeti.dualNumberBasis ℝ) z :=
  (DualNumber.leftMulMatrix_dualNumberBasis z).symm

@[simp, grind =] theorem toMatrix2_zero : toMatrix2 0 = 0 := by
  rw [toMatrix2_eq_leftMulMatrix, map_zero]

@[simp, grind =] theorem toMatrix2_one : toMatrix2 1 = 1 := by
  rw [toMatrix2_eq_leftMulMatrix, map_one]

@[simp, grind =] theorem toMatrix2_add (z w : DualNumber ℝ) :
    toMatrix2 (z + w) = toMatrix2 z + toMatrix2 w := by
  rw [toMatrix2_eq_leftMulMatrix, toMatrix2_eq_leftMulMatrix, toMatrix2_eq_leftMulMatrix, map_add]

@[simp, grind =] theorem toMatrix2_mul (z w : DualNumber ℝ) :
    toMatrix2 (z * w) = toMatrix2 z * toMatrix2 w := by
  rw [toMatrix2_eq_leftMulMatrix, toMatrix2_eq_leftMulMatrix, toMatrix2_eq_leftMulMatrix, map_mul]

@[simp, grind =] theorem toMatrix2_smul (r : ℝ) (z : DualNumber ℝ) :
    toMatrix2 (r • z) = r • toMatrix2 z := by
  rw [toMatrix2_eq_leftMulMatrix, toMatrix2_eq_leftMulMatrix, map_smul]

/-- `toMatrix2` is injective. -/
theorem toMatrix2_injective : Function.Injective toMatrix2 := fun z w h ↦
  TrivSqZeroExt.ext (by simpa [toMatrix2] using congrFun (congrFun h 0) 0)
    (by simpa [toMatrix2] using congrFun (congrFun h 1) 0)

/-- `toMatrix2` bundled as an `ℝ`-algebra homomorphism
`DualNumber ℝ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ`. -/
def toMatrix2AlgHom : DualNumber ℝ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ where
  toFun := toMatrix2
  map_one' := toMatrix2_one
  map_mul' := toMatrix2_mul
  map_zero' := toMatrix2_zero
  map_add' := toMatrix2_add
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, toMatrix2_smul,
      toMatrix2_one]

@[simp, grind =] theorem toMatrix2AlgHom_apply (z : DualNumber ℝ) :
    toMatrix2AlgHom z = toMatrix2 z := rfl

/-- `ℝ`-algebra representation `DualNumber ℝ →ₐ[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ]
EuclideanSpace ℝ (Fin 2))` sending `z` to the continuous linear operator of `toMatrix2 z` on
two-dimensional Euclidean space. -/
noncomputable def toEuclideanCLM :
    DualNumber ℝ →ₐ[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
  (Module.End.toContinuousLinearMap (EuclideanSpace ℝ (Fin 2))).toAlgHom.comp
    ((Matrix.toLinAlgEquiv (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis).toAlgHom.comp
      toMatrix2AlgHom)

/-- Underlying linear map of `toEuclideanCLM z` is `Matrix.toEuclideanLin (toMatrix2 z)`. -/
theorem toEuclideanCLM_toLinearMap (z : DualNumber ℝ) :
    (toEuclideanCLM z).toLinearMap = Matrix.toEuclideanLin (toMatrix2 z) := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]; rfl

@[simp, grind =] theorem toEuclideanCLM_apply_zero (z : DualNumber ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : toEuclideanCLM z v 0 = z.fst * v 0 := by
  have h : (toEuclideanCLM z v : EuclideanSpace ℝ (Fin 2)) =
      Matrix.toEuclideanLin (toMatrix2 z) v := rfl
  rw [h]; simp [Matrix.toLpLin_apply, toMatrix2, dotProduct, Fin.sum_univ_two]

@[simp, grind =] theorem toEuclideanCLM_apply_one (z : DualNumber ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) : toEuclideanCLM z v 1 = z.snd * v 0 + z.fst * v 1 := by
  have h : (toEuclideanCLM z v : EuclideanSpace ℝ (Fin 2)) =
      Matrix.toEuclideanLin (toMatrix2 z) v := rfl
  rw [h]; simp [Matrix.toLpLin_apply, toMatrix2, dotProduct, Fin.sum_univ_two]

private lemma euclidean_norm_sq_fin_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]

private lemma norm_sq_toEuclideanCLM_apply (z : DualNumber ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖toEuclideanCLM z v‖ ^ 2 = (z.fst * v 0) ^ 2 + (z.snd * v 0 + z.fst * v 1) ^ 2 := by
  rw [euclidean_norm_sq_fin_two, toEuclideanCLM_apply_zero, toEuclideanCLM_apply_one]

/-- `toEuclideanCLM` is injective. -/
theorem toEuclideanCLM_injective : Function.Injective toEuclideanCLM := fun z w h ↦ by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he0 : toEuclideanCLM z e₀ 0 = toEuclideanCLM w e₀ 0 := by rw [h]
  have he1 : toEuclideanCLM z e₀ 1 = toEuclideanCLM w e₀ 1 := by rw [h]
  exact TrivSqZeroExt.ext (by simpa [e₀] using he0) (by simpa [e₀] using he1)

/-- Euclidean operator Banach-lattice-algebra norm `‖z‖_𝔸 := ‖toEuclideanCLM z‖` on
`DualNumber ℝ`. -/
noncomputable def rieszNorm (z : DualNumber ℝ) : ℝ := ‖toEuclideanCLM z‖

/-- Definitional unfolding of `rieszNorm`. -/
theorem rieszNorm_def (z : DualNumber ℝ) : rieszNorm z = ‖toEuclideanCLM z‖ := rfl

/-- `rieszNorm` is nonnegative for every `z : DualNumber ℝ`. -/
theorem rieszNorm_nonneg (z : DualNumber ℝ) : 0 ≤ rieszNorm z := norm_nonneg (toEuclideanCLM z)

@[simp, grind =] theorem rieszNorm_zero : rieszNorm 0 = 0 := by
  rw [rieszNorm_def, map_zero, norm_zero]

@[simp, grind =] theorem rieszNorm_one : rieszNorm 1 = 1 := by
  rw [rieszNorm_def, map_one, norm_one]

@[simp, grind =] theorem rieszNorm_neg (z : DualNumber ℝ) : rieszNorm (-z) = rieszNorm z := by
  rw [rieszNorm_def, map_neg, norm_neg, ← rieszNorm_def]

theorem rieszNorm_smul (r : ℝ) (z : DualNumber ℝ) : rieszNorm (r • z) = |r| * rieszNorm z := by
  rw [rieszNorm_def, map_smul, norm_smul, Real.norm_eq_abs, ← rieszNorm_def]

theorem rieszNorm_add_le (z w : DualNumber ℝ) : rieszNorm (z + w) ≤ rieszNorm z + rieszNorm w := by
  rw [rieszNorm_def, rieszNorm_def, rieszNorm_def, map_add]
  exact norm_add_le (toEuclideanCLM z) (toEuclideanCLM w)

theorem rieszNorm_mul_le (z w : DualNumber ℝ) : rieszNorm (z * w) ≤ rieszNorm z * rieszNorm w := by
  rw [rieszNorm_def, map_mul]
  exact ContinuousLinearMap.opNorm_comp_le (toEuclideanCLM z) (toEuclideanCLM w)

@[simp, grind =] theorem rieszNorm_inl (r : ℝ) : rieszNorm (inl r) = |r| := by
  have h : (inl r : DualNumber ℝ) = r • 1 := by ext <;> simp
  rw [h, rieszNorm_smul, rieszNorm_one, mul_one]

/-- Euclidean norm lower bound `√(z.fst ^ 2 + z.snd ^ 2) ≤ rieszNorm z`. -/
theorem sqrt_fst_sq_add_snd_sq_le_rieszNorm (z : DualNumber ℝ) :
    √(z.fst ^ 2 + z.snd ^ 2) ≤ rieszNorm z := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have he₀ : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by simp [euclidean_norm_sq_fin_two, e₀]
    nlinarith [norm_nonneg e₀]
  have happ : ‖toEuclideanCLM z e₀‖ = √(z.fst ^ 2 + z.snd ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (toEuclideanCLM z e₀)), norm_sq_toEuclideanCLM_apply]
    simp [e₀]
  have hle := (toEuclideanCLM z).le_opNorm e₀
  rwa [he₀, mul_one, happ, ← rieszNorm_def] at hle

@[simp, grind =] theorem rieszNorm_eps : rieszNorm DualNumber.eps = 1 := by
  refine le_antisymm ?_ (by simpa using sqrt_fst_sq_add_snd_sq_le_rieszNorm DualNumber.eps)
  rw [rieszNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_toEuclideanCLM_apply,
    euclidean_norm_sq_fin_two]
  simp only [fst_eps, snd_eps, zero_mul, one_mul]; linarith [sq_nonneg (v 1)]

/-- Norm of an infinitesimal element `inr r` under `rieszNorm`. -/
@[grind =] theorem rieszNorm_inr (r : ℝ) : rieszNorm (inr r) = |r| := by
  rw [DualNumber.inr_eq_smul_eps, rieszNorm_smul, rieszNorm_eps, mul_one]

/-- Coordinate maximum lower bound `max |z.fst| |z.snd| ≤ rieszNorm z`. -/
theorem max_abs_le_rieszNorm (z : DualNumber ℝ) : max |z.fst| |z.snd| ≤ rieszNorm z :=
  max_le
    ((Real.sqrt_sq_eq_abs z.fst).symm.trans_le <|
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg z.snd])).trans
        (sqrt_fst_sq_add_snd_sq_le_rieszNorm z))
    ((Real.sqrt_sq_eq_abs z.snd).symm.trans_le <|
      (Real.sqrt_le_sqrt (by linarith [sq_nonneg z.fst])).trans
        (sqrt_fst_sq_add_snd_sq_le_rieszNorm z))

/-- `ℓ¹` upper bound `rieszNorm z ≤ |z.fst| + |z.snd|`. -/
theorem rieszNorm_le_abs_add_abs (z : DualNumber ℝ) : rieszNorm z ≤ |z.fst| + |z.snd| := by
  conv_lhs => rw [← inl_fst_add_inr_snd_eq z]
  exact (rieszNorm_add_le (inl z.fst) (inr z.snd)).trans_eq (by rw [rieszNorm_inl, rieszNorm_inr])

@[simp, grind =] theorem rieszNorm_eq_zero_iff (z : DualNumber ℝ) : rieszNorm z = 0 ↔ z = 0 := by
  rw [rieszNorm_def, norm_eq_zero, map_eq_zero_iff toEuclideanCLM toEuclideanCLM_injective]

/-- Monotonicity of `rieszNorm` with respect to coordinatewise absolute values:
`|z₁.fst| ≤ |z₂.fst|` and `|z₁.snd| ≤ |z₂.snd|` imply `rieszNorm z₁ ≤ rieszNorm z₂`. -/
theorem rieszNorm_mono_of_abs_le {z₁ z₂ : DualNumber ℝ}
    (hfst : |z₁.fst| ≤ |z₂.fst|) (hsnd : |z₁.snd| ≤ |z₂.snd|) :
    rieszNorm z₁ ≤ rieszNorm z₂ := by
  rw [rieszNorm_def, rieszNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  let s₀ : ℝ := if 0 ≤ z₂.snd then 1 else -1
  let s₁ : ℝ := if 0 ≤ z₂.fst then 1 else -1
  have hs₀_sq : s₀ ^ 2 = 1 := by dsimp [s₀]; split_ifs <;> norm_num
  have hs₁_sq : s₁ ^ 2 = 1 := by dsimp [s₁]; split_ifs <;> norm_num
  have hs₀_mul : z₂.snd * s₀ = |z₂.snd| := by
    dsimp [s₀]; split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (not_le.mp h)]
  have hs₁_mul : z₂.fst * s₁ = |z₂.fst| := by
    dsimp [s₁]; split_ifs with h
    · rw [mul_one, abs_of_nonneg h]
    · rw [mul_neg_one, abs_of_neg (not_le.mp h)]
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![s₀ * |v 0|, s₁ * |v 1|]
  have hu_norm : ‖u‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg u) (norm_nonneg v)).mp <| by
    rw [euclidean_norm_sq_fin_two, euclidean_norm_sq_fin_two, show u 0 = s₀ * |v 0| from rfl,
      show u 1 = s₁ * |v 1| from rfl, mul_pow, mul_pow, hs₀_sq, hs₁_sq, one_mul, one_mul,
      sq_abs, sq_abs]
  have hle_sq : ‖toEuclideanCLM z₁ v‖ ^ 2 ≤ ‖toEuclideanCLM z₂ u‖ ^ 2 := by
    rw [norm_sq_toEuclideanCLM_apply, norm_sq_toEuclideanCLM_apply,
      show u 0 = s₀ * |v 0| from rfl, show u 1 = s₁ * |v 1| from rfl]
    have hfst_term : (z₁.fst * v 0) ^ 2 ≤ (z₂.fst * (s₀ * |v 0|)) ^ 2 := by
      have h1 : (z₁.fst * v 0) ^ 2 = (|z₁.fst| * |v 0|) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, sq_abs]
      have h2 : (z₂.fst * (s₀ * |v 0|)) ^ 2 = (|z₂.fst| * |v 0|) ^ 2 := by
        calc (z₂.fst * (s₀ * |v 0|)) ^ 2 = z₂.fst ^ 2 * s₀ ^ 2 * |v 0| ^ 2 := by ring
          _ = (|z₂.fst| * |v 0|) ^ 2 := by rw [hs₀_sq, mul_one, ← sq_abs z₂.fst, mul_pow]
      rw [h1, h2]
      exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hfst (abs_nonneg _)) 2
    have hsnd_term : (z₁.snd * v 0 + z₁.fst * v 1) ^ 2 ≤
        (z₂.snd * (s₀ * |v 0|) + z₂.fst * (s₁ * |v 1|)) ^ 2 := by
      have hrhs : z₂.snd * (s₀ * |v 0|) + z₂.fst * (s₁ * |v 1|) =
          |z₂.snd| * |v 0| + |z₂.fst| * |v 1| := by
        rw [← mul_assoc, ← mul_assoc, hs₀_mul, hs₁_mul]
      rw [hrhs, ← sq_abs (z₁.snd * v 0 + z₁.fst * v 1)]
      refine pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans ?_) 2
      rw [_root_.abs_mul, _root_.abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hsnd (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hfst (abs_nonneg _))
    exact add_le_add hfst_term hsnd_term
  exact ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle_sq).trans
    (((toEuclideanCLM z₂).le_opNorm u).trans_eq (by rw [hu_norm]))

/-- `rieszNorm` is invariant under dual conjugation. -/
@[simp, grind =] theorem rieszNorm_conj (z : DualNumber ℝ) :
    rieszNorm (DualNumber.conj z) = rieszNorm z :=
  le_antisymm (rieszNorm_mono_of_abs_le (by simp) (by simp))
    (rieszNorm_mono_of_abs_le (by simp) (by simp))

/-- Unit-sphere supremum representation of `rieszNorm`. -/
theorem rieszNorm_eq_sSup_sphere (z : DualNumber ℝ) :
    rieszNorm z =
      sSup ((fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖toEuclideanCLM z v‖) '' Metric.sphere 0 1) :=
  (toEuclideanCLM z).sSup_sphere_eq_norm.symm

private noncomputable def trigUnitVec (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sin θ, Real.cos θ]

private lemma trigUnitVec_mem_sphere (θ : ℝ) :
    trigUnitVec θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [euclidean_norm_sq_fin_two, one_pow]; simp [trigUnitVec, Real.sin_sq_add_cos_sq]

private lemma norm_toEuclideanCLM_trigUnitVec (z : DualNumber ℝ) (θ : ℝ) :
    ‖toEuclideanCLM z (trigUnitVec θ)‖ =
      √(z.fst ^ 2 + z.snd ^ 2 * Real.sin θ ^ 2 + z.fst * z.snd * Real.sin (2 * θ)) := by
  rw [← Real.sqrt_sq (norm_nonneg (toEuclideanCLM z (trigUnitVec θ))), norm_sq_toEuclideanCLM_apply]
  congr 1
  rw [show trigUnitVec θ 0 = Real.sin θ from rfl, show trigUnitVec θ 1 = Real.cos θ from rfl,
    Real.sin_two_mul]
  linear_combination z.fst ^ 2 * Real.sin_sq_add_cos_sq θ

/-- Nonnegativity of the `[0, 2π]` trigonometric radicand for `rieszNorm`. -/
theorem trigRadicand_nonneg (z : DualNumber ℝ) (θ : ℝ) :
    0 ≤ z.fst ^ 2 + z.snd ^ 2 * Real.sin θ ^ 2 + z.fst * z.snd * Real.sin (2 * θ) := by
  have h : z.fst ^ 2 + z.snd ^ 2 * Real.sin θ ^ 2 + z.fst * z.snd * Real.sin (2 * θ) =
      ‖toEuclideanCLM z (trigUnitVec θ)‖ ^ 2 := by
    rw [norm_sq_toEuclideanCLM_apply, show trigUnitVec θ 0 = Real.sin θ from rfl,
      show trigUnitVec θ 1 = Real.cos θ from rfl, Real.sin_two_mul]
    linear_combination -z.fst ^ 2 * Real.sin_sq_add_cos_sq θ
  rw [h]; exact sq_nonneg _

private lemma sphereImage_eq_trigImage (z : DualNumber ℝ) :
    ((fun v : EuclideanSpace ℝ (Fin 2) ↦ ‖toEuclideanCLM z v‖) '' Metric.sphere 0 1) =
      ((fun θ : ℝ ↦
        √(z.fst ^ 2 + z.snd ^ 2 * Real.sin θ ^ 2 + z.fst * z.snd * Real.sin (2 * θ))) ''
          Set.Icc 0 (2 * Real.pi)) := by
  ext r; constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hv
    have hv_sq : v 0 ^ 2 + v 1 ^ 2 = 1 := by
      have h := euclidean_norm_sq_fin_two v; rwa [hv, one_pow, eq_comm] at h
    let w : ℂ := ⟨v 1, v 0⟩
    have hw_norm : ‖w‖ = 1 := by
      rw [Complex.norm_def, show Complex.normSq w = 1 by simp only [Complex.normSq_mk, w]; linarith,
        Real.sqrt_one]
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
    have hcos : Real.cos w.arg = v 1 := by rw [Complex.cos_arg hw_ne, hw_norm, div_one]
    have hsin : Real.sin w.arg = v 0 := by rw [Complex.sin_arg, hw_norm, div_one]
    have harg := Complex.arg_mem_Ioc w
    by_cases h0 : 0 ≤ w.arg
    · refine ⟨w.arg, ⟨h0, harg.2.trans (by linarith [Real.pi_pos])⟩, ?_⟩
      have hv_eq : trigUnitVec w.arg = v := by ext i; fin_cases i <;> simp [trigUnitVec, hsin, hcos]
      dsimp only; rw [← norm_toEuclideanCLM_trigUnitVec, hv_eq]
    · refine ⟨w.arg + 2 * Real.pi,
        ⟨by linarith [harg.1, Real.pi_pos], by linarith [not_le.mp h0]⟩, ?_⟩
      have hv_eq : trigUnitVec (w.arg + 2 * Real.pi) = v := by
        ext i; fin_cases i <;>
          simp [trigUnitVec, Real.sin_add_two_pi, Real.cos_add_two_pi, hsin, hcos]
      dsimp only; rw [← norm_toEuclideanCLM_trigUnitVec, hv_eq]
  · rintro ⟨θ, _, rfl⟩
    exact ⟨trigUnitVec θ, trigUnitVec_mem_sphere θ, norm_toEuclideanCLM_trigUnitVec z θ⟩

/-- Nonemptiness of the `[0, 2π]` trigonometric image defining `rieszNorm`. -/
theorem nonempty_trigImage (z : DualNumber ℝ) :
    ((fun θ : ℝ ↦
      √(z.fst ^ 2 + z.snd ^ 2 * Real.sin θ ^ 2 + z.fst * z.snd * Real.sin (2 * θ))) ''
        Set.Icc 0 (2 * Real.pi)).Nonempty :=
  (Set.nonempty_Icc.mpr Real.two_pi_pos.le).image _

/-- Boundedness above of the `[0, 2π]` trigonometric image defining `rieszNorm`. -/
theorem bddAbove_trigImage (z : DualNumber ℝ) :
    BddAbove ((fun θ : ℝ ↦
      √(z.fst ^ 2 + z.snd ^ 2 * Real.sin θ ^ 2 + z.fst * z.snd * Real.sin (2 * θ))) ''
        Set.Icc 0 (2 * Real.pi)) := by
  rw [← sphereImage_eq_trigImage]
  refine ⟨rieszNorm z, fun _ ⟨v, hv, h⟩ ↦ h ▸ ?_⟩
  rw [Metric.mem_sphere, dist_zero_right] at hv
  simpa only [rieszNorm_def, hv, mul_one] using (toEuclideanCLM z).le_opNorm v

/-- Trigonometric supremum formula for the Euclidean operator norm on `DualNumber ℝ`:
`rieszNorm z = sup_{θ ∈ [0, 2π]} √(z.fst ^ 2 + z.snd ^ 2 * sin² θ + z.fst * z.snd * sin(2θ))`. -/
theorem rieszNorm_eq_sSup_trig (z : DualNumber ℝ) :
    rieszNorm z =
      sSup ((fun θ : ℝ ↦
        √(z.fst ^ 2 + z.snd ^ 2 * Real.sin θ ^ 2 + z.fst * z.snd * Real.sin (2 * θ))) ''
          Set.Icc 0 (2 * Real.pi)) := by
  rw [rieszNorm_eq_sSup_sphere, sphereImage_eq_trigImage]

/-- Type synonym for `DualNumber ℝ` carrying the Banach lattice algebra structure
`(𝔸, P_0^∞, ‖·‖_𝔸)` with coordinatewise Riesz-space ordering and Euclidean operator norm
`rieszNorm` (separate from Mathlib's `ℓ¹` norm on `TrivSqZeroExt ℝ ℝ`). -/
def RieszDualNumber : Type := DualNumber ℝ

namespace RieszDualNumber

/-- Normed commutative ring structure on `RieszDualNumber` with norm `rieszNorm`. -/
noncomputable instance instNormedCommRing : NormedCommRing RieszDualNumber where
  norm := rieszNorm
  __ : CommRing (DualNumber ℝ) := inferInstance
  __ : MetricSpace RieszDualNumber :=
    MetricSpace.induced (toEuclideanCLM : DualNumber ℝ → _) toEuclideanCLM_injective inferInstance
  dist_eq x y := by
    let z₁ : DualNumber ℝ := x; let z₂ : DualNumber ℝ := y
    change dist (toEuclideanCLM z₁) (toEuclideanCLM z₂) = rieszNorm (-z₁ + z₂)
    rw [dist_eq_norm_neg_add, ← map_neg, ← map_add, ← rieszNorm_def]
  norm_mul_le := rieszNorm_mul_le

/-- `ℝ`-Banach-algebra compatibility (`NormedAlgebra ℝ RieszDualNumber`). -/
noncomputable instance instNormedAlgebra : NormedAlgebra ℝ RieszDualNumber where
  __ : Algebra ℝ (DualNumber ℝ) := inferInstance
  norm_smul_le r z := (rieszNorm_smul r z).le

/-- Canonical `ℝ`-algebra identification `DualNumber ℝ ≃ₐ[ℝ] RieszDualNumber`. -/
noncomputable def ofDualNumber : DualNumber ℝ ≃ₐ[ℝ] RieszDualNumber :=
  { toFun := fun z ↦ z, invFun := fun u ↦ u, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl }

/-- Infinitesimal square-zero generator `ε` in `RieszDualNumber`. -/
noncomputable def eps : RieszDualNumber := ofDualNumber DualNumber.eps

/-- Definitional unfolding of `RieszDualNumber.eps`. -/
theorem eps_def : eps = ofDualNumber DualNumber.eps := rfl

@[simp, grind =] theorem eps_mul_eps : (eps * eps : RieszDualNumber) = 0 := by
  rw [eps_def, ← map_mul, DualNumber.eps_mul_eps, map_zero]

@[simp, grind =] theorem norm_ofDualNumber (z : DualNumber ℝ) :
    ‖ofDualNumber z‖ = rieszNorm z := rfl

/-- Unital norm normalization `‖(1 : RieszDualNumber)‖ = 1`. -/
instance instNormOneClass : NormOneClass RieszDualNumber where
  norm_one := by rw [← map_one ofDualNumber, norm_ofDualNumber, rieszNorm_one]

@[simp, grind =] theorem norm_eps : ‖(eps : RieszDualNumber)‖ = 1 := by
  rw [eps_def, norm_ofDualNumber, rieszNorm_eps]

/-- Coordinatewise `ℝ`-linear equivalence `RieszDualNumber ≃ₗ[ℝ] ℝ × ℝ`. -/
noncomputable def coordLinearEquiv : RieszDualNumber ≃ₗ[ℝ] ℝ × ℝ where
  toFun u := ((ofDualNumber.symm u).fst, (ofDualNumber.symm u).snd)
  invFun p := ofDualNumber (inl p.1 + inr p.2)
  left_inv u := ofDualNumber.symm.injective (by ext <;> simp)
  right_inv p := by ext <;> simp
  map_add' _ _ := by ext <;> simp [map_add]
  map_smul' _ _ := by ext <;> simp [map_smul]

/-- Coordinatewise `Lattice` structure on `RieszDualNumber` corresponding to `P_0^∞`. -/
noncomputable instance instLattice : Lattice RieszDualNumber :=
  { PartialOrder.lift coordLinearEquiv coordLinearEquiv.injective with
    sup := fun x y ↦ coordLinearEquiv.symm (coordLinearEquiv x ⊔ coordLinearEquiv y)
    inf := fun x y ↦ coordLinearEquiv.symm (coordLinearEquiv x ⊓ coordLinearEquiv y)
    le_sup_left := fun x y ↦ by
      change coordLinearEquiv x ≤ coordLinearEquiv (coordLinearEquiv.symm _)
      rw [LinearEquiv.apply_symm_apply]; exact le_sup_left
    le_sup_right := fun x y ↦ by
      change coordLinearEquiv y ≤ coordLinearEquiv (coordLinearEquiv.symm _)
      rw [LinearEquiv.apply_symm_apply]; exact le_sup_right
    sup_le := fun x y z h1 h2 ↦ by
      change coordLinearEquiv (coordLinearEquiv.symm _) ≤ coordLinearEquiv z
      rw [LinearEquiv.apply_symm_apply]; exact sup_le h1 h2
    inf_le_left := fun x y ↦ by
      change coordLinearEquiv (coordLinearEquiv.symm _) ≤ coordLinearEquiv x
      rw [LinearEquiv.apply_symm_apply]; exact inf_le_left
    inf_le_right := fun x y ↦ by
      change coordLinearEquiv (coordLinearEquiv.symm _) ≤ coordLinearEquiv y
      rw [LinearEquiv.apply_symm_apply]; exact inf_le_right
    le_inf := fun x y z h1 h2 ↦ by
      change coordLinearEquiv x ≤ coordLinearEquiv (coordLinearEquiv.symm _)
      rw [LinearEquiv.apply_symm_apply]; exact le_inf h1 h2 }

@[simp, grind =] theorem ofDualNumber_le_iff (z w : DualNumber ℝ) :
    ofDualNumber z ≤ ofDualNumber w ↔ z.fst ≤ w.fst ∧ z.snd ≤ w.snd := Iff.rfl

@[simp, grind =] theorem nonneg_ofDualNumber_iff (z : DualNumber ℝ) :
    0 ≤ ofDualNumber z ↔ 0 ≤ z.fst ∧ 0 ≤ z.snd := Iff.rfl

@[simp, grind =] theorem sup_ofDualNumber (z w : DualNumber ℝ) :
    ofDualNumber z ⊔ ofDualNumber w =
      ofDualNumber (inl (z.fst ⊔ w.fst) + inr (z.snd ⊔ w.snd)) := rfl

@[simp, grind =] theorem inf_ofDualNumber (z w : DualNumber ℝ) :
    ofDualNumber z ⊓ ofDualNumber w =
      ofDualNumber (inl (z.fst ⊓ w.fst) + inr (z.snd ⊓ w.snd)) := rfl

/-- Translation monotonicity on `RieszDualNumber`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid RieszDualNumber where
  add_le_add_left u v huv w := by
    change coordLinearEquiv u ≤ coordLinearEquiv v at huv
    change coordLinearEquiv (u + w) ≤ coordLinearEquiv (v + w)
    rw [map_add, map_add]; exact add_le_add_left huv (coordLinearEquiv w)

/-- Nonnegative real scalar multiplication is monotone on `RieszDualNumber`. -/
instance instPosSMulMono : PosSMulMono ℝ RieszDualNumber where
  smul_le_smul_of_nonneg_left r hr u v huv := by
    change coordLinearEquiv u ≤ coordLinearEquiv v at huv
    change coordLinearEquiv (r • u) ≤ coordLinearEquiv (r • v)
    rw [map_smul, map_smul]; exact smul_le_smul_of_nonneg_left huv hr

/-- `0 ≤ (1 : RieszDualNumber)`. -/
instance instZeroLEOneClass : ZeroLEOneClass RieszDualNumber where
  zero_le_one := by rw [← map_one ofDualNumber, nonneg_ofDualNumber_iff]; simp

/-- `RieszDualNumber` is an Archimedean lattice-ordered abelian group. -/
instance instIsArchimedeanLatticeGroup : IsArchimedeanLatticeGroup RieszDualNumber where
  eq_zero_of_forall_nsmul_le u v hu hv hb := coordLinearEquiv.injective <| by
    rw [map_zero]
    exact IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le
      (by simpa [map_zero] using (show coordLinearEquiv 0 ≤ coordLinearEquiv u from hu))
      (by simpa [map_zero] using (show coordLinearEquiv 0 ≤ coordLinearEquiv v from hv))
      fun n ↦ by
        simpa only [map_nsmul] using (show coordLinearEquiv (n • u) ≤ coordLinearEquiv v from hb n)

/-- Coordinatewise formula `|x + ε y| = |x| + ε |y|` for the Riesz-space modulus on
`RieszDualNumber`. -/
@[simp, grind =] theorem abs_ofDualNumber (z : DualNumber ℝ) :
    |ofDualNumber z| = ofDualNumber (inl |z.fst| + inr |z.snd|) := by
  change ofDualNumber z ⊔ -ofDualNumber z = ofDualNumber (inl |z.fst| + inr |z.snd|)
  rw [← map_neg ofDualNumber, sup_ofDualNumber]; rfl

/-- Explicit modulus formula `|x • 1 + y • eps| = |x| • 1 + |y| • eps` in `RieszDualNumber`. -/
theorem abs_smul_one_add_smul_eps (x y : ℝ) :
    |x • (1 : RieszDualNumber) + y • eps| = |x| • (1 : RieszDualNumber) + |y| • eps := by
  have h (a b : ℝ) : a • (1 : RieszDualNumber) + b • eps = ofDualNumber (inl a + inr b) := by
    rw [eps_def, ← map_one ofDualNumber, ← map_smul, ← map_smul, ← map_add]
    congr 1; ext <;> simp
  rw [h x y, abs_ofDualNumber, h |x| |y|]; simp

/-- Positive-cone multiplication closure on `RieszDualNumber`. -/
theorem mul_nonneg {u v : RieszDualNumber} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ u * v := by
  set z₁ := ofDualNumber.symm u; set z₂ := ofDualNumber.symm v
  have hu' : 0 ≤ z₁.fst ∧ 0 ≤ z₁.snd := (nonneg_ofDualNumber_iff z₁).mp (by simpa [z₁] using hu)
  have hv' : 0 ≤ z₂.fst ∧ 0 ≤ z₂.snd := (nonneg_ofDualNumber_iff z₂).mp (by simpa [z₂] using hv)
  have huv : u * v = ofDualNumber (z₁ * z₂) := by simp [z₁, z₂, map_mul]
  rw [huv, nonneg_ofDualNumber_iff]
  exact ⟨_root_.mul_nonneg hu'.1 hv'.1,
    add_nonneg (_root_.mul_nonneg hu'.1 hv'.2) (_root_.mul_nonneg hu'.2 hv'.1)⟩

/-- `RieszDualNumber` is a vector lattice algebra (Riesz algebra). -/
instance instIsVectorLatticeAlgebra : BanachLattice.IsVectorLatticeAlgebra RieszDualNumber where
  mul_nonneg _ _ hu hv := mul_nonneg hu hv

/-- `RieszDualNumber` has a solid Banach-lattice norm (`|u| ≤ |v| → ‖u‖ ≤ ‖v‖`). -/
instance instHasSolidNorm : HasSolidNorm RieszDualNumber where
  solid u v huv := by
    set z₁ := ofDualNumber.symm u; set z₂ := ofDualNumber.symm v
    have hu : u = ofDualNumber z₁ := by simp [z₁]
    have hv : v = ofDualNumber z₂ := by simp [z₂]
    rw [hu, hv, abs_ofDualNumber, abs_ofDualNumber, ofDualNumber_le_iff] at huv
    rw [hu, hv, norm_ofDualNumber, norm_ofDualNumber]
    exact rieszNorm_mono_of_abs_le (by simpa using huv.1) (by simpa using huv.2)

/-- Canonical `ℝ`-algebra isomorphism identifying `RieszDualNumber` with `ConePosDual 0`. -/
noncomputable def toConePosZeroAlgEquiv : RieszDualNumber ≃ₐ[ℝ] ConePosDual 0 :=
  ofDualNumber.symm.trans (ConePosDual.ofDualNumber 0)

/-- Canonical order isomorphism identifying `RieszDualNumber` with `ConePosDual 0`. -/
noncomputable def toConePosZeroOrderIso : RieszDualNumber ≃o ConePosDual 0 where
  toEquiv := toConePosZeroAlgEquiv.toEquiv
  map_rel_iff' {u v} := by
    set z₁ := ofDualNumber.symm u; set z₂ := ofDualNumber.symm v
    have hu : u = ofDualNumber z₁ := by simp [z₁]
    have hv : v = ofDualNumber z₂ := by simp [z₂]
    rw [hu, hv]; simp [toConePosZeroAlgEquiv, ConePosDual.le_iff, Prod.le_def]

/-- Uniform equivalence `DualNumber ℝ ≃ᵤ RieszDualNumber` witnessing that `rieszNorm` induces the
product uniform structure `TrivSqZeroExt.instUniformSpace` on `DualNumber ℝ`. -/
noncomputable def ofDualNumberUniformEquiv : DualNumber ℝ ≃ᵤ RieszDualNumber where
  toEquiv := ofDualNumber.toEquiv
  uniformContinuous_toFun := by
    have heq : (ofDualNumber : DualNumber ℝ → RieszDualNumber) =
        fun z ↦ z.fst • (1 : RieszDualNumber) + z.snd • eps := by
      ext z
      rw [eps_def, ← map_one ofDualNumber, ← map_smul, ← map_smul, ← map_add]
      congr 1; ext <;> simp
    have hcont : Continuous (ofDualNumber : DualNumber ℝ → RieszDualNumber) := by
      rw [heq]
      exact ((TrivSqZeroExt.continuous_fst (R := ℝ) (M := ℝ)).smul continuous_const).add
        ((TrivSqZeroExt.continuous_snd (R := ℝ) (M := ℝ)).smul continuous_const)
    exact uniformContinuous_addMonoidHom_of_continuous hcont
  uniformContinuous_invFun := by
    have hfst : LipschitzWith 1 (fun u : RieszDualNumber ↦ (ofDualNumber.symm u).fst) :=
      LipschitzWith.mk_one fun u v ↦ by
        rw [Real.dist_eq, dist_eq_norm, ← fst_sub, ← map_sub]
        have hn : rieszNorm (ofDualNumber.symm (u - v)) = ‖u - v‖ := by
          rw [← norm_ofDualNumber, AlgEquiv.apply_symm_apply]
        exact (le_max_left _ _).trans ((max_abs_le_rieszNorm _).trans_eq hn)
    have hsnd : LipschitzWith 1 (fun u : RieszDualNumber ↦ (ofDualNumber.symm u).snd) :=
      LipschitzWith.mk_one fun u v ↦ by
        rw [Real.dist_eq, dist_eq_norm, ← snd_sub, ← map_sub]
        have hn : rieszNorm (ofDualNumber.symm (u - v)) = ‖u - v‖ := by
          rw [← norm_ofDualNumber, AlgEquiv.apply_symm_apply]
        exact (le_max_right _ _).trans ((max_abs_le_rieszNorm _).trans_eq hn)
    change UniformContinuous ⇑ofDualNumber.symm
    have heq : (⇑ofDualNumber.symm : RieszDualNumber → DualNumber ℝ) =
        fun u ↦ inl (ofDualNumber.symm u).fst + inr (ofDualNumber.symm u).snd := by ext u <;> simp
    rw [heq]
    exact ((TrivSqZeroExt.uniformContinuous_inl (R := ℝ) (M := ℝ)).comp hfst.uniformContinuous).add
      ((TrivSqZeroExt.uniformContinuous_inr (R := ℝ) (M := ℝ)).comp hsnd.uniformContinuous)

/-- Homeomorphism `DualNumber ℝ ≃ₜ RieszDualNumber` showing that `rieszNorm` induces the standard
product topology `TrivSqZeroExt.instTopologicalSpace` of `DualNumber ℝ`. -/
noncomputable def ofDualNumberHomeomorph : DualNumber ℝ ≃ₜ RieszDualNumber :=
  ofDualNumberUniformEquiv.toHomeomorph

@[simp, grind =] theorem ofDualNumberHomeomorph_apply (z : DualNumber ℝ) :
    ofDualNumberHomeomorph z = ofDualNumber z := rfl

@[simp, grind =] theorem ofDualNumberHomeomorph_symm_apply (u : RieszDualNumber) :
    ofDualNumberHomeomorph.symm u = ofDualNumber.symm u := rfl

/-- Completeness of `RieszDualNumber`, making `(𝔸, P_0^∞, ‖·‖_𝔸)` a Banach lattice algebra. -/
instance instCompleteSpace : CompleteSpace RieszDualNumber :=
  (UniformEquiv.completeSpace_iff ofDualNumberUniformEquiv).mp inferInstance

end RieszDualNumber

/-- Although `RieszDualNumber` is an Archimedean Riesz algebra (`RieszDualNumber.mul_nonneg`), it
is NOT an `f`-algebra: `1 ⊓ ε = 0`, whereas `(ε * 1) ⊓ ε = ε ≠ 0`. -/
theorem not_isFAlgebra_rieszDualNumber : ¬ VectorLattice.IsFAlgebra RieszDualNumber := by
  rw [VectorLattice.isFAlgebra_iff]
  rintro ⟨_, hleft, _⟩
  have hdisj : (1 : RieszDualNumber) ⊓ RieszDualNumber.eps = 0 := by
    rw [RieszDualNumber.eps_def, ← map_one RieszDualNumber.ofDualNumber,
      RieszDualNumber.inf_ofDualNumber]
    have h0 : inl ((1 : DualNumber ℝ).fst ⊓ (DualNumber.eps : DualNumber ℝ).fst) +
        inr ((1 : DualNumber ℝ).snd ⊓ (DualNumber.eps : DualNumber ℝ).snd) = 0 := by ext <;> simp
    rw [h0, map_zero]
  have heps_nonneg : (0 : RieszDualNumber) ≤ RieszDualNumber.eps := by
    rw [RieszDualNumber.eps_def, RieszDualNumber.nonneg_ofDualNumber_iff]; simp
  have hzero := hleft hdisj heps_nonneg
  rw [mul_one, inf_idem] at hzero
  have hn := congrArg (norm (E := RieszDualNumber)) hzero
  rw [RieszDualNumber.norm_eps, norm_zero] at hn; norm_num at hn

/-! ### 2. Norm bounds for `1 ± ε` and `(a ± ε)⁻¹` (`a ≤ -2`) -/

/-- Upper bound `rieszNorm (1 + ε) ≤ √3` used to prove contractivity of `(a ± ε)⁻¹` for `a ≤ -2`. -/
theorem rieszNorm_one_add_eps_le : rieszNorm (1 + DualNumber.eps) ≤ √3 := by
  rw [rieszNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 3) fun v ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg 3) (norm_nonneg v))).mp ?_
  rw [norm_sq_toEuclideanCLM_apply, mul_pow √3 ‖v‖ 2, Real.sq_sqrt (by norm_num),
    euclidean_norm_sq_fin_two]
  simp only [fst_add, fst_one, fst_eps, add_zero, one_mul, snd_add, snd_one, snd_eps, zero_add]
  nlinarith [sq_nonneg (v 0 - v 1), sq_nonneg (v 1)]

/-- Conjugate bound `rieszNorm (1 - ε) ≤ √3`. -/
theorem rieszNorm_one_sub_eps_le : rieszNorm (1 - DualNumber.eps) ≤ √3 := by
  have h : (1 - DualNumber.eps : DualNumber ℝ) = DualNumber.conj (1 + DualNumber.eps) := by
    ext <;> simp [sub_eq_add_neg]
  rw [h, rieszNorm_conj]; exact rieszNorm_one_add_eps_le

/-- For an integer `a ≤ -2`, the dual-integer base `a + ε` satisfies
`rieszNorm ((a + ε)⁻¹) ≤ √3 / |a|`. -/
theorem rieszNorm_inv_add_eps_le {a : ℤ} (ha : a ≤ -2) :
    rieszNorm (((a : DualNumber ℝ) + DualNumber.eps)⁻¹) ≤ √3 / |(a : ℝ)| := by
  have ha_real : (a : ℝ) ≤ -2 := by exact_mod_cast ha
  have habs_ge : (2 : ℝ) ≤ |(a : ℝ)| := by rw [abs_of_neg (by linarith)]; linarith
  have habs_pos : 0 < |(a : ℝ)| := by linarith
  set q : DualNumber ℝ := (a : DualNumber ℝ) + DualNumber.eps
  have hinv_fst : |(q⁻¹).fst| ≤ (|(a : ℝ)|⁻¹ • (1 + DualNumber.eps : DualNumber ℝ)).fst := by
    simp [q, abs_inv]
  have hinv_snd : |(q⁻¹).snd| ≤ |(a : ℝ)|⁻¹ := by
    have hs : (q⁻¹).snd = -((a : ℝ) ^ 2)⁻¹ := by
      simp only [q, snd_inv, fst_add, fst_intCast, fst_eps, add_zero, snd_add, snd_intCast,
        snd_eps, zero_add, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]; ring
    rw [hs, abs_neg, abs_inv, abs_pow, inv_le_inv₀ (sq_pos_of_pos habs_pos) habs_pos]; nlinarith
  calc
    rieszNorm (q⁻¹) ≤ rieszNorm (|(a : ℝ)|⁻¹ • (1 + DualNumber.eps)) :=
      rieszNorm_mono_of_abs_le (by simpa [abs_of_pos habs_pos] using hinv_fst)
        (by simpa [abs_of_pos habs_pos] using hinv_snd)
    _ = |(a : ℝ)|⁻¹ * rieszNorm (1 + DualNumber.eps) := by
      rw [rieszNorm_smul, abs_of_pos (inv_pos.mpr habs_pos)]
    _ ≤ |(a : ℝ)|⁻¹ * √3 :=
      mul_le_mul_of_nonneg_left rieszNorm_one_add_eps_le (inv_nonneg.mpr habs_pos.le)
    _ = √3 / |(a : ℝ)| := by rw [div_eq_inv_mul]

/-- For an integer `a ≤ -2`, `rieszNorm ((a + ε)⁻¹) < 1`. -/
theorem rieszNorm_inv_add_eps_lt_one {a : ℤ} (ha : a ≤ -2) :
    rieszNorm (((a : DualNumber ℝ) + DualNumber.eps)⁻¹) < 1 := by
  have ha_real : (a : ℝ) ≤ -2 := by exact_mod_cast ha
  have habs_ge : (2 : ℝ) ≤ |(a : ℝ)| := by rw [abs_of_neg (by linarith)]; linarith
  have hsqrt3_lt_two : √3 < (2 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  calc
    rieszNorm (((a : DualNumber ℝ) + DualNumber.eps)⁻¹) ≤ √3 / |(a : ℝ)| :=
      rieszNorm_inv_add_eps_le ha
    _ ≤ √3 / 2 := div_le_div_of_nonneg_left (Real.sqrt_nonneg 3) (by norm_num) habs_ge
    _ < 2 / 2 := div_lt_div_of_pos_right hsqrt3_lt_two (by norm_num)
    _ = 1 := by norm_num

/-- For an integer `a ≤ -2`, the conjugate dual-integer base `a - ε` satisfies
`rieszNorm ((a - ε)⁻¹) ≤ √3 / |a|`. -/
theorem rieszNorm_inv_sub_eps_le {a : ℤ} (ha : a ≤ -2) :
    rieszNorm (((a : DualNumber ℝ) - DualNumber.eps)⁻¹) ≤ √3 / |(a : ℝ)| := by
  have h : ((a : DualNumber ℝ) - DualNumber.eps)⁻¹ =
      DualNumber.conj (((a : DualNumber ℝ) + DualNumber.eps)⁻¹) := by
    rw [conj_inv_real]; congr 1; ext <;> simp [sub_eq_add_neg]
  rw [h, rieszNorm_conj]; exact rieszNorm_inv_add_eps_le ha

/-- For an integer `a ≤ -2`, `rieszNorm ((a - ε)⁻¹) < 1`. -/
theorem rieszNorm_inv_sub_eps_lt_one {a : ℤ} (ha : a ≤ -2) :
    rieszNorm (((a : DualNumber ℝ) - DualNumber.eps)⁻¹) < 1 := by
  have h : ((a : DualNumber ℝ) - DualNumber.eps)⁻¹ =
      DualNumber.conj (((a : DualNumber ℝ) + DualNumber.eps)⁻¹) := by
    rw [conj_inv_real]; congr 1; ext <;> simp [sub_eq_add_neg]
  rw [h, rieszNorm_conj]; exact rieszNorm_inv_add_eps_lt_one ha

/-! ### 3. Dual Gaussian integers `𝓖_𝔸 = ℤ[ε]` -/

/-- Quadratic Cayley–Hamilton identity on `DualNumber ℤ`: every dual Gaussian integer `υ : ℤ[ε]`
satisfies `υ ^ 2 - (2 * υ.fst) * υ + normMonoidHom ℤ υ = 0`. -/
theorem sq_sub_two_fst_mul_add_norm_int (υ : DualNumber ℤ) :
    υ ^ 2 - (2 * υ.fst : DualNumber ℤ) * υ + (DualNumber.normMonoidHom ℤ υ : DualNumber ℤ) = 0 := by
  rw [two_mul]
  ext
  · simp only [fst_add, fst_sub, fst_pow, fst_mul, fst_intCast, normMonoidHom_apply,
      Int.cast_id, fst_zero]; ring
  · simp only [snd_add, snd_sub, sq, DualNumber.snd_mul, fst_add, fst_intCast, snd_intCast,
      Int.cast_id, snd_zero]; ring

/-- Canonical injective ring homomorphism `DualNumber ℤ →+* DualNumber ℝ` casting both integer
coordinates into `ℝ` and preserving `ε`. -/
def castDualNumberIntRingHom : DualNumber ℤ →+* DualNumber ℝ :=
  (Algebra.ofId ℤ ℝ).dualNumberMap.toRingHom

/-- Definitional unfolding of `castDualNumberIntRingHom`. -/
theorem castDualNumberIntRingHom_def :
    castDualNumberIntRingHom = (Algebra.ofId ℤ ℝ).dualNumberMap.toRingHom := rfl

@[simp, grind =] theorem fst_castDualNumberIntRingHom (υ : DualNumber ℤ) :
    (castDualNumberIntRingHom υ).fst = (υ.fst : ℝ) := by simp [castDualNumberIntRingHom_def]

@[simp, grind =] theorem snd_castDualNumberIntRingHom (υ : DualNumber ℤ) :
    (castDualNumberIntRingHom υ).snd = (υ.snd : ℝ) := by simp [castDualNumberIntRingHom_def]

@[simp, grind =] theorem castDualNumberIntRingHom_eps :
    castDualNumberIntRingHom DualNumber.eps = DualNumber.eps := by ext <;> simp

/-- `castDualNumberIntRingHom` preserves integer casts. -/
@[grind =] theorem castDualNumberIntRingHom_intCast (m : ℤ) :
    castDualNumberIntRingHom (m : DualNumber ℤ) = (m : DualNumber ℝ) :=
  map_intCast castDualNumberIntRingHom m

/-- `castDualNumberIntRingHom` commutes with `DualNumber.conj`. -/
@[simp, grind =] theorem castDualNumberIntRingHom_conj (υ : DualNumber ℤ) :
    castDualNumberIntRingHom (DualNumber.conj υ) =
      DualNumber.conj (castDualNumberIntRingHom υ) := by ext <;> simp

/-- `castDualNumberIntRingHom` is injective. -/
theorem castDualNumberIntRingHom_injective : Function.Injective castDualNumberIntRingHom := by
  intro υ₁ υ₂ h
  have h1 := congrArg fst h; simp only [fst_castDualNumberIntRingHom] at h1
  have h2 := congrArg snd h; simp only [snd_castDualNumberIntRingHom] at h2
  exact TrivSqZeroExt.ext (Int.cast_injective h1) (Int.cast_injective h2)

/-- Subring `𝓖_𝔸 = ℤ[ε]` of dual Gaussian integers inside `DualNumber ℝ`, defined as the range of
`castDualNumberIntRingHom`. -/
def dualGaussianSubring : Subring (DualNumber ℝ) := castDualNumberIntRingHom.range

/-- Definitional unfolding of `dualGaussianSubring`. -/
theorem dualGaussianSubring_def : dualGaussianSubring = castDualNumberIntRingHom.range := rfl

/-- Membership in `dualGaussianSubring` via an integer preimage in `DualNumber ℤ`. -/
theorem mem_dualGaussianSubring_iff (z : DualNumber ℝ) :
    z ∈ dualGaussianSubring ↔ ∃ υ : DualNumber ℤ, castDualNumberIntRingHom υ = z := Iff.rfl

/-- Coordinatewise characterization of `dualGaussianSubring`: `z ∈ 𝓖_𝔸` if and only if
both `z.fst` and `z.snd` are integers in `ℝ`. -/
@[simp, grind =] theorem mem_dualGaussianSubring_iff_exists_int (z : DualNumber ℝ) :
    z ∈ dualGaussianSubring ↔ (∃ m : ℤ, (m : ℝ) = z.fst) ∧ (∃ n : ℤ, (n : ℝ) = z.snd) := by
  rw [mem_dualGaussianSubring_iff]
  refine ⟨?_, fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ ↦ ⟨inl m + inr n, by ext <;> simp [hm, hn]⟩⟩
  rintro ⟨υ, rfl⟩
  exact ⟨⟨υ.fst, (fst_castDualNumberIntRingHom υ).symm⟩,
    ⟨υ.snd, (snd_castDualNumberIntRingHom υ).symm⟩⟩

/-- Every image of `castDualNumberIntRingHom` lies in `dualGaussianSubring`. -/
theorem castDualNumberIntRingHom_mem_dualGaussianSubring (υ : DualNumber ℤ) :
    castDualNumberIntRingHom υ ∈ dualGaussianSubring := ⟨υ, rfl⟩

/-- The infinitesimal generator `ε` lies in `dualGaussianSubring`. -/
theorem eps_mem_dualGaussianSubring :
    (DualNumber.eps : DualNumber ℝ) ∈ dualGaussianSubring :=
  ⟨DualNumber.eps, castDualNumberIntRingHom_eps⟩

/-- Ring isomorphism `DualNumber ℤ ≃+* dualGaussianSubring` induced by
`castDualNumberIntRingHom`. -/
noncomputable def dualNumberIntEquivGaussian : DualNumber ℤ ≃+* dualGaussianSubring :=
  RingEquiv.ofBijective castDualNumberIntRingHom.rangeRestrict
    ⟨fun _ _ h ↦ castDualNumberIntRingHom_injective (Subtype.ext_iff.mp h),
      castDualNumberIntRingHom.rangeRestrict_surjective⟩

@[simp, grind =] theorem coe_dualNumberIntEquivGaussian_apply (υ : DualNumber ℤ) :
    (dualNumberIntEquivGaussian υ : DualNumber ℝ) = castDualNumberIntRingHom υ := rfl

@[simp, grind =] theorem dualNumberIntEquivGaussian_symm_castDualNumberIntRingHom
    (υ : DualNumber ℤ) :
    dualNumberIntEquivGaussian.symm
        ⟨castDualNumberIntRingHom υ, castDualNumberIntRingHom_mem_dualGaussianSubring υ⟩ = υ :=
  dualNumberIntEquivGaussian.symm_apply_apply υ

/-- The dual Gaussian integers `dualGaussianSubring` form a closed subset of `DualNumber ℝ` in its
usual product topology `TrivSqZeroExt.instTopologicalSpace`. -/
theorem isClosed_dualGaussianSubring : IsClosed (dualGaussianSubring : Set (DualNumber ℝ)) := by
  have heq : (dualGaussianSubring : Set (DualNumber ℝ)) =
      fst ⁻¹' Set.range (Int.cast : ℤ → ℝ) ∩ snd ⁻¹' Set.range (Int.cast : ℤ → ℝ) := by
    ext z; simp [Set.mem_inter_iff, Set.mem_preimage, Set.mem_range]
  rw [heq]
  exact (Int.isClosedEmbedding_coe_real.isClosed_range.preimage TrivSqZeroExt.continuous_fst).inter
    (Int.isClosedEmbedding_coe_real.isClosed_range.preimage TrivSqZeroExt.continuous_snd)

/-- Fundamental-parallelepiped decomposition of `DualNumber ℝ` modulo `dualGaussianSubring`: every
real dual number `z` decomposes as `υ + (z - υ)` with `υ ∈ dualGaussianSubring`,
`(z - υ).fst, (z - υ).snd ∈ [0, 1]`, and `rieszNorm (z - υ) ≤ √3`. -/
theorem exists_mem_dualGaussianSubring_and_sub_bounds (z : DualNumber ℝ) :
    ∃ υ ∈ dualGaussianSubring,
      0 ≤ (z - υ).fst ∧ (z - υ).fst ≤ 1 ∧
      0 ≤ (z - υ).snd ∧ (z - υ).snd ≤ 1 ∧
      rieszNorm (z - υ) ≤ √3 := by
  let υ : DualNumber ℝ := castDualNumberIntRingHom (inl ⌊z.fst⌋ + inr ⌊z.snd⌋)
  have hfst0 : 0 ≤ (z - υ).fst := by
    simp only [υ, fst_sub, fst_castDualNumberIntRingHom, fst_add, fst_inl, fst_inr, add_zero,
      sub_nonneg]; exact Int.floor_le z.fst
  have hfst1 : (z - υ).fst ≤ 1 := by
    simp only [υ, fst_sub, fst_castDualNumberIntRingHom, fst_add, fst_inl, fst_inr, add_zero]
    linarith [Int.lt_floor_add_one z.fst]
  have hsnd0 : 0 ≤ (z - υ).snd := by
    simp only [υ, snd_sub, snd_castDualNumberIntRingHom, snd_add, snd_inl, snd_inr, zero_add,
      sub_nonneg]; exact Int.floor_le z.snd
  have hsnd1 : (z - υ).snd ≤ 1 := by
    simp only [υ, snd_sub, snd_castDualNumberIntRingHom, snd_add, snd_inl, snd_inr, zero_add]
    linarith [Int.lt_floor_add_one z.snd]
  refine ⟨υ, castDualNumberIntRingHom_mem_dualGaussianSubring _, hfst0, hfst1, hsnd0, hsnd1, ?_⟩
  refine (rieszNorm_mono_of_abs_le ?_ ?_).trans rieszNorm_one_add_eps_le
  · rw [abs_of_nonneg hfst0]; simpa using hfst1
  · rw [abs_of_nonneg hsnd0]; simpa using hsnd1

end Papers.arxiv_2207_00355.Dual
