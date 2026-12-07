module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Engsig, Qingjie Yang,
   "Generalization of Higher Order Methods for Fast Iterative Matrix Inversion Suitable for GPU
   Acceleration", arXiv:2212.02406 (v3), https://arxiv.org/abs/2212.02406. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2212_02406.Defs
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Trace and Power-Quotient Preconditioning for Matrix Inversion

This module formalizes the spectral-norm contraction properties of scalar trace and Rayleigh
power-quotient preconditioners for positive definite matrices, sharpness on singular positive
semidefinite matrices, and normal-equation preconditioning for nonsingular linear systems from
*Generalization of Higher Order Methods for Fast Iterative Matrix Inversion Suitable for GPU
Acceleration* (`arXiv:2212.02406v3`). All declarations live inside
`namespace Papers.arxiv_2212_02406` under standard Lean axioms.

## Main declarations

- `isHermitian_trace_eq_sum_eigenvalues`, `posDef_trace_pos`, `posDef_eigenvalue_le_trace`,
  `posDef_l2_opNorm_le_re_trace`: trace-eigenvalue and operator-norm bounds for Hermitian and
  positive definite matrices.
- `l2_opNorm_one_sub_smul_eq`, `l2_opNorm_one_sub_smul_lt_one_iff`: exact spectral-norm
  contraction characterization `‖1 - θ • W‖ < 1 ↔ 0 < θ ∧ θ * ‖W‖ < 2` for positive definite `W`.
- `l2_opNorm_one_sub_trace_inv_smul_lt_one`, `l2_opNorm_one_sub_trace_inv_smul_le_one_sub_min`:
  guaranteed contraction and quantitative contraction factor for `θ = (W.trace)⁻¹`.
- `one_le_l2_opNorm_one_sub_mul_of_posSemidef_not_posDef`: impossibility of strict spectral-norm
  contraction `‖1 - Θ * W‖ < 1` when `W` is positive semidefinite but not positive definite.
- `rayleighPowerPrecond_pos_of_posDef`, `l2_opNorm_one_sub_rayleighPowerPrecond_lt_one_iff`,
  `l2_opNorm_one_sub_rayleighPowerPrecond_lt_one_of_half_opNorm_lt`,
  `eventually_l2_opNorm_one_sub_rayleighPowerPrecond_lt_one`, `tendsto_rayleighPowerPrecond`:
  positivity, exact contraction threshold, dominant-mode criterion, asymptotic contraction, and
  `‖W‖⁻¹` limit of the Rayleigh power-quotient preconditioner.
- `posDef_conjTranspose_mul_self_of_isUnit`,
  `l2_opNorm_one_sub_trace_inv_conjTranspose_mul_self_lt_one`,
  `inv_conjTranspose_mul_self_mul_conjTranspose`, `mul_eq_iff_eq_inv_conjTranspose_mul_self`:
  normal-equation reduction `W = Aᴴ * A` and trace normalization for nonsingular `A`.
-/

public section

namespace Papers.arxiv_2212_02406

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder InnerProductSpace
open Matrix

section SpectralTrace

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- The trace of a Hermitian matrix equals the real sum of its eigenvalues embedded into `𝕜`. -/
theorem isHermitian_trace_eq_sum_eigenvalues [DecidableEq n] {W : Matrix n n 𝕜}
    (hW : W.IsHermitian) :
    W.trace = ((∑ i : n, hW.eigenvalues i : ℝ) : 𝕜) := by
  conv_lhs => rw [hW.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, trace_diagonal]
  simp

/-- A positive definite matrix on a nonempty index type has strictly positive real trace. -/
theorem posDef_trace_pos [Nonempty n] {W : Matrix n n 𝕜} (hW : W.PosDef) :
    0 < RCLike.re W.trace ∧ W.trace = (RCLike.re W.trace : 𝕜) := by
  classical
  have htr := isHermitian_trace_eq_sum_eigenvalues hW.isHermitian
  have hre : RCLike.re W.trace = ∑ i : n, hW.isHermitian.eigenvalues i := by
    rw [htr, RCLike.ofReal_re]
  refine ⟨?_, ?_⟩
  · rw [hre]
    exact Finset.sum_pos (fun i _ ↦ hW.eigenvalues_pos i) Finset.univ_nonempty
  · rw [hre, ← htr]

/-- Every eigenvalue of a positive definite matrix is bounded above by the real part of its
trace. -/
theorem posDef_eigenvalue_le_trace [DecidableEq n] {W : Matrix n n 𝕜} (hW : W.PosDef) (i : n) :
    hW.isHermitian.eigenvalues i ≤ RCLike.re W.trace := by
  have hre : RCLike.re W.trace = ∑ j : n, hW.isHermitian.eigenvalues j := by
    rw [isHermitian_trace_eq_sum_eigenvalues hW.isHermitian, RCLike.ofReal_re]
  rw [hre]
  exact Finset.single_le_sum (fun j _ ↦ (hW.eigenvalues_pos j).le) (Finset.mem_univ i)

/-- In dimension at least two, every eigenvalue of a positive definite matrix is strictly less
than the real part of its trace. -/
theorem posDef_eigenvalue_lt_trace [DecidableEq n] (hn : 2 ≤ Fintype.card n) {W : Matrix n n 𝕜}
    (hW : W.PosDef) (i : n) :
    hW.isHermitian.eigenvalues i < RCLike.re W.trace := by
  have hre : RCLike.re W.trace = ∑ j : n, hW.isHermitian.eigenvalues j := by
    rw [isHermitian_trace_eq_sum_eigenvalues hW.isHermitian, RCLike.ofReal_re]
  rw [hre, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have herase : (Finset.univ.erase i).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    omega
  exact lt_add_of_pos_right _ (Finset.sum_pos (fun j _ ↦ hW.eigenvalues_pos j) herase)

/-- The Euclidean operator norm of a positive definite matrix is bounded above by the real part
of its trace. -/
theorem posDef_l2_opNorm_le_re_trace [DecidableEq n] {W : Matrix n n 𝕜} (hW : W.PosDef) :
    ‖W‖ ≤ RCLike.re W.trace := by
  have hre_nonneg : 0 ≤ RCLike.re W.trace := by
    rw [isHermitian_trace_eq_sum_eigenvalues hW.isHermitian, RCLike.ofReal_re]
    exact Finset.sum_nonneg fun i _ ↦ (hW.eigenvalues_pos i).le
  rw [hW.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  refine (pi_norm_le_iff_of_nonneg hre_nonneg).2 fun i ↦ ?_
  rw [Real.norm_of_nonneg (hW.eigenvalues_pos i).le]
  exact posDef_eigenvalue_le_trace hW i

end SpectralTrace

section ScalarContraction

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- For a Hermitian matrix `W` and real scalar `θ`, the Euclidean operator norm of `1 - θ • W`
equals the supremum norm of `1 - θ * λ_i` over the eigenvalues `λ_i` of `W`. -/
theorem l2_opNorm_one_sub_smul_eq {W : Matrix n n 𝕜} (hW : W.IsHermitian) (θ : ℝ) :
    ‖(1 : Matrix n n 𝕜) - (θ : 𝕜) • W‖ = ‖fun i : n ↦ 1 - θ * hW.eigenvalues i‖ := by
  let U := hW.eigenvectorUnitary
  have hU : (U : Matrix n n 𝕜) * star (U : Matrix n n 𝕜) = 1 := Unitary.coe_mul_star_self U
  have hconj : (1 : Matrix n n 𝕜) - (θ : 𝕜) • W =
      (U : Matrix n n 𝕜) * diagonal (fun i : n ↦ ((1 - θ * hW.eigenvalues i : ℝ) : 𝕜)) *
        star (U : Matrix n n 𝕜) := by
    conv_lhs => rw [hW.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star]
    rw [← hU]
    have hdiag : (1 : Matrix n n 𝕜) - (θ : 𝕜) • diagonal (RCLike.ofReal ∘ hW.eigenvalues) =
        diagonal (fun i : n ↦ ((1 - θ * hW.eigenvalues i : ℝ) : 𝕜)) := by
      refine Matrix.ext fun i j ↦ ?_
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
          Matrix.diagonal_apply_eq, Function.comp_apply, smul_eq_mul]
        push_cast
        rfl
      · simp [one_apply_ne hij, diagonal_apply_ne _ hij]
    calc
      (U : Matrix n n 𝕜) * star (U : Matrix n n 𝕜) -
          (θ : 𝕜) • ((U : Matrix n n 𝕜) * diagonal (RCLike.ofReal ∘ hW.eigenvalues) *
            star (U : Matrix n n 𝕜))
        = (U : Matrix n n 𝕜) * (1 - (θ : 𝕜) • diagonal (RCLike.ofReal ∘ hW.eigenvalues)) *
            star (U : Matrix n n 𝕜) := by
          simp [Matrix.mul_sub, Matrix.sub_mul]
      _ = (U : Matrix n n 𝕜) * diagonal (fun i : n ↦ ((1 - θ * hW.eigenvalues i : ℝ) : 𝕜)) *
            star (U : Matrix n n 𝕜) := by
          rw [hdiag]
  rw [hconj, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
  simp only [Pi.norm_def]
  congr 2
  funext i
  apply NNReal.eq
  simp only [coe_nnNorm, RCLike.norm_ofReal, Real.norm_eq_abs]

/-- For a positive definite matrix `W` on a nonempty index type and a real scalar `θ`, the
Neumann contraction condition `‖1 - θ • W‖ < 1` holds if and only if `0 < θ` and
`θ * ‖W‖ < 2`. -/
theorem l2_opNorm_one_sub_smul_lt_one_iff [Nonempty n] {W : Matrix n n 𝕜}
    (hW : W.PosDef) (θ : ℝ) :
    ‖(1 : Matrix n n 𝕜) - (θ : 𝕜) • W‖ < 1 ↔ 0 < θ ∧ θ * ‖W‖ < 2 := by
  rw [l2_opNorm_one_sub_smul_eq hW.isHermitian θ, pi_norm_lt_iff zero_lt_one]
  simp only [Real.norm_eq_abs, abs_lt]
  constructor
  · intro h
    obtain ⟨i₀⟩ := ‹Nonempty n›
    have hθ : 0 < θ := by
      have hi₀ := (h i₀).2
      have hpos := hW.eigenvalues_pos i₀
      nlinarith
    refine ⟨hθ, ?_⟩
    rw [hW.isHermitian.l2_opNorm_eq_norm_eigenvalues, ← lt_div_iff₀' hθ]
    refine (pi_norm_lt_iff (div_pos zero_lt_two hθ)).2 fun i ↦ ?_
    rw [Real.norm_of_nonneg (hW.eigenvalues_pos i).le, lt_div_iff₀' hθ]
    linarith [(h i).1]
  · rintro ⟨hθ, hupper⟩ i
    have hpos := hW.eigenvalues_pos i
    have hle : hW.isHermitian.eigenvalues i ≤ ‖W‖ := by
      rw [hW.isHermitian.l2_opNorm_eq_norm_eigenvalues]
      simpa [Real.norm_of_nonneg hpos.le] using norm_le_pi_norm hW.isHermitian.eigenvalues i
    have hmul_le : θ * hW.isHermitian.eigenvalues i ≤ θ * ‖W‖ :=
      mul_le_mul_of_nonneg_left hle hθ.le
    refine ⟨by linarith, by nlinarith⟩

/-- Trace normalization `θ = (W.trace)⁻¹` guarantees strict spectral-norm contraction
`‖1 - W.trace⁻¹ • W‖ < 1` for every positive definite matrix `W` on a nonempty index type. -/
theorem l2_opNorm_one_sub_trace_inv_smul_lt_one [Nonempty n] {W : Matrix n n 𝕜}
    (hW : W.PosDef) :
    ‖(1 : Matrix n n 𝕜) - W.trace⁻¹ • W‖ < 1 := by
  obtain ⟨htr_pos, htr_eq⟩ := posDef_trace_pos hW
  have hinv : W.trace⁻¹ = (((RCLike.re W.trace)⁻¹ : ℝ) : 𝕜) := by
    conv_lhs => rw [htr_eq]
    rw [RCLike.ofReal_inv]
  rw [hinv, l2_opNorm_one_sub_smul_lt_one_iff hW (RCLike.re W.trace)⁻¹]
  refine ⟨inv_pos.mpr htr_pos, ?_⟩
  have hle := posDef_l2_opNorm_le_re_trace hW
  calc
    (RCLike.re W.trace)⁻¹ * ‖W‖ ≤ (RCLike.re W.trace)⁻¹ * RCLike.re W.trace :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr htr_pos.le)
    _ = 1 := inv_mul_cancel₀ (ne_of_gt htr_pos)
    _ < 2 := one_lt_two

/-- If all eigenvalues of a positive definite matrix `W` are bounded below by `c`, then
`‖1 - W.trace⁻¹ • W‖ ≤ 1 - c / RCLike.re W.trace`. -/
theorem l2_opNorm_one_sub_trace_inv_smul_le_one_sub_min {W : Matrix n n 𝕜} (hW : W.PosDef)
    {c : ℝ} (hmin : ∀ i : n, c ≤ hW.isHermitian.eigenvalues i) :
    ‖(1 : Matrix n n 𝕜) - W.trace⁻¹ • W‖ ≤ 1 - c / RCLike.re W.trace := by
  rcases isEmpty_or_nonempty n with hempty | hne
  · have hzero : (1 : Matrix n n 𝕜) - W.trace⁻¹ • W = 0 := Subsingleton.elim _ _
    have htr : RCLike.re W.trace = 0 := by simp [Matrix.trace]
    rw [hzero, norm_zero, htr, div_zero, sub_zero]
    exact zero_le_one
  · obtain ⟨htr_pos, htr_eq⟩ := posDef_trace_pos hW
    obtain ⟨i₀⟩ := hne
    have hinv : W.trace⁻¹ = (((RCLike.re W.trace)⁻¹ : ℝ) : 𝕜) := by
      conv_lhs => rw [htr_eq]
      rw [RCLike.ofReal_inv]
    have hc_le_tr : c ≤ RCLike.re W.trace :=
      (hmin i₀).trans (posDef_eigenvalue_le_trace hW i₀)
    have hbound_nonneg : 0 ≤ 1 - c / RCLike.re W.trace := by
      rw [sub_nonneg, div_le_one htr_pos]
      exact hc_le_tr
    rw [hinv, l2_opNorm_one_sub_smul_eq hW.isHermitian (RCLike.re W.trace)⁻¹]
    refine (pi_norm_le_iff_of_nonneg hbound_nonneg).2 fun i ↦ ?_
    have hle_tr := posDef_eigenvalue_le_trace hW i
    have hnonneg_i : 0 ≤ 1 - (RCLike.re W.trace)⁻¹ * hW.isHermitian.eigenvalues i := by
      rw [sub_nonneg, ← div_eq_inv_mul, div_le_one htr_pos]
      exact hle_tr
    rw [Real.norm_of_nonneg hnonneg_i, ← div_eq_inv_mul]
    exact sub_le_sub_left (div_le_div_of_nonneg_right (hmin i) htr_pos.le) 1

end ScalarContraction

section SingularSharpness

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- For a positive semidefinite matrix `W` that is not positive definite, no matrix
preconditioner `Θ` can satisfy `‖1 - Θ * W‖ < 1`: `1 ≤ ‖1 - Θ * W‖` always holds. -/
theorem one_le_l2_opNorm_one_sub_mul_of_posSemidef_not_posDef {W : Matrix n n 𝕜}
    (hW : W.PosSemidef) (hnot : ¬ W.PosDef) (Θ : Matrix n n 𝕜) :
    1 ≤ ‖(1 : Matrix n n 𝕜) - Θ * W‖ := by
  have hinj : ¬ Function.Injective W.mulVec :=
    fun h ↦ hnot (hW.posDef_iff_mulVec_injective.mpr h)
  obtain ⟨x, y, hxy, hne⟩ := Function.not_injective_iff.mp hinj
  let z : n → 𝕜 := x - y
  have hz : z ≠ 0 := sub_ne_zero.mpr hne
  have hWz : W *ᵥ z = 0 := by
    simp [z, mulVec_sub, hxy]
  let v : EuclideanSpace 𝕜 n := WithLp.toLp 2 z
  have hv : v ≠ 0 := fun h ↦ hz (congr_arg WithLp.ofLp h)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hfix : ((1 : Matrix n n 𝕜) - Θ * W).toEuclideanLin v = v := by
    apply WithLp.ofLp_injective 2
    simp [toEuclideanLin, toLpLin_apply, hWz, v]
  have hnorm : ‖v‖ ≤ ‖(1 : Matrix n n 𝕜) - Θ * W‖ * ‖v‖ := by
    calc
      ‖v‖ = ‖((1 : Matrix n n 𝕜) - Θ * W).toEuclideanLin v‖ := by rw [hfix]
      _ ≤ ‖(1 : Matrix n n 𝕜) - Θ * W‖ * ‖v‖ := l2_opNorm_mulVec _ v
  exact le_of_mul_le_mul_right (by simpa using hnorm) hv_pos

end SingularSharpness

section PowerQuotient

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

private lemma pow_toEuclideanLin_ne_zero_of_posDef {W : Matrix n n 𝕜} (hW : W.PosDef)
    {v : EuclideanSpace 𝕜 n} (hv : v ≠ 0) (m : ℕ) :
    (W ^ m).toEuclideanLin v ≠ 0 := by
  have hinjW : Function.Injective W.mulVec :=
    hW.posSemidef.posDef_iff_mulVec_injective.mp hW
  have hinjPow : ∀ k : ℕ, Function.Injective (W ^ k).mulVec := by
    intro k
    induction k with
    | zero =>
        have hone : (W ^ 0).mulVec = id := by
          ext x
          simp
        rw [hone]
        exact Function.injective_id
    | succ k ih =>
        have hcomp : (W ^ (k + 1)).mulVec = W.mulVec ∘ (W ^ k).mulVec := by
          ext x
          simp [pow_succ', mulVec_mulVec]
        rw [hcomp]
        exact hinjW.comp ih
  intro hzero
  apply hv
  apply WithLp.ofLp_injective 2
  apply hinjPow m
  have hmul : (W ^ m) *ᵥ (WithLp.ofLp v) = 0 := congr_arg WithLp.ofLp hzero
  simpa using hmul

/-- For a positive definite matrix `W`, nonzero `v`, and `1 ≤ k`, the Rayleigh power-quotient
preconditioner `rayleighPowerPrecond W v k` is strictly positive. -/
theorem rayleighPowerPrecond_pos_of_posDef {W : Matrix n n 𝕜} (hW : W.PosDef)
    {v : EuclideanSpace 𝕜 n} (hv : v ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    0 < rayleighPowerPrecond W v k := by
  rw [rayleighPowerPrecond_def]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by linarith
  have hvk : 0 < ‖(W ^ k).toEuclideanLin v‖ :=
    norm_pos_iff.mpr (pow_toEuclideanLin_ne_zero_of_posDef hW hv k)
  have hvk1 : 0 < ‖(W ^ (k + 1)).toEuclideanLin v‖ :=
    norm_pos_iff.mpr (pow_toEuclideanLin_ne_zero_of_posDef hW hv (k + 1))
  exact div_pos (mul_pos hk_pos hvk) (mul_pos hk1_pos hvk1)

/-- Exact spectral-norm contraction characterization for the Rayleigh power-quotient
preconditioner `rayleighPowerPrecond W v k` when `W` is positive definite and `1 ≤ k`. -/
theorem l2_opNorm_one_sub_rayleighPowerPrecond_lt_one_iff [Nonempty n]
    {W : Matrix n n 𝕜} (hW : W.PosDef) {v : EuclideanSpace 𝕜 n} (hv : v ≠ 0)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖(1 : Matrix n n 𝕜) - (rayleighPowerPrecond W v k : 𝕜) • W‖ < 1 ↔
      (k : ℝ) * ‖W‖ * ‖(W ^ k).toEuclideanLin v‖ <
        2 * (k + 1 : ℝ) * ‖(W ^ (k + 1)).toEuclideanLin v‖ := by
  rw [l2_opNorm_one_sub_smul_lt_one_iff hW (rayleighPowerPrecond W v k)]
  have hpos := rayleighPowerPrecond_pos_of_posDef hW hv hk
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by
    have : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    linarith
  have hdenom : 0 < (k + 1 : ℝ) * ‖(W ^ (k + 1)).toEuclideanLin v‖ :=
    mul_pos hk1_pos (norm_pos_iff.mpr (pow_toEuclideanLin_ne_zero_of_posDef hW hv (k + 1)))
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨hpos, ?_⟩⟩
  · have hmul := h.2
    rw [rayleighPowerPrecond_def, div_mul_eq_mul_div, div_lt_iff₀ hdenom] at hmul
    linarith
  · rw [rayleighPowerPrecond_def, div_mul_eq_mul_div, div_lt_iff₀ hdenom]
    linarith

/-- If the Rayleigh power-iteration ratio `‖W^(k+1) v‖ / ‖W^k v‖` exceeds `(1 / 2) * ‖W‖`,
then `rayleighPowerPrecond W v k` yields a strict spectral-norm contraction for every `k ≥ 1`. -/
theorem l2_opNorm_one_sub_rayleighPowerPrecond_lt_one_of_half_opNorm_lt [Nonempty n]
    {W : Matrix n n 𝕜} (hW : W.PosDef) {v : EuclideanSpace 𝕜 n} (hv : v ≠ 0)
    {k : ℕ} (hk : 1 ≤ k)
    (hratio : (1 : ℝ) / 2 * ‖W‖ <
      ‖(W ^ (k + 1)).toEuclideanLin v‖ / ‖(W ^ k).toEuclideanLin v‖) :
    ‖(1 : Matrix n n 𝕜) - (rayleighPowerPrecond W v k : 𝕜) • W‖ < 1 := by
  rw [l2_opNorm_one_sub_rayleighPowerPrecond_lt_one_iff hW hv hk]
  have hvk : 0 < ‖(W ^ k).toEuclideanLin v‖ :=
    norm_pos_iff.mpr (pow_toEuclideanLin_ne_zero_of_posDef hW hv k)
  have hvk1 : 0 < ‖(W ^ (k + 1)).toEuclideanLin v‖ :=
    norm_pos_iff.mpr (pow_toEuclideanLin_ne_zero_of_posDef hW hv (k + 1))
  rw [lt_div_iff₀ hvk] at hratio
  have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk_lt : (k : ℝ) < (k + 1 : ℝ) := by linarith
  have hstep1 : (k : ℝ) * (‖W‖ * ‖(W ^ k).toEuclideanLin v‖) ≤
      (k : ℝ) * (2 * ‖(W ^ (k + 1)).toEuclideanLin v‖) :=
    mul_le_mul_of_nonneg_left (by linarith) hk_nonneg
  have hstep2 : (k : ℝ) * (2 * ‖(W ^ (k + 1)).toEuclideanLin v‖) <
      (k + 1 : ℝ) * (2 * ‖(W ^ (k + 1)).toEuclideanLin v‖) :=
    mul_lt_mul_of_pos_right hk_lt (by linarith)
  linarith

private lemma pow_toEuclideanLin_eigenvectorBasis {W : Matrix n n 𝕜} (hW : W.IsHermitian)
    (j : n) (k : ℕ) :
    (W ^ k).toEuclideanLin (hW.eigenvectorBasis j) =
      (((hW.eigenvalues j) ^ k : ℝ) : 𝕜) • hW.eigenvectorBasis j := by
  induction k with
  | zero =>
      simp [toEuclideanLin]
  | succ k ih =>
      have hW_eig : W.toEuclideanLin (hW.eigenvectorBasis j) =
          ((hW.eigenvalues j : ℝ) : 𝕜) • hW.eigenvectorBasis j := by
        apply WithLp.ofLp_injective 2
        simpa [toEuclideanLin, toLpLin_apply, RCLike.real_smul_eq_coe_smul] using
          hW.mulVec_eigenvectorBasis j
      calc
        (W ^ (k + 1)).toEuclideanLin (hW.eigenvectorBasis j)
          = W.toEuclideanLin ((W ^ k).toEuclideanLin (hW.eigenvectorBasis j)) := by
              apply WithLp.ofLp_injective 2
              simp [pow_succ', toEuclideanLin, toLpLin_apply]
        _ = W.toEuclideanLin ((((hW.eigenvalues j) ^ k : ℝ) : 𝕜) • hW.eigenvectorBasis j) := by
              rw [ih]
        _ = (((hW.eigenvalues j) ^ k : ℝ) : 𝕜) • W.toEuclideanLin (hW.eigenvectorBasis j) := by
              rw [map_smul]
        _ = (((hW.eigenvalues j) ^ (k + 1) : ℝ) : 𝕜) • hW.eigenvectorBasis j := by
              rw [hW_eig, smul_smul]
              congr 1
              push_cast
              ring

private lemma inner_eigenvectorBasis_pow_toEuclideanLin {W : Matrix n n 𝕜}
    (hW : W.IsHermitian) (v : EuclideanSpace 𝕜 n) (j : n) (k : ℕ) :
    ⟪hW.eigenvectorBasis j, (W ^ k).toEuclideanLin v⟫_𝕜 =
      (((hW.eigenvalues j) ^ k : ℝ) : 𝕜) * ⟪hW.eigenvectorBasis j, v⟫_𝕜 := by
  have hsymm : ⟪hW.eigenvectorBasis j, (W ^ k).toEuclideanLin v⟫_𝕜 =
      ⟪(W ^ k).toEuclideanLin (hW.eigenvectorBasis j), v⟫_𝕜 := by
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      conjTranspose_pow, hW.eq]
  rw [hsymm, pow_toEuclideanLin_eigenvectorBasis hW j k, inner_smul_left]
  simp

private lemma norm_pow_toEuclideanLin_sq {W : Matrix n n 𝕜} (hW : W.PosDef)
    (v : EuclideanSpace 𝕜 n) (k : ℕ) :
    ‖(W ^ k).toEuclideanLin v‖ ^ 2 =
      ∑ j : n, (hW.isHermitian.eigenvalues j) ^ (2 * k) *
        ‖⟪hW.isHermitian.eigenvectorBasis j, v⟫_𝕜‖ ^ 2 := by
  rw [← hW.isHermitian.eigenvectorBasis.sum_sq_norm_inner_right ((W ^ k).toEuclideanLin v)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_eigenvectorBasis_pow_toEuclideanLin hW.isHermitian v j k, norm_mul,
    RCLike.norm_ofReal,
    abs_of_nonneg (pow_nonneg (hW.eigenvalues_pos j).le k), mul_pow, ← pow_mul]
  ring_nf

private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι)
    (f : ι → ℕ → ℝ) (l : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun k ↦ ∑ i ∈ s, f i k) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma posDef_l2_opNorm_pos [Nonempty n] {W : Matrix n n 𝕜} (hW : W.PosDef) :
    0 < ‖W‖ := by
  obtain ⟨i⟩ := ‹Nonempty n›
  have hpos := hW.eigenvalues_pos i
  rw [hW.isHermitian.l2_opNorm_eq_norm_eigenvalues]
  exact hpos.trans_le
    (by simpa [Real.norm_of_nonneg hpos.le] using norm_le_pi_norm hW.isHermitian.eigenvalues i)

private lemma tendsto_norm_pow_div_opNorm_sq [Nonempty n]
    {W : Matrix n n 𝕜} (hW : W.PosDef) {v : EuclideanSpace 𝕜 n}
    (hdom : ∃ i : n, hW.isHermitian.eigenvalues i = ‖W‖ ∧
      ⟪hW.isHermitian.eigenvectorBasis i, v⟫_𝕜 ≠ 0) :
    ∃ L : ℝ, 0 < L ∧
      Filter.Tendsto (fun k : ℕ ↦ ‖(W ^ k).toEuclideanLin v‖ ^ 2 / ‖W‖ ^ (2 * k))
        Filter.atTop (nhds L) := by
  obtain ⟨i₀, hi₀_eig, hi₀_coeff⟩ := hdom
  have hW_pos : 0 < ‖W‖ := posDef_l2_opNorm_pos hW
  let r : n → ℝ := fun j ↦ hW.isHermitian.eigenvalues j / ‖W‖
  let w : n → ℝ := fun j ↦ ‖⟪hW.isHermitian.eigenvectorBasis j, v⟫_𝕜‖ ^ 2
  have hr_nonneg : ∀ j : n, 0 ≤ r j := fun j ↦
    div_nonneg (hW.eigenvalues_pos j).le hW_pos.le
  have hr_le_one : ∀ j : n, r j ≤ 1 := by
    intro j
    rw [div_le_one hW_pos, hW.isHermitian.l2_opNorm_eq_norm_eigenvalues]
    simpa [Real.norm_of_nonneg (hW.eigenvalues_pos j).le] using
      norm_le_pi_norm hW.isHermitian.eigenvalues j
  have hsum_eq : ∀ k : ℕ,
      ‖(W ^ k).toEuclideanLin v‖ ^ 2 / ‖W‖ ^ (2 * k) = ∑ j : n, (r j) ^ (2 * k) * w j := by
    intro k
    rw [norm_pow_toEuclideanLin_sq hW v k, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [r, w, div_pow]
    ring
  let L : ℝ := ∑ j : n, if r j = 1 then w j else 0
  have hL_pos : 0 < L := by
    have hri₀ : r i₀ = 1 := by
      simp only [r, hi₀_eig, div_self (ne_of_gt hW_pos)]
    have hwi₀ : 0 < w i₀ := pow_pos (norm_pos_iff.mpr hi₀_coeff) 2
    have hterm_le : (if r i₀ = 1 then w i₀ else 0) ≤ L := by
      refine Finset.single_le_sum (f := fun j ↦ if r j = 1 then w j else 0)
        (fun j _ ↦ ?_) (Finset.mem_univ i₀)
      split_ifs
      · exact sq_nonneg _
      · exact le_rfl
    simp only [hri₀, ↓reduceIte] at hterm_le
    exact lt_of_lt_of_le hwi₀ hterm_le
  have h2k : Filter.Tendsto (fun k : ℕ ↦ 2 * k) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have htend_term : ∀ j : n,
      Filter.Tendsto (fun k : ℕ ↦ (r j) ^ (2 * k) * w j) Filter.atTop
        (nhds (if r j = 1 then w j else 0)) := by
    intro j
    by_cases hrj : r j = 1
    · simp [hrj]
    · have hrj_lt : r j < 1 := lt_of_le_of_ne (hr_le_one j) hrj
      have hpow : Filter.Tendsto (fun k : ℕ ↦ (r j) ^ (2 * k)) Filter.atTop (nhds 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (hr_nonneg j) hrj_lt).comp h2k
      simpa [hrj] using hpow.mul_const (w j)
  have htend_sum : Filter.Tendsto (fun k : ℕ ↦ ∑ j : n, (r j) ^ (2 * k) * w j)
      Filter.atTop (nhds L) :=
    tendsto_sum_atTop Finset.univ _ _ fun j _ ↦ htend_term j
  refine ⟨L, hL_pos, ?_⟩
  simpa only [← hsum_eq] using htend_sum

/-- If `v` has a nonzero component along an eigenvector attaining `‖W‖` for a positive definite
matrix `W`, then the Rayleigh power-quotient preconditioner `rayleighPowerPrecond W v k`
eventually satisfies the strict spectral-norm contraction condition `‖1 - θ • W‖ < 1`. -/
theorem eventually_l2_opNorm_one_sub_rayleighPowerPrecond_lt_one [Nonempty n]
    {W : Matrix n n 𝕜} (hW : W.PosDef) {v : EuclideanSpace 𝕜 n}
    (hdom : ∃ i : n, hW.isHermitian.eigenvalues i = ‖W‖ ∧
      ⟪hW.isHermitian.eigenvectorBasis i, v⟫_𝕜 ≠ 0) :
    ∀ᶠ k in Filter.atTop,
      ‖(1 : Matrix n n 𝕜) - (rayleighPowerPrecond W v k : 𝕜) • W‖ < 1 := by
  obtain ⟨i₀, hi₀_eig, hi₀_coeff⟩ := hdom
  have hv : v ≠ 0 := by
    intro hzero
    subst hzero
    simp at hi₀_coeff
  have hW_pos : 0 < ‖W‖ := by
    rw [← hi₀_eig]
    exact hW.eigenvalues_pos i₀
  obtain ⟨L, hL_pos, htend⟩ := tendsto_norm_pow_div_opNorm_sq hW ⟨i₀, hi₀_eig, hi₀_coeff⟩
  have htend_succ :
      Filter.Tendsto (fun k : ℕ ↦ ‖(W ^ (k + 1)).toEuclideanLin v‖ ^ 2 / ‖W‖ ^ (2 * (k + 1)))
        Filter.atTop (nhds L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 htend
  have htend_ratio : Filter.Tendsto
      (fun k ↦ (‖(W ^ (k + 1)).toEuclideanLin v‖ ^ 2 / ‖W‖ ^ (2 * (k + 1))) /
        (‖(W ^ k).toEuclideanLin v‖ ^ 2 / ‖W‖ ^ (2 * k)))
      Filter.atTop (nhds (L / L)) :=
    htend_succ.div htend (ne_of_gt hL_pos)
  rw [div_self (ne_of_gt hL_pos)] at htend_ratio
  have hev_gt : ∀ᶠ k in Filter.atTop,
      (1 : ℝ) / 4 < (‖(W ^ (k + 1)).toEuclideanLin v‖ ^ 2 / ‖W‖ ^ (2 * (k + 1))) /
        (‖(W ^ k).toEuclideanLin v‖ ^ 2 / ‖W‖ ^ (2 * k)) :=
    htend_ratio.eventually_const_lt (by norm_num)
  filter_upwards [Filter.eventually_ge_atTop 1, hev_gt] with k hk hk_gt
  have hvk : 0 < ‖(W ^ k).toEuclideanLin v‖ :=
    norm_pos_iff.mpr (pow_toEuclideanLin_ne_zero_of_posDef hW hv k)
  have hpow_rel : ‖W‖ ^ (2 * (k + 1)) = ‖W‖ ^ 2 * ‖W‖ ^ (2 * k) := by
    rw [← pow_add]
    ring_nf
  rw [hpow_rel, ← div_div, div_div_div_cancel_right₀ (pow_ne_zero _ (ne_of_gt hW_pos)),
    div_div, mul_comm (‖W‖ ^ 2), ← div_div, lt_div_iff₀ (pow_pos hW_pos 2)] at hk_gt
  have hsq_lt : ((1 : ℝ) / 2 * ‖W‖) ^ 2 <
      (‖(W ^ (k + 1)).toEuclideanLin v‖ / ‖(W ^ k).toEuclideanLin v‖) ^ 2 := by
    rw [div_pow]
    linarith
  have hhalf_lt : (1 : ℝ) / 2 * ‖W‖ <
      ‖(W ^ (k + 1)).toEuclideanLin v‖ / ‖(W ^ k).toEuclideanLin v‖ := by
    nlinarith [norm_nonneg ((W ^ (k + 1)).toEuclideanLin v),
      div_nonneg (norm_nonneg ((W ^ (k + 1)).toEuclideanLin v)) hvk.le]
  exact l2_opNorm_one_sub_rayleighPowerPrecond_lt_one_of_half_opNorm_lt hW hv hk hhalf_lt

/-- If `v` has a nonzero component along an eigenvector attaining `‖W‖` for a positive definite
matrix `W`, then the Rayleigh power-quotient preconditioner `rayleighPowerPrecond W v k`
converges to `‖W‖⁻¹` as `k → ∞`. -/
theorem tendsto_rayleighPowerPrecond [Nonempty n]
    {W : Matrix n n 𝕜} (hW : W.PosDef) {v : EuclideanSpace 𝕜 n}
    (hdom : ∃ i : n, hW.isHermitian.eigenvalues i = ‖W‖ ∧
      ⟪hW.isHermitian.eigenvectorBasis i, v⟫_𝕜 ≠ 0) :
    Filter.Tendsto (rayleighPowerPrecond W v) Filter.atTop (nhds ‖W‖⁻¹) := by
  obtain ⟨i₀, hi₀_eig, hi₀_coeff⟩ := hdom
  have hv : v ≠ 0 := by
    intro hzero
    subst hzero
    simp at hi₀_coeff
  have hW_pos : 0 < ‖W‖ := by
    rw [← hi₀_eig]
    exact hW.eigenvalues_pos i₀
  obtain ⟨L, hL_pos, htend⟩ := tendsto_norm_pow_div_opNorm_sq hW ⟨i₀, hi₀_eig, hi₀_coeff⟩
  have htend_succ :
      Filter.Tendsto (fun k : ℕ ↦ ‖(W ^ (k + 1)).toEuclideanLin v‖ ^ 2 / ‖W‖ ^ (2 * (k + 1)))
        Filter.atTop (nhds L) :=
    (Filter.tendsto_add_atTop_iff_nat 1).2 htend
  have htend_ratio_sq :
      Filter.Tendsto
        (fun k : ℕ ↦ (‖(W ^ k).toEuclideanLin v‖ ^ 2 / ‖W‖ ^ (2 * k)) /
          (‖(W ^ (k + 1)).toEuclideanLin v‖ ^ 2 / ‖W‖ ^ (2 * (k + 1))))
        Filter.atTop (nhds 1) := by
    have hdiv := htend.div htend_succ (ne_of_gt hL_pos)
    rwa [div_self (ne_of_gt hL_pos)] at hdiv
  have htend_sqrt :
      Filter.Tendsto
        (fun k : ℕ ↦ Real.sqrt ((‖(W ^ k).toEuclideanLin v‖ ^ 2 / ‖W‖ ^ (2 * k)) /
          (‖(W ^ (k + 1)).toEuclideanLin v‖ ^ 2 / ‖W‖ ^ (2 * (k + 1)))))
        Filter.atTop (nhds 1) := by
    have hcomp := (Real.continuous_sqrt.tendsto 1).comp htend_ratio_sq
    rwa [Real.sqrt_one] at hcomp
  have htend_norm_ratio :
      Filter.Tendsto
        (fun k : ℕ ↦ ‖(W ^ k).toEuclideanLin v‖ / ‖(W ^ (k + 1)).toEuclideanLin v‖)
        Filter.atTop (nhds ‖W‖⁻¹) := by
    have heq : (fun k : ℕ ↦ ‖(W ^ k).toEuclideanLin v‖ / ‖(W ^ (k + 1)).toEuclideanLin v‖) =
        fun k : ℕ ↦
          Real.sqrt ((‖(W ^ k).toEuclideanLin v‖ ^ 2 / ‖W‖ ^ (2 * k)) /
            (‖(W ^ (k + 1)).toEuclideanLin v‖ ^ 2 / ‖W‖ ^ (2 * (k + 1)))) * ‖W‖⁻¹ := by
      ext k
      have hvk : 0 ≤ ‖(W ^ k).toEuclideanLin v‖ := norm_nonneg _
      have hvk1 : 0 < ‖(W ^ (k + 1)).toEuclideanLin v‖ :=
        norm_pos_iff.mpr (pow_toEuclideanLin_ne_zero_of_posDef hW hv (k + 1))
      have hpow_rel : ‖W‖ ^ (2 * (k + 1)) = ‖W‖ ^ 2 * ‖W‖ ^ (2 * k) := by
        rw [← pow_add]
        ring_nf
      have hsq_eq :
          (‖(W ^ k).toEuclideanLin v‖ ^ 2 / ‖W‖ ^ (2 * k)) /
            (‖(W ^ (k + 1)).toEuclideanLin v‖ ^ 2 / ‖W‖ ^ (2 * (k + 1))) =
          (‖(W ^ k).toEuclideanLin v‖ / ‖(W ^ (k + 1)).toEuclideanLin v‖ * ‖W‖) ^ 2 := by
        have hW_ne : ‖W‖ ≠ 0 := ne_of_gt hW_pos
        have hvk1_ne : ‖(W ^ (k + 1)).toEuclideanLin v‖ ≠ 0 := ne_of_gt hvk1
        rw [hpow_rel]
        field_simp
      rw [hsq_eq, Real.sqrt_sq (mul_nonneg (div_nonneg hvk hvk1.le) hW_pos.le), mul_assoc,
        mul_inv_cancel₀ (ne_of_gt hW_pos), mul_one]
    rw [heq]
    simpa using htend_sqrt.mul_const ‖W‖⁻¹
  have htend_coeff :
      Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) Filter.atTop (nhds 1) := by
    have hadd : Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_ge b
      exact ⟨N, fun k hk ↦ le_trans hN (by exact_mod_cast Nat.le_succ_of_le hk)⟩
    have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hadd
    have heq : (fun k : ℕ ↦ (k : ℝ) / ((k : ℝ) + 1)) = fun k : ℕ ↦ 1 - ((k : ℝ) + 1)⁻¹ := by
      ext k
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [heq]
    simpa using tendsto_const_nhds.sub hinv
  have hfun : rayleighPowerPrecond W v =
      fun k : ℕ ↦ ((k : ℝ) / ((k : ℝ) + 1)) *
        (‖(W ^ k).toEuclideanLin v‖ / ‖(W ^ (k + 1)).toEuclideanLin v‖) := by
    ext k
    rw [rayleighPowerPrecond_def, div_mul_div_comm]
  rw [hfun]
  simpa using htend_coeff.mul htend_norm_ratio

end PowerQuotient

section NormalEquations

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- For a nonsingular square matrix `A`, the normal-equation matrix `Aᴴ * A` is positive
definite. -/
theorem posDef_conjTranspose_mul_self_of_isUnit {A : Matrix n n 𝕜} (hA : IsUnit A) :
    (Aᴴ * A).PosDef := by
  refine (posSemidef_conjTranspose_mul_self A).posDef_iff_mulVec_injective.mpr ?_
  obtain ⟨u, rfl⟩ := hA
  let U : Matrix n n 𝕜 := u
  let Uinv : Matrix n n 𝕜 := ↑u⁻¹
  have hUUinv : U * Uinv = 1 := Units.mul_inv u
  have hUinvU : Uinv * U = 1 := Units.inv_mul u
  have hinv_id : (Uinv * Uinvᴴ) * (Uᴴ * U) = 1 := by
    calc
      (Uinv * Uinvᴴ) * (Uᴴ * U) = Uinv * (Uinvᴴ * Uᴴ) * U := by
        simp [Matrix.mul_assoc]
      _ = Uinv * (U * Uinv)ᴴ * U := by
        rw [← conjTranspose_mul]
      _ = 1 := by
        simp [hUUinv, hUinvU]
  intro x y hxy
  have h1 := congr_arg (Uinv * Uinvᴴ).mulVec hxy
  simpa [U, mulVec_mulVec, hinv_id] using h1

/-- Trace normalization of the normal-equation matrix `W = Aᴴ * A` satisfies the strict
spectral-norm contraction condition `‖1 - (Aᴴ * A).trace⁻¹ • (Aᴴ * A)‖ < 1` for every
nonsingular matrix `A` on a nonempty index type. -/
theorem l2_opNorm_one_sub_trace_inv_conjTranspose_mul_self_lt_one [Nonempty n]
    {A : Matrix n n 𝕜} (hA : IsUnit A) :
    ‖(1 : Matrix n n 𝕜) - (Aᴴ * A).trace⁻¹ • (Aᴴ * A)‖ < 1 :=
  l2_opNorm_one_sub_trace_inv_smul_lt_one (posDef_conjTranspose_mul_self_of_isUnit hA)

/-- For a nonsingular matrix `A`, the normal-equation pseudoinverse formula `(Aᴴ * A)⁻¹ * Aᴴ`
equals `A⁻¹`. -/
theorem inv_conjTranspose_mul_self_mul_conjTranspose {A : Matrix n n 𝕜} (hA : IsUnit A) :
    (Aᴴ * A)⁻¹ * Aᴴ = A⁻¹ := by
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  have hA_ct_det : IsUnit Aᴴ.det := by
    rw [det_conjTranspose]
    exact hA_det.star
  rw [Matrix.mul_inv_rev Aᴴ A, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul Aᴴ hA_ct_det, Matrix.mul_one]

/-- Solving a nonsingular square linear system `A * X = B` is equivalent to the normal-equation
solution `X = (Aᴴ * A)⁻¹ * Aᴴ * B`. -/
theorem mul_eq_iff_eq_inv_conjTranspose_mul_self {A : Matrix n n 𝕜} (hA : IsUnit A)
    {k : Type*} (X : Matrix n k 𝕜) (B : Matrix n k 𝕜) :
    A * X = B ↔ X = (Aᴴ * A)⁻¹ * Aᴴ * B := by
  rw [inv_conjTranspose_mul_self_mul_conjTranspose hA]
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  constructor
  · rintro rfl
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul A hA_det, Matrix.one_mul]
  · rintro rfl
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA_det, Matrix.one_mul]

end NormalEquations

end Papers.arxiv_2212_02406
