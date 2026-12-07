module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Franz Achleitner, Anton Arnold, Volker
   Mehrmann, "Hypocoercivity and hypocontractivity concepts for linear dynamical systems",
   arXiv:2204.13033 (v3), https://arxiv.org/abs/2204.13033, DOI:
   https://doi.org/10.13001/ela.2023.7531. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13033.ContinuousTime
public import TauCeti.Analysis.Matrix.Sqrt
import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Analysis.InnerProductSpace.LyapunovForm.Hyperbolic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Continuous-Time Linear Transformations, Lyapunov Inequality, and Matrix Inversion
Invariance of stability, semi-dissipativity, accretivity, hypocoercivity, and hypocoercivity index
under conjugate transposition, unitary congruence, positive real scaling, and matrix inversion,
plus the continuous-time Lyapunov matrix inequality characterization and concrete `2 × 2` examples
from Subsection 2.1 of `arXiv:2204.13033v3`, proved under standard Lean axioms.
- **Source correspondence**: `\label{sec:trafo}`, `\eqref{stable0:P}`–`\eqref{ODE:hatB}`,
  `\label{lemma:Inversion}`.
- **Source discrepancies**: None. -/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2204_13033
open Matrix
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Topology MatrixOrder
/-! ### 1. Conjugate Transposition, Similarity, Unitary Congruence, and Scaling -/
section LinearTransformations
private lemma selfAdjointPart_conjTranspose {n : Type*} (B : Matrix n n ℂ) :
    (selfAdjointPart ℝ Bᴴ : Matrix n n ℂ) = (selfAdjointPart ℝ B : Matrix n n ℂ) := by
  rw [selfAdjointPart_eq_half_smul_add_conjTranspose,
    selfAdjointPart_eq_half_smul_add_conjTranspose, conjTranspose_conjTranspose, add_comm]
private lemma skewAdjointPart_conjTranspose {n : Type*} (B : Matrix n n ℂ) :
    (skewAdjointPart ℝ Bᴴ : Matrix n n ℂ) = -(skewAdjointPart ℝ B : Matrix n n ℂ) := by
  rw [skewAdjointPart_eq_half_smul_sub_conjTranspose,
    skewAdjointPart_eq_half_smul_sub_conjTranspose, conjTranspose_conjTranspose, ← neg_sub,
    smul_neg]
private lemma selfAdjointPart_real_smul {n : Type*} (t : ℝ) (B : Matrix n n ℂ) :
    (selfAdjointPart ℝ (t • B) : Matrix n n ℂ) = t • (selfAdjointPart ℝ B : Matrix n n ℂ) := by
  rw [selfAdjointPart_eq_half_smul_add_conjTranspose,
    selfAdjointPart_eq_half_smul_add_conjTranspose, conjTranspose_smul, star_trivial, ← smul_add,
    smul_comm]
private lemma selfAdjointPart_unitary_conj {n : Type*} [Fintype n] (U B : Matrix n n ℂ) :
    (selfAdjointPart ℝ (U * B * Uᴴ) : Matrix n n ℂ) =
      U * (selfAdjointPart ℝ B : Matrix n n ℂ) * Uᴴ := by
  rw [selfAdjointPart_eq_half_smul_add_conjTranspose,
    selfAdjointPart_eq_half_smul_add_conjTranspose]
  simp [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul]
private lemma skewAdjointPart_unitary_conj {n : Type*} [Fintype n] (U B : Matrix n n ℂ) :
    (skewAdjointPart ℝ (U * B * Uᴴ) : Matrix n n ℂ) =
      U * (skewAdjointPart ℝ B : Matrix n n ℂ) * Uᴴ := by
  rw [skewAdjointPart_eq_half_smul_sub_conjTranspose,
    skewAdjointPart_eq_half_smul_sub_conjTranspose]
  simp [conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul]
variable {n : Type*} [Fintype n] [DecidableEq n]
private lemma hypocoercivityGram_conjTranspose (B : Matrix n n ℂ) (m : ℕ) :
    hypocoercivityGram Bᴴ m = hypocoercivityGram B m := by
  rw [hypocoercivityGram_def, hypocoercivityGram_def, selfAdjointPart_conjTranspose,
    skewAdjointPart_conjTranspose, conjTranspose_neg]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hneg (M : Matrix n n ℂ) : (-M) ^ j = ((-1 : ℂ) ^ j) • M ^ j := by
    rw [← neg_one_smul ℂ M, smul_pow]
  rw [hneg, hneg, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    show (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 by rw [← mul_pow]; norm_num, one_smul]
/-- Invariance of accretivity, semi-dissipativity, hypocoercivity, stability, and index under
`B ↦ Bᴴ`. -/
theorem conjTranspose_invariance (B : Matrix n n ℂ) :
    (Bᴴ.IsAccretive ↔ B.IsAccretive) ∧ (IsSemiDissipative Bᴴ ↔ IsSemiDissipative B) ∧
      (IsHypocoercive Bᴴ ↔ IsHypocoercive B) ∧ (IsLyapunovStableODE Bᴴ ↔ IsLyapunovStableODE B) ∧
      hypocoercivityIndex Bᴴ = hypocoercivityIndex B := by
  have hnorm (M : Matrix n n ℂ) (s : ℝ) :
      ‖NormedSpace.exp (s • Mᴴ)‖ = ‖NormedSpace.exp (s • M)‖ := by
    rw [show s • Mᴴ = (s • M)ᴴ by rw [conjTranspose_smul, star_trivial], Matrix.exp_conjTranspose,
      ← star_eq_conjTranspose, norm_star]
  refine ⟨by rw [isAccretive_iff_posSemidef_selfAdjointPart,
      isAccretive_iff_posSemidef_selfAdjointPart, selfAdjointPart_conjTranspose],
    by rw [isSemiDissipative_iff, isSemiDissipative_iff, selfAdjointPart_conjTranspose], ?_,
    by simp_rw [isLyapunovStableODE_iff_exists_norm_exp_le, hnorm],
    by simp_rw [hypocoercivityIndex_def, hypocoercivityGram_conjTranspose]⟩
  rw [isHypocoercive_iff, isHypocoercive_iff, ← star_eq_conjTranspose, spectrum.map_star]
  exact ⟨fun h μ hμ ↦ by simpa using h (star μ) (Set.mem_star.mpr (by simpa using hμ)),
    fun h μ hμ ↦ by simpa using h (star μ) (Set.mem_star.mp hμ)⟩
private lemma spectrum_conj_of_isUnit {S : Matrix n n ℂ} (hS : IsUnit S) (B : Matrix n n ℂ) :
    spectrum ℂ (S * B * S⁻¹) = spectrum ℂ B := by
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  ext μ; simp only [spectrum.mem_iff, not_iff_not, Algebra.algebraMap_eq_smul_one]
  rw [← show S * (μ • (1 : Matrix n n ℂ) - B) * S⁻¹ = μ • (1 : Matrix n n ℂ) - S * B * S⁻¹ by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      mul_nonsing_inv S hdet], IsUnit.mul_iff, IsUnit.mul_iff]
  exact ⟨fun h ↦ h.1.2, fun h ↦ ⟨⟨hS, h⟩, Matrix.isUnit_nonsing_inv_iff.mpr hS⟩⟩
/-- Similarity transformation `S * B * S⁻¹` by invertible `S` preserves `IsHypocoercive`. -/
theorem isHypocoercive_conj_iff {S : Matrix n n ℂ} (hS : IsUnit S) {B : Matrix n n ℂ} :
    IsHypocoercive (S * B * S⁻¹) ↔ IsHypocoercive B := by
  rw [isHypocoercive_iff, isHypocoercive_iff, spectrum_conj_of_isUnit hS]
/-- Similarity transformation `S * Ac * S⁻¹` by invertible `S` preserves ODE Lyapunov stability. -/
theorem isLyapunovStableODE_conj_iff {S : Matrix n n ℂ} (hS : IsUnit S) {Ac : Matrix n n ℂ} :
    IsLyapunovStableODE (S * Ac * S⁻¹) ↔ IsLyapunovStableODE Ac := by
  let : NormedAlgebra ℝ (Matrix n n ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix n n ℂ) := TauCeti.normedAlgebraRatOfReal
  have hdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hfwd {M P : Matrix n n ℂ} (hP : IsUnit P) (hM : IsLyapunovStableODE M) :
      IsLyapunovStableODE (P * M * P⁻¹) := by
    obtain ⟨C, hC⟩ := isLyapunovStableODE_iff_exists_norm_exp_le.mp hM
    refine isLyapunovStableODE_iff_exists_norm_exp_le.mpr ⟨‖P‖ * max C 0 * ‖P⁻¹‖, fun t ht ↦ ?_⟩
    rw [show t • (P * M * P⁻¹) = P * (t • M) * P⁻¹ by rw [Matrix.mul_smul, Matrix.smul_mul],
      Matrix.exp_conj P (t • M) hP]
    exact ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
      (norm_nonneg _))).trans (by gcongr; exact (hC t ht).trans (le_max_left C 0))
  refine ⟨fun h ↦ ?_, hfwd hS⟩; have hback := hfwd (Matrix.isUnit_nonsing_inv_iff.mpr hS) h
  rwa [nonsing_inv_nonsing_inv S hdet, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    nonsing_inv_mul S hdet, Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul S hdet,
    Matrix.mul_one] at hback
private lemma unitary_mul_and_isUnit {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) :
    U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ IsUnit U ∧ U⁻¹ = Uᴴ := by
  have h1 : U * Uᴴ = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU
  have h2 : Uᴴ * U = 1 := by simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff'.mp hU
  exact ⟨h1, h2, ⟨⟨U, Uᴴ, h1, h2⟩, rfl⟩, Matrix.inv_eq_right_inv h1⟩
private lemma unitary_conj_mul {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (X Y : Matrix n n ℂ) : (U * X * Uᴴ) * (U * Y * Uᴴ) = U * (X * Y) * Uᴴ := by
  calc (U * X * Uᴴ) * (U * Y * Uᴴ) = U * (X * (Uᴴ * U) * Y) * Uᴴ := by simp only [Matrix.mul_assoc]
    _ = U * (X * Y) * Uᴴ := by rw [(unitary_mul_and_isUnit hU).2.1, Matrix.mul_one]
private lemma unitary_conj_pow {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (M : Matrix n n ℂ) : ∀ j : ℕ, (U * M * Uᴴ) ^ j = U * M ^ j * Uᴴ
  | 0 => by simpa using (unitary_mul_and_isUnit hU).1.symm
  | j + 1 => by rw [pow_succ, unitary_conj_pow hU M j, unitary_conj_mul hU, ← pow_succ]
private lemma hypocoercivityGram_unitary_conj {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ)
    (B : Matrix n n ℂ) (m : ℕ) :
    hypocoercivityGram (U * B * Uᴴ) m = U * hypocoercivityGram B m * Uᴴ := by
  let BS := (skewAdjointPart ℝ B : Matrix n n ℂ); let BH := (selfAdjointPart ℝ B : Matrix n n ℂ)
  have hconj : (U * BS * Uᴴ)ᴴ = U * BSᴴ * Uᴴ := by simp [conjTranspose_mul, Matrix.mul_assoc]
  rw [hypocoercivityGram_def, hypocoercivityGram_def, selfAdjointPart_unitary_conj,
    skewAdjointPart_unitary_conj]
  change ∑ j ∈ Finset.range (m + 1), (U * BS * Uᴴ) ^ j * (U * BH * Uᴴ) * ((U * BS * Uᴴ)ᴴ) ^ j =
    U * (∑ j ∈ Finset.range (m + 1), BS ^ j * BH * (BSᴴ) ^ j) * Uᴴ
  rw [hconj, Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [unitary_conj_pow hU, unitary_conj_pow hU, unitary_conj_mul hU, unitary_conj_mul hU]
/-- Invariance of accretivity, semi-dissipativity, hypocoercivity, stability, and index under
unitary congruence `B ↦ U * B * Uᴴ`. -/
theorem unitary_conj_invariance {U : Matrix n n ℂ} (hU : U ∈ unitaryGroup n ℂ) (B : Matrix n n ℂ) :
    ((U * B * Uᴴ).IsAccretive ↔ B.IsAccretive) ∧
      (IsSemiDissipative (U * B * Uᴴ) ↔ IsSemiDissipative B) ∧
      (IsHypocoercive (U * B * Uᴴ) ↔ IsHypocoercive B) ∧
      (IsLyapunovStableODE (U * B * Uᴴ) ↔ IsLyapunovStableODE B) ∧
      hypocoercivityIndex (U * B * Uᴴ) = hypocoercivityIndex B := by
  obtain ⟨_, _, hUu, hUinv⟩ := unitary_mul_and_isUnit hU
  have hacc (M : Matrix n n ℂ) : (U * M * Uᴴ).IsAccretive ↔ M.IsAccretive := by
    rw [isAccretive_iff_posSemidef_selfAdjointPart, isAccretive_iff_posSemidef_selfAdjointPart,
      selfAdjointPart_unitary_conj, ← star_eq_conjTranspose,
      hUu.posSemidef_star_right_conjugate_iff]
  have hpd (m : ℕ) :
      (hypocoercivityGram (U * B * Uᴴ) m).PosDef ↔ (hypocoercivityGram B m).PosDef := by
    rw [hypocoercivityGram_unitary_conj hU, ← star_eq_conjTranspose,
      hUu.posDef_star_right_conjugate_iff]
  exact ⟨hacc B, by rw [isSemiDissipative_iff_neg_isAccretive,
      isSemiDissipative_iff_neg_isAccretive, show -(U * B * Uᴴ) = U * (-B) * Uᴴ by simp, hacc (-B)],
    by rw [← hUinv, isHypocoercive_conj_iff hUu], by rw [← hUinv, isLyapunovStableODE_conj_iff hUu],
    by simp_rw [hypocoercivityIndex_def, hpd]⟩
/-- Invariance of accretivity, semi-dissipativity, hypocoercivity, stability, and (for accretive
`B`) hypocoercivity index under positive scaling `B ↦ t • B`. -/
theorem pos_smul_invariance {t : ℝ} (ht : 0 < t) (B : Matrix n n ℂ) :
    ((t • B).IsAccretive ↔ B.IsAccretive) ∧ (IsSemiDissipative (t • B) ↔ IsSemiDissipative B) ∧
      (IsHypocoercive (t • B) ↔ IsHypocoercive B) ∧
      (IsLyapunovStableODE (t • B) ↔ IsLyapunovStableODE B) ∧
      (B.IsAccretive → hypocoercivityIndex (t • B) = hypocoercivityIndex B) := by
  have hacc (M : Matrix n n ℂ) : (t • M).IsAccretive ↔ M.IsAccretive := by
    rw [isAccretive_iff_posSemidef_selfAdjointPart, isAccretive_iff_posSemidef_selfAdjointPart,
      selfAdjointPart_real_smul]
    exact ⟨fun h ↦ by simpa [inv_smul_smul₀ ht.ne'] using h.smul (inv_pos.mpr ht).le,
      fun h ↦ h.smul ht.le⟩
  have hsmul_stab {r : ℝ} (hr : 0 < r) {M : Matrix n n ℂ} (hM : IsLyapunovStableODE M) :
      IsLyapunovStableODE (r • M) := by
    obtain ⟨C, hC⟩ := isLyapunovStableODE_iff_exists_norm_exp_le.mp hM
    exact isLyapunovStableODE_iff_exists_norm_exp_le.mpr
      ⟨C, fun s hs ↦ by rw [smul_smul]; exact hC (s * r) (mul_nonneg hs hr.le)⟩
  let u : ℂˣ := Units.mk0 (t : ℂ) (Complex.ofReal_ne_zero.mpr ht.ne')
  have hsmul : t • B = u • B := by rw [Units.smul_def, RCLike.real_smul_eq_coe_smul (K := ℂ)]; rfl
  refine ⟨hacc B, by rw [isSemiDissipative_iff_neg_isAccretive,
      isSemiDissipative_iff_neg_isAccretive, ← smul_neg, hacc (-B)], ?_,
    ⟨fun h ↦ by simpa [inv_smul_smul₀ ht.ne'] using hsmul_stab (inv_pos.mpr ht) h, hsmul_stab ht⟩,
    fun hB ↦ ?_⟩
  · rw [isHypocoercive_iff, isHypocoercive_iff, hsmul, spectrum.unit_smul_eq_smul B u]
    refine ⟨fun h ν hν ↦ ?_, fun h μ ⟨ν, hν, hμ⟩ ↦ ?_⟩
    · have hu := h (u • ν) ⟨ν, hν, rfl⟩
      rw [Units.smul_def, smul_eq_mul, show (u : ℂ) = (t : ℂ) from rfl, Complex.re_ofReal_mul] at hu
      exact (mul_pos_iff_of_pos_left ht).mp hu
    · subst hμ; change 0 < (u • ν).re
      rw [Units.smul_def, smul_eq_mul, show (u : ℂ) = (t : ℂ) from rfl, Complex.re_ofReal_mul]
      exact mul_pos ht (h ν hν)
  · have hpd (m : ℕ) : (hypocoercivityGram (t • B) m).PosDef ↔ (hypocoercivityGram B m).PosDef := by
      rw [posDef_hypocoercivityGram_iff_forall_pow ((hacc B).mpr hB),
        posDef_hypocoercivityGram_iff_forall_pow hB]
      have hpow (j : ℕ) (v : n → ℂ) :
          (selfAdjointPart ℝ (t • B) : Matrix n n ℂ) *ᵥ (((t • B) ^ j) *ᵥ v) = 0 ↔
            (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ ((B ^ j) *ᵥ v) = 0 := by
        rw [selfAdjointPart_real_smul,
          RCLike.real_smul_eq_coe_smul (K := ℂ) t (selfAdjointPart ℝ B : Matrix n n ℂ),
          RCLike.real_smul_eq_coe_smul (K := ℂ) t B, smul_pow, smul_mulVec, smul_mulVec,
          mulVec_smul, smul_smul, ← pow_succ', smul_eq_zero]
        exact ⟨fun h ↦ h.resolve_left (pow_ne_zero (j + 1) (by simpa using ht.ne')), Or.inr⟩
      simp_rw [hpow]
    simp_rw [hypocoercivityIndex_def, hpd]
end LinearTransformations
/-! ### 2. Continuous-Time Lyapunov Matrix Inequality Characterization -/
section LyapunovInequality
open Module.End
variable {n : Type*} [Fintype n] [DecidableEq n]
private lemma cfcSqrt_inv_props {P : Matrix n n ℂ} (hP : P.PosDef) :
    IsUnit (CFC.sqrt P).det ∧ IsUnit ((CFC.sqrt P)⁻¹ : Matrix n n ℂ) ∧
      star ((CFC.sqrt P)⁻¹ : Matrix n n ℂ) = (CFC.sqrt P)⁻¹ := by
  have hu := hP.isStrictlyPositive.isUnit_cfcSqrt P
  have hherm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mp hu, Matrix.isUnit_nonsing_inv_iff.mpr hu,
    by rw [star_eq_conjTranspose, conjTranspose_nonsing_inv, hherm.eq]⟩
/-- Congruence identity between `CFC.sqrt P * B * (CFC.sqrt P)⁻¹ + (...)ᴴ` and `Bᴴ * P + P * B`. -/
theorem add_conjTranspose_sqrt_mul_mul_inv_sqrt {P : Matrix n n ℂ} (hP : P.PosDef)
    (B : Matrix n n ℂ) : CFC.sqrt P * B * (CFC.sqrt P)⁻¹ + (CFC.sqrt P * B * (CFC.sqrt P)⁻¹)ᴴ =
      (CFC.sqrt P)⁻¹ * (Bᴴ * P + P * B) * (CFC.sqrt P)⁻¹ := by
  obtain ⟨hdet, _, hinv_star⟩ := cfcSqrt_inv_props hP
  have hsqrt_herm := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)).isHermitian
  have hsq := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg; let R := CFC.sqrt P
  have hconj : (R * B * R⁻¹)ᴴ = R⁻¹ * Bᴴ * R := by
    rw [conjTranspose_mul, conjTranspose_mul, ← star_eq_conjTranspose R⁻¹, hinv_star, hsqrt_herm.eq,
      Matrix.mul_assoc]
  have h1 : R⁻¹ * (Bᴴ * (R * R)) * R⁻¹ = R⁻¹ * Bᴴ * R := by
    rw [show R⁻¹ * (Bᴴ * (R * R)) * R⁻¹ = R⁻¹ * Bᴴ * R * (R * R⁻¹) by simp only [Matrix.mul_assoc],
      mul_nonsing_inv _ hdet, Matrix.mul_one]
  have h2 : R⁻¹ * (R * R * B) * R⁻¹ = R * B * R⁻¹ := by
    rw [show R⁻¹ * (R * R * B) * R⁻¹ = (R⁻¹ * R) * R * B * R⁻¹ by simp only [Matrix.mul_assoc],
      nonsing_inv_mul _ hdet, Matrix.one_mul]
  change R * B * R⁻¹ + (R * B * R⁻¹)ᴴ = R⁻¹ * (Bᴴ * P + P * B) * R⁻¹
  rw [hconj, show Bᴴ * P + P * B = Bᴴ * (R * R) + R * R * B by rw [hsq], Matrix.mul_add,
    Matrix.add_mul, h1, h2, add_comm]
/-- `(CFC.sqrt P * B * (CFC.sqrt P)⁻¹).IsAccretive` iff `(Bᴴ * P + P * B).PosSemidef`. -/
theorem isAccretive_sqrt_mul_mul_inv_sqrt_iff {P B : Matrix n n ℂ} (hP : P.PosDef) :
    (CFC.sqrt P * B * (CFC.sqrt P)⁻¹).IsAccretive ↔ (Bᴴ * P + P * B).PosSemidef := by
  obtain ⟨_, hinv_unit, hinv_star⟩ := cfcSqrt_inv_props hP
  rw [isAccretive_iff_posSemidef_add_conjTranspose, add_conjTranspose_sqrt_mul_mul_inv_sqrt hP B]
  nth_rewrite 1 [← hinv_star]; exact hinv_unit.posSemidef_star_left_conjugate_iff
/-- `(CFC.sqrt P * B * (CFC.sqrt P)⁻¹).IsStrictlyAccretive` iff `(Bᴴ * P + P * B).PosDef`. -/
theorem isStrictlyAccretive_sqrt_mul_mul_inv_sqrt_iff {P B : Matrix n n ℂ} (hP : P.PosDef) :
    (CFC.sqrt P * B * (CFC.sqrt P)⁻¹).IsStrictlyAccretive ↔ (Bᴴ * P + P * B).PosDef := by
  obtain ⟨_, hinv_unit, hinv_star⟩ := cfcSqrt_inv_props hP
  rw [isStrictlyAccretive_iff_posDef_add_conjTranspose,
    add_conjTranspose_sqrt_mul_mul_inv_sqrt hP B]
  nth_rewrite 1 [← hinv_star]; exact hinv_unit.posDef_star_left_conjugate_iff
/-- Change of basis `y(t) = P^{1/2} x(t)` between solutions of `x' = -B x` and `y' = -hatB y`. -/
theorem isLinearODESolution_neg_iff_sqrt {P : Matrix n n ℂ} (hP : P.PosDef) (B : Matrix n n ℂ)
    (x : ℝ → EuclideanSpace ℂ n) :
    IsLinearODESolution (-B) x ↔ IsLinearODESolution (-(CFC.sqrt P * B * (CFC.sqrt P)⁻¹))
      (fun t ↦ toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt P) (x t)) := by
  obtain ⟨hsqrt_det, _, _⟩ := cfcSqrt_inv_props hP
  let R := (toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt P)).restrictScalars ℝ
  let Rinv := (toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt P)⁻¹).restrictScalars ℝ
  refine ⟨fun hx t ht ↦ ?_, fun hy t ht ↦ ?_⟩
  · refine (HasFDerivAt.comp_hasDerivWithinAt t R.hasFDerivAt (hx t ht)).congr_deriv ?_
    apply WithLp.ofLp_injective 2
    simp [R, mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hsqrt_det]
  · have hback := HasFDerivAt.comp_hasDerivWithinAt t Rinv.hasFDerivAt (hy t ht)
    have hfun : (Rinv ∘ fun s ↦ toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt P) (x s)) = x := by
      ext s i; have h : ((CFC.sqrt P)⁻¹ * CFC.sqrt P) *ᵥ (x s).ofLp = (x s).ofLp := by
        rw [nonsing_inv_mul _ hsqrt_det, one_mulVec]
      exact congrFun (by simpa [Rinv, mulVec_mulVec] using h) i
    rw [hfun] at hback; refine hback.congr_deriv ?_; apply WithLp.ofLp_injective 2
    have hmat : (CFC.sqrt P)⁻¹ * (CFC.sqrt P * (B * ((CFC.sqrt P)⁻¹ * CFC.sqrt P))) = B := by
      rw [nonsing_inv_mul _ hsqrt_det, Matrix.mul_one, ← Matrix.mul_assoc,
        nonsing_inv_mul _ hsqrt_det, Matrix.one_mul]
    simpa [Rinv, mulVec_mulVec, Matrix.mul_assoc] using congrArg (· *ᵥ (x t).ofLp) hmat
private lemma exists_posDef_lyapunov_posDef_of_isHypocoercive {C : Matrix n n ℂ}
    (hC : IsHypocoercive C) : ∃ Q : Matrix n n ℂ, Q.PosDef ∧ (Cᴴ * Q + Q * C).PosDef := by
  let A : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := toEuclideanCLM (𝕜 := ℂ) C
  have hA_eig : ∀ μ : ℂ, HasEigenvalue (A : Module.End ℂ (EuclideanSpace ℂ n)) μ → μ.re ≠ 0 :=
    fun μ hμ ↦ by
      obtain ⟨u, hu⟩ := hμ.exists_hasEigenvector; have hAu := mem_eigenspace_iff.mp hu.1
      exact (hC μ (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨u.ofLp,
        fun h0 ↦ hu.2 (WithLp.ofLp_injective 2 h0),
        by simpa [A] using congrArg (WithLp.ofLp (p := 2)) hAu⟩)).ne'
  obtain ⟨S, hS, c, hc, hcS⟩ :=
    ContinuousLinearMap.exists_isSymmetric_forall_mul_norm_sq_le_re_inner_of_re_ne_zero A hA_eig
  set Q : Matrix n n ℂ := (toEuclideanCLM (n := n) (𝕜 := ℂ)).symm S
  have hQS : toEuclideanCLM (𝕜 := ℂ) Q = S := StarAlgEquiv.apply_symm_apply _ S
  have hQlin : Q.toEuclideanLin = S := by rw [← coe_toEuclideanCLM_eq_toEuclideanLin, hQS]
  have hQH : Q.IsHermitian := isSymmetric_toEuclideanLin_iff.mp (hQlin ▸ hS)
  have hQC_sa : (Q * C).IsStrictlyAccretive := isStrictlyAccretive_iff.mpr fun v hv ↦ by
    have h1 : ⟪v, (Q * C).toEuclideanLin v⟫_ℂ = star ⟪S (A v), v⟫_ℂ := by
      rw [← toEuclideanCLM_apply, map_mul, mul_apply_eq_comp, hQS, ← inner_conj_symm]; rfl
    have hv_pos := sq_pos_of_pos (norm_pos_iff.mpr hv)
    rw [h1, RCLike.re_to_complex, Complex.star_def, Complex.conj_re]; nlinarith [hcS v]
  have hLyap_pd : (Cᴴ * Q + Q * C).PosDef := by
    have h := isStrictlyAccretive_iff_posDef_add_conjTranspose.mp hQC_sa
    rwa [conjTranspose_mul, hQH.eq, add_comm] at h
  have hasym : IsAsymptoticallyStableODE (-C) := isAsymptoticallyStableODE_iff_isNegHypocoercive.mpr
    ((isNegHypocoercive_iff_neg_isHypocoercive (Ac := -C)).mpr (by simpa using hC))
  have hQ_acc : Q.IsAccretive := isAccretive_iff.mpr fun v₀ ↦ by
    let x := fun t : ℝ ↦ toEuclideanCLM (𝕜 := ℂ) (NormedSpace.exp (t • (-C))) v₀
    let g := fun t : ℝ ↦ (⟪S (x t), x t⟫_ℂ).re
    have hg_deriv (t : ℝ) : HasDerivAt g (-2 * (⟪S (A (x t)), x t⟫_ℂ).re) t := by
      have hx : HasDerivAt x (-A (x t)) t := by
        simpa [A, x, map_neg] using hasDerivAt_exp_smul_toEuclideanCLM (-C) v₀ t
      have hSx := HasFDerivAt.comp_hasDerivAt t (S.restrictScalars ℝ).hasFDerivAt hx
      refine (HasFDerivAt.comp_hasDerivAt t Complex.reCLM.hasFDerivAt
        (hSx.inner ℂ hx)).congr_deriv ?_
      simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars',
        Complex.reCLM_apply, inner_neg_right, map_neg, inner_neg_left]
      rw [hS.apply_clm (x t) (A (x t)), ← inner_conj_symm (S (A (x t))) (x t)]
      simp only [Complex.add_re, Complex.neg_re, Complex.conj_re]; ring
    have hg_anti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg_deriv t).hasDerivWithinAt)
      (fun t _ ↦ by nlinarith [hcS (x t), sq_nonneg ‖x t‖])
    have hg_cont : Continuous fun w : EuclideanSpace ℂ n ↦ (⟪S w, w⟫_ℂ).re :=
      Complex.continuous_re.comp (S.continuous.inner continuous_id)
    have hg_lim : Filter.Tendsto g Filter.atTop (nhds 0) :=
      (show (⟪S (0 : EuclideanSpace ℂ n), 0⟫_ℂ).re = 0 by simp) ▸
        (hg_cont.tendsto 0).comp (hasym.2 x (isLinearODESolution_exp_smul (-C) v₀))
    have hg0 := le_of_tendsto hg_lim ((Filter.eventually_ge_atTop (0 : ℝ)).mono
      fun t ht ↦ hg_anti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht)
    change 0 ≤ (⟪v₀, Q.toEuclideanLin v₀⟫_ℂ).re; rw [hQlin, ← hS v₀ v₀]; simpa [g, x] using hg0
  have hQ_psd : Q.PosSemidef := (isSelfAdjoint_iff.mpr hQH).coe_selfAdjointPart_apply ℝ ▸
    isAccretive_iff_posSemidef_selfAdjointPart.mp hQ_acc
  refine ⟨Q, hQ_psd.posDef_iff_mulVec_injective.mpr fun w₁ w₂ hw ↦ ?_, hLyap_pd⟩
  let v₀ : EuclideanSpace ℂ n := WithLp.toLp 2 (w₁ - w₂)
  have hSv : S v₀ = 0 := by rw [← hQS]; apply WithLp.ofLp_injective 2; simp [v₀, hw]
  have hle := hcS v₀; rw [hS.apply_clm, hSv, inner_zero_right, Complex.zero_re] at hle
  have hsq0 := le_antisymm (nonpos_of_mul_nonpos_right hle hc) (sq_nonneg ‖v₀‖)
  exact sub_eq_zero.mp (congrArg (WithLp.ofLp (p := 2)) (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)))
/-- `IsLyapunovStableODE (-B)` holds iff `∃ P, P.PosDef ∧ (Bᴴ * P + P * B).PosSemidef`. -/
theorem isLyapunovStableODE_neg_iff_exists_posDef_lyapunov_nonneg {B : Matrix n n ℂ} :
    IsLyapunovStableODE (-B) ↔ ∃ P : Matrix n n ℂ, P.PosDef ∧ (Bᴴ * P + P * B).PosSemidef := by
  classical
  refine ⟨fun hStab ↦ ?_, fun ⟨P, hP, hLyap⟩ ↦ ?_⟩
  · rcases isEmpty_or_nonempty n with hn | hn
    · exact ⟨1, PosDef.one,
        Subsingleton.elim (Bᴴ * (1 : Matrix n n ℂ) + (1 : Matrix n n ℂ) * B) 0 ▸ PosSemidef.zero⟩
    · obtain ⟨hre_neg, hsemi_neg⟩ := isLyapunovStableODE_iff_re_nonpos_and_semisimple.mp hStab
      have hneg_spec {μ : ℂ} (hμ : μ ∈ spectrum ℂ B) : -μ ∈ spectrum ℂ (-B) := by
        rw [← spectrum.neg_eq]; exact Set.mem_neg.mpr (by simpa using hμ)
      have hre_B : ∀ μ ∈ spectrum ℂ B, 0 ≤ μ.re := fun μ hμ ↦ by
        linarith [hre_neg (-μ) (hneg_spec hμ), Complex.neg_re μ]
      have hsemi_B : ∀ μ ∈ spectrum ℂ B, μ.re = 0 →
          LinearMap.ker (((B - μ • (1 : Matrix n n ℂ)) ^ 2).mulVecLin) =
            LinearMap.ker ((B - μ • (1 : Matrix n n ℂ)).mulVecLin) := fun μ hμ hμ0 ↦ by
        have h := hsemi_neg (-μ) (hneg_spec hμ) (by simp [hμ0])
        rw [show -B - (-μ) • (1 : Matrix n n ℂ) = -(B - μ • (1 : Matrix n n ℂ)) by
          rw [neg_smul, sub_neg_eq_add]; abel, neg_sq] at h
        rw [h]; ext v; simp only [LinearMap.mem_ker, coe_mulVecLin, neg_mulVec, neg_eq_zero]
      let f : Module.End ℂ (n → ℂ) := Matrix.toLin' B; have hf := iSup_maxGenEigenspace_eq_top f
      let evSet : Finset ℂ := (finite_hasEigenvalue f).toFinset
      let E : ℂ → Matrix n n ℂ := fun μ ↦
        LinearMap.toMatrix' (PaperLib.Module.End.spectralProj f hf μ)
      have hE_idem (μ) : E μ * E μ = E μ := by
        rw [← LinearMap.toMatrix'_mul, PaperLib.Module.End.spectralProj_mul_self]
      have hE_orth {μ ν : ℂ} (hne : μ ≠ ν) : E μ * E ν = 0 := by
        rw [← LinearMap.toMatrix'_mul,
          PaperLib.Module.End.spectralProj_mul_spectralProj_of_ne f hf hne, map_zero]
      have hB_E (μ : ℂ) : B * E μ = E μ * B := by
        have hm := congrArg LinearMap.toMatrix'
          (PaperLib.Module.End.commute_self_spectralProj f hf μ).eq
        rwa [LinearMap.toMatrix'_mul, LinearMap.toMatrix'_mul, LinearMap.toMatrix'_toLin'] at hm
      have hE_sum : ∑ μ ∈ evSet, E μ = 1 := by
        rw [← map_sum, PaperLib.Module.End.sum_spectralProj f hf, LinearMap.toMatrix'_one]
      let S0 := evSet.filter fun μ ↦ μ.re = 0; let Spos := evSet.filter fun μ ↦ μ.re ≠ 0
      have hsplit_sum : (∑ μ ∈ S0, E μ) + (∑ μ ∈ Spos, E μ) = 1 :=
        (Finset.sum_filter_add_sum_filter_not evSet (fun μ ↦ μ.re = 0) E).trans hE_sum
      set Ppos : Matrix n n ℂ := ∑ μ ∈ Spos, E μ
      have hB_Ppos : B * Ppos = Ppos * B := by simp only [Ppos, Finset.mul_sum, Finset.sum_mul, *]
      have hPpos_E_pos {μ : ℂ} (hμ : μ ∈ Spos) : Ppos * E μ = E μ := by
        rw [Finset.sum_mul, Finset.sum_eq_single_of_mem μ hμ (fun _ _ hne ↦ hE_orth hne), hE_idem]
      have hPpos_E_zero {μ : ℂ} (hμ : μ ∈ S0) : Ppos * E μ = 0 := by
        rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun ν hν ↦ hE_orth fun hne ↦
          (Finset.mem_filter.mp hν).2 (hne ▸ (Finset.mem_filter.mp hμ).2)
      have hPpos_idem : Ppos * Ppos = Ppos := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ hμ ↦ hPpos_E_pos hμ
      have hE_comm_Ppos (μ : ℂ) : E μ * Ppos = Ppos * E μ := by
        simp only [Ppos, Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun ν _ ↦
          if hne : μ = ν then hne ▸ rfl else by rw [hE_orth hne, hE_orth (Ne.symm hne)]
      have hS0_eig {μ : ℂ} (hμ : μ ∈ S0) : E μ * B = μ • E μ := by
        obtain ⟨w, hw⟩ := ((finite_hasEigenvalue f).mem_toFinset.mp
          (Finset.mem_filter.mp hμ).1).exists_hasEigenvector
        have hμ_spec : μ ∈ spectrum ℂ B := mem_spectrum_iff_exists_mulVec_eq_smul.mpr
          ⟨w, hw.2, by simpa [f] using mem_eigenspace_iff.mp hw.1⟩
        rw [← hB_E]; apply Matrix.ext_of_mulVec_single; intro j; rw [← mulVec_mulVec, smul_mulVec]
        have hmem : E μ *ᵥ Pi.single j 1 ∈ f.maxGenEigenspace μ := by
          rw [LinearMap.toMatrix'_mulVec]
          exact PaperLib.Module.End.spectralProj_apply_mem_maxGenEigenspace f hf μ _
        have hker1 := pow_mulVec_eq_zero_of_ker_sq_eq_ker
          (hsemi_B μ hμ_spec (Finset.mem_filter.mp hμ).2) (Fintype.card n) Fintype.card_pos _
          ((mem_maxGenEigenspace_mulVecLin_iff (Ac := B)).mp hmem)
        rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hker1
      let P0 : Matrix n n ℂ := ∑ μ ∈ S0, (E μ)ᴴ * E μ
      have hP0_lyap : Bᴴ * P0 + P0 * B = 0 := by
        simp only [P0, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun μ hμ ↦ ?_
        have h1 : Bᴴ * ((E μ)ᴴ * E μ) = star μ • ((E μ)ᴴ * E μ) := by
          rw [← Matrix.mul_assoc, ← conjTranspose_mul, hS0_eig hμ, conjTranspose_smul,
            Matrix.smul_mul]
        rw [h1, show (E μ)ᴴ * E μ * B = μ • ((E μ)ᴴ * E μ) by
          rw [Matrix.mul_assoc, hS0_eig hμ, Matrix.mul_smul], ← add_smul,
          show star μ + μ = 0 by apply Complex.ext <;> simp [(Finset.mem_filter.mp hμ).2],
          zero_smul]
      let Cpos : Matrix n n ℂ := B * Ppos + (1 - Ppos)
      have hCpos_hc : IsHypocoercive Cpos := fun lam hlam ↦ by
        obtain ⟨v, hv_ne, hCv⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hlam
        obtain ⟨μ, hμ_ev, hw_ne⟩ : ∃ μ ∈ evSet, E μ *ᵥ v ≠ 0 := by
          by_contra h_all; push Not at h_all
          exact hv_ne (by rw [← one_mulVec v, ← hE_sum, sum_mulVec, Finset.sum_eq_zero h_all])
        set w : n → ℂ := E μ *ᵥ v; have hEC : E μ * Cpos = Cpos * E μ := by
          rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, ← hB_E μ, Matrix.mul_assoc,
            hE_comm_Ppos μ, Matrix.mul_assoc, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
            Matrix.one_mul, hE_comm_Ppos μ]
        have hCw : Cpos *ᵥ w = lam • w := by
          rw [mulVec_mulVec, ← hEC, ← mulVec_mulVec, hCv, mulVec_smul]
        by_cases hμ0 : μ.re = 0
        · have hCE : Cpos * E μ = E μ := by
            simp [Cpos, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc,
              hPpos_E_zero (Finset.mem_filter.mpr ⟨hμ_ev, hμ0⟩)]
          rw [show Cpos *ᵥ w = w by rw [mulVec_mulVec, hCE]] at hCw
          have h0 : (1 - lam) • w = 0 := by rw [sub_smul, one_smul, ← hCw, sub_self]
          rw [(sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hw_ne)).symm]; norm_num
        · have hCE : Cpos * E μ = B * E μ := by
            simp [Cpos, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc,
              hPpos_E_pos (Finset.mem_filter.mpr ⟨hμ_ev, hμ0⟩)]
          have hBw : B *ᵥ w = lam • w := by rw [mulVec_mulVec, ← hCE, ← mulVec_mulVec, hCw]
          have hw_lam : w ∈ f.maxGenEigenspace lam := eigenspace_le_maxGenEigenspace
            (mem_eigenspace_iff.mpr (by simpa [f] using hBw))
          have hw_mu : w ∈ f.maxGenEigenspace μ := by
            rw [show w = PaperLib.Module.End.spectralProj f hf μ v from
              LinearMap.toMatrix'_mulVec _ v]
            exact PaperLib.Module.End.spectralProj_apply_mem_maxGenEigenspace f hf μ v
          have hlam_eq : lam = μ := by_contra fun hne ↦ hw_ne
            ((PaperLib.Module.End.spectralProj_apply_of_mem hf hw_mu).symm.trans
              (PaperLib.Module.End.spectralProj_apply_eq_zero_of_mem_of_ne hf hne hw_lam))
          obtain ⟨u, hu⟩ := ((finite_hasEigenvalue f).mem_toFinset.mp hμ_ev).exists_hasEigenvector
          rw [hlam_eq]; exact lt_of_le_of_ne (hre_B μ (mem_spectrum_iff_exists_mulVec_eq_smul.mpr
            ⟨u, hu.2, by simpa [f] using mem_eigenspace_iff.mp hu.1⟩)) (Ne.symm hμ0)
      obtain ⟨Q, hQ_pd, hQ_lyap⟩ := exists_posDef_lyapunov_posDef_of_isHypocoercive hCpos_hc
      let P : Matrix n n ℂ := P0 + Pposᴴ * Q * Ppos
      have hP0_psd := posSemidef_sum S0 fun μ _ ↦ posSemidef_conjTranspose_mul_self (E μ)
      have hQ_conj_psd := hQ_pd.posSemidef.conjTranspose_mul_mul_same Ppos
      have hP_psd : P.PosSemidef := hP0_psd.add hQ_conj_psd
      have hP_pd : P.PosDef := PosDef.of_dotProduct_mulVec_pos hP_psd.isHermitian fun {v} hv ↦
        lt_of_le_of_ne (hP_psd.dotProduct_mulVec_nonneg v) fun hzero ↦ hv (by
          have h0 : star v ⬝ᵥ P0 *ᵥ v + star v ⬝ᵥ (Pposᴴ * Q * Ppos) *ᵥ v = 0 := by
            simpa [P, add_mulVec, dotProduct_add] using hzero.symm
          obtain ⟨h0_P0, h0_Q⟩ := (add_eq_zero_iff_of_nonneg (hP0_psd.dotProduct_mulVec_nonneg v)
            (hQ_conj_psd.dotProduct_mulVec_nonneg v)).mp h0
          rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
            vecMul_conjTranspose, star_star] at h0_Q
          have hPpos_v : Ppos *ᵥ v = 0 := by_contra fun hne ↦
            (hQ_pd.dotProduct_mulVec_pos hne).ne' h0_Q
          rw [sum_mulVec, dotProduct_sum] at h0_P0
          have hS0_v : ∀ μ ∈ S0, E μ *ᵥ v = 0 := fun μ hμ ↦ by
            have hμ0 := (Finset.sum_eq_zero_iff_of_nonneg fun ν _ ↦
              (posSemidef_conjTranspose_mul_self (E ν)).dotProduct_mulVec_nonneg v).mp h0_P0 μ hμ
            rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star] at hμ0
            exact dotProduct_star_self_eq_zero.mp hμ0
          rw [← one_mulVec v, ← hsplit_sum, add_mulVec, sum_mulVec, Finset.sum_eq_zero hS0_v,
            hPpos_v, add_zero])
      have hCP : Cpos * Ppos = Ppos * B := by
        calc Cpos * Ppos = B * (Ppos * Ppos) + (Ppos - Ppos * Ppos) := by
              simp only [Cpos, Matrix.add_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
          _ = Ppos * B := by rw [hPpos_idem, sub_self, add_zero, hB_Ppos]
      have hPC_conj : Bᴴ * Pposᴴ = Pposᴴ * Cposᴴ := by
        simpa [conjTranspose_mul] using congrArg conjTranspose hCP.symm
      have hLyap_P : Bᴴ * P + P * B = Pposᴴ * (Cposᴴ * Q + Q * Cpos) * Ppos := by
        calc Bᴴ * P + P * B
            = (Bᴴ * P0 + P0 * B) + ((Bᴴ * Pposᴴ) * Q * Ppos + Pposᴴ * Q * (Ppos * B)) := by
              simp only [P, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]; abel
          _ = Pposᴴ * (Cposᴴ * Q + Q * Cpos) * Ppos := by
              rw [hP0_lyap, zero_add, hPC_conj, ← hCP]
              simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
      exact ⟨P, hP_pd, hLyap_P ▸ hQ_lyap.posSemidef.conjTranspose_mul_mul_same Ppos⟩
  · have hacc := (isAccretive_sqrt_mul_mul_inv_sqrt_iff hP).mpr hLyap
    have hhat := (isSemiDissipative_iff_neg_isAccretive.mpr (by rwa [neg_neg])).isLyapunovStableODE
    rw [show -(CFC.sqrt P * B * (CFC.sqrt P)⁻¹) = CFC.sqrt P * (-B) * (CFC.sqrt P)⁻¹ by
      rw [Matrix.mul_neg, Matrix.neg_mul]] at hhat
    exact (isLyapunovStableODE_conj_iff (hP.isStrictlyPositive.isUnit_cfcSqrt P)).mp hhat
end LyapunovInequality
/-! ### 3. Concrete Similarity and Non-Unitary Congruence Examples -/
section TransformationExamples
private lemma hypocoercivityIndex_eq_one_fin_two {B : Matrix (Fin 2) (Fin 2) ℂ}
    (hB : B.IsAccretive) (hHC : IsHypocoercive B) {v : Fin 2 → ℂ} (hv : v ≠ 0)
    (hker : (selfAdjointPart ℝ B : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v = 0) :
    hypocoercivityIndex B = 1 := by
  have hnot_sa : ¬ B.IsStrictlyAccretive := fun hsa ↦ by
    have hpos := (posDef_iff_dotProduct_mulVec.mp
      (isStrictlyAccretive_iff_posDef_selfAdjointPart.mp hsa)).2 hv
    rw [hker, dotProduct_zero] at hpos; exact lt_irrefl 0 hpos
  have hne0 := (isStrictlyAccretive_iff_hypocoercivityIndex_eq_zero hB hHC).not.mp hnot_sa
  have hcard := hypocoercivityIndex_le_finrank_ker hB
  have hle := hcard.1.trans (by simpa using hcard.2 inferInstance hHC); omega
private lemma spectrum_fin_two_eq {M : Matrix (Fin 2) (Fin 2) ℂ} {r₁ r₂ : ℂ}
    (hsum : r₁ + r₂ = M 0 0 + M 1 1) (hprod : r₁ * r₂ = M 0 0 * M 1 1 - M 0 1 * M 1 0) :
    spectrum ℂ M = {r₁, r₂} := by
  ext μ; rw [mem_spectrum_fin_two_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    show (μ - M 0 0) * (μ - M 1 1) - M 0 1 * M 1 0 = (μ - r₁) * (μ - r₂) by
      linear_combination μ * hsum - hprod, mul_eq_zero, sub_eq_zero, sub_eq_zero]
private lemma posDef_symm_fin_two {P : Matrix (Fin 2) (Fin 2) ℂ} (a b : ℝ)
    (hP : P = Matrix.of ![![(a : ℂ), (b : ℂ)], ![(b : ℂ), (a : ℂ)]])
    (ha : 0 < a) (hdet : 0 < a ^ 2 - b ^ 2) : P.PosDef := by
  subst hP; have hH : (Matrix.of ![![(a : ℂ), (b : ℂ)], ![(b : ℂ), (a : ℂ)]]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  refine hH.posDef_fin_two_iff_trace_pos_and_det_pos.mpr ⟨?_, ?_⟩
  · rw [trace_fin_two, RCLike.pos_iff]; refine ⟨?_, by simp⟩
    simp only [of_apply, cons_val_zero, cons_val_one, RCLike.re_to_complex, Complex.add_re,
      Complex.ofReal_re]; linarith
  · rw [det_fin_two, RCLike.pos_iff]; refine ⟨?_, by simp⟩
    simp only [of_apply, cons_val_zero, cons_val_one, RCLike.re_to_complex, Complex.sub_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; linarith
private lemma cfc_sqrt_conj_symm_fin_two (P B M : Matrix (Fin 2) (Fin 2) ℂ) (hP : P.PosDef)
    (p q a b b₀₀ b₀₁ b₁₀ b₁₁ m₀₀ m₀₁ m₁₀ m₁₁ : ℝ) (ha : 0 < a) (hdt : 0 < a ^ 2 - b ^ 2)
    (hP_eq : P = Matrix.of ![![(p : ℂ), (q : ℂ)], ![(q : ℂ), (p : ℂ)]])
    (hB_eq : B = Matrix.of ![![(b₀₀ : ℂ), (b₀₁ : ℂ)], ![(b₁₀ : ℂ), (b₁₁ : ℂ)]])
    (hM_eq : M = Matrix.of ![![(m₀₀ : ℂ), (m₀₁ : ℂ)], ![(m₁₀ : ℂ), (m₁₁ : ℂ)]])
    (hpq : a * a + b * b = p ∧ a * b + b * a = q)
    (hbm : a * b₀₀ + b * b₁₀ = m₀₀ * a + m₀₁ * b ∧ a * b₀₁ + b * b₁₁ = m₀₀ * b + m₀₁ * a ∧
      b * b₀₀ + a * b₁₀ = m₁₀ * a + m₁₁ * b ∧ b * b₀₁ + a * b₁₁ = m₁₀ * b + m₁₁ * a) :
    CFC.sqrt P * B * (CFC.sqrt P)⁻¹ = M := by
  set R : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(a : ℂ), (b : ℂ)], ![(b : ℂ), (a : ℂ)]]
  have hR_pd : R.PosDef := posDef_symm_fin_two a b rfl ha hdt
  have hRR : R * R = P := by
    rw [hP_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, R, Matrix.mul_apply, Fin.sum_univ_two,
        of_apply, cons_val_zero, cons_val_one] <;> norm_cast <;> linarith [hpq.1, hpq.2]
  have hRB : R * B = M * R := by
    rw [hB_eq, hM_eq]; ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, R, Matrix.mul_apply, Fin.sum_univ_two,
        of_apply, cons_val_zero, cons_val_one] <;> norm_cast <;>
      linarith [hbm.1, hbm.2.1, hbm.2.2.1, hbm.2.2.2]
  have hsq := (CFC.sqrt_eq_iff P R hP.posSemidef.nonneg hR_pd.posSemidef.nonneg).mpr hRR
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (hsq ▸ hP.isStrictlyPositive.isUnit_cfcSqrt _)
  rw [hsq, hRB, Matrix.mul_assoc, mul_nonsing_inv R hdet, Matrix.mul_one]
private lemma strictlyAccretive_and_index_zero_sqrt {P B : Matrix (Fin 2) (Fin 2) ℂ}
    (hP : P.PosDef) (hHC : IsHypocoercive B) (hLyap : (Bᴴ * P + P * B).PosDef) :
    (CFC.sqrt P * B * (CFC.sqrt P)⁻¹).IsStrictlyAccretive ∧
      hypocoercivityIndex (CFC.sqrt P * B * (CFC.sqrt P)⁻¹) = 0 := by
  have hsa := (isStrictlyAccretive_sqrt_mul_mul_inv_sqrt_iff hP).mpr hLyap
  have hhc := (isHypocoercive_conj_iff (hP.isStrictlyPositive.isUnit_cfcSqrt _)).mpr hHC
  exact ⟨hsa, (isStrictlyAccretive_iff_hypocoercivityIndex_eq_zero hsa.isAccretive hhc).mp hsa⟩
/-- Concrete `2 × 2` accretive hypocoercive matrix `B = !![1, -1; 1, 0]` of index `1`. -/
def envelopeExampleB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, -1], ![1, 0]]
/-- Positive-definite Lyapunov matrix `P = !![2, -1; -1, 2]` for `envelopeExampleB`. -/
def envelopeExampleP : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![2, -1], ![-1, 2]]
/-- Spectral, hypocoercivity-index, and Lyapunov similarity properties of `envelopeExampleB`. -/
theorem envelopeExample_properties :
    let B := envelopeExampleB; let P := envelopeExampleP
    let hatB := CFC.sqrt P * B * (CFC.sqrt P)⁻¹
    B.IsAccretive ∧
      spectrum ℂ B = {(1 + Complex.I * Real.sqrt 3) / 2, (1 - Complex.I * Real.sqrt 3) / 2} ∧
      IsHypocoercive B ∧ hypocoercivityIndex B = 1 ∧ P.PosDef ∧ Bᴴ * P + P * B = P ∧
      hatB = (2⁻¹ : ℂ) • Matrix.of ![![1, -(Real.sqrt 3 : ℂ)], ![(Real.sqrt 3 : ℂ), 1]] ∧
      hatB.IsStrictlyAccretive ∧ hypocoercivityIndex hatB = 0 := by
  have h3r : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hI3 : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, h3r]; norm_num
  have hBH : (selfAdjointPart ℝ envelopeExampleB : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![1, 0] := by
    ext i j; rw [selfAdjointPart_eq_half_smul_add_conjTranspose]
    fin_cases i <;> fin_cases j <;> simp [envelopeExampleB, Complex.real_smul]; norm_num
  have hB_acc : envelopeExampleB.IsAccretive := by
    rw [isAccretive_iff_posSemidef_selfAdjointPart, hBH, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp
  have hspec := spectrum_fin_two_eq (M := envelopeExampleB)
    (r₁ := (1 + Complex.I * Real.sqrt 3) / 2) (r₂ := (1 - Complex.I * Real.sqrt 3) / 2)
    (by simp only [envelopeExampleB, of_apply, cons_val_zero, cons_val_one]; ring)
    (by simp only [envelopeExampleB, of_apply, cons_val_zero, cons_val_one]
        linear_combination -(4⁻¹ : ℂ) * hI3)
  have hB_hc : IsHypocoercive envelopeExampleB := by
    rw [isHypocoercive_iff, hspec]; rintro μ (rfl | rfl) <;> simp
  have hidx := hypocoercivityIndex_eq_one_fin_two hB_acc hB_hc (v := ![0, 1])
    (fun h ↦ one_ne_zero (congrFun h 1))
    (by rw [hBH]; ext i; fin_cases i <;> simp [mulVec, dotProduct])
  have hP_pd : envelopeExampleP.PosDef := posDef_symm_fin_two 2 (-1)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [envelopeExampleP])
    (by norm_num) (by norm_num)
  have hLyap : envelopeExampleBᴴ * envelopeExampleP + envelopeExampleP * envelopeExampleB =
      envelopeExampleP := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [envelopeExampleB, envelopeExampleP, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hhat_eq := cfc_sqrt_conj_symm_fin_two envelopeExampleP envelopeExampleB
    ((2⁻¹ : ℂ) • Matrix.of ![![1, -(Real.sqrt 3 : ℂ)], ![(Real.sqrt 3 : ℂ), 1]]) hP_pd 2 (-1)
    ((Real.sqrt 3 + 1) / 2) ((1 - Real.sqrt 3) / 2) 1 (-1) 1 0 (1 / 2) (-Real.sqrt 3 / 2)
    (Real.sqrt 3 / 2) (1 / 2) (by positivity)
    (by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [envelopeExampleP])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [envelopeExampleB])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring)
    (by constructor <;> nlinarith [h3r]) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [h3r])
  have hhat := strictlyAccretive_and_index_zero_sqrt hP_pd hB_hc (hLyap.symm ▸ hP_pd)
  exact ⟨hB_acc, hspec, hB_hc, hidx, hP_pd, hLyap, hhat_eq, hhat.1, hhat.2⟩
/-- Diagonal `2 × 2` accretive matrix `B = diag(I, 1)` that fails to be hypocoercive. -/
def congruenceExampleB : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![Complex.I, 1]
/-- Invertible non-unitary `2 × 2` matrix `Q = !![1, 0; 1, 1]` changing hypocoercivity. -/
def congruenceExampleQ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 0], ![1, 1]]
/-- Non-invariance of hypocoercivity and hypocoercivity index under non-unitary congruence. -/
theorem congruenceExample_properties :
    let B := congruenceExampleB; let Q := congruenceExampleQ; let tB := Q * B * Qᴴ
    B.IsAccretive ∧ Complex.I ∈ spectrum ℂ B ∧ ¬ IsHypocoercive B ∧ IsUnit Q ∧
      Q ∉ unitaryGroup (Fin 2) ℂ ∧
      tB = Matrix.of ![![Complex.I, Complex.I], ![Complex.I, 1 + Complex.I]] ∧ tB.IsAccretive ∧
      spectrum ℂ tB =
        {1 / 2 + Complex.I * (1 + Real.sqrt 3 / 2), 1 / 2 + Complex.I * (1 - Real.sqrt 3 / 2)} ∧
      IsHypocoercive tB ∧ hypocoercivityIndex tB = 1 := by
  have hI3 : (Complex.I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hBH : (selfAdjointPart ℝ congruenceExampleB : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![0, 1] := by
    ext i j; rw [selfAdjointPart_eq_half_smul_add_conjTranspose]
    fin_cases i <;> fin_cases j <;> simp [congruenceExampleB, Complex.real_smul]; norm_num
  have hB_acc : congruenceExampleB.IsAccretive := by
    rw [isAccretive_iff_posSemidef_selfAdjointPart, hBH, posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp
  have hI_spec : Complex.I ∈ spectrum ℂ congruenceExampleB := by
    rw [mem_spectrum_fin_two_iff]; simp [congruenceExampleB]
  have hQ_unit : IsUnit congruenceExampleQ :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by simp [congruenceExampleQ, det_fin_two])
  have hQ_not_u : congruenceExampleQ ∉ unitaryGroup (Fin 2) ℂ := fun hU ↦ by
    have h11 := congrFun (congrFun (show congruenceExampleQ * congruenceExampleQᴴ = 1 by
      simpa [star_eq_conjTranspose] using mem_unitaryGroup_iff.mp hU) 1) 1
    simp [congruenceExampleQ, Matrix.mul_apply, Fin.sum_univ_two] at h11
  set tB := congruenceExampleQ * congruenceExampleB * congruenceExampleQᴴ
  have htB_eq : tB = Matrix.of ![![Complex.I, Complex.I], ![Complex.I, 1 + Complex.I]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [tB, congruenceExampleQ, congruenceExampleB, vecMul, dotProduct]; ring
  have htBH : (selfAdjointPart ℝ tB : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![0, 1] := by
    ext i j; rw [htB_eq, selfAdjointPart_eq_half_smul_add_conjTranspose]
    fin_cases i <;> fin_cases j <;> simp [Complex.real_smul]; ring
  have htB_acc : tB.IsAccretive := by
    rwa [isAccretive_iff_posSemidef_selfAdjointPart, htBH, ← hBH,
      ← isAccretive_iff_posSemidef_selfAdjointPart]
  have htB_spec := spectrum_fin_two_eq (M := tB)
    (r₁ := 1 / 2 + Complex.I * (1 + Real.sqrt 3 / 2))
    (r₂ := 1 / 2 + Complex.I * (1 - Real.sqrt 3 / 2))
    (by rw [htB_eq]; simp only [of_apply, cons_val_zero, cons_val_one]; ring)
    (by rw [htB_eq]; simp only [of_apply, cons_val_zero, cons_val_one]
        linear_combination Complex.I_sq - (4⁻¹ : ℂ) * hI3)
  have htB_hc : IsHypocoercive tB := by
    rw [isHypocoercive_iff, htB_spec]; rintro μ (rfl | rfl) <;> simp
  exact ⟨hB_acc, hI_spec, fun h ↦ by simpa using h Complex.I hI_spec, hQ_unit, hQ_not_u, htB_eq,
    htB_acc, htB_spec, htB_hc, hypocoercivityIndex_eq_one_fin_two htB_acc htB_hc (v := ![1, 0])
      (fun h ↦ one_ne_zero (congrFun h 0))
      (by rw [htBH]; ext i; fin_cases i <;> simp [mulVec, dotProduct])⟩
/-- Positive-definite Lyapunov matrix `P = !![3, 2; 2, 3]` for `nonCoerciveExampleB`. -/
def nonCoerciveExampleP : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![3, 2], ![2, 3]]
/-- Lyapunov similarity transformation of `nonCoerciveExampleB` into `!![1, √5; -√5, 1]`. -/
theorem nonCoerciveExample_lyapunov_properties :
    let P := nonCoerciveExampleP; let hatB := CFC.sqrt P * nonCoerciveExampleB * (CFC.sqrt P)⁻¹
    P.PosDef ∧ nonCoerciveExampleBᴴ * P + P * nonCoerciveExampleB = (2 : ℂ) • P ∧
      hatB = Matrix.of ![![1, (Real.sqrt 5 : ℂ)], ![-(Real.sqrt 5 : ℂ), 1]] ∧
      hatB.IsStrictlyAccretive ∧ hypocoercivityIndex hatB = 0 := by
  have h5r : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hP_pd : nonCoerciveExampleP.PosDef := posDef_symm_fin_two 3 2
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [nonCoerciveExampleP])
    (by norm_num) (by norm_num)
  have hLyap : nonCoerciveExampleBᴴ * nonCoerciveExampleP +
      nonCoerciveExampleP * nonCoerciveExampleB = (2 : ℂ) • nonCoerciveExampleP := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [nonCoerciveExampleB_def, nonCoerciveExampleP, Matrix.mul_apply, Fin.sum_univ_two,
        map_ofNat] <;> norm_num
  have hhat_eq := cfc_sqrt_conj_symm_fin_two nonCoerciveExampleP nonCoerciveExampleB
    (Matrix.of ![![1, (Real.sqrt 5 : ℂ)], ![-(Real.sqrt 5 : ℂ), 1]]) hP_pd 3 2
    ((Real.sqrt 5 + 1) / 2) ((Real.sqrt 5 - 1) / 2) 3 3 (-3) (-1) 1 (Real.sqrt 5) (-Real.sqrt 5) 1
    (by positivity) (by nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [nonCoerciveExampleP])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [nonCoerciveExampleB_def])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp)
    (by constructor <;> nlinarith [h5r]) (by refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [h5r])
  have h2P_pd : ((2 : ℂ) • nonCoerciveExampleP).PosDef := by
    simpa [RCLike.real_smul_eq_coe_smul (K := ℂ)] using hP_pd.smul (zero_lt_two : (0 : ℝ) < 2)
  have hB_hc : IsHypocoercive nonCoerciveExampleB := by
    simpa using (isNegHypocoercive_iff_neg_isHypocoercive (Ac := -nonCoerciveExampleB)).mp
      (isAsymptoticallyStableODE_iff_isNegHypocoercive.mp
        isAsymptoticallyStableODE_and_not_isSemiDissipative_neg_nonCoerciveExampleB.1)
  have hhat := strictlyAccretive_and_index_zero_sqrt hP_pd hB_hc (hLyap.symm ▸ h2P_pd)
  exact ⟨hP_pd, hLyap, hhat_eq, hhat.1, hhat.2⟩
end TransformationExamples
/-! ### 4. Invariance Under Matrix Inversion -/
section MatrixInversion
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Every hypocoercive matrix `B` is invertible and its inverse `B⁻¹` is again hypocoercive. -/
theorem isUnit_and_isHypocoercive_inv_of_isHypocoercive {B : Matrix n n ℂ}
    (hHC : IsHypocoercive B) : IsUnit B ∧ IsHypocoercive B⁻¹ := by
  have hU : IsUnit B := by
    simpa [spectrum.mem_iff] using (fun h ↦ lt_irrefl 0 (by simpa using hHC 0 h) :
      (0 : ℂ) ∉ spectrum ℂ B)
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hU; refine ⟨hU, fun μ hμ ↦ ?_⟩
  obtain ⟨v, hv_ne, hinv_v⟩ := mem_spectrum_iff_exists_mulVec_eq_smul.mp hμ
  have hv_eq : v = μ • (B *ᵥ v) := by
    calc v = (B * B⁻¹) *ᵥ v := by rw [mul_nonsing_inv B hdet, one_mulVec]
      _ = μ • (B *ᵥ v) := by rw [← mulVec_mulVec, hinv_v, mulVec_smul]
  have hμ_ne : μ ≠ 0 := fun hμ0 ↦ hv_ne (by rw [hv_eq, hμ0, zero_smul])
  have hBv : B *ᵥ v = μ⁻¹ • v := by nth_rewrite 2 [hv_eq]; rw [inv_smul_smul₀ hμ_ne]
  have hinv_pos := hHC μ⁻¹ (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨v, hv_ne, hBv⟩)
  have hnorm_pos : 0 < Complex.normSq μ := Complex.normSq_pos.mpr hμ_ne
  have hmul := mul_pos hinv_pos hnorm_pos
  rwa [Complex.inv_re, div_mul_cancel₀ _ hnorm_pos.ne'] at hmul
/-- For invertible `B`, `B` maps `ker (selfAdjointPart ℝ B)` into `ker (selfAdjointPart ℝ B⁻¹)`. -/
theorem selfAdjointPart_inv_mulVec_mulVec_eq_zero {B : Matrix n n ℂ} (hU : IsUnit B) {v : n → ℂ}
    (hv : (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = 0) :
    (selfAdjointPart ℝ B⁻¹ : Matrix n n ℂ) *ᵥ (B *ᵥ v) = 0 := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hU
  have hdetH : IsUnit Bᴴ.det := by rw [det_conjTranspose]; exact hdet.star
  rw [selfAdjointPart_eq_half_smul_add_conjTranspose,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_mulVec, smul_eq_zero] at hv
  have hBv : B *ᵥ v = -(Bᴴ *ᵥ v) := eq_neg_of_add_eq_zero_left
    (by simpa [add_mulVec] using hv.resolve_left (by norm_num))
  rw [selfAdjointPart_eq_half_smul_add_conjTranspose, RCLike.real_smul_eq_coe_smul (K := ℂ),
    smul_mulVec, add_mulVec, mulVec_mulVec, nonsing_inv_mul B hdet, one_mulVec,
    conjTranspose_nonsing_inv, hBv, mulVec_neg, mulVec_mulVec, nonsing_inv_mul Bᴴ hdetH,
    one_mulVec, add_neg_cancel, smul_zero]
/-- If `B` is accretive and invertible, then `B⁻¹` is accretive. -/
theorem isAccretive_inv_of_isAccretive {B : Matrix n n ℂ} (hB : B.IsAccretive) (hU : IsUnit B) :
    B⁻¹.IsAccretive := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hU
  refine isAccretive_iff.mpr fun w ↦ ?_
  set v : EuclideanSpace ℂ n := toEuclideanCLM (𝕜 := ℂ) B⁻¹ w
  have hBv : B.toEuclideanLin v = w := by
    apply WithLp.ofLp_injective 2; simp [v, mulVec_mulVec, mul_nonsing_inv B hdet]
  rw [show B⁻¹.toEuclideanLin w = v from rfl, ← hBv, ← inner_conj_symm, RCLike.conj_re]
  exact isAccretive_iff.mp hB v
/-- Linear equivalence `v ↦ B *ᵥ v` from `ker B_H` onto `ker (B⁻¹)_H` for invertible `B`. -/
def kerSelfAdjointPartInvEquiv {B : Matrix n n ℂ} (hU : IsUnit B) :
    LinearMap.ker (selfAdjointPart ℝ B : Matrix n n ℂ).mulVecLin ≃ₗ[ℂ]
      LinearMap.ker (selfAdjointPart ℝ B⁻¹ : Matrix n n ℂ).mulVecLin where
  toFun x := ⟨B *ᵥ x.1, selfAdjointPart_inv_mulVec_mulVec_eq_zero hU x.2⟩
  map_add' x y := Subtype.ext (mulVec_add B x.1 y.1)
  map_smul' c x := Subtype.ext (mulVec_smul B c x.1)
  invFun y := ⟨B⁻¹ *ᵥ y.1, by
    have h := selfAdjointPart_inv_mulVec_mulVec_eq_zero (Matrix.isUnit_nonsing_inv_iff.mpr hU) y.2
    rwa [nonsing_inv_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hU)] at h⟩
  left_inv x := Subtype.ext (by
    simp [mulVec_mulVec, nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hU)])
  right_inv y := Subtype.ext (by
    simp [mulVec_mulVec, mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hU)])
/-- Applying `kerSelfAdjointPartInvEquiv` multiplies the underlying vector by `B`. -/
@[simp] theorem kerSelfAdjointPartInvEquiv_apply {B : Matrix n n ℂ} (hU : IsUnit B)
    (x : LinearMap.ker (selfAdjointPart ℝ B : Matrix n n ℂ).mulVecLin) :
    ((kerSelfAdjointPartInvEquiv hU x :
      LinearMap.ker (selfAdjointPart ℝ B⁻¹ : Matrix n n ℂ).mulVecLin) : n → ℂ) = B *ᵥ x := rfl
/-- Applying `(kerSelfAdjointPartInvEquiv hU).symm` multiplies the underlying vector by `B⁻¹`. -/
@[simp] theorem kerSelfAdjointPartInvEquiv_symm_apply {B : Matrix n n ℂ} (hU : IsUnit B)
    (y : LinearMap.ker (selfAdjointPart ℝ B⁻¹ : Matrix n n ℂ).mulVecLin) :
    (((kerSelfAdjointPartInvEquiv hU).symm y :
      LinearMap.ker (selfAdjointPart ℝ B : Matrix n n ℂ).mulVecLin) : n → ℂ) = B⁻¹ *ᵥ y := rfl
/-- Equality of nullities `dim ker B_H = dim ker (B⁻¹)_H` for an invertible matrix `B`. -/
theorem finrank_ker_selfAdjointPart_inv {B : Matrix n n ℂ} (hU : IsUnit B) :
    Module.finrank ℂ (LinearMap.ker (selfAdjointPart ℝ B : Matrix n n ℂ).mulVecLin) =
      Module.finrank ℂ (LinearMap.ker (selfAdjointPart ℝ B⁻¹ : Matrix n n ℂ).mulVecLin) :=
  LinearEquiv.finrank_eq (kerSelfAdjointPartInvEquiv hU)
private lemma nonsing_inv_pow_mul_pow {B : Matrix n n ℂ} (hdet : IsUnit B.det) :
    ∀ k : ℕ, (B⁻¹) ^ k * B ^ k = 1
  | 0 => by simp
  | k + 1 =>
    calc (B⁻¹) ^ (k + 1) * B ^ (k + 1) = (B⁻¹) ^ k * (B⁻¹ * B) * B ^ k := by
          rw [pow_succ, pow_succ']; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [nonsing_inv_mul B hdet, Matrix.mul_one, nonsing_inv_pow_mul_pow hdet k]
private lemma posDef_hypocoercivityGram_of_inv {B : Matrix n n ℂ} (hB : B.IsAccretive)
    (hU : IsUnit B) {m : ℕ} (hpos : (hypocoercivityGram B⁻¹ m).PosDef) :
    (hypocoercivityGram B m).PosDef := by
  have hBi := isAccretive_inv_of_isAccretive hB hU
  have hd := (Matrix.isUnit_iff_isUnit_det B).mp hU
  rw [posDef_hypocoercivityGram_iff_forall_pow hB]
  rw [posDef_hypocoercivityGram_iff_forall_pow hBi] at hpos
  intro v hv; have hw0 : (B ^ (m + 1)) *ᵥ v = 0 := hpos ((B ^ (m + 1)) *ᵥ v) fun k hk ↦ by
    rw [show ((B⁻¹) ^ k) *ᵥ ((B ^ (m + 1)) *ᵥ v) = B *ᵥ ((B ^ (m - k)) *ᵥ v) by
      rw [show m + 1 = k + (1 + (m - k)) by omega, pow_add B k, pow_add B 1, pow_one,
        mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_pow_mul_pow hd k, Matrix.one_mul,
        ← mulVec_mulVec]]
    exact selfAdjointPart_inv_mulVec_mulVec_eq_zero hU (hv (m - k) (Nat.sub_le m k))
  calc v = ((B⁻¹) ^ (m + 1) * B ^ (m + 1)) *ᵥ v := by
        rw [nonsing_inv_pow_mul_pow hd (m + 1), one_mulVec]
    _ = 0 := by rw [← mulVec_mulVec, hw0, mulVec_zero]
/-- Invariance of `hypocoercivityIndex` under matrix inversion for accretive hypocoercive `B`. -/
theorem hypocoercivityIndex_inv {B : Matrix n n ℂ} (hB : B.IsAccretive) (hHC : IsHypocoercive B) :
    hypocoercivityIndex B⁻¹ = hypocoercivityIndex B := by
  have hU : IsUnit B := (isUnit_and_isHypocoercive_inv_of_isHypocoercive hHC).1
  have hd := (Matrix.isUnit_iff_isUnit_det B).mp hU
  have hUi := Matrix.isUnit_nonsing_inv_iff.mpr hU; have hBi := isAccretive_inv_of_isAccretive hB hU
  have hpd (m : ℕ) : (hypocoercivityGram B⁻¹ m).PosDef ↔ (hypocoercivityGram B m).PosDef :=
    ⟨posDef_hypocoercivityGram_of_inv hB hU, fun hm ↦
      posDef_hypocoercivityGram_of_inv hBi hUi (by rwa [nonsing_inv_nonsing_inv B hd])⟩
  simp_rw [hypocoercivityIndex_def, hpd]
/-- Matrix inversion properties for hypocoercivity, accretivity, nullspace, and index. -/
theorem lemma_inversion (B : Matrix n n ℂ) :
    (IsHypocoercive B → IsUnit B ∧ IsHypocoercive B⁻¹) ∧ (B.IsAccretive → IsUnit B →
        (∀ v : n → ℂ, (selfAdjointPart ℝ B : Matrix n n ℂ) *ᵥ v = 0 →
          (selfAdjointPart ℝ B⁻¹ : Matrix n n ℂ) *ᵥ (B *ᵥ v) = 0) ∧ B⁻¹.IsAccretive ∧
        Module.finrank ℂ (LinearMap.ker (selfAdjointPart ℝ B : Matrix n n ℂ).mulVecLin) =
          Module.finrank ℂ (LinearMap.ker (selfAdjointPart ℝ B⁻¹ : Matrix n n ℂ).mulVecLin)) ∧
      (B.IsAccretive → IsHypocoercive B → hypocoercivityIndex B⁻¹ = hypocoercivityIndex B) :=
  ⟨isUnit_and_isHypocoercive_inv_of_isHypocoercive, fun hB hU ↦
    ⟨fun _ ↦ selfAdjointPart_inv_mulVec_mulVec_eq_zero hU, isAccretive_inv_of_isAccretive hB hU,
      finrank_ker_selfAdjointPart_inv hU⟩, hypocoercivityIndex_inv⟩
end MatrixInversion
end Papers.arxiv_2204_13033
end
