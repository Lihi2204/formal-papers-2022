module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinglin Chen, Tongyang Xu, Izzat Darwazeh,
   "Index Modulation Pattern Design for Non-Orthogonal Multicarrier Signal Waveforms",
   arXiv:2204.08213 (v1), https://arxiv.org/abs/2204.08213. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.CDF
public import Papers.arxiv_2204_08213.Transmitter

import Mathlib.Algebra.Field.GeomSum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# SEFDM Correlation Matrix, Closed-Form ICI, PAPR, and CCDF Statistics

Formalizes under standard Lean axioms the SEFDM carrier matrix and modulator, Hermitian PSD
correlation matrix `C = Φᴴ * Φ`, closed-form Dirichlet-kernel ICI entries and Eq. (13) indexing
discrepancy counterexamples, Toeplitz subblock invariance, coded and codebook spectral efficiency,
PAPR bounds, unit expected sample power across SEFDM/OFDM codebooks, and CCDF tail laws.
-/

public section

open scoped BigOperators ComplexOrder Matrix

namespace Papers.arxiv_2204_08213

/-! ### SEFDM modulation, correlation matrix, closed-form ICI, and spectral efficiency -/

/-- `N × N` non-orthogonal SEFDM carrier matrix `(1 / √N) exp(i * 2π α (k + 1)(n + 1) / N)`. -/
noncomputable def sefdmCarrierMatrix (N : ℕ) (α : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k n ↦ (1 / Real.sqrt N : ℂ) *
    Complex.exp (Complex.I * (2 * Real.pi * α * ((k.1 + 1 : ℝ) * (n.1 + 1 : ℝ)) / N))
theorem sefdmCarrierMatrix_def (N : ℕ) (α : ℝ) :
    sefdmCarrierMatrix N α = Matrix.of fun k n ↦ (1 / Real.sqrt N : ℂ) *
      Complex.exp (Complex.I * (2 * Real.pi * α * ((k.1 + 1 : ℝ) * (n.1 + 1 : ℝ)) / N)) := by rfl
@[simp] theorem sefdmCarrierMatrix_apply (N : ℕ) (α : ℝ) (k n : Fin N) :
    sefdmCarrierMatrix N α k n = (1 / Real.sqrt N : ℂ) *
      Complex.exp (Complex.I * (2 * Real.pi * α * ((k.1 + 1 : ℝ) * (n.1 + 1 : ℝ)) / N)) := by rfl

/-- Discrete `N`-subcarrier SEFDM modulator `X = Φ *ᵥ S`. -/
noncomputable def sefdmModulate {N : ℕ} (α : ℝ) (s : Fin N → ℂ) : Fin N → ℂ :=
  (sefdmCarrierMatrix N α).mulVec s
theorem sefdmModulate_def {N : ℕ} (α : ℝ) (s : Fin N → ℂ) :
    sefdmModulate α s = (sefdmCarrierMatrix N α).mulVec s := by rfl
/-- Entrywise sum formula for `sefdmModulate`. -/
theorem sefdmModulate_apply {N : ℕ} (α : ℝ) (s : Fin N → ℂ) (n : Fin N) :
    sefdmModulate α s n = ∑ k : Fin N, sefdmCarrierMatrix N α n k * s k := by
  simp [sefdmModulate, Matrix.mulVec, dotProduct]

/-- Zero-indexed `N × N` SEFDM carrier matrix `(1 / √N) exp(i * 2π α k n / N)`. -/
noncomputable def sefdmCarrierMatrixZeroIndexed (N : ℕ) (α : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k n ↦ (1 / Real.sqrt N : ℂ) *
    Complex.exp (Complex.I * (2 * Real.pi * α * ((k.1 : ℝ) * (n.1 : ℝ)) / N))
theorem sefdmCarrierMatrixZeroIndexed_def (N : ℕ) (α : ℝ) :
    sefdmCarrierMatrixZeroIndexed N α = Matrix.of fun k n ↦ (1 / Real.sqrt N : ℂ) *
      Complex.exp (Complex.I * (2 * Real.pi * α * ((k.1 : ℝ) * (n.1 : ℝ)) / N)) := by rfl
@[simp] theorem sefdmCarrierMatrixZeroIndexed_apply (N : ℕ) (α : ℝ) (k n : Fin N) :
    sefdmCarrierMatrixZeroIndexed N α k n = (1 / Real.sqrt N : ℂ) *
      Complex.exp (Complex.I * (2 * Real.pi * α * ((k.1 : ℝ) * (n.1 : ℝ)) / N)) := by rfl

/-- SEFDM correlation matrix `C = Φᴴ * Φ` characterizing subcarrier self-energy and ICI. -/
noncomputable def sefdmCorrelationMatrix (N : ℕ) (α : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (sefdmCarrierMatrix N α).conjTranspose * sefdmCarrierMatrix N α
theorem sefdmCorrelationMatrix_def (N : ℕ) (α : ℝ) : sefdmCorrelationMatrix N α =
    (sefdmCarrierMatrix N α).conjTranspose * sefdmCarrierMatrix N α := by rfl

/-- Zero-indexed SEFDM correlation matrix `Φ₀ᴴ * Φ₀`. -/
noncomputable def sefdmCorrelationMatrixZeroIndexed (N : ℕ) (α : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  (sefdmCarrierMatrixZeroIndexed N α).conjTranspose * sefdmCarrierMatrixZeroIndexed N α
theorem sefdmCorrelationMatrixZeroIndexed_def (N : ℕ) (α : ℝ) :
    sefdmCorrelationMatrixZeroIndexed N α =
      (sefdmCarrierMatrixZeroIndexed N α).conjTranspose *
        sefdmCarrierMatrixZeroIndexed N α := by rfl

@[simp] theorem transpose_sefdmCarrierMatrix (N : ℕ) (α : ℝ) :
    (sefdmCarrierMatrix N α).transpose = sefdmCarrierMatrix N α := by
  ext k n; simp only [Matrix.transpose_apply, sefdmCarrierMatrix_apply]; congr 2; ring
@[simp] theorem transpose_sefdmCarrierMatrixZeroIndexed (N : ℕ) (α : ℝ) :
    (sefdmCarrierMatrixZeroIndexed N α).transpose = sefdmCarrierMatrixZeroIndexed N α := by
  ext k n; simp only [Matrix.transpose_apply, sefdmCarrierMatrixZeroIndexed_apply]; congr 2; ring
/-- The SEFDM correlation matrix `C = Φᴴ * Φ` is Hermitian. -/
theorem isHermitian_sefdmCorrelationMatrix (N : ℕ) (α : ℝ) :
    (sefdmCorrelationMatrix N α).IsHermitian :=
  (Matrix.posSemidef_conjTranspose_mul_self (sefdmCarrierMatrix N α)).isHermitian
/-- The SEFDM correlation matrix `C = Φᴴ * Φ` is positive semidefinite. -/
theorem posSemidef_sefdmCorrelationMatrix (N : ℕ) (α : ℝ) :
    (sefdmCorrelationMatrix N α).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self (sefdmCarrierMatrix N α)
/-- The zero-indexed SEFDM correlation matrix is Hermitian. -/
theorem isHermitian_sefdmCorrelationMatrixZeroIndexed (N : ℕ) (α : ℝ) :
    (sefdmCorrelationMatrixZeroIndexed N α).IsHermitian :=
  (Matrix.posSemidef_conjTranspose_mul_self (sefdmCarrierMatrixZeroIndexed N α)).isHermitian
/-- The zero-indexed SEFDM correlation matrix is positive semidefinite. -/
theorem posSemidef_sefdmCorrelationMatrixZeroIndexed (N : ℕ) (α : ℝ) :
    (sefdmCorrelationMatrixZeroIndexed N α).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self (sefdmCarrierMatrixZeroIndexed N α)

private theorem star_exp_I_mul (z : ℂ) (hz : star z = z) :
    star (Complex.exp (Complex.I * z)) = Complex.exp (Complex.I * (-z)) := by
  rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, ← Complex.star_def, hz]
  ring_nf
private theorem norm_exp_I_mul_ofReal (θ : ℝ) : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
private theorem norm_sq_cast_eq_star_mul (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
  rw [Complex.ofReal_pow, ← Complex.conj_mul', Complex.star_def]
private theorem conj_unit_exp_mul (N : ℕ) (θ₁ θ₂ : ℝ) :
    star ((1 / Real.sqrt N : ℂ) * Complex.exp (Complex.I * (θ₁ : ℂ))) *
      ((1 / Real.sqrt N : ℂ) * Complex.exp (Complex.I * (θ₂ : ℂ))) =
      (1 / (N : ℂ)) * Complex.exp (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ)) := by
  have hsq : ((Real.sqrt N : ℂ) * (Real.sqrt N : ℂ)) = (N : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
  rw [star_mul', show star (1 / (Real.sqrt N : ℂ)) = 1 / (Real.sqrt N : ℂ) by simp,
    star_exp_I_mul (θ₁ : ℂ) (by simp)]
  calc (1 / (Real.sqrt N : ℂ)) * Complex.exp (Complex.I * -(θ₁ : ℂ)) *
        ((1 / (Real.sqrt N : ℂ)) * Complex.exp (Complex.I * (θ₂ : ℂ)))
    _ = ((1 / (Real.sqrt N : ℂ)) * (1 / (Real.sqrt N : ℂ))) *
          (Complex.exp (Complex.I * -(θ₁ : ℂ)) * Complex.exp (Complex.I * (θ₂ : ℂ))) := by ring
    _ = (1 / (N : ℂ)) * Complex.exp (Complex.I * ((θ₂ - θ₁ : ℝ) : ℂ)) := by
        rw [div_mul_div_comm, one_mul, hsq, ← Complex.exp_add]; congr 2; push_cast; ring
private theorem conj_carrier_mul_carrier (N : ℕ) (α : ℝ) (m k n : Fin N) :
    star (sefdmCarrierMatrix N α m k) * sefdmCarrierMatrix N α m n =
      (1 / (N : ℂ)) * Complex.exp
        (Complex.I * (2 * Real.pi * α * (m.1 + 1 : ℝ) * ((n.1 : ℝ) - (k.1 : ℝ)) / N)) := by
  rw [sefdmCarrierMatrix_apply, sefdmCarrierMatrix_apply,
    show 2 * (Real.pi : ℂ) * (α : ℂ) * ((((m.1 + 1 : ℝ) : ℂ) * ((k.1 + 1 : ℝ) : ℂ))) / (N : ℂ) =
      ((2 * Real.pi * α * ((m.1 + 1 : ℝ) * (k.1 + 1 : ℝ)) / N : ℝ) : ℂ) by push_cast; ring,
    show 2 * (Real.pi : ℂ) * (α : ℂ) * ((((m.1 + 1 : ℝ) : ℂ) * ((n.1 + 1 : ℝ) : ℂ))) / (N : ℂ) =
      ((2 * Real.pi * α * ((m.1 + 1 : ℝ) * (n.1 + 1 : ℝ)) / N : ℝ) : ℂ) by push_cast; ring,
    conj_unit_exp_mul]
  congr 2; push_cast; ring
private theorem conj_carrierZero_mul_carrierZero (N : ℕ) (α : ℝ) (m k n : Fin N) :
    star (sefdmCarrierMatrixZeroIndexed N α m k) * sefdmCarrierMatrixZeroIndexed N α m n =
      (1 / (N : ℂ)) * Complex.exp
        (Complex.I * (2 * Real.pi * α * (m.1 : ℝ) * ((n.1 : ℝ) - (k.1 : ℝ)) / N)) := by
  rw [sefdmCarrierMatrixZeroIndexed_apply, sefdmCarrierMatrixZeroIndexed_apply,
    show 2 * (Real.pi : ℂ) * (α : ℂ) * (((m.1 : ℝ) : ℂ) * ((k.1 : ℝ) : ℂ)) / (N : ℂ) =
      ((2 * Real.pi * α * ((m.1 : ℝ) * (k.1 : ℝ)) / N : ℝ) : ℂ) by push_cast; ring,
    show 2 * (Real.pi : ℂ) * (α : ℂ) * (((m.1 : ℝ) : ℂ) * ((n.1 : ℝ) : ℂ)) / (N : ℂ) =
      ((2 * Real.pi * α * ((m.1 : ℝ) * (n.1 : ℝ)) / N : ℝ) : ℂ) by push_cast; ring,
    conj_unit_exp_mul]
  congr 2; push_cast; ring

@[simp] theorem sefdmCorrelationMatrix_diag {N : ℕ} (hN : 0 < N) (α : ℝ) (k : Fin N) :
    sefdmCorrelationMatrix N α k k = 1 := by
  rw [sefdmCorrelationMatrix_def, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, conj_carrier_mul_carrier N α _ k k, sub_self, mul_zero,
    zero_div, Complex.exp_zero, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne')
@[simp] theorem sefdmCorrelationMatrixZeroIndexed_diag {N : ℕ} (hN : 0 < N) (α : ℝ) (k : Fin N) :
    sefdmCorrelationMatrixZeroIndexed N α k k = 1 := by
  rw [sefdmCorrelationMatrixZeroIndexed_def, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, conj_carrierZero_mul_carrierZero N α _ k k, sub_self,
    mul_zero, zero_div, Complex.exp_zero, mul_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hN.ne')

private theorem norm_one_sub_exp_I_mul (θ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ = 2 * |Real.sin (θ / 2)| := by
  set u : ℂ := ((θ / 2 : ℝ) : ℂ)
  have h1 : Complex.exp (Complex.I * u) * Complex.exp (-(Complex.I * u)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : Complex.exp (Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * u) * Complex.exp (Complex.I * u) := by
    rw [← Complex.exp_add]; congr 1; dsimp [u]; push_cast; ring
  have hsin : Complex.exp (-(Complex.I * u)) - Complex.exp (Complex.I * u) =
      (-2 : ℂ) * Complex.I * (Real.sin (θ / 2) : ℂ) := by
    rw [Complex.ofReal_sin]; change _ = (-2 : ℂ) * Complex.I * Complex.sin u
    rw [Complex.sin, show -u * Complex.I = -(Complex.I * u) by ring,
      show u * Complex.I = Complex.I * u by ring]
    set a := Complex.exp (-(Complex.I * u)); set b := Complex.exp (Complex.I * u)
    calc a - b = -(Complex.I ^ 2) * (a - b) := by rw [Complex.I_sq]; ring
      _ = (-2 : ℂ) * Complex.I * ((a - b) * Complex.I / 2) := by ring
  rw [← h1, h2, ← mul_sub, hsin, norm_mul, norm_exp_I_mul_ofReal, one_mul, norm_mul, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  norm_num

private theorem sin_half_phase_ne_zero {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {k n : Fin N} (hkn : k ≠ n) :
    Real.sin (Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ)) / N) ≠ 0 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_le k.1 |>.trans_lt k.2)
  have hdiff_ne : (n.1 : ℝ) - (k.1 : ℝ) ≠ 0 := fun h ↦
    hkn (Fin.ext (by exact_mod_cast (show (k.1 : ℝ) = (n.1 : ℝ) by linarith)))
  have habs_lt : |(n.1 : ℝ) - (k.1 : ℝ)| < N := by
    have hk_lt : (k.1 : ℝ) < N := by exact_mod_cast k.2
    have hn_lt : (n.1 : ℝ) < N := by exact_mod_cast n.2
    rw [abs_lt]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k.1, Nat.cast_nonneg (α :=
      ℝ) n.1]
  set θ := Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ)) / N
  have hθ_pos : 0 < |θ| := abs_pos.mpr (div_ne_zero
    (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hα₀.ne') hdiff_ne) hN.ne')
  have hθ_lt_pi : |θ| < Real.pi := by
    dsimp [θ]; rw [abs_div, abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hα₀,
      abs_of_pos hN, div_lt_iff₀ hN]
    calc Real.pi * α * |(n.1 : ℝ) - (k.1 : ℝ)| ≤ Real.pi * 1 * |(n.1 : ℝ) - (k.1 : ℝ)| := by gcongr
      _ < Real.pi * N := by rw [mul_one]; exact mul_lt_mul_of_pos_left habs_lt Real.pi_pos
  rcases lt_or_ge θ 0 with hneg | hnn
  · have hs := Real.sin_pos_of_pos_of_lt_pi (neg_pos.mpr hneg)
      (by simpa [abs_of_neg hneg] using hθ_lt_pi)
    rw [Real.sin_neg] at hs; linarith
  · exact (Real.sin_pos_of_pos_of_lt_pi (by simpa [abs_of_nonneg hnn] using hθ_pos)
      (by simpa [abs_of_nonneg hnn] using hθ_lt_pi)).ne'

/-- Non-vanishing denominator lemma: for `0 < α ≤ 1` and `k ≠ n`,
`exp(i * 2π α (n - k) / N) ≠ 1`. -/
theorem exp_offDiag_phase_ne_one {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {k n : Fin N} (hkn : k ≠ n) :
    Complex.exp (Complex.I * (2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ)) / N)) ≠ 1 := by
  intro h1
  set θ : ℝ := 2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ)) / N
  rw [show Complex.I * (2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ)) / N) =
    Complex.I * (θ : ℂ) by dsimp [θ]; push_cast; ring] at h1
  have hnorm : ‖(1 : ℂ) - Complex.exp (Complex.I * (θ : ℂ))‖ = 0 := by rw [h1, sub_self, norm_zero]
  rw [norm_one_sub_exp_I_mul, show θ / 2 = Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ)) / N by
    dsimp [θ]; ring, mul_eq_zero, abs_eq_zero] at hnorm
  exact hnorm.elim (by norm_num) (sin_half_phase_ne_zero hα₀ hα₁ hkn)

/-- Symmetric non-vanishing denominator lemma with `(k - n)` sign convention. -/
theorem exp_offDiag_phase_sub_ne_one {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {k n : Fin N} (hkn : k ≠ n) :
    Complex.exp (Complex.I * (2 * Real.pi * α * ((k.1 : ℝ) - (n.1 : ℝ)) / N)) ≠ 1 :=
  exp_offDiag_phase_ne_one hα₀ hα₁ hkn.symm

/-- Closed-form geometric-series evaluation of `(sefdmCorrelationMatrixZeroIndexed N α) k n`. -/
theorem sefdmCorrelationMatrixZeroIndexed_offDiag_of_ne_one {N : ℕ} {α : ℝ} {k n : Fin N}
    (hz : Complex.exp (Complex.I * (2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ)) / N)) ≠ 1) :
    sefdmCorrelationMatrixZeroIndexed N α k n = (1 / (N : ℂ)) *
      ((1 - Complex.exp (Complex.I * (2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ))))) /
        (1 - Complex.exp (Complex.I * (2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ)) / N)))) := by
  have hN : 0 < N := Nat.zero_le k.1 |>.trans_lt k.2
  have hNC_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set z : ℂ := Complex.exp (Complex.I * (2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ)) / N))
  have hz_pow : ∀ m : ℕ,
      Complex.exp (Complex.I * (2 * Real.pi * α * (m : ℝ) * ((n.1 : ℝ) - (k.1 : ℝ)) / N)) =
        z ^ m := fun m ↦ by dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; ring
  have hzN : z ^ N = Complex.exp (Complex.I * (2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ)))) := by
    rw [← hz_pow N]; congr 2; rw [Complex.ofReal_natCast]; field_simp [hNC_ne]
  rw [sefdmCorrelationMatrixZeroIndexed_def, Matrix.mul_apply]
  have hsum : (∑ m : Fin N,
        star (sefdmCarrierMatrixZeroIndexed N α m k) * sefdmCarrierMatrixZeroIndexed N α m n) =
      (1 / (N : ℂ)) * ∑ m ∈ Finset.range N, z ^ m := by
    rw [← Fin.sum_univ_eq_sum_range (fun m ↦ z ^ m), Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [conj_carrierZero_mul_carrierZero N α m k n, hz_pow m.1]
  simp only [Matrix.conjTranspose_apply]
  rw [hsum, geom_sum_eq hz, show (z ^ N - 1) / (z - 1) = (1 - z ^ N) / (1 - z) by
    rw [div_eq_div_iff (sub_ne_zero.mpr hz) (sub_ne_zero.mpr hz.symm)]; ring, hzN]

/-- Closed-form geometric-series evaluation of `(sefdmCorrelationMatrix N α) k n`. -/
theorem sefdmCorrelationMatrix_offDiag_of_ne_one {N : ℕ} {α : ℝ} {k n : Fin N}
    (hz : Complex.exp (Complex.I * (2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ)) / N)) ≠ 1) :
    sefdmCorrelationMatrix N α k n = (1 / (N : ℂ)) *
      Complex.exp (Complex.I * (2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ)) / N)) *
      ((1 - Complex.exp (Complex.I * (2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ))))) /
        (1 - Complex.exp (Complex.I * (2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ)) / N)))) := by
  have hrel : sefdmCorrelationMatrix N α k n =
      Complex.exp (Complex.I * (2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ)) / N)) *
        sefdmCorrelationMatrixZeroIndexed N α k n := by
    rw [sefdmCorrelationMatrix_def, sefdmCorrelationMatrixZeroIndexed_def, Matrix.mul_apply,
      Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Matrix.conjTranspose_apply, conj_carrier_mul_carrier,
      conj_carrierZero_mul_carrierZero]
    rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hrel, sefdmCorrelationMatrixZeroIndexed_offDiag_of_ne_one hz]; ring

/-- Sharp closed form for off-diagonal entries of `sefdmCorrelationMatrix N α` (`0 < α ≤ 1`). -/
theorem sefdmCorrelationMatrix_offDiag {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {k n : Fin N} (hkn : k ≠ n) :
    sefdmCorrelationMatrix N α k n = (1 / (N : ℂ)) *
      Complex.exp (Complex.I * (2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ)) / N)) *
      ((1 - Complex.exp (Complex.I * (2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ))))) /
        (1 - Complex.exp (Complex.I * (2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ)) / N)))) :=
  sefdmCorrelationMatrix_offDiag_of_ne_one (exp_offDiag_phase_ne_one hα₀ hα₁ hkn)

/-- Sharp closed form for off-diagonal entries of `sefdmCorrelationMatrixZeroIndexed N α`. -/
theorem sefdmCorrelationMatrixZeroIndexed_offDiag {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {k n : Fin N} (hkn : k ≠ n) :
    sefdmCorrelationMatrixZeroIndexed N α k n = (1 / (N : ℂ)) *
      ((1 - Complex.exp (Complex.I * (2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ))))) /
        (1 - Complex.exp (Complex.I * (2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ)) / N)))) :=
  sefdmCorrelationMatrixZeroIndexed_offDiag_of_ne_one (exp_offDiag_phase_ne_one hα₀ hα₁ hkn)

@[simp] theorem sefdmCorrelationMatrix_one {N : ℕ} (hN : 0 < N) : sefdmCorrelationMatrix N 1 =
  1 := by
  ext k n; by_cases hkn : k = n
  · subst hkn; simp [hN]
  · rw [sefdmCorrelationMatrix_offDiag zero_lt_one le_rfl hkn, Matrix.one_apply_ne hkn,
      show Complex.exp (Complex.I * (2 * Real.pi * (1 : ℝ) * ((n.1 : ℝ) - (k.1 : ℝ)))) = 1 by
        rw [show (Complex.I * (2 * Real.pi * (1 : ℝ) * ((n.1 : ℝ) - (k.1 : ℝ)))) =
          (((n.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow], sub_self, zero_div, mul_zero]
@[simp] theorem mul_conjTranspose_sefdmCarrierMatrix_one {N : ℕ} (hN : 0 < N) :
    sefdmCarrierMatrix N 1 * (sefdmCarrierMatrix N 1).conjTranspose = 1 :=
  mul_eq_one_comm.mp (sefdmCorrelationMatrix_one hN)

private theorem sum_norm_sq_sefdmModulate_complex {N : ℕ} (α : ℝ) (s : Fin N → ℂ) :
    ((∑ m : Fin N, ‖sefdmModulate α s m‖ ^ 2 : ℝ) : ℂ) =
      ∑ k₁ : Fin N, ∑ k₂ : Fin N, star (s k₁) * sefdmCorrelationMatrix N α k₁ k₂ * s k₂ := by
  rw [Complex.ofReal_sum]; simp_rw [norm_sq_cast_eq_star_mul]
  change star (sefdmModulate α s) ⬝ᵥ sefdmModulate α s = _
  rw [sefdmModulate_def, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← sefdmCorrelationMatrix_def, dotProduct, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  simp only [Matrix.vecMul, dotProduct, Finset.sum_mul]; rfl

/-- Parseval norm preservation for OFDM (`α = 1`): time- and frequency-domain energies coincide. -/
theorem sum_norm_sq_sefdmModulate_one {N : ℕ} (s : Fin N → ℂ) :
    (∑ n : Fin N, ‖sefdmModulate 1 s n‖ ^ 2) = ∑ k : Fin N, ‖s k‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · apply Complex.ofReal_injective
    rw [sum_norm_sq_sefdmModulate_complex 1 s, sefdmCorrelationMatrix_one hN, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun k₂ _ hk₂ ↦ by simp [Ne.symm hk₂])
      (fun hk ↦ False.elim (hk (Finset.mem_univ k)))]
    simp only [Matrix.one_apply_eq, mul_one]; rw [← norm_sq_cast_eq_star_mul]

/-- Literally transcribed correlation expression with `(k - n)` phase sign from the source text. -/
noncomputable def paperCorrelationFormula (N : ℕ) (α : ℝ) (k n : Fin N) : ℂ :=
  if k = n then 1
  else (1 / (N : ℂ)) *
    ((1 - Complex.exp (Complex.I * (2 * Real.pi * α * ((k.1 : ℝ) - (n.1 : ℝ))))) /
      (1 - Complex.exp (Complex.I * (2 * Real.pi * α * ((k.1 : ℝ) - (n.1 : ℝ)) / N))))
theorem paperCorrelationFormula_def (N : ℕ) (α : ℝ) (k n : Fin N) :
    paperCorrelationFormula N α k n = if k = n then 1
      else (1 / (N : ℂ)) *
        ((1 - Complex.exp (Complex.I * (2 * Real.pi * α * ((k.1 : ℝ) - (n.1 : ℝ))))) /
          (1 - Complex.exp (Complex.I * (2 * Real.pi * α * ((k.1 : ℝ) - (n.1 : ℝ)) / N)))) := by rfl
@[simp] theorem paperCorrelationFormula_diag (N : ℕ) (α : ℝ) (k : Fin N) :
    paperCorrelationFormula N α k k = 1 := by simp [paperCorrelationFormula]
/-- Off-diagonal evaluation of `paperCorrelationFormula`. -/
theorem paperCorrelationFormula_offDiag {N : ℕ} (α : ℝ) {k n : Fin N} (hkn : k ≠ n) :
    paperCorrelationFormula N α k n = (1 / (N : ℂ)) *
      ((1 - Complex.exp (Complex.I * (2 * Real.pi * α * ((k.1 : ℝ) - (n.1 : ℝ))))) /
        (1 - Complex.exp (Complex.I * (2 * Real.pi * α * ((k.1 : ℝ) - (n.1 : ℝ)) / N)))) := by
  simp [paperCorrelationFormula, hkn]

private theorem paperCorrelationFormula_eq_star_zeroIndexed {N : ℕ} {α : ℝ} (hα₀ : 0 < α)
    (hα₁ : α ≤ 1) {k n : Fin N} (hkn : k ≠ n) :
    paperCorrelationFormula N α k n = star (sefdmCorrelationMatrixZeroIndexed N α k n) := by
  rw [paperCorrelationFormula_offDiag α hkn, sefdmCorrelationMatrixZeroIndexed_offDiag hα₀ hα₁ hkn]
  simp only [star_mul', star_div₀, star_sub, star_one, star_natCast]
  rw [star_exp_I_mul _ (by simp), star_exp_I_mul _ (by simp)]
  congr 2 <;> congr 2 <;> congr 1 <;> ring

private theorem sefdmZero_benchmark_01 :
    sefdmCorrelationMatrixZeroIndexed 12 (3 / 4) ⟨0, by omega⟩ ⟨1, by omega⟩ =
      (1 / 12 : ℂ) *
        ((1 + Complex.I) / (1 - Complex.exp (Complex.I * ((Real.pi / 8 : ℝ) : ℂ)))) := by
  rw [sefdmCorrelationMatrixZeroIndexed_offDiag (by norm_num) (by norm_num) (by decide)]
  have hexp : Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      show (3 * Real.pi / 2 : ℝ) = Real.pi + Real.pi / 2 by ring, Real.cos_add_pi_div_two,
      Real.sin_add_pi_div_two, Real.sin_pi, Real.cos_pi]
    push_cast; ring
  rw [show (2 * (Real.pi : ℂ) * ((3 / 4 : ℝ) : ℂ) *
      ((((⟨1, by omega⟩ : Fin 12).1 : ℝ) : ℂ) - (((⟨0, by omega⟩ : Fin 12).1 : ℝ) : ℂ)) /
      (12 : ℕ)) = ((Real.pi / 8 : ℝ) : ℂ) by norm_num; ring,
    show (2 * (Real.pi : ℂ) * ((3 / 4 : ℝ) : ℂ) *
      ((((⟨1, by omega⟩ : Fin 12).1 : ℝ) : ℂ) - (((⟨0, by omega⟩ : Fin 12).1 : ℝ) : ℂ))) =
      ((3 * Real.pi / 2 : ℝ) : ℂ) by norm_num; ring, hexp]; norm_num

/-- Counterexample at `N = 12`, `α = 3 / 4`, `k = 0`, `n = 1`: `paperCorrelationFormula` differs
from the 1-based `sefdmCorrelationMatrix`. -/
theorem paperCorrelationFormula_ne_sefdmCorrelationMatrix :
    paperCorrelationFormula 12 (3 / 4) ⟨0, by omega⟩ ⟨1, by omega⟩ ≠
      sefdmCorrelationMatrix 12 (3 / 4) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  have hkn : (⟨0, by omega⟩ : Fin 12) ≠ ⟨1, by omega⟩ := by decide
  set w : ℂ := Complex.exp (Complex.I * ((Real.pi / 8 : ℝ) : ℂ))
  have hw_ne_one : w ≠ 1 := by
    convert exp_offDiag_phase_ne_one (N := 12) (α := 3 / 4) (by norm_num) (by norm_num) hkn using 2
    norm_num; ring
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne_one.symm
  have h1sw : 1 - star w ≠ 0 := fun hc ↦ h1w (by simpa using congrArg star hc)
  have hstar_w : star w * w = 1 := by
    change star (Complex.exp (Complex.I * ((Real.pi / 8 : ℝ) : ℂ))) * w = 1
    rw [star_exp_I_mul ((Real.pi / 8 : ℝ) : ℂ) (by simp)]; dsimp [w]; rw [← Complex.exp_add]
    rw [show Complex.I * -((Real.pi / 8 : ℝ) : ℂ) + Complex.I * ((Real.pi / 8 : ℝ) : ℂ) = 0 by
      ring, Complex.exp_zero]
  have htrue : sefdmCorrelationMatrix 12 (3 / 4) ⟨0, by omega⟩ ⟨1, by omega⟩ =
      w * sefdmCorrelationMatrixZeroIndexed 12 (3 / 4) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    rw [sefdmCorrelationMatrix_offDiag (by norm_num) (by norm_num) hkn,
      sefdmCorrelationMatrixZeroIndexed_offDiag (by norm_num) (by norm_num) hkn,
      show Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * ((3 / 4 : ℝ) : ℂ) *
        ((((⟨1, by omega⟩ : Fin 12).1 : ℝ) : ℂ) - (((⟨0, by omega⟩ : Fin 12).1 : ℝ) : ℂ)) /
        (12 : ℕ))) = w by dsimp [w]; congr 2; norm_num; ring]; ring
  rw [paperCorrelationFormula_eq_star_zeroIndexed (by norm_num) (by norm_num) hkn, htrue,
    sefdmZero_benchmark_01]
  change star ((1 / 12 : ℂ) * ((1 + Complex.I) / (1 - w))) ≠
    w * ((1 / 12 : ℂ) * ((1 + Complex.I) / (1 - w)))
  intro heq
  rw [star_mul', show star (1 / 12 : ℂ) = (1 / 12 : ℂ) by norm_num, star_div₀, star_add,
    star_sub, star_one, Complex.star_def, Complex.conj_I, ← Complex.star_def] at heq
  have hdiv := mul_left_cancel₀ (by norm_num : (1 / 12 : ℂ) ≠ 0)
    (heq.trans (mul_left_comm w (1 / 12 : ℂ) _))
  rw [← mul_div_assoc, div_eq_div_iff h1sw h1w] at hdiv
  have hw_mul : w * star w = 1 := by rw [mul_comm, hstar_w]
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hbad : (Complex.I - 1) * (w * (1 - star w)) = (1 + Complex.I) * (w * (1 - star w)) := by
    calc (Complex.I - 1) * (w * (1 - star w))
      _ = (1 + -Complex.I) * (w * star w - w) := by ring
      _ = (1 + -Complex.I) * (1 - w) := by rw [hw_mul]
      _ = w * (1 + Complex.I) * (1 - star w) := hdiv
      _ = (1 + Complex.I) * (w * (1 - star w)) := by ring
  have hbad2 := mul_right_cancel₀ (mul_ne_zero hw_ne h1sw) hbad
  have hre := congrArg Complex.re hbad2
  simp at hre
  norm_num at hre

/-- Counterexample at `N = 12`, `α = 3 / 4`, `k = 0`, `n = 1`: `paperCorrelationFormula` also
differs from the 0-based `sefdmCorrelationMatrixZeroIndexed`. -/
theorem paperCorrelationFormula_ne_sefdmCorrelationMatrixZeroIndexed :
    paperCorrelationFormula 12 (3 / 4) ⟨0, by omega⟩ ⟨1, by omega⟩ ≠
      sefdmCorrelationMatrixZeroIndexed 12 (3 / 4) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  have hkn : (⟨0, by omega⟩ : Fin 12) ≠ ⟨1, by omega⟩ := by decide
  set w : ℂ := Complex.exp (Complex.I * ((Real.pi / 8 : ℝ) : ℂ))
  have hw_ne_one : w ≠ 1 := by
    convert exp_offDiag_phase_ne_one (N := 12) (α := 3 / 4) (by norm_num) (by norm_num) hkn using 2
    norm_num; ring
  have h1w : 1 - w ≠ 0 := sub_ne_zero.mpr hw_ne_one.symm
  have h1w_conj : 1 - star w ≠ 0 := fun hc ↦ h1w (by simpa using congrArg star hc)
  rw [paperCorrelationFormula_eq_star_zeroIndexed (by norm_num) (by norm_num) hkn,
    sefdmZero_benchmark_01]
  change star ((1 / 12 : ℂ) * ((1 + Complex.I) / (1 - w))) ≠
    (1 / 12 : ℂ) * ((1 + Complex.I) / (1 - w))
  intro heq
  rw [star_mul', show star (1 / 12 : ℂ) = (1 / 12 : ℂ) by norm_num, star_div₀, star_add,
    star_sub, star_one, Complex.star_def, Complex.conj_I, ← Complex.star_def] at heq
  have hdiv := mul_left_cancel₀ (by norm_num : (1 / 12 : ℂ) ≠ 0) heq
  rw [div_eq_div_iff h1w_conj h1w] at hdiv
  have hw_trig : w = (Real.cos (Real.pi / 8) : ℂ) + (Real.sin (Real.pi / 8) : ℂ) * Complex.I := by
    dsimp [w]; rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have him := congrArg Complex.im hdiv
  rw [hw_trig] at him
  simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, Complex.I_re,
    Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im] at him
  have hsin_pos : 0 < Real.sin (Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  linarith [Real.cos_le_one (Real.pi / 8)]

/-- The 0-based ICI magnitude agrees identically with `‖paperCorrelationFormula N α k n‖`. -/
theorem norm_sefdmCorrelationMatrixZeroIndexed_eq_norm_paperCorrelationFormula
    {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (k n : Fin N) :
    ‖sefdmCorrelationMatrixZeroIndexed N α k n‖ = ‖paperCorrelationFormula N α k n‖ := by
  have hN : 0 < N := Nat.zero_le k.1 |>.trans_lt k.2
  by_cases hkn : k = n
  · subst hkn; simp [hN]
  · rw [paperCorrelationFormula_eq_star_zeroIndexed hα₀ hα₁ hkn, norm_star]

/-- The 1-based ICI magnitude agrees identically with `‖paperCorrelationFormula N α k n‖`. -/
theorem norm_sefdmCorrelationMatrix_eq_norm_paperCorrelationFormula
    {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (k n : Fin N) :
    ‖sefdmCorrelationMatrix N α k n‖ = ‖paperCorrelationFormula N α k n‖ := by
  have hN : 0 < N := Nat.zero_le k.1 |>.trans_lt k.2
  by_cases hkn : k = n
  · subst hkn; simp [hN]
  · rw [← norm_sefdmCorrelationMatrixZeroIndexed_eq_norm_paperCorrelationFormula hα₀ hα₁ k n,
      sefdmCorrelationMatrix_offDiag hα₀ hα₁ hkn,
      sefdmCorrelationMatrixZeroIndexed_offDiag hα₀ hα₁ hkn]
    have hunit : ‖Complex.exp
        (Complex.I * (2 * (Real.pi : ℂ) * (α : ℂ) * (((n.1 : ℝ) : ℂ) - ((k.1 : ℝ) : ℂ)) /
          (N : ℂ)))‖ = 1 := by
      convert norm_exp_I_mul_ofReal (2 * Real.pi * α * ((n.1 : ℝ) - (k.1 : ℝ)) / N) using 2
      push_cast; ring
    rw [mul_assoc, norm_mul, norm_mul, norm_mul, hunit, one_mul]

/-- Closed-form Dirichlet sine ratio for the off-diagonal ICI magnitude when `0 < α ≤ 1`. -/
theorem norm_sefdmCorrelationMatrix_eq_sin_ratio {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    {k n : Fin N} (hkn : k ≠ n) :
    ‖sefdmCorrelationMatrix N α k n‖ =
      |Real.sin (Real.pi * α * ((k.1 : ℝ) - (n.1 : ℝ)))| /
        (N * |Real.sin (Real.pi * α * ((k.1 : ℝ) - (n.1 : ℝ)) / N)|) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_le k.1 |>.trans_lt k.2)
  rw [norm_sefdmCorrelationMatrix_eq_norm_paperCorrelationFormula hα₀ hα₁ k n,
    paperCorrelationFormula_offDiag α hkn, norm_mul, norm_div, norm_div, norm_one,
    Complex.norm_natCast,
    show Complex.I * (2 * (Real.pi : ℂ) * (α : ℂ) * (((k.1 : ℝ) : ℂ) - ((n.1 : ℝ) : ℂ))) =
      Complex.I * ((2 * Real.pi * α * ((k.1 : ℝ) - (n.1 : ℝ)) : ℝ) : ℂ) by push_cast; ring,
    show Complex.I *
      (2 * (Real.pi : ℂ) * (α : ℂ) * (((k.1 : ℝ) : ℂ) - ((n.1 : ℝ) : ℂ)) / (N : ℂ)) =
      Complex.I * ((2 * Real.pi * α * ((k.1 : ℝ) - (n.1 : ℝ)) / N : ℝ) : ℂ) by push_cast; ring,
    norm_one_sub_exp_I_mul, norm_one_sub_exp_I_mul,
    show (2 * Real.pi * α * ((k.1 : ℝ) - (n.1 : ℝ))) / 2 =
      Real.pi * α * ((k.1 : ℝ) - (n.1 : ℝ)) by ring,
    show (2 * Real.pi * α * ((k.1 : ℝ) - (n.1 : ℝ)) / N) / 2 =
      Real.pi * α * ((k.1 : ℝ) - (n.1 : ℝ)) / N by ring]
  have hsin_ne : |Real.sin (Real.pi * α * ((k.1 : ℝ) - (n.1 : ℝ)) / N)| ≠ 0 :=
    abs_ne_zero.mpr (sin_half_phase_ne_zero hα₀ hα₁ hkn.symm)
  field_simp [hN.ne', hsin_ne]

/-- Toeplitz shift invariance of `sefdmCorrelationMatrix` in the subcarrier separation `k - n`. -/
theorem sefdmCorrelationMatrix_eq_of_sub_eq {N : ℕ} (α : ℝ) {k₁ n₁ k₂ n₂ : Fin N}
    (hsub : (k₁.1 : ℤ) - (n₁.1 : ℤ) = (k₂.1 : ℤ) - (n₂.1 : ℤ)) :
    sefdmCorrelationMatrix N α k₁ n₁ = sefdmCorrelationMatrix N α k₂ n₂ := by
  have hcmp : ((n₁.1 : ℝ) : ℂ) - ((k₁.1 : ℝ) : ℂ) = ((n₂.1 : ℝ) : ℂ) - ((k₂.1 : ℝ) : ℂ) := by
    exact_mod_cast (show (n₁.1 : ℤ) - (k₁.1 : ℤ) = (n₂.1 : ℤ) - (k₂.1 : ℤ) by omega)
  rw [sefdmCorrelationMatrix_def, Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Matrix.conjTranspose_apply, conj_carrier_mul_carrier N α m, hcmp]

/-- `K × K` correlation submatrix coupling subblock `g` with subblock `g'`. -/
noncomputable def correlationSubblock (G K : ℕ) (α : ℝ) (g g' : Fin G) :
    Matrix (Fin K) (Fin K) ℂ :=
  Matrix.of fun ρ₁ ρ₂ ↦
    sefdmCorrelationMatrix (G * K) α (subblockIndex G K g ρ₁) (subblockIndex G K g' ρ₂)
theorem correlationSubblock_def (G K : ℕ) (α : ℝ) (g g' : Fin G) :
    correlationSubblock G K α g g' = Matrix.of fun ρ₁ ρ₂ ↦
      sefdmCorrelationMatrix (G * K) α (subblockIndex G K g ρ₁) (subblockIndex G K g' ρ₂) := by rfl
@[simp] theorem correlationSubblock_apply (G K : ℕ) (α : ℝ) (g g' : Fin G) (ρ₁ ρ₂ : Fin K) :
    correlationSubblock G K α g g' ρ₁ ρ₂ =
      sefdmCorrelationMatrix (G * K) α (subblockIndex G K g ρ₁) (subblockIndex G K g' ρ₂) := by rfl

/-- Canonical intra-subblock `K × K` correlation matrix `C^g`, independent of `g`. -/
noncomputable def sefdmSubblockCorrelationMatrix (G K : ℕ) (α : ℝ) :
    Matrix (Fin K) (Fin K) ℂ :=
  if hG : 0 < G then correlationSubblock G K α ⟨0, hG⟩ ⟨0, hG⟩ else 0
theorem sefdmSubblockCorrelationMatrix_def (G K : ℕ) (α : ℝ) :
    sefdmSubblockCorrelationMatrix G K α =
      if hG : 0 < G then correlationSubblock G K α ⟨0, hG⟩ ⟨0, hG⟩ else 0 := by rfl
@[simp] theorem correlationSubblock_diag_eq (G K : ℕ) (α : ℝ) (g : Fin G) :
    correlationSubblock G K α g g = sefdmSubblockCorrelationMatrix G K α := by
  have hG : 0 < G := Nat.zero_le g.1 |>.trans_lt g.2
  rw [sefdmSubblockCorrelationMatrix_def]; split_ifs
  ext ρ₁ ρ₂; simp only [correlationSubblock_apply]
  apply sefdmCorrelationMatrix_eq_of_sub_eq; simp [val_subblockIndex]
/-- The intra-subblock correlation matrix `sefdmSubblockCorrelationMatrix G K α` is Hermitian. -/
theorem isHermitian_sefdmSubblockCorrelationMatrix (G K : ℕ) (α : ℝ) :
    (sefdmSubblockCorrelationMatrix G K α).IsHermitian := by
  rw [sefdmSubblockCorrelationMatrix_def]; split_ifs with hG
  · exact (isHermitian_sefdmCorrelationMatrix (G * K) α).submatrix (subblockIndex G K ⟨0, hG⟩)
  · exact Matrix.isHermitian_zero

/-- Achievable coded spectral efficiency `(1 / α) * (R * L / K)` in bit/s/Hz. -/
noncomputable def codedSpectralEfficiency (α R : ℝ) (L K : ℕ) : ℝ :=
  (1 / α) * (R * (L : ℝ) / (K : ℝ))
theorem codedSpectralEfficiency_def (α R : ℝ) (L K : ℕ) :
    codedSpectralEfficiency α R L K = (1 / α) * (R * (L : ℝ) / (K : ℝ)) := by rfl
/-- Coded spectral efficiency is strictly positive when `α, R, L, K > 0`. -/
theorem codedSpectralEfficiency_pos {α R : ℝ} {L K : ℕ}
    (hα : 0 < α) (hR : 0 < R) (hL : 0 < L) (hK : 0 < K) :
    0 < codedSpectralEfficiency α R L K := by rw [codedSpectralEfficiency_def]; positivity
/-- Coded spectral efficiency is strictly decreasing (`StrictAntiOn`) in `α` on `(0, ∞)`. -/
theorem codedSpectralEfficiency_strictAntiOn {R : ℝ} {L K : ℕ}
    (hR : 0 < R) (hL : 0 < L) (hK : 0 < K) :
    StrictAntiOn (fun α ↦ codedSpectralEfficiency α R L K) (Set.Ioi 0) :=
  fun α₁ hα₁ _ _ hlt ↦ mul_lt_mul_of_pos_right (one_div_lt_one_div_of_lt hα₁ hlt) (by positivity)
/-- Decreasing `α > 0` strictly increases `codedSpectralEfficiency`. -/
theorem codedSpectralEfficiency_lt_of_lt {α₁ α₂ R : ℝ} {L K : ℕ}
    (hα₁ : 0 < α₁) (hlt : α₁ < α₂) (hR : 0 < R) (hL : 0 < L) (hK : 0 < K) :
    codedSpectralEfficiency α₂ R L K < codedSpectralEfficiency α₁ R L K :=
  codedSpectralEfficiency_strictAntiOn hR hL hK hα₁ (hα₁.trans hlt) hlt

/-- Achievable coded spectral efficiency `(1 / α) * (R * (L₁ + L₂) / K)` of `cb` in bit/s/Hz. -/
noncomputable def SubblockCodebook.spectralEfficiency {K L₁ L₂ : ℕ}
    (cb : SubblockCodebook K L₁ L₂) (α R : ℝ) : ℝ :=
  codedSpectralEfficiency α R (Nat.log 2 cb.patternCount + Nat.log 2 cb.dataCount) K
theorem SubblockCodebook.spectralEfficiency_def {K L₁ L₂ : ℕ}
    (cb : SubblockCodebook K L₁ L₂) (α R : ℝ) : cb.spectralEfficiency α R =
      codedSpectralEfficiency α R (Nat.log 2 cb.patternCount + Nat.log 2 cb.dataCount) K := by rfl
@[simp] theorem SubblockCodebook.spectralEfficiency_eq {K L₁ L₂ : ℕ}
    (cb : SubblockCodebook K L₁ L₂) (α R : ℝ) :
    cb.spectralEfficiency α R = codedSpectralEfficiency α R (L₁ + L₂) K := by
  rw [SubblockCodebook.spectralEfficiency, cb.patternCount_eq, cb.dataCount_eq,
    Nat.log_pow (by decide : 1 < 2), Nat.log_pow (by decide : 1 < 2)]

/-! ### PAPR, expected time-domain sample power, and CCDF statistics -/

/-- Peak sample power `max_n ‖x n‖ ^ 2` of a discrete-time `N`-sample signal (`N > 0`). -/
noncomputable def peakPower {N : ℕ} [NeZero N] (x : Fin N → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun n ↦ ‖x n‖ ^ 2)
/-- Empirical average sample power `(∑ n, ‖x n‖ ^ 2) / N` of an `N`-sample signal. -/
noncomputable def avgSamplePower {N : ℕ} (x : Fin N → ℂ) : ℝ :=
  (∑ n : Fin N, ‖x n‖ ^ 2) / (N : ℝ)
/-- Peak-to-average power ratio `peakPower x / avgSamplePower x` of an `N`-sample signal. -/
noncomputable def papr {N : ℕ} [NeZero N] (x : Fin N → ℂ) : ℝ :=
  peakPower x / avgSamplePower x
theorem peakPower_def {N : ℕ} [NeZero N] (x : Fin N → ℂ) :
    peakPower x = Finset.univ.sup' Finset.univ_nonempty (fun n ↦ ‖x n‖ ^ 2) := by rfl
theorem avgSamplePower_def {N : ℕ} (x : Fin N → ℂ) :
    avgSamplePower x = (∑ n : Fin N, ‖x n‖ ^ 2) / (N : ℝ) := by rfl
theorem papr_def {N : ℕ} [NeZero N] (x : Fin N → ℂ) :
    papr x = peakPower x / avgSamplePower x := by rfl

/-- Every squared sample magnitude `‖x n‖ ^ 2` is bounded above by `peakPower x`. -/
theorem norm_sq_le_peakPower {N : ℕ} [NeZero N] (x : Fin N → ℂ) (n : Fin N) :
    ‖x n‖ ^ 2 ≤ peakPower x := Finset.le_sup' (fun m ↦ ‖x m‖ ^ 2) (Finset.mem_univ n)
/-- Peak sample power is nonnegative. -/
theorem peakPower_nonneg {N : ℕ} [NeZero N] (x : Fin N → ℂ) : 0 ≤ peakPower x :=
  (sq_nonneg _).trans (norm_sq_le_peakPower x ⟨0, NeZero.pos N⟩)
/-- Average sample power is nonnegative. -/
theorem avgSamplePower_nonneg {N : ℕ} (x : Fin N → ℂ) : 0 ≤ avgSamplePower x :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg N)
@[simp] theorem avgSamplePower_pos_iff {N : ℕ} (x : Fin N → ℂ) :
    0 < avgSamplePower x ↔ x ≠ 0 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨by simp [avgSamplePower], fun hx ↦ False.elim (hx (Subsingleton.elim x 0))⟩
  · rw [avgSamplePower_def, div_pos_iff_of_pos_right (Nat.cast_pos.mpr hN)]
    refine ⟨fun hsum h0 ↦ by subst h0; simp at hsum, fun hx ↦ ?_⟩
    obtain ⟨n, hn⟩ : ∃ n : Fin N, x n ≠ 0 := by by_contra! hall; exact hx (funext hall)
    exact Finset.sum_pos' (fun m _ ↦ sq_nonneg ‖x m‖)
      ⟨n, Finset.mem_univ n, pow_pos (norm_pos_iff.mpr hn) 2⟩
/-- Every nonzero signal has `1 ≤ papr x`. -/
theorem one_le_papr {N : ℕ} [NeZero N] {x : Fin N → ℂ} (hx : x ≠ 0) : 1 ≤ papr x := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [papr_def, one_le_div ((avgSamplePower_pos_iff x).mpr hx), avgSamplePower_def, div_le_iff₀ hN]
  calc (∑ n : Fin N, ‖x n‖ ^ 2)
    _ ≤ ∑ _n : Fin N, peakPower x := Finset.sum_le_sum fun n _ ↦ norm_sq_le_peakPower x n
    _ = peakPower x * (N : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
/-- For every `N`-sample signal `x`, `papr x ≤ N`. -/
theorem papr_le_card {N : ℕ} [NeZero N] (x : Fin N → ℂ) : papr x ≤ N := by
  by_cases hx : x = 0
  · subst hx; simp [papr, avgSamplePower]
  · have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    rw [papr_def, div_le_iff₀ ((avgSamplePower_pos_iff x).mpr hx), avgSamplePower_def,
      mul_div_cancel₀ _ hN.ne']
    obtain ⟨n₀, _, hn₀⟩ :=
      Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun n : Fin N ↦ ‖x n‖ ^ 2)
    rw [peakPower_def, hn₀]
    exact Finset.single_le_sum (fun n _ ↦ sq_nonneg ‖x n‖) (Finset.mem_univ n₀)

private theorem norm_sefdmCarrierMatrix_apply {N : ℕ} (α : ℝ) (n k : Fin N) :
    ‖sefdmCarrierMatrix N α n k‖ = 1 / Real.sqrt N := by
  rw [sefdmCarrierMatrix_apply, norm_mul,
    show ‖Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (α : ℂ) *
      ((((n.1 + 1 : ℝ) : ℂ) * ((k.1 + 1 : ℝ) : ℂ))) / (N : ℂ)))‖ = 1 by
      convert norm_exp_I_mul_ofReal (2 * Real.pi * α * ((n.1 + 1 : ℝ) * (k.1 + 1 : ℝ)) / N) using 2
      push_cast; ring, mul_one, norm_div, norm_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg N)]

/-- Cauchy–Schwarz peak-power bound for `sefdmModulate α s` across arbitrary `α : ℝ`. -/
theorem peakPower_sefdmModulate_le_hammingNorm_mul {N : ℕ} [NeZero N] (α : ℝ) (s : Fin N → ℂ) :
    peakPower (sefdmModulate α s) ≤
      (hammingNorm s : ℝ) * ((∑ k : Fin N, ‖s k‖ ^ 2) / (N : ℝ)) := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [peakPower_def]; refine Finset.sup'_le Finset.univ_nonempty _ fun n _ ↦ ?_
  let S_act : Finset (Fin N) := Finset.univ.filter (fun k ↦ s k ≠ 0)
  have hsum_eq : sefdmModulate α s n = ∑ k ∈ S_act, sefdmCarrierMatrix N α n k * s k := by
    rw [sefdmModulate_apply]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    simp only [S_act, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk; simp [hk]
  have hnorm_le : ‖sefdmModulate α s n‖ ≤ (1 / Real.sqrt N) * ∑ k ∈ S_act, ‖s k‖ := by
    calc ‖sefdmModulate α s n‖
      _ ≤ ∑ k ∈ S_act, ‖sefdmCarrierMatrix N α n k * s k‖ := by rw [hsum_eq]; exact norm_sum_le _ _
      _ = (1 / Real.sqrt N) * ∑ k ∈ S_act, ‖s k‖ := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_sefdmCarrierMatrix_apply]
  have hsq_le : ‖sefdmModulate α s n‖ ^ 2 ≤ (1 / (N : ℝ)) * (∑ k ∈ S_act, ‖s k‖) ^ 2 := by
    simpa [mul_pow, div_pow, Real.sq_sqrt hN.le] using pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hcs : (∑ k ∈ S_act, ‖s k‖) ^ 2 ≤ (hammingNorm s : ℝ) * ∑ k ∈ S_act, ‖s k‖ ^ 2 := by
    simpa [S_act, hammingNorm] using
      Finset.sum_mul_sq_le_sq_mul_sq S_act (fun _ ↦ (1 : ℝ)) (fun k ↦ ‖s k‖)
  have hsub_le : (∑ k ∈ S_act, ‖s k‖ ^ 2) ≤ ∑ k : Fin N, ‖s k‖ ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun k ↦ sq_nonneg ‖s k‖
  calc ‖sefdmModulate α s n‖ ^ 2
    _ ≤ (1 / (N : ℝ)) * ((hammingNorm s : ℝ) * ∑ k ∈ S_act, ‖s k‖ ^ 2) :=
        hsq_le.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
    _ ≤ (1 / (N : ℝ)) * ((hammingNorm s : ℝ) * ∑ k : Fin N, ‖s k‖ ^ 2) := by gcongr
    _ = (hammingNorm s : ℝ) * ((∑ k : Fin N, ‖s k‖ ^ 2) / (N : ℝ)) := by ring

/-- For OFDM (`α = 1`), `papr (sefdmModulate 1 s) ≤ hammingNorm s` for every nonzero `s`. -/
theorem papr_ofdm_le_hammingNorm {N : ℕ} [NeZero N] {s : Fin N → ℂ} (hs : s ≠ 0) :
    papr (sefdmModulate 1 s) ≤ hammingNorm s := by
  have havg : avgSamplePower (sefdmModulate 1 s) = avgSamplePower s := by
    rw [avgSamplePower_def, avgSamplePower_def, sum_norm_sq_sefdmModulate_one]
  rw [papr_def, havg, div_le_iff₀ ((avgSamplePower_pos_iff s).mpr hs), avgSamplePower_def]
  exact peakPower_sefdmModulate_le_hammingNorm_mul 1 s

/-- For OFDM (`α = 1`) on concatenated subblocks `concatSubblocks S ≠ 0`, `papr` is bounded above
by the total number of active subcarriers `∑ g, hammingNorm (S g)`. -/
theorem papr_ofdm_concatSubblocks_le_sum_hammingNorm {G K : ℕ} [NeZero (G * K)]
    {S : Fin G → Fin K → ℂ} (hs : concatSubblocks S ≠ 0) :
    papr (sefdmModulate 1 (concatSubblocks S)) ≤ ∑ g : Fin G, hammingNorm (S g) := by
  have h := papr_ofdm_le_hammingNorm hs
  rw [hammingNorm_concatSubblocks] at h
  exact h

/-- For OFDM (`α = 1`) on concatenated subblocks `concatSubblocks S ≠ 0` with at most `K_A`
active subcarriers per subblock, `papr ≤ G * K_A`. -/
theorem papr_ofdm_concatSubblocks_le_mul {G K K_A : ℕ} [NeZero (G * K)]
    {S : Fin G → Fin K → ℂ} (hs : concatSubblocks S ≠ 0)
    (hKA : ∀ g : Fin G, hammingNorm (S g) ≤ K_A) :
    papr (sefdmModulate 1 (concatSubblocks S)) ≤ G * K_A := by
  calc papr (sefdmModulate 1 (concatSubblocks S))
    _ ≤ ∑ g : Fin G, (hammingNorm (S g) : ℝ) :=
        (papr_ofdm_concatSubblocks_le_sum_hammingNorm hs).trans_eq (Nat.cast_sum _ _)
    _ ≤ ∑ _g : Fin G, (K_A : ℝ) := Finset.sum_le_sum fun g _ ↦ Nat.cast_le.mpr (hKA g)
    _ = G * K_A := by simp [Finset.sum_const, nsmul_eq_mul]

/-- When `hammingNorm s = 1`, `papr (sefdmModulate α s) = 1` for every `α : ℝ`. -/
theorem papr_sefdmModulate_eq_one_of_hammingNorm_eq_one {N : ℕ} [NeZero N] (α : ℝ)
    {s : Fin N → ℂ} (hs : hammingNorm s = 1) :
    papr (sefdmModulate α s) = 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [hammingNorm, Finset.card_eq_one] at hs
  obtain ⟨k₀, hk₀⟩ := hs
  have hmem₀ : k₀ ∈ Finset.univ.filter (fun k : Fin N ↦ s k ≠ 0) :=
    hk₀ ▸ Finset.mem_singleton_self k₀
  have hsk₀ : s k₀ ≠ 0 := (Finset.mem_filter.mp hmem₀).2
  have hs_other : ∀ k : Fin N, k ≠ k₀ → s k = 0 := fun k hk ↦ by
    by_contra hne
    exact hk (Finset.mem_singleton.mp (hk₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩))
  have hconst : ∀ n : Fin N, ‖sefdmModulate α s n‖ ^ 2 = ‖s k₀‖ ^ 2 / (N : ℝ) := fun n ↦ by
    rw [sefdmModulate_apply, Finset.sum_eq_single k₀
      (fun k _ hk ↦ by simp [hs_other k hk]) (fun hk ↦ False.elim (hk (Finset.mem_univ k₀))),
      norm_mul, norm_sefdmCarrierMatrix_apply, mul_pow, div_pow, one_pow, Real.sq_sqrt hN.le]
    ring
  have hpeak : peakPower (sefdmModulate α s) = ‖s k₀‖ ^ 2 / (N : ℝ) := by
    rw [peakPower_def]; simp_rw [hconst]; exact Finset.sup'_const Finset.univ_nonempty _
  have havg : avgSamplePower (sefdmModulate α s) = ‖s k₀‖ ^ 2 / (N : ℝ) := by
    rw [avgSamplePower_def]; simp_rw [hconst]
    simp [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hN.ne']
  rw [papr_def, hpeak, havg, div_self (div_pos (pow_pos (norm_pos_iff.mpr hsk₀) 2) hN).ne']

private theorem sum_pi_mul_eq_zero_of_ne {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    {i j : ι} (hij : i ≠ j) (f g : α → ℂ) (hf : ∑ a : α, f a = 0) :
    (∑ p : ι → α, f (p i) * g (p j)) = 0 := by
  let e₁ : (ι → α) ≃ α × ({k : ι // k ≠ i} → α) := Equiv.piSplitAt i (fun _ ↦ α)
  let j' : {k : ι // k ≠ i} := ⟨j, hij.symm⟩
  rw [← e₁.symm.sum_comp]; simp only [Fintype.sum_prod_type]
  have hfactor : ∀ a : α,
      (∑ q : {k : ι // k ≠ i} → α, f (e₁.symm (a, q) i) * g (e₁.symm (a, q) j)) =
        f a * ∑ q : {k : ι // k ≠ i} → α, g (q j') := fun a ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [e₁, j', Equiv.piSplitAt, hij.symm]
  simp_rw [hfactor, ← Finset.sum_mul, hf, zero_mul]

private theorem sum_pi_eval_complex {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (hα : 0 < Fintype.card α) (i : ι) (f : α → ℂ) :
    (∑ p : ι → α, f (p i)) =
      ((∑ a : α, f a) / (Fintype.card α : ℂ)) * ((Fintype.card α : ℂ) ^ Fintype.card ι) := by
  have hne : (Fintype.card α : ℂ) ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr hα.ne')
  have hre := avg_pi_eval hα i (fun a ↦ (f a).re)
  have him := avg_pi_eval hα i (fun a ↦ (f a).im)
  have hc : (∑ p : ι → α, f (p i)) / ((Fintype.card α : ℂ) ^ Fintype.card ι) =
      (∑ a : α, f a) / (Fintype.card α : ℂ) := by
    apply Complex.ext <;> simp only [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.re_sum,
      Complex.im_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, hre, him]
  exact (div_eq_iff hne).mp hc

/-- Expected time-domain sample power identity: for any `α : ℝ`, independent uniform symbols from
`powerScaledConstellation K K_A hK hKA Υ` (zero-mean unit-energy `Υ`) yield expected average
time-domain sample power `1`. -/
theorem expected_sefdm_avgSamplePower_eq_one {G K K_A M : ℕ}
    (hG : 0 < G) (hK : 0 < K) (hKA : 0 < K_A) (hM : 0 < M)
    (α : ℝ) (I : Fin G → Fin K → ZMod 2)
    (hI : ∀ g : Fin G, (activeSubcarriers (I g)).card = K_A)
    {Υ : Constellation M} (hΥ_zero : Υ.IsZeroMean) (hΥ_unit : Υ.IsUnitEnergy) :
    (∑ P : Fin G → Fin K_A → Fin M,
      avgSamplePower
        (sefdmModulate α
          (concatSubblocks fun g ↦
            subblockMap (I g) (hI g)
              (fun ϱ ↦ powerScaledConstellation K K_A hK hKA Υ (P g ϱ))))) /
      (M : ℝ) ^ (G * K_A) = 1 := by
  let Υ' := powerScaledConstellation K K_A hK hKA Υ
  have hΥ'_star : ∑ m : Fin M, star (Υ' m) = 0 := by
    rw [← star_sum, (Constellation.isZeroMean_iff Υ').mp
      (isZeroMean_powerScaledConstellation K K_A hK hKA hΥ_zero), star_zero]
  have hΥ'_diag : (∑ m : Fin M, star (Υ' m) * Υ' m) / (M : ℂ) =
      ((K : ℝ) / (K_A : ℝ) : ℂ) := by
    simp_rw [← norm_sq_cast_eq_star_mul]; rw [← Complex.ofReal_sum]
    have h := avgEnergy_powerScaledConstellation K K_A hK hKA Υ
    rw [Constellation.avgEnergy_def, (Constellation.isUnitEnergy_iff Υ).mp hΥ_unit, mul_one] at h
    exact_mod_cast h
  let actEmb : Fin G × Fin K_A ↪ Fin (G * K) :=
    { toFun := fun u ↦ subblockIndex G K u.1 (activationOrderEmb (I u.1) (hI u.1) u.2)
      inj' := fun ⟨g₁, ϱ₁⟩ ⟨g₂, ϱ₂⟩ h ↦ by
        rcases subblockIndex_eq_iff.mp h with ⟨rfl, hρ⟩
        exact Prod.ext rfl ((activationOrderEmb (I g₁) (hI g₁)).injective hρ) }
  let S_vec (P : Fin G → Fin K_A → Fin M) : Fin (G * K) → ℂ :=
    concatSubblocks fun g ↦ subblockMap (I g) (hI g) (fun ϱ ↦ Υ' (P g ϱ))
  have hS_act : ∀ P u, S_vec P (actEmb u) = Υ' (P u.1 u.2) := fun P ⟨g, ϱ⟩ ↦ by
    change concatSubblocks _ (subblockIndex G K g (activationOrderEmb (I g) (hI g) ϱ)) = _
    rw [concatSubblocks_subblockIndex, subblockMap_apply_active]
  have hS_inact : ∀ P k, k ∉ Finset.univ.map actEmb → S_vec P k = 0 := fun P k hk ↦ by
    obtain ⟨⟨g, ρ⟩, rfl⟩ := (subblockIndexEquiv G K).surjective k
    simp only [subblockIndexEquiv_apply, S_vec, concatSubblocks_subblockIndex]
    refine subblockMap_apply_inactive (I g) (hI g) _ (by_contra fun hne ↦ ?_)
    have hset : ρ ∈ (activeSubcarriers (I g) : Set (Fin K)) :=
      mem_activeSubcarriers.mpr ((zmod_two_eq_one_iff_ne_zero _).mpr hne)
    rw [← range_activationOrderEmb (I g) (hI g)] at hset
    rcases hset with ⟨ϱ, rfl⟩
    exact hk (Finset.mem_map.mpr
      ⟨(g, ϱ), Finset.mem_univ _, (subblockIndexEquiv_apply G K g _).symm⟩)
  have hGK_pos : 0 < G * K := Nat.mul_pos hG hK
  have hGK_R : (0 : ℝ) < (G * K : ℕ) := Nat.cast_pos.mpr hGK_pos
  have hquad : ∀ P, ((∑ n : Fin (G * K), ‖sefdmModulate α (S_vec P) n‖ ^ 2 : ℝ) : ℂ) =
      ∑ u₁ : Fin G × Fin K_A, ∑ u₂ : Fin G × Fin K_A,
        sefdmCorrelationMatrix (G * K) α (actEmb u₁) (actEmb u₂) *
          (star (Υ' (P u₁.1 u₁.2)) * Υ' (P u₂.1 u₂.2)) := fun P ↦ by
    rw [sum_norm_sq_sefdmModulate_complex α (S_vec P)]
    have hsub : ∀ k₁ : Fin (G * K), (∑ k₂ : Fin (G * K),
          star (S_vec P k₁) * sefdmCorrelationMatrix (G * K) α k₁ k₂ * S_vec P k₂) =
        ∑ k₂ ∈ Finset.univ.map actEmb,
          star (S_vec P k₁) * sefdmCorrelationMatrix (G * K) α k₁ k₂ * S_vec P k₂ := fun k₁ ↦
      (Finset.sum_subset (Finset.subset_univ _) fun k₂ _ hk₂ ↦ by simp [hS_inact P k₂ hk₂]).symm
    simp_rw [hsub]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map actEmb))
      (fun k₁ _ hk₁ ↦ by simp [hS_inact P k₁ hk₁]), Finset.sum_map]
    refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun u₂ _ ↦ by rw [hS_act P u₁, hS_act P u₂]; ring
  let eCurry : ((Fin G × Fin K_A) → Fin M) ≃ (Fin G → Fin K_A → Fin M) := Equiv.curry _ _ _
  have hsum_total :
      ((∑ P : Fin G → Fin K_A → Fin M,
        ∑ n : Fin (G * K), ‖sefdmModulate α (S_vec P) n‖ ^ 2 : ℝ) : ℂ) =
        ((G * K : ℕ) : ℂ) * ((M : ℂ) ^ (G * K_A)) := by
    rw [Complex.ofReal_sum]; simp_rw [hquad]; rw [← eCurry.sum_comp, Finset.sum_comm]
    have houter : ∀ u₁ : Fin G × Fin K_A,
        (∑ p : Fin G × Fin K_A → Fin M, ∑ u₂ : Fin G × Fin K_A,
          sefdmCorrelationMatrix (G * K) α (actEmb u₁) (actEmb u₂) *
            (star (Υ' (p u₁)) * Υ' (p u₂))) =
          ((K : ℝ) / (K_A : ℝ) : ℂ) * ((M : ℂ) ^ (G * K_A)) := fun u₁ ↦ by
      rw [Finset.sum_comm]
      have hinner : ∀ u₂ : Fin G × Fin K_A,
          (∑ p : Fin G × Fin K_A → Fin M,
            sefdmCorrelationMatrix (G * K) α (actEmb u₁) (actEmb u₂) *
              (star (Υ' (p u₁)) * Υ' (p u₂))) =
            if u₂ = u₁ then ((K : ℝ) / (K_A : ℝ) : ℂ) * ((M : ℂ) ^ (G * K_A))
            else 0 := fun u₂ ↦ by
        rw [← Finset.mul_sum]; by_cases hu : u₂ = u₁
        · rw [hu, sefdmCorrelationMatrix_diag hGK_pos α (actEmb u₁), one_mul]
          simp only [↓reduceIte]
          have h := sum_pi_eval_complex (ι := Fin G × Fin K_A) (α := Fin M) (by simpa using hM)
            u₁ (fun m ↦ star (Υ' m) * Υ' m)
          simp only [Fintype.card_prod, Fintype.card_fin, hΥ'_diag] at h; exact h
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu,
            sum_pi_mul_eq_zero_of_ne (Ne.symm hu) (fun m ↦ star (Υ' m)) (fun m ↦ Υ' m) hΥ'_star,
            mul_zero]
      simp_rw [hinner]; simp
    have houter' : ∀ u₁ : Fin G × Fin K_A,
        (∑ x : Fin G × Fin K_A → Fin M, ∑ x_1 : Fin G × Fin K_A,
          sefdmCorrelationMatrix (G * K) α (actEmb u₁) (actEmb x_1) *
            (star (Υ' (eCurry x u₁.1 u₁.2)) * Υ' (eCurry x x_1.1 x_1.2))) =
          ((K : ℝ) / (K_A : ℝ) : ℂ) * ((M : ℂ) ^ (G * K_A)) := fun u₁ ↦ by
      simpa [eCurry, Equiv.curry_apply] using houter u₁
    simp_rw [houter', Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    have hKA_ne : (K_A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hKA.ne'
    push_cast; field_simp [hKA_ne]
  have hreal_sum :
      (∑ P : Fin G → Fin K_A → Fin M,
        ∑ n : Fin (G * K), ‖sefdmModulate α (S_vec P) n‖ ^ 2) =
        ((G * K : ℕ) : ℝ) * (M : ℝ) ^ (G * K_A) :=
    Complex.ofReal_injective (by simpa using hsum_total)
  have hMpow_ne : (M : ℝ) ^ (G * K_A) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hM.ne')
  simp_rw [avgSamplePower_def]; rw [← Finset.sum_div]
  change (∑ P : Fin G → Fin K_A → Fin M,
      ∑ n : Fin (G * K), ‖sefdmModulate α (S_vec P) n‖ ^ 2) /
      ((G * K : ℕ) : ℝ) / (M : ℝ) ^ (G * K_A) = 1
  rw [hreal_sum, mul_div_cancel_left₀ _ hGK_R.ne', div_self hMpow_ne]

/-- Expected time-domain sample power identity for any zero-mean `SubblockCodebook` with
uncorrelated distinct subcarriers and average subblock energy `K` under arbitrary SEFDM bandwidth
compression factor `α : ℝ`. -/
theorem expected_codebook_sefdm_avgSamplePower_eq_one {G K L₁ L₂ : ℕ}
    (hG : 0 < G) (hK : 0 < K) (α : ℝ) (cb : SubblockCodebook K L₁ L₂)
    (hzero : ∀ ρ : Fin K,
      ∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount, cb.subblockVector u d ρ = 0)
    (hoff_orth : ∀ ρ₁ ρ₂ : Fin K, ρ₁ ≠ ρ₂ →
      ∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount,
        star (cb.subblockVector u d ρ₁) * cb.subblockVector u d ρ₂ = 0)
    (henergy : (∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount,
      ∑ ρ : Fin K, ‖cb.subblockVector u d ρ‖ ^ 2) /
      (cb.patternCount * cb.dataCount : ℝ) = K) :
    (∑ u : Fin G → Fin cb.patternCount, ∑ d : Fin G → Fin cb.dataCount,
      avgSamplePower (sefdmModulate α (concatSubblocks fun g ↦ cb.subblockVector (u g) (d g)))) /
      ((cb.patternCount * cb.dataCount : ℝ) ^ G) = 1 := by
  let Ω := Fin cb.patternCount × Fin cb.dataCount
  let X (p : Ω) (ρ : Fin K) : ℂ := cb.subblockVector p.1 p.2 ρ
  have hΩ_card : Fintype.card Ω = cb.patternCount * cb.dataCount := by simp [Ω]
  have hΩ_pos : 0 < Fintype.card Ω := by
    rw [hΩ_card]; exact Nat.mul_pos cb.patternCount_pos cb.dataCount_pos
  have hX_star_zero : ∀ ρ : Fin K, ∑ p : Ω, star (X p ρ) = 0 := fun ρ ↦ by
    rw [← star_sum]; simp [Ω, X, Fintype.sum_prod_type, hzero ρ]
  have hX_off_orth : ∀ ρ₁ ρ₂ : Fin K, ρ₁ ≠ ρ₂ →
      ∑ p : Ω, star (X p ρ₁) * X p ρ₂ = 0 := fun ρ₁ ρ₂ hρ ↦ by
    simpa [Ω, X, Fintype.sum_prod_type] using hoff_orth ρ₁ ρ₂ hρ
  have hK_energy :
      (∑ ρ₁ : Fin K, (∑ p : Ω, star (X p ρ₁) * X p ρ₁) / (Fintype.card Ω : ℂ)) = (K : ℂ) := by
    rw [← Finset.sum_div, Finset.sum_comm]
    have hnum : (∑ p : Ω, ∑ ρ₁ : Fin K, star (X p ρ₁) * X p ρ₁) =
        ((∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount,
          ∑ ρ : Fin K, ‖cb.subblockVector u d ρ‖ ^ 2 : ℝ) : ℂ) := by
      simp_rw [← norm_sq_cast_eq_star_mul, ← Complex.ofReal_sum]
      simp [Ω, X, Fintype.sum_prod_type]
    rw [hnum, hΩ_card]; push_cast; exact_mod_cast henergy
  let eProd : (Fin G → Ω) ≃ (Fin G → Fin cb.patternCount) × (Fin G → Fin cb.dataCount) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  have hGK_pos : 0 < G * K := Nat.mul_pos hG hK
  have hGK_R : (0 : ℝ) < (G * K : ℕ) := Nat.cast_pos.mpr hGK_pos
  have hquad : ∀ q : Fin G → Ω,
      ((∑ n : Fin (G * K),
        ‖sefdmModulate α (concatSubblocks fun g ↦ X (q g)) n‖ ^ 2 : ℝ) : ℂ) =
        ∑ g₁ : Fin G, ∑ ρ₁ : Fin K, ∑ g₂ : Fin G, ∑ ρ₂ : Fin K,
          correlationSubblock G K α g₁ g₂ ρ₁ ρ₂ * (star (X (q g₁) ρ₁) * X (q g₂) ρ₂) := fun q ↦ by
    rw [sum_norm_sq_sefdmModulate_complex α (concatSubblocks fun g ↦ X (q g)),
      ← (subblockIndexEquiv G K).sum_comp]
    simp only [Fintype.sum_prod_type, subblockIndexEquiv_apply, concatSubblocks_subblockIndex]
    refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun ρ₁ _ ↦ ?_
    rw [← (subblockIndexEquiv G K).sum_comp]
    simp only [Fintype.sum_prod_type, subblockIndexEquiv_apply, concatSubblocks_subblockIndex,
      correlationSubblock_apply]
    refine Finset.sum_congr rfl fun g₂ _ ↦ Finset.sum_congr rfl fun ρ₂ _ ↦ by ring
  have hsum_total :
      ((∑ q : Fin G → Ω, ∑ n : Fin (G * K),
        ‖sefdmModulate α (concatSubblocks fun g ↦ X (q g)) n‖ ^ 2 : ℝ) : ℂ) =
        ((G * K : ℕ) : ℂ) * ((Fintype.card Ω : ℂ) ^ G) := by
    rw [Complex.ofReal_sum]; simp_rw [hquad]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin G → Ω)))]
    have hinner : ∀ g₁ ρ₁ g₂ ρ₂,
        (∑ q : Fin G → Ω,
          correlationSubblock G K α g₁ g₂ ρ₁ ρ₂ * (star (X (q g₁) ρ₁) * X (q g₂) ρ₂)) =
          if g₁ = g₂ then
            if ρ₁ = ρ₂ then
              ((∑ p : Ω, star (X p ρ₁) * X p ρ₁) / (Fintype.card Ω : ℂ)) *
                ((Fintype.card Ω : ℂ) ^ G)
            else 0
          else 0 :=
      fun g₁ ρ₁ g₂ ρ₂ ↦ by
        rw [← Finset.mul_sum]; by_cases hg : g₁ = g₂
        · subst hg
          have h := sum_pi_eval_complex hΩ_pos g₁ (fun p ↦ star (X p ρ₁) * X p ρ₂)
          rw [h, Fintype.card_fin]; simp only [↓reduceIte]
          by_cases hρ : ρ₁ = ρ₂
          · subst hρ; simp [correlationSubblock_apply, sefdmCorrelationMatrix_diag hGK_pos]
          · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hρ, hX_off_orth ρ₁ ρ₂ hρ,
              zero_div, zero_mul, mul_zero]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hg,
            sum_pi_mul_eq_zero_of_ne hg (fun p ↦ star (X p ρ₁)) (fun p ↦ X p ρ₂)
              (hX_star_zero ρ₁), mul_zero]
    simp_rw [hinner]
    have hsum_in : ∀ g₁ ρ₁, (∑ g₂ : Fin G, ∑ ρ₂ : Fin K,
        if g₁ = g₂ then
          if ρ₁ = ρ₂ then
            ((∑ p : Ω, star (X p ρ₁) * X p ρ₁) / (Fintype.card Ω : ℂ)) *
              ((Fintype.card Ω : ℂ) ^ G)
          else 0
        else 0) =
        ((∑ p : Ω, star (X p ρ₁) * X p ρ₁) / (Fintype.card Ω : ℂ)) *
          ((Fintype.card Ω : ℂ) ^ G) := fun g₁ ρ₁ ↦ by
      rw [Finset.sum_eq_single g₁ (fun g₂ _ hg ↦ by simp [hg.symm])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp
    simp_rw [hsum_in, ← Finset.sum_mul, hK_energy, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  have hreal_sum :
      (∑ u : Fin G → Fin cb.patternCount, ∑ d : Fin G → Fin cb.dataCount,
        ∑ n : Fin (G * K),
          ‖sefdmModulate α (concatSubblocks fun g ↦ cb.subblockVector (u g) (d g)) n‖ ^ 2) =
        ((G * K : ℕ) : ℝ) * (cb.patternCount * cb.dataCount : ℝ) ^ G := by
    have hre : (∑ q : Fin G → Ω, ∑ n : Fin (G * K),
        ‖sefdmModulate α (concatSubblocks fun g ↦ X (q g)) n‖ ^ 2) =
        ((G * K : ℕ) : ℝ) * (cb.patternCount * cb.dataCount : ℝ) ^ G :=
      Complex.ofReal_injective (by simpa [hΩ_card] using hsum_total)
    rw [← Fintype.sum_prod_type', ← eProd.sum_comp]; exact hre
  have hden_ne : (cb.patternCount * cb.dataCount : ℝ) ^ G ≠ 0 := by
    have := cb.patternCount_pos; have := cb.dataCount_pos; positivity
  simp_rw [avgSamplePower_def, ← Finset.sum_div]
  change (∑ u : Fin G → Fin cb.patternCount, ∑ d : Fin G → Fin cb.dataCount,
      ∑ n : Fin (G * K),
        ‖sefdmModulate α (concatSubblocks fun g ↦ cb.subblockVector (u g) (d g)) n‖ ^ 2) /
      ((G * K : ℕ) : ℝ) / (cb.patternCount * cb.dataCount : ℝ) ^ G = 1
  rw [hreal_sum, mul_div_cancel_left₀ _ hGK_R.ne', div_self hden_ne]

/-- Expected time-domain sample power identity for OFDM (`α = 1`) over any `SubblockCodebook`
whose average subblock energy equals `K`. -/
theorem expected_codebook_ofdm_avgSamplePower_eq_one {G K L₁ L₂ : ℕ}
    (hG : 0 < G) (hK : 0 < K) (cb : SubblockCodebook K L₁ L₂)
    (henergy : (∑ u : Fin cb.patternCount, ∑ d : Fin cb.dataCount,
      ∑ ρ : Fin K, ‖cb.subblockVector u d ρ‖ ^ 2) /
      (cb.patternCount * cb.dataCount : ℝ) = K) :
    (∑ u : Fin G → Fin cb.patternCount, ∑ d : Fin G → Fin cb.dataCount,
      avgSamplePower (sefdmModulate 1 (concatSubblocks fun g ↦ cb.subblockVector (u g) (d g)))) /
      ((cb.patternCount * cb.dataCount : ℝ) ^ G) = 1 := by
  let Ω := Fin cb.patternCount × Fin cb.dataCount
  have hΩ_card : Fintype.card Ω = cb.patternCount * cb.dataCount := by simp [Ω]
  have hΩ_pos : 0 < Fintype.card Ω := by
    rw [hΩ_card]; exact Nat.mul_pos cb.patternCount_pos cb.dataCount_pos
  let eProd : (Fin G → Ω) ≃ (Fin G → Fin cb.patternCount) × (Fin G → Fin cb.dataCount) :=
    Equiv.arrowProdEquivProdArrow _ _ _
  have hGK_R : (0 : ℝ) < (G * K : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos hG hK)
  have hblock : ∀ g : Fin G,
      (∑ q : Fin G → Ω, ∑ ρ : Fin K, ‖cb.subblockVector (q g).1 (q g).2 ρ‖ ^ 2) /
        ((cb.patternCount * cb.dataCount : ℝ) ^ G) = (K : ℝ) := fun g ↦ by
    have h := avg_pi_eval hΩ_pos g (fun p : Ω ↦ ∑ ρ : Fin K, ‖cb.subblockVector p.1 p.2 ρ‖ ^ 2)
    simp only [Fintype.card_fin, hΩ_card, Nat.cast_mul] at h
    rw [h]; simpa [Ω, Fintype.sum_prod_type] using henergy
  simp_rw [avgSamplePower_def, sum_norm_sq_sefdmModulate_one, sum_norm_sq_concatSubblocks,
    ← Finset.sum_div]
  rw [← Fintype.sum_prod_type', ← eProd.sum_comp]
  simp only [eProd, Equiv.arrowProdEquivProdArrow_apply]
  rw [div_right_comm, Finset.sum_comm, Finset.sum_div]
  simp_rw [hblock]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_mul]
  exact div_self hGK_R.ne'

/-! ### Complementary cumulative distribution function (CCDF) of PAPR -/

/-- Complementary cumulative distribution function `P.real {ω | γ < Γ ω}`. -/
noncomputable def ccdf {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (Γ : Ω → ℝ) (γ : ℝ) : ℝ := P.real {ω | γ < Γ ω}
theorem ccdf_def {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (Γ : Ω → ℝ) (γ : ℝ) : ccdf P Γ γ = P.real {ω | γ < Γ ω} := by rfl
/-- For a finite measure `P`, `ccdf P Γ` is antitone in the threshold `γ`. -/
theorem ccdf_antitone {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsFiniteMeasure P] (Γ : Ω → ℝ) : Antitone (ccdf P Γ) :=
  fun _ _ hle ↦ MeasureTheory.measureReal_mono fun _ hω ↦ lt_of_le_of_lt hle hω
/-- `ccdf P Γ γ` is always nonnegative. -/
theorem ccdf_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (Γ : Ω → ℝ) (γ : ℝ) : 0 ≤ ccdf P Γ γ := MeasureTheory.measureReal_nonneg
/-- Under a probability measure `P`, `ccdf P Γ γ ≤ 1`. -/
theorem ccdf_le_one {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] (Γ : Ω → ℝ) (γ : ℝ) : ccdf P Γ γ ≤ 1 := by
  rw [ccdf_def, ← MeasureTheory.probReal_univ (μ := P)]
  exact MeasureTheory.measureReal_mono (Set.subset_univ _)
/-- For an `AEMeasurable` random variable `Γ` under a probability measure `P`,
`ccdf P Γ γ = 1 - ProbabilityTheory.cdf (P.map Γ) γ`. -/
theorem ccdf_eq_one_sub_cdf {Ω : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure P] {Γ : Ω → ℝ}
    (hΓ : AEMeasurable Γ P) (γ : ℝ) :
    ccdf P Γ γ = 1 - ProbabilityTheory.cdf (P.map Γ) γ := by
  rw [ProbabilityTheory.cdf_eq_real (P.map Γ) γ,
    MeasureTheory.map_measureReal_apply_of_aemeasurable hΓ measurableSet_Iic, ccdf_def]
  have hcompl : (Γ ⁻¹' Set.Iic γ)ᶜ = {ω | γ < Γ ω} := by ext ω; simp [Set.mem_Iic]
  rw [← hcompl]
  exact MeasureTheory.probReal_compl_eq_one_sub₀ (hΓ.nullMeasurable measurableSet_Iic)
/-- PAPR lower tail bound: if `X ω ≠ 0` a.e. under `P`, `ccdf P (fun ω ↦ papr (X ω)) γ = 1`
for `γ < 1`. -/
theorem ccdf_papr_eq_one_of_lt_one {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure P]
    {N : ℕ} [NeZero N] {X : Ω → Fin N → ℂ} (hX : ∀ᵐ ω ∂P, X ω ≠ 0) {γ : ℝ} (hγ : γ < 1) :
    ccdf P (fun ω ↦ papr (X ω)) γ = 1 := by
  rw [ccdf_def]
  have hae : ({ω | γ < papr (X ω)} : Set Ω) =ᵐ[P] Set.univ := by
    filter_upwards [hX] with ω hω; simp [hγ.trans_le (one_le_papr hω)]
  rw [MeasureTheory.measureReal_congr hae]; simp
/-- PAPR upper tail bound: `ccdf P (fun ω ↦ papr (X ω)) γ = 0` for `γ ≥ N`. -/
theorem ccdf_papr_eq_zero_of_le_card {Ω : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) {N : ℕ} [NeZero N] (X : Ω → Fin N → ℂ)
    {γ : ℝ} (hγ : (N : ℝ) ≤ γ) :
    ccdf P (fun ω ↦ papr (X ω)) γ = 0 := by
  rw [ccdf_def]
  have hempty : ({ω | γ < papr (X ω)} : Set Ω) = ∅ := by
    ext ω; simp [not_lt.mpr ((papr_le_card (X ω)).trans hγ)]
  simp [hempty]

end Papers.arxiv_2204_08213
