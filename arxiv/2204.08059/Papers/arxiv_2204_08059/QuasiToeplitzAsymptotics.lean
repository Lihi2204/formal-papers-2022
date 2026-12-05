module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Zamparo, Massimiliano Semeraro,
   "Large deviations for quadratic functionals of stable Gauss–Markov chains and entropy
   production", arXiv:2204.08059, https://arxiv.org/abs/2204.08059, DOI:
   https://doi.org/10.1063/5.0096315. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_08059.QuasiToeplitz

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Szegő Asymptotics for Bulk Block-Toeplitz Matrices

This module establishes the asymptotic spectral and determinant theory of bulk block-tridiagonal
Toeplitz matrices `hqtBulk D E N` and their matrix symbols `hqtSymbol D E θ` for `arXiv:2204.08059`
under standard Lean axioms:
- continuity, `2π`-periodicity, positive-definiteness, and Fourier quadratic-form representation of
  the matrix symbol `F(θ)` (`inner_hqtBulk_eq_integral_hqtSymbol`);
- Rayleigh monotonicity, symbol-infimum characterization, and block tridiagonal Szegő
  log-determinant asymptotics for the bulk Toeplitz matrices `T_N` (`lem_secondo_part1`,
  `lem_secondo_part2`, `lem_secondo_part3`, `lem_secondo`).

## Main declarations

- `Papers.arxiv_2204_08059.continuous_hqtSymbol`,
  `Papers.arxiv_2204_08059.posDef_hqtSymbol_of_hqtSymbolInf_pos`,
  `Papers.arxiv_2204_08059.inner_hqtBulk_eq_integral_hqtSymbol`
- `Papers.arxiv_2204_08059.lem_secondo_part1`, `Papers.arxiv_2204_08059.lem_secondo_part2`,
  `Papers.arxiv_2204_08059.lem_secondo_part3`, `Papers.arxiv_2204_08059.lem_secondo`

## Source correspondence

- `main.tex` (`arXiv:2204.08059`):
  - Section 2.1 & Appendix D:
    `inner_hqtBulk_eq_integral_hqtSymbol`, `lem_secondo_part1`, `lem_secondo_part2`,
    `lem_secondo_part3`, `lem_secondo`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_08059

open Filter Topology MeasureTheory Complex Matrix
open scoped ENNReal NNReal RealInnerProductSpace ComplexOrder MatrixOrder

/-! ### 1. Symbol Continuity, Positivity, and Fourier Representation -/

section SymbolAndFourier

private lemma inner_toEuclideanLin_eq_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    inner ℂ x (A.toEuclideanLin y) = star x.ofLp ⬝ᵥ (A *ᵥ y.ofLp) := by
  rw [← Matrix.toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.ofLp_toEuclideanCLM, dotProduct_comm]

private lemma toEuclideanLin_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℂ ι) :
    (1 : Matrix ι ι ℂ).toEuclideanLin x = x := by
  ext i; simp

private lemma toEuclideanLin_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    (A + B).toEuclideanLin x = A.toEuclideanLin x + B.toEuclideanLin x := by
  simp [map_add]

private lemma toEuclideanLin_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    (c • A).toEuclideanLin x = c • A.toEuclideanLin x := by
  simp [map_smul]

private lemma intervalIntegral_finset_sum_complex {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℂ} {a b : ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    (∫ θ in a..b, ∑ i ∈ s, f i θ) = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc_i : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have hc_s : Continuous fun θ ↦ ∑ j ∈ s, f j θ := by
      have h := fun j (hj : j ∈ s) ↦ hf j (Finset.mem_insert_of_mem hj)
      fun_prop
    simp only [Finset.sum_insert hi]
    rw [intervalIntegral.integral_add (hc_i.intervalIntegrable a b) (hc_s.intervalIntegrable a b),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Projection extracting the `n`-th block component `z_n ∈ ℂ^d` from `z ∈ (ℂ^d)^N`. -/
def hqtSlice {N d : ℕ} (z : EuclideanSpace ℂ (Fin N × Fin d)) (n : Fin N) :
    EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun a ↦ z.ofLp (n, a)

theorem hqtSlice_def {N d : ℕ} (z : EuclideanSpace ℂ (Fin N × Fin d)) (n : Fin N) :
    hqtSlice z n = WithLp.toLp 2 fun a ↦ z.ofLp (n, a) := by rfl

@[simp]
theorem hqtSlice_ofLp {N d : ℕ} (z : EuclideanSpace ℂ (Fin N × Fin d)) (n : Fin N) (a : Fin d) :
    (hqtSlice z n).ofLp a = z.ofLp (n, a) := by rfl

/-- `2π`-periodicity of the HQT matrix symbol `F(θ) = hqtSymbol D E θ`. -/
theorem hqtSymbol_periodic {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) :
    Function.Periodic (hqtSymbol D E) (2 * Real.pi) := by
  intro θ
  have hpos : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) := by
    have hsplit : Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
        Complex.I * (θ : ℂ) + (1 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hneg : Complex.exp (-Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (θ : ℂ)) := by
    have hsplit : -Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
        -Complex.I * (θ : ℂ) + (-1 : ℤ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hqtSymbol_def, hqtSymbol_def, hpos, hneg]

/-- Continuity of the HQT matrix symbol `θ ↦ hqtSymbol D E θ`. -/
theorem continuous_hqtSymbol {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) :
    Continuous (hqtSymbol D E) := by
  rw [funext (hqtSymbol_def D E)]
  fun_prop

private lemma rayleighMin_eq_zero_of_fin_zero (A : Matrix (Fin 0) (Fin 0) ℂ) :
    rayleighMin A = 0 := by
  have hset : {z : EuclideanSpace ℂ (Fin 0) | z ≠ 0} = ∅ := by
    ext z; simp [Subsingleton.elim z 0]
  simp [rayleighMin_def, hset]

/-- On `[0, 2π]`, the Rayleigh infimum of `hqtSymbol D E θ` is bounded below by `hqtSymbolInf D E`.
-/
theorem rayleighMin_hqtSymbol_ge_hqtSymbolInf {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ)
    {θ : ℝ} (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    hqtSymbolInf D E ≤ rayleighMin (hqtSymbol D E θ) := by
  rw [hqtSymbolInf_def]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine csInf_le ⟨0, ?_⟩ ⟨θ, hθ, rfl⟩
    rintro _ ⟨φ, _, rfl⟩; simp [rayleighMin_eq_zero_of_fin_zero]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    exact csInf_le
      (isCompact_Icc.image (continuous_rayleighMin.comp (continuous_hqtSymbol D E))).bddBelow
      ⟨θ, hθ, rfl⟩

/-- By `2π`-periodicity, `hqtSymbolInf D E ≤ rayleighMin (hqtSymbol D E θ)` holds for every `θ : ℝ`.
-/
theorem hqtSymbolInf_le_rayleighMin_hqtSymbol {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) (θ : ℝ) :
    hqtSymbolInf D E ≤ rayleighMin (hqtSymbol D E θ) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊θ / (2 * Real.pi)⌋
  let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ₀_mem : θ₀ ∈ Set.Icc 0 (2 * Real.pi) := by
    refine ⟨?_, ?_⟩
    · have hmul := mul_le_mul_of_nonneg_right (Int.floor_le (θ / (2 * Real.pi))) hpi.le
      rw [div_mul_cancel₀ _ hpi.ne'] at hmul; dsimp only [θ₀]; linarith
    · have hmul := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (θ / (2 * Real.pi))) hpi
      rw [div_mul_cancel₀ _ hpi.ne', add_mul, one_mul] at hmul; dsimp only [θ₀]; linarith
  have hper : hqtSymbol D E θ = hqtSymbol D E θ₀ := by
    have heq : θ = θ₀ + (k : ℝ) * (2 * Real.pi) := by dsimp only [θ₀]; ring
    rw [heq]; simpa using (hqtSymbol_periodic D E).int_mul k θ₀
  rw [hper]
  exact rayleighMin_hqtSymbol_ge_hqtSymbolInf D E hθ₀_mem

/-- If `D` is Hermitian and `0 < hqtSymbolInf D E`, then `hqtSymbol D E θ` is positive-definite for
all `θ : ℝ`. -/
theorem posDef_hqtSymbol_of_hqtSymbolInf_pos {d : ℕ} [NeZero d]
    {D E : Matrix (Fin d) (Fin d) ℂ} (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E) (θ : ℝ) :
    (hqtSymbol D E θ).PosDef := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  exact (posDef_iff_rayleighMin_pos (isHermitian_hqtSymbol hD E θ)).mpr
    (lt_of_lt_of_le hf (hqtSymbolInf_le_rayleighMin_hqtSymbol D E θ))

/-- Invertibility of `hqtSymbol D E θ` when `D` is Hermitian and `0 < hqtSymbolInf D E`. -/
theorem isUnit_hqtSymbol_of_hqtSymbolInf_pos {d : ℕ} [NeZero d]
    {D E : Matrix (Fin d) (Fin d) ℂ} (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E) (θ : ℝ) :
    IsUnit (hqtSymbol D E θ) :=
  (posDef_hqtSymbol_of_hqtSymbolInf_pos hD hf θ).isUnit

/-- Continuity of `θ ↦ (hqtSymbol D E θ)⁻¹` when `D` is Hermitian and `0 < hqtSymbolInf D E`. -/
theorem continuous_inv_hqtSymbol {d : ℕ} [NeZero d] {D E : Matrix (Fin d) (Fin d) ℂ}
    (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E) :
    Continuous fun θ : ℝ ↦ (hqtSymbol D E θ)⁻¹ := by
  have hdet_ne : ∀ θ : ℝ, (hqtSymbol D E θ).det ≠ 0 := fun θ ↦
    ne_of_gt (posDef_hqtSymbol_of_hqtSymbolInf_pos hD hf θ).det_pos
  have heq : (fun θ : ℝ ↦ (hqtSymbol D E θ)⁻¹) =
      fun θ : ℝ ↦ ((hqtSymbol D E θ).det)⁻¹ • (hqtSymbol D E θ).adjugate := by
    ext θ a b; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact ((continuous_hqtSymbol D E).matrix_det.inv₀ hdet_ne).smul
    (continuous_hqtSymbol D E).matrix_adjugate

/-- Continuity of `θ ↦ Real.log (hqtSymbol D E θ).det.re` when `D` is Hermitian and
`0 < hqtSymbolInf D E`. -/
theorem continuous_log_det_hqtSymbol {d : ℕ} [NeZero d] {D E : Matrix (Fin d) (Fin d) ℂ}
    (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E) :
    Continuous fun θ : ℝ ↦ Real.log (hqtSymbol D E θ).det.re := by
  refine (Complex.continuous_re.comp (continuous_hqtSymbol D E).matrix_det).log fun θ ↦ ne_of_gt ?_
  exact (Complex.pos_iff.mp (posDef_hqtSymbol_of_hqtSymbolInf_pos hD hf θ).det_pos).1

private lemma inv_two_pi_mul_integral_exp_int (k : ℤ) :
    ((2 * Real.pi : ℝ)⁻¹ : ℂ) *
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
    if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    simp only [↓reduceIte, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, real_smul, mul_one]
    push_cast; field_simp [hpi]
  · simp only [hk, ↓reduceIte]
    set c : ℂ := Complex.I * (k : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hexp : c * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp only [c]; push_cast; ring
    rw [integral_exp_mul_complex hc, hexp, Complex.exp_int_mul_two_pi_mul_I,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div, mul_zero]

/-- Fourier representation of the quadratic/sesquilinear form of the bulk block-Toeplitz matrix
`T_N = hqtBulk D E N` in terms of its matrix symbol `F(θ) = hqtSymbol D E θ`. -/
theorem inner_hqtBulk_eq_integral_hqtSymbol {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ)
    (N : ℕ) (ζ z : EuclideanSpace ℂ (Fin N × Fin d)) :
    inner ℂ ζ ((hqtBulk D E N).toEuclideanLin z) =
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        inner ℂ
          (∑ n : Fin N, Complex.exp (-Complex.I * ((n.1 + 1 : ℕ) : ℂ) * (θ : ℂ)) • hqtSlice ζ n)
          ((hqtSymbol D E θ).toEuclideanLin
            (∑ n : Fin N,
              Complex.exp (-Complex.I * ((n.1 + 1 : ℕ) : ℂ) * (θ : ℂ)) • hqtSlice z n)) := by
  let e : Fin N → ℝ → ℂ := fun n θ ↦ Complex.exp (-Complex.I * ((n.1 + 1 : ℕ) : ℂ) * (θ : ℂ))
  have hstar_mul : ∀ (m n : Fin N) (θ : ℝ), star (e m θ) * e n θ =
      Complex.exp (Complex.I * (((m.1 : ℤ) - (n.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
    intro m n θ; dsimp only [e]; rw [RCLike.star_def, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (-Complex.I * ((m.1 + 1 : ℕ) : ℂ) * (θ : ℂ)) =
        Complex.I * ((m.1 + 1 : ℕ) : ℂ) * (θ : ℂ) := by simp
    rw [hconj, ← Complex.exp_add]; congr 1; push_cast; ring
  have hterm : ∀ m n : Fin N,
      ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        star (e m θ) * e n θ *
          inner ℂ (hqtSlice ζ m) ((hqtSymbol D E θ).toEuclideanLin (hqtSlice z n))) =
      if m.1 = n.1 then inner ℂ (hqtSlice ζ m) (D.toEuclideanLin (hqtSlice z n))
      else if m.1 + 1 = n.1 then inner ℂ (hqtSlice ζ m) (Eᴴ.toEuclideanLin (hqtSlice z n))
      else if n.1 + 1 = m.1 then inner ℂ (hqtSlice ζ m) (E.toEuclideanLin (hqtSlice z n))
      else 0 := by
    intro m n
    set k : ℤ := (m.1 : ℤ) - (n.1 : ℤ)
    set cE := inner ℂ (hqtSlice ζ m) (E.toEuclideanLin (hqtSlice z n))
    set cD := inner ℂ (hqtSlice ζ m) (D.toEuclideanLin (hqtSlice z n))
    set cEh := inner ℂ (hqtSlice ζ m) (Eᴴ.toEuclideanLin (hqtSlice z n))
    let g1 : ℝ → ℂ := fun θ ↦ cE * Complex.exp (Complex.I * ((k - 1 : ℤ) : ℂ) * (θ : ℂ))
    let g2 : ℝ → ℂ := fun θ ↦ cD * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))
    let g3 : ℝ → ℂ := fun θ ↦ cEh * Complex.exp (Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ))
    have hfun : (fun θ : ℝ ↦ star (e m θ) * e n θ *
        inner ℂ (hqtSlice ζ m) ((hqtSymbol D E θ).toEuclideanLin (hqtSlice z n))) =
        fun θ : ℝ ↦ (g1 θ + g2 θ) + g3 θ := by
      ext θ
      rw [hstar_mul, hqtSymbol_def, toEuclideanLin_add, toEuclideanLin_add, toEuclideanLin_smul,
        toEuclideanLin_smul, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
      dsimp only [g1, g2, g3, cE, cD, cEh]
      have he1 : Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) =
          Complex.exp (Complex.I * ((k - 1 : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) =
          Complex.exp (Complex.I * ((k + 1 : ℤ) : ℂ) * (θ : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination (cE * he1) + (cEh * he2)
    have hc1 : Continuous g1 := by fun_prop
    have hc2 : Continuous g2 := by fun_prop
    have hc3 : Continuous g3 := by fun_prop
    have hc12 : Continuous fun θ : ℝ ↦ g1 θ + g2 θ := hc1.add hc2
    rw [hfun, intervalIntegral.integral_add (hc12.intervalIntegrable _ _)
      (hc3.intervalIntegrable _ _),
      intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)]
    dsimp only [g1, g2, g3]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, show ∀ z0 w1 w2 w3 : ℂ,
        z0 * (cE * w1 + cD * w2 + cEh * w3) = cE * (z0 * w1) + cD * (z0 * w2) + cEh * (z0 * w3)
        from fun _ _ _ _ ↦ by ring,
      inv_two_pi_mul_integral_exp_int (k - 1), inv_two_pi_mul_integral_exp_int k,
      inv_two_pi_mul_integral_exp_int (k + 1)]
    by_cases h0 : m.1 = n.1
    · have hk0 : k = 0 := by dsimp only [k]; omega
      rw [hk0]; simp [h0]
    · by_cases h1 : m.1 + 1 = n.1
      · have hk1 : k = -1 := by dsimp only [k]; omega
        rw [hk1]; simp [h0, h1]
      · by_cases h2 : n.1 + 1 = m.1
        · have hk1 : k = 1 := by dsimp only [k]; omega
          rw [hk1]; simp [h0, h1, h2]
        · have hk0 : k ≠ 0 := by dsimp only [k]; omega
          have hkm1 : k - 1 ≠ 0 := by dsimp only [k]; omega
          have hkp1 : k + 1 ≠ 0 := by dsimp only [k]; omega
          simp [h0, h1, h2, hk0, hkm1, hkp1]
  have hintegrand : ∀ θ : ℝ, inner ℂ (∑ n : Fin N, e n θ • hqtSlice ζ n)
      ((hqtSymbol D E θ).toEuclideanLin (∑ n : Fin N, e n θ • hqtSlice z n)) =
      ∑ m : Fin N, ∑ n : Fin N, star (e m θ) * e n θ *
        inner ℂ (hqtSlice ζ m) ((hqtSymbol D E θ).toEuclideanLin (hqtSlice z n)) := fun θ ↦ by
    rw [map_sum, sum_inner]; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [inner_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [map_smul, inner_smul_left, inner_smul_right, RCLike.star_def, ← mul_assoc]
  have hcont_mn : ∀ m n : Fin N, Continuous fun θ : ℝ ↦ star (e m θ) * e n θ *
      inner ℂ (hqtSlice ζ m) ((hqtSymbol D E θ).toEuclideanLin (hqtSlice z n)) := by
    intro m n
    have hmat : Continuous fun θ : ℝ ↦
        inner ℂ (hqtSlice ζ m) ((hqtSymbol D E θ).toEuclideanLin (hqtSlice z n)) := by
      rw [show (fun θ : ℝ ↦
          inner ℂ (hqtSlice ζ m) ((hqtSymbol D E θ).toEuclideanLin (hqtSlice z n))) =
          fun θ : ℝ ↦ ∑ a : Fin d, star ((hqtSlice ζ m).ofLp a) *
            ∑ b : Fin d, hqtSymbol D E θ a b * (hqtSlice z n).ofLp b by
        ext θ; simp [inner_toEuclideanLin_eq_dot, dotProduct, mulVec]]
      have hF := fun a b ↦ (continuous_hqtSymbol D E).matrix_elem a b
      fun_prop
    have he_m : Continuous (e m) := by dsimp only [e]; fun_prop
    have he_n : Continuous (e n) := by dsimp only [e]; fun_prop
    exact ((continuous_star.comp he_m).mul he_n).mul hmat
  have hrhs : ((2 * Real.pi : ℝ)⁻¹ : ℂ) * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      inner ℂ (∑ n : Fin N, e n θ • hqtSlice ζ n)
        ((hqtSymbol D E θ).toEuclideanLin (∑ n : Fin N, e n θ • hqtSlice z n))) =
      ∑ m : Fin N, ∑ n : Fin N, ((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        star (e m θ) * e n θ *
          inner ℂ (hqtSlice ζ m) ((hqtSymbol D E θ).toEuclideanLin (hqtSlice z n)) := by
    simp only [hintegrand]
    rw [intervalIntegral_finset_sum_complex Finset.univ fun m _ ↦ by
      have h := hcont_mn m; fun_prop, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [intervalIntegral_finset_sum_complex Finset.univ fun n _ ↦ hcont_mn m n, Finset.mul_sum]
  rw [hrhs]; simp only [hterm]; rw [inner_toEuclideanLin_eq_dot]
  simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [show (∑ a : Fin d, star (ζ.ofLp (m, a)) *
      ∑ n : Fin N, ∑ b : Fin d, hqtBulk D E N (m, a) (n, b) * z.ofLp (n, b)) =
      ∑ n : Fin N, ∑ a : Fin d, ∑ b : Fin d,
        star (ζ.ofLp (m, a)) * (hqtBulk D E N (m, a) (n, b) * z.ofLp (n, b)) by
    simp_rw [Finset.mul_sum]; exact Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h0 : m.1 = n.1
  · simp [h0, hqtBulk_apply, inner_toEuclideanLin_eq_dot, dotProduct, mulVec, Finset.mul_sum]
  · by_cases h1 : m.1 + 1 = n.1
    · simp [h0, h1, hqtBulk_apply, inner_toEuclideanLin_eq_dot, dotProduct, mulVec, Finset.mul_sum]
    · by_cases h2 : n.1 + 1 = m.1
      · simp [h0, h1, h2, hqtBulk_apply, inner_toEuclideanLin_eq_dot, dotProduct, mulVec,
          Finset.mul_sum]
      · simp [h0, h1, h2, hqtBulk_apply]

private lemma parseval_hqtSlice {d : ℕ} (N : ℕ) (z : EuclideanSpace ℂ (Fin N × Fin d)) :
    (2 * Real.pi)⁻¹ * (∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖∑ n : Fin N, Complex.exp (-Complex.I * ((n.1 + 1 : ℕ) : ℂ) * (θ : ℂ)) • hqtSlice z n‖ ^ 2) =
    ‖z‖ ^ 2 := by
  have hbulk1 : hqtBulk (1 : Matrix (Fin d) (Fin d) ℂ) 0 N = 1 := by
    ext ⟨i, a⟩ ⟨j, b⟩; rw [hqtBulk_apply]
    by_cases hij : i.1 = j.1
    · obtain rfl := Fin.ext hij; simp [Matrix.one_apply]
    · rw [Matrix.one_apply_ne fun h ↦ hij (congr_arg Fin.val (Prod.mk.inj h).1)]
      simp only [hij, ↓reduceIte]; split_ifs <;> simp
  have hsym1 : ∀ θ : ℝ, hqtSymbol (1 : Matrix (Fin d) (Fin d) ℂ) 0 θ = 1 := fun _ ↦ by
    simp [hqtSymbol_def]
  have htf := congr_arg Complex.re
    (inner_hqtBulk_eq_integral_hqtSymbol (1 : Matrix (Fin d) (Fin d) ℂ) 0 N z z)
  simp only [hbulk1, hsym1, toEuclideanLin_one] at htf
  rw [show (inner ℂ z z).re = ‖z‖ ^ 2 by simp [inner_self_eq_norm_sq_to_K, sq]] at htf
  let φ : ℝ → ℝ := fun θ ↦
    ‖∑ n : Fin N, Complex.exp (-Complex.I * ((n.1 + 1 : ℕ) : ℂ) * (θ : ℂ)) • hqtSlice z n‖ ^ 2
  have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      inner ℂ (∑ n : Fin N, Complex.exp (-Complex.I * ((n.1 + 1 : ℕ) : ℂ) * (θ : ℂ)) • hqtSlice z n)
        (∑ n : Fin N, Complex.exp (-Complex.I * ((n.1 + 1 : ℕ) : ℂ) * (θ : ℂ)) • hqtSlice z n)) =
      ((∫ θ in (0 : ℝ)..(2 * Real.pi), φ θ : ℝ) : ℂ) := by
    rw [show (fun θ : ℝ ↦ inner ℂ
        (∑ n : Fin N, Complex.exp (-Complex.I * ((n.1 + 1 : ℕ) : ℂ) * (θ : ℂ)) • hqtSlice z n)
        (∑ n : Fin N, Complex.exp (-Complex.I * ((n.1 + 1 : ℕ) : ℂ) * (θ : ℂ)) • hqtSlice z n)) =
        fun θ : ℝ ↦ (φ θ : ℂ) by
          ext θ; dsimp only [φ]; rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl,
      intervalIntegral.integral_ofReal]
  rw [hint_eq, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re] at htf
  exact htf.symm

end SymbolAndFourier

/-! ### 2. Bulk Rayleigh Monotonicity and Block Tridiagonal Szegő Limit -/

section BulkRayleigh

/-- Monotonicity of the Rayleigh infimum of `hqtBulk D E N`: `r(T_{N+1}) ≤ r(T_N)` for `N ≥ 1`. -/
theorem rayleighMin_hqtBulk_antitone {d : ℕ} [NeZero d]
    (D E : Matrix (Fin d) (Fin d) ℂ) {N : ℕ} (hN : 1 ≤ N) :
    rayleighMin (hqtBulk D E (N + 1)) ≤ rayleighMin (hqtBulk D E N) := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  have : Nonempty (Fin N × Fin d) := inferInstance
  rw [le_rayleighMin_iff]
  intro z
  let ζ : EuclideanSpace ℂ (Fin (N + 1) × Fin d) :=
    WithLp.toLp 2 fun (i, a) ↦ if hi : i.1 < N then z.ofLp (⟨i.1, hi⟩, a) else 0
  have hnorm : ‖ζ‖ ^ 2 = ‖z‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    have hlast : ∑ a : Fin d, ‖ζ.ofLp (Fin.last N, a)‖ ^ 2 = 0 := by simp [ζ]
    rw [hlast, add_zero]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ by simp [ζ, k.2]
  have hinner : inner ℂ ζ ((hqtBulk D E (N + 1)).toEuclideanLin ζ) =
      inner ℂ z ((hqtBulk D E N).toEuclideanLin z) := by
    rw [inner_toEuclideanLin_eq_dot, inner_toEuclideanLin_eq_dot]
    simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_castSucc]
    have hlast_split : (∑ a : Fin d, star (ζ.ofLp (Fin.last N, a)) *
        (∑ j : Fin N, ∑ b : Fin d,
          hqtBulk D E (N + 1) (Fin.last N, a) (j.castSucc, b) * ζ.ofLp (j.castSucc, b) +
        ∑ b : Fin d, hqtBulk D E (N + 1) (Fin.last N, a) (Fin.last N, b) *
          ζ.ofLp (Fin.last N, b))) = 0 := by simp [ζ]
    rw [hlast_split, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
    have hζi : ζ.ofLp (i.castSucc, a) = z.ofLp (i, a) := by simp [ζ]
    have hlast2 : ∑ b : Fin d,
        hqtBulk D E (N + 1) (i.castSucc, a) (Fin.last N, b) * ζ.ofLp (Fin.last N, b) = 0 := by
      simp [ζ]
    rw [hζi, hlast2, add_zero]
    refine congr_arg _ (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_)
    have hζj : ζ.ofLp (j.castSucc, b) = z.ofLp (j, b) := by simp [ζ]
    rw [hζj, hqtBulk_apply, hqtBulk_apply]; rfl
  have hle := rayleighMin_mul_norm_sq_le (hqtBulk D E (N + 1)) ζ
  rwa [hnorm, hinner] at hle

private lemma rayleighMin_hqtBulk_le_of_le {d : ℕ} [NeZero d]
    (D E : Matrix (Fin d) (Fin d) ℂ) {N M : ℕ} (hN : 1 ≤ N) (hNM : N ≤ M) :
    rayleighMin (hqtBulk D E M) ≤ rayleighMin (hqtBulk D E N) := by
  induction M, hNM using Nat.le_induction with
  | base => exact le_rfl
  | succ k hNk ih => exact le_trans (rayleighMin_hqtBulk_antitone D E (le_trans hN hNk)) ih

/-- Subsequence Rayleigh monotonicity for bulk block Toeplitz matrices: if
`rayleighMin (hqtBulk D E (Ns k)) ≥ t` along a diverging sequence `Ns` of positive integers, then
`rayleighMin (hqtBulk D E N) ≥ t` for every `N ≥ 1`. -/
theorem lem_secondo_part1 {d : ℕ} [NeZero d] (D E : Matrix (Fin d) (Fin d) ℂ) {t : ℝ}
    (hsub : ∃ Ns : ℕ → ℕ, Tendsto Ns atTop atTop ∧
      ∀ k : ℕ, 1 ≤ Ns k ∧ t ≤ rayleighMin (hqtBulk D E (Ns k))) :
    ∀ N : ℕ, 1 ≤ N → t ≤ rayleighMin (hqtBulk D E N) := by
  rcases hsub with ⟨Ns, hNs_top, hNs_bound⟩
  intro N hN
  obtain ⟨k, hk⟩ := (hNs_top.eventually_ge_atTop N).exists
  exact le_trans (hNs_bound k).2 (rayleighMin_hqtBulk_le_of_le D E hN hk)

/-- Spectral-symbol characterization of uniform bulk Rayleigh lower bounds:
`rayleighMin (hqtBulk D E N) ≥ t` for all `N ≥ 1` if and only if `hqtSymbolInf D E ≥ t`. -/
theorem lem_secondo_part2 {d : ℕ} [NeZero d] (D E : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    (∀ N : ℕ, 1 ≤ N → t ≤ rayleighMin (hqtBulk D E N)) ↔ t ≤ hqtSymbolInf D E := by
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  constructor
  · intro hbulk
    rw [hqtSymbolInf_def]
    refine le_csInf ((Set.nonempty_Icc.mpr (by positivity : (0 : ℝ) ≤ 2 * Real.pi)).image _) ?_
    rintro _ ⟨θ, _, rfl⟩
    refine le_rayleighMin_iff.mpr fun u ↦ ?_
    let valD : ℝ := (inner ℂ u (D.toEuclideanLin u)).re
    let valE : ℝ := (inner ℂ u
      ((Complex.exp (-Complex.I * (θ : ℂ)) • E +
        Complex.exp (Complex.I * (θ : ℂ)) • Eᴴ).toEuclideanLin u)).re
    have hstep : ∀ N : ℕ, t * ‖u‖ ^ 2 ≤ valD + ((N : ℝ) / ((N + 1 : ℕ) : ℝ)) * valE := by
      intro N
      set M := N + 1
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      let sM : ℂ := (((M : ℝ).sqrt)⁻¹ : ℂ)
      let z : EuclideanSpace ℂ (Fin M × Fin d) :=
        WithLp.toLp 2 fun (i, a) ↦ sM * Complex.exp (Complex.I * (i.1 : ℂ) * (θ : ℂ)) * u.ofLp a
      have hexp_norm : ∀ i : Fin M, ‖Complex.exp (Complex.I * (i.1 : ℂ) * (θ : ℂ))‖ = 1 := by
        intro i
        have heq : Complex.I * (i.1 : ℂ) * (θ : ℂ) = (((i.1 : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [heq]; exact Complex.norm_exp_ofReal_mul_I _
      have hnorm_z : ‖z‖ ^ 2 = ‖u‖ ^ 2 := by
        have hblock : ∀ i : Fin M,
            ∑ a : Fin d, ‖sM * Complex.exp (Complex.I * (i.1 : ℂ) * (θ : ℂ)) * u.ofLp a‖ ^ 2 =
              (M : ℝ)⁻¹ * ‖u‖ ^ 2 := by
          intro i
          simp only [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [norm_mul, norm_mul, hexp_norm i, mul_one, mul_pow]
          have hsM : ‖sM‖ ^ 2 = (M : ℝ)⁻¹ := by
            dsimp only [sM]
            rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
              Real.sq_sqrt hM_pos.le]
          rw [hsM]
        rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
        simp only [z, hblock, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
      have hstar_sM : star sM * sM = ((M : ℝ)⁻¹ : ℂ) := by
        dsimp only [sM]
        rw [RCLike.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul,
          ← sq, inv_pow, Real.sq_sqrt hM_pos.le, Complex.ofReal_inv]
      have hfactor : ∀ (i j : Fin M) (K : Matrix (Fin d) (Fin d) ℂ),
          (∑ a : Fin d, ∑ b : Fin d, star (z.ofLp (i, a)) * (K a b * z.ofLp (j, b))) =
          ((M : ℝ)⁻¹ : ℂ) *
            Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
            inner ℂ u (K.toEuclideanLin u) := by
        intro i j K
        have hphase : star (Complex.exp (Complex.I * (i.1 : ℂ) * (θ : ℂ))) *
            Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ)) =
            Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) := by
          rw [RCLike.star_def, ← Complex.exp_conj]
          have hc : (starRingEnd ℂ) (Complex.I * (i.1 : ℂ) * (θ : ℂ)) =
              -Complex.I * (i.1 : ℂ) * (θ : ℂ) := by simp
          rw [hc, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [inner_toEuclideanLin_eq_dot]
        simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        change star (sM * Complex.exp (Complex.I * (i.1 : ℂ) * (θ : ℂ)) * u.ofLp a) *
            (K a b * (sM * Complex.exp (Complex.I * (j.1 : ℂ) * (θ : ℂ)) * u.ofLp b)) = _
        rw [star_mul, star_mul]
        linear_combination
          ((K a b * u.ofLp b) * star (u.ofLp a) *
            Complex.exp (Complex.I * (((j.1 : ℤ) - (i.1 : ℤ) : ℤ) : ℂ) * (θ : ℂ))) * hstar_sM +
          (star sM * sM) * (K a b * u.ofLp b) * star (u.ofLp a) * hphase
      have hquad : inner ℂ z ((hqtBulk D E M).toEuclideanLin z) = inner ℂ u (D.toEuclideanLin u) +
          (((N : ℝ) / (M : ℝ) : ℝ) : ℂ) * inner ℂ u
            ((Complex.exp (-Complex.I * (θ : ℂ)) • E +
              Complex.exp (Complex.I * (θ : ℂ)) • Eᴴ).toEuclideanLin u) := by
        rw [inner_toEuclideanLin_eq_dot]
        simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type]
        have hswap : ∀ i : Fin M, (∑ a : Fin d, star (z.ofLp (i, a)) *
            ∑ j : Fin M, ∑ b : Fin d, hqtBulk D E M (i, a) (j, b) * z.ofLp (j, b)) =
            ∑ j : Fin M, ∑ a : Fin d, ∑ b : Fin d,
              star (z.ofLp (i, a)) * (hqtBulk D E M (i, a) (j, b) * z.ofLp (j, b)) := fun _ ↦ by
          simp_rw [Finset.mul_sum]; exact Finset.sum_comm
        simp_rw [hswap]
        let tD := ((M : ℝ)⁻¹ : ℂ) * inner ℂ u (D.toEuclideanLin u)
        let tEh := ((M : ℝ)⁻¹ : ℂ) *
          (Complex.exp (Complex.I * (θ : ℂ)) * inner ℂ u (Eᴴ.toEuclideanLin u))
        let tE := ((M : ℝ)⁻¹ : ℂ) *
          (Complex.exp (-Complex.I * (θ : ℂ)) * inner ℂ u (E.toEuclideanLin u))
        have hpair : ∀ i j : Fin M, (∑ a : Fin d, ∑ b : Fin d,
            star (z.ofLp (i, a)) * (hqtBulk D E M (i, a) (j, b) * z.ofLp (j, b))) =
            (if i = j then tD else 0) + (if i.1 + 1 = j.1 then tEh else 0) +
              (if j.1 + 1 = i.1 then tE else 0) := by
          intro i j
          by_cases h0 : i.1 = j.1
          · obtain rfl := Fin.ext h0
            have heq : (∑ a : Fin d, ∑ b : Fin d,
                star (z.ofLp (i, a)) * (hqtBulk D E M (i, a) (i, b) * z.ofLp (i, b))) =
                ∑ a : Fin d, ∑ b : Fin d, star (z.ofLp (i, a)) * (D a b * z.ofLp (i, b)) :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [hqtBulk_apply]
            rw [heq, hfactor i i D]; simp [tD]
          · have hij : i ≠ j := fun h ↦ h0 (congr_arg Fin.val h)
            by_cases h1 : i.1 + 1 = j.1
            · have h2 : ¬ j.1 + 1 = i.1 := by omega
              have hdiff : (j.1 : ℤ) - (i.1 : ℤ) = 1 := by omega
              have heq : (∑ a : Fin d, ∑ b : Fin d,
                  star (z.ofLp (i, a)) * (hqtBulk D E M (i, a) (j, b) * z.ofLp (j, b))) =
                  ∑ a : Fin d, ∑ b : Fin d, star (z.ofLp (i, a)) * ((Eᴴ) a b * z.ofLp (j, b)) :=
                Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                  rw [hqtBulk_apply]; simp only [h0, h1, ↓reduceIte]
              rw [heq, hfactor i j Eᴴ, hdiff]; simp [hij, h1, h2, tEh, mul_assoc]
            · by_cases h2 : j.1 + 1 = i.1
              · have hdiff : (j.1 : ℤ) - (i.1 : ℤ) = -1 := by omega
                have hexp : Complex.exp (Complex.I * (-1 : ℂ) * (θ : ℂ)) =
                    Complex.exp (-Complex.I * (θ : ℂ)) := by congr 1; ring
                have heq : (∑ a : Fin d, ∑ b : Fin d,
                    star (z.ofLp (i, a)) * (hqtBulk D E M (i, a) (j, b) * z.ofLp (j, b))) =
                    ∑ a : Fin d, ∑ b : Fin d, star (z.ofLp (i, a)) * (E a b * z.ofLp (j, b)) :=
                  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
                    rw [hqtBulk_apply]; simp only [h0, h1, h2, ↓reduceIte]
                rw [heq, hfactor i j E, hdiff, Int.cast_neg, Int.cast_one, hexp]
                simp only [hij, h1, h2, ↓reduceIte, tE, zero_add, mul_assoc]
              · simp [hqtBulk_apply, h0, hij, h1, h2]
        simp_rw [hpair, Finset.sum_add_distrib]
        have hsD : (∑ i : Fin M, ∑ j : Fin M, if i = j then tD else 0) = (M : ℂ) * tD := by simp
        have hsuper : ∀ c : ℂ,
            (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), if i.1 + 1 = j.1 then c else 0) =
              (N : ℂ) * c := by
          intro c; rw [Fin.sum_univ_castSucc]
          have hlast : (∑ j : Fin (N + 1), if (Fin.last N).1 + 1 = j.1 then c else 0) = 0 :=
            Finset.sum_eq_zero fun j _ ↦ by have := j.2; simp; omega
          rw [hlast, add_zero]
          have hrow : ∀ k : Fin N,
              (∑ j : Fin (N + 1), if (k.castSucc).1 + 1 = j.1 then c else 0) = c := fun k ↦ by
            rw [Finset.sum_eq_single k.succ]
            · simp
            · intro j _ hjk
              have hval : ¬ k.1 + 1 = j.1 := fun h ↦ hjk (Fin.ext h.symm)
              simp only [Fin.val_castSucc, hval, ↓reduceIte]
            · intro hk; exact False.elim (hk (Finset.mem_univ _))
          simp_rw [hrow]; simp
        rw [hsD, hsuper tEh,
          Finset.sum_comm (f := fun i j : Fin M ↦ if j.1 + 1 = i.1 then tE else 0), hsuper tE]
        dsimp only [tD, tEh, tE]
        rw [toEuclideanLin_add, toEuclideanLin_smul, toEuclideanLin_smul, inner_add_right,
          inner_smul_right, inner_smul_right]
        have hM_ne_c : ((M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hM_pos.ne'
        push_cast; rw [div_eq_mul_inv]
        linear_combination (inner ℂ u (D.toEuclideanLin u)) * (mul_inv_cancel₀ hM_ne_c)
      have hle := le_trans (mul_le_mul_of_nonneg_right (hbulk M (by omega)) (sq_nonneg ‖z‖))
        (rayleighMin_mul_norm_sq_le (hqtBulk D E M) z)
      rwa [hnorm_z, hquad, Complex.add_re, Complex.re_ofReal_mul] at hle
    have hc_lim : Tendsto (fun N : ℕ ↦ (N : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
      have heq : (fun N : ℕ ↦ (N : ℝ) / ((N + 1 : ℕ) : ℝ)) =
          fun N : ℕ ↦ 1 - ((N + 1 : ℕ) : ℝ)⁻¹ := by
        ext N; have hpos : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [show (N : ℝ) = ((N + 1 : ℕ) : ℝ) - 1 by push_cast; ring, sub_div, div_self hpos,
          one_div]
      rw [heq]; simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    have hlim := ge_of_tendsto' (tendsto_const_nhds.add (hc_lim.mul tendsto_const_nhds)) hstep
    have hsym_re : (inner ℂ u ((hqtSymbol D E θ).toEuclideanLin u)).re = valD + 1 * valE := by
      rw [hqtSymbol_def, toEuclideanLin_add, toEuclideanLin_add, toEuclideanLin_smul,
        toEuclideanLin_smul, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re]
      dsimp only [valD, valE]
      rw [toEuclideanLin_add, toEuclideanLin_smul, toEuclideanLin_smul, inner_add_right,
        Complex.add_re]; ring
    rwa [hsym_re]
  · intro hsym N hN
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have : Nonempty (Fin N × Fin d) := inferInstance
    refine le_rayleighMin_iff.mpr fun z ↦ ?_
    let Ψ : ℝ → EuclideanSpace ℂ (Fin d) := fun θ ↦
      ∑ n : Fin N, Complex.exp (-Complex.I * ((n.1 + 1 : ℕ) : ℂ) * (θ : ℂ)) • hqtSlice z n
    have hΨ_cont : Continuous Ψ := by dsimp only [Ψ]; fun_prop
    have hcont_c : Continuous fun θ : ℝ ↦ inner ℂ (Ψ θ) ((hqtSymbol D E θ).toEuclideanLin (Ψ θ)) :=
      by
      rw [show (fun θ : ℝ ↦ inner ℂ (Ψ θ) ((hqtSymbol D E θ).toEuclideanLin (Ψ θ))) =
          fun θ : ℝ ↦ ∑ a : Fin d, star ((Ψ θ).ofLp a) *
            ∑ b : Fin d, hqtSymbol D E θ a b * (Ψ θ).ofLp b by
        ext θ; simp [inner_toEuclideanLin_eq_dot, dotProduct, mulVec]]
      have hΨa : ∀ a : Fin d, Continuous fun θ : ℝ ↦ (Ψ θ).ofLp a := fun a ↦
        (continuous_apply a).comp ((PiLp.continuous_ofLp 2 _).comp hΨ_cont)
      have hF := fun a b ↦ (continuous_hqtSymbol D E).matrix_elem a b
      fun_prop
    have htf := congr_arg Complex.re (inner_hqtBulk_eq_integral_hqtSymbol D E N z z)
    have hre_int : ((((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        inner ℂ (Ψ θ) ((hqtSymbol D E θ).toEuclideanLin (Ψ θ)))).re =
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (inner ℂ (Ψ θ) ((hqtSymbol D E θ).toEuclideanLin (Ψ θ))).re := by
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul]
      exact congr_arg _
        (Complex.reCLM.intervalIntegral_comp_comm (hcont_c.intervalIntegrable _ _)).symm
    rw [htf]
    change _ ≤ ((((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      inner ℂ (Ψ θ) ((hqtSymbol D E θ).toEuclideanLin (Ψ θ)))).re
    rw [hre_int, ← parseval_hqtSlice N z, ← mul_assoc, mul_comm t (2 * Real.pi)⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (by positivity)
      ((continuous_const.mul (hΨ_cont.norm.pow 2)).intervalIntegrable _ _)
      ((Complex.continuous_re.comp hcont_c).intervalIntegrable _ _) fun θ _ ↦ ?_
    exact le_trans (mul_le_mul_of_nonneg_right
      (le_trans hsym (hqtSymbolInf_le_rayleighMin_hqtSymbol D E θ)) (sq_nonneg _))
      (rayleighMin_mul_norm_sq_le (hqtSymbol D E θ) (Ψ θ))

private lemma riemann_sum_tendsto_integral {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ * ∑ k : Fin M, g (L * (k.1 : ℝ) / (M : ℝ))) atTop
      (𝓝 (L⁻¹ * ∫ θ in (0 : ℝ)..L, g θ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (L / δ)
  refine ⟨max 1 M₀, fun M hM ↦ ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast le_trans (le_max_left 1 M₀) hM
  have hstep_lt : L / (M : ℝ) < δ := by
    have hM₀_le : (M₀ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_trans (le_max_right 1 M₀) hM
    have h2 : L < (M₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hM₀
    have h3 : (M₀ : ℝ) * δ ≤ (M : ℝ) * δ := mul_le_mul_of_nonneg_right hM₀_le hδ_pos.le
    exact (div_lt_iff₀ hM_pos).mpr (by linarith)
  let a : ℕ → ℝ := fun k ↦ L * (k : ℝ) / (M : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have haM : a M = L := by dsimp only [a]; exact mul_div_cancel_right₀ L hM_pos.ne'
  have hadiff : ∀ k : ℕ, a (k + 1) - a k = L / (M : ℝ) := fun k ↦ by
    dsimp only [a]; push_cast; ring
  have hint_adj : (∫ θ in (0 : ℝ)..L, g θ) = ∑ k : Fin M, ∫ θ in a k.1..a (k.1 + 1), g θ := by
    rw [← ha0, ← haM,
      ← intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ hg.intervalIntegrable _ _]
    exact (Fin.sum_univ_eq_sum_range (fun k ↦ ∫ θ in a k..a (k + 1), g θ) M).symm
  have hsum_const : (M : ℝ)⁻¹ * (∑ k : Fin M, g (a k.1)) =
      L⁻¹ * ∑ k : Fin M, ∫ θ in a k.1..a (k.1 + 1), g (a k.1) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const, hadiff k.1, smul_eq_mul]
    field_simp [hL.ne', hM_pos.ne']
  rw [Real.dist_eq, hsum_const, hint_adj, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (inv_pos.mpr hL)]
  have hterm_le : ∀ k : Fin M,
      |(∫ θ in a k.1..a (k.1 + 1), g (a k.1)) - ∫ θ in a k.1..a (k.1 + 1), g θ| ≤
        (ε / 2) * (L / (M : ℝ)) := by
    intro k
    rw [← intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)]
    have hak_le : a k.1 ≤ a (k.1 + 1) := by linarith [hadiff k.1, div_pos hL hM_pos]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := a k.1) (b := a (k.1 + 1))
      (C := ε / 2) (f := fun θ ↦ g (a k.1) - g θ) fun θ hθ ↦ ?_
    · rw [Real.norm_eq_abs, hadiff k.1, abs_of_pos (div_pos hL hM_pos)] at hnorm; exact hnorm
    · rw [Set.uIoc_of_le hak_le] at hθ
      have hak_mem : a k.1 ∈ Set.Icc 0 L := ⟨by dsimp only [a]; positivity,
        (div_le_iff₀ hM_pos).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast k.2.le) hL.le)⟩
      have hθ_mem : θ ∈ Set.Icc 0 L := ⟨le_trans hak_mem.1 hθ.1.le, le_trans hθ.2
        ((div_le_iff₀ hM_pos).mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast k.2) hL.le))⟩
      have hdist_θ : dist (a k.1) θ < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hθ.1.le)]
        linarith [hθ.2, hadiff k.1, hstep_lt]
      exact (hδ (a k.1) hak_mem θ hθ_mem hdist_θ).le
  have hsum_le : |∑ k : Fin M, ((∫ θ in a k.1..a (k.1 + 1), g (a k.1)) -
      ∫ θ in a k.1..a (k.1 + 1), g θ)| ≤ (M : ℝ) * ((ε / 2) * (L / (M : ℝ))) :=
    le_trans (Finset.abs_sum_le_sum_abs _ _)
      (by simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        Finset.sum_le_sum (s := Finset.univ) fun k _ ↦ hterm_le k)
  have hcalc : L⁻¹ * ((M : ℝ) * ((ε / 2) * (L / (M : ℝ)))) = ε / 2 := by
    field_simp [hL.ne', hM_pos.ne']
  exact lt_of_le_of_lt
    (by rw [← hcalc]; exact mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hL.le))
    (half_lt_self hε)

private def hqtCirculant {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) (M : ℕ) :
    Matrix (Fin M × Fin d) (Fin M × Fin d) ℂ :=
  Matrix.of fun (i, a) (j, b) ↦
    if i.1 = j.1 then D a b
    else if i.1 + 1 = j.1 ∨ (i.1 + 1 = M ∧ j.1 = 0) then (Eᴴ) a b
    else if j.1 + 1 = i.1 ∨ (j.1 + 1 = M ∧ i.1 = 0) then E a b
    else 0

private def hqtDFT (d M : ℕ) : Matrix (Fin M × Fin d) (Fin M × Fin d) ℂ :=
  Matrix.of fun (i, a) (k, b) ↦
    if a = b then
      (((M : ℝ).sqrt)⁻¹ : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (i.1 : ℂ) * (k.1 : ℂ) / (M : ℂ))
    else 0

private lemma hqtDFT_unitary {d M : ℕ} (hM : 1 ≤ M) :
    (hqtDFT d M)ᴴ * hqtDFT d M = 1 ∧ hqtDFT d M * (hqtDFT d M)ᴴ = 1 := by
  have hleft : (hqtDFT d M)ᴴ * hqtDFT d M = 1 := by
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    ext ⟨k, a⟩ ⟨l, b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    by_cases hab : a = b
    · subst hab
      have hrow : ∀ i : Fin M,
          ∑ c : Fin d, ((hqtDFT d M)ᴴ) (k, a) (i, c) * hqtDFT d M (i, c) (l, a) =
            ((M : ℝ)⁻¹ : ℂ) * (Complex.exp (2 * Real.pi * Complex.I *
              (((l.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) / (M : ℂ))) ^ i.1 := by
        intro i; rw [Finset.sum_eq_single a]
        · simp only [conjTranspose_apply, hqtDFT, of_apply, ↓reduceIte]
          set sM : ℂ := (((M : ℝ).sqrt)⁻¹ : ℂ)
          have hs : star sM * sM = ((M : ℝ)⁻¹ : ℂ) := by
            dsimp only [sM]
            rw [RCLike.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal, ← Complex.ofReal_mul,
              ← sq, inv_pow, Real.sq_sqrt hM_pos.le, Complex.ofReal_inv]
          have he : star (Complex.exp (2 * Real.pi * Complex.I * (i.1 : ℂ) * (k.1 : ℂ) / (M : ℂ))) *
              Complex.exp (2 * Real.pi * Complex.I * (i.1 : ℂ) * (l.1 : ℂ) / (M : ℂ)) =
              (Complex.exp (2 * Real.pi * Complex.I *
                (((l.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) / (M : ℂ))) ^ i.1 := by
            rw [RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_nat_mul]
            have hreal : 2 * (Real.pi : ℂ) * Complex.I * (i.1 : ℂ) * (k.1 : ℂ) / (M : ℂ) =
                (((2 * Real.pi * (i.1 : ℝ) * (k.1 : ℝ) / (M : ℝ)) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
            rw [hreal, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add]
            congr 1; push_cast; ring
          rw [star_mul]
          linear_combination
            ((Complex.exp (2 * Real.pi * Complex.I *
              (((l.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) / (M : ℂ))) ^ i.1) * hs + (star sM * sM) * he
        · intro c _ hca; simp [conjTranspose_apply, hqtDFT, hca]
        · intro ha_mem; exact False.elim (ha_mem (Finset.mem_univ a))
      simp only [hrow, ← Finset.mul_sum]
      by_cases hkl : k = l
      · subst hkl
        simp only [Matrix.one_apply_eq, sub_self, Int.cast_zero, mul_zero, zero_div,
          Complex.exp_zero, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
        rw [← Complex.ofReal_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
          inv_mul_cancel₀ hM_pos.ne', Complex.ofReal_one]
      · rw [Matrix.one_apply_ne fun h ↦ hkl (Prod.mk.inj h).1]
        set ω : ℂ :=
          Complex.exp (2 * Real.pi * Complex.I * (((l.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) / (M : ℂ))
        have hM_c : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hωM : ω ^ M = 1 := by
          dsimp only [ω]; rw [← Complex.exp_nat_mul]
          have hexp : (M : ℂ) *
              (2 * Real.pi * Complex.I * (((l.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) / (M : ℂ)) =
              (((l.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            field_simp [hM_c]
          rw [hexp, Complex.exp_int_mul_two_pi_mul_I]
        have hω1 : ω ≠ 1 := by
          intro h1; rw [Complex.exp_eq_one_iff] at h1; rcases h1 with ⟨n, hn⟩
          have hpi_c : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
            mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
              Complex.I_ne_zero
          have hrel : (((l.1 : ℤ) - (k.1 : ℤ) : ℤ) : ℂ) = (n : ℂ) * (M : ℂ) :=
            mul_left_cancel₀ hpi_c (by linear_combination (div_eq_iff hM_c).mp hn)
          have hint_eq : (l.1 : ℤ) - (k.1 : ℤ) = n * (M : ℤ) := by exact_mod_cast hrel
          have hk_lt := k.2; have hl_lt := l.2
          have hkl_val : k.1 ≠ l.1 := fun h ↦ hkl (Fin.ext h)
          rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
          · have := Int.mul_le_mul_of_nonneg_right (by omega : n ≤ -1) (by omega : (0 : ℤ) ≤ M)
            omega
          · exact hkl_val (by omega)
          · have := Int.mul_le_mul_of_nonneg_right (by omega : 1 ≤ n) (by omega : (0 : ℤ) ≤ M)
            omega
        have hgeom := geom_sum_mul ω M
        rw [hωM, sub_self] at hgeom
        rw [Fin.sum_univ_eq_sum_range,
          (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω1), mul_zero]
    · rw [Matrix.one_apply_ne fun h ↦ hab (Prod.mk.inj h).2]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
      by_cases hac : c = a
      · subst hac; simp [conjTranspose_apply, hqtDFT, hab]
      · simp [conjTranspose_apply, hqtDFT, hac]
  exact ⟨hleft, mul_eq_one_comm.mp hleft⟩

private def hqtSymDiag {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ) (M : ℕ) :
    Matrix (Fin M × Fin d) (Fin M × Fin d) ℂ :=
  (Matrix.blockDiagonal fun k : Fin M ↦
    hqtSymbol D E (2 * Real.pi * (k.1 : ℝ) / (M : ℝ))).submatrix
    (Equiv.prodComm (Fin M) (Fin d)) (Equiv.prodComm (Fin M) (Fin d))

private lemma hqtCirculant_mul_hqtDFT {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ)
    {M : ℕ} (hM : 3 ≤ M) :
    hqtCirculant D E M * hqtDFT d M = hqtDFT d M * hqtSymDiag D E M := by
  have hM_c : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext ⟨i, a⟩ ⟨k, b⟩
  have hi_lt : i.1 < M := i.2
  set θk : ℝ := 2 * Real.pi * (k.1 : ℝ) / (M : ℝ)
  have hθk_c : (θk : ℂ) = 2 * Real.pi * (k.1 : ℂ) / (M : ℂ) := by dsimp only [θk]; push_cast; rfl
  have hexp_M : Complex.exp (Complex.I * (M : ℂ) * (θk : ℂ)) = 1 := by
    have heq : Complex.I * (M : ℂ) * (θk : ℂ) = ((k.1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hθk_c]; push_cast; field_simp [hM_c]
    rw [heq, Complex.exp_int_mul_two_pi_mul_I]
  have hrhs : (hqtDFT d M * hqtSymDiag D E M) (i, a) (k, b) =
      (((M : ℝ).sqrt)⁻¹ : ℂ) *
        Complex.exp (Complex.I * (i.1 : ℂ) * (θk : ℂ)) * hqtSymbol D E θk a b := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single a]
      · simp only [hqtDFT, hqtSymDiag, of_apply, submatrix_apply, Equiv.prodComm_apply,
          Prod.swap_prod_mk, Matrix.blockDiagonal_apply_eq, ↓reduceIte]
        have he : 2 * Real.pi * Complex.I * (i.1 : ℂ) * (k.1 : ℂ) / (M : ℂ) =
            Complex.I * (i.1 : ℂ) * (θk : ℂ) := by rw [hθk_c]; ring
        rw [he]
      · intro c _ hca; simp [hqtDFT, Ne.symm hca]
      · intro ha; exact False.elim (ha (Finset.mem_univ a))
    · intro l _ hlk
      exact Finset.sum_eq_zero fun c _ ↦ by simp [hqtSymDiag, Matrix.blockDiagonal_apply, hlk]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  rw [hrhs, Matrix.mul_apply, Fintype.sum_prod_type]
  let j_prev : Fin M := if h : i.1 = 0 then ⟨M - 1, by omega⟩ else ⟨i.1 - 1, by omega⟩
  let j_next : Fin M := if h : i.1 + 1 = M then ⟨0, by omega⟩ else ⟨i.1 + 1, by omega⟩
  have hjp_val : j_prev.1 = if i.1 = 0 then M - 1 else i.1 - 1 := by
    dsimp only [j_prev]; split_ifs <;> rfl
  have hjn_val : j_next.1 = if i.1 + 1 = M then 0 else i.1 + 1 := by
    dsimp only [j_next]; split_ifs <;> rfl
  have hij_prev : j_prev ≠ i := by
    intro h; have := congr_arg Fin.val h; rw [hjp_val] at this; split_ifs at this <;> omega
  have hij_next : j_next ≠ i := by
    intro h; have := congr_arg Fin.val h; rw [hjn_val] at this; split_ifs at this <;> omega
  have hprev_next : j_next ≠ j_prev := by
    intro h; have := congr_arg Fin.val h; rw [hjp_val, hjn_val] at this; split_ifs at this <;> omega
  have hinner_sum : ∀ j : Fin M,
      ∑ c : Fin d, hqtCirculant D E M (i, a) (j, c) * hqtDFT d M (j, c) (k, b) =
        hqtCirculant D E M (i, a) (j, b) *
          ((((M : ℝ).sqrt)⁻¹ : ℂ) * Complex.exp (Complex.I * (j.1 : ℂ) * (θk : ℂ))) := by
    intro j; rw [Finset.sum_eq_single b]
    · simp only [hqtDFT, of_apply, ↓reduceIte]
      have he : 2 * Real.pi * Complex.I * (j.1 : ℂ) * (k.1 : ℂ) / (M : ℂ) =
          Complex.I * (j.1 : ℂ) * (θk : ℂ) := by rw [hθk_c]; ring
      rw [he]
    · intro c _ hcb; simp [hqtDFT, hcb]
    · intro hb; exact False.elim (hb (Finset.mem_univ b))
  simp_rw [hinner_sum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hij_prev, Finset.mem_univ j_prev⟩),
    ← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨hprev_next, Finset.mem_erase.mpr ⟨hij_next, Finset.mem_univ j_next⟩⟩)]
  have hrest : ∑ j ∈ ((Finset.univ.erase i).erase j_prev).erase j_next,
      hqtCirculant D E M (i, a) (j, b) *
        ((((M : ℝ).sqrt)⁻¹ : ℂ) * Complex.exp (Complex.I * (j.1 : ℂ) * (θk : ℂ))) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjn : j.1 ≠ j_next.1 := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
    have hjp : j.1 ≠ j_prev.1 :=
      fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
    have hji : j.1 ≠ i.1 := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2).1 (Fin.ext h)
    rw [hjn_val] at hjn; rw [hjp_val] at hjp
    have h0 : ¬ i.1 = j.1 := Ne.symm hji
    have h1 : ¬ (i.1 + 1 = j.1 ∨ (i.1 + 1 = M ∧ j.1 = 0)) := by split_ifs at hjn <;> omega
    have h2 : ¬ (j.1 + 1 = i.1 ∨ (j.1 + 1 = M ∧ i.1 = 0)) := by split_ifs at hjp <;> omega
    simp [hqtCirculant, h0, h1, h2]
  rw [hrest, add_zero]
  have hterm_i : hqtCirculant D E M (i, a) (i, b) = D a b := by simp [hqtCirculant]
  have hterm_prev : hqtCirculant D E M (i, a) (j_prev, b) = E a b ∧
      Complex.exp (Complex.I * (j_prev.1 : ℂ) * (θk : ℂ)) =
        Complex.exp (Complex.I * (i.1 : ℂ) * (θk : ℂ)) * Complex.exp (-Complex.I * (θk : ℂ)) := by
    by_cases hi0 : i.1 = 0
    · have hpv : j_prev.1 = M - 1 := by simp [hjp_val, hi0]
      refine ⟨by rw [hqtCirculant, of_apply]; dsimp only; rw [hi0, hpv]
                 split_ifs <;> first | rfl | omega, ?_⟩
      rw [hi0, hpv, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul]
      have hsub : ((M - 1 : ℕ) : ℂ) + 1 = (M : ℂ) := by exact_mod_cast (by omega : M - 1 + 1 = M)
      have hexp_split : Complex.I * ((M - 1 : ℕ) : ℂ) * (θk : ℂ) =
          Complex.I * (M : ℂ) * (θk : ℂ) + (-Complex.I * (θk : ℂ)) := by rw [← hsub]; ring
      rw [hexp_split, Complex.exp_add, hexp_M, one_mul]
    · have hpv : j_prev.1 = i.1 - 1 := by simp [hjp_val, hi0]
      refine ⟨by rw [hqtCirculant, of_apply]; dsimp only; rw [hpv]
                 split_ifs <;> first | rfl | omega, ?_⟩
      rw [hpv, ← Complex.exp_add]
      have hsub : ((i.1 - 1 : ℕ) : ℂ) + 1 = (i.1 : ℂ) := by
        exact_mod_cast (by omega : i.1 - 1 + 1 = i.1)
      congr 1; rw [← hsub]; ring
  have hterm_next : hqtCirculant D E M (i, a) (j_next, b) = (Eᴴ) a b ∧
      Complex.exp (Complex.I * (j_next.1 : ℂ) * (θk : ℂ)) =
        Complex.exp (Complex.I * (i.1 : ℂ) * (θk : ℂ)) * Complex.exp (Complex.I * (θk : ℂ)) := by
    by_cases hiM : i.1 + 1 = M
    · have hnv : j_next.1 = 0 := by simp [hjn_val, hiM]
      refine ⟨by rw [hqtCirculant, of_apply]; dsimp only; rw [hnv]
                 split_ifs <;> first | rfl | omega, ?_⟩
      rw [hnv, Nat.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ← Complex.exp_add]
      have hi_c : (i.1 : ℂ) + 1 = (M : ℂ) := by exact_mod_cast hiM
      have hadd : Complex.I * (i.1 : ℂ) * (θk : ℂ) + Complex.I * (θk : ℂ) =
          Complex.I * (M : ℂ) * (θk : ℂ) := by rw [← hi_c]; ring
      rw [hadd, hexp_M]
    · have hnv : j_next.1 = i.1 + 1 := by simp [hjn_val, hiM]
      refine ⟨by rw [hqtCirculant, of_apply]; dsimp only; rw [hnv]
                 split_ifs <;> first | rfl | omega, ?_⟩
      rw [hnv, Nat.cast_add, Nat.cast_one, ← Complex.exp_add]; congr 1; ring
  rw [hterm_i, hterm_prev.1, hterm_prev.2, hterm_next.1, hterm_next.2, hqtSymbol_apply]
  ring

private lemma prod_re_pos_and_log {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, 0 < (f i).re ∧ (f i).im = 0) :
    0 < (∏ i ∈ s, f i).re ∧ (∏ i ∈ s, f i).im = 0 ∧
      Real.log (∏ i ∈ s, f i).re = ∑ i ∈ s, Real.log (f i).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨ha_re, ha_im⟩ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hs_re, hs_im, hs_log⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.prod_insert ha, Finset.sum_insert ha, Complex.mul_re, Complex.mul_im,
      ha_im, hs_im, mul_zero, zero_mul, sub_zero, add_zero]
    exact ⟨mul_pos ha_re hs_re, trivial, by rw [Real.log_mul ha_re.ne' hs_re.ne', hs_log]⟩

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

private lemma hqtCirculant_rayleigh_and_log_det {d : ℕ} [NeZero d]
    {D E : Matrix (Fin d) (Fin d) ℂ} (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E)
    {M : ℕ} (hM : 3 ≤ M) :
    hqtSymbolInf D E ≤ rayleighMin (hqtCirculant D E M) ∧
      Real.log (hqtCirculant D E M).det.re =
        ∑ k : Fin M, Real.log (hqtSymbol D E (2 * Real.pi * (k.1 : ℝ) / (M : ℝ))).det.re := by
  have : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  have : Nonempty (Fin M × Fin d) := inferInstance
  obtain ⟨_, hU2⟩ := hqtDFT_unitary (d := d) (M := M) (by omega)
  have hCU := hqtCirculant_mul_hqtDFT D E hM
  have hC_decomp : hqtCirculant D E M = hqtDFT d M * hqtSymDiag D E M * (hqtDFT d M)ᴴ := by
    rw [← hCU, Matrix.mul_assoc, hU2, mul_one]
  refine ⟨le_rayleighMin_iff.mpr fun z ↦ ?_, ?_⟩
  · let w : EuclideanSpace ℂ (Fin M × Fin d) := (hqtDFT d M)ᴴ.toEuclideanLin z
    have hwl : w.ofLp = (hqtDFT d M)ᴴ *ᵥ z.ofLp := by
      simp [w, ← Matrix.toEuclideanCLM_apply, Matrix.ofLp_toEuclideanCLM]
    have hw_norm : ‖w‖ ^ 2 = ‖z‖ ^ 2 := by
      have h1 : inner ℂ w w = inner ℂ z z := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, hwl,
          dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
          conjTranspose_conjTranspose, Matrix.vecMul_vecMul, hU2, Matrix.vecMul_one,
          dotProduct_comm]
      simpa [inner_self_eq_norm_sq_to_K, sq] using congr_arg Complex.re h1
    have hquad_eq : inner ℂ z ((hqtCirculant D E M).toEuclideanLin z) =
        ∑ k : Fin M, inner ℂ (hqtSlice w k)
          ((hqtSymbol D E (2 * Real.pi * (k.1 : ℝ) / (M : ℝ))).toEuclideanLin (hqtSlice w k)) := by
      have h1 : inner ℂ z ((hqtCirculant D E M).toEuclideanLin z) =
          inner ℂ w ((hqtSymDiag D E M).toEuclideanLin w) := by
        rw [inner_toEuclideanLin_eq_dot, inner_toEuclideanLin_eq_dot, hwl, hC_decomp,
          Matrix.mul_assoc, Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.star_mulVec, conjTranspose_conjTranspose]
      rw [h1, inner_toEuclideanLin_eq_dot]
      simp only [dotProduct, mulVec, Pi.star_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_toEuclideanLin_eq_dot]
      simp only [dotProduct, mulVec, Pi.star_apply, hqtSlice_ofLp]
      refine Finset.sum_congr rfl fun a _ ↦ congr_arg (star (w.ofLp (k, a)) * ·) ?_
      rw [Finset.sum_eq_single k]
      · simp [hqtSymDiag]
      · intro l _ hlk
        exact Finset.sum_eq_zero fun b _ ↦ by
          simp [hqtSymDiag, Matrix.blockDiagonal_apply, Ne.symm hlk]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    have hw_sum : ‖w‖ ^ 2 = ∑ k : Fin M, ‖hqtSlice w k‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, hqtSlice_ofLp]
      exact Fintype.sum_prod_type fun p : Fin M × Fin d ↦ ‖w.ofLp p‖ ^ 2
    rw [← hw_norm, hw_sum, Finset.mul_sum, hquad_eq, Complex.re_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk_le := hqtSymbolInf_le_rayleighMin_hqtSymbol D E (2 * Real.pi * (k.1 : ℝ) / (M : ℝ))
    exact le_trans (mul_le_mul_of_nonneg_right hk_le (sq_nonneg _))
      (rayleighMin_mul_norm_sq_le _ (hqtSlice w k))
  · have hdet_C : (hqtCirculant D E M).det =
        ∏ k : Fin M, (hqtSymbol D E (2 * Real.pi * (k.1 : ℝ) / (M : ℝ))).det := by
      have hdet1 : (hqtCirculant D E M).det = (hqtSymDiag D E M).det := by
        rw [hC_decomp, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU2,
          Matrix.det_one, one_mul]
      rw [hdet1, hqtSymDiag, Matrix.det_submatrix_equiv_self (Equiv.prodComm (Fin M) (Fin d)),
        Matrix.det_blockDiagonal]
    rw [hdet_C]
    refine (prod_re_pos_and_log Finset.univ
      (fun k : Fin M ↦ (hqtSymbol D E (2 * Real.pi * (k.1 : ℝ) / (M : ℝ))).det) ?_).2.2
    intro k _
    have hpos :=
      (posDef_hqtSymbol_of_hqtSymbolInf_pos hD hf (2 * Real.pi * (k.1 : ℝ) / (M : ℝ))).det_pos
    exact ⟨(Complex.pos_iff.mp hpos).1, (Complex.pos_iff.mp hpos).2.symm⟩

private def circSplitEquiv (d N : ℕ) : (Fin N × Fin d) ⊕ Fin d ≃ Fin (N + 1) × Fin d where
  toFun
    | Sum.inl (k, a) => (k.castSucc, a)
    | Sum.inr a => (Fin.last N, a)
  invFun p := if hp : p.1.1 < N then Sum.inl (⟨p.1.1, hp⟩, p.2) else Sum.inr p.2
  left_inv x := by
    rcases x with ⟨k, a⟩ | a
    · simp [k.2]
    · simp
  right_inv p := by
    rcases p with ⟨⟨i, hi⟩, a⟩
    by_cases hlt : i < N
    · simp [hlt]
    · have hiN : i = N := by omega
      subst hiN; simp only [lt_irrefl, ↓reduceDIte]; rfl

@[simp]
private lemma circSplitEquiv_inl (d N : ℕ) (k : Fin N) (a : Fin d) :
    circSplitEquiv d N (Sum.inl (k, a)) = (k.castSucc, a) := rfl

@[simp]
private lemma circSplitEquiv_inr (d N : ℕ) (a : Fin d) :
    circSplitEquiv d N (Sum.inr a) = (Fin.last N, a) := rfl

private def circCornerCol {d : ℕ} (E : Matrix (Fin d) (Fin d) ℂ) (N : ℕ) :
    Matrix (Fin N × Fin d) (Fin d) ℂ :=
  Matrix.of fun (k, a) b ↦
    if k.1 + 1 = N then (Eᴴ) a b else if k.1 = 0 then E a b else 0

private lemma hqtCirculant_submatrix_circSplitEquiv {d : ℕ} (D E : Matrix (Fin d) (Fin d) ℂ)
    {N : ℕ} (hN : 2 ≤ N) :
    (hqtCirculant D E (N + 1)).submatrix (circSplitEquiv d N) (circSplitEquiv d N) =
      Matrix.fromBlocks (hqtBulk D E N) (circCornerCol E N) (circCornerCol E N)ᴴ D := by
  ext x y
  rcases x with ⟨k, a⟩ | a <;> rcases y with ⟨l, b⟩ | b
  · have hk := k.2; have hl := l.2
    rw [submatrix_apply, circSplitEquiv_inl, circSplitEquiv_inl, fromBlocks_apply₁₁, hqtBulk_apply]
    dsimp only [hqtCirculant, of_apply, Fin.val_castSucc]
    split_ifs <;> first | rfl | omega
  · have hk := k.2
    rw [submatrix_apply, circSplitEquiv_inl, circSplitEquiv_inr, fromBlocks_apply₁₂]
    dsimp only [hqtCirculant, circCornerCol, of_apply, Fin.val_castSucc, Fin.val_last]
    split_ifs <;> first | rfl | omega
  · have hl := l.2
    rw [submatrix_apply, circSplitEquiv_inr, circSplitEquiv_inl, fromBlocks_apply₂₁]
    have hneq_l : N ≠ l.1 := by omega
    by_cases hl1 : l.1 + 1 = N
    · have hc : (hqtCirculant D E (N + 1)) (Fin.last N, a) (l.castSucc, b) = E a b := by
        dsimp only [hqtCirculant, of_apply, Fin.val_last, Fin.val_castSucc]
        rw [ite_eq_right hneq_l, ite_eq_right (fun _ ↦ by omega), ite_eq_left (Or.inl hl1)]
      have hr : (circCornerCol E N)ᴴ a (l, b) = E a b := by
        simp only [conjTranspose_apply, circCornerCol, of_apply, hl1, ↓reduceIte, star_star]
      rw [hc, hr]
    · by_cases hl0 : l.1 = 0
      · have hc : (hqtCirculant D E (N + 1)) (Fin.last N, a) (l.castSucc, b) = (Eᴴ) a b := by
          dsimp only [hqtCirculant, of_apply, Fin.val_last, Fin.val_castSucc]
          rw [ite_eq_right hneq_l, ite_eq_left (Or.inr ⟨rfl, hl0⟩)]
        have hr : (circCornerCol E N)ᴴ a (l, b) = (Eᴴ) a b := by
          rw [conjTranspose_apply, circCornerCol, of_apply]; dsimp only
          rw [ite_eq_right hl1, ite_eq_left hl0]; rfl
        rw [hc, hr]
      · have hc : (hqtCirculant D E (N + 1)) (Fin.last N, a) (l.castSucc, b) = 0 := by
          dsimp only [hqtCirculant, of_apply, Fin.val_last, Fin.val_castSucc]
          rw [ite_eq_right hneq_l, ite_eq_right (fun _ ↦ by omega),
            ite_eq_right (fun _ ↦ by omega)]
        have hr : (circCornerCol E N)ᴴ a (l, b) = 0 := by
          rw [conjTranspose_apply, circCornerCol, of_apply]; dsimp only
          rw [ite_eq_right hl1, ite_eq_right hl0, star_zero]
        rw [hc, hr]
  · simp [submatrix_apply, hqtCirculant]

/-- Block tridiagonal Szegő limit: if `D` is Hermitian and `0 < hqtSymbolInf D E`, then
`(1 / N) ln det T_N → (1 / (2π)) ∫_0^{2π} ln det F(θ) dθ` as `N → ∞`. -/
theorem lem_secondo_part3 {d : ℕ} [NeZero d] {D E : Matrix (Fin d) (Fin d) ℂ}
    (hD : D.IsHermitian) (hf : 0 < hqtSymbolInf D E) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (hqtBulk D E N).det.re) atTop
      (𝓝 ((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (hqtSymbol D E θ).det.re)) := by
  open scoped Matrix.Norms.L2Operator in
  have : Nonempty (Fin d) := ⟨⟨0, NeZero.pos d⟩⟩
  set t := hqtSymbolInf D E
  set I_lim := (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (hqtSymbol D E θ).det.re
  have hriem := riemann_sum_tendsto_integral (by positivity : (0 : ℝ) < 2 * Real.pi)
    (continuous_log_det_hqtSymbol hD hf)
  have hcirc_lim : Tendsto
      (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)⁻¹ * Real.log (hqtCirculant D E (N + 1)).det.re)
      atTop (𝓝 I_lim) := by
    refine (hriem.comp (tendsto_add_atTop_nat 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact congr_arg (((N + 1 : ℕ) : ℝ)⁻¹ * ·)
      ((hqtCirculant_rayleigh_and_log_det hD hf (by omega : 3 ≤ N + 1)).2).symm
  set U_bound : ℝ := max t ‖D‖
  set C_log : ℝ := max |(d : ℝ) * Real.log t| |(d : ℝ) * Real.log U_bound|
  have hschur_step : ∀ N : ℕ, 2 ≤ N → ∃ r : ℝ, |r| ≤ C_log ∧
      Real.log (hqtBulk D E N).det.re = Real.log (hqtCirculant D E (N + 1)).det.re - r := by
    intro N hN
    have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
    have : Nonempty (Fin N × Fin d) := inferInstance
    let B := circCornerCol E N
    let T := hqtBulk D E N
    let W := D - Bᴴ * T⁻¹ * B
    have hT_herm : T.IsHermitian := isHermitian_hqtBulk hD E N
    have hT_pd : T.PosDef := (posDef_iff_rayleighMin_pos hT_herm).mpr
      (lt_of_lt_of_le hf ((lem_secondo_part2 D E t).mpr le_rfl N (by omega)))
    have hTinv_pd : T⁻¹.PosDef := hT_pd.inv
    have hW_herm : W.IsHermitian := by
      dsimp only [W]; rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_mul,
        conjTranspose_mul, conjTranspose_conjTranspose, hD.eq, hTinv_pd.isHermitian.eq,
        Matrix.mul_assoc]
    have hC_ray := (hqtCirculant_rayleigh_and_log_det hD hf (by omega : 3 ≤ N + 1)).1
    have hW_ray : t ≤ rayleighMin W := by
      let _ : Invertible T := hT_pd.isUnit.invertible
      refine le_rayleighMin_iff.mpr fun y ↦ ?_
      let x : Fin N × Fin d → ℂ := -((T⁻¹ * B) *ᵥ y.ofLp)
      let z : EuclideanSpace ℂ (Fin (N + 1) × Fin d) :=
        WithLp.toLp 2 (Sum.elim x y.ofLp ∘ (circSplitEquiv d N).symm)
      have hnorm : ‖y‖ ^ 2 ≤ ‖z‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq (x := z), ← (circSplitEquiv d N).sum_comp]
        simp only [z, Function.comp_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type,
          Sum.elim_inl, Sum.elim_inr, EuclideanSpace.norm_sq_eq]
        linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ‖x i‖]
      have hinner : inner ℂ z ((hqtCirculant D E (N + 1)).toEuclideanLin z) =
          inner ℂ y (W.toEuclideanLin y) := by
        rw [inner_toEuclideanLin_eq_dot, inner_toEuclideanLin_eq_dot]
        have hsub : star z.ofLp ⬝ᵥ (hqtCirculant D E (N + 1) *ᵥ z.ofLp) =
            star (Sum.elim x y.ofLp) ⬝ᵥ (((hqtCirculant D E (N + 1)).submatrix
              (circSplitEquiv d N) (circSplitEquiv d N)) *ᵥ Sum.elim x y.ofLp) := by
          simp only [z, dotProduct, mulVec, submatrix_apply, Pi.star_apply]
          refine (Equiv.sum_comp (circSplitEquiv d N) _).symm.trans
            (Finset.sum_congr rfl fun p _ ↦ ?_)
          simp only [Function.comp_apply, Equiv.symm_apply_apply]
          exact congr_arg _ ((Equiv.sum_comp (circSplitEquiv d N) _).symm.trans
            (Finset.sum_congr rfl fun q _ ↦ by simp))
        rw [hsub, hqtCirculant_submatrix_circSplitEquiv D E hN]
        have hschur := Matrix.schur_complement_eq₁₁ B D x y.ofLp hT_herm
        have hx0 : x + (T⁻¹ * B) *ᵥ y.ofLp = 0 := neg_add_cancel _
        simpa [T, B, W, dotProduct_mulVec, hx0] using hschur
      have hle2 := le_trans (mul_le_mul_of_nonneg_right hC_ray (sq_nonneg ‖z‖))
        (rayleighMin_mul_norm_sq_le (hqtCirculant D E (N + 1)) z)
      rw [hinner] at hle2
      exact le_trans (mul_le_mul_of_nonneg_left hnorm hf.le) hle2
    have hW_pd : W.PosDef := (posDef_iff_rayleighMin_pos hW_herm).mpr (lt_of_lt_of_le hf hW_ray)
    have hdet_C : (hqtCirculant D E (N + 1)).det = T.det * W.det := by
      let _ : Invertible T := hT_pd.isUnit.invertible
      rw [← Matrix.det_submatrix_equiv_self (circSplitEquiv d N) (hqtCirculant D E (N + 1)),
        hqtCirculant_submatrix_circSplitEquiv D E hN]
      simpa [W, invOf_eq_nonsing_inv] using Matrix.det_fromBlocks₁₁ T B Bᴴ D
    have hT_det := Complex.pos_iff.mp hT_pd.det_pos
    have hW_det := Complex.pos_iff.mp hW_pd.det_pos
    have hlog_add : Real.log (hqtCirculant D E (N + 1)).det.re =
        Real.log T.det.re + Real.log W.det.re := by
      have hre : (hqtCirculant D E (N + 1)).det.re = T.det.re * W.det.re := by
        rw [hdet_C, Complex.mul_re, ← hT_det.2, ← hW_det.2, mul_zero, sub_zero]
      rw [hre, Real.log_mul hT_det.1.ne' hW_det.1.ne']
    have heig_bounds :
        ∀ i : Fin d, t ≤ hW_herm.eigenvalues i ∧ hW_herm.eigenvalues i ≤ U_bound := by
      intro i
      let v : EuclideanSpace ℂ (Fin d) := hW_herm.eigenvectorBasis i
      have hv_norm : ‖v‖ = 1 := hW_herm.eigenvectorBasis.orthonormal.1 i
      have hv_inner : (inner ℂ v (W.toEuclideanLin v)).re = hW_herm.eigenvalues i := by
        have hlin : W.toEuclideanLin v = (hW_herm.eigenvalues i : ℂ) • v := by
          ext x; simpa [← Matrix.toEuclideanCLM_apply, Matrix.ofLp_toEuclideanCLM] using
            congr_fun (hW_herm.mulVec_eigenvectorBasis i) x
        rw [hlin, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]; simp
      have hlow : t ≤ hW_herm.eigenvalues i := by
        have h1 := le_trans (mul_le_mul_of_nonneg_right hW_ray (sq_nonneg ‖v‖))
          (rayleighMin_mul_norm_sq_le W v)
        rwa [hv_norm, one_pow, mul_one, hv_inner] at h1
      have hsub_nonneg : 0 ≤ (inner ℂ v ((Bᴴ * T⁻¹ * B).toEuclideanLin v)).re := by
        let bv : Fin N × Fin d → ℂ := B *ᵥ v.ofLp
        have heq : star v.ofLp ⬝ᵥ ((Bᴴ * T⁻¹ * B) *ᵥ v.ofLp) = star bv ⬝ᵥ (T⁻¹ *ᵥ bv) := by
          rw [Matrix.mul_assoc, Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
            Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
        rw [inner_toEuclideanLin_eq_dot, heq]
        exact (Complex.nonneg_iff.mp (hTinv_pd.posSemidef.dotProduct_mulVec_nonneg bv)).1
      have hD_le : (inner ℂ v (D.toEuclideanLin v)).re ≤ ‖D‖ := by
        have h1 := (Complex.re_le_norm _).trans (norm_inner_le_norm v (D.toEuclideanLin v))
        have h2 := (Matrix.toEuclideanCLM (𝕜 := ℂ) D).le_opNorm v
        rw [Matrix.toEuclideanCLM_apply, Matrix.l2_opNorm_toEuclideanCLM, hv_norm, mul_one] at h2
        rw [hv_norm, one_mul] at h1; exact h1.trans h2
      have hW_exp : (inner ℂ v (W.toEuclideanLin v)).re =
          (inner ℂ v (D.toEuclideanLin v)).re -
            (inner ℂ v ((Bᴴ * T⁻¹ * B).toEuclideanLin v)).re := by
        dsimp only [W]; simp [sub_eq_add_neg, map_add, map_neg, inner_add_right, inner_neg_right]
      exact ⟨hlow, le_trans (by linarith) (le_max_right t ‖D‖)⟩
    have hW_det_eq : W.det.re = ∏ i : Fin d, hW_herm.eigenvalues i := by
      rw [hW_herm.det_eq_prod_eigenvalues]; simp [← Complex.ofReal_prod]
    have hlog_low : (d : ℝ) * Real.log t ≤ Real.log W.det.re := by
      rw [← Real.log_pow]; refine Real.log_le_log (pow_pos hf d) ?_
      rw [hW_det_eq]; simpa [Finset.prod_const] using
        finset_prod_le_prod_real Finset.univ (fun _ _ ↦ hf.le) fun i _ ↦ (heig_bounds i).1
    have hlog_high : Real.log W.det.re ≤ (d : ℝ) * Real.log U_bound := by
      rw [← Real.log_pow]; refine Real.log_le_log hW_det.1 ?_
      rw [hW_det_eq]; simpa [Finset.prod_const] using finset_prod_le_prod_real Finset.univ
        (fun i _ ↦ le_trans hf.le (heig_bounds i).1) fun i _ ↦ (heig_bounds i).2
    refine ⟨Real.log W.det.re, abs_le.mpr ⟨?_, ?_⟩, by linarith⟩
    · linarith [neg_le_neg (le_max_left |(d : ℝ) * Real.log t| |(d : ℝ) * Real.log U_bound|),
        neg_abs_le ((d : ℝ) * Real.log t)]
    · exact le_trans hlog_high (le_trans (le_abs_self _) (le_max_right _ _))
  let rSeq : ℕ → ℝ := fun N ↦
    Real.log (hqtCirculant D E (N + 1)).det.re - Real.log (hqtBulk D E N).det.re
  have hr_tendsto : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * rSeq N) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).mul_const C_log)
    filter_upwards [eventually_ge_atTop 2] with N hN
    obtain ⟨r, hr_abs, hr_eq⟩ := hschur_step N hN
    have hr_val : rSeq N = r := by dsimp only [rSeq]; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ)⁻¹), hr_val]
    exact mul_le_mul_of_nonneg_left hr_abs (by positivity)
  have hratio : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    refine Tendsto.congr' (f₁ := fun N : ℕ ↦ 1 + (N : ℝ)⁻¹) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hN_ne : (N : ℝ) ≠ 0 := by positivity
      push_cast; rw [add_div, div_self hN_ne, one_div]
    · simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
  have hcomb : Tendsto (fun N : ℕ ↦
      (((N + 1 : ℕ) : ℝ) / (N : ℝ)) *
        (((N + 1 : ℕ) : ℝ)⁻¹ * Real.log (hqtCirculant D E (N + 1)).det.re) -
      (N : ℝ)⁻¹ * rSeq N) atTop (𝓝 I_lim) := by
    simpa using (hratio.mul hcirc_lim).sub hr_tendsto
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with N hN
  have hN1 : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  dsimp only [rSeq]; field_simp [hN1]; ring

/-- Rayleigh monotonicity, symbol-infimum characterization, and block tridiagonal Szegő
log-determinant limit for the bulk Toeplitz matrices `hqtBulk D E N`. -/
theorem lem_secondo {d : ℕ} [NeZero d] {D E : Matrix (Fin d) (Fin d) ℂ} (hD : D.IsHermitian) :
    (∀ t : ℝ, (∃ Ns : ℕ → ℕ, Tendsto Ns atTop atTop ∧
        ∀ k : ℕ, 1 ≤ Ns k ∧ t ≤ rayleighMin (hqtBulk D E (Ns k))) →
      ∀ N : ℕ, 1 ≤ N → t ≤ rayleighMin (hqtBulk D E N)) ∧
    (∀ t : ℝ, (∀ N : ℕ, 1 ≤ N → t ≤ rayleighMin (hqtBulk D E N)) ↔ t ≤ hqtSymbolInf D E) ∧
    (0 < hqtSymbolInf D E →
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * Real.log (hqtBulk D E N).det.re) atTop
        (𝓝 ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.log (hqtSymbol D E θ).det.re))) :=
  ⟨fun _ ↦ lem_secondo_part1 D E, lem_secondo_part2 D E, lem_secondo_part3 hD⟩

end BulkRayleigh

end Papers.arxiv_2204_08059
