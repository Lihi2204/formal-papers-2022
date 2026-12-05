module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hussein Nassar, Andrew N. Norris, Guoliang
   Huang, "Waves over a periodic progressive modulation: A python tutorial", arXiv:2211.06294,
   https://arxiv.org/abs/2211.06294. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06294.BlochSpectral

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Reciprocity and Even Dispersion of Time-Independent Chains

Formalizes the non-modulated and time-independent baseline of Section 3.6 ("What non-reciprocity
looks like", lines 523--525) of Nassar, Norris, and Huang (`arXiv:2211.06294v1`) under standard
Lean axioms (see `NonReciprocity` for the breakdown of reciprocity under progressive modulation):

1. **Homogeneous non-modulated chain (`Z = 1`) sine dispersion**:
   unit-cell compatibility/stiffness entries, characteristic polynomial and spectrum of
   `blochChainMatrix 1`, `homDispersionFreq`, exact `IsComplexChainSol` plane waves,
   `blochMonodromy` Floquet multipliers, and `Z`-branch folding via `blochRoot`.
2. **Time-independent periodic chain reciprocity and even dispersion (`Z ≥ 1`)**:
   `timeRevMatrix` and `swapPhaseBlocks` involutions, conjugations on `blochChainMatrix` and
   `blochMonodromy`, invariance of `charpoly`/`spectrum` and real trace under `Q ↔ Q*`, plus
   solution-level time-reversal and conjugation symmetries.

## Main declarations

* `Papers.arxiv_2211_06294.homDispersionFreq`,
  `Papers.arxiv_2211_06294.charpoly_blochChainMatrix_one`,
  `Papers.arxiv_2211_06294.mem_spectrum_blochMonodromy_one_iff`,
  `Papers.arxiv_2211_06294.charpoly_shiftedReducedMonodromy_hom_fold`,
  `Papers.arxiv_2211_06294.charpoly_blochMonodromy_hom_fold`.
* `Papers.arxiv_2211_06294.timeRevMatrix`, `Papers.arxiv_2211_06294.swapPhaseBlocks`,
  `Papers.arxiv_2211_06294.timeRevMatrix_conj_blochMonodromy_const`,
  `Papers.arxiv_2211_06294.charpoly_blochMonodromy_const_conj`,
  `Papers.arxiv_2211_06294.charpoly_blochMonodromy_const_neg_wave`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2211.06294v1`), Section 3.6
(lines 523--525).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2211_06294

open Complex Polynomial
open scoped Matrix Matrix.Norms.Operator Topology

attribute [local instance] Matrix.linftyOpTopologicalSpace

noncomputable section

private theorem starRingEnd_exp_I_mul_ofReal (q : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * q)) = Complex.exp (Complex.I * (-q : ℝ)) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]; congr 1; push_cast; ring

private theorem norm_exp_I_mul_ofReal (q : ℝ) : ‖Complex.exp (Complex.I * q)‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private theorem star_eq_inv_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) : star z = z⁻¹ := by
  rw [Complex.star_def]; symm
  exact inv_eq_of_mul_eq_one_right (by rw [mul_comm, Complex.conj_mul', hz]; norm_num)

private theorem cos_eq_one_sub_two_sin_sq (q : ℝ) :
    Real.cos q = 1 - 2 * Real.sin (q / 2) ^ 2 := by
  have h := Real.sin_sq_eq_half_sub (q / 2); rw [show 2 * (q / 2) = q by ring] at h; linarith

private theorem exp_linear_eq {A B : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    (L : A →L[ℝ] B) (hpow : ∀ (x : A) (k : ℕ), L (x ^ k) = L x ^ k) (x : A) :
    L (NormedSpace.exp x) = NormedSpace.exp (L x) := by
  have h := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) x).map L L.continuous
  have ht : (⇑L ∘ fun k : ℕ ↦ (NormedSpace.expSeries ℝ A k) (fun _ ↦ x)) =
      fun k ↦ (NormedSpace.expSeries ℝ B k) (fun _ ↦ L x) := funext fun k ↦ by
    simp [NormedSpace.expSeries_apply_eq, L.map_smul, hpow]
  rw [ht] at h; exact h.unique (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (L x))

private theorem exp_diagonal_op {m : Type*} [Fintype m] [DecidableEq m] (v : m → ℂ) :
    NormedSpace.exp (Matrix.diagonal v) = Matrix.diagonal (fun i ↦ Complex.exp (v i)) := by
  let L : (m → ℂ) →L[ℝ] Matrix m m ℂ :=
    ({ toFun := Matrix.diagonal, map_add' := fun _ _ ↦ (Matrix.diagonal_add _ _).symm,
       map_smul' := fun r x ↦ by
         ext i j; by_cases hij : i = j <;> simp [hij] } :
      (m → ℂ) →ₗ[ℝ] Matrix m m ℂ).toContinuousLinearMap
  have h1 := exp_linear_eq L (fun x k ↦ (Matrix.diagonal_pow x k).symm) v
  have h2 : ∀ i, NormedSpace.exp v i = Complex.exp (v i) := fun i ↦ by
    rw [Complex.exp_eq_exp_ℂ]
    exact exp_linear_eq (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : m ↦ ℂ) i)
      (fun _ _ ↦ rfl) v
  exact h1.symm.trans (congrArg Matrix.diagonal (funext h2))

private theorem exp_neg_op {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    NormedSpace.exp (-A) = (NormedSpace.exp A)⁻¹ := by
  refine (Matrix.inv_eq_right_inv ?_).symm
  rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl A)),
    add_neg_cancel, NormedSpace.exp_zero]

private theorem exp_transpose_op {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    NormedSpace.exp Aᵀ = (NormedSpace.exp A)ᵀ := by
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    ({ toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
       map_smul' := fun r M ↦ Matrix.transpose_smul r M } :
      Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ).toContinuousLinearMap
  exact (exp_linear_eq L Matrix.transpose_pow A).symm

private theorem exp_conjTranspose_op {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    NormedSpace.exp Aᴴ = (NormedSpace.exp A)ᴴ := by
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ :=
    ({ toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add,
       map_smul' := fun (r : ℝ) M ↦ by simp [Matrix.conjTranspose_smul] } :
      Matrix n n ℂ →ₗ[ℝ] Matrix n n ℂ).toContinuousLinearMap
  exact (exp_linear_eq L Matrix.conjTranspose_pow A).symm

/-! ### Homogeneous Non-Modulated Chain (`Z = 1`) and Sine Dispersion -/

section HomogeneousSineDispersion

theorem blochCompatMatrix_one_apply (Q : ℂ) :
    blochCompatMatrix 1 Q 0 0 = Q - 1 := by simp [blochCompatMatrix_apply]

theorem blochStiffMatrix_one_apply (q k₀ : ℝ) :
    blochStiffMatrix 1 (Complex.exp (Complex.I * q)) (fun _ ↦ k₀) 0 0 =
      ((4 * k₀ * Real.sin (q / 2) ^ 2 : ℝ) : ℂ) := by
  set Q : ℂ := Complex.exp (Complex.I * q)
  have hQ_mul : starRingEnd ℂ Q * Q = 1 := by
    rw [Complex.conj_mul', norm_exp_I_mul_ofReal]; norm_num
  have hQ_add : Q + starRingEnd ℂ Q = 2 * (Real.cos q : ℂ) := by
    rw [starRingEnd_exp_I_mul_ofReal, show Q = (Real.cos q : ℂ) + (Real.sin q : ℂ) * Complex.I
      from by dsimp only [Q]; rw [mul_comm, Complex.exp_ofReal_mul_I],
      show Complex.exp (Complex.I * (-q : ℝ)) = (Real.cos q : ℂ) - (Real.sin q : ℂ) * Complex.I
      from by rw [mul_comm, Complex.exp_ofReal_mul_I]; simp [sub_eq_add_neg, neg_mul]]; ring
  rw [blochStiffMatrix_def, Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_one]
  simp only [Matrix.conjTranspose_apply, blochCompatMatrix_one_apply, Matrix.mul_apply,
    Fin.sum_univ_one, Matrix.diagonal_apply, ↓reduceIte, Complex.star_def, map_sub, map_one]
  calc (starRingEnd ℂ Q - 1) * ((k₀ : ℂ) * (Q - 1))
      = (k₀ : ℂ) * (starRingEnd ℂ Q * Q - (Q + starRingEnd ℂ Q) + 1) := by ring
    _ = ((4 * k₀ * Real.sin (q / 2) ^ 2 : ℝ) : ℂ) := by
        rw [hQ_mul, hQ_add, cos_eq_one_sub_two_sin_sq q]; push_cast; ring

theorem charpoly_blochChainMatrix_one (q : ℝ) {m₀ : ℝ} (hm₀ : m₀ ≠ 0) (k₀ : ℝ) :
    (blochChainMatrix 1 (Complex.exp (Complex.I * q)) (fun _ ↦ m₀) (fun _ ↦ k₀)).charpoly =
      Polynomial.X ^ 2 + Polynomial.C ((4 * k₀ / m₀ * Real.sin (q / 2) ^ 2 : ℝ) : ℂ) := by
  let A := blochChainMatrix 1 (Complex.exp (Complex.I * q)) (fun _ ↦ m₀) (fun _ ↦ k₀)
  let e := finSumFinEquiv (m := 1) (n := 1)
  have hs0 : e.symm 0 = Sum.inl 0 := by decide
  have hs1 : e.symm 1 = Sum.inr 0 := by decide
  have hM : (massMatrix (fun _ : Fin 1 ↦ m₀))⁻¹.map Complex.ofReal 0 0 = (m₀ : ℂ)⁻¹ := by
    rw [massMatrix_inv_eq_diagonal (fun _ ↦ hm₀)]; simp
  have h00 : Matrix.reindex e e A 0 0 = 0 := by
    change A (e.symm 0) (e.symm 0) = 0; rw [hs0]; simp [A, blochChainMatrix_apply]
  have h01 : Matrix.reindex e e A 0 1 = (m₀ : ℂ)⁻¹ := by
    change A (e.symm 0) (e.symm 1) = _; rw [hs0, hs1]
    rw [show A = blochChainMatrix 1 _ _ _ from rfl, blochChainMatrix_def,
      Matrix.fromBlocks_apply₁₂, hM]
  have h10 : Matrix.reindex e e A 1 0 = -((4 * k₀ * Real.sin (q / 2) ^ 2 : ℝ) : ℂ) := by
    change A (e.symm 1) (e.symm 0) = _; rw [hs1, hs0]
    rw [show A = blochChainMatrix 1 _ _ _ from rfl, blochChainMatrix_def,
      Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, blochStiffMatrix_one_apply]
  have h11 : Matrix.reindex e e A 1 1 = 0 := by
    change A (e.symm 1) (e.symm 1) = 0; rw [hs1]; simp [A, blochChainMatrix_apply]
  rw [← Matrix.charpoly_reindex e A, Matrix.charpoly_fin_two, Matrix.trace_fin_two,
    Matrix.det_fin_two, h00, h11, h01, h10]
  simp only [zero_mul, sub_zero, zero_sub, Polynomial.C_0, add_zero, mul_neg, neg_neg]
  congr 1; push_cast; field_simp [hm₀]

theorem mem_spectrum_blochChainMatrix_one_iff (q : ℝ) {m₀ : ℝ} (hm₀ : m₀ ≠ 0) (k₀ : ℝ)
    (μ : ℂ) :
    μ ∈ spectrum ℂ
        (blochChainMatrix 1 (Complex.exp (Complex.I * q)) (fun _ ↦ m₀) (fun _ ↦ k₀)) ↔
      μ ^ 2 = -((4 * k₀ / m₀ * Real.sin (q / 2) ^ 2 : ℝ) : ℂ) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_blochChainMatrix_one q hm₀ k₀,
    Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, add_eq_zero_iff_eq_neg]

/-- Exact dispersion frequency `ω(q) = 2 * √(k₀ / m₀) * |sin (q / 2)|` of the homogeneous
non-modulated chain. -/
def homDispersionFreq (m₀ k₀ q : ℝ) : ℝ := 2 * Real.sqrt (k₀ / m₀) * |Real.sin (q / 2)|

theorem homDispersionFreq_def (m₀ k₀ q : ℝ) :
    homDispersionFreq m₀ k₀ q = 2 * Real.sqrt (k₀ / m₀) * |Real.sin (q / 2)| := by rfl

@[simp, grind =] theorem homDispersionFreq_apply (m₀ k₀ q : ℝ) :
    homDispersionFreq m₀ k₀ q = 2 * Real.sqrt (k₀ / m₀) * |Real.sin (q / 2)| := by rfl

theorem homDispersionFreq_neg (m₀ k₀ q : ℝ) :
    homDispersionFreq m₀ k₀ (-q) = homDispersionFreq m₀ k₀ q := by
  simp [homDispersionFreq_apply, neg_div]

theorem sq_homDispersionFreq {m₀ k₀ : ℝ} (hm₀ : 0 < m₀) (hk₀ : 0 ≤ k₀) (q : ℝ) :
    homDispersionFreq m₀ k₀ q ^ 2 = 4 * k₀ / m₀ * Real.sin (q / 2) ^ 2 := by
  rw [homDispersionFreq_apply, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hk₀ hm₀.le), sq_abs]
  ring

theorem mem_spectrum_blochChainMatrix_one_iff_pm (q : ℝ) {m₀ k₀ : ℝ} (hm₀ : 0 < m₀)
    (hk₀ : 0 ≤ k₀) (μ : ℂ) :
    μ ∈ spectrum ℂ
        (blochChainMatrix 1 (Complex.exp (Complex.I * q)) (fun _ ↦ m₀) (fun _ ↦ k₀)) ↔
      μ = Complex.I * homDispersionFreq m₀ k₀ q ∨
        μ = -(Complex.I * homDispersionFreq m₀ k₀ q) := by
  rw [mem_spectrum_blochChainMatrix_one_iff q hm₀.ne' k₀ μ, ← sq_homDispersionFreq hm₀ hk₀ q,
    Complex.ofReal_pow, show -((homDispersionFreq m₀ k₀ q : ℂ) ^ 2) =
      (Complex.I * homDispersionFreq m₀ k₀ q) ^ 2 by rw [mul_pow, Complex.I_sq]; ring,
    sq_eq_sq_iff_eq_or_eq_neg]

/-- Exact complex plane-wave solutions `uₙ(t) = Q^n exp(-i ω t)` on a homogeneous chain of `N`
nodes for `Q ^ N = 1` and `ω ^ 2 = 4 * k₀ / m₀ * sin (q / 2) ^ 2`. -/
theorem isComplexChainSol_planeWave (N : ℕ) [NeZero N] {m₀ : ℝ} (hm₀ : m₀ ≠ 0) (k₀ : ℝ)
    {q ω : ℝ} (hQN : Complex.exp (Complex.I * q) ^ N = 1)
    (hω : ω ^ 2 = 4 * k₀ / m₀ * Real.sin (q / 2) ^ 2) :
    IsComplexChainSol (fun _ (_ : Fin N) ↦ m₀) (fun _ (_ : Fin N) ↦ k₀)
      (fun t n ↦ Complex.exp (Complex.I * q) ^ (n : ℕ) * Complex.exp (-Complex.I * ω * t))
      (fun t n ↦ (-Complex.I * ω * m₀) *
        (Complex.exp (Complex.I * q) ^ (n : ℕ) * Complex.exp (-Complex.I * ω * t))) := by
  rw [isComplexChainSol_iff]; intro t n; set Q : ℂ := Complex.exp (Complex.I * q)
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * ω * (s : ℂ)))
      ((-Complex.I * ω) * Complex.exp (-Complex.I * ω * (t : ℂ))) t :=
    (((hasDerivAt_id' t).ofReal_comp.const_mul (-Complex.I * ω)).cexp).congr_deriv (by simp; ring)
  refine ⟨by convert hexp.const_mul (Q ^ (n : ℕ)) using 1; field_simp [hm₀], ?_⟩
  have hn_add : ∀ m : Fin N, Q ^ ((m + 1 : Fin N) : ℕ) = Q * Q ^ (m : ℕ) := fun m ↦ by
    by_cases h : (m : ℕ) + 1 = N
    · have h0 : m + 1 = 0 := by ext; simp [Fin.val_add, h]
      rw [h0, Fin.val_zero, pow_zero, ← hQN, congrArg (Q ^ ·) h.symm, pow_succ']
    · have hlt : (m : ℕ) + 1 < N := lt_of_le_of_ne m.isLt h
      rw [show ((m + 1 : Fin N) : ℕ) = (m : ℕ) + 1 by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < N), Nat.mod_eq_of_lt hlt],
        pow_succ']
  have hn_sub : Q ^ ((n - 1 : Fin N) : ℕ) = Q⁻¹ * Q ^ (n : ℕ) := by
    have hn_eq := hn_add (n - 1); rw [sub_add_cancel] at hn_eq
    rw [hn_eq, inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]
  have hsum : Q + Q⁻¹ - 2 = -((4 * Real.sin (q / 2) ^ 2 : ℝ) : ℂ) := by
    rw [inv_eq_of_mul_eq_one_right (by dsimp only [Q]; rw [← Complex.exp_add]; simp :
          Q * Complex.exp (Complex.I * (-q : ℝ)) = 1),
      show Q = (Real.cos q : ℂ) + (Real.sin q : ℂ) * Complex.I by
        dsimp only [Q]; rw [mul_comm, Complex.exp_ofReal_mul_I],
      show Complex.exp (Complex.I * (-q : ℝ)) = (Real.cos q : ℂ) - (Real.sin q : ℂ) * Complex.I by
        rw [mul_comm, Complex.exp_ofReal_mul_I]; simp [sub_eq_add_neg, neg_mul],
      cos_eq_one_sub_two_sin_sq q]; push_cast; ring
  have hω_c : (ω : ℂ) ^ 2 * (m₀ : ℂ) = 4 * (k₀ : ℂ) * (Real.sin (q / 2) : ℂ) ^ 2 := by
    exact_mod_cast (by rw [hω]; field_simp [hm₀] : ω ^ 2 * m₀ = 4 * k₀ * Real.sin (q / 2) ^ 2)
  have hcoeff : (-Complex.I * ω * (m₀ : ℂ)) * (-Complex.I * ω) = (k₀ : ℂ) * (Q + Q⁻¹ - 2) := by
    rw [hsum, show (-Complex.I * ω * (m₀ : ℂ)) * (-Complex.I * ω) =
        Complex.I ^ 2 * ((ω : ℂ) ^ 2 * (m₀ : ℂ)) by ring, Complex.I_sq, neg_one_mul, hω_c]
    push_cast; ring
  refine ((hexp.const_mul (Q ^ (n : ℕ))).const_mul (-Complex.I * ω * (m₀ : ℂ))).congr_deriv ?_
  calc _ = ((-Complex.I * ω * (m₀ : ℂ)) * (-Complex.I * ω)) *
          (Q ^ (n : ℕ) * Complex.exp (-Complex.I * ω * (t : ℂ))) := by ring
    _ = _ := by rw [hcoeff, hn_add n, hn_sub]; ring

theorem charpoly_blochMonodromy_one (q : ℝ) {m₀ k₀ : ℝ} (hm₀ : 0 < m₀) (hk₀ : 0 ≤ k₀)
    (T : ℝ) :
    (blochMonodromy 1 (Complex.exp (Complex.I * q))
        (fun _ _ ↦ m₀) (fun _ _ ↦ k₀) T).charpoly =
      (Polynomial.X - Polynomial.C (Complex.exp (Complex.I * homDispersionFreq m₀ k₀ q * T))) *
        (Polynomial.X -
          Polynomial.C (Complex.exp (-Complex.I * homDispersionFreq m₀ k₀ q * T))) := by
  let ω := homDispersionFreq m₀ k₀ q
  let A := blochChainMatrix 1 (Complex.exp (Complex.I * q)) (fun _ ↦ m₀) (fun _ ↦ k₀)
  have hM : (massMatrix (fun _ : Fin 1 ↦ m₀))⁻¹.map Complex.ofReal = (m₀ : ℂ)⁻¹ • 1 := by
    rw [massMatrix_inv_eq_diagonal (fun _ ↦ hm₀.ne')]; ext i j; fin_cases i; fin_cases j; simp
  have hK : blochStiffMatrix 1 (Complex.exp (Complex.I * q)) (fun _ ↦ k₀) =
      ((m₀ : ℂ) * (ω : ℂ) ^ 2) • 1 := by
    ext i j; fin_cases i; fin_cases j
    change blochStiffMatrix 1 _ _ 0 0 = _; rw [blochStiffMatrix_one_apply]; simp only
      [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    exact_mod_cast (by rw [sq_homDispersionFreq hm₀ hk₀ q]; field_simp [hm₀.ne'] :
      4 * k₀ * Real.sin (q / 2) ^ 2 = m₀ * ω ^ 2)
  have hA : A = Matrix.fromBlocks 0 ((m₀ : ℂ)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℂ))
      (-(((m₀ : ℂ) * (ω : ℂ) ^ 2) • 1)) 0 := by dsimp only [A]; rw [blochChainMatrix_def, hM, hK]
  have hbm : blochMonodromy 1 (Complex.exp (Complex.I * q)) (fun _ _ ↦ m₀) (fun _ _ ↦ k₀) T =
      NormedSpace.exp (T • A) := by
    rw [blochMonodromy_def, blochChainFund_def]; exact TauCeti.dysonSeriesLeft_const A T
  by_cases hω0 : ω = 0
  · have hA2 : A ^ 2 = 0 := by rw [sq, hA, hω0]; simp [Matrix.fromBlocks_multiply]
    have hexp : NormedSpace.exp (T • A) = 1 + T • A := by
      rw [NormedSpace.exp_eq_tsum ℝ]; dsimp only
      rw [tsum_eq_sum (s := Finset.range 2) fun n hn ↦ by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' (by
          rw [Finset.mem_range, not_lt] at hn; exact hn : 2 ≤ n)
        rw [pow_add, smul_pow, smul_pow, hA2, smul_zero, mul_zero, smul_zero]]
      simp [Finset.sum_range_succ]
    let e := finSumFinEquiv (m := 1) (n := 1)
    have hs0 : e.symm 0 = Sum.inl 0 := by decide
    have hs1 : e.symm 1 = Sum.inr 0 := by decide
    rw [hbm, hexp, ← Matrix.charpoly_reindex e (1 + T • A), Matrix.charpoly_fin_two,
      Matrix.trace_fin_two, Matrix.det_fin_two]
    have h00 : Matrix.reindex e e (1 + T • A) 0 0 = 1 := by
      change (1 + T • A) (e.symm 0) (e.symm 0) = 1; rw [hs0]; simp [hA]
    have h11 : Matrix.reindex e e (1 + T • A) 1 1 = 1 := by
      change (1 + T • A) (e.symm 1) (e.symm 1) = 1; rw [hs1]; simp [hA]
    have h10 : Matrix.reindex e e (1 + T • A) 1 0 = 0 := by
      change (1 + T • A) (e.symm 1) (e.symm 0) = 0; rw [hs1, hs0]; simp [hA, hω0]
    rw [h00, h11, h10, show homDispersionFreq m₀ k₀ q = 0 from hω0]; simp; ring
  · set c : ℂ := Complex.I * ω * m₀
    have hcne : c ≠ 0 := by simp [c, hω0, hm₀.ne', Complex.I_ne_zero]
    let P : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := Matrix.fromBlocks 1 1 (c • 1) (-c • 1)
    let Pinv : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
      ((2 : ℂ)⁻¹) • Matrix.fromBlocks 1 (c⁻¹ • 1) 1 (-c⁻¹ • 1)
    have hPPinv : P * Pinv = 1 := by
      rw [Matrix.mul_smul, show P * Matrix.fromBlocks 1 (c⁻¹ • 1) 1 (-c⁻¹ • 1) = (2 : ℂ) • 1 by
        ext x y; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
          simp [P, Matrix.fromBlocks_multiply, inv_mul_cancel₀ hcne] <;> norm_num,
        smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    let u : (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ)ˣ :=
      ⟨P, Pinv, hPPinv, (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hPPinv⟩
    let D : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ :=
      Matrix.diagonal (Sum.elim (fun _ ↦ Complex.I * ω) (fun _ ↦ -(Complex.I * ω)))
    have hAD : A = (u : Matrix _ _ ℂ) * D * ((u⁻¹ : _ˣ) : Matrix _ _ ℂ) := by
      change A = P * D * Pinv
      ext x y; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [hA, D, P, Pinv, Matrix.mul_apply, Fintype.sum_sum_type, c] <;>
        field_simp [Complex.I_ne_zero, hω0, hm₀.ne'] <;> simp [Complex.I_sq] <;> ring
    have hExpD : NormedSpace.exp (T • D) = Matrix.diagonal (Sum.elim
        (fun _ ↦ Complex.exp (Complex.I * ω * T)) (fun _ ↦ Complex.exp (-Complex.I * ω * T))) := by
      dsimp only [D]; rw [← Matrix.diagonal_smul, exp_diagonal_op]
      ext i j; rcases i with i | i <;> rcases j with j | j <;>
        simp [Matrix.diagonal_apply, Algebra.smul_def] <;> ring_nf
    have hexp_c := Matrix.exp_units_conj u (T • D)
    change NormedSpace.exp ((u : Matrix _ _ ℂ) * (T • D) * ((u⁻¹ : _ˣ) : Matrix _ _ ℂ)) =
      (u : Matrix _ _ ℂ) * NormedSpace.exp (T • D) * ((u⁻¹ : _ˣ) : Matrix _ _ ℂ) at hexp_c
    rw [hbm, hAD, ← Matrix.smul_mul, ← Matrix.mul_smul, hexp_c,
      Matrix.coe_units_inv, Matrix.charpoly_units_conj, hExpD, Matrix.charpoly_diagonal]
    dsimp only [ω]; simp [Fintype.prod_sum_type, neg_mul]

theorem mem_spectrum_blochMonodromy_one_iff (q : ℝ) {m₀ k₀ : ℝ} (hm₀ : 0 < m₀) (hk₀ : 0 ≤ k₀)
    (T : ℝ) (μ : ℂ) :
    μ ∈ spectrum ℂ (blochMonodromy 1 (Complex.exp (Complex.I * q))
        (fun _ _ ↦ m₀) (fun _ _ ↦ k₀) T) ↔
      μ = Complex.exp (Complex.I * homDispersionFreq m₀ k₀ q * T) ∨
        μ = Complex.exp (-Complex.I * homDispersionFreq m₀ k₀ q * T) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, charpoly_blochMonodromy_one q hm₀ hk₀ T,
    Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- `Z`-branch folding of the homogeneous chain's shifted reduced monodromy polynomial via
`blochRoot`. -/
theorem charpoly_shiftedReducedMonodromy_hom_fold (Z : ℕ) [NeZero Z] (m₀ k₀ τ : ℝ)
    (hm₀ : m₀ ≠ 0) :
    ((shiftedReducedMonodromy (fun _ (_ : Fin (1 * Z)) ↦ m₀) (fun _ _ ↦ k₀) τ).map
        Complex.ofReal).charpoly =
      ∏ ℓ : Fin Z,
        (blochShiftedReducedMonodromy 1 (blochRoot Z ℓ) (fun _ _ ↦ m₀) (fun _ _ ↦ k₀)
          τ).charpoly := by
  have hprof : ∀ a : ℝ, cellProfile 1 Z (fun _ (_ : Fin (1 * Z)) ↦ a) = fun _ _ ↦ a :=
    fun _ ↦ by ext; rw [cellProfile_apply]
  simpa only [hprof] using charpoly_shiftedReducedMonodromy_eq_prod 1 Z continuous_const
    continuous_const (fun _ _ ↦ hm₀)
    ((isCellPeriodic_iff 1 Z (fun _ (_ : Fin (1 * Z)) ↦ m₀)).2 fun _ _ ↦ rfl)
    ((isCellPeriodic_iff 1 Z (fun _ (_ : Fin (1 * Z)) ↦ k₀)).2 fun _ _ ↦ rfl) τ

private def dftMatrix (Z : ℕ) (Q₀ : ℂ) : Matrix (Fin Z) (Fin Z) ℂ :=
  Matrix.of fun i j ↦ (Q₀ * blochRoot Z j) ^ (i : ℕ)

private theorem dftMatrix_conjTranspose_mul (Z : ℕ) [NeZero Z] {Q₀ : ℂ} (hQ₀ : ‖Q₀‖ = 1) :
    (dftMatrix Z Q₀)ᴴ * dftMatrix Z Q₀ = (Z : ℂ) • (1 : Matrix (Fin Z) (Fin Z) ℂ) := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dftMatrix, Matrix.of_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  have hnorm : ∀ r : Fin Z, ‖blochRoot Z r‖ = 1 := fun r ↦ by
    rw [blochRoot_def, show 2 * Real.pi * Complex.I * (r : ℕ) / (Z : ℕ) =
      ((2 * Real.pi * ((r : ℕ) : ℝ) / (Z : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hterm : ∀ i r s : Fin Z,
      star ((Q₀ * blochRoot Z r) ^ (i : ℕ)) * (Q₀ * blochRoot Z s) ^ (i : ℕ) =
        ((blochRoot Z r)⁻¹ * blochRoot Z s) ^ (i : ℕ) := fun i r s ↦ by
    rw [star_pow, star_mul, star_eq_inv_of_norm_eq_one hQ₀, star_eq_inv_of_norm_eq_one (hnorm r),
      mul_comm (blochRoot Z r)⁻¹ Q₀⁻¹, ← mul_pow, mul_assoc, mul_left_comm (blochRoot Z r)⁻¹ Q₀,
      inv_mul_cancel_left₀ (fun h ↦ zero_ne_one (by rwa [h, norm_zero] at hQ₀))]
  simp_rw [hterm]
  by_cases hjk : j = k
  · subst hjk; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hjk), Fin.sum_univ_eq_sum_range]
    set z := (blochRoot Z j)⁻¹ * blochRoot Z k
    have hz1 : z ≠ 1 := fun hz ↦ hjk (blochRoot_injective Z (by
      have hne : blochRoot Z j ≠ 0 := by rw [blochRoot_def]; exact Complex.exp_ne_zero _
      calc blochRoot Z j = blochRoot Z j * z := by rw [hz, mul_one]
        _ = blochRoot Z k := by simp only [z]; field_simp [hne]))
    rw [geom_sum_eq hz1, show z ^ Z = 1 by
      rw [mul_pow, inv_pow, blochRoot_pow_eq_one Z j, blochRoot_pow_eq_one Z k, inv_one, one_mul],
      sub_self, zero_div]

private theorem blochCompatMatrix_mul_dftMatrix (Z : ℕ) [NeZero Z] {Q₀ : ℂ} :
    blochCompatMatrix Z (Q₀ ^ Z) * dftMatrix Z Q₀ =
      dftMatrix Z Q₀ * Matrix.diagonal (fun j ↦ Q₀ * blochRoot Z j - 1) := by
  ext i j; rw [Matrix.mul_apply, Matrix.mul_diagonal]
  have hcol : (blochCompatMatrix Z (Q₀ ^ Z) *ᵥ fun r ↦ (Q₀ * blochRoot Z j) ^ (r : ℕ)) i =
      (Q₀ * blochRoot Z j) ^ (i : ℕ) * (Q₀ * blochRoot Z j - 1) := by
    rw [blochCompatMatrix_mulVec_apply]
    by_cases hi : (i : ℕ) + 1 = Z
    · have hi0 : i + 1 = 0 := by ext; simp [Fin.val_add, hi]
      rw [hi0, Fin.val_zero, pow_zero, ite_eq_left_iff.mpr (fun h ↦ absurd hi h), mul_one,
        show Q₀ ^ Z = (Q₀ * blochRoot Z j) ^ ((i : ℕ) + 1) by
          rw [hi, mul_pow, blochRoot_pow_eq_one Z j, mul_one], pow_succ']; ring
    · have hiLt : (i : ℕ) + 1 < Z := lt_of_le_of_ne i.isLt hi
      have hval : ((i + 1 : Fin Z) : ℕ) = (i : ℕ) + 1 := by
        rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < Z), Nat.mod_eq_of_lt hiLt]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), one_mul, hval, pow_succ']; ring
  simpa [Matrix.mulVec, dotProduct, dftMatrix] using hcol

/-- Homogeneous `Z`-branch folding of `blochMonodromy`: `charpoly (blochMonodromy Z Q m₀ k₀ T)`
factors as the product over `j : Fin Z` of `1`-node Bloch monodromy polynomials. -/
theorem charpoly_blochMonodromy_hom_fold (Z : ℕ) [NeZero Z] (q m₀ k₀ T : ℝ) (hm₀ : m₀ ≠ 0) :
    (blochMonodromy Z (Complex.exp (Complex.I * q))
        (fun _ _ ↦ m₀) (fun _ _ ↦ k₀) T).charpoly =
      ∏ j : Fin Z,
        (blochMonodromy 1
          (Complex.exp (Complex.I * (q / Z + 2 * Real.pi * (j : ℕ) / Z)))
          (fun _ _ ↦ m₀) (fun _ _ ↦ k₀) T).charpoly := by
  let Q₀ := Complex.exp (Complex.I * ((q / Z : ℝ) : ℂ))
  have hQZ : Q₀ ^ Z = Complex.exp (Complex.I * q) := by
    dsimp only [Q₀]; rw [← Complex.exp_nat_mul]
    congr 1; push_cast; field_simp [Nat.cast_ne_zero.2 (NeZero.ne Z)]
  have hζ : ∀ j : Fin Z, Q₀ * blochRoot Z j =
      Complex.exp (Complex.I * (q / Z + 2 * Real.pi * (j : ℕ) / Z)) := fun j ↦ by
    dsimp only [Q₀]; rw [blochRoot_def, ← Complex.exp_add]; congr 1; push_cast; ring
  let U := dftMatrix Z Q₀
  let Uinv := (Z : ℂ)⁻¹ • Uᴴ
  have hU_invL : Uinv * U = 1 := by
    rw [show Uinv = (Z : ℂ)⁻¹ • Uᴴ from rfl, Matrix.smul_mul,
      dftMatrix_conjTranspose_mul Z (norm_exp_I_mul_ofReal (q / Z)), smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne Z)), one_smul]
  have hU_invR : U * Uinv = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).1 hU_invL
  let D : Matrix (Fin Z) (Fin Z) ℂ := Matrix.diagonal (fun j ↦ Q₀ * blochRoot Z j - 1)
  have hAU : blochCompatMatrix Z (Q₀ ^ Z) * U = U * D := blochCompatMatrix_mul_dftMatrix Z
  have hA_eq : blochCompatMatrix Z (Q₀ ^ Z) = U * D * Uinv := by
    rw [← Matrix.mul_one (blochCompatMatrix Z _), ← hU_invR, ← Matrix.mul_assoc, hAU]
  have hAH_eq : (blochCompatMatrix Z (Q₀ ^ Z))ᴴ = U * Dᴴ * Uinv := by
    have ht := congrArg Matrix.conjTranspose hAU
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul] at ht
    rw [← Matrix.one_mul (blochCompatMatrix Z (Q₀ ^ Z))ᴴ, ← hU_invR, Matrix.mul_assoc,
      show Uinv = (Z : ℂ)⁻¹ • Uᴴ from rfl, Matrix.smul_mul, ht, ← Matrix.mul_smul,
      Matrix.mul_assoc]
  have hK_eq : blochStiffMatrix Z (Q₀ ^ Z) (fun _ ↦ k₀) = U * ((k₀ : ℂ) • (Dᴴ * D)) * Uinv := by
    rw [blochStiffMatrix_def, show Matrix.diagonal (fun _ : Fin Z ↦ (k₀ : ℂ)) = (k₀ : ℂ) • 1
        from by ext a b; by_cases hab : a = b <;> simp [hab],
      Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hAH_eq, hA_eq]
    calc (k₀ : ℂ) • ((U * Dᴴ * Uinv) * (U * D * Uinv))
        = (k₀ : ℂ) • (U * Dᴴ * (Uinv * U) * D * Uinv) := by simp [Matrix.mul_assoc]
      _ = U * ((k₀ : ℂ) • (Dᴴ * D)) * Uinv := by
          rw [hU_invL, Matrix.mul_one]
          simp only [Uinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, smul_comm (k₀ : ℂ)]
  let B : Fin Z → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ := fun j ↦
    blochChainMatrix 1 (Q₀ * blochRoot Z j) (fun _ ↦ m₀) (fun _ ↦ k₀)
  let e : (Fin 1 ⊕ Fin 1) × Fin Z ≃ Fin Z ⊕ Fin Z :=
    { toFun := fun ⟨x, j⟩ ↦ match x with | Sum.inl _ => Sum.inl j | Sum.inr _ => Sum.inr j
      invFun := fun x ↦ match x with | Sum.inl j => (Sum.inl 0, j) | Sum.inr j => (Sum.inr 0, j)
      left_inv := fun ⟨x, j⟩ ↦ by rcases x with i | i <;> fin_cases i <;> rfl
      right_inv := fun x ↦ by rcases x with j | j <;> rfl }
  let P : Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ := Matrix.fromBlocks U 0 0 U
  let Pinv : Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ := Matrix.fromBlocks Uinv 0 0 Uinv
  let uP : (Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ)ˣ :=
    ⟨P, Pinv, by simp [P, Pinv, Matrix.fromBlocks_multiply, hU_invR, Matrix.fromBlocks_one],
      by simp [P, Pinv, Matrix.fromBlocks_multiply, hU_invL, Matrix.fromBlocks_one]⟩
  have hM_inv : (massMatrix (fun _ : Fin Z ↦ m₀))⁻¹.map Complex.ofReal =
      (m₀ : ℂ)⁻¹ • (1 : Matrix (Fin Z) (Fin Z) ℂ) := by
    rw [massMatrix_inv_eq_diagonal (fun _ ↦ hm₀)]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hM1 : (massMatrix (fun _ : Fin 1 ↦ m₀))⁻¹.map Complex.ofReal 0 0 = (m₀ : ℂ)⁻¹ := by
    rw [massMatrix_inv_eq_diagonal (fun _ ↦ hm₀)]; simp
  have hDD : Dᴴ * D = Matrix.diagonal
      (fun j ↦ star (Q₀ * blochRoot Z j - 1) * (Q₀ * blochRoot Z j - 1)) := by
    dsimp only [D]; rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]; rfl
  have hblk : (Matrix.blockDiagonal B).reindex e e =
      Matrix.fromBlocks 0 ((m₀ : ℂ)⁻¹ • 1) (-((k₀ : ℂ) • (Dᴴ * D))) 0 := by
    rw [hDD]; ext x y; rcases x with i | i <;> rcases y with j | j <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal_apply, e,
        Equiv.coe_fn_symm_mk, B, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.neg_apply, smul_eq_mul, blochChainMatrix_apply,
        hM1, blochStiffMatrix_def, Matrix.mul_apply, Matrix.conjTranspose_apply,
        blochCompatMatrix_one_apply, Matrix.diagonal_apply, Fin.sum_univ_one] <;>
      by_cases hij : i = j <;> simp [hij]; ring
  have hconjA : blochChainMatrix Z (Q₀ ^ Z) (fun _ ↦ m₀) (fun _ ↦ k₀) =
      (uP : Matrix _ _ ℂ) * (Matrix.blockDiagonal B).reindex e e *
        ((uP⁻¹ : _ˣ) : Matrix _ _ ℂ) := by
    rw [blochChainMatrix_def, hM_inv, hK_eq, hblk]; change _ = P * _ * Pinv
    simp [P, Pinv, Matrix.fromBlocks_multiply, hU_invR]
  let M₂ := Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ
  let Lblk : (Fin Z → M₂) →L[ℝ] Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ :=
    ({ toFun := fun C ↦ (Matrix.reindexAlgEquiv ℝ ℂ e) (Matrix.blockDiagonal C),
       map_add' := fun _ _ ↦ by rw [Matrix.blockDiagonal_add, map_add],
       map_smul' := fun r C ↦ by
         rw [Matrix.blockDiagonal_smul]; exact map_smul (Matrix.reindexAlgEquiv ℝ ℂ e) r _ } :
      (Fin Z → M₂) →ₗ[ℝ] _).toContinuousLinearMap
  have hLpow : ∀ (C : Fin Z → M₂) (k : ℕ), Lblk (C ^ k) = Lblk C ^ k := fun C k ↦ by
    change Matrix.reindexAlgEquiv ℝ ℂ e (Matrix.blockDiagonal (C ^ k)) =
      (Matrix.reindexAlgEquiv ℝ ℂ e (Matrix.blockDiagonal C)) ^ k
    rw [Matrix.blockDiagonal_pow, map_pow]
  have hExp_j : ∀ j : Fin Z, NormedSpace.exp (T • B) j = NormedSpace.exp (T • B j) := fun j ↦
    exp_linear_eq (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin Z ↦ M₂) j)
      (fun _ _ ↦ rfl) (T • B)
  have hExp_eq : NormedSpace.exp (T • B) = fun j ↦ blochMonodromy 1 (Q₀ * blochRoot Z j)
      (fun _ _ ↦ m₀) (fun _ _ ↦ k₀) T := funext fun j ↦ by
    rw [hExp_j j, blochMonodromy_def, blochChainFund_def]
    exact (TauCeti.dysonSeriesLeft_const (B j) T).symm
  have hExpBlk : NormedSpace.exp (T • (Matrix.blockDiagonal B).reindex e e) =
      (Matrix.blockDiagonal fun j ↦ blochMonodromy 1 (Q₀ * blochRoot Z j)
        (fun _ _ ↦ m₀) (fun _ _ ↦ k₀) T).reindex e e := by
    have hL := (exp_linear_eq Lblk hLpow (T • B)).symm
    rw [map_smul Lblk T B] at hL
    change NormedSpace.exp (T • (Matrix.blockDiagonal B).reindex e e) =
      (Matrix.blockDiagonal (NormedSpace.exp (T • B))).reindex e e at hL
    rw [hL, hExp_eq]
  have hbm_Z : blochMonodromy Z (Q₀ ^ Z) (fun _ _ ↦ m₀) (fun _ _ ↦ k₀) T =
      NormedSpace.exp (T • blochChainMatrix Z (Q₀ ^ Z) (fun _ ↦ m₀) (fun _ ↦ k₀)) := by
    rw [blochMonodromy_def, blochChainFund_def]; exact TauCeti.dysonSeriesLeft_const _ T
  have hexp_uP := Matrix.exp_units_conj uP (T • (Matrix.blockDiagonal B).reindex e e)
  change NormedSpace.exp ((uP : Matrix _ _ ℂ) * (T • (Matrix.blockDiagonal B).reindex e e) *
      ((uP⁻¹ : _ˣ) : Matrix _ _ ℂ)) =
    (uP : Matrix _ _ ℂ) * NormedSpace.exp (T • (Matrix.blockDiagonal B).reindex e e) *
      ((uP⁻¹ : _ˣ) : Matrix _ _ ℂ) at hexp_uP
  rw [← hQZ, hbm_Z, hconjA, ← Matrix.smul_mul, ← Matrix.mul_smul, hexp_uP,
    Matrix.coe_units_inv, Matrix.charpoly_units_conj, hExpBlk, Matrix.charpoly_reindex]
  have hch : (Matrix.blockDiagonal fun j : Fin Z ↦ blochMonodromy 1 (Q₀ * blochRoot Z j)
      (fun _ _ ↦ m₀) (fun _ _ ↦ k₀) T).charmatrix =
      Matrix.blockDiagonal (fun j ↦ (blochMonodromy 1 (Q₀ * blochRoot Z j)
        (fun _ _ ↦ m₀) (fun _ _ ↦ k₀) T).charmatrix) := by
    refine Matrix.ext fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ↦ ?_
    by_cases h : b₁ = b₂ <;> simp [Matrix.charmatrix, Matrix.scalar_apply,
      Matrix.diagonal_apply, Matrix.blockDiagonal_apply, h]
  rw [Matrix.charpoly, hch, Matrix.det_blockDiagonal]; simp_rw [hζ]; rfl

end HomogeneousSineDispersion

/-! ### Constant-Coefficient Propagators, Reciprocity Symmetries, and Even Dispersion -/

section ConstantReciprocity

/-- Time-reversal block involution `R = diag(I, -I)` on `Fin Z ⊕ Fin Z`. -/
def timeRevMatrix (Z : ℕ) : Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ :=
  Matrix.fromBlocks 1 0 0 (-1)

theorem timeRevMatrix_def (Z : ℕ) :
    timeRevMatrix Z = Matrix.fromBlocks (1 : Matrix (Fin Z) (Fin Z) ℂ) 0 0 (-1) := by rfl

@[simp, grind =] theorem timeRevMatrix_apply (Z : ℕ) (i j : Fin Z ⊕ Fin Z) :
    timeRevMatrix Z i j =
      Matrix.fromBlocks (1 : Matrix (Fin Z) (Fin Z) ℂ) 0 0 (-1) i j := by rfl

@[simp] theorem timeRevMatrix_mul_self (Z : ℕ) : timeRevMatrix Z * timeRevMatrix Z = 1 := by
  rw [timeRevMatrix_def, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]

theorem isUnit_timeRevMatrix (Z : ℕ) : IsUnit (timeRevMatrix Z) :=
  ⟨⟨timeRevMatrix Z, timeRevMatrix Z, timeRevMatrix_mul_self Z, timeRevMatrix_mul_self Z⟩, rfl⟩

@[simp] theorem inv_timeRevMatrix (Z : ℕ) : (timeRevMatrix Z)⁻¹ = timeRevMatrix Z :=
  Matrix.inv_eq_right_inv (timeRevMatrix_mul_self Z)

/-- Phase-block swap involution `P = [[0, I], [I, 0]]` on `Fin Z ⊕ Fin Z`. -/
def swapPhaseBlocks (Z : ℕ) : Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ :=
  Matrix.fromBlocks 0 1 1 0

theorem swapPhaseBlocks_def (Z : ℕ) :
    swapPhaseBlocks Z = Matrix.fromBlocks (0 : Matrix (Fin Z) (Fin Z) ℂ) 1 1 0 := by rfl

@[simp, grind =] theorem swapPhaseBlocks_apply (Z : ℕ) (i j : Fin Z ⊕ Fin Z) :
    swapPhaseBlocks Z i j =
      Matrix.fromBlocks (0 : Matrix (Fin Z) (Fin Z) ℂ) 1 1 0 i j := by rfl

@[simp] theorem swapPhaseBlocks_mul_self (Z : ℕ) : swapPhaseBlocks Z * swapPhaseBlocks Z = 1 := by
  rw [swapPhaseBlocks_def, Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]

theorem isUnit_swapPhaseBlocks (Z : ℕ) : IsUnit (swapPhaseBlocks Z) :=
  ⟨⟨swapPhaseBlocks Z, swapPhaseBlocks Z, swapPhaseBlocks_mul_self Z, swapPhaseBlocks_mul_self Z⟩,
    rfl⟩

@[simp] theorem inv_swapPhaseBlocks (Z : ℕ) : (swapPhaseBlocks Z)⁻¹ = swapPhaseBlocks Z :=
  Matrix.inv_eq_right_inv (swapPhaseBlocks_mul_self Z)

@[simp] theorem swapPhaseBlocks_transpose (Z : ℕ) : (swapPhaseBlocks Z)ᵀ = swapPhaseBlocks Z := by
  rw [swapPhaseBlocks_def, Matrix.fromBlocks_transpose]; simp

private def timeRevUnit (Z : ℕ) : (Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ)ˣ :=
  ⟨timeRevMatrix Z, timeRevMatrix Z, timeRevMatrix_mul_self Z, timeRevMatrix_mul_self Z⟩

private def swapPhaseUnit (Z : ℕ) : (Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ)ˣ :=
  ⟨swapPhaseBlocks Z, swapPhaseBlocks Z, swapPhaseBlocks_mul_self Z, swapPhaseBlocks_mul_self Z⟩

theorem timeRevMatrix_conj_blochChainMatrix (Z : ℕ) [NeZero Z] (Q : ℂ) (m₀ k₀ : Fin Z → ℝ) :
    timeRevMatrix Z * blochChainMatrix Z Q m₀ k₀ * timeRevMatrix Z =
      -blochChainMatrix Z Q m₀ k₀ := by
  rw [timeRevMatrix_def, blochChainMatrix_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]; simp

theorem swapPhaseBlocks_conj_blochChainMatrix (Z : ℕ) [NeZero Z] (Q : ℂ) (m₀ k₀ : Fin Z → ℝ) :
    swapPhaseBlocks Z * blochChainMatrix Z Q m₀ k₀ * swapPhaseBlocks Z =
      (blochChainMatrix Z Q m₀ k₀)ᴴ := by
  have hM : ((massMatrix m₀)⁻¹.map Complex.ofReal)ᴴ = (massMatrix m₀)⁻¹.map Complex.ofReal := by
    have hsym : (massMatrix m₀)⁻¹.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, (isSymm_massMatrix m₀).eq]
    ext i j; simp [hsym.apply i j]
  rw [swapPhaseBlocks_def, blochChainMatrix_def, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.conjTranspose_neg, (isHermitian_blochStiffMatrix Z Q k₀).eq, hM]; simp

theorem blochChainMatrix_conj_eq_swapPhaseBlocks_transpose (Z : ℕ) [NeZero Z] (Q : ℂ)
    (m₀ k₀ : Fin Z → ℝ) :
    blochChainMatrix Z (starRingEnd ℂ Q) m₀ k₀ =
      swapPhaseBlocks Z * (blochChainMatrix Z Q m₀ k₀)ᵀ * swapPhaseBlocks Z := by
  have ht := congrArg Matrix.transpose (swapPhaseBlocks_conj_blochChainMatrix Z Q m₀ k₀)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, swapPhaseBlocks_transpose,
    ← Matrix.mul_assoc] at ht
  have h1 : (blochChainMatrix Z Q m₀ k₀).map (starRingEnd ℂ) = (blochChainMatrix Z Q m₀ k₀)ᴴᵀ := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  rw [blochChainMatrix_conj, h1, ← ht]

/-- Constant-coefficient monodromy via matrix exponential (`TauCeti.dysonSeriesLeft_const`). -/
theorem blochMonodromy_const (Z : ℕ) [NeZero Z] (Q : ℂ) (m₀ k₀ : Fin Z → ℝ) (T : ℝ) :
    blochMonodromy Z Q (fun _ ↦ m₀) (fun _ ↦ k₀) T =
      NormedSpace.exp (T • blochChainMatrix Z Q m₀ k₀) := by
  rw [blochMonodromy_def, blochChainFund_def]
  exact TauCeti.dysonSeriesLeft_const (blochChainMatrix Z Q m₀ k₀) T

theorem timeRevMatrix_conj_blochMonodromy_const (Z : ℕ) [NeZero Z] (Q : ℂ) (m₀ k₀ : Fin Z → ℝ)
    (T : ℝ) :
    timeRevMatrix Z * blochMonodromy Z Q (fun _ ↦ m₀) (fun _ ↦ k₀) T * timeRevMatrix Z =
      (blochMonodromy Z Q (fun _ ↦ m₀) (fun _ ↦ k₀) T)⁻¹ := by
  have h := Matrix.exp_units_conj (timeRevUnit Z) (T • blochChainMatrix Z Q m₀ k₀)
  change NormedSpace.exp (timeRevMatrix Z * (T • blochChainMatrix Z Q m₀ k₀) * timeRevMatrix Z) =
    timeRevMatrix Z * NormedSpace.exp (T • blochChainMatrix Z Q m₀ k₀) * timeRevMatrix Z at h
  rw [Matrix.mul_smul, Matrix.smul_mul, timeRevMatrix_conj_blochChainMatrix, smul_neg,
    exp_neg_op] at h
  rw [blochMonodromy_const]; exact h.symm

theorem swapPhaseBlocks_conj_blochMonodromy_const (Z : ℕ) [NeZero Z] (Q : ℂ) (m₀ k₀ : Fin Z → ℝ)
    (T : ℝ) :
    swapPhaseBlocks Z * blochMonodromy Z Q (fun _ ↦ m₀) (fun _ ↦ k₀) T * swapPhaseBlocks Z =
      (blochMonodromy Z Q (fun _ ↦ m₀) (fun _ ↦ k₀) T)ᴴ := by
  have h := Matrix.exp_units_conj (swapPhaseUnit Z) (T • blochChainMatrix Z Q m₀ k₀)
  change NormedSpace.exp (swapPhaseBlocks Z * (T • blochChainMatrix Z Q m₀ k₀) *
      swapPhaseBlocks Z) = swapPhaseBlocks Z * NormedSpace.exp (T • blochChainMatrix Z Q m₀ k₀) *
      swapPhaseBlocks Z at h
  rw [Matrix.mul_smul, Matrix.smul_mul, swapPhaseBlocks_conj_blochChainMatrix,
    show T • (blochChainMatrix Z Q m₀ k₀)ᴴ = (T • blochChainMatrix Z Q m₀ k₀)ᴴ by
      simp [Matrix.conjTranspose_smul], exp_conjTranspose_op] at h
  rw [blochMonodromy_const]; exact h.symm

theorem blochMonodromy_const_conj_eq_swapPhaseBlocks_transpose (Z : ℕ) [NeZero Z] (Q : ℂ)
    (m₀ k₀ : Fin Z → ℝ) (T : ℝ) :
    blochMonodromy Z (starRingEnd ℂ Q) (fun _ ↦ m₀) (fun _ ↦ k₀) T =
      swapPhaseBlocks Z * (blochMonodromy Z Q (fun _ ↦ m₀) (fun _ ↦ k₀) T)ᵀ *
        swapPhaseBlocks Z := by
  rw [blochMonodromy_const, blochMonodromy_const,
    blochChainMatrix_conj_eq_swapPhaseBlocks_transpose]
  have h := Matrix.exp_units_conj (swapPhaseUnit Z) (T • (blochChainMatrix Z Q m₀ k₀)ᵀ)
  change NormedSpace.exp (swapPhaseBlocks Z * (T • (blochChainMatrix Z Q m₀ k₀)ᵀ) *
      swapPhaseBlocks Z) = swapPhaseBlocks Z * NormedSpace.exp (T • (blochChainMatrix Z Q m₀ k₀)ᵀ) *
      swapPhaseBlocks Z at h
  rw [Matrix.mul_smul, Matrix.smul_mul] at h
  rwa [← Matrix.transpose_smul, exp_transpose_op] at h

theorem charpoly_blochChainMatrix_conj (Z : ℕ) [NeZero Z] (Q : ℂ) (m₀ k₀ : Fin Z → ℝ) :
    (blochChainMatrix Z (starRingEnd ℂ Q) m₀ k₀).charpoly =
      (blochChainMatrix Z Q m₀ k₀).charpoly := by
  rw [blochChainMatrix_conj_eq_swapPhaseBlocks_transpose]
  simpa [swapPhaseUnit] using
    (Matrix.charpoly_units_conj (swapPhaseUnit Z) (blochChainMatrix Z Q m₀ k₀)ᵀ).trans
      (Matrix.charpoly_transpose _)

theorem spectrum_blochChainMatrix_conj (Z : ℕ) [NeZero Z] (Q : ℂ) (m₀ k₀ : Fin Z → ℝ) :
    spectrum ℂ (blochChainMatrix Z (starRingEnd ℂ Q) m₀ k₀) =
      spectrum ℂ (blochChainMatrix Z Q m₀ k₀) := by
  ext μ; simp_rw [Matrix.mem_spectrum_iff_isRoot_charpoly]; rw [charpoly_blochChainMatrix_conj]

theorem charpoly_blochMonodromy_const_conj (Z : ℕ) [NeZero Z] (Q : ℂ) (m₀ k₀ : Fin Z → ℝ)
    (T : ℝ) :
    (blochMonodromy Z (starRingEnd ℂ Q) (fun _ ↦ m₀) (fun _ ↦ k₀) T).charpoly =
      (blochMonodromy Z Q (fun _ ↦ m₀) (fun _ ↦ k₀) T).charpoly := by
  rw [blochMonodromy_const_conj_eq_swapPhaseBlocks_transpose]
  simpa [swapPhaseUnit] using (Matrix.charpoly_units_conj (swapPhaseUnit Z)
    (blochMonodromy Z Q (fun _ ↦ m₀) (fun _ ↦ k₀) T)ᵀ).trans (Matrix.charpoly_transpose _)

theorem spectrum_blochMonodromy_const_conj (Z : ℕ) [NeZero Z] (Q : ℂ) (m₀ k₀ : Fin Z → ℝ)
    (T : ℝ) :
    spectrum ℂ (blochMonodromy Z (starRingEnd ℂ Q) (fun _ ↦ m₀) (fun _ ↦ k₀) T) =
      spectrum ℂ (blochMonodromy Z Q (fun _ ↦ m₀) (fun _ ↦ k₀) T) := by
  ext μ; simp_rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  rw [charpoly_blochMonodromy_const_conj]

theorem charpoly_blochMonodromy_const_neg_wave (Z : ℕ) [NeZero Z] (q : ℝ) (m₀ k₀ : Fin Z → ℝ)
    (T : ℝ) :
    (blochMonodromy Z (Complex.exp (Complex.I * (-q : ℝ))) (fun _ ↦ m₀) (fun _ ↦ k₀) T).charpoly =
      (blochMonodromy Z (Complex.exp (Complex.I * q)) (fun _ ↦ m₀) (fun _ ↦ k₀) T).charpoly := by
  rw [← starRingEnd_exp_I_mul_ofReal]; exact charpoly_blochMonodromy_const_conj Z _ m₀ k₀ T

theorem spectrum_blochMonodromy_const_neg_wave (Z : ℕ) [NeZero Z] (q : ℝ) (m₀ k₀ : Fin Z → ℝ)
    (T : ℝ) :
    spectrum ℂ (blochMonodromy Z (Complex.exp (Complex.I * (-q : ℝ)))
        (fun _ ↦ m₀) (fun _ ↦ k₀) T) =
      spectrum ℂ (blochMonodromy Z (Complex.exp (Complex.I * q)) (fun _ ↦ m₀) (fun _ ↦ k₀) T) := by
  ext μ; simp_rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
  rw [charpoly_blochMonodromy_const_neg_wave]

theorem trace_blochMonodromy_const_im (Z : ℕ) [NeZero Z] (Q : ℂ) (m₀ k₀ : Fin Z → ℝ) (T : ℝ) :
    (blochMonodromy Z Q (fun _ ↦ m₀) (fun _ ↦ k₀) T).trace.im = 0 := by
  let Lc : Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ →L[ℝ]
      Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ :=
    ({ toFun := fun M ↦ M.map (starRingEnd ℂ),
       map_add' := fun _ _ ↦ by ext i j; simp,
       map_smul' := fun r M ↦ by ext i j; simp [Complex.real_smul] } :
      Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ →ₗ[ℝ] _).toContinuousLinearMap
  have hLpow : ∀ (M : Matrix (Fin Z ⊕ Fin Z) (Fin Z ⊕ Fin Z) ℂ) (k : ℕ),
      Lc (M ^ k) = Lc M ^ k := fun M k ↦ by
    induction k with
    | zero => ext i j; by_cases h : i = j <;> simp [Lc, h]
    | succ k ih => rw [pow_succ, pow_succ, ← ih]; ext i j; simp [Lc, Matrix.mul_apply]
  have hM_conj : blochMonodromy Z (starRingEnd ℂ Q) (fun _ ↦ m₀) (fun _ ↦ k₀) T =
      (blochMonodromy Z Q (fun _ ↦ m₀) (fun _ ↦ k₀) T).map (starRingEnd ℂ) := by
    rw [blochMonodromy_const, blochMonodromy_const, blochChainMatrix_conj]
    have hL := (exp_linear_eq Lc hLpow (T • blochChainMatrix Z Q m₀ k₀)).symm
    rwa [map_smul] at hL
  have htr : starRingEnd ℂ (blochMonodromy Z Q (fun _ ↦ m₀) (fun _ ↦ k₀) T).trace =
      (blochMonodromy Z Q (fun _ ↦ m₀) (fun _ ↦ k₀) T).trace := by
    have h1 := congrArg Matrix.trace hM_conj
    rw [blochMonodromy_const_conj_eq_swapPhaseBlocks_transpose, Matrix.trace_mul_cycle,
      swapPhaseBlocks_mul_self, Matrix.one_mul, Matrix.trace_transpose] at h1
    simpa [Matrix.trace, Matrix.diag] using h1.symm
  exact Complex.conj_eq_iff_im.1 htr

/-- Solution-level time reversal invariance for real time-independent chains. -/
theorem IsChainSol.timeRev_const {N : ℕ} [NeZero N] {m₀ k₀ : Fin N → ℝ} {u p : ℝ → Fin N → ℝ}
    (hsol : IsChainSol (fun _ ↦ m₀) (fun _ ↦ k₀) u p) (T : ℝ) :
    IsChainSol (fun _ ↦ m₀) (fun _ ↦ k₀) (fun t ↦ u (T - t)) (fun t ↦ -p (T - t)) := by
  rw [isChainSol_iff] at hsol ⊢; intro t i
  have hT : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := (hasDerivAt_id' t).const_sub T
  obtain ⟨hu, hp⟩ := hsol (T - t) i
  refine ⟨by simpa [Function.comp_def, neg_div] using (hu.comp t hT).congr_deriv (by ring), ?_⟩
  have h1 := (hp.comp t hT).fun_neg
  rw [hasDerivAt_iff_isLittleO] at h1 ⊢; convert h1 using 2; simp

/-- Solution-level time reversal invariance for complex time-independent chains. -/
theorem IsComplexChainSol.timeRev_const {N : ℕ} [NeZero N] {m₀ k₀ : Fin N → ℝ}
    {u p : ℝ → Fin N → ℂ} (hsol : IsComplexChainSol (fun _ ↦ m₀) (fun _ ↦ k₀) u p) (T : ℝ) :
    IsComplexChainSol (fun _ ↦ m₀) (fun _ ↦ k₀) (fun t ↦ u (T - t)) (fun t ↦ -p (T - t)) := by
  rw [isComplexChainSol_iff] at hsol ⊢; intro t i
  have hT : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := (hasDerivAt_id' t).const_sub T
  obtain ⟨hu, hp⟩ := hsol (T - t) i
  refine ⟨by simpa [Function.comp_def, neg_div] using (hu.scomp t hT).congr_deriv (by simp), ?_⟩
  have h1 := (hp.scomp t hT).fun_neg
  rw [hasDerivAt_iff_isLittleO] at h1 ⊢; convert h1 using 2; simp

/-- Complex conjugation invariance of `IsComplexChainSol` on any real chain `(m, k)`. -/
theorem IsComplexChainSol.conj {N : ℕ} [NeZero N] {m k : ℝ → Fin N → ℝ} {u p : ℝ → Fin N → ℂ}
    (hsol : IsComplexChainSol m k u p) :
    IsComplexChainSol m k (fun t i ↦ starRingEnd ℂ (u t i))
      (fun t i ↦ starRingEnd ℂ (p t i)) := by
  rw [isComplexChainSol_iff] at hsol ⊢; intro t i
  obtain ⟨hu, hp⟩ := hsol t i
  exact ⟨(Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hu).congr_deriv (by simp),
    (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hp).congr_deriv (by simp)⟩

theorem IsComplexChainSol.timeRev_conj_const {N : ℕ} [NeZero N] {m₀ k₀ : Fin N → ℝ}
    {u p : ℝ → Fin N → ℂ} (hsol : IsComplexChainSol (fun _ ↦ m₀) (fun _ ↦ k₀) u p) (T : ℝ) :
    IsComplexChainSol (fun _ ↦ m₀) (fun _ ↦ k₀)
      (fun t i ↦ starRingEnd ℂ (u (T - t) i)) (fun t i ↦ -starRingEnd ℂ (p (T - t) i)) :=
  (hsol.timeRev_const T).conj

end ConstantReciprocity

end

end Papers.arxiv_2211_06294
