module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aren Karapetyan, Andrea Iannelli, John
   Lygeros, "On the Regret of $\mathcal{H}_{\infty}$ Control", arXiv:2203.16237,
   https://arxiv.org/abs/2203.16237. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Papers.arxiv_2203_16237.Defs

import Mathlib.Algebra.Order.Star.Real

/-!
# Spectral Radius, Lyapunov Convergence, and $\ell_2$ Bounds

Foundational spectral-radius decay estimates on `Matrix.realSpectralRadius`, discrete-time
Lyapunov iteration convergence (Lemma 1), and finite- and infinite-horizon $\ell_2$
Cauchy–Schwarz and block-Toeplitz inequalities for Aren Karapetyan, Andrea Iannelli, and John
Lygeros, *On the Regret of $\mathcal{H}_{\infty}$ Control* (`arXiv:2203.16237`).

## Source correspondence

- `main.tex:265-278`: convergence of forward Lyapunov iteration
  $P_{i+1} = F^\top P_i F + Q$ to the unique positive-definite Stein series solution when
  $\rho(F) < 1$.
- `main.tex:379`: Gelfand exponential decay $\|F^i\| \le c \lambda^i$ for $i \ge 1$ with
  $\lambda = (1 + \rho(F)) / 2 < 1$ and $c > 1$.
- `main.tex:371-406`: quadratic form, Cauchy–Schwarz, and upper-triangular block-Toeplitz $\ell_2$
  operator bounds used in the infinite-horizon regret bound.
-/

public section

namespace Papers.arxiv_2203_16237

open Filter Matrix
open scoped Topology InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### Spectral radius and Gelfand exponential decay -/

section SpectralRadius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Equality between `Matrix.realSpectralRadius F` and `gelfandRadius (F.map Complex.ofRealHom)`. -/
theorem realSpectralRadius_eq_gelfandRadius (F : Matrix n n ℝ) :
    F.realSpectralRadius = gelfandRadius (F.map Complex.ofRealHom) := by
  have h := (F.ofReal_realSpectralRadius_eq).trans (spectrum.spectralRadius_eq_gelfandRadius _)
  simpa [ENNReal.ofReal_eq_ofReal_iff F.realSpectralRadius_nonneg
    (gelfandRadius_nonneg (F.map Complex.ofRealHom))] using h

/-- A real square matrix has spectral radius strictly less than `1` if and only if it is Schur
stable (`main.tex:379`). -/
theorem realSpectralRadius_lt_one_iff_isSchurStable (F : Matrix n n ℝ) :
    F.realSpectralRadius < 1 ↔ F.IsSchurStable := by
  by_cases hEmpty : IsEmpty n
  · have hrad : F.realSpectralRadius = 0 := by
      simp [Matrix.realSpectralRadius_def]
    simp only [hrad, zero_lt_one, true_iff]
    exact Matrix.isSchurStable_of_isEmpty F
  · have : Nonempty n := not_isEmpty_iff.mp hEmpty
    rw [Matrix.isSchurStable_iff_spectralRadius_lt_one, ← F.ofReal_realSpectralRadius_eq]
    exact ENNReal.ofReal_lt_one.symm

omit [DecidableEq n] in
/-- When `F.realSpectralRadius < 1`, the Gelfand decay rate `(1 + F.realSpectralRadius) / 2` lies
in the open unit interval `(0, 1)`. -/
theorem gelfand_decay_rate_mem_Ioo {F : Matrix n n ℝ} (hF : F.realSpectralRadius < 1) :
    (1 + F.realSpectralRadius) / 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hnonneg := F.realSpectralRadius_nonneg
  constructor <;> linarith

private lemma opNorm_le_opNorm_map_ofReal (M : Matrix n n ℝ) :
    ‖M‖ ≤ ‖M.map Complex.ofRealHom‖ := by
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  rcases x with ⟨x⟩
  let xc : EuclideanSpace ℂ n := WithLp.toLp 2 (fun j ↦ (x j : ℂ))
  have hxc_norm : ‖xc‖ = ‖WithLp.toLp 2 x‖ := by
    simp only [EuclideanSpace.norm_eq, xc, Complex.norm_real]
  have hmap : toEuclideanCLM (𝕜 := ℂ) (M.map Complex.ofRealHom) xc =
      WithLp.toLp 2 (fun i ↦ ((toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 x)) i : ℂ)) := by
    ext i
    simp only [xc, Matrix.toEuclideanCLM_toLp, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, Complex.ofReal_sum, Complex.ofReal_mul]
  have hnorm_lhs : ‖toEuclideanCLM (𝕜 := ℝ) M (WithLp.toLp 2 x)‖ =
      ‖toEuclideanCLM (𝕜 := ℂ) (M.map Complex.ofRealHom) xc‖ := by
    rw [hmap]
    simp only [EuclideanSpace.norm_eq, Complex.norm_real]
  rw [hnorm_lhs, ← hxc_norm]
  exact ContinuousLinearMap.le_opNorm _ xc

private lemma map_ofReal_pow (F : Matrix n n ℝ) (i : ℕ) :
    (F ^ i).map Complex.ofRealHom = (F.map Complex.ofRealHom) ^ i := by
  induction i with
  | zero =>
    ext i j
    simp [Matrix.one_apply]
  | succ i ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext a b
    simp [Matrix.mul_apply]

/-- Gelfand exponential decay bound (`main.tex:379`): if `F.realSpectralRadius < 1`, there exists
`c > 1` such that `‖F ^ i‖ ≤ c * ((1 + F.realSpectralRadius) / 2) ^ i` for all `i ≥ 1`. -/
theorem exists_gelfand_pow_bound {F : Matrix n n ℝ} (hF : F.realSpectralRadius < 1) :
    ∃ c > 1, ∀ i ≥ 1, ‖F ^ i‖ ≤ c * ((1 + F.realSpectralRadius) / 2) ^ i := by
  set ρ := F.realSpectralRadius
  set lam := (1 + ρ) / 2
  have hρ_nonneg : 0 ≤ ρ := F.realSpectralRadius_nonneg
  have hlam_nonneg : 0 ≤ lam := by dsimp [lam]; linarith
  by_cases hEmpty : IsEmpty n
  · refine ⟨2, by norm_num, fun i _ ↦ ?_⟩
    have h0 : F ^ i = 0 := Subsingleton.elim _ _
    rw [h0, norm_zero]
    positivity
  · have : Nonempty n := not_isEmpty_iff.mp hEmpty
    have hρ_lt_lam : gelfandRadius (F.map Complex.ofRealHom) < lam := by
      rw [← realSpectralRadius_eq_gelfandRadius F]
      dsimp [lam, ρ]
      linarith
    obtain ⟨C, _, hC_bound⟩ :=
      norm_pow_le_mul_pow_of_gelfandRadius_lt (F.map Complex.ofRealHom) hρ_lt_lam
    refine ⟨max C 2, lt_of_lt_of_le (by norm_num) (le_max_right C 2), fun i _ ↦ ?_⟩
    calc ‖F ^ i‖ ≤ ‖(F ^ i).map Complex.ofRealHom‖ := opNorm_le_opNorm_map_ofReal (F ^ i)
      _ = ‖(F.map Complex.ofRealHom) ^ i‖ := by rw [map_ofReal_pow]
      _ ≤ C * lam ^ i := hC_bound i
      _ ≤ max C 2 * lam ^ i :=
        mul_le_mul_of_nonneg_right (le_max_left C 2) (pow_nonneg hlam_nonneg i)

/-- Joint Gelfand exponential decay bound (`main.tex:379`) providing a single constant `c > 1`
valid simultaneously for two Schur-stable matrices `F` and `FInf`. -/
theorem exists_joint_gelfand_pow_bound {F FInf : Matrix n n ℝ}
    (hF : F.realSpectralRadius < 1) (hFInf : FInf.realSpectralRadius < 1) :
    ∃ c > 1,
      (∀ i ≥ 1, ‖F ^ i‖ ≤ c * ((1 + F.realSpectralRadius) / 2) ^ i) ∧
      (∀ i ≥ 1, ‖FInf ^ i‖ ≤ c * ((1 + FInf.realSpectralRadius) / 2) ^ i) := by
  obtain ⟨c₁, hc₁, hbound₁⟩ := exists_gelfand_pow_bound hF
  obtain ⟨c₂, hc₂, hbound₂⟩ := exists_gelfand_pow_bound hFInf
  refine ⟨max c₁ c₂, lt_of_lt_of_le hc₁ (le_max_left c₁ c₂), ?_, ?_⟩
  · intro i hi
    have hlam : 0 ≤ (1 + F.realSpectralRadius) / 2 := (gelfand_decay_rate_mem_Ioo hF).1.le
    exact (hbound₁ i hi).trans
      (mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) (pow_nonneg hlam i))
  · intro i hi
    have hlam : 0 ≤ (1 + FInf.realSpectralRadius) / 2 := (gelfand_decay_rate_mem_Ioo hFInf).1.le
    exact (hbound₂ i hi).trans
      (mul_le_mul_of_nonneg_right (le_max_right c₁ c₂) (pow_nonneg hlam i))

end SpectralRadius

/-! ### Lemma 1: Discrete-time Lyapunov iteration convergence -/

section LyapunovIteration

variable {n : Type*} [Fintype n]

/-- Closed-form expansion of the `i`-th iterate of `lyapunovIter F Q P₀` (`main.tex:275`). -/
theorem lyapunovIter_eq_pow_add_sum [DecidableEq n] (F Q P₀ : Matrix n n ℝ) (i : ℕ) :
    lyapunovIter F Q P₀ i =
      (Fᵀ ^ i) * P₀ * (F ^ i) + ∑ k ∈ Finset.range i, (Fᵀ ^ k) * Q * (F ^ k) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [lyapunovIter_succ, ih, Matrix.mul_add, Matrix.add_mul, Finset.mul_sum, Finset.sum_mul,
      Finset.sum_range_succ']
    have hterm : Fᵀ * ((Fᵀ ^ i) * P₀ * (F ^ i)) * F = (Fᵀ ^ (i + 1)) * P₀ * (F ^ (i + 1)) := by
      rw [pow_succ', pow_succ]
      simp only [Matrix.mul_assoc]
    have hsum : ∑ k ∈ Finset.range i, Fᵀ * ((Fᵀ ^ k) * Q * (F ^ k)) * F =
        ∑ k ∈ Finset.range i, (Fᵀ ^ (k + 1)) * Q * (F ^ (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pow_succ', pow_succ]
      simp only [Matrix.mul_assoc]
    rw [hterm, hsum, pow_zero, pow_zero]
    simp only [Matrix.one_mul, Matrix.mul_one, add_assoc]

/-- Positive semidefiniteness is preserved along `lyapunovIter` whenever `P₀ ⪰ 0` and `Q ⪰ 0`. -/
theorem posSemidef_lyapunovIter {F Q P₀ : Matrix n n ℝ}
    (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef) (i : ℕ) :
    (lyapunovIter F Q P₀ i).PosSemidef := by
  induction i with
  | zero => exact hP₀
  | succ i ih =>
    rw [lyapunovIter_succ]
    have hconj : (Fᵀ * lyapunovIter F Q P₀ i * F).PosSemidef := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        ih.conjTranspose_mul_mul_same F
    exact hconj.add hQ

/-- Positive definiteness is preserved along `lyapunovIter` whenever `P₀ ≻ 0` and `Q ≻ 0`
(`main.tex:266`). -/
theorem posDef_lyapunovIter {F Q P₀ : Matrix n n ℝ}
    (hP₀ : P₀.PosDef) (hQ : Q.PosDef) (i : ℕ) :
    (lyapunovIter F Q P₀ i).PosDef := by
  cases i with
  | zero => exact hP₀
  | succ i =>
    rw [lyapunovIter_succ]
    have hpsd : (lyapunovIter F Q P₀ i).PosSemidef :=
      posSemidef_lyapunovIter (F := F) hP₀.posSemidef hQ.posSemidef i
    have hconj : (Fᵀ * lyapunovIter F Q P₀ i * F).PosSemidef := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hpsd.conjTranspose_mul_mul_same F
    exact hQ.posSemidef_add hconj

/-- Convergence of `lyapunovIter F Q P₀` to `Matrix.steinSeries F Q` for any Schur-stable matrix
`F`. -/
theorem tendsto_lyapunovIter [DecidableEq n] {F : Matrix n n ℝ}
    (hF : F.IsSchurStable) (Q P₀ : Matrix n n ℝ) :
    Tendsto (lyapunovIter F Q P₀) atTop (𝓝 (Matrix.steinSeries F Q)) := by
  have hF1 : Tendsto (fun i : ℕ ↦ F ^ i) atTop (𝓝 0) := Matrix.isSchurStable_iff.mp hF
  have hF2 : Tendsto (fun i : ℕ ↦ Fᵀ ^ i) atTop (𝓝 0) :=
    Matrix.isSchurStable_iff.mp hF.transpose
  have hPow : Tendsto (fun i : ℕ ↦ (Fᵀ ^ i) * P₀ * (F ^ i)) atTop (𝓝 0) := by
    simpa using (hF2.mul_const P₀).mul hF1
  have hSum : Tendsto (fun i : ℕ ↦ ∑ k ∈ Finset.range i, (Fᵀ ^ k) * Q * (F ^ k))
      atTop (𝓝 (Matrix.steinSeries F Q)) :=
    (hF.hasSum_steinSeries Q).tendsto_sum_nat
  have hTot : Tendsto
      (fun i : ℕ ↦ (Fᵀ ^ i) * P₀ * (F ^ i) + ∑ k ∈ Finset.range i, (Fᵀ ^ k) * Q * (F ^ k))
      atTop (𝓝 (0 + Matrix.steinSeries F Q)) :=
    hPow.add hSum
  rw [zero_add] at hTot
  exact hTot.congr fun i ↦ (lyapunovIter_eq_pow_add_sum F Q P₀ i).symm

/-- Existence and uniqueness of the discrete-time Lyapunov equation `Fᵀ * P * F + Q = P` for
Schur-stable `F`. -/
theorem existsUnique_stein_eq [DecidableEq n] {F : Matrix n n ℝ}
    (hF : F.IsSchurStable) (Q : Matrix n n ℝ) :
    ∃! P : Matrix n n ℝ, Fᵀ * P * F + Q = P := by
  refine ⟨Matrix.steinSeries F Q, ?_, ?_⟩
  · have hstein := hF.steinLinearMap_steinSeries Q
    rw [Matrix.steinLinearMap_apply, sub_eq_iff_eq_add'] at hstein
    exact hstein.symm
  · intro P hP
    apply hF.eq_steinSeries_of_steinLinearMap_eq
    rw [Matrix.steinLinearMap_apply, sub_eq_iff_eq_add']
    exact hP.symm

/-- Positive-semidefinite discrete Lyapunov convergence: when `F` is Schur stable, `P₀ ⪰ 0`,
and `Q ⪰ 0`, `lyapunovIter F Q P₀` converges to the unique solution `Matrix.steinSeries F Q ⪰ 0`. -/
theorem tendsto_lyapunovIter_of_posSemidef [DecidableEq n] {F Q P₀ : Matrix n n ℝ}
    (hF : F.IsSchurStable) (hP₀ : P₀.PosSemidef) (hQ : Q.PosSemidef) :
    Tendsto (lyapunovIter F Q P₀) atTop (𝓝 (Matrix.steinSeries F Q)) ∧
      (Matrix.steinSeries F Q).PosSemidef ∧
      ∃! P : Matrix n n ℝ, Fᵀ * P * F + Q = P := by
  have htend := tendsto_lyapunovIter hF Q P₀
  have hiter := posSemidef_lyapunovIter (F := F) hP₀ hQ
  have hpsd : (Matrix.steinSeries F Q).PosSemidef := by
    have hsym := hF.isSymm_steinSeries (Matrix.isHermitian_iff_isSymm.mp hQ.1)
    refine ⟨Matrix.isHermitian_iff_isSymm.mpr hsym, fun x ↦ ?_⟩
    have hmul : Tendsto (fun i ↦ lyapunovIter F Q P₀ i *ᵥ ⇑x) atTop
        (𝓝 (Matrix.steinSeries F Q *ᵥ ⇑x)) :=
      (continuous_id.matrix_mulVec continuous_const).tendsto _ |>.comp htend
    have hquad : Tendsto (fun i ↦ star ⇑x ⬝ᵥ (lyapunovIter F Q P₀ i *ᵥ ⇑x)) atTop
        (𝓝 (star ⇑x ⬝ᵥ (Matrix.steinSeries F Q *ᵥ ⇑x))) :=
      (continuous_const.dotProduct continuous_id).tendsto _ |>.comp hmul
    have hlim : 0 ≤ star ⇑x ⬝ᵥ (Matrix.steinSeries F Q *ᵥ ⇑x) :=
      ge_of_tendsto' hquad fun i ↦ by simpa using (hiter i).re_dotProduct_nonneg x
    simpa [dotProduct, Matrix.mulVec, Finsupp.sum_fintype, Finset.mul_sum, mul_assoc] using hlim
  exact ⟨htend, hpsd, existsUnique_stein_eq hF Q⟩

/-- Lemma 1 (, `main.tex:265-268`): when `F.realSpectralRadius < 1`, `P₀ ≻ 0`,
and `Q ≻ 0`, the forward Lyapunov iteration `lyapunovIter F Q P₀` converges to the unique
positive-definite solution `Matrix.steinSeries F Q` of `Fᵀ * P * F + Q = P`. -/
theorem lyapunov_iteration_converges [DecidableEq n] {F Q P₀ : Matrix n n ℝ}
    (hF : F.realSpectralRadius < 1) (hP₀ : P₀.PosDef) (hQ : Q.PosDef) :
    Tendsto (lyapunovIter F Q P₀) atTop (𝓝 (Matrix.steinSeries F Q)) ∧
      (Matrix.steinSeries F Q).PosDef ∧
      ∃! P : Matrix n n ℝ, Fᵀ * P * F + Q = P := by
  have hSchur : F.IsSchurStable := (realSpectralRadius_lt_one_iff_isSchurStable F).mp hF
  obtain ⟨htend, hpsd, huniq⟩ :=
    tendsto_lyapunovIter_of_posSemidef hSchur hP₀.posSemidef hQ.posSemidef
  have hposDef : (Matrix.steinSeries F Q).PosDef := by
    have heq : Fᵀ * Matrix.steinSeries F Q * F + Q = Matrix.steinSeries F Q := by
      have hstein := hSchur.steinLinearMap_steinSeries Q
      rw [Matrix.steinLinearMap_apply, sub_eq_iff_eq_add'] at hstein
      exact hstein.symm
    rw [← heq]
    have hconj : (Fᵀ * Matrix.steinSeries F Q * F).PosSemidef := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hpsd.conjTranspose_mul_mul_same F
    exact hQ.posSemidef_add hconj
  exact ⟨htend, hposDef, huniq⟩

end LyapunovIteration

/-! ### Quadratic forms and $\ell_2$ inequalities -/

section EigenvaluesAndL2

variable {n : Type*} [Fintype n]

private lemma norm_toLp_eq_sqrt_dotProduct (x : n → ℝ) :
    ‖WithLp.toLp 2 x‖ = √(x ⬝ᵥ x) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [dotProduct, sq]

/-- Cauchy–Schwarz and spectral-norm bilinear bound
`|x ⬝ᵥ (M *ᵥ y)| ≤ ‖M‖ * √(x ⬝ᵥ x) * √(y ⬝ᵥ y)`. -/
theorem abs_dotProduct_mulVec_le [DecidableEq n] (M : Matrix n n ℝ) (x y : n → ℝ) :
    |x ⬝ᵥ (M *ᵥ y)| ≤ ‖M‖ * √(x ⬝ᵥ x) * √(y ⬝ᵥ y) := by
  let xe : EuclideanSpace ℝ n := WithLp.toLp 2 x
  let ye : EuclideanSpace ℝ n := WithLp.toLp 2 y
  have hinner : x ⬝ᵥ (M *ᵥ y) = ⟪xe, toEuclideanCLM (𝕜 := ℝ) M ye⟫_ℝ := by
    rw [Matrix.inner_toEuclideanCLM]
  rw [hinner, ← norm_toLp_eq_sqrt_dotProduct x, ← norm_toLp_eq_sqrt_dotProduct y, mul_assoc]
  calc |⟪xe, toEuclideanCLM (𝕜 := ℝ) M ye⟫_ℝ|
      ≤ ‖xe‖ * ‖toEuclideanCLM (𝕜 := ℝ) M ye‖ := abs_real_inner_le_norm xe _
    _ ≤ ‖xe‖ * (‖toEuclideanCLM (𝕜 := ℝ) M‖ * ‖ye‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ ye) (norm_nonneg xe)
    _ = ‖M‖ * (‖xe‖ * ‖ye‖) := by
        rw [Matrix.l2_opNorm_toEuclideanCLM]
        ring

/-- Spectral-norm quadratic bound `x ⬝ᵥ (M *ᵥ x) ≤ ‖M‖ * (x ⬝ᵥ x)`. -/
theorem dotProduct_mulVec_le_norm [DecidableEq n] (M : Matrix n n ℝ) (x : n → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ ‖M‖ * (x ⬝ᵥ x) := by
  have hnonneg : 0 ≤ x ⬝ᵥ x := dotProduct_self_star_nonneg x
  calc x ⬝ᵥ (M *ᵥ x) ≤ |x ⬝ᵥ (M *ᵥ x)| := le_abs_self _
    _ ≤ ‖M‖ * √(x ⬝ᵥ x) * √(x ⬝ᵥ x) := abs_dotProduct_mulVec_le M x x
    _ = ‖M‖ * (√(x ⬝ᵥ x) * √(x ⬝ᵥ x)) := by ring
    _ = ‖M‖ * (x ⬝ᵥ x) := by rw [Real.mul_self_sqrt hnonneg]

/-- Spectral-norm quadratic bound for a symmetric matrix `x ⬝ᵥ (M *ᵥ x) ≤ ‖M‖ * (x ⬝ᵥ x)`. -/
theorem dotProduct_mulVec_le_of_isSymm [DecidableEq n] {M : Matrix n n ℝ}
    (hM : M.IsSymm) (x : n → ℝ) :
    x ⬝ᵥ (M *ᵥ x) ≤ ‖M‖ * (x ⬝ᵥ x) := by
  rw [← hM.eq]
  exact dotProduct_mulVec_le_norm Mᵀ x

/-- Nonnegativity of the finite-horizon $\ell_2$ norm `finL2Norm T u`. -/
theorem finL2Norm_nonneg (T : ℕ) (u : ℕ → n → ℝ) : 0 ≤ finL2Norm T u :=
  Real.sqrt_nonneg _

/-- Square of `finL2Norm T u` equals the partial energy sum `∑ t ∈ Finset.range T, u t ⬝ᵥ u t`. -/
theorem finL2Norm_sq (T : ℕ) (u : ℕ → n → ℝ) :
    finL2Norm T u ^ 2 = ∑ t ∈ Finset.range T, u t ⬝ᵥ u t :=
  Real.sq_sqrt (Finset.sum_nonneg fun t _ ↦ dotProduct_self_star_nonneg (u t))

/-- Finite-horizon $\ell_2$ Cauchy–Schwarz inequality:
`|∑ t ∈ Finset.range T, u t ⬝ᵥ v t| ≤ finL2Norm T u * finL2Norm T v`. -/
theorem abs_sum_dotProduct_le_finL2Norm (T : ℕ) (u v : ℕ → n → ℝ) :
    |∑ t ∈ Finset.range T, u t ⬝ᵥ v t| ≤ finL2Norm T u * finL2Norm T v := by
  classical
  have h1 : |∑ t ∈ Finset.range T, u t ⬝ᵥ v t| ≤
      ∑ t ∈ Finset.range T, √(u t ⬝ᵥ u t) * √(v t ⬝ᵥ v t) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    have hdot := abs_dotProduct_mulVec_le (1 : Matrix n n ℝ) (u t) (v t)
    rw [Matrix.one_mulVec] at hdot
    have h1norm : ‖(1 : Matrix n n ℝ)‖ ≤ 1 := by
      rw [Matrix.cstar_norm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
      simp
    calc |u t ⬝ᵥ v t| ≤ ‖(1 : Matrix n n ℝ)‖ * √(u t ⬝ᵥ u t) * √(v t ⬝ᵥ v t) := hdot
      _ ≤ 1 * √(u t ⬝ᵥ u t) * √(v t ⬝ᵥ v t) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1norm (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      _ = √(u t ⬝ᵥ u t) * √(v t ⬝ᵥ v t) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T)
    (fun t ↦ √(u t ⬝ᵥ u t)) (fun t ↦ √(v t ⬝ᵥ v t))
  have hsq_u : ∑ t ∈ Finset.range T, √(u t ⬝ᵥ u t) ^ 2 = ∑ t ∈ Finset.range T, u t ⬝ᵥ u t :=
    Finset.sum_congr rfl fun t _ ↦ Real.sq_sqrt (dotProduct_self_star_nonneg (u t))
  have hsq_v : ∑ t ∈ Finset.range T, √(v t ⬝ᵥ v t) ^ 2 = ∑ t ∈ Finset.range T, v t ⬝ᵥ v t :=
    Finset.sum_congr rfl fun t _ ↦ Real.sq_sqrt (dotProduct_self_star_nonneg (v t))
  rw [hsq_u, hsq_v] at hcs
  have hnonneg_u : 0 ≤ ∑ t ∈ Finset.range T, u t ⬝ᵥ u t :=
    Finset.sum_nonneg fun t _ ↦ by simpa using dotProduct_self_star_nonneg (u t)
  have h2 : ∑ t ∈ Finset.range T, √(u t ⬝ᵥ u t) * √(v t ⬝ᵥ v t) ≤
      finL2Norm T u * finL2Norm T v := by
    rw [finL2Norm_def, finL2Norm_def, ← Real.sqrt_mul hnonneg_u]
    exact Real.le_sqrt_of_sq_le hcs
  exact h1.trans h2

/-- Triangle inequality for the finite-horizon $\ell_2$ norm `finL2Norm`. -/
theorem finL2Norm_add_le (T : ℕ) (u v : ℕ → n → ℝ) :
    finL2Norm T (u + v) ≤ finL2Norm T u + finL2Norm T v := by
  have hnonneg : 0 ≤ finL2Norm T u + finL2Norm T v :=
    add_nonneg (finL2Norm_nonneg T u) (finL2Norm_nonneg T v)
  rw [finL2Norm_def, Real.sqrt_le_iff]
  refine ⟨hnonneg, ?_⟩
  have hexpand : ∑ t ∈ Finset.range T, (u + v) t ⬝ᵥ (u + v) t =
      (∑ t ∈ Finset.range T, u t ⬝ᵥ u t) +
        2 * (∑ t ∈ Finset.range T, u t ⬝ᵥ v t) +
        (∑ t ∈ Finset.range T, v t ⬝ᵥ v t) := by
    simp only [Pi.add_apply, dotProduct_add, add_dotProduct]
    have hcomm : ∀ t, v t ⬝ᵥ u t = u t ⬝ᵥ v t := fun t ↦ dotProduct_comm _ _
    simp only [hcomm, Finset.sum_add_distrib]
    ring
  rw [hexpand, ← finL2Norm_sq T u, ← finL2Norm_sq T v]
  have hcs : ∑ t ∈ Finset.range T, u t ⬝ᵥ v t ≤ finL2Norm T u * finL2Norm T v :=
    (le_abs_self _).trans (abs_sum_dotProduct_le_finL2Norm T u v)
  nlinarith

/-- Triangle inequality for differences under `finL2Norm`. -/
theorem finL2Norm_sub_le (T : ℕ) (u v : ℕ → n → ℝ) :
    finL2Norm T (u - v) ≤ finL2Norm T u + finL2Norm T v := by
  have heq : u - v = u + (-v) := sub_eq_add_neg u v
  have hneg : finL2Norm T (-v) = finL2Norm T v := by
    simp [finL2Norm_def]
  rw [heq, ← hneg]
  exact finL2Norm_add_le T u (-v)

/-- Monotonicity of `finL2Norm` in the horizon `T`. -/
theorem finL2Norm_mono {T₁ T₂ : ℕ} (hT : T₁ ≤ T₂) (u : ℕ → n → ℝ) :
    finL2Norm T₁ u ≤ finL2Norm T₂ u := by
  rw [finL2Norm_def, finL2Norm_def]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hT) ?_)
  intro t _ _
  exact dotProduct_self_star_nonneg (u t)

private lemma memℓp_iff_summable_dotProduct (w : ℕ → n → ℝ) :
    IsL2Signal w ↔ Summable (fun t : ℕ ↦ w t ⬝ᵥ w t) := by
  rw [isL2Signal_def, memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, EuclideanSpace.real_norm_sq_eq]
  have hterm : ∀ t : ℕ, ∑ i : n, (w t i) ^ 2 = w t ⬝ᵥ w t := by
    intro t
    simp [dotProduct, sq]
  simp only [hterm]

/-- The zero signal belongs to `IsL2Signal`. -/
theorem IsL2Signal.zero : IsL2Signal (0 : ℕ → n → ℝ) := by
  rw [memℓp_iff_summable_dotProduct]
  simp

/-- `IsL2Signal` is closed under addition. -/
theorem IsL2Signal.add {u v : ℕ → n → ℝ} (hu : IsL2Signal u) (hv : IsL2Signal v) :
    IsL2Signal (u + v) := by
  rw [isL2Signal_def]
  convert Memℓp.add hu hv using 1
  funext t
  rfl

/-- `IsL2Signal` is closed under subtraction. -/
theorem IsL2Signal.sub {u v : ℕ → n → ℝ} (hu : IsL2Signal u) (hv : IsL2Signal v) :
    IsL2Signal (u - v) := by
  rw [isL2Signal_def]
  convert Memℓp.sub hu hv using 1
  funext t
  rfl

/-- `IsL2Signal` is closed under negation. -/
theorem IsL2Signal.neg {u : ℕ → n → ℝ} (hu : IsL2Signal u) : IsL2Signal (-u) := by
  rw [isL2Signal_def]
  convert Memℓp.neg hu using 1
  funext t
  rfl

/-- `IsL2Signal` is closed under scalar multiplication. -/
theorem IsL2Signal.smul (c : ℝ) {u : ℕ → n → ℝ} (hu : IsL2Signal u) : IsL2Signal (c • u) := by
  rw [memℓp_iff_summable_dotProduct] at hu ⊢
  have hterm : ∀ t : ℕ, (c • u) t ⬝ᵥ (c • u) t = c ^ 2 * (u t ⬝ᵥ u t) := by
    intro t
    simp only [Pi.smul_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  simp only [hterm]
  exact hu.mul_left (c ^ 2)

/-- `IsL2Signal` is closed under forward time shifts `t ↦ u (t + k)`. -/
theorem IsL2Signal.shift {u : ℕ → n → ℝ} (hu : IsL2Signal u) (k : ℕ) :
    IsL2Signal (fun t ↦ u (t + k)) := by
  rw [memℓp_iff_summable_dotProduct] at hu ⊢
  exact (summable_nat_add_iff k).mpr hu

/-- For every `IsL2Signal w` and horizon `T`, `finL2Norm T w ≤ infL2Norm w`. -/
theorem finL2Norm_le_infL2Norm_of_isL2Signal {w : ℕ → n → ℝ} (hw : IsL2Signal w) (T : ℕ) :
    finL2Norm T w ≤ infL2Norm w := by
  have hsum : Summable (fun t : ℕ ↦ w t ⬝ᵥ w t) := (memℓp_iff_summable_dotProduct w).mp hw
  rw [finL2Norm_def, infL2Norm_def]
  exact Real.sqrt_le_sqrt
    (hsum.sum_le_tsum (Finset.range T) fun t _ ↦ dotProduct_self_star_nonneg (w t))

/-- Convergence of finite-horizon $\ell_2$ norms `finL2Norm T w` to `infL2Norm w` as `T → ∞`. -/
theorem tendsto_finL2Norm_infL2Norm {w : ℕ → n → ℝ} (hw : IsL2Signal w) :
    Tendsto (fun T ↦ finL2Norm T w) atTop (𝓝 (infL2Norm w)) := by
  have hsum : Summable (fun t : ℕ ↦ w t ⬝ᵥ w t) := (memℓp_iff_summable_dotProduct w).mp hw
  exact Continuous.tendsto Real.continuous_sqrt _ |>.comp hsum.hasSum.tendsto_sum_nat

/-- Bilinear upper-triangular block-Toeplitz $\ell_2$ bound (`main.tex:388-396`):
`|∑ i ∈ Finset.range T, u i ⬝ᵥ (∑ j ∈ Finset.Ico i T, M (j - i) *ᵥ v j)| ≤
 (∑ k ∈ Finset.range T, ‖M k‖) * finL2Norm T u * finL2Norm T v`. -/
theorem abs_sum_upperBlockToeplitz_le [DecidableEq n] (T : ℕ) (M : ℕ → Matrix n n ℝ)
    (u v : ℕ → n → ℝ) :
    |∑ i ∈ Finset.range T, u i ⬝ᵥ (∑ j ∈ Finset.Ico i T, M (j - i) *ᵥ v j)| ≤
      (∑ k ∈ Finset.range T, ‖M k‖) * finL2Norm T u * finL2Norm T v := by
  have hrearrange :
      ∑ i ∈ Finset.range T, u i ⬝ᵥ (∑ j ∈ Finset.Ico i T, M (j - i) *ᵥ v j) =
        ∑ k ∈ Finset.range T, ∑ i ∈ Finset.range (T - k), u i ⬝ᵥ (M k *ᵥ v (i + k)) := by
    simp_rw [dotProduct_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_nbij'
      (fun p : Σ _ : ℕ, ℕ ↦ ⟨p.2 - p.1, p.1⟩)
      (fun q : Σ _ : ℕ, ℕ ↦ ⟨q.2, q.2 + q.1⟩)
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp ⊢
      rcases hp with ⟨_, hij, hjT⟩
      omega
    · rintro ⟨k, i⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hq ⊢
      rcases hq with ⟨hkT, hiTk⟩
      omega
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp
      rcases hp with ⟨_, hij, _⟩
      refine Sigma.ext rfl (heq_of_eq ?_)
      dsimp
      omega
    · rintro ⟨k, i⟩ _
      refine Sigma.ext ?_ (heq_of_eq rfl)
      dsimp
      omega
    · rintro ⟨i, j⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Ico] at hp
      rcases hp with ⟨_, hij, _⟩
      have hidx : i + (j - i) = j := Nat.add_sub_of_le hij
      simp only [hidx]
  rw [hrearrange, Finset.sum_mul, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have hdiag : |∑ i ∈ Finset.range (T - k), u i ⬝ᵥ (M k *ᵥ v (i + k))| ≤
      ‖M k‖ * finL2Norm (T - k) u * finL2Norm (T - k) (fun i ↦ v (i + k)) := by
    calc |∑ i ∈ Finset.range (T - k), u i ⬝ᵥ (M k *ᵥ v (i + k))|
        ≤ ∑ i ∈ Finset.range (T - k), |u i ⬝ᵥ (M k *ᵥ v (i + k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (T - k), ‖M k‖ * (√(u i ⬝ᵥ u i) * √(v (i + k) ⬝ᵥ v (i + k))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simpa only [mul_assoc] using abs_dotProduct_mulVec_le (M k) (u i) (v (i + k))
      _ = ‖M k‖ * ∑ i ∈ Finset.range (T - k), √(u i ⬝ᵥ u i) * √(v (i + k) ⬝ᵥ v (i + k)) := by
          rw [Finset.mul_sum]
      _ ≤ ‖M k‖ * (finL2Norm (T - k) u * finL2Norm (T - k) (fun i ↦ v (i + k))) := by
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (T - k))
            (fun i ↦ √(u i ⬝ᵥ u i)) (fun i ↦ √(v (i + k) ⬝ᵥ v (i + k)))
          have hsu : ∑ i ∈ Finset.range (T - k), √(u i ⬝ᵥ u i) ^ 2 =
              ∑ i ∈ Finset.range (T - k), u i ⬝ᵥ u i :=
            Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (dotProduct_self_star_nonneg (u i))
          have hsv : ∑ i ∈ Finset.range (T - k), √(v (i + k) ⬝ᵥ v (i + k)) ^ 2 =
              ∑ i ∈ Finset.range (T - k), v (i + k) ⬝ᵥ v (i + k) :=
            Finset.sum_congr rfl fun i _ ↦ Real.sq_sqrt (dotProduct_self_star_nonneg (v (i + k)))
          rw [hsu, hsv] at hcs
          have hnonneg_u : 0 ≤ ∑ i ∈ Finset.range (T - k), u i ⬝ᵥ u i :=
            Finset.sum_nonneg fun i _ ↦ by simpa using dotProduct_self_star_nonneg (u i)
          rw [finL2Norm_def, finL2Norm_def, ← Real.sqrt_mul hnonneg_u]
          exact Real.le_sqrt_of_sq_le hcs
      _ = ‖M k‖ * finL2Norm (T - k) u * finL2Norm (T - k) (fun i ↦ v (i + k)) := by ring
  have hshift_norm : finL2Norm (T - k) (fun i ↦ v (i + k)) ≤ finL2Norm T v := by
    rw [finL2Norm_def, finL2Norm_def]
    refine Real.sqrt_le_sqrt ?_
    have hsub : Finset.image (fun i ↦ i + k) (Finset.range (T - k)) ⊆ Finset.range T := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi ⊢
      omega
    calc ∑ i ∈ Finset.range (T - k), v (i + k) ⬝ᵥ v (i + k)
        = ∑ x ∈ Finset.image (fun i ↦ i + k) (Finset.range (T - k)), v x ⬝ᵥ v x := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          dsimp only at hab
          omega
      _ ≤ ∑ x ∈ Finset.range T, v x ⬝ᵥ v x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ dotProduct_self_star_nonneg (v x)
  calc |∑ i ∈ Finset.range (T - k), u i ⬝ᵥ (M k *ᵥ v (i + k))|
      ≤ ‖M k‖ * finL2Norm (T - k) u * finL2Norm (T - k) (fun i ↦ v (i + k)) := hdiag
    _ ≤ ‖M k‖ * finL2Norm T u * finL2Norm T v := by
        refine mul_le_mul ?_ hshift_norm (finL2Norm_nonneg _ _)
          (mul_nonneg (norm_nonneg _) (finL2Norm_nonneg _ _))
        exact mul_le_mul_of_nonneg_left
          (finL2Norm_mono (Nat.sub_le T k) u) (norm_nonneg _)

/-- Operator $\ell_2$ norm bound for an upper-triangular block-Toeplitz operator
(`main.tex:402-405`): `finL2Norm T (fun i ↦ ∑ j ∈ Finset.Ico i T, M (j - i) *ᵥ v j) ≤
 (∑ k ∈ Finset.range T, ‖M k‖) * finL2Norm T v`. -/
theorem finL2Norm_upperBlockToeplitz_le [DecidableEq n] (T : ℕ) (M : ℕ → Matrix n n ℝ)
    (v : ℕ → n → ℝ) :
    finL2Norm T (fun i ↦ ∑ j ∈ Finset.Ico i T, M (j - i) *ᵥ v j) ≤
      (∑ k ∈ Finset.range T, ‖M k‖) * finL2Norm T v := by
  set z : ℕ → n → ℝ := fun i ↦ ∑ j ∈ Finset.Ico i T, M (j - i) *ᵥ v j
  rcases eq_or_lt_of_le (finL2Norm_nonneg T z) with hz0 | hzpos
  · rw [← hz0]
    exact mul_nonneg (Finset.sum_nonneg fun k _ ↦ norm_nonneg _) (finL2Norm_nonneg T v)
  · have hsq : finL2Norm T z * finL2Norm T z ≤
        ((∑ k ∈ Finset.range T, ‖M k‖) * finL2Norm T v) * finL2Norm T z := by
      calc finL2Norm T z * finL2Norm T z = finL2Norm T z ^ 2 := (sq _).symm
        _ = ∑ i ∈ Finset.range T, z i ⬝ᵥ z i := finL2Norm_sq T z
        _ ≤ |∑ i ∈ Finset.range T, z i ⬝ᵥ (∑ j ∈ Finset.Ico i T, M (j - i) *ᵥ v j)| :=
            le_abs_self _
        _ ≤ (∑ k ∈ Finset.range T, ‖M k‖) * finL2Norm T z * finL2Norm T v :=
            abs_sum_upperBlockToeplitz_le T M z v
        _ = ((∑ k ∈ Finset.range T, ‖M k‖) * finL2Norm T v) * finL2Norm T z := by ring
    exact le_of_mul_le_mul_right hsq hzpos

end EigenvaluesAndL2

end Papers.arxiv_2203_16237

end
