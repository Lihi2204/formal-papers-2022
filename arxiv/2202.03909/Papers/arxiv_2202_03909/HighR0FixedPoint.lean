module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Gavish, Guy Katriel, "Optimal
   vaccination at high reproductive numbers: sharp transitions and counter-intuitive
   allocations", arXiv:2202.03909 (v1), https://arxiv.org/abs/2202.03909, DOI:
   https://doi.org/10.1098/rspb.2022.1525. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2202_03909.ModelAndFinalSize

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# High-$R_0$ Fixed-Point Existence, Uniqueness, and Two-Term Survivor Asymptotics

This module formalizes the multi-group spectral threshold $R_0$, fixed-point existence,
uniqueness, uniform Lipschitz continuity, optimal allocation existence, and uniform two-term
survivor asymptotics for the $n$-group leaky-vaccine SIR final size model from Sections 5.1--5.2
and Appendix A.2 of Nir Gavish and Guy Katriel, *"Optimal vaccination at high reproductive
numbers: sharp transitions and counter-intuitive allocations"* (`arXiv:2202.03909v1`), in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2202_03909.spectralRadiusReal`, `Papers.arxiv_2202_03909.nextGenerationMatrix`,
  `Papers.arxiv_2202_03909.nextGenerationR0`, and `Papers.arxiv_2202_03909.multiGroupR0`:
  real spectral radius of a matrix, the epidemiological next-generation basic reproduction number
  $R_0 = \rho((\beta / \gamma) \mathrm{diag}(N) D)$ arising from linearizing the SIR system
  at the disease-free equilibrium $S_j = N_j$, and Section 5.1's literal formula
  $\rho((\beta / \gamma) D)$ without $\mathrm{diag}(N)$.
* `Papers.arxiv_2202_03909.multiGroupFinalSizeVec` and
  `Papers.arxiv_2202_03909.multiGroupFinalSize`: unique strictly positive final size vector
  $z(\beta, \vec{v}) \in \prod_j (0, N_j]$ solving the multi-group final size equations and total
  attack rate $Z(\beta, \vec{v}) = \sum_j z_j(\beta, \vec{v})$, together with Lipschitz
  continuity in $\vec{v}$ and existence of optimal allocations for large $\beta$.
* `Papers.arxiv_2202_03909.twoTermSurvivor`, `Papers.arxiv_2202_03909.finalSize_rescaled_decay`,
  and `Papers.arxiv_2202_03909.twoTermSurvivor_ratio_bound`: uniform exponential decay
  $w_j(\beta) = \beta (N_j - z_j(\beta)) = O(e^{-c\beta})$ and the uniform two-term survivor
  asymptotic $1 - Z(\beta, \vec{v}) = (1 + O(e^{-c\beta})) \sum_j [(N_j - v_j)
  e^{-(\beta/\gamma)e_j} + v_j e^{-\varepsilon (\beta/\gamma)e_j}]$.

## Source correspondence

* Section 5.1: `spectralRadiusReal`, `nextGenerationMatrix`, `nextGenerationR0`,
  `nextGenerationR0_eq_mul_spectralRadiusReal`, `spectralRadiusReal_nextGenerationMatrix_pos`,
  `multiGroupR0`, `multiGroupR0_eq_mul_spectralRadiusReal`,
  `spectralRadiusReal_transmissionMatrix_pos`, `nextGenerationR0_eq_ratio_mul_multiGroupR0`.
* Section 5.2, Equation `\label{eq:FSE}` and Appendix A.2, Equations `\label{ff1}`--`\label{ff2}`:
  `strictlyPositive_satisfiesFinalSizeEq_unique`, `multiGroupFinalSizeVec`, `multiGroupFinalSize`,
  `exists_unique_finalSize_in_halfBox`, `exists_isMinOn_multiGroupFinalSize`.
* Appendix A.2, Equations `\label{ll}`, `\label{ff3}`, `\label{ff4}`:
  `finalSize_rescaled_decay`, `finalSize_rescaled_eq`, `twoTermSurvivor`,
  `twoTermSurvivor_le_one_sub_finalSize`, `one_sub_finalSize_le_twoTermSurvivor_mul`,
  `twoTermSurvivor_ratio_bound`.
-/

public section

open Filter Topology BigOperators Matrix
open scoped ENNReal NNReal

namespace Papers.arxiv_2202_03909

/-! ### Section 1: Multi-group basic reproduction number $R_0$ -/

/-- The real spectral radius $\rho(A) \in [0, \infty)$ of a real $n \times n$ matrix $A$, defined
as the real part of its complex spectral radius. -/
noncomputable def spectralRadiusReal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (spectralRadius ℂ (A.map (↑) : Matrix (Fin n) (Fin n) ℂ)).toReal

/-- Unfolding lemma for `spectralRadiusReal`. -/
theorem spectralRadiusReal_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    spectralRadiusReal A =
      (spectralRadius ℂ (A.map (↑) : Matrix (Fin n) (Fin n) ℂ)).toReal := by
  rfl

/-- The epidemiological next-generation matrix factor $\mathrm{diag}(N) D$ arising from
linearizing the infected-compartment ODEs (Eq. (9)) at the disease-free equilibrium $S_j = N_j$,
$V_j = 0$, $I_j = 0$. -/
noncomputable def nextGenerationMatrix {n : ℕ} (N : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal N * D

/-- Unfolding lemma for `nextGenerationMatrix`. -/
theorem nextGenerationMatrix_def {n : ℕ} (N : Fin n → ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    nextGenerationMatrix N D = Matrix.diagonal N * D := by
  rfl

/-- Entrywise evaluation lemma for `nextGenerationMatrix`. -/
@[simp]
theorem nextGenerationMatrix_apply {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (j k : Fin n) :
    nextGenerationMatrix N D j k = N j * D j k := by
  rw [nextGenerationMatrix, Matrix.mul_apply]
  simp [Matrix.diagonal_apply, ite_mul]

/-- Entrywise non-negativity of `nextGenerationMatrix N D`. -/
theorem nextGenerationMatrix_nonneg {n : ℕ} {N : Fin n → ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hN : ∀ j, 0 ≤ N j) (hD : ∀ j k, 0 ≤ D j k) (j k : Fin n) :
    0 ≤ nextGenerationMatrix N D j k := by
  rw [nextGenerationMatrix_apply]
  exact mul_nonneg (hN j) (hD j k)

/-- The epidemiological multi-group basic reproduction number
$R_0 = \rho((\beta / \gamma) \mathrm{diag}(N) D)$ defined as the spectral radius of the
linearized next-generation matrix at the disease-free equilibrium $S_j = N_j$. -/
noncomputable def nextGenerationR0 {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ : ℝ) : ℝ :=
  spectralRadiusReal ((β / γ) • (Matrix.diagonal N * D))

/-- Unfolding lemma for `nextGenerationR0`. -/
theorem nextGenerationR0_def {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ : ℝ) :
    nextGenerationR0 N D β γ = spectralRadiusReal ((β / γ) • (Matrix.diagonal N * D)) := by
  rfl

/-- The literal Section 5.1 expression $\rho((\beta / \gamma) D)$ (which omits the
$\mathrm{diag}(N)$ factor from the disease-free equilibrium linearization). Retained
alongside `nextGenerationR0` for source comparison. -/
noncomputable def multiGroupR0 {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (β γ : ℝ) : ℝ :=
  spectralRadiusReal ((β / γ) • D)

/-- Unfolding lemma for `multiGroupR0`. -/
theorem multiGroupR0_def {n : ℕ} (D : Matrix (Fin n) (Fin n) ℝ) (β γ : ℝ) :
    multiGroupR0 D β γ = spectralRadiusReal ((β / γ) • D) := by
  rfl

/-- The real spectral radius of any matrix is non-negative. -/
theorem spectralRadiusReal_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ spectralRadiusReal A :=
  ENNReal.toReal_nonneg

/-- The real spectral radius of the zero matrix is zero. -/
theorem spectralRadiusReal_zero {n : ℕ} :
    spectralRadiusReal (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
  rw [spectralRadiusReal_def]
  have hzero : ((0 : Matrix (Fin n) (Fin n) ℝ).map (↑) : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    ext i j; simp
  rw [hzero, spectrum.spectralRadius_zero, ENNReal.toReal_zero]

/-- Positive homogeneity of the real spectral radius for entrywise non-negative matrices: for
$c \ge 0$ and $A_{ij} \ge 0$, $\rho(c A) = c \rho(A)$. -/
theorem spectralRadiusReal_smul_of_nonneg {n : ℕ} [NeZero n] {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {c : ℝ} (hc : 0 ≤ c) :
    spectralRadiusReal (c • A) = c * spectralRadiusReal A := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [spectralRadiusReal_zero]
  · have hne : Nonempty (Fin n) := ⟨0⟩
    obtain ⟨r, hr, hρ, v, -, hv0, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
    have hsmul_eig : (c • A) *ᵥ v = (c * r) • v := by rw [smul_mulVec, hAv, smul_smul]
    have hspec : ∀ (μ : ℂ) (z : Fin n → ℂ),
        z ≠ 0 → (c • A).map (↑) *ᵥ z = μ • z → ‖μ‖ ≤ c * r := by
      intro μ z hz hcz
      have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      have hmap : ((c • A).map (↑) : Matrix (Fin n) (Fin n) ℂ) =
          (c : ℂ) • (A.map (↑) : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j; simp [Complex.ofReal_mul]
      have hAz : (A.map (↑) : Matrix (Fin n) (Fin n) ℂ) *ᵥ z = (μ / (c : ℂ)) • z := by
        rw [hmap, smul_mulVec] at hcz
        have hcz' := congrArg ((c : ℂ)⁻¹ • ·) hcz
        simp only [smul_smul, inv_mul_cancel₀ hc0, one_smul] at hcz'
        rw [hcz', div_eq_inv_mul]
      have hmem : μ / (c : ℂ) ∈ spectrum ℂ (A.map (↑) : Matrix (Fin n) (Fin n) ℂ) :=
        Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.2 ⟨z, hz, hAz⟩
      have hle_enn :
          (‖μ / (c : ℂ)‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ (A.map (↑) : Matrix (Fin n) (Fin n) ℂ) := by
        rw [spectralRadius_eq_of_unital]
        exact le_iSup₂_of_le (μ / (c : ℂ)) hmem le_rfl
      rw [hρ, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ENNReal.ofReal_le_ofReal_iff hr] at hle_enn
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc, div_le_iff₀ hc_pos] at hle_enn
      linarith
    have hρc := Matrix.spectralRadius_eq_of_mulVec_eq_smul_of_forall_norm_le hv0 hsmul_eig hspec
    rw [spectralRadiusReal_def, spectralRadiusReal_def, hρc, hρ,
      ENNReal.toReal_ofReal (mul_nonneg hc hr), ENNReal.toReal_ofReal hr]

/-- Scaling law for the multi-group basic reproduction number: for entrywise non-negative $D$,
$\beta \ge 0$, and $\gamma > 0$, $R_0 = (\beta / \gamma) \rho(D)$. -/
theorem multiGroupR0_eq_mul_spectralRadiusReal {n : ℕ} [NeZero n] {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : ∀ i j, 0 ≤ D i j) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    multiGroupR0 D β γ = (β / γ) * spectralRadiusReal D := by
  rw [multiGroupR0_def]
  exact spectralRadiusReal_smul_of_nonneg hD (div_nonneg hβ hγ.le)

/-- Collatz--Wielandt positivity criterion: if $D$ is entrywise non-negative, $N > 0$ componentwise,
and every row sum $(D N)_j = \sum_k D_{jk} N_k$ is strictly positive, then $\rho(D) > 0$. -/
theorem spectralRadiusReal_pos_of_rowSum_pos {n : ℕ} [NeZero n] {D : Matrix (Fin n) (Fin n) ℝ}
    {N : Fin n → ℝ} (hD : ∀ i j, 0 ≤ D i j) (hN : ∀ j, 0 < N j)
    (hrow : ∀ j, 0 < ∑ k, D j k * N k) :
    0 < spectralRadiusReal D := by
  have hne : Nonempty (Fin n) := ⟨0⟩
  let t₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ (∑ k, D j k * N k) / N j)
  have ht₀_pos : 0 < t₀ := (Finset.lt_inf'_iff _).2 fun j _ ↦ div_pos (hrow j) (hN j)
  have hle : t₀ • N ≤ D *ᵥ N := fun j ↦ by
    have hinf := Finset.inf'_le (fun i ↦ (∑ k, D i k * N k) / N i) (Finset.mem_univ j)
    simpa [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct] using (le_div_iff₀ (hN j)).1 hinf
  have hbound := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hD
    (fun j ↦ (hN j).le) (fun h ↦ (hN 0).ne' (congrFun h 0)) hle
  obtain ⟨r, hr, hρ, -, -, -, -⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hD
  rw [hρ, ENNReal.ofReal_le_ofReal_iff hr] at hbound
  rw [spectralRadiusReal_def, hρ, ENNReal.toReal_ofReal hr]
  exact lt_of_lt_of_le ht₀_pos hbound

/-- The real spectral radius of `transmissionMatrix N σ η C` is strictly positive whenever all
group fractions are positive, parameters are non-negative, and every exposure index is positive. -/
theorem spectralRadiusReal_transmissionMatrix_pos {n : ℕ} [NeZero n]
    {N σ η : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hN : ∀ j, 0 < N j) (hσ : ∀ j, 0 ≤ σ j) (hη : ∀ j, 0 ≤ η j) (hC : ∀ j k, 0 ≤ C j k)
    (he : ∀ j, 0 < exposureIndex C σ η j) :
    0 < spectralRadiusReal (transmissionMatrix N σ η C) := by
  refine spectralRadiusReal_pos_of_rowSum_pos
    (fun j k ↦ transmissionMatrix_nonneg (hN k).le (hσ j) (hη k) (hC j k)) hN ?_
  intro j; rw [sum_transmissionMatrix_mul C (fun k ↦ (hN k).ne') j]; exact he j

/-- Strict positivity of `multiGroupR0 D β γ` when $\beta > 0$, $\gamma > 0$, $D \ge 0$, and
$\rho(D) > 0$. -/
theorem multiGroupR0_pos {n : ℕ} [NeZero n] {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : ∀ i j, 0 ≤ D i j) (hρ : 0 < spectralRadiusReal D) {β γ : ℝ}
    (hβ : 0 < β) (hγ : 0 < γ) :
    0 < multiGroupR0 D β γ := by
  rw [multiGroupR0_eq_mul_spectralRadiusReal hD hβ.le hγ]
  exact mul_pos (div_pos hβ hγ) hρ

/-- Scaling law for the epidemiological next-generation basic reproduction number: for
non-negative $N$ and $D$, $\beta \ge 0$, and $\gamma > 0$,
$R_0 = (\beta / \gamma) \rho(\mathrm{diag}(N) D)$. -/
theorem nextGenerationR0_eq_mul_spectralRadiusReal {n : ℕ} [NeZero n] {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hN : ∀ j, 0 ≤ N j) (hD : ∀ i j, 0 ≤ D i j)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    nextGenerationR0 N D β γ = (β / γ) * spectralRadiusReal (Matrix.diagonal N * D) := by
  rw [nextGenerationR0_def]
  exact spectralRadiusReal_smul_of_nonneg (nextGenerationMatrix_nonneg hN hD)
    (div_nonneg hβ hγ.le)

/-- Strict positivity of $\rho(\mathrm{diag}(N) D)$ under positive group fractions and
positive weighted row sums $\sum_k D_{jk} N_k > 0$. -/
theorem spectralRadiusReal_nextGenerationMatrix_pos {n : ℕ} [NeZero n]
    {N : Fin n → ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hN : ∀ j, 0 < N j) (hD : ∀ i j, 0 ≤ D i j) (hrow : ∀ j, 0 < ∑ k, D j k * N k) :
    0 < spectralRadiusReal (Matrix.diagonal N * D) := by
  refine spectralRadiusReal_pos_of_rowSum_pos
    (nextGenerationMatrix_nonneg (fun j ↦ (hN j).le) hD) hN fun j ↦ ?_
  have hsum : ∑ k, (Matrix.diagonal N * D) j k * N k = N j * ∑ k, D j k * N k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change nextGenerationMatrix N D j k * N k = N j * (D j k * N k)
    rw [nextGenerationMatrix_apply, mul_assoc]
  rw [hsum]
  exact mul_pos (hN j) (hrow j)

/-- Strict positivity of $\rho(\mathrm{diag}(N) D)$ for `transmissionMatrix N σ η C`. -/
theorem spectralRadiusReal_nextGenerationMatrix_transmissionMatrix_pos {n : ℕ} [NeZero n]
    {N σ η : Fin n → ℝ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hN : ∀ j, 0 < N j) (hσ : ∀ j, 0 ≤ σ j) (hη : ∀ j, 0 ≤ η j) (hC : ∀ j k, 0 ≤ C j k)
    (he : ∀ j, 0 < exposureIndex C σ η j) :
    0 < spectralRadiusReal (Matrix.diagonal N * transmissionMatrix N σ η C) := by
  refine spectralRadiusReal_nextGenerationMatrix_pos hN
    (fun j k ↦ transmissionMatrix_nonneg (hN k).le (hσ j) (hη k) (hC j k)) ?_
  intro j; rw [sum_transmissionMatrix_mul C (fun k ↦ (hN k).ne') j]; exact he j

/-- Strict positivity of `nextGenerationR0 N D β γ` when $\beta, \gamma > 0$, $N > 0$, $D \ge 0$,
and all weighted row sums are positive. -/
theorem nextGenerationR0_pos {n : ℕ} [NeZero n] {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hN : ∀ j, 0 < N j) (hD : ∀ i j, 0 ≤ D i j)
    (hrow : ∀ j, 0 < ∑ k, D j k * N k) {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    0 < nextGenerationR0 N D β γ := by
  rw [nextGenerationR0_eq_mul_spectralRadiusReal (fun j ↦ (hN j).le) hD hβ.le hγ]
  exact mul_pos (div_pos hβ hγ) (spectralRadiusReal_nextGenerationMatrix_pos hN hD hrow)

/-- Proportionality relating `nextGenerationR0` and Section 5.1's `multiGroupR0`: both are
constant multiples of $\beta / \gamma$, differing by the ratio
$\rho(\mathrm{diag}(N) D) / \rho(D)$. -/
theorem nextGenerationR0_eq_ratio_mul_multiGroupR0 {n : ℕ} [NeZero n] {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hN : ∀ j, 0 ≤ N j) (hD : ∀ i j, 0 ≤ D i j)
    (hρ : 0 < spectralRadiusReal D) {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) :
    nextGenerationR0 N D β γ =
      (spectralRadiusReal (Matrix.diagonal N * D) / spectralRadiusReal D) *
        multiGroupR0 D β γ := by
  rw [nextGenerationR0_eq_mul_spectralRadiusReal hN hD hβ hγ,
    multiGroupR0_eq_mul_spectralRadiusReal hD hβ hγ,
    mul_left_comm (spectralRadiusReal (Matrix.diagonal N * D) / spectralRadiusReal D),
    div_mul_cancel₀ _ hρ.ne']

/-! ### Section 2: Uniqueness, contraction, and Lipschitz continuity of $z(\beta, \vec{v})$ -/

/-- Mean-value Lipschitz estimate for $s \mapsto \exp(-a s)$ on $[s_0, \infty)$ when $a \ge 0$. -/
private theorem abs_exp_neg_mul_sub_le {a s₀ s₁ s₂ : ℝ} (ha : 0 ≤ a) (hs₁ : s₀ ≤ s₁)
    (hs₂ : s₀ ≤ s₂) :
    |Real.exp (-a * s₁) - Real.exp (-a * s₂)| ≤ a * Real.exp (-a * s₀) * |s₁ - s₂| := by
  have hdiff : ∀ x ∈ Set.Ici s₀, DifferentiableAt ℝ (fun t ↦ Real.exp (-a * t)) x := fun _ _ ↦
    (differentiableAt_id.const_mul (-a)).exp
  have hbound : ∀ x ∈ Set.Ici s₀, ‖deriv (fun t ↦ Real.exp (-a * t)) x‖ ≤ a * Real.exp (-a * s₀) :=
    fun x hx ↦ by
      have hderiv : HasDerivAt (fun t ↦ Real.exp (-a * t)) (-a * Real.exp (-a * x)) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul (-a)).exp
      rw [hderiv.deriv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg ha,
        abs_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hx (neg_nonpos.2 ha))) ha
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbound (convex_Ici s₀) hs₂ hs₁

/-- Elementary exponential upper bound $\exp(x) - 1 \le e \cdot x$ for $0 \le x \le 1$. -/
private theorem exp_sub_one_le_exp_one_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x - 1 ≤ Real.exp 1 * x := by
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Real.exp)
    (s := Set.Icc (0 : ℝ) 1) (fun _ _ ↦ Real.differentiableAt_exp)
    (fun y hy ↦ by
      rw [Real.deriv_exp, Real.norm_of_nonneg (Real.exp_pos y).le, Real.exp_le_exp]; exact hy.2)
    (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩
  rwa [Real.exp_zero, Real.norm_of_nonneg (sub_nonneg.2 (Real.one_le_exp hx0)),
    sub_zero, Real.norm_of_nonneg hx0] at hmvt

/-- Strict concavity of $t \mapsto 1 - \exp(-t c)$ on $(0, 1)$ for $c > 0$. -/
theorem one_sub_exp_strictConcave_mul {t c : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hc : 0 < c) :
    t * (1 - Real.exp (-c)) < 1 - Real.exp (-t * c) := by
  have hconv := strictConvexOn_exp.2 (x := (0 : ℝ)) (Set.mem_univ 0) (y := -c) (Set.mem_univ (-c))
    (by linarith) (by linarith : 0 < 1 - t) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one, mul_neg] at hconv
  rw [← neg_mul] at hconv
  linarith

/-- Elementary decay bound $u e^{-u} \le 2 / u$ for $u > 0$. -/
private theorem mul_exp_neg_le_two_div {u : ℝ} (hu : 0 < u) :
    u * Real.exp (-u) ≤ 2 / u := by
  have hquad : u ^ 2 / 2 ≤ Real.exp u := by linarith [Real.quadratic_le_exp_of_nonneg hu.le]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos u) hu]
  nlinarith

/-- Elementary decay bound $\beta e^{-c \beta} \le 1 / c$ for $c > 0$ and $\beta \in \mathbb{R}$. -/
private theorem mul_exp_neg_le_one_div {c β : ℝ} (hc : 0 < c) :
    β * Real.exp (-c * β) ≤ 1 / c := by
  have h1 : c * β ≤ Real.exp (c * β) := by linarith [Real.add_one_le_exp (c * β)]
  rw [show -c * β = -(c * β) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) hc]
  linarith

/-- Uniqueness of strictly positive solutions $z \in \prod_j (0, N_j]$ to the multi-group final
size equation system `SatisfiesFinalSizeEq`, without assuming irreducibility of $D$. -/
theorem strictlyPositive_satisfiesFinalSizeEq_unique {n : ℕ} [NeZero n] {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ} {alloc y z : Fin n → ℝ}
    (hN : ∀ j, 0 < N j) (hD : ∀ j k, 0 ≤ D j k) (hrow : ∀ j, 0 < ∑ k, D j k * N k)
    (hε : 0 < ε) (hβ : 0 < β) (hγ : 0 < γ)
    (halloc : ∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j)
    (hy_pos : ∀ j, 0 < y j) (hy_eq : SatisfiesFinalSizeEq N D β γ ε alloc y)
    (hz_pos : ∀ j, 0 < z j) (hz_eq : SatisfiesFinalSizeEq N D β γ ε alloc z) :
    y = z := by
  have hstrict_lt : ∀ y z : Fin n → ℝ,
      (∀ j, 0 < y j) → SatisfiesFinalSizeEq N D β γ ε alloc y →
      (∀ j, 0 < z j) → SatisfiesFinalSizeEq N D β γ ε alloc z →
      (∃ j, y j < z j) → False := by
    intro y z hy_p hy_e hz_p hz_e ⟨j₁, hj₁⟩
    let t : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ y j / z j)
    obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun j ↦ y j / z j)
    have ht_eq : t = y j₀ / z j₀ := hj₀
    have ht_pos : 0 < t := ht_eq ▸ div_pos (hy_p j₀) (hz_p j₀)
    have ht_lt : t < 1 :=
      lt_of_le_of_lt (Finset.inf'_le (fun j ↦ y j / z j) (Finset.mem_univ j₁))
        ((div_lt_one (hz_p j₁)).2 hj₁)
    have hy₀ : y j₀ = t * z j₀ := by rw [ht_eq, div_mul_cancel₀ _ (hz_p j₀).ne']
    have htz_le : ∀ k, t * z k ≤ y k := fun k ↦
      (le_div_iff₀ (hz_p k)).1 (Finset.inf'_le (fun j ↦ y j / z j) (Finset.mem_univ k))
    have hk_pos : ∃ k, 0 < D j₀ k := by
      by_contra hnone; push Not at hnone
      exact (hrow j₀).ne' <| Finset.sum_eq_zero fun k _ ↦ by
        rw [le_antisymm (hnone k) (hD j₀ k), zero_mul]
    obtain ⟨k₀, hk₀⟩ := hk_pos
    have hDz_pos : 0 < ∑ k, D j₀ k * z k := Finset.sum_pos'
      (fun k _ ↦ mul_nonneg (hD j₀ k) (hz_p k).le) ⟨k₀, Finset.mem_univ k₀, mul_pos hk₀ (hz_p k₀)⟩
    have hD_mono : t * ∑ k, D j₀ k * z k ≤ ∑ k, D j₀ k * y k := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      have := mul_le_mul_of_nonneg_left (htz_le k) (hD j₀ k); linarith
    have hconc : ∀ r > 0,
        t * (1 - Real.exp (-r * ∑ k, D j₀ k * z k)) <
          1 - Real.exp (-r * ∑ k, D j₀ k * y k) := fun r hr ↦ by
      have h1 := one_sub_exp_strictConcave_mul ht_pos ht_lt (mul_pos hr hDz_pos)
      have h2 : 1 - Real.exp (-t * (r * ∑ k, D j₀ k * z k)) ≤
          1 - Real.exp (-r * ∑ k, D j₀ k * y k) :=
        sub_le_sub_left (Real.exp_le_exp.2 (by
          have := mul_le_mul_of_nonneg_left hD_mono hr.le; linarith)) 1
      have h1' : t * (1 - Real.exp (-r * ∑ k, D j₀ k * z k)) <
          1 - Real.exp (-t * (r * ∑ k, D j₀ k * z k)) := by
        simpa [neg_mul] using h1
      exact lt_of_lt_of_le h1' h2
    have h1 := hconc (β / γ) (div_pos hβ hγ)
    have h2 : t * (1 - Real.exp (-ε * (β / γ) * ∑ k, D j₀ k * z k)) <
        1 - Real.exp (-ε * (β / γ) * ∑ k, D j₀ k * y k) := by
      simpa [mul_assoc, neg_mul] using hconc (ε * (β / γ)) (mul_pos hε (div_pos hβ hγ))
    rw [satisfiesFinalSizeEq_def] at hz_e hy_e
    have hT_z : z j₀ = (N j₀ - alloc j₀) * (1 - Real.exp (-(β / γ) * ∑ k, D j₀ k * z k)) +
        alloc j₀ * (1 - Real.exp (-ε * (β / γ) * ∑ k, D j₀ k * z k)) := by
      have h := hz_e j₀; rw [finalSizeRHS_apply] at h; linarith
    have hT_y : y j₀ = (N j₀ - alloc j₀) * (1 - Real.exp (-(β / γ) * ∑ k, D j₀ k * y k)) +
        alloc j₀ * (1 - Real.exp (-ε * (β / γ) * ∑ k, D j₀ k * y k)) := by
      have h := hy_e j₀; rw [finalSizeRHS_apply] at h; linarith
    have hstrict_comb : t * z j₀ < y j₀ := by
      rw [hT_z, hT_y]
      rcases eq_or_lt_of_le (sub_nonneg.2 (halloc j₀).2) with ha0 | ha_pos
      · have hlt2 := mul_lt_mul_of_pos_left h2 (by linarith [hN j₀] : 0 < alloc j₀)
        rw [← ha0]; simp only [zero_mul, zero_add]; linarith
      · have hlt1 := mul_lt_mul_of_pos_left h1 ha_pos
        have hle2 := mul_le_mul_of_nonneg_left h2.le (halloc j₀).1
        linarith
    linarith
  by_contra hne
  rcases Function.ne_iff.1 hne with ⟨j, hj⟩
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · exact hstrict_lt y z hy_pos hy_eq hz_pos hz_eq ⟨j, hlt⟩
  · exact hstrict_lt z y hz_pos hz_eq hy_pos hy_eq ⟨j, hgt⟩

/-- Any non-negative solution $y \in \prod_j [0, N_j]$ of `SatisfiesFinalSizeEq` is bounded
componentwise above by any strictly positive solution $z$. -/
theorem nonneg_satisfiesFinalSizeEq_le_of_pos {n : ℕ} [NeZero n] {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ} {alloc y z : Fin n → ℝ}
    (hN : ∀ j, 0 < N j) (hD : ∀ j k, 0 ≤ D j k)
    (hε : 0 < ε) (hβ : 0 < β) (hγ : 0 < γ)
    (halloc : ∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j)
    (hy_box : ∀ j, 0 ≤ y j ∧ y j ≤ N j) (hy_eq : SatisfiesFinalSizeEq N D β γ ε alloc y)
    (hz_pos : ∀ j, 0 < z j) (hz_eq : SatisfiesFinalSizeEq N D β γ ε alloc z) :
    ∀ j, y j ≤ z j := by
  by_contra hnot
  push Not at hnot
  obtain ⟨j₁, hj₁⟩ := hnot
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ y j / z j)
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ y j / z j)
  have hM_eq : M = y j₀ / z j₀ := hj₀
  have hM_gt : 1 < M :=
    lt_of_lt_of_le ((one_lt_div (hz_pos j₁)).2 hj₁)
      (Finset.le_sup' (fun j ↦ y j / z j) (Finset.mem_univ j₁))
  have hM_pos : 0 < M := lt_trans zero_lt_one hM_gt
  have hy₀_gt : z j₀ < y j₀ := (one_lt_div (hz_pos j₀)).1 (hM_eq ▸ hM_gt)
  have hy₀_pos : 0 < y j₀ := lt_trans (hz_pos j₀) hy₀_gt
  let t : ℝ := M⁻¹
  have ht_pos : 0 < t := inv_pos.2 hM_pos
  have ht_lt : t < 1 := inv_lt_one_of_one_lt₀ hM_gt
  have hz₀ : z j₀ = t * y j₀ := by
    dsimp only [t]
    rw [hM_eq, inv_div, div_mul_cancel₀ _ hy₀_pos.ne']
  have hty_le : ∀ k, t * y k ≤ z k := fun k ↦ by
    have hk : y k ≤ M * z k :=
      (div_le_iff₀ (hz_pos k)).1 (Finset.le_sup' (fun j ↦ y j / z j) (Finset.mem_univ k))
    have hmul := mul_le_mul_of_nonneg_left hk ht_pos.le
    dsimp only [t] at hmul ⊢
    rwa [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul] at hmul
  have hSy_nn : 0 ≤ ∑ k, D j₀ k * y k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hD j₀ k) (hy_box k).1
  have hSy_pos : 0 < ∑ k, D j₀ k * y k := by
    refine lt_of_le_of_ne hSy_nn (fun hzero ↦ ?_)
    have hyj₀ := (satisfiesFinalSizeEq_def N D β γ ε alloc y).1 hy_eq j₀
    rw [finalSizeRHS_apply, ← hzero] at hyj₀
    simp only [mul_zero, Real.exp_zero, mul_one, sub_add_cancel] at hyj₀
    linarith
  have hD_mono : t * ∑ k, D j₀ k * y k ≤ ∑ k, D j₀ k * z k := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have := mul_le_mul_of_nonneg_left (hty_le k) (hD j₀ k)
    linarith
  have hconc : ∀ r > 0,
      t * (1 - Real.exp (-r * ∑ k, D j₀ k * y k)) <
        1 - Real.exp (-r * ∑ k, D j₀ k * z k) := fun r hr ↦ by
    have h1 := one_sub_exp_strictConcave_mul ht_pos ht_lt (mul_pos hr hSy_pos)
    have h2 : 1 - Real.exp (-t * (r * ∑ k, D j₀ k * y k)) ≤
        1 - Real.exp (-r * ∑ k, D j₀ k * z k) :=
      sub_le_sub_left (Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_left hD_mono hr.le; linarith)) 1
    have h1' : t * (1 - Real.exp (-r * ∑ k, D j₀ k * y k)) <
        1 - Real.exp (-t * (r * ∑ k, D j₀ k * y k)) := by
      simpa [neg_mul] using h1
    exact lt_of_lt_of_le h1' h2
  have h1 := hconc (β / γ) (div_pos hβ hγ)
  have h2 : t * (1 - Real.exp (-ε * (β / γ) * ∑ k, D j₀ k * y k)) <
      1 - Real.exp (-ε * (β / γ) * ∑ k, D j₀ k * z k) := by
    simpa [mul_assoc, neg_mul] using hconc (ε * (β / γ)) (mul_pos hε (div_pos hβ hγ))
  rw [satisfiesFinalSizeEq_def] at hy_eq hz_eq
  have hT_y : y j₀ = (N j₀ - alloc j₀) * (1 - Real.exp (-(β / γ) * ∑ k, D j₀ k * y k)) +
      alloc j₀ * (1 - Real.exp (-ε * (β / γ) * ∑ k, D j₀ k * y k)) := by
    have h := hy_eq j₀; rw [finalSizeRHS_apply] at h; linarith
  have hT_z : z j₀ = (N j₀ - alloc j₀) * (1 - Real.exp (-(β / γ) * ∑ k, D j₀ k * z k)) +
      alloc j₀ * (1 - Real.exp (-ε * (β / γ) * ∑ k, D j₀ k * z k)) := by
    have h := hz_eq j₀; rw [finalSizeRHS_apply] at h; linarith
  have hstrict_comb : t * y j₀ < z j₀ := by
    rw [hT_y, hT_z, mul_add, ← mul_assoc, ← mul_assoc, mul_comm t (N j₀ - alloc j₀),
      mul_comm t (alloc j₀), mul_assoc, mul_assoc]
    rcases eq_or_lt_of_le (sub_nonneg.2 (halloc j₀).2) with ha0 | ha_pos
    · have hlt2 := mul_lt_mul_of_pos_left h2 (by linarith [hN j₀] : 0 < alloc j₀)
      rw [← ha0]; simp only [zero_mul, zero_add]; exact hlt2
    · have hlt1 := mul_lt_mul_of_pos_left h1 ha_pos
      have hle2 := mul_le_mul_of_nonneg_left h2.le (halloc j₀).1
      linarith
  linarith

/-- Canonical componentwise maximal solution $z(\beta, \vec{v}) \in \prod_j [0, N_j]$ of the
multi-group final size equation system, defined componentwise as the supremum over all solutions
in the box $\prod_j [0, N_j]$. -/
noncomputable def multiGroupFinalSizeVec {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε : ℝ) (alloc : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ sSup { r : ℝ | ∃ z : Fin n → ℝ, (∀ k, 0 ≤ z k ∧ z k ≤ N k) ∧
    SatisfiesFinalSizeEq N D β γ ε alloc z ∧ z j = r }

/-- Unfolding lemma for `multiGroupFinalSizeVec`. -/
theorem multiGroupFinalSizeVec_def {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε : ℝ) (alloc : Fin n → ℝ) :
    multiGroupFinalSizeVec N D β γ ε alloc =
      fun j ↦ sSup { r : ℝ | ∃ z : Fin n → ℝ, (∀ k, 0 ≤ z k ∧ z k ≤ N k) ∧
        SatisfiesFinalSizeEq N D β γ ε alloc z ∧ z j = r } := by
  rfl

/-- Componentwise unfolding lemma for `multiGroupFinalSizeVec`. -/
theorem multiGroupFinalSizeVec_apply {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε : ℝ) (alloc : Fin n → ℝ) (j : Fin n) :
    multiGroupFinalSizeVec N D β γ ε alloc j =
      sSup { r : ℝ | ∃ z : Fin n → ℝ, (∀ k, 0 ≤ z k ∧ z k ≤ N k) ∧
        SatisfiesFinalSizeEq N D β γ ε alloc z ∧ z j = r } := by
  rfl

/-- Total multi-group final epidemic size $Z(\beta, \vec{v}) = \sum_j z_j(\beta, \vec{v})$. -/
noncomputable def multiGroupFinalSize {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε : ℝ) (alloc : Fin n → ℝ) : ℝ :=
  ∑ j, multiGroupFinalSizeVec N D β γ ε alloc j

/-- Unfolding lemma for `multiGroupFinalSize`. -/
theorem multiGroupFinalSize_def {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε : ℝ) (alloc : Fin n → ℝ) :
    multiGroupFinalSize N D β γ ε alloc = ∑ j, multiGroupFinalSizeVec N D β γ ε alloc j := by
  rfl

/-- Monotonicity of `finalSizeFixedPointMap` on non-negative vectors $\{z \mid \forall j,\, 0 \le
z_j\}$ under non-negative parameters $D \ge 0$, $\beta \ge 0$, $\gamma > 0$, $\varepsilon \ge 0$,
and $0 \le \vec{v} \le N$. -/
theorem finalSizeFixedPointMap_mono {n : ℕ} {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ} {alloc : Fin n → ℝ}
    (hD : ∀ j k, 0 ≤ D j k) (hβ : 0 ≤ β) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (halloc : ∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j) :
    MonotoneOn (finalSizeFixedPointMap N D β γ ε alloc) { z : Fin n → ℝ | ∀ j, 0 ≤ z j } := by
  intro z₁ _ z₂ _ hle j
  rw [finalSizeFixedPointMap_apply, finalSizeFixedPointMap_apply,
    finalSizeRHS_apply, finalSizeRHS_apply]
  have hsum : ∑ k, D j k * z₁ k ≤ ∑ k, D j k * z₂ k :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hle k) (hD j k)
  have hr : 0 ≤ β / γ := div_nonneg hβ hγ.le
  have hexp1 : Real.exp (-(β / γ) * ∑ k, D j k * z₂ k) ≤
      Real.exp (-(β / γ) * ∑ k, D j k * z₁ k) := by
    rw [Real.exp_le_exp]
    nlinarith
  have hexp2 : Real.exp (-ε * (β / γ) * ∑ k, D j k * z₂ k) ≤
      Real.exp (-ε * (β / γ) * ∑ k, D j k * z₁ k) := by
    rw [Real.exp_le_exp]
    have hεr : 0 ≤ ε * (β / γ) := mul_nonneg hε hr
    nlinarith
  have hrhs : (N j - alloc j) * Real.exp (-(β / γ) * ∑ k, D j k * z₂ k) +
      alloc j * Real.exp (-ε * (β / γ) * ∑ k, D j k * z₂ k) ≤
      (N j - alloc j) * Real.exp (-(β / γ) * ∑ k, D j k * z₁ k) +
      alloc j * Real.exp (-ε * (β / γ) * ∑ k, D j k * z₁ k) :=
    add_le_add (mul_le_mul_of_nonneg_left hexp1 (sub_nonneg.2 (halloc j).2))
      (mul_le_mul_of_nonneg_left hexp2 (halloc j).1)
  linarith

/-- Box invariance of `finalSizeFixedPointMap` on non-negative vectors $\{z \mid \forall j,\,
0 \le z_j\}$. -/
private theorem finalSizeFixedPointMap_mapsTo_box {n : ℕ} {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ} {alloc : Fin n → ℝ}
    (hD : ∀ j k, 0 ≤ D j k) (hβ : 0 ≤ β) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (halloc : ∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j)
    {z : Fin n → ℝ} (hz : ∀ j, 0 ≤ z j) (j : Fin n) :
    0 ≤ finalSizeFixedPointMap N D β γ ε alloc z j ∧
      finalSizeFixedPointMap N D β γ ε alloc z j ≤ N j := by
  rw [finalSizeFixedPointMap_apply, finalSizeRHS_apply]
  have hsum : 0 ≤ ∑ k, D j k * z k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hD j k) (hz k)
  have hr : 0 ≤ β / γ := div_nonneg hβ hγ.le
  have hexp1_nn : 0 ≤ Real.exp (-(β / γ) * ∑ k, D j k * z k) := (Real.exp_pos _).le
  have hexp2_nn : 0 ≤ Real.exp (-ε * (β / γ) * ∑ k, D j k * z k) := (Real.exp_pos _).le
  have hexp1_le : Real.exp (-(β / γ) * ∑ k, D j k * z k) ≤ 1 :=
    Real.exp_le_one_iff.2 (by nlinarith)
  have hexp2_le : Real.exp (-ε * (β / γ) * ∑ k, D j k * z k) ≤ 1 :=
    Real.exp_le_one_iff.2 (by have : 0 ≤ ε * (β / γ) := mul_nonneg hε hr; nlinarith)
  have hrhs_nn : 0 ≤ (N j - alloc j) * Real.exp (-(β / γ) * ∑ k, D j k * z k) +
      alloc j * Real.exp (-ε * (β / γ) * ∑ k, D j k * z k) :=
    add_nonneg (mul_nonneg (sub_nonneg.2 (halloc j).2) hexp1_nn)
      (mul_nonneg (halloc j).1 hexp2_nn)
  have hrhs_le : (N j - alloc j) * Real.exp (-(β / γ) * ∑ k, D j k * z k) +
      alloc j * Real.exp (-ε * (β / γ) * ∑ k, D j k * z k) ≤ N j := by
    have h1 := mul_le_mul_of_nonneg_left hexp1_le (sub_nonneg.2 (halloc j).2)
    have h2 := mul_le_mul_of_nonneg_left hexp2_le (halloc j).1
    linarith
  exact ⟨by linarith, by linarith⟩

/-- Knaster--Tarski greatest fixed-point construction on $\prod_j [0, N_j]$ for
`finalSizeFixedPointMap`. -/
private theorem knasterTarski_finalSize {n : ℕ} {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ} {alloc : Fin n → ℝ}
    (hN : ∀ j, 0 ≤ N j) (hD : ∀ j k, 0 ≤ D j k) (hβ : 0 ≤ β) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (halloc : ∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j) :
    let P : Set (Fin n → ℝ) :=
      { w | (∀ j, 0 ≤ w j ∧ w j ≤ N j) ∧
        ∀ j, w j ≤ finalSizeFixedPointMap N D β γ ε alloc w j }
    let zStar : Fin n → ℝ := fun j ↦ sSup { r : ℝ | ∃ w ∈ P, w j = r }
    (∀ j, 0 ≤ zStar j ∧ zStar j ≤ N j) ∧
      SatisfiesFinalSizeEq N D β γ ε alloc zStar ∧
      ∀ w ∈ P, ∀ j, w j ≤ zStar j := by
  intro P zStar
  have h0 : (0 : Fin n → ℝ) ∈ P :=
    ⟨fun j ↦ ⟨le_rfl, hN j⟩,
      fun j ↦ (finalSizeFixedPointMap_mapsTo_box hD hβ hγ hε halloc (fun _ ↦ le_rfl) j).1⟩
  have hS_ne : ∀ j, ({ r : ℝ | ∃ w ∈ P, w j = r }).Nonempty := fun j ↦ ⟨0, 0, h0, rfl⟩
  have hS_bdd : ∀ j, BddAbove { r : ℝ | ∃ w ∈ P, w j = r } := fun j ↦
    ⟨N j, fun r ⟨w, hw, hj⟩ ↦ hj ▸ (hw.1 j).2⟩
  have hz_box : ∀ j, 0 ≤ zStar j ∧ zStar j ≤ N j := fun j ↦
    ⟨le_csSup (hS_bdd j) ⟨0, h0, rfl⟩,
      csSup_le (hS_ne j) fun r ⟨w, hw, hj⟩ ↦ hj ▸ (hw.1 j).2⟩
  have hw_le : ∀ w ∈ P, ∀ j, w j ≤ zStar j := fun w hw j ↦
    le_csSup (hS_bdd j) ⟨w, hw, rfl⟩
  have hmono := finalSizeFixedPointMap_mono hD hβ hγ hε halloc
  have hz_pre : ∀ j, zStar j ≤ finalSizeFixedPointMap N D β γ ε alloc zStar j := fun j ↦
    csSup_le (hS_ne j) fun r ⟨w, hw, hj⟩ ↦ by
      rw [← hj]
      exact le_trans (hw.2 j)
        (hmono (fun k ↦ (hw.1 k).1) (fun k ↦ (hz_box k).1) (hw_le w hw) j)
  let Tz := finalSizeFixedPointMap N D β γ ε alloc zStar
  have hTz_box : ∀ j, 0 ≤ Tz j ∧ Tz j ≤ N j :=
    finalSizeFixedPointMap_mapsTo_box hD hβ hγ hε halloc (fun k ↦ (hz_box k).1)
  have hTz_pre : ∀ j, Tz j ≤ finalSizeFixedPointMap N D β γ ε alloc Tz j :=
    hmono (fun k ↦ (hz_box k).1) (fun k ↦ (hTz_box k).1) hz_pre
  have hTzP : Tz ∈ P := ⟨hTz_box, hTz_pre⟩
  have hz_eq : SatisfiesFinalSizeEq N D β γ ε alloc zStar :=
    satisfiesFinalSizeEq_iff_fixedPoint.2
      (funext fun j ↦ le_antisymm (hw_le Tz hTzP j) (hz_pre j))
  exact ⟨hz_box, hz_eq, hw_le⟩

/-- Every pre-fixed point $y \in \prod_j [0, N_j]$ of `finalSizeFixedPointMap` is bounded
componentwise above by `multiGroupFinalSizeVec`. -/
theorem le_multiGroupFinalSizeVec_of_preFixedPoint {n : ℕ} {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ} {alloc y : Fin n → ℝ}
    (hN : ∀ j, 0 ≤ N j) (hD : ∀ j k, 0 ≤ D j k) (hβ : 0 ≤ β) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (halloc : ∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j)
    (hy_box : ∀ j, 0 ≤ y j ∧ y j ≤ N j)
    (hy_pre : ∀ j, y j ≤ finalSizeFixedPointMap N D β γ ε alloc y j) :
    ∀ j, y j ≤ multiGroupFinalSizeVec N D β γ ε alloc j := by
  intro j
  obtain ⟨hz_box, hz_eq, hw_le⟩ := knasterTarski_finalSize hN hD hβ hγ hε halloc
  let P : Set (Fin n → ℝ) :=
    { w | (∀ j, 0 ≤ w j ∧ w j ≤ N j) ∧
      ∀ j, w j ≤ finalSizeFixedPointMap N D β γ ε alloc w j }
  let zStar : Fin n → ℝ := fun k ↦ sSup { r : ℝ | ∃ w ∈ P, w k = r }
  have hy_le : y j ≤ zStar j := hw_le y ⟨hy_box, hy_pre⟩ j
  have hbdd : BddAbove { r : ℝ | ∃ z : Fin n → ℝ, (∀ k, 0 ≤ z k ∧ z k ≤ N k) ∧
      SatisfiesFinalSizeEq N D β γ ε alloc z ∧ z j = r } :=
    ⟨N j, fun r ⟨z, hz, _, hj⟩ ↦ hj ▸ (hz j).2⟩
  rw [multiGroupFinalSizeVec_apply]
  exact le_trans hy_le (le_csSup hbdd ⟨zStar, hz_box, hz_eq, rfl⟩)

/-- Existence and maximality of `multiGroupFinalSizeVec` on $\prod_j [0, N_j]$ without assuming
irreducibility or row-sum positivity: under non-negative parameters, `multiGroupFinalSizeVec` lies
in $\prod_j [0, N_j]$, solves `SatisfiesFinalSizeEq`, and dominates every solution in
$\prod_j [0, N_j]$ componentwise. -/
theorem multiGroupFinalSizeVec_spec {n : ℕ} {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ} {alloc : Fin n → ℝ}
    (hN : ∀ j, 0 ≤ N j) (hD : ∀ j k, 0 ≤ D j k) (hβ : 0 ≤ β) (hγ : 0 < γ) (hε : 0 ≤ ε)
    (halloc : ∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j) :
    (∀ j, 0 ≤ multiGroupFinalSizeVec N D β γ ε alloc j ∧
        multiGroupFinalSizeVec N D β γ ε alloc j ≤ N j) ∧
      SatisfiesFinalSizeEq N D β γ ε alloc (multiGroupFinalSizeVec N D β γ ε alloc) ∧
      ∀ y, (∀ j, 0 ≤ y j ∧ y j ≤ N j) → SatisfiesFinalSizeEq N D β γ ε alloc y →
        ∀ j, y j ≤ multiGroupFinalSizeVec N D β γ ε alloc j := by
  obtain ⟨hz_box, hz_eq, hw_le⟩ := knasterTarski_finalSize hN hD hβ hγ hε halloc
  let P : Set (Fin n → ℝ) :=
    { w | (∀ j, 0 ≤ w j ∧ w j ≤ N j) ∧
      ∀ j, w j ≤ finalSizeFixedPointMap N D β γ ε alloc w j }
  let zStar : Fin n → ℝ := fun k ↦ sSup { r : ℝ | ∃ w ∈ P, w k = r }
  have hvec_eq : multiGroupFinalSizeVec N D β γ ε alloc = zStar := by
    ext j
    rw [multiGroupFinalSizeVec_apply]
    have hmem : zStar j ∈ { r : ℝ | ∃ z : Fin n → ℝ, (∀ k, 0 ≤ z k ∧ z k ≤ N k) ∧
        SatisfiesFinalSizeEq N D β γ ε alloc z ∧ z j = r } :=
      ⟨zStar, hz_box, hz_eq, rfl⟩
    have hbdd : BddAbove { r : ℝ | ∃ z : Fin n → ℝ, (∀ k, 0 ≤ z k ∧ z k ≤ N k) ∧
        SatisfiesFinalSizeEq N D β γ ε alloc z ∧ z j = r } :=
      ⟨N j, fun r ⟨z, hz, _, hj⟩ ↦ hj ▸ (hz j).2⟩
    refine le_antisymm ?_ (le_csSup hbdd hmem)
    refine csSup_le ⟨zStar j, hmem⟩ fun r ⟨y, hy_box, hy_eq, hj⟩ ↦ ?_
    rw [← hj]
    have hy_pre : ∀ k, y k ≤ finalSizeFixedPointMap N D β γ ε alloc y k := fun k ↦
      le_of_eq (congrFun (satisfiesFinalSizeEq_iff_fixedPoint.1 hy_eq).symm k)
    exact hw_le y ⟨hy_box, hy_pre⟩ j
  rw [hvec_eq]
  refine ⟨hz_box, hz_eq, fun y hy_box hy_eq j ↦ ?_⟩
  have hy_pre : ∀ k, y k ≤ finalSizeFixedPointMap N D β γ ε alloc y k := fun k ↦
    le_of_eq (congrFun (satisfiesFinalSizeEq_iff_fixedPoint.1 hy_eq).symm k)
  exact hw_le y ⟨hy_box, hy_pre⟩ j

/-- Characterization of `multiGroupFinalSizeVec`: any strictly positive solution $z \in \prod_j
(0, N_j]$ of `SatisfiesFinalSizeEq` coincides with `multiGroupFinalSizeVec`. -/
theorem multiGroupFinalSizeVec_eq_of_pos {n : ℕ} [NeZero n] {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ} {alloc z : Fin n → ℝ}
    (hN : ∀ j, 0 < N j) (hD : ∀ j k, 0 ≤ D j k) (_hrow : ∀ j, 0 < ∑ k, D j k * N k)
    (hε : 0 < ε) (hβ : 0 < β) (hγ : 0 < γ)
    (halloc : ∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j)
    (hz_box : ∀ j, 0 < z j ∧ z j ≤ N j) (hz_eq : SatisfiesFinalSizeEq N D β γ ε alloc z) :
    multiGroupFinalSizeVec N D β γ ε alloc = z := by
  ext j
  rw [multiGroupFinalSizeVec_apply]
  have hmem : z j ∈ { r : ℝ | ∃ y : Fin n → ℝ, (∀ k, 0 ≤ y k ∧ y k ≤ N k) ∧
      SatisfiesFinalSizeEq N D β γ ε alloc y ∧ y j = r } :=
    ⟨z, fun k ↦ ⟨(hz_box k).1.le, (hz_box k).2⟩, hz_eq, rfl⟩
  have hbdd : BddAbove { r : ℝ | ∃ y : Fin n → ℝ, (∀ k, 0 ≤ y k ∧ y k ≤ N k) ∧
      SatisfiesFinalSizeEq N D β γ ε alloc y ∧ y j = r } :=
    ⟨N j, fun r ⟨y, hy_box, _, hj⟩ ↦ hj ▸ (hy_box j).2⟩
  refine le_antisymm ?_ (le_csSup hbdd hmem)
  refine csSup_le ⟨z j, hmem⟩ fun r ⟨y, hy_box, hy_eq, hj⟩ ↦ ?_
  rw [← hj]
  exact nonneg_satisfiesFinalSizeEq_le_of_pos hN hD hε hβ hγ halloc hy_box hy_eq
    (fun k ↦ (hz_box k).1) hz_eq j

/-- Every component of `multiGroupFinalSizeVec` is non-negative. -/
theorem multiGroupFinalSizeVec_nonneg {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε : ℝ) (alloc : Fin n → ℝ) (j : Fin n) :
    0 ≤ multiGroupFinalSizeVec N D β γ ε alloc j := by
  rw [multiGroupFinalSizeVec_apply]
  refine Real.sSup_nonneg fun r ⟨z, hz_box, _, hj⟩ ↦ ?_
  rw [← hj]
  exact (hz_box j).1

/-- Every component of `multiGroupFinalSizeVec` is bounded above by $N_j$ when $N_j \ge 0$. -/
theorem multiGroupFinalSizeVec_le {n : ℕ} {N : Fin n → ℝ}
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε : ℝ) (alloc : Fin n → ℝ) {j : Fin n}
    (hN : 0 ≤ N j) :
    multiGroupFinalSizeVec N D β γ ε alloc j ≤ N j := by
  rw [multiGroupFinalSizeVec_apply]
  set S : Set ℝ := { r : ℝ | ∃ z : Fin n → ℝ, (∀ k, 0 ≤ z k ∧ z k ≤ N k) ∧
    SatisfiesFinalSizeEq N D β γ ε alloc z ∧ z j = r }
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Real.sSup_empty]
    exact hN
  · refine csSup_le hS fun r ⟨z, hz_box, _, hj⟩ ↦ ?_
    rw [← hj]
    exact (hz_box j).2

/-- Total multi-group final size is non-negative. -/
theorem multiGroupFinalSize_nonneg {n : ℕ} (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε : ℝ) (alloc : Fin n → ℝ) :
    0 ≤ multiGroupFinalSize N D β γ ε alloc :=
  Finset.sum_nonneg fun j _ ↦ multiGroupFinalSizeVec_nonneg N D β γ ε alloc j

/-- Total multi-group final size is bounded above by $\sum_j N_j$ when $N_j \ge 0$. -/
theorem multiGroupFinalSize_le_sum {n : ℕ} {N : Fin n → ℝ}
    (D : Matrix (Fin n) (Fin n) ℝ) (β γ ε : ℝ) (alloc : Fin n → ℝ) (hN : ∀ j, 0 ≤ N j) :
    multiGroupFinalSize N D β γ ε alloc ≤ ∑ j, N j :=
  Finset.sum_le_sum fun j _ ↦ multiGroupFinalSizeVec_le D β γ ε alloc (hN j)

/-- Explicit algebraic threshold $\beta_0$ above which the final-size fixed-point map preserves
and contracts the upper half-box $\prod_j [N_j / 2, N_j]$. -/
noncomputable def highBetaThreshold {n : ℕ} [NeZero n] (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (γ ε : ℝ) : ℝ :=
  let eMin := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ k, D j k * N k)
  let NMax := Finset.univ.sup' Finset.univ_nonempty N
  let dMax := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ k, D j k)
  max (2 * γ / (ε * eMin)) (16 * γ * NMax * dMax / (ε ^ 2 * eMin ^ 2))

/-- Unfolding lemma for `highBetaThreshold`. -/
theorem highBetaThreshold_def {n : ℕ} [NeZero n] (N : Fin n → ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) (γ ε : ℝ) :
    highBetaThreshold N D γ ε =
      max (2 * γ / (ε * Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ k, D j k * N k)))
        (16 * γ * Finset.univ.sup' Finset.univ_nonempty N *
          Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ k, D j k) /
          (ε ^ 2 *
            (Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ k, D j k * N k)) ^ 2)) := by
  rfl

/-- Strict positivity of `highBetaThreshold` under standing positivity assumptions. -/
theorem highBetaThreshold_pos {n : ℕ} [NeZero n] {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {γ ε : ℝ}
    (hrow : ∀ j, 0 < ∑ k, D j k * N k) (hγ : 0 < γ) (hε : 0 < ε) :
    0 < highBetaThreshold N D γ ε := by
  have heMin : 0 < Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ k, D j k * N k) :=
    (Finset.lt_inf'_iff _).2 fun j _ ↦ hrow j
  exact lt_of_lt_of_le (div_pos (mul_pos two_pos hγ) (mul_pos hε heMin)) (le_max_left _ _)

/-- Half-box lower bound on weighted row sums $\sum_k D_{jk} z_k \ge e_{\min} / 2$. -/
private theorem half_eMin_le_row_sum_of_mem_halfBox {n : ℕ} [NeZero n] {N z : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : ∀ j k, 0 ≤ D j k)
    (hz : ∀ j, N j / 2 ≤ z j) (j : Fin n) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ k, D i k * N k) / 2 ≤
      ∑ k, D j k * z k := by
  have he_le := Finset.inf'_le (fun i ↦ ∑ k, D i k * N k) (Finset.mem_univ j)
  calc
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ k, D i k * N k) / 2
        ≤ (∑ k, D j k * N k) / 2 := div_le_div_of_nonneg_right he_le two_pos.le
    _ = ∑ k, D j k * (N k / 2) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ ≤ ∑ k, D j k * z k :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hz k) (hD j k)

/-- Self-mapping property of `finalSizeFixedPointMap` on the upper half-box
$\prod_j [N_j / 2, N_j]$ for $\beta \ge \mathrm{highBetaThreshold}$. -/
private theorem finalSizeFixedPointMap_mapsTo_halfBox {n : ℕ} [NeZero n] {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ} {alloc : Fin n → ℝ}
    (hN : ∀ j, 0 < N j) (hD : ∀ j k, 0 ≤ D j k) (hrow : ∀ j, 0 < ∑ k, D j k * N k)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hγ : 0 < γ)
    (halloc : ∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j)
    (hβ : highBetaThreshold N D γ ε ≤ β) :
    Set.MapsTo (finalSizeFixedPointMap N D β γ ε alloc)
      (Set.pi Set.univ fun j ↦ Set.Icc (N j / 2) (N j))
      (Set.pi Set.univ fun j ↦ Set.Icc (N j / 2) (N j)) := by
  intro z hz j _
  let eMin := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ k, D i k * N k)
  have heMin : 0 < eMin := (Finset.lt_inf'_iff _).2 fun i _ ↦ hrow i
  have hβ_low : 2 * γ / (ε * eMin) ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le (div_pos (mul_pos two_pos hγ) (mul_pos hε₀ heMin)) hβ_low
  have hs_low := half_eMin_le_row_sum_of_mem_halfBox hD (fun k ↦ (hz k trivial).1) j
  have hs_nn : 0 ≤ ∑ k, D j k * z k := le_trans (div_nonneg heMin.le two_pos.le) hs_low
  have hexp1 : Real.exp (-(β / γ) * ∑ k, D j k * z k) ≤
      Real.exp (-ε * (β / γ) * ∑ k, D j k * z k) := by
    rw [Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_right hε₁ (mul_nonneg (div_nonneg hβ_pos.le hγ.le) hs_nn)
    linarith
  have hu : 1 ≤ ε * (β / γ) * (eMin / 2) := by
    have h1 : 2 * γ ≤ ε * eMin * β := by
      have := (div_le_iff₀ (mul_pos hε₀ heMin)).1 hβ_low; linarith
    have h2 : 2 ≤ ε * eMin * (β / γ) := by rw [← mul_div_assoc]; exact (le_div_iff₀ hγ).2 h1
    linarith
  have hexp_half : Real.exp (-ε * (β / γ) * (eMin / 2)) ≤ 1 / 2 := by
    have hle : 2 ≤ Real.exp (ε * (β / γ) * (eMin / 2)) := by
      linarith [Real.add_one_le_exp (ε * (β / γ) * (eMin / 2))]
    rw [show -ε * (β / γ) * (eMin / 2) = -(ε * (β / γ) * (eMin / 2)) by ring, Real.exp_neg,
      inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one two_pos hle
  have hexp2 : Real.exp (-ε * (β / γ) * ∑ k, D j k * z k) ≤ 1 / 2 := le_trans
    (Real.exp_le_exp.2 (by
      have := mul_le_mul_of_nonneg_left hs_low (mul_nonneg hε₀.le (div_nonneg hβ_pos.le hγ.le))
      linarith)) hexp_half
  have hrhs_nn : 0 ≤ finalSizeRHS N D β γ ε alloc z j := by
    rw [finalSizeRHS_apply]
    exact add_nonneg (mul_nonneg (sub_nonneg.2 (halloc j).2) (Real.exp_pos _).le)
      (mul_nonneg (halloc j).1 (Real.exp_pos _).le)
  have hrhs_le : finalSizeRHS N D β γ ε alloc z j ≤ N j / 2 := by
    rw [finalSizeRHS_apply]
    calc
      (N j - alloc j) * Real.exp (-(β / γ) * ∑ k, D j k * z k) +
          alloc j * Real.exp (-ε * (β / γ) * ∑ k, D j k * z k)
          ≤ (N j - alloc j) * Real.exp (-ε * (β / γ) * ∑ k, D j k * z k) +
            alloc j * Real.exp (-ε * (β / γ) * ∑ k, D j k * z k) :=
        add_le_add (mul_le_mul_of_nonneg_left hexp1 (sub_nonneg.2 (halloc j).2)) le_rfl
      _ = N j * Real.exp (-ε * (β / γ) * ∑ k, D j k * z k) := by ring
      _ ≤ N j * (1 / 2) := mul_le_mul_of_nonneg_left hexp2 (hN j).le
      _ = N j / 2 := by ring
  rw [finalSizeFixedPointMap_apply]
  exact ⟨by linarith, by linarith⟩

/-- Contraction property of `finalSizeFixedPointMap` on the upper half-box $\prod_j [N_j/2, N_j]$
with contraction constant $1/2$ for $\beta \ge \mathrm{highBetaThreshold}$. -/
private theorem finalSizeFixedPointMap_contracting_halfBox {n : ℕ} [NeZero n] {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ} {alloc : Fin n → ℝ}
    (hN : ∀ j, 0 < N j) (hD : ∀ j k, 0 ≤ D j k) (hrow : ∀ j, 0 < ∑ k, D j k * N k)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hγ : 0 < γ)
    (halloc : ∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j)
    (hβ : highBetaThreshold N D γ ε ≤ β) :
    ContractingWith (1 / 2 : ℝ≥0)
      ((finalSizeFixedPointMap_mapsTo_halfBox hN hD hrow hε₀ hε₁ hγ halloc hβ).restrict
        (finalSizeFixedPointMap N D β γ ε alloc)
        (Set.pi Set.univ fun j ↦ Set.Icc (N j / 2) (N j))
        (Set.pi Set.univ fun j ↦ Set.Icc (N j / 2) (N j))) := by
  refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.2 fun x y ↦ ?_⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, Set.MapsTo.val_restrict_apply,
    Set.MapsTo.val_restrict_apply]
  change dist (finalSizeFixedPointMap N D β γ ε alloc x.1)
      (finalSizeFixedPointMap N D β γ ε alloc y.1) ≤ (1 / 2 : ℝ) * dist x.1 y.1
  refine (dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)).2 fun j ↦ ?_
  rw [Real.dist_eq, finalSizeFixedPointMap_apply, finalSizeFixedPointMap_apply,
    show N j - finalSizeRHS N D β γ ε alloc x.1 j -
      (N j - finalSizeRHS N D β γ ε alloc y.1 j) =
      finalSizeRHS N D β γ ε alloc y.1 j - finalSizeRHS N D β γ ε alloc x.1 j by ring,
    abs_sub_comm]
  let eMin := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ ∑ k, D i k * N k)
  let NMax := Finset.univ.sup' Finset.univ_nonempty N
  let dMax := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ∑ k, D i k)
  have heMin : 0 < eMin := (Finset.lt_inf'_iff _).2 fun i _ ↦ hrow i
  have hβ_pos : 0 < β := lt_of_lt_of_le (highBetaThreshold_pos hrow hγ hε₀) hβ
  have hsx := half_eMin_le_row_sum_of_mem_halfBox hD (fun k ↦ (x.2 k trivial).1) j
  have hsy := half_eMin_le_row_sum_of_mem_halfBox hD (fun k ↦ (y.2 k trivial).1) j
  have hr : 0 ≤ β / γ := div_nonneg hβ_pos.le hγ.le
  have hdMax_nn : 0 ≤ dMax := le_trans (Finset.sum_nonneg fun k _ ↦ hD 0 k)
    (Finset.le_sup' (fun i ↦ ∑ k, D i k) (Finset.mem_univ 0))
  have hdiff_s : |∑ k, D j k * x.1 k - ∑ k, D j k * y.1 k| ≤ dMax * dist x.1 y.1 := by
    calc
      |∑ k, D j k * x.1 k - ∑ k, D j k * y.1 k|
          = |∑ k, D j k * (x.1 k - y.1 k)| := by
        congr 1; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k, D j k * |x.1 k - y.1 k| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (hD j k)]
      _ ≤ (∑ k, D j k) * dist x.1 y.1 := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (hD j k)
        simpa [Real.dist_eq] using dist_le_pi_dist x.1 y.1 k
      _ ≤ dMax * dist x.1 y.1 := mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun i ↦ ∑ k, D i k) (Finset.mem_univ j)) dist_nonneg
  have hexp_cmp : Real.exp (-(β / γ) * (eMin / 2)) ≤ Real.exp (-ε * (β / γ) * (eMin / 2)) := by
    rw [Real.exp_le_exp]
    have := mul_le_mul_of_nonneg_right hε₁ (mul_nonneg hr (div_nonneg heMin.le two_pos.le))
    linarith
  have hbd1 := mul_le_mul_of_nonneg_left hexp_cmp hr
  have hbd2 : (ε * (β / γ)) * Real.exp (-(ε * (β / γ)) * (eMin / 2)) ≤
      (β / γ) * Real.exp (-ε * (β / γ) * (eMin / 2)) := by
    rw [show -(ε * (β / γ)) * (eMin / 2) = -ε * (β / γ) * (eMin / 2) by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [mul_le_mul_of_nonneg_right hε₁ hr])
      (Real.exp_pos _).le
  have ht1 := le_trans (abs_exp_neg_mul_sub_le hr hsx hsy)
    (mul_le_mul hbd1 hdiff_s (abs_nonneg _) (mul_nonneg hr (Real.exp_pos _).le))
  have ht2 : |Real.exp (-ε * (β / γ) * ∑ k, D j k * x.1 k) -
        Real.exp (-ε * (β / γ) * ∑ k, D j k * y.1 k)| ≤
      (β / γ) * Real.exp (-ε * (β / γ) * (eMin / 2)) * (dMax * dist x.1 y.1) := by
    rw [show -ε * (β / γ) * ∑ k, D j k * x.1 k = -(ε * (β / γ)) * ∑ k, D j k * x.1 k by ring,
      show -ε * (β / γ) * ∑ k, D j k * y.1 k = -(ε * (β / γ)) * ∑ k, D j k * y.1 k by ring]
    exact le_trans (abs_exp_neg_mul_sub_le (mul_nonneg hε₀.le hr) hsx hsy)
      (mul_le_mul hbd2 hdiff_s (abs_nonneg _) (mul_nonneg hr (Real.exp_pos _).le))
  have hrhs_sub :
      |finalSizeRHS N D β γ ε alloc x.1 j - finalSizeRHS N D β γ ε alloc y.1 j| ≤
        NMax * dMax * (β / γ) * Real.exp (-ε * (β / γ) * (eMin / 2)) * dist x.1 y.1 := by
    rw [finalSizeRHS_apply, finalSizeRHS_apply,
      show (N j - alloc j) * Real.exp (-(β / γ) * ∑ k, D j k * x.1 k) +
          alloc j * Real.exp (-ε * (β / γ) * ∑ k, D j k * x.1 k) -
          ((N j - alloc j) * Real.exp (-(β / γ) * ∑ k, D j k * y.1 k) +
            alloc j * Real.exp (-ε * (β / γ) * ∑ k, D j k * y.1 k)) =
          (N j - alloc j) * (Real.exp (-(β / γ) * ∑ k, D j k * x.1 k) -
            Real.exp (-(β / γ) * ∑ k, D j k * y.1 k)) +
          alloc j * (Real.exp (-ε * (β / γ) * ∑ k, D j k * x.1 k) -
            Real.exp (-ε * (β / γ) * ∑ k, D j k * y.1 k)) by ring]
    have htri := abs_add_le
      ((N j - alloc j) * (Real.exp (-(β / γ) * ∑ k, D j k * x.1 k) -
        Real.exp (-(β / γ) * ∑ k, D j k * y.1 k)))
      (alloc j * (Real.exp (-ε * (β / γ) * ∑ k, D j k * x.1 k) -
        Real.exp (-ε * (β / γ) * ∑ k, D j k * y.1 k)))
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 (halloc j).2),
      abs_mul, abs_of_nonneg (halloc j).1] at htri
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left ht1 (sub_nonneg.2 (halloc j).2))
      (mul_le_mul_of_nonneg_left ht2 (halloc j).1)
    have hNj : N j ≤ NMax := Finset.le_sup' N (Finset.mem_univ j)
    have h1 := le_trans htri hcomb
    rw [show (N j - alloc j) * ((β / γ) * Real.exp (-ε * (β / γ) * (eMin / 2)) *
          (dMax * dist x.1 y.1)) + alloc j * ((β / γ) * Real.exp (-ε * (β / γ) * (eMin / 2)) *
          (dMax * dist x.1 y.1)) =
        N j * (dMax * (β / γ) * Real.exp (-ε * (β / γ) * (eMin / 2)) * dist x.1 y.1) by ring]
      at h1
    refine le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hNj ?_) (le_of_eq (by ring)))
    exact mul_nonneg (mul_nonneg (mul_nonneg hdMax_nn hr) (Real.exp_pos _).le) dist_nonneg
  have hu_decay := mul_exp_neg_le_two_div
    (by positivity : 0 < ε * (β / γ) * (eMin / 2))
  have hrate : NMax * dMax * (β / γ) * Real.exp (-ε * (β / γ) * (eMin / 2)) ≤ 1 / 2 := by
    have hβ_high := le_trans (le_max_right _ _) hβ
    have hNMax_nn : 0 ≤ NMax := le_trans (hN 0).le (Finset.le_sup' N (Finset.mem_univ 0))
    have hscaled : (β / γ) * Real.exp (-ε * (β / γ) * (eMin / 2)) =
        (2 / (ε * eMin)) * ((ε * (β / γ) * (eMin / 2)) *
          Real.exp (-(ε * (β / γ) * (eMin / 2)))) := by
      have : ε ≠ 0 := hε₀.ne'; have : eMin ≠ 0 := heMin.ne'; field_simp
    have h1 : (β / γ) * Real.exp (-ε * (β / γ) * (eMin / 2)) ≤
        8 * γ / (ε ^ 2 * eMin ^ 2 * β) := by
      rw [hscaled]
      refine le_trans (mul_le_mul_of_nonneg_left hu_decay (by positivity)) (le_of_eq ?_)
      have : ε ≠ 0 := hε₀.ne'; have : eMin ≠ 0 := heMin.ne'
      have : γ ≠ 0 := hγ.ne'; have : β ≠ 0 := hβ_pos.ne'
      field_simp; norm_num
    have h2 : NMax * dMax * (β / γ) * Real.exp (-ε * (β / γ) * (eMin / 2)) ≤
        NMax * dMax * (8 * γ / (ε ^ 2 * eMin ^ 2 * β)) := by
      rw [mul_assoc (NMax * dMax)]
      exact mul_le_mul_of_nonneg_left h1 (mul_nonneg hNMax_nn hdMax_nn)
    refine le_trans h2 ?_
    have hden2 : 0 < ε ^ 2 * eMin ^ 2 := mul_pos (sq_pos_of_pos hε₀) (sq_pos_of_pos heMin)
    have hden : 0 < ε ^ 2 * eMin ^ 2 * β := mul_pos hden2 hβ_pos
    rw [mul_div_assoc', div_le_div_iff₀ hden two_pos]
    have hmul := (div_le_iff₀ hden2).1 hβ_high
    nlinarith
  exact le_trans hrhs_sub (mul_le_mul_of_nonneg_right hrate dist_nonneg)

/-- Existence and half-box localization of `multiGroupFinalSizeVec` for $\beta \ge
\mathrm{highBetaThreshold}$: $z(\beta, \vec{v}) \in \prod_j [N_j / 2, N_j)$ solves
`SatisfiesFinalSizeEq`. -/
theorem exists_unique_finalSize_in_halfBox {n : ℕ} [NeZero n] {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ} {alloc : Fin n → ℝ}
    (hN : ∀ j, 0 < N j) (hD : ∀ j k, 0 ≤ D j k) (hrow : ∀ j, 0 < ∑ k, D j k * N k)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hγ : 0 < γ)
    (halloc : ∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j)
    (hβ : highBetaThreshold N D γ ε ≤ β) :
    let z := multiGroupFinalSizeVec N D β γ ε alloc
    (∀ j, N j / 2 ≤ z j ∧ z j < N j) ∧ SatisfiesFinalSizeEq N D β γ ε alloc z := by
  let K : Set (Fin n → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc (N j / 2) (N j)
  have hKc : IsComplete K := (isClosed_set_pi fun _ _ ↦ isClosed_Icc).isComplete
  have hmaps := finalSizeFixedPointMap_mapsTo_halfBox hN hD hrow hε₀ hε₁ hγ halloc hβ
  have hcontr := finalSizeFixedPointMap_contracting_halfBox hN hD hrow hε₀ hε₁ hγ halloc hβ
  have hNK : N ∈ K := fun j _ ↦ ⟨by linarith [hN j], le_rfl⟩
  obtain ⟨z, hzK, hfix, -, -⟩ := hcontr.exists_fixedPoint' hKc hmaps hNK (edist_ne_top _ _)
  have hz_eq : SatisfiesFinalSizeEq N D β γ ε alloc z :=
    satisfiesFinalSizeEq_iff_fixedPoint.2 hfix
  have hβ_pos : 0 < β := lt_of_lt_of_le (highBetaThreshold_pos hrow hγ hε₀) hβ
  have hz_pos : ∀ j, 0 < z j ∧ z j ≤ N j := fun j ↦
    ⟨lt_of_lt_of_le (half_pos (hN j)) (hzK j trivial).1, (hzK j trivial).2⟩
  rw [multiGroupFinalSizeVec_eq_of_pos hN hD hrow hε₀ hβ_pos hγ halloc hz_pos hz_eq]
  refine ⟨fun j ↦ ⟨(hzK j trivial).1, ?_⟩, hz_eq⟩
  have hrhs_pos : 0 < finalSizeRHS N D β γ ε alloc z j := by
    rw [finalSizeRHS_apply]
    rcases eq_or_lt_of_le (halloc j).1 with ha0 | ha_pos
    · rw [← ha0, sub_zero, zero_mul, add_zero]
      exact mul_pos (hN j) (Real.exp_pos (-(β / γ) * ∑ k, D j k * z k))
    · have h1 := mul_nonneg (sub_nonneg.2 (halloc j).2)
        (Real.exp_pos (-(β / γ) * ∑ k, D j k * z k)).le
      have h2 := mul_pos ha_pos (Real.exp_pos (-ε * (β / γ) * ∑ k, D j k * z k))
      linarith
  rw [satisfiesFinalSizeEq_def] at hz_eq
  linarith [hz_eq j]

/-- Uniform Lipschitz continuity of $\vec{v} \mapsto z(\beta, \vec{v})$ with Lipschitz constant $2$
for all $\beta \ge \mathrm{highBetaThreshold}$ and all allocations $0 \le \vec{v} \le N$. -/
theorem dist_multiGroupFinalSizeVec_le {n : ℕ} [NeZero n] {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ} {alloc₁ alloc₂ : Fin n → ℝ}
    (hN : ∀ j, 0 < N j) (hD : ∀ j k, 0 ≤ D j k) (hrow : ∀ j, 0 < ∑ k, D j k * N k)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hγ : 0 < γ)
    (halloc₁ : ∀ j, 0 ≤ alloc₁ j ∧ alloc₁ j ≤ N j)
    (halloc₂ : ∀ j, 0 ≤ alloc₂ j ∧ alloc₂ j ≤ N j)
    (hβ : highBetaThreshold N D γ ε ≤ β) :
    dist (multiGroupFinalSizeVec N D β γ ε alloc₁)
        (multiGroupFinalSizeVec N D β γ ε alloc₂) ≤
      2 * dist alloc₁ alloc₂ := by
  let z₁ := multiGroupFinalSizeVec N D β γ ε alloc₁
  let z₂ := multiGroupFinalSizeVec N D β γ ε alloc₂
  have hz₁ := exists_unique_finalSize_in_halfBox hN hD hrow hε₀ hε₁ hγ halloc₁ hβ
  have hz₂ := exists_unique_finalSize_in_halfBox hN hD hrow hε₀ hε₁ hγ halloc₂ hβ
  have hcontr₁ := finalSizeFixedPointMap_contracting_halfBox hN hD hrow hε₀ hε₁ hγ halloc₁ hβ
  let K : Set (Fin n → ℝ) := Set.pi Set.univ fun j ↦ Set.Icc (N j / 2) (N j)
  have hlip := hcontr₁.toLipschitzWith.dist_le_mul
    ⟨z₁, fun j _ ↦ ⟨(hz₁.1 j).1, (hz₁.1 j).2.le⟩⟩
    ⟨z₂, fun j _ ↦ ⟨(hz₂.1 j).1, (hz₂.1 j).2.le⟩⟩
  rw [Subtype.dist_eq, Subtype.dist_eq, Set.MapsTo.val_restrict_apply,
    Set.MapsTo.val_restrict_apply, satisfiesFinalSizeEq_iff_fixedPoint.1 hz₁.2] at hlip
  have hβ_pos : 0 < β := lt_of_lt_of_le (highBetaThreshold_pos hrow hγ hε₀) hβ
  have hpert : dist (finalSizeFixedPointMap N D β γ ε alloc₁ z₂) z₂ ≤ dist alloc₁ alloc₂ := by
    dsimp only [z₂]
    nth_rw 2 [← satisfiesFinalSizeEq_iff_fixedPoint.1 hz₂.2]
    refine (dist_pi_le_iff dist_nonneg).2 fun j ↦ ?_
    rw [Real.dist_eq, finalSizeFixedPointMap_apply, finalSizeFixedPointMap_apply,
      finalSizeRHS_apply, finalSizeRHS_apply]
    have hs_nn : 0 ≤ ∑ k, D j k * z₂ k := Finset.sum_nonneg fun k _ ↦
      mul_nonneg (hD j k) (lt_of_lt_of_le (half_pos (hN k)) (hz₂.1 k).1).le
    have hexp_le2 : Real.exp (-(β / γ) * ∑ k, D j k * z₂ k) ≤
        Real.exp (-ε * (β / γ) * ∑ k, D j k * z₂ k) := by
      rw [Real.exp_le_exp]
      have := mul_le_mul_of_nonneg_right hε₁ (mul_nonneg (div_nonneg hβ_pos.le hγ.le) hs_nn)
      linarith
    have hexp_diff : |Real.exp (-ε * (β / γ) * ∑ k, D j k * z₂ k) -
        Real.exp (-(β / γ) * ∑ k, D j k * z₂ k)| ≤ 1 := by
      rw [abs_of_nonneg (sub_nonneg.2 hexp_le2)]
      have hexp1 : Real.exp (-ε * (β / γ) * ∑ k, D j k * z₂ k) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := mul_nonneg (mul_nonneg hε₀.le (div_nonneg hβ_pos.le hγ.le)) hs_nn
        linarith
      linarith [Real.exp_pos (-(β / γ) * ∑ k, D j k * z₂ k)]
    change |(N j - ((N j - alloc₁ j) * Real.exp (-(β / γ) * ∑ k, D j k * z₂ k) +
          alloc₁ j * Real.exp (-ε * (β / γ) * ∑ k, D j k * z₂ k))) -
        (N j - ((N j - alloc₂ j) * Real.exp (-(β / γ) * ∑ k, D j k * z₂ k) +
          alloc₂ j * Real.exp (-ε * (β / γ) * ∑ k, D j k * z₂ k)))| ≤ dist alloc₁ alloc₂
    rw [show (N j - ((N j - alloc₁ j) * Real.exp (-(β / γ) * ∑ k, D j k * z₂ k) +
          alloc₁ j * Real.exp (-ε * (β / γ) * ∑ k, D j k * z₂ k))) -
        (N j - ((N j - alloc₂ j) * Real.exp (-(β / γ) * ∑ k, D j k * z₂ k) +
          alloc₂ j * Real.exp (-ε * (β / γ) * ∑ k, D j k * z₂ k))) =
        (alloc₂ j - alloc₁ j) * (Real.exp (-ε * (β / γ) * ∑ k, D j k * z₂ k) -
          Real.exp (-(β / γ) * ∑ k, D j k * z₂ k)) by ring,
      abs_mul, abs_sub_comm]
    calc
      |alloc₁ j - alloc₂ j| * |Real.exp (-ε * (β / γ) * ∑ k, D j k * z₂ k) -
          Real.exp (-(β / γ) * ∑ k, D j k * z₂ k)|
          ≤ |alloc₁ j - alloc₂ j| * 1 := mul_le_mul_of_nonneg_left hexp_diff (abs_nonneg _)
      _ = |alloc₁ j - alloc₂ j| := mul_one _
      _ ≤ dist alloc₁ alloc₂ := by simpa [Real.dist_eq] using dist_le_pi_dist alloc₁ alloc₂ j
  have htri := dist_triangle z₁ (finalSizeFixedPointMap N D β γ ε alloc₁ z₂) z₂
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  rw [hhalf] at hlip
  linarith

/-- Uniform Lipschitz continuity of $\vec{v} \mapsto Z(\beta, \vec{v})$ on the allocation box
for $\beta \ge \mathrm{highBetaThreshold}$. -/
theorem abs_multiGroupFinalSize_sub_le {n : ℕ} [NeZero n] {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ} {alloc₁ alloc₂ : Fin n → ℝ}
    (hN : ∀ j, 0 < N j) (hD : ∀ j k, 0 ≤ D j k) (hrow : ∀ j, 0 < ∑ k, D j k * N k)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hγ : 0 < γ)
    (halloc₁ : ∀ j, 0 ≤ alloc₁ j ∧ alloc₁ j ≤ N j)
    (halloc₂ : ∀ j, 0 ≤ alloc₂ j ∧ alloc₂ j ≤ N j)
    (hβ : highBetaThreshold N D γ ε ≤ β) :
    |multiGroupFinalSize N D β γ ε alloc₁ - multiGroupFinalSize N D β γ ε alloc₂| ≤
      2 * (n : ℝ) * dist alloc₁ alloc₂ := by
  have hvec := dist_multiGroupFinalSizeVec_le hN hD hrow hε₀ hε₁ hγ halloc₁ halloc₂ hβ
  rw [multiGroupFinalSize_def, multiGroupFinalSize_def, ← Finset.sum_sub_distrib]
  calc
    |∑ j : Fin n, (multiGroupFinalSizeVec N D β γ ε alloc₁ j -
        multiGroupFinalSizeVec N D β γ ε alloc₂ j)|
        ≤ ∑ _j : Fin n, dist (multiGroupFinalSizeVec N D β γ ε alloc₁)
            (multiGroupFinalSizeVec N D β γ ε alloc₂) :=
      le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ ↦ by
        simpa [Real.dist_eq] using dist_le_pi_dist
          (multiGroupFinalSizeVec N D β γ ε alloc₁)
          (multiGroupFinalSizeVec N D β γ ε alloc₂) j)
    _ = (n : ℝ) * dist (multiGroupFinalSizeVec N D β γ ε alloc₁)
            (multiGroupFinalSizeVec N D β γ ε alloc₂) := by
      simp [Finset.card_univ, Fintype.card_fin]
    _ ≤ 2 * (n : ℝ) * dist alloc₁ alloc₂ := by nlinarith

/-- Continuity of $\vec{v} \mapsto Z(\beta, \vec{v})$ on `feasibleAllocations N v` for
$\beta \ge \mathrm{highBetaThreshold}$. -/
theorem continuousOn_multiGroupFinalSize {n : ℕ} [NeZero n] {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε v : ℝ}
    (hN : ∀ j, 0 < N j) (hD : ∀ j k, 0 ≤ D j k) (hrow : ∀ j, 0 < ∑ k, D j k * N k)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hγ : 0 < γ)
    (hβ : highBetaThreshold N D γ ε ≤ β) :
    ContinuousOn (multiGroupFinalSize N D β γ ε) (feasibleAllocations N v) := by
  rw [Metric.continuousOn_iff]
  intro x hx δ hδ
  rw [mem_feasibleAllocations_iff] at hx
  refine ⟨δ / (2 * n + 1), div_pos hδ (by positivity), fun y hy hxy ↦ ?_⟩
  rw [mem_feasibleAllocations_iff] at hy
  rw [Real.dist_eq]
  have hlip := abs_multiGroupFinalSize_sub_le hN hD hrow hε₀ hε₁ hγ hy.1 hx.1 hβ
  have h1 : (2 * (n : ℝ) + 1) * dist y x < (2 * (n : ℝ) + 1) * (δ / (2 * n + 1)) :=
    mul_lt_mul_of_pos_left hxy (by positivity)
  have hcancel : (2 * (n : ℝ) + 1) * (δ / (2 * n + 1)) = δ := by field_simp
  nlinarith [dist_nonneg (x := y) (y := x)]

/-- Existence of a global optimal vaccine allocation $\vec{v}_{\mathrm{optimal}} \in \mathcal{V}$
minimizing the multi-group final epidemic size $Z(\beta, \vec{v})$ for $\beta \ge
\mathrm{highBetaThreshold}$. -/
theorem exists_isMinOn_multiGroupFinalSize {n : ℕ} [NeZero n] {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε v : ℝ}
    (hN : ∀ j, 0 < N j) (hD : ∀ j k, 0 ≤ D j k) (hrow : ∀ j, 0 < ∑ k, D j k * N k)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hγ : 0 < γ)
    (hv₀ : 0 ≤ v) (hvN : v ≤ ∑ j, N j) (hβ : highBetaThreshold N D γ ε ≤ β) :
    ∃ vOpt ∈ feasibleAllocations N v,
      IsMinOn (multiGroupFinalSize N D β γ ε) (feasibleAllocations N v) vOpt := by
  have hne : (feasibleAllocations N v).Nonempty :=
    ⟨asymptoticAllocation N v,
      asymptoticAllocation_mem_feasibleAllocations (fun j ↦ (hN j).le) hv₀ hvN⟩
  exact (isCompact_feasibleAllocations N v).exists_isMinOn hne
    (continuousOn_multiGroupFinalSize hN hD hrow hε₀ hε₁ hγ hβ)

/-! ### Section 3: Uniform exponential decay and two-term survivor asymptotic -/

/-- Two-term survivor expression
$\sum_{j=1}^n ((N_j - v_j) \exp(-(\beta / \gamma) e_j) + v_j \exp(-\varepsilon (\beta / \gamma)
e_j))$ capturing both unvaccinated and vaccinated survivors at leading exponential order. -/
noncomputable def twoTermSurvivor {n : ℕ} (N e : Fin n → ℝ) (ε β γ : ℝ)
    (alloc : Fin n → ℝ) : ℝ :=
  ∑ j, ((N j - alloc j) * Real.exp (-(β / γ) * e j) +
    alloc j * Real.exp (-ε * (β / γ) * e j))

/-- Unfolding lemma for `twoTermSurvivor`. -/
theorem twoTermSurvivor_def {n : ℕ} (N e : Fin n → ℝ) (ε β γ : ℝ) (alloc : Fin n → ℝ) :
    twoTermSurvivor N e ε β γ alloc =
      ∑ j, ((N j - alloc j) * Real.exp (-(β / γ) * e j) +
        alloc j * Real.exp (-ε * (β / γ) * e j)) := by
  rfl

/-- Evaluation simp lemma for `twoTermSurvivor`. -/
@[simp]
theorem twoTermSurvivor_apply {n : ℕ} (N e : Fin n → ℝ) (ε β γ : ℝ) (alloc : Fin n → ℝ) :
    twoTermSurvivor N e ε β γ alloc =
      ∑ j, ((N j - alloc j) * Real.exp (-(β / γ) * e j) +
        alloc j * Real.exp (-ε * (β / γ) * e j)) := by
  rfl

/-- The linear survivor objective is bounded above by the two-term survivor expression whenever
$v_j \le N_j$ for all $j$. -/
theorem linearSurvivorObjective_le_twoTermSurvivor {n : ℕ} {N e : Fin n → ℝ} {ε β γ : ℝ}
    {alloc : Fin n → ℝ} (halloc : ∀ j, alloc j ≤ N j) :
    linearSurvivorObjective e ε β γ alloc ≤ twoTermSurvivor N e ε β γ alloc := by
  rw [linearSurvivorObjective_apply, twoTermSurvivor_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 : 0 ≤ (N j - alloc j) * Real.exp (-(β / γ) * e j) :=
    mul_nonneg (sub_nonneg.2 (halloc j)) (Real.exp_pos _).le
  linarith

/-- Strict positivity of `twoTermSurvivor` whenever group sizes are positive and $0 \le v_j \le
N_j$ for all $j$. -/
theorem twoTermSurvivor_pos {n : ℕ} [NeZero n] {N e : Fin n → ℝ} {ε β γ : ℝ}
    {alloc : Fin n → ℝ} (hN : ∀ j, 0 < N j) (halloc : ∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j) :
    0 < twoTermSurvivor N e ε β γ alloc := by
  rw [twoTermSurvivor_apply]
  refine Finset.sum_pos' (fun j _ ↦ add_nonneg
    (mul_nonneg (sub_nonneg.2 (halloc j).2) (Real.exp_pos _).le)
    (mul_nonneg (halloc j).1 (Real.exp_pos _).le)) ⟨0, Finset.mem_univ 0, ?_⟩
  rcases eq_or_lt_of_le (halloc 0).1 with h0 | hpos
  · rw [← h0, sub_zero, zero_mul, add_zero]
    exact mul_pos (hN 0) (Real.exp_pos (-(β / γ) * e 0))
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.2 (halloc 0).2) (Real.exp_pos _).le)
      (mul_pos hpos (Real.exp_pos _))

/-- Uniform exponential decay of the rescaled group survivors
$w_j(\beta) = \beta (N_j - z_j(\beta))$ as $\beta \to \infty$, uniformly across all allocations
$0 \le \vec{v} \le N$. -/
theorem finalSize_rescaled_decay {n : ℕ} [NeZero n] {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {γ ε : ℝ}
    (hN : ∀ j, 0 < N j) (hD : ∀ j k, 0 ≤ D j k) (hrow : ∀ j, 0 < ∑ k, D j k * N k)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hγ : 0 < γ) :
    let eMin := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ k, D j k * N k)
    let NMax := Finset.univ.sup' Finset.univ_nonempty N
    let c₀ := ε * eMin / (4 * γ)
    0 < c₀ ∧ 0 < NMax / c₀ ∧
      ∀ β ≥ highBetaThreshold N D γ ε, ∀ alloc : Fin n → ℝ,
        (∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j) → ∀ j,
          0 < N j - multiGroupFinalSizeVec N D β γ ε alloc j ∧
          β * (N j - multiGroupFinalSizeVec N D β γ ε alloc j) ≤
            (NMax / c₀) * Real.exp (-c₀ * β) := by
  let eMin := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ k, D j k * N k)
  let NMax := Finset.univ.sup' Finset.univ_nonempty N
  let c₀ := ε * eMin / (4 * γ)
  have heMin : 0 < eMin := (Finset.lt_inf'_iff _).2 fun j _ ↦ hrow j
  have hNMax : 0 < NMax := lt_of_lt_of_le (hN 0) (Finset.le_sup' N (Finset.mem_univ 0))
  have hc₀ : 0 < c₀ := div_pos (mul_pos hε₀ heMin) (by positivity)
  refine ⟨hc₀, div_pos hNMax hc₀, fun β hβ alloc halloc j ↦ ?_⟩
  have hbox := exists_unique_finalSize_in_halfBox hN hD hrow hε₀ hε₁ hγ halloc hβ
  refine ⟨by linarith [(hbox.1 j).2], ?_⟩
  have hβ_pos : 0 < β := lt_of_lt_of_le (highBetaThreshold_pos hrow hγ hε₀) hβ
  have hs_low := half_eMin_le_row_sum_of_mem_halfBox hD (fun k ↦ (hbox.1 k).1) j
  have hexp1 : Real.exp (-(β / γ) * ∑ k, D j k * multiGroupFinalSizeVec N D β γ ε alloc k) ≤
      Real.exp (-ε * (β / γ) * ∑ k, D j k * multiGroupFinalSizeVec N D β γ ε alloc k) := by
    rw [Real.exp_le_exp]
    have hs_nn := le_trans (div_nonneg heMin.le two_pos.le) hs_low
    have := mul_le_mul_of_nonneg_right hε₁ (mul_nonneg (div_nonneg hβ_pos.le hγ.le) hs_nn)
    linarith
  have hexp2 : Real.exp (-ε * (β / γ) * ∑ k, D j k * multiGroupFinalSizeVec N D β γ ε alloc k) ≤
      Real.exp (-c₀ * β) * Real.exp (-c₀ * β) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have hmul := mul_le_mul_of_nonneg_left hs_low (mul_nonneg hε₀.le (div_nonneg hβ_pos.le hγ.le))
    have heq : -c₀ * β + -c₀ * β = -ε * (β / γ) * (eMin / 2) := by
      dsimp only [c₀]; have : γ ≠ 0 := hγ.ne'; field_simp; ring
    linarith
  have hNj_diff : N j - multiGroupFinalSizeVec N D β γ ε alloc j ≤
      N j * (Real.exp (-c₀ * β) * Real.exp (-c₀ * β)) := by
    have hbox2 := hbox.2
    rw [satisfiesFinalSizeEq_def] at hbox2
    rw [hbox2 j, finalSizeRHS_apply]
    calc
      (N j - alloc j) * Real.exp (-(β / γ) * ∑ k, D j k *
            multiGroupFinalSizeVec N D β γ ε alloc k) +
          alloc j * Real.exp (-ε * (β / γ) * ∑ k, D j k *
            multiGroupFinalSizeVec N D β γ ε alloc k)
          ≤ (N j - alloc j) * Real.exp (-ε * (β / γ) * ∑ k, D j k *
              multiGroupFinalSizeVec N D β γ ε alloc k) +
            alloc j * Real.exp (-ε * (β / γ) * ∑ k, D j k *
              multiGroupFinalSizeVec N D β γ ε alloc k) :=
        add_le_add (mul_le_mul_of_nonneg_left hexp1 (sub_nonneg.2 (halloc j).2)) le_rfl
      _ = N j * Real.exp (-ε * (β / γ) * ∑ k, D j k *
            multiGroupFinalSizeVec N D β γ ε alloc k) := by ring
      _ ≤ N j * (Real.exp (-c₀ * β) * Real.exp (-c₀ * β)) :=
        mul_le_mul_of_nonneg_left hexp2 (hN j).le
  have h1 : N j * (β * Real.exp (-c₀ * β)) ≤ NMax * (1 / c₀) :=
    mul_le_mul (Finset.le_sup' N (Finset.mem_univ j)) (mul_exp_neg_le_one_div hc₀)
      (mul_nonneg hβ_pos.le (Real.exp_pos _).le) hNMax.le
  calc
    β * (N j - multiGroupFinalSizeVec N D β γ ε alloc j)
        ≤ N j * (β * Real.exp (-c₀ * β)) * Real.exp (-c₀ * β) := by
      nlinarith [mul_le_mul_of_nonneg_left hNj_diff hβ_pos.le]
    _ ≤ (NMax / c₀) * Real.exp (-c₀ * β) := by
      rw [show NMax / c₀ = NMax * (1 / c₀) by ring]
      exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le

/-- Exact rescaled final size equation for $w_j(\beta) = \beta (N_j - z_j(\beta))$ with the
corrected sign $+\varepsilon \gamma^{-1} \sum_k D_{jk} w_k(\beta)$ in the vaccinated exponential
factor. -/
theorem finalSize_rescaled_eq {n : ℕ} {N e : Fin n → ℝ} {D : Matrix (Fin n) (Fin n) ℝ}
    {β γ ε : ℝ} {alloc z : Fin n → ℝ} (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (he : ∀ j, ∑ k, D j k * N k = e j)
    (hz : SatisfiesFinalSizeEq N D β γ ε alloc z) (j : Fin n) :
    let w : Fin n → ℝ := fun k ↦ β * (N k - z k)
    w j = β * (N j - alloc j) * Real.exp (-(β / γ) * e j) *
        Real.exp ((1 / γ) * ∑ k, D j k * w k) +
      β * alloc j * Real.exp (-ε * (β / γ) * e j) *
        Real.exp ((ε / γ) * ∑ k, D j k * w k) := by
  intro w
  have hsum : ∑ k, D j k * z k = e j - (1 / β) * ∑ k, D j k * w k := by
    calc
      ∑ k, D j k * z k = ∑ k, (D j k * N k - (1 / β) * (D j k * w k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_; dsimp only [w]; field_simp; ring
      _ = ∑ k, D j k * N k - ∑ k, (1 / β) * (D j k * w k) :=
        Finset.sum_sub_distrib (f := fun k ↦ D j k * N k) (g := fun k ↦ (1 / β) * (D j k * w k))
      _ = e j - (1 / β) * ∑ k, D j k * w k := by rw [he j, ← Finset.mul_sum]
  have hexp1 : -(β / γ) * ∑ k, D j k * z k =
      -(β / γ) * e j + (1 / γ) * ∑ k, D j k * w k := by rw [hsum]; field_simp; ring
  have hexp2 : -ε * (β / γ) * ∑ k, D j k * z k =
      -ε * (β / γ) * e j + (ε / γ) * ∑ k, D j k * w k := by rw [hsum]; field_simp; ring
  rw [satisfiesFinalSizeEq_def] at hz
  have hfz := hz j
  rw [finalSizeRHS_apply, hexp1, hexp2, Real.exp_add, Real.exp_add] at hfz
  dsimp only [w]; rw [hfz]; ring

/-- Exact unconditional lower bound: `twoTermSurvivor` is at most $1 - Z(\beta, \vec{v})$ for
all $\beta \ge \mathrm{highBetaThreshold}$, with constant $1$. -/
theorem twoTermSurvivor_le_one_sub_finalSize {n : ℕ} [NeZero n] {N e : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ} {alloc : Fin n → ℝ}
    (hN : ∀ j, 0 < N j) (hN_sum : ∑ j, N j = 1) (hD : ∀ j k, 0 ≤ D j k)
    (hrow : ∀ j, 0 < ∑ k, D j k * N k) (he : ∀ j, ∑ k, D j k * N k = e j)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hγ : 0 < γ)
    (halloc : ∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j)
    (hβ : highBetaThreshold N D γ ε ≤ β) :
    twoTermSurvivor N e ε β γ alloc ≤ 1 - multiGroupFinalSize N D β γ ε alloc := by
  have hbox := exists_unique_finalSize_in_halfBox hN hD hrow hε₀ hε₁ hγ halloc hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le (highBetaThreshold_pos hrow hγ hε₀) hβ
  have hsub : 1 - multiGroupFinalSize N D β γ ε alloc =
      ∑ j, (N j - multiGroupFinalSizeVec N D β γ ε alloc j) := by
    rw [multiGroupFinalSize_def, ← hN_sum, Finset.sum_sub_distrib]
  rw [hsub, twoTermSurvivor_apply]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hbox2 := hbox.2
  rw [satisfiesFinalSizeEq_def] at hbox2
  rw [hbox2 j, finalSizeRHS_apply]
  have hsum_le : ∑ k, D j k * multiGroupFinalSizeVec N D β γ ε alloc k ≤ e j := by
    rw [← he j]
    exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hbox.1 k).2.le (hD j k)
  have hr : 0 ≤ β / γ := div_nonneg hβ_pos.le hγ.le
  have hexp1 : Real.exp (-(β / γ) * e j) ≤
      Real.exp (-(β / γ) * ∑ k, D j k * multiGroupFinalSizeVec N D β γ ε alloc k) := by
    rw [Real.exp_le_exp]; have := mul_le_mul_of_nonneg_left hsum_le hr; linarith
  have hexp2 : Real.exp (-ε * (β / γ) * e j) ≤
      Real.exp (-ε * (β / γ) * ∑ k, D j k * multiGroupFinalSizeVec N D β γ ε alloc k) := by
    rw [Real.exp_le_exp]; have := mul_le_mul_of_nonneg_left hsum_le (mul_nonneg hε₀.le hr); linarith
  exact add_le_add (mul_le_mul_of_nonneg_left hexp1 (sub_nonneg.2 (halloc j).2))
    (mul_le_mul_of_nonneg_left hexp2 (halloc j).1)

/-- Strict positivity of $1 - Z(\beta, \vec{v})$ for $\beta \ge \mathrm{highBetaThreshold}$. -/
theorem one_sub_multiGroupFinalSize_pos {n : ℕ} [NeZero n] {N : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {β γ ε : ℝ} {alloc : Fin n → ℝ}
    (hN : ∀ j, 0 < N j) (hN_sum : ∑ j, N j = 1) (hD : ∀ j k, 0 ≤ D j k)
    (hrow : ∀ j, 0 < ∑ k, D j k * N k) (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hγ : 0 < γ)
    (halloc : ∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j)
    (hβ : highBetaThreshold N D γ ε ≤ β) :
    0 < 1 - multiGroupFinalSize N D β γ ε alloc := by
  have hbox := exists_unique_finalSize_in_halfBox hN hD hrow hε₀ hε₁ hγ halloc hβ
  have hsub : 1 - multiGroupFinalSize N D β γ ε alloc =
      ∑ j, (N j - multiGroupFinalSizeVec N D β γ ε alloc j) := by
    rw [multiGroupFinalSize_def, ← hN_sum, Finset.sum_sub_distrib]
  rw [hsub]
  exact Finset.sum_pos (fun j _ ↦ sub_pos.2 (hbox.1 j).2) Finset.univ_nonempty

/-- Uniform exponential two-term upper bound for $1 - Z(\beta, \vec{v})$ across all allocations
$0 \le \vec{v} \le N$. -/
theorem one_sub_finalSize_le_twoTermSurvivor_mul {n : ℕ} [NeZero n] {N e : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {γ ε : ℝ}
    (hN : ∀ j, 0 < N j) (hN_sum : ∑ j, N j = 1) (hD : ∀ j k, 0 ≤ D j k)
    (hrow : ∀ j, 0 < ∑ k, D j k * N k) (he : ∀ j, ∑ k, D j k * N k = e j)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hγ : 0 < γ) :
    ∃ c > 0, ∃ C > 0, ∃ β₀ ≥ highBetaThreshold N D γ ε,
      ∀ β ≥ β₀, ∀ alloc : Fin n → ℝ, (∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j) →
        1 - multiGroupFinalSize N D β γ ε alloc ≤
          (1 + C * Real.exp (-c * β)) * twoTermSurvivor N e ε β γ alloc := by
  obtain ⟨hc₀, hCw_pos, hdecay⟩ := finalSize_rescaled_decay hN hD hrow hε₀ hε₁ hγ
  let eMin := Finset.univ.inf' Finset.univ_nonempty (fun j ↦ ∑ k, D j k * N k)
  let NMax := Finset.univ.sup' Finset.univ_nonempty N
  let dMax := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ ∑ k, D j k)
  let c₀ := ε * eMin / (4 * γ)
  let Mδ := dMax * (NMax / c₀) / γ
  have hdMax : 0 ≤ dMax := le_trans (Finset.sum_nonneg fun k _ ↦ hD 0 k)
    (Finset.le_sup' (fun i ↦ ∑ k, D i k) (Finset.mem_univ 0))
  have hMδ_nn : 0 ≤ Mδ := div_nonneg (mul_nonneg hdMax hCw_pos.le) hγ.le
  let β₀ := max (highBetaThreshold N D γ ε) (Mδ / c₀)
  let C₁ := Real.exp 1 * Mδ + 1
  refine ⟨c₀, hc₀, C₁, by positivity, β₀, le_max_left _ _, fun β hβ alloc halloc ↦ ?_⟩
  have hβ_box : highBetaThreshold N D γ ε ≤ β := le_trans (le_max_left _ _) hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le (highBetaThreshold_pos hrow hγ hε₀) hβ_box
  have hbox := exists_unique_finalSize_in_halfBox hN hD hrow hε₀ hε₁ hγ halloc hβ_box
  have hMδ_exp : Mδ * Real.exp (-c₀ * β) ≤ 1 := by
    have h1 : Mδ ≤ c₀ * β := by
      have := (div_le_iff₀ hc₀).1 (le_trans (le_max_right _ _) hβ); rw [mul_comm]; exact this
    have h3 : Mδ ≤ Real.exp (c₀ * β) := le_trans h1 (by linarith [Real.add_one_le_exp (c₀ * β)])
    rw [show -c₀ * β = -(c₀ * β) by ring, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_one (Real.exp_pos _)).2 h3
  have hsub : 1 - multiGroupFinalSize N D β γ ε alloc =
      ∑ j, (N j - multiGroupFinalSizeVec N D β γ ε alloc j) := by
    rw [multiGroupFinalSize_def, ← hN_sum, Finset.sum_sub_distrib]
  rw [hsub, twoTermSurvivor_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let w : Fin n → ℝ := fun k ↦ β * (N k - multiGroupFinalSizeVec N D β γ ε alloc k)
  let δj : ℝ := (1 / γ) * ∑ k, D j k * w k
  have hw_bound := fun k ↦ hdecay β hβ_box alloc halloc k
  have hδj_nn : 0 ≤ δj := mul_nonneg (one_div_nonneg.2 hγ.le)
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hD j k) (mul_nonneg hβ_pos.le (hw_bound k).1.le))
  have hδj_le : δj ≤ Mδ * Real.exp (-c₀ * β) := by
    calc
      δj ≤ (1 / γ) * ∑ k, D j k * ((NMax / c₀) * Real.exp (-c₀ * β)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hw_bound k).2 (hD j k)) (one_div_nonneg.2 hγ.le)
      _ = (1 / γ) * ((∑ k, D j k) * ((NMax / c₀) * Real.exp (-c₀ * β))) := by rw [← Finset.sum_mul]
      _ ≤ (1 / γ) * (dMax * ((NMax / c₀) * Real.exp (-c₀ * β))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Finset.le_sup' (fun i ↦ ∑ k, D i k) (Finset.mem_univ j))
          (mul_nonneg hCw_pos.le (Real.exp_pos _).le)) (one_div_nonneg.2 hγ.le)
      _ = Mδ * Real.exp (-c₀ * β) := by dsimp only [Mδ]; ring
  have hexp_δj : Real.exp δj ≤ 1 + C₁ * Real.exp (-c₀ * β) := by
    have hmv := exp_sub_one_le_exp_one_mul hδj_nn (le_trans hδj_le hMδ_exp)
    have h1 := mul_le_mul_of_nonneg_left hδj_le (Real.exp_pos (1 : ℝ)).le
    have h2 : 0 ≤ Real.exp (-c₀ * β) := (Real.exp_pos _).le
    dsimp only [C₁]; linarith
  have hexp_εδj : Real.exp (ε * δj) ≤ 1 + C₁ * Real.exp (-c₀ * β) := le_trans
    (Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hε₁ hδj_nn])) hexp_δj
  have hres := finalSize_rescaled_eq hβ_pos.ne' hγ.ne' he hbox.2 j
  have hNj_eq : N j - multiGroupFinalSizeVec N D β γ ε alloc j =
      (N j - alloc j) * Real.exp (-(β / γ) * e j) * Real.exp δj +
        alloc j * Real.exp (-ε * (β / γ) * e j) * Real.exp (ε * δj) := by
    refine mul_left_cancel₀ hβ_pos.ne' ?_
    have hδ_eq : (1 / γ) * ∑ k, D j k * w k = δj := rfl
    have hεδ_eq : (ε / γ) * ∑ k, D j k * w k = ε * δj := by dsimp only [δj]; ring
    dsimp only at hres
    rw [hδ_eq, hεδ_eq] at hres
    change w j = β * ((N j - alloc j) * Real.exp (-(β / γ) * e j) * Real.exp δj +
      alloc j * Real.exp (-ε * (β / γ) * e j) * Real.exp (ε * δj))
    linarith
  rw [hNj_eq]
  have h1 : (N j - alloc j) * Real.exp (-(β / γ) * e j) * Real.exp δj ≤
      (N j - alloc j) * Real.exp (-(β / γ) * e j) * (1 + C₁ * Real.exp (-c₀ * β)) :=
    mul_le_mul_of_nonneg_left hexp_δj
      (mul_nonneg (sub_nonneg.2 (halloc j).2) (Real.exp_pos _).le)
  have h2 : alloc j * Real.exp (-ε * (β / γ) * e j) * Real.exp (ε * δj) ≤
      alloc j * Real.exp (-ε * (β / γ) * e j) * (1 + C₁ * Real.exp (-c₀ * β)) :=
    mul_le_mul_of_nonneg_left hexp_εδj (mul_nonneg (halloc j).1 (Real.exp_pos _).le)
  calc
    (N j - alloc j) * Real.exp (-(β / γ) * e j) * Real.exp δj +
        alloc j * Real.exp (-ε * (β / γ) * e j) * Real.exp (ε * δj)
        ≤ (N j - alloc j) * Real.exp (-(β / γ) * e j) * (1 + C₁ * Real.exp (-c₀ * β)) +
          alloc j * Real.exp (-ε * (β / γ) * e j) * (1 + C₁ * Real.exp (-c₀ * β)) :=
      add_le_add h1 h2
    _ = (1 + C₁ * Real.exp (-c₀ * β)) *
          ((N j - alloc j) * Real.exp (-(β / γ) * e j) +
            alloc j * Real.exp (-ε * (β / γ) * e j)) := by ring

/-- Uniform ratio form of the two-term asymptotic: uniformly in $0 \le \vec{v} \le N$,
$0 \le (1 - Z(\beta, \vec{v})) / \mathrm{twoTermSurvivor} - 1 \le C e^{-c\beta}$. -/
theorem twoTermSurvivor_ratio_bound {n : ℕ} [NeZero n] {N e : Fin n → ℝ}
    {D : Matrix (Fin n) (Fin n) ℝ} {γ ε : ℝ}
    (hN : ∀ j, 0 < N j) (hN_sum : ∑ j, N j = 1) (hD : ∀ j k, 0 ≤ D j k)
    (hrow : ∀ j, 0 < ∑ k, D j k * N k) (he : ∀ j, ∑ k, D j k * N k = e j)
    (hε₀ : 0 < ε) (hε₁ : ε ≤ 1) (hγ : 0 < γ) :
    ∃ c > 0, ∃ C > 0, ∃ β₀ ≥ highBetaThreshold N D γ ε,
      ∀ β ≥ β₀, ∀ alloc : Fin n → ℝ, (∀ j, 0 ≤ alloc j ∧ alloc j ≤ N j) →
        0 ≤ (1 - multiGroupFinalSize N D β γ ε alloc) / twoTermSurvivor N e ε β γ alloc - 1 ∧
        |(1 - multiGroupFinalSize N D β γ ε alloc) / twoTermSurvivor N e ε β γ alloc - 1| ≤
          C * Real.exp (-c * β) := by
  obtain ⟨c, hc, C, hC, β₀, hβ₀, hup⟩ :=
    one_sub_finalSize_le_twoTermSurvivor_mul hN hN_sum hD hrow he hε₀ hε₁ hγ
  refine ⟨c, hc, C, hC, β₀, hβ₀, fun β hβ alloc halloc ↦ ?_⟩
  have hpos := twoTermSurvivor_pos (e := e) (ε := ε) (β := β) (γ := γ) hN halloc
  have hlow := twoTermSurvivor_le_one_sub_finalSize hN hN_sum hD hrow he hε₀ hε₁ hγ halloc
    (le_trans hβ₀ hβ)
  have hdiff_nn : 0 ≤ (1 - multiGroupFinalSize N D β γ ε alloc) /
      twoTermSurvivor N e ε β γ alloc - 1 := by linarith [(one_le_div hpos).2 hlow]
  refine ⟨hdiff_nn, ?_⟩
  rw [abs_of_nonneg hdiff_nn]
  have hle1 : (1 - multiGroupFinalSize N D β γ ε alloc) / twoTermSurvivor N e ε β γ alloc ≤
      1 + C * Real.exp (-c * β) := (div_le_iff₀ hpos).2 (by linarith [hup β hβ alloc halloc])
  linarith

end Papers.arxiv_2202_03909
