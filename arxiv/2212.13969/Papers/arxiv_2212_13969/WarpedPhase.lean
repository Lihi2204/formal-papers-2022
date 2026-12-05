module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jin, Nana Liu, Yue Yu, "Quantum
   simulation of partial differential equations via Schrodingerisation", arXiv:2212.13969,
   https://arxiv.org/abs/2212.13969, DOI: https://doi.org/10.1103/PhysRevLett.133.230602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Fourier
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2212_13969.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Warped Phase Transformation and Continuous/Discrete Schrödingerisation

This module formalizes the core mathematical engine of Shi Jin, Nana Liu, and Yue Yu,
*"Quantum simulation of partial differential equations via Schrödingerisation"*
(`arXiv:2212.13969`, Sections 2, 3, 5, and Appendices A–B):

## Main results

* `Papers.arxiv_2212_13969.exp_neg_I_smul_mem_unitaryGroup`,
  `Papers.arxiv_2212_13969.schrodinger_ode_solution`: unitary time evolution solving
  `i d𝐮/dt = 𝐇 𝐮` (`eq:schrode1`, `main.tex:118-120`).
* `Papers.arxiv_2212_13969.opNorm_exp_le_of_re_inner_le`,
  `Papers.arxiv_2212_13969.opNorm_exp_lowerHalfPlane_le_one`,
  `Papers.arxiv_2212_13969.opNorm_exp_upperHalfPlane_le`,
  `Papers.arxiv_2212_13969.opNorm_exp_neg_I_sub_le`: Lumer–Phillips dissipation and Duhamel
  perturbation bounds for matrix exponentials.
* `Papers.arxiv_2212_13969.warpedPhase_integral_recovery`,
  `Papers.arxiv_2212_13969.warpedPhase_pointwise_recovery`,
  `Papers.arxiv_2212_13969.warpedPhase_heat_pde`,
  `Papers.arxiv_2212_13969.warpedPhase_convection_solution`,
  `Papers.arxiv_2212_13969.warpedPhase_fourier_schrodinger`: warped phase PDE, spatial Fourier
  convection, and recovery identities (Section 3 and Appendix A, `main.tex:144-153, 225-256`).
* `Papers.arxiv_2212_13969.schrodingerisation_exact_recovery_matrix`: master exact
  Schrödingerisation Fourier-inversion identity
  `(1 / π) ∫ exp(-i η p) / (1 + η²) exp(-i t (η H + H̄)) dη = e^{-p} exp(-t A)` for ALL
  `A = H + i H̄` with `H ⪰ 0` (without requiring `H` and `H̄` to commute!) and all `t ≥ 0, p ≥ 0`
  (Section 5, `main.tex:193-207`).
* `Papers.arxiv_2212_13969.schrodingerisation_left_decay_bound`: exponential decay of the
  Schrödingerisation kernel for `p < 0`.
* `Papers.arxiv_2212_13969.discrete_schrodingerisation_norm_eq`,
  `Papers.arxiv_2212_13969.projection_factorization_prodState`,
  `Papers.arxiv_2212_13969.expAbs_norm_ratio_bounds`: exact discrete norm preservation,
  projection factorization, and `‖e^{-|p|}‖ / ‖e^{-p}‖_{p≥0} ∈ [1, √2]` (Appendix B,
  `main.tex:266-275`).
* `Papers.arxiv_2212_13969.counterexample_non_posSemidef_warped_recovery`: formalization-notes
  counterexample documenting the necessity of positive semidefiniteness `H ⪰ 0` for `p > 0`
  projection recovery.
-/

public section

namespace Papers.arxiv_2212_13969

open Matrix MeasureTheory Complex Set Filter Topology Cslib.Quantum
open scoped Kronecker Real InnerProductSpace Laplacian ComplexOrder

/-! ### Unitary and dissipative matrix exponential ODEs (Sections 2 & 5) -/

/-- Helper: `Matrix.toEuclideanCLM` commutes with `NormedSpace.exp`. -/
private theorem toEuclideanCLM_exp {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp A) =
      NormedSpace.exp (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A) := by
  let f := (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm.toAlgEquiv.toRingHom
  have hcont : Continuous f :=
    (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm.toAlgEquiv.toLinearMap
      |>.continuous_of_finiteDimensional
  have hmap : f (NormedSpace.exp (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A)) =
      NormedSpace.exp (f (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A)) := by
    rw [NormedSpace.exp_eq_tsum ℂ, NormedSpace.exp_eq_tsum ℂ]
    have hsum := NormedSpace.expSeries_summable' (𝕂 := ℂ)
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A)
    refine (hsum.hasSum.map f hcont).tsum_eq.symm.trans ?_
    dsimp only [Function.comp_def]
    simp_rw [map_inv_natCast_smul f ℂ ℂ, map_pow]
  have h1 : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)).symm
      (NormedSpace.exp (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A)) = NormedSpace.exp A := by
    simpa [f] using hmap
  simpa using congrArg (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)) h1.symm

/-- For a Hermitian matrix `H` and real time `t`, `exp(-i t H)` is unitary. -/
theorem exp_neg_I_smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (t : ℝ) :
    NormedSpace.exp ((-Complex.I * (t : ℂ)) • H) ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  set X : Matrix n n ℂ := (-Complex.I * (t : ℂ)) • H
  have hX : Xᴴ = -X := by
    simp only [X, conjTranspose_smul, hH.eq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, star_mul', star_neg,
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hcomm : Commute X (-X) := Commute.neg_right (Commute.refl X)
  change NormedSpace.exp X * (NormedSpace.exp X)ᴴ = 1
  rw [← Matrix.exp_conjTranspose, hX, ← Matrix.exp_add_of_commute X (-X) hcomm, add_neg_cancel,
    NormedSpace.exp_zero]

/-- Operator-norm derivative of the matrix exponential `t ↦ exp(t • M)` on `Matrix n n ℂ`. -/
theorem hasDerivAt_toEuclideanCLM_exp_smul {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
        (NormedSpace.exp ((s : ℂ) • M)))
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
        (M * NormedSpace.exp ((t : ℂ) • M))) t := by
  have hmap : ∀ s : ℝ, Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (NormedSpace.exp ((s : ℂ) • M)) =
      NormedSpace.exp (s • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M) := by
    intro s
    rw [toEuclideanCLM_exp]
    congr 1
    ext v i
    simp [Matrix.smul_mulVec]
  simp_rw [hmap]
  have hd := hasDerivAt_exp_smul_const' (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M) t
  have hrhs : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (M * NormedSpace.exp ((t : ℂ) • M)) =
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M *
        NormedSpace.exp (t • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M) := by
    rw [map_mul, hmap t]
  rw [hrhs]
  exact hd

/-- Vector-valued ODE derivative: `d/dt (exp(t M) u₀) = M (exp(t M) u₀)`. -/
theorem hasDerivAt_exp_smul_euclidean {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
        (NormedSpace.exp ((s : ℂ) • M)) u₀)
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (NormedSpace.exp ((t : ℂ) • M)) u₀)) t := by
  let heval : (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) →L[ℝ] EuclideanSpace ℂ n :=
    (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ n) u₀).restrictScalars ℝ
  have hd := heval.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_toEuclideanCLM_exp_smul M t)
  simpa [heval, Function.comp_def, map_mul, ContinuousLinearMap.mul_def] using hd

/-- **Section 2 (`eq:schrode1`, `main.tex:118-120`)**: For any Hermitian matrix `H`, the vector
`u(t) = exp(-i t H) u₀` solves the Schrödinger ODE `i d/dt u(t) = H u(t)` and preserves the
Euclidean `ℓ₂` norm `‖u(t)‖ = ‖u₀‖`. -/
theorem schrodinger_ode_solution {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (u₀ : EuclideanSpace ℂ n) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (s : ℂ)) • H)) u₀)
      ((-Complex.I) • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) u₀)) t ∧
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)) u₀‖ = ‖u₀‖ := by
  have hsmul : ∀ s : ℝ, (-Complex.I * (s : ℂ)) • H = (s : ℂ) • ((-Complex.I) • H) := by
    intro s
    rw [smul_smul, mul_comm]
  constructor
  · simp_rw [hsmul]
    have hd := hasDerivAt_exp_smul_euclidean ((-Complex.I) • H) u₀ t
    simpa [map_smul] using hd
  · exact norm_toEuclideanCLM_of_mem_unitaryGroup (exp_neg_I_smul_mem_unitaryGroup hH t) u₀

/-- **Section 5 (`main.tex:195`)**: `u(t) = exp(-t A) u₀` solves `d/dt u(t) = -A u(t)`. -/
theorem general_linear_ode_solution {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (u₀ : EuclideanSpace ℂ n) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
        (NormedSpace.exp ((-(s : ℂ)) • A)) u₀)
      (-Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (NormedSpace.exp ((-(t : ℂ)) • A)) u₀)) t := by
  have hsmul : ∀ s : ℝ, (-(s : ℂ)) • A = (s : ℂ) • (-A) := by
    intro s
    simp [smul_neg, neg_smul]
  simp_rw [hsmul]
  simpa [map_neg] using hasDerivAt_exp_smul_euclidean (-A) u₀ t

/-- **Lumer–Phillips energy bound**: if `Re ⟨v, M v⟩ ≤ μ ‖v‖²` for every `v`, then for every
`t ≥ 0`, `‖exp(t M)‖_op ≤ e^{μ t}`. -/
theorem opNorm_exp_le_of_re_inner_le {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℂ} {μ : ℝ}
    (hM : ∀ v : EuclideanSpace ℂ n,
      (inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M v)).re ≤ μ * ‖v‖ ^ 2)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp ((t : ℂ) • M))‖ ≤
      Real.exp (μ * t) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le ?_
  intro v
  let y : ℝ → EuclideanSpace ℂ n :=
    fun s ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp ((s : ℂ) • M)) v
  let f : ℝ → ℝ := fun s ↦ Real.exp (-2 * μ * s) * ‖y s‖ ^ 2
  have hderiv_norm : ∀ s : ℝ,
      HasDerivAt (fun r ↦ ‖y r‖ ^ 2)
        (2 * (inner ℂ (y s) (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M (y s))).re) s := by
    intro s
    have hy : HasDerivAt y (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M (y s)) s :=
      hasDerivAt_exp_smul_euclidean M v s
    have hinner : HasDerivAt (fun r ↦ ‖y r‖ ^ 2)
        (2 * inner ℝ (y s) (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M (y s))) s := by
      have h := hy.inner ℝ hy
      have hsq : (fun r ↦ inner ℝ (y r) (y r)) = fun r ↦ ‖y r‖ ^ 2 := by
        ext r
        exact real_inner_self_eq_norm_sq (y r)
      rw [hsq] at h
      simpa [real_inner_comm, two_mul] using h
    convert hinner using 2
    simp [PiLp.inner_apply, Complex.re_sum, Complex.inner, Complex.mul_re, mul_comm]
  have hderiv_f : ∀ s : ℝ,
      HasDerivAt f (Real.exp (-2 * μ * s) *
        (2 * (inner ℂ (y s) (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) M (y s))).re -
          2 * μ * ‖y s‖ ^ 2)) s := by
    intro s
    have hexp : HasDerivAt (fun r ↦ Real.exp (-2 * μ * r))
        (Real.exp (-2 * μ * s) * (-2 * μ)) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ (-2 * μ) * r) (-2 * μ) s := by
        simpa using (hasDerivAt_id s).const_mul (-2 * μ)
      exact h1.exp
    have hmul := hexp.mul (hderiv_norm s)
    convert hmul using 1
    ring
  have hanti : Antitone f := by
    refine antitone_of_deriv_nonpos (fun s ↦ (hderiv_f s).differentiableAt) ?_
    intro s
    rw [(hderiv_f s).deriv]
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    linarith [hM (y s)]
  have hft : f t ≤ f 0 := hanti ht
  have hf0 : f 0 = ‖v‖ ^ 2 := by
    simp [f, y, NormedSpace.exp_zero]
  rw [hf0] at hft
  have hsq : ‖y t‖ ^ 2 ≤ (Real.exp (μ * t) * ‖v‖) ^ 2 := by
    have hpos : 0 < Real.exp (2 * μ * t) := Real.exp_pos _
    have hmul : Real.exp (2 * μ * t) * f t ≤ Real.exp (2 * μ * t) * ‖v‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hft hpos.le
    have hcancel : Real.exp (2 * μ * t) * f t = ‖y t‖ ^ 2 := by
      simp only [f, ← mul_assoc, ← Real.exp_add]
      have h0 : 2 * μ * t + -2 * μ * t = 0 := by ring
      rw [h0, Real.exp_zero, one_mul]
    rw [hcancel] at hmul
    have hexp2 : Real.exp (2 * μ * t) = Real.exp (μ * t) ^ 2 := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    rw [hexp2, ← mul_pow] at hmul
    exact hmul
  have hnonneg : 0 ≤ Real.exp (μ * t) * ‖v‖ := mul_nonneg (Real.exp_pos _).le (norm_nonneg v)
  nlinarith [norm_nonneg (y t)]

/-- Helper: complex inner product `⟨v, A v⟩` equals `star v ⬝ᵥ A v`. -/
private theorem re_inner_toEuclideanCLM_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (v : EuclideanSpace ℂ n) :
    inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) A v) =
      star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm]

/-- For Hermitian `H`, `⟨v, H v⟩` is purely real (`Im ⟨v, H v⟩ = 0`). -/
theorem im_inner_toEuclideanCLM_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (v : EuclideanSpace ℂ n) :
    (inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H v)).im = 0 := by
  have hstar : star (inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H v)) =
      inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H v) := by
    rw [re_inner_toEuclideanCLM_eq]
    simp only [dotProduct, mulVec, star_sum, star_mul', Pi.star_apply, star_star, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : star (H j i) = H i j := by
      have := congrFun (congrFun hH.eq i) j
      simpa [conjTranspose_apply] using this
    rw [hij]
    ring
  have hconj := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at hconj
  linarith

/-- For positive semidefinite `H` and Hermitian `Hbar`, `‖exp(-i t (z H + Hbar))‖_op ≤ 1`
throughout the closed lower half-plane `Im z ≤ 0` for all `t ≥ 0`. -/
theorem opNorm_exp_lowerHalfPlane_le_one {n : Type*} [Fintype n] [DecidableEq n]
    {H Hbar : Matrix n n ℂ} (hH : H.PosSemidef) (hHbar : Hbar.IsHermitian)
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : z.im ≤ 0) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • (z • H + Hbar)))‖ ≤ 1 := by
  have hrew : (-Complex.I * (t : ℂ)) • (z • H + Hbar) =
      (t : ℂ) • ((-Complex.I) • (z • H + Hbar)) := by
    rw [smul_smul, mul_comm]
  rw [hrew]
  have hbound := opNorm_exp_le_of_re_inner_le (M := (-Complex.I) • (z • H + Hbar)) (μ := 0) ?_ ht
  · simpa using hbound
  · intro v
    simp only [map_smul, map_add, smul_apply, add_apply,
      inner_smul_right, inner_add_right, zero_mul]
    have hH_im : (inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H v)).im = 0 :=
      im_inner_toEuclideanCLM_eq_zero hH.isHermitian v
    have hHbar_im : (inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Hbar v)).im = 0 :=
      im_inner_toEuclideanCLM_eq_zero hHbar v
    have hH_re : 0 ≤ (inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H v)).re := by
      rw [re_inner_toEuclideanCLM_eq]
      exact hH.re_dotProduct_nonneg v.ofLp
    simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.add_im, Complex.mul_im, hH_im, hHbar_im,
      mul_zero, add_zero, neg_mul, one_mul, zero_add]
    linarith [mul_nonpos_of_nonpos_of_nonneg hz hH_re]

/-- For positive semidefinite `H` and Hermitian `Hbar`, `‖exp(-i t (z H + Hbar))‖_op ≤
exp(Im z · t · ‖H‖_op)` in the closed upper half-plane `0 ≤ Im z` for all `t ≥ 0`. -/
theorem opNorm_exp_upperHalfPlane_le {n : Type*} [Fintype n] [DecidableEq n]
    {H Hbar : Matrix n n ℂ} (hH : H.PosSemidef) (hHbar : Hbar.IsHermitian)
    {t : ℝ} (ht : 0 ≤ t) {z : ℂ} (hz : 0 ≤ z.im) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • (z • H + Hbar)))‖ ≤
      Real.exp (z.im * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖ * t) := by
  have hrew : (-Complex.I * (t : ℂ)) • (z • H + Hbar) =
      (t : ℂ) • ((-Complex.I) • (z • H + Hbar)) := by
    rw [smul_smul, mul_comm]
  rw [hrew]
  refine opNorm_exp_le_of_re_inner_le (M := (-Complex.I) • (z • H + Hbar))
    (μ := z.im * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖) ?_ ht
  intro v
  simp only [map_smul, map_add, smul_apply, add_apply,
    inner_smul_right, inner_add_right]
  have hH_im : (inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H v)).im = 0 :=
    im_inner_toEuclideanCLM_eq_zero hH.isHermitian v
  have hHbar_im : (inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Hbar v)).im = 0 :=
    im_inner_toEuclideanCLM_eq_zero hHbar v
  simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.add_im, Complex.mul_im, hH_im, hHbar_im,
    mul_zero, add_zero, neg_mul, one_mul, zero_add]
  have hcs : (inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H v)).re ≤
      ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖ * ‖v‖ ^ 2 := by
    calc
      (inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H v)).re
          ≤ ‖inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H v)‖ :=
            Complex.re_le_norm _
      _ ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)
      _ = ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖ * ‖v‖ ^ 2 := by ring
  have hmul : z.im * (inner ℂ v (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H v)).re ≤
      z.im * (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖ * ‖v‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hcs hz
  linarith

/-- For positive semidefinite `H` and `t ≥ 0`, `exp(-t (H + i Hbar))` is a contraction:
`‖exp(-t A)‖_op ≤ 1`. -/
theorem opNorm_exp_neg_le_one_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hH : (hermitianPart A).PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp ((-(t : ℂ)) • A))‖ ≤ 1 := by
  have hA : (-(t : ℂ)) • A =
      (-Complex.I * (t : ℂ)) • ((-Complex.I) • hermitianPart A + skewHermitianPart A) := by
    conv_lhs => rw [hermitianDecomposition_eq A]
    rw [smul_add, smul_add, smul_smul, smul_smul]
    congr 1
    · congr 1
      ring_nf
      rw [Complex.I_sq]
      ring
    · congr 1
      ring
  rw [hA]
  exact opNorm_exp_lowerHalfPlane_le_one hH (skewHermitianPart_isHermitian A) ht (by simp)

/-- **Duhamel perturbation inequality**: for Hermitian matrices `H₁, H₂` and `t ≥ 0`,
`‖exp(-i t H₁) - exp(-i t H₂)‖_op ≤ t * ‖H₁ - H₂‖_op`. -/
theorem opNorm_exp_neg_I_sub_le {n : Type*} [Fintype n] [DecidableEq n]
    {H₁ H₂ : Matrix n n ℂ} (h₁ : H₁.IsHermitian) (h₂ : H₂.IsHermitian)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₁) -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₂))‖ ≤
      t * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H₁ - H₂)‖ := by
  let U₁ : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
    fun s ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (NormedSpace.exp ((-Complex.I * (s : ℂ)) • H₁))
  let U₂ : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
    fun s ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (NormedSpace.exp ((Complex.I * (s : ℂ)) • H₂))
  let g : ℝ → EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n := fun s ↦ (U₂ s).comp (U₁ s)
  have hU₁_norm : ∀ s : ℝ, ‖U₁ s‖ ≤ 1 := fun s ↦
    opNorm_toEuclideanCLM_le_one_of_mem_unitaryGroup (exp_neg_I_smul_mem_unitaryGroup h₁ s)
  have hU₂_norm : ∀ s : ℝ, ‖U₂ s‖ ≤ 1 := fun s ↦ by
    have hrew : (Complex.I * (s : ℂ)) • H₂ = (-Complex.I * ((-s : ℝ) : ℂ)) • H₂ := by
      congr 1; push_cast; ring
    simpa [U₂, hrew] using
      opNorm_toEuclideanCLM_le_one_of_mem_unitaryGroup (exp_neg_I_smul_mem_unitaryGroup h₂ (-s))
  have hderiv : ∀ s : ℝ, HasDerivAt g
      ((U₂ s).comp ((Complex.I • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H₂ - H₁)).comp (U₁ s)))
      s := by
    intro s
    have hd1 : HasDerivAt U₁
        (((-Complex.I) • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H₁).comp (U₁ s)) s := by
      have hsm : ∀ r : ℝ, (-Complex.I * (r : ℂ)) • H₁ = (r : ℂ) • ((-Complex.I) • H₁) := by
        intro r; rw [smul_smul, mul_comm]
      have hd := hasDerivAt_toEuclideanCLM_exp_smul ((-Complex.I) • H₁) s
      simp_rw [← hsm] at hd
      simpa [U₁, map_mul, map_smul, ContinuousLinearMap.mul_def] using hd
    have hd2 : HasDerivAt U₂
        ((U₂ s).comp (Complex.I • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H₂)) s := by
      have hU₂_eq : U₂ = fun r : ℝ ↦
          NormedSpace.exp (r • (Complex.I • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H₂)) := by
        funext r
        simp only [U₂, toEuclideanCLM_exp]
        congr 1
        ext w j
        simp [Complex.real_smul]
        ring
      rw [hU₂_eq]
      simpa [ContinuousLinearMap.mul_def] using
        hasDerivAt_exp_smul_const (Complex.I • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H₂) s
    have hcomp := hd2.mul hd1
    convert hcomp using 1
    ext v i
    simp [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, sub_eq_add_neg]
  have hbound_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ‖(U₂ s).comp ((Complex.I • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H₂ - H₁)).comp (U₁ s))‖ ≤
        ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H₁ - H₂)‖ := by
    intro s _
    have hsub_norm : ‖Complex.I • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H₂ - H₁)‖ =
        ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H₁ - H₂)‖ := by
      rw [norm_smul, Complex.norm_I, one_mul, ← neg_sub H₁ H₂, map_neg, norm_neg]
    calc
      ‖(U₂ s).comp ((Complex.I • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H₂ - H₁)).comp (U₁ s))‖
          ≤ ‖U₂ s‖ * ‖(Complex.I • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H₂ - H₁)).comp (U₁ s)‖
            := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖Complex.I • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H₂ - H₁)‖ * ‖U₁ s‖) := by
            gcongr
            · exact hU₂_norm s
            · exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * (‖Complex.I • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H₂ - H₁)‖ * 1) := by
            gcongr
            exact hU₁_norm s
      _ = ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H₁ - H₂)‖ := by rw [hsub_norm]; ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) hbound_deriv (convex_Icc 0 t)
    (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  have hg0 : g 0 = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ n) := by
    ext v i
    simp [g, U₁, U₂, NormedSpace.exp_zero]
  have hunit : Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₁) -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₂)) =
      (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₂))).comp (g t - g 0) := by
    rw [hg0, map_sub]
    ext v i
    have hmul : NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₂) *
        NormedSpace.exp ((Complex.I * (t : ℂ)) • H₂) = 1 := by
      have hcomm : Commute ((-Complex.I * (t : ℂ)) • H₂) ((Complex.I * (t : ℂ)) • H₂) := by
        simp [Commute, SemiconjBy]
      rw [← Matrix.exp_add_of_commute ((-Complex.I * (t : ℂ)) • H₂) ((Complex.I * (t : ℂ)) • H₂)
        hcomm]
      have h0 : (-Complex.I * (t : ℂ)) • H₂ + (Complex.I * (t : ℂ)) • H₂ = 0 := by
        rw [← add_smul]
        simp
      rw [h0, NormedSpace.exp_zero]
    have hcancel : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₂))).comp (U₂ t) =
        ContinuousLinearMap.id ℂ (EuclideanSpace ℂ n) := by
      change Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₂)) * U₂ t = 1
      rw [← map_mul, hmul, map_one]
    simp only [g, U₁, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_sub]
    have hcomp1 : (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₂)))
        ((U₂ t) ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₁))) v)) =
        (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₁))) v := by
      have := congrArg (fun T ↦ T ((Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₁))) v)) hcancel
      simpa [ContinuousLinearMap.comp_apply] using this
    rw [hcomp1]
  rw [Real.norm_of_nonneg (sub_nonneg.mpr ht)] at hmvt
  rw [hunit]
  calc
    ‖(Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₂))).comp (g t - g 0)‖
        ≤ ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
            (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H₂))‖ * ‖g t - g 0‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H₁ - H₂)‖ * (t - 0)) := by
          refine mul_le_mul
            (opNorm_toEuclideanCLM_le_one_of_mem_unitaryGroup
              (exp_neg_I_smul_mem_unitaryGroup h₂ t))
            hmvt (norm_nonneg _) zero_le_one
    _ = t * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (H₁ - H₂)‖ := by ring

/-! ### Warped phase transformation PDE and recovery identities (Section 3 & Appendix A) -/

/-- **Integral recovery (, `main.tex:148, 233`)**:
`∫_0^∞ w(t, x, p) dp = u(t, x)`. -/
theorem warpedPhase_integral_recovery {α : Type*} (u : ℝ → α → ℂ) (t : ℝ) (x : α) :
    (∫ p in Set.Ioi (0 : ℝ), warpedPhase u t x p) = u t x := by
  simp_rw [warpedPhase_apply]
  rw [integral_mul_const]
  have hint : (∫ p in Set.Ioi (0 : ℝ), (Real.exp (-p) : ℂ)) =
      ((∫ p in Set.Ioi (0 : ℝ), Real.exp (-p) : ℝ) : ℂ) :=
    Complex.ofRealCLM.integral_comp_comm (integrableOn_exp_neg_Ioi 0)
  rw [hint, integral_exp_neg_Ioi_zero]
  simp

/-- **Indicator integral recovery (`main.tex:148, 233`)**:
`∫_{-∞}^∞ χ_{[0,∞)}(p) w(t, x, p) dp = u(t, x)`. -/
theorem warpedPhase_indicator_integral_recovery {α : Type*} (u : ℝ → α → ℂ) (t : ℝ) (x : α) :
    (∫ p : ℝ, (Set.Ici (0 : ℝ)).indicator (warpedPhase u t x) p) = u t x := by
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  exact warpedPhase_integral_recovery u t x

/-- **Pointwise recovery (, `main.tex:149, 237`)**:
`e^{p_*} w(t, x, p_*) = u(t, x)` for every `p_* ∈ ℝ`. -/
theorem warpedPhase_pointwise_recovery {α : Type*} (u : ℝ → α → ℂ) (t : ℝ) (x : α) (pStar : ℝ) :
    (Real.exp pStar : ℂ) * warpedPhase u t x pStar = u t x := by
  rw [warpedPhase_apply, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  simp

/-- **Section 3 (`main.tex:149`) and Appendix A (`main.tex:244`)**: For any linear spatial operator
`H_op`, if `u` solves `∂_t u = -H_op u`, then `w(t, x, p) = e^{-p} u(t, x)` satisfies
`∂_t w - H_op (∂_p w) = 0`. -/
theorem warpedPhase_linear_pde {α : Type*}
    (H_op : (α → ℂ) →ₗ[ℂ] (α → ℂ)) (u : ℝ → α → ℂ) (t : ℝ) (x : α) (p : ℝ)
    (hu : HasDerivAt (fun s ↦ u s x) (-H_op (u t) x) t) :
    HasDerivAt (fun s ↦ warpedPhase u s x p)
      (H_op (fun y ↦ deriv (fun q ↦ warpedPhase u t y q) p) x) t := by
  have hp : (fun y ↦ deriv (fun q ↦ warpedPhase u t y q) p) =
      (-(Real.exp (-p) : ℂ)) • u t := by
    ext y
    have hd : HasDerivAt (fun q : ℝ ↦ (Real.exp (-q) : ℂ) * u t y)
        ((-(Real.exp (-p) : ℂ)) * u t y) p := by
      have h1 : HasDerivAt (fun q : ℝ ↦ Real.exp (-q)) (-Real.exp (-p)) p := by
        simpa using (hasDerivAt_neg p).exp
      have h2 : HasDerivAt (fun q : ℝ ↦ (Real.exp (-q) : ℂ)) ((-(Real.exp (-p)) : ℝ) : ℂ) p :=
        h1.ofReal_comp
      simpa using h2.mul_const (u t y)
    simp_rw [warpedPhase_apply]
    simpa [Pi.smul_apply, smul_eq_mul] using hd.deriv
  rw [hp, map_smul, Pi.smul_apply, smul_eq_mul]
  have hdt := hu.const_mul (Real.exp (-p) : ℂ)
  simp_rw [warpedPhase_apply]
  simpa [mul_neg, neg_mul] using hdt

/-- **Heat equation with potential (`main.tex:139, 149, 244`)**: Specialization of
`warpedPhase_linear_pde` to the genuine Euclidean Schrödinger Hamiltonian
`H u = -Δ u + V u` on `EuclideanSpace ℝ (Fin d)`. -/
theorem warpedPhase_heat_pde {d : ℕ} (V : EuclideanSpace ℝ (Fin d) → ℂ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℂ) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) (p : ℝ)
    (hu : HasDerivAt (fun s ↦ u s x) (Δ (u t) x - V x * u t x) t)
    (hdiff : DifferentiableAt ℝ (fderiv ℝ (u t)) x) :
    HasDerivAt (fun s ↦ warpedPhase u s x p)
      (-(Δ (fun y ↦ deriv (fun q ↦ warpedPhase u t y q) p) x -
        V x * deriv (fun q ↦ warpedPhase u t x q) p)) t := by
  have hp : ∀ y, deriv (fun q ↦ warpedPhase u t y q) p = -(Real.exp (-p) : ℂ) * u t y := by
    intro y
    have h1 : HasDerivAt (fun q : ℝ ↦ Real.exp (-q)) (-Real.exp (-p)) p := by
      simpa using (hasDerivAt_neg p).exp
    have h2 : HasDerivAt (fun q : ℝ ↦ (Real.exp (-q) : ℂ)) ((-(Real.exp (-p)) : ℝ) : ℂ) p :=
      h1.ofReal_comp
    simp_rw [warpedPhase_apply]
    simpa using (h2.mul_const (u t y)).deriv
  have hfun : (fun y ↦ deriv (fun q ↦ warpedPhase u t y q) p) =
      fun y ↦ (-(Real.exp (-p) : ℝ)) • u t y := by
    ext y
    rw [hp y]
    simp [Complex.real_smul]
  have hlap : Δ (fun y ↦ (-(Real.exp (-p) : ℝ)) • u t y) x =
      (-(Real.exp (-p) : ℝ)) • Δ (u t) x := by
    rw [TauCeti.laplacian_eq_traceL, TauCeti.laplacian_eq_traceL]
    have hfd1 : fderiv ℝ (fun y ↦ (-(Real.exp (-p) : ℝ)) • u t y) =
        fun y ↦ (-(Real.exp (-p) : ℝ)) • fderiv ℝ (u t) y := by
      ext y v
      by_cases hd : DifferentiableAt ℝ (u t) y
      · change (fderiv ℝ ((-(Real.exp (-p) : ℝ)) • u t) y) v = _
        rw [fderiv_const_smul hd]
      · have hne : -(Real.exp (-p) : ℝ) ≠ 0 := neg_ne_zero.mpr (Real.exp_pos _).ne'
        have hnd : ¬ DifferentiableAt ℝ (fun y ↦ (-(Real.exp (-p) : ℝ)) • u t y) y := by
          intro h
          have h' : DifferentiableAt ℝ (fun z ↦ (-(Real.exp (-p) : ℝ))⁻¹ •
              (-(Real.exp (-p) : ℝ)) • u t z) y := h.const_smul (-(Real.exp (-p) : ℝ))⁻¹
          have hfun' : (fun z ↦ (-(Real.exp (-p) : ℝ))⁻¹ • (-(Real.exp (-p) : ℝ)) • u t z) =
              u t := by
            ext z
            exact inv_smul_smul₀ hne (u t z)
          rw [hfun'] at h'
          exact hd h'
        rw [fderiv_zero_of_not_differentiableAt hd, fderiv_zero_of_not_differentiableAt hnd]
        simp
    rw [hfd1]
    change TauCeti.traceL (fderiv ℝ ((-(Real.exp (-p) : ℝ)) • fderiv ℝ (u t)) x) = _
    rw [fderiv_const_smul hdiff, map_smul]
  rw [hfun, hlap, hp x]
  have hdt := hu.const_mul (Real.exp (-p) : ℂ)
  simp_rw [warpedPhase_apply]
  convert hdt using 1
  simp only [Complex.real_smul, Complex.ofReal_neg]
  ring

/-- **Appendix A (`main.tex:239-250`)**: In spatial Fourier space, the symmetrically extended
convection solution `ŵ(t, ξ, p) = e^{-|p + |ξ|² t|} û₀(ξ)` satisfies `∂_t ŵ - |ξ|² ∂_p ŵ = 0`
for `p + |ξ|² t > 0`, has initial data `e^{-|p|} û₀(ξ)`, and coincides with
`e^{-p} e^{-|ξ|² t} û₀(ξ)` for all `t ≥ 0` and `p ≥ 0`. -/
theorem warpedPhase_convection_solution {d : ℕ} (ξ : EuclideanSpace ℝ (Fin d)) (u₀ : ℂ) :
    let wHat : ℝ → ℝ → ℂ := fun t p ↦ (Real.exp (-|p + ‖ξ‖ ^ 2 * t|) : ℂ) * u₀
    (∀ p, wHat 0 p = (Real.exp (-|p|) : ℂ) * u₀) ∧
    (∀ t ≥ 0, ∀ p ≥ 0, wHat t p = (Real.exp (-p) : ℂ) * ((Real.exp (-(‖ξ‖ ^ 2 * t)) : ℂ) * u₀)) ∧
    (∀ t p, 0 < p + ‖ξ‖ ^ 2 * t →
      HasDerivAt (fun s ↦ wHat s p) (‖ξ‖ ^ 2 • deriv (fun q ↦ wHat t q) p) t) := by
  intro wHat
  refine ⟨fun p ↦ by simp [wHat], fun t ht p hp ↦ ?_, fun t p hpos ↦ ?_⟩
  · have hnn : 0 ≤ p + ‖ξ‖ ^ 2 * t := by positivity
    simp only [wHat, abs_of_nonneg hnn]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    ring
  · have hev_t : (fun s ↦ wHat s p) =ᶠ[𝓝 t]
        fun s ↦ (Real.exp (-(p + ‖ξ‖ ^ 2 * s)) : ℂ) * u₀ := by
      have hopen : IsOpen {s : ℝ | 0 < p + ‖ξ‖ ^ 2 * s} :=
        isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id))
      filter_upwards [hopen.mem_nhds hpos] with s hs
      simp [wHat, abs_of_pos hs]
    have hev_p : (fun q ↦ wHat t q) =ᶠ[𝓝 p]
        fun q ↦ (Real.exp (-(q + ‖ξ‖ ^ 2 * t)) : ℂ) * u₀ := by
      have hopen : IsOpen {q : ℝ | 0 < q + ‖ξ‖ ^ 2 * t} :=
        isOpen_lt continuous_const (continuous_id.add continuous_const)
      filter_upwards [hopen.mem_nhds hpos] with q hq
      simp [wHat, abs_of_pos hq]
    have hd_t : HasDerivAt (fun s ↦ (Real.exp (-(p + ‖ξ‖ ^ 2 * s)) : ℂ) * u₀)
        ((-(‖ξ‖ ^ 2 * Real.exp (-(p + ‖ξ‖ ^ 2 * t))) : ℝ) * u₀) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(p + ‖ξ‖ ^ 2 * s)) (-(‖ξ‖ ^ 2)) t := by
        have hmul : HasDerivAt (fun s : ℝ ↦ ‖ξ‖ ^ 2 * s) (‖ξ‖ ^ 2 * 1) t :=
          (hasDerivAt_id t).const_mul (‖ξ‖ ^ 2)
        have hadd : HasDerivAt (fun s : ℝ ↦ p + ‖ξ‖ ^ 2 * s) (‖ξ‖ ^ 2 * 1) t :=
          hmul.const_add p
        convert hadd.neg using 1
        ring
      have h2 := h1.exp.ofReal_comp.mul_const u₀
      convert h2 using 1
      push_cast
      ring
    have hd_p : HasDerivAt (fun q ↦ (Real.exp (-(q + ‖ξ‖ ^ 2 * t)) : ℂ) * u₀)
        ((-Real.exp (-(p + ‖ξ‖ ^ 2 * t)) : ℝ) * u₀) p := by
      have h1 : HasDerivAt (fun q : ℝ ↦ -(q + ‖ξ‖ ^ 2 * t)) (-1) p := by
        have hadd : HasDerivAt (fun q : ℝ ↦ q + ‖ξ‖ ^ 2 * t) 1 p :=
          (hasDerivAt_id p).add_const (‖ξ‖ ^ 2 * t)
        exact hadd.neg
      have h2 := h1.exp.ofReal_comp.mul_const u₀
      convert h2 using 1
      push_cast
      ring
    rw [hev_p.deriv_eq, hd_p.deriv]
    refine (hd_t.congr_of_eventuallyEq hev_t).congr_deriv ?_
    simp only [Complex.real_smul, Complex.ofReal_neg, Complex.ofReal_mul]
    ring

/-- **Section 3 (, `main.tex:151`) & Appendix A (,
`main.tex:253`)**: For each Fourier mode `η ∈ ℝ`, `w̃(t, η) = e^{-i η λ t} w̃₀(η)` satisfies the
uncoupled Schrödinger equation `i ∂_t w̃(t, η) = η λ w̃(t, η)`. -/
theorem warpedPhase_fourier_schrodinger (lam η : ℝ) (w₀ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (η : ℂ) * (lam : ℂ) * (s : ℂ)) * w₀)
      ((-Complex.I) * ((η : ℂ) * (lam : ℂ) *
        (Complex.exp (-Complex.I * (η : ℂ) * (lam : ℂ) * (t : ℂ)) * w₀))) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (-Complex.I * (η : ℂ) * (lam : ℂ)) * (s : ℂ))
      (-Complex.I * (η : ℂ) * (lam : ℂ)) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
      (-Complex.I * (η : ℂ) * (lam : ℂ))
  have h2 := h1.cexp.mul_const w₀
  convert h2 using 1
  ring

/-! ### Master Continuous Schrödingerisation Recovery Theorem (Section 5, `main.tex:193-207`) -/

/-- Complex integrand `f(z) = e^{-i z p} (z² + 1)⁻¹ exp(-i t (z H + H̄))` for the continuous
Schrödingerisation inverse Fourier transform. -/
noncomputable def schrodingerisationIntegrand {n : Type*} [Fintype n] [DecidableEq n]
    (H Hbar : Matrix n n ℂ) (t p : ℝ) (z : ℂ) : EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n :=
  (Complex.exp (-Complex.I * z * (p : ℂ)) * (z ^ 2 + 1)⁻¹) •
    Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • (z • H + Hbar)))

/-- Helper: holomorphic exponential map `z ↦ exp(-i t (z H + H̄))` is entire on `ℂ`. -/
private theorem differentiable_exp_linear_pencil {n : Type*} [Fintype n] [DecidableEq n]
    (H Hbar : Matrix n n ℂ) (t : ℝ) :
    Differentiable ℂ (fun z : ℂ ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • (z • H + Hbar)))) := by
  have heq : (fun z : ℂ ↦ Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • (z • H + Hbar)))) =
      fun z : ℂ ↦ NormedSpace.exp ((-Complex.I * (t : ℂ)) •
        (z • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H +
          Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Hbar)) := by
    ext z v i
    rw [toEuclideanCLM_exp, map_smul, map_add, map_smul]
  rw [heq]
  have hlin : Differentiable ℂ (fun z : ℂ ↦ (-Complex.I * (t : ℂ)) •
      (z • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H +
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Hbar)) := by
    intro z
    have h1 : DifferentiableAt ℂ
        (fun w : ℂ ↦ w • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H) z :=
      differentiableAt_id.smul_const _
    have h2 : DifferentiableAt ℂ
        (fun w : ℂ ↦ w • Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H +
          Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) Hbar) z :=
      h1.add (differentiableAt_const _)
    exact (differentiableAt_const (-Complex.I * (t : ℂ))).smul h2
  exact fun z ↦ (NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp z (hlin z)

/-- Explicit formula for `schrodingerisationIntegrand`. -/
theorem schrodingerisationIntegrand_apply {n : Type*} [Fintype n] [DecidableEq n]
    (H Hbar : Matrix n n ℂ) (t p : ℝ) (z : ℂ) :
    schrodingerisationIntegrand H Hbar t p z =
      (Complex.exp (-Complex.I * z * (p : ℂ)) * (z ^ 2 + 1)⁻¹) •
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
          (NormedSpace.exp ((-Complex.I * (t : ℂ)) • (z • H + Hbar))) := by
  rfl

/-- Continuity of `η ↦ schrodingerisationIntegrand H Hbar t p (η : ℂ)` on `ℝ`. -/
theorem continuous_schrodingerisationIntegrand_real {n : Type*} [Fintype n] [DecidableEq n]
    (H Hbar : Matrix n n ℂ) (t p : ℝ) :
    Continuous (fun η : ℝ ↦ schrodingerisationIntegrand H Hbar t p (η : ℂ)) := by
  unfold schrodingerisationIntegrand
  have hscalar : Continuous
      (fun η : ℝ ↦ Complex.exp (-Complex.I * (η : ℂ) * (p : ℂ)) * ((η : ℂ) ^ 2 + 1)⁻¹) := by
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    · refine Continuous.inv₀ ?_ fun η ↦ ?_
      · exact ((Complex.continuous_ofReal.pow 2).add continuous_const)
      · have hre : ((η : ℂ) ^ 2 + 1).re = η ^ 2 + 1 := by simp [sq]
        intro h0
        have := congrArg Complex.re h0
        rw [hre] at this
        simp at this
        nlinarith
  exact hscalar.smul
    ((differentiable_exp_linear_pencil H Hbar t).continuous.comp Complex.continuous_ofReal)

/-- Operator-norm bound `‖schrodingerisationIntegrand H Hbar t p η‖ ≤ (1 + η²)⁻¹` on `ℝ`. -/
theorem norm_schrodingerisationIntegrand_real_le {n : Type*} [Fintype n] [DecidableEq n]
    {H Hbar : Matrix n n ℂ} (hH : H.PosSemidef) (hHbar : Hbar.IsHermitian)
    {t : ℝ} (ht : 0 ≤ t) (p η : ℝ) :
    ‖schrodingerisationIntegrand H Hbar t p (η : ℂ)‖ ≤ (1 + η ^ 2)⁻¹ := by
  unfold schrodingerisationIntegrand
  rw [norm_smul, norm_mul, norm_inv]
  have hexp1 : ‖Complex.exp (-Complex.I * (η : ℂ) * (p : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hden : ‖(η : ℂ) ^ 2 + 1‖ = 1 + η ^ 2 := by
    have h1 : (η : ℂ) ^ 2 + 1 = ((1 + η ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hop : ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • ((η : ℂ) • H + Hbar)))‖ ≤ 1 :=
    opNorm_exp_lowerHalfPlane_le_one hH hHbar ht (by simp)
  rw [hexp1, hden, one_mul]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (by positivity)) hop

/-- Integrability of `η ↦ schrodingerisationIntegrand H Hbar t p η` over `ℝ`. -/
theorem integrable_schrodingerisationIntegrand {n : Type*} [Fintype n] [DecidableEq n]
    {H Hbar : Matrix n n ℂ} (hH : H.PosSemidef) (hHbar : Hbar.IsHermitian)
    {t : ℝ} (ht : 0 ≤ t) (p : ℝ) :
    Integrable (fun η : ℝ ↦ schrodingerisationIntegrand H Hbar t p (η : ℂ)) :=
  integrable_inv_one_add_sq.mono'
    (continuous_schrodingerisationIntegrand_real H Hbar t p).aestronglyMeasurable
    (ae_of_all _ (norm_schrodingerisationIntegrand_real_le hH hHbar ht p))

/-- **Master Continuous Schrödingerisation Exact Recovery Theorem** (Section 5, `main.tex:193-207`):
For ANY matrix `A = H + i H̄` with `H = (A + A†)/2 ⪰ 0` positive semidefinite and
`H̄ = i (A† - A)/2` Hermitian (**without assuming `H` and `H̄` commute**), for every `t ≥ 0`
and `p ≥ 0`:
`(1 / π) ∫_{-∞}^∞ e^{-i η p} / (1 + η²) exp(-i t (η H + H̄)) dη = e^{-p} exp(-t A)`. -/
theorem schrodingerisation_exact_recovery_matrix {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hH : (hermitianPart A).PosSemidef)
    {t p : ℝ} (ht : 0 ≤ t) (hp : 0 ≤ p) :
    ((Real.pi : ℂ)⁻¹) •
      (∫ η : ℝ, schrodingerisationIntegrand (hermitianPart A) (skewHermitianPart A) t p (η : ℂ)) =
      (Real.exp (-p) : ℂ) •
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp ((-(t : ℂ)) • A)) := by
  set H := hermitianPart A
  set Hbar := skewHermitianPart A
  have hHbar : Hbar.IsHermitian := skewHermitianPart_isHermitian A
  let E : ℂ → (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    fun z ↦ Complex.exp (-Complex.I * z * (p : ℂ)) •
      Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
        (NormedSpace.exp ((-Complex.I * (t : ℂ)) • (z • H + Hbar)))
  have hE_diff : Differentiable ℂ E := by
    have hsc : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (-Complex.I * z * (p : ℂ))) :=
      Complex.differentiable_exp.comp
        ((differentiable_const _ |>.mul differentiable_id).mul (differentiable_const _))
    exact hsc.smul (differentiable_exp_linear_pencil H Hbar t)
  have hE_negI : E (-Complex.I) =
      (Real.exp (-p) : ℂ) •
        Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) (NormedSpace.exp ((-(t : ℂ)) • A)) := by
    have hexp_p : Complex.exp (-Complex.I * (-Complex.I) * (p : ℂ)) = (Real.exp (-p) : ℂ) := by
      rw [Complex.ofReal_exp]
      congr 1
      ring_nf
      rw [Complex.I_sq]
      push_cast
      ring
    have hexp_A : (-Complex.I * (t : ℂ)) • ((-Complex.I) • H + Hbar) = (-(t : ℂ)) • A := by
      conv_rhs => rw [hermitianDecomposition_eq A]
      rw [smul_add, smul_add, smul_smul, smul_smul]
      congr 1
      · congr 1
        ring_nf
        rw [Complex.I_sq]
        ring
      · congr 1
        ring
    dsimp only [E]
    rw [hexp_p, hexp_A]
  have hE_bound : ∀ z : ℂ, z.im ≤ 0 → ‖E z‖ ≤ 1 := by
    intro z hz
    rw [norm_smul, Complex.norm_exp]
    have hre : (-Complex.I * z * (p : ℂ)).re = z.im * p := by simp
    rw [hre]
    have h1 : Real.exp (z.im * p) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hz hp)
    have h2 := opNorm_exp_lowerHalfPlane_le_one hH hHbar ht hz
    nlinarith [Real.exp_pos (z.im * p), norm_nonneg (Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
      (NormedSpace.exp ((-Complex.I * (t : ℂ)) • (z • H + Hbar))))]
  -- Define q(z) = (z² + 1)⁻¹ • (E z - E (-I)) with removable singularity at z = -I
  let q : ℂ → (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    fun z ↦ if z = -Complex.I then ((2 * Complex.I)⁻¹ * (-1 : ℂ)) • deriv E (-Complex.I)
      else (z ^ 2 + 1)⁻¹ • (E z - E (-Complex.I))
  have hq_cont : ContinuousOn q {z : ℂ | z.im ≤ 0} := by
    intro z hz
    by_cases hzm : z = -Complex.I
    · subst hzm
      have hderiv : HasDerivAt E (deriv E (-Complex.I)) (-Complex.I) :=
        (hE_diff (-Complex.I)).hasDerivAt
      have htend_diff : Tendsto (fun w : ℂ ↦ (w - (-Complex.I))⁻¹ • (E w - E (-Complex.I)))
          (𝓝[≠] (-Complex.I)) (𝓝 (deriv E (-Complex.I))) := by
        rw [hasDerivAt_iff_tendsto_slope] at hderiv
        convert hderiv using 1
        ext w
        simp [slope_def_module]
      have htend_inv : Tendsto (fun w : ℂ ↦ (w - Complex.I)⁻¹) (𝓝[≠] (-Complex.I))
          (𝓝 ((-Complex.I - Complex.I)⁻¹)) := by
        have hne : -Complex.I - Complex.I ≠ 0 := by
          intro h0; have := congrArg Complex.im h0; simp at this; norm_num at this
        exact ((continuousAt_id.sub continuousAt_const).inv₀ hne).tendsto.mono_left
          nhdsWithin_le_nhds
      have hprod := htend_inv.smul htend_diff
      have hval : (-Complex.I - Complex.I)⁻¹ • deriv E (-Complex.I) =
          q (-Complex.I) := by
        simp only [q, ↓reduceIte]
        congr 1
        have h1 : -Complex.I - Complex.I = -(2 * Complex.I) := by ring
        rw [h1, inv_neg]
        ring
      rw [hval] at hprod
      have hq_punct : Tendsto q (𝓝[≠] (-Complex.I)) (𝓝 (q (-Complex.I))) := by
        refine hprod.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have hne : w ≠ -Complex.I := hw
        simp only [q, hne, ↓reduceIte, smul_smul]
        congr 1
        have hfac : w ^ 2 + 1 = (w - Complex.I) * (w - (-Complex.I)) := by
          ring_nf; rw [Complex.I_sq]; ring
        rw [hfac, mul_inv]
      have hq_at : ContinuousAt q (-Complex.I) := by
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        rw [Metric.tendsto_nhdsWithin_nhds] at hq_punct
        obtain ⟨δ, hδ, hball⟩ := hq_punct ε hε
        rw [Metric.eventually_nhds_iff]
        refine ⟨δ, hδ, fun w hw ↦ ?_⟩
        by_cases hwi : w = -Complex.I
        · subst hwi; simpa using hε
        · exact hball hwi hw
      exact hq_at.continuousWithinAt
    · have hne_pos : z ≠ Complex.I := by
        intro heq
        rw [heq] at hz
        simp at hz
        norm_num at hz
      have hden_ne : z ^ 2 + 1 ≠ 0 := by
        have hfac : z ^ 2 + 1 = (z - Complex.I) * (z + Complex.I) := by
          ring_nf; rw [Complex.I_sq]; ring
        rw [hfac]
        exact mul_ne_zero (sub_ne_zero.mpr hne_pos) (fun h ↦ hzm (eq_neg_of_add_eq_zero_left h))
      have hc : ContinuousAt (fun w ↦ (w ^ 2 + 1)⁻¹ • (E w - E (-Complex.I))) z :=
        ((continuousAt_id.pow 2 |>.add continuousAt_const).inv₀ hden_ne).smul
          ((hE_diff.continuous.continuousAt).sub continuousAt_const)
      refine (hc.continuousWithinAt).congr_of_eventuallyEq ?_ (by simp [q, hzm])
      have hopen : IsOpen ({-Complex.I}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
      filter_upwards [nhdsWithin_le_nhds (hopen.mem_nhds hzm)] with w hw
      have hw' : w ≠ -Complex.I := hw
      simp [q, hw']
  have hq_diff : ∀ z : ℂ, z.im < 0 → z ≠ -Complex.I → DifferentiableAt ℂ q z := by
    intro z hzim hzm
    have hne_pos : z ≠ Complex.I := by
      intro heq
      rw [heq] at hzim
      simp at hzim
      norm_num at hzim
    have hden_ne : z ^ 2 + 1 ≠ 0 := by
      have hfac : z ^ 2 + 1 = (z - Complex.I) * (z + Complex.I) := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [hfac]
      exact mul_ne_zero (sub_ne_zero.mpr hne_pos) (fun h ↦ hzm (eq_neg_of_add_eq_zero_left h))
    have hd_inv : DifferentiableAt ℂ (fun w : ℂ ↦ (w ^ 2 + 1)⁻¹) z :=
      ((((differentiable_id (𝕜 := ℂ)).pow 2).add
        (differentiable_const (1 : ℂ))).differentiableAt).inv hden_ne
    have hd : DifferentiableAt ℂ (fun w ↦ (w ^ 2 + 1)⁻¹ • (E w - E (-Complex.I))) z :=
      hd_inv.smul ((hE_diff z).sub (differentiableAt_const _))
    refine hd.congr_of_eventuallyEq ?_
    have hopen : IsOpen ({-Complex.I}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
    filter_upwards [hopen.mem_nhds hzm] with w hw
    have hw' : w ≠ -Complex.I := hw
    simp [q, hw']
  have hq_real : ∀ η : ℝ, q (η : ℂ) =
      schrodingerisationIntegrand H Hbar t p (η : ℂ) -
        (((η : ℂ) ^ 2 + 1)⁻¹) • E (-Complex.I) := by
    intro η
    have hne : (η : ℂ) ≠ -Complex.I := by
      intro h0
      have := congrArg Complex.im h0
      simp at this
    simp only [q, hne, ↓reduceIte, schrodingerisationIntegrand, E, smul_sub, smul_smul, mul_comm]
  have hq_int : Integrable (fun η : ℝ ↦ q (η : ℂ)) := by
    simp_rw [hq_real]
    refine (integrable_schrodingerisationIntegrand hH hHbar ht p).sub ?_
    have h2 : Integrable (fun η : ℝ ↦ ((η : ℂ) ^ 2 + 1)⁻¹) := by
      have heq : (fun η : ℝ ↦ ((η : ℂ) ^ 2 + 1)⁻¹) = fun η : ℝ ↦ (((1 + η ^ 2)⁻¹ : ℝ) : ℂ) := by
        ext η
        push_cast
        ring_nf
      rw [heq]
      exact integrable_inv_one_add_sq.ofReal
    exact h2.smul_const (E (-Complex.I))
  -- Cauchy rectangle integral on [-R, R] × [-R, 0] tends to 0 as R → ∞
  have hq_zero : ∫ η : ℝ, q (η : ℂ) = 0 := by
    have hrect : ∀ R : ℝ, 2 ≤ R →
        (∫ x : ℝ in (-R)..R, q (x + (-R : ℝ) * Complex.I)) -
        (∫ x : ℝ in (-R)..R, q (x + (0 : ℝ) * Complex.I)) +
        Complex.I • (∫ y : ℝ in (-R)..0, q (R + y * Complex.I)) -
        Complex.I • (∫ y : ℝ in (-R)..0, q (-R + y * Complex.I)) = 0 := by
      intro R hR
      have hc : ContinuousOn q (Set.uIcc (-R) R ×ℂ Set.uIcc (-R) 0) := by
        refine hq_cont.mono fun w hw ↦ ?_
        have h1 : w.im ∈ Set.uIcc (-R) 0 := hw.2
        rw [Set.uIcc_of_le (by linarith)] at h1
        exact h1.2
      have hbd := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
        q ((-R : ℝ) + (-R : ℝ) * Complex.I) ((R : ℝ) + (0 : ℝ) * Complex.I) {-Complex.I}
        (Set.countable_singleton _) (by simpa using hc) ?_
      · simpa using hbd
      · intro w hw
        have h1 : w.im ∈ Set.Ioo (min (-R) 0) (max (-R) 0) := by simpa using hw.1.2
        have hmax : max (-R) 0 = 0 := max_eq_right (by linarith)
        rw [hmax] at h1
        exact hq_diff w h1.2 (by simpa using hw.2)
    have hnorm_q : ∀ z : ℂ, z.im ≤ 0 → 2 ≤ ‖z‖ → ‖q z‖ ≤ 2 / (‖z‖ ^ 2 - 1) := by
      intro z hzim hz2
      have hne : z ≠ -Complex.I := by
        intro heq
        rw [heq] at hz2
        simp at hz2
      simp only [q, hne, ↓reduceIte, norm_smul, norm_inv]
      have hden : ‖z‖ ^ 2 - 1 ≤ ‖z ^ 2 + 1‖ := by
        have h := norm_sub_norm_le (z ^ 2) (-1 : ℂ)
        simpa [norm_pow, sub_neg_eq_add] using h
      have hpos : 0 < ‖z‖ ^ 2 - 1 := by nlinarith
      have hnum : ‖E z - E (-Complex.I)‖ ≤ 2 := by
        calc
          ‖E z - E (-Complex.I)‖ ≤ ‖E z‖ + ‖E (-Complex.I)‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hE_bound z hzim) (hE_bound (-Complex.I) (by simp))
          _ = 2 := by norm_num
      calc
        ‖z ^ 2 + 1‖⁻¹ * ‖E z - E (-Complex.I)‖
            ≤ (‖z‖ ^ 2 - 1)⁻¹ * 2 := by
              refine mul_le_mul (inv_anti₀ hpos hden) hnum (norm_nonneg _) (inv_nonneg.mpr hpos.le)
        _ = 2 / (‖z‖ ^ 2 - 1) := by ring
    have hside_bound : ∀ R : ℝ, 2 ≤ R →
        ‖∫ x : ℝ in (-R)..R, q (x : ℂ)‖ ≤ 8 * R / (R ^ 2 - 1) := by
      intro R hR
      have hRpos : 0 < R ^ 2 - 1 := by nlinarith
      have h0 := hrect R hR
      have heq : (∫ x : ℝ in (-R)..R, q (x : ℂ)) =
          (∫ x : ℝ in (-R)..R, q (x + (-R : ℝ) * Complex.I)) +
          Complex.I • (∫ y : ℝ in (-R)..0, q (R + y * Complex.I)) -
          Complex.I • (∫ y : ℝ in (-R)..0, q (-R + y * Complex.I)) := by
        have h0' : (∫ x : ℝ in (-R)..R, q (x + (0 : ℝ) * Complex.I)) =
            ∫ x : ℝ in (-R)..R, q (x : ℂ) := by simp
        rw [h0'] at h0
        exact (sub_eq_zero.mp (by rw [← h0]; abel)).symm
      rw [heq]
      have hb1 : ‖∫ x : ℝ in (-R)..R, q (x + (-R : ℝ) * Complex.I)‖ ≤ 4 * R / (R ^ 2 - 1) := by
        have hle : ∀ x ∈ Set.uIoc (-R) R,
            ‖q (x + (-R : ℝ) * Complex.I)‖ ≤ 2 / (R ^ 2 - 1) := by
          intro x _
          have hnorm : R ≤ ‖(x : ℂ) + (-R : ℝ) * Complex.I‖ := by
            have him : ((x : ℂ) + (-R : ℝ) * Complex.I).im = -R := by simp
            calc
              R = |((x : ℂ) + (-R : ℝ) * Complex.I).im| := by
                rw [him, abs_neg, abs_of_pos (by linarith)]
              _ ≤ ‖(x : ℂ) + (-R : ℝ) * Complex.I‖ := Complex.abs_im_le_norm _
          have h1 := hnorm_q _ (by simp; linarith) (le_trans hR hnorm)
          refine le_trans h1 (div_le_div_of_nonneg_left (by norm_num) hRpos ?_)
          nlinarith
        have h := intervalIntegral.norm_integral_le_of_norm_le_const hle
        rw [sub_neg_eq_add, abs_of_nonneg (by linarith)] at h
        linarith [show 2 / (R ^ 2 - 1) * (R + R) = 4 * R / (R ^ 2 - 1) by ring]
      have hb2 : ‖∫ y : ℝ in (-R)..0, q (R + y * Complex.I)‖ ≤ 2 * R / (R ^ 2 - 1) := by
        have hle : ∀ y ∈ Set.uIoc (-R) 0,
            ‖q ((R : ℂ) + y * Complex.I)‖ ≤ 2 / (R ^ 2 - 1) := by
          intro y hy
          rw [Set.uIoc_of_le (by linarith)] at hy
          have hnorm : R ≤ ‖(R : ℂ) + y * Complex.I‖ := by
            have hre : ((R : ℂ) + y * Complex.I).re = R := by simp
            calc
              R = |((R : ℂ) + y * Complex.I).re| := by rw [hre, abs_of_pos (by linarith)]
              _ ≤ ‖(R : ℂ) + y * Complex.I‖ := Complex.abs_re_le_norm _
          have h1 := hnorm_q _ (by simpa using hy.2) (le_trans hR hnorm)
          refine le_trans h1 (div_le_div_of_nonneg_left (by norm_num) hRpos ?_)
          nlinarith
        have h := intervalIntegral.norm_integral_le_of_norm_le_const hle
        rw [sub_neg_eq_add, zero_add, abs_of_nonneg (by linarith)] at h
        linarith [show 2 / (R ^ 2 - 1) * R = 2 * R / (R ^ 2 - 1) by ring]
      have hb3 : ‖∫ y : ℝ in (-R)..0, q (-R + y * Complex.I)‖ ≤ 2 * R / (R ^ 2 - 1) := by
        have hle : ∀ y ∈ Set.uIoc (-R) 0,
            ‖q ((-R : ℂ) + y * Complex.I)‖ ≤ 2 / (R ^ 2 - 1) := by
          intro y hy
          rw [Set.uIoc_of_le (by linarith)] at hy
          have hnorm : R ≤ ‖(-R : ℂ) + y * Complex.I‖ := by
            have hre : ((-R : ℂ) + y * Complex.I).re = -R := by simp
            calc
              R = |((-R : ℂ) + y * Complex.I).re| := by rw [hre, abs_neg, abs_of_pos (by linarith)]
              _ ≤ ‖(-R : ℂ) + y * Complex.I‖ := Complex.abs_re_le_norm _
          have h1 := hnorm_q _ (by simpa using hy.2) (le_trans hR hnorm)
          refine le_trans h1 (div_le_div_of_nonneg_left (by norm_num) hRpos ?_)
          nlinarith
        have h := intervalIntegral.norm_integral_le_of_norm_le_const hle
        rw [sub_neg_eq_add, zero_add, abs_of_nonneg (by linarith)] at h
        linarith [show 2 / (R ^ 2 - 1) * R = 2 * R / (R ^ 2 - 1) by ring]
      calc
        ‖(∫ x : ℝ in (-R)..R, q (x + (-R : ℝ) * Complex.I)) +
            Complex.I • (∫ y : ℝ in (-R)..0, q (R + y * Complex.I)) -
            Complex.I • (∫ y : ℝ in (-R)..0, q (-R + y * Complex.I))‖
            ≤ ‖(∫ x : ℝ in (-R)..R, q (x + (-R : ℝ) * Complex.I)) +
                Complex.I • (∫ y : ℝ in (-R)..0, q (R + y * Complex.I))‖ +
              ‖Complex.I • (∫ y : ℝ in (-R)..0, q (-R + y * Complex.I))‖ := norm_sub_le _ _
        _ ≤ ‖∫ x : ℝ in (-R)..R, q (x + (-R : ℝ) * Complex.I)‖ +
            ‖Complex.I • (∫ y : ℝ in (-R)..0, q (R + y * Complex.I))‖ +
            ‖Complex.I • (∫ y : ℝ in (-R)..0, q (-R + y * Complex.I))‖ := by
              gcongr
              exact norm_add_le _ _
        _ ≤ 4 * R / (R ^ 2 - 1) + 2 * R / (R ^ 2 - 1) + 2 * R / (R ^ 2 - 1) := by
              simp only [norm_smul, Complex.norm_I, one_mul]
              linarith
        _ = 8 * R / (R ^ 2 - 1) := by ring
    have htend_int : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in (-R)..R, q (x : ℂ))
        atTop (𝓝 (∫ η : ℝ, q (η : ℂ))) :=
      intervalIntegral_tendsto_integral hq_int tendsto_neg_atTop_atBot tendsto_id
    have htend_zero : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in (-R)..R, q (x : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' (a := fun R : ℝ ↦ 8 * R / (R ^ 2 - 1)) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with R hR
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hside_bound R hR
      · have h1 : Tendsto (fun R : ℝ ↦ 16 / R) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        refine squeeze_zero' (Filter.eventually_ge_atTop (2 : ℝ) |>.mono fun R hR ↦ by
            have : 0 < R ^ 2 - 1 := by nlinarith
            positivity)
          (Filter.eventually_ge_atTop (2 : ℝ) |>.mono fun R hR ↦ ?_) h1
        rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
        nlinarith
    exact tendsto_nhds_unique htend_int htend_zero
  -- Conclude from ∫ q = 0 and ∫ (x² + 1)⁻¹ dx = π
  have hpi_int : (∫ η : ℝ, (((η : ℂ) ^ 2 + 1)⁻¹) • E (-Complex.I)) =
      (Real.pi : ℂ) • E (-Complex.I) := by
    rw [integral_smul_const]
    congr 1
    have heq : (fun η : ℝ ↦ ((η : ℂ) ^ 2 + 1)⁻¹) = fun η : ℝ ↦ (((1 + η ^ 2)⁻¹ : ℝ) : ℂ) := by
      ext η; push_cast; ring_nf
    rw [heq]
    have hof : (∫ η : ℝ, (((1 + η ^ 2)⁻¹ : ℝ) : ℂ)) =
        ((∫ η : ℝ, (1 + η ^ 2)⁻¹ : ℝ) : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm integrable_inv_one_add_sq
    rw [hof, integral_univ_inv_one_add_sq]
  have hsub_int : ∫ η : ℝ, q (η : ℂ) =
      (∫ η : ℝ, schrodingerisationIntegrand H Hbar t p (η : ℂ)) -
        (∫ η : ℝ, (((η : ℂ) ^ 2 + 1)⁻¹) • E (-Complex.I)) := by
    simp_rw [hq_real]
    refine integral_sub (integrable_schrodingerisationIntegrand hH hHbar ht p) ?_
    have h2 : Integrable (fun η : ℝ ↦ ((η : ℂ) ^ 2 + 1)⁻¹) := by
      have heq : (fun η : ℝ ↦ ((η : ℂ) ^ 2 + 1)⁻¹) = fun η : ℝ ↦ (((1 + η ^ 2)⁻¹ : ℝ) : ℂ) := by
        ext η; push_cast; ring_nf
      rw [heq]
      exact integrable_inv_one_add_sq.ofReal
    exact h2.smul_const (E (-Complex.I))
  rw [hq_zero, hpi_int] at hsub_int
  have hint_eq : (∫ η : ℝ, schrodingerisationIntegrand H Hbar t p (η : ℂ)) =
      (Real.pi : ℂ) • E (-Complex.I) := (sub_eq_zero.mp hsub_int.symm)
  rw [hint_eq, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero),
    one_smul, hE_negI]

/-- **Left-tail exponential decay bound** for the Schrödingerisation kernel on `p ≤ 0`:
shifting the contour to `Im z = 1/2` proves
`‖(1 / π) ∫ e^{-i η p} / (1 + η²) exp(-i t (η H + H̄)) dη‖_op ≤
  2 · exp((p + t · ‖H‖_op) / 2)`. -/
theorem schrodingerisation_left_decay_bound {n : Type*} [Fintype n] [DecidableEq n]
    {H Hbar : Matrix n n ℂ} (hH : H.PosSemidef) (hHbar : Hbar.IsHermitian)
    {t p : ℝ} (ht : 0 ≤ t) :
    ‖((Real.pi : ℂ)⁻¹) •
      (∫ η : ℝ, schrodingerisationIntegrand H Hbar t p (η : ℂ))‖ ≤
      2 * Real.exp ((p + t * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖) / 2) := by
  let f := schrodingerisationIntegrand H Hbar t p
  have hf_diff : DifferentiableOn ℂ f {z : ℂ | 0 ≤ z.im ∧ z.im ≤ 1 / 2} := by
    intro z hz
    have hne : z ^ 2 + 1 ≠ 0 := by
      have hfac : z ^ 2 + 1 = (z - Complex.I) * (z + Complex.I) := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [hfac]
      refine mul_ne_zero ?_ ?_
      · intro h0
        have := congrArg Complex.im (sub_eq_zero.mp h0)
        simp at this
        linarith [hz.2]
      · intro h0
        have := congrArg Complex.im (eq_neg_of_add_eq_zero_left h0)
        simp at this
        linarith [hz.1]
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold f schrodingerisationIntegrand
    have hsc : DifferentiableAt ℂ
        (fun w : ℂ ↦ Complex.exp (-Complex.I * w * (p : ℂ)) * (w ^ 2 + 1)⁻¹) z := by
      refine DifferentiableAt.mul ?_ ?_
      · exact Complex.differentiable_exp.differentiableAt.comp z
          (((differentiableAt_const _).mul differentiableAt_id).mul (differentiableAt_const _))
      · exact ((((differentiable_id (𝕜 := ℂ)).pow 2).add
          (differentiable_const (1 : ℂ))).differentiableAt).inv hne
    exact hsc.smul (differentiable_exp_linear_pencil H Hbar t z)
  have hf_bound : ∀ z : ℂ, 0 ≤ z.im → z.im ≤ 1 / 2 →
      ‖f z‖ ≤ ‖z ^ 2 + 1‖⁻¹ *
        Real.exp (z.im * (p + t * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖)) := by
    intro z hz0 hz1
    unfold f schrodingerisationIntegrand
    rw [norm_smul, norm_mul, norm_inv, Complex.norm_exp]
    have hre : (-Complex.I * z * (p : ℂ)).re = z.im * p := by simp
    rw [hre]
    have hop := opNorm_exp_upperHalfPlane_le hH hHbar ht hz0
    calc
      Real.exp (z.im * p) * ‖z ^ 2 + 1‖⁻¹ *
          ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ)
            (NormedSpace.exp ((-Complex.I * (t : ℂ)) • (z • H + Hbar)))‖
          ≤ Real.exp (z.im * p) * ‖z ^ 2 + 1‖⁻¹ *
              Real.exp (z.im * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖ * t) := by
            gcongr
      _ = ‖z ^ 2 + 1‖⁻¹ *
            Real.exp (z.im * (p + t * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖)) := by
            rw [mul_comm (Real.exp (z.im * p)), mul_assoc, ← Real.exp_add]
            congr 2
            ring
  -- Shifted line Im z = 1/2
  have hline_norm : ∀ x : ℝ,
      ‖f ((x : ℂ) + (1 / 2 : ℝ) * Complex.I)‖ ≤
        (3 / 4 + x ^ 2)⁻¹ *
          Real.exp ((p + t * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖) / 2) := by
    intro x
    have h1 := hf_bound ((x : ℂ) + (1 / 2 : ℝ) * Complex.I) (by simp) (by simp)
    have him : ((x : ℂ) + (1 / 2 : ℝ) * Complex.I).im = 1 / 2 := by simp
    rw [him] at h1
    have hden : 3 / 4 + x ^ 2 ≤ ‖((x : ℂ) + (1 / 2 : ℝ) * Complex.I) ^ 2 + 1‖ := by
      have hre : (((x : ℂ) + (1 / 2 : ℝ) * Complex.I) ^ 2 + 1).re = x ^ 2 + 3 / 4 := by
        simp [sq]
        ring
      calc
        3 / 4 + x ^ 2 = |(((x : ℂ) + (1 / 2 : ℝ) * Complex.I) ^ 2 + 1).re| := by
          rw [hre, abs_of_nonneg (by positivity)]
          ring
        _ ≤ ‖((x : ℂ) + (1 / 2 : ℝ) * Complex.I) ^ 2 + 1‖ := Complex.abs_re_le_norm _
    refine le_trans h1 ?_
    have hmul : (1 / 2 : ℝ) * (p + t * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖) =
        (p + t * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖) / 2 := by ring
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hden) (Real.exp_pos _).le
  have hline_int : Integrable (fun x : ℝ ↦ f ((x : ℂ) + (1 / 2 : ℝ) * Complex.I)) := by
    have hcont : Continuous (fun x : ℝ ↦ f ((x : ℂ) + (1 / 2 : ℝ) * Complex.I)) := by
      refine hf_diff.continuousOn.comp_continuous
        (Complex.continuous_ofReal.add continuous_const) fun x ↦ by simp
    have hdom : Integrable (fun x : ℝ ↦ (4 / 3 : ℝ) * (1 + x ^ 2)⁻¹ *
        Real.exp ((p + t * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖) / 2)) :=
      (integrable_inv_one_add_sq.const_mul (4 / 3 : ℝ)).mul_const _
    refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    refine le_trans (hline_norm x) (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    rw [show (4 / 3 : ℝ) * (1 + x ^ 2)⁻¹ = (3 / 4 * (1 + x ^ 2))⁻¹ by field_simp]
    exact inv_anti₀ (by positivity) (by nlinarith)
  -- Cauchy rectangle [-R, R] × [0, 1/2] gives ∫ f(x) dx = ∫ f(x + i/2) dx
  have hshift : (∫ x : ℝ, f (x : ℂ)) = ∫ x : ℝ, f ((x : ℂ) + (1 / 2 : ℝ) * Complex.I) := by
    have hrect : ∀ R : ℝ, 2 ≤ R →
        (∫ x : ℝ in (-R)..R, f (x : ℂ)) -
        (∫ x : ℝ in (-R)..R, f ((x : ℂ) + (1 / 2 : ℝ) * Complex.I)) =
        Complex.I • (∫ y : ℝ in (0 : ℝ)..(1 / 2), f ((-R : ℂ) + y * Complex.I)) -
        Complex.I • (∫ y : ℝ in (0 : ℝ)..(1 / 2), f ((R : ℂ) + y * Complex.I)) := by
      intro R hR
      have h0 := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
        ((-R : ℝ) + (0 : ℝ) * Complex.I) ((R : ℝ) + (1 / 2 : ℝ) * Complex.I) ?_
      · simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, add_im, zero_mul, zero_add, ofReal_zero, mul_im, ofReal_neg,
          neg_re, neg_im, neg_zero] at h0
        exact sub_eq_zero.mp (by rw [← h0]; abel)
      · refine hf_diff.mono fun w hw ↦ ?_
        have h1 : w.im ∈ Set.uIcc (0 : ℝ) (1 / 2) := by simpa using hw.2
        rwa [Set.uIcc_of_le (by norm_num)] at h1
    set Cexp := max 1 (Real.exp ((p + t * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖) / 2))
    have hCpos : 0 < Cexp := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hdiff_bound : ∀ R : ℝ, 2 ≤ R →
        ‖(∫ x : ℝ in (-R)..R, f (x : ℂ)) -
          (∫ x : ℝ in (-R)..R, f ((x : ℂ) + (1 / 2 : ℝ) * Complex.I))‖ ≤
          Cexp / (R ^ 2 - 1) := by
      intro R hR
      rw [hrect R hR]
      have hvert : ∀ s : ℝ, |s| = R →
          ‖∫ y : ℝ in (0 : ℝ)..(1 / 2), f ((s : ℂ) + y * Complex.I)‖ ≤
            (1 / 2) * (Cexp / (R ^ 2 - 1)) := by
        intro s hs
        have hle : ∀ y ∈ Set.uIoc (0 : ℝ) (1 / 2),
            ‖f ((s : ℂ) + y * Complex.I)‖ ≤ Cexp / (R ^ 2 - 1) := by
          intro y hy
          rw [Set.uIoc_of_le (by norm_num)] at hy
          have h1 := hf_bound ((s : ℂ) + y * Complex.I) (by simp; linarith [hy.1])
            (by simp; linarith [hy.2])
          have him : ((s : ℂ) + y * Complex.I).im = y := by simp
          rw [him] at h1
          have hzn : R ≤ ‖(s : ℂ) + y * Complex.I‖ := by
            have hre : ((s : ℂ) + y * Complex.I).re = s := by simp
            calc
              R = |((s : ℂ) + y * Complex.I).re| := by rw [hre, hs]
              _ ≤ ‖(s : ℂ) + y * Complex.I‖ := Complex.abs_re_le_norm _
          have hden : R ^ 2 - 1 ≤ ‖((s : ℂ) + y * Complex.I) ^ 2 + 1‖ := by
            have h2 := norm_sub_norm_le (((s : ℂ) + y * Complex.I) ^ 2) (-1 : ℂ)
            simp only [norm_pow, norm_neg, norm_one, sub_neg_eq_add] at h2
            nlinarith
          have hexp_le : Real.exp (y * (p + t * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖)) ≤
              Cexp := by
            by_cases hsign : 0 ≤ p + t * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖
            · refine le_trans (Real.exp_le_exp.mpr ?_) (le_max_right _ _)
              nlinarith [hy.2]
            · refine le_trans (Real.exp_le_one_iff.mpr ?_) (le_max_left _ _)
              nlinarith [hy.1]
          calc
            ‖f ((s : ℂ) + y * Complex.I)‖
                ≤ ‖((s : ℂ) + y * Complex.I) ^ 2 + 1‖⁻¹ *
                    Real.exp (y * (p + t * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖)) := h1
            _ ≤ (R ^ 2 - 1)⁻¹ * Cexp :=
                  mul_le_mul (inv_anti₀ (by nlinarith) hden) hexp_le
                    (Real.exp_pos _).le (inv_nonneg.mpr (by nlinarith))
            _ = Cexp / (R ^ 2 - 1) := by ring
        have h := intervalIntegral.norm_integral_le_of_norm_le_const hle
        rw [sub_zero, abs_of_nonneg (by norm_num)] at h
        linarith
      calc
        ‖Complex.I • (∫ y : ℝ in (0 : ℝ)..(1 / 2), f ((-R : ℂ) + y * Complex.I)) -
            Complex.I • (∫ y : ℝ in (0 : ℝ)..(1 / 2), f ((R : ℂ) + y * Complex.I))‖
            ≤ ‖Complex.I • (∫ y : ℝ in (0 : ℝ)..(1 / 2), f ((-R : ℂ) + y * Complex.I))‖ +
              ‖Complex.I • (∫ y : ℝ in (0 : ℝ)..(1 / 2), f ((R : ℂ) + y * Complex.I))‖ :=
              norm_sub_le _ _
        _ ≤ (1 / 2) * (Cexp / (R ^ 2 - 1)) + (1 / 2) * (Cexp / (R ^ 2 - 1)) := by
              simp only [norm_smul, Complex.norm_I, one_mul]
              exact add_le_add
                (by simpa [Complex.ofReal_neg] using
                  hvert (-R) (by rw [abs_neg, abs_of_pos (by linarith)]))
                (hvert R (abs_of_pos (by linarith)))
        _ = Cexp / (R ^ 2 - 1) := by ring
    have ht1 := intervalIntegral_tendsto_integral
      (integrable_schrodingerisationIntegrand hH hHbar ht p) tendsto_neg_atTop_atBot tendsto_id
    have ht2 := intervalIntegral_tendsto_integral hline_int tendsto_neg_atTop_atBot tendsto_id
    have htsub := ht1.sub ht2
    have ht0 : Tendsto (fun R : ℝ ↦ (∫ x : ℝ in (-R)..R, f (x : ℂ)) -
        (∫ x : ℝ in (-R)..R, f ((x : ℂ) + (1 / 2 : ℝ) * Complex.I))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' (a := fun R : ℝ ↦ Cexp / (R ^ 2 - 1)) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with R hR
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hdiff_bound R hR
      · have h2 : Tendsto (fun R : ℝ ↦ 2 * Cexp / R) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        refine squeeze_zero' (Filter.eventually_ge_atTop (2 : ℝ) |>.mono fun R hR ↦ by
            have : 0 < R ^ 2 - 1 := by nlinarith
            positivity)
          (Filter.eventually_ge_atTop (2 : ℝ) |>.mono fun R hR ↦ ?_) h2
        rw [div_le_div_iff₀ (by nlinarith) (by linarith)]
        have hRle : R ≤ 2 * (R ^ 2 - 1) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hRle hCpos.le]
    exact sub_eq_zero.mp (tendsto_nhds_unique htsub ht0)
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, hshift]
  have hdom : Integrable (fun x : ℝ ↦ (4 / 3 : ℝ) * (1 + x ^ 2)⁻¹ *
      Real.exp ((p + t * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖) / 2)) :=
    (integrable_inv_one_add_sq.const_mul (4 / 3 : ℝ)).mul_const _
  calc
    Real.pi⁻¹ * ‖∫ x : ℝ, f ((x : ℂ) + (1 / 2 : ℝ) * Complex.I)‖
        ≤ Real.pi⁻¹ * ∫ x : ℝ, ‖f ((x : ℂ) + (1 / 2 : ℝ) * Complex.I)‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
            (inv_nonneg.mpr Real.pi_pos.le)
    _ ≤ Real.pi⁻¹ * ∫ x : ℝ, (4 / 3 : ℝ) * (1 + x ^ 2)⁻¹ *
          Real.exp ((p + t * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖) / 2) := by
          refine mul_le_mul_of_nonneg_left
            (integral_mono hline_int.norm hdom fun x ↦ ?_) (inv_nonneg.mpr Real.pi_pos.le)
          refine le_trans (hline_norm x) (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
          rw [show (4 / 3 : ℝ) * (1 + x ^ 2)⁻¹ = (3 / 4 * (1 + x ^ 2))⁻¹ by field_simp]
          exact inv_anti₀ (by positivity) (by nlinarith)
    _ = (4 / 3 : ℝ) * Real.exp ((p + t * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖) / 2) := by
          rw [integral_mul_const, integral_const_mul, integral_univ_inv_one_add_sq]
          field_simp [Real.pi_ne_zero]
    _ ≤ 2 * Real.exp ((p + t * ‖Matrix.toEuclideanCLM (n := n) (𝕜 := ℂ) H‖) / 2) := by
          gcongr
          norm_num

/-! ### Discrete Schrödingerisation norm preservation, projection & counterexamples -/

/-- **Discrete norm preservation (Section 3 `main.tex:162`, Appendix B `main.tex:270`)**:
applying `1 ⊗ QFT⁻¹` and `exp(-i t H_total)` preserves Euclidean norm exactly. -/
theorem discrete_schrodingerisation_norm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : ℕ) [NeZero N] {H_total : Matrix (ι × ZMod N) (ι × ZMod N) ℂ}
    (hH : H_total.IsHermitian) (t : ℝ) (w₀ : EuclideanSpace ℂ (ι × ZMod N)) :
    let Fp : Matrix (ι × ZMod N) (ι × ZMod N) ℂ :=
      (1 : Matrix ι ι ℂ) ⊗ₖ (Cslib.Quantum.qft N : Matrix (ZMod N) (ZMod N) ℂ)
    let U : Matrix (ι × ZMod N) (ι × ZMod N) ℂ :=
      NormedSpace.exp ((-Complex.I * (t : ℂ)) • H_total)
    ‖Matrix.toEuclideanCLM (n := ι × ZMod N) (𝕜 := ℂ) (Fpᴴ * U * Fp) w₀‖ = ‖w₀‖ := by
  intro Fp U
  have hFp : Fp ∈ Matrix.unitaryGroup (ι × ZMod N) ℂ :=
    Matrix.kronecker_mem_unitary (one_mem _) (Cslib.Quantum.qft N).2
  have hFpH : Fpᴴ ∈ Matrix.unitaryGroup (ι × ZMod N) ℂ :=
    Unitary.star_mem hFp
  have hU : U ∈ Matrix.unitaryGroup (ι × ZMod N) ℂ :=
    exp_neg_I_smul_mem_unitaryGroup hH t
  have hprod : Fpᴴ * U * Fp ∈ Matrix.unitaryGroup (ι × ZMod N) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hFpH hU) hFp
  exact norm_toEuclideanCLM_of_mem_unitaryGroup hprod w₀

/-- Orthogonal projection `P_S = 1 ⊗ ∑_{k ∈ S} |k⟩⟨k|` onto a subset `S` of the `p`-register
(Appendix B, `main.tex:266`). -/
noncomputable def projSecond {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (S : Finset κ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  (1 : Matrix ι ι ℂ) ⊗ₖ Matrix.diagonal (fun k : κ ↦ if k ∈ S then (1 : ℂ) else 0)

/-- **Projection factorization identity (Appendix B, `main.tex:268`)**:
projecting a product state `u ⊗ w` onto `1 ⊗ P_S` yields `u ⊗ (P_S w)` with norm
`‖u‖ * ‖P_S w‖`. -/
theorem projection_factorization_prodState {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (S : Finset κ)
    (u : EuclideanSpace ℂ ι) (w : EuclideanSpace ℂ κ) :
    let wS : EuclideanSpace ℂ κ := WithLp.toLp 2 (fun k ↦ if k ∈ S then w.ofLp k else 0)
    Matrix.toEuclideanCLM (n := ι × κ) (𝕜 := ℂ) (projSecond S) (Cslib.Quantum.prodState u w) =
      Cslib.Quantum.prodState u wS ∧
    ‖Matrix.toEuclideanCLM (n := ι × κ) (𝕜 := ℂ) (projSecond S)
      (Cslib.Quantum.prodState u w)‖ = ‖u‖ * ‖wS‖ := by
  intro wS
  have heq : Matrix.toEuclideanCLM (n := ι × κ) (𝕜 := ℂ) (projSecond S)
      (Cslib.Quantum.prodState u w) = Cslib.Quantum.prodState u wS := by
    ext ⟨i, k⟩
    simp only [Matrix.ofLp_toEuclideanCLM, projSecond, Cslib.Quantum.kronecker_mulVec_prodState,
      Matrix.one_mulVec, Matrix.mulVec_diagonal, Cslib.Quantum.prodState_apply, wS]
    split_ifs <;> simp
  exact ⟨heq, by rw [heq, Cslib.Quantum.norm_prodState]⟩

/-- **Exact discrete geometric-sum norm ratio (Appendix B, `main.tex:274`)**:
For any even grid size `N = 2 M` (`M ≥ 1`) and spacing `Δp > 0`, the full discrete warped profile
`w_0(k) = e^{-|k Δp|}` (`k ∈ {-M, ..., M - 1}`) and its nonnegative half (`k ∈ {0, ..., M - 1}`)
satisfy `1 ≤ ‖w_0‖₂ / ‖w_0|_{k ≥ 0}‖₂ ≤ √2`. -/
theorem expAbs_norm_ratio_bounds {M : ℕ} (hM : 1 ≤ M) {dp : ℝ} (hdp : 0 < dp) :
    let Spos : ℝ := ∑ k ∈ Finset.range M, Real.exp (-2 * (k : ℝ) * dp)
    let Sfull : ℝ := Spos + ∑ k ∈ Finset.range M, Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * dp)
    0 < Spos ∧ Spos ≤ Sfull ∧ Sfull ≤ 2 * Spos ∧
      1 ≤ Real.sqrt Sfull / Real.sqrt Spos ∧
      Real.sqrt Sfull / Real.sqrt Spos ≤ Real.sqrt 2 := by
  intro Spos Sfull
  have hSpos : 0 < Spos := by
    refine Finset.sum_pos (fun k _ ↦ Real.exp_pos _) ?_
    exact Finset.nonempty_range_iff.mpr (by omega)
  have hneg_nonneg : 0 ≤ ∑ k ∈ Finset.range M, Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * dp) :=
    Finset.sum_nonneg fun k _ ↦ (Real.exp_pos _).le
  have hneg_le : ∑ k ∈ Finset.range M, Real.exp (-2 * ((k + 1 : ℕ) : ℝ) * dp) ≤ Spos := by
    refine Finset.sum_le_sum fun k _ ↦ Real.exp_le_exp.mpr ?_
    push_cast
    nlinarith
  have hle1 : Spos ≤ Sfull := le_add_of_nonneg_right hneg_nonneg
  have hle2 : Sfull ≤ 2 * Spos := by linarith
  have hsqrt_pos : 0 < Real.sqrt Spos := Real.sqrt_pos.mpr hSpos
  refine ⟨hSpos, hle1, hle2, ?_, ?_⟩
  · rw [one_le_div hsqrt_pos]
    exact Real.sqrt_le_sqrt hle1
  · rw [div_le_iff₀ hsqrt_pos, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hle2

/-! ### Formalization-Notes Counterexamples (`README.md ## Formalization Notes`) -/

/-- **Counterexample 1 (non-PSD Hermitian `H`)**: For the `2 × 2` Hermitian matrix
`H = diag(-1, 0)` (which is Hermitian, as allowed by `main.tex:164, 166, 261`, but not positive
semidefinite) and initial state `u₀ = (1, 1)`, at `t = 1` the continuous warped-phase solution
`w(1, p) = (e^{-|p - 1|}, e^{-|p|})` satisfies:
1. Integral recovery (`main.tex:148, 233`) fails: `∫_0^∞ e^{-|p - 1|} dp = 2 - e^{-1} ≠ e^1`;
2. Factorization (`main.tex:268`) fails on `p > 0`: the ratio `w_0(1, p) / w_1(1, p)` is NOT
   constant in `p > 0` (`e^{1/2}` at `p = 1/2` vs `e^1` at `p = 1`). -/
theorem counterexample_non_posSemidef_warped_recovery :
    let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(-1 : ℂ), (0 : ℂ)]
    H.IsHermitian ∧ ¬ H.PosSemidef ∧
      ((∫ p in Set.Ioi (0 : ℝ), Real.exp (-|p - 1|)) ≠ Real.exp 1) ∧
      (Real.exp (-|(1 / 2 : ℝ) - 1|) / Real.exp (-(1 / 2 : ℝ)) ≠
        Real.exp (-|(1 : ℝ) - 1|) / Real.exp (-(1 : ℝ))) := by
  intro H
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [H, conjTranspose_apply]
  · intro hpsd
    have h0 := hpsd.re_dotProduct_nonneg ![1, 0]
    simp [H, dotProduct, mulVec, Fin.sum_univ_two] at h0
    norm_num at h0
  · have hsplit : (∫ p in Set.Ioi (0 : ℝ), Real.exp (-|p - 1|)) =
        (∫ p in Set.Ioc (0 : ℝ) 1, Real.exp (p - 1)) +
        (∫ p in Set.Ioi (1 : ℝ), Real.exp (-(p - 1))) := by
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
        ext x
        simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro hx
          by_cases h1 : x ≤ 1
          · exact Or.inl ⟨hx, h1⟩
          · exact Or.inr (lt_of_not_ge h1)
        · rintro (⟨hx, _⟩ | hx) <;> linarith
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) 1) (Set.Ioi 1) :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ not_lt_of_ge h1.2 h2
      have hint1 : IntegrableOn (fun p : ℝ ↦ Real.exp (-|p - 1|)) (Set.Ioc 0 1) :=
        (Real.continuous_exp.comp
          ((continuous_id.sub continuous_const).abs.neg)).continuousOn.integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self
      have hint2 : IntegrableOn (fun p : ℝ ↦ Real.exp (-|p - 1|)) (Set.Ioi 1) := by
        have hcomp : IntegrableOn (fun p : ℝ ↦ Real.exp (-(p - 1))) (Set.Ioi 1) := by
          have h : IntegrableOn (fun p : ℝ ↦ Real.exp (-p) * Real.exp 1) (Set.Ioi 1) :=
            (integrableOn_exp_neg_Ioi (1 : ℝ)).mul_const (Real.exp 1)
          refine h.congr_fun (fun p _ ↦ ?_) measurableSet_Ioi
          dsimp only
          rw [← Real.exp_add]
          congr 1
          ring
        refine hcomp.congr_fun (fun p hp ↦ ?_) measurableSet_Ioi
        have hpos : 0 < p - 1 := sub_pos.mpr hp
        rw [abs_of_pos hpos]
      rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2]
      congr 1
      · refine setIntegral_congr_fun measurableSet_Ioc fun p hp ↦ ?_
        have hle : p - 1 ≤ 0 := sub_nonpos.mpr hp.2
        rw [abs_of_nonpos hle, neg_neg]
      · refine setIntegral_congr_fun measurableSet_Ioi fun p hp ↦ ?_
        rw [abs_of_pos (sub_pos.mpr hp)]
    have hval1 : (∫ p in Set.Ioc (0 : ℝ) 1, Real.exp (p - 1)) = 1 - Real.exp (-1) := by
      rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun p : ℝ ↦ Real.exp (p - 1)) (f' := fun p : ℝ ↦ Real.exp (p - 1))
        (fun p _ ↦ by simpa using ((hasDerivAt_id p).sub_const 1).exp)
        ((Real.continuous_exp.comp (continuous_id.sub continuous_const)).intervalIntegrable 0 1)
      rw [hftc]
      simp
    have hval2 : (∫ p in Set.Ioi (1 : ℝ), Real.exp (-(p - 1))) = 1 := by
      have heq : ∀ p : ℝ, Real.exp (-(p - 1)) = Real.exp (-p) * Real.exp 1 := by
        intro p
        rw [← Real.exp_add]
        congr 1
        ring
      simp_rw [heq]
      rw [integral_mul_const, integral_exp_neg_Ioi, ← Real.exp_add]
      simp
    rw [hsplit, hval1, hval2]
    have he : 2 < Real.exp 1 := by
      have h1 := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have heinv : 0 < Real.exp (-1) := Real.exp_pos (-1)
    linarith
  · have h1 : Real.exp (-|(1 / 2 : ℝ) - 1|) / Real.exp (-(1 / 2 : ℝ)) = 1 := by
      have habs : |(1 / 2 : ℝ) - 1| = 1 / 2 := by norm_num
      rw [habs, div_self (Real.exp_pos _).ne']
    have h2 : Real.exp (-|(1 : ℝ) - 1|) / Real.exp (-(1 : ℝ)) = Real.exp 1 := by
      simp [Real.exp_neg]
    rw [h1, h2]
    exact ne_of_lt (Real.one_lt_exp_iff.mpr (by norm_num))

end Papers.arxiv_2212_13969
