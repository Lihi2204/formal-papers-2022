/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryuji Takagi, Hiroyasu Tajima, Mile Gu,
   "Universal Sampling Lower Bounds for Quantum Error Mitigation", arXiv:2208.09178,
   https://arxiv.org/abs/2208.09178, DOI: https://doi.org/10.1103/PhysRevLett.131.210602.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09178.QuantumTools
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Normalized Entropy Functional, Log-Schur Inequality, and Divided-Difference Bound

This module establishes the first two ingredients of the Ball–Carlen–Lieb (`q = 2`) entropy
inequality needed for the `M`-qubit depolarizing contraction bound (Appendix D, eq. (793)):

1. The homogeneous degree-2 entropy functional `phiEnt` and its invariance/scaling properties.
2. **Log-Schur entropy inequality** (`log_schur_entropy_le`): via Hadamard's three-lines theorem
   (`Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'`), for any positive
   probability vector `μ` and any Hermitian matrix `Q` with `Tr(Q^2) = 1`,
   `∑_{i,j} |Q_{ij}|^2 ln ((μ_i + μ_j) / 2) ≤ -(Q * Q).vonNeumannEntropy`.
3. **Scalar divided-difference bound** (`divDiffMulLog_le`): for all `x, y > 0`,
   `(x ln x - y ln y) / (x - y) ≤ 1 + (1 / 2) ln ((x^2 + y^2) / 2)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09178

open scoped Matrix MatrixOrder ComplexOrder ComplexConjugate
open Matrix Cslib.Quantum Filter Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Unitary Invariance of `vonNeumannEntropy` and Normalized Entropy Functional `phiEnt` -/

/-- Unitary conjugation preserves von Neumann entropy of Hermitian matrices. -/
theorem vonNeumannEntropy_conj_unitary {A U : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hU : U ∈ unitaryGroup ι ℂ) :
    (U * A * Uᴴ).vonNeumannEntropy = A.vonNeumannEntropy := by
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hU'' : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hUAU : (U * A * Uᴴ).IsHermitian := by
    unfold Matrix.IsHermitian
    simp only [conjTranspose_mul, conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  have hmul : (U * A * Uᴴ) * U = U * A := by
    rw [Matrix.mul_assoc, hU', Matrix.mul_one]
  have hcfc_mul := hUAU.cfc_mul_eq_mul_cfc hA hmul Real.negMulLog
  have hcfc : cfc Real.negMulLog (U * A * Uᴴ) = U * cfc Real.negMulLog A * Uᴴ := by
    calc
      cfc Real.negMulLog (U * A * Uᴴ)
        = cfc Real.negMulLog (U * A * Uᴴ) * (U * Uᴴ) := by rw [hU'', Matrix.mul_one]
      _ = (cfc Real.negMulLog (U * A * Uᴴ) * U) * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * cfc Real.negMulLog A * Uᴴ := by rw [hcfc_mul]
  rw [Matrix.vonNeumannEntropy_def, Matrix.vonNeumannEntropy_def, hcfc,
    Matrix.trace_mul_cycle, hU', Matrix.one_mul]

/-- The homogeneous degree-2 entropy functional
`Φ(A) = -S(A^2) - Tr(A^2) ln Tr(A^2) = Tr(A^2 ln(A^2 / Tr(A^2)))`. -/
@[expose] def phiEnt (A : Matrix ι ι ℂ) : ℝ :=
  -(A * A).vonNeumannEntropy - (A * A).trace.re * Real.log ((A * A).trace.re)

theorem phiEnt_eq_neg_entropy_sub (A : Matrix ι ι ℂ) :
    phiEnt A = -(A * A).vonNeumannEntropy - (A * A).trace.re * Real.log ((A * A).trace.re) := rfl

/-- `phiEnt` is invariant under unitary conjugation of Hermitian matrices. -/
theorem phiEnt_conj_unitary {A U : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hU : U ∈ unitaryGroup ι ℂ) :
    phiEnt (U * A * Uᴴ) = phiEnt A := by
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hsq : (U * A * Uᴴ) * (U * A * Uᴴ) = U * (A * A) * Uᴴ := by
    calc
      (U * A * Uᴴ) * (U * A * Uᴴ) = U * A * (Uᴴ * U) * A * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (A * A) * Uᴴ := by rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have htr : ((U * A * Uᴴ) * (U * A * Uᴴ)).trace = (A * A).trace := by
    rw [hsq, Matrix.trace_mul_cycle, hU', Matrix.one_mul]
  have hA2 : (A * A).IsHermitian := by
    unfold Matrix.IsHermitian; rw [conjTranspose_mul, hA.eq]
  unfold phiEnt
  rw [htr, hsq, vonNeumannEntropy_conj_unitary hA2 hU]

/-- `phiEnt` of a matrix with `Tr(A^2) = 1` equals `-(A * A).vonNeumannEntropy`. -/
theorem phiEnt_of_trace_sq_eq_one {A : Matrix ι ι ℂ} (h1 : (A * A).trace.re = 1) :
    phiEnt A = -(A * A).vonNeumannEntropy := by
  unfold phiEnt
  rw [h1, Real.log_one, mul_zero, sub_zero]

/-- `phiEnt` of `0` is `0`. -/
theorem phiEnt_zero : phiEnt (0 : Matrix ι ι ℂ) = 0 := by
  unfold phiEnt
  simp [Matrix.vonNeumannEntropy_zero]

/-- Scaling identity: for a nonnegative scalar `c ≥ 0` and Hermitian `A`,
`phiEnt ((c : ℂ) • A) = c ^ 2 * phiEnt A`. -/
theorem phiEnt_smul_of_nonneg {A : Matrix ι ι ℂ} {c : ℝ} (hA : A.IsHermitian) (hc : 0 ≤ c) :
    phiEnt ((c : ℂ) • A) = c ^ 2 * phiEnt A := by
  by_cases hc0 : c = 0
  · subst hc0; simp [phiEnt_zero]
  have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm hc0)
  have hA2_psd : (A * A).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self A
    rwa [hA.eq] at h
  have hsq : ((c : ℂ) • A) * ((c : ℂ) • A) = (c ^ 2 : ℝ) • (A * A) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    ring
  have htr : ((c ^ 2 : ℝ) • (A * A)).trace.re = c ^ 2 * (A * A).trace.re := by
    have hsm : (c ^ 2 : ℝ) • (A * A) = ((c ^ 2 : ℝ) : ℂ) • (A * A) := by
      ext i j; simp [Complex.real_smul]
    rw [hsm, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hvn : ((c ^ 2 : ℝ) • (A * A)).vonNeumannEntropy =
      c ^ 2 * (A * A).vonNeumannEntropy - c ^ 2 * Real.log (c ^ 2) * (A * A).trace.re := by
    have h := hA2_psd.isHermitian.vonNeumannEntropy_smul (c ^ 2)
    simp only [Real.negMulLog, RCLike.re_to_complex] at h
    linarith
  unfold phiEnt
  rw [hsq, hvn, htr]
  by_cases htr0 : (A * A).trace.re = 0
  · rw [htr0]; ring
  · have htr_nn : 0 ≤ (A * A).trace.re := (Complex.nonneg_iff.mp hA2_psd.trace_nonneg).1
    have htr_pos : 0 < (A * A).trace.re := lt_of_le_of_ne htr_nn (Ne.symm htr0)
    rw [Real.log_mul (ne_of_gt (sq_pos_of_pos hcpos)) (ne_of_gt htr_pos)]
    ring

/-! ### Step 1: Log-Schur Entropy Inequality via Hadamard Three-Lines Theorem -/

omit [DecidableEq ι] in
/-- Hilbert–Schmidt trace formula for a Hermitian matrix: `∑_{i,j} |Q_{ij}|^2 = Tr(Q^2).re`. -/
theorem sum_normSq_eq_trace_sq {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian) :
    ∑ i, ∑ j, Complex.normSq (Q i j) = (Q * Q).trace.re := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hji : Q j i = star (Q i j) := by
    have := congrFun (congrFun hQ.eq j) i
    simpa [Matrix.conjTranspose_apply] using this.symm
  rw [hji, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- **Log-Schur entropy inequality**: for any positive probability vector `μ` (`μ_i > 0`,
`∑_i μ_i = 1`) and any Hermitian matrix `Q` with `Tr(Q^2) = 1`,
`∑_{i,j} |Q_{ij}|^2 ln ((μ_i + μ_j) / 2) ≤ -(Q * Q).vonNeumannEntropy`. -/
theorem log_schur_entropy_le {μ : ι → ℝ} (hμ_pos : ∀ i, 0 < μ i) (hμ_sum : ∑ i, μ i = 1)
    {Q : Matrix ι ι ℂ} (hQ : Q.IsHermitian) (hQ_tr : (Q * Q).trace.re = 1) :
    ∑ i, ∑ j, Complex.normSq (Q i j) * Real.log ((μ i + μ j) / 2) ≤
      -(Q * Q).vonNeumannEntropy := by
  let U : Matrix ι ι ℂ := (hQ.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hQ.eigenvectorUnitary.2
  have hU'U : Uᴴ * U = 1 := Unitary.coe_star_mul_self hQ.eigenvectorUnitary
  let q : ι → ℝ := hQ.eigenvalues
  have hspec : Q = U * diagonal (fun k => (q k : ℂ)) * Uᴴ := by
    simpa [U, q, Unitary.conjStarAlgAut_apply, Function.comp_def,
      Matrix.star_eq_conjTranspose] using hQ.spectral_theorem
  have hsq_spec : Q * Q = U * diagonal (fun k => ((q k ^ 2 : ℝ) : ℂ)) * Uᴴ := by
    conv_lhs => rw [hspec]
    have hmid : (U * diagonal (fun k => (q k : ℂ)) * Uᴴ) *
        (U * diagonal (fun k => (q k : ℂ)) * Uᴴ) =
        U * (diagonal (fun k => (q k : ℂ)) * ((Uᴴ * U) *
          diagonal (fun k => (q k : ℂ)))) * Uᴴ := by simp only [Matrix.mul_assoc]
    rw [hmid, hU'U, Matrix.one_mul, diagonal_mul_diagonal]
    congr 3; funext k; push_cast; ring
  have hs_sum : ∑ k, q k ^ 2 = 1 := by
    have htr : (Q * Q).trace = ∑ k, ((q k ^ 2 : ℝ) : ℂ) := by
      rw [hsq_spec, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, trace_diagonal]
    have hre := congrArg Complex.re htr
    rw [hQ_tr, Complex.re_sum] at hre
    have hsimp : ∑ k, ((q k ^ 2 : ℝ) : ℂ).re = ∑ k, q k ^ 2 :=
      Finset.sum_congr rfl fun k _ => Complex.ofReal_re _
    linarith
  have hvn_eq : -(Q * Q).vonNeumannEntropy = ∑ k, q k ^ 2 * Real.log (q k ^ 2) := by
    have hQ2_cfc : Q * Q = cfc (fun x : ℝ => x ^ 2) Q := by
      have h1 : Q * Q = Q ^ 2 := (sq Q).symm
      rw [h1, ← cfc_pow_id (R := ℝ) Q 2 hQ.isSelfAdjoint]
    rw [Matrix.vonNeumannEntropy_def, hQ2_cfc,
      ← cfc_comp' Real.negMulLog (fun x : ℝ => x ^ 2) Q
        (by fun_prop) (by fun_prop) hQ.isSelfAdjoint,
      hQ.trace_cfc, RCLike.re_to_complex, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    change -((Real.negMulLog (q k ^ 2) : ℝ) : ℂ).re = q k ^ 2 * Real.log (q k ^ 2)
    rw [Complex.ofReal_re, Real.negMulLog]; ring
  have hμ_le1 : ∀ i, μ i ≤ 1 := fun i => by
    have hle := Finset.single_le_sum (f := μ) (fun k _ => le_of_lt (hμ_pos k)) (Finset.mem_univ i)
    linarith
  have hm_pos : ∀ i j, 0 < (μ i + μ j) / 2 := fun i j => by linarith [hμ_pos i, hμ_pos j]
  have hm_le1 : ∀ i j, (μ i + μ j) / 2 ≤ 1 := fun i j => by linarith [hμ_le1 i, hμ_le1 j]
  let S : Finset ι := Finset.univ.filter fun k => q k ≠ 0
  have hS_sum : ∑ k ∈ S, q k ^ 2 = 1 := by
    rw [← hs_sum]
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    have hqk : q k = 0 := by simpa [S] using hk
    rw [hqk, zero_pow two_ne_zero]
  have hS_nonempty : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hS_sum
    norm_num at hS_sum
  -- Key interpolation inequality for every `θ ∈ (0, 1)` via Hadamard's three-lines theorem
  have hinterp : ∀ θ : ℝ, 0 < θ → θ < 1 →
      ∑ i, ∑ j, Real.exp (θ * Real.log ((μ i + μ j) / 2)) * Complex.normSq (Q i j) ≤
        Real.exp ((1 - θ) * Real.log (∑ k ∈ S, Real.exp ((1 / (1 - θ)) * Real.log (q k ^ 2)))) := by
    intro θ hθ0 hθ1
    have h1θ : 0 < 1 - θ := by linarith
    let Aθ : ℝ := ∑ i, ∑ j, Real.exp (θ * Real.log ((μ i + μ j) / 2)) * Complex.normSq (Q i j)
    let Bθ : ℝ := ∑ k ∈ S, Real.exp ((1 / (1 - θ)) * Real.log (q k ^ 2))
    have hBθ_pos : 0 < Bθ := Finset.sum_pos (fun k _ => Real.exp_pos _) hS_nonempty
    let C : ℝ := Real.exp (((1 - θ) / 2) * Real.log Bθ)
    have hC_pos : 0 < C := Real.exp_pos _
    have hAθ_pos : 0 < Aθ := by
      have hQ_norm_sum : ∑ i, ∑ j, Complex.normSq (Q i j) = 1 := by
        rw [sum_normSq_eq_trace_sq hQ, hQ_tr]
      have hex : ∃ i j, 0 < Complex.normSq (Q i j) := by
        by_contra hno
        push Not at hno
        have hzero : ∑ i, ∑ j, Complex.normSq (Q i j) = 0 :=
          Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
            le_antisymm (hno i j) (Complex.normSq_nonneg _)
        linarith
      obtain ⟨i₀, j₀, hij₀⟩ := hex
      have h1 : Real.exp (θ * Real.log ((μ i₀ + μ j₀) / 2)) * Complex.normSq (Q i₀ j₀) ≤
          ∑ j, Real.exp (θ * Real.log ((μ i₀ + μ j) / 2)) * Complex.normSq (Q i₀ j) :=
        Finset.single_le_sum
          (f := fun j => Real.exp (θ * Real.log ((μ i₀ + μ j) / 2)) * Complex.normSq (Q i₀ j))
          (fun j _ => mul_nonneg (le_of_lt (Real.exp_pos _)) (Complex.normSq_nonneg _))
          (Finset.mem_univ j₀)
      have h2 : (∑ j, Real.exp (θ * Real.log ((μ i₀ + μ j) / 2)) * Complex.normSq (Q i₀ j)) ≤
          Aθ :=
        Finset.single_le_sum
          (f := fun i => ∑ j, Real.exp (θ * Real.log ((μ i + μ j) / 2)) * Complex.normSq (Q i j))
          (fun i _ => Finset.sum_nonneg fun j _ =>
            mul_nonneg (le_of_lt (Real.exp_pos _)) (Complex.normSq_nonneg _))
          (Finset.mem_univ i₀)
      exact lt_of_lt_of_le (mul_pos (Real.exp_pos _) hij₀) (h1.trans h2)
    let normS : ℝ := Real.sqrt Aθ
    have hnormS_pos : 0 < normS := Real.sqrt_pos.mpr hAθ_pos
    let W : Matrix ι ι ℂ := Matrix.of fun i j =>
      ((Real.exp ((θ / 2) * Real.log ((μ i + μ j) / 2)) / normS : ℝ) : ℂ) * Q i j
    have hW_norm : ∑ i, ∑ j, Complex.normSq (W i j) = 1 := by
      have hterm : ∀ i j, Complex.normSq (W i j) =
          (Real.exp (θ * Real.log ((μ i + μ j) / 2)) * Complex.normSq (Q i j)) / Aθ := by
        intro i j
        simp only [W, Matrix.of_apply, map_mul, Complex.normSq_ofReal]
        have hexp : Real.exp ((θ / 2) * Real.log ((μ i + μ j) / 2)) *
            Real.exp ((θ / 2) * Real.log ((μ i + μ j) / 2)) =
            Real.exp (θ * Real.log ((μ i + μ j) / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hns : normS * normS = Aθ := Real.mul_self_sqrt (le_of_lt hAθ_pos)
        calc
          (Real.exp ((θ / 2) * Real.log ((μ i + μ j) / 2)) / normS) *
              (Real.exp ((θ / 2) * Real.log ((μ i + μ j) / 2)) / normS) * Complex.normSq (Q i j)
            = (Real.exp ((θ / 2) * Real.log ((μ i + μ j) / 2)) *
                Real.exp ((θ / 2) * Real.log ((μ i + μ j) / 2))) /
                (normS * normS) * Complex.normSq (Q i j) := by ring
          _ = (Real.exp (θ * Real.log ((μ i + μ j) / 2)) * Complex.normSq (Q i j)) / Aθ := by
              rw [hexp, hns]; ring
      simp_rw [hterm, ← Finset.sum_div]
      exact div_self (ne_of_gt hAθ_pos)
    let sgn : ι → ℝ := fun k => if 0 ≤ q k then 1 else -1
    have hsgn_mul : ∀ k, sgn k * |q k| = q k := fun k => by
      by_cases h : 0 ≤ q k
      · simp [sgn, h, abs_of_nonneg h]
      · simp [sgn, h, abs_of_neg (not_le.mp h)]
    let dval : ℂ → ι → ℂ := fun z k =>
      if q k = 0 then 0
      else Complex.exp (((1 - z) / ((1 - θ : ℝ) : ℂ)) * (Real.log (|q k| / C) : ℂ)) * (sgn k : ℂ)
    let Qz : ℂ → Matrix ι ι ℂ := fun z => U * diagonal (dval z) * Uᴴ
    let F : ℂ → ℂ := fun z =>
      ∑ i, ∑ j, star (W i j) *
        (Complex.exp ((z / 2) * (Real.log ((μ i + μ j) / 2) : ℂ)) * Qz z i j)
    have hQz_entry : ∀ z i j, Qz z i j = ∑ k, U i k * dval z k * star (U j k) := fun z i j => by
      have hUd : ∀ r k, (U * diagonal (dval z)) r k = U r k * dval z k := fun r k =>
        Matrix.mul_diagonal _ _ r k
      simp only [Qz, Matrix.mul_apply, hUd, Matrix.conjTranspose_apply]
    have hF_diff : Differentiable ℂ F := by
      have hdval : ∀ k, Differentiable ℂ (fun z => dval z k) := fun k => by
        by_cases hk : q k = 0
        · simp only [dval, hk, ↓reduceIte]; exact differentiable_const 0
        · simp only [dval, hk, ↓reduceIte]; fun_prop
      have hQz : ∀ i j, Differentiable ℂ (fun z => Qz z i j) := fun i j => by
        simp_rw [hQz_entry]
        exact Differentiable.fun_sum fun k _ => by have := hdval k; fun_prop
      refine Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ => ?_
      have := hQz i j; fun_prop
    have hdval_norm : ∀ (z : ℂ) (k : ι),
        ‖dval z k‖ = if q k = 0 then 0 else
          Real.exp (((1 - z.re) / (1 - θ)) * Real.log (|q k| / C)) := by
      intro z k
      by_cases hk : q k = 0
      · simp [dval, hk]
      · simp only [dval, hk, ↓reduceIte, norm_mul, Complex.norm_exp]
        have hsgn_n : ‖(sgn k : ℂ)‖ = 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          by_cases h : 0 ≤ q k <;> simp [sgn, h]
        rw [hsgn_n, mul_one]
        congr 1
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]
    have hF_bdd : BddAbove ((norm ∘ F) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
      let M : ℝ := ∑ i, ∑ j, ‖W i j‖ *
        ∑ k, ‖U i k‖ * ‖U j k‖ *
          (if q k = 0 then 0 else max 1 (Real.exp ((1 / (1 - θ)) * Real.log (|q k| / C))))
      refine ⟨M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hz0 : 0 ≤ z.re := hz.1
      have hz1 : z.re ≤ 1 := hz.2
      change ‖F z‖ ≤ M
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_mul, norm_star, Complex.norm_exp]
      have hexp_le1 : Real.exp (((z / 2) * (Real.log ((μ i + μ j) / 2) : ℂ)).re) ≤ 1 := by
        have hre : ((z / 2) * (Real.log ((μ i + μ j) / 2) : ℂ)).re =
            (z.re / 2) * Real.log ((μ i + μ j) / 2) := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          simp
        rw [hre]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (by linarith)
          (Real.log_nonpos (le_of_lt (hm_pos i j)) (hm_le1 i j)))
      have hQz_le : ‖Qz z i j‖ ≤ ∑ k, ‖U i k‖ * ‖U j k‖ *
          (if q k = 0 then 0 else max 1 (Real.exp ((1 / (1 - θ)) * Real.log (|q k| / C)))) := by
        rw [hQz_entry]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_mul, norm_mul, norm_star, hdval_norm]
        by_cases hk : q k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          have hle : Real.exp (((1 - z.re) / (1 - θ)) * Real.log (|q k| / C)) ≤
              max 1 (Real.exp ((1 / (1 - θ)) * Real.log (|q k| / C))) := by
            by_cases hlog : Real.log (|q k| / C) ≤ 0
            · exact (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
                (div_nonneg (by linarith) (le_of_lt h1θ)) hlog)).trans (le_max_left _ _)
            · push Not at hlog
              have hdiv : (1 - z.re) / (1 - θ) ≤ 1 / (1 - θ) :=
                div_le_div_of_nonneg_right (by linarith) (le_of_lt h1θ)
              exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hdiv (le_of_lt hlog))).trans
                (le_max_right _ _)
          have hnn : 0 ≤ ‖U i k‖ * ‖U j k‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
          calc
            ‖U i k‖ * Real.exp (((1 - z.re) / (1 - θ)) * Real.log (|q k| / C)) * ‖U j k‖
              = ‖U i k‖ * ‖U j k‖ * Real.exp (((1 - z.re) / (1 - θ)) * Real.log (|q k| / C)) := by
                ring
            _ ≤ ‖U i k‖ * ‖U j k‖ * max 1 (Real.exp ((1 / (1 - θ)) * Real.log (|q k| / C))) :=
                mul_le_mul_of_nonneg_left hle hnn
      have h1 : Real.exp (((z / 2) * (Real.log ((μ i + μ j) / 2) : ℂ)).re) * ‖Qz z i j‖ ≤
          ‖Qz z i j‖ := mul_le_of_le_one_left (norm_nonneg _) hexp_le1
      exact mul_le_mul_of_nonneg_left (h1.trans hQz_le) (norm_nonneg _)
    have hCS : ∀ X : ι → ι → ℂ, (∑ i, ∑ j, Complex.normSq (X i j)) ≤ 1 →
        ‖∑ i, ∑ j, star (W i j) * X i j‖ ≤ 1 := by
      intro X hX
      have h1 : ‖∑ i, ∑ j, star (W i j) * X i j‖ ≤ ∑ i, ∑ j, ‖W i j‖ * ‖X i j‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [norm_mul, norm_star]
      have h2 : (∑ i, ∑ j, ‖W i j‖ * ‖X i j‖) ^ 2 ≤
          (∑ i, ∑ j, ‖W i j‖ ^ 2) * (∑ i, ∑ j, ‖X i j‖ ^ 2) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
          (fun p => ‖W p.1 p.2‖) (fun p => ‖X p.1 p.2‖)
        simpa only [Fintype.sum_prod_type] using h
      have hW2 : ∑ i, ∑ j, ‖W i j‖ ^ 2 = 1 := by
        simpa only [← Complex.normSq_eq_norm_sq] using hW_norm
      have hX2 : ∑ i, ∑ j, ‖X i j‖ ^ 2 ≤ 1 := by
        simpa only [← Complex.normSq_eq_norm_sq] using hX
      have hsq_le : (∑ i, ∑ j, ‖W i j‖ * ‖X i j‖) ^ 2 ≤ 1 := by
        rw [hW2, one_mul] at h2; exact h2.trans hX2
      have hsum_nn : 0 ≤ ∑ i, ∑ j, ‖W i j‖ * ‖X i j‖ :=
        Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
          mul_nonneg (norm_nonneg (W i j)) (norm_nonneg (X i j))
      have hsum_le1 : ∑ i, ∑ j, ‖W i j‖ * ‖X i j‖ ≤ 1 := by nlinarith
      exact h1.trans hsum_le1
    have hbound0 : ∀ z ∈ Complex.re ⁻¹' {0}, ‖F z‖ ≤ 1 := by
      intro z hz
      have hz0 : z.re = 0 := hz
      refine hCS (fun i j => Complex.exp ((z / 2) * (Real.log ((μ i + μ j) / 2) : ℂ)) * Qz z i j) ?_
      have hexp1 : ∀ i j, Complex.normSq
          (Complex.exp ((z / 2) * (Real.log ((μ i + μ j) / 2) : ℂ))) = 1 := fun i j => by
        rw [Complex.normSq_eq_norm_sq, Complex.norm_exp]
        have hre : ((z / 2) * (Real.log ((μ i + μ j) / 2) : ℂ)).re = 0 := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          simp [hz0]
        rw [hre, Real.exp_zero, one_pow]
      have hsum_eq : ∑ i, ∑ j, Complex.normSq
          (Complex.exp ((z / 2) * (Real.log ((μ i + μ j) / 2) : ℂ)) * Qz z i j) =
          ∑ k, Complex.normSq (dval z k) := by
        have h1 : ∀ i j, Complex.normSq
            (Complex.exp ((z / 2) * (Real.log ((μ i + μ j) / 2) : ℂ)) * Qz z i j) =
            Complex.normSq (Qz z i j) := fun i j => by rw [map_mul, hexp1, one_mul]
        simp_rw [h1]
        have htr : (Qz z * (Qz z)ᴴ).trace = ∑ k, (Complex.normSq (dval z k) : ℂ) := by
          have hprod : Qz z * (Qz z)ᴴ =
              U * diagonal (fun k => (Complex.normSq (dval z k) : ℂ)) * Uᴴ := by
            simp only [Qz, conjTranspose_mul, conjTranspose_conjTranspose,
              Matrix.diagonal_conjTranspose]
            calc
              U * diagonal (dval z) * Uᴴ * (U * (diagonal (star (dval z)) * Uᴴ))
                = U * (diagonal (dval z) * ((Uᴴ * U) * diagonal (star (dval z)))) * Uᴴ := by
                  simp only [Matrix.mul_assoc]
              _ = U * diagonal (fun k => (Complex.normSq (dval z k) : ℂ)) * Uᴴ := by
                  rw [hU'U, Matrix.one_mul, diagonal_mul_diagonal]
                  congr 3; funext k; simp [Complex.mul_conj]
          rw [hprod, Matrix.trace_mul_cycle, hU'U, Matrix.one_mul, trace_diagonal]
        have htr2 : (Qz z * (Qz z)ᴴ).trace.re = ∑ i, ∑ j, Complex.normSq (Qz z i j) := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
            Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        rw [← htr2, htr, Complex.re_sum]
        simp
      rw [hsum_eq]
      have hdk : ∀ k, Complex.normSq (dval z k) =
          if q k = 0 then 0 else Real.exp ((1 / (1 - θ)) * Real.log (q k ^ 2)) / Bθ := by
        intro k
        rw [Complex.normSq_eq_norm_sq, hdval_norm, hz0, sub_zero]
        by_cases hk : q k = 0
        · simp [hk]
        · simp only [hk, ↓reduceIte]
          have hqpos : 0 < |q k| := abs_pos.mpr hk
          rw [← Real.exp_nat_mul]
          have hlog : Real.log (|q k| / C) =
              (1 / 2) * Real.log (q k ^ 2) - ((1 - θ) / 2) * Real.log Bθ := by
            rw [Real.log_div (ne_of_gt hqpos) (ne_of_gt hC_pos)]
            have h1 : Real.log |q k| = (1 / 2) * Real.log (q k ^ 2) := by
              rw [← sq_abs (q k), Real.log_pow]; push_cast; ring
            have h2 : Real.log C = ((1 - θ) / 2) * Real.log Bθ := Real.log_exp _
            linarith
          rw [hlog]
          have halg : (2 : ℕ) * ((1 / (1 - θ)) * ((1 / 2) * Real.log (q k ^ 2) -
              ((1 - θ) / 2) * Real.log Bθ)) =
              (1 / (1 - θ)) * Real.log (q k ^ 2) - Real.log Bθ := by
            push_cast
            field_simp [ne_of_gt h1θ]
          rw [halg, Real.exp_sub, Real.exp_log hBθ_pos]
      simp_rw [hdk]
      have hfilt : (∑ k : ι, if q k = 0 then (0 : ℝ) else
          Real.exp ((1 / (1 - θ)) * Real.log (q k ^ 2)) / Bθ) =
          (∑ k ∈ S, Real.exp ((1 / (1 - θ)) * Real.log (q k ^ 2))) / Bθ := by
        rw [Finset.sum_div, Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : q k = 0 <;> simp [hk]
      rw [hfilt, div_self (ne_of_gt hBθ_pos)]
    have hbound1 : ∀ z ∈ Complex.re ⁻¹' {1}, ‖F z‖ ≤ 1 := by
      intro z hz
      have hz1 : z.re = 1 := hz
      refine hCS (fun i j => Complex.exp ((z / 2) * (Real.log ((μ i + μ j) / 2) : ℂ)) * Qz z i j) ?_
      have hexp1 : ∀ i j, Complex.normSq
          (Complex.exp ((z / 2) * (Real.log ((μ i + μ j) / 2) : ℂ))) = (μ i + μ j) / 2 := by
        intro i j
        rw [Complex.normSq_eq_norm_sq, Complex.norm_exp, ← Real.exp_nat_mul]
        have hre : ((z / 2) * (Real.log ((μ i + μ j) / 2) : ℂ)).re =
            (1 / 2) * Real.log ((μ i + μ j) / 2) := by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          simp [hz1]
        rw [hre]
        have halg : (2 : ℕ) * ((1 / 2) * Real.log ((μ i + μ j) / 2)) =
            Real.log ((μ i + μ j) / 2) := by push_cast; ring
        rw [halg, Real.exp_log (hm_pos i j)]
      have hd_le1 : ∀ k, Complex.normSq (dval z k) ≤ 1 := fun k => by
        rw [Complex.normSq_eq_norm_sq, hdval_norm, hz1, sub_self, zero_div, zero_mul, Real.exp_zero]
        by_cases hk : q k = 0 <;> simp [hk]
      have hrow_le1 : ∀ i, ∑ j, Complex.normSq (Qz z i j) ≤ 1 := by
        intro i
        have hprod : (Qz z * (Qz z)ᴴ) i i =
            ∑ k, (Complex.normSq (U i k) : ℂ) * (Complex.normSq (dval z k) : ℂ) := by
          have hm : Qz z * (Qz z)ᴴ =
              U * diagonal (fun k => (Complex.normSq (dval z k) : ℂ)) * Uᴴ := by
            simp only [Qz, conjTranspose_mul, conjTranspose_conjTranspose,
              Matrix.diagonal_conjTranspose]
            calc
              U * diagonal (dval z) * Uᴴ * (U * (diagonal (star (dval z)) * Uᴴ))
                = U * (diagonal (dval z) * ((Uᴴ * U) * diagonal (star (dval z)))) * Uᴴ := by
                  simp only [Matrix.mul_assoc]
              _ = U * diagonal (fun k => (Complex.normSq (dval z k) : ℂ)) * Uᴴ := by
                  rw [hU'U, Matrix.one_mul, diagonal_mul_diagonal]
                  congr 3; funext k; simp [Complex.mul_conj]
          rw [hm]
          have hUd : ∀ r k, (U * diagonal (fun k => (Complex.normSq (dval z k) : ℂ))) r k =
              U r k * (Complex.normSq (dval z k) : ℂ) := fun r k => Matrix.mul_diagonal _ _ _ _
          simp only [Matrix.mul_apply, hUd, Matrix.conjTranspose_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_right_comm, Complex.star_def, Complex.mul_conj]
        have hlhs : ((Qz z * (Qz z)ᴴ) i i).re = ∑ j, Complex.normSq (Qz z i j) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        have hUrow : ∑ k, Complex.normSq (U i k) = 1 := by
          have h1 : (U * Uᴴ) i i = 1 := by rw [hUU, Matrix.one_apply_eq]
          have h2 : ((U * Uᴴ) i i).re = ∑ k, Complex.normSq (U i k) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
          rw [← h2, h1, Complex.one_re]
        rw [← hlhs, hprod, Complex.re_sum]
        calc
          ∑ k, ((Complex.normSq (U i k) : ℂ) * (Complex.normSq (dval z k) : ℂ)).re
            = ∑ k, Complex.normSq (U i k) * Complex.normSq (dval z k) :=
              Finset.sum_congr rfl fun k _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re]
          _ ≤ ∑ k, Complex.normSq (U i k) * 1 :=
              Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_left (hd_le1 k) (Complex.normSq_nonneg _)
          _ = 1 := by simp [hUrow]
      have hcol_le1 : ∀ j, ∑ i, Complex.normSq (Qz z i j) ≤ 1 := by
        intro j
        have hprod : ((Qz z)ᴴ * Qz z) j j =
            ∑ k, (Complex.normSq (U j k) : ℂ) * (Complex.normSq (dval z k) : ℂ) := by
          have hm : (Qz z)ᴴ * Qz z =
              U * diagonal (fun k => (Complex.normSq (dval z k) : ℂ)) * Uᴴ := by
            simp only [Qz, conjTranspose_mul, conjTranspose_conjTranspose,
              Matrix.diagonal_conjTranspose]
            calc
              U * (diagonal (star (dval z)) * Uᴴ) * (U * diagonal (dval z) * Uᴴ)
                = U * (diagonal (star (dval z)) * ((Uᴴ * U) * diagonal (dval z))) * Uᴴ := by
                  simp only [Matrix.mul_assoc]
              _ = U * diagonal (fun k => (Complex.normSq (dval z k) : ℂ)) * Uᴴ := by
                  rw [hU'U, Matrix.one_mul, diagonal_mul_diagonal]
                  congr 3; funext k; simp [mul_comm, Complex.mul_conj]
          rw [hm]
          have hUd : ∀ r k, (U * diagonal (fun k => (Complex.normSq (dval z k) : ℂ))) r k =
              U r k * (Complex.normSq (dval z k) : ℂ) := fun r k => Matrix.mul_diagonal _ _ _ _
          simp only [Matrix.mul_apply, hUd, Matrix.conjTranspose_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_right_comm, Complex.star_def, Complex.mul_conj]
        have hlhs : (((Qz z)ᴴ * Qz z) j j).re = ∑ i, Complex.normSq (Qz z i j) := by
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        have hUrow : ∑ k, Complex.normSq (U j k) = 1 := by
          have h1 : (U * Uᴴ) j j = 1 := by rw [hUU, Matrix.one_apply_eq]
          have h2 : ((U * Uᴴ) j j).re = ∑ k, Complex.normSq (U j k) := by
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
          rw [← h2, h1, Complex.one_re]
        rw [← hlhs, hprod, Complex.re_sum]
        calc
          ∑ k, ((Complex.normSq (U j k) : ℂ) * (Complex.normSq (dval z k) : ℂ)).re
            = ∑ k, Complex.normSq (U j k) * Complex.normSq (dval z k) :=
              Finset.sum_congr rfl fun k _ => by rw [← Complex.ofReal_mul, Complex.ofReal_re]
          _ ≤ ∑ k, Complex.normSq (U j k) * 1 :=
              Finset.sum_le_sum fun k _ =>
                mul_le_mul_of_nonneg_left (hd_le1 k) (Complex.normSq_nonneg _)
          _ = 1 := by simp [hUrow]
      have hterm : ∀ i j, Complex.normSq
          (Complex.exp ((z / 2) * (Real.log ((μ i + μ j) / 2) : ℂ)) * Qz z i j) =
          (1 / 2) * (μ i * Complex.normSq (Qz z i j)) +
            (1 / 2) * (μ j * Complex.normSq (Qz z i j)) := fun i j => by
        rw [map_mul, hexp1]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hpart1 : ∑ i, μ i * ∑ j, Complex.normSq (Qz z i j) ≤ 1 := by
        calc
          ∑ i, μ i * ∑ j, Complex.normSq (Qz z i j)
            ≤ ∑ i, μ i * 1 :=
              Finset.sum_le_sum fun i _ =>
                mul_le_mul_of_nonneg_left (hrow_le1 i) (le_of_lt (hμ_pos i))
          _ = 1 := by simp [hμ_sum]
      have hpart2 : ∑ i, ∑ j, μ j * Complex.normSq (Qz z i j) ≤ 1 := by
        rw [Finset.sum_comm]
        calc
          ∑ j, ∑ i, μ j * Complex.normSq (Qz z i j)
            = ∑ j, μ j * ∑ i, Complex.normSq (Qz z i j) :=
              Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ j, μ j * 1 :=
              Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hcol_le1 j) (le_of_lt (hμ_pos j))
          _ = 1 := by simp [hμ_sum]
      linarith
    have hθ_mem : (θ : ℂ) ∈ Complex.HadamardThreeLines.verticalClosedStrip 0 1 := by
      refine ⟨?_, ?_⟩ <;> simp [le_of_lt hθ0, le_of_lt hθ1]
    have hHadamard := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁'
      F hθ_mem hF_diff.diffContOnCl hF_bdd hbound0 hbound1
    simp only [Complex.ofReal_re, Real.one_rpow, mul_one] at hHadamard
    have hQθ : Qz (θ : ℂ) = ((C⁻¹ : ℝ) : ℂ) • Q := by
      have hdθ : dval (θ : ℂ) = fun k => ((C⁻¹ * q k : ℝ) : ℂ) := by
        funext k
        by_cases hk : q k = 0
        · simp [dval, hk]
        · simp only [dval, hk, ↓reduceIte]
          have hdiv : (1 - (θ : ℂ)) / ((1 - θ : ℝ) : ℂ) = 1 := by
            have hne : ((1 - θ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt h1θ)
            rw [← Complex.ofReal_one, ← Complex.ofReal_sub, div_self hne, Complex.ofReal_one]
          rw [hdiv, one_mul, ← Complex.ofReal_exp, Real.exp_log (div_pos (abs_pos.mpr hk) hC_pos),
            ← Complex.ofReal_mul]
          congr 1
          rw [div_eq_inv_mul, mul_assoc, mul_comm |q k|, hsgn_mul]
      rw [show Qz (θ : ℂ) = U * diagonal (dval (θ : ℂ)) * Uᴴ from rfl, hdθ, hspec]
      have hdiag : diagonal (fun k => ((C⁻¹ * q k : ℝ) : ℂ)) =
          ((C⁻¹ : ℝ) : ℂ) • diagonal (fun k => (q k : ℂ)) := by
        ext i j; by_cases h : i = j <;> simp [h]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
    have hFθ : F (θ : ℂ) = ((normS / C : ℝ) : ℂ) := by
      have hterm : ∀ i j, star (W i j) *
          (Complex.exp (((θ : ℂ) / 2) * (Real.log ((μ i + μ j) / 2) : ℂ)) * Qz (θ : ℂ) i j) =
          ((Real.exp (θ * Real.log ((μ i + μ j) / 2)) * Complex.normSq (Q i j) /
            (normS * C) : ℝ) : ℂ) := by
        intro i j
        rw [hQθ, Matrix.smul_apply, smul_eq_mul]
        have hexp_c : Complex.exp (((θ : ℂ) / 2) * (Real.log ((μ i + μ j) / 2) : ℂ)) =
            (Real.exp ((θ / 2) * Real.log ((μ i + μ j) / 2)) : ℂ) := by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [hexp_c]
        simp only [W, Matrix.of_apply, star_mul', RCLike.star_def, Complex.conj_ofReal]
        have hqconj : (starRingEnd ℂ) (Q i j) * Q i j = (Complex.normSq (Q i j) : ℂ) := by
          rw [mul_comm, Complex.mul_conj]
        have hexp2 : Real.exp ((θ / 2) * Real.log ((μ i + μ j) / 2)) *
            Real.exp ((θ / 2) * Real.log ((μ i + μ j) / 2)) =
            Real.exp (θ * Real.log ((μ i + μ j) / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          ((Real.exp ((θ / 2) * Real.log ((μ i + μ j) / 2)) / normS : ℝ) : ℂ) *
              (starRingEnd ℂ) (Q i j) *
              ((Real.exp ((θ / 2) * Real.log ((μ i + μ j) / 2)) : ℂ) * (((C⁻¹ : ℝ) : ℂ) * Q i j))
            = (((Real.exp ((θ / 2) * Real.log ((μ i + μ j) / 2)) *
                Real.exp ((θ / 2) * Real.log ((μ i + μ j) / 2))) / (normS * C) : ℝ) : ℂ) *
                ((starRingEnd ℂ) (Q i j) * Q i j) := by push_cast; ring
          _ = ((Real.exp (θ * Real.log ((μ i + μ j) / 2)) * Complex.normSq (Q i j) /
                (normS * C) : ℝ) : ℂ) := by
              rw [hexp2, hqconj, ← Complex.ofReal_mul]; congr 1; ring
      simp only [F]
      simp_rw [hterm, ← Complex.ofReal_sum]
      congr 1
      simp_rw [← Finset.sum_div]
      change Aθ / (normS * C) = normS / C
      have hsqA : normS * normS = Aθ := Real.mul_self_sqrt (le_of_lt hAθ_pos)
      rw [← hsqA]
      field_simp [ne_of_gt hnormS_pos, ne_of_gt hC_pos]
    rw [hFθ, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos hnormS_pos hC_pos)] at hHadamard
    have hnormS_le : normS ≤ C := (div_le_one hC_pos).mp hHadamard
    have hsq_le : normS ^ 2 ≤ C ^ 2 := by nlinarith
    rw [Real.sq_sqrt (le_of_lt hAθ_pos)] at hsq_le
    have hC2 : C ^ 2 = Real.exp ((1 - θ) * Real.log Bθ) := by
      dsimp only [C]
      rw [sq, ← Real.exp_add]
      congr 1; ring
    rwa [hC2] at hsq_le
  -- Differentiate both sides at `θ = 0` from the right
  let f : ℝ → ℝ := fun θ =>
    ∑ i, ∑ j, Real.exp (θ * Real.log ((μ i + μ j) / 2)) * Complex.normSq (Q i j)
  let g : ℝ → ℝ := fun θ =>
    Real.exp ((1 - θ) * Real.log (∑ k ∈ S, Real.exp ((1 / (1 - θ)) * Real.log (q k ^ 2))))
  have hf0 : f 0 = 1 := by
    simp only [f, zero_mul, Real.exp_zero, one_mul]
    rw [sum_normSq_eq_trace_sq hQ, hQ_tr]
  have hg0 : g 0 = 1 := by
    have hsum : ∑ k ∈ S, Real.exp ((1 / (1 - (0 : ℝ))) * Real.log (q k ^ 2)) = 1 := by
      have hterm : ∀ k ∈ S, Real.exp ((1 / (1 - (0 : ℝ))) * Real.log (q k ^ 2)) = q k ^ 2 := by
        intro k hk
        have hqk : q k ≠ 0 := (Finset.mem_filter.mp hk).2
        rw [sub_zero, div_one, one_mul, Real.exp_log (sq_pos_of_ne_zero hqk)]
      rw [Finset.sum_congr rfl hterm, hS_sum]
    simp only [g, hsum, Real.log_one, mul_zero, Real.exp_zero]
  have hf_deriv :
      HasDerivAt f (∑ i, ∑ j, Complex.normSq (Q i j) * Real.log ((μ i + μ j) / 2)) 0 := by
    have hterm : ∀ i j, HasDerivAt
        (fun θ => Real.exp (θ * Real.log ((μ i + μ j) / 2)) * Complex.normSq (Q i j))
        (Complex.normSq (Q i j) * Real.log ((μ i + μ j) / 2)) 0 := fun i j => by
      have hlin : HasDerivAt (fun θ => θ * Real.log ((μ i + μ j) / 2))
          (Real.log ((μ i + μ j) / 2)) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.log ((μ i + μ j) / 2))
      have hexp := hlin.exp
      simpa [zero_mul, Real.exp_zero, mul_comm] using hexp.mul_const (Complex.normSq (Q i j))
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hterm i j
  have hg_deriv : HasDerivAt g (∑ k ∈ S, q k ^ 2 * Real.log (q k ^ 2)) 0 := by
    let B : ℝ → ℝ := fun θ => ∑ k ∈ S, Real.exp ((1 / (1 - θ)) * Real.log (q k ^ 2))
    have hB0 : B 0 = 1 := by
      have hterm : ∀ k ∈ S, Real.exp ((1 / (1 - (0 : ℝ))) * Real.log (q k ^ 2)) = q k ^ 2 := by
        intro k hk
        have hqk : q k ≠ 0 := (Finset.mem_filter.mp hk).2
        rw [sub_zero, div_one, one_mul, Real.exp_log (sq_pos_of_ne_zero hqk)]
      exact (Finset.sum_congr rfl hterm).trans hS_sum
    have hsub : HasDerivAt (fun θ : ℝ => 1 - θ) (-1) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (hasDerivAt_id 0)
    have hinv : HasDerivAt (fun θ : ℝ => (1 - θ)⁻¹) 1 0 := by
      have h := hsub.fun_inv (by norm_num : (1 - (0 : ℝ)) ≠ 0)
      simpa using h
    have hB_deriv : HasDerivAt B (∑ k ∈ S, q k ^ 2 * Real.log (q k ^ 2)) 0 := by
      refine HasDerivAt.fun_sum fun k hk => ?_
      have hqk : q k ≠ 0 := (Finset.mem_filter.mp hk).2
      have h1 : HasDerivAt (fun θ : ℝ => (1 / (1 - θ)) * Real.log (q k ^ 2))
          (Real.log (q k ^ 2)) 0 := by
        have h := hinv.mul_const (Real.log (q k ^ 2))
        simpa only [one_div, one_mul] using h
      have h2 := h1.exp
      simpa only [sub_zero, div_one, one_mul, Real.exp_log (sq_pos_of_ne_zero hqk)] using h2
    have hlogB : HasDerivAt (fun θ => Real.log (B θ))
        (∑ k ∈ S, q k ^ 2 * Real.log (q k ^ 2)) 0 := by
      have h := hB_deriv.log (by rw [hB0]; norm_num)
      simpa [hB0] using h
    have hprod : HasDerivAt (fun θ => (1 - θ) * Real.log (B θ))
        (∑ k ∈ S, q k ^ 2 * Real.log (q k ^ 2)) 0 := by
      have h := hsub.fun_mul hlogB
      simpa [hB0, Real.log_one] using h
    have hexp := hprod.exp
    have heval : Real.exp ((1 - (0 : ℝ)) * Real.log (B 0)) *
        (∑ k ∈ S, q k ^ 2 * Real.log (q k ^ 2)) = ∑ k ∈ S, q k ^ 2 * Real.log (q k ^ 2) := by
      rw [hB0, Real.log_one, mul_zero, Real.exp_zero, one_mul]
    rwa [heval] at hexp
  have hslope_le : ∀ᶠ θ in 𝓝[>] (0 : ℝ), (f θ - f 0) / θ ≤ (g θ - g 0) / θ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with θ hθ
    rw [hf0, hg0]
    exact div_le_div_of_nonneg_right (sub_le_sub_right (hinterp θ hθ.1 hθ.2) 1) (le_of_lt hθ.1)
  have hf_lim : Tendsto (fun θ => (f θ - f 0) / θ) (𝓝[>] 0)
      (𝓝 (∑ i, ∑ j, Complex.normSq (Q i j) * Real.log ((μ i + μ j) / 2))) := by
    have h := hf_deriv.tendsto_slope_zero_right
    simpa only [smul_eq_mul, inv_mul_eq_div, zero_add] using h
  have hg_lim : Tendsto (fun θ => (g θ - g 0) / θ) (𝓝[>] 0)
      (𝓝 (∑ k ∈ S, q k ^ 2 * Real.log (q k ^ 2))) := by
    have h := hg_deriv.tendsto_slope_zero_right
    simpa only [smul_eq_mul, inv_mul_eq_div, zero_add] using h
  have hle_S := le_of_tendsto_of_tendsto hf_lim hg_lim hslope_le
  have hS_eq : ∑ k ∈ S, q k ^ 2 * Real.log (q k ^ 2) = ∑ k, q k ^ 2 * Real.log (q k ^ 2) := by
    refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk => ?_
    have hqk : q k = 0 := by simpa [S] using hk
    simp [hqk]
  rw [hvn_eq, ← hS_eq]
  exact hle_S

/-! ### Step 2: Scalar Divided-Difference Inequality -/

/-- The divided difference of `x ↦ x ln x`: `(x ln x - y ln y) / (x - y)` for `x ≠ y` and
`1 + ln x` for `x = y`. -/
@[expose] def divDiffMulLog (x y : ℝ) : ℝ :=
  if x = y then 1 + Real.log x else (x * Real.log x - y * Real.log y) / (x - y)

theorem divDiffMulLog_eq_ite (x y : ℝ) :
    divDiffMulLog x y =
      if x = y then 1 + Real.log x else (x * Real.log x - y * Real.log y) / (x - y) := rfl

theorem divDiffMulLog_comm (x y : ℝ) : divDiffMulLog x y = divDiffMulLog y x := by
  unfold divDiffMulLog
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := Ne.symm h
    simp only [h, h', ↓reduceIte]
    have hne : x - y ≠ 0 := sub_ne_zero.mpr h
    have hne' : y - x ≠ 0 := sub_ne_zero.mpr h'
    field_simp
    ring

/-- Scalar inequality: for all `x, y > 0`,
`divDiffMulLog x y ≤ 1 + (1 / 2) ln ((x^2 + y^2) / 2)`. -/
theorem divDiffMulLog_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    divDiffMulLog x y ≤ 1 + (1 / 2) * Real.log ((x ^ 2 + y ^ 2) / 2) := by
  have h1 : divDiffMulLog x y ≤ 1 + Real.log ((x + y) / 2) := by
    have hmain : ∀ a b : ℝ, 0 < b → b < a →
        (a * Real.log a - b * Real.log b) / (a - b) ≤ 1 + Real.log ((a + b) / 2) := by
      intro a b hb hba
      have ha : 0 < a := lt_trans hb hba
      set t : ℝ := a / b
      have ht1 : 1 < t := (one_lt_div hb).mpr hba
      let g : ℝ → ℝ := fun s => (s - 1) * Real.log ((s + 1) / 2) - s * Real.log s + (s - 1)
      let g' : ℝ → ℝ := fun s =>
        Real.log ((s + 1) / 2) + (s - 1) / (s + 1) - Real.log s
      have hg_deriv : ∀ s ∈ Set.Ici (1 : ℝ), HasDerivAt g (g' s) s := by
        intro s hs
        have hs0 : (0 : ℝ) < s := lt_of_lt_of_le zero_lt_one hs
        have hs1 : (0 : ℝ) < (s + 1) / 2 := by linarith
        have hd1 : HasDerivAt (fun r => r - 1) 1 s := by
          simpa using (hasDerivAt_id s).sub_const 1
        have hd2 : HasDerivAt (fun r => Real.log ((r + 1) / 2)) (((s + 1) / 2)⁻¹ * (1 / 2)) s := by
          have hlin : HasDerivAt (fun r => (r + 1) / 2) (1 / 2) s := by
            simpa using ((hasDerivAt_id s).add_const 1).div_const 2
          simpa [div_eq_inv_mul] using hlin.log (ne_of_gt hs1)
        have hd3 : HasDerivAt (fun r => r * Real.log r) (Real.log s + 1) s := by
          have h := (hasDerivAt_id s).fun_mul (Real.hasDerivAt_log (ne_of_gt hs0))
          dsimp only [id_eq] at h
          have hmul : 1 * Real.log s + s * s⁻¹ = Real.log s + 1 := by
            rw [one_mul, mul_inv_cancel₀ (ne_of_gt hs0)]
          rwa [hmul] at h
        have htot := ((hd1.fun_mul hd2).fun_sub hd3).fun_add hd1
        have heq : 1 * Real.log ((s + 1) / 2) + (s - 1) * (((s + 1) / 2)⁻¹ * (1 / 2)) -
            (Real.log s + 1) + 1 = g' s := by
          dsimp only [g']
          have hs_ne : s + 1 ≠ 0 := by linarith
          field_simp [hs_ne]
          ring
        rwa [heq] at htot
      have hg'_deriv : ∀ s ∈ Set.Ici (1 : ℝ),
          HasDerivAt g' ((s - 1) / (s * (s + 1) ^ 2)) s := by
        intro s hs
        have hs0 : (0 : ℝ) < s := lt_of_lt_of_le zero_lt_one hs
        have hs1 : (0 : ℝ) < (s + 1) / 2 := by linarith
        have hs_ne : s + 1 ≠ 0 := by linarith
        have hd1 : HasDerivAt (fun r => Real.log ((r + 1) / 2)) (((s + 1) / 2)⁻¹ * (1 / 2)) s := by
          have hlin : HasDerivAt (fun r => (r + 1) / 2) (1 / 2) s := by
            simpa using ((hasDerivAt_id s).add_const 1).div_const 2
          simpa [div_eq_inv_mul] using hlin.log (ne_of_gt hs1)
        have hd2 : HasDerivAt (fun r => (r - 1) / (r + 1)) (2 / (s + 1) ^ 2) s := by
          have hnum_d : HasDerivAt (fun r : ℝ => r - 1) 1 s := by
            simpa using (hasDerivAt_id s).sub_const 1
          have hden_d : HasDerivAt (fun r : ℝ => r + 1) 1 s := by
            simpa using (hasDerivAt_id s).add_const 1
          have h := hnum_d.fun_div hden_d hs_ne
          have hnum : (1 * (s + 1) - (s - 1) * 1) / (s + 1) ^ 2 = 2 / (s + 1) ^ 2 := by ring
          rwa [hnum] at h
        have hd3 : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log (ne_of_gt hs0)
        have htot := (hd1.fun_add hd2).fun_sub hd3
        have heq : ((s + 1) / 2)⁻¹ * (1 / 2) + 2 / (s + 1) ^ 2 - s⁻¹ =
            (s - 1) / (s * (s + 1) ^ 2) := by
          field_simp [ne_of_gt hs0, hs_ne]
          ring
        rwa [heq] at htot
      have hg'_mono : MonotoneOn g' (Set.Ici 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (fun s hs => (hg'_deriv s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hg'_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs1 : 1 ≤ s := interior_subset hs
            rw [(hg'_deriv s hs1).deriv]
            exact div_nonneg (by linarith) (mul_nonneg (by linarith) (sq_nonneg _)))
      have hg'_nn : ∀ s ∈ Set.Ici (1 : ℝ), 0 ≤ g' s := fun s hs => by
        have h0 : g' 1 = 0 := by simp [g']
        rw [← h0]
        exact hg'_mono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) hs hs
      have hg_mono : MonotoneOn g (Set.Ici 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt)
          (fun s hs => (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
          (fun s hs => by
            have hs1 : 1 ≤ s := interior_subset hs
            rw [(hg_deriv s hs1).deriv]
            exact hg'_nn s hs1)
      have hgt : 0 ≤ g t := by
        have h0 : g 1 = 0 := by simp [g]
        rw [← h0]
        exact hg_mono (le_rfl : (1 : ℝ) ∈ Set.Ici 1) (le_of_lt ht1) (le_of_lt ht1)
      have hgt' : t * Real.log t - (t - 1) ≤ (t - 1) * Real.log ((t + 1) / 2) := by
        dsimp only [g] at hgt; linarith
      have hmul := mul_le_mul_of_nonneg_left hgt' (le_of_lt hb)
      have hlogt : Real.log t = Real.log a - Real.log b :=
        Real.log_div (ne_of_gt ha) (ne_of_gt hb)
      have hlogt1 : Real.log ((t + 1) / 2) = Real.log ((a + b) / 2) - Real.log b := by
        have heq : (t + 1) / 2 = ((a + b) / 2) / b := by
          dsimp only [t]; field_simp [ne_of_gt hb]
        rw [heq, Real.log_div (by linarith) (ne_of_gt hb)]
      rw [hlogt, hlogt1] at hmul
      have hbt : b * t = a := mul_div_cancel₀ a (ne_of_gt hb)
      have hlhs : b * (t * (Real.log a - Real.log b) - (t - 1)) =
          a * Real.log a - b * Real.log b - (a - b) - (a - b) * Real.log b := by
        calc
          b * (t * (Real.log a - Real.log b) - (t - 1))
            = (b * t) * (Real.log a - Real.log b) - (b * t - b) := by ring
          _ = a * (Real.log a - Real.log b) - (a - b) := by rw [hbt]
          _ = a * Real.log a - b * Real.log b - (a - b) - (a - b) * Real.log b := by ring
      have hrhs : b * ((t - 1) * (Real.log ((a + b) / 2) - Real.log b)) =
          (a - b) * Real.log ((a + b) / 2) - (a - b) * Real.log b := by
        calc
          b * ((t - 1) * (Real.log ((a + b) / 2) - Real.log b))
            = (b * t - b) * (Real.log ((a + b) / 2) - Real.log b) := by ring
          _ = (a - b) * (Real.log ((a + b) / 2) - Real.log b) := by rw [hbt]
          _ = (a - b) * Real.log ((a + b) / 2) - (a - b) * Real.log b := by ring
      rw [hlhs, hrhs] at hmul
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < a - b)]
      linarith
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · rw [divDiffMulLog_comm]
      unfold divDiffMulLog
      simp only [ne_of_gt hxy, ↓reduceIte]
      simpa [add_comm] using hmain y x hx hxy
    · unfold divDiffMulLog
      simp only [↓reduceIte]
      have hhalf : (x + x) / 2 = x := by ring
      rw [hhalf]
    · unfold divDiffMulLog
      simp only [ne_of_gt hyx, ↓reduceIte]
      exact hmain x y hy hyx
  have h2 : Real.log ((x + y) / 2) ≤ (1 / 2) * Real.log ((x ^ 2 + y ^ 2) / 2) := by
    have hsq : ((x + y) / 2) ^ 2 ≤ (x ^ 2 + y ^ 2) / 2 := by nlinarith [sq_nonneg (x - y)]
    have hlog := Real.log_le_log (sq_pos_of_pos (by linarith)) hsq
    rw [Real.log_pow] at hlog
    push_cast at hlog
    linarith
  linarith

end Papers.arxiv_2208_09178

end
