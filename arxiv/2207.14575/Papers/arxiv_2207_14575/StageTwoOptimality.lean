module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Bai, Hui-Ming Wang, Peng Liu, "Robust
   IRS-aided Secrecy Transmission with Location Optimization", arXiv:2207.14575 (v1),
   https://arxiv.org/abs/2207.14575. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2207_14575.StageTwoChannel

/-!
# Proposition 6 Rank-One BTI-I Feasibility, Power Optimality, and Eq. (31b) Sharpness

This module proves Proposition 6 (`FINAL_VERSION.tex`, Section III.B.1, lines 590–592, and
Appendix F, lines 882–896) of Jiale Bai, Hui-Ming Wang, and Peng Liu, *Robust IRS-aided Secrecy
Transmission with Location Optimization* (`arXiv:2207.14575v1`):

* **Exact Rank-One Feasibility & Power Optimality for Eq. (27) / `btiSlackFeasible`**:
  Although $\|\widetilde{\mathbf{F}}^* \mathbf{v}\|_2$ can exceed $\|\mathbf{F}^* \mathbf{v}\|_2$
  in isolation (`exists_rankOneRecovery_btiLin_increase`), testing $\mathbf{F}^* -
  \widetilde{\mathbf{F}}^* \succeq \mathbf{0}$ on $(\mathbf{e}, \mathbf{v})$ with
  $\mathbf{v} = \overline{\mathbf{G}}_{AE}^H \boldsymbol{\phi}$ and combining Rayleigh-quotient
  spectral bounds with 2D Cauchy–Schwarz and AM–GM establishes that
  `btiDeterministicMargin(\widetilde{F}^*) ≤ btiDeterministicMargin(F^*)` holds unconditionally for
  `0 < p_out ≤ 1`, `F^* ⪰ 0`, and `0 < Re(h_b^H F^* h_b)`
  (`btiDeterministicMargin_rankOneRecovery_le`).
  Consequently, any feasible solution `(F^*, ζ, υ)` of `btiSlackFeasible` yields a rank-one PSD
  beamforming matrix `rankOneRecoveryMatrix F^* h_b` with non-increasing transmit power and valid
  BTI-I slack variables `(ζ', υ')` (`btiSlackFeasible_rankOneRecovery`, and
  `btiSlackFeasible_rankOneRecovery_of_pos_rate` which derives `0 < Re(h_b^H F^* h_b)` from
  `0 < R` and `0 < σ²`), and the same rank-one margin monotonicity holds for the physical Stage-2
  BTI-I margin (`stageTwoBtiDeterministicMargin_rankOneRecovery_le`).
* **Breakdown Under the Misprinted `2 a_{AE}` (`4 ‖a_{AE}‖₂²`) SOC Constraint in Eq. (31b)**:
  Doubling the variance weight on $\|\mathbf{a}_{AE}\|_2^2$ from $2$ to $4$ breaks the AM–GM
  balance (`erratum_btiSlackConservative_rankOneRecovery`).

## Main declarations

* `Papers.arxiv_2207_14575.btiDeterministicMargin_rankOneRecovery_le`,
  `Papers.arxiv_2207_14575.btiSlackFeasible_rankOneRecovery`,
  `Papers.arxiv_2207_14575.btiSlackFeasible_rankOneRecovery_of_pos_rate`,
  `Papers.arxiv_2207_14575.stageTwoBtiDeterministicMargin_rankOneRecovery_le`,
  `Papers.arxiv_2207_14575.erratum_btiSlackConservative_rankOneRecovery`.

## Source correspondence

* `FINAL_VERSION.tex` (`arXiv:2207.14575v1`):
  * Section III.B.1 (`FINAL_VERSION.tex`, eq. (31), Proposition 6, lines 569–595) &
    Appendix F (lines 882–896): `btiDeterministicMargin_rankOneRecovery_le`,
    `btiSlackFeasible_rankOneRecovery`, `btiSlackFeasible_rankOneRecovery_of_pos_rate`,
    `stageTwoBtiDeterministicMargin_rankOneRecovery_le`,
    `erratum_btiSlackConservative_rankOneRecovery`.

## Formalization Notes

* Equation (31b) (`FINAL_VERSION.tex`, line 580) writes $2\mathbf{a}_{AE}$
  ($4\|\mathbf{a}_{AE}\|_2^2$) in place of $\sqrt{2}\mathbf{a}_{AE}$ ($2\|\mathbf{a}_{AE}\|_2^2$
  from eq. (27)): Proposition 6 holds unconditionally for eq. (27) / `btiSlackFeasible`
  (`btiSlackFeasible_rankOneRecovery`, `btiSlackFeasible_rankOneRecovery_of_pos_rate`), whereas
  the $4\|\mathbf{a}_{AE}\|_2^2$ variant can be violated by `rankOneRecoveryMatrix`
  (`erratum_btiSlackConservative_rankOneRecovery`).
-/

public section

open Complex MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ComplexConjugate ComplexOrder Kronecker Matrix

namespace Papers.arxiv_2207_14575

section PropositionSixExactness

/-- Scalar 2D Cauchy-Schwarz + AM-GM inequality driving rank-one BTI-I exactness: any increase in
the `2 ‖a‖₂²` variance term is absorbed by `ϱ c (α - r) + (V - r β²)`. -/
private lemma bti_rankOne_scalar_ineq {ϱ c r α β γ V : ℝ}
    (hϱ : 0 ≤ ϱ) (hc : 0 ≤ c) (hr : 0 ≤ r) (hrα : r ≤ α)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (hV : r * β ^ 2 ≤ V)
    (hcs : r * β ≤ γ ∨ (r * β - γ) ^ 2 ≤ (α - r) * (V - r * β ^ 2)) :
    √(2 * ϱ) * √(c ^ 2 * r ^ 2 + 2 * c * r ^ 2 * β ^ 2) + ϱ * (c * r) + r * β ^ 2 ≤
      √(2 * ϱ) * √(c ^ 2 * α ^ 2 + 2 * c * γ ^ 2) + ϱ * (c * α) + V := by
  by_cases hle : r * β ≤ γ
  · have hr2 : r ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hr hrα 2
    have hrb2 : (r * β) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ (mul_nonneg hr hβ) hle 2
    have hrad : c ^ 2 * r ^ 2 + 2 * c * r ^ 2 * β ^ 2 ≤ c ^ 2 * α ^ 2 + 2 * c * γ ^ 2 := by
      nlinarith
    have hsq_le := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrad) (Real.sqrt_nonneg (2 * ϱ))
    have heig_le : ϱ * (c * r) ≤ ϱ * (c * α) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrα hc) hϱ
    linarith
  · have hgt : γ < r * β := lt_of_not_ge hle
    have hsq_cs : (r * β - γ) ^ 2 ≤ (α - r) * (V - r * β ^ 2) := hcs.resolve_left hle
    let S : ℝ := √(c * α ^ 2 + 2 * γ ^ 2)
    let D : ℝ := √2 * (r * β - γ)
    have hS0 : 0 ≤ S := Real.sqrt_nonneg _
    have hD0 : 0 ≤ D := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    have hS_ge : √2 * γ ≤ S := by
      have h1 : (√2 * γ) ^ 2 ≤ c * α ^ 2 + 2 * γ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt zero_le_two]
        have : 0 ≤ c * α ^ 2 := by positivity
        linarith
      simpa [S, Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) hγ)] using Real.sqrt_le_sqrt h1
    have hstep_sq : c * α ^ 2 + 2 * r ^ 2 * β ^ 2 ≤ (S + D) ^ 2 := by
      have hS2 : S ^ 2 = c * α ^ 2 + 2 * γ ^ 2 := Real.sq_sqrt (by positivity)
      have hD2 : D ^ 2 = 2 * (r * β - γ) ^ 2 := by
        dsimp [D]; rw [mul_pow, Real.sq_sqrt zero_le_two]
      have hdiff : (S + D) ^ 2 - (c * α ^ 2 + 2 * r ^ 2 * β ^ 2) =
          2 * D * (S - √2 * γ) := by
        calc (S + D) ^ 2 - (c * α ^ 2 + 2 * r ^ 2 * β ^ 2)
            = S ^ 2 + 2 * S * D + D ^ 2 - (c * α ^ 2 + 2 * r ^ 2 * β ^ 2) := by ring
          _ = (c * α ^ 2 + 2 * γ ^ 2) + 2 * S * D + 2 * (r * β - γ) ^ 2 -
                (c * α ^ 2 + 2 * r ^ 2 * β ^ 2) := by rw [hS2, hD2]
          _ = 2 * S * D - 4 * γ * (r * β - γ) := by ring
          _ = 2 * S * D - 2 * (√2 * √2) * γ * (r * β - γ) := by
                rw [Real.mul_self_sqrt zero_le_two]; ring
          _ = 2 * D * (S - √2 * γ) := by dsimp [D]; ring
      nlinarith
    have hrad_diff : √(c * r ^ 2 + 2 * r ^ 2 * β ^ 2) ≤ S + D := by
      have h1 : √(c * r ^ 2 + 2 * r ^ 2 * β ^ 2) ≤ √(c * α ^ 2 + 2 * r ^ 2 * β ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        have hr2 : r ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ hr hrα 2
        nlinarith
      exact h1.trans ((Real.sqrt_le_sqrt hstep_sq).trans_eq (Real.sqrt_sq (add_nonneg hS0 hD0)))
    have hscale1 : √(c ^ 2 * r ^ 2 + 2 * c * r ^ 2 * β ^ 2) =
        √c * √(c * r ^ 2 + 2 * r ^ 2 * β ^ 2) := by
      rw [← Real.sqrt_mul hc]; congr 1; ring
    have hscale2 : √(c ^ 2 * α ^ 2 + 2 * c * γ ^ 2) = √c * S := by
      dsimp [S]; rw [← Real.sqrt_mul hc]; congr 1; ring
    have hmul_rad : √(2 * ϱ) * √(c ^ 2 * r ^ 2 + 2 * c * r ^ 2 * β ^ 2) -
        √(2 * ϱ) * √(c ^ 2 * α ^ 2 + 2 * c * γ ^ 2) ≤
        2 * √(ϱ * c) * (r * β - γ) := by
      rw [hscale1, hscale2]
      have h1 := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrad_diff (Real.sqrt_nonneg c))
        (Real.sqrt_nonneg (2 * ϱ))
      have h2 : √(2 * ϱ) * (√c * D) = 2 * √(ϱ * c) * (r * β - γ) := by
        dsimp [D]
        have ha : √(2 * ϱ) * √2 = 2 * √ϱ := by
          calc √(2 * ϱ) * √2 = (√2 * √ϱ) * √2 := by rw [Real.sqrt_mul zero_le_two]
            _ = (√2 * √2) * √ϱ := by ring
            _ = 2 * √ϱ := by rw [Real.mul_self_sqrt zero_le_two]
        have hb : √ϱ * √c = √(ϱ * c) := (Real.sqrt_mul hϱ c).symm
        calc √(2 * ϱ) * (√c * (√2 * (r * β - γ)))
            = (√(2 * ϱ) * √2) * √c * (r * β - γ) := by ring
          _ = 2 * (√ϱ * √c) * (r * β - γ) := by rw [ha]; ring
          _ = 2 * √(ϱ * c) * (r * β - γ) := by rw [hb]
      linarith
    have hamgm : 2 * √(ϱ * c) * (r * β - γ) ≤ ϱ * (c * α - c * r) + (V - r * β ^ 2) := by
      set L := 2 * √(ϱ * c) * (r * β - γ)
      set R_rhs := ϱ * (c * α - c * r) + (V - r * β ^ 2)
      have hL0 : 0 ≤ L := by dsimp [L]; positivity
      have hR0 : 0 ≤ R_rhs := by
        dsimp [R_rhs]
        have : 0 ≤ c * α - c * r := by nlinarith
        nlinarith
      have hsq_le : L ^ 2 ≤ R_rhs ^ 2 := by
        have hL2 : L ^ 2 = 4 * (ϱ * c) * (r * β - γ) ^ 2 := by
          dsimp [L]
          calc (2 * √(ϱ * c) * (r * β - γ)) ^ 2
              = 4 * √(ϱ * c) ^ 2 * (r * β - γ) ^ 2 := by ring
            _ = 4 * (ϱ * c) * (r * β - γ) ^ 2 := by rw [Real.sq_sqrt (mul_nonneg hϱ hc)]
        have hstep : L ^ 2 ≤ 4 * (ϱ * c) * ((α - r) * (V - r * β ^ 2)) := by
          rw [hL2]
          exact mul_le_mul_of_nonneg_left hsq_cs (by positivity)
        have hdiff : R_rhs ^ 2 - 4 * (ϱ * c) * ((α - r) * (V - r * β ^ 2)) =
            (ϱ * c * (α - r) - (V - r * β ^ 2)) ^ 2 := by
          dsimp [R_rhs]; ring
        nlinarith [sq_nonneg (ϱ * c * (α - r) - (V - r * β ^ 2))]
      nlinarith
    linarith

/-- Rayleigh-quotient lower bound on `maxEigenvaluePosPart` for any Hermitian matrix `A`. -/
private lemma re_quadForm_le_maxEigenvaluePosPart_mul_norm_sq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (u : ι → ℂ) :
    (star u ⬝ᵥ (A *ᵥ u)).re ≤ hA.maxEigenvaluePosPart * ∑ p : ι, ‖u p‖ ^ 2 := by
  let U : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
  have hU_right : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using Unitary.coe_mul_star_self hA.eigenvectorUnitary
  let z : ι → ℂ := Uᴴ *ᵥ u
  have hu : u = U *ᵥ z := by
    dsimp [z]; rw [Matrix.mulVec_mulVec, hU_right, Matrix.one_mulVec]
  have hdiag : Uᴴ * A * U = Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hA.conjStarAlgAut_star_eigenvectorUnitary
  have hquad : (star u ⬝ᵥ (A *ᵥ u)).re = ∑ k : ι, hA.eigenvalues k * ‖z k‖ ^ 2 := by
    have hc : star u ⬝ᵥ (A *ᵥ u) =
        star z ⬝ᵥ (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *ᵥ z) := by
      conv_lhs => rw [hu]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hdiag]
    rw [hc]
    simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal, Pi.star_apply, RCLike.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hzk : starRingEnd ℂ (z k) * ((hA.eigenvalues k : ℂ) * z k) =
        ((hA.eigenvalues k * ‖z k‖ ^ 2 : ℝ) : ℂ) := by
      calc starRingEnd ℂ (z k) * ((hA.eigenvalues k : ℂ) * z k)
          = (hA.eigenvalues k : ℂ) * (starRingEnd ℂ (z k) * z k) := by ring
        _ = (hA.eigenvalues k : ℂ) * ((‖z k‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.conj_mul']; norm_cast
        _ = ((hA.eigenvalues k * ‖z k‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hzk, Complex.ofReal_re]
  have hnorm_eq : (∑ k : ι, ‖z k‖ ^ 2) = ∑ p : ι, ‖u p‖ ^ 2 := by
    have hid : ∀ x : ι → ℂ, (∑ k : ι, ‖x k‖ ^ 2) = (star x ⬝ᵥ x).re := fun x ↦ by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Complex.conj_mul']
      norm_cast
    rw [hid z, hid u]
    dsimp [z]
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.conjTranspose_conjTranspose, hU_right, Matrix.one_mulVec]
  rw [hquad, ← hnorm_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦
    mul_le_mul_of_nonneg_right (hA.eigenvalues_le_maxEigenvaluePosPart k) (sq_nonneg _)

/-- For any positive semidefinite matrix `B`, `maxEigenvaluePosPart ≤ B.trace.re`. -/
private lemma maxEigenvaluePosPart_le_re_trace_of_posSemidef
    {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℂ} (hB : B.PosSemidef) :
    hB.isHermitian.maxEigenvaluePosPart ≤ B.trace.re := by
  let hH := hB.isHermitian
  let U : Matrix ι ι ℂ := (hH.eigenvectorUnitary : Matrix ι ι ℂ)
  have hdiag : Uᴴ * B * U = Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hH.conjStarAlgAut_star_eigenvectorUnitary
  have heig_nonneg : ∀ k : ι, 0 ≤ hH.eigenvalues k := fun k ↦ by
    let v : ι → ℂ := U *ᵥ Pi.single k 1
    have hv := (Complex.nonneg_iff.mp (hB.dotProduct_mulVec_nonneg v)).1
    have hval : star v ⬝ᵥ (B *ᵥ v) = (hH.eigenvalues k : ℂ) := by
      dsimp [v]
      rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, hdiag]
      simp only [dotProduct, Matrix.mulVec_diagonal, Function.comp_apply,
        RCLike.ofReal_eq_complex_ofReal, Pi.star_apply]
      rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
      · intro hk; exact False.elim (hk (Finset.mem_univ k))
    rwa [hval, Complex.ofReal_re] at hv
  let T : ℝ := ∑ i : ι, hH.eigenvalues i
  have hT_eq : B.trace.re = T := hH.re_trace_eq_sum_eigenvalues
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun k _ ↦ heig_nonneg k
  have hle_T : ∀ k : ι, max (hH.eigenvalues k) 0 ≤ T := fun k ↦
    max_le (Finset.single_le_sum (f := hH.eigenvalues) (fun j _ ↦ heig_nonneg j)
      (Finset.mem_univ k)) hT0
  rw [hT_eq, Matrix.IsHermitian.maxEigenvaluePosPart_def]
  suffices hfold : ∀ s : Finset ι, s.fold max 0 (fun i ↦ max (hH.eigenvalues i) 0) ≤ T from
    hfold Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hT0
  | insert k s hk ih =>
    rw [Finset.fold_insert hk]
    exact max_le (hle_T k) ih

/-- Complex vector Cauchy-Schwarz inequality `‖star x ⬝ᵥ y‖ ^ 2 ≤ (∑ i, ‖x i‖ ^ 2) *
(∑ i, ‖y i‖ ^ 2)`. -/
private lemma norm_sq_star_dotProduct_le {n : ℕ} (x y : Fin n → ℂ) :
    ‖star x ⬝ᵥ y‖ ^ 2 ≤ (∑ i : Fin n, ‖x i‖ ^ 2) * (∑ i : Fin n, ‖y i‖ ^ 2) := by
  have h1 : ‖star x ⬝ᵥ y‖ ≤ ∑ i : Fin n, ‖x i‖ * ‖y i‖ := by
    rw [dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Pi.star_apply, norm_mul, norm_star]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖x i‖) (fun i ↦ ‖y i‖))

/-- Positive semidefinite Cauchy-Schwarz inequality for `D ⪰ 0`. -/
private lemma norm_sq_dotProduct_mulVec_le_posSemidef {N_t : ℕ}
    {D : Matrix (Fin N_t) (Fin N_t) ℂ} (hD : D.PosSemidef) (x y : Fin N_t → ℂ) :
    ‖star x ⬝ᵥ (D *ᵥ y)‖ ^ 2 ≤ (star x ⬝ᵥ (D *ᵥ x)).re * (star y ⬝ᵥ (D *ᵥ y)).re := by
  by_cases hc : star x ⬝ᵥ (D *ᵥ y) = 0
  · rw [hc, norm_zero, sq, zero_mul]
    exact mul_nonneg (Complex.nonneg_iff.mp (hD.dotProduct_mulVec_nonneg x)).1
      (Complex.nonneg_iff.mp (hD.dotProduct_mulVec_nonneg y)).1
  · set z₀ : ℂ := star x ⬝ᵥ (D *ᵥ y)
    have hz_pos : 0 < ‖z₀‖ := norm_pos_iff.mpr hc
    let θ : ℂ := star z₀ / (‖z₀‖ : ℂ)
    have hθ_norm : ‖θ‖ = 1 := by simp [θ, Complex.norm_real, div_self hz_pos.ne']
    have hθ_mul : θ * z₀ = (‖z₀‖ : ℂ) := by
      dsimp [θ]; rw [div_mul_eq_mul_div, Complex.conj_mul', sq]
      exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hz_pos.ne')
    have hcross : star y ⬝ᵥ (D *ᵥ x) = star z₀ := by
      dsimp [z₀]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
        starRingEnd_self_apply, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hD_ij : starRingEnd ℂ (D j i) = D i j := by
        simpa [Matrix.conjTranspose_apply, RCLike.star_def] using
          congrFun (congrFun hD.isHermitian i) j
      rw [hD_ij]; ring
    have hquad_t : ∀ t : ℝ, 0 ≤ (star x ⬝ᵥ (D *ᵥ x)).re - 2 * ‖z₀‖ * t +
        (star y ⬝ᵥ (D *ᵥ y)).re * t ^ 2 := fun t ↦ by
      let w : Fin N_t → ℂ := x - ((t : ℂ) * θ) • y
      have hw_nonneg : 0 ≤ (star w ⬝ᵥ (D *ᵥ w)).re :=
        (Complex.nonneg_iff.mp (hD.dotProduct_mulVec_nonneg w)).1
      have hw_expand : star w ⬝ᵥ (D *ᵥ w) =
          star x ⬝ᵥ (D *ᵥ x) - ((t : ℂ) * θ) * z₀ -
            ((t : ℂ) * star θ) * star z₀ + ((t ^ 2 : ℝ) : ℂ) * (star y ⬝ᵥ (D *ᵥ y)) := by
        dsimp [w]
        rw [star_sub, star_smul, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
          Matrix.mulVec_smul, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
          smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcross]
        simp only [RCLike.star_def, map_mul, Complex.conj_ofReal]
        have hθ2 : θ * starRingEnd ℂ θ = 1 := by rw [Complex.mul_conj', hθ_norm]; norm_num
        dsimp only [z₀]
        have hθ2' : (t : ℂ) * θ * ((t : ℂ) * starRingEnd ℂ θ * (star y ⬝ᵥ (D *ᵥ y))) =
            ((t ^ 2 : ℝ) : ℂ) * (star y ⬝ᵥ (D *ᵥ y)) := by
          calc (t : ℂ) * θ * ((t : ℂ) * starRingEnd ℂ θ * (star y ⬝ᵥ (D *ᵥ y)))
              = (t : ℂ) * (t : ℂ) * (θ * starRingEnd ℂ θ) * (star y ⬝ᵥ (D *ᵥ y)) := by ring
            _ = ((t ^ 2 : ℝ) : ℂ) * (star y ⬝ᵥ (D *ᵥ y)) := by rw [hθ2, mul_one]; push_cast; ring
        rw [hθ2']; ring
      have hre1 : (((t : ℂ) * θ) * z₀).re = t * ‖z₀‖ := by
        rw [mul_assoc, hθ_mul]; simp [Complex.mul_re]
      have hre2 : (((t : ℂ) * star θ) * star z₀).re = t * ‖z₀‖ := by
        have hc1 : star θ * star z₀ = star (θ * z₀) := by simp [mul_comm]
        rw [mul_assoc, hc1, hθ_mul]; simp [Complex.mul_re, RCLike.star_def]
      have hre3 : (((t ^ 2 : ℝ) : ℂ) * (star y ⬝ᵥ (D *ᵥ y))).re =
          t ^ 2 * (star y ⬝ᵥ (D *ᵥ y)).re := by
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
      rw [hw_expand, Complex.add_re, Complex.sub_re, Complex.sub_re, hre1, hre2, hre3] at hw_nonneg
      linarith
    have hy_nonneg : 0 ≤ (star y ⬝ᵥ (D *ᵥ y)).re :=
      (Complex.nonneg_iff.mp (hD.dotProduct_mulVec_nonneg y)).1
    rcases eq_or_lt_of_le hy_nonneg with hy0 | hy_pos
    · have hlin := hquad_t ((star x ⬝ᵥ (D *ᵥ x)).re / (2 * ‖z₀‖) + 1)
      rw [← hy0, zero_mul, add_zero] at hlin
      have hmul : 2 * ‖z₀‖ * ((star x ⬝ᵥ (D *ᵥ x)).re / (2 * ‖z₀‖) + 1) =
          (star x ⬝ᵥ (D *ᵥ x)).re + 2 * ‖z₀‖ := by field_simp [hz_pos.ne']
      linarith
    · have hmin := hquad_t (‖z₀‖ / (star y ⬝ᵥ (D *ᵥ y)).re)
      have hmul := mul_le_mul_of_nonneg_right hmin hy_pos.le
      have heq : ((star x ⬝ᵥ (D *ᵥ x)).re - 2 * ‖z₀‖ * (‖z₀‖ / (star y ⬝ᵥ (D *ᵥ y)).re) +
          (star y ⬝ᵥ (D *ᵥ y)).re * (‖z₀‖ / (star y ⬝ᵥ (D *ᵥ y)).re) ^ 2) *
          (star y ⬝ᵥ (D *ᵥ y)).re =
          (star x ⬝ᵥ (D *ᵥ x)).re * (star y ⬝ᵥ (D *ᵥ y)).re - ‖z₀‖ ^ 2 := by
        field_simp [hy_pos.ne']; ring
      linarith

/-- Quadratic trace identity `((G * X * Gᴴ * outerSelf ϕ).trace).re =
(star (Gᴴ *ᵥ ϕ) ⬝ᵥ (X *ᵥ (Gᴴ *ᵥ ϕ))).re`. -/
private lemma re_trace_mul_conjTranspose_outerSelf {M N_t : ℕ}
    (G : Matrix (Fin M) (Fin N_t) ℂ) (X : Matrix (Fin N_t) (Fin N_t) ℂ) (ϕ : Fin M → ℂ) :
    ((G * X * Gᴴ * outerSelf ϕ).trace).re =
      (star (Gᴴ *ᵥ ϕ) ⬝ᵥ (X *ᵥ (Gᴴ *ᵥ ϕ))).re := by
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    outerSelf_def, dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
    starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
  have hswap : ∀ f : Fin M → Fin M → Fin N_t → Fin N_t → ℂ,
      (∑ m₁, ∑ m₂, ∑ n₂, ∑ n₁, f m₁ m₂ n₂ n₁) = ∑ n₁, ∑ n₂, ∑ m₂, ∑ m₁, f m₁ m₂ n₂ n₁ := by
    intro f
    calc (∑ m₁, ∑ m₂, ∑ n₂, ∑ n₁, f m₁ m₂ n₂ n₁)
        = ∑ m₁, ∑ n₂, ∑ m₂, ∑ n₁, f m₁ m₂ n₂ n₁ := by congr 1; ext m₁; exact Finset.sum_comm
      _ = ∑ n₂, ∑ m₁, ∑ m₂, ∑ n₁, f m₁ m₂ n₂ n₁ := Finset.sum_comm
      _ = ∑ n₂, ∑ m₁, ∑ n₁, ∑ m₂, f m₁ m₂ n₂ n₁ := by
            congr 1; ext n₂; congr 1; ext m₁; exact Finset.sum_comm
      _ = ∑ n₂, ∑ n₁, ∑ m₁, ∑ m₂, f m₁ m₂ n₂ n₁ := by congr 1; ext n₂; exact Finset.sum_comm
      _ = ∑ n₁, ∑ n₂, ∑ m₁, ∑ m₂, f m₁ m₂ n₂ n₁ := Finset.sum_comm
      _ = ∑ n₁, ∑ n₂, ∑ m₂, ∑ m₁, f m₁ m₂ n₂ n₁ := by
            congr 1; ext n₁; congr 1; ext n₂; exact Finset.sum_comm
  rw [hswap]
  congr 1; ext n₁; congr 1; ext n₂; congr 1; ext m₂; congr 1; ext m₁
  ring

/-- **Proposition 6 Rank-One BTI-I Margin Monotonicity (`FINAL_VERSION.tex`, Eq. (27))**:
for any positive semidefinite SDR matrix `F ⪰ 0`, any IRS phase vector `ϕ : Fin M → ℂ`,
`0 < p_out ≤ 1`, and `h_b = G_ABᴴ *ᵥ ϕ` with `0 < Re(h_b^H F h_b)`, the rank-one recovered
beamformer `rankOneRecoveryVec F h_b` satisfies
`btiDeterministicMargin(\widetilde{F}^*) ≤ btiDeterministicMargin(F)`. -/
theorem btiDeterministicMargin_rankOneRecovery_le {M N_t : ℕ}
    {σ_sq R δ p_out : ℝ} (hp0 : 0 < p_out) (hp1 : p_out ≤ 1)
    (G_AB G_bar : Matrix (Fin M) (Fin N_t) ℂ) (ϕ : Fin M → ℂ)
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.PosSemidef)
    (hpos : 0 < (star (G_ABᴴ *ᵥ ϕ) ⬝ᵥ (F *ᵥ (G_ABᴴ *ᵥ ϕ))).re) :
    let h_b := G_ABᴴ *ᵥ ϕ
    btiDeterministicMargin σ_sq R δ p_out G_AB G_bar
        (isHermitian_outerSelf (rankOneRecoveryVec F h_b)) (isHermitian_outerSelf ϕ) ≤
      btiDeterministicMargin σ_sq R δ p_out G_AB G_bar hF.isHermitian
        (isHermitian_outerSelf ϕ) := by
  intro h_b
  let Q := outerSelf ϕ
  let hQ_herm := isHermitian_outerSelf ϕ
  let hQ_psd := posSemidef_outerSelf ϕ
  let f₀ := rankOneRecoveryVec F h_b
  let F_tilde := rankOneRecoveryMatrix F h_b
  let v := G_barᴴ *ᵥ ϕ
  let ϱ := -Real.log p_out
  have hϱ : 0 ≤ ϱ := neg_nonneg.mpr (Real.log_nonpos hp0.le hp1)
  let s : ℝ := ∑ m : Fin M, ‖ϕ m‖ ^ 2
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let c : ℝ := δ ^ 2 * s
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hconst_diff : stageTwoConstTerm σ_sq R G_AB G_bar F Q -
      stageTwoConstTerm σ_sq R G_AB G_bar F_tilde Q =
      (star v ⬝ᵥ (F_tilde *ᵥ v)).re - (star v ⬝ᵥ (F *ᵥ v)).re := by
    simp only [stageTwoConstTerm_def]
    rw [re_trace_mul_conjTranspose_outerSelf G_AB F ϕ,
      re_trace_mul_conjTranspose_outerSelf G_AB F_tilde ϕ,
      re_trace_mul_conjTranspose_outerSelf G_bar F ϕ,
      re_trace_mul_conjTranspose_outerSelf G_bar F_tilde ϕ]
    have hb_eq : (star h_b ⬝ᵥ (F_tilde *ᵥ h_b)).re = (star h_b ⬝ᵥ (F *ᵥ h_b)).re :=
      congrArg Complex.re (quadForm_hb_rankOneRecoveryMatrix_eq hF.isHermitian hpos)
    dsimp only [F_tilde, h_b, v] at hb_eq ⊢
    rw [hb_eq]
    ring
  have hquad_mono := btiQuad_monotone_rankOneRecovery δ hF hpos hQ_psd
  have htr_le : (btiQuadMatrix δ F_tilde Q).trace.re ≤ (btiQuadMatrix δ F Q).trace.re :=
    hquad_mono.2
  have hA_frob : ∀ X : Matrix (Fin N_t) (Fin N_t) ℂ,
      (∑ p, ∑ q, ‖btiQuadMatrix δ X Q p q‖ ^ 2) =
        c ^ 2 * ∑ n₁ : Fin N_t, ∑ n₂ : Fin N_t, ‖X n₁ n₂‖ ^ 2 := fun X ↦ by
    simp only [btiQuadMatrix_def, Matrix.smul_apply, Matrix.kronecker_apply, Matrix.transpose_apply,
      Q, outerSelf_def, smul_eq_mul, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg δ), mul_pow, Fintype.sum_prod_type]
    have hstep1 : ∀ (n₁ : Fin N_t) (m₁ : Fin M) (n₂ : Fin N_t),
        (∑ m₂ : Fin M, (δ ^ 2) ^ 2 * (‖X n₂ n₁‖ ^ 2 * (‖ϕ m₁‖ ^ 2 * ‖ϕ m₂‖ ^ 2))) =
          (δ ^ 2) ^ 2 * ‖X n₂ n₁‖ ^ 2 * ‖ϕ m₁‖ ^ 2 * s := fun n₁ m₁ n₂ ↦ by
      simp_rw [← mul_assoc, ← Finset.mul_sum]; rfl
    have hstep2 : ∀ (n₁ : Fin N_t) (m₁ : Fin M),
        (∑ n₂ : Fin N_t, (δ ^ 2) ^ 2 * ‖X n₂ n₁‖ ^ 2 * ‖ϕ m₁‖ ^ 2 * s) =
          ((δ ^ 2) ^ 2 * s * ∑ n₂ : Fin N_t, ‖X n₂ n₁‖ ^ 2) * ‖ϕ m₁‖ ^ 2 := fun n₁ m₁ ↦ by
      have hcomm : ∀ n₂ : Fin N_t, (δ ^ 2) ^ 2 * ‖X n₂ n₁‖ ^ 2 * ‖ϕ m₁‖ ^ 2 * s =
          (δ ^ 2) ^ 2 * s * ‖ϕ m₁‖ ^ 2 * ‖X n₂ n₁‖ ^ 2 := fun _ ↦ by ring
      simp_rw [hcomm, ← Finset.mul_sum]; ring
    have hstep3 : ∀ n₁ : Fin N_t,
        (∑ m₁ : Fin M, ((δ ^ 2) ^ 2 * s * ∑ n₂ : Fin N_t, ‖X n₂ n₁‖ ^ 2) * ‖ϕ m₁‖ ^ 2) =
          c ^ 2 * ∑ n₂ : Fin N_t, ‖X n₂ n₁‖ ^ 2 := fun n₁ ↦ by
      rw [← Finset.mul_sum]
      change ((δ ^ 2) ^ 2 * s * ∑ n₂ : Fin N_t, ‖X n₂ n₁‖ ^ 2) * s = _
      dsimp [c]; ring
    simp_rw [hstep1, hstep2, hstep3, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  have ha_norm : ∀ {X : Matrix (Fin N_t) (Fin N_t) ℂ}, X.IsHermitian →
      (∑ p, ‖btiLinVector δ G_bar X Q p‖ ^ 2) = c * ∑ n : Fin N_t, ‖(X *ᵥ v) n‖ ^ 2 := by
    intro X hX
    have hentry : ∀ (n : Fin N_t) (m : Fin M),
        btiLinVector δ G_bar X Q (n, m) = (δ : ℂ) * ϕ m * star ((X *ᵥ v) n) := fun n m ↦ by
      rw [btiLinVector_def, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
        Matrix.transpose_apply, Q, outerSelf_def, colVec_apply, v, Matrix.conjTranspose_apply,
        RCLike.star_def, map_sum, map_mul, starRingEnd_self_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n₂ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
      have hX_nn : X n₂ n = starRingEnd ℂ (X n n₂) := by
        simpa [Matrix.conjTranspose_apply, RCLike.star_def] using
          (congrFun (congrFun hX n₂) n).symm
      rw [hX_nn]; ring
    rw [Fintype.sum_prod_type]
    simp_rw [hentry, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    calc (∑ n : Fin N_t, ∑ m : Fin M, δ ^ 2 * ‖ϕ m‖ ^ 2 * ‖(X *ᵥ v) n‖ ^ 2)
        = ∑ n : Fin N_t, (δ ^ 2 * ∑ m : Fin M, ‖ϕ m‖ ^ 2) * ‖(X *ᵥ v) n‖ ^ 2 := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
      _ = c * ∑ n : Fin N_t, ‖(X *ᵥ v) n‖ ^ 2 := (Finset.mul_sum _ _ _).symm
  rcases eq_or_lt_of_le hc0 with hc_zero | hc_pos
  · have hA0 : ∀ X : Matrix (Fin N_t) (Fin N_t) ℂ,
        (∑ p, ∑ q, ‖btiQuadMatrix δ X Q p q‖ ^ 2) = 0 := fun X ↦ by
      rw [hA_frob X, ← hc_zero]; ring
    have ha0 : ∀ {X : Matrix (Fin N_t) (Fin N_t) ℂ}, X.IsHermitian →
        (∑ p, ‖btiLinVector δ G_bar X Q p‖ ^ 2) = 0 := fun hX ↦ by
      rw [ha_norm hX, ← hc_zero, zero_mul]
    have hmat0 : ∀ X : Matrix (Fin N_t) (Fin N_t) ℂ, btiQuadMatrix δ X Q = 0 := fun X ↦ by
      ext p q
      have hsq0 : ‖btiQuadMatrix δ X Q p q‖ ^ 2 = 0 := by
        refine le_antisymm ?_ (sq_nonneg _)
        have h1 : ‖btiQuadMatrix δ X Q p q‖ ^ 2 ≤ ∑ q', ‖btiQuadMatrix δ X Q p q'‖ ^ 2 :=
          Finset.single_le_sum (f := fun q' ↦ ‖btiQuadMatrix δ X Q p q'‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ q)
        have h2 : (∑ q', ‖btiQuadMatrix δ X Q p q'‖ ^ 2) ≤
            ∑ p', ∑ q', ‖btiQuadMatrix δ X Q p' q'‖ ^ 2 :=
          Finset.single_le_sum (f := fun p' ↦ ∑ q', ‖btiQuadMatrix δ X Q p' q'‖ ^ 2)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ p)
        linarith [hA0 X]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have heig_le :
        (isHermitian_btiQuadMatrix δ (isHermitian_outerSelf f₀) hQ_herm).maxEigenvaluePosPart ≤
        (isHermitian_btiQuadMatrix δ hF.isHermitian hQ_herm).maxEigenvaluePosPart := by
      have h1 :
          (isHermitian_btiQuadMatrix δ (isHermitian_outerSelf f₀) hQ_herm).maxEigenvaluePosPart ≤
          (btiQuadMatrix δ F_tilde Q).trace.re :=
        maxEigenvaluePosPart_le_re_trace_of_posSemidef
          (posSemidef_btiQuadMatrix δ (posSemidef_rankOneRecoveryMatrix F h_b) hQ_psd)
      have htr0 : (btiQuadMatrix δ F_tilde Q).trace.re = 0 := by
        rw [hmat0 F_tilde, Matrix.trace_zero, Complex.zero_re]
      rw [htr0] at h1
      exact h1.trans (Matrix.IsHermitian.maxEigenvaluePosPart_nonneg _)
    have hv_le : (star v ⬝ᵥ (F_tilde *ᵥ v)).re ≤ (star v ⬝ᵥ (F *ᵥ v)).re :=
      re_quadForm_he_rankOneRecoveryMatrix_le hF hpos v
    have ha0_Ft : (∑ p, ‖btiLinVector δ G_bar F_tilde Q p‖ ^ 2) = 0 :=
      ha0 (isHermitian_outerSelf f₀)
    change (btiQuadMatrix δ F_tilde Q).trace.re +
        √(2 * ϱ) * √((∑ p, ∑ q, ‖btiQuadMatrix δ F_tilde Q p q‖ ^ 2) +
          2 * ∑ p, ‖btiLinVector δ G_bar F_tilde Q p‖ ^ 2) +
        ϱ * (isHermitian_btiQuadMatrix δ (isHermitian_outerSelf f₀) hQ_herm).maxEigenvaluePosPart -
        stageTwoConstTerm σ_sq R G_AB G_bar F_tilde Q ≤
      (btiQuadMatrix δ F Q).trace.re +
        √(2 * ϱ) * √((∑ p, ∑ q, ‖btiQuadMatrix δ F Q p q‖ ^ 2) +
          2 * ∑ p, ‖btiLinVector δ G_bar F Q p‖ ^ 2) +
        ϱ * (isHermitian_btiQuadMatrix δ hF.isHermitian hQ_herm).maxEigenvaluePosPart -
        stageTwoConstTerm σ_sq R G_AB G_bar F Q
    rw [hA0 F_tilde, hA0 F, ha0_Ft, ha0 hF.isHermitian]
    simp only [mul_zero, add_zero, Real.sqrt_zero]
    linarith [mul_le_mul_of_nonneg_left heig_le hϱ]
  · have hs_pos : 0 < s := by
      by_contra! hs_le
      have hs_eq : s = 0 := le_antisymm hs_le hs0
      have : c = 0 := by dsimp [c]; rw [hs_eq, mul_zero]
      linarith
    let r : ℝ := ∑ n : Fin N_t, ‖f₀ n‖ ^ 2
    have hr_pos : 0 < r := by
      have hr0 : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rcases eq_or_lt_of_le hr0 with hr_eq | hr_gt
      · have hf0 : f₀ = 0 := by
          ext n
          have hle : ‖f₀ n‖ ^ 2 ≤ r :=
            Finset.single_le_sum (f := fun k ↦ ‖f₀ k‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ n)
          exact norm_eq_zero.mp
            (sq_eq_zero_iff.mp (le_antisymm (hle.trans hr_eq.symm.le) (sq_nonneg _)))
        have hFt0 : F_tilde = 0 := by
          ext i j; simp [F_tilde, rankOneRecoveryMatrix_def, f₀, hf0, outerSelf_def]
        have hq := quadForm_hb_rankOneRecoveryMatrix_eq hF.isHermitian hpos
        change star h_b ⬝ᵥ (F_tilde *ᵥ h_b) = star h_b ⬝ᵥ (F *ᵥ h_b) at hq
        rw [hFt0, Matrix.zero_mulVec, dotProduct_zero] at hq
        have hre0 : 0 = (star h_b ⬝ᵥ (F *ᵥ h_b)).re := congrArg Complex.re hq
        dsimp only [h_b] at hre0 hpos
        linarith
      · exact hr_gt
    let e : Fin N_t → ℂ := ((√r)⁻¹ : ℂ) • f₀
    have he_norm : (∑ n : Fin N_t, ‖e n‖ ^ 2) = 1 := by
      simp only [e, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hr_pos.le,
        ← Finset.mul_sum]
      exact inv_mul_cancel₀ hr_pos.ne'
    have hFt_eq : F_tilde = (r : ℂ) • outerSelf e := by
      ext i j
      simp only [F_tilde, rankOneRecoveryMatrix_def, f₀, e, outerSelf_def, Matrix.smul_apply,
        Pi.smul_apply, smul_eq_mul, RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
      have hsq : (r : ℂ) * ((√r)⁻¹ : ℂ) * ((√r)⁻¹ : ℂ) = 1 := by
        rw [mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
          Real.mul_self_sqrt hr_pos.le, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne',
          Complex.ofReal_one]
      calc f₀ i * starRingEnd ℂ (f₀ j)
          = ((r : ℂ) * ((√r)⁻¹ : ℂ) * ((√r)⁻¹ : ℂ)) * (f₀ i * starRingEnd ℂ (f₀ j)) := by
              rw [hsq, one_mul]
        _ = (r : ℂ) * (((√r)⁻¹ : ℂ) * f₀ i * (((√r)⁻¹ : ℂ) * starRingEnd ℂ (f₀ j))) := by ring
    let α : ℝ := (star e ⬝ᵥ (F *ᵥ e)).re
    let V : ℝ := (star v ⬝ᵥ (F *ᵥ v)).re
    let β : ℝ := ‖star e ⬝ᵥ v‖
    let γ : ℝ := ‖star e ⬝ᵥ (F *ᵥ v)‖
    have hee_dot : star e ⬝ᵥ e = 1 := by
      have h1 : star e ⬝ᵥ e = ∑ n : Fin N_t, ((‖e n‖ ^ 2 : ℝ) : ℂ) := by
        simp only [dotProduct, Pi.star_apply, RCLike.star_def]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [Complex.conj_mul']; norm_cast
      rw [h1, ← Complex.ofReal_sum, he_norm, Complex.ofReal_one]
    have houter_mul : ∀ w : Fin N_t → ℂ, outerSelf e *ᵥ w = (star e ⬝ᵥ w) • e := fun w ↦ by
      ext i
      simp only [Matrix.mulVec, dotProduct, outerSelf_def, Pi.star_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have heFt_e : (star e ⬝ᵥ (F_tilde *ᵥ e)).re = r := by
      rw [hFt_eq, Matrix.smul_mulVec, houter_mul, dotProduct_smul, dotProduct_smul, hee_dot,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, Complex.ofReal_re]
    have hvFt_v : (star v ⬝ᵥ (F_tilde *ᵥ v)).re = r * β ^ 2 := by
      have hve : star v ⬝ᵥ e = star (star e ⬝ᵥ v) := by
        simp [dotProduct, mul_comm]
      rw [hFt_eq, Matrix.smul_mulVec, houter_mul, dotProduct_smul, dotProduct_smul, hve,
        smul_eq_mul, smul_eq_mul]
      have hmod : (star e ⬝ᵥ v) * star (star e ⬝ᵥ v) = ((β ^ 2 : ℝ) : ℂ) := by
        dsimp only [β]
        change (star e ⬝ᵥ v) * starRingEnd ℂ (star e ⬝ᵥ v) = _
        rw [Complex.mul_conj']
        norm_cast
      rw [hmod, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hrα : r ≤ α := by
      have h := re_quadForm_he_rankOneRecoveryMatrix_le hF hpos e
      rwa [heFt_e] at h
    have hV_ge : r * β ^ 2 ≤ V := by
      have h := re_quadForm_he_rankOneRecoveryMatrix_le hF hpos v
      rwa [hvFt_v] at h
    have hFt_frob : (∑ n₁ : Fin N_t, ∑ n₂ : Fin N_t, ‖F_tilde n₁ n₂‖ ^ 2) = r ^ 2 := by
      simp only [F_tilde, rankOneRecoveryMatrix_def, outerSelf_def, norm_mul, norm_star, mul_pow]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      dsimp [r, f₀]; ring
    have hFt_v_norm : (∑ n : Fin N_t, ‖(F_tilde *ᵥ v) n‖ ^ 2) = r ^ 2 * β ^ 2 := by
      rw [hFt_eq, Matrix.smul_mulVec, houter_mul]
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, mul_pow]
      simp_rw [← Finset.mul_sum]
      rw [he_norm, mul_one]
    have hF_v_norm : γ ^ 2 ≤ ∑ n : Fin N_t, ‖(F *ᵥ v) n‖ ^ 2 := by
      have hcs := norm_sq_star_dotProduct_le e (F *ᵥ v)
      rwa [he_norm, one_mul] at hcs
    have hF_frob : α ^ 2 ≤ ∑ n₁ : Fin N_t, ∑ n₂ : Fin N_t, ‖F n₁ n₂‖ ^ 2 := by
      have hα_pos : 0 ≤ α := hr_pos.le.trans hrα
      have h1 : α ≤ ‖star e ⬝ᵥ (F *ᵥ e)‖ := Complex.re_le_norm _
      have h2 : ‖star e ⬝ᵥ (F *ᵥ e)‖ ^ 2 ≤ ∑ i : Fin N_t, ‖(F *ᵥ e) i‖ ^ 2 := by
        have hcs := norm_sq_star_dotProduct_le e (F *ᵥ e)
        rwa [he_norm, one_mul] at hcs
      have h3 : ∀ i : Fin N_t, ‖(F *ᵥ e) i‖ ^ 2 ≤ ∑ j : Fin N_t, ‖F i j‖ ^ 2 := fun i ↦ by
        have hrow : (F *ᵥ e) i = star (star (F i)) ⬝ᵥ e := by simp [Matrix.mulVec, dotProduct]
        rw [hrow]
        have hcs := norm_sq_star_dotProduct_le (star (F i)) e
        rw [he_norm, mul_one] at hcs
        simpa only [Pi.star_apply, norm_star] using hcs
      exact (pow_le_pow_left₀ hα_pos h1 2).trans (h2.trans (Finset.sum_le_sum fun i _ ↦ h3 i))
    have heig_Ft :
        (isHermitian_btiQuadMatrix δ (isHermitian_outerSelf f₀) hQ_herm).maxEigenvaluePosPart ≤
        c * r := by
      have h1 := maxEigenvaluePosPart_le_re_trace_of_posSemidef
        (posSemidef_btiQuadMatrix δ (posSemidef_rankOneRecoveryMatrix F h_b) hQ_psd)
      have htr : (btiQuadMatrix δ F_tilde Q).trace.re = c * r := by
        change (btiQuadMatrix δ (outerSelf f₀) Q).trace.re = c * r
        rw [btiQuadMatrix_def]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.kronecker_apply,
          Matrix.transpose_apply, Fintype.sum_prod_type, Complex.re_sum, Q,
          outerSelf_def, smul_eq_mul]
        have hdiag : ∀ (n : Fin N_t) (m : Fin M),
            (((δ ^ 2 : ℝ) : ℂ) * (f₀ n * star (f₀ n) * (ϕ m * star (ϕ m)))).re =
              δ ^ 2 * ‖f₀ n‖ ^ 2 * ‖ϕ m‖ ^ 2 := fun n m ↦ by
          have hfn : f₀ n * star (f₀ n) = ((‖f₀ n‖ ^ 2 : ℝ) : ℂ) := by
            change f₀ n * starRingEnd ℂ (f₀ n) = _; rw [Complex.mul_conj']; norm_cast
          have hϕm : ϕ m * star (ϕ m) = ((‖ϕ m‖ ^ 2 : ℝ) : ℂ) := by
            change ϕ m * starRingEnd ℂ (ϕ m) = _; rw [Complex.mul_conj']; norm_cast
          rw [hfn, hϕm, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
          ring
        have hsum : (∑ n : Fin N_t, ∑ m : Fin M,
            (((δ ^ 2 : ℝ) : ℂ) * (f₀ n * star (f₀ n) * (ϕ m * star (ϕ m)))).re) =
            ∑ n : Fin N_t, ∑ m : Fin M, (δ ^ 2 * ‖f₀ n‖ ^ 2 * ‖ϕ m‖ ^ 2) :=
          Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ hdiag n m
        rw [hsum]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
        dsimp [c, r, s]; ring
      exact h1.trans_eq htr
    have heig_F :
        c * α ≤ (isHermitian_btiQuadMatrix δ hF.isHermitian hQ_herm).maxEigenvaluePosPart := by
      let u : Fin N_t × Fin M → ℂ := fun p ↦ star (e p.1) * ϕ p.2
      have hu_norm : (∑ p : Fin N_t × Fin M, ‖u p‖ ^ 2) = s := by
        simp only [u, Fintype.sum_prod_type, norm_mul, norm_star, mul_pow]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        rw [he_norm, one_mul]
      have hu_quad : (star u ⬝ᵥ (btiQuadMatrix δ F Q *ᵥ u)).re = (c * α) * s := by
        have hc_eq : star u ⬝ᵥ (btiQuadMatrix δ F Q *ᵥ u) =
            ((δ ^ 2 * s ^ 2 : ℝ) : ℂ) * star (star e ⬝ᵥ (F *ᵥ e)) := by
          simp only [u, btiQuadMatrix_def, Q, outerSelf_def, dotProduct, Matrix.mulVec,
            Matrix.smul_apply, Matrix.kronecker_apply, Matrix.transpose_apply,
            Fintype.sum_prod_type, Pi.star_apply, RCLike.star_def, map_mul,
            starRingEnd_self_apply, smul_eq_mul, Finset.mul_sum]
          have hs_c : (∑ m : Fin M, ϕ m * starRingEnd ℂ (ϕ m)) = (s : ℂ) := by
            have hm : ∀ m : Fin M, ϕ m * starRingEnd ℂ (ϕ m) = ((‖ϕ m‖ ^ 2 : ℝ) : ℂ) := fun m ↦ by
              rw [Complex.mul_conj']; norm_cast
            simp_rw [hm, ← Complex.ofReal_sum]
            rfl
          have hswap_u :
              (∑ n₁ : Fin N_t, ∑ m₁ : Fin M, ∑ n₂ : Fin N_t, ∑ m₂ : Fin M,
                e n₁ * starRingEnd ℂ (ϕ m₁) *
                  (((δ ^ 2 : ℝ) : ℂ) * (F n₂ n₁ * (ϕ m₁ * starRingEnd ℂ (ϕ m₂))) *
                    (starRingEnd ℂ (e n₂) * ϕ m₂))) =
              ((δ ^ 2 : ℝ) : ℂ) *
                (∑ m₁ : Fin M, ϕ m₁ * starRingEnd ℂ (ϕ m₁)) *
                (∑ m₂ : Fin M, ϕ m₂ * starRingEnd ℂ (ϕ m₂)) *
                (∑ n₁ : Fin N_t, ∑ n₂ : Fin N_t,
                  e n₁ * (starRingEnd ℂ (F n₁ n₂) * starRingEnd ℂ (e n₂))) := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m₂ _ ↦ Finset.sum_congr rfl fun m₁ _ ↦ ?_
            have hF_nn : F n₂ n₁ = starRingEnd ℂ (F n₁ n₂) := by
              simpa [Matrix.conjTranspose_apply, RCLike.star_def] using
                (congrFun (congrFun hF.isHermitian n₂) n₁).symm
            rw [hF_nn]; ring
          rw [hswap_u, hs_c]
          simp only [map_sum, map_mul, starRingEnd_self_apply]
          push_cast; ring
        rw [hc_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, RCLike.star_def,
          Complex.conj_re, zero_mul, sub_zero]
        dsimp [c, α]; ring
      have hray := re_quadForm_le_maxEigenvaluePosPart_mul_norm_sq
        (isHermitian_btiQuadMatrix δ hF.isHermitian hQ_herm) u
      rw [hu_norm, hu_quad] at hray
      exact le_of_mul_le_mul_right hray hs_pos
    have hcs_cond : r * β ≤ γ ∨ (r * β - γ) ^ 2 ≤ (α - r) * (V - r * β ^ 2) := by
      by_cases hle : r * β ≤ γ
      · exact Or.inl hle
      · right
        have hgt : γ < r * β := lt_of_not_ge hle
        have hD_psd := sub_rankOneRecoveryMatrix_posSemidef hF hpos
        have hcs := norm_sq_dotProduct_mulVec_le_posSemidef hD_psd e v
        have heDv : star e ⬝ᵥ ((F - F_tilde) *ᵥ v) =
            star e ⬝ᵥ (F *ᵥ v) - (r : ℂ) * (star e ⬝ᵥ v) := by
          rw [Matrix.sub_mulVec, dotProduct_sub, hFt_eq, Matrix.smul_mulVec, houter_mul,
            dotProduct_smul, dotProduct_smul, hee_dot, smul_eq_mul, smul_eq_mul, mul_one]
        have heDe : (star e ⬝ᵥ ((F - F_tilde) *ᵥ e)).re = α - r := by
          rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, heFt_e]
        have hvDv : (star v ⬝ᵥ ((F - F_tilde) *ᵥ v)).re = V - r * β ^ 2 := by
          rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hvFt_v]
        rw [heDv, heDe, hvDv] at hcs
        have htri : r * β - γ ≤ ‖star e ⬝ᵥ (F *ᵥ v) - (r : ℂ) * (star e ⬝ᵥ v)‖ := by
          have h1 := norm_sub_norm_le ((r : ℂ) * (star e ⬝ᵥ v)) (star e ⬝ᵥ (F *ᵥ v))
          rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at h1
          exact h1
        exact (pow_le_pow_left₀ (by linarith) htri 2).trans hcs
    have hscalar := bti_rankOne_scalar_ineq hϱ hc0 hr_pos.le hrα (norm_nonneg _) (norm_nonneg _)
      hV_ge hcs_cond
    have hrad_F_ge : √(c ^ 2 * α ^ 2 + 2 * c * γ ^ 2) ≤
        √((∑ p, ∑ q, ‖btiQuadMatrix δ F Q p q‖ ^ 2) +
          2 * ∑ p, ‖btiLinVector δ G_bar F Q p‖ ^ 2) := by
      rw [hA_frob F, ha_norm hF.isHermitian]
      refine Real.sqrt_le_sqrt ?_
      nlinarith
    have ha_Ft_norm : (∑ p, ‖btiLinVector δ G_bar F_tilde Q p‖ ^ 2) =
        c * ∑ n : Fin N_t, ‖(F_tilde *ᵥ v) n‖ ^ 2 :=
      ha_norm (isHermitian_outerSelf f₀)
    have hrad_Ft_eq : √((∑ p, ∑ q, ‖btiQuadMatrix δ F_tilde Q p q‖ ^ 2) +
          2 * ∑ p, ‖btiLinVector δ G_bar F_tilde Q p‖ ^ 2) =
        √(c ^ 2 * r ^ 2 + 2 * c * r ^ 2 * β ^ 2) := by
      rw [hA_frob F_tilde, hFt_frob, ha_Ft_norm, hFt_v_norm]
      congr 1; ring
    change (btiQuadMatrix δ F_tilde Q).trace.re +
        √(2 * ϱ) * √((∑ p, ∑ q, ‖btiQuadMatrix δ F_tilde Q p q‖ ^ 2) +
          2 * ∑ p, ‖btiLinVector δ G_bar F_tilde Q p‖ ^ 2) +
        ϱ * (isHermitian_btiQuadMatrix δ (isHermitian_outerSelf f₀) hQ_herm).maxEigenvaluePosPart -
        stageTwoConstTerm σ_sq R G_AB G_bar F_tilde Q ≤
      (btiQuadMatrix δ F Q).trace.re +
        √(2 * ϱ) * √((∑ p, ∑ q, ‖btiQuadMatrix δ F Q p q‖ ^ 2) +
          2 * ∑ p, ‖btiLinVector δ G_bar F Q p‖ ^ 2) +
        ϱ * (isHermitian_btiQuadMatrix δ hF.isHermitian hQ_herm).maxEigenvaluePosPart -
        stageTwoConstTerm σ_sq R G_AB G_bar F Q
    rw [hrad_Ft_eq]
    have hmul_rad_F := mul_le_mul_of_nonneg_left hrad_F_ge (Real.sqrt_nonneg (2 * ϱ))
    have heig1 := mul_le_mul_of_nonneg_left heig_Ft hϱ
    have heig2 := mul_le_mul_of_nonneg_left heig_F hϱ
    linarith [hvFt_v]

/-- **Proposition 6 Rank-One Exactness of BTI-I SDP (`FINAL_VERSION.tex:590-592`)**:
if `(F, ζ, υ)` is feasible for the relaxed BTI-I beamforming SDP (`F ⪰ 0`, `btiSlackFeasible`) with
`0 < p_out ≤ 1` and `0 < Re(h_b^H F h_b)` (`h_b = G_ABᴴ *ᵥ ϕ`), then the rank-one recovered matrix
`\widetilde{F}^* = rankOneRecoveryMatrix F h_b` is positive semidefinite, has exact rank `1`,
achieves no larger transmit power `Re Tr(\widetilde{F}^*) ≤ Re Tr(F)`, and admits slack variables
`(ζ', υ')` satisfying `btiSlackFeasible`. -/
theorem btiSlackFeasible_rankOneRecovery {M N_t : ℕ}
    {σ_sq R δ p_out ζ υ : ℝ} (hp0 : 0 < p_out) (hp1 : p_out ≤ 1)
    (G_AB G_bar : Matrix (Fin M) (Fin N_t) ℂ) (ϕ : Fin M → ℂ)
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.PosSemidef)
    (hpos : 0 < (star (G_ABᴴ *ᵥ ϕ) ⬝ᵥ (F *ᵥ (G_ABᴴ *ᵥ ϕ))).re)
    (hfeas : btiSlackFeasible σ_sq R δ p_out G_AB G_bar F (outerSelf ϕ) ζ υ) :
    let h_b := G_ABᴴ *ᵥ ϕ
    let F_tilde := rankOneRecoveryMatrix F h_b
    F_tilde.PosSemidef ∧
      F_tilde.rank = 1 ∧
      F_tilde.trace.re ≤ F.trace.re ∧
      ∃ ζ' υ' : ℝ, btiSlackFeasible σ_sq R δ p_out G_AB G_bar F_tilde (outerSelf ϕ) ζ' υ' := by
  intro h_b F_tilde
  have hmargin_F :
      btiDeterministicMargin σ_sq R δ p_out G_AB G_bar hF.isHermitian (isHermitian_outerSelf ϕ) ≤
        0 :=
    (btiDeterministicMargin_le_zero_iff_slack hp0 hp1 G_AB G_bar hF.isHermitian
      (isHermitian_outerSelf ϕ)).mpr ⟨ζ, υ, hfeas⟩
  have hmargin_Ft :
      btiDeterministicMargin σ_sq R δ p_out G_AB G_bar
        (isHermitian_outerSelf (rankOneRecoveryVec F h_b)) (isHermitian_outerSelf ϕ) ≤ 0 :=
    (btiDeterministicMargin_rankOneRecovery_le hp0 hp1 G_AB G_bar ϕ hF hpos).trans hmargin_F
  refine ⟨posSemidef_rankOneRecoveryMatrix F h_b,
    rank_rankOneRecoveryMatrix_eq_one hF.isHermitian hpos, ?_,
    (btiDeterministicMargin_le_zero_iff_slack hp0 hp1 G_AB G_bar
      (isHermitian_outerSelf (rankOneRecoveryVec F h_b)) (isHermitian_outerSelf ϕ)).mp hmargin_Ft⟩
  dsimp only [F_tilde]
  rw [rankOneRecoveryMatrix_def, re_trace_outerSelf]
  exact re_trace_rankOneRecoveryMatrix_le hF hpos

/-- **Proposition 6 Rank-One Exactness under Positive Target Secrecy Rate (`R > 0`, `σ² > 0`)**:
derives the non-degeneracy condition `0 < Re(h_b^H F h_b)` automatically from `btiSlackFeasible`
whenever `0 < σ_sq` and `0 < R` (as assumed in `FINAL_VERSION.tex:564`), and invokes
`btiSlackFeasible_rankOneRecovery`. -/
theorem btiSlackFeasible_rankOneRecovery_of_pos_rate {M N_t : ℕ}
    {σ_sq R δ p_out ζ υ : ℝ} (hσ : 0 < σ_sq) (hR : 0 < R) (hp0 : 0 < p_out) (hp1 : p_out ≤ 1)
    (G_AB G_bar : Matrix (Fin M) (Fin N_t) ℂ) (ϕ : Fin M → ℂ)
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.PosSemidef)
    (hfeas : btiSlackFeasible σ_sq R δ p_out G_AB G_bar F (outerSelf ϕ) ζ υ) :
    let h_b := G_ABᴴ *ᵥ ϕ
    let F_tilde := rankOneRecoveryMatrix F h_b
    F_tilde.PosSemidef ∧
      F_tilde.rank = 1 ∧
      F_tilde.trace.re ≤ F.trace.re ∧
      ∃ ζ' υ' : ℝ, btiSlackFeasible σ_sq R δ p_out G_AB G_bar F_tilde (outerSelf ϕ) ζ' υ' := by
  rcases hfeas with ⟨hυ0, hpsd, hζ, hlin⟩
  have hϱ : 0 ≤ -Real.log p_out := neg_nonneg.mpr (Real.log_nonpos hp0.le hp1)
  have hζ_nonneg : 0 ≤ ζ := le_trans (Real.sqrt_nonneg _) hζ
  have hA_psd : (btiQuadMatrix δ F (outerSelf ϕ)).PosSemidef :=
    posSemidef_btiQuadMatrix δ hF (posSemidef_outerSelf ϕ)
  have hA_tr : 0 ≤ (btiQuadMatrix δ F (outerSelf ϕ)).trace.re :=
    hA_psd.isHermitian.maxEigenvaluePosPart_nonneg.trans
      (maxEigenvaluePosPart_le_re_trace_of_posSemidef hA_psd)
  have hGbar_nonneg : 0 ≤ ((G_bar * F * G_barᴴ * outerSelf ϕ).trace).re := by
    rw [re_trace_mul_conjTranspose_outerSelf]
    have hq := hF.dotProduct_mulVec_nonneg (G_barᴴ *ᵥ ϕ)
    rw [Complex.nonneg_iff] at hq
    exact hq.1
  have hc1_nonneg : 0 ≤ stageTwoConstTerm σ_sq R G_AB G_bar F (outerSelf ϕ) := by
    have h1 : 0 ≤ Real.sqrt (2 * (-Real.log p_out)) * ζ :=
      mul_nonneg (Real.sqrt_nonneg _) hζ_nonneg
    have h2 : 0 ≤ (-Real.log p_out) * υ := mul_nonneg hϱ hυ0
    linarith
  have hconst_rew :
      stageTwoConstTerm σ_sq R G_AB G_bar F (outerSelf ϕ) =
        (2 : ℝ) ^ (-R) * (star (G_ABᴴ *ᵥ ϕ) ⬝ᵥ (F *ᵥ (G_ABᴴ *ᵥ ϕ))).re -
          (1 - (2 : ℝ) ^ (-R)) * σ_sq - ((G_bar * F * G_barᴴ * outerSelf ϕ).trace).re := by
    rw [stageTwoConstTerm_def, re_trace_mul_conjTranspose_outerSelf]
    ring
  have h2R_lt_one : (2 : ℝ) ^ (-R) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hR)
  have h2R_pos : 0 < (2 : ℝ) ^ (-R) := Real.rpow_pos_of_pos (by norm_num) (-R)
  have hmul_pos : 0 < (2 : ℝ) ^ (-R) * (star (G_ABᴴ *ᵥ ϕ) ⬝ᵥ (F *ᵥ (G_ABᴴ *ᵥ ϕ))).re := by
    have hrem : 0 < (1 - (2 : ℝ) ^ (-R)) * σ_sq := mul_pos (sub_pos.mpr h2R_lt_one) hσ
    linarith
  have hpos : 0 < (star (G_ABᴴ *ᵥ ϕ) ⬝ᵥ (F *ᵥ (G_ABᴴ *ᵥ ϕ))).re :=
    pos_of_mul_pos_right hmul_pos h2R_pos.le
  exact btiSlackFeasible_rankOneRecovery hp0 hp1 G_AB G_bar ϕ hF hpos
    ⟨hυ0, hpsd, hζ, hlin⟩

/-- **Proposition 6 Rank-One Margin Monotonicity for Physical Stage-2 BTI-I**:
under the exact post-deployment `M × M` BTI-I model (`stageTwoBtiDeterministicMargin`), the
rank-one recovered beamformer `rankOneRecoveryVec F (G_ABᴴ *ᵥ ϕ)` also never increases the
deterministic BTI-I margin when `0 ≤ L_IE`, `0 ≤ κ`, `0 < p_out ≤ 1`, `F ⪰ 0`, and
`0 < Re(h_b^H F h_b)`. -/
theorem stageTwoBtiDeterministicMargin_rankOneRecovery_le {M N_t : ℕ}
    {σ_sq R L_IE κ p_out : ℝ} (hL_IE : 0 ≤ L_IE) (hκ : 0 ≤ κ)
    (hp0 : 0 < p_out) (hp1 : p_out ≤ 1)
    (G_AB H_AI : Matrix (Fin M) (Fin N_t) ℂ)
    (ω_I ω_E : EuclideanSpace ℝ (Fin 2)) (ϕ : Fin M → ℂ)
    {F : Matrix (Fin N_t) (Fin N_t) ℂ} (hF : F.PosSemidef)
    (hpos : 0 < (star (G_ABᴴ *ᵥ ϕ) ⬝ᵥ (F *ᵥ (G_ABᴴ *ᵥ ϕ))).re) :
    let h_b := G_ABᴴ *ᵥ ϕ
    stageTwoBtiDeterministicMargin σ_sq R L_IE κ p_out G_AB H_AI ω_I ω_E
        (isHermitian_outerSelf (rankOneRecoveryVec F h_b)) ϕ ≤
      stageTwoBtiDeterministicMargin σ_sq R L_IE κ p_out G_AB H_AI ω_I ω_E hF.isHermitian ϕ := by
  intro h_b
  let G_bar := cascadedChannel (detChannelIJ M L_IE κ ω_I ω_E) H_AI
  let Q := outerSelf ϕ
  let f₀ := rankOneRecoveryVec F h_b
  let F_tilde := rankOneRecoveryMatrix F h_b
  let v := G_barᴴ *ᵥ ϕ
  let ϱ := -Real.log p_out
  have hϱ : 0 ≤ ϱ := neg_nonneg.mpr (Real.log_nonpos hp0.le hp1)
  have hκ1 : 0 < κ + 1 := by linarith
  set B : Matrix (Fin M) (Fin N_t) ℂ :=
    ((√(L_IE / (κ + 1)) : ℝ) : ℂ) • (Matrix.diagonal (star ϕ) * H_AI) with hB_def
  have hC_eq : ∀ X : Matrix (Fin N_t) (Fin N_t) ℂ,
      stageTwoQuadMatrix L_IE κ H_AI X ϕ = B * X * Bᴴ := fun X ↦ by
    ext m₁ m₂
    simp only [stageTwoQuadMatrix_def, hB_def, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.conjTranspose_apply, Matrix.diagonal_apply, Pi.star_apply, smul_eq_mul, ite_mul,
      mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, RCLike.star_def, map_mul, starRingEnd_self_apply, Complex.conj_ofReal,
      Finset.mul_sum, Finset.sum_mul]
    have hsq : (√(L_IE / (κ + 1)) : ℂ) * (√(L_IE / (κ + 1)) : ℂ) =
        ((L_IE / (κ + 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (div_nonneg hL_IE hκ1.le)]
    refine Finset.sum_congr rfl fun n₂ _ ↦ Finset.sum_congr rfl fun n₁ _ ↦ ?_
    calc ((L_IE / (κ + 1) : ℝ) : ℂ) *
          (starRingEnd ℂ (ϕ m₁) * H_AI m₁ n₁ * X n₁ n₂ * starRingEnd ℂ (H_AI m₂ n₂) * ϕ m₂)
        = ((√(L_IE / (κ + 1)) : ℂ) * (√(L_IE / (κ + 1)) : ℂ)) *
          (starRingEnd ℂ (ϕ m₁) * H_AI m₁ n₁ * X n₁ n₂ * starRingEnd ℂ (H_AI m₂ n₂) * ϕ m₂) := by
            rw [hsq]
      _ = _ := by ring
  have hc_eq : ∀ X : Matrix (Fin N_t) (Fin N_t) ℂ,
      stageTwoLinVector L_IE κ H_AI G_bar X ϕ = (B * X) *ᵥ v := fun X ↦ by
    rw [stageTwoLinVector_def, hB_def, Matrix.smul_mul, Matrix.smul_mulVec]
  have hconst_diff : stageTwoConstTerm σ_sq R G_AB G_bar F Q -
      stageTwoConstTerm σ_sq R G_AB G_bar F_tilde Q =
      (star v ⬝ᵥ (F_tilde *ᵥ v)).re - (star v ⬝ᵥ (F *ᵥ v)).re := by
    simp only [stageTwoConstTerm_def]
    rw [re_trace_mul_conjTranspose_outerSelf G_AB F ϕ,
      re_trace_mul_conjTranspose_outerSelf G_AB F_tilde ϕ,
      re_trace_mul_conjTranspose_outerSelf G_bar F ϕ,
      re_trace_mul_conjTranspose_outerSelf G_bar F_tilde ϕ]
    have hb_eq : (star h_b ⬝ᵥ (F_tilde *ᵥ h_b)).re = (star h_b ⬝ᵥ (F *ᵥ h_b)).re :=
      congrArg Complex.re (quadForm_hb_rankOneRecoveryMatrix_eq hF.isHermitian hpos)
    dsimp only [F_tilde, h_b, v] at hb_eq ⊢
    rw [hb_eq]
    ring
  have htr_le : (stageTwoQuadMatrix L_IE κ H_AI F_tilde ϕ).trace.re ≤
      (stageTwoQuadMatrix L_IE κ H_AI F ϕ).trace.re := by
    have hdiff_psd := posSemidef_stageTwoQuadMatrix hL_IE hκ H_AI
      (sub_rankOneRecoveryMatrix_posSemidef hF hpos) ϕ
    have hsub_eq : stageTwoQuadMatrix L_IE κ H_AI (F - F_tilde) ϕ =
        stageTwoQuadMatrix L_IE κ H_AI F ϕ - stageTwoQuadMatrix L_IE κ H_AI F_tilde ϕ := by
      rw [hC_eq, hC_eq, hC_eq, Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub_eq] at hdiff_psd
    have htr_nonneg : 0 ≤ ((stageTwoQuadMatrix L_IE κ H_AI F ϕ -
        stageTwoQuadMatrix L_IE κ H_AI F_tilde ϕ).trace).re :=
      (Matrix.IsHermitian.maxEigenvaluePosPart_nonneg _).trans
        (maxEigenvaluePosPart_le_re_trace_of_posSemidef hdiff_psd)
    rw [Matrix.trace_sub, Complex.sub_re] at htr_nonneg
    linarith
  let r : ℝ := ∑ n : Fin N_t, ‖f₀ n‖ ^ 2
  have hr_pos : 0 < r := by
    have hr0 : 0 ≤ r := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hr0 with hr_eq | hr_gt
    · have hf0 : f₀ = 0 := by
        ext n
        have hle : ‖f₀ n‖ ^ 2 ≤ r :=
          Finset.single_le_sum (f := fun k ↦ ‖f₀ k‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ n)
        exact norm_eq_zero.mp
          (sq_eq_zero_iff.mp (le_antisymm (hle.trans hr_eq.symm.le) (sq_nonneg _)))
      have hFt0 : F_tilde = 0 := by
        ext i j; simp [F_tilde, rankOneRecoveryMatrix_def, f₀, hf0, outerSelf_def]
      have hq := quadForm_hb_rankOneRecoveryMatrix_eq hF.isHermitian hpos
      change star h_b ⬝ᵥ (F_tilde *ᵥ h_b) = star h_b ⬝ᵥ (F *ᵥ h_b) at hq
      rw [hFt0, Matrix.zero_mulVec, dotProduct_zero] at hq
      have hre0 : 0 = (star h_b ⬝ᵥ (F *ᵥ h_b)).re := congrArg Complex.re hq
      dsimp only [h_b] at hre0 hpos
      linarith
    · exact hr_gt
  let e : Fin N_t → ℂ := ((√r)⁻¹ : ℂ) • f₀
  have he_norm : (∑ n : Fin N_t, ‖e n‖ ^ 2) = 1 := by
    simp only [e, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hr_pos.le,
      ← Finset.mul_sum]
    exact inv_mul_cancel₀ hr_pos.ne'
  have hFt_eq : F_tilde = (r : ℂ) • outerSelf e := by
    ext i j
    simp only [F_tilde, rankOneRecoveryMatrix_def, f₀, e, outerSelf_def, Matrix.smul_apply,
      Pi.smul_apply, smul_eq_mul, RCLike.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
    have hsq : (r : ℂ) * ((√r)⁻¹ : ℂ) * ((√r)⁻¹ : ℂ) = 1 := by
      rw [mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
        Real.mul_self_sqrt hr_pos.le, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne',
        Complex.ofReal_one]
    calc f₀ i * starRingEnd ℂ (f₀ j)
        = ((r : ℂ) * ((√r)⁻¹ : ℂ) * ((√r)⁻¹ : ℂ)) * (f₀ i * starRingEnd ℂ (f₀ j)) := by
            rw [hsq, one_mul]
      _ = (r : ℂ) * (((√r)⁻¹ : ℂ) * f₀ i * (((√r)⁻¹ : ℂ) * starRingEnd ℂ (f₀ j))) := by ring
  have houter_mul : ∀ w : Fin N_t → ℂ, outerSelf e *ᵥ w = (star e ⬝ᵥ w) • e := fun w ↦ by
    ext i
    simp only [Matrix.mulVec, dotProduct, outerSelf_def, Pi.star_apply, Pi.smul_apply,
      smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  let w_B : Fin M → ℂ := B *ᵥ e
  let c_B : ℝ := ∑ m : Fin M, ‖w_B m‖ ^ 2
  have hcB0 : 0 ≤ c_B := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hC_Ft : stageTwoQuadMatrix L_IE κ H_AI F_tilde ϕ = (r : ℂ) • outerSelf w_B := by
    rw [hC_eq F_tilde, hFt_eq]
    ext m₁ m₂
    simp only [w_B, outerSelf_def, Matrix.mul_apply, Matrix.smul_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct, smul_eq_mul, RCLike.star_def, map_sum, map_mul,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₂ _ ↦ Finset.sum_congr rfl fun n₁ _ ↦ ?_
    ring
  have hc_Ft : stageTwoLinVector L_IE κ H_AI G_bar F_tilde ϕ =
      ((r : ℂ) * (star e ⬝ᵥ v)) • w_B := by
    rw [hc_eq F_tilde, ← Matrix.mulVec_mulVec]
    have h1 : F_tilde *ᵥ v = ((r : ℂ) * (star e ⬝ᵥ v)) • e := by
      rw [hFt_eq, Matrix.smul_mulVec, houter_mul, smul_smul]
    rw [h1, Matrix.mulVec_smul]
  rcases eq_or_lt_of_le hcB0 with hcB_zero | hcB_pos
  · have hw0 : w_B = 0 := by
      ext m
      have hle : ‖w_B m‖ ^ 2 ≤ c_B :=
        Finset.single_le_sum (f := fun k ↦ ‖w_B k‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ m)
      exact norm_eq_zero.mp
        (sq_eq_zero_iff.mp (le_antisymm (hle.trans hcB_zero.symm.le) (sq_nonneg _)))
    have hC0 : stageTwoQuadMatrix L_IE κ H_AI F_tilde ϕ = 0 := by
      rw [hC_Ft, hw0]; ext; simp [outerSelf_def]
    have hc0_vec : stageTwoLinVector L_IE κ H_AI G_bar F_tilde ϕ = 0 := by
      rw [hc_Ft, hw0, smul_zero]
    have heig_le :
        (isHermitian_stageTwoQuadMatrix L_IE κ H_AI
          (isHermitian_outerSelf f₀) ϕ).maxEigenvaluePosPart ≤
        (isHermitian_stageTwoQuadMatrix L_IE κ H_AI hF.isHermitian ϕ).maxEigenvaluePosPart := by
      have h1 := maxEigenvaluePosPart_le_re_trace_of_posSemidef
        (posSemidef_stageTwoQuadMatrix hL_IE hκ H_AI (posSemidef_rankOneRecoveryMatrix F h_b) ϕ)
      have htr0 : (stageTwoQuadMatrix L_IE κ H_AI F_tilde ϕ).trace.re = 0 := by
        rw [hC0, Matrix.trace_zero, Complex.zero_re]
      rw [htr0] at h1
      exact h1.trans (Matrix.IsHermitian.maxEigenvaluePosPart_nonneg _)
    have hv_le := re_quadForm_he_rankOneRecoveryMatrix_le hF hpos v
    have hrad_nonneg : 0 ≤ √(2 * ϱ) *
        √((∑ m₁, ∑ m₂, ‖stageTwoQuadMatrix L_IE κ H_AI F ϕ m₁ m₂‖ ^ 2) +
          2 * ∑ m, ‖stageTwoLinVector L_IE κ H_AI G_bar F ϕ m‖ ^ 2) := by positivity
    change (stageTwoQuadMatrix L_IE κ H_AI F_tilde ϕ).trace.re +
        √(2 * ϱ) * √((∑ m₁, ∑ m₂, ‖stageTwoQuadMatrix L_IE κ H_AI F_tilde ϕ m₁ m₂‖ ^ 2) +
          2 * ∑ m, ‖stageTwoLinVector L_IE κ H_AI G_bar F_tilde ϕ m‖ ^ 2) +
        ϱ * (isHermitian_stageTwoQuadMatrix L_IE κ H_AI
          (isHermitian_outerSelf f₀) ϕ).maxEigenvaluePosPart -
        stageTwoConstTerm σ_sq R G_AB G_bar F_tilde Q ≤
      (stageTwoQuadMatrix L_IE κ H_AI F ϕ).trace.re +
        √(2 * ϱ) * √((∑ m₁, ∑ m₂, ‖stageTwoQuadMatrix L_IE κ H_AI F ϕ m₁ m₂‖ ^ 2) +
          2 * ∑ m, ‖stageTwoLinVector L_IE κ H_AI G_bar F ϕ m‖ ^ 2) +
        ϱ * (isHermitian_stageTwoQuadMatrix L_IE κ H_AI hF.isHermitian ϕ).maxEigenvaluePosPart -
        stageTwoConstTerm σ_sq R G_AB G_bar F Q
    have hsum0 : (∑ m₁, ∑ m₂, ‖stageTwoQuadMatrix L_IE κ H_AI F_tilde ϕ m₁ m₂‖ ^ 2) +
        2 * ∑ m, ‖stageTwoLinVector L_IE κ H_AI G_bar F_tilde ϕ m‖ ^ 2 = 0 := by
      rw [hC0, hc0_vec]; simp
    rw [hsum0, Real.sqrt_zero, mul_zero, add_zero]
    linarith [mul_le_mul_of_nonneg_left heig_le hϱ]
  · let w_hat : Fin M → ℂ := ((√c_B)⁻¹ : ℂ) • w_B
    have hwhat_norm : (∑ m : Fin M, ‖w_hat m‖ ^ 2) = 1 := by
      simp only [w_hat, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow, Real.sq_sqrt hcB_pos.le,
        ← Finset.mul_sum]
      exact inv_mul_cancel₀ hcB_pos.ne'
    let y : Fin N_t → ℂ := (c_B⁻¹ : ℂ) • (Bᴴ *ᵥ w_B)
    have hye : star y ⬝ᵥ e = 1 := by
      have h1 : star (Bᴴ *ᵥ w_B) ⬝ᵥ e = (c_B : ℂ) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec]
        change star w_B ⬝ᵥ w_B = (c_B : ℂ)
        have hterm : ∀ m : Fin M, star (w_B m) * w_B m = ((‖w_B m‖ ^ 2 : ℝ) : ℂ) := fun m ↦ by
          change starRingEnd ℂ (w_B m) * w_B m = _; rw [Complex.conj_mul']; norm_cast
        simp only [dotProduct, Pi.star_apply, hterm]
        rw [← Complex.ofReal_sum]
      rw [star_smul, smul_dotProduct, h1, RCLike.star_def, map_inv₀, Complex.conj_ofReal,
        smul_eq_mul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hcB_pos.ne')]
    let α' : ℝ := (star y ⬝ᵥ (F *ᵥ y)).re
    let V : ℝ := (star v ⬝ᵥ (F *ᵥ v)).re
    let β : ℝ := ‖star e ⬝ᵥ v‖
    let γ' : ℝ := ‖star y ⬝ᵥ (F *ᵥ v)‖
    have hyFt_y : (star y ⬝ᵥ (F_tilde *ᵥ y)).re = r := by
      have hey : star e ⬝ᵥ y = 1 := by
        have h := congrArg star hye
        simpa [dotProduct, mul_comm] using h
      rw [hFt_eq, Matrix.smul_mulVec, houter_mul, hey, one_smul, dotProduct_smul, hye,
        smul_eq_mul, mul_one, Complex.ofReal_re]
    have hvFt_v : (star v ⬝ᵥ (F_tilde *ᵥ v)).re = r * β ^ 2 := by
      have hve : star v ⬝ᵥ e = star (star e ⬝ᵥ v) := by simp [dotProduct, mul_comm]
      rw [hFt_eq, Matrix.smul_mulVec, houter_mul, dotProduct_smul, dotProduct_smul, hve,
        smul_eq_mul, smul_eq_mul]
      have hmod : (star e ⬝ᵥ v) * star (star e ⬝ᵥ v) = ((β ^ 2 : ℝ) : ℂ) := by
        dsimp only [β]
        change (star e ⬝ᵥ v) * starRingEnd ℂ (star e ⬝ᵥ v) = _
        rw [Complex.mul_conj']; norm_cast
      rw [hmod, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hrα' : r ≤ α' := by
      have h := re_quadForm_he_rankOneRecoveryMatrix_le hF hpos y
      rwa [hyFt_y] at h
    have hV_ge : r * β ^ 2 ≤ V := by
      have h := re_quadForm_he_rankOneRecoveryMatrix_le hF hpos v
      rwa [hvFt_v] at h
    have hBh_what : Bᴴ *ᵥ w_hat = (√c_B : ℂ) • y := by
      have hsc : ((√c_B)⁻¹ : ℂ) = (√c_B : ℂ) * (c_B⁻¹ : ℂ) := by
        have hne : (√c_B : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hcB_pos).ne'
        have hsq : (√c_B : ℂ) * (√c_B : ℂ) = (c_B : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hcB_pos.le]
        calc ((√c_B)⁻¹ : ℂ)
            = ((√c_B)⁻¹ : ℂ) * ((c_B : ℂ) * (c_B⁻¹ : ℂ)) := by
                rw [mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hcB_pos.ne'), mul_one]
          _ = (((√c_B)⁻¹ : ℂ) * (√c_B : ℂ)) * (√c_B : ℂ) * (c_B⁻¹ : ℂ) := by
                rw [← hsq]; ring
          _ = (√c_B : ℂ) * (c_B⁻¹ : ℂ) := by rw [inv_mul_cancel₀ hne, one_mul]
      ext n
      simp only [w_hat, y, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hsc, mul_assoc]
    have hwhat_CF_what : star w_hat ⬝ᵥ (stageTwoQuadMatrix L_IE κ H_AI F ϕ *ᵥ w_hat) =
        (c_B : ℂ) * (star y ⬝ᵥ (F *ᵥ y)) := by
      rw [hC_eq F, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      have hvec : star w_hat ᵥ* B = star (Bᴴ *ᵥ w_hat) := by
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
      rw [hvec, hBh_what, star_smul, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
        smul_eq_mul, smul_eq_mul, RCLike.star_def, Complex.conj_ofReal]
      have hsq : (√c_B : ℂ) * (√c_B : ℂ) = (c_B : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hcB_pos.le]
      calc (√c_B : ℂ) * ((√c_B : ℂ) * (star y ⬝ᵥ (F *ᵥ y)))
          = ((√c_B : ℂ) * (√c_B : ℂ)) * (star y ⬝ᵥ (F *ᵥ y)) := by ring
        _ = (c_B : ℂ) * (star y ⬝ᵥ (F *ᵥ y)) := by rw [hsq]
    have heig_Ft :
        (isHermitian_stageTwoQuadMatrix L_IE κ H_AI
          (isHermitian_outerSelf f₀) ϕ).maxEigenvaluePosPart ≤
        c_B * r := by
      have h1 := maxEigenvaluePosPart_le_re_trace_of_posSemidef
        (posSemidef_stageTwoQuadMatrix hL_IE hκ H_AI (posSemidef_rankOneRecoveryMatrix F h_b) ϕ)
      have htr : (stageTwoQuadMatrix L_IE κ H_AI F_tilde ϕ).trace.re = c_B * r := by
        rw [hC_Ft, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, re_trace_outerSelf]
        dsimp [c_B]; ring
      exact h1.trans_eq htr
    have heig_F :
        c_B * α' ≤
          (isHermitian_stageTwoQuadMatrix L_IE κ H_AI hF.isHermitian ϕ).maxEigenvaluePosPart := by
      have hray := re_quadForm_le_maxEigenvaluePosPart_mul_norm_sq
        (isHermitian_stageTwoQuadMatrix L_IE κ H_AI hF.isHermitian ϕ) w_hat
      rw [hwhat_norm, mul_one, hwhat_CF_what, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hray
      exact hray
    have hCF_frob : c_B ^ 2 * α' ^ 2 ≤
        ∑ m₁ : Fin M, ∑ m₂ : Fin M, ‖stageTwoQuadMatrix L_IE κ H_AI F ϕ m₁ m₂‖ ^ 2 := by
      set C_F := stageTwoQuadMatrix L_IE κ H_AI F ϕ
      have hα0 : 0 ≤ c_B * α' := mul_nonneg hcB_pos.le (hr_pos.le.trans hrα')
      have h1 : c_B * α' ≤ ‖star w_hat ⬝ᵥ (C_F *ᵥ w_hat)‖ := by
        have hre : (star w_hat ⬝ᵥ (C_F *ᵥ w_hat)).re = c_B * α' := by
          rw [hwhat_CF_what, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
        rw [← hre]; exact Complex.re_le_norm _
      have h2 : ‖star w_hat ⬝ᵥ (C_F *ᵥ w_hat)‖ ^ 2 ≤ ∑ m₁ : Fin M, ‖(C_F *ᵥ w_hat) m₁‖ ^ 2 := by
        have hcs := norm_sq_star_dotProduct_le w_hat (C_F *ᵥ w_hat)
        rwa [hwhat_norm, one_mul] at hcs
      have h3 : ∀ m₁ : Fin M, ‖(C_F *ᵥ w_hat) m₁‖ ^ 2 ≤ ∑ m₂ : Fin M, ‖C_F m₁ m₂‖ ^ 2 := fun m₁ ↦ by
        have hrow : (C_F *ᵥ w_hat) m₁ = star (star (C_F m₁)) ⬝ᵥ w_hat := by
          simp [Matrix.mulVec, dotProduct]
        rw [hrow]
        have hcs := norm_sq_star_dotProduct_le (star (C_F m₁)) w_hat
        rw [hwhat_norm, mul_one] at hcs
        simpa only [Pi.star_apply, norm_star] using hcs
      calc c_B ^ 2 * α' ^ 2 = (c_B * α') ^ 2 := by ring
        _ ≤ ‖star w_hat ⬝ᵥ (C_F *ᵥ w_hat)‖ ^ 2 := pow_le_pow_left₀ hα0 h1 2
        _ ≤ ∑ m₁ : Fin M, ∑ m₂ : Fin M, ‖C_F m₁ m₂‖ ^ 2 :=
            h2.trans (Finset.sum_le_sum fun m₁ _ ↦ h3 m₁)
    have hcF_norm : c_B * γ' ^ 2 ≤
        ∑ m : Fin M, ‖stageTwoLinVector L_IE κ H_AI G_bar F ϕ m‖ ^ 2 := by
      have hdot : star w_hat ⬝ᵥ stageTwoLinVector L_IE κ H_AI G_bar F ϕ =
          (√c_B : ℂ) * (star y ⬝ᵥ (F *ᵥ v)) := by
        rw [hc_eq F, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        have hvec : star w_hat ᵥ* B = star (Bᴴ *ᵥ w_hat) := by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
        rw [hvec, hBh_what, star_smul, smul_dotProduct, RCLike.star_def, Complex.conj_ofReal,
          smul_eq_mul]
      have hcs := norm_sq_star_dotProduct_le w_hat (stageTwoLinVector L_IE κ H_AI G_bar F ϕ)
      rw [hwhat_norm, one_mul, hdot, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hcB_pos.le] at hcs
      exact hcs
    have hCFt_frob : (∑ m₁ : Fin M, ∑ m₂ : Fin M,
        ‖stageTwoQuadMatrix L_IE κ H_AI F_tilde ϕ m₁ m₂‖ ^ 2) = c_B ^ 2 * r ^ 2 := by
      rw [hC_Ft]
      simp only [Matrix.smul_apply, outerSelf_def, smul_eq_mul, norm_mul, norm_star,
        Complex.norm_real, Real.norm_of_nonneg hr_pos.le, mul_pow]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      dsimp [c_B]; ring
    have hcFt_norm : (∑ m : Fin M,
        ‖stageTwoLinVector L_IE κ H_AI G_bar F_tilde ϕ m‖ ^ 2) = c_B * r ^ 2 * β ^ 2 := by
      rw [hc_Ft]
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, mul_pow, ← Finset.mul_sum]
      dsimp [c_B, β]; ring
    have hcs_cond : r * β ≤ γ' ∨ (r * β - γ') ^ 2 ≤ (α' - r) * (V - r * β ^ 2) := by
      by_cases hle : r * β ≤ γ'
      · exact Or.inl hle
      · right
        have hgt : γ' < r * β := lt_of_not_ge hle
        have hD_psd := sub_rankOneRecoveryMatrix_posSemidef hF hpos
        have hcs := norm_sq_dotProduct_mulVec_le_posSemidef hD_psd y v
        have hyDv : star y ⬝ᵥ ((F - F_tilde) *ᵥ v) =
            star y ⬝ᵥ (F *ᵥ v) - (r : ℂ) * (star e ⬝ᵥ v) := by
          rw [Matrix.sub_mulVec, dotProduct_sub, hFt_eq, Matrix.smul_mulVec, houter_mul,
            dotProduct_smul, dotProduct_smul, hye, smul_eq_mul, smul_eq_mul, mul_one]
        have hyDy : (star y ⬝ᵥ ((F - F_tilde) *ᵥ y)).re = α' - r := by
          rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hyFt_y]
        have hvDv : (star v ⬝ᵥ ((F - F_tilde) *ᵥ v)).re = V - r * β ^ 2 := by
          rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hvFt_v]
        rw [hyDv, hyDy, hvDv] at hcs
        have htri : r * β - γ' ≤ ‖star y ⬝ᵥ (F *ᵥ v) - (r : ℂ) * (star e ⬝ᵥ v)‖ := by
          have h1 := norm_sub_norm_le ((r : ℂ) * (star e ⬝ᵥ v)) (star y ⬝ᵥ (F *ᵥ v))
          rw [norm_sub_rev, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le] at h1
          exact h1
        exact (pow_le_pow_left₀ (by linarith) htri 2).trans hcs
    have hscalar := bti_rankOne_scalar_ineq hϱ hcB_pos.le hr_pos.le hrα' (norm_nonneg _)
      (norm_nonneg _) hV_ge hcs_cond
    have hrad_F_ge : √(c_B ^ 2 * α' ^ 2 + 2 * c_B * γ' ^ 2) ≤
        √((∑ m₁, ∑ m₂, ‖stageTwoQuadMatrix L_IE κ H_AI F ϕ m₁ m₂‖ ^ 2) +
          2 * ∑ m, ‖stageTwoLinVector L_IE κ H_AI G_bar F ϕ m‖ ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hrad_Ft_eq : √((∑ m₁, ∑ m₂, ‖stageTwoQuadMatrix L_IE κ H_AI F_tilde ϕ m₁ m₂‖ ^ 2) +
          2 * ∑ m, ‖stageTwoLinVector L_IE κ H_AI G_bar F_tilde ϕ m‖ ^ 2) =
        √(c_B ^ 2 * r ^ 2 + 2 * c_B * r ^ 2 * β ^ 2) := by
      rw [hCFt_frob, hcFt_norm]; congr 1; ring
    change (stageTwoQuadMatrix L_IE κ H_AI F_tilde ϕ).trace.re +
        √(2 * ϱ) * √((∑ m₁, ∑ m₂, ‖stageTwoQuadMatrix L_IE κ H_AI F_tilde ϕ m₁ m₂‖ ^ 2) +
          2 * ∑ m, ‖stageTwoLinVector L_IE κ H_AI G_bar F_tilde ϕ m‖ ^ 2) +
        ϱ * (isHermitian_stageTwoQuadMatrix L_IE κ H_AI
          (isHermitian_outerSelf f₀) ϕ).maxEigenvaluePosPart -
        stageTwoConstTerm σ_sq R G_AB G_bar F_tilde Q ≤
      (stageTwoQuadMatrix L_IE κ H_AI F ϕ).trace.re +
        √(2 * ϱ) * √((∑ m₁, ∑ m₂, ‖stageTwoQuadMatrix L_IE κ H_AI F ϕ m₁ m₂‖ ^ 2) +
          2 * ∑ m, ‖stageTwoLinVector L_IE κ H_AI G_bar F ϕ m‖ ^ 2) +
        ϱ * (isHermitian_stageTwoQuadMatrix L_IE κ H_AI hF.isHermitian ϕ).maxEigenvaluePosPart -
        stageTwoConstTerm σ_sq R G_AB G_bar F Q
    rw [hrad_Ft_eq]
    have hmul_rad_F := mul_le_mul_of_nonneg_left hrad_F_ge (Real.sqrt_nonneg (2 * ϱ))
    have heig1 := mul_le_mul_of_nonneg_left heig_Ft hϱ
    have heig2 := mul_le_mul_of_nonneg_left heig_F hϱ
    linarith [hvFt_v]

/-- **Counterexample for the Misprinted `2 a_{AE}` (`4 ‖a_{AE}‖₂²`) SOC Constraint in Eq. (31b)**:
unlike the exact `2 ‖a_{AE}‖₂²` BTI-I formulation (`btiSlackFeasible_rankOneRecovery`), the printed
eq. (31b) SOC constraint with `4 ‖a_{AE}‖₂²` can be satisfied by a positive definite SDR matrix `F`
while NO slack pair `(ζ', υ')` satisfies it at `rankOneRecoveryMatrix F (G_ABᴴ *ᵥ ϕ)`. -/
theorem erratum_btiSlackConservative_rankOneRecovery :
    ∃ (σ_sq R δ p_out : ℝ) (G_AB G_bar : Matrix (Fin 1) (Fin 2) ℂ)
      (ϕ : Fin 1 → ℂ) (F : Matrix (Fin 2) (Fin 2) ℂ) (ζ υ : ℝ),
      0 < σ_sq ∧ 0 < R ∧ 0 < p_out ∧ p_out ≤ 1 ∧ (∀ m, ‖ϕ m‖ = 1) ∧
      F.PosSemidef ∧ 0 < (star (G_ABᴴ *ᵥ ϕ) ⬝ᵥ (F *ᵥ (G_ABᴴ *ᵥ ϕ))).re ∧
      0 ≤ υ ∧
      ((υ : ℂ) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) -
        btiQuadMatrix δ F (outerSelf ϕ)).PosSemidef ∧
      √((∑ p, ∑ q, ‖btiQuadMatrix δ F (outerSelf ϕ) p q‖ ^ 2) +
        4 * ∑ p, ‖btiLinVector δ G_bar F (outerSelf ϕ) p‖ ^ 2) ≤ ζ ∧
      (btiQuadMatrix δ F (outerSelf ϕ)).trace.re + √(2 * (-Real.log p_out)) * ζ +
        (-Real.log p_out) * υ - stageTwoConstTerm σ_sq R G_AB G_bar F (outerSelf ϕ) ≤ 0 ∧
      ¬ ∃ ζ' υ' : ℝ,
        0 ≤ υ' ∧
        ((υ' : ℂ) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) -
          btiQuadMatrix δ (rankOneRecoveryMatrix F (G_ABᴴ *ᵥ ϕ)) (outerSelf ϕ)).PosSemidef ∧
        √((∑ p, ∑ q,
            ‖btiQuadMatrix δ (rankOneRecoveryMatrix F (G_ABᴴ *ᵥ ϕ)) (outerSelf ϕ) p q‖ ^ 2) +
          4 * ∑ p, ‖btiLinVector δ G_bar (rankOneRecoveryMatrix F (G_ABᴴ *ᵥ ϕ))
            (outerSelf ϕ) p‖ ^ 2) ≤ ζ' ∧
        (btiQuadMatrix δ (rankOneRecoveryMatrix F (G_ABᴴ *ᵥ ϕ)) (outerSelf ϕ)).trace.re +
          √(2 * (-Real.log p_out)) * ζ' + (-Real.log p_out) * υ' -
          stageTwoConstTerm σ_sq R G_AB G_bar
            (rankOneRecoveryMatrix F (G_ABᴴ *ᵥ ϕ)) (outerSelf ϕ) ≤ 0 := by
  let σ_sq : ℝ := 1
  let R : ℝ := -Real.logb 2 (997 / 1002)
  let δ : ℝ := 1
  let p_out : ℝ := Real.exp (-8)
  let G_AB : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![(10 : ℂ), 0]]
  let G_bar : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of ![![(7 : ℂ), -2]]
  let ϕ : Fin 1 → ℂ := ![1]
  let Q : Matrix (Fin 1) (Fin 1) ℂ := outerSelf ϕ
  let F : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(5 : ℂ), 4], ![4, 5]]
  let ζ : ℝ := 2622 / 40
  let υ : ℝ := 9
  have hp0 : 0 < p_out := Real.exp_pos _
  have hp1 : p_out ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hlog_p : -Real.log p_out = 8 := by dsimp [p_out]; rw [Real.log_exp]; norm_num
  have hsqrt_2ϱ : √(2 * (-Real.log p_out)) = 4 := by
    rw [hlog_p, show (2 : ℝ) * 8 = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hR : 0 < R := neg_pos.mpr (Real.logb_neg one_lt_two (by norm_num) (by norm_num))
  have h2R : (2 : ℝ) ^ (-R) = 997 / 1002 := by
    dsimp [R]; rw [neg_neg, Real.rpow_logb zero_lt_two (by norm_num) (by norm_num)]
  have hhb : G_ABᴴ *ᵥ ϕ = ![(10 : ℂ), 0] := by
    ext n; fin_cases n <;> simp [G_AB, ϕ, Matrix.mulVec, dotProduct]
  have hpos : 0 < (star (G_ABᴴ *ᵥ ϕ) ⬝ᵥ (F *ᵥ (G_ABᴴ *ᵥ ϕ))).re := by
    rw [hhb]; simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hF_psd : F.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [F]
    · intro x
      have hq : star x ⬝ᵥ (F *ᵥ x) =
          ((9 / 2 : ℝ) : ℂ) * ((x 0 + x 1) * star (x 0 + x 1)) +
            ((1 / 2 : ℝ) : ℂ) * ((x 0 - x 1) * star (x 0 - x 1)) := by
        simp only [F, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply, RCLike.star_def,
          map_add, map_sub]
        push_cast; ring
      have h1 : (x 0 + x 1) * star (x 0 + x 1) = ((‖x 0 + x 1‖ ^ 2 : ℝ) : ℂ) := by
        change (x 0 + x 1) * starRingEnd ℂ (x 0 + x 1) = _; rw [Complex.mul_conj']; norm_cast
      have h2 : (x 0 - x 1) * star (x 0 - x 1) = ((‖x 0 - x 1‖ ^ 2 : ℝ) : ℂ) := by
        change (x 0 - x 1) * starRingEnd ℂ (x 0 - x 1) = _; rw [Complex.mul_conj']; norm_cast
      have hr_nonneg : (0 : ℝ) ≤ (9 / 2) * ‖x 0 + x 1‖ ^ 2 + (1 / 2) * ‖x 0 - x 1‖ ^ 2 := by
        positivity
      rw [hq, h1, h2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      exact Complex.nonneg_iff.mpr ⟨hr_nonneg, rfl⟩
  have hpsd_9 : ((υ : ℂ) • (1 : Matrix (Fin 2 × Fin 1) (Fin 2 × Fin 1) ℂ) -
      btiQuadMatrix δ F Q).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · ext ⟨i, r⟩ ⟨j, c⟩
      fin_cases r; fin_cases c; fin_cases i <;> fin_cases j <;>
        simp [υ, δ, F, Q, ϕ, btiQuadMatrix_def, outerSelf_def]
    · intro x
      have hq : star x ⬝ᵥ (((υ : ℂ) • 1 - btiQuadMatrix δ F Q) *ᵥ x) =
          (4 : ℂ) * ((x (0, 0) - x (1, 0)) * star (x (0, 0) - x (1, 0))) := by
        simp only [υ, δ, F, Q, ϕ, outerSelf_def, btiQuadMatrix_def, dotProduct, Matrix.mulVec,
          Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, Matrix.kronecker_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply,
          RCLike.star_def, map_sub]
        norm_num
        ring
      have h1 : (x (0, 0) - x (1, 0)) * star (x (0, 0) - x (1, 0)) =
          ((‖x (0, 0) - x (1, 0)‖ ^ 2 : ℝ) : ℂ) := by
        change (x (0, 0) - x (1, 0)) * starRingEnd ℂ (x (0, 0) - x (1, 0)) = _
        rw [Complex.mul_conj']; norm_cast
      have hr_nonneg : (0 : ℝ) ≤ 4 * ‖x (0, 0) - x (1, 0)‖ ^ 2 := by positivity
      rw [hq, h1, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul]
      exact Complex.nonneg_iff.mpr ⟨hr_nonneg, rfl⟩
  have hrad_F : (∑ p, ∑ q, ‖btiQuadMatrix δ F Q p q‖ ^ 2) +
      4 * ∑ p, ‖btiLinVector δ G_bar F Q p‖ ^ 2 = 4294 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, btiQuadMatrix_def,
      btiLinVector_def, Matrix.mulVec, dotProduct, Matrix.smul_apply,
      Matrix.kronecker_apply, Matrix.transpose_apply, colVec_apply, Q, ϕ, outerSelf_def, F, G_bar,
      δ, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    norm_num
  have hζ_F : √((∑ p, ∑ q, ‖btiQuadMatrix δ F Q p q‖ ^ 2) +
      4 * ∑ p, ‖btiLinVector δ G_bar F Q p‖ ^ 2) ≤ ζ := by
    rw [hrad_F, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ ζ)]
    exact Real.sqrt_le_sqrt (by dsimp [ζ]; norm_num)
  have htr_F : (btiQuadMatrix δ F Q).trace.re = 10 := by
    simp only [btiQuadMatrix_def, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
      Fin.sum_univ_one, Fin.sum_univ_two, Matrix.smul_apply, Matrix.kronecker_apply,
      Matrix.transpose_apply, δ, F, Q, ϕ, outerSelf_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    norm_num
  have hc1_F : stageTwoConstTerm σ_sq R G_AB G_bar F Q = 689 / 2 := by
    rw [stageTwoConstTerm_def, h2R, re_trace_mul_conjTranspose_outerSelf G_AB F ϕ,
      re_trace_mul_conjTranspose_outerSelf G_bar F ϕ, hhb]
    have hv_bar : G_barᴴ *ᵥ ϕ = ![(7 : ℂ), -2] := by
      ext n; fin_cases n <;> simp [G_bar, ϕ, Matrix.mulVec, dotProduct]
    rw [hv_bar]
    simp only [σ_sq, F, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply]
    norm_num
  have hlin_F : (btiQuadMatrix δ F Q).trace.re + √(2 * (-Real.log p_out)) * ζ +
      (-Real.log p_out) * υ - stageTwoConstTerm σ_sq R G_AB G_bar F Q ≤ 0 := by
    rw [htr_F, hsqrt_2ϱ, hlog_p, hc1_F]; dsimp [ζ, υ]; norm_num
  have hFt_mat : rankOneRecoveryMatrix F (G_ABᴴ *ᵥ ϕ) =
      Matrix.of ![![(5 : ℂ), 4], ![4, (16 / 5 : ℂ)]] := by
    rw [rankOneRecoveryMatrix_eq_inv_smul_outerSelf hpos, hhb]
    have hd : (star ![(10 : ℂ), 0] ⬝ᵥ (F *ᵥ ![(10 : ℂ), 0])).re = 500 := by
      simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    have hmul : F *ᵥ ![(10 : ℂ), 0] = ![(50 : ℂ), 40] := by
      ext i; fin_cases i <;> simp [F, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    rw [hd, hmul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [outerSelf_def] <;> norm_num
  refine ⟨σ_sq, R, δ, p_out, G_AB, G_bar, ϕ, F, ζ, υ, zero_lt_one, hR, hp0, hp1,
    fun m ↦ by fin_cases m; simp [ϕ], hF_psd, hpos, by dsimp [υ]; norm_num,
    hpsd_9, hζ_F, hlin_F, ?_⟩
  rintro ⟨ζ', υ', _, hpsd', hζ', hlin'⟩
  rw [hFt_mat] at hpsd' hζ' hlin'
  let Ft : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![(5 : ℂ), 4], ![4, (16 / 5 : ℂ)]]
  change ((υ' : ℂ) • 1 - btiQuadMatrix δ Ft Q).PosSemidef at hpsd'
  have hυ'_ge : 41 / 5 ≤ υ' := by
    let u : Fin 2 × Fin 1 → ℂ := fun p ↦ if p.1 = 0 then 5 else 4
    have hu := (Complex.nonneg_iff.mp (hpsd'.dotProduct_mulVec_nonneg u)).1
    have hval : (star u ⬝ᵥ (((υ' : ℂ) • 1 - btiQuadMatrix δ Ft Q) *ᵥ u)).re =
        41 * υ' - 1681 / 5 := by
      simp only [u, Ft, δ, Q, ϕ, outerSelf_def, btiQuadMatrix_def, dotProduct, Matrix.mulVec,
        Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.kronecker_apply, Matrix.transpose_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply]
      norm_num
      ring
    linarith
  have hrad_Ft : (∑ p, ∑ q, ‖btiQuadMatrix δ Ft Q p q‖ ^ 2) +
      4 * ∑ p, ‖btiLinVector δ G_bar Ft Q p‖ ^ 2 = 121237 / 25 := by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two, btiQuadMatrix_def,
      btiLinVector_def, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.kronecker_apply,
      Matrix.transpose_apply, colVec_apply, Q, ϕ, outerSelf_def, Ft, G_bar, δ, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    norm_num
  have hζ'_ge : 348 / 5 ≤ ζ' := by
    have h1 : (348 / 5 : ℝ) ≤ √(121237 / 25 : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 348 / 5)]
      exact Real.sqrt_le_sqrt (by norm_num)
    change √((∑ p, ∑ q, ‖btiQuadMatrix δ Ft Q p q‖ ^ 2) +
      4 * ∑ p, ‖btiLinVector δ G_bar Ft Q p‖ ^ 2) ≤ ζ' at hζ'
    rw [hrad_Ft] at hζ'
    exact h1.trans hζ'
  have htr_Ft : (btiQuadMatrix δ Ft Q).trace.re = 41 / 5 := by
    simp only [btiQuadMatrix_def, Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type,
      Fin.sum_univ_one, Fin.sum_univ_two, Matrix.smul_apply, Matrix.kronecker_apply,
      Matrix.transpose_apply, δ, Ft, Q, ϕ, outerSelf_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    norm_num
  have hc1_Ft : stageTwoConstTerm σ_sq R G_AB G_bar Ft Q = 3517 / 10 := by
    rw [stageTwoConstTerm_def, h2R, re_trace_mul_conjTranspose_outerSelf G_AB Ft ϕ,
      re_trace_mul_conjTranspose_outerSelf G_bar Ft ϕ, hhb]
    have hv_bar : G_barᴴ *ᵥ ϕ = ![(7 : ℂ), -2] := by
      ext n; fin_cases n <;> simp [G_bar, ϕ, Matrix.mulVec, dotProduct]
    rw [hv_bar]
    simp only [σ_sq, Ft, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.star_apply]
    norm_num
  change (btiQuadMatrix δ Ft Q).trace.re + √(2 * (-Real.log p_out)) * ζ' +
      (-Real.log p_out) * υ' - stageTwoConstTerm σ_sq R G_AB G_bar Ft Q ≤ 0 at hlin'
  rw [htr_Ft, hsqrt_2ϱ, hlog_p, hc1_Ft] at hlin'
  linarith

end PropositionSixExactness

end Papers.arxiv_2207_14575
