module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Brown, "Geometric ergodicity of
   Gibbs samplers for Bayesian error-in-variable regression", arXiv:2209.08301,
   https://arxiv.org/abs/2209.08301. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.DeinitializingErgodicity
public import Papers.arxiv_2209_08301.DriftCondition

import PaperLib.Optimization.Conic.SymmFrobenius
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.MinkowskiDeterminant
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Geometric Ergodicity of the General EIV Gibbs Sampler

Proves Theorem 1 (`\label{theorem:ge}`) of `arXiv:2209.08301`: the 3-variable deterministic scan
Gibbs sampler `gibbsKernel P` targeting the general EIV regression posterior `generalPosterior P`
is geometrically ergodic with respect to the quadratic drift function `driftV P`.

Specifically, using the Foster–Lyapunov drift bound `isHairerMattinglyDrift_gibbsKernel0` from
`Papers/arxiv_2209_08301/DriftCondition.lean`, we establish:
1. Small-set Doeblin minorization `IsSmallSetDoeblinMinorized (gibbsKernel0 P) C α ν` on every
   drift sublevel set `C = {x | driftV P x ≤ R}` (for every `R : ℝ`) by constructing an explicit
   positive-measure bounded product box `S_A × S_θβ × S_cov`.
2. Applying `ProbabilityTheory.deinitializing_geometric_ergodicity_of_comap_fst` yields
   `π`-integrability of `driftV P`, uniqueness of `generalPosterior P`, and geometric convergence
   in `(1 + M₀ * driftV)`-weighted total variation (`weightedTVDist`), total variation (`tvDist`),
   and measurable observables (`\eqref{eq:V_convergence}`).

## Main declarations

* `Papers.arxiv_2209_08301.isSmallSetDoeblinMinorized_gibbsKernel0`: small-set Doeblin
  minorization on `{x | driftV P x ≤ R}`.
* `Papers.arxiv_2209_08301.theorem_ge`: Theorem 1 (`\label{theorem:ge}`,
  `\eqref{eq:V_convergence}`).

## Source correspondence

`main.tex` (`arXiv:2209.08301`), Section 2
(`\label{section:gibbs_sampler}`), Theorem 1 (`\label{theorem:ge}`), equations
`\eqref{eq:V_convergence}` and minorization proof (`main.tex:314–374`).

## Formalization notes

Requires `(m : ℝ) - 1 < (n : ℝ) + P.a₀` (`main.tex:204` states `0 < a₀`), uses `Eᵀ * E + B₀`
(not `E * Eᵀ + B₀` as written in `main.tex:642, 649`), and uses the Wishart second-moment
coefficient `(n + a₀) * (n + a₀ + 2)` rather than `(n + a₀) * (n + a₀ + 1)` (`main.tex:654`);
see `Papers/arxiv_2209_08301/Errata.lean`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal Kronecker Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2209_08301

variable {m n p q : ℕ}

/-! ### 1. Symmetric-Ball, Matrix Norm, and Loewner Helpers -/

section SymmBall

private def symmUnitBall (m : ℕ) : Set (SymMat m) :=
  Metric.ball (⟨1, IsSelfAdjoint.one (Matrix (Fin m) (Fin m) ℝ)⟩ : SymMat m) (1 / 2)

private lemma measurableSet_symmUnitBall (m : ℕ) : MeasurableSet (symmUnitBall m) :=
  measurableSet_ball

private lemma symmUnitBall_measure_pos (m : ℕ) : 0 < symmetricLebesgue m (symmUnitBall m) :=
  Metric.measure_ball_pos (symmetricLebesgue m)
    (⟨1, IsSelfAdjoint.one (Matrix (Fin m) (Fin m) ℝ)⟩ : SymMat m) (by norm_num)

private lemma symmUnitBall_measure_lt_top (m : ℕ) : symmetricLebesgue m (symmUnitBall m) < ⊤ :=
  measure_ball_lt_top

private lemma symMat_ball_bounds (cov : SymMat m) (hcov : cov ∈ symmUnitBall m) :
    let M := (cov : Matrix (Fin m) (Fin m) ℝ)
    M.PosDef ∧
      (1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ M ∧
      M ≤ (3 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) ∧
      M⁻¹ ≤ (2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) ∧
      M.det ≤ (3 / 2 : ℝ) ^ m ∧
      (1 / 2 : ℝ) ^ m ≤ M.det := by
  classical
  intro M
  let oneSym : SymMat m := ⟨1, IsSelfAdjoint.one (Matrix (Fin m) (Fin m) ℝ)⟩
  have hdist : ‖cov - oneSym‖ < 1 / 2 := by
    simpa only [symmUnitBall, Metric.mem_ball, dist_eq_norm] using hcov
  have hnorm_sq : ∑ i : Fin m, ∑ j : Fin m,
      (M i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2 = ‖cov - oneSym‖ ^ 2 := by
    have hinn : ‖cov - oneSym‖ ^ 2 = ⟪cov - oneSym, cov - oneSym⟫_ℝ :=
      (real_inner_self_eq_norm_sq _).symm
    rw [hinn, selfAdjoint.inner_eq_trace_mul]
    set B : Matrix (Fin m) (Fin m) ℝ := ((cov - oneSym : SymMat m) : Matrix (Fin m) (Fin m) ℝ)
    have hB_eq : B = M - 1 := rfl
    have hB_sym : ∀ i j : Fin m, B j i = B i j := fun i j ↦
      selfAdjoint.coe_apply_comm (cov - oneSym) j i
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hB_sym i j, hB_eq, Matrix.sub_apply, sq]
  have hquad : ∀ v : Fin m → ℝ,
      |v ⬝ᵥ (M - 1) *ᵥ v| ≤ (1 / 2 : ℝ) * (v ⬝ᵥ v) := fun v ↦ by
    have hvv_nn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)
    have hsq : |v ⬝ᵥ (M - 1) *ᵥ v| ^ 2 ≤ ((1 / 2 : ℝ) * (v ⬝ᵥ v)) ^ 2 := by
      rw [sq_abs]
      calc (v ⬝ᵥ (M - 1) *ᵥ v) ^ 2
          = (∑ i : Fin m, v i * ((M - 1) *ᵥ v) i) ^ 2 := by rfl
        _ ≤ (∑ i : Fin m, (v i) ^ 2) * ∑ i : Fin m, (((M - 1) *ᵥ v) i) ^ 2 :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v _
        _ ≤ (v ⬝ᵥ v) * ∑ i : Fin m, (∑ j : Fin m, (M i j - (1 : Matrix _ _ ℝ) i j) ^ 2) *
              (v ⬝ᵥ v) := by
            have heq : ∑ i : Fin m, (v i) ^ 2 = v ⬝ᵥ v := by simp [dotProduct, sq]
            rw [heq]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hvv_nn
            simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply]
            calc (∑ j : Fin m, (M i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j) * v j) ^ 2
                ≤ (∑ j : Fin m, (M i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2) *
                    (∑ j : Fin m, (v j) ^ 2) :=
                  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ v
              _ = (∑ j : Fin m, (M i j - (1 : Matrix (Fin m) (Fin m) ℝ) i j) ^ 2) *
                    (v ⬝ᵥ v) := by simp [dotProduct, sq]
        _ = ‖cov - oneSym‖ ^ 2 * (v ⬝ᵥ v) ^ 2 := by
            rw [← Finset.sum_mul, hnorm_sq]
            ring
        _ ≤ (1 / 2 : ℝ) ^ 2 * (v ⬝ᵥ v) ^ 2 := by
            have hdn := norm_nonneg (cov - oneSym)
            have hd2 : ‖cov - oneSym‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
              pow_le_pow_left₀ hdn hdist.le 2
            exact mul_le_mul_of_nonneg_right hd2 (sq_nonneg _)
        _ = ((1 / 2 : ℝ) * (v ⬝ᵥ v)) ^ 2 := by ring
    exact (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp hsq
  have hM_herm : M.IsHermitian := selfAdjoint.isHermitian_coe cov
  have hM_posDef : M.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hM_herm fun v hv ↦ ?_
    have hvv : 0 < v ⬝ᵥ v := by
      by_contra hle
      push Not at hle
      have hsum : ∑ i : Fin m, v i * v i ≤ 0 := hle
      have h0 : ∀ i : Fin m, v i = 0 := fun i ↦ by
        have hsq : v i * v i ≤ 0 :=
          (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)).trans hsum
        exact mul_self_eq_zero.mp (le_antisymm hsq (mul_self_nonneg (v i)))
      exact hv (funext h0)
    have hq := (abs_le.mp (hquad v)).1
    have hsub : v ⬝ᵥ (M - 1) *ᵥ v = v ⬝ᵥ M *ᵥ v - v ⬝ᵥ v := by
      simp [Matrix.sub_mulVec, dotProduct_sub]
    simp only [star_trivial]
    linarith
  have hlo : (1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) ≤ M := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (hM_herm.sub (Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr rfl))) fun v ↦ ?_
    have hq := (abs_le.mp (hquad v)).1
    have hsub : star v ⬝ᵥ (M - (1 / 2 : ℝ) • 1) *ᵥ v =
        v ⬝ᵥ (M - 1) *ᵥ v + (1 / 2 : ℝ) * (v ⬝ᵥ v) := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
      ring
    rw [hsub]
    linarith
  have hhi : M ≤ (3 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      ((Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr rfl)).sub hM_herm) fun v ↦ ?_
    have hq := (abs_le.mp (hquad v)).2
    have hsub : star v ⬝ᵥ ((3 / 2 : ℝ) • 1 - M) *ᵥ v =
        (1 / 2 : ℝ) * (v ⬝ᵥ v) - v ⬝ᵥ (M - 1) *ᵥ v := by
      simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
      ring
    rw [hsub]
    linarith
  have hhalf_pd : ((1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  have hinv_le : M⁻¹ ≤ (2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) := by
    have h2eq : (2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) =
        ((1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ := by
      symm
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
      norm_num
    rw [h2eq]
    exact hhalf_pd.inv_le_inv hlo
  have hdet_hi : M.det ≤ (3 / 2 : ℝ) ^ m := by
    have hBA : ((3 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - M).PosSemidef := Matrix.le_iff.mp hhi
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [Matrix.det_isEmpty]
    · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
      have hmink := hM_posDef.posSemidef.det_rpow_add_det_rpow_le hBA
      rw [add_sub_cancel, Fintype.card_fin] at hmink
      have hBA_nn : 0 ≤ ((3 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ) - M).det ^ (m : ℝ)⁻¹ :=
        Real.rpow_nonneg hBA.det_nonneg _
      have hrpow : M.det ^ (m : ℝ)⁻¹ ≤
          ((3 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)).det ^ (m : ℝ)⁻¹ :=
        le_trans (le_add_of_nonneg_right hBA_nn) hmink
      have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hM_posDef.posSemidef.det_nonneg _) hrpow m
      have hB_psd : ((3 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef :=
        Matrix.PosSemidef.one.smul (by norm_num)
      have hexp : ∀ {x : ℝ}, 0 ≤ x → (x ^ (m : ℝ)⁻¹) ^ m = x := fun {x} hx ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm0),
          Real.rpow_one]
      rw [hexp hM_posDef.posSemidef.det_nonneg, hexp hB_psd.det_nonneg] at hpow
      simpa using hpow
  have hdet_lo : (1 / 2 : ℝ) ^ m ≤ M.det := by
    have hBA : (M - (1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := Matrix.le_iff.mp hlo
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [Matrix.det_isEmpty]
    · have : Nonempty (Fin m) := ⟨⟨0, Nat.pos_of_ne_zero hm0⟩⟩
      have hmink := hhalf_pd.posSemidef.det_rpow_add_det_rpow_le hBA
      rw [add_sub_cancel, Fintype.card_fin] at hmink
      have hBA_nn : 0 ≤ (M - (1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)).det ^ (m : ℝ)⁻¹ :=
        Real.rpow_nonneg hBA.det_nonneg _
      have hrpow : ((1 / 2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ)).det ^ (m : ℝ)⁻¹ ≤
          M.det ^ (m : ℝ)⁻¹ :=
        le_trans (le_add_of_nonneg_right hBA_nn) hmink
      have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hhalf_pd.posSemidef.det_nonneg _) hrpow m
      have hexp : ∀ {x : ℝ}, 0 ≤ x → (x ^ (m : ℝ)⁻¹) ^ m = x := fun {x} hx ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm0),
          Real.rpow_one]
      rw [hexp hhalf_pd.posSemidef.det_nonneg, hexp hM_posDef.posSemidef.det_nonneg] at hpow
      simpa using hpow
  exact ⟨hM_posDef, hlo, hhi, hinv_le, hdet_hi, hdet_lo⟩

end SymmBall

section Helpers

open scoped Matrix.Norms.L2Operator

private lemma norm_toEuclideanLin_le {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) :
    ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ :=
  A.l2_opNorm_mulVec x

private lemma inner_toEuclideanLin_nonneg_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ ι) :
    0 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  have h := hM.dotProduct_mulVec_nonneg v.ofLp
  have heq : ⟪v, M.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rwa [heq]

private lemma inner_toEuclideanLin_le_l2_opNorm_mul_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    ⟪v, M.toEuclideanLin v⟫_ℝ ≤ ‖M‖ * ‖v‖ ^ 2 := by
  calc ⟪v, M.toEuclideanLin v⟫_ℝ
      ≤ ‖v‖ * ‖M.toEuclideanLin v‖ := real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖M‖ * ‖v‖) := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_le M v) (norm_nonneg _)
    _ = ‖M‖ * ‖v‖ ^ 2 := by ring

private lemma norm_sq_le_l2_opNorm_mul_inner_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (v : EuclideanSpace ℝ ι) :
    ‖v‖ ^ 2 ≤ ‖M‖ * ⟪v, M⁻¹.toEuclideanLin v⟫_ℝ := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · have hv : v = 0 := Subsingleton.elim v 0
    simp [hv]
  · obtain ⟨i₀⟩ := hNe
    let e : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ (1 : ℝ)
    have he1 : ‖e‖ = 1 := by simp [e]
    have he0 : e ≠ 0 := fun h ↦ by simp [h] at he1
    have hM_pos : 0 < ‖M‖ := by
      have hin : 0 < ⟪e, M.toEuclideanLin e⟫_ℝ := by
        have heq : ⟪e, M.toEuclideanLin e⟫_ℝ = e.ofLp ⬝ᵥ M *ᵥ e.ofLp := by
          rw [PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, dotProduct]
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
        rw [heq]
        exact hM.dotProduct_mulVec_pos (fun h0 ↦ he0 (WithLp.ofLp_injective 2 h0))
      have hle := inner_toEuclideanLin_le_l2_opNorm_mul_norm_sq M e
      rw [he1, one_pow, mul_one] at hle
      linarith
    have hleM : M ≤ ‖M‖ • (1 : Matrix ι ι ℝ) :=
      Matrix.le_iff.mpr hM.posSemidef.l2_opNorm_smul_one_sub_posSemidef
    have hinv_le : (‖M‖ • (1 : Matrix ι ι ℝ))⁻¹ ≤ M⁻¹ := hM.inv_le_inv hleM
    have hsmul_inv : (‖M‖ • (1 : Matrix ι ι ℝ))⁻¹ = ‖M‖⁻¹ • (1 : Matrix ι ι ℝ) := by
      refine Matrix.inv_eq_right_inv ?_
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul,
        Matrix.one_mul]
    rw [hsmul_inv, Matrix.le_iff] at hinv_le
    have hv_in : 0 ≤ ⟪v, (M⁻¹ - ‖M‖⁻¹ • (1 : Matrix ι ι ℝ)).toEuclideanLin v⟫_ℝ :=
      inner_toEuclideanLin_nonneg_of_posSemidef hinv_le v
    have hlin : (M⁻¹ - ‖M‖⁻¹ • (1 : Matrix ι ι ℝ)).toEuclideanLin v =
        M⁻¹.toEuclideanLin v - ‖M‖⁻¹ • v := by
      ext i
      simp [Matrix.toLpLin_apply]
    rw [hlin, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hv_in
    have hmul : 0 ≤ ‖M‖ * (⟪v, M⁻¹.toEuclideanLin v⟫_ℝ - ‖M‖⁻¹ * ‖v‖ ^ 2) :=
      mul_nonneg hM_pos.le hv_in
    have hdiv : ‖M‖ * (‖M‖⁻¹ * ‖v‖ ^ 2) = ‖v‖ ^ 2 := by
      rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
    linarith

private lemma trace_le_trace_of_le {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℝ}
    (hab : A ≤ B) : A.trace ≤ B.trace := by
  have hnonneg : 0 ≤ (B - A).trace := (Matrix.le_iff.mp hab).trace_nonneg
  rw [Matrix.trace_sub] at hnonneg
  linarith

private lemma det_le_det_of_posSemidef_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hab : A ≤ B) :
    A.det ≤ B.det := by
  rcases isEmpty_or_nonempty ι with hEmpty | hNe
  · simp [Matrix.det_isEmpty]
  · have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hab
    have hmink := hA.det_rpow_add_det_rpow_le hBA
    rw [add_sub_cancel] at hmink
    have hBA_nn : 0 ≤ (B - A).det ^ (Fintype.card ι : ℝ)⁻¹ :=
      Real.rpow_nonneg hBA.det_nonneg _
    have hrpow : A.det ^ (Fintype.card ι : ℝ)⁻¹ ≤ B.det ^ (Fintype.card ι : ℝ)⁻¹ :=
      le_trans (le_add_of_nonneg_right hBA_nn) hmink
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hA.det_nonneg _) hrpow (Fintype.card ι)
    have hexp : ∀ {x : ℝ}, 0 ≤ x →
        (x ^ (Fintype.card ι : ℝ)⁻¹) ^ Fintype.card ι = x := fun {x} hx ↦ by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), Real.rpow_one]
    have hB_psd : B.PosSemidef := by
      simpa only [add_sub_cancel] using hA.add hBA
    rw [hexp hA.det_nonneg, hexp hB_psd.det_nonneg] at hpow
    exact hpow

private lemma l2_opNorm_le_sum_abs_sq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) (C : ℝ) (hC : 0 ≤ C) (hM : ∀ i j, |M i j| ≤ C) :
    ‖M‖ ≤ (Fintype.card α : ℝ) * (Fintype.card β : ℝ) * C := by
  rw [Matrix.l2_opNorm_def, ContinuousLinearMap.opNorm_le_iff (by positivity)]
  intro x
  change ‖M.toEuclideanLin x‖ ≤ (Fintype.card α : ℝ) * (Fintype.card β : ℝ) * C * ‖x‖
  have hsq : ‖M.toEuclideanLin x‖ ^ 2 ≤
      ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) * C * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    have hrow : ∀ i : α, (M.toEuclideanLin x i) ^ 2 ≤
        (Fintype.card β : ℝ) * C ^ 2 * ‖x‖ ^ 2 := fun i ↦ by
      have h1 : (M.toEuclideanLin x i) ^ 2 = (∑ j : β, M i j * x j) ^ 2 := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [h1]
      calc (∑ j : β, M i j * x j) ^ 2
          ≤ (∑ j : β, (M i j) ^ 2) * (∑ j : β, (x j) ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (M i) x
        _ ≤ (∑ _j : β, C ^ 2) * ‖x‖ ^ 2 := by
            rw [← EuclideanSpace.real_norm_sq_eq x]
            refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun j _ ↦ ?_) (sq_nonneg ‖x‖)
            exact sq_le_sq' (by linarith [(abs_le.mp (hM i j)).1])
              (by linarith [(abs_le.mp (hM i j)).2])
        _ = (Fintype.card β : ℝ) * C ^ 2 * ‖x‖ ^ 2 := by simp [mul_assoc]
    calc ∑ i : α, (M.toEuclideanLin x i) ^ 2
        ≤ ∑ _i : α, (Fintype.card β : ℝ) * C ^ 2 * ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hrow i
      _ = (Fintype.card α : ℝ) * (Fintype.card β : ℝ) * C ^ 2 * ‖x‖ ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) * C * ‖x‖) ^ 2 := by
          have hcard : ∀ N : ℕ, (N : ℝ) ≤ (N : ℝ) ^ 2 := fun N ↦ by
            rcases Nat.eq_zero_or_pos N with rfl | hN
            · simp
            · have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
              nlinarith
          have ha := hcard (Fintype.card α)
          have hb := hcard (Fintype.card β)
          have hab : (Fintype.card α : ℝ) * (Fintype.card β : ℝ) ≤
              (Fintype.card α : ℝ) ^ 2 * (Fintype.card β : ℝ) ^ 2 :=
            mul_le_mul ha hb (Nat.cast_nonneg _) (sq_nonneg _)
          have hlin : (Fintype.card α : ℝ) * (Fintype.card β : ℝ) * C ^ 2 * ‖x‖ ^ 2 =
              ((Fintype.card α : ℝ) * (Fintype.card β : ℝ)) * (C ^ 2 * ‖x‖ ^ 2) := by ring
          have hrhs : ((Fintype.card α : ℝ) * (Fintype.card β : ℝ) * C * ‖x‖) ^ 2 =
              ((Fintype.card α : ℝ) ^ 2 * (Fintype.card β : ℝ) ^ 2) * (C ^ 2 * ‖x‖ ^ 2) := by ring
          rw [hlin, hrhs]
          exact mul_le_mul_of_nonneg_right hab (mul_nonneg (sq_nonneg C) (sq_nonneg ‖x‖))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end Helpers

/-! ### 2. Small-Set Doeblin Minorization and Theorem 1 -/

section MinorizationAndMain

open scoped Matrix.Norms.L2Operator

/-- **Small-set Doeblin minorization** on every drift sublevel set `{x | driftV P x ≤ R}` for
the de-initialized Gibbs kernel `gibbsKernel0 P` (`main.tex:331–374`). -/
theorem isSmallSetDoeblinMinorized_gibbsKernel0 (P : GeneralEIVRegression m n p q)
    (hB₀ : P.B₀.PosDef) (hC₀ : P.C₀.PosDef) (hD : ∀ i, (P.D i).PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) (R : ℝ) :
    ∃ (α : ℝ) (ν : Measure (EIVSpace n p m q)),
      0 < α ∧ IsSmallSetDoeblinMinorized (gibbsKernel0 P) {x | driftV P x ≤ R} α ν := by
  classical
  let S_A : Set (Matrix (Fin n) (Fin p) ℝ) :=
    (Matrix.ofMeasurableEquiv (Fin n) (Fin p) ℝ) ''
      (Set.univ.pi fun i ↦ Set.univ.pi fun j ↦ Set.Icc (P.d i j - 1) (P.d i j + 1))
  let S_θβ : Set (EuclideanSpace ℝ (ThetaBetaIndex m q p)) := Metric.ball 0 1
  let S_cov : Set (SymMat m) := symmUnitBall m
  let S_all : Set (EIVSpace n p m q) := (S_A ×ˢ S_θβ) ×ˢ S_cov
  have hSA_meas : MeasurableSet S_A :=
    (Matrix.ofMeasurableEquiv (Fin n) (Fin p) ℝ).measurableSet_image.mpr
      (MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
  have hSθβ_meas : MeasurableSet S_θβ := measurableSet_ball
  have hScov_meas : MeasurableSet S_cov := measurableSet_symmUnitBall m
  have hSall_meas : MeasurableSet S_all := (hSA_meas.prod hSθβ_meas).prod hScov_meas
  have hvolA_pos : 0 < (volume : Measure (Matrix (Fin n) (Fin p) ℝ)) S_A := by
    rw [← (Matrix.volume_preserving_ofMeasurableEquiv (Fin n) (Fin p) ℝ).map_eq,
      Measure.map_apply (Matrix.ofMeasurableEquiv (Fin n) (Fin p) ℝ).measurable hSA_meas,
      MeasurableEquiv.preimage_image, volume_pi, Measure.pi_pi, pos_iff_ne_zero]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    rw [volume_pi, Measure.pi_pi]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    rw [Real.volume_Icc]
    simp
  have hvolA_top : (volume : Measure (Matrix (Fin n) (Fin p) ℝ)) S_A < ⊤ := by
    rw [← (Matrix.volume_preserving_ofMeasurableEquiv (Fin n) (Fin p) ℝ).map_eq,
      Measure.map_apply (Matrix.ofMeasurableEquiv (Fin n) (Fin p) ℝ).measurable hSA_meas,
      MeasurableEquiv.preimage_image, volume_pi, Measure.pi_pi]
    refine ENNReal.prod_lt_top fun i _ ↦ ?_
    rw [volume_pi, Measure.pi_pi]
    exact ENNReal.prod_lt_top fun j _ ↦ by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top
  have hvolθβ_pos : 0 < (volume : Measure (EuclideanSpace ℝ (ThetaBetaIndex m q p))) S_θβ :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hvolθβ_top : (volume : Measure (EuclideanSpace ℝ (ThetaBetaIndex m q p))) S_θβ < ⊤ :=
    measure_ball_lt_top
  have hvolcov_pos : 0 < symmetricLebesgue m S_cov := symmUnitBall_measure_pos m
  have hvolcov_top : symmetricLebesgue m S_cov < ⊤ := symmUnitBall_measure_lt_top m
  have hvol_all : generalRefMeasure m n p q S_all =
      (volume S_A * volume S_θβ) * symmetricLebesgue m S_cov := by
    rw [generalRefMeasure_def, Measure.prod_prod, Measure.prod_prod]
  have hvol_all_pos : 0 < generalRefMeasure m n p q S_all := by
    rw [hvol_all]
    exact ENNReal.mul_pos (ENNReal.mul_pos hvolA_pos.ne' hvolθβ_pos.ne').ne' hvolcov_pos.ne'
  have hvol_all_lt_top : generalRefMeasure m n p q S_all < ⊤ := by
    rw [hvol_all]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hvolA_top hvolθβ_top) hvolcov_top
  have hBA_bound : ∀ (x : EIVFirstCoord n p m q) (i : Fin n) (l : Fin p),
      driftV P x ≤ R → |x.1 i l| ≤ |P.d i l| + Real.sqrt (2 * R * ‖P.D i‖) := by
    intro x i l hx
    have hV_A_le : (1 / 2 : ℝ) * ⟪extractRow x.1 i - P.d i,
        (P.D i)⁻¹.toEuclideanLin (extractRow x.1 i - P.d i)⟫_ℝ ≤ R := by
      have hterm_nn : ∀ j : Fin n,
          0 ≤ ⟪extractRow x.1 j - P.d j,
            (P.D j)⁻¹.toEuclideanLin (extractRow x.1 j - P.d j)⟫_ℝ := fun j ↦
        inner_toEuclideanLin_nonneg_of_posSemidef (hD j).inv.posSemidef _
      have hsum_le : ⟪extractRow x.1 i - P.d i,
          (P.D i)⁻¹.toEuclideanLin (extractRow x.1 i - P.d i)⟫_ℝ ≤
          ∑ j : Fin n, ⟪extractRow x.1 j - P.d j,
            (P.D j)⁻¹.toEuclideanLin (extractRow x.1 j - P.d j)⟫_ℝ :=
        Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ i)
      have hVθβ_nn := driftVThetaBeta_nonneg P hC₀ x.2
      rw [driftV_def] at hx
      have hdVA : driftVThetaBeta P x.2 = (1 / 2 : ℝ) * ⟪x.2, P.C₀⁻¹.toEuclideanLin x.2⟫_ℝ :=
        driftVThetaBeta_def P x.2
      linarith
    have hnorm_sq : ‖extractRow x.1 i - P.d i‖ ^ 2 ≤ 2 * R * ‖P.D i‖ := by
      have h1 := norm_sq_le_l2_opNorm_mul_inner_inv (hD i) (extractRow x.1 i - P.d i)
      calc ‖extractRow x.1 i - P.d i‖ ^ 2
          ≤ ‖P.D i‖ * ⟪extractRow x.1 i - P.d i,
              (P.D i)⁻¹.toEuclideanLin (extractRow x.1 i - P.d i)⟫_ℝ := h1
        _ ≤ ‖P.D i‖ * (2 * R) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ = 2 * R * ‖P.D i‖ := by ring
    have hcoord : |x.1 i l - P.d i l| ≤ Real.sqrt (2 * R * ‖P.D i‖) := by
      have hsq : |x.1 i l - P.d i l| ≤ ‖extractRow x.1 i - P.d i‖ :=
        PiLp.norm_apply_le (extractRow x.1 i - P.d i) l
      have hrt : ‖extractRow x.1 i - P.d i‖ ≤ Real.sqrt (2 * R * ‖P.D i‖) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hnorm_sq
      exact hsq.trans hrt
    have htri : |x.1 i l| ≤ |x.1 i l - P.d i l| + |P.d i l| := by
      simpa using abs_add_le (x.1 i l - P.d i l) (P.d i l)
    linarith
  let C_A : ℝ := ∑ i : Fin n, ∑ l : Fin p, (|P.d i l| + Real.sqrt (2 * R * ‖P.D i‖)) + 1
  have hCA_pos : 0 < C_A := by positivity
  have hCA_bd : ∀ (x : EIVFirstCoord n p m q) (i : Fin n) (l : Fin p),
      driftV P x ≤ R → |x.1 i l| ≤ C_A := fun x i l hx ↦ by
    have h1 := hBA_bound x i l hx
    have hinner_sum : |P.d i l| + Real.sqrt (2 * R * ‖P.D i‖) ≤
        ∑ l' : Fin p, (|P.d i l'| + Real.sqrt (2 * R * ‖P.D i‖)) :=
      Finset.single_le_sum (f := fun l' : Fin p ↦ |P.d i l'| + Real.sqrt (2 * R * ‖P.D i‖))
        (fun (l' : Fin p) _ ↦ add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        (Finset.mem_univ l)
    have houter_sum : ∑ l' : Fin p, (|P.d i l'| + Real.sqrt (2 * R * ‖P.D i‖)) ≤
        ∑ i' : Fin n, ∑ l' : Fin p, (|P.d i' l'| + Real.sqrt (2 * R * ‖P.D i'‖)) :=
      Finset.single_le_sum
        (f := fun i' : Fin n ↦ ∑ l' : Fin p, (|P.d i' l'| + Real.sqrt (2 * R * ‖P.D i'‖)))
        (fun (i' : Fin n) _ ↦ Finset.sum_nonneg fun (l' : Fin p) _ ↦
          add_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
        (Finset.mem_univ i)
    linarith [hinner_sum.trans houter_sum]
  let C_θβ : ℝ := Real.sqrt (2 * R * ‖P.C₀‖)
  have hCθβ_nn : 0 ≤ C_θβ := Real.sqrt_nonneg _
  have hCθβ_bd : ∀ x : EIVFirstCoord n p m q, driftV P x ≤ R → ‖x.2‖ ≤ C_θβ := fun x hx ↦ by
    have hVθβ_le : driftVThetaBeta P x.2 ≤ R := by
      have hVA_nn := driftVA_nonneg P hD x.1
      rw [driftV_def] at hx
      rw [driftVThetaBeta_def]
      have hdVA : driftVA P x.1 = (1 / 2 : ℝ) * ∑ i : Fin n,
          ⟪extractRow x.1 i - P.d i, (P.D i)⁻¹.toEuclideanLin (extractRow x.1 i - P.d i)⟫_ℝ :=
        driftVA_def P x.1
      linarith
    have hnorm_sq : ‖x.2‖ ^ 2 ≤ 2 * R * ‖P.C₀‖ := by
      have h1 := norm_sq_le_l2_opNorm_mul_inner_inv hC₀ x.2
      rw [driftVThetaBeta_def] at hVθβ_le
      calc ‖x.2‖ ^ 2 ≤ ‖P.C₀‖ * ⟪x.2, P.C₀⁻¹.toEuclideanLin x.2⟫_ℝ := h1
        _ ≤ ‖P.C₀‖ * (2 * R) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
        _ = 2 * R * ‖P.C₀‖ := by ring
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hnorm_sq
  let M_R : ℝ := ∑ i : Fin n, ∑ k : Fin m,
    (|P.R i k| + (∑ j : Fin q, |P.M i j| + (p : ℝ) * C_A) * C_θβ) ^ 2
  have hMR_nn : 0 ≤ M_R := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  let S_hi : Matrix (Fin m) (Fin m) ℝ := P.B₀ + M_R • (1 : Matrix (Fin m) (Fin m) ℝ)
  have hShi : S_hi.PosDef := hB₀.add_posSemidef (Matrix.PosSemidef.one.smul hMR_nn)
  have hS_le_hi : ∀ x : EIVFirstCoord n p m q, driftV P x ≤ R → step1Scale P x ≤ S_hi := by
    intro x hx
    have hθβ_ent : ∀ u, |x.2 u| ≤ C_θβ := fun u ↦
      (PiLp.norm_apply_le x.2 u).trans (hCθβ_bd x hx)
    have hE_le : ∑ i : Fin n, ∑ k : Fin m, (generalResidual P x.1 x.2 i k) ^ 2 ≤ M_R := by
      refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      have habs : |generalResidual P x.1 x.2 i k| ≤
          |P.R i k| + (∑ j : Fin q, |P.M i j| + (p : ℝ) * C_A) * C_θβ := by
        rw [generalResidual_def]
        simp only [Matrix.sub_apply, Matrix.mul_apply]
        have hMsum : |∑ j : Fin q, P.M i j * extractTheta x.2 j k| ≤
            ∑ j : Fin q, |P.M i j| * C_θβ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul, extractTheta_apply]
          exact mul_le_mul_of_nonneg_left (hθβ_ent _) (abs_nonneg _)
        have hAsum : |∑ l : Fin p, x.1 i l * extractBeta x.2 l k| ≤
            ∑ _l : Fin p, C_A * C_θβ := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
          rw [abs_mul, extractBeta_apply]
          exact mul_le_mul (hCA_bd x i l hx) (hθβ_ent _) (abs_nonneg _) hCA_pos.le
        have hAsum' : ∑ _l : Fin p, C_A * C_θβ = (p : ℝ) * C_A * C_θβ := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
        have ht1 : |P.R i k - ∑ j : Fin q, P.M i j * extractTheta x.2 j k -
            ∑ l : Fin p, x.1 i l * extractBeta x.2 l k| ≤
            |P.R i k - ∑ j : Fin q, P.M i j * extractTheta x.2 j k| +
              |∑ l : Fin p, x.1 i l * extractBeta x.2 l k| := abs_sub _ _
        have ht2 : |P.R i k - ∑ j : Fin q, P.M i j * extractTheta x.2 j k| ≤
            |P.R i k| + |∑ j : Fin q, P.M i j * extractTheta x.2 j k| := abs_sub _ _
        rw [add_mul, Finset.sum_mul]
        linarith
      exact sq_le_sq' (abs_le.mp habs).1 (abs_le.mp habs).2
    rw [step1Scale_def]
    dsimp only [S_hi]
    rw [add_comm P.B₀ (M_R • (1 : Matrix (Fin m) (Fin m) ℝ))]
    refine add_le_add ?_ le_rfl
    rw [Matrix.le_iff]
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
    · refine Matrix.IsHermitian.sub
        (Matrix.isHermitian_one.smul (isSelfAdjoint_iff.mpr rfl)) ?_
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.posSemidef_conjTranspose_mul_self (generalResidual P x.1 x.2)).isHermitian
    · set E := generalResidual P x.1 x.2
      have h1 : v ⬝ᵥ (Eᵀ * E) *ᵥ v = ∑ i : Fin n, (∑ k : Fin m, E i k * v k) ^ 2 := by
        have hmul : (Eᵀ * E) *ᵥ v = Eᵀ *ᵥ (E *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
        rw [hmul, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        simp only [dotProduct, Matrix.mulVec, sq]
      have hcs : ∑ i : Fin n, (∑ k : Fin m, E i k * v k) ^ 2 ≤
          ∑ i : Fin n, (∑ k : Fin m, (E i k) ^ 2) * (∑ k : Fin m, (v k) ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (E i) v
      rw [← Finset.sum_mul] at hcs
      have hvv : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun k _ ↦ mul_self_nonneg (v k)
      have h2 : v ⬝ᵥ (Eᵀ * E) *ᵥ v ≤ M_R * (v ⬝ᵥ v) := by
        calc v ⬝ᵥ (Eᵀ * E) *ᵥ v
            ≤ (∑ i : Fin n, ∑ k : Fin m, (E i k) ^ 2) * (∑ k : Fin m, v k ^ 2) := h1 ▸ hcs
          _ = (∑ i : Fin n, ∑ k : Fin m, (E i k) ^ 2) * (v ⬝ᵥ v) := by
              congr 1; simp [dotProduct, sq]
          _ ≤ M_R * (v ⬝ᵥ v) := mul_le_mul_of_nonneg_right hE_le hvv
      have hsub : star v ⬝ᵥ (M_R • (1 : Matrix (Fin m) (Fin m) ℝ) - Eᵀ * E) *ᵥ v =
          M_R * (v ⬝ᵥ v) - v ⬝ᵥ (Eᵀ * E) *ᵥ v := by
        simp [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul]
      rw [hsub]
      linarith
  let ν_exp : ℝ := (n : ℝ) + P.a₀
  let c₁_iw : ℝ :=
    P.B₀.det ^ (ν_exp / 2) * ((3 / 2 : ℝ) ^ m) ^ (-((ν_exp + (m : ℝ) + 1) / 2)) *
      Real.exp (-S_hi.trace) /
      ((2 : ℝ) ^ (ν_exp * (m : ℝ) / 2) * multivariateGamma m (ν_exp / 2))
  have hc₁_pos : 0 < c₁_iw := by
    have hgm := multivariateGamma_pos (p := m) (a := ν_exp / 2) (by dsimp only [ν_exp]; linarith)
    have hB := hB₀.det_pos
    positivity
  have hc₁_iw_le : ∀ (x : EIVFirstCoord n p m q) (cov : SymMat m),
      driftV P x ≤ R → cov ∈ S_cov →
      c₁_iw ≤ inverseWishartPDFReal ν_exp (step1Scale P x) cov := by
    intro x cov hx hcov_mem
    obtain ⟨hcov_pd, _, _, hcov_inv, hdet_hi, _⟩ := symMat_ball_bounds cov hcov_mem
    rw [inverseWishartPDFReal_of_posDef _ _ hcov_pd]
    have hS_pos : (step1Scale P x).PosDef := posDef_step1Scale P hB₀ x
    have hdetS : P.B₀.det ^ (ν_exp / 2) ≤ (step1Scale P x).det ^ (ν_exp / 2) := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp [Matrix.det_isEmpty]
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm0
        have hν0 : 0 ≤ ν_exp / 2 := by dsimp only [ν_exp]; linarith
        have hB_le : P.B₀.det ≤ (step1Scale P x).det :=
          det_le_det_of_posSemidef_le hB₀.posSemidef (le_step1Scale P x)
        exact Real.rpow_le_rpow hB₀.det_pos.le hB_le hν0
    have hdet_cov : ((3 / 2 : ℝ) ^ m) ^ (-((ν_exp + (m : ℝ) + 1) / 2)) ≤
        (cov : Matrix (Fin m) (Fin m) ℝ).det ^ (-((ν_exp + (m : ℝ) + 1) / 2)) := by
      have hexp_neg : -((ν_exp + (m : ℝ) + 1) / 2) ≤ 0 := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        dsimp only [ν_exp]
        linarith
      exact Real.rpow_le_rpow_of_nonpos hcov_pd.det_pos hdet_hi hexp_neg
    have htr_iw : -S_hi.trace ≤
        -(step1Scale P x * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace / 2 := by
      have h1 : (step1Scale P x * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace ≤
          2 * S_hi.trace := by
        have htr_pos : (step1Scale P x * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace ≤
            (S_hi * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace := by
          have hsub := ((Matrix.le_iff.mp (hS_le_hi x hx)).trace_mul_nonneg
            hcov_pd.inv.posSemidef)
          rw [Matrix.sub_mul, Matrix.trace_sub] at hsub
          linarith
        have htr2 : (S_hi * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace ≤
            (S_hi * ((2 : ℝ) • (1 : Matrix (Fin m) (Fin m) ℝ))).trace := by
          rw [Matrix.trace_mul_comm S_hi, Matrix.trace_mul_comm S_hi]
          have hsub := ((Matrix.le_iff.mp hcov_inv).trace_mul_nonneg hShi.posSemidef)
          rw [Matrix.sub_mul, Matrix.trace_sub] at hsub
          linarith
        rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul] at htr2
        linarith
      linarith
    have hexp_iw : Real.exp (-S_hi.trace) ≤
        Real.exp (-(step1Scale P x * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace / 2) :=
      Real.exp_le_exp.mpr htr_iw
    have hden_pos : 0 < (2 : ℝ) ^ (ν_exp * (m : ℝ) / 2) * multivariateGamma m (ν_exp / 2) :=
      mul_pos (Real.rpow_pos_of_pos two_pos _)
        (multivariateGamma_pos (by dsimp only [ν_exp]; linarith))
    refine div_le_div_of_nonneg_right ?_ hden_pos.le
    have hB_nn := Real.rpow_nonneg hB₀.det_pos.le (ν_exp / 2)
    have hcov_nn : 0 ≤ ((3 / 2 : ℝ) ^ m) ^ (-((ν_exp + (m : ℝ) + 1) / 2)) :=
      Real.rpow_nonneg (by positivity) _
    have hSdet_nn : 0 ≤ (step1Scale P x).det ^ (ν_exp / 2) :=
      Real.rpow_nonneg hS_pos.det_pos.le _
    have hcovdet_nn : 0 ≤ (cov : Matrix (Fin m) (Fin m) ℝ).det ^ (-((ν_exp + (m : ℝ) + 1) / 2)) :=
      Real.rpow_nonneg hcov_pd.det_pos.le _
    exact mul_le_mul (mul_le_mul hdetS hdet_cov hcov_nn hSdet_nn) hexp_iw (Real.exp_nonneg _)
      (mul_nonneg hSdet_nn hcovdet_nn)
  have hcov_inv_ent : ∀ (cov : SymMat m) (i j : Fin m),
      cov ∈ S_cov → |(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ i j| ≤ 2 * (m : ℝ) := by
    intro cov i j hcov_mem
    obtain ⟨hcov_pd, _, _, hcov_inv, _, _⟩ := symMat_ball_bounds cov hcov_mem
    have htr : ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace ≤ 2 * (m : ℝ) := by
      have h1 := trace_le_trace_of_le hcov_inv
      simpa [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] using h1
    have hnorm : ‖(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ ≤ 2 * (m : ℝ) :=
      hcov_pd.inv.posSemidef.l2_opNorm_le_trace.trans htr
    exact (Matrix.norm_apply_le_l2_opNorm _ i j).trans hnorm
  let K_des : ℝ := max C_A (∑ i : Fin n, ∑ j : Fin q, |P.M i j| + 1)
  have hK_des_pos : 0 < K_des := by positivity
  let c_covInv : ℝ := 2 * (m : ℝ)
  let c_gram : ℝ := c_covInv * ((n : ℝ) * K_des ^ 2)
  let N_tb : ℕ := Fintype.card (ThetaBetaIndex m q p)
  let K_C₀_ent : ℝ := ‖P.C₀⁻¹‖ + 1
  let norm_step2Inv : ℝ := (N_tb : ℝ) * (N_tb : ℝ) * (c_gram + K_C₀_ent)
  have hnorm_step2Inv_nn : 0 ≤ norm_step2Inv := by positivity
  let K_R : ℝ := c_covInv * K_des * ∑ i : Fin n, ∑ k : Fin m, |P.R i k|
  let C_R_norm : ℝ := Real.sqrt (N_tb : ℝ) * K_R + ‖P.C₀⁻¹.toEuclideanLin P.c₀‖
  have hCR_nn : 0 ≤ C_R_norm := by positivity
  let Q₂_bd : ℝ := norm_step2Inv * (1 + P.C₀.trace * C_R_norm) ^ 2
  let c₂_gauss : ℝ :=
    (2 * π) ^ (-(N_tb : ℝ) / 2) * (P.C₀⁻¹.det) ^ ((1 : ℝ) / 2) * Real.exp (-Q₂_bd / 2)
  have hc₂_pos : 0 < c₂_gauss := by
    have hdet := hC₀.inv.det_pos
    positivity
  have hc₂_le : ∀ (x : EIVFirstCoord n p m q) (θβ' : EuclideanSpace ℝ (ThetaBetaIndex m q p))
      (cov : SymMat m),
      driftV P x ≤ R → θβ' ∈ S_θβ → cov ∈ S_cov →
      c₂_gauss ≤ multivariateGaussianPDFReal (step2Mean P x.1 cov) (step2Cov P x.1 cov) θβ' := by
    intro x θβ' cov hx hθβ_mem hcov_mem
    obtain ⟨hcov_pd, _, _, _, _, _⟩ := symMat_ball_bounds cov hcov_mem
    have hCn : (step2Cov P x.1 cov).PosDef := posDef_step2Cov P hC₀ x.1 hcov_pd
    have hCn_inv_pd : (step2Gram P x.1 cov + P.C₀⁻¹).PosDef :=
      hC₀.inv.posSemidef_add (posSemidef_step2Gram P x.1 hcov_pd)
    have hCn_inv_eq : (step2Cov P x.1 cov)⁻¹ = step2Gram P x.1 cov + P.C₀⁻¹ := by
      rw [step2Cov_def]
      exact Matrix.nonsing_inv_nonsing_inv _ hCn_inv_pd.det_pos.ne'.isUnit
    have hle_inv : P.C₀⁻¹ ≤ (step2Cov P x.1 cov)⁻¹ := by
      rw [hCn_inv_eq, Matrix.le_iff, add_sub_cancel_right]
      exact posSemidef_step2Gram P x.1 hcov_pd
    have hdet_ge :
        (P.C₀⁻¹.det) ^ ((1 : ℝ) / 2) ≤ (step2Cov P x.1 cov).det ^ (-(1 : ℝ) / 2) := by
      have hdet_mono : P.C₀⁻¹.det ≤ (step2Cov P x.1 cov)⁻¹.det :=
        det_le_det_of_posSemidef_le hC₀.inv.posSemidef hle_inv
      have hdet_inv : (step2Cov P x.1 cov)⁻¹.det = ((step2Cov P x.1 cov).det)⁻¹ := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      have hrpow_inv : (step2Cov P x.1 cov).det ^ (-(1 : ℝ) / 2) =
          ((step2Cov P x.1 cov)⁻¹.det) ^ ((1 : ℝ) / 2) := by
        rw [hdet_inv, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
          Real.rpow_neg hCn.det_pos.le, Real.inv_rpow hCn.det_pos.le]
      rw [hrpow_inv]
      exact Real.rpow_le_rpow hC₀.inv.det_pos.le hdet_mono (by norm_num)
    have hdes_ent : ∀ (i : Fin n) (s : Fin q ⊕ Fin p), |designMat P x.1 i s| ≤ K_des := by
      intro i s
      rw [designMat_def]
      rcases s with j | l
      · simp only [Matrix.fromCols_apply_inl]
        have hM_in : |P.M i j| ≤ ∑ j' : Fin q, |P.M i j'| :=
          Finset.single_le_sum (f := fun j' : Fin q ↦ |P.M i j'|)
            (fun (j' : Fin q) _ ↦ abs_nonneg _) (Finset.mem_univ j)
        have hM_out : ∑ j' : Fin q, |P.M i j'| ≤ ∑ i' : Fin n, ∑ j' : Fin q, |P.M i' j'| :=
          Finset.single_le_sum (f := fun i' : Fin n ↦ ∑ j' : Fin q, |P.M i' j'|)
            (fun (i' : Fin n) _ ↦ Finset.sum_nonneg fun (j' : Fin q) _ ↦ abs_nonneg _)
            (Finset.mem_univ i)
        exact ((hM_in.trans hM_out).trans (le_add_of_nonneg_right zero_le_one)).trans
          (le_max_right _ _)
      · simp only [Matrix.fromCols_apply_inr]
        exact (hCA_bd x i l hx).trans (le_max_left _ _)
    have hgram_ent : ∀ u v : ThetaBetaIndex m q p, |step2Gram P x.1 cov u v| ≤ c_gram := by
      intro u v
      rw [step2Gram_def]
      simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, Matrix.mul_apply,
        Matrix.transpose_apply, abs_mul]
      have h1 := hcov_inv_ent cov (vecStackEquiv m q p u).1 (vecStackEquiv m q p v).1 hcov_mem
      have h2 : |∑ i : Fin n, designMat P x.1 i (vecStackEquiv m q p u).2 *
          designMat P x.1 i (vecStackEquiv m q p v).2| ≤ (n : ℝ) * K_des ^ 2 := by
        calc |∑ i : Fin n, designMat P x.1 i (vecStackEquiv m q p u).2 *
              designMat P x.1 i (vecStackEquiv m q p v).2|
            ≤ ∑ i : Fin n, |designMat P x.1 i (vecStackEquiv m q p u).2 *
                designMat P x.1 i (vecStackEquiv m q p v).2| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin n, K_des ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [abs_mul, sq]
              exact mul_le_mul (hdes_ent i _) (hdes_ent i _) (abs_nonneg _) hK_des_pos.le
          _ = (n : ℝ) * K_des ^ 2 := by simp
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    have hC₀_ent : ∀ u v : ThetaBetaIndex m q p, |P.C₀⁻¹ u v| ≤ K_C₀_ent := fun u v ↦ by
      simpa only [Real.norm_eq_abs] using
        (Matrix.norm_apply_le_l2_opNorm P.C₀⁻¹ u v).trans (le_add_of_nonneg_right zero_le_one)
    have hstep2Inv_op : ‖(step2Cov P x.1 cov)⁻¹‖ ≤ norm_step2Inv := by
      rw [hCn_inv_eq]
      refine l2_opNorm_le_sum_abs_sq _ (c_gram + K_C₀_ent) (by positivity) fun u v ↦ ?_
      rw [Matrix.add_apply]
      exact (abs_add_le _ _).trans (add_le_add (hgram_ent u v) (hC₀_ent u v))
    have hstep2Cov_op : ‖step2Cov P x.1 cov‖ ≤ P.C₀.trace := by
      have hle_cov : step2Cov P x.1 cov ≤ P.C₀ := by
        have h2 := hC₀.inv.inv_le_inv hle_inv
        rw [Matrix.nonsing_inv_nonsing_inv P.C₀ hC₀.det_pos.ne'.isUnit,
          Matrix.nonsing_inv_nonsing_inv (step2Cov P x.1 cov) hCn.det_pos.ne'.isUnit] at h2
        exact h2
      exact hCn.posSemidef.l2_opNorm_le_trace.trans (trace_le_trace_of_le hle_cov)
    have hrhs_norm : ‖step2Rhs P x.1 cov‖ ≤ C_R_norm := by
      let w : EuclideanSpace ℝ (ThetaBetaIndex m q p) :=
        WithLp.toLp 2 ((((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ ⊗ₖ (designMat P x.1)ᵀ) *ᵥ
          P.R.vec) ∘ vecStackEquiv m q p)
      have hw_ent : ∀ u : ThetaBetaIndex m q p, |w u| ≤ K_R := fun u ↦ by
        simp only [w, Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
          Matrix.transpose_apply, Fintype.sum_prod_type]
        change |∑ k' : Fin m, ∑ i : Fin n,
          ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ (vecStackEquiv m q p u).1 k' *
            designMat P x.1 i (vecStackEquiv m q p u).2) * P.R i k'| ≤ K_R
        calc |∑ k' : Fin m, ∑ i : Fin n,
              ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ (vecStackEquiv m q p u).1 k' *
                designMat P x.1 i (vecStackEquiv m q p u).2) * P.R i k'|
            ≤ ∑ k' : Fin m, |∑ i : Fin n,
                ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ (vecStackEquiv m q p u).1 k' *
                  designMat P x.1 i (vecStackEquiv m q p u).2) * P.R i k'| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k' : Fin m, ∑ i : Fin n,
                |((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ (vecStackEquiv m q p u).1 k' *
                  designMat P x.1 i (vecStackEquiv m q p u).2) * P.R i k'| :=
              Finset.sum_le_sum fun k' _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k' : Fin m, ∑ i : Fin n, (c_covInv * K_des) * |P.R i k'| := by
              refine Finset.sum_le_sum fun k' _ ↦ Finset.sum_le_sum fun i _ ↦ ?_
              rw [abs_mul, abs_mul]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (hcov_inv_ent cov _ k' hcov_mem) (hdes_ent i _) (abs_nonneg _)
                  (by positivity))
                (abs_nonneg _)
          _ = K_R := by
              rw [Finset.sum_comm]
              simp_rw [← Finset.mul_sum]
              rfl
      have hw_norm : ‖w‖ ≤ Real.sqrt (N_tb : ℝ) * K_R := by
        have hw_sq : ‖w‖ ^ 2 ≤ (Real.sqrt (N_tb : ℝ) * K_R) ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          calc ∑ u : ThetaBetaIndex m q p, (w u) ^ 2
              ≤ ∑ _u : ThetaBetaIndex m q p, K_R ^ 2 := Finset.sum_le_sum fun u _ ↦
                sq_le_sq' (by linarith [(abs_le.mp (hw_ent u)).1])
                  (by linarith [(abs_le.mp (hw_ent u)).2])
            _ = (N_tb : ℝ) * K_R ^ 2 := by simp [N_tb]
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hw_sq
      rw [step2Rhs_def]
      exact (norm_add_le w (P.C₀⁻¹.toEuclideanLin P.c₀)).trans (add_le_add hw_norm le_rfl)
    have hmean_norm : ‖step2Mean P x.1 cov‖ ≤ P.C₀.trace * C_R_norm := by
      rw [step2Mean_def]
      exact (norm_toEuclideanLin_le (step2Cov P x.1 cov) (step2Rhs P x.1 cov)).trans
        (mul_le_mul hstep2Cov_op hrhs_norm (norm_nonneg _) hC₀.posSemidef.trace_nonneg)
    have hθβ_norm : ‖θβ'‖ < 1 := by
      simpa only [S_θβ, Metric.mem_ball, dist_zero_right] using hθβ_mem
    have hdiff_norm : ‖θβ' - step2Mean P x.1 cov‖ ≤ 1 + P.C₀.trace * C_R_norm :=
      (norm_sub_le θβ' (step2Mean P x.1 cov)).trans (add_le_add hθβ_norm.le hmean_norm)
    have hquad_bd : ⟪θβ' - step2Mean P x.1 cov,
        (step2Cov P x.1 cov)⁻¹.toEuclideanLin (θβ' - step2Mean P x.1 cov)⟫_ℝ ≤ Q₂_bd :=
      (inner_toEuclideanLin_le_l2_opNorm_mul_norm_sq _ _).trans
        (mul_le_mul hstep2Inv_op
          (pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2) (sq_nonneg _) hnorm_step2Inv_nn)
    rw [multivariateGaussianPDFReal_def]
    have hcard_tb : (Fintype.card (ThetaBetaIndex m q p) : ℝ) = (N_tb : ℝ) := rfl
    rw [hcard_tb]
    have hexp_ge : Real.exp (-Q₂_bd / 2) ≤
        Real.exp (-⟪θβ' - step2Mean P x.1 cov,
          (step2Cov P x.1 cov)⁻¹.toEuclideanLin (θβ' - step2Mean P x.1 cov)⟫_ℝ / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpi_nn : 0 ≤ (2 * π) ^ (-(N_tb : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    dsimp only [c₂_gauss]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdet_ge hpi_nn) hexp_ge (Real.exp_nonneg _)
      (mul_nonneg hpi_nn (Real.rpow_nonneg hCn.det_pos.le _))
  let norm_step3Inv : Fin n → ℝ := fun i ↦
    (p : ℝ) * (p : ℝ) * (2 * (m : ℝ) ^ 3 + ‖(P.D i)⁻¹‖)
  let B_res : Fin n → ℝ := fun i ↦ Real.sqrt (∑ k : Fin m,
    (|P.R i k| + ∑ j : Fin q, |P.M i j| + ∑ l : Fin p, |P.d i l|) ^ 2)
  let C_mean3 : Fin n → ℝ := fun i ↦
    (P.D i).trace * ((p : ℝ) * (m : ℝ)) * (2 * (m : ℝ)) * B_res i
  let c₃_gauss_i : Fin n → ℝ := fun i ↦
    (2 * π) ^ (-(p : ℝ) / 2) * ((P.D i)⁻¹.det) ^ ((1 : ℝ) / 2) *
      Real.exp (-(norm_step3Inv i * (Real.sqrt (p : ℝ) + C_mean3 i) ^ 2) / 2)
  let c₃_gauss : ℝ := ∏ i : Fin n, c₃_gauss_i i
  have hc₃_i_pos : ∀ i : Fin n, 0 < c₃_gauss_i i := fun i ↦ by
    have hdet := (hD i).inv.det_pos
    positivity
  have hc₃_pos : 0 < c₃_gauss := Finset.prod_pos fun i _ ↦ hc₃_i_pos i
  have hc₃_le : ∀ (A' : Matrix (Fin n) (Fin p) ℝ)
      (θβ' : EuclideanSpace ℝ (ThetaBetaIndex m q p)) (cov : SymMat m),
      A' ∈ S_A → θβ' ∈ S_θβ → cov ∈ S_cov →
      c₃_gauss ≤ ∏ i : Fin n,
        multivariateGaussianPDFReal (step3Mean P θβ' cov i)
          (step3Cov P θβ' cov i) (extractRow A' i) := by
    intro A' θβ' cov hA_mem hθβ_mem hcov_mem
    obtain ⟨hcov_pd, _, _, _, _, _⟩ := symMat_ball_bounds cov hcov_mem
    have hθβ_norm : ‖θβ'‖ < 1 := by
      simpa only [S_θβ, Metric.mem_ball, dist_zero_right] using hθβ_mem
    have hθβ_ent : ∀ u, |θβ' u| ≤ 1 := fun u ↦
      (PiLp.norm_apply_le θβ' u).trans hθβ_norm.le
    have hB_ent : ∀ l k, |extractBeta θβ' l k| ≤ 1 := fun l k ↦ by
      rw [extractBeta_apply]
      exact hθβ_ent _
    have hΘ_ent : ∀ j k, |extractTheta θβ' j k| ≤ 1 := fun j k ↦ by
      rw [extractTheta_apply]
      exact hθβ_ent _
    have hB_op : ‖extractBeta θβ'‖ ≤ (p : ℝ) * (m : ℝ) := by
      simpa only [Fintype.card_fin, mul_one] using
        l2_opNorm_le_sum_abs_sq (extractBeta θβ') 1 zero_le_one hB_ent
    have hcovInv_op : ‖(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ ≤ 2 * (m : ℝ) := by
      have htr : ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).trace ≤ 2 * (m : ℝ) := by
        simpa [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul] using
          trace_le_trace_of_le (symMat_ball_bounds cov hcov_mem).2.2.2.1
      exact hcov_pd.inv.posSemidef.l2_opNorm_le_trace.trans htr
    have hA_ent : ∀ i j, |A' i j - P.d i j| ≤ 1 := fun i j ↦ by
      rcases hA_mem with ⟨f, hf, hfeq⟩
      have hmem := hf i (Set.mem_univ i) j (Set.mem_univ j)
      have hAi : A' i j = f i j := by rw [← hfeq]; rfl
      rw [← hAi, Set.mem_Icc] at hmem
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    refine Finset.prod_le_prod₀ (fun i _ ↦ (hc₃_i_pos i).le) fun i _ ↦ ?_
    have hDni : (step3Cov P θβ' cov i).PosDef := posDef_step3Cov P hD θβ' hcov_pd i
    have hDni_inv_pd : (extractBeta θβ' * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
        (extractBeta θβ')ᵀ + (P.D i)⁻¹).PosDef := by
      have hq : (extractBeta θβ' * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
          (extractBeta θβ')ᵀ).PosSemidef := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
          hcov_pd.inv.posSemidef.mul_mul_conjTranspose_same (extractBeta θβ')
      exact (hD i).inv.posSemidef_add hq
    have hDni_inv_eq : (step3Cov P θβ' cov i)⁻¹ =
        extractBeta θβ' * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (extractBeta θβ')ᵀ +
          (P.D i)⁻¹ := by
      rw [step3Cov_def]
      exact Matrix.nonsing_inv_nonsing_inv _ hDni_inv_pd.det_pos.ne'.isUnit
    have hle_inv_i : (P.D i)⁻¹ ≤ (step3Cov P θβ' cov i)⁻¹ := by
      rw [hDni_inv_eq, Matrix.le_iff, add_sub_cancel_right]
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        hcov_pd.inv.posSemidef.mul_mul_conjTranspose_same (extractBeta θβ')
    have hdet_ge_i :
        ((P.D i)⁻¹.det) ^ ((1 : ℝ) / 2) ≤ (step3Cov P θβ' cov i).det ^ (-(1 : ℝ) / 2) := by
      have hdet_mono : (P.D i)⁻¹.det ≤ (step3Cov P θβ' cov i)⁻¹.det :=
        det_le_det_of_posSemidef_le (hD i).inv.posSemidef hle_inv_i
      have hdet_inv : (step3Cov P θβ' cov i)⁻¹.det = ((step3Cov P θβ' cov i).det)⁻¹ := by
        rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      have hrpow_inv : (step3Cov P θβ' cov i).det ^ (-(1 : ℝ) / 2) =
          ((step3Cov P θβ' cov i)⁻¹.det) ^ ((1 : ℝ) / 2) := by
        rw [hdet_inv, show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring,
          Real.rpow_neg hDni.det_pos.le, Real.inv_rpow hDni.det_pos.le]
      rw [hrpow_inv]
      exact Real.rpow_le_rpow (hD i).inv.det_pos.le hdet_mono (by norm_num)
    have hDni_op : ‖step3Cov P θβ' cov i‖ ≤ (P.D i).trace := by
      have hle_cov_i : step3Cov P θβ' cov i ≤ P.D i := by
        have h2 := (hD i).inv.inv_le_inv hle_inv_i
        rw [Matrix.nonsing_inv_nonsing_inv (P.D i) (hD i).det_pos.ne'.isUnit,
          Matrix.nonsing_inv_nonsing_inv (step3Cov P θβ' cov i) hDni.det_pos.ne'.isUnit] at h2
        exact h2
      exact hDni.posSemidef.l2_opNorm_le_trace.trans (trace_le_trace_of_le hle_cov_i)
    have hDniInv_op : ‖(step3Cov P θβ' cov i)⁻¹‖ ≤ norm_step3Inv i := by
      rw [hDni_inv_eq]
      refine le_trans (l2_opNorm_le_sum_abs_sq
          (extractBeta θβ' * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ * (extractBeta θβ')ᵀ +
            (P.D i)⁻¹)
          (2 * (m : ℝ) ^ 3 + ‖(P.D i)⁻¹‖) (by positivity) fun l₁ l₂ ↦ ?_)
        (by simp [norm_step3Inv])
      rw [Matrix.add_apply]
      have hBcovB : |(extractBeta θβ' * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ *
          (extractBeta θβ')ᵀ) l₁ l₂| ≤ 2 * (m : ℝ) ^ 3 := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
        calc |∑ k₂ : Fin m, (∑ k₁ : Fin m, extractBeta θβ' l₁ k₁ *
                (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ k₁ k₂) * extractBeta θβ' l₂ k₂|
            ≤ ∑ k₂ : Fin m, |(∑ k₁ : Fin m, extractBeta θβ' l₁ k₁ *
                (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ k₁ k₂) * extractBeta θβ' l₂ k₂| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ k₂ : Fin m, ∑ k₁ : Fin m,
                |(extractBeta θβ' l₁ k₁ * (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ k₁ k₂) *
                  extractBeta θβ' l₂ k₂| :=
              Finset.sum_le_sum fun k₂ _ ↦ by
                rw [abs_mul]
                refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _)
                  (abs_nonneg _)).trans_eq ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k₁ _ ↦ (abs_mul _ _).symm
          _ ≤ ∑ _k₂ : Fin m, ∑ _k₁ : Fin m, 2 * (m : ℝ) := by
              refine Finset.sum_le_sum fun k₂ _ ↦ Finset.sum_le_sum fun k₁ _ ↦ ?_
              rw [abs_mul, abs_mul]
              have h1 := hB_ent l₁ k₁
              have h2 := hcov_inv_ent cov k₁ k₂ hcov_mem
              have h3 := hB_ent l₂ k₂
              calc |extractBeta θβ' l₁ k₁| * |(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ k₁ k₂| *
                    |extractBeta θβ' l₂ k₂|
                  ≤ 1 * (2 * (m : ℝ)) * 1 := by gcongr
                _ = 2 * (m : ℝ) := by ring
          _ = 2 * (m : ℝ) ^ 3 := by
              simp [Finset.sum_const, nsmul_eq_mul]
              ring
      have hDi_ent : |(P.D i)⁻¹ l₁ l₂| ≤ ‖(P.D i)⁻¹‖ := by
        simpa only [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm (P.D i)⁻¹ l₁ l₂
      exact (abs_add_le _ _).trans (add_le_add hBcovB hDi_ent)
    have hres_norm : ‖WithLp.toLp 2 (generalResidual P (dMatrix P) θβ' i)‖ ≤ B_res i := by
      have hsq : ‖WithLp.toLp 2 (generalResidual P (dMatrix P) θβ' i)‖ ^ 2 ≤ B_res i ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        have habs : |generalResidual P (dMatrix P) θβ' i k| ≤
            |P.R i k| + ∑ j : Fin q, |P.M i j| + ∑ l : Fin p, |P.d i l| := by
          rw [generalResidual_def]
          simp only [Matrix.sub_apply, Matrix.mul_apply, dMatrix_apply]
          have hMsum :
              |∑ j : Fin q, P.M i j * extractTheta θβ' j k| ≤ ∑ j : Fin q, |P.M i j| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
            rw [abs_mul]
            simpa only [mul_one] using mul_le_mul_of_nonneg_left (hΘ_ent j k) (abs_nonneg _)
          have hAsum :
              |∑ l : Fin p, P.d i l * extractBeta θβ' l k| ≤ ∑ l : Fin p, |P.d i l| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
            rw [abs_mul]
            simpa only [mul_one] using mul_le_mul_of_nonneg_left (hB_ent l k) (abs_nonneg _)
          have ht1 : |P.R i k - ∑ j : Fin q, P.M i j * extractTheta θβ' j k -
              ∑ l : Fin p, P.d i l * extractBeta θβ' l k| ≤
              |P.R i k - ∑ j : Fin q, P.M i j * extractTheta θβ' j k| +
                |∑ l : Fin p, P.d i l * extractBeta θβ' l k| := abs_sub _ _
          have ht2 : |P.R i k - ∑ j : Fin q, P.M i j * extractTheta θβ' j k| ≤
              |P.R i k| + |∑ j : Fin q, P.M i j * extractTheta θβ' j k| := abs_sub _ _
          linarith
        exact sq_le_sq' (by linarith [(abs_le.mp habs).1]) (by linarith [(abs_le.mp habs).2])
      exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq
    have hmean3_norm : ‖step3Mean P θβ' cov i - P.d i‖ ≤ C_mean3 i := by
      rw [step3Mean_sub_d_eq P hD θβ' hcov_pd i]
      let r : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (generalResidual P (dMatrix P) θβ' i)
      have hlin12 : ((step3Cov P θβ' cov i * extractBeta θβ' *
          (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹).toEuclideanLin r) =
          (step3Cov P θβ' cov i).toEuclideanLin ((extractBeta θβ').toEuclideanLin
            ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹.toEuclideanLin r)) := by
        ext l
        simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hlin12]
      have h3 := norm_toEuclideanLin_le (cov : Matrix (Fin m) (Fin m) ℝ)⁻¹ r
      have h2 := norm_toEuclideanLin_le (extractBeta θβ')
        ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹.toEuclideanLin r)
      have h1 := norm_toEuclideanLin_le (step3Cov P θβ' cov i)
        ((extractBeta θβ').toEuclideanLin ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹.toEuclideanLin r))
      calc ‖(step3Cov P θβ' cov i).toEuclideanLin ((extractBeta θβ').toEuclideanLin
              ((cov : Matrix (Fin m) (Fin m) ℝ)⁻¹.toEuclideanLin r))‖
          ≤ ‖step3Cov P θβ' cov i‖ * (‖extractBeta θβ'‖ *
              (‖(cov : Matrix (Fin m) (Fin m) ℝ)⁻¹‖ * ‖r‖)) :=
            h1.trans (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3
              (norm_nonneg _))) (norm_nonneg _))
        _ ≤ (P.D i).trace * (((p : ℝ) * (m : ℝ)) * ((2 * (m : ℝ)) * B_res i)) := by
            gcongr
            exact (hD i).posSemidef.trace_nonneg
        _ = C_mean3 i := by dsimp only [C_mean3]; ring
    have hAd_norm : ‖extractRow A' i - P.d i‖ ≤ Real.sqrt (p : ℝ) := by
      have hsq : ‖extractRow A' i - P.d i‖ ^ 2 ≤ (Real.sqrt (p : ℝ)) ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq, Real.sq_sqrt (Nat.cast_nonneg _)]
        calc ∑ j : Fin p, (A' i j - P.d i j) ^ 2
            ≤ ∑ _j : Fin p, (1 : ℝ) ^ 2 := Finset.sum_le_sum fun j _ ↦
              sq_le_sq' (by linarith [(abs_le.mp (hA_ent i j)).1])
                (by linarith [(abs_le.mp (hA_ent i j)).2])
          _ = (p : ℝ) := by simp
      exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hsq
    have hdiff_norm : ‖extractRow A' i - step3Mean P θβ' cov i‖ ≤
        Real.sqrt (p : ℝ) + C_mean3 i := by
      have hsub : extractRow A' i - step3Mean P θβ' cov i =
          (extractRow A' i - P.d i) - (step3Mean P θβ' cov i - P.d i) := by abel
      rw [hsub]
      exact (norm_sub_le _ _).trans (add_le_add hAd_norm hmean3_norm)
    have hquad_bd : ⟪extractRow A' i - step3Mean P θβ' cov i,
        (step3Cov P θβ' cov i)⁻¹.toEuclideanLin (extractRow A' i - step3Mean P θβ' cov i)⟫_ℝ ≤
        norm_step3Inv i * (Real.sqrt (p : ℝ) + C_mean3 i) ^ 2 :=
      (inner_toEuclideanLin_le_l2_opNorm_mul_norm_sq _ _).trans
        (mul_le_mul hDniInv_op (pow_le_pow_left₀ (norm_nonneg _) hdiff_norm 2) (sq_nonneg _)
          (by dsimp only [norm_step3Inv]; positivity))
    rw [multivariateGaussianPDFReal_def, Fintype.card_fin]
    dsimp only
    have hexp_ge : Real.exp (-(norm_step3Inv i * (Real.sqrt (p : ℝ) + C_mean3 i) ^ 2) / 2) ≤
        Real.exp (-⟪extractRow A' i - step3Mean P θβ' cov i,
          (step3Cov P θβ' cov i)⁻¹.toEuclideanLin
            (extractRow A' i - step3Mean P θβ' cov i)⟫_ℝ / 2) :=
      Real.exp_le_exp.mpr (by linarith)
    have hpi_nn : 0 ≤ (2 * π) ^ (-(p : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
    dsimp only [c₃_gauss_i]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdet_ge_i hpi_nn) hexp_ge (Real.exp_nonneg _)
      (mul_nonneg hpi_nn (Real.rpow_nonneg hDni.det_pos.le _))
  let c_min : ℝ := c₁_iw * c₂_gauss * c₃_gauss
  have hc_min_pos : 0 < c_min := by positivity
  let Z_all : ℝ≥0∞ := generalRefMeasure m n p q S_all
  let α : ℝ := c_min * Z_all.toReal
  have hZ_pos : 0 < Z_all.toReal := ENNReal.toReal_pos hvol_all_pos.ne' hvol_all_lt_top.ne
  have hα_pos : 0 < α := mul_pos hc_min_pos hZ_pos
  let ν : Measure (EIVSpace n p m q) := Z_all⁻¹ • (generalRefMeasure m n p q).restrict S_all
  have hν_prob : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    dsimp only [ν]
    rw [_root_.smul_apply, smul_eq_mul, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.inv_mul_cancel hvol_all_pos.ne' hvol_all_lt_top.ne
  refine ⟨α, ν, hα_pos, isSmallSetDoeblinMinorized_iff.mpr ⟨hα_pos.le, hν_prob, ?_⟩⟩
  intro x hx B hB
  rw [gibbsKernel0_eq_withDensity P hB₀ hC₀ hD ha₀ x, withDensity_apply _ hB]
  have hpt : ∀ z ∈ S_all, ENNReal.ofReal c_min ≤ gibbsTransitionDensity P x z := fun z hz ↦ by
    rcases hz with ⟨⟨hA_mem, hθβ_mem⟩, hcov_mem⟩
    have h1 : ENNReal.ofReal c₁_iw ≤ inverseWishartPDF ((n : ℝ) + P.a₀) (step1Scale P x) z.2 := by
      rw [inverseWishartPDF_def]
      exact ENNReal.ofReal_le_ofReal (hc₁_iw_le x z.2 hx hcov_mem)
    have h2 : ENNReal.ofReal c₂_gauss ≤
        multivariateGaussianPDF (step2Mean P x.1 z.2) (step2Cov P x.1 z.2) z.1.2 := by
      rw [multivariateGaussianPDF_def]
      exact ENNReal.ofReal_le_ofReal (hc₂_le x z.1.2 z.2 hx hθβ_mem hcov_mem)
    have h3 : ENNReal.ofReal c₃_gauss ≤
        ∏ i : Fin n, multivariateGaussianPDF (step3Mean P z.1.2 z.2 i)
          (step3Cov P z.1.2 z.2 i) (extractRow z.1.1 i) := by
      have h3r := ENNReal.ofReal_le_ofReal (hc₃_le z.1.1 z.1.2 z.2 hA_mem hθβ_mem hcov_mem)
      rw [ENNReal.ofReal_prod_of_nonneg
        (fun i _ ↦ multivariateGaussianPDFReal_nonneg _ _ _)] at h3r
      simpa only [multivariateGaussianPDF_def] using h3r
    rw [gibbsTransitionDensity_def]
    calc ENNReal.ofReal c_min
        = ENNReal.ofReal c₃_gauss * ENNReal.ofReal c₂_gauss * ENNReal.ofReal c₁_iw := by
          rw [← ENNReal.ofReal_mul hc₃_pos.le,
            ← ENNReal.ofReal_mul (mul_nonneg hc₃_pos.le hc₂_pos.le)]
          congr 1
          ring
      _ ≤ _ := mul_le_mul (mul_le_mul h3 h2 zero_le zero_le) h1 zero_le zero_le
  have hα_eq : ENNReal.ofReal α = ENNReal.ofReal c_min * Z_all := by
    rw [show α = c_min * Z_all.toReal from rfl, ENNReal.ofReal_mul hc_min_pos.le,
      ENNReal.ofReal_toReal hvol_all_lt_top.ne]
  calc ENNReal.ofReal α * ν B
      = (ENNReal.ofReal c_min * Z_all) * (Z_all⁻¹ * generalRefMeasure m n p q (B ∩ S_all)) := by
        dsimp only [ν]
        rw [hα_eq, _root_.smul_apply, smul_eq_mul, Measure.restrict_apply hB]
    _ = ENNReal.ofReal c_min * ((Z_all * Z_all⁻¹) * generalRefMeasure m n p q (B ∩ S_all)) := by
        ring
    _ = ENNReal.ofReal c_min * generalRefMeasure m n p q (B ∩ S_all) := by
        rw [ENNReal.mul_inv_cancel hvol_all_pos.ne' hvol_all_lt_top.ne, one_mul]
    _ = ∫⁻ _ in B ∩ S_all, ENNReal.ofReal c_min ∂generalRefMeasure m n p q := by
        rw [setLIntegral_const]
    _ ≤ ∫⁻ z in B ∩ S_all, gibbsTransitionDensity P x z ∂generalRefMeasure m n p q :=
        setLIntegral_mono_ae' (hB.inter hSall_meas)
          (Eventually.of_forall fun z hz ↦ hpt z hz.2)
    _ ≤ ∫⁻ z in B, gibbsTransitionDensity P x z ∂generalRefMeasure m n p q :=
        lintegral_mono_set Set.inter_subset_left

/-- **Theorem 1 (`\label{theorem:ge}`, `\eqref{eq:V_convergence}`, `main.tex:314–327`)**:
under `P.B₀.PosDef`, `P.C₀.PosDef`, `∀ i, (P.D i).PosDef`, and `(m : ℝ) - 1 < (n : ℝ) + P.a₀`,
`driftV P` is integrable under the normalized posterior `generalPosterior P`,
`generalPosterior P` is the unique invariant probability measure of `gibbsKernel P`, and there
exist `ρ ∈ (0, 1)` and `M₀ ∈ (0, ∞)` such that for every initialization `((A, θβ), Σ)` and
every `t : ℕ`, `(gibbsKernel P ^ t) (x, cov)` converges to `generalPosterior P` exponentially in
`(1 + M₀ * driftV)`-weighted total variation (`weightedTVDist`), in total variation (`tvDist`), and
over all measurable observables `|φ| ≤ 1 + M₀ * driftV` with bound
`(2 + M₀ * driftV P x + M₀ * ∫ z, driftV P z.1 ∂(generalPosterior P)) * ρ ^ t`. -/
theorem theorem_ge (P : GeneralEIVRegression m n p q)
    (hB₀ : P.B₀.PosDef) (hC₀ : P.C₀.PosDef) (hD : ∀ i, (P.D i).PosDef)
    (ha₀ : (m : ℝ) - 1 < (n : ℝ) + P.a₀) :
    ∃ ρ M₀ : ℝ, 0 < ρ ∧ ρ < 1 ∧ 0 < M₀ ∧
      Integrable (fun z : EIVSpace n p m q ↦ driftV P z.1) (generalPosterior P) ∧
      ∫ z : EIVSpace n p m q, driftV P z.1 ∂(generalPosterior P) ≤ generalDriftBound P ∧
      (∀ (π' : Measure (EIVSpace n p m q)) [IsProbabilityMeasure π'],
        (gibbsKernel P).Invariant π' → π' = generalPosterior P) ∧
      ∀ (t : ℕ) (x : EIVFirstCoord n p m q) (cov : SymMat m),
        weightedTVDist (fun u : EIVSpace n p m q ↦ 1 + M₀ * driftV P u.1)
            (((gibbsKernel P) ^ t) (x, cov)) (generalPosterior P) ≤
          (2 + M₀ * driftV P x +
            M₀ * ∫ z, driftV P z.1 ∂(generalPosterior P)) * ρ ^ t ∧
        tvDist (((gibbsKernel P) ^ t) (x, cov)) (generalPosterior P) ≤
          (2 + M₀ * driftV P x +
            M₀ * ∫ z, driftV P z.1 ∂(generalPosterior P)) * ρ ^ t ∧
        ∀ (φ : EIVSpace n p m q → ℝ), Measurable φ →
          (∀ u, |φ u| ≤ 1 + M₀ * driftV P u.1) →
          Integrable φ (((gibbsKernel P) ^ t) (x, cov)) ∧
            Integrable φ (generalPosterior P) ∧
            |∫ u, φ u ∂(((gibbsKernel P) ^ t) (x, cov)) -
                ∫ v, φ v ∂(generalPosterior P)| ≤
              (2 + M₀ * driftV P x +
                M₀ * ∫ z, driftV P z.1 ∂(generalPosterior P)) * ρ ^ t := by
  have := isMarkovKernel_gibbsKernel0 P hB₀ ha₀
  have := isProbabilityMeasure_generalPosterior P hB₀ hC₀ hD ha₀
  let K : ℝ := generalDriftBound P
  have hK0 : 0 ≤ K := generalDriftBound_nonneg P hB₀ hC₀ ha₀
  let R : ℝ := 2 * K + 1
  have hR_gt : 2 * K / (1 - (0 : ℝ)) < R := by simp [R]
  obtain ⟨α, ν, hα0, hmin⟩ :=
    isSmallSetDoeblinMinorized_gibbsKernel0 P hB₀ hC₀ hD ha₀ R
  have hdrift := isHairerMattinglyDrift_gibbsKernel0 P hB₀ hC₀ hD ha₀
  have hpi : ((gibbsKernel0 P).comap Prod.fst measurable_fst).Invariant (generalPosterior P) := by
    rw [← gibbsKernel_def]
    exact invariant_gibbsKernel_generalPosterior P hB₀ hC₀ hD ha₀
  obtain ⟨hint, hbd, huniq, M₀, hM₀, ρ, ⟨hρ0, hρ1⟩, hconv⟩ :=
    deinitializing_geometric_ergodicity_of_comap_fst (P₀ := gibbsKernel0 P) (V₀ := driftV P)
      (γ := 0) (K := K) (R := R) (α := α) (ν := ν) le_rfl zero_lt_one hK0
      (measurable_driftV P) (driftV_nonneg P hC₀ hD)
      (fun x ↦ ⟨(hdrift x).1, by simpa only [zero_mul, zero_add] using (hdrift x).2⟩)
      hα0 hR_gt hmin hpi
  refine ⟨ρ, M₀, hρ0, hρ1, hM₀, hint, ?_, ?_, ?_⟩
  · simpa only [sub_zero, div_one] using hbd
  · intro π' _ hπ'
    rw [gibbsKernel_def] at hπ'
    exact huniq π' hπ'
  · intro t x cov
    simpa only [← gibbsKernel_def] using hconv t x cov

end MinorizationAndMain

end Papers.arxiv_2209_08301
