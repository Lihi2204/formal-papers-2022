module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gal Shalom, Eran Treister, Irad Yavneh,
   "pISTA: Preconditioned Iterative Soft Thresholding Algorithm for Graphical Lasso",
   arXiv:2205.10027, https://arxiv.org/abs/2205.10027, DOI: https://doi.org/10.1137/22m1496128.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_10027.StepSizeAndDescent

import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Global Convergence of the Exact pISTA Iteration

Formalizes the remainder of Section 5.3 (`\ref{sec:analysis_min}`, lines 647–671), the
linesearch conditions (`\ref{t_cond_pd}`, `\ref{t_cond_min}`, lines 322–328), and the main
convergence corollary (Section 5, lines 379–381) of Shalom, Treister, and Yavneh
(`arXiv:2205.10027` v2):

1. **Scaled direction estimate**: `inv_step_mul_pistaExactDir_norm_sq_le` bounds
   `‖(1 / t) • D_t^*‖_F^2` in terms of `‖M_A ⊙ D_t^*‖_F / t` over any positive Loewner box
   `loewnerBox β γ`, ensuring that vanishing step increments with `t_k ≥ t_min > 0` force
   `(1 / t_k) • D_{t_k}^{*(k)} → 0`.
2. **Cluster-point optimality** (Lemma 4.2, `ex_article.tex` lines 647–653):
   `eq_glassoMinimizer_of_tendsto_subseq_of_descent` and
   `eq_glassoMinimizer_of_tendsto_subseq_of_bounded_steps` prove that every cluster point of a
   bounded-box exact pISTA sequence with `t_k ≥ t_min > 0` equals `glassoMinimizer hS hα`.
3. **Full-sequence convergence on a compact Loewner box** (`\ref{lemma:BCD4.3}`, `ex_article.tex`
   lines 655–660): `tendsto_glassoMinimizer_of_mem_loewnerBox`.
4. **Sublevel compactness and linesearch invariance** (Lemma 2 of QUIC and `\ref{coro:compact}`,
   `ex_article.tex` lines 662–671): `exists_loewnerBox_of_glassoSublevel`,
   `IsValidPistaStepSize`, `pistaExactIter`, and `mem_glassoSublevel_and_loewnerBox_of_linesearch`.
5. **Main convergence corollary** (Section 5 Corollary, `ex_article.tex` lines 379–381):
   `exists_step_threshold_pistaExactIter_tendsto`,
   `exists_pistaExactSeq_from_gistaInit_tendsto`, and a concrete `Fin 2` non-vacuity witness
   `pistaConvergence_witness_finTwo`.

## Main declarations

- `Papers.arxiv_2205_10027.IsValidPistaStepSize`, `Papers.arxiv_2205_10027.pistaExactIter`.
- `Papers.arxiv_2205_10027.inv_step_mul_pistaExactDir_norm_sq_le`.
- `Papers.arxiv_2205_10027.eq_glassoMinimizer_of_tendsto_subseq_of_descent`,
  `Papers.arxiv_2205_10027.eq_glassoMinimizer_of_tendsto_subseq_of_bounded_steps`.
- `Papers.arxiv_2205_10027.tendsto_glassoMinimizer_of_mem_loewnerBox`.
- `Papers.arxiv_2205_10027.exists_loewnerBox_of_glassoSublevel`,
  `Papers.arxiv_2205_10027.mem_glassoSublevel_and_loewnerBox_of_linesearch`.
- `Papers.arxiv_2205_10027.exists_step_threshold_pistaExactIter_tendsto`,
  `Papers.arxiv_2205_10027.exists_pistaExactSeq_from_gistaInit_tendsto`,
  `Papers.arxiv_2205_10027.pistaConvergence_witness_finTwo`.

## Source correspondence

- `ex_article.tex`:
  - Section 4.3.2, Eqs. `\ref{t_cond_pd}`, `\ref{t_cond_min}` (lines 325–326):
    `IsValidPistaStepSize`.
  - Section 5.3, Lemma 4.2 (lines 647–653):
    `eq_glassoMinimizer_of_tendsto_subseq_of_descent`,
    `eq_glassoMinimizer_of_tendsto_subseq_of_bounded_steps`.
  - Section 5.3, `\ref{lemma:BCD4.3}` (lines 655–660):
    `tendsto_glassoMinimizer_of_mem_loewnerBox`.
  - Section 5.3, Lemma 2 of QUIC and `\ref{coro:compact}` (lines 662–671):
    `exists_loewnerBox_of_glassoSublevel`, `mem_glassoSublevel_and_loewnerBox_of_linesearch`.
  - Section 5, main convergence Corollary (lines 379–381):
    `exists_step_threshold_pistaExactIter_tendsto`,
    `exists_pistaExactSeq_from_gistaInit_tendsto`.

## Formalization notes

- `IsValidPistaStepSize` attaches the non-degeneracy guard `pistaExactDir S A α t ≠ 0 →` to
  strict objective decrease (`\ref{t_cond_min}`, line 326), since at a stationary fixed point
  `A = glassoMinimizer hS hα` (`pistaExactDir S A α t = 0` by `\ref{lemma:fixed}`) the step
  is zero and strict inequality `F(A) < F(A)` cannot hold.
- Standard Lean axioms only.
-/

public section

noncomputable section

open Filter Matrix Set Topology
open scoped InnerProductSpace Matrix MatrixOrder NNReal

namespace Papers.arxiv_2205_10027

/-! ### 1. Exact pISTA Iteration and Linesearch Conditions -/

section IterationDefs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Admissible exact pISTA linesearch step-size condition: `t > 0`, the updated matrix
`A + M_A ⊙ D_t^*` is positive definite, and whenever `D_t^* ≠ 0` the Graphical Lasso objective
strictly decreases. -/
def IsValidPistaStepSize (S : Matrix n n ℝ) (α : ℝ) (A : Matrix n n ℝ) (t : ℝ) : Prop :=
  0 < t ∧
    (A + freeMask S A α ⊙ pistaExactDir S A α t).PosDef ∧
    (pistaExactDir S A α t ≠ 0 →
      glassoObj S α (A + freeMask S A α ⊙ pistaExactDir S A α t) < glassoObj S α A)

/-- Unfolded definition of `IsValidPistaStepSize`. -/
theorem isValidPistaStepSize_def (S : Matrix n n ℝ) (α : ℝ) (A : Matrix n n ℝ) (t : ℝ) :
    IsValidPistaStepSize S α A t ↔
      0 < t ∧
        (A + freeMask S A α ⊙ pistaExactDir S A α t).PosDef ∧
        (pistaExactDir S A α t ≠ 0 →
          glassoObj S α (A + freeMask S A α ⊙ pistaExactDir S A α t) < glassoObj S α A) :=
  Iff.rfl

/-- A valid pISTA step size always produces nonincreasing objective value. -/
theorem glassoObj_le_of_isValidPistaStepSize {S : Matrix n n ℝ} {α : ℝ} {A : Matrix n n ℝ} {t : ℝ}
    (h : IsValidPistaStepSize S α A t) :
    glassoObj S α (A + freeMask S A α ⊙ pistaExactDir S A α t) ≤ glassoObj S α A := by
  by_cases h0 : pistaExactDir S A α t = 0
  · rw [h0, hadamard_zero, add_zero]
  · exact (h.2.2 h0).le

/-- Exact pISTA iterate sequence starting from `A₀` with step-size schedule `t : ℕ → ℝ`. -/
def pistaExactIter (S : Matrix n n ℝ) (α : ℝ) (A₀ : Matrix n n ℝ) (t : ℕ → ℝ) :
    ℕ → Matrix n n ℝ
  | 0 => A₀
  | k + 1 =>
      pistaExactIter S α A₀ t k +
        freeMask S (pistaExactIter S α A₀ t k) α ⊙
          pistaExactDir S (pistaExactIter S α A₀ t k) α (t k)

/-- Initial iterate of `pistaExactIter`. -/
@[simp]
theorem pistaExactIter_zero (S : Matrix n n ℝ) (α : ℝ) (A₀ : Matrix n n ℝ) (t : ℕ → ℝ) :
    pistaExactIter S α A₀ t 0 = A₀ := by rfl

/-- Step recurrence of `pistaExactIter`. -/
@[simp]
theorem pistaExactIter_succ (S : Matrix n n ℝ) (α : ℝ) (A₀ : Matrix n n ℝ) (t : ℕ → ℝ) (k : ℕ) :
    pistaExactIter S α A₀ t (k + 1) =
      pistaExactIter S α A₀ t k +
        freeMask S (pistaExactIter S α A₀ t k) α ⊙
          pistaExactDir S (pistaExactIter S α A₀ t k) α (t k) := by rfl

end IterationDefs

/-! ### 2. Continuity, Scaled Direction Bound, and Cluster-Point Optimality (Lemma 4.2) -/

section ClusterPointOptimality

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `glassoObj S α` is continuous on every positive Loewner box `loewnerBox β γ` (`0 < β`). -/
theorem continuousOn_glassoObj_loewnerBox (S : Matrix n n ℝ) (α : ℝ) {β γ : ℝ} (hβ : 0 < β) :
    ContinuousOn (glassoObj S α) (loewnerBox β γ : Set (Matrix n n ℝ)) := by
  have hlog : ContinuousOn (fun A : Matrix n n ℝ ↦ -Real.log A.det) (loewnerBox β γ) := by
    refine ContinuousOn.neg (Real.continuousOn_log.comp continuous_id.matrix_det.continuousOn ?_)
    intro A hA
    exact (posDef_of_mem_loewnerBox hβ hA).det_pos.ne'
  have htr : Continuous (fun A : Matrix n n ℝ ↦ (S * A).trace) :=
    (continuous_const.matrix_mul continuous_id).matrix_trace
  have hl1 : Continuous (fun A : Matrix n n ℝ ↦ α * A.entryL1Norm) :=
    continuous_const.mul continuous_entryL1Norm
  have heq : glassoObj S α =
      fun A : Matrix n n ℝ ↦ (-Real.log A.det + (S * A).trace) + α * A.entryL1Norm := by
    ext A; rw [glassoObj_def, glassoSmooth_def]
  rw [heq]
  exact (hlog.add htr.continuousOn).add hl1.continuousOn

private lemma frobenius_norm_inv_le_of_mem_loewnerBox {β γ : ℝ} (hβ : 0 < β)
    {A : Matrix n n ℝ} (hA : A ∈ loewnerBox β γ) :
    ‖A⁻¹‖ ≤ (Fintype.card n : ℝ) * β⁻¹ := by
  have hApd : A.PosDef := posDef_of_mem_loewnerBox hβ hA
  have h1 : ‖A⁻¹‖ ^ 2 ≤ ((Fintype.card n : ℝ) * β⁻¹) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    have hentry : ∀ i j : n, A⁻¹ i j * A⁻¹ i j ≤ β⁻¹ ^ 2 := fun i j ↦ by
      by_cases hn : Nonempty n
      · have hmin_ge : β ≤ hApd.isHermitian.minEigenvalue := by
          obtain ⟨i₀, hi₀⟩ := (hApd.isHermitian.isLeast_range_eigenvalues_minEigenvalue).1
          rw [← hi₀]
          let v := hApd.isHermitian.eigenvectorBasis i₀
          have hv_norm : ‖(v : EuclideanSpace ℝ n)‖ = 1 :=
            hApd.isHermitian.eigenvectorBasis.orthonormal.1 i₀
          have hpsd := (Matrix.le_iff.mp (mem_loewnerBox_iff.mp hA).1).re_dotProduct_nonneg
            (fun k ↦ v k)
          have hmul : A *ᵥ (fun k ↦ v k) = hApd.isHermitian.eigenvalues i₀ • (fun k ↦ v k) :=
            hApd.isHermitian.mulVec_eigenvectorBasis i₀
          have hv_dot : (fun k ↦ v k) ⬝ᵥ (fun k ↦ v k) = 1 := by
            have h1' : ‖(v : EuclideanSpace ℝ n)‖ ^ 2 = 1 := by rw [hv_norm, one_pow]
            rw [EuclideanSpace.norm_sq_eq] at h1'
            convert h1' using 1
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs, sq]
          have hdiff : (fun k ↦ v k) ⬝ᵥ ((A - β • (1 : Matrix n n ℝ)) *ᵥ (fun k ↦ v k)) =
              hApd.isHermitian.eigenvalues i₀ - β := by
            rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hmul,
              dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
              hv_dot, mul_one, mul_one]
          simp only [RCLike.re_to_real, star_trivial] at hpsd
          linarith
        have hAinv_op : @Norm.norm (Matrix n n ℝ)
            Matrix.instL2OpNormedAddCommGroup.toNorm A⁻¹ ≤ β⁻¹ := by
          let _ := Matrix.instL2OpNormedAddCommGroup (m := n) (n := n) (𝕜 := ℝ)
          rw [hApd.l2_opNorm_inv_eq_inv_minEigenvalue]
          exact inv_anti₀ hβ hmin_ge
        have habs : |A⁻¹ i j| ≤ β⁻¹ := by
          have hle : ‖A⁻¹ i j‖ ≤
              @Norm.norm (Matrix n n ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A⁻¹ := by
            let _ := Matrix.instL2OpNormedAddCommGroup (m := n) (n := n) (𝕜 := ℝ)
            exact Matrix.norm_apply_le_l2_opNorm A⁻¹ i j
          rw [Real.norm_eq_abs] at hle
          exact hle.trans hAinv_op
        have hsq := (sq_le_sq₀ (abs_nonneg _) (inv_pos.mpr hβ).le).mpr habs
        rwa [sq_abs, sq] at hsq
      · exact False.elim (hn ⟨i⟩)
    calc ∑ i : n, ∑ j : n, A⁻¹ i j * A⁻¹ i j
        ≤ ∑ _i : n, ∑ _j : n, β⁻¹ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = ((Fintype.card n : ℝ) * β⁻¹) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp h1

private lemma frobenius_norm_le_card_of_mem_subgradCube {G : Matrix n n ℝ} (hG : G ∈ subgradCube) :
    ‖G‖ ≤ (Fintype.card n : ℝ) := by
  have h1 : ‖G‖ ^ 2 ≤ (Fintype.card n : ℝ) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
    have hentry : ∀ i j : n, G i j * G i j ≤ 1 := fun i j ↦ by
      have habs : |G i j| ≤ 1 := abs_le.mpr (mem_subgradCube_iff.mp hG i j)
      have hsq := (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr habs
      rw [sq_abs, sq, one_pow] at hsq
      exact hsq
    calc ∑ i : n, ∑ j : n, G i j * G i j
        ≤ ∑ _i : n, ∑ _j : n, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j
      _ = (Fintype.card n : ℝ) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
          ring
  exact (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp h1

/-- **Scaled direction bound**: for `A ∈ loewnerBox β γ` (`0 < β ≤ γ`), `0 < α`, and `0 < t`,
the scaled exact pISTA direction `(1 / t) • D_t^*` satisfies
$$\left\|\frac{1}{t} D_t^*\right\|_F^2 \le \frac{\gamma^2}{t}
  \left(\|S\|_F + |n| \beta^{-1} + \alpha |n|\right) \|\mathcal{M}_A \odot D_t^*\|_F.$$
Thus whenever the masked increment `M_A ⊙ D_t^*` tends to `0` while `t ≥ t_min > 0`, the scaled
direction `(1 / t) • D_t^*` tends to `0` as well. -/
theorem inv_step_mul_pistaExactDir_norm_sq_le (S : Matrix n n ℝ) {α β γ t : ℝ} (hα : 0 < α)
    (hβ : 0 < β) (hβγ : β ≤ γ) (ht : 0 < t) {A : Matrix n n ℝ} (hA : A ∈ loewnerBox β γ) :
    ‖(1 / t) • pistaExactDir S A α t‖ ^ 2 ≤
      (γ ^ 2 / t) * (‖S‖ + (Fintype.card n : ℝ) * β⁻¹ + α * (Fintype.card n : ℝ)) *
        ‖freeMask S A α ⊙ pistaExactDir S A α t‖ := by
  have hγ : 0 < γ := lt_of_lt_of_le hβ hβγ
  have hApd : A.PosDef := posDef_of_mem_loewnerBox hβ hA
  have hunit := (Matrix.isUnit_iff_isUnit_det A).mp hApd.isUnit
  obtain ⟨hG, hres⟩ := pistaExactSubgrad_spec (S := S) hApd hα ht
  set D := pistaExactDir S A α t
  set G := pistaExactSubgrad S A α t
  have hcancel : ∀ X : Matrix n n ℝ, A⁻¹ * (A * X * A) * A⁻¹ = X := fun X ↦ by
    calc A⁻¹ * (A * X * A) * A⁻¹ = (A⁻¹ * A) * X * (A * A⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 * X * 1 := by rw [nonsing_inv_mul A hunit, mul_nonsing_inv A hunit]
      _ = X := by rw [one_mul, mul_one]
  have hinv_res : (1 / t) • (A⁻¹ * D * A⁻¹) +
      (glassoGrad S A + α • G) ⊙ freeMask S A α = 0 := by
    rw [pistaResidual_def] at hres
    have hm := congrArg (fun X ↦ A⁻¹ * X * A⁻¹) hres
    rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
      hcancel, hcancel] at hm
    rw [add_assoc, ← smul_hadamard, ← add_hadamard] at hm
    exact hm
  have hpair_zero : (1 / t) * ⟪D, A⁻¹ * D * A⁻¹⟫_ℝ +
      ⟪glassoGrad S A + α • G, freeMask S A α ⊙ D⟫_ℝ = 0 := by
    have h0 : ⟪D, (1 / t) • (A⁻¹ * D * A⁻¹) +
        (glassoGrad S A + α • G) ⊙ freeMask S A α⟫_ℝ = 0 := by
      rw [hinv_res, inner_zero_right]
    rw [frobenius_real_inner_eq_sum_mul, frobenius_real_inner_eq_sum_mul]
    rw [frobenius_real_inner_eq_sum_mul] at h0
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [← h0]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hadamard_apply]
    ring
  have hquad_le : (1 / t) * (γ⁻¹ ^ 2 * ‖D‖ ^ 2) ≤
      ‖glassoGrad S A + α • G‖ * ‖freeMask S A α ⊙ D‖ := by
    have hlow := (inner_inv_sandwich_bounds_of_mem_loewnerBox hβ hA D).1
    have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ 1 / t)
    have hcs : -⟪glassoGrad S A + α • G, freeMask S A α ⊙ D⟫_ℝ ≤
        ‖glassoGrad S A + α • G‖ * ‖freeMask S A α ⊙ D‖ := by
      have := abs_real_inner_le_norm (glassoGrad S A + α • G) (freeMask S A α ⊙ D)
      linarith [neg_abs_le ⟪glassoGrad S A + α • G, freeMask S A α ⊙ D⟫_ℝ]
    linarith
  have hgrad_bd : ‖glassoGrad S A + α • G‖ ≤
      ‖S‖ + (Fintype.card n : ℝ) * β⁻¹ + α * (Fintype.card n : ℝ) := by
    have hAinv_bd := frobenius_norm_inv_le_of_mem_loewnerBox hβ hA
    have hG_bd := frobenius_norm_le_card_of_mem_subgradCube (mem_subgradCube_of_mem_l1SubdiffSet hG)
    have h1 := norm_add_le (glassoGrad S A) (α • G)
    have h2 : ‖glassoGrad S A‖ ≤ ‖S‖ + ‖A⁻¹‖ := by rw [glassoGrad_def]; exact norm_sub_le S A⁻¹
    have h3 : ‖α • G‖ ≤ α * (Fintype.card n : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hα]
      exact mul_le_mul_of_nonneg_left hG_bd hα.le
    linarith
  have hstep1 : (1 / t) * (γ⁻¹ ^ 2 * ‖D‖ ^ 2) ≤
      (‖S‖ + (Fintype.card n : ℝ) * β⁻¹ + α * (Fintype.card n : ℝ)) * ‖freeMask S A α ⊙ D‖ :=
    hquad_le.trans (mul_le_mul_of_nonneg_right hgrad_bd (norm_nonneg _))
  have hstep2 := mul_le_mul_of_nonneg_left hstep1 (by positivity : (0 : ℝ) ≤ γ ^ 2 / t)
  have hlhs : (γ ^ 2 / t) * ((1 / t) * (γ⁻¹ ^ 2 * ‖D‖ ^ 2)) = ‖(1 / t) • D‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / t), mul_pow]
    have hγne : γ ≠ 0 := hγ.ne'
    have htne : t ≠ 0 := ht.ne'
    field_simp
  rw [hlhs] at hstep2
  linarith

private lemma tendsto_of_antitone_of_tendsto_subseq {u : ℕ → ℝ} {L : ℝ} (hanti : Antitone u)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hsub : Tendsto (u ∘ φ) atTop (𝓝 L)) :
    Tendsto u atTop (𝓝 L) := by
  have hge : ∀ k : ℕ, L ≤ u k := fun k ↦ by
    have hev : ∀ᶠ j in atTop, u (φ j) ≤ u k :=
      (hφ.tendsto_atTop.eventually_ge_atTop k).mono fun j hj ↦ hanti hj
    exact le_of_tendsto hsub hev
  rw [Metric.tendsto_atTop] at hsub ⊢
  intro ε hε
  obtain ⟨J, hJ⟩ := hsub ε hε
  refine ⟨φ J, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hge k))]
  have hle : u k ≤ u (φ J) := hanti hk
  have hJ' := hJ J le_rfl
  rw [Function.comp_apply, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hge (φ J)))] at hJ'
  linarith

private lemma abs_entry_le_frobenius (X : Matrix n n ℝ) (i j : n) : |X i j| ≤ ‖X‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq_abs, ← real_inner_self_eq_norm_sq, frobenius_real_inner_eq_sum_mul]
  have h1 : X i j * X i j ≤ ∑ l : n, X i l * X i l :=
    Finset.single_le_sum (fun l _ ↦ mul_self_nonneg (X i l)) (Finset.mem_univ j)
  have h2 : ∑ l : n, X i l * X i l ≤ ∑ k : n, ∑ l : n, X k l * X k l :=
    Finset.single_le_sum (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ mul_self_nonneg (X k l))
      (Finset.mem_univ i)
  rw [sq]
  exact h1.trans h2

omit [Fintype n] [DecidableEq n] in
private lemma tendsto_apply_of_tendsto {X : ℕ → Matrix n n ℝ} {Abar : Matrix n n ℝ}
    (hX : Tendsto X atTop (𝓝 Abar)) (i j : n) :
    Tendsto (fun m ↦ X m i j) atTop (𝓝 (Abar i j)) := by
  have hcont : Continuous (fun M : Matrix n n ℝ ↦ M i j) :=
    (continuous_apply j).comp (continuous_apply i)
  exact hcont.continuousAt.tendsto.comp hX

private lemma tendsto_norm_zero_iff_tendsto_zero {X : ℕ → Matrix n n ℝ} :
    Tendsto (fun m ↦ ‖X m‖) atTop (𝓝 0) ↔ Tendsto X atTop (𝓝 0) := by
  constructor
  · intro h
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    rw [Metric.tendsto_atTop] at h ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun m hm ↦ ?_⟩
    have h1 := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1
    rw [Real.dist_eq, Matrix.zero_apply, sub_zero]
    exact lt_of_le_of_lt (abs_entry_le_frobenius (X m) i j) h1
  · intro h
    have hcont : Continuous (fun M : Matrix n n ℝ ↦ ‖M‖) := by
      have hsq : Continuous (fun M : Matrix n n ℝ ↦ ∑ i : n, ∑ j : n, M i j ^ 2) := by
        have hcont_sum : ∀ (s : Finset n) (f : n → Matrix n n ℝ → ℝ),
            (∀ i ∈ s, Continuous (f i)) → Continuous (fun M ↦ ∑ i ∈ s, f i M) := by
          intro s
          refine Finset.induction_on s ?_ ?_
          · intro f _; simpa only [Finset.sum_empty] using continuous_const
          · intro a s' ha ih f hf
            simp_rw [Finset.sum_insert ha]
            exact (hf a (Finset.mem_insert_self a s')).add
              (ih f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        exact hcont_sum Finset.univ _ fun i _ ↦ hcont_sum Finset.univ _ fun j _ ↦
          (((continuous_apply j).comp (continuous_apply i))).pow 2
      have heq : (fun M : Matrix n n ℝ ↦ ‖M‖) =
          fun M : Matrix n n ℝ ↦ Real.sqrt (∑ i : n, ∑ j : n, M i j ^ 2) := by
        ext M
        rw [← Real.sqrt_sq (norm_nonneg M), ← real_inner_self_eq_norm_sq,
          frobenius_real_inner_eq_sum_mul]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (M i j)).symm
      rw [heq]
      exact Real.continuous_sqrt.comp hsq
    have hcomp : Tendsto ((fun M : Matrix n n ℝ ↦ ‖M‖) ∘ X) atTop (𝓝 ‖(0 : Matrix n n ℝ)‖) :=
      hcont.continuousAt.tendsto.comp h
    simpa only [Function.comp_def, norm_zero] using hcomp

omit [Fintype n] [DecidableEq n] in
private lemma tendsto_matrix_sub_iff {X : ℕ → Matrix n n ℝ} {Abar : Matrix n n ℝ} :
    Tendsto (fun m ↦ X m - Abar) atTop (𝓝 0) ↔ Tendsto X atTop (𝓝 Abar) := by
  constructor
  · intro h
    have hadd : Tendsto (fun m ↦ (X m - Abar) + Abar) atTop (𝓝 ((0 : Matrix n n ℝ) + Abar)) :=
      h.add tendsto_const_nhds
    simpa only [sub_add_cancel, zero_add] using hadd
  · intro h
    have hsub : Tendsto (fun m ↦ X m - Abar) atTop (𝓝 (Abar - Abar)) :=
      h.sub tendsto_const_nhds
    simpa only [sub_self] using hsub

private lemma tendsto_inv_of_tendsto_loewnerBox {β γ : ℝ} (hβ : 0 < β)
    {X : ℕ → Matrix n n ℝ} {Abar : Matrix n n ℝ}
    (hX_mem : ∀ m, X m ∈ loewnerBox β γ) (hAbar_mem : Abar ∈ loewnerBox β γ)
    (hX : Tendsto X atTop (𝓝 Abar)) :
    Tendsto (fun m ↦ (X m)⁻¹) atTop (𝓝 Abar⁻¹) := by
  have hsub_zero : Tendsto (fun m ↦ ‖X m - Abar‖) atTop (𝓝 0) :=
    tendsto_norm_zero_iff_tendsto_zero.mpr (tendsto_matrix_sub_iff.mpr hX)
  have hinv_zero : Tendsto (fun m ↦ ‖(X m)⁻¹ - Abar⁻¹‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun m ↦ norm_nonneg _) (fun m ↦ ?_)
      (by simpa only [mul_zero] using hsub_zero.const_mul (1 / β ^ 2))
    have hlip := lipschitz_glassoGrad_on_loewnerBox (0 : Matrix n n ℝ) hβ (hX_mem m) hAbar_mem
    have hgrad : glassoGrad (0 : Matrix n n ℝ) (X m) - glassoGrad 0 Abar =
        -((X m)⁻¹ - Abar⁻¹) := by
      rw [glassoGrad_def, glassoGrad_def]; abel
    rwa [hgrad, norm_neg] at hlip
  exact tendsto_matrix_sub_iff.mp (tendsto_norm_zero_iff_tendsto_zero.mp hinv_zero)

private lemma firstCountable_matrix {m : Type*} [Finite m] :
    FirstCountableTopology (Matrix m m ℝ) := by
  have _ : Countable m := Finite.to_countable
  change FirstCountableTopology (m → m → ℝ)
  infer_instance

/-- Cluster-point optimality under sufficient decrease: if an exact pISTA iterate sequence `A`
stays in `loewnerBox β γ` (`0 < β ≤ γ`), uses step sizes bounded below by `t_min > 0`, and
satisfies `L * ‖A k - A (k + 1)‖_F^2 ≤ F(A k) - F(A (k + 1))` with `L > 0`, then the limit `Abar`
of any convergent subsequence `A ∘ φ` equals `glassoMinimizer hS hα`. -/
theorem eq_glassoMinimizer_of_tendsto_subseq_of_descent {S : Matrix n n ℝ} (hS : S.PosSemidef)
    {α β γ L t_min : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβγ : β ≤ γ) (hL : 0 < L)
    (ht_min : 0 < t_min) {A : ℕ → Matrix n n ℝ} {t : ℕ → ℝ}
    (hA_box : ∀ k, A k ∈ loewnerBox β γ) (ht_ge : ∀ k, t_min ≤ t k)
    (hstep : ∀ k, A (k + 1) = A k + freeMask S (A k) α ⊙ pistaExactDir S (A k) α (t k))
    (hdesc : ∀ k, L * ‖A k - A (k + 1)‖ ^ 2 ≤ glassoObj S α (A k) - glassoObj S α (A (k + 1)))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {Abar : Matrix n n ℝ}
    (hlim : Tendsto (A ∘ φ) atTop (𝓝 Abar)) :
    Abar = glassoMinimizer hS hα := by
  have _ : FirstCountableTopology (Matrix n n ℝ) := firstCountable_matrix
  have hSsymm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  have hAbar_box : Abar ∈ loewnerBox β γ :=
    (isClosed_loewnerBox β γ).mem_of_tendsto hlim (Eventually.of_forall fun j ↦ hA_box (φ j))
  have hAbar_pd : Abar.PosDef := posDef_of_mem_loewnerBox hβ hAbar_box
  have hF_anti : Antitone (fun k ↦ glassoObj S α (A k)) := antitone_nat_of_succ_le fun k ↦ by
    have h1 := hdesc k
    have h2 : 0 ≤ L * ‖A k - A (k + 1)‖ ^ 2 := mul_nonneg hL.le (sq_nonneg _)
    linarith
  have hF_sub : Tendsto ((fun k ↦ glassoObj S α (A k)) ∘ φ) atTop (𝓝 (glassoObj S α Abar)) :=
    ((continuousOn_glassoObj_loewnerBox S α hβ).continuousWithinAt hAbar_box).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
        (Eventually.of_forall fun j ↦ hA_box (φ j)))
  have hF_all : Tendsto (fun k ↦ glassoObj S α (A k)) atTop (𝓝 (glassoObj S α Abar)) :=
    tendsto_of_antitone_of_tendsto_subseq hF_anti hφ hF_sub
  have hF_diff : Tendsto (fun j ↦ glassoObj S α (A (φ j)) - glassoObj S α (A (φ j + 1)))
      atTop (𝓝 0) := by
    have hsucc : Tendsto (fun j ↦ glassoObj S α (A (φ j + 1))) atTop (𝓝 (glassoObj S α Abar)) :=
      hF_all.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
    have hsub' : Tendsto (fun j ↦ glassoObj S α (A (φ j))) atTop (𝓝 (glassoObj S α Abar)) :=
      hF_sub
    simpa only [sub_self] using hsub'.sub hsucc
  have hinc_sq : Tendsto (fun j ↦ ‖A (φ j) - A (φ j + 1)‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun j ↦ sq_nonneg _) (fun j ↦ ?_)
      (by simpa only [mul_zero] using hF_diff.const_mul L⁻¹)
    have h1 := hdesc (φ j)
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hL).le
    rwa [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] at hmul
  have hinc : Tendsto (fun j ↦ ‖A (φ j) - A (φ j + 1)‖) atTop (𝓝 0) := by
    have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hinc_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hcomp
  have hmask_norm : Tendsto
      (fun j ↦ ‖freeMask S (A (φ j)) α ⊙ pistaExactDir S (A (φ j)) α (t (φ j))‖) atTop (𝓝 0) := by
    have heq : ∀ j, ‖freeMask S (A (φ j)) α ⊙ pistaExactDir S (A (φ j)) α (t (φ j))‖ =
        ‖A (φ j) - A (φ j + 1)‖ := fun j ↦ by
      rw [hstep (φ j), sub_add_cancel_left, norm_neg]
    simpa only [heq] using hinc
  let C_bd : ℝ := (γ ^ 2 / t_min) * (‖S‖ + (Fintype.card n : ℝ) * β⁻¹ + α * (Fintype.card n : ℝ))
  have hscaled_sq : Tendsto
      (fun j ↦ ‖(1 / t (φ j)) • pistaExactDir S (A (φ j)) α (t (φ j))‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun j ↦ sq_nonneg _) (fun j ↦ ?_)
      (by simpa only [mul_zero] using hmask_norm.const_mul C_bd)
    have ht_pos : 0 < t (φ j) := lt_of_lt_of_le ht_min (ht_ge (φ j))
    have h1 := inv_step_mul_pistaExactDir_norm_sq_le S hα hβ hβγ ht_pos (hA_box (φ j))
    have hfrac : γ ^ 2 / t (φ j) ≤ γ ^ 2 / t_min :=
      div_le_div_of_nonneg_left (sq_nonneg γ) ht_min (ht_ge (φ j))
    have hC_nonneg : 0 ≤ ‖S‖ + (Fintype.card n : ℝ) * β⁻¹ + α * (Fintype.card n : ℝ) := by
      positivity
    have hmul : (γ ^ 2 / t (φ j)) *
          (‖S‖ + (Fintype.card n : ℝ) * β⁻¹ + α * (Fintype.card n : ℝ)) ≤ C_bd :=
      mul_le_mul_of_nonneg_right hfrac hC_nonneg
    exact h1.trans (mul_le_mul_of_nonneg_right hmul (norm_nonneg _))
  have hscaled_norm : Tendsto
      (fun j ↦ ‖(1 / t (φ j)) • pistaExactDir S (A (φ j)) α (t (φ j))‖) atTop (𝓝 0) := by
    have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp hscaled_sq
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hcomp
  have hscaled_zero : Tendsto
      (fun j ↦ (1 / t (φ j)) • pistaExactDir S (A (φ j)) α (t (φ j))) atTop (𝓝 0) :=
    tendsto_norm_zero_iff_tendsto_zero.mp hscaled_norm
  let Gseq : ℕ → Matrix n n ℝ := fun j ↦ pistaExactSubgrad S (A (φ j)) α (t (φ j))
  have hG_mem : ∀ j, Gseq j ∈ subgradCube := fun j ↦ by
    have hpd := posDef_of_mem_loewnerBox hβ (hA_box (φ j))
    have ht_pos : 0 < t (φ j) := lt_of_lt_of_le ht_min (ht_ge (φ j))
    exact mem_subgradCube_of_mem_l1SubdiffSet (pistaExactSubgrad_spec (S := S) hpd hα ht_pos).1
  obtain ⟨Gbar, hGbar_mem, ψ, hψ, hG_lim⟩ :=
    isCompact_subgradCube.tendsto_subseq hG_mem
  have hA_sub : Tendsto (fun m ↦ A (φ (ψ m))) atTop (𝓝 Abar) := hlim.comp hψ.tendsto_atTop
  have hAinv_sub : Tendsto (fun m ↦ (A (φ (ψ m)))⁻¹) atTop (𝓝 Abar⁻¹) :=
    tendsto_inv_of_tendsto_loewnerBox hβ (fun m ↦ hA_box (φ (ψ m))) hAbar_box hA_sub
  have hg_sub : Tendsto (fun m ↦ glassoGrad S (A (φ (ψ m)))) atTop (𝓝 (glassoGrad S Abar)) := by
    have heq : (fun m ↦ glassoGrad S (A (φ (ψ m)))) = fun m ↦ S - (A (φ (ψ m)))⁻¹ := by
      ext m i j; rw [glassoGrad_def]
    rw [heq, glassoGrad_def]
    exact tendsto_const_nhds.sub hAinv_sub
  have hscaled_sub : Tendsto
      (fun m ↦ (1 / t (φ (ψ m))) • pistaExactDir S (A (φ (ψ m))) α (t (φ (ψ m))))
      atTop (𝓝 0) := hscaled_zero.comp hψ.tendsto_atTop
  have hAsucc_sub : Tendsto (fun m ↦ A (φ (ψ m) + 1)) atTop (𝓝 Abar) := by
    have hinc_sub : Tendsto (fun m ↦ A (φ (ψ m)) - A (φ (ψ m) + 1)) atTop (𝓝 0) :=
      tendsto_norm_zero_iff_tendsto_zero.mp (hinc.comp hψ.tendsto_atTop)
    have heq : (fun m ↦ A (φ (ψ m) + 1)) =
        fun m ↦ A (φ (ψ m)) - (A (φ (ψ m)) - A (φ (ψ m) + 1)) := by
      ext m i j; simp
    rw [heq]
    simpa only [sub_zero] using hA_sub.sub hinc_sub
  have hconj_zero : Tendsto (fun m ↦
      (A (φ (ψ m)))⁻¹ *
        ((1 / t (φ (ψ m))) • pistaExactDir S (A (φ (ψ m))) α (t (φ (ψ m)))) *
        (A (φ (ψ m)))⁻¹) atTop (𝓝 0) := by
    have hmul_cont : Continuous (fun p : (Matrix n n ℝ × Matrix n n ℝ) × Matrix n n ℝ ↦
        p.1.1 * p.1.2 * p.2) :=
      ((continuous_fst.comp continuous_fst).matrix_mul
        (continuous_snd.comp continuous_fst)).matrix_mul continuous_snd
    have hcomp := hmul_cont.continuousAt.tendsto.comp
      ((hAinv_sub.prodMk_nhds hscaled_sub).prodMk_nhds hAinv_sub)
    simpa only [Function.comp_def, Matrix.mul_zero, Matrix.zero_mul] using hcomp
  classical
  let GHat : Matrix n n ℝ := Matrix.of fun i j ↦
    if (i, j) ∈ freeSet S Abar α then Gbar i j else -(glassoGrad S Abar i j) / α
  have hGHat_sub : GHat ∈ l1SubdiffSet Abar 0 ∧ glassoGrad S Abar + α • GHat = 0 := by
    have hfree_eq : ∀ i j : n, (i, j) ∈ freeSet S Abar α →
        glassoGrad S Abar i j + α * Gbar i j = 0 := fun i j hmem ↦ by
      have hev_free : ∀ᶠ m in atTop, (i, j) ∈ freeSet S (A (φ (ψ m))) α := by
        rcases (mem_freeSet_iff.mp hmem) with hne | hgt
        · have hAij := tendsto_apply_of_tendsto hA_sub i j
          exact (hAij.eventually_ne hne).mono fun m hm ↦ mem_freeSet_iff.mpr (Or.inl hm)
        · have hgij := (tendsto_apply_of_tendsto hg_sub i j).abs
          exact (hgij.eventually (eventually_gt_nhds hgt)).mono fun m hm ↦
            mem_freeSet_iff.mpr (Or.inr hm)
      have hev_zero : ∀ᶠ m in atTop,
          ((A (φ (ψ m)))⁻¹ *
            ((1 / t (φ (ψ m))) • pistaExactDir S (A (φ (ψ m))) α (t (φ (ψ m)))) *
            (A (φ (ψ m)))⁻¹) i j +
            (glassoGrad S (A (φ (ψ m))) i j + α * Gseq (ψ m) i j) = 0 :=
        hev_free.mono fun m hm ↦ by
          set k := φ (ψ m)
          have hpd := posDef_of_mem_loewnerBox hβ (hA_box k)
          have ht_pos : 0 < t k := lt_of_lt_of_le ht_min (ht_ge k)
          have hunit := (Matrix.isUnit_iff_isUnit_det (A k)).mp hpd.isUnit
          have hres := (pistaExactSubgrad_spec (S := S) hpd hα ht_pos).2
          rw [pistaResidual_def] at hres
          have hmul := congrArg (fun X ↦ (A k)⁻¹ * X * (A k)⁻¹) hres
          have hcancel : ∀ X : Matrix n n ℝ, (A k)⁻¹ * (A k * X * A k) * (A k)⁻¹ = X := fun X ↦ by
            calc (A k)⁻¹ * (A k * X * A k) * (A k)⁻¹
                = ((A k)⁻¹ * A k) * X * (A k * (A k)⁻¹) := by simp only [Matrix.mul_assoc]
              _ = 1 * X * 1 := by rw [nonsing_inv_mul _ hunit, mul_nonsing_inv _ hunit]
              _ = X := by rw [one_mul, mul_one]
          rw [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_add,
            Matrix.add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
            hcancel, hcancel] at hmul
          have hij := congrFun (congrFun hmul i) j
          have hM1 : freeMask S (A k) α i j = 1 := freeMask_apply_of_mem hm
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hadamard_apply,
            Matrix.zero_apply, hM1, mul_one] at hij
          simpa only [Gseq, mul_smul_comm, smul_mul_assoc, Matrix.smul_apply, smul_eq_mul,
            add_assoc] using hij
      have hlim_sum : Tendsto (fun m ↦
          ((A (φ (ψ m)))⁻¹ *
            ((1 / t (φ (ψ m))) • pistaExactDir S (A (φ (ψ m))) α (t (φ (ψ m)))) *
            (A (φ (ψ m)))⁻¹) i j +
            (glassoGrad S (A (φ (ψ m))) i j + α * Gseq (ψ m) i j))
          atTop (𝓝 (0 + (glassoGrad S Abar i j + α * Gbar i j))) :=
        (tendsto_apply_of_tendsto hconj_zero i j).add
          ((tendsto_apply_of_tendsto hg_sub i j).add
            ((tendsto_apply_of_tendsto hG_lim i j).const_mul α))
      have hlim0 : Tendsto (fun m ↦
          ((A (φ (ψ m)))⁻¹ *
            ((1 / t (φ (ψ m))) • pistaExactDir S (A (φ (ψ m))) α (t (φ (ψ m)))) *
            (A (φ (ψ m)))⁻¹) i j +
            (glassoGrad S (A (φ (ψ m))) i j + α * Gseq (ψ m) i j))
          atTop (𝓝 0) := tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm)
      have huniq := tendsto_nhds_unique hlim_sum hlim0
      linarith
    refine ⟨?_, ?_⟩
    · rw [mem_l1SubdiffSet_iff]
      intro i j
      by_cases hmem : (i, j) ∈ freeSet S Abar α
      · have hGHat_ij : GHat i j = Gbar i j := by
          simp only [GHat, Matrix.of_apply, ite_eq_left_iff]
          exact fun h ↦ False.elim (h hmem)
        rw [hGHat_ij, Matrix.zero_apply, add_zero]
        refine ⟨fun hne ↦ ?_, fun _ ↦ mem_subgradCube_iff.mp hGbar_mem i j⟩
        rcases lt_or_gt_of_ne hne with hneg | hpos
        · have hev_neg : ∀ᶠ m in atTop, A (φ (ψ m) + 1) i j < 0 :=
            (tendsto_apply_of_tendsto hAsucc_sub i j).eventually (eventually_lt_nhds hneg)
          have hev_G : ∀ᶠ m in atTop, Gseq (ψ m) i j = -1 := hev_neg.mono fun m hm ↦ by
            set k := φ (ψ m)
            have hpd := posDef_of_mem_loewnerBox hβ (hA_box k)
            have ht_pos : 0 < t k := lt_of_lt_of_le ht_min (ht_ge k)
            have hspec := (pistaExactSubgrad_spec (S := S) hpd hα ht_pos).1
            have hne' : A k i j + (freeMask S (A k) α ⊙ pistaExactDir S (A k) α (t k)) i j ≠ 0 := by
              rw [← Matrix.add_apply, ← hstep k]; exact hm.ne
            have hlt' : A k i j + (freeMask S (A k) α ⊙ pistaExactDir S (A k) α (t k)) i j < 0 := by
              rw [← Matrix.add_apply, ← hstep k]; exact hm
            change pistaExactSubgrad S (A k) α (t k) i j = -1
            rw [((mem_l1SubdiffSet_iff.mp hspec) i j).1 hne', Real.sign_of_neg hlt']
          have hGbar_eq : Gbar i j = -1 :=
            tendsto_nhds_unique (tendsto_apply_of_tendsto hG_lim i j)
              (tendsto_const_nhds.congr' (hev_G.mono fun _ h ↦ h.symm))
          rw [hGbar_eq, Real.sign_of_neg hneg]
        · have hev_pos : ∀ᶠ m in atTop, 0 < A (φ (ψ m) + 1) i j :=
            (tendsto_apply_of_tendsto hAsucc_sub i j).eventually (eventually_gt_nhds hpos)
          have hev_G : ∀ᶠ m in atTop, Gseq (ψ m) i j = 1 := hev_pos.mono fun m hm ↦ by
            set k := φ (ψ m)
            have hpd := posDef_of_mem_loewnerBox hβ (hA_box k)
            have ht_pos : 0 < t k := lt_of_lt_of_le ht_min (ht_ge k)
            have hspec := (pistaExactSubgrad_spec (S := S) hpd hα ht_pos).1
            have hne' : A k i j + (freeMask S (A k) α ⊙ pistaExactDir S (A k) α (t k)) i j ≠ 0 := by
              rw [← Matrix.add_apply, ← hstep k]; exact hm.ne'
            have hgt' : 0 < A k i j + (freeMask S (A k) α ⊙ pistaExactDir S (A k) α (t k)) i j := by
              rw [← Matrix.add_apply, ← hstep k]; exact hm
            change pistaExactSubgrad S (A k) α (t k) i j = 1
            rw [((mem_l1SubdiffSet_iff.mp hspec) i j).1 hne', Real.sign_of_pos hgt']
          have hGbar_eq : Gbar i j = 1 :=
            tendsto_nhds_unique (tendsto_apply_of_tendsto hG_lim i j)
              (tendsto_const_nhds.congr' (hev_G.mono fun _ h ↦ h.symm))
          rw [hGbar_eq, Real.sign_of_pos hpos]
      · have hnot := hmem
        rw [mem_freeSet_iff, not_or, not_not, not_lt] at hnot
        have hGHat_ij : GHat i j = -(glassoGrad S Abar i j) / α := by
          simp only [GHat, Matrix.of_apply, ite_eq_right_iff]
          exact fun h ↦ False.elim (hmem h)
        rw [hGHat_ij, Matrix.zero_apply, add_zero]
        refine ⟨fun hne ↦ absurd hnot.1 hne, fun _ ↦ ?_⟩
        rw [Set.mem_Icc, ← abs_le, abs_div, abs_neg, abs_of_pos hα]
        exact (div_le_one hα).mpr hnot.2
    · ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, GHat,
        Matrix.of_apply]
      split_ifs with hmem
      · exact hfree_eq i j hmem
      · field_simp [hα.ne']; ring
  have hmin : IsMinOn (glassoObj S α) {X : Matrix n n ℝ | X.PosDef} Abar :=
    (isMinOn_glassoObj_iff_exists_l1Subdiff hSsymm hAbar_pd hα).mpr ⟨GHat, hGHat_sub⟩
  exact eq_glassoMinimizer_of_isMinOn hS hα hAbar_pd hmin

/-- Cluster-point optimality for bounded step sizes: when `t_min ≤ t k ≤ t_max < (β / γ) ^ 2`
and `A k ∈ loewnerBox β γ` for all `k`, sufficient decrease holds uniformly and every convergent
subsequence limit equals `glassoMinimizer hS hα`. -/
theorem eq_glassoMinimizer_of_tendsto_subseq_of_bounded_steps {S : Matrix n n ℝ} (hS : S.PosSemidef)
    {α β γ t_min t_max : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβγ : β ≤ γ) (ht_min : 0 < t_min)
    (ht_max : t_max < (β / γ) ^ 2) {A : ℕ → Matrix n n ℝ} {t : ℕ → ℝ}
    (hA_box : ∀ k, A k ∈ loewnerBox β γ) (ht_ge : ∀ k, t_min ≤ t k) (ht_le : ∀ k, t k ≤ t_max)
    (hstep : ∀ k, A (k + 1) = A k + freeMask S (A k) α ⊙ pistaExactDir S (A k) α (t k))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {Abar : Matrix n n ℝ}
    (hlim : Tendsto (A ∘ φ) atTop (𝓝 Abar)) :
    Abar = glassoMinimizer hS hα := by
  have hγ : 0 < γ := lt_of_lt_of_le hβ hβγ
  have ht_max_pos : 0 < t_max := lt_of_lt_of_le ht_min ((ht_ge 0).trans (ht_le 0))
  let L : ℝ := 1 / (2 * t_max * γ ^ 2) - 1 / (2 * β ^ 2)
  have hL : 0 < L := by
    dsimp [L]
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : t_max * γ ^ 2 < β ^ 2 := by
      rw [div_pow] at ht_max
      exact (lt_div_iff₀ (sq_pos_of_pos hγ)).mp ht_max
    nlinarith
  have hdesc : ∀ k, L * ‖A k - A (k + 1)‖ ^ 2 ≤ glassoObj S α (A k) - glassoObj S α (A (k + 1)) :=
    fun k ↦ by
      have htk_pos : 0 < t k := lt_of_lt_of_le ht_min (ht_ge k)
      have htk_lt : t k < (β / γ) ^ 2 := lt_of_le_of_lt (ht_le k) ht_max
      have hstep' : A k + freeMask S (A k) α ⊙ pistaExactDir S (A k) α (t k) ∈ loewnerBox β γ := by
        rw [← hstep k]; exact hA_box (k + 1)
      have h41 := (glassoObj_sub_pistaStep_ge_norm_sq_of_mem_loewnerBox S hα hβ hγ htk_pos htk_lt
        (hA_box k) hstep').2
      rw [← hstep k] at h41
      have hL_le : L ≤ 1 / (2 * t k * γ ^ 2) - 1 / (2 * β ^ 2) := by
        dsimp [L]
        have hdiv : 1 / (2 * t_max * γ ^ 2) ≤ 1 / (2 * t k * γ ^ 2) :=
          one_div_le_one_div_of_le (by positivity) (by nlinarith [ht_le k, sq_nonneg γ])
        linarith
      exact (mul_le_mul_of_nonneg_right hL_le (sq_nonneg _)).trans h41
  exact eq_glassoMinimizer_of_tendsto_subseq_of_descent hS hα hβ hβγ hL ht_min hA_box ht_ge
    hstep hdesc hφ hlim

/-! ### 3. Full-Sequence Convergence on a Compact Loewner Box (`lemma:BCD4.3`) -/

/-- Full-sequence convergence on a compact Loewner box: if an exact pISTA sequence `A` stays in
`loewnerBox β γ` (`0 < β ≤ γ`) with step sizes `t k ≥ t_min > 0` and uniform sufficient decrease
`L * ‖A k - A (k + 1)‖_F^2 ≤ F(A k) - F(A (k + 1))` (`L > 0`), then `A` converges to
`glassoMinimizer hS hα`. -/
theorem tendsto_glassoMinimizer_of_mem_loewnerBox {S : Matrix n n ℝ} (hS : S.PosSemidef)
    {α β γ L t_min : ℝ} (hα : 0 < α) (hβ : 0 < β) (hβγ : β ≤ γ) (hL : 0 < L)
    (ht_min : 0 < t_min) {A : ℕ → Matrix n n ℝ} {t : ℕ → ℝ}
    (hA_box : ∀ k, A k ∈ loewnerBox β γ) (ht_ge : ∀ k, t_min ≤ t k)
    (hstep : ∀ k, A (k + 1) = A k + freeMask S (A k) α ⊙ pistaExactDir S (A k) α (t k))
    (hdesc : ∀ k, L * ‖A k - A (k + 1)‖ ^ 2 ≤ glassoObj S α (A k) - glassoObj S α (A (k + 1))) :
    Tendsto A atTop (𝓝 (glassoMinimizer hS hα)) := by
  have _ : FirstCountableTopology (Matrix n n ℝ) := firstCountable_matrix
  by_contra hnot
  have hnot_norm : ¬ Tendsto (fun k ↦ ‖A k - glassoMinimizer hS hα‖) atTop (𝓝 0) := by
    intro hnorm
    exact hnot (tendsto_matrix_sub_iff.mp (tendsto_norm_zero_iff_tendsto_zero.mp hnorm))
  rw [Metric.tendsto_atTop] at hnot_norm
  push Not at hnot_norm
  obtain ⟨ε, hε, hfreq⟩ := hnot_norm
  have hex : ∀ N : ℕ, ∃ k ≥ N, ε ≤ ‖A k - glassoMinimizer hS hα‖ := fun N ↦ by
    obtain ⟨k, hk, hdist⟩ := hfreq N
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hdist
    exact ⟨k, hk, hdist⟩
  let φ : ℕ → ℕ := Nat.rec (hex 0).choose fun _ prev ↦ (hex (prev + 1)).choose
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ by
    have hge := (hex (φ j + 1)).choose_spec.1
    change φ j < (hex (φ j + 1)).choose
    omega
  have hφ_far : ∀ j, ε ≤ ‖A (φ j) - glassoMinimizer hS hα‖ := fun j ↦ by
    cases j with
    | zero => exact (hex 0).choose_spec.2
    | succ j => exact (hex (φ j + 1)).choose_spec.2
  obtain ⟨Abar, _, ψ, hψ, hlim⟩ :=
    (isCompact_loewnerBox β γ).tendsto_subseq (fun j ↦ hA_box (φ j))
  have hAbar_eq : Abar = glassoMinimizer hS hα :=
    eq_glassoMinimizer_of_tendsto_subseq_of_descent hS hα hβ hβγ hL ht_min hA_box ht_ge hstep
      hdesc (hφ_strict.comp hψ) hlim
  subst hAbar_eq
  have hnorm_zero : Tendsto (fun m ↦ ‖A (φ (ψ m)) - glassoMinimizer hS hα‖) atTop (𝓝 0) :=
    tendsto_norm_zero_iff_tendsto_zero.mpr (tendsto_matrix_sub_iff.mpr hlim)
  have hε_le : ε ≤ 0 := ge_of_tendsto hnorm_zero (Eventually.of_forall fun m ↦ hφ_far (ψ m))
  linarith

end ClusterPointOptimality

/-! ### 4. Sublevel Compactness (`coro:compact`) and Main Convergence Corollary -/

section MainConvergence

open scoped Matrix.Norms.Frobenius

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Loewner box containment of the Graphical Lasso sublevel set: for `S.PosSemidef`, `0 < α`, and
`A₀ : Matrix n n ℝ`, the positive-definite sublevel set `U = {A ≻ 0 | F(A) ≤ F(A₀)}` is contained
in a positive Loewner box `loewnerBox β γ` with `0 < β ≤ γ`. -/
theorem exists_loewnerBox_of_glassoSublevel {S : Matrix n n ℝ} (hS : S.PosSemidef) {α : ℝ}
    (hα : 0 < α) (A₀ : Matrix n n ℝ) :
    ∃ β γ : ℝ, 0 < β ∧ β ≤ γ ∧ glassoSublevel S α A₀ ⊆ loewnerBox β γ :=
  ⟨sublevelLowerBound S α A₀, sublevelUpperBound S α A₀,
    sublevelLowerBound_pos S α A₀, sublevelLowerBound_le_upperBound S α A₀,
    glassoSublevel_subset_loewnerBox hS hα A₀⟩

/-- Sublevel and Loewner-box invariance under admissible linesearch: any exact pISTA sequence
starting at `A₀.PosDef` whose step sizes satisfy `IsValidPistaStepSize` stays inside
`glassoSublevel S α A₀` and therefore inside
`loewnerBox (sublevelLowerBound S α A₀) (sublevelUpperBound S α A₀)` for every `k`. -/
theorem mem_glassoSublevel_and_loewnerBox_of_linesearch {S : Matrix n n ℝ} (hS : S.PosSemidef)
    {α : ℝ} (hα : 0 < α) {A₀ : Matrix n n ℝ} (hA₀ : A₀.PosDef) {t : ℕ → ℝ}
    (hvalid : ∀ k, IsValidPistaStepSize S α (pistaExactIter S α A₀ t k) (t k)) (k : ℕ) :
    pistaExactIter S α A₀ t k ∈ glassoSublevel S α A₀ ∧
      pistaExactIter S α A₀ t k ∈
        loewnerBox (sublevelLowerBound S α A₀) (sublevelUpperBound S α A₀) := by
  have hsub : ∀ m, pistaExactIter S α A₀ t m ∈ glassoSublevel S α A₀ := by
    intro m
    induction m with
    | zero =>
      rw [pistaExactIter_zero, mem_glassoSublevel_iff]
      exact ⟨hA₀, le_rfl⟩
    | succ m ih =>
      rw [mem_glassoSublevel_iff] at ih ⊢
      rw [pistaExactIter_succ]
      exact ⟨(hvalid m).2.1, (glassoObj_le_of_isValidPistaStepSize (hvalid m)).trans ih.2⟩
  exact ⟨hsub k, glassoSublevel_subset_loewnerBox hS hα A₀ (hsub k)⟩

/-- Global convergence of the exact pISTA iteration: for any `S.PosSemidef`, `0 < α`, and
`A₀.PosDef`, there exists a positive step-size threshold `t_star > 0` such that for every
step-size schedule `t : ℕ → ℝ` bounded in `[t_min, t_star]` (`0 < t_min ≤ t_star`), the exact
pISTA iteration `pistaExactIter S α A₀ t` satisfies `IsValidPistaStepSize` at every iteration,
remains in `glassoSublevel S α A₀`, and converges to `glassoMinimizer hS hα`. -/
theorem exists_step_threshold_pistaExactIter_tendsto {S : Matrix n n ℝ} (hS : S.PosSemidef)
    {α : ℝ} (hα : 0 < α) {A₀ : Matrix n n ℝ} (hA₀ : A₀.PosDef) :
    ∃ t_star : ℝ, 0 < t_star ∧
      ∀ {t_min : ℝ}, 0 < t_min → t_min ≤ t_star → ∀ (t : ℕ → ℝ),
        (∀ k, t_min ≤ t k) → (∀ k, t k ≤ t_star) →
        (∀ k, IsValidPistaStepSize S α (pistaExactIter S α A₀ t k) (t k)) ∧
        (∀ k, pistaExactIter S α A₀ t k ∈ glassoSublevel S α A₀) ∧
        Tendsto (pistaExactIter S α A₀ t) atTop (𝓝 (glassoMinimizer hS hα)) := by
  have hSsymm : S.IsSymm := isHermitian_iff_isSymm.mp hS.isHermitian
  let β : ℝ := sublevelLowerBound S α A₀
  let γ : ℝ := sublevelUpperBound S α A₀
  have hβ : 0 < β := sublevelLowerBound_pos S α A₀
  have hβγ : β ≤ γ := sublevelLowerBound_le_upperBound S α A₀
  have hγ : 0 < γ := lt_of_lt_of_le hβ hβγ
  obtain ⟨t_box, ht_box, hbox_step⟩ :=
    exists_uniform_loewnerBox_step_bound hSsymm hα hβ hβγ
  let t_cap : ℝ := min t_box ((β / (2 * γ)) ^ 2)
  have ht_cap : 0 < t_cap := lt_min ht_box (sq_pos_of_pos (div_pos hβ (by positivity)))
  refine ⟨t_cap / 2, half_pos ht_cap, fun {t_min} ht_min _hmin_le t ht_lo ht_hi ↦ ?_⟩
  have ht_lt_box : ∀ k, t k < t_box := fun k ↦
    lt_of_le_of_lt (ht_hi k) (lt_of_lt_of_le (half_lt_self ht_cap) (min_le_left _ _))
  have ht_lt_enlarged : ∀ k, t k < (β / (2 * γ)) ^ 2 := fun k ↦
    lt_of_le_of_lt (ht_hi k) (lt_of_lt_of_le (half_lt_self ht_cap) (min_le_right _ _))
  have ht_lt_box_ratio : ∀ k, t k < (β / γ) ^ 2 := fun k ↦ by
    have h1 := ht_lt_enlarged k
    have h2 : (β / (2 * γ)) ^ 2 ≤ (β / γ) ^ 2 := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mpr ?_
      exact div_le_div_of_nonneg_left hβ.le hγ (by linarith)
    exact lt_of_lt_of_le h1 h2
  have hinv : ∀ k,
      pistaExactIter S α A₀ t k ∈ glassoSublevel S α A₀ ∧
      IsValidPistaStepSize S α (pistaExactIter S α A₀ t k) (t k) := by
    have hsub_all : ∀ k, pistaExactIter S α A₀ t k ∈ glassoSublevel S α A₀ := by
      intro k
      induction k with
      | zero =>
        rw [pistaExactIter_zero, mem_glassoSublevel_iff]
        exact ⟨hA₀, le_rfl⟩
      | succ k ih =>
        have hk_box : pistaExactIter S α A₀ t k ∈ loewnerBox β γ :=
          glassoSublevel_subset_loewnerBox hS hα A₀ ih
        have htk_pos : 0 < t k := lt_of_lt_of_le ht_min (ht_lo k)
        have hnext_enlarged := hbox_step _ hk_box (t k) htk_pos (ht_lt_box k)
        have hnext_pd : (pistaExactIter S α A₀ t (k + 1)).PosDef := by
          rw [pistaExactIter_succ]
          exact posDef_of_mem_loewnerBox (half_pos hβ) hnext_enlarged
        have hdesc := glassoObj_sub_pistaStep_ge_of_enlarged_loewnerBox S hα hβ hβγ htk_pos
          (ht_lt_enlarged k) hk_box hnext_enlarged
        have hF_le : glassoObj S α (pistaExactIter S α A₀ t (k + 1)) ≤
            glassoObj S α (pistaExactIter S α A₀ t k) := by
          rw [pistaExactIter_succ]
          have hnonneg : 0 ≤ (1 / (2 * t k * γ ^ 2) - 2 / β ^ 2) *
              ‖pistaExactDir S (pistaExactIter S α A₀ t k) α (t k)‖ ^ 2 :=
            mul_nonneg hdesc.1.le (sq_nonneg _)
          linarith [hdesc.2]
        rw [mem_glassoSublevel_iff] at ih ⊢
        exact ⟨hnext_pd, hF_le.trans ih.2⟩
    intro k
    refine ⟨hsub_all k, ?_⟩
    have hk_box : pistaExactIter S α A₀ t k ∈ loewnerBox β γ :=
      glassoSublevel_subset_loewnerBox hS hα A₀ (hsub_all k)
    have htk_pos : 0 < t k := lt_of_lt_of_le ht_min (ht_lo k)
    have hnext_enlarged := hbox_step _ hk_box (t k) htk_pos (ht_lt_box k)
    have hnext_pd :
        (pistaExactIter S α A₀ t k +
          freeMask S (pistaExactIter S α A₀ t k) α ⊙
            pistaExactDir S (pistaExactIter S α A₀ t k) α (t k)).PosDef :=
      posDef_of_mem_loewnerBox (half_pos hβ) hnext_enlarged
    have hdesc := glassoObj_sub_pistaStep_ge_of_enlarged_loewnerBox S hα hβ hβγ htk_pos
      (ht_lt_enlarged k) hk_box hnext_enlarged
    refine ⟨htk_pos, hnext_pd, fun hne ↦ ?_⟩
    have hnorm_pos : 0 < ‖pistaExactDir S (pistaExactIter S α A₀ t k) α (t k)‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr hne)
    have hpos : 0 < (1 / (2 * t k * γ ^ 2) - 2 / β ^ 2) *
        ‖pistaExactDir S (pistaExactIter S α A₀ t k) α (t k)‖ ^ 2 :=
      mul_pos hdesc.1 hnorm_pos
    linarith [hdesc.2]
  have hA_box : ∀ k, pistaExactIter S α A₀ t k ∈ loewnerBox β γ := fun k ↦
    glassoSublevel_subset_loewnerBox hS hα A₀ (hinv k).1
  have ht_max_lt : t_cap / 2 < (β / γ) ^ 2 := by
    have h1 : t_cap / 2 < (β / (2 * γ)) ^ 2 :=
      lt_of_lt_of_le (half_lt_self ht_cap) (min_le_right _ _)
    have h2 : (β / (2 * γ)) ^ 2 ≤ (β / γ) ^ 2 := by
      refine (sq_le_sq₀ (by positivity) (by positivity)).mpr ?_
      exact div_le_div_of_nonneg_left hβ.le hγ (by linarith)
    exact lt_of_lt_of_le h1 h2
  let L : ℝ := 1 / (2 * (t_cap / 2) * γ ^ 2) - 1 / (2 * β ^ 2)
  have hL : 0 < L := by
    dsimp [L]
    rw [sub_pos, div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul : (t_cap / 2) * γ ^ 2 < β ^ 2 := by
      rw [div_pow] at ht_max_lt
      exact (lt_div_iff₀ (sq_pos_of_pos hγ)).mp ht_max_lt
    nlinarith
  have hdesc_all : ∀ k,
      L * ‖pistaExactIter S α A₀ t k - pistaExactIter S α A₀ t (k + 1)‖ ^ 2 ≤
        glassoObj S α (pistaExactIter S α A₀ t k) -
          glassoObj S α (pistaExactIter S α A₀ t (k + 1)) := fun k ↦ by
    have htk_pos : 0 < t k := lt_of_lt_of_le ht_min (ht_lo k)
    have hstep' : pistaExactIter S α A₀ t k +
        freeMask S (pistaExactIter S α A₀ t k) α ⊙
          pistaExactDir S (pistaExactIter S α A₀ t k) α (t k) ∈ loewnerBox β γ := by
      rw [← pistaExactIter_succ]; exact hA_box (k + 1)
    have h41 := (glassoObj_sub_pistaStep_ge_norm_sq_of_mem_loewnerBox S hα hβ hγ htk_pos
      (ht_lt_box_ratio k) (hA_box k) hstep').2
    rw [← pistaExactIter_succ] at h41
    have hL_le : L ≤ 1 / (2 * t k * γ ^ 2) - 1 / (2 * β ^ 2) := by
      dsimp [L]
      have hdiv : 1 / (2 * (t_cap / 2) * γ ^ 2) ≤ 1 / (2 * t k * γ ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith [ht_hi k, sq_nonneg γ])
      linarith
    exact (mul_le_mul_of_nonneg_right hL_le (sq_nonneg _)).trans h41
  refine ⟨fun k ↦ (hinv k).2, fun k ↦ (hinv k).1, ?_⟩
  exact tendsto_glassoMinimizer_of_mem_loewnerBox hS hα hβ hβγ hL ht_min hA_box ht_lo
    (fun k ↦ pistaExactIter_succ S α A₀ t k) hdesc_all

/-- Global convergence of exact pISTA from the diagonal GISTA initialization: for any
`S.PosSemidef` and `0 < α`, starting from `A₀ = gistaInit S α`, there exists a constant step size
`t₀ > 0` for which `pistaExactIter S α (gistaInit S α) (fun _ ↦ t₀)` satisfies
`IsValidPistaStepSize` at every iteration and converges to `glassoMinimizer hS hα`. -/
theorem exists_pistaExactSeq_from_gistaInit_tendsto {S : Matrix n n ℝ} (hS : S.PosSemidef)
    {α : ℝ} (hα : 0 < α) :
    ∃ t₀ : ℝ, 0 < t₀ ∧
      (∀ k, IsValidPistaStepSize S α (pistaExactIter S α (gistaInit S α) (fun _ ↦ t₀) k) t₀) ∧
      Tendsto (pistaExactIter S α (gistaInit S α) (fun _ ↦ t₀)) atTop
        (𝓝 (glassoMinimizer hS hα)) := by
  have hA₀ : (gistaInit S α).PosDef := posDef_gistaInit hS hα
  obtain ⟨t_star, ht_star, hmain⟩ := exists_step_threshold_pistaExactIter_tendsto hS hα hA₀
  obtain ⟨hvalid, _, hlim⟩ :=
    hmain ht_star le_rfl (fun _ ↦ t_star) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  exact ⟨t_star, ht_star, hvalid, hlim⟩

/-- Concrete non-stationary non-vacuity witness on `Fin 2`: for `S = 1`, `A₀ = 1`, and `α = 1`,
all hypotheses of `exists_step_threshold_pistaExactIter_tendsto` hold jointly, the initial exact
pISTA direction is nonzero, the first step strictly decreases the Graphical Lasso objective, and
the resulting iterate sequence converges to `glassoMinimizer`. -/
theorem pistaConvergence_witness_finTwo :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      ∃ t₀ : ℝ, 0 < t₀ ∧
        pistaExactDir (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 t₀ ≠ 0 ∧
        glassoObj (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
          (pistaExactIter (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 (fun _ ↦ t₀) 1) <
          glassoObj (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 ∧
        (∀ k, IsValidPistaStepSize (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
          (pistaExactIter (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 (fun _ ↦ t₀) k) t₀) ∧
        Tendsto (pistaExactIter (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 (fun _ ↦ t₀)) atTop
          (𝓝 (glassoMinimizer (PosSemidef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef)
            zero_lt_one)) := by
  have hS : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := PosSemidef.one
  have hA₀ : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := PosDef.one
  obtain ⟨t₀, ht₀, hmain⟩ := exists_step_threshold_pistaExactIter_tendsto hS zero_lt_one hA₀
  obtain ⟨hvalid, _, hlim⟩ := hmain ht₀ le_rfl (fun _ ↦ t₀) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have hDne : pistaExactDir (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 t₀ ≠ 0 := by
    intro h0
    have heq : (1 : Matrix (Fin 2) (Fin 2) ℝ) = glassoMinimizer hS zero_lt_one :=
      (pistaExactDir_eq_zero_iff_eq_glassoMinimizer hS hA₀ zero_lt_one ht₀).mp h0
    have hmin : IsMinOn (glassoObj (1 : Matrix (Fin 2) (Fin 2) ℝ) 1)
        {A : Matrix (Fin 2) (Fin 2) ℝ | A.PosDef} 1 := by
      have hspec := (glassoMinimizer_spec hS zero_lt_one).2
      rwa [← heq] at hspec
    obtain ⟨G, hG, hstat⟩ :=
      (isMinOn_glassoObj_iff_exists_l1Subdiff isSymm_one hA₀ zero_lt_one).mp hmin
    have hstat00 := congrFun (congrFun hstat 0) 0
    have hG00 : G 0 0 = 1 := by
      have hne : (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 + (0 : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ≠ 0 := by
        simp
      have hsign := ((mem_l1SubdiffSet_iff.mp hG) 0 0).1 hne
      simpa [Real.sign_one] using hsign
    simp [glassoGrad_def, inv_one, hG00] at hstat00
  have hstrict :
      glassoObj (1 : Matrix (Fin 2) (Fin 2) ℝ) 1
        (pistaExactIter (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 (fun _ ↦ t₀) 1) <
        glassoObj (1 : Matrix (Fin 2) (Fin 2) ℝ) 1 1 := by
    simpa [pistaExactIter_succ, pistaExactIter_zero] using (hvalid 0).2.2 hDne
  exact ⟨hS, hA₀, t₀, ht₀, hDne, hstrict, hvalid, hlim⟩

end MainConvergence

end Papers.arxiv_2205_10027
