module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jelena Diakonikolas, Chenghui Li, Swati
   Padmanabhan, Chaobing Song, "A Fast Scale-Invariant Algorithm for Non-negative Least Squares
   with Non-negative Data", arXiv:2203.03808, https://arxiv.org/abs/2203.03808. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_03808.AlgorithmAndEstimates

/-!
# Gap Estimate Evolution, Main Convergence Guarantees, and Sharpness Witnesses

Formalization under standard Lean axioms of the expected lower-estimate validity, the single-step
and telescoped scaled primal-dual gap evolution bounds, the main sublinear and
$\varepsilon$-multiplicative convergence guarantees of SI-NNLS+, the mini-batch column-support
Cauchy–Schwarz bound, and concrete sharpness / source-discrepancy witnesses:

1. **Expected lower bound and single-step scaled gap evolution**: expected dual estimate identity
   `integral_phiEst_eq`, expected Lagrangian lower bound `integral_lowerEst_le_lagrangian`,
   expected relaxed gap domination `integral_relaxedGap_le_gapEst`, and one-step expected scaled gap
   evolution bounds `integral_cumStepSeq_mul_gapEst_sub_le` (for $n \ge 2, k \ge 2$) and
   `integral_cumStepSeq_mul_gapEst_sub_le_of_three_le` (for $n \ge 4, k \ge 3$).
2. **Main convergence guarantees and mini-batch column bound**: telescoped expected scaled gap
   bound `integral_cumStepSeq_mul_gapEst_le` (proving $n^2 a_1^2 \|\mathbf{y}_1 - \mathbf{y}_0\|_2^2
   - \phi_0(\mathbf{x}_1) \le 0$ directly via $\|\mathbf{A}(\mathbf{x}_1 - \mathbf{x}_0)\|_2^2 \le
   n \|\mathbf{x}_1 - \mathbf{x}_0\|_\Lambda^2$), expected primal optimality-gap bound
   `integral_scaledObj_primalAvg_sub_le`, expected residual distance bound
   `integral_half_norm_toEuclideanLin_sub_sq_le`, expected gradient inner-product bound
   `integral_inner_scaledGrad_primalAvg_sub_le`, $\varepsilon$-multiplicative primal and
   gradient-gap iteration-complexity bounds
   `integral_scaledObj_primalAvg_sub_le_mul_abs_of_phiZero_le`,
   `integral_scaledObj_primalAvg_zero_sub_le_mul_abs`, and
   `integral_inner_scaledGrad_primalAvg_zero_sub_le_mul_abs`, and mini-batch column-support
   Cauchy–Schwarz bounds `norm_toEuclideanLin_sq_le_card_mul_lambdaNormSq_of_support` and
   `norm_toEuclideanLin_le_sqrt_card_mul_lambdaNorm_of_support`.
3. **Sharpness and source-discrepancy witnesses**: concrete $8 \times 8$ all-ones matrix witness
   `not_gapEvolution_compiled_at_two` at $k = 2$ and scalar schedule witness
   `not_fastGrowth_postThreshold_at_one` at $n = 8, k_0 = 1$.

## Main declarations

- Expected lower bound and single-step gap evolution: `integral_phiEst_eq`,
  `integral_lowerEst_le_lagrangian`, `integral_relaxedGap_le_gapEst`,
  `integral_cumStepSeq_mul_gapEst_sub_le`, `integral_cumStepSeq_mul_gapEst_sub_le_of_three_le`.
- Main convergence theorems and mini-batch bound: `integral_cumStepSeq_mul_gapEst_le`,
  `integral_scaledObj_primalAvg_sub_le`, `integral_half_norm_toEuclideanLin_sub_sq_le`,
  `integral_inner_scaledGrad_primalAvg_sub_le`,
  `integral_scaledObj_primalAvg_sub_le_mul_abs_of_phiZero_le`,
  `integral_scaledObj_primalAvg_zero_sub_le_mul_abs`,
  `integral_inner_scaledGrad_primalAvg_zero_sub_le_mul_abs`,
  `norm_toEuclideanLin_sq_le_card_mul_lambdaNormSq_of_support`,
  `norm_toEuclideanLin_le_sqrt_card_mul_lambdaNorm_of_support`.
- Source-discrepancy witnesses: `not_fastGrowth_postThreshold_at_one`,
  `not_gapEvolution_compiled_at_two`.

## Source correspondence

- `introduction.tex`:  (formalized via
  `integral_inner_scaledGrad_primalAvg_zero_sub_le_mul_abs`).
- `analysis.tex`: ,
  , , ,
  , .
- `appendices.tex`: ,
  , ,
  , , ,
  .

## Formalization Notes

1. In `arXiv:2203.03808v1` (`analysis.tex` lines 245–250, ), the
   compiled arXiv display states the final term of the one-step gap bound for all $k \ge 2$ as
   $+\frac{1}{4} A_{k-2} \mathbb{E}\|\mathbf{y}_{k-1} - \mathbf{y}_{k-2}\|_2^2$, whereas the proof
   (`appendices.tex` line 254, ) and the `\isicml` branch (`analysis.tex`
   line 242) establish $+n^2 a_{k-1}^2 \mathbb{E}\|\mathbf{y}_{k-1} - \mathbf{y}_{k-2}\|_2^2$, and
   $n^2 a_{k-1}^2 \le \frac{1}{4} A_{k-2}$ holds for $k \ge 3$ (`appendices.tex` line 279). At
   $k = 2$, $A_0 = 0$, and `not_gapEvolution_compiled_at_two` shows on the $8 \times 8$ all-ones
   matrix with $\mathbf{x}_0 = \mathbf{0}$, $\overline{\mathbf{y}}_0 = \mathbf{y}_0 = \mathbf{0}$
   that the $\frac{1}{4} A_{k-2}$ form does not hold at $k = 2$. Both the $n^2 a_{k-1}^2$ bound
   for all $k \ge 2$ (`integral_cumStepSeq_mul_gapEst_sub_le`) and the $\frac{1}{4} A_{k-2}$ bound
   for $k \ge 3$ (`integral_cumStepSeq_mul_gapEst_sub_le_of_three_le`) are formalized, and
   telescoping in  (`integral_cumStepSeq_mul_gapEst_le`) is unaffected.
2. In `arXiv:2203.03808v1` (`appendices.tex` lines 360–369, ), the
   induction step uses the two-branch recurrence for $a_{k+1}$, which starts at $k \ge 2$ rather
   than $k_0 = 1$ (since $a_2 = a_1 / (n - 1)$). The theorem `not_fastGrowth_postThreshold_at_one`
   exhibits $n = 8, k_0 = 1$ satisfying `IsFastGrowthThreshold 8 1` while
   $a_2 < (2 - 1 - 1 + 8) / (12 \cdot 8^2)$.
-/

public section

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix

namespace Papers.arxiv_2203_03808

/-! ### Expected lower bound and single-step scaled gap evolution -/

section GapEvolution

private lemma integral_iidCoordMeasure_const {n : ℕ} [NeZero n] (c : ℝ) :
    ∫ _ : ℕ → Fin n, c ∂(iidCoordMeasure n) = c := by
  rw [integral_const]; simp

private lemma integral_add_of_dependsOnPrefix {n k : ℕ} [NeZero n]
    {f g : (ℕ → Fin n) → ℝ} (hf : DependsOnPrefix k f) (hg : DependsOnPrefix k g) :
    ∫ ξ, (f ξ + g ξ) ∂(iidCoordMeasure n) =
      ∫ ξ, f ξ ∂(iidCoordMeasure n) + ∫ ξ, g ξ ∂(iidCoordMeasure n) :=
  integral_add hf.integrable hg.integrable

private lemma integral_sub_of_dependsOnPrefix {n k : ℕ} [NeZero n]
    {f g : (ℕ → Fin n) → ℝ} (hf : DependsOnPrefix k f) (hg : DependsOnPrefix k g) :
    ∫ ξ, (f ξ - g ξ) ∂(iidCoordMeasure n) =
      ∫ ξ, f ξ ∂(iidCoordMeasure n) - ∫ ξ, g ξ ∂(iidCoordMeasure n) :=
  integral_sub hf.integrable hg.integrable

private lemma integral_finset_sum_of_dependsOnPrefix {n k : ℕ} [NeZero n] {ι : Type*}
    (s : Finset ι) {f : ι → (ℕ → Fin n) → ℝ}
    (hf : ∀ i ∈ s, DependsOnPrefix k (f i)) :
    ∫ ξ, (∑ i ∈ s, f i ξ) ∂(iidCoordMeasure n) =
      ∑ i ∈ s, ∫ ξ, f i ξ ∂(iidCoordMeasure n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add_of_dependsOnPrefix (hf a (Finset.mem_insert_self a s))
        (DependsOnPrefix.finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]

variable {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
  (y₀ yBar₀ : EuclideanSpace ℝ (Fin m))

/-- Expected value of the randomized dual estimate sequence `phiEst` (`n ≥ 1`, `k ≥ 1`). -/
theorem integral_phiEst_eq [NeZero n] {k : ℕ} (hk : 1 ≤ k) (x : EuclideanSpace ℝ (Fin n)) :
    ∫ ξ, phiEst A x₀ y₀ yBar₀ ξ k x ∂(iidCoordMeasure n) =
      phiZero A x₀ x + ∑ i ∈ Finset.Icc 1 k, stepSeq n i *
        ∫ ξ, ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (i - 1)) - onesVec n, x⟫_ℝ
          ∂(iidCoordMeasure n) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  induction k with
  | zero => omega
  | succ d ih =>
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, phiEst_one,
        dualExtrap_zero, integral_iidCoordMeasure_const]
      ring
    · have hrec : ∀ ξ, phiEst A x₀ y₀ yBar₀ ξ (d + 1) x =
          phiEst A x₀ y₀ yBar₀ ξ d x +
            (n : ℝ) * stepSeq n (d + 1) *
              ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ d) - onesVec n,
                EuclideanSpace.single (ξ (d + 1)) (x (ξ (d + 1)))⟫_ℝ :=
        fun ξ ↦ by simpa using phiEst_of_two_le A x₀ y₀ yBar₀ ξ (k := d + 1) (by omega) x
      have hint1 : Integrable (fun ξ ↦ phiEst A x₀ y₀ yBar₀ ξ d x) (iidCoordMeasure n) :=
        ((dependsOnPrefix_phiEst A x₀ y₀ yBar₀ d x).mono (k₂ := d + 2) (by omega)).integrable
      let H : (ℕ → Fin n) → Fin n → ℝ := fun ξ j ↦
        (n : ℝ) * stepSeq n (d + 1) *
          ((Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ d) - onesVec n) j * x j)
      have hH_dep : ∀ j, DependsOnPrefix (d + 1) (fun ξ ↦ H ξ j) := fun j ↦
        (dependsOnPrefix_dualExtrap A x₀ y₀ yBar₀ d).comp fun yb ↦
          (n : ℝ) * stepSeq n (d + 1) * ((Aᵀ.toEuclideanLin yb - onesVec n) j * x j)
      have hH_eval : ∀ ξ, H ξ (ξ (d + 1)) =
          (n : ℝ) * stepSeq n (d + 1) *
            ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ d) - onesVec n,
              EuclideanSpace.single (ξ (d + 1)) (x (ξ (d + 1)))⟫_ℝ := fun ξ ↦ by
        simp only [H, EuclideanSpace.inner_single_right, conj_trivial]; ring
      have hint2 : Integrable (fun ξ ↦ H ξ (ξ (d + 1))) (iidCoordMeasure n) := by
        refine DependsOnPrefix.integrable (k := d + 2) (dependsOnPrefix_iff.mpr fun ξ₁ ξ₂ h ↦ ?_)
        rw [h (d + 1) (by omega)]
        exact dependsOnPrefix_iff.mp (hH_dep (ξ₂ (d + 1))) ξ₁ ξ₂ fun i hi ↦ h i (by omega)
      simp_rw [hrec, ← hH_eval]
      rw [integral_add hint1 hint2, ih hd, integral_eval_coord_of_dependsOnPrefix hH_dep]
      have hsum_H : ∀ ξ, (n : ℝ)⁻¹ * ∑ j : Fin n, H ξ j =
          stepSeq n (d + 1) *
            ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ d) - onesVec n, x⟫_ℝ := fun ξ ↦ by
        simp only [H, ← Finset.mul_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        field_simp [hn_ne]
        exact congrArg (stepSeq n (d + 1) * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)
      simp_rw [hsum_H]
      rw [integral_const_mul, Finset.sum_Icc_succ_top (by omega), Nat.add_sub_cancel, add_assoc]

private lemma norm_sq_convex_sum_le {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (y : ι → E) :
    ‖∑ i ∈ s, w i • y i‖ ^ 2 ≤ ∑ i ∈ s, w i * ‖y i‖ ^ 2 := by
  have htri : ‖∑ i ∈ s, w i • y i‖ ≤
      ∑ i ∈ s, Real.sqrt (w i) * (Real.sqrt (w i) * ‖y i‖) :=
    (norm_sum_le s fun i ↦ w i • y i).trans <| Finset.sum_le_sum fun i hi ↦ by
      rw [norm_smul, Real.norm_of_nonneg (hw i hi), ← mul_assoc, Real.mul_self_sqrt (hw i hi)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i ↦ Real.sqrt (w i))
    (fun i ↦ Real.sqrt (w i) * ‖y i‖)
  have h1 : (∑ i ∈ s, Real.sqrt (w i) ^ 2) = 1 :=
    (Finset.sum_congr rfl fun i hi ↦ Real.sq_sqrt (hw i hi)).trans hsum
  have h2 : (∑ i ∈ s, (Real.sqrt (w i) * ‖y i‖) ^ 2) = ∑ i ∈ s, w i * ‖y i‖ ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rw [h1, one_mul, h2] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs

/-- Expected lower Lagrangian bound `𝔼[L_k(u)] ≤ 𝔼[ℒ(u, ỹ_k)]` for fixed `u ∈ optBox A`,
`n ≥ 2`, and `k ≥ 1`. -/
theorem integral_lowerEst_le_lagrangian {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsNNLSPlusMatrix A)
    (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ optBox A) :
    ∫ ξ, lowerEst A x₀ y₀ yBar₀ ξ k u ∂(iidCoordMeasure n) ≤
      ∫ ξ, lagrangian A u (dualAvg A x₀ y₀ yBar₀ ξ k) ∂(iidCoordMeasure n) := by
  have : NeZero n := ⟨by omega⟩
  have hAk_pos : 0 < cumStepSeq n k := cumStepSeq_pos hn hk
  let sumYb : (ℕ → Fin n) → ℝ := fun ξ ↦ ∑ i ∈ Finset.Icc 1 k, stepSeq n i *
    ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (i - 1)) - onesVec n, u⟫_ℝ
  let sumRest : (ℕ → Fin n) → ℝ := fun ξ ↦
    (∑ i ∈ Finset.Icc 1 k, stepSeq n i *
      ⟪A.toEuclideanLin u, dualIter A x₀ y₀ yBar₀ ξ i - dualExtrap A x₀ y₀ yBar₀ ξ (i - 1)⟫_ℝ) -
    (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 k, stepSeq n i * ‖dualIter A x₀ y₀ yBar₀ ξ i‖ ^ 2
  have hjensen : ∀ ξ, (cumStepSeq n k)⁻¹ * (sumYb ξ + sumRest ξ) ≤
      lagrangian A u (dualAvg A x₀ y₀ yBar₀ ξ k) := fun ξ ↦ by
    have hnorm : ‖dualAvg A x₀ y₀ yBar₀ ξ k‖ ^ 2 ≤
        (cumStepSeq n k)⁻¹ * ∑ i ∈ Finset.Icc 1 k,
          stepSeq n i * ‖dualIter A x₀ y₀ yBar₀ ξ i‖ ^ 2 := by
      rw [dualAvg_of_one_le A x₀ y₀ yBar₀ ξ hk, Finset.smul_sum, Finset.mul_sum]
      simp_rw [smul_smul]
      exact (norm_sq_convex_sum_le (Finset.Icc 1 k)
        (w := fun i ↦ (cumStepSeq n k)⁻¹ * stepSeq n i)
        (fun i _ ↦ mul_nonneg (inv_nonneg.mpr hAk_pos.le) (stepSeq_nonneg hn i))
        (by rw [← Finset.mul_sum, sum_stepSeq_Icc, inv_mul_cancel₀ hAk_pos.ne'])
        (dualIter A x₀ y₀ yBar₀ ξ)).trans_eq (Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _)
    have hlin_avg : ⟪A.toEuclideanLin u, dualAvg A x₀ y₀ yBar₀ ξ k⟫_ℝ - ⟪onesVec n, u⟫_ℝ =
        (cumStepSeq n k)⁻¹ * (sumYb ξ + ∑ i ∈ Finset.Icc 1 k, stepSeq n i *
          ⟪A.toEuclideanLin u,
            dualIter A x₀ y₀ yBar₀ ξ i - dualExtrap A x₀ y₀ yBar₀ ξ (i - 1)⟫_ℝ) := by
      dsimp only [sumYb]
      rw [← Finset.sum_add_distrib, dualAvg_of_one_le A x₀ y₀ yBar₀ ξ hk, real_inner_smul_right,
        inner_sum]
      have hones : ⟪onesVec n, u⟫_ℝ =
          (cumStepSeq n k)⁻¹ * ∑ i ∈ Finset.Icc 1 k, stepSeq n i * ⟪onesVec n, u⟫_ℝ := by
        rw [← Finset.sum_mul, sum_stepSeq_Icc, ← mul_assoc, inv_mul_cancel₀ hAk_pos.ne', one_mul]
      rw [hones, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, inner_sub_left, inner_sub_right,
        inner_toEuclideanLin_transpose A u (dualExtrap A x₀ y₀ yBar₀ ξ (i - 1)),
        real_inner_comm u (Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (i - 1)))]
      ring
    have hlag_eq : lagrangian A u (dualAvg A x₀ y₀ yBar₀ ξ k) =
        (⟪A.toEuclideanLin u, dualAvg A x₀ y₀ yBar₀ ξ k⟫_ℝ - ⟪onesVec n, u⟫_ℝ) -
          (1 / 2 : ℝ) * ‖dualAvg A x₀ y₀ yBar₀ ξ k‖ ^ 2 := by
      rw [lagrangian_def]; ring
    have hhalf := mul_le_mul_of_nonneg_left hnorm (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hrhs_eq : (cumStepSeq n k)⁻¹ * (sumYb ξ + sumRest ξ) =
        (cumStepSeq n k)⁻¹ * (sumYb ξ + ∑ i ∈ Finset.Icc 1 k, stepSeq n i *
          ⟪A.toEuclideanLin u,
            dualIter A x₀ y₀ yBar₀ ξ i - dualExtrap A x₀ y₀ yBar₀ ξ (i - 1)⟫_ℝ) -
        (1 / 2 : ℝ) * ((cumStepSeq n k)⁻¹ *
          ∑ i ∈ Finset.Icc 1 k, stepSeq n i * ‖dualIter A x₀ y₀ yBar₀ ξ i‖ ^ 2) := by
      dsimp only [sumRest]; ring
    rw [hlag_eq, hlin_avg, hrhs_eq]; linarith
  have hdep_yb : DependsOnPrefix (k + 1) sumYb :=
    DependsOnPrefix.finset_sum _ fun i hi ↦
      ((dependsOnPrefix_dualExtrap A x₀ y₀ yBar₀ (i - 1)).mono
        (k₁ := i - 1 + 1) (k₂ := k + 1) (by rw [Finset.mem_Icc] at hi; omega)).comp
        (fun yb ↦ stepSeq n i * ⟪Aᵀ.toEuclideanLin yb - onesVec n, u⟫_ℝ)
  have hdep_rest : DependsOnPrefix (k + 1) sumRest :=
    (DependsOnPrefix.finset_sum _ fun i hi ↦
      DependsOnPrefix.comp₂ (fun y yb ↦ stepSeq n i * ⟪A.toEuclideanLin u, y - yb⟫_ℝ)
        ((dependsOnPrefix_dualIter A x₀ y₀ yBar₀ i).mono
          (k₁ := i + 1) (k₂ := k + 1) (by rw [Finset.mem_Icc] at hi; omega))
        ((dependsOnPrefix_dualExtrap A x₀ y₀ yBar₀ (i - 1)).mono
          (k₁ := i - 1 + 1) (k₂ := k + 1) (by rw [Finset.mem_Icc] at hi; omega))).sub
      ((DependsOnPrefix.finset_sum _ fun i hi ↦
        ((dependsOnPrefix_dualIter A x₀ y₀ yBar₀ i).mono
          (k₁ := i + 1) (k₂ := k + 1) (by rw [Finset.mem_Icc] at hi; omega)).comp
          (fun y ↦ stepSeq n i * ‖y‖ ^ 2)).comp ((1 / 2 : ℝ) * ·))
  let mid := fun ξ ↦ (cumStepSeq n k)⁻¹ * (phiEst A x₀ y₀ yBar₀ ξ k u - phiZero A x₀ u + sumRest ξ)
  let rhsDet := fun ξ ↦ (cumStepSeq n k)⁻¹ * (sumYb ξ + sumRest ξ)
  have hdep_mid : DependsOnPrefix (k + 1) mid :=
    (((dependsOnPrefix_phiEst A x₀ y₀ yBar₀ k u).sub (dependsOnPrefix_const _ _)).add
      hdep_rest).comp ((cumStepSeq n k)⁻¹ * ·)
  have hdep_rhs : DependsOnPrefix (k + 1) rhsDet :=
    (hdep_yb.add hdep_rest).comp ((cumStepSeq n k)⁻¹ * ·)
  have hle1 : ∫ ξ, lowerEst A x₀ y₀ yBar₀ ξ k u ∂(iidCoordMeasure n) ≤
      ∫ ξ, mid ξ ∂(iidCoordMeasure n) := by
    refine integral_mono (dependsOnPrefix_lowerEst A x₀ y₀ yBar₀ k u).integrable
      hdep_mid.integrable fun ξ ↦ ?_
    rw [lowerEst_def]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hAk_pos.le)
    have hsc := phiEst_primalIter_add_half_lambdaNormSq_le x₀ y₀ yBar₀ ξ hA hk hu
    have hrest_def : sumRest ξ =
        (∑ i ∈ Finset.Icc 1 k, stepSeq n i *
          ⟪A.toEuclideanLin u,
            dualIter A x₀ y₀ yBar₀ ξ i - dualExtrap A x₀ y₀ yBar₀ ξ (i - 1)⟫_ℝ) -
        (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 k, stepSeq n i * ‖dualIter A x₀ y₀ yBar₀ ξ i‖ ^ 2 := rfl
    linarith
  have heq : ∫ ξ, mid ξ ∂(iidCoordMeasure n) = ∫ ξ, rhsDet ξ ∂(iidCoordMeasure n) := by
    have hdiff : ∫ ξ, (mid ξ - rhsDet ξ) ∂(iidCoordMeasure n) = 0 := by
      have hpt : ∀ ξ, mid ξ - rhsDet ξ =
          (cumStepSeq n k)⁻¹ * (phiEst A x₀ y₀ yBar₀ ξ k u - (phiZero A x₀ u + sumYb ξ)) :=
        fun _ ↦ by dsimp only [mid, rhsDet]; ring
      simp_rw [hpt]
      rw [integral_const_mul, integral_sub_of_dependsOnPrefix
          (dependsOnPrefix_phiEst A x₀ y₀ yBar₀ k u)
          ((dependsOnPrefix_const (k + 1) _).add hdep_yb),
        integral_add_of_dependsOnPrefix (dependsOnPrefix_const (k + 1) _) hdep_yb,
        integral_iidCoordMeasure_const,
        integral_finset_sum_of_dependsOnPrefix (Finset.Icc 1 k) fun i hi ↦
          ((dependsOnPrefix_dualExtrap A x₀ y₀ yBar₀ (i - 1)).mono
            (k₁ := i - 1 + 1) (k₂ := k + 1) (by rw [Finset.mem_Icc] at hi; omega)).comp
            (fun yb ↦ stepSeq n i * ⟪Aᵀ.toEuclideanLin yb - onesVec n, u⟫_ℝ)]
      simp_rw [integral_const_mul]
      rw [integral_phiEst_eq A x₀ y₀ yBar₀ hk u]; ring
    linarith [integral_sub_of_dependsOnPrefix hdep_mid hdep_rhs]
  exact (hle1.trans_eq heq).trans (integral_mono hdep_rhs.integrable
    ((dependsOnPrefix_dualAvg A x₀ y₀ yBar₀ k).comp (lagrangian A u)).integrable hjensen)

/-- Expected relaxed gap bound `𝔼[Gap_ℒ^{(u, v)}(x̃_k, ỹ_k)] ≤ 𝔼[G_k(u, v)]` for fixed
`u ∈ optBox A`, `v ∈ ℝ^m`, `n ≥ 2`, and `k ≥ 1`. -/
theorem integral_relaxedGap_le_gapEst {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsNNLSPlusMatrix A)
    (hn : 2 ≤ n) {k : ℕ} (hk : 1 ≤ k) {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ optBox A)
    (v : EuclideanSpace ℝ (Fin m)) :
    ∫ ξ, relaxedGap A u v (primalAvg A x₀ y₀ yBar₀ ξ k) (dualAvg A x₀ y₀ yBar₀ ξ k)
        ∂(iidCoordMeasure n) ≤
      ∫ ξ, gapEst A x₀ y₀ yBar₀ ξ k u v ∂(iidCoordMeasure n) := by
  have : NeZero n := ⟨by omega⟩
  have hdep_lp := (dependsOnPrefix_primalAvg A x₀ y₀ yBar₀ k).comp (fun x ↦ lagrangian A x v)
  have hdep_ld := (dependsOnPrefix_dualAvg A x₀ y₀ yBar₀ k).comp (lagrangian A u)
  simp_rw [relaxedGap_def, gapEst_def]
  rw [integral_sub_of_dependsOnPrefix hdep_lp hdep_ld,
    integral_sub_of_dependsOnPrefix (dependsOnPrefix_upperEst A x₀ y₀ yBar₀ k v)
      (dependsOnPrefix_lowerEst A x₀ y₀ yBar₀ k u)]
  have hup := integral_mono hdep_lp.integrable
    (dependsOnPrefix_upperEst A x₀ y₀ yBar₀ k v).integrable
    fun ξ ↦ lagrangian_le_upperEst A x₀ y₀ yBar₀ ξ hn hk v
  linarith [integral_lowerEst_le_lagrangian x₀ y₀ yBar₀ hA hn hk hu]

private lemma mul_stepSeq_sq_le_cumStepSeq_div_four {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) :
    (((n : ℝ) - 1) * stepSeq n k) ^ 2 ≤ cumStepSeq n (k - 1) / 4 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [mul_stepSeq_two hn, cumStepSeq_one, ← stepSeq_one]
    have ha1_pos : 0 < stepSeq n 1 := stepSeq_pos hn le_rfl
    have hn3 : (8 : ℝ) ≤ (n : ℝ) ^ 3 :=
      (by norm_num : (8 : ℝ) = 2 ^ 3).trans_le (pow_le_pow_left₀ (by norm_num) hn2 3)
    have hpow := pow_three_mul_sq_stepSeq_one (n := n) (by omega)
    have ha1_sq : (stepSeq n 1) ^ 2 ≤ 1 / 16 := by nlinarith [sq_nonneg (stepSeq n 1)]
    have ha1_le : stepSeq n 1 ≤ 1 / 4 := by nlinarith [sq_nonneg (stepSeq n 1 - 1 / 4)]
    nlinarith
  · have hle : ((n : ℝ) - 1) * stepSeq n k ≤ (n : ℝ) * stepSeq n k :=
      mul_le_mul_of_nonneg_right (by linarith) (stepSeq_nonneg hn k)
    have hsq : (((n : ℝ) - 1) * stepSeq n k) ^ 2 ≤ (n : ℝ) ^ 2 * (stepSeq n k) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (by linarith) (stepSeq_nonneg hn k)) hle 2
    exact hsq.trans (sq_mul_sq_stepSeq_le_of_three_le hn hk3)

private lemma single_coord_inner_young {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (c : ℝ) (w : EuclideanSpace ℝ (Fin m)) (j : Fin n) (δ : ℝ) :
    c * ⟪w, A.toEuclideanLin (EuclideanSpace.single j δ)⟫_ℝ ≤
      c ^ 2 * ‖w‖ ^ 2 + (1 / 4 : ℝ) * lambdaNormSq A (EuclideanSpace.single j δ) := by
  have hcs : c * ⟪w, A.toEuclideanLin (EuclideanSpace.single j δ)⟫_ℝ ≤
      |c| * ‖w‖ * ‖A.toEuclideanLin (EuclideanSpace.single j δ)‖ :=
    (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
      (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg c)).trans_eq
        (mul_assoc _ _ _).symm
  have hnorm_sq : ‖A.toEuclideanLin (EuclideanSpace.single j δ)‖ ^ 2 =
      lambdaNormSq A (EuclideanSpace.single j δ) := by
    rw [toEuclideanLin_single, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, lambdaNormSq_single,
      colNormSq_def, mul_comm]
  have hyoung : |c| * ‖w‖ * ‖A.toEuclideanLin (EuclideanSpace.single j δ)‖ ≤
      c ^ 2 * ‖w‖ ^ 2 + (1 / 4 : ℝ) * ‖A.toEuclideanLin (EuclideanSpace.single j δ)‖ ^ 2 := by
    have hsq := sq_nonneg (|c| * ‖w‖ - (1 / 2 : ℝ) * ‖A.toEuclideanLin (EuclideanSpace.single j δ)‖)
    have habs : (|c| * ‖w‖) ^ 2 = c ^ 2 * ‖w‖ ^ 2 := by rw [mul_pow, sq_abs]
    linarith
  rw [← hnorm_sq]; exact hcs.trans hyoung

private lemma inner_transpose_extrap_decomp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (a b : ℝ) (Δyk Δyk1 : EuclideanSpace ℝ (Fin m)) (xk xk1 u : EuclideanSpace ℝ (Fin n)) :
    ⟪Aᵀ.toEuclideanLin (a • Δyk - b • Δyk1), (n : ℝ) • xk - ((n : ℝ) - 1) • xk1 - u⟫_ℝ =
      ((n : ℝ) - 1) * a * ⟪Δyk, A.toEuclideanLin (xk - xk1)⟫_ℝ +
        (-(n : ℝ) * b) * ⟪Δyk1, A.toEuclideanLin (xk - xk1)⟫_ℝ -
        a * ⟪A.toEuclideanLin (u - xk), Δyk⟫_ℝ +
        b * ⟪A.toEuclideanLin (u - xk1), Δyk1⟫_ℝ := by
  rw [map_sub, map_smul, map_smul, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_comm _ (Aᵀ.toEuclideanLin Δyk), real_inner_comm _ (Aᵀ.toEuclideanLin Δyk1),
    ← inner_toEuclideanLin_transpose A _ Δyk, ← inner_toEuclideanLin_transpose A _ Δyk1,
    real_inner_comm _ Δyk, real_inner_comm _ Δyk1]
  simp only [map_sub, map_smul, inner_sub_left, real_inner_smul_left]
  ring

/-- One-step expected scaled gap evolution bound for all `n ≥ 2` and `k ≥ 2`. -/
theorem integral_cumStepSeq_mul_gapEst_sub_le {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) (hn : 2 ≤ n) {k : ℕ} (hk : 2 ≤ k)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ∫ ξ, (cumStepSeq n k * gapEst A x₀ y₀ yBar₀ ξ k u v -
        cumStepSeq n (k - 1) * gapEst A x₀ y₀ yBar₀ ξ (k - 1) u v) ∂(iidCoordMeasure n) ≤
      -(cumStepSeq n k / 2) *
          ∫ ξ, ‖v - dualIter A x₀ y₀ yBar₀ ξ k‖ ^ 2 ∂(iidCoordMeasure n) +
        (cumStepSeq n (k - 1) / 2) *
          ∫ ξ, ‖v - dualIter A x₀ y₀ yBar₀ ξ (k - 1)‖ ^ 2 ∂(iidCoordMeasure n) -
        (1 / 2 : ℝ) *
          ∫ ξ, lambdaNormSq A (u - primalIter A x₀ y₀ yBar₀ ξ k) ∂(iidCoordMeasure n) +
        (1 / 2 : ℝ) *
          ∫ ξ, lambdaNormSq A (u - primalIter A x₀ y₀ yBar₀ ξ (k - 1)) ∂(iidCoordMeasure n) -
        stepSeq n k * ∫ ξ, ⟪A.toEuclideanLin (u - primalIter A x₀ y₀ yBar₀ ξ k),
          dualIter A x₀ y₀ yBar₀ ξ k - dualIter A x₀ y₀ yBar₀ ξ (k - 1)⟫_ℝ ∂(iidCoordMeasure n) +
        stepSeq n (k - 1) * ∫ ξ, ⟪A.toEuclideanLin (u - primalIter A x₀ y₀ yBar₀ ξ (k - 1)),
          dualIter A x₀ y₀ yBar₀ ξ (k - 1) - dualIter A x₀ y₀ yBar₀ ξ (k - 2)⟫_ℝ
            ∂(iidCoordMeasure n) -
        (cumStepSeq n (k - 1) / 4) *
          ∫ ξ, ‖dualIter A x₀ y₀ yBar₀ ξ k - dualIter A x₀ y₀ yBar₀ ξ (k - 1)‖ ^ 2
            ∂(iidCoordMeasure n) +
        (n : ℝ) ^ 2 * (stepSeq n (k - 1)) ^ 2 *
          ∫ ξ, ‖dualIter A x₀ y₀ yBar₀ ξ (k - 1) - dualIter A x₀ y₀ yBar₀ ξ (k - 2)‖ ^ 2
            ∂(iidCoordMeasure n) := by
  have : NeZero n := ⟨by omega⟩
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hak : stepSeq n k ≠ 0 := stepSeq_ne_zero hn (by omega)
  have hAk : cumStepSeq n k ≠ 0 := cumStepSeq_ne_zero hn (by omega)
  have hAk1 : cumStepSeq n (k - 1) ≠ 0 := cumStepSeq_ne_zero hn (by omega)
  let t1 := fun ξ ↦ ‖v - dualIter A x₀ y₀ yBar₀ ξ k‖ ^ 2
  let t2 := fun ξ ↦ ‖v - dualIter A x₀ y₀ yBar₀ ξ (k - 1)‖ ^ 2
  let t3 := fun ξ ↦ lambdaNormSq A (u - primalIter A x₀ y₀ yBar₀ ξ k)
  let t4 := fun ξ ↦ lambdaNormSq A (u - primalIter A x₀ y₀ yBar₀ ξ (k - 1))
  let t5 := fun ξ ↦ ⟪A.toEuclideanLin (u - primalIter A x₀ y₀ yBar₀ ξ k),
    dualIter A x₀ y₀ yBar₀ ξ k - dualIter A x₀ y₀ yBar₀ ξ (k - 1)⟫_ℝ
  let t6 := fun ξ ↦ ⟪A.toEuclideanLin (u - primalIter A x₀ y₀ yBar₀ ξ (k - 1)),
    dualIter A x₀ y₀ yBar₀ ξ (k - 1) - dualIter A x₀ y₀ yBar₀ ξ (k - 2)⟫_ℝ
  let t7 := fun ξ ↦ ‖dualIter A x₀ y₀ yBar₀ ξ k - dualIter A x₀ y₀ yBar₀ ξ (k - 1)‖ ^ 2
  let t8 := fun ξ ↦ ‖dualIter A x₀ y₀ yBar₀ ξ (k - 1) - dualIter A x₀ y₀ yBar₀ ξ (k - 2)‖ ^ 2
  let Z : (ℕ → Fin n) → ℝ := fun ξ ↦ stepSeq n k * ((n : ℝ) *
      ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)) - onesVec n,
        EuclideanSpace.single (ξ k) (primalIter A x₀ y₀ yBar₀ ξ (k - 1) (ξ k))⟫_ℝ -
    ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)) - onesVec n,
      primalIter A x₀ y₀ yBar₀ ξ (k - 1)⟫_ℝ)
  let RhsFn := fun ξ ↦ -(cumStepSeq n k / 2) * t1 ξ + (cumStepSeq n (k - 1) / 2) * t2 ξ -
    (1 / 2 : ℝ) * t3 ξ + (1 / 2 : ℝ) * t4 ξ - stepSeq n k * t5 ξ + stepSeq n (k - 1) * t6 ξ -
    (cumStepSeq n (k - 1) / 4) * t7 ξ + (n : ℝ) ^ 2 * (stepSeq n (k - 1)) ^ 2 * t8 ξ
  have hpt : ∀ ξ, cumStepSeq n k * gapEst A x₀ y₀ yBar₀ ξ k u v -
      cumStepSeq n (k - 1) * gapEst A x₀ y₀ yBar₀ ξ (k - 1) u v ≤ RhsFn ξ - Z ξ := fun ξ ↦ by
    have hmul_gap : ∀ j, cumStepSeq n j ≠ 0 →
        cumStepSeq n j * gapEst A x₀ y₀ yBar₀ ξ j u v =
          psiEst A x₀ y₀ yBar₀ ξ j (dualIter A x₀ y₀ yBar₀ ξ j) -
          phiEst A x₀ y₀ yBar₀ ξ j (primalIter A x₀ y₀ yBar₀ ξ j) + phiZero A x₀ u -
          (cumStepSeq n j / 2) * ‖v - dualIter A x₀ y₀ yBar₀ ξ j‖ ^ 2 -
          (1 / 2 : ℝ) * lambdaNormSq A (u - primalIter A x₀ y₀ yBar₀ ξ j) -
          (∑ i ∈ Finset.Icc 1 j, stepSeq n i *
            ⟪A.toEuclideanLin u,
              dualIter A x₀ y₀ yBar₀ ξ i - dualExtrap A x₀ y₀ yBar₀ ξ (i - 1)⟫_ℝ) +
          (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 1 j, stepSeq n i * ‖dualIter A x₀ y₀ yBar₀ ξ i‖ ^ 2 :=
      fun j hj ↦ by rw [gapEst_def, upperEst_def, lowerEst_def]; field_simp [hj]; ring
    have htop1 := Finset.sum_Icc_succ_top (a := 1) (b := k - 1) (by omega)
      (fun i ↦ stepSeq n i * ⟪A.toEuclideanLin u,
        dualIter A x₀ y₀ yBar₀ ξ i - dualExtrap A x₀ y₀ yBar₀ ξ (i - 1)⟫_ℝ)
    have htop2 := Finset.sum_Icc_succ_top (a := 1) (b := k - 1) (by omega)
      (fun i ↦ stepSeq n i * ‖dualIter A x₀ y₀ yBar₀ ξ i‖ ^ 2)
    rw [Nat.sub_add_cancel (by omega)] at htop1 htop2
    have hpsi := psiEst_sub_le_stepSeq A x₀ y₀ yBar₀ ξ hn hk
    have hphi := phiEst_sub_ge x₀ y₀ yBar₀ ξ hA hk
    set xk := primalIter A x₀ y₀ yBar₀ ξ k
    set xk1 := primalIter A x₀ y₀ yBar₀ ξ (k - 1)
    set Δyk := dualIter A x₀ y₀ yBar₀ ξ k - dualIter A x₀ y₀ yBar₀ ξ (k - 1)
    set Δyk1 := dualIter A x₀ y₀ yBar₀ ξ (k - 1) - dualIter A x₀ y₀ yBar₀ ξ (k - 2)
    have hsub_x : xk - xk1 = EuclideanSpace.single (ξ k) (xk (ξ k) - xk1 (ξ k)) :=
      primalIter_sub_eq_single A x₀ y₀ yBar₀ ξ hk
    have hsingle_split :
        stepSeq n k * ((n : ℝ) *
            ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)) - onesVec n,
              EuclideanSpace.single (ξ k) (xk (ξ k))⟫_ℝ) =
        stepSeq n k * ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)) - onesVec n,
          (n : ℝ) • xk - ((n : ℝ) - 1) • xk1⟫_ℝ + Z ξ := by
      have hvec : (n : ℝ) • xk - ((n : ℝ) - 1) • xk1 = (n : ℝ) • (xk - xk1) + xk1 := by module
      have hZ_def : Z ξ = stepSeq n k *
          ((n : ℝ) * ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)) - onesVec n,
              EuclideanSpace.single (ξ k) (xk1 (ξ k))⟫_ℝ -
            ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)) - onesVec n, xk1⟫_ℝ) := rfl
      rw [hZ_def, hvec, hsub_x, inner_add_right, real_inner_smul_right]
      simp only [EuclideanSpace.inner_single_right, conj_trivial]; ring
    have hextrap : stepSeq n k •
        (dualIter A x₀ y₀ yBar₀ ξ k - dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)) =
        stepSeq n k • Δyk - stepSeq n (k - 1) • Δyk1 := by
      have hsu : k - 1 + 1 = k := by omega
      have hsub2 : k - 1 - 1 = k - 2 := by omega
      rw [dualExtrap_of_one_le A x₀ y₀ yBar₀ ξ (k := k - 1) (by omega), hsu, hsub2]
      have hdiv : stepSeq n k * (stepSeq n (k - 1) / stepSeq n k) = stepSeq n (k - 1) :=
        mul_div_cancel₀ _ hak
      change stepSeq n k • (dualIter A x₀ y₀ yBar₀ ξ k - (dualIter A x₀ y₀ yBar₀ ξ (k - 1) +
          (stepSeq n (k - 1) / stepSeq n k) • Δyk1)) =
        stepSeq n k • (dualIter A x₀ y₀ yBar₀ ξ k - dualIter A x₀ y₀ yBar₀ ξ (k - 1)) -
          stepSeq n (k - 1) • Δyk1
      rw [smul_sub, smul_add, smul_smul, hdiv, sub_add_eq_sub_sub, ← smul_sub]
    have hdecomp : stepSeq n k *
        ⟪Aᵀ.toEuclideanLin (dualIter A x₀ y₀ yBar₀ ξ k - dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)),
          (n : ℝ) • xk - ((n : ℝ) - 1) • xk1 - u⟫_ℝ =
        ((n : ℝ) - 1) * stepSeq n k * ⟪Δyk, A.toEuclideanLin (xk - xk1)⟫_ℝ +
          (-(n : ℝ) * stepSeq n (k - 1)) * ⟪Δyk1, A.toEuclideanLin (xk - xk1)⟫_ℝ -
          stepSeq n k * t5 ξ + stepSeq n (k - 1) * t6 ξ := by
      rw [← real_inner_smul_left, ← map_smul, hextrap]
      exact inner_transpose_extrap_decomp A (stepSeq n k) (stepSeq n (k - 1)) Δyk Δyk1 xk xk1 u
    have hy1 := single_coord_inner_young A (((n : ℝ) - 1) * stepSeq n k) Δyk (ξ k)
      (xk (ξ k) - xk1 (ξ k))
    have hy2 := single_coord_inner_young A (-(n : ℝ) * stepSeq n (k - 1)) Δyk1 (ξ k)
      (xk (ξ k) - xk1 (ξ k))
    rw [← hsub_x] at hy1 hy2
    have hstep_sq : (((n : ℝ) - 1) * stepSeq n k) ^ 2 * ‖Δyk‖ ^ 2 ≤
        (cumStepSeq n (k - 1) / 4) * ‖Δyk‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_stepSeq_sq_le_cumStepSeq_div_four hn hk) (sq_nonneg _)
    have hneg_sq : (-(n : ℝ) * stepSeq n (k - 1)) ^ 2 = (n : ℝ) ^ 2 * (stepSeq n (k - 1)) ^ 2 := by
      ring
    rw [hneg_sq] at hy2
    have hlin_comb :
        stepSeq n k * ⟪Aᵀ.toEuclideanLin (dualIter A x₀ y₀ yBar₀ ξ k) - onesVec n,
            (n : ℝ) • xk - ((n : ℝ) - 1) • xk1⟫_ℝ -
          stepSeq n k * ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)) - onesVec n,
            (n : ℝ) • xk - ((n : ℝ) - 1) • xk1⟫_ℝ -
          stepSeq n k * ⟪A.toEuclideanLin u,
            dualIter A x₀ y₀ yBar₀ ξ k - dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)⟫_ℝ =
        stepSeq n k * ⟪Aᵀ.toEuclideanLin (dualIter A x₀ y₀ yBar₀ ξ k -
            dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)), (n : ℝ) • xk - ((n : ℝ) - 1) • xk1 - u⟫_ℝ := by
      have hAu : ⟪A.toEuclideanLin u,
          dualIter A x₀ y₀ yBar₀ ξ k - dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)⟫_ℝ =
          ⟪Aᵀ.toEuclideanLin (dualIter A x₀ y₀ yBar₀ ξ k - dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)),
            u⟫_ℝ := by
        rw [inner_toEuclideanLin_transpose, real_inner_comm]
      rw [hAu, map_sub]
      simp only [inner_sub_left, inner_sub_right]; ring
    have hg_eq : cumStepSeq n k * gapEst A x₀ y₀ yBar₀ ξ k u v -
        cumStepSeq n (k - 1) * gapEst A x₀ y₀ yBar₀ ξ (k - 1) u v =
        (psiEst A x₀ y₀ yBar₀ ξ k (dualIter A x₀ y₀ yBar₀ ξ k) -
          psiEst A x₀ y₀ yBar₀ ξ (k - 1) (dualIter A x₀ y₀ yBar₀ ξ (k - 1))) -
        (phiEst A x₀ y₀ yBar₀ ξ k xk - phiEst A x₀ y₀ yBar₀ ξ (k - 1) xk1) -
        stepSeq n k * ⟪A.toEuclideanLin u,
          dualIter A x₀ y₀ yBar₀ ξ k - dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)⟫_ℝ +
        (stepSeq n k / 2) * ‖dualIter A x₀ y₀ yBar₀ ξ k‖ ^ 2 -
        (cumStepSeq n k / 2) * t1 ξ + (cumStepSeq n (k - 1) / 2) * t2 ξ -
        (1 / 2 : ℝ) * t3 ξ + (1 / 2 : ℝ) * t4 ξ := by
      rw [hmul_gap k hAk, hmul_gap (k - 1) hAk1, htop1, htop2]
      dsimp only [t1, t2, t3, t4, xk, xk1]; ring
    have hRhs_def : RhsFn ξ = -(cumStepSeq n k / 2) * t1 ξ + (cumStepSeq n (k - 1) / 2) * t2 ξ -
        (1 / 2 : ℝ) * t3 ξ + (1 / 2 : ℝ) * t4 ξ - stepSeq n k * t5 ξ + stepSeq n (k - 1) * t6 ξ -
        (cumStepSeq n (k - 1) / 4) * ‖Δyk‖ ^ 2 +
        (n : ℝ) ^ 2 * (stepSeq n (k - 1)) ^ 2 * ‖Δyk1‖ ^ 2 := rfl
    rw [hRhs_def, hg_eq]
    linarith
  have hZ_zero : ∫ ξ, Z ξ ∂(iidCoordMeasure n) = 0 := by
    let H : (ℕ → Fin n) → Fin n → ℝ := fun ξ j ↦
      (n : ℝ) * ((Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)) - onesVec n) j *
        primalIter A x₀ y₀ yBar₀ ξ (k - 1) j)
    have hyb_k : DependsOnPrefix k (fun ξ ↦ dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using
        dependsOnPrefix_dualExtrap A x₀ y₀ yBar₀ (k - 1)
    have hxk_k : DependsOnPrefix k (fun ξ ↦ primalIter A x₀ y₀ yBar₀ ξ (k - 1)) := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ k)] using
        dependsOnPrefix_primalIter A x₀ y₀ yBar₀ (k - 1)
    have hH_dep : ∀ j, DependsOnPrefix k (fun ξ ↦ H ξ j) := fun j ↦
      DependsOnPrefix.comp₂
        (fun (yb : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) ↦
          (n : ℝ) * ((Aᵀ.toEuclideanLin yb - onesVec n) j * x j))
        hyb_k hxk_k
    have hH_int : Integrable (fun ξ ↦ H ξ (ξ k)) (iidCoordMeasure n) := by
      refine DependsOnPrefix.integrable (k := k + 1) (dependsOnPrefix_iff.mpr fun ξ₁ ξ₂ h ↦ ?_)
      rw [h k (Nat.lt_succ_self k)]
      exact dependsOnPrefix_iff.mp (hH_dep (ξ₂ k)) ξ₁ ξ₂ fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    have hsum_dep : DependsOnPrefix k (fun ξ ↦
        ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)) - onesVec n,
          primalIter A x₀ y₀ yBar₀ ξ (k - 1)⟫_ℝ) :=
      DependsOnPrefix.comp₂ (fun yb x ↦ ⟪Aᵀ.toEuclideanLin yb - onesVec n, x⟫_ℝ) hyb_k hxk_k
    have hZ_eq : ∀ ξ, Z ξ = stepSeq n k * (H ξ (ξ k) -
        ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)) - onesVec n,
          primalIter A x₀ y₀ yBar₀ ξ (k - 1)⟫_ℝ) := fun ξ ↦ by
      simp only [Z, H, EuclideanSpace.inner_single_right, conj_trivial]; ring
    simp_rw [hZ_eq]
    rw [integral_const_mul, integral_sub hH_int (hsum_dep.mono (Nat.le_succ k)).integrable,
      integral_eval_coord_of_dependsOnPrefix hH_dep]
    have hH_avg : ∀ ξ, (n : ℝ)⁻¹ * ∑ j : Fin n, H ξ j =
        ⟪Aᵀ.toEuclideanLin (dualExtrap A x₀ y₀ yBar₀ ξ (k - 1)) - onesVec n,
          primalIter A x₀ y₀ yBar₀ ξ (k - 1)⟫_ℝ := fun ξ ↦ by
      simp only [H, ← Finset.mul_sum, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      field_simp [hn_ne]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp_rw [hH_avg]; simp
  have hdy : ∀ j ≤ k, DependsOnPrefix (k + 1) (fun ξ ↦ dualIter A x₀ y₀ yBar₀ ξ j) :=
    fun j hj ↦ (dependsOnPrefix_dualIter A x₀ y₀ yBar₀ j).mono (by omega)
  have hdx : ∀ j ≤ k, DependsOnPrefix (k + 1) (fun ξ ↦ primalIter A x₀ y₀ yBar₀ ξ j) :=
    fun j hj ↦ (dependsOnPrefix_primalIter A x₀ y₀ yBar₀ j).mono (by omega)
  have hd1 := ((hdy k le_rfl).comp (fun y ↦ ‖v - y‖ ^ 2)).comp (-(cumStepSeq n k / 2) * ·)
  have hd2 := ((hdy (k - 1) (by omega)).comp (fun y ↦ ‖v - y‖ ^ 2)).comp
    ((cumStepSeq n (k - 1) / 2) * ·)
  have hd3 := ((hdx k le_rfl).comp (fun x ↦ lambdaNormSq A (u - x))).comp ((1 / 2 : ℝ) * ·)
  have hd4 := ((hdx (k - 1) (by omega)).comp (fun x ↦ lambdaNormSq A (u - x))).comp
    ((1 / 2 : ℝ) * ·)
  have hd5 := (DependsOnPrefix.comp₂ (fun x d ↦ ⟪A.toEuclideanLin (u - x), d⟫_ℝ) (hdx k le_rfl)
    ((hdy k le_rfl).sub (hdy (k - 1) (by omega)))).comp (stepSeq n k * ·)
  have hd6 := (DependsOnPrefix.comp₂ (fun x d ↦ ⟪A.toEuclideanLin (u - x), d⟫_ℝ)
    (hdx (k - 1) (by omega))
    ((hdy (k - 1) (by omega)).sub (hdy (k - 2) (by omega)))).comp (stepSeq n (k - 1) * ·)
  have hd7 := (((hdy k le_rfl).sub (hdy (k - 1) (by omega))).comp (‖·‖ ^ 2)).comp
    ((cumStepSeq n (k - 1) / 4) * ·)
  have hd8 := (((hdy (k - 1) (by omega)).sub (hdy (k - 2) (by omega))).comp (‖·‖ ^ 2)).comp
    ((n : ℝ) ^ 2 * (stepSeq n (k - 1)) ^ 2 * ·)
  have hdep_lhs : DependsOnPrefix (k + 1) (fun ξ ↦
      cumStepSeq n k * gapEst A x₀ y₀ yBar₀ ξ k u v -
        cumStepSeq n (k - 1) * gapEst A x₀ y₀ yBar₀ ξ (k - 1) u v) :=
    ((dependsOnPrefix_gapEst A x₀ y₀ yBar₀ k u v).comp (cumStepSeq n k * ·)).sub
      (((dependsOnPrefix_gapEst A x₀ y₀ yBar₀ (k - 1) u v).mono (by omega)).comp
        (cumStepSeq n (k - 1) * ·))
  have hdep_Z : DependsOnPrefix (k + 1) Z := by
    refine (DependsOnPrefix.comp₂ (fun a b ↦ stepSeq n k * (a - b))
      (dependsOnPrefix_iff.mpr fun ξ₁ ξ₂ h ↦ ?_) ?_)
    · have hyb_eq := dependsOnPrefix_iff.mp
        (dependsOnPrefix_dualExtrap A x₀ y₀ yBar₀ (k - 1)) ξ₁ ξ₂ fun i hi ↦ h i (by omega)
      have hxk_eq := dependsOnPrefix_iff.mp
        (dependsOnPrefix_primalIter A x₀ y₀ yBar₀ (k - 1)) ξ₁ ξ₂ fun i hi ↦ h i (by omega)
      dsimp only at hyb_eq hxk_eq ⊢
      rw [h k (Nat.lt_succ_self k), hyb_eq, hxk_eq]
    · exact DependsOnPrefix.comp₂ (fun yb x ↦ ⟪Aᵀ.toEuclideanLin yb - onesVec n, x⟫_ℝ)
        ((dependsOnPrefix_dualExtrap A x₀ y₀ yBar₀ (k - 1)).mono
          (k₁ := k - 1 + 1) (k₂ := k + 1) (by omega))
        (hdx (k - 1) (by omega))
  have hdRhs : DependsOnPrefix (k + 1) RhsFn :=
    ((((((hd1.add hd2).sub hd3).add hd4).sub hd5).add hd6).sub hd7).add hd8
  have hmono : ∫ ξ, (cumStepSeq n k * gapEst A x₀ y₀ yBar₀ ξ k u v -
      cumStepSeq n (k - 1) * gapEst A x₀ y₀ yBar₀ ξ (k - 1) u v) ∂(iidCoordMeasure n) ≤
      ∫ ξ, (RhsFn ξ - Z ξ) ∂(iidCoordMeasure n) :=
    integral_mono hdep_lhs.integrable (hdRhs.sub hdep_Z).integrable hpt
  rw [integral_sub_of_dependsOnPrefix hdRhs hdep_Z, hZ_zero, sub_zero] at hmono
  have hRhs_int : ∫ ξ, RhsFn ξ ∂(iidCoordMeasure n) =
      -(cumStepSeq n k / 2) * ∫ ξ, t1 ξ ∂(iidCoordMeasure n) +
        (cumStepSeq n (k - 1) / 2) * ∫ ξ, t2 ξ ∂(iidCoordMeasure n) -
        (1 / 2 : ℝ) * ∫ ξ, t3 ξ ∂(iidCoordMeasure n) +
        (1 / 2 : ℝ) * ∫ ξ, t4 ξ ∂(iidCoordMeasure n) -
        stepSeq n k * ∫ ξ, t5 ξ ∂(iidCoordMeasure n) +
        stepSeq n (k - 1) * ∫ ξ, t6 ξ ∂(iidCoordMeasure n) -
        (cumStepSeq n (k - 1) / 4) * ∫ ξ, t7 ξ ∂(iidCoordMeasure n) +
        (n : ℝ) ^ 2 * (stepSeq n (k - 1)) ^ 2 * ∫ ξ, t8 ξ ∂(iidCoordMeasure n) := by
    dsimp only [RhsFn]
    rw [integral_add_of_dependsOnPrefix
        ((((((hd1.add hd2).sub hd3).add hd4).sub hd5).add hd6).sub hd7) hd8,
      integral_sub_of_dependsOnPrefix
        (((((hd1.add hd2).sub hd3).add hd4).sub hd5).add hd6) hd7,
      integral_add_of_dependsOnPrefix ((((hd1.add hd2).sub hd3).add hd4).sub hd5) hd6,
      integral_sub_of_dependsOnPrefix (((hd1.add hd2).sub hd3).add hd4) hd5,
      integral_add_of_dependsOnPrefix ((hd1.add hd2).sub hd3) hd4,
      integral_sub_of_dependsOnPrefix (hd1.add hd2) hd3,
      integral_add_of_dependsOnPrefix hd1 hd2]
    simp only [integral_const_mul]; rfl
  exact hmono.trans_eq hRhs_int

/-- One-step expected scaled gap evolution bound with cumulative coefficient `(1 / 4) A_{k-2}` for
`n ≥ 4` and `k ≥ 3`. -/
theorem integral_cumStepSeq_mul_gapEst_sub_le_of_three_le {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsNNLSPlusMatrix A) (hn : 4 ≤ n) {k : ℕ} (hk : 3 ≤ k)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ∫ ξ, (cumStepSeq n k * gapEst A x₀ y₀ yBar₀ ξ k u v -
        cumStepSeq n (k - 1) * gapEst A x₀ y₀ yBar₀ ξ (k - 1) u v) ∂(iidCoordMeasure n) ≤
      -(cumStepSeq n k / 2) *
          ∫ ξ, ‖v - dualIter A x₀ y₀ yBar₀ ξ k‖ ^ 2 ∂(iidCoordMeasure n) +
        (cumStepSeq n (k - 1) / 2) *
          ∫ ξ, ‖v - dualIter A x₀ y₀ yBar₀ ξ (k - 1)‖ ^ 2 ∂(iidCoordMeasure n) -
        (1 / 2 : ℝ) *
          ∫ ξ, lambdaNormSq A (u - primalIter A x₀ y₀ yBar₀ ξ k) ∂(iidCoordMeasure n) +
        (1 / 2 : ℝ) *
          ∫ ξ, lambdaNormSq A (u - primalIter A x₀ y₀ yBar₀ ξ (k - 1)) ∂(iidCoordMeasure n) -
        stepSeq n k * ∫ ξ, ⟪A.toEuclideanLin (u - primalIter A x₀ y₀ yBar₀ ξ k),
          dualIter A x₀ y₀ yBar₀ ξ k - dualIter A x₀ y₀ yBar₀ ξ (k - 1)⟫_ℝ ∂(iidCoordMeasure n) +
        stepSeq n (k - 1) * ∫ ξ, ⟪A.toEuclideanLin (u - primalIter A x₀ y₀ yBar₀ ξ (k - 1)),
          dualIter A x₀ y₀ yBar₀ ξ (k - 1) - dualIter A x₀ y₀ yBar₀ ξ (k - 2)⟫_ℝ
            ∂(iidCoordMeasure n) -
        (1 / 4 : ℝ) * cumStepSeq n (k - 1) *
          ∫ ξ, ‖dualIter A x₀ y₀ yBar₀ ξ k - dualIter A x₀ y₀ yBar₀ ξ (k - 1)‖ ^ 2
            ∂(iidCoordMeasure n) +
        (1 / 4 : ℝ) * cumStepSeq n (k - 2) *
          ∫ ξ, ‖dualIter A x₀ y₀ yBar₀ ξ (k - 1) - dualIter A x₀ y₀ yBar₀ ξ (k - 2)‖ ^ 2
            ∂(iidCoordMeasure n) := by
  have hbase := integral_cumStepSeq_mul_gapEst_sub_le x₀ y₀ yBar₀ hA (by omega) (k := k)
    (by omega) u v
  have hcoeff := sq_mul_sq_stepSeq_le_cumStepSeq_div_four hn hk
  have hnn : 0 ≤ ∫ ξ, ‖dualIter A x₀ y₀ yBar₀ ξ (k - 1) - dualIter A x₀ y₀ yBar₀ ξ (k - 2)‖ ^ 2
      ∂(iidCoordMeasure n) := integral_nonneg fun _ ↦ sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_right hcoeff hnn
  linarith

end GapEvolution

/-! ### Telescoped gap bound, main convergence theorems, and mini-batch column bound -/

section MainConvergence

variable {m n : ℕ}

/-- Mini-batch column-support Cauchy–Schwarz bound: if `z` is supported on a coordinate batch
`S : Finset (Fin n)` (`∀ j ∉ S, z j = 0`), then `‖A z‖_2^2 ≤ S.card * ‖z‖_Λ^2`. -/
theorem norm_toEuclideanLin_sq_le_card_mul_lambdaNormSq_of_support (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin n)) {z : EuclideanSpace ℝ (Fin n)} (hz : ∀ j ∉ S, z j = 0) :
    ‖A.toEuclideanLin z‖ ^ 2 ≤ (S.card : ℝ) * lambdaNormSq A z := by
  have hsum : A.toEuclideanLin z = ∑ j ∈ S, z j • colVec A j := by
    rw [toEuclideanLin_eq_sum_smul_colVec]
    exact (Finset.sum_subset (Finset.subset_univ S) fun j _ hj ↦ by rw [hz j hj, zero_smul]).symm
  have htri : ‖A.toEuclideanLin z‖ ≤ ∑ j ∈ S, 1 * (|z j| * ‖colVec A j‖) := by
    rw [hsum]
    exact (norm_sum_le S fun j ↦ z j • colVec A j).trans <| Finset.sum_le_sum fun j _ ↦ by
      rw [one_mul, norm_smul, Real.norm_eq_abs]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ ↦ (1 : ℝ)) (fun j ↦ |z j| * ‖colVec A j‖)
  have hones : (∑ _ ∈ S, (1 : ℝ) ^ 2) = (S.card : ℝ) := by simp
  have hrhs : (∑ j ∈ S, (|z j| * ‖colVec A j‖) ^ 2) ≤ lambdaNormSq A z := by
    rw [lambdaNormSq_def]
    calc
      ∑ j ∈ S, (|z j| * ‖colVec A j‖) ^ 2
        = ∑ j ∈ S, colNormSq A j * (z j) ^ 2 :=
          Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, sq_abs, ← colNormSq_def, mul_comm]
      _ ≤ ∑ j : Fin n, colNormSq A j * (z j) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun j ↦ mul_nonneg (colNormSq_nonneg A j) (sq_nonneg _)
  rw [hones] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (hcs.trans (mul_le_mul_of_nonneg_left hrhs (Nat.cast_nonneg S.card)))

/-- Square-root form `‖A z‖_2 ≤ √(S.card) * ‖z‖_Λ` of
`norm_toEuclideanLin_sq_le_card_mul_lambdaNormSq_of_support`. -/
theorem norm_toEuclideanLin_le_sqrt_card_mul_lambdaNorm_of_support (A : Matrix (Fin m) (Fin n) ℝ)
    (S : Finset (Fin n)) {z : EuclideanSpace ℝ (Fin n)} (hz : ∀ j ∉ S, z j = 0) :
    ‖A.toEuclideanLin z‖ ≤ Real.sqrt (S.card : ℝ) * lambdaNorm A z := by
  have h := Real.sqrt_le_sqrt (norm_toEuclideanLin_sq_le_card_mul_lambdaNormSq_of_support A S hz)
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _), ← lambdaNorm_def] at h

private lemma integral_telescoped_gapEst_aux {A : Matrix (Fin m) (Fin n) ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {y₀ yBar₀ : EuclideanSpace ℝ (Fin m)}
    (hA : IsNNLSPlusMatrix A) (hn : 4 ≤ n) {K : ℕ} (hK : 2 ≤ K)
    (hy₀ : y₀ = A.toEuclideanLin x₀) (hyBar₀ : yBar₀ = y₀)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ∫ ξ, cumStepSeq n K * gapEst A x₀ y₀ yBar₀ ξ K u v ∂(iidCoordMeasure n) ≤
      phiZero A x₀ u -
        (cumStepSeq n K / 2) *
          ∫ ξ, ‖v - dualIter A x₀ y₀ yBar₀ ξ K‖ ^ 2 ∂(iidCoordMeasure n) -
        (1 / 2 : ℝ) *
          ∫ ξ, lambdaNormSq A (u - primalIter A x₀ y₀ yBar₀ ξ K) ∂(iidCoordMeasure n) -
        stepSeq n K * ∫ ξ, ⟪A.toEuclideanLin (u - primalIter A x₀ y₀ yBar₀ ξ K),
          dualIter A x₀ y₀ yBar₀ ξ K - dualIter A x₀ y₀ yBar₀ ξ (K - 1)⟫_ℝ ∂(iidCoordMeasure n) -
        (cumStepSeq n (K - 1) / 4) *
          ∫ ξ, ‖dualIter A x₀ y₀ yBar₀ ξ K - dualIter A x₀ y₀ yBar₀ ξ (K - 1)‖ ^ 2
            ∂(iidCoordMeasure n) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hK
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    have hstep2 := integral_cumStepSeq_mul_gapEst_sub_le x₀ y₀ yBar₀ hA (by omega)
      (k := 2) le_rfl u v
    have hg2 : DependsOnPrefix 3 (fun ξ ↦ cumStepSeq n 2 * gapEst A x₀ y₀ yBar₀ ξ 2 u v) :=
      (dependsOnPrefix_gapEst A x₀ y₀ yBar₀ 2 u v).comp (cumStepSeq n 2 * ·)
    have hg1 : DependsOnPrefix 3 (fun ξ ↦ cumStepSeq n 1 * gapEst A x₀ y₀ yBar₀ ξ 1 u v) :=
      ((dependsOnPrefix_gapEst A x₀ y₀ yBar₀ 1 u v).mono (by omega)).comp (cumStepSeq n 1 * ·)
    rw [integral_sub_of_dependsOnPrefix hg2 hg1] at hstep2
    have hinit_pt : ∀ ξ, cumStepSeq n 1 * gapEst A x₀ y₀ yBar₀ ξ 1 u v ≤
        -stepSeq n 1 * ⟪A.toEuclideanLin (u - primalIter A x₀ y₀ yBar₀ ξ 1),
            dualIter A x₀ y₀ yBar₀ ξ 1 - dualIter A x₀ y₀ yBar₀ ξ 0⟫_ℝ +
          phiZero A x₀ u -
          (n : ℝ) ^ 2 * (stepSeq n 1) ^ 2 *
            ‖dualIter A x₀ y₀ yBar₀ ξ 1 - dualIter A x₀ y₀ yBar₀ ξ 0‖ ^ 2 -
          (1 / 2 : ℝ) * lambdaNormSq A (u - primalIter A x₀ y₀ yBar₀ ξ 1) -
          (cumStepSeq n 1 / 2) * ‖v - dualIter A x₀ y₀ yBar₀ ξ 1‖ ^ 2 := fun ξ ↦ by
      have hid := cumStepSeq_one_mul_gapEst_one A x₀ y₀ yBar₀ ξ (by omega) hyBar₀ u v
      have hinner : ⟪Aᵀ.toEuclideanLin (dualIter A x₀ y₀ yBar₀ ξ 1 - y₀),
          primalIter A x₀ y₀ yBar₀ ξ 1 - u⟫_ℝ =
          -⟪A.toEuclideanLin (u - primalIter A x₀ y₀ yBar₀ ξ 1),
            dualIter A x₀ y₀ yBar₀ ξ 1 - dualIter A x₀ y₀ yBar₀ ξ 0⟫_ℝ := by
        rw [dualIter_zero, real_inner_comm, ← inner_toEuclideanLin_transpose A]
        have hsub : primalIter A x₀ y₀ yBar₀ ξ 1 - u = -(u - primalIter A x₀ y₀ yBar₀ ξ 1) := by
          module
        rw [hsub, map_neg, inner_neg_left]
      rw [hinner] at hid
      have hy1_sub : dualIter A x₀ y₀ yBar₀ ξ 1 - dualIter A x₀ y₀ yBar₀ ξ 0 =
          A.toEuclideanLin (primalIter A x₀ y₀ yBar₀ ξ 1 - x₀) := by
        rw [dualIter_eq_toEuclideanLin_primalAvg A x₀ y₀ yBar₀ ξ le_rfl, primalAvg_one,
          dualIter_zero, hy₀, ← map_sub]
      have hnorm_y1 : (n : ℝ) ^ 2 * (stepSeq n 1) ^ 2 *
          ‖dualIter A x₀ y₀ yBar₀ ξ 1 - dualIter A x₀ y₀ yBar₀ ξ 0‖ ^ 2 ≤
          phiZero A x₀ (primalIter A x₀ y₀ yBar₀ ξ 1) := by
        rw [hy1_sub, phiZero_def]
        have hcs := norm_toEuclideanLin_sq_le_mul_lambdaNormSq A
          (primalIter A x₀ y₀ yBar₀ ξ 1 - x₀)
        have hmul := mul_le_mul_of_nonneg_left hcs
          (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2 * (stepSeq n 1) ^ 2)
        have hrhs : (n : ℝ) ^ 2 * (stepSeq n 1) ^ 2 *
            ((n : ℝ) * lambdaNormSq A (primalIter A x₀ y₀ yBar₀ ξ 1 - x₀)) =
            ((n : ℝ) ^ 3 * (stepSeq n 1) ^ 2) *
              lambdaNormSq A (primalIter A x₀ y₀ yBar₀ ξ 1 - x₀) := by ring
        rw [hrhs, pow_three_mul_sq_stepSeq_one (n := n) (by omega)] at hmul
        exact hmul
      linarith
    have hd_ip := (DependsOnPrefix.comp₂ (fun x d ↦ ⟪A.toEuclideanLin (u - x), d⟫_ℝ)
      (dependsOnPrefix_primalIter A x₀ y₀ yBar₀ 1)
      ((dependsOnPrefix_dualIter A x₀ y₀ yBar₀ 1).sub
        ((dependsOnPrefix_dualIter A x₀ y₀ yBar₀ 0).mono (by omega)))).comp (-stepSeq n 1 * ·)
    have hd_phi := dependsOnPrefix_const (n := n) 2 (phiZero A x₀ u)
    have hd_ny := (((dependsOnPrefix_dualIter A x₀ y₀ yBar₀ 1).sub
      ((dependsOnPrefix_dualIter A x₀ y₀ yBar₀ 0).mono (by omega))).comp (‖·‖ ^ 2)).comp
      ((n : ℝ) ^ 2 * (stepSeq n 1) ^ 2 * ·)
    have hd_lx := ((dependsOnPrefix_primalIter A x₀ y₀ yBar₀ 1).comp
      (fun x ↦ lambdaNormSq A (u - x))).comp ((1 / 2 : ℝ) * ·)
    have hd_vy := ((dependsOnPrefix_dualIter A x₀ y₀ yBar₀ 1).comp
      (fun y ↦ ‖v - y‖ ^ 2)).comp ((cumStepSeq n 1 / 2) * ·)
    have hd_rhs := (((hd_ip.add hd_phi).sub hd_ny).sub hd_lx).sub hd_vy
    have hinit_int := integral_mono
      ((dependsOnPrefix_gapEst A x₀ y₀ yBar₀ 1 u v).comp (cumStepSeq n 1 * ·)).integrable
      hd_rhs.integrable hinit_pt
    rw [integral_sub_of_dependsOnPrefix (((hd_ip.add hd_phi).sub hd_ny).sub hd_lx) hd_vy,
      integral_sub_of_dependsOnPrefix ((hd_ip.add hd_phi).sub hd_ny) hd_lx,
      integral_sub_of_dependsOnPrefix (hd_ip.add hd_phi) hd_ny,
      integral_add_of_dependsOnPrefix hd_ip hd_phi,
      integral_iidCoordMeasure_const] at hinit_int
    simp only [integral_const_mul] at hinit_int hstep2 ⊢
    have h2_sub1 : (2 : ℕ) - 1 = 1 := rfl
    have h2_sub2 : (2 : ℕ) - 2 = 0 := rfl
    rw [h2_sub1, h2_sub2] at hstep2
    rw [h2_sub1]
    linarith
  | succ d ih =>
    have ih' := ih (by omega)
    have hstep := integral_cumStepSeq_mul_gapEst_sub_le_of_three_le x₀ y₀ yBar₀ hA hn
      (k := 2 + (d + 1)) (by omega) u v
    have hsub1 : 2 + (d + 1) - 1 = 2 + d := by omega
    have hsub2 : 2 + (d + 1) - 2 = 2 + d - 1 := by omega
    have hg_next : DependsOnPrefix (2 + (d + 1) + 1)
        (fun ξ ↦ cumStepSeq n (2 + (d + 1)) * gapEst A x₀ y₀ yBar₀ ξ (2 + (d + 1)) u v) :=
      (dependsOnPrefix_gapEst A x₀ y₀ yBar₀ (2 + (d + 1)) u v).comp
        (cumStepSeq n (2 + (d + 1)) * ·)
    have hg_curr : DependsOnPrefix (2 + (d + 1) + 1)
        (fun ξ ↦ cumStepSeq n (2 + d) * gapEst A x₀ y₀ yBar₀ ξ (2 + d) u v) :=
      ((dependsOnPrefix_gapEst A x₀ y₀ yBar₀ (2 + d) u v).mono (by omega)).comp
        (cumStepSeq n (2 + d) * ·)
    rw [hsub1, hsub2, integral_sub_of_dependsOnPrefix hg_next hg_curr] at hstep
    rw [hsub1]
    linarith

/-- Telescoped expected scaled gap bound for `n ≥ 4`, `K ≥ 2`, and `ȳ_0 = y_0 = A x_0`:
`𝔼[A_K G_K(u, v)] ≤ φ_0(u) - (A_K / 2) 𝔼[‖v - y_K‖_2^2]`. -/
theorem integral_cumStepSeq_mul_gapEst_le {A : Matrix (Fin m) (Fin n) ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {y₀ yBar₀ : EuclideanSpace ℝ (Fin m)}
    (hA : IsNNLSPlusMatrix A) (hn : 4 ≤ n) {K : ℕ} (hK : 2 ≤ K)
    (hy₀ : y₀ = A.toEuclideanLin x₀) (hyBar₀ : yBar₀ = y₀)
    (u : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ∫ ξ, cumStepSeq n K * gapEst A x₀ y₀ yBar₀ ξ K u v ∂(iidCoordMeasure n) ≤
      phiZero A x₀ u -
        (cumStepSeq n K / 2) *
          ∫ ξ, ‖v - dualIter A x₀ y₀ yBar₀ ξ K‖ ^ 2 ∂(iidCoordMeasure n) := by
  have : NeZero n := ⟨by omega⟩
  have htel := integral_telescoped_gapEst_aux x₀ hA hn hK hy₀ hyBar₀ u v
  have haK_nn : 0 ≤ stepSeq n K := stepSeq_nonneg (by omega) K
  have hyoung_pt : ∀ ξ, -stepSeq n K *
        ⟪A.toEuclideanLin (u - primalIter A x₀ y₀ yBar₀ ξ K),
          dualIter A x₀ y₀ yBar₀ ξ K - dualIter A x₀ y₀ yBar₀ ξ (K - 1)⟫_ℝ ≤
        (1 / 2 : ℝ) * lambdaNormSq A (u - primalIter A x₀ y₀ yBar₀ ξ K) +
          (cumStepSeq n (K - 1) / 4) *
            ‖dualIter A x₀ y₀ yBar₀ ξ K - dualIter A x₀ y₀ yBar₀ ξ (K - 1)‖ ^ 2 := fun ξ ↦ by
    set dx := u - primalIter A x₀ y₀ yBar₀ ξ K
    set dy := dualIter A x₀ y₀ yBar₀ ξ K - dualIter A x₀ y₀ yBar₀ ξ (K - 1)
    have hcs1 : -⟪A.toEuclideanLin dx, dy⟫_ℝ ≤ ‖A.toEuclideanLin dx‖ * ‖dy‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hcs2 : stepSeq n K * (-⟪A.toEuclideanLin dx, dy⟫_ℝ) ≤
        stepSeq n K * (Real.sqrt n * lambdaNorm A dx * ‖dy‖) :=
      (mul_le_mul_of_nonneg_left hcs1 haK_nn).trans <|
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (norm_toEuclideanLin_le_sqrt_mul_lambdaNorm A dx)
            (norm_nonneg dy))
          haK_nn
    have hsq := sq_nonneg (Real.sqrt n * stepSeq n K * ‖dy‖ - (1 / 2 : ℝ) * lambdaNorm A dx)
    have hpow1 : (Real.sqrt n * stepSeq n K * ‖dy‖) ^ 2 =
        (n : ℝ) * (stepSeq n K) ^ 2 * ‖dy‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    have hpow2 : (lambdaNorm A dx) ^ 2 = lambdaNormSq A dx := sq_lambdaNorm A dx
    have hstep_le : (n : ℝ) * (stepSeq n K) ^ 2 * ‖dy‖ ^ 2 ≤
        (cumStepSeq n (K - 1) / 4) * ‖dy‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_sq_stepSeq_le_cumStepSeq_div_four hn hK) (sq_nonneg _)
    have hlam_nn : 0 ≤ lambdaNormSq A dx := lambdaNormSq_nonneg A dx
    nlinarith
  have hd_ip := (DependsOnPrefix.comp₂ (fun x d ↦ ⟪A.toEuclideanLin (u - x), d⟫_ℝ)
    (dependsOnPrefix_primalIter A x₀ y₀ yBar₀ K)
    ((dependsOnPrefix_dualIter A x₀ y₀ yBar₀ K).sub
      ((dependsOnPrefix_dualIter A x₀ y₀ yBar₀ (K - 1)).mono (by omega)))).comp (-stepSeq n K * ·)
  have hd_lx := ((dependsOnPrefix_primalIter A x₀ y₀ yBar₀ K).comp
    (fun x ↦ lambdaNormSq A (u - x))).comp ((1 / 2 : ℝ) * ·)
  have hd_ny := (((dependsOnPrefix_dualIter A x₀ y₀ yBar₀ K).sub
    ((dependsOnPrefix_dualIter A x₀ y₀ yBar₀ (K - 1)).mono (by omega))).comp (‖·‖ ^ 2)).comp
    ((cumStepSeq n (K - 1) / 4) * ·)
  have hyoung_int := integral_mono hd_ip.integrable (hd_lx.add hd_ny).integrable hyoung_pt
  rw [integral_const_mul, integral_add_of_dependsOnPrefix hd_lx hd_ny,
    integral_const_mul, integral_const_mul] at hyoung_int
  linarith

/-- Expected primal optimality-gap bound for SI-NNLS+ (`n ≥ 4`, `K ≥ 2`, `ȳ_0 = y_0 = A x_0`):
`𝔼[f(x̃_K) - f(x⋆)] ≤ φ_0(x⋆) / A_K = ‖x_0 - x⋆‖_Λ^2 / (2 A_K)`. -/
theorem integral_scaledObj_primalAvg_sub_le {A : Matrix (Fin m) (Fin n) ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {y₀ yBar₀ : EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hA : IsNNLSPlusMatrix A) (hxStar : IsScaledNNLSOpt A xStar)
    (hn : 4 ≤ n) {K : ℕ} (hK : 2 ≤ K) (hy₀ : y₀ = A.toEuclideanLin x₀) (hyBar₀ : yBar₀ = y₀) :
    ∫ ξ, (scaledObj A (primalAvg A x₀ y₀ yBar₀ ξ K) - scaledObj A xStar) ∂(iidCoordMeasure n) ≤
      phiZero A x₀ xStar / cumStepSeq n K := by
  have : NeZero n := ⟨by omega⟩
  have hAK_pos : 0 < cumStepSeq n K := cumStepSeq_pos (by omega) (by omega)
  let xTil := fun ξ ↦ primalAvg A x₀ y₀ yBar₀ ξ K
  have htel0 := integral_cumStepSeq_mul_gapEst_le x₀ hA hn hK hy₀ hyBar₀ xStar 0
  have hpt : ∀ ξ, cumStepSeq n K * (scaledObj A (xTil ξ) - lowerEst A x₀ y₀ yBar₀ ξ K xStar) =
      cumStepSeq n K * gapEst A x₀ y₀ yBar₀ ξ K xStar 0 +
        (cumStepSeq n K / 2) * ‖(0 : EuclideanSpace ℝ (Fin m)) - dualIter A x₀ y₀ yBar₀ ξ K‖ ^ 2 :=
    fun ξ ↦ by
      rw [gapEst_def, upperEst_def, psiEst_eq_cumStepSeq_mul_lagrangian A x₀ y₀ yBar₀ ξ (by omega)
        (by omega), dualIter_eq_toEuclideanLin_primalAvg A x₀ y₀ yBar₀ ξ (by omega),
        lagrangian_self_eq_scaledObj]
      have hAK_ne : cumStepSeq n K ≠ 0 := hAK_pos.ne'
      dsimp only [xTil]; field_simp [hAK_ne]; ring
  have hd_f : DependsOnPrefix (K + 1) (fun ξ ↦ scaledObj A (xTil ξ)) :=
    (dependsOnPrefix_primalAvg A x₀ y₀ yBar₀ K).comp (scaledObj A)
  have hd_low := dependsOnPrefix_lowerEst A x₀ y₀ yBar₀ K xStar
  have hd_gap := (dependsOnPrefix_gapEst A x₀ y₀ yBar₀ K xStar 0).comp (cumStepSeq n K * ·)
  have hd_n0 := ((dependsOnPrefix_dualIter A x₀ y₀ yBar₀ K).comp
    (fun y ↦ ‖(0 : EuclideanSpace ℝ (Fin m)) - y‖ ^ 2)).comp ((cumStepSeq n K / 2) * ·)
  have hint_eq : cumStepSeq n K *
      (∫ ξ, scaledObj A (xTil ξ) ∂(iidCoordMeasure n) -
        ∫ ξ, lowerEst A x₀ y₀ yBar₀ ξ K xStar ∂(iidCoordMeasure n)) ≤ phiZero A x₀ xStar := by
    have h1 := congrArg (fun fn : (ℕ → Fin n) → ℝ ↦ ∫ ξ, fn ξ ∂(iidCoordMeasure n)) (funext hpt)
    rw [integral_const_mul, integral_sub_of_dependsOnPrefix hd_f hd_low,
      integral_add_of_dependsOnPrefix hd_gap hd_n0] at h1
    simp only [integral_const_mul] at h1 htel0
    linarith
  have hlow_le : ∫ ξ, lowerEst A x₀ y₀ yBar₀ ξ K xStar ∂(iidCoordMeasure n) ≤
      scaledObj A xStar := by
    refine (integral_lowerEst_le_lagrangian x₀ y₀ yBar₀ hA (by omega) (k := K) (by omega)
      (hxStar.mem_optBox hA)).trans ?_
    refine (integral_mono
      ((dependsOnPrefix_dualAvg A x₀ y₀ yBar₀ K).comp (lagrangian A xStar)).integrable
      (dependsOnPrefix_const (K + 1) (scaledObj A xStar)).integrable
      fun ξ ↦ lagrangian_le_scaledObj A xStar _).trans_eq ?_
    exact integral_iidCoordMeasure_const _
  have hsub_int : ∫ ξ, (scaledObj A (xTil ξ) - scaledObj A xStar) ∂(iidCoordMeasure n) =
      ∫ ξ, scaledObj A (xTil ξ) ∂(iidCoordMeasure n) - scaledObj A xStar := by
    rw [integral_sub_of_dependsOnPrefix hd_f (dependsOnPrefix_const (K + 1) _),
      integral_iidCoordMeasure_const]
  rw [le_div_iff₀ hAK_pos, hsub_int]
  nlinarith

/-- Expected residual distance bound for SI-NNLS+ (`n ≥ 4`, `K ≥ 2`, `ȳ_0 = y_0 = A x_0`):
`𝔼[(1 / 2) ‖A(x̃_K - x⋆)‖_2^2] ≤ φ_0(x⋆) / A_K = ‖x_0 - x⋆‖_Λ^2 / (2 A_K)`. -/
theorem integral_half_norm_toEuclideanLin_sub_sq_le {A : Matrix (Fin m) (Fin n) ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {y₀ yBar₀ : EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hA : IsNNLSPlusMatrix A) (hxStar : IsScaledNNLSOpt A xStar)
    (hn : 4 ≤ n) {K : ℕ} (hK : 2 ≤ K) (hy₀ : y₀ = A.toEuclideanLin x₀) (hyBar₀ : yBar₀ = y₀) :
    ∫ ξ, ((1 / 2 : ℝ) * ‖A.toEuclideanLin (primalAvg A x₀ y₀ yBar₀ ξ K - xStar)‖ ^ 2)
        ∂(iidCoordMeasure n) ≤
      phiZero A x₀ xStar / cumStepSeq n K := by
  have : NeZero n := ⟨by omega⟩
  have hAK_pos : 0 < cumStepSeq n K := cumStepSeq_pos (by omega) (by omega)
  let vStar := A.toEuclideanLin xStar
  have htel := integral_cumStepSeq_mul_gapEst_le x₀ hA hn hK hy₀ hyBar₀ xStar vStar
  have hgap_nn : 0 ≤ ∫ ξ, gapEst A x₀ y₀ yBar₀ ξ K xStar vStar ∂(iidCoordMeasure n) := by
    refine (integral_nonneg (μ := iidCoordMeasure n) fun ξ ↦
      relaxedGap_nonneg_of_isScaledNNLSOpt hxStar
        (optBox_subset_nonnegOrthantSet A
          (primalAvg_mem_optBox A x₀ y₀ yBar₀ ξ (by omega) (k := K) (by omega)))
        (dualAvg A x₀ y₀ yBar₀ ξ K)).trans ?_
    exact integral_relaxedGap_le_gapEst x₀ y₀ yBar₀ hA (by omega) (k := K) (by omega)
      (hxStar.mem_optBox hA) vStar
  have hAK_gap_nn : 0 ≤ ∫ ξ, cumStepSeq n K * gapEst A x₀ y₀ yBar₀ ξ K xStar vStar
      ∂(iidCoordMeasure n) := by
    rw [integral_const_mul]; exact mul_nonneg hAK_pos.le hgap_nn
  have hnorm_eq : ∀ ξ, ‖vStar - dualIter A x₀ y₀ yBar₀ ξ K‖ ^ 2 =
      ‖A.toEuclideanLin (primalAvg A x₀ y₀ yBar₀ ξ K - xStar)‖ ^ 2 := fun ξ ↦ by
    rw [dualIter_eq_toEuclideanLin_primalAvg A x₀ y₀ yBar₀ ξ (by omega), norm_sub_rev, ← map_sub]
  simp_rw [hnorm_eq] at htel
  rw [integral_const_mul, le_div_iff₀ hAK_pos]
  linarith

/-- Expected gradient inner-product bound for SI-NNLS+ (`n ≥ 4`, `K ≥ 2`, `ȳ_0 = y_0 = A x_0`):
`𝔼[⟪∇f(x̃_K), x̃_K - x⋆⟫_ℝ] ≤ 2 φ_0(x⋆) / A_K = ‖x_0 - x⋆‖_Λ^2 / A_K`. -/
theorem integral_inner_scaledGrad_primalAvg_sub_le {A : Matrix (Fin m) (Fin n) ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {y₀ yBar₀ : EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} (hA : IsNNLSPlusMatrix A) (hxStar : IsScaledNNLSOpt A xStar)
    (hn : 4 ≤ n) {K : ℕ} (hK : 2 ≤ K) (hy₀ : y₀ = A.toEuclideanLin x₀) (hyBar₀ : yBar₀ = y₀) :
    ∫ ξ, ⟪scaledGrad A (primalAvg A x₀ y₀ yBar₀ ξ K),
        primalAvg A x₀ y₀ yBar₀ ξ K - xStar⟫_ℝ ∂(iidCoordMeasure n) ≤
      2 * phiZero A x₀ xStar / cumStepSeq n K := by
  have : NeZero n := ⟨by omega⟩
  have hopt := integral_scaledObj_primalAvg_sub_le x₀ hA hxStar hn hK hy₀ hyBar₀
  have hdist := integral_half_norm_toEuclideanLin_sub_sq_le x₀ hA hxStar hn hK hy₀ hyBar₀
  have hid : ∀ ξ, ⟪scaledGrad A (primalAvg A x₀ y₀ yBar₀ ξ K),
      primalAvg A x₀ y₀ yBar₀ ξ K - xStar⟫_ℝ =
      (scaledObj A (primalAvg A x₀ y₀ yBar₀ ξ K) - scaledObj A xStar) +
        (1 / 2 : ℝ) * ‖A.toEuclideanLin (primalAvg A x₀ y₀ yBar₀ ξ K - xStar)‖ ^ 2 :=
    fun ξ ↦ (scaledObj_sub_add_half_norm_sq_eq_inner_scaledGrad hxStar _).symm
  have hd1 := (dependsOnPrefix_primalAvg A x₀ y₀ yBar₀ K).comp
    (fun x ↦ scaledObj A x - scaledObj A xStar)
  have hd2 := (dependsOnPrefix_primalAvg A x₀ y₀ yBar₀ K).comp
    (fun x ↦ (1 / 2 : ℝ) * ‖A.toEuclideanLin (x - xStar)‖ ^ 2)
  simp_rw [hid]
  rw [integral_add_of_dependsOnPrefix hd1 hd2,
    show 2 * phiZero A x₀ xStar / cumStepSeq n K =
      phiZero A x₀ xStar / cumStepSeq n K + phiZero A x₀ xStar / cumStepSeq n K by ring]
  exact add_le_add hopt hdist

/-- Equivalent `Λ`-norm form `2 * phiZero A x₀ xStar = lambdaNormSq A (x₀ - xStar)` appearing in
the convergence rates. -/
theorem two_mul_phiZero_eq_lambdaNormSq_sub (A : Matrix (Fin m) (Fin n) ℝ)
    (x₀ xStar : EuclideanSpace ℝ (Fin n)) :
    2 * phiZero A x₀ xStar = lambdaNormSq A (x₀ - xStar) := by
  rw [phiZero_def, show x₀ - xStar = -(xStar - x₀) by module, lambdaNormSq_neg]; ring

/-- Multiplicative `ε`-optimality bound under `φ_0(x⋆) ≤ |f(x⋆)|` (`n ≥ 4`, `ε > 0`,
`K ≥ (5 / 2) n log n + 6 n / √ε`): `𝔼[f(x̃_K) - f(x⋆)] ≤ ε |f(x⋆)|`. -/
theorem integral_scaledObj_primalAvg_sub_le_mul_abs_of_phiZero_le {A : Matrix (Fin m) (Fin n) ℝ}
    (x₀ : EuclideanSpace ℝ (Fin n)) {y₀ yBar₀ : EuclideanSpace ℝ (Fin m)}
    {xStar : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hA : IsNNLSPlusMatrix A)
    (hxStar : IsScaledNNLSOpt A xStar) (hn : 4 ≤ n) (hε : 0 < ε)
    (hy₀ : y₀ = A.toEuclideanLin x₀) (hyBar₀ : yBar₀ = y₀)
    (hphi : phiZero A x₀ xStar ≤ |scaledObj A xStar|) {K : ℕ}
    (hK : (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 6 * (n : ℝ) / Real.sqrt ε ≤ (K : ℝ)) :
    ∫ ξ, (scaledObj A (primalAvg A x₀ y₀ yBar₀ ξ K) - scaledObj A xStar) ∂(iidCoordMeasure n) ≤
      ε * |scaledObj A xStar| := by
  have hK2 : 2 ≤ K := two_le_of_iteration_bound hn hε hK
  have hAK_pos : 0 < cumStepSeq n K := cumStepSeq_pos (by omega) (by omega)
  exact (integral_scaledObj_primalAvg_sub_le x₀ hA hxStar hn hK2 hy₀ hyBar₀).trans <|
    (div_le_div_of_nonneg_right hphi hAK_pos.le).trans
      (div_cumStepSeq_le_mul hn hε (abs_nonneg _) hK)

/-- Unconditional `ε`-multiplicative primal error guarantee of SI-NNLS+ initialized at the origin
(`x₀ = 0, y₀ = 0, yBar₀ = 0`, `n ≥ 4`, `ε > 0`, `K ≥ (5 / 2) n log n + 6 n / √ε`):
`primalAvg A 0 0 0 ξ K ∈ nonnegOrthantSet n` and `𝔼[f(x̃_K) - f(x⋆)] ≤ ε |f(x⋆)|`. -/
theorem integral_scaledObj_primalAvg_zero_sub_le_mul_abs {A : Matrix (Fin m) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hA : IsNNLSPlusMatrix A)
    (hxStar : IsScaledNNLSOpt A xStar) (hn : 4 ≤ n) (hε : 0 < ε) {K : ℕ}
    (hK : (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) + 6 * (n : ℝ) / Real.sqrt ε ≤ (K : ℝ)) :
    (∀ ξ, primalAvg A 0 0 0 ξ K ∈ nonnegOrthantSet n) ∧
      ∫ ξ, (scaledObj A (primalAvg A 0 0 0 ξ K) - scaledObj A xStar) ∂(iidCoordMeasure n) ≤
        ε * |scaledObj A xStar| := by
  have hK2 : 2 ≤ K := two_le_of_iteration_bound hn hε hK
  refine ⟨fun ξ ↦ optBox_subset_nonnegOrthantSet A
    (primalAvg_mem_optBox A 0 0 0 ξ (by omega) (k := K) (by omega)),
    integral_scaledObj_primalAvg_sub_le_mul_abs_of_phiZero_le 0 hA hxStar hn hε
      (map_zero _).symm rfl (phiZero_zero_le_abs_scaledObj hA hxStar) hK⟩

/-- Unconditional `ε`-multiplicative gradient-gap guarantee of SI-NNLS+ initialized at the origin
(`x₀ = 0, y₀ = 0, yBar₀ = 0`, `n ≥ 4`, `ε > 0`, `K ≥ (5 / 2) n log n + 6 √2 n / √ε`):
`primalAvg A 0 0 0 ξ K ∈ nonnegOrthantSet n` and
`𝔼[⟪∇f(x̃_K), x̃_K - x⋆⟫_ℝ] ≤ ε |f(x⋆)|`. -/
theorem integral_inner_scaledGrad_primalAvg_zero_sub_le_mul_abs {A : Matrix (Fin m) (Fin n) ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {ε : ℝ} (hA : IsNNLSPlusMatrix A)
    (hxStar : IsScaledNNLSOpt A xStar) (hn : 4 ≤ n) (hε : 0 < ε) {K : ℕ}
    (hK : (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) +
        6 * Real.sqrt 2 * (n : ℝ) / Real.sqrt ε ≤ (K : ℝ)) :
    (∀ ξ, primalAvg A 0 0 0 ξ K ∈ nonnegOrthantSet n) ∧
      ∫ ξ, ⟪scaledGrad A (primalAvg A 0 0 0 ξ K),
          primalAvg A 0 0 0 ξ K - xStar⟫_ℝ ∂(iidCoordMeasure n) ≤
        ε * |scaledObj A xStar| := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hsqrt_half : 6 * (n : ℝ) / Real.sqrt (ε / 2) =
      6 * Real.sqrt 2 * (n : ℝ) / Real.sqrt ε := by
    rw [Real.sqrt_div hε.le, div_div_eq_mul_div]; ring
  have hK' : (5 / 2 : ℝ) * (n : ℝ) * Real.log (n : ℝ) +
      6 * (n : ℝ) / Real.sqrt (ε / 2) ≤ (K : ℝ) := by linarith
  have hK2 : 2 ≤ K := two_le_of_iteration_bound hn hε2 hK'
  have hAK_pos : 0 < cumStepSeq n K := cumStepSeq_pos (by omega) (by omega)
  refine ⟨fun ξ ↦ optBox_subset_nonnegOrthantSet A
    (primalAvg_mem_optBox A 0 0 0 ξ (by omega) (k := K) (by omega)), ?_⟩
  have hgrad := integral_inner_scaledGrad_primalAvg_sub_le (x₀ := 0) (y₀ := 0) (yBar₀ := 0)
    hA hxStar hn hK2 (map_zero _).symm rfl
  have hphi2 : 2 * phiZero A 0 xStar ≤ 2 * |scaledObj A xStar| :=
    mul_le_mul_of_nonneg_left (phiZero_zero_le_abs_scaledObj hA hxStar) (by norm_num)
  have hdiv := div_le_div_of_nonneg_right hphi2 hAK_pos.le
  have hrate := div_cumStepSeq_le_mul (M := 2 * |scaledObj A xStar|) hn hε2
    (mul_nonneg (by norm_num) (abs_nonneg _)) hK'
  linarith

end MainConvergence

/-! ### Source-discrepancy and hypothesis-sharpness witnesses -/

section Counterexamples

private lemma stepSeq_eight_one : stepSeq 8 1 = 1 / 32 := by
  rw [stepSeq_one_eq]
  push_cast
  have h8 : Real.sqrt (8 : ℝ) = 2 * Real.sqrt 2 := by
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  rw [h8, show Real.sqrt 2 * (8 : ℝ) * (2 * Real.sqrt 2) = 16 * (Real.sqrt 2 * Real.sqrt 2) by ring,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma stepSeq_eight_two : stepSeq 8 2 = 1 / 224 := by
  rw [stepSeq_two, stepSeq_eight_one]; norm_num

/-- Source-discrepancy witness for the post-threshold induction starting index (`n = 8, k_0 = 1`):
`4 ≤ 8` and `IsFastGrowthThreshold 8 1` holds (`a_1 = 1 / 32 > 7 / 768` and
`A_1 = 1 / 32 ≥ 1 / 36`), yet at `k = 2 ≥ k_0` the linear lower bound
`(k - 1 - k_0 + n) / (12 n^2) ≤ a_k` fails (`1 / 96 > 1 / 224 = a_2`). -/
theorem not_fastGrowth_postThreshold_at_one :
    4 ≤ (8 : ℕ) ∧ IsFastGrowthThreshold 8 1 ∧ (1 : ℕ) ≤ 2 ∧
      ¬ (((2 : ℝ) - 1 - (1 : ℝ) + (8 : ℝ)) / (12 * (8 : ℝ) ^ 2) ≤ stepSeq 8 2) := by
  have ha1 := stepSeq_eight_one
  have hA1 : cumStepSeq 8 1 = 1 / 32 := by rw [cumStepSeq_one, ← stepSeq_one, ha1]
  rw [isFastGrowthThreshold_iff]
  refine ⟨by decide, ⟨by rw [ha1]; norm_num, by rw [hA1]; norm_num⟩, by decide, ?_⟩
  rw [stepSeq_eight_two]; norm_num

/-- Source-discrepancy witness at `k = 2` on the non-degenerate `8 × 8` all-ones NNLS+ matrix `A`
with canonical zero initialization `x₀ = 0 ∈ optBox A`, `y₀ = A x₀ = 0`, `yBar₀ = y₀ = 0`,
`u = 0 ∈ optBox A`, and `v = 0`: every standing assumption holds, yet the compiled one-step display
with `+(1 / 4) A_{k-2} 𝔼‖y_{k-1} - y_{k-2}‖_2^2` (`A_0 = 0`) is strictly false at `k = 2`
(`7 / 524288 > -181 / 1048576`). -/
theorem not_gapEvolution_compiled_at_two :
    let A : Matrix (Fin 8) (Fin 8) ℝ := Matrix.of fun _ _ ↦ 1
    let x₀ : EuclideanSpace ℝ (Fin 8) := 0
    let y₀ : EuclideanSpace ℝ (Fin 8) := 0
    let yBar₀ : EuclideanSpace ℝ (Fin 8) := 0
    let u : EuclideanSpace ℝ (Fin 8) := 0
    let v : EuclideanSpace ℝ (Fin 8) := 0
    4 ≤ (8 : ℕ) ∧ IsNondegenerateNNMatrix A ∧ x₀ ∈ optBox A ∧
      y₀ = A.toEuclideanLin x₀ ∧ yBar₀ = y₀ ∧ u ∈ optBox A ∧
      ¬ (∫ ξ, (cumStepSeq 8 2 * gapEst A x₀ y₀ yBar₀ ξ 2 u v -
            cumStepSeq 8 1 * gapEst A x₀ y₀ yBar₀ ξ 1 u v) ∂(iidCoordMeasure 8) ≤
          -(cumStepSeq 8 2 / 2) *
              ∫ ξ, ‖v - dualIter A x₀ y₀ yBar₀ ξ 2‖ ^ 2 ∂(iidCoordMeasure 8) +
            (cumStepSeq 8 1 / 2) *
              ∫ ξ, ‖v - dualIter A x₀ y₀ yBar₀ ξ 1‖ ^ 2 ∂(iidCoordMeasure 8) -
            (1 / 2 : ℝ) *
              ∫ ξ, lambdaNormSq A (u - primalIter A x₀ y₀ yBar₀ ξ 2) ∂(iidCoordMeasure 8) +
            (1 / 2 : ℝ) *
              ∫ ξ, lambdaNormSq A (u - primalIter A x₀ y₀ yBar₀ ξ 1) ∂(iidCoordMeasure 8) -
            stepSeq 8 2 * ∫ ξ, ⟪A.toEuclideanLin (u - primalIter A x₀ y₀ yBar₀ ξ 2),
              dualIter A x₀ y₀ yBar₀ ξ 2 - dualIter A x₀ y₀ yBar₀ ξ 1⟫_ℝ ∂(iidCoordMeasure 8) +
            stepSeq 8 1 * ∫ ξ, ⟪A.toEuclideanLin (u - primalIter A x₀ y₀ yBar₀ ξ 1),
              dualIter A x₀ y₀ yBar₀ ξ 1 - dualIter A x₀ y₀ yBar₀ ξ 0⟫_ℝ ∂(iidCoordMeasure 8) -
            (1 / 4 : ℝ) * cumStepSeq 8 1 *
              ∫ ξ, ‖dualIter A x₀ y₀ yBar₀ ξ 2 - dualIter A x₀ y₀ yBar₀ ξ 1‖ ^ 2
                ∂(iidCoordMeasure 8) +
            (1 / 4 : ℝ) * cumStepSeq 8 0 *
              ∫ ξ, ‖dualIter A x₀ y₀ yBar₀ ξ 1 - dualIter A x₀ y₀ yBar₀ ξ 0‖ ^ 2
                ∂(iidCoordMeasure 8)) := by
  intro A x₀ y₀ yBar₀ u v
  dsimp only [x₀, y₀, yBar₀, u, v]
  have hA_nd : IsNondegenerateNNMatrix A :=
    ⟨fun _ _ ↦ by simp [A], fun _ ↦ ⟨0, by simp [A]⟩, fun _ ↦ ⟨0, by simp [A]⟩⟩
  have hcol : ∀ j : Fin 8, colNormSq A j = 8 := fun j ↦ by
    rw [colNormSq_eq_sum]; simp [A]
  have ha1 : stepSeq 8 1 = 1 / 32 := stepSeq_eight_one
  have ha2 : stepSeq 8 2 = 1 / 224 := stepSeq_eight_two
  have hA1 : cumStepSeq 8 1 = 1 / 32 := by rw [cumStepSeq_one, ← stepSeq_one, ha1]
  have hA2 : cumStepSeq 8 2 = 1 / 28 := by rw [cumStepSeq_two, ha1, ha2]; norm_num
  have hp1 : ∀ ξ j, primalLinSlope A 0 0 0 ξ 1 j = -1 / 32 := fun ξ j ↦ by
    rw [primalLinSlope_one]; simp [ha1]; norm_num
  have hx1 : ∀ ξ j, primalIter A 0 0 0 ξ 1 j = 1 / 256 := fun ξ j ↦ by
    rw [primalIter_apply_of_one_le A 0 0 0 ξ le_rfl j, hcol j, hp1 ξ j]; norm_num
  have hy1 : ∀ ξ, dualIter A 0 0 0 ξ 1 = (1 / 32 : ℝ) • onesVec 8 := fun ξ ↦ by
    rw [dualIter_eq_toEuclideanLin_primalAvg A 0 0 0 ξ le_rfl, primalAvg_one]
    ext i
    simp [A, Matrix.mulVec, dotProduct, hx1 ξ]
    norm_num
  have hyBar1 : ∀ ξ, dualExtrap A 0 0 0 ξ 1 = (1 / 4 : ℝ) • onesVec 8 := fun ξ ↦ by
    rw [dualExtrap_of_one_le A 0 0 0 ξ le_rfl, hy1 ξ, dualIter_zero, sub_zero, ha1, ha2]
    ext i; simp; norm_num
  have hATyBar1 : ∀ ξ j, (Aᵀ.toEuclideanLin (dualExtrap A 0 0 0 ξ 1) - onesVec 8) j = 1 :=
    fun ξ j ↦ by
      rw [hyBar1 ξ]
      simp [A, Matrix.mulVec, dotProduct]
      norm_num
  have hx2 : ∀ ξ j, primalIter A 0 0 0 ξ 2 j = if j = ξ 2 then 0 else 1 / 256 := fun ξ j ↦ by
    split_ifs with hj
    · subst hj
      rw [primalIter_apply_of_one_le A 0 0 0 ξ (by decide), hcol,
        primalLinSlope_of_two_le A 0 0 0 ξ le_rfl]
      simp [hp1 ξ, ha2, hATyBar1 ξ]
      norm_num
    · rw [primalIter_apply_of_ne A 0 0 0 ξ le_rfl hj, hx1 ξ j]
  have hxTil2 : ∀ ξ, primalAvg A 0 0 0 ξ 2 = primalIter A 0 0 0 ξ 2 := fun ξ ↦ by
    rw [primalAvg_of_two_le A 0 0 0 ξ (by decide) le_rfl, primalAvg_one, hA1, hA2, ha2]
    ext j; simp; ring
  have hsum_x2 : ∀ ξ, ∑ j : Fin 8, primalIter A 0 0 0 ξ 2 j = 7 / 256 := fun ξ ↦ by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ primalIter A 0 0 0 ξ 2 j)
      (Finset.mem_univ (ξ 2))
    have herase : ∑ j ∈ Finset.univ.erase (ξ 2), primalIter A 0 0 0 ξ 2 j = 7 / 256 := by
      calc
        ∑ j ∈ Finset.univ.erase (ξ 2), primalIter A 0 0 0 ξ 2 j
          = ∑ _ ∈ Finset.univ.erase (ξ 2), (1 / 256 : ℝ) :=
            Finset.sum_congr rfl fun j hj ↦ by
              rw [hx2 ξ j]; simp [Finset.ne_of_mem_erase hj]
        _ = 7 / 256 := by simp [Finset.card_erase_of_mem (Finset.mem_univ (ξ 2))]; norm_num
    have hself : primalIter A 0 0 0 ξ 2 (ξ 2) = 0 := by rw [hx2 ξ (ξ 2)]; simp
    linarith
  have hy2 : ∀ ξ, dualIter A 0 0 0 ξ 2 = (7 / 256 : ℝ) • onesVec 8 := fun ξ ↦ by
    rw [dualIter_eq_toEuclideanLin_primalAvg A 0 0 0 ξ (by decide), hxTil2 ξ]
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply, one_mul,
      WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
    exact hsum_x2 ξ
  have hnorm_ones : ‖onesVec 8‖ ^ 2 = 8 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp
  have hny2 : ∀ ξ, ‖(0 : EuclideanSpace ℝ (Fin 8)) - dualIter A 0 0 0 ξ 2‖ ^ 2 = 49 / 8192 :=
    fun ξ ↦ by rw [zero_sub, norm_neg, hy2 ξ, norm_smul, mul_pow, hnorm_ones]; norm_num
  have hny1 : ∀ ξ, ‖(0 : EuclideanSpace ℝ (Fin 8)) - dualIter A 0 0 0 ξ 1‖ ^ 2 = 1 / 128 :=
    fun ξ ↦ by rw [zero_sub, norm_neg, hy1 ξ, norm_smul, mul_pow, hnorm_ones]; norm_num
  have hdy2 : ∀ ξ, ‖dualIter A 0 0 0 ξ 2 - dualIter A 0 0 0 ξ 1‖ ^ 2 = 1 / 8192 := fun ξ ↦ by
    rw [hy2 ξ, hy1 ξ, ← sub_smul, norm_smul, mul_pow, hnorm_ones]; norm_num
  have hlx1 : ∀ ξ, lambdaNormSq A (0 - primalIter A 0 0 0 ξ 1) = 1 / 1024 := fun ξ ↦ by
    rw [zero_sub, lambdaNormSq_neg, lambdaNormSq_def]
    simp [hcol, hx1 ξ]; norm_num
  have hlx2 : ∀ ξ, lambdaNormSq A (0 - primalIter A 0 0 0 ξ 2) = 7 / 8192 := fun ξ ↦ by
    rw [zero_sub, lambdaNormSq_neg, lambdaNormSq_def]
    have hsq : ∀ j, (primalIter A 0 0 0 ξ 2 j) ^ 2 = (1 / 256 : ℝ) * primalIter A 0 0 0 ξ 2 j :=
      fun j ↦ by rw [hx2 ξ j]; split_ifs <;> norm_num
    simp_rw [hcol, hsq, ← mul_assoc, ← Finset.mul_sum, hsum_x2 ξ]; norm_num
  have hip2 : ∀ ξ, ⟪A.toEuclideanLin (0 - primalIter A 0 0 0 ξ 2),
      dualIter A 0 0 0 ξ 2 - dualIter A 0 0 0 ξ 1⟫_ℝ = 7 / 8192 := fun ξ ↦ by
    rw [zero_sub, map_neg, ← hxTil2 ξ, ← dualIter_eq_toEuclideanLin_primalAvg A 0 0 0 ξ (by decide),
      hy2 ξ, hy1 ξ, ← sub_smul, inner_neg_left, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hnorm_ones]
    norm_num
  have hip1 : ∀ ξ, ⟪A.toEuclideanLin (0 - primalIter A 0 0 0 ξ 1),
      dualIter A 0 0 0 ξ 1 - dualIter A 0 0 0 ξ 0⟫_ℝ = -1 / 128 := fun ξ ↦ by
    rw [zero_sub, map_neg, ← primalAvg_one A 0 0 0 ξ,
      ← dualIter_eq_toEuclideanLin_primalAvg A 0 0 0 ξ le_rfl, dualIter_zero, sub_zero, hy1 ξ,
      inner_neg_left, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hnorm_ones]
    norm_num
  have hg1 : ∀ ξ, cumStepSeq 8 1 * gapEst A 0 0 0 ξ 1 0 0 = -7 / 8192 := fun ξ ↦ by
    rw [cumStepSeq_one_mul_gapEst_one A 0 0 0 ξ (by decide) rfl 0 0, phiZero_self, phiZero_def,
      sub_zero, sub_zero, ← lambdaNormSq_neg, ← zero_sub (primalIter A 0 0 0 ξ 1), hlx1 ξ, hny1 ξ,
      ha1, hA1, real_inner_comm, ← inner_toEuclideanLin_transpose A]
    have h0 : ⟪A.toEuclideanLin (primalIter A 0 0 0 ξ 1), dualIter A 0 0 0 ξ 1⟫_ℝ = 1 / 128 := by
      have h := hip1 ξ; rw [zero_sub, map_neg, inner_neg_left, dualIter_zero, sub_zero] at h
      linarith
    rw [h0]; norm_num
  have hg2 : ∀ ξ, cumStepSeq 8 2 * gapEst A 0 0 0 ξ 2 0 0 = -441 / 524288 := fun ξ ↦ by
    have hphi2 : phiEst A 0 0 0 ξ 2 (primalIter A 0 0 0 ξ 2) = -7 / 16384 := by
      have hself2 : primalIter A 0 0 0 ξ 2 (ξ 2) = 0 := by rw [hx2 ξ (ξ 2)]; simp
      have hsingle0 : EuclideanSpace.single (ξ 2) (0 : ℝ) = 0 := by ext; simp [PiLp.single_apply]
      rw [phiEst_of_two_le A 0 0 0 ξ le_rfl, hself2, hsingle0,
        inner_zero_right, mul_zero, add_zero, phiEst_one, phiZero_def, sub_zero,
        ← lambdaNormSq_neg, ← zero_sub (primalIter A 0 0 0 ξ 2), hlx2 ξ, ha1]
      have hin1 : ⟪Aᵀ.toEuclideanLin (0 : EuclideanSpace ℝ (Fin 8)) - onesVec 8,
          primalIter A 0 0 0 ξ 2⟫_ℝ = -7 / 256 := by
        rw [map_zero, zero_sub, inner_neg_left, inner_onesVec_left, hsum_x2 ξ]; norm_num
      rw [hin1]; norm_num
    have hpsi2 : psiEst A 0 0 0 ξ 2 (dualIter A 0 0 0 ξ 2) = (1 / 28 : ℝ) * (-399 / 16384) := by
      rw [psiEst_eq_cumStepSeq_mul_lagrangian A 0 0 0 ξ (by decide) (by decide),
        dualIter_eq_toEuclideanLin_primalAvg A 0 0 0 ξ (by decide), lagrangian_self_eq_scaledObj,
        scaledObj_def, ← dualIter_eq_toEuclideanLin_primalAvg A 0 0 0 ξ (by decide), hxTil2 ξ,
        inner_onesVec_left, hsum_x2 ξ, hA2]
      have hny2' : ‖dualIter A 0 0 0 ξ 2‖ ^ 2 = 49 / 8192 := by
        simpa [zero_sub, norm_neg] using hny2 ξ
      rw [hny2']; norm_num
    rw [gapEst_def, upperEst_def, lowerEst_def, hpsi2, hphi2, hlx2 ξ, hny2 ξ, phiZero_self, hA2]
    have hsum0 : ∑ i ∈ Finset.Icc 1 2, stepSeq 8 i *
        ⟪A.toEuclideanLin (0 : EuclideanSpace ℝ (Fin 8)),
          dualIter A 0 0 0 ξ i - dualExtrap A 0 0 0 ξ (i - 1)⟫_ℝ = 0 := by
      simp
    have hsum_y : ∑ i ∈ Finset.Icc 1 2, stepSeq 8 i * ‖dualIter A 0 0 0 ξ i‖ ^ 2 =
        1 / 4096 + 7 / 262144 := by
      have hIcc : Finset.Icc 1 2 = {1, 2} := rfl
      rw [hIcc, Finset.sum_pair (by decide), ha1, ha2]
      have hy1_sq : ‖dualIter A 0 0 0 ξ 1‖ ^ 2 = 1 / 128 := by
        simpa [zero_sub, norm_neg] using hny1 ξ
      have hy2_sq : ‖dualIter A 0 0 0 ξ 2‖ ^ 2 = 49 / 8192 := by
        simpa [zero_sub, norm_neg] using hny2 ξ
      rw [hy1_sq, hy2_sq]
      norm_num
    rw [hsum0, hsum_y]; norm_num
  refine ⟨by decide, hA_nd, zero_mem_optBox A, (map_zero _).symm, rfl, zero_mem_optBox A, ?_⟩
  simp_rw [hg2, hg1, hny2, hny1, hlx2, hlx1, hip2, hip1, hdy2, cumStepSeq_zero, mul_zero, zero_mul,
    add_zero, hA1, hA2, ha1, ha2, integral_iidCoordMeasure_const]
  norm_num

end Counterexamples

end Papers.arxiv_2203_03808
