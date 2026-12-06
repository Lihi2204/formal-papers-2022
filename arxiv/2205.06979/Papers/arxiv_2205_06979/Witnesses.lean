module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Ma, Jinlong Lei, Peng Yi, Jie Chen,
   "Distributed coordination for seeking the optimal Nash equilibrium of aggregative games",
   arXiv:2205.06979, https://arxiv.org/abs/2205.06979. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_06979.Convergence

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Analysis.Calculus.Gradient

/-!
# Benchmark Witnesses, Numerical EV Study Model, and Errata Counterexamples

Formalizes:
1. Joint non-vacuity benchmark (`benchmarkGameF`, `benchmarkSocialG`, `benchmarkMatrixW`)
   simultaneously satisfying all standing assumptions (`GameRegularity`, `GameMonotonicity`,
   `SocialCostAssumptions`, `GraphAssumptions`, `StepsizeAssumptions`, and `StepsizeCondition`),
   together with concrete end-to-end convergence to `optimalNE`.
2. Section IV EV charging game and social optimization model (`evGameCost`, `evSocialCost`,
   `evPaperParams`), including explicit counterexamples/discrepancies for the graph assumption,
   Proposition 2's forward-Euler contraction for merely monotone operators, the `max` vs `min` and
   `2 c_1 = 0` stepsize condition, the unweighted Euclidean 2-norm contraction claim in Main Theorem
   part (1), and Section IV's typo `b_1` vs `b_2` / matrix `U` factor `2/N` vs `1/N`.

## Main declarations

- **Joint non-vacuity and convergence witnesses**: `benchmarkGameF`, `benchmarkSocialG`,
  `benchmarkMatrixW`, `exists_joint_standing_assumptions_witness`,
  `tendsto_algIterates_benchmark_optimalNE`.
- **Errata counterexamples on genuine carriers**:
  - `bipartiteSwapMatrix_properties` (Assumption 4 missing aperiodicity / contraction),
  - `skewRotGameF` and `skewRotGameF_violates_naive_prop2` (Proposition 2 forward-Euler
    contraction `1 - γ_k η_k μ_g` fails for merely monotone `F`),
  - `stepsize_max_threshold_exceeds_inv_L` (`max` vs `min` in Eq. (16), `equilibrium0407.tex:732`),
  - `consensusCoupledG` and `consensusCoupledG_violates_unweighted_norm_part1` (unweighted
    2-norm inequality `‖Δ_{k+1}‖ ≤ (1 - 0.5 γ_k η_k μ_g) ‖Δ_k‖ + Θ Γ_{k-1}` fails for large
    `L_2 ‖W - I_N‖`).
- **Section IV EV charging model**: `evGameCost`, `evSocialCost`, `evPaperParams`.

## Source correspondence

Anchored to `equilibrium0407.tex`, Sections II–IV.

## Formalization Notes

See `README.md#formalization-notes` for full documentation of all verified mathematical
discrepancies corresponding to the counterexamples in this module.
-/

public section

open Filter Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2205_06979

private lemma hasGradientAt_half_norm_sq_sub {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (v u : E) :
    HasGradientAt (fun w : E ↦ (1 / 2 : ℝ) * ‖w - v‖ ^ 2) (u - v) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((TauCeti.hasGradientAt_norm_sq_sub v u).hasFDerivAt.const_mul
    (1 / 2 : ℝ)).congr_fderiv ?_
  ext z
  simp

/-! ### 1. Joint Non-Vacuity Benchmark Witness -/

section Benchmark

/-- Two-player coupled quadratic aggregative game $f_i(u, v) = \frac{1}{2} \|u - v\|^2$ on
`StrategySpace 1`, exhibiting a continuum of consensus Nash equilibria. -/
@[nolint defsWithUnderscore]
noncomputable def benchmarkGameF : Fin 2 → StrategySpace 1 → StrategySpace 1 → ℝ :=
  fun _ u v ↦ (1 / 2 : ℝ) * ‖u - v‖ ^ 2

/-- Two-player separable-plus-aggregate quadratic social cost
$g_i(u, v) = \frac{1}{2} \|u - d_i\|^2 + \frac{1}{2} \|v\|^2$ with targets `d_0 = 1`, `d_1 = 3`. -/
@[nolint defsWithUnderscore]
noncomputable def benchmarkSocialG : Fin 2 → StrategySpace 1 → StrategySpace 1 → ℝ :=
  fun i u v ↦
    (1 / 2 : ℝ) * ‖u - WithLp.toLp 2 ![if i = 0 then (1 : ℝ) else 3]‖ ^ 2 +
      (1 / 2 : ℝ) * ‖v‖ ^ 2

/-- Lazy symmetric doubly stochastic weight matrix `W = !![2/3, 1/3; 1/3, 2/3]` on `Fin 2`. -/
@[nolint defsWithUnderscore]
noncomputable def benchmarkMatrixW : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(2 / 3 : ℝ), 1 / 3; 1 / 3, 2 / 3]

private lemma partialGrad1_benchmarkGameF (u v : StrategySpace 1) :
    partialGrad1 (benchmarkGameF 0) u v = u - v :=
  (hasGradientAt_half_norm_sq_sub v u).gradient

private lemma partialGrad2_benchmarkGameF (u v : StrategySpace 1) :
    partialGrad2 (benchmarkGameF 0) u v = v - u := by
  rw [partialGrad2_def]
  have hrew : (fun w ↦ benchmarkGameF 0 u w) =
      fun w : StrategySpace 1 ↦ (1 / 2 : ℝ) * ‖w - u‖ ^ 2 := by
    ext1 w; simp [benchmarkGameF, norm_sub_rev]
  rw [hrew]
  exact (hasGradientAt_half_norm_sq_sub u v).gradient

private lemma gameMapXY_benchmarkGameF (x y : ProfileSpace 2 1) :
    gameMapXY benchmarkGameF x y = (1 / 2 : ℝ) • (x - y) := by
  ext i k
  have h1 : partialGrad1 (benchmarkGameF i) (x i) (y i) = x i - y i := by
    fin_cases i <;> exact partialGrad1_benchmarkGameF (x _) (y _)
  have h2 : partialGrad2 (benchmarkGameF i) (x i) (y i) = y i - x i := by
    fin_cases i <;> exact partialGrad2_benchmarkGameF (x _) (y _)
  simp only [gameMapXY_apply, h1, h2, PiLp.smul_apply, PiLp.sub_apply]
  norm_num; ring

private lemma gameMapF_benchmarkGameF (x : ProfileSpace 2 1) :
    gameMapF benchmarkGameF x = (1 / 2 : ℝ) • (x - repVec (avgVec x)) :=
  gameMapXY_benchmarkGameF x (repVec (avgVec x))

private lemma avgVec_fin_two {m : ℕ} (x : ProfileSpace 2 m) :
    avgVec x = (1 / 2 : ℝ) • (x 0 + x 1) := by
  rw [avgVec_def, Fin.sum_univ_two, smul_add]; norm_num

theorem benchmarkGameF_gameRegularity : GameRegularity benchmarkGameF := by
  refine ⟨by norm_num, fun i x ↦ ?_, fun i ↦ ?_⟩
  · have heq : (fun u : StrategySpace 1 ↦ benchmarkGameF i u (avgVec (replacePlayer x i u))) =
        fun u ↦ (1 / 8 : ℝ) * ‖u - x ⟨1 - i.val, by omega⟩‖ ^ 2 := by
      ext u
      have hsub : u - avgVec (replacePlayer x i u) =
          (1 / 2 : ℝ) • (u - x ⟨1 - i.val, by omega⟩) := by
        fin_cases i <;> rw [avgVec_fin_two] <;> simp <;> module
      simp only [benchmarkGameF, hsub, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow]
      ring
    rw [heq]
    have hsc : StrongConvexOn Set.univ (1 / 4 : ℝ)
        (fun u : StrategySpace 1 ↦ (1 / 8 : ℝ) * ‖u - x ⟨1 - i.val, by omega⟩‖ ^ 2) := by
      rw [strongConvexOn_iff_convex]
      have hsub : (fun u : StrategySpace 1 ↦
          (1 / 8 : ℝ) * ‖u - x ⟨1 - i.val, by omega⟩‖ ^ 2 - (1 / 4 : ℝ) / 2 * ‖u‖ ^ 2) =
          fun u ↦ (1 / 8 : ℝ) * ‖x ⟨1 - i.val, by omega⟩‖ ^ 2 -
            (1 / 4 : ℝ) * inner ℝ u (x ⟨1 - i.val, by omega⟩) := by
        ext u; rw [norm_sub_sq_real]; ring
      rw [hsub]
      refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, inner_add_left, real_inner_smul_left]
      rw [show a * ((1 / 8 : ℝ) * ‖x ⟨1 - i.val, by omega⟩‖ ^ 2 -
          (1 / 4 : ℝ) * inner ℝ u (x ⟨1 - i.val, by omega⟩)) +
        b * ((1 / 8 : ℝ) * ‖x ⟨1 - i.val, by omega⟩‖ ^ 2 -
          (1 / 4 : ℝ) * inner ℝ v (x ⟨1 - i.val, by omega⟩)) =
        (a + b) * ((1 / 8 : ℝ) * ‖x ⟨1 - i.val, by omega⟩‖ ^ 2) -
        (1 / 4 : ℝ) * (a * inner ℝ u (x ⟨1 - i.val, by omega⟩) +
          b * inner ℝ v (x ⟨1 - i.val, by omega⟩)) by ring, hab, one_mul]
    exact hsc.convexOn (fun r ↦ by positivity)
  · exact contDiff_const.mul ((contDiff_fst.sub contDiff_snd).norm_sq ℝ)

theorem benchmarkGameF_gameMonotonicity : GameMonotonicity benchmarkGameF 1 := by
  refine ⟨by norm_num, fun x _ y _ ↦ ?_, fun x x' ↦ ?_, fun x y x' y' ↦ ?_, ⟨0, ?_⟩⟩
  · rw [gameMapF_benchmarkGameF, gameMapF_benchmarkGameF,
      show (1 / 2 : ℝ) • (x - repVec (avgVec x)) - (1 / 2 : ℝ) • (y - repVec (avgVec y)) =
        (1 / 2 : ℝ) • ((x - y) - repVec (avgVec (x - y))) by
        simp only [avgVec_sub, repVec_sub]; module, real_inner_smul_left]
    have hsplit : x - y = ((x - y) - repVec (avgVec (x - y))) + repVec (avgVec (x - y)) := by abel
    have hinner : inner ℝ ((x - y) - repVec (avgVec (x - y))) (x - y) =
        ‖(x - y) - repVec (avgVec (x - y))‖ ^ 2 := by
      rw [show inner ℝ ((x - y) - repVec (avgVec (x - y))) (x - y) =
          inner ℝ ((x - y) - repVec (avgVec (x - y)))
            (((x - y) - repVec (avgVec (x - y))) + repVec (avgVec (x - y))) by rw [← hsplit],
        inner_add_right, inner_sub_repVec_avgVec_repVec, add_zero, real_inner_self_eq_norm_sq]
    rw [hinner]
    positivity
  · rw [gameMapF_benchmarkGameF, gameMapF_benchmarkGameF,
      show (1 / 2 : ℝ) • (x - repVec (avgVec x)) - (1 / 2 : ℝ) • (x' - repVec (avgVec x')) =
        (1 / 2 : ℝ) • ((x - x') - repVec (avgVec (x - x'))) by
        simp only [avgVec_sub, repVec_sub]; module,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [norm_sub_repVec_avgVec_le (x - x'), norm_nonneg (x - x')]
  · rw [gameMapXY_benchmarkGameF, gameMapXY_benchmarkGameF,
      show (1 / 2 : ℝ) • (x - y) - (1 / 2 : ℝ) • (x' - y') =
        (1 / 2 : ℝ) • ((x - x') - (y - y')) by module,
      norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    linarith [norm_sub_le (x - x') (y - y'), norm_nonneg (x - x'), norm_nonneg (y - y')]
  · intro i u; simp [benchmarkGameF]

private lemma benchmarkSocialG_strongConvex :
    StrongConvexOn Set.univ (1 : ℝ) (socialCost benchmarkSocialG) := by
  rw [strongConvexOn_iff_convex]
  let d : Fin 2 → StrategySpace 1 := fun i ↦ WithLp.toLp 2 ![if i = 0 then (1 : ℝ) else 3]
  have heq : (fun x : ProfileSpace 2 1 ↦ socialCost benchmarkSocialG x - (1 / 2 : ℝ) * ‖x‖ ^ 2) =
      fun x ↦ ((1 / 2 : ℝ) * ∑ i : Fin 2, ‖d i‖ ^ 2 - ∑ i : Fin 2, inner ℝ (x i) (d i)) +
        ‖avgVec x‖ ^ 2 := by
    ext x
    have hterm : ∀ i : Fin 2, (1 / 2 : ℝ) * ‖x i - d i‖ ^ 2 =
        (1 / 2 : ℝ) * ‖x i‖ ^ 2 + (1 / 2 : ℝ) * ‖d i‖ ^ 2 - inner ℝ (x i) (d i) := fun i ↦ by
      rw [norm_sub_sq_real]; ring
    have hsc_eq : socialCost benchmarkSocialG x =
        (∑ i : Fin 2, (1 / 2 : ℝ) * ‖x i - d i‖ ^ 2) + 2 * ((1 / 2 : ℝ) * ‖avgVec x‖ ^ 2) := by
      simp only [socialCost_def, benchmarkSocialG, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul]
      rfl
    rw [hsc_eq, PiLp.norm_sq_eq_of_L2 (x := x)]
    simp_rw [hterm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [heq]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hconv_avg : ‖avgVec (a • x + b • y)‖ ^ 2 ≤ a * ‖avgVec x‖ ^ 2 + b * ‖avgVec y‖ ^ 2 := by
    rw [avgVec_add, avgVec_smul, avgVec_smul]
    have hle : ‖a • avgVec x + b • avgVec y‖ ≤ a * ‖avgVec x‖ + b * ‖avgVec y‖ := by
      calc ‖a • avgVec x + b • avgVec y‖
          ≤ ‖a • avgVec x‖ + ‖b • avgVec y‖ := norm_add_le _ _
        _ = a * ‖avgVec x‖ + b * ‖avgVec y‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hsq2 : (a * ‖avgVec x‖ + b * ‖avgVec y‖) ^ 2 ≤
        a * ‖avgVec x‖ ^ 2 + b * ‖avgVec y‖ ^ 2 := by
      have hpos : 0 ≤ a * b * (‖avgVec x‖ - ‖avgVec y‖) ^ 2 := by positivity
      nlinarith
    exact hsq1.trans hsq2
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, inner_add_left,
    real_inner_smul_left, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show a * ((1 / 2 : ℝ) * ∑ i, ‖d i‖ ^ 2 - ∑ i, inner ℝ (x i) (d i) + ‖avgVec x‖ ^ 2) +
      b * ((1 / 2 : ℝ) * ∑ i, ‖d i‖ ^ 2 - ∑ i, inner ℝ (y i) (d i) + ‖avgVec y‖ ^ 2) =
    (a + b) * ((1 / 2 : ℝ) * ∑ i, ‖d i‖ ^ 2) -
      (a * ∑ i, inner ℝ (x i) (d i) + b * ∑ i, inner ℝ (y i) (d i)) +
      (a * ‖avgVec x‖ ^ 2 + b * ‖avgVec y‖ ^ 2) by ring, hab, one_mul]
  linarith

private noncomputable def benchmarkTargets : ProfileSpace 2 1 :=
  WithLp.toLp 2 fun i ↦ WithLp.toLp 2 ![if i = 0 then (1 : ℝ) else 3]

private lemma quadTargetSocialG_assumptions (d : ProfileSpace 2 1)
    (hsc : StrongConvexOn Set.univ (1 : ℝ)
      (socialCost (fun i u v ↦ (1 / 2 : ℝ) * ‖u - d i‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2))) :
    SocialCostAssumptions
      (fun i u v ↦ (1 / 2 : ℝ) * ‖u - d i‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2) 1 2 1 := by
  let g : Fin 2 → StrategySpace 1 → StrategySpace 1 → ℝ :=
    fun i u v ↦ (1 / 2 : ℝ) * ‖u - d i‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2
  have hg1 : ∀ i u v, partialGrad1 (g i) u v = u - d i := fun i u v ↦ by
    rw [partialGrad1_def]
    have hga : HasGradientAt
        (fun w : StrategySpace 1 ↦ (1 / 2 : ℝ) * ‖w - d i‖ ^ 2 + (1 / 2 : ℝ) * ‖v‖ ^ 2)
        (u - d i) u := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine ((hasGradientAt_half_norm_sq_sub (d i) u).hasFDerivAt.add
        (hasGradientAt_const u ((1 / 2 : ℝ) * ‖v‖ ^ 2)).hasFDerivAt).congr_fderiv ?_
      ext z
      simp
    exact hga.gradient
  have hg2 : ∀ i u v, partialGrad2 (g i) u v = v := fun i u v ↦ by
    rw [partialGrad2_def]
    have hrew : (fun w ↦ g i u w) =
        fun w ↦ (1 : ℝ) / 2 * ‖w‖ ^ 2 + (1 / 2 : ℝ) * ‖u - d i‖ ^ 2 := by
      ext1 w; dsimp [g]; ring
    rw [hrew]
    simpa [one_smul] using
      (TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ)
        ((1 / 2 : ℝ) * ‖u - d i‖ ^ 2) v).gradient
  have hsgrad2 : ∀ x y, stackPartialGrad2 g x y = y := fun x y ↦ by
    ext i k; simp [stackPartialGrad2_apply, hg2]
  have hsxy : ∀ x y, socialGradXY g x y = x - d + repVec (avgVec y) := fun x y ↦ by
    ext i k
    simp [socialGradXY_apply, hg1, hg2, avgVec_def]
  have hsg : ∀ x, socialGradG g x = x - d + repVec (avgVec x) := fun x ↦ by
    simpa [socialGradG_def] using hsxy x (repVec (avgVec x))
  refine ⟨one_pos, by norm_num, by norm_num, fun i ↦ ?_, hsc,
    fun x x' ↦ ?_, fun x y x' y' ↦ ?_, fun x y x' y' ↦ ?_⟩
  · have hunc : Function.uncurry (g i) =
        fun p : StrategySpace 1 × StrategySpace 1 ↦
          (1 / 2 : ℝ) * ‖p.1 - d i‖ ^ 2 + (1 / 2 : ℝ) * ‖p.2‖ ^ 2 := rfl
    rw [hunc]
    exact (contDiff_const.mul ((contDiff_fst.sub contDiff_const).norm_sq ℝ)).add
      (contDiff_const.mul (contDiff_snd.norm_sq ℝ))
  · rw [hsg x, hsg x']
    have heq : (x - d + repVec (avgVec x)) - (x' - d + repVec (avgVec x')) =
        (x - x') + repVec (avgVec (x - x')) := by
      rw [avgVec_sub, repVec_sub]; abel
    rw [heq]
    have hbd : ‖repVec (avgVec (x - x'))‖ ≤ ‖x - x'‖ := norm_repVec_avgVec_le (x - x')
    have htri := norm_add_le (x - x') (repVec (avgVec (x - x')))
    linarith [norm_nonneg (x - x')]
  · rw [hsxy x y, hsxy x' y']
    have heq : (x - d + repVec (avgVec y)) - (x' - d + repVec (avgVec y')) =
        (x - x') + repVec (avgVec (y - y')) := by
      rw [avgVec_sub, repVec_sub]; abel
    rw [heq]
    have hbd : ‖repVec (avgVec (y - y'))‖ ≤ ‖y - y'‖ := norm_repVec_avgVec_le (y - y')
    have htri := norm_add_le (x - x') (repVec (avgVec (y - y')))
    linarith [norm_nonneg (x - x'), norm_nonneg (y - y')]
  · rw [hsgrad2 x y, hsgrad2 x' y', one_mul]; linarith [norm_nonneg (x - x')]

theorem benchmarkSocialG_assumptions : SocialCostAssumptions benchmarkSocialG 1 2 1 :=
  quadTargetSocialG_assumptions benchmarkTargets benchmarkSocialG_strongConvex

private lemma norm_kronIdCLM_finTwo_le {m : ℕ} (A : Matrix (Fin 2) (Fin 2) ℝ) {r : ℝ}
    (hr : 0 ≤ r) (hsum : ∑ i : Fin 2, ∑ j : Fin 2, A i j ^ 2 = r ^ 2) :
    ‖Matrix.kronIdCLM (E := StrategySpace m) A‖ ≤ r := by
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun x ↦ ?_
  rw [Matrix.kronIdCLM_apply]
  have hsq : ‖Matrix.kronIdMap (E := StrategySpace m) A x‖ ^ 2 ≤ (r * ‖x‖) ^ 2 := by
    conv_lhs => rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    rw [mul_pow, ← hsum, PiLp.norm_sq_eq_of_L2 (x := x), Fin.sum_univ_two]
    simp only [Matrix.kronIdMap_apply, Fin.sum_univ_two, Fin.isValue]
    have h0 : ‖A 0 0 • x 0 + A 0 1 • x 1‖ ^ 2 ≤
        (A 0 0 ^ 2 + A 0 1 ^ 2) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
      have htri : ‖A 0 0 • x 0 + A 0 1 • x 1‖ ≤ |A 0 0| * ‖x 0‖ + |A 0 1| * ‖x 1‖ := by
        simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (A 0 0 • x 0) (A 0 1 • x 1)
      have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs : 0 ≤ (|A 0 0| * ‖x 1‖ - |A 0 1| * ‖x 0‖) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (A 0 0), sq_abs (A 0 1)]
    have h1 : ‖A 1 0 • x 0 + A 1 1 • x 1‖ ^ 2 ≤
        (A 1 0 ^ 2 + A 1 1 ^ 2) * (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2) := by
      have htri : ‖A 1 0 • x 0 + A 1 1 • x 1‖ ≤ |A 1 0| * ‖x 0‖ + |A 1 1| * ‖x 1‖ := by
        simpa [norm_smul, Real.norm_eq_abs] using norm_add_le (A 1 0 • x 0) (A 1 1 • x 1)
      have h2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hcs : 0 ≤ (|A 1 0| * ‖x 1‖ - |A 1 1| * ‖x 0‖) ^ 2 := sq_nonneg _
      nlinarith [sq_abs (A 1 0), sq_abs (A 1 1)]
    linarith
  exact le_of_sq_le_sq hsq (mul_nonneg hr (norm_nonneg x))

theorem benchmarkMatrixW_graphAssumptions : GraphAssumptions 2 1 benchmarkMatrixW := by
  have hds : benchmarkMatrixW ∈ doublyStochastic ℝ (Fin 2) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [benchmarkMatrixW] <;> norm_num
    · fin_cases i <;> simp [benchmarkMatrixW, Fin.sum_univ_two] <;> norm_num
    · fin_cases j <;> simp [benchmarkMatrixW, Fin.sum_univ_two] <;> norm_num
  have hconn : (supportGraph benchmarkMatrixW).Connected := by
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun w ↦ ?_⟩
    fin_cases w
    · exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable ⟨by decide, by simp [benchmarkMatrixW],
        by simp [benchmarkMatrixW]⟩
  have hundir : ∀ i j : Fin 2, 0 < benchmarkMatrixW i j ↔ 0 < benchmarkMatrixW j i := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [benchmarkMatrixW]
  have hcontr : ‖Matrix.kronIdCLM (E := StrategySpace 1)
      (benchmarkMatrixW - Matrix.completeConsensus (Fin 2))‖ < 1 := by
    have hbd := norm_kronIdCLM_finTwo_le (m := 1)
      (benchmarkMatrixW - Matrix.completeConsensus (Fin 2)) (r := 1 / 3) (by norm_num) (by
        simp [benchmarkMatrixW, Matrix.completeConsensus_apply, Fin.sum_univ_two]; norm_num)
    linarith
  exact ⟨hundir, hconn, hds, hcontr⟩

/-- Joint non-vacuity witness: `benchmarkGameF`, `benchmarkSocialG`, `benchmarkMatrixW`, and
stepsize parameters `(1/2, 1/2, 2/3, 1/4)` satisfy all five standing assumption bundles
simultaneously. -/
theorem exists_joint_standing_assumptions_witness :
    GameRegularity benchmarkGameF ∧
      GameMonotonicity benchmarkGameF 1 ∧
      SocialCostAssumptions benchmarkSocialG 1 2 1 ∧
      GraphAssumptions 2 1 benchmarkMatrixW ∧
      StepsizeAssumptions (1 / 2) (1 / 2) (2 / 3) (1 / 4) :=
  ⟨benchmarkGameF_gameRegularity, benchmarkGameF_gameMonotonicity,
    benchmarkSocialG_assumptions, benchmarkMatrixW_graphAssumptions,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩⟩

/-- Concrete end-to-end convergence witness for `benchmarkGameF` and `benchmarkSocialG`: the
unique optimal Nash equilibrium is consensus at `(1, 1)` (the social-cost minimizer `(1, 3)`
projected to the consensus NE line is `((1 + 3)/2 / 2, ... ) = (1, 1)`), and Algorithm 1
converges to it. -/
theorem tendsto_algIterates_benchmark_optimalNE (x₀ : ProfileSpace 2 1) :
    Tendsto (fun k ↦ (algIterates benchmarkGameF benchmarkSocialG benchmarkMatrixW
      (stepsizeGamma (1 / 2) (2 / 3)) (stepsizeEta (1 / 2) (1 / 4)) x₀ k).x)
      atTop (𝓝 (optimalNE benchmarkGameF benchmarkSocialG)) :=
  tendsto_algIterates_optimalNE benchmarkGameF_gameRegularity benchmarkGameF_gameMonotonicity
    benchmarkSocialG_assumptions benchmarkMatrixW_graphAssumptions
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩ x₀

end Benchmark

/-! ### 2. Errata Counterexamples on Genuine Carriers -/

section ErrataWitnesses

/-- Bipartite swap matrix `!![0, 1; 1, 0]` on `Fin 2`, which is undirected, connected, and
doubly stochastic yet fails consensus contraction (`consensusFactor 1 bipartiteSwapMatrix = 1`). -/
@[nolint defsWithUnderscore]
def bipartiteSwapMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(0 : ℝ), 1; 1, 0]

/-- Counterexample showing why Assumption 4 requires strict consensus contraction `ρ < 1` (or
aperiodicity/self-loops): `bipartiteSwapMatrix` is undirected, connected, and doubly stochastic,
yet has consensus contraction factor `≥ 1`. -/
theorem bipartiteSwapMatrix_properties :
    (∀ i j, 0 < bipartiteSwapMatrix i j ↔ 0 < bipartiteSwapMatrix j i) ∧
      (supportGraph bipartiteSwapMatrix).Connected ∧
      bipartiteSwapMatrix ∈ doublyStochastic ℝ (Fin 2) ∧
      1 ≤ consensusFactor 1 bipartiteSwapMatrix := by
  refine ⟨fun i j ↦ ?_, ?_, ?_, ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [bipartiteSwapMatrix]
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨0, fun w ↦ ?_⟩
    fin_cases w
    · exact SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable ⟨by decide, by simp [bipartiteSwapMatrix],
        by simp [bipartiteSwapMatrix]⟩
  · rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [bipartiteSwapMatrix]
    · fin_cases i <;> simp [bipartiteSwapMatrix, Fin.sum_univ_two]
    · fin_cases j <;> simp [bipartiteSwapMatrix, Fin.sum_univ_two]
  · let e : StrategySpace 1 := WithLp.toLp 2 ![1]
    let v : ProfileSpace 2 1 := WithLp.toLp 2 ![e, -e]
    have he_norm : ‖e‖ = 1 := by simp [e, EuclideanSpace.norm_eq]
    have hv_norm : ‖v‖ = Real.sqrt 2 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), PiLp.norm_sq_eq_of_L2,
        Real.sq_sqrt (by norm_num), Fin.sum_univ_two]
      simp [v, he_norm]; norm_num
    have hact : Matrix.kronIdCLM (E := StrategySpace 1)
        (bipartiteSwapMatrix - Matrix.completeConsensus (Fin 2)) v = -v := by
      rw [Matrix.kronIdCLM_apply]
      ext i k
      fin_cases i
      · fin_cases k
        simp [Matrix.kronIdMap_apply, bipartiteSwapMatrix,
          Matrix.completeConsensus_apply, v, e, Fin.sum_univ_two]
        norm_num
      · fin_cases k
        simp [Matrix.kronIdMap_apply, bipartiteSwapMatrix,
          Matrix.completeConsensus_apply, v, e, Fin.sum_univ_two]
    have hle := (Matrix.kronIdCLM (E := StrategySpace 1)
      (bipartiteSwapMatrix - Matrix.completeConsensus (Fin 2))).le_opNorm v
    rw [hact, norm_neg, ← consensusFactor_def] at hle
    exact le_of_mul_le_mul_right (by simpa [one_mul] using hle) (by rw [hv_norm]; positivity)

/-- Two-player bilinear skew-symmetric aggregative game
$f_i(u, v) = 2 (u_0 v_1 - u_1 v_0)$ on `StrategySpace 2`, whose game map $F$ is skew-symmetric
and monotone (`⟨F x - F y, x - y⟩ = 0`) yet non-cocoercive. -/
@[nolint defsWithUnderscore]
noncomputable def skewRotGameF : Fin 2 → StrategySpace 2 → StrategySpace 2 → ℝ :=
  fun _ u v ↦ 2 * (u 0 * v 1 - u 1 * v 0)

/-- Separable quadratic social cost $g_i(u, v) = \frac{1}{2} \|u\|^2$ (`μ_g = 1`, `L_1 = 1`,
`L_2 = 0`). -/
@[nolint defsWithUnderscore]
noncomputable def sepQuadSocialG : Fin 2 → StrategySpace 2 → StrategySpace 2 → ℝ :=
  fun _ u _ ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2

private lemma partialGrad1_skewRotGameF (u v : StrategySpace 2) :
    partialGrad1 (skewRotGameF 0) u v = WithLp.toLp 2 ![2 * v 1, -2 * v 0] := by
  rw [partialGrad1_def]
  have hga : HasGradientAt (fun w : StrategySpace 2 ↦ 2 * (w 0 * v 1 - w 1 * v 0))
      (WithLp.toLp 2 ![2 * v 1, -2 * v 0]) u := by
    rw [hasGradientAt_iff_hasFDerivAt]
    let L : StrategySpace 2 →L[ℝ] ℝ :=
      { toFun := fun w ↦ 2 * (w 0 * v 1 - w 1 * v 0)
        map_add' := fun a b ↦ by simp; ring
        map_smul' := fun c a ↦ by simp; ring
        cont := by fun_prop }
    refine L.hasFDerivAt.congr_fderiv ?_
    ext h
    simp [L, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  exact hga.gradient

private lemma partialGrad2_skewRotGameF (u v : StrategySpace 2) :
    partialGrad2 (skewRotGameF 0) u v = WithLp.toLp 2 ![-2 * u 1, 2 * u 0] := by
  rw [partialGrad2_def]
  have hga : HasGradientAt (fun w : StrategySpace 2 ↦ 2 * (u 0 * w 1 - u 1 * w 0))
      (WithLp.toLp 2 ![-2 * u 1, 2 * u 0]) v := by
    rw [hasGradientAt_iff_hasFDerivAt]
    let L : StrategySpace 2 →L[ℝ] ℝ :=
      { toFun := fun w ↦ 2 * (u 0 * w 1 - u 1 * w 0)
        map_add' := fun a b ↦ by simp; ring
        map_smul' := fun c a ↦ by simp; ring
        cont := by fun_prop }
    refine L.hasFDerivAt.congr_fderiv ?_
    ext h
    simp [L, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  exact hga.gradient

private lemma skewRotGameF_gameRegularity : GameRegularity skewRotGameF := by
  refine ⟨by norm_num, fun i x ↦ ?_, fun i ↦ ?_⟩
  · have haff : (fun u : StrategySpace 2 ↦ skewRotGameF i u (avgVec (replacePlayer x i u))) =
        fun u ↦ u 0 * (x ⟨1 - i.val, by omega⟩) 1 - u 1 * (x ⟨1 - i.val, by omega⟩) 0 := by
      ext u
      have havg : avgVec (replacePlayer x i u) =
          (1 / 2 : ℝ) • (u + x ⟨1 - i.val, by omega⟩) := by
        fin_cases i
        · rw [avgVec_fin_two]
          exact congrArg ((1 / 2 : ℝ) • ·)
            (congrArg₂ (· + ·) (replacePlayer_self x 0 u)
              (replacePlayer_of_ne x (by decide : (1 : Fin 2) ≠ 0) u))
        · rw [avgVec_fin_two]
          rw [add_comm u]
          exact congrArg ((1 / 2 : ℝ) • ·)
            (congrArg₂ (· + ·) (replacePlayer_of_ne x (by decide : (0 : Fin 2) ≠ 1) u)
              (replacePlayer_self x 1 u))
      simp only [skewRotGameF, havg, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
      ring
    rw [haff]
    refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [show (a * u 0 + b * v 0) * (x ⟨1 - i.val, by omega⟩) 1 -
        (a * u 1 + b * v 1) * (x ⟨1 - i.val, by omega⟩) 0 =
      a * (u 0 * (x ⟨1 - i.val, by omega⟩) 1 - u 1 * (x ⟨1 - i.val, by omega⟩) 0) +
      b * (v 0 * (x ⟨1 - i.val, by omega⟩) 1 - v 1 * (x ⟨1 - i.val, by omega⟩) 0) by ring]
  · have hfun : Function.uncurry (skewRotGameF i) =
        fun p : StrategySpace 2 × StrategySpace 2 ↦ 2 * (p.1 0 * p.2 1 - p.1 1 * p.2 0) := rfl
    rw [hfun]
    let L₀ : StrategySpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 0
    let L₁ : StrategySpace 2 →L[ℝ] ℝ := EuclideanSpace.proj 1
    exact contDiff_const.mul
      (((L₀.contDiff.comp contDiff_fst).mul (L₁.contDiff.comp contDiff_snd)).sub
        ((L₁.contDiff.comp contDiff_fst).mul (L₀.contDiff.comp contDiff_snd)))

private lemma skewRotGameF_gameMonotonicity : GameMonotonicity skewRotGameF 3 := by
  have hxy : ∀ x y : ProfileSpace 2 2, ∀ i : Fin 2,
      gameMapXY skewRotGameF x y i =
        WithLp.toLp 2 ![2 * (y i) 1 - (x i) 1, -2 * (y i) 0 + (x i) 0] := fun x y i ↦ by
    have h1 : partialGrad1 (skewRotGameF i) (x i) (y i) =
        WithLp.toLp 2 ![2 * (y i) 1, -2 * (y i) 0] := by
      fin_cases i <;> exact partialGrad1_skewRotGameF (x _) (y _)
    have h2 : partialGrad2 (skewRotGameF i) (x i) (y i) =
        WithLp.toLp 2 ![-2 * (x i) 1, 2 * (x i) 0] := by
      fin_cases i <;> exact partialGrad2_skewRotGameF (x _) (y _)
    ext k
    fin_cases k
    · simp [gameMapXY_apply, h1, h2]; ring
    · simp [gameMapXY_apply, h1, h2]
  have hF : ∀ x : ProfileSpace 2 2, ∀ i : Fin 2,
      gameMapF skewRotGameF x i =
        WithLp.toLp 2 ![(x ⟨1 - i.val, by omega⟩) 1, -(x ⟨1 - i.val, by omega⟩) 0] := fun x i ↦ by
    rw [gameMapF_def, hxy]
    ext k
    fin_cases i <;> fin_cases k <;> simp [avgVec_fin_two] <;> ring
  refine ⟨by norm_num, fun x _ y _ ↦ ?_, fun x x' ↦ ?_, fun x y x' y' ↦ ?_, ⟨0, ?_⟩⟩
  · rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, hF, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, star_trivial]
    simp; ring_nf; norm_num
  · have hnorm : ‖gameMapF skewRotGameF x - gameMapF skewRotGameF x'‖ = ‖x - x'‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [PiLp.sub_apply, hF, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
        Real.norm_eq_abs, sq_abs]
      simp; ring
    rw [hnorm]; linarith [norm_nonneg (x - x')]
  · have h1 : ‖gameMapXY skewRotGameF x y - gameMapXY skewRotGameF x' y'‖ ^ 2 ≤
        (‖x - x'‖ + 2 * ‖y - y'‖) ^ 2 := by
      have hsub : gameMapXY skewRotGameF x y - gameMapXY skewRotGameF x' y' =
          gameMapXY skewRotGameF (x - x') (y - y') := by
        ext i k; simp only [PiLp.sub_apply, hxy]; fin_cases k <;> simp <;> ring
      rw [hsub]
      have hdecomp : gameMapXY skewRotGameF (x - x') (y - y') =
          WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 ![-((x - x') i 1), (x - x') i 0]) +
            WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 ![2 * (y - y') i 1, -2 * (y - y') i 0]) := by
        ext i k; rw [hxy]; fin_cases k <;> simp <;> ring
      rw [hdecomp]
      have hn1 : ‖WithLp.toLp 2 (fun i : Fin 2 ↦
          WithLp.toLp 2 ![-((x - x') i 1), (x - x') i 0])‖ = ‖x - x'‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2]
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; ring
      have hn2 : ‖WithLp.toLp 2 (fun i : Fin 2 ↦
          WithLp.toLp 2 ![2 * (y - y') i 1, -2 * (y - y') i 0])‖ = 2 * ‖y - y'‖ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), mul_pow, PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2]
        simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; ring
      have htri := norm_add_le
        (WithLp.toLp 2 (fun i : Fin 2 ↦ WithLp.toLp 2 ![-((x - x') i 1), (x - x') i 0]))
        (WithLp.toLp 2 (fun i : Fin 2 ↦ WithLp.toLp 2 ![2 * (y - y') i 1, -2 * (y - y') i 0]))
      rw [hn1, hn2] at htri
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hle : ‖gameMapXY skewRotGameF x y - gameMapXY skewRotGameF x' y'‖ ≤
        ‖x - x'‖ + 2 * ‖y - y'‖ :=
      le_of_sq_le_sq h1 (by positivity)
    linarith [norm_nonneg (x - x'), norm_nonneg (y - y')]
  · intro i u; fin_cases i <;> simp [skewRotGameF, avgVec_def, Fin.sum_univ_two] <;> linarith

/-- Counterexample to Proposition 2 as stated for `0 < γ₀ < 1 / (L_F + η₀ L_1)`:
for `skewRotGameF` (`L_F = 3`) and `sepQuadSocialG` (`μ_g = 1`, `L_1 = 1`, `L_2 = 0`) with
`W = benchmarkMatrixW` (`ρ = 1/3`), `γ₀ = 1/4 < 1 / (3 + 0.01)`, `η₀ = 0.01`, `a = 1/2`, `b = 1/4`,
every `C > 0` has an initial profile `x₀` such that `errorVec ... 2 0` strictly exceeds
`(gainHWith 1 3 1 1 0 benchmarkMatrixW 2 (γ 1) (η 1) *ᵥ errorVec ... 1 + biasVec ...) 0`. -/
theorem skewRotGameF_violates_naive_prop2 :
    GameRegularity skewRotGameF ∧
      GameMonotonicity skewRotGameF 3 ∧
      SocialCostAssumptions sepQuadSocialG 1 1 0 ∧
      GraphAssumptions 2 2 benchmarkMatrixW ∧
      StepsizeAssumptions (1 / 4) (1 / 100) (1 / 2) (1 / 4) ∧
      (1 / 4 : ℝ) < 1 / (3 + (1 / 100 : ℝ) * 1) ∧
      ∀ C > 0, ∃ x₀ : ProfileSpace 2 2,
        errorVec skewRotGameF sepQuadSocialG benchmarkMatrixW
          (stepsizeGamma (1 / 4) (1 / 2)) (stepsizeEta (1 / 100) (1 / 4)) x₀ 2 0 >
        (gainHWith 1 3 1 1 0 benchmarkMatrixW 2
            (stepsizeGamma (1 / 4) (1 / 2) 1) (stepsizeEta (1 / 100) (1 / 4) 1) *ᵥ
          errorVec skewRotGameF sepQuadSocialG benchmarkMatrixW
            (stepsizeGamma (1 / 4) (1 / 2)) (stepsizeEta (1 / 100) (1 / 4)) x₀ 1 +
          biasVec 3 1 1 0 C (stepsizeGamma (1 / 4) (1 / 2) 1)
            (stepsizeEta (1 / 100) (1 / 4) 1)
            (driftGamma (stepsizeEta (1 / 100) (1 / 4)) 1)) 0 := by
  have hsg : SocialCostAssumptions sepQuadSocialG 1 1 0 := by
    have hg1 : ∀ i u v, partialGrad1 (sepQuadSocialG i) u v = u := fun i u v ↦ by
      rw [partialGrad1_def]
      simpa [sepQuadSocialG] using (TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 u).gradient
    have hg2 : ∀ i u v, partialGrad2 (sepQuadSocialG i) u v = 0 := fun i u v ↦ by
      rw [partialGrad2_def]
      exact (hasGradientAt_const v ((1 / 2 : ℝ) * ‖u‖ ^ 2)).gradient
    have hsxy : ∀ x y, socialGradXY sepQuadSocialG x y = x := fun x y ↦ by
      ext i k; simp [socialGradXY_apply, hg1, hg2]
    have hsg_eq : ∀ x, socialGradG sepQuadSocialG x = x := fun x ↦ hsxy x _
    have hsc : StrongConvexOn Set.univ (1 : ℝ) (socialCost sepQuadSocialG) := by
      rw [strongConvexOn_iff_convex]
      have heq : (fun x : ProfileSpace 2 2 ↦
          socialCost sepQuadSocialG x - (1 / 2 : ℝ) * ‖x‖ ^ 2) = fun _ ↦ 0 := by
        ext x; simp [socialCost_def, sepQuadSocialG, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        ring
      rw [heq]; exact convexOn_const 0 convex_univ
    refine ⟨one_pos, zero_le_one, le_rfl, fun _ ↦ contDiff_const.mul (contDiff_fst.norm_sq ℝ),
      hsc, fun x x' ↦ ?_, fun x y x' y' ↦ ?_, fun x y x' y' ↦ ?_⟩
    · rw [hsg_eq x, hsg_eq x', one_mul]
    · rw [hsxy x y, hsxy x' y', one_mul]; linarith [norm_nonneg (y - y')]
    · have h0 : ∀ a b, stackPartialGrad2 sepQuadSocialG a b = 0 := fun a b ↦ by
        ext i k; simp [stackPartialGrad2_apply, hg2]
      rw [h0, h0, sub_self, norm_zero, zero_mul]
  have hgraph2 : GraphAssumptions 2 2 benchmarkMatrixW := by
    have hds := benchmarkMatrixW_graphAssumptions.doublyStochastic
    have hconn := benchmarkMatrixW_graphAssumptions.connected
    have hundir := benchmarkMatrixW_graphAssumptions.undirected
    have hcontr : ‖Matrix.kronIdCLM (E := StrategySpace 2)
        (benchmarkMatrixW - Matrix.completeConsensus (Fin 2))‖ < 1 := by
      have hbd := norm_kronIdCLM_finTwo_le (m := 2)
        (benchmarkMatrixW - Matrix.completeConsensus (Fin 2)) (r := 1 / 3) (by norm_num) (by
          simp [benchmarkMatrixW, Matrix.completeConsensus_apply, Fin.sum_univ_two]; norm_num)
      linarith
    exact ⟨hundir, hconn, hds, hcontr⟩
  have hsteps : StepsizeAssumptions (1 / 4) (1 / 100) (1 / 2) (1 / 4) :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  refine ⟨skewRotGameF_gameRegularity, skewRotGameF_gameMonotonicity, hsg, hgraph2, hsteps,
    by norm_num, fun C hC ↦ ?_⟩
  let γ := stepsizeGamma (1 / 4) (1 / 2)
  let η := stepsizeEta (1 / 100) (1 / 4)
  have htikh_zero : ∀ t > 0, tikhonovPt skewRotGameF sepQuadSocialG t = 0 := fun t ht ↦ by
    refine (eq_tikhonovPt_of_eq_zero skewRotGameF_gameMonotonicity hsg ht (x := 0) ?_).symm
    ext i k
    have h1 : partialGrad1 (skewRotGameF i) 0 0 = 0 := by
      fin_cases i
      · exact (partialGrad1_skewRotGameF 0 0).trans (by ext k; fin_cases k <;> simp)
      · exact (partialGrad1_skewRotGameF 0 0).trans (by ext k; fin_cases k <;> simp)
    have h2 : partialGrad2 (skewRotGameF i) 0 0 = 0 := by
      fin_cases i
      · exact (partialGrad2_skewRotGameF 0 0).trans (by ext k; fin_cases k <;> simp)
      · exact (partialGrad2_skewRotGameF 0 0).trans (by ext k; fin_cases k <;> simp)
    have h3 : partialGrad1 (sepQuadSocialG i) 0 0 = 0 := by
      rw [partialGrad1_def]
      simpa [sepQuadSocialG] using
        (TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 (0 : StrategySpace 2)).gradient
    have h4 : ∀ j : Fin 2, partialGrad2 (sepQuadSocialG j) 0 0 = 0 := fun j ↦ by
      rw [partialGrad2_def]
      exact (hasGradientAt_const (0 : StrategySpace 2) _).gradient
    simp [gameMapF_def, gameMapXY_apply, socialGradG_def, socialGradXY_apply,
      h1, h2, h3, h4 0, h4 1]
  have hx1_0 : tikhonovPt skewRotGameF sepQuadSocialG (η 0) = 0 :=
    htikh_zero (η 0) (stepsizeEta_pos hsteps 0)
  have hx1_1 : tikhonovPt skewRotGameF sepQuadSocialG (η 1) = 0 :=
    htikh_zero (η 1) (stepsizeEta_pos hsteps 1)
  have hγ1_pos : 0 < γ 1 := stepsizeGamma_pos hsteps 1
  let e₀ : StrategySpace 2 := WithLp.toLp 2 ![1, 0]
  let g0 := γ 0
  let e0 := η 0
  let g1 := γ 1
  let e1 := η 1
  have hg0_pos : 0 < g0 := stepsizeGamma_pos hsteps 0
  have he0_pos : 0 < e0 := stepsizeEta_pos hsteps 0
  have he1_pos : 0 < e1 := stepsizeEta_pos hsteps 1
  have hgap_pos : 0 < (Real.sqrt ((1 - g1 * e1) ^ 2 + g1 ^ 2) - (1 - g1 * e1)) *
      Real.sqrt ((1 - g0 * e0) ^ 2 + g0 ^ 2) := by
    have h1 : 1 - g1 * e1 < Real.sqrt ((1 - g1 * e1) ^ 2 + g1 ^ 2) := by
      have hsq : (1 - g1 * e1) ^ 2 < (1 - g1 * e1) ^ 2 + g1 ^ 2 := by
        linarith [sq_pos_of_pos hγ1_pos]
      exact Real.lt_sqrt_of_sq_lt hsq
    have h2 : 0 < Real.sqrt ((1 - g0 * e0) ^ 2 + g0 ^ 2) := Real.sqrt_pos.mpr (by positivity)
    exact mul_pos (sub_pos.mpr h1) h2
  have hdg_nn : 0 ≤ driftGamma η 1 := driftGamma_nonneg η 1
  let M : ℝ := (C * driftGamma η 1 + 1) /
    ((Real.sqrt ((1 - g1 * e1) ^ 2 + g1 ^ 2) - (1 - g1 * e1)) *
      Real.sqrt ((1 - g0 * e0) ^ 2 + g0 ^ 2)) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let R : StrategySpace 2 →ₗ[ℝ] StrategySpace 2 :=
    { toFun := fun u ↦ WithLp.toLp 2 ![u 1, -u 0]
      map_add' := fun u v ↦ by ext k; fin_cases k <;> simp; ring
      map_smul' := fun c u ↦ by ext k; fin_cases k <;> simp }
  have hR_orth : ∀ u : StrategySpace 2, inner ℝ u (R u) = 0 := fun u ↦ by
    simp [R, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
  have hR_norm : ∀ u : StrategySpace 2, ‖R u‖ = ‖u‖ := fun u ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [R]; ring
  have hstep_cons : ∀ (t s : ℝ) (u : StrategySpace 2),
      algStep skewRotGameF sepQuadSocialG benchmarkMatrixW t s
        ⟨repVec u, repVec u, 0⟩ =
      ⟨repVec ((1 - t * s) • u - t • R u),
       repVec ((1 - t * s) • u - t • R u), 0⟩ := fun t s u ↦ by
    have hxy : gameMapXY skewRotGameF (repVec u) (repVec u) = repVec (R u) := by
      ext i k
      have h1 : partialGrad1 (skewRotGameF i) u u = WithLp.toLp 2 ![2 * u 1, -2 * u 0] := by
        fin_cases i <;> exact partialGrad1_skewRotGameF u u
      have h2 : partialGrad2 (skewRotGameF i) u u = WithLp.toLp 2 ![-2 * u 1, 2 * u 0] := by
        fin_cases i <;> exact partialGrad2_skewRotGameF u u
      fin_cases k <;> simp [gameMapXY_apply, repVec_apply, h1, h2, R] <;> ring
    have hg1 : stackPartialGrad1 sepQuadSocialG (repVec u) (repVec u) = repVec u := by
      ext i k
      have h1 : partialGrad1 (sepQuadSocialG i) u u = u := by
        rw [partialGrad1_def]
        simpa [sepQuadSocialG] using (TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 u).gradient
      simp [stackPartialGrad1_apply, repVec_apply, h1]
    have hg2 : ∀ a b : ProfileSpace 2 2, stackPartialGrad2 sepQuadSocialG a b = 0 := fun a b ↦ by
      ext i k
      have h2 : partialGrad2 (sepQuadSocialG i) (a i) (b i) = 0 := by
        rw [partialGrad2_def]
        exact (hasGradientAt_const (b i) ((1 / 2 : ℝ) * ‖a i‖ ^ 2)).gradient
      simp [stackPartialGrad2_apply, h2]
    have hW_rep : ∀ w : StrategySpace 2,
        Matrix.kronIdMap (E := StrategySpace 2) benchmarkMatrixW (repVec w) = repVec w := fun w ↦ by
      ext i k
      fin_cases i <;> simp [Matrix.kronIdMap_apply, repVec_apply, benchmarkMatrixW,
        Fin.sum_univ_two, ← add_smul] <;> norm_num
    have hx' : repVec u - t • (gameMapXY skewRotGameF (repVec u) (repVec u) +
          s • (stackPartialGrad1 sepQuadSocialG (repVec u) (repVec u) + 0)) =
        repVec ((1 - t * s) • u - t • R u) := by
      rw [hxy, hg1, add_zero]
      ext i k
      simp [repVec_apply, sub_smul]
      ring
    have hv' : Matrix.kronIdMap (E := StrategySpace 2) benchmarkMatrixW (repVec u) +
          (repVec ((1 - t * s) • u - t • R u) - repVec u) =
        repVec ((1 - t * s) • u - t • R u) := by
      rw [hW_rep]; abel
    have hy' : Matrix.kronIdMap (E := StrategySpace 2) benchmarkMatrixW 0 +
          (stackPartialGrad2 sepQuadSocialG (repVec ((1 - t * s) • u - t • R u))
            (repVec ((1 - t * s) • u - t • R u)) -
           stackPartialGrad2 sepQuadSocialG (repVec u) (repVec u)) = 0 := by
      rw [map_zero, hg2, hg2, sub_self, add_zero]
    simp only [algStep_def, hx', hv', hy']
  have hnorm_step : ∀ (t s : ℝ) (u : StrategySpace 2),
      ‖(1 - t * s) • u - t • R u‖ = Real.sqrt ((1 - t * s) ^ 2 + t ^ 2) * ‖u‖ := fun t s u ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hR_norm,
      real_inner_smul_left, real_inner_smul_right, hR_orth, mul_zero, mul_zero,
      mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs, sq_abs]
    ring
  let x₀ : ProfileSpace 2 2 := repVec (M • e₀)
  let u1 := (1 - g0 * e0) • (M • e₀) - g0 • R (M • e₀)
  let u2 := (1 - g1 * e1) • u1 - g1 • R u1
  have hs0 : algIterates skewRotGameF sepQuadSocialG benchmarkMatrixW γ η x₀ 0 =
      ⟨repVec (M • e₀), repVec (M • e₀), 0⟩ := by
    simp only [algIterates_zero, algInit_def, x₀]
    congr 1; ext i k
    have h2 : partialGrad2 (sepQuadSocialG i) (M • e₀) (M • e₀) = 0 := by
      rw [partialGrad2_def]
      exact (hasGradientAt_const (M • e₀) ((1 / 2 : ℝ) * ‖M • e₀‖ ^ 2)).gradient
    simp [stackPartialGrad2_apply, repVec_apply, h2]
  have hs1 : algIterates skewRotGameF sepQuadSocialG benchmarkMatrixW γ η x₀ 1 =
      ⟨repVec u1, repVec u1, 0⟩ := by
    rw [algIterates_succ, hs0]
    exact hstep_cons g0 e0 (M • e₀)
  have hs2 : algIterates skewRotGameF sepQuadSocialG benchmarkMatrixW γ η x₀ 2 =
      ⟨repVec u2, repVec u2, 0⟩ := by
    rw [algIterates_succ, hs1]
    exact hstep_cons g1 e1 u1
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.norm_eq]
  have hu1_norm : ‖u1‖ = Real.sqrt ((1 - g0 * e0) ^ 2 + g0 ^ 2) * M := by
    rw [hnorm_step g0 e0 (M • e₀), norm_smul, Real.norm_of_nonneg hM_pos.le, he0_norm, mul_one]
  have hu2_norm : ‖u2‖ = Real.sqrt ((1 - g1 * e1) ^ 2 + g1 ^ 2) * ‖u1‖ := hnorm_step g1 e1 u1
  have hnorm_rep : ∀ w : StrategySpace 2,
      ‖repVec (N := 2) w‖ = Real.sqrt 2 * ‖w‖ := fun w ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, mul_pow, Real.sq_sqrt (by norm_num)]
    simp [repVec_apply]; ring
  have herr1_0 : errorVec skewRotGameF sepQuadSocialG benchmarkMatrixW γ η x₀ 1 0 =
      Real.sqrt 2 * ‖u1‖ := by
    simp [errorVec_def, hs1, hx1_0, hnorm_rep]
  have herr1_1 : errorVec skewRotGameF sepQuadSocialG benchmarkMatrixW γ η x₀ 1 1 = 0 := by
    simp [errorVec_def, hs1, avgVec_repVec, sub_self]
  have herr1_2 : errorVec skewRotGameF sepQuadSocialG benchmarkMatrixW γ η x₀ 1 2 = 0 := by
    simp [errorVec_def, hs1, avgVec_zero, repVec_zero]
  have herr2_0 : errorVec skewRotGameF sepQuadSocialG benchmarkMatrixW γ η x₀ 2 0 =
      Real.sqrt 2 * ‖u2‖ := by
    simp [errorVec_def, hs2, hx1_1, hnorm_rep]
  refine ⟨x₀, ?_⟩
  rw [herr2_0, hu2_norm]
  simp only [Pi.add_apply, gainHWith_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    biasVec_def, one_mul, mul_zero]
  dsimp [γ, η] at herr1_0 herr1_1 herr1_2
  rw [herr1_0, herr1_1, herr1_2, mul_zero, mul_zero, add_zero, add_zero]
  change Real.sqrt 2 * (Real.sqrt ((1 - g1 * e1) ^ 2 + g1 ^ 2) * ‖u1‖) >
    (1 - g1 * e1 * 1) * (Real.sqrt 2 * ‖u1‖) + (C / 1) * driftGamma η 1
  have hsqrt2_ge : 1 ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  have hM_gt : C * driftGamma η 1 <
      (Real.sqrt ((1 - g1 * e1) ^ 2 + g1 ^ 2) - (1 - g1 * e1)) *
        Real.sqrt ((1 - g0 * e0) ^ 2 + g0 ^ 2) * M := by
    have heq := (div_lt_iff₀ hgap_pos).mp (show (C * driftGamma η 1 + 1) /
        ((Real.sqrt ((1 - g1 * e1) ^ 2 + g1 ^ 2) - (1 - g1 * e1)) *
          Real.sqrt ((1 - g0 * e0) ^ 2 + g0 ^ 2)) < M by dsimp [M]; linarith)
    linarith
  have hscale : Real.sqrt 2 * ((Real.sqrt ((1 - g1 * e1) ^ 2 + g1 ^ 2) - (1 - g1 * e1)) * ‖u1‖) >
      C * driftGamma η 1 := by
    rw [hu1_norm, ← mul_assoc]
    have hnonneg : 0 ≤ (Real.sqrt ((1 - g1 * e1) ^ 2 + g1 ^ 2) - (1 - g1 * e1)) *
        Real.sqrt ((1 - g0 * e0) ^ 2 + g0 ^ 2) * M := by
      have h1 : 1 - g1 * e1 < Real.sqrt ((1 - g1 * e1) ^ 2 + g1 ^ 2) :=
        Real.lt_sqrt_of_sq_lt (by linarith [sq_pos_of_pos hγ1_pos])
      exact mul_nonneg (mul_nonneg (sub_pos.mpr h1).le (Real.sqrt_nonneg _)) hM_pos.le
    calc C * driftGamma η 1
        < (Real.sqrt ((1 - g1 * e1) ^ 2 + g1 ^ 2) - (1 - g1 * e1)) *
            Real.sqrt ((1 - g0 * e0) ^ 2 + g0 ^ 2) * M := hM_gt
      _ ≤ Real.sqrt 2 * ((Real.sqrt ((1 - g1 * e1) ^ 2 + g1 ^ 2) - (1 - g1 * e1)) *
            Real.sqrt ((1 - g0 * e0) ^ 2 + g0 ^ 2) * M) :=
          le_mul_of_one_le_left hnonneg hsqrt2_ge
      _ = Real.sqrt 2 * (Real.sqrt ((1 - g1 * e1) ^ 2 + g1 ^ 2) - (1 - g1 * e1)) *
            (Real.sqrt ((1 - g0 * e0) ^ 2 + g0 ^ 2) * M) := by ring
  have hsplit : Real.sqrt 2 * (Real.sqrt ((1 - g1 * e1) ^ 2 + g1 ^ 2) * ‖u1‖) =
      Real.sqrt 2 * ((Real.sqrt ((1 - g1 * e1) ^ 2 + g1 ^ 2) - (1 - g1 * e1)) * ‖u1‖) +
        (1 - g1 * e1 * 1) * (Real.sqrt 2 * ‖u1‖) := by ring
  have hdiv1 : (C / 1) * driftGamma η 1 = C * driftGamma η 1 := by ring
  linarith [hscale, hsplit, hdiv1]

/-- Counterexample showing why Eq. (16) (`equilibrium0407.tex:732`) requires `min` rather than
`max`: with `benchmarkGameF`, `benchmarkSocialG`, `benchmarkMatrixW`, `η₀ = 1/100`, the third
threshold `(1 - ρ) / (η₀ μ_g + 4 L_2 η₀)` is `40/3 > 1`, so `γ₀ = 10` satisfies `γ₀ < max(...)`
yet exceeds `1 / (L_F + η₀ L_1)` and makes `1 - γ₀ η₀ μ_g < 0`. -/
theorem stepsize_max_threshold_exceeds_inv_L :
    let L_F : ℝ := 1
    let μ_g : ℝ := 1
    let L_1 : ℝ := 2
    let L_2 : ℝ := 1
    let η₀ : ℝ := 1 / 100
    let ρ : ℝ := consensusFactor 1 benchmarkMatrixW
    let t1 := 1 / (L_F + η₀ * L_1)
    let t3 := (1 - ρ) / (η₀ * μ_g + 4 * L_2 * η₀)
    10 < t3 ∧ t1 < 10 := by
  intro L_F μ_g L_1 L_2 η₀ ρ t1 t3
  have hρ_le : ρ ≤ 1 / 3 := norm_kronIdCLM_finTwo_le (m := 1)
    (benchmarkMatrixW - Matrix.completeConsensus (Fin 2)) (r := 1 / 3) (by norm_num) (by
      simp [benchmarkMatrixW, Matrix.completeConsensus_apply, Fin.sum_univ_two]; norm_num)
  refine ⟨?_, by dsimp only [t1, L_F, η₀, L_1]; norm_num⟩
  have hnum : (2 / 3 : ℝ) ≤ 1 - ρ := by linarith
  have hden : η₀ * μ_g + 4 * L_2 * η₀ = 1 / 20 := by dsimp only [η₀, μ_g, L_2]; norm_num
  have hlt : (10 : ℝ) < (2 / 3 : ℝ) / (1 / 20 : ℝ) := by norm_num
  have hdiv : (2 / 3 : ℝ) / (1 / 20 : ℝ) ≤ t3 := by
    dsimp only [t3]
    rw [hden]
    exact div_le_div_of_nonneg_right hnum (by norm_num)
  linarith

/-- Non-aperiodic lazy swap matrix `!![1/20, 19/20; 19/20, 1/20]` with `ρ = 0.9` and
`‖(W - 1) ⊗ I_1‖ = 1.9`, plus consensus-coupled social cost `g_i(u, v) = ½ u² + ½ L_2 (u - v)²`,
refuting the unweighted 2-norm inequality in Main Theorem part (1) when `L_2 ‖W - I_N‖` is large. -/
@[nolint defsWithUnderscore]
noncomputable def antiLazyMatrixW : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 / 20 : ℝ), 19 / 20; 19 / 20, 1 / 20]

/-- Consensus-coupled quadratic social cost $g_i(u, v) = \frac{1}{2} u^2 + \frac{L_2}{2} (u - v)^2$
with coupling constant `L_2`. -/
@[nolint defsWithUnderscore]
noncomputable def consensusCoupledG (L_2 : ℝ) : Fin 2 → StrategySpace 1 → StrategySpace 1 → ℝ :=
  fun _ u v ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2 + (L_2 / 2) * ‖u - v‖ ^ 2

private lemma antiLazyMatrixW_kronIdCLM_sub_one_le :
    ‖Matrix.kronIdCLM (E := StrategySpace 1) (antiLazyMatrixW - 1)‖ ≤ 2 := by
  have hbd := norm_kronIdCLM_finTwo_le (m := 1) (antiLazyMatrixW - 1) (r := 19 / 10) (by norm_num)
    (by simp [antiLazyMatrixW, Fin.sum_univ_two]; norm_num)
  linarith

private lemma antiLazyMatrixW_consensusFactor_le :
    consensusFactor 1 antiLazyMatrixW ≤ 9 / 10 := by
  rw [consensusFactor_def]
  exact norm_kronIdCLM_finTwo_le (m := 1)
    (antiLazyMatrixW - Matrix.completeConsensus (Fin 2)) (r := 9 / 10) (by norm_num) (by
      simp [antiLazyMatrixW, Matrix.completeConsensus_apply, Fin.sum_univ_two]; norm_num)

private lemma antiLazyMatrixW_consensusFactor_lt_one :
    consensusFactor 1 antiLazyMatrixW < 1 :=
  lt_of_le_of_lt antiLazyMatrixW_consensusFactor_le (by norm_num)

/-- Counterexample refuting Main Theorem part (1)'s unweighted Euclidean 2-norm contraction claim
(`equilibrium0407.tex:326, 739`): for `f = 0`, `g = consensusCoupledG 100`, `W = antiLazyMatrixW`,
and `(γ₀, η₀, a, b) = (10⁻⁷, 10⁻², 1/2, 1/4)`, all standing assumptions and `StepsizeCondition`
hold, yet for every `C > 0` there exists `x₀` violating the unweighted Euclidean 2-norm
inequality on `WithLp.toLp 2 (errorVec ...)` at `k = 1`. -/
theorem consensusCoupledG_violates_unweighted_norm_part1 :
    let f : Fin 2 → StrategySpace 1 → StrategySpace 1 → ℝ := fun _ _ _ ↦ 0
    let g := consensusCoupledG 100
    let γ₀ : ℝ := 1 / 10000000
    let η₀ : ℝ := 1 / 100
    GameRegularity f ∧
      GameMonotonicity f 0 ∧
      SocialCostAssumptions g 1 201 100 ∧
      GraphAssumptions 2 1 antiLazyMatrixW ∧
      StepsizeAssumptions γ₀ η₀ (1 / 2) (1 / 4) ∧
      StepsizeCondition 2 1 0 1 201 100 γ₀ η₀ antiLazyMatrixW ∧
      ∀ C > 0, ∃ x₀ : ProfileSpace 2 1,
        let γ := stepsizeGamma γ₀ (1 / 2)
        let η := stepsizeEta η₀ (1 / 4)
        let Θ := max 1 (max (2 * γ₀ * (0 + η₀ * 201)) (4 * 100 * γ₀ * (0 + η₀ * 201))) *
          Real.sqrt 3 * C / 1
        ‖WithLp.toLp 2 (errorVec f g antiLazyMatrixW γ η x₀ 2)‖ >
          (1 - 0.5 * γ 1 * η 1 * 1) *
              ‖WithLp.toLp 2 (errorVec f g antiLazyMatrixW γ η x₀ 1)‖ +
            Θ * driftGamma η 1 := by
  intro f g γ₀ η₀
  have hreg : GameRegularity f :=
    ⟨by norm_num, fun _ _ ↦ convexOn_const 0 convex_univ, fun _ ↦ contDiff_const⟩
  have hm : GameMonotonicity f 0 := by
    have hg0 : ∀ x y : ProfileSpace 2 1, gameMapXY f x y = 0 := fun x y ↦ by
      ext i k
      have h1 : partialGrad1 (f i) (x i) (y i) = 0 := by
        rw [partialGrad1_def]; exact (hasGradientAt_const (x i) 0).gradient
      have h2 : partialGrad2 (f i) (x i) (y i) = 0 := by
        rw [partialGrad2_def]; exact (hasGradientAt_const (y i) 0).gradient
      simp [gameMapXY_apply, h1, h2]
    have hF0 : ∀ x : ProfileSpace 2 1, gameMapF f x = 0 := fun x ↦ hg0 x _
    refine ⟨le_rfl, fun x _ y _ ↦ ?_, fun x x' ↦ ?_, fun x y x' y' ↦ ?_, ⟨0, fun _ _ ↦ le_rfl⟩⟩
    · simp [hF0]
    · simp [hF0]
    · simp [hg0]
  have hg1 : ∀ i u v, partialGrad1 (g i) u v = u + (100 : ℝ) • (u - v) := fun i u v ↦ by
    rw [partialGrad1_def]
    have hrew : (fun w ↦ g i w v) =
        fun w : StrategySpace 1 ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 + (50 : ℝ) * ‖w - v‖ ^ 2 := by
      ext1 w; simp [g, consensusCoupledG]; norm_num
    rw [hrew]
    have hga : HasGradientAt
        (fun w : StrategySpace 1 ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2 + (50 : ℝ) * ‖w - v‖ ^ 2)
        (u + (100 : ℝ) • (u - v)) u := by
      have ha : HasFDerivAt (fun w : StrategySpace 1 ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2)
          (InnerProductSpace.toDual ℝ (StrategySpace 1) u) u := by
        simpa using (TauCeti.hasGradientAt_mul_norm_sq_add (1 : ℝ) 0 u).hasFDerivAt
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (ha.add ((TauCeti.hasGradientAt_norm_sq_sub v u).hasFDerivAt.const_mul
        (50 : ℝ))).congr_fderiv ?_
      ext z
      simp; ring
    exact hga.gradient
  have hg2 : ∀ i u v, partialGrad2 (g i) u v = (100 : ℝ) • (v - u) := fun i u v ↦ by
    rw [partialGrad2_def]
    have hrew : (fun w ↦ g i u w) =
        fun w : StrategySpace 1 ↦ (50 : ℝ) * ‖w - u‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
      ext1 w; simp [g, consensusCoupledG, norm_sub_rev]; norm_num; ring
    rw [hrew]
    have hga : HasGradientAt
        (fun w : StrategySpace 1 ↦ (50 : ℝ) * ‖w - u‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ ^ 2)
        ((100 : ℝ) • (v - u)) v := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine (((TauCeti.hasGradientAt_norm_sq_sub u v).hasFDerivAt.const_mul
        (50 : ℝ)).add_const ((1 / 2 : ℝ) * ‖u‖ ^ 2)).congr_fderiv ?_
      ext z
      simp; ring
    exact hga.gradient
  have hsxy : ∀ x y, socialGradXY g x y =
      x + (100 : ℝ) • (x - y) + (100 : ℝ) • repVec (avgVec (y - x)) := fun x y ↦ by
    ext i k
    simp [socialGradXY_apply, hg1, hg2, avgVec_def]
    ring
  have hsg_eq : ∀ x, socialGradG g x =
      x + (100 : ℝ) • (x - repVec (avgVec x)) +
        (100 : ℝ) • repVec (avgVec (repVec (avgVec x) - x)) := fun x ↦ hsxy x _
  have hsg_simpl : ∀ x, socialGradG g x = x + (100 : ℝ) • (x - repVec (avgVec x)) := fun x ↦ by
    rw [hsg_eq]
    have havg : avgVec (repVec (avgVec x) - x) = 0 := by
      rw [avgVec_sub, avgVec_repVec, sub_self]
    rw [havg, repVec_zero, smul_zero, add_zero]
  have hg_assump : SocialCostAssumptions g 1 201 100 := by
    refine ⟨by norm_num, by norm_num, by norm_num, fun _ ↦ ?_, ?_, fun x x' ↦ ?_,
      fun x y x' y' ↦ ?_, fun x y x' y' ↦ ?_⟩
    · have hunc : Function.uncurry (g 0) =
          fun p : StrategySpace 1 × StrategySpace 1 ↦
            (1 / 2 : ℝ) * ‖p.1‖ ^ 2 + (100 / 2 : ℝ) * ‖p.1 - p.2‖ ^ 2 := rfl
      have hsame : ∀ i : Fin 2, Function.uncurry (g i) = Function.uncurry (g 0) := fun _ ↦ rfl
      rw [hsame, hunc]
      exact (contDiff_const.mul (contDiff_fst.norm_sq ℝ)).add
        (contDiff_const.mul ((contDiff_fst.sub contDiff_snd).norm_sq ℝ))
    · rw [strongConvexOn_iff_convex]
      have heq : (fun x : ProfileSpace 2 1 ↦ socialCost g x - ((1 : ℝ) / 2) * ‖x‖ ^ 2) =
          fun x ↦ (50 : ℝ) * (‖x 0 - avgVec x‖ ^ 2 + ‖x 1 - avgVec x‖ ^ 2) := by
        ext x
        simp only [socialCost_def, g, consensusCoupledG, Finset.sum_add_distrib,
          ← Finset.mul_sum, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        norm_num
      rw [heq]
      have hconv_term : ∀ i : Fin 2, ConvexOn ℝ Set.univ
          (fun x : ProfileSpace 2 1 ↦ ‖x i - avgVec x‖ ^ 2) := fun i ↦ by
        refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
        dsimp only
        have hlin : (a • x + b • y) i - avgVec (a • x + b • y) =
            a • (x i - avgVec x) + b • (y i - avgVec y) := by
          rw [avgVec_add, avgVec_smul, avgVec_smul]; simp [smul_sub]; module
        rw [hlin]
        have hle : ‖a • (x i - avgVec x) + b • (y i - avgVec y)‖ ≤
            a * ‖x i - avgVec x‖ + b * ‖y i - avgVec y‖ := by
          calc ‖a • (x i - avgVec x) + b • (y i - avgVec y)‖
              ≤ ‖a • (x i - avgVec x)‖ + ‖b • (y i - avgVec y)‖ := norm_add_le _ _
            _ = a * ‖x i - avgVec x‖ + b * ‖y i - avgVec y‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hle 2
        have hsq2 : (a * ‖x i - avgVec x‖ + b * ‖y i - avgVec y‖) ^ 2 ≤
            a * ‖x i - avgVec x‖ ^ 2 + b * ‖y i - avgVec y‖ ^ 2 := by
          have hpos : 0 ≤ a * b * (‖x i - avgVec x‖ - ‖y i - avgVec y‖) ^ 2 := by positivity
          nlinarith
        exact hsq1.trans hsq2
      exact ConvexOn.smul (by norm_num : (0 : ℝ) ≤ 50)
        ((hconv_term 0).add (hconv_term 1))
    · rw [hsg_simpl, hsg_simpl]
      have heq : (x + (100 : ℝ) • (x - repVec (avgVec x))) -
            (x' + (100 : ℝ) • (x' - repVec (avgVec x'))) =
          (x - x') + (100 : ℝ) • ((x - x') - repVec (avgVec (x - x'))) := by
        rw [avgVec_sub, repVec_sub]; module
      rw [heq]
      have h1 : ‖(100 : ℝ) • ((x - x') - repVec (avgVec (x - x')))‖ ≤ 100 * ‖x - x'‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left
          (norm_sub_repVec_avgVec_le (N := 2) (m := 1) (x - x')) (by norm_num)
      calc ‖(x - x') + (100 : ℝ) • ((x - x') - repVec (avgVec (x - x')))‖
          ≤ ‖x - x'‖ + ‖(100 : ℝ) • ((x - x') - repVec (avgVec (x - x')))‖ := norm_add_le _ _
        _ ≤ 201 * ‖x - x'‖ := by linarith [norm_nonneg (x - x')]
    · rw [hsxy, hsxy]
      have h1 : ‖(100 : ℝ) • ((x - x') - (y - y'))‖ ≤ 100 * (‖x - x'‖ + ‖y - y'‖) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by norm_num)
      have h2 : ‖(100 : ℝ) • repVec (N := 2) (avgVec ((y - y') - (x - x')))‖ ≤
          100 * (‖x - x'‖ + ‖y - y'‖) := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact (norm_repVec_avgVec_le (N := 2) (m := 1) ((y - y') - (x - x'))).trans (by
          rw [norm_sub_rev]; exact norm_sub_le _ _)
      have heq : (x + (100 : ℝ) • (x - y) + (100 : ℝ) • repVec (avgVec (y - x))) -
            (x' + (100 : ℝ) • (x' - y') + (100 : ℝ) • repVec (avgVec (y' - x'))) =
          (x - x') + (100 : ℝ) • ((x - x') - (y - y')) +
            (100 : ℝ) • repVec (avgVec ((y - y') - (x - x'))) := by
        simp only [avgVec_sub, repVec_sub, smul_sub]
        abel
      rw [heq]
      calc ‖(x - x') + (100 : ℝ) • ((x - x') - (y - y')) +
              (100 : ℝ) • repVec (avgVec ((y - y') - (x - x')))‖
          ≤ ‖(x - x') + (100 : ℝ) • ((x - x') - (y - y'))‖ +
              ‖(100 : ℝ) • repVec (avgVec ((y - y') - (x - x')))‖ := norm_add_le _ _
        _ ≤ (‖x - x'‖ + ‖(100 : ℝ) • ((x - x') - (y - y'))‖) +
              ‖(100 : ℝ) • repVec (avgVec ((y - y') - (x - x')))‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ ≤ ‖x - x'‖ + 100 * (‖x - x'‖ + ‖y - y'‖) + 100 * (‖x - x'‖ + ‖y - y'‖) := by
            linarith [h1, h2]
        _ = 201 * ‖x - x'‖ + 200 * ‖y - y'‖ := by ring
        _ ≤ 201 * (‖x - x'‖ + ‖y - y'‖) := by linarith [norm_nonneg (y - y')]
    · have hdiff : stackPartialGrad2 g x y - stackPartialGrad2 g x' y' =
          (100 : ℝ) • ((y - y') - (x - x')) := by
        ext i k; simp [stackPartialGrad2_apply, hg2]; ring
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq (add_comm _ _)) (by norm_num)
  have hgraph : GraphAssumptions 2 1 antiLazyMatrixW := by
    have hds : antiLazyMatrixW ∈ doublyStochastic ℝ (Fin 2) := by
      rw [mem_doublyStochastic_iff_sum]
      refine ⟨fun i j ↦ ?_, fun i ↦ ?_, fun j ↦ ?_⟩
      · fin_cases i <;> fin_cases j <;> simp [antiLazyMatrixW] <;> norm_num
      · fin_cases i <;> simp [antiLazyMatrixW, Fin.sum_univ_two] <;> norm_num
      · fin_cases j <;> simp [antiLazyMatrixW, Fin.sum_univ_two] <;> norm_num
    have hconn : (supportGraph antiLazyMatrixW).Connected := by
      rw [SimpleGraph.connected_iff_exists_forall_reachable]
      refine ⟨0, fun w ↦ ?_⟩
      fin_cases w
      · exact SimpleGraph.Reachable.rfl
      · exact SimpleGraph.Adj.reachable ⟨by decide, by simp [antiLazyMatrixW],
          by simp [antiLazyMatrixW]⟩
    have hundir : ∀ i j : Fin 2, 0 < antiLazyMatrixW i j ↔ 0 < antiLazyMatrixW j i :=
      fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [antiLazyMatrixW]
    exact ⟨hundir, hconn, hds, antiLazyMatrixW_consensusFactor_lt_one⟩
  have hsteps : StepsizeAssumptions γ₀ η₀ (1 / 2) (1 / 4) :=
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  have hscond : StepsizeCondition 2 1 0 1 201 100 γ₀ η₀ antiLazyMatrixW := by
    have hρ_le := antiLazyMatrixW_consensusFactor_le
    have hρ_nn := consensusFactor_nonneg (N := 2) 1 antiLazyMatrixW
    have hw_le := antiLazyMatrixW_kronIdCLM_sub_one_le
    have hw_nn : 0 ≤ ‖Matrix.kronIdCLM (E := StrategySpace 1) (antiLazyMatrixW - 1)‖ :=
      norm_nonneg _
    refine ⟨by norm_num, by dsimp [γ₀, η₀]; norm_num, ?_, ?_, ?_⟩
    · dsimp [γ₀, η₀]; linarith
    · dsimp [γ₀, η₀]; linarith
    · have hc1 : quadCoeffC1 0 1 201 100 η₀ ≤ 35 := by
        rw [quadCoeffC1_def]; dsimp [η₀]; norm_num
      have hc2 : quadCoeffC2 0 1 201 100 antiLazyMatrixW 1 η₀ ≤ 17 := by
        rw [quadCoeffC2_def]; dsimp [η₀]
        linarith [hρ_le, hρ_nn, hw_le, hw_nn]
      have hc3 : (1 / 800 : ℝ) ≤ quadCoeffC3 1 antiLazyMatrixW 1 := by
        rw [quadCoeffC3_def]
        nlinarith [hρ_le]
      dsimp [γ₀, η₀] at hc1 hc2 ⊢
      have h1 : quadCoeffC1 0 1 201 100 (1 / 100) * (1 / 10000000 : ℝ) ^ 2 ≤
          35 * (1 / 10000000 : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hc1 (by norm_num)
      have h2 : quadCoeffC2 0 1 201 100 antiLazyMatrixW 1 (1 / 100) * (1 / 10000000 : ℝ) ≤
          17 * (1 / 10000000 : ℝ) :=
        mul_le_mul_of_nonneg_right hc2 (by norm_num)
      have h3 : (1 / 800 : ℝ) * (1 / 100 : ℝ) ≤
          quadCoeffC3 1 antiLazyMatrixW 1 * (1 / 100 : ℝ) :=
        mul_le_mul_of_nonneg_right hc3 (by norm_num)
      norm_num at h1 h2 h3 ⊢
      linarith
  refine ⟨hreg, hm, hg_assump, hgraph, hsteps, hscond, fun C hC ↦ ?_⟩
  let e_ : ProfileSpace 2 1 := WithLp.toLp 2 ![WithLp.toLp 2 ![1], WithLp.toLp 2 ![-1]]
  have he_avg : avgVec e_ = 0 := by
    ext k; fin_cases k; simp [e_, avgVec_def, Fin.sum_univ_two]
  have he_norm : ‖e_‖ = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), PiLp.norm_sq_eq_of_L2,
      Real.sq_sqrt (by norm_num), Fin.sum_univ_two]
    simp [e_, EuclideanSpace.norm_sq_eq]; norm_num
  have he_W : Matrix.kronIdMap (E := StrategySpace 1) antiLazyMatrixW e_ = (-9 / 10 : ℝ) • e_ := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [Matrix.kronIdMap_apply, antiLazyMatrixW, e_, Fin.sum_univ_two] <;> norm_num
  have htikh_zero : ∀ s > 0, tikhonovPt f g s = 0 := fun s hs ↦ by
    have h0 : gameMapF f 0 + s • socialGradG g 0 = 0 := by
      have hf0 : gameMapF f 0 = 0 := by
        ext i k
        have h1 : partialGrad1 (f i) 0 0 = 0 := by
          rw [partialGrad1_def]; exact (hasGradientAt_const (0 : StrategySpace 1) 0).gradient
        have h2 : partialGrad2 (f i) 0 0 = 0 := by
          rw [partialGrad2_def]; exact (hasGradientAt_const (0 : StrategySpace 1) 0).gradient
        simp [gameMapF_def, gameMapXY_apply, h1, h2]
      rw [hf0, hsg_simpl, avgVec_zero, repVec_zero, sub_self, smul_zero, add_zero,
        smul_zero, add_zero]
    exact (eq_tikhonovPt_of_eq_zero hm hg_assump hs h0).symm
  let γ := stepsizeGamma γ₀ (1 / 2)
  let η := stepsizeEta η₀ (1 / 4)
  let Θ : ℝ := max 1 (max (2 * γ₀ * (0 + η₀ * 201)) (4 * 100 * γ₀ * (0 + η₀ * 201))) *
    Real.sqrt 3 * C / 1
  have hΘ_nn : 0 ≤ Θ := by dsimp [Θ]; positivity
  have hdg_nn : 0 ≤ driftGamma η 1 := driftGamma_nonneg η 1
  let M : ℝ := Θ * driftGamma η 1 / (150 * Real.sqrt 2) + 1
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let g0 := γ 0
  let e0 := η 0
  let g1 := γ 1
  let e1 := η 1
  have hg0_eq : g0 = γ₀ := stepsizeGamma_zero γ₀ (1 / 2)
  have he0_eq : e0 = η₀ := stepsizeEta_zero η₀ (1 / 4)
  have hg1_pos : 0 < g1 := stepsizeGamma_pos hsteps 1
  have hg1_le : g1 ≤ γ₀ := by
    simpa only [stepsizeGamma_zero] using antitone_stepsizeGamma hsteps (Nat.zero_le 1)
  have he1_pos : 0 < e1 := stepsizeEta_pos hsteps 1
  have he1_le : e1 ≤ η₀ := by
    simpa only [stepsizeEta_zero] using antitone_stepsizeEta hsteps (Nat.zero_le 1)
  have hstep_e : ∀ (t s : ℝ) (u q r : ℝ),
      algStep f g antiLazyMatrixW t s ⟨u • e_, q • e_, r • e_⟩ =
      ⟨(u - t * s * (101 * u - 100 * q + r)) • e_,
       (-9 / 10 * q - t * s * (101 * u - 100 * q + r)) • e_,
       (-9 / 10 * r + 100 * (-19 / 10 * q)) • e_⟩ := fun t s u q r ↦ by
    have hf0 : gameMapXY f (u • e_) (q • e_) = 0 := by
      ext i k
      have h1 : partialGrad1 (f i) (u • e_.ofLp i) (q • e_.ofLp i) = 0 := by
        rw [partialGrad1_def]; exact (hasGradientAt_const (u • e_.ofLp i) 0).gradient
      have h2 : partialGrad2 (f i) (u • e_.ofLp i) (q • e_.ofLp i) = 0 := by
        rw [partialGrad2_def]; exact (hasGradientAt_const (q • e_.ofLp i) 0).gradient
      simp [gameMapXY_apply, h1, h2]
    have hsg1 : stackPartialGrad1 g (u • e_) (q • e_) = (101 * u - 100 * q) • e_ := by
      ext i k
      simp [stackPartialGrad1_apply, hg1]
      ring
    have hsg2 : ∀ a b : ℝ, stackPartialGrad2 g (a • e_) (b • e_) = (100 * (b - a)) • e_ :=
      fun a b ↦ by ext i k; simp [stackPartialGrad2_apply, hg2]; ring
    have hx' : u • e_ - t • (0 + s • ((101 * u - 100 * q) • e_ + r • e_)) =
        (u - t * s * (101 * u - 100 * q + r)) • e_ := by
      rw [zero_add]
      ext i k; simp; ring
    have hv' : Matrix.kronIdMap (E := StrategySpace 1) antiLazyMatrixW (q • e_) +
          ((u - t * s * (101 * u - 100 * q + r)) • e_ - u • e_) =
        (-9 / 10 * q - t * s * (101 * u - 100 * q + r)) • e_ := by
      rw [map_smul, he_W, smul_smul]
      ext i k; simp; ring
    have hy' : Matrix.kronIdMap (E := StrategySpace 1) antiLazyMatrixW (r • e_) +
          ((100 * ((-9 / 10 * q - t * s * (101 * u - 100 * q + r)) -
            (u - t * s * (101 * u - 100 * q + r)))) • e_ - (100 * (q - u)) • e_) =
        (-9 / 10 * r + 100 * (-19 / 10 * q)) • e_ := by
      rw [map_smul, he_W, smul_smul]
      ext i k; simp; ring
    simp only [algStep_def, hf0, hsg1, hx', hv', hsg2, hy']
  let x₀ : ProfileSpace 2 1 := M • e_
  let u1 := M * (1 - g0 * e0)
  let q1 := M * (-9 / 10 - g0 * e0)
  let r1 := M * (-190 : ℝ)
  let u2 := u1 - g1 * e1 * (101 * u1 - 100 * q1 + r1)
  let q2 := -9 / 10 * q1 - g1 * e1 * (101 * u1 - 100 * q1 + r1)
  let r2 := -9 / 10 * r1 + 100 * (-19 / 10 * q1)
  have hs0 : algIterates f g antiLazyMatrixW γ η x₀ 0 = ⟨M • e_, M • e_, (0 : ℝ) • e_⟩ := by
    simp only [algIterates_zero, algInit_def, zero_smul, x₀]
    congr 1; ext i k; simp [stackPartialGrad2_apply, hg2]
  have hs1 : algIterates f g antiLazyMatrixW γ η x₀ 1 = ⟨u1 • e_, q1 • e_, r1 • e_⟩ := by
    rw [algIterates_succ, hs0]
    refine (hstep_e (γ 0) (η 0) M M (0 : ℝ)).trans ?_
    simp only [AlgState.mk.injEq]
    refine ⟨congrArg (· • e_) ?_, congrArg (· • e_) ?_, congrArg (· • e_) ?_⟩
    · dsimp [u1, g0, e0]; ring
    · dsimp [q1, g0, e0]; ring
    · dsimp [r1]; ring
  have hs2 : algIterates f g antiLazyMatrixW γ η x₀ 2 = ⟨u2 • e_, q2 • e_, r2 • e_⟩ := by
    rw [algIterates_succ, hs1]
    exact hstep_e (γ 1) (η 1) u1 q1 r1
  have hnorm_scale : ∀ a : ℝ, ‖a • e_‖ = |a| * Real.sqrt 2 := fun a ↦ by
    rw [norm_smul, Real.norm_eq_abs, he_norm]
  have havg_scale : ∀ a : ℝ, avgVec (a • e_) = 0 := fun a ↦ by
    rw [avgVec_smul, he_avg, smul_zero]
  have herr1_eq : errorVec f g antiLazyMatrixW γ η x₀ 1 =
      ![|u1| * Real.sqrt 2, |q1| * Real.sqrt 2, |r1| * Real.sqrt 2] := by
    ext i; fin_cases i
    · simp [errorVec_def, hs1, htikh_zero (η 0) (stepsizeEta_pos hsteps 0), sub_zero, hnorm_scale]
    · simp [errorVec_def, hs1, havg_scale, repVec_zero, hnorm_scale]
    · simp [errorVec_def, hs1, havg_scale, repVec_zero, hnorm_scale]
  have herr2_2 : errorVec f g antiLazyMatrixW γ η x₀ 2 2 = |r2| * Real.sqrt 2 := by
    simp [errorVec_def, hs2, havg_scale, repVec_zero, hnorm_scale]
  have he1_le_0 :
      ‖WithLp.toLp 2 (errorVec f g antiLazyMatrixW γ η x₀ 1)‖ ≤ 191 * M * Real.sqrt 2 := by
    have hu1_le : |u1| ≤ M := by
      have hpos : 0 ≤ u1 := mul_nonneg hM_pos.le
        (by change 0 ≤ 1 - g0 * e0; rw [hg0_eq, he0_eq]; dsimp [γ₀, η₀]; norm_num)
      rw [abs_of_nonneg hpos]
      dsimp [u1]; rw [hg0_eq, he0_eq]; dsimp [γ₀, η₀]; nlinarith
    have hq1_le : |q1| ≤ M := by
      have hq1_neg : q1 ≤ 0 := by
        dsimp [q1]; rw [hg0_eq, he0_eq]; dsimp [γ₀, η₀]; nlinarith
      rw [abs_of_nonpos hq1_neg]
      dsimp [q1]; rw [hg0_eq, he0_eq]; dsimp [γ₀, η₀]; nlinarith
    have hr1_eq : |r1| = 190 * M := by
      have hr1_neg : r1 ≤ 0 := by dsimp [r1]; linarith
      rw [abs_of_nonpos hr1_neg]; dsimp [r1]; ring
    have hsq : ‖WithLp.toLp 2 (errorVec f g antiLazyMatrixW γ η x₀ 1)‖ ^ 2 ≤
        (191 * M * Real.sqrt 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [herr1_eq, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Real.norm_eq_abs, sq_abs]
      have h0 : (|u1| * Real.sqrt 2) ^ 2 ≤ (M * Real.sqrt 2) ^ 2 := by
        gcongr
      have h1 : (|q1| * Real.sqrt 2) ^ 2 ≤ (M * Real.sqrt 2) ^ 2 := by
        gcongr
      have h2 : (|r1| * Real.sqrt 2) ^ 2 = (190 * M * Real.sqrt 2) ^ 2 := by
        rw [hr1_eq]
      nlinarith [sq_nonneg (M * Real.sqrt 2)]
    exact le_of_sq_le_sq hsq (by positivity)
  have herr2_ge :
      342 * M * Real.sqrt 2 ≤ ‖WithLp.toLp 2 (errorVec f g antiLazyMatrixW γ η x₀ 2)‖ := by
    have hr2_ge : 342 * M ≤ r2 := by
      dsimp [r2, r1, q1]
      rw [hg0_eq, he0_eq]
      dsimp [γ₀, η₀]
      nlinarith
    have hcomp : 342 * M * Real.sqrt 2 ≤ errorVec f g antiLazyMatrixW γ η x₀ 2 2 := by
      rw [herr2_2, abs_of_nonneg (by linarith)]
      gcongr
    have hle_l2 :
        errorVec f g antiLazyMatrixW γ η x₀ 2 2 ≤
          ‖WithLp.toLp 2 (errorVec f g antiLazyMatrixW γ η x₀ 2)‖ :=
      (le_abs_self _).trans (by
        simpa [Real.norm_eq_abs] using
          PiLp.norm_apply_le (WithLp.toLp 2 (errorVec f g antiLazyMatrixW γ η x₀ 2)) 2)
    exact hcomp.trans hle_l2
  have hc_pos : 0 < 1 - 0.5 * g1 * e1 * 1 := by
    have : g1 * e1 ≤ γ₀ * η₀ := mul_le_mul hg1_le he1_le he1_pos.le (by dsimp [γ₀]; norm_num)
    dsimp [γ₀, η₀] at this
    linarith
  have h1_bd : (1 - 0.5 * g1 * e1 * 1) *
      ‖WithLp.toLp 2 (errorVec f g antiLazyMatrixW γ η x₀ 1)‖ ≤
      191 * M * Real.sqrt 2 := by
    calc (1 - 0.5 * g1 * e1 * 1) *
          ‖WithLp.toLp 2 (errorVec f g antiLazyMatrixW γ η x₀ 1)‖
        ≤ 1 * ‖WithLp.toLp 2 (errorVec f g antiLazyMatrixW γ η x₀ 1)‖ :=
          mul_le_mul_of_nonneg_right (by linarith [mul_pos hg1_pos he1_pos]) (norm_nonneg _)
      _ ≤ 191 * M * Real.sqrt 2 := by linarith
  have hgap : Θ * driftGamma η 1 < 150 * M * Real.sqrt 2 := by
    have heq : 150 * M * Real.sqrt 2 = Θ * driftGamma η 1 + 150 * Real.sqrt 2 := by
      dsimp [M]; field_simp [Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)]
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  have hMsqrt : 0 < M * Real.sqrt 2 := by positivity
  refine ⟨x₀, ?_⟩
  change ‖WithLp.toLp 2 (errorVec f g antiLazyMatrixW γ η x₀ 2)‖ >
    (1 - 0.5 * g1 * e1 * 1) * ‖WithLp.toLp 2 (errorVec f g antiLazyMatrixW γ η x₀ 1)‖ +
      Θ * driftGamma η 1
  linarith [hMsqrt]

end ErrataWitnesses

/-! ### 3. Section IV Electric Vehicle (EV) Charging Model -/

section EVModel

/-- Individual EV cost function (Section IV, `equilibrium0407.tex:835`):
$f_i(u, v) = \frac{1}{2} (\mathbf{1}_m^T u - d_i)^2 + (C_1 v + b_1)^T u$. -/
@[nolint defsWithUnderscore]
noncomputable def evGameCost {N m : ℕ} (d : Fin N → ℝ) (C_1 : Matrix (Fin m) (Fin m) ℝ)
    (b_1 : StrategySpace m) : Fin N → StrategySpace m → StrategySpace m → ℝ :=
  fun i u v ↦
    (1 / 2 : ℝ) * ((∑ j : Fin m, u j) - d i) ^ 2 +
      inner ℝ (WithLp.toLp 2 (C_1 *ᵥ v.ofLp) + b_1) u

/-- EV social cost function (Section IV):
$g_i(u, v) = \frac{1}{2} u^T U u + (C_{2i} v + b_2)^T u$. -/
@[nolint defsWithUnderscore]
noncomputable def evSocialCost {N m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ)
    (C_2 : Fin N → Matrix (Fin m) (Fin m) ℝ) (b_2 : StrategySpace m) :
    Fin N → StrategySpace m → StrategySpace m → ℝ :=
  fun i u v ↦
    (1 / 2 : ℝ) * inner ℝ (WithLp.toLp 2 (U *ᵥ u.ofLp)) u +
      inner ℝ (WithLp.toLp 2 (C_2 i *ᵥ v.ofLp) + b_2) u

/-- Section IV stepsize parameters (`equilibrium0407.tex:868`):
$\gamma_k = 0.1 / \sqrt{k + 1}$ and $\eta_k = 0.1 / (k + 1)^{0.4}$, i.e.
`γ_0 = 0.1`, `η_0 = 0.1`, `a = 0.5`, `b = 0.4`. -/
theorem evPaperParams : StepsizeAssumptions (1 / 10) (1 / 10) (1 / 2) (2 / 5) :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- Partial gradient of `evGameCost` in the agent's own strategy `u`:
`∇_1 f_i(u, v) = (∑_j u_j - d_i) • 1_m + C_1 v + b_1`. -/
theorem partialGrad1_evGameCost {N m : ℕ} (d : Fin N → ℝ) (C_1 : Matrix (Fin m) (Fin m) ℝ)
    (b_1 : StrategySpace m) (i : Fin N) (u v : StrategySpace m) :
    partialGrad1 (evGameCost d C_1 b_1 i) u v =
      ((∑ j : Fin m, u j) - d i) • WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ)) +
        WithLp.toLp 2 (C_1 *ᵥ v.ofLp) + b_1 := by
  rw [partialGrad1_def]
  let c : StrategySpace m := WithLp.toLp 2 (C_1 *ᵥ v.ofLp) + b_1
  let ones : StrategySpace m := WithLp.toLp 2 (fun _ : Fin m ↦ (1 : ℝ))
  have hga : HasGradientAt (evGameCost d C_1 b_1 i · v)
      (((∑ j : Fin m, u j) - d i) • ones + c) u := by
    rw [hasGradientAt_iff_hasFDerivAt]
    let S : StrategySpace m →L[ℝ] ℝ :=
      { toFun := fun w ↦ ∑ j : Fin m, w j
        map_add' := fun a b ↦ by simp [Finset.sum_add_distrib]
        map_smul' := fun r a ↦ by simp [Finset.mul_sum]
        cont := by fun_prop }
    let Lc : StrategySpace m →L[ℝ] ℝ := innerSL ℝ c
    have h1 : HasFDerivAt (fun w : StrategySpace m ↦ (1 / 2 : ℝ) * (S w - d i) ^ 2)
        ((S u - d i) • innerSL ℝ ones) u := by
      have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - d i) ^ 2)
          ((1 / 2 : ℝ) * ((2 : ℕ) * (S u - d i) ^ (2 - 1) * 1)) (S u) :=
        (((hasDerivAt_id (S u)).sub_const (d i)).pow 2).const_mul (1 / 2 : ℝ)
      refine (hd.comp_hasFDerivAt u S.hasFDerivAt).congr_fderiv ?_
      ext h
      have hinner : innerSL ℝ ones h = ∑ j : Fin m, h j := by
        simp [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ones]
      have hSh : S h = ∑ j : Fin m, h j := rfl
      simp only [smul_apply, hinner, smul_eq_mul]
      change (1 / 2 : ℝ) * ((2 : ℕ) * (S u - d i) ^ (2 - 1) * 1) * S h =
        (S u - d i) * ∑ j : Fin m, h j
      rw [hSh]
      ring
    have h2 : HasFDerivAt (fun w : StrategySpace m ↦ inner ℝ c w) Lc u := Lc.hasFDerivAt
    have hsum := h1.add h2
    refine hsum.congr_fderiv ?_
    ext h
    simp [innerSL_apply_apply, Lc, S]
  have hgrad := hga.gradient
  simpa [c, ones, add_assoc] using hgrad

end EVModel

end Papers.arxiv_2205_06979
