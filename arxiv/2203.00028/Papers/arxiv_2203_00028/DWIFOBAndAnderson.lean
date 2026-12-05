module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Sadeghi, Sebastian Banert, Pontus
   Giselsson, "DWIFOB: A Dynamically Weighted Inertial Forward-Backward Algorithm for Monotone
   Inclusions", arXiv:2203.00028 (v1), https://arxiv.org/abs/2203.00028. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_00028.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Papers.arxiv_2203_00028.PFOBConvergence
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# DWIFOB Reduction to PFOB, Corollary 1, and Anderson Acceleration Identities

Formalization of the safeguarding bound, trajectory reduction, and weak/strong convergence
(Corollary 1) for the Dynamically Weighted Inertial Forward-Backward algorithm (`DWIFOB`,
Algorithm 3), existence of regularized simplex minimizers and `DWIFOB` trajectories, and the
unconstrained least-squares reformulation and quasi-Newton / multi-secant identities for
unregularized Anderson acceleration (`RAA` with $\xi = 0$, Algorithm 2 and Remark 1) on real
Hilbert spaces.

## Main declarations

- Safeguarding bound, `PFOB` reduction, and Corollary 1: `dwifobBoundSq_nonneg`,
  `metricNorm_dwifobDeviation_sq_le`, `IsDWIFOBSeq.isPFOBSeq`,
  `existsUnique_mem_and_tendsto_toWeakSpace_of_isDWIFOBSeq`,
  `tendsto_of_isDWIFOBSeq_of_finiteDimensional`.
- Existence of simplex minimizers and `DWIFOB` trajectories: `exists_isSimplexMinimizer`,
  `exists_isDWIFOBSeq`.
- Unregularized Anderson acceleration bijection and reformulation: `aaCumSum`, `aaDiffWeights`,
  `aaSimplexEquiv`, `affine_combination_eq_last_sub_diff`, `aaObjective_zero_eq_unconstrained`,
  `aa_constrained_iff_unconstrained`.
- Quasi-Newton and multi-secant identities: `andersonQuasiNewtonOp`,
  `aaUnconstrainedObjective_minimizer_inner_eq_zero`,
  `aaUnconstrainedObjective_minimizer_normal_eq`, `anderson_quasiNewton_step`,
  `anderson_multisecant_identity`.

## Source correspondence

- `ms.tex` (`arXiv:2203.00028v1`):
  - Section 2.4:
    `aaCumSum`, `aaDiffWeights`, `aaSimplexEquiv`, `aa_constrained_iff_unconstrained`,
    `andersonQuasiNewtonOp`, `anderson_quasiNewton_step`, `anderson_multisecant_identity`.
  - Section 3 (, , Corollary 1 at `ms.tex:383-385`):
    `dwifobBoundSq_nonneg`, `metricNorm_dwifobDeviation_sq_le`, `IsDWIFOBSeq.isPFOBSeq`,
    `existsUnique_mem_and_tendsto_toWeakSpace_of_isDWIFOBSeq`,
    `tendsto_of_isDWIFOBSeq_of_finiteDimensional`, `exists_isSimplexMinimizer`,
    `exists_isDWIFOBSeq`.

## Formalization Notes

- In Remark 1 (`ms.tex:337`), the inverse multi-secant condition satisfied by
  $G_n = I + (\Delta \mathscr{Y}_n - \Delta \mathscr{R}_n)
  (\Delta \mathscr{R}_n^T \Delta \mathscr{R}_n)^{-1} \Delta \mathscr{R}_n^T$
  is printed with swapped matrices as $G_n \Delta \mathscr{Y}_n = \Delta \mathscr{R}_n$; the
  actual algebraic identity proved in `anderson_multisecant_identity` is
  $G_n \Delta \mathscr{R}_n = \Delta \mathscr{Y}_n$.
-/

public section

open MonotoneOperator
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2203_00028

/-! ### Safeguarding Bound and Reduction of `DWIFOB` to `PFOB` -/

section DWIFOBReduction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Under the standing parameter conditions `ParamAssumptions`, the squared safeguarding radius
$\ell_n^2$ in `DWIFOB` is nonnegative at every iteration $n$. -/
theorem dwifobBoundSq_nonneg {β eps : ℝ} {γ lam zeta : ℕ → ℝ}
    (hp : ParamAssumptions β eps γ lam zeta) (M : H →L[ℝ] H) (p x u : ℕ → H) (n : ℕ) :
    0 ≤ dwifobBoundSq M β γ lam p x u n := by
  rw [dwifobBoundSq_def]
  have h1 : 0 < lam n := hp.lam_pos n
  have h2 : 0 < 4 - 2 * lam n - γ n * β := hp.four_sub_pos n
  have h3 : 0 < 4 - 2 * lam (n + 1) - γ (n + 1) * β := hp.four_sub_pos (n + 1)
  have h4 : 0 < 4 * lam (n + 1) := mul_pos (by norm_num) (hp.lam_pos (n + 1))
  have hcoeff : 0 ≤ lam n * (4 - 2 * lam n - γ n * β) *
      (4 - 2 * lam (n + 1) - γ (n + 1) * β) / (4 * lam (n + 1)) :=
    div_nonneg (mul_nonneg (mul_nonneg h1.le h2.le) h3.le) h4.le
  exact mul_nonneg hcoeff (sq_nonneg _)

/-- For $\ell_n^2 \ge 0$ and $\varepsilon \ge 0$, the safeguarded `DWIFOB` deviation vector
satisfies $\|u_{n+1}\|_M^2 \le \zeta_n^2 \ell_n^2$. -/
theorem metricNorm_dwifobDeviation_sq_le (M : H →L[ℝ] H) (ζ_n : ℝ) {ellSq ε : ℝ}
    (hell : 0 ≤ ellSq) (hε : 0 ≤ ε) (uHat : H) :
    metricNorm M (dwifobDeviation M ζ_n ellSq ε uHat) ^ 2 ≤ ζ_n ^ 2 * ellSq := by
  rw [dwifobDeviation_def, metricNorm_smul]
  have hnorm : 0 ≤ metricNorm M uHat := metricNorm_nonneg M uHat
  have hden_nn : 0 ≤ ε + metricNorm M uHat := add_nonneg hε hnorm
  rcases hden_nn.eq_or_lt with hden0 | hden_pos
  · rw [← hden0, div_zero, abs_zero, zero_mul]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    exact mul_nonneg (sq_nonneg ζ_n) hell
  · have hsqrt : 0 ≤ Real.sqrt ellSq := Real.sqrt_nonneg ellSq
    have hnum_nn : 0 ≤ |ζ_n| * Real.sqrt ellSq := mul_nonneg (abs_nonneg ζ_n) hsqrt
    have hfrac_le : metricNorm M uHat / (ε + metricNorm M uHat) ≤ 1 :=
      (div_le_one hden_pos).mpr (le_add_of_nonneg_left hε)
    have hle : |ζ_n * Real.sqrt ellSq / (ε + metricNorm M uHat)| * metricNorm M uHat ≤
        |ζ_n| * Real.sqrt ellSq := by
      rw [abs_div, abs_mul, abs_of_nonneg hsqrt, abs_of_pos hden_pos, div_mul_eq_mul_div,
        mul_div_assoc]
      exact mul_le_of_le_one_right hnum_nn hfrac_le
    calc
      (|ζ_n * Real.sqrt ellSq / (ε + metricNorm M uHat)| * metricNorm M uHat) ^ 2
          ≤ (|ζ_n| * Real.sqrt ellSq) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hnorm) hle 2
      _ = ζ_n ^ 2 * ellSq := by
        rw [mul_pow, sq_abs, Real.sq_sqrt hell]

/-- Every sequence generated by `DWIFOB` (`alg:DWIFOB`) satisfies the sequence predicate of
forward-backward splitting with deviations (`alg:PFOB`). -/
theorem IsDWIFOBSeq.isPFOBSeq [CompleteSpace H] {M : H →L[ℝ] H} {lMin lMax : ℝ}
    {hM : IsMetricOperator M lMin lMax} {A : H → Set H} {C : H → H}
    {β eps : ℝ} {m : ℕ} {γ lam zeta : ℕ → ℝ} {ξ ε : ℝ} {x₀ : H}
    {x y p u uHat : ℕ → H} {α : ∀ n : ℕ, Fin (min m n + 1) → ℝ}
    (hp : ParamAssumptions β eps γ lam zeta)
    (hseq : IsDWIFOBSeq hM A C β m γ lam zeta ξ ε x₀ x y p u uHat α) :
    IsPFOBSeq hM A C β γ lam zeta x₀ x y p u := by
  rw [isDWIFOBSeq_iff] at hseq
  rw [isPFOBSeq_iff]
  rcases hseq with ⟨_, hε, hx0, hy0, hu0, hstep⟩
  refine ⟨hx0, hy0, hu0, fun n ↦ ?_⟩
  rcases hstep n with ⟨hp_n, hx_n, _, _, hu_n, hy_n⟩
  refine ⟨hp_n, hx_n, ?_, hy_n⟩
  rw [hu_n, pfobNormBoundSq_def, mul_assoc, ← dwifobBoundSq_def]
  exact metricNorm_dwifobDeviation_sq_le M (zeta n) (dwifobBoundSq_nonneg hp M p x u n) hε
    (uHat (n + 1))

/-- **Corollary 1 (`ms.tex:383-385`)**: Under standing assumptions on the monotone inclusion
$0 \in A x + C x$ and the algorithmic parameters $(\gamma_n, \lambda_n, \zeta_n)$, the iterate
sequence $(x_n)_{n \in \mathbb{N}}$ generated by `DWIFOB` (`alg:DWIFOB`) converges weakly to a
unique point in $\mathrm{zer}(A + C)$. -/
theorem existsUnique_mem_and_tendsto_toWeakSpace_of_isDWIFOBSeq [CompleteSpace H]
    {M : H →L[ℝ] H} {lMin lMax : ℝ} {hM : IsMetricOperator M lMin lMax}
    {A : H → Set H} {C : H → H} {β eps : ℝ} {m : ℕ}
    {γ lam zeta : ℕ → ℝ} {ξ ε : ℝ} {x₀ : H}
    {x y p u uHat : ℕ → H} {α : ∀ n : ℕ, Fin (min m n + 1) → ℝ}
    (ha : MonotoneInclusionAssumptions hM A C β)
    (hp : ParamAssumptions β eps γ lam zeta)
    (hseq : IsDWIFOBSeq hM A C β m γ lam zeta ξ ε x₀ x y p u uHat α) :
    ∃! xStar : H, xStar ∈ zeroSet (opAdd A (ofFun C)) ∧
      Filter.Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) Filter.atTop
        (nhds (toWeakSpace ℝ H xStar)) :=
  existsUnique_mem_and_tendsto_toWeakSpace_of_isPFOBSeq ha hp (hseq.isPFOBSeq hp)

/-- Finite-dimensional specialization of Corollary 1: the `DWIFOB` iterate sequence
$(x_n)_{n \in \mathbb{N}}$ converges strongly to a unique point in $\mathrm{zer}(A + C)$. -/
theorem tendsto_of_isDWIFOBSeq_of_finiteDimensional [CompleteSpace H] [FiniteDimensional ℝ H]
    {M : H →L[ℝ] H} {lMin lMax : ℝ} {hM : IsMetricOperator M lMin lMax}
    {A : H → Set H} {C : H → H} {β eps : ℝ} {m : ℕ}
    {γ lam zeta : ℕ → ℝ} {ξ ε : ℝ} {x₀ : H}
    {x y p u uHat : ℕ → H} {α : ∀ n : ℕ, Fin (min m n + 1) → ℝ}
    (ha : MonotoneInclusionAssumptions hM A C β)
    (hp : ParamAssumptions β eps γ lam zeta)
    (hseq : IsDWIFOBSeq hM A C β m γ lam zeta ξ ε x₀ x y p u uHat α) :
    ∃! xStar : H, xStar ∈ zeroSet (opAdd A (ofFun C)) ∧
      Filter.Tendsto x Filter.atTop (nhds xStar) :=
  tendsto_of_isPFOBSeq_of_finiteDimensional ha hp (hseq.isPFOBSeq hp)

end DWIFOBReduction

/-! ### Existence of Simplex Minimizers and `DWIFOB` Sequences -/

section Existence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem gramFrobeniusNorm_nonneg {k : ℕ} (r : Fin (k + 1) → H) :
    0 ≤ gramFrobeniusNorm r := by
  rw [gramFrobeniusNorm_def]
  exact Real.sqrt_nonneg _

private theorem continuous_finset_sum' {ι X M : Type*} [TopologicalSpace X] [AddCommMonoid M]
    [TopologicalSpace M] [ContinuousAdd M] (s : Finset ι) {f : ι → X → M}
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuous_aaObjective {k : ℕ} (r : Fin (k + 1) → H) (ξ : ℝ) :
    Continuous (aaObjective r ξ) := by
  have h1 : Continuous (fun α : Fin (k + 1) → ℝ ↦ ‖∑ i : Fin (k + 1), α i • r i‖ ^ 2) :=
    ((continuous_finset_sum' Finset.univ fun i _ ↦
      (continuous_apply i).smul continuous_const).norm).pow 2
  have h2 : Continuous (fun α : Fin (k + 1) → ℝ ↦
      ξ * gramFrobeniusNorm r * ∑ i : Fin (k + 1), α i ^ 2) :=
    continuous_const.mul (continuous_finset_sum' Finset.univ fun i _ ↦ (continuous_apply i).pow 2)
  have heq : aaObjective r ξ = fun α : Fin (k + 1) → ℝ ↦
      ‖∑ i : Fin (k + 1), α i • r i‖ ^ 2 +
        ξ * gramFrobeniusNorm r * ∑ i : Fin (k + 1), α i ^ 2 := by
    ext α
    exact aaObjective_def r ξ α
  rw [heq]
  exact h1.add h2

private theorem norm_sq_le_sum_sq {k : ℕ} (α : Fin (k + 1) → ℝ) :
    ‖α‖ ^ 2 ≤ ∑ i : Fin (k + 1), α i ^ 2 := by
  have hle : ‖α‖ ≤ Real.sqrt (∑ i : Fin (k + 1), α i ^ 2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    have hi : ‖α i‖ ^ 2 ≤ ∑ j : Fin (k + 1), α j ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (α j)) (Finset.mem_univ i)
    calc
      ‖α i‖ = Real.sqrt (‖α i‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (∑ j : Fin (k + 1), α j ^ 2) := Real.sqrt_le_sqrt hi
  calc
    ‖α‖ ^ 2 ≤ Real.sqrt (∑ i : Fin (k + 1), α i ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ∑ i : Fin (k + 1), α i ^ 2 :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private theorem exists_isSimplexMinimizer_of_pos {k : ℕ} (r : Fin (k + 1) → H) {ξ : ℝ}
    (hc : 0 < ξ * gramFrobeniusNorm r) :
    ∃ α : Fin (k + 1) → ℝ, IsSimplexMinimizer r ξ α := by
  let c : ℝ := ξ * gramFrobeniusNorm r
  let S : Set (Fin (k + 1) → ℝ) := {α | ∑ i : Fin (k + 1), α i = 1}
  let α₀ : Fin (k + 1) → ℝ := Pi.single 0 1
  have hα₀ : α₀ ∈ S := by
    simp [S, α₀]
  have hS_closed : IsClosed S :=
    isClosed_eq (continuous_finset_sum' Finset.univ fun i _ ↦ continuous_apply i) continuous_const
  have hcoercive : ∀ α : Fin (k + 1) → ℝ, c * ‖α‖ ^ 2 ≤ aaObjective r ξ α := by
    intro α
    rw [aaObjective_def]
    calc
      c * ‖α‖ ^ 2 ≤ c * ∑ i : Fin (k + 1), α i ^ 2 :=
        mul_le_mul_of_nonneg_left (norm_sq_le_sum_sq α) hc.le
      _ ≤ ‖∑ i : Fin (k + 1), α i • r i‖ ^ 2 + c * ∑ i : Fin (k + 1), α i ^ 2 :=
        le_add_of_nonneg_left (sq_nonneg _)
  let R : ℝ := Real.sqrt (aaObjective r ξ α₀ / c)
  let K : Set (Fin (k + 1) → ℝ) := S ∩ Metric.closedBall 0 R
  have hα₀K : α₀ ∈ K := by
    refine ⟨hα₀, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖α₀‖ ^ 2 ≤ aaObjective r ξ α₀ / c :=
      (le_div_iff₀' hc).mpr (hcoercive α₀)
    calc
      ‖α₀‖ = Real.sqrt (‖α₀‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ R := Real.sqrt_le_sqrt h1
  have hK_compact : IsCompact K := (isCompact_closedBall 0 R).inter_left hS_closed
  rcases hK_compact.exists_isMinOn ⟨α₀, hα₀K⟩ (continuous_aaObjective r ξ).continuousOn with
    ⟨αStar, hαStarK, hmin⟩
  refine ⟨αStar, hαStarK.1, fun α' hα' ↦ ?_⟩
  by_cases hball : α' ∈ Metric.closedBall 0 R
  · exact hmin ⟨hα', hball⟩
  · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hball
    have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
    have hR_sq : aaObjective r ξ α₀ / c < ‖α'‖ ^ 2 := by
      have hsq : R ^ 2 < ‖α'‖ ^ 2 := pow_lt_pow_left₀ hball hR_nn (by norm_num)
      have hdiv_nn : 0 ≤ aaObjective r ξ α₀ / c :=
        div_nonneg ((mul_nonneg hc.le (sq_nonneg _)).trans (hcoercive α₀)) hc.le
      rwa [Real.sq_sqrt hdiv_nn] at hsq
    have hgt : aaObjective r ξ α₀ < aaObjective r ξ α' :=
      ((div_lt_iff₀' hc).mp hR_sq).trans_le (hcoercive α')
    exact (hmin hα₀K).trans hgt.le

private theorem exists_isSimplexMinimizer_of_zero {k : ℕ} (r : Fin (k + 1) → H) {ξ : ℝ}
    (hc : ξ * gramFrobeniusNorm r = 0) :
    ∃ α : Fin (k + 1) → ℝ, IsSimplexMinimizer r ξ α := by
  let L : (Fin (k + 1) → ℝ) →ₗ[ℝ] H :=
    { toFun := fun α ↦ ∑ i : Fin (k + 1), α i • r i
      map_add' := fun α β ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c α ↦ by simp [Finset.smul_sum, smul_smul] }
  let sumMap : (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun α ↦ ∑ i : Fin (k + 1), α i
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun c α ↦ by simp [Finset.mul_sum] }
  let α₀ : Fin (k + 1) → ℝ := Pi.single 0 1
  have hα₀ : sumMap α₀ = 1 := by simp [sumMap, α₀]
  let P : AffineSubspace ℝ (Fin (k + 1) → ℝ) :=
    AffineSubspace.mk' α₀ (LinearMap.ker sumMap)
  have hmemP : ∀ α : Fin (k + 1) → ℝ, α ∈ P ↔ ∑ i : Fin (k + 1), α i = 1 := by
    intro α
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, map_sub, hα₀, sub_eq_zero]
    rfl
  let Q : AffineSubspace ℝ H := P.map L.toAffineMap
  let W : Submodule ℝ H := Submodule.span ℝ (Set.range r)
  have hQ_le_W : (Q : Set H) ⊆ (W : Set H) := by
    rintro _ ⟨α, _, rfl⟩
    change ∑ i : Fin (k + 1), α i • r i ∈ W
    exact Submodule.sum_mem W fun i _ ↦ W.smul_mem (α i) (Submodule.subset_span ⟨i, rfl⟩)
  have hW_fd : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range r)
  have hW_complete : CompleteSpace W := FiniteDimensional.completeSpace ℝ W
  have hq₀ : L α₀ ∈ (Q : Set H) := ⟨α₀, (hmemP α₀).mpr (by simp [α₀]), rfl⟩
  have hQ_ne : (Q : Set H).Nonempty := ⟨L α₀, hq₀⟩
  have hQ_dir_le : Q.direction ≤ W := by
    intro v hv
    rcases (AffineSubspace.mem_direction_iff_eq_vsub hQ_ne v).mp hv with ⟨x, hx, y, hy, rfl⟩
    rw [vsub_eq_sub]
    exact W.sub_mem (hQ_le_W hx) (hQ_le_W hy)
  have hQ_dir_fd : FiniteDimensional ℝ Q.direction :=
    Submodule.finiteDimensional_of_le hQ_dir_le
  have hQ_closed : IsClosed (Q : Set H) := by
    have hdir_closed : IsClosed (Q.direction : Set H) :=
      Submodule.isClosed_of_finiteDimensional Q.direction
    have himg : (fun v : H ↦ L α₀ + v) '' (Q.direction : Set H) = (Q : Set H) := by
      ext x
      simp only [Set.mem_image, SetLike.mem_coe]
      constructor
      · rintro ⟨v, hv, rfl⟩
        simpa [vadd_eq_add, add_comm] using AffineSubspace.vadd_mem_of_mem_direction hv hq₀
      · intro hx
        refine ⟨x - L α₀, ?_, add_sub_cancel (L α₀) x⟩
        simpa [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hq₀
    rw [← himg]
    exact (Homeomorph.addLeft (L α₀)).isClosed_image.mpr hdir_closed
  let V : Set W := {w : W | (w : H) ∈ Q}
  have hV_ne : V.Nonempty := ⟨⟨L α₀, hQ_le_W hq₀⟩, hq₀⟩
  have hV_closed : IsClosed V := hQ_closed.preimage continuous_subtype_val
  have hV_conv : Convex ℝ V := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    change a • (w₁ : H) + b • (w₂ : H) ∈ Q
    exact Q.convex hw₁ hw₂ ha hb hab
  rcases exists_norm_eq_iInf_of_complete_convex hV_ne hV_closed.isComplete hV_conv 0 with
    ⟨vStar, hvStarV, hmin⟩
  rcases hvStarV with ⟨αStar, hαStarP, hαStarL⟩
  change αStar ∈ P at hαStarP
  rw [hmemP] at hαStarP
  refine ⟨αStar, hαStarP, fun α' hα' ↦ ?_⟩
  rw [aaObjective_def, aaObjective_def, hc, zero_mul, add_zero, zero_mul, add_zero]
  have hLα' : L α' ∈ Q := ⟨α', (hmemP α').mpr hα', rfl⟩
  let w' : W := ⟨L α', hQ_le_W hLα'⟩
  have hle : ‖(vStar : H)‖ ≤ ‖(w' : H)‖ := by
    have hbdd : BddBelow (Set.range fun u : V ↦ ‖(0 : W) - u‖) :=
      ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
    have h0 : ‖(0 : W) - vStar‖ ≤ ‖(0 : W) - w'‖ := by
      rw [hmin]
      exact ciInf_le hbdd ⟨w', hLα'⟩
    simpa [AddSubgroupClass.coe_norm] using h0
  rw [← hαStarL] at hle
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- For any finite family of residuals $r_0, \dots, r_k \in H$ and regularization parameter
$\xi \ge 0$, there exists an affine combination $\alpha \in \mathbb{R}^{k+1}$ minimizing
`aaObjective r ξ` subject to $\sum_{i=0}^k \alpha_i = 1$. -/
theorem exists_isSimplexMinimizer {k : ℕ} (r : Fin (k + 1) → H) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    ∃ α : Fin (k + 1) → ℝ, IsSimplexMinimizer r ξ α := by
  have hc_nn : 0 ≤ ξ * gramFrobeniusNorm r := mul_nonneg hξ (gramFrobeniusNorm_nonneg r)
  rcases hc_nn.eq_or_lt with hc0 | hc_pos
  · exact exists_isSimplexMinimizer_of_zero r hc0.symm
  · exact exists_isSimplexMinimizer_of_pos r hc_pos

private noncomputable def dwifobStepHistory [CompleteSpace H] {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (β : ℝ) (m : ℕ) (γ lam zeta : ℕ → ℝ) (ξ ε : ℝ) (hξ : 0 ≤ ξ) (n : ℕ)
    (h : (Fin (n + 1) → H) × (Fin (n + 1) → H) × (Fin (n + 1) → H)) :
    (Fin (n + 2) → H) × (Fin (n + 2) → H) × (Fin (n + 2) → H) :=
  let xh := h.1
  let yh := h.2.1
  let uh := h.2.2
  let pn := pfobStepPoint hM A C (γ n) (yh (Fin.last n))
  let xNext := xh (Fin.last n) + lam n • (pn - yh (Fin.last n))
  let xExt : Fin (n + 2) → H := Fin.snoc xh xNext
  let rTuple : Fin (min m n + 1) → H := fun i ↦
    xExt ⟨n - min m n + i.1 + 1, by omega⟩ - yh ⟨n - min m n + i.1, by omega⟩
  let αn := Classical.choose (exists_isSimplexMinimizer rTuple hξ)
  let uHatNext := xNext - ∑ i : Fin (min m n + 1), αn i • xExt ⟨n - min m n + i.1 + 1, by omega⟩
  let ellSq :=
    (lam n * (4 - 2 * lam n - γ n * β) * (4 - 2 * lam (n + 1) - γ (n + 1) * β) /
      (4 * lam (n + 1))) *
      metricNorm M
        (pn - xh (Fin.last n) +
          ((2 * lam n + γ n * β - 2) / (4 - 2 * lam n - γ n * β)) • uh (Fin.last n)) ^ 2
  let uNext := dwifobDeviation M (zeta n) ellSq ε uHatNext
  let yNext := xNext + uNext
  (xExt, Fin.snoc yh yNext, Fin.snoc uh uNext)

private noncomputable def dwifobHistory [CompleteSpace H] {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (β : ℝ) (m : ℕ) (γ lam zeta : ℕ → ℝ) (ξ ε : ℝ) (hξ : 0 ≤ ξ) (x₀ : H) :
    (n : ℕ) → (Fin (n + 1) → H) × (Fin (n + 1) → H) × (Fin (n + 1) → H)
  | 0 => (fun _ ↦ x₀, fun _ ↦ x₀, fun _ ↦ 0)
  | n + 1 =>
    dwifobStepHistory hM A C β m γ lam zeta ξ ε hξ n
      (dwifobHistory hM A C β m γ lam zeta ξ ε hξ x₀ n)

private theorem dwifobHistory_prefix [CompleteSpace H] {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (β : ℝ) (m : ℕ) (γ lam zeta : ℕ → ℝ) (ξ ε : ℝ) (hξ : 0 ≤ ξ) (x₀ : H) :
    ∀ {j k : ℕ} (hjk : j ≤ k),
      (dwifobHistory hM A C β m γ lam zeta ξ ε hξ x₀ k).1 ⟨j, Nat.lt_succ_of_le hjk⟩ =
        (dwifobHistory hM A C β m γ lam zeta ξ ε hξ x₀ j).1 (Fin.last j) ∧
      (dwifobHistory hM A C β m γ lam zeta ξ ε hξ x₀ k).2.1 ⟨j, Nat.lt_succ_of_le hjk⟩ =
        (dwifobHistory hM A C β m γ lam zeta ξ ε hξ x₀ j).2.1 (Fin.last j) ∧
      (dwifobHistory hM A C β m γ lam zeta ξ ε hξ x₀ k).2.2 ⟨j, Nat.lt_succ_of_le hjk⟩ =
        (dwifobHistory hM A C β m γ lam zeta ξ ε hξ x₀ j).2.2 (Fin.last j)
  | j, 0, hjk => by
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hjk
    exact ⟨rfl, rfl, rfl⟩
  | j, k + 1, hjk => by
    rcases Nat.of_le_succ hjk with hle | rfl
    · obtain ⟨hx, hy, hu⟩ := dwifobHistory_prefix hM A C β m γ lam zeta ξ ε hξ x₀ hle
      have hj_lt : j < k + 1 := Nat.lt_succ_of_le hle
      refine ⟨?_, ?_, ?_⟩
      · dsimp only [dwifobHistory, dwifobStepHistory, Fin.snoc]
        simp only [hj_lt, ↓reduceDIte]
        exact hx
      · dsimp only [dwifobHistory, dwifobStepHistory, Fin.snoc]
        simp only [hj_lt, ↓reduceDIte]
        exact hy
      · dsimp only [dwifobHistory, dwifobStepHistory, Fin.snoc]
        simp only [hj_lt, ↓reduceDIte]
        exact hu
    · exact ⟨rfl, rfl, rfl⟩

/-- Given valid parameters $m \ge 1$, $\xi \ge 0$, and $\varepsilon \ge 0$, there exists a
well-defined `DWIFOB` trajectory starting at $x_0$. -/
theorem exists_isDWIFOBSeq [CompleteSpace H] {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (C : H → H)
    (β : ℝ) {m : ℕ} (hm : 1 ≤ m) (γ lam zeta : ℕ → ℝ)
    {ξ ε : ℝ} (hξ : 0 ≤ ξ) (hε : 0 ≤ ε) (x₀ : H) :
    ∃ (x y p u uHat : ℕ → H) (α : ∀ n : ℕ, Fin (min m n + 1) → ℝ),
      IsDWIFOBSeq hM A C β m γ lam zeta ξ ε x₀ x y p u uHat α := by
  let hist := dwifobHistory hM A C β m γ lam zeta ξ ε hξ x₀
  let x : ℕ → H := fun n ↦ (hist n).1 (Fin.last n)
  let y : ℕ → H := fun n ↦ (hist n).2.1 (Fin.last n)
  let u : ℕ → H := fun n ↦ (hist n).2.2 (Fin.last n)
  let p : ℕ → H := fun n ↦ pfobStepPoint hM A C (γ n) (y n)
  let rTuple : ∀ n : ℕ, Fin (min m n + 1) → H := fun n i ↦
    x (n - min m n + i.1 + 1) - y (n - min m n + i.1)
  let α : ∀ n : ℕ, Fin (min m n + 1) → ℝ := fun n ↦
    Classical.choose (exists_isSimplexMinimizer (rTuple n) hξ)
  let uHat : ℕ → H
    | 0 => 0
    | n + 1 => x (n + 1) - ∑ i : Fin (min m n + 1), α n i • x (n - min m n + i.1 + 1)
  have hx_eq : ∀ {j k : ℕ} (hjk : j ≤ k),
      (hist k).1 ⟨j, Nat.lt_succ_of_le hjk⟩ = x j := fun hjk ↦
    (dwifobHistory_prefix hM A C β m γ lam zeta ξ ε hξ x₀ hjk).1
  have hy_eq : ∀ {j k : ℕ} (hjk : j ≤ k),
      (hist k).2.1 ⟨j, Nat.lt_succ_of_le hjk⟩ = y j := fun hjk ↦
    (dwifobHistory_prefix hM A C β m γ lam zeta ξ ε hξ x₀ hjk).2.1
  refine ⟨x, y, p, u, uHat, α, hm, hε, rfl, rfl, rfl, fun n ↦ ?_⟩
  have hx_succ : x (n + 1) = x n + lam n • (p n - y n) := by
    simp [x, y, p, hist, dwifobHistory, dwifobStepHistory]
  let xNext := (hist n).1 (Fin.last n) +
    lam n • (pfobStepPoint hM A C (γ n) ((hist n).2.1 (Fin.last n)) - (hist n).2.1 (Fin.last n))
  let xExt : Fin (n + 2) → H := Fin.snoc (hist n).1 xNext
  have hr_eq : (fun i : Fin (min m n + 1) ↦
      xExt ⟨n - min m n + i.1 + 1, by omega⟩ -
      (hist n).2.1 ⟨n - min m n + i.1, by omega⟩) = rTuple n := by
    ext i
    have hidx : n - min m n + i.1 + 1 ≤ n + 1 := by omega
    have hidx0 : n - min m n + i.1 ≤ n := by omega
    have hsnoc : xExt ⟨n - min m n + i.1 + 1, by omega⟩ =
        (hist (n + 1)).1 ⟨n - min m n + i.1 + 1, Nat.lt_succ_of_le hidx⟩ := rfl
    rw [hsnoc, hx_eq hidx, hy_eq hidx0]
  have hα_spec : IsSimplexMinimizer (rTuple n) ξ (α n) :=
    Classical.choose_spec (exists_isSimplexMinimizer (rTuple n) hξ)
  have huHat_succ : uHat (n + 1) =
      xNext - ∑ i : Fin (min m n + 1),
        Classical.choose (exists_isSimplexMinimizer
          (fun j : Fin (min m n + 1) ↦
            xExt ⟨n - min m n + j.1 + 1, by omega⟩ -
            (hist n).2.1 ⟨n - min m n + j.1, by omega⟩) hξ) i •
        xExt ⟨n - min m n + i.1 + 1, by omega⟩ := by
    have h1 : xNext = x (n + 1) := hx_succ.symm
    have h2 : ∀ i : Fin (min m n + 1),
        xExt ⟨n - min m n + i.1 + 1, by omega⟩ =
        x (n - min m n + i.1 + 1) := fun i ↦
      @hx_eq (n - min m n + i.1 + 1) (n + 1) (by omega)
    simp only [uHat, α, h1, h2]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hr_eq]
  refine ⟨rfl, hx_succ, hα_spec, rfl, ?_, ?_⟩
  · dsimp only [u, hist, dwifobHistory, dwifobStepHistory]
    rw [Fin.snoc_last, dwifobBoundSq_def, huHat_succ]
  · dsimp only [y, x, u, hist, dwifobHistory, dwifobStepHistory]
    simp only [Fin.snoc_last]

end Existence

/-! ### Cumulative-Sum Bijection and Unconstrained Anderson Acceleration Reformulation -/

section AndersonUnconstrained

/-- Cumulative-sum map $\omega_i = \sum_{j=0}^i \alpha_j$ ($0 \le i < k$) sending affine
weights $\alpha \in \mathbb{R}^{k+1}$ to difference weights $\omega \in \mathbb{R}^k$. -/
@[expose] def aaCumSum {k : ℕ} (α : Fin (k + 1) → ℝ) : Fin k → ℝ :=
  fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.1 ≤ i.1), α j

/-- Definitional unfolding of `aaCumSum`. -/
theorem aaCumSum_def {k : ℕ} (α : Fin (k + 1) → ℝ) :
    aaCumSum α = fun i ↦ ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.1 ≤ i.1), α j :=
  rfl

/-- Evaluation lemma for `aaCumSum`. -/
@[simp]
theorem aaCumSum_apply {k : ℕ} (α : Fin (k + 1) → ℝ) (i : Fin k) :
    aaCumSum α i = ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.1 ≤ i.1), α j :=
  rfl

/-- Extended cumulative-sum profile padding $\omega \in \mathbb{R}^k$ with $0$ at index $0$
and $1$ at indices $\ge k + 1$. -/
@[expose] def aaExtendedCumSum {k : ℕ} (ω : Fin k → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => if h : j < k then ω ⟨j, h⟩ else 1

/-- Inverse map reconstructing affine weights $\alpha \in \mathbb{R}^{k+1}$ with
$\sum_{j=0}^k \alpha_j = 1$ from cumulative sums $\omega \in \mathbb{R}^k$ via
$\alpha_0 = \omega_0$, $\alpha_j = \omega_j - \omega_{j-1}$ ($1 \le j < k$), and
$\alpha_k = 1 - \omega_{k-1}$. -/
@[expose] def aaDiffWeights {k : ℕ} (ω : Fin k → ℝ) : Fin (k + 1) → ℝ :=
  fun j ↦ aaExtendedCumSum ω (j.1 + 1) - aaExtendedCumSum ω j.1

/-- Definitional unfolding of `aaDiffWeights`. -/
theorem aaDiffWeights_def {k : ℕ} (ω : Fin k → ℝ) :
    aaDiffWeights ω = fun j ↦ aaExtendedCumSum ω (j.1 + 1) - aaExtendedCumSum ω j.1 :=
  rfl

/-- Evaluation lemma for `aaDiffWeights`. -/
@[simp]
theorem aaDiffWeights_apply {k : ℕ} (ω : Fin k → ℝ) (j : Fin (k + 1)) :
    aaDiffWeights ω j = aaExtendedCumSum ω (j.1 + 1) - aaExtendedCumSum ω j.1 :=
  rfl

/-- Reconstructed affine weights always sum to $1$. -/
theorem sum_aaDiffWeights {k : ℕ} (ω : Fin k → ℝ) :
    ∑ j : Fin (k + 1), aaDiffWeights ω j = 1 := by
  simp only [aaDiffWeights_apply]
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ aaExtendedCumSum ω (j + 1) - aaExtendedCumSum ω j),
    Finset.sum_range_sub (aaExtendedCumSum ω) (k + 1)]
  simp [aaExtendedCumSum]

private theorem sum_filter_le_eq_sum_range {k : ℕ} (f : Fin (k + 1) → ℝ) (i : Fin k) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin (k + 1) ↦ j.1 ≤ i.1), f j =
      ∑ m ∈ Finset.range (i.1 + 1), if hm : m < k + 1 then f ⟨m, hm⟩ else 0 := by
  refine Finset.sum_nbij (fun j : Fin (k + 1) ↦ j.1) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  · intro j₁ _ j₂ _ h
    exact Fin.ext h
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_range] at hm
    have hm_lt : m < k + 1 := Nat.lt_trans hm (Nat.add_lt_add_right i.isLt 1)
    refine ⟨⟨m, hm_lt⟩, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.le_of_lt_succ hm
  · intro j _
    simp [j.isLt]

/-- `aaCumSum` is a left inverse to `aaDiffWeights`. -/
@[simp]
theorem aaCumSum_aaDiffWeights {k : ℕ} (ω : Fin k → ℝ) :
    aaCumSum (aaDiffWeights ω) = ω := by
  ext i
  rw [aaCumSum_apply, sum_filter_le_eq_sum_range]
  have hterm : ∀ m ∈ Finset.range (i.1 + 1),
      (if hm : m < k + 1 then aaDiffWeights ω ⟨m, hm⟩ else 0) =
        aaExtendedCumSum ω (m + 1) - aaExtendedCumSum ω m := by
    intro m hm
    have hm_lt : m < k + 1 := Nat.lt_trans (Finset.mem_range.mp hm) (Nat.add_lt_add_right i.isLt 1)
    simp [hm_lt, aaDiffWeights_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub (aaExtendedCumSum ω) (i.1 + 1)]
  simp [aaExtendedCumSum, i.isLt]

/-- `aaDiffWeights` is a left inverse to `aaCumSum` on vectors summing to $1$. -/
theorem aaDiffWeights_aaCumSum {k : ℕ} {α : Fin (k + 1) → ℝ}
    (hα : ∑ i : Fin (k + 1), α i = 1) :
    aaDiffWeights (aaCumSum α) = α := by
  ext j
  rw [aaDiffWeights_apply]
  rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
  · obtain rfl : j = ⟨0, Nat.zero_lt_succ k⟩ := Fin.ext hj0
    cases k with
    | zero =>
      simp only [aaExtendedCumSum, lt_self_iff_false, ↓reduceDIte, sub_zero]
      simpa using hα.symm
    | succ k' =>
      simp only [aaExtendedCumSum, Nat.zero_lt_succ, ↓reduceDIte, sub_zero, aaCumSum_apply]
      rw [sum_filter_le_eq_sum_range α ⟨0, Nat.zero_lt_succ k'⟩]
      simp
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
    rw [hm]
    by_cases hjk : m + 1 < k
    · have hm_lt : m < k := Nat.lt_of_succ_lt hjk
      simp only [aaExtendedCumSum, hjk, hm_lt, ↓reduceDIte, aaCumSum_apply]
      rw [sum_filter_le_eq_sum_range α ⟨m + 1, hjk⟩,
        sum_filter_le_eq_sum_range α ⟨m, hm_lt⟩, Finset.sum_range_succ]
      have hjeq : (⟨m + 1, Nat.lt_succ_of_lt hjk⟩ : Fin (k + 1)) = j := Fin.ext hm.symm
      simp [Nat.lt_succ_of_lt hjk, hjeq]
    · have hm_eq : m + 1 = k := by omega
      have hm_lt : m < k := by omega
      simp only [aaExtendedCumSum, hjk, hm_lt, ↓reduceDIte, aaCumSum_apply]
      have hcast : ∑ i : Fin k, α i.castSucc =
          ∑ n ∈ Finset.range k, if hn : n < k + 1 then α ⟨n, hn⟩ else 0 := by
        rw [← Fin.sum_univ_eq_sum_range (fun n ↦ if hn : n < k + 1 then α ⟨n, hn⟩ else 0)]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Nat.lt_succ_of_lt i.isLt, ↓reduceDIte]
        rfl
      have hsum_eq : ∑ i : Fin (k + 1), α i =
          (∑ n ∈ Finset.range k, if hn : n < k + 1 then α ⟨n, hn⟩ else 0) + α j := by
        rw [Fin.sum_univ_castSucc, hcast]
        have hjeq : Fin.last k = j := Fin.ext (by simp [Fin.last]; omega)
        rw [hjeq]
      rw [sum_filter_le_eq_sum_range α ⟨m, hm_lt⟩, hm_eq, ← hα, hsum_eq]
      ring

/-- Bijection between the affine hyperplane
$\{\alpha \in \mathbb{R}^{k+1} : \sum_{i=0}^k \alpha_i = 1\}$ and $\mathbb{R}^k$ via
cumulative sums $\omega_i = \sum_{j=0}^i \alpha_j$. -/
@[expose] def aaSimplexEquiv (k : ℕ) :
    {α : Fin (k + 1) → ℝ // ∑ i : Fin (k + 1), α i = 1} ≃ (Fin k → ℝ) where
  toFun α := aaCumSum α.1
  invFun ω := ⟨aaDiffWeights ω, sum_aaDiffWeights ω⟩
  left_inv α := Subtype.ext (aaDiffWeights_aaCumSum α.2)
  right_inv ω := aaCumSum_aaDiffWeights ω

/-- Evaluation lemma for `aaSimplexEquiv`. -/
@[simp]
theorem aaSimplexEquiv_apply {k : ℕ} (α : {α : Fin (k + 1) → ℝ // ∑ i : Fin (k + 1), α i = 1}) :
    aaSimplexEquiv k α = aaCumSum α.1 :=
  rfl

/-- Evaluation lemma for the inverse of `aaSimplexEquiv`. -/
@[simp]
theorem aaSimplexEquiv_symm_apply {k : ℕ} (ω : Fin k → ℝ) :
    ((aaSimplexEquiv k).symm ω).1 = aaDiffWeights ω :=
  rfl

private theorem aaCumSum_cons_succ {k : ℕ} (a₀ a₁ : ℝ) (tail : Fin k → ℝ) (i : Fin k) :
    aaCumSum (Fin.cons (a₀ + a₁) tail : Fin (k + 1) → ℝ) i =
      aaCumSum (Fin.cons a₀ (Fin.cons a₁ tail : Fin (k + 1) → ℝ) : Fin (k + 2) → ℝ) i.succ := by
  rw [aaCumSum_apply, aaCumSum_apply, sum_filter_le_eq_sum_range, sum_filter_le_eq_sum_range]
  simp only [Fin.val_succ, Finset.sum_range_succ']
  let f₁ : Fin (k + 1) → ℝ := Fin.cons (a₀ + a₁) tail
  let f₂ : Fin (k + 2) → ℝ := Fin.cons a₀ (Fin.cons a₁ tail : Fin (k + 1) → ℝ)
  have hcongr : ∑ m ∈ Finset.range i.1,
        (if hm : m + 1 < k + 1 then f₁ ⟨m + 1, hm⟩ else 0) =
      ∑ m ∈ Finset.range i.1,
        (if hm : m + 1 + 1 < k + 2 then f₂ ⟨m + 1 + 1, hm⟩ else 0) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < k := Nat.lt_trans (Finset.mem_range.mp hm) i.isLt
    have h1 : (⟨m + 1, Nat.succ_lt_succ hm_lt⟩ : Fin (k + 1)) = (⟨m, hm_lt⟩ : Fin k).succ := rfl
    have h2 : (⟨m + 1 + 1, Nat.succ_lt_succ (Nat.succ_lt_succ hm_lt)⟩ : Fin (k + 2)) =
        (⟨m, hm_lt⟩ : Fin k).succ.succ := rfl
    simp only [Nat.succ_lt_succ hm_lt, Nat.succ_lt_succ (Nat.succ_lt_succ hm_lt), ↓reduceDIte,
      h1, h2]
    rfl
  have hf1 : f₁ 0 = a₀ + a₁ := rfl
  have hf20 : f₂ 0 = a₀ := rfl
  have hf21 : f₂ 1 = a₁ := rfl
  change (∑ m ∈ Finset.range i.1, if hm : m + 1 < k + 1 then f₁ ⟨m + 1, hm⟩ else 0) + f₁ 0 =
    (∑ m ∈ Finset.range i.1, if hm : m + 1 + 1 < k + 2 then f₂ ⟨m + 1 + 1, hm⟩ else 0) +
      f₂ 1 + f₂ 0
  rw [hcongr, hf1, hf20, hf21]
  ring

/-- Summation-by-parts identity for affine combinations: whenever $\sum_{i=0}^k \alpha_i = 1$
and $\omega_i = \sum_{j=0}^i \alpha_j$,
$$\sum_{i=0}^k \alpha_i v_i = v_k - \sum_{i=0}^{k-1} \omega_i (v_{i+1} - v_i).$$ -/
theorem affine_combination_eq_last_sub_diff {V : Type*} [AddCommGroup V] [Module ℝ V] :
    ∀ {k : ℕ} (v : Fin (k + 1) → V) {α : Fin (k + 1) → ℝ},
      (∑ i : Fin (k + 1), α i = 1) →
      ∑ i : Fin (k + 1), α i • v i =
        v (Fin.last k) - ∑ i : Fin k, aaCumSum α i • (v i.succ - v i.castSucc)
  | 0, v, α, hα => by
    rw [Fin.sum_univ_one] at hα
    simp [hα]
  | k + 1, v, α, hα => by
    let α' : Fin (k + 1) → ℝ := Fin.cons (α 0 + α 1) (fun i : Fin k ↦ α i.succ.succ)
    let v' : Fin (k + 1) → V := fun i ↦ v i.succ
    have hα_decomp : α =
        Fin.cons (α 0) (Fin.cons (α 1) (fun i : Fin k ↦ α i.succ.succ) : Fin (k + 1) → ℝ) := by
      ext j
      refine Fin.cases rfl (fun j' ↦ ?_) j
      refine Fin.cases rfl (fun _ ↦ rfl) j'
    have hα' : ∑ i : Fin (k + 1), α' i = 1 := by
      rw [← hα, Fin.sum_univ_succ (f := α), Fin.sum_univ_succ (f := fun i : Fin (k + 1) ↦ α i.succ),
        Fin.sum_univ_succ (f := α')]
      simp only [α', Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one, add_assoc]
    have ih := affine_combination_eq_last_sub_diff v' hα'
    have hcum0 : aaCumSum α 0 = α 0 := by
      rw [aaCumSum_apply, sum_filter_le_eq_sum_range]
      simp
    have hcum_succ : ∀ i : Fin k, aaCumSum α i.succ = aaCumSum α' i := by
      intro i
      rw [hα_decomp]
      exact (aaCumSum_cons_succ (α 0) (α 1) (fun j : Fin k ↦ α j.succ.succ) i).symm
    have hrest : ∑ i : Fin (k + 1), α i.succ • v i.succ =
        (∑ i : Fin (k + 1), α' i • v' i) - α 0 • v 1 := by
      rw [Fin.sum_univ_succ (f := fun i : Fin (k + 1) ↦ α i.succ • v i.succ),
        Fin.sum_univ_succ (f := fun i : Fin (k + 1) ↦ α' i • v' i)]
      simp only [α', v', Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one, add_smul]
      abel
    rw [Fin.sum_univ_succ, hrest, ih, Fin.sum_univ_succ]
    have hlast : v' (Fin.last k) = v (Fin.last (k + 1)) := rfl
    simp only [v', hlast, Fin.succ_castSucc, Fin.succ_zero_eq_one, Fin.castSucc_zero,
      hcum0, hcum_succ, smul_sub]
    abel

/-- For $\xi = 0$ and $\sum_{i=0}^k \alpha_i = 1$, the constrained objective `aaObjective r 0 α`
coincides with `aaUnconstrainedObjective` evaluated at $\omega = \mathrm{aaCumSum}(\alpha)$. -/
theorem aaObjective_zero_eq_unconstrained {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℕ} (r : Fin (k + 1) → H) {α : Fin (k + 1) → ℝ}
    (hα : ∑ i : Fin (k + 1), α i = 1) :
    aaObjective r 0 α =
      aaUnconstrainedObjective (r (Fin.last k)) (fun i : Fin k ↦ r i.succ - r i.castSucc)
        (aaCumSum α) := by
  rw [aaObjective_def, aaUnconstrainedObjective_def, zero_mul, zero_mul, add_zero,
    affine_combination_eq_last_sub_diff r hα]

/-- Equivalence between the constrained simplex least-squares problem (`IsSimplexMinimizer r 0 α`)
and the unconstrained difference least-squares problem (`aaUnconstrainedObjective`) under the
cumulative-sum bijection $\omega_i = \sum_{j=0}^i \alpha_j$. -/
theorem aa_constrained_iff_unconstrained {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℕ} (r : Fin (k + 1) → H) (α : Fin (k + 1) → ℝ) :
    IsSimplexMinimizer r 0 α ↔
      (∑ i : Fin (k + 1), α i = 1) ∧
        ∀ ω : Fin k → ℝ,
          aaUnconstrainedObjective (r (Fin.last k)) (fun i : Fin k ↦ r i.succ - r i.castSucc)
            (aaCumSum α) ≤
          aaUnconstrainedObjective (r (Fin.last k)) (fun i : Fin k ↦ r i.succ - r i.castSucc)
            ω := by
  rw [isSimplexMinimizer_iff]
  refine ⟨fun ⟨hα, hmin⟩ ↦ ⟨hα, fun ω ↦ ?_⟩, fun ⟨hα, hmin⟩ ↦ ⟨hα, fun α' hα' ↦ ?_⟩⟩
  · rw [← aaObjective_zero_eq_unconstrained r hα]
    have h1 := hmin (aaDiffWeights ω) (sum_aaDiffWeights ω)
    rw [aaObjective_zero_eq_unconstrained r (sum_aaDiffWeights ω), aaCumSum_aaDiffWeights] at h1
    exact h1
  · rw [aaObjective_zero_eq_unconstrained r hα, aaObjective_zero_eq_unconstrained r hα']
    exact hmin (aaCumSum α')

end AndersonUnconstrained

/-! ### Quasi-Newton Step and Multi-Secant Identities (`rem:QN-AA`) -/

section AndersonQuasiNewton

/-- Quasi-Newton inverse Jacobian approximation
$G_n = I + (\Delta \mathscr{Y}_n - \Delta \mathscr{R}_n)
(\Delta \mathscr{R}_n^T \Delta \mathscr{R}_n)^{-1} \Delta \mathscr{R}_n^T$
in Remark 1 (`rem:QN-AA`). Note that `ms.tex:337` contains a typographical swap writing
$G_n \Delta \mathscr{Y}_n = \Delta \mathscr{R}_n$; this matrix satisfies the true inverse
multi-secant identity $G_n \Delta \mathscr{R}_n = \Delta \mathscr{Y}_n$. -/
@[expose] noncomputable def andersonQuasiNewtonOp {d k : ℕ} (ΔY ΔR : Matrix (Fin d) (Fin k) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  1 + (ΔY - ΔR) * (ΔRᵀ * ΔR)⁻¹ * ΔRᵀ

/-- Definitional unfolding of `andersonQuasiNewtonOp`. -/
theorem andersonQuasiNewtonOp_def {d k : ℕ} (ΔY ΔR : Matrix (Fin d) (Fin k) ℝ) :
    andersonQuasiNewtonOp ΔY ΔR = 1 + (ΔY - ΔR) * (ΔRᵀ * ΔR)⁻¹ * ΔRᵀ :=
  rfl

/-- Evaluation lemma for `andersonQuasiNewtonOp`. -/
@[simp]
theorem andersonQuasiNewtonOp_apply {d k : ℕ} (ΔY ΔR : Matrix (Fin d) (Fin k) ℝ) :
    andersonQuasiNewtonOp ΔY ΔR = 1 + (ΔY - ΔR) * (ΔRᵀ * ΔR)⁻¹ * ΔRᵀ :=
  rfl

/-- First-order optimality condition for `aaUnconstrainedObjective`: any minimizer $\omega$
satisfies $\langle r_{\mathrm{last}} - \sum_{i=0}^{k-1} \omega_i \Delta r_i, \Delta r_j \rangle = 0$
for every $j \in \{0, \dots, k-1\}$. -/
theorem aaUnconstrainedObjective_minimizer_inner_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {k : ℕ} {rLast : H} {dr : Fin k → H} {ω : Fin k → ℝ}
    (hmin : ∀ ω' : Fin k → ℝ,
      aaUnconstrainedObjective rLast dr ω ≤ aaUnconstrainedObjective rLast dr ω')
    (j : Fin k) :
    ⟪rLast - ∑ i : Fin k, ω i • dr i, dr j⟫_ℝ = 0 := by
  let u := rLast - ∑ i : Fin k, ω i • dr i
  let c := ⟪u, dr j⟫_ℝ
  let a := ‖dr j‖ ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  have hvar : ∀ t : ℝ, 0 ≤ -2 * t * c + t ^ 2 * a := by
    intro t
    have hle := hmin (fun i : Fin k ↦ ω i + if i = j then t else 0)
    rw [aaUnconstrainedObjective_def, aaUnconstrainedObjective_def] at hle
    change ‖u‖ ^ 2 ≤ ‖rLast - ∑ i : Fin k, (ω i + if i = j then t else 0) • dr i‖ ^ 2 at hle
    have hvec : rLast - ∑ i : Fin k, (ω i + if i = j then t else 0) • dr i = u - t • dr j := by
      simp only [u, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      abel
    rw [hvec] at hle
    rw [norm_sub_sq_real u (t • dr j), norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right] at hle
    linarith
  have hspec := hvar (c / (a + 1))
  have ha1 : 0 < a + 1 := by linarith
  have ha2 : 0 < a + 2 := by linarith
  have hident : -2 * (c / (a + 1)) * c + (c / (a + 1)) ^ 2 * a =
      -(c ^ 2 * (a + 2)) / (a + 1) ^ 2 := by
    field_simp [ha1.ne']
    ring
  rw [hident] at hspec
  have hnum_le : c ^ 2 * (a + 2) ≤ 0 := by
    rcases div_nonneg_iff.mp hspec with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · exfalso; linarith [sq_pos_of_pos ha1]
  have hc_sq : c ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hnum_le ha2
  exact sq_eq_zero_iff.mp (le_antisymm hc_sq (sq_nonneg c))

/-- Normal equations on $\mathbb{R}^d$: any minimizer $\omega$ of `aaUnconstrainedObjective`
for column differences $\Delta R$ satisfies
$(\Delta R^T \Delta R)\omega = \Delta R^T r_{\mathrm{last}}$. -/
theorem aaUnconstrainedObjective_minimizer_normal_eq {d k : ℕ}
    (rLast : EuclideanSpace ℝ (Fin d)) (ΔR : Matrix (Fin d) (Fin k) ℝ) {ω : Fin k → ℝ}
    (hmin : ∀ ω' : Fin k → ℝ,
      aaUnconstrainedObjective rLast (fun i : Fin k ↦ WithLp.toLp 2 (ΔR.col i)) ω ≤
      aaUnconstrainedObjective rLast (fun i : Fin k ↦ WithLp.toLp 2 (ΔR.col i)) ω') :
    (ΔRᵀ * ΔR) *ᵥ ω = ΔRᵀ *ᵥ rLast.ofLp := by
  ext j
  have horth := aaUnconstrainedObjective_minimizer_inner_eq_zero hmin j
  have hinner : ∀ u : EuclideanSpace ℝ (Fin d),
      ⟪u, WithLp.toLp 2 (ΔR.col j)⟫_ℝ = ∑ a : Fin d, ΔR a j * u.ofLp a := by
    intro u
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Matrix.col_apply]
  rw [hinner] at horth
  have hsub : (rLast - ∑ i : Fin k, ω i • WithLp.toLp 2 (ΔR.col i)).ofLp =
      rLast.ofLp - ΔR *ᵥ ω := by
    ext a
    simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]
  rw [hsub] at horth
  have hexpand : ∑ a : Fin d, ΔR a j * (rLast.ofLp - ΔR *ᵥ ω) a =
      (ΔRᵀ *ᵥ rLast.ofLp) j - ((ΔRᵀ * ΔR) *ᵥ ω) j := by
    have h1 : ∑ a : Fin d, ΔR a j * (rLast.ofLp - ΔR *ᵥ ω) a =
        (∑ a : Fin d, ΔR a j * rLast.ofLp a) - ∑ a : Fin d, ΔR a j * (ΔR *ᵥ ω) a := by
      simp only [Pi.sub_apply, mul_sub]
      exact Finset.sum_sub_distrib (fun a ↦ ΔR a j * rLast.ofLp a)
        (fun a ↦ ΔR a j * (ΔR *ᵥ ω) a)
    have h2 : ∑ a : Fin d, ΔR a j * (ΔR *ᵥ ω) a = ((ΔRᵀ * ΔR) *ᵥ ω) j := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h1, h2]
    rfl
  rw [hexpand] at horth
  exact (sub_eq_zero.mp horth).symm

/-- Quasi-Newton step identity (`ms.tex:334-337`): for unregularized Anderson acceleration
($\xi = 0$) with invertible Gram matrix $\Delta \mathscr{R}_n^T \Delta \mathscr{R}_n$,
$$\sum_{i=0}^k \alpha_i x_i = y_k - G_n r_k, \qquad
G_n = I + (\Delta \mathscr{Y}_n - \Delta \mathscr{R}_n)
(\Delta \mathscr{R}_n^T \Delta \mathscr{R}_n)^{-1} \Delta \mathscr{R}_n^T.$$ -/
theorem anderson_quasiNewton_step {d k : ℕ}
    {x y r : Fin (k + 1) → EuclideanSpace ℝ (Fin d)}
    (hr : ∀ i : Fin (k + 1), r i = y i - x i)
    {ΔY ΔR : Matrix (Fin d) (Fin k) ℝ}
    (hΔY : ∀ i : Fin k, ΔY.col i = (y i.succ - y i.castSucc).ofLp)
    (hΔR : ∀ i : Fin k, ΔR.col i = (r i.succ - r i.castSucc).ofLp)
    (hInv : IsUnit (ΔRᵀ * ΔR).det)
    {α : Fin (k + 1) → ℝ} (hmin : IsSimplexMinimizer r 0 α) :
    ∑ i : Fin (k + 1), α i • x i =
      y (Fin.last k) -
        WithLp.toLp 2 ((andersonQuasiNewtonOp ΔY ΔR) *ᵥ (r (Fin.last k)).ofLp) := by
  rw [aa_constrained_iff_unconstrained r α] at hmin
  rcases hmin with ⟨hα, hunc⟩
  have hunc' : ∀ ω' : Fin k → ℝ,
      aaUnconstrainedObjective (r (Fin.last k))
        (fun i : Fin k ↦ WithLp.toLp 2 (ΔR.col i)) (aaCumSum α) ≤
      aaUnconstrainedObjective (r (Fin.last k))
        (fun i : Fin k ↦ WithLp.toLp 2 (ΔR.col i)) ω' := by
    have hcol_eq : (fun i : Fin k ↦ WithLp.toLp 2 (ΔR.col i)) =
        (fun i : Fin k ↦ r i.succ - r i.castSucc) := by
      ext i
      rw [hΔR i]
    simpa only [hcol_eq] using hunc
  have hnorm_eq : (ΔRᵀ * ΔR) *ᵥ (aaCumSum α) = ΔRᵀ *ᵥ (r (Fin.last k)).ofLp :=
    aaUnconstrainedObjective_minimizer_normal_eq (r (Fin.last k)) ΔR hunc'
  have hω_sol : aaCumSum α = ((ΔRᵀ * ΔR)⁻¹ * ΔRᵀ) *ᵥ (r (Fin.last k)).ofLp := by
    rw [← Matrix.mulVec_mulVec, ← hnorm_eq, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hInv, Matrix.one_mulVec]
  have hx_comb : ∑ i : Fin (k + 1), α i • x i =
      y (Fin.last k) - (r (Fin.last k) +
        ∑ i : Fin k, aaCumSum α i • ((y i.succ - y i.castSucc) - (r i.succ - r i.castSucc))) := by
    have hsum_x : ∑ i : Fin (k + 1), α i • x i =
        (∑ i : Fin (k + 1), α i • y i) - ∑ i : Fin (k + 1), α i • r i := by
      have hx_eq : ∀ i : Fin (k + 1), x i = y i - r i := fun i ↦ by rw [hr i]; abel
      simp only [hx_eq, smul_sub]
      exact Finset.sum_sub_distrib (fun i ↦ α i • y i) (fun i ↦ α i • r i)
    have hsum_diff :
        ∑ i : Fin k, aaCumSum α i • ((y i.succ - y i.castSucc) - (r i.succ - r i.castSucc)) =
          (∑ i : Fin k, aaCumSum α i • (y i.succ - y i.castSucc)) -
            ∑ i : Fin k, aaCumSum α i • (r i.succ - r i.castSucc) := by
      simp_rw [smul_sub]
      exact Finset.sum_sub_distrib
        (fun i ↦ aaCumSum α i • y i.succ - aaCumSum α i • y i.castSucc)
        (fun i ↦ aaCumSum α i • r i.succ - aaCumSum α i • r i.castSucc)
    rw [hsum_x, affine_combination_eq_last_sub_diff y hα,
      affine_combination_eq_last_sub_diff r hα, hsum_diff]
    abel
  rw [hx_comb]
  congr 1
  ext a
  have hG : (andersonQuasiNewtonOp ΔY ΔR) *ᵥ (r (Fin.last k)).ofLp =
      (r (Fin.last k)).ofLp + (ΔY - ΔR) *ᵥ aaCumSum α := by
    rw [andersonQuasiNewtonOp_def, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mul_assoc,
      ← Matrix.mulVec_mulVec, ← hω_sol]
  rw [hG]
  simp only [WithLp.ofLp_add, WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.sub_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hya : (y i.succ - y i.castSucc).ofLp a = ΔY a i := by
    simpa [Matrix.col_apply] using (congr_fun (hΔY i) a).symm
  have hra : (r i.succ - r i.castSucc).ofLp a = ΔR a i := by
    simpa [Matrix.col_apply] using (congr_fun (hΔR i) a).symm
  rw [WithLp.ofLp_sub, Pi.sub_apply, hya, hra]
  exact mul_comm _ _

/-- Exact inverse multi-secant identity for the Anderson acceleration quasi-Newton operator
$G_n = I + (\Delta \mathscr{Y}_n - \Delta \mathscr{R}_n)
(\Delta \mathscr{R}_n^T \Delta \mathscr{R}_n)^{-1} \Delta \mathscr{R}_n^T$:
whenever $\Delta \mathscr{R}_n^T \Delta \mathscr{R}_n$ is invertible,
$$G_n \Delta \mathscr{R}_n = \Delta \mathscr{Y}_n.$$
(Corrects the typographical swap $G_n \Delta \mathscr{Y}_n = \Delta \mathscr{R}_n$ in
`ms.tex:337`.) -/
theorem anderson_multisecant_identity {d k : ℕ} (ΔY ΔR : Matrix (Fin d) (Fin k) ℝ)
    (hInv : IsUnit (ΔRᵀ * ΔR).det) :
    andersonQuasiNewtonOp ΔY ΔR * ΔR = ΔY := by
  rw [andersonQuasiNewtonOp_def, Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hInv, Matrix.mul_one, add_sub_cancel]

end AndersonQuasiNewton

end Papers.arxiv_2203_00028
