module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iyanuoluwa Emiola, "Q-linear Convergence of
   Distributed Optimization with Barzilai-Borwein Step Sizes", arXiv:2206.09285v1,
   https://arxiv.org/abs/2206.09285. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.BarzilaiBorwein
public import PaperLib.Optimization.FirstOrder.DistributedGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2206_09285.DistributedBB

import PaperLib.Optimization.FirstOrder.HeavyBall
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Positivity

/-!
# Compiling Counterexamples to Literal Claims in arXiv:2206.09285v1

This module constructs explicit counterexamples to several literal inequalities and convergence
claims in Iyanuoluwa Emiola, *"Q-linear Convergence of Distributed Optimization with
Barzilai-Borwein Step Sizes"* (`arXiv:2206.09285v1`).

- **Full distributed BB1/BB2 trajectory counterexamples**
  (`counterexample_main_theorem_and_neighborhood_lemmas`,
  `counterexample_consensus_bound_initial_disagreement`,
  `counterexample_consensus_bound_uncoordinated_stepsizes`, and
  `counterexample_superlinear_distributed`): each construction exhibits $C^\infty$ strongly convex,
  $L$-smooth local and global objectives, a symmetric strictly positive doubly stochastic mixing
  matrix with $\lambda = 1 / 2 \in (0, 1)$, uniformly bounded iterates and gradients, strict
  secant curvature $0 < \langle s_i(k), y_i(k) \rangle$ for all $k$ and $i$, and exact
  distributed Barzilai-Borwein (`distBB1Iter` and `distBB2Iter`) step sizes lying in the stated
  spectral intervals $[1 / L, 1 / \mu]$ (and $[1 / L_i, 2 / (\mu_i + L_i)]$ where applicable).
- **Algebraic and pointwise sub-claim refutations**
  (`counterexample_cumulative_stepsize_index`, `counterexample_average_stepsize_harmonic_bound`,
  and `counterexample_superlinear_ratio_nonneg`): standalone refutations of the off-by-one
  cumulative step-size inequality, the single-step harmonic step-size bound on a $C^\infty$
  $\mu$-strongly convex $L$-smooth quadratic with $\mu < L$ and $0 < \langle s_i, y_i \rangle$,
  and the strict `< 0` error-ratio limit in any normed space.

1. `Papers.arxiv_2206_09285.counterexample_main_theorem_and_neighborhood_lemmas`:
   Refutes Theorem 1, Lemma 4, and
   Lemma 6 via a two-agent heterogeneous 1D quadratic system
   where both BB1 and BB2 step sizes remain constant in $[1 / L_i, 2 / (\mu_i + L_i)]$ (with
   network average in $[1 / L, 2 / (\mu + L)]$), yet the network mean stays equal to $1 / 6 \neq 0$
   for all $k \ge 1$ and the agent iterates converge to $(13 / 18, -7 / 18) \neq (0, 0)$.
2. `Papers.arxiv_2206_09285.counterexample_consensus_bound_initial_disagreement`:
   Refutes the omitted initial-disagreement term in Lemma 3 and Lemma 5 at $k = 0$ via an exact
   distributed BB1/BB2 trajectory with $W = \mathrm{twoAgentMixMatrix}(1/4)$ ($\lambda = 1/2$),
   $f_i(x) = \frac{1}{2}x^2$, $x_0 = (1, -1)$, and $\alpha_0 = (1, 1)$.
3. `Papers.arxiv_2206_09285.counterexample_consensus_bound_uncoordinated_stepsizes`:
   Refutes the single-agent step-size factor in Lemma 3 and Lemma 5 even from consensus
   initialization $x_0 = (0, 0)$ via an exact heterogeneous distributed BB1/BB2 trajectory with
   $W = \mathrm{twoAgentMixMatrix}(1/4)$ ($\lambda = 1/2$) and uncoordinated BB1/BB2 step sizes
   $\alpha_0 = (1 / 10, 1)$.
4. `Papers.arxiv_2206_09285.counterexample_cumulative_stepsize_index`:
   Refutes the off-by-one cumulative step-size bound
   $\bigl(\sum_{m=0}^k \alpha_i^2(m)\bigr)^{1/2} \le \sqrt{k} / \mu$ in Lemma 3 and Lemma 5.
5. `Papers.arxiv_2206_09285.counterexample_average_stepsize_harmonic_bound`:
   Refutes Corollary 1 asserting that the network-average BB1/BB2 step size
   always satisfies $\overline{\alpha_{i1}}(k) \le 2 / (\mu + L)$ when $\mu < L$.
6. `Papers.arxiv_2206_09285.counterexample_superlinear_ratio_nonneg` and
   `Papers.arxiv_2206_09285.counterexample_superlinear_distributed`:
   Refute the strict negative limit ratio in Section 6 and show that
   distributed BB on an isotropic quadratic ($\mu_i = L_i = 1$, $\mu = L = 2$) with unit initial
   step sizes converges to $(2 / 3, -2 / 3) \neq (0, 0)$.

## Main declarations

- `Papers.arxiv_2206_09285.counterexample_main_theorem_and_neighborhood_lemmas`
- `Papers.arxiv_2206_09285.counterexample_consensus_bound_initial_disagreement`
- `Papers.arxiv_2206_09285.counterexample_consensus_bound_uncoordinated_stepsizes`
- `Papers.arxiv_2206_09285.counterexample_cumulative_stepsize_index`
- `Papers.arxiv_2206_09285.counterexample_average_stepsize_harmonic_bound`
- `Papers.arxiv_2206_09285.counterexample_superlinear_ratio_nonneg`
- `Papers.arxiv_2206_09285.counterexample_superlinear_distributed`

## Source correspondence

Anchored to `main.tex` (`arXiv:2206.09285v1`, 2022-06-18):
- Section 5.1–5.2:
  Items 1–5.
- Section 6: Item 6.

## Formalization Notes

None (this module houses the formal counterexample witnesses).
-/

public section

noncomputable section

namespace Papers.arxiv_2206_09285

open Filter Finset Matrix Optimization Set TauCeti
open scoped InnerProductSpace MatrixOrder RealInnerProductSpace

private lemma opNorm_twoAgent_sub_centering_le (p r : ℝ) (hr : |1 - 2 * p| ≤ r)
    (u : EuclideanSpace ℝ (Fin 2)) :
    ‖(twoAgentMixMatrix p - centeringMatrix 2).toEuclideanLin u‖ ≤ r * ‖u‖ :=
  (opNorm_twoAgentMixMatrix_sub_centering p u).trans
    (mul_le_mul_of_nonneg_right hr (norm_nonneg _))

private lemma twoAgentMixMatrix_props {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hr : |1 - 2 * p| ≤ r) :
    let W : Matrix (Fin 2) (Fin 2) ℝ := twoAgentMixMatrix p
    (∀ i j : Fin 2, 0 < W i j) ∧
    W.IsSymm ∧
    W ∈ doublyStochastic ℝ (Fin 2) ∧
    ∀ u : EuclideanSpace ℝ (Fin 2),
      ‖(W - centeringMatrix 2).toEuclideanLin u‖ ≤ r * ‖u‖ := by
  intro W
  refine ⟨fun i j ↦ ?_, twoAgentMixMatrix_isSymm p,
    twoAgentMixMatrix_mem_doublyStochastic hp0.le hp1.le,
    opNorm_twoAgent_sub_centering_le p r hr⟩
  fin_cases i <;> fin_cases j <;> simp [W, twoAgentMixMatrix_apply] <;> linarith

private lemma convexOn_univ_quad {p q r : ℝ} (hp : 0 ≤ p) :
    ConvexOn ℝ Set.univ (fun x : ℝ ↦ p * x ^ 2 + q * x + r) := by
  refine ⟨convex_univ, fun x _ y _ s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul]
  obtain rfl : t = 1 - s := by linarith
  have hid :
      s * (p * x ^ 2 + q * x + r) + (1 - s) * (p * y ^ 2 + q * y + r) -
        (p * (s * x + (1 - s) * y) ^ 2 + q * (s * x + (1 - s) * y) + r) =
      p * s * (1 - s) * (x - y) ^ 2 := by ring
  rw [← sub_nonneg, hid]
  positivity

private lemma contDiff_q1d (a b c : ℝ) :
    ContDiff ℝ 2 (fun x : ℝ ↦ a * (x - b) ^ 2 + c) := by
  have hid : ContDiff ℝ ⊤ (fun x : ℝ ↦ x) := contDiff_id
  have hsub : ContDiff ℝ ⊤ (fun x : ℝ ↦ x - b) := hid.sub contDiff_const
  have hpow : ContDiff ℝ ⊤ (fun x : ℝ ↦ (x - b) ^ 2) := hsub.pow 2
  have hmul : ContDiff ℝ ⊤ (fun x : ℝ ↦ a * (x - b) ^ 2) := contDiff_const.mul hpow
  exact (hmul.add contDiff_const).of_le le_top

private lemma hasFDerivAt_q1d (a b c x : ℝ) :
    HasFDerivAt (fun z : ℝ ↦ a * (z - b) ^ 2 + c) (innerSL ℝ ((2 * a) * (x - b))) x := by
  have hsub : HasFDerivAt (fun z : ℝ ↦ z - b) (ContinuousLinearMap.id ℝ ℝ) x :=
    (hasFDerivAt_id x).sub_const b
  have hmul : HasFDerivAt (fun z : ℝ ↦ a * (z - b) ^ 2 + c)
      (a • ((x - b) • ContinuousLinearMap.id ℝ ℝ + (x - b) • ContinuousLinearMap.id ℝ ℝ)) x := by
    convert ((hsub.mul hsub).const_mul a).add_const c using 1
    ext z
    simp [Pi.mul_apply, sq]
  refine hmul.congr_fderiv ?_
  ext
  simp [smul_eq_mul]
  ring

private lemma strongConvexOn_q1d {a μ : ℝ} (ha : μ ≤ 2 * a) (b c : ℝ) :
    StrongConvexOn Set.univ μ (fun x : ℝ ↦ a * (x - b) ^ 2 + c) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun x : ℝ ↦ (a * (x - b) ^ 2 + c) - μ / 2 * ‖x‖ ^ 2) =
      fun x : ℝ ↦ (a - μ / 2) * x ^ 2 + (-2 * a * b) * x + (a * b ^ 2 + c) := by
    ext x
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  rw [heq]
  exact convexOn_univ_quad (by linarith)

private lemma hasLipschitzGrad_q1d {a L : ℝ} (ha0 : 0 ≤ a) (haL : 2 * a ≤ L) (b c : ℝ) :
    HasLipschitzGrad L (fun x : ℝ ↦ a * (x - b) ^ 2 + c) (fun x : ℝ ↦ (2 * a) * (x - b)) := by
  refine ⟨by linarith, fun x ↦ hasFDerivAt_q1d a b c x, fun x y ↦ ?_⟩
  rw [show (2 * a) * (x - b) - (2 * a) * (y - b) = (2 * a) * (x - y) by ring,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith), ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right haL (norm_nonneg _)

private lemma bbStepLong_real_linear {s c : ℝ} (hs : s ≠ 0) :
    bbStepLong s (c * s) = 1 / c := by
  rw [bbStepLong_def, ← smul_eq_mul, real_inner_smul_right,
    real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  by_cases hc : c = 0
  · subst hc; simp
  · field_simp

private lemma bbStepShort_real_linear {s c : ℝ} (hs : s ≠ 0) :
    bbStepShort s (c * s) = 1 / c := by
  rw [bbStepShort_def, ← smul_eq_mul, real_inner_smul_right, real_inner_self_eq_norm_sq,
    norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
  by_cases hc : c = 0
  · subst hc; simp
  · field_simp

private lemma distBB1Iter_eq_of_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x₀ : Fin n → E)
    (hbb : ∀ (k : ℕ) (i : Fin n),
      let x := distGradSeq W g (fun _ ↦ α₀) x₀
      bbStepLong (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i) :
    distBB1Iter W g α₀ x₀ = distGradSeq W g (fun _ ↦ α₀) x₀ := by
  let x := distGradSeq W g (fun _ ↦ α₀) x₀
  have hle : ∀ k m : ℕ, m ≤ k → distBB1Iter W g α₀ x₀ m = x m := by
    intro k
    induction k with
    | zero =>
      intro m hm
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      rfl
    | succ k ih =>
      intro m hm
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · cases k with
        | zero =>
          rw [distBB1Iter_one, distConsensusStep_eq_distGradStep]
          rfl
        | succ j =>
          rw [distBB1Iter_succ]
          have hj : distBB1Iter W g α₀ x₀ j = x j := ih j (by omega)
          have hj1 : distBB1Iter W g α₀ x₀ (j + 1) = x (j + 1) := ih (j + 1) (by omega)
          have hstep : distBBStep1 g α₀ (distBB1Iter W g α₀ x₀) (j + 1) = α₀ := by
            ext i
            rw [distBBStep1_succ, distStepDev_apply, distGradDev_apply, hj, hj1]
            exact hbb j i
          rw [hstep, hj1, distConsensusStep_eq_distGradStep]
          rfl
      · exact ih m (Nat.lt_succ_iff.mp hlt)
  ext k i
  exact congrFun (hle k k le_rfl) i

private lemma distBB2Iter_eq_of_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x₀ : Fin n → E)
    (hbb : ∀ (k : ℕ) (i : Fin n),
      let x := distGradSeq W g (fun _ ↦ α₀) x₀
      bbStepShort (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i) :
    distBB2Iter W g α₀ x₀ = distGradSeq W g (fun _ ↦ α₀) x₀ := by
  let x := distGradSeq W g (fun _ ↦ α₀) x₀
  have hle : ∀ k m : ℕ, m ≤ k → distBB2Iter W g α₀ x₀ m = x m := by
    intro k
    induction k with
    | zero =>
      intro m hm
      obtain rfl : m = 0 := Nat.le_zero.mp hm
      rfl
    | succ k ih =>
      intro m hm
      rcases Nat.eq_or_lt_of_le hm with rfl | hlt
      · cases k with
        | zero =>
          rw [distBB2Iter_one, distConsensusStep_eq_distGradStep]
          rfl
        | succ j =>
          rw [distBB2Iter_succ]
          have hj : distBB2Iter W g α₀ x₀ j = x j := ih j (by omega)
          have hj1 : distBB2Iter W g α₀ x₀ (j + 1) = x (j + 1) := ih (j + 1) (by omega)
          have hstep : distBBStep2 g α₀ (distBB2Iter W g α₀ x₀) (j + 1) = α₀ := by
            ext i
            rw [distBBStep2_succ, distStepDev_apply, distGradDev_apply, hj, hj1]
            exact hbb j i
          rw [hstep, hj1, distConsensusStep_eq_distGradStep]
          rfl
      · exact ih m (Nat.lt_succ_iff.mp hlt)
  ext k i
  exact congrFun (hle k k le_rfl) i

private lemma distBBStep1_eq_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x₀ : Fin n → E)
    (hiter : distBB1Iter W g α₀ x₀ = distGradSeq W g (fun _ ↦ α₀) x₀)
    (hbb : ∀ (k : ℕ) (i : Fin n),
      let x := distGradSeq W g (fun _ ↦ α₀) x₀
      bbStepLong (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i) :
    distBBStep1 g α₀ (distBB1Iter W g α₀ x₀) = fun _ ↦ α₀ := by
  ext k i
  cases k with
  | zero => simp [distBBStep1_zero]
  | succ j =>
    rw [distBBStep1_succ, distStepDev_apply, distGradDev_apply, hiter]
    exact hbb j i

private lemma distBBStep2_eq_const {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → E → E) (α₀ : Fin n → ℝ) (x₀ : Fin n → E)
    (hiter : distBB2Iter W g α₀ x₀ = distGradSeq W g (fun _ ↦ α₀) x₀)
    (hbb : ∀ (k : ℕ) (i : Fin n),
      let x := distGradSeq W g (fun _ ↦ α₀) x₀
      bbStepShort (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i) :
    distBBStep2 g α₀ (distBB2Iter W g α₀ x₀) = fun _ ↦ α₀ := by
  ext k i
  cases k with
  | zero => simp [distBBStep2_zero]
  | succ j =>
    rw [distBBStep2_succ, distStepDev_apply, distGradDev_apply, hiter]
    exact hbb j i

private lemma twoAgent_bb_const {x : ℕ → Fin 2 → ℝ} {g : Fin 2 → ℝ → ℝ} {c α₀ : Fin 2 → ℝ}
    (hne : ∀ k : ℕ, x (k + 1) 0 ≠ x k 0 ∧ x (k + 1) 1 ≠ x k 1)
    (hgdiff : ∀ (k : ℕ) (i : Fin 2),
      g i (x (k + 1) i) - g i (x k i) = c i * (x (k + 1) i - x k i))
    (hc : ∀ i : Fin 2, 1 / c i = α₀ i) :
    (∀ (k : ℕ) (i : Fin 2),
      bbStepLong (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i) ∧
    (∀ (k : ℕ) (i : Fin 2),
      bbStepShort (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i) := by
  refine ⟨fun k i ↦ ?_, fun k i ↦ ?_⟩
  · have hs : x (k + 1) i - x k i ≠ 0 :=
      sub_ne_zero.2 (by fin_cases i <;> [exact (hne k).1; exact (hne k).2])
    rw [hgdiff k i, bbStepLong_real_linear hs, hc i]
  · have hs : x (k + 1) i - x k i ≠ 0 :=
      sub_ne_zero.2 (by fin_cases i <;> [exact (hne k).1; exact (hne k).2])
    rw [hgdiff k i, bbStepShort_real_linear hs, hc i]

/-- Counterexample refuting exact minimizer convergence of distributed Barzilai-Borwein (both BB1
and BB2) and its consensus-average lemmas on heterogeneous strongly convex smooth quadratics:
on `ℝ` with `f₀(x) = (x - 1) ^ 2` (`μ₀ = 1 ≤ L₀ = 3`), `f₁(x) = (3 / 2) * (x + 2 / 3) ^ 2`
(`μ₁ = 1 ≤ L₁ = 3`), global average `fAvg(x) = (5 / 4) * x ^ 2 + 5 / 6` minimized uniquely at
`xStar = 0`, symmetric positive doubly stochastic mixing matrix `W = twoAgentMixMatrix (1 / 4)`
(`lam = 1 / 2`), initial state `x₀ = ![0, 0]`, and initial step sizes `α₀ = ![1 / 2, 1 / 3]`,
every BB1 and BB2 step size equals `α₀` inside `[1 / 3, 2 / (1 + 3)]` (with network
mean `5 / 12` inside `[1 / 3, 2 / (1 + 3)]`), iterates and gradients stay uniformly bounded,
strict secant curvature holds at every step, yet `agentMean (x k) = 1 / 6` for all `k ≥ 1`,
`x k 0 → 13 / 18 ≠ 0`, and `x k 1 → -7 / 18 ≠ 0`. -/
theorem counterexample_main_theorem_and_neighborhood_lemmas :
    let f : Fin 2 → ℝ → ℝ := fun i x ↦
      if i = 0 then (x - 1) ^ 2 else (3 / 2 : ℝ) * (x + 2 / 3) ^ 2
    let g : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then 2 * (x - 1) else 3 * x + 2
    let fTot : ℝ → ℝ := fun x ↦ ∑ i : Fin 2, f i x
    let fAvg : ℝ → ℝ := fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i x
    let gAvg : ℝ → ℝ := fun x ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, g i x
    let W : Matrix (Fin 2) (Fin 2) ℝ := twoAgentMixMatrix (1 / 4 : ℝ)
    let x₀ : Fin 2 → ℝ := ![0, 0]
    let α₀ : Fin 2 → ℝ := ![1 / 2, 1 / 3]
    let x : ℕ → Fin 2 → ℝ := distGradSeq W g (fun _ ↦ α₀) x₀
    (∀ i j : Fin 2, 0 < W i j) ∧
    W.IsSymm ∧
    W ∈ doublyStochastic ℝ (Fin 2) ∧
    ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2),
      ‖(W - centeringMatrix 2).toEuclideanLin u‖ ≤ (1 / 2 : ℝ) * ‖u‖) ∧
    (∀ i : Fin 2, ContDiff ℝ 2 (f i)) ∧
    (∀ i : Fin 2, StrongConvexOn Set.univ (1 : ℝ) (f i)) ∧
    (∀ i : Fin 2, HasLipschitzGrad (3 : ℝ) (f i) (g i)) ∧
    ((1 : ℝ) ≤ 3) ∧
    (∀ z : ℝ, fTot z = (5 / 2 : ℝ) * z ^ 2 + 5 / 3) ∧
    (IsMinOn fTot Set.univ (0 : ℝ) ∧ ∀ z : ℝ, z ≠ 0 → fTot 0 < fTot z) ∧
    StrongConvexOn Set.univ (1 : ℝ) fAvg ∧
    HasLipschitzGrad (3 : ℝ) fAvg gAvg ∧
    (IsMinOn fAvg Set.univ (0 : ℝ) ∧ ∀ z : ℝ, z ≠ 0 → fAvg 0 < fAvg z) ∧
    (∀ k : ℕ, x (k + 1) 0 ≠ x k 0 ∧ x (k + 1) 1 ≠ x k 1) ∧
    (∀ (k : ℕ) (i : Fin 2), 0 < ⟪x (k + 1) i - x k i, g i (x (k + 1) i) - g i (x k i)⟫_ℝ) ∧
    (∀ (k : ℕ) (i : Fin 2),
      bbStepLong (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i) ∧
    (∀ (k : ℕ) (i : Fin 2),
      bbStepShort (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i) ∧
    (∀ i : Fin 2, (1 / 3 : ℝ) ≤ α₀ i ∧ α₀ i ≤ 2 / (1 + 3)) ∧
    (agentMean α₀ = 5 / 12 ∧ (1 / 3 : ℝ) ≤ agentMean α₀ ∧ agentMean α₀ ≤ 2 / (1 + 3)) ∧
    (∀ (k : ℕ) (i : Fin 2), |x k i| ≤ 1 ∧ |g i (x k i)| ≤ 4) ∧
    (∀ k : ℕ, 1 ≤ k → agentMean (x k) = 1 / 6) ∧
    ¬ Tendsto (fun k ↦ agentMean (x k)) atTop (nhds (0 : ℝ)) ∧
    Tendsto (fun k ↦ x k 0) atTop (nhds (13 / 18 : ℝ)) ∧
    Tendsto (fun k ↦ x k 1) atTop (nhds (-7 / 18 : ℝ)) ∧
    ¬ Tendsto (fun k ↦ x k 0) atTop (nhds (0 : ℝ)) ∧
    ¬ Tendsto (fun k ↦ x k 1) atTop (nhds (0 : ℝ)) := by
  intro f g fTot fAvg gAvg W x₀ α₀ x
  obtain ⟨hW_pos, hW_symm, hW_ds, hop⟩ :=
    twoAgentMixMatrix_props (p := 1 / 4) (r := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hlam_mem : (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by norm_num
  have hf_eq0 : f 0 = fun z : ℝ ↦ (1 : ℝ) * (z - 1) ^ 2 + 0 := by
    ext z; simp [f]
  have hf_eq1 : f 1 = fun z : ℝ ↦ (3 / 2 : ℝ) * (z - (-2 / 3 : ℝ)) ^ 2 + 0 := by
    ext z; simp [f]; ring
  have hg_eq0 : g 0 = fun z : ℝ ↦ (2 * (1 : ℝ)) * (z - 1) := by
    ext z; simp [g]
  have hg_eq1 : g 1 = fun z : ℝ ↦ (2 * (3 / 2 : ℝ)) * (z - (-2 / 3 : ℝ)) := by
    ext z; simp [g]; ring
  have hcd : ∀ i : Fin 2, ContDiff ℝ 2 (f i) := fun i ↦ by
    fin_cases i
    · change ContDiff ℝ 2 (f 0); rw [hf_eq0]; exact contDiff_q1d 1 1 0
    · change ContDiff ℝ 2 (f 1); rw [hf_eq1]; exact contDiff_q1d (3 / 2) (-2 / 3) 0
  have hsc : ∀ i : Fin 2, StrongConvexOn Set.univ (1 : ℝ) (f i) := fun i ↦ by
    fin_cases i
    · change StrongConvexOn Set.univ (1 : ℝ) (f 0)
      rw [hf_eq0]; exact strongConvexOn_q1d (by norm_num) 1 0
    · change StrongConvexOn Set.univ (1 : ℝ) (f 1)
      rw [hf_eq1]; exact strongConvexOn_q1d (by norm_num) (-2 / 3) 0
  have hsm : ∀ i : Fin 2, HasLipschitzGrad (3 : ℝ) (f i) (g i) := fun i ↦ by
    fin_cases i
    · change HasLipschitzGrad (3 : ℝ) (f 0) (g 0)
      rw [hf_eq0, hg_eq0]; exact hasLipschitzGrad_q1d (by norm_num) (by norm_num) 1 0
    · change HasLipschitzGrad (3 : ℝ) (f 1) (g 1)
      rw [hf_eq1, hg_eq1]; exact hasLipschitzGrad_q1d (by norm_num) (by norm_num) (-2 / 3) 0
  have hfTot_eq : ∀ z : ℝ, fTot z = (5 / 2 : ℝ) * z ^ 2 + 5 / 3 := fun z ↦ by
    simp only [fTot, Fin.sum_univ_two, f, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  have hminTot : IsMinOn fTot Set.univ (0 : ℝ) ∧ ∀ z : ℝ, z ≠ 0 → fTot 0 < fTot z := by
    refine ⟨fun z _ ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, hfTot_eq]; norm_num; positivity
    · simp only [hfTot_eq]; nlinarith [sq_pos_of_ne_zero hz]
  have hfAvg_eq : fAvg = fun z : ℝ ↦ (5 / 4 : ℝ) * (z - 0) ^ 2 + 5 / 6 := by
    ext z
    simp only [fAvg, Fin.sum_univ_two, f, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  have hgAvg_eq : gAvg = fun z : ℝ ↦ (2 * (5 / 4 : ℝ)) * (z - 0) := by
    ext z
    simp only [gAvg, Fin.sum_univ_two, g, Fin.isValue, ↓reduceIte, Fin.reduceEq, smul_eq_mul]
    ring
  have hscAvg : StrongConvexOn Set.univ (1 : ℝ) fAvg := by
    rw [hfAvg_eq]; exact strongConvexOn_q1d (by norm_num) 0 (5 / 6)
  have hsmAvg : HasLipschitzGrad (3 : ℝ) fAvg gAvg := by
    rw [hfAvg_eq, hgAvg_eq]; exact hasLipschitzGrad_q1d (by norm_num) (by norm_num) 0 (5 / 6)
  have hminAvg : IsMinOn fAvg Set.univ (0 : ℝ) ∧ ∀ z : ℝ, z ≠ 0 → fAvg 0 < fAvg z := by
    refine ⟨fun z _ ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, hfAvg_eq]; norm_num; positivity
    · simp only [hfAvg_eq]; nlinarith [sq_pos_of_ne_zero hz]
  have hform : ∀ m : ℕ,
      x (m + 1) 0 = 13 / 18 - (5 / 9 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1) ∧
      x (m + 1) 1 = -7 / 18 + (5 / 9 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      simp only [x, distGradSeq_succ, distGradSeq_zero, distGradStep_apply, mixAgents_apply,
        Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, x₀, α₀, g,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    | succ m ih =>
      dsimp only [x] at ih ⊢
      rw [distGradSeq_succ (k := m + 1)]
      simp only [distGradStep_apply, mixAgents_apply, twoAgentMixMatrix_apply,
        Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, ih.1, ih.2, W, α₀, g,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [pow_succ]
      constructor <;> ring
  have hne : ∀ k : ℕ, x (k + 1) 0 ≠ x k 0 ∧ x (k + 1) 1 ≠ x k 1 := by
    intro k
    cases k with
    | zero =>
      have h1 := hform 0
      dsimp only [x, x₀] at h1 ⊢
      rw [h1.1, h1.2]
      norm_num
    | succ m =>
      have h1 := hform m
      have h2 := hform (m + 1)
      have hp : (-1 / 2 : ℝ) ^ (m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
      constructor
      · rw [h2.1, h1.1, pow_succ]
        intro heq
        apply hp
        linarith
      · rw [h2.2, h1.2, pow_succ]
        intro heq
        apply hp
        linarith
  have hgdiff : ∀ (k : ℕ) (i : Fin 2),
      g i (x (k + 1) i) - g i (x k i) = (if i = 0 then (2 : ℝ) else 3) * (x (k + 1) i - x k i) := by
    intro k i
    fin_cases i <;> simp [g] <;> ring
  have hcurv : ∀ (k : ℕ) (i : Fin 2),
      0 < ⟪x (k + 1) i - x k i, g i (x (k + 1) i) - g i (x k i)⟫_ℝ := by
    intro k i
    rw [hgdiff k i, ← smul_eq_mul, real_inner_smul_right, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, sq_abs]
    fin_cases i
    · change 0 < (2 : ℝ) * (x (k + 1) 0 - x k 0) ^ 2
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.2 (hne k).1))
    · change 0 < (3 : ℝ) * (x (k + 1) 1 - x k 1) ^ 2
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.2 (hne k).2))
  have hbb1 : ∀ (k : ℕ) (i : Fin 2),
      bbStepLong (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i := by
    intro k i
    rw [hgdiff k i]
    fin_cases i
    · change bbStepLong (x (k + 1) 0 - x k 0) (2 * (x (k + 1) 0 - x k 0)) = α₀ 0
      rw [bbStepLong_real_linear (sub_ne_zero.2 (hne k).1)]
      simp [α₀]
    · change bbStepLong (x (k + 1) 1 - x k 1) (3 * (x (k + 1) 1 - x k 1)) = α₀ 1
      rw [bbStepLong_real_linear (sub_ne_zero.2 (hne k).2)]
      simp [α₀]
  have hbb2 : ∀ (k : ℕ) (i : Fin 2),
      bbStepShort (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i := by
    intro k i
    rw [hgdiff k i]
    fin_cases i
    · change bbStepShort (x (k + 1) 0 - x k 0) (2 * (x (k + 1) 0 - x k 0)) = α₀ 0
      rw [bbStepShort_real_linear (sub_ne_zero.2 (hne k).1)]
      simp [α₀]
    · change bbStepShort (x (k + 1) 1 - x k 1) (3 * (x (k + 1) 1 - x k 1)) = α₀ 1
      rw [bbStepShort_real_linear (sub_ne_zero.2 (hne k).2)]
      simp [α₀]
  have hα_int : ∀ i : Fin 2, (1 / 3 : ℝ) ≤ α₀ i ∧ α₀ i ≤ 2 / (1 + 3) := by
    intro i
    fin_cases i <;> simp [α₀] <;> norm_num
  have hα_mean :
      agentMean α₀ = 5 / 12 ∧ (1 / 3 : ℝ) ≤ agentMean α₀ ∧ agentMean α₀ ≤ 2 / (1 + 3) := by
    have hm : agentMean α₀ = 5 / 12 := by
      simp only [agentMean_def, Fin.sum_univ_two, α₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        smul_eq_mul]
      norm_num
    rw [hm]
    exact ⟨rfl, by norm_num, by norm_num⟩
  have hpow_le : ∀ m : ℕ, |(-1 / 2 : ℝ) ^ (m + 1)| ≤ 1 / 2 := fun m ↦ by
    rw [abs_pow, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num, pow_succ']
    have hle : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hbound : ∀ (k : ℕ) (i : Fin 2), |x k i| ≤ 1 ∧ |g i (x k i)| ≤ 4 := by
    intro k i
    cases k with
    | zero =>
      fin_cases i <;> simp [x, x₀, g] <;> norm_num
    | succ m =>
      have hm := hform m
      have hp := hpow_le m
      fin_cases i
      · change |x (m + 1) 0| ≤ 1 ∧ |g 0 (x (m + 1) 0)| ≤ 4
        rw [hm.1]
        have hx1 : |13 / 18 - (5 / 9 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| ≤ 1 := by
          calc |13 / 18 - (5 / 9 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)|
              ≤ |13 / 18| + |(5 / 9 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| := abs_sub _ _
            _ = 13 / 18 + (5 / 9) * |(-1 / 2 : ℝ) ^ (m + 1)| := by
                rw [abs_of_pos (by norm_num), abs_mul, abs_of_pos (by norm_num)]
            _ ≤ 13 / 18 + (5 / 9) * (1 / 2) := by linarith
            _ = 1 := by norm_num
        refine ⟨hx1, ?_⟩
        simp only [g, ↓reduceIte, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
        have hsub : |13 / 18 - (5 / 9 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1) - 1| ≤
            |13 / 18 - (5 / 9 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| + 1 := by
          simpa using abs_sub (13 / 18 - (5 / 9 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)) 1
        linarith
      · change |x (m + 1) 1| ≤ 1 ∧ |g 1 (x (m + 1) 1)| ≤ 4
        rw [hm.2]
        have hx2 : |-7 / 18 + (5 / 9 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| ≤ 2 / 3 := by
          calc |-7 / 18 + (5 / 9 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)|
              ≤ |-7 / 18| + |(5 / 9 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| := abs_add_le _ _
            _ = 7 / 18 + (5 / 9) * |(-1 / 2 : ℝ) ^ (m + 1)| := by
                rw [show |(-7 / 18 : ℝ)| = 7 / 18 by norm_num, abs_mul, abs_of_pos (by norm_num)]
            _ ≤ 7 / 18 + (5 / 9) * (1 / 2) := by linarith
            _ = 2 / 3 := by norm_num
        refine ⟨hx2.trans (by norm_num), ?_⟩
        simp only [g, Fin.reduceEq, ↓reduceIte]
        have hadd : |3 * (-7 / 18 + (5 / 9 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)) + 2| ≤
            3 * |-7 / 18 + (5 / 9 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| + 2 := by
          calc |3 * (-7 / 18 + (5 / 9 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)) + 2|
              ≤ |3 * (-7 / 18 + (5 / 9 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1))| + |(2 : ℝ)| :=
                abs_add_le _ _
            _ = 3 * |-7 / 18 + (5 / 9 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| + 2 := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
                  abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
  have hmean_ge1 : ∀ k : ℕ, 1 ≤ k → agentMean (x k) = 1 / 6 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    have hm := hform m
    simp only [agentMean_def, Fin.sum_univ_two, hm.1, hm.2, smul_eq_mul]
    ring
  have hnot_mean : ¬ Tendsto (fun k ↦ agentMean (x k)) atTop (nhds (0 : ℝ)) := by
    intro ht
    have hshift : Tendsto (fun m ↦ agentMean (x (m + 1))) atTop (nhds (0 : ℝ)) :=
      (tendsto_add_atTop_iff_nat 1).2 ht
    have hconst : (fun m ↦ agentMean (x (m + 1))) = fun _ ↦ (1 / 6 : ℝ) :=
      funext fun m ↦ hmean_ge1 (m + 1) (by omega)
    rw [hconst, tendsto_const_nhds_iff] at hshift
    norm_num at hshift
  have hpow_tend : Tendsto (fun m : ℕ ↦ (-1 / 2 : ℝ) ^ (m + 1)) atTop (nhds (0 : ℝ)) := by
    have h0 : Tendsto (fun m : ℕ ↦ (-1 / 2 : ℝ) ^ m) atTop (nhds (0 : ℝ)) :=
      tendsto_pow_atTop_nhds_zero_iff.2 (by norm_num)
    exact (tendsto_add_atTop_iff_nat 1).2 h0
  have htend0 : Tendsto (fun k ↦ x k 0) atTop (nhds (13 / 18 : ℝ)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hfun : (fun m ↦ x (m + 1) 0) =
        fun m ↦ 13 / 18 - (5 / 9 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1) :=
      funext fun m ↦ (hform m).1
    rw [hfun]
    simpa using tendsto_const_nhds.sub (hpow_tend.const_mul (5 / 9 : ℝ))
  have htend1 : Tendsto (fun k ↦ x k 1) atTop (nhds (-7 / 18 : ℝ)) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    have hfun : (fun m ↦ x (m + 1) 1) =
        fun m ↦ -7 / 18 + (5 / 9 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1) :=
      funext fun m ↦ (hform m).2
    rw [hfun]
    simpa using tendsto_const_nhds.add (hpow_tend.const_mul (5 / 9 : ℝ))
  have hnot0 : ¬ Tendsto (fun k ↦ x k 0) atTop (nhds (0 : ℝ)) := by
    intro ht
    have heq := tendsto_nhds_unique htend0 ht
    norm_num at heq
  have hnot1 : ¬ Tendsto (fun k ↦ x k 1) atTop (nhds (0 : ℝ)) := by
    intro ht
    have heq := tendsto_nhds_unique htend1 ht
    norm_num at heq
  exact ⟨hW_pos, hW_symm, hW_ds, hlam_mem, hop, hcd, hsc, hsm, by norm_num, hfTot_eq, hminTot,
    hscAvg, hsmAvg, hminAvg, hne, hcurv, hbb1, hbb2, hα_int, hα_mean, hbound, hmean_ge1, hnot_mean,
    htend0, htend1, hnot0, hnot1⟩

/-- Counterexample refuting the omitted initial-state disagreement term in the consensus deviation
bound: with `W = twoAgentMixMatrix (1 / 4)` (`lam = 1 / 2 ∈ (0, 1)`), `f i x = (1 / 2) * x ^ 2`
(`μ = L = 1`), `x₀ = ![1, -1]`, and `α₀ = ![1, 1]`, the exact distributed BB1 and BB2 iterates
satisfy `x k = (-1 / 2) ^ k • ![1, -1]` with constant step size `1 ∈ [1 / L, 2 / (μ + L)]`,
strict secant curvature `0 < ⟪s k i, y k i⟫_ℝ` for all `k` and `i`, and uniform bounds
`|x k i| ≤ 1` and `‖g i (x k i)‖ ≤ 1`, yet at `k = 0`, `‖agentDev (x 0) 0‖ = 1 > 0`. -/
theorem counterexample_consensus_bound_initial_disagreement :
    let W : Matrix (Fin 2) (Fin 2) ℝ := twoAgentMixMatrix (1 / 4 : ℝ)
    let f : Fin 2 → ℝ → ℝ := fun _ x ↦ (1 / 2 : ℝ) * x ^ 2
    let g : Fin 2 → ℝ → ℝ := fun _ x ↦ x
    let x₀ : Fin 2 → ℝ := ![1, -1]
    let α₀ : Fin 2 → ℝ := ![1, 1]
    let α : ℕ → Fin 2 → ℝ := fun _ ↦ α₀
    let x : ℕ → Fin 2 → ℝ := distGradSeq W g α x₀
    ((∀ i j : Fin 2, 0 < W i j) ∧ W.IsSymm ∧ W ∈ doublyStochastic ℝ (Fin 2)) ∧
    ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2),
      ‖(W - centeringMatrix 2).toEuclideanLin u‖ ≤ (1 / 2 : ℝ) * ‖u‖) ∧
    (∀ i : Fin 2, ContDiff ℝ 2 (f i) ∧ StrongConvexOn Set.univ (1 : ℝ) (f i) ∧
      HasLipschitzGrad (1 : ℝ) (f i) (g i)) ∧
    (∀ k : ℕ, x (k + 1) 0 ≠ x k 0 ∧ x (k + 1) 1 ≠ x k 1) ∧
    (∀ (k : ℕ) (i : Fin 2), 0 < ⟪x (k + 1) i - x k i, g i (x (k + 1) i) - g i (x k i)⟫_ℝ) ∧
    (∀ (k : ℕ) (i : Fin 2),
      bbStepLong (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i ∧
      bbStepShort (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i) ∧
    (distBB1Iter W g α₀ x₀ = x ∧ distBB2Iter W g α₀ x₀ = x) ∧
    (distBBStep1 g α₀ (distBB1Iter W g α₀ x₀) = α ∧
      distBBStep2 g α₀ (distBB2Iter W g α₀ x₀) = α) ∧
    (∀ (k : ℕ) (i : Fin 2), (1 / 1 : ℝ) ≤ α k i ∧ α k i ≤ 2 / (1 + 1)) ∧
    (∀ (k : ℕ) (i : Fin 2), |x k i| ≤ 1 ∧ ‖g i (x k i)‖ ≤ (1 : ℝ)) ∧
    ‖agentDev (x 0) 0‖ = 1 ∧
    ∀ G : ℝ,
      G * √(∑ m ∈ Finset.range 0, α m 0 ^ 2) *
          √(∑ m ∈ Finset.range 0, (1 / 2 : ℝ) ^ (2 * (0 - 1 - m))) = 0 ∧
        G * √(∑ m ∈ Finset.range 0, α m 0 ^ 2) *
          √(∑ m ∈ Finset.range 0, (1 / 2 : ℝ) ^ (2 * (0 - 1 - m))) < ‖agentDev (x 0) 0‖ := by
  intro W f g x₀ α₀ α x
  obtain ⟨hW_pos, hW_symm, hW_ds, hop⟩ :=
    twoAgentMixMatrix_props (p := 1 / 4) (r := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hf_eq : ∀ i : Fin 2, f i = fun z : ℝ ↦ (1 / 2 : ℝ) * (z - 0) ^ 2 + 0 := fun _ ↦ by
    ext z; simp [f]
  have hg_eq : ∀ i : Fin 2, g i = fun z : ℝ ↦ (2 * (1 / 2 : ℝ)) * (z - 0) := fun _ ↦ by
    ext z; simp [g]
  have hobj : ∀ i : Fin 2, ContDiff ℝ 2 (f i) ∧ StrongConvexOn Set.univ (1 : ℝ) (f i) ∧
      HasLipschitzGrad (1 : ℝ) (f i) (g i) := fun i ↦ by
    rw [hf_eq i, hg_eq i]
    exact ⟨contDiff_q1d (1 / 2) 0 0, strongConvexOn_q1d (by norm_num) 0 0,
      hasLipschitzGrad_q1d (by norm_num) (by norm_num) 0 0⟩
  have hform : ∀ k : ℕ, x k 0 = (-1 / 2 : ℝ) ^ k ∧ x k 1 = -((-1 / 2 : ℝ) ^ k) := by
    intro k
    induction k with
    | zero =>
      simp [x, x₀]
    | succ k ih =>
      dsimp only [x] at ih ⊢
      rw [distGradSeq_succ]
      simp only [distGradStep_apply, mixAgents_apply, twoAgentMixMatrix_apply,
        Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, ih.1, ih.2, W, α, α₀, g,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [pow_succ]
      constructor <;> ring
  have hne : ∀ k : ℕ, x (k + 1) 0 ≠ x k 0 ∧ x (k + 1) 1 ≠ x k 1 := by
    intro k
    have h1 := hform k
    have h2 := hform (k + 1)
    have hp : (-1 / 2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    constructor
    · rw [h2.1, h1.1, pow_succ]
      intro heq
      apply hp
      linarith
    · rw [h2.2, h1.2, pow_succ]
      intro heq
      apply hp
      linarith
  have hgdiff : ∀ (k : ℕ) (i : Fin 2),
      g i (x (k + 1) i) - g i (x k i) = (1 : ℝ) * (x (k + 1) i - x k i) := by
    intro k i
    simp [g]
  have hcurv : ∀ (k : ℕ) (i : Fin 2),
      0 < ⟪x (k + 1) i - x k i, g i (x (k + 1) i) - g i (x k i)⟫_ℝ := by
    intro k i
    rw [hgdiff k i, one_mul, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    fin_cases i
    · change 0 < (x (k + 1) 0 - x k 0) ^ 2
      exact sq_pos_of_ne_zero (sub_ne_zero.2 (hne k).1)
    · change 0 < (x (k + 1) 1 - x k 1) ^ 2
      exact sq_pos_of_ne_zero (sub_ne_zero.2 (hne k).2)
  have hbb1 : ∀ (k : ℕ) (i : Fin 2),
      bbStepLong (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i := by
    intro k i
    fin_cases i
    · have h := bbStepLong_real_linear (c := 1) (sub_ne_zero.2 (hne k).1)
      simpa [g, α₀] using h
    · have h := bbStepLong_real_linear (c := 1) (sub_ne_zero.2 (hne k).2)
      simpa [g, α₀] using h
  have hbb2 : ∀ (k : ℕ) (i : Fin 2),
      bbStepShort (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i := by
    intro k i
    fin_cases i
    · have h := bbStepShort_real_linear (c := 1) (sub_ne_zero.2 (hne k).1)
      simpa [g, α₀] using h
    · have h := bbStepShort_real_linear (c := 1) (sub_ne_zero.2 (hne k).2)
      simpa [g, α₀] using h
  have hiter1 : distBB1Iter W g α₀ x₀ = x := distBB1Iter_eq_of_const W g α₀ x₀ hbb1
  have hiter2 : distBB2Iter W g α₀ x₀ = x := distBB2Iter_eq_of_const W g α₀ x₀ hbb2
  have hstep1 : distBBStep1 g α₀ (distBB1Iter W g α₀ x₀) = α :=
    distBBStep1_eq_const W g α₀ x₀ hiter1 hbb1
  have hstep2 : distBBStep2 g α₀ (distBB2Iter W g α₀ x₀) = α :=
    distBBStep2_eq_const W g α₀ x₀ hiter2 hbb2
  have hα_int : ∀ (k : ℕ) (i : Fin 2), (1 / 1 : ℝ) ≤ α k i ∧ α k i ≤ 2 / (1 + 1) := by
    intro k i
    fin_cases i <;> simp [α, α₀] <;> norm_num
  have hpow_le : ∀ k : ℕ, |(-1 / 2 : ℝ) ^ k| ≤ 1 := fun k ↦ by
    rw [abs_pow, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hbound : ∀ (k : ℕ) (i : Fin 2), |x k i| ≤ 1 ∧ ‖g i (x k i)‖ ≤ (1 : ℝ) := by
    intro k i
    have hk := hform k
    have hp := hpow_le k
    fin_cases i
    · change |x k 0| ≤ 1 ∧ ‖g 0 (x k 0)‖ ≤ 1
      rw [hk.1]
      exact ⟨hp, by rw [Real.norm_eq_abs]; simp only [g]; exact hp⟩
    · change |x k 1| ≤ 1 ∧ ‖g 1 (x k 1)‖ ≤ 1
      rw [hk.2]
      refine ⟨by simpa [abs_neg] using hp, ?_⟩
      rw [Real.norm_eq_abs]
      simp only [g, abs_neg]
      exact hp
  have hdev0 : ‖agentDev (x 0) 0‖ = 1 := by
    have hm : agentMean (x 0) = 0 := by
      simp only [agentMean_def, Fin.sum_univ_two, x, distGradSeq_zero, x₀,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
      norm_num
    rw [agentDev_apply, hm, sub_zero]
    simp [x, x₀]
  refine ⟨⟨hW_pos, hW_symm, hW_ds⟩, by norm_num, hop, hobj, hne, hcurv,
    fun k i ↦ ⟨hbb1 k i, hbb2 k i⟩, ⟨hiter1, hiter2⟩, ⟨hstep1, hstep2⟩,
    hα_int, hbound, hdev0, fun G ↦ ?_⟩
  rw [hdev0]
  simp

/-- Counterexample refuting the single-agent step-size factor in the consensus deviation bound even
under consensus initialization `x₀ = ![0, 0]`: with `W = twoAgentMixMatrix (1 / 4)`
(`lam = 1 / 2 ∈ (0, 1)`), heterogeneous quadratics `f 0 x = 5 * (x - 1 / 10) ^ 2`
(`μ₀ = L₀ = 10`) and `f 1 x = (1 / 2) * (x - 1) ^ 2` (`μ₁ = L₁ = 1`, uniform bounds
`μ = 1 ≤ L = 10`), and initial step sizes `α₀ = ![1 / 10, 1]`, the exact distributed BB1 and BB2
iterates maintain constant step sizes `α₀` inside `[1 / L, 1 / μ]` (and inside
`[1 / Lᵢ, 2 / (μᵢ + Lᵢ)]`), strict secant curvature `0 < ⟪s k i, y k i⟫_ℝ` for all `k` and `i`,
uniform bounds `|x k i| ≤ 1`, `‖g i (x k i)‖ ≤ 9 / 4`, and `√(∑ i, ‖g i (x k i)‖ ^ 2) ≤ 5 / 2`,
yet at `k = 1`, `‖agentDev (x 1) 0‖ = 9 / 20 > 9 / 40` (and `> 1 / 4`). -/
theorem counterexample_consensus_bound_uncoordinated_stepsizes :
    let W : Matrix (Fin 2) (Fin 2) ℝ := twoAgentMixMatrix (1 / 4 : ℝ)
    let f : Fin 2 → ℝ → ℝ := fun i x ↦
      if i = 0 then (5 : ℝ) * (x - 1 / 10) ^ 2 else (1 / 2 : ℝ) * (x - 1) ^ 2
    let g : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then 10 * x - 1 else x - 1
    let x₀ : Fin 2 → ℝ := ![0, 0]
    let α₀ : Fin 2 → ℝ := ![1 / 10, 1]
    let α : ℕ → Fin 2 → ℝ := fun _ ↦ α₀
    let x : ℕ → Fin 2 → ℝ := distGradSeq W g α x₀
    ((∀ i j : Fin 2, 0 < W i j) ∧ W.IsSymm ∧ W ∈ doublyStochastic ℝ (Fin 2)) ∧
    ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2),
      ‖(W - centeringMatrix 2).toEuclideanLin u‖ ≤ (1 / 2 : ℝ) * ‖u‖) ∧
    (∀ i : Fin 2, ContDiff ℝ 2 (f i) ∧ StrongConvexOn Set.univ (1 : ℝ) (f i) ∧
      HasLipschitzGrad (10 : ℝ) (f i) (g i)) ∧
    (StrongConvexOn Set.univ (10 : ℝ) (f 0) ∧ HasLipschitzGrad (10 : ℝ) (f 0) (g 0)) ∧
    (StrongConvexOn Set.univ (1 : ℝ) (f 1) ∧ HasLipschitzGrad (1 : ℝ) (f 1) (g 1)) ∧
    consensusEnergy x₀ = 0 ∧
    (∀ k : ℕ, x (k + 1) 0 ≠ x k 0 ∧ x (k + 1) 1 ≠ x k 1) ∧
    (∀ (k : ℕ) (i : Fin 2), 0 < ⟪x (k + 1) i - x k i, g i (x (k + 1) i) - g i (x k i)⟫_ℝ) ∧
    (∀ (k : ℕ) (i : Fin 2),
      bbStepLong (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i ∧
      bbStepShort (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i) ∧
    (distBB1Iter W g α₀ x₀ = x ∧ distBB2Iter W g α₀ x₀ = x) ∧
    (distBBStep1 g α₀ (distBB1Iter W g α₀ x₀) = α ∧
      distBBStep2 g α₀ (distBB2Iter W g α₀ x₀) = α) ∧
    (∀ (k : ℕ) (i : Fin 2), (1 / 10 : ℝ) ≤ α k i ∧ α k i ≤ 1 / 1) ∧
    ((∀ k : ℕ, (1 / 10 : ℝ) ≤ α k 0 ∧ α k 0 ≤ 2 / (10 + 10)) ∧
      (∀ k : ℕ, (1 / 1 : ℝ) ≤ α k 1 ∧ α k 1 ≤ 2 / (1 + 1))) ∧
    (∀ (k : ℕ) (i : Fin 2), |x k i| ≤ 1 ∧ ‖g i (x k i)‖ ≤ (9 / 4 : ℝ)) ∧
    (∀ k : ℕ, √(∑ i : Fin 2, ‖g i (x k i)‖ ^ 2) ≤ (5 / 2 : ℝ)) ∧
    ‖agentDev (x 1) 0‖ = 9 / 20 ∧
    ((9 / 4 : ℝ) * √(∑ m ∈ Finset.range 1, α m 0 ^ 2) *
        √(∑ m ∈ Finset.range 1, (1 / 2 : ℝ) ^ (2 * (0 - m))) = 9 / 40 ∧
      (9 / 4 : ℝ) * √(∑ m ∈ Finset.range 1, α m 0 ^ 2) *
        √(∑ m ∈ Finset.range 1, (1 / 2 : ℝ) ^ (2 * (0 - m))) < ‖agentDev (x 1) 0‖) ∧
    ∀ lam : ℝ,
      (5 / 2 : ℝ) * √(∑ m ∈ Finset.range 1, α m 0 ^ 2) *
        √(∑ m ∈ Finset.range 1, lam ^ (2 * (0 - m))) < ‖agentDev (x 1) 0‖ := by
  intro W f g x₀ α₀ α x
  obtain ⟨hW_pos, hW_symm, hW_ds, hop⟩ :=
    twoAgentMixMatrix_props (p := 1 / 4) (r := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hf_eq0 : f 0 = fun z : ℝ ↦ (5 : ℝ) * (z - 1 / 10) ^ 2 + 0 := by
    ext z; simp [f]
  have hf_eq1 : f 1 = fun z : ℝ ↦ (1 / 2 : ℝ) * (z - 1) ^ 2 + 0 := by
    ext z; simp [f]
  have hg_eq0 : g 0 = fun z : ℝ ↦ (2 * (5 : ℝ)) * (z - 1 / 10) := by
    ext z; simp [g]; ring
  have hg_eq1 : g 1 = fun z : ℝ ↦ (2 * (1 / 2 : ℝ)) * (z - 1) := by
    ext z; simp [g]
  have hobj0 : ContDiff ℝ 2 (f 0) ∧ StrongConvexOn Set.univ (10 : ℝ) (f 0) ∧
      HasLipschitzGrad (10 : ℝ) (f 0) (g 0) := by
    rw [hf_eq0, hg_eq0]
    exact ⟨contDiff_q1d 5 (1 / 10) 0, strongConvexOn_q1d (by norm_num) (1 / 10) 0,
      hasLipschitzGrad_q1d (by norm_num) (by norm_num) (1 / 10) 0⟩
  have hobj1 : ContDiff ℝ 2 (f 1) ∧ StrongConvexOn Set.univ (1 : ℝ) (f 1) ∧
      HasLipschitzGrad (1 : ℝ) (f 1) (g 1) := by
    rw [hf_eq1, hg_eq1]
    exact ⟨contDiff_q1d (1 / 2) 1 0, strongConvexOn_q1d (by norm_num) 1 0,
      hasLipschitzGrad_q1d (by norm_num) (by norm_num) 1 0⟩
  have hobj : ∀ i : Fin 2, ContDiff ℝ 2 (f i) ∧ StrongConvexOn Set.univ (1 : ℝ) (f i) ∧
      HasLipschitzGrad (10 : ℝ) (f i) (g i) := fun i ↦ by
    fin_cases i
    · refine ⟨hobj0.1, ?_, hobj0.2.2⟩
      change StrongConvexOn Set.univ (1 : ℝ) (f 0)
      rw [hf_eq0]
      exact strongConvexOn_q1d (by norm_num) (1 / 10) 0
    · refine ⟨hobj1.1, hobj1.2.1, ?_⟩
      change HasLipschitzGrad (10 : ℝ) (f 1) (g 1)
      rw [hf_eq1, hg_eq1]
      exact hasLipschitzGrad_q1d (by norm_num) (by norm_num) 1 0
  have hce0 : consensusEnergy x₀ = 0 := by
    have hx0_const : x₀ = fun _ : Fin 2 ↦ (0 : ℝ) := by
      ext i
      fin_cases i <;> rfl
    rw [hx0_const, consensusEnergy_const]
  have hform : ∀ m : ℕ,
      x (m + 1) 0 = 1 / 4 - (3 / 20 : ℝ) * (-1 / 2 : ℝ) ^ m ∧
      x (m + 1) 1 = 17 / 20 + (3 / 20 : ℝ) * (-1 / 2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero =>
      simp only [x, distGradSeq_succ, distGradSeq_zero, distGradStep_apply, mixAgents_apply,
        Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, x₀, α, α₀, g,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num [W]
    | succ m ih =>
      dsimp only [x] at ih ⊢
      rw [distGradSeq_succ (k := m + 1)]
      simp only [distGradStep_apply, mixAgents_apply, twoAgentMixMatrix_apply,
        Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, ih.1, ih.2, W, α, α₀, g,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [pow_succ]
      constructor <;> ring
  have hne : ∀ k : ℕ, x (k + 1) 0 ≠ x k 0 ∧ x (k + 1) 1 ≠ x k 1 := by
    intro k
    cases k with
    | zero =>
      have h1 := hform 0
      dsimp only [x, x₀] at h1 ⊢
      rw [h1.1, h1.2]
      norm_num
    | succ m =>
      have h1 := hform m
      have h2 := hform (m + 1)
      have hp : (-1 / 2 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      constructor
      · rw [h2.1, h1.1, pow_succ]
        intro heq
        apply hp
        linarith
      · rw [h2.2, h1.2, pow_succ]
        intro heq
        apply hp
        linarith
  have hgdiff : ∀ (k : ℕ) (i : Fin 2), g i (x (k + 1) i) - g i (x k i) =
      (if i = 0 then (10 : ℝ) else 1) * (x (k + 1) i - x k i) := by
    intro k i
    fin_cases i
    · simp [g]; ring
    · simp [g]
  have hcurv : ∀ (k : ℕ) (i : Fin 2),
      0 < ⟪x (k + 1) i - x k i, g i (x (k + 1) i) - g i (x k i)⟫_ℝ := by
    intro k i
    rw [hgdiff k i, ← smul_eq_mul, real_inner_smul_right, real_inner_self_eq_norm_sq,
      Real.norm_eq_abs, sq_abs]
    fin_cases i
    · change 0 < (10 : ℝ) * (x (k + 1) 0 - x k 0) ^ 2
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.2 (hne k).1))
    · change 0 < (1 : ℝ) * (x (k + 1) 1 - x k 1) ^ 2
      exact mul_pos (by norm_num) (sq_pos_of_ne_zero (sub_ne_zero.2 (hne k).2))
  obtain ⟨hbb1, hbb2⟩ :=
    twoAgent_bb_const (g := g) (c := ![10, 1]) (α₀ := α₀) hne
      (fun k i ↦ by fin_cases i <;> [ (simp [g]; ring); simp [g] ])
      (fun i ↦ by fin_cases i <;> simp [α₀])
  have hiter1 : distBB1Iter W g α₀ x₀ = x := distBB1Iter_eq_of_const W g α₀ x₀ hbb1
  have hiter2 : distBB2Iter W g α₀ x₀ = x := distBB2Iter_eq_of_const W g α₀ x₀ hbb2
  have hstep1 : distBBStep1 g α₀ (distBB1Iter W g α₀ x₀) = α :=
    distBBStep1_eq_const W g α₀ x₀ hiter1 hbb1
  have hstep2 : distBBStep2 g α₀ (distBB2Iter W g α₀ x₀) = α :=
    distBBStep2_eq_const W g α₀ x₀ hiter2 hbb2
  have hα_global : ∀ (k : ℕ) (i : Fin 2), (1 / 10 : ℝ) ≤ α k i ∧ α k i ≤ 1 / 1 := by
    intro k i
    fin_cases i <;> simp [α, α₀] <;> norm_num
  have hα_local : (∀ k : ℕ, (1 / 10 : ℝ) ≤ α k 0 ∧ α k 0 ≤ 2 / (10 + 10)) ∧
      (∀ k : ℕ, (1 / 1 : ℝ) ≤ α k 1 ∧ α k 1 ≤ 2 / (1 + 1)) := by
    constructor <;> intro k <;> simp [α, α₀] <;> norm_num
  have hpow_le : ∀ m : ℕ, |(-1 / 2 : ℝ) ^ m| ≤ 1 := fun m ↦ by
    rw [abs_pow, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hpow_succ_le : ∀ m : ℕ, |(-1 / 2 : ℝ) ^ (m + 1)| ≤ 1 / 2 := fun m ↦ by
    rw [abs_pow, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num, pow_succ']
    have hle : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hbound : ∀ (k : ℕ) (i : Fin 2), |x k i| ≤ 1 ∧ ‖g i (x k i)‖ ≤ (9 / 4 : ℝ) := by
    intro k i
    rcases k with _ | _ | m
    · fin_cases i <;> simp [x, x₀, g] <;> norm_num
    · have h1 := hform 0
      fin_cases i
      · change |x 1 0| ≤ 1 ∧ ‖g 0 (x 1 0)‖ ≤ 9 / 4
        rw [h1.1]
        simp only [g, ↓reduceIte, pow_zero, mul_one, Real.norm_eq_abs]
        norm_num
      · change |x 1 1| ≤ 1 ∧ ‖g 1 (x 1 1)‖ ≤ 9 / 4
        rw [h1.2]
        simp only [g, Fin.reduceEq, ↓reduceIte, pow_zero, mul_one, Real.norm_eq_abs]
        norm_num
    · have hm := hform (m + 1)
      have hp := hpow_succ_le m
      fin_cases i
      · change |x (m + 2) 0| ≤ 1 ∧ ‖g 0 (x (m + 2) 0)‖ ≤ 9 / 4
        rw [hm.1]
        have hx0 : |1 / 4 - (3 / 20 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| ≤ 1 := by
          calc |1 / 4 - (3 / 20 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)|
              ≤ |1 / 4| + |(3 / 20 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| := abs_sub _ _
            _ = 1 / 4 + (3 / 20) * |(-1 / 2 : ℝ) ^ (m + 1)| := by
                rw [abs_of_pos (by norm_num), abs_mul, abs_of_pos (by norm_num)]
            _ ≤ 1 / 4 + (3 / 20) * (1 / 2) := by linarith
            _ ≤ 1 := by norm_num
        refine ⟨hx0, ?_⟩
        simp only [g, ↓reduceIte, Real.norm_eq_abs]
        rw [show 10 * (1 / 4 - (3 / 20 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)) - 1 =
          3 / 2 - (3 / 2 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1) by ring]
        calc |3 / 2 - (3 / 2 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)|
            ≤ |3 / 2| + |(3 / 2 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| := abs_sub _ _
          _ = 3 / 2 + (3 / 2) * |(-1 / 2 : ℝ) ^ (m + 1)| := by
              rw [abs_of_pos (by norm_num), abs_mul, abs_of_pos (by norm_num)]
          _ ≤ 3 / 2 + (3 / 2) * (1 / 2) := by linarith
          _ = 9 / 4 := by norm_num
      · change |x (m + 2) 1| ≤ 1 ∧ ‖g 1 (x (m + 2) 1)‖ ≤ 9 / 4
        rw [hm.2]
        have hx1 : |17 / 20 + (3 / 20 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| ≤ 1 := by
          calc |17 / 20 + (3 / 20 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)|
              ≤ |17 / 20| + |(3 / 20 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| := abs_add_le _ _
            _ = 17 / 20 + (3 / 20) * |(-1 / 2 : ℝ) ^ (m + 1)| := by
                rw [abs_of_pos (by norm_num), abs_mul, abs_of_pos (by norm_num)]
            _ ≤ 17 / 20 + (3 / 20) * (1 / 2) := by linarith
            _ ≤ 1 := by norm_num
        refine ⟨hx1, ?_⟩
        simp only [g, Fin.reduceEq, ↓reduceIte, Real.norm_eq_abs]
        rw [show 17 / 20 + (3 / 20 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1) - 1 =
          -3 / 20 + (3 / 20 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1) by ring]
        calc |-3 / 20 + (3 / 20 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)|
            ≤ |-3 / 20| + |(3 / 20 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| := abs_add_le _ _
          _ = 3 / 20 + (3 / 20) * |(-1 / 2 : ℝ) ^ (m + 1)| := by
              rw [show |(-3 / 20 : ℝ)| = 3 / 20 by norm_num, abs_mul, abs_of_pos (by norm_num)]
          _ ≤ 3 / 20 + (3 / 20) * (1 / 2) := by linarith
          _ ≤ 9 / 4 := by norm_num
  have hg_l2 : ∀ k : ℕ, √(∑ i : Fin 2, ‖g i (x k i)‖ ^ 2) ≤ (5 / 2 : ℝ) := fun k ↦ by
    refine (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
    rw [Fin.sum_univ_two]
    rcases k with _ | _ | m
    · simp [x, x₀, g]
      norm_num
    · have h1 := hform 0
      simp only [g, ↓reduceIte, Fin.reduceEq, h1.1, h1.2, pow_zero, mul_one, Real.norm_eq_abs]
      norm_num
    · have hm := hform (m + 1)
      have hp := hpow_succ_le m
      have hg0 : ‖g 0 (x (m + 2) 0)‖ ≤ 9 / 4 := (hbound (m + 2) 0).2
      have hg1 : ‖g 1 (x (m + 2) 1)‖ ≤ 9 / 40 := by
        change |x (m + 2) 1 - 1| ≤ 9 / 40
        rw [hm.2, show 17 / 20 + (3 / 20 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1) - 1 =
          -3 / 20 + (3 / 20 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1) by ring]
        calc |-3 / 20 + (3 / 20 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)|
            ≤ |-3 / 20| + |(3 / 20 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| := abs_add_le _ _
          _ = 3 / 20 + (3 / 20) * |(-1 / 2 : ℝ) ^ (m + 1)| := by
              rw [show |(-3 / 20 : ℝ)| = 3 / 20 by norm_num, abs_mul, abs_of_pos (by norm_num)]
          _ ≤ 3 / 20 + (3 / 20) * (1 / 2) := by linarith
          _ = 9 / 40 := by norm_num
      have hsq0 : ‖g 0 (x (m + 2) 0)‖ ^ 2 ≤ (9 / 4 : ℝ) ^ 2 := by
        nlinarith [norm_nonneg (g 0 (x (m + 2) 0))]
      have hsq1 : ‖g 1 (x (m + 2) 1)‖ ^ 2 ≤ (9 / 40 : ℝ) ^ 2 := by
        nlinarith [norm_nonneg (g 1 (x (m + 2) 1))]
      linarith
  have hx1_val : x 1 0 = 1 / 10 ∧ x 1 1 = 1 := by
    rcases hform 0 with ⟨h10, h11⟩
    norm_num at h10 h11
    exact ⟨h10, h11⟩
  have hdev1 : ‖agentDev (x 1) 0‖ = 9 / 20 := by
    have hm : agentMean (x 1) = 11 / 20 := by
      simp only [agentMean_def, Fin.sum_univ_two, hx1_val.1, hx1_val.2, smul_eq_mul]
      norm_num
    rw [agentDev_apply, hm, hx1_val.1, Real.norm_eq_abs]
    norm_num
  have hsqrt_alpha : √(∑ m ∈ Finset.range 1, α m 0 ^ 2) = 1 / 10 := by
    simp [α, α₀]
  have hsqrt_lam : ∀ lam : ℝ, √(∑ m ∈ Finset.range 1, lam ^ (2 * (0 - m))) = 1 := fun lam ↦ by
    simp
  refine ⟨⟨hW_pos, hW_symm, hW_ds⟩, by norm_num, hop, hobj, ⟨hobj0.2.1, hobj0.2.2⟩,
    ⟨hobj1.2.1, hobj1.2.2⟩, hce0, hne, hcurv, fun k i ↦ ⟨hbb1 k i, hbb2 k i⟩,
    ⟨hiter1, hiter2⟩, ⟨hstep1, hstep2⟩, hα_global, hα_local, hbound, hg_l2, hdev1, ?_,
    fun lam ↦ ?_⟩
  · rw [hdev1, hsqrt_alpha, hsqrt_lam (1 / 2)]
    norm_num
  · rw [hdev1, hsqrt_alpha, hsqrt_lam lam]
    norm_num

/-- Counterexample refuting the off-by-one cumulative step-size inequality
`√(∑ m ∈ range (k + 1), α m ^ 2) ≤ √k / μ` for `μ = 1` and constant step size `α m = 1`, both
at `k = 0` (`1 > 0`) and for every `k : ℕ` (`√k / 1 < √(k + 1) / 1`). -/
theorem counterexample_cumulative_stepsize_index :
    let μ : ℝ := 1
    let α : ℕ → ℝ := fun _ ↦ 1
    (0 < μ ∧ ∀ m : ℕ, |α m| ≤ 1 / μ) ∧
    (√(∑ m ∈ Finset.range (0 + 1), α m ^ 2) = 1 ∧
      √((0 : ℕ) : ℝ) / μ = 0 ∧
      √((0 : ℕ) : ℝ) / μ < √(∑ m ∈ Finset.range (0 + 1), α m ^ 2)) ∧
    ∀ k : ℕ, √(k : ℝ) / μ < √(∑ m ∈ Finset.range (k + 1), α m ^ 2) := by
  intro μ α
  have hsum : ∀ k : ℕ, √(∑ m ∈ Finset.range (k + 1), α m ^ 2) = √((k : ℝ) + 1) := fun k ↦ by
    simp [α]
  refine ⟨⟨by norm_num, fun _ ↦ by norm_num [α, μ]⟩, ?_, fun k ↦ ?_⟩
  · rw [hsum 0]
    norm_num [μ]
  · rw [hsum k, show μ = 1 from rfl, div_one]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg k) (by linarith)

/-- Counterexample refuting the claim that the network-average Barzilai-Borwein step size
satisfies `agentMean (fun i ↦ bbStepLong (s i) (y i)) ≤ 2 / (μ + L)` (and likewise for
`bbStepShort`) when `μ < L`: on `EuclideanSpace ℝ (Fin 2)` with identical local objectives
`f i q = (1 / 2) * (q.ofLp 0 ^ 2 + 2 * q.ofLp 1 ^ 2)` (`μ = 1 < L = 2`), displacing along
`s i = WithLp.toLp 2 ![1, 0]` yields `y i = WithLp.toLp 2 ![1, 0]` and BB1/BB2 step sizes equal
to `1 > 2 / 3 = 2 / (1 + 2)`. -/
theorem counterexample_average_stepsize_harmonic_bound :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ q ↦ (1 / 2 : ℝ) * (q.ofLp 0 ^ 2 + 2 * q.ofLp 1 ^ 2)
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ q ↦ WithLp.toLp 2 ![q.ofLp 0, 2 * q.ofLp 1]
    let q₀ : EuclideanSpace ℝ (Fin 2) := 0
    let s : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
    let y : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ g i (q₀ + s i) - g i q₀
    (∀ i : Fin 2, ContDiff ℝ 2 (f i) ∧ StrongConvexOn Set.univ (1 : ℝ) (f i) ∧
      HasLipschitzGrad (2 : ℝ) (f i) (g i)) ∧
    ((1 : ℝ) < 2) ∧
    (∀ i : Fin 2, s i ≠ 0 ∧ 0 < ⟪s i, y i⟫_ℝ) ∧
    (∀ i : Fin 2, bbStepLong (s i) (y i) = 1 ∧ bbStepShort (s i) (y i) = 1) ∧
    (agentMean (fun i ↦ bbStepLong (s i) (y i)) = 1 ∧
      (2 : ℝ) / (1 + 2) < agentMean (fun i ↦ bbStepLong (s i) (y i))) ∧
    (agentMean (fun i ↦ bbStepShort (s i) (y i)) = 1 ∧
      (2 : ℝ) / (1 + 2) < agentMean (fun i ↦ bbStepShort (s i) (y i))) := by
  intro f g q₀ s y
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hA_pd : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have h1A : (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ A := by
    rw [Matrix.le_iff, show A - (1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal ![0, 1] by ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hA2 : A ≤ (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [Matrix.le_iff, show (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - A =
      Matrix.diagonal ![1, 0] by ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num]
    exact Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hf_quad : ∀ i : Fin 2, f i = quadObj A 0 := fun _ ↦ by
    ext q
    simp only [f, quadObj_def, inner_zero_left, sub_zero, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, A, Matrix.diagonal_apply, Fin.isValue, ↓reduceIte,
      Fin.reduceEq, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hg_quad : ∀ i : Fin 2, g i = fun q ↦ A.toEuclideanLin q - 0 := fun _ ↦ by
    ext q j
    fin_cases j <;> simp [g, A, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hcd : ∀ i : Fin 2, ContDiff ℝ 2 (f i) := fun _ ↦ by
    let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
    let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
    have htop : ContDiff ℝ ⊤ (fun q : EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) * ((p0 q) ^ 2 + 2 * (p1 q) ^ 2)) :=
      ContDiff.mul contDiff_const
        ((p0.contDiff.pow 2).add (ContDiff.mul contDiff_const (p1.contDiff.pow 2)))
    exact htop.of_le le_top
  have hobj : ∀ i : Fin 2, ContDiff ℝ 2 (f i) ∧ StrongConvexOn Set.univ (1 : ℝ) (f i) ∧
      HasLipschitzGrad (2 : ℝ) (f i) (g i) := fun i ↦ by
    refine ⟨hcd i, ?_, ?_⟩
    · rw [hf_quad i]
      exact strongConvexOn_quadObj h1A 0
    · rw [hf_quad i, hg_quad i]
      exact hasLipschitzGrad_quadObj (by norm_num) hA_pd.posSemidef hA2 0
  have hy_eq : ∀ i : Fin 2, y i = WithLp.toLp 2 ![1, 0] := fun i ↦ by
    apply WithLp.ofLp_injective 2
    ext j
    fin_cases j <;> simp [y, g, q₀, s]
  have hs_ne : ∀ i : Fin 2, s i ≠ 0 := fun i hs0 ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hs0
    simp [s] at h0
  have hinner : ∀ i : Fin 2, ⟪s i, y i⟫_ℝ = 1 := fun i ↦ by
    rw [hy_eq i, PiLp.inner_apply, Fin.sum_univ_two]
    simp [s]
  have hnorm_s : ∀ i : Fin 2, ‖s i‖ ^ 2 = 1 := fun i ↦ by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
    simp [s]
  have hnorm_y : ∀ i : Fin 2, ‖y i‖ ^ 2 = 1 := fun i ↦ by
    rw [← real_inner_self_eq_norm_sq, hy_eq i, PiLp.inner_apply, Fin.sum_univ_two]
    simp
  have hbb : ∀ i : Fin 2, bbStepLong (s i) (y i) = 1 ∧ bbStepShort (s i) (y i) = 1 := fun i ↦ by
    rw [bbStepLong_def, bbStepShort_def, hnorm_s i, hnorm_y i, hinner i]
    norm_num
  have hmean_long : agentMean (fun i ↦ bbStepLong (s i) (y i)) = 1 := by
    simp only [agentMean_def, Fin.sum_univ_two, (hbb 0).1, (hbb 1).1, smul_eq_mul]
    norm_num
  have hmean_short : agentMean (fun i ↦ bbStepShort (s i) (y i)) = 1 := by
    simp only [agentMean_def, Fin.sum_univ_two, (hbb 0).2, (hbb 1).2, smul_eq_mul]
    norm_num
  refine ⟨hobj, by norm_num, fun i ↦ ⟨hs_ne i, by rw [hinner i]; norm_num⟩, hbb,
    ⟨hmean_long, by rw [hmean_long]; norm_num⟩, ⟨hmean_short, by rw [hmean_short]; norm_num⟩⟩

/-- Nonnegativity of consecutive error ratios `‖x (k + 1) - xStar‖ / ‖x k - xStar‖` in any
normed space (under totalized division `· / 0 = 0`), refuting any strict `< 0` limit bound. -/
theorem counterexample_superlinear_ratio_nonneg {E : Type*} [NormedAddCommGroup E]
    (x : ℕ → E) (xStar : E) (k : ℕ) :
    0 ≤ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖ :=
  div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- Counterexample refuting superlinear (and exact minimizer) convergence of distributed
Barzilai-Borwein on isotropic local quadratics: with `f₀(x) = (1 / 2) * (x - 1) ^ 2` and
`f₁(x) = (1 / 2) * (x + 1) ^ 2` (`μᵢ = Lᵢ = 1`, global sum `fTot(x) = x ^ 2 + 1` with `μ = L = 2`,
global average `fAvg(x) = (1 / 2) * x ^ 2 + 1 / 2` with `μAvg = LAvg = 1`, unique global
minimizer `xStar = 0`), `W = twoAgentMixMatrix (1 / 4)` (`lam = 1 / 2`), `x₀ = ![0, 0]`, and
unit initial step sizes `α₀ = ![1, 1]`, both BB1 and BB2 step sizes stay identically `1`, yet
`x k 0 → 2 / 3 ≠ 0`, `x k 1 → -2 / 3 ≠ 0`, and `‖x (k + 1) 0 - 0‖ / ‖x k 0 - 0‖ → 1`. -/
theorem counterexample_superlinear_distributed :
    let f : Fin 2 → ℝ → ℝ := fun i x ↦
      if i = 0 then (1 / 2 : ℝ) * (x - 1) ^ 2 else (1 / 2 : ℝ) * (x + 1) ^ 2
    let g : Fin 2 → ℝ → ℝ := fun i x ↦ if i = 0 then x - 1 else x + 1
    let fTot : ℝ → ℝ := fun x ↦ ∑ i : Fin 2, f i x
    let fAvg : ℝ → ℝ := fun x ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, f i x
    let gAvg : ℝ → ℝ := fun x ↦ (2 : ℝ)⁻¹ • ∑ i : Fin 2, g i x
    let W : Matrix (Fin 2) (Fin 2) ℝ := twoAgentMixMatrix (1 / 4 : ℝ)
    let x₀ : Fin 2 → ℝ := ![0, 0]
    let α₀ : Fin 2 → ℝ := ![1, 1]
    let x : ℕ → Fin 2 → ℝ := distGradSeq W g (fun _ ↦ α₀) x₀
    (∀ i j : Fin 2, 0 < W i j) ∧
    (W.IsSymm ∧ W ∈ doublyStochastic ℝ (Fin 2)) ∧
    ((0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1) ∧
    (∀ u : EuclideanSpace ℝ (Fin 2),
      ‖(W - centeringMatrix 2).toEuclideanLin u‖ ≤ (1 / 2 : ℝ) * ‖u‖) ∧
    (∀ i : Fin 2, ContDiff ℝ 2 (f i) ∧ StrongConvexOn Set.univ (1 : ℝ) (f i) ∧
      HasLipschitzGrad (1 : ℝ) (f i) (g i)) ∧
    (∀ z : ℝ, fTot z = z ^ 2 + 1) ∧
    (IsMinOn fTot Set.univ (0 : ℝ) ∧ ∀ z : ℝ, z ≠ 0 → fTot 0 < fTot z) ∧
    StrongConvexOn Set.univ (2 : ℝ) fTot ∧
    HasLipschitzGrad (2 : ℝ) fTot (fun z : ℝ ↦ 2 * z) ∧
    StrongConvexOn Set.univ (1 : ℝ) fAvg ∧
    HasLipschitzGrad (1 : ℝ) fAvg gAvg ∧
    (IsMinOn fAvg Set.univ (0 : ℝ) ∧ ∀ z : ℝ, z ≠ 0 → fAvg 0 < fAvg z) ∧
    (∀ k : ℕ, x (k + 1) 0 ≠ x k 0 ∧ x (k + 1) 1 ≠ x k 1) ∧
    (∀ (k : ℕ) (i : Fin 2), 0 < ⟪x (k + 1) i - x k i, g i (x (k + 1) i) - g i (x k i)⟫_ℝ) ∧
    (∀ (k : ℕ) (i : Fin 2),
      bbStepLong (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i) ∧
    (∀ (k : ℕ) (i : Fin 2),
      bbStepShort (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i) ∧
    (∀ (k : ℕ) (i : Fin 2), |x k i| ≤ 1 ∧ |g i (x k i)| ≤ 2) ∧
    Tendsto (fun k ↦ x k 0) atTop (nhds (2 / 3 : ℝ)) ∧
    Tendsto (fun k ↦ x k 1) atTop (nhds (-2 / 3 : ℝ)) ∧
    ¬ Tendsto (fun k ↦ x k 0) atTop (nhds (0 : ℝ)) ∧
    ¬ Tendsto (fun k ↦ x k 1) atTop (nhds (0 : ℝ)) ∧
    Tendsto (fun k ↦ ‖x (k + 1) 0 - 0‖ / ‖x k 0 - 0‖) atTop (nhds (1 : ℝ)) := by
  intro f g fTot fAvg gAvg W x₀ α₀ x
  obtain ⟨hW_pos, hW_symm, hW_ds, hop⟩ :=
    twoAgentMixMatrix_props (p := 1 / 4) (r := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have hf_eq0 : f 0 = fun z : ℝ ↦ (1 / 2 : ℝ) * (z - 1) ^ 2 + 0 := by
    ext z; simp [f]
  have hf_eq1 : f 1 = fun z : ℝ ↦ (1 / 2 : ℝ) * (z - (-1 : ℝ)) ^ 2 + 0 := by
    ext z; simp [f]
  have hg_eq0 : g 0 = fun z : ℝ ↦ (2 * (1 / 2 : ℝ)) * (z - 1) := by
    ext z; simp [g]
  have hg_eq1 : g 1 = fun z : ℝ ↦ (2 * (1 / 2 : ℝ)) * (z - (-1 : ℝ)) := by
    ext z; simp [g]
  have hobj : ∀ i : Fin 2, ContDiff ℝ 2 (f i) ∧ StrongConvexOn Set.univ (1 : ℝ) (f i) ∧
      HasLipschitzGrad (1 : ℝ) (f i) (g i) := fun i ↦ by
    fin_cases i
    · change ContDiff ℝ 2 (f 0) ∧ StrongConvexOn Set.univ (1 : ℝ) (f 0) ∧
        HasLipschitzGrad (1 : ℝ) (f 0) (g 0)
      rw [hf_eq0, hg_eq0]
      exact ⟨contDiff_q1d (1 / 2) 1 0, strongConvexOn_q1d (by norm_num) 1 0,
        hasLipschitzGrad_q1d (by norm_num) (by norm_num) 1 0⟩
    · change ContDiff ℝ 2 (f 1) ∧ StrongConvexOn Set.univ (1 : ℝ) (f 1) ∧
        HasLipschitzGrad (1 : ℝ) (f 1) (g 1)
      rw [hf_eq1, hg_eq1]
      exact ⟨contDiff_q1d (1 / 2) (-1) 0, strongConvexOn_q1d (by norm_num) (-1) 0,
        hasLipschitzGrad_q1d (by norm_num) (by norm_num) (-1) 0⟩
  have hfTot_eq : ∀ z : ℝ, fTot z = z ^ 2 + 1 := fun z ↦ by
    simp only [fTot, Fin.sum_univ_two, f, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  have hfTot_fun : fTot = fun z : ℝ ↦ (1 : ℝ) * (z - 0) ^ 2 + 1 := by
    ext z; rw [hfTot_eq z]; ring
  have hminTot : IsMinOn fTot Set.univ (0 : ℝ) ∧ ∀ z : ℝ, z ≠ 0 → fTot 0 < fTot z := by
    refine ⟨fun z _ ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, hfTot_eq]; norm_num; positivity
    · simp only [hfTot_eq]; nlinarith [sq_pos_of_ne_zero hz]
  have hscTot : StrongConvexOn Set.univ (2 : ℝ) fTot := by
    rw [hfTot_fun]; exact strongConvexOn_q1d (by norm_num) 0 1
  have hsmTot : HasLipschitzGrad (2 : ℝ) fTot (fun z : ℝ ↦ 2 * z) := by
    have hgTot_fun : (fun z : ℝ ↦ (2 : ℝ) * z) = fun z : ℝ ↦ (2 * (1 : ℝ)) * (z - 0) := by
      ext z; ring
    rw [hfTot_fun, hgTot_fun]
    exact hasLipschitzGrad_q1d (by norm_num) (by norm_num) 0 1
  have hfAvg_eq : fAvg = fun z : ℝ ↦ (1 / 2 : ℝ) * (z - 0) ^ 2 + 1 / 2 := by
    ext z
    simp only [fAvg, Fin.sum_univ_two, f, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    ring
  have hgAvg_eq : gAvg = fun z : ℝ ↦ (2 * (1 / 2 : ℝ)) * (z - 0) := by
    ext z
    simp only [gAvg, Fin.sum_univ_two, g, Fin.isValue, ↓reduceIte, Fin.reduceEq, smul_eq_mul]
    ring
  have hscAvg : StrongConvexOn Set.univ (1 : ℝ) fAvg := by
    rw [hfAvg_eq]; exact strongConvexOn_q1d (by norm_num) 0 (1 / 2)
  have hsmAvg : HasLipschitzGrad (1 : ℝ) fAvg gAvg := by
    rw [hfAvg_eq, hgAvg_eq]; exact hasLipschitzGrad_q1d (by norm_num) (by norm_num) 0 (1 / 2)
  have hminAvg : IsMinOn fAvg Set.univ (0 : ℝ) ∧ ∀ z : ℝ, z ≠ 0 → fAvg 0 < fAvg z := by
    refine ⟨fun z _ ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, hfAvg_eq]; norm_num; positivity
    · simp only [hfAvg_eq]; nlinarith [sq_pos_of_ne_zero hz]
  have hform : ∀ k : ℕ,
      x k 0 = 2 / 3 - (2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ k ∧
      x k 1 = -2 / 3 + (2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      simp [x, x₀]
      norm_num
    | succ k ih =>
      dsimp only [x] at ih ⊢
      rw [distGradSeq_succ]
      simp only [distGradStep_apply, mixAgents_apply, twoAgentMixMatrix_apply,
        Fin.sum_univ_two, Fin.isValue, ↓reduceIte, Fin.reduceEq, ih.1, ih.2, W, α₀, g,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [pow_succ]
      constructor <;> ring
  have hne : ∀ k : ℕ, x (k + 1) 0 ≠ x k 0 ∧ x (k + 1) 1 ≠ x k 1 := by
    intro k
    have h1 := hform k
    have h2 := hform (k + 1)
    have hp : (-1 / 2 : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by norm_num)
    constructor
    · rw [h2.1, h1.1, pow_succ]
      intro heq
      apply hp
      linarith
    · rw [h2.2, h1.2, pow_succ]
      intro heq
      apply hp
      linarith
  have hgdiff : ∀ (k : ℕ) (i : Fin 2),
      g i (x (k + 1) i) - g i (x k i) = (1 : ℝ) * (x (k + 1) i - x k i) := by
    intro k i
    fin_cases i <;> simp [g]
  have hcurv : ∀ (k : ℕ) (i : Fin 2),
      0 < ⟪x (k + 1) i - x k i, g i (x (k + 1) i) - g i (x k i)⟫_ℝ := by
    intro k i
    rw [hgdiff k i, one_mul, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    fin_cases i
    · change 0 < (x (k + 1) 0 - x k 0) ^ 2
      exact sq_pos_of_ne_zero (sub_ne_zero.2 (hne k).1)
    · change 0 < (x (k + 1) 1 - x k 1) ^ 2
      exact sq_pos_of_ne_zero (sub_ne_zero.2 (hne k).2)
  have hbb1 : ∀ (k : ℕ) (i : Fin 2),
      bbStepLong (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i := by
    intro k i
    rw [hgdiff k i]
    fin_cases i
    · change bbStepLong (x (k + 1) 0 - x k 0) (1 * (x (k + 1) 0 - x k 0)) = α₀ 0
      rw [bbStepLong_real_linear (sub_ne_zero.2 (hne k).1)]
      simp [α₀]
    · change bbStepLong (x (k + 1) 1 - x k 1) (1 * (x (k + 1) 1 - x k 1)) = α₀ 1
      rw [bbStepLong_real_linear (sub_ne_zero.2 (hne k).2)]
      simp [α₀]
  have hbb2 : ∀ (k : ℕ) (i : Fin 2),
      bbStepShort (x (k + 1) i - x k i) (g i (x (k + 1) i) - g i (x k i)) = α₀ i := by
    intro k i
    rw [hgdiff k i]
    fin_cases i
    · change bbStepShort (x (k + 1) 0 - x k 0) (1 * (x (k + 1) 0 - x k 0)) = α₀ 0
      rw [bbStepShort_real_linear (sub_ne_zero.2 (hne k).1)]
      simp [α₀]
    · change bbStepShort (x (k + 1) 1 - x k 1) (1 * (x (k + 1) 1 - x k 1)) = α₀ 1
      rw [bbStepShort_real_linear (sub_ne_zero.2 (hne k).2)]
      simp [α₀]
  have hpow_le : ∀ m : ℕ, |(-1 / 2 : ℝ) ^ (m + 1)| ≤ 1 / 2 := fun m ↦ by
    rw [abs_pow, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num, pow_succ']
    have hle : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hbound : ∀ (k : ℕ) (i : Fin 2), |x k i| ≤ 1 ∧ |g i (x k i)| ≤ 2 := by
    intro k i
    cases k with
    | zero =>
      fin_cases i <;> simp [x, x₀, g]
    | succ m =>
      have hk := hform (m + 1)
      have hp := hpow_le m
      fin_cases i
      · change |x (m + 1) 0| ≤ 1 ∧ |g 0 (x (m + 1) 0)| ≤ 2
        rw [hk.1]
        have hx0_le : |2 / 3 - (2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| ≤ 1 := by
          calc |2 / 3 - (2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)|
              ≤ |2 / 3| + |(2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| := abs_sub _ _
            _ = 2 / 3 + (2 / 3) * |(-1 / 2 : ℝ) ^ (m + 1)| := by
                rw [abs_of_pos (by norm_num), abs_mul, abs_of_pos (by norm_num)]
            _ ≤ 2 / 3 + (2 / 3) * (1 / 2) := by linarith
            _ = 1 := by norm_num
        refine ⟨hx0_le, ?_⟩
        simp only [g, ↓reduceIte]
        have hsub : |2 / 3 - (2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1) - 1| ≤
            |2 / 3 - (2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| + 1 := by
          simpa using abs_sub (2 / 3 - (2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)) 1
        linarith
      · change |x (m + 1) 1| ≤ 1 ∧ |g 1 (x (m + 1) 1)| ≤ 2
        rw [hk.2]
        have hx1_le : |-2 / 3 + (2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| ≤ 1 := by
          calc |-2 / 3 + (2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)|
              ≤ |-2 / 3| + |(2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| := abs_add_le _ _
            _ = 2 / 3 + (2 / 3) * |(-1 / 2 : ℝ) ^ (m + 1)| := by
                rw [show |(-2 / 3 : ℝ)| = 2 / 3 by norm_num, abs_mul, abs_of_pos (by norm_num)]
            _ ≤ 2 / 3 + (2 / 3) * (1 / 2) := by linarith
            _ = 1 := by norm_num
        refine ⟨hx1_le, ?_⟩
        simp only [g, Fin.reduceEq, ↓reduceIte]
        have hadd : |-2 / 3 + (2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1) + 1| ≤
            |-2 / 3 + (2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)| + 1 := by
          simpa using abs_add_le (-2 / 3 + (2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ (m + 1)) 1
        linarith
  have hpow_tend : Tendsto (fun k : ℕ ↦ (-1 / 2 : ℝ) ^ k) atTop (nhds (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_iff.2 (by norm_num)
  have htend0 : Tendsto (fun k ↦ x k 0) atTop (nhds (2 / 3 : ℝ)) := by
    have hfun : (fun k ↦ x k 0) = fun k ↦ 2 / 3 - (2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ k :=
      funext fun k ↦ (hform k).1
    rw [hfun]
    simpa using tendsto_const_nhds.sub (hpow_tend.const_mul (2 / 3 : ℝ))
  have htend1 : Tendsto (fun k ↦ x k 1) atTop (nhds (-2 / 3 : ℝ)) := by
    have hfun : (fun k ↦ x k 1) = fun k ↦ -2 / 3 + (2 / 3 : ℝ) * (-1 / 2 : ℝ) ^ k :=
      funext fun k ↦ (hform k).2
    rw [hfun]
    simpa using tendsto_const_nhds.add (hpow_tend.const_mul (2 / 3 : ℝ))
  have hnot0 : ¬ Tendsto (fun k ↦ x k 0) atTop (nhds (0 : ℝ)) := by
    intro ht
    have heq := tendsto_nhds_unique htend0 ht
    norm_num at heq
  have hnot1 : ¬ Tendsto (fun k ↦ x k 1) atTop (nhds (0 : ℝ)) := by
    intro ht
    have heq := tendsto_nhds_unique htend1 ht
    norm_num at heq
  have hratio_tend : Tendsto (fun k ↦ ‖x (k + 1) 0 - 0‖ / ‖x k 0 - 0‖) atTop (nhds (1 : ℝ)) := by
    have hnum : Tendsto (fun k ↦ ‖x (k + 1) 0 - 0‖) atTop (nhds (2 / 3 : ℝ)) := by
      simpa using ((tendsto_add_atTop_iff_nat 1).2 htend0).sub_const (0 : ℝ) |>.norm
    have hden : Tendsto (fun k ↦ ‖x k 0 - 0‖) atTop (nhds (2 / 3 : ℝ)) := by
      simpa using (htend0.sub_const (0 : ℝ)).norm
    simpa [Pi.div_def] using hnum.div hden (by norm_num)
  exact ⟨hW_pos, ⟨hW_symm, hW_ds⟩, by norm_num, hop, hobj, hfTot_eq, hminTot, hscTot, hsmTot,
    hscAvg, hsmAvg, hminAvg, hne, hcurv, hbb1, hbb2, hbound, htend0, htend1, hnot0, hnot1,
    hratio_tend⟩

end Papers.arxiv_2206_09285

end
