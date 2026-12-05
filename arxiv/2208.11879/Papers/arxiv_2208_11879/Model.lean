module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lindon Roberts, Edward Smyth, "A simplified
   convergence theory for Byzantine resilient stochastic gradient descent", arXiv:2208.11879
   (v1), https://arxiv.org/abs/2208.11879, DOI: https://doi.org/10.1016/j.ejco.2022.100038.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Process.Adapted

/-!
# Byzantine Adversarial Distributed Learning Model and BRSGD Algorithm

Formalization of Section 2.1 and Section 2.2 of Lindon Roberts and Edward Smyth,
*A Simplified Convergence Theory for Byzantine Resilient Stochastic Gradient Descent*
(`arXiv:2208.11879v1`):

1. **Distributed empirical risk minimization** (`\label{prob:2}`, equations (2.1)–(2.2)):
   node empirical risk `nodeEmpiricalRisk` and average empirical risk `averageEmpiricalRisk` over
   $m$ client nodes on $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`), together with preservation of
   lower bounds and $L$-smoothness (`hasLipschitzGrad_averageEmpiricalRisk`) under node averaging.
2. **Byzantine adversaries** (Definition 2.1, equation (2.3)): corrupted local gradient vector
   `byzantineGradient` replacing $q$ out of $m$ node gradients by adversarial vectors $(B_i)_k$,
   and honest node cardinality `card_honestNodes_eq`.
3. **Byzantine Resilient SGD (BRSGD)** (Algorithm 1, `\label{alg_brsgd}`, equations (2.4)–(2.5)):
   aggregated gradient estimator `brsgdAggregatedGrad`, single-step update `brsgdStep`, iterate
   recursion `brsgdIterates`, node gradient estimator `nodeGradEstimator`
   (`integral_nodeGradEstimator_eq`), and filtered adapted BRSGD trajectory predicate
   `IsAdaptedBrsgd` (`IsAdaptedBrsgd.condExp_iterate_eq_self`,
   `IsAdaptedBrsgd.condExp_inner_grad_A`, `IsAdaptedBrsgd.condExp_inner_grad_G`).
4. **$\alpha$-Byzantine resilience and conditional Jensen reduction** (Assumption 2.2,
   `\label{ass_resilient_agg}`, and Remark 2.3, `\label{eq_resilient_agg_weaker}` and equations
   (2.6)–(2.8)): moment-partition $\alpha$-Byzantine resilience `IsAlphaByzantineResilient`,
   second-moment $\alpha$-Byzantine resilience `IsWeakByzantineResilient`, conditional Jensen's
   inequality `sq_condExp_norm_le_condExp_norm_sq`, the Remark 2.3 reduction
   `IsAlphaByzantineResilient.toIsWeakByzantineResilient` ($E = C_1 + C_2$), and concrete
   aggregation operators (`meanAggregator`, `geometricMedianLoss`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2208_11879

open Filter MeasureTheory ProbabilityTheory Set Finset
open scoped RealInnerProductSpace Gradient Topology BigOperators

/-! ### $L$-Smoothness (Lipschitz-Continuous Gradient) -/

section LipschitzGradient

/-- $L$-smoothness of a real-valued function $f : E \to \mathbb{R}$ on a real inner product space
with gradient map $g : E \to E$: $L \ge 0$, $f$ has Fréchet derivative
$v \mapsto \langle g(x), v \rangle$ at every $x \in E$, and $g$ is $L$-Lipschitz continuous. -/
structure HasLipschitzGrad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : ℝ) (f : E → ℝ) (g : E → E) : Prop where
  /-- The Lipschitz constant $L$ is nonnegative. -/
  nonneg : 0 ≤ L
  /-- $g(x)$ is the gradient of $f$ at every $x \in E$. -/
  hasFDerivAt : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x
  /-- The gradient map $g$ is $L$-Lipschitz continuous. -/
  lipschitz : ∀ x y : E, ‖g x - g y‖ ≤ L * ‖x - y‖

/-- If $f$ has an $L$-Lipschitz gradient $g$, then $g$ is continuous. -/
theorem HasLipschitzGrad.continuous_grad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) : Continuous g := by
  rw [Metric.continuous_iff]
  intro x ε hε
  have hL1 : 0 < L + 1 := by linarith [h.nonneg]
  refine ⟨ε / (L + 1), div_pos hε hL1, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy ⊢
  calc
    ‖g y - g x‖ ≤ L * ‖y - x‖ := h.lipschitz y x
    _ ≤ (L + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
    _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy hL1
    _ = ε := mul_div_cancel₀ ε hL1.ne'

/-- If $f$ has an $L$-Lipschitz gradient $g$, then $f$ is continuous. -/
theorem HasLipschitzGrad.continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) : Continuous f :=
  continuous_iff_continuousAt.2 fun x ↦ (h.hasFDerivAt x).continuousAt

/-- Quadratic descent upper bound for $L$-smooth functions:
$f(y) \le f(x) + \langle g(x), y - x \rangle + \frac{L}{2} \|y - x\|^2$. -/
theorem HasLipschitzGrad.apply_le_add_inner_add_div_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (x y : E) :
    f y ≤ f x + ⟪g x, y - x⟫ + L / 2 * ‖y - x‖ ^ 2 := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  let φ : ℝ → ℝ := fun t ↦
    f (γ t) - f x - t * ⟪g x, y - x⟫ - L / 2 * (t * t) * ‖y - x‖ ^ 2
  have h1 : ∀ t : ℝ, HasDerivAt (fun s ↦ f (γ s)) ⟪g (γ t), y - x⟫ t := by
    intro t
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hf := hasFDerivAt_iff_isLittleO_nhds_zero.1 (h.hasFDerivAt (γ t))
    rw [Asymptotics.isLittleO_iff] at hf ⊢
    intro c hc
    have hyn_pos : 0 < ‖y - x‖ + 1 := by positivity
    have hball := hf (div_pos hc hyn_pos)
    rw [Metric.eventually_nhds_iff] at hball ⊢
    rcases hball with ⟨δ, hδ, hball⟩
    refine ⟨δ / (‖y - x‖ + 1), div_pos hδ hyn_pos, fun s hs ↦ ?_⟩
    rw [dist_zero_right] at hs
    have hγ_add : γ (t + s) = γ t + s • (y - x) := by
      dsimp [γ]
      rw [add_smul, add_assoc]
    have hv_lt : dist (s • (y - x)) 0 < δ := by
      rw [dist_zero_right, norm_smul]
      calc
        ‖s‖ * ‖y - x‖ ≤ ‖s‖ * (‖y - x‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s)
        _ < (δ / (‖y - x‖ + 1)) * (‖y - x‖ + 1) :=
          mul_lt_mul_of_pos_right hs hyn_pos
        _ = δ := div_mul_cancel₀ δ hyn_pos.ne'
    have hstep := hball hv_lt
    rw [hγ_add]
    have hlin : (innerSL ℝ (g (γ t))) (s • (y - x)) = s • ⟪g (γ t), y - x⟫ := by
      rw [innerSL_apply_apply, inner_smul_right, smul_eq_mul]
    rw [hlin] at hstep
    calc
      ‖f (γ t + s • (y - x)) - f (γ t) - s • ⟪g (γ t), y - x⟫‖
          ≤ c / (‖y - x‖ + 1) * ‖s • (y - x)‖ := hstep
      _ = c / (‖y - x‖ + 1) * (‖s‖ * ‖y - x‖) := by rw [norm_smul]
      _ ≤ c / (‖y - x‖ + 1) * (‖s‖ * (‖y - x‖ + 1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg s))
          (div_pos hc hyn_pos).le
      _ = c * ‖s‖ := by
        rw [mul_comm ‖s‖ (‖y - x‖ + 1), ← mul_assoc, div_mul_cancel₀ c hyn_pos.ne']
  have hφ : ∀ t : ℝ, HasDerivAt φ
      (⟪g (γ t) - g x, y - x⟫ - L * t * ‖y - x‖ ^ 2) t := fun t ↦ by
    have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪g x, y - x⟫) ⟪g x, y - x⟫ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪g x, y - x⟫
    have h3 : HasDerivAt (fun s : ℝ ↦ L / 2 * (s * s) * ‖y - x‖ ^ 2)
        (L * t * ‖y - x‖ ^ 2) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t :=
        (hasDerivAt_id t).mul (hasDerivAt_id t)
      have hmul := (hsq.const_mul (L / 2)).mul_const (‖y - x‖ ^ 2)
      convert hmul using 1
      ring
    have hsub := (((h1 t).sub_const (f x)).sub h2).sub h3
    rwa [← inner_sub_left] at hsub
  have hle : φ 1 ≤ φ 0 := by
    have hf_cont : ContinuousOn φ (Set.Icc 0 1) :=
      fun t _ ↦ (hφ t).continuousAt.continuousWithinAt
    have hf_right : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        HasDerivWithinAt φ (⟪g (γ t) - g x, y - x⟫ - L * t * ‖y - x‖ ^ 2) (Set.Ici t) t :=
      fun t _ ↦ (hφ t).hasDerivWithinAt
    let B : ℝ → ℝ := fun _ ↦ φ 0
    have hB_cont : ContinuousOn B (Set.Icc 0 1) := continuousOn_const
    have hB_right : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        HasDerivWithinAt B 0 (Set.Ici t) t :=
      fun t _ ↦ (hasDerivAt_const t (φ 0)).hasDerivWithinAt
    have h0 : φ 0 ≤ B 0 := le_rfl
    have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ⟪g (γ t) - g x, y - x⟫ - L * t * ‖y - x‖ ^ 2 ≤ 0 := by
      intro t ht
      have hcs : ⟪g (γ t) - g x, y - x⟫ ≤ ‖g (γ t) - g x‖ * ‖y - x‖ := real_inner_le_norm _ _
      have hlip : ‖g (γ t) - g x‖ ≤ L * ‖γ t - x‖ := h.lipschitz (γ t) x
      have hsub : γ t - x = t • (y - x) := by dsimp [γ]; abel
      have hnorm : ‖γ t - x‖ = t * ‖y - x‖ := by
        rw [hsub, norm_smul, Real.norm_of_nonneg ht.1]
      rw [hnorm] at hlip
      have hmul : ‖g (γ t) - g x‖ * ‖y - x‖ ≤ L * t * ‖y - x‖ ^ 2 := by
        calc
          ‖g (γ t) - g x‖ * ‖y - x‖ ≤ (L * (t * ‖y - x‖)) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
          _ = L * t * ‖y - x‖ ^ 2 := by ring
      linarith
    exact image_le_of_deriv_right_le_deriv_boundary hf_cont hf_right h0 hB_cont hB_right
      hbound (Set.right_mem_Icc.2 zero_le_one)
  have hγ1 : γ 1 = y := by dsimp [γ]; rw [one_smul]; abel
  have hγ0 : γ 0 = x := by dsimp [γ]; rw [zero_smul, add_zero]
  have hφ1 : φ 1 = f y - f x - ⟪g x, y - x⟫ - L / 2 * ‖y - x‖ ^ 2 := by
    dsimp [φ]; rw [hγ1]; ring
  have hφ0 : φ 0 = 0 := by
    dsimp [φ]; rw [hγ0]; ring
  linarith

/-- The quadratic function $w \mapsto \frac{1}{2} \|w\|^2$ is $1$-smooth with gradient
$\mathrm{id}$. -/
theorem hasLipschitzGrad_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    HasLipschitzGrad 1 (fun x : E ↦ ‖x‖ ^ 2 / 2) id := by
  refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp⟩
  dsimp only [id_eq]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hfun : (fun h : E ↦ ‖x + h‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - (innerSL ℝ x) h) =
      fun h : E ↦ ‖h‖ ^ 2 / 2 := by
    ext h
    rw [innerSL_apply_apply, norm_add_sq_real]
    ring
  rw [hfun, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) (mul_pos zero_lt_two hc)] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [Real.norm_of_nonneg (by positivity)]
  nlinarith [norm_nonneg h]

end LipschitzGradient

/-! ### Section 2.1: Distributed empirical risk minimization and Byzantine adversaries -/

section EmpiricalRisk

variable {d m n : ℕ} {X Y Pred : Type*}

/-- Empirical risk $F_i(w) := \frac{1}{n_i} \sum_{j=1}^{n_i} l((y_i)_j, f((x_i)_j; w))$ at node $i$
on a local dataset of $n$ input-output pairs (equation (2.2)). -/
def nodeEmpiricalRisk (loss : Y → Pred → ℝ)
    (model : X → EuclideanSpace ℝ (Fin d) → Pred) (data : Fin n → X × Y)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n : ℝ)⁻¹ * ∑ j : Fin n, loss (data j).2 (model (data j).1 w)

/-- Defining formula for `nodeEmpiricalRisk`. -/
theorem nodeEmpiricalRisk_def (loss : Y → Pred → ℝ)
    (model : X → EuclideanSpace ℝ (Fin d) → Pred) (data : Fin n → X × Y)
    (w : EuclideanSpace ℝ (Fin d)) :
    nodeEmpiricalRisk loss model data w =
      (n : ℝ)⁻¹ * ∑ j : Fin n, loss (data j).2 (model (data j).1 w) := rfl

/-- Average empirical risk objective $F(w) := \frac{1}{m} \sum_{i=1}^m F_i(w)$ across $m$ nodes
(`\label{prob:2}`, equation (2.1)). -/
def averageEmpiricalRisk (F_node : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, F_node i w

/-- Defining formula for `averageEmpiricalRisk`. -/
theorem averageEmpiricalRisk_def (F_node : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    averageEmpiricalRisk F_node w = (m : ℝ)⁻¹ * ∑ i : Fin m, F_node i w := rfl

@[simp]
theorem averageEmpiricalRisk_const (hm : 0 < m) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : EuclideanSpace ℝ (Fin d)) :
    averageEmpiricalRisk (fun _ : Fin m ↦ f) w = f w := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  simp [averageEmpiricalRisk, hm_ne]

/-- If every node objective $F_i$ is bounded below by $F_{\mathrm{low}}$ and $m > 0$, then the
average empirical risk $F = \frac{1}{m} \sum_{i=1}^m F_i$ is bounded below by $F_{\mathrm{low}}$. -/
theorem le_averageEmpiricalRisk_of_forall_le (hm : 0 < m)
    {F_node : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {F_low : ℝ}
    (hlow : ∀ i : Fin m, ∀ w, F_low ≤ F_node i w) (w : EuclideanSpace ℝ (Fin d)) :
    F_low ≤ averageEmpiricalRisk F_node w := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [averageEmpiricalRisk, le_inv_mul_iff₀ hm_pos]
  have hsum : ∑ _i : Fin m, F_low ≤ ∑ i : Fin m, F_node i w :=
    Finset.sum_le_sum fun i _ ↦ hlow i w
  simpa using hsum

/-- Fréchet derivative of the average empirical risk $F = \frac{1}{m} \sum_{i=1}^m F_i$. -/
theorem hasFDerivAt_averageEmpiricalRisk
    {F_node : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {g_node : Fin m → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {w : EuclideanSpace ℝ (Fin d)}
    (hd : ∀ i : Fin m, HasFDerivAt (F_node i) (innerSL ℝ (g_node i w)) w) :
    HasFDerivAt (averageEmpiricalRisk F_node)
      (innerSL ℝ ((m : ℝ)⁻¹ • ∑ i : Fin m, g_node i w)) w := by
  have hsum : HasFDerivAt (∑ i : Fin m, F_node i)
      (∑ i : Fin m, innerSL ℝ (g_node i w)) w :=
    HasFDerivAt.sum fun i _ ↦ hd i
  have hsmul : HasFDerivAt ((m : ℝ)⁻¹ • ∑ i : Fin m, F_node i)
      ((m : ℝ)⁻¹ • ∑ i : Fin m, innerSL ℝ (g_node i w)) w :=
    hsum.const_smul (m : ℝ)⁻¹
  have hfun : ((m : ℝ)⁻¹ • ∑ i : Fin m, F_node i) = averageEmpiricalRisk F_node := by
    ext x
    simp [averageEmpiricalRisk]
  rw [hfun] at hsmul
  convert hsmul using 1
  ext v
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, innerSL_apply_apply, inner_smul_left, sum_inner, RCLike.conj_to_real,
    smul_eq_mul, Finset.mul_sum]

/-- Gradient of the average empirical risk $F = \frac{1}{m} \sum_{i=1}^m F_i$ when each $F_i$ is
differentiable. -/
theorem gradient_averageEmpiricalRisk
    {F_node : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d)}
    (hd : ∀ i : Fin m, DifferentiableAt ℝ (F_node i) w) :
    ∇ (averageEmpiricalRisk F_node) w = (m : ℝ)⁻¹ • ∑ i : Fin m, ∇ (F_node i) w := by
  have hfd : HasFDerivAt (averageEmpiricalRisk F_node)
      (innerSL ℝ ((m : ℝ)⁻¹ • ∑ i : Fin m, ∇ (F_node i) w)) w :=
    hasFDerivAt_averageEmpiricalRisk fun i ↦ (hd i).hasGradientAt.hasFDerivAt
  have hgrad : HasGradientAt (averageEmpiricalRisk F_node)
      ((m : ℝ)⁻¹ • ∑ i : Fin m, ∇ (F_node i) w) w := hfd
  exact hgrad.gradient

/-- If $m > 0$ and each node objective $F_i$ is $L$-smooth (`HasLipschitzGrad`), then the
average empirical risk $F = \frac{1}{m} \sum_{i=1}^m F_i$ is $L$-smooth with gradient
$\nabla F(w) = \frac{1}{m} \sum_{i=1}^m \nabla F_i(w)$. -/
theorem hasLipschitzGrad_averageEmpiricalRisk (hm : 0 < m) {L : ℝ}
    {F_node : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsmooth : ∀ i : Fin m, HasLipschitzGrad L (F_node i) (∇ (F_node i))) :
    HasLipschitzGrad L (averageEmpiricalRisk F_node) (∇ (averageEmpiricalRisk F_node)) := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hL : 0 ≤ L := (hsmooth i₀).nonneg
  have hdiff : ∀ i w, DifferentiableAt ℝ (F_node i) w :=
    fun i w ↦ ((hsmooth i).hasFDerivAt w).differentiableAt
  have hgrad_eq : ∀ w, ∇ (averageEmpiricalRisk F_node) w =
      (m : ℝ)⁻¹ • ∑ i : Fin m, ∇ (F_node i) w :=
    fun w ↦ gradient_averageEmpiricalRisk fun i ↦ hdiff i w
  refine ⟨hL, fun w ↦ ?_, fun x y ↦ ?_⟩
  · rw [hgrad_eq w]
    exact hasFDerivAt_averageEmpiricalRisk fun i ↦ (hsmooth i).hasFDerivAt w
  · rw [hgrad_eq x, hgrad_eq y, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
      abs_inv, Nat.abs_cast]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 hm
    rw [inv_mul_le_iff₀ hm_pos]
    calc
      ‖∑ i : Fin m, (∇ (F_node i) x - ∇ (F_node i) y)‖
          ≤ ∑ i : Fin m, ‖∇ (F_node i) x - ∇ (F_node i) y‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin m, L * ‖x - y‖ := Finset.sum_le_sum fun i _ ↦ (hsmooth i).lipschitz x y
      _ = (m : ℝ) * (L * ‖x - y‖) := by simp

end EmpiricalRisk

/-! ### Definition 2.1: Byzantine adversaries and corrupted node gradients -/

section ByzantineAdversaries

variable {d m : ℕ}

/-- Corrupted local gradient family $(\tilde{g}_i)_k$ in the presence of Byzantine adversaries
(Definition 2.1, equation (2.3)): $(\tilde{g}_i)_k = (B_i)_k$ if node $i$ is in the Byzantine
adversary set `byzantineNodes`, and $(\tilde{g}_i)_k = (g_i)_k$ otherwise. -/
def byzantineGradient (byzantineNodes : Finset (Fin m))
    (g B : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    EuclideanSpace ℝ (Fin d) :=
  if i ∈ byzantineNodes then B i else g i

/-- Defining formula for `byzantineGradient`. -/
theorem byzantineGradient_def (byzantineNodes : Finset (Fin m))
    (g B : Fin m → EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    byzantineGradient byzantineNodes g B i =
      if i ∈ byzantineNodes then B i else g i := rfl

@[simp, grind =]
theorem byzantineGradient_of_mem {byzantineNodes : Finset (Fin m)}
    (g B : Fin m → EuclideanSpace ℝ (Fin d)) {i : Fin m} (hi : i ∈ byzantineNodes) :
    byzantineGradient byzantineNodes g B i = B i := by
  simp [byzantineGradient, hi]

@[simp, grind =]
theorem byzantineGradient_of_notMem {byzantineNodes : Finset (Fin m)}
    (g B : Fin m → EuclideanSpace ℝ (Fin d)) {i : Fin m} (hi : i ∉ byzantineNodes) :
    byzantineGradient byzantineNodes g B i = g i := by
  simp [byzantineGradient, hi]

@[simp, grind =]
theorem byzantineGradient_empty (g B : Fin m → EuclideanSpace ℝ (Fin d)) :
    byzantineGradient (∅ : Finset (Fin m)) g B = g := by
  ext i j
  simp [byzantineGradient]

/-- If `byzantineNodes` has cardinality $q$, then the remaining $m - q$ nodes are honest and report
their uncorrupted gradient estimates $(g_i)_k$. -/
theorem card_honestNodes_eq {byzantineNodes : Finset (Fin m)} {q : ℕ}
    (hq : #byzantineNodes = q) :
    #(Finset.univ \ byzantineNodes) = m - q := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hq]

end ByzantineAdversaries

/-! ### Section 2.2: BRSGD algorithm and filtered stochastic process framework -/

section BrsgdAlgorithm

variable {Ω Z : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {d m : ℕ}

/-- Aggregated gradient estimate $A_k(\omega) = \mathrm{Agg}((\tilde{g}_1)_k(\omega), \dots,
(\tilde{g}_m)_k(\omega))$ at iteration $k$ of BRSGD (Algorithm 1, `\label{alg_brsgd}`, line 11). -/
def brsgdAggregatedGrad
    (Agg : (Fin m → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (byzantineNodes : ℕ → Finset (Fin m))
    (g B : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  Agg (byzantineGradient (byzantineNodes k) (fun i ↦ g k i ω) (fun i ↦ B k i ω))

/-- Defining formula for `brsgdAggregatedGrad`. -/
theorem brsgdAggregatedGrad_def
    (Agg : (Fin m → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d))
    (byzantineNodes : ℕ → Finset (Fin m))
    (g B : ℕ → Fin m → Ω → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ω : Ω) :
    brsgdAggregatedGrad Agg byzantineNodes g B k ω =
      Agg (byzantineGradient (byzantineNodes k) (fun i ↦ g k i ω) (fun i ↦ B k i ω)) := rfl

/-- Single gradient descent-type update step $w_{k+1} = w_k - \alpha_k A_k$ of BRSGD
(Algorithm 1, `\label{alg_brsgd}`, line 12). -/
def brsgdStep (α_k : ℝ) (w_k A_k : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  w_k - α_k • A_k

/-- Defining formula for `brsgdStep`. -/
theorem brsgdStep_def (α_k : ℝ) (w_k A_k : EuclideanSpace ℝ (Fin d)) :
    brsgdStep α_k w_k A_k = w_k - α_k • A_k := rfl

@[simp, grind =]
theorem norm_brsgdStep_sub_self (α_k : ℝ) (w_k A_k : EuclideanSpace ℝ (Fin d)) :
    brsgdStep α_k w_k A_k - w_k = -(α_k • A_k) := by
  simp [brsgdStep]

/-- Iterate trajectory $\{w_k\}_{k \in \mathbb{N}}$ generated by BRSGD (Algorithm 1,
`\label{alg_brsgd}`) from initial iterate $w_0$ with learning rate sequence $\{\alpha_k\}$ and
aggregated gradients $\{A_k\}$. -/
def brsgdIterates (w₀ : Ω → EuclideanSpace ℝ (Fin d)) (α_seq : ℕ → ℝ)
    (A : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : ℕ → Ω → EuclideanSpace ℝ (Fin d)
  | 0, ω => w₀ ω
  | k + 1, ω => brsgdStep (α_seq k) (brsgdIterates w₀ α_seq A k ω) (A k ω)

@[simp, grind =]
theorem brsgdIterates_zero (w₀ : Ω → EuclideanSpace ℝ (Fin d)) (α_seq : ℕ → ℝ)
    (A : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    brsgdIterates w₀ α_seq A 0 ω = w₀ ω := rfl

@[simp, grind =]
theorem brsgdIterates_succ (w₀ : Ω → EuclideanSpace ℝ (Fin d)) (α_seq : ℕ → ℝ)
    (A : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ω : Ω) :
    brsgdIterates w₀ α_seq A (k + 1) ω =
      brsgdIterates w₀ α_seq A k ω - α_seq k • A k ω := rfl

/-- Honest node stochastic gradient estimator
$g_i(w_k)(\omega) := G(w_k(\omega), (\zeta_k)_i(\omega))$ computed by node $i$ at iteration $k$
from a shared gradient oracle $G(w, \zeta)$ (Section 2.2, line 236). -/
def nodeGradEstimator (G : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ζ : ℕ → Fin m → Ω → Z)
    (k : ℕ) (i : Fin m) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  G (w k ω) (ζ k i ω)

/-- Defining formula for `nodeGradEstimator`. -/
theorem nodeGradEstimator_def (G : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ζ : ℕ → Fin m → Ω → Z)
    (k : ℕ) (i : Fin m) (ω : Ω) :
    nodeGradEstimator G w ζ k i ω = G (w k ω) (ζ k i ω) := rfl

/-- Because the local datasets are i.i.d. across nodes and $G(w, \zeta)$ does not depend on the node
index, any two nodes $i, j \in [m]$ whose samples $(\zeta_k)_i$ and $(\zeta_k)_j$ are identically
distributed produce identical expected gradient estimators at any point $w$:
$\mathbb{E}[g_i(w)] = \mathbb{E}[g_j(w)]$ (equation (2.4)). -/
theorem integral_nodeGradEstimator_eq [MeasurableSpace Z]
    (G : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (w_pt : EuclideanSpace ℝ (Fin d)) (ζ : ℕ → Fin m → Ω → Z)
    (k : ℕ) (i j : Fin m)
    (hG : AEStronglyMeasurable (G w_pt) (Measure.map (ζ k i) μ))
    (hmeas_i : AEMeasurable (ζ k i) μ)
    (hmeas_j : AEMeasurable (ζ k j) μ)
    (hlaw : Measure.map (ζ k i) μ = Measure.map (ζ k j) μ) :
    ∫ ω, nodeGradEstimator G (fun _ _ ↦ w_pt) ζ k i ω ∂μ =
      ∫ ω, nodeGradEstimator G (fun _ _ ↦ w_pt) ζ k j ω ∂μ := by
  have hi : ∫ ω, nodeGradEstimator G (fun _ _ ↦ w_pt) ζ k i ω ∂μ =
      ∫ z, G w_pt z ∂Measure.map (ζ k i) μ :=
    (integral_map hmeas_i hG).symm
  have hj : ∫ ω, nodeGradEstimator G (fun _ _ ↦ w_pt) ζ k j ω ∂μ =
      ∫ z, G w_pt z ∂Measure.map (ζ k j) μ := by
    refine (integral_map hmeas_j ?_).symm
    simpa only [hlaw] using hG
  rw [hi, hj, hlaw]

/-- Random-iterate version of equation (2.4) (`main_arxiv.tex`, line 239): if the joint
distribution of $(w_k, (\zeta_k)_i)$ agrees with that of $(w_k, (\zeta_k)_j)$ (for example when
$(\zeta_k)_i$ and $(\zeta_k)_j$ are identically distributed and independent of $w_k$), then
$\mathbb{E}[g_i(w_k)] = \mathbb{E}[g_j(w_k)]$. -/
theorem integral_nodeGradEstimator_eq_of_map_prod_eq [MeasurableSpace Z]
    [MeasurableSpace (EuclideanSpace ℝ (Fin d))]
    (G : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d))
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ζ : ℕ → Fin m → Ω → Z)
    (k : ℕ) (i j : Fin m)
    (hG : AEStronglyMeasurable (Function.uncurry G)
      (Measure.map (fun ω ↦ (w k ω, ζ k i ω)) μ))
    (hmeas_i : AEMeasurable (fun ω ↦ (w k ω, ζ k i ω)) μ)
    (hmeas_j : AEMeasurable (fun ω ↦ (w k ω, ζ k j ω)) μ)
    (hlaw : Measure.map (fun ω ↦ (w k ω, ζ k i ω)) μ =
      Measure.map (fun ω ↦ (w k ω, ζ k j ω)) μ) :
    ∫ ω, nodeGradEstimator G w ζ k i ω ∂μ =
      ∫ ω, nodeGradEstimator G w ζ k j ω ∂μ := by
  have hi : ∫ ω, nodeGradEstimator G w ζ k i ω ∂μ =
      ∫ p, Function.uncurry G p ∂Measure.map (fun ω ↦ (w k ω, ζ k i ω)) μ :=
    (integral_map hmeas_i hG).symm
  have hj : ∫ ω, nodeGradEstimator G w ζ k j ω ∂μ =
      ∫ p, Function.uncurry G p ∂Measure.map (fun ω ↦ (w k ω, ζ k j ω)) μ := by
    refine (integral_map hmeas_j (f := Function.uncurry G) ?_).symm
    simpa only [hlaw] using hG
  rw [hi, hj, hlaw]

/-- Filtered stochastic process specification for BRSGD (Algorithm 1, Section 2.2) on a probability
space $(\Omega, \mathcal{F}, \mu)$ equipped with a filtration $(\mathcal{F}_k)_{k \in \mathbb{N}}$:
positive learning rates $\alpha_k > 0$, iterate update $w_{k+1} = w_k - \alpha_k A_k$,
$\mathcal{F}_k$-adaptedness of $w_k$, and square-integrability of $w_k$, the aggregated gradient
$A_k$, and the reference uncorrupted stochastic gradient $G_k = G(w_k)$. -/
structure IsAdaptedBrsgd (ℱ : Filtration ℕ m₀) (μ : Measure Ω)
    (α_seq : ℕ → ℝ) (w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop where
  /-- The learning rates satisfy $\alpha_k > 0$ for all $k \in \mathbb{N}$. -/
  step_pos : ∀ k : ℕ, 0 < α_seq k
  /-- The iterates satisfy the BRSGD update $w_{k+1} = w_k - \alpha_k A_k$. -/
  update_eq : ∀ k : ℕ, ∀ ω : Ω, w (k + 1) ω = w k ω - α_seq k • A k ω
  /-- The iterate sequence $\{w_k\}_{k \in \mathbb{N}}$ is strongly adapted to $(\mathcal{F}_k)$. -/
  adapted_w : StronglyAdapted ℱ w
  /-- Each iterate $w_k$ is integrable. -/
  integrable_w : ∀ k : ℕ, Integrable (w k) μ
  /-- Each iterate $w_k$ is square-integrable. -/
  integrable_sq_w : ∀ k : ℕ, Integrable (fun ω ↦ ‖w k ω‖ ^ 2) μ
  /-- Each aggregated gradient $A_k$ is integrable. -/
  integrable_A : ∀ k : ℕ, Integrable (A k) μ
  /-- Each aggregated gradient $A_k$ is square-integrable. -/
  integrable_sq_A : ∀ k : ℕ, Integrable (fun ω ↦ ‖A k ω‖ ^ 2) μ
  /-- Each reference stochastic gradient $G_k = G(w_k)$ is integrable. -/
  integrable_G : ∀ k : ℕ, Integrable (G k) μ
  /-- Each reference stochastic gradient $G_k = G(w_k)$ is square-integrable. -/
  integrable_sq_G : ∀ k : ℕ, Integrable (fun ω ↦ ‖G k ω‖ ^ 2) μ

namespace IsAdaptedBrsgd

variable {ℱ : Filtration ℕ m₀} {α_seq : ℕ → ℝ} {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

/-- Because $w_k$ is $\mathcal{F}_k$-strongly measurable and integrable, its conditional expectation
given $\mathcal{F}_k$ equals $w_k$ itself: $\mathbb{E}_k[w_k] = w_k$ (equation (2.5)). -/
theorem condExp_iterate_eq_self [IsProbabilityMeasure μ]
    (h : IsAdaptedBrsgd ℱ μ α_seq w A G) (k : ℕ) :
    μ[w k | ℱ k] = w k :=
  condExp_of_stronglyMeasurable (ℱ.le k) (h.adapted_w k) (h.integrable_w k)

/-- The difference $w_{k+1} - w_k$ equals $-\alpha_k A_k$ pointwise. -/
theorem sub_iterate_eq (h : IsAdaptedBrsgd ℱ μ α_seq w A G) (k : ℕ) (ω : Ω) :
    w (k + 1) ω - w k ω = -(α_seq k • A k ω) := by
  rw [h.update_eq k ω, sub_sub_cancel_left]

/-- Every iterate $w_k$ of an adapted BRSGD process agrees pointwise with the recursive Algorithm 1
definition `brsgdIterates (w 0) α_seq A k`. -/
theorem eq_brsgdIterates (h : IsAdaptedBrsgd ℱ μ α_seq w A G) (k : ℕ) (ω : Ω) :
    w k ω = brsgdIterates (w 0) α_seq A k ω := by
  induction k with
  | zero => rfl
  | succ k ih => rw [h.update_eq k ω, ih, brsgdIterates_succ]

/-- The norm of the iterate step satisfies $\|w_{k+1} - w_k\|^2 = \alpha_k^2 \|A_k\|^2$. -/
theorem norm_sub_iterate_sq (h : IsAdaptedBrsgd ℱ μ α_seq w A G) (k : ℕ) (ω : Ω) :
    ‖w (k + 1) ω - w k ω‖ ^ 2 = (α_seq k) ^ 2 * ‖A k ω‖ ^ 2 := by
  rw [h.sub_iterate_eq k ω, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The norm $\|w_k\|$ of each iterate is integrable. -/
theorem integrable_norm_w (h : IsAdaptedBrsgd ℱ μ α_seq w A G) (k : ℕ) :
    Integrable (fun ω ↦ ‖w k ω‖) μ :=
  (h.integrable_w k).norm

/-- The norm $\|A_k\|$ of each aggregated gradient is integrable. -/
theorem integrable_norm_A (h : IsAdaptedBrsgd ℱ μ α_seq w A G) (k : ℕ) :
    Integrable (fun ω ↦ ‖A k ω‖) μ :=
  (h.integrable_A k).norm

/-- The norm $\|G_k\|$ of each uncorrupted stochastic gradient is integrable. -/
theorem integrable_norm_G (h : IsAdaptedBrsgd ℱ μ α_seq w A G) (k : ℕ) :
    Integrable (fun ω ↦ ‖G k ω‖) μ :=
  (h.integrable_G k).norm

/-- Under $L$-smoothness of $F$, the gradient process $\nabla F(w_k)$ is $\mathcal{F}_k$-strongly
measurable at each step $k$. -/
theorem stronglyMeasurable_grad (h : IsAdaptedBrsgd ℱ μ α_seq w A G)
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hsmooth : HasLipschitzGrad L F (∇ F)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ ∇ F (w k ω)) :=
  hsmooth.continuous_grad.comp_stronglyMeasurable (h.adapted_w k)

/-- Under $L$-smoothness of $F$, the objective process $F(w_k)$ is $\mathcal{F}_k$-strongly
measurable at each step $k$. -/
theorem stronglyMeasurable_obj (h : IsAdaptedBrsgd ℱ μ α_seq w A G)
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hsmooth : HasLipschitzGrad L F (∇ F)) (k : ℕ) :
    StronglyMeasurable[ℱ k] (fun ω ↦ F (w k ω)) :=
  hsmooth.continuous.comp_stronglyMeasurable (h.adapted_w k)

/-- Under $L$-smoothness of $F$, $\|\nabla F(w_k)\|^2$ is integrable on a probability space. -/
theorem integrable_norm_grad_sq [IsProbabilityMeasure μ]
    (h : IsAdaptedBrsgd ℱ μ α_seq w A G)
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hsmooth : HasLipschitzGrad L F (∇ F)) (k : ℕ) :
    Integrable (fun ω ↦ ‖∇ F (w k ω)‖ ^ 2) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ‖∇ F (w k ω)‖ ^ 2) μ :=
    (((h.stronglyMeasurable_grad hsmooth k).mono (ℱ.le k)).norm.pow 2).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ (‖∇ F 0‖ + L * ‖w k ω‖) ^ 2) μ := by
    have heq : (fun ω ↦ (‖∇ F 0‖ + L * ‖w k ω‖) ^ 2) =
        fun ω ↦ ‖∇ F 0‖ ^ 2 + 2 * ‖∇ F 0‖ * L * ‖w k ω‖ + L ^ 2 * ‖w k ω‖ ^ 2 := by
      ext ω; ring
    rw [heq]
    exact ((integrable_const _).add ((h.integrable_norm_w k).const_mul _)).add
      ((h.integrable_sq_w k).const_mul _)
  refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have h1 : ‖∇ F (w k ω)‖ ≤ ‖∇ F 0‖ + L * ‖w k ω‖ := by
    have htri : ‖∇ F (w k ω)‖ ≤ ‖∇ F 0‖ + ‖∇ F (w k ω) - ∇ F 0‖ := norm_le_insert' _ _
    have hlip := hsmooth.lipschitz (w k ω) 0
    rw [sub_zero] at hlip
    linarith
  exact pow_le_pow_left₀ (norm_nonneg _) h1 2

/-- Under $L$-smoothness of $F$, $\nabla F(w_k)$ is integrable on a probability space. -/
theorem integrable_grad [IsProbabilityMeasure μ]
    (h : IsAdaptedBrsgd ℱ μ α_seq w A G)
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hsmooth : HasLipschitzGrad L F (∇ F)) (k : ℕ) :
    Integrable (fun ω ↦ ∇ F (w k ω)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ∇ F (w k ω)) μ :=
    ((h.stronglyMeasurable_grad hsmooth k).mono (ℱ.le k)).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ ‖∇ F 0‖ + L * ‖w k ω‖) μ :=
    (integrable_const _).add ((h.integrable_norm_w k).const_mul _)
  refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  have htri : ‖∇ F (w k ω)‖ ≤ ‖∇ F 0‖ + ‖∇ F (w k ω) - ∇ F 0‖ := norm_le_insert' _ _
  have hlip := hsmooth.lipschitz (w k ω) 0
  rw [sub_zero] at hlip
  linarith

/-- Under $L$-smoothness of $F$, $\|\nabla F(w_k)\|$ is integrable on a probability space. -/
theorem integrable_norm_grad [IsProbabilityMeasure μ]
    (h : IsAdaptedBrsgd ℱ μ α_seq w A G)
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hsmooth : HasLipschitzGrad L F (∇ F)) (k : ℕ) :
    Integrable (fun ω ↦ ‖∇ F (w k ω)‖) μ :=
  (h.integrable_grad hsmooth k).norm

/-- Under $L$-smoothness and lower-boundedness of $F$, the objective evaluation $F(w_k)$ is
integrable on a probability space. -/
theorem integrable_obj [IsProbabilityMeasure μ]
    (h : IsAdaptedBrsgd ℱ μ α_seq w A G)
    {L F_low : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hsmooth : HasLipschitzGrad L F (∇ F)) (hlow : ∀ x, F_low ≤ F x) (k : ℕ) :
    Integrable (fun ω ↦ F (w k ω)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ F (w k ω)) μ :=
    ((h.stronglyMeasurable_obj hsmooth k).mono (ℱ.le k)).aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ |F_low| + |F 0| + ‖∇ F 0‖ * ‖w k ω‖ + L / 2 * ‖w k ω‖ ^ 2) μ :=
    (((integrable_const _).add (integrable_const _)).add
      ((h.integrable_norm_w k).const_mul _)).add ((h.integrable_sq_w k).const_mul _)
  refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  have hlow_ω := hlow (w k ω)
  have hupp_ω := hsmooth.apply_le_add_inner_add_div_norm_sq 0 (w k ω)
  rw [sub_zero] at hupp_ω
  have hcs : ⟪∇ F 0, w k ω⟫ ≤ ‖∇ F 0‖ * ‖w k ω‖ := real_inner_le_norm _ _
  have h0 : 0 ≤ |F_low| := abs_nonneg F_low
  have h1 : -|F_low| ≤ F_low := neg_abs_le F_low
  have h2 : 0 ≤ |F 0| := abs_nonneg (F 0)
  have h3 : F 0 ≤ |F 0| := le_abs_self (F 0)
  have h4 : 0 ≤ ‖∇ F 0‖ * ‖w k ω‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have h5 : 0 ≤ L / 2 * ‖w k ω‖ ^ 2 := by have hL := hsmooth.nonneg; positivity
  constructor <;> linarith

private lemma integrable_inner_of_sq {X Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Integrable X μ) (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ)
    (hY : Integrable Y μ) (hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫) μ := by
  have hmeas : AEStronglyMeasurable (fun ω ↦ ⟪X ω, Y ω⟫) μ :=
    hX.aestronglyMeasurable.inner hY.aestronglyMeasurable
  have hdom : Integrable (fun ω ↦ 2⁻¹ * ‖X ω‖ ^ 2 + 2⁻¹ * ‖Y ω‖ ^ 2) μ :=
    (hX_sq.const_mul _).add (hY_sq.const_mul _)
  refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hcs : |⟪X ω, Y ω⟫| ≤ ‖X ω‖ * ‖Y ω‖ := abs_real_inner_le_norm _ _
  have hamgm := two_mul_le_add_sq ‖X ω‖ ‖Y ω‖
  linarith

/-- Under $L$-smoothness of $F$, the inner product $\langle \nabla F(w_k), A_k \rangle$ is
integrable on a probability space. -/
theorem integrable_inner_grad_A [IsProbabilityMeasure μ]
    (h : IsAdaptedBrsgd ℱ μ α_seq w A G)
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hsmooth : HasLipschitzGrad L F (∇ F)) (k : ℕ) :
    Integrable (fun ω ↦ ⟪∇ F (w k ω), A k ω⟫) μ :=
  integrable_inner_of_sq (h.integrable_grad hsmooth k) (h.integrable_norm_grad_sq hsmooth k)
    (h.integrable_A k) (h.integrable_sq_A k)

/-- Under $L$-smoothness of $F$, the inner product $\langle \nabla F(w_k), G_k \rangle$ is
integrable on a probability space. -/
theorem integrable_inner_grad_G [IsProbabilityMeasure μ]
    (h : IsAdaptedBrsgd ℱ μ α_seq w A G)
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hsmooth : HasLipschitzGrad L F (∇ F)) (k : ℕ) :
    Integrable (fun ω ↦ ⟪∇ F (w k ω), G k ω⟫) μ :=
  integrable_inner_of_sq (h.integrable_grad hsmooth k) (h.integrable_norm_grad_sq hsmooth k)
    (h.integrable_G k) (h.integrable_sq_G k)

private lemma abs_coord_le_norm (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |x.ofLp i| ≤ ‖x‖ := by
  have hsq : |x.ofLp i| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_abs, EuclideanSpace.norm_sq_eq]
    have hterm : (x.ofLp i) ^ 2 = ‖x.ofLp i‖ ^ 2 := by simp [Real.norm_eq_abs]
    rw [hterm]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x.ofLp j‖) (Finset.mem_univ i)
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x) (by linarith)

private lemma inner_eq_sum_coords (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v⟫ = ∑ i : Fin d, u.ofLp i * v.ofLp i := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change v.ofLp i * u.ofLp i = u.ofLp i * v.ofLp i
  ring

private lemma condExp_inner_of_stronglyMeasurable_left {k : ℕ}
    {X Y : Ω → EuclideanSpace ℝ (Fin d)}
    (hX_meas : StronglyMeasurable[ℱ k] X) (hX_sq : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ)
    (hY : Integrable Y μ) (hY_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) :
    μ[fun ω ↦ ⟪X ω, Y ω⟫ | ℱ k] =ᵐ[μ] fun ω ↦ ⟪X ω, μ[Y | ℱ k] ω⟫ := by
  have hsum_eq : (fun ω ↦ ⟪X ω, Y ω⟫) =
      ∑ i : Fin d, fun ω ↦ (X ω).ofLp i * (Y ω).ofLp i := by
    ext ω; rw [inner_eq_sum_coords, Finset.sum_apply]
  rw [hsum_eq]
  let projCLM : Fin d → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
    fun i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
  have hcoord_X : ∀ i : Fin d, StronglyMeasurable[ℱ k] (fun ω ↦ (X ω).ofLp i) :=
    fun i ↦ (projCLM i).continuous.comp_stronglyMeasurable hX_meas
  have hcoord_Y : ∀ i : Fin d, Integrable (fun ω ↦ (Y ω).ofLp i) μ :=
    fun i ↦ (projCLM i).integrable_comp hY
  have hcoord_mul : ∀ i : Fin d, Integrable (fun ω ↦ (X ω).ofLp i * (Y ω).ofLp i) μ := by
    intro i
    have hmeas : AEStronglyMeasurable (fun ω ↦ (X ω).ofLp i * (Y ω).ofLp i) μ :=
      ((hcoord_X i).mono (ℱ.le k)).aestronglyMeasurable.mul (hcoord_Y i).aestronglyMeasurable
    have hdom : Integrable (fun ω ↦ 2⁻¹ * ‖X ω‖ ^ 2 + 2⁻¹ * ‖Y ω‖ ^ 2) μ :=
      (hX_sq.const_mul _).add (hY_sq.const_mul _)
    refine hdom.mono' hmeas (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hmul : |(X ω).ofLp i| * |(Y ω).ofLp i| ≤ ‖X ω‖ * ‖Y ω‖ :=
      mul_le_mul (abs_coord_le_norm (X ω) i) (abs_coord_le_norm (Y ω) i)
        (abs_nonneg _) (norm_nonneg _)
    have hamgm := two_mul_le_add_sq ‖X ω‖ ‖Y ω‖
    linarith
  have hsum_ce := condExp_finsetSum (μ := μ) (m := ℱ k) (s := Finset.univ)
    (fun i _ ↦ hcoord_mul i)
  have hterm_ce : ∀ i : Fin d,
      μ[fun ω ↦ (X ω).ofLp i * (Y ω).ofLp i | ℱ k] =ᵐ[μ]
        fun ω ↦ (X ω).ofLp i * (μ[Y | ℱ k] ω).ofLp i := by
    intro i
    have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ k) (μ := μ)
      (hcoord_X i) (hcoord_mul i) (hcoord_Y i)
    have hclm := ContinuousLinearMap.comp_condExp_comm (m := ℱ k) (μ := μ) hY (projCLM i)
    filter_upwards [hpull, hclm] with ω hω1 hω2
    have hω1' : μ[fun ω' ↦ (X ω').ofLp i * (Y ω').ofLp i | ℱ k] ω =
        (X ω).ofLp i * μ[fun ω' ↦ (Y ω').ofLp i | ℱ k] ω := hω1
    have hω2' : (μ[Y | ℱ k] ω).ofLp i = μ[fun ω' ↦ (Y ω').ofLp i | ℱ k] ω := hω2
    rw [hω1', ← hω2']
  have hterms_ae : (∑ i : Fin d, μ[fun ω ↦ (X ω).ofLp i * (Y ω).ofLp i | ℱ k]) =ᵐ[μ]
      fun ω ↦ ∑ i : Fin d, (X ω).ofLp i * (μ[Y | ℱ k] ω).ofLp i := by
    filter_upwards [eventually_all.2 hterm_ce] with ω hω; simp [hω]
  filter_upwards [hsum_ce, hterms_ae] with ω hω1 hω2
  exact (hω1.trans hω2).trans (inner_eq_sum_coords _ _).symm

/-- Pull-out property for the conditional expectation of the inner product with $A_k$:
$\mathbb{E}_k[\langle \nabla F(w_k), A_k \rangle] =
\langle \nabla F(w_k), \mathbb{E}_k[A_k] \rangle$ almost everywhere. -/
theorem condExp_inner_grad_A [IsProbabilityMeasure μ]
    (h : IsAdaptedBrsgd ℱ μ α_seq w A G)
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hsmooth : HasLipschitzGrad L F (∇ F)) (k : ℕ) :
    μ[fun ω ↦ ⟪∇ F (w k ω), A k ω⟫ | ℱ k] =ᵐ[μ]
      fun ω ↦ ⟪∇ F (w k ω), μ[A k | ℱ k] ω⟫ :=
  condExp_inner_of_stronglyMeasurable_left (h.stronglyMeasurable_grad hsmooth k)
    (h.integrable_norm_grad_sq hsmooth k) (h.integrable_A k) (h.integrable_sq_A k)

/-- Pull-out property for the conditional expectation of the inner product with $G_k$:
$\mathbb{E}_k[\langle \nabla F(w_k), G_k \rangle] =
\langle \nabla F(w_k), \mathbb{E}_k[G_k] \rangle$ almost everywhere. -/
theorem condExp_inner_grad_G [IsProbabilityMeasure μ]
    (h : IsAdaptedBrsgd ℱ μ α_seq w A G)
    {L : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ} (hsmooth : HasLipschitzGrad L F (∇ F)) (k : ℕ) :
    μ[fun ω ↦ ⟪∇ F (w k ω), G k ω⟫ | ℱ k] =ᵐ[μ]
      fun ω ↦ ⟪∇ F (w k ω), μ[G k | ℱ k] ω⟫ :=
  condExp_inner_of_stronglyMeasurable_left (h.stronglyMeasurable_grad hsmooth k)
    (h.integrable_norm_grad_sq hsmooth k) (h.integrable_G k) (h.integrable_sq_G k)

end IsAdaptedBrsgd

end BrsgdAlgorithm

/-! ### Assumption 2.2 & Remark 2.3: $\alpha$-Byzantine resilience and conditional Jensen -/

section ByzantineResilience

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω} {d m : ℕ}

/-- **Assumption 2.2 ($\alpha$-Byzantine Resilience)** (`\label{ass_resilient_agg}`, lines 252–259):
for $\alpha \in [0, \pi / 2)$, the aggregated gradient process $A_k$ and reference uncorrupted
stochastic gradient $G_k = G(w_k)$ satisfy for all $k \in \mathbb{N}$:
1. $\langle \mathbb{E}_k[A_k], \nabla F(w_k) \rangle \ge (1 - \sin(\alpha)) \|\nabla F(w_k)\|^2$
   almost everywhere, and
2. for $r = 2, 3, 4$, $\mathbb{E}_k[\|A_k\|^r]$ is bounded above by a linear combination of products
   $\prod_{j} \mathbb{E}_k[\|G(w_k)\|^{r_j}]$ with $\sum_j r_j = r$; specifically, for $r = 2$
   there exist constants $C_1, C_2 > 0$ such that
   $\mathbb{E}_k[\|A_k\|^2] \le C_1 \mathbb{E}_k[\|G(w_k)\|^2] + C_2 (\mathbb{E}_k[\|G(w_k)\|])^2$
   (equation (2.7)), together with the integer-partition moment bounds for $r = 3, 4$. -/
structure IsAlphaByzantineResilient (ℱ : Filtration ℕ m₀) (μ : Measure Ω)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (α C₁ C₂ : ℝ) : Prop where
  /-- The resilience angle satisfies $0 \le \alpha$. -/
  alpha_nonneg : 0 ≤ α
  /-- The resilience angle satisfies $\alpha < \pi / 2$. -/
  alpha_lt_pi_div_two : α < Real.pi / 2
  /-- The first $r = 2$ partition coefficient satisfies $C_1 > 0$ (equation (2.7)). -/
  c1_pos : 0 < C₁
  /-- The second $r = 2$ partition coefficient satisfies $C_2 > 0$ (equation (2.7)). -/
  c2_pos : 0 < C₂
  /-- Assumption 2.2(1):
  $\langle \mathbb{E}_k[A_k], \nabla F(w_k) \rangle \ge (1 - \sin(\alpha)) \|\nabla F(w_k)\|^2$
  almost everywhere. -/
  inner_condExp_ge : ∀ k : ℕ, ∀ᵐ ω ∂μ,
    (1 - Real.sin α) * ‖∇ F (w k ω)‖ ^ 2 ≤ ⟪μ[A k | ℱ k] ω, ∇ F (w k ω)⟫
  /-- Assumption 2.2(2) for $r = 2$ (equation (2.7)):
  $\mathbb{E}_k[\|A_k\|^2] \le C_1 \mathbb{E}_k[\|G(w_k)\|^2] + C_2 (\mathbb{E}_k[\|G(w_k)\|])^2$
  almost everywhere. -/
  condExp_norm_sq_le : ∀ k : ℕ, ∀ᵐ ω ∂μ,
    μ[fun ω' ↦ ‖A k ω'‖ ^ 2 | ℱ k] ω ≤
      C₁ * μ[fun ω' ↦ ‖G k ω'‖ ^ 2 | ℱ k] ω +
        C₂ * (μ[fun ω' ↦ ‖G k ω'‖ | ℱ k] ω) ^ 2
  /-- Assumption 2.2(2) for $r = 3$: $\mathbb{E}_k[\|A_k\|^3]$ is bounded by a linear combination
  of the partition products for $3 = 3, 2 + 1, 1 + 1 + 1$. -/
  condExp_norm_cube_le : ∃ c₃₁ c₃₂ c₃₃ : ℝ, ∀ k : ℕ, ∀ᵐ ω ∂μ,
    μ[fun ω' ↦ ‖A k ω'‖ ^ 3 | ℱ k] ω ≤
      c₃₁ * μ[fun ω' ↦ ‖G k ω'‖ ^ 3 | ℱ k] ω +
        c₃₂ * (μ[fun ω' ↦ ‖G k ω'‖ ^ 2 | ℱ k] ω * μ[fun ω' ↦ ‖G k ω'‖ | ℱ k] ω) +
        c₃₃ * (μ[fun ω' ↦ ‖G k ω'‖ | ℱ k] ω) ^ 3
  /-- Assumption 2.2(2) for $r = 4$: $\mathbb{E}_k[\|A_k\|^4]$ is bounded by a linear combination
  of the partition products for $4 = 4, 3 + 1, 2 + 2, 2 + 1 + 1, 1 + 1 + 1 + 1$. -/
  condExp_norm_fourth_le : ∃ c₄₁ c₄₂ c₄₃ c₄₄ c₄₅ : ℝ, ∀ k : ℕ, ∀ᵐ ω ∂μ,
    μ[fun ω' ↦ ‖A k ω'‖ ^ 4 | ℱ k] ω ≤
      c₄₁ * μ[fun ω' ↦ ‖G k ω'‖ ^ 4 | ℱ k] ω +
        c₄₂ * (μ[fun ω' ↦ ‖G k ω'‖ ^ 3 | ℱ k] ω * μ[fun ω' ↦ ‖G k ω'‖ | ℱ k] ω) +
        c₄₃ * (μ[fun ω' ↦ ‖G k ω'‖ ^ 2 | ℱ k] ω) ^ 2 +
        c₄₄ * (μ[fun ω' ↦ ‖G k ω'‖ ^ 2 | ℱ k] ω * (μ[fun ω' ↦ ‖G k ω'‖ | ℱ k] ω) ^ 2) +
        c₄₅ * (μ[fun ω' ↦ ‖G k ω'‖ | ℱ k] ω) ^ 4

/-- **Remark 2.3 Weaker $\alpha$-Byzantine Resilience** (`\label{eq_resilient_agg_weaker}`,
equation (2.6), lines 261–274): for $\alpha \in [0, \pi / 2)$ and constant $E > 0$,
$\langle \mathbb{E}_k[A_k], \nabla F(w_k) \rangle \ge (1 - \sin(\alpha)) \|\nabla F(w_k)\|^2$ and
$\mathbb{E}_k[\|A_k\|^2] \le E \, \mathbb{E}_k[\|G(w_k)\|^2]$ for all $k \in \mathbb{N}$. -/
structure IsWeakByzantineResilient (ℱ : Filtration ℕ m₀) (μ : Measure Ω)
    (F : EuclideanSpace ℝ (Fin d) → ℝ)
    (w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (α E : ℝ) : Prop where
  /-- The resilience angle satisfies $0 \le \alpha$. -/
  alpha_nonneg : 0 ≤ α
  /-- The resilience angle satisfies $\alpha < \pi / 2$. -/
  alpha_lt_pi_div_two : α < Real.pi / 2
  /-- The second-moment multiplier satisfies $E > 0$. -/
  e_pos : 0 < E
  /-- Assumption 2.2(1):
  $\langle \mathbb{E}_k[A_k], \nabla F(w_k) \rangle \ge (1 - \sin(\alpha)) \|\nabla F(w_k)\|^2$
  almost everywhere. -/
  inner_condExp_ge : ∀ k : ℕ, ∀ᵐ ω ∂μ,
    (1 - Real.sin α) * ‖∇ F (w k ω)‖ ^ 2 ≤ ⟪μ[A k | ℱ k] ω, ∇ F (w k ω)⟫
  /-- Equation (2.6) (`\label{eq_resilient_agg_weaker}`):
  $\mathbb{E}_k[\|A_k\|^2] \le E \, \mathbb{E}_k[\|G(w_k)\|^2]$ a.e. -/
  condExp_norm_sq_le : ∀ k : ℕ, ∀ᵐ ω ∂μ,
    μ[fun ω' ↦ ‖A k ω'‖ ^ 2 | ℱ k] ω ≤ E * μ[fun ω' ↦ ‖G k ω'‖ ^ 2 | ℱ k] ω

/-- Positivity of $1 - \sin(\alpha)$ for $\alpha \in [0, \pi / 2)$. -/
theorem one_sub_sin_pos {α : ℝ} (hα0 : 0 ≤ α) (hα : α < Real.pi / 2) :
    0 < 1 - Real.sin α := by
  have hpi : 0 ≤ Real.pi / 2 := by positivity
  have hlow : -(Real.pi / 2) ≤ α := by linarith
  have hlt : Real.sin α < 1 := by
    simpa [Real.sin_pi_div_two] using
      Real.sin_lt_sin_of_lt_of_le_pi_div_two hlow (le_refl (Real.pi / 2)) hα
  linarith

/-- Blanchard et al. (2017) ball resilience condition $\|u - g\| \le \sin(\alpha) \|g\|$ for
$\alpha \in [0, \pi / 2)$ implies both the inner-product lower bound of Assumption 2.2(1)
($(1 - \sin(\alpha)) \|g\|^2 \le \langle u, g \rangle$) and the cone angle bound
$\cos(\alpha) \|u\| \|g\| \le \langle u, g \rangle$ (i.e. $\angle(u, g) \le \alpha$). -/
theorem inner_and_angle_of_norm_sub_le_sin_mul {α : ℝ}
    {u g : EuclideanSpace ℝ (Fin d)}
    (hball : ‖u - g‖ ≤ Real.sin α * ‖g‖) :
    (1 - Real.sin α) * ‖g‖ ^ 2 ≤ ⟪u, g⟫ ∧ Real.cos α * (‖u‖ * ‖g‖) ≤ ⟪u, g⟫ := by
  constructor
  · have hcs : ⟪g - u, g⟫ ≤ ‖g - u‖ * ‖g‖ := real_inner_le_norm _ _
    have hnorm : ‖g - u‖ ≤ Real.sin α * ‖g‖ := by rwa [norm_sub_rev]
    have h1 : ⟪g, g⟫ - ⟪u, g⟫ ≤ (Real.sin α * ‖g‖) * ‖g‖ := by
      have hsub : ⟪g - u, g⟫ = ⟪g, g⟫ - ⟪u, g⟫ := inner_sub_left g u g
      nlinarith [norm_nonneg g]
    rw [real_inner_self_eq_norm_sq] at h1
    nlinarith
  · have hsq : ‖u - g‖ ^ 2 ≤ (Real.sin α * ‖g‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hball 2
    rw [norm_sub_sq_real] at hsq
    have hpyth : (Real.sin α) ^ 2 + (Real.cos α) ^ 2 = 1 := Real.sin_sq_add_cos_sq α
    have hamgm : 0 ≤ (‖u‖ - Real.cos α * ‖g‖) ^ 2 := sq_nonneg _
    nlinarith [sq_nonneg ‖g‖]

/-- Conditional Jensen's inequality for the norm square on a sub-$\sigma$-algebra $m \le m_0$:
$(\mathbb{E}[\|X\| \mid m])^2 \le \mathbb{E}[\|X\|^2 \mid m]$ almost everywhere (Remark 2.3,
line 272). -/
theorem sq_condExp_norm_le_condExp_norm_sq [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : Integrable X μ) (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) :
    ∀ᵐ ω ∂μ, (μ[fun ω' ↦ ‖X ω'‖ | m] ω) ^ 2 ≤ μ[fun ω' ↦ ‖X ω'‖ ^ 2 | m] ω := by
  have hcvx : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) :=
    Even.convexOn_pow (by decide : Even 2)
  have hcont : Continuous (fun t : ℝ ↦ t ^ 2) := continuous_pow 2
  have hj := ConvexOn.map_condExp_le_univ (μ := μ) hm hcvx hcont.lowerSemicontinuous
    hX.norm hX2
  filter_upwards [hj] with ω hω
  exact hω

/-- **Remark 2.3 Partition Reduction** (equation (2.7), lines 268–272): if
$\mathbb{E}_k[\|A_k\|^2] \le C_1 \mathbb{E}_k[\|G(w_k)\|^2] + C_2 (\mathbb{E}_k[\|G(w_k)\|])^2$
with $C_2 \ge 0$, then conditional Jensen's inequality yields
$\mathbb{E}_k[\|A_k\|^2] \le (C_1 + C_2) \mathbb{E}_k[\|G(w_k)\|^2]$ almost everywhere. -/
theorem condExp_norm_sq_le_add_mul_of_partition_bound [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {A_k G_k : Ω → EuclideanSpace ℝ (Fin d)} {C₁ C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hG : Integrable G_k μ) (hG2 : Integrable (fun ω ↦ ‖G_k ω‖ ^ 2) μ)
    (hpart : ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ ‖A_k ω'‖ ^ 2 | m] ω ≤
        C₁ * μ[fun ω' ↦ ‖G_k ω'‖ ^ 2 | m] ω + C₂ * (μ[fun ω' ↦ ‖G_k ω'‖ | m] ω) ^ 2) :
    ∀ᵐ ω ∂μ,
      μ[fun ω' ↦ ‖A_k ω'‖ ^ 2 | m] ω ≤
        (C₁ + C₂) * μ[fun ω' ↦ ‖G_k ω'‖ ^ 2 | m] ω := by
  filter_upwards [hpart, sq_condExp_norm_le_condExp_norm_sq hm hG hG2] with ω hω hjω
  have hmul : C₂ * (μ[fun ω' ↦ ‖G_k ω'‖ | m] ω) ^ 2 ≤
      C₂ * μ[fun ω' ↦ ‖G_k ω'‖ ^ 2 | m] ω :=
    mul_le_mul_of_nonneg_left hjω hC₂
  linarith

/-- **Remark 2.3 Bridge** (lines 261–274): Assumption 2.2 (`IsAlphaByzantineResilient`) with
constants $C_1, C_2 > 0$ implies the weaker second-moment condition `IsWeakByzantineResilient`
(equation (2.6)) with constant $E = C_1 + C_2 > 0$. -/
theorem IsAlphaByzantineResilient.toIsWeakByzantineResilient [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ m₀} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    {w A G : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {α C₁ C₂ : ℝ}
    (h : IsAlphaByzantineResilient ℱ μ F w A G α C₁ C₂)
    (hG : ∀ k, Integrable (G k) μ)
    (hG2 : ∀ k, Integrable (fun ω ↦ ‖G k ω‖ ^ 2) μ) :
    IsWeakByzantineResilient ℱ μ F w A G α (C₁ + C₂) where
  alpha_nonneg := h.alpha_nonneg
  alpha_lt_pi_div_two := h.alpha_lt_pi_div_two
  e_pos := add_pos h.c1_pos h.c2_pos
  inner_condExp_ge := h.inner_condExp_ge
  condExp_norm_sq_le k :=
    condExp_norm_sq_le_add_mul_of_partition_bound (ℱ.le k) h.c2_pos.le
      (hG k) (hG2 k) (h.condExp_norm_sq_le k)

/-- Arithmetic mean aggregation function
$\mathrm{Agg}(g_1, \dots, g_m) = \frac{1}{m} \sum_{i=1}^m g_i$ across $m$ nodes. -/
def meanAggregator (g : Fin m → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, g i

/-- Defining formula for `meanAggregator`. -/
theorem meanAggregator_def (g : Fin m → EuclideanSpace ℝ (Fin d)) :
    meanAggregator g = (m : ℝ)⁻¹ • ∑ i : Fin m, g i := rfl

@[simp]
theorem meanAggregator_const (hm : 0 < m) (v : EuclideanSpace ℝ (Fin d)) :
    meanAggregator (fun _ : Fin m ↦ v) = v := by
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  rw [meanAggregator, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, inv_mul_cancel₀ hm_ne, one_smul]

/-- Sum-of-distances objective $\sum_{i=1}^m \|g - (\tilde{g}_i)_k\|$ defining the geometric median
aggregation rule (equation (2.8), line 282). -/
def geometricMedianLoss (g_tilde : Fin m → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin m, ‖g - g_tilde i‖

/-- Defining formula for `geometricMedianLoss` (equation (2.8)). -/
theorem geometricMedianLoss_def (g_tilde : Fin m → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) :
    geometricMedianLoss g_tilde g = ∑ i : Fin m, ‖g - g_tilde i‖ := rfl

/-- The geometric median objective $\sum_{i=1}^m \|g - (\tilde{g}_i)_k\|$ is globally nonnegative
on $\mathbb{R}^d$. -/
theorem geometricMedianLoss_nonneg (g_tilde : Fin m → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) :
    0 ≤ geometricMedianLoss g_tilde g :=
  Finset.sum_nonneg fun i _ ↦ norm_nonneg (g - g_tilde i)

/-- The geometric median objective $\sum_{i=1}^m \|g - (\tilde{g}_i)_k\|$ is convex on
$\mathbb{R}^d$. -/
theorem convexOn_geometricMedianLoss (g_tilde : Fin m → EuclideanSpace ℝ (Fin d)) :
    ConvexOn ℝ Set.univ (geometricMedianLoss g_tilde) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [geometricMedianLoss, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hsub : a • x + b • y - g_tilde i = a • (x - g_tilde i) + b • (y - g_tilde i) := by
    rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
  rw [hsub]
  calc
    ‖a • (x - g_tilde i) + b • (y - g_tilde i)‖
        ≤ ‖a • (x - g_tilde i)‖ + ‖b • (y - g_tilde i)‖ := norm_add_le _ _
    _ = a * ‖x - g_tilde i‖ + b * ‖y - g_tilde i‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]

end ByzantineResilience

end Papers.arxiv_2208_11879


