module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Baiwei Guo, Yuning Jiang, Maryam Kamgarpour, and Giancarlo Ferrari-Trecate, "Safe Zeroth-Order
Convex Optimization Using Quadratic Local Approximations", arXiv:2211.02645,
https://arxiv.org/abs/2211.02645. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2211_02645.Algorithm

import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Global Optimality of Accumulation Points and Subproblem Approximate KKT (`arXiv:2211.02645`)

Nonemptiness of the active constraint set at non-stationary accumulation points, feasible strict
descent directions and interior quadratic safe-set steps, global optimality of every accumulation
point of SZO-QQ under active-gradient nonvanishing, objective convergence to the constrained
minimum, quantitative approximate-KKT guarantees for terminated subproblem KKT pairs, and a
complete two-dimensional nonlinear convex QCQP convergence and termination witness from Baiwei Guo,
Yuning Jiang, Maryam Kamgarpour, and Giancarlo Ferrari-Trecate, *Safe Zeroth-Order Convex
Optimization Using Quadratic Local Approximations* (`main.tex`,
Section IV and Appendices B–D).

## Main declarations

* `Papers.arxiv_2211_02645.eventually_closedBall_subset_szoIterSafeSet_of_isStrictlyFeasible`,
  `Papers.arxiv_2211_02645.exists_descent_mem_closedBall_of_gradient_ne_zero`,
  `Papers.arxiv_2211_02645.nonempty_szoActiveSet_of_mapClusterPt`,
  `Papers.arxiv_2211_02645.nonempty_szoActiveSet_of_mapClusterPt_succ`:
  uniform ball inclusion into $\mathcal{S}(x_{\varphi(j)})$ around strictly feasible limits,
  proximal descent inside small closed balls, and nonemptiness of the active constraint set
  $\mathcal{A}(x_c)$ at any accumulation point $x_c$ with $\nabla f_0(x_c) \ne 0$.
* `Papers.arxiv_2211_02645.exists_feasible_strict_descent_direction`,
  `Papers.arxiv_2211_02645.exists_segment_step_subproblem_lt`,
  `Papers.arxiv_2211_02645.exists_segment_step_eventually_mem_szoIterSafeSet`,
  `Papers.arxiv_2211_02645.szo_more_optimal_point_properties`:
  existence of a strictly descending feasible direction $x_s \in \Omega$ with
  $\langle \nabla f_i(x_c), x_s - x_c \rangle < 0$ for all $i \in \mathcal{A}(x_c)$, proximal
  subproblem strict decrease along the segment $x(t) = x_c + t(x_s - x_c)$ for $0 < t < \bar{t}$,
  and eventual inclusion $x(t_p) \in \mathcal{S}(x_{k_p})$ along arbitrarily late iterates.
* `Papers.arxiv_2211_02645.isMinOn_of_mapClusterPt_of_hasNonzeroActiveGradients`,
  `Papers.arxiv_2211_02645.isMinOn_of_mapClusterPt`,
  `Papers.arxiv_2211_02645.isMinOn_of_mapClusterPt_succ`,
  `Papers.arxiv_2211_02645.tendsto_obj_szoSeq_sInf`,
  `Papers.arxiv_2211_02645.isMinOn_of_mapClusterPt_of_convex`,
  `Papers.arxiv_2211_02645.tendsto_obj_szoSeq_sInf_of_convex`:
  global optimality of every accumulation point of SZO-QQ under active-gradient nonvanishing (and
  automatically under global convexity of all constraints via Slater's condition) and convergence of
  $\{f_0(x_k)\}$ to $\inf_{x \in \Omega} f_0(x)$.
* `Papers.arxiv_2211_02645.isApproxKKTPoint_of_subproblem_isSzoKKTPoint`,
  `Papers.arxiv_2211_02645.isApproxKKTPoint_szoOutput_of_subproblem_isSzoKKTPoint`:
  explicit $\eta$-approximate KKT bound for any exact KKT pair $(x_{k+1}, \lambda)$ of the
  step-$k$ QCQP subproblem when $\|x_{k+1} - x_k\| \le \xi$, and specialization to the terminated
  output $\tilde{x} = \mathrm{szoOutput}$ at stopping index $K = \mathrm{szoStoppingIter}$.

## Source correspondence

From `main.tex`:

*  (Appendix B, lines 437–486):
  `Papers.arxiv_2211_02645.eventually_closedBall_subset_szoIterSafeSet_of_isStrictlyFeasible`,
  `Papers.arxiv_2211_02645.exists_descent_mem_closedBall_of_gradient_ne_zero`,
  `Papers.arxiv_2211_02645.nonempty_szoActiveSet_of_mapClusterPt`,
  `Papers.arxiv_2211_02645.nonempty_szoActiveSet_of_mapClusterPt_succ`.
*  (Appendix C, lines 489–531):
  `Papers.arxiv_2211_02645.exists_feasible_strict_descent_direction`,
  `Papers.arxiv_2211_02645.exists_segment_step_subproblem_lt`,
  `Papers.arxiv_2211_02645.exists_segment_step_eventually_mem_szoIterSafeSet`,
  `Papers.arxiv_2211_02645.szo_more_optimal_point_properties`.
*  (Section IV-A, lines 317–320, and Appendix D
  , lines 532–565):
  `Papers.arxiv_2211_02645.isMinOn_of_mapClusterPt_of_hasNonzeroActiveGradients`,
  `Papers.arxiv_2211_02645.isMinOn_of_mapClusterPt`,
  `Papers.arxiv_2211_02645.isMinOn_of_mapClusterPt_succ`,
  `Papers.arxiv_2211_02645.tendsto_obj_szoSeq_sInf`,
  `Papers.arxiv_2211_02645.isMinOn_of_mapClusterPt_of_convex`,
  `Papers.arxiv_2211_02645.tendsto_obj_szoSeq_sInf_of_convex`.
* Section IV-B approximate-KKT motivation (lines 346–348):
  `Papers.arxiv_2211_02645.isApproxKKTPoint_of_subproblem_isSzoKKTPoint`,
  `Papers.arxiv_2211_02645.isApproxKKTPoint_szoOutput_of_subproblem_isSzoKKTPoint`.

## Formalization Notes

* **Appendix C Taylor remainder limit (, line 508)**:
  writes $\lim_{t \to \infty} g(t) / t = 0$ for the first-order Taylor remainder along
  $x(t) = x_c + t(x''_s - x_c)$ as $t \to 0^+$ (line 509 also swaps the coefficients $t$ and
  $1 - t$ in $t x_c + (1 - t) x''_s$).
  `Papers.arxiv_2211_02645.exists_feasible_strict_descent_direction` differentiates
  $t \mapsto f_i(x_c + t(x''_s - x_c))$ directly at $t = 0^+$.
* **Appendix C inner-product dot (, line 528)**:
  omits the transpose on $\nabla f_i(x_c)(x_s - x_c)$ in $-\nabla f_i(x_c)^\top(x_s - x_c) > 0$.
* **Appendix D proof typo (, line 551)**:
  writes $f_0(x') + \mu \|x(t_p) - x_c\|^2$ in place of $f_0(x(t_p)) + \mu \|x(t_p) - x_c\|^2$
  for $x' = x(t_p)$.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology Optimization
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2211_02645

/-! ### 1. Subsequence extraction and nonemptiness of the active set at cluster points -/

section ActiveSetNonempty

private lemma exists_strictMono_tendsto_of_mapClusterPt {X : Type*} [PseudoMetricSpace X]
    {u : ℕ → X} {x_c : X} (hx_c : MapClusterPt x_c atTop u) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (fun j ↦ u (φ j)) atTop (𝓝 x_c) := by
  have hstep : ∀ (N : ℕ) (r : ℝ), 0 < r → ∃ k ≥ N, dist (u k) x_c < r := fun N r hr ↦ by
    have hfreq : ∃ᶠ k in atTop, u k ∈ Metric.ball x_c r :=
      hx_c.frequently (Metric.ball_mem_nhds x_c hr)
    obtain ⟨k, hkN, hkb⟩ := Filter.frequently_atTop.mp hfreq N
    exact ⟨k, hkN, Metric.mem_ball.mp hkb⟩
  let φ : ℕ → ℕ := Nat.rec
    (Classical.choose (hstep 0 1 one_pos))
    (fun j prev ↦ Classical.choose (hstep (prev + 1) (1 / ((j : ℝ) + 2)) (by positivity)))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun j ↦ by
    have hspec := Classical.choose_spec
      (hstep (φ j + 1) (1 / ((j : ℝ) + 2)) (by positivity))
    exact Nat.lt_of_succ_le hspec.1
  have hφ_dist : ∀ j : ℕ, dist (u (φ j)) x_c < 1 / ((j : ℝ) + 1) := by
    intro j
    cases j with
    | zero =>
      simpa [φ] using (Classical.choose_spec (hstep 0 1 one_pos)).2
    | succ j =>
      have hspec := Classical.choose_spec
        (hstep (φ j + 1) (1 / ((j : ℝ) + 2)) (by positivity))
      convert hspec.2 using 2
      push_cast
      ring
  refine ⟨φ, hφ_strict, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ (hφ_dist j).le) ?_
  have h1 : Tendsto (fun j : ℕ ↦ (j : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h1

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have htri : ‖u + v‖ ≤ ‖u‖ + ‖v‖ := norm_add_le u v
  have hsq : ‖u + v‖ ^ 2 ≤ (‖u‖ + ‖v‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖u‖ - ‖v‖)]

variable {d m : ℕ} [NeZero d] [NeZero m]
  {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ}

/-- If $x_c$ is strictly feasible ($f_i(x_c) < 0$ for all $i$) and $u(\varphi(j)) \to x_c$ along a
sequence of strictly feasible points with $\varphi(j) \to \infty$, then there exists a uniform
radius $r_c > 0$ such that $\mathcal{B}_{r_c}(x_c) \subseteq \mathcal{S}(u(\varphi(j)))$ for all
sufficiently large $j$. -/
theorem eventually_closedBall_subset_szoIterSafeSet_of_isStrictlyFeasible
    {x₀ : EuclideanSpace ℝ (Fin d)}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i)
    {φ : ℕ → ℕ} {u : ℕ → EuclideanSpace ℝ (Fin d)} {x_c : EuclideanSpace ℝ (Fin d)}
    (hφ : Tendsto φ atTop atTop) (hu_sf : ∀ k, IsStrictlyFeasible f (u k))
    (hu_lim : Tendsto (fun j ↦ u (φ j)) atTop (𝓝 x_c))
    (hx_c_sf : IsStrictlyFeasible f x_c) :
    ∃ r_c > 0, ∀ᶠ j in atTop,
      Metric.closedBall x_c r_c ⊆ szoIterSafeSet L M f (φ j) (u (φ j)) := by
  have hL_nn : 0 ≤ maxLipConst L := h.maxLipConst_nonneg
  have hM_pos : ∀ i, 0 < M i := fun i ↦ (h.infSmoothConstOn_le hx₀ i).1.trans_lt (hM i)
  have hMmax_pos : 0 < maxSmoothConst M := (hM_pos 0).trans_le (le_maxSmoothConst M 0)
  let C : ℝ := maxLipConst L + 1 + 4 * maxSmoothConst M
  have hC_pos : 0 < C := by positivity
  let r_i : Fin m → ℝ := fun i ↦ min 1 ((-f i x_c) / (8 * C))
  have hr_i_pos : ∀ i, 0 < r_i i := fun i ↦
    lt_min one_pos (div_pos (neg_pos.mpr (isStrictlyFeasible_iff.mp hx_c_sf i)) (by positivity))
  let r_c : ℝ := Finset.univ.inf' Finset.univ_nonempty r_i
  have hr_c_pos : 0 < r_c :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hr_i_pos i
  refine ⟨r_c, hr_c_pos, ?_⟩
  have hr_c_quad : ∀ i : Fin m,
      (maxLipConst L + 1) * r_c + 4 * maxSmoothConst M * r_c ^ 2 < -f i x_c / 4 := by
    intro i
    have hle_ri : r_c ≤ r_i i := Finset.inf'_le r_i (Finset.mem_univ i)
    have hr1 : r_c ≤ 1 := hle_ri.trans (min_le_left _ _)
    have hr2 : r_c ≤ (-f i x_c) / (8 * C) := hle_ri.trans (min_le_right _ _)
    have hsq : r_c ^ 2 ≤ r_c := by nlinarith [hr_c_pos]
    have hmul : C * r_c ≤ (-f i x_c) / 8 := by
      have := mul_le_mul_of_nonneg_left hr2 hC_pos.le
      calc
        C * r_c ≤ C * ((-f i x_c) / (8 * C)) := this
        _ = (-f i x_c) / 8 := by field_simp [hC_pos.ne']
    have hneg_pos : 0 < -f i x_c := neg_pos.mpr (isStrictlyFeasible_iff.mp hx_c_sf i)
    dsimp only [C] at hmul
    nlinarith [hL_nn, hMmax_pos]
  have hev_i : ∀ i : Fin m, ∀ᶠ j in atTop,
      ∀ x'_c ∈ Metric.closedBall x_c r_c,
        szoQuadApprox (szoIterStep f (maxLipConst L) (φ j) (u (φ j)))
          (M i) (f i) (u (φ j)) x'_c ≤ 0 := by
    intro i
    have hf_lim : Tendsto (fun j ↦ f i (u (φ j))) atTop (𝓝 (f i x_c)) :=
      ((h.continuous_constraint i).tendsto x_c).comp hu_lim
    have hf_ev : ∀ᶠ j in atTop, f i (u (φ j)) < f i x_c / 2 :=
      hf_lim.eventually (gt_mem_nhds (by linarith [isStrictlyFeasible_iff.mp hx_c_sf i]))
    have hg_lim := tendsto_forwardFDGrad_szoIterStep h i hφ hu_sf hu_lim
    have hg_norm_lim : Tendsto (fun j ↦ ‖forwardFDGrad
        (szoIterStep f (maxLipConst L) (φ j) (u (φ j))) (f i) (u (φ j))‖) atTop
        (𝓝 ‖gradient (f i) x_c‖) := hg_lim.norm
    have hg_ev : ∀ᶠ j in atTop, ‖forwardFDGrad
        (szoIterStep f (maxLipConst L) (φ j) (u (φ j))) (f i) (u (φ j))‖ <
        maxLipConst L + 1 :=
      hg_norm_lim.eventually (gt_mem_nhds
        ((h.norm_gradient_constraint_le i x_c).trans_lt
          ((le_maxLipConst L i).trans_lt (lt_add_one _))))
    have hdist_lim : Tendsto (fun j ↦ ‖x_c - u (φ j)‖) atTop (𝓝 0) := by
      have hsym : Tendsto (fun j ↦ u (φ j) - x_c) atTop (𝓝 0) :=
        tendsto_sub_nhds_zero_iff.mpr hu_lim
      simpa [norm_sub_rev] using hsym.norm
    have hquad_lim : Tendsto (fun j ↦ (maxLipConst L + 1) * ‖x_c - u (φ j)‖ +
        4 * maxSmoothConst M * ‖x_c - u (φ j)‖ ^ 2) atTop (𝓝 0) := by
      have := ((tendsto_const_nhds (x := maxLipConst L + 1)).mul hdist_lim).add
        ((tendsto_const_nhds (x := 4 * maxSmoothConst M)).mul (hdist_lim.pow 2))
      simpa using this
    have hdist_ev : ∀ᶠ j in atTop,
        (maxLipConst L + 1) * ‖x_c - u (φ j)‖ +
          4 * maxSmoothConst M * ‖x_c - u (φ j)‖ ^ 2 < -f i x_c / 4 :=
      hquad_lim.eventually (gt_mem_nhds (by linarith [isStrictlyFeasible_iff.mp hx_c_sf i]))
    filter_upwards [hf_ev, hg_ev, hdist_ev] with j hfj hgj hdj x'_c hx'_c
    rw [mem_closedBall, dist_eq_norm] at hx'_c
    have hsplit : x'_c - u (φ j) = (x'_c - x_c) + (x_c - u (φ j)) := by abel
    have hnorm1 : ‖x'_c - u (φ j)‖ ≤ r_c + ‖x_c - u (φ j)‖ := by
      rw [hsplit]
      linarith [norm_add_le (x'_c - x_c) (x_c - u (φ j))]
    have hnorm2 : ‖x'_c - u (φ j)‖ ^ 2 ≤ 2 * r_c ^ 2 + 2 * ‖x_c - u (φ j)‖ ^ 2 := by
      have h2 := norm_add_sq_le_two_mul (x'_c - x_c) (x_c - u (φ j))
      rw [← hsplit] at h2
      nlinarith [norm_nonneg (x'_c - x_c), sq_nonneg r_c]
    have hcs : ⟪forwardFDGrad (szoIterStep f (maxLipConst L) (φ j) (u (φ j)))
        (f i) (u (φ j)), x'_c - u (φ j)⟫ ≤
        (maxLipConst L + 1) * (r_c + ‖x_c - u (φ j)‖) := by
      calc
        ⟪forwardFDGrad (szoIterStep f (maxLipConst L) (φ j) (u (φ j)))
            (f i) (u (φ j)), x'_c - u (φ j)⟫ ≤
          ‖forwardFDGrad (szoIterStep f (maxLipConst L) (φ j) (u (φ j)))
            (f i) (u (φ j))‖ * ‖x'_c - u (φ j)‖ := real_inner_le_norm _ _
        _ ≤ (maxLipConst L + 1) * (r_c + ‖x_c - u (φ j)‖) :=
          mul_le_mul hgj.le hnorm1 (norm_nonneg _) (by positivity)
    have hMi : M i ≤ maxSmoothConst M := le_maxSmoothConst M i
    have hquad_bound : 2 * M i * ‖x'_c - u (φ j)‖ ^ 2 ≤
        4 * maxSmoothConst M * r_c ^ 2 + 4 * maxSmoothConst M * ‖x_c - u (φ j)‖ ^ 2 := by
      have h1 : 2 * M i * ‖x'_c - u (φ j)‖ ^ 2 ≤
          2 * maxSmoothConst M * (2 * r_c ^ 2 + 2 * ‖x_c - u (φ j)‖ ^ 2) :=
        mul_le_mul (by linarith) hnorm2 (sq_nonneg _) (by positivity)
      linarith
    rw [szoQuadApprox_def]
    linarith [hr_c_quad i]
  filter_upwards [eventually_all.mpr hev_i] with j hj x'_c hx'_c
  rw [mem_szoIterSafeSet_iff]
  exact fun i ↦ hj i x'_c hx'_c

omit [NeZero m] in
/-- Around any point $x_c$ where $\nabla f_0(x_c) \ne 0$, stepping along $-\nabla f_0(x_c)$ inside
$\mathcal{B}_{r_c}(x_c)$ strictly decreases the proximal objective $f_0(x) + \mu \|x - x_c\|^2$. -/
theorem exists_descent_mem_closedBall_of_gradient_ne_zero
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) {μ r_c : ℝ} {x_c : EuclideanSpace ℝ (Fin d)}
    (hμ : 0 < μ) (hr_c : 0 < r_c) (hgrad : gradient f₀ x_c ≠ 0) :
    ∃ x ∈ Metric.closedBall x_c r_c, f₀ x + μ * ‖x - x_c‖ ^ 2 < f₀ x_c := by
  set g : EuclideanSpace ℝ (Fin d) := gradient f₀ x_c
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hgrad
  have hM₀_nn : 0 ≤ M₀ := h.obj_smooth_nonneg
  let t : ℝ := min (1 / (2 * (M₀ + μ))) (r_c / (2 * ‖g‖))
  have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
  let x : EuclideanSpace ℝ (Fin d) := x_c - t • g
  have hx_sub : x - x_c = -(t • g) := by simp [x, sub_eq_add_neg, add_comm]
  have hx_norm : ‖x - x_c‖ = t * ‖g‖ := by
    rw [hx_sub, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hx_mem : x ∈ Metric.closedBall x_c r_c := by
    rw [mem_closedBall, dist_eq_norm, hx_norm]
    have h1 : t * (2 * ‖g‖) ≤ r_c :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    nlinarith
  have hdesc : f₀ x ≤ f₀ x_c + ⟪g, x - x_c⟫ + M₀ / 2 * ‖x - x_c‖ ^ 2 :=
    (h.hasLipschitzGrad_obj).apply_le_add_inner_add_div_norm_sq x_c x
  have hinner : ⟪g, x - x_c⟫ = -(t * ‖g‖ ^ 2) := by
    rw [hx_sub, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have ht_bound : (M₀ / 2 + μ) * t ≤ 1 / 2 := by
    have hle : t ≤ 1 / (2 * (M₀ + μ)) := min_le_left _ _
    have hmul : t * (2 * (M₀ + μ)) ≤ 1 := (le_div_iff₀ (by positivity)).mp hle
    nlinarith
  refine ⟨x, hx_mem, ?_⟩
  have hquad : f₀ x + μ * ‖x - x_c‖ ^ 2 ≤
      f₀ x_c - t * ‖g‖ ^ 2 * (1 - (M₀ / 2 + μ) * t) := by
    rw [hinner] at hdesc
    rw [hx_norm] at hdesc ⊢
    nlinarith [sq_nonneg ‖g‖]
  have hpos_drop : 0 < t * ‖g‖ ^ 2 * (1 - (M₀ / 2 + μ) * t) := by
    have hg_sq : 0 < ‖g‖ ^ 2 := sq_pos_of_pos hg_pos
    nlinarith [mul_pos ht_pos hg_sq]
  linarith

/-- **Active constraint set nonemptiness:** if $x_c$ is an accumulation point of the SZO-QQ
sequence `szoSeq` and $\nabla f_0(x_c) \ne 0$, then the active constraint set $\mathcal{A}(x_c)$
is nonempty. -/
theorem nonempty_szoActiveSet_of_mapClusterPt {μ β : ℝ}
    {x₀ x_c : EuclideanSpace ℝ (Fin d)}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ)
    (hx_c : MapClusterPt x_c atTop (szoSeq f₀ f L M μ x₀))
    (hgrad : gradient f₀ x_c ≠ 0) :
    (szoActiveSet f x_c).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hx_c_feas : x_c ∈ szoFeasibleSet f :=
    mem_szoFeasibleSet_of_mapClusterPt_szoSeq hf₀ h hx₀ hsub hM hμ hx_c
  have hx_c_sf : IsStrictlyFeasible f x_c :=
    isStrictlyFeasible_of_mem_szoFeasibleSet_of_szoActiveSet_eq_empty hx_c_feas hempty
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_strictMono_tendsto_of_mapClusterPt hx_c
  obtain ⟨r_c, hr_c_pos, hball_ev⟩ :=
    eventually_closedBall_subset_szoIterSafeSet_of_isStrictlyFeasible h hx₀ hM
      hφ_mono.tendsto_atTop (isStrictlyFeasible_szoSeq h hx₀ hM) hφ_lim hx_c_sf
  obtain ⟨x, hx_ball, hx_drop⟩ :=
    exists_descent_mem_closedBall_of_gradient_ne_zero h hμ hr_c_pos hgrad
  have hprox_lim : Tendsto (fun j ↦ f₀ x + μ * ‖x - szoSeq f₀ f L M μ x₀ (φ j)‖ ^ 2)
      atTop (𝓝 (f₀ x + μ * ‖x - x_c‖ ^ 2)) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.mul (((tendsto_const_nhds.sub hφ_lim).norm).pow 2))
  have hprox_ev : ∀ᶠ j in atTop,
      f₀ x + μ * ‖x - szoSeq f₀ f L M μ x₀ (φ j)‖ ^ 2 < f₀ x_c :=
    hprox_lim.eventually (gt_mem_nhds hx_drop)
  obtain ⟨j, hball_j, hprox_j⟩ := (hball_ev.and hprox_ev).exists
  have hx_safe : x ∈ szoIterSafeSet L M f (φ j) (szoSeq f₀ f L M μ x₀ (φ j)) := hball_j hx_ball
  have hmin := (szoSeq_succ_mem_and_isMinOn hf₀ h hx₀ hM hμ (φ j)).2
  have hsub_le := isMinOn_iff.mp hmin x hx_safe
  rw [szoSubproblemObj_def, szoSubproblemObj_def] at hsub_le
  have hnonneg : 0 ≤ μ * ‖szoSeq f₀ f L M μ x₀ (φ j + 1) - szoSeq f₀ f L M μ x₀ (φ j)‖ ^ 2 :=
    mul_nonneg hμ.le (sq_nonneg _)
  have hobj_ge := obj_mapClusterPt_le_obj_szoSeq hf₀ h hx₀ hsub hM hμ hx_c (φ j + 1)
  linarith

/-- Shifted version of `nonempty_szoActiveSet_of_mapClusterPt` for accumulation points of
$\{x_k\}_{k \ge 1}$. -/
theorem nonempty_szoActiveSet_of_mapClusterPt_succ {μ β : ℝ}
    {x₀ x_c : EuclideanSpace ℝ (Fin d)}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀) (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ)
    (hx_c : MapClusterPt x_c atTop (fun k ↦ szoSeq f₀ f L M μ x₀ (k + 1)))
    (hgrad : gradient f₀ x_c ≠ 0) :
    (szoActiveSet f x_c).Nonempty :=
  nonempty_szoActiveSet_of_mapClusterPt hf₀ h hx₀ hsub hM hμ
    (mapClusterPt_szoSeq_succ_iff.mp hx_c) hgrad

end ActiveSetNonempty

/-! ### 2. Feasible strict descent direction and interior safe-set step -/

section MoreOptimalPoint

private lemma exists_mem_closedBall_forall_inner_ne_zero
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x_c y₀ : E) {r₀ : ℝ} (hr₀ : 0 < r₀) (vs : List E) (hvs : ∀ v ∈ vs, v ≠ 0) :
    ∃ y ∈ Metric.closedBall y₀ r₀, ∀ v ∈ vs, ⟪v, y - x_c⟫ ≠ 0 := by
  induction vs generalizing y₀ r₀ with
  | nil =>
    exact ⟨y₀, Metric.mem_closedBall_self hr₀.le, fun _ hmem ↦ by simp at hmem⟩
  | cons v vs' ih =>
    have hv_ne : v ≠ 0 := hvs v (List.mem_cons_self ..)
    have hvs' : ∀ w ∈ vs', w ≠ 0 := fun w hw ↦ hvs w (List.mem_cons_of_mem v hw)
    obtain ⟨y₁, hy₁_ball, hy₁_ne⟩ := ih y₀ (half_pos hr₀) hvs'
    let δ : ℝ :=
      vs'.foldr (fun w acc ↦ min acc (|⟪w, y₁ - x_c⟫| / (2 * ‖w‖ + 1))) (r₀ / 2)
    have hfold : ∀ l : List E, (∀ w ∈ l, w ≠ 0) → (∀ w ∈ l, ⟪w, y₁ - x_c⟫ ≠ 0) →
        0 < l.foldr (fun w acc ↦ min acc (|⟪w, y₁ - x_c⟫| / (2 * ‖w‖ + 1))) (r₀ / 2) ∧
          l.foldr (fun w acc ↦ min acc (|⟪w, y₁ - x_c⟫| / (2 * ‖w‖ + 1))) (r₀ / 2) ≤ r₀ / 2 ∧
          ∀ w ∈ l,
            l.foldr (fun w acc ↦ min acc (|⟪w, y₁ - x_c⟫| / (2 * ‖w‖ + 1))) (r₀ / 2) ≤
              |⟪w, y₁ - x_c⟫| / (2 * ‖w‖ + 1) := by
      intro l
      induction l with
      | nil =>
        intro _ _
        exact ⟨half_pos hr₀, le_rfl, fun _ hw ↦ by simp at hw⟩
      | cons w ws ihw =>
        intro hl_ne hl_inner
        have hw_ne : w ≠ 0 := hl_ne w (List.mem_cons_self ..)
        have hws_ne : ∀ u ∈ ws, u ≠ 0 := fun u hu ↦ hl_ne u (List.mem_cons_of_mem w hu)
        have hws_in : ∀ u ∈ ws, ⟪u, y₁ - x_c⟫ ≠ 0 :=
          fun u hu ↦ hl_inner u (List.mem_cons_of_mem w hu)
        obtain ⟨hpos, hle_r, hforall⟩ := ihw hws_ne hws_in
        have hw_pos : 0 < |⟪w, y₁ - x_c⟫| / (2 * ‖w‖ + 1) :=
          div_pos (abs_pos.mpr (hl_inner w (List.mem_cons_self ..))) (by positivity)
        refine ⟨lt_min hpos hw_pos, (min_le_left _ _).trans hle_r, fun u hu ↦ ?_⟩
        rcases List.mem_cons.mp hu with rfl | hu'
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (hforall u hu')
    obtain ⟨hδ_pos, hδ_le_half, hδ_le_each⟩ :
        0 < δ ∧ δ ≤ r₀ / 2 ∧ ∀ w ∈ vs', δ ≤ |⟪w, y₁ - x_c⟫| / (2 * ‖w‖ + 1) :=
      hfold vs' hvs' hy₁_ne
    have hball_sub : Metric.closedBall y₁ δ ⊆ Metric.closedBall y₀ r₀ := fun z hz ↦ by
      rw [mem_closedBall] at hy₁_ball hz ⊢
      linarith [dist_triangle z y₁ y₀]
    have hkeep : ∀ z ∈ Metric.closedBall y₁ δ, ∀ w ∈ vs', ⟪w, z - x_c⟫ ≠ 0 := by
      intro z hz w hw hzero
      rw [mem_closedBall, dist_eq_norm] at hz
      have hsplit : ⟪w, y₁ - x_c⟫ = ⟪w, y₁ - z⟫ + ⟪w, z - x_c⟫ := by
        rw [← inner_add_right]; congr 1; abel
      rw [hzero, add_zero] at hsplit
      have habs : |⟪w, y₁ - x_c⟫| ≤ ‖w‖ * δ := by
        rw [hsplit]
        exact (abs_real_inner_le_norm w (y₁ - z)).trans
          (mul_le_mul_of_nonneg_left (by simpa [norm_sub_rev] using hz) (norm_nonneg w))
      have hδw : δ * (2 * ‖w‖ + 1) ≤ |⟪w, y₁ - x_c⟫| :=
        (le_div_iff₀ (by positivity)).mp (hδ_le_each w hw)
      nlinarith [norm_nonneg w, abs_nonneg ⟪w, y₁ - x_c⟫]
    by_cases hv1 : ⟪v, y₁ - x_c⟫ ≠ 0
    · refine ⟨y₁, hball_sub (Metric.mem_closedBall_self hδ_pos.le), fun u hu ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact hv1
      · exact hy₁_ne u hu'
    · push Not at hv1
      have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
      let y : E := y₁ + (δ / ‖v‖) • v
      have hy_sub : y - y₁ = (δ / ‖v‖) • v := add_sub_cancel_left y₁ _
      have hy_mem_δ : y ∈ Metric.closedBall y₁ δ := by
        rw [mem_closedBall, dist_eq_norm, hy_sub, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        exact (div_mul_cancel₀ δ hv_norm_pos.ne').le
      have hyv : ⟪v, y - x_c⟫ = δ * ‖v‖ := by
        have hsplit : y - x_c = (y₁ - x_c) + (δ / ‖v‖) • v := by
          dsimp only [y]; abel
        rw [hsplit, inner_add_right, hv1, zero_add, real_inner_smul_right,
          real_inner_self_eq_norm_sq, sq]
        field_simp [hv_norm_pos.ne']
      refine ⟨y, hball_sub hy_mem_δ, fun u hu ↦ ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · rw [hyv]; positivity
      · exact hkeep y hy_mem_δ u hu'

variable {d m : ℕ} [NeZero d] [NeZero m]
  {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ}

omit [NeZero d] [NeZero m] in
/-- **Existence of a feasible strict descent direction:** if $x_c \in \Omega$ is not a global
minimizer of $f_0$ on $\Omega$, $\Omega$ is convex with a strictly feasible point $x_0$, and
$\nabla f_i(x_c) \ne 0$ for every $i \in \mathcal{A}(x_c)$, then there exists $x_s \in \Omega$
such that $f_0(x_s) < f_0(x_c)$ and $\langle \nabla f_i(x_c), x_s - x_c \rangle < 0$ for all
$i \in \mathcal{A}(x_c)$. -/
theorem exists_feasible_strict_descent_direction
    {x₀ x_c : EuclideanSpace ℝ (Fin d)}
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hx_c_feas : x_c ∈ szoFeasibleSet f)
    (hnot_min : ¬ IsMinOn f₀ (szoFeasibleSet f) x_c)
    (hcq : HasNonzeroActiveGradients f x_c) :
    ∃ x_s ∈ szoFeasibleSet f, f₀ x_s < f₀ x_c ∧
      ∀ i ∈ szoActiveSet f x_c, ⟪gradient (f i) x_c, x_s - x_c⟫ < 0 := by
  rw [isMinOn_iff, not_forall] at hnot_min
  obtain ⟨x₁, hnot_imp⟩ := hnot_min
  push Not at hnot_imp
  obtain ⟨hx₁_feas, hx₁_lt⟩ := hnot_imp
  obtain ⟨r₁, hr₁_pos, hball_lt⟩ := Metric.isOpen_iff.mp
    (isOpen_lt h.continuous_obj continuous_const) x₁ hx₁_lt
  obtain ⟨x', hx'_ball, r', hr'_pos, hcb_feas⟩ :=
    exists_closedBall_subset_szoFeasibleSet (convex_szoFeasibleSet hf_conv)
      h.continuous_constraint hx₀ hx₁_feas (half_pos hr₁_pos)
  let r'' : ℝ := min r' (r₁ / 4)
  have hr''_pos : 0 < r'' := lt_min hr'_pos (by positivity)
  have hcb_sub_ball : Metric.closedBall x' r'' ⊆ Metric.ball x₁ r₁ := fun z hz ↦ by
    rw [mem_closedBall] at hx'_ball hz
    rw [mem_ball]
    have h1 : dist x' x₁ ≤ r₁ / 2 := hx'_ball
    have h2 : dist z x' ≤ r₁ / 4 := hz.trans (min_le_right _ _)
    linarith [dist_triangle z x' x₁]
  have hcb_sub_feas : Metric.closedBall x' r'' ⊆ szoFeasibleSet f :=
    (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hcb_feas
  let vs : List (EuclideanSpace ℝ (Fin d)) :=
    (szoActiveSet f x_c).toList.map fun i ↦ gradient (f i) x_c
  have hvs : ∀ v ∈ vs, v ≠ 0 := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨i, hi, rfl⟩
    exact hcq i (Finset.mem_toList.mp hi)
  obtain ⟨x_s, hx_s_cb, hx_s_ne⟩ :=
    exists_mem_closedBall_forall_inner_ne_zero x_c x' hr''_pos vs hvs
  refine ⟨x_s, hcb_sub_feas hx_s_cb, hball_lt (hcb_sub_ball hx_s_cb), fun i hi ↦ ?_⟩
  have hne : ⟪gradient (f i) x_c, x_s - x_c⟫ ≠ 0 :=
    hx_s_ne _ (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr hi, rfl⟩)
  have hle : ⟪gradient (f i) x_c, x_s - x_c⟫ ≤ 0 := by
    have hpath : HasDerivAt (fun t : ℝ ↦ x_c + t • (x_s - x_c)) (x_s - x_c) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x_s - x_c)).const_add x_c
    have hfd : HasFDerivAt (f i) (innerSL ℝ (gradient (f i) x_c))
        (x_c + (0 : ℝ) • (x_s - x_c)) := by
      simpa using h.hasFDerivAt_constraint i x_c
    have hderiv : HasDerivAt (fun t : ℝ ↦ f i (x_c + t • (x_s - x_c)))
        ⟪gradient (f i) x_c, x_s - x_c⟫ 0 := by
      simpa [Function.comp_def] using (hfd.comp 0 hpath.hasFDerivAt).hasDerivAt
    have hslope := (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
      (nhdsWithin_mono _ fun t ht ↦ ne_of_gt (mem_Ioi.mp ht))
    have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        slope (fun s : ℝ ↦ f i (x_c + s • (x_s - x_c))) 0 t ≤ 0 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      rw [slope_def_field, sub_zero, zero_smul, add_zero,
        mem_szoActiveSet_iff.mp hi, sub_zero]
      have hconv_pt : x_c + t • (x_s - x_c) = (1 - t) • x_c + t • x_s := by
        rw [sub_smul, one_smul, smul_sub]; abel
      have hmem_t : x_c + t • (x_s - x_c) ∈ szoFeasibleSet f :=
        hconv_pt ▸ (convex_szoFeasibleSet hf_conv) hx_c_feas (hcb_sub_feas hx_s_cb)
          (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
      exact div_nonpos_of_nonpos_of_nonneg (hmem_t i) ht.1.le
    exact le_of_tendsto hslope hle_ev
  exact lt_of_le_of_ne hle hne

omit [NeZero m] in
/-- **Proximal subproblem strict decrease along a descent segment:** if $f_0$ is convex and
$M_0$-smooth, $\mu > 0$, and $f_0(x_s) < f_0(x_c)$, then there exists $\bar{t} \in (0, 1]$ such
that $f_0(x_c + t(x_s - x_c)) + \mu \|t(x_s - x_c)\|^2 < f_0(x_c)$ for every $0 < t < \bar{t}$. -/
theorem exists_segment_step_subproblem_lt
    {x_c x_s : EuclideanSpace ℝ (Fin d)} {μ : ℝ}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hμ : 0 < μ) (hlt : f₀ x_s < f₀ x_c) :
    ∃ t_bar : ℝ, 0 < t_bar ∧ t_bar ≤ 1 ∧ ∀ t : ℝ, 0 < t → t < t_bar →
      f₀ (x_c + t • (x_s - x_c)) + μ * ‖(x_c + t • (x_s - x_c)) - x_c‖ ^ 2 < f₀ x_c := by
  have htan := hf₀.add_inner_le_of_hasFDerivAt (h.hasFDerivAt_obj x_c) x_s
  set σ : ℝ := ⟪gradient f₀ x_c, x_s - x_c⟫
  have hσ_neg : σ < 0 := by linarith
  have hdiff_ne : x_s - x_c ≠ 0 := by
    intro h0
    dsimp only [σ] at hσ_neg
    rw [h0, inner_zero_right] at hσ_neg
    exact lt_irrefl 0 hσ_neg
  have hnorm_pos : 0 < ‖x_s - x_c‖ := norm_pos_iff.mpr hdiff_ne
  have hM₀_nn : 0 ≤ M₀ := h.obj_smooth_nonneg
  let denom : ℝ := (M₀ / 2 + μ) * ‖x_s - x_c‖ ^ 2
  have hdenom_pos : 0 < denom := by positivity
  let t_bar : ℝ := min 1 ((-σ) / denom)
  refine ⟨t_bar, lt_min one_pos (div_pos (neg_pos.mpr hσ_neg) hdenom_pos),
    min_le_left _ _, fun t ht_pos ht_lt ↦ ?_⟩
  have hdesc := (h.hasLipschitzGrad_obj).apply_le_add_inner_add_div_norm_sq
    x_c (x_c + t • (x_s - x_c))
  have hsub_eq : (x_c + t • (x_s - x_c)) - x_c = t • (x_s - x_c) := add_sub_cancel_left x_c _
  rw [hsub_eq] at hdesc ⊢
  rw [real_inner_smul_right] at hdesc
  rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at hdesc ⊢
  have ht_mul : t * denom < -σ := (lt_div_iff₀ hdenom_pos).mp (ht_lt.trans_le (min_le_right _ _))
  dsimp only [denom] at ht_mul
  have hquad : f₀ (x_c + t • (x_s - x_c)) + μ * (t * ‖x_s - x_c‖) ^ 2 ≤
      f₀ x_c + t * (σ + t * ((M₀ / 2 + μ) * ‖x_s - x_c‖ ^ 2)) := by
    nlinarith [sq_nonneg t, sq_nonneg ‖x_s - x_c‖]
  nlinarith

/-- **Eventual safe-set inclusion along a strict descent segment:** if $x_c \in \Omega$ is an
accumulation point of `szoSeq` and $\langle \nabla f_i(x_c), x_s - x_c \rangle < 0$ for all
$i \in \mathcal{A}(x_c)$, then for any $\bar{t} > 0$ there exists $0 < t_p < \bar{t}$ such that for
every $\tau > 0$ and $k_0 \in \mathbb{N}$ one can find $k_p > k_0$ with $\|x_{k_p} - x_c\| \le \tau$
and $x_c + t_p(x_s - x_c) \in \mathcal{S}(x_{k_p})$. -/
theorem exists_segment_step_eventually_mem_szoIterSafeSet
    {x₀ x_c x_s : EuclideanSpace ℝ (Fin d)} {μ t_bar : ℝ}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i)
    (hx_c_feas : x_c ∈ szoFeasibleSet f)
    (hx_c : MapClusterPt x_c atTop (szoSeq f₀ f L M μ x₀))
    (ht_bar : 0 < t_bar)
    (hdir : ∀ i ∈ szoActiveSet f x_c, ⟪gradient (f i) x_c, x_s - x_c⟫ < 0) :
    ∃ t_p : ℝ, 0 < t_p ∧ t_p < t_bar ∧ ∀ τ : ℝ, 0 < τ → ∀ k₀ : ℕ,
      ∃ k_p : ℕ, k₀ < k_p ∧ ‖szoSeq f₀ f L M μ x₀ k_p - x_c‖ ≤ τ ∧
        x_c + t_p • (x_s - x_c) ∈ szoIterSafeSet L M f k_p (szoSeq f₀ f L M μ x₀ k_p) := by
  have hM_nn : ∀ i, 0 ≤ M i := fun i ↦ h.constraint_smooth_nonneg i
  let thresh : Fin m → ℝ := fun i ↦
    if f i x_c = 0 then
      (-⟪gradient (f i) x_c, x_s - x_c⟫) / (2 * M i * ‖x_s - x_c‖ ^ 2 + 1)
    else
      (-f i x_c) / (‖gradient (f i) x_c‖ * ‖x_s - x_c‖ + 2 * M i * ‖x_s - x_c‖ ^ 2 + 1)
  have hthresh_pos : ∀ i, 0 < thresh i := by
    intro i
    dsimp only [thresh]
    split_ifs with h0
    · have hneg : 0 < -⟪gradient (f i) x_c, x_s - x_c⟫ :=
        neg_pos.mpr (hdir i (mem_szoActiveSet_iff.mpr h0))
      have hden : 0 < 2 * M i * ‖x_s - x_c‖ ^ 2 + 1 := by
        have := hM_nn i; positivity
      exact div_pos hneg hden
    · have hlt0 : f i x_c < 0 := lt_of_le_of_ne (hx_c_feas i) h0
      have hden : 0 < ‖gradient (f i) x_c‖ * ‖x_s - x_c‖ + 2 * M i * ‖x_s - x_c‖ ^ 2 + 1 := by
        have := hM_nn i; positivity
      exact div_pos (neg_pos.mpr hlt0) hden
  let t_lim : ℝ := min (min t_bar 1) (Finset.univ.inf' Finset.univ_nonempty thresh)
  have ht_lim_pos : 0 < t_lim := lt_min (lt_min ht_bar one_pos)
    ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hthresh_pos i)
  let t_p : ℝ := t_lim / 2
  have ht_p_pos : 0 < t_p := half_pos ht_lim_pos
  have ht_p_lt_tlim : t_p < t_lim := half_lt_self ht_lim_pos
  have ht_p_lt_tbar : t_p < t_bar :=
    ht_p_lt_tlim.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have ht_p_le_one : t_p ≤ 1 :=
    (ht_p_lt_tlim.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
  let x_p : EuclideanSpace ℝ (Fin d) := x_c + t_p • (x_s - x_c)
  have hlimit_neg : ∀ i : Fin m,
      f i x_c + ⟪gradient (f i) x_c, x_p - x_c⟫ + 2 * M i * ‖x_p - x_c‖ ^ 2 < 0 := by
    intro i
    have hxp_sub : x_p - x_c = t_p • (x_s - x_c) := add_sub_cancel_left x_c _
    have hlt_th : t_p < thresh i :=
      ht_p_lt_tlim.trans_le ((min_le_right _ _).trans (Finset.inf'_le thresh (Finset.mem_univ i)))
    rw [hxp_sub, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_p_pos.le]
    dsimp only [thresh] at hlt_th
    split_ifs at hlt_th with h0
    · have hden : 0 < 2 * M i * ‖x_s - x_c‖ ^ 2 + 1 := by
        have := hM_nn i; positivity
      have hmul := (lt_div_iff₀ hden).mp hlt_th
      have hsq : t_p ^ 2 ≤ t_p := by nlinarith [ht_p_pos]
      have hquad_le : 2 * M i * (t_p * ‖x_s - x_c‖) ^ 2 ≤ t_p * (2 * M i * ‖x_s - x_c‖ ^ 2) := by
        have : 2 * M i * (t_p * ‖x_s - x_c‖) ^ 2 = t_p ^ 2 * (2 * M i * ‖x_s - x_c‖ ^ 2) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hsq (by have := hM_nn i; positivity)
      rw [h0]
      nlinarith
    · have hden : 0 < ‖gradient (f i) x_c‖ * ‖x_s - x_c‖ + 2 * M i * ‖x_s - x_c‖ ^ 2 + 1 := by
        have := hM_nn i; positivity
      have hmul := (lt_div_iff₀ hden).mp hlt_th
      have hsq : t_p ^ 2 ≤ t_p := by nlinarith [ht_p_pos]
      have hcs : t_p * ⟪gradient (f i) x_c, x_s - x_c⟫ ≤
          t_p * (‖gradient (f i) x_c‖ * ‖x_s - x_c‖) :=
        mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) ht_p_pos.le
      have hquad_le : 2 * M i * (t_p * ‖x_s - x_c‖) ^ 2 ≤ t_p * (2 * M i * ‖x_s - x_c‖ ^ 2) := by
        have : 2 * M i * (t_p * ‖x_s - x_c‖) ^ 2 = t_p ^ 2 * (2 * M i * ‖x_s - x_c‖ ^ 2) := by ring
        rw [this]
        exact mul_le_mul_of_nonneg_right hsq (by have := hM_nn i; positivity)
      nlinarith
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := exists_strictMono_tendsto_of_mapClusterPt hx_c
  have hev_safe : ∀ᶠ j in atTop,
      x_p ∈ szoIterSafeSet L M f (φ j) (szoSeq f₀ f L M μ x₀ (φ j)) := by
    have hev_i : ∀ i : Fin m, ∀ᶠ j in atTop,
        szoQuadApprox (szoIterStep f (maxLipConst L) (φ j) (szoSeq f₀ f L M μ x₀ (φ j)))
          (M i) (f i) (szoSeq f₀ f L M μ x₀ (φ j)) x_p ≤ 0 := by
      intro i
      have hf_lim : Tendsto (fun j ↦ f i (szoSeq f₀ f L M μ x₀ (φ j))) atTop (𝓝 (f i x_c)) :=
        ((h.continuous_constraint i).tendsto x_c).comp hφ_lim
      have hg_lim := tendsto_forwardFDGrad_szoIterStep h i hφ_mono.tendsto_atTop
        (isStrictlyFeasible_szoSeq h hx₀ hM) hφ_lim
      have hdiff_lim : Tendsto (fun j ↦ x_p - szoSeq f₀ f L M μ x₀ (φ j)) atTop (𝓝 (x_p - x_c)) :=
        tendsto_const_nhds.sub hφ_lim
      have hquad_lim : Tendsto (fun j ↦
          szoQuadApprox (szoIterStep f (maxLipConst L) (φ j) (szoSeq f₀ f L M μ x₀ (φ j)))
            (M i) (f i) (szoSeq f₀ f L M μ x₀ (φ j)) x_p) atTop
          (𝓝 (f i x_c + ⟪gradient (f i) x_c, x_p - x_c⟫ + 2 * M i * ‖x_p - x_c‖ ^ 2)) := by
        simp only [szoQuadApprox_def]
        exact (hf_lim.add (hg_lim.inner hdiff_lim)).add
          (tendsto_const_nhds.mul (hdiff_lim.norm.pow 2))
      exact (hquad_lim.eventually (gt_mem_nhds (hlimit_neg i))).mono fun _ hj ↦ hj.le
    filter_upwards [eventually_all.mpr hev_i] with j hj
    rw [mem_szoIterSafeSet_iff]
    exact hj
  refine ⟨t_p, ht_p_pos, ht_p_lt_tbar, fun τ hτ k₀ ↦ ?_⟩
  have hk_ev : ∀ᶠ j in atTop, k₀ < φ j :=
    hφ_mono.tendsto_atTop.eventually (eventually_gt_atTop k₀)
  have hdist_ev : ∀ᶠ j in atTop, ‖szoSeq f₀ f L M μ x₀ (φ j) - x_c‖ ≤ τ := by
    have hnorm_lim : Tendsto (fun j ↦ ‖szoSeq f₀ f L M μ x₀ (φ j) - x_c‖) atTop (𝓝 0) := by
      simpa using (tendsto_sub_nhds_zero_iff.mpr hφ_lim).norm
    exact (hnorm_lim.eventually (gt_mem_nhds hτ)).mono fun _ hj ↦ hj.le
  obtain ⟨j, hk_j, hdist_j, hsafe_j⟩ := (hk_ev.and (hdist_ev.and hev_safe)).exists
  exact ⟨φ j, hk_j, hdist_j, hsafe_j⟩

/-- **Combined strict-descent and safe-set step properties:** if $x_c$ is an accumulation point of
`szoSeq` that is not a global minimizer on $\Omega$, $\nabla f_0(x_c) \ne 0$, and
`HasNonzeroActiveGradients f x_c` holds, then all three descent and safe-set steps exist. -/
theorem szo_more_optimal_point_properties
    {x₀ x_c : EuclideanSpace ℝ (Fin d)} {μ β : ℝ}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ)
    (hx_c : MapClusterPt x_c atTop (szoSeq f₀ f L M μ x₀))
    (hnot_min : ¬ IsMinOn f₀ (szoFeasibleSet f) x_c)
    (hcq : HasNonzeroActiveGradients f x_c) :
    ∃ x_s ∈ szoFeasibleSet f, f₀ x_s < f₀ x_c ∧
      (∀ i ∈ szoActiveSet f x_c, ⟪gradient (f i) x_c, x_s - x_c⟫ < 0) ∧
      ∃ t_bar : ℝ, 0 < t_bar ∧ t_bar ≤ 1 ∧
        (∀ t : ℝ, 0 < t → t < t_bar →
          f₀ (x_c + t • (x_s - x_c)) + μ * ‖(x_c + t • (x_s - x_c)) - x_c‖ ^ 2 < f₀ x_c) ∧
        ∃ t_p : ℝ, 0 < t_p ∧ t_p < t_bar ∧ ∀ τ : ℝ, 0 < τ → ∀ k₀ : ℕ,
          ∃ k_p : ℕ, k₀ < k_p ∧ ‖szoSeq f₀ f L M μ x₀ k_p - x_c‖ ≤ τ ∧
            x_c + t_p • (x_s - x_c) ∈
              szoIterSafeSet L M f k_p (szoSeq f₀ f L M μ x₀ k_p) := by
  have hx_c_feas : x_c ∈ szoFeasibleSet f :=
    mem_szoFeasibleSet_of_mapClusterPt_szoSeq hf₀ h hx₀ hsub hM hμ hx_c
  obtain ⟨x_s, hx_s_feas, hx_s_lt, hdir⟩ :=
    exists_feasible_strict_descent_direction hf_conv h hx₀ hx_c_feas hnot_min hcq
  obtain ⟨t_bar, ht_bar_pos, ht_bar_le, hseg⟩ :=
    exists_segment_step_subproblem_lt hf₀ h hμ hx_s_lt
  obtain ⟨t_p, ht_p_pos, ht_p_lt, hsafe⟩ :=
    exists_segment_step_eventually_mem_szoIterSafeSet h hx₀ hM hx_c_feas hx_c ht_bar_pos hdir
  exact ⟨x_s, hx_s_feas, hx_s_lt, hdir, t_bar, ht_bar_pos, ht_bar_le, hseg,
    t_p, ht_p_pos, ht_p_lt, hsafe⟩

end MoreOptimalPoint

/-! ### 3. Global optimality of all accumulation points of SZO-QQ -/

section GlobalOptimality

variable {d m : ℕ} [NeZero d] [NeZero m]
  {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ}

/-- Any accumulation point $x_c$ of `szoSeq` satisfying `HasNonzeroActiveGradients f x_c` is a
global minimizer of $f_0$ over $\Omega$. -/
theorem isMinOn_of_mapClusterPt_of_hasNonzeroActiveGradients
    {x₀ x_c : EuclideanSpace ℝ (Fin d)} {μ β : ℝ}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ)
    (hx_c : MapClusterPt x_c atTop (szoSeq f₀ f L M μ x₀))
    (hcq : HasNonzeroActiveGradients f x_c) :
    IsMinOn f₀ (szoFeasibleSet f) x_c := by
  have hx_c_feas : x_c ∈ szoFeasibleSet f :=
    mem_szoFeasibleSet_of_mapClusterPt_szoSeq hf₀ h hx₀ hsub hM hμ hx_c
  by_cases hgrad0 : gradient f₀ x_c = 0
  · exact isMinOn_of_isSzoKKTPoint hf₀ hf_conv (h.differentiable_obj x_c)
      (fun i ↦ h.differentiable_constraint i x_c)
      (isSzoKKTPoint_zero_of_gradient_eq_zero hx_c_feas hgrad0)
  · by_contra hnot_min
    obtain ⟨x_s, _, _, _, t_bar, _, _, hseg, t_p, ht_p_pos, ht_p_lt, hsafe⟩ :=
      szo_more_optimal_point_properties hf₀ hf_conv h hx₀ hsub hM hμ hx_c hnot_min hcq
    let x_p : EuclideanSpace ℝ (Fin d) := x_c + t_p • (x_s - x_c)
    have hdrop : f₀ x_p + μ * ‖x_p - x_c‖ ^ 2 < f₀ x_c := hseg t_p ht_p_pos ht_p_lt
    let δ : ℝ := f₀ x_c - (f₀ x_p + μ * ‖x_p - x_c‖ ^ 2)
    have hδ_pos : 0 < δ := sub_pos.mpr hdrop
    let τ : ℝ := min 1 (δ / (2 * μ * (2 * ‖x_p - x_c‖ + 1) + 1))
    have hτ_pos : 0 < τ := lt_min one_pos (by positivity)
    obtain ⟨k_p, _, hdist_kp, hsafe_kp⟩ := hsafe τ hτ_pos 0
    have htri : ‖x_p - szoSeq f₀ f L M μ x₀ k_p‖ ≤ ‖x_p - x_c‖ + τ := by
      have hsplit : x_p - szoSeq f₀ f L M μ x₀ k_p =
          (x_p - x_c) + (x_c - szoSeq f₀ f L M μ x₀ k_p) := by abel
      have hrev : ‖x_c - szoSeq f₀ f L M μ x₀ k_p‖ ≤ τ := by
        simpa [norm_sub_rev] using hdist_kp
      rw [hsplit]
      linarith [norm_add_le (x_p - x_c) (x_c - szoSeq f₀ f L M μ x₀ k_p)]
    have hsq_diff : ‖x_p - szoSeq f₀ f L M μ x₀ k_p‖ ^ 2 ≤
        ‖x_p - x_c‖ ^ 2 + τ * (2 * ‖x_p - x_c‖ + 1) := by
      have h1 : ‖x_p - szoSeq f₀ f L M μ x₀ k_p‖ ^ 2 ≤ (‖x_p - x_c‖ + τ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hτ1 : τ ≤ 1 := min_le_left _ _
      nlinarith [norm_nonneg (x_p - x_c)]
    have hτ_bound : μ * (τ * (2 * ‖x_p - x_c‖ + 1)) < δ / 2 := by
      have hden : 0 < 2 * μ * (2 * ‖x_p - x_c‖ + 1) + 1 := by positivity
      have hmul := (le_div_iff₀ hden).mp (min_le_right 1 (δ / (2 * μ * (2 * ‖x_p - x_c‖ + 1) + 1)))
      nlinarith [mul_nonneg hτ_pos.le (norm_nonneg (x_p - x_c))]
    have hprox_kp : f₀ x_p + μ * ‖x_p - szoSeq f₀ f L M μ x₀ k_p‖ ^ 2 < f₀ x_c := by
      have hmul_sq : μ * ‖x_p - szoSeq f₀ f L M μ x₀ k_p‖ ^ 2 ≤
          μ * (‖x_p - x_c‖ ^ 2 + τ * (2 * ‖x_p - x_c‖ + 1)) :=
        mul_le_mul_of_nonneg_left hsq_diff hμ.le
      dsimp only [δ] at hτ_bound
      linarith
    have hmin := (szoSeq_succ_mem_and_isMinOn hf₀ h hx₀ hM hμ k_p).2
    have hsub_le := isMinOn_iff.mp hmin x_p hsafe_kp
    rw [szoSubproblemObj_def, szoSubproblemObj_def] at hsub_le
    have hnonneg : 0 ≤ μ * ‖szoSeq f₀ f L M μ x₀ (k_p + 1) - szoSeq f₀ f L M μ x₀ k_p‖ ^ 2 :=
      mul_nonneg hμ.le (sq_nonneg _)
    have hobj_ge := obj_mapClusterPt_le_obj_szoSeq hf₀ h hx₀ hsub hM hμ hx_c (k_p + 1)
    linarith

/-- **Global optimality of all accumulation points:** under global convexity, smoothness, Slater's
strict feasibility condition, bounded sublevel sets, $M_{i,\mathrm{inf}} < M_i$, $\mu > 0$, and the
existence of at least one accumulation point $x_{c,0}$ satisfying `HasNonzeroActiveGradients`,
**every** accumulation point $x_c$ of the SZO-QQ sequence is a global minimizer of $f_0$ over
$\Omega$. -/
theorem isMinOn_of_mapClusterPt
    {x₀ x_c : EuclideanSpace ℝ (Fin d)} {μ β : ℝ}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ)
    (hcq_ex : ∃ x_c₀, MapClusterPt x_c₀ atTop (szoSeq f₀ f L M μ x₀) ∧
      HasNonzeroActiveGradients f x_c₀)
    (hx_c : MapClusterPt x_c atTop (szoSeq f₀ f L M μ x₀)) :
    IsMinOn f₀ (szoFeasibleSet f) x_c := by
  obtain ⟨x_c₀, hx_c₀, hcq₀⟩ := hcq_ex
  have hmin₀ := isMinOn_of_mapClusterPt_of_hasNonzeroActiveGradients
    hf₀ hf_conv h hx₀ hsub hM hμ hx_c₀ hcq₀
  have hlim₀ := (tendsto_obj_szoSeq_of_mapClusterPt hf₀ h hx₀ hsub hM hμ hx_c₀).1
  have hlim := (tendsto_obj_szoSeq_of_mapClusterPt hf₀ h hx₀ hsub hM hμ hx_c).1
  have heq : f₀ x_c = f₀ x_c₀ := tendsto_nhds_unique hlim hlim₀
  rw [isMinOn_iff] at hmin₀ ⊢
  intro y hy
  rw [heq]
  exact hmin₀ y hy

/-- Shifted version of `isMinOn_of_mapClusterPt` for accumulation points of $\{x_k\}_{k \ge 1}$. -/
theorem isMinOn_of_mapClusterPt_succ
    {x₀ x_c : EuclideanSpace ℝ (Fin d)} {μ β : ℝ}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ)
    (hcq_ex : ∃ x_c₀, MapClusterPt x_c₀ atTop (fun k ↦ szoSeq f₀ f L M μ x₀ (k + 1)) ∧
      HasNonzeroActiveGradients f x_c₀)
    (hx_c : MapClusterPt x_c atTop (fun k ↦ szoSeq f₀ f L M μ x₀ (k + 1))) :
    IsMinOn f₀ (szoFeasibleSet f) x_c :=
  isMinOn_of_mapClusterPt hf₀ hf_conv h hx₀ hsub hM hμ
    (let ⟨x_c₀, h1, h2⟩ := hcq_ex; ⟨x_c₀, mapClusterPt_szoSeq_succ_iff.mp h1, h2⟩)
    (mapClusterPt_szoSeq_succ_iff.mp hx_c)

/-- **Objective convergence to the constrained minimum:** under the hypotheses of global
optimality, the objective sequence $\{f_0(x_k)\}_{k \ge 0}$ converges to
$\inf_{x \in \Omega} f_0(x)$. -/
theorem tendsto_obj_szoSeq_sInf
    {x₀ : EuclideanSpace ℝ (Fin d)} {μ β : ℝ}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ)
    (hcq_ex : ∃ x_c₀, MapClusterPt x_c₀ atTop (szoSeq f₀ f L M μ x₀) ∧
      HasNonzeroActiveGradients f x_c₀) :
    Tendsto (fun k ↦ f₀ (szoSeq f₀ f L M μ x₀ k)) atTop
      (𝓝 (sInf (f₀ '' szoFeasibleSet f))) := by
  obtain ⟨x_c, hx_c_sub, hx_c⟩ := exists_mapClusterPt_szoSeq hf₀ h hx₀ hsub hM hμ
  have hmin := isMinOn_of_mapClusterPt hf₀ hf_conv h hx₀ hsub hM hμ hcq_ex hx_c
  have hlim := (tendsto_obj_szoSeq_of_mapClusterPt hf₀ h hx₀ hsub hM hμ hx_c).1
  have hval_eq : f₀ x_c = sInf (f₀ '' szoFeasibleSet f) := by
    refine le_antisymm (le_csInf (hsub.nonempty_szoFeasibleSet.image f₀) ?_)
      (csInf_le (bddBelow_image_szoFeasibleSet h.continuous_obj h.continuous_constraint hsub)
        (mem_image_of_mem f₀ hx_c_sub.1))
    rintro _ ⟨y, hy, rfl⟩
    exact isMinOn_iff.mp hmin y hy
  rwa [hval_eq] at hlim

/-- **Global optimality of all accumulation points under global convexity:** when every
constraint $f_i$ is globally convex on $\mathbb{R}^d$, Slater's strict feasibility condition
automatically implies `HasNonzeroActiveGradients f x_c`, so every accumulation point $x_c$ of
`szoSeq` is a global minimizer of $f_0$ over $\Omega$. -/
theorem isMinOn_of_mapClusterPt_of_convex
    {x₀ x_c : EuclideanSpace ℝ (Fin d)} {μ β : ℝ}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ)
    (hx_c : MapClusterPt x_c atTop (szoSeq f₀ f L M μ x₀)) :
    IsMinOn f₀ (szoFeasibleSet f) x_c :=
  isMinOn_of_mapClusterPt_of_hasNonzeroActiveGradients hf₀ hf_conv h hx₀ hsub hM hμ hx_c
    (hasNonzeroActiveGradients_of_convex_of_isStrictlyFeasible hf_conv
      (fun i ↦ h.differentiable_constraint i x_c) hx₀)

/-- **Objective convergence to the constrained minimum under global convexity:** when every
constraint $f_i$ is globally convex on $\mathbb{R}^d$, `HasNonzeroActiveGradients` holds
automatically at any accumulation point of `szoSeq`, so $\{f_0(x_k)\}_{k \ge 0}$ converges to
$\inf_{x \in \Omega} f_0(x)$. -/
theorem tendsto_obj_szoSeq_sInf_of_convex
    {x₀ : EuclideanSpace ℝ (Fin d)} {μ β : ℝ}
    (hf₀ : ConvexOn ℝ Set.univ f₀) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M) (hx₀ : IsStrictlyFeasible f x₀)
    (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i) (hμ : 0 < μ) :
    Tendsto (fun k ↦ f₀ (szoSeq f₀ f L M μ x₀ k)) atTop
      (𝓝 (sInf (f₀ '' szoFeasibleSet f))) := by
  obtain ⟨x_c₀, _, hx_c₀⟩ := exists_mapClusterPt_szoSeq hf₀ h hx₀ hsub hM hμ
  exact tendsto_obj_szoSeq_sInf hf₀ hf_conv h hx₀ hsub hM hμ
    ⟨x_c₀, hx_c₀, hasNonzeroActiveGradients_of_convex_of_isStrictlyFeasible hf_conv
      (fun i ↦ h.differentiable_constraint i x_c₀) hx₀⟩

end GlobalOptimality

/-! ### 4. Approximate KKT bound for terminated subproblem KKT pairs -/

section SubproblemApproxKKT

variable {d m : ℕ} [NeZero d] [NeZero m]
  {f₀ : EuclideanSpace ℝ (Fin d) → ℝ} {f : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {L₀ : ℝ} {L : Fin m → ℝ} {M₀ : ℝ} {M : Fin m → ℝ}

/-- **Approximate KKT guarantee from QCQP subproblem KKT conditions:** if $(x_{k+1}, \lambda)$
satisfies the first-order KKT conditions of the step-$k$ proximal QCQP subproblem
$\min_{x \in \mathcal{S}(x_k)} f_0(x) + \mu \|x - x_k\|^2$ and $\|x_{k+1} - x_k\| \le \xi$, then
$(x_{k+1}, \lambda)$ is an $\eta$-approximate KKT pair (`IsApproxKKTPoint`) for the original
constrained problem with an explicit tolerance $\eta$ controlled by $\xi$ and $\nu_k^*$. -/
theorem isApproxKKTPoint_of_subproblem_isSzoKKTPoint
    {x_k x_next : EuclideanSpace ℝ (Fin d)} {lam : Fin m → ℝ} {μ ξ : ℝ} {k : ℕ}
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx_k : IsStrictlyFeasible f x_k)
    (hμ : 0 < μ) (hstep : ‖x_next - x_k‖ ≤ ξ)
    (hsub_feas : x_next ∈ szoIterSafeSet L M f k x_k)
    (hlam_nn : ∀ i, 0 ≤ lam i)
    (hstat : gradient f₀ x_next + (2 * μ) • (x_next - x_k) +
      ∑ i, lam i • (forwardFDGrad (szoIterStep f (maxLipConst L) k x_k) (f i) x_k +
        (4 * M i) • (x_next - x_k)) = 0)
    (hcompl : ∀ i, lam i * szoQuadApprox (szoIterStep f (maxLipConst L) k x_k)
      (M i) (f i) x_k x_next = 0) :
    let ν_k := szoIterStep f (maxLipConst L) k x_k
    let η_stat := 2 * μ * ξ +
      ∑ i, lam i * (√(d : ℝ) * M i / 2 * ν_k + 5 * M i * ξ)
    let η_comp := Finset.univ.sup' Finset.univ_nonempty fun i ↦
      lam i * (√(d : ℝ) * M i / 2 * ν_k * ξ + 5 / 2 * M i * ξ ^ 2)
    IsApproxKKTPoint f₀ f (max η_stat η_comp) x_next lam := by
  intro ν_k η_stat η_comp
  have hμ_nn : 0 ≤ μ := hμ.le
  have hξ_nn : 0 ≤ ξ := (norm_nonneg _).trans hstep
  have hν_nn : 0 ≤ ν_k := szoIterStep_nonneg k hx_k.mem_szoFeasibleSet h.maxLipConst_nonneg
  have hM_nn : ∀ i, 0 ≤ M i := fun i ↦ h.constraint_smooth_nonneg i
  have hfeas_next : x_next ∈ szoFeasibleSet f :=
    szoIterSafeSet_subset_szoFeasibleSet k h hx_k hsub_feas
  have herr_bound : ∀ i : Fin m, ‖szoGradError ν_k (f i) x_k‖ ≤ √(d : ℝ) * M i / 2 * ν_k := by
    intro i
    rcases h.maxLipConst_nonneg.eq_or_lt with hL0 | hLpos
    · have hLi_le : L i ≤ 0 := hL0 ▸ le_maxLipConst L i
      have hLi0 : L i = 0 := le_antisymm hLi_le (h.constraint_lip_nonneg i)
      have hconst : ∀ y, f i y = f i x_k := fun y ↦ by
        have hdist := (h.2.2.2 i).2.1 y x_k
        rw [hLi0, zero_mul] at hdist
        exact sub_eq_zero.mp (abs_nonpos_iff.mp hdist)
      have hgrad0 : gradient (f i) x_k = 0 := by
        have hfun : f i = fun _ ↦ f i x_k := funext hconst
        rw [hfun]
        have hfd : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin d) ↦ f i x_k) (innerSL ℝ 0) x_k := by
          simpa using hasFDerivAt_const (f i x_k) x_k
        simp [hfd.hasGradientAt.gradient]
      have hν0 : ν_k = 0 := by
        dsimp only [ν_k]; rw [← hL0, szoIterStep_zero_lip]
      rw [hν0, szoGradError_zero_step, hgrad0, neg_zero, norm_zero, mul_zero]
    · exact norm_szoGradError_le h (szoIterStep_pos k hx_k hLpos) i x_k
  rw [isApproxKKTPoint_iff]
  refine ⟨hfeas_next, hlam_nn, ?_, ?_⟩
  · have hdiff_eq : gradient f₀ x_next + ∑ i, lam i • gradient (f i) x_next =
        -(2 * μ) • (x_next - x_k) +
          ∑ i, lam i • (gradient (f i) x_next -
            (forwardFDGrad ν_k (f i) x_k + (4 * M i) • (x_next - x_k))) := by
      have hsum_eq : ∑ i, lam i • gradient (f i) x_next =
          ∑ i, lam i • (forwardFDGrad ν_k (f i) x_k + (4 * M i) • (x_next - x_k)) +
            ∑ i, lam i • (gradient (f i) x_next -
              (forwardFDGrad ν_k (f i) x_k + (4 * M i) • (x_next - x_k))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← smul_add, add_sub_cancel]
      have h0 : gradient f₀ x_next + (2 * μ) • (x_next - x_k) +
          ∑ i, lam i • (forwardFDGrad ν_k (f i) x_k + (4 * M i) • (x_next - x_k)) = 0 := hstat
      rw [hsum_eq, ← add_zero (-(2 * μ) • (x_next - x_k) +
          ∑ i, lam i • (gradient (f i) x_next -
            (forwardFDGrad ν_k (f i) x_k + (4 * M i) • (x_next - x_k)))), ← h0]
      abel_nf
      simp; abel
    have hgrad_err : ∀ i : Fin m,
        ‖gradient (f i) x_next - (forwardFDGrad ν_k (f i) x_k + (4 * M i) • (x_next - x_k))‖ ≤
          √(d : ℝ) * M i / 2 * ν_k + 5 * M i * ξ := by
      intro i
      have hsplit : gradient (f i) x_next -
          (forwardFDGrad ν_k (f i) x_k + (4 * M i) • (x_next - x_k)) =
          (gradient (f i) x_next - gradient (f i) x_k) -
            szoGradError ν_k (f i) x_k - (4 * M i) • (x_next - x_k) := by
        rw [szoGradError_def]; abel
      have h1 : ‖gradient (f i) x_next - gradient (f i) x_k‖ ≤ M i * ‖x_next - x_k‖ :=
        h.norm_gradient_constraint_sub_le i x_next x_k
      have h2 : ‖szoGradError ν_k (f i) x_k‖ ≤ √(d : ℝ) * M i / 2 * ν_k := herr_bound i
      have h3 : ‖(4 * M i) • (x_next - x_k)‖ = 4 * M i * ‖x_next - x_k‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by have := hM_nn i; positivity)]
      have htri : ‖(gradient (f i) x_next - gradient (f i) x_k) -
          szoGradError ν_k (f i) x_k - (4 * M i) • (x_next - x_k)‖ ≤
          ‖gradient (f i) x_next - gradient (f i) x_k‖ +
            ‖szoGradError ν_k (f i) x_k‖ + ‖(4 * M i) • (x_next - x_k)‖ := by
        linarith [norm_sub_le (gradient (f i) x_next - gradient (f i) x_k -
            szoGradError ν_k (f i) x_k) ((4 * M i) • (x_next - x_k)),
          norm_sub_le (gradient (f i) x_next - gradient (f i) x_k) (szoGradError ν_k (f i) x_k)]
      have hMi := hM_nn i
      rw [hsplit]
      nlinarith
    calc
      ‖gradient f₀ x_next + ∑ i, lam i • gradient (f i) x_next‖
        ≤ ‖-(2 * μ) • (x_next - x_k)‖ +
            ‖∑ i, lam i • (gradient (f i) x_next -
              (forwardFDGrad ν_k (f i) x_k + (4 * M i) • (x_next - x_k)))‖ := by
          rw [hdiff_eq]; exact norm_add_le _ _
      _ ≤ 2 * μ * ‖x_next - x_k‖ +
            ∑ i, lam i * ‖gradient (f i) x_next -
              (forwardFDGrad ν_k (f i) x_k + (4 * M i) • (x_next - x_k))‖ := by
          refine add_le_add ?_ ?_
          · rw [norm_smul, norm_neg, Real.norm_of_nonneg (mul_nonneg (by norm_num) hμ_nn)]
          · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            rw [norm_smul, Real.norm_of_nonneg (hlam_nn i)]
      _ ≤ η_stat := by
          dsimp only [η_stat]
          refine add_le_add (by nlinarith) (Finset.sum_le_sum fun i _ ↦ ?_)
          exact mul_le_mul_of_nonneg_left (hgrad_err i) (hlam_nn i)
      _ ≤ max η_stat η_comp := le_max_left _ _
  · intro i
    have hval_err : |f i x_next - szoQuadApprox ν_k (M i) (f i) x_k x_next| ≤
        √(d : ℝ) * M i / 2 * ν_k * ξ + 5 / 2 * M i * ξ ^ 2 := by
      have hmv := (h.hasLipschitzGrad_constraint i).abs_sub_sub_inner_le x_k x_next
      have hsplit : f i x_next - szoQuadApprox ν_k (M i) (f i) x_k x_next =
          (f i x_next - f i x_k - ⟪gradient (f i) x_k, x_next - x_k⟫) -
            ⟪szoGradError ν_k (f i) x_k, x_next - x_k⟫ -
            2 * M i * ‖x_next - x_k‖ ^ 2 := by
        rw [szoQuadApprox_def, szoGradError_def, inner_sub_left]; ring
      have herr1 : |⟪szoGradError ν_k (f i) x_k, x_next - x_k⟫| ≤
          (√(d : ℝ) * M i / 2 * ν_k) * ‖x_next - x_k‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (herr_bound i) (norm_nonneg _))
      have htri : |f i x_next - szoQuadApprox ν_k (M i) (f i) x_k x_next| ≤
          |f i x_next - f i x_k - ⟪gradient (f i) x_k, x_next - x_k⟫| +
            |⟪szoGradError ν_k (f i) x_k, x_next - x_k⟫| +
            |2 * M i * ‖x_next - x_k‖ ^ 2| := by
        rw [hsplit]
        linarith [abs_sub (f i x_next - f i x_k - ⟪gradient (f i) x_k, x_next - x_k⟫ -
            ⟪szoGradError ν_k (f i) x_k, x_next - x_k⟫) (2 * M i * ‖x_next - x_k‖ ^ 2),
          abs_sub (f i x_next - f i x_k - ⟪gradient (f i) x_k, x_next - x_k⟫)
            ⟪szoGradError ν_k (f i) x_k, x_next - x_k⟫]
      have hMi := hM_nn i
      have habs_quad : |2 * M i * ‖x_next - x_k‖ ^ 2| = 2 * M i * ‖x_next - x_k‖ ^ 2 :=
        abs_of_nonneg (by positivity)
      have hsq_le : ‖x_next - x_k‖ ^ 2 ≤ ξ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hstep 2
      have hlin_le : (√(d : ℝ) * M i / 2 * ν_k) * ‖x_next - x_k‖ ≤
          √(d : ℝ) * M i / 2 * ν_k * ξ := by
        have : 0 ≤ √(d : ℝ) * M i / 2 * ν_k := by positivity
        nlinarith
      nlinarith
    have hprod_eq : lam i * f i x_next =
        lam i * (f i x_next - szoQuadApprox ν_k (M i) (f i) x_k x_next) := by
      have hc := hcompl i; linarith
    calc
      |lam i * f i x_next|
        = lam i * |f i x_next - szoQuadApprox ν_k (M i) (f i) x_k x_next| := by
          rw [hprod_eq, abs_mul, abs_of_nonneg (hlam_nn i)]
      _ ≤ lam i * (√(d : ℝ) * M i / 2 * ν_k * ξ + 5 / 2 * M i * ξ ^ 2) :=
          mul_le_mul_of_nonneg_left hval_err (hlam_nn i)
      _ ≤ η_comp := Finset.le_sup'
          (fun j ↦ lam j * (√(d : ℝ) * M j / 2 * ν_k * ξ + 5 / 2 * M j * ξ ^ 2))
          (Finset.mem_univ i)
      _ ≤ max η_stat η_comp := le_max_right _ _

/-- **Approximate KKT guarantee at the terminated SZO-QQ output:** specializing
`isApproxKKTPoint_of_subproblem_isSzoKKTPoint` to the stopping index
$K = \mathrm{szoStoppingIter}(f_0, f, L, M, \mu, x_0, \xi)$ and terminated iterate
$\tilde{x} = \mathrm{szoOutput}(f_0, f, L, M, \mu, x_0, \xi) = x_{K+1}$, any multiplier vector
$\lambda \ge 0$ forming a KKT pair $(\tilde{x}, \lambda)$ for the step-$K$ proximal QCQP
subproblem yields an $\eta$-approximate KKT pair for the original problem. -/
theorem isApproxKKTPoint_szoOutput_of_subproblem_isSzoKKTPoint
    {x₀ : EuclideanSpace ℝ (Fin d)} {lam : Fin m → ℝ} {μ β ξ : ℝ}
    (hf₀ : ConvexOn ℝ Set.univ f₀)
    (h : HasSmoothnessBounds f₀ f L₀ L M₀ M)
    (hx₀ : IsStrictlyFeasible f x₀)
    (hsub : HasBoundedSublevel f₀ f x₀ β)
    (hM : ∀ i, infSmoothConstOn (szoFeasibleSet f) (f i) < M i)
    (hμ : 0 < μ) (hξ : 0 < ξ)
    (hlam_nn : ∀ i, 0 ≤ lam i)
    (hstat : gradient f₀ (szoOutput f₀ f L M μ x₀ ξ) +
      (2 * μ) • (szoOutput f₀ f L M μ x₀ ξ -
        szoSeq f₀ f L M μ x₀ (szoStoppingIter f₀ f L M μ x₀ ξ)) +
      ∑ i, lam i • (forwardFDGrad (szoIterStep f (maxLipConst L)
        (szoStoppingIter f₀ f L M μ x₀ ξ)
        (szoSeq f₀ f L M μ x₀ (szoStoppingIter f₀ f L M μ x₀ ξ))) (f i)
        (szoSeq f₀ f L M μ x₀ (szoStoppingIter f₀ f L M μ x₀ ξ)) +
        (4 * M i) • (szoOutput f₀ f L M μ x₀ ξ -
          szoSeq f₀ f L M μ x₀ (szoStoppingIter f₀ f L M μ x₀ ξ))) = 0)
    (hcompl : ∀ i, lam i * szoQuadApprox (szoIterStep f (maxLipConst L)
      (szoStoppingIter f₀ f L M μ x₀ ξ)
      (szoSeq f₀ f L M μ x₀ (szoStoppingIter f₀ f L M μ x₀ ξ)))
      (M i) (f i) (szoSeq f₀ f L M μ x₀ (szoStoppingIter f₀ f L M μ x₀ ξ))
      (szoOutput f₀ f L M μ x₀ ξ) = 0) :
    let ν_k := szoIterStep f (maxLipConst L) (szoStoppingIter f₀ f L M μ x₀ ξ)
      (szoSeq f₀ f L M μ x₀ (szoStoppingIter f₀ f L M μ x₀ ξ))
    let η_stat := 2 * μ * ξ +
      ∑ i, lam i * (√(d : ℝ) * M i / 2 * ν_k + 5 * M i * ξ)
    let η_comp := Finset.univ.sup' Finset.univ_nonempty fun i ↦
      lam i * (√(d : ℝ) * M i / 2 * ν_k * ξ + 5 / 2 * M i * ξ ^ 2)
    IsApproxKKTPoint f₀ f (max η_stat η_comp) (szoOutput f₀ f L M μ x₀ ξ) lam :=
  isApproxKKTPoint_of_subproblem_isSzoKKTPoint h
    (isStrictlyFeasible_szoSeq h hx₀ hM (szoStoppingIter f₀ f L M μ x₀ ξ))
    hμ
    (norm_szoOutput_sub_le hf₀ h hx₀ hsub hM hμ hξ)
    (szoNextPoint_mem_szoIterSafeSet f₀ L M μ (szoStoppingIter f₀ f L M μ x₀ ξ)
      (szoSeq_mem_szoFeasibleSet h hx₀ hM (szoStoppingIter f₀ f L M μ x₀ ξ)))
    hlam_nn hstat hcompl

end SubproblemApproxKKT

end Papers.arxiv_2211_02645

end
