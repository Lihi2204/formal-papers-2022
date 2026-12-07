module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liliaokeawawa Cothren, Gianluca Bianchin,
   Sarah Dean, Emiliano Dall'Anese, "Perception-Based Sampled-Data Optimization of Dynamical
   Systems", arXiv:2211.10020 (v3), https://arxiv.org/abs/2211.10020. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_10020.SampledTransient

/-!
# Local Positive Invariance and Observation Containment for Theorem 1

This module eliminates the a priori state-domain and perception-observation containment hypotheses
(`x(t) \in \mathcal{X}` inside `IsSampledClosedLoopSequence` and explicit `hQ_mem`) via a
topological exit-time Lyapunov barrier on thickened equilibrium sets
`\mathcal{X}_{eq} + \mathcal{B}_n(r_{\mathrm{tr}}) \subseteq \mathcal{X}_r \subseteq \mathcal{X}`,
proving Theorem 1 (Eq. (15), `main-corrected-2.tex:602–626`) with both scalar-objective Fréchet
gradients and derived local positive invariance from small thresholds `r_I, r_w, r_u, r_p > 0`.

## Main declarations

- `Papers.arxiv_2211_10020.schurNormFactor`,
  `Papers.arxiv_2211_10020.l2OpNorm_pow_le_of_vec_mul_le`,
  `Papers.arxiv_2211_10020.schurNormFactor_pos_and_exists_decay`: constructive Perron–Frobenius
  Schur overshoot constant `r_{M_1}` and power-decay bound.
- `Papers.arxiv_2211_10020.isOpen_thickenedEquilibriumSet`,
  `Papers.arxiv_2211_10020.isClosed_closedThickenedEquilibriumSet`,
  `Papers.arxiv_2211_10020.local_interval_barrier`: topological properties of thickened
  equilibrium sets and exit-time Lyapunov barrier on any compact sampling interval.
- `Papers.arxiv_2211_10020.exists_budget_thresholds`,
  `Papers.arxiv_2211_10020.sampled_closedLoop_local_invariance_of_budget`: derivation of
  `x_k \in \mathcal{X}_{\mathrm{tr}}`, `IsIntervalPlantFlow f X W`, and
  `q(x_k) \in Q \wedge \hat p(q(x_k)) \in X` from explicit Lyapunov/disturbance/error budgets.
- `Papers.arxiv_2211_10020.thm1_sampled_transient_bound_local_invariance_of_schur`,
  `Papers.arxiv_2211_10020.thm1_sampled_transient_bound_local_invariance`,
  `Papers.arxiv_2211_10020.thm1_sampled_transient_bound_local_invariance_smallInit`: Theorem 1
  under `IsSampledClosedLoopSequence f univ` and scalar objectives `\phi, \psi`, deriving all
  domain and observation containment from small `r_I, r_w, r_u, r_p > 0`.
-/

public section

open Set Filter Topology
open scoped Pointwise NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2211_10020

section SchurFactor

private lemma toEuclideanRectCLM_apply_zero_li (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    A.toEuclideanRectCLM v 0 = A 0 0 * v 0 + A 0 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma toEuclideanRectCLM_apply_one_li (A : Matrix (Fin 2) (Fin 2) ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    A.toEuclideanRectCLM v 1 = A 1 0 * v 0 + A 1 1 * v 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma matrix_pow_nonneg_li {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) : ∀ k : ℕ, ∀ i j, 0 ≤ (A ^ k) i j
  | 0, i, j => by by_cases h : i = j <;> simp [h]
  | k + 1, i, j => by
      rw [pow_succ']
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      exact add_nonneg (mul_nonneg (hA i 0) (matrix_pow_nonneg_li hA k 0 j))
        (mul_nonneg (hA i 1) (matrix_pow_nonneg_li hA k 1 j))

/-- Operator-norm power-decay bound for a non-negative `2 × 2` matrix from a positive
sub-eigenvector `v = (v₀, v₁)` satisfying `A v ≤ θ v` componentwise. -/
theorem l2OpNorm_pow_le_of_vec_mul_le {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {v₀ v₁ θ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : 0 < v₁) (hθ : 0 < θ)
    (hrow0 : A 0 0 * v₀ + A 0 1 * v₁ ≤ θ * v₀)
    (hrow1 : A 1 0 * v₀ + A 1 1 * v₁ ≤ θ * v₁) :
    ∀ k : ℕ,
      Matrix.l2OpNorm (A ^ k) ≤ (Real.sqrt 2 * (max v₀ v₁ / min v₀ v₁)) * θ ^ k := by
  let v : EuclideanSpace ℝ (Fin 2) := omegaVec v₀ v₁
  have hmul : ∀ (B C : Matrix (Fin 2) (Fin 2) ℝ) (u : EuclideanSpace ℝ (Fin 2)),
      (B * C).toEuclideanRectCLM u = B.toEuclideanRectCLM (C.toEuclideanRectCLM u) := by
    intro B C u
    ext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv_pow : ∀ k : ℕ, (A ^ k).toEuclideanRectCLM v 0 ≤ θ ^ k * v₀ ∧
      (A ^ k).toEuclideanRectCLM v 1 ≤ θ ^ k * v₁ := by
    intro k
    induction k with
    | zero =>
        have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanRectCLM v = v := by
          ext i; fin_cases i <;> simp
        simp only [pow_zero, one_mul, h1]
        exact ⟨le_of_eq (omegaVec_zero v₀ v₁), le_of_eq (omegaVec_one v₀ v₁)⟩
    | succ k ih =>
        rw [pow_succ', hmul, pow_succ']
        have h0_nn : 0 ≤ A 0 0 := hA 0 0
        have h1_nn : 0 ≤ A 0 1 := hA 0 1
        have h2_nn : 0 ≤ A 1 0 := hA 1 0
        have h3_nn : 0 ≤ A 1 1 := hA 1 1
        constructor
        · rw [toEuclideanRectCLM_apply_zero_li]
          have ha := mul_le_mul_of_nonneg_left ih.1 h0_nn
          have hb := mul_le_mul_of_nonneg_left ih.2 h1_nn
          have hθk : 0 ≤ θ ^ k := pow_nonneg (le_of_lt hθ) k
          calc A 0 0 * (A ^ k).toEuclideanRectCLM v 0 + A 0 1 * (A ^ k).toEuclideanRectCLM v 1
              ≤ A 0 0 * (θ ^ k * v₀) + A 0 1 * (θ ^ k * v₁) := add_le_add ha hb
            _ = (A 0 0 * v₀ + A 0 1 * v₁) * θ ^ k := by ring
            _ ≤ (θ * v₀) * θ ^ k := mul_le_mul_of_nonneg_right hrow0 hθk
            _ = θ * θ ^ k * v₀ := by ring
        · rw [toEuclideanRectCLM_apply_one_li]
          have ha := mul_le_mul_of_nonneg_left ih.1 h2_nn
          have hb := mul_le_mul_of_nonneg_left ih.2 h3_nn
          have hθk : 0 ≤ θ ^ k := pow_nonneg (le_of_lt hθ) k
          calc A 1 0 * (A ^ k).toEuclideanRectCLM v 0 + A 1 1 * (A ^ k).toEuclideanRectCLM v 1
              ≤ A 1 0 * (θ ^ k * v₀) + A 1 1 * (θ ^ k * v₁) := add_le_add ha hb
            _ = (A 1 0 * v₀ + A 1 1 * v₁) * θ ^ k := by ring
            _ ≤ (θ * v₁) * θ ^ k := mul_le_mul_of_nonneg_right hrow1 hθk
            _ = θ * θ ^ k * v₁ := by ring
  set vmin := min v₀ v₁
  set vmax := max v₀ v₁
  have hvmin_pos : 0 < vmin := lt_min hv₀ hv₁
  have hvmax_pos : 0 < vmax := lt_of_lt_of_le hv₀ (le_max_left v₀ v₁)
  intro k
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg (le_of_lt hvmax_pos)
      (le_of_lt hvmin_pos))) (pow_nonneg (le_of_lt hθ) k)) fun x ↦ ?_
  have hx_bound : ∀ j : Fin 2, |x j| ≤ (‖x‖ / vmin) * v j := by
    intro j
    have hj_le : |x j| ≤ ‖x‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j
    have hvj_ge : vmin ≤ v j := by
      fin_cases j
      · dsimp [vmin, v]; rw [omegaVec_zero]; exact min_le_left v₀ v₁
      · dsimp [vmin, v]; rw [omegaVec_one]; exact min_le_right v₀ v₁
    have h1 : 1 ≤ v j / vmin := (one_le_div hvmin_pos).mpr hvj_ge
    calc |x j| ≤ ‖x‖ := hj_le
      _ ≤ ‖x‖ * (v j / vmin) := le_mul_of_one_le_right (norm_nonneg x) h1
      _ = (‖x‖ / vmin) * v j := by ring
  have hcomp : ∀ i : Fin 2,
      |(A ^ k).toEuclideanRectCLM x i| ≤ (vmax / vmin) * θ ^ k * ‖x‖ := by
    intro i
    have hAk := matrix_pow_nonneg_li hA k
    have heq : (A ^ k).toEuclideanRectCLM x i =
        (A ^ k) i 0 * x 0 + (A ^ k) i 1 * x 1 := by
      fin_cases i
      · exact toEuclideanRectCLM_apply_zero_li (A ^ k) x
      · exact toEuclideanRectCLM_apply_one_li (A ^ k) x
    have h_abs : |(A ^ k).toEuclideanRectCLM x i| ≤
        (A ^ k) i 0 * |x 0| + (A ^ k) i 1 * |x 1| := by
      rw [heq]
      calc |(A ^ k) i 0 * x 0 + (A ^ k) i 1 * x 1|
          ≤ |(A ^ k) i 0 * x 0| + |(A ^ k) i 1 * x 1| := abs_add_le _ _
        _ = (A ^ k) i 0 * |x 0| + (A ^ k) i 1 * |x 1| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hAk i 0), abs_of_nonneg (hAk i 1)]
    have h_v_mul : (A ^ k) i 0 * |x 0| + (A ^ k) i 1 * |x 1| ≤
        (‖x‖ / vmin) * (A ^ k).toEuclideanRectCLM v i := by
      have heqv : (A ^ k).toEuclideanRectCLM v i =
          (A ^ k) i 0 * v 0 + (A ^ k) i 1 * v 1 := by
        fin_cases i
        · exact toEuclideanRectCLM_apply_zero_li (A ^ k) v
        · exact toEuclideanRectCLM_apply_one_li (A ^ k) v
      rw [heqv]
      have h0 := mul_le_mul_of_nonneg_left (hx_bound 0) (hAk i 0)
      have h1 := mul_le_mul_of_nonneg_left (hx_bound 1) (hAk i 1)
      linarith
    have h_pow_i : (A ^ k).toEuclideanRectCLM v i ≤ θ ^ k * vmax := by
      fin_cases i
      · exact le_trans (hv_pow k).1
          (mul_le_mul_of_nonneg_left (le_max_left v₀ v₁) (pow_nonneg (le_of_lt hθ) k))
      · exact le_trans (hv_pow k).2
          (mul_le_mul_of_nonneg_left (le_max_right v₀ v₁) (pow_nonneg (le_of_lt hθ) k))
    calc |(A ^ k).toEuclideanRectCLM x i|
        ≤ (‖x‖ / vmin) * (A ^ k).toEuclideanRectCLM v i := le_trans h_abs h_v_mul
      _ ≤ (‖x‖ / vmin) * (θ ^ k * vmax) :=
          mul_le_mul_of_nonneg_left h_pow_i (div_nonneg (norm_nonneg x) (le_of_lt hvmin_pos))
      _ = (vmax / vmin) * θ ^ k * ‖x‖ := by ring
  rw [← Real.sqrt_sq (norm_nonneg ((A ^ k).toEuclideanRectCLM x)),
    ← Real.sqrt_sq (mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (div_nonneg (le_of_lt hvmax_pos) (le_of_lt hvmin_pos))) (pow_nonneg (le_of_lt hθ) k))
      (norm_nonneg x))]
  apply Real.sqrt_le_sqrt
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  have hsq0 : ((A ^ k).toEuclideanRectCLM x 0) ^ 2 ≤ ((vmax / vmin) * θ ^ k * ‖x‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcomp 0) 2
  have hsq1 : ((A ^ k).toEuclideanRectCLM x 1) ^ 2 ≤ ((vmax / vmin) * θ ^ k * ‖x‖) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hcomp 1) 2
  have h_norm_sq :
      ‖(A ^ k).toEuclideanRectCLM x 0‖ ^ 2 + ‖(A ^ k).toEuclideanRectCLM x 1‖ ^ 2 =
        ((A ^ k).toEuclideanRectCLM x 0) ^ 2 + ((A ^ k).toEuclideanRectCLM x 1) ^ 2 := by
    simp [Real.norm_eq_abs]
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  calc ‖(A ^ k).toEuclideanRectCLM x 0‖ ^ 2 + ‖(A ^ k).toEuclideanRectCLM x 1‖ ^ 2
      = ((A ^ k).toEuclideanRectCLM x 0) ^ 2 + ((A ^ k).toEuclideanRectCLM x 1) ^ 2 := h_norm_sq
    _ ≤ ((vmax / vmin) * θ ^ k * ‖x‖) ^ 2 + ((vmax / vmin) * θ ^ k * ‖x‖) ^ 2 :=
        add_le_add hsq0 hsq1
    _ = 2 * ((vmax / vmin) * θ ^ k * ‖x‖) ^ 2 := by ring
    _ = Real.sqrt 2 ^ 2 * ((vmax / vmin) * θ ^ k * ‖x‖) ^ 2 := by rw [hsqrt2_sq]
    _ = (Real.sqrt 2 * (vmax / vmin) * θ ^ k * ‖x‖) ^ 2 := by ring

/-- Constructive Schur overshoot bound
`r_{M_1} = \sqrt{2} \max(1, v_1) / \min(1, v_1)` from the Perron–Frobenius eigenvector
construction in `exists_l2OpNorm_pow_le_of_nonneg_trace_lt_one_add_det`. -/
noncomputable def schurNormFactor (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  let δ := ((1 - A 0 0) * (1 - A 1 1) - A 0 1 * A 1 0) / (2 * (A 0 1 + 1))
  let v₁ := (A 1 0 + δ) / (1 - A 1 1)
  Real.sqrt 2 * (max 1 v₁ / min 1 v₁)

theorem schurNormFactor_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    schurNormFactor A =
      let δ := ((1 - A 0 0) * (1 - A 1 1) - A 0 1 * A 1 0) / (2 * (A 0 1 + 1))
      let v₁ := (A 1 0 + δ) / (1 - A 1 1)
      Real.sqrt 2 * (max 1 v₁ / min 1 v₁) := by
  rfl

/-- For every non-negative `2 × 2` matrix `A` with `A_{11} < 1` and `\mathrm{tr}(A) < 1 + \det(A)`,
`schurNormFactor A > 0` and there exists `c \in (0, 1)` such that
`\|A^k\|_2 \le \mathrm{schurNormFactor}(A)\, c^k` for all `k`. -/
theorem schurNormFactor_pos_and_exists_decay
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (h11 : A 1 1 < 1) (htr : A.trace < 1 + A.det) :
    0 < schurNormFactor A ∧
      ∃ c ∈ Ioo (0 : ℝ) 1, ∀ k : ℕ, Matrix.l2OpNorm (A ^ k) ≤ schurNormFactor A * c ^ k := by
  set a := A 0 0
  set b := A 0 1
  set c₀ := A 1 0
  set d := A 1 1
  have hb0 : 0 ≤ b := hA 0 1
  have hc0 : 0 ≤ c₀ := hA 1 0
  have htr' : a + d < 1 + (a * d - b * c₀) := by
    simpa [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two, a, b, c₀, d] using htr
  have hgap : 0 < (1 - a) * (1 - d) - b * c₀ := by nlinarith
  have h1d_pos : 0 < 1 - d := sub_pos.mpr h11
  set δ := ((1 - a) * (1 - d) - b * c₀) / (2 * (b + 1))
  have hδ_pos : 0 < δ := div_pos hgap (by linarith)
  set v₁ : ℝ := (c₀ + δ) / (1 - d)
  have hv₁_pos : 0 < v₁ := div_pos (by linarith) h1d_pos
  have hrow0 : a * 1 + b * v₁ < 1 := by
    have hbδ : b * δ < (1 - a) * (1 - d) - b * c₀ := by
      have hfrac : b / (2 * (b + 1)) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      have heq : b * δ = (b / (2 * (b + 1))) * ((1 - a) * (1 - d) - b * c₀) := by
        dsimp [δ]; ring
      rw [heq]; nlinarith
    have hmul : b * (c₀ + δ) < (1 - a) * (1 - d) := by linarith
    have hdiv : b * v₁ < 1 - a := by
      dsimp [v₁]; rw [← mul_div_assoc, div_lt_iff₀ h1d_pos]; exact hmul
    linarith
  have hrow1 : c₀ * 1 + d * v₁ < v₁ := by
    have hnum : c₀ * (1 - d) + d * (c₀ + δ) < c₀ + δ := by nlinarith
    have hEq : c₀ * 1 + d * v₁ = (c₀ * (1 - d) + d * (c₀ + δ)) / (1 - d) := by
      have h1d_ne : 1 - d ≠ 0 := ne_of_gt h1d_pos
      dsimp [v₁]; field_simp [h1d_ne]
    rw [hEq]
    exact div_lt_div_of_pos_right hnum h1d_pos
  set θ := max (max (a * 1 + b * v₁) ((c₀ * 1 + d * v₁) / v₁)) (1 / 2)
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_right _ _)
  have hθ_lt : θ < 1 := by
    refine max_lt (max_lt hrow0 ?_) (by norm_num)
    exact (div_lt_one hv₁_pos).mpr hrow1
  have hrow0_le : A 0 0 * 1 + A 0 1 * v₁ ≤ θ * 1 := by
    have h1 : a * 1 + b * v₁ ≤ θ := le_trans (le_max_left _ _) (le_max_left _ _)
    simpa [a, b] using h1
  have hrow1_le : A 1 0 * 1 + A 1 1 * v₁ ≤ θ * v₁ := by
    have h1 : (c₀ * 1 + d * v₁) / v₁ ≤ θ := le_trans (le_max_right _ _) (le_max_left _ _)
    simpa [c₀, d] using (div_le_iff₀ hv₁_pos).mp h1
  have hr_pos : 0 < schurNormFactor A := by
    dsimp [schurNormFactor]
    have hvmin : 0 < min 1 v₁ := lt_min zero_lt_one hv₁_pos
    have hvmax : 0 < max 1 v₁ := lt_of_lt_of_le zero_lt_one (le_max_left 1 v₁)
    exact mul_pos (Real.sqrt_pos.mpr zero_lt_two) (div_pos hvmax hvmin)
  refine ⟨hr_pos, θ, ⟨hθ_pos, hθ_lt⟩, ?_⟩
  simpa [schurNormFactor, a, b, c₀, d, δ, v₁] using
    l2OpNorm_pow_le_of_vec_mul_le hA zero_lt_one hv₁_pos hθ_pos hrow0_le hrow1_le

end SchurFactor

section LocalInvariance

variable {E_x E_u E_w E_z : Type*}
  [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u] [CompleteSpace E_u]

omit [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
/-- The open thickened equilibrium neighborhood `\mathcal{X}_{eq} + \mathcal{B}_n(r)` is open
in any normed space. -/
theorem isOpen_thickenedEquilibriumSet (h : E_u → E_w → E_x) (U_c : Set E_u) (W_c : Set E_w)
    (r : ℝ) : IsOpen (thickenedEquilibriumSet h U_c W_c r) := by
  have h_eq : thickenedEquilibriumSet h U_c W_c r =
      ⋃ x_eq ∈ equilibriumSet h U_c W_c, Metric.ball x_eq r := by
    ext x
    simp only [mem_thickenedEquilibriumSet_iff, mem_iUnion, exists_prop, Metric.mem_ball,
      dist_eq_norm]
    constructor
    · rintro ⟨x_eq, hx_eq, y, hy, rfl⟩
      exact ⟨x_eq, hx_eq, by simpa [norm_sub_rev] using hy⟩
    · rintro ⟨x_eq, hx_eq, hx⟩
      exact ⟨x_eq, hx_eq, x - x_eq, hx, add_sub_cancel x_eq x⟩
  rw [h_eq]
  exact isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball

omit [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
/-- When `\mathcal{X}_{eq}` is compact, the closed thickened equilibrium neighborhood
`\mathcal{X}_{eq} + \mathcal{B}_n[r]` is closed in any normed space. -/
theorem isClosed_closedThickenedEquilibriumSet {h : E_u → E_w → E_x} {U_c : Set E_u}
    {W_c : Set E_w} (hXeq : IsCompact (equilibriumSet h U_c W_c)) (r : ℝ) :
    IsClosed (closedThickenedEquilibriumSet h U_c W_c r) := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq x hseq hx_lim
  choose a ha b hb hab using fun n ↦
    (mem_closedThickenedEquilibriumSet_iff.mp (hseq n))
  rcases hXeq.isSeqCompact ha with ⟨a_lim, ha_lim, φ, hφ_mono, ha_sub⟩
  have hb_lim : Tendsto (fun n ↦ b (φ n)) atTop (𝓝 (x - a_lim)) := by
    have hsub : (fun n ↦ b (φ n)) = fun n ↦ seq (φ n) - a (φ n) := by
      ext n
      exact eq_sub_of_add_eq' (hab (φ n))
    rw [hsub]
    exact (hx_lim.comp hφ_mono.tendsto_atTop).sub ha_sub
  have hb_mem : ‖x - a_lim‖ ≤ r := by
    have hnorm : Tendsto (fun n ↦ ‖b (φ n)‖) atTop (𝓝 ‖x - a_lim‖) := hb_lim.norm
    exact le_of_tendsto hnorm (Eventually.of_forall fun n ↦ hb (φ n))
  exact mem_closedThickenedEquilibriumSet_iff.mpr
    ⟨a_lim, ha_lim, x - a_lim, hb_mem, add_sub_cancel a_lim x⟩

omit [CompleteSpace E_x] [CompleteSpace E_u] in
/-- **Topological exit-time Lyapunov barrier**: along a constant-input solution `x` on
`[t₀, t₁]` starting inside `\mathcal{X}_{eq} + \mathcal{B}_n(r_{\mathrm{tr}})`, if the initial
Lyapunov value and disturbance budget satisfy
`W(t₀) / \sqrt{d_1} + \sqrt{(t_1 - t_0) / d_1} \sqrt{\sigma_w(\bar w)} < r_{\mathrm{tr}}` and
`\mathcal{X}_{eq} + \mathcal{B}_n[r_{\mathrm{tr}}] \subseteq X`, then the entire trajectory
segment remains in `\mathcal{X}_{eq} + \mathcal{B}_n(r_{\mathrm{tr}}) \subseteq X` without
assuming domain containment a priori. -/
theorem local_interval_barrier
    [NormedAddCommGroup E_w] [NormedSpace ℝ E_w]
    {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U U_c : Set E_u} {W W_c : Set E_w}
    {h : E_u → E_w → E_x} {V : E_x → E_u → E_w → ℝ}
    {d₁ d₂ d₃ w_bar r_tr t₀ t₁ : ℝ} {σ_w : ℝ → ℝ}
    {u : E_u} {x : ℝ → E_x} {w w' : ℝ → E_w}
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    (hXeq : IsCompact (equilibriumSet h U_c W_c))
    (hUc_sub : U_c ⊆ U) (hWc_sub : W_c ⊆ W)
    (hsub_X : closedThickenedEquilibriumSet h U_c W_c r_tr ⊆ X)
    (ht : t₀ ≤ t₁) (hw_bar : 0 ≤ w_bar)
    (hu : u ∈ U_c) (hx_cont : ContinuousOn x (Icc t₀ t₁))
    (hw_cont : ContinuousOn w (Icc t₀ t₁))
    (hw_mem : ∀ s ∈ Icc t₀ t₁, w s ∈ W_c)
    (hw_deriv : ∀ s ∈ Ioo t₀ t₁, HasDerivAt w (w' s) s)
    (hw_bound : ∀ s ∈ Ioo t₀ t₁, ‖w' s‖ ≤ w_bar)
    (hx_deriv : ∀ s ∈ Ioo t₀ t₁, HasDerivAt x (f (x s) u (w s)) s)
    (hx0 : x t₀ ∈ thickenedEquilibriumSet h U_c W_c r_tr)
    (hbudget : Real.sqrt (V (x t₀ - h u (w t₀)) u (w t₀)) / Real.sqrt d₁ +
      Real.sqrt ((t₁ - t₀) / d₁) * Real.sqrt (σ_w w_bar) < r_tr) :
    ∀ s ∈ Icc t₀ t₁, x s ∈ thickenedEquilibriumSet h U_c W_c r_tr := by
  by_contra hnot
  push Not at hnot
  let B₀ := thickenedEquilibriumSet h U_c W_c r_tr
  let B₁ := closedThickenedEquilibriumSet h U_c W_c r_tr
  let S : Set ℝ := {s ∈ Icc t₀ t₁ | x s ∉ B₀}
  have hS_ne : S.Nonempty := hnot
  have hS_closed : IsClosed S := by
    have h_eq : S = Icc t₀ t₁ ∩ x ⁻¹' B₀ᶜ := rfl
    rw [h_eq]
    exact hx_cont.preimage_isClosed_of_isClosed isClosed_Icc
      (isOpen_thickenedEquilibriumSet h U_c W_c r_tr).isClosed_compl
  have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1⟩
  let t_star := sInf S
  have ht_star_mem : t_star ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht_star_Icc : t_star ∈ Icc t₀ t₁ := ht_star_mem.1
  have hx_t_star_not : x t_star ∉ B₀ := ht_star_mem.2
  have ht₀_lt : t₀ < t_star := by
    refine lt_of_le_of_ne ht_star_Icc.1 ?_
    intro heq
    apply hx_t_star_not
    rwa [← heq]
  have h_ico_sub : ∀ s ∈ Ico t₀ t_star, x s ∈ B₀ := by
    intro s hs
    by_contra hs_not
    have hs_mem : s ∈ S := ⟨⟨hs.1, le_trans (le_of_lt hs.2) ht_star_Icc.2⟩, hs_not⟩
    exact absurd (csInf_le hS_bdd hs_mem) (not_le_of_gt hs.2)
  have hx_t_star_closed : x t_star ∈ B₁ := by
    have hIcc_sub : Icc t₀ t_star ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht_star_Icc.2
    have hcont_at : ContinuousWithinAt x (Icc t₀ t_star) t_star :=
      (hx_cont.mono hIcc_sub) t_star (right_mem_Icc.mpr (le_of_lt ht₀_lt))
    have htend : Tendsto x (𝓝[Ico t₀ t_star] t_star) (𝓝 (x t_star)) :=
      hcont_at.tendsto.mono_left (nhdsWithin_mono t_star Ico_subset_Icc_self)
    have hne_bot : (𝓝[Ico t₀ t_star] t_star).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (ne_of_lt ht₀_lt)]
      exact right_mem_Icc.mpr (le_of_lt ht₀_lt)
    have hev : ∀ᶠ s in 𝓝[Ico t₀ t_star] t_star, x s ∈ B₁ := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact thickenedEquilibriumSet_subset_closedThickenedEquilibriumSet le_rfl (h_ico_sub s hs)
    exact (isClosed_closedThickenedEquilibriumSet hXeq r_tr).mem_of_tendsto htend hev
  have hx_Icc_B₁ : ∀ s ∈ Icc t₀ t_star, x s ∈ B₁ := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hlt
    · exact hx_t_star_closed
    · exact thickenedEquilibriumSet_subset_closedThickenedEquilibriumSet le_rfl
        (h_ico_sub s ⟨hs.1, hlt⟩)
  rcases isPlantLyapunovFunction_iff.mp hV with ⟨hd₁, _, hd₃, hσ, _, hquad, hlyap⟩
  have hIcc_sub : Icc t₀ t_star ⊆ Icc t₀ t₁ := Icc_subset_Icc_right ht_star_Icc.2
  have hIoo_sub : Ioo t₀ t_star ⊆ Ioo t₀ t₁ :=
    fun _ hs ↦ ⟨hs.1, lt_of_lt_of_le hs.2 ht_star_Icc.2⟩
  rcases hlyap (le_of_lt ht₀_lt) (hUc_sub hu) (hx_cont.mono hIcc_sub) (hw_cont.mono hIcc_sub)
      (fun s hs ↦ ⟨hsub_X (hx_Icc_B₁ s hs), hWc_sub (hw_mem s (hIcc_sub hs))⟩)
      (fun s hs ↦ ⟨hx_deriv s (hIoo_sub hs), hw_deriv s (hIoo_sub hs)⟩) with
    ⟨hv_cont, v', hv_all⟩
  have hVt := lyapunov_diff_ineq_interval_bound hd₃ hσ (le_of_lt ht₀_lt) hw_bar hv_cont
    (fun s hs ↦ (hv_all s hs).1) (fun s hs ↦ (hv_all s hs).2)
    (fun s hs ↦ hw_bound s (hIoo_sub hs))
  have hx0_X : x t₀ ∈ X := hsub_X (hx_Icc_B₁ t₀ (left_mem_Icc.mpr (le_of_lt ht₀_lt)))
  have hw0_W : w t₀ ∈ W := hWc_sub (hw_mem t₀ (left_mem_Icc.mpr ht))
  have hV0_nonneg : 0 ≤ V (x t₀ - h u (w t₀)) u (w t₀) :=
    le_trans (mul_nonneg (le_of_lt hd₁) (sq_nonneg _))
      (hquad (x t₀) hx0_X u (hUc_sub hu) (w t₀) hw0_W).1
  have hexp_le : Real.exp (-d₃ * (t_star - t₀)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [le_of_lt ht₀_lt]
  have hV_star_le : d₁ * ‖x t_star - h u (w t_star)‖ ^ 2 ≤
      V (x t₀ - h u (w t₀)) u (w t₀) + (t₁ - t₀) * σ_w w_bar := by
    have hq_star := (hquad (x t_star) (hsub_X hx_t_star_closed) u (hUc_sub hu) (w t_star)
      (hWc_sub (hw_mem t_star ht_star_Icc))).1
    have h_exp : V (x t₀ - h u (w t₀)) u (w t₀) * Real.exp (-d₃ * (t_star - t₀)) ≤
        V (x t₀ - h u (w t₀)) u (w t₀) := by
      simpa using mul_le_mul_of_nonneg_left hexp_le hV0_nonneg
    have h_dt : (t_star - t₀) * σ_w w_bar ≤ (t₁ - t₀) * σ_w w_bar :=
      mul_le_mul_of_nonneg_right (sub_le_sub_right ht_star_Icc.2 t₀) (hσ.nonneg hw_bar)
    linarith
  have hnorm_star : ‖x t_star - h u (w t_star)‖ < r_tr := by
    have hsq_div : ‖x t_star - h u (w t_star)‖ ^ 2 ≤
        V (x t₀ - h u (w t₀)) u (w t₀) / d₁ + ((t₁ - t₀) / d₁) * σ_w w_bar := by
      have h1 := (div_le_div_iff_of_pos_right hd₁).mpr hV_star_le
      rw [mul_div_cancel_left₀ _ (ne_of_gt hd₁), add_div] at h1
      have h_eq : (t₁ - t₀) * σ_w w_bar / d₁ = ((t₁ - t₀) / d₁) * σ_w w_bar := by ring
      linarith
    have hA : 0 ≤ V (x t₀ - h u (w t₀)) u (w t₀) / d₁ :=
      div_nonneg hV0_nonneg (le_of_lt hd₁)
    have hB : 0 ≤ ((t₁ - t₀) / d₁) * σ_w w_bar :=
      mul_nonneg (div_nonneg (sub_nonneg.mpr ht) (le_of_lt hd₁)) (hσ.nonneg hw_bar)
    have hsqrt_le : ‖x t_star - h u (w t_star)‖ ≤
        Real.sqrt (V (x t₀ - h u (w t₀)) u (w t₀)) / Real.sqrt d₁ +
          Real.sqrt ((t₁ - t₀) / d₁) * Real.sqrt (σ_w w_bar) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      calc Real.sqrt (‖x t_star - h u (w t_star)‖ ^ 2)
          ≤ Real.sqrt
              (V (x t₀ - h u (w t₀)) u (w t₀) / d₁ + ((t₁ - t₀) / d₁) * σ_w w_bar) :=
            Real.sqrt_le_sqrt hsq_div
        _ ≤ Real.sqrt (V (x t₀ - h u (w t₀)) u (w t₀) / d₁) +
              Real.sqrt (((t₁ - t₀) / d₁) * σ_w w_bar) := by
            rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
            apply Real.sqrt_le_sqrt
            have hcross : 0 ≤ 2 * Real.sqrt (V (x t₀ - h u (w t₀)) u (w t₀) / d₁) *
                Real.sqrt (((t₁ - t₀) / d₁) * σ_w w_bar) := by positivity
            rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
            linarith
        _ = Real.sqrt (V (x t₀ - h u (w t₀)) u (w t₀)) / Real.sqrt d₁ +
              Real.sqrt ((t₁ - t₀) / d₁) * Real.sqrt (σ_w w_bar) := by
            rw [Real.sqrt_div hV0_nonneg,
              Real.sqrt_mul (div_nonneg (sub_nonneg.mpr ht) (le_of_lt hd₁))]
    exact lt_of_le_of_lt hsqrt_le hbudget
  apply hx_t_star_not
  exact mem_thickenedEquilibriumSet_iff.mpr
    ⟨h u (w t_star),
      mem_equilibriumSet_iff.mpr ⟨u, hu, w t_star, hw_mem t_star ht_star_Icc, rfl⟩,
      x t_star - h u (w t_star), hnorm_star, add_sub_cancel _ _⟩

omit [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
/-- Perception observation containment `q(x) \in Q` and
`\hat p(q(x)) \in \mathcal{X}_r \subseteq X` for any state
`x \in \mathcal{X}_{eq} + \mathcal{B}_n(r_{\mathrm{tr}})` whenever
`q(\mathcal{X}_{\mathrm{tr}}) \subseteq Q` and
`r_{\mathrm{tr}} + e_{\mathrm{NN}} + \bar\varepsilon \le r`. -/
theorem mem_Q_and_p_hat_mem_X_of_mem_thickened [TopologicalSpace E_z]
    {X : Set E_x} {Q : Set E_z} {h : E_u → E_w → E_x} {U_c : Set E_u} {W_c : Set E_w}
    {q : E_x → E_z} {p p_hat : E_z → E_x} {r_tr r ε_bar e_NN : ℝ}
    (hp : IsPerceptionObservationPair X q p ε_bar)
    (hQ_sub : perceptionTrainingSet q h U_c W_c r_tr ⊆ Q)
    (hXr_sub : thickenedEquilibriumSet h U_c W_c r ⊆ X)
    (hNN : ∀ ζ ∈ Q, ‖p_hat ζ - p ζ‖ ≤ e_NN)
    (h_rad : r_tr + (e_NN + ε_bar) ≤ r)
    {x : E_x} (hx : x ∈ thickenedEquilibriumSet h U_c W_c r_tr) :
    q x ∈ Q ∧ p_hat (q x) ∈ X := by
  have hx_closed : x ∈ closedThickenedEquilibriumSet h U_c W_c r_tr :=
    thickenedEquilibriumSet_subset_closedThickenedEquilibriumSet le_rfl hx
  have hqx_mem : q x ∈ Q :=
    hQ_sub (mem_perceptionTrainingSet_iff.mpr ⟨x, hx_closed, rfl⟩)
  rcases mem_thickenedEquilibriumSet_iff.mp hx with ⟨x_eq, hx_eq, y, hy, rfl⟩
  have h_err : ‖p_hat (q (x_eq + y)) - (x_eq + y)‖ ≤ e_NN + ε_bar := by
    have hx_X : x_eq + y ∈ X := by
      have hy_r : ‖y‖ < r := by
        have hp0 : 0 ≤ e_NN := by
          have h1 := norm_nonneg (p_hat (q (x_eq + y)) - p (q (x_eq + y)))
          exact le_trans h1 (hNN _ hqx_mem)
        linarith [(isPerceptionObservationPair_iff.mp hp).1]
      exact hXr_sub (mem_thickenedEquilibriumSet_iff.mpr ⟨x_eq, hx_eq, y, hy_r, rfl⟩)
    exact perception_state_error_bound hp hNN hx_X hqx_mem
  have hp_mem : p_hat (q (x_eq + y)) ∈ thickenedEquilibriumSet h U_c W_c r := by
    refine mem_thickenedEquilibriumSet_iff.mpr
      ⟨x_eq, hx_eq, y + (p_hat (q (x_eq + y)) - (x_eq + y)), ?_, by abel⟩
    calc ‖y + (p_hat (q (x_eq + y)) - (x_eq + y))‖
        ≤ ‖y‖ + ‖p_hat (q (x_eq + y)) - (x_eq + y)‖ := norm_add_le _ _
      _ < r_tr + (e_NN + ε_bar) := add_lt_add_of_lt_of_le hy h_err
      _ ≤ r := h_rad
  exact ⟨hqx_mem, hXr_sub hp_mem⟩

omit [NormedAddCommGroup E_x] [InnerProductSpace ℝ E_x] [CompleteSpace E_x]
  [NormedAddCommGroup E_u] [InnerProductSpace ℝ E_u] [CompleteSpace E_u] in
/-- Choice of positive disturbance, optimizer-drift, perception-error, and initial-radius thresholds
`r_I, r_w, r_u, r_p > 0` satisfying a linear-plus-`\sqrt{\sigma_w}` Lyapunov budget `< gap` and
`r_I < r₀`, `r_I \le r_{\mathrm{tr}}`, `r_{\mathrm{tr}} + r_p \le r`. -/
theorem exists_budget_thresholds
    {r_M1 c_M1 d₁ τ norm_M₂ norm_M₃ r₀ r_tr r C_init gap : ℝ} {σ_w : ℝ → ℝ}
    (hr_M1 : 0 < r_M1) (hc_M1 : c_M1 ∈ Ico 0 1) (hd₁ : 0 < d₁) (hτ : 0 < τ)
    (hσ : ODE.IsClassK σ_w) (hM₂ : 0 ≤ norm_M₂) (hM₃ : 0 ≤ norm_M₃)
    (hr₀ : 0 < r₀) (hr_tr_pos : 0 < r_tr) (hr_tr_lt : r_tr < r)
    (hC_init : 0 ≤ C_init) (hgap : 0 < gap) :
    ∃ r_I > 0, ∃ r_w > 0, ∃ r_u > 0, ∃ r_p > 0,
      r_I < r₀ ∧ r_I ≤ r_tr ∧ r_tr + r_p ≤ r ∧
      ∀ {w_bar Δu_bar e_p : ℝ},
        0 ≤ w_bar → w_bar ≤ r_w → 0 ≤ Δu_bar → Δu_bar ≤ r_u →
        0 ≤ e_p → e_p ≤ r_p →
        (r_M1 * C_init / Real.sqrt d₁) * r_I +
          (r_M1 / (1 - c_M1)) * norm_M₂ * (Δu_bar + e_p) / Real.sqrt d₁ +
          ((r_M1 / (1 - c_M1)) * norm_M₃ / Real.sqrt d₁ + Real.sqrt (τ / d₁)) *
            Real.sqrt (σ_w w_bar) < gap := by
  let r_I := min (r₀ / 2) (min (r_tr / 2) (gap * Real.sqrt d₁ / (8 * (r_M1 * C_init + 1))))
  let r_u := gap * Real.sqrt d₁ * (1 - c_M1) / (8 * r_M1 * (norm_M₂ + 1))
  let r_p := min (r - r_tr) (gap * Real.sqrt d₁ * (1 - c_M1) / (8 * r_M1 * (norm_M₂ + 1)))
  have h1c : 0 < 1 - c_M1 := sub_pos.mpr hc_M1.2
  have hr_I_pos : 0 < r_I := by refine lt_min (by linarith) (lt_min (by linarith) ?_); positivity
  have hr_u_pos : 0 < r_u := by positivity
  have hr_p_pos : 0 < r_p := lt_min (sub_pos.mpr hr_tr_lt) (by positivity)
  let C_w := (r_M1 / (1 - c_M1)) * norm_M₃ / Real.sqrt d₁ + Real.sqrt (τ / d₁)
  have h_tend : Tendsto (fun x ↦ C_w * Real.sqrt (σ_w x)) (𝓝[Ici (0 : ℝ)] 0) (𝓝 0) := by
    have h0 : Tendsto σ_w (𝓝[Ici (0 : ℝ)] 0) (𝓝 (σ_w 0)) :=
      (hσ.continuousOn 0 (Set.mem_Ici.mpr le_rfl)).tendsto
    rw [hσ.map_zero] at h0
    have h1 : Tendsto (fun x ↦ C_w * Real.sqrt (σ_w x)) (𝓝[Ici (0 : ℝ)] 0)
        (𝓝 (C_w * Real.sqrt 0)) :=
      (continuous_const.mul Real.continuous_sqrt).continuousAt.tendsto.comp h0
    simpa using h1
  have h_ev : ∀ᶠ y in 𝓝[Ici (0 : ℝ)] 0, C_w * Real.sqrt (σ_w y) < gap / 4 :=
    h_tend (Iio_mem_nhds (by positivity))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
  rcases h_ev with ⟨δ, hδ_pos, hδ_prop⟩
  let r_w := δ / 2
  have hr_w_pos : 0 < r_w := half_pos hδ_pos
  have hCw_lt : C_w * Real.sqrt (σ_w r_w) < gap / 4 := by
    apply hδ_prop _ (le_of_lt hr_w_pos)
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_w_pos]
    exact half_lt_self hδ_pos
  have hrp_le : r_p ≤ r - r_tr := min_le_left _ _
  refine ⟨r_I, hr_I_pos, r_w, hr_w_pos, r_u, hr_u_pos, r_p, hr_p_pos,
    lt_of_le_of_lt (min_le_left _ _) (by linarith),
    le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by linarith)),
    by linarith [hrp_le], ?_⟩
  intro w_bar Δu_bar e_p hw0 hw_le hΔu0 hΔu_le he0 he_le
  have hsd : 0 < Real.sqrt d₁ := Real.sqrt_pos.mpr hd₁
  have hterm_I : (r_M1 * C_init / Real.sqrt d₁) * r_I < gap / 4 := by
    have hrI_le : r_I ≤ gap * Real.sqrt d₁ / (8 * (r_M1 * C_init + 1)) :=
      le_trans (min_le_right _ _) (min_le_right _ _)
    calc (r_M1 * C_init / Real.sqrt d₁) * r_I
        ≤ (r_M1 * C_init / Real.sqrt d₁) *
            (gap * Real.sqrt d₁ / (8 * (r_M1 * C_init + 1))) :=
          mul_le_mul_of_nonneg_left hrI_le (by positivity)
      _ = (r_M1 * C_init / (r_M1 * C_init + 1)) * (gap / 8) := by
          field_simp [ne_of_gt hsd]
      _ ≤ 1 * (gap / 8) := mul_le_mul_of_nonneg_right
          ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
      _ < gap / 4 := by linarith
  have hterm_u : (r_M1 / (1 - c_M1)) * norm_M₂ * Δu_bar / Real.sqrt d₁ < gap / 4 := by
    calc (r_M1 / (1 - c_M1)) * norm_M₂ * Δu_bar / Real.sqrt d₁
        = ((r_M1 / (1 - c_M1)) * norm_M₂ / Real.sqrt d₁) * Δu_bar := by ring
      _ ≤ ((r_M1 / (1 - c_M1)) * norm_M₂ / Real.sqrt d₁) * r_u :=
          mul_le_mul_of_nonneg_left hΔu_le (by positivity)
      _ = (norm_M₂ / (norm_M₂ + 1)) * (gap / 8) := by
          dsimp [r_u]; field_simp [ne_of_gt hsd, ne_of_gt hr_M1, ne_of_gt h1c]
      _ ≤ 1 * (gap / 8) := mul_le_mul_of_nonneg_right
          ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ < gap / 4 := by linarith
  have hterm_e : (r_M1 / (1 - c_M1)) * norm_M₂ * e_p / Real.sqrt d₁ < gap / 4 := by
    have hrp_le : r_p ≤ gap * Real.sqrt d₁ * (1 - c_M1) / (8 * r_M1 * (norm_M₂ + 1)) :=
      min_le_right _ _
    calc (r_M1 / (1 - c_M1)) * norm_M₂ * e_p / Real.sqrt d₁
        = ((r_M1 / (1 - c_M1)) * norm_M₂ / Real.sqrt d₁) * e_p := by ring
      _ ≤ ((r_M1 / (1 - c_M1)) * norm_M₂ / Real.sqrt d₁) * r_p :=
          mul_le_mul_of_nonneg_left he_le (by positivity)
      _ ≤ ((r_M1 / (1 - c_M1)) * norm_M₂ / Real.sqrt d₁) *
            (gap * Real.sqrt d₁ * (1 - c_M1) / (8 * r_M1 * (norm_M₂ + 1))) :=
          mul_le_mul_of_nonneg_left hrp_le (by positivity)
      _ = (norm_M₂ / (norm_M₂ + 1)) * (gap / 8) := by
          field_simp [ne_of_gt hsd, ne_of_gt hr_M1, ne_of_gt h1c]
      _ ≤ 1 * (gap / 8) := mul_le_mul_of_nonneg_right
          ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ < gap / 4 := by linarith
  have hterm_w : C_w * Real.sqrt (σ_w w_bar) < gap / 4 := by
    have h_le : Real.sqrt (σ_w w_bar) ≤ Real.sqrt (σ_w r_w) :=
      Real.sqrt_le_sqrt (hσ.monotoneOn hw0 (le_of_lt hr_w_pos) hw_le)
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left h_le (by positivity)) hCw_lt
  have h_split : (r_M1 / (1 - c_M1)) * norm_M₂ * (Δu_bar + e_p) / Real.sqrt d₁ =
      (r_M1 / (1 - c_M1)) * norm_M₂ * Δu_bar / Real.sqrt d₁ +
      (r_M1 / (1 - c_M1)) * norm_M₂ * e_p / Real.sqrt d₁ := by ring
  dsimp [C_w] at hterm_w
  rw [h_split]
  linarith

/-- **Local positive invariance from explicit Lyapunov/disturbance/perception budget**:
given `IsSampledClosedLoopSequence` with no a priori state-domain containment (`X = univ`),
whenever `x_seq 0 ∈ \mathcal{X}_{eq} + \mathcal{B}_n(r_{\mathrm{tr}})`,
`\mathcal{X}_{eq} + \mathcal{B}_n(r) \subseteq X`, `q(\mathcal{X}_{\mathrm{tr}}) \subseteq Q`,
`r_{\mathrm{tr}} + e_{\mathrm{NN}} + \bar\varepsilon \le r`, and the cumulative Schur budget
fits inside `r_{\mathrm{tr}}`, induction on the sampling step proves
`x_seq j \in \mathcal{X}_{\mathrm{tr}}`, `IsIntervalPlantFlow f X W ...`, and
`q(x_seq j) \in Q \wedge \hat p(q(x_seq j)) \in X` for all `j \le k`. -/
theorem sampled_closedLoop_local_invariance_of_budget
    [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] [TopologicalSpace E_z]
    {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U U_c : Set E_u} {W W_c : Set E_w} {Q : Set E_z}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    {V : E_x → E_u → E_w → ℝ} {q : E_x → E_z} {p p_hat : E_z → E_x}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)}
    {d₁ d₂ d₃ ℓ_u ℓ_x μ ℓ τ η ε_bar e_NN r_M1 c_M1 r_tr r w_bar Δu_bar : ℝ}
    {σ_w : ℝ → ℝ}
    {w w' : ℝ → E_w} {x_seq : ℕ → E_x} {u_seq u_star : ℕ → E_u} {ζ_seq : ℕ → E_z}
    (hsamp : IsSampledClosedLoopSequence f univ U_c W q p_hat grad_ϕ grad_ψ H τ η
      w x_seq u_seq ζ_seq)
    (hU_ne : U_c.Nonempty) (hU_closed : IsClosed U_c)
    (hXeq : IsCompact (equilibriumSet h U_c W_c))
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    (hw_sig : IsCompactDisturbanceSignal W W_c w)
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    (hp : IsPerceptionObservationPair X q p ε_bar)
    (hcost : IsStronglyMonotoneCostPair U U_c X W grad_ϕ grad_ψ H h ℓ_u ℓ_x (ℓ_hu : ℝ) μ)
    (hlip : ∀ t, ∀ w_val ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₂‖ ≤ ℓ * ‖u₁ - u₂‖)
    (hμℓ : μ ≤ ℓ) (hη_cond : η ∈ Ioo 0 (2 * μ / ℓ ^ 2))
    (hr_M1 : 0 < r_M1) (hc_M1 : c_M1 ∈ Ico 0 1)
    (hSchur : ∀ j : ℕ,
      Matrix.l2OpNorm
        (repairedStabilityMatrixM1
          (projGradContractionFactor η μ ℓ) d₁ d₂ d₃ τ η ℓ_x (ℓ_hu : ℝ) ^ j) ≤
        r_M1 * c_M1 ^ j)
    (hr_tr_lt : r_tr < r)
    (hXr_sub : thickenedEquilibriumSet h U_c W_c r ⊆ X)
    (hQ_sub : perceptionTrainingSet q h U_c W_c r_tr ⊆ Q)
    (hNN : ∀ ζ ∈ Q, ‖p_hat ζ - p ζ‖ ≤ e_NN)
    (h_rad : r_tr + (e_NN + ε_bar) ≤ r)
    {k : ℕ}
    (hw_bar : 0 ≤ w_bar) (hΔu_bar : 0 ≤ Δu_bar)
    (hw_deriv : ∀ s ∈ Ioo 0 (samplingTime τ k), HasDerivAt w (w' s) s)
    (hw_bound : ∀ s ∈ Ioo 0 (samplingTime τ k), ‖w' s‖ ≤ w_bar)
    (hu_star : ∀ j ≤ k,
      GameTheory.IsVariationalInequalitySol U_c
        (trueCompositeGrad grad_ϕ grad_ψ H h (samplingTime τ j) (w (samplingTime τ j)))
        (u_star j))
    (hΔu_le : ∀ s < k, ‖u_star (s + 1) - u_star s‖ ≤ Δu_bar)
    (hx0 : x_seq 0 ∈ thickenedEquilibriumSet h U_c W_c r_tr)
    (hbudget :
      let c_P := projGradContractionFactor η μ ℓ
      let M₂ := repairedStabilityMatrixM2 c_P d₂ η ℓ_x (ℓ_hu : ℝ)
      let M₃ := repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x (ℓ_hu : ℝ)
      let ω₀ := omegaVec ‖u_seq 0 - u_star 0‖
        (Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
          (u_seq 0) (w (samplingTime τ 0))))
      (r_M1 * ‖ω₀‖ + (r_M1 / (1 - c_M1)) *
        (Matrix.l2OpNorm M₂ * (Δu_bar + (e_NN + ε_bar)) +
          ‖M₃‖ * Real.sqrt (σ_w w_bar))) /
        Real.sqrt d₁ + Real.sqrt (τ / d₁) * Real.sqrt (σ_w w_bar) < r_tr) :
    (∀ j ≤ k, x_seq j ∈ thickenedEquilibriumSet h U_c W_c r_tr) ∧
      (∀ s < k,
        IsIntervalPlantFlow f X W τ (samplingTime τ s) (x_seq s) (u_seq s) w (x_seq (s + 1))) ∧
      (∀ j ≤ k, q (x_seq j) ∈ Q ∧ p_hat (q (x_seq j)) ∈ X) := by
  rcases isSampledClosedLoopSequence_iff.mp hsamp with
    ⟨hτ, hη_pos, hu0_mem, hflows_univ, hζ_eq, hu_rec⟩
  rcases isCompactDisturbanceSignal_iff.mp hw_sig with ⟨hW_sub, _, hw_cont_Ici, hw_in_Wc⟩
  rcases isPlantLyapunovFunction_iff.mp hV with ⟨hd₁, _, _, hσ, _, _, _⟩
  rcases isStronglyMonotoneCostPair_iff.mp hcost with
    ⟨_, _, _, _, _, _, _, hUc_sub, hUc_conv, _⟩
  have h_sub_X : closedThickenedEquilibriumSet h U_c W_c r_tr ⊆ X :=
    (closedThickenedEquilibriumSet_subset_thickenedEquilibriumSet hr_tr_lt).trans hXr_sub
  have hu_seq_mem : ∀ j : ℕ, u_seq j ∈ U_c := by
    intro j
    cases j with
    | zero => exact hu0_mem
    | succ s =>
        rw [hu_rec s]
        exact projectedGradStep_mem hU_ne hU_closed hUc_conv _ _ _ _ _ _ _ _
  have h_inv : ∀ n ≤ k,
      (∀ j ≤ n, x_seq j ∈ thickenedEquilibriumSet h U_c W_c r_tr) ∧
      (∀ s < n,
        IsIntervalPlantFlow f X W τ (samplingTime τ s) (x_seq s) (u_seq s) w (x_seq (s + 1))) ∧
      (∀ j ≤ n, q (x_seq j) ∈ Q ∧ p_hat (q (x_seq j)) ∈ X) := by
    intro n hn
    induction n with
    | zero =>
        refine ⟨fun j hj ↦ ?_, fun s hs ↦ absurd hs (Nat.not_lt_zero s), fun j hj ↦ ?_⟩
        · obtain rfl : j = 0 := Nat.le_zero.mp hj; exact hx0
        · obtain rfl : j = 0 := Nat.le_zero.mp hj
          exact mem_Q_and_p_hat_mem_X_of_mem_thickened hp hQ_sub hXr_sub hNN h_rad hx0
    | succ m ih =>
        rcases ih (Nat.le_of_succ_le hn) with ⟨ih_x, ih_flows, ih_Q⟩
        have hm_le : m ≤ k := Nat.le_of_succ_le hn
        have hx0_X : x_seq 0 ∈ X := h_sub_X
          (thickenedEquilibriumSet_subset_closedThickenedEquilibriumSet le_rfl
            (ih_x 0 (Nat.zero_le m)))
        have hm_nonneg : 0 ≤ samplingTime τ m := by
          rw [samplingTime_def]; exact mul_nonneg (Nat.cast_nonneg m) (le_of_lt hτ)
        have hIoo_m : Ioo 0 (samplingTime τ m) ⊆ Ioo 0 (samplingTime τ k) := by
          intro s hs
          refine ⟨hs.1, lt_of_lt_of_le hs.2 ?_⟩
          rw [samplingTime_def, samplingTime_def]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_le) (le_of_lt hτ)
        have h_omega_m := omega_norm_bound_prefix hτ hη_pos hu0_mem hU_ne hU_closed
          hh hw_sig hV hp hcost hlip hμℓ hη_cond hr_M1 hc_M1 hNN hSchur hx0_X ih_flows
          (fun j hj ↦ hζ_eq j) (fun s hs ↦ hu_rec s) hw_bar
          (fun s hs ↦ hw_deriv s (hIoo_m hs)) (fun s hs ↦ hw_bound s (hIoo_m hs))
          ih_Q (fun j hj ↦ hu_star j (le_trans hj hm_le))
          (fun s hs ↦ hΔu_le s (lt_of_lt_of_le hs hm_le))
        have he_nonneg : 0 ≤ e_NN + ε_bar :=
          add_nonneg (le_trans (norm_nonneg _) (hNN _ (ih_Q 0 (Nat.zero_le m)).1))
            (isPerceptionObservationPair_iff.mp hp).1
        have h_omega_tri :
            ‖omegaVec Δu_bar (e_NN + ε_bar)‖ ≤ Δu_bar + (e_NN + ε_bar) := by
          rw [← Real.sqrt_sq (norm_nonneg (omegaVec Δu_bar (e_NN + ε_bar))),
            ← Real.sqrt_sq (add_nonneg hΔu_bar he_nonneg)]
          apply Real.sqrt_le_sqrt
          rw [norm_omegaVec_sq]
          nlinarith
        have h_cm_pow : c_M1 ^ m ≤ 1 := pow_le_one₀ hc_M1.1 (le_of_lt hc_M1.2)
        let ω_m := omegaVec ‖u_seq m - u_star m‖
          (Real.sqrt (V (x_seq m - h (u_seq m) (w (samplingTime τ m)))
            (u_seq m) (w (samplingTime τ m))))
        have hW_m_le : Real.sqrt (V (x_seq m - h (u_seq m) (w (samplingTime τ m)))
            (u_seq m) (w (samplingTime τ m))) ≤ ‖ω_m‖ := by
          have hW_sq : Real.sqrt (V (x_seq m - h (u_seq m) (w (samplingTime τ m)))
              (u_seq m) (w (samplingTime τ m))) ^ 2 ≤ ‖ω_m‖ ^ 2 := by
            dsimp [ω_m]
            rw [norm_omegaVec_sq]
            linarith [sq_nonneg ‖u_seq m - u_star m‖]
          rw [← Real.sqrt_sq (Real.sqrt_nonneg _), ← Real.sqrt_sq (norm_nonneg ω_m)]
          exact Real.sqrt_le_sqrt hW_sq
        have h_budget_m :
            Real.sqrt (V (x_seq m - h (u_seq m) (w (samplingTime τ m)))
              (u_seq m) (w (samplingTime τ m))) / Real.sqrt d₁ +
              Real.sqrt ((samplingTime τ m + τ - samplingTime τ m) / d₁) *
                Real.sqrt (σ_w w_bar) < r_tr := by
          have hW_bound : ‖ω_m‖ ≤
              r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
                (Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
                  (u_seq 0) (w (samplingTime τ 0))))‖ +
              (r_M1 / (1 - c_M1)) *
                (Matrix.l2OpNorm (repairedStabilityMatrixM2 (projGradContractionFactor η μ ℓ)
                    d₂ η ℓ_x (ℓ_hu : ℝ)) * (Δu_bar + (e_NN + ε_bar)) +
                  ‖repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x (ℓ_hu : ℝ)‖ *
                    Real.sqrt (σ_w w_bar)) := by
            have h1 : r_M1 * c_M1 ^ m * ‖omegaVec ‖u_seq 0 - u_star 0‖
                (Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
                  (u_seq 0) (w (samplingTime τ 0))))‖ ≤
                r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
                  (Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
                    (u_seq 0) (w (samplingTime τ 0))))‖ := by
              have hc : r_M1 * c_M1 ^ m ≤ r_M1 := by
                simpa using mul_le_mul_of_nonneg_left h_cm_pow (le_of_lt hr_M1)
              exact mul_le_mul_of_nonneg_right hc (norm_nonneg _)
            have h2 : Matrix.l2OpNorm
                  (repairedStabilityMatrixM2 (projGradContractionFactor η μ ℓ)
                    d₂ η ℓ_x (ℓ_hu : ℝ)) * ‖omegaVec Δu_bar (e_NN + ε_bar)‖ ≤
                Matrix.l2OpNorm
                  (repairedStabilityMatrixM2 (projGradContractionFactor η μ ℓ)
                    d₂ η ℓ_x (ℓ_hu : ℝ)) * (Δu_bar + (e_NN + ε_bar)) :=
              mul_le_mul_of_nonneg_left h_omega_tri (Matrix.l2OpNorm_nonneg _)
            have h3 : 0 ≤ r_M1 / (1 - c_M1) := div_nonneg (le_of_lt hr_M1) (by linarith [hc_M1.2])
            have h4 := mul_le_mul_of_nonneg_left
              (add_le_add_right h2
                (‖repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x (ℓ_hu : ℝ)‖ *
                  Real.sqrt (σ_w w_bar))) h3
            linarith [h_omega_m]
          have hdiv : Real.sqrt (V (x_seq m - h (u_seq m) (w (samplingTime τ m)))
              (u_seq m) (w (samplingTime τ m))) / Real.sqrt d₁ ≤
              (r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
                (Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
                  (u_seq 0) (w (samplingTime τ 0))))‖ +
              (r_M1 / (1 - c_M1)) *
                (Matrix.l2OpNorm (repairedStabilityMatrixM2 (projGradContractionFactor η μ ℓ)
                    d₂ η ℓ_x (ℓ_hu : ℝ)) * (Δu_bar + (e_NN + ε_bar)) +
                  ‖repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x (ℓ_hu : ℝ)‖ *
                    Real.sqrt (σ_w w_bar))) / Real.sqrt d₁ :=
            div_le_div_of_nonneg_right (le_trans hW_m_le hW_bound) (Real.sqrt_nonneg _)
          rw [add_sub_cancel_left]
          linarith [hbudget]
        rcases isIntervalPlantFlow_iff.mp (hflows_univ m) with
          ⟨sol, hsol0, hsol1, hsol_cont, _, hsol_deriv⟩
        have hIcc_0 : Icc (samplingTime τ m) (samplingTime τ m + τ) ⊆ Ici 0 :=
          fun t ht ↦ le_trans hm_nonneg ht.1
        have hIoo_k :
            Ioo (samplingTime τ m) (samplingTime τ m + τ) ⊆ Ioo 0 (samplingTime τ k) := by
          intro t ht
          refine ⟨lt_of_le_of_lt hm_nonneg ht.1, lt_of_lt_of_le ht.2 ?_⟩
          rw [← samplingTime_succ, samplingTime_def, samplingTime_def]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (le_of_lt hτ)
        have h_sol_in := local_interval_barrier hV hXeq hUc_sub hW_sub h_sub_X
          (le_add_of_nonneg_right (le_of_lt hτ)) hw_bar (hu_seq_mem m) hsol_cont
          (hw_cont_Ici.mono hIcc_0) (fun s hs ↦ hw_in_Wc s (hIcc_0 hs))
          (fun s hs ↦ hw_deriv s (hIoo_k hs)) (fun s hs ↦ hw_bound s (hIoo_k hs))
          hsol_deriv (by rw [hsol0]; exact ih_x m le_rfl) (by rw [hsol0]; exact h_budget_m)
        have hx_m1_in : x_seq (m + 1) ∈ thickenedEquilibriumSet h U_c W_c r_tr := by
          rw [← hsol1]
          exact h_sol_in _ (right_mem_Icc.mpr (le_add_of_nonneg_right (le_of_lt hτ)))
        have hflow_m : IsIntervalPlantFlow f X W τ (samplingTime τ m)
            (x_seq m) (u_seq m) w (x_seq (m + 1)) := by
          refine isIntervalPlantFlow_iff.mpr
            ⟨sol, hsol0, hsol1, hsol_cont, fun s hs ↦ ?_, hsol_deriv⟩
          exact ⟨h_sub_X (thickenedEquilibriumSet_subset_closedThickenedEquilibriumSet
            le_rfl (h_sol_in s hs)), hW_sub (hw_in_Wc s (hIcc_0 hs))⟩
        have hQ_m1 := mem_Q_and_p_hat_mem_X_of_mem_thickened hp hQ_sub hXr_sub hNN h_rad hx_m1_in
        refine ⟨fun j hj ↦ ?_, fun s hs ↦ ?_, fun j hj ↦ ?_⟩
        · rcases Nat.le_succ_iff.mp hj with hj_m | rfl
          · exact ih_x j hj_m
          · exact hx_m1_in
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs_m | rfl
          · exact ih_flows s hs_m
          · exact hflow_m
        · rcases Nat.le_succ_iff.mp hj with hj_m | rfl
          · exact ih_Q j hj_m
          · exact hQ_m1
  exact h_inv k le_rfl

/-- **Theorem 1 with local positive invariance (explicit Schur constants form)**
(`main-corrected-2.tex`, Theorem 1, lines 602–626): for any explicit Schur decay constants
`r_{M_1} > 0, c_{M_1} \in (0, 1)` satisfying the diameter-overshoot margin
`r_{M_1}(\mathrm{diam}(\mathcal{U}_c) + \sqrt{d_2}\,\mathrm{diam}(\mathcal{X}_{eq}))`
`/ \sqrt{d_1} < r_{\mathrm{tr}} < r`,
there exist explicit small disturbance/drift/error/initial thresholds `r_I, r_w, r_u, r_p > 0`
(`r_I < r_0`) under which, for any perception pair `(p, \bar\varepsilon)` and NN approximation
`\hat p` with `e_{\mathrm{NN}} + \bar\varepsilon \le r_p`, every trajectory starting in
`u(0) \in \mathcal{U}_c`, `x(0) \in \mathcal{X}_{eq} + \mathcal{B}_n(r_I)` remains positively
invariant in `\mathcal{X}_{\mathrm{tr}} \subseteq X`, keeps `q(x_k) \in Q` and
`\hat p(q(x_k)) \in X`, and satisfies Eq. (15). -/
theorem thm1_sampled_transient_bound_local_invariance_of_schur
    [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] [TopologicalSpace E_z]
    {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U U_c : Set E_u} {W W_c : Set E_w} {Q : Set E_z}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    {V : E_x → E_u → E_w → ℝ} {q : E_x → E_z}
    {ϕ : E_u → ℝ → ℝ} {ψ : E_x → ℝ → ℝ}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)}
    {d₁ d₂ d₃ ℓ_u ℓ_x μ ℓ τ η r_M1 c_M1 r₀ r_tr r diam_Uc diam_Xeq : ℝ}
    {σ_w : ℝ → ℝ}
    (hτ : 0 < τ) (hU_open : IsOpen U) (hW_ne : W.Nonempty)
    (hU_ne : U_c.Nonempty) (hU_closed : IsClosed U_c) (hU_compact : IsCompact U_c)
    (hUc_sub : U_c ⊆ U) (hUc_conv : Convex ℝ U_c)
    (hWc_compact : IsCompact W_c) (hWc_sub : W_c ⊆ W)
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    (hgrad : HasSteadyStateObjectiveGradients U X W ϕ ψ h grad_ϕ grad_ψ H)
    (hℓ_u : 0 ≤ ℓ_u) (hℓ_x : 0 ≤ ℓ_x) (hμ : 0 < μ)
    (hlip_ϕ : ∀ t, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖grad_ϕ t u₁ - grad_ϕ t u₂‖ ≤ ℓ_u * ‖u₁ - u₂‖)
    (hlip_ψ : ∀ t, ∀ x₁ ∈ X, ∀ x₂ ∈ X,
      ‖grad_ψ t x₁ - grad_ψ t x₂‖ ≤ ℓ_x * ‖x₁ - x₂‖)
    (hsc : ∀ t, ∀ w ∈ W, StrongConvexOn U μ (steadyStateObjective ϕ ψ h w t))
    (hlip : ∀ t, ∀ w_val ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₂‖ ≤ ℓ * ‖u₁ - u₂‖)
    (hμℓ : μ ≤ ℓ) (hη_cond : η ∈ Ioo 0 (2 * μ / ℓ ^ 2))
    (hr_M1 : 0 < r_M1) (hc_M1 : c_M1 ∈ Ioo (0 : ℝ) 1)
    (hSchur : ∀ j : ℕ,
      Matrix.l2OpNorm
        (repairedStabilityMatrixM1
          (projGradContractionFactor η μ ℓ) d₁ d₂ d₃ τ η ℓ_x (ℓ_hu : ℝ) ^ j) ≤
        r_M1 * c_M1 ^ j)
    (hr₀ : 0 < r₀) (hr_tr_lt : r_tr < r)
    (hXr_sub : thickenedEquilibriumSet h U_c W_c r ⊆ X)
    (hQ_sub : perceptionTrainingSet q h U_c W_c r_tr ⊆ Q)
    (hdiam_U : ∀ u₁ ∈ U_c, ∀ u₂ ∈ U_c, ‖u₁ - u₂‖ ≤ diam_Uc)
    (hdiam_X : ∀ x₁ ∈ equilibriumSet h U_c W_c, ∀ x₂ ∈ equilibriumSet h U_c W_c,
      ‖x₁ - x₂‖ ≤ diam_Xeq)
    (hdiam_Uc0 : 0 ≤ diam_Uc) (hdiam_Xeq0 : 0 ≤ diam_Xeq)
    (hr_hom : r_M1 * (diam_Uc + Real.sqrt d₂ * diam_Xeq) / Real.sqrt d₁ < r_tr) :
    (let c_P := projGradContractionFactor η μ ℓ
    let M₂ := repairedStabilityMatrixM2 c_P d₂ η ℓ_x (ℓ_hu : ℝ)
    let M₃ := repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x (ℓ_hu : ℝ)
    let m₁ := min 1 (Real.sqrt d₁) / (1 + (ℓ_hu : ℝ))
    let m₂ := max 1 (Real.sqrt d₂) * (1 + (ℓ_hu : ℝ))
    ∃ r_I > 0, ∃ r_w > 0, ∃ r_u > 0, ∃ r_p > 0, r_I < r₀ ∧
      ∀ {p p_hat : E_z → E_x} {ε_bar e_NN : ℝ}
        {w w' : ℝ → E_w} {x_seq x_star : ℕ → E_x} {u_seq u_star : ℕ → E_u}
        {ζ_seq : ℕ → E_z} {k : ℕ} {w_bar Δu_bar : ℝ},
        IsPerceptionObservationPair X q p ε_bar →
        (∀ ζ ∈ Q, ‖p_hat ζ - p ζ‖ ≤ e_NN) →
        e_NN + ε_bar ≤ r_p →
        IsSampledClosedLoopSequence f univ U_c W q p_hat grad_ϕ grad_ψ H τ η
          w x_seq u_seq ζ_seq →
        IsCompactDisturbanceSignal W W_c w →
        0 ≤ w_bar → w_bar ≤ r_w →
        0 ≤ Δu_bar → Δu_bar ≤ r_u →
        (∀ s ∈ Ioo 0 (samplingTime τ k), HasDerivAt w (w' s) s) →
        (∀ s ∈ Ioo 0 (samplingTime τ k), ‖w' s‖ ≤ w_bar) →
        x_seq 0 ∈ thickenedEquilibriumSet h U_c W_c r_I →
        (∀ j ≤ k,
          IsConstrainedSteadyStateOptimum U_c ϕ ψ h (w (samplingTime τ j)) (samplingTime τ j)
            (u_star j) (x_star j)) →
        (∀ s < k, ‖u_star (s + 1) - u_star s‖ ≤ Δu_bar) →
        (∀ j ≤ k, x_seq j ∈ thickenedEquilibriumSet h U_c W_c r_tr) ∧
        (∀ s < k,
          IsIntervalPlantFlow f X W τ (samplingTime τ s) (x_seq s) (u_seq s) w
            (x_seq (s + 1))) ∧
        (∀ j ≤ k, q (x_seq j) ∈ Q ∧ p_hat (q (x_seq j)) ∈ X) ∧
        let b := r_M1 / (m₁ * (1 - c_M1))
        ‖sampledTrackingError x_seq x_star u_seq u_star k‖ ≤
          (r_M1 * m₂ / m₁) * c_M1 ^ k *
              ‖sampledTrackingError x_seq x_star u_seq u_star 0‖ +
            b * ‖M₃‖ * Real.sqrt (σ_w w_bar) +
            b * Matrix.l2OpNorm M₂ * ‖omegaVec Δu_bar (e_NN + ε_bar)‖) := by
  intro c_P M₂ M₃ m₁ m₂
  rcases isPlantLyapunovFunction_iff.mp hV with ⟨hd₁, hd₂, _, hσ, _, hquad, _⟩
  have hcost := isStronglyMonotoneCostPair_of_scalarObjectives hU_open hW_ne hh hgrad hℓ_u hℓ_x
    hμ hlip_ϕ hlip_ψ hsc hUc_sub hUc_conv
  have hXeq : IsCompact (equilibriumSet h U_c W_c) :=
    isCompact_equilibriumSet hU_compact hWc_compact
      ((isSteadyStateEquilibriumMap_iff.mp hh).1.continuousOn.mono
        (prod_mono hUc_sub hWc_sub))
  let gap := r_tr - r_M1 * (diam_Uc + Real.sqrt d₂ * diam_Xeq) / Real.sqrt d₁
  have hgap : 0 < gap := sub_pos.mpr hr_hom
  have htr_pos : 0 < r_tr := by
    have h0 : 0 ≤ r_M1 * (diam_Uc + Real.sqrt d₂ * diam_Xeq) / Real.sqrt d₁ := by positivity
    linarith
  rcases exists_budget_thresholds hr_M1 ⟨le_of_lt hc_M1.1, hc_M1.2⟩ hd₁ hτ hσ
      (Matrix.l2OpNorm_nonneg M₂) (norm_nonneg M₃) hr₀ htr_pos hr_tr_lt
      (Real.sqrt_nonneg d₂) hgap with
    ⟨r_I, hr_I_pos, r_w, hr_w_pos, r_u, hr_u_pos, r_p, hr_p_pos, hr_I_r0, hr_I_tr, htr_rp_r,
      h_thr⟩
  refine ⟨r_I, hr_I_pos, r_w, hr_w_pos, r_u, hr_u_pos, r_p, hr_p_pos, hr_I_r0, ?_⟩
  intro p p_hat ε_bar e_NN w w' x_seq x_star u_seq u_star ζ_seq k w_bar Δu_bar
    hp hNN he_p hsamp hw_sig hw_bar hw_le hΔu_bar hΔu_le hw_deriv hw_bound hx0 hopt hΔu_seq
  rcases isSampledClosedLoopSequence_iff.mp hsamp with
    ⟨hτ_pos, hη_pos, hu0_mem, _, hζ_eq, hu_rec⟩
  have hW_sub := (isCompactDisturbanceSignal_iff.mp hw_sig).1
  have hw0_Wc : w (samplingTime τ 0) ∈ W_c :=
    (isCompactDisturbanceSignal_iff.mp hw_sig).2.2.2 _ (by rw [samplingTime_zero])
  have hu_star : ∀ j ≤ k,
      GameTheory.IsVariationalInequalitySol U_c
        (trueCompositeGrad grad_ϕ grad_ψ H h (samplingTime τ j) (w (samplingTime τ j)))
        (u_star j) ∧
        x_star j = h (u_star j) (w (samplingTime τ j)) := by
    intro j hj
    have hwj : w (samplingTime τ j) ∈ W := hW_sub
      ((isCompactDisturbanceSignal_iff.mp hw_sig).2.2.2 _
        (by rw [samplingTime_def]; exact mul_nonneg (Nat.cast_nonneg j) (le_of_lt hτ_pos)))
    have hred := isConstrainedSteadyStateOptimum_iff_isReducedSteadyStateOptimum.mp (hopt j hj)
    exact ⟨hred.1.isVariationalInequalitySol hUc_conv
      (hgrad.hasFDerivAt_steadyStateObjective
        (fun u' hu' w' hw' ↦ ((isSteadyStateEquilibriumMap_iff.mp hh).2.1 u' hu' w' hw').1)
        hwj (hUc_sub (isReducedSteadyStateOptimum_iff.mp hred.1).1)), hred.2⟩
  have hx0_tr : x_seq 0 ∈ thickenedEquilibriumSet h U_c W_c r_tr :=
    mem_thickenedEquilibriumSet_iff.mpr <| by
      rcases mem_thickenedEquilibriumSet_iff.mp hx0 with ⟨x_eq, hx_eq, δ0, hδ0, hx0_eq⟩
      exact ⟨x_eq, hx_eq, δ0, lt_of_lt_of_le hδ0 hr_I_tr, hx0_eq⟩
  have hx0_X : x_seq 0 ∈ X := hXr_sub <|
    closedThickenedEquilibriumSet_subset_thickenedEquilibriumSet hr_tr_lt <|
      thickenedEquilibriumSet_subset_closedThickenedEquilibriumSet le_rfl hx0_tr
  have hω₀_bound :
      ‖omegaVec ‖u_seq 0 - u_star 0‖
        (Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
          (u_seq 0) (w (samplingTime τ 0))))‖ ≤
        diam_Uc + Real.sqrt d₂ * (diam_Xeq + r_I) := by
    have hV0_le : Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
        (u_seq 0) (w (samplingTime τ 0))) ≤ Real.sqrt d₂ * (diam_Xeq + r_I) := by
      have hq0 := (hquad (x_seq 0) hx0_X (u_seq 0) (hUc_sub hu0_mem) (w (samplingTime τ 0))
        (hW_sub hw0_Wc)).2
      have hx0_diff : ‖x_seq 0 - h (u_seq 0) (w (samplingTime τ 0))‖ ≤ diam_Xeq + r_I := by
        rcases mem_thickenedEquilibriumSet_iff.mp hx0 with ⟨x_eq, hx_eq, δ0, hδ0, hx0_eq⟩
        have hh_eq : h (u_seq 0) (w (samplingTime τ 0)) ∈ equilibriumSet h U_c W_c :=
          mem_equilibriumSet_iff.mpr ⟨u_seq 0, hu0_mem, w (samplingTime τ 0), hw0_Wc, rfl⟩
        calc ‖x_seq 0 - h (u_seq 0) (w (samplingTime τ 0))‖
            = ‖(x_eq - h (u_seq 0) (w (samplingTime τ 0))) + δ0‖ := by
                rw [← hx0_eq]; congr 1; abel
          _ ≤ ‖x_eq - h (u_seq 0) (w (samplingTime τ 0))‖ + ‖δ0‖ := norm_add_le _ _
          _ ≤ diam_Xeq + r_I := add_le_add (hdiam_X x_eq hx_eq _ hh_eq) (le_of_lt hδ0)
      calc Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
              (u_seq 0) (w (samplingTime τ 0)))
          ≤ Real.sqrt (d₂ * ‖x_seq 0 - h (u_seq 0) (w (samplingTime τ 0))‖ ^ 2) :=
            Real.sqrt_le_sqrt hq0
        _ = Real.sqrt d₂ * ‖x_seq 0 - h (u_seq 0) (w (samplingTime τ 0))‖ := by
            rw [Real.sqrt_mul (le_of_lt hd₂), Real.sqrt_sq (norm_nonneg _)]
        _ ≤ Real.sqrt d₂ * (diam_Xeq + r_I) :=
            mul_le_mul_of_nonneg_left hx0_diff (Real.sqrt_nonneg _)
    have hu0_diff : ‖u_seq 0 - u_star 0‖ ≤ diam_Uc :=
      hdiam_U _ hu0_mem _ (hu_star 0 (Nat.zero_le k)).1.1
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (add_nonneg hdiam_Uc0 (mul_nonneg (Real.sqrt_nonneg _) (by positivity)))]
    apply Real.sqrt_le_sqrt
    rw [norm_omegaVec_sq]
    have hs1 : ‖u_seq 0 - u_star 0‖ ^ 2 ≤ diam_Uc ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hu0_diff 2
    have hs2 : Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
        (u_seq 0) (w (samplingTime τ 0))) ^ 2 ≤ (Real.sqrt d₂ * (diam_Xeq + r_I)) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hV0_le 2
    nlinarith [mul_nonneg hdiam_Uc0 (mul_nonneg (Real.sqrt_nonneg d₂) (add_nonneg hdiam_Xeq0
      (le_of_lt hr_I_pos)))]
  have hx0_Q := mem_Q_and_p_hat_mem_X_of_mem_thickened hp hQ_sub hXr_sub hNN (by linarith) hx0_tr
  have he_nonneg : 0 ≤ e_NN + ε_bar :=
    add_nonneg (le_trans (norm_nonneg _) (hNN _ hx0_Q.1)) (isPerceptionObservationPair_iff.mp hp).1
  have h_thr_ineq := h_thr hw_bar hw_le hΔu_bar hΔu_le he_nonneg he_p
  have h_budget :
      (r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
        (Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
          (u_seq 0) (w (samplingTime τ 0))))‖ +
        (r_M1 / (1 - c_M1)) *
          (Matrix.l2OpNorm M₂ * (Δu_bar + (e_NN + ε_bar)) +
            ‖M₃‖ * Real.sqrt (σ_w w_bar))) /
          Real.sqrt d₁ + Real.sqrt (τ / d₁) * Real.sqrt (σ_w w_bar) < r_tr := by
    have h0_le : r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
        (Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
          (u_seq 0) (w (samplingTime τ 0))))‖ / Real.sqrt d₁ ≤
        r_M1 * (diam_Uc + Real.sqrt d₂ * diam_Xeq) / Real.sqrt d₁ +
          (r_M1 * Real.sqrt d₂ / Real.sqrt d₁) * r_I := by
      have h1 := mul_le_mul_of_nonneg_left hω₀_bound (le_of_lt hr_M1)
      have h2 := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg d₁)
      have h_eq : r_M1 * (diam_Uc + Real.sqrt d₂ * (diam_Xeq + r_I)) / Real.sqrt d₁ =
          r_M1 * (diam_Uc + Real.sqrt d₂ * diam_Xeq) / Real.sqrt d₁ +
            (r_M1 * Real.sqrt d₂ / Real.sqrt d₁) * r_I := by ring
      linarith
    have h_split :
        (r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
          (Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
            (u_seq 0) (w (samplingTime τ 0))))‖ +
          (r_M1 / (1 - c_M1)) *
            (Matrix.l2OpNorm M₂ * (Δu_bar + (e_NN + ε_bar)) +
              ‖M₃‖ * Real.sqrt (σ_w w_bar))) /
            Real.sqrt d₁ + Real.sqrt (τ / d₁) * Real.sqrt (σ_w w_bar) =
        r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
          (Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
            (u_seq 0) (w (samplingTime τ 0))))‖ / Real.sqrt d₁ +
        (r_M1 / (1 - c_M1)) * Matrix.l2OpNorm M₂ * (Δu_bar + (e_NN + ε_bar)) / Real.sqrt d₁ +
        ((r_M1 / (1 - c_M1)) * ‖M₃‖ / Real.sqrt d₁ + Real.sqrt (τ / d₁)) *
          Real.sqrt (σ_w w_bar) := by ring
    have h_gap_eq : r_M1 * (diam_Uc + Real.sqrt d₂ * diam_Xeq) / Real.sqrt d₁ + gap = r_tr := by
      dsimp [gap]; ring
    rw [h_split]
    linarith
  rcases sampled_closedLoop_local_invariance_of_budget hsamp hU_ne hU_closed hXeq hh hw_sig hV hp
      hcost hlip hμℓ hη_cond hr_M1 ⟨le_of_lt hc_M1.1, hc_M1.2⟩ hSchur hr_tr_lt hXr_sub
      hQ_sub hNN (by linarith) hw_bar hΔu_bar hw_deriv hw_bound (fun j hj ↦ (hu_star j hj).1)
      hΔu_seq hx0_tr h_budget with
    ⟨hx_in, hflows_X, hQ_mem⟩
  refine ⟨hx_in, hflows_X, hQ_mem, ?_⟩
  exact sampled_transient_bound_of_schur_prefix hτ_pos hη_pos hu0_mem hU_ne hU_closed hh hw_sig hV
    hp hcost hlip hμℓ hη_cond hr_M1 ⟨le_of_lt hc_M1.1, hc_M1.2⟩ hNN hSchur hx0_X hflows_X
    (fun j _ ↦ hζ_eq j) (fun s _ ↦ hu_rec s) hw_bar hw_deriv hw_bound hQ_mem hu_star hΔu_seq

/-- **Theorem 1 with local positive invariance and scalar-objective bridge**
(`main-corrected-2.tex`, Theorem 1, lines 602–626): given `IsSampledClosedLoopSequence` without
a priori domain containment (`X = univ`), Assumptions 1–5 (with scalar objectives `\phi, \psi`
linked via `HasSteadyStateObjectiveGradients`), `\mathcal{X}_{eq} + \mathcal{B}_n(r) \subseteq X`,
`q(\mathcal{X}_{\mathrm{tr}}) \subseteq Q`, and the explicit constructive overshoot margin
`schurNormFactor M_1 * (\mathrm{diam}(\mathcal{U}_c) + \sqrt{d_2}\,\mathrm{diam}(\mathcal{X}_{eq}))`
`/ \sqrt{d_1} < r_{\mathrm{tr}} < r`,
there exist `c_{M_1} \in (0, 1)` and explicit small disturbance/drift/error/initial thresholds
`r_I, r_w, r_u, r_p > 0` (`r_I < r_0`) under which every trajectory starting in
`u(0) \in \mathcal{U}_c`, `x(0) \in \mathcal{X}_{eq} + \mathcal{B}_n(r_I)` remains positively
invariant in `\mathcal{X}_{\mathrm{tr}} \subseteq X`, keeps `q(x_k) \in Q` and
`\hat p(q(x_k)) \in X`, and satisfies Eq. (15) for any perception pair `(p, \bar\varepsilon)` and
NN approximation `\hat p` with `e_{\mathrm{NN}} + \bar\varepsilon \le r_p`. -/
theorem thm1_sampled_transient_bound_local_invariance
    [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] [TopologicalSpace E_z]
    {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U U_c : Set E_u} {W W_c : Set E_w} {Q : Set E_z}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    {V : E_x → E_u → E_w → ℝ} {q : E_x → E_z}
    {ϕ : E_u → ℝ → ℝ} {ψ : E_x → ℝ → ℝ}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)}
    {d₁ d₂ d₃ ℓ_u ℓ_x μ ℓ τ η r₀ r_tr r diam_Uc diam_Xeq : ℝ}
    {σ_w : ℝ → ℝ}
    (hτ : 0 < τ) (hU_open : IsOpen U) (hW_ne : W.Nonempty)
    (hU_ne : U_c.Nonempty) (hU_closed : IsClosed U_c) (hU_compact : IsCompact U_c)
    (hUc_sub : U_c ⊆ U) (hUc_conv : Convex ℝ U_c)
    (hWc_compact : IsCompact W_c) (hWc_sub : W_c ⊆ W)
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    (hgrad : HasSteadyStateObjectiveGradients U X W ϕ ψ h grad_ϕ grad_ψ H)
    (hℓ_u : 0 ≤ ℓ_u) (hℓ_x : 0 ≤ ℓ_x) (hμ : 0 < μ)
    (hlip_ϕ : ∀ t, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖grad_ϕ t u₁ - grad_ϕ t u₂‖ ≤ ℓ_u * ‖u₁ - u₂‖)
    (hlip_ψ : ∀ t, ∀ x₁ ∈ X, ∀ x₂ ∈ X,
      ‖grad_ψ t x₁ - grad_ψ t x₂‖ ≤ ℓ_x * ‖x₁ - x₂‖)
    (hsc : ∀ t, ∀ w ∈ W, StrongConvexOn U μ (steadyStateObjective ϕ ψ h w t))
    (hlip : ∀ t, ∀ w_val ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₂‖ ≤ ℓ * ‖u₁ - u₂‖)
    (hμℓ : μ ≤ ℓ)
    (hcond : SatisfiesThm1Conditions d₁ d₂ d₃ μ ℓ τ η)
    (hsg : 2 * lyapunovDecayFactor d₁ d₂ d₃ τ * η * ℓ_x * (ℓ_hu : ℝ) ^ 2 <
      (1 - projGradContractionFactor η μ ℓ) * (1 - lyapunovDecayFactor d₁ d₂ d₃ τ))
    (hr₀ : 0 < r₀) (hr_tr_lt : r_tr < r)
    (hXr_sub : thickenedEquilibriumSet h U_c W_c r ⊆ X)
    (hQ_sub : perceptionTrainingSet q h U_c W_c r_tr ⊆ Q)
    (hdiam_U : ∀ u₁ ∈ U_c, ∀ u₂ ∈ U_c, ‖u₁ - u₂‖ ≤ diam_Uc)
    (hdiam_X : ∀ x₁ ∈ equilibriumSet h U_c W_c, ∀ x₂ ∈ equilibriumSet h U_c W_c,
      ‖x₁ - x₂‖ ≤ diam_Xeq)
    (hdiam_Uc0 : 0 ≤ diam_Uc) (hdiam_Xeq0 : 0 ≤ diam_Xeq)
    (hr_hom :
      schurNormFactor
          (repairedStabilityMatrixM1 (projGradContractionFactor η μ ℓ) d₁ d₂ d₃ τ η ℓ_x
            (ℓ_hu : ℝ)) *
        (diam_Uc + Real.sqrt d₂ * diam_Xeq) / Real.sqrt d₁ < r_tr) :
    (let c_P := projGradContractionFactor η μ ℓ
    let M₁ := repairedStabilityMatrixM1 c_P d₁ d₂ d₃ τ η ℓ_x (ℓ_hu : ℝ)
    let M₂ := repairedStabilityMatrixM2 c_P d₂ η ℓ_x (ℓ_hu : ℝ)
    let M₃ := repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x (ℓ_hu : ℝ)
    let m₁ := min 1 (Real.sqrt d₁) / (1 + (ℓ_hu : ℝ))
    let m₂ := max 1 (Real.sqrt d₂) * (1 + (ℓ_hu : ℝ))
    let r_M1 := schurNormFactor M₁
    ∃ c_M1 ∈ Ioo (0 : ℝ) 1,
      (∀ j : ℕ, Matrix.l2OpNorm (M₁ ^ j) ≤ r_M1 * c_M1 ^ j) ∧
      ∃ r_I > 0, ∃ r_w > 0, ∃ r_u > 0, ∃ r_p > 0, r_I < r₀ ∧
        ∀ {p p_hat : E_z → E_x} {ε_bar e_NN : ℝ}
          {w w' : ℝ → E_w} {x_seq x_star : ℕ → E_x} {u_seq u_star : ℕ → E_u}
          {ζ_seq : ℕ → E_z} {k : ℕ} {w_bar Δu_bar : ℝ},
          IsPerceptionObservationPair X q p ε_bar →
          (∀ ζ ∈ Q, ‖p_hat ζ - p ζ‖ ≤ e_NN) →
          e_NN + ε_bar ≤ r_p →
          IsSampledClosedLoopSequence f univ U_c W q p_hat grad_ϕ grad_ψ H τ η
            w x_seq u_seq ζ_seq →
          IsCompactDisturbanceSignal W W_c w →
          0 ≤ w_bar → w_bar ≤ r_w →
          0 ≤ Δu_bar → Δu_bar ≤ r_u →
          (∀ s ∈ Ioo 0 (samplingTime τ k), HasDerivAt w (w' s) s) →
          (∀ s ∈ Ioo 0 (samplingTime τ k), ‖w' s‖ ≤ w_bar) →
          x_seq 0 ∈ thickenedEquilibriumSet h U_c W_c r_I →
          (∀ j ≤ k,
            IsConstrainedSteadyStateOptimum U_c ϕ ψ h (w (samplingTime τ j)) (samplingTime τ j)
              (u_star j) (x_star j)) →
          (∀ s < k, ‖u_star (s + 1) - u_star s‖ ≤ Δu_bar) →
          (∀ j ≤ k, x_seq j ∈ thickenedEquilibriumSet h U_c W_c r_tr) ∧
          (∀ s < k,
            IsIntervalPlantFlow f X W τ (samplingTime τ s) (x_seq s) (u_seq s) w
              (x_seq (s + 1))) ∧
          (∀ j ≤ k, q (x_seq j) ∈ Q ∧ p_hat (q (x_seq j)) ∈ X) ∧
          let b := r_M1 / (m₁ * (1 - c_M1))
          ‖sampledTrackingError x_seq x_star u_seq u_star k‖ ≤
            (r_M1 * m₂ / m₁) * c_M1 ^ k *
                ‖sampledTrackingError x_seq x_star u_seq u_star 0‖ +
              b * ‖M₃‖ * Real.sqrt (σ_w w_bar) +
              b * Matrix.l2OpNorm M₂ * ‖omegaVec Δu_bar (e_NN + ε_bar)‖) := by
  intro c_P M₁ M₂ M₃ m₁ m₂ r_M1
  rcases isPlantLyapunovFunction_iff.mp hV with ⟨hd₁, hd₂, hd₃, _, _, _, _⟩
  have hcost := isStronglyMonotoneCostPair_of_scalarObjectives hU_open hW_ne hh hgrad hℓ_u hℓ_x
    hμ hlip_ϕ hlip_ψ hsc hUc_sub hUc_conv
  rcases isStronglyMonotoneCostPair_iff.mp hcost with
    ⟨_, hℓ_x', hℓ_hu', _, _, _, _, _, _, _⟩
  rcases satisfiesThm1Conditions_iff.mp hcond with ⟨hτ_cond, hη_cond⟩
  have hc_w_lt : lyapunovDecayFactor d₁ d₂ d₃ τ < 1 :=
    (lyapunovDecayFactor_lt_one_iff hd₁ hd₂ hd₃).mpr hτ_cond
  have hc_P_Ico : c_P ∈ Ico 0 1 := projGradContractionFactor_mem_Ico hμ hμℓ hη_cond
  have hM₁_nonneg : ∀ i j, 0 ≤ M₁ i j :=
    repairedStabilityMatrixM1_nonneg hc_P_Ico.1 (le_of_lt hη_cond.1) hℓ_x' hℓ_hu'
  have hM₁_11 : M₁ 1 1 < 1 := by
    simp only [M₁, repairedStabilityMatrixM1_one_one]
    have h1 : 0 ≤ lyapunovDecayFactor d₁ d₂ d₃ τ * η * ℓ_x * (ℓ_hu : ℝ) ^ 2 := by
      have hcw0 := lyapunovDecayFactor_nonneg d₁ d₂ d₃ τ
      have hη0 := le_of_lt hη_cond.1
      positivity
    nlinarith [hc_P_Ico.1, hc_w_lt]
  have hM₁_tr : M₁.trace < 1 + M₁.det :=
    (trace_lt_one_add_det_repairedStabilityMatrixM1_iff hd₁ hd₂).mpr hsg
  rcases schurNormFactor_pos_and_exists_decay hM₁_nonneg hM₁_11 hM₁_tr with
    ⟨hr_M1, c_M1, hc_M1, hSchur⟩
  refine ⟨c_M1, hc_M1, hSchur, ?_⟩
  exact thm1_sampled_transient_bound_local_invariance_of_schur hτ hU_open hW_ne hU_ne hU_closed
    hU_compact hUc_sub hUc_conv hWc_compact hWc_sub hh hV hgrad hℓ_u hℓ_x hμ hlip_ϕ hlip_ψ hsc
    hlip hμℓ hη_cond hr_M1 hc_M1 hSchur hr₀ hr_tr_lt hXr_sub hQ_sub hdiam_U hdiam_X hdiam_Uc0
    hdiam_Xeq0 hr_hom

/-- **Theorem 1 with local positive invariance (small initial tracking-error form)**
(`main-corrected-2.tex`, Theorem 1, lines 602–626): for *any* radii
`0 < r₀ \le r_{\mathrm{tr}} < r`
(without diameter restrictions on `\mathcal{U}_c` or `\mathcal{X}_{eq}`), there exist
`r_I, r_w, r_u, r_p > 0` (`r_I < r_0`) such that for any perception pair `(p, \bar\varepsilon)`
and NN approximation `\hat p` with `e_{\mathrm{NN}} + \bar\varepsilon \le r_p`, whenever
`\|u_0 - u_0^*\| < r_I`, `\|x_0 - h(u_0, w(0))\| < r_I`, `w_bar \le r_w`, and `\Delta u \le r_u`,
the trajectory stays positively invariant in `\mathcal{X}_{\mathrm{tr}} \subseteq X`, keeps
`q(x_k) \in Q` and `\hat p(q(x_k)) \in X`, and satisfies Eq. (15). -/
theorem thm1_sampled_transient_bound_local_invariance_smallInit
    [NormedAddCommGroup E_w] [NormedSpace ℝ E_w] [TopologicalSpace E_z]
    {f : E_x → E_u → E_w → E_x}
    {X : Set E_x} {U U_c : Set E_u} {W W_c : Set E_w} {Q : Set E_z}
    {h : E_u → E_w → E_x} {h_u : E_u → E_x} {h_w : E_w → E_x} {ℓ_hu ℓ_hw : ℝ≥0}
    {V : E_x → E_u → E_w → ℝ} {q : E_x → E_z}
    {ϕ : E_u → ℝ → ℝ} {ψ : E_x → ℝ → ℝ}
    {grad_ϕ : ℝ → E_u → E_u} {grad_ψ : ℝ → E_x → E_x}
    {H : E_u → (E_u →L[ℝ] E_x)}
    {d₁ d₂ d₃ ℓ_u ℓ_x μ ℓ τ η r₀ r_tr r : ℝ} {σ_w : ℝ → ℝ}
    (hτ : 0 < τ) (hU_open : IsOpen U) (hW_ne : W.Nonempty)
    (hU_ne : U_c.Nonempty) (hU_closed : IsClosed U_c) (hU_compact : IsCompact U_c)
    (hUc_sub : U_c ⊆ U) (hUc_conv : Convex ℝ U_c)
    (hWc_compact : IsCompact W_c) (hWc_sub : W_c ⊆ W)
    (hh : IsSteadyStateEquilibriumMap f X U W h h_u h_w ℓ_hu ℓ_hw)
    (hV : IsPlantLyapunovFunction f X U W h V d₁ d₂ d₃ σ_w)
    (hgrad : HasSteadyStateObjectiveGradients U X W ϕ ψ h grad_ϕ grad_ψ H)
    (hℓ_u : 0 ≤ ℓ_u) (hℓ_x : 0 ≤ ℓ_x) (hμ : 0 < μ)
    (hlip_ϕ : ∀ t, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖grad_ϕ t u₁ - grad_ϕ t u₂‖ ≤ ℓ_u * ‖u₁ - u₂‖)
    (hlip_ψ : ∀ t, ∀ x₁ ∈ X, ∀ x₂ ∈ X,
      ‖grad_ψ t x₁ - grad_ψ t x₂‖ ≤ ℓ_x * ‖x₁ - x₂‖)
    (hsc : ∀ t, ∀ w ∈ W, StrongConvexOn U μ (steadyStateObjective ϕ ψ h w t))
    (hlip : ∀ t, ∀ w_val ∈ W, ∀ u₁ ∈ U, ∀ u₂ ∈ U,
      ‖trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₁ -
        trueCompositeGrad grad_ϕ grad_ψ H h t w_val u₂‖ ≤ ℓ * ‖u₁ - u₂‖)
    (hμℓ : μ ≤ ℓ)
    (hcond : SatisfiesThm1Conditions d₁ d₂ d₃ μ ℓ τ η)
    (hsg : 2 * lyapunovDecayFactor d₁ d₂ d₃ τ * η * ℓ_x * (ℓ_hu : ℝ) ^ 2 <
      (1 - projGradContractionFactor η μ ℓ) * (1 - lyapunovDecayFactor d₁ d₂ d₃ τ))
    (hr₀ : 0 < r₀) (hr₀_tr : r₀ ≤ r_tr) (hr_tr_lt : r_tr < r)
    (hXr_sub : thickenedEquilibriumSet h U_c W_c r ⊆ X)
    (hQ_sub : perceptionTrainingSet q h U_c W_c r_tr ⊆ Q) :
    (let c_P := projGradContractionFactor η μ ℓ
    let M₁ := repairedStabilityMatrixM1 c_P d₁ d₂ d₃ τ η ℓ_x (ℓ_hu : ℝ)
    let M₂ := repairedStabilityMatrixM2 c_P d₂ η ℓ_x (ℓ_hu : ℝ)
    let M₃ := repairedStabilityVectorM3 d₁ d₂ τ η ℓ_x (ℓ_hu : ℝ)
    let m₁ := min 1 (Real.sqrt d₁) / (1 + (ℓ_hu : ℝ))
    let m₂ := max 1 (Real.sqrt d₂) * (1 + (ℓ_hu : ℝ))
    ∃ r_M1 > 0, ∃ c_M1 ∈ Ioo (0 : ℝ) 1,
      (∀ j : ℕ, Matrix.l2OpNorm (M₁ ^ j) ≤ r_M1 * c_M1 ^ j) ∧
      ∃ r_I > 0, ∃ r_w > 0, ∃ r_u > 0, ∃ r_p > 0, r_I < r₀ ∧
        ∀ {p p_hat : E_z → E_x} {ε_bar e_NN : ℝ}
          {w w' : ℝ → E_w} {x_seq x_star : ℕ → E_x} {u_seq u_star : ℕ → E_u}
          {ζ_seq : ℕ → E_z} {k : ℕ} {w_bar Δu_bar : ℝ},
          IsPerceptionObservationPair X q p ε_bar →
          (∀ ζ ∈ Q, ‖p_hat ζ - p ζ‖ ≤ e_NN) →
          e_NN + ε_bar ≤ r_p →
          IsSampledClosedLoopSequence f univ U_c W q p_hat grad_ϕ grad_ψ H τ η
            w x_seq u_seq ζ_seq →
          IsCompactDisturbanceSignal W W_c w →
          0 ≤ w_bar → w_bar ≤ r_w →
          0 ≤ Δu_bar → Δu_bar ≤ r_u →
          (∀ s ∈ Ioo 0 (samplingTime τ k), HasDerivAt w (w' s) s) →
          (∀ s ∈ Ioo 0 (samplingTime τ k), ‖w' s‖ ≤ w_bar) →
          ‖u_seq 0 - u_star 0‖ < r_I →
          ‖x_seq 0 - h (u_seq 0) (w (samplingTime τ 0))‖ < r_I →
          (∀ j ≤ k,
            IsConstrainedSteadyStateOptimum U_c ϕ ψ h (w (samplingTime τ j)) (samplingTime τ j)
              (u_star j) (x_star j)) →
          (∀ s < k, ‖u_star (s + 1) - u_star s‖ ≤ Δu_bar) →
          (∀ j ≤ k, x_seq j ∈ thickenedEquilibriumSet h U_c W_c r_tr) ∧
          (∀ s < k,
            IsIntervalPlantFlow f X W τ (samplingTime τ s) (x_seq s) (u_seq s) w
              (x_seq (s + 1))) ∧
          (∀ j ≤ k, q (x_seq j) ∈ Q ∧ p_hat (q (x_seq j)) ∈ X) ∧
          let b := r_M1 / (m₁ * (1 - c_M1))
          ‖sampledTrackingError x_seq x_star u_seq u_star k‖ ≤
            (r_M1 * m₂ / m₁) * c_M1 ^ k *
                ‖sampledTrackingError x_seq x_star u_seq u_star 0‖ +
              b * ‖M₃‖ * Real.sqrt (σ_w w_bar) +
              b * Matrix.l2OpNorm M₂ * ‖omegaVec Δu_bar (e_NN + ε_bar)‖) := by
  intro c_P M₁ M₂ M₃ m₁ m₂
  rcases isPlantLyapunovFunction_iff.mp hV with ⟨hd₁, hd₂, hd₃, hσ, _, hquad, _⟩
  have hcost := isStronglyMonotoneCostPair_of_scalarObjectives hU_open hW_ne hh hgrad hℓ_u hℓ_x
    hμ hlip_ϕ hlip_ψ hsc hUc_sub hUc_conv
  rcases isStronglyMonotoneCostPair_iff.mp hcost with
    ⟨_, hℓ_x', hℓ_hu', _, _, _, _, _, _, _⟩
  rcases satisfiesThm1Conditions_iff.mp hcond with ⟨hτ_cond, hη_cond⟩
  have hc_w_lt : lyapunovDecayFactor d₁ d₂ d₃ τ < 1 :=
    (lyapunovDecayFactor_lt_one_iff hd₁ hd₂ hd₃).mpr hτ_cond
  have hc_P_Ico : c_P ∈ Ico 0 1 := projGradContractionFactor_mem_Ico hμ hμℓ hη_cond
  have hM₁_nonneg : ∀ i j, 0 ≤ M₁ i j :=
    repairedStabilityMatrixM1_nonneg hc_P_Ico.1 (le_of_lt hη_cond.1) hℓ_x' hℓ_hu'
  have hM₁_11 : M₁ 1 1 < 1 := by
    simp only [M₁, repairedStabilityMatrixM1_one_one]
    have h1 : 0 ≤ lyapunovDecayFactor d₁ d₂ d₃ τ * η * ℓ_x * (ℓ_hu : ℝ) ^ 2 := by
      have hcw0 := lyapunovDecayFactor_nonneg d₁ d₂ d₃ τ
      have hη0 := le_of_lt hη_cond.1
      positivity
    nlinarith [hc_P_Ico.1, hc_w_lt]
  have hM₁_tr : M₁.trace < 1 + M₁.det :=
    (trace_lt_one_add_det_repairedStabilityMatrixM1_iff hd₁ hd₂).mpr hsg
  rcases exists_l2OpNorm_pow_le_of_nonneg_trace_lt_one_add_det hM₁_nonneg hM₁_11 hM₁_tr with
    ⟨r_M1, hr_M1, c_M1, hc_M1, hSchur⟩
  have hXeq : IsCompact (equilibriumSet h U_c W_c) :=
    isCompact_equilibriumSet hU_compact hWc_compact
      ((isSteadyStateEquilibriumMap_iff.mp hh).1.continuousOn.mono
        (prod_mono hUc_sub hWc_sub))
  have htr_pos : 0 < r_tr := lt_of_lt_of_le hr₀ hr₀_tr
  rcases exists_budget_thresholds hr_M1 ⟨le_of_lt hc_M1.1, hc_M1.2⟩ hd₁ hτ hσ
      (Matrix.l2OpNorm_nonneg M₂) (norm_nonneg M₃) hr₀ htr_pos hr_tr_lt
      (by positivity : 0 ≤ 1 + Real.sqrt d₂) htr_pos with
    ⟨r_I, hr_I_pos, r_w, hr_w_pos, r_u, hr_u_pos, r_p, hr_p_pos, hr_I_r0, hr_I_tr, htr_rp_r,
      h_thr⟩
  refine ⟨r_M1, hr_M1, c_M1, hc_M1, hSchur, r_I, hr_I_pos, r_w, hr_w_pos, r_u, hr_u_pos,
    r_p, hr_p_pos, hr_I_r0, ?_⟩
  intro p p_hat ε_bar e_NN w w' x_seq x_star u_seq u_star ζ_seq k w_bar Δu_bar
    hp hNN he_p hsamp hw_sig hw_bar hw_le hΔu_bar hΔu_le hw_deriv hw_bound hu0_err hx0_err hopt
    hΔu_seq
  rcases isSampledClosedLoopSequence_iff.mp hsamp with
    ⟨hτ_pos, hη_pos, hu0_mem, _, hζ_eq, hu_rec⟩
  have hW_sub := (isCompactDisturbanceSignal_iff.mp hw_sig).1
  have hw0_Wc : w (samplingTime τ 0) ∈ W_c :=
    (isCompactDisturbanceSignal_iff.mp hw_sig).2.2.2 _ (by rw [samplingTime_zero])
  have hu_star : ∀ j ≤ k,
      GameTheory.IsVariationalInequalitySol U_c
        (trueCompositeGrad grad_ϕ grad_ψ H h (samplingTime τ j) (w (samplingTime τ j)))
        (u_star j) ∧
        x_star j = h (u_star j) (w (samplingTime τ j)) := by
    intro j hj
    have hwj : w (samplingTime τ j) ∈ W := hW_sub
      ((isCompactDisturbanceSignal_iff.mp hw_sig).2.2.2 _
        (by rw [samplingTime_def]; exact mul_nonneg (Nat.cast_nonneg j) (le_of_lt hτ_pos)))
    have hred := isConstrainedSteadyStateOptimum_iff_isReducedSteadyStateOptimum.mp (hopt j hj)
    exact ⟨hred.1.isVariationalInequalitySol hUc_conv
      (hgrad.hasFDerivAt_steadyStateObjective
        (fun u' hu' w' hw' ↦ ((isSteadyStateEquilibriumMap_iff.mp hh).2.1 u' hu' w' hw').1)
        hwj (hUc_sub (isReducedSteadyStateOptimum_iff.mp hred.1).1)), hred.2⟩
  have hx0_tr : x_seq 0 ∈ thickenedEquilibriumSet h U_c W_c r_tr :=
    mem_thickenedEquilibriumSet_iff.mpr
      ⟨h (u_seq 0) (w (samplingTime τ 0)),
        mem_equilibriumSet_iff.mpr ⟨u_seq 0, hu0_mem, w (samplingTime τ 0), hw0_Wc, rfl⟩,
        x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)), lt_of_lt_of_le hx0_err hr_I_tr,
        add_sub_cancel _ _⟩
  have hx0_X : x_seq 0 ∈ X := hXr_sub <|
    closedThickenedEquilibriumSet_subset_thickenedEquilibriumSet hr_tr_lt <|
      thickenedEquilibriumSet_subset_closedThickenedEquilibriumSet le_rfl hx0_tr
  have hω₀_bound :
      ‖omegaVec ‖u_seq 0 - u_star 0‖
        (Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
          (u_seq 0) (w (samplingTime τ 0))))‖ ≤ (1 + Real.sqrt d₂) * r_I := by
    have hV0_le : Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
        (u_seq 0) (w (samplingTime τ 0))) ≤ Real.sqrt d₂ * r_I := by
      have hq0 := (hquad (x_seq 0) hx0_X (u_seq 0) (hUc_sub hu0_mem) (w (samplingTime τ 0))
        (hW_sub hw0_Wc)).2
      calc Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
              (u_seq 0) (w (samplingTime τ 0)))
          ≤ Real.sqrt (d₂ * ‖x_seq 0 - h (u_seq 0) (w (samplingTime τ 0))‖ ^ 2) :=
            Real.sqrt_le_sqrt hq0
        _ = Real.sqrt d₂ * ‖x_seq 0 - h (u_seq 0) (w (samplingTime τ 0))‖ := by
            rw [Real.sqrt_mul (le_of_lt hd₂), Real.sqrt_sq (norm_nonneg _)]
        _ ≤ Real.sqrt d₂ * r_I :=
            mul_le_mul_of_nonneg_left (le_of_lt hx0_err) (Real.sqrt_nonneg _)
    rw [← Real.sqrt_sq (norm_nonneg _),
      ← Real.sqrt_sq (mul_nonneg (by positivity) (le_of_lt hr_I_pos))]
    apply Real.sqrt_le_sqrt
    rw [norm_omegaVec_sq]
    have hs1 : ‖u_seq 0 - u_star 0‖ ^ 2 ≤ r_I ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_of_lt hu0_err) 2
    have hs2 : Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
        (u_seq 0) (w (samplingTime τ 0))) ^ 2 ≤ (Real.sqrt d₂ * r_I) ^ 2 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg _) hV0_le 2
    nlinarith [mul_nonneg (sq_nonneg r_I) (Real.sqrt_nonneg d₂)]
  have hx0_Q := mem_Q_and_p_hat_mem_X_of_mem_thickened hp hQ_sub hXr_sub hNN (by linarith) hx0_tr
  have he_nonneg : 0 ≤ e_NN + ε_bar :=
    add_nonneg (le_trans (norm_nonneg _) (hNN _ hx0_Q.1)) (isPerceptionObservationPair_iff.mp hp).1
  have h_thr_ineq := h_thr hw_bar hw_le hΔu_bar hΔu_le he_nonneg he_p
  have h_budget :
      (r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
        (Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
          (u_seq 0) (w (samplingTime τ 0))))‖ +
        (r_M1 / (1 - c_M1)) *
          (Matrix.l2OpNorm M₂ * (Δu_bar + (e_NN + ε_bar)) +
            ‖M₃‖ * Real.sqrt (σ_w w_bar))) /
          Real.sqrt d₁ + Real.sqrt (τ / d₁) * Real.sqrt (σ_w w_bar) < r_tr := by
    have h0_le : r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
        (Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
          (u_seq 0) (w (samplingTime τ 0))))‖ / Real.sqrt d₁ ≤
        (r_M1 * (1 + Real.sqrt d₂) / Real.sqrt d₁) * r_I := by
      have h1 := mul_le_mul_of_nonneg_left hω₀_bound (le_of_lt hr_M1)
      have h2 := div_le_div_of_nonneg_right h1 (Real.sqrt_nonneg d₁)
      have h_eq : r_M1 * ((1 + Real.sqrt d₂) * r_I) / Real.sqrt d₁ =
          (r_M1 * (1 + Real.sqrt d₂) / Real.sqrt d₁) * r_I := by ring
      linarith
    have h_split :
        (r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
          (Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
            (u_seq 0) (w (samplingTime τ 0))))‖ +
          (r_M1 / (1 - c_M1)) *
            (Matrix.l2OpNorm M₂ * (Δu_bar + (e_NN + ε_bar)) +
              ‖M₃‖ * Real.sqrt (σ_w w_bar))) /
            Real.sqrt d₁ + Real.sqrt (τ / d₁) * Real.sqrt (σ_w w_bar) =
        r_M1 * ‖omegaVec ‖u_seq 0 - u_star 0‖
          (Real.sqrt (V (x_seq 0 - h (u_seq 0) (w (samplingTime τ 0)))
            (u_seq 0) (w (samplingTime τ 0))))‖ / Real.sqrt d₁ +
        (r_M1 / (1 - c_M1)) * Matrix.l2OpNorm M₂ * (Δu_bar + (e_NN + ε_bar)) / Real.sqrt d₁ +
        ((r_M1 / (1 - c_M1)) * ‖M₃‖ / Real.sqrt d₁ + Real.sqrt (τ / d₁)) *
          Real.sqrt (σ_w w_bar) := by ring
    rw [h_split]
    linarith
  rcases sampled_closedLoop_local_invariance_of_budget hsamp hU_ne hU_closed hXeq hh hw_sig hV hp
      hcost hlip hμℓ hη_cond hr_M1 ⟨le_of_lt hc_M1.1, hc_M1.2⟩ hSchur hr_tr_lt hXr_sub
      hQ_sub hNN (by linarith) hw_bar hΔu_bar hw_deriv hw_bound (fun j hj ↦ (hu_star j hj).1)
      hΔu_seq hx0_tr h_budget with
    ⟨hx_in, hflows_X, hQ_mem⟩
  refine ⟨hx_in, hflows_X, hQ_mem, ?_⟩
  exact sampled_transient_bound_of_schur_prefix hτ_pos hη_pos hu0_mem hU_ne hU_closed hh hw_sig hV
    hp hcost hlip hμℓ hη_cond hr_M1 ⟨le_of_lt hc_M1.1, hc_M1.2⟩ hNN hSchur hx0_X hflows_X
    (fun j _ ↦ hζ_eq j) (fun s _ ↦ hu_rec s) hw_bar hw_deriv hw_bound hQ_mem hu_star hΔu_seq

end LocalInvariance

end Papers.arxiv_2211_10020
