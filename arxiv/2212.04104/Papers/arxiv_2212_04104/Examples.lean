module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiheng Wei, Linlin Zhao, Kai Cao, Jinde
   Cao, "Some useful inequalities for nabla tempered fractional calculus", arXiv:2212.04104,
   https://arxiv.org/abs/2212.04104. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04104.SumInequalities
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Benchmark Examples and Order-Zero Limit (`Section 4`)

This module formalizes the mathematical content of Section 4 (`Example 4.1`--`Example 4.6`,
corresponding to `\label{Example2}`--`\label{Example7}`, together with the `α → 0⁺` limit
identities `\lim_{\alpha \to 0^+} {}_{a}^{\mathrm{G}}\nabla_k^{-\alpha, w(k)} x(k) = x(k)` and
`\lim_{\alpha \to 0^+} e(k) = 0` in `Example 4.3`) of `arXiv:2212.04104v1`, providing concrete
intended-domain witnesses confirming joint hypothesis satisfiability across the core theorems of
the paper.

## Main declarations

* `Papers.arxiv_2212_04104.tendsto_glNabla_neg_zero`,
  `Papers.arxiv_2212_04104.tendsto_temperedGLNabla_neg_zero`,
  `Papers.arxiv_2212_04104.tendsto_example4_cauchy_error_zero`:
  exact `α → 0⁺` limits `\lim_{\alpha \to 0^+} {}_{a}^{\mathrm{G}}\nabla_k^{-\alpha} x(k) = x(k)`,
  `\lim_{\alpha \to 0^+} {}_{a}^{\mathrm{G}}\nabla_k^{-\alpha, w(k)} x(k) = x(k)`, and
  `\lim_{\alpha \to 0^+} e(k) = 0` (`Example 4.3`).
* `Papers.arxiv_2212_04104.example2_error_at_succ`,
  `Papers.arxiv_2212_04104.example2_positive_linear_weight`,
  `Papers.arxiv_2212_04104.example2_negative_linear_weight`,
  `Papers.arxiv_2212_04104.example2_case1_case3_sin`,
  `Papers.arxiv_2212_04104.example2_case1_to_4_trig`,
  `Papers.arxiv_2212_04104.example2_exp_weights_rescaled_quadratic`,
  `Papers.arxiv_2212_04104.example2_exp_dec_fixed_quadratic_counterexample`,
  `Papers.arxiv_2212_04104.example2_neg_weight_rescaled_concave`:
  initial-step identities `e(a + 1) = -x(a + 1)^2` and `e(a + 1) = 0`, nonpositivity `e(k) ≤ 0`
  for `V(u) = u^2` and `V(u) = |u|` under both `w(k) = 0.5 (k - a)` and `w(k) = 0.5 (a - k)` across
  `sin(10k)` and `cos(10k)` (plus `V(u) = |u|` and the rescaled potential `V_k(u) = w(k) u^2`
  under `w(k) = 0.4^{±(k - a)} + 0.5`, and a counterexample showing `e(a + 2) > 0` for the
  `k`-independent `V(u) = u^2` under decreasing `w(k) = 0.4^{k - a} + 0.5`), and concavity
  (non-convexity) of the rescaled functions `z ↦ w_k V(w_k⁻¹ z)` when `w_k < 0`
  (`Example 4.1`).
* `Papers.arxiv_2212_04104.oscillatingWeight`,
  `Papers.arxiv_2212_04104.example3_chebyshev_error_nonneg`:
  the four same-sign oscillating tempering weights `(-1)^{⌊k - a⌋} ± 2` and `sin(k - a) ± 2` shared
  across `Example 4.2`--`Example 4.6`, and the `Example 4.2` Chebyshev sum
  benchmark across all four synchronous pairs and all four oscillating weights.
* `Papers.arxiv_2212_04104.example4_cauchy_error_nonpos`:
  `Example 4.3` Cauchy--Schwarz sum benchmark across all four sequence families
  (including arbitrary additive and multiplicative real noise sequences `ν₁, ν₂`) and all four
  oscillating weights `(-1)^{⌊k - a⌋} ± 2` and `sin(k - a) ± 2`.
* `Papers.arxiv_2212_04104.example5_jensen_error_nonpos`:
  `Example 4.4` Jensen sum benchmark across all four convex functions
  (`|z|^(3/2)`, `z^2`, `exp(0.5 z)`, and their pointwise maximum) and all four oscillating weights.
* `Papers.arxiv_2212_04104.example6_example7_holder_minkowski`:
  `Example 4.5` and `Example 4.6` (`\label{Example6}` and `\label{Example7}`) Hölder (`p = 3/2` and
  `p = 1/2`) and sharp repaired Minkowski (`p = 3/2` and `p = 1/2`) benchmarks across all four
  positive sequence families (including arbitrary noise sequences `|ν| + 0.01`) and all four
  oscillating weights `(-1)^{⌊k - a⌋} ± 2` and `sin(k - a) ± 2`.

## Source correspondence

* `tran-l-template.tex` (`arXiv:2212.04104v1`):
  - `Example 4.1`: `example2_error_at_succ`,
    `example2_positive_linear_weight`, `example2_negative_linear_weight`,
    `example2_case1_case3_sin`, `example2_case1_to_4_trig`,
    `example2_exp_weights_rescaled_quadratic`,
    `example2_exp_dec_fixed_quadratic_counterexample`,
    `example2_neg_weight_rescaled_concave`.
  - `Example 4.2`: `example3_chebyshev_error_nonneg`.
  - `Example 4.3`: `tendsto_glNabla_neg_zero`,
    `tendsto_temperedGLNabla_neg_zero`, `tendsto_example4_cauchy_error_zero`,
    `example4_cauchy_error_nonpos`.
  - `Example 4.4`: `example5_jensen_error_nonpos`.
  - `Example 4.5`, `Example 4.6`:
    `example6_example7_holder_minkowski`.

## Formalization Notes

* `Example 4.1`: for a fixed `k`-independent `V` (`V(u) = u^2` or
  `V(u) = |u|`), replacing `w(k) = 0.5 (k - a)` by `-w(k) = 0.5 (a - k)` leaves `e(k)` invariant
  by weight scale invariance (`Lemma 2.2`), so `e(k) ≤ 0` indeed holds for both
  `w(k) = 0.5 (k - a)` and `w(k) = 0.5 (a - k)` (`example2_negative_linear_weight`). However, when
  `w(k) < 0`, the rescaled potentials `W_k(z) = w(k) V(w(k)⁻¹ z)` equal `w(k)⁻¹ z^2` and `-|z|`,
  which are concave rather than convex (`example2_neg_weight_rescaled_concave`), contrary to the
  prose statement in `Example 4.1` that `W(z(k))` is convex when `w(k) < 0`. Moreover, for the
  positive exponential weights `w(k) = 0.4^{±(k - a)} + 0.5` (`w(a) = 1.5 ≠ 0`), `V(u) = |u|`
  holds unconditionally via `Corollary 2` (`temperedGLNabla_abs_le`), and `Theorem 3.6` holds for
  both exponential weights when `V_k(u) = w(k)⁻¹ W(w(k) u) = w(k) u^2` uses the `k`-independent
  convex potential `W(z) = z^2` (`example2_exp_weights_rescaled_quadratic`), whereas the
  `k`-independent `V(u) = u^2` can satisfy `e(a + 2) > 0` under decreasing
  `w(k) = 0.4^{k - a} + 0.5` (`example2_exp_dec_fixed_quadratic_counterexample`).
* `Example 4.6`: evaluates the tempered error `e(k)` with `, w(k)` on both
  right-hand side terms, matching the sharp repaired statement of `Theorem 3.19`.
-/

public section

open Filter Finset Topology

namespace Papers.arxiv_2212_04104

/-! ### Exact Order-Zero Fractional Sum Limits -/

private lemma gamma_add_nat_div_gamma (m : ℕ) {α : ℝ} (hα : 0 < α) :
    Real.Gamma ((m : ℝ) + α) / Real.Gamma α = ∏ i ∈ Finset.range m, ((i : ℝ) + α) := by
  induction m with
  | zero =>
    simp [div_self (Real.Gamma_pos_of_pos hα).ne']
  | succ d ih =>
    have hd_pos : 0 < (d : ℝ) + α := by positivity
    have hstep : ((d + 1 : ℕ) : ℝ) + α = ((d : ℝ) + α) + 1 := by push_cast; ring
    rw [hstep, Real.Gamma_add_one hd_pos.ne', mul_div_assoc, ih, Finset.prod_range_succ, mul_comm]

private lemma tendsto_risingPow_div_gamma_zero (n : ℕ) :
    Tendsto (fun α : ℝ ↦ Real.risingPow ((n : ℝ) + 1) (α - 1) / Real.Gamma α)
      (𝓝[>] (0 : ℝ)) (𝓝 (if n = 0 then (1 : ℝ) else 0)) := by
  cases n with
  | zero =>
    have h_eq : ∀ᶠ α in 𝓝[>] (0 : ℝ),
        Real.risingPow ((0 : ℕ) + 1 : ℝ) (α - 1) / Real.Gamma α = 1 := by
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      rw [Real.risingPow_def]
      simp only [Nat.cast_zero, zero_add, Real.Gamma_one, div_one]
      have hsub : 1 + (α - 1) = α := by ring
      rw [hsub, div_self (Real.Gamma_pos_of_pos hα).ne']
    exact tendsto_const_nhds.congr' (EventuallyEq.symm h_eq)
  | succ k =>
    let P : ℝ → ℝ := fun α ↦
      (∏ i ∈ Finset.range (k + 1), ((i : ℝ) + α)) / Real.Gamma (((k + 1 : ℕ) : ℝ) + 1)
    have h_eq : ∀ᶠ α in 𝓝[>] (0 : ℝ),
        Real.risingPow (((k + 1 : ℕ) : ℝ) + 1) (α - 1) / Real.Gamma α = P α := by
      filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
      rw [Real.risingPow_def, div_right_comm]
      have harg : (((k + 1 : ℕ) : ℝ) + 1) + (α - 1) = ((k + 1 : ℕ) : ℝ) + α := by ring
      rw [harg, gamma_add_nat_div_gamma (k + 1) hα]
    have hprod_cont : ∀ m : ℕ, Continuous (fun α : ℝ ↦ ∏ i ∈ Finset.range m, ((i : ℝ) + α)) := by
      intro m
      induction m with
      | zero => simpa using continuous_const
      | succ d ih =>
        simp only [Finset.prod_range_succ]
        exact ih.mul (continuous_const.add continuous_id')
    have hP_cont : Continuous P := (hprod_cont (k + 1)).div_const _
    have hP0 : P 0 = 0 := by
      dsimp [P]
      have hprod0 : (∏ i ∈ Finset.range (k + 1), ((i : ℝ) + 0)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.succ_pos k)) (by simp)
      rw [hprod0, zero_div]
    have h_lim : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝 (P 0)) :=
      (hP_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    rw [hP0] at h_lim
    simpa only [Nat.succ_ne_zero, ↓reduceIte] using h_lim.congr' (EventuallyEq.symm h_eq)

private lemma tendsto_sum_range_nhds {E : Type*} [NormedAddCommGroup E] {l : Filter ℝ}
    (m : ℕ) (f : ℕ → ℝ → E) (g : ℕ → E)
    (hf : ∀ r ∈ Finset.range m, Tendsto (f r) l (𝓝 (g r))) :
    Tendsto (fun α ↦ ∑ r ∈ Finset.range m, f r α) l (𝓝 (∑ r ∈ Finset.range m, g r)) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ d ih =>
    simp only [Finset.sum_range_succ]
    refine (ih fun r hr ↦ hf r (Finset.mem_range.mpr (Nat.lt_succ_of_lt
      (Finset.mem_range.mp hr)))).add (hf d (Finset.mem_range.mpr (Nat.lt_succ_self d)))

/-- **Order-zero right-hand limit of untempered fractional sum**: for every `a : ℝ`,
`k ∈ discreteRay (a + 1)`, and `x : ℝ → E` in a normed real vector space,
`\lim_{α → 0⁺} {}_{a}^{\mathrm{G}}\nabla_k^{-α} x(k) = x(k)`. -/
theorem tendsto_glNabla_neg_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a k : ℝ} (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → E) :
    Tendsto (fun α : ℝ ↦ glNabla a (-α) x k) (𝓝[>] (0 : ℝ)) (𝓝 (x k)) := by
  obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hk
  have h_eq : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      glNabla a (-α) x (a + 1 + (m : ℝ)) =
        ∑ r ∈ Finset.range (m + 1),
          (Real.risingPow ((m - r : ℕ) + 1 : ℝ) (α - 1) / Real.Gamma α) •
            x (a + 1 + (r : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    have hG : Real.Gamma (-(-α)) ≠ 0 := by rw [neg_neg]; exact (Real.Gamma_pos_of_pos hα).ne'
    rw [glNabla_eq_raySum_risingPow hG hk, neg_neg,
      DiscreteFractional.raySum_add_natCast (a + 1) m
        (fun j ↦ (Real.risingPow (a + 1 + (m : ℝ) - j + 1) (α - 1)) • x j),
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrle : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [smul_smul, show a + 1 + (m : ℝ) - (a + 1 + (r : ℝ)) + 1 = ((m - r : ℕ) + 1 : ℝ) by
        rw [Nat.cast_sub hrle]; ring,
      inv_mul_eq_div]
  have h_lim : Tendsto (fun α : ℝ ↦ ∑ r ∈ Finset.range (m + 1),
        (Real.risingPow ((m - r : ℕ) + 1 : ℝ) (α - 1) / Real.Gamma α) • x (a + 1 + (r : ℝ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ r ∈ Finset.range (m + 1),
        (if m - r = 0 then (1 : ℝ) else 0) • x (a + 1 + (r : ℝ)))) :=
    tendsto_sum_range_nhds (m + 1) _ _ fun r _ ↦
      (tendsto_risingPow_div_gamma_zero (m - r)).smul_const (x (a + 1 + (r : ℝ)))
  have h_sum_eq : ∑ r ∈ Finset.range (m + 1),
      (if m - r = 0 then (1 : ℝ) else 0) • x (a + 1 + (r : ℝ)) = x (a + 1 + (m : ℝ)) := by
    rw [Finset.sum_eq_single m]
    · simp
    · intro r hr hne
      have hrlt : r < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)) hne
      have hne0 : m - r ≠ 0 := Nat.sub_ne_zero_iff_lt.mpr hrlt
      simp [hne0]
    · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hmem
  rw [h_sum_eq] at h_lim
  exact h_lim.congr' (EventuallyEq.symm h_eq)

/-- **Order-zero right-hand limit of tempered fractional sum**: if `w k ≠ 0`, then
`\lim_{α → 0⁺} {}_{a}^{\mathrm{G}}\nabla_k^{-α, w(k)} x(k) = x(k)`. -/
theorem tendsto_temperedGLNabla_neg_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a k : ℝ} (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) {w : ℝ → ℝ} (hwk : w k ≠ 0)
    (x : ℝ → E) :
    Tendsto (fun α : ℝ ↦ temperedGLNabla a (-α) w x k) (𝓝[>] (0 : ℝ)) (𝓝 (x k)) := by
  have h := (tendsto_glNabla_neg_zero hk (fun j ↦ w j • x j)).const_smul (w k)⁻¹
  rw [inv_smul_smul₀ hwk] at h
  exact h.congr fun α ↦ (temperedGLNabla_def a (-α) w x k).symm

/-- **Order-zero right-hand limit of the Cauchy--Schwarz fractional sum discrepancy**: for
`k ∈ discreteRay (a + 1)` and `w k ≠ 0`, the Cauchy--Schwarz error
`e_α(k) = ({}_a^{\mathrm{G}}\nabla_k^{-α, w} (u v)(k))^2 -`
`({}_a^{\mathrm{G}}\nabla_k^{-α, w} u^2(k)) ({}_a^{\mathrm{G}}\nabla_k^{-α, w} v^2(k))`
converges to `0` as `α → 0⁺`. -/
theorem tendsto_example4_cauchy_error_zero {a k : ℝ}
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) {w : ℝ → ℝ} (hwk : w k ≠ 0)
    (u v : ℝ → ℝ) :
    Tendsto (fun α : ℝ ↦
      (temperedGLNabla a (-α) w (fun j ↦ u j * v j) k) ^ 2 -
        temperedGLNabla a (-α) w (fun j ↦ (u j) ^ 2) k *
          temperedGLNabla a (-α) w (fun j ↦ (v j) ^ 2) k)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h1 := (tendsto_temperedGLNabla_neg_zero hk hwk (fun j ↦ u j * v j)).pow 2
  have h2 := (tendsto_temperedGLNabla_neg_zero hk hwk (fun j ↦ (u j) ^ 2)).mul
    (tendsto_temperedGLNabla_neg_zero hk hwk (fun j ↦ (v j) ^ 2))
  have hsub := h1.sub h2
  have hzero : (u k * v k) ^ 2 - u k ^ 2 * v k ^ 2 = 0 := by ring
  rwa [hzero] at hsub

/-! ### Verified Benchmark Instances -/

/-- The four same-sign nonvanishing oscillating tempering weights `(-1)^{⌊j - a⌋} + 2`,
`(-1)^{⌊j - a⌋} - 2`, `sin(j - a) + 2`, and `sin(j - a) - 2` shared across the fractional sum
benchmarks. -/
noncomputable def oscillatingWeight (a : ℝ) : Fin 4 → ℝ → ℝ :=
  ![fun j ↦ (-1 : ℝ) ^ Int.floor (j - a) + 2,
    fun j ↦ (-1 : ℝ) ^ Int.floor (j - a) - 2,
    fun j ↦ Real.sin (j - a) + 2,
    fun j ↦ Real.sin (j - a) - 2]

theorem oscillatingWeight_def (a : ℝ) :
    oscillatingWeight a =
      ![fun j ↦ (-1 : ℝ) ^ Int.floor (j - a) + 2,
        fun j ↦ (-1 : ℝ) ^ Int.floor (j - a) - 2,
        fun j ↦ Real.sin (j - a) + 2,
        fun j ↦ Real.sin (j - a) - 2] := by rfl

@[simp, grind =]
theorem oscillatingWeight_zero (a j : ℝ) :
    oscillatingWeight a 0 j = (-1 : ℝ) ^ Int.floor (j - a) + 2 := by rfl

@[simp, grind =]
theorem oscillatingWeight_one (a j : ℝ) :
    oscillatingWeight a 1 j = (-1 : ℝ) ^ Int.floor (j - a) - 2 := by rfl

@[simp, grind =]
theorem oscillatingWeight_two (a j : ℝ) :
    oscillatingWeight a 2 j = Real.sin (j - a) + 2 := by rfl

@[simp, grind =]
theorem oscillatingWeight_three (a j : ℝ) :
    oscillatingWeight a 3 j = Real.sin (j - a) - 2 := by rfl

private lemma oscillatingWeight_sameSign (a : ℝ) (iw : Fin 4) :
    (∀ t ∈ DiscreteFractional.discreteRay a, oscillatingWeight a iw t ≠ 0) ∧
      (∀ t ∈ DiscreteFractional.discreteRay (a + 1),
        0 < oscillatingWeight a iw a / oscillatingWeight a iw t) := by
  fin_cases iw
  · have hpos : ∀ t : ℝ, 0 < (-1 : ℝ) ^ Int.floor (t - a) + 2 := fun t ↦ by
      have hbd : |(-1 : ℝ) ^ Int.floor (t - a)| = 1 := by
        rw [abs_zpow, abs_neg, abs_one, one_zpow]
      linarith [(abs_le.mp hbd.le).1]
    exact ⟨fun t _ ↦ (hpos t).ne', fun t _ ↦ div_pos (hpos a) (hpos t)⟩
  · have hneg : ∀ t : ℝ, (-1 : ℝ) ^ Int.floor (t - a) - 2 < 0 := fun t ↦ by
      have hbd : |(-1 : ℝ) ^ Int.floor (t - a)| = 1 := by
        rw [abs_zpow, abs_neg, abs_one, one_zpow]
      linarith [(abs_le.mp hbd.le).2]
    exact ⟨fun t _ ↦ (hneg t).ne, fun t _ ↦ div_pos_of_neg_of_neg (hneg a) (hneg t)⟩
  · have hpos : ∀ t : ℝ, 0 < Real.sin (t - a) + 2 := fun t ↦ by
      linarith [Real.neg_one_le_sin (t - a)]
    exact ⟨fun t _ ↦ (hpos t).ne', fun t _ ↦ div_pos (hpos a) (hpos t)⟩
  · have hneg : ∀ t : ℝ, Real.sin (t - a) - 2 < 0 := fun t ↦ by
      linarith [Real.sin_le_one (t - a)]
    exact ⟨fun t _ ↦ (hneg t).ne, fun t _ ↦ div_pos_of_neg_of_neg (hneg a) (hneg t)⟩

private lemma temperedGLNabla_sq_le_of_pos_mono {a α k : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) {w : ℝ → ℝ}
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w j)
    (hwmono : MonotoneOn w (DiscreteFractional.discreteRay (a + 1) ∩ Set.Iic k)) (x : ℝ → ℝ) :
    temperedGLNabla a α w (fun j ↦ (x j) ^ 2) k ≤
      (2 * x k) * temperedGLNabla a α w x k := by
  let g : ℝ → ℝ := fun j ↦ w j * ((x j) ^ 2 - 2 * x k * x j)
  have hgk : g k ≤ 0 := by
    have hwk := hwpos k hk
    have hsq : 0 ≤ (x k) ^ 2 := sq_nonneg (x k)
    dsimp [g]; nlinarith
  have hg_sub : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 ≤ g j - g k :=
    fun j hj hjle ↦ by
      have hwj := hwpos j hj
      have hwjk : w j ≤ w k := hwmono ⟨hj, hjle⟩ ⟨hk, le_rfl⟩ hjle
      have hsq1 : 0 ≤ (x j - x k) ^ 2 := sq_nonneg (x j - x k)
      have hsq2 : 0 ≤ (x k) ^ 2 := sq_nonneg (x k)
      have hid : g j - g k = w j * (x j - x k) ^ 2 + (w k - w j) * (x k) ^ 2 := by
        dsimp [g]; ring
      rw [hid]
      exact add_nonneg (mul_nonneg hwj.le hsq1) (mul_nonneg (sub_nonneg.mpr hwjk) hsq2)
  have hgl := glNabla_nonpos_of_sub_nonneg_of_nonpos h0 h1 hk hgk hg_sub
  have hg_eq : g = fun j ↦ w j * (x j) ^ 2 - (2 * x k) • (w j * x j) := by
    ext j; dsimp [g]; ring
  rw [hg_eq, glNabla_sub (E := ℝ), glNabla_smul (E := ℝ), smul_eq_mul] at hgl
  have hinv : 0 ≤ (w k)⁻¹ := inv_nonneg.mpr (hwpos k hk).le
  have hmul := mul_le_mul_of_nonneg_left (sub_nonpos.mp hgl) hinv
  rw [temperedGLNabla_def, temperedGLNabla_def]
  simp only [smul_eq_mul] at hmul ⊢
  linarith

private lemma temperedGLNabla_abs_le_of_pos_on_succ {a α k : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) {w : ℝ → ℝ}
    (hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w j) (x : ℝ → ℝ) :
    temperedGLNabla a α w (fun j ↦ |x j|) k ≤
      Real.sign (x k) * temperedGLNabla a α w x k := by
  let w' : ℝ → ℝ := fun j ↦ if j = a then 1 else w j
  have hw'_pos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w' j := fun j hj ↦ by
    obtain ⟨m, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hj
    cases m with
    | zero => simp [w']
    | succ d =>
      have hpos : (0 : ℝ) < ((d + 1 : ℕ) : ℝ) := by positivity
      have hne : a + ((d + 1 : ℕ) : ℝ) ≠ a := by linarith
      dsimp [w']
      split_ifs with heq
      · exact absurd heq hne
      · exact hwpos _ ⟨d, by push_cast; ring⟩
  have hcongr (f : ℝ → ℝ) : temperedGLNabla a α w f k = temperedGLNabla a α w' f k := by
    refine temperedGLNabla_congr hk (fun j hj _ ↦ ?_) fun _ _ _ ↦ rfl
    have hgt : a < j := by linarith [DiscreteFractional.le_of_mem_discreteRay hj]
    dsimp [w']
    split_ifs with heq
    · exact absurd heq hgt.ne'
    · rfl
  rw [hcongr (fun j ↦ |x j|), hcongr x]
  exact temperedGLNabla_abs_le h0 h1 hk
    (fun j hj ↦ (hw'_pos j hj).ne')
    (fun j hj ↦ div_pos (hw'_pos a (DiscreteFractional.self_mem_discreteRay a))
      (hw'_pos j (DiscreteFractional.discreteRay_add_one_subset a hj))) x

/-- **Initial-step evaluation of the Grünwald--Letnikov convex discrepancy at `k = a + 1`**:
whenever `w (a + 1) ≠ 0`, at `k = a + 1` the quadratic discrepancy equals `-(x (a + 1)) ^ 2` and
the absolute-value sign discrepancy equals `0`. -/
theorem example2_error_at_succ {a α : ℝ} {w : ℝ → ℝ} (hw1 : w (a + 1) ≠ 0) (x : ℝ → ℝ) :
    temperedGLNabla a α w (fun j ↦ (x j) ^ 2) (a + 1) -
        (2 * x (a + 1)) * temperedGLNabla a α w x (a + 1) = -(x (a + 1)) ^ 2 ∧
      temperedGLNabla a α w (fun j ↦ |x j|) (a + 1) -
        Real.sign (x (a + 1)) * temperedGLNabla a α w x (a + 1) = 0 := by
  rw [temperedGLNabla_at_succ hw1, temperedGLNabla_at_succ hw1, temperedGLNabla_at_succ hw1]
  refine ⟨by ring, ?_⟩
  rcases lt_trichotomy (x (a + 1)) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp [h]
  · rw [Real.sign_of_pos h, abs_of_pos h]; ring

/-- **Positive linear weight benchmark (`w(j) = 0.5 (j - a)`)**: for `0 < α < 1` and
`k ∈ discreteRay (a + 1)`, verifies
`temperedGLNabla a α w (V ∘ x) k ≤ ζ (x k) * temperedGLNabla a α w x k`
for both `V(u) = u^2` (`ζ(u) = 2u`) and `V(u) = |u|` (`ζ(u) = sign(u)`). -/
theorem example2_positive_linear_weight {a α k : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → ℝ) :
    let w : ℝ → ℝ := fun j ↦ (1 / 2 : ℝ) * (j - a)
    temperedGLNabla a α w (fun j ↦ (x j) ^ 2) k ≤
        (2 * x k) * temperedGLNabla a α w x k ∧
      temperedGLNabla a α w (fun j ↦ |x j|) k ≤
        Real.sign (x k) * temperedGLNabla a α w x k := by
  intro w
  have hwpos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), 0 < w j := fun j hj ↦ by
    have hle := DiscreteFractional.le_of_mem_discreteRay hj
    dsimp [w]; linarith
  have hwmono : MonotoneOn w (DiscreteFractional.discreteRay (a + 1) ∩ Set.Iic k) :=
    fun j₁ _ j₂ _ hj ↦ by dsimp [w]; linarith
  exact ⟨temperedGLNabla_sq_le_of_pos_mono h0 h1 hk hwpos hwmono x,
    temperedGLNabla_abs_le_of_pos_on_succ h0 h1 hk hwpos x⟩

/-- **Negative linear weight benchmark (`w(j) = 0.5 (a - j)`)**: for a fixed `j`-independent
potential `V(u) = u^2` or `V(u) = |u|`, negating `w(j) = 0.5 (j - a)` to `0.5 (a - j)` preserves
both Grünwald--Letnikov differences by weight scale invariance, so `e(k) ≤ 0` holds for
`w(j) = 0.5 (a - j)` as well. -/
theorem example2_negative_linear_weight {a α k : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → ℝ) :
    let w : ℝ → ℝ := fun j ↦ (1 / 2 : ℝ) * (a - j)
    temperedGLNabla a α w (fun j ↦ (x j) ^ 2) k ≤
        (2 * x k) * temperedGLNabla a α w x k ∧
      temperedGLNabla a α w (fun j ↦ |x j|) k ≤
        Real.sign (x k) * temperedGLNabla a α w x k := by
  intro w
  let wp : ℝ → ℝ := fun j ↦ (1 / 2 : ℝ) * (j - a)
  have hw_eq : w = fun j ↦ (-1 : ℝ) * wp j := by ext j; dsimp [w, wp]; ring
  have hp : temperedGLNabla a α wp (fun j ↦ (x j) ^ 2) k ≤
        (2 * x k) * temperedGLNabla a α wp x k ∧
      temperedGLNabla a α wp (fun j ↦ |x j|) k ≤
        Real.sign (x k) * temperedGLNabla a α wp x k :=
    example2_positive_linear_weight h0 h1 hk x
  have hc1 := temperedGLNabla_const_mul_weight (E := ℝ) a α (by norm_num : (-1 : ℝ) ≠ 0) wp
    (fun j ↦ (x j) ^ 2) k
  have hc2 := temperedGLNabla_const_mul_weight (E := ℝ) a α (by norm_num : (-1 : ℝ) ≠ 0) wp x k
  have hc3 := temperedGLNabla_const_mul_weight (E := ℝ) a α (by norm_num : (-1 : ℝ) ≠ 0) wp
    (fun j ↦ |x j|) k
  rw [hw_eq, ← hc1, ← hc2, ← hc3]
  exact hp

/-- **Concavity and non-convexity of negatively rescaled potentials (`c < 0`)**: when `c < 0`,
the rescaled potentials `z ↦ c * (c⁻¹ * z) ^ 2` and `z ↦ c * |c⁻¹ * z|` are concave on `ℝ` and
not convex on `ℝ`. -/
theorem example2_neg_weight_rescaled_concave {c : ℝ} (hc : c < 0) :
    let W₁ : ℝ → ℝ := fun z ↦ c * (c⁻¹ * z) ^ 2
    let W₂ : ℝ → ℝ := fun z ↦ c * |c⁻¹ * z|
    ConcaveOn ℝ Set.univ W₁ ∧ ¬ ConvexOn ℝ Set.univ W₁ ∧
      ConcaveOn ℝ Set.univ W₂ ∧ ¬ ConvexOn ℝ Set.univ W₂ := by
  intro W₁ W₂
  have hW₁_eq : W₁ = fun z ↦ -((-c)⁻¹ * z ^ 2) := by
    ext z; dsimp [W₁]; field_simp [hc.ne]
  have hW₂_eq : W₂ = fun z ↦ -|z| := by
    ext z; dsimp [W₂]
    rw [abs_mul, abs_inv, abs_of_neg hc, inv_neg, neg_mul, mul_neg, mul_inv_cancel_left₀ hc.ne]
  have hpos : 0 ≤ (-c)⁻¹ := inv_nonneg.mpr (neg_pos.mpr hc).le
  have hW₁_cav : ConcaveOn ℝ Set.univ W₁ := by
    rw [hW₁_eq]
    exact (((by norm_num : Even 2).convexOn_pow).smul hpos).neg
  have hW₂_cav : ConcaveOn ℝ Set.univ W₂ := by
    rw [hW₂_eq]
    refine ⟨convex_univ, fun u _ v _ a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul]
    have htri : |a * u + b * v| ≤ a * |u| + b * |v| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    linarith
  refine ⟨hW₁_cav, fun hcvx ↦ ?_, hW₂_cav, fun hcvx ↦ ?_⟩
  · have hmid := hcvx.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, W₁] at hmid
    have hc_inv : c⁻¹ < 0 := inv_lt_zero.mpr hc
    have hsimp1 : c * (c⁻¹ * (1 / 2 * (-1) + 1 / 2 * 1)) ^ 2 = 0 := by norm_num
    have hsimp2 : 1 / 2 * (c * (c⁻¹ * (-1)) ^ 2) + 1 / 2 * (c * (c⁻¹ * 1) ^ 2) = c⁻¹ := by
      field_simp [hc.ne]; ring
    linarith
  · have hmid := hcvx.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hW₂_eq] at hmid
    norm_num at hmid

/-- **Trigonometric `sin(10j)` benchmark under positive linear weight `w(j) = 0.5 (j - a)`**. -/
theorem example2_case1_case3_sin (a α k : ℝ) (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) :
    let w : ℝ → ℝ := fun j ↦ (1 / 2 : ℝ) * (j - a)
    let x : ℝ → ℝ := fun j ↦ Real.sin (10 * j)
    temperedGLNabla a α w (fun j ↦ (x j) ^ 2) k -
        (2 * x k) * temperedGLNabla a α w x k ≤ 0 ∧
      temperedGLNabla a α w (fun j ↦ |x j|) k -
        Real.sign (x k) * temperedGLNabla a α w x k ≤ 0 := by
  intro w x
  have h := example2_positive_linear_weight h0 h1 hk x
  exact ⟨sub_nonpos.mpr h.1, sub_nonpos.mpr h.2⟩

/-- **Complete trigonometric difference benchmark (`sin(10j)` and `cos(10j)`)**: covers both
`x(j) = sin(10j)` and `x(j) = cos(10j)` for `V(u) = u^2` and `V(u) = |u|` under both linear weights
`w(j) = 0.5 (j - a)` and `w(j) = 0.5 (a - j)` as well as the increasing exponential weight
`w(j) = (2/5)^{a - j} + 1/2`, together with `V(u) = |u|` under the decreasing exponential weight
`w(j) = (2/5)^{j - a} + 1/2`. -/
theorem example2_case1_to_4_trig (a α k : ℝ) (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) :
    let w_lin_pos : ℝ → ℝ := fun j ↦ (1 / 2 : ℝ) * (j - a)
    let w_lin_neg : ℝ → ℝ := fun j ↦ (1 / 2 : ℝ) * (a - j)
    let w_exp_dec : ℝ → ℝ := fun j ↦ (2 / 5 : ℝ) ^ (j - a) + 1 / 2
    let w_exp_inc : ℝ → ℝ := fun j ↦ (2 / 5 : ℝ) ^ (a - j) + 1 / 2
    let x_sin : ℝ → ℝ := fun j ↦ Real.sin (10 * j)
    let x_cos : ℝ → ℝ := fun j ↦ Real.cos (10 * j)
    (∀ (w : ℝ → ℝ), (w = w_lin_pos ∨ w = w_lin_neg ∨ w = w_exp_inc) →
      ∀ (x : ℝ → ℝ), (x = x_sin ∨ x = x_cos) →
        temperedGLNabla a α w (fun j ↦ (x j) ^ 2) k -
            (2 * x k) * temperedGLNabla a α w x k ≤ 0 ∧
          temperedGLNabla a α w (fun j ↦ |x j|) k -
            Real.sign (x k) * temperedGLNabla a α w x k ≤ 0) ∧
    (∀ (x : ℝ → ℝ), (x = x_sin ∨ x = x_cos) →
      temperedGLNabla a α w_exp_dec (fun j ↦ |x j|) k -
        Real.sign (x k) * temperedGLNabla a α w_exp_dec x k ≤ 0) := by
  intro w_lin_pos w_lin_neg w_exp_dec w_exp_inc x_sin x_cos
  refine ⟨fun w hw x _ ↦ ?_, fun x _ ↦ ?_⟩
  · rcases hw with rfl | rfl | rfl
    · have h := example2_positive_linear_weight h0 h1 hk x
      exact ⟨sub_nonpos.mpr h.1, sub_nonpos.mpr h.2⟩
    · have h := example2_negative_linear_weight h0 h1 hk x
      exact ⟨sub_nonpos.mpr h.1, sub_nonpos.mpr h.2⟩
    · have hwpos : ∀ j : ℝ, 0 < w_exp_inc j := fun j ↦
        add_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)
      have hwmono : MonotoneOn w_exp_inc (DiscreteFractional.discreteRay (a + 1) ∩ Set.Iic k) :=
        fun j₁ _ j₂ _ hj ↦ by
          dsimp [w_exp_inc]
          have hrpow := Real.rpow_le_rpow_of_exponent_ge (x := (2 / 5 : ℝ))
            (y := a - j₁) (z := a - j₂) (by norm_num) (by norm_num) (by linarith)
          linarith
      exact ⟨sub_nonpos.mpr (temperedGLNabla_sq_le_of_pos_mono h0 h1 hk
          (fun j _ ↦ hwpos j) hwmono x),
        sub_nonpos.mpr (temperedGLNabla_abs_le h0 h1 hk (fun j _ ↦ (hwpos j).ne')
          (fun j _ ↦ div_pos (hwpos a) (hwpos j)) x)⟩
  · have hwpos : ∀ j : ℝ, 0 < w_exp_dec j := fun j ↦
      add_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)
    exact sub_nonpos.mpr (temperedGLNabla_abs_le h0 h1 hk
      (fun j _ ↦ (hwpos j).ne') (fun j _ ↦ div_pos (hwpos a) (hwpos j)) x)

/-- **Exponential-weight rescaled quadratic inequality**: for both positive exponential weights
`w(j) = (2/5)^{j - a} + 1/2` and `w(j) = (2/5)^{a - j} + 1/2` and the `k`-independent convex
potential `W(z) = z^2` (`V_j(u) = w(j)⁻¹ W(w(j) u) = w(j) u^2`), the Grünwald--Letnikov
difference discrepancy is nonpositive for every sequence `x : ℝ → ℝ`. -/
theorem example2_exp_weights_rescaled_quadratic (a α k : ℝ) (h0 : 0 < α) (h1 : α < 1)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → ℝ) :
    let w_exp_dec : ℝ → ℝ := fun j ↦ (2 / 5 : ℝ) ^ (j - a) + 1 / 2
    let w_exp_inc : ℝ → ℝ := fun j ↦ (2 / 5 : ℝ) ^ (a - j) + 1 / 2
    let W : ℝ → ℝ := fun z ↦ z ^ 2
    ∀ (w : ℝ → ℝ), (w = w_exp_dec ∨ w = w_exp_inc) →
      temperedGLNabla a α w (fun j ↦ (w j)⁻¹ * W (w j * x j)) k -
        (2 * (w k * x k)) * temperedGLNabla a α w x k ≤ 0 := by
  intro w_exp_dec w_exp_inc W w hw
  have hwpos : ∀ j ∈ DiscreteFractional.discreteRay a, 0 < w j := by
    rcases hw with rfl | rfl <;> intro j _ <;>
      exact add_pos (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)
  have hsub : IsSubgradientAt W (w k • x k) (2 * (w k * x k)) := by
    rw [isSubgradientAt_iff]
    intro y
    simp only [W, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    nlinarith [sq_nonneg (y - w k * x k)]
  have hle := temperedGLNabla_subgradient_le (E := ℝ) h0 h1 hk hwpos (by norm_num [W]) (x := x) hsub
  simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul] at hle
  linarith

/-- **Counterexample for fixed `V(u) = u^2` under decreasing exponential weight**: for
`w(j) = (2/5)^{j - a} + 1/2` (`a = 0`), `α = 9/10`, `k = 2`, and `x ≡ 1`, the fixed-potential
discrepancy `temperedGLNabla 0 (9/10) w (x^2) 2 - 2 x(2) temperedGLNabla 0 (9/10) w x 2` equals
`5 / 22 > 0`, because `V(u) = u^2` corresponds to `W_k(z) = w(k)⁻¹ z^2` rather than a
`k`-independent convex function `W`. -/
theorem example2_exp_dec_fixed_quadratic_counterexample :
    let a : ℝ := 0
    let α : ℝ := 9 / 10
    let k : ℝ := 2
    let w : ℝ → ℝ := fun j ↦ (2 / 5 : ℝ) ^ (j - a) + 1 / 2
    let x : ℝ → ℝ := fun _ ↦ 1
    temperedGLNabla a α w (fun j ↦ (x j) ^ 2) k -
        (2 * x k) * temperedGLNabla a α w x k = 5 / 22 ∧
      (0 : ℝ) < 5 / 22 := by
  intro a α k w x
  have hw1 : w 1 = 9 / 10 := by
    dsimp [w, a]; rw [sub_zero, Real.rpow_one]; norm_num
  have hw2 : w 2 = 33 / 50 := by
    dsimp [w, a]; rw [sub_zero, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hgl : glNabla a α (fun j ↦ w j • (1 : ℝ)) k = -(3 / 20) := by
    have hk_eq : k = a + 1 + ((1 : ℕ) : ℝ) := by norm_num [a, k]
    rw [hk_eq, glNabla_add_natCast, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, Ring.choose_zero_right, Ring.choose_one_right,
      smul_eq_mul, mul_one]
    have h2 : a + 1 + (1 : ℝ) - 0 = 2 := by norm_num [a]
    have h1 : a + 1 + (1 : ℝ) - 1 = 1 := by norm_num [a]
    rw [h2, h1, hw2, hw1]
    norm_num [α]
  have htgl : temperedGLNabla a α w x k = -(5 / 22) := by
    rw [temperedGLNabla_def, smul_eq_mul]
    have hx_eq : (fun j ↦ w j • x j) = fun j ↦ w j • (1 : ℝ) := rfl
    rw [hx_eq, hgl, show w k = 33 / 50 from hw2]
    norm_num
  have hsq : (fun j ↦ (x j) ^ 2) = x := by ext j; norm_num [x]
  rw [hsq, htgl]
  norm_num [x]

/-- **Chebyshev fractional sum benchmark**: covers all four synchronous sequence pairs
(`(sin(j - a), sign(sin(j - a)))`, `(sin(j - a), 2 sin(j - a) + 1)`, `(j - a, (j - a)^2)`, and
`((j - a)⁻¹, ((j - a)^2)⁻¹)`) on `discreteRay (a + 1)` under all four same-sign oscillating
weights `oscillatingWeight a iw` (`(-1)^{⌊j - a⌋} ± 2` and `sin(j - a) ± 2`). -/
theorem example3_chebyshev_error_nonneg (a α k : ℝ) (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) :
    let pairs : Fin 4 → (ℝ → ℝ) × (ℝ → ℝ) := ![
      (fun j ↦ Real.sin (j - a), fun j ↦ Real.sign (Real.sin (j - a))),
      (fun j ↦ Real.sin (j - a), fun j ↦ 2 * Real.sin (j - a) + 1),
      (fun j ↦ j - a, fun j ↦ (j - a) ^ 2),
      (fun j ↦ (j - a)⁻¹, fun j ↦ ((j - a) ^ 2)⁻¹)]
    ∀ (iw : Fin 4) (ic : Fin 4),
      let w := oscillatingWeight a iw
      let u := (pairs ic).1
      let v := (pairs ic).2
      0 ≤ temperedGLNabla a (-α) w (fun j ↦ u j * v j) k *
          temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k -
        temperedGLNabla a (-α) w u k * temperedGLNabla a (-α) w v k := by
  intro pairs iw ic w u v
  have hw_cond := oscillatingWeight_sameSign a iw
  have hsync : IsSynchronousOn (DiscreteFractional.discreteRay (a + 1)) u v := by
    fin_cases ic
    · rw [isSynchronousOn_iff]
      intro j₁ _ j₂ _
      simp only [RCLike.inner_apply, RCLike.conj_to_real]
      dsimp [pairs, u, v]
      rcases lt_trichotomy (Real.sin (j₁ - a)) 0 with h1 | h1 | h1 <;>
        rcases lt_trichotomy (Real.sin (j₂ - a)) 0 with h2 | h2 | h2
      · simp [Real.sign_of_neg h1, Real.sign_of_neg h2]
      · rw [Real.sign_of_neg h1, h2, Real.sign_zero]; nlinarith
      · rw [Real.sign_of_neg h1, Real.sign_of_pos h2]; nlinarith
      · rw [h1, Real.sign_zero, Real.sign_of_neg h2]; nlinarith
      · simp [h1, h2]
      · rw [h1, Real.sign_zero, Real.sign_of_pos h2]; nlinarith
      · rw [Real.sign_of_pos h1, Real.sign_of_neg h2]; nlinarith
      · rw [Real.sign_of_pos h1, h2, Real.sign_zero]; nlinarith
      · simp [Real.sign_of_pos h1, Real.sign_of_pos h2]
    · rw [isSynchronousOn_iff]
      intro j₁ _ j₂ _
      simp only [RCLike.inner_apply, RCLike.conj_to_real]
      dsimp [pairs, u, v]
      have hsq : 0 ≤ 2 * (Real.sin (j₁ - a) - Real.sin (j₂ - a)) ^ 2 := by positivity
      nlinarith
    · rw [isSynchronousOn_iff]
      intro j₁ hj₁ j₂ hj₂
      simp only [RCLike.inner_apply, RCLike.conj_to_real]
      dsimp [pairs, u, v]
      obtain ⟨m₁, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hj₁
      obtain ⟨m₂, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hj₂
      have hm₁ : 0 ≤ a + 1 + (m₁ : ℝ) - a := by have := Nat.cast_nonneg (α := ℝ) m₁; linarith
      have hm₂ : 0 ≤ a + 1 + (m₂ : ℝ) - a := by have := Nat.cast_nonneg (α := ℝ) m₂; linarith
      rw [show ((a + 1 + (m₁ : ℝ) - a) ^ 2 - (a + 1 + (m₂ : ℝ) - a) ^ 2) *
            ((a + 1 + (m₁ : ℝ) - a) - (a + 1 + (m₂ : ℝ) - a)) =
          ((a + 1 + (m₁ : ℝ) - a) - (a + 1 + (m₂ : ℝ) - a)) ^ 2 *
            ((a + 1 + (m₁ : ℝ) - a) + (a + 1 + (m₂ : ℝ) - a)) by ring]
      exact mul_nonneg (sq_nonneg _) (add_nonneg hm₁ hm₂)
    · rw [isSynchronousOn_iff]
      intro j₁ hj₁ j₂ hj₂
      simp only [RCLike.inner_apply, RCLike.conj_to_real]
      dsimp [pairs, u, v]
      obtain ⟨m₁, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hj₁
      obtain ⟨m₂, rfl⟩ := DiscreteFractional.eq_add_natCast_of_mem_discreteRay hj₂
      have hm₁ : 0 < a + 1 + (m₁ : ℝ) - a := by have := Nat.cast_nonneg (α := ℝ) m₁; linarith
      have hm₂ : 0 < a + 1 + (m₂ : ℝ) - a := by have := Nat.cast_nonneg (α := ℝ) m₂; linarith
      set x₁ := a + 1 + (m₁ : ℝ) - a
      set x₂ := a + 1 + (m₂ : ℝ) - a
      have heq : ((x₁ ^ 2)⁻¹ - (x₂ ^ 2)⁻¹) * (x₁⁻¹ - x₂⁻¹) =
          ((x₁ - x₂) ^ 2 * (x₁ + x₂)) / (x₁ ^ 3 * x₂ ^ 3) := by
        field_simp [hm₁.ne', hm₂.ne']
        ring
      rw [heq]
      positivity
  have hsync_thm := temperedGLNabla_neg_sync_ge h0 hk hw_cond.1 hw_cond.2 hsync
  simp only [RCLike.inner_apply, RCLike.conj_to_real] at hsync_thm
  have hcomm : (fun j ↦ v j * u j) = fun j ↦ u j * v j := by ext j; ring
  rw [hcomm] at hsync_thm
  linarith

/-- **Cauchy--Schwarz fractional sum benchmark**: verifies `e(k) ≤ 0` across all four sequence
families (`(sin(10j) + 2, cos(10j) - 2)`, `(sin(10j)(-1)^{⌊a - j⌋}, cos(10j)(-1)^{⌊j - a⌋})`,
additive perturbation `(sin(10j) + ν₁(j), cos(10j) + ν₂(j))`, and multiplicative perturbation
`(ν₁(j) sin(10j), ν₂(j) cos(10j))` for arbitrary `ν₁, ν₂ : ℝ → ℝ`) and all four same-sign
oscillating weights `oscillatingWeight a iw`. -/
theorem example4_cauchy_error_nonpos (a α k : ℝ) (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (ν₁ ν₂ : ℝ → ℝ) :
    let pairs : Fin 4 → (ℝ → ℝ) × (ℝ → ℝ) := ![
      (fun j ↦ Real.sin (10 * j) + 2, fun j ↦ Real.cos (10 * j) - 2),
      (fun j ↦ Real.sin (10 * j) * (-1 : ℝ) ^ Int.floor (a - j),
       fun j ↦ Real.cos (10 * j) * (-1 : ℝ) ^ Int.floor (j - a)),
      (fun j ↦ Real.sin (10 * j) + ν₁ j, fun j ↦ Real.cos (10 * j) + ν₂ j),
      (fun j ↦ ν₁ j * Real.sin (10 * j), fun j ↦ ν₂ j * Real.cos (10 * j))]
    ∀ (iw : Fin 4) (ic : Fin 4),
      let w := oscillatingWeight a iw
      let u := (pairs ic).1
      let v := (pairs ic).2
      (temperedGLNabla a (-α) w (fun j ↦ u j * v j) k) ^ 2 -
        temperedGLNabla a (-α) w (fun j ↦ (u j) ^ 2) k *
          temperedGLNabla a (-α) w (fun j ↦ (v j) ^ 2) k ≤ 0 := by
  intro pairs iw ic w u v
  have hw_cond := oscillatingWeight_sameSign a iw
  have hcs := temperedGLNabla_neg_cauchy_schwarz h0 hk hw_cond.1 hw_cond.2 u v
  have hfun_uu : (fun j ↦ inner ℝ (u j) (u j)) = fun j ↦ (u j) ^ 2 := by
    ext j; rw [RCLike.inner_apply, RCLike.conj_to_real, sq]
  have hfun_vv : (fun j ↦ inner ℝ (v j) (v j)) = fun j ↦ (v j) ^ 2 := by
    ext j; rw [RCLike.inner_apply, RCLike.conj_to_real, sq]
  have hfun_uv : (fun j ↦ inner ℝ (u j) (v j)) = fun j ↦ u j * v j := by
    ext j; rw [RCLike.inner_apply, RCLike.conj_to_real, mul_comm]
  rw [hfun_uv, hfun_uu, hfun_vv] at hcs
  exact sub_nonpos.mpr hcs

/-- **Jensen fractional sum benchmark**: covers all four convex functions
(`|z|^(3/2)`, `z^2`, `exp(0.5 z)`, and `max(|z|^(3/2), max(z^2, exp(0.5 z)))`) under all four
same-sign oscillating weights `oscillatingWeight a iw`. -/
theorem example5_jensen_error_nonpos (a α k : ℝ) (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (x : ℝ → ℝ) :
    let f1 : ℝ → ℝ := fun z ↦ |z| ^ (3 / 2 : ℝ)
    let f2 : ℝ → ℝ := fun z ↦ z ^ 2
    let f3 : ℝ → ℝ := fun z ↦ Real.exp ((1 / 2 : ℝ) * z)
    let f4 : ℝ → ℝ := fun z ↦ max (f1 z) (max (f2 z) (f3 z))
    ∀ (iw : Fin 4) (ic : Fin 4),
      let w := oscillatingWeight a iw
      let f := ![f1, f2, f3, f4] ic
      f ((temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k)⁻¹ * temperedGLNabla a (-α) w x k) -
        (temperedGLNabla a (-α) w (fun _ ↦ (1 : ℝ)) k)⁻¹ *
          temperedGLNabla a (-α) w (fun j ↦ f (x j)) k ≤ 0 := by
  intro f1 f2 f3 f4 iw ic w f
  have hw_cond := oscillatingWeight_sameSign a iw
  have hf1_cvx : ConvexOn ℝ Set.univ f1 := by
    have hpow : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ (3 / 2 : ℝ)) :=
      convexOn_rpow (by norm_num)
    refine ⟨convex_univ, fun u _ v _ c d hc hd hcd ↦ ?_⟩
    dsimp [f1]
    have htri : |c * u + d * v| ≤ c * |u| + d * |v| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd])
    have hmono : |c * u + d * v| ^ (3 / 2 : ℝ) ≤ (c * |u| + d * |v|) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) htri (by norm_num)
    exact hmono.trans (hpow.2 (abs_nonneg u) (abs_nonneg v) hc hd hcd)
  have hf2_cvx : ConvexOn ℝ Set.univ f2 := (by norm_num : Even 2).convexOn_pow
  have hf3_cvx : ConvexOn ℝ Set.univ f3 := by
    refine ⟨convex_univ, fun u _ v _ c d hc hd hcd ↦ ?_⟩
    dsimp [f3]
    have hexp := convexOn_exp.2 (Set.mem_univ ((1 / 2 : ℝ) * u))
      (Set.mem_univ ((1 / 2 : ℝ) * v)) hc hd hcd
    simpa [smul_eq_mul, mul_add, mul_left_comm] using hexp
  have hf4_cvx : ConvexOn ℝ Set.univ f4 := hf1_cvx.sup (hf2_cvx.sup hf3_cvx)
  have hcvx : ConvexOn ℝ Set.univ f := by
    fin_cases ic
    · exact hf1_cvx
    · exact hf2_cvx
    · exact hf3_cvx
    · exact hf4_cvx
  have hj := temperedGLNabla_neg_jensen h0 hk hw_cond.1 hw_cond.2 hcvx
    (fun j _ _ ↦ Set.mem_univ (x j))
  simpa [smul_eq_mul] using sub_nonpos.mpr hj

/-- **Hölder and Minkowski fractional sum benchmarks**: for any `a : ℝ`, `0 < α`,
`k ∈ discreteRay (a + 1)`, and arbitrary real noise sequences `ν₁, ν₂ : ℝ → ℝ`, verifies both
Hölder (`p = 3/2, q = 3` and `p = 1/2, q = -1`) and Minkowski (`p = 3/2` and `p = 1/2`)
fractional sum inequalities across all four positive sequence pairs
(`(1 + 0.5 sin(10j), 1 + 0.5 cos(10j))`, `(2 + (-1)^{⌊j - a⌋}, 2 - (-1)^{⌊j - a⌋})`,
`(|sin(10j)| + 0.01, |cos(10j)| + 0.01)`, and `(|ν₁(j)| + 0.01, |ν₂(j)| + 0.01)`) and all four
same-sign oscillating weights `oscillatingWeight a iw`. -/
theorem example6_example7_holder_minkowski (a α k : ℝ) (h0 : 0 < α)
    (hk : k ∈ DiscreteFractional.discreteRay (a + 1)) (ν₁ ν₂ : ℝ → ℝ) :
    let pairs : Fin 4 → (ℝ → ℝ) × (ℝ → ℝ) := ![
      (fun j ↦ 1 + (1 / 2 : ℝ) * Real.sin (10 * j),
       fun j ↦ 1 + (1 / 2 : ℝ) * Real.cos (10 * j)),
      (fun j ↦ 2 + (-1 : ℝ) ^ Int.floor (j - a),
       fun j ↦ 2 - (-1 : ℝ) ^ Int.floor (j - a)),
      (fun j ↦ |Real.sin (10 * j)| + 1 / 100,
       fun j ↦ |Real.cos (10 * j)| + 1 / 100),
      (fun j ↦ |ν₁ j| + 1 / 100, fun j ↦ |ν₂ j| + 1 / 100)]
    ∀ (iw : Fin 4) (ic : Fin 4),
      let w := oscillatingWeight a iw
      let u := (pairs ic).1
      let v := (pairs ic).2
      (temperedGLNabla a (-α) w (fun j ↦ u j * v j) k ≤
          (temperedGLNabla a (-α) w (fun j ↦ u j ^ (3 / 2 : ℝ)) k) ^ (2 / 3 : ℝ) *
            (temperedGLNabla a (-α) w (fun j ↦ v j ^ (3 : ℝ)) k) ^ (1 / 3 : ℝ)) ∧
        ((temperedGLNabla a (-α) w (fun j ↦ u j ^ (1 / 2 : ℝ)) k) ^ (2 : ℝ) *
            (temperedGLNabla a (-α) w (fun j ↦ v j ^ (-1 : ℝ)) k) ^ (-1 : ℝ) ≤
          temperedGLNabla a (-α) w (fun j ↦ u j * v j) k) ∧
        ((temperedGLNabla a (-α) w (fun j ↦ (u j + v j) ^ (3 / 2 : ℝ)) k) ^ (2 / 3 : ℝ) ≤
          (temperedGLNabla a (-α) w (fun j ↦ u j ^ (3 / 2 : ℝ)) k) ^ (2 / 3 : ℝ) +
            (temperedGLNabla a (-α) w (fun j ↦ v j ^ (3 / 2 : ℝ)) k) ^ (2 / 3 : ℝ)) ∧
        ((temperedGLNabla a (-α) w (fun j ↦ u j ^ (1 / 2 : ℝ)) k) ^ (2 : ℝ) +
            (temperedGLNabla a (-α) w (fun j ↦ v j ^ (1 / 2 : ℝ)) k) ^ (2 : ℝ) ≤
          (temperedGLNabla a (-α) w (fun j ↦ (u j + v j) ^ (1 / 2 : ℝ)) k) ^ (2 : ℝ)) := by
  intro pairs iw ic w u v
  have hw_cond := oscillatingWeight_sameSign a iw
  have hu_pos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 < u j := fun j _ _ ↦ by
    fin_cases ic <;> dsimp [pairs, u]
    · linarith [Real.neg_one_le_sin (10 * j)]
    · have hbd : |(-1 : ℝ) ^ Int.floor (j - a)| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
      linarith [(abs_le.mp hbd.le).1]
    · positivity
    · positivity
  have hv_pos : ∀ j ∈ DiscreteFractional.discreteRay (a + 1), j ≤ k → 0 < v j := fun j _ _ ↦ by
    fin_cases ic <;> dsimp [pairs, v]
    · linarith [Real.neg_one_le_cos (10 * j)]
    · have hbd : |(-1 : ℝ) ^ Int.floor (j - a)| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
      linarith [(abs_le.mp hbd.le).2]
    · positivity
    · positivity
  have hpq1 : (3 / 2 : ℝ).HolderConjugate 3 := by
    rw [Real.holderConjugate_iff]; constructor <;> norm_num
  have h_hold1 := temperedGLNabla_neg_holder_le h0 hk hw_cond.1 hw_cond.2 hpq1
    (fun j hj hjle ↦ (hu_pos j hj hjle).le) (fun j hj hjle ↦ (hv_pos j hj hjle).le)
  have h_hold2 := temperedGLNabla_neg_holder_ge h0 hk hw_cond.1 hw_cond.2 (p := 1 / 2) (q := -1)
    (by norm_num) (by norm_num) (by norm_num) hu_pos hv_pos
  have h_mink1 := temperedGLNabla_neg_minkowski_le h0 hk hw_cond.1 hw_cond.2 (p := 3 / 2)
    (by norm_num) (fun j hj hjle ↦ (hu_pos j hj hjle).le) (fun j hj hjle ↦ (hv_pos j hj hjle).le)
  have h_mink2 := temperedGLNabla_neg_minkowski_ge h0 hk hw_cond.1 hw_cond.2 (p := 1 / 2)
    (by norm_num) (by norm_num) hu_pos hv_pos
  have he1 : (1 : ℝ) / (3 / 2 : ℝ) = 2 / 3 := by norm_num
  have he2 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
  have he3 : (1 : ℝ) / (-1 : ℝ) = -1 := by norm_num
  rw [he1] at h_hold1 h_mink1
  rw [he2, he3] at h_hold2
  rw [he2] at h_mink2
  exact ⟨h_hold1, h_hold2, h_mink1, h_mink2⟩

end Papers.arxiv_2212_04104
