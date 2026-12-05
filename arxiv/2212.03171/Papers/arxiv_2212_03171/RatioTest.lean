module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
André Pedroso Kowacs, "Exponential Taylor Series", arXiv:2212.03171 (v1),
https://arxiv.org/abs/2212.03171. Original paper copyright (c) 2022 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2212_03171.Defs

/-!
# Ratio-Test Convergence for Exponential Taylor Series (`arXiv:2212.03171v1`)

This module formalizes the d'Alembert ratio-test convergence theory for one-dimensional
$\lambda$-exponential Taylor series and its specialization to periodic modes
$\lambda = \frac{2\pi i}{T}$ from `arXiv:2212.03171v1`, using the $\liminf$ ratio-test radius
`expTaylorRatioRadius` defined in `Papers/arxiv-2212.03171/Defs.lean`.

## Main declarations

- `summable_expTaylorTerm_of_norm_lt_expTaylorRatioRadius`,
  `hasSum_expTaylorTerm_of_norm_lt_expTaylorRatioRadius`,
  `tendsto_expTaylorPoly_of_norm_lt_expTaylorRatioRadius`: absolute/unconditional summability and
  partial-sum convergence of the $\lambda$-exponential Taylor series whenever
  $\|e^{\lambda(x - x_0)} - 1\| < \mathrm{expTaylorRatioRadius}\,\lambda\,a\,x_0$.
- `summable_expTaylorTerm_two_pi_I_div_of_le_two`,
  `summable_expTaylorTerm_two_pi_I_div_of_gt_two`,
  `summable_expTaylorTerm_two_pi_I_div`: periodic specialization for $\lambda = \frac{2\pi i}{T}$
  ($T > 0$), giving summability for $|x - x_0| < \frac{T \arcsin(r / 2)}{\pi}$ when $r \le 2$ and
  for all $x \in \mathbb{R}$ when $r > 2$.

## Source correspondence

- `main.tex` (`arXiv:2212.03171v1`):
  - Theorem 2, first claim (lines 94–96, 103–105):
    `summable_expTaylorTerm_of_norm_lt_expTaylorRatioRadius`,
    `hasSum_expTaylorTerm_of_norm_lt_expTaylorRatioRadius`,
    `tendsto_expTaylorPoly_of_norm_lt_expTaylorRatioRadius`.
  - Theorem 2, second claim (lines 97–102, 104–105):
    `summable_expTaylorTerm_two_pi_I_div_of_le_two`,
    `summable_expTaylorTerm_two_pi_I_div_of_gt_two`,
    `summable_expTaylorTerm_two_pi_I_div`.
-/

namespace Papers.arxiv_2212_03171

public section

open Filter Finset Function Set
open scoped ENNReal NNReal Topology

noncomputable section

/-! ### 1. Ratio-test convergence for general $\lambda$ -/

section RatioRadius

private lemma norm_expTaylorTerm (lam : ℂ) (a : ℝ → ℂ) (x₀ x : ℝ) (j : ℕ) :
    ‖expTaylorTerm lam a x₀ x j‖ =
      (1 / (j.factorial : ℝ)) * ‖iterExpDeriv lam j a x₀‖ *
        ‖Complex.exp (lam * (x - x₀)) - 1‖ ^ j := by
  rw [expTaylorTerm_def, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast, norm_pow]

/-- If $\|e^{\lambda(x - x_0)} - 1\| < \mathrm{expTaylorRatioRadius}\,\lambda\,a\,x_0$, then the
one-dimensional $\lambda$-exponential Taylor series of $a$ centered at $x_0$ is summable at $x$. -/
theorem summable_expTaylorTerm_of_norm_lt_expTaylorRatioRadius {lam : ℂ} {a : ℝ → ℂ} {x₀ x : ℝ}
    (hx : (‖Complex.exp (lam * (x - x₀)) - 1‖₊ : ENNReal) < expTaylorRatioRadius lam a x₀) :
    Summable (expTaylorTerm lam a x₀ x) := by
  let w : ℂ := Complex.exp (lam * (x - x₀)) - 1
  obtain ⟨r, hwr, hrR⟩ := exists_between hx
  have hr_top : r ≠ ⊤ := (lt_of_lt_of_le hrR le_top).ne
  have hr_pos : (0 : ENNReal) < r := lt_of_le_of_lt zero_le hwr
  let ρ : ℝ := r.toReal
  have hρ_pos : 0 < ρ := ENNReal.toReal_pos hr_pos.ne' hr_top
  have hw_lt_ρ : ‖w‖ < ρ := by
    have h1 : (‖w‖₊ : ENNReal).toReal < r.toReal :=
      ENNReal.toReal_strict_mono hr_top hwr
    simpa [ρ] using h1
  rw [expTaylorRatioRadius_def] at hrR
  have hev := eventually_lt_of_lt_liminf hrR
  rw [eventually_atTop] at hev
  obtain ⟨J, hJ⟩ := hev
  have hstep : ∀ j ≥ J,
      ‖expTaylorTerm lam a x₀ x (j + 1)‖ ≤ (‖w‖ / ρ) * ‖expTaylorTerm lam a x₀ x j‖ := by
    intro j hj
    have hj_lt := hJ j hj
    have hmul_enn :
        r * (‖iterExpDeriv lam (j + 1) a x₀‖₊ : ENNReal) ≤
          (j : ENNReal) * (‖iterExpDeriv lam j a x₀‖₊ : ENNReal) := by
      rcases eq_or_ne (‖iterExpDeriv lam (j + 1) a x₀‖₊ : ENNReal) 0 with h0 | hne0
      · rw [h0, mul_zero]
        exact zero_le
      · exact (ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl (ENNReal.coe_ne_top))).mp hj_lt.le
    have hmul_real :
        ρ * ‖iterExpDeriv lam (j + 1) a x₀‖ ≤ (j : ℝ) * ‖iterExpDeriv lam j a x₀‖ := by
      have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top j)
        ENNReal.coe_ne_top) hmul_enn
      simpa [ENNReal.toReal_mul, ρ] using h1
    have hderiv_le :
        ‖iterExpDeriv lam (j + 1) a x₀‖ ≤ ((j : ℝ) / ρ) * ‖iterExpDeriv lam j a x₀‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hρ_pos]
      linarith
    have hj_div_le : (j : ℝ) / ((j : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    have hfac : ((j + 1).factorial : ℝ) = ((j : ℝ) + 1) * (j.factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [norm_expTaylorTerm, norm_expTaylorTerm, hfac, pow_succ]
    change 1 / (((j : ℝ) + 1) * (j.factorial : ℝ)) * ‖iterExpDeriv lam (j + 1) a x₀‖ *
        (‖w‖ ^ j * ‖w‖) ≤
      ‖w‖ / ρ * (1 / (j.factorial : ℝ) * ‖iterExpDeriv lam j a x₀‖ * ‖w‖ ^ j)
    have hnonneg1 : 0 ≤ 1 / (((j : ℝ) + 1) * (j.factorial : ℝ)) := by positivity
    have hnonneg2 : 0 ≤ ‖w‖ ^ j * ‖w‖ := by positivity
    calc
      1 / (((j : ℝ) + 1) * (j.factorial : ℝ)) * ‖iterExpDeriv lam (j + 1) a x₀‖ *
          (‖w‖ ^ j * ‖w‖)
          ≤ 1 / (((j : ℝ) + 1) * (j.factorial : ℝ)) *
              (((j : ℝ) / ρ) * ‖iterExpDeriv lam j a x₀‖) * (‖w‖ ^ j * ‖w‖) := by
            gcongr
      _ = ((j : ℝ) / ((j : ℝ) + 1)) *
            (‖w‖ / ρ * (1 / (j.factorial : ℝ) * ‖iterExpDeriv lam j a x₀‖ * ‖w‖ ^ j)) := by
            field_simp [hρ_pos.ne', (Nat.factorial_ne_zero j)]
      _ ≤ 1 * (‖w‖ / ρ * (1 / (j.factorial : ℝ) * ‖iterExpDeriv lam j a x₀‖ * ‖w‖ ^ j)) := by
            gcongr
      _ = ‖w‖ / ρ * (1 / (j.factorial : ℝ) * ‖iterExpDeriv lam j a x₀‖ * ‖w‖ ^ j) := one_mul _
  have hpow : ∀ k : ℕ,
      ‖expTaylorTerm lam a x₀ x (k + J)‖ ≤ (‖w‖ / ρ) ^ k * ‖expTaylorTerm lam a x₀ x J‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hkJ : J ≤ k + J := Nat.le_add_left J k
      calc
        ‖expTaylorTerm lam a x₀ x (k + 1 + J)‖
            = ‖expTaylorTerm lam a x₀ x ((k + J) + 1)‖ := by rw [Nat.add_right_comm]
        _ ≤ (‖w‖ / ρ) * ‖expTaylorTerm lam a x₀ x (k + J)‖ := hstep (k + J) hkJ
        _ ≤ (‖w‖ / ρ) * ((‖w‖ / ρ) ^ k * ‖expTaylorTerm lam a x₀ x J‖) := by gcongr
        _ = (‖w‖ / ρ) ^ (k + 1) * ‖expTaylorTerm lam a x₀ x J‖ := by rw [pow_succ']; ring
  have hq_nonneg : 0 ≤ ‖w‖ / ρ := div_nonneg (norm_nonneg w) hρ_pos.le
  have hq_lt_one : ‖w‖ / ρ < 1 := (div_lt_one hρ_pos).mpr hw_lt_ρ
  have hgeom : Summable (fun k : ℕ ↦ (‖w‖ / ρ) ^ k * ‖expTaylorTerm lam a x₀ x J‖) :=
    (summable_geometric_of_lt_one hq_nonneg hq_lt_one).mul_right _
  have hshift_norm : Summable (fun k : ℕ ↦ ‖expTaylorTerm lam a x₀ x (k + J)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpow hgeom
  exact (summable_nat_add_iff J).mp hshift_norm.of_norm

/-- If $\|e^{\lambda(x - x_0)} - 1\| < \mathrm{expTaylorRatioRadius}\,\lambda\,a\,x_0$, then the
$\lambda$-exponential Taylor series has sum `expTaylorSeriesSum lam a x₀ x`. -/
theorem hasSum_expTaylorTerm_of_norm_lt_expTaylorRatioRadius {lam : ℂ} {a : ℝ → ℂ} {x₀ x : ℝ}
    (hx : (‖Complex.exp (lam * (x - x₀)) - 1‖₊ : ENNReal) < expTaylorRatioRadius lam a x₀) :
    HasSum (expTaylorTerm lam a x₀ x) (expTaylorSeriesSum lam a x₀ x) := by
  rw [expTaylorSeriesSum_def]
  exact (summable_expTaylorTerm_of_norm_lt_expTaylorRatioRadius hx).hasSum

/-- If $\|e^{\lambda(x - x_0)} - 1\| < \mathrm{expTaylorRatioRadius}\,\lambda\,a\,x_0$, then the
partial sums `expTaylorPoly lam N a x₀ x` converge to `expTaylorSeriesSum lam a x₀ x` as
$N \to \infty$. -/
theorem tendsto_expTaylorPoly_of_norm_lt_expTaylorRatioRadius {lam : ℂ} {a : ℝ → ℂ} {x₀ x : ℝ}
    (hx : (‖Complex.exp (lam * (x - x₀)) - 1‖₊ : ENNReal) < expTaylorRatioRadius lam a x₀) :
    Tendsto (fun N ↦ expTaylorPoly lam N a x₀ x) atTop (𝓝 (expTaylorSeriesSum lam a x₀ x)) := by
  simp_rw [expTaylorPoly_def]
  exact (hasSum_expTaylorTerm_of_norm_lt_expTaylorRatioRadius hx).tendsto_sum_nat

end RatioRadius

/-! ### 2. Periodic specialization $\lambda = \frac{2\pi i}{T}$ -/

section PeriodicSpecialization

private lemma ofReal_norm_eq_coe_nnnorm (z : ℂ) :
    ENNReal.ofReal ‖z‖ = (‖z‖₊ : ENNReal) := by
  rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]

private lemma norm_exp_two_mul_I_sub_one (θ : ℝ) :
    ‖Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin θ| := by
  have hdecomp :
      Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) - 1 =
        Complex.exp ((θ : ℝ) * Complex.I) *
          (Complex.exp ((θ : ℝ) * Complex.I) - Complex.exp ((-(θ : ℝ)) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : ((θ : ℝ) : ℂ) * Complex.I + (θ : ℝ) * Complex.I = ((2 * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : ((θ : ℝ) : ℂ) * Complex.I + (-(θ : ℝ)) * Complex.I = 0 := by ring
    rw [h1, h2, Complex.exp_zero]
  have hdiff :
      Complex.exp ((θ : ℝ) * Complex.I) - Complex.exp ((-(θ : ℝ)) * Complex.I) =
        2 * (Real.sin θ : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, show (-(θ : ℝ) : ℂ) = ((-θ : ℝ) : ℂ) by push_cast; rfl,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [hdecomp, hdiff, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
    Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
  norm_num

private lemma norm_exp_two_pi_I_div_mul_sub_one {T : ℝ} (hT : T ≠ 0) (z : ℝ) :
    ‖Complex.exp ((2 * Real.pi * Complex.I / T) * z) - 1‖ = 2 * |Real.sin (Real.pi * z / T)| := by
  have harg : (2 * Real.pi * Complex.I / (T : ℂ)) * (z : ℂ) =
      ((2 * (Real.pi * z / T) : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [hT]
  rw [harg, norm_exp_two_mul_I_sub_one]

/-- Periodic specialization of ratio-test convergence when the ratio radius satisfies $r \le 2$:
for $\lambda = \frac{2\pi i}{T}$ ($T > 0$), if
$|x - x_0| < \frac{T \arcsin(r / 2)}{\pi}$, then the $\lambda$-exponential Taylor series of $a$
centered at $x_0$ is summable at $x$. -/
theorem summable_expTaylorTerm_two_pi_I_div_of_le_two {a : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    {x₀ x : ℝ}
    (hr : expTaylorRatioRadius (2 * Real.pi * Complex.I / T) a x₀ ≤ 2)
    (hx : |x - x₀| <
      T * Real.arcsin ((expTaylorRatioRadius (2 * Real.pi * Complex.I / T) a x₀).toReal / 2) /
        Real.pi) :
    Summable (expTaylorTerm (2 * Real.pi * Complex.I / T) a x₀ x) := by
  let lam : ℂ := 2 * Real.pi * Complex.I / T
  let r : ENNReal := expTaylorRatioRadius lam a x₀
  have hr_top : r ≠ ⊤ := (lt_of_le_of_lt hr (by simp)).ne
  have hr_nonneg : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have hr_le_two : r.toReal ≤ 2 := by
    simpa using ENNReal.toReal_mono (by simp : (2 : ENNReal) ≠ ⊤) hr
  let θ : ℝ := Real.pi * (x - x₀) / T
  have hθ_abs : |θ| = Real.pi * |x - x₀| / T := by
    dsimp only [θ]
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hT]
  have hθ_lt : |θ| < Real.arcsin (r.toReal / 2) := by
    rw [hθ_abs, div_lt_iff₀ hT]
    have hmul := mul_lt_mul_of_pos_left hx Real.pi_pos
    have hpi : Real.pi * (T * Real.arcsin (r.toReal / 2) / Real.pi) =
        Real.arcsin (r.toReal / 2) * T := by
      field_simp [Real.pi_ne_zero]
    linarith
  have harcsin_le : Real.arcsin (r.toReal / 2) ≤ Real.pi / 2 :=
    Real.arcsin_le_pi_div_two _
  have hθ_mem : |θ| ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [abs_nonneg θ, Real.pi_pos], le_trans hθ_lt.le harcsin_le⟩
  have harcsin_mem : Real.arcsin (r.toReal / 2) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_le_arcsin _, harcsin_le⟩
  have hsin_lt : Real.sin |θ| < Real.sin (Real.arcsin (r.toReal / 2)) :=
    Real.strictMonoOn_sin hθ_mem harcsin_mem hθ_lt
  have hsin_arcsin : Real.sin (Real.arcsin (r.toReal / 2)) = r.toReal / 2 :=
    Real.sin_arcsin (by linarith) (by linarith)
  have habs_sin : |Real.sin θ| = Real.sin |θ| := by
    have hsin_nonneg : 0 ≤ Real.sin |θ| :=
      Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith [hθ_mem.2, Real.pi_pos])
    rcases le_or_gt 0 θ with h0 | h0
    · rw [abs_of_nonneg h0, abs_of_nonneg (by rwa [abs_of_nonneg h0] at hsin_nonneg)]
    · have hneg : Real.sin θ = -Real.sin |θ| := by
        rw [abs_of_neg h0, Real.sin_neg, neg_neg]
      rw [hneg, abs_neg, abs_of_nonneg hsin_nonneg]
  have hnorm_lt : ‖Complex.exp (lam * (x - x₀)) - 1‖ < r.toReal := by
    have heq : ‖Complex.exp (lam * (x - x₀)) - 1‖ = 2 * |Real.sin θ| := by
      simpa [lam, θ, Complex.ofReal_sub] using norm_exp_two_pi_I_div_mul_sub_one hT.ne' (x - x₀)
    rw [heq, habs_sin]
    linarith
  have hr_pos : 0 < r.toReal := lt_of_le_of_lt (norm_nonneg _) hnorm_lt
  have henn : (‖Complex.exp (lam * (x - x₀)) - 1‖₊ : ENNReal) < r := by
    rw [← ofReal_norm_eq_coe_nnnorm (Complex.exp (lam * (x - x₀)) - 1),
      ← ENNReal.ofReal_toReal hr_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hnorm_lt
  exact summable_expTaylorTerm_of_norm_lt_expTaylorRatioRadius henn

/-- Periodic specialization of ratio-test convergence when the ratio radius satisfies $r > 2$:
for $\lambda = \frac{2\pi i}{T}$ ($T > 0$), the $\lambda$-exponential Taylor series of $a$
centered at $x_0$ is summable at every $x \in \mathbb{R}$. -/
theorem summable_expTaylorTerm_two_pi_I_div_of_gt_two {a : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    {x₀ : ℝ} (x : ℝ)
    (hr : 2 < expTaylorRatioRadius (2 * Real.pi * Complex.I / T) a x₀) :
    Summable (expTaylorTerm (2 * Real.pi * Complex.I / T) a x₀ x) := by
  let lam : ℂ := 2 * Real.pi * Complex.I / T
  have hnorm_le : ‖Complex.exp (lam * (x - x₀)) - 1‖ ≤ 2 := by
    have heq : ‖Complex.exp (lam * (x - x₀)) - 1‖ =
        2 * |Real.sin (Real.pi * (x - x₀) / T)| := by
      simpa [lam, Complex.ofReal_sub] using norm_exp_two_pi_I_div_mul_sub_one hT.ne' (x - x₀)
    rw [heq]
    linarith [Real.abs_sin_le_one (Real.pi * (x - x₀) / T)]
  have henn_le : (‖Complex.exp (lam * (x - x₀)) - 1‖₊ : ENNReal) ≤ 2 := by
    rw [← ofReal_norm_eq_coe_nnnorm (Complex.exp (lam * (x - x₀)) - 1)]
    simpa using ENNReal.ofReal_le_ofReal hnorm_le
  exact summable_expTaylorTerm_of_norm_lt_expTaylorRatioRadius (lt_of_le_of_lt henn_le hr)

/-- Combined periodic ratio-test criterion for $\lambda = \frac{2\pi i}{T}$ ($T > 0$), covering
both $r \le 2$ and $r > 2$ where $r = \mathrm{expTaylorRatioRadius}\,\lambda\,a\,x_0$. -/
theorem summable_expTaylorTerm_two_pi_I_div (a : ℝ → ℂ) {T : ℝ} (hT : 0 < T) (x₀ x : ℝ)
    (hx :
      if expTaylorRatioRadius (2 * Real.pi * Complex.I / T) a x₀ ≤ 2 then
        |x - x₀| <
          T * Real.arcsin ((expTaylorRatioRadius (2 * Real.pi * Complex.I / T) a x₀).toReal / 2) /
            Real.pi
      else True) :
    Summable (expTaylorTerm (2 * Real.pi * Complex.I / T) a x₀ x) := by
  split_ifs at hx with hr
  · exact summable_expTaylorTerm_two_pi_I_div_of_le_two hT hr hx
  · exact summable_expTaylorTerm_two_pi_I_div_of_gt_two hT x (not_le.mp hr)

end PeriodicSpecialization

end

end

end Papers.arxiv_2212_03171
