module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Koundinya Vajjha, Barry Trager, Avraham Shinnar, and Vasily Pestun, "Formalization of a Stochastic
Approximation Theorem", arXiv:2202.05959, https://arxiv.org/abs/2202.05959 (DOI:
10.4230/LIPIcs.ITP.2022.31). Original paper copyright (c) 2022 Koundinya Vajjha, Barry Trager,
Avraham Shinnar, and Vasily Pestun, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2202_05959.Dvoretzky

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Applications of Dvoretzky's Stochastic Approximation Theorem

Formalization of the classical stochastic approximation examples and applications from Section 1
of `arXiv:2202.05959`:

1. **Sample-mean / Kolmogorov Strong Law of Large Numbers recurrence**:
   - `Papers.arxiv_2202_05959.sampleMeanIter`: iterative sample-mean recurrence
     `x_{n+1} = x_n + (1 / (n + 1)) (y_n - x_n)` with `x_0 = 0`.
   - `Papers.arxiv_2202_05959.sampleMeanIter_eq_div_sum`: closed-form identity
     `x_n = (1 / n) ∑_{k=0}^{n-1} y_k` for `n ≥ 1`.
   - `Papers.arxiv_2202_05959.sampleMeanIter_ae_tendsto`: almost-sure convergence of the sample
     mean for uniformly `L^2`-bounded martingale-difference observations around `μ₀`, derived
     from `regular_dvoretzky_mul_contraction_ae_tendsto`.
2. **Banach contraction fixed-point iteration**:
   - `Papers.arxiv_2202_05959.contractionIter`: damped fixed-point recurrence
     `x_{n+1} = x_n + a_n (g(x_n) - x_n)`.
   - `Papers.arxiv_2202_05959.contractionIter_tendsto_fixedPoint`: convergence to the fixed point
     `x_*` of a `q`-contraction `g` (`0 ≤ q < 1`) for step sizes `0 ≤ a_n ≤ 1` with `∑_n a_n = ∞`,
     derived from `regular_dvoretzky_mul_contraction_ae_tendsto` on `Measure.dirac ()`.
3. **Blum's generalization of the Robbins–Monro theorem**:
   - `Papers.arxiv_2202_05959.exists_dvoretzky_bounds_of_blum_growth`: construction of Dvoretzky
     bounding sequences `α_n, β_n, γ_n` from Blum's linear growth bound
     `|M(x) - b| ≤ A |x - x_*| + B` and Abel's divergent series theorem
     (`not_summable_iff_exists_pos_tendsto_zero_not_summable_mul`).
   - `Papers.arxiv_2202_05959.robbinsMonro_ae_tendsto_of_blum`: almost-sure convergence of the
     Robbins–Monro recurrence `X_{n+1} = X_n + a_n (b - Y_n)` under Blum's assumptions, derived
     from `regular_dvoretzky_ae_tendsto`.
4. **Non-vacuity witness**:
   - `Papers.arxiv_2202_05959.exists_nondegenerate_regular_dvoretzky_witness`: explicit fair-coin
     process on `Bool` with nontrivial initial state `X_0 = 1` and non-zero step-`0` noise
     `W_0 ≠ 0` satisfying every hypothesis of `regular_dvoretzky_ae_tendsto`.

## Source correspondence

* `main.tex`:
  - Example 1: `sampleMeanIter`, `sampleMeanIter_eq_div_sum`,
    `sampleMeanIter_ae_tendsto`.
  - Example 2: `contractionIter`, `contractionIter_tendsto_fixedPoint`.
  - Robbins–Monro / Blum theorem:
    `exists_dvoretzky_bounds_of_blum_growth`, `robbinsMonro_ae_tendsto_of_blum`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Topology
open scoped ENNReal

namespace Papers.arxiv_2202_05959

/-! ### Example 1: Sample-mean and Kolmogorov SLLN recurrence -/

section SampleMean

/-- Iterative sample-mean recurrence `x_{n+1} = x_n + (1 / (n + 1)) * (y_n - x_n)` starting from
`x_0 = 0`. -/
noncomputable def sampleMeanIter (y : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => sampleMeanIter y n + (1 / ((n : ℝ) + 1)) * (y n - sampleMeanIter y n)

/-- Definitional equation for `sampleMeanIter`. -/
theorem sampleMeanIter_def (y : ℕ → ℝ) :
    sampleMeanIter y = fun
      | 0 => 0
      | n + 1 => sampleMeanIter y n + (1 / ((n : ℝ) + 1)) * (y n - sampleMeanIter y n) := by
  funext n
  cases n <;> simp [sampleMeanIter]

/-- Initial value `sampleMeanIter y 0 = 0`. -/
@[simp]
theorem sampleMeanIter_zero (y : ℕ → ℝ) : sampleMeanIter y 0 = 0 := by
  simp [sampleMeanIter]

/-- Step equation `sampleMeanIter y (n + 1)`. -/
@[simp]
theorem sampleMeanIter_succ (y : ℕ → ℝ) (n : ℕ) :
    sampleMeanIter y (n + 1) =
      sampleMeanIter y n + (1 / ((n : ℝ) + 1)) * (y n - sampleMeanIter y n) := by
  simp [sampleMeanIter]

/-- For every `n ≥ 1`, the iterative recurrence `sampleMeanIter y n` equals the arithmetic sample
mean `(∑ k ∈ Finset.range n, y k) / n`. -/
theorem sampleMeanIter_eq_div_sum (y : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    sampleMeanIter y n = (∑ k ∈ Finset.range n, y k) / (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    rw [sampleMeanIter_succ, ih, Finset.sum_range_succ, Nat.cast_succ]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- **Kolmogorov-type SLLN via Regular Dvoretzky's Theorem**: if `(Y_n)` is a sequence of
`ℱ_{n+1}`-measurable `L^2(P)` random variables with conditional mean `P[Y_n | ℱ_n] = μ₀` almost
surely and uniformly bounded conditional second moments `𝔼[(Y_n - μ₀)^2] ≤ C`, then the
sample-mean iterates `sampleMeanIter (fun k ↦ Y k ω) n` converge to `μ₀` almost surely. -/
theorem sampleMeanIter_ae_tendsto
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {Y : ℕ → Ω → ℝ} {μ₀ : ℝ}
    (hY_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Y n))
    (hY_L2 : ∀ n, MemLp (Y n) 2 P)
    (hY_cond : ∀ n, P[Y n | ℱ n] =ᵐ[P] fun _ ↦ μ₀)
    (hY_var : ∃ C : ℝ, ∀ n, ∫ ω, (Y n ω - μ₀) ^ 2 ∂P ≤ C) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ sampleMeanIter (fun k ↦ Y k ω) n) atTop (𝓝 μ₀) := by
  let X : ℕ → Ω → ℝ := fun n ω ↦ sampleMeanIter (fun k ↦ Y k ω) n
  let T : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ := fun n x ↦
    (1 - 1 / ((n : ℝ) + 1)) * x ⟨n, Nat.lt_succ_self n⟩ + (1 / ((n : ℝ) + 1)) * μ₀
  let W : ℕ → Ω → ℝ := fun n ω ↦ (1 / ((n : ℝ) + 1)) * (Y n ω - μ₀)
  have hX_adapt : StronglyAdapted ℱ X := by
    intro n
    induction n with
    | zero =>
      exact stronglyMeasurable_const
    | succ m ih =>
      have hXm : StronglyMeasurable[ℱ (m + 1)] (X m) := ih.mono (ℱ.mono (Nat.le_succ m))
      have hdiff : StronglyMeasurable[ℱ (m + 1)] (fun ω ↦ Y m ω - X m ω) :=
        (hY_meas m).sub hXm
      have hterm : StronglyMeasurable[ℱ (m + 1)]
          (fun ω ↦ (1 / ((m : ℝ) + 1)) * (Y m ω - X m ω)) :=
        hdiff.const_mul _
      exact hXm.add hterm
  have hT_meas : ∀ n, Measurable (T n) := fun n ↦
    (measurable_const.mul (measurable_pi_apply (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)))).add
      measurable_const
  have hW_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (W n) := fun n ↦
    ((hY_meas n).sub stronglyMeasurable_const).const_mul _
  have hstep : ∀ n ω, X (n + 1) ω = T n (fun i : Fin (n + 1) ↦ X i.1 ω) + W n ω := by
    intro n ω
    dsimp only [X, T, W]
    rw [sampleMeanIter_succ]
    ring
  have hW_cond : ∀ n, P[W n | ℱ n] =ᵐ[P] 0 := by
    intro n
    have hY_int : Integrable (Y n) P := (hY_L2 n).integrable one_le_two
    have hμ_int : Integrable (fun _ : Ω ↦ μ₀) P := integrable_const μ₀
    have hsmul : P[W n | ℱ n] =ᵐ[P] (1 / ((n : ℝ) + 1)) • P[Y n - fun _ ↦ μ₀ | ℱ n] :=
      condExp_smul (1 / ((n : ℝ) + 1)) (Y n - fun _ ↦ μ₀) (ℱ n)
    have hsub : P[Y n - fun _ ↦ μ₀ | ℱ n] =ᵐ[P] P[Y n | ℱ n] - P[fun _ ↦ μ₀ | ℱ n] :=
      condExp_sub hY_int hμ_int (ℱ n)
    have hconst : P[fun _ : Ω ↦ μ₀ | ℱ n] = fun _ ↦ μ₀ := condExp_const (ℱ.le n) μ₀
    filter_upwards [hsmul, hsub, hY_cond n] with ω h1 h2 h3
    simp only [Pi.zero_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hconst] at h1 h2 ⊢
    rw [h1, h2, h3, sub_self, mul_zero]
  have hW_L2 : ∀ n, MemLp (W n) 2 P := fun n ↦
    ((hY_L2 n).sub (memLp_const μ₀)).const_mul (1 / ((n : ℝ) + 1))
  have hW_sum : Summable (fun n ↦ ∫ ω, (W n ω) ^ 2 ∂P) := by
    obtain ⟨C, hC⟩ := hY_var
    have hC_nn : 0 ≤ C := (integral_nonneg fun ω ↦ sq_nonneg (Y 0 ω - μ₀)).trans (hC 0)
    have hp2 : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
      have h1 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr (by norm_num)
      have h2 := (summable_nat_add_iff 1).mpr h1
      refine h2.congr fun n ↦ ?_
      simp [Nat.cast_add_one]
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ ?_) (hp2.mul_right C)
    have hsq_eq : (fun ω ↦ (W n ω) ^ 2) =
        fun ω ↦ (1 / ((n : ℝ) + 1) ^ 2) * (Y n ω - μ₀) ^ 2 := by
      ext ω
      dsimp only [W]
      rw [mul_pow, one_div, inv_pow, ← one_div]
    rw [hsq_eq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hC n) (by positivity)
  have hγ_nsum : ¬ Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
    intro hsum
    apply Real.not_summable_one_div_natCast
    rw [← summable_nat_add_iff 1]
    refine hsum.congr fun n ↦ ?_
    simp [Nat.cast_add_one]
  refine regular_dvoretzky_mul_contraction_ae_tendsto
    (α := fun _ ↦ 0) (β := fun _ ↦ 0) (γ := fun n ↦ 1 / ((n : ℝ) + 1))
    hX_adapt hT_meas hW_meas hstep hW_cond hW_L2 hW_sum
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ ↦ by positivity)
    tendsto_const_nhds summable_zero hγ_nsum ?_
  intro n x
  have hsub : T n x - μ₀ = (1 - 1 / ((n : ℝ) + 1)) * (x ⟨n, Nat.lt_succ_self n⟩ - μ₀) := by
    dsimp only [T]
    ring
  have hcoeff_nn : 0 ≤ 1 - 1 / ((n : ℝ) + 1) := by
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  rw [hsub, abs_mul, abs_of_nonneg hcoeff_nn]
  have hrewrite : (1 - 1 / ((n : ℝ) + 1)) * |x ⟨n, Nat.lt_succ_self n⟩ - μ₀| =
      (1 + 0 - 1 / ((n : ℝ) + 1)) * |x ⟨n, Nat.lt_succ_self n⟩ - μ₀| := by
    ring
  rw [hrewrite]
  exact le_max_right _ _

end SampleMean

/-! ### Example 2: Banach contraction fixed-point recurrence -/

section BanachContraction

/-- Damped fixed-point recurrence `x_{n+1} = x_n + a_n * (g(x_n) - x_n)` starting from `x_0`. -/
noncomputable def contractionIter (g : ℝ → ℝ) (a : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ
  | 0 => x₀
  | n + 1 =>
      contractionIter g a x₀ n + a n * (g (contractionIter g a x₀ n) - contractionIter g a x₀ n)

/-- Definitional equation for `contractionIter`. -/
theorem contractionIter_def (g : ℝ → ℝ) (a : ℕ → ℝ) (x₀ : ℝ) :
    contractionIter g a x₀ = fun
      | 0 => x₀
      | n + 1 =>
          contractionIter g a x₀ n +
            a n * (g (contractionIter g a x₀ n) - contractionIter g a x₀ n) := by
  funext n
  cases n <;> simp [contractionIter]

/-- Initial value `contractionIter g a x₀ 0 = x₀`. -/
@[simp]
theorem contractionIter_zero (g : ℝ → ℝ) (a : ℕ → ℝ) (x₀ : ℝ) :
    contractionIter g a x₀ 0 = x₀ := by
  simp [contractionIter]

/-- Step equation `contractionIter g a x₀ (n + 1)`. -/
@[simp]
theorem contractionIter_succ (g : ℝ → ℝ) (a : ℕ → ℝ) (x₀ : ℝ) (n : ℕ) :
    contractionIter g a x₀ (n + 1) =
      contractionIter g a x₀ n +
        a n * (g (contractionIter g a x₀ n) - contractionIter g a x₀ n) := by
  simp [contractionIter]

/-- **Convergence of damped Banach contraction iteration**: if `g : ℝ → ℝ` is a `q`-contraction
(`0 ≤ q < 1`) with fixed point `g xStar = xStar` and `0 ≤ a_n ≤ 1` satisfies `∑_n a_n = ∞`, then
`contractionIter g a x₀ n → xStar` as `n → ∞`, deduced from
`regular_dvoretzky_mul_contraction_ae_tendsto` on `Measure.dirac ()`. -/
theorem contractionIter_tendsto_fixedPoint
    {g : ℝ → ℝ} {a : ℕ → ℝ} {x₀ xStar q : ℝ}
    (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (hfix : g xStar = xStar)
    (hcontr : ∀ x y, |g x - g y| ≤ q * |x - y|)
    (ha_nn : ∀ n, 0 ≤ a n)
    (ha_le_one : ∀ n, a n ≤ 1)
    (ha_nsum : ¬ Summable a) :
    Tendsto (contractionIter g a x₀) atTop (𝓝 xStar) := by
  let P : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Unit) := ⊤
  let X : ℕ → Unit → ℝ := fun n _ ↦ contractionIter g a x₀ n
  let T : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ := fun n x ↦
    x ⟨n, Nat.lt_succ_self n⟩ + a n * (g (x ⟨n, Nat.lt_succ_self n⟩) - x ⟨n, Nat.lt_succ_self n⟩)
  let W : ℕ → Unit → ℝ := fun _ _ ↦ 0
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε / (q + 1), by positivity, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hq1_pos : 0 < q + 1 := by positivity
    calc |g y - g x| ≤ q * |y - x| := hcontr y x
      _ ≤ (q + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (q + 1) * (ε / (q + 1)) := mul_lt_mul_of_pos_left hy hq1_pos
      _ = ε := mul_div_cancel₀ ε hq1_pos.ne'
  have hg_meas : Measurable g := hg_cont.measurable
  have hT_meas : ∀ n, Measurable (T n) := by
    intro n
    have hcoord : Measurable (fun x : Fin (n + 1) → ℝ ↦ x ⟨n, Nat.lt_succ_self n⟩) :=
      measurable_pi_apply (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))
    exact hcoord.add (measurable_const.mul ((hg_meas.comp hcoord).sub hcoord))
  have hW_cond : ∀ n, P[W n | ℱ n] =ᵐ[P] 0 := fun n ↦ by
    change P[(0 : Unit → ℝ) | ℱ n] =ᵐ[P] 0
    rw [condExp_zero]
  have hW_L2 : ∀ n, MemLp (W n) 2 P := fun _ ↦ MemLp.zero
  have hγ_nsum : ¬ Summable (fun n ↦ (1 - q) * a n) := by
    intro hsum
    apply ha_nsum
    have h1q : 1 - q ≠ 0 := by linarith
    refine (hsum.mul_left (1 - q)⁻¹).congr fun n ↦ ?_
    simp [inv_mul_cancel_left₀ h1q]
  have hae := regular_dvoretzky_mul_contraction_ae_tendsto
    (P := P) (ℱ := ℱ) (X := X) (T := T) (W := W)
    (α := fun _ ↦ 0) (β := fun _ ↦ 0) (γ := fun n ↦ (1 - q) * a n) (xStar := xStar)
    (fun _ ↦ stronglyMeasurable_const) hT_meas (fun _ ↦ stronglyMeasurable_const)
    (fun n _ ↦ by simp [X, T, W]) hW_cond hW_L2 (by simp [W])
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun n ↦ mul_nonneg (by linarith) (ha_nn n))
    tendsto_const_nhds summable_zero hγ_nsum
    (fun n x ↦ by
      let u : ℝ := x ⟨n, Nat.lt_succ_self n⟩
      have hdecomp : T n x - xStar = (1 - a n) * (u - xStar) + a n * (g u - g xStar) := by
        dsimp only [T, u]
        rw [hfix]
        ring
      have h1a : 0 ≤ 1 - a n := by linarith [ha_le_one n]
      calc |T n x - xStar|
          ≤ |(1 - a n) * (u - xStar)| + |a n * (g u - g xStar)| := by
            rw [hdecomp]
            exact abs_add_le _ _
        _ = (1 - a n) * |u - xStar| + a n * |g u - g xStar| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1a, abs_of_nonneg (ha_nn n)]
        _ ≤ (1 - a n) * |u - xStar| + a n * (q * |u - xStar|) :=
            add_le_add_right (mul_le_mul_of_nonneg_left (hcontr u xStar) (ha_nn n))
              ((1 - a n) * |u - xStar|)
        _ = (1 + 0 - (1 - q) * a n) * |u - xStar| := by ring
        _ ≤ max 0 ((1 + 0 - (1 - q) * a n) * |u - xStar|) := le_max_right _ _)
  exact hae.exists.choose_spec

end BanachContraction

/-! ### Blum's generalization of the Robbins–Monro theorem -/

section RobbinsMonroBlum

/-- Elementary sign-aligned step bound: if `0 ≤ a`, `0 ≤ u * v`, `|v| ≤ A * |u| + B`, and
`a * A ≤ 1`, then `|u - a * v| ≤ max (a * B) (|u| - a * |v|)`. -/
private lemma abs_sub_mul_le_max_of_mul_nonneg {a u v A B : ℝ}
    (ha : 0 ≤ a) (huv : 0 ≤ u * v) (hv : |v| ≤ A * |u| + B) (haA : a * A ≤ 1) :
    |u - a * v| ≤ max (a * B) (|u| - a * |v|) := by
  by_cases hu : 0 ≤ u
  · by_cases hu0 : u = 0
    · subst hu0
      have hvB : |v| ≤ B := by simpa using hv
      rw [zero_sub, abs_neg, abs_mul, abs_of_nonneg ha]
      exact (mul_le_mul_of_nonneg_left hvB ha).trans (le_max_left _ _)
    · have hu_pos : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
      have hv_nn : 0 ≤ v := by
        by_contra hv_neg
        have : u * v < 0 := mul_neg_of_pos_of_neg hu_pos (not_le.mp hv_neg)
        linarith
      rw [abs_of_nonneg hu, abs_of_nonneg hv_nn] at hv ⊢
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have h1 : a * v - u ≤ a * B := by
          have h2 : a * v ≤ a * (A * u + B) := mul_le_mul_of_nonneg_left hv ha
          nlinarith
        linarith [le_max_left (a * B) (u - a * v)]
      · exact le_max_right _ _
  · have hu_neg : u < 0 := not_le.mp hu
    have hv_np : v ≤ 0 := by
      by_contra hv_pos
      have : u * v < 0 := mul_neg_of_neg_of_pos hu_neg (not_le.mp hv_pos)
      linarith
    have habs_u : |u| = -u := abs_of_neg hu_neg
    have habs_v : |v| = -v := abs_of_nonpos hv_np
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -(|u| - a * |v|) ≤ u - a * v := by
        rw [habs_u, habs_v]
        linarith
      linarith [le_max_right (a * B) (|u| - a * |v|)]
    · have h1 : u - a * v ≤ a * B := by
        have h2 : a * |v| ≤ a * (A * |u| + B) := mul_le_mul_of_nonneg_left hv ha
        rw [habs_u, habs_v] at h2
        nlinarith [abs_nonneg u]
      exact h1.trans (le_max_left _ _)

/-- Elementary sum-to-max inequality `u + v ≤ max (2 * v) (2 * u)` on `ℝ`. -/
private lemma add_le_max_two_mul (u v : ℝ) :
    u + v ≤ max (2 * v) (2 * u) := by
  by_cases huv : u ≤ v
  · exact (by linarith : u + v ≤ 2 * v).trans (le_max_left _ _)
  · exact (by linarith : u + v ≤ 2 * u).trans (le_max_right _ _)

/-- Auxiliary piecewise selector `if a ≤ b then x else y` on `ℕ`. -/
private def natStepGate (a b x y : ℕ) : ℕ :=
  if a ≤ b then x else y

private lemma natStepGate_of_le {a b : ℕ} (h : a ≤ b) (x y : ℕ) : natStepGate a b x y = x := by
  dsimp only [natStepGate]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma natStepGate_of_not_le {a b : ℕ} (h : ¬ a ≤ b) (x y : ℕ) :
    natStepGate a b x y = y := by
  dsimp only [natStepGate]
  exact ite_eq_right_iff.mpr fun hn ↦ absurd hn h

/-- Auxiliary piecewise selector `if N₀ ≤ n then x else y` on `ℝ`. -/
private def stepGate (N₀ n : ℕ) (x y : ℝ) : ℝ :=
  if N₀ ≤ n then x else y

private lemma stepGate_of_le {N₀ n : ℕ} (h : N₀ ≤ n) (x y : ℝ) : stepGate N₀ n x y = x := by
  dsimp only [stepGate]
  exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

private lemma stepGate_of_not_le {N₀ n : ℕ} (h : ¬ N₀ ≤ n) (x y : ℝ) : stepGate N₀ n x y = y := by
  dsimp only [stepGate]
  exact ite_eq_right_iff.mpr fun hn ↦ absurd hn h

/-- **Blum's Dvoretzky-bound construction**: given step sizes `a_n ≥ 0` with `a_n → 0` and
`∑_n a_n = ∞`, and a regression function `M : ℝ → ℝ` satisfying Blum's linear growth bound
`|M(x) - b| ≤ A |x - x_*| + B`, sign condition `(x - x_*)(M(x) - b) ≥ 0`, and uniform separation
away from `x_*`, Abel's theorem (`not_summable_iff_exists_pos_tendsto_zero_not_summable_mul`) yields
deterministic sequences `α_n, β_n, γ_n ≥ 0` with `α_n → 0`, `∑_n β_n < ∞`, `∑_n γ_n = ∞`, and
`|x + a_n (b - M(x)) - x_*| ≤ max(α_n, (1 + β_n)|x - x_*| - γ_n)`. -/
theorem exists_dvoretzky_bounds_of_blum_growth
    {a : ℕ → ℝ} {M : ℝ → ℝ} {b xStar A B : ℝ}
    (ha_nn : ∀ n, 0 ≤ a n)
    (ha_zero : Tendsto a atTop (𝓝 0))
    (ha_nsum : ¬ Summable a)
    (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B)
    (hgrowth : ∀ x, |M x - b| ≤ A * |x - xStar| + B)
    (hsign : ∀ x, 0 ≤ (x - xStar) * (M x - b))
    (hsep : ∀ δ > 0, ∃ m > 0, ∀ x, δ ≤ |x - xStar| → m ≤ |M x - b|) :
    ∃ α β γ : ℕ → ℝ,
      (∀ n, 0 ≤ α n) ∧ (∀ n, 0 ≤ β n) ∧ (∀ n, 0 ≤ γ n) ∧
      Tendsto α atTop (𝓝 0) ∧ Summable β ∧ ¬ Summable γ ∧
      ∀ n x, |x + a n * (b - M x) - xStar| ≤ max (α n) ((1 + β n) * |x - xStar| - γ n) := by
  classical
  obtain ⟨ρ, hρ_pos, hρ_zero, haρ_nsum⟩ :=
    (not_summable_iff_exists_pos_tendsto_zero_not_summable_mul ha_nn).mp ha_nsum
  have haA_zero : Tendsto (fun n ↦ a n * A) atTop (𝓝 0) := by
    simpa only [zero_mul] using ha_zero.mul_const A
  obtain ⟨N_A, hN_A⟩ := eventually_atTop.mp (haA_zero.eventually (ge_mem_nhds zero_lt_one))
  let m : ℕ → ℝ := fun k ↦ Classical.choose (hsep (1 / ((k : ℝ) + 1)) (by positivity))
  have hm_pos : ∀ k, 0 < m k := fun k ↦
    (Classical.choose_spec (hsep (1 / ((k : ℝ) + 1)) (by positivity))).1
  have hm_spec : ∀ (k : ℕ) (x : ℝ), 1 / ((k : ℝ) + 1) ≤ |x - xStar| → m k ≤ |M x - b| := fun k ↦
    (Classical.choose_spec (hsep (1 / ((k : ℝ) + 1)) (by positivity))).2
  let M_idx : ℕ → ℕ := fun k ↦
    Classical.choose (eventually_atTop.mp (hρ_zero.eventually (ge_mem_nhds (hm_pos k))))
  have hM_idx : ∀ k n, M_idx k ≤ n → ρ n ≤ m k := fun k ↦
    Classical.choose_spec (eventually_atTop.mp (hρ_zero.eventually (ge_mem_nhds (hm_pos k))))
  let N : ℕ → ℕ := Nat.rec (max N_A (M_idx 0)) fun k prev ↦ max (prev + 1) (M_idx (k + 1))
  have hN_step : ∀ k, N k < N (k + 1) := fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (N k)) (le_max_left _ _)
  have hN_mono : Monotone N := monotone_nat_of_le_succ fun k ↦ (hN_step k).le
  have hN_A_le : ∀ k, N_A ≤ N k := fun k ↦
    (le_max_left N_A (M_idx 0)).trans (hN_mono (Nat.zero_le k))
  have hN_M : ∀ k n, N k ≤ n → ρ n ≤ m k := by
    intro k n hkn
    cases k with
    | zero => exact hM_idx 0 n ((le_max_right N_A (M_idx 0)).trans hkn)
    | succ j => exact hM_idx (j + 1) n ((le_max_right (N j + 1) (M_idx (j + 1))).trans hkn)
  let N₀ : ℕ := N 0
  let kSeq : ℕ → ℕ :=
    Nat.rec 0 fun m prev ↦ natStepGate (N (prev + 1)) (m + 1) (prev + 1) prev
  have hkSeq_succ : ∀ m,
      kSeq (m + 1) = natStepGate (N (kSeq m + 1)) (m + 1) (kSeq m + 1) (kSeq m) :=
    fun _ ↦ rfl
  have hkSeq_zero_of_lt : ∀ m, m < N₀ → kSeq m = 0 := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ r ih =>
      intro hr
      have hr' : r < N₀ := Nat.lt_of_succ_lt hr
      rw [hkSeq_succ, ih hr', zero_add]
      have hnot : ¬ N 1 ≤ r + 1 := by
        have hN01 : N₀ < N 1 := hN_step 0
        omega
      exact natStepGate_of_not_le hnot _ _
  have hkSeq_mono : Monotone kSeq := by
    refine monotone_nat_of_le_succ fun m ↦ ?_
    rw [hkSeq_succ]
    rcases Classical.em (N (kSeq m + 1) ≤ m + 1) with hok | hok
    · rw [natStepGate_of_le hok]
      omega
    · rw [natStepGate_of_not_le hok]
  have hkSeq_spec : ∀ {n}, N₀ ≤ n → N (kSeq n) ≤ n := by
    intro n
    induction n with
    | zero =>
      intro h0
      exact h0
    | succ m ih =>
      intro hm1
      rw [hkSeq_succ]
      rcases Classical.em (N (kSeq m + 1) ≤ m + 1) with hstep_ok | hstep_ok
      · rw [natStepGate_of_le hstep_ok]
        exact hstep_ok
      · rw [natStepGate_of_not_le hstep_ok]
        rcases Classical.em (N₀ ≤ m) with hm | hm
        · exact (ih hm).trans (Nat.le_succ m)
        · have hm0 : m < N₀ := Nat.lt_of_not_ge hm
          rw [hkSeq_zero_of_lt m hm0]
          exact hm1
  have hkSeq_ge_at : ∀ K, K ≤ kSeq (N K) := by
    intro K
    induction K with
    | zero => exact Nat.zero_le _
    | succ r ih =>
      have hlt : N r < N (r + 1) := hN_step r
      obtain ⟨m, hm⟩ : ∃ m, N (r + 1) = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
      have hNrm : N r ≤ m := by omega
      have hkm : r ≤ kSeq m := ih.trans (hkSeq_mono hNrm)
      rw [hm, hkSeq_succ]
      rcases Classical.em (N (kSeq m + 1) ≤ m + 1) with hok | hok
      · rw [natStepGate_of_le hok]
        omega
      · rw [natStepGate_of_not_le hok]
        rcases Classical.em (r + 1 ≤ kSeq m) with hgt | hgt
        · exact hgt
        · have heq : kSeq m = r := by omega
          exfalso
          apply hok
          rw [heq, hm]
  have hkSeq_top : Tendsto kSeq atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro K
    exact ⟨N K, fun n hn ↦ (hkSeq_ge_at K).trans (hkSeq_mono hn)⟩
  let η : ℕ → ℝ := fun n ↦ stepGate N₀ n (1 / (Nat.cast (kSeq n) + 1)) 0
  have hη_nn : ∀ n, 0 ≤ η n := fun n ↦ by
    dsimp only [η]
    rcases Classical.em (N₀ ≤ n) with hn | hn
    · rw [stepGate_of_le hn]; positivity
    · rw [stepGate_of_not_le hn]
  have hη_zero : Tendsto η atTop (𝓝 0) := by
    have hk_cast : Tendsto (fun n ↦ (Nat.cast (kSeq n) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hkSeq_top
    have hk_real : Tendsto (fun n ↦ (Nat.cast (kSeq n) : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 hk_cast
    have hinv : Tendsto (fun n ↦ 1 / ((Nat.cast (kSeq n) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_inv_atTop_zero.comp hk_real).congr fun _ ↦ (one_div _).symm
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    dsimp only [η]
    rw [stepGate_of_le hn]
  let α : ℕ → ℝ := fun n ↦ stepGate N₀ n (max (a n * B) (η n)) (2 * (a n * B))
  let β : ℕ → ℝ := fun n ↦ stepGate N₀ n 0 (1 + 2 * a n * A)
  let γ : ℕ → ℝ := fun n ↦ stepGate N₀ n (a n * ρ n) 0
  refine ⟨α, β, γ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    dsimp only [α]
    rcases Classical.em (N₀ ≤ n) with hn | hn
    · rw [stepGate_of_le hn]
      exact le_max_of_le_right (hη_nn n)
    · rw [stepGate_of_not_le hn]
      exact mul_nonneg zero_le_two (mul_nonneg (ha_nn n) hB_nn)
  · intro n
    dsimp only [β]
    rcases Classical.em (N₀ ≤ n) with hn | hn
    · rw [stepGate_of_le hn]
    · rw [stepGate_of_not_le hn]
      have : 0 ≤ a n * A := mul_nonneg (ha_nn n) hA_nn
      linarith
  · intro n
    dsimp only [γ]
    rcases Classical.em (N₀ ≤ n) with hn | hn
    · rw [stepGate_of_le hn]
      exact mul_nonneg (ha_nn n) (hρ_pos n).le
    · rw [stepGate_of_not_le hn]
  · have haB_zero : Tendsto (fun n ↦ a n * B) atTop (𝓝 0) := by
      simpa only [zero_mul] using ha_zero.mul_const B
    have hmax_zero : Tendsto (fun n ↦ max (a n * B) (η n)) atTop (𝓝 0) := by
      simpa only [max_self] using haB_zero.max hη_zero
    refine hmax_zero.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    dsimp only [α]
    rw [stepGate_of_le hn]
  · rw [← summable_nat_add_iff N₀]
    refine summable_zero.congr fun n ↦ ?_
    have hge : N₀ ≤ n + N₀ := Nat.le_add_left N₀ n
    dsimp only [β]
    rw [stepGate_of_le hge]
  · rw [← summable_nat_add_iff N₀]
    intro hsum
    apply (summable_nat_add_iff N₀).not.mpr haρ_nsum
    refine hsum.congr fun n ↦ ?_
    have hge : N₀ ≤ n + N₀ := Nat.le_add_left N₀ n
    dsimp only [γ]
    rw [stepGate_of_le hge]
  · intro n x
    have hrew : x + a n * (b - M x) - xStar = (x - xStar) - a n * (M x - b) := by ring
    rw [hrew]
    dsimp only [α, β, γ]
    rcases Classical.em (N₀ ≤ n) with hn | hn
    · rw [stepGate_of_le hn, stepGate_of_le hn, stepGate_of_le hn]
      have haA_le : a n * A ≤ 1 := hN_A n ((hN_A_le 0).trans hn)
      have h1 := abs_sub_mul_le_max_of_mul_nonneg (ha_nn n) (hsign x) (hgrowth x) haA_le
      refine h1.trans (max_le ((le_max_left _ _).trans (le_max_left _ _)) ?_)
      by_cases hx : |x - xStar| ≤ η n
      · have hsub_le : |x - xStar| - a n * |M x - b| ≤ η n := by
          have : 0 ≤ a n * |M x - b| := mul_nonneg (ha_nn n) (abs_nonneg _)
          linarith
        exact hsub_le.trans ((le_max_right _ _).trans (le_max_left _ _))
      · have hx_gt : η n ≤ |x - xStar| := (not_le.mp hx).le
        have hη_eq : η n = 1 / ((Nat.cast (kSeq n) : ℝ) + 1) := by
          dsimp only [η]
          rw [stepGate_of_le hn]
        rw [hη_eq] at hx_gt
        have hM_ge : m (kSeq n) ≤ |M x - b| := hm_spec (kSeq n) x hx_gt
        have hρ_le : ρ n ≤ m (kSeq n) := hN_M (kSeq n) n (hkSeq_spec hn)
        have ha_mul : a n * ρ n ≤ a n * |M x - b| :=
          mul_le_mul_of_nonneg_left (hρ_le.trans hM_ge) (ha_nn n)
        have hsub_le : |x - xStar| - a n * |M x - b| ≤
            (1 + 0) * |x - xStar| - a n * ρ n := by
          linarith
        exact hsub_le.trans (le_max_right _ _)
    · rw [stepGate_of_not_le hn, stepGate_of_not_le hn, stepGate_of_not_le hn]
      have htri : |(x - xStar) - a n * (M x - b)| ≤
          (1 + a n * A) * |x - xStar| + a n * B := by
        calc |(x - xStar) - a n * (M x - b)|
            ≤ |x - xStar| + |a n * (M x - b)| := abs_sub _ _
          _ = |x - xStar| + a n * |M x - b| := by rw [abs_mul, abs_of_nonneg (ha_nn n)]
          _ ≤ |x - xStar| + a n * (A * |x - xStar| + B) :=
              add_le_add_right (mul_le_mul_of_nonneg_left (hgrowth x) (ha_nn n)) (|x - xStar|)
          _ = (1 + a n * A) * |x - xStar| + a n * B := by ring
      refine htri.trans ((add_le_max_two_mul _ _).trans ?_)
      have hmul_eq : 2 * ((1 + a n * A) * |x - xStar|) =
          (1 + (1 + 2 * a n * A)) * |x - xStar| - 0 := by
        ring
      rw [hmul_eq]

/-- **Blum's Generalization of the Robbins–Monro Theorem**: if `X_{n+1} = X_n + a_n (b - Y_n)`
where `X_0 ∈ L^2(P)`, `(Y_n)` is `ℱ_{n+1}`-measurable in `L^2(P)` with `P[Y_n | ℱ_n] = M(X_n)`
almost surely and uniformly bounded conditional second moments `𝔼[(M(X_n) - Y_n)^2] ≤ σSq`, step
sizes `a_n ≥ 0` satisfy `a_n → 0`, `∑_n a_n = ∞`, `∑_n a_n^2 < ∞`, and `M` satisfies Blum's
linear growth, sign, and separation conditions around `x_*`, then `X_n → x_*` almost surely. -/
theorem robbinsMonro_ae_tendsto_of_blum
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ mΩ} {X Y : ℕ → Ω → ℝ} {a : ℕ → ℝ} {M : ℝ → ℝ} {b xStar A B : ℝ}
    (hX_adapt : StronglyAdapted ℱ X)
    (hX₀_L2 : MemLp (X 0) 2 P)
    (hY_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Y n))
    (hY_L2 : ∀ n, MemLp (Y n) 2 P)
    (hstep : ∀ n ω, X (n + 1) ω = X n ω + a n * (b - Y n ω))
    (hY_cond : ∀ n, P[Y n | ℱ n] =ᵐ[P] fun ω ↦ M (X n ω))
    (hY_var : ∃ σSq : ℝ, ∀ n, ∫ ω, (M (X n ω) - Y n ω) ^ 2 ∂P ≤ σSq)
    (ha_nn : ∀ n, 0 ≤ a n)
    (ha_zero : Tendsto a atTop (𝓝 0))
    (ha_nsum : ¬ Summable a)
    (ha_sq_sum : Summable (fun n ↦ a n ^ 2))
    (hM_meas : Measurable M)
    (hA_nn : 0 ≤ A) (hB_nn : 0 ≤ B)
    (hgrowth : ∀ x, |M x - b| ≤ A * |x - xStar| + B)
    (hsign : ∀ x, 0 ≤ (x - xStar) * (M x - b))
    (hsep : ∀ δ > 0, ∃ m > 0, ∀ x, δ ≤ |x - xStar| → m ≤ |M x - b|) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 xStar) := by
  obtain ⟨α, β, γ, hα_nn, hβ_nn, hγ_nn, hα_zero, hβ_sum, hγ_nsum, hT_bnd⟩ :=
    exists_dvoretzky_bounds_of_blum_growth ha_nn ha_zero ha_nsum hA_nn hB_nn hgrowth hsign hsep
  let T : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ := fun n x ↦
    x ⟨n, Nat.lt_succ_self n⟩ + a n * (b - M (x ⟨n, Nat.lt_succ_self n⟩))
  let W : ℕ → Ω → ℝ := fun n ω ↦ a n * (M (X n ω) - Y n ω)
  have hMX_meas : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ M (X n ω)) := fun n ↦
    (hM_meas.comp (hX_adapt n).measurable).stronglyMeasurable
  have hT_meas : ∀ n, Measurable (T n) := by
    intro n
    have hcoord : Measurable (fun x : Fin (n + 1) → ℝ ↦ x ⟨n, Nat.lt_succ_self n⟩) :=
      measurable_pi_apply (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1))
    exact hcoord.add (measurable_const.mul (measurable_const.sub (hM_meas.comp hcoord)))
  have hW_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (W n) := fun n ↦
    (((hMX_meas n).mono (ℱ.mono (Nat.le_succ n))).sub (hY_meas n)).const_mul (a n)
  have hstep' : ∀ n ω, X (n + 1) ω = T n (fun i : Fin (n + 1) ↦ X i.1 ω) + W n ω := by
    intro n ω
    dsimp only [T, W]
    rw [hstep n ω]
    ring
  have hW_cond : ∀ n, P[W n | ℱ n] =ᵐ[P] 0 := by
    intro n
    have hY_int : Integrable (Y n) P := (hY_L2 n).integrable one_le_two
    have hMX_int : Integrable (fun ω ↦ M (X n ω)) P := integrable_condExp.congr (hY_cond n)
    have hMX_ce : P[fun ω ↦ M (X n ω) | ℱ n] = fun ω ↦ M (X n ω) :=
      condExp_of_stronglyMeasurable (ℱ.le n) (hMX_meas n) hMX_int
    have hsmul : P[W n | ℱ n] =ᵐ[P] a n • P[(fun ω ↦ M (X n ω)) - Y n | ℱ n] :=
      condExp_smul (a n) ((fun ω ↦ M (X n ω)) - Y n) (ℱ n)
    have hsub : P[(fun ω ↦ M (X n ω)) - Y n | ℱ n] =ᵐ[P]
        P[fun ω ↦ M (X n ω) | ℱ n] - P[Y n | ℱ n] :=
      condExp_sub hMX_int hY_int (ℱ n)
    filter_upwards [hsmul, hsub, hY_cond n] with ω h1 h2 h3
    simp only [Pi.zero_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hMX_ce] at h1 h2 ⊢
    rw [h1, h2, h3, sub_self, mul_zero]
  have hXM_L2 : ∀ n, MemLp (X n) 2 P ∧ MemLp (fun ω ↦ M (X n ω)) 2 P := by
    have hM_of_X : ∀ n, MemLp (X n) 2 P → MemLp (fun ω ↦ M (X n ω)) 2 P := by
      intro n hXn
      have hMX_aesm : AEStronglyMeasurable (fun ω ↦ M (X n ω)) P :=
        ((hMX_meas n).mono (ℱ.le n)).aestronglyMeasurable
      have hlin : MemLp (fun ω ↦ A * |X n ω| + (A * |xStar| + B + |b|)) 2 P :=
        (hXn.norm.const_mul A).add (memLp_const _)
      refine hlin.mono' hMX_aesm (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      have h1 : |M (X n ω)| ≤ |M (X n ω) - b| + |b| := by
        calc |M (X n ω)| = |(M (X n ω) - b) + b| := by ring_nf
          _ ≤ |M (X n ω) - b| + |b| := abs_add_le _ _
      have h2 : |X n ω - xStar| ≤ |X n ω| + |xStar| := abs_sub _ _
      have h3 := hgrowth (X n ω)
      nlinarith [abs_nonneg (X n ω), abs_nonneg xStar]
    intro n
    induction n with
    | zero => exact ⟨hX₀_L2, hM_of_X 0 hX₀_L2⟩
    | succ m ih =>
      have hX_succ : X (m + 1) = fun ω ↦ X m ω + a m * (b - Y m ω) := funext (hstep m)
      have hX_succ_L2 : MemLp (X (m + 1)) 2 P := by
        rw [hX_succ]
        exact ih.1.add (((memLp_const b).sub (hY_L2 m)).const_mul (a m))
      exact ⟨hX_succ_L2, hM_of_X (m + 1) hX_succ_L2⟩
  have hW_L2 : ∀ n, MemLp (W n) 2 P := fun n ↦
    ((hXM_L2 n).2.sub (hY_L2 n)).const_mul (a n)
  have hW_sum : Summable (fun n ↦ ∫ ω, (W n ω) ^ 2 ∂P) := by
    obtain ⟨σSq, hσSq⟩ := hY_var
    have hσ_nn : 0 ≤ σSq :=
      (integral_nonneg fun ω ↦ sq_nonneg (M (X 0 ω) - Y 0 ω)).trans (hσSq 0)
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (fun n ↦ ?_) (ha_sq_sum.mul_right σSq)
    have hsq_eq : (fun ω ↦ (W n ω) ^ 2) = fun ω ↦ a n ^ 2 * (M (X n ω) - Y n ω) ^ 2 := by
      ext ω
      dsimp only [W]
      ring
    rw [hsq_eq, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hσSq n) (sq_nonneg (a n))
  exact regular_dvoretzky_ae_tendsto hX_adapt hT_meas hW_meas hstep' hW_cond hW_L2 hW_sum
    hα_nn hβ_nn hγ_nn hα_zero hβ_sum hγ_nsum (fun n x ↦ hT_bnd n (x ⟨n, Nat.lt_succ_self n⟩))

end RobbinsMonroBlum

/-! ### Non-vacuity witness for Regular Dvoretzky's Theorem -/

section NonVacuityWitness

/-- **Non-vacuity witness for Regular Dvoretzky's Theorem**: on the two-point fair-coin space
`Bool` with `P = (1/2) δ_true + (1/2) δ_false` and filtration `ℱ_0 = ⊥`, `ℱ_{n+1} = ⊤`, all
hypotheses of `regular_dvoretzky_ae_tendsto` are jointly satisfied at `xStar = 0` with nontrivial
deterministic initial value `X_0 = 1` and non-zero step-`0` martingale-difference noise
`W_0 ≠ 0`. -/
theorem exists_nondegenerate_regular_dvoretzky_witness :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℕ inferInstance)
      (X W : ℕ → Bool → ℝ) (T : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ) (α β γ : ℕ → ℝ),
      (∀ ω, X 0 ω = 1) ∧
      W 0 ≠ 0 ∧
      StronglyAdapted ℱ X ∧
      (∀ n, Measurable (T n)) ∧
      (∀ n, StronglyMeasurable[ℱ (n + 1)] (W n)) ∧
      (∀ n ω, X (n + 1) ω = T n (fun i : Fin (n + 1) ↦ X i.1 ω) + W n ω) ∧
      (∀ n, P[W n | ℱ n] =ᵐ[P] 0) ∧
      (∀ n, MemLp (W n) 2 P) ∧
      Summable (fun n ↦ ∫ ω, (W n ω) ^ 2 ∂P) ∧
      (∀ n, 0 ≤ α n) ∧
      (∀ n, 0 ≤ β n) ∧
      (∀ n, 0 ≤ γ n) ∧
      Tendsto α atTop (𝓝 0) ∧
      Summable β ∧
      ¬ Summable γ ∧
      (∀ n (x : Fin (n + 1) → ℝ),
        |T n x - 0| ≤ max (α n) ((1 + β n) * |x ⟨n, Nat.lt_succ_self n⟩ - 0| - γ n)) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 0) := by
  let P : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp [P, ENNReal.inv_two_add_inv_two]
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool) :=
    { seq := fun n ↦ if n = 0 then ⊥ else ⊤
      mono' := fun i j hij ↦ by
        dsimp only
        split_ifs with hi hj hj
        · exact le_rfl
        · exact bot_le
        · omega
        · exact le_rfl
      le' := fun n ↦ by
        split_ifs
        · exact bot_le
        · exact le_top }
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hu_nn : ∀ n, 0 ≤ u n := fun _ ↦ by positivity
  have hu_nsum : ¬ Summable u := by
    intro hsum
    apply Real.not_summable_one_div_natCast
    rw [← summable_nat_add_iff 1]
    refine hsum.congr fun n ↦ ?_
    simp [u, Nat.cast_add_one]
  obtain ⟨ρ, hρ_pos, hρ_zero, huρ_nsum⟩ :=
    (not_summable_iff_exists_pos_tendsto_zero_not_summable_mul hu_nn).mp hu_nsum
  let T : (n : ℕ) → (Fin (n + 1) → ℝ) → ℝ := fun n x ↦
    (1 - u n) * x ⟨n, Nat.lt_succ_self n⟩
  let W : ℕ → Bool → ℝ := fun n ω ↦ if n = 0 then (if ω then 1 else -1) else 0
  let X_hist : (n : ℕ) → Fin (n + 1) → Bool → ℝ :=
    Nat.rec (fun _ _ ↦ 1) fun n prev i ω ↦
      if h : i.1 < n + 1 then prev ⟨i.1, h⟩ ω
      else T n (fun j : Fin (n + 1) ↦ prev j ω) + W n ω
  let X : ℕ → Bool → ℝ := fun n ω ↦ X_hist n ⟨n, Nat.lt_succ_self n⟩ ω
  have hX_zero : ∀ ω, X 0 ω = 1 := fun _ ↦ rfl
  have hX_succ : ∀ n ω, X (n + 1) ω = T n (fun i : Fin (n + 1) ↦ X i.1 ω) + W n ω := by
    intro n ω
    change
      (if h : n + 1 < n + 1 then _ else T n (fun j : Fin (n + 1) ↦ X_hist n j ω) + W n ω) = _
    split_ifs
    · omega
    · rfl
  have hW_ne : W 0 ≠ 0 := by
    intro h
    have htrue := congr_fun h true
    simp [W] at htrue
  have hX_adapt : StronglyAdapted ℱ X := by
    intro n
    cases n with
    | zero =>
      have heq : X 0 = fun _ ↦ (1 : ℝ) := funext hX_zero
      rw [heq]
      exact stronglyMeasurable_const
    | succ k =>
      have hℱ : ℱ (k + 1) = ⊤ := by simp [ℱ]
      rw [hℱ]
      exact (measurable_of_finite (X (k + 1))).stronglyMeasurable
  have hT_meas : ∀ n, Measurable (T n) := fun n ↦
    measurable_const.mul (measurable_pi_apply (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)))
  have hW_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (W n) := fun n ↦ by
    have hℱ : ℱ (n + 1) = ⊤ := by simp [ℱ]
    rw [hℱ]
    exact (measurable_of_finite (W n)).stronglyMeasurable
  have hW_L2 : ∀ n, MemLp (W n) 2 P := fun n ↦ by
    refine MemLp.of_bound (measurable_of_finite (W n)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ ?_)
    dsimp only [W]
    split_ifs <;> norm_num
  have hW_cond : ∀ n, P[W n | ℱ n] =ᵐ[P] 0 := by
    intro n
    cases n with
    | zero =>
      have hℱ : ℱ 0 = ⊥ := by simp [ℱ]
      rw [hℱ, condExp_bot (W 0)]
      have hint : ∫ ω, W 0 ω ∂P = 0 := by
        rw [integral_fintype Integrable.of_finite]
        simp [P, W, Measure.real]
      simp [hint]
      rfl
    | succ k =>
      have hW_zero : W (k + 1) = 0 := by ext ω; simp [W]
      rw [hW_zero, condExp_zero]
  have hW_sum : Summable (fun n ↦ ∫ ω, (W n ω) ^ 2 ∂P) := by
    refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
    have hn0 : n ≠ 0 := Finset.notMem_singleton.mp hn
    simp [W, hn0]
  have hT_bnd : ∀ n (x : Fin (n + 1) → ℝ),
      |T n x - 0| ≤ max (ρ n) ((1 + 0) * |x ⟨n, Nat.lt_succ_self n⟩ - 0| - u n * ρ n) := by
    intro n x
    have hu_le : u n ≤ 1 := by
      dsimp only [u]
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1 : |T n x - 0| ≤ max 0 ((1 + 0 - u n) * |x ⟨n, Nat.lt_succ_self n⟩ - 0|) := by
      dsimp only [T]
      rw [sub_zero, sub_zero, abs_mul, abs_of_nonneg (by linarith)]
      have hrew : (1 - u n) * |x ⟨n, Nat.lt_succ_self n⟩| =
          (1 + 0 - u n) * |x ⟨n, Nat.lt_succ_self n⟩| := by ring
      rw [hrew]
      exact le_max_right _ _
    have h2 := max_mul_sub_le_max_sub_of_nonneg (α := 0) (β := 0) (γ := u n) (ρ := ρ n)
      (x := x ⟨n, Nat.lt_succ_self n⟩ - 0) le_rfl (hu_nn n)
    have hmax_eq : max (0 : ℝ) ((1 + 0) * ρ n) = ρ n := by
      rw [add_zero, one_mul]
      exact max_eq_right (hρ_pos n).le
    rw [hmax_eq] at h2
    exact h1.trans h2
  have hae := regular_dvoretzky_ae_tendsto (P := P) (ℱ := ℱ) (X := X) (W := W) (T := T)
    (α := ρ) (β := fun _ ↦ 0) (γ := fun n ↦ u n * ρ n) (xStar := 0)
    hX_adapt hT_meas hW_meas hX_succ hW_cond hW_L2 hW_sum
    (fun n ↦ (hρ_pos n).le) (fun _ ↦ le_rfl) (fun n ↦ mul_nonneg (hu_nn n) (hρ_pos n).le)
    hρ_zero summable_zero huρ_nsum hT_bnd
  exact ⟨P, hP_prob, ℱ, X, W, T, ρ, fun _ ↦ 0, fun n ↦ u n * ρ n,
    hX_zero, hW_ne, hX_adapt, hT_meas, hW_meas, hX_succ, hW_cond, hW_L2, hW_sum,
    fun n ↦ (hρ_pos n).le, fun _ ↦ le_rfl, fun n ↦ mul_nonneg (hu_nn n) (hρ_pos n).le,
    hρ_zero, summable_zero, huρ_nsum, hT_bnd, hae⟩

end NonVacuityWitness

end Papers.arxiv_2202_05959
