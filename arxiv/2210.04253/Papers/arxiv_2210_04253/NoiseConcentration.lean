module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harsh Dolhare, Vivek Borkar, "A
   Concentration Bound for Distributed Stochastic Approximation", arXiv:2210.04253 (v1),
   https://arxiv.org/abs/2210.04253. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MartingaleExponential
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2210_04253.LyapunovTrapping

/-!
# Martingale Noise Convolution Concentration

Probabilistic building blocks for Dolhare–Borkar, *A Concentration Bound for Distributed
Stochastic Approximation* (`arXiv:2210.04253v1`, `Allerton-paper.tex`, Section 4 and Appendix):

1. **Appendix martingale-array inequality (`appendix_martingale_concentration`)**: direct
   specialization of `ProbabilityTheory.measureReal_abs_sum_range_gt_le_exp`
   (`Allerton-paper.tex`, Theorem `\ref{thm-appendix}`, equations `\eqref{LW1}`–`\eqref{LW2}`).
2. **Conditional telescoping survival (`prob_forall_block_le_ge`)**: lower-bounds
   `P(∀ k, ρ_k ≤ δ | B_{-1})` by subtracting the sum of per-block conditional failure probabilities
   `P(ρ_k > δ | B_{k-1})` (`Allerton-paper.tex`, `\eqref{prob-summation}`).
3. **Filtered distributed SA noise model (`IsDistributedSANoise`) & entrywise noise-convolution
   concentration (`measureReal_noiseConv_gt_le`)**: connects entrywise noise increments directly to
   `MeasureTheory.IsMartingaleDifference` (`IsDistributedSANoise.isMartingaleDifference_entry`) and
   combines `matHNorm_le_sqrt_condRatio_mul_entry`, stochastic row-sum bounds, and
   `ProbabilityTheory.measureReal_inter_abs_sum_Ico_gt_le_exp` to bound
   `P.real (B ∩ {ω | δ_noise < max_{0 ≤ m ≤ υ} ‖noiseConv P a M n m‖_H})` in both the sub-Gaussian
   (`δ̃ ≤ C * T_max / κ`) and sub-exponential (`C * T_max / κ < δ̃`) regimes.

## Main declarations

* `appendix_martingale_concentration`, `prob_forall_block_le_ge`
* `IsDistributedSANoise`, `IsDistributedSANoise.isMartingaleDifference_entry`,
  `rescaledNoiseThreshold`, `rescaledNoiseThreshold_def`, `noiseConv_entry`,
  `measurable_matHNorm_noiseConv`, `measureReal_noiseConv_gt_le`

## Source correspondence

* `Allerton-paper.tex` (`arXiv:2210.04253v1`), Section 2 (`\eqref{expbound}`), Section 4
  (`\eqref{prob-summation}`, `\eqref{probability-ref}`, lines 321–415), and Appendix Theorem
  `\ref{thm-appendix}` (`\eqref{LW1}`–`\eqref{LW2}`).

## Formalization Notes

* None in this module (uses the conditional martingale-array inequality from
  `PaperLib.Probability.Concentration.MartingaleExponential` directly without invoking the
  redundant bounded-increment calculation on lines 393–402).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2210_04253

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators Matrix NNReal RealInnerProductSpace Topology

section AppendixAndSurvival

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P_prob : Measure Ω}

/-- **Two-Regime Exponential Martingale Array Inequality**: tail bound for predictable martingale
arrays `S_n = ∑_{m < n} ξ_{m,n} d_m` with conditional exponential moment bound
`P[exp(ε |d_m|) | ℱ_m] ≤ᵐ C`, `∑_{m < n} A_{m,n} ≤ γ₁`, and `A_{m,n} ≤ γ₂ * w`. -/
theorem appendix_martingale_concentration [IsProbabilityMeasure P_prob]
    {ℱ : Filtration ℕ mΩ} (n : ℕ)
    {d ξ : ℕ → Ω → ℝ} {A : ℕ → ℝ} {ε C γ₁ γ₂ w δ : ℝ}
    (hd_meas : ∀ m ∈ Finset.range n, Measurable[ℱ (m + 1)] (d m))
    (hd_int : ∀ m ∈ Finset.range n, Integrable (d m) P_prob)
    (hd_mean : ∀ m ∈ Finset.range n, P_prob[d m | ℱ m] =ᵐ[P_prob] 0)
    (hExp_int : ∀ m ∈ Finset.range n, Integrable (fun ω ↦ Real.exp (ε * |d m ω|)) P_prob)
    (hExp_cond : ∀ m ∈ Finset.range n,
      P_prob[fun ω ↦ Real.exp (ε * |d m ω|) | ℱ m] ≤ᵐ[P_prob] fun _ ↦ C)
    (hξ_sm : ∀ m ∈ Finset.range n, StronglyMeasurable[ℱ m] (ξ m))
    (hξ_bound : ∀ m ∈ Finset.range n, ∀ᵐ ω ∂P_prob, |ξ m ω| ≤ A m)
    (hε : 0 < ε) (hC : 0 < C) (hγ₁_pos : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hw : 0 < w) (hδ : 0 < δ)
    (hγ₁ : ∑ m ∈ Finset.range n, A m ≤ γ₁)
    (hA_le : ∀ m ∈ Finset.range n, A m ≤ γ₂ * w) :
    P_prob.real {ω | δ < |∑ m ∈ Finset.range n, ξ m ω * d m ω|} ≤
      if δ ≤ C * γ₁ / ε then
        2 * Real.exp (-martingaleArrayExpConst ε C γ₁ γ₂ * δ ^ 2 / w)
      else
        2 * Real.exp (-martingaleArrayExpConst ε C γ₁ γ₂ * δ / w) :=
  measureReal_abs_sum_range_gt_le_exp n hd_meas hd_int hd_mean hExp_int hExp_cond
    hξ_sm hξ_bound hε hC hγ₁_pos hγ₂ hw hδ hγ₁ hA_le

/-- **Conditional Telescoping Survival Bound**: for an initial conditioning event `B_init` with
`0 < P.real B_init` and per-block tracking events `E k` with prefix intersections `Bseq 0 = B_init`,
`Bseq (k + 1) = Bseq k ∩ E k`, if `P.real (Bseq k ∩ (E k)ᶜ) ≤ P.real (Bseq k) * u k` for a
nonnegative summable sequence `u`, then
`1 - ∑' k, u k ≤ P.real (B_init ∩ ⋂ k, E k) / P.real B_init`. -/
theorem prob_forall_block_le_ge [IsFiniteMeasure P_prob]
    (B_init : Set Ω) (E : ℕ → Set Ω) (u : ℕ → ℝ)
    (hB : 0 < P_prob.real B_init) (hu_nn : ∀ k, 0 ≤ u k) :
    let Bseq : ℕ → Set Ω := Nat.rec B_init (fun k Bk ↦ Bk ∩ E k)
    (∀ k, P_prob.real (Bseq k ∩ (E k)ᶜ) ≤ P_prob.real (Bseq k) * u k) →
    Summable u →
    1 - ∑' k, u k ≤ P_prob.real (B_init ∩ ⋂ k, E k) / P_prob.real B_init :=
  measureReal_inter_iInter_div_ge B_init E u hB hu_nn

end AppendixAndSurvival

section NoiseConvolutionConcentration

/-- Filtered distributed SA process and martingale-difference noise assumptions:
- for each `ω`, `n ↦ X n ω` satisfies `IsDistributedSA P a h (X · ω) (M · ω)`;
- `X n` is `ℱ n`-adapted and `M (n + 1)` is `ℱ (n + 1)`-measurable;
- `M (n + 1)` has zero conditional mean given `ℱ n`: `P_prob[M (n + 1) · i j | ℱ n] =ᵐ 0`
  (hence `fun n ω ↦ M (n + 1) ω i j` satisfies `MeasureTheory.IsMartingaleDifference`);
- `rowSupNorm (M (n + 1) ω) ≤ K_M * (1 + rowSupNorm (X n ω))` everywhere;
- conditional exponential moment bound `P_prob[exp(κ_exp * |M (n + 1) ω i j|) | ℱ n] ≤ᵐ C_exp`. -/
structure IsDistributedSANoise {Ω ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} (P_prob : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (P : Matrix ι ι ℝ) (a : ℕ → ℝ) (h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ)
    (X M : ℕ → Ω → Matrix ι κ ℝ) (K_M κ_exp C_exp : ℝ) : Prop where
  /-- Sample-path distributed SA recursion. -/
  sa : ∀ ω, IsDistributedSA P a h (fun n ↦ X n ω) (fun n ↦ M n ω)
  /-- Entrywise `ℱ n`-adaptedness of `X n`. -/
  X_adapted : ∀ n i j, Measurable[ℱ n] (fun ω ↦ X n ω i j)
  /-- Entrywise `ℱ (n + 1)`-measurability of `M (n + 1)`. -/
  M_meas : ∀ n i j, Measurable[ℱ (n + 1)] (fun ω ↦ M (n + 1) ω i j)
  /-- Entrywise integrability of `M (n + 1)`. -/
  M_int : ∀ n i j, Integrable (fun ω ↦ M (n + 1) ω i j) P_prob
  /-- Martingale-difference zero conditional expectation property. -/
  M_mean : ∀ n i j, P_prob[fun ω ↦ M (n + 1) ω i j | ℱ n] =ᵐ[P_prob] 0
  /-- Linear row-norm growth bound on `M (n + 1)`. -/
  M_growth : ∀ n ω, rowSupNorm (M (n + 1) ω) ≤ K_M * (1 + rowSupNorm (X n ω))
  /-- Nonnegativity of `K_M`. -/
  KM_nonneg : 0 ≤ K_M
  /-- Entrywise integrability of `exp (κ_exp * |M (n + 1)|)`. -/
  exp_int : ∀ n i j, Integrable (fun ω ↦ Real.exp (κ_exp * |M (n + 1) ω i j|)) P_prob
  /-- Uniform conditional exponential moment bound `≤ᵐ C_exp`. -/
  exp_cond : ∀ n i j,
    P_prob[fun ω ↦ Real.exp (κ_exp * |M (n + 1) ω i j|) | ℱ n] ≤ᵐ[P_prob] fun _ ↦ C_exp
  /-- Positivity of the exponential scale `κ_exp`. -/
  kappa_pos : 0 < κ_exp
  /-- Positivity of the conditional moment constant `C_exp`. -/
  C_pos : 0 < C_exp

/-- Each coordinate process `n ↦ M (n + 1) · i j` of `IsDistributedSANoise` is a canonical
`MeasureTheory.IsMartingaleDifference` sequence with respect to `(ℱ, P_prob)`. -/
theorem IsDistributedSANoise.isMartingaleDifference_entry
    {Ω ι κ : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    {mΩ : MeasurableSpace Ω} {P_prob : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {P : Matrix ι ι ℝ} {a : ℕ → ℝ} {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {X M : ℕ → Ω → Matrix ι κ ℝ} {K_M κ_exp C_exp : ℝ}
    (hNoise : IsDistributedSANoise P_prob ℱ P a h X M K_M κ_exp C_exp) (i : ι) (j : κ) :
    IsMartingaleDifference (fun n ω ↦ M (n + 1) ω i j) ℱ P_prob :=
  isMartingaleDifference_iff.mpr
    ⟨fun n ↦ (hNoise.M_meas n i j).stronglyMeasurable,
      fun n ↦ hNoise.M_int n i j,
      fun n ↦ hNoise.M_mean n i j⟩

/-- Entrywise rescaled noise threshold `δ̃ = δ_noise / √(Λ(H) * |ι|^3 * |κ|)`. -/
def rescaledNoiseThreshold {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (κ : Type*)
    [Fintype κ] {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (δ_noise : ℝ) : ℝ :=
  δ_noise / √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian *
    (Fintype.card ι : ℝ) ^ 3 * (Fintype.card κ : ℝ))

theorem rescaledNoiseThreshold_def {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (κ : Type*)
    [Fintype κ] {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (δ_noise : ℝ) :
    rescaledNoiseThreshold κ hStoch hPrim δ_noise =
      δ_noise / √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian *
        (Fintype.card ι : ℝ) ^ 3 * (Fintype.card κ : ℝ)) := rfl

theorem rescaledNoiseThreshold_pos {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) {δ_noise : ℝ} (hδ : 0 < δ_noise) :
    0 < rescaledNoiseThreshold κ hStoch hPrim δ_noise := by
  unfold rescaledNoiseThreshold
  have hΛ : 0 < lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian :=
    lt_of_lt_of_le zero_lt_one (one_le_lyapunovCondRatio_lyapunovH hStoch hPrim)
  have hι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hκ : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  positivity

/-- Entrywise expansion of `noiseConv P a M n m`:
`noiseConv P a M n m r b =
  ∑ c, ∑ i ∈ range m, a (n + i) * (P ^ (m - 1 - i)) r c * M (n + i + 1) c b`. -/
theorem noiseConv_entry {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℝ) (a : ℕ → ℝ) (M : ℕ → Matrix ι κ ℝ) (n m : ℕ) (r : ι) (b : κ) :
    noiseConv P a M n m r b =
      ∑ c : ι, ∑ i ∈ Finset.range m, a (n + i) * (P ^ (m - 1 - i)) r c * M (n + i + 1) c b := by
  induction m generalizing r b with
  | zero => simp
  | succ m ih =>
    rw [noiseConv_succ]
    have hadd : (P * noiseConv P a M n m + a (n + m) • M (n + m + 1)) r b =
        (∑ c : ι, P r c * noiseConv P a M n m c b) + a (n + m) * M (n + m + 1) r b := by
      simp [Matrix.mul_apply]
    rw [hadd]
    have hsum : ∑ c : ι, P r c * noiseConv P a M n m c b =
        ∑ s : ι, ∑ i ∈ Finset.range m,
          a (n + i) * (P ^ (m - i)) r s * M (n + i + 1) s b := by
      have h1 : ∑ c : ι, P r c * noiseConv P a M n m c b =
          ∑ c : ι, P r c *
            (∑ s : ι, ∑ i ∈ Finset.range m,
              a (n + i) * (P ^ (m - 1 - i)) c s * M (n + i + 1) s b) :=
        Finset.sum_congr rfl fun c _ ↦ by rw [ih c b]
      rw [h1]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      have hpow : P ^ (m - i) = P * P ^ (m - 1 - i) := by
        rw [← pow_succ', show m - 1 - i + 1 = m - i by omega]
      have hentry : (P ^ (m - i)) r s = ∑ c : ι, P r c * (P ^ (m - 1 - i)) c s := by
        rw [hpow, Matrix.mul_apply]
      calc
        ∑ c : ι, P r c * (a (n + i) * (P ^ (m - 1 - i)) c s * M (n + i + 1) s b)
            = a (n + i) * (∑ c : ι, P r c * (P ^ (m - 1 - i)) c s) * M (n + i + 1) s b := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun c _ ↦ by ring
        _ = a (n + i) * (P ^ (m - i)) r s * M (n + i + 1) s b := by rw [hentry]
    have hrhs : (∑ s : ι, ∑ i ∈ Finset.range (m + 1),
          a (n + i) * (P ^ (m + 1 - 1 - i)) r s * M (n + i + 1) s b) =
        (∑ s : ι, ∑ i ∈ Finset.range m,
          a (n + i) * (P ^ (m - i)) r s * M (n + i + 1) s b) +
          a (n + m) * M (n + m + 1) r b := by
      have hsub1 : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      simp_rw [hsub1, Finset.sum_range_succ, Nat.sub_self, pow_zero]
      rw [Finset.sum_add_distrib]
      congr 1
      simp [Matrix.one_apply]
    rw [hsum, hrhs]

/-- Adaptedness of `ω ↦ matHNorm H (noiseConv P a (M · ω) n m)` to `ℱ N` whenever `n + m ≤ N`. -/
theorem measurable_matHNorm_noiseConv {Ω ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] {mΩ : MeasurableSpace Ω} {P_prob : Measure Ω} {ℱ : Filtration ℕ mΩ}
    {P : Matrix ι ι ℝ} {a : ℕ → ℝ} {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {X M : ℕ → Ω → Matrix ι κ ℝ} {K_M κ_exp C_exp : ℝ}
    (hNoise : IsDistributedSANoise P_prob ℱ P a h X M K_M κ_exp C_exp)
    (H : Matrix ι ι ℝ) {n m N : ℕ} (hnm : n + m ≤ N) :
    Measurable[ℱ N] (fun ω ↦ matHNorm H (noiseConv P a (fun q ↦ M q ω) n m)) := by
  have hnc_meas : ∀ (i : ι) (j : κ),
      Measurable[ℱ N] (fun ω ↦ noiseConv P a (fun q ↦ M q ω) n m i j) := by
    intro i j
    have hfn : (fun ω ↦ noiseConv P a (fun q ↦ M q ω) n m i j) =
        fun ω ↦ ∑ c : ι, ∑ r ∈ Finset.range m,
          a (n + r) * (P ^ (m - 1 - r)) i c * M (n + r + 1) ω c j := by
      ext ω; exact noiseConv_entry P a (fun q ↦ M q ω) n m i j
    rw [hfn]
    refine Finset.measurable_sum _ fun c _ ↦ Finset.measurable_sum _ fun r hr ↦ ?_
    have hr_lt : r < m := Finset.mem_range.mp hr
    have hstep_le : n + r + 1 ≤ N := by omega
    exact ((hNoise.M_meas (n + r) c j).mono (ℱ.mono hstep_le) le_rfl).const_mul _
  have hmatH_fn : (fun ω ↦ matHNorm H (noiseConv P a (fun q ↦ M q ω) n m)) =
      fun ω ↦ √(∑ j : κ, ∑ r : ι, noiseConv P a (fun q ↦ M q ω) n m r j *
        ∑ s : ι, H r s * noiseConv P a (fun q ↦ M q ω) n m s j) := by
    ext ω
    rw [matHNorm_def]
    exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by simp [dotProduct, mulVec])
  rw [hmatH_fn]
  refine Real.continuous_sqrt.measurable.comp ?_
  refine Finset.measurable_sum _ fun j _ ↦ Finset.measurable_sum _ fun r _ ↦ ?_
  refine (hnc_meas r j).mul (Finset.measurable_sum _ fun s _ ↦ ?_)
  exact measurable_const.mul (hnc_meas s j)

/-- **Conditional Exponential Concentration for `noiseConv`** (`Allerton-paper.tex`, Section 4,
lines 369–415): on any `ℱ n`-measurable event `B`, for a block `[n, n + υ]` satisfying
`stepClock a (n + υ) - stepClock a n ≤ T_max` (`0 < T_max`) and step-size ratio bound
`∀ j ∈ Ico n (n + υ), a j ≤ c_step * a n` (`0 < c_step`), the conditional probability that
`max_{0 ≤ m ≤ υ} matHNorm H (noiseConv P a (M · ω) n m) > δ_noise` is bounded by
`2 * |ι|^2 * |κ| * υ * P.real B * exp(-D * δ̃^2 / a n)` when `δ̃ ≤ C_exp * T_max / κ_exp`, and
`2 * |ι|^2 * |κ| * υ * P.real B * exp(-D * δ̃ / a n)` otherwise, where
`D = martingaleArrayExpConst κ_exp C_exp T_max c_step` and `δ̃ = rescaledNoiseThreshold`. -/
theorem measureReal_noiseConv_gt_le {Ω ι κ : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype κ] [Nonempty κ] {mΩ : MeasurableSpace Ω}
    {P_prob : Measure Ω} [IsProbabilityMeasure P_prob] {ℱ : Filtration ℕ mΩ}
    {P : Matrix ι ι ℝ} (hStoch : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    {a : ℕ → ℝ} (ha_pos : ∀ k, 0 < a k)
    {h : ι → EuclideanSpace ℝ κ → EuclideanSpace ℝ κ}
    {X M : ℕ → Ω → Matrix ι κ ℝ} {K_M κ_exp C_exp : ℝ}
    (hNoise : IsDistributedSANoise P_prob ℱ P a h X M K_M κ_exp C_exp)
    (n υ : ℕ) {B : Set Ω} (hB : MeasurableSet[ℱ n] B)
    {T_max c_step δ_noise : ℝ} (hTmax : 0 < T_max) (hc_step : 0 < c_step) (hδ : 0 < δ_noise)
    (hclock : stepClock a (n + υ) - stepClock a n ≤ T_max)
    (ha_ratio : ∀ j ∈ Finset.Ico n (n + υ), a j ≤ c_step * a n) :
    let δ_tilde := rescaledNoiseThreshold κ hStoch hPrim δ_noise
    let D := martingaleArrayExpConst κ_exp C_exp T_max c_step
    let rate := if δ_tilde ≤ C_exp * T_max / κ_exp then
      Real.exp (-D * δ_tilde ^ 2 / a n)
    else
      Real.exp (-D * δ_tilde / a n)
    let hne : (Finset.Icc 0 υ).Nonempty := ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le υ⟩⟩
    P_prob.real (B ∩ {ω | δ_noise < (Finset.Icc 0 υ).sup' hne
        (fun m ↦ matHNorm (lyapunovH hStoch hPrim) (noiseConv P a (fun k ↦ M k ω) n m))}) ≤
      P_prob.real B * (2 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) * (υ : ℝ) * rate) := by
  intro δ_tilde D rate hne
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ (ha_pos k).le
  have hδ_tilde_pos : 0 < δ_tilde := rescaledNoiseThreshold_pos hStoch hPrim hδ
  have hι_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hκ_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hΛ_pos : 0 < lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian :=
    lt_of_lt_of_le zero_lt_one (one_le_lyapunovCondRatio_lyapunovH hStoch hPrim)
  -- Step 1: Pointwise inclusion into the finite union over `m ∈ Icc 1 υ` and `(r, c, b)`.
  have hsub : B ∩ {ω | δ_noise < (Finset.Icc 0 υ).sup' hne
        (fun m ↦ matHNorm (lyapunovH hStoch hPrim) (noiseConv P a (fun k ↦ M k ω) n m))} ⊆
      ⋃ m ∈ Finset.Icc 1 υ, ⋃ r : ι, ⋃ c : ι, ⋃ b : κ,
        (B ∩ {ω | δ_tilde < |∑ j ∈ Finset.Ico n (n + m),
          (a j * (P ^ (m - 1 - (j - n))) r c) * M (j + 1) ω c b|}) := by
    intro ω ⟨hωB, hω_gt⟩
    have hlt_sup : δ_noise < (Finset.Icc 0 υ).sup' hne
        (fun m ↦ matHNorm (lyapunovH hStoch hPrim) (noiseConv P a (fun k ↦ M k ω) n m)) := hω_gt
    obtain ⟨m, hm_mem, hm_gt⟩ := (Finset.lt_sup'_iff hne).mp hlt_sup
    have hm_le : m ≤ υ := (Finset.mem_Icc.mp hm_mem).2
    have hm_pos : 1 ≤ m := by
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
      · exfalso
        rw [noiseConv_zero, matHNorm_zero] at hm_gt
        linarith
      · omega
    have hentry_sup := hm_gt.trans_le
      (matHNorm_le_sqrt_condRatio_mul_entry hStoch hPrim (noiseConv P a (fun k ↦ M k ω) n m))
    have hfac_pos : 0 < √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian *
        (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) := by positivity
    have hsup_gt : δ_noise / √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian *
        (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) <
        Finset.univ.sup' Finset.univ_nonempty
          (fun p : ι × κ ↦ |noiseConv P a (fun k ↦ M k ω) n m p.1 p.2|) :=
      (div_lt_iff₀ hfac_pos).mpr (by linarith)
    obtain ⟨⟨r, b⟩, _, hrb_gt⟩ := (Finset.lt_sup'_iff Finset.univ_nonempty).mp hsup_gt
    rw [noiseConv_entry] at hrb_gt
    have habs_sum : |∑ c : ι, ∑ i ∈ Finset.range m,
          a (n + i) * (P ^ (m - 1 - i)) r c * M (n + i + 1) ω c b| ≤
        ∑ c : ι, |∑ i ∈ Finset.range m,
          a (n + i) * (P ^ (m - 1 - i)) r c * M (n + i + 1) ω c b| := Finset.abs_sum_le_sum_abs _ _
    have hex_c : ∃ c : ι, δ_tilde < |∑ i ∈ Finset.range m,
        a (n + i) * (P ^ (m - 1 - i)) r c * M (n + i + 1) ω c b| := by
      by_contra! hall_le
      have hsum_le : ∑ c : ι, |∑ i ∈ Finset.range m,
          a (n + i) * (P ^ (m - 1 - i)) r c * M (n + i + 1) ω c b| ≤
          (Fintype.card ι : ℝ) * δ_tilde := by
        calc
          ∑ c : ι, |∑ i ∈ Finset.range m,
              a (n + i) * (P ^ (m - 1 - i)) r c * M (n + i + 1) ω c b|
              ≤ ∑ _c : ι, δ_tilde := Finset.sum_le_sum fun c _ ↦ hall_le c
          _ = (Fintype.card ι : ℝ) * δ_tilde := by simp
      have heq_thresh : (Fintype.card ι : ℝ) * δ_tilde =
          δ_noise / √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian *
            (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) := by
        dsimp [δ_tilde, rescaledNoiseThreshold]
        have hsq : √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian *
            (Fintype.card ι : ℝ) ^ 3 * (Fintype.card κ : ℝ)) =
            (Fintype.card ι : ℝ) *
              √(lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian *
                (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) := by
          have hrw : lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian *
              (Fintype.card ι : ℝ) ^ 3 * (Fintype.card κ : ℝ) =
              (Fintype.card ι : ℝ) ^ 2 *
                (lyapunovCondRatio (lyapunovH_posDef hStoch hPrim).isHermitian *
                  (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ)) := by ring
          rw [hrw, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hι_pos.le]
        rw [hsq]
        field_simp [hι_pos.ne', hfac_pos.ne']
      linarith
    obtain ⟨c, hc_gt⟩ := hex_c
    have hreindex : (∑ i ∈ Finset.range m,
          a (n + i) * (P ^ (m - 1 - i)) r c * M (n + i + 1) ω c b) =
        ∑ j ∈ Finset.Ico n (n + m),
          (a j * (P ^ (m - 1 - (j - n))) r c) * M (j + 1) ω c b := by
      refine Finset.sum_bij (fun i _ ↦ n + i)
        (fun i hi ↦ Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp hi; omega⟩)
        (fun i₁ _ i₂ _ h ↦ by omega)
        (fun j hj ↦ ⟨j - n, Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega),
          by have := Finset.mem_Ico.mp hj; omega⟩)
        (fun i _ ↦ by rw [Nat.add_sub_cancel_left])
    rw [hreindex] at hc_gt
    exact Set.mem_iUnion₂.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩,
      Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr ⟨b, hωB, hc_gt⟩⟩⟩⟩
  -- Step 2: Bound each `(m, r, c, b)` term by `P_prob.real B * (2 * rate)`.
  have hsingle : ∀ m ∈ Finset.Icc 1 υ, ∀ (r c : ι) (b : κ),
      P_prob.real (B ∩ {ω | δ_tilde < |∑ j ∈ Finset.Ico n (n + m),
        (a j * (P ^ (m - 1 - (j - n))) r c) * M (j + 1) ω c b|}) ≤
        P_prob.real B * (2 * rate) := by
    intro m hm r c b
    have hm_bounds := Finset.mem_Icc.mp hm
    let A : ℕ → ℝ := fun j ↦ a j * |(P ^ (m - 1 - (j - n))) r c|
    let ξ : ℕ → Ω → ℝ := fun j _ ↦ a j * (P ^ (m - 1 - (j - n))) r c
    let d : ℕ → Ω → ℝ := fun j ω ↦ M (j + 1) ω c b
    have hPpow_entry : ∀ q : ℕ, |(P ^ q) r c| ≤ 1 := fun q ↦ by
      have hPq : IsStochasticMatrix (P ^ q) := hStoch.pow q
      rw [abs_of_nonneg (hPq.nonneg r c)]
      exact hPq.row_sum r ▸ Finset.single_le_sum (fun j _ ↦ hPq.nonneg r j) (Finset.mem_univ c)
    have hAj_le_a : ∀ j, A j ≤ a j := fun j ↦ by
      dsimp [A]
      exact mul_le_of_le_one_right (ha_nn j) (hPpow_entry _)
    have hγ₁ : ∑ j ∈ Finset.Ico n (n + m), A j ≤ T_max := by
      have hsub_m : Finset.Ico n (n + m) ⊆ Finset.Ico n (n + υ) :=
        Finset.Ico_subset_Ico_right (by omega)
      calc
        ∑ j ∈ Finset.Ico n (n + m), A j
            ≤ ∑ j ∈ Finset.Ico n (n + m), a j := Finset.sum_le_sum fun j _ ↦ hAj_le_a j
        _ ≤ ∑ j ∈ Finset.Ico n (n + υ), a j := Finset.sum_le_sum_of_subset_of_nonneg hsub_m
              (fun j _ _ ↦ ha_nn j)
        _ = stepClock a (n + υ) - stepClock a n := (stepClock_sub_of_le (by omega)).symm
        _ ≤ T_max := hclock
    have hA_le : ∀ j ∈ Finset.Ico n (n + m), A j ≤ c_step * a n := fun j hj ↦ by
      have hj_u : j ∈ Finset.Ico n (n + υ) :=
        Finset.Ico_subset_Ico_right (by omega) hj
      exact (hAj_le_a j).trans (ha_ratio j hj_u)
    have hξ_bound : ∀ j ∈ Finset.Ico n (n + m), ∀ᵐ ω ∂P_prob, |ξ j ω| ≤ A j := fun j _ ↦
      ae_of_all _ fun _ ↦ by
        dsimp [ξ, A]
        rw [abs_mul, abs_of_nonneg (ha_nn j)]
    have hexp := measureReal_inter_abs_sum_Ico_gt_le_exp (P := P_prob) (ℱ := ℱ) n (n + m) hB
      (d := d) (ξ := ξ) (A := A) (ε := κ_exp) (C := C_exp) (γ₁ := T_max) (γ₂ := c_step)
      (w := a n) (δ := δ_tilde)
      (fun j _ ↦ hNoise.M_meas j c b)
      (fun j _ ↦ hNoise.M_int j c b)
      (fun j _ ↦ hNoise.M_mean j c b)
      (fun j _ ↦ hNoise.exp_int j c b)
      (fun j _ ↦ hNoise.exp_cond j c b)
      (fun _ _ ↦ stronglyMeasurable_const)
      hξ_bound
      hNoise.kappa_pos hNoise.C_pos hTmax hc_step (ha_pos n) hδ_tilde_pos hγ₁ hA_le
    refine hexp.trans_eq ?_
    dsimp [rate, D]
    split_ifs <;> rfl
  -- Step 3: Finite union bound across `m ∈ Icc 1 υ`, `r : ι`, `c : ι`, `b : κ`.
  have hunion_le : P_prob.real (⋃ m ∈ Finset.Icc 1 υ, ⋃ r : ι, ⋃ c : ι, ⋃ b : κ,
        (B ∩ {ω | δ_tilde < |∑ j ∈ Finset.Ico n (n + m),
          (a j * (P ^ (m - 1 - (j - n))) r c) * M (j + 1) ω c b|})) ≤
      ∑ m ∈ Finset.Icc 1 υ, ∑ r : ι, ∑ c : ι, ∑ b : κ,
        P_prob.real (B ∩ {ω | δ_tilde < |∑ j ∈ Finset.Ico n (n + m),
          (a j * (P ^ (m - 1 - (j - n))) r c) * M (j + 1) ω c b|}) := by
    let S (m : ℕ) (r c : ι) (b : κ) : Set Ω :=
      B ∩ {ω | δ_tilde < |∑ j ∈ Finset.Ico n (n + m),
        (a j * (P ^ (m - 1 - (j - n))) r c) * M (j + 1) ω c b|}
    have hub1 : P_prob.real (⋃ m ∈ Finset.Icc 1 υ, ⋃ r : ι, ⋃ c : ι, ⋃ b : κ, S m r c b) ≤
        ∑ m ∈ Finset.Icc 1 υ, P_prob.real (⋃ r : ι, ⋃ c : ι, ⋃ b : κ, S m r c b) :=
      measureReal_biUnion_finset_le _ _
    refine hub1.trans (Finset.sum_le_sum fun m _ ↦ ?_)
    have hub2 : P_prob.real (⋃ r : ι, ⋃ c : ι, ⋃ b : κ, S m r c b) ≤
        ∑ r : ι, P_prob.real (⋃ c : ι, ⋃ b : κ, S m r c b) := by
      simpa only [Finset.mem_univ, Set.iUnion_true] using
        measureReal_biUnion_finset_le (Finset.univ : Finset ι)
          (fun r ↦ ⋃ c : ι, ⋃ b : κ, S m r c b)
    refine hub2.trans (Finset.sum_le_sum fun r _ ↦ ?_)
    have hub3 : P_prob.real (⋃ c : ι, ⋃ b : κ, S m r c b) ≤
        ∑ c : ι, P_prob.real (⋃ b : κ, S m r c b) := by
      simpa only [Finset.mem_univ, Set.iUnion_true] using
        measureReal_biUnion_finset_le (Finset.univ : Finset ι) (fun c ↦ ⋃ b : κ, S m r c b)
    refine hub3.trans (Finset.sum_le_sum fun c _ ↦ ?_)
    simpa only [Finset.mem_univ, Set.iUnion_true] using
      measureReal_biUnion_finset_le (Finset.univ : Finset κ) (fun b ↦ S m r c b)
  calc
    P_prob.real (B ∩ {ω | δ_noise < (Finset.Icc 0 υ).sup' hne
        (fun m ↦ matHNorm (lyapunovH hStoch hPrim) (noiseConv P a (fun k ↦ M k ω) n m))})
        ≤ ∑ m ∈ Finset.Icc 1 υ, ∑ r : ι, ∑ c : ι, ∑ b : κ,
            P_prob.real (B ∩ {ω | δ_tilde < |∑ j ∈ Finset.Ico n (n + m),
              (a j * (P ^ (m - 1 - (j - n))) r c) * M (j + 1) ω c b|}) :=
          (measureReal_mono hsub (measure_ne_top P_prob _)).trans hunion_le
    _ ≤ ∑ _m ∈ Finset.Icc 1 υ, ∑ _r : ι, ∑ _c : ι, ∑ _b : κ, (P_prob.real B * (2 * rate)) :=
          Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun r _ ↦
            Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun b _ ↦ hsingle m hm r c b
    _ = P_prob.real B *
          (2 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) * (υ : ℝ) * rate) := by
          simp only [Finset.sum_const, Finset.card_univ, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul]
          ring

end NoiseConvolutionConcentration

end Papers.arxiv_2210_04253
end
