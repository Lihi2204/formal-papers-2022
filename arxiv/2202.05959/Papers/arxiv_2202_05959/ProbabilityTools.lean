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

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import PaperLib.Probability.StochasticApproximation.MartingaleNoise

import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Probability Prerequisites for the Derman–Sacks Proof of Dvoretzky's Theorem

Probability-theoretic prerequisites used in the Derman–Sacks proof of Dvoretzky's stochastic
approximation theorem (`arXiv:2202.05959`, Sections 3.1–3.2):

1. **Chebyshev's inequality** (`Chebyshev_ineq_div_mean0`): for a square-integrable real random
   variable `X` and `a > 0`, `P {ω | a ≤ |X ω|} ≤ ENNReal.ofReal ((∫ ω, (X ω) ^ 2 ∂P) / a ^ 2)`.
2. **Borel–Cantelli eventual bound** (`Borel_Cantelli`): if `∑' n, (∫ ω, (W n ω) ^ 2 ∂P) / α n ^ 2`
   converges for positive `α n`, then `|W n ω| ≤ α n` holds eventually almost surely.
3. **Loève's $L^2$ martingale-difference convergence theorem** (,
   `Ash_6_2_1_filter`): for an $L^2$ martingale-difference sequence `(Z_n)` on a finite measure
   space with `∑' n, ∫ ω, (Z n ω) ^ 2 ∂P < ∞`, the partial sums `∑ k ∈ range n, Z k ω` converge
   almost surely. Both the `0`-indexed martingale-difference form (`Z_n` is `ℱ_{n+1}`-measurable
   with `P[Z_n | ℱ_n] = 0`) and the shifted `X_{n+1}` indexing from Section 3.1 are provided.
4. **Adapted bounded sign-modulation**: multiplying an $L^2$ martingale-difference sequence `(W_n)`
   by an adapted process `(ε_n)` satisfying `|ε_n| ≤ 1` (such as `ε_n = sgn T_n`) preserves the
   martingale-difference property, `L^2` integrability, and summability of second moments.

## Main declarations

* `Papers.arxiv_2202_05959.measure_abs_ge_le_ofReal_integral_sq_div_sq`: Chebyshev's inequality
  for `L^2` random variables (`Chebyshev_ineq_div_mean0`).
* `Papers.arxiv_2202_05959.ae_eventually_abs_le_of_summable_integral_sq_div_sq`: Borel–Cantelli
  eventual bound `|W n ω| ≤ α n` almost surely (`Borel_Cantelli`).
* `Papers.arxiv_2202_05959.loeve_ae_exists_tendsto_sum_range`: Loève's $L^2$ martingale-difference
  series convergence (, `Ash_6_2_1_filter`).
* `Papers.arxiv_2202_05959.loeve_ae_exists_tendsto_sum_range_succ`: shifted `X_{n+1}` indexing
  variant of Loève's convergence theorem matching  verbatim.
* `Papers.arxiv_2202_05959.isMartingaleDifference_adapted_mul_of_abs_le_one`: adapted modulation
  with `|ε n ω| ≤ 1` preserves `MeasureTheory.IsMartingaleDifference`.
* `Papers.arxiv_2202_05959.memLp_two_adapted_mul_of_abs_le_one`: adapted modulation with
  `|ε n ω| ≤ 1` preserves `MemLp · 2 P`.
* `Papers.arxiv_2202_05959.integral_sq_adapted_mul_le`: second-moment domination
  `∫ ω, (ε n ω * W n ω) ^ 2 ∂P ≤ ∫ ω, (W n ω) ^ 2 ∂P`.
* `Papers.arxiv_2202_05959.summable_integral_sq_adapted_mul`: summability of second moments under
  adapted modulation with `|ε n ω| ≤ 1`.
* `Papers.arxiv_2202_05959.loeve_ae_exists_tendsto_sum_range_adapted_mul`: almost-sure convergence
  of `∑ k ∈ range n, ε k ω * W k ω` for adapted `|ε k ω| ≤ 1`.

## Source correspondence

* `sec3_1_form_overview.tex`:
  -  (`Ash_6_2_1_filter`): `loeve_ae_exists_tendsto_sum_range`,
    `loeve_ae_exists_tendsto_sum_range_succ`, `loeve_ae_exists_tendsto_sum_range_adapted_mul`.
  - Section 3.1 (`Z_n := W_n sgn T_n` and `|Z_n| ≤ α_n` a.s.):
    `isMartingaleDifference_adapted_mul_of_abs_le_one`, `memLp_two_adapted_mul_of_abs_le_one`,
    `integral_sq_adapted_mul_le`, `summable_integral_sq_adapted_mul`,
    `ae_eventually_abs_le_of_summable_integral_sq_div_sq`.
* `sec3_2_prob_overview.tex`:
  - `Chebyshev_ineq_div_mean0`: `measure_abs_ge_le_ofReal_integral_sq_div_sq`.
  - `Borel_Cantelli`: `ae_eventually_abs_le_of_summable_integral_sq_div_sq`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory Topology
open scoped ENNReal

namespace Papers.arxiv_2202_05959

/-! ### Chebyshev's inequality -/

section Chebyshev

/-- **Chebyshev's inequality** (`Chebyshev_ineq_div_mean0`): for a square-integrable real random
variable `X` and `a > 0`, the measure of `{ω | a ≤ |X ω|}` is bounded above by
`ENNReal.ofReal ((∫ ω, (X ω) ^ 2 ∂P) / a ^ 2)`. -/
theorem measure_abs_ge_le_ofReal_integral_sq_div_sq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} (hX : MemLp X 2 P) {a : ℝ} (ha : 0 < a) :
    P {ω | a ≤ |X ω|} ≤ ENNReal.ofReal ((∫ ω, (X ω) ^ 2 ∂P) / a ^ 2) := by
  have hX_sq : Integrable (fun ω ↦ (X ω) ^ 2) P := hX.integrable_sq
  let f : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal ((X ω) ^ 2)
  have hf_meas : AEMeasurable f P := hX_sq.aemeasurable.ennreal_ofReal
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha
  have hsub : {ω | a ≤ |X ω|} ⊆ {ω | ENNReal.ofReal (a ^ 2) ≤ f ω} := by
    intro ω hω
    change ENNReal.ofReal (a ^ 2) ≤ ENNReal.ofReal ((X ω) ^ 2)
    refine ENNReal.ofReal_le_ofReal ?_
    have hsq : a ^ 2 ≤ |X ω| ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos ha, abs_abs])
    simpa only [sq_abs] using hsq
  have hmarkov : ENNReal.ofReal (a ^ 2) * P {ω | ENNReal.ofReal (a ^ 2) ≤ f ω} ≤
      ∫⁻ ω, f ω ∂P :=
    mul_meas_ge_le_lintegral₀ hf_meas (ENNReal.ofReal (a ^ 2))
  have hlint : ∫⁻ ω, f ω ∂P = ENNReal.ofReal (∫ ω, (X ω) ^ 2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal hX_sq (ae_of_all _ fun ω ↦ sq_nonneg (X ω))).symm
  have ha2_ne_zero : ENNReal.ofReal (a ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr ha2_pos).ne'
  calc
    P {ω | a ≤ |X ω|} ≤ P {ω | ENNReal.ofReal (a ^ 2) ≤ f ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, f ω ∂P) / ENNReal.ofReal (a ^ 2) :=
      (ENNReal.le_div_iff_mul_le (Or.inl ha2_ne_zero) (Or.inl ENNReal.ofReal_ne_top)).mpr <| by
        rw [mul_comm]
        exact hmarkov
    _ = ENNReal.ofReal (∫ ω, (X ω) ^ 2 ∂P) / ENNReal.ofReal (a ^ 2) := by rw [hlint]
    _ = ENNReal.ofReal ((∫ ω, (X ω) ^ 2 ∂P) / a ^ 2) :=
      (ENNReal.ofReal_div_of_pos ha2_pos).symm

end Chebyshev

/-! ### Borel–Cantelli eventual bound -/

section BorelCantelli

/-- **Borel–Cantelli eventual bound** (`Borel_Cantelli`): if `(W n)` is a sequence of `L^2(P)`
random variables and `(α n)` is a sequence of positive real thresholds such that
`∑' n, (∫ ω, (W n ω) ^ 2 ∂P) / α n ^ 2` converges, then `|W n ω| ≤ α n` holds eventually as
`n → ∞` for `P`-almost every `ω`. -/
theorem ae_eventually_abs_le_of_summable_integral_sq_div_sq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W : ℕ → Ω → ℝ} (hW : ∀ n, MemLp (W n) 2 P)
    {α : ℕ → ℝ} (hα_pos : ∀ n, 0 < α n)
    (hsum : Summable (fun n ↦ (∫ ω, (W n ω) ^ 2 ∂P) / α n ^ 2)) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |W n ω| ≤ α n := by
  let E : ℕ → Set Ω := fun n ↦ {ω | α n ≤ |W n ω|}
  let c : ℕ → ℝ := fun n ↦ (∫ ω, (W n ω) ^ 2 ∂P) / α n ^ 2
  have hc_nn : ∀ n, 0 ≤ c n := fun n ↦
    div_nonneg (integral_nonneg fun ω ↦ sq_nonneg (W n ω)) (sq_nonneg (α n))
  have hE_le : ∀ n, P (E n) ≤ ENNReal.ofReal (c n) := fun n ↦
    measure_abs_ge_le_ofReal_integral_sq_div_sq (hW n) (hα_pos n)
  have htsum_le : ∑' n, P (E n) ≤ ENNReal.ofReal (∑' n, c n) := by
    calc
      ∑' n, P (E n) ≤ ∑' n, ENNReal.ofReal (c n) := tsum_le_tsum hE_le
      _ = ENNReal.ofReal (∑' n, c n) := (ENNReal.ofReal_tsum_of_nonneg hc_nn hsum).symm
  have htsum_ne_top : ∑' n, P (E n) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top htsum_le
  have hlimsup : P (limsup E atTop) = 0 := measure_limsup_atTop_eq_zero htsum_ne_top
  filter_upwards [compl_mem_ae_iff.mpr hlimsup] with ω hω
  have hnot_freq : ¬ (∃ᶠ n in atTop, ω ∈ E n) := by
    rwa [← mem_limsup_iff_frequently_mem]
  rw [not_frequently] at hnot_freq
  exact hnot_freq.mono fun n hn ↦ le_of_not_ge hn

end BorelCantelli

/-! ### Loève's $L^2$ martingale-difference convergence theorem -/

section Loeve

/-- **Loève's $L^2$ martingale-difference series convergence**: on a finite measure space, if
`(Z n)` is an `L^2(P)` martingale-difference sequence with respect to `(ℱ, P)` (meaning `Z n` is
`ℱ (n + 1)`-measurable and `P[Z n | ℱ n] =ᵐ[P] 0`) such that `∑' n, ∫ ω, (Z n ω) ^ 2 ∂P < ∞`, then
the partial sums `∑ k ∈ Finset.range n, Z k ω` converge to a finite limit for `P`-almost every
`ω`. -/
theorem loeve_ae_exists_tendsto_sum_range
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {Z : ℕ → Ω → ℝ}
    (hZ_meas : ∀ n, StronglyMeasurable[ℱ (n + 1)] (Z n))
    (hZ_L2 : ∀ n, MemLp (Z n) 2 P)
    (hZ_cond : ∀ n, P[Z n | ℱ n] =ᵐ[P] 0)
    (hZ_sum : Summable (fun n ↦ ∫ ω, (Z n ω) ^ 2 ∂P)) :
    ∀ᵐ ω ∂P, ∃ S : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, Z k ω) atTop (𝓝 S) := by
  have hZ_md : IsMartingaleDifference Z ℱ P :=
    isMartingaleDifference_iff.mpr ⟨hZ_meas, fun n ↦ (hZ_L2 n).integrable one_le_two, hZ_cond⟩
  have hw_adapt : StronglyAdapted ℱ (fun (_ : ℕ) (_ : Ω) ↦ (1 : ℝ)) :=
    fun _ ↦ stronglyMeasurable_const
  have hw_L2 : ∀ n, MemLp (fun ω ↦ (1 : ℝ) • Z n ω) 2 P := fun n ↦ by
    simpa only [one_smul] using hZ_L2 n
  have hsum' : Summable (fun n ↦ ∫ ω, (1 : ℝ) ^ 2 * ‖Z n ω‖ ^ 2 ∂P) := by
    convert hZ_sum using 2 with n
    congr 1 with ω
    rw [one_pow, one_mul, Real.norm_eq_abs, sq_abs]
  obtain ⟨S_lim, _, _, hae⟩ :=
    hZ_md.exists_memLp_two_and_ae_tendsto_weightedNoiseSum hw_adapt hw_L2 hsum'
  filter_upwards [hae] with ω hω
  refine ⟨S_lim ω, ?_⟩
  simpa only [weightedNoiseSum_const_one, martingaleSum_def] using hω

/-- Shifted-index version of Loève's $L^2$ martingale-difference convergence theorem for `X_{n+1}`:
if `(X n)` is strongly `ℱ`-adapted and in `L^2(P)` with `P[X (n + 1) | ℱ n] =ᵐ[P] 0` for all `n`
and `Summable (fun n ↦ ∫ ω, (X n ω) ^ 2 ∂P)`, then `∑ k ∈ Finset.range n, X k ω` converges
`P`-almost surely. -/
theorem loeve_ae_exists_tendsto_sum_range_succ
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ n, StronglyMeasurable[ℱ n] (X n))
    (hX_L2 : ∀ n, MemLp (X n) 2 P)
    (hX_cond : ∀ n, P[X (n + 1) | ℱ n] =ᵐ[P] 0)
    (hX_sum : Summable (fun n ↦ ∫ ω, (X n ω) ^ 2 ∂P)) :
    ∀ᵐ ω ∂P, ∃ S : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, X k ω) atTop (𝓝 S) := by
  let Z : ℕ → Ω → ℝ := fun n ↦ X (n + 1)
  have hZ_sum : Summable (fun n ↦ ∫ ω, (Z n ω) ^ 2 ∂P) := by
    have hshift := (summable_nat_add_iff 1).mpr hX_sum
    convert hshift using 2 with n
  have hae := loeve_ae_exists_tendsto_sum_range (fun n ↦ hX_meas (n + 1))
    (fun n ↦ hX_L2 (n + 1)) hX_cond hZ_sum
  filter_upwards [hae] with ω ⟨S', hS'⟩
  refine ⟨X 0 ω + S', ?_⟩
  rw [← tendsto_add_atTop_iff_nat 1]
  have hsum_succ : (fun n ↦ ∑ k ∈ Finset.range (n + 1), X k ω) =
      fun n ↦ X 0 ω + ∑ k ∈ Finset.range n, Z k ω := by
    ext n
    rw [Finset.sum_range_succ', add_comm]
  rw [hsum_succ]
  exact tendsto_const_nhds.add hS'

end Loeve

/-! ### Adapted bounded sign-modulation -/

section AdaptedModulation

/-- Pointwise square inequality `(ε * w) ^ 2 ≤ w ^ 2` whenever `|ε| ≤ 1`. -/
private lemma mul_sq_le_sq_of_abs_le_one {ε w : ℝ} (hε : |ε| ≤ 1) :
    (ε * w) ^ 2 ≤ w ^ 2 := by
  have hε_sq : ε ^ 2 ≤ 1 := by
    have habs_sq : |ε| ^ 2 ≤ 1 ^ 2 := sq_le_sq.mpr (by rwa [abs_one, abs_abs])
    simpa only [sq_abs, one_pow] using habs_sq
  calc
    (ε * w) ^ 2 = ε ^ 2 * w ^ 2 := mul_pow ε w 2
    _ ≤ 1 * w ^ 2 := mul_le_mul_of_nonneg_right hε_sq (sq_nonneg w)
    _ = w ^ 2 := one_mul _

/-- Multiplying a real martingale-difference sequence `W` by a strongly `ℱ`-adapted process `ε`
satisfying `|ε n ω| ≤ 1` (such as `ε n = sgn (T n)`) yields a martingale-difference sequence. -/
theorem isMartingaleDifference_adapted_mul_of_abs_le_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {W ε : ℕ → Ω → ℝ}
    (hW : IsMartingaleDifference W ℱ P)
    (hε_adapt : StronglyAdapted ℱ ε)
    (hε_bdd : ∀ n ω, |ε n ω| ≤ 1) :
    IsMartingaleDifference (fun n ω ↦ ε n ω * W n ω) ℱ P :=
  hW.smul_adapted_of_bdd hε_adapt fun n ↦ ⟨1, hε_bdd n⟩

/-- Multiplying an `L^2(P)` sequence `W` by a strongly `ℱ`-adapted process `ε` satisfying
`|ε n ω| ≤ 1` preserves `MemLp · 2 P`. -/
theorem memLp_two_adapted_mul_of_abs_le_one
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {W ε : ℕ → Ω → ℝ}
    (hW_L2 : ∀ n, MemLp (W n) 2 P)
    (hε_adapt : StronglyAdapted ℱ ε)
    (hε_bdd : ∀ n ω, |ε n ω| ≤ 1) (n : ℕ) :
    MemLp (fun ω ↦ ε n ω * W n ω) 2 P := by
  have hε_aesm : AEStronglyMeasurable (ε n) P :=
    ((hε_adapt n).mono (ℱ.le n)).aestronglyMeasurable
  have hmul_aesm : AEStronglyMeasurable (fun ω ↦ ε n ω * W n ω) P :=
    hε_aesm.mul (hW_L2 n).aestronglyMeasurable
  refine (memLp_two_iff_integrable_sq hmul_aesm).mpr ?_
  refine (hW_L2 n).integrable_sq.mono' (hmul_aesm.pow 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_sq_le_sq_of_abs_le_one (hε_bdd n ω)

/-- Second-moment domination under bounded modulation: if `|ε n ω| ≤ 1` and `W n ∈ L^2(P)`, then
`∫ ω, (ε n ω * W n ω) ^ 2 ∂P ≤ ∫ ω, (W n ω) ^ 2 ∂P`. -/
theorem integral_sq_adapted_mul_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W ε : ℕ → Ω → ℝ}
    (hW_L2 : ∀ n, MemLp (W n) 2 P)
    (hε_bdd : ∀ n ω, |ε n ω| ≤ 1) (n : ℕ) :
    ∫ ω, (ε n ω * W n ω) ^ 2 ∂P ≤ ∫ ω, (W n ω) ^ 2 ∂P :=
  integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (hW_L2 n).integrable_sq
    (ae_of_all _ fun ω ↦ mul_sq_le_sq_of_abs_le_one (hε_bdd n ω))

/-- Summability of second moments is preserved under bounded modulation `|ε n ω| ≤ 1`. -/
theorem summable_integral_sq_adapted_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {W ε : ℕ → Ω → ℝ}
    (hW_L2 : ∀ n, MemLp (W n) 2 P)
    (hε_bdd : ∀ n ω, |ε n ω| ≤ 1)
    (hW_sum : Summable (fun n ↦ ∫ ω, (W n ω) ^ 2 ∂P)) :
    Summable (fun n ↦ ∫ ω, (ε n ω * W n ω) ^ 2 ∂P) :=
  Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun n ↦ integral_sq_adapted_mul_le hW_L2 hε_bdd n) hW_sum

/-- Combined Loève convergence for bounded adapted sign-modulation: on a finite measure space, if
`(W n)` is an `L^2(P)` martingale-difference sequence with `∑' n, ∫ ω, (W n ω) ^ 2 ∂P < ∞` and
`(ε n)` is strongly `ℱ`-adapted with `|ε n ω| ≤ 1`, then `∑ k ∈ Finset.range n, ε k ω * W k ω`
converges `P`-almost surely. -/
theorem loeve_ae_exists_tendsto_sum_range_adapted_mul
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
    {ℱ : Filtration ℕ mΩ} {W ε : ℕ → Ω → ℝ}
    (hW : IsMartingaleDifference W ℱ P)
    (hW_L2 : ∀ n, MemLp (W n) 2 P)
    (hε_adapt : StronglyAdapted ℱ ε)
    (hε_bdd : ∀ n ω, |ε n ω| ≤ 1)
    (hW_sum : Summable (fun n ↦ ∫ ω, (W n ω) ^ 2 ∂P)) :
    ∀ᵐ ω ∂P, ∃ S : ℝ, Tendsto (fun n ↦ ∑ k ∈ Finset.range n, ε k ω * W k ω) atTop (𝓝 S) :=
  have hmod := isMartingaleDifference_adapted_mul_of_abs_le_one hW hε_adapt hε_bdd
  loeve_ae_exists_tendsto_sum_range hmod.stronglyMeasurable_succ
    (memLp_two_adapted_mul_of_abs_le_one hW_L2 hε_adapt hε_bdd)
    hmod.condExp_ae_eq_zero (summable_integral_sq_adapted_mul hW_L2 hε_bdd hW_sum)

end AdaptedModulation

end Papers.arxiv_2202_05959
