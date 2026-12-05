module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amedeo Roberto Esposito, Adrien
   Vandenbroucque, Michael Gastpar, "On Sibson's $\alpha$-Mutual Information", arXiv:2202.03951
   (v1), https://arxiv.org/abs/2202.03951. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_03951.Defs
import PaperLib.InformationTheory.Renyi.Monotonicity
import Mathlib.Probability.Kernel.Defs

/-!
# Background on Rényi Divergence and Sibson Mutual Information (`arXiv:2202.03951v1`)

This module formalizes Section II of Amedeo Roberto Esposito, Adrien Vandenbroucque, and Michael
Gastpar, *"On Sibson's $\alpha$-Mutual Information"* (`arXiv:2202.03951v1`), under standard Lean
axioms on canonical `Mathlib` and `PaperLib` carriers.

## Main declarations and source correspondence

- Definition 1 & Remark 1 (`conference_041818.tex:125-137`):
  `exists_dominating_probabilityMeasure`, `hellingerIntegral_eq_lintegral_rnDeriv_mul_of_pos`,
  `renyiDiv_ofReal_eq_dominating`, `lintegral_rnDeriv_rpow_mul_congr_dominating`,
  `lintegral_rnDeriv_rpow_mul_eq_div_dP`, `lintegral_rnDeriv_rpow_mul_eq_div_dQ`,
  `renyiDiv_ofReal_eq_top_of_one_lt_of_not_ac`,
  `tendsto_renyiDiv_ofReal_nhdsGT_one_of_klDiv_top_or_lt_top`.
- Definition 2 & Eq. (2) (`conference_041818.tex:139-150`): `weightMeasure`, `familyKernel`,
  `sibsonInfoRadius_eq_posSibsonMI`, `sibsonInfoRadius_eq_posSibsonMI_normalized`,
  `coe_sibsonInfoRadius_eq_sibsonInfoRadiusRaw`, `posSibsonMI_one_compProd_eq_klDiv`,
  `tendsto_posSibsonMI_nhdsGT_one`.
- Maximal Leakage (`conference_041818.tex:151`): `maximalLeakage_eq_fintype`,
  `maximalLeakage_eq_lintegral_finite`, `tendsto_posSibsonMI_atTop_maximalLeakage_finite`.
- Proposition 1, Theorem 39, Lemma 1 & Counterexample 1 (`conference_041818.tex:155-198`):
  `negRenyiDiv_properties_of_neg`, `rv_negRenyiDiv_le_comp`, `extRenyiDiv_monotone_order`,
  `extRenyiDiv_skew_symmetry`, `negRenyiDiv_skew_symmetry`, `counterexample1Mu1`,
  `counterexample1Mu2`, `counterexample1Nu`, `negRenyiDiv_counterexample1_lt`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for full paper notes).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace Papers.arxiv_2202_03951

/-! ### Dominating-measure formulas and invariance for positive-order Rényi divergence -/

section DominatingMeasure

variable {Ω : Type*} [MeasurableSpace Ω]

/-- For any two probability measures $P$ and $Q$ on $\Omega$, the midpoint mixture
$\mu = \frac{1}{2}(P + Q)$ is a probability measure dominating both $P$ and $Q$. -/
theorem exists_dominating_probabilityMeasure (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    ∃ μ : Measure Ω, μ = (2 : ℝ≥0∞)⁻¹ • (P + Q) ∧
      IsProbabilityMeasure μ ∧ P ≪ μ ∧ Q ≪ μ := by
  let μ : Measure Ω := (2 : ℝ≥0∞)⁻¹ • (P + Q)
  have h2_ne : (2 : ℝ≥0∞)⁻¹ ≠ 0 := by simp
  have hμ_prob : IsProbabilityMeasure μ := ⟨by
    change (2 : ℝ≥0∞)⁻¹ * (P univ + Q univ) = 1
    rw [measure_univ, measure_univ, show (1 : ℝ≥0∞) + 1 = 2 by norm_num,
      ENNReal.inv_mul_cancel (by norm_num) (by simp)]⟩
  have hP_sum : P ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right Q
  have hQ_sum : Q ≪ P + Q := Measure.AbsolutelyContinuous.rfl.add_right' P
  refine ⟨μ, rfl, hμ_prob, ?_, ?_⟩
  · exact Measure.AbsolutelyContinuous.mk fun s _ hμs ↦
      hP_sum ((mul_eq_zero.1 hμs).resolve_left h2_ne)
  · exact Measure.AbsolutelyContinuous.mk fun s _ hμs ↦
      hQ_sum ((mul_eq_zero.1 hμs).resolve_left h2_ne)

/-- **Dominating-measure invariance of the positive-order Hellinger integral**: for any
$\sigma$-finite measures $P, Q, \mu$ with $P \ll \mu$ and $Q \ll \mu$ and any $\alpha > 0$ with
$\alpha \ne 1$,
$$H_\alpha(P \Vert Q) =
  \int \left(\frac{dP}{d\mu}\right)^\alpha \left(\frac{dQ}{d\mu}\right)^{1 - \alpha} d\mu.$$ -/
theorem hellingerIntegral_eq_lintegral_rnDeriv_mul_of_pos
    {P Q μ : Measure Ω} [SigmaFinite P] [SigmaFinite Q] [SigmaFinite μ]
    (hPμ : P ≪ μ) (hQμ : Q ≪ μ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    hellingerIntegral α P Q =
      ∫⁻ ω, P.rnDeriv μ ω ^ α * Q.rnDeriv μ ω ^ (1 - α) ∂μ := by
  rcases lt_or_gt_of_ne hα₁ with hlt | hgt
  · exact hellingerIntegral_eq_lintegral_rnDeriv_mul hQμ hα₀ hlt
  · have hneg : 1 - α < 0 := by linarith
    have h1 := (negHellingerIntegral_eq_hellingerIntegral_one_sub (μ := Q) (ν := P) hneg).symm
    rw [sub_sub_cancel] at h1
    rw [h1, negHellingerIntegral_eq_lintegral_rnDeriv_mul hQμ hPμ hneg]
    refine lintegral_congr fun ω ↦ ?_
    rw [sub_sub_cancel, mul_comm]

/-- **Dominating-measure representation of positive-order Rényi $\alpha$-divergence**: for any
$\sigma$-finite measures $P, Q, \mu$ with $P \ll \mu$ and $Q \ll \mu$ and any $\alpha > 0$ with
$\alpha \ne 1$,
$$D_\alpha(P \Vert Q) =
  \frac{1}{\alpha - 1} \log \int \left(\frac{dP}{d\mu}\right)^\alpha
    \left(\frac{dQ}{d\mu}\right)^{1 - \alpha} d\mu.$$ -/
theorem renyiDiv_ofReal_eq_dominating
    {P Q μ : Measure Ω} [SigmaFinite P] [SigmaFinite Q] [SigmaFinite μ]
    (hPμ : P ≪ μ) (hQμ : Q ≪ μ) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    renyiDiv (ENNReal.ofReal α) P Q =
      ((((α - 1)⁻¹ : ℝ) : EReal) *
        ENNReal.log (∫⁻ ω, P.rnDeriv μ ω ^ α * Q.rnDeriv μ ω ^ (1 - α) ∂μ)).toENNReal := by
  rw [renyiDiv_ofReal hα₀ hα₁, hellingerIntegral_eq_lintegral_rnDeriv_mul_of_pos hPμ hQμ hα₀ hα₁]

/-- **Dominating-measure independence**: the density integral
$\int p^\alpha q^{1 - \alpha} \, d\mu$ is independent of the choice of $\sigma$-finite dominating
measure $\mu$. -/
theorem lintegral_rnDeriv_rpow_mul_congr_dominating
    {P Q μ₁ μ₂ : Measure Ω} [SigmaFinite P] [SigmaFinite Q] [SigmaFinite μ₁] [SigmaFinite μ₂]
    (hP₁ : P ≪ μ₁) (hQ₁ : Q ≪ μ₁) (hP₂ : P ≪ μ₂) (hQ₂ : Q ≪ μ₂)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) :
    ∫⁻ ω, P.rnDeriv μ₁ ω ^ α * Q.rnDeriv μ₁ ω ^ (1 - α) ∂μ₁ =
      ∫⁻ ω, P.rnDeriv μ₂ ω ^ α * Q.rnDeriv μ₂ ω ^ (1 - α) ∂μ₂ := by
  rw [← hellingerIntegral_eq_lintegral_rnDeriv_mul_of_pos hP₁ hQ₁ hα₀ hα₁,
    ← hellingerIntegral_eq_lintegral_rnDeriv_mul_of_pos hP₂ hQ₂ hα₀ hα₁]

private lemma rpow_mul_rpow_eq_mul_div_rpow {p q : ℝ≥0∞} (hp_top : p ≠ ∞) (hq_top : q ≠ ∞)
    {α : ℝ} (hα : 0 < α) :
    p ^ α * q ^ (1 - α) = p * (q / p) ^ (1 - α) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [ENNReal.zero_rpow_of_pos hα]
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [ENNReal.zero_div]
    rcases lt_trichotomy (1 - α) 0 with hneg | hzero | hpos
    · rw [ENNReal.zero_rpow_of_neg hneg,
        ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.2 hp0) hp_top).ne',
        ENNReal.mul_top hp0]
    · have hα1 : α = 1 := by linarith
      simp [hα1]
    · simp [ENNReal.zero_rpow_of_pos hpos]
  lift p to ℝ≥0 using hp_top
  lift q to ℝ≥0 using hq_top
  have hp_pos : 0 < (p : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (by exact_mod_cast hp0))
  have hq_pos : 0 < (q : ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 (by exact_mod_cast hq0))
  have hdiv : ((q : ℝ≥0∞) / (p : ℝ≥0∞)) = ENNReal.ofReal ((q : ℝ) / (p : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hp_pos, ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]
  have hp_of : (p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := ENNReal.ofReal_coe_nnreal.symm
  have hq_of : (q : ℝ≥0∞) = ENNReal.ofReal (q : ℝ) := ENNReal.ofReal_coe_nnreal.symm
  calc (p : ℝ≥0∞) ^ α * (q : ℝ≥0∞) ^ (1 - α)
      = ENNReal.ofReal ((p : ℝ) ^ α * (q : ℝ) ^ (1 - α)) := by
        rw [hp_of, hq_of, ENNReal.ofReal_rpow_of_pos hp_pos,
          ENNReal.ofReal_rpow_of_pos hq_pos,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hp_pos.le _)]
    _ = ENNReal.ofReal ((p : ℝ) * ((q : ℝ) / (p : ℝ)) ^ (1 - α)) := by
        congr 1
        rw [Real.div_rpow hq_pos.le hp_pos.le, div_eq_mul_inv, ← Real.rpow_neg hp_pos.le]
        calc (p : ℝ) ^ α * (q : ℝ) ^ (1 - α)
            = ((p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-(1 - α))) * (q : ℝ) ^ (1 - α) := by
                rw [← Real.rpow_add hp_pos]; congr 2; ring
          _ = (p : ℝ) * ((q : ℝ) ^ (1 - α) * (p : ℝ) ^ (-(1 - α))) := by
                rw [Real.rpow_one]; ring
    _ = (p : ℝ≥0∞) * ((q : ℝ≥0∞) / (p : ℝ≥0∞)) ^ (1 - α) := by
        rw [hdiv, ENNReal.ofReal_mul hp_pos.le, ← hp_of,
          ← ENNReal.ofReal_rpow_of_pos (div_pos hq_pos hp_pos)]

/-- **Density-ratio identity with respect to $P$**: for any $\sigma$-finite measures $P, Q, \mu$
with $P \ll \mu$ and any $\alpha > 0$,
$$\int p^\alpha q^{1 - \alpha} \, d\mu = \int \left(\frac{q}{p}\right)^{1 - \alpha} dP$$
where $p = dP / d\mu$ and $q = dQ / d\mu$. -/
theorem lintegral_rnDeriv_rpow_mul_eq_div_dP
    {P Q μ : Measure Ω} [SigmaFinite P] [SigmaFinite Q] [SigmaFinite μ]
    (hPμ : P ≪ μ) {α : ℝ} (hα : 0 < α) :
    ∫⁻ ω, P.rnDeriv μ ω ^ α * Q.rnDeriv μ ω ^ (1 - α) ∂μ =
      ∫⁻ ω, (Q.rnDeriv μ ω / P.rnDeriv μ ω) ^ (1 - α) ∂P := by
  have hmeas : AEMeasurable (fun ω ↦ (Q.rnDeriv μ ω / P.rnDeriv μ ω) ^ (1 - α)) μ :=
    (((Measure.measurable_rnDeriv Q μ).div (Measure.measurable_rnDeriv P μ)).pow_const
      (1 - α)).aemeasurable
  rw [← lintegral_rnDeriv_mul hPμ hmeas]
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top P μ, Measure.rnDeriv_lt_top Q μ] with ω hp hq
  exact rpow_mul_rpow_eq_mul_div_rpow hp.ne hq.ne hα

/-- **Density-ratio identity with respect to $Q$**: for any $\sigma$-finite measures $P, Q, \mu$
with $P \ll \mu$ and $Q \ll \mu$, any $\alpha > 0$, and assuming $P \ll Q$ or $\alpha < 1$,
$$\int p^\alpha q^{1 - \alpha} \, d\mu = \int \left(\frac{p}{q}\right)^\alpha dQ$$
where $p = dP / d\mu$ and $q = dQ / d\mu$. -/
theorem lintegral_rnDeriv_rpow_mul_eq_div_dQ
    {P Q μ : Measure Ω} [SigmaFinite P] [SigmaFinite Q] [SigmaFinite μ]
    (hPμ : P ≪ μ) (hQμ : Q ≪ μ) {α : ℝ} (hα : 0 < α) (hcond : P ≪ Q ∨ α < 1) :
    ∫⁻ ω, P.rnDeriv μ ω ^ α * Q.rnDeriv μ ω ^ (1 - α) ∂μ =
      ∫⁻ ω, (P.rnDeriv μ ω / Q.rnDeriv μ ω) ^ α ∂Q := by
  have hmeas : AEMeasurable (fun ω ↦ (P.rnDeriv μ ω / Q.rnDeriv μ ω) ^ α) μ :=
    (((Measure.measurable_rnDeriv P μ).div (Measure.measurable_rnDeriv Q μ)).pow_const
      α).aemeasurable
  rw [← lintegral_rnDeriv_mul hQμ hmeas]
  have hp_zero_on_q_zero : ∀ᵐ ω ∂μ, P ≪ Q → Q.rnDeriv μ ω = 0 → P.rnDeriv μ ω = 0 := by
    by_cases hPQ : P ≪ Q
    · let Z : Set Ω := {ω | Q.rnDeriv μ ω = 0}
      have hZ_meas : MeasurableSet Z :=
        measurableSet_eq_fun (Measure.measurable_rnDeriv Q μ) measurable_const
      have hQZ : Q Z = 0 := by
        rw [← Measure.setLIntegral_rnDeriv' hQμ hZ_meas]
        exact (setLIntegral_eq_zero_iff hZ_meas (Measure.measurable_rnDeriv Q μ)).2
          (Filter.Eventually.of_forall fun _ hω ↦ hω)
      have hPZ : P Z = 0 := hPQ hQZ
      have hpZ : ∫⁻ ω in Z, P.rnDeriv μ ω ∂μ = 0 := by
        rw [Measure.setLIntegral_rnDeriv' hPμ hZ_meas, hPZ]
      filter_upwards [(setLIntegral_eq_zero_iff hZ_meas (Measure.measurable_rnDeriv P μ)).1 hpZ]
        with ω hω _ hq0 using hω hq0
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hPQ
  refine lintegral_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top P μ, Measure.rnDeriv_lt_top Q μ, hp_zero_on_q_zero]
    with ω hp hq hpq0
  rcases eq_or_ne (Q.rnDeriv μ ω) 0 with hq0 | hq0
  · rcases hcond with hPQ | hlt
    · simp [hq0, hpq0 hPQ hq0, ENNReal.zero_rpow_of_pos hα]
    · simp [hq0, ENNReal.zero_rpow_of_pos (sub_pos.2 hlt)]
  · rcases eq_or_ne (P.rnDeriv μ ω) 0 with hp0 | hp0
    · simp [hp0, ENNReal.zero_rpow_of_pos hα]
    · set p0 : ℝ≥0 := (P.rnDeriv μ ω).toNNReal
      set q0 : ℝ≥0 := (Q.rnDeriv μ ω).toNNReal
      have hp_eq : P.rnDeriv μ ω = ENNReal.ofReal (p0 : ℝ) := by
        rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hp.ne]
      have hq_eq : Q.rnDeriv μ ω = ENNReal.ofReal (q0 : ℝ) := by
        rw [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal hq.ne]
      have hp_pos : 0 < (p0 : ℝ) :=
        NNReal.coe_pos.2 (pos_iff_ne_zero.2 fun h0 ↦ hp0 (by simp [hp_eq, h0]))
      have hq_pos : 0 < (q0 : ℝ) :=
        NNReal.coe_pos.2 (pos_iff_ne_zero.2 fun h0 ↦ hq0 (by simp [hq_eq, h0]))
      rw [hp_eq, hq_eq, ← ENNReal.ofReal_div_of_pos hq_pos,
        ENNReal.ofReal_rpow_of_pos hp_pos, ENNReal.ofReal_rpow_of_pos hq_pos,
        ENNReal.ofReal_rpow_of_pos (div_pos hp_pos hq_pos),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hp_pos.le _),
        ← ENNReal.ofReal_mul hq_pos.le]
      congr 1
      rw [Real.div_rpow hp_pos.le hq_pos.le, div_eq_mul_inv, ← Real.rpow_neg hq_pos.le]
      calc (p0 : ℝ) ^ α * (q0 : ℝ) ^ (1 - α)
          = (p0 : ℝ) ^ α * ((q0 : ℝ) ^ (1 : ℝ) * (q0 : ℝ) ^ (-α)) := by
              rw [← Real.rpow_add hq_pos, ← sub_eq_add_neg]
        _ = (q0 : ℝ) * ((p0 : ℝ) ^ α * (q0 : ℝ) ^ (-α)) := by
              rw [Real.rpow_one]; ring

/-- For $\alpha > 1$, if $P$ is not absolutely continuous with respect to $Q$, then
$D_\alpha(P \Vert Q) = \infty$. -/
theorem renyiDiv_ofReal_eq_top_of_one_lt_of_not_ac
    {P Q : Measure Ω} {α : ℝ} (hα : 1 < α) (hPQ : ¬ P ≪ Q) :
    renyiDiv (ENNReal.ofReal α) P Q = ∞ := by
  have hpos : 0 < (α - 1)⁻¹ := inv_pos.2 (sub_pos.2 hα)
  rw [renyiDiv_ofReal (zero_lt_one.trans hα) hα.ne',
    hellingerIntegral_of_one_lt_of_not_ac hα hPQ, ENNReal.log_top,
    EReal.coe_mul_top_of_pos hpos, EReal.toENNReal_top]

/-- **Right continuity of $D_\alpha(P \Vert Q)$ at $\alpha = 1$**: for probability measures
$P, Q$, if either $D_{\mathrm{KL}}(P \Vert Q) = \infty$ or there exists $\beta > 1$ with
$D_\beta(P \Vert Q) < \infty$, then $\lim_{\alpha \downarrow 1} D_\alpha(P \Vert Q) =
D_{\mathrm{KL}}(P \Vert Q)$. -/
theorem tendsto_renyiDiv_ofReal_nhdsGT_one_of_klDiv_top_or_lt_top
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : klDiv P Q = ∞ ∨ ∃ β : ℝ, 1 < β ∧ renyiDiv (ENNReal.ofReal β) P Q < ∞) :
    Tendsto (fun α : ℝ ↦ renyiDiv (ENNReal.ofReal α) P Q) (𝓝[>] 1) (𝓝 (klDiv P Q)) := by
  rcases h with htop | ⟨β, hβ1, hβfin⟩
  · rw [htop]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α)
    symm
    rw [← top_le_iff, ← htop, ← renyiDiv_one]
    exact renyiDiv_mono (by simpa using hα.le)
  · exact tendsto_renyiDiv_ofReal_nhdsGT_one hβ1 hβfin.ne

end DominatingMeasure

/-! ### Sibson's information radius as a special case of `posSibsonMI` and maximal leakage -/

section InfoRadiusAndPositiveSibson

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private lemma finset_sum_measure_apply {ι Z : Type*} [MeasurableSpace Z] (s : Finset ι)
    (μ : ι → Measure Z) (A : Set Z) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => rw [Finset.sum_insert hi, add_apply, Finset.sum_insert hi, ih]

private lemma lintegral_finset_sum_measure' {ι Z : Type*} [MeasurableSpace Z]
    (s : Finset ι) (μ : ι → Measure Z) (f : Z → ℝ≥0∞) :
    ∫⁻ z, f z ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁻ z, f z ∂μ i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    rw [Finset.sum_insert hi, lintegral_add_measure, Finset.sum_insert hi, ih]

/-- Discrete measure $\sum_{i = 1}^n w_i \delta_i$ on `Fin n` induced by nonnegative weights
$w : \mathrm{Fin}\,n \to \mathbb{R}_{\ge 0}$. -/
noncomputable def weightMeasure {n : ℕ} (w : Fin n → ℝ≥0) : Measure (Fin n) :=
  weightedMeasureSum w Measure.dirac

/-- Definitional unfolding of `weightMeasure`. -/
theorem weightMeasure_def {n : ℕ} (w : Fin n → ℝ≥0) :
    weightMeasure w = weightedMeasureSum w Measure.dirac :=
  (rfl)

/-- Singleton evaluation of `weightMeasure`. -/
@[simp, grind =]
theorem weightMeasure_singleton {n : ℕ} (w : Fin n → ℝ≥0) (i : Fin n) :
    weightMeasure w {i} = (w i : ℝ≥0∞) := by
  rw [weightMeasure_def, weightedMeasureSum_def, finset_sum_measure_apply,
    Finset.sum_eq_single i]
  · simp [smul_apply, Measure.dirac_apply' i (measurableSet_singleton i)]
  · intro j _ hji
    rw [smul_apply, Measure.dirac_apply' j (measurableSet_singleton i),
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hji), smul_zero]
  · simp

/-- When $\sum_i w_i = 1$, `weightMeasure w` is a probability measure on `Fin n`. -/
theorem isProbabilityMeasure_weightMeasure {n : ℕ} {w : Fin n → ℝ≥0}
    (hw : ∑ i : Fin n, w i = 1) :
    IsProbabilityMeasure (weightMeasure w) := ⟨by
  rw [← Finset.coe_univ, ← sum_measure_singleton]
  simp_rw [weightMeasure_singleton]
  exact_mod_cast hw⟩

/-- Finite-index transition kernel $i \mapsto \mu_i$ from `Fin n` into $Y$. -/
noncomputable def familyKernel {n : ℕ} (μ : Fin n → Measure Y) : Kernel (Fin n) Y :=
  Kernel.ofFunOfCountable μ

/-- Definitional unfolding of `familyKernel`. -/
theorem familyKernel_def {n : ℕ} (μ : Fin n → Measure Y) :
    familyKernel μ = Kernel.ofFunOfCountable μ :=
  (rfl)

/-- Evaluation of `familyKernel` at index $i$. -/
@[simp, grind =]
theorem familyKernel_apply {n : ℕ} (μ : Fin n → Measure Y) (i : Fin n) :
    familyKernel μ i = μ i :=
  (rfl)

/-- If every $\mu_i$ is a probability measure, `familyKernel μ` is a Markov kernel. -/
theorem isMarkovKernel_familyKernel {n : ℕ} (μ : Fin n → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] :
    IsMarkovKernel (familyKernel μ) :=
  ⟨fun i ↦ by rw [familyKernel_apply]; infer_instance⟩

/-- Pushforward of `weightMeasure w` through `familyKernel μ` equals the weighted mixture
`weightedMeasureSum w μ`. -/
theorem comp_familyKernel_weightMeasure {n : ℕ} (w : Fin n → ℝ≥0) (μ : Fin n → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] :
    familyKernel μ ∘ₘ weightMeasure w = weightedMeasureSum w μ := by
  have : IsMarkovKernel (familyKernel μ) := isMarkovKernel_familyKernel μ
  ext B hB
  rw [Measure.bind_apply hB (Kernel.aemeasurable _), weightMeasure_def, weightedMeasureSum_def,
    lintegral_finset_sum_measure', weightedMeasureSum_def, finset_sum_measure_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, familyKernel_apply, smul_apply, smul_eq_mul]

private lemma lintegral_weightMeasure {n : ℕ} (w : Fin n → ℝ≥0) (f : Fin n → ℝ≥0∞) :
    ∫⁻ i, f i ∂weightMeasure w = ∑ i : Fin n, (w i : ℝ≥0∞) * f i := by
  rw [weightMeasure_def, weightedMeasureSum_def, lintegral_finset_sum_measure']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

private instance instIsFiniteMeasureWeightMeasure {n : ℕ} (w : Fin n → ℝ≥0) :
    IsFiniteMeasure (weightMeasure w) := ⟨by
  rw [← Finset.coe_univ, ← sum_measure_singleton]
  simp_rw [weightMeasure_singleton]
  exact ENNReal.sum_lt_top.2 fun _ _ ↦ ENNReal.coe_lt_top⟩

private lemma compProd_weightMeasure_apply {n : ℕ} (w : Fin n → ℝ≥0) (μ : Fin n → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] {E : Set (Fin n × Y)} (hE : MeasurableSet E) :
    (weightMeasure w ⊗ₘ familyKernel μ) E =
      ∑ i : Fin n, (w i : ℝ≥0∞) * μ i (Prod.mk i ⁻¹' E) := by
  have : IsMarkovKernel (familyKernel μ) := isMarkovKernel_familyKernel μ
  rw [Measure.compProd_apply hE, lintegral_weightMeasure]
  simp_rw [familyKernel_apply]

private lemma prod_weightMeasure_apply {n : ℕ} (w : Fin n → ℝ≥0) (ν : Measure Y)
    [IsProbabilityMeasure ν] {E : Set (Fin n × Y)} (hE : MeasurableSet E) :
    ((weightMeasure w).prod ν) E = ∑ i : Fin n, (w i : ℝ≥0∞) * ν (Prod.mk i ⁻¹' E) := by
  rw [Measure.prod_apply hE, lintegral_weightMeasure]

private lemma compProd_ac_prod_iff {n : ℕ} (w : Fin n → ℝ≥0) (μ : Fin n → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] (ν : Measure Y) [IsProbabilityMeasure ν] :
    (weightMeasure w ⊗ₘ familyKernel μ) ≪ (weightMeasure w).prod ν ↔
      ∀ i : Fin n, w i ≠ 0 → μ i ≪ ν := by
  refine ⟨fun hac i hwi ↦ Measure.AbsolutelyContinuous.mk fun B hB hνB ↦ ?_,
    fun hall ↦ Measure.AbsolutelyContinuous.mk fun E hE hprodE ↦ ?_⟩
  · have hE : MeasurableSet (({i} : Set (Fin n)) ×ˢ B) := (measurableSet_singleton i).prod hB
    have h0 : ((weightMeasure w).prod ν) (({i} : Set (Fin n)) ×ˢ B) = 0 := by
      rw [Measure.prod_prod, weightMeasure_singleton, hνB, mul_zero]
    have hc := hac h0
    rw [compProd_weightMeasure_apply w μ hE, Finset.sum_eq_single i] at hc
    · have hpre : Prod.mk i ⁻¹' (({i} : Set (Fin n)) ×ˢ B) = B := by ext y; simp
      rw [hpre] at hc
      exact (mul_eq_zero.1 hc).resolve_left (by exact_mod_cast hwi)
    · intro j _ hji
      have hpre : Prod.mk j ⁻¹' (({i} : Set (Fin n)) ×ˢ B) = ∅ := by ext y; simp [hji]
      simp [hpre]
    · simp
  · rw [prod_weightMeasure_apply w ν hE, Finset.sum_eq_zero_iff] at hprodE
    rw [compProd_weightMeasure_apply w μ hE]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_cases hwi : w i = 0
    · simp [hwi]
    · have hν0 : ν (Prod.mk i ⁻¹' E) = 0 :=
        (mul_eq_zero.1 (hprodE i (Finset.mem_univ i))).resolve_left (by exact_mod_cast hwi)
      simp [hall i hwi hν0]

private lemma measurable_rnDeriv_family {n : ℕ} (μ : Fin n → Measure Y) (ν : Measure Y) :
    Measurable (fun p : Fin n × Y ↦ (μ p.1).rnDeriv ν p.2) := by
  have h_eq : (fun p : Fin n × Y ↦ (μ p.1).rnDeriv ν p.2) =
      fun p : Fin n × Y ↦ ∑ i : Fin n,
        (({i} : Set (Fin n)).indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1) * (μ i).rnDeriv ν p.2 := by
    ext ⟨i, y⟩
    rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (by simp)]
    simp
  rw [h_eq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦
    ((measurable_const.indicator (measurableSet_singleton i)).comp measurable_fst).mul
      ((Measure.measurable_rnDeriv (μ i) ν).comp measurable_snd)

private lemma withDensity_rnDeriv_family_eq {n : ℕ} (w : Fin n → ℝ≥0) (μ : Fin n → Measure Y)
    [∀ i, IsProbabilityMeasure (μ i)] (ν : Measure Y) [IsProbabilityMeasure ν]
    (hall : ∀ i : Fin n, w i ≠ 0 → μ i ≪ ν) :
    ((weightMeasure w).prod ν).withDensity (fun p : Fin n × Y ↦ (μ p.1).rnDeriv ν p.2) =
      weightMeasure w ⊗ₘ familyKernel μ := by
  have hf_meas := measurable_rnDeriv_family μ ν
  ext E hE
  rw [withDensity_apply _ hE, ← lintegral_indicator hE, compProd_weightMeasure_apply w μ hE,
    lintegral_prod _ (hf_meas.indicator hE).aemeasurable, lintegral_weightMeasure]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hwi : w i = 0
  · simp [hwi]
  · congr 1
    have hind : (fun y : Y ↦ E.indicator (fun p : Fin n × Y ↦ (μ p.1).rnDeriv ν p.2) (i, y)) =
        (Prod.mk i ⁻¹' E).indicator ((μ i).rnDeriv ν) := by
      ext y; by_cases hy : (i, y) ∈ E <;> simp [hy]
    rw [hind, lintegral_indicator (measurable_prodMk_left hE),
      Measure.setLIntegral_rnDeriv' (hall i hwi) (measurable_prodMk_left hE)]

private lemma hellingerIntegral_weightMeasure_compProd {n : ℕ} (w : Fin n → ℝ≥0)
    (μ : Fin n → Measure Y) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure Y) [IsProbabilityMeasure ν] {α : ℝ} (hα : 1 < α) :
    hellingerIntegral α (weightMeasure w ⊗ₘ familyKernel μ) ((weightMeasure w).prod ν) =
      ∑ i : Fin n, (w i : ℝ≥0∞) * hellingerIntegral α (μ i) ν := by
  have hα₀ : 0 < α := zero_lt_one.trans hα
  by_cases hall : ∀ i : Fin n, w i ≠ 0 → μ i ≪ ν
  · have hf_meas := measurable_rnDeriv_family μ ν
    rw [← withDensity_rnDeriv_family_eq w μ ν hall,
      hellingerIntegral_withDensity hf_meas.aemeasurable hα₀,
      lintegral_prod _ (hf_meas.pow_const α).aemeasurable, lintegral_weightMeasure]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hwi : w i = 0
    · simp [hwi]
    · rw [hellingerIntegral_of_one_lt_of_ac hα (hall i hwi)]
  · rw [hellingerIntegral_of_one_lt_of_not_ac hα (mt (compProd_ac_prod_iff w μ ν).1 hall)]
    push Not at hall
    rcases hall with ⟨i₀, hwi₀, hnotac⟩
    symm
    rw [← top_le_iff]
    calc (∞ : ℝ≥0∞) = (w i₀ : ℝ≥0∞) * hellingerIntegral α (μ i₀) ν := by
          rw [hellingerIntegral_of_one_lt_of_not_ac hα hnotac,
            ENNReal.mul_top (by exact_mod_cast hwi₀)]
      _ ≤ ∑ i : Fin n, (w i : ℝ≥0∞) * hellingerIntegral α (μ i) ν :=
          Finset.single_le_sum (f := fun i : Fin n ↦ (w i : ℝ≥0∞) * hellingerIntegral α (μ i) ν)
            (fun _ _ ↦ zero_le) (Finset.mem_univ i₀)

private lemma klDiv_weightMeasure_compProd {n : ℕ} {w : Fin n → ℝ≥0}
    (hw : ∑ i : Fin n, w i = 1) (μ : Fin n → Measure Y) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    klDiv (weightMeasure w ⊗ₘ familyKernel μ) ((weightMeasure w).prod ν) =
      ∑ i : Fin n, (w i : ℝ≥0∞) * klDiv (μ i) ν := by
  have : IsProbabilityMeasure (weightMeasure w) := isProbabilityMeasure_weightMeasure hw
  have : IsMarkovKernel (familyKernel μ) := isMarkovKernel_familyKernel μ
  by_cases hall : ∀ i : Fin n, w i ≠ 0 → μ i ≪ ν
  · have hac : (weightMeasure w ⊗ₘ familyKernel μ) ≪ (weightMeasure w).prod ν :=
      (compProd_ac_prod_iff w μ ν).2 hall
    have hf_meas := measurable_rnDeriv_family μ ν
    have hrn : (weightMeasure w ⊗ₘ familyKernel μ).rnDeriv ((weightMeasure w).prod ν) =ᵐ[
        (weightMeasure w).prod ν] fun p : Fin n × Y ↦ (μ p.1).rnDeriv ν p.2 := by
      conv_lhs => rw [← withDensity_rnDeriv_family_eq w μ ν hall]
      exact Measure.rnDeriv_withDensity ((weightMeasure w).prod ν) hf_meas
    rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac]
    have hcongr : ∫⁻ p, ENNReal.ofReal
          (klFun ((weightMeasure w ⊗ₘ familyKernel μ).rnDeriv
            ((weightMeasure w).prod ν) p).toReal) ∂((weightMeasure w).prod ν) =
        ∫⁻ p, ENNReal.ofReal
          (klFun ((μ p.1).rnDeriv ν p.2).toReal) ∂((weightMeasure w).prod ν) := by
      refine lintegral_congr_ae ?_
      filter_upwards [hrn] with p hp using by rw [hp]
    have hkl_meas : Measurable (fun p : Fin n × Y ↦
        ENNReal.ofReal (klFun ((μ p.1).rnDeriv ν p.2).toReal)) := by
      have hm_kl : Measurable klFun := by fun_prop
      exact ENNReal.measurable_ofReal.comp (hm_kl.comp hf_meas.ennreal_toReal)
    rw [hcongr, lintegral_prod _ hkl_meas.aemeasurable, lintegral_weightMeasure]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hwi : w i = 0
    · simp [hwi]
    · rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac (hall i hwi)]
  · rw [klDiv_of_not_ac (mt (compProd_ac_prod_iff w μ ν).1 hall)]
    push Not at hall
    rcases hall with ⟨i₀, hwi₀, hnotac⟩
    symm
    rw [← top_le_iff]
    calc (∞ : ℝ≥0∞) = (w i₀ : ℝ≥0∞) * klDiv (μ i₀) ν := by
          rw [klDiv_of_not_ac hnotac, ENNReal.mul_top (by exact_mod_cast hwi₀)]
      _ ≤ ∑ i : Fin n, (w i : ℝ≥0∞) * klDiv (μ i) ν :=
          Finset.single_le_sum (f := fun i : Fin n ↦ (w i : ℝ≥0∞) * klDiv (μ i) ν)
            (fun _ _ ↦ zero_le) (Finset.mem_univ i₀)

private lemma exists_ac_probMeasure_hellingerIntegral_le {n : ℕ} {w : Fin n → ℝ≥0}
    (hw : ∑ i : Fin n, w i = 1) (μ : Fin n → Measure Y) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure Y) [IsProbabilityMeasure ν] {α : ℝ} (hα : 1 < α) :
    ∃ ν' : Measure Y, IsProbabilityMeasure ν' ∧ ν' ≪ weightedMeasureSum w μ ∧
      ∑ i : Fin n, (w i : ℝ≥0∞) * hellingerIntegral α (μ i) ν' ≤
        ∑ i : Fin n, (w i : ℝ≥0∞) * hellingerIntegral α (μ i) ν := by
  let M : Measure Y := weightedMeasureSum w μ
  have hM_eq : M = familyKernel μ ∘ₘ weightMeasure w :=
    (comp_familyKernel_weightMeasure w μ).symm
  have : IsProbabilityMeasure (weightMeasure w) := isProbabilityMeasure_weightMeasure hw
  have : IsMarkovKernel (familyKernel μ) := isMarkovKernel_familyKernel μ
  have hM_prob : IsProbabilityMeasure M := by rw [hM_eq]; infer_instance
  by_cases hall : ∀ i : Fin n, w i ≠ 0 → μ i ≪ ν
  · have hMν : M ≪ ν := Measure.AbsolutelyContinuous.mk fun B _ hνB ↦ by
      rw [show M B = weightedMeasureSum w μ B from rfl, weightedMeasureSum_def,
        finset_sum_measure_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hwi : w i = 0
      · simp [hwi]
      · simp [smul_apply, hall i hwi hνB]
    let S : Set Y := {y : Y | 0 < M.rnDeriv ν y}
    have hS_meas : MeasurableSet S :=
      measurableSet_lt measurable_const (Measure.measurable_rnDeriv M ν)
    have hMS_compl : M Sᶜ = 0 := by
      rw [← Measure.setLIntegral_rnDeriv' hMν hS_meas.compl]
      exact (setLIntegral_eq_zero_iff hS_meas.compl (Measure.measurable_rnDeriv M ν)).2
        (Filter.Eventually.of_forall fun y hy ↦ nonpos_iff_eq_zero.1 (not_lt.1 hy))
    have hMS : M S = 1 := by
      have h1 := measure_add_measure_compl hS_meas (μ := M)
      rw [hMS_compl, add_zero, measure_univ] at h1
      exact h1
    set c : ℝ≥0∞ := ν S
    have hc0 : c ≠ 0 := fun hc0 ↦ by
      have := hMν hc0
      rw [hMS] at this
      exact one_ne_zero this
    have hc_le1 : c ≤ 1 := (measure_mono (subset_univ S)).trans_eq measure_univ
    have hc_top : c ≠ ∞ := (lt_of_le_of_lt hc_le1 ENNReal.one_lt_top).ne
    let ν' : Measure Y := c⁻¹ • ν.restrict S
    have hν'_prob : IsProbabilityMeasure ν' := ⟨by
      change c⁻¹ * ν.restrict S univ = 1
      rw [Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hc0 hc_top]⟩
    have hν'_ac_M : ν' ≪ M := Measure.AbsolutelyContinuous.mk fun B hB hMB ↦ by
      have h0 : ∫⁻ y in B, M.rnDeriv ν y ∂ν = 0 := by
        rw [Measure.setLIntegral_rnDeriv' hMν hB, hMB]
      have hae0 : ∀ᵐ y ∂ν, y ∈ B → M.rnDeriv ν y = 0 :=
        (setLIntegral_eq_zero_iff hB (Measure.measurable_rnDeriv M ν)).1 h0
      have hnull : ν {y : Y | ¬(y ∈ B → M.rnDeriv ν y = 0)} = 0 := ae_iff.1 hae0
      have hsub : B ∩ S ⊆ {y : Y | ¬(y ∈ B → M.rnDeriv ν y = 0)} :=
        fun y hy h ↦ ne_of_gt hy.2 (h hy.1)
      have hνBS : ν (B ∩ S) = 0 := measure_mono_null hsub hnull
      change c⁻¹ * ν.restrict S B = 0
      rw [Measure.restrict_apply hB, hνBS, mul_zero]
    refine ⟨ν', hν'_prob, hν'_ac_M, Finset.sum_le_sum fun i _ ↦ ?_⟩
    by_cases hwi : w i = 0
    · simp [hwi]
    · gcongr
      have hμi_Sc : μ i Sᶜ = 0 := by
        have hle : (w i : ℝ≥0∞) * μ i Sᶜ ≤ M Sᶜ := by
          rw [show M Sᶜ = weightedMeasureSum w μ Sᶜ from rfl, weightedMeasureSum_def,
            finset_sum_measure_apply]
          exact Finset.single_le_sum (f := fun j : Fin n ↦ ((w j : ℝ≥0∞) • μ j) Sᶜ)
            (fun _ _ ↦ zero_le) (Finset.mem_univ i)
        rw [hMS_compl, nonpos_iff_eq_zero, mul_eq_zero] at hle
        exact hle.resolve_left (by exact_mod_cast hwi)
      have hν'_wd : ν' = ν.withDensity (S.indicator fun _ ↦ c⁻¹) := by
        rw [withDensity_indicator hS_meas, withDensity_const]
      have hν'_ν : ν' ≪ ν := by rw [hν'_wd]; exact withDensity_absolutelyContinuous _ _
      have hrn_ν' : ν'.rnDeriv ν =ᵐ[ν] S.indicator fun _ ↦ c⁻¹ := by
        conv_lhs => rw [hν'_wd]
        exact Measure.rnDeriv_withDensity ν (measurable_const.indicator hS_meas)
      have hμi_rn_Sc : ∀ᵐ y ∂ν, y ∈ Sᶜ → (μ i).rnDeriv ν y = 0 := by
        have h0 : ∫⁻ y in Sᶜ, (μ i).rnDeriv ν y ∂ν = 0 := by
          rw [Measure.setLIntegral_rnDeriv' (hall i hwi) hS_meas.compl, hμi_Sc]
        exact (setLIntegral_eq_zero_iff hS_meas.compl (Measure.measurable_rnDeriv (μ i) ν)).1 h0
      rw [hellingerIntegral_eq_lintegral_rnDeriv_mul_of_pos (hall i hwi) hν'_ν
          (zero_lt_one.trans hα) hα.ne',
        hellingerIntegral_of_one_lt_of_ac hα (hall i hwi)]
      refine lintegral_mono_ae ?_
      filter_upwards [hrn_ν', hμi_rn_Sc] with y hy hSc
      by_cases hyS : y ∈ S
      · rw [hy, indicator_of_mem hyS]
        have hpow_le : (c⁻¹) ^ (1 - α) ≤ 1 := by
          rw [ENNReal.inv_rpow, ← ENNReal.rpow_neg, show -(1 - α) = α - 1 by ring]
          exact (ENNReal.rpow_le_rpow hc_le1 (sub_nonneg.2 hα.le)).trans_eq (ENNReal.one_rpow _)
        calc (μ i).rnDeriv ν y ^ α * (c⁻¹) ^ (1 - α)
            ≤ (μ i).rnDeriv ν y ^ α * 1 := by gcongr
          _ = (μ i).rnDeriv ν y ^ α := mul_one _
      · rw [hSc hyS, ENNReal.zero_rpow_of_pos (zero_lt_one.trans hα), zero_mul]
  · refine ⟨M, hM_prob, Measure.AbsolutelyContinuous.rfl, ?_⟩
    push Not at hall
    rcases hall with ⟨i₀, hwi₀, hnotac⟩
    have htop : ∑ i : Fin n, (w i : ℝ≥0∞) * hellingerIntegral α (μ i) ν = ∞ := by
      rw [← top_le_iff]
      calc (∞ : ℝ≥0∞) = (w i₀ : ℝ≥0∞) * hellingerIntegral α (μ i₀) ν := by
            rw [hellingerIntegral_of_one_lt_of_not_ac hα hnotac,
              ENNReal.mul_top (by exact_mod_cast hwi₀)]
        _ ≤ ∑ i : Fin n, (w i : ℝ≥0∞) * hellingerIntegral α (μ i) ν :=
            Finset.single_le_sum (f := fun i : Fin n ↦ (w i : ℝ≥0∞) * hellingerIntegral α (μ i) ν)
              (fun _ _ ↦ zero_le) (Finset.mem_univ i₀)
    rw [htop]
    exact le_top

private lemma ereal_mul_le_mul_of_nonneg_left {a b : EReal} {c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) :
    (c : EReal) * a ≤ (c : EReal) * b := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · induction a with
    | bot => rw [EReal.coe_mul_bot_of_pos hc_pos]; exact bot_le
    | coe x =>
      induction b with
      | bot => exact absurd hab (not_le_of_gt (EReal.bot_lt_coe x))
      | coe y =>
        rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_le_coe_iff]
        exact mul_le_mul_of_nonneg_left (EReal.coe_le_coe_iff.1 hab) hc
      | top => rw [EReal.coe_mul_top_of_pos hc_pos]; exact le_top
    | top =>
      have hb : b = ⊤ := top_le_iff.1 hab
      rw [hb]

/-- **Sibson's information radius is a special case of positive-order Sibson $\alpha$-mutual
information**: for any probability weight vector $w : \mathrm{Fin}\,n \to \mathbb{R}_{\ge 0}$
satisfying $\sum_i w_i = 1$, family of probability measures $(\mu_1, \ldots, \mu_n)$ on $Y$, and
order $\alpha \ge 1$,
$$\mathrm{sibsonInfoRadius}\,\alpha\,w\,\mu =
  I_\alpha(\mathrm{weightMeasure}\,w \otimes \mathrm{familyKernel}\,\mu).$$ -/
theorem sibsonInfoRadius_eq_posSibsonMI {n : ℕ} {w : Fin n → ℝ≥0}
    (hw : ∑ i : Fin n, w i = 1) (μ : Fin n → Measure Y) [∀ i, IsProbabilityMeasure (μ i)]
    {α : ℝ} (hα : 1 ≤ α) :
    sibsonInfoRadius α w μ =
      posSibsonMI (ENNReal.ofReal α) (weightMeasure w ⊗ₘ familyKernel μ) := by
  have : IsProbabilityMeasure (weightMeasure w) := isProbabilityMeasure_weightMeasure hw
  have : IsMarkovKernel (familyKernel μ) := isMarkovKernel_familyKernel μ
  have hW : ∑ i : Fin n, (w i : ℝ≥0∞) = 1 := by exact_mod_cast hw
  rcases eq_or_lt_of_le hα with rfl | hgt
  · rw [sibsonInfoRadius_one, hW, inv_one, ENNReal.ofReal_one, posSibsonMI_compProd,
      sibsonMutualInfo_one_eq_klDiv]
    let M : Measure Y := weightedMeasureSum w μ
    have hM_eq : familyKernel μ ∘ₘ weightMeasure w = M := comp_familyKernel_weightMeasure w μ
    have hM_prob : IsProbabilityMeasure M := by rw [← hM_eq]; infer_instance
    rw [hM_eq]
    refine le_antisymm ?_ ?_
    · have hmem : (1 : ℝ≥0∞) * ∑ i : Fin n, (w i : ℝ≥0∞) * klDiv (μ i) M ∈
          (fun ν : Measure Y ↦ (1 : ℝ≥0∞) * ∑ i : Fin n, (w i : ℝ≥0∞) * klDiv (μ i) ν) ''
            {ν : Measure Y | IsProbabilityMeasure ν ∧ ν ≪ M} :=
        ⟨M, ⟨hM_prob, Measure.AbsolutelyContinuous.rfl⟩, rfl⟩
      refine (sInf_le hmem).trans_eq ?_
      rw [one_mul, ← klDiv_weightMeasure_compProd hw μ M]
    · refine le_sInf ?_
      rintro _ ⟨ν, ⟨hν, _⟩, rfl⟩
      have : IsProbabilityMeasure ν := hν
      dsimp only
      rw [one_mul, ← klDiv_weightMeasure_compProd hw μ ν,
        klDiv_compProd_prod_eq_add (weightMeasure w) (familyKernel μ) ν, hM_eq]
      exact le_add_self
  · have hα₀ : 0 < α := zero_lt_one.trans hgt
    have hα_ne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα₀).ne'
    have hα_ne1 : ENNReal.ofReal α ≠ 1 := by
      intro h1
      have := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_ofReal hα₀.le, ENNReal.toReal_one] at this
      exact hgt.ne' this
    have hα_netop : ENNReal.ofReal α ≠ ∞ := ENNReal.ofReal_ne_top
    rw [sibsonInfoRadius_def, ite_eq_right hgt.ne', hW, inv_one, posSibsonMI_def,
      Measure.fst_compProd]
    have hexp_eq : ∀ (i : Fin n) (ν : Measure Y) [IsProbabilityMeasure ν],
        EReal.exp (((α - 1 : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal α) (μ i) ν : EReal)) =
          hellingerIntegral α (μ i) ν := fun i ν _ ↦ by
      have h := InformationTheory.exp_mul_renyiDiv (μ := μ i) (ν := ν) hα_ne0 hα_ne1 hα_netop
      rwa [ENNReal.toReal_ofReal hα₀.le] at h
    set f_rad : Measure Y → ℝ≥0∞ := fun ν ↦
      ((((α - 1)⁻¹ : ℝ) : EReal) *
        ENNReal.log (1 * ∑ i : Fin n, (w i : ℝ≥0∞) *
          EReal.exp (((α - 1 : ℝ) : EReal) *
            (renyiDiv (ENNReal.ofReal α) (μ i) ν : EReal)))).toENNReal
    set f_mi : Measure Y → ℝ≥0∞ := fun ν ↦
      renyiDiv (ENNReal.ofReal α) (weightMeasure w ⊗ₘ familyKernel μ) ((weightMeasure w).prod ν)
    refine le_antisymm ?_ ?_
    · refine le_sInf ?_
      rintro _ ⟨ν, hν, rfl⟩
      have : IsProbabilityMeasure ν := hν
      obtain ⟨ν', hν'_prob, hν'_ac, hle⟩ :=
        exists_ac_probMeasure_hellingerIntegral_le hw μ ν hgt
      have : IsProbabilityMeasure ν' := hν'_prob
      have hmem : f_rad ν' ∈ f_rad ''
          {ν₀ : Measure Y | IsProbabilityMeasure ν₀ ∧ ν₀ ≪ weightedMeasureSum w μ} :=
        ⟨ν', ⟨hν'_prob, hν'_ac⟩, rfl⟩
      refine (sInf_le hmem).trans ?_
      dsimp only [f_rad, f_mi]
      simp_rw [one_mul, hexp_eq]
      rw [renyiDiv_ofReal hα₀ hgt.ne', hellingerIntegral_weightMeasure_compProd w μ ν hgt]
      exact EReal.toENNReal_le_toENNReal
        (ereal_mul_le_mul_of_nonneg_left (ENNReal.log_monotone hle)
          (inv_nonneg.2 (sub_nonneg.2 hgt.le)))
    · refine le_sInf ?_
      rintro _ ⟨ν, ⟨hν, _⟩, rfl⟩
      have : IsProbabilityMeasure ν := hν
      have hmem : f_mi ν ∈ f_mi '' {ν₀ : Measure Y | IsProbabilityMeasure ν₀} := ⟨ν, hν, rfl⟩
      refine (sInf_le hmem).trans_eq ?_
      dsimp only [f_rad, f_mi]
      simp_rw [one_mul, hexp_eq]
      rw [renyiDiv_ofReal hα₀ hgt.ne', hellingerIntegral_weightMeasure_compProd w μ ν hgt]

/-- Normalized positive weights $w_i \ge 0$ with $\sum_i w_i > 0$ also express
`sibsonInfoRadius α w μ` as `posSibsonMI` under the normalized weight distribution
$w_i / \sum_j w_j$. -/
theorem sibsonInfoRadius_eq_posSibsonMI_normalized {n : ℕ} {w : Fin n → ℝ≥0}
    (hw : 0 < ∑ i : Fin n, w i) (μ : Fin n → Measure Y) [∀ i, IsProbabilityMeasure (μ i)]
    {α : ℝ} (hα : 1 ≤ α) :
    sibsonInfoRadius α w μ =
      posSibsonMI (ENNReal.ofReal α)
        (weightMeasure (fun i ↦ w i / ∑ j : Fin n, w j) ⊗ₘ familyKernel μ) := by
  let S : ℝ≥0 := ∑ j : Fin n, w j
  let w' : Fin n → ℝ≥0 := fun i ↦ w i / S
  have hw'_sum : ∑ i : Fin n, w' i = 1 := by
    simp only [w', div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hw.ne'
  rw [← sibsonInfoRadius_eq_posSibsonMI hw'_sum μ hα, sibsonInfoRadius_def, sibsonInfoRadius_def]
  have hW' : ∑ i : Fin n, (w' i : ℝ≥0∞) = 1 := by exact_mod_cast hw'_sum
  have hS_top : (S : ℝ≥0∞) ≠ ∞ := ENNReal.coe_ne_top
  have hw'_coe : ∀ i : Fin n, (w' i : ℝ≥0∞) = (S : ℝ≥0∞)⁻¹ * (w i : ℝ≥0∞) := fun i ↦ by
    change ((w i / S : ℝ≥0) : ℝ≥0∞) = _
    rw [ENNReal.coe_div hw.ne', ENNReal.div_eq_inv_mul]
  have hac_iff : ∀ ν : Measure Y,
      ν ≪ weightedMeasureSum w μ ↔ ν ≪ weightedMeasureSum w' μ := fun ν ↦ by
    have hsmul : weightedMeasureSum w' μ = (S : ℝ≥0∞)⁻¹ • weightedMeasureSum w μ := by
      ext B _
      rw [weightedMeasureSum_def, weightedMeasureSum_def, smul_apply,
        finset_sum_measure_apply, finset_sum_measure_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hw'_coe i, mul_assoc]
    rw [hsmul]
    refine ⟨fun h ↦ Measure.AbsolutelyContinuous.mk fun B _ h0 ↦ h ?_,
      fun h ↦ Measure.AbsolutelyContinuous.mk fun B _ h0 ↦ h ?_⟩
    · exact (mul_eq_zero.1 h0).resolve_left (ENNReal.inv_ne_zero.2 hS_top)
    · change (S : ℝ≥0∞)⁻¹ * weightedMeasureSum w μ B = 0
      rw [h0, mul_zero]
  have hW_eq : ∑ i : Fin n, (w i : ℝ≥0∞) = (S : ℝ≥0∞) := by simp [S]
  have hsum_eq : ∀ f : Fin n → ℝ≥0∞,
      (∑ i : Fin n, (w i : ℝ≥0∞))⁻¹ * ∑ i : Fin n, (w i : ℝ≥0∞) * f i =
        (∑ i : Fin n, (w' i : ℝ≥0∞))⁻¹ * ∑ i : Fin n, (w' i : ℝ≥0∞) * f i := fun f ↦ by
    rw [hW_eq, hW', inv_one, one_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hw'_coe i, mul_assoc]
  dsimp only
  split_ifs with h1
  · refine congrArg sInf (Set.ext fun z ↦ ?_)
    simp only [mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨ν, ⟨h1, h2⟩, hz⟩ ↦ ⟨ν, ⟨h1, (hac_iff ν).1 h2⟩, by rwa [← hsum_eq]⟩,
      fun ⟨ν, ⟨h1, h2⟩, hz⟩ ↦ ⟨ν, ⟨h1, (hac_iff ν).2 h2⟩, by rwa [hsum_eq]⟩⟩
  · refine congrArg sInf (Set.ext fun z ↦ ?_)
    simp only [mem_image, Set.mem_ofPred_eq]
    refine ⟨fun ⟨ν, ⟨h1, h2⟩, hz⟩ ↦ ⟨ν, ⟨h1, (hac_iff ν).1 h2⟩, by rwa [← hsum_eq]⟩,
      fun ⟨ν, ⟨h1, h2⟩, hz⟩ ↦ ⟨ν, ⟨h1, (hac_iff ν).2 h2⟩, by rwa [hsum_eq]⟩⟩

/-- For $\alpha > 1$ and normalized weights $\sum_i w_i = 1$, coercing `sibsonInfoRadius α w μ`
to `EReal` agrees with `sibsonInfoRadiusRaw α w μ`. -/
theorem coe_sibsonInfoRadius_eq_sibsonInfoRadiusRaw {n : ℕ} {w : Fin n → ℝ≥0}
    (hw : ∑ i : Fin n, w i = 1) (μ : Fin n → Measure Y) [∀ i, IsProbabilityMeasure (μ i)]
    {α : ℝ} (hα : 1 < α) :
    (sibsonInfoRadius α w μ : EReal) = sibsonInfoRadiusRaw α w μ := by
  have hW : ∑ i : Fin n, (w i : ℝ≥0∞) = 1 := by exact_mod_cast hw
  have hα₀ : 0 < α := zero_lt_one.trans hα
  have hα_ne0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα₀).ne'
  have hα_ne1 : ENNReal.ofReal α ≠ 1 := by
    intro h1
    have := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal hα₀.le, ENNReal.toReal_one] at this
    exact hα.ne' this
  rw [sibsonInfoRadius_def, ite_eq_right hα.ne', sibsonInfoRadiusRaw_def, hW, inv_one]
  set A : Set (Measure Y) := {ν : Measure Y | IsProbabilityMeasure ν ∧ ν ≪ weightedMeasureSum w μ}
  set g : Measure Y → EReal := fun ν ↦
    (((α - 1)⁻¹ : ℝ) : EReal) *
      ENNReal.log (∑ i : Fin n, (w i : ℝ≥0∞) *
        EReal.exp (((α - 1 : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal α) (μ i) ν : EReal)))
  have hg_nn : ∀ ν ∈ A, 0 ≤ g ν := by
    rintro ν ⟨hν, _⟩
    have : IsProbabilityMeasure ν := hν
    have hsum_ge1 : (1 : ℝ≥0∞) ≤ ∑ i : Fin n, (w i : ℝ≥0∞) *
        EReal.exp (((α - 1 : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal α) (μ i) ν : EReal)) := by
      rw [← hW]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hexp := InformationTheory.exp_mul_renyiDiv (μ := μ i) (ν := ν) hα_ne0 hα_ne1
        ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hα₀.le] at hexp
      rw [hexp]
      have h1le : 1 ≤ hellingerIntegral α (μ i) ν := one_le_hellingerIntegral hα
      calc (w i : ℝ≥0∞) = (w i : ℝ≥0∞) * 1 := (mul_one _).symm
        _ ≤ (w i : ℝ≥0∞) * hellingerIntegral α (μ i) ν := by gcongr
    exact EReal.mul_nonneg (EReal.coe_nonneg.2 (inv_nonneg.2 (sub_nonneg.2 hα.le)))
      (ENNReal.zero_le_log_iff.2 hsum_ge1)
  have heq : (fun ν : Measure Y ↦
      ((((α - 1)⁻¹ : ℝ) : EReal) *
        ENNReal.log (1 * ∑ i : Fin n, (w i : ℝ≥0∞) *
          EReal.exp (((α - 1 : ℝ) : EReal) *
            (renyiDiv (ENNReal.ofReal α) (μ i) ν : EReal)))).toENNReal) =
      fun ν ↦ (g ν).toENNReal := by
    ext ν; simp [g]
  rw [heq]
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨ν, hνA, rfl⟩
    calc ((sInf ((fun ν' ↦ (g ν').toENNReal) '' A) : ℝ≥0∞) : EReal)
        ≤ ((g ν).toENNReal : EReal) :=
          EReal.coe_ennreal_le_coe_ennreal_iff.2 (sInf_le ⟨ν, hνA, rfl⟩)
      _ = g ν := EReal.coe_toENNReal (hg_nn ν hνA)
  · have hsInf_nn : 0 ≤ sInf (g '' A) := le_sInf fun _ ⟨ν, hνA, hz⟩ ↦ hz ▸ hg_nn ν hνA
    rw [← EReal.coe_toENNReal hsInf_nn, EReal.coe_ennreal_le_coe_ennreal_iff]
    refine le_sInf ?_
    rintro _ ⟨ν, hνA, rfl⟩
    exact EReal.toENNReal_le_toENNReal (sInf_le ⟨ν, hνA, rfl⟩)

/-- At order $\alpha = 1$, positive-order Sibson mutual information of $\mu \otimes \kappa$
equals Shannon mutual information
$D_{\mathrm{KL}}(\mu \otimes \kappa \Vert \mu \times (\kappa \circ \mu))$. -/
theorem posSibsonMI_one_compProd_eq_klDiv (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ] :
    posSibsonMI 1 (μ ⊗ₘ κ) = klDiv (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) := by
  rw [posSibsonMI_compProd, sibsonMutualInfo_one_eq_klDiv]

/-- Right continuity $\lim_{\alpha \downarrow 1} I_\alpha(\mu \otimes \kappa) =
I_1(\mu \otimes \kappa)$ whenever
$D_\beta(\mu \otimes \kappa \Vert \mu \times (\kappa \circ \mu)) < \infty$ for some $\beta > 1$
(or when $I_1(\mu \otimes \kappa) = \infty$). -/
theorem tendsto_posSibsonMI_nhdsGT_one (μ : Measure X) [IsProbabilityMeasure μ]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (h : klDiv (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) = ∞ ∨
      ∃ β : ℝ, 1 < β ∧
        renyiDiv (ENNReal.ofReal β) (μ ⊗ₘ κ) (μ.prod (κ ∘ₘ μ)) < ∞) :
    Tendsto (fun α : ℝ ↦ posSibsonMI (ENNReal.ofReal α) (μ ⊗ₘ κ))
      (𝓝[>] 1) (𝓝 (posSibsonMI 1 (μ ⊗ₘ κ))) := by
  simp_rw [posSibsonMI_compProd]
  have hupper := tendsto_renyiDiv_ofReal_nhdsGT_one_of_klDiv_top_or_lt_top h
  rw [← sibsonMutualInfo_one_eq_klDiv] at hupper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with α (hα : 1 < α)
    exact sibsonMutualInfo_mono μ κ (by simpa using hα.le)
  · filter_upwards [self_mem_nhdsWithin] with α _
    exact sibsonMutualInfo_le_renyiDiv_prod_comp (ENNReal.ofReal α) μ κ

end InfoRadiusAndPositiveSibson

/-! ### Discrete Maximal Leakage closed-form and $\alpha \to \infty$ limit -/

section MaximalLeakageFinite

private noncomputable def condKernelFinite {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (PXY : Measure (X × Y)) : Kernel X Y :=
  have : Countable X := Finite.to_countable
  Kernel.ofFunOfCountable fun x : X ↦
    if PXY.fst {x} = 0 then PXY.snd
    else (PXY.fst {x})⁻¹ • Measure.sum fun y : Y ↦ PXY {(x, y)} • Measure.dirac y

private lemma condKernelFinite_apply {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [MeasurableSpace Y] (PXY : Measure (X × Y)) (x : X) :
    condKernelFinite PXY x =
      if PXY.fst {x} = 0 then PXY.snd
      else (PXY.fst {x})⁻¹ • Measure.sum fun y : Y ↦ PXY {(x, y)} • Measure.dirac y :=
  (rfl)

private lemma sum_singleton_snd_eq_fst {X Y : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (PXY : Measure (X × Y)) (x : X) :
    ∑ y : Y, PXY {(x, y)} = PXY.fst {x} := by
  rw [Measure.fst_apply (measurableSet_singleton x)]
  have hpre : Prod.fst ⁻¹' ({x} : Set X) =
      (Finset.univ.map ⟨fun y : Y ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).2⟩ : Set (X × Y)) := by
    ext ⟨x', y'⟩
    simp only [mem_preimage, mem_singleton_iff, Finset.coe_map, mem_image, Finset.mem_coe,
      Finset.mem_univ, true_and, Prod.ext_iff]
    exact ⟨fun h ↦ ⟨y', h.symm, rfl⟩, fun ⟨_, hx, _⟩ ↦ hx.symm⟩
  rw [hpre, ← sum_measure_singleton, Finset.sum_map]
  rfl

private lemma isMarkovKernel_condKernelFinite {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] :
    IsMarkovKernel (condKernelFinite PXY) := by
  cases nonempty_fintype Y
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [condKernelFinite_apply]
  split_ifs with hx0
  · exact measure_univ
  · change (PXY.fst {x})⁻¹ *
        (Measure.sum fun y : Y ↦ PXY {(x, y)} • Measure.dirac y) univ = 1
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    have hsum : ∑ y : Y, (PXY {(x, y)} • Measure.dirac y) univ = PXY.fst {x} := by
      simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ,
        Pi.one_apply, smul_eq_mul, mul_one]
      exact sum_singleton_snd_eq_fst PXY x
    rw [hsum, ENNReal.inv_mul_cancel hx0 (measure_ne_top PXY.fst _)]

private lemma compProd_fst_condKernelFinite {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] :
    PXY.fst ⊗ₘ condKernelFinite PXY = PXY := by
  cases nonempty_fintype X
  cases nonempty_fintype Y
  have : IsMarkovKernel (condKernelFinite PXY) := isMarkovKernel_condKernelFinite PXY
  ext s _
  classical
  rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  refine Finset.sum_congr rfl fun ⟨x, y⟩ _ ↦ ?_
  rw [Measure.compProd_apply (measurableSet_singleton (x, y)), lintegral_fintype,
    Finset.sum_eq_single x]
  · have hpre : Prod.mk x ⁻¹' ({(x, y)} : Set (X × Y)) = {y} := by ext y'; simp
    rw [hpre, condKernelFinite_apply]
    split_ifs with hx0
    · have hxy0 : PXY {(x, y)} = 0 :=
        le_antisymm
          ((measure_mono
            (show ({(x, y)} : Set (X × Y)) ⊆ Prod.fst ⁻¹' {x} by simp)).trans_eq
            (by rw [← Measure.fst_apply (measurableSet_singleton x), hx0])) zero_le
      simp [hx0, hxy0]
    · rw [smul_apply, Measure.sum_apply _ (measurableSet_singleton y), tsum_fintype,
        Finset.sum_eq_single y (fun y' _ hy' ↦ by
          rw [smul_apply, Measure.dirac_apply' y' (measurableSet_singleton y),
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hy'), smul_zero]) (by simp)]
      simp only [smul_apply, Measure.dirac_apply' y (measurableSet_singleton y),
        indicator_of_mem (mem_singleton y), Pi.one_apply, smul_eq_mul, mul_one]
      rw [mul_comm, ← mul_assoc,
        ENNReal.mul_inv_cancel hx0 (measure_ne_top PXY.fst _), one_mul]
  · intro x' _ hx'
    have hpre : Prod.mk x' ⁻¹' ({(x, y)} : Set (X × Y)) = ∅ := by ext y'; simp [hx']
    simp [hpre]
  · simp

/-- **Discrete closed-form expression for Maximal Leakage**: on finite measurable singleton spaces
$X$ and $Y$, for any joint probability measure $P_{XY}$,
$$\mathcal{L}(X \to Y) = I_\infty(P_{XY}) =
  \log \sum_{y \in Y} \sup_{x : P_X(\{x\}) > 0} \frac{P_{XY}(\{(x, y)\})}{P_X(\{x\})}.$$ -/
theorem maximalLeakage_eq_fintype {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] :
    maximalLeakage PXY =
      (ENNReal.log (∑ y : Y,
        ⨆ x : {x : X // 0 < PXY.fst {x}}, PXY {(x.1, y)} / PXY.fst {x.1})).toENNReal := by
  cases nonempty_fintype X
  let PX := PXY.fst
  have hne_pos : Nonempty {x : X // 0 < PX {x}} := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h1 : PX univ = 0 := by
      rw [← Finset.coe_univ, ← sum_measure_singleton]
      exact Finset.sum_eq_zero fun x _ ↦
        nonpos_iff_eq_zero.1 (not_lt.1 fun hx ↦ hemp.false ⟨x, hx⟩)
    rw [measure_univ] at h1
    exact one_ne_zero h1
  rcases hne_pos with ⟨⟨x₀, hx₀⟩⟩
  let M : Y → ℝ≥0∞ := fun y ↦ ⨆ x : {x : X // 0 < PX {x}}, PXY {(x.1, y)} / PX {x.1}
  let S : ℝ≥0∞ := ∑ y : Y, M y
  have hM_le1 : ∀ y : Y, M y ≤ 1 := fun y ↦ iSup_le fun ⟨x, _⟩ ↦ by
    have hle : PXY {(x, y)} ≤ PX {x} :=
      (measure_mono (show ({(x, y)} : Set (X × Y)) ⊆ Prod.fst ⁻¹' {x} by simp)).trans_eq
        (Measure.fst_apply (measurableSet_singleton x)).symm
    exact ENNReal.div_le_of_le_mul (by simpa using hle)
  have hS_top : S ≠ ∞ :=
    (lt_of_le_of_lt (Finset.sum_le_sum fun y _ ↦ hM_le1 y) (by simp)).ne
  have h1_le_S : 1 ≤ S := by
    have hsum_x0 : ∑ y : Y, PXY {(x₀, y)} = PX {x₀} := sum_singleton_snd_eq_fst PXY x₀
    calc (1 : ℝ≥0∞) = PX {x₀} / PX {x₀} :=
          (ENNReal.div_self hx₀.ne' (measure_ne_top PX _)).symm
      _ = ∑ y : Y, PXY {(x₀, y)} / PX {x₀} := by
          rw [← hsum_x0, ENNReal.div_eq_inv_mul, Finset.mul_sum]
          simp_rw [ENNReal.div_eq_inv_mul]
      _ ≤ ∑ y : Y, M y := Finset.sum_le_sum fun y _ ↦
          le_iSup (fun x : {x : X // 0 < PX {x}} ↦ PXY {(x.1, y)} / PX {x.1}) ⟨x₀, hx₀⟩
  have hS0 : S ≠ 0 := (zero_lt_one.trans_le h1_le_S).ne'
  rw [maximalLeakage_def, posSibsonMI_def]
  refine le_antisymm ?_ ?_
  · let Qstar : Measure Y := S⁻¹ • Measure.sum fun y : Y ↦ M y • Measure.dirac y
    have hQstar_apply : ∀ y : Y, Qstar {y} = S⁻¹ * M y := fun y ↦ by
      rw [smul_apply, Measure.sum_apply _ (measurableSet_singleton y), tsum_fintype,
        Finset.sum_eq_single y (fun y' _ hy' ↦ by
          rw [smul_apply, Measure.dirac_apply' y' (measurableSet_singleton y),
            Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hy'), smul_zero]) (by simp)]
      simp [smul_apply, Measure.dirac_apply' y (measurableSet_singleton y)]
    have hQstar_prob : IsProbabilityMeasure Qstar := ⟨by
      rw [← Finset.coe_univ, ← sum_measure_singleton]
      simp_rw [hQstar_apply]
      rw [← Finset.mul_sum, ENNReal.inv_mul_cancel hS0 hS_top]⟩
    have hmem : renyiDiv ∞ PXY (PX.prod Qstar) ∈
        (fun QY : Measure Y ↦ renyiDiv ∞ PXY (PX.prod QY)) ''
          {QY : Measure Y | IsProbabilityMeasure QY} := ⟨Qstar, hQstar_prob, rfl⟩
    refine (sInf_le hmem).trans ?_
    rw [renyiDiv_top]
    set c : ℝ≥0∞ := (ENNReal.log S).toENNReal
    have hc_top : c ≠ ∞ := by
      have hlog_lt : ENNReal.log S < ⊤ :=
        (ENNReal.log_strictMono (lt_top_iff_ne_top.2 hS_top)).trans_eq ENNReal.log_top
      intro hctop
      exact hlog_lt.ne (EReal.toENNReal_eq_top_iff.1 hctop)
    rw [maxDiv_le_iff hc_top]
    have hexp_c : EReal.exp (c : EReal) = S := by
      rw [EReal.coe_toENNReal (ENNReal.zero_le_log_iff.2 h1_le_S), ENNReal.exp_log]
    rw [hexp_c]
    intro s
    classical
    rw [← (Set.toFinite s).coe_toFinset, ← sum_measure_singleton, smul_apply,
      ← sum_measure_singleton, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun ⟨x, y⟩ _ ↦ ?_
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, hQstar_apply,
      Set.singleton_prod_singleton]
    by_cases hx : 0 < PX {x}
    · have hleM : PXY {(x, y)} / PX {x} ≤ M y :=
        le_iSup (fun x' : {x' : X // 0 < PX {x'}} ↦ PXY {(x'.1, y)} / PX {x'.1}) ⟨x, hx⟩
      have hmul : PXY {(x, y)} ≤ M y * PX {x} :=
        (ENNReal.div_le_iff_le_mul (Or.inl hx.ne') (Or.inl (measure_ne_top PX _))).1 hleM
      calc PXY {(x, y)} ≤ M y * PX {x} := hmul
        _ = S * (PX {x} * (S⁻¹ * M y)) := by
            rw [← mul_assoc, mul_comm S (PX {x}), mul_assoc, ← mul_assoc S S⁻¹,
              ENNReal.mul_inv_cancel hS0 hS_top, one_mul, mul_comm]
    · have hx0 : PX {x} = 0 := nonpos_iff_eq_zero.1 (not_lt.1 hx)
      have hxy0 : PXY {(x, y)} = 0 :=
        le_antisymm
          ((measure_mono
            (show ({(x, y)} : Set (X × Y)) ⊆ Prod.fst ⁻¹' {x} by simp)).trans_eq
            (by rw [← Measure.fst_apply (measurableSet_singleton x), hx0])) zero_le
      simp [hxy0]
  · refine le_sInf ?_
    rintro _ ⟨QY, hQY, rfl⟩
    have : IsProbabilityMeasure QY := hQY
    dsimp only
    rw [renyiDiv_top]
    by_cases htop : maxDiv PXY (PX.prod QY) = ∞
    · rw [htop]; exact le_top
    · have hle := (maxDiv_le_iff htop).1 le_rfl
      set k : ℝ≥0∞ := EReal.exp (maxDiv PXY (PX.prod QY) : EReal)
      have hM_le : ∀ y : Y, M y ≤ k * QY {y} := fun y ↦ iSup_le fun ⟨x, hx⟩ ↦ by
        have hsing := hle ({(x, y)} : Set (X × Y))
        rw [smul_apply, ← Set.singleton_prod_singleton, Measure.prod_prod,
          smul_eq_mul, Set.singleton_prod_singleton] at hsing
        rw [ENNReal.div_le_iff_le_mul (Or.inl hx.ne') (Or.inl (measure_ne_top PX _))]
        calc PXY {(x, y)} ≤ k * (PX {x} * QY {y}) := hsing
          _ = k * QY {y} * PX {x} := by ring
      have hS_le : S ≤ k := by
        calc S = ∑ y : Y, M y := rfl
          _ ≤ ∑ y : Y, k * QY {y} := Finset.sum_le_sum fun y _ ↦ hM_le y
          _ = k * ∑ y : Y, QY {y} := (Finset.mul_sum _ _ _).symm
          _ = k := by rw [sum_measure_singleton, Finset.coe_univ, measure_univ, mul_one]
      have hlog := ENNReal.log_monotone hS_le
      rw [EReal.log_exp] at hlog
      exact (EReal.toENNReal_le_toENNReal hlog).trans_eq EReal.toENNReal_coe

/-- **Expectation-over-$P_Y$ representation of Maximal Leakage**: on finite measurable singleton
spaces $X$ and $Y$,
$$\mathcal{L}(X \to Y) =
  \log \mathbb{E}_{P_Y}\left[\sup_{x : P_X(\{x\}) > 0}
    \frac{P_{XY}(\{(x, Y)\})}{P_X(\{x\}) P_Y(\{Y\})}\right].$$ -/
theorem maximalLeakage_eq_lintegral_finite {X Y : Type*} [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] :
    maximalLeakage PXY =
      (ENNReal.log (∫⁻ y,
        (⨆ x : {x : X // 0 < PXY.fst {x}},
          PXY {(x.1, y)} / (PXY.fst {x.1} * PXY.snd {y})) ∂PXY.snd)).toENNReal := by
  cases nonempty_fintype Y
  rw [maximalLeakage_eq_fintype, lintegral_fintype]
  congr 2
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy0 : PXY.snd {y} = 0
  · have hxy0 : ∀ x : X, PXY {(x, y)} = 0 := fun x ↦
      le_antisymm
        ((measure_mono
          (show ({(x, y)} : Set (X × Y)) ⊆ Prod.snd ⁻¹' {y} by simp)).trans_eq
          (by rw [← Measure.snd_apply (measurableSet_singleton y), hy0])) zero_le
    simp [hy0, hxy0]
  · have hy_top : PXY.snd {y} ≠ ∞ := measure_ne_top PXY.snd _
    rw [ENNReal.iSup_mul]
    refine iSup_congr fun ⟨x, hx⟩ ↦ ?_
    dsimp only
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
      ENNReal.mul_inv (Or.inl hx.ne') (Or.inr hy0)]
    calc (PXY.fst {x})⁻¹ * PXY {(x, y)} =
          (PXY.fst {x})⁻¹ * PXY {(x, y)} * ((PXY.snd {y})⁻¹ * PXY.snd {y}) := by
            rw [ENNReal.inv_mul_cancel hy0 hy_top, mul_one]
      _ = (PXY.fst {x})⁻¹ * (PXY.snd {y})⁻¹ * PXY {(x, y)} * PXY.snd {y} := by ring

/-- **Convergence of positive-order Sibson $\alpha$-mutual information to Maximal Leakage as
$\alpha \to \infty$**: on finite measurable singleton spaces $X$ and $Y$,
$\lim_{\alpha \to \infty} I_\alpha(P_{XY}) = \mathcal{L}(X \to Y)$. -/
theorem tendsto_posSibsonMI_atTop_maximalLeakage_finite {X Y : Type*}
    [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    [Finite Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY] :
    Tendsto (fun α : ℝ ↦ posSibsonMI (ENNReal.ofReal α) PXY) atTop (𝓝 (maximalLeakage PXY)) := by
  cases nonempty_fintype X
  cases nonempty_fintype Y
  let μ := PXY.fst
  let κ := condKernelFinite PXY
  have : IsMarkovKernel κ := isMarkovKernel_condKernelFinite PXY
  have hcomp : μ ⊗ₘ κ = PXY := compProd_fst_condKernelFinite PXY
  have hpos_ne : Nonempty {x : X // 0 < μ {x}} := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have h1 : μ univ = 0 := by
      rw [← Finset.coe_univ, ← sum_measure_singleton]
      exact Finset.sum_eq_zero fun x _ ↦
        nonpos_iff_eq_zero.1 (not_lt.1 fun hx ↦ hemp.false ⟨x, hx⟩)
    rw [measure_univ] at h1
    exact one_ne_zero h1
  rcases hpos_ne with ⟨x_wit⟩
  have : Nonempty {x : X // 0 < μ {x}} := ⟨x_wit⟩
  let pmin : ℝ := ⨅ x : {x : X // 0 < μ {x}}, (μ {x.1}).toReal
  have hpmin_pos : 0 < pmin := by
    obtain ⟨x_min, hx_min⟩ := Finite.exists_min fun x : {x : X // 0 < μ {x}} ↦ (μ {x.1}).toReal
    have hle : pmin = (μ {x_min.1}).toReal :=
      le_antisymm (ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ ENNReal.toReal_nonneg⟩ x_min)
        (le_ciInf hx_min)
    rw [hle]
    exact ENNReal.toReal_pos x_min.2.ne' (measure_ne_top μ _)
  let f_real : Y → {x : X // 0 < μ {x}} → ℝ := fun y x ↦ (κ x.1 {y}).toReal
  let M_real : Y → ℝ := fun y ↦ ⨆ x : {x : X // 0 < μ {x}}, f_real y x
  let S_real : ℝ := ∑ y : Y, M_real y
  have hM_nn : ∀ y : Y, 0 ≤ M_real y := fun y ↦
    le_ciSup_of_le (Finite.bddAbove_range (f_real y)) x_wit ENNReal.toReal_nonneg
  have hS_pos : 0 < S_real := by
    have hsum1 : ∑ y : Y, f_real y x_wit = 1 := by
      dsimp only [f_real]
      rw [← ENNReal.toReal_sum fun y _ ↦ measure_ne_top _ _, sum_measure_singleton,
        Finset.coe_univ, measure_univ, ENNReal.toReal_one]
    calc (0 : ℝ) < 1 := zero_lt_one
      _ = ∑ y : Y, f_real y x_wit := hsum1.symm
      _ ≤ ∑ y : Y, M_real y := Finset.sum_le_sum fun y _ ↦
          le_ciSup (Finite.bddAbove_range (f_real y)) x_wit
  have hML_eq : maximalLeakage PXY = ENNReal.ofReal (Real.log S_real) := by
    rw [maximalLeakage_eq_fintype]
    have hS_eq : (∑ y : Y, ⨆ x : {x : X // 0 < μ {x}}, PXY {(x.1, y)} / μ {x.1}) =
        ENNReal.ofReal S_real := by
      rw [ENNReal.ofReal_sum_of_nonneg fun y _ ↦ hM_nn y]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      obtain ⟨xm, hxm⟩ := Finite.exists_max (f_real y)
      have hκ_eq : ∀ x : {x : X // 0 < μ {x}}, PXY {(x.1, y)} / μ {x.1} = κ x.1 {y} := by
        intro ⟨x, hx⟩
        dsimp only
        rw [show κ x {y} = condKernelFinite PXY x {y} from rfl, condKernelFinite_apply,
          ite_eq_right hx.ne', smul_apply,
          Measure.sum_apply _ (measurableSet_singleton y), tsum_fintype,
          Finset.sum_eq_single y (fun y' _ hy' ↦ by
            rw [smul_apply, Measure.dirac_apply' y' (measurableSet_singleton y),
              Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hy'), smul_zero]) (by simp)]
        simp [smul_apply, Measure.dirac_apply' y (measurableSet_singleton y),
          ENNReal.div_eq_inv_mul, μ]
      simp_rw [hκ_eq]
      have h1 : (⨆ x : {x : X // 0 < μ {x}}, κ x.1 {y}) = κ xm.1 {y} :=
        le_antisymm (iSup_le fun x ↦ by
          rw [← ENNReal.ofReal_toReal (measure_ne_top (κ x.1) _),
            ← ENNReal.ofReal_toReal (measure_ne_top (κ xm.1) _)]
          exact ENNReal.ofReal_le_ofReal (hxm x))
          (le_iSup (fun x : {x : X // 0 < μ {x}} ↦ κ x.1 {y}) xm)
      have h2 : M_real y = (κ xm.1 {y}).toReal :=
        le_antisymm (ciSup_le hxm) (le_ciSup (Finite.bddAbove_range (f_real y)) xm)
      rw [h1, h2, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    change (ENNReal.log
      (∑ y : Y, ⨆ x : {x : X // 0 < μ {x}}, PXY {(x.1, y)} / μ {x.1})).toENNReal = _
    rw [hS_eq, ENNReal.log_ofReal_of_pos hS_pos, EReal.real_coe_toENNReal]
  have hlower_fun : Tendsto (fun α : ℝ ↦
      ENNReal.ofReal (α / (α - 1) * Real.log (pmin ^ α⁻¹ * S_real)))
      atTop (𝓝 (maximalLeakage PXY)) := by
    rw [hML_eq]
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have h1 : Tendsto (fun α : ℝ ↦ α / (α - 1)) atTop (𝓝 (1 : ℝ)) := by
      have heq : (fun α : ℝ ↦ (1 - α⁻¹)⁻¹) =ᶠ[atTop] fun α : ℝ ↦ α / (α - 1) := by
        filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
        have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
        field_simp
      refine Tendsto.congr' heq ?_
      have hsub : Tendsto (fun α : ℝ ↦ (1 : ℝ) - α⁻¹) atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub tendsto_inv_atTop_zero
      simpa using hsub.inv₀ (by norm_num)
    have h2 : Tendsto (fun α : ℝ ↦ pmin ^ α⁻¹ * S_real) atTop (𝓝 S_real) := by
      have hrp : Tendsto (fun α : ℝ ↦ pmin ^ α⁻¹) atTop (𝓝 (1 : ℝ)) := by
        have hconv : (fun α : ℝ ↦ Real.exp (Real.log pmin * α⁻¹)) =
            fun α : ℝ ↦ pmin ^ α⁻¹ := by
          ext α; exact (Real.rpow_def_of_pos hpmin_pos _).symm
        rw [← hconv, ← Real.exp_zero]
        refine Real.continuous_exp.continuousAt.tendsto.comp ?_
        simpa using tendsto_inv_atTop_zero.const_mul (Real.log pmin)
      simpa using hrp.mul_const S_real
    simpa using h1.mul ((Real.continuousAt_log hS_pos.ne').tendsto.comp h2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower_fun tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α hα
    have hα₀ : 0 < α := zero_lt_one.trans hα
    rw [← hcomp, posSibsonMI_compProd, sibsonMutualInfo_ofReal_eq μ κ hα₀ hα.ne']
    refine ENNReal.ofReal_le_ofReal ?_
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hα₀.le (sub_nonneg.2 hα.le))
    refine Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hpmin_pos _) hS_pos) ?_
    rw [sibsonPartition_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    obtain ⟨xm, hxm⟩ := Finite.exists_max (f_real y)
    have hMx : M_real y = (κ xm.1 {y}).toReal :=
      le_antisymm (ciSup_le hxm) (le_ciSup (Finite.bddAbove_range (f_real y)) xm)
    rw [hMx]
    have hp_le : pmin ≤ (μ {xm.1}).toReal :=
      ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ ENNReal.toReal_nonneg⟩ xm
    calc pmin ^ α⁻¹ * (κ xm.1 {y}).toReal
        = (pmin * (κ xm.1 {y}).toReal ^ α) ^ α⁻¹ := by
          rw [Real.mul_rpow hpmin_pos.le (Real.rpow_nonneg ENNReal.toReal_nonneg _),
            ← Real.rpow_mul ENNReal.toReal_nonneg, mul_inv_cancel₀ hα₀.ne', Real.rpow_one]
      _ ≤ (∑ x : X, (μ {x}).toReal * (κ x {y}).toReal ^ α) ^ α⁻¹ := by
          refine Real.rpow_le_rpow (mul_nonneg hpmin_pos.le
            (Real.rpow_nonneg ENNReal.toReal_nonneg _)) ?_ (inv_nonneg.2 hα₀.le)
          exact (mul_le_mul_of_nonneg_right hp_le
            (Real.rpow_nonneg ENNReal.toReal_nonneg _)).trans
            (Finset.single_le_sum
              (f := fun x : X ↦ (μ {x}).toReal * (κ x {y}).toReal ^ α)
              (fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
                (Real.rpow_nonneg ENNReal.toReal_nonneg _)) (Finset.mem_univ xm.1))
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with α _
    rw [← hcomp, posSibsonMI_compProd, maximalLeakage_def, posSibsonMI_compProd]
    exact sibsonMutualInfo_mono μ κ le_top

end MaximalLeakageFinite

/-! ### Negative-order Rényi $\alpha$-divergence properties, skew symmetry, and non-concavity -/

section NegativeOrderBackground

variable {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

/-- **Reversed-sign properties of negative-order Rényi $\alpha$-divergence** ($\alpha < 0$):
for probability measures $\nu, \mu$ on $X$ (and in particular whenever $\nu \ll \mu$):
1. Non-positivity: $D_\alpha(\nu \Vert \mu) \le 0$.
2. Concavity in the first argument $\nu$.
3. Setwise upper semi-continuity in the pair $(\nu, \mu)$.
4. Reverse data processing inequality $D_\alpha(K\nu \Vert K\mu) \ge D_\alpha(\nu \Vert \mu)$
   under any Markov kernel $K$. -/
theorem negRenyiDiv_properties_of_neg {α : ℝ} (hα : α < 0) :
    (∀ (ν μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
      negRenyiDiv α ν μ ≤ 0) ∧
    (∀ (ν₁ ν₂ μ : Measure X) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
        [IsProbabilityMeasure μ] {a b : ℝ},
      0 ≤ a → 0 ≤ b → a + b = 1 →
      (a : EReal) * negRenyiDiv α ν₁ μ + (b : EReal) * negRenyiDiv α ν₂ μ ≤
        negRenyiDiv α (ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂) μ) ∧
    (∀ {ι : Type*} (l : Filter ι) [l.NeBot] (νs μs : ι → Measure X) (ν μ : Measure X)
        [∀ i, IsProbabilityMeasure (νs i)] [∀ i, IsProbabilityMeasure (μs i)]
        [IsProbabilityMeasure ν] [IsProbabilityMeasure μ],
      (∀ A : Set X, MeasurableSet A → Tendsto (fun i ↦ νs i A) l (𝓝 (ν A))) →
      (∀ A : Set X, MeasurableSet A → Tendsto (fun i ↦ μs i A) l (𝓝 (μ A))) →
      limsup (fun i ↦ negRenyiDiv α (νs i) (μs i)) l ≤ negRenyiDiv α ν μ) ∧
    (∀ (ν μ : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
        (K : Kernel X Y) [IsMarkovKernel K],
      negRenyiDiv α ν μ ≤ negRenyiDiv α (K ∘ₘ ν) (K ∘ₘ μ)) :=
  ⟨fun _ _ _ _ ↦ negRenyiDiv_nonpos hα,
    fun _ _ _ _ _ _ _ _ ha hb hab ↦ negRenyiDiv_concave_left hα ha hb hab,
    fun l _ _ _ _ _ _ _ _ _ hν hμ ↦ tendsto_limsup_negRenyiDiv_le l hν hμ hα,
    fun _ _ _ _ K _ ↦ negRenyiDiv_le_comp K hα⟩

/-- Reverse data processing inequality of negative-order Rényi divergence applied to the candidate
product law $P_X \times Q_Y$ versus $P_{XY} = \mathrm{jointLaw}\,P\,X\,Y$. -/
theorem rv_negRenyiDiv_le_comp {α : ℝ} (hα : α < 0) (P : Measure Ω) [IsProbabilityMeasure P]
    {X_rv : Ω → X} {Y_rv : Ω → Y} (hX : Measurable X_rv) (hY : Measurable Y_rv)
    (QY : Measure Y) [IsProbabilityMeasure QY]
    (K : Kernel (X × Y) Y) [IsMarkovKernel K] :
    negRenyiDiv α (jointLaw P X_rv Y_rv) ((jointLaw P X_rv Y_rv).fst.prod QY) ≤
      negRenyiDiv α (K ∘ₘ jointLaw P X_rv Y_rv)
        (K ∘ₘ ((jointLaw P X_rv Y_rv).fst.prod QY)) := by
  have : IsProbabilityMeasure (jointLaw P X_rv Y_rv) := isProbabilityMeasure_jointLaw P hX hY
  exact negRenyiDiv_le_comp K hα

/-- **Order monotonicity of extended Rényi $\alpha$-divergence across $[-\infty, +\infty]$**:
for any probability measures $\nu, \mu$ on $X$ (with or without $\nu \ll \mu$) and any
$\alpha_1 \le \alpha_2$ in $[-\infty, +\infty]$,
$D_{\alpha_1}(\nu \Vert \mu) \le D_{\alpha_2}(\nu \Vert \mu)$. -/
theorem extRenyiDiv_monotone_order (ν μ : Measure X)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    Monotone (fun α : EReal ↦ extRenyiDiv α ν μ) :=
  extRenyiDiv_mono

/-- **Skew Symmetry of Rényi $\alpha$-divergence**: for all
$\alpha \in \mathbb{R} \setminus \{0, 1\}$ and probability measures $\nu, \mu$ on $X$ (valid
globally in `EReal`, and with finite values when $\nu \ll \mu$ and $\mu \ll \nu$ have integrable
power densities),
$$D_\alpha(\nu \Vert \mu) = \frac{\alpha}{1 - \alpha} D_{1 - \alpha}(\mu \Vert \nu).$$ -/
theorem extRenyiDiv_skew_symmetry (ν μ : Measure X)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) :
    extRenyiDiv (α : EReal) ν μ =
      ((α / (1 - α) : ℝ) : EReal) * extRenyiDiv ((1 - α : ℝ) : EReal) μ ν :=
  extRenyiDiv_skewSymmetry hα₀ hα₁

/-- Negative-order skew symmetry connecting `negRenyiDiv α ν μ` ($\alpha < 0$) to positive-order
`renyiDiv (ENNReal.ofReal (1 - α)) μ ν` ($1 - \alpha > 1$). -/
theorem negRenyiDiv_skew_symmetry (ν μ : Measure X)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {α : ℝ} (hα : α < 0) :
    negRenyiDiv α ν μ =
      ((α / (1 - α) : ℝ) : EReal) * (renyiDiv (ENNReal.ofReal (1 - α)) μ ν : EReal) :=
  negRenyiDiv_eq_mul_renyiDiv_one_sub hα

/-! #### Explicit two-point non-concavity example on `Bool` (`λ = 2/5, α = -2`) -/

/-- First reference measure $\mu_1 = (0.32, 0.68)$ on `Bool` (`true` $= 0.32$, `false` $= 0.68$).
-/
noncomputable def counterexample1Mu1 : Measure Bool :=
  ((32 / 100 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true +
    ((68 / 100 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `counterexample1Mu1`. -/
theorem counterexample1Mu1_def :
    counterexample1Mu1 =
      ((32 / 100 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true +
        ((68 / 100 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false :=
  (rfl)

/-- Uniform second reference measure $\mu_2 = (0.5, 0.5)$ on `Bool`. -/
noncomputable def counterexample1Mu2 : Measure Bool :=
  ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true +
    ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `counterexample1Mu2`. -/
theorem counterexample1Mu2_def :
    counterexample1Mu2 =
      ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true +
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false :=
  (rfl)

/-- Test measure $\nu = (0.13, 0.87)$ on `Bool` (`true` $= 0.13$, `false` $= 0.87$). -/
noncomputable def counterexample1Nu : Measure Bool :=
  ((13 / 100 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true +
    ((87 / 100 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `counterexample1Nu`. -/
theorem counterexample1Nu_def :
    counterexample1Nu =
      ((13 / 100 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true +
        ((87 / 100 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false :=
  (rfl)

private lemma isProbabilityMeasure_twoPointBool {p q : ℝ≥0} (hpq : p + q = 1) :
    IsProbabilityMeasure
      ((p : ℝ≥0∞) • Measure.dirac true + (q : ℝ≥0∞) • Measure.dirac false) := ⟨by
  change (p : ℝ≥0∞) * Measure.dirac true univ + (q : ℝ≥0∞) * Measure.dirac false univ = 1
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
  exact_mod_cast hpq⟩

/-- `counterexample1Mu1` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureCounterexample1Mu1 :
    IsProbabilityMeasure counterexample1Mu1 :=
  isProbabilityMeasure_twoPointBool (by norm_num)

/-- `counterexample1Mu2` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureCounterexample1Mu2 :
    IsProbabilityMeasure counterexample1Mu2 :=
  isProbabilityMeasure_twoPointBool (by norm_num)

/-- `counterexample1Nu` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureCounterexample1Nu :
    IsProbabilityMeasure counterexample1Nu :=
  isProbabilityMeasure_twoPointBool (by norm_num)

private lemma negHellingerIntegral_neg2_twoPoint (p₁ p₀ q₁ q₀ : ℝ≥0)
    (hp₁ : p₁ ≠ 0) (hp₀ : p₀ ≠ 0) :
    negHellingerIntegral (-2)
      ((p₁ : ℝ≥0∞) • Measure.dirac true + (p₀ : ℝ≥0∞) • Measure.dirac false)
      ((q₁ : ℝ≥0∞) • Measure.dirac true + (q₀ : ℝ≥0∞) • Measure.dirac false) =
      (((p₁ ^ 2)⁻¹ * q₁ ^ 3 + (p₀ ^ 2)⁻¹ * q₀ ^ 3 : ℝ≥0) : ℝ≥0∞) := by
  let ν : Measure Bool := (p₁ : ℝ≥0∞) • Measure.dirac true + (p₀ : ℝ≥0∞) • Measure.dirac false
  let μ : Measure Bool := (q₁ : ℝ≥0∞) • Measure.dirac true + (q₀ : ℝ≥0∞) • Measure.dirac false
  have hν_fin : IsFiniteMeasure ν := ⟨by
    change (p₁ : ℝ≥0∞) * Measure.dirac true univ + (p₀ : ℝ≥0∞) * Measure.dirac false univ < ⊤
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩⟩
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    change (q₁ : ℝ≥0∞) * Measure.dirac true univ + (q₀ : ℝ≥0∞) * Measure.dirac false univ < ⊤
    simp only [Measure.dirac_apply' _ MeasurableSet.univ, indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.coe_lt_top, ENNReal.coe_lt_top⟩⟩
  change negHellingerIntegral (-2) ν μ = _
  rw [negHellingerIntegral_fintype ν μ (by norm_num), Fintype.sum_bool]
  have hν1 : ν {true} = (p₁ : ℝ≥0∞) := by simp [ν]
  have hν0 : ν {false} = (p₀ : ℝ≥0∞) := by simp [ν]
  have hμ1 : μ {true} = (q₁ : ℝ≥0∞) := by simp [μ]
  have hμ0 : μ {false} = (q₀ : ℝ≥0∞) := by simp [μ]
  have hrneg : ∀ x : ℝ≥0∞, x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := fun x ↦ by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_neg, ENNReal.rpow_natCast]
  rw [hν1, hν0, hμ1, hμ0, hrneg, hrneg,
    show (1 - (-2 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
    ENNReal.rpow_natCast]
  simp only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow,
    ENNReal.coe_inv (pow_ne_zero 2 hp₁), ENNReal.coe_inv (pow_ne_zero 2 hp₀)]

/-- **Non-concavity of $D_\alpha(\nu \Vert \mu)$ in the second argument $\mu$**: for
$\mu_1 = (0.32, 0.68)$, $\mu_2 = (0.5, 0.5)$, $\nu = (0.13, 0.87)$, $\lambda = 2/5 = 0.4$,
$1 - \lambda = 3/5 = 0.6$, and $\alpha = -2$ on `Bool`,
$$D_{-2}(\nu \Vert \lambda \mu_1 + (1 - \lambda) \mu_2) <
  \lambda D_{-2}(\nu \Vert \mu_1) + (1 - \lambda) D_{-2}(\nu \Vert \mu_2).$$ -/
theorem negRenyiDiv_counterexample1_lt :
    negRenyiDiv (-2) counterexample1Nu
        (ENNReal.ofReal (2 / 5) • counterexample1Mu1 +
          ENNReal.ofReal (3 / 5) • counterexample1Mu2) <
      ((2 / 5 : ℝ) : EReal) * negRenyiDiv (-2) counterexample1Nu counterexample1Mu1 +
        ((3 / 5 : ℝ) : EReal) * negRenyiDiv (-2) counterexample1Nu counterexample1Mu2 := by
  have hmix : ENNReal.ofReal (2 / 5) • counterexample1Mu1 +
      ENNReal.ofReal (3 / 5) • counterexample1Mu2 =
      ((107 / 250 : ℝ≥0) : ℝ≥0∞) • Measure.dirac true +
        ((143 / 250 : ℝ≥0) : ℝ≥0∞) • Measure.dirac false := by
    have ha : ENNReal.ofReal (2 / 5 : ℝ) = ((2 / 5 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]; norm_num
    have hb : ENNReal.ofReal (3 / 5 : ℝ) = ((3 / 5 : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_coe_nnreal]; norm_num
    ext s _
    change (ENNReal.ofReal (2 / 5 : ℝ) * (((32 / 100 : ℝ≥0) : ℝ≥0∞) * Measure.dirac true s +
        ((68 / 100 : ℝ≥0) : ℝ≥0∞) * Measure.dirac false s) +
      ENNReal.ofReal (3 / 5 : ℝ) * (((1 / 2 : ℝ≥0) : ℝ≥0∞) * Measure.dirac true s +
        ((1 / 2 : ℝ≥0) : ℝ≥0∞) * Measure.dirac false s)) =
      (((107 / 250 : ℝ≥0) : ℝ≥0∞) * Measure.dirac true s +
        ((143 / 250 : ℝ≥0) : ℝ≥0∞) * Measure.dirac false s)
    rw [ha, hb]
    have htrue : (((2 / 5 : ℝ≥0) : ℝ≥0∞) * (32 / 100 : ℝ≥0) +
        ((3 / 5 : ℝ≥0) : ℝ≥0∞) * (1 / 2 : ℝ≥0)) = (107 / 250 : ℝ≥0) := by
      exact_mod_cast (by norm_num :
        (2 / 5 : ℝ≥0) * (32 / 100) + (3 / 5 : ℝ≥0) * (1 / 2) = 107 / 250)
    have hfalse : (((2 / 5 : ℝ≥0) : ℝ≥0∞) * (68 / 100 : ℝ≥0) +
        ((3 / 5 : ℝ≥0) : ℝ≥0∞) * (1 / 2 : ℝ≥0)) = (143 / 250 : ℝ≥0) := by
      exact_mod_cast (by norm_num :
        (2 / 5 : ℝ≥0) * (68 / 100) + (3 / 5 : ℝ≥0) * (1 / 2) = 143 / 250)
    rw [← htrue, ← hfalse]
    ring
  have hH₁ : negHellingerIntegral (-2) counterexample1Nu counterexample1Mu1 =
      ENNReal.ofReal (3011600 / 1279161) := by
    have hval : (((13 / 100 : ℝ≥0) ^ 2)⁻¹ * (32 / 100 : ℝ≥0) ^ 3 +
        ((87 / 100 : ℝ≥0) ^ 2)⁻¹ * (68 / 100 : ℝ≥0) ^ 3 : ℝ≥0) = 3011600 / 1279161 := by
      norm_num
    rw [counterexample1Nu_def, counterexample1Mu1_def,
      negHellingerIntegral_neg2_twoPoint (13 / 100) (87 / 100) (32 / 100) (68 / 100)
        (by norm_num) (by norm_num),
      hval, ← ENNReal.ofReal_coe_nnreal]
    norm_num
  have hH₂ : negHellingerIntegral (-2) counterexample1Nu counterexample1Mu2 =
      ENNReal.ofReal (9672500 / 1279161) := by
    have hval : (((13 / 100 : ℝ≥0) ^ 2)⁻¹ * (1 / 2 : ℝ≥0) ^ 3 +
        ((87 / 100 : ℝ≥0) ^ 2)⁻¹ * (1 / 2 : ℝ≥0) ^ 3 : ℝ≥0) = 9672500 / 1279161 := by
      norm_num
    rw [counterexample1Nu_def, counterexample1Mu2_def,
      negHellingerIntegral_neg2_twoPoint (13 / 100) (87 / 100) (1 / 2) (1 / 2)
        (by norm_num) (by norm_num),
      hval, ← ENNReal.ofReal_coe_nnreal]
    norm_num
  have hHm : negHellingerIntegral (-2) counterexample1Nu
      (ENNReal.ofReal (2 / 5) • counterexample1Mu1 +
        ENNReal.ofReal (3 / 5) • counterexample1Mu2) =
      ENNReal.ofReal (781323316 / 159895125) := by
    have hval : (((13 / 100 : ℝ≥0) ^ 2)⁻¹ * (107 / 250 : ℝ≥0) ^ 3 +
        ((87 / 100 : ℝ≥0) ^ 2)⁻¹ * (143 / 250 : ℝ≥0) ^ 3 : ℝ≥0) =
        781323316 / 159895125 := by
      norm_num
    rw [hmix, counterexample1Nu_def,
      negHellingerIntegral_neg2_twoPoint (13 / 100) (87 / 100) (107 / 250) (143 / 250)
        (by norm_num) (by norm_num),
      hval, ← ENNReal.ofReal_coe_nnreal]
    norm_num
  rw [negRenyiDiv_def, negRenyiDiv_def, negRenyiDiv_def, hHm, hH₁, hH₂,
    ENNReal.log_ofReal_of_pos (by norm_num),
    ENNReal.log_ofReal_of_pos (by norm_num),
    ENNReal.log_ofReal_of_pos (by norm_num)]
  simp only [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_lt_coe_iff]
  have hinv : ((-2 - 1 : ℝ)⁻¹) = -(1 / 3 : ℝ) := by norm_num
  rw [hinv]
  have hpow_lt : (3011600 / 1279161 : ℝ) ^ 2 * (9672500 / 1279161 : ℝ) ^ 3 <
      (781323316 / 159895125 : ℝ) ^ 5 := by
    norm_num
  have hlog_lt : 2 * Real.log (3011600 / 1279161 : ℝ) + 3 * Real.log (9672500 / 1279161 : ℝ) <
      5 * Real.log (781323316 / 159895125 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, ← Real.log_pow, ← Real.log_pow, ← Real.log_pow,
      ← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_lt_log (by positivity) hpow_lt
  linarith

end NegativeOrderBackground

end Papers.arxiv_2202_03951
