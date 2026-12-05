module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agustin G. Nogales, "The Bayes Estimator of
   a Conditional Density: Consistency", arXiv:2206.12379 (v1), https://arxiv.org/abs/2206.12379.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_12379.FiniteSampleOptimality

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Asymptotic Consistency of the Bayes Conditional Density Estimator (Theorem 1)

This module formalizes the asymptotic consistency theorems in Section 3 of Agustín G. Nogales,
*"The Bayes Estimator of a Conditional Density: Consistency"*, `arXiv:2206.12379v1`
(lines 277–356), under standard Lean axioms.

## Main declarations

- **Lévy martingale convergence (Equations (10) and (11))**:
  `tendsto_postPredCondDensity_fin_ae_nat`, `tendsto_postPredCondDensity_fin_L1_nat`.
- **Doob consistency and fibrewise convergence (Theorem 1(c))**:
  `doob_consistency_auxJointMeasure`, `tendsto_postPredCondDensity_ae_fibrewise`.
- **Risk convergence in $L^1$, squared $L^1$, total variation, and squared total variation
  (Equations (12), (5), (13), (4) and Theorem 1(a),(b),(c))**:
  `tendsto_postPredCondDensity_risks_prob`, `theorem_1_consistency`.

## Source correspondence

- **Section 3, Equations (10)–(13), (4)–(5), and Theorem 1(a),(b),(c)** (lines 277–356):
  Lévy upward martingale convergence (`tendsto_postPredCondDensity_fin_ae_nat`,
  `tendsto_postPredCondDensity_fin_L1_nat`), Doob's consistent estimator theorem
  (`doob_consistency_auxJointMeasure`, `tendsto_postPredCondDensity_ae_fibrewise`), Scheffé's
  total variation identity and bounded $L^1 \implies L^2$ convergence
  (`tendsto_postPredCondDensity_risks_prob`), and reduction from arbitrary nonzero $\sigma$-finite
  $\mu_2$ to a probability measure (`theorem_1_consistency`).

## Formalization Notes

None in the asymptotic consistency theorems formalized in this module; see
`FiniteSampleOptimality.lean` and `README.md#formalization-notes` for the finite-$n$ squared
$L^1$ / total-variation counterexample (Discrepancy 1).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2206_12379

section AsymptoticConsistency

variable {Ω₁ Ω₂ Θ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] [MeasurableSpace Θ]

private noncomputable def auxSampleFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace (Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ)) :=
  samplePrefixFiltration
    (fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (auxProjTestSnd q, auxProjTestFst q))
    auxProjSample (measurable_auxProjTestSnd.prodMk measurable_auxProjTestFst)
    measurable_auxProjSample

private lemma comap_prefixFiltration_eq (n : ℕ) :
    (auxSampleFiltration :
        Filtration ℕ (inferInstance : MeasurableSpace (Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ))) n =
      MeasurableSpace.comap
        (fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (auxProjTestSnd q, auxProjSamplePrefix n q, auxProjTestFst q))
        (inferInstance : MeasurableSpace (Ω₂ × (Fin n → Ω₁ × Ω₂) × Ω₁)) := by
  dsimp only [auxSampleFiltration]
  rw [samplePrefixFiltration_apply]
  refine le_antisymm ?_ ?_
  · have hcomp :
        (fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          ((auxProjTestSnd q, auxProjTestFst q), fun i : Fin n ↦ auxProjSample q i)) =
        (fun r : Ω₂ × (Fin n → Ω₁ × Ω₂) × Ω₁ ↦ ((r.1, r.2.2), r.2.1)) ∘
          (fun q ↦ (auxProjTestSnd q, auxProjSamplePrefix n q, auxProjTestFst q)) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono ?_
    exact ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)).comap_le
  · have hcomp :
        (fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (auxProjTestSnd q, auxProjSamplePrefix n q, auxProjTestFst q)) =
        (fun p : (Ω₂ × Ω₁) × (Fin n → Ω₁ × Ω₂) ↦ (p.1.1, p.2, p.1.2)) ∘
          (fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
            ((auxProjTestSnd q, auxProjTestFst q), fun i : Fin n ↦ auxProjSample q i)) :=
      rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono ?_
    exact ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).comap_le

private lemma iSup_prefixFiltration_eq :
    (⨆ n, (auxSampleFiltration :
        Filtration ℕ (inferInstance : MeasurableSpace (Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ))) n) =
      MeasurableSpace.comap
        (fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (auxProjTestSnd q, auxProjSample q, auxProjTestFst q))
        (inferInstance : MeasurableSpace (Ω₂ × (ℕ → Ω₁ × Ω₂) × Ω₁)) := by
  dsimp only [auxSampleFiltration]
  rw [iSup_samplePrefixFiltration]
  refine le_antisymm ?_ ?_
  · have hcomp :
        (fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          ((auxProjTestSnd q, auxProjTestFst q), auxProjSample q)) =
        (fun r : Ω₂ × (ℕ → Ω₁ × Ω₂) × Ω₁ ↦ ((r.1, r.2.2), r.2.1)) ∘
          (fun q ↦ (auxProjTestSnd q, auxProjSample q, auxProjTestFst q)) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono ?_
    exact ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp measurable_snd)).comap_le
  · have hcomp :
        (fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (auxProjTestSnd q, auxProjSample q, auxProjTestFst q)) =
        (fun p : (Ω₂ × Ω₁) × (ℕ → Ω₁ × Ω₂) ↦ (p.1.1, p.2, p.1.2)) ∘
          (fun q ↦ ((auxProjTestSnd q, auxProjTestFst q), auxProjSample q)) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    refine MeasurableSpace.comap_mono ?_
    exact ((measurable_fst.comp measurable_fst).prodMk
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))).comap_le

private lemma auxJointMeasure_condExp_iSup_ae_eq [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x))) :
    (auxJointMeasure ℕ μ₂ Q R)[
        fun q ↦ condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q) |
        ⨆ n, (auxSampleFiltration :
          Filtration ℕ (inferInstance :
            MeasurableSpace (Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ))) n] =ᵐ[
        auxJointMeasure ℕ μ₂ Q R]
      fun q ↦ postPredCondDensity ℕ μ₂ Q R f (auxProjSample q) (auxProjTestFst q)
        (auxProjTestSnd q) := by
  rw [iSup_prefixFiltration_eq]
  exact lemma1_nat_condExp_ae_eq μ₁ μ₂ Q R hf_meas hf_nonneg hR

private lemma auxJointMeasure_condExp_fin_ae_eq [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x))) (n : ℕ) :
    (auxJointMeasure ℕ μ₂ Q R)[
        fun q ↦ condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q) |
        (auxSampleFiltration :
          Filtration ℕ (inferInstance :
            MeasurableSpace (Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ))) n] =ᵐ[
        auxJointMeasure ℕ μ₂ Q R]
      fun q ↦ postPredCondDensity (Fin n) μ₂ Q R f
        (auxProjSamplePrefix n q) (auxProjTestFst q) (auxProjTestSnd q) := by
  rw [comap_prefixFiltration_eq n]
  exact lemma1_fin_condExp_ae_eq n μ₁ μ₂ Q R hf_meas hf_nonneg hR

/-- **Equation (10) (`arXiv:2206.12379v1`, line 287)**: by Lévy's upward martingale convergence
theorem on $(\Omega_2 \times (\Omega_1 \times \Omega_2)^{\mathbb{N}} \times (\Omega_1 \times
\Omega_2) \times \Theta, \mu_2 \times \Pi_{\mathbb{N}})$, the finite-sample posterior predictive
conditional density converges almost everywhere to the infinite-sample limit
$(f^*_{\mathbb{N}, x'})^{X_2 \mid X_1 = x_1}(t)$. -/
theorem tendsto_postPredCondDensity_fin_ae_nat [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x))) :
    ∀ᵐ q ∂(auxJointMeasure ℕ μ₂ Q R),
      Tendsto
        (fun n ↦ postPredCondDensity (Fin n) μ₂ Q R f
          (auxProjSamplePrefix n q) (auxProjTestFst q) (auxProjTestSnd q))
        atTop
        (𝓝 (postPredCondDensity ℕ μ₂ Q R f
          (auxProjSample q) (auxProjTestFst q) (auxProjTestSnd q))) := by
  let μ₀ := auxJointMeasure ℕ μ₂ Q R
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ)) :=
    auxSampleFiltration
  let Y : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun q ↦ condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)
  have hae_lim := tendsto_ae_condExp (μ := μ₀) (ℱ := ℱ) Y
  have hnat := auxJointMeasure_condExp_iSup_ae_eq μ₁ μ₂ Q R hf_meas hf_nonneg hR
  have hfin := auxJointMeasure_condExp_fin_ae_eq μ₁ μ₂ Q R hf_meas hf_nonneg hR
  filter_upwards [hae_lim, hnat, ae_all_iff.mpr hfin] with q hlim hlim_eq hfin_q
  rw [hlim_eq] at hlim
  exact hlim.congr fun n ↦ hfin_q n

/-- **Equation (11) (`arXiv:2206.12379v1`, line 294)**: by Lévy's upward martingale convergence
theorem in $L^1(\mu_2 \times \Pi_{\mathbb{N}})$, the $L^1(\mu_2 \times \Pi_{\mathbb{N}})$ distance
between $(f^*_{n, x'_{(n)}})^{X_2 \mid X_1 = x_1}$ and
$(f^*_{\mathbb{N}, x'})^{X_2 \mid X_1 = x_1}$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_postPredCondDensity_fin_L1_nat [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x))) :
    Tendsto
      (fun n ↦ ∫ q, |postPredCondDensity (Fin n) μ₂ Q R f
        (auxProjSamplePrefix n q) (auxProjTestFst q) (auxProjTestSnd q) -
        postPredCondDensity ℕ μ₂ Q R f
        (auxProjSample q) (auxProjTestFst q) (auxProjTestSnd q)| ∂(auxJointMeasure ℕ μ₂ Q R))
      atTop (𝓝 0) := by
  let μ₀ := auxJointMeasure ℕ μ₂ Q R
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ)) :=
    auxSampleFiltration
  let Y : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun q ↦ condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)
  have hnat := auxJointMeasure_condExp_iSup_ae_eq μ₁ μ₂ Q R hf_meas hf_nonneg hR
  have hfin := auxJointMeasure_condExp_fin_ae_eq μ₁ μ₂ Q R hf_meas hf_nonneg hR
  have hLp := tendsto_eLpNorm_condExp (μ := μ₀) (ℱ := ℱ) Y
  have htoReal : Tendsto (fun n ↦ (eLpNorm (μ₀[Y | ℱ n] - μ₀[Y | ⨆ m, ℱ m]) 1 μ₀).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hLp
  refine htoReal.congr fun n ↦ ?_
  have hint_n : Integrable (μ₀[Y | ℱ n] - μ₀[Y | ⨆ m, ℱ m]) μ₀ :=
    integrable_condExp.sub integrable_condExp
  calc
    (eLpNorm (μ₀[Y | ℱ n] - μ₀[Y | ⨆ m, ℱ m]) 1 μ₀).toReal
      = (∫⁻ q, ‖(μ₀[Y | ℱ n] - μ₀[Y | ⨆ m, ℱ m]) q‖ₑ ∂μ₀).toReal :=
        congrArg ENNReal.toReal (eLpNorm_one_eq_lintegral_eNorm hint_n.aestronglyMeasurable)
    _ = ∫ q, ‖(μ₀[Y | ℱ n] - μ₀[Y | ⨆ m, ℱ m]) q‖ ∂μ₀ :=
        (integral_norm_eq_lintegral_eNorm hint_n.aestronglyMeasurable).symm
    _ = ∫ q, |postPredCondDensity (Fin n) μ₂ Q R f
          (auxProjSamplePrefix n q) (auxProjTestFst q) (auxProjTestSnd q) -
          postPredCondDensity ℕ μ₂ Q R f
          (auxProjSample q) (auxProjTestFst q) (auxProjTestSnd q)| ∂μ₀ := by
        refine integral_congr_ae ?_
        filter_upwards [hfin n, hnat] with q hfn hn
        dsimp only [μ₀, ℱ, Y]
        simp only [Pi.sub_apply, Real.norm_eq_abs, hfn, hn]

private theorem auxJointMeasure_disint_param_sample
    (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {s : Set (Θ × (ℕ → Ω₁ × Ω₂))} (hs : MeasurableSet s) :
    auxJointMeasure ℕ μ₂ Q R
      ((fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (auxProjParam q, auxProjSample q)) ⁻¹' s) =
      ∫⁻ θ, (Measure.infinitePi fun _ : ℕ ↦ R θ) (Prod.mk θ ⁻¹' s) ∂Q := by
  have hpre :
      (fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (auxProjParam q, auxProjSample q)) ⁻¹' s =
      (Set.univ : Set Ω₂) ×ˢ
        ((fun p : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projParam p, projSample p)) ⁻¹' s) := by
    ext q; simp
  have hmeas_p : MeasurableSet
      ((fun p : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projParam p, projSample p)) ⁻¹' s) :=
    (measurable_projParam.prodMk measurable_projSample) hs
  have hind1 :
      ((fun p : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projParam p, projSample p)) ⁻¹' s).indicator
        (1 : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ≥0∞) =
      ((fun p : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projParam p, projSample p)) ⁻¹' s).indicator
        (fun _ ↦ 1) := rfl
  rw [hpre, auxJointMeasure_def, Measure.prod_prod, measure_univ, one_mul,
    ← lintegral_indicator_one hmeas_p, hind1,
    lintegral_extendedJointMeasure ℕ Q R
      (measurable_const.indicator hmeas_p)]
  refine lintegral_congr fun θ ↦ ?_
  have hind : ∀ (x' : ℕ → Ω₁ × Ω₂) (x : Ω₁ × Ω₂),
      ((fun p : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (projParam p, projSample p)) ⁻¹' s).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (x', x, θ) =
      (Prod.mk θ ⁻¹' s).indicator 1 x' := by
    intro x' x
    by_cases hx : (θ, x') ∈ s <;> simp [hx]
  simp_rw [hind, lintegral_const, measure_univ, mul_one,
    lintegral_indicator_one (hs.preimage measurable_prodMk_left), iidSampleKernel_apply]

/-- **Doob consistency on $\mu_2 \times \Pi_{\mathbb{N}}$ (`arXiv:2206.12379v1`, lines 310–318)**:
when $(\Omega_1, \mathcal{A}_1)$, $(\Omega_2, \mathcal{A}_2)$, and $(\Theta, \mathcal{T})$ are
standard Borel spaces and $\{R_\theta : \theta \in \Theta\}$ is identifiable:
1. $(f^*_{\mathbb{N}, x'})^{X_2 \mid X_1 = x_1}(t) = f_\theta^{X_2 \mid X_1 = x_1}(t)$ for
   $(\mu_2 \times \Pi_{\mathbb{N}})$-a.e. $(t, x', x, \theta)$;
2. $\lim_{n \to \infty} (f^*_{n, x'_{(n)}})^{X_2 \mid X_1 = x_1}(t) =
   f_\theta^{X_2 \mid X_1 = x_1}(t)$ a.e.;
3. $\lim_{n \to \infty} \int |(f^*_{n, x'_{(n)}})^{X_2 \mid X_1 = x_1}(t) -
   f_\theta^{X_2 \mid X_1 = x_1}(t)|\,\mathrm{d}(\mu_2 \times \Pi_{\mathbb{N}}) = 0$.
-/
theorem doob_consistency_auxJointMeasure
    [StandardBorelSpace Ω₁] [StandardBorelSpace Ω₂] [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (h_ident : Function.Injective R)
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x))) :
    let μ₀ := auxJointMeasure ℕ μ₂ Q R
    ((fun q ↦ postPredCondDensity ℕ μ₂ Q R f
        (auxProjSample q) (auxProjTestFst q) (auxProjTestSnd q)) =ᵐ[μ₀]
      fun q ↦ condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)) ∧
    (∀ᵐ q ∂μ₀,
      Tendsto
        (fun n ↦ postPredCondDensity (Fin n) μ₂ Q R f
          (auxProjSamplePrefix n q) (auxProjTestFst q) (auxProjTestSnd q))
        atTop
        (𝓝 (condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)))) ∧
    Tendsto
      (fun n ↦ ∫ q, |postPredCondDensity (Fin n) μ₂ Q R f
        (auxProjSamplePrefix n q) (auxProjTestFst q) (auxProjTestSnd q) -
        condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)| ∂μ₀)
      atTop (𝓝 0) := by
  intro μ₀
  obtain ⟨θHat, hθHat_meas, hθHat_cons⟩ := exists_measurable_consistentEstimator R h_ident
  have hcons_ae : (fun q ↦ θHat (auxProjSample q)) =ᵐ[μ₀] auxProjParam :=
    ae_consistentEstimator_of_setLIntegral R hθHat_meas
      (fun s hs ↦ auxJointMeasure_disint_param_sample μ₂ Q R hs)
      (ae_of_all Q hθHat_cons)
  let g : (Ω₂ × Ω₁) × Θ → ℝ := fun p ↦ condDensity μ₂ f p.2 p.1.2 p.1.1
  have hg_meas : Measurable g :=
    (measurable_condDensity μ₂ hf_meas).comp
      (measurable_snd.prodMk
        ((measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_fst)))
  let Y : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
    fun q ↦ condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)
  have hY_int : Integrable Y μ₀ :=
    integrable_condDensity_auxJointMeasure ℕ μ₁ μ₂ Q R hf_meas hf_nonneg hR
  have hdoob := doob_condExp_ae_tendsto
    (measurable_auxProjTestSnd.prodMk measurable_auxProjTestFst)
    measurable_auxProjSample hθHat_meas hcons_ae hg_meas hY_int (EventuallyEq.rfl)
  have hdoob_L1 := doob_condExp_L1_tendsto
    (measurable_auxProjTestSnd.prodMk measurable_auxProjTestFst)
    measurable_auxProjSample hθHat_meas hcons_ae hg_meas hY_int (EventuallyEq.rfl)
  let ℱ := samplePrefixFiltration
    (fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ (auxProjTestSnd q, auxProjTestFst q))
    auxProjSample (measurable_auxProjTestSnd.prodMk measurable_auxProjTestFst)
    measurable_auxProjSample
  have hnat := auxJointMeasure_condExp_iSup_ae_eq μ₁ μ₂ Q R hf_meas hf_nonneg hR
  have hfin := auxJointMeasure_condExp_fin_ae_eq μ₁ μ₂ Q R hf_meas hf_nonneg hR
  refine ⟨?_, ?_, ?_⟩
  · exact hnat.symm.trans hdoob.2.1
  · filter_upwards [hdoob.2.2.1, ae_all_iff.mpr hfin] with q hlim hfin_q
    exact hlim.congr fun n ↦ hfin_q n
  · refine hdoob_L1.congr fun n ↦ ?_
    refine integral_congr_ae ?_
    filter_upwards [hfin n] with q hfin_q
    dsimp only [μ₀, Y, auxSampleFiltration] at hfin_q ⊢
    rw [hfin_q]

/-- **Theorem 1(c) (`arXiv:2206.12379v1`, line 351)**: for $Q$-almost every $\theta \in \Theta$,
the posterior predictive conditional density $(f^*_{n, x'_{(n)}})^{X_2 \mid X_1 = x_1}(t)$
converges to $f_\theta^{X_2 \mid X_1 = x_1}(t)$ as $n \to \infty$ for
$(\mu_2 \times (R_\theta^{\mathbb{N}} \times R_\theta))$-almost every $(t, x', x)$. -/
theorem tendsto_postPredCondDensity_ae_fibrewise
    [StandardBorelSpace Ω₁] [StandardBorelSpace Ω₂] [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (h_ident : Function.Injective R)
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x))) :
    ∀ᵐ θ ∂Q, ∀ᵐ r ∂(μ₂.prod ((iidSampleKernel ℕ R θ).prod (R θ))),
      Tendsto
        (fun n ↦ postPredCondDensity (Fin n) μ₂ Q R f
          (fun i : Fin n ↦ r.2.1 i) r.2.2.1 r.1)
        atTop
        (𝓝 (condDensity μ₂ f θ r.2.2.1 r.1)) := by
  let B : Set (Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ) :=
    {q | ¬ Tendsto
      (fun n ↦ postPredCondDensity (Fin n) μ₂ Q R f
        (auxProjSamplePrefix n q) (auxProjTestFst q) (auxProjTestSnd q))
      atTop
      (𝓝 (condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)))}
  have hB_meas : MeasurableSet B := by
    have h_eq : Bᶜ = ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n ≥ N,
        {q | |postPredCondDensity (Fin n) μ₂ Q R f
          (auxProjSamplePrefix n q) (auxProjTestFst q) (auxProjTestSnd q) -
          condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)| <
          (1 : ℝ) / (k + 1)} := by
      ext q
      simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not, Set.mem_iInter, Set.mem_iUnion,
        Metric.tendsto_atTop, Real.dist_eq]
      refine ⟨fun h k ↦ ?_, fun h ε hε ↦ ?_⟩
      · obtain ⟨N, hN⟩ := h ((1 : ℝ) / (k + 1)) (by positivity)
        exact ⟨N, fun n hn ↦ hN n hn⟩
      · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
        obtain ⟨N, hN⟩ := h k
        exact ⟨N, fun n hn ↦ (hN n hn).trans hk⟩
    rw [← compl_compl B, h_eq]
    refine (MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.biInter (Set.to_countable _) fun n _ ↦ ?_).compl
    refine measurableSet_lt
      (((measurable_postPredCondDensity (Fin n) μ₂ Q R hf_meas).comp
        ((measurable_auxProjSamplePrefix n).prodMk
          (measurable_auxProjTestFst.prodMk measurable_auxProjTestSnd))).sub
        ((measurable_condDensity μ₂ hf_meas).comp
          (measurable_auxProjParam.prodMk
            (measurable_auxProjTestFst.prodMk measurable_auxProjTestSnd)))).norm
      measurable_const
  have hB_null : auxJointMeasure ℕ μ₂ Q R B = 0 :=
    ae_iff.mp (doob_consistency_auxJointMeasure μ₁ μ₂ Q R h_ident hf_meas hf_nonneg hR).2.1
  have hdisint : auxJointMeasure ℕ μ₂ Q R B =
      ∫⁻ θ, (μ₂.prod ((iidSampleKernel ℕ R θ).prod (R θ)))
        {r : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) | (r.1, r.2.1, r.2.2, θ) ∈ B} ∂Q := by
    have hswap1 :
        ∫⁻ t : Ω₂, (extendedJointMeasure ℕ Q R) (Prod.mk t ⁻¹' B) ∂μ₂ =
        ∫⁻ p : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ,
          μ₂ {t : Ω₂ | (t, p) ∈ B} ∂(extendedJointMeasure ℕ Q R) := by
      trans ∫⁻ t : Ω₂, ∫⁻ p, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, p)
          ∂(extendedJointMeasure ℕ Q R) ∂μ₂
      · refine lintegral_congr fun t ↦ ?_
        exact (lintegral_indicator_one (measurable_prodMk_left hB_meas)).symm
      · rw [lintegral_lintegral_swap (f := fun t p ↦ B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, p))
          (measurable_const.indicator hB_meas).aemeasurable]
        refine lintegral_congr fun p ↦ ?_
        exact lintegral_indicator_one ((measurable_id.prodMk measurable_const) hB_meas)
    have hm_slice : Measurable
        (fun p : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ μ₂ {t : Ω₂ | (t, p) ∈ B}) := by
      have heq : (fun p : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦ μ₂ {t : Ω₂ | (t, p) ∈ B}) =
          fun p ↦ ∫⁻ t : Ω₂, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, p) ∂μ₂ := by
        ext p
        exact (lintegral_indicator_one ((measurable_id.prodMk measurable_const) hB_meas)).symm
      rw [heq]
      exact (measurable_const.indicator hB_meas).lintegral_prod_left'
    rw [auxJointMeasure_def, Measure.prod_apply hB_meas, hswap1,
      lintegral_extendedJointMeasure ℕ Q R hm_slice]
    refine lintegral_congr fun θ ↦ ?_
    have hslice_meas : MeasurableSet
        {r : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) | (r.1, r.2.1, r.2.2, θ) ∈ B} :=
      hB_meas.preimage (measurable_fst.prodMk
        ((measurable_fst.comp measurable_snd).prodMk
          ((measurable_snd.comp measurable_snd).prodMk measurable_const)))
    have hswap2 :
        ∫⁻ t : Ω₂, ((iidSampleKernel ℕ R θ).prod (R θ))
          (Prod.mk t ⁻¹' {r : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) | (r.1, r.2.1, r.2.2, θ) ∈ B}) ∂μ₂ =
        ∫⁻ z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂),
          μ₂ {t : Ω₂ | (t, z.1, z.2, θ) ∈ B} ∂((iidSampleKernel ℕ R θ).prod (R θ)) := by
      trans ∫⁻ t : Ω₂, ∫⁻ z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂),
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, z.1, z.2, θ)
          ∂((iidSampleKernel ℕ R θ).prod (R θ)) ∂μ₂
      · refine lintegral_congr fun t ↦ ?_
        exact (lintegral_indicator_one (measurable_prodMk_left hslice_meas)).symm
      · rw [lintegral_lintegral_swap
          (f := fun t (z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂)) ↦
            B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, z.1, z.2, θ))
          ((measurable_const.indicator hB_meas).comp
            (measurable_fst.prodMk
              ((measurable_fst.comp measurable_snd).prodMk
                ((measurable_snd.comp measurable_snd).prodMk measurable_const)))).aemeasurable]
        refine lintegral_congr fun z ↦ ?_
        exact lintegral_indicator_one ((measurable_id.prodMk measurable_const) hB_meas)
    have hm_z : AEMeasurable
        (fun z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦ μ₂ {t : Ω₂ | (t, z.1, z.2, θ) ∈ B})
        (((iidSampleKernel ℕ R θ).prod (R θ))) :=
      (hm_slice.comp (measurable_fst.prodMk
        (measurable_snd.prodMk measurable_const))).aemeasurable
    rw [Measure.prod_apply hslice_meas, hswap2, lintegral_prod _ hm_z]
  rw [hdisint] at hB_null
  have hae_θ : (fun θ ↦ (μ₂.prod ((iidSampleKernel ℕ R θ).prod (R θ)))
      {r : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) | (r.1, r.2.1, r.2.2, θ) ∈ B}) =ᵐ[Q] 0 := by
    have h_eq :
        (fun θ ↦ (μ₂.prod ((iidSampleKernel ℕ R θ).prod (R θ)))
          {r : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) | (r.1, r.2.1, r.2.2, θ) ∈ B}) =
        fun θ ↦ ∫⁻ z, μ₂ {t : Ω₂ | (t, z.1, z.2, θ) ∈ B}
          ∂((iidSampleKernel ℕ R ×ₖ R) θ) := by
      ext θ
      have hslice_meas : MeasurableSet
          {r : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) | (r.1, r.2.1, r.2.2, θ) ∈ B} :=
        hB_meas.preimage (measurable_fst.prodMk
          ((measurable_fst.comp measurable_snd).prodMk
            ((measurable_snd.comp measurable_snd).prodMk measurable_const)))
      rw [Measure.prod_apply hslice_meas, Kernel.prod_apply]
      trans ∫⁻ t : Ω₂, ∫⁻ z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂),
          B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, z.1, z.2, θ)
          ∂((iidSampleKernel ℕ R θ).prod (R θ)) ∂μ₂
      · refine lintegral_congr fun t ↦ ?_
        exact (lintegral_indicator_one (measurable_prodMk_left hslice_meas)).symm
      · rw [lintegral_lintegral_swap
          (f := fun t (z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂)) ↦
            B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, z.1, z.2, θ))
          ((measurable_const.indicator hB_meas).comp
            (measurable_fst.prodMk
              ((measurable_fst.comp measurable_snd).prodMk
                ((measurable_snd.comp measurable_snd).prodMk measurable_const)))).aemeasurable]
        refine lintegral_congr fun z ↦ ?_
        exact lintegral_indicator_one ((measurable_id.prodMk measurable_const) hB_meas)
    refine (lintegral_eq_zero_iff ?_).mp hB_null
    rw [h_eq]
    have hm_uncurry : Measurable
        (Function.uncurry fun (θ : Θ) (z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂)) ↦
          μ₂ {t : Ω₂ | (t, z.1, z.2, θ) ∈ B}) := by
      have heq :
          (Function.uncurry fun (θ : Θ) (z : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂)) ↦
            μ₂ {t : Ω₂ | (t, z.1, z.2, θ) ∈ B}) =
          fun q : Θ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) ↦
            ∫⁻ t : Ω₂, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) (t, q.2.1, q.2.2, q.1) ∂μ₂ := by
        ext q
        exact (lintegral_indicator_one ((measurable_id.prodMk measurable_const) hB_meas)).symm
      rw [heq]
      exact ((measurable_const.indicator hB_meas).comp
        (measurable_fst.prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
            ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
              (measurable_fst.comp measurable_snd))))).lintegral_prod_left'
    exact hm_uncurry.lintegral_kernel_prod_right'
  filter_upwards [hae_θ] with θ hθ
  rw [ae_iff]
  exact hθ

private lemma ae_extendedJoint_trueCondDensity_integrable_and_integral_one
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x))) :
    ∀ᵐ p ∂(extendedJointMeasure ℕ Q R),
      Integrable (fun t ↦ condDensity μ₂ f (projParam p) (projTestFst p) t) μ₂ ∧
        ∫ t, condDensity μ₂ f (projParam p) (projTestFst p) t ∂μ₂ = 1 := by
  have hmap_param_x1 :
      (extendedJointMeasure ℕ Q R).map (fun p ↦ (projParam p, projTestFst p)) =
        Q ⊗ₘ Kernel.map R Prod.fst := by
    refine Measure.ext_prod fun {T} {A₁} hT hA₁ ↦ ?_
    rw [Measure.map_apply (measurable_projParam.prodMk measurable_projTestFst) (hT.prod hA₁),
      Measure.compProd_apply_prod hT hA₁]
    have hpre : (fun p : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (projParam p, projTestFst p)) ⁻¹' (T ×ˢ A₁) =
        (Set.univ : Set (ℕ → Ω₁ × Ω₂)) ×ˢ (A₁ ×ˢ Set.univ) ×ˢ T := by
      ext p; simp; tauto
    have hpre1 : (Prod.fst : Ω₁ × Ω₂ → Ω₁) ⁻¹' A₁ = A₁ ×ˢ Set.univ := by ext x; simp
    rw [hpre, extendedJointMeasure_prod ℕ Q R MeasurableSet.univ (hA₁.prod MeasurableSet.univ) hT]
    refine lintegral_congr fun θ ↦ ?_
    rw [measure_univ, mul_one, Kernel.map_apply' R measurable_fst θ hA₁, hpre1]
  have hae_compProd : ∀ᵐ r ∂(Q ⊗ₘ Kernel.map R Prod.fst),
      Integrable (fun t ↦ condDensity μ₂ f r.1 r.2 t) μ₂ ∧
        ∫ t, condDensity μ₂ f r.1 r.2 t ∂μ₂ = 1 := by
    rw [Measure.ae_compProd_iff]
    · refine ae_of_all Q fun θ ↦ ?_
      have hR_θ : (Kernel.map R Prod.fst) θ =
          ((μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x))).map Prod.fst := by
        rw [Kernel.map_apply _ measurable_fst, hR θ]
      rw [hR_θ]
      have hmeas_θ : Measurable (f θ) := hf_meas.comp (measurable_const.prodMk measurable_id)
      have hint_θ : Integrable (f θ) (μ₁.prod μ₂) := by
        refine ⟨hmeas_θ.aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (hf_nonneg θ))]
        have huniv := congr_arg (fun ν : Measure (Ω₁ × Ω₂) ↦ ν Set.univ) (hR θ)
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
        rw [← huniv]; exact measure_lt_top _ _
      filter_upwards [ae_map_fst_withDensity_pos μ₁ μ₂ hmeas_θ (hf_nonneg θ) hint_θ]
        with x₁ ⟨_, _, hdiv_int, hone⟩
      exact ⟨hdiv_int, hone⟩
    · have hm_int : Measurable (fun r : Θ × Ω₁ ↦
          ∫⁻ t, ENNReal.ofReal (|condDensity μ₂ f r.1 r.2 t|) ∂μ₂) :=
        (ENNReal.measurable_ofReal.comp
          ((measurable_condDensity μ₂ hf_meas).comp
            ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_snd.comp measurable_fst).prodMk
                measurable_snd))).norm).lintegral_prod_right'
      have hm_val : Measurable (fun r : Θ × Ω₁ ↦
          ∫ t, condDensity μ₂ f r.1 r.2 t ∂μ₂) :=
        ((measurable_condDensity μ₂ hf_meas).comp
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk
              measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
      have hset : {r : Θ × Ω₁ |
          Integrable (fun t ↦ condDensity μ₂ f r.1 r.2 t) μ₂ ∧
            ∫ t, condDensity μ₂ f r.1 r.2 t ∂μ₂ = 1} =
        {r : Θ × Ω₁ | ∫⁻ t, ENNReal.ofReal (|condDensity μ₂ f r.1 r.2 t|) ∂μ₂ < ⊤} ∩
          {r : Θ × Ω₁ | ∫ t, condDensity μ₂ f r.1 r.2 t ∂μ₂ = 1} := by
        ext r
        simp only [mem_ofPred_eq, mem_inter_iff, Integrable, HasFiniteIntegral]
        have hm_r : AEStronglyMeasurable (fun t ↦ condDensity μ₂ f r.1 r.2 t) μ₂ :=
          ((measurable_condDensity μ₂ hf_meas).comp
            (measurable_const.prodMk (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        simp only [hm_r, true_and, Real.eNorm_eq_ofReal_abs]
      rw [hset]
      exact (measurableSet_lt hm_int measurable_const).inter
        (measurableSet_eq_fun hm_val measurable_const)
  refine ae_of_ae_map (p := fun r : Θ × Ω₁ ↦
      Integrable (fun t ↦ condDensity μ₂ f r.1 r.2 t) μ₂ ∧
        ∫ t, condDensity μ₂ f r.1 r.2 t ∂μ₂ = 1)
    (measurable_projParam.prodMk measurable_projTestFst).aemeasurable ?_
  rw [hmap_param_x1]
  exact hae_compProd

private lemma ae_extendedJoint_postPredCondDensity_integrable_and_integral_one
    (n : ℕ) [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x))) :
    ∀ᵐ p ∂(extendedJointMeasure ℕ Q R),
      Integrable (fun t ↦ postPredCondDensity (Fin n) μ₂ Q R f
        (projSamplePrefix n p) (projTestFst p) t) μ₂ ∧
        ∫ t, postPredCondDensity (Fin n) μ₂ Q R f
          (projSamplePrefix n p) (projTestFst p) t ∂μ₂ = 1 := by
  have hmap_pref_x1 :
      (extendedJointMeasure ℕ Q R).map (fun p ↦ (projSamplePrefix n p, projTestFst p)) =
        samplePriorPredictive (Fin n) Q R ⊗ₘ
          Kernel.map (samplePosteriorPredictive (Fin n) Q R) Prod.fst := by
    refine Measure.ext_prod fun {A'} {A₁} hA' hA₁ ↦ ?_
    rw [map_prefix_testFst_extendedJointMeasure n Q R,
      Measure.map_apply ((measurable_projSampleFinPrefix n).prodMk measurable_projTestFst)
        (hA'.prod hA₁),
      Measure.compProd_apply_prod hA' hA₁]
    have hpre : (fun p : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (projSampleFinPrefix n p, projTestFst p)) ⁻¹' (A' ×ˢ A₁) =
        (fun p : (Fin n → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
          (projSample p, projTest p)) ⁻¹' (A' ×ˢ (A₁ ×ˢ Set.univ)) := by
      ext p; simp
    have hpre1 : (Prod.fst : Ω₁ × Ω₂ → Ω₁) ⁻¹' A₁ = A₁ ×ˢ Set.univ := by ext x; simp
    rw [hpre,
      ← Measure.map_apply (measurable_projSample.prodMk measurable_projTest)
        (hA'.prod (hA₁.prod MeasurableSet.univ)),
      map_projSample_projTest_extendedJointMeasure,
      Measure.compProd_apply_prod hA' (hA₁.prod MeasurableSet.univ)]
    refine setLIntegral_congr_fun hA' fun x' _ ↦ ?_
    rw [Kernel.map_apply' (samplePosteriorPredictive (Fin n) Q R) measurable_fst x' hA₁, hpre1]
  have hae_compProd : ∀ᵐ r ∂(samplePriorPredictive (Fin n) Q R ⊗ₘ
        Kernel.map (samplePosteriorPredictive (Fin n) Q R) Prod.fst),
      Integrable (fun t ↦ postPredCondDensity (Fin n) μ₂ Q R f r.1 r.2 t) μ₂ ∧
        ∫ t, postPredCondDensity (Fin n) μ₂ Q R f r.1 r.2 t ∂μ₂ = 1 := by
    rw [Measure.ae_compProd_iff]
    · refine ae_of_all _ fun x' ↦ ?_
      have hPP_x' : (Kernel.map (samplePosteriorPredictive (Fin n) Q R) Prod.fst) x' =
          ((μ₁.prod μ₂).withDensity
            (fun x ↦ ENNReal.ofReal (postPredDensity (Fin n) Q R f x' x))).map Prod.fst := by
        rw [Kernel.map_apply _ measurable_fst,
          samplePosteriorPredictive_eq_withDensity (Fin n) Q R μ₁ μ₂ hf_meas hf_nonneg hR x']
      rw [hPP_x']
      have hmeas_x' : Measurable (postPredDensity (Fin n) Q R f x') :=
        (measurable_uncurry_postPredDensity (Fin n) Q R hf_meas).comp
          (measurable_const.prodMk measurable_id)
      have hint_x' := integrable_postPredDensity (Fin n) Q R μ₁ μ₂ hf_meas hf_nonneg hR x'
      filter_upwards [ae_map_fst_withDensity_pos μ₁ μ₂ hmeas_x'
        (postPredDensity_nonneg (Fin n) Q R hf_nonneg x') hint_x']
        with x₁ ⟨_, _, hdiv_int, hone⟩
      exact ⟨hdiv_int, hone⟩
    · have hm_int : Measurable (fun r : (Fin n → Ω₁ × Ω₂) × Ω₁ ↦
          ∫⁻ t, ENNReal.ofReal (|postPredCondDensity (Fin n) μ₂ Q R f r.1 r.2 t|) ∂μ₂) :=
        (ENNReal.measurable_ofReal.comp
          ((measurable_postPredCondDensity (Fin n) μ₂ Q R hf_meas).comp
            ((measurable_fst.comp measurable_fst).prodMk
              ((measurable_snd.comp measurable_fst).prodMk
                measurable_snd))).norm).lintegral_prod_right'
      have hm_val : Measurable (fun r : (Fin n → Ω₁ × Ω₂) × Ω₁ ↦
          ∫ t, postPredCondDensity (Fin n) μ₂ Q R f r.1 r.2 t ∂μ₂) :=
        ((measurable_postPredCondDensity (Fin n) μ₂ Q R hf_meas).comp
          ((measurable_fst.comp measurable_fst).prodMk
            ((measurable_snd.comp measurable_fst).prodMk
              measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
      have hset : {r : (Fin n → Ω₁ × Ω₂) × Ω₁ |
          Integrable (fun t ↦ postPredCondDensity (Fin n) μ₂ Q R f r.1 r.2 t) μ₂ ∧
            ∫ t, postPredCondDensity (Fin n) μ₂ Q R f r.1 r.2 t ∂μ₂ = 1} =
        {r : (Fin n → Ω₁ × Ω₂) × Ω₁ |
          ∫⁻ t, ENNReal.ofReal (|postPredCondDensity (Fin n) μ₂ Q R f r.1 r.2 t|) ∂μ₂ < ⊤} ∩
          {r : (Fin n → Ω₁ × Ω₂) × Ω₁ |
          ∫ t, postPredCondDensity (Fin n) μ₂ Q R f r.1 r.2 t ∂μ₂ = 1} := by
        ext r
        simp only [mem_ofPred_eq, mem_inter_iff, Integrable, HasFiniteIntegral]
        have hm_r : AEStronglyMeasurable
            (fun t ↦ postPredCondDensity (Fin n) μ₂ Q R f r.1 r.2 t) μ₂ :=
          ((measurable_postPredCondDensity (Fin n) μ₂ Q R hf_meas).comp
            (measurable_const.prodMk
              (measurable_const.prodMk measurable_id))).aestronglyMeasurable
        simp only [hm_r, true_and, Real.eNorm_eq_ofReal_abs]
      rw [hset]
      exact (measurableSet_lt hm_int measurable_const).inter
        (measurableSet_eq_fun hm_val measurable_const)
  refine ae_of_ae_map (p := fun r : (Fin n → Ω₁ × Ω₂) × Ω₁ ↦
      Integrable (fun t ↦ postPredCondDensity (Fin n) μ₂ Q R f r.1 r.2 t) μ₂ ∧
        ∫ t, postPredCondDensity (Fin n) μ₂ Q R f r.1 r.2 t ∂μ₂ = 1)
    ((measurable_projSamplePrefix n).prodMk measurable_projTestFst).aemeasurable ?_
  rw [hmap_pref_x1]
  exact hae_compProd

/-- **Equations (12), (5), (13), and (4) (`arXiv:2206.12379v1`, lines 202–236 and 320–334)**:
under `extendedJointMeasure ℕ Q R` (and equivalently at each $n$ under
`extendedJointMeasure (Fin n) Q R`), for a probability measure $\mu_2$:
1. **(Eq. 12)** Expected $L^1(\mu_2)$ error of $(f^*_{n, x'_{(n)}})^{X_2 \mid X_1 = x_1}$
   tends to $0$;
2. **(Eq. 5)** Expected squared $L^1(\mu_2)$ error tends to $0$;
3. **(Eq. 13)** Expected total variation error (`tvDist`, equivalently the eventwise supremum over
   $A_2 \in \mathcal{A}_2$) tends to $0$;
4. **(Eq. 4)** Expected squared total variation error tends to $0$. -/
theorem tendsto_postPredCondDensity_risks_prob
    [StandardBorelSpace Ω₁] [StandardBorelSpace Ω₂] [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [IsProbabilityMeasure μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (h_ident : Function.Injective R)
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x))) :
    let extJ := extendedJointMeasure ℕ Q R
    let L1Err : ℕ → (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ := fun n p ↦
      ∫ t, |postPredCondDensity (Fin n) μ₂ Q R f
        (projSamplePrefix n p) (projTestFst p) t -
        condDensity μ₂ f (projParam p) (projTestFst p) t| ∂μ₂
    let tvErr : ℕ → (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ := fun n p ↦
      ⨆ (A₂ : Set Ω₂) (_ : MeasurableSet A₂),
        |postPredCondEventProb (Fin n) μ₂ Q R f A₂ (projSamplePrefix n p) (projTestFst p) -
          trueCondEventProb μ₂ f A₂ (projParam p) (projTestFst p)|
    Tendsto (fun n ↦ ∫ p, L1Err n p ∂extJ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ p, (L1Err n p) ^ 2 ∂extJ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ p, tvErr n p ∂extJ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ p, (tvErr n p) ^ 2 ∂extJ) atTop (𝓝 0) := by
  intro extJ L1Err tvErr
  have hL1_aux := (doob_consistency_auxJointMeasure μ₁ μ₂ Q R h_ident hf_meas hf_nonneg hR).2.2
  have hdiff_int : ∀ n : ℕ, Integrable
      (fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
        |postPredCondDensity (Fin n) μ₂ Q R f
          (auxProjSamplePrefix n q) (auxProjTestFst q) (auxProjTestSnd q) -
          condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)|)
      (auxJointMeasure ℕ μ₂ Q R) := by
    intro n
    let μ₀ := auxJointMeasure ℕ μ₂ Q R
    let Y : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ :=
      fun q ↦ condDensity μ₂ f (auxProjParam q) (auxProjTestFst q) (auxProjTestSnd q)
    let m_n := MeasurableSpace.comap
      (fun q : Ω₂ × (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ ↦
        (auxProjTestSnd q, auxProjSamplePrefix n q, auxProjTestFst q))
      (inferInstance : MeasurableSpace (Ω₂ × (Fin n → Ω₁ × Ω₂) × Ω₁))
    have hY_int : Integrable Y μ₀ :=
      integrable_condDensity_auxJointMeasure ℕ μ₁ μ₂ Q R hf_meas hf_nonneg hR
    have hce_n := lemma1_fin_condExp_ae_eq n μ₁ μ₂ Q R hf_meas hf_nonneg hR
    have hfin_int : Integrable
        (fun q ↦ postPredCondDensity (Fin n) μ₂ Q R f
          (auxProjSamplePrefix n q) (auxProjTestFst q) (auxProjTestSnd q)) μ₀ :=
      (integrable_condExp (m := m_n)).congr hce_n
    exact (hfin_int.sub hY_int).abs
  have hL1_ext : Tendsto (fun n ↦ ∫ p, L1Err n p ∂extJ) atTop (𝓝 0) := by
    refine hL1_aux.congr fun n ↦ ?_
    rw [auxJointMeasure_def, integral_prod _ (hdiff_int n), integral_integral_swap (hdiff_int n)]
    rfl
  have hL1_int_ext : ∀ n : ℕ, Integrable (L1Err n) extJ := fun n ↦
    (hdiff_int n).integral_prod_right
  have hL1_bdd : ∀ n : ℕ, ∀ᵐ p ∂extJ, |L1Err n p| ≤ 2 := by
    intro n
    filter_upwards [ae_extendedJoint_trueCondDensity_integrable_and_integral_one
        μ₁ μ₂ Q R hf_meas hf_nonneg hR,
      ae_extendedJoint_postPredCondDensity_integrable_and_integral_one
        n μ₁ μ₂ Q R hf_meas hf_nonneg hR] with p ⟨ht_int, ht_one⟩ ⟨hp_int, hp_one⟩
    have hnn : 0 ≤ L1Err n p := integral_nonneg fun _ ↦ abs_nonneg _
    rw [abs_of_nonneg hnn]
    calc
      L1Err n p
        ≤ ∫ t, (postPredCondDensity (Fin n) μ₂ Q R f
              (projSamplePrefix n p) (projTestFst p) t +
            condDensity μ₂ f (projParam p) (projTestFst p) t) ∂μ₂ := by
          refine integral_mono (hp_int.sub ht_int).abs (hp_int.add ht_int) fun t ↦ ?_
          calc
            |postPredCondDensity (Fin n) μ₂ Q R f (projSamplePrefix n p) (projTestFst p) t -
                condDensity μ₂ f (projParam p) (projTestFst p) t|
              ≤ |postPredCondDensity (Fin n) μ₂ Q R f (projSamplePrefix n p) (projTestFst p) t| +
                  |condDensity μ₂ f (projParam p) (projTestFst p) t| := abs_sub _ _
            _ = postPredCondDensity (Fin n) μ₂ Q R f (projSamplePrefix n p) (projTestFst p) t +
                  condDensity μ₂ f (projParam p) (projTestFst p) t := by
                rw [abs_of_nonneg (postPredCondDensity_nonneg (Fin n) μ₂ Q R hf_nonneg _ _ _),
                  abs_of_nonneg (condDensity_nonneg μ₂ hf_nonneg _ _ _)]
      _ = 2 := by rw [integral_add hp_int ht_int, hp_one, ht_one]; norm_num
  have hsq_L1 := tendsto_integral_sq_of_tendsto_integral_abs hL1_int_ext hL1_bdd
    (hL1_ext.congr fun n ↦ integral_congr_ae (ae_of_all _ fun p ↦
      (abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)).symm))
  have htv_eq : ∀ n : ℕ, ∀ᵐ p ∂extJ, tvErr n p = (1 / 2 : ℝ) * L1Err n p := by
    intro n
    filter_upwards [ae_extendedJoint_trueCondDensity_integrable_and_integral_one
        μ₁ μ₂ Q R hf_meas hf_nonneg hR,
      ae_extendedJoint_postPredCondDensity_integrable_and_integral_one
        n μ₁ μ₂ Q R hf_meas hf_nonneg hR] with p ⟨ht_int, ht_one⟩ ⟨hp_int, hp_one⟩
    have hprob_eq : ∀ (A₂ : Set Ω₂) (hA₂ : MeasurableSet A₂),
        postPredCondEventProb (Fin n) μ₂ Q R f A₂ (projSamplePrefix n p) (projTestFst p) =
          (μ₂.withDensity fun t ↦ ENNReal.ofReal (postPredCondDensity (Fin n) μ₂ Q R f
            (projSamplePrefix n p) (projTestFst p) t)).real A₂ ∧
        trueCondEventProb μ₂ f A₂ (projParam p) (projTestFst p) =
          (μ₂.withDensity fun t ↦ ENNReal.ofReal
            (condDensity μ₂ f (projParam p) (projTestFst p) t)).real A₂ := by
      intro A₂ hA₂
      refine ⟨?_, ?_⟩
      · rw [postPredCondEventProb_def, withDensity_real_apply _ hA₂,
          ← ofReal_integral_eq_lintegral_ofReal hp_int.integrableOn
            (ae_of_all _ fun _ ↦ postPredCondDensity_nonneg (Fin n) μ₂ Q R hf_nonneg _ _ _),
          ENNReal.toReal_ofReal (setIntegral_nonneg hA₂ fun _ _ ↦
            postPredCondDensity_nonneg (Fin n) μ₂ Q R hf_nonneg _ _ _)]
      · rw [trueCondEventProb_def, withDensity_real_apply _ hA₂,
          ← ofReal_integral_eq_lintegral_ofReal ht_int.integrableOn
            (ae_of_all _ fun _ ↦ condDensity_nonneg μ₂ hf_nonneg _ _ _),
          ENNReal.toReal_ofReal (setIntegral_nonneg hA₂ fun _ _ ↦
            condDensity_nonneg μ₂ hf_nonneg _ _ _)]
    have hsup_eq : tvErr n p =
        ⨆ (A₂ : Set Ω₂) (_ : MeasurableSet A₂),
          |(μ₂.withDensity fun t ↦ ENNReal.ofReal (postPredCondDensity (Fin n) μ₂ Q R f
              (projSamplePrefix n p) (projTestFst p) t)).real A₂ -
            (μ₂.withDensity fun t ↦ ENNReal.ofReal
              (condDensity μ₂ f (projParam p) (projTestFst p) t)).real A₂| := by
      refine iSup_congr fun A₂ ↦ iSup_congr fun hA₂ ↦ ?_
      rw [(hprob_eq A₂ hA₂).1, (hprob_eq A₂ hA₂).2]
    rw [hsup_eq]
    exact iSup_abs_withDensity_ofReal_sub_eq_half_integral μ₂
      (fun _ ↦ postPredCondDensity_nonneg (Fin n) μ₂ Q R hf_nonneg _ _ _)
      (fun _ ↦ condDensity_nonneg μ₂ hf_nonneg _ _ _) hp_int ht_int hp_one ht_one
  have htv_tendsto : Tendsto (fun n ↦ ∫ p, tvErr n p ∂extJ) atTop (𝓝 0) := by
    have hhalf : Tendsto (fun n ↦ (1 / 2 : ℝ) * ∫ p, L1Err n p ∂extJ) atTop (𝓝 0) := by
      simpa using hL1_ext.const_mul (1 / 2 : ℝ)
    refine hhalf.congr fun n ↦ ?_
    rw [← integral_const_mul]
    exact integral_congr_ae ((htv_eq n).mono fun p hp ↦ hp.symm)
  have hsq_tv_tendsto : Tendsto (fun n ↦ ∫ p, (tvErr n p) ^ 2 ∂extJ) atTop (𝓝 0) := by
    have hquarter : Tendsto (fun n ↦ (1 / 4 : ℝ) * ∫ p, (L1Err n p) ^ 2 ∂extJ) atTop (𝓝 0) := by
      simpa using hsq_L1.2.const_mul (1 / 4 : ℝ)
    refine hquarter.congr fun n ↦ ?_
    rw [← integral_const_mul]
    refine integral_congr_ae ((htv_eq n).mono fun p hp ↦ ?_)
    dsimp only
    rw [hp]
    ring
  exact ⟨hL1_ext, hsq_L1.2, htv_tendsto, hsq_tv_tendsto⟩

/-- **Theorem 1 (`arXiv:2206.12379v1`, lines 339–356)**: for **arbitrary nonzero $\sigma$-finite**
measures $\mu_1$ and $\mu_2$, standard Borel spaces $(\Omega_1, \mathcal{A}_1)$,
$(\Omega_2, \mathcal{A}_2)$, and $(\Theta, \mathcal{T})$ ($\Theta$ nonempty), a jointly measurable
likelihood $f_\theta(x_1, x_2) = \frac{\mathrm{d}R_\theta}{\mathrm{d}(\mu_1 \times \mu_2)}(x_1,
x_2)$, and an identifiable statistical model $\{R_\theta : \theta \in \Theta\}$:
- **(a)** the $L^1$ and squared-$L^1$ risks of the Bayes conditional density estimator
  $(f^*_{n, x'_{(n)}})^{X_2 \mid X_1 = x_1}$ converge to $0$ as $n \to \infty$
  (Equations (12) and (5));
- **(b)** the total variation and squared total variation risks of the Bayes conditional
  distribution estimator converge to $0$ as $n \to \infty$ (Equations (13) and (4));
- **(c)** $(f^*_{n, x'_{(n)}})^{X_2 \mid X_1 = x_1}(t) \to f_\theta^{X_2 \mid X_1 = x_1}(t)$
  $(\mu_2 \times (R_\theta^{\mathbb{N}} \times R_\theta))$-almost everywhere for $Q$-almost every
  $\theta \in \Theta$. -/
theorem theorem_1_consistency
    [StandardBorelSpace Ω₁] [StandardBorelSpace Ω₂] [StandardBorelSpace Θ] [Nonempty Θ]
    (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [SigmaFinite μ₁] [SigmaFinite μ₂] [NeZero μ₂]
    (Q : Measure Θ) [IsProbabilityMeasure Q] (R : Kernel Θ (Ω₁ × Ω₂)) [IsMarkovKernel R]
    (h_ident : Function.Injective R)
    {f : Θ → Ω₁ × Ω₂ → ℝ} (hf_meas : Measurable (Function.uncurry f))
    (hf_nonneg : ∀ θ x, 0 ≤ f θ x)
    (hR : ∀ θ, R θ = (μ₁.prod μ₂).withDensity (fun x ↦ ENNReal.ofReal (f θ x))) :
    let extJ := extendedJointMeasure ℕ Q R
    let L1Err : ℕ → (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ := fun n p ↦
      ∫ t, |postPredCondDensity (Fin n) μ₂ Q R f
        (projSamplePrefix n p) (projTestFst p) t -
        condDensity μ₂ f (projParam p) (projTestFst p) t| ∂μ₂
    let tvErr : ℕ → (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ → ℝ := fun n p ↦
      ⨆ (A₂ : Set Ω₂) (_ : MeasurableSet A₂),
        |postPredCondEventProb (Fin n) μ₂ Q R f A₂ (projSamplePrefix n p) (projTestFst p) -
          trueCondEventProb μ₂ f A₂ (projParam p) (projTestFst p)|
    (Tendsto (fun n ↦ ∫ p, L1Err n p ∂extJ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ p, (L1Err n p) ^ 2 ∂extJ) atTop (𝓝 0)) ∧
    (Tendsto (fun n ↦ ∫ p, tvErr n p ∂extJ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ p, (tvErr n p) ^ 2 ∂extJ) atTop (𝓝 0)) ∧
    (∀ᵐ θ ∂Q, ∀ᵐ r ∂(μ₂.prod ((iidSampleKernel ℕ R θ).prod (R θ))),
      Tendsto
        (fun n ↦ postPredCondDensity (Fin n) μ₂ Q R f
          (fun i : Fin n ↦ r.2.1 i) r.2.2.1 r.1)
        atTop
        (𝓝 (condDensity μ₂ f θ r.2.2.1 r.1))) := by
  intro extJ L1Err tvErr
  obtain ⟨w, hw_meas, hw_pos, _, _, hw_prob⟩ := exists_pos_density_isProbabilityMeasure μ₂
  let μ'₂ : Measure Ω₂ := μ₂.withDensity (fun t ↦ ENNReal.ofReal (w t))
  let f' : Θ → Ω₁ × Ω₂ → ℝ := fun θ x ↦ f θ x / w x.2
  have hf'_meas : Measurable (Function.uncurry f') :=
    hf_meas.div (hw_meas.comp (measurable_snd.comp measurable_snd))
  have hf'_nonneg : ∀ θ x, 0 ≤ f' θ x := fun θ x ↦
    div_nonneg (hf_nonneg θ x) (hw_pos x.2).le
  have hR' : ∀ θ, R θ = (μ₁.prod μ'₂).withDensity (fun x ↦ ENNReal.ofReal (f' θ x)) := by
    intro θ
    have hrew :
        (fun x : Ω₁ × Ω₂ ↦ ENNReal.ofReal (f' θ x)) =
        (fun z : Ω₁ × Ω₂ ↦
          ENNReal.ofReal ((Function.uncurry f ∘ fun a : Ω₁ × Ω₂ ↦ (θ, id a)) z / w z.2)) := rfl
    rw [hrew, withDensity_prod_withDensity_right_div μ₁ μ₂ hw_meas hw_pos
      (hf_meas.comp (measurable_const.prodMk measurable_id)), hR θ]
    rfl
  have hL1_eq : ∀ (n : ℕ) (p : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ),
      (∫ t, |postPredCondDensity (Fin n) μ'₂ Q R f'
          (projSamplePrefix n p) (projTestFst p) t -
          condDensity μ'₂ f' (projParam p) (projTestFst p) t| ∂μ'₂) =
        L1Err n p := by
    intro n p
    dsimp only [L1Err]
    have hres_pp : ∀ t : Ω₂,
        postPredCondDensity (Fin n) μ'₂ Q R f' (projSamplePrefix n p) (projTestFst p) t =
          postPredCondDensity (Fin n) μ₂ Q R f (projSamplePrefix n p) (projTestFst p) t / w t :=
      fun t ↦ (postPredCondDensity_rescaled_eq (Fin n) μ₂ hw_meas hw_pos Q R f
        (projSamplePrefix n p) (projTestFst p) t).2
    have hres_cd : ∀ t : Ω₂,
        condDensity μ'₂ f' (projParam p) (projTestFst p) t =
          condDensity μ₂ f (projParam p) (projTestFst p) t / w t :=
      fun t ↦ (condDensity_rescaled_ae_eq μ₂ hw_meas hw_pos f
        (projParam p) (projTestFst p) t).2
    simp_rw [hres_pp, hres_cd]
    exact integral_abs_div_sub_div_withDensity μ₂ hw_meas hw_pos _ _
  have htv_eq : ∀ (n : ℕ) (p : (ℕ → Ω₁ × Ω₂) × (Ω₁ × Ω₂) × Θ),
      (⨆ (A₂ : Set Ω₂) (_ : MeasurableSet A₂),
        |postPredCondEventProb (Fin n) μ'₂ Q R f' A₂ (projSamplePrefix n p) (projTestFst p) -
          trueCondEventProb μ'₂ f' A₂ (projParam p) (projTestFst p)|) =
        tvErr n p := by
    intro n p
    dsimp only [tvErr]
    refine iSup_congr fun A₂ ↦ iSup_congr fun hA₂ ↦ ?_
    have hpp_prob :
        postPredCondEventProb (Fin n) μ'₂ Q R f' A₂ (projSamplePrefix n p) (projTestFst p) =
          postPredCondEventProb (Fin n) μ₂ Q R f A₂ (projSamplePrefix n p) (projTestFst p) := by
      rw [postPredCondEventProb_def, postPredCondEventProb_def,
        ← integral_indicator hA₂, ← integral_indicator hA₂]
      dsimp only [μ'₂]
      rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases ht : t ∈ A₂
      · simp only [Set.indicator_of_mem ht, ENNReal.toReal_ofReal (hw_pos t).le, smul_eq_mul]
        have hres := (postPredCondDensity_rescaled_eq (Fin n) μ₂ hw_meas hw_pos Q R f
          (projSamplePrefix n p) (projTestFst p) t).2
        rw [hres, mul_div_cancel₀ _ (hw_pos t).ne']
      · simp [ht]
    have hcd_prob :
        trueCondEventProb μ'₂ f' A₂ (projParam p) (projTestFst p) =
          trueCondEventProb μ₂ f A₂ (projParam p) (projTestFst p) := by
      rw [trueCondEventProb_def, trueCondEventProb_def,
        ← integral_indicator hA₂, ← integral_indicator hA₂]
      dsimp only [μ'₂]
      rw [integral_withDensity_eq_integral_toReal_smul hw_meas.ennreal_ofReal
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      by_cases ht : t ∈ A₂
      · simp only [Set.indicator_of_mem ht, ENNReal.toReal_ofReal (hw_pos t).le, smul_eq_mul]
        have hres := (condDensity_rescaled_ae_eq μ₂ hw_meas hw_pos f
          (projParam p) (projTestFst p) t).2
        rw [hres, mul_div_cancel₀ _ (hw_pos t).ne']
      · simp [ht]
    rw [hpp_prob, hcd_prob]
  have hprob := tendsto_postPredCondDensity_risks_prob μ₁ μ'₂ Q R h_ident hf'_meas hf'_nonneg hR'
  have hae_fib :=
    tendsto_postPredCondDensity_ae_fibrewise μ₁ μ'₂ Q R h_ident hf'_meas hf'_nonneg hR'
  refine ⟨⟨hprob.1.congr fun n ↦ integral_congr_ae (ae_of_all _ fun p ↦ hL1_eq n p),
      hprob.2.1.congr fun n ↦ integral_congr_ae (ae_of_all _ fun p ↦ by
        dsimp only; rw [hL1_eq n p])⟩,
    ⟨hprob.2.2.1.congr fun n ↦ integral_congr_ae (ae_of_all _ fun p ↦ htv_eq n p),
      hprob.2.2.2.congr fun n ↦ integral_congr_ae (ae_of_all _ fun p ↦ by
        dsimp only; rw [htv_eq n p])⟩, ?_⟩
  filter_upwards [hae_fib] with θ hθ
  rw [prod_ae_eq_withDensity_ofReal_left μ₂ ((iidSampleKernel ℕ R θ).prod (R θ)) hw_meas hw_pos]
    at hθ
  filter_upwards [hθ] with r hr
  have hres_seq : ∀ n : ℕ,
      postPredCondDensity (Fin n) μ'₂ Q R f' (fun i : Fin n ↦ r.2.1 i) r.2.2.1 r.1 =
        postPredCondDensity (Fin n) μ₂ Q R f (fun i : Fin n ↦ r.2.1 i) r.2.2.1 r.1 / w r.1 :=
    fun n ↦ (postPredCondDensity_rescaled_eq (Fin n) μ₂ hw_meas hw_pos Q R f
      (fun i : Fin n ↦ r.2.1 i) r.2.2.1 r.1).2
  have hres_lim :
      condDensity μ'₂ f' θ r.2.2.1 r.1 = condDensity μ₂ f θ r.2.2.1 r.1 / w r.1 :=
    (condDensity_rescaled_ae_eq μ₂ hw_meas hw_pos f θ r.2.2.1 r.1).2
  simp_rw [hres_seq, hres_lim] at hr
  simpa only [div_mul_cancel₀ _ (hw_pos r.1).ne'] using hr.mul_const (w r.1)

end AsymptoticConsistency

end Papers.arxiv_2206_12379

end
