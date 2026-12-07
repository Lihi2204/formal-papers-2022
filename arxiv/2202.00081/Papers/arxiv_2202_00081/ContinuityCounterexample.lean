module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gerstenberg, Ralph Neininger, Denis
   Spiegel, "On solutions of the distributional Bellman equation", arXiv:2202.00081 (v3),
   https://arxiv.org/abs/2202.00081. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00081.BellmanMatrixSeries
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Distributions.Pareto
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.InfinitePi

import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Papers.arxiv_2202_00081.UnivariateRV

/-!
# Counterexample on $\\mu_{\\mathbf{R}}$-Continuity Sets with Singular Transitions

Explicit two-dimensional Pareto counterexample showing that the multivariate tail series limit
formula in Section 3.3 of Julian Gerstenberg, Ralph Neininger, and Denis Spiegel (2022), *On
solutions of the distributional Bellman equation* (`arXiv:2202.00081v3`), can fail on a compact
$\\mu_{\\mathbf{R}}$-continuity set bounded away from the origin when the Bellman transition
matrices $\\mathbf{J}^{(s)}$ are singular.

## Main declarations

- `Papers.«arxiv-2202.00081».counterexample_formula_for_mrv_continuity_set`: explicit
  two-dimensional Pareto counterexample where $K = \\{(z_0, z_1) \\mid 1 \\le z_0 \\le 2,\\;
  z_0 \\le z_1 \\le 3\\}$ is compact, bounded away from $0$, and satisfies
  $\\mu_{\\mathbf{R}}(\\partial K) = 0$, yet the left-hand tail ratio converges to $0$ while the
  right-hand series equals $1/4$.

## Source correspondence

- `on_solutions_to_distributional_bellmann_equations_arxiv.tex`
  (Section 3.3, `\\label{thm:regulary_varying_tails_multivariate_general}`,
  `\\label{eq:formula}`, `arXiv:2202.00081v3`).

## Formalization notes

- In Section 3.3 of `arXiv:2202.00081v3`, the multivariate tail transfer theorem states the series
  limit formula for every $\\mu_{\\mathbf{R}}$-continuity set $C$. When the transition matrices
  $\\mathbf{J}^{(s)}$ are singular, preimages of $\\partial C$ can carry positive
  $\\mu_{\\mathbf{R}}$-measure even when $\\mu_{\\mathbf{R}}(\\partial C) = 0$, as proved by
  `counterexample_formula_for_mrv_continuity_set`.
-/

@[expose] public section

open Filter MeasureTheory Matrix ProbabilityTheory Set WithLp
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2202_00081

/-! ### 3. Counterexample on $\mu_{\mathbf{R}}$-Continuity Sets with Singular Transitions -/

section Counterexample

/-- Explicit two-dimensional Pareto counterexample showing that the series limit formula in
`tendsto_bellmanSeries_div_of_continuity` can fail on a compact $\mu_{\mathbf{R}}$-continuity set
$K \subset \mathbb{R}^2 \setminus \{0\}$ when the transition matrices $\mathbf{J}^{(s)}$ are
singular: with $\gamma = 1/2$, $\mathbf{R}^{(t)} = (\xi_t, 0)$ for i.i.d. $\mathrm{Pareto}(1, 2)$
variables $\xi_t$, and constant projection $J_s(i) = 0$, the compact trapezoid
$K = \{(z_0, z_1) \mid 1 \le z_0 \le 2,\; z_0 \le z_1 \le 3\}$ satisfies
$\mu_{\mathbf{R}}(\partial K) = 0$, yet the left-hand tail ratio converges to $0$ while the
right-hand series equals $1/4$. -/
theorem counterexample_formula_for_mrv_continuity_set :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ paretoMeasure 1 2)
    let RJ : ℕ → (ℕ → ℝ) → (Fin 2 → ℝ) × (Fin 2 → Fin 2) :=
      fun t ω ↦ (fun i : Fin 2 ↦ if i = 0 then ω t else 0, fun _ : Fin 2 ↦ (0 : Fin 2))
    let θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
      ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℝ), by simp⟩
    let μ_R : Measure (EuclideanSpace ℝ (Fin 2)) := mrvLimitMeasure 2 (Measure.dirac θ₀)
    let K : Set (EuclideanSpace ℝ (Fin 2)) :=
      {z | 1 ≤ z 0 ∧ z 0 ≤ 2 ∧ z 0 ≤ z 1 ∧ z 1 ≤ 3}
    let G : (ℕ → ℝ) → (Fin 2 → ℝ) := bellmanSeries (1 / 2) RJ
    IsCompact K ∧ (∀ z ∈ K, 1 ≤ ‖z‖) ∧ μ_R (frontier K) = 0 ∧
      iIndepFun RJ P ∧ (∀ t, IdentDistrib (RJ t) (RJ 0) P P) ∧
      IsMultivariateRegularlyVarying P (fun ω ↦ WithLp.toLp 2 (RJ 0 ω).1) 2 ∧
      (∀ s : ℝ, 0 < s →
        ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ℝ,
          Tendsto (fun x ↦ (∫ ω in {ω | s * x < ‖WithLp.toLp 2 (RJ 0 ω).1‖},
              evalOnUnitDirection f (WithLp.toLp 2 (RJ 0 ω).1) ∂P) /
            P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖})
            atTop (𝓝 (s ^ (-2 : ℝ) * ∫ θ, f θ ∂(Measure.dirac θ₀)))) ∧
      Tendsto (fun x ↦ P.real {ω | x⁻¹ • WithLp.toLp 2 (G ω) ∈ K} /
          P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖}) atTop (𝓝 0) ∧
      (∑' t : ℕ, ∫ ω, μ_R.real {x |
        WithLp.toLp 2 (bellmanMatrixProd (1 / 2) (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈ K} ∂P) =
        1 / 4 := by
  intro P RJ θ₀ μ_R K G
  have hpareto_prob : IsProbabilityMeasure (paretoMeasure 1 2) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one zero_lt_two
  have hK_closed : IsClosed K := by
    have hc0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
    have hc1 : Continuous fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 :=
      PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
    have hKeq : K = {z : EuclideanSpace ℝ (Fin 2) | (1 : ℝ) ≤ z 0} ∩
        ({z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ (2 : ℝ)} ∩
          ({z : EuclideanSpace ℝ (Fin 2) | z 0 ≤ z 1} ∩
            {z : EuclideanSpace ℝ (Fin 2) | z 1 ≤ (3 : ℝ)})) := by
      ext z; simp only [K, Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [hKeq]
    exact (isClosed_le continuous_const hc0).inter ((isClosed_le hc0 continuous_const).inter
      ((isClosed_le hc0 hc1).inter (isClosed_le hc1 continuous_const)))
  have hK_bdd : Bornology.IsBounded K :=
    isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt 13, fun z ⟨h0a, h0b, h01, h1b⟩ ↦ by
      rw [← Real.sqrt_sq (norm_nonneg z)]
      refine Real.sqrt_le_sqrt ?_
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
        sq_abs, sq_abs]
      nlinarith⟩
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  have hK_norm : ∀ z ∈ K, 1 ≤ ‖z‖ := fun z ⟨h0a, _⟩ ↦
    h0a.trans ((le_abs_self (z 0)).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le z 0))
  have hμR_K : μ_R K = 0 := by
    have : SigmaFinite (radialMeasure 2) := sigmaFinite_radialMeasure 2
    rw [mrvLimitMeasure_eq_prod_Ioi 2 (Measure.dirac θ₀) hK_closed.measurableSet]
    have hsub : (polarMap 2 ⁻¹' K) ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) ⊆ Set.univ ×ˢ ({θ₀}ᶜ) := by
      rintro ⟨r, θ⟩ ⟨hK, _⟩
      refine ⟨Set.mem_univ _, fun hθ ↦ ?_⟩
      subst hθ
      have h1 := hK.2.2.1; have h0 := hK.1
      have hθ0 : (θ₀ : EuclideanSpace ℝ (Fin 2)) 0 = 1 := by simp [θ₀]
      have hθ1 : (θ₀ : EuclideanSpace ℝ (Fin 2)) 1 = 0 := by simp [θ₀]
      simp only [polarMap_apply, PiLp.smul_apply, smul_eq_mul, hθ0, hθ1, mul_zero] at h1 h0
      linarith
    exact measure_mono_null hsub
      (by rw [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton θ₀).compl]; simp)
  have hK_front : μ_R (frontier K) = 0 :=
    le_antisymm ((measure_mono hK_closed.frontier_subset).trans hμR_K.le) bot_le
  let step : ℝ → (Fin 2 → ℝ) × (Fin 2 → Fin 2) :=
    fun r ↦ (fun i : Fin 2 ↦ if i = 0 then r else 0, fun _ : Fin 2 ↦ (0 : Fin 2))
  have hstep_meas : Measurable step :=
    (measurable_pi_iff.mpr fun i ↦ by
        fin_cases i <;> simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte] <;> fun_prop).prodMk
      measurable_const
  have hIndep : iIndepFun RJ P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ paretoMeasure 1 2)
      (X := fun _ r ↦ step r) (fun _ ↦ hstep_meas)
  have hIdent : ∀ t, IdentDistrib (RJ t) (RJ 0) P P := fun t ↦
    ⟨(hstep_meas.comp (measurable_pi_apply t)).aemeasurable,
      (hstep_meas.comp (measurable_pi_apply 0)).aemeasurable, by
      change (P.map (step ∘ Function.eval t)) = P.map (step ∘ Function.eval 0)
      rw [← Measure.map_map hstep_meas (measurable_pi_apply t),
        ← Measure.map_map hstep_meas (measurable_pi_apply 0),
        Measure.infinitePi_map_eval, Measure.infinitePi_map_eval]⟩
  have hpareto_tail : ∀ y : ℝ, 1 ≤ y → (paretoMeasure 1 2).real (Set.Ioi y) = y ^ (-2 : ℝ) := by
    intro y hy
    have heq : ∫⁻ z in Set.Ioi y, paretoPDF 1 2 z =
        ∫⁻ z in Set.Ioi y, ENNReal.ofReal ((2 : ℝ) * (1 : ℝ) ^ (2 : ℝ) * z ^ (-(2 + 1 : ℝ))) :=
      setLIntegral_congr_fun measurableSet_Ioi fun z hz ↦ paretoPDF_of_le (hy.trans hz.out.le)
    rw [paretoMeasure, measureReal_def, withDensity_apply _ measurableSet_Ioi, heq]
    rw [← integral_eq_lintegral_of_nonneg_ae]
    · simp only [Real.one_rpow, mul_one]
      rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) (zero_lt_one.trans_le hy),
        show -(2 + 1 : ℝ) + 1 = -2 by norm_num]
      ring_nf
    · rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with z hz using by positivity [lt_of_lt_of_le zero_lt_one (hy.trans hz.out.le)]
    · fun_prop
  have mp₀ : MeasurePreserving (Function.eval 0) P (paretoMeasure 1 2) :=
    ⟨measurable_pi_apply 0, Measure.infinitePi_map_eval _ 0⟩
  have hae_ge1 : ∀ᵐ ω ∂P, 1 ≤ ω 0 := by
    rw [ae_iff]
    have hset : {ω : ℕ → ℝ | ¬ (1 : ℝ) ≤ ω 0} = (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Iio 1 := by
      ext ω; simp [not_le]
    rw [hset, mp₀.measure_preimage measurableSet_Iio.nullMeasurableSet, paretoMeasure,
      withDensity_apply _ measurableSet_Iio]
    exact lintegral_paretoPDF_of_le le_rfl
  have hV₀_smul : ∀ ω : ℕ → ℝ,
      WithLp.toLp 2 (RJ 0 ω).1 = (ω 0) • (θ₀ : EuclideanSpace ℝ (Fin 2)) := fun ω ↦ by
    ext i; fin_cases i <;> simp [RJ, θ₀]
  have hV₀_tail : ∀ y : ℝ, 1 ≤ y →
      P.real {ω | y < ‖WithLp.toLp 2 (RJ 0 ω).1‖} = y ^ (-2 : ℝ) := fun y hy ↦ by
    have hset : {ω : ℕ → ℝ | y < ‖WithLp.toLp 2 (RJ 0 ω).1‖} =ᵐ[P]
        (fun ω : ℕ → ℝ ↦ ω 0) ⁻¹' Set.Ioi y := by
      filter_upwards [hae_ge1] with ω hω
      simp [hV₀_smul ω, norm_smul, Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hω)]
    rw [measureReal_congr hset, mp₀.measureReal_preimage measurableSet_Ioi.nullMeasurableSet,
      hpareto_tail y hy]
  have hSpec : ∀ s : ℝ, 0 < s →
      ∀ f : BoundedContinuousFunction (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) ℝ,
        Tendsto (fun x ↦ (∫ ω in {ω | s * x < ‖WithLp.toLp 2 (RJ 0 ω).1‖},
            evalOnUnitDirection f (WithLp.toLp 2 (RJ 0 ω).1) ∂P) /
          P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖})
          atTop (𝓝 (s ^ (-2 : ℝ) * ∫ θ, f θ ∂(Measure.dirac θ₀))) := by
    intro s hs f
    rw [integral_dirac]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (max 1 s⁻¹)] with x hx
    have hx1 : 1 ≤ x := (le_max_left 1 s⁻¹).trans hx
    have hsx1 : 1 ≤ s * x := by
      rw [← mul_inv_cancel₀ hs.ne']
      exact mul_le_mul_of_nonneg_left ((le_max_right 1 s⁻¹).trans hx) hs.le
    have hint_eq : ∫ ω in {ω | s * x < ‖WithLp.toLp 2 (RJ 0 ω).1‖},
        evalOnUnitDirection f (WithLp.toLp 2 (RJ 0 ω).1) ∂P =
        f θ₀ * P.real {ω | s * x < ‖WithLp.toLp 2 (RJ 0 ω).1‖} := by
      have hae_eval : ∀ᵐ ω ∂P, s * x < ‖WithLp.toLp 2 (RJ 0 ω).1‖ →
          evalOnUnitDirection f (WithLp.toLp 2 (RJ 0 ω).1) = f θ₀ := by
        filter_upwards [hae_ge1] with ω hω1 _
        have hpos : 0 < ω 0 := zero_lt_one.trans_le hω1
        rw [hV₀_smul ω, evalOnUnitDirection_of_ne_zero f
          (smul_ne_zero hpos.ne' (ne_of_apply_ne norm (by simp)))]
        congr 1; apply Subtype.ext
        simp [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, smul_smul, inv_mul_cancel₀ hpos.ne']
      have hmeas_V0 : Measurable (fun ω : ℕ → ℝ ↦ WithLp.toLp 2 (RJ 0 ω).1) :=
        (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.comp (measurable_pi_iff.mpr
          fun i ↦ by fin_cases i <;> simp only [RJ, Fin.zero_eta, Fin.isValue] <;> fun_prop)
      rw [setIntegral_congr_ae (measurableSet_lt measurable_const hmeas_V0.norm) hae_eval,
        setIntegral_const, smul_eq_mul, mul_comm]
    rw [hint_eq, hV₀_tail (s * x) hsx1, hV₀_tail x hx1,
      Real.mul_rpow hs.le (zero_le_one.trans hx1)]
    have hxpow : x ^ (-2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx1) _).ne'
    field_simp [hxpow]
  have hRV : Asymptotics.IsRegularlyVarying
      (fun x ↦ P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖}) (-2) := by
    refine ⟨(eventually_ge_atTop (1 : ℝ)).mono fun x hx ↦ ?_,
      fun c hc ↦ tendsto_const_nhds.congr' ((eventually_ge_atTop (max 1 c⁻¹)).mono fun x hx ↦ ?_)⟩
    · dsimp only
      rw [hV₀_tail x hx]
      exact Real.rpow_pos_of_pos (zero_lt_one.trans_le hx) _
    · dsimp only
      have hx1 : 1 ≤ x := (le_max_left 1 c⁻¹).trans hx
      have hcx1 : 1 ≤ c * x := by
        rw [← mul_inv_cancel₀ hc.ne']
        exact mul_le_mul_of_nonneg_left ((le_max_right 1 c⁻¹).trans hx) hc.le
      rw [hV₀_tail (c * x) hcx1, hV₀_tail x hx1, Real.mul_rpow hc.le (zero_le_one.trans hx1),
        mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hx1) _).ne']
  have hMRV : IsMultivariateRegularlyVarying P (fun ω ↦ WithLp.toLp 2 (RJ 0 ω).1) 2 :=
    ⟨zero_lt_two, hRV, Measure.dirac θ₀, inferInstance, hSpec⟩
  have h_lhs_lim : Tendsto (fun x ↦ P.real {ω | x⁻¹ • WithLp.toLp 2 (G ω) ∈ K} /
      P.real {ω | x < ‖WithLp.toLp 2 (RJ 0 ω).1‖}) atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx0
    have hae_notK : ∀ᵐ ω ∂P, x⁻¹ • WithLp.toLp 2 (G ω) ∉ K := by
      filter_upwards [ae_summable_bellmanSeries (by norm_num : (0 : ℝ) < 1 / 2)
        (by norm_num : (1 / 2 : ℝ) < 1) hIdent zero_lt_two hRV, hae_ge1] with ω hsum hω1
      have hidx : ∀ (k : ℕ) (i : Fin 2),
          bellmanIndex (fun s ↦ (RJ s ω).2) (k + 1) i = 0 := fun k i ↦ rfl
      have hsum0 : Summable (fun t : ℕ ↦
          (bellmanMatrixProd (1 / 2) (fun s ↦ (RJ s ω).2) t *ᵥ (RJ t ω).1) 0) :=
        (Pi.summable.mp hsum) 0
      have hsum1 : Summable (fun t : ℕ ↦
          (bellmanMatrixProd (1 / 2) (fun s ↦ (RJ s ω).2) t *ᵥ (RJ t ω).1) 1) :=
        (Pi.summable.mp hsum) 1
      have hG0 : G ω 0 = ω 0 + ∑' k : ℕ,
          (bellmanMatrixProd (1 / 2) (fun s ↦ (RJ s ω).2) (k + 1) *ᵥ (RJ (k + 1) ω).1) 0 := by
        dsimp only [G]
        rw [bellmanSeries_def, (Pi.hasSum.mp hsum.hasSum 0).tsum_eq.symm,
          Summable.tsum_eq_zero_add hsum0]
        simp [RJ]
      have hG1 : G ω 1 = 0 + ∑' k : ℕ,
          (bellmanMatrixProd (1 / 2) (fun s ↦ (RJ s ω).2) (k + 1) *ᵥ (RJ (k + 1) ω).1) 1 := by
        dsimp only [G]
        rw [bellmanSeries_def, (Pi.hasSum.mp hsum.hasSum 1).tsum_eq.symm,
          Summable.tsum_eq_zero_add hsum1]
        simp [RJ]
      have htail_eq : ∀ k : ℕ,
          (bellmanMatrixProd (1 / 2) (fun s ↦ (RJ s ω).2) (k + 1) *ᵥ (RJ (k + 1) ω).1) 0 =
          (bellmanMatrixProd (1 / 2) (fun s ↦ (RJ s ω).2) (k + 1) *ᵥ (RJ (k + 1) ω).1) 1 :=
        fun k ↦ by simp only [prod_bellmanMatrix_mulVec, hidx]
      simp_rw [htail_eq] at hG0
      intro hmem
      have h01 := hmem.2.2.1
      simp only [PiLp.smul_apply, smul_eq_mul] at h01
      nlinarith [inv_pos.mpr hx0]
    have hP0 : P {ω | x⁻¹ • WithLp.toLp 2 (G ω) ∈ K} = 0 := by
      simpa using ae_iff.mp hae_notK
    simp [measureReal_def, hP0]
  have h_rhs_series : (∑' t : ℕ, ∫ ω, μ_R.real {x |
      WithLp.toLp 2 (bellmanMatrixProd (1 / 2) (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈ K} ∂P) =
      1 / 4 := by
    have : SigmaFinite (radialMeasure 2) := sigmaFinite_radialMeasure 2
    have h_strip : ∀ a b : ℝ, 0 < a → a ≤ b →
        μ_R.real {x : EuclideanSpace ℝ (Fin 2) | a ≤ x 0 ∧ x 0 ≤ b} =
          a ^ (-2 : ℝ) - b ^ (-2 : ℝ) := by
      intro a b ha hab
      let S_ab : Set (EuclideanSpace ℝ (Fin 2)) := {x | a ≤ x 0 ∧ x 0 ≤ b}
      have hS_meas : MeasurableSet S_ab :=
        ((isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)).inter
          (isClosed_le (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
            continuous_const)).measurableSet
      rw [measureReal_def, mrvLimitMeasure_eq_prod_Ioi 2 (Measure.dirac θ₀) hS_meas]
      have hIcc_sub : Set.Icc a b ×ˢ {θ₀} ⊆
          (polarMap 2 ⁻¹' S_ab) ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ) := by
        rintro ⟨r, θ⟩ ⟨⟨hra, hrb⟩, hθ⟩
        obtain rfl : θ = θ₀ := hθ
        exact ⟨⟨by simpa [S_ab, polarMap_apply, θ₀] using hra,
            by simpa [S_ab, polarMap_apply, θ₀] using hrb⟩,
          ha.trans_le hra, Set.mem_univ _⟩
      have hdiff_sub : ((polarMap 2 ⁻¹' S_ab) ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) \
          (Set.Icc a b ×ˢ {θ₀}) ⊆ Set.univ ×ˢ ({θ₀}ᶜ) := by
        rintro ⟨r, θ⟩ ⟨⟨⟨hra, hrb⟩, hr0, _⟩, hnot⟩
        refine ⟨Set.mem_univ _, fun hθ ↦ hnot ⟨?_, hθ⟩⟩
        subst hθ
        exact ⟨by simpa [S_ab, polarMap_apply, θ₀] using hra,
          by simpa [S_ab, polarMap_apply, θ₀] using hrb⟩
      have hdiff_null : ((radialMeasure 2).prod (Measure.dirac θ₀))
          (((polarMap 2 ⁻¹' S_ab) ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) \
            (Set.Icc a b ×ˢ {θ₀})) = 0 :=
        measure_mono_null hdiff_sub
          (by
            rw [Measure.prod_prod, Measure.dirac_apply' _ (measurableSet_singleton θ₀).compl]
            simp)
      have hmeas_eq : ((radialMeasure 2).prod (Measure.dirac θ₀))
          ((polarMap 2 ⁻¹' S_ab) ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) =
          radialMeasure 2 (Set.Icc a b) := by
        have hun : ((radialMeasure 2).prod (Measure.dirac θ₀))
            (((polarMap 2 ⁻¹' S_ab) ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) \
              (Set.Icc a b ×ˢ {θ₀})) +
            ((radialMeasure 2).prod (Measure.dirac θ₀))
              (((polarMap 2 ⁻¹' S_ab) ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) ∩
                (Set.Icc a b ×ˢ {θ₀})) =
            ((radialMeasure 2).prod (Measure.dirac θ₀))
              ((polarMap 2 ⁻¹' S_ab) ∩ (Set.Ioi (0 : ℝ) ×ˢ Set.univ)) :=
          measure_sdiff_add_inter _
            (MeasurableSet.prod measurableSet_Icc (measurableSet_singleton θ₀))
        rw [hdiff_null, zero_add, Set.inter_eq_self_of_subset_right hIcc_sub,
          Measure.prod_prod, Measure.dirac_apply' _ (MeasurableSet.singleton θ₀),
          Set.indicator_of_mem (Set.mem_singleton θ₀), Pi.one_apply, mul_one] at hun
        exact hun.symm
      have hIcc_eq : radialMeasure 2 (Set.Icc a b) =
          ENNReal.ofReal (a ^ (-2 : ℝ) - b ^ (-2 : ℝ)) := by
        have h1 : Set.Icc a b = Set.Ioc a b ∪ {a} := (Set.Ioc_union_left hab).symm
        have h2 : Set.Ioi a \ Set.Ioi b = Set.Ioc a b := Set.Ioi_sdiff_Ioi
        have hdisj : Disjoint (Set.Ioc a b) {a} :=
          Set.disjoint_singleton_right.mpr fun h ↦ h.1.ne' rfl
        rw [h1, measure_union hdisj (measurableSet_singleton a),
          radialMeasure_singleton 2 a, add_zero, ← h2,
          measure_sdiff (Set.Ioi_subset_Ioi hab) measurableSet_Ioi.nullMeasurableSet
            (radialMeasure_Ioi zero_lt_two (ha.trans_le hab) ▸ ENNReal.ofReal_ne_top),
          radialMeasure_Ioi zero_lt_two ha, radialMeasure_Ioi zero_lt_two (ha.trans_le hab),
          ENNReal.ofReal_sub _ (Real.rpow_nonneg (ha.trans_le hab).le _)]
      rw [hmeas_eq, hIcc_eq, ENNReal.toReal_ofReal
        (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ha hab (by norm_num)))]
    have h_term : ∀ t : ℕ, (∫ ω, μ_R.real {x |
        WithLp.toLp 2 (bellmanMatrixProd (1 / 2) (fun s ↦ (RJ s ω).2) t *ᵥ x.ofLp) ∈ K} ∂P) =
        if t = 0 then 0 else (3 / 16 : ℝ) * (1 / 4 : ℝ) ^ (t - 1) := by
      intro t
      cases t with
      | zero =>
        have h0 : ∀ ω, {x : EuclideanSpace ℝ (Fin 2) |
            WithLp.toLp 2 (bellmanMatrixProd (1 / 2) (fun s ↦ (RJ s ω).2) 0 *ᵥ x.ofLp) ∈ K} =
            K := fun ω ↦ by ext x; simp
        simp_rw [h0]
        simp [measureReal_def, hμR_K]
      | succ k =>
        have h_eq : ∀ ω, {x : EuclideanSpace ℝ (Fin 2) |
            WithLp.toLp 2 (bellmanMatrixProd (1 / 2) (fun s ↦ (RJ s ω).2) (k + 1) *ᵥ x.ofLp) ∈
              K} = {x : EuclideanSpace ℝ (Fin 2) |
            (2 : ℝ) ^ (k + 1) ≤ x 0 ∧ x 0 ≤ (2 : ℝ) ^ (k + 2)} := fun ω ↦ by
          ext x
          have hidx : ∀ i : Fin 2, bellmanIndex (fun s ↦ (RJ s ω).2) (k + 1) i = 0 := fun _ ↦ rfl
          simp only [K, prod_bellmanMatrix_mulVec, hidx, Set.mem_ofPred_eq]
          have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (k + 1) := by positivity
          constructor
          · rintro ⟨h1, h2, _, _⟩
            refine ⟨?_, ?_⟩
            · calc (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (k + 1) * 1 := (mul_one _).symm
                _ ≤ (2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ (k + 1) * x.ofLp 0) :=
                    mul_le_mul_of_nonneg_left h1 (by positivity)
                _ = x 0 := by rw [← mul_assoc, ← mul_pow]; norm_num
            · calc x 0 = (2 : ℝ) ^ (k + 1) * ((1 / 2 : ℝ) ^ (k + 1) * x.ofLp 0) := by
                    rw [← mul_assoc, ← mul_pow]; norm_num
                _ ≤ (2 : ℝ) ^ (k + 1) * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
                _ = (2 : ℝ) ^ (k + 2) := by ring
          · rintro ⟨ha, hb⟩
            refine ⟨?_, ?_, le_rfl, ?_⟩
            · calc (1 : ℝ) = (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) := by
                    rw [← mul_pow]; norm_num
                _ ≤ (1 / 2 : ℝ) ^ (k + 1) * x 0 := mul_le_mul_of_nonneg_left ha hp.le
            · calc (1 / 2 : ℝ) ^ (k + 1) * x.ofLp 0
                  ≤ (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 2) := mul_le_mul_of_nonneg_left hb hp.le
                _ = (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * 2 := by rw [pow_succ]; ring
                _ = 2 := by rw [← mul_pow]; norm_num
            · calc (1 / 2 : ℝ) ^ (k + 1) * x.ofLp 0
                  ≤ (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 2) := mul_le_mul_of_nonneg_left hb hp.le
                _ = (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) * 2 := by rw [pow_succ]; ring
                _ = 2 := by rw [← mul_pow]; norm_num
                _ ≤ 3 := by norm_num
        simp_rw [h_eq]
        rw [h_strip ((2 : ℝ) ^ (k + 1)) ((2 : ℝ) ^ (k + 2)) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)), integral_const, measureReal_def,
          measure_univ, ENNReal.toReal_one, one_smul]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        have hp1 : ((2 : ℝ) ^ (k + 1)) ^ (-2 : ℝ) = (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            show ((k + 1 : ℕ) : ℝ) * (-2 : ℝ) = (-2 : ℝ) * ((k + 1 : ℕ) : ℝ) by ring,
            Real.rpow_mul (by norm_num), show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by norm_num,
            Real.rpow_natCast, pow_succ']
        have hp2 : ((2 : ℝ) ^ (k + 2)) ^ (-2 : ℝ) = (1 / 16 : ℝ) * (1 / 4 : ℝ) ^ k := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
            show ((k + 2 : ℕ) : ℝ) * (-2 : ℝ) = (-2 : ℝ) * ((k + 2 : ℕ) : ℝ) by ring,
            Real.rpow_mul (by norm_num), show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by norm_num,
            Real.rpow_natCast, pow_add]
          norm_num; ring
        rw [hp1, hp2]; ring
    simp_rw [h_term]
    have hsum_g : Summable (fun t : ℕ ↦
        if t = 0 then (0 : ℝ) else (3 / 16 : ℝ) * (1 / 4 : ℝ) ^ (t - 1)) := by
      rw [← summable_nat_add_iff 1]
      have hg : Summable (fun k : ℕ ↦ (3 / 16 : ℝ) * (1 / 4 : ℝ) ^ k) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)).mul_left _
      simpa using hg
    rw [Summable.tsum_eq_zero_add hsum_g]
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel,
      zero_add, tsum_mul_left,
      tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 4 : ℝ) < 1)]
    norm_num
  exact ⟨hK_compact, hK_norm, hK_front, hIndep, hIdent, hMRV, hSpec, h_lhs_lim, h_rhs_series⟩

end Counterexample

end Papers.arxiv_2202_00081
