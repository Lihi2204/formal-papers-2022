module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Eustasio del Barrio, Alberto Gonzalez-Sanz,
Jean-Michel Loubes, Jonathan Niles-Weed, "An improved central limit theorem and fast convergence
rates for entropic transportation costs", arXiv:2204.09105 (v1), https://arxiv.org/abs/2204.09105
(SIAM Journal on Mathematics of Data Science, 2023, DOI: 10.1137/22m149260x). Original paper
copyright (c) 2022-2023 Eustasio del Barrio, Alberto Gonzalez-Sanz, Jean-Michel Loubes, Jonathan
Niles-Weed, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied. See
README.md.
-/

public import Papers.arxiv_2204_09105.SinkhornDivergence

/-!
# Empirical Entropic Cost Linearization and $o(n^{-1/2})$ Bias Decay (**Section 3.2**)

Formalization of pathwise dual linearization, **Lemma 3.2**, and
**Corollary 3.4** (, `sinkhornFINAL.tex:298–432`) of `arXiv:2204.09105v1`.

## Main declarations

- `Papers.arxiv_2204_09105.unitEntropicCost_sub_linear_bounds`
- `Papers.arxiv_2204_09105.unitEntropicCost_sub_linear_bounds_right`
- `Papers.arxiv_2204_09105.integrable_entropicCost_empirical`
- `Papers.arxiv_2204_09105.integrable_and_integral_empirical_potential`
- `Papers.arxiv_2204_09105.entropicCost_linearization_L1_tendsto_zero`
- `Papers.arxiv_2204_09105.entropicCost_bias_tendsto_zero` (**Corollary 3.4**)
- `Papers.arxiv_2204_09105.unitEntropicCost_bias_tendsto_zero` (**Lemma 3.2**)
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09105

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Function NNReal RealInnerProductSpace Topology

theorem empiricalMeasure_eq_fintype {α : Type*} [MeasurableSpace α] (x : ℕ → α) (n : ℕ) :
    TauCeti.Probability.empiricalMeasure x n =
      TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ x i) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [TauCeti.Probability.empiricalMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range _ (n + 1)).symm

/-- Projection from `IsNormalizedOptimalPotentialPair` to `IsOptimalPotentialPair`. -/
theorem IsNormalizedOptimalPotentialPair.isOptimalPotentialPair {d : ℕ} {ε : ℝ≥0} (hε : ε ≠ 0)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f g : EuclideanSpace ℝ (Fin d) → ℝ} (h : IsNormalizedOptimalPotentialPair ε P Q f g) :
    IsOptimalPotentialPair ε P Q f g :=
  ((isNormalizedOptimalPotentialPair_iff_integral_eq hε).1 h).1

/-- Integration against `TauCeti.Probability.empiricalMeasure` equals `empiricalExpectation`. -/
theorem integral_empiricalMeasure_eq_empiricalExpectation {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (x : ℕ → α) (n : ℕ) (f : α → ℝ) :
    ∫ z, f z ∂(TauCeti.Probability.empiricalMeasure x n : Measure α) =
      ProbabilityTheory.empiricalExpectation (fun i : Fin (n + 1) ↦ x i) f := by
  rw [empiricalMeasure_eq_fintype, TauCeti.Probability.empiricalMeasureOfFintype_toMeasure,
    ← TauCeti.Probability.empiricalFiniteMeasure_toMeasure (fun i : Fin (n + 1) ↦ x i),
    TauCeti.Probability.integral_empiricalFiniteMeasure_of_measurableSingletonClass,
    smul_eq_mul, ProbabilityTheory.empiricalExpectation_def]

private lemma integrable_abs_le_const_mul_sqrt_mul_sqrt {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} {R A B : Ω₀ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hm_R : AEStronglyMeasurable R μ)
    (hA2 : Integrable (fun ω ↦ (A ω) ^ 2) μ) (hB2 : Integrable (fun ω ↦ (B ω) ^ 2) μ)
    (hbd : ∀ ω, |R ω| ≤ c * (|A ω| * |B ω|)) :
    Integrable (fun ω ↦ |R ω|) μ ∧
    ∫ ω, |R ω| ∂μ ≤ c * Real.sqrt (∫ ω, (A ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (B ω) ^ 2 ∂μ) := by
  have hm_abs : AEStronglyMeasurable (fun ω ↦ |R ω|) μ :=
    hm_R.norm.congr (ae_of_all _ fun _ ↦ Real.norm_eq_abs _)
  let Ia := ∫ ω, (A ω) ^ 2 ∂μ
  let Ib := ∫ ω, (B ω) ^ 2 ∂μ
  have hIa_nn : 0 ≤ Ia := integral_nonneg fun _ ↦ sq_nonneg _
  have hIb_nn : 0 ≤ Ib := integral_nonneg fun _ ↦ sq_nonneg _
  rcases eq_or_lt_of_le hIa_nn with hIa0 | hIa_pos
  · have hae0 : (fun ω ↦ (A ω) ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hA2).1 hIa0.symm
    have hR0 : (fun ω ↦ |R ω|) =ᵐ[μ] 0 := hae0.mono fun ω hω ↦ by
      have hA0 : A ω = 0 := sq_eq_zero_iff.1 hω
      have hle0 : |R ω| ≤ 0 := by simpa [hA0] using hbd ω
      exact le_antisymm hle0 (abs_nonneg _)
    refine ⟨(integrable_zero _ _ μ).congr hR0.symm, ?_⟩
    rw [integral_congr_ae hR0, Pi.zero_def, integral_zero]
    change (0 : ℝ) ≤ c * Real.sqrt Ia * Real.sqrt Ib
    rw [← hIa0, Real.sqrt_zero, mul_zero, zero_mul]
  · rcases eq_or_lt_of_le hIb_nn with hIb0 | hIb_pos
    · have hbe0 : (fun ω ↦ (B ω) ^ 2) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hB2).1 hIb0.symm
      have hR0 : (fun ω ↦ |R ω|) =ᵐ[μ] 0 := hbe0.mono fun ω hω ↦ by
        have hB0 : B ω = 0 := sq_eq_zero_iff.1 hω
        have hle0 : |R ω| ≤ 0 := by simpa [hB0] using hbd ω
        exact le_antisymm hle0 (abs_nonneg _)
      refine ⟨(integrable_zero _ _ μ).congr hR0.symm, ?_⟩
      rw [integral_congr_ae hR0, Pi.zero_def, integral_zero]
      change (0 : ℝ) ≤ c * Real.sqrt Ia * Real.sqrt Ib
      rw [← hIb0, Real.sqrt_zero, mul_zero]
    · let sa := Real.sqrt Ia
      let sb := Real.sqrt Ib
      have hsa_pos : 0 < sa := Real.sqrt_pos.2 hIa_pos
      have hsb_pos : 0 < sb := Real.sqrt_pos.2 hIb_pos
      have hpt : ∀ ω, |R ω| ≤
          c * ((sa * sb / 2) * ((A ω) ^ 2 / Ia + (B ω) ^ 2 / Ib)) := fun ω ↦ by
        refine (hbd ω).trans (mul_le_mul_of_nonneg_left ?_ hc)
        have hsq : 0 ≤ (|A ω| / sa - |B ω| / sb) ^ 2 := sq_nonneg _
        have hexp : (|A ω| / sa - |B ω| / sb) ^ 2 =
            (A ω) ^ 2 / Ia + (B ω) ^ 2 / Ib - 2 * ((|A ω| * |B ω|) / (sa * sb)) := by
          rw [sub_sq, div_pow, div_pow, sq_abs, sq_abs, Real.sq_sqrt hIa_nn,
            Real.sq_sqrt hIb_nn]
          ring
        have h1 : 2 * ((|A ω| * |B ω|) / (sa * sb)) ≤ (A ω) ^ 2 / Ia + (B ω) ^ 2 / Ib := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ sa * sb / 2 by positivity)
        have hlhs : (sa * sb / 2) * (2 * ((|A ω| * |B ω|) / (sa * sb))) = |A ω| * |B ω| := by
          field_simp [hsa_pos.ne', hsb_pos.ne']
        rwa [hlhs] at hmul
      have hdom_i : Integrable
          (fun ω ↦ c * ((sa * sb / 2) * ((A ω) ^ 2 / Ia + (B ω) ^ 2 / Ib))) μ :=
        (((hA2.div_const Ia).add (hB2.div_const Ib)).const_mul (sa * sb / 2)).const_mul c
      have hint_R : Integrable (fun ω ↦ |R ω|) μ :=
        hdom_i.mono' hm_abs (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]; exact hpt ω)
      refine ⟨hint_R, ?_⟩
      calc ∫ ω, |R ω| ∂μ
        _ ≤ ∫ ω, c * ((sa * sb / 2) * ((A ω) ^ 2 / Ia + (B ω) ^ 2 / Ib)) ∂μ :=
            integral_mono hint_R hdom_i hpt
        _ = c * ((sa * sb / 2) * (Ia / Ia + Ib / Ib)) := by
            rw [integral_const_mul, integral_const_mul,
              integral_add (hA2.div_const Ia) (hB2.div_const Ib), integral_div, integral_div]
        _ = c * sa * sb := by field_simp [hIa_pos.ne', hIb_pos.ne']; ring


/-! ### 1. Pathwise Dual Linearization, **Lemma 3.2**, **Corollary 3.4**, and **Remark 3.5** -/

/-- Pathwise unit-temperature dual sandwich (`sinkhornFINAL.tex:310–330`): for subgaussian marginals
$P, Q, P_1$ and optimal potential pairs $(f^*, g^*)$ for $(P, Q)$ and $(f_1, g_1)$ for $(P_1, Q)$,
$$0 \le S_1(P_1, Q) - S_1(P, Q) - \int f^*\,d(P_1 - P) \le \int (f_1 - f^*)\,d(P_1 - P).$$ -/
theorem unitEntropicCost_sub_linear_bounds {d : ℕ} [NeZero d] {σ₁ σ₂ τ : ℝ}
    {P Q P₁ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure P₁]
    (hP : IsEuclideanSubgaussian σ₁ P) (hQ : IsEuclideanSubgaussian σ₂ Q)
    (hP₁ : IsEuclideanSubgaussian τ P₁)
    {f_star g_star f₁ g₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg_star : IsOptimalPotentialPair 1 P Q f_star g_star)
    (hfg₁ : IsOptimalPotentialPair 1 P₁ Q f₁ g₁) :
    Integrable f_star P₁ ∧ Integrable f₁ P ∧
    0 ≤ (unitEntropicCost P₁ Q - unitEntropicCost P Q) -
      (∫ x, f_star x ∂P₁ - ∫ x, f_star x ∂P) ∧
    (unitEntropicCost P₁ Q - unitEntropicCost P Q) -
      (∫ x, f_star x ∂P₁ - ∫ x, f_star x ∂P) ≤
      ∫ x, (f₁ x - f_star x) ∂P₁ - ∫ x, (f₁ x - f_star x) ∂P := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨C₀, _, _, _, hgl⟩ := global_potential_bounds_subgaussian (d := d) 0
  have hint_opt : ∀ {σ₁ σ₂ σ₃ : ℝ} {M₁ M₂ M₃ : Measure E}
      [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂] [IsProbabilityMeasure M₃],
      IsEuclideanSubgaussian σ₁ M₁ → IsEuclideanSubgaussian σ₂ M₂ →
      IsEuclideanSubgaussian σ₃ M₃ →
      ∀ {u v : E → ℝ}, IsOptimalPotentialPair 1 M₁ M₂ u v →
      Integrable u M₃ ∧
      Integrable (TauCeti.entropicGibbsFactor quadraticTransportCost 1 u v) (M₃.prod M₂) ∧
      ∫ z, Real.exp (u z.1 + v z.2 - ‖z.1 - z.2‖ ^ 2 / 2) ∂M₃.prod M₂ = 1 := by
    intro s₁ s₂ s₃ M₁ M₂ M₃ _ _ _ hM₁ hM₂ hM₃ u v huv
    let s₁₂ := max s₁ s₂
    have hM₁' : IsEuclideanSubgaussian s₁₂ M₁ := hM₁.mono (le_max_left s₁ s₂)
    have hM₂' : IsEuclideanSubgaussian s₁₂ M₂ := hM₂.mono (le_max_right s₁ s₂)
    obtain ⟨hu_n_c, _, hnorm_M₁₂⟩ := normalizedPotentialPair_spec one_ne_zero hM₁' hM₂'
    obtain ⟨c_sh, hu_sh, _⟩ := eq_add_const_of_isOptimalPotentialPair one_ne_zero
      (hnorm_M₁₂.isOptimalPotentialPair one_ne_zero) huv
    obtain ⟨_, _, hbd_n, -⟩ := hgl hM₁' hM₂' hnorm_M₁₂
    have hu_n_i : Integrable (normalizedPotentialLeft 1 M₁ M₂) M₃ :=
      (((integrable_const 1).add (hM₃.integrable_norm_pow 2)).const_mul
        (C₀ * (1 + s₁₂ ^ 4))).mono' hu_n_c.continuous.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact (hbd_n x).1)
    have hu_eq : u = fun x ↦ normalizedPotentialLeft 1 M₁ M₂ x + c_sh := funext hu_sh
    have hu_i : Integrable u M₃ := by rw [hu_eq]; exact hu_n_i.add (integrable_const c_sh)
    have hpair := (isOptimalPotentialPair_iff 1 M₁ M₂ u v).1 huv
    have hc_m : Measurable (quadraticTransportCost (d := d)) := by
      have heq : quadraticTransportCost (d := d) =
          fun z ↦ ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2) := funext quadraticTransportCost_def
      rw [heq]; fun_prop
    have hm_g := TauCeti.measurable_entropicGibbsFactor (ε := (1 : ℝ≥0)) hc_m hpair.1 hpair.2.1
    have hgibbs_eq : TauCeti.entropicGibbsFactor quadraticTransportCost 1 u v =
        fun z ↦ Real.exp (u z.1 + v z.2 - ‖z.1 - z.2‖ ^ 2 / 2) := by
      ext z
      rw [TauCeti.entropicGibbsFactor_of_ne_top (quadraticTransportCost_ne_top z),
        quadraticTransportCost_def, ENNReal.toReal_ofReal (by positivity), NNReal.coe_one, div_one]
    have hrow1 : ∀ x : E,
        Integrable (fun y ↦ Real.exp (u x + v y - ‖x - y‖ ^ 2 / 2)) M₂ ∧
        ∫ y, Real.exp (u x + v y - ‖x - y‖ ^ 2 / 2) ∂M₂ = 1 := fun x ↦ by
      simpa only [NNReal.coe_one, div_one] using hpair.2.2.2.2.1 x
    have hrow_lint : ∀ x : E, ∫⁻ y,
        ENNReal.ofReal (TauCeti.entropicGibbsFactor quadraticTransportCost 1 u v (x, y)) ∂M₂ = 1 :=
      fun x ↦ by
        simp_rw [hgibbs_eq]
        rw [← ofReal_integral_eq_lintegral_ofReal (hrow1 x).1
          (ae_of_all _ fun _ ↦ Real.exp_nonneg _), (hrow1 x).2, ENNReal.ofReal_one]
    have hg_int : Integrable (TauCeti.entropicGibbsFactor quadraticTransportCost 1 u v)
        (M₃.prod M₂) := by
      refine ⟨hm_g.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def]
      have heq : (∫⁻ z, ‖TauCeti.entropicGibbsFactor quadraticTransportCost 1 u v z‖ₑ
          ∂M₃.prod M₂) =
          ∫⁻ z, ENNReal.ofReal (TauCeti.entropicGibbsFactor quadraticTransportCost 1 u v z)
            ∂M₃.prod M₂ :=
        lintegral_congr fun z ↦ by
          rw [← ofReal_norm, Real.norm_of_nonneg (TauCeti.entropicGibbsFactor_nonneg z)]
      rw [heq, lintegral_prod _ hm_g.ennreal_ofReal.aemeasurable]
      rw [lintegral_congr hrow_lint]; simp
    have hprod_eq1 : ∫ z, Real.exp (u z.1 + v z.2 - ‖z.1 - z.2‖ ^ 2 / 2) ∂M₃.prod M₂ = 1 := by
      have hg_i' : Integrable (fun z : E × E ↦
          Real.exp (u z.1 + v z.2 - ‖z.1 - z.2‖ ^ 2 / 2)) (M₃.prod M₂) := by
        rwa [← hgibbs_eq]
      rw [integral_prod _ hg_i', integral_congr_ae (ae_of_all _ fun x ↦ (hrow1 x).2),
        integral_const]
      simp
    exact ⟨hu_i, hg_int, hprod_eq1⟩
  obtain ⟨hf_star_P₁, hgibbs_s_P₁, hprod_s_P₁⟩ := hint_opt hP hQ hP₁ hfg_star
  obtain ⟨hf₁_P, hgibbs_1_P, hprod_1_P⟩ := hint_opt hP₁ hQ hP hfg₁
  have hopt_s := (isOptimalPotentialPair_iff 1 P Q f_star g_star).1 hfg_star
  have hopt_1 := (isOptimalPotentialPair_iff 1 P₁ Q f₁ g₁).1 hfg₁
  have hgibbs_eq_s : TauCeti.entropicGibbsFactor quadraticTransportCost 1 f_star g_star =
      fun z ↦ Real.exp (f_star z.1 + g_star z.2 - ‖z.1 - z.2‖ ^ 2 / 2) := by
    ext z
    rw [TauCeti.entropicGibbsFactor_of_ne_top (quadraticTransportCost_ne_top z),
      quadraticTransportCost_def, ENNReal.toReal_ofReal (by positivity), NNReal.coe_one, div_one]
  have hgibbs_eq_1 : TauCeti.entropicGibbsFactor quadraticTransportCost 1 f₁ g₁ =
      fun z ↦ Real.exp (f₁ z.1 + g₁ z.2 - ‖z.1 - z.2‖ ^ 2 / 2) := by
    ext z
    rw [TauCeti.entropicGibbsFactor_of_ne_top (quadraticTransportCost_ne_top z),
      quadraticTransportCost_def, ENNReal.toReal_ofReal (by positivity), NNReal.coe_one, div_one]
  have hwd_low := weak_duality_unitEntropicCost (hP₁.integrable_norm_pow 2)
    (hQ.integrable_norm_pow 2) hf_star_P₁ hopt_s.2.2.2.1 hgibbs_s_P₁
  rw [entropicDualObjective_one_eq (hgibbs_eq_s ▸ hgibbs_s_P₁), hprod_s_P₁] at hwd_low
  have hwd_upp := weak_duality_unitEntropicCost (hP.integrable_norm_pow 2)
    (hQ.integrable_norm_pow 2) hf₁_P hopt_1.2.2.2.1 hgibbs_1_P
  rw [entropicDualObjective_one_eq (hgibbs_eq_1 ▸ hgibbs_1_P), hprod_1_P] at hwd_upp
  have hcost_PQ : unitEntropicCost P Q = ∫ x, f_star x ∂P + ∫ y, g_star y ∂Q := by
    rw [unitEntropicCost_def, entropicCost_def]
    exact (hopt_s.entropicTransportCost_toReal_eq one_ne_zero).2
  have hcost_P₁Q : unitEntropicCost P₁ Q = ∫ x, f₁ x ∂P₁ + ∫ y, g₁ y ∂Q := by
    rw [unitEntropicCost_def, entropicCost_def]
    exact (hopt_1.entropicTransportCost_toReal_eq one_ne_zero).2
  rw [integral_sub hopt_1.2.2.1 hf_star_P₁, integral_sub hf₁_P hopt_s.2.2.1]
  refine ⟨hf_star_P₁, hf₁_P, by linarith, by linarith⟩

/-- Right-marginal unit-temperature dual sandwich (`sinkhornFINAL.tex:413–416`). -/
theorem unitEntropicCost_sub_linear_bounds_right {d : ℕ} [NeZero d] {σ₁ σ₂ τ : ℝ}
    {P Q Q₁ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure Q₁]
    (hP : IsEuclideanSubgaussian σ₁ P) (hQ : IsEuclideanSubgaussian σ₂ Q)
    (hQ₁ : IsEuclideanSubgaussian τ Q₁)
    {f_star g_star f₁ g₁ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg_star : IsOptimalPotentialPair 1 P Q f_star g_star)
    (hfg₁ : IsOptimalPotentialPair 1 P Q₁ f₁ g₁) :
    Integrable g_star Q₁ ∧ Integrable g₁ Q ∧
    0 ≤ (unitEntropicCost P Q₁ - unitEntropicCost P Q) -
      (∫ y, g_star y ∂Q₁ - ∫ y, g_star y ∂Q) ∧
    (unitEntropicCost P Q₁ - unitEntropicCost P Q) -
      (∫ y, g_star y ∂Q₁ - ∫ y, g_star y ∂Q) ≤
      ∫ y, (g₁ y - g_star y) ∂Q₁ - ∫ y, (g₁ y - g_star y) ∂Q := by
  obtain ⟨hi1, hi2, hlo, hhi⟩ := unitEntropicCost_sub_linear_bounds hQ hP hQ₁
    (isOptimalPotentialPair_symm hfg_star) (isOptimalPotentialPair_symm hfg₁)
  simp only [unitEntropicCost_def, entropicCost_symm 1 Q₁ P, entropicCost_symm 1 Q P] at hlo hhi
  simpa only [unitEntropicCost_def] using ⟨hi1, hi2, hlo, hhi⟩

private lemma normalizedPotential_diff_mem_weightedSpaceGs {d : ℕ} [NeZero d] (s : ℕ)
    {σ τ₁ τ₂ : ℝ} {P Q P₁ Q₁ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P₁] [IsProbabilityMeasure Q₁]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    (hP₁ : IsEuclideanSubgaussian τ₁ P₁) (hQ₁ : IsEuclideanSubgaussian τ₂ Q₁) :
    normalizedPotentialLeft 1 P₁ Q₁ - normalizedPotentialLeft 1 P Q ∈ weightedSpaceGs d s ∧
    normalizedPotentialRight 1 P₁ Q₁ - normalizedPotentialRight 1 P Q ∈ weightedSpaceGs d s := by
  let E := EuclideanSpace ℝ (Fin d)
  let τ := max (max τ₁ τ₂) σ
  have hP_τ : IsEuclideanSubgaussian τ P := hP.mono (le_max_right _ _)
  have hQ_τ : IsEuclideanSubgaussian τ Q := hQ.mono (le_max_right _ _)
  have hP₁_τ : IsEuclideanSubgaussian τ P₁ :=
    hP₁.mono ((le_max_left τ₁ τ₂).trans (le_max_left _ _))
  have hQ₁_τ : IsEuclideanSubgaussian τ Q₁ :=
    hQ₁.mono ((le_max_right τ₁ τ₂).trans (le_max_left _ _))
  obtain ⟨C₀, C_s, hC₀_pos, hCs_pos, hgl⟩ := global_potential_bounds_subgaussian (d := d) s
  obtain ⟨hf_c, hg_c, hbd0, hbds⟩ := hgl hP_τ hQ_τ
    (normalizedPotentialPair_spec one_ne_zero hP_τ hQ_τ).2.2
  obtain ⟨hf₁_c, hg₁_c, hbd0_1, hbds_1⟩ := hgl hP₁_τ hQ₁_τ
    (normalizedPotentialPair_spec one_ne_zero hP₁_τ hQ₁_τ).2.2
  have hpow_le : ∀ (m n : ℕ), m ≤ n → ∀ x : E, 1 + ‖x‖ ^ m ≤ 2 * (1 + ‖x‖ ^ n) :=
    fun m n hmn x ↦ by
      by_cases hx1 : ‖x‖ ≤ 1
      · have : ‖x‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg x) hx1
        have : 0 ≤ ‖x‖ ^ n := pow_nonneg (norm_nonneg x) n
        linarith
      · push Not at hx1
        have : ‖x‖ ^ m ≤ ‖x‖ ^ n := pow_le_pow_right₀ hx1.le hmn
        have : 0 ≤ ‖x‖ ^ n := pow_nonneg (norm_nonneg x) n
        linarith
  let M_tot : ℝ := 4 * C₀ * (1 + τ ^ 4) + 4 * C_s * (1 + τ ^ (3 * s)) + 1
  have hM_pos : 0 < M_tot := by
    have hτ_pos := hP_τ.sigma_pos
    dsimp only [M_tot]; positivity
  have hmem_pair : ∀ {u₁ u₀ : E → ℝ}, ContDiff ℝ (⊤ : ℕ∞) u₁ → ContDiff ℝ (⊤ : ℕ∞) u₀ →
      (∀ x, |u₁ x| ≤ C₀ * (1 + τ ^ 4) * (1 + ‖x‖ ^ 2) ∧
            |u₀ x| ≤ C₀ * (1 + τ ^ 4) * (1 + ‖x‖ ^ 2)) →
      (1 ≤ s → ∀ α : Fin d → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ s → ∀ x,
        |Analysis.euclideanPartialDeriv α u₁ x| ≤
          C_s * (1 + τ ^ (3 * s)) * (1 + ‖x‖ ^ s) ∧
        |Analysis.euclideanPartialDeriv α u₀ x| ≤
          C_s * (1 + τ ^ (3 * s)) * (1 + ‖x‖ ^ s)) →
      u₁ - u₀ ∈ weightedSpaceGs d s := by
    intro u₁ u₀ hu₁ hu₀ h0 hder
    have hτ_pos := hP_τ.sigma_pos
    rw [weightedSpaceGs_def]
    refine mem_iUnion₂.2 ⟨M_tot, hM_pos.le, ?_⟩
    rw [weightedClassGs_def, ProbabilityTheory.mem_weightedSmoothClass_iff]
    refine ⟨(hu₁.sub hu₀).of_le (WithTop.coe_le_coe.2 le_top), fun x ↦ ?_,
      fun α hα1 hαs x ↦ ?_⟩
    · have hp := hpow_le 2 3 (by omega) x
      have htri := (abs_sub (u₁ x) (u₀ x)).trans (add_le_add (h0 x).1 (h0 x).2)
      have hm := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2 * C₀ * (1 + τ ^ 4) by positivity)
      have hpos_r : 0 ≤ (4 * C_s * (1 + τ ^ (3 * s)) + 1) * (1 + ‖x‖ ^ 3) := by positivity
      dsimp only [M_tot, Pi.sub_apply]; linarith
    · have hs1 : 1 ≤ s := hα1.trans hαs
      have hsub_d : Analysis.euclideanPartialDeriv α (u₁ - u₀) x =
          Analysis.euclideanPartialDeriv α u₁ x - Analysis.euclideanPartialDeriv α u₀ x := by
        rw [Analysis.euclideanPartialDeriv_def, Analysis.euclideanPartialDeriv_def,
          Analysis.euclideanPartialDeriv_def,
          iteratedFDeriv_sub_apply (hu₁.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
            (hu₀.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
          sub_apply]
      rw [hsub_d]
      obtain ⟨hd1, hd0⟩ := hder hs1 α hα1 hαs x
      have hp := hpow_le s (s + 1) (by omega) x
      have htri := (abs_sub _ _).trans (add_le_add hd1 hd0)
      have hm := mul_le_mul_of_nonneg_left hp
        (show 0 ≤ 2 * C_s * (1 + τ ^ (3 * s)) by positivity)
      have hpos_l : 0 ≤ (4 * C₀ * (1 + τ ^ 4) + 1) * (1 + ‖x‖ ^ (s + 1)) := by positivity
      dsimp only [M_tot]; linarith
  exact ⟨hmem_pair hf₁_c hf_c
      (fun x ↦ ⟨(hbd0_1 x).1, (hbd0 x).1⟩)
      (fun hs1 α h1 hs x ↦ ⟨(hbds_1 hs1 α h1 hs x).1, (hbds hs1 α h1 hs x).1⟩),
    hmem_pair hg₁_c hg_c
      (fun x ↦ ⟨(hbd0_1 x).2, (hbd0 x).2⟩)
      (fun hs1 α h1 hs x ↦ ⟨(hbds_1 hs1 α h1 hs x).2, (hbds hs1 α h1 hs x).2⟩)⟩

/-- Integrability of one- and two-sample empirical entropic transportation costs. -/
theorem integrable_entropicCost_empirical {d : ℕ} [NeZero d] (ε : ℝ≥0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hX_law : ∀ i, HasLaw (X i) P μ)
    (hY_m : ∀ j, Measurable (Y j)) (hY_law : ∀ j, HasLaw (Y j) Q μ) (hε : ε ≠ 0) :
    (∀ n : ℕ, Integrable (fun ω ↦ entropicCost ε
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
        Measure (EuclideanSpace ℝ (Fin d))) Q) μ) ∧
    (∀ n m : ℕ, Integrable (fun ω ↦ entropicCost ε
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
        Measure (EuclideanSpace ℝ (Fin d)))
      (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m :
        Measure (EuclideanSpace ℝ (Fin d)))) μ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hcost_le : ∀ (M₁ M₂ : Measure E) [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂],
      Integrable (fun x ↦ ‖x‖ ^ 2) M₁ → Integrable (fun y ↦ ‖y‖ ^ 2) M₂ →
      0 ≤ entropicCost ε M₁ M₂ ∧
      entropicCost ε M₁ M₂ ≤ ∫ x, ‖x‖ ^ 2 ∂M₁ + ∫ y, ‖y‖ ^ 2 ∂M₂ := by
    intro M₁ M₂ _ _ hM₁ hM₂
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hprod_le := TauCeti.entropicTransportCost_le_lintegral_prod
      (μ := M₁) (ν := M₂) quadraticTransportCost ε
    have hpt : ∀ z : E × E, ‖z.1 - z.2‖ ^ 2 / 2 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 := fun z ↦ by
      have htri : ‖z.1 - z.2‖ ≤ ‖z.1‖ + ‖z.2‖ := norm_sub_le z.1 z.2
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖)]
    have hdom_i : Integrable (fun z : E × E ↦ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) (M₁.prod M₂) :=
      (hM₁.comp_fst M₂).add (hM₂.comp_snd M₁)
    have hquad_i : Integrable (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 / 2) (M₁.prod M₂) :=
      hdom_i.mono'
        (by fun_prop : Continuous (fun z : E × E ↦ ‖z.1 - z.2‖ ^ 2 / 2)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by rw [Real.norm_of_nonneg (by positivity)]; exact hpt z)
    have hl_eq : ∫⁻ z, quadraticTransportCost z ∂M₁.prod M₂ =
        ENNReal.ofReal (∫ z, ‖z.1 - z.2‖ ^ 2 / 2 ∂M₁.prod M₂) := by
      rw [lintegral_congr quadraticTransportCost_def,
        ← ofReal_integral_eq_lintegral_ofReal hquad_i (ae_of_all _ fun _ ↦ by positivity)]
    rw [hl_eq] at hprod_le
    have htr := (ENNReal.toReal_le_toReal
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hprod_le) ENNReal.ofReal_ne_top).2 hprod_le
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ by positivity)] at htr
    have hsum_int : ∫ z : E × E, (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) ∂M₁.prod M₂ =
        ∫ x, ‖x‖ ^ 2 ∂M₁ + ∫ y, ‖y‖ ^ 2 ∂M₂ := by
      rw [integral_add (hM₁.comp_fst M₂) (hM₂.comp_snd M₁), integral_prod _ (hM₁.comp_fst M₂),
        integral_prod _ (hM₂.comp_snd M₁)]
      simp
    exact htr.trans ((integral_mono hquad_i hdom_i hpt).trans_eq hsum_int)
  refine ⟨fun n ↦ ?_, fun n m ↦ ?_⟩
  · have hm : Measurable (fun ω ↦ entropicCost ε
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q) := by
      have heq : (fun ω ↦ entropicCost ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q) =
          (fun w : Fin (n + 1) → E ↦ entropicCost ε
            (TauCeti.Probability.empiricalMeasureOfFintype w : Measure E) Q) ∘
          (fun ω (i : Fin (n + 1)) ↦ X i ω) :=
        funext fun _ ↦ by rw [Function.comp_apply, empiricalMeasure_eq_fintype]
      rw [heq]
      exact (continuous_entropicCost_empirical_oneSample (κ := Fin (n + 1)) hε hQ).measurable.comp
        (Measurable.of_eval fun i : Fin (n + 1) ↦ hX_m i)
    have hdom : Integrable (fun ω ↦
        ProbabilityTheory.empiricalExpectation (fun i : Fin (n + 1) ↦ X i ω) (fun x ↦ ‖x‖ ^ 2) +
          ∫ y, ‖y‖ ^ 2 ∂Q) μ :=
      (ProbabilityTheory.integrable_empiricalExpectation (fun i : Fin (n + 1) ↦ hX_m i)
        (fun i : Fin (n + 1) ↦ (hX_law i).map_eq) (hP.integrable_norm_pow 2)).add
        (integrable_const _)
    refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨_, hPn_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) := by
      rw [empiricalMeasure_eq_fintype]
      exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i ω)⟩
    obtain ⟨hnn, hbd⟩ := hcost_le _ Q (hPn_sub.integrable_norm_pow 2) (hQ.integrable_norm_pow 2)
    rw [Real.norm_of_nonneg hnn]
    refine hbd.trans_eq ?_
    rw [integral_empiricalMeasure_eq_empiricalExpectation]
  · have hm : Measurable (fun ω ↦ entropicCost ε
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E)) := by
      have heq : (fun ω ↦ entropicCost ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E)) =
          (fun uv : (Fin (n + 1) → E) × (Fin (m + 1) → E) ↦ entropicCost ε
            (TauCeti.Probability.empiricalMeasureOfFintype uv.1 : Measure E)
            (TauCeti.Probability.empiricalMeasureOfFintype uv.2 : Measure E)) ∘
          (fun ω ↦ ((fun i : Fin (n + 1) ↦ X i ω), (fun j : Fin (m + 1) ↦ Y j ω))) :=
        funext fun _ ↦ by
          rw [Function.comp_apply, empiricalMeasure_eq_fintype, empiricalMeasure_eq_fintype]
      rw [heq]
      exact (continuous_entropicCost_empirical_twoSample (d := d)
        (κ := Fin (n + 1)) (ι := Fin (m + 1)) hε).measurable.comp
        ((Measurable.of_eval fun i : Fin (n + 1) ↦ hX_m i).prodMk
         (Measurable.of_eval fun j : Fin (m + 1) ↦ hY_m j))
    have hdom : Integrable (fun ω ↦
        ProbabilityTheory.empiricalExpectation (fun i : Fin (n + 1) ↦ X i ω) (fun x ↦ ‖x‖ ^ 2) +
        ProbabilityTheory.empiricalExpectation (fun j : Fin (m + 1) ↦ Y j ω) (fun y ↦ ‖y‖ ^ 2))
        μ :=
      (ProbabilityTheory.integrable_empiricalExpectation (fun i : Fin (n + 1) ↦ hX_m i)
        (fun i : Fin (n + 1) ↦ (hX_law i).map_eq) (hP.integrable_norm_pow 2)).add
      (ProbabilityTheory.integrable_empiricalExpectation (fun j : Fin (m + 1) ↦ hY_m j)
        (fun j : Fin (m + 1) ↦ (hY_law j).map_eq) (hQ.integrable_norm_pow 2))
    refine hdom.mono' hm.aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
    obtain ⟨_, hPn_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) := by
      rw [empiricalMeasure_eq_fintype]
      exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X i ω)⟩
    obtain ⟨_, hQm_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) := by
      rw [empiricalMeasure_eq_fintype]
      exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun j : Fin (m + 1) ↦ Y j ω)⟩
    obtain ⟨hnn, hbd⟩ := hcost_le _ _ (hPn_sub.integrable_norm_pow 2)
      (hQm_sub.integrable_norm_pow 2)
    rw [Real.norm_of_nonneg hnn]
    refine hbd.trans_eq ?_
    rw [integral_empiricalMeasure_eq_empiricalExpectation,
      integral_empiricalMeasure_eq_empiricalExpectation]

/-- Zero-mean integrability of empirical expectations of optimal potentials. -/
theorem integrable_and_integral_empirical_potential {d : ℕ} {ε : ℝ≥0}
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    {f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg : IsOptimalPotentialPair ε P Q f_star g_star)
    {X : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hX_law : ∀ i, HasLaw (X i) P μ) (n : ℕ) :
    Integrable (fun ω ↦
      ∫ x, f_star x ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
        Measure (EuclideanSpace ℝ (Fin d))) - ∫ x, f_star x ∂P) μ ∧
    ∫ ω, (∫ x, f_star x ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
        Measure (EuclideanSpace ℝ (Fin d))) - ∫ x, f_star x ∂P) ∂μ = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  have hopt := (isOptimalPotentialPair_iff ε P Q f_star g_star).1 hfg
  have heq : (fun ω ↦
      ∫ x, f_star x ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)) =
      fun ω ↦ ProbabilityTheory.empiricalExpectation (fun i : Fin (n + 1) ↦ X i ω) f_star :=
    funext fun ω ↦ integral_empiricalMeasure_eq_empiricalExpectation (fun i ↦ X i ω) n f_star
  have hemp_int : Integrable (fun ω ↦
      ∫ x, f_star x ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)) μ := by
    rw [heq]
    exact ProbabilityTheory.integrable_empiricalExpectation (fun i : Fin (n + 1) ↦ hX_m i)
      (fun i : Fin (n + 1) ↦ (hX_law i).map_eq) hopt.2.2.1
  refine ⟨hemp_int.sub (integrable_const _), ?_⟩
  rw [integral_sub hemp_int (integrable_const _), heq, integral_const]
  have h1 : μ.real univ = 1 := by simp
  rw [smul_eq_mul, h1, one_mul]
  have hterm : ∀ i : Fin (n + 1), Integrable (fun ω ↦ f_star (X i ω)) μ ∧
      ∫ ω, f_star (X i ω) ∂μ = ∫ x, f_star x ∂P := fun i ↦ by
    have hi : Integrable f_star (μ.map (X i)) := by rw [(hX_law i).map_eq]; exact hopt.2.2.1
    exact ⟨(integrable_map_measure hopt.1.aestronglyMeasurable (hX_m i).aemeasurable).1 hi,
      (integral_map (hX_m i).aemeasurable hopt.1.aestronglyMeasurable).symm.trans
        (by rw [(hX_law i).map_eq])⟩
  have hfn : (fun ω ↦ ProbabilityTheory.empiricalExpectation
      (fun i : Fin (n + 1) ↦ X i ω) f_star) =
      fun ω ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (n + 1), f_star (X i ω) :=
    funext fun _ ↦ by rw [ProbabilityTheory.empiricalExpectation_def, Fintype.card_fin]
  rw [hfn, integral_const_mul, integral_finsetSum Finset.univ (fun i _ ↦ (hterm i).1)]
  simp_rw [(hterm _).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]; ring

/-- $L^1(\mu)$ linearization of empirical entropic transportation costs
(`sinkhornFINAL.tex:314–345`, `410–420`): for any $\varepsilon > 0$ and $\sigma^2$-subgaussian
marginals $P, Q$, the scaled linearization remainders converge to $0$ in $L^1(\mu)$ in both the
one-sample and two-sample regimes. -/
theorem entropicCost_linearization_L1_tendsto_zero {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X μ) (hX_law : ∀ i, HasLaw (X i) P μ)
    (hY_m : ∀ j, Measurable (Y j)) (hY_ind : iIndepFun Y μ) (hY_law : ∀ j, HasLaw (Y j) Q μ)
    {f_star g_star : EuclideanSpace ℝ (Fin d) → ℝ}
    (hfg_star : IsOptimalPotentialPair ε P Q f_star g_star) :
    let Pn : Ω₀ → ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun ω n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
        Measure (EuclideanSpace ℝ (Fin d)));
    let Qm : Ω₀ → ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun ω m ↦ (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m :
        Measure (EuclideanSpace ℝ (Fin d)));
    (∀ n, Integrable (fun ω ↦ entropicCost ε (Pn ω n) Q) μ ∧
      0 ≤ ∫ ω, entropicCost ε (Pn ω n) Q ∂μ - entropicCost ε P Q ∧
      Integrable (fun ω ↦ |Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (entropicCost ε (Pn ω n) Q - entropicCost ε P Q) -
        Real.sqrt ((n + 1 : ℕ) : ℝ) * (∫ x, f_star x ∂Pn ω n - ∫ x, f_star x ∂P)|) μ) ∧
    (∀ n m, Integrable (fun ω ↦ entropicCost ε (Pn ω n) (Qm ω m)) μ ∧
      Integrable (fun ω ↦
        |Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) /
            (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ))) *
          (entropicCost ε (Pn ω n) (Qm ω m) - entropicCost ε P Q) -
         Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) /
            (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ))) *
          ((∫ x, f_star x ∂Pn ω n - ∫ x, f_star x ∂P) +
           (∫ y, g_star y ∂Qm ω m - ∫ y, g_star y ∂Q))|) μ) ∧
    Tendsto (fun n ↦ ∫ ω, |Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (entropicCost ε (Pn ω n) Q - entropicCost ε P Q) -
        Real.sqrt ((n + 1 : ℕ) : ℝ) * (∫ x, f_star x ∂Pn ω n - ∫ x, f_star x ∂P)| ∂μ)
      atTop (𝓝 0) ∧
    (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n m : ℕ, N ≤ min n m →
      ∫ ω, |Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) /
          (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ))) *
        (entropicCost ε (Pn ω n) (Qm ω m) - entropicCost ε P Q) -
       Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) /
          (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ))) *
        ((∫ x, f_star x ∂Pn ω n - ∫ x, f_star x ∂P) +
         (∫ y, g_star y ∂Qm ω m - ∫ y, g_star y ∂Q))| ∂μ < δ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hε_pos : (0 : ℝ) < ε := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hε)
  let a : ℝ := (Real.sqrt (ε : ℝ))⁻¹
  let X' : ℕ → Ω₀ → E := fun i ω ↦ a • X i ω
  let Y' : ℕ → Ω₀ → E := fun j ω ↦ a • Y j ω
  have hP' := isEuclideanSubgaussian_rescaledMeasure hε hP
  have hQ' := isEuclideanSubgaussian_rescaledMeasure hε hQ
  have hX'_m : ∀ i, Measurable (X' i) := fun i ↦ (continuous_const_smul a).measurable.comp (hX_m i)
  have hY'_m : ∀ j, Measurable (Y' j) := fun j ↦ (continuous_const_smul a).measurable.comp (hY_m j)
  have hX'_ind : iIndepFun X' μ :=
    hX_ind.comp (fun _ z ↦ a • z) (fun _ ↦ (continuous_const_smul a).measurable)
  have hY'_ind : iIndepFun Y' μ :=
    hY_ind.comp (fun _ z ↦ a • z) (fun _ ↦ (continuous_const_smul a).measurable)
  have hX'_law : ∀ i, HasLaw (X' i) (rescaledMeasure ε P) μ := fun i ↦
    ⟨(hX'_m i).aemeasurable, by
      rw [rescaledMeasure_def]
      change μ.map ((fun z ↦ a • z) ∘ X i) = _
      rw [← Measure.map_map (continuous_const_smul a).measurable (hX_m i), (hX_law i).map_eq]⟩
  have hY'_law : ∀ j, HasLaw (Y' j) (rescaledMeasure ε Q) μ := fun j ↦
    ⟨(hY'_m j).aemeasurable, by
      rw [rescaledMeasure_def]
      change μ.map ((fun z ↦ a • z) ∘ Y j) = _
      rw [← Measure.map_map (continuous_const_smul a).measurable (hY_m j), (hY_law j).map_eq]⟩
  have hresc_Pn : ∀ (ω : Ω₀) (n : ℕ),
      rescaledMeasure ε (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) =
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) := fun ω n ↦ by
    rw [empiricalMeasure_eq_fintype, empiricalMeasure_eq_fintype]
    exact rescaledMeasure_empiricalMeasureOfFintype ε (fun i : Fin (n + 1) ↦ X i ω)
  have hresc_Qm : ∀ (ω : Ω₀) (m : ℕ),
      rescaledMeasure ε (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) =
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) := fun ω m ↦ by
    rw [empiricalMeasure_eq_fintype, empiricalMeasure_eq_fintype]
    exact rescaledMeasure_empiricalMeasureOfFintype ε (fun j : Fin (m + 1) ↦ Y j ω)
  obtain ⟨_, _, hnorm_ε⟩ := normalizedPotentialPair_spec hε hP hQ
  obtain ⟨c_sh, hf_sh, hg_sh⟩ := eq_add_const_of_isOptimalPotentialPair hε
    (hnorm_ε.isOptimalPotentialPair hε) hfg_star
  obtain ⟨hf_resc_eq, hg_resc_eq⟩ := normalizedPotential_rescaled_eq hε hP hQ
  let f₀' := normalizedPotentialLeft 1 (rescaledMeasure ε P) (rescaledMeasure ε Q)
  let g₀' := normalizedPotentialRight 1 (rescaledMeasure ε P) (rescaledMeasure ε Q)
  obtain ⟨hf₀'_c, hg₀'_c, hfg₀'⟩ := normalizedPotentialPair_spec one_ne_zero hP' hQ'
  have hfg₀'_opt := hfg₀'.isOptimalPotentialPair one_ne_zero
  have hlin_f : ∀ (ω : Ω₀) (n : ℕ),
      ∫ x, f_star x ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) -
        ∫ x, f_star x ∂P =
      (ε : ℝ) *
        (∫ u, f₀' u ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) -
          ∫ u, f₀' u ∂rescaledMeasure ε P) := fun ω n ↦ by
    obtain ⟨_, hPn'_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) := by
      rw [empiricalMeasure_eq_fintype]
      exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X' i ω)⟩
    obtain ⟨hf₀'_Pn, _, _, _⟩ := unitEntropicCost_sub_linear_bounds hP' hQ' hPn'_sub hfg₀'_opt
      ((normalizedPotentialPair_spec one_ne_zero hPn'_sub hQ').2.2.isOptimalPotentialPair
        one_ne_zero)
    have hf_eq_fn : f_star = fun x ↦ (ε : ℝ) * f₀' (a • x) + c_sh := funext fun x ↦
      (hf_sh x).trans (by rw [hf_resc_eq])
    have hf₀'_dil_Pn : Integrable (fun x : E ↦ (ε : ℝ) * f₀' (a • x))
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) := by
      have hi : Integrable f₀'
          (rescaledMeasure ε
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)) := by
        rwa [hresc_Pn]
      rw [rescaledMeasure_def, integrable_map_measure hf₀'_c.continuous.aestronglyMeasurable
        (continuous_const_smul a).measurable.aemeasurable] at hi
      exact hi.const_mul (ε : ℝ)
    have hf₀'_dil_P : Integrable (fun x : E ↦ (ε : ℝ) * f₀' (a • x)) P := by
      have hi : Integrable f₀' (rescaledMeasure ε P) :=
        ((isOptimalPotentialPair_iff 1 _ _ f₀' g₀').1 hfg₀'_opt).2.2.1
      rw [rescaledMeasure_def, integrable_map_measure hf₀'_c.continuous.aestronglyMeasurable
        (continuous_const_smul a).measurable.aemeasurable] at hi
      exact hi.const_mul (ε : ℝ)
    rw [hf_eq_fn, integral_add hf₀'_dil_Pn (integrable_const c_sh),
      integral_add hf₀'_dil_P (integrable_const c_sh), integral_const, integral_const,
      probReal_univ, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    have hmap_Pn : ∫ x, f₀' (a • x)
        ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) =
        ∫ u, f₀' u ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) := by
      rw [← hresc_Pn, rescaledMeasure_def,
        integral_map (continuous_const_smul a).measurable.aemeasurable
          hf₀'_c.continuous.aestronglyMeasurable]
    have hmap_P : ∫ x, f₀' (a • x) ∂P = ∫ u, f₀' u ∂rescaledMeasure ε P := by
      rw [rescaledMeasure_def,
        integral_map (continuous_const_smul a).measurable.aemeasurable
          hf₀'_c.continuous.aestronglyMeasurable]
    rw [hmap_Pn, hmap_P]; ring
  have hlin_g : ∀ (ω : Ω₀) (m : ℕ),
      ∫ y, g_star y ∂(TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) -
        ∫ y, g_star y ∂Q =
      (ε : ℝ) *
        (∫ v, g₀' v ∂(TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) -
          ∫ v, g₀' v ∂rescaledMeasure ε Q) := fun ω m ↦ by
    obtain ⟨_, hQm'_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) := by
      rw [empiricalMeasure_eq_fintype]
      exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun j : Fin (m + 1) ↦ Y' j ω)⟩
    have hg_eq_fn : g_star = fun y ↦ (ε : ℝ) * g₀' (a • y) - c_sh := funext fun y ↦
      (hg_sh y).trans (by rw [hg_resc_eq])
    have hg₀'_dil_Qm : Integrable (fun y : E ↦ (ε : ℝ) * g₀' (a • y))
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) := by
      have hi : Integrable g₀'
          (rescaledMeasure ε
            (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E)) := by
        rw [hresc_Qm]
        exact (unitEntropicCost_sub_linear_bounds_right hP' hQ' hQm'_sub hfg₀'_opt
          ((normalizedPotentialPair_spec one_ne_zero hP' hQm'_sub).2.2.isOptimalPotentialPair
            one_ne_zero)).1
      rw [rescaledMeasure_def, integrable_map_measure hg₀'_c.continuous.aestronglyMeasurable
        (continuous_const_smul a).measurable.aemeasurable] at hi
      exact hi.const_mul (ε : ℝ)
    have hg₀'_dil_Q : Integrable (fun y : E ↦ (ε : ℝ) * g₀' (a • y)) Q := by
      have hi : Integrable g₀' (rescaledMeasure ε Q) :=
        ((isOptimalPotentialPair_iff 1 _ _ f₀' g₀').1 hfg₀'_opt).2.2.2.1
      rw [rescaledMeasure_def, integrable_map_measure hg₀'_c.continuous.aestronglyMeasurable
        (continuous_const_smul a).measurable.aemeasurable] at hi
      exact hi.const_mul (ε : ℝ)
    rw [hg_eq_fn, integral_sub hg₀'_dil_Qm (integrable_const c_sh),
      integral_sub hg₀'_dil_Q (integrable_const c_sh), integral_const, integral_const,
      probReal_univ, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
    have hmap_Qm : ∫ y, g₀' (a • y)
        ∂(TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) =
        ∫ v, g₀' v ∂(TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) := by
      rw [← hresc_Qm, rescaledMeasure_def,
        integral_map (continuous_const_smul a).measurable.aemeasurable
          hg₀'_c.continuous.aestronglyMeasurable]
    have hmap_Q : ∫ y, g₀' (a • y) ∂Q = ∫ v, g₀' v ∂rescaledMeasure ε Q := by
      rw [rescaledMeasure_def,
        integral_map (continuous_const_smul a).measurable.aemeasurable
          hg₀'_c.continuous.aestronglyMeasurable]
    rw [hmap_Qm, hmap_Q]; ring
  let s := (d + 1) / 2 + 1
  have hds : d < 2 * s := by dsimp only [s]; omega
  obtain ⟨C_gn, hCgn_pos, hgn_sq⟩ := integral_dualNormGs_empiricalProcessGn_sq_le (d := d) hds
  obtain ⟨hint_pot1, hint_pot2, hlim_pot1_f, _, hlim_pot2⟩ :=
    tendsto_integral_normGs_empiricalPotentials_sq s one_ne_zero hP' hQ'
      hX'_m hX'_ind hX'_law hY'_m hY'_ind hY'_law
  obtain ⟨hint_potQ, _, hlim_potQ_f, hlim_potQ_g, _⟩ :=
    tendsto_integral_normGs_empiricalPotentials_sq s one_ne_zero hQ' hP'
      hY'_m hY'_ind hY'_law hX'_m hX'_ind hX'_law
  obtain ⟨hint_cost1, hint_cost2⟩ := integrable_entropicCost_empirical ε hP hQ
    hX_m hX_law hY_m hY_law hε
  let M_gn := C_gn * (1 + (a * σ) ^ d) * (1 + (a * σ) ^ (2 * max 3 (s + 1)))
  have hMgn_nn : 0 ≤ M_gn := by have := hP'.sigma_pos; dsimp only [M_gn]; positivity
  -- (i) One-sample bound and bias nonnegativity
  have h1_bound : ∀ n : ℕ,
      let Pn_n := fun ω ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E);
      let R₁ := fun ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) * (entropicCost ε (Pn_n ω) Q -
          entropicCost ε P Q) -
        Real.sqrt ((n + 1 : ℕ) : ℝ) * (∫ x, f_star x ∂Pn_n ω - ∫ x, f_star x ∂P);
      0 ≤ ∫ ω, entropicCost ε (Pn_n ω) Q ∂μ - entropicCost ε P Q ∧
      Integrable (fun ω ↦ |R₁ ω|) μ ∧
      ∫ ω, |R₁ ω| ∂μ ≤ (ε : ℝ) * Real.sqrt M_gn *
        Real.sqrt (∫ ω, (normGs s (normalizedPotentialLeft 1
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
          (rescaledMeasure ε Q) - f₀')) ^ 2 ∂μ) := by
    intro n
    let Pn_n := fun ω ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
    let R₁ := fun ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (entropicCost ε (Pn_n ω) Q - entropicCost ε P Q) -
      Real.sqrt ((n + 1 : ℕ) : ℝ) * (∫ x, f_star x ∂Pn_n ω - ∫ x, f_star x ∂P)
    have hpt : ∀ ω, 0 ≤ entropicCost ε (Pn_n ω) Q - entropicCost ε P Q -
          (∫ x, f_star x ∂Pn_n ω - ∫ x, f_star x ∂P) ∧
        |R₁ ω| ≤ (ε : ℝ) *
          (|dualNormGs s (empiricalProcessGn (rescaledMeasure ε P)
              (fun i : Fin (n + 1) ↦ X' i ω))| *
           |normGs s (normalizedPotentialLeft 1
              (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
              (rescaledMeasure ε Q) - f₀')|) := fun ω ↦ by
      obtain ⟨_, hPn'_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) := by
        rw [empiricalMeasure_eq_fintype]
        exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X' i ω)⟩
      obtain ⟨_, _, hfg_n'⟩ := normalizedPotentialPair_spec one_ne_zero hPn'_sub hQ'
      obtain ⟨_, _, hlo, hhi⟩ := unitEntropicCost_sub_linear_bounds hP' hQ' hPn'_sub
        hfg₀'_opt (hfg_n'.isOptimalPotentialPair one_ne_zero)
      have hdiff_eq : entropicCost ε (Pn_n ω) Q - entropicCost ε P Q -
          (∫ x, f_star x ∂Pn_n ω - ∫ x, f_star x ∂P) =
          (ε : ℝ) * ((unitEntropicCost
              (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
              (rescaledMeasure ε Q) -
            unitEntropicCost (rescaledMeasure ε P) (rescaledMeasure ε Q)) -
           (∫ u, f₀' u ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) -
            ∫ u, f₀' u ∂rescaledMeasure ε P)) := by
        dsimp only [Pn_n]
        rw [entropicCost_eq_mul_unitEntropicCost_rescaled hε _ Q,
          entropicCost_eq_mul_unitEntropicCost_rescaled hε P Q, hresc_Pn, hlin_f]
        ring
      have hnn := mul_nonneg hε_pos.le hlo
      rw [← hdiff_eq] at hnn
      have hR_eq : R₁ ω = Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (entropicCost ε (Pn_n ω) Q - entropicCost ε P Q -
            (∫ x, f_star x ∂Pn_n ω - ∫ x, f_star x ∂P)) := by dsimp only [R₁]; ring
      refine ⟨hnn, ?_⟩
      rw [hR_eq, abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hnn), hdiff_eq, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
      have hgn_eq : Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (∫ u, (normalizedPotentialLeft 1
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
            (rescaledMeasure ε Q) u - f₀' u)
            ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E) -
           ∫ u, (normalizedPotentialLeft 1
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
            (rescaledMeasure ε Q) u - f₀' u) ∂rescaledMeasure ε P) =
          empiricalProcessGn (rescaledMeasure ε P) (fun i : Fin (n + 1) ↦ X' i ω)
            (normalizedPotentialLeft 1
              (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
              (rescaledMeasure ε Q) - f₀') := by
        rw [empiricalProcessGn_def, Fintype.card_fin]
        congr 1; congr 1
        rw [integral_empiricalMeasure_eq_empiricalExpectation (fun i ↦ X' i ω) n]
        rfl
      have hmem := (normalizedPotential_diff_mem_weightedSpaceGs s hP' hQ' hPn'_sub hQ').1
      exact (mul_le_mul_of_nonneg_left hhi (Real.sqrt_nonneg _)).trans
        ((le_of_eq hgn_eq).trans ((le_abs_self _).trans
          ((abs_empiricalProcessGn_le_dualNormGs_mul hP' _ hmem).trans
            (mul_le_mul (le_abs_self _) (le_abs_self _) (normGs_nonneg _ _) (abs_nonneg _)))))
    obtain ⟨hlin_i, hlin_zero⟩ := integrable_and_integral_empirical_potential hfg_star
      hX_m hX_law n
    have hc_sub : Integrable (fun ω ↦ entropicCost ε (Pn_n ω) Q - entropicCost ε P Q) μ :=
      (hint_cost1 n).sub (integrable_const _)
    have hbias_nn : 0 ≤ ∫ ω, entropicCost ε (Pn_n ω) Q ∂μ - entropicCost ε P Q := by
      have h1 : 0 ≤ ∫ ω, (entropicCost ε (Pn_n ω) Q - entropicCost ε P Q -
          (∫ x, f_star x ∂Pn_n ω - ∫ x, f_star x ∂P)) ∂μ :=
        integral_nonneg fun ω ↦ (hpt ω).1
      rw [integral_sub hc_sub hlin_i,
        integral_sub (hint_cost1 n) (integrable_const _), integral_const, hlin_zero, sub_zero]
        at h1
      have hu : μ.real univ = 1 := by simp
      rwa [smul_eq_mul, hu, one_mul] at h1
    have hR_int_raw : Integrable R₁ μ := (hc_sub.const_mul _).sub (hlin_i.const_mul _)
    obtain ⟨hgn_i, hgn_b⟩ := hgn_sq hP' hX'_m hX'_ind hX'_law n
    obtain ⟨habs_i, habs_b⟩ := integrable_abs_le_const_mul_sqrt_mul_sqrt hε_pos.le
      hR_int_raw.aestronglyMeasurable hgn_i (hint_pot1 n).1 (fun ω ↦ (hpt ω).2)
    refine ⟨hbias_nn, habs_i, habs_b.trans ?_⟩
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgn_b) hε_pos.le) (Real.sqrt_nonneg _)
  -- (ii) Two-sample telescoping bound
  let u₀ := normalizedPotentialRight 1 (rescaledMeasure ε Q) (rescaledMeasure ε P)
  let v₀ := normalizedPotentialLeft 1 (rescaledMeasure ε Q) (rescaledMeasure ε P)
  obtain ⟨_, _, hfg_QP⟩ := normalizedPotentialPair_spec one_ne_zero hQ' hP'
  have hfg_QP_opt := hfg_QP.isOptimalPotentialPair one_ne_zero
  obtain ⟨c_QP, hu₀_sh, hv₀_sh⟩ := eq_add_const_of_isOptimalPotentialPair one_ne_zero hfg₀'_opt
    (isOptimalPotentialPair_symm hfg_QP_opt)
  have h2_bound : ∀ n m : ℕ,
      let Pn_n := fun ω ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E);
      let Qm_m := fun ω ↦ (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E);
      let r := Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) /
        (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ)));
      let R₂ := fun ω ↦ r * (entropicCost ε (Pn_n ω) (Qm_m ω) - entropicCost ε P Q) -
        r * ((∫ x, f_star x ∂Pn_n ω - ∫ x, f_star x ∂P) +
             (∫ y, g_star y ∂Qm_m ω - ∫ y, g_star y ∂Q));
      Integrable (fun ω ↦ |R₂ ω|) μ ∧
      ∫ ω, |R₂ ω| ∂μ ≤ (ε : ℝ) * Real.sqrt M_gn *
        (Real.sqrt (∫ ω, (normGs s (normalizedPotentialRight 1
            (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E)
            (rescaledMeasure ε P) - u₀)) ^ 2 ∂μ) +
         Real.sqrt (∫ ω, (normGs s (normalizedPotentialLeft 1
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
            (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) - f₀')) ^ 2 ∂μ) +
         Real.sqrt (∫ ω, (normGs s (normalizedPotentialLeft 1
            (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E)
            (rescaledMeasure ε P) - v₀)) ^ 2 ∂μ)) := by
    intro n m
    let Pn_n := fun ω ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
    let Qm_m := fun ω ↦ (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E)
    let r := Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) /
      (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ)))
    let R₂ := fun ω ↦ r * (entropicCost ε (Pn_n ω) (Qm_m ω) - entropicCost ε P Q) -
      r * ((∫ x, f_star x ∂Pn_n ω - ∫ x, f_star x ∂P) +
           (∫ y, g_star y ∂Qm_m ω - ∫ y, g_star y ∂Q))
    have hr_le_n : r ≤ Real.sqrt ((n + 1 : ℕ) : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
      linarith
    have hr_le_m : r ≤ Real.sqrt ((m + 1 : ℕ) : ℝ) := by
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_iff₀ (by positivity)]
      have : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := sq_nonneg _
      linarith
    let A_P := fun ω ↦ dualNormGs s (empiricalProcessGn (rescaledMeasure ε P)
      (fun i : Fin (n + 1) ↦ X' i ω))
    let A_Q := fun ω ↦ dualNormGs s (empiricalProcessGn (rescaledMeasure ε Q)
      (fun j : Fin (m + 1) ↦ Y' j ω))
    let B₁ := fun ω ↦ normGs s (normalizedPotentialRight 1
      (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E)
      (rescaledMeasure ε P) - u₀)
    let B₂ := fun ω ↦ normGs s (normalizedPotentialLeft 1
      (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
      (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) - f₀')
    let B₃ := fun ω ↦ normGs s (normalizedPotentialLeft 1
      (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E)
      (rescaledMeasure ε P) - v₀)
    have hpt2 : ∀ ω, |R₂ ω| ≤ (ε : ℝ) * (|A_P ω| * |B₁ ω|) +
        (ε : ℝ) * (|A_P ω| * |B₂ ω|) + (ε : ℝ) * (|A_Q ω| * |B₃ ω|) := fun ω ↦ by
      let Pn'_ω := (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
      let Qm'_ω := (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E)
      obtain ⟨_, hPn'_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ Pn'_ω := by
        dsimp only [Pn'_ω]; rw [empiricalMeasure_eq_fintype]
        exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ X' i ω)⟩
      obtain ⟨_, hQm'_sub⟩ : ∃ τ, IsEuclideanSubgaussian τ Qm'_ω := by
        dsimp only [Qm'_ω]; rw [empiricalMeasure_eq_fintype]
        exact ⟨_, isEuclideanSubgaussian_empiricalMeasureOfFintype (fun j : Fin (m + 1) ↦ Y' j ω)⟩
      let u_m := normalizedPotentialRight 1 Qm'_ω (rescaledMeasure ε P)
      let v_m := normalizedPotentialLeft 1 Qm'_ω (rescaledMeasure ε P)
      let fnm := normalizedPotentialLeft 1 Pn'_ω Qm'_ω
      let gnm := normalizedPotentialRight 1 Pn'_ω Qm'_ω
      have huv_m : IsOptimalPotentialPair 1 (rescaledMeasure ε P) Qm'_ω u_m v_m :=
        isOptimalPotentialPair_symm
          ((normalizedPotentialPair_spec one_ne_zero hQm'_sub hP').2.2.isOptimalPotentialPair
            one_ne_zero)
      have hfnm_opt :=
        (normalizedPotentialPair_spec one_ne_zero hPn'_sub hQm'_sub).2.2.isOptimalPotentialPair
          one_ne_zero
      obtain ⟨hu_m_Pn, hfnm_P, hlo1, hhi1⟩ := unitEntropicCost_sub_linear_bounds
        hP' hQm'_sub hPn'_sub huv_m hfnm_opt
      obtain ⟨_, hv_m_Q, hlo3, hhi3⟩ := unitEntropicCost_sub_linear_bounds_right
        hP' hQ' hQm'_sub hfg₀'_opt huv_m
      obtain ⟨hf₀'_Pn, _, _, _⟩ := unitEntropicCost_sub_linear_bounds hP' hQ' hPn'_sub
        hfg₀'_opt
        ((normalizedPotentialPair_spec one_ne_zero hPn'_sub hQ').2.2.isOptimalPotentialPair
          one_ne_zero)
      have hu₀_P : Integrable u₀ (rescaledMeasure ε P) :=
        ((isOptimalPotentialPair_iff 1 _ _ v₀ u₀).1 hfg_QP_opt).2.2.2.1
      have hf₀'_P : Integrable f₀' (rescaledMeasure ε P) :=
        ((isOptimalPotentialPair_iff 1 _ _ f₀' g₀').1 hfg₀'_opt).2.2.1
      have hu_m_P : Integrable u_m (rescaledMeasure ε P) :=
        ((isOptimalPotentialPair_iff 1 _ _ u_m v_m).1 huv_m).2.2.1
      have hfnm_Pn : Integrable fnm Pn'_ω :=
        ((isOptimalPotentialPair_iff 1 _ _ fnm gnm).1 hfnm_opt).2.2.1
      have hu₀_Pn : Integrable u₀ Pn'_ω := by
        have hfn : u₀ = fun x ↦ f₀' x + c_QP := funext hu₀_sh
        rw [hfn]; exact hf₀'_Pn.add (integrable_const _)
      have hshift_u₀ : ∫ x, u₀ x ∂Pn'_ω - ∫ x, u₀ x ∂rescaledMeasure ε P =
          ∫ x, f₀' x ∂Pn'_ω - ∫ x, f₀' x ∂rescaledMeasure ε P := by
        have hfn : u₀ = fun x ↦ f₀' x + c_QP := funext hu₀_sh
        rw [hfn, integral_add hf₀'_Pn (integrable_const _),
          integral_add hf₀'_P (integrable_const _), integral_const, integral_const,
          probReal_univ, probReal_univ, one_smul]
        ring
      have hshift_v₀ : ∫ y, (v_m y - g₀' y) ∂Qm'_ω - ∫ y, (v_m y - g₀' y) ∂rescaledMeasure ε Q =
          ∫ y, (v_m y - v₀ y) ∂Qm'_ω - ∫ y, (v_m y - v₀ y) ∂rescaledMeasure ε Q := by
        have hfn : (fun y ↦ v_m y - g₀' y) = fun y ↦ (v_m y - v₀ y) - c_QP :=
          funext fun y ↦ by have := hv₀_sh y; linarith
        have hv_Qm : Integrable v_m Qm'_ω :=
          ((isOptimalPotentialPair_iff 1 _ _ u_m v_m).1 huv_m).2.2.2.1
        have hv₀_Qm : Integrable v₀ Qm'_ω := by
          have hg_Qm : Integrable g₀' Qm'_ω :=
            (unitEntropicCost_sub_linear_bounds_right hP' hQ' hQm'_sub hfg₀'_opt huv_m).1
          have hveq : v₀ = fun y ↦ g₀' y - c_QP := funext hv₀_sh
          rw [hveq]; exact hg_Qm.sub (integrable_const _)
        have hv₀_Q : Integrable v₀ (rescaledMeasure ε Q) :=
          ((isOptimalPotentialPair_iff 1 _ _ v₀ u₀).1 hfg_QP_opt).2.2.1
        have hsub_Qm : Integrable (fun y ↦ v_m y - v₀ y) Qm'_ω := hv_Qm.sub hv₀_Qm
        have hsub_Q : Integrable (fun y ↦ v_m y - v₀ y) (rescaledMeasure ε Q) := hv_m_Q.sub hv₀_Q
        rw [hfn, integral_sub hsub_Qm (integrable_const _),
          integral_sub hsub_Q (integrable_const _), integral_const, integral_const,
          probReal_univ, probReal_univ, one_smul]
        ring
      -- Telescope `Δ₁ := S_1(Pn', Qm') - S_1(P', Qm') - ∫ f₀' d(Pn' - P')`
      let Δ₁ := (unitEntropicCost Pn'_ω Qm'_ω - unitEntropicCost (rescaledMeasure ε P) Qm'_ω) -
        (∫ x, f₀' x ∂Pn'_ω - ∫ x, f₀' x ∂rescaledMeasure ε P)
      let I_u := ∫ x, (u_m x - u₀ x) ∂Pn'_ω - ∫ x, (u_m x - u₀ x) ∂rescaledMeasure ε P
      let I_f := ∫ x, (fnm x - f₀' x) ∂Pn'_ω - ∫ x, (fnm x - f₀' x) ∂rescaledMeasure ε P
      have hΔ₁_lo : I_u ≤ Δ₁ := by
        dsimp only [Δ₁, I_u]
        rw [integral_sub hu_m_Pn hu₀_Pn, integral_sub hu_m_P hu₀_P]
        linarith [hlo1, hshift_u₀]
      have hΔ₁_hi : Δ₁ ≤ I_f := by
        dsimp only [Δ₁, I_f]
        rw [integral_sub hfnm_Pn hu_m_Pn, integral_sub hfnm_P hu_m_P] at hhi1
        rw [integral_sub hfnm_Pn hf₀'_Pn, integral_sub hfnm_P hf₀'_P]
        linarith
      have hΔ₁_abs : |Δ₁| ≤ |I_u| + |I_f| := by
        rw [abs_le]
        exact ⟨by linarith [neg_abs_le I_u, abs_nonneg I_f],
               by linarith [le_abs_self I_f, abs_nonneg I_u]⟩
      let Δ₃ := (unitEntropicCost (rescaledMeasure ε P) Qm'_ω -
          unitEntropicCost (rescaledMeasure ε P) (rescaledMeasure ε Q)) -
        (∫ y, g₀' y ∂Qm'_ω - ∫ y, g₀' y ∂rescaledMeasure ε Q)
      let I_v := ∫ y, (v_m y - v₀ y) ∂Qm'_ω - ∫ y, (v_m y - v₀ y) ∂rescaledMeasure ε Q
      have hΔ₃_abs : |Δ₃| ≤ |I_v| := by
        rw [abs_of_nonneg hlo3]
        exact (hhi3.trans_eq hshift_v₀).trans (le_abs_self _)
      have hR₂_eq : R₂ ω = (ε : ℝ) * (r * (Δ₁ + Δ₃)) := by
        dsimp only [R₂, Pn_n, Qm_m, Δ₁, Δ₃, Pn'_ω, Qm'_ω]
        rw [entropicCost_eq_mul_unitEntropicCost_rescaled hε _ _,
          entropicCost_eq_mul_unitEntropicCost_rescaled hε P Q, hresc_Pn, hresc_Qm,
          hlin_f, hlin_g]
        ring
      have hI_u_bd : r * |I_u| ≤ |A_P ω| * |B₁ ω| := by
        have hmem := (normalizedPotential_diff_mem_weightedSpaceGs s hQ' hP' hQm'_sub hP').2
        have hgn : Real.sqrt ((n + 1 : ℕ) : ℝ) * |I_u| =
            |empiricalProcessGn (rescaledMeasure ε P) (fun i : Fin (n + 1) ↦ X' i ω)
              (u_m - u₀)| := by
          rw [empiricalProcessGn_def, Fintype.card_fin, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          congr 2; dsimp only [I_u, Pn'_ω]
          rw [integral_empiricalMeasure_eq_empiricalExpectation (fun i ↦ X' i ω) n]
          rfl
        exact (mul_le_mul_of_nonneg_right hr_le_n (abs_nonneg _)).trans
          ((le_of_eq hgn).trans ((abs_empiricalProcessGn_le_dualNormGs_mul hP' _ hmem).trans
            (mul_le_mul (le_abs_self _) (le_abs_self _) (normGs_nonneg _ _) (abs_nonneg _))))
      have hI_f_bd : r * |I_f| ≤ |A_P ω| * |B₂ ω| := by
        have hmem := (normalizedPotential_diff_mem_weightedSpaceGs s hP' hQ' hPn'_sub hQm'_sub).1
        have hgn : Real.sqrt ((n + 1 : ℕ) : ℝ) * |I_f| =
            |empiricalProcessGn (rescaledMeasure ε P) (fun i : Fin (n + 1) ↦ X' i ω)
              (fnm - f₀')| := by
          rw [empiricalProcessGn_def, Fintype.card_fin, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          congr 2; dsimp only [I_f, Pn'_ω]
          rw [integral_empiricalMeasure_eq_empiricalExpectation (fun i ↦ X' i ω) n]
          rfl
        exact (mul_le_mul_of_nonneg_right hr_le_n (abs_nonneg _)).trans
          ((le_of_eq hgn).trans ((abs_empiricalProcessGn_le_dualNormGs_mul hP' _ hmem).trans
            (mul_le_mul (le_abs_self _) (le_abs_self _) (normGs_nonneg _ _) (abs_nonneg _))))
      have hI_v_bd : r * |I_v| ≤ |A_Q ω| * |B₃ ω| := by
        have hmem := (normalizedPotential_diff_mem_weightedSpaceGs s hQ' hP' hQm'_sub hP').1
        have hgn : Real.sqrt ((m + 1 : ℕ) : ℝ) * |I_v| =
            |empiricalProcessGn (rescaledMeasure ε Q) (fun j : Fin (m + 1) ↦ Y' j ω)
              (v_m - v₀)| := by
          rw [empiricalProcessGn_def, Fintype.card_fin, abs_mul,
            abs_of_nonneg (Real.sqrt_nonneg _)]
          congr 2; dsimp only [I_v, Qm'_ω]
          rw [integral_empiricalMeasure_eq_empiricalExpectation (fun j ↦ Y' j ω) m]
          rfl
        exact (mul_le_mul_of_nonneg_right hr_le_m (abs_nonneg _)).trans
          ((le_of_eq hgn).trans ((abs_empiricalProcessGn_le_dualNormGs_mul hQ' _ hmem).trans
            (mul_le_mul (le_abs_self _) (le_abs_self _) (normGs_nonneg _ _) (abs_nonneg _))))
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      rw [hR₂_eq, abs_mul, abs_of_nonneg hε_pos.le, abs_mul, abs_of_nonneg hr_nn]
      have hsum_abs : |Δ₁ + Δ₃| ≤ |I_u| + |I_f| + |I_v| :=
        (abs_add_le Δ₁ Δ₃).trans (add_le_add hΔ₁_abs hΔ₃_abs)
      calc (ε : ℝ) * (r * |Δ₁ + Δ₃|)
        _ ≤ (ε : ℝ) * (r * (|I_u| + |I_f| + |I_v|)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_abs hr_nn) hε_pos.le
        _ = (ε : ℝ) * (r * |I_u|) + (ε : ℝ) * (r * |I_f|) + (ε : ℝ) * (r * |I_v|) := by ring
        _ ≤ (ε : ℝ) * (|A_P ω| * |B₁ ω|) + (ε : ℝ) * (|A_P ω| * |B₂ ω|) +
              (ε : ℝ) * (|A_Q ω| * |B₃ ω|) :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left hI_u_bd hε_pos.le)
              (mul_le_mul_of_nonneg_left hI_f_bd hε_pos.le))
              (mul_le_mul_of_nonneg_left hI_v_bd hε_pos.le)
    obtain ⟨hlin_f_i, _⟩ := integrable_and_integral_empirical_potential hfg_star hX_m hX_law n
    obtain ⟨hlin_g_i, _⟩ := integrable_and_integral_empirical_potential
      (isOptimalPotentialPair_symm hfg_star) hY_m hY_law m
    have hR₂_int_raw : Integrable R₂ μ :=
      (((hint_cost2 n m).sub (integrable_const _)).const_mul _).sub
        ((hlin_f_i.add hlin_g_i).const_mul _)
    obtain ⟨hgnP_i, hgnP_b⟩ := hgn_sq hP' hX'_m hX'_ind hX'_law n
    obtain ⟨hgnQ_i, hgnQ_b⟩ := hgn_sq hQ' hY'_m hY'_ind hY'_law m
    have hm_AP : Measurable A_P :=
      (measurable_dualNormGs_empiricalProcessGn hP').comp
        (Measurable.of_eval fun i : Fin (n + 1) ↦ hX'_m i)
    have hm_AQ : Measurable A_Q :=
      (measurable_dualNormGs_empiricalProcessGn hQ').comp
        (Measurable.of_eval fun j : Fin (m + 1) ↦ hY'_m j)
    -- Bound each of the 3 Cauchy-Schwarz terms by AM-GM majorants without needing `Measurable B_i`
    have hcs1 := integrable_abs_le_const_mul_sqrt_mul_sqrt (R := fun ω ↦
        (ε : ℝ) * (|A_P ω| * (Real.sqrt ((B₁ ω) ^ 2))))
      hε_pos.le ((hm_AP.aestronglyMeasurable.norm.mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable (hint_potQ m).2.aestronglyMeasurable)
        ).const_mul _)
      hgnP_i (hint_potQ m).2
      (fun ω ↦ by
        rw [Real.sqrt_sq (normGs_nonneg _ _), abs_of_nonneg (mul_nonneg hε_pos.le
          (mul_nonneg (abs_nonneg _) (normGs_nonneg _ _)))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)) hε_pos.le)
    have hcs2 := integrable_abs_le_const_mul_sqrt_mul_sqrt (R := fun ω ↦
        (ε : ℝ) * (|A_P ω| * (Real.sqrt ((B₂ ω) ^ 2))))
      hε_pos.le ((hm_AP.aestronglyMeasurable.norm.mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable (hint_pot2 n m).1.aestronglyMeasurable)
        ).const_mul _)
      hgnP_i (hint_pot2 n m).1
      (fun ω ↦ by
        rw [Real.sqrt_sq (normGs_nonneg _ _), abs_of_nonneg (mul_nonneg hε_pos.le
          (mul_nonneg (abs_nonneg _) (normGs_nonneg _ _)))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)) hε_pos.le)
    have hcs3 := integrable_abs_le_const_mul_sqrt_mul_sqrt (R := fun ω ↦
        (ε : ℝ) * (|A_Q ω| * (Real.sqrt ((B₃ ω) ^ 2))))
      hε_pos.le ((hm_AQ.aestronglyMeasurable.norm.mul
        (Real.continuous_sqrt.comp_aestronglyMeasurable (hint_potQ m).1.aestronglyMeasurable)
        ).const_mul _)
      hgnQ_i (hint_potQ m).1
      (fun ω ↦ by
        rw [Real.sqrt_sq (normGs_nonneg _ _), abs_of_nonneg (mul_nonneg hε_pos.le
          (mul_nonneg (abs_nonneg _) (normGs_nonneg _ _)))]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (le_abs_self _) (abs_nonneg _)) hε_pos.le)
    have hmaj_eq : ∀ ω, (ε : ℝ) * (|A_P ω| * |B₁ ω|) + (ε : ℝ) * (|A_P ω| * |B₂ ω|) +
          (ε : ℝ) * (|A_Q ω| * |B₃ ω|) =
        |(ε : ℝ) * (|A_P ω| * Real.sqrt ((B₁ ω) ^ 2))| +
        |(ε : ℝ) * (|A_P ω| * Real.sqrt ((B₂ ω) ^ 2))| +
        |(ε : ℝ) * (|A_Q ω| * Real.sqrt ((B₃ ω) ^ 2))| := fun ω ↦ by
      have hb1 := normGs_nonneg s (normalizedPotentialRight 1
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E)
        (rescaledMeasure ε P) - u₀)
      have hb2 := normGs_nonneg s (normalizedPotentialLeft 1
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) - f₀')
      have hb3 := normGs_nonneg s (normalizedPotentialLeft 1
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E)
        (rescaledMeasure ε P) - v₀)
      change _ = |(ε : ℝ) * (|A_P ω| * Real.sqrt ((B₁ ω) ^ 2))| + _ + _
      rw [Real.sqrt_sq hb1, Real.sqrt_sq hb2, Real.sqrt_sq hb3,
        abs_of_nonneg hb1, abs_of_nonneg hb2, abs_of_nonneg hb3,
        abs_of_nonneg (mul_nonneg hε_pos.le (mul_nonneg (abs_nonneg _) hb1)),
        abs_of_nonneg (mul_nonneg hε_pos.le (mul_nonneg (abs_nonneg _) hb2)),
        abs_of_nonneg (mul_nonneg hε_pos.le (mul_nonneg (abs_nonneg _) hb3))]
    have hcs12 : Integrable (fun ω ↦
        |(ε : ℝ) * (|A_P ω| * Real.sqrt ((B₁ ω) ^ 2))| +
        |(ε : ℝ) * (|A_P ω| * Real.sqrt ((B₂ ω) ^ 2))|) μ := hcs1.1.add hcs2.1
    have hdom_sum : Integrable (fun ω ↦
        |(ε : ℝ) * (|A_P ω| * Real.sqrt ((B₁ ω) ^ 2))| +
        |(ε : ℝ) * (|A_P ω| * Real.sqrt ((B₂ ω) ^ 2))| +
        |(ε : ℝ) * (|A_Q ω| * Real.sqrt ((B₃ ω) ^ 2))|) μ := hcs12.add hcs3.1
    have hR₂_abs_i : Integrable (fun ω ↦ |R₂ ω|) μ :=
      hdom_sum.mono' (hR₂_int_raw.aestronglyMeasurable.norm.congr
        (ae_of_all _ fun _ ↦ Real.norm_eq_abs _))
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]; exact (hpt2 ω).trans_eq (hmaj_eq ω))
    refine ⟨hR₂_abs_i, ?_⟩
    calc ∫ ω, |R₂ ω| ∂μ
      _ ≤ ∫ ω, (|(ε : ℝ) * (|A_P ω| * Real.sqrt ((B₁ ω) ^ 2))| +
            |(ε : ℝ) * (|A_P ω| * Real.sqrt ((B₂ ω) ^ 2))| +
            |(ε : ℝ) * (|A_Q ω| * Real.sqrt ((B₃ ω) ^ 2))|) ∂μ :=
          integral_mono hR₂_abs_i hdom_sum fun ω ↦ (hpt2 ω).trans_eq (hmaj_eq ω)
      _ = ∫ ω, |(ε : ℝ) * (|A_P ω| * Real.sqrt ((B₁ ω) ^ 2))| ∂μ +
          ∫ ω, |(ε : ℝ) * (|A_P ω| * Real.sqrt ((B₂ ω) ^ 2))| ∂μ +
          ∫ ω, |(ε : ℝ) * (|A_Q ω| * Real.sqrt ((B₃ ω) ^ 2))| ∂μ := by
          rw [integral_add hcs12 hcs3.1, integral_add hcs1.1 hcs2.1]
      _ ≤ (ε : ℝ) * Real.sqrt M_gn *
            (Real.sqrt (∫ ω, (B₁ ω) ^ 2 ∂μ) + Real.sqrt (∫ ω, (B₂ ω) ^ 2 ∂μ) +
             Real.sqrt (∫ ω, (B₃ ω) ^ 2 ∂μ)) := by
          have h1 := hcs1.2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgnP_b) hε_pos.le)
            (Real.sqrt_nonneg _))
          have h2 := hcs2.2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgnP_b) hε_pos.le)
            (Real.sqrt_nonneg _))
          have h3 := hcs3.2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hgnQ_b) hε_pos.le)
            (Real.sqrt_nonneg _))
          linarith
  refine ⟨fun n ↦ ⟨hint_cost1 n, (h1_bound n).1, (h1_bound n).2.1⟩,
    fun n m ↦ ⟨hint_cost2 n m, (h2_bound n m).1⟩, ?_, fun δ hδ ↦ ?_⟩
  · refine squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _)
      (fun n ↦ (h1_bound n).2.2) ?_
    have ht := (Real.continuous_sqrt.tendsto 0).comp hlim_pot1_f
    rw [Real.sqrt_zero] at ht
    have ht' : Tendsto (fun n ↦ (ε : ℝ) * Real.sqrt M_gn *
        Real.sqrt (∫ ω, (normGs s (normalizedPotentialLeft 1
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
          (rescaledMeasure ε Q) - f₀')) ^ 2 ∂μ)) atTop
        (𝓝 ((ε : ℝ) * Real.sqrt M_gn * 0)) := ht.const_mul ((ε : ℝ) * Real.sqrt M_gn)
    rwa [mul_zero] at ht'
  · let C_top := (ε : ℝ) * Real.sqrt M_gn + 1
    have hC_pos : 0 < C_top := by dsimp only [C_top]; positivity
    let η := (δ / (3 * C_top)) ^ 2
    have hη_pos : 0 < η := by dsimp only [η]; positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hlim_potQ_g η hη_pos
    obtain ⟨N₂, hN₂⟩ := hlim_pot2 η hη_pos
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.1 hlim_potQ_f η hη_pos
    refine ⟨max (max N₁ N₂) N₃, fun n m hnm ↦ ?_⟩
    have hm1 : N₁ ≤ m := ((le_max_left N₁ N₂).trans (le_max_left _ _)).trans
      (hnm.trans (min_le_right _ _))
    have hnm2 : N₂ ≤ min n m :=
      ((le_max_right N₁ N₂).trans (le_max_left _ _)).trans hnm
    have hm3 : N₃ ≤ m := (le_max_right _ _).trans (hnm.trans (min_le_right _ _))
    have hsq_lt : ∀ {v : ℝ}, 0 ≤ v → v < η → Real.sqrt v < δ / (3 * C_top) := fun {v} hv hlt ↦ by
      rw [← Real.sqrt_sq (show 0 ≤ δ / (3 * C_top) by positivity)]
      exact Real.sqrt_lt_sqrt hv hlt
    have hb1 : Real.sqrt (∫ ω, (normGs s (normalizedPotentialRight 1
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E)
        (rescaledMeasure ε P) - u₀)) ^ 2 ∂μ) < δ / (3 * C_top) := by
      have h := hN₁ m hm1; rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h
      exact hsq_lt (integral_nonneg fun _ ↦ sq_nonneg _) h
    have hb2 : Real.sqrt (∫ ω, (normGs s (normalizedPotentialLeft 1
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) - f₀')) ^ 2 ∂μ) <
        δ / (3 * C_top) :=
      hsq_lt (integral_nonneg fun _ ↦ sq_nonneg _) (hN₂ n m hnm2).1
    have hb3 : Real.sqrt (∫ ω, (normGs s (normalizedPotentialLeft 1
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E)
        (rescaledMeasure ε P) - v₀)) ^ 2 ∂μ) < δ / (3 * C_top) := by
      have h := hN₃ m hm3; rw [Real.dist_eq, sub_zero,
        abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h
      exact hsq_lt (integral_nonneg fun _ ↦ sq_nonneg _) h
    have hsum_lt : Real.sqrt (∫ ω, (normGs s (normalizedPotentialRight 1
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E)
          (rescaledMeasure ε P) - u₀)) ^ 2 ∂μ) +
        Real.sqrt (∫ ω, (normGs s (normalizedPotentialLeft 1
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X' i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E) - f₀')) ^ 2 ∂μ) +
        Real.sqrt (∫ ω, (normGs s (normalizedPotentialLeft 1
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y' j ω) m : Measure E)
          (rescaledMeasure ε P) - v₀)) ^ 2 ∂μ) < δ / C_top := by
      have h3 : δ / (3 * C_top) + δ / (3 * C_top) + δ / (3 * C_top) = δ / C_top := by
        field_simp [hC_pos.ne']; ring
      linarith
    refine (h2_bound n m).2.trans_lt ?_
    calc (ε : ℝ) * Real.sqrt M_gn * _
      _ ≤ C_top * _ := mul_le_mul_of_nonneg_right (by dsimp only [C_top]; linarith) (by positivity)
      _ < C_top * (δ / C_top) := mul_lt_mul_of_pos_left hsum_lt hC_pos
      _ = δ := mul_div_cancel₀ δ hC_pos.ne'

/-- **Corollary 3.4** (, `sinkhornFINAL.tex:423–432`): $o(n^{-1/2})$ bias
decay of empirical entropic transportation costs for any $\varepsilon > 0$ and
$\sigma^2$-subgaussian marginals $P, Q$. -/
theorem entropicCost_bias_tendsto_zero {d : ℕ} [NeZero d] {ε : ℝ≥0} (hε : ε ≠ 0)
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X μ) (hX_law : ∀ i, HasLaw (X i) P μ)
    (hY_m : ∀ j, Measurable (Y j)) (hY_ind : iIndepFun Y μ) (hY_law : ∀ j, HasLaw (Y j) Q μ) :
    let Pn : Ω₀ → ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun ω n ↦ (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
        Measure (EuclideanSpace ℝ (Fin d)));
    let Qm : Ω₀ → ℕ → Measure (EuclideanSpace ℝ (Fin d)) :=
      fun ω m ↦ (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m :
        Measure (EuclideanSpace ℝ (Fin d)));
    (∀ n, 0 ≤ ∫ ω, entropicCost ε (Pn ω n) Q ∂μ - entropicCost ε P Q) ∧
    Tendsto (fun n ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
      |∫ ω, entropicCost ε (Pn ω n) Q ∂μ - entropicCost ε P Q|) atTop (𝓝 0) ∧
    (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n m : ℕ, N ≤ min n m →
      Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) /
          (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ))) *
        |∫ ω, entropicCost ε (Pn ω n) (Qm ω m) ∂μ - entropicCost ε P Q| < δ) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨_, _, hnorm_ε⟩ := normalizedPotentialPair_spec hε hP hQ
  have hnorm_opt := hnorm_ε.isOptimalPotentialPair hε
  obtain ⟨h1, h2, hlim1, hlim2⟩ := entropicCost_linearization_L1_tendsto_zero hε hP hQ
    hX_m hX_ind hX_law hY_m hY_ind hY_law hnorm_opt
  have h1_le : ∀ n, Real.sqrt ((n + 1 : ℕ) : ℝ) *
      |∫ ω, entropicCost ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q ∂μ -
        entropicCost ε P Q| ≤
      ∫ ω, |Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (entropicCost ε
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q -
          entropicCost ε P Q) -
        Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (∫ x, normalizedPotentialLeft ε P Q x
              ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) -
            ∫ x, normalizedPotentialLeft ε P Q x ∂P)| ∂μ := fun n ↦ by
    obtain ⟨hlin_i, hlin_0⟩ := integrable_and_integral_empirical_potential hnorm_opt
      hX_m hX_law n
    have hcost_i := (h1 n).1
    have hc_sub : Integrable (fun ω ↦ entropicCost ε
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q -
        entropicCost ε P Q) μ := hcost_i.sub (integrable_const _)
    have hsub1 : Integrable (fun ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (entropicCost ε
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q -
          entropicCost ε P Q)) μ := hc_sub.const_mul _
    have hsub2 : Integrable (fun ω ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (∫ x, normalizedPotentialLeft ε P Q x
            ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) -
          ∫ x, normalizedPotentialLeft ε P Q x ∂P)) μ := hlin_i.const_mul _
    have hint_eq : ∫ ω, (Real.sqrt ((n + 1 : ℕ) : ℝ) *
        (entropicCost ε
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q -
          entropicCost ε P Q) -
        Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (∫ x, normalizedPotentialLeft ε P Q x
              ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) -
            ∫ x, normalizedPotentialLeft ε P Q x ∂P)) ∂μ =
        Real.sqrt ((n + 1 : ℕ) : ℝ) *
          (∫ ω, entropicCost ε
              (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) Q ∂μ -
            entropicCost ε P Q) := by
      rw [integral_sub hsub1 hsub2,
        integral_const_mul, integral_const_mul, hlin_0, mul_zero, sub_zero,
        integral_sub hcost_i (integrable_const _), integral_const]
      have hu : μ.real univ = 1 := by simp
      rw [smul_eq_mul, hu, one_mul]
    conv_lhs =>
      rw [← abs_of_nonneg (Real.sqrt_nonneg _), ← abs_mul, ← hint_eq, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_eq_abs _))
  have h2_le : ∀ n m,
      let r := Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) /
        (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ)));
      r * |∫ ω, entropicCost ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) ∂μ -
        entropicCost ε P Q| ≤
      ∫ ω, |r * (entropicCost ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) -
        entropicCost ε P Q) -
        r * ((∫ x, normalizedPotentialLeft ε P Q x
                ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) -
              ∫ x, normalizedPotentialLeft ε P Q x ∂P) +
             (∫ y, normalizedPotentialRight ε P Q y
                ∂(TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) -
              ∫ y, normalizedPotentialRight ε P Q y ∂Q))| ∂μ := fun n m ↦ by
    dsimp only
    let r := Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) /
      (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ)))
    obtain ⟨hlin_f_i, hlin_f_0⟩ := integrable_and_integral_empirical_potential hnorm_opt
      hX_m hX_law n
    obtain ⟨hlin_g_i, hlin_g_0⟩ := integrable_and_integral_empirical_potential
      (isOptimalPotentialPair_symm hnorm_opt) hY_m hY_law m
    have hcost_i := (h2 n m).1
    have hc_sub : Integrable (fun ω ↦ entropicCost ε
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) -
        entropicCost ε P Q) μ := hcost_i.sub (integrable_const _)
    have hsub1 : Integrable (fun ω ↦ r * (entropicCost ε
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
        (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) -
        entropicCost ε P Q)) μ := hc_sub.const_mul r
    have hlin_fg : Integrable (fun ω ↦
        (∫ x, normalizedPotentialLeft ε P Q x
            ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) -
          ∫ x, normalizedPotentialLeft ε P Q x ∂P) +
        (∫ y, normalizedPotentialRight ε P Q y
            ∂(TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) -
          ∫ y, normalizedPotentialRight ε P Q y ∂Q)) μ := hlin_f_i.add hlin_g_i
    have hsub2 : Integrable (fun ω ↦ r *
        ((∫ x, normalizedPotentialLeft ε P Q x
              ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) -
            ∫ x, normalizedPotentialLeft ε P Q x ∂P) +
         (∫ y, normalizedPotentialRight ε P Q y
              ∂(TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) -
            ∫ y, normalizedPotentialRight ε P Q y ∂Q))) μ := hlin_fg.const_mul r
    have hint_eq : ∫ ω, (r * (entropicCost ε
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
          (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) -
        entropicCost ε P Q) -
        r * ((∫ x, normalizedPotentialLeft ε P Q x
                ∂(TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E) -
              ∫ x, normalizedPotentialLeft ε P Q x ∂P) +
             (∫ y, normalizedPotentialRight ε P Q y
                ∂(TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) -
              ∫ y, normalizedPotentialRight ε P Q y ∂Q))) ∂μ =
        r * (∫ ω, entropicCost ε
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n : Measure E)
            (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m : Measure E) ∂μ -
          entropicCost ε P Q) := by
      rw [integral_sub hsub1 hsub2,
        integral_const_mul, integral_const_mul, integral_add hlin_f_i hlin_g_i,
        hlin_f_0, hlin_g_0, add_zero, mul_zero, sub_zero,
        integral_sub hcost_i (integrable_const _), integral_const]
      have hu : μ.real univ = 1 := by simp
      rw [smul_eq_mul, hu, one_mul]
    conv_lhs =>
      rw [← abs_of_nonneg (Real.sqrt_nonneg _), ← abs_mul, ← hint_eq, ← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (ae_of_all _ fun _ ↦ Real.norm_eq_abs _))
  refine ⟨fun n ↦ (h1 n).2.1,
    squeeze_zero (fun _ ↦ by positivity) h1_le hlim1,
    fun δ hδ ↦ ?_⟩
  obtain ⟨N, hN⟩ := hlim2 δ hδ
  exact ⟨N, fun n m hnm ↦ (h2_le n m).trans_lt (hN n m hnm)⟩

/-- **Lemma 3.2** (, `sinkhornFINAL.tex:298–307`): unit-temperature
$o(n^{-1/2})$ bias decay of empirical entropic transportation costs for $\sigma^2$-subgaussian
marginals $P, Q$. -/
theorem unitEntropicCost_bias_tendsto_zero {d : ℕ} [NeZero d]
    {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀} [IsProbabilityMeasure μ]
    {σ : ℝ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : IsEuclideanSubgaussian σ P) (hQ : IsEuclideanSubgaussian σ Q)
    {X Y : ℕ → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hX_m : ∀ i, Measurable (X i)) (hX_ind : iIndepFun X μ) (hX_law : ∀ i, HasLaw (X i) P μ)
    (hY_m : ∀ j, Measurable (Y j)) (hY_ind : iIndepFun Y μ) (hY_law : ∀ j, HasLaw (Y j) Q μ) :
    (∀ n, 0 ≤ ∫ ω, unitEntropicCost
        (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
          Measure (EuclideanSpace ℝ (Fin d))) Q ∂μ - unitEntropicCost P Q) ∧
    Tendsto (fun n ↦ Real.sqrt ((n + 1 : ℕ) : ℝ) *
      |∫ ω, unitEntropicCost
          (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
            Measure (EuclideanSpace ℝ (Fin d))) Q ∂μ - unitEntropicCost P Q|) atTop (𝓝 0) ∧
    (∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ n m : ℕ, N ≤ min n m →
      Real.sqrt (((n + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) /
          (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ))) *
        |∫ ω, unitEntropicCost
            (TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) n :
              Measure (EuclideanSpace ℝ (Fin d)))
            (TauCeti.Probability.empiricalMeasure (fun j ↦ Y j ω) m :
              Measure (EuclideanSpace ℝ (Fin d))) ∂μ - unitEntropicCost P Q| < δ) := by
  simpa only [unitEntropicCost_def] using
    entropicCost_bias_tendsto_zero one_ne_zero hP hQ hX_m hX_ind hX_law hY_m hY_ind hY_law


end Papers.arxiv_2204_09105
