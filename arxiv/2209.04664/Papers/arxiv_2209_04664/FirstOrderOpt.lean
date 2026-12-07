module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Kramkov, Mihai Sîrbu, "Backward
   martingale transport and Fitzpatrick functions in pseudo-Euclidean spaces", arXiv:2209.04664,
   https://arxiv.org/abs/2209.04664, DOI: https://doi.org/10.1214/23-aap1998. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.BoundedDensityApprox
public import Papers.arxiv_2209_04664.Duality
public import Papers.arxiv_2209_04664.FitzpatrickMin
public import Papers.arxiv_2209_04664.MartingalePlan

/-!
# Unconditional Weak Duality and First-Order Optimality (Section 2)

This module formalizes Lemmas 1 and 3 of Section 2 (`\label{sec:3}`) of Kramkov and Sîrbu
(`arXiv:2209.04664v3`):

- **Unconditional weak duality (`primalValue_le_dualValue_of_isMaximalSMonotone`)**:
  Lemma 1 (`\label{lem:1}`) without a.e.-finiteness side conditions, since `dualValue S ν G = ⊤`
  whenever $\psi_G(y) = +\infty$ on a set of positive $\nu$-measure.
- **First-order optimality condition (`first_order_optimality_condition`)**:
  Lemma 3 (`\label{lem:3}`, `\eqref{eq:12}`): for any optimal backward martingale plan
  $\gamma \in \Gamma(\nu)$ and any $\eta \in \mathcal{P}_2(\mathbb{R}^{2d})$ with
  $\mathrm{supp}(\eta) \subseteq \mathrm{supp}(\gamma)$,
  $$\int \left(S(x, y) - \frac{1}{2} S(x, x)\right) d\eta \ge
    \frac{1}{2} S(\eta(y), \eta(y)).$$

## Source correspondence

Corresponds to `bmt-plan.tex` (`arXiv:2209.04664v3`), Section 2
(`\label{sec:3}`): Lemma 1 (`\label{lem:1}`, `\eqref{eq:10}`) and Lemma 3 (`\label{lem:3}`,
`\eqref{eq:12}`, `\eqref{eq:13}`).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise

namespace Papers.arxiv_2209_04664

/-! ### 1. Unconditional Weak Duality (Lemma 1, `\label{lem:1}`) -/

section UnconditionalWeakDuality

variable {d : ℕ}

/-- **Lemma 1 (`\label{lem:1}`, unconditional)**: For every $S \in \mathcal{S}^d_m$,
$\nu \in \mathcal{P}_2(\mathbb{R}^d)$, $\gamma \in \Gamma(\nu)$, and $G \in \mathfrak{M}(S)$,
$$\frac{1}{2} \int S(x, y)\,d\gamma \le \int \psi_G(y)\,d\nu.$$ -/
theorem primalValue_le_dualValue_of_isMaximalSMonotone
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (hS : IsPseudoEuclideanMatrix S m)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    (hν : TauCeti.HasFiniteMoment 2 ν)
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ)
    {G : Set (EuclideanSpace ℝ (Fin d))} (hG : IsMaximalSMonotone S G) :
    (primalValue S γ : EReal) ≤ dualValue S ν G := by
  by_cases hfin : ∀ᵐ y ∂ν, fitzpatrickS S G y ≠ ⊤
  · exact primalValue_le_dualValue hS hν hγ hG hfin
  · let g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞ := fun y ↦
      (fitzpatrickS S G y - (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal)).toENNReal
    have hinf_set : {y | fitzpatrickS S G y = ⊤} ⊆ {y | g y = ⊤} := by
      intro y hy
      dsimp [g]
      rw [hy, ← EReal.coe_mul, EReal.top_sub_coe, EReal.toENNReal_top]
    have hpos : 0 < ν {y | fitzpatrickS S G y = ⊤} := by
      rw [ae_iff] at hfin
      simp only [ne_eq, Decidable.not_not] at hfin
      exact pos_iff_ne_zero.mpr hfin
    have hlint_top : ∫⁻ y, g y ∂ν = ⊤ := by
      rw [eq_top_iff]
      calc ⊤ = ∞ * ν {y | fitzpatrickS S G y = ⊤} := (ENNReal.top_mul hpos.ne').symm
        _ = ∫⁻ _ in {y | fitzpatrickS S G y = ⊤}, (⊤ : ℝ≥0∞) ∂ν :=
            (setLIntegral_const _ ⊤).symm
        _ ≤ ∫⁻ y in {y | fitzpatrickS S G y = ⊤}, g y ∂ν :=
            setLIntegral_mono'
              ((lowerSemicontinuous_fitzpatrickS S G).measurable (measurableSet_singleton ⊤))
              fun y hy ↦ (hinf_set hy).ge
        _ ≤ ∫⁻ y, g y ∂ν := setLIntegral_le_lintegral _ _
    rw [dualValue_def, show (∫⁻ y,
      (fitzpatrickS S G y - (((1 / 2 : ℝ) * pseudoSq S y : ℝ) : EReal)).toENNReal ∂ν) = ⊤
      from hlint_top,
      EReal.coe_ennreal_top, EReal.top_add_coe]
    exact le_top

end UnconditionalWeakDuality

/-! ### 2. First-Order Optimality Condition (Lemma 3, `\label{lem:3}`, `\eqref{eq:12}`) -/

section FirstOrderOptimality

variable {d : ℕ}

/-- Scalar Cauchy–Schwarz / variance inequality $(\int f\,dP)^2 \le \int f^2\,dP$ on a probability
space. -/
private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf1 : Integrable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  set c : ℝ := ∫ ω, f ω ∂P
  have hnonneg : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
  have heq : ∫ ω, (f ω - c) ^ 2 ∂P = (∫ ω, f ω ^ 2 ∂P) - c ^ 2 := by
    have hfun : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ f ω ^ 2 - 2 * c * f ω + c ^ 2 := by
      ext ω; ring
    rw [hfun,
      integral_add (f := fun ω ↦ f ω ^ 2 - 2 * c * f ω) (g := fun _ ↦ c ^ 2)
        (hf2.sub (hf1.const_mul (2 * c))) (integrable_const (c ^ 2)),
      integral_sub (f := fun ω ↦ f ω ^ 2) (g := fun ω ↦ 2 * c * f ω)
        hf2 (hf1.const_mul (2 * c)),
      integral_const_mul, integral_const, probReal_univ, one_smul]
    dsimp [c]
    ring
  rw [heq] at hnonneg
  linarith

/-- Existence of a point with zero $\mu$-mass for any finite Borel measure $\mu$ on
$\mathbb{R}^d$ when $1 \le d$. -/
private lemma exists_measure_singleton_eq_zero (hd : 1 ≤ d)
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] :
    ∃ x₀ : EuclideanSpace ℝ (Fin d), μ {x₀} = 0 := by
  have hcount : {x : EuclideanSpace ℝ (Fin d) | μ {x} ≠ 0}.Countable := by
    have heq : {x : EuclideanSpace ℝ (Fin d) | μ {x} ≠ 0} =
        ⋃ n : ℕ, {x : EuclideanSpace ℝ (Fin d) |
          ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤ μ {x}} := by
      ext x
      simp only [mem_ofPred_eq, ne_eq, mem_iUnion]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt
          (ENNReal.toReal_pos hx (measure_ne_top μ {x}))
        refine ⟨n, ?_⟩
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x}),
          ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
        exact hn.le
      · rintro ⟨n, hn⟩ h0
        rw [h0, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at hn
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    rw [heq]
    refine Set.countable_iUnion fun n ↦ Set.Finite.countable ?_
    by_contra hinf
    let M : ℕ := ⌊(μ Set.univ).toReal * ((n : ℝ) + 1)⌋₊ + 1
    obtain ⟨F, hF_sub, hF_card⟩ := Set.Infinite.exists_subset_card_eq hinf M
    have hsum_le : ∑ x ∈ F, μ {x} ≤ μ Set.univ := by
      rw [sum_measure_singleton]
      exact measure_mono (Set.subset_univ _)
    have hsum_ge : (F.card : ℝ≥0∞) * ENNReal.ofReal (1 / ((n : ℝ) + 1)) ≤
        ∑ x ∈ F, μ {x} := by
      calc (F.card : ℝ≥0∞) * ENNReal.ofReal (1 / ((n : ℝ) + 1))
          = ∑ _ ∈ F, ENNReal.ofReal (1 / ((n : ℝ) + 1)) := by simp
        _ ≤ ∑ x ∈ F, μ {x} := Finset.sum_le_sum fun x hx ↦ hF_sub hx
    have htot := hsum_ge.trans hsum_le
    have htot_real : (F.card : ℝ) * (1 / ((n : ℝ) + 1)) ≤ (μ Set.univ).toReal := by
      have h1 := ENNReal.toReal_mono (measure_ne_top μ Set.univ) htot
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (by positivity)] at h1
      exact h1
    have hF_le : (F.card : ℝ) ≤ (μ Set.univ).toReal * ((n : ℝ) + 1) := by
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      calc (F.card : ℝ) = ((F.card : ℝ) * (1 / ((n : ℝ) + 1))) * ((n : ℝ) + 1) := by
            field_simp [hpos.ne']
        _ ≤ (μ Set.univ).toReal * ((n : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right htot_real hpos.le
    have hnat : F.card ≤ ⌊(μ Set.univ).toReal * ((n : ℝ) + 1)⌋₊ :=
      Nat.le_floor hF_le
    omega
  have huncount : Uncountable (EuclideanSpace ℝ (Fin d)) := by
    let emb : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ EuclideanSpace.single ⟨0, hd⟩ t
    have hinj : Function.Injective emb := fun a b hab ↦ by
      have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v ⟨0, hd⟩) hab
      simpa [emb, PiLp.single_apply] using h0
    exact hinj.uncountable
  by_contra hall
  push Not at hall
  have huniv : ({x : EuclideanSpace ℝ (Fin d) | μ {x} ≠ 0} : Set _) = Set.univ := by
    ext x; simp [hall x]
  rw [huniv] at hcount
  exact not_countable_iff.mpr huncount (Set.countable_univ_iff.mp hcount)

/-- Bounded-density case of Lemma 3 (`\label{lem:3}`): if $\eta = V \cdot \gamma$ is a
probability measure with $0 \le V \le K$, then `\eqref{eq:12}` holds. -/
private lemma first_order_optimality_boundedDensity
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (hS : IsPseudoEuclideanMatrix S m)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ)
    (hopt : ∀ γ', IsBackwardMartingalePlan ν γ' → primalValue S γ' ≤ primalValue S γ)
    {V : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hV_meas : Measurable V) {K : ℝ} (hK_nonneg : 0 ≤ K)
    (hV_bound : ∀ p, 0 ≤ V p ∧ V p ≤ K)
    (hη_prob : IsProbabilityMeasure (γ.withDensity fun p ↦ ENNReal.ofReal (V p))) :
    (1 / 2 : ℝ) * pseudoSq S (∫ p, p.2 ∂(γ.withDensity fun p ↦ ENNReal.ofReal (V p))) ≤
      ∫ p, (pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1)
        ∂(γ.withDensity fun p ↦ ENNReal.ofReal (V p)) := by
  set η := γ.withDensity fun p ↦ ENNReal.ofReal (V p)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have hsub : ∀ x : EuclideanSpace ℝ (Fin 0), x = 0 := fun x ↦ Subsingleton.elim x 0
    simp [hsub]
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  let μ : Measure (EuclideanSpace ℝ (Fin d)) := γ.map Prod.fst
  have hμ_prob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr inferInstance
  have hcoupl : TauCeti.IsCoupling γ μ ν := ⟨rfl, hγ.map_snd_eq⟩
  have hmc_meas : IsMartingaleCouplingMeasure γ μ ν :=
    isMartingaleCouplingMeasure_iff.mpr ⟨hcoupl, hγ.isMartingaleCoupling⟩
  have hγ_disint : μ ⊗ₘ γ.condKernel = γ := hcoupl.compProd_condKernel
  have hae_mart : ∀ᵐ x ∂μ, ∫ y, y ∂(γ.condKernel x) = x :=
    hmc_meas.ae_integral_condKernel_eq
  obtain ⟨x₀, hx₀_zero⟩ := exists_measure_singleton_eq_zero hd μ
  let A : Set (EuclideanSpace ℝ (Fin d)) := {x₀}ᶜ
  have hA_meas : MeasurableSet A := (measurableSet_singleton x₀).compl
  let θ : Measure (EuclideanSpace ℝ (Fin d)) := Measure.dirac x₀
  let η₂ : Measure (EuclideanSpace ℝ (Fin d)) := η.map Prod.snd
  have hη_mom : TauCeti.HasFiniteMoment 2 η :=
    MeasureTheory.hasFiniteMoment_withDensity_ofReal_le hγ.hasFiniteMoment fun p ↦ (hV_bound p).2
  have hη₂_prob : IsProbabilityMeasure η₂ :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).mpr inferInstance
  have hη₂_mom : TauCeti.HasFiniteMoment 2 η₂ := by
    have h0 := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      (by norm_num) (by norm_num) (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
      η).1 hη_mom
    refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
      (by norm_num) (by norm_num) (0 : EuclideanSpace ℝ (Fin d)) η₂).2 ?_
    dsimp [η₂]
    have hmeas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
        edist (0 : EuclideanSpace ℝ (Fin d)) y ^ (2 : ℝ≥0∞).toReal) :=
      (measurable_edist.comp (measurable_const.prodMk measurable_id)).pow_const _
    rw [lintegral_map hmeas measurable_snd]
    refine ne_of_lt ((lintegral_mono fun p ↦ ?_).trans_lt h0.lt_top)
    have hed : edist (0 : EuclideanSpace ℝ (Fin d)) p.2 ≤
        edist (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) p := by
      rw [edist_dist, edist_dist, dist_zero_left, dist_zero_left]
      exact ENNReal.ofReal_le_ofReal (norm_snd_le p)
    exact ENNReal.rpow_le_rpow hed (by norm_num)
  let mη : EuclideanSpace ℝ (Fin d) := ∫ p, p.2 ∂η
  have hmη_eq : ∫ y, y ∂η₂ = mη :=
    integral_map measurable_snd.aemeasurable continuous_id.aestronglyMeasurable
  -- Conditional expectations U(x) = γ(V | x) and R(x) = γ(V y | x)
  let U : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∫ y, V (x, y) ∂(γ.condKernel x)
  let R : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun x ↦ ∫ y, V (x, y) • y ∂(γ.condKernel x)
  have hU_meas : Measurable U :=
    (StronglyMeasurable.integral_kernel_prod_right' hV_meas.stronglyMeasurable).measurable
  have hR_meas : Measurable R :=
    (StronglyMeasurable.integral_kernel_prod_right'
      (hV_meas.smul measurable_snd).stronglyMeasurable).measurable
  have hU_bound : ∀ x, 0 ≤ U x ∧ U x ≤ K := fun x ↦ by
    refine ⟨integral_nonneg fun y ↦ (hV_bound (x, y)).1, ?_⟩
    calc ∫ y, V (x, y) ∂(γ.condKernel x)
        ≤ ∫ _, K ∂(γ.condKernel x) :=
          integral_mono (Integrable.of_bound (hV_meas.comp (measurable_const.prodMk measurable_id)
            ).aestronglyMeasurable K (Filter.Eventually.of_forall fun y ↦ by
              rw [Real.norm_of_nonneg (hV_bound (x, y)).1]; exact (hV_bound (x, y)).2))
            (integrable_const K) fun y ↦ (hV_bound (x, y)).2
      _ = K := by simp
  -- Integrability of conditional second moments under μ
  have hint_p2_γ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p‖ ^ 2) γ := by
    simpa [Real.rpow_two] using
      MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (p := 2) (q := 2)
        hγ.hasFiniteMoment (by norm_num) (by norm_num)
  have hint_y2_γ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.2‖ ^ 2) γ :=
    hint_p2_γ.mono' ((continuous_norm.comp continuous_snd).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le p) 2)
  have hint_x2_γ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      ‖p.1‖ ^ 2) γ :=
    hint_p2_γ.mono' ((continuous_norm.comp continuous_fst).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le p) 2)
  have hint_x2_μ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) μ :=
    (integrable_map_measure (continuous_norm.pow 2).aestronglyMeasurable
      measurable_fst.aemeasurable).mpr hint_x2_γ
  have hint_cond_y2 : Integrable (fun x ↦ ∫ y, ‖y‖ ^ 2 ∂(γ.condKernel x)) μ :=
    hint_y2_γ.integral_condKernel
  have hae_int_y2_κ : ∀ᵐ x ∂μ, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2)
      (γ.condKernel x) :=
    hint_y2_γ.condKernel_ae
  have hae_int_y_κ : ∀ᵐ x ∂μ, Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y)
      (γ.condKernel x) :=
    hmc_meas.integrable_snd.condKernel_ae
  have hae_R_norm : ∀ᵐ x ∂μ, ‖R x‖ ≤ K * Real.sqrt (∫ y, ‖y‖ ^ 2 ∂(γ.condKernel x)) := by
    filter_upwards [hae_int_y2_κ, hae_int_y_κ] with x hy2 hy1
    have hnorm_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) (γ.condKernel x) :=
      hy1.norm
    have hle1 : ‖R x‖ ≤ ∫ y, ‖V (x, y) • y‖ ∂(γ.condKernel x) := norm_integral_le_integral_norm _
    have hle2 : ∫ y, ‖V (x, y) • y‖ ∂(γ.condKernel x) ≤ K * ∫ y, ‖y‖ ∂(γ.condKernel x) := by
      rw [← integral_const_mul]
      refine integral_mono ((hnorm_int.const_mul K).mono'
        (((hV_meas.comp (measurable_const.prodMk measurable_id)).smul measurable_id
          ).norm.aestronglyMeasurable) (Filter.Eventually.of_forall fun y ↦ ?_))
        (hnorm_int.const_mul K) fun y ↦ ?_
      · rw [Real.norm_eq_abs, abs_norm, norm_smul, Real.norm_of_nonneg (hV_bound (x, y)).1]
        exact mul_le_mul_of_nonneg_right (hV_bound (x, y)).2 (norm_nonneg y)
      · rw [norm_smul, Real.norm_of_nonneg (hV_bound (x, y)).1]
        exact mul_le_mul_of_nonneg_right (hV_bound (x, y)).2 (norm_nonneg y)
    have hsq := sq_integral_le_integral_sq (P := γ.condKernel x) hnorm_int
      (by simpa using hy2)
    have hsqrt : ∫ y, ‖y‖ ∂(γ.condKernel x) ≤ Real.sqrt (∫ y, ‖y‖ ^ 2 ∂(γ.condKernel x)) :=
      Real.le_sqrt_of_sq_le hsq
    exact hle1.trans (hle2.trans (mul_le_mul_of_nonneg_left hsqrt hK_nonneg))
  have hint_R2 : Integrable (fun x ↦ ‖R x‖ ^ 2) μ := by
    refine (hint_cond_y2.const_mul (K ^ 2)).mono'
      (hR_meas.norm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hae_R_norm] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsq_le : ‖R x‖ ^ 2 ≤ (K * Real.sqrt (∫ y, ‖y‖ ^ 2 ∂(γ.condKernel x))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hx 2
    rw [mul_pow, Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)] at hsq_le
    exact hsq_le
  -- Perturbation inequality for every 0 < ε < ε₀
  let ε₀ : ℝ := 1 / (2 * (K + 1))
  have hε₀_pos : 0 < ε₀ := by positivity
  have h_pert_ineq : ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      (∫ x, ((1 - ε * U x)⁻¹ * pseudoSq S (x - ε • R x) - pseudoSq S x) / ε ∂μ) +
        pseudoSq S mη ≤ 0 := by
    intro ε hε hε_lt
    have hεK_half : ε * K < 1 / 2 := by
      have h1 : ε * (K + 1) < 1 / 2 := by
        dsimp [ε₀] at hε_lt
        rw [lt_div_iff₀ (by positivity : 0 < 2 * (K + 1))] at hε_lt
        linarith
      nlinarith [hK_nonneg]
    have h1mU_ge : ∀ x, 1 / 2 ≤ 1 - ε * U x := fun x ↦ by
      have hle : ε * U x ≤ ε * K := mul_le_mul_of_nonneg_left (hU_bound x).2 hε.le
      linarith
    have h1mV_ge : ∀ p, 1 / 2 ≤ 1 - ε * V p := fun p ↦ by
      have hle : ε * V p ≤ ε * K := mul_le_mul_of_nonneg_left (hV_bound p).2 hε.le
      linarith
    let Xε : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦
      if x ∈ A then (1 - ε * U x)⁻¹ • (x - ε • R x) else mη
    have hXε_meas : Measurable Xε :=
      Measurable.ite hA_meas
        (((measurable_const.sub (measurable_const.mul hU_meas)).inv).smul
          (measurable_id.sub (hR_meas.const_smul ε)))
        measurable_const
    let γ_dens : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      γ.withDensity fun p ↦ ENNReal.ofReal (1 - ε * V p)
    let γε : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
      γ_dens + ENNReal.ofReal ε • (θ.prod η₂)
    have hV_int_γ : Integrable V γ :=
      (integrable_const K).mono' hV_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun p ↦ by
          rw [Real.norm_of_nonneg (hV_bound p).1]; exact (hV_bound p).2)
    have hV_int_eq_one : ∫ p, V p ∂γ = 1 := by
      have h1 : η univ = ∫⁻ p, ENNReal.ofReal (V p) ∂γ := by
        rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      rw [measure_univ, ← ofReal_integral_eq_lintegral_ofReal hV_int_γ
        (Filter.Eventually.of_forall fun p ↦ (hV_bound p).1)] at h1
      exact ENNReal.ofReal_eq_one.mp h1.symm
    have h1mV_int_γ : Integrable (fun p ↦ 1 - ε * V p) γ :=
      (integrable_const (1 : ℝ)).sub (hV_int_γ.const_mul ε)
    have hγε_prob : IsProbabilityMeasure γε := by
      refine ⟨?_⟩
      have hε_lt_one : ε < 1 := by
        have h1 : ε * (K + 1) < 1 / 2 := by
          dsimp [ε₀] at hε_lt
          rw [lt_div_iff₀ (by positivity : 0 < 2 * (K + 1))] at hε_lt
          linarith
        nlinarith [hK_nonneg]
      rw [add_apply, smul_apply, Measure.prod_apply MeasurableSet.univ,
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal h1mV_int_γ
          (Filter.Eventually.of_forall fun p ↦
            (by positivity : (0 : ℝ) ≤ 1 / 2).trans (h1mV_ge p))]
      rw [integral_sub (integrable_const (1 : ℝ)) (hV_int_γ.const_mul ε),
        integral_const_mul, hV_int_eq_one]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, preimage_univ,
        measure_univ, lintegral_const]
      rw [← ENNReal.ofReal_add (by linarith) hε.le]
      simp
    have hγε_mom : TauCeti.HasFiniteMoment 2 γε := by
      refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
        (by norm_num) (by norm_num) (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
        γε).2 ?_
      rw [lintegral_add_measure, lintegral_smul_measure]
      refine ne_of_lt (ENNReal.add_lt_top.2 ⟨?_, ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_⟩)
      · have hle : γ_dens ≤ γ := by
          have h1 : γ_dens ≤ γ.withDensity (fun _ ↦ (1 : ℝ≥0∞)) :=
            withDensity_mono (f := fun p ↦ ENNReal.ofReal (1 - ε * V p))
              (g := fun _ ↦ (1 : ℝ≥0∞)) (.of_forall fun p ↦ ENNReal.ofReal_le_one.mpr (by
                have : 0 ≤ ε * V p := mul_nonneg hε.le (hV_bound p).1
                linarith))
          simpa [withDensity_one] using h1
        have h0 := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
          (by norm_num) (by norm_num) (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
          γ).1 hγ.hasFiniteMoment
        simp only [ENNReal.toReal_ofNat] at h0
        exact ((lintegral_mono' hle le_rfl).trans_lt (by simpa using h0.lt_top))
      · have h0 := (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
          (by norm_num) (by norm_num) (0 : EuclideanSpace ℝ (Fin d)) η₂).1 hη₂_mom
        have h_ed_le : ∀ y : EuclideanSpace ℝ (Fin d),
            edist (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (x₀, y) ≤
              edist (0 : EuclideanSpace ℝ (Fin d)) x₀ + edist (0 : EuclideanSpace ℝ (Fin d)) y :=
          fun y ↦ by
            have h1 : edist (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (x₀, y) =
                max (edist (0 : EuclideanSpace ℝ (Fin d)) x₀)
                  (edist (0 : EuclideanSpace ℝ (Fin d)) y) :=
              Prod.edist_eq _ _
            rw [h1]
            exact max_le le_self_add le_add_self
        have hprod_eq : ∫⁻ p, edist (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) p ^
            (2 : ℝ≥0∞).toReal ∂(θ.prod η₂) =
            ∫⁻ y, edist (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) (x₀, y) ^
              (2 : ℝ≥0∞).toReal ∂η₂ := by
          rw [MeasureTheory.lintegral_prod
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              edist (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) p ^
                (2 : ℝ≥0∞).toReal)
            ((measurable_edist.comp (measurable_const.prodMk measurable_id)).pow_const
              _).aemeasurable]
          dsimp [θ]
          rw [lintegral_dirac]
        rw [hprod_eq]
        refine (lintegral_mono fun y ↦ ENNReal.rpow_le_rpow (h_ed_le y) (by norm_num)).trans_lt ?_
        have hc_lt : edist (0 : EuclideanSpace ℝ (Fin d)) x₀ < ⊤ := edist_lt_top _ _
        have hint_c : ∫⁻ y : EuclideanSpace ℝ (Fin d),
            (edist (0 : EuclideanSpace ℝ (Fin d)) x₀ +
              edist (0 : EuclideanSpace ℝ (Fin d)) y) ^ (2 : ℝ≥0∞).toReal ∂η₂ < ⊤ := by
          have hsq2 : ∀ a b : ℝ≥0∞, (a + b) ^ (2 : ℝ≥0∞).toReal ≤
              4 * a ^ (2 : ℝ≥0∞).toReal + 4 * b ^ (2 : ℝ≥0∞).toReal := fun a b ↦ by
            simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
            rcases le_total a b with hab | hba
            · have hsum : a + b ≤ 2 * b := by
                calc a + b ≤ b + b := add_le_add_left hab b
                  _ = 2 * b := by ring
              calc (a + b) ^ 2 ≤ (2 * b) ^ 2 := by gcongr
                _ = 4 * b ^ 2 := by ring
                _ ≤ 4 * a ^ 2 + 4 * b ^ 2 := le_add_self
            · have hsum : a + b ≤ 2 * a := by
                calc a + b ≤ a + a := add_le_add_right hba a
                  _ = 2 * a := by ring
              calc (a + b) ^ 2 ≤ (2 * a) ^ 2 := by gcongr
                _ = 4 * a ^ 2 := by ring
                _ ≤ 4 * a ^ 2 + 4 * b ^ 2 := le_self_add
          refine (lintegral_mono fun y ↦ hsq2 _ _).trans_lt ?_
          rw [lintegral_add_left measurable_const,
            lintegral_const, measure_univ, mul_one,
            lintegral_const_mul (f := fun y : EuclideanSpace ℝ (Fin d) ↦
              edist (0 : EuclideanSpace ℝ (Fin d)) y ^ (2 : ℝ≥0∞).toReal) _
              ((measurable_edist.comp (measurable_const.prodMk measurable_id)).pow_const _)]
          refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top (by norm_num) ?_,
            ENNReal.mul_lt_top (by norm_num) h0.lt_top⟩
          simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
          exact ENNReal.pow_lt_top hc_lt
        exact hint_c
    let Tε : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
        EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun p ↦ (Xε p.1, p.2)
    have hTε_meas : Measurable Tε := (hXε_meas.comp measurable_fst).prodMk measurable_snd
    let γtilde : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) := γε.map Tε
    have hγtilde_prob : IsProbabilityMeasure γtilde :=
      (Measure.isProbabilityMeasure_map_iff hTε_meas.aemeasurable).mpr inferInstance
    have hγtilde_snd : γtilde.map Prod.snd = ν := by
      rw [Measure.map_map measurable_snd hTε_meas]
      change γε.map Prod.snd = ν
      ext s hs
      rw [Measure.map_apply measurable_snd hs, add_apply, smul_apply,
        withDensity_apply _ (measurable_snd hs)]
      have hprod_snd : (θ.prod η₂) (Prod.snd ⁻¹' s) = η₂ s := by
        have h1 : (θ.prod η₂).map Prod.snd = η₂ := Measure.snd_prod
        rw [← Measure.map_apply measurable_snd hs, h1]
      rw [hprod_snd]
      have hη_s : η₂ s = ∫⁻ p in Prod.snd ⁻¹' s, ENNReal.ofReal (V p) ∂γ := by
        rw [Measure.map_apply measurable_snd hs, withDensity_apply _ (measurable_snd hs)]
      rw [hη_s, smul_eq_mul,
        ← lintegral_const_mul (f := fun p ↦ ENNReal.ofReal (V p)) (ENNReal.ofReal ε)
          (ENNReal.measurable_ofReal.comp hV_meas),
        ← lintegral_add_left (f := fun p ↦ ENNReal.ofReal (1 - ε * V p))
          (ENNReal.measurable_ofReal.comp
            (measurable_const.sub (measurable_const.mul hV_meas)))]
      have hsum_dens : ∀ p, ENNReal.ofReal (1 - ε * V p) +
          ENNReal.ofReal ε * ENNReal.ofReal (V p) = 1 := fun p ↦ by
        rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_add (by linarith [h1mV_ge p])
          (mul_nonneg hε.le (hV_bound p).1)]
        simp
      simp_rw [hsum_dens]
      rw [setLIntegral_one, ← Measure.map_apply measurable_snd hs, hγ.map_snd_eq]
    have hγtilde_mom : TauCeti.HasFiniteMoment 2 γtilde := by
      refine (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top
        (by norm_num) (by norm_num) (0 : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
        γtilde).2 ?_
      have hmeas_ed2 : Measurable (fun y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          edist 0 y ^ (2 : ℝ≥0∞).toReal) :=
        (measurable_edist.comp (measurable_const.prodMk measurable_id)).pow_const _
      rw [lintegral_map hmeas_ed2 hTε_meas]
      have hint_ge2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖p‖ ^ 2) γε := by
        simpa [Real.rpow_two] using
          MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (p := 2) (q := 2)
            hγε_mom (by norm_num) (by norm_num)
      have hint_R2_ge : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖R p.1‖ ^ 2) γε := by
        rw [integrable_add_measure]
        refine ⟨?_, ?_⟩
        · have hle : γ_dens ≤ γ := by
            have h1 : γ_dens ≤ γ.withDensity (fun _ ↦ (1 : ℝ≥0∞)) :=
              withDensity_mono (f := fun p ↦ ENNReal.ofReal (1 - ε * V p))
                (g := fun _ ↦ (1 : ℝ≥0∞)) (.of_forall fun p ↦ ENNReal.ofReal_le_one.mpr (by
                  have : 0 ≤ ε * V p := mul_nonneg hε.le (hV_bound p).1
                  linarith))
            simpa [withDensity_one] using h1
          exact (hint_R2.comp_measurable measurable_fst).mono_measure hle
        · refine Integrable.smul_measure ?_ ENNReal.ofReal_ne_top
          have hdir : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖R x‖ ^ 2) θ :=
            integrable_dirac ENNReal.coe_lt_top
          have hmap : (θ.prod η₂).map Prod.fst = θ := Measure.fst_prod
          rw [← hmap] at hdir
          exact hdir.comp_measurable measurable_fst
      have hint_T2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          ‖Tε p‖ ^ 2) γε := by
        have hdom : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            16 * ‖p‖ ^ 2 + 16 * ε ^ 2 * ‖R p.1‖ ^ 2 + 2 * ‖mη‖ ^ 2) γε :=
          ((hint_ge2.const_mul 16).add (hint_R2_ge.const_mul (16 * ε ^ 2))).add
            (integrable_const _)
        refine hdom.mono' ((hTε_meas.norm.pow_const 2).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun p ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hp1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
        have hp2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
        have hεR_nn : 0 ≤ ε * ‖R p.1‖ := mul_nonneg hε.le (norm_nonneg (R p.1))
        have hX_le : ‖Xε p.1‖ ≤ 2 * ‖p‖ + 2 * ε * ‖R p.1‖ + ‖mη‖ := by
          dsimp [Xε]
          split_ifs with hpA
          · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [h1mU_ge p.1]))]
            have hinv : (1 - ε * U p.1)⁻¹ ≤ 2 := by
              rw [inv_le_comm₀ (by linarith [h1mU_ge p.1]) zero_lt_two]
              linarith [h1mU_ge p.1]
            have hsub_le : ‖p.1 - ε • R p.1‖ ≤ ‖p‖ + ε * ‖R p.1‖ := by
              calc ‖p.1 - ε • R p.1‖ ≤ ‖p.1‖ + ‖ε • R p.1‖ := norm_sub_le _ _
                _ = ‖p.1‖ + ε * ‖R p.1‖ := by rw [norm_smul, Real.norm_of_nonneg hε.le]
                _ ≤ ‖p‖ + ε * ‖R p.1‖ := by linarith
            calc (1 - ε * U p.1)⁻¹ * ‖p.1 - ε • R p.1‖
                ≤ 2 * (‖p‖ + ε * ‖R p.1‖) :=
                  mul_le_mul hinv hsub_le (norm_nonneg _) zero_le_two
              _ ≤ 2 * ‖p‖ + 2 * ε * ‖R p.1‖ + ‖mη‖ := by linarith [norm_nonneg mη]
          · linarith [norm_nonneg p, hεR_nn]
        have hT_le : ‖Tε p‖ ≤ 2 * ‖p‖ + 2 * ε * ‖R p.1‖ + ‖mη‖ := by
          rw [Prod.norm_def]
          refine max_le hX_le ?_
          linarith [norm_nonneg p, hεR_nn, norm_nonneg mη]
        have hsq1 : (2 * ‖p‖ + 2 * ε * ‖R p.1‖) ^ 2 ≤ 8 * ‖p‖ ^ 2 + 8 * ε ^ 2 * ‖R p.1‖ ^ 2 := by
          have h2ab : 2 * (2 * ‖p‖) * (2 * ε * ‖R p.1‖) ≤
              (2 * ‖p‖) ^ 2 + (2 * ε * ‖R p.1‖) ^ 2 := two_mul_le_add_sq _ _
          have hexp : (2 * ‖p‖ + 2 * ε * ‖R p.1‖) ^ 2 =
              (2 * ‖p‖) ^ 2 + (2 * ε * ‖R p.1‖) ^ 2 + 2 * (2 * ‖p‖) * (2 * ε * ‖R p.1‖) := by ring
          have hp2_eq : (2 * ‖p‖) ^ 2 = 4 * ‖p‖ ^ 2 := by ring
          have hR2_eq : (2 * ε * ‖R p.1‖) ^ 2 = 4 * ε ^ 2 * ‖R p.1‖ ^ 2 := by ring
          linarith
        have hsq2 : (2 * ‖p‖ + 2 * ε * ‖R p.1‖ + ‖mη‖) ^ 2 ≤
            16 * ‖p‖ ^ 2 + 16 * ε ^ 2 * ‖R p.1‖ ^ 2 + 2 * ‖mη‖ ^ 2 := by
          set A₀ : ℝ := 2 * ‖p‖ + 2 * ε * ‖R p.1‖
          have h2ab : 2 * A₀ * ‖mη‖ ≤ A₀ ^ 2 + ‖mη‖ ^ 2 := two_mul_le_add_sq _ _
          have hexp : (A₀ + ‖mη‖) ^ 2 = A₀ ^ 2 + ‖mη‖ ^ 2 + 2 * A₀ * ‖mη‖ := by ring
          linarith
        exact (pow_le_pow_left₀ (norm_nonneg _) hT_le 2).trans hsq2
      have hconv : ∫⁻ p, edist 0 (Tε p) ^ (2 : ℝ≥0∞).toReal ∂γε =
          ENNReal.ofReal (∫ p, ‖Tε p‖ ^ 2 ∂γε) := by
        have h1 : ∫⁻ p, ENNReal.ofReal (‖Tε p‖ ^ 2) ∂γε =
            ∫⁻ p, edist 0 (Tε p) ^ (2 : ℝ≥0∞).toReal ∂γε := by
          refine lintegral_congr fun p ↦ ?_
          rw [edist_zero_left, ← coe_nnNorm, ENNReal.ofReal_pow (NNReal.coe_nonneg _),
            ENNReal.ofReal_coe_nnreal]
          norm_num
        rw [← h1, ofReal_integral_eq_lintegral_ofReal hint_T2
          (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      rw [hconv]
      exact ENNReal.ofReal_ne_top
    have hγtilde_mart : IsMartingaleCoupling Prod.fst Prod.snd γtilde := by
      have hfst_id : Integrable (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)) γtilde :=
        (MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (p := 2) (q := 1)
          hγtilde_mom (by norm_num) (by simp only [ENNReal.toReal_ofNat]; norm_num)).mono'
          continuous_fst.aestronglyMeasurable
          (Filter.Eventually.of_forall fun q ↦ by simpa using norm_fst_le q)
      have hsnd_id : Integrable (Prod.snd : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
          EuclideanSpace ℝ (Fin d)) γtilde :=
        (MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (p := 2) (q := 1)
          hγtilde_mom (by norm_num) (by simp only [ENNReal.toReal_ofNat]; norm_num)).mono'
          continuous_snd.aestronglyMeasurable
          (Filter.Eventually.of_forall fun q ↦ by simpa using norm_snd_le q)
      refine isMartingaleCoupling_iff_forall_setIntegral_eq.mpr
        ⟨inferInstance, measurable_fst, hfst_id, hsnd_id, fun s hs ↦ ?_⟩
      have hfst_ge : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          Xε p.1) γε :=
        (integrable_map_measure continuous_fst.aestronglyMeasurable
          hTε_meas.aemeasurable).mp hfst_id
      have hsnd_ge : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          p.2) γε :=
        (integrable_map_measure continuous_snd.aestronglyMeasurable
          hTε_meas.aemeasurable).mp hsnd_id
      have hpre_eq : Tε ⁻¹' (Prod.fst ⁻¹' s) = Prod.fst ⁻¹' (Xε ⁻¹' s) := rfl
      rw [setIntegral_map (hs.preimage measurable_fst) continuous_fst.aestronglyMeasurable
        hTε_meas.aemeasurable,
        setIntegral_map (hs.preimage measurable_fst) continuous_snd.aestronglyMeasurable
          hTε_meas.aemeasurable, hpre_eq]
      let E : Set (EuclideanSpace ℝ (Fin d)) := Xε ⁻¹' s
      have hE_meas : MeasurableSet E := hXε_meas hs
      have hsplit_E :
          (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
            EuclideanSpace ℝ (Fin d)) ⁻¹' E =
          ((Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
            EuclideanSpace ℝ (Fin d)) ⁻¹' (A ∩ E)) ∪
          ((Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
            EuclideanSpace ℝ (Fin d)) ⁻¹' (Aᶜ ∩ E)) := by
        ext p; simp [Set.mem_inter_iff]; tauto
      have hdisj_E : Disjoint
          ((Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
            EuclideanSpace ℝ (Fin d)) ⁻¹' (A ∩ E))
          ((Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
            EuclideanSpace ℝ (Fin d)) ⁻¹' (Aᶜ ∩ E)) :=
        Set.disjoint_left.mpr fun p hp1 hp2 ↦ hp2.1 hp1.1
      rw [hsplit_E,
        setIntegral_union hdisj_E ((hA_meas.compl.inter hE_meas).preimage measurable_fst)
          hfst_ge.integrableOn hfst_ge.integrableOn,
        setIntegral_union hdisj_E ((hA_meas.compl.inter hE_meas).preimage measurable_fst)
          hsnd_ge.integrableOn hsnd_ge.integrableOn]
      congr 1
      · have hθ_null : (ENNReal.ofReal ε • (θ.prod η₂)) (Prod.fst ⁻¹' (A ∩ E)) = 0 := by
          rw [smul_apply]
          have h1 : (θ.prod η₂) (Prod.fst ⁻¹' (A ∩ E)) = 0 := by
            have hmap : (θ.prod η₂).map Prod.fst = θ := Measure.fst_prod
            rw [← Measure.map_apply measurable_fst (hA_meas.inter hE_meas), hmap]
            exact measure_mono_null Set.inter_subset_left (by simp [θ, A])
          rw [h1]
          simp
        have hfst_part : ∫ p in Prod.fst ⁻¹' (A ∩ E), Xε p.1 ∂γε =
            ∫ p in Prod.fst ⁻¹' (A ∩ E), Xε p.1 ∂γ_dens := by
          rw [Measure.restrict_add,
            integral_add_measure
              (hfst_ge.integrableOn.mono_measure (Measure.le_add_right le_rfl))
              (hfst_ge.integrableOn.mono_measure (Measure.le_add_left le_rfl)),
            setIntegral_measure_zero _ hθ_null, add_zero]
        have hsnd_part : ∫ p in Prod.fst ⁻¹' (A ∩ E), p.2 ∂γε =
            ∫ p in Prod.fst ⁻¹' (A ∩ E), p.2 ∂γ_dens := by
          rw [Measure.restrict_add,
            integral_add_measure
              (hsnd_ge.integrableOn.mono_measure (Measure.le_add_right le_rfl))
              (hsnd_ge.integrableOn.mono_measure (Measure.le_add_left le_rfl)),
            setIntegral_measure_zero _ hθ_null, add_zero]
        rw [hfst_part, hsnd_part]
        have hdens_meas : Measurable fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            ENNReal.ofReal (1 - ε * V p) :=
          ENNReal.measurable_ofReal.comp
            (measurable_const.sub (measurable_const.mul hV_meas))
        have hdens_toReal : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
            (ENNReal.ofReal (1 - ε * V p)).toReal = 1 - ε * V p := fun p ↦
          ENNReal.toReal_ofReal ((by positivity : (0 : ℝ) ≤ 1 / 2).trans (h1mV_ge p))
        have hdens_fst : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (1 - ε * V p) • Xε p.1) γ := by
          have hXε_int_μ : Integrable Xε μ := by
            have hae_A : ∀ᵐ x ∂μ, x ∈ A := by
              rw [ae_iff]
              change μ Aᶜ = 0
              dsimp [A]
              rw [compl_compl]
              exact hx₀_zero
            have hdom_μ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
                2 * (‖x‖ ^ 2 + 1 + ε * (‖R x‖ ^ 2 + 1))) μ :=
              ((hint_x2_μ.add (integrable_const (1 : ℝ))).add
                ((hint_R2.add (integrable_const (1 : ℝ))).const_mul ε)).const_mul 2
            refine hdom_μ.mono' hXε_meas.aestronglyMeasurable ?_
            filter_upwards [hae_A] with x hxA
            dsimp [Xε]
            rw [ite_eq_left hxA, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr (by linarith [h1mU_ge x]))]
            have hinv : (1 - ε * U x)⁻¹ ≤ 2 := by
              rw [inv_le_comm₀ (by linarith [h1mU_ge x]) (by norm_num)]
              linarith [h1mU_ge x]
            have hnorm_sub : ‖x - ε • R x‖ ≤ ‖x‖ + ε * ‖R x‖ := by
              calc ‖x - ε • R x‖ ≤ ‖x‖ + ‖ε • R x‖ := norm_sub_le _ _
                _ = ‖x‖ + ε * ‖R x‖ := by rw [norm_smul, Real.norm_of_nonneg hε.le]
            calc (1 - ε * U x)⁻¹ * ‖x - ε • R x‖
                ≤ 2 * (‖x‖ + ε * ‖R x‖) :=
                  mul_le_mul hinv hnorm_sub (norm_nonneg _) (by norm_num)
              _ ≤ 2 * (‖x‖ ^ 2 + 1 + ε * (‖R x‖ ^ 2 + 1)) := by
                  nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg (‖R x‖ - 1), hε.le]
          have hXε_int_γ : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              Xε p.1) γ := hcoupl.integrable_comp_fst hXε_int_μ
          refine hXε_int_γ.norm.mono'
            (((measurable_const.sub (measurable_const.mul hV_meas)).smul
              (hXε_meas.comp measurable_fst)).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun p ↦ ?_)
          rw [norm_smul, Real.norm_of_nonneg ((by positivity : (0 : ℝ) ≤ 1 / 2).trans (h1mV_ge p))]
          have hle1 : 1 - ε * V p ≤ 1 := by
            have := mul_nonneg hε.le (hV_bound p).1; linarith
          exact mul_le_of_le_one_left (norm_nonneg _) hle1
        have hdens_snd : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            (1 - ε * V p) • p.2) γ := by
          refine (hint_y2_γ.add (integrable_const (1 : ℝ))).mono'
            (((measurable_const.sub (measurable_const.mul hV_meas)).smul
              measurable_snd).aestronglyMeasurable)
            (Filter.Eventually.of_forall fun p ↦ ?_)
          dsimp only [Pi.add_apply]
          rw [norm_smul, Real.norm_of_nonneg ((by positivity : (0 : ℝ) ≤ 1 / 2).trans (h1mV_ge p))]
          have hle1 : 1 - ε * V p ≤ 1 := by
            have := mul_nonneg hε.le (hV_bound p).1; linarith
          nlinarith [sq_nonneg (‖p.2‖ - 1), norm_nonneg p.2]
        have hAE_inter_meas : MeasurableSet
            (((Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
              EuclideanSpace ℝ (Fin d)) ⁻¹' A) ∩
              ((Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
                EuclideanSpace ℝ (Fin d)) ⁻¹' E)) :=
          (hA_meas.preimage measurable_fst).inter (hE_meas.preimage measurable_fst)
        dsimp [γ_dens]
        rw [restrict_withDensity hAE_inter_meas,
          integral_withDensity_eq_integral_toReal_smul hdens_meas
            (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
          integral_withDensity_eq_integral_toReal_smul hdens_meas
            (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
        simp_rw [hdens_toReal]
        rw [← hγ_disint]
        have hset_prod :
            ((Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
              EuclideanSpace ℝ (Fin d)) ⁻¹' A) ∩
            ((Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
              EuclideanSpace ℝ (Fin d)) ⁻¹' E) = (A ∩ E) ×ˢ Set.univ := by ext; simp
        rw [hset_prod,
          Measure.setIntegral_compProd (hA_meas.inter hE_meas) MeasurableSet.univ
            (by rw [hγ_disint]; exact hdens_fst.integrableOn),
          Measure.setIntegral_compProd (hA_meas.inter hE_meas) MeasurableSet.univ
            (by rw [hγ_disint]; exact hdens_snd.integrableOn)]
        simp only [Measure.restrict_univ]
        refine setIntegral_congr_ae (hA_meas.inter hE_meas) ?_
        filter_upwards [hae_mart, hae_int_y_κ] with x hx_mart hy_int hxAE
        have hxA : x ∈ A := hxAE.1
        have hV_int_x : Integrable (fun y ↦ V (x, y)) (γ.condKernel x) :=
          Integrable.of_bound (hV_meas.comp (measurable_const.prodMk measurable_id)
            ).aestronglyMeasurable K (Filter.Eventually.of_forall fun y ↦ by
              rw [Real.norm_of_nonneg (hV_bound (x, y)).1]; exact (hV_bound (x, y)).2)
        have hVy_int_x : Integrable (fun y ↦ V (x, y) • y) (γ.condKernel x) :=
          (hy_int.norm.const_mul K).mono'
            (((hV_meas.comp (measurable_const.prodMk measurable_id)).smul measurable_id
              ).aestronglyMeasurable) (Filter.Eventually.of_forall fun y ↦ by
              rw [norm_smul, Real.norm_of_nonneg (hV_bound (x, y)).1]
              exact mul_le_mul_of_nonneg_right (hV_bound (x, y)).2 (norm_nonneg y))
        have hlhs_x : ∫ y, (1 - ε * V (x, y)) • Xε x ∂(γ.condKernel x) =
            x - ε • R x := by
          rw [integral_smul_const, integral_sub (integrable_const (1 : ℝ)) (hV_int_x.const_mul ε),
            integral_const, probReal_univ, one_smul, integral_const_mul]
          dsimp [Xε, U]
          simp only [hxA, ↓reduceIte]
          rw [smul_smul, mul_inv_cancel₀ (by linarith [h1mU_ge x]), one_smul]
        have hrhs_x : ∫ y, (1 - ε * V (x, y)) • y ∂(γ.condKernel x) =
            x - ε • R x := by
          have hfun : (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 - ε * V (x, y)) • y) =
              fun y ↦ y - ε • (V (x, y) • y) := by
            ext y; rw [sub_smul, one_smul, smul_smul]
          have hVy_smul_int : Integrable (fun y ↦ ε • (V (x, y) • y)) (γ.condKernel x) :=
            hVy_int_x.smul ε
          rw [hfun, integral_sub hy_int hVy_smul_int, hx_mart, integral_smul]
        exact hlhs_x.trans hrhs_x.symm
      · have hγ_null : γ_dens (Prod.fst ⁻¹' (Aᶜ ∩ E)) = 0 := by
          refine measure_mono_null (Set.preimage_mono Set.inter_subset_left) ?_
          have h1 : γ (Prod.fst ⁻¹' Aᶜ) = 0 := by
            rw [← Measure.map_apply measurable_fst hA_meas.compl]
            change μ Aᶜ = 0
            dsimp [A]
            rw [compl_compl]
            exact hx₀_zero
          dsimp [γ_dens]
          rw [withDensity_apply _ (hA_meas.preimage measurable_fst).compl]
          exact setLIntegral_measure_zero _ _ h1
        have hfst_part : ∫ p in Prod.fst ⁻¹' (Aᶜ ∩ E), Xε p.1 ∂γε =
            ∫ p in Prod.fst ⁻¹' (Aᶜ ∩ E), Xε p.1 ∂(ENNReal.ofReal ε • (θ.prod η₂)) := by
          rw [Measure.restrict_add,
            integral_add_measure
              (hfst_ge.integrableOn.mono_measure (Measure.le_add_right le_rfl))
              (hfst_ge.integrableOn.mono_measure (Measure.le_add_left le_rfl)),
            setIntegral_measure_zero _ hγ_null, zero_add]
        have hsnd_part : ∫ p in Prod.fst ⁻¹' (Aᶜ ∩ E), p.2 ∂γε =
            ∫ p in Prod.fst ⁻¹' (Aᶜ ∩ E), p.2 ∂(ENNReal.ofReal ε • (θ.prod η₂)) := by
          rw [Measure.restrict_add,
            integral_add_measure
              (hsnd_ge.integrableOn.mono_measure (Measure.le_add_right le_rfl))
              (hsnd_ge.integrableOn.mono_measure (Measure.le_add_left le_rfl)),
            setIntegral_measure_zero _ hγ_null, zero_add]
        rw [hfst_part, hsnd_part, Measure.restrict_smul,
          integral_smul_measure, integral_smul_measure]
        congr 1
        have hset_prod : (Prod.fst : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →
            EuclideanSpace ℝ (Fin d)) ⁻¹' (Aᶜ ∩ E) = (Aᶜ ∩ E) ×ˢ Set.univ := by ext; simp
        have hfst_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            Xε p.1) (θ.prod η₂) :=
          (integrable_smul_measure (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top).mp
            (hfst_ge.mono_measure (Measure.le_add_left le_rfl))
        have hsnd_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            p.2) (θ.prod η₂) :=
          (integrable_smul_measure (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top).mp
            (hsnd_ge.mono_measure (Measure.le_add_left le_rfl))
        rw [hset_prod,
          MeasureTheory.setIntegral_prod (f := fun p : EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d) ↦ Xε p.1) hfst_prod.integrableOn,
          MeasureTheory.setIntegral_prod (f := fun p : EuclideanSpace ℝ (Fin d) ×
            EuclideanSpace ℝ (Fin d) ↦ p.2) hsnd_prod.integrableOn]
        simp only [Measure.restrict_univ, integral_const, probReal_univ, one_smul, hmη_eq]
        rw [← integral_const mη]
        refine setIntegral_congr_fun (hA_meas.compl.inter hE_meas) fun x hx ↦ ?_
        dsimp [Xε]
        rw [ite_eq_right hx.1]
    have hγtilde_plan : IsBackwardMartingalePlan ν γtilde :=
      ⟨hγtilde_prob, hγtilde_mom, hγtilde_snd, hγtilde_mart⟩
    -- Optimality of γ gives ∫ S(Xε(x), Xε(x)) dγε ≤ ∫ S(x, x) dγ
    have hval_le : primalValue S γtilde ≤ primalValue S γ := hopt γtilde hγtilde_plan
    rw [(primalValue_eq_half_integral_pseudoSq_fst hS.isSymm hγtilde_plan).1,
      (primalValue_eq_half_integral_pseudoSq_fst hS.isSymm hγ).1] at hval_le
    have hint_ge_sq : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pseudoSq S (Xε p.1)) γε := by
      have h1 := integrable_pseudoSq_fst_of_hasFiniteMoment S hγtilde_mom
      exact (integrable_map_measure
        ((continuous_pseudoSq S).comp continuous_fst).aestronglyMeasurable
        hTε_meas.aemeasurable).mp h1
    have hsq_le : ∫ p, pseudoSq S (Xε p.1) ∂γε ≤ ∫ p, pseudoSq S p.1 ∂γ := by
      have hmap_sq : ∫ q, pseudoSq S q.1 ∂γtilde = ∫ p, pseudoSq S (Xε p.1) ∂γε :=
        integral_map hTε_meas.aemeasurable
          ((continuous_pseudoSq S).comp continuous_fst).aestronglyMeasurable
      rw [← hmap_sq]
      linarith
    -- Expand LHS over γε = γ_dens + ε • (θ.prod η₂) and disintegrate γ_dens via μ ⊗ₘ γ.condKernel
    rw [integral_add_measure
        (hint_ge_sq.mono_measure (Measure.le_add_right le_rfl))
        (hint_ge_sq.mono_measure (Measure.le_add_left le_rfl)),
      integral_smul_measure, ENNReal.toReal_ofReal hε.le] at hsq_le
    have htheta_term : ∫ p, pseudoSq S (Xε p.1) ∂(θ.prod η₂) = pseudoSq S mη := by
      have hmap : (θ.prod η₂).map Prod.fst = θ := Measure.fst_prod
      have h1 : ∫ p, pseudoSq S (Xε p.1) ∂(θ.prod η₂) = ∫ x, pseudoSq S (Xε x) ∂θ := by
        have h_im := integral_map (μ := θ.prod η₂) measurable_fst.aemeasurable
          ((continuous_pseudoSq S).measurable.comp hXε_meas).aestronglyMeasurable
        rw [hmap] at h_im
        exact h_im.symm
      rw [h1, integral_dirac]
      simp [Xε, A]
    rw [htheta_term] at hsq_le
    have hdens_term : ∫ p, pseudoSq S (Xε p.1) ∂γ_dens =
        ∫ x, (1 - ε * U x)⁻¹ * pseudoSq S (x - ε • R x) ∂μ := by
      let f_nn : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ≥0 :=
        fun p ↦ ⟨1 - ε * V p, by linarith [h1mV_ge p]⟩
      have hf_nn_meas : Measurable f_nn :=
        (measurable_const.sub (measurable_const.mul hV_meas)).subtype_mk
      have hγ_dens_eq : γ_dens = γ.withDensity fun p ↦ (f_nn p : ℝ≥0∞) := by
        dsimp [γ_dens, f_nn]
        congr 1; ext p
        exact ENNReal.ofReal_eq_coe_nnreal (by linarith [h1mV_ge p])
      rw [hγ_dens_eq, ← setIntegral_univ,
        setIntegral_withDensity_eq_setIntegral_smul hf_nn_meas
          (fun p ↦ pseudoSq S (Xε p.1)) MeasurableSet.univ,
        setIntegral_univ]
      change ∫ p, (1 - ε * V p) * pseudoSq S (Xε p.1) ∂γ = _
      have hdens_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          (1 - ε * V p) * pseudoSq S (Xε p.1)) γ := by
        have h1 := (integrable_withDensity_iff
          (f := fun p ↦ ENNReal.ofReal (1 - ε * V p))
          (ENNReal.measurable_ofReal.comp
            (measurable_const.sub (measurable_const.mul hV_meas)))
          (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp
          (hint_ge_sq.mono_measure (Measure.le_add_right le_rfl))
        refine h1.congr (Filter.Eventually.of_forall fun p ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (by linarith [h1mV_ge p]), mul_comm]
      rw [← hγ_disint, Measure.integral_compProd (by rw [hγ_disint]; exact hdens_int)]
      have hae_A : ∀ᵐ x ∂μ, x ∈ A := by
        rw [ae_iff]
        have hcompl : {x | ¬ x ∈ A} = {x₀} := by ext x; simp [A]
        rw [hcompl]
        exact hx₀_zero
      refine integral_congr_ae (hae_A.mono fun x hxA ↦ ?_)
      dsimp only
      have hV_int_x : Integrable (fun y ↦ V (x, y)) (γ.condKernel x) :=
        Integrable.of_bound (hV_meas.comp (measurable_const.prodMk measurable_id)
          ).aestronglyMeasurable K (Filter.Eventually.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (hV_bound (x, y)).1]; exact (hV_bound (x, y)).2)
      rw [integral_mul_const, integral_sub (integrable_const (1 : ℝ)) (hV_int_x.const_mul ε),
        integral_const, probReal_univ, one_smul, integral_const_mul]
      dsimp [Xε, U]
      simp only [hxA, ↓reduceIte]
      rw [pseudoSq_def, pseudoInner_smul_left, pseudoInner_smul_right, ← pseudoSq_def]
      have hne0 : 1 - ε * ∫ y, V (x, y) ∂(γ.condKernel x) ≠ 0 := by
        have := h1mU_ge x
        dsimp [U] at this
        linarith
      field_simp [hne0]
    have hγ_sq_μ : ∫ p, pseudoSq S p.1 ∂γ = ∫ x, pseudoSq S x ∂μ := by
      dsimp [μ]
      rw [integral_map measurable_fst.aemeasurable (continuous_pseudoSq S).aestronglyMeasurable]
    rw [hdens_term, hγ_sq_μ] at hsq_le
    have hint_term1 : Integrable (fun x ↦ (1 - ε * U x)⁻¹ * pseudoSq S (x - ε • R x)) μ := by
      let L₀ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
        S.toEuclideanLin.toContinuousLinearMap
      have hdom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
          4 * ‖L₀‖ * ‖x‖ ^ 2 + 4 * ‖L₀‖ * ε ^ 2 * ‖R x‖ ^ 2) μ :=
        (hint_x2_μ.const_mul (4 * ‖L₀‖)).add (hint_R2.const_mul (4 * ‖L₀‖ * ε ^ 2))
      have hmeas_t1 : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
          (1 - ε * U x)⁻¹ * pseudoSq S (x - ε • R x)) :=
        ((measurable_const.sub (measurable_const.mul hU_meas)).inv).mul
          ((continuous_pseudoSq S).measurable.comp
            (measurable_id.sub (hR_meas.const_smul ε)))
      refine hdom.mono' hmeas_t1.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (inv_nonneg.mpr (by linarith [h1mU_ge x]))]
      have hinv : (1 - ε * U x)⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ (by linarith [h1mU_ge x]) zero_lt_two]
        linarith [h1mU_ge x]
      have hsq : |pseudoSq S (x - ε • R x)| ≤ ‖L₀‖ * ‖x - ε • R x‖ ^ 2 := abs_pseudoSq_le S _
      have hsub : ‖x - ε • R x‖ ≤ ‖x‖ + ε * ‖R x‖ := by
        calc ‖x - ε • R x‖ ≤ ‖x‖ + ‖ε • R x‖ := norm_sub_le _ _
          _ = ‖x‖ + ε * ‖R x‖ := by rw [norm_smul, Real.norm_of_nonneg hε.le]
      have hsq_norm : ‖x - ε • R x‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ε ^ 2 * ‖R x‖ ^ 2) := by
        have h1 : ‖x - ε • R x‖ ^ 2 ≤ (‖x‖ + ε * ‖R x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hsub 2
        have h2 : 2 * ‖x‖ * (ε * ‖R x‖) ≤ ‖x‖ ^ 2 + (ε * ‖R x‖) ^ 2 :=
          two_mul_le_add_sq ‖x‖ (ε * ‖R x‖)
        have h3 : (‖x‖ + ε * ‖R x‖) ^ 2 ≤ 2 * (‖x‖ ^ 2 + ε ^ 2 * ‖R x‖ ^ 2) := by
          have hexp : (‖x‖ + ε * ‖R x‖) ^ 2 =
              ‖x‖ ^ 2 + (ε * ‖R x‖) ^ 2 + 2 * ‖x‖ * (ε * ‖R x‖) := by ring
          have hmp : (ε * ‖R x‖) ^ 2 = ε ^ 2 * ‖R x‖ ^ 2 := mul_pow _ _ 2
          linarith
        exact h1.trans h3
      have hsq_abs : |pseudoSq S (x - ε • R x)| ≤ ‖L₀‖ * (2 * (‖x‖ ^ 2 + ε ^ 2 * ‖R x‖ ^ 2)) :=
        hsq.trans (mul_le_mul_of_nonneg_left hsq_norm (norm_nonneg L₀))
      calc (1 - ε * U x)⁻¹ * |pseudoSq S (x - ε • R x)|
          ≤ 2 * (‖L₀‖ * (2 * (‖x‖ ^ 2 + ε ^ 2 * ‖R x‖ ^ 2))) :=
            mul_le_mul hinv hsq_abs (abs_nonneg _) zero_le_two
        _ = 4 * ‖L₀‖ * ‖x‖ ^ 2 + 4 * ‖L₀‖ * ε ^ 2 * ‖R x‖ ^ 2 := by ring
    have hint_term2 : Integrable (pseudoSq S) μ :=
      (integrable_map_measure (continuous_pseudoSq S).aestronglyMeasurable
        measurable_fst.aemeasurable).mpr
        (integrable_pseudoSq_fst_of_hasFiniteMoment S hγ.hasFiniteMoment)
    rw [integral_div, integral_sub hint_term1 hint_term2]
    have hdiff_le : (∫ x, (1 - ε * U x)⁻¹ * pseudoSq S (x - ε • R x) ∂μ) -
        (∫ x, pseudoSq S x ∂μ) ≤ -(ε * pseudoSq S mη) := by
      simp only [smul_eq_mul] at hsq_le
      linarith
    have hdiv_le : ((∫ x, (1 - ε * U x)⁻¹ * pseudoSq S (x - ε • R x) ∂μ) -
        (∫ x, pseudoSq S x ∂μ)) / ε ≤ -pseudoSq S mη := by
      rw [div_le_iff₀ hε]
      linarith
    linarith
  -- Pass to the limit ε_n = ε₀ / (n + 2) → 0 via Dominated Convergence
  let εs : ℕ → ℝ := fun n ↦ ε₀ / ((n : ℝ) + 2)
  have hεs_pos : ∀ n, 0 < εs n := fun n ↦ by positivity
  have hεs_lt : ∀ n, εs n < ε₀ := fun n ↦ by
    dsimp [εs]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hεs_lim : Tendsto εs atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    S.toEuclideanLin.toContinuousLinearMap
  have h_quot_eq : ∀ (n : ℕ) (x : EuclideanSpace ℝ (Fin d)),
      ((1 - εs n * U x)⁻¹ * pseudoSq S (x - εs n • R x) - pseudoSq S x) / εs n =
        (pseudoSq S x * U x - 2 * pseudoInner S x (R x) + εs n * pseudoSq S (R x)) /
          (1 - εs n * U x) := by
    intro n x
    have h1m_ge : 1 / 2 ≤ 1 - εs n * U x := by
      have hK1 : 0 < K + 1 := by positivity
      have h1 : εs n * (K + 1) < 1 / 2 := by
        calc εs n * (K + 1) < ε₀ * (K + 1) := mul_lt_mul_of_pos_right (hεs_lt n) hK1
          _ = 1 / 2 := by dsimp [ε₀]; field_simp [hK1.ne']
      have hle : εs n * U x ≤ εs n * K := mul_le_mul_of_nonneg_left (hU_bound x).2 (hεs_pos n).le
      nlinarith [hK_nonneg]
    have h1m_ne : 1 - εs n * U x ≠ 0 := by linarith
    have hε_ne : εs n ≠ 0 := (hεs_pos n).ne'
    rw [pseudoSq_sub hS.isSymm, pseudoInner_smul_right,
      show pseudoSq S (εs n • R x) = εs n ^ 2 * pseudoSq S (R x) by
        rw [pseudoSq_def, pseudoInner_smul_left, pseudoInner_smul_right, ← pseudoSq_def]; ring]
    field_simp [h1m_ne, hε_ne]
    ring
  have h_dom : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      2 * (‖L‖ * K * ‖x‖ ^ 2 + ‖L‖ * (‖x‖ ^ 2 + ‖R x‖ ^ 2) + ‖L‖ * ‖R x‖ ^ 2)) μ :=
    (((hint_x2_μ.const_mul (‖L‖ * K)).add
      ((hint_x2_μ.add hint_R2).const_mul ‖L‖)).add
      (hint_R2.const_mul ‖L‖)).const_mul 2
  have h_dom_n : ∀ n, ∀ᵐ x ∂μ,
      ‖((1 - εs n * U x)⁻¹ * pseudoSq S (x - εs n • R x) - pseudoSq S x) / εs n‖ ≤
        2 * (‖L‖ * K * ‖x‖ ^ 2 + ‖L‖ * (‖x‖ ^ 2 + ‖R x‖ ^ 2) + ‖L‖ * ‖R x‖ ^ 2) := by
    intro n
    refine Filter.Eventually.of_forall fun x ↦ ?_
    rw [h_quot_eq n x, Real.norm_eq_abs, abs_div]
    have h1m_ge : 1 / 2 ≤ 1 - εs n * U x := by
      have h1 : εs n * (K + 1) < 1 / 2 := by
        calc εs n * (K + 1) < ε₀ * (K + 1) :=
              mul_lt_mul_of_pos_right (hεs_lt n) (by positivity)
          _ = 1 / 2 := by dsimp [ε₀]; field_simp [show K + 1 ≠ 0 by positivity]
      have hle : εs n * U x ≤ εs n * K := mul_le_mul_of_nonneg_left (hU_bound x).2 (hεs_pos n).le
      nlinarith [hK_nonneg]
    have hεs_le1 : εs n ≤ 1 := by
      have hlt := hεs_lt n; dsimp [ε₀] at hlt
      have : 1 / (2 * (K + 1)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have hnum_le : |pseudoSq S x * U x - 2 * pseudoInner S x (R x) + εs n * pseudoSq S (R x)| ≤
        ‖L‖ * K * ‖x‖ ^ 2 + ‖L‖ * (‖x‖ ^ 2 + ‖R x‖ ^ 2) + ‖L‖ * ‖R x‖ ^ 2 := by
      have hb1 : |pseudoSq S x * U x| ≤ ‖L‖ * K * ‖x‖ ^ 2 := by
        rw [abs_mul, abs_of_nonneg (hU_bound x).1]
        have hsq := abs_pseudoSq_le S x
        calc |pseudoSq S x| * U x ≤ (‖L‖ * ‖x‖ ^ 2) * K :=
              mul_le_mul hsq (hU_bound x).2 (hU_bound x).1 (by positivity)
          _ = ‖L‖ * K * ‖x‖ ^ 2 := by ring
      have hb2 : |2 * pseudoInner S x (R x)| ≤ ‖L‖ * (‖x‖ ^ 2 + ‖R x‖ ^ 2) := by
        rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
        have hin := norm_pseudoInner_le S x (R x)
        have h2xx : 2 * (‖x‖ * ‖R x‖) ≤ ‖x‖ ^ 2 + ‖R x‖ ^ 2 := by
          nlinarith [sq_nonneg (‖x‖ - ‖R x‖)]
        calc 2 * |pseudoInner S x (R x)|
            ≤ 2 * (‖L‖ * ‖x‖ * ‖R x‖) := mul_le_mul_of_nonneg_left hin (by positivity)
          _ = ‖L‖ * (2 * (‖x‖ * ‖R x‖)) := by ring
          _ ≤ ‖L‖ * (‖x‖ ^ 2 + ‖R x‖ ^ 2) := mul_le_mul_of_nonneg_left h2xx (norm_nonneg L)
      have hb3 : |εs n * pseudoSq S (R x)| ≤ ‖L‖ * ‖R x‖ ^ 2 := by
        rw [abs_mul, abs_of_nonneg (hεs_pos n).le]
        have hsq := abs_pseudoSq_le S (R x)
        calc εs n * |pseudoSq S (R x)| ≤ 1 * (‖L‖ * ‖R x‖ ^ 2) :=
              mul_le_mul hεs_le1 hsq (abs_nonneg _) zero_le_one
          _ = ‖L‖ * ‖R x‖ ^ 2 := one_mul _
      calc |pseudoSq S x * U x - 2 * pseudoInner S x (R x) + εs n * pseudoSq S (R x)|
          ≤ |pseudoSq S x * U x - 2 * pseudoInner S x (R x)| + |εs n * pseudoSq S (R x)| :=
            abs_add_le _ _
        _ ≤ |pseudoSq S x * U x| + |2 * pseudoInner S x (R x)| + |εs n * pseudoSq S (R x)| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ ‖L‖ * K * ‖x‖ ^ 2 + ‖L‖ * (‖x‖ ^ 2 + ‖R x‖ ^ 2) + ‖L‖ * ‖R x‖ ^ 2 := by linarith
    have hden_pos : 0 < 1 - εs n * U x := by linarith [h1m_ge]
    rw [abs_of_pos hden_pos, div_le_iff₀ hden_pos]
    have hB_nonneg : 0 ≤ ‖L‖ * K * ‖x‖ ^ 2 + ‖L‖ * (‖x‖ ^ 2 + ‖R x‖ ^ 2) + ‖L‖ * ‖R x‖ ^ 2 := by
      positivity
    nlinarith [h1m_ge, hnum_le, hB_nonneg]
  have h_lim_x : ∀ᵐ x ∂μ,
      Tendsto (fun n ↦ ((1 - εs n * U x)⁻¹ * pseudoSq S (x - εs n • R x) - pseudoSq S x) / εs n)
        atTop (𝓝 (pseudoSq S x * U x - 2 * pseudoInner S x (R x))) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have h_rewr : (fun n ↦ ((1 - εs n * U x)⁻¹ * pseudoSq S (x - εs n • R x) - pseudoSq S x) /
        εs n) = fun n ↦
        (pseudoSq S x * U x - 2 * pseudoInner S x (R x) + εs n * pseudoSq S (R x)) /
          (1 - εs n * U x) := funext fun n ↦ h_quot_eq n x
    rw [h_rewr]
    have hnum_lim : Tendsto (fun n ↦ pseudoSq S x * U x - 2 * pseudoInner S x (R x) +
        εs n * pseudoSq S (R x)) atTop
        (𝓝 (pseudoSq S x * U x - 2 * pseudoInner S x (R x))) := by
      simpa using tendsto_const_nhds.add (hεs_lim.mul_const (pseudoSq S (R x)))
    have hden_lim : Tendsto (fun n ↦ 1 - εs n * U x) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (hεs_lim.mul_const (U x))
    have hdiv := hnum_lim.div hden_lim one_ne_zero
    rw [div_one] at hdiv
    exact hdiv
  have h_dct : Tendsto
      (fun n ↦ ∫ x, ((1 - εs n * U x)⁻¹ * pseudoSq S (x - εs n • R x) - pseudoSq S x) / εs n ∂μ)
      atTop (𝓝 (∫ x, (pseudoSq S x * U x - 2 * pseudoInner S x (R x)) ∂μ)) :=
    tendsto_integral_of_dominated_convergence
      (fun x ↦ 2 * (‖L‖ * K * ‖x‖ ^ 2 + ‖L‖ * (‖x‖ ^ 2 + ‖R x‖ ^ 2) + ‖L‖ * ‖R x‖ ^ 2))
      (fun n ↦ (((((measurable_const (a := (1 : ℝ))).sub (hU_meas.const_mul (εs n))).inv).mul
        ((continuous_pseudoSq S).measurable.comp
          (measurable_id.sub (hR_meas.const_smul (εs n))))).sub
        (continuous_pseudoSq S).measurable).div_const (εs n) |>.aestronglyMeasurable)
      h_dom h_dom_n h_lim_x
  have h_all_le : ∀ n,
      (∫ x, ((1 - εs n * U x)⁻¹ * pseudoSq S (x - εs n • R x) - pseudoSq S x) / εs n ∂μ) +
        pseudoSq S mη ≤ 0 :=
    fun n ↦ h_pert_ineq (εs n) (hεs_pos n) (hεs_lt n)
  have h_lim_le : (∫ x, (pseudoSq S x * U x - 2 * pseudoInner S x (R x)) ∂μ) +
      pseudoSq S mη ≤ 0 :=
    le_of_tendsto (h_dct.add tendsto_const_nhds) (Filter.Eventually.of_forall h_all_le)
  -- Rewrite ∫ x, (S(x,x) U(x) - 2 S(x, R(x))) dμ = ∫ p, (S(x,x) - 2 S(x,y)) dη
  have h_fubini : ∫ x, (pseudoSq S x * U x - 2 * pseudoInner S x (R x)) ∂μ =
      ∫ p, (pseudoSq S p.1 - 2 * pseudoInner S p.1 p.2) ∂η := by
    have h_inner_x : ∀ᵐ x ∂μ,
        pseudoSq S x * U x - 2 * pseudoInner S x (R x) =
          ∫ y, (pseudoSq S x - 2 * pseudoInner S x y) * V (x, y) ∂(γ.condKernel x) := by
      filter_upwards [hae_int_y_κ] with x hy_int
      have hV_int_x : Integrable (fun y ↦ V (x, y)) (γ.condKernel x) :=
        Integrable.of_bound (hV_meas.comp (measurable_const.prodMk measurable_id)
          ).aestronglyMeasurable K (Filter.Eventually.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (hV_bound (x, y)).1]; exact (hV_bound (x, y)).2)
      have hVy_int_x : Integrable (fun y ↦ V (x, y) • y) (γ.condKernel x) :=
        (hy_int.norm.const_mul K).mono'
          (((hV_meas.comp (measurable_const.prodMk measurable_id)).smul measurable_id
            ).aestronglyMeasurable) (Filter.Eventually.of_forall fun y ↦ by
            rw [norm_smul, Real.norm_of_nonneg (hV_bound (x, y)).1]
            exact mul_le_mul_of_nonneg_right (hV_bound (x, y)).2 (norm_nonneg y))
      let φx : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := innerSL ℝ (S.toEuclideanLin x)
      have hφx_apply : ∀ y, φx y = pseudoInner S x y := fun y ↦ by
        rw [innerSL_apply_apply, ← pseudoInner_eq_inner_symm hS.isSymm]
      have hcomm_R : pseudoInner S x (R x) =
          ∫ y, pseudoInner S x y * V (x, y) ∂(γ.condKernel x) := by
        rw [← hφx_apply (R x)]
        change φx (∫ y, V (x, y) • y ∂(γ.condKernel x)) = _
        rw [← φx.integral_comp_comm hVy_int_x]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [map_smul, smul_eq_mul, hφx_apply y, mul_comm]
      have h1_int : Integrable (fun y ↦ pseudoSq S x * V (x, y)) (γ.condKernel x) :=
        hV_int_x.const_mul _
      have h2_int : Integrable (fun y ↦ 2 * pseudoInner S x y * V (x, y)) (γ.condKernel x) :=
        ((φx.integrable_comp hVy_int_x).const_mul 2).congr
          (Filter.Eventually.of_forall fun y ↦ by
            simp only [φx, innerSL_apply_apply, map_smul, smul_eq_mul,
              ← pseudoInner_eq_inner_symm hS.isSymm]
            ring)
      have hsub_fun : (fun y ↦ (pseudoSq S x - 2 * pseudoInner S x y) * V (x, y)) =
          fun y ↦ pseudoSq S x * V (x, y) - 2 * pseudoInner S x y * V (x, y) := by
        ext y; ring
      rw [hsub_fun, integral_sub h1_int h2_int, integral_const_mul,
        show (∫ y, 2 * pseudoInner S x y * V (x, y) ∂(γ.condKernel x)) =
          2 * ∫ y, pseudoInner S x y * V (x, y) ∂(γ.condKernel x) by
            rw [← integral_const_mul]
            refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring),
        ← hcomm_R]
    rw [integral_congr_ae h_inner_x]
    have hint_η : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        pseudoSq S p.1 - 2 * pseudoInner S p.1 p.2) η :=
      (integrable_pseudoSq_fst_of_hasFiniteMoment S hη_mom).sub
        ((integrable_pseudoInner_of_hasFiniteMoment S hη_mom).const_mul 2)
    have hint_γV : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (pseudoSq S p.1 - 2 * pseudoInner S p.1 p.2) * V p) γ := by
      have h1 := (integrable_withDensity_iff
        hV_meas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mp hint_η
      refine h1.congr (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hV_bound p).1]
    have h_eq1 : ∫ x, (∫ y, (pseudoSq S x - 2 * pseudoInner S x y) * V (x, y)
        ∂(γ.condKernel x)) ∂μ =
        ∫ p, (pseudoSq S p.1 - 2 * pseudoInner S p.1 p.2) * V p ∂γ := by
      conv_rhs => rw [← hγ_disint]
      exact (Measure.integral_compProd (by rw [hγ_disint]; exact hint_γV)).symm
    have h_eq2 : ∫ p, (pseudoSq S p.1 - 2 * pseudoInner S p.1 p.2) * V p ∂γ =
        ∫ p, (pseudoSq S p.1 - 2 * pseudoInner S p.1 p.2) ∂η := by
      change ∫ p, (pseudoSq S p.1 - 2 * pseudoInner S p.1 p.2) * V p ∂γ =
        ∫ p, (pseudoSq S p.1 - 2 * pseudoInner S p.1 p.2)
          ∂(γ.withDensity fun p ↦ ENNReal.ofReal (V p))
      rw [integral_withDensity_eq_integral_toReal_smul
        hV_meas.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hV_bound p).1, smul_eq_mul, mul_comm]
    exact h_eq1.trans h_eq2
  rw [h_fubini] at h_lim_le
  have h_half : ∫ p, (pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1) ∂η =
      -(1 / 2 : ℝ) * ∫ p, (pseudoSq S p.1 - 2 * pseudoInner S p.1 p.2) ∂η := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by ring)
  dsimp [mη] at h_lim_le
  linarith

/-- **Lemma 3 (`\label{lem:3}`, `\eqref{eq:12}`)**: Let $S \in \mathcal{S}^d_m$,
$\nu \in \mathcal{P}_2(\mathbb{R}^d)$, and $\gamma$ be an optimal plan for `\eqref{eq:4}`.
Then for every $\eta \in \mathcal{P}_2(\mathbb{R}^{2d})$ with
$\mathrm{supp}(\eta) \subseteq \mathrm{supp}(\gamma)$,
$$\int \left(S(x, y) - \frac{1}{2} S(x, x)\right) d\eta \ge
  \frac{1}{2} S(\eta(y), \eta(y)).$$ -/
theorem first_order_optimality_condition
    {S : Matrix (Fin d) (Fin d) ℝ} {m : ℕ} (hS : IsPseudoEuclideanMatrix S m)
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure ν]
    {γ : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hγ : IsBackwardMartingalePlan ν γ)
    (hopt : ∀ γ', IsBackwardMartingalePlan ν γ' → primalValue S γ' ≤ primalValue S γ)
    {η : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure η] (hη : TauCeti.HasFiniteMoment 2 η)
    (hsupp : η.support ⊆ γ.support) :
    (1 / 2 : ℝ) * pseudoSq S (∫ p, p.2 ∂η) ≤
      ∫ p, (pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1) ∂η := by
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hγ2 : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) γ := by
    simpa using hγ.hasFiniteMoment
  have hη2 : TauCeti.HasFiniteMoment (ENNReal.ofReal 2) η := by
    simpa using hη
  obtain ⟨ηs, V, C, hprops, hlim⟩ :=
    MeasureTheory.exists_boundedDensity_tendsto_wassersteinEDist (p := 2) (by norm_num)
      hγ2 hη2 hsupp
  let f : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun p ↦
    pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    S.toEuclideanLin.toContinuousLinearMap
  have hf_cont : Continuous f :=
    ((continuous_pseudoInner S).comp (continuous_fst.prodMk continuous_snd)).sub
      (continuous_const.mul ((continuous_pseudoSq S).comp continuous_fst))
  have hf_bound : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ‖f p‖ ≤ (2 * ‖L‖) * (1 + dist p 0 ^ (2 : ℝ)) := by
    intro p
    rw [Real.norm_eq_abs, dist_zero_right, Real.rpow_two]
    have h1 : |pseudoInner S p.1 p.2| ≤ ‖L‖ * ‖p.1‖ * ‖p.2‖ := norm_pseudoInner_le S p.1 p.2
    have h2 : |pseudoSq S p.1| ≤ ‖L‖ * ‖p.1‖ ^ 2 := abs_pseudoSq_le S p.1
    have hp1 : ‖p.1‖ ≤ ‖p‖ := norm_fst_le p
    have hp2 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
    have hcalc : |f p| ≤ |pseudoInner S p.1 p.2| + (1 / 2 : ℝ) * |pseudoSq S p.1| := by
      dsimp [f]
      calc |pseudoInner S p.1 p.2 - (1 / 2 : ℝ) * pseudoSq S p.1|
          ≤ |pseudoInner S p.1 p.2| + |(1 / 2 : ℝ) * pseudoSq S p.1| := abs_sub _ _
        _ = |pseudoInner S p.1 p.2| + (1 / 2 : ℝ) * |pseudoSq S p.1| := by
            rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hprod : ‖p.1‖ * ‖p.2‖ ≤ 1 + ‖p‖ ^ 2 := by
      have hmul : ‖p.1‖ * ‖p.2‖ ≤ ‖p‖ ^ 2 := by
        rw [sq]
        exact mul_le_mul hp1 hp2 (norm_nonneg p.2) (norm_nonneg p)
      linarith
    have hsq1 : ‖p.1‖ ^ 2 ≤ 1 + ‖p‖ ^ 2 := by
      have h1sq : ‖p.1‖ ^ 2 ≤ ‖p‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg p.1) hp1 2
      linarith
    have hL0 : 0 ≤ ‖L‖ := norm_nonneg L
    have h1' : |pseudoInner S p.1 p.2| ≤ ‖L‖ * (1 + ‖p‖ ^ 2) := by
      calc |pseudoInner S p.1 p.2| ≤ ‖L‖ * ‖p.1‖ * ‖p.2‖ := h1
        _ = ‖L‖ * (‖p.1‖ * ‖p.2‖) := by ring
        _ ≤ ‖L‖ * (1 + ‖p‖ ^ 2) := mul_le_mul_of_nonneg_left hprod hL0
    have h2' : (1 / 2 : ℝ) * |pseudoSq S p.1| ≤ (1 / 2 : ℝ) * (‖L‖ * (1 + ‖p‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hsq1 hL0)) (by positivity)
    set A : ℝ := ‖L‖ * (1 + ‖p‖ ^ 2)
    have _hA0 : 0 ≤ A := mul_nonneg hL0 (by positivity)
    have h_expand : (2 * ‖L‖) * (1 + ‖p‖ ^ 2) = 2 * A := by dsimp [A]; ring
    linarith
  have h_all_n : ∀ n,
      (1 / 2 : ℝ) * pseudoSq S (∫ p, p.2 ∂(ηs n)) ≤ ∫ p, f p ∂(ηs n) := by
    intro n
    obtain ⟨hprob_n, _, hV_meas, hVC, hdens⟩ := hprops n
    have hC_nonneg : 0 ≤ C n :=
      (hVC (0, 0)).1.trans (hVC (0, 0)).2
    have hprob_dens : IsProbabilityMeasure (γ.withDensity fun p ↦ ENNReal.ofReal (V n p)) :=
      hdens ▸ hprob_n
    have hbd := first_order_optimality_boundedDensity hS hγ hopt hV_meas hC_nonneg (hVC) hprob_dens
    simpa [← hdens, f] using hbd
  -- Pass to the limit n → ∞ in W_2
  have hlim_f : Tendsto (fun n ↦ ∫ p, f p ∂(ηs n)) atTop (𝓝 (∫ p, f p ∂η)) :=
    MeasureTheory.tendsto_integral_of_tendsto_wassersteinEDist (p := 2) (q := 2)
      (by norm_num) (by norm_num)
      (Filter.Eventually.of_forall fun n ↦ (hprops n).1) hη (by simpa using hlim) 0
      (by norm_num) (by norm_num) hf_cont hf_bound
  have hlim_coord : ∀ i : Fin d,
      Tendsto (fun n ↦ ∫ p, p.2 i ∂(ηs n)) atTop (𝓝 (∫ p, p.2 i ∂η)) := by
    intro i
    let projI : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i
    refine MeasureTheory.tendsto_integral_of_tendsto_wassersteinEDist (p := 2) (q := 1)
      (by norm_num) (by norm_num)
      (Filter.Eventually.of_forall fun n ↦ (hprops n).1) hη (by simpa using hlim) 0
      (by norm_num) (by norm_num)
      (projI.continuous.comp continuous_snd) (C := 1) fun p ↦ ?_
    rw [Real.norm_eq_abs, dist_zero_right, Real.rpow_one, one_mul]
    have hi : |p.2 i| ≤ ‖p‖ := (PiLp.norm_apply_le p.2 i).trans (norm_snd_le p)
    linarith
  have hlim_mean : Tendsto (fun n ↦ ∫ p, p.2 ∂(ηs n)) atTop (𝓝 (∫ p, p.2 ∂η)) := by
    let projI : ∀ i : Fin d, EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := fun i ↦ EuclideanSpace.proj i
    have hcomm_n : ∀ (n : ℕ) (i : Fin d), (∫ p, p.2 ∂(ηs n)) i = ∫ p, p.2 i ∂(ηs n) := fun n i ↦ by
      have : IsProbabilityMeasure (ηs n) := (hprops n).1
      have hmom_n : TauCeti.HasFiniteMoment 2 (ηs n) := by simpa using (hprops n).2.1
      have hint_snd : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          p.2) (ηs n) :=
        (MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (p := 2) (q := 1)
          hmom_n (by norm_num) (by simp only [ENNReal.toReal_ofNat]; norm_num)).mono'
          continuous_snd.aestronglyMeasurable
          (Filter.Eventually.of_forall fun p ↦ by simpa using norm_snd_le p)
      exact ((projI i).integral_comp_comm hint_snd).symm
    have hcomm_η : ∀ i : Fin d, (∫ p, p.2 ∂η) i = ∫ p, p.2 i ∂η := fun i ↦ by
      have hint_snd : Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          p.2) η :=
        (MeasureTheory.integrable_norm_rpow_of_hasFiniteMoment (p := 2) (q := 1)
          hη (by norm_num) (by simp only [ENNReal.toReal_ofNat]; norm_num)).mono'
          continuous_snd.aestronglyMeasurable
          (Filter.Eventually.of_forall fun p ↦ by simpa using norm_snd_le p)
      exact ((projI i).integral_comp_comm hint_snd).symm
    have h_pi : Tendsto (fun n (i : Fin d) ↦ (∫ p, p.2 ∂(ηs n)) i) atTop
        (𝓝 fun i ↦ (∫ p, p.2 ∂η) i) :=
      tendsto_pi_nhds.mpr fun i ↦ by
        simpa only [hcomm_n _ i, hcomm_η i] using hlim_coord i
    exact ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toContinuousLinearEquiv.continuous.tendsto
      _).comp h_pi
  have hlim_lhs : Tendsto (fun n ↦ (1 / 2 : ℝ) * pseudoSq S (∫ p, p.2 ∂(ηs n))) atTop
      (𝓝 ((1 / 2 : ℝ) * pseudoSq S (∫ p, p.2 ∂η))) :=
    ((continuous_const.mul (continuous_pseudoSq S)).tendsto _).comp hlim_mean
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_f (Filter.Eventually.of_forall h_all_n)

end FirstOrderOptimality

end Papers.arxiv_2209_04664
