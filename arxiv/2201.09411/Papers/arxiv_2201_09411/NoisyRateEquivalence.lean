module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Zhang, Chuchu Chen, "Stochastic
   asymptotical regularization for linear inverse problems", arXiv:2201.09411 (v1),
   https://arxiv.org/abs/2201.09411, DOI: https://doi.org/10.1088/1361-6420/aca70f. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_09411.BestWorstError
public import Papers.arxiv_2201_09411.GaussianWienerSeries
public import Papers.arxiv_2201_09411.GreenBenchmark
public import Papers.arxiv_2201_09411.GreenOperator
public import Papers.arxiv_2201_09411.HilbertSarFlow
public import Papers.arxiv_2201_09411.IndexFunctions
public import Papers.arxiv_2201_09411.SingularShowalter
public import Papers.arxiv_2201_09411.StochasticFlow

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2201_09411.ModalSarFlow

/-!
# Section 2.5 Equivalence Between Noisy Best Worst-Case Rates and Noise-Free Rates

Formalizes Theorem 5 (Eqs. (64)–(67), lines 756–825) of Ye Zhang and Chuchu Chen,
*Stochastic asymptotical regularization for linear inverse problems* (`arXiv:2201.09411v1`,
`ChenZhang.tex`), under standard Lean axioms:

1. **Transformed rate functions (Eq. (64), line 763)**: defines
   `phiTilde φ t = √(t⁻¹ * φ t⁻¹)` and `psiRate φ δ = δ² * sInf {t > 0 | phiTilde φ t ≤ δ}`,
   proving continuity, strict antitonicity, boundary limits, unique inversion, order reflection,
   and `IsGSubhomogeneous` scaling without requiring an inverse of `g`.
2. **Literal Theorem 5 disproof (`not_literal_equivalentNoisyRate`)**: on `(greenOp, greenCovOp)`
   with `x₀ = x† = greenBenchX`, `y = greenBenchY`, `f = 1`, and `φ = holderIndex 1`, the noisy
   best worst-case MSE vanishes identically while the noise-free MSE stays bounded below by a
   positive constant as `t → ∞`, refuting `(a) ↔ (b)` without the spectral-gap and noise-free
   antitonicity conditions.
3. **Repaired Theorem 5 (`bestWorstMSE_le_psiRate_of_mse_le`, `mse_le_of_bestWorstMSE_le_psiRate`,
   `iff_bestWorstMSE_le_psiRate_mse_le`)**: proves the equivalence between noisy `O(psiRate φ δ)`
   and noise-free `O(φ t⁻¹)` convergence rates under `IsGSubhomogeneous g φ`, spectral-gap
   containment, and noise-free MSE antitonicity.
4. **Non-degenerate Green's-operator witness (`nonvacuity_bestWorst_greenOp`)**: instantiates all
   hypotheses of Lemma 3 and Theorem 5 jointly on `(greenOp, greenCovOp)` with strictly positive
   exponentially decaying `f(s) = ε * exp(-2 λ₀² s)`, `x₀ = greenSineLp 0`, `x† = 0`, `y = 0`.
-/

public section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2201_09411

/-! ### 1. Transformed Index Functions `phiTilde` and `psiRate` -/

section TransformedRates

/-- Auxiliary transformed rate `φ̃(t) = √(t⁻¹ * φ(t⁻¹))` for `t > 0`
(Eq. (64), line 763, matching `φ(1/t)`). -/
noncomputable def phiTilde (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (t⁻¹ * φ t⁻¹)

theorem phiTilde_def (φ : ℝ → ℝ) :
    phiTilde φ = fun t ↦ Real.sqrt (t⁻¹ * φ t⁻¹) := by
  rfl

@[simp]
theorem phiTilde_apply (φ : ℝ → ℝ) (t : ℝ) :
    phiTilde φ t = Real.sqrt (t⁻¹ * φ t⁻¹) := by
  rfl

/-- Noisy convergence rate function `ψ(δ) = δ² * φ̃⁻¹(δ)` realized via
`δ² * sInf {t > 0 | phiTilde φ t ≤ δ}` (Eq. (64), line 763). -/
noncomputable def psiRate (φ : ℝ → ℝ) (δ : ℝ) : ℝ :=
  δ ^ 2 * sInf {t : ℝ | 0 < t ∧ phiTilde φ t ≤ δ}

theorem psiRate_def (φ : ℝ → ℝ) :
    psiRate φ = fun δ ↦ δ ^ 2 * sInf {t : ℝ | 0 < t ∧ phiTilde φ t ≤ δ} := by
  rfl

@[simp]
theorem psiRate_apply (φ : ℝ → ℝ) (δ : ℝ) :
    psiRate φ δ = δ ^ 2 * sInf {t : ℝ | 0 < t ∧ phiTilde φ t ≤ δ} := by
  rfl

theorem phiTilde_pos {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {t : ℝ} (ht : 0 < t) :
    0 < phiTilde φ t := by
  rw [phiTilde_apply]
  exact Real.sqrt_pos.mpr (mul_pos (inv_pos.mpr ht) (hφ.pos (inv_pos.mpr ht)))

theorem continuousOn_phiTilde {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    ContinuousOn (phiTilde φ) (Set.Ioi 0) := by
  have hinv_cont : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Ioi 0) :=
    continuousOn_inv₀.mono fun _ hx ↦ hx.ne'
  have hmaps : MapsTo (fun t : ℝ ↦ t⁻¹) (Set.Ioi 0) (Set.Ioi 0) :=
    fun _ hx ↦ inv_pos.mpr hx
  have hcomp : ContinuousOn (fun t : ℝ ↦ φ t⁻¹) (Set.Ioi 0) :=
    hφ.continuousOn.comp hinv_cont hmaps
  exact (hinv_cont.mul hcomp).sqrt

theorem strictAntiOn_phiTilde {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    StrictAntiOn (phiTilde φ) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ h12
  have hinv1 : 0 < t₁⁻¹ := inv_pos.mpr ht₁
  have hinv2 : 0 < t₂⁻¹ := inv_pos.mpr ht₂
  have hinv_lt : t₂⁻¹ < t₁⁻¹ := inv_lt_inv₀ ht₂ ht₁ |>.mpr h12
  have hphi_lt : φ t₂⁻¹ < φ t₁⁻¹ := hφ.strictMonoOn hinv2 hinv1 hinv_lt
  have hprod_lt : t₂⁻¹ * φ t₂⁻¹ < t₁⁻¹ * φ t₁⁻¹ :=
    mul_lt_mul' hinv_lt.le hphi_lt (hφ.nonneg hinv2) hinv1
  rw [phiTilde_apply, phiTilde_apply]
  exact Real.sqrt_lt_sqrt (mul_nonneg hinv2.le (hφ.nonneg hinv2)) hprod_lt

theorem tendsto_phiTilde_atTop {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    Tendsto (phiTilde φ) atTop (𝓝 0) := by
  have hprod : Tendsto (fun t : ℝ ↦ t⁻¹ * φ t⁻¹) atTop (𝓝 (0 * 0)) :=
    tendsto_inv_atTop_zero.mul hφ.tendsto_inv_atTop
  rw [mul_zero] at hprod
  have hsqrt : Tendsto (fun t : ℝ ↦ Real.sqrt (t⁻¹ * φ t⁻¹)) atTop (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.continuousAt.tendsto).comp hprod
  simpa only [phiTilde_def, Real.sqrt_zero] using hsqrt

theorem tendsto_phiTilde_nhdsGT_zero {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) :
    Tendsto (phiTilde φ) (𝓝[>] 0) atTop := by
  have hlow : Tendsto (fun t : ℝ ↦ t⁻¹ * φ 1) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.atTop_mul_const (hφ.pos zero_lt_one)
  have hprod : Tendsto (fun t : ℝ ↦ t⁻¹ * φ t⁻¹) (𝓝[>] 0) atTop := by
    refine Filter.tendsto_atTop_mono' (𝓝[>] 0) ?_ hlow
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] 0 :=
      mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, zero_lt_one, fun _ hx ↦ ⟨hx.2, hx.1⟩⟩
    filter_upwards [hmem] with t ht
    have h1_le : (1 : ℝ) ≤ t⁻¹ := (one_le_inv₀ ht.1).mpr ht.2.le
    exact mul_le_mul_of_nonneg_left (hφ.monotoneOn zero_lt_one (inv_pos.mpr ht.1) h1_le)
      (inv_pos.mpr ht.1).le
  exact Real.tendsto_sqrt_atTop.comp hprod

theorem existsUnique_phiTilde_eq {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {δ : ℝ} (hδ : 0 < δ) :
    ∃! t : ℝ, 0 < t ∧ phiTilde φ t = δ := by
  have hlarge : ∃ a : ℝ, 0 < a ∧ δ < phiTilde φ a := by
    have hev := (tendsto_phiTilde_nhdsGT_zero hφ).eventually (eventually_gt_atTop δ)
    exact ((eventually_mem_nhdsWithin.and hev).exists).elim fun a ha ↦ ⟨a, ha.1, ha.2⟩
  obtain ⟨a, ha_pos, ha_gt⟩ := hlarge
  have hsmall : ∃ b : ℝ, a < b ∧ phiTilde φ b < δ := by
    have hev := (eventually_gt_atTop a).and
      ((tendsto_phiTilde_atTop hφ).eventually (Iio_mem_nhds hδ))
    exact hev.exists
  obtain ⟨b, hab, hb_lt⟩ := hsmall
  have hcont : ContinuousOn (phiTilde φ) (Set.Icc a b) :=
    (continuousOn_phiTilde hφ).mono fun _ hx ↦ ha_pos.trans_le hx.1
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc' hab.le hcont ⟨hb_lt.le, ha_gt.le⟩
  refine ⟨t, ⟨ha_pos.trans_le ht_mem.1, ht_eq⟩, fun t' ⟨ht'_pos, ht'_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · exact absurd (ht'_eq ▸ ht_eq ▸ strictAntiOn_phiTilde hφ ht'_pos (ha_pos.trans_le ht_mem.1) hlt)
      (lt_irrefl _)
  · rfl
  · exact absurd (ht_eq ▸ ht'_eq ▸ strictAntiOn_phiTilde hφ (ha_pos.trans_le ht_mem.1) ht'_pos hgt)
      (lt_irrefl _)

theorem psiRate_div_sq_eq {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {δ t₀ : ℝ} (hδ : 0 < δ)
    (ht₀ : 0 < t₀) (hroot : phiTilde φ t₀ = δ) :
    psiRate φ δ / δ ^ 2 = t₀ := by
  rw [psiRate_apply, mul_div_cancel_left₀ _ (pow_ne_zero 2 hδ.ne')]
  refine le_antisymm ?_ ?_
  · exact csInf_le ⟨0, fun _ ht ↦ ht.1.le⟩ ⟨ht₀, hroot.le⟩
  · refine le_csInf ⟨t₀, ht₀, hroot.le⟩ fun t ht ↦ ?_
    by_contra hlt
    have ht_lt : t < t₀ := lt_of_not_ge hlt
    have hgt := strictAntiOn_phiTilde hφ ht.1 ht₀ ht_lt
    linarith [ht.2, hroot]

theorem psiRate_div_sq_pos {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {δ : ℝ} (hδ : 0 < δ) :
    0 < psiRate φ δ / δ ^ 2 := by
  obtain ⟨t₀, ⟨ht₀, hroot⟩, _⟩ := existsUnique_phiTilde_eq hφ hδ
  rw [psiRate_div_sq_eq hφ hδ ht₀ hroot]
  exact ht₀

theorem psiRate_pos {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {δ : ℝ} (hδ : 0 < δ) :
    0 < psiRate φ δ := by
  have h1 := psiRate_div_sq_pos hφ hδ
  rw [lt_div_iff₀ (sq_pos_of_pos hδ), zero_mul] at h1
  exact h1

theorem phiTilde_psiRate_div_sq {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {δ : ℝ} (hδ : 0 < δ) :
    phiTilde φ (psiRate φ δ / δ ^ 2) = δ := by
  obtain ⟨t₀, ⟨ht₀, hroot⟩, _⟩ := existsUnique_phiTilde_eq hφ hδ
  rw [psiRate_div_sq_eq hφ hδ ht₀ hroot, hroot]

theorem le_psiRate_div_sq_iff {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {δ t : ℝ} (hδ : 0 < δ)
    (ht : 0 < t) :
    psiRate φ δ / δ ^ 2 ≤ t ↔ phiTilde φ t ≤ δ := by
  have hs_pos : 0 < psiRate φ δ / δ ^ 2 := psiRate_div_sq_pos hφ hδ
  have hroot : phiTilde φ (psiRate φ δ / δ ^ 2) = δ := phiTilde_psiRate_div_sq hφ hδ
  have hiff := ((strictAntiOn_phiTilde hφ).le_iff_ge ht hs_pos).symm
  rwa [hroot] at hiff

theorem psiRate_div_sq_le_iff {φ : ℝ → ℝ} (hφ : IsIndexFunction φ) {δ t : ℝ} (hδ : 0 < δ)
    (ht : 0 < t) :
    t ≤ psiRate φ δ / δ ^ 2 ↔ δ ≤ phiTilde φ t := by
  have hs_pos : 0 < psiRate φ δ / δ ^ 2 := psiRate_div_sq_pos hφ hδ
  have hroot : phiTilde φ (psiRate φ δ / δ ^ 2) = δ := phiTilde_psiRate_div_sq hφ hδ
  have hiff := ((strictAntiOn_phiTilde hφ).le_iff_ge hs_pos ht).symm
  rwa [hroot] at hiff

/-- Scaling of `psiRate` under `IsGSubhomogeneous g φ`: setting `γ = max 1 (g 1 / α²)`,
`psiRate φ (α * δ) ≤ (α² * γ) * psiRate φ δ` without requiring an inverse of `g`. -/
theorem psiRate_scaling_of_isGSubhomogeneous {g φ : ℝ → ℝ} (hsub : IsGSubhomogeneous g φ)
    {α : ℝ} (hα : 0 < α) {δ : ℝ} (hδ : 0 < δ) :
    psiRate φ (α * δ) ≤ (α ^ 2 * max 1 (g 1 / α ^ 2)) * psiRate φ δ := by
  set γ : ℝ := max 1 (g 1 / α ^ 2)
  have h1γ : 1 ≤ γ := le_max_left _ _
  have hγ_pos : 0 < γ := zero_lt_one.trans_le h1γ
  have hg1_pos : 0 < g 1 := hsub.g_pos zero_lt_one
  have hγ_inv_pos : 0 < γ⁻¹ := inv_pos.mpr hγ_pos
  have hg_inv_le : g γ⁻¹ ≤ g 1 :=
    hsub.monotoneOn_g hγ_inv_pos zero_lt_one (inv_le_one_of_one_le₀ h1γ)
  have hγ_inv_mul : γ⁻¹ * g γ⁻¹ ≤ α ^ 2 := by
    have hg1_le : g 1 ≤ γ * α ^ 2 := (div_le_iff₀ (sq_pos_of_pos hα)).mp (le_max_right _ _)
    calc γ⁻¹ * g γ⁻¹
        ≤ γ⁻¹ * g 1 := mul_le_mul_of_nonneg_left hg_inv_le hγ_inv_pos.le
      _ ≤ γ⁻¹ * (γ * α ^ 2) := mul_le_mul_of_nonneg_left hg1_le hγ_inv_pos.le
      _ = α ^ 2 := by rw [← mul_assoc, inv_mul_cancel₀ hγ_pos.ne', one_mul]
  let t₀ : ℝ := psiRate φ δ / δ ^ 2
  have ht₀_pos : 0 < t₀ := psiRate_div_sq_pos hsub.isIndexFunction hδ
  have hroot : phiTilde φ t₀ = δ := phiTilde_psiRate_div_sq hsub.isIndexFunction hδ
  have ht₀_sq : t₀⁻¹ * φ t₀⁻¹ = δ ^ 2 := by
    have h1 := congrArg (· ^ 2) hroot
    rw [phiTilde_apply, Real.sq_sqrt
      (mul_nonneg (inv_pos.mpr ht₀_pos).le (hsub.isIndexFunction.nonneg (inv_pos.mpr ht₀_pos)))]
      at h1
    exact h1
  have hprod_pos : 0 < γ * t₀ := mul_pos hγ_pos ht₀_pos
  have hphi_sub : φ (γ * t₀)⁻¹ ≤ g γ⁻¹ * φ t₀⁻¹ := hsub.inv_mul_le hγ_pos ht₀_pos
  have hsq_le : (γ * t₀)⁻¹ * φ (γ * t₀)⁻¹ ≤ (α * δ) ^ 2 := by
    calc (γ * t₀)⁻¹ * φ (γ * t₀)⁻¹
        ≤ (γ * t₀)⁻¹ * (g γ⁻¹ * φ t₀⁻¹) :=
          mul_le_mul_of_nonneg_left hphi_sub (inv_pos.mpr hprod_pos).le
      _ = (γ⁻¹ * t₀⁻¹) * (g γ⁻¹ * φ t₀⁻¹) := by rw [mul_inv]
      _ = (γ⁻¹ * g γ⁻¹) * (t₀⁻¹ * φ t₀⁻¹) := by ring
      _ ≤ α ^ 2 * δ ^ 2 := by
          rw [ht₀_sq]
          exact mul_le_mul_of_nonneg_right hγ_inv_mul (sq_nonneg δ)
      _ = (α * δ) ^ 2 := by ring
  have hphi_le : phiTilde φ (γ * t₀) ≤ α * δ := by
    rw [phiTilde_apply, ← Real.sqrt_sq (mul_pos hα hδ).le]
    exact Real.sqrt_le_sqrt hsq_le
  have hdiv_le : psiRate φ (α * δ) / (α * δ) ^ 2 ≤ γ * t₀ :=
    (le_psiRate_div_sq_iff hsub.isIndexFunction (mul_pos hα hδ) hprod_pos).mpr hphi_le
  have hmul_le := mul_le_mul_of_nonneg_left hdiv_le (sq_nonneg (α * δ))
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 (mul_pos hα hδ).ne')] at hmul_le
  refine hmul_le.trans_eq ?_
  dsimp only [t₀]
  field_simp [hδ.ne']

end TransformedRates

/-! ### 2. Literal Disproof and Repaired Theorem 5 -/

section EquivalentNoisyRateSection

private lemma bestWorstMSE_greenBench_const_one_eq_zero (δ : ℝ) (hδ : 0 ≤ δ) :
    let β : ℕ → ℝ≥0 → (ℕ → ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun j t ω ↦ gluedWienerProcess t (ω j)
    let P : Measure (ℕ → ℕ → C(unitInterval, ℝ)) :=
      Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let hβ : IsIndepBrownianFamily β P := isIndepBrownianFamily_infinitePi_gluedWienerProcess
    bestWorstMSE greenOp greenBenchX greenBenchX greenBenchY hβ
      greenKerPerpBasis greenSingularVal greenCovEigenval (fun _ ↦ 1) δ = 0 := by
  intro β P hβ
  let f : ℝ → ℝ := fun _ ↦ 1
  have hf_bdd : IsBoundedAuxFun f := isBoundedAuxFun_const 1
  let Q : ℝ := ∑' j : ℕ, greenCovEigenval j
  have hQ_nn : 0 ≤ Q := tsum_nonneg greenCovEigenval_nonneg
  refine le_antisymm ?_ (bestWorstMSE_nonneg _ _ _ _ _ _ _ _ _ _)
  refine bestWorstMSE_le_of_forall_inf greenOp greenBenchX greenBenchX greenBenchY hβ
    greenKerPerpBasis greenSingularVal greenCovEigenval f hδ fun y' hy' ↦ ?_
  have hbdd : BddBelow ((fun t : ℝ≥0 ↦
      ∫ ω, ‖(sarMildSolutionL2 greenOp greenBenchX y' hβ
        greenKerPerpBasis greenSingularVal greenCovEigenval f t) ω - greenBenchX‖ ^ 2 ∂P) ''
        Set.Ioi (0 : ℝ≥0)) :=
    ⟨0, by rintro _ ⟨_, _, rfl⟩; exact integral_nonneg fun _ ↦ sq_nonneg _⟩
  let C : ℝ := vainikkoConst ^ 2 * δ ^ 2 + Q
  have hC_pos : 0 < C + 1 := by positivity
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let tε : ℝ≥0 := ⟨ε / (C + 1), div_nonneg hε.le hC_pos.le⟩
  have htε_pos : 0 < tε := div_pos hε hC_pos
  refine (csInf_le hbdd ⟨tε, htε_pos, rfl⟩).trans ?_
  dsimp only
  rw [bias_variance_decomposition_sarMildSolutionL2 greenOp greenBenchX greenBenchX y'
    hβ greenKerPerpBasis greenSingularVal_pos greenCovEigenval_nonneg
    summableInvGramTrace_greenCovEigenval hf_bdd tε,
    integral_norm_sarNoiseL2_sq hβ greenKerPerpBasis greenSingularVal_pos greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval hf_bdd tε]
  have hmean_eq : showalterMean greenOp greenBenchX greenBenchY tε = greenBenchX := by
    rw [← sub_eq_zero,
      showalterMean_exact_sub greenOp greenBenchX greenBenchX greenOp_greenBenchX tε,
      sub_self, map_zero]
  have hbias_le : ‖showalterMean greenOp greenBenchX y' tε - greenBenchX‖ ^ 2 ≤
      vainikkoConst ^ 2 * (tε : ℝ) * δ ^ 2 := by
    have h1 := norm_showalterMean_sub_showalterMean_sq_le isSingularBasis_greenOp
      greenBenchX y' greenBenchY tε.coe_nonneg
    rw [hmean_eq] at h1
    have hnorm : ‖y' - greenBenchY‖ ^ 2 ≤ δ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _)
        (dist_eq_norm y' greenBenchY ▸ Metric.mem_closedBall.mp hy') 2
    exact h1.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
  have hvar_le : (∑' j : ℕ, modalSarVariance (greenSingularVal j) (greenCovEigenval j) f tε) ≤
      Q * (tε : ℝ) := by
    have hsum_var := summable_modalSarVariance greenSingularVal_pos greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval hf_bdd tε
    have hsum_rhs := summable_greenCovEigenval.mul_right (tε : ℝ)
    rw [← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun j ↦ ?_) hsum_var hsum_rhs
    rw [modalSarVariance_def]
    have hint_j : IntervalIntegrable (fun s : ℝ ↦
        greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((tε : ℝ) - s)) *
          (f s) ^ 2) volume 0 (tε : ℝ) :=
      (by fun_prop : Continuous _).intervalIntegrable 0 (tε : ℝ)
    have h1 : (∫ s in (0 : ℝ)..(tε : ℝ),
        greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((tε : ℝ) - s)) *
          (f s) ^ 2) ≤
        ∫ _ in (0 : ℝ)..(tε : ℝ), greenCovEigenval j := by
      refine intervalIntegral.integral_mono_on tε.coe_nonneg hint_j intervalIntegrable_const
        fun s hs ↦ ?_
      have hexp1 : Real.exp (-2 * (greenSingularVal j) ^ 2 * ((tε : ℝ) - s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have h1 : 0 ≤ 2 * (greenSingularVal j) ^ 2 * ((tε : ℝ) - s) :=
            mul_nonneg (by positivity) (sub_nonneg.mpr hs.2)
          linarith)
      simp only [f, one_pow, mul_one]
      exact mul_le_of_le_one_right (greenCovEigenval_nonneg j) hexp1
    refine h1.trans_eq ?_
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  calc ‖showalterMean greenOp greenBenchX y' tε - greenBenchX‖ ^ 2 +
        ∑' j : ℕ, modalSarVariance (greenSingularVal j) (greenCovEigenval j) f tε
      ≤ vainikkoConst ^ 2 * (tε : ℝ) * δ ^ 2 + Q * (tε : ℝ) := add_le_add hbias_le hvar_le
    _ = C * (tε : ℝ) := by dsimp [C]; ring
    _ ≤ (C + 1) * (tε : ℝ) := by nlinarith [tε.coe_nonneg]
    _ = ε := by change (C + 1) * (ε / (C + 1)) = ε; field_simp [hC_pos.ne']

/-- **Literal Theorem 5 disproof (Eqs. (65)–(66), lines 760–777)**:
on `(greenOp, greenCovOp)` with `x₀ = x† = greenBenchX`, `y = greenBenchY`, `f = 1`, and
`φ = holderIndex 1`, condition `(a)` holds identically (`bestWorstMSE = 0 ≤ 1 * psiRate φ δ`)
while `(b)` (`∃ c̃ > 0, ∀ t > 0, MSE(t; y) ≤ c̃ * φ(t⁻¹)`) fails, refuting `(a) → (b)` without
spectral-gap and noise-free antitonicity hypotheses. -/
theorem not_literal_equivalentNoisyRate :
    let β : ℕ → ℝ≥0 → (ℕ → ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun j t ω ↦ gluedWienerProcess t (ω j)
    let P : Measure (ℕ → ℕ → C(unitInterval, ℝ)) :=
      Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let hβ : IsIndepBrownianFamily β P := isIndepBrownianFamily_infinitePi_gluedWienerProcess
    let f : ℝ → ℝ := fun _ ↦ 1
    let φ : ℝ → ℝ := holderIndex 1
    let mse : ℝ≥0 → ℝ := fun t ↦
      ∫ ω, ‖(sarMildSolutionL2 greenOp greenBenchX greenBenchY hβ
        greenKerPerpBasis greenSingularVal greenCovEigenval f t) ω - greenBenchX‖ ^ 2 ∂P
    IsGSubhomogeneous φ φ ∧ IsBoundedAuxFun f ∧ greenOp greenBenchX = greenBenchY ∧
      (∃ c > 0, ∀ δ > 0,
        bestWorstMSE greenOp greenBenchX greenBenchX greenBenchY hβ
          greenKerPerpBasis greenSingularVal greenCovEigenval f δ ≤ c * psiRate φ δ) ∧
      ¬ (∃ c_tilde > 0, ∀ t : ℝ≥0, 0 < t → mse t ≤ c_tilde * φ (t : ℝ)⁻¹) := by
  intro β P hβ f φ mse
  have hsub : IsGSubhomogeneous φ φ := isGSubhomogeneous_holderIndex zero_lt_one
  have hf_bdd : IsBoundedAuxFun f := isBoundedAuxFun_const 1
  refine ⟨hsub, hf_bdd, greenOp_greenBenchX, ⟨1, zero_lt_one, fun δ hδ ↦ ?_⟩, ?_⟩
  · rw [bestWorstMSE_greenBench_const_one_eq_zero δ hδ.le, one_mul]
    exact (psiRate_pos hsub.isIndexFunction hδ).le
  · rintro ⟨c_tilde, hc_tilde, hbound⟩
    let m₀ : ℝ := greenCovEigenval 0 * Real.exp (-2 * (greenSingularVal 0) ^ 2)
    have hm₀_pos : 0 < m₀ := mul_pos (greenCovEigenval_pos 0) (Real.exp_pos _)
    let T : ℝ := max 1 (c_tilde / m₀ + 1)
    have hT1 : 1 ≤ T := le_max_left _ _
    have hT_pos : 0 < T := zero_lt_one.trans_le hT1
    let t : ℝ≥0 := ⟨T, hT_pos.le⟩
    have ht_pos : 0 < t := hT_pos
    have hm_le : m₀ ≤ mse t := by
      change m₀ ≤ ∫ ω, ‖(sarMildSolutionL2 greenOp greenBenchX greenBenchY hβ
        greenKerPerpBasis greenSingularVal greenCovEigenval f t) ω - greenBenchX‖ ^ 2 ∂P
      rw [bias_variance_decomposition_sarMildSolutionL2 greenOp greenBenchX greenBenchX greenBenchY
        hβ greenKerPerpBasis greenSingularVal_pos greenCovEigenval_nonneg
        summableInvGramTrace_greenCovEigenval hf_bdd t,
        showalterMean_exact_sub greenOp greenBenchX greenBenchX greenOp_greenBenchX t,
        sub_self, map_zero, norm_zero, zero_pow two_ne_zero, zero_add,
        integral_norm_sarNoiseL2_sq hβ greenKerPerpBasis greenSingularVal_pos
          greenCovEigenval_nonneg summableInvGramTrace_greenCovEigenval hf_bdd t]
      have hsum := summable_modalSarVariance greenSingularVal_pos greenCovEigenval_nonneg
        summableInvGramTrace_greenCovEigenval hf_bdd t
      have hmode0 :=
        hsum.le_tsum 0 fun j _ ↦ modalSarVariance_nonneg (greenCovEigenval_nonneg j) _ f t
      refine le_trans ?_ hmode0
      rw [modalSarVariance_def]
      have hint_all : IntervalIntegrable (fun s : ℝ ↦
          greenCovEigenval 0 * Real.exp (-2 * (greenSingularVal 0) ^ 2 * ((t : ℝ) - s)) *
            (f s) ^ 2) volume 0 (t : ℝ) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 (t : ℝ)
      have ht_ge1 : (1 : ℝ) ≤ (t : ℝ) := hT1
      have hsub_int : (∫ s in ((t : ℝ) - 1)..(t : ℝ),
          greenCovEigenval 0 * Real.exp (-2 * (greenSingularVal 0) ^ 2 * ((t : ℝ) - s)) *
            (f s) ^ 2) ≤
          ∫ s in (0 : ℝ)..(t : ℝ),
            greenCovEigenval 0 * Real.exp (-2 * (greenSingularVal 0) ^ 2 * ((t : ℝ) - s)) *
              (f s) ^ 2 := by
        refine intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl ?_
          hint_all
        filter_upwards with s
        exact mul_nonneg (mul_nonneg (greenCovEigenval_nonneg 0) (Real.exp_pos _).le) (sq_nonneg _)
      have hconst : ∫ _ in ((t : ℝ) - 1)..(t : ℝ), m₀ = m₀ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      have hlow_const : m₀ ≤ ∫ s in ((t : ℝ) - 1)..(t : ℝ),
          greenCovEigenval 0 * Real.exp (-2 * (greenSingularVal 0) ^ 2 * ((t : ℝ) - s)) *
            (f s) ^ 2 := by
        rw [← hconst]
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hint_all.mono_set (Set.uIcc_subset_uIcc_right
            (by rw [Set.uIcc_of_le t.coe_nonneg]; exact ⟨by linarith, by linarith⟩)))
          fun s hs ↦ ?_
        have hexp : Real.exp (-2 * (greenSingularVal 0) ^ 2) ≤
            Real.exp (-2 * (greenSingularVal 0) ^ 2 * ((t : ℝ) - s)) := by
          apply Real.exp_le_exp.mpr
          have hts : (t : ℝ) - s ≤ 1 := by linarith [hs.1]
          nlinarith [sq_nonneg (greenSingularVal 0)]
        simp only [f, one_pow, mul_one]
        exact mul_le_mul_of_nonneg_left hexp (greenCovEigenval_nonneg 0)
      exact hlow_const.trans hsub_int
    have hphi_eq : φ (t : ℝ)⁻¹ = T⁻¹ := by
      have ht_coe : (t : ℝ) = T := rfl
      dsimp only [φ]
      rw [ht_coe, holderIndex_of_pos 1 (inv_pos.mpr hT_pos), Real.rpow_one]
    have hlt_m₀ : c_tilde * φ (t : ℝ)⁻¹ < m₀ := by
      rw [hphi_eq, ← div_eq_mul_inv, div_lt_iff₀ hT_pos]
      have hT_ge : c_tilde / m₀ + 1 ≤ T := le_max_right _ _
      have h1 : c_tilde + m₀ = m₀ * (c_tilde / m₀ + 1) := by field_simp [hm₀_pos.ne']
      nlinarith
    exact absurd (hm_le.trans (hbound t ht_pos)) (not_le_of_gt hlt_m₀)

section RepairedTheoremFive

variable {Ω X Y : Type*} [MeasurableSpace Ω] {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Repaired Theorem 5 `(b) → (a)` (Eqs. (65)–(66), lines 796–808)**:
holds unconditionally under `IsGSubhomogeneous g φ` (without spectral-gap or noise-free
antitonicity assumptions). -/
theorem bestWorstMSE_le_psiRate_of_mse_le {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) (x₀ x_dag : X) (y : Y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {g φ : ℝ → ℝ} (hsub : IsGSubhomogeneous g φ)
    {c_tilde : ℝ} (hc_tilde : 0 < c_tilde)
    (hmse : ∀ t : ℝ≥0, 0 < t →
      ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P ≤
        c_tilde * φ (t : ℝ)⁻¹) :
    ∃ c > 0, ∀ δ > 0, bestWorstMSE A x₀ x_dag y hβ u lam q f δ ≤ c * psiRate φ δ := by
  let α : ℝ := (Real.sqrt c_tilde)⁻¹
  have hsqrt_pos : 0 < Real.sqrt c_tilde := Real.sqrt_pos.mpr hc_tilde
  have hα_pos : 0 < α := inv_pos.mpr hsqrt_pos
  let γ : ℝ := max 1 (g 1 / α ^ 2)
  let c : ℝ := 2 * (1 + vainikkoConst ^ 2) * γ
  have hγ_pos : 0 < γ := zero_lt_one.trans_le (le_max_left _ _)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun δ hδ ↦ ?_⟩
  let δ' : ℝ := α * δ
  have hδ'_pos : 0 < δ' := mul_pos hα_pos hδ
  let t₀_real : ℝ := psiRate φ δ' / δ' ^ 2
  have ht₀_pos : 0 < t₀_real := psiRate_div_sq_pos hsub.isIndexFunction hδ'_pos
  let t₀ : ℝ≥0 := ⟨t₀_real, ht₀_pos.le⟩
  have ht₀_nn_pos : 0 < t₀ := ht₀_pos
  have hroot : phiTilde φ t₀_real = δ' := phiTilde_psiRate_div_sq hsub.isIndexFunction hδ'_pos
  have hsq : t₀_real⁻¹ * φ t₀_real⁻¹ = δ' ^ 2 := by
    have h1 := congrArg (· ^ 2) hroot
    rw [phiTilde_apply, Real.sq_sqrt
      (mul_nonneg (inv_pos.mpr ht₀_pos).le (hsub.isIndexFunction.nonneg (inv_pos.mpr ht₀_pos)))]
      at h1
    exact h1
  have hmse_t₀ : c_tilde * φ (t₀ : ℝ)⁻¹ = δ ^ 2 * (t₀ : ℝ) := by
    change c_tilde * φ t₀_real⁻¹ = δ ^ 2 * t₀_real
    have hα_sq : α ^ 2 = c_tilde⁻¹ := by
      dsimp only [α]
      rw [inv_pow, Real.sq_sqrt hc_tilde.le]
    have h1 : φ t₀_real⁻¹ = δ' ^ 2 * t₀_real := by
      calc φ t₀_real⁻¹ = t₀_real * (t₀_real⁻¹ * φ t₀_real⁻¹) := by field_simp [ht₀_pos.ne']
        _ = t₀_real * δ' ^ 2 := by rw [hsq]
        _ = δ' ^ 2 * t₀_real := by ring
    rw [h1, show δ' ^ 2 = c_tilde⁻¹ * δ ^ 2 by dsimp only [δ']; rw [mul_pow, hα_sq]]
    field_simp [hc_tilde.ne']
  have hbw_le : bestWorstMSE A x₀ x_dag y hβ u lam q f δ ≤
      2 * (1 + vainikkoConst ^ 2) * δ ^ 2 * (t₀ : ℝ) := by
    refine bestWorstMSE_le_of_forall A x₀ x_dag y hβ u lam q f hδ.le ht₀_nn_pos fun y' hy' ↦ ?_
    have hpert := integral_norm_sarMildSolutionL2_perturbation_sq_le hA hq htr x₀ x_dag hy' hβ hf t₀
    have hle := hmse t₀ ht₀_nn_pos
    rw [hmse_t₀] at hle
    linarith
  have hscale := psiRate_scaling_of_isGSubhomogeneous hsub hα_pos hδ
  have hδ'_sq : δ ^ 2 * (t₀ : ℝ) = c_tilde * psiRate φ (α * δ) := by
    change δ ^ 2 * (psiRate φ (α * δ) / (α * δ) ^ 2) = c_tilde * psiRate φ (α * δ)
    have hα_sq : α ^ 2 = c_tilde⁻¹ := by
      dsimp only [α]
      rw [inv_pow, Real.sq_sqrt hc_tilde.le]
    rw [mul_pow, hα_sq]
    field_simp [hc_tilde.ne', hδ.ne']
  have hc_tilde_scale : c_tilde * psiRate φ (α * δ) ≤ γ * psiRate φ δ := by
    have h1 := mul_le_mul_of_nonneg_left hscale hc_tilde.le
    have hα_sq : α ^ 2 = c_tilde⁻¹ := by
      dsimp only [α]
      rw [inv_pow, Real.sq_sqrt hc_tilde.le]
    refine h1.trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, hα_sq, mul_inv_cancel₀ hc_tilde.ne', one_mul]
    dsimp only [γ]
    rw [hα_sq]
  calc bestWorstMSE A x₀ x_dag y hβ u lam q f δ
      ≤ 2 * (1 + vainikkoConst ^ 2) * (δ ^ 2 * (t₀ : ℝ)) := by linarith
    _ = 2 * (1 + vainikkoConst ^ 2) * (c_tilde * psiRate φ (α * δ)) := by rw [hδ'_sq]
    _ ≤ 2 * (1 + vainikkoConst ^ 2) * (γ * psiRate φ δ) :=
        mul_le_mul_of_nonneg_left hc_tilde_scale (by positivity)
    _ = c * psiRate φ δ := by dsimp only [c]; ring

/-- Explicit-constant form of **Repaired Theorem 5 `(a) → (b)` (Eqs. (65)–(66),
lines 810–824)**: under spectral-gap containment `κ_A ≥ 1` and noise-free MSE antitonicity,
`bestWorstMSE ... δ ≤ c * psiRate φ δ` for all `δ > 0` yields
`MSE(t; y) ≤ (c / C₈) * g (c / C₈) * φ (t⁻¹)` for all `t > 0`, where
`C₈ = min (exp (-2)) ((1 - exp (-1 / κ_A)) ^ 2)`. -/
theorem mse_le_mul_of_bestWorstMSE_le_psiRate {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X}
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {g φ : ℝ → ℝ} (hsub : IsGSubhomogeneous g φ)
    {κ_A : ℝ} (hκ : 1 ≤ κ_A)
    (hgap : ∀ s ∈ Set.Ioc 0 (‖A‖ ^ 2), ∃ j : ℕ, s / κ_A ≤ (lam j) ^ 2 ∧ (lam j) ^ 2 ≤ s)
    (hanti : AntitoneOn (fun t : ℝ≥0 ↦
      ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P) (Set.Ioi (0 : ℝ≥0)))
    {c : ℝ} (hc : 0 < c)
    (hbw : ∀ δ > 0, bestWorstMSE A x₀ x_dag y hβ u lam q f δ ≤ c * psiRate φ δ)
    {t : ℝ≥0} (ht : 0 < t) :
    let C₈ : ℝ := min (Real.exp (-2)) ((1 - Real.exp (-1 / κ_A)) ^ 2)
    ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P ≤
      (c / C₈ * g (c / C₈)) * φ (t : ℝ)⁻¹ := by
  intro C₈
  have hκ_pos : 0 < κ_A := zero_lt_one.trans_le hκ
  have hexp_lt1 : Real.exp (-1 / κ_A) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hκ_pos)
  have hC₈_pos : 0 < C₈ :=
    lt_min (Real.exp_pos _) (sq_pos_of_pos (sub_pos.mpr hexp_lt1))
  have hc_div_pos : 0 < c / C₈ := div_pos hc hC₈_pos
  have hg_pos : 0 < g (c / C₈) := hsub.g_pos hc_div_pos
  let M : ℝ := ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P
  have hM_nn : 0 ≤ M := integral_nonneg fun _ ↦ sq_nonneg _
  rcases hM_nn.eq_or_lt with hM0 | hM_pos
  · change M ≤ (c / C₈ * g (c / C₈)) * φ (t : ℝ)⁻¹
    rw [← hM0]
    exact mul_nonneg (mul_nonneg hc_div_pos.le hg_pos.le)
      (hsub.isIndexFunction.nonneg (inv_pos.mpr ht))
  · have ht_pos : (0 : ℝ) < (t : ℝ) := ht
    let δ : ℝ := Real.sqrt ((t : ℝ)⁻¹ * M)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (mul_pos (inv_pos.mpr ht_pos) hM_pos)
    have hmse_eq : M = δ ^ 2 * (t : ℝ) := by
      dsimp only [δ]
      rw [Real.sq_sqrt (mul_nonneg (inv_pos.mpr ht_pos).le hM_pos.le)]
      field_simp [ht_pos.ne']
    have hlb := bestWorst2_lower_bound hA hq htr hx hy hβ hf hκ hgap hanti hδ_pos ht hmse_eq
    have hub := hbw δ hδ_pos
    have hcomb : C₈ * δ ^ 2 * (t : ℝ) ≤ c * psiRate φ δ := hlb.trans hub
    have hratio_le : C₈ / c * (t : ℝ) ≤ psiRate φ δ / δ ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hδ_pos)]
      have hdiv := (div_le_iff₀' hc).mpr hcomb
      refine hdiv.trans_eq' ?_
      ring
    have hscaled_pos : 0 < C₈ / c * (t : ℝ) := mul_pos (div_pos hC₈_pos hc) ht_pos
    have hphiT_ge : δ ≤ phiTilde φ (C₈ / c * (t : ℝ)) :=
      (psiRate_div_sq_le_iff hsub.isIndexFunction hδ_pos hscaled_pos).mp hratio_le
    have hsq_le : δ ^ 2 ≤ (C₈ / c * (t : ℝ))⁻¹ * φ (C₈ / c * (t : ℝ))⁻¹ := by
      have h1 := pow_le_pow_left₀ hδ_pos.le hphiT_ge 2
      rwa [phiTilde_apply, Real.sq_sqrt
        (mul_nonneg (inv_pos.mpr hscaled_pos).le
          (hsub.isIndexFunction.nonneg (inv_pos.mpr hscaled_pos)))] at h1
    have hM_le_scaled : M ≤ c / C₈ * φ (C₈ / c * (t : ℝ))⁻¹ := by
      calc M = δ ^ 2 * (t : ℝ) := hmse_eq
        _ ≤ ((C₈ / c * (t : ℝ))⁻¹ * φ (C₈ / c * (t : ℝ))⁻¹) * (t : ℝ) :=
            mul_le_mul_of_nonneg_right hsq_le ht_pos.le
        _ = c / C₈ * φ (C₈ / c * (t : ℝ))⁻¹ := by
            field_simp [hC₈_pos.ne', ht_pos.ne']
    have hsub_inv : φ (C₈ / c * (t : ℝ))⁻¹ ≤ g (c / C₈) * φ (t : ℝ)⁻¹ := by
      simpa only [inv_div] using hsub.inv_mul_le (div_pos hC₈_pos hc) ht_pos
    calc M ≤ c / C₈ * φ (C₈ / c * (t : ℝ))⁻¹ := hM_le_scaled
      _ ≤ c / C₈ * (g (c / C₈) * φ (t : ℝ)⁻¹) := mul_le_mul_of_nonneg_left hsub_inv hc_div_pos.le
      _ = (c / C₈ * g (c / C₈)) * φ (t : ℝ)⁻¹ := by ring

/-- **Repaired Theorem 5 `(a) → (b)` (Eqs. (65)–(66), lines 810–824)**:
under `x₀ - x† ∈ (ker A)ᗮ`, `A x† = y`, `IsGSubhomogeneous g φ`, spectral-gap containment, and
noise-free MSE antitonicity, `bestWorstMSE ... δ ≤ c * psiRate φ δ` implies
`∃ c̃ > 0, ∀ t > 0, MSE(t; y) ≤ c̃ * φ(t⁻¹)`. -/
theorem mse_le_of_bestWorstMSE_le_psiRate {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X}
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {g φ : ℝ → ℝ} (hsub : IsGSubhomogeneous g φ)
    {κ_A : ℝ} (hκ : 1 ≤ κ_A)
    (hgap : ∀ s ∈ Set.Ioc 0 (‖A‖ ^ 2), ∃ j : ℕ, s / κ_A ≤ (lam j) ^ 2 ∧ (lam j) ^ 2 ≤ s)
    (hanti : AntitoneOn (fun t : ℝ≥0 ↦
      ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P) (Set.Ioi (0 : ℝ≥0)))
    {c : ℝ} (hc : 0 < c)
    (hbw : ∀ δ > 0, bestWorstMSE A x₀ x_dag y hβ u lam q f δ ≤ c * psiRate φ δ) :
    ∃ c_tilde > 0, ∀ t : ℝ≥0, 0 < t →
      ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P ≤
        c_tilde * φ (t : ℝ)⁻¹ := by
  let C₈ : ℝ := min (Real.exp (-2)) ((1 - Real.exp (-1 / κ_A)) ^ 2)
  have hκ_pos : 0 < κ_A := zero_lt_one.trans_le hκ
  have hexp_lt1 : Real.exp (-1 / κ_A) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by norm_num) hκ_pos)
  have hC₈_pos : 0 < C₈ :=
    lt_min (Real.exp_pos _) (sq_pos_of_pos (sub_pos.mpr hexp_lt1))
  refine ⟨c / C₈ * g (c / C₈), mul_pos (div_pos hc hC₈_pos) (hsub.g_pos (div_pos hc hC₈_pos)),
    fun t ht ↦ mse_le_mul_of_bestWorstMSE_le_psiRate hA hq htr hx hy hβ hf hsub hκ hgap hanti hc hbw
      ht⟩

/-- **Repaired Theorem 5 (Eqs. (64)–(67), lines 760–825)**:
full equivalence between noisy best worst-case rate `O(psiRate φ δ)` and noise-free convergence
rate `O(φ(t⁻¹))` under `IsGSubhomogeneous g φ`, spectral-gap containment, and noise-free MSE
antitonicity. -/
theorem iff_bestWorstMSE_le_psiRate_mse_le {A : X →L[ℝ] Y}
    {u : HilbertBasis ℕ ℝ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ} {v : ℕ → Y} {lam q : ℕ → ℝ}
    (hA : IsSingularBasis A u v lam) (hq : ∀ j, 0 ≤ q j)
    (htr : SummableInvGramTrace lam q) {x₀ x_dag : X}
    (hx : x₀ - x_dag ∈ (LinearMap.ker (A : X →ₗ[ℝ] Y))ᗮ) {y : Y} (hy : A x_dag = y)
    (hβ : IsIndepBrownianFamily β P) {f : ℝ → ℝ} (hf : IsBoundedAuxFun f)
    {g φ : ℝ → ℝ} (hsub : IsGSubhomogeneous g φ)
    {κ_A : ℝ} (hκ : 1 ≤ κ_A)
    (hgap : ∀ s ∈ Set.Ioc 0 (‖A‖ ^ 2), ∃ j : ℕ, s / κ_A ≤ (lam j) ^ 2 ∧ (lam j) ^ 2 ≤ s)
    (hanti : AntitoneOn (fun t : ℝ≥0 ↦
      ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P) (Set.Ioi (0 : ℝ≥0))) :
    (∃ c > 0, ∀ δ > 0, bestWorstMSE A x₀ x_dag y hβ u lam q f δ ≤ c * psiRate φ δ) ↔
      (∃ c_tilde > 0, ∀ t : ℝ≥0, 0 < t →
        ∫ ω, ‖(sarMildSolutionL2 A x₀ y hβ u lam q f t) ω - x_dag‖ ^ 2 ∂P ≤
          c_tilde * φ (t : ℝ)⁻¹) :=
  ⟨fun ⟨_, hc, hbw⟩ ↦
    mse_le_of_bestWorstMSE_le_psiRate hA hq htr hx hy hβ hf hsub hκ hgap hanti hc hbw,
   fun ⟨_, hc_tilde, hmse⟩ ↦
    bestWorstMSE_le_psiRate_of_mse_le hA hq htr x₀ x_dag y hβ hf hsub hc_tilde hmse⟩

end RepairedTheoremFive

end EquivalentNoisyRateSection

/-! ### 3. Non-Degenerate Positive-`f` Witness on `(greenOp, greenCovOp)` -/

section NonvacuityGreenOp

private lemma integral_exp_neg_const_mul {c a b : ℝ} (hc : 0 < c) :
    (∫ s in a..b, Real.exp (-c * s)) = (Real.exp (-c * a) - Real.exp (-c * b)) / c := by
  let G : ℝ → ℝ := fun s ↦ -Real.exp (-c * s) / c
  have hd : ∀ s ∈ Set.uIcc a b, HasDerivAt G (Real.exp (-c * s)) s := fun s _ ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -c * u) (-c) s := by
      simpa using (hasDerivAt_id' s).const_mul (-c)
    refine (((Real.hasDerivAt_exp (-c * s)).comp s hlin).neg.div_const c).congr_deriv ?_
    field_simp [hc.ne']
  have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (-c * s)) volume a b :=
    (by fun_prop : Continuous _).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  dsimp only [G]
  ring

private lemma summable_inv_sq_succ : Summable (fun j : ℕ ↦ (((j : ℝ) + 1) ^ 2)⁻¹) := by
  have hpseries : Summable (fun j : ℕ ↦ 1 / (((j + 1 : ℕ) : ℝ)) ^ 2) := by
    rw [summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1]
    simpa only [one_div, ← Real.rpow_natCast, Nat.cast_ofNat] using
      Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
  refine hpseries.congr fun j ↦ ?_
  push_cast
  rw [one_div]

/-- Non-degenerate positive-`f` joint witness on `(greenOp, greenCovOp)` (`x₀ = greenSineLp 0`,
`x† = 0`, `y = 0`, `κ_A = 16`, `f(s) = ε * exp(-2 λ₀² s)` with `ε = λ₀ / √(∑ q_j + 1)`):
satisfies positivity/boundedness/decay of `f`, strict positivity and antitonicity of the
noise-free MSE, unique balancing times `t_δ > 0` for all `δ > 0`, Lemma 3's two-sided bounds,
and both sides of Theorem 5 for `φ = holderIndex 1`. -/
theorem nonvacuity_bestWorst_greenOp :
    let β : ℕ → ℝ≥0 → (ℕ → ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun j t ω ↦ gluedWienerProcess t (ω j)
    let P : Measure (ℕ → ℕ → C(unitInterval, ℝ)) :=
      Measure.infinitePi fun _ : ℕ ↦ stdWienerInfinitePi
    let hβ : IsIndepBrownianFamily β P := isIndepBrownianFamily_infinitePi_gluedWienerProcess
    let Q : ℝ := ∑' j : ℕ, greenCovEigenval j
    let ε : ℝ := greenSingularVal 0 / Real.sqrt (Q + 1)
    let f : ℝ → ℝ := fun s ↦ ε * Real.exp (-2 * (greenSingularVal 0) ^ 2 * s)
    let mse : ℝ≥0 → ℝ := fun t ↦
      ∫ ω, ‖(sarMildSolutionL2 greenOp (greenSineLp 0) 0 hβ
        greenKerPerpBasis greenSingularVal greenCovEigenval f t) ω - 0‖ ^ 2 ∂P
    IsDiagonalizedOn greenCovOp greenOp greenKerPerpBasis greenCovEigenval ∧
      (∀ s : ℝ, 0 < f s) ∧ IsBoundedAuxFun f ∧ Tendsto f atTop (𝓝 0) ∧
      (∀ t : ℝ≥0, 0 < t → 0 < mse t) ∧
      AntitoneOn mse (Set.Ioi (0 : ℝ≥0)) ∧
      (∀ δ > 0, ∃ t_δ : ℝ≥0, 0 < t_δ ∧ mse t_δ = δ ^ 2 * (t_δ : ℝ) ∧
        min (Real.exp (-2)) ((1 - Real.exp (-1 / 16)) ^ 2) * δ ^ 2 * (t_δ : ℝ) ≤
          bestWorstMSE greenOp (greenSineLp 0) 0 0 hβ
            greenKerPerpBasis greenSingularVal greenCovEigenval f δ ∧
        bestWorstMSE greenOp (greenSineLp 0) 0 0 hβ
            greenKerPerpBasis greenSingularVal greenCovEigenval f δ ≤
          2 * (1 + vainikkoConst ^ 2) * δ ^ 2 * (t_δ : ℝ)) ∧
      (∃ c > 0, ∀ δ > 0,
        bestWorstMSE greenOp (greenSineLp 0) 0 0 hβ
          greenKerPerpBasis greenSingularVal greenCovEigenval f δ ≤
            c * psiRate (holderIndex 1) δ) ∧
      (∃ c_tilde > 0, ∀ t : ℝ≥0, 0 < t → mse t ≤ c_tilde * holderIndex 1 (t : ℝ)⁻¹) := by
  intro β P hβ Q ε f mse
  have hQ_pos : 0 < Q := lt_of_lt_of_le (greenCovEigenval_pos 0)
    (summable_greenCovEigenval.le_tsum 0 fun j _ ↦ greenCovEigenval_nonneg j)
  have hlam0_pos : 0 < greenSingularVal 0 := greenSingularVal_pos 0
  have hε_pos : 0 < ε := div_pos hlam0_pos (Real.sqrt_pos.mpr (by linarith))
  have hf_pos : ∀ s : ℝ, 0 < f s := fun s ↦ mul_pos hε_pos (Real.exp_pos _)
  have hf_cont : Continuous f := by dsimp only [f]; fun_prop
  have hf_bdd : IsBoundedAuxFun f := by
    refine IsBoundedAuxFun.of_bound
      (aestronglyMeasurable_Ici_of_continuousOn_Ioi hf_cont.continuousOn) (M := ε) fun s hs ↦ ?_
    rw [abs_of_pos (hf_pos s)]
    have hexp1 : Real.exp (-2 * (greenSingularVal 0) ^ 2 * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by
        have h1 : 0 ≤ 2 * (greenSingularVal 0) ^ 2 * s := by positivity
        linarith)
    exact mul_le_of_le_one_right hε_pos.le hexp1
  have hf_tend : Tendsto f atTop (𝓝 0) := by
    have hmul : Tendsto (fun s : ℝ ↦ (-2 * (greenSingularVal 0) ^ 2) * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg
        (by have := sq_pos_of_pos hlam0_pos; linarith) tendsto_id
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-2 * (greenSingularVal 0) ^ 2 * s)) atTop (𝓝 0) :=
      (Real.tendsto_exp_atBot.comp hmul).congr fun _ ↦ rfl
    simpa only [mul_zero] using hexp.const_mul ε
  have hmse_eq : ∀ t : ℝ≥0, mse t =
      Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t : ℝ)) +
        ∑' j : ℕ, modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t := by
    intro t
    change ∫ ω, ‖(sarMildSolutionL2 greenOp (greenSineLp 0) 0 hβ
      greenKerPerpBasis greenSingularVal greenCovEigenval f t) ω - 0‖ ^ 2 ∂P = _
    rw [bias_variance_decomposition_sarMildSolutionL2 greenOp (greenSineLp 0) 0 0
      hβ greenKerPerpBasis greenSingularVal_pos greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval hf_bdd t,
      integral_norm_sarNoiseL2_sq hβ greenKerPerpBasis greenSingularVal_pos greenCovEigenval_nonneg
        summableInvGramTrace_greenCovEigenval hf_bdd t]
    congr 1
    rw [showalterMean_exact_sub greenOp (greenSineLp 0) 0 (map_zero greenOp) (t : ℝ), sub_zero]
    have hcoe0 : ((greenKerPerpBasis 0 : _) : MeasureTheory.Lp ℝ 2 unitIccMeasure) =
        greenSineLp 0 := coe_greenKerPerpBasis_apply 0
    rw [← hcoe0, exp_neg_smul_gramOp_apply_u isSingularBasis_greenOp (t : ℝ) 0, hcoe0,
      norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      isSingularBasis_greenOp.orthonormal_v.1 0, mul_one, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hpos : ∀ t : ℝ≥0, 0 < t → 0 < mse t := fun t _ ↦ by
    rw [hmse_eq t]
    have hvar_nn : 0 ≤ ∑' j : ℕ, modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t :=
      tsum_nonneg fun j ↦ modalSarVariance_nonneg (greenCovEigenval_nonneg j) _ f t
    linarith [Real.exp_pos (-2 * (greenSingularVal 0) ^ 2 * (t : ℝ))]
  have hanti : AntitoneOn mse (Set.Ioi (0 : ℝ≥0)) := by
    intro t₁ _ t₂ _ htt
    rw [hmse_eq t₁, hmse_eq t₂]
    have hcoeff_le : Q * (ε ^ 2 / (2 * (greenSingularVal 0) ^ 2)) ≤ 1 := by
      have hε_sq : ε ^ 2 = (greenSingularVal 0) ^ 2 / (Q + 1) := by
        dsimp only [ε]
        rw [div_pow, Real.sq_sqrt (by linarith)]
      rw [hε_sq]
      have h1 : Q * ((greenSingularVal 0) ^ 2 / (Q + 1) / (2 * (greenSingularVal 0) ^ 2)) =
          Q / (2 * (Q + 1)) := by
        field_simp [hlam0_pos.ne']
      rw [h1, div_le_one (by positivity)]
      linarith
    have hbias_diff_nn : 0 ≤ Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t₁ : ℝ)) -
        Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t₂ : ℝ)) := by
      rw [sub_nonneg]
      apply Real.exp_le_exp.mpr
      have ht_le : (t₁ : ℝ) ≤ (t₂ : ℝ) := htt
      nlinarith [sq_nonneg (greenSingularVal 0)]
    have hmode_le : ∀ j : ℕ,
        modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t₂ ≤
          modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t₁ +
            greenCovEigenval j * (ε ^ 2 / (2 * (greenSingularVal 0) ^ 2) *
              (Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t₁ : ℝ)) -
                Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t₂ : ℝ)))) := fun j ↦ by
      rw [modalSarVariance_def, modalSarVariance_def]
      have hint_2 : IntervalIntegrable (fun s : ℝ ↦
          greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t₂ : ℝ) - s)) *
            (f s) ^ 2) volume 0 (t₂ : ℝ) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 (t₂ : ℝ)
      have hint_2L := hint_2.mono_set (Set.uIcc_subset_uIcc_left
        (by rw [Set.uIcc_of_le t₂.coe_nonneg]; exact ⟨t₁.coe_nonneg, htt⟩))
      have hint_2R := hint_2.mono_set (Set.uIcc_subset_uIcc_right
        (by rw [Set.uIcc_of_le t₂.coe_nonneg]; exact ⟨t₁.coe_nonneg, htt⟩))
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_2L hint_2R]
      have hleft : (∫ s in (0 : ℝ)..(t₁ : ℝ),
          greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t₂ : ℝ) - s)) *
            (f s) ^ 2) ≤
          ∫ s in (0 : ℝ)..(t₁ : ℝ),
            greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t₁ : ℝ) - s)) *
              (f s) ^ 2 := by
        refine intervalIntegral.integral_mono_on t₁.coe_nonneg hint_2L
          ((by fun_prop : Continuous _).intervalIntegrable 0 (t₁ : ℝ)) fun s _ ↦ ?_
        have hexp : Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t₂ : ℝ) - s)) ≤
            Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t₁ : ℝ) - s)) := by
          apply Real.exp_le_exp.mpr
          have ht_le : (t₁ : ℝ) ≤ (t₂ : ℝ) := htt
          nlinarith [sq_nonneg (greenSingularVal j)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp (greenCovEigenval_nonneg j)) (sq_nonneg _)
      have hright : (∫ s in (t₁ : ℝ)..(t₂ : ℝ),
          greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t₂ : ℝ) - s)) *
            (f s) ^ 2) ≤
          greenCovEigenval j * (ε ^ 2 / (2 * (greenSingularVal 0) ^ 2) *
            (Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t₁ : ℝ)) -
              Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t₂ : ℝ)))) := by
        have hupper : (∫ s in (t₁ : ℝ)..(t₂ : ℝ),
            greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t₂ : ℝ) - s)) *
              (f s) ^ 2) ≤
            ∫ s in (t₁ : ℝ)..(t₂ : ℝ),
              greenCovEigenval j * (ε ^ 2 * Real.exp (-2 * (greenSingularVal 0) ^ 2 * s)) := by
          refine intervalIntegral.integral_mono_on htt hint_2R
            ((by fun_prop : Continuous _).intervalIntegrable (t₁ : ℝ) (t₂ : ℝ)) fun s hs ↦ ?_
          have hexp1 : Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t₂ : ℝ) - s)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have h1 : 0 ≤ 2 * (greenSingularVal j) ^ 2 * ((t₂ : ℝ) - s) :=
                mul_nonneg (by positivity) (sub_nonneg.mpr hs.2)
              linarith)
          have hfs_sq : (f s) ^ 2 ≤ ε ^ 2 * Real.exp (-2 * (greenSingularVal 0) ^ 2 * s) := by
            dsimp only [f]
            rw [mul_pow, ← Real.exp_nat_mul]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg ε)
            have hs0 : 0 ≤ s := t₁.coe_nonneg.trans hs.1
            have h1 : 0 ≤ (greenSingularVal 0) ^ 2 * s := mul_nonneg (sq_nonneg _) hs0
            push_cast
            linarith
          calc greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t₂ : ℝ) - s)) *
                  (f s) ^ 2
              ≤ greenCovEigenval j * 1 * (f s) ^ 2 :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hexp1 (greenCovEigenval_nonneg j)) (sq_nonneg _)
            _ = greenCovEigenval j * (f s) ^ 2 := by ring
            _ ≤ greenCovEigenval j * (ε ^ 2 * Real.exp (-2 * (greenSingularVal 0) ^ 2 * s)) :=
                mul_le_mul_of_nonneg_left hfs_sq (greenCovEigenval_nonneg j)
        refine hupper.trans_eq ?_
        have hexp_rw : (fun s : ℝ ↦ Real.exp (-2 * (greenSingularVal 0) ^ 2 * s)) =
            fun s : ℝ ↦ Real.exp (-(2 * (greenSingularVal 0) ^ 2) * s) :=
          funext fun s ↦ by congr 1; ring
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hexp_rw,
          integral_exp_neg_const_mul (c := 2 * (greenSingularVal 0) ^ 2) (by positivity)]
        congr 1
        have hneg : ∀ x : ℝ, -(2 * (greenSingularVal 0) ^ 2) * x =
            -2 * (greenSingularVal 0) ^ 2 * x := fun x ↦ by ring
        simp_rw [hneg]
        ring
      exact add_le_add hleft hright
    have hsum2 := summable_modalSarVariance greenSingularVal_pos greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval hf_bdd t₂
    have hsum1 := summable_modalSarVariance greenSingularVal_pos greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval hf_bdd t₁
    let K : ℝ := ε ^ 2 / (2 * (greenSingularVal 0) ^ 2) *
      (Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t₁ : ℝ)) -
        Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t₂ : ℝ)))
    have hsumK : Summable (fun j : ℕ ↦ greenCovEigenval j * K) :=
      summable_greenCovEigenval.mul_right K
    have htsum_le := Summable.tsum_le_tsum hmode_le hsum2 (hsum1.add hsumK)
    rw [Summable.tsum_add hsum1 hsumK, tsum_mul_right] at htsum_le
    change (∑' j : ℕ, modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t₂) ≤
      (∑' j : ℕ, modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t₁) + Q * K
      at htsum_le
    have hQK : Q * K ≤ Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t₁ : ℝ)) -
        Real.exp (-2 * (greenSingularVal 0) ^ 2 * (t₂ : ℝ)) := by
      dsimp only [K]
      rw [← mul_assoc]
      exact mul_le_of_le_one_left hbias_diff_nn hcoeff_le
    linarith
  have hgap : ∀ s ∈ Set.Ioc 0 (‖greenOp‖ ^ 2),
      ∃ j : ℕ, s / 16 ≤ (greenSingularVal j) ^ 2 ∧ (greenSingularVal j) ^ 2 ≤ s := by
    rw [← lam_zero_eq_opNorm isSingularBasis_greenOp]
    exact exists_spectral_gap_of_sq_ratio_le tendsto_greenSingularVal (by norm_num)
      greenSingularVal_sq_ratio_le
  have hx_mem : (greenSineLp 0 - 0 : MeasureTheory.Lp ℝ 2 unitIccMeasure) ∈
      (LinearMap.ker (greenOp : MeasureTheory.Lp ℝ 2 unitIccMeasure →ₗ[ℝ]
        MeasureTheory.Lp ℝ 2 unitIccMeasure))ᗮ := by
    rw [sub_zero, ker_greenOp_eq_bot]
    simp
  have hmse_tδ : ∀ δ > 0, ∃ t_δ : ℝ≥0, 0 < t_δ ∧ mse t_δ = δ ^ 2 * (t_δ : ℝ) := by
    intro δ hδ
    let V : ℕ → ℝ → ℝ := fun j t ↦
      (greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * t)) *
        ∫ s in (0 : ℝ)..t, Real.exp (2 * (greenSingularVal j) ^ 2 * s) * (f s) ^ 2
    let mse_real : ℝ → ℝ := fun t ↦
      Real.exp (-2 * (greenSingularVal 0) ^ 2 * t) + ∑' j : ℕ, V j t
    have hV_eq : ∀ (j : ℕ) (t : ℝ≥0),
        V j (t : ℝ) = modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t := by
      intro j t
      rw [modalSarVariance_def]
      dsimp only [V]
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      calc (greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * (t : ℝ))) *
              (Real.exp (2 * (greenSingularVal j) ^ 2 * s) * (f s) ^ 2)
          = greenCovEigenval j * (Real.exp (-2 * (greenSingularVal j) ^ 2 * (t : ℝ)) *
              Real.exp (2 * (greenSingularVal j) ^ 2 * s)) * (f s) ^ 2 := by ring
        _ = greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) *
              (f s) ^ 2 := by
            rw [← Real.exp_add]
            congr 3
            ring
    have hmse_real_eq : ∀ t : ℝ≥0, mse t = mse_real (t : ℝ) := fun t ↦ by
      rw [hmse_eq t]
      dsimp only [mse_real]
      congr 1
      exact tsum_congr fun j ↦ (hV_eq j t).symm
    have hV_cont : ∀ j : ℕ, ContinuousOn (V j) (Set.Ici 0) := fun j ↦ by
      have hint_j : Continuous fun t : ℝ ↦
          ∫ s in (0 : ℝ)..t, Real.exp (2 * (greenSingularVal j) ^ 2 * s) * (f s) ^ 2 :=
        intervalIntegral.continuous_primitive
          (fun a b ↦ (by fun_prop : Continuous _).intervalIntegrable a b) 0
      have hcont_j : Continuous (V j) :=
        ((by fun_prop : Continuous fun t : ℝ ↦
          greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * t)).mul hint_j)
      exact hcont_j.continuousOn
    let u_bound : ℕ → ℝ := fun j ↦
      (greenCovEigenval j / (2 * (greenSingularVal j) ^ 2)) * (auxSupNorm f) ^ 2
    have hu_sum : Summable u_bound := by
      have h1 := summableInvGramTrace_greenCovEigenval
      rw [summableInvGramTrace_def] at h1
      have hrew : u_bound = fun j : ℕ ↦
          ((auxSupNorm f) ^ 2 / 2) * (greenCovEigenval j / (greenSingularVal j) ^ 2) := by
        ext j; dsimp only [u_bound]; ring
      rw [hrew]
      exact h1.mul_left ((auxSupNorm f) ^ 2 / 2)
    have hV_bound : ∀ (j : ℕ) (t : ℝ), t ∈ Set.Ici (0 : ℝ) → ‖V j t‖ ≤ u_bound j := by
      intro j t ht
      let t' : ℝ≥0 := ⟨t, ht⟩
      have heq : V j t = modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t' :=
        hV_eq j t'
      rw [heq, Real.norm_of_nonneg (modalSarVariance_nonneg (greenCovEigenval_nonneg j) _ f t')]
      exact modalSarVariance_le_div (greenSingularVal_pos j) (greenCovEigenval_nonneg j) hf_bdd t'
    have htsum_cont : ContinuousOn (fun t : ℝ ↦ ∑' j : ℕ, V j t) (Set.Ici 0) :=
      continuousOn_tsum hV_cont hu_sum hV_bound
    have hmse_cont : ContinuousOn mse_real (Set.Ici 0) :=
      (by fun_prop : Continuous fun t : ℝ ↦
        Real.exp (-2 * (greenSingularVal 0) ^ 2 * t)).continuousOn.add htsum_cont
    let a : ℝ := min 1 (Real.exp (-2 * (greenSingularVal 0) ^ 2) / (δ ^ 2 + 1))
    have ha_pos : 0 < a :=
      lt_min zero_lt_one (div_pos (Real.exp_pos _) (by positivity))
    have ha1 : a ≤ 1 := min_le_left _ _
    have ha_ge : δ ^ 2 < a⁻¹ * mse_real a := by
      let a' : ℝ≥0 := ⟨a, ha_pos.le⟩
      have hvar_nn : 0 ≤ ∑' j : ℕ, V j a := by
        have : (fun j ↦ V j a) = fun j ↦
            modalSarVariance (greenSingularVal j) (greenCovEigenval j) f a' :=
          funext fun j ↦ hV_eq j a'
        rw [this]
        exact tsum_nonneg fun j ↦ modalSarVariance_nonneg (greenCovEigenval_nonneg j) _ f a'
      have hexp_ge : Real.exp (-2 * (greenSingularVal 0) ^ 2) ≤
          Real.exp (-2 * (greenSingularVal 0) ^ 2 * a) := by
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg (greenSingularVal 0)]
      have hmse_ge : Real.exp (-2 * (greenSingularVal 0) ^ 2) ≤ mse_real a := by
        dsimp only [mse_real]
        linarith
      have hinv_ge : (δ ^ 2 + 1) / Real.exp (-2 * (greenSingularVal 0) ^ 2) ≤ a⁻¹ := by
        have ha_le : a ≤ Real.exp (-2 * (greenSingularVal 0) ^ 2) / (δ ^ 2 + 1) := min_le_right _ _
        have h1 := inv_anti₀ ha_pos ha_le
        simpa [inv_div] using h1
      have hprod : δ ^ 2 + 1 ≤ a⁻¹ * Real.exp (-2 * (greenSingularVal 0) ^ 2) := by
        have hexp_pos : 0 < Real.exp (-2 * (greenSingularVal 0) ^ 2) := Real.exp_pos _
        have h1 := mul_le_mul_of_nonneg_right hinv_ge hexp_pos.le
        have h2 : (δ ^ 2 + 1) / Real.exp (-2 * (greenSingularVal 0) ^ 2) *
            Real.exp (-2 * (greenSingularVal 0) ^ 2) = δ ^ 2 + 1 := by
          field_simp [hexp_pos.ne']
        linarith
      have h3 : a⁻¹ * Real.exp (-2 * (greenSingularVal 0) ^ 2) ≤ a⁻¹ * mse_real a :=
        mul_le_mul_of_nonneg_left hmse_ge (inv_pos.mpr ha_pos).le
      linarith
    let M_var : ℝ := ∑' j : ℕ, u_bound j
    have hM_var_nn : 0 ≤ M_var :=
      tsum_nonneg fun j ↦ mul_nonneg
        (div_nonneg (greenCovEigenval_nonneg j) (by positivity)) (sq_nonneg _)
    let b : ℝ := max (a + 1) ((1 + M_var + 1) / δ ^ 2)
    have hab : a < b := by linarith [le_max_left (a + 1) ((1 + M_var + 1) / δ ^ 2)]
    have hb_pos : 0 < b := ha_pos.trans hab
    have hb_lt : b⁻¹ * mse_real b < δ ^ 2 := by
      let b' : ℝ≥0 := ⟨b, hb_pos.le⟩
      have hexp_le1 : Real.exp (-2 * (greenSingularVal 0) ^ 2 * b) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by
          have h1 : 0 ≤ 2 * (greenSingularVal 0) ^ 2 * b := by positivity
          linarith)
      have htsum_le : (∑' j : ℕ, V j b) ≤ M_var := by
        have hsum_V : Summable (fun j : ℕ ↦ V j b) := by
          have : (fun j ↦ V j b) = fun j ↦
              modalSarVariance (greenSingularVal j) (greenCovEigenval j) f b' :=
            funext fun j ↦ hV_eq j b'
          rw [this]
          exact summable_modalSarVariance greenSingularVal_pos greenCovEigenval_nonneg
            summableInvGramTrace_greenCovEigenval hf_bdd b'
        refine Summable.tsum_le_tsum (fun j ↦ ?_) hsum_V hu_sum
        have h1 := hV_bound j b (Set.mem_Ici.mpr hb_pos.le)
        rw [Real.norm_of_nonneg] at h1
        · exact h1
        · change 0 ≤ V j (b' : ℝ)
          rw [hV_eq j b']
          exact modalSarVariance_nonneg (greenCovEigenval_nonneg j) _ f b'
      have hmse_b : mse_real b ≤ 1 + M_var := by
        dsimp only [mse_real]
        linarith
      have hb_ge : (1 + M_var + 1) / δ ^ 2 ≤ b := le_max_right _ _
      have hb_mul : (1 + M_var + 1) ≤ b * δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hb_ge
      have hinv_lt : b⁻¹ * (1 + M_var) < δ ^ 2 := by
        rw [inv_mul_eq_div, div_lt_iff₀ hb_pos]
        linarith
      exact (mul_le_mul_of_nonneg_left hmse_b (inv_pos.mpr hb_pos).le).trans_lt hinv_lt
    have hcont_div : ContinuousOn (fun t : ℝ ↦ t⁻¹ * mse_real t) (Set.Icc a b) := by
      have hinv : ContinuousOn (fun t : ℝ ↦ t⁻¹) (Set.Icc a b) :=
        continuousOn_inv₀.mono fun _ hx ↦ (ha_pos.trans_le hx.1).ne'
      exact hinv.mul (hmse_cont.mono fun _ hx ↦ (ha_pos.trans_le hx.1).le)
    obtain ⟨t_δ_real, ht_mem, ht_eq⟩ :=
      intermediate_value_Icc' hab.le hcont_div ⟨hb_lt.le, ha_ge.le⟩
    have ht_pos : 0 < t_δ_real := ha_pos.trans_le ht_mem.1
    let t_δ : ℝ≥0 := ⟨t_δ_real, ht_pos.le⟩
    refine ⟨t_δ, ht_pos, ?_⟩
    rw [hmse_real_eq t_δ]
    change mse_real t_δ_real = δ ^ 2 * t_δ_real
    have h1 : t_δ_real⁻¹ * mse_real t_δ_real = δ ^ 2 := ht_eq
    rw [inv_mul_eq_div, div_eq_iff ht_pos.ne'] at h1
    exact h1
  have htwo_sided : ∀ δ > 0, ∃ t_δ : ℝ≥0, 0 < t_δ ∧ mse t_δ = δ ^ 2 * (t_δ : ℝ) ∧
      min (Real.exp (-2)) ((1 - Real.exp (-1 / 16)) ^ 2) * δ ^ 2 * (t_δ : ℝ) ≤
        bestWorstMSE greenOp (greenSineLp 0) 0 0 hβ
          greenKerPerpBasis greenSingularVal greenCovEigenval f δ ∧
      bestWorstMSE greenOp (greenSineLp 0) 0 0 hβ
          greenKerPerpBasis greenSingularVal greenCovEigenval f δ ≤
        2 * (1 + vainikkoConst ^ 2) * δ ^ 2 * (t_δ : ℝ) := by
    intro δ hδ
    obtain ⟨t_δ, ht_δ, hmse_tδ⟩ := hmse_tδ δ hδ
    refine ⟨t_δ, ht_δ, hmse_tδ, ?_, ?_⟩
    · exact bestWorst2_lower_bound isSingularBasis_greenOp greenCovEigenval_nonneg
        summableInvGramTrace_greenCovEigenval hx_mem (map_zero greenOp) hβ hf_bdd
        (by norm_num : (1 : ℝ) ≤ 16) hgap hanti hδ ht_δ hmse_tδ
    · exact bestWorstMSE_le_of_mse_eq_sq_mul isSingularBasis_greenOp greenCovEigenval_nonneg
        summableInvGramTrace_greenCovEigenval (greenSineLp 0) 0 0 hβ hf_bdd hδ.le ht_δ hmse_tδ
  have hpart_b : ∃ c_tilde > 0, ∀ t : ℝ≥0, 0 < t →
      mse t ≤ c_tilde * holderIndex 1 (t : ℝ)⁻¹ := by
    let lam0 : ℝ := greenSingularVal 0
    let S₁ : ℝ := ∑' j : ℕ, (((j : ℝ) + 1) ^ 2)⁻¹
    let c_tilde : ℝ := (2 * lam0 ^ 2)⁻¹ +
      (ε ^ 2 / (4 * lam0 ^ 2)) * S₁ + Q * ε ^ 2 / (8 * lam0 ^ 4)
    have hS₁_nn : 0 ≤ S₁ := tsum_nonneg fun _ ↦ inv_nonneg.mpr (sq_nonneg _)
    have hc_tilde_pos : 0 < c_tilde := by positivity
    refine ⟨c_tilde, hc_tilde_pos, fun t ht ↦ ?_⟩
    have ht_pos : (0 : ℝ) < (t : ℝ) := ht
    rw [holderIndex_of_pos 1 (inv_pos.mpr ht_pos), Real.rpow_one, hmse_eq t]
    have hbias_le : Real.exp (-2 * lam0 ^ 2 * (t : ℝ)) ≤ (2 * lam0 ^ 2)⁻¹ * (t : ℝ)⁻¹ := by
      have h1 : 2 * lam0 ^ 2 * (t : ℝ) ≤ Real.exp (2 * lam0 ^ 2 * (t : ℝ)) := by
        linarith [Real.add_one_le_exp (2 * lam0 ^ 2 * (t : ℝ))]
      have h2 := inv_anti₀ (by positivity : 0 < 2 * lam0 ^ 2 * (t : ℝ)) h1
      have hneg : -(2 * lam0 ^ 2 * (t : ℝ)) = -2 * lam0 ^ 2 * (t : ℝ) := by ring
      rw [← Real.exp_neg, hneg] at h2
      refine h2.trans_eq ?_
      rw [mul_inv]
    have hvar_mode : ∀ j : ℕ,
        modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t ≤
          (((ε ^ 2 / (4 * lam0 ^ 2)) * (((j : ℝ) + 1) ^ 2)⁻¹) +
            greenCovEigenval j * (ε ^ 2 / (8 * lam0 ^ 4))) * (t : ℝ)⁻¹ := fun j ↦ by
      rw [modalSarVariance_def]
      have hint_all : IntervalIntegrable (fun s : ℝ ↦
          greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) *
            (f s) ^ 2) volume 0 (t : ℝ) :=
        (by fun_prop : Continuous _).intervalIntegrable 0 (t : ℝ)
      have hhalf_nn : 0 ≤ (t : ℝ) / 2 := by linarith [t.coe_nonneg]
      have hhalf_le : (t : ℝ) / 2 ≤ (t : ℝ) := by linarith [t.coe_nonneg]
      have hint_L := hint_all.mono_set (Set.uIcc_subset_uIcc_left
        (by rw [Set.uIcc_of_le t.coe_nonneg]; exact ⟨hhalf_nn, hhalf_le⟩))
      have hint_R := hint_all.mono_set (Set.uIcc_subset_uIcc_right
        (by rw [Set.uIcc_of_le t.coe_nonneg]; exact ⟨hhalf_nn, hhalf_le⟩))
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_L hint_R]
      have hL : (∫ s in (0 : ℝ)..((t : ℝ) / 2),
          greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) *
            (f s) ^ 2) ≤
          (ε ^ 2 / (4 * lam0 ^ 2)) * (((j : ℝ) + 1) ^ 2)⁻¹ * (t : ℝ)⁻¹ := by
        have h1 : (∫ s in (0 : ℝ)..((t : ℝ) / 2),
            greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) *
              (f s) ^ 2) ≤
            ∫ s in (0 : ℝ)..((t : ℝ) / 2),
              (greenCovEigenval j * Real.exp (-(greenSingularVal j) ^ 2 * (t : ℝ))) *
                (ε ^ 2 * Real.exp (-4 * lam0 ^ 2 * s)) := by
          refine intervalIntegral.integral_mono_on hhalf_nn hint_L
            ((by fun_prop : Continuous _).intervalIntegrable 0 ((t : ℝ) / 2)) fun s hs ↦ ?_
          have hexp : Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) ≤
              Real.exp (-(greenSingularVal j) ^ 2 * (t : ℝ)) := by
            apply Real.exp_le_exp.mpr
            have h2s : 2 * s ≤ (t : ℝ) := by linarith [hs.2]
            nlinarith [sq_nonneg (greenSingularVal j)]
          have hfs_eq : (f s) ^ 2 = ε ^ 2 * Real.exp (-4 * lam0 ^ 2 * s) := by
            dsimp only [f]
            rw [mul_pow, ← Real.exp_nat_mul]
            congr 2
            push_cast
            dsimp only [lam0]
            ring
          rw [hfs_eq]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp (greenCovEigenval_nonneg j)) (by positivity)
        have h2 : (∫ s in (0 : ℝ)..((t : ℝ) / 2),
            (greenCovEigenval j * Real.exp (-(greenSingularVal j) ^ 2 * (t : ℝ))) *
              (ε ^ 2 * Real.exp (-4 * lam0 ^ 2 * s))) ≤
            (greenCovEigenval j * Real.exp (-(greenSingularVal j) ^ 2 * (t : ℝ))) *
              (ε ^ 2 / (4 * lam0 ^ 2)) := by
          have hexp_rw : (fun s : ℝ ↦ Real.exp (-4 * lam0 ^ 2 * s)) =
              fun s : ℝ ↦ Real.exp (-(4 * lam0 ^ 2) * s) :=
            funext fun s ↦ by congr 1; ring
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hexp_rw,
            integral_exp_neg_const_mul (c := 4 * lam0 ^ 2) (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (greenCovEigenval_nonneg j) (Real.exp_pos _).le)
          rw [mul_zero, Real.exp_zero]
          have hsub_le1 : 1 - Real.exp (-(4 * lam0 ^ 2) * ((t : ℝ) / 2)) ≤ 1 := by
            linarith [Real.exp_pos (-(4 * lam0 ^ 2) * ((t : ℝ) / 2))]
          have hdiv_le := div_le_div_of_nonneg_right hsub_le1 (by positivity : 0 ≤ 4 * lam0 ^ 2)
          calc ε ^ 2 * ((1 - Real.exp (-(4 * lam0 ^ 2) * ((t : ℝ) / 2))) / (4 * lam0 ^ 2))
              ≤ ε ^ 2 * (1 / (4 * lam0 ^ 2)) := mul_le_mul_of_nonneg_left hdiv_le (sq_nonneg ε)
            _ = ε ^ 2 / (4 * lam0 ^ 2) := by ring
        have h3 : greenCovEigenval j * Real.exp (-(greenSingularVal j) ^ 2 * (t : ℝ)) ≤
            (((j : ℝ) + 1) ^ 2)⁻¹ * (t : ℝ)⁻¹ := by
          rw [greenCovEigenval_apply, div_eq_mul_inv, mul_right_comm,
            mul_comm _ (((j : ℝ) + 1) ^ 2)⁻¹]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg ((j : ℝ) + 1)))
          have h1 : (greenSingularVal j) ^ 2 * (t : ℝ) ≤
              Real.exp ((greenSingularVal j) ^ 2 * (t : ℝ)) := by
            linarith [Real.add_one_le_exp ((greenSingularVal j) ^ 2 * (t : ℝ))]
          have h2' := (div_le_one (Real.exp_pos ((greenSingularVal j) ^ 2 * (t : ℝ)))).mpr h1
          rw [div_eq_mul_inv, ← Real.exp_neg] at h2'
          have h3' := mul_le_mul_of_nonneg_right h2' (inv_pos.mpr ht_pos).le
          have hneg : -(greenSingularVal j) ^ 2 * (t : ℝ) =
              -((greenSingularVal j) ^ 2 * (t : ℝ)) := by ring
          calc (greenSingularVal j) ^ 2 * Real.exp (-(greenSingularVal j) ^ 2 * (t : ℝ))
              = (greenSingularVal j) ^ 2 * Real.exp (-((greenSingularVal j) ^ 2 * (t : ℝ))) := by
                  rw [hneg]
            _ = ((greenSingularVal j) ^ 2 * (t : ℝ)) *
                  Real.exp (-((greenSingularVal j) ^ 2 * (t : ℝ))) * (t : ℝ)⁻¹ := by
                  field_simp [ht_pos.ne']
            _ ≤ 1 * (t : ℝ)⁻¹ := h3'
            _ = (t : ℝ)⁻¹ := one_mul _
        calc (∫ s in (0 : ℝ)..((t : ℝ) / 2),
              greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) *
                (f s) ^ 2)
            ≤ (greenCovEigenval j * Real.exp (-(greenSingularVal j) ^ 2 * (t : ℝ))) *
                (ε ^ 2 / (4 * lam0 ^ 2)) := h1.trans h2
          _ ≤ (((j : ℝ) + 1) ^ 2)⁻¹ * (t : ℝ)⁻¹ * (ε ^ 2 / (4 * lam0 ^ 2)) :=
              mul_le_mul_of_nonneg_right h3 (by positivity)
          _ = (ε ^ 2 / (4 * lam0 ^ 2)) * (((j : ℝ) + 1) ^ 2)⁻¹ * (t : ℝ)⁻¹ := by ring
      have hR : (∫ s in ((t : ℝ) / 2)..(t : ℝ),
          greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) *
            (f s) ^ 2) ≤
          greenCovEigenval j * (ε ^ 2 / (8 * lam0 ^ 4)) * (t : ℝ)⁻¹ := by
        have h1 : (∫ s in ((t : ℝ) / 2)..(t : ℝ),
            greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) *
              (f s) ^ 2) ≤
            ∫ s in ((t : ℝ) / 2)..(t : ℝ),
              greenCovEigenval j * (ε ^ 2 * Real.exp (-4 * lam0 ^ 2 * s)) := by
          refine intervalIntegral.integral_mono_on hhalf_le hint_R
            ((by fun_prop : Continuous _).intervalIntegrable ((t : ℝ) / 2) (t : ℝ)) fun s hs ↦ ?_
          have hexp1 : Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by
              have h1 : 0 ≤ 2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s) :=
                mul_nonneg (by positivity) (sub_nonneg.mpr hs.2)
              linarith)
          have hfs_eq : (f s) ^ 2 = ε ^ 2 * Real.exp (-4 * lam0 ^ 2 * s) := by
            dsimp only [f]
            rw [mul_pow, ← Real.exp_nat_mul]
            congr 2
            push_cast
            dsimp only [lam0]
            ring
          rw [hfs_eq]
          calc greenCovEigenval j * Real.exp (-2 * (greenSingularVal j) ^ 2 * ((t : ℝ) - s)) *
                  (ε ^ 2 * Real.exp (-4 * lam0 ^ 2 * s))
              ≤ greenCovEigenval j * 1 * (ε ^ 2 * Real.exp (-4 * lam0 ^ 2 * s)) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hexp1 (greenCovEigenval_nonneg j)) (by positivity)
            _ = greenCovEigenval j * (ε ^ 2 * Real.exp (-4 * lam0 ^ 2 * s)) := by ring
        have h2 : (∫ s in ((t : ℝ) / 2)..(t : ℝ),
            greenCovEigenval j * (ε ^ 2 * Real.exp (-4 * lam0 ^ 2 * s))) ≤
            greenCovEigenval j * (ε ^ 2 / (8 * lam0 ^ 4)) * (t : ℝ)⁻¹ := by
          have hexp_rw : (fun s : ℝ ↦ Real.exp (-4 * lam0 ^ 2 * s)) =
              fun s : ℝ ↦ Real.exp (-(4 * lam0 ^ 2) * s) :=
            funext fun s ↦ by congr 1; ring
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hexp_rw,
            integral_exp_neg_const_mul (c := 4 * lam0 ^ 2) (by positivity)]
          have harg_eq : -(4 * lam0 ^ 2) * ((t : ℝ) / 2) = -2 * lam0 ^ 2 * (t : ℝ) := by ring
          have hsub_le : Real.exp (-(4 * lam0 ^ 2) * ((t : ℝ) / 2)) -
              Real.exp (-(4 * lam0 ^ 2) * (t : ℝ)) ≤ Real.exp (-2 * lam0 ^ 2 * (t : ℝ)) := by
            rw [harg_eq]
            linarith [Real.exp_pos (-(4 * lam0 ^ 2) * (t : ℝ))]
          have hsub_le2 := hsub_le.trans hbias_le
          have hdiv_le : (Real.exp (-(4 * lam0 ^ 2) * ((t : ℝ) / 2)) -
              Real.exp (-(4 * lam0 ^ 2) * (t : ℝ))) / (4 * lam0 ^ 2) ≤
              (2 * lam0 ^ 2)⁻¹ * (t : ℝ)⁻¹ / (4 * lam0 ^ 2) :=
            div_le_div_of_nonneg_right hsub_le2 (by positivity)
          have h3 := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hdiv_le (sq_nonneg ε)) (greenCovEigenval_nonneg j)
          refine h3.trans_eq ?_
          field_simp [hlam0_pos.ne']
          ring
        exact h1.trans h2
      linarith
    have hsum_var := summable_modalSarVariance greenSingularVal_pos greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval hf_bdd t
    have hsum_rhs : Summable (fun j : ℕ ↦
        (((ε ^ 2 / (4 * lam0 ^ 2)) * (((j : ℝ) + 1) ^ 2)⁻¹) +
          greenCovEigenval j * (ε ^ 2 / (8 * lam0 ^ 4))) * (t : ℝ)⁻¹) :=
      ((summable_inv_sq_succ.mul_left _).add
        (summable_greenCovEigenval.mul_right _)).mul_right _
    have htsum_var := Summable.tsum_le_tsum hvar_mode hsum_var hsum_rhs
    rw [tsum_mul_right, Summable.tsum_add (summable_inv_sq_succ.mul_left _)
      (summable_greenCovEigenval.mul_right _), tsum_mul_left, tsum_mul_right] at htsum_var
    change (∑' j : ℕ, modalSarVariance (greenSingularVal j) (greenCovEigenval j) f t) ≤
      ((ε ^ 2 / (4 * lam0 ^ 2)) * S₁ + Q * (ε ^ 2 / (8 * lam0 ^ 4))) * (t : ℝ)⁻¹ at htsum_var
    refine (add_le_add hbias_le htsum_var).trans_eq ?_
    dsimp only [lam0, c_tilde]
    ring
  have hpart_a : ∃ c > 0, ∀ δ > 0,
      bestWorstMSE greenOp (greenSineLp 0) 0 0 hβ
        greenKerPerpBasis greenSingularVal greenCovEigenval f δ ≤
          c * psiRate (holderIndex 1) δ := by
    obtain ⟨c_tilde, hc_tilde, hbound⟩ := hpart_b
    exact bestWorstMSE_le_psiRate_of_mse_le isSingularBasis_greenOp greenCovEigenval_nonneg
      summableInvGramTrace_greenCovEigenval (greenSineLp 0) 0 0 hβ hf_bdd
      (isGSubhomogeneous_holderIndex zero_lt_one) hc_tilde hbound
  exact ⟨isDiagonalizedOn_greenCovOp, hf_pos, hf_bdd, hf_tend, hpos, hanti, htwo_sided, hpart_a,
    hpart_b⟩

end NonvacuityGreenOp

end Papers.arxiv_2201_09411
