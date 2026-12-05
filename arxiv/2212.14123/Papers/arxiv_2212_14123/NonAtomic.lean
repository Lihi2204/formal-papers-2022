module

public import Papers.arxiv_2212_14123.LawvereExamples
public import Papers.arxiv_2212_14123.ModelSpaces

import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Equality of Gromov-Monge and Gromov-Wasserstein Distances on Non-Atomic Spaces

Formalizes uniform $p$-size bounds and weak continuity of coupling distortion on `C(μ_X, μ_Y)`,
equality `GM_p(X, Y) = GW_p(X, Y)` for `1 ≤ p < ∞` on finite-`p`-size non-atomic measure networks
(`Theorem 2`) together with a one-sided atomless refinement, and concrete non-vacuity and
sharpness witnesses.

## Main declarations

- `Papers.«arxiv-2212.14123».couplingDistortion_le_netSize_add_netSize`,
  `Papers.«arxiv-2212.14123».couplingDistortion_ne_top_of_hasFiniteSize`,
  `Papers.«arxiv-2212.14123».continuousOn_couplingDistortion`.
- `Papers.«arxiv-2212.14123».gmEDist_eq_gwEDist_of_nullSingleton`,
  `Papers.«arxiv-2212.14123».gmEDist_eq_gwEDist_of_nullSingleton_left`,
  `Papers.«arxiv-2212.14123».PolishMetricMeasureSpace.gmEDist_eq_gwEDist_of_nullSingleton`,
  `Papers.«arxiv-2212.14123».closedTwoIntervalMM`,
  `Papers.«arxiv-2212.14123».exists_hasFiniteSize_gmEDist_ne_gwEDist`.

## Source correspondence

- Section (`\label{sec:gw_as_gm}`, Subsection *Non-Atomic Spaces*):
  `\label{thm:nonatomic_equivalence}`, `continuousOn_couplingDistortion`.
-/

public section

noncomputable section

open MeasureTheory Filter ProbabilityTheory Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Papers.arxiv_2212_14123

universe u u' v v' w

/-! ### 5. Uniform Size Bounds and Weak Continuity of Distortion on Couplings -/

section WeakContinuity

private theorem gromovWassersteinDistortion_eq_eLpNorm_sub (p : ℝ≥0∞)
    {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    {ωX : X × X → ℝ} {ωY : Y × Y → ℝ}
    (hX : AEStronglyMeasurable ωX (X.mu.prod X.mu))
    (hY : AEStronglyMeasurable ωY (Y.mu.prod Y.mu))
    {σ : Measure (X × Y)} (hσ : TauCeti.IsCoupling σ X.mu Y.mu) :
    TauCeti.gromovWassersteinDistortion p ωX ωY σ =
      eLpNorm (fun q : (X × Y) × (X × Y) ↦ ωX (q.1.1, q.2.1) - ωY (q.1.2, q.2.2)) p (σ.prod σ) := by
  have _ : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
  have hsub : AEStronglyMeasurable
      (fun q : (X × Y) × (X × Y) ↦ ωX (q.1.1, q.2.1) - ωY (q.1.2, q.2.2)) (σ.prod σ) :=
    (hX.comp_quasiMeasurePreserving
      (hσ.measurePreserving_fst.prod hσ.measurePreserving_fst).quasiMeasurePreserving).sub
      (hY.comp_quasiMeasurePreserving
        (hσ.measurePreserving_snd.prod hσ.measurePreserving_snd).quasiMeasurePreserving)
  rw [TauCeti.gromovWassersteinDistortion_def]
  exact eLpNorm_congr_eNorm_ae (hσ.aestronglyMeasurable_edist hX hY) hsub
    (.of_forall fun _ ↦ by simp only [eNorm_eq_self, eDist_eq_eNorm_sub])

private theorem gromovWassersteinDistortion_le_add_eLpNorm {p : ℝ≥0∞} (hp : 1 ≤ p)
    {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    {ωX₁ ωX₂ : X × X → ℝ} {ωY₁ ωY₂ : Y × Y → ℝ}
    (hX₁ : AEStronglyMeasurable ωX₁ (X.mu.prod X.mu))
    (hX₂ : AEStronglyMeasurable ωX₂ (X.mu.prod X.mu))
    (hY₁ : AEStronglyMeasurable ωY₁ (Y.mu.prod Y.mu))
    (hY₂ : AEStronglyMeasurable ωY₂ (Y.mu.prod Y.mu))
    {σ : Measure (X × Y)} (hσ : TauCeti.IsCoupling σ X.mu Y.mu) :
    TauCeti.gromovWassersteinDistortion p ωX₁ ωY₁ σ ≤
      TauCeti.gromovWassersteinDistortion p ωX₂ ωY₂ σ +
        eLpNorm (ωX₁ - ωX₂) p (X.mu.prod X.mu) +
        eLpNorm (ωY₁ - ωY₂) p (Y.mu.prod Y.mu) := by
  have _ : IsProbabilityMeasure σ := hσ.isProbabilityMeasure
  rw [gromovWassersteinDistortion_eq_eLpNorm_sub p hX₁ hY₁ hσ,
    gromovWassersteinDistortion_eq_eLpNorm_sub p hX₂ hY₂ hσ]
  let u₂ : (X × Y) × (X × Y) → ℝ := fun q ↦ ωX₂ (q.1.1, q.2.1) - ωY₂ (q.1.2, q.2.2)
  let eX : (X × Y) × (X × Y) → ℝ := (ωX₁ - ωX₂) ∘ Prod.map Prod.fst Prod.fst
  let eY : (X × Y) × (X × Y) → ℝ := (ωY₂ - ωY₁) ∘ Prod.map Prod.snd Prod.snd
  have hsplit : (fun q : (X × Y) × (X × Y) ↦ ωX₁ (q.1.1, q.2.1) - ωY₁ (q.1.2, q.2.2)) =
      u₂ + eX + eY := funext fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ ↦ by
    simp only [u₂, eX, eY, Pi.add_apply, Pi.sub_apply, Function.comp_apply, Prod.map_apply]
    ring
  have heX : eLpNorm eX p (σ.prod σ) = eLpNorm (ωX₁ - ωX₂) p (X.mu.prod X.mu) :=
    eLpNorm_comp_measurePreserving (hX₁.sub hX₂)
      (hσ.measurePreserving_fst.prod hσ.measurePreserving_fst)
  have heY : eLpNorm eY p (σ.prod σ) = eLpNorm (ωY₁ - ωY₂) p (Y.mu.prod Y.mu) := by
    rw [eLpNorm_comp_measurePreserving (hY₂.sub hY₁)
      (hσ.measurePreserving_snd.prod hσ.measurePreserving_snd), ← eLpNorm_neg, neg_sub]
  rw [hsplit, ← heX, ← heY]
  exact (eLpNorm_add_le hp).trans (by gcongr; exact eLpNorm_add_le hp)

/-- For `1 ≤ p`, the `p`-distortion of any coupling `π ∈ C(μ_X, μ_Y)` is bounded by
`size_p(X) + size_p(Y)`. -/
theorem couplingDistortion_le_netSize_add_netSize {p : ℝ≥0∞}
    {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}} {π : Measure (X × Y)} (hp : 1 ≤ p)
    (hπ : TauCeti.IsCoupling π X.mu Y.mu) :
    couplingDistortion p X Y π ≤ netSize p X + netSize p Y := by
  rw [couplingDistortion_def]
  have hle := gromovWassersteinDistortion_le_add_eLpNorm hp X.aestronglyMeasurable_omega
    aestronglyMeasurable_zero Y.aestronglyMeasurable_omega aestronglyMeasurable_zero hπ
  have hzero : TauCeti.gromovWassersteinDistortion p (0 : X × X → ℝ) (0 : Y × Y → ℝ) π = 0 := by
    rw [TauCeti.gromovWassersteinDistortion_def]
    simp
  rw [hzero, zero_add, sub_zero, sub_zero] at hle
  have hXle : eLpNorm X.omega p (X.mu.prod X.mu) ≤ netSize p X := by
    refine (le_trans ?_ (gromovWassersteinSize_le_netSize p X))
    rw [TauCeti.gromovWassersteinSize_def]
    exact eLpNorm_mono_eNorm X.aestronglyMeasurable_omega fun q ↦ by
      simp only [eDist_eq_eNorm_sub, sub_zero, eNorm_eq_self, le_rfl]
  have hYle : eLpNorm Y.omega p (Y.mu.prod Y.mu) ≤ netSize p Y := by
    refine (le_trans ?_ (gromovWassersteinSize_le_netSize p Y))
    rw [TauCeti.gromovWassersteinSize_def]
    exact eLpNorm_mono_eNorm Y.aestronglyMeasurable_omega fun q ↦ by
      simp only [eDist_eq_eNorm_sub, sub_zero, eNorm_eq_self, le_rfl]
  exact hle.trans (add_le_add hXle hYle)

/-- For `1 ≤ p` and `X, Y ∈ N_p`, every coupling `π ∈ C(μ_X, μ_Y)` has finite `p`-distortion. -/
theorem couplingDistortion_ne_top_of_hasFiniteSize {p : ℝ≥0∞}
    {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}} {π : Measure (X × Y)} (hp : 1 ≤ p)
    (hX : HasFiniteSize p X) (hY : HasFiniteSize p Y)
    (hπ : TauCeti.IsCoupling π X.mu Y.mu) :
    couplingDistortion p X Y π ≠ ⊤ :=
  ((couplingDistortion_le_netSize_add_netSize hp hπ).trans_lt (ENNReal.add_lt_top.mpr ⟨hX, hY⟩)).ne

private theorem continuous_toReal_gromovWassersteinDistortion_bcf {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hptop : p ≠ ⊤) {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}}
    (f : (X × X) →ᵇ ℝ) (g : (Y × Y) →ᵇ ℝ) :
    Continuous (fun π : ProbabilityMeasure (X × Y) ↦
      (TauCeti.gromovWassersteinDistortion p (f : X × X → ℝ) (g : Y × Y → ℝ)
        (π : Measure (X × Y))).toReal) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  let u : (X × Y) × (X × Y) → ℝ := fun q ↦ f (q.1.1, q.2.1) - g (q.1.2, q.2.2)
  have hu_cont : Continuous u :=
    (f.continuous.comp (by fun_prop)).sub (g.continuous.comp (by fun_prop))
  let φ : (X × Y) × (X × Y) → ℝ := fun q ↦ |u q| ^ p.toReal
  have hφ_cont : Continuous φ := hu_cont.abs.rpow_const fun _ ↦ Or.inr hpr.le
  have hφ_bd : ∀ q, ‖φ q‖ ≤ (‖f‖ + ‖g‖) ^ p.toReal := fun q ↦ by
    have hnonneg : 0 ≤ |u q| ^ p.toReal := Real.rpow_nonneg (abs_nonneg _) _
    rw [Real.norm_of_nonneg hnonneg]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hpr.le
    calc |u q| = ‖f (q.1.1, q.2.1) - g (q.1.2, q.2.2)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖f (q.1.1, q.2.1)‖ + ‖g (q.1.2, q.2.2)‖ := norm_sub_le _ _
      _ ≤ ‖f‖ + ‖g‖ := add_le_add (f.norm_coe_le_norm _) (g.norm_coe_le_norm _)
  let hBCF : ((X × Y) × (X × Y)) →ᵇ ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup φ hφ_cont ((‖f‖ + ‖g‖) ^ p.toReal) hφ_bd
  have hcont_int : Continuous (fun π : ProbabilityMeasure (X × Y) ↦
      (∫ q, hBCF q ∂(π.prod π : ProbabilityMeasure ((X × Y) × (X × Y)))) ^ p.toReal⁻¹) :=
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction hBCF).comp
      (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id))).rpow_const
      fun _ ↦ Or.inr (by positivity)
  refine hcont_int.congr fun π ↦ ?_
  have heq : TauCeti.gromovWassersteinDistortion p (f : X × X → ℝ) (g : Y × Y → ℝ)
      (π : Measure (X × Y)) = eLpNorm u p ((π : Measure (X × Y)).prod (π : Measure (X × Y))) := by
    rw [TauCeti.gromovWassersteinDistortion_def]
    have hm : AEStronglyMeasurable
        (fun q : (X × Y) × (X × Y) ↦ edist (f (q.1.1, q.2.1)) (g (q.1.2, q.2.2)))
        ((π : Measure (X × Y)).prod (π : Measure (X × Y))) :=
      (continuous_edist.comp
        ((f.continuous.comp (by fun_prop)).prodMk
          (g.continuous.comp (by fun_prop)))).aestronglyMeasurable
    exact eLpNorm_congr_eNorm_ae hm hu_cont.aestronglyMeasurable
      (.of_forall fun _ ↦ by simp only [u, eNorm_eq_self, eDist_eq_eNorm_sub])
  rw [heq, toReal_eLpNorm,
    lpNorm_eq_integral_norm_rpow_toReal hp0 hptop hu_cont.aestronglyMeasurable]
  rfl

/-- For `1 ≤ p < ∞` and measure networks `X, Y ∈ N_p`, the `p`-distortion `dis_p(π)` is continuous
on the space of couplings `C(μ_X, μ_Y)` equipped with the weak topology of probability measures. -/
theorem continuousOn_couplingDistortion {p : ℝ≥0∞}
    {X : MeasureNetwork.{u}} {Y : MeasureNetwork.{v}} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    (hX : HasFiniteSize p X) (hY : HasFiniteSize p Y) :
    ContinuousOn
      (fun π : ProbabilityMeasure (X × Y) ↦ couplingDistortion p X Y (π : Measure (X × Y)))
      {π | TauCeti.IsCoupling (π : Measure (X × Y)) X.mu Y.mu} := by
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  set K : Set (ProbabilityMeasure (X × Y)) :=
    {π | TauCeti.IsCoupling (π : Measure (X × Y)) X.mu Y.mu}
  let F : ProbabilityMeasure (X × Y) → ℝ :=
    fun π ↦ (couplingDistortion p X Y (π : Measure (X × Y))).toReal
  suffices hF : ContinuousOn F K by
    refine (ENNReal.continuous_ofReal.comp_continuousOn hF).congr fun π hπ ↦ ?_
    exact (ENNReal.ofReal_toReal (couplingDistortion_ne_top_of_hasFiniteSize hp hX hY hπ)).symm
  intro π₀ hπ₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let δ : ℝ := ε / 6
  have hδ : 0 < δ := by positivity
  have hδ0 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.mpr hδ).ne'
  obtain ⟨f, hf_err, -⟩ :=
    hX.memLp_omega.exists_boundedContinuous_eLpNorm_sub_le hptop hδ0
  obtain ⟨g, hg_err, -⟩ :=
    hY.memLp_omega.exists_boundedContinuous_eLpNorm_sub_le hptop hδ0
  let G : ProbabilityMeasure (X × Y) → ℝ := fun π ↦
    (TauCeti.gromovWassersteinDistortion p (f : X × X → ℝ) (g : Y × Y → ℝ)
      (π : Measure (X × Y))).toReal
  have hG_cont : Continuous G :=
    continuous_toReal_gromovWassersteinDistortion_bcf hp0 hptop f g
  have hFG_le : ∀ σ ∈ K, dist (F σ) (G σ) ≤ 2 * δ := fun σ hσ ↦ by
    set a := couplingDistortion p X Y (σ : Measure (X × Y))
    set b := TauCeti.gromovWassersteinDistortion p (f : X × X → ℝ) (g : Y × Y → ℝ)
      (σ : Measure (X × Y))
    have ha_top : a ≠ ⊤ := couplingDistortion_ne_top_of_hasFiniteSize hp hX hY hσ
    have hab : a ≤ b + ENNReal.ofReal (2 * δ) := by
      calc a
          ≤ b + eLpNorm (X.omega - (f : X × X → ℝ)) p (X.mu.prod X.mu) +
              eLpNorm (Y.omega - (g : Y × Y → ℝ)) p (Y.mu.prod Y.mu) := by
            rw [show a = TauCeti.gromovWassersteinDistortion p X.omega Y.omega (σ : Measure _) from
              couplingDistortion_def p X Y (σ : Measure _)]
            exact gromovWassersteinDistortion_le_add_eLpNorm hp X.aestronglyMeasurable_omega
              f.continuous.aestronglyMeasurable Y.aestronglyMeasurable_omega
              g.continuous.aestronglyMeasurable hσ
        _ ≤ b + ENNReal.ofReal δ + ENNReal.ofReal δ := by
            gcongr
        _ = b + ENNReal.ofReal (2 * δ) := by
            rw [add_assoc, ← ENNReal.ofReal_add hδ.le hδ.le, two_mul]
    have hba : b ≤ a + ENNReal.ofReal (2 * δ) := by
      have hf_symm : eLpNorm ((f : X × X → ℝ) - X.omega) p (X.mu.prod X.mu) =
          eLpNorm (X.omega - (f : X × X → ℝ)) p (X.mu.prod X.mu) := by
        rw [← eLpNorm_neg, neg_sub]
      have hg_symm : eLpNorm ((g : Y × Y → ℝ) - Y.omega) p (Y.mu.prod Y.mu) =
          eLpNorm (Y.omega - (g : Y × Y → ℝ)) p (Y.mu.prod Y.mu) := by
        rw [← eLpNorm_neg, neg_sub]
      calc b
          ≤ a + eLpNorm ((f : X × X → ℝ) - X.omega) p (X.mu.prod X.mu) +
              eLpNorm ((g : Y × Y → ℝ) - Y.omega) p (Y.mu.prod Y.mu) := by
            rw [show a = TauCeti.gromovWassersteinDistortion p X.omega Y.omega (σ : Measure _) from
              couplingDistortion_def p X Y (σ : Measure _)]
            exact gromovWassersteinDistortion_le_add_eLpNorm hp f.continuous.aestronglyMeasurable
              X.aestronglyMeasurable_omega g.continuous.aestronglyMeasurable
              Y.aestronglyMeasurable_omega hσ
        _ ≤ a + ENNReal.ofReal δ + ENNReal.ofReal δ := by
            rw [hf_symm, hg_symm]; gcongr
        _ = a + ENNReal.ofReal (2 * δ) := by
            rw [add_assoc, ← ENNReal.ofReal_add hδ.le hδ.le, two_mul]
    have hb_top : b ≠ ⊤ :=
      (hba.trans_lt (ENNReal.add_lt_top.mpr ⟨ha_top.lt_top, ENNReal.ofReal_lt_top⟩)).ne
    have h1 : a.toReal ≤ b.toReal + 2 * δ := by
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hb_top, ENNReal.ofReal_ne_top⟩) hab
      rwa [ENNReal.toReal_add hb_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at h
    have h2 : b.toReal ≤ a.toReal + 2 * δ := by
      have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ha_top, ENNReal.ofReal_ne_top⟩) hba
      rwa [ENNReal.toReal_add ha_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity)] at h
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith, by linarith⟩
  have hG_nhds : ∀ᶠ σ in 𝓝[K] π₀, dist (G σ) (G π₀) < ε / 3 :=
    Metric.tendsto_nhds.mp (tendsto_nhdsWithin_of_tendsto_nhds hG_cont.continuousAt.tendsto)
      (ε / 3) (by positivity)
  filter_upwards [hG_nhds, self_mem_nhdsWithin] with σ hGσ hσK
  have hσ_bd := hFG_le σ hσK
  have hπ₀_bd : dist (G π₀) (F π₀) ≤ 2 * δ := dist_comm (G π₀) (F π₀) ▸ hFG_le π₀ hπ₀
  calc dist (F σ) (F π₀)
      ≤ dist (F σ) (G σ) + dist (G σ) (G π₀) + dist (G π₀) (F π₀) := dist_triangle4 _ _ _ _
    _ < 2 * δ + ε / 3 + 2 * δ := by linarith
    _ = ε := by dsimp [δ]; ring

end WeakContinuity

/-! ### 6. Equality of Gromov-Monge and Gromov-Wasserstein Distances on Non-Atomic Spaces -/

section NonAtomicEquivalence

/-- On unit-square measure networks `I₁ = (I², ω₁, λ²)` and `I₂ = (I², ω₂, λ²)` with finite
`p`-size (`1 ≤ p < ∞`), `GM_p(I₁, I₂) = GW_p(I₁, I₂)`. -/
theorem gmEDist_eq_gwEDist_ofUnitSquare {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    {ω₁ ω₂ : (unitInterval × unitInterval) × (unitInterval × unitInterval) → ℝ}
    (hω₁ : Measurable ω₁) (hω₂ : Measurable ω₂)
    (hI₁ : HasFiniteSize p (MeasureNetwork.ofUnitSquare ω₁ hω₁))
    (hI₂ : HasFiniteSize p (MeasureNetwork.ofUnitSquare ω₂ hω₂)) :
    gmEDist p (MeasureNetwork.ofUnitSquare ω₁ hω₁) (MeasureNetwork.ofUnitSquare ω₂ hω₂) =
      gwEDist p (MeasureNetwork.ofUnitSquare ω₁ hω₁) (MeasureNetwork.ofUnitSquare ω₂ hω₂) := by
  let I₁ := MeasureNetwork.ofUnitSquare ω₁ hω₁
  let I₂ := MeasureNetwork.ofUnitSquare ω₂ hω₂
  refine le_antisymm ?_ (gwEDist_le_gmEDist p I₁ I₂)
  obtain ⟨π, hπ, hπ_eq⟩ := exists_isCoupling_couplingDistortion_eq_gwEDist p I₁ I₂
  obtain ⟨φ, hφ, hρ_tendsto⟩ := exists_measurePreserving_tendsto_graphPlan_unitSquare hπ
  have _ : PolishSpace unitInterval := isClosed_Icc.polishSpace
  set K : Set
      (ProbabilityMeasure ((unitInterval × unitInterval) × (unitInterval × unitInterval))) :=
    {σ | TauCeti.IsCoupling (σ : Measure _) I₁.mu I₂.mu}
  let π₀ : ProbabilityMeasure ((unitInterval × unitInterval) × (unitInterval × unitInterval)) :=
    ⟨π, hπ.isProbabilityMeasure⟩
  let ρ : ℕ → ProbabilityMeasure ((unitInterval × unitInterval) × (unitInterval × unitInterval)) :=
    fun m ↦ ⟨TauCeti.graphPlan (φ m) I₁.mu, inferInstance⟩
  have hρK : ∀ m, ρ m ∈ K := fun m ↦ TauCeti.isCoupling_graphPlan (hφ m).hasLaw
  have hwithin : Tendsto ρ atTop (𝓝[K] π₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hρ_tendsto, .of_forall hρK⟩
  have hcont := (continuousOn_couplingDistortion hp hptop hI₁ hI₂) π₀ hπ
  have hdis_tendsto :
      Tendsto (fun m ↦ couplingDistortion p I₁ I₂ (ρ m : Measure _)) atTop
        (𝓝 (gwEDist p I₁ I₂)) := by
    rw [← hπ_eq]
    exact hcont.tendsto.comp hwithin
  refine ge_of_tendsto' hdis_tendsto fun m ↦ ?_
  exact (gmEDist_le (X := I₁) (Y := I₂) (hφ m)).trans_eq (mapDistortion_def p I₁ I₂ (φ m))

/-- For `1 ≤ p < ∞` and measure networks `X, Y ∈ N_p` whose probability measures `X.mu` and `Y.mu`
are non-atomic (`NullSingletonClass`), `GM_p(X, Y) = GW_p(X, Y)`. -/
theorem gmEDist_eq_gwEDist_of_nullSingleton {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v})
    [NullSingletonClass X.mu] [NullSingletonClass Y.mu]
    (hX : HasFiniteSize p X) (hY : HasFiniteSize p Y) :
    gmEDist p X Y = gwEDist p X Y := by
  calc gmEDist p X Y
      = gmEDist p X.modelSquare Y.modelSquare := gmEDist_eq_gmEDist_modelSquare p X Y
    _ = gwEDist p X.modelSquare Y.modelSquare :=
        gmEDist_eq_gwEDist_ofUnitSquare hp hptop
          X.modelSquare.measurable_omega Y.modelSquare.measurable_omega
          (MeasureNetwork.hasFiniteSize_modelSquare_iff.mpr hX)
          (MeasureNetwork.hasFiniteSize_modelSquare_iff.mpr hY)
    _ = gwEDist p X Y := (gwEDist_eq_gwEDist_modelSquare p X Y).symm

/-- Asymmetric refinement of `gmEDist_eq_gwEDist_of_nullSingleton`: for `1 ≤ p < ∞` and measure
networks `X, Y ∈ N_p`, if the source measure `X.mu` is non-atomic (`NullSingletonClass X.mu`), then
`GM_p(X, Y) = GW_p(X, Y)` without requiring `Y.mu` to be non-atomic. -/
theorem gmEDist_eq_gwEDist_of_nullSingleton_left {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤)
    (X : MeasureNetwork.{u}) (Y : MeasureNetwork.{v}) [NullSingletonClass X.mu]
    (hX : HasFiniteSize p X) (hY : HasFiniteSize p Y) :
    gmEDist p X Y = gwEDist p X Y := by
  refine le_antisymm ?_ (gwEDist_le_gmEDist p X Y)
  obtain ⟨π, hπ, hπ_eq⟩ := exists_isCoupling_couplingDistortion_eq_gwEDist p X Y
  obtain ⟨φ, hφ, hρ_tendsto⟩ := exists_measurePreserving_tendsto_graphPlan hπ
  set K : Set (ProbabilityMeasure (X × Y)) :=
    {σ | TauCeti.IsCoupling (σ : Measure (X × Y)) X.mu Y.mu}
  let π₀ : ProbabilityMeasure (X × Y) := ⟨π, hπ.isProbabilityMeasure⟩
  let ρ : ℕ → ProbabilityMeasure (X × Y) :=
    fun m ↦ ⟨TauCeti.graphPlan (φ m) X.mu, inferInstance⟩
  have hρK : ∀ m, ρ m ∈ K := fun m ↦ TauCeti.isCoupling_graphPlan (hφ m).hasLaw
  have hwithin : Tendsto ρ atTop (𝓝[K] π₀) :=
    tendsto_nhdsWithin_iff.mpr ⟨hρ_tendsto, .of_forall hρK⟩
  have hcont := (continuousOn_couplingDistortion hp hptop hX hY) π₀ hπ
  have hdis_tendsto :
      Tendsto (fun m ↦ couplingDistortion p X Y (ρ m : Measure (X × Y))) atTop
        (𝓝 (gwEDist p X Y)) := by
    rw [← hπ_eq]
    exact hcont.tendsto.comp hwithin
  refine ge_of_tendsto' hdis_tendsto fun m ↦ ?_
  exact (gmEDist_le (hφ m)).trans_eq (mapDistortion_def p X Y (φ m))

/-- For `1 ≤ p < ∞` and Polish metric measure spaces `M, N ∈ M_p` with non-atomic probability
measures, `GM_p(M, N) = GW_p(M, N)`. -/
theorem PolishMetricMeasureSpace.gmEDist_eq_gwEDist_of_nullSingleton {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hptop : p ≠ ⊤) (M : PolishMetricMeasureSpace.{u}) (N : PolishMetricMeasureSpace.{v})
    [NullSingletonClass M.mu] [NullSingletonClass N.mu]
    (hM : HasFiniteSize p M) (hN : HasFiniteSize p N) :
    gmEDist p M N = gwEDist p M N :=
  Papers.arxiv_2212_14123.gmEDist_eq_gwEDist_of_nullSingleton hp hptop M N hM hN

end NonAtomicEquivalence

/-! ### 7. Intended-Domain Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section NonVacuityAndSharpness

private theorem hasFiniteSize_of_edist_le (X : MeasureNetwork.{u}) {C : ℝ≥0∞} (hC : C < ⊤)
    (hb : ∀ q : X × X, edist (X.omega q) 0 ≤ C) (p : ℝ≥0∞) : HasFiniteSize p X := by
  rw [hasFiniteSize_iff]
  rcases eq_or_ne p ⊤ with rfl | hp
  · exact (iSup_le hb).trans_lt hC
  · have hm : AEStronglyMeasurable (fun q : X × X ↦ edist (X.omega q) 0) (X.mu.prod X.mu) :=
      (measurable_edist.comp (X.measurable_omega.prodMk measurable_const)).aestronglyMeasurable
    rw [netSize_of_ne_top hp, TauCeti.gromovWassersteinSize_def]
    refine ((eLpNorm_le_eLpNorm_of_exponent_le le_top).trans ?_).trans_lt hC
    rw [eLpNorm_exponent_top hm]
    exact eLpNormEssSup_le_of_ae_eNorm_bound
      (.of_forall fun q ↦ by simpa only [eNorm_eq_self] using hb q)

/-- Restricted Lebesgue measure on `openUnitIntervalMM` (`(0, 1)`) vanishes on singletons. -/
instance instNullSingletonClassOpenUnitIntervalMM : NullSingletonClass openUnitIntervalMM.mu where
  measure_singleton x := by
    change (volume.comap (Subtype.val : Set.Ioo (0 : ℝ) 1 → ℝ)) {x} = 0
    rw [comap_subtype_coe_apply measurableSet_Ioo, Set.image_singleton, Real.volume_singleton]

/-- Restricted Lebesgue measure on `closedUnitIntervalMM` (`[0, 1]`) vanishes on singletons. -/
instance instNullSingletonClassClosedUnitIntervalMM :
    NullSingletonClass closedUnitIntervalMM.mu where
  measure_singleton x := by
    change (volume.comap (Subtype.val : Set.Icc (0 : ℝ) 1 → ℝ)) {x} = 0
    rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_singleton, Real.volume_singleton]

/-- The closed interval `[0, 2] ⊂ ℝ` equipped with normalized uniform Lebesgue measure
`2⁻¹ • volume.comap Subtype.val` as a compact complete non-atomic `PolishMetricMeasureSpace`. -/
@[expose, reducible]
def closedTwoIntervalMM : PolishMetricMeasureSpace.{0} :=
  have _ : PolishSpace (Set.Icc (0 : ℝ) 2) := isClosed_Icc.polishSpace
  let μ : Measure (Set.Icc (0 : ℝ) 2) :=
    (2 : ℝ≥0∞)⁻¹ • (volume.comap Subtype.val : Measure (Set.Icc (0 : ℝ) 2))
  have _ : IsProbabilityMeasure μ := ⟨by
    simp only [μ, smul_apply, smul_eq_mul]
    rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_univ, Subtype.range_coe,
      Real.volume_Icc]
    norm_num
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top⟩
  have _ : μ.IsOpenPosMeasure := ⟨fun U hU ⟨⟨x, hx0, hx2⟩, hxU⟩ ↦ by
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV x hxU
    let a := max 0 (x - r / 2)
    let b := min 2 (x + r / 2)
    have hab : a < b := max_lt_iff.mpr ⟨lt_min_iff.mpr ⟨by norm_num, by linarith⟩,
      lt_min_iff.mpr ⟨by linarith, by linarith⟩⟩
    have hsub : Set.Ioo a b ⊆ Subtype.val '' (Subtype.val ⁻¹' V : Set (Set.Icc (0 : ℝ) 2)) := by
      intro t ⟨hta, htb⟩
      have htx : dist t x < r := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right 0 (x - r / 2)], by linarith [min_le_right 2 (x + r / 2)]⟩
      exact ⟨⟨t, (le_max_left 0 _).trans hta.le, htb.le.trans (min_le_left 2 _)⟩, hball htx, rfl⟩
    simp only [μ, smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, ENNReal.inv_eq_zero,
      ENNReal.ofNat_ne_top, false_or]
    rw [comap_subtype_coe_apply measurableSet_Icc]
    have hpos : 0 < volume (Set.Ioo a b) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
    exact (hpos.trans_le (measure_mono hsub)).ne'⟩
  { Carrier := Set.Icc (0 : ℝ) 2, mu := μ }

/-- Uniform Lebesgue measure on `closedTwoIntervalMM` (`[0, 2]`) vanishes on singletons. -/
instance instNullSingletonClassClosedTwoIntervalMM :
    NullSingletonClass closedTwoIntervalMM.mu where
  measure_singleton x := by
    change ((2 : ℝ≥0∞)⁻¹ • (volume.comap (Subtype.val : Set.Icc (0 : ℝ) 2 → ℝ))) {x} = 0
    simp only [smul_apply, smul_eq_mul]
    rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_singleton, Real.volume_singleton,
      mul_zero]

/-- `closedTwoIntervalMM` belongs to `M_p` (`HasFiniteSize p`) for every exponent `p : ℝ≥0∞`. -/
theorem hasFiniteSize_closedTwoIntervalMM (p : ℝ≥0∞) : HasFiniteSize p closedTwoIntervalMM :=
  hasFiniteSize_of_edist_le closedTwoIntervalMM ENNReal.ofNat_lt_top
    (fun ⟨⟨x, hx0, hx2⟩, ⟨y, hy0, hy2⟩⟩ ↦ by
      rw [PolishMetricMeasureSpace.toMeasureNetwork_omega, edist_dist, Real.dist_eq, sub_zero,
        abs_of_nonneg dist_nonneg, Subtype.dist_eq, Real.dist_eq]
      calc ENNReal.ofReal |x - y| ≤ ENNReal.ofReal 2 :=
            ENNReal.ofReal_le_ofReal (abs_le.mpr ⟨by linarith, by linarith⟩)
        _ = 2 := by norm_num) p

/-- For `1 ≤ p`, `GW_p(openUnitIntervalMM, closedTwoIntervalMM)` is strictly positive because
`[0, 2]` has diameter `2` whereas `[0, 1]` has diameter `1`. -/
theorem gwEDist_openUnitIntervalMM_closedTwoIntervalMM_pos {p : ℝ≥0∞} (hp : 1 ≤ p) :
    0 < gwEDist p openUnitIntervalMM closedTwoIntervalMM := by
  rw [pos_iff_ne_zero]
  intro h0
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp)
  have hcl0 : gwEDist p closedUnitIntervalMM closedTwoIntervalMM = 0 := by
    refine nonpos_iff_eq_zero.mp
      ((gwEDist_triangle hp closedUnitIntervalMM openUnitIntervalMM closedTwoIntervalMM).trans_eq
        ?_)
    rw [gwEDist_comm p closedUnitIntervalMM openUnitIntervalMM,
      gwEDist_openUnitIntervalMM_closedUnitIntervalMM, h0, zero_add]
  have _ : CompleteSpace closedUnitIntervalMM := isClosed_Icc.completeSpace_coe
  have _ : CompleteSpace closedTwoIntervalMM := isClosed_Icc.completeSpace_coe
  obtain ⟨f⟩ :=
    (PolishMetricMeasureSpace.gwEDist_eq_zero_iff_areStronglyIsomorphic hp0
      closedUnitIntervalMM closedTwoIntervalMM).mp hcl0
  let z₀ : Set.Icc (0 : ℝ) 2 := ⟨0, by norm_num⟩
  let z₂ : Set.Icc (0 : ℝ) 2 := ⟨2, by norm_num⟩
  have hdist : dist (f.symm z₀) (f.symm z₂) = 2 := by
    have heq := f.symm.omega_apply z₀ z₂
    change dist (f.symm z₀) (f.symm z₂) = dist z₀ z₂ at heq
    rw [heq, Subtype.dist_eq, Real.dist_eq]
    norm_num [z₀, z₂]
  have hle1 : dist (f.symm z₀) (f.symm z₂) ≤ 1 := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_le]
    exact ⟨by linarith [(f.symm z₀).2.1, (f.symm z₂).2.2],
      by linarith [(f.symm z₀).2.2, (f.symm z₂).2.1]⟩
  linarith

/-- Intended-domain non-vacuity check: for `1 ≤ p < ∞`, the non-atomic spaces `openUnitIntervalMM`
(`(0, 1)`) and `closedTwoIntervalMM` (`[0, 2]`) satisfy `GM_p = GW_p` with finite strictly positive
common value `0 < GM_p < ⊤`. -/
theorem gmEDist_eq_gwEDist_openUnitIntervalMM_closedTwoIntervalMM {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hptop : p ≠ ⊤) :
    gmEDist p openUnitIntervalMM closedTwoIntervalMM =
      gwEDist p openUnitIntervalMM closedTwoIntervalMM ∧
    0 < gmEDist p openUnitIntervalMM closedTwoIntervalMM ∧
    gmEDist p openUnitIntervalMM closedTwoIntervalMM < ⊤ := by
  have heq : gmEDist p openUnitIntervalMM closedTwoIntervalMM =
      gwEDist p openUnitIntervalMM closedTwoIntervalMM :=
    PolishMetricMeasureSpace.gmEDist_eq_gwEDist_of_nullSingleton hp hptop
      openUnitIntervalMM closedTwoIntervalMM
      (hasFiniteSize_openUnitIntervalMM p) (hasFiniteSize_closedTwoIntervalMM p)
  refine ⟨heq, heq ▸ gwEDist_openUnitIntervalMM_closedTwoIntervalMM_pos hp, ?_⟩
  rw [heq]
  exact (gwEDist_ne_top_of_hasFiniteSize hp (hasFiniteSize_openUnitIntervalMM p)
    (hasFiniteSize_closedTwoIntervalMM p)).lt_top

/-- Sharpness of the non-atomic hypothesis in `gmEDist_eq_gwEDist_of_nullSingleton`: for every
`1 ≤ p`, there exist finite-`p`-size Polish metric measure spaces `M, N ∈ M_p` (with atoms) for
which `GM_p(M, N) ≠ GW_p(M, N)`. -/
theorem exists_hasFiniteSize_gmEDist_ne_gwEDist {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ M N : PolishMetricMeasureSpace.{u},
      HasFiniteSize p M ∧ HasFiniteSize p N ∧ gmEDist p M N ≠ gwEDist p M N := by
  obtain ⟨M, N, hM, hN, hgm_top⟩ := exists_hasFiniteSize_gmEDist_eq_top.{u} p
  refine ⟨M, N, hM, hN, ?_⟩
  rw [hgm_top]
  exact (gwEDist_ne_top_of_hasFiniteSize hp hM hN).symm

end NonVacuityAndSharpness

end Papers.arxiv_2212_14123
