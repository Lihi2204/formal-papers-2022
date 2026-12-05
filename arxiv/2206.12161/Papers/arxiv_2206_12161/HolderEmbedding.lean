module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Horatio Boedihardjo, Xi Geng, "On the lack
   of Gaussian tail for rough line integrals along fractional Brownian paths", arXiv:2206.12161,
   https://arxiv.org/abs/2206.12161, DOI: https://doi.org/10.1007/s00440-023-01242-4. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Probability.StochasticProcess.FbmSmallBall
public import PaperLib.Probability.StochasticProcess.FbmSobolevSpace
public import Papers.arxiv_2206_12161.SobolevFunctional
public import Papers.arxiv_2206_12161.WeierstrassGrowth

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Hölder Embedding into the Fractional Brownian Sobolev Space and Small-Ball Bridge

Formalizes the Hölder-norm bridge, Kuelbs–Li–Shao small-ball inequality (`\label{lem:SmallBall}`),
continuous embedding `C_0^γ([0, 1]) ↪ FbmSobolevSpace H` (`0 < H < 1/2`, `γ > 1/2 - H`) with
fractional-derivative `A + B₁ + B₂` bounds (`\label{lem:HolEmb}`), and source counterexamples for
`\label{eq:fSobRep}` (`H ≥ 1/2`) and `\label{lem:CompositionLemma}` (missing `ρ * μ` factor) from
Boedihardjo–Geng (`arXiv:2206.12161`).

## Main declarations

* `hasFiniteHolder01_iff_eHolderNorm_lt_top`, `holderSeminorm01_eq_eHolderNorm_toReal`,
  `holderSeminorm01_le_iff_eHolderNorm_le`, `fbm_smallBall_holderSeminorm`.
* `hasFiniteHolder01_sub`, `gagliardo_lintegral_le_of_holder0`,
  `gagliardo_lintegral_lt_top_of_holder0`, `holderToFbmSobolev`, `holderToFbmSobolev_toLp_ae`,
  `holderToFbmSobolev_sub`, `holder_continuous_embedding_fbmSobolev`,
  `norm_holderToFbmSobolev_sub_le`.
* `fractionalDeriv_A_bound`, `fractionalDeriv_B1_bound`, `fractionalDeriv_B2_bound`,
  `fractionalDeriv_Kstar_bound`.
* `sobolevRep_counterexample_ge_half`, `compositionLemma_counterexample_missing_factor`.

## Source correspondence (`main.tex`)

* `\label{lem:SmallBall}`: `fbm_smallBall_holderSeminorm`.
* `\label{lem:HolEmb}`: `holderToFbmSobolev`, `holder_continuous_embedding_fbmSobolev`,
  `fractionalDeriv_A_bound`, `fractionalDeriv_B1_bound`, `fractionalDeriv_B2_bound`,
  `fractionalDeriv_Kstar_bound`.
* `\label{eq:fSobRep}` / `\label{lem:CompositionLemma}`:
  `sobolevRep_counterexample_ge_half`, `compositionLemma_counterexample_missing_factor`.

## Formalization notes

See `Papers/arxiv-2206.12161/README.md` (`## Formalization Notes`) for the omitted `H < 1/2`
restriction in Theorem 2.5 (eq. (2.1)) and the omitted `ρ * μ` factor in the displayed inequality
of Lemma 3.14.
-/

public section

namespace Papers.arxiv_2206_12161

open Filter MeasureTheory Set Real
open scoped Topology NNReal ENNReal

/-! ### Bridge between `eHolderNorm` and `holderSeminorm01`, and `\label{lem:SmallBall}` -/

section SmallBallBridge

private lemma holderWith_Icc_iff {C γ : ℝ≥0} {x : ℝ → ℝ} :
    HolderWith C γ (fun t : Set.Icc (0 : ℝ) 1 ↦ x t.1) ↔
      ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |x t - x s| ≤ (C : ℝ) * |t - s| ^ (γ : ℝ) := by
  have hle (a b : Set.Icc (0 : ℝ) 1) : edist (x a.1) (x b.1) ≤ C * edist a b ^ (γ : ℝ) ↔
      |x a.1 - x b.1| ≤ (C : ℝ) * |a.1 - b.1| ^ (γ : ℝ) := by
    rw [edist_dist, edist_dist, Real.dist_eq, Subtype.dist_eq, Real.dist_eq,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) γ.coe_nonneg, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_le_ofReal_iff (by positivity)]
  exact ⟨fun h s hs t ht ↦ (hle ⟨t, ht⟩ ⟨s, hs⟩).mp (h ⟨t, ht⟩ ⟨s, hs⟩),
    fun h a b ↦ (hle a b).mpr (h b.1 b.2 a.1 a.2)⟩

/-- Finiteness of `HasFiniteHolder01` coincides with finiteness of `eHolderNorm` on `[0, 1]`. -/
theorem hasFiniteHolder01_iff_eHolderNorm_lt_top (γ : ℝ≥0) (x : ℝ → ℝ) :
    HasFiniteHolder01 (γ : ℝ) x ↔ eHolderNorm γ (fun t : Set.Icc (0 : ℝ) 1 ↦ x t.1) < ⊤ := by
  rw [eHolderNorm_lt_top, hasFiniteHolder01_iff]
  exact ⟨fun ⟨C, hC, h⟩ ↦ ⟨⟨C, hC⟩, holderWith_Icc_iff.mpr h⟩,
    fun ⟨C, h⟩ ↦ ⟨C, C.coe_nonneg, holderWith_Icc_iff.mp h⟩⟩

/-- On paths with finite `γ`-Hölder seminorm on `[0, 1]`, `holderSeminorm01` agrees with
`(eHolderNorm γ ...).toReal`. -/
theorem holderSeminorm01_eq_eHolderNorm_toReal {γ : ℝ≥0} {x : ℝ → ℝ}
    (hx : HasFiniteHolder01 (γ : ℝ) x) :
    holderSeminorm01 (γ : ℝ) x = (eHolderNorm γ (fun t : Set.Icc (0 : ℝ) 1 ↦ x t.1)).toReal := by
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun t ↦ x t.1
  have hm : MemHolder γ f :=
    eHolderNorm_lt_top.mp ((hasFiniteHolder01_iff_eHolderNorm_lt_top γ x).mp hx)
  rw [← hm.coe_nnHolderNorm_eq_eHolderNorm, ENNReal.coe_toReal]
  refine le_antisymm (holderSeminorm01_le (holderWith_Icc_iff.mp hm.holderWith)) ?_
  have hwith : HolderWith ⟨holderSeminorm01 (γ : ℝ) x, holderSeminorm01_nonneg (γ : ℝ) x⟩ γ f :=
    holderWith_Icc_iff.mpr fun _ hs _ ht ↦ hx.abs_sub_le hs ht
  exact_mod_cast hwith.nnholderNorm_le

/-- Equivalence between `HasFiniteHolder01 γ x ∧ holderSeminorm01 γ x ≤ M` and
`eHolderNorm γ ... ≤ ENNReal.ofReal M` for nonnegative `M`. -/
theorem holderSeminorm01_le_iff_eHolderNorm_le {γ : ℝ≥0} {M : ℝ} (hM : 0 ≤ M) (x : ℝ → ℝ) :
    (HasFiniteHolder01 (γ : ℝ) x ∧ holderSeminorm01 (γ : ℝ) x ≤ M) ↔
      eHolderNorm γ (fun t : Set.Icc (0 : ℝ) 1 ↦ x t.1) ≤ ENNReal.ofReal M := by
  refine ⟨fun ⟨hx, hle⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have hlt := (hasFiniteHolder01_iff_eHolderNorm_lt_top γ x).mp hx
    rw [← ENNReal.ofReal_toReal hlt.ne, ← holderSeminorm01_eq_eHolderNorm_toReal hx]
    exact ENNReal.ofReal_le_ofReal hle
  · have hx :=
      (hasFiniteHolder01_iff_eHolderNorm_lt_top γ x).mpr (hle.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨hx, ?_⟩
    rw [holderSeminorm01_eq_eHolderNorm_toReal hx]
    simpa [ENNReal.toReal_ofReal hM] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle

/-- **Lemma `\label{lem:SmallBall}`**: Kuelbs–Li–Shao small-ball inequality for fractional
Brownian motion in the `[0, 1]` Hölder seminorm `holderSeminorm01 (H - δ)`. -/
theorem fbm_smallBall_holderSeminorm
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {H δ : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hX : ProbabilityTheory.IsFractionalBrownianMotion H X P) (hδ0 : 0 < δ) (hδH : δ < H) :
    ∃ C > 0, ∀ x : ℝ, 0 < x → x ≤ 1 → Real.exp (-C / x) ≤
      P.real {ω | ContinuousOn (fun t : ℝ ↦ X t.toNNReal ω) (Set.Icc 0 1) ∧
        HasFiniteHolder01 (H - δ) (fun t : ℝ ↦ X t.toNNReal ω) ∧
        holderSeminorm01 (H - δ) (fun t : ℝ ↦ X t.toNNReal ω) ≤ x ^ δ} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨C, hC, hpt⟩ := hX.smallBall_holder_pointwise hδ0 hδH
  exact ⟨C, hC, fun x hx0 hx1 ↦ (hpt x hx0 hx1).trans (measureReal_mono (fun _ hω ↦
    ⟨hω.1, ⟨x ^ δ, Real.rpow_nonneg hx0.le δ, hω.2⟩, holderSeminorm01_le hω.2⟩)
    (measure_ne_top P _))⟩

end SmallBallBridge

/-! ### Continuous embedding `C_0^γ([0, 1]) ↪ FbmSobolevSpace H` (`\label{lem:HolEmb}`) -/

section SobolevHolderEmbedding

private lemma ae_volume_prod_of_ae_fst' {p : ℝ → Prop} (hp : ∀ᵐ x : ℝ ∂volume, p x) :
    ∀ᵐ q : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), p q.1 :=
  Measure.volume_eq_prod ℝ ℝ ▸ Measure.quasiMeasurePreserving_fst.ae hp

private lemma ae_volume_prod_of_ae_snd' {p : ℝ → Prop} (hp : ∀ᵐ y : ℝ ∂volume, p y) :
    ∀ᵐ q : ℝ × ℝ ∂(volume : Measure (ℝ × ℝ)), p q.2 :=
  Measure.volume_eq_prod ℝ ℝ ▸ Measure.quasiMeasurePreserving_snd.ae hp

private lemma measurePreserving_sub_left' (x : ℝ) :
    MeasurePreserving (fun y : ℝ ↦ x - y) (volume : Measure ℝ) volume := by
  simpa [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_left (volume : Measure ℝ) x).comp (Measure.measurePreserving_neg volume)

private lemma holder0_abs_le {γ : ℝ} (hγ : 0 < γ) {h : ℝ → ℝ} (hh0 : h 0 = 0)
    (hh_hol : HasFiniteHolder01 γ h) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |h t| ≤ holderSeminorm01 γ h := by
  have h0 := hh_hol.abs_sub_le ⟨le_rfl, zero_le_one⟩ ht
  rw [hh0, sub_zero, sub_zero, abs_of_nonneg ht.1] at h0
  exact h0.trans (mul_le_of_le_one_right (holderSeminorm01_nonneg γ h)
    (Real.rpow_le_one ht.1 ht.2 hγ.le))

private lemma setIntegral_Ioo_rpow_zero {a p : ℝ} (ha : 0 < a) (hp : -1 < p) :
    ∫ u in Ioo (0 : ℝ) a, u ^ p = a ^ (p + 1) / (p + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ha.le,
    integral_rpow (Or.inl hp), Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]

private lemma setLIntegral_Ioo_rpow_zero {a p : ℝ} (ha : 0 < a) (hp : -1 < p) :
    ∫⁻ u in Ioo (0 : ℝ) a, ENNReal.ofReal (u ^ p) = ENNReal.ofReal (a ^ (p + 1) / (p + 1)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegral.integrableOn_Ioo_rpow_iff ha).mpr hp)
    (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hu ↦ Real.rpow_nonneg hu.1.le _),
    setIntegral_Ioo_rpow_zero ha hp]

private lemma setLIntegral_Ioo_symm_abs_rpow_le {H γ : ℝ} (hγ : 1 / 2 - H < γ) :
    ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1,
        ENNReal.ofReal (|p.1 - p.2| ^ (2 * γ + 2 * H - 2)) ≤
      ENNReal.ofReal (2 / (2 * γ + 2 * H - 1)) := by
  set α : ℝ := 2 * γ + 2 * H - 2
  have hα : -1 < α := by dsimp [α]; linarith
  have hα1 : 0 < α + 1 := by linarith
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by fun_prop :
    Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (|p.1 - p.2| ^ α)).aemeasurable]
  have hinner (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (|x - y| ^ α) ≤ ENNReal.ofReal (2 / (α + 1)) := by
    have hsplit : (Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] (Ioo 0 x ∪ Ioo x 1 : Set ℝ) := by
      filter_upwards [(by rw [ae_iff]; simp : ∀ᵐ y : ℝ ∂volume, y ≠ x)] with y hy
      simp only [mem_Ioo, mem_union]
      exact ⟨fun ⟨h0, h1⟩ ↦ (lt_or_gt_of_ne hy).imp (⟨h0, ·⟩) (⟨·, h1⟩),
        fun h ↦ h.elim (fun h ↦ ⟨h.1, h.2.trans hx.2⟩) (fun h ↦ ⟨hx.1.trans h.1, h.2⟩)⟩
    have hleft : ∫⁻ y in Ioo (0 : ℝ) x, ENNReal.ofReal (|x - y| ^ α) =
        ENNReal.ofReal (x ^ (α + 1) / (α + 1)) := by
      have hc := (measurePreserving_sub_left' x).setLIntegral_comp_preimage_emb
        (Homeomorph.subLeft x).measurableEmbedding (fun u : ℝ ↦ ENNReal.ofReal (u ^ α)) (Ioo 0 x)
      rw [show (fun y : ℝ ↦ x - y) ⁻¹' Ioo 0 x = Ioo 0 x by ext y; simp [and_comm]] at hc
      rw [← setLIntegral_Ioo_rpow_zero hx.1 hα, ← hc]
      exact setLIntegral_congr_fun measurableSet_Ioo fun _ hy ↦
        by rw [abs_of_pos (sub_pos.mpr hy.2)]
    have hright : ∫⁻ y in Ioo x 1, ENNReal.ofReal (|x - y| ^ α) =
        ENNReal.ofReal ((1 - x) ^ (α + 1) / (α + 1)) := by
      have hc := (measurePreserving_sub_right volume x).setLIntegral_comp_preimage_emb
        (Homeomorph.subRight x).measurableEmbedding (fun u : ℝ ↦ ENNReal.ofReal (u ^ α))
        (Ioo 0 (1 - x))
      rw [show (fun y : ℝ ↦ y - x) ⁻¹' Ioo 0 (1 - x) = Ioo x 1 by ext y; simp] at hc
      rw [← setLIntegral_Ioo_rpow_zero (sub_pos.mpr hx.2) hα, ← hc]
      exact setLIntegral_congr_fun measurableSet_Ioo fun _ hy ↦
        by rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hy.1)]
    have hdisj : Disjoint (Ioo (0 : ℝ) x) (Ioo x 1) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2.le h2.1
    rw [setLIntegral_congr hsplit, lintegral_union measurableSet_Ioo hdisj, hleft, hright,
      ← ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg hx.1.le _) hα1.le)
        (div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _) hα1.le), ← add_div]
    refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hα1.le)
    linarith [Real.rpow_le_one hx.1.le hx.2.le hα1.le,
      Real.rpow_le_one (sub_nonneg.mpr hx.2.le) (by linarith [hx.1]) hα1.le]
  refine (lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioo hinner)).trans_eq ?_
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
    sub_zero, ENNReal.ofReal_one, mul_one]; congr 2; dsimp only [α]; ring

/-- Difference of two `γ`-Hölder paths on `[0, 1]` has finite `γ`-Hölder seminorm on `[0, 1]`. -/
theorem hasFiniteHolder01_sub {γ : ℝ} {h₁ h₂ : ℝ → ℝ}
    (h₁_hol : HasFiniteHolder01 γ h₁) (h₂_hol : HasFiniteHolder01 γ h₂) :
    HasFiniteHolder01 γ (fun t ↦ h₁ t - h₂ t) := by
  obtain ⟨C₁, hC₁, hh₁⟩ := h₁_hol; obtain ⟨C₂, hC₂, hh₂⟩ := h₂_hol
  refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, fun s hs t ht ↦ ?_⟩
  rw [show (h₁ t - h₂ t) - (h₁ s - h₂ s) = (h₁ t - h₁ s) - (h₂ t - h₂ s) by ring]
  exact (abs_sub _ _).trans (by linarith [hh₁ s hs t ht, hh₂ s hs t ht])

/-- Explicit Gagliardo double-`lintegral` bound for `Set.indicator (Set.Icc 0 1) h` when
`0 < H < 1 / 2`, `1 / 2 - H < γ`, `h 0 = 0`, and `HasFiniteHolder01 γ h`. -/
theorem gagliardo_lintegral_le_of_holder0 {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {γ : ℝ} (hγ : 1 / 2 - H < γ) {h : ℝ → ℝ} (hh0 : h 0 = 0) (hh_hol : HasFiniteHolder01 γ h) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal
      ((Set.indicator (Set.Icc (0 : ℝ) 1) h p.1 -
        Set.indicator (Set.Icc (0 : ℝ) 1) h p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))) ≤
      ENNReal.ofReal
        ((2 / (H * (1 - 2 * H)) + 2 / (2 * γ + 2 * H - 1)) * holderSeminorm01 γ h ^ 2) := by
  set L : ℝ := holderSeminorm01 γ h
  have hγ_pos : 0 < γ := by linarith
  let v₁ := indicatorConstLp 2 (measurableSet_Ioc (a := (0 : ℝ)) (b := 1))
    (measure_Ioc_lt_top (μ := (volume : Measure ℝ)) (a := (0 : ℝ)) (b := 1)).ne (1 : ℝ)
  have hv₁_ae : (v₁ : ℝ → ℝ) =ᵐ[volume] Set.indicator (Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) :=
    indicatorConstLp_coeFn
  have hx_ae : ∀ᵐ x : ℝ ∂volume, x ≠ 0 ∧ x ≠ 1 :=
    (by rw [ae_iff]; simp : ∀ᵐ x : ℝ ∂volume, x ≠ 0).and (by rw [ae_iff]; simp)
  let f : ℝ → ℝ := Set.indicator (Icc (0 : ℝ) 1) h
  let U₁ : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (L ^ 2) * ENNReal.ofReal ((v₁ p.1 - v₁ p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))
  let U₂ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (L ^ 2 * |p.1 - p.2| ^ (2 * γ + 2 * H - 2))
  have hcross (x y : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) (hy : y ∉ Icc (0 : ℝ) 1)
      (hvx : v₁ x = 1) (hvy : v₁ y = 0) :
      ENNReal.ofReal ((f x - f y) ^ 2 / |x - y| ^ (2 - 2 * H)) ≤ U₁ (x, y) := by
    dsimp only [U₁]; rw [← ENNReal.ofReal_mul (sq_nonneg L)]; refine ENNReal.ofReal_le_ofReal ?_
    simp only [f, Set.indicator_of_mem (Ioo_subset_Icc_self hx), Set.indicator_of_notMem hy,
      sub_zero, hvx, hvy, one_pow, mul_one_div]
    exact div_le_div_of_nonneg_right
      (sq_abs (h x) ▸ pow_le_pow_left₀ (abs_nonneg _)
        (holder0_abs_le hγ_pos hh0 hh_hol (Ioo_subset_Icc_self hx)) 2)
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hpt_ae : ∀ᵐ p : ℝ × ℝ ∂volume,
      ENNReal.ofReal ((f p.1 - f p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) ≤
        U₁ p + (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator U₂ p := by
    filter_upwards [ae_volume_prod_of_ae_fst' hv₁_ae, ae_volume_prod_of_ae_snd' hv₁_ae,
      ae_volume_prod_of_ae_fst' hx_ae, ae_volume_prod_of_ae_snd' hx_ae]
      with p hp1 hp2 ⟨h10, h11⟩ ⟨h20, h21⟩
    have hsplit (x : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) : x ∈ Ioo (0 : ℝ) 1 ∨ x ∉ Icc (0 : ℝ) 1 :=
      (lt_or_gt_of_ne hx0).elim (fun h ↦ Or.inr fun c ↦ not_lt.mpr c.1 h)
        fun h ↦ (lt_or_gt_of_ne hx1).imp (⟨h, ·⟩) fun h' c ↦ not_lt.mpr c.2 h'
    rcases hsplit p.1 h10 h11 with h1I | h1S <;> rcases hsplit p.2 h20 h21 with h2I | h2S
    · refine le_add_of_nonneg_of_le zero_le ?_
      rw [Set.indicator_of_mem (mk_mem_prod h1I h2I)]; refine ENNReal.ofReal_le_ofReal ?_
      simp only [f, Set.indicator_of_mem (Ioo_subset_Icc_self h1I),
        Set.indicator_of_mem (Ioo_subset_Icc_self h2I)]
      rcases eq_or_ne p.1 p.2 with heq | hne
      · rw [heq, sub_self, sq, mul_zero, zero_div]; positivity
      · have hd : 0 < |p.1 - p.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
        have hsq : (h p.1 - h p.2) ^ 2 ≤ (L * |p.1 - p.2| ^ γ) ^ 2 :=
          sq_abs (h p.1 - h p.2) ▸ pow_le_pow_left₀ (abs_nonneg _)
            (hh_hol.abs_sub_le (Ioo_subset_Icc_self h2I) (Ioo_subset_Icc_self h1I)) 2
        refine (div_le_div_of_nonneg_right hsq (Real.rpow_nonneg hd.le _)).trans_eq ?_
        rw [mul_pow, ← Real.rpow_natCast (|p.1 - p.2| ^ γ) 2, ← Real.rpow_mul hd.le, Nat.cast_ofNat,
          mul_comm γ 2, div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hd.le, ← Real.rpow_add hd]
        congr 2; ring
    · exact le_add_of_le_of_nonneg (hcross p.1 p.2 h1I h2S
        (hp1.trans (Set.indicator_of_mem (Ioo_subset_Ioc_self h1I) _))
        (hp2.trans (Set.indicator_of_notMem (fun h ↦ h2S (Ioc_subset_Icc_self h)) _))) zero_le
    · refine le_add_of_le_of_nonneg ?_ zero_le
      simpa only [U₁, show (f p.1 - f p.2) ^ 2 = (f p.2 - f p.1) ^ 2 by ring,
        show (v₁ p.1 - v₁ p.2) ^ 2 = (v₁ p.2 - v₁ p.1) ^ 2 by ring, abs_sub_comm] using
        hcross p.2 p.1 h2I h1S (hp2.trans (Set.indicator_of_mem (Ioo_subset_Ioc_self h2I) _))
          (hp1.trans (Set.indicator_of_notMem (fun h ↦ h1S (Ioc_subset_Icc_self h)) _))
    · simp [f, Set.indicator_of_notMem h1S, Set.indicator_of_notMem h2S]
  have hU₁_val : ∫⁻ p : ℝ × ℝ, U₁ p = ENNReal.ofReal (L ^ 2 * (2 / (H * (1 - 2 * H)))) := by
    dsimp only [U₁]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ProbabilityTheory.gagliardoLIntegral_eq_double_lintegral H v₁,
      ProbabilityTheory.gagliardoLIntegral_indicatorConstLp_Ioc hH0 hH1 zero_le_one,
      sub_zero, Real.one_rpow, mul_one, ← ENNReal.ofReal_mul (sq_nonneg L)]
  have hU₂_val : ∫⁻ p : ℝ × ℝ, (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator U₂ p ≤
      ENNReal.ofReal (L ^ 2 * (2 / (2 * γ + 2 * H - 1))) := by
    rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    simp_rw [show ∀ p : ℝ × ℝ, U₂ p = ENNReal.ofReal (L ^ 2) *
        ENNReal.ofReal (|p.1 - p.2| ^ (2 * γ + 2 * H - 2))
      from fun p ↦ by dsimp [U₂]; rw [← ENNReal.ofReal_mul (sq_nonneg L)],
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (sq_nonneg L)]
    exact mul_le_mul_of_nonneg_left (setLIntegral_Ioo_symm_abs_rpow_le hγ) zero_le
  have h12 : 0 < 1 - 2 * H := by linarith
  have hden2 : 0 < 2 * γ + 2 * H - 1 := by linarith
  calc (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((f p.1 - f p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)))
      ≤ (∫⁻ p : ℝ × ℝ, U₁ p) + ∫⁻ p : ℝ × ℝ, (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1).indicator U₂ p :=
        (lintegral_mono_ae hpt_ae).trans_eq (lintegral_add_right _
          ((by dsimp [U₂]; fun_prop : Measurable U₂).indicator
            (measurableSet_Ioo.prod measurableSet_Ioo)))
    _ ≤ ENNReal.ofReal (L ^ 2 * (2 / (H * (1 - 2 * H)))) +
          ENNReal.ofReal (L ^ 2 * (2 / (2 * γ + 2 * H - 1))) := add_le_add hU₁_val.le hU₂_val
    _ = ENNReal.ofReal ((2 / (H * (1 - 2 * H)) + 2 / (2 * γ + 2 * H - 1)) * L ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

/-- Finiteness of the Gagliardo double `lintegral` of `Set.indicator (Set.Icc 0 1) h` for any
`γ`-Hölder function `h` on `[0, 1]` with `h 0 = 0` and `γ > 1 / 2 - H`. -/
theorem gagliardo_lintegral_lt_top_of_holder0 {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {γ : ℝ} (hγ : 1 / 2 - H < γ) {h : ℝ → ℝ} (hh0 : h 0 = 0) (hh_hol : HasFiniteHolder01 γ h) :
    (∫⁻ p : ℝ × ℝ, ENNReal.ofReal
      ((Set.indicator (Set.Icc (0 : ℝ) 1) h p.1 -
        Set.indicator (Set.Icc (0 : ℝ) 1) h p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H))) < ⊤ :=
  (gagliardo_lintegral_le_of_holder0 hH0 hH1 hγ hh0 hh_hol).trans_lt ENNReal.ofReal_lt_top

private lemma memLp_indicator_Icc_of_continuousOn {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) :
    MemLp (Set.indicator (Set.Icc (0 : ℝ) 1) h) 2 (volume : Measure ℝ) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.bddAbove_image hh_cont.norm
  refine (memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (max M₀ 0)
    (Or.inr (measure_Icc_lt_top (μ := (volume : Measure ℝ)) (a := 0) (b := 1)).ne)).mono
    ((aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr
      (hh_cont.aestronglyMeasurable measurableSet_Icc)) (.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
  · have h1 : |h t| ≤ M₀ := by simpa [Real.norm_eq_abs] using hM₀ ⟨t, ht, rfl⟩
    simp [Set.indicator_of_mem ht, Real.norm_eq_abs,
      (h1.trans (le_max_left M₀ 0)).trans (le_abs_self _)]
  · simp [Set.indicator_of_notMem ht]

/-- Embed a continuous `γ`-Hölder path `h : ℝ → ℝ` with `h 0 = 0` (`γ > 1 / 2 - H`) into
`ProbabilityTheory.FbmSobolevSpace H hH0 hH1`. -/
noncomputable def holderToFbmSobolev {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {γ : ℝ} (hγ : 1 / 2 - H < γ) {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1))
    (hh0 : h 0 = 0) (hh_hol : HasFiniteHolder01 γ h) :
    ProbabilityTheory.FbmSobolevSpace H hH0 hH1 :=
  ProbabilityTheory.FbmSobolevSpace.ofFunction hH0 hH1 (memLp_indicator_Icc_of_continuousOn hh_cont)
    (gagliardo_lintegral_lt_top_of_holder0 hH0 hH1 hγ hh0 hh_hol).ne

/-- Almost-everywhere `L²` characterization of `holderToFbmSobolev`. -/
theorem holderToFbmSobolev_toLp_ae {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {γ : ℝ} (hγ : 1 / 2 - H < γ) {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1))
    (hh0 : h 0 = 0) (hh_hol : HasFiniteHolder01 γ h) :
    (holderToFbmSobolev hH0 hH1 hγ hh_cont hh0 hh_hol).toLp =ᵐ[volume]
      Set.indicator (Set.Icc (0 : ℝ) 1) h :=
  ProbabilityTheory.FbmSobolevSpace.ofFunction_toLp_ae hH0 hH1
    (memLp_indicator_Icc_of_continuousOn hh_cont)
    (gagliardo_lintegral_lt_top_of_holder0 hH0 hH1 hγ hh0 hh_hol).ne

/-- Subtraction compatibility of `holderToFbmSobolev`. -/
theorem holderToFbmSobolev_sub {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {γ : ℝ} (hγ : 1 / 2 - H < γ) {h₁ h₂ : ℝ → ℝ}
    (h₁_cont : ContinuousOn h₁ (Set.Icc (0 : ℝ) 1))
    (h₂_cont : ContinuousOn h₂ (Set.Icc (0 : ℝ) 1)) (h₁_0 : h₁ 0 = 0) (h₂_0 : h₂ 0 = 0)
    (h₁_hol : HasFiniteHolder01 γ h₁) (h₂_hol : HasFiniteHolder01 γ h₂) :
    holderToFbmSobolev hH0 hH1 hγ h₁_cont h₁_0 h₁_hol -
        holderToFbmSobolev hH0 hH1 hγ h₂_cont h₂_0 h₂_hol =
      holderToFbmSobolev hH0 hH1 hγ (h₁_cont.sub h₂_cont)
        (by simp [h₁_0, h₂_0]) (hasFiniteHolder01_sub h₁_hol h₂_hol) := by
  refine ProbabilityTheory.FbmSobolevSpace.ext_toLp (Lp.ext ?_)
  filter_upwards [Lp.coeFn_sub (holderToFbmSobolev hH0 hH1 hγ h₁_cont h₁_0 h₁_hol).toLp
      (holderToFbmSobolev hH0 hH1 hγ h₂_cont h₂_0 h₂_hol).toLp,
    holderToFbmSobolev_toLp_ae hH0 hH1 hγ h₁_cont h₁_0 h₁_hol,
    holderToFbmSobolev_toLp_ae hH0 hH1 hγ h₂_cont h₂_0 h₂_hol,
    holderToFbmSobolev_toLp_ae hH0 hH1 hγ (h₁_cont.sub h₂_cont)
      (by simp [h₁_0, h₂_0]) (hasFiniteHolder01_sub h₁_hol h₂_hol)] with t hsub h1 h2 h12
  rw [ProbabilityTheory.FbmSobolevSpace.toLp_sub, hsub, Pi.sub_apply, h1, h2, h12]
  by_cases ht : t ∈ Set.Icc (0 : ℝ) 1 <;> simp [ht]

/-- **Lemma `\label{lem:HolEmb}`**: for `0 < H < 1 / 2` and `γ > 1 / 2 - H`, there exists `C > 0`
depending only on `H` and `γ` such that `‖holderToFbmSobolev ...‖ ≤ C * holderSeminorm01 γ h` for
all continuous `γ`-Hölder paths `h` on `[0, 1]` with `h 0 = 0`. -/
theorem holder_continuous_embedding_fbmSobolev {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {γ : ℝ} (hγ : 1 / 2 - H < γ) :
    ∃ C > 0, ∀ (h : ℝ → ℝ) (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1))
      (hh0 : h 0 = 0) (hh_hol : HasFiniteHolder01 γ h),
      ‖holderToFbmSobolev hH0 hH1 hγ hh_cont hh0 hh_hol‖ ≤ C * holderSeminorm01 γ h := by
  have h12 : 0 < 1 - 2 * H := by linarith
  have hden2 : 0 < 2 * γ + 2 * H - 1 := by linarith
  set Csq : ℝ := 1 + H * (1 - 2 * H) / (2 * γ + 2 * H - 1)
  have hCsq : 0 < Csq := add_pos zero_lt_one (div_pos (mul_pos hH0 h12) hden2)
  refine ⟨Real.sqrt Csq, Real.sqrt_pos.mpr hCsq, fun h hh_cont hh0 hh_hol ↦ ?_⟩
  let u := holderToFbmSobolev hH0 hH1 hγ hh_cont hh0 hh_hol
  have hae := holderToFbmSobolev_toLp_ae hH0 hH1 hγ hh_cont hh0 hh_hol
  have hcongr : (∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((u.toLp p.1 - u.toLp p.2) ^ 2 /
        |p.1 - p.2| ^ (2 - 2 * H))) =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((Set.indicator (Set.Icc (0 : ℝ) 1) h p.1 -
        Set.indicator (Set.Icc (0 : ℝ) 1) h p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) :=
    lintegral_congr_ae <| by
      filter_upwards [ae_volume_prod_of_ae_fst' hae, ae_volume_prod_of_ae_snd' hae] with p h1 h2
      rw [h1, h2]
  have hle : ENNReal.ofReal (‖u‖ ^ 2) ≤ ENNReal.ofReal (H * (1 - 2 * H) / 2) * ENNReal.ofReal
      ((2 / (H * (1 - 2 * H)) + 2 / (2 * γ + 2 * H - 1)) * holderSeminorm01 γ h ^ 2) := by
    rw [ProbabilityTheory.FbmSobolevSpace.norm_sq_eq_double_integral,
      ENNReal.ofReal_mul (by positivity), ofReal_integral_eq_lintegral_ofReal
        (ProbabilityTheory.FbmSobolevSpace.integrable_gagliardo_kernel u)
        (.of_forall fun _ ↦ by positivity), hcongr]
    exact mul_le_mul_of_nonneg_left
      (gagliardo_lintegral_le_of_holder0 hH0 hH1 hγ hh0 hh_hol) zero_le
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hle
  have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt Csq * holderSeminorm01 γ h) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hCsq.le]; refine hle.trans_eq ?_
    have h1 : H * (1 - 2 * H) / 2 * (2 / (H * (1 - 2 * H)) + 2 / (2 * γ + 2 * H - 1)) = Csq := by
      dsimp only [Csq]; rw [mul_add, show H * (1 - 2 * H) / 2 * (2 / (H * (1 - 2 * H))) = 1 by
        field_simp [mul_ne_zero hH0.ne' h12.ne']; exact div_self (by linarith)]; ring
    rw [← mul_assoc, h1]
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (holderSeminorm01_nonneg γ h))

/-- Difference form of Lemma `\label{lem:HolEmb}`:
`‖holderToFbmSobolev h₁ - holderToFbmSobolev h₂‖ ≤ C * holderSeminorm01 γ (h₁ - h₂)`. -/
theorem norm_holderToFbmSobolev_sub_le {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    {γ : ℝ} (hγ : 1 / 2 - H < γ) :
    ∃ C > 0, ∀ (h₁ h₂ : ℝ → ℝ)
      (h₁_cont : ContinuousOn h₁ (Set.Icc (0 : ℝ) 1))
      (h₂_cont : ContinuousOn h₂ (Set.Icc (0 : ℝ) 1)) (h₁_0 : h₁ 0 = 0) (h₂_0 : h₂ 0 = 0)
      (h₁_hol : HasFiniteHolder01 γ h₁) (h₂_hol : HasFiniteHolder01 γ h₂),
      ‖holderToFbmSobolev hH0 hH1 hγ h₁_cont h₁_0 h₁_hol -
        holderToFbmSobolev hH0 hH1 hγ h₂_cont h₂_0 h₂_hol‖ ≤
        C * holderSeminorm01 γ (fun t ↦ h₁ t - h₂ t) := by
  obtain ⟨C, hC, hbound⟩ := holder_continuous_embedding_fbmSobolev hH0 hH1 hγ
  exact ⟨C, hC, fun h₁ h₂ h₁_cont h₂_cont h₁_0 h₂_0 h₁_hol h₂_hol ↦ by
    rw [holderToFbmSobolev_sub]
    exact hbound (fun t ↦ h₁ t - h₂ t) (h₁_cont.sub h₂_cont) (by simp [h₁_0, h₂_0])
      (hasFiniteHolder01_sub h₁_hol h₂_hol)⟩

end SobolevHolderEmbedding

/-! ### Fractional-derivative `A + B₁ + B₂` estimates (`main.tex` lines 451–488) -/

section FractionalDerivativeBounds

private abbrev triIoo : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.2 ∈ Ioo p.1 1}

private lemma rpow_cancel_sq {t H : ℝ} (ht : 0 < t) :
    t ^ (1 - 2 * H) * (t ^ (H - 1 / 2)) ^ 2 = 1 := by
  rw [← Real.rpow_natCast (t ^ (H - 1 / 2)) 2, ← Real.rpow_mul ht.le, ← Real.rpow_add ht,
    show (1 - 2 * H) + (H - 1 / 2) * (2 : ℕ) = 0 by push_cast; ring, Real.rpow_zero]

private lemma aestronglyMeasurable_Ioo_right_integral {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F triIoo) :
    AEStronglyMeasurable (fun t : ℝ ↦ ∫ s in Ioo t 1, F (t, s))
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hT_meas : MeasurableSet triIoo := (measurableSet_Ioo.preimage measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_Iio.preimage measurable_snd))
  have haesm : AEStronglyMeasurable (triIoo.indicator F) (volume : Measure (ℝ × ℝ)) :=
    (aestronglyMeasurable_indicator_iff hT_meas).mpr (hF.aestronglyMeasurable hT_meas)
  refine ((Measure.volume_eq_prod ℝ ℝ ▸ haesm).integral_prod_right'.mono_measure
    Measure.restrict_le_self).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [show (fun s : ℝ ↦ triIoo.indicator F (t, s)) = (Ioo t 1).indicator (fun s ↦ F (t, s)) by
    ext s; simp only [Set.indicator_apply, show ((t, s) ∈ triIoo ↔ s ∈ Ioo t 1) from
      ⟨fun h ↦ h.2, fun h ↦ ⟨ht, h⟩⟩], integral_indicator measurableSet_Ioo]

private lemma continuousOn_Ioo_tri_div {N : ℝ × ℝ → ℝ} (H : ℝ) (hN : ContinuousOn N triIoo) :
    ContinuousOn (fun p : ℝ × ℝ ↦ N p / (p.2 - p.1) ^ (3 / 2 - H)) triIoo :=
  hN.div ((continuousOn_snd.sub continuousOn_fst).rpow_const fun _ hp ↦
    Or.inl (sub_pos.mpr hp.2.1).ne')
    fun _ (hp : _ ∈ triIoo) ↦ (Real.rpow_pos_of_pos (sub_pos.mpr hp.2.1) _).ne'

private lemma integrableOn_and_integral_Ioo_sub_rpow {a b p : ℝ} (hab : a < b) (hp : -1 < p) :
    IntegrableOn (fun s : ℝ ↦ (s - a) ^ p) (Ioo a b) ∧
      ∫ s in Ioo a b, (s - a) ^ p = (b - a) ^ (p + 1) / (p + 1) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have h1 := ((measurePreserving_sub_right (volume : Measure ℝ) a).integrableOn_comp_preimage
    (Homeomorph.subRight a).measurableEmbedding).mpr
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hba).mpr hp)
  rw [show (fun s : ℝ ↦ s - a) ⁻¹' Ioo 0 (b - a) = Ioo a b by ext s; simp] at h1
  refine ⟨h1, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
    intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ p) a, sub_self,
    intervalIntegral.integral_of_le hba.le, integral_Ioc_eq_integral_Ioo,
    setIntegral_Ioo_rpow_zero hba hp]

private lemma fractionalDeriv_outer_bound {H : ℝ} {F : ℝ × ℝ → ℝ} {C : ℝ}
    (hF : ContinuousOn F triIoo)
    (hinner : ∀ t ∈ Ioo (0 : ℝ) 1, |∫ s in Ioo t 1, F (t, s)| ≤ C * t ^ (H - 1 / 2)) :
    IntegrableOn (fun t : ℝ ↦ t ^ (1 - 2 * H) * (∫ s in Ioo t 1, F (t, s)) ^ 2)
        (Ioo (0 : ℝ) 1) ∧
      ∫ t in Ioo (0 : ℝ) 1, t ^ (1 - 2 * H) * (∫ s in Ioo t 1, F (t, s)) ^ 2 ≤ C ^ 2 := by
  have hpt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      t ^ (1 - 2 * H) * (∫ s in Ioo t 1, F (t, s)) ^ 2 ≤ C ^ 2 := by
    have hsq : (∫ s in Ioo t 1, F (t, s)) ^ 2 ≤ (C * t ^ (H - 1 / 2)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hinner t ht) 2
    calc t ^ (1 - 2 * H) * (∫ s in Ioo t 1, F (t, s)) ^ 2
        ≤ C ^ 2 * (t ^ (1 - 2 * H) * (t ^ (H - 1 / 2)) ^ 2) := by
          linarith [mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg ht.1.le (1 - 2 * H))]
      _ = C ^ 2 := by rw [rpow_cancel_sq ht.1, mul_one]
  have hf_int : IntegrableOn (fun t : ℝ ↦ t ^ (1 - 2 * H) * (∫ s in Ioo t 1, F (t, s)) ^ 2)
      (Ioo (0 : ℝ) 1) := (integrableOn_const (C := C ^ 2) (hs := measure_Ioo_lt_top.ne)).mono'
    (((measurable_id.pow_const (1 - 2 * H)).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self).mul ((aestronglyMeasurable_Ioo_right_integral hF).pow 2))
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (sq_nonneg _))]
      exact hpt t ht)
  refine ⟨hf_int, (setIntegral_mono_on hf_int (integrableOn_const (C := C ^ 2)
    (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo hpt).trans_eq (by simp [Measure.real])⟩

private lemma fractionalDeriv_A_est {H γ : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hγ : 1 / 2 - H < γ) {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Icc (0 : ℝ) 1))
    (hh0 : h 0 = 0) (hh_hol : HasFiniteHolder01 γ h) :
    IntegrableOn (fun t : ℝ ↦ (h t) ^ 2 / (1 - t) ^ (1 - 2 * H)) (Ioo (0 : ℝ) 1) ∧
      ∫ t in Ioo (0 : ℝ) 1, (h t) ^ 2 / (1 - t) ^ (1 - 2 * H) ≤
        (1 / (2 * H)) * holderSeminorm01 γ h ^ 2 := by
  set L : ℝ := holderSeminorm01 γ h; have hp : -1 < 2 * H - 1 := by linarith
  have hpt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      (h t) ^ 2 / (1 - t) ^ (1 - 2 * H) ≤ L ^ 2 * (1 - t) ^ (2 * H - 1) := by
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hsq : (h t) ^ 2 ≤ L ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (holder0_abs_le (by linarith) hh0 hh_hol (Ioo_subset_Icc_self ht)) 2
    refine (div_le_div_of_nonneg_right hsq (Real.rpow_nonneg h1t.le _)).trans_eq ?_
    rw [div_eq_mul_inv, ← Real.rpow_neg h1t.le]; congr 2; ring
  have hsub1 : IntegrableOn (fun t : ℝ ↦ (1 - t) ^ (2 * H - 1)) (Ioo (0 : ℝ) 1) := by
    have h1 := ((measurePreserving_sub_left' 1).integrableOn_comp_preimage
      (Homeomorph.subLeft 1).measurableEmbedding).mpr
      ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mpr hp)
    rwa [show (fun t : ℝ ↦ 1 - t) ⁻¹' Ioo 0 1 = Ioo 0 1 by ext t; simp] at h1
  have hint : IntegrableOn (fun t : ℝ ↦ (h t) ^ 2 / (1 - t) ^ (1 - 2 * H)) (Ioo (0 : ℝ) 1) :=
    (hsub1.const_mul (L ^ 2)).mono'
      ((((hh_cont.mono Ioo_subset_Icc_self).pow 2).div
        ((continuousOn_const.sub continuousOn_id).rpow_const fun _ _ ↦ Or.inr (by linarith))
        fun _ (ht : _ ∈ Ioo (0 : ℝ) 1) ↦ (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _).ne')
        |>.aestronglyMeasurable measurableSet_Ioo)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _)
          (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _))]; exact hpt t ht)
  refine ⟨hint, (setIntegral_mono_on hint (hsub1.const_mul (L ^ 2))
    measurableSet_Ioo hpt).trans_eq ?_⟩
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    zero_le_one, intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (2 * H - 1)) 1,
    sub_self, sub_zero, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, setIntegral_Ioo_rpow_zero one_pos hp, Real.one_rpow,
    show 2 * H - 1 + 1 = 2 * H by ring]; ring

/-- Bound on the boundary term `A` in Lemma `\label{lem:HolEmb}`:
`∫_{t ∈ (0, 1)} h_t^2 / (1 - t)^(1 - 2H) dt ≤ C ‖h‖_γ^2`. -/
theorem fractionalDeriv_A_bound {H γ : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (hγ : 1 / 2 - H < γ) :
    ∃ C > 0, ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc (0 : ℝ) 1) → h 0 = 0 →
      HasFiniteHolder01 γ h →
      ∫ t in Set.Ioo (0 : ℝ) 1, (h t) ^ 2 / (1 - t) ^ (1 - 2 * H) ≤
        C * holderSeminorm01 γ h ^ 2 :=
  ⟨1 / (2 * H), by positivity, fun _ hh_cont hh0 hh_hol ↦
    (fractionalDeriv_A_est hH0 hH1 hγ hh_cont hh0 hh_hol).2⟩

private lemma fractionalDeriv_B1_F_cont {H : ℝ} {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Icc 0 1)) :
    ContinuousOn
      (fun p : ℝ × ℝ ↦ p.1 ^ (H - 1 / 2) * (h p.1 - h p.2) / (p.2 - p.1) ^ (3 / 2 - H)) triIoo :=
  continuousOn_Ioo_tri_div H <|
    (continuousOn_fst.rpow_const fun _ (hp : _ ∈ triIoo) ↦ Or.inl hp.1.1.ne').mul
      ((hh_cont.comp continuousOn_fst fun _ (hp : _ ∈ triIoo) ↦ Ioo_subset_Icc_self hp.1).sub
        (hh_cont.comp continuousOn_snd fun _ (hp : _ ∈ triIoo) ↦
          ⟨(hp.1.1.trans hp.2.1).le, hp.2.2.le⟩))

private lemma fractionalDeriv_B1_inner_bound {H γ : ℝ} (hγ : 1 / 2 - H < γ)
    {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) (hh_hol : HasFiniteHolder01 γ h)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun s ↦ t ^ (H - 1 / 2) * (h t - h s) / (s - t) ^ (3 / 2 - H)) (Ioo t 1) ∧
      |∫ s in Ioo t 1, t ^ (H - 1 / 2) * (h t - h s) / (s - t) ^ (3 / 2 - H)| ≤
        (holderSeminorm01 γ h / (γ + H - 1 / 2)) * t ^ (H - 1 / 2) := by
  set L : ℝ := holderSeminorm01 γ h; have hp1 : 0 < γ + H - 1 / 2 := by linarith
  obtain ⟨hsub_int, hsub_val⟩ :=
    integrableOn_and_integral_Ioo_sub_rpow (p := γ + H - 3 / 2) ht.2 (by linarith)
  have hdom := hsub_int.const_mul (L * t ^ (H - 1 / 2))
  have hpt (s : ℝ) (hs : s ∈ Ioo t 1) :
      ‖t ^ (H - 1 / 2) * (h t - h s) / (s - t) ^ (3 / 2 - H)‖ ≤
        L * t ^ (H - 1 / 2) * (s - t) ^ (γ + H - 3 / 2) := by
    have hst : 0 < s - t := sub_pos.mpr hs.1
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le _),
      abs_of_pos (Real.rpow_pos_of_pos hst _)]
    have hinc := hh_hol.abs_sub_le (Ioo_subset_Icc_self ht) ⟨(ht.1.trans hs.1).le, hs.2.le⟩
    rw [abs_of_pos hst, abs_sub_comm] at hinc
    calc t ^ (H - 1 / 2) * |h t - h s| / (s - t) ^ (3 / 2 - H)
        ≤ L * t ^ (H - 1 / 2) * ((s - t) ^ γ / (s - t) ^ (3 / 2 - H)) :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinc (Real.rpow_nonneg ht.1.le _))
            (Real.rpow_nonneg hst.le _)).trans_eq (by ring)
      _ = L * t ^ (H - 1 / 2) * (s - t) ^ (γ + H - 3 / 2) := by
          rw [← Real.rpow_sub hst]; congr 2; ring
  have hint := hdom.mono'
    (((fractionalDeriv_B1_F_cont hh_cont).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ (hs : _ ∈ Ioo t 1) ↦ ⟨ht, hs⟩).aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo hpt)
  refine ⟨hint, (((norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on hint.norm hdom measurableSet_Ioo hpt)).trans_eq ?_).trans
    (mul_le_of_le_one_right (mul_nonneg (div_nonneg (holderSeminorm01_nonneg γ h) hp1.le)
      (Real.rpow_nonneg ht.1.le _))
      (Real.rpow_le_one (sub_nonneg.mpr ht.2.le) (by linarith [ht.1]) hp1.le))⟩
  rw [integral_const_mul, hsub_val, show γ + H - 3 / 2 + 1 = γ + H - 1 / 2 by ring]; ring

private lemma fractionalDeriv_B1_est {H γ : ℝ} (hγ : 1 / 2 - H < γ) {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1)) (hh_hol : HasFiniteHolder01 γ h) :
    IntegrableOn (fun t : ℝ ↦ t ^ (1 - 2 * H) *
        (∫ s in Set.Ioo t 1, t ^ (H - 1 / 2) * (h t - h s) / (s - t) ^ (3 / 2 - H)) ^ 2)
        (Ioo (0 : ℝ) 1) ∧
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (1 - 2 * H) *
        (∫ s in Set.Ioo t 1, t ^ (H - 1 / 2) * (h t - h s) / (s - t) ^ (3 / 2 - H)) ^ 2 ≤
        (1 / (γ + H - 1 / 2)) ^ 2 * holderSeminorm01 γ h ^ 2 := by
  have h := fractionalDeriv_outer_bound (C := holderSeminorm01 γ h / (γ + H - 1 / 2))
    (fractionalDeriv_B1_F_cont hh_cont)
    (fun t ht ↦ (fractionalDeriv_B1_inner_bound hγ hh_cont hh_hol ht).2)
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

/-- Bound on the `B₁` integral in Lemma `\label{lem:HolEmb}`:
`∫_{t ∈ (0, 1)} t^(1 - 2H) (∫_{s ∈ (t, 1)} t^(H - 1/2)(h_t - h_s)/(s - t)^(3/2 - H) ds)^2 dt
 ≤ C ‖h‖_γ^2`. -/
theorem fractionalDeriv_B1_bound {H γ : ℝ} (hγ : 1 / 2 - H < γ) :
    ∃ C > 0, ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc (0 : ℝ) 1) → HasFiniteHolder01 γ h →
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (1 - 2 * H) *
        (∫ s in Set.Ioo t 1, t ^ (H - 1 / 2) * (h t - h s) / (s - t) ^ (3 / 2 - H)) ^ 2 ≤
        C * holderSeminorm01 γ h ^ 2 := by
  have hp1 : 0 < γ + H - 1 / 2 := by linarith
  exact ⟨(1 / (γ + H - 1 / 2)) ^ 2, by positivity, fun _ hh_cont hh_hol ↦
    (fractionalDeriv_B1_est hγ hh_cont hh_hol).2⟩

private lemma one_sub_rpow_neg_le {q ρ : ℝ} (hq : 0 ≤ q) (hρ : 1 ≤ ρ) :
    1 - ρ ^ (-q) ≤ q * (ρ - 1) := by
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (s := Ici (1 : ℝ))
    (f := fun x : ℝ ↦ x ^ (-q)) (C := q) (fun _ hx ↦
      (Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le zero_lt_one hx).ne')).differentiableAt)
    (fun x hx ↦ by
      have hx0 : 0 < x := lt_of_lt_of_le zero_lt_one hx
      rw [(Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).deriv, Real.norm_eq_abs, abs_mul,
        abs_neg, abs_of_nonneg hq, abs_of_nonneg (Real.rpow_nonneg hx0.le _)]
      exact mul_le_of_le_one_right hq (Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)))
    (convex_Ici 1) le_rfl hρ
  rwa [Real.one_rpow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hρ),
    abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (Real.rpow_le_one_of_one_le_of_nonpos hρ (by linarith)))] at hlip

private lemma B2_kernel_bound {H γ ρ : ℝ} (hH1 : H < 1 / 2) (hγ : 1 / 2 - H < γ) (hρ : 1 < ρ) :
    (1 - ρ ^ (H - 1 / 2)) * ρ ^ γ / (ρ - 1) ^ (3 / 2 - H) ≤
      (Ioc (1 : ℝ) 2).indicator
        (fun r ↦ (1 / 2 - H) * (2 : ℝ) ^ γ * (r - 1) ^ (H - 1 / 2)) ρ +
        (2 : ℝ) ^ (3 / 2 - H) * ρ ^ (γ + H - 3 / 2) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ; have hρ1 : 0 < ρ - 1 := sub_pos.mpr hρ
  have hγ_pos : 0 < γ := by linarith
  by_cases hρ2 : ρ ≤ 2
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [Set.indicator_of_mem (show ρ ∈ Ioc (1 : ℝ) 2 from ⟨hρ, hρ2⟩)]
    have h1 : 1 - ρ ^ (H - 1 / 2) ≤ (1 / 2 - H) * (ρ - 1) := by
      simpa only [neg_sub] using one_sub_rpow_neg_le (q := 1 / 2 - H) (by linarith) hρ.le
    calc (1 - ρ ^ (H - 1 / 2)) * ρ ^ γ / (ρ - 1) ^ (3 / 2 - H)
        ≤ (1 / 2 - H) * (2 : ℝ) ^ γ * ((ρ - 1) ^ (1 : ℝ) / (ρ - 1) ^ (3 / 2 - H)) := by
          rw [Real.rpow_one]; exact (div_le_div_of_nonneg_right (mul_le_mul h1
            (Real.rpow_le_rpow hρ0.le hρ2 hγ_pos.le) (Real.rpow_nonneg hρ0.le _) (by positivity))
            (Real.rpow_nonneg hρ1.le _)).trans_eq (by ring)
      _ = (1 / 2 - H) * (2 : ℝ) ^ γ * (ρ - 1) ^ (H - 1 / 2) := by
          rw [← Real.rpow_sub hρ1, show (1 : ℝ) - (3 / 2 - H) = H - 1 / 2 by ring]
  · refine le_add_of_nonneg_of_le (Set.indicator_apply_nonneg fun (hr : ρ ∈ Ioc (1 : ℝ) 2) ↦
        mul_nonneg (by positivity) (Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _)) ?_
    have h1 : 1 - ρ ^ (H - 1 / 2) ≤ 1 := by linarith [Real.rpow_nonneg hρ0.le (H - 1 / 2)]
    have hden : (ρ / 2) ^ (3 / 2 - H) ≤ (ρ - 1) ^ (3 / 2 - H) :=
      Real.rpow_le_rpow (by positivity) (by linarith [not_le.mp hρ2]) (by linarith)
    calc (1 - ρ ^ (H - 1 / 2)) * ρ ^ γ / (ρ - 1) ^ (3 / 2 - H)
        ≤ ρ ^ γ / (ρ / 2) ^ (3 / 2 - H) :=
          (div_le_div_of_nonneg_right (mul_le_of_le_one_left (Real.rpow_nonneg hρ0.le _) h1)
            (Real.rpow_nonneg hρ1.le _)).trans (div_le_div_of_nonneg_left
              (Real.rpow_nonneg hρ0.le _) (Real.rpow_pos_of_pos (by positivity) _) hden)
      _ = (2 : ℝ) ^ (3 / 2 - H) * ρ ^ (γ + H - 3 / 2) := by
          rw [Real.div_rpow hρ0.le zero_le_two, div_div_eq_mul_div, mul_comm _ ((2 : ℝ) ^ _),
            mul_div_assoc, ← Real.rpow_sub hρ0]; congr 2; ring

private noncomputable def b2Const (H γ : ℝ) : ℝ :=
  (1 / 2 - H) * (2 : ℝ) ^ γ / (H + 1 / 2) + (2 : ℝ) ^ (3 / 2 - H) / (γ + H - 1 / 2)

private lemma b2Const_pos {H γ : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) (hγ : 1 / 2 - H < γ) :
    0 < b2Const H γ :=
  add_pos (div_pos (mul_pos (by linarith) (by positivity)) (by linarith))
    (div_pos (by positivity) (by linarith))

private lemma integrable_and_integral_B2_near {H γ : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2) :
    let K₁ : ℝ → ℝ :=
      (Ioc (1 : ℝ) 2).indicator (fun r ↦ (1 / 2 - H) * (2 : ℝ) ^ γ * (r - 1) ^ (H - 1 / 2))
    Integrable K₁ volume ∧ ∫ r, K₁ r = (1 / 2 - H) * (2 : ℝ) ^ γ / (H + 1 / 2) := by
  intro K₁; obtain ⟨hIoo, hval⟩ :=
    integrableOn_and_integral_Ioo_sub_rpow (p := H - 1 / 2) (one_lt_two (α := ℝ)) (by linarith)
  refine ⟨(integrable_indicator_iff measurableSet_Ioc).mpr
    ((hIoo.congr_set_ae Ioo_ae_eq_Ioc.symm).const_mul _), ?_⟩
  rw [integral_indicator measurableSet_Ioc, integral_const_mul, integral_Ioc_eq_integral_Ioo,
    hval, show (2 : ℝ) - 1 = 1 by norm_num, Real.one_rpow,
    show H - 1 / 2 + 1 = H + 1 / 2 by ring]; ring

private lemma fractionalDeriv_B2_F_cont {H : ℝ} {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Icc 0 1)) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      (p.1 ^ (H - 1 / 2) - p.2 ^ (H - 1 / 2)) * (h p.2 - h 0) / (p.2 - p.1) ^ (3 / 2 - H))
      triIoo :=
  continuousOn_Ioo_tri_div H <|
    ((continuousOn_fst.rpow_const fun _ (hp : _ ∈ triIoo) ↦ Or.inl hp.1.1.ne').sub
      (continuousOn_snd.rpow_const fun _ (hp : _ ∈ triIoo) ↦
        Or.inl (hp.1.1.trans hp.2.1).ne')).mul
      ((hh_cont.comp continuousOn_snd fun _ (hp : _ ∈ triIoo) ↦
        ⟨(hp.1.1.trans hp.2.1).le, hp.2.2.le⟩).sub continuousOn_const)

private lemma fractionalDeriv_B2_inner_bound {H γ : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hγ : 1 / 2 - H < γ) {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1))
    (hh_hol : HasFiniteHolder01 γ h) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun s ↦
        (t ^ (H - 1 / 2) - s ^ (H - 1 / 2)) * (h s - h 0) / (s - t) ^ (3 / 2 - H)) (Ioo t 1) ∧
      |∫ s in Ioo t 1,
          (t ^ (H - 1 / 2) - s ^ (H - 1 / 2)) * (h s - h 0) / (s - t) ^ (3 / 2 - H)| ≤
        b2Const H γ * holderSeminorm01 γ h * t ^ (H - 1 / 2) := by
  set L : ℝ := holderSeminorm01 γ h; have hL : 0 ≤ L := holderSeminorm01_nonneg γ h
  have hp_far : -1 < γ + H - 3 / 2 := by linarith
  have hp1_far : 0 < γ + H - 1 / 2 := by linarith
  have h1_lt : 1 < 1 / t := (one_lt_div ht.1).mpr ht.2
  let K₁ : ℝ → ℝ :=
    (Ioc (1 : ℝ) 2).indicator (fun r ↦ (1 / 2 - H) * (2 : ℝ) ^ γ * (r - 1) ^ (H - 1 / 2))
  let K₂ : ℝ → ℝ := fun ρ ↦ (2 : ℝ) ^ (3 / 2 - H) * ρ ^ (γ + H - 3 / 2)
  let K : ℝ → ℝ := fun ρ ↦ K₁ ρ + K₂ ρ
  obtain ⟨hK₁_full, hK₁_val⟩ := integrable_and_integral_B2_near (γ := γ) hH0 hH1
  have hK₂_int : IntegrableOn K₂ (Ioo (1 : ℝ) (1 / t)) :=
    (((intervalIntegral.integrableOn_Ioo_rpow_iff (one_div_pos.mpr ht.1)).mpr hp_far).mono_set
      (Ioo_subset_Ioo_left zero_le_one)).const_mul _
  have hK_ii : IntervalIntegrable K volume 1 (1 / t) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h1_lt.le).mpr
      ((hK₁_full.integrableOn.add hK₂_int).congr_set_ae Ioo_ae_eq_Ioc.symm)
  have hKs_ii : IntervalIntegrable (fun s : ℝ ↦ K (t⁻¹ * s)) volume t 1 := by
    simpa [one_div, div_inv_eq_mul, inv_mul_cancel₀ ht.1.ne', mul_one] using
      hK_ii.comp_mul_left (c := t⁻¹) eNorm_ne_top eNorm_ne_top
  have hG_int : IntegrableOn (fun s : ℝ ↦ L * t ^ (2 * H + γ - 2) * K (t⁻¹ * s)) (Ioo t 1) :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.2.le).mp hKs_ii).mono_set
      Ioo_subset_Ioc_self).const_mul _
  have hpt (s : ℝ) (hs : s ∈ Ioo t 1) :
      ‖(t ^ (H - 1 / 2) - s ^ (H - 1 / 2)) * (h s - h 0) / (s - t) ^ (3 / 2 - H)‖ ≤
        L * t ^ (2 * H + γ - 2) * K (t⁻¹ * s) := by
    have hs0 : 0 < s := ht.1.trans hs.1; have hst : 0 < s - t := sub_pos.mpr hs.1
    set ρ : ℝ := t⁻¹ * s
    have hρ : 1 < ρ := by dsimp [ρ]; rw [inv_mul_eq_div, one_lt_div ht.1]; exact hs.1
    have hpow_le : s ^ (H - 1 / 2) ≤ t ^ (H - 1 / 2) :=
      Real.rpow_le_rpow_of_nonpos ht.1 hs.1.le (by linarith)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sub_nonneg.mpr hpow_le),
      abs_of_pos (Real.rpow_pos_of_pos hst _)]
    have hinc := hh_hol.abs_sub_le ⟨le_rfl, zero_le_one⟩ ⟨hs0.le, hs.2.le⟩
    rw [sub_zero, abs_of_pos hs0] at hinc
    have hfactor : (t ^ (H - 1 / 2) - s ^ (H - 1 / 2)) * (L * s ^ γ) / (s - t) ^ (3 / 2 - H) =
        L * t ^ (2 * H + γ - 2) * ((1 - ρ ^ (H - 1 / 2)) * ρ ^ γ / (ρ - 1) ^ (3 / 2 - H)) := by
      rw [show s = t * ρ by dsimp [ρ]; field_simp [ht.1.ne'],
        show t * ρ - t = t * (ρ - 1) by ring, Real.mul_rpow ht.1.le (zero_lt_one.trans hρ).le,
        Real.mul_rpow ht.1.le (zero_lt_one.trans hρ).le,
        Real.mul_rpow ht.1.le (sub_pos.mpr hρ).le,
        ← show t ^ (H - 1 / 2) * t ^ γ / t ^ (3 / 2 - H) = t ^ (2 * H + γ - 2) by
          rw [← Real.rpow_add ht.1, ← Real.rpow_sub ht.1]; congr 1; ring]; ring
    exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hinc (sub_nonneg.mpr hpow_le))
      (Real.rpow_nonneg hst.le _)).trans_eq hfactor).trans
      (mul_le_mul_of_nonneg_left (B2_kernel_bound hH1 hγ hρ)
        (mul_nonneg hL (Real.rpow_nonneg ht.1.le _)))
  have hint := hG_int.mono'
    (((fractionalDeriv_B2_F_cont hh_cont).comp (continuousOn_const.prodMk continuousOn_id)
      fun _ (hs : _ ∈ Ioo t 1) ↦ ⟨ht, hs⟩).aestronglyMeasurable measurableSet_Ioo)
    (ae_restrict_of_forall_mem measurableSet_Ioo hpt)
  refine ⟨hint, ?_⟩
  have hchg : ∫ s in Ioo t 1, K (t⁻¹ * s) = t * ∫ ρ in Ioo (1 : ℝ) (1 / t), K ρ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.2.le,
      intervalIntegral.integral_comp_mul_left K (inv_ne_zero ht.1.ne'), inv_inv, smul_eq_mul,
      inv_mul_cancel₀ ht.1.ne', mul_one, ← one_div, intervalIntegral.integral_of_le h1_lt.le,
      integral_Ioc_eq_integral_Ioo]
  have hK₁_le : ∫ ρ in Ioo (1 : ℝ) (1 / t), K₁ ρ ≤
      ((1 / 2 - H) * (2 : ℝ) ^ γ / (H + 1 / 2)) * (1 / t) ^ (γ + H - 1 / 2) :=
    ((setIntegral_le_integral hK₁_full (.of_forall fun _ ↦ Set.indicator_apply_nonneg
      fun (hr : _ ∈ Ioc (1 : ℝ) 2) ↦ mul_nonneg (by positivity)
        (Real.rpow_nonneg (sub_nonneg.mpr hr.1.le) _))).trans_eq
      (by rw [hK₁_val, mul_one])).trans
      (mul_le_mul_of_nonneg_left (Real.one_le_rpow h1_lt.le hp1_far.le) (by positivity))
  have hK₂_le : ∫ ρ in Ioo (1 : ℝ) (1 / t), K₂ ρ ≤
      ((2 : ℝ) ^ (3 / 2 - H) / (γ + H - 1 / 2)) * (1 / t) ^ (γ + H - 1 / 2) := by
    refine (setIntegral_mono_set
      (((intervalIntegral.integrableOn_Ioo_rpow_iff (one_div_pos.mpr ht.1)).mpr hp_far).const_mul _)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hρ ↦
        mul_nonneg (by positivity) (Real.rpow_nonneg hρ.1.le _))
      (ae_of_all _ (Ioo_subset_Ioo_left zero_le_one))).trans_eq ?_
    rw [integral_const_mul, setIntegral_Ioo_rpow_zero (one_div_pos.mpr ht.1) hp_far,
      show γ + H - 3 / 2 + 1 = γ + H - 1 / 2 by ring]; ring
  have hK_le : ∫ ρ in Ioo (1 : ℝ) (1 / t), K ρ ≤ b2Const H γ * (1 / t) ^ (γ + H - 1 / 2) := by
    dsimp only [K, b2Const]; rw [integral_add hK₁_full.integrableOn hK₂_int]; linarith
  have ht_pow : t ^ (2 * H + γ - 2) * t * (1 / t) ^ (γ + H - 1 / 2) = t ^ (H - 1 / 2) := by
    rw [one_div, Real.inv_rpow ht.1.le, ← Real.rpow_neg ht.1.le]
    conv_lhs => lhs; rhs; rw [← Real.rpow_one t]
    rw [← Real.rpow_add ht.1, ← Real.rpow_add ht.1]; congr 1; ring
  calc |∫ s in Ioo t 1, (t ^ (H - 1 / 2) - s ^ (H - 1 / 2)) * (h s - h 0) / (s - t) ^ (3 / 2 - H)|
      ≤ L * t ^ (2 * H + γ - 2) * ∫ s in Ioo t 1, K (t⁻¹ * s) := by
        simpa only [Real.norm_eq_abs, Function.comp_apply, id_eq] using
          (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on hint.norm hG_int
            measurableSet_Ioo hpt).trans_eq (integral_const_mul _ _))
    _ ≤ L * (t ^ (2 * H + γ - 2) * t) * (b2Const H γ * (1 / t) ^ (γ + H - 1 / 2)) := by
        rw [hchg, show L * t ^ (2 * H + γ - 2) * (t * ∫ ρ in Ioo (1 : ℝ) (1 / t), K ρ) =
          L * (t ^ (2 * H + γ - 2) * t) * ∫ ρ in Ioo (1 : ℝ) (1 / t), K ρ by ring]
        exact mul_le_mul_of_nonneg_left hK_le
          (mul_nonneg hL (mul_nonneg (Real.rpow_nonneg ht.1.le _) ht.1.le))
    _ = b2Const H γ * L * t ^ (H - 1 / 2) := by rw [← ht_pow]; ring

private lemma fractionalDeriv_B2_est {H γ : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hγ : 1 / 2 - H < γ) {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Set.Icc (0 : ℝ) 1))
    (hh_hol : HasFiniteHolder01 γ h) :
    IntegrableOn (fun t : ℝ ↦ t ^ (1 - 2 * H) *
        (∫ s in Set.Ioo t 1,
          (t ^ (H - 1 / 2) - s ^ (H - 1 / 2)) * (h s - h 0) / (s - t) ^ (3 / 2 - H)) ^ 2)
        (Ioo (0 : ℝ) 1) ∧
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (1 - 2 * H) *
        (∫ s in Set.Ioo t 1,
          (t ^ (H - 1 / 2) - s ^ (H - 1 / 2)) * (h s - h 0) / (s - t) ^ (3 / 2 - H)) ^ 2 ≤
        b2Const H γ ^ 2 * holderSeminorm01 γ h ^ 2 := by
  have h := fractionalDeriv_outer_bound (C := b2Const H γ * holderSeminorm01 γ h)
    (fractionalDeriv_B2_F_cont hh_cont)
    (fun t ht ↦ (fractionalDeriv_B2_inner_bound hH0 hH1 hγ hh_cont hh_hol ht).2)
  exact ⟨h.1, h.2.trans_eq (by ring)⟩

/-- Bound on the `B₂` integral in Lemma `\label{lem:HolEmb}`:
`∫_{t ∈ (0, 1)} t^(1 - 2H)
 (∫_{s ∈ (t, 1)} (t^(H - 1/2) - s^(H - 1/2))(h_s - h_0)/(s - t)^(3/2 - H) ds)^2 dt
 ≤ C ‖h‖_γ^2`. -/
theorem fractionalDeriv_B2_bound {H γ : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hγ : 1 / 2 - H < γ) :
    ∃ C > 0, ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc (0 : ℝ) 1) → h 0 = 0 →
      HasFiniteHolder01 γ h →
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (1 - 2 * H) *
        (∫ s in Set.Ioo t 1,
          (t ^ (H - 1 / 2) - s ^ (H - 1 / 2)) * (h s - h 0) / (s - t) ^ (3 / 2 - H)) ^ 2 ≤
        C * holderSeminorm01 γ h ^ 2 :=
  ⟨b2Const H γ ^ 2, sq_pos_of_pos (b2Const_pos hH0 hH1 hγ), fun _ hh_cont _hh0 hh_hol ↦
    (fractionalDeriv_B2_est hH0 hH1 hγ hh_cont hh_hol).2⟩

/-- Combined fractional-derivative `K^*` bound in Lemma `\label{lem:HolEmb}`:
for `0 < H < 1 / 2` and `γ > 1 / 2 - H`, there exists `C > 0` such that
`∫_{t ∈ (0, 1)} t^(1 - 2H) (t^(H - 1/2) h_t / (1 - t)^(1/2 - H) +
  (1/2 - H) ∫_{s ∈ (t, 1)} (t^(H - 1/2) h_t - s^(H - 1/2) h_s) / (s - t)^(3/2 - H) ds)^2 dt
 ≤ C ‖h‖_γ^2`. -/
theorem fractionalDeriv_Kstar_bound {H γ : ℝ} (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hγ : 1 / 2 - H < γ) :
    ∃ C > 0, ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc (0 : ℝ) 1) → h 0 = 0 →
      HasFiniteHolder01 γ h →
      ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (1 - 2 * H) *
        (t ^ (H - 1 / 2) * h t / (1 - t) ^ (1 / 2 - H) +
          (1 / 2 - H) * ∫ s in Set.Ioo t 1,
            (t ^ (H - 1 / 2) * h t - s ^ (H - 1 / 2) * h s) / (s - t) ^ (3 / 2 - H)) ^ 2 ≤
        C * holderSeminorm01 γ h ^ 2 := by
  have hp1 : 0 < γ + H - 1 / 2 := by linarith
  have hC2 := b2Const_pos hH0 hH1 hγ
  refine ⟨2 * (1 / (2 * H)) + 4 * (1 / 2 - H) ^ 2 * ((1 / (γ + H - 1 / 2)) ^ 2 + b2Const H γ ^ 2),
    by positivity, fun h hh_cont hh0 hh_hol ↦ ?_⟩
  obtain ⟨hgA_int, hA⟩ := fractionalDeriv_A_est hH0 hH1 hγ hh_cont hh0 hh_hol
  obtain ⟨hgB1_int, hB1⟩ := fractionalDeriv_B1_est hγ hh_cont hh_hol
  obtain ⟨hgB2_int, hB2⟩ := fractionalDeriv_B2_est hH0 hH1 hγ hh_cont hh_hol
  let gA : ℝ → ℝ := fun t ↦ (h t) ^ 2 / (1 - t) ^ (1 - 2 * H)
  let gB1 : ℝ → ℝ := fun t ↦ t ^ (1 - 2 * H) *
    (∫ s in Ioo t 1, t ^ (H - 1 / 2) * (h t - h s) / (s - t) ^ (3 / 2 - H)) ^ 2
  let gB2 : ℝ → ℝ := fun t ↦ t ^ (1 - 2 * H) *
    (∫ s in Ioo t 1, (t ^ (H - 1 / 2) - s ^ (H - 1 / 2)) * (h s - h 0) / (s - t) ^ (3 / 2 - H)) ^ 2
  let gK : ℝ → ℝ := fun t ↦ t ^ (1 - 2 * H) * (t ^ (H - 1 / 2) * h t / (1 - t) ^ (1 / 2 - H) +
    (1 / 2 - H) * ∫ s in Ioo t 1,
      (t ^ (H - 1 / 2) * h t - s ^ (H - 1 / 2) * h s) / (s - t) ^ (3 / 2 - H)) ^ 2
  have hgB_int : IntegrableOn (fun t ↦ gB1 t + gB2 t) (Ioo (0 : ℝ) 1) := hgB1_int.add hgB2_int
  have hdom_int : IntegrableOn
      (fun t ↦ 2 * gA t + 4 * (1 / 2 - H) ^ 2 * (gB1 t + gB2 t)) (Ioo (0 : ℝ) 1) :=
    (hgA_int.const_mul 2).add (hgB_int.const_mul _)
  have hF_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      (p.1 ^ (H - 1 / 2) * h p.1 - p.2 ^ (H - 1 / 2) * h p.2) / (p.2 - p.1) ^ (3 / 2 - H))
      triIoo :=
    ((fractionalDeriv_B1_F_cont (H := H) hh_cont).add
      (fractionalDeriv_B2_F_cont (H := H) hh_cont)).congr fun _ _ ↦ by
      dsimp only [Pi.add_apply]; rw [hh0, sub_zero]; ring
  have h_front : ContinuousOn (fun t : ℝ ↦ t ^ (H - 1 / 2) * h t / (1 - t) ^ (1 / 2 - H))
      (Ioo (0 : ℝ) 1) :=
    ((continuousOn_id.rpow_const fun _ (ht : _ ∈ Ioo (0 : ℝ) 1) ↦ Or.inl ht.1.ne').mul
      (hh_cont.mono Ioo_subset_Icc_self)).div
      ((continuousOn_const.sub continuousOn_id).rpow_const fun _ (ht : _ ∈ Ioo (0 : ℝ) 1) ↦
        Or.inl (sub_pos.mpr ht.2).ne')
      fun _ (ht : _ ∈ Ioo (0 : ℝ) 1) ↦ (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _).ne'
  have haesm_K : AEStronglyMeasurable gK (volume.restrict (Ioo (0 : ℝ) 1)) :=
    ((measurable_id.pow_const (1 - 2 * H)).aestronglyMeasurable.mono_measure
      Measure.restrict_le_self).mul (((h_front.aestronglyMeasurable measurableSet_Ioo).add
        ((aestronglyMeasurable_Ioo_right_integral hF_cont).const_mul (1 / 2 - H))).pow 2)
  have hpt (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      gK t ≤ 2 * gA t + 4 * (1 / 2 - H) ^ 2 * (gB1 t + gB2 t) := by
    have hsum_eq :
        (∫ s in Ioo t 1, (t ^ (H - 1 / 2) * h t - s ^ (H - 1 / 2) * h s) / (s - t) ^ (3 / 2 - H)) =
          (∫ s in Ioo t 1, t ^ (H - 1 / 2) * (h t - h s) / (s - t) ^ (3 / 2 - H)) +
            ∫ s in Ioo t 1,
              (t ^ (H - 1 / 2) - s ^ (H - 1 / 2)) * (h s - h 0) / (s - t) ^ (3 / 2 - H) := by
      rw [← integral_add (fractionalDeriv_B1_inner_bound hγ hh_cont hh_hol ht).1
        (fractionalDeriv_B2_inner_bound hH0 hH1 hγ hh_cont hh_hol ht).1]
      exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by rw [hh0, sub_zero]; ring
    have hA_eq : t ^ (1 - 2 * H) * (t ^ (H - 1 / 2) * h t / (1 - t) ^ (1 / 2 - H)) ^ 2 = gA t := by
      have hpow_1t : ((1 - t) ^ (1 / 2 - H)) ^ 2 = (1 - t) ^ (1 - 2 * H) := by
        rw [← Real.rpow_natCast ((1 - t) ^ (1 / 2 - H)) 2, ← Real.rpow_mul (sub_pos.mpr ht.2).le]
        congr 1; push_cast; ring
      dsimp only [gA]
      rw [div_pow, mul_pow, hpow_1t, mul_div_assoc', ← mul_assoc, rpow_cancel_sq ht.1, one_mul]
    set X := t ^ (H - 1 / 2) * h t / (1 - t) ^ (1 / 2 - H)
    set Y₁ := ∫ s in Ioo t 1, t ^ (H - 1 / 2) * (h t - h s) / (s - t) ^ (3 / 2 - H)
    set Y₂ := ∫ s in Ioo t 1,
      (t ^ (H - 1 / 2) - s ^ (H - 1 / 2)) * (h s - h 0) / (s - t) ^ (3 / 2 - H)
    have hsq1 : (X + (1 / 2 - H) * (Y₁ + Y₂)) ^ 2 ≤
        2 * X ^ 2 + 4 * (1 / 2 - H) ^ 2 * (Y₁ ^ 2 + Y₂ ^ 2) := by
      nlinarith [sq_nonneg (X - (1 / 2 - H) * (Y₁ + Y₂)),
        sq_nonneg (Y₁ - Y₂), sq_nonneg (1 / 2 - H)]
    dsimp only [gK, gB1, gB2]; rw [hsum_eq]
    exact (mul_le_mul_of_nonneg_left hsq1 (Real.rpow_nonneg ht.1.le (1 - 2 * H))).trans_eq
      (by rw [← hA_eq]; ring)
  have hgK_int : IntegrableOn gK (Ioo (0 : ℝ) 1) := hdom_int.mono' haesm_K
    (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg ht.1.le _) (sq_nonneg _))]
      exact hpt t ht)
  refine (setIntegral_mono_on hgK_int hdom_int measurableSet_Ioo hpt).trans ?_
  rw [integral_add (hgA_int.const_mul 2) (hgB_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_add hgB1_int hgB2_int]
  nlinarith [sq_nonneg (1 / 2 - H)]

end FractionalDerivativeBounds

/-! ### Counterexamples to unadjusted source statements -/

section SourceErrataCounterexamples

private lemma lintegral_indicator_Icc_eq_top_of_half_le {H : ℝ} (hH : 1 / 2 ≤ H) (hH1 : H < 1) :
    let f : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
    ∫⁻ p : ℝ × ℝ, ENNReal.ofReal ((f p.1 - f p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) = ⊤ := by
  intro f; by_contra htop
  have hint_top : ∫⁻ p in Ioo (0 : ℝ) 1 ×ˢ Ioi (2 : ℝ), ENNReal.ofReal (p.2 ^ (2 * H - 2)) < ⊤ := by
    refine (setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioi) fun p hp ↦ ?_).trans_lt
      ((setLIntegral_le_lintegral _ _).trans_lt (lt_top_iff_ne_top.mpr htop))
    have hp21 : 0 < p.2 - p.1 := by linarith [hp.1.2, mem_Ioi.mp hp.2]
    have hp2 : p.2 ∉ Icc (0 : ℝ) 1 := fun h ↦ not_lt.mpr h.2 (by linarith [mem_Ioi.mp hp.2])
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [f, Set.indicator_of_mem (Ioo_subset_Icc_self hp.1),
      Set.indicator_of_notMem hp2, sub_zero, one_pow]
    rw [abs_sub_comm, abs_of_pos hp21, one_div, ← Real.rpow_neg hp21.le,
      show -(2 - 2 * H) = 2 * H - 2 by ring]
    exact Real.rpow_le_rpow_of_nonpos hp21 (by linarith [hp.1.1]) (by linarith)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by fun_prop :
    Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (p.2 ^ (2 * H - 2))).aemeasurable] at hint_top
  dsimp only at hint_top
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioo,
    sub_zero, ENNReal.ofReal_one, mul_one] at hint_top
  exact (not_integrableOn_Ioi_rpow_of_neg_one_le (by linarith : 2 * H - 2 ≥ -1))
    ⟨(measurable_id.pow_const (2 * H - 2)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_restrict_of_forall_mem measurableSet_Ioi fun _ hy ↦
        Real.rpow_nonneg (by linarith [mem_Ioi.mp hy]) _)).mpr hint_top⟩

/-- **Counterexample to unadjusted Theorem 2.5 (Eq. (2.1), `main.tex:306–314`)**:
the Sobolev norm representation requires `H < 1 / 2`. For `f = 1_{[0, 1]}`, at `H = 1 / 2` the
fractional Sobolev RHS equals `0` while `fbmCov (1 / 2) 1 1 = 1` (and the double `lintegral`
diverges to `⊤`); for every `H ∈ (1 / 2, 1)`, the prefactor `H (1 - 2H) / 2` is strictly negative
and the RHS is `≤ 0` while `fbmCov H 1 1 = 1` (and the double `lintegral` again equals `⊤`). -/
theorem sobolevRep_counterexample_ge_half :
    let f : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ))
    ((1 / 2 : ℝ) * (1 - 2 * (1 / 2 : ℝ)) / 2 *
        ∫ p : ℝ × ℝ, (f p.1 - f p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * (1 / 2 : ℝ)) = 0 ∧
      ProbabilityTheory.fbmCov (1 / 2) 1 1 = 1 ∧
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal
        ((f p.1 - f p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * (1 / 2 : ℝ))) = ⊤) ∧
    ∀ H : ℝ, 1 / 2 < H → H < 1 →
      H * (1 - 2 * H) / 2 < 0 ∧
      H * (1 - 2 * H) / 2 *
          ∫ p : ℝ × ℝ, (f p.1 - f p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H) ≤ 0 ∧
      ProbabilityTheory.fbmCov H 1 1 = 1 ∧
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal
        ((f p.1 - f p.2) ^ 2 / |p.1 - p.2| ^ (2 - 2 * H)) = ⊤ := by
  intro f
  refine ⟨⟨by ring, by rw [ProbabilityTheory.fbmCov_self (by norm_num) 1, NNReal.coe_one,
      Real.one_rpow], lintegral_indicator_Icc_eq_top_of_half_le le_rfl (by norm_num)⟩,
    fun H hH0 hH1 ↦ ?_⟩
  have hpref : H * (1 - 2 * H) / 2 < 0 := by nlinarith
  exact ⟨hpref, mul_nonpos_of_nonpos_of_nonneg hpref.le (integral_nonneg fun _ ↦
      div_nonneg (sq_nonneg _) (Real.rpow_nonneg (abs_nonneg _) _)),
    by rw [ProbabilityTheory.fbmCov_self (by linarith) 1, NNReal.coe_one, Real.one_rpow],
    lintegral_indicator_Icc_eq_top_of_half_le hH0.le hH1⟩

private lemma deriv_sin_mul (M : ℝ) :
    deriv (fun t ↦ Real.sin (M * t)) = fun t ↦ M * Real.cos (M * t) := funext fun t ↦
  (by convert (Real.hasDerivAt_sin (M * t)).comp t ((hasDerivAt_id t).const_mul M) using 1
      · rfl
      · ring : HasDerivAt (fun t ↦ Real.sin (M * t)) (M * Real.cos (M * t)) t).deriv

private lemma deriv_cos_mul (M : ℝ) :
    deriv (fun t ↦ Real.cos (M * t)) = fun t ↦ (-M) * Real.sin (M * t) := funext fun t ↦
  (by convert (Real.hasDerivAt_cos (M * t)).comp t ((hasDerivAt_id t).const_mul M) using 1
      · rfl
      · ring : HasDerivAt (fun t ↦ Real.cos (M * t)) ((-M) * Real.sin (M * t)) t).deriv

private lemma iteratedDeriv_sin_cos_bound {M : ℝ} (hM : 0 ≤ M) : ∀ n : ℕ, ∀ y : ℝ,
    |iteratedDeriv n (fun t ↦ Real.sin (M * t)) y| ≤ M ^ n ∧
    |iteratedDeriv n (fun t ↦ Real.cos (M * t)) y| ≤ M ^ n := by
  intro n; induction n with
  | zero => intro y; simpa using ⟨Real.abs_sin_le_one _, Real.abs_cos_le_one _⟩
  | succ n ih =>
    intro y
    rw [iteratedDeriv_succ', deriv_sin_mul, iteratedDeriv_const_mul_field, iteratedDeriv_succ',
      deriv_cos_mul, iteratedDeriv_const_mul_field, abs_mul, abs_mul, abs_neg,
      abs_of_nonneg hM, pow_succ']
    exact ⟨mul_le_mul_of_nonneg_left (ih y).2 hM, mul_le_mul_of_nonneg_left (ih y).1 hM⟩

private lemma exists_weierstrassPath_ne_on_ball {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {ε : ℝ} (hε : 0 < ε) (v_k : ℝ) :
    ∃ u ∈ Set.Ioo 0 (ε / 2), ∃ v ∈ Set.Ioo (v_k - ε / 2) (v_k + ε / 2),
      weierstrassPath α v ≠ weierstrassPath α (v - u) := by
  by_contra hconst; push Not at hconst
  obtain ⟨M, hM1, hM2⟩ := ((eventually_ge_atTop 1).and ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).eventually
      (gt_mem_nhds (by positivity : 0 < ε / 2)))).exists
  have hε'_lt : (2 : ℝ) ^ (-(M : ℝ)) < ε / 2 := by
    rwa [Real.rpow_neg zero_le_two, Real.rpow_natCast, ← inv_pow]
  set ε' : ℝ := (2 : ℝ) ^ (-(M : ℝ)); have hε'0 : 0 < ε' := Real.rpow_pos_of_pos two_pos _
  set K : ℝ := weierstrassLowLipConst α +
    ∑ n ∈ Finset.Ico 1 M, (2 : ℝ) ^ ((n : ℝ) * (1 - α)) * Real.pi
  have hK : 0 ≤ K := add_nonneg (weierstrassLowLipConst_pos hα1).le
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
  set p : ℝ := 2 - 2 * α; have hp : 0 < p := by linarith
  set u : ℝ := min (ε' / 2) (((4 : ℝ) ^ α / (4 * (K ^ 2 + 1))) ^ (1 / p))
  have hu0 : 0 < u := lt_min (by positivity) (Real.rpow_pos_of_pos (by positivity) _)
  have hu1 : u < ε' := (min_le_left _ _).trans_lt (half_lt_self hε'0)
  have hpt (v : ℝ) (hv : v ∈ Ioo (v_k - ε') (v_k + ε')) :
      (weierstrassHighTail α M v - weierstrassHighTail α M (v - u)) ^ 2 ≤ (K * u) ^ 2 := by
    have heq := hconst u ⟨hu0, hu1.trans hε'_lt⟩ v
      ⟨by linarith [hv.1, hε'_lt], by linarith [hv.2, hε'_lt]⟩
    have hsplit : weierstrassHighTail α M v - weierstrassHighTail α M (v - u) =
        -((weierstrassLow α v - weierstrassLow α (v - u)) +
          (weierstrassHighHead α M v - weierstrassHighHead α M (v - u))) := by
      linarith [weierstrassHigh_eq_head_add_tail hα0 hM1 v,
        weierstrassHigh_eq_head_add_tail hα0 hM1 (v - u),
        weierstrassPath_def α v, weierstrassPath_def α (v - u)]
    have h1 := weierstrassLow_lipschitz_bound hα1 (v - u) v
    have h2 := weierstrassHighHead_lipschitz_bound α M (v - u) v
    rw [show v - (v - u) = u by ring, abs_of_pos hu0] at h1 h2
    rw [← sq_abs, hsplit, abs_neg]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans (by dsimp [K]; linarith)) 2
  have hcont_tail : Continuous (weierstrassHighTail α M) :=
    ((continuous_weierstrassHigh hα0 hα1).sub ((continuous_finsetSum _ fun _ _ ↦
      continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).congr
      fun t ↦ (weierstrassHighHead_def α M t).symm)).congr fun t ↦ by
      simp only [Pi.sub_apply]; linarith [weierstrassHigh_eq_head_add_tail hα0 hM1 t]
  have hupp : ∫ v in (v_k - ε')..(v_k + ε'),
      (weierstrassHighTail α M v - weierstrassHighTail α M (v - u)) ^ 2 ≤ 2 * ε' * (K * u) ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    refine (setIntegral_mono_on ((intervalIntegrable_iff_integrableOn_Ioo_of_le (μ := volume)
      (by linarith)).mp (((hcont_tail.sub (hcont_tail.comp (continuous_id.sub continuous_const)))
        |>.pow 2).intervalIntegrable (v_k - ε') (v_k + ε')))
      (integrableOn_const (hs := measure_Ioo_lt_top.ne)) measurableSet_Ioo hpt).trans_eq ?_
    simp only [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith : 0 ≤ v_k + ε' - (v_k - ε'))]; ring
  have hle_div : (4 : ℝ) ^ α * u ^ (2 * α) ≤ 2 * (K * u) ^ 2 := by
    nlinarith [weierstrassHighTail_l2_lower_bound hα0 hα1 M v_k hu0 hu1, hupp, hε'0]
  have hup_le : u ^ p ≤ (4 : ℝ) ^ α / (4 * (K ^ 2 + 1)) := by
    have h1 := Real.rpow_le_rpow hu0.le (min_le_right _ _) hp.le
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one] at h1
  have hu2_eq : u ^ 2 = u ^ (2 * α) * u ^ p := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_add hu0]; congr 1; dsimp [p]; ring
  have hbd : (4 : ℝ) ^ α * u ^ (2 * α) ≤ ((4 : ℝ) ^ α / 2) * u ^ (2 * α) := by
    have hK1 : 0 < K ^ 2 + 1 := by positivity
    calc (4 : ℝ) ^ α * u ^ (2 * α)
        ≤ 2 * K ^ 2 * u ^ p * u ^ (2 * α) := by rw [mul_pow, hu2_eq] at hle_div; linarith
      _ ≤ 2 * (K ^ 2 + 1) * ((4 : ℝ) ^ α / (4 * (K ^ 2 + 1))) * u ^ (2 * α) := by gcongr; linarith
      _ = ((4 : ℝ) ^ α / 2) * u ^ (2 * α) := by field_simp [hK1.ne']; ring
  linarith [(mul_le_mul_iff_of_pos_right (Real.rpow_pos_of_pos hu0 (2 * α))).mp hbd,
    Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) α]

/-- **Counterexample to unadjusted Lemma 3.14 (`main.tex:844`)**:
for every `α ∈ (0, 1)`, there exist `φ ∈ C_b^∞(ℝ)`, `M, r, η, ε > 0` satisfying all hypotheses of
Lemma `\label{lem:CompositionLemma}` (including `L ε + L' ε^α < η / (4 (M + 1) ρ)`), `k = 0`,
and `μ = 1 ∈ (2^(-α), 1]` such that for every `v_k ∈ [0, 1]`, there exist `u ∈ (0, ε / 2)` and
`v ∈ (v_k - ε / 2, v_k + ε / 2)` violating the displayed inequality when the `ρ * μ` factor on the
right-hand side is omitted. -/
theorem compositionLemma_counterexample_missing_factor {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ (φ : ℝ → ℝ) (M r η ε : ℝ), ContDiff ℝ ⊤ φ ∧
      (∀ n : ℕ, ∃ B : ℝ, ∀ y : ℝ, |iteratedDeriv n φ y| ≤ B) ∧ 0 ≤ M ∧ 0 < r ∧ 0 < η ∧
      (∀ y : ℝ, |deriv (deriv φ) y| ≤ M) ∧
      (∀ x : ℝ, ∃ y ∈ Set.Icc x (x + r), η ≤ |deriv φ y|) ∧ 0 < ε ∧
      weierstrassLowLipConst α * ε + weierstrassHighHolderConst α * ε ^ α <
        η / (4 * (M + 1) * ((2 : ℝ) ^ α * r / weierstrassOscInf α)) ∧
      (2 : ℝ) ^ (-α) < (1 : ℝ) ∧ (1 : ℝ) ≤ (1 : ℝ) ∧
      let ρ : ℝ := (2 : ℝ) ^ α * r / weierstrassOscInf α
      ∀ v_k ∈ Set.Icc (0 : ℝ) 1,
        ∃ u ∈ Set.Ioo 0 (ε / 2), ∃ v ∈ Set.Ioo (v_k - ε / 2) (v_k + ε / 2),
          |φ (ρ * 1 * weierstrassPath α (v + (0 : ℕ))) -
            φ (ρ * 1 * weierstrassPath α (v + (0 : ℕ) - u))| <
          (η / 4) * |weierstrassPath α (v + (0 : ℕ)) -
            weierstrassPath α (v + (0 : ℕ) - u)| := by
  have hosc : 0 < weierstrassOscInf α := weierstrassPath_oscillation_pos hα0 hα1
  set M : ℝ := 8 * (2 : ℝ) ^ α * Real.pi / weierstrassOscInf α; have hM : 0 < M := by positivity
  set r : ℝ := Real.pi / M; have hr : 0 < r := div_pos Real.pi_pos hM
  let η : ℝ := 1; set ρ : ℝ := (2 : ℝ) ^ α * r / weierstrassOscInf α
  have hρ_eq : ρ = 1 / 8 := by
    dsimp [ρ, r, M]; field_simp [hosc.ne', Real.pi_pos.ne', (Real.rpow_pos_of_pos two_pos α).ne']
  let φ : ℝ → ℝ := fun y ↦ (1 / M) * Real.sin (M * y)
  have hφ_cd : ContDiff ℝ ⊤ φ :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
  have hφ_deriv1 : deriv φ = fun y ↦ Real.cos (M * y) := by
    ext y
    have hd : HasDerivAt φ (1 / M * (Real.cos (M * y) * (M * 1))) y :=
      (((Real.hasDerivAt_sin (M * y)).comp y ((hasDerivAt_id y).const_mul M)).const_mul (1 / M))
    rw [hd.deriv]; field_simp [hM.ne']
  have hφ_all (n : ℕ) : ∃ B : ℝ, ∀ y : ℝ, |iteratedDeriv n φ y| ≤ B := ⟨(1 / M) * M ^ n, fun y ↦ by
    change |iteratedDeriv n (fun t ↦ (1 / M) * Real.sin (M * t)) y| ≤ _
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (one_div_pos.mpr hM)]
    exact mul_le_mul_of_nonneg_left (iteratedDeriv_sin_cos_bound hM.le n y).1
      (one_div_nonneg.mpr hM.le)⟩
  have hφ_b2 (y : ℝ) : |deriv (deriv φ) y| ≤ M := by
    rw [hφ_deriv1, deriv_cos_mul, abs_mul, abs_neg, abs_of_pos hM]
    exact mul_le_of_le_one_right hM.le (Real.abs_sin_le_one _)
  have hnondeg (x : ℝ) : ∃ y ∈ Set.Icc x (x + r), η ≤ |deriv φ y| := by
    set k : ℤ := ⌈x * M / Real.pi⌉; let y : ℝ := (k : ℝ) * r
    have hx_eq : x * M / Real.pi * r = x := by dsimp [r]; field_simp [hM.ne', Real.pi_pos.ne']
    have hx1_eq : (x * M / Real.pi + 1) * r = x + r := by
      dsimp [r]; field_simp [hM.ne', Real.pi_pos.ne']
    refine ⟨y, ⟨hx_eq ▸ mul_le_mul_of_nonneg_right (Int.le_ceil _) hr.le,
      (hx1_eq ▸ mul_lt_mul_of_pos_right (Int.ceil_lt_add_one _) hr).le⟩, ?_⟩
    rw [hφ_deriv1]
    have hsin0 : Real.sin (M * y) = 0 := by
      rw [show M * y = (k : ℝ) * Real.pi by dsimp [y, r]; field_simp [hM.ne'], Real.sin_int_mul_pi]
    nlinarith [Real.sin_sq_add_cos_sq (M * y), abs_nonneg (Real.cos (M * y)),
      sq_abs (Real.cos (M * y))]
  set B : ℝ := η / (4 * (M + 1) * ρ); have hB : 0 < B := by dsimp [B, η]; rw [hρ_eq]; positivity
  set L : ℝ := weierstrassLowLipConst α; set L' : ℝ := weierstrassHighHolderConst α
  have hL : 0 < L := weierstrassLowLipConst_pos hα1
  have hL' : 0 < L' := weierstrassHighHolderConst_pos hα0 hα1
  set ε : ℝ := min (min 1 (B / (3 * L))) ((B / (3 * L')) ^ (1 / α))
  have hε0 : 0 < ε := lt_min (lt_min one_pos (div_pos hB (by positivity)))
    (Real.rpow_pos_of_pos (div_pos hB (by positivity)) _)
  have hε_small : L * ε + L' * ε ^ α < B := by
    have h1 : L * ε ≤ B / 3 := (mul_le_mul_of_nonneg_left
      ((min_le_left _ _).trans (min_le_right _ _)) hL.le).trans_eq (by field_simp [hL.ne'])
    have h2 : L' * ε ^ α ≤ B / 3 := by
      have hp := Real.rpow_le_rpow hε0.le (min_le_right _ _) hα0.le
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα0.ne', Real.rpow_one] at hp
      exact (mul_le_mul_of_nonneg_left hp hL'.le).trans_eq (by field_simp [hL'.ne'])
    linarith
  refine ⟨φ, M, r, η, ε, hφ_cd, hφ_all, hM.le, hr, zero_lt_one, hφ_b2, hnondeg, hε0, hε_small,
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith), le_rfl, fun v_k _ ↦ ?_⟩
  obtain ⟨u, hu, v, hv, hne⟩ := exists_weierstrassPath_ne_on_ball hα0 hα1 hε0 v_k
  refine ⟨u, hu, v, hv, ?_⟩
  have hlip (a b : ℝ) : ‖φ b - φ a‖ ≤ 1 * ‖b - a‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (s := univ) (f := φ) (C := 1)
      (fun _ _ ↦ (hφ_cd.differentiable (by norm_num)).differentiableAt)
      (fun _ _ ↦ by rw [hφ_deriv1, Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
      convex_univ (mem_univ a) (mem_univ b)
  have hdiff_pos : 0 < |weierstrassPath α (v + (0 : ℕ)) - weierstrassPath α (v + (0 : ℕ) - u)| :=
    abs_pos.mpr (sub_ne_zero.mpr (by simpa using hne))
  have hρ_val : (2 : ℝ) ^ α * r / weierstrassOscInf α * 1 = 1 / 8 := by rw [mul_one]; exact hρ_eq
  calc |φ ((2 : ℝ) ^ α * r / weierstrassOscInf α * 1 * weierstrassPath α (v + (0 : ℕ))) -
          φ ((2 : ℝ) ^ α * r / weierstrassOscInf α * 1 * weierstrassPath α (v + (0 : ℕ) - u))|
      ≤ |(2 : ℝ) ^ α * r / weierstrassOscInf α * 1 * weierstrassPath α (v + (0 : ℕ)) -
          (2 : ℝ) ^ α * r / weierstrassOscInf α * 1 *
            weierstrassPath α (v + (0 : ℕ) - u)| := by
        simpa [Real.norm_eq_abs] using hlip _ _
    _ = (1 / 8 : ℝ) * |weierstrassPath α (v + (0 : ℕ)) - weierstrassPath α (v + (0 : ℕ) - u)| := by
        rw [← mul_sub, abs_mul, hρ_val, abs_of_pos (by norm_num)]
    _ < (η / 4) * |weierstrassPath α (v + (0 : ℕ)) - weierstrassPath α (v + (0 : ℕ) - u)| :=
        mul_lt_mul_of_pos_right (by dsimp [η]; norm_num) hdiff_pos

end SourceErrataCounterexamples

end Papers.arxiv_2206_12161
