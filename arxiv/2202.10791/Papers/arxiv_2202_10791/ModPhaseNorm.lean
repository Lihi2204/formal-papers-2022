module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aparajita Dasgupta, Anirudha Poria,
   "Localization Operators On Discrete Modulation Spaces", arXiv:2202.10791,
   https://arxiv.org/abs/2202.10791, DOI: https://doi.org/10.1007/s43037-023-00286-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_10791.PhaseSTFT

import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Phase-Space Modulation Norms and Window Independence

This module defines the window-dependent phase-space modulation space norms
$\|\cdot\|_{M^p(\mathbb{Z}^n \times \mathbb{T}^n)}$ and proves equivalence across all nonzero
Schwartz windows $G \in \mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$.

## Main declarations

* `Papers.arxiv_2202_10791.modPhaseMem`, `Papers.arxiv_2202_10791.modPhaseENorm`,
  `Papers.arxiv_2202_10791.modPhaseNorm`: window-dependent $M^p(\mathbb{Z}^n \times \mathbb{T}^n)$
  membership and norms.
* `Papers.arxiv_2202_10791.modPhaseENorm_stdPhaseWindow`: identification of the
  canonical-window $M^p$ norm with the $\ell^p(\mathbb{Z}^n \times \mathbb{Z}^n)$ mode norm.
* `Papers.arxiv_2202_10791.modPhaseMem_iff_stdPhaseWindow`,
  `Papers.arxiv_2202_10791.modPhaseNorm_equiv`: window independence over all nonzero
  $G \in \mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$.

## Source correspondence

* `main.tex` (`arXiv:2202.10791`):
  * Section 4 (`main.tex:316-397`): modulation spaces $M^p(\mathbb{Z}^n \times \mathbb{T}^n)$
    and window independence.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex MeasureTheory Filter
open scoped ComplexConjugate ENNReal NNReal InnerProductSpace Topology lp

namespace Papers.arxiv_2202_10791

/-! ### 1. Phase-Space Modulation Norms and Window Independence -/

/-- Membership of $\varsigma \in \mathcal{S}'(\mathbb{Z}^n \times \mathbb{T}^n)$ in
$M^p(\mathbb{Z}^n \times \mathbb{T}^n)$ with respect to window
$G \in \mathcal{S}(\mathbb{Z}^n \times \mathbb{T}^n)$. -/
def modPhaseMem {n : ℕ} (G : SchwartzPhase n) (p : ℝ≥0∞) (ς : SchwartzPhaseDual n) : Prop :=
  MemLp (stftPhaseDual G ς) p (phasePhaseMeas n)

theorem modPhaseMem_def {n : ℕ} (G : SchwartzPhase n) (p : ℝ≥0∞) (ς : SchwartzPhaseDual n) :
    modPhaseMem G p ς ↔ MemLp (stftPhaseDual G ς) p (phasePhaseMeas n) := by
  rw [modPhaseMem]

/-- Extended $M^p(\mathbb{Z}^n \times \mathbb{T}^n)$ norm
$\|V_G \varsigma\|_{L^p((\mathbb{Z}^n \times \mathbb{T}^n) \times \widehat{\mathbb{Z}^n \times
\mathbb{T}^n})}$ in $\mathbb{R}_{\ge 0}^\infty$. -/
def modPhaseENorm {n : ℕ} (G : SchwartzPhase n) (p : ℝ≥0∞) (ς : SchwartzPhaseDual n) :
    ℝ≥0∞ :=
  eLpNorm (stftPhaseDual G ς) p (phasePhaseMeas n)

theorem modPhaseENorm_def {n : ℕ} (G : SchwartzPhase n) (p : ℝ≥0∞) (ς : SchwartzPhaseDual n) :
    modPhaseENorm G p ς = eLpNorm (stftPhaseDual G ς) p (phasePhaseMeas n) := by
  rw [modPhaseENorm]

/-- Real-valued $M^p(\mathbb{Z}^n \times \mathbb{T}^n)$ norm $\|\varsigma\|_{M^p}$. -/
def modPhaseNorm {n : ℕ} (G : SchwartzPhase n) (p : ℝ≥0∞) (ς : SchwartzPhaseDual n) : ℝ :=
  (modPhaseENorm G p ς).toReal

theorem modPhaseNorm_def {n : ℕ} (G : SchwartzPhase n) (p : ℝ≥0∞) (ς : SchwartzPhaseDual n) :
    modPhaseNorm G p ς = (modPhaseENorm G p ς).toReal := by
  rw [modPhaseNorm]

private lemma eLpNorm_torus_prod_one {n : ℕ} (c : ℝ≥0∞) {p : ℝ≥0∞} (_hp0 : p ≠ 0)
    (_hp : p ≠ ∞) :
    (∫⁻ _ : Torus n × Torus n, c ^ p.toReal) = c ^ p.toReal := by
  rw [lintegral_const, MeasureTheory.measure_univ, mul_one]

private lemma eLpNorm_phasePhaseMeas_top_eq_iSup {n : ℕ} {f : PhasePhase n → ℂ}
    (hf : Continuous f) (hm : AEStronglyMeasurable f (phasePhaseMeas n)) :
    eLpNorm f ∞ (phasePhaseMeas n) = ⨆ Z : PhasePhase n, ‖f Z‖ₑ := by
  rw [eLpNorm_exponent_top hm]
  refine le_antisymm ?_ (iSup_le fun Z ↦ ?_)
  · exact eLpNormEssSup_le_of_ae_eNorm_bound
      (Eventually.of_forall fun Z ↦ le_iSup (fun W ↦ ‖f W‖ₑ) Z)
  · by_contra! hlt
    let U : Set (PhasePhase n) := {W : PhasePhase n | eLpNormEssSup f (phasePhaseMeas n) < ‖f W‖ₑ}
    have hU_open : IsOpen U := isOpen_lt continuous_const hf.eNorm
    have hZU : Z ∈ U := hlt
    have hslice_open : IsOpen {q : Torus n × Torus n | ((Z.1.1, q.1), (q.2, Z.2.2)) ∈ U} :=
      hU_open.preimage ((continuous_const.prodMk continuous_fst).prodMk
        (continuous_snd.prodMk continuous_const))
    have hne : (Z.1.2, Z.2.1) ∈ {q : Torus n × Torus n | ((Z.1.1, q.1), (q.2, Z.2.2)) ∈ U} :=
      hZU
    have hpos_tor : 0 < ((volume : Measure (Torus n)).prod (volume : Measure (Torus n)))
        {q : Torus n × Torus n | ((Z.1.1, q.1), (q.2, Z.2.2)) ∈ U} :=
      hslice_open.measure_pos (volume.prod volume) ⟨_, hne⟩
    have hae : ∀ᵐ W ∂phasePhaseMeas n, ‖f W‖ₑ ≤ eLpNormEssSup f (phasePhaseMeas n) :=
      ae_le_eLpNormEssSup
    have hU0 : phasePhaseMeas n U = 0 :=
      measure_mono_null (fun W hW ↦ not_le.mpr (by simpa [U] using hW)) hae
    have hU_meas : MeasurableSet U := by
      have hpre : U = ⋃ p : Lat n × Lat n,
          (((fun W : PhasePhase n ↦ W.1.1) ⁻¹' {p.1}) ∩
            ((fun W : PhasePhase n ↦ W.2.2) ⁻¹' {p.2})) ∩
            ((fun W : PhasePhase n ↦ (W.1.2, W.2.1)) ⁻¹'
              {q : Torus n × Torus n | ((p.1, q.1), (q.2, p.2)) ∈ U}) := by
        ext W
        simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Set.mem_ofPred_eq]
        constructor
        · intro hW; exact ⟨(W.1.1, W.2.2), ⟨rfl, rfl⟩, hW⟩
        · rintro ⟨p, ⟨h1, h2⟩, hW⟩
          have hW_eq : ((p.1, W.1.2), (W.2.1, p.2)) = W := by
            rcases W with ⟨⟨a, b⟩, ⟨c, d⟩⟩
            simp only at h1 h2
            rw [h1, h2]
          rwa [hW_eq] at hW
      rw [hpre]
      refine MeasurableSet.iUnion fun p ↦ MeasurableSet.inter ?_ ?_
      · exact ((measurable_fst.fst) (measurableSet_singleton p.1)).inter
          ((measurable_snd.snd) (measurableSet_singleton p.2))
      · have hso : IsOpen {q : Torus n × Torus n | ((p.1, q.1), (q.2, p.2)) ∈ U} :=
          hU_open.preimage ((continuous_const.prodMk continuous_fst).prodMk
            (continuous_snd.prodMk continuous_const))
        exact hso.measurableSet.preimage (measurable_fst.snd.prodMk measurable_snd.fst)
    have hlin0 : ∫⁻ W, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) W ∂phasePhaseMeas n = 0 := by
      rw [lintegral_indicator hU_meas, setLIntegral_one, hU0]
    rw [lintegral_phasePhaseMeas (measurable_const.indicator hU_meas)] at hlin0
    have hq0 : ∫⁻ q : Torus n × Torus n,
        U.indicator (fun _ ↦ (1 : ℝ≥0∞)) ((Z.1.1, q.1), (q.2, Z.2.2)) = 0 :=
      (tsum_eq_zero_iff.mp hlin0) (Z.1.1, Z.2.2)
    have hsub : ((volume : Measure (Torus n)).prod (volume : Measure (Torus n)))
        {q : Torus n × Torus n | ((Z.1.1, q.1), (q.2, Z.2.2)) ∈ U} = 0 := by
      rw [← setLIntegral_one, ← lintegral_indicator hslice_open.measurableSet]
      convert hq0 using 1
      refine lintegral_congr_ae (Eventually.of_forall fun q ↦ ?_)
      by_cases hq : ((Z.1.1, q.1), (q.2, Z.2.2)) ∈ U <;> simp [Set.indicator, hq]
    exact hpos_tor.ne' hsub

theorem modPhaseENorm_stdPhaseWindow {n : ℕ} {p : ℝ≥0∞} (hp : 1 ≤ p) (ς : SchwartzPhaseDual n) :
    modPhaseENorm (stdPhaseWindow n) p ς =
      eLpNorm (fun q : Lat n × Lat n ↦ ς (SchwartzPhase.single q.1 q.2)) p Measure.count := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  let f : Lat n × Lat n → ℂ := fun q ↦ ς (SchwartzPhase.single q.1 q.2)
  let neg2 : Lat n × Lat n ≃ Lat n × Lat n :=
    { toFun := fun q ↦ (q.1, -q.2)
      invFun := fun q ↦ (q.1, -q.2)
      left_inv := fun ⟨a, b⟩ ↦ by simp
      right_inv := fun ⟨a, b⟩ ↦ by simp }
  rw [modPhaseENorm_def]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_phasePhaseMeas_top_eq_iSup (stftPhaseDual_continuous _ _)
        (stftPhaseDual_aestronglyMeasurable _ _), eLpNorm_top_count_eq_iSup]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun ⟨⟨m, w⟩, ⟨ξ, l⟩⟩ ↦ ?_
      rw [stftPhaseDual_stdPhaseWindow, eNorm_mul,
        show ‖UnitAddTorus.mFourier (-m) ξ‖ₑ = 1 from by
          rw [← ofReal_norm, UnitAddTorus.norm_mFourier_apply, ENNReal.ofReal_one],
        one_mul]
      exact le_iSup (fun q : Lat n × Lat n ↦ ‖f q‖ₑ) (m, -l)
    · refine iSup_le fun ⟨m, r⟩ ↦ ?_
      have h1 : ‖f (m, r)‖ₑ = ‖stftPhaseDual (stdPhaseWindow n) ς ((m, 0), (0, -r))‖ₑ := by
        rw [stftPhaseDual_stdPhaseWindow, neg_neg]
        simp [UnitAddTorus.mFourier, f]
      rw [h1]
      exact le_iSup (fun Z : PhasePhase n ↦ ‖stftPhaseDual (stdPhaseWindow n) ς Z‖ₑ) _
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    rw [eLpNorm_phasePhaseMeas_eq (stftPhaseDual_aestronglyMeasurable _ _) hp0 hp_top,
      eLpNorm_count_eq_tsum f hp0 hp_top]
    congr 1
    calc (∑' q : Lat n × Lat n, ∫⁻ u : Torus n × Torus n,
          ‖stftPhaseDual (stdPhaseWindow n) ς ((q.1, u.1), (u.2, q.2))‖ₑ ^ p.toReal)
        = ∑' q : Lat n × Lat n, ‖f (neg2 q)‖ₑ ^ p.toReal := by
          refine tsum_congr fun q ↦ ?_
          have hnorm : ∀ u : Torus n × Torus n,
              ‖stftPhaseDual (stdPhaseWindow n) ς ((q.1, u.1), (u.2, q.2))‖ₑ ^ p.toReal =
                ‖f (neg2 q)‖ₑ ^ p.toReal := fun u ↦ by
            rw [stftPhaseDual_stdPhaseWindow, eNorm_mul,
              show ‖UnitAddTorus.mFourier (-q.1) u.2‖ₑ = 1 from by
                rw [← ofReal_norm, UnitAddTorus.norm_mFourier_apply, ENNReal.ofReal_one],
              one_mul]
            simp [neg2, f]
          simp_rw [hnorm]
          exact eLpNorm_torus_prod_one ‖f (neg2 q)‖ₑ hp0 hp_top
      _ = ∑' q : Lat n × Lat n, ‖f q‖ₑ ^ p.toReal :=
          neg2.tsum_eq (fun q ↦ ‖f q‖ₑ ^ p.toReal)

private lemma modPhaseENorm_le_stdPhaseWindow {n : ℕ} (G : SchwartzPhase n) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (ς : SchwartzPhaseDual n) :
    modPhaseENorm G p ς ≤
      ENNReal.ofReal (∑' q : Lat n × Lat n, ‖UnitAddTorus.mFourierCoeff (G q.1) q.2‖) *
        modPhaseENorm (stdPhaseWindow n) p ς := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [modPhaseENorm_def, modPhaseENorm_stdPhaseWindow hp]
  let a : Lat n × Lat n → ℝ≥0∞ := fun q ↦ ‖UnitAddTorus.mFourierCoeff (G q.1) q.2‖ₑ
  let c : Lat n × Lat n → ℝ≥0∞ := fun q ↦ ‖ς (SchwartzPhase.single q.1 q.2)‖ₑ
  have ha_sum : ∑' q : Lat n × Lat n, a q =
      ENNReal.ofReal (∑' q : Lat n × Lat n, ‖UnitAddTorus.mFourierCoeff (G q.1) q.2‖) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) G.summable_mFourierCoeff]
    refine tsum_congr fun q ↦ ?_
    rw [ofReal_norm]
  have hpt : ∀ (m₀ l₀ : Lat n) (w₀ ξ : Torus n),
      ‖stftPhaseDual G ς ((m₀, w₀), (ξ, l₀))‖ₑ ≤
        ∑' q : Lat n × Lat n, a (q.1 - m₀, q.2 - l₀) * c (q.1, -q.2) := by
    intro m₀ l₀ w₀ ξ
    rw [stftPhaseDual_eq_tsum]
    let e : Lat n × Lat n ≃ Lat n × Lat n :=
      { toFun := fun q ↦ (q.1, q.2 - l₀)
        invFun := fun p ↦ (p.1, p.2 + l₀)
        left_inv := fun ⟨a, b⟩ ↦ by simp
        right_inv := fun ⟨a, b⟩ ↦ by simp }
    have hnorm : ‖∑' p : Lat n × Lat n,
        UnitAddTorus.mFourier (-p.1) ξ * UnitAddTorus.mFourier p.2 w₀ *
          conj (UnitAddTorus.mFourierCoeff (G (p.1 - m₀)) p.2) *
            ς (SchwartzPhase.single p.1 (-(p.2 + l₀)))‖ₑ ≤
        ∑' p : Lat n × Lat n, ‖UnitAddTorus.mFourierCoeff (G (p.1 - m₀)) p.2‖ₑ *
          ‖ς (SchwartzPhase.single p.1 (-(p.2 + l₀)))‖ₑ := by
      refine (eNorm_tsum_le_tsum_eNorm (f := fun p : Lat n × Lat n ↦
        UnitAddTorus.mFourier (-p.1) ξ * UnitAddTorus.mFourier p.2 w₀ *
          conj (UnitAddTorus.mFourierCoeff (G (p.1 - m₀)) p.2) *
            ς (SchwartzPhase.single p.1 (-(p.2 + l₀))))).trans ?_
      refine tsum_le_tsum fun p ↦ ?_
      rw [eNorm_mul, eNorm_mul, eNorm_mul,
        show ‖UnitAddTorus.mFourier (-p.1) ξ‖ₑ = 1 from by
          rw [← ofReal_norm, UnitAddTorus.norm_mFourier_apply, ENNReal.ofReal_one],
        show ‖UnitAddTorus.mFourier p.2 w₀‖ₑ = 1 from by
          rw [← ofReal_norm, UnitAddTorus.norm_mFourier_apply, ENNReal.ofReal_one],
        one_mul, one_mul, ← ofReal_norm, Complex.norm_conj, ofReal_norm]
    refine hnorm.trans_eq ?_
    refine (e.tsum_eq fun p ↦ ‖UnitAddTorus.mFourierCoeff (G (p.1 - m₀)) p.2‖ₑ *
      ‖ς (SchwartzPhase.single p.1 (-(p.2 + l₀)))‖ₑ).symm.trans ?_
    refine tsum_congr fun q ↦ ?_
    have he1 : (e q).1 = q.1 := rfl
    have he2 : (e q).2 = q.2 - l₀ := rfl
    rw [he1, he2, sub_add_cancel]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_phasePhaseMeas_top_eq_iSup (stftPhaseDual_continuous _ _)
        (stftPhaseDual_aestronglyMeasurable _ _), eLpNorm_top_count_eq_iSup]
    refine iSup_le fun ⟨⟨m₀, w₀⟩, ⟨ξ, l₀⟩⟩ ↦ (hpt m₀ l₀ w₀ ξ).trans ?_
    calc ∑' q : Lat n × Lat n, a (q.1 - m₀, q.2 - l₀) * c (q.1, -q.2)
        ≤ ∑' q : Lat n × Lat n, a (q.1 - m₀, q.2 - l₀) * ⨆ r : Lat n × Lat n, c r := by
          refine tsum_le_tsum fun q ↦ ?_
          gcongr
          exact le_iSup c (q.1, -q.2)
      _ = (∑' q : Lat n × Lat n, a (q.1 - m₀, q.2 - l₀)) * ⨆ r : Lat n × Lat n, c r :=
          ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (∑' q : Lat n × Lat n, ‖UnitAddTorus.mFourierCoeff (G q.1) q.2‖) *
            ⨆ r : Lat n × Lat n, c r := by
          rw [← ha_sum]
          congr 1
          let s : Lat n × Lat n ≃ Lat n × Lat n :=
            { toFun := fun q ↦ (q.1 - m₀, q.2 - l₀)
              invFun := fun r ↦ (r.1 + m₀, r.2 + l₀)
              left_inv := fun ⟨x, y⟩ ↦ by simp
              right_inv := fun ⟨x, y⟩ ↦ by simp }
          exact s.tsum_eq a
      _ = ENNReal.ofReal (∑' q : Lat n × Lat n, ‖UnitAddTorus.mFourierCoeff (G q.1) q.2‖) *
            ⨆ r : Lat n × Lat n, ‖ς (SchwartzPhase.single r.1 r.2)‖ₑ := rfl
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    let c' : Lat n × Lat n → ℝ≥0∞ := fun q ↦ c (q.1, -q.2)
    let K : Lat n × Lat n → Lat n × Lat n → ℝ≥0∞ := fun z q ↦ a (q.1 - z.1, q.2 - z.2)
    have hschur := TauCeti.eLpNorm_lintegral_mul_le (μ := Measure.count) (ν := Measure.count)
      (k := K) (hk := (measurable_of_countable (Function.uncurry K)).aemeasurable)
      (g := c') (hg := (measurable_of_countable c').aemeasurable) hp
      (hA := Eventually.of_forall fun z ↦ by
        rw [lintegral_count]
        let s : Lat n × Lat n ≃ Lat n × Lat n :=
          { toFun := fun q ↦ (q.1 - z.1, q.2 - z.2)
            invFun := fun r ↦ (r.1 + z.1, r.2 + z.2)
            left_inv := fun ⟨x, y⟩ ↦ by simp
            right_inv := fun ⟨x, y⟩ ↦ by simp }
        exact ((s.tsum_eq a).trans ha_sum).le)
      (hB := Eventually.of_forall fun q ↦ by
        rw [lintegral_count]
        let s : Lat n × Lat n ≃ Lat n × Lat n :=
          { toFun := fun z ↦ (q.1 - z.1, q.2 - z.2)
            invFun := fun r ↦ (q.1 - r.1, q.2 - r.2)
            left_inv := fun ⟨x, y⟩ ↦ by simp
            right_inv := fun ⟨x, y⟩ ↦ by simp }
        exact ((s.tsum_eq a).trans ha_sum).le)
    rw [eLpNorm_phasePhaseMeas_eq (stftPhaseDual_aestronglyMeasurable _ _) hp0 hp_top]
    have hF_le : (∑' z : Lat n × Lat n, ∫⁻ u : Torus n × Torus n,
          ‖stftPhaseDual G ς ((z.1, u.1), (u.2, z.2))‖ₑ ^ p.toReal) ^ (1 / p.toReal) ≤
        eLpNorm (fun z ↦ ∫⁻ q, K z q * c' q ∂Measure.count) p Measure.count := by
      have h1 : (∑' z : Lat n × Lat n, ∫⁻ u : Torus n × Torus n,
            ‖stftPhaseDual G ς ((z.1, u.1), (u.2, z.2))‖ₑ ^ p.toReal) ≤
          ∑' z : Lat n × Lat n, (∫⁻ q, K z q * c' q ∂Measure.count) ^ p.toReal := by
        refine tsum_le_tsum fun ⟨m₀, l₀⟩ ↦ ?_
        calc (∫⁻ u : Torus n × Torus n,
              ‖stftPhaseDual G ς ((m₀, u.1), (u.2, l₀))‖ₑ ^ p.toReal)
            ≤ ∫⁻ _ : Torus n × Torus n,
                (∫⁻ q, K (m₀, l₀) q * c' q ∂Measure.count) ^ p.toReal := by
              refine lintegral_mono fun ⟨w₀, ξ⟩ ↦ ?_
              refine ENNReal.rpow_le_rpow ?_ hpr.le
              rw [lintegral_count]
              exact hpt m₀ l₀ w₀ ξ
          _ = (∫⁻ q, K (m₀, l₀) q * c' q ∂Measure.count) ^ p.toReal :=
              eLpNorm_torus_prod_one _ hp0 hp_top
      refine (ENNReal.rpow_le_rpow h1 (by positivity)).trans_eq ?_
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
        (measurable_of_countable _).aestronglyMeasurable, lintegral_count]
      simp
    refine hF_le.trans (hschur.trans_eq ?_)
    have hce : eLpNorm c' p Measure.count =
        eLpNorm (fun q : Lat n × Lat n ↦ ς (SchwartzPhase.single q.1 q.2)) p Measure.count := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top
          (measurable_of_countable _).aestronglyMeasurable, lintegral_count,
        eLpNorm_count_eq_tsum (fun q : Lat n × Lat n ↦ ς (SchwartzPhase.single q.1 q.2)) hp0 hp_top]
      congr 1
      let s : Lat n × Lat n ≃ Lat n × Lat n :=
        { toFun := fun q ↦ (q.1, -q.2)
          invFun := fun q ↦ (q.1, -q.2)
          left_inv := fun ⟨x, y⟩ ↦ by simp
          right_inv := fun ⟨x, y⟩ ↦ by simp }
      exact s.tsum_eq fun q ↦ c q ^ p.toReal
    rw [hce, mul_comm]
    by_cases h0 : (∑' q : Lat n × Lat n, ‖UnitAddTorus.mFourierCoeff (G q.1) q.2‖) = 0
    · simp [h0, hpr]
    · have hne0 : ENNReal.ofReal
          (∑' q : Lat n × Lat n, ‖UnitAddTorus.mFourierCoeff (G q.1) q.2‖) ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne
          (tsum_nonneg fun _ ↦ norm_nonneg _) (Ne.symm h0))
      rw [← ENNReal.rpow_add (1 - p.toReal⁻¹) p.toReal⁻¹ hne0 ENNReal.ofReal_lt_top.ne,
        sub_add_cancel, ENNReal.rpow_one, mul_comm]

private lemma exists_mFourierCoeff_ne_zero_of_ne_zero {n : ℕ} {G : SchwartzPhase n} (hG : G ≠ 0) :
    ∃ u₀ r₀ : Lat n, UnitAddTorus.mFourierCoeff (G u₀) r₀ ≠ 0 := by
  by_contra h
  push Not at h
  apply hG
  have hs := G.hasSum_single
  have hzero : (fun p : Lat n × Lat n ↦
      UnitAddTorus.mFourierCoeff (G p.1) p.2 • SchwartzPhase.single p.1 p.2) = 0 := by
    ext p k u
    simp [h p.1 p.2]
  rw [hzero] at hs
  exact hs.unique hasSum_zero

private lemma torus_orthog_integral {n : ℕ} (r : Lat n) :
    (∫ w : Torus n, UnitAddTorus.mFourier r w) = if r = 0 then 1 else 0 := by
  have heq : (∫ w : Torus n, UnitAddTorus.mFourier r w) =
      UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier r) 0 := by
    rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    simp [UnitAddTorus.mFourier_zero]
  rw [heq, TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_apply]
  by_cases hr : r = 0 <;> simp [hr, eq_comm]

private lemma stdPhaseWindow_le_modPhaseENorm {n : ℕ} {G : SchwartzPhase n} (u₀ r₀ : Lat n)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (ς : SchwartzPhaseDual n) :
    ‖UnitAddTorus.mFourierCoeff (G u₀) r₀‖ₑ * modPhaseENorm (stdPhaseWindow n) p ς ≤
      modPhaseENorm G p ς := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [modPhaseENorm_stdPhaseWindow hp, modPhaseENorm_def]
  let c : ℂ := conj (UnitAddTorus.mFourierCoeff (G u₀) r₀)
  have hc_norm : ‖c‖ₑ = ‖UnitAddTorus.mFourierCoeff (G u₀) r₀‖ₑ := by
    rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]
  have hslice_eq : ∀ m y : Lat n,
      (∫ w₀ : Torus n, ∫ ξ : Torus n,
        stftPhaseDual G ς ((m - u₀, w₀), (ξ, y - r₀)) *
          UnitAddTorus.mFourier m ξ * UnitAddTorus.mFourier (-r₀) w₀) =
        c * ς (SchwartzPhase.single m (-y)) := by
    intro m y
    let term : Lat n × Lat n → Torus n → Torus n → ℂ := fun p w₀ ξ ↦
      UnitAddTorus.mFourier (m - p.1) ξ * UnitAddTorus.mFourier (p.2 - r₀) w₀ *
        conj (UnitAddTorus.mFourierCoeff (G (p.1 - (m - u₀))) p.2) *
          ς (SchwartzPhase.single p.1 (-(p.2 + (y - r₀))))
    have hpt : ∀ w₀ ξ : Torus n,
        stftPhaseDual G ς ((m - u₀, w₀), (ξ, y - r₀)) *
            UnitAddTorus.mFourier m ξ * UnitAddTorus.mFourier (-r₀) w₀ =
          ∑' p : Lat n × Lat n, term p w₀ ξ := fun w₀ ξ ↦ by
      rw [stftPhaseDual_eq_tsum, ← tsum_mul_right, ← tsum_mul_right]
      refine tsum_congr fun p ↦ ?_
      have h1 : UnitAddTorus.mFourier (-p.1) ξ * UnitAddTorus.mFourier m ξ =
          UnitAddTorus.mFourier (m - p.1) ξ := by
        rw [show m - p.1 = -p.1 + m from by abel, UnitAddTorus.mFourier_add]
      have h2 : UnitAddTorus.mFourier p.2 w₀ * UnitAddTorus.mFourier (-r₀) w₀ =
          UnitAddTorus.mFourier (p.2 - r₀) w₀ := by
        rw [show p.2 - r₀ = p.2 + -r₀ from by abel, UnitAddTorus.mFourier_add]
      calc UnitAddTorus.mFourier (-p.1) ξ * UnitAddTorus.mFourier p.2 w₀ *
            conj (UnitAddTorus.mFourierCoeff (G (p.1 - (m - u₀))) p.2) *
            ς (SchwartzPhase.single p.1 (-(p.2 + (y - r₀)))) *
            UnitAddTorus.mFourier m ξ * UnitAddTorus.mFourier (-r₀) w₀
          = (UnitAddTorus.mFourier (-p.1) ξ * UnitAddTorus.mFourier m ξ) *
              (UnitAddTorus.mFourier p.2 w₀ * UnitAddTorus.mFourier (-r₀) w₀) *
              conj (UnitAddTorus.mFourierCoeff (G (p.1 - (m - u₀))) p.2) *
              ς (SchwartzPhase.single p.1 (-(p.2 + (y - r₀)))) := by ring
        _ = term p w₀ ξ := by rw [h1, h2]
    have hdom : Summable fun p : Lat n × Lat n ↦
        ‖UnitAddTorus.mFourierCoeff (G (p.1 - (m - u₀))) p.2‖ *
          ‖ς (SchwartzPhase.single p.1 (-(p.2 + (y - r₀))))‖ :=
      stftPhaseDual_summable_terms G ς (m - u₀) (y - r₀)
    have hinner : ∀ w₀ : Torus n,
        (∫ ξ : Torus n, ∑' p : Lat n × Lat n, term p w₀ ξ) =
          ∑' p : Lat n × Lat n, ∫ ξ : Torus n, term p w₀ ξ := fun w₀ ↦ by
      refine integral_tsum (fun p ↦ Continuous.aestronglyMeasurable (by fun_prop)) ?_
      refine ne_of_lt ((tsum_le_tsum fun p ↦ ?_).trans_lt hdom.tsum_ofReal_lt_top)
      refine le_of_eq ?_
      calc (∫⁻ ξ : Torus n, ‖term p w₀ ξ‖ₑ)
          = ∫⁻ _ : Torus n, ENNReal.ofReal
              (‖UnitAddTorus.mFourierCoeff (G (p.1 - (m - u₀))) p.2‖ *
                ‖ς (SchwartzPhase.single p.1 (-(p.2 + (y - r₀))))‖) := by
            refine lintegral_congr fun ξ ↦ ?_
            rw [← ofReal_norm, norm_mul, norm_mul, norm_mul, UnitAddTorus.norm_mFourier_apply,
              UnitAddTorus.norm_mFourier_apply, one_mul, one_mul, Complex.norm_conj]
        _ = ENNReal.ofReal (‖UnitAddTorus.mFourierCoeff (G (p.1 - (m - u₀))) p.2‖ *
              ‖ς (SchwartzPhase.single p.1 (-(p.2 + (y - r₀))))‖) := by
            simp [MeasureTheory.measure_univ]
    have hinner_val : ∀ (w₀ : Torus n) (p : Lat n × Lat n),
        (∫ ξ : Torus n, term p w₀ ξ) =
          if p.1 = m then UnitAddTorus.mFourier (p.2 - r₀) w₀ *
            conj (UnitAddTorus.mFourierCoeff (G (p.1 - (m - u₀))) p.2) *
              ς (SchwartzPhase.single p.1 (-(p.2 + (y - r₀)))) else 0 := fun w₀ p ↦ by
      have hfac : (fun ξ : Torus n ↦ term p w₀ ξ) =
          fun ξ ↦ UnitAddTorus.mFourier (m - p.1) ξ *
            (UnitAddTorus.mFourier (p.2 - r₀) w₀ *
              conj (UnitAddTorus.mFourierCoeff (G (p.1 - (m - u₀))) p.2) *
                ς (SchwartzPhase.single p.1 (-(p.2 + (y - r₀))))) := by
        funext ξ; simp only [term]; ring
      rw [hfac, integral_mul_const, torus_orthog_integral (m - p.1)]
      by_cases hp1 : p.1 = m
      · simp [hp1]
      · have hne : m - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hp1)
        simp [hp1, hne]
    simp_rw [hpt, hinner, hinner_val]
    have houter : (∫ w₀ : Torus n, ∑' p : Lat n × Lat n,
          if p.1 = m then UnitAddTorus.mFourier (p.2 - r₀) w₀ *
            conj (UnitAddTorus.mFourierCoeff (G (p.1 - (m - u₀))) p.2) *
              ς (SchwartzPhase.single p.1 (-(p.2 + (y - r₀)))) else 0) =
        ∑' p : Lat n × Lat n, ∫ w₀ : Torus n,
          if p.1 = m then UnitAddTorus.mFourier (p.2 - r₀) w₀ *
            conj (UnitAddTorus.mFourierCoeff (G (p.1 - (m - u₀))) p.2) *
              ς (SchwartzPhase.single p.1 (-(p.2 + (y - r₀)))) else 0 := by
      refine integral_tsum (fun p ↦ by
        by_cases hp1 : p.1 = m
        · simp only [hp1, ↓reduceIte]; exact Continuous.aestronglyMeasurable (by fun_prop)
        · simp only [hp1, ↓reduceIte]; exact aestronglyMeasurable_const) ?_
      refine ne_of_lt ((tsum_le_tsum fun p ↦ ?_).trans_lt hdom.tsum_ofReal_lt_top)
      by_cases hp1 : p.1 = m
      · simp only [hp1, ↓reduceIte]
        refine le_of_eq ?_
        calc (∫⁻ w₀ : Torus n, ‖UnitAddTorus.mFourier (p.2 - r₀) w₀ *
                conj (UnitAddTorus.mFourierCoeff (G (m - (m - u₀))) p.2) *
                ς (SchwartzPhase.single m (-(p.2 + (y - r₀))))‖ₑ)
            = ∫⁻ _ : Torus n, ENNReal.ofReal
                (‖UnitAddTorus.mFourierCoeff (G (m - (m - u₀))) p.2‖ *
                  ‖ς (SchwartzPhase.single m (-(p.2 + (y - r₀))))‖) := by
              refine lintegral_congr fun w₀ ↦ ?_
              rw [← ofReal_norm, norm_mul, norm_mul, UnitAddTorus.norm_mFourier_apply,
                one_mul, Complex.norm_conj]
          _ = ENNReal.ofReal (‖UnitAddTorus.mFourierCoeff (G (m - (m - u₀))) p.2‖ *
                ‖ς (SchwartzPhase.single m (-(p.2 + (y - r₀))))‖) := by
              simp [MeasureTheory.measure_univ]
      · simp only [hp1, ↓reduceIte, eNorm_zero, lintegral_zero, zero_le]
    rw [houter, tsum_eq_single (m, r₀)]
    · simp only [↓reduceIte, sub_self, UnitAddTorus.mFourier_zero, ContinuousMap.coe_one,
        Pi.one_apply, one_mul]
      rw [integral_const, Measure.real_def, MeasureTheory.measure_univ, ENNReal.toReal_one,
        one_smul]
      have hu : m - (m - u₀) = u₀ := by abel
      have hy : -(r₀ + (y - r₀)) = -y := by abel
      rw [hu, hy]
    · rintro ⟨k, r⟩ hkr
      by_cases hkm : k = m
      · subst hkm
        have hr0 : r ≠ r₀ := fun h ↦ hkr (by rw [h])
        simp only [↓reduceIte]
        have hfac : (fun w₀ : Torus n ↦ UnitAddTorus.mFourier (r - r₀) w₀ *
              conj (UnitAddTorus.mFourierCoeff (G (k - (k - u₀))) r) *
                ς (SchwartzPhase.single k (-(r + (y - r₀))))) =
            fun w₀ ↦ UnitAddTorus.mFourier (r - r₀) w₀ *
              (conj (UnitAddTorus.mFourierCoeff (G (k - (k - u₀))) r) *
                ς (SchwartzPhase.single k (-(r + (y - r₀))))) := by
          funext w₀; ring
        rw [hfac, integral_mul_const, torus_orthog_integral (r - r₀)]
        simp [sub_ne_zero.mpr hr0]
      · simp [hkm]
  have hpt_enorm : ∀ m y : Lat n,
      ‖c‖ₑ * ‖ς (SchwartzPhase.single m (-y))‖ₑ ≤
        ∫⁻ u : Torus n × Torus n,
          ‖stftPhaseDual G ς ((m - u₀, u.1), (u.2, y - r₀))‖ₑ := fun m y ↦ by
    have heq : ‖c‖ₑ * ‖ς (SchwartzPhase.single m (-y))‖ₑ =
        ‖∫ w₀ : Torus n, ∫ ξ : Torus n,
          stftPhaseDual G ς ((m - u₀, w₀), (ξ, y - r₀)) *
            UnitAddTorus.mFourier m ξ * UnitAddTorus.mFourier (-r₀) w₀‖ₑ := by
      rw [hslice_eq m y, eNorm_mul]
    rw [heq]
    have hcont : Continuous fun u : Torus n × Torus n ↦
        stftPhaseDual G ς ((m - u₀, u.1), (u.2, y - r₀)) *
          UnitAddTorus.mFourier m u.2 * UnitAddTorus.mFourier (-r₀) u.1 :=
      (((stftPhaseDual_continuous G ς).comp ((continuous_const.prodMk continuous_fst).prodMk
        (continuous_snd.prodMk continuous_const))).mul
          ((UnitAddTorus.mFourier m).continuous.comp continuous_snd)).mul
            ((UnitAddTorus.mFourier (-r₀)).continuous.comp continuous_fst)
    have hint : Integrable (fun u : Torus n × Torus n ↦
        stftPhaseDual G ς ((m - u₀, u.1), (u.2, y - r₀)) *
          UnitAddTorus.mFourier m u.2 * UnitAddTorus.mFourier (-r₀) u.1)
        ((volume : Measure (Torus n)).prod (volume : Measure (Torus n))) :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hprod : (∫ w₀ : Torus n, ∫ ξ : Torus n,
          stftPhaseDual G ς ((m - u₀, w₀), (ξ, y - r₀)) *
            UnitAddTorus.mFourier m ξ * UnitAddTorus.mFourier (-r₀) w₀) =
        ∫ u : Torus n × Torus n,
          stftPhaseDual G ς ((m - u₀, u.1), (u.2, y - r₀)) *
            UnitAddTorus.mFourier m u.2 * UnitAddTorus.mFourier (-r₀) u.1 :=
      (integral_prod _ hint).symm
    rw [hprod]
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ⟨w₀, ξ⟩ ↦ ?_)
    rw [eNorm_mul, eNorm_mul,
      show ‖UnitAddTorus.mFourier m ξ‖ₑ = 1 from by
        rw [← ofReal_norm, UnitAddTorus.norm_mFourier_apply, ENNReal.ofReal_one],
      show ‖UnitAddTorus.mFourier (-r₀) w₀‖ₑ = 1 from by
        rw [← ofReal_norm, UnitAddTorus.norm_mFourier_apply, ENNReal.ofReal_one],
      mul_one, mul_one]
  rcases eq_or_ne p ∞ with rfl | hp_top
  · rw [eLpNorm_top_count_eq_iSup,
      eLpNorm_phasePhaseMeas_top_eq_iSup (stftPhaseDual_continuous _ _)
        (stftPhaseDual_aestronglyMeasurable _ _), ENNReal.mul_iSup]
    refine iSup_le fun ⟨m, r⟩ ↦ ?_
    rw [← hc_norm]
    calc ‖c‖ₑ * ‖ς (SchwartzPhase.single m r)‖ₑ
        = ‖c‖ₑ * ‖ς (SchwartzPhase.single m (-(-r)))‖ₑ := by rw [neg_neg]
      _ ≤ ∫⁻ u : Torus n × Torus n, ‖stftPhaseDual G ς ((m - u₀, u.1), (u.2, -r - r₀))‖ₑ :=
          hpt_enorm m (-r)
      _ ≤ ∫⁻ _ : Torus n × Torus n, ⨆ Z : PhasePhase n, ‖stftPhaseDual G ς Z‖ₑ :=
          lintegral_mono fun u ↦ le_iSup (fun Z ↦ ‖stftPhaseDual G ς Z‖ₑ) _
      _ = ⨆ Z : PhasePhase n, ‖stftPhaseDual G ς Z‖ₑ := by
          rw [lintegral_const, MeasureTheory.measure_univ, mul_one]
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    rw [eLpNorm_count_eq_tsum (fun q : Lat n × Lat n ↦ ς (SchwartzPhase.single q.1 q.2)) hp0 hp_top,
      eLpNorm_phasePhaseMeas_eq (stftPhaseDual_aestronglyMeasurable _ _) hp0 hp_top, ← hc_norm]
    have hc_rpow : ‖c‖ₑ * (∑' q : Lat n × Lat n, ‖ς (SchwartzPhase.single q.1 q.2)‖ₑ ^ p.toReal) ^
          (1 / p.toReal) =
        (∑' q : Lat n × Lat n, (‖c‖ₑ * ‖ς (SchwartzPhase.single q.1 q.2)‖ₑ) ^ p.toReal) ^
          (1 / p.toReal) := by
      rw [show (∑' q : Lat n × Lat n,
          (‖c‖ₑ * ‖ς (SchwartzPhase.single q.1 q.2)‖ₑ) ^ p.toReal) =
          ‖c‖ₑ ^ p.toReal * ∑' q : Lat n × Lat n,
            ‖ς (SchwartzPhase.single q.1 q.2)‖ₑ ^ p.toReal from by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun q ↦ ENNReal.mul_rpow_of_nonneg _ _ hpr.le]
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
        mul_one_div_cancel hpr.ne', ENNReal.rpow_one]
    rw [hc_rpow]
    let shift : Lat n × Lat n ≃ Lat n × Lat n :=
      { toFun := fun q ↦ (q.1 - u₀, -q.2 - r₀)
        invFun := fun q ↦ (q.1 + u₀, -(q.2 + r₀))
        left_inv := fun ⟨a, b⟩ ↦ by ext i <;> simp
        right_inv := fun ⟨a, b⟩ ↦ by ext i <;> simp }
    rw [← shift.tsum_eq (fun q : Lat n × Lat n ↦ ∫⁻ u : Torus n × Torus n,
      ‖stftPhaseDual G ς ((q.1, u.1), (u.2, q.2))‖ₑ ^ p.toReal)]
    refine ENNReal.rpow_le_rpow (tsum_le_tsum fun ⟨m, r⟩ ↦ ?_) (by positivity)
    have hpow : (‖c‖ₑ * ‖ς (SchwartzPhase.single m r)‖ₑ) ^ p.toReal ≤
        (∫⁻ u : Torus n × Torus n, ‖stftPhaseDual G ς ((m - u₀, u.1), (u.2, -r - r₀))‖ₑ) ^
          p.toReal := by
      refine ENNReal.rpow_le_rpow ?_ hpr.le
      have hr2 : r = -(-r) := (neg_neg r).symm
      conv_lhs => rw [hr2]
      exact hpt_enorm m (-r)
    have hjensen : (∫⁻ u : Torus n × Torus n,
          ‖stftPhaseDual G ς ((m - u₀, u.1), (u.2, -r - r₀))‖ₑ) ^ p.toReal ≤
        ∫⁻ u : Torus n × Torus n,
          ‖stftPhaseDual G ς ((m - u₀, u.1), (u.2, -r - r₀))‖ₑ ^ p.toReal := by
      have hm_cont : Continuous fun u : Torus n × Torus n ↦
          stftPhaseDual G ς ((m - u₀, u.1), (u.2, -r - r₀)) :=
        (stftPhaseDual_continuous G ς).comp ((continuous_const.prodMk continuous_fst).prodMk
          (continuous_snd.prodMk continuous_const))
      have hle : eLpNorm (fun u : Torus n × Torus n ↦
            stftPhaseDual G ς ((m - u₀, u.1), (u.2, -r - r₀))) 1 volume ≤
          eLpNorm (fun u : Torus n × Torus n ↦
            stftPhaseDual G ς ((m - u₀, u.1), (u.2, -r - r₀))) p volume :=
        eLpNorm_le_eLpNorm_of_exponent_le hp
      rw [eLpNorm_one_eq_lintegral_eNorm hm_cont.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hm_cont.aestronglyMeasurable] at hle
      exact (ENNReal.rpow_le_rpow hle hpr.le).trans_eq (by
        rw [one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hpr.ne', ENNReal.rpow_one])
    exact hpow.trans hjensen

theorem modPhaseMem_iff_stdPhaseWindow {n : ℕ} {G : SchwartzPhase n} (hG : G ≠ 0) {p : ℝ≥0∞}
    (hp : 1 ≤ p) (ς : SchwartzPhaseDual n) :
    modPhaseMem G p ς ↔ modPhaseMem (stdPhaseWindow n) p ς := by
  obtain ⟨u₀, r₀, hur⟩ := exists_mFourierCoeff_ne_zero_of_ne_zero hG
  have hu_pos : ‖UnitAddTorus.mFourierCoeff (G u₀) r₀‖ₑ ≠ 0 := eNorm_ne_zero.mpr hur
  constructor
  · intro hς
    rw [modPhaseMem_def, MemLp, ← modPhaseENorm_def] at hς ⊢
    have hmul := (stdPhaseWindow_le_modPhaseENorm u₀ r₀ hp ς).trans_lt hς
    rcases (ENNReal.mul_lt_top_iff.mp hmul) with ⟨_, hlt⟩ | h0 | h0
    · exact hlt
    · exact absurd h0 hu_pos
    · rw [h0]; exact ENNReal.zero_lt_top
  · intro hς
    rw [modPhaseMem_def, MemLp, ← modPhaseENorm_def] at hς ⊢
    exact (modPhaseENorm_le_stdPhaseWindow G hp ς).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hς)

theorem modPhaseNorm_equiv {n : ℕ} {G₁ G₂ : SchwartzPhase n} (hG₁ : G₁ ≠ 0) (hG₂ : G₂ ≠ 0)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ ς : SchwartzPhaseDual n,
      modPhaseMem (stdPhaseWindow n) p ς →
        c₁ * modPhaseNorm G₁ p ς ≤ modPhaseNorm G₂ p ς ∧
          modPhaseNorm G₂ p ς ≤ c₂ * modPhaseNorm G₁ p ς := by
  obtain ⟨u₁, r₁, hu₁⟩ := exists_mFourierCoeff_ne_zero_of_ne_zero hG₁
  obtain ⟨u₂, r₂, hu₂⟩ := exists_mFourierCoeff_ne_zero_of_ne_zero hG₂
  let S₁ : ℝ := ∑' q : Lat n × Lat n, ‖UnitAddTorus.mFourierCoeff (G₁ q.1) q.2‖
  let S₂ : ℝ := ∑' q : Lat n × Lat n, ‖UnitAddTorus.mFourierCoeff (G₂ q.1) q.2‖
  have hS₁ : 0 < S₁ := (norm_pos_iff.mpr hu₁).trans_le
    (G₁.summable_mFourierCoeff.le_tsum (u₁, r₁) fun _ _ ↦ norm_nonneg _)
  have hS₂ : 0 < S₂ := (norm_pos_iff.mpr hu₂).trans_le
    (G₂.summable_mFourierCoeff.le_tsum (u₂, r₂) fun _ _ ↦ norm_nonneg _)
  refine ⟨‖UnitAddTorus.mFourierCoeff (G₂ u₂) r₂‖ / S₁,
    S₂ / ‖UnitAddTorus.mFourierCoeff (G₁ u₁) r₁‖, by positivity, by positivity, fun ς hς ↦ ?_⟩
  have h1 : modPhaseENorm G₁ p ς ≠ ∞ :=
    ((modPhaseMem_iff_stdPhaseWindow hG₁ hp ς).mpr hς).eLpNorm_lt_top.ne
  have h2 : modPhaseENorm G₂ p ς ≠ ∞ :=
    ((modPhaseMem_iff_stdPhaseWindow hG₂ hp ς).mpr hς).eLpNorm_lt_top.ne
  have h0 : modPhaseENorm (stdPhaseWindow n) p ς ≠ ∞ := hς.eLpNorm_lt_top.ne
  have h1_up : modPhaseNorm G₁ p ς ≤ S₁ * modPhaseNorm (stdPhaseWindow n) p ς := by
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h0)
      (modPhaseENorm_le_stdPhaseWindow G₁ hp ς)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hS₁.le] at hle
  have h1_lo : ‖UnitAddTorus.mFourierCoeff (G₁ u₁) r₁‖ * modPhaseNorm (stdPhaseWindow n) p ς ≤
      modPhaseNorm G₁ p ς := by
    have hle := ENNReal.toReal_mono h1 (stdPhaseWindow_le_modPhaseENorm u₁ r₁ hp ς)
    rwa [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hle
  have h2_up : modPhaseNorm G₂ p ς ≤ S₂ * modPhaseNorm (stdPhaseWindow n) p ς := by
    have hle := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h0)
      (modPhaseENorm_le_stdPhaseWindow G₂ hp ς)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hS₂.le] at hle
  have h2_lo : ‖UnitAddTorus.mFourierCoeff (G₂ u₂) r₂‖ * modPhaseNorm (stdPhaseWindow n) p ς ≤
      modPhaseNorm G₂ p ς := by
    have hle := ENNReal.toReal_mono h2 (stdPhaseWindow_le_modPhaseENorm u₂ r₂ hp ς)
    rwa [ENNReal.toReal_mul, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] at hle
  constructor
  · calc (‖UnitAddTorus.mFourierCoeff (G₂ u₂) r₂‖ / S₁) * modPhaseNorm G₁ p ς
        ≤ (‖UnitAddTorus.mFourierCoeff (G₂ u₂) r₂‖ / S₁) *
            (S₁ * modPhaseNorm (stdPhaseWindow n) p ς) :=
          mul_le_mul_of_nonneg_left h1_up (by positivity)
      _ = ‖UnitAddTorus.mFourierCoeff (G₂ u₂) r₂‖ * modPhaseNorm (stdPhaseWindow n) p ς := by
          field_simp [hS₁.ne']
      _ ≤ modPhaseNorm G₂ p ς := h2_lo
  · calc modPhaseNorm G₂ p ς
        ≤ S₂ * modPhaseNorm (stdPhaseWindow n) p ς := h2_up
      _ = (S₂ / ‖UnitAddTorus.mFourierCoeff (G₁ u₁) r₁‖) *
            (‖UnitAddTorus.mFourierCoeff (G₁ u₁) r₁‖ * modPhaseNorm (stdPhaseWindow n) p ς) := by
          field_simp [norm_ne_zero_iff.mpr hu₁]
      _ ≤ (S₂ / ‖UnitAddTorus.mFourierCoeff (G₁ u₁) r₁‖) * modPhaseNorm G₁ p ς :=
          mul_le_mul_of_nonneg_left h1_lo (by positivity)

end Papers.arxiv_2202_10791

end
