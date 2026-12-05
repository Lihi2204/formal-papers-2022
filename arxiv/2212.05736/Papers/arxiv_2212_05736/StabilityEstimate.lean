module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of
   mean field type control system with major agent", arXiv:2212.05736,
   https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Stability analysis of mean
field type control system with major agent", arXiv:2212.05736 (v1),
https://arxiv.org/abs/2212.05736. Original paper copyright (c) 2022 Yurii Averboukh, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md.
-/

public import Papers.arxiv_2212_05736.Discrepancy

import TauCeti.Analysis.ODE.Gronwall

/-!
# Discrepancy Functionals, Key Stability Estimate, and Motion Uniqueness

This module formalizes Subsections 6.1–6.2 of Yurii Averboukh, *"Stability analysis of mean
field type control system with major agent"* (`arXiv:2212.05736v1`):

1. **Auxiliary discrepancy functionals `(28)`–`(33)`**:
   `psiMajor` ($\psi$), `tildeA` ($\tilde{a}$), `phiMinor` ($\varphi$), `hatA` ($\hat{a}$),
   `etaMajor` ($\eta$), `barA` ($\bar{a}$), and the unaveraged $(x_0, \xi)$-dependent
   major-control discrepancy `barAMinor`.
2. **A priori trajectory bound and regularity**:
   Gronwall trajectory bound `norm_isMinorTraj_le` and joint continuity of `etaMajor` via
   dominated convergence.
3. **Repaired key stability estimate (Lemma 6.1)**:
   `key_estimate_isMotion` and its specialization `key_estimate_isMotion_indep_fII`.
4. **Uniqueness of motions (Theorem 4.1)**:
   `isMotion_unique`, deduced directly from `key_estimate_isMotion` via the diagonal coupling.

## Main declarations

* `psiMajor`, `tildeA`, `phiMinor`, `hatA`, `etaMajor`, `barA`, `barAMinor`: auxiliary
  discrepancy functionals `(28)`–`(33)` and unaveraged minor-agent major-control discrepancy.
* `norm_isMinorTraj_le`, `continuous_etaMajor`: Gronwall trajectory bound and joint continuity of
  `etaMajor`.
* `key_estimate_isMotion`, `key_estimate_isMotion_indep_fII`: repaired key stability estimate
  (Lemma 6.1).
* `isMotion_unique`: uniqueness of motions for $\mathrm{SLLL}_0[A] \times \mathrm{SLLL}^0[A]$
  dynamics (Theorem 4.1).

## Source correspondence

Source file: `averboukh-stability_DI_ab.tex` (`arXiv:2212.05736v1`).

* Subsection 6.1:
  * Equations `(28)`–`(33)`
    (`\label{key_estimate:intro:tilde_a}`–`\label{key_estimate:intro:bar_a}`):
    `tildeA`, `psiMajor`, `phiMinor`, `hatA`, `etaMajor`, `barA`.
  * Lemma 6.1: `key_estimate_isMotion`,
    `key_estimate_isMotion_indep_fII`.
* Subsection 6.2 (`\label{th:existence}` uniqueness): `isMotion_unique`.

## Formalization Notes

* In `arXiv:2212.05736v1`, Lemma 6.1 (`\label{lm:key_estimate}`, line 359) writes
  $C_2 \int \hat{a}(t, x_0, \xi, x_0', \xi') \, d\pi + C_3 \tilde{a}(t) + C_4 \bar{a}(t)$ with
  (i) $W_p(m_0, m_0')$ instead of $\|\|x_0 - x_0'\|\|_{L^p(\pi)}$ for an arbitrary coupling $\pi$,
  (ii) $L^1(\pi)$ instead of $L^p(\pi)$ for $p > 1$,
  (iii) point evaluations at $t$ instead of $\sup_{s \in [0, t]}$ when applying Gronwall's
  inequality to non-monotone discrepancy norms,
  (iv) $\tilde{a}(t) \in \mathbb{R}^{d'}$ without norm bars, and
  (v) the $\alpha$-averaged discrepancy $\bar{a}(t)$ in place of the $(x_0, \xi)$-dependent
  discrepancy `barAMinor` (which fails when $f_{II}$ depends on $x$, e.g. $f_{II}(t,x,m,y,v)=xv$
  with $m_0 = \frac{1}{2}(\delta_{-1}+\delta_1)$).
  `key_estimate_isMotion` incorporates all five repairs so the estimate holds unconditionally for
  all $1 \le p < \infty$, while `key_estimate_isMotion_indep_fII` recovers $\bar{a}$ when $f_{II}$
  is independent of $x$.
-/

public section

noncomputable section

open Filter Set MeasureTheory TauCeti
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2212_05736

section KeyEstimate

private theorem aestronglyMeasurable_sup_hatA_pair {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {d d' : ℕ}
    {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V]
    (hT : 0 < T) (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') {T₀ : StateSpace d × RelaxedControl T U → CurveSpace T d}
    (hT₀_meas : Measurable T₀)
    (π : Measure ((StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U)))
    (t : TimeInterval T) :
    AEStronglyMeasurable
      (fun z : (StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U) ↦
        ENNReal.ofReal (⨆ s : subTimeInterval T t,
          hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) π := by
  have hrew : (fun z : (StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U) ↦
      ENNReal.ofReal (⨆ s : subTimeInterval T t,
        hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) =
      fun z ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
        hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.1.1 z.2.2) := by
    funext z; congr 1; exact iSup_congr fun s ↦ by simp only [hatA_apply]
  rw [hrew]
  exact aestronglyMeasurable_sup_hatA_on hT f m y hT₀_meas
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst)
    (measurable_snd.comp measurable_snd) t

private theorem aestronglyMeasurable_sup_barAMinor_pair {T : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [MeasurableSpace U]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (hT : 0 < T) (f : MinorDynamics T p d d' U V) (m : C(TimeInterval T, WassSpace p d))
    (y : CurveSpace T d') {T₀ : StateSpace d × RelaxedControl T U → CurveSpace T d}
    (hT₀_meas : Measurable T₀) (ζ ζ' : RelaxedControl T V)
    (π : Measure ((StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U)))
    (t : TimeInterval T) :
    AEStronglyMeasurable
      (fun z : (StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U) ↦
        ENNReal.ofReal (⨆ s : subTimeInterval T t,
          barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ ζ' s.1 z.1.1 z.1.2)) π :=
  aestronglyMeasurable_sup_barAMinor_on hT f m y hT₀_meas
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) ζ ζ' t

/-- Repaired key stability estimate (Lemma 6.1):
for any two motions `(m, y)` and `(m', y')` on `[0, T]`, any coupling `π` of `α` and `α'`, and
any radius `c` bounding both `growthBound ‖y₀‖ (momentNorm p m₀) A T` and
`growthBound ‖y₀'‖ (momentNorm p m₀') A T` with `edistMinor c f f' ≠ ∞` and `edistMajor c g g' ≠ ∞`,
there exist nonnegative constants `C₀, C₁, C₂, C₃, C₄` depending only on `(f, g, c, T)` such that
for all `t : TimeInterval T`:
`dist (m t) (m' t) + ‖y t - y' t‖ ≤ C₀ * (‖x₀ - x₀'‖_{L^p(π)} + ‖y₀ - y₀'‖) +
C₁ * ((edistMinor c f f').toReal + (edistMajor c g g').toReal) +
C₂ * ‖sup_{s ≤ t} hatA ...‖_{L^p(π)} + C₃ * (sup_{s ≤ t} ‖tildeA ...‖) +
C₄ * ‖sup_{s ≤ t} barAMinor ...‖_{L^p(π)}`. -/
theorem key_estimate_isMotion {T A c : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (hT : 0 < T) (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} {g : MajorDynamics T p d d' V}
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    {m₀ : WassSpace p d} {y₀ : StateSpace d'}
    {α : MinorControlDist T p d U m₀} {ζ : RelaxedControl T V}
    {m : C(TimeInterval T, WassSpace p d)} {y : CurveSpace T d'}
    (hmot : IsMotion f g m₀ y₀ α ζ m y)
    (hc : growthBound ‖y₀‖ (momentNorm p m₀) A T ≤ c) :
    ∃ C₀ C₁ C₂ C₃ C₄ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧
      ∀ {f' : MinorDynamics T p d d' U V} {g' : MajorDynamics T p d d' V},
        IsSLLL0 A f' → IsSLLL0Major A g' →
        ∀ {m₀' : WassSpace p d} {y₀' : StateSpace d'}
          {α' : MinorControlDist T p d U m₀'} {ζ' : RelaxedControl T V}
          {m' : C(TimeInterval T, WassSpace p d)} {y' : CurveSpace T d'},
          IsMotion f' g' m₀' y₀' α' ζ' m' y' →
          growthBound ‖y₀'‖ (momentNorm p m₀') A T ≤ c →
          edistMinor c f f' ≠ ∞ → edistMajor c g g' ≠ ∞ →
          ∀ {T₀ T₀' : StateSpace d × RelaxedControl T U → CurveSpace T d},
            Measurable T₀ →
            (∀ q, IsMinorTraj f m y q.1 q.2 ζ (T₀ q)) →
            (∀ r : TimeInterval T,
              ((m r : ProbabilityMeasure (StateSpace d)) : Measure _) =
                (((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
                  Measure _).map fun q ↦ T₀ q r)) →
            Measurable T₀' →
            (∀ q, IsMinorTraj f' m' y' q.1 q.2 ζ' (T₀' q)) →
            (∀ r : TimeInterval T,
              ((m' r : ProbabilityMeasure (StateSpace d)) : Measure _) =
                (((α' : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
                  Measure _).map fun q ↦ T₀' q r)) →
            ∀ {π : Measure ((StateSpace d × RelaxedControl T U) ×
                (StateSpace d × RelaxedControl T U))},
              TauCeti.IsCoupling π
                ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _)
                ((α' : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _) →
              ∀ t : TimeInterval T,
                dist (m t) (m' t) + ‖y t - y' t‖ ≤
                  C₀ * ((eLpNorm (fun z ↦ ‖z.1.1 - z.2.1‖ₑ) p π).toReal + ‖y₀ - y₀'‖) +
                  C₁ * ((edistMinor c f f').toReal + (edistMajor c g g').toReal) +
                  C₂ * (eLpNorm (fun z ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
                    hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) p π).toReal +
                  C₃ * (⨆ s : subTimeInterval T t, ‖tildeA g m y ζ ζ' s.1‖) +
                  C₄ * (eLpNorm (fun z ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
                    barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ ζ' s.1 z.1.1 z.1.2)) p π).toReal := by
  obtain ⟨z_arb⟩ := nonempty_of_isProbabilityMeasure
    (μ := (α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)).toMeasure)
  have : Nonempty U := nonempty_of_relaxedControl hT z_arb.2
  have : Nonempty V := nonempty_of_relaxedControl hT ζ
  have hm_ball : ∀ r : TimeInterval T, momentNorm p (m r) ≤ c := fun r ↦ by
    have h1 := (growthBound_of_isMotion hp0 hp hT hA hf hg hmot r).2
    have h2 : 0 ≤ ‖y r‖ := norm_nonneg _
    linarith
  have hy_ball : ∀ r : TimeInterval T, ‖y r‖ ≤ c := fun r ↦ by
    have h1 := (growthBound_of_isMotion hp0 hp hT hA hf hg hmot r).2
    have h2 : 0 ≤ momentNorm p (m r) := momentNorm_nonneg _ _
    linarith
  have hc_nn : 0 ≤ c := le_trans (momentNorm_nonneg p (m ⟨0, ⟨le_rfl, hT.le⟩⟩))
    (hm_ball ⟨0, ⟨le_rfl, hT.le⟩⟩)
  obtain ⟨BI, BII, hBI, hBII, hLip_fI, hLip_fII⟩ := hf.2 c
  obtain ⟨B', hB', hLip_g⟩ := hg.2 c
  let L : ℝ := max (BI + BII) B'
  have hL : 0 ≤ L := le_trans hB' (le_max_right _ _)
  have hBI_L : BI ≤ L := (le_add_of_nonneg_right hBII).trans (le_max_left _ _)
  have hBII_L : BII ≤ L := (le_add_of_nonneg_left hBI).trans (le_max_left _ _)
  have hB'_L : B' ≤ L := le_max_right _ _
  let E₁ : ℝ := Real.exp (L * T)
  let E₂ : ℝ := Real.exp (L * (E₁ + 1) * T)
  refine ⟨E₁ * E₂, max (5 * T) T * E₁ * E₂, E₁ * E₂, E₂, E₁ * E₂,
    by positivity, by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro f' g' hf' hg' m₀' y₀' α' ζ' m' y' hmot' hc' hdist_f hdist_g
    T₀ T₀' hT₀_meas hT₀_traj hm_map hT₀'_meas hT₀'_traj hm'_map π hπ t
  have hm'_ball : ∀ r : TimeInterval T, momentNorm p (m' r) ≤ c := fun r ↦ by
    have h1 := (growthBound_of_isMotion hp0 hp hT hA hf' hg' hmot' r).2
    have h2 : 0 ≤ ‖y' r‖ := norm_nonneg _
    linarith
  have hy'_ball : ∀ r : TimeInterval T, ‖y' r‖ ≤ c := fun r ↦ by
    have h1 := (growthBound_of_isMotion hp0 hp hT hA hf' hg' hmot' r).2
    have h2 : 0 ≤ momentNorm p (m' r) := momentNorm_nonneg _ _
    linarith
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  let df : ℝ := (edistMinor c f f').toReal
  let dg : ℝ := (edistMajor c g g').toReal
  have hdf_nn : 0 ≤ df := ENNReal.toReal_nonneg
  have hdg_nn : 0 ≤ dg := ENNReal.toReal_nonneg
  let Ω := (StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U)
  let H : Ω → ℝ := fun z ↦ ⨆ s : subTimeInterval T t,
    hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2
  let B_bar : Ω → ℝ := fun z ↦ ⨆ s : subTimeInterval T t,
    barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ ζ' s.1 z.1.1 z.1.2
  let A_tilde : ℝ := ⨆ s : subTimeInterval T t, ‖tildeA g m y ζ ζ' s.1‖
  have hH_nn : ∀ z, 0 ≤ H z := fun z ↦
    le_ciSup_of_le
      (isCompact_range (by
        simp_rw [hatA_apply]
        exact (continuous_norm_setIntegral_sub hT z.1.2 z.2.2 (by
          simp_rw [phiMinor_apply]
          exact f.continuous_fI.comp (continuous_fst.prodMk
            (((T₀ z.1).continuous.comp continuous_fst).prodMk
              ((m.continuous.comp continuous_fst).prodMk
                ((y.continuous.comp continuous_fst).prodMk continuous_snd)))))).comp
          continuous_subtype_val)).bddAbove
      ⟨t, le_rfl⟩ (by rw [hatA_apply]; exact norm_nonneg _)
  have hB_nn : ∀ z, 0 ≤ B_bar z := fun z ↦
    le_ciSup_of_le
      (isCompact_range (by
        simp_rw [barAMinor_apply]
        exact (continuous_norm_setIntegral_sub hT ζ ζ'
          (f.continuous_fII.comp (continuous_fst.prodMk
            (((T₀ z.1).continuous.comp continuous_fst).prodMk
              ((m.continuous.comp continuous_fst).prodMk
                ((y.continuous.comp continuous_fst).prodMk continuous_snd)))))).comp
          continuous_subtype_val)).bddAbove
      ⟨t, le_rfl⟩ (by rw [barAMinor_apply]; exact norm_nonneg _)
  have hH_le : ∀ z (s : subTimeInterval T t),
      hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2 ≤ H z := fun z s ↦
    le_ciSup
      (f := fun r : subTimeInterval T t ↦
        hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) r.1 z.1.1 z.1.2 z.2.1 z.2.2)
      (isCompact_range (by
        simp_rw [hatA_apply]
        exact (continuous_norm_setIntegral_sub hT z.1.2 z.2.2 (by
          simp_rw [phiMinor_apply]
          exact f.continuous_fI.comp (continuous_fst.prodMk
            (((T₀ z.1).continuous.comp continuous_fst).prodMk
              ((m.continuous.comp continuous_fst).prodMk
                ((y.continuous.comp continuous_fst).prodMk continuous_snd)))))).comp
          continuous_subtype_val)).bddAbove s
  have hB_le : ∀ z (s : subTimeInterval T t),
      barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ ζ' s.1 z.1.1 z.1.2 ≤ B_bar z := fun z s ↦
    le_ciSup
      (f := fun r : subTimeInterval T t ↦
        barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ ζ' r.1 z.1.1 z.1.2)
      (isCompact_range (by
        simp_rw [barAMinor_apply]
        exact (continuous_norm_setIntegral_sub hT ζ ζ'
          (f.continuous_fII.comp (continuous_fst.prodMk
            (((T₀ z.1).continuous.comp continuous_fst).prodMk
              ((m.continuous.comp continuous_fst).prodMk
                ((y.continuous.comp continuous_fst).prodMk continuous_snd)))))).comp
          continuous_subtype_val)).bddAbove s
  have hcont_tilde : Continuous (fun s : TimeInterval T ↦ ‖tildeA g m y ζ ζ' s‖) := by
    simp_rw [tildeA_apply]
    exact continuous_norm_setIntegral_sub hT ζ ζ' (continuous_psiMajor g m y)
  have hAtilde_nn : 0 ≤ A_tilde :=
    le_ciSup_of_le (isCompact_range (hcont_tilde.comp continuous_subtype_val)).bddAbove
      ⟨t, le_rfl⟩ (norm_nonneg _)
  have hAtilde_le : ∀ s : subTimeInterval T t, ‖tildeA g m y ζ ζ' s.1‖ ≤ A_tilde := fun s ↦
    le_ciSup (isCompact_range (hcont_tilde.comp continuous_subtype_val)).bddAbove s
  let Wy : TimeInterval T → ℝ := fun r ↦ dist (m r) (m' r) + ‖y r - y' r‖
  have hWy_cont : Continuous Wy :=
    (m.continuous.dist m'.continuous).add (continuous_norm.comp (y.continuous.sub y'.continuous))
  have hWy_nn : ∀ r : TimeInterval T, 0 ≤ Wy r := fun r ↦ add_nonneg dist_nonneg (norm_nonneg _)
  -- Step 1: Pointwise trajectory Gronwall bound on [0, t.1]
  have hx_diff_bound : ∀ (z : Ω) (s : subTimeInterval T t),
      ‖T₀ z.1 s.1 - T₀' z.2 s.1‖ ≤
        E₁ * (‖z.1.1 - z.2.1‖ + 5 * T * df + H z + B_bar z +
          L * ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ)) := by
    intro z s
    let x := T₀ z.1
    let x' := T₀' z.2
    let u₀ : U := Classical.arbitrary U
    let v₀ : V := Classical.arbitrary V
    have hdf_pt : ∀ r : TimeInterval T, ∀ u : U, ∀ v : V,
        ‖f.eval r (x' r) (m' r) (y' r) u v - f'.eval r (x' r) (m' r) (y' r) u v‖ ≤ df := by
      intro r u v
      have hle : ‖f.eval r (x' r) (m' r) (y' r) u v - f'.eval r (x' r) (m' r) (y' r) u v‖ₑ ≤
          edistMinor c f f' := by
        change ‖f.eval r (x' r) (m' r) (y' r) u v - f'.eval r (x' r) (m' r) (y' r) u v‖ₑ ≤
          ⨆ (t : TimeInterval T) (x : StateSpace d)
            (m : WassSpace p d) (_ : m ∈ wassersteinBall p c)
            (y : StateSpace d') (_ : y ∈ stateBall d' c)
            (u : U) (v : V),
            ‖f.eval t x m y u v - f'.eval t x m y u v‖ₑ
        exact le_iSup_of_le r (le_iSup_of_le (x' r)
          (le_iSup_of_le (m' r) (le_iSup_of_le (mem_wassersteinBall_iff.mpr (hm'_ball r))
            (le_iSup_of_le (y' r) (le_iSup_of_le (mem_stateBall_iff.mpr (hy'_ball r))
              (le_iSup_of_le u (le_iSup_of_le v le_rfl)))))))
      rw [← ofReal_norm] at hle
      exact (ENNReal.ofReal_le_iff_le_toReal hdist_f).mp hle
    let u_x : ℝ → ℝ := fun τ ↦ ‖x (clampTime hT.le τ) - x' (clampTime hT.le τ)‖
    have hu_x_cont : Continuous u_x :=
      (continuous_norm.comp (x.continuous.sub x'.continuous)).comp (continuous_clampTime hT.le)
    let C_z : ℝ := ‖z.1.1 - z.2.1‖ + 5 * T * df + H z + B_bar z +
      L * ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ)
    have hu_x_gron : ∀ r ∈ Set.Icc (0 : ℝ) s.1.1,
        u_x r ≤ C_z + L * ∫ τ in (0 : ℝ)..r, u_x τ := by
      intro r hr
      let r' : TimeInterval T := ⟨r, ⟨hr.1, hr.2.trans s.1.2.2⟩⟩
      let r_sub : subTimeInterval T t := ⟨r', hr.2.trans s.2⟩
      have hur : u_x r = ‖x r' - x' r'‖ := by simp only [u_x, r', clampTime_of_mem hT.le r'.2]
      rw [hur, hT₀_traj z.1 r', hT₀'_traj z.2 r']
      let I₁ := ∫ q : TimeInterval T × U in {q | q.1.1 ≤ r'.1},
        f.fI q.1 (x q.1) (m q.1) (y q.1) q.2
          ∂((z.1.2 : FiniteMeasure (TimeInterval T × U)) : Measure _)
      let I₁_m1 := ∫ q : TimeInterval T × U in {q | q.1.1 ≤ r'.1},
        f.fI q.1 (x q.1) (m q.1) (y q.1) q.2
          ∂((z.2.2 : FiniteMeasure (TimeInterval T × U)) : Measure _)
      let I₁_m2 := ∫ q : TimeInterval T × U in {q | q.1.1 ≤ r'.1},
        f.fI q.1 (x' q.1) (m' q.1) (y' q.1) q.2
          ∂((z.2.2 : FiniteMeasure (TimeInterval T × U)) : Measure _)
      let I₁' := ∫ q : TimeInterval T × U in {q | q.1.1 ≤ r'.1},
        f'.fI q.1 (x' q.1) (m' q.1) (y' q.1) q.2
          ∂((z.2.2 : FiniteMeasure (TimeInterval T × U)) : Measure _)
      let I₂ := ∫ q : TimeInterval T × V in {q | q.1.1 ≤ r'.1},
        f.fII q.1 (x q.1) (m q.1) (y q.1) q.2
          ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure _)
      let I₂_m1 := ∫ q : TimeInterval T × V in {q | q.1.1 ≤ r'.1},
        f.fII q.1 (x q.1) (m q.1) (y q.1) q.2
          ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _)
      let I₂_m2 := ∫ q : TimeInterval T × V in {q | q.1.1 ≤ r'.1},
        f.fII q.1 (x' q.1) (m' q.1) (y' q.1) q.2
          ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _)
      let I₂' := ∫ q : TimeInterval T × V in {q | q.1.1 ≤ r'.1},
        f'.fII q.1 (x' q.1) (m' q.1) (y' q.1) q.2
          ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _)
      have hdecomp : (z.1.1 + I₁ + I₂) - (z.2.1 + I₁' + I₂') =
          (z.1.1 - z.2.1) + (I₁ - I₁_m1) + (I₂ - I₂_m1) +
          ((I₁_m1 - I₁_m2) + (I₂_m1 - I₂_m2)) + ((I₁_m2 - I₁') + (I₂_m2 - I₂')) := by abel
      rw [hdecomp]
      have h1 : ‖I₁ - I₁_m1‖ ≤ H z := by
        simpa only [hatA_apply, phiMinor_apply] using hH_le z r_sub
      have h2 : ‖I₂ - I₂_m1‖ ≤ B_bar z := by
        simpa only [barAMinor_apply] using hB_le z r_sub
      have hcont_fI_diff : Continuous (fun q : TimeInterval T × U ↦
          f.fI q.1 (x q.1) (m q.1) (y q.1) q.2 - f.fI q.1 (x' q.1) (m' q.1) (y' q.1) q.2) :=
        (f.continuous_fI.comp (continuous_fst.prodMk ((x.continuous.comp continuous_fst).prodMk
          ((m.continuous.comp continuous_fst).prodMk
            ((y.continuous.comp continuous_fst).prodMk continuous_snd))))).sub
        (f.continuous_fI.comp (continuous_fst.prodMk ((x'.continuous.comp continuous_fst).prodMk
          ((m'.continuous.comp continuous_fst).prodMk
            ((y'.continuous.comp continuous_fst).prodMk continuous_snd)))))
      have hcont_fII_diff : Continuous (fun q : TimeInterval T × V ↦
          f.fII q.1 (x q.1) (m q.1) (y q.1) q.2 - f.fII q.1 (x' q.1) (m' q.1) (y' q.1) q.2) :=
        (f.continuous_fII.comp (continuous_fst.prodMk ((x.continuous.comp continuous_fst).prodMk
          ((m.continuous.comp continuous_fst).prodMk
            ((y.continuous.comp continuous_fst).prodMk continuous_snd))))).sub
        (f.continuous_fII.comp (continuous_fst.prodMk ((x'.continuous.comp continuous_fst).prodMk
          ((m'.continuous.comp continuous_fst).prodMk
            ((y'.continuous.comp continuous_fst).prodMk continuous_snd)))))
      have hcont_xWy : Continuous (fun q : TimeInterval T ↦
          ‖x q - x' q‖ + dist (m q) (m' q) + ‖y q - y' q‖) :=
        ((continuous_norm.comp (x.continuous.sub x'.continuous)).add
          (m.continuous.dist m'.continuous)).add
          (continuous_norm.comp (y.continuous.sub y'.continuous))
      have hsub_I₁ : I₁_m1 - I₁_m2 = ∫ q : TimeInterval T × U in {q | q.1.1 ≤ r'.1},
          (f.fI q.1 (x q.1) (m q.1) (y q.1) q.2 - f.fI q.1 (x' q.1) (m' q.1) (y' q.1) q.2)
          ∂((z.2.2 : FiniteMeasure (TimeInterval T × U)) : Measure _) := by
        dsimp only [I₁_m1, I₁_m2]
        simp_rw [← RelaxedControl.measure_def]
        exact (integral_sub (integrable_of_continuous_relaxedControl z.2.2
          (f.continuous_fI.comp (continuous_fst.prodMk ((x.continuous.comp continuous_fst).prodMk
            ((m.continuous.comp continuous_fst).prodMk
              ((y.continuous.comp continuous_fst).prodMk continuous_snd)))))).integrableOn
          (integrable_of_continuous_relaxedControl z.2.2
            (f.continuous_fI.comp (continuous_fst.prodMk ((x'.continuous.comp continuous_fst).prodMk
              ((m'.continuous.comp continuous_fst).prodMk
                ((y'.continuous.comp continuous_fst).prodMk continuous_snd)))))).integrableOn).symm
      have hsub_I₂ : I₂_m1 - I₂_m2 = ∫ q : TimeInterval T × V in {q | q.1.1 ≤ r'.1},
          (f.fII q.1 (x q.1) (m q.1) (y q.1) q.2 - f.fII q.1 (x' q.1) (m' q.1) (y' q.1) q.2)
          ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _) := by
        dsimp only [I₂_m1, I₂_m2]
        simp_rw [← RelaxedControl.measure_def]
        exact (integral_sub (integrable_of_continuous_relaxedControl ζ'
          (f.continuous_fII.comp (continuous_fst.prodMk ((x.continuous.comp continuous_fst).prodMk
            ((m.continuous.comp continuous_fst).prodMk
              ((y.continuous.comp continuous_fst).prodMk continuous_snd)))))).integrableOn
          (integrable_of_continuous_relaxedControl ζ'
            (f.continuous_fII.comp (continuous_fst.prodMk
              ((x'.continuous.comp continuous_fst).prodMk
                ((m'.continuous.comp continuous_fst).prodMk
                  ((y'.continuous.comp continuous_fst).prodMk
                    continuous_snd)))))).integrableOn).symm
      have h3 : ‖I₁_m1 - I₁_m2‖ ≤ ∫ τ in (0 : ℝ)..r,
          BI * (u_x τ + Wy (clampTime hT.le τ)) := by
        rw [hsub_I₁]
        refine (norm_setIntegral_relaxedControl_le hT.le z.2.2 r' hcont_fI_diff
          ((continuous_const (y := BI)).mul hcont_xWy) fun q ↦ ?_).trans (le_of_eq ?_)
        · exact hLip_fI q.1 (x q.1) (x' q.1) (m q.1) (m' q.1) (y q.1) (y' q.1) q.2
            (hm_ball q.1) (hm'_ball q.1) (hy_ball q.1) (hy'_ball q.1)
        · refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          dsimp only [u_x, Wy, Pi.mul_apply]; ring
      have h4 : ‖I₂_m1 - I₂_m2‖ ≤ ∫ τ in (0 : ℝ)..r,
          BII * (u_x τ + Wy (clampTime hT.le τ)) := by
        rw [hsub_I₂]
        refine (norm_setIntegral_relaxedControl_le hT.le ζ' r' hcont_fII_diff
          ((continuous_const (y := BII)).mul hcont_xWy) fun q ↦ ?_).trans (le_of_eq ?_)
        · exact hLip_fII q.1 (x q.1) (x' q.1) (m q.1) (m' q.1) (y q.1) (y' q.1) q.2
            (hm_ball q.1) (hm'_ball q.1) (hy_ball q.1) (hy'_ball q.1)
        · refine intervalIntegral.integral_congr fun τ _ ↦ ?_
          dsimp only [u_x, Wy, Pi.mul_apply]; ring
      have h34 : ‖(I₁_m1 - I₁_m2) + (I₂_m1 - I₂_m2)‖ ≤
          (L * ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ)) +
            (L * ∫ τ in (0 : ℝ)..r, u_x τ) := by
        have hcont_uxWy : Continuous (fun τ : ℝ ↦ u_x τ + Wy (clampTime hT.le τ)) :=
          hu_x_cont.add (hWy_cont.comp (continuous_clampTime hT.le))
        have hadd := intervalIntegral.integral_add
          (((continuous_const (y := BI)).mul hcont_uxWy).intervalIntegrable
            (u := fun τ ↦ BI * (u_x τ + Wy (clampTime hT.le τ))) (μ := volume) 0 r)
          (((continuous_const (y := BII)).mul hcont_uxWy).intervalIntegrable
            (u := fun τ ↦ BII * (u_x τ + Wy (clampTime hT.le τ))) (μ := volume) 0 r)
        have hsum_int : (∫ τ in (0 : ℝ)..r, BI * (u_x τ + Wy (clampTime hT.le τ))) +
            (∫ τ in (0 : ℝ)..r, BII * (u_x τ + Wy (clampTime hT.le τ))) ≤
            L * ∫ τ in (0 : ℝ)..r, (u_x τ + Wy (clampTime hT.le τ)) := by
          rw [← hadd, ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on hr.1
            (((continuous_const.mul hcont_uxWy).add
              (continuous_const.mul hcont_uxWy)).intervalIntegrable _ _)
            ((continuous_const.mul hcont_uxWy).intervalIntegrable _ _) fun τ _ ↦ ?_
          have hnn : 0 ≤ u_x τ + Wy (clampTime hT.le τ) := add_nonneg (norm_nonneg _) (hWy_nn _)
          calc BI * (u_x τ + Wy (clampTime hT.le τ)) + BII * (u_x τ + Wy (clampTime hT.le τ))
              = (BI + BII) * (u_x τ + Wy (clampTime hT.le τ)) := by ring
            _ ≤ L * (u_x τ + Wy (clampTime hT.le τ)) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) hnn
        have hsplit_r : L * ∫ τ in (0 : ℝ)..r, (u_x τ + Wy (clampTime hT.le τ)) =
            (L * ∫ τ in (0 : ℝ)..r, Wy (clampTime hT.le τ)) +
              (L * ∫ τ in (0 : ℝ)..r, u_x τ) := by
          rw [intervalIntegral.integral_add
              (hu_x_cont.intervalIntegrable (u := u_x) (μ := volume) 0 r)
              ((hWy_cont.comp (continuous_clampTime hT.le)).intervalIntegrable
                (u := fun τ ↦ Wy (clampTime hT.le τ)) (μ := volume) 0 r)]
          ring
        have hmono_s : ∫ τ in (0 : ℝ)..r, Wy (clampTime hT.le τ) ≤
            ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ) :=
          intervalIntegral.integral_mono_interval le_rfl hr.1 hr.2
            (ae_of_all _ fun τ ↦ hWy_nn _)
            ((hWy_cont.comp (continuous_clampTime hT.le)).intervalIntegrable
              (u := fun τ ↦ Wy (clampTime hT.le τ)) (μ := volume) 0 s.1.1)
        calc ‖(I₁_m1 - I₁_m2) + (I₂_m1 - I₂_m2)‖
            ≤ ‖I₁_m1 - I₁_m2‖ + ‖I₂_m1 - I₂_m2‖ := norm_add_le _ _
          _ ≤ L * ∫ τ in (0 : ℝ)..r, (u_x τ + Wy (clampTime hT.le τ)) :=
              (add_le_add h3 h4).trans hsum_int
          _ = (L * ∫ τ in (0 : ℝ)..r, Wy (clampTime hT.le τ)) +
                (L * ∫ τ in (0 : ℝ)..r, u_x τ) :=
              hsplit_r
          _ ≤ (L * ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ)) +
                (L * ∫ τ in (0 : ℝ)..r, u_x τ) :=
              add_le_add (mul_le_mul_of_nonneg_left hmono_s hL) le_rfl
      let ΔI : TimeInterval T → U → StateSpace d := fun q u ↦
        f.fI q (x' q) (m' q) (y' q) u - f'.fI q (x' q) (m' q) (y' q) u
      let ΔII : TimeInterval T → V → StateSpace d := fun q v ↦
        f.fII q (x' q) (m' q) (y' q) v - f'.fII q (x' q) (m' q) (y' q) v
      have hΔ_sum : ∀ q u v, ‖ΔI q u + ΔII q v‖ ≤ df := by
        intro q u v
        have heq : ΔI q u + ΔII q v =
            f.eval q (x' q) (m' q) (y' q) u v - f'.eval q (x' q) (m' q) (y' q) u v := by
          simp only [ΔI, ΔII, MinorDynamics.eval_apply]; abel
        rw [heq]; exact hdf_pt q u v
      have hcont_ΔI : Continuous (fun q : TimeInterval T × U ↦ ΔI q.1 q.2) :=
        (f.continuous_fI.comp (continuous_fst.prodMk ((x'.continuous.comp continuous_fst).prodMk
          ((m'.continuous.comp continuous_fst).prodMk
            ((y'.continuous.comp continuous_fst).prodMk continuous_snd))))).sub
        (f'.continuous_fI.comp (continuous_fst.prodMk ((x'.continuous.comp continuous_fst).prodMk
          ((m'.continuous.comp continuous_fst).prodMk
            ((y'.continuous.comp continuous_fst).prodMk continuous_snd)))))
      have hcont_ΔII : Continuous (fun q : TimeInterval T × V ↦ ΔII q.1 q.2) :=
        (f.continuous_fII.comp (continuous_fst.prodMk ((x'.continuous.comp continuous_fst).prodMk
          ((m'.continuous.comp continuous_fst).prodMk
            ((y'.continuous.comp continuous_fst).prodMk continuous_snd))))).sub
        (f'.continuous_fII.comp (continuous_fst.prodMk ((x'.continuous.comp continuous_fst).prodMk
          ((m'.continuous.comp continuous_fst).prodMk
            ((y'.continuous.comp continuous_fst).prodMk continuous_snd)))))
      have hcont_ΔI0 : Continuous (fun q : TimeInterval T ↦ ΔI q u₀) :=
        hcont_ΔI.comp (continuous_id.prodMk continuous_const)
      have hcont_ΔII0 : Continuous (fun q : TimeInterval T ↦ ΔII q v₀) :=
        hcont_ΔII.comp (continuous_id.prodMk continuous_const)
      have hsub1_eq : I₁_m2 - I₁' =
          (∫ q : TimeInterval T × U in {q | q.1.1 ≤ r'.1}, (ΔI q.1 q.2 - ΔI q.1 u₀)
            ∂((z.2.2 : FiniteMeasure (TimeInterval T × U)) : Measure _)) +
          ∫ τ in (0 : ℝ)..r, ΔI (clampTime hT.le τ) u₀ := by
        rw [← setIntegral_relaxedControl_fst hT.le z.2.2 r' hcont_ΔI0]
        dsimp only [I₁_m2, I₁']
        simp_rw [← RelaxedControl.measure_def]
        have hint_a : IntegrableOn
            (fun q : TimeInterval T × U ↦ ΔI q.1 q.2 - ΔI q.1 u₀)
            {q : TimeInterval T × U | q.1.1 ≤ r'.1} z.2.2.measure :=
          (integrable_of_continuous_relaxedControl z.2.2
            (hcont_ΔI.sub (hcont_ΔI0.comp continuous_fst))).integrableOn
        have hint_b : IntegrableOn
            (fun q : TimeInterval T × U ↦ ΔI q.1 u₀)
            {q : TimeInterval T × U | q.1.1 ≤ r'.1} z.2.2.measure :=
          (integrable_of_continuous_relaxedControl z.2.2
            (hcont_ΔI0.comp continuous_fst)).integrableOn
        have hint_c : IntegrableOn
            (fun q : TimeInterval T × U ↦ f.fI q.1 (x' q.1) (m' q.1) (y' q.1) q.2)
            {q : TimeInterval T × U | q.1.1 ≤ r'.1} z.2.2.measure :=
          (integrable_of_continuous_relaxedControl z.2.2
            (f.continuous_fI.comp (continuous_fst.prodMk
              ((x'.continuous.comp continuous_fst).prodMk
                ((m'.continuous.comp continuous_fst).prodMk
                  ((y'.continuous.comp continuous_fst).prodMk continuous_snd)))))).integrableOn
        have hint_d : IntegrableOn
            (fun q : TimeInterval T × U ↦ f'.fI q.1 (x' q.1) (m' q.1) (y' q.1) q.2)
            {q : TimeInterval T × U | q.1.1 ≤ r'.1} z.2.2.measure :=
          (integrable_of_continuous_relaxedControl z.2.2
            (f'.continuous_fI.comp (continuous_fst.prodMk
              ((x'.continuous.comp continuous_fst).prodMk
                ((m'.continuous.comp continuous_fst).prodMk
                  ((y'.continuous.comp continuous_fst).prodMk continuous_snd)))))).integrableOn
        rw [← integral_sub hint_c hint_d, ← integral_add hint_a hint_b]
        refine setIntegral_congr_fun
          (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).measurableSet
          fun q _ ↦ ?_
        dsimp only [ΔI]; abel
      have hsub2_eq : I₂_m2 - I₂' =
          (∫ q : TimeInterval T × V in {q | q.1.1 ≤ r'.1}, (ΔII q.1 q.2 - ΔII q.1 v₀)
            ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _)) +
          ∫ τ in (0 : ℝ)..r, ΔII (clampTime hT.le τ) v₀ := by
        rw [← setIntegral_relaxedControl_fst hT.le ζ' r' hcont_ΔII0]
        dsimp only [I₂_m2, I₂']
        simp_rw [← RelaxedControl.measure_def]
        have hint_a : IntegrableOn
            (fun q : TimeInterval T × V ↦ ΔII q.1 q.2 - ΔII q.1 v₀)
            {q : TimeInterval T × V | q.1.1 ≤ r'.1} ζ'.measure :=
          (integrable_of_continuous_relaxedControl ζ'
            (hcont_ΔII.sub (hcont_ΔII0.comp continuous_fst))).integrableOn
        have hint_b : IntegrableOn
            (fun q : TimeInterval T × V ↦ ΔII q.1 v₀)
            {q : TimeInterval T × V | q.1.1 ≤ r'.1} ζ'.measure :=
          (integrable_of_continuous_relaxedControl ζ'
            (hcont_ΔII0.comp continuous_fst)).integrableOn
        have hint_c : IntegrableOn
            (fun q : TimeInterval T × V ↦ f.fII q.1 (x' q.1) (m' q.1) (y' q.1) q.2)
            {q : TimeInterval T × V | q.1.1 ≤ r'.1} ζ'.measure :=
          (integrable_of_continuous_relaxedControl ζ'
            (f.continuous_fII.comp (continuous_fst.prodMk
              ((x'.continuous.comp continuous_fst).prodMk
                ((m'.continuous.comp continuous_fst).prodMk
                  ((y'.continuous.comp continuous_fst).prodMk continuous_snd)))))).integrableOn
        have hint_d : IntegrableOn
            (fun q : TimeInterval T × V ↦ f'.fII q.1 (x' q.1) (m' q.1) (y' q.1) q.2)
            {q : TimeInterval T × V | q.1.1 ≤ r'.1} ζ'.measure :=
          (integrable_of_continuous_relaxedControl ζ'
            (f'.continuous_fII.comp (continuous_fst.prodMk
              ((x'.continuous.comp continuous_fst).prodMk
                ((m'.continuous.comp continuous_fst).prodMk
                  ((y'.continuous.comp continuous_fst).prodMk continuous_snd)))))).integrableOn
        rw [← integral_sub hint_c hint_d, ← integral_add hint_a hint_b]
        refine setIntegral_congr_fun
          (isClosed_le (continuous_subtype_val.comp continuous_fst) continuous_const).measurableSet
          fun q _ ↦ ?_
        dsimp only [ΔII]; abel
      have hb_ΔI : ‖∫ q : TimeInterval T × U in {q | q.1.1 ≤ r'.1}, (ΔI q.1 q.2 - ΔI q.1 u₀)
            ∂((z.2.2 : FiniteMeasure (TimeInterval T × U)) : Measure _)‖ ≤ 2 * df * r := by
        refine (norm_setIntegral_relaxedControl_le hT.le z.2.2 r'
          (hcont_ΔI.sub (hcont_ΔI0.comp continuous_fst))
          (continuous_const (y := 2 * df)) fun q ↦ ?_).trans (le_of_eq ?_)
        · have heq : ΔI q.1 q.2 - ΔI q.1 u₀ =
              (ΔI q.1 q.2 + ΔII q.1 v₀) - (ΔI q.1 u₀ + ΔII q.1 v₀) := by abel
          change ‖ΔI q.1 q.2 - ΔI q.1 u₀‖ ≤ 2 * df
          rw [heq]
          calc ‖(ΔI q.1 q.2 + ΔII q.1 v₀) - (ΔI q.1 u₀ + ΔII q.1 v₀)‖
              ≤ ‖ΔI q.1 q.2 + ΔII q.1 v₀‖ + ‖ΔI q.1 u₀ + ΔII q.1 v₀‖ := norm_sub_le _ _
            _ ≤ df + df := add_le_add (hΔ_sum q.1 q.2 v₀) (hΔ_sum q.1 u₀ v₀)
            _ = 2 * df := by ring
        · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
      have hb_ΔII : ‖∫ q : TimeInterval T × V in {q | q.1.1 ≤ r'.1}, (ΔII q.1 q.2 - ΔII q.1 v₀)
            ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _)‖ ≤ 2 * df * r := by
        refine (norm_setIntegral_relaxedControl_le hT.le ζ' r'
          (hcont_ΔII.sub (hcont_ΔII0.comp continuous_fst))
          (continuous_const (y := 2 * df)) fun q ↦ ?_).trans (le_of_eq ?_)
        · have heq : ΔII q.1 q.2 - ΔII q.1 v₀ =
              (ΔI q.1 u₀ + ΔII q.1 q.2) - (ΔI q.1 u₀ + ΔII q.1 v₀) := by abel
          change ‖ΔII q.1 q.2 - ΔII q.1 v₀‖ ≤ 2 * df
          rw [heq]
          calc ‖(ΔI q.1 u₀ + ΔII q.1 q.2) - (ΔI q.1 u₀ + ΔII q.1 v₀)‖
              ≤ ‖ΔI q.1 u₀ + ΔII q.1 q.2‖ + ‖ΔI q.1 u₀ + ΔII q.1 v₀‖ := norm_sub_le _ _
            _ ≤ df + df := add_le_add (hΔ_sum q.1 u₀ q.2) (hΔ_sum q.1 u₀ v₀)
            _ = 2 * df := by ring
        · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
      have hb_Δ0 : ‖(∫ τ in (0 : ℝ)..r, ΔI (clampTime hT.le τ) u₀) +
            (∫ τ in (0 : ℝ)..r, ΔII (clampTime hT.le τ) v₀)‖ ≤ df * r := by
        rw [← intervalIntegral.integral_add
          ((hcont_ΔI0.comp (continuous_clampTime hT.le)).intervalIntegrable
            (u := fun τ ↦ ΔI (clampTime hT.le τ) u₀) (μ := volume) 0 r)
          ((hcont_ΔII0.comp (continuous_clampTime hT.le)).intervalIntegrable
            (u := fun τ ↦ ΔII (clampTime hT.le τ) v₀) (μ := volume) 0 r)]
        calc ‖∫ τ in (0 : ℝ)..r, (ΔI (clampTime hT.le τ) u₀ + ΔII (clampTime hT.le τ) v₀)‖
            ≤ ∫ τ in (0 : ℝ)..r, ‖ΔI (clampTime hT.le τ) u₀ + ΔII (clampTime hT.le τ) v₀‖ :=
              intervalIntegral.norm_integral_le_integral_norm hr.1
          _ ≤ ∫ _ in (0 : ℝ)..r, df :=
              intervalIntegral.integral_mono_on hr.1
                ((continuous_norm.comp ((hcont_ΔI0.add hcont_ΔII0).comp
                  (continuous_clampTime hT.le))).intervalIntegrable _ _)
                intervalIntegrable_const fun τ _ ↦ hΔ_sum _ u₀ v₀
          _ = df * r := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
      have h5 : ‖(I₁_m2 - I₁') + (I₂_m2 - I₂')‖ ≤ 5 * T * df := by
        have hrew : (I₁_m2 - I₁') + (I₂_m2 - I₂') =
            (∫ q : TimeInterval T × U in {q | q.1.1 ≤ r'.1}, (ΔI q.1 q.2 - ΔI q.1 u₀)
              ∂((z.2.2 : FiniteMeasure (TimeInterval T × U)) : Measure _)) +
            (∫ q : TimeInterval T × V in {q | q.1.1 ≤ r'.1}, (ΔII q.1 q.2 - ΔII q.1 v₀)
              ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _)) +
            ((∫ τ in (0 : ℝ)..r, ΔI (clampTime hT.le τ) u₀) +
              (∫ τ in (0 : ℝ)..r, ΔII (clampTime hT.le τ) v₀)) := by
          rw [hsub1_eq, hsub2_eq]; abel
        rw [hrew]
        have hr_T : 5 * df * r ≤ 5 * T * df := by
          have : 5 * df * r ≤ 5 * df * T := mul_le_mul_of_nonneg_left r'.2.2 (by positivity)
          linarith
        calc ‖_‖
            ≤ ‖∫ q : TimeInterval T × U in {q | q.1.1 ≤ r'.1}, (ΔI q.1 q.2 - ΔI q.1 u₀)
                  ∂((z.2.2 : FiniteMeasure (TimeInterval T × U)) : Measure _)‖ +
                ‖∫ q : TimeInterval T × V in {q | q.1.1 ≤ r'.1}, (ΔII q.1 q.2 - ΔII q.1 v₀)
                  ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _)‖ +
                ‖(∫ τ in (0 : ℝ)..r, ΔI (clampTime hT.le τ) u₀) +
                  (∫ τ in (0 : ℝ)..r, ΔII (clampTime hT.le τ) v₀)‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
          _ ≤ 2 * df * r + 2 * df * r + df * r := add_le_add (add_le_add hb_ΔI hb_ΔII) hb_Δ0
          _ = 5 * df * r := by ring
          _ ≤ 5 * T * df := hr_T
      dsimp only [C_z]
      calc ‖(z.1.1 - z.2.1) + (I₁ - I₁_m1) + (I₂ - I₂_m1) +
              ((I₁_m1 - I₁_m2) + (I₂_m1 - I₂_m2)) + ((I₁_m2 - I₁') + (I₂_m2 - I₂'))‖
          ≤ ‖z.1.1 - z.2.1‖ + ‖I₁ - I₁_m1‖ + ‖I₂ - I₂_m1‖ +
              ‖(I₁_m1 - I₁_m2) + (I₂_m1 - I₂_m2)‖ + ‖(I₁_m2 - I₁') + (I₂_m2 - I₂')‖ := by
            repeat first | refine (norm_add_le _ _).trans (add_le_add ?_ ?_) | exact le_rfl
        _ ≤ ‖z.1.1 - z.2.1‖ + H z + B_bar z +
              ((L * ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ)) +
                (L * ∫ τ in (0 : ℝ)..r, u_x τ)) + 5 * T * df :=
            add_le_add (add_le_add (add_le_add (add_le_add le_rfl h1) h2) h34) h5
        _ = (‖z.1.1 - z.2.1‖ + 5 * T * df + H z + B_bar z +
              (L * ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ))) +
              (L * ∫ τ in (0 : ℝ)..r, u_x τ) := by
            ring
    have hgron := TauCeti.le_mul_exp_of_le_add_mul_integral
      hu_x_cont.continuousOn hL hu_x_gron s.1.1 ⟨s.1.2.1, le_rfl⟩
    have hus : u_x s.1.1 = ‖x s.1 - x' s.1‖ := by simp only [u_x, clampTime_of_mem hT.le s.1.2]
    rw [hus, sub_zero] at hgron
    have hCz_nn : 0 ≤ C_z := by
      have : 0 ≤ ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ) :=
        intervalIntegral.integral_nonneg s.1.2.1 fun τ _ ↦ hWy_nn _
      have : 0 ≤ ‖z.1.1 - z.2.1‖ := norm_nonneg _
      have : 0 ≤ H z := hH_nn z
      have : 0 ≤ B_bar z := hB_nn z
      positivity
    refine hgron.trans ?_
    rw [mul_comm C_z]
    exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left s.1.2.2 hL)) hCz_nn
  -- Step 2: Take L^p(π) norm to bound dist (m s.1) (m' s.1)
  let K_x : ℝ := (1 + A * (1 + 2 * c) * T) * Real.exp (A * T)
  have hKx_nn : 0 ≤ K_x := by positivity
  have hx_lin : ∀ (q : StateSpace d × RelaxedControl T U) (r : TimeInterval T),
      ‖T₀ q r‖ ≤ K_x * (1 + ‖q.1‖) := by
    intro q r
    have h1 : ‖q.1‖ + A * (1 + 2 * c) * T ≤ (1 + A * (1 + 2 * c) * T) * (1 + ‖q.1‖) := by
      have hnz : 0 ≤ ‖q.1‖ := norm_nonneg q.1
      have hAT : 0 ≤ A * (1 + 2 * c) * T := by positivity
      calc ‖q.1‖ + A * (1 + 2 * c) * T
          ≤ 1 + ‖q.1‖ + A * (1 + 2 * c) * T + A * (1 + 2 * c) * T * ‖q.1‖ := by
            linarith [mul_nonneg hAT hnz]
        _ = (1 + A * (1 + 2 * c) * T) * (1 + ‖q.1‖) := by ring
    calc ‖T₀ q r‖
        ≤ (‖q.1‖ + A * (1 + 2 * c) * T) * Real.exp (A * T) :=
          norm_isMinorTraj_le hT hA hc_nn hf hm_ball hy_ball (hT₀_traj q) r
      _ ≤ ((1 + A * (1 + 2 * c) * T) * (1 + ‖q.1‖)) * Real.exp (A * T) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = K_x * (1 + ‖q.1‖) := by dsimp only [K_x]; ring
  have hfst : π.map Prod.fst =
      ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _) := hπ.fst_eq
  have hsnd : π.map Prod.snd =
      ((α' : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _) := hπ.snd_eq
  have hn1 : eLpNorm (fun z : Ω ↦ ‖z.1.1‖ₑ) p π = ENNReal.ofReal (momentNorm p m₀) := by
    have h1 : eLpNorm (fun z : Ω ↦ ‖z.1.1‖ₑ) p π =
        eLpNorm (fun x : StateSpace d ↦ ‖x‖ₑ) p ((π.map Prod.fst).map Prod.fst) := by
      rw [eLpNorm_map_measure (by fun_prop) measurable_fst.aemeasurable,
        eLpNorm_map_measure (by fun_prop) measurable_fst.aemeasurable]
      rfl
    have hα_fst : Measure.map Prod.fst
        (α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)).toMeasure =
        (m₀ : ProbabilityMeasure (StateSpace d)).toMeasure :=
      congrArg (fun μ : ProbabilityMeasure (StateSpace d) ↦ μ.toMeasure) α.fst_eq
    rw [h1, hfst, hα_fst, eLpNorm_norm_eq_ofReal_momentNorm m₀]
  have hfin_x0 : eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ) p π ≠ ∞ := by
    have hn2 : eLpNorm (fun z : Ω ↦ ‖z.2.1‖ₑ) p π = ENNReal.ofReal (momentNorm p m₀') := by
      have h1 : eLpNorm (fun z : Ω ↦ ‖z.2.1‖ₑ) p π =
          eLpNorm (fun x : StateSpace d ↦ ‖x‖ₑ) p ((π.map Prod.snd).map Prod.fst) := by
        rw [eLpNorm_map_measure (by fun_prop) measurable_fst.aemeasurable,
          eLpNorm_map_measure (by fun_prop) measurable_snd.aemeasurable]
        rfl
      have hα'_fst : Measure.map Prod.fst
          (α' : ProbabilityMeasure (StateSpace d × RelaxedControl T U)).toMeasure =
          (m₀' : ProbabilityMeasure (StateSpace d)).toMeasure :=
        congrArg (fun μ : ProbabilityMeasure (StateSpace d) ↦ μ.toMeasure) α'.fst_eq
      rw [h1, hsnd, hα'_fst, eLpNorm_norm_eq_ofReal_momentNorm m₀']
    have htri := @eLpNorm_add_le _ ℝ≥0∞ _ _ _ p π
      (fun z : Ω ↦ ‖z.1.1‖ₑ) (fun z : Ω ↦ ‖z.2.1‖ₑ) _ Fact.out
    have hle : eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ) p π ≤
        ENNReal.ofReal (momentNorm p m₀) + ENNReal.ofReal (momentNorm p m₀') := by
      calc eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ) p π
          ≤ eLpNorm (fun z : Ω ↦ ‖z.1.1‖ₑ + ‖z.2.1‖ₑ) p π :=
            eLpNorm_mono_eNorm (by fun_prop) fun z ↦ by
              simpa only [eNorm_eq_self] using eNorm_sub_le
        _ ≤ eLpNorm (fun z : Ω ↦ ‖z.1.1‖ₑ) p π + eLpNorm (fun z : Ω ↦ ‖z.2.1‖ₑ) p π := htri
        _ = _ := by rw [hn1, hn2]
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hle
  have hfin_q1 : eLpNorm (fun z : Ω ↦ ENNReal.ofReal (1 + ‖z.1.1‖)) p π ≠ ∞ := by
    have htri := @eLpNorm_add_le _ ℝ≥0∞ _ _ _ p π
      (fun _ : Ω ↦ (1 : ℝ≥0∞)) (fun z : Ω ↦ ‖z.1.1‖ₑ) _ Fact.out
    have hc1 : eLpNorm (fun _ : Ω ↦ (1 : ℝ≥0∞)) p π = 1 := by
      rw [eLpNorm_const (1 : ℝ≥0∞) hp0 (IsProbabilityMeasure.ne_zero π),
        measure_univ, ENNReal.one_rpow, mul_one, eNorm_eq_self]
    have hle : eLpNorm (fun z : Ω ↦ ENNReal.ofReal (1 + ‖z.1.1‖)) p π ≤
        1 + ENNReal.ofReal (momentNorm p m₀) := by
      calc eLpNorm (fun z : Ω ↦ ENNReal.ofReal (1 + ‖z.1.1‖)) p π
          = eLpNorm (fun z : Ω ↦ (1 : ℝ≥0∞) + ‖z.1.1‖ₑ) p π := by
            refine eLpNorm_congr_ae (ae_of_all _ fun z ↦ ?_)
            dsimp only
            rw [ENNReal.ofReal_add zero_le_one (norm_nonneg _), ENNReal.ofReal_one, ofReal_norm]
        _ ≤ eLpNorm (fun _ : Ω ↦ (1 : ℝ≥0∞)) p π + eLpNorm (fun z : Ω ↦ ‖z.1.1‖ₑ) p π := htri
        _ = _ := by rw [hc1, hn1]
    exact ne_top_of_le_ne_top
      (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top, ENNReal.ofReal_ne_top⟩) hle
  have hae_q1 : AEStronglyMeasurable (fun z : Ω ↦ ENNReal.ofReal (1 + ‖z.1.1‖)) π :=
    (ENNReal.measurable_ofReal.comp (measurable_const.add
      (continuous_norm.measurable.comp (measurable_fst.comp measurable_fst)))).aestronglyMeasurable
  let C_HB : ℝ := 2 * T * A * (1 + K_x + 2 * c)
  have hCHB_nn : 0 ≤ C_HB := by positivity
  have hfin_H : eLpNorm (fun z : Ω ↦ ENNReal.ofReal (H z)) p π ≠ ∞ := by
    have hH_dom : ∀ z : Ω, ENNReal.ofReal (H z) ≤
        ENNReal.ofReal C_HB * ENNReal.ofReal (1 + ‖z.1.1‖) := by
      intro z
      rw [← ENNReal.ofReal_mul hCHB_nn]
      refine ENNReal.ofReal_le_ofReal (ciSup_le fun r ↦ ?_)
      rw [hatA_apply]
      have hb_φ : ∀ q : TimeInterval T × U,
          ‖phiMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) q.1 z.1.1 z.1.2 q.2‖ ≤
            A * (1 + K_x + 2 * c) * (1 + ‖z.1.1‖) := by
        intro q
        rw [phiMinor_apply]
        have hsub := hf.1 q.1 (T₀ z.1 q.1) (m q.1) (y q.1) q.2 (Classical.arbitrary V)
        have hnn2 : 0 ≤ ‖f.fII q.1 (T₀ z.1 q.1) (m q.1) (y q.1) (Classical.arbitrary V)‖ :=
          norm_nonneg _
        have hx1 := hx_lin z.1 q.1
        have hm1 := hm_ball q.1
        have hy1 := hy_ball q.1
        have hnz : 0 ≤ ‖z.1.1‖ := norm_nonneg z.1.1
        have harg : 1 + ‖T₀ z.1 q.1‖ + momentNorm p (m q.1) + ‖y q.1‖ ≤
            (1 + K_x + 2 * c) * (1 + ‖z.1.1‖) := by
          calc 1 + ‖T₀ z.1 q.1‖ + momentNorm p (m q.1) + ‖y q.1‖
              ≤ 1 + K_x * (1 + ‖z.1.1‖) + c + c := by linarith
            _ ≤ 1 + K_x * (1 + ‖z.1.1‖) + 2 * c + (1 + 2 * c) * ‖z.1.1‖ := by
                linarith [mul_nonneg (show 0 ≤ 1 + 2 * c by positivity) hnz]
            _ = (1 + K_x + 2 * c) * (1 + ‖z.1.1‖) := by ring
        calc ‖f.fI q.1 (T₀ z.1 q.1) (m q.1) (y q.1) q.2‖
            ≤ ‖f.fI q.1 (T₀ z.1 q.1) (m q.1) (y q.1) q.2‖ +
                ‖f.fII q.1 (T₀ z.1 q.1) (m q.1) (y q.1) (Classical.arbitrary V)‖ :=
              le_add_of_nonneg_right hnn2
          _ ≤ A * (1 + ‖T₀ z.1 q.1‖ + momentNorm p (m q.1) + ‖y q.1‖) := hsub
          _ ≤ A * ((1 + K_x + 2 * c) * (1 + ‖z.1.1‖)) := mul_le_mul_of_nonneg_left harg hA
          _ = A * (1 + K_x + 2 * c) * (1 + ‖z.1.1‖) := by ring
      have hcont_φ : Continuous (fun q : TimeInterval T × U ↦
          phiMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) q.1 z.1.1 z.1.2 q.2) := by
        simp_rw [phiMinor_apply]
        exact f.continuous_fI.comp (continuous_fst.prodMk
          (((T₀ z.1).continuous.comp continuous_fst).prodMk
            ((m.continuous.comp continuous_fst).prodMk
              ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
      have hi1 := norm_setIntegral_relaxedControl_le hT.le z.1.2 r.1 hcont_φ continuous_const hb_φ
      have hi2 := norm_setIntegral_relaxedControl_le hT.le z.2.2 r.1 hcont_φ continuous_const hb_φ
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hi1 hi2
      have hrT : r.1.1 * (A * (1 + K_x + 2 * c) * (1 + ‖z.1.1‖)) ≤
          T * (A * (1 + K_x + 2 * c) * (1 + ‖z.1.1‖)) :=
        mul_le_mul_of_nonneg_right r.1.2.2 (by positivity)
      exact (norm_sub_le _ _).trans ((add_le_add hi1 hi2).trans (by dsimp only [C_HB]; linarith))
    have hle_norm : eLpNorm (fun z : Ω ↦ ENNReal.ofReal (H z)) p π ≤
        ENNReal.ofReal C_HB * eLpNorm (fun z : Ω ↦ ENNReal.ofReal (1 + ‖z.1.1‖)) p π := by
      rw [← eLpNorm_const_mul_enorm hp0 hp hCHB_nn hae_q1]
      exact eLpNorm_mono_eNorm (aestronglyMeasurable_sup_hatA_pair hT f m y hT₀_meas π t) fun z ↦ by
        simpa only [eNorm_eq_self] using hH_dom z
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_q1) hle_norm
  have hfin_B : eLpNorm (fun z : Ω ↦ ENNReal.ofReal (B_bar z)) p π ≠ ∞ := by
    have hB_dom : ∀ z : Ω, ENNReal.ofReal (B_bar z) ≤
        ENNReal.ofReal C_HB * ENNReal.ofReal (1 + ‖z.1.1‖) := by
      intro z
      rw [← ENNReal.ofReal_mul hCHB_nn]
      refine ENNReal.ofReal_le_ofReal (ciSup_le fun r ↦ ?_)
      rw [barAMinor_apply]
      have hb_ψ : ∀ q : TimeInterval T × V,
          ‖f.fII q.1 (T₀ z.1 q.1) (m q.1) (y q.1) q.2‖ ≤
            A * (1 + K_x + 2 * c) * (1 + ‖z.1.1‖) := by
        intro q
        have hsub := hf.1 q.1 (T₀ z.1 q.1) (m q.1) (y q.1) (Classical.arbitrary U) q.2
        have hnn1 : 0 ≤ ‖f.fI q.1 (T₀ z.1 q.1) (m q.1) (y q.1) (Classical.arbitrary U)‖ :=
          norm_nonneg _
        have hx1 := hx_lin z.1 q.1
        have hm1 := hm_ball q.1
        have hy1 := hy_ball q.1
        have hnz : 0 ≤ ‖z.1.1‖ := norm_nonneg z.1.1
        have harg : 1 + ‖T₀ z.1 q.1‖ + momentNorm p (m q.1) + ‖y q.1‖ ≤
            (1 + K_x + 2 * c) * (1 + ‖z.1.1‖) := by
          calc 1 + ‖T₀ z.1 q.1‖ + momentNorm p (m q.1) + ‖y q.1‖
              ≤ 1 + K_x * (1 + ‖z.1.1‖) + c + c := by linarith
            _ ≤ 1 + K_x * (1 + ‖z.1.1‖) + 2 * c + (1 + 2 * c) * ‖z.1.1‖ := by
                linarith [mul_nonneg (show 0 ≤ 1 + 2 * c by positivity) hnz]
            _ = (1 + K_x + 2 * c) * (1 + ‖z.1.1‖) := by ring
        calc ‖f.fII q.1 (T₀ z.1 q.1) (m q.1) (y q.1) q.2‖
            ≤ ‖f.fI q.1 (T₀ z.1 q.1) (m q.1) (y q.1) (Classical.arbitrary U)‖ +
                ‖f.fII q.1 (T₀ z.1 q.1) (m q.1) (y q.1) q.2‖ :=
              le_add_of_nonneg_left hnn1
          _ ≤ A * (1 + ‖T₀ z.1 q.1‖ + momentNorm p (m q.1) + ‖y q.1‖) := hsub
          _ ≤ A * ((1 + K_x + 2 * c) * (1 + ‖z.1.1‖)) := mul_le_mul_of_nonneg_left harg hA
          _ = A * (1 + K_x + 2 * c) * (1 + ‖z.1.1‖) := by ring
      have hcont_ψ : Continuous (fun q : TimeInterval T × V ↦
          f.fII q.1 (T₀ z.1 q.1) (m q.1) (y q.1) q.2) :=
        f.continuous_fII.comp (continuous_fst.prodMk
          (((T₀ z.1).continuous.comp continuous_fst).prodMk
            ((m.continuous.comp continuous_fst).prodMk
              ((y.continuous.comp continuous_fst).prodMk continuous_snd))))
      have hi1 := norm_setIntegral_relaxedControl_le hT.le ζ r.1 hcont_ψ continuous_const hb_ψ
      have hi2 := norm_setIntegral_relaxedControl_le hT.le ζ' r.1 hcont_ψ continuous_const hb_ψ
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hi1 hi2
      have hrT : r.1.1 * (A * (1 + K_x + 2 * c) * (1 + ‖z.1.1‖)) ≤
          T * (A * (1 + K_x + 2 * c) * (1 + ‖z.1.1‖)) :=
        mul_le_mul_of_nonneg_right r.1.2.2 (by positivity)
      exact (norm_sub_le _ _).trans ((add_le_add hi1 hi2).trans (by dsimp only [C_HB]; linarith))
    have hle_norm : eLpNorm (fun z : Ω ↦ ENNReal.ofReal (B_bar z)) p π ≤
        ENNReal.ofReal C_HB * eLpNorm (fun z : Ω ↦ ENNReal.ofReal (1 + ‖z.1.1‖)) p π := by
      rw [← eLpNorm_const_mul_enorm hp0 hp hCHB_nn hae_q1]
      exact eLpNorm_mono_eNorm (aestronglyMeasurable_sup_barAMinor_pair hT f m y hT₀_meas ζ ζ' π t)
        fun z ↦ by simpa only [eNorm_eq_self] using hB_dom z
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin_q1) hle_norm
  have hm_diff_bound : ∀ s : subTimeInterval T t,
      dist (m s.1) (m' s.1) ≤
        E₁ * ((eLpNorm (fun z ↦ ‖z.1.1 - z.2.1‖ₑ) p π).toReal + 5 * T * df +
          (eLpNorm (fun z ↦ ENNReal.ofReal (H z)) p π).toReal +
          (eLpNorm (fun z ↦ ENNReal.ofReal (B_bar z)) p π).toReal +
          L * ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ)) := by
    intro s
    have hmeas_diff : AEStronglyMeasurable (fun z : Ω ↦ edist (T₀ z.1 s.1) (T₀' z.2 s.1)) π :=
      (continuous_edist.measurable.comp
        (((continuous_evalAt s.1).measurable.comp (hT₀_meas.comp measurable_fst)).prodMk
          ((continuous_evalAt s.1).measurable.comp
            (hT₀'_meas.comp measurable_snd)))).aestronglyMeasurable
    let K_s : ℝ := 5 * T * df + L * ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ)
    have hKs_nn : 0 ≤ K_s := by
      have : 0 ≤ ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ) :=
        intervalIntegral.integral_nonneg s.1.2.1 fun τ _ ↦ hWy_nn _
      positivity
    have hae_sum : AEStronglyMeasurable (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ + ENNReal.ofReal K_s +
        ENNReal.ofReal (H z) + ENNReal.ofReal (B_bar z)) π :=
      (((continuous_eNorm.measurable.comp ((continuous_fst.comp continuous_fst).sub
        (continuous_fst.comp continuous_snd)).measurable).aestronglyMeasurable.add
        aestronglyMeasurable_const).add
        (aestronglyMeasurable_sup_hatA_pair hT f m y hT₀_meas π t)).add
        (aestronglyMeasurable_sup_barAMinor_pair hT f m y hT₀_meas ζ ζ' π t)
    have hdom : eLpNorm (fun z : Ω ↦ edist (T₀ z.1 s.1) (T₀' z.2 s.1)) p π ≤
        ENNReal.ofReal E₁ * (eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ) p π +
          ENNReal.ofReal K_s + eLpNorm (fun z : Ω ↦ ENNReal.ofReal (H z)) p π +
          eLpNorm (fun z : Ω ↦ ENNReal.ofReal (B_bar z)) p π) := by
      have hpoint : ∀ z : Ω, edist (T₀ z.1 s.1) (T₀' z.2 s.1) ≤
          ENNReal.ofReal E₁ * (‖z.1.1 - z.2.1‖ₑ + ENNReal.ofReal K_s +
            ENNReal.ofReal (H z) + ENNReal.ofReal (B_bar z)) := by
        intro z
        rw [edist_dist, dist_eq_norm]
        have hrew : E₁ * (‖z.1.1 - z.2.1‖ + 5 * T * df + H z + B_bar z +
              L * ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ)) =
            E₁ * (‖z.1.1 - z.2.1‖ + K_s + H z + B_bar z) := by dsimp only [K_s]; ring
        calc ENNReal.ofReal ‖T₀ z.1 s.1 - T₀' z.2 s.1‖
            ≤ ENNReal.ofReal (E₁ * (‖z.1.1 - z.2.1‖ + K_s + H z + B_bar z)) :=
              ENNReal.ofReal_le_ofReal (hrew ▸ hx_diff_bound z s)
          _ = ENNReal.ofReal E₁ * ENNReal.ofReal (‖z.1.1 - z.2.1‖ + K_s + H z + B_bar z) :=
              ENNReal.ofReal_mul (by positivity)
          _ = ENNReal.ofReal E₁ * (‖z.1.1 - z.2.1‖ₑ + ENNReal.ofReal K_s +
                ENNReal.ofReal (H z) + ENNReal.ofReal (B_bar z)) := by
              congr 1
              have h_nn1 : 0 ≤ ‖z.1.1 - z.2.1‖ + K_s + H z := by
                have := norm_nonneg (z.1.1 - z.2.1); have := hH_nn z; positivity
              rw [ENNReal.ofReal_add h_nn1 (hB_nn z),
                ENNReal.ofReal_add (by have := norm_nonneg (z.1.1 - z.2.1); positivity) (hH_nn z),
                ENNReal.ofReal_add (norm_nonneg _) hKs_nn, ofReal_norm]
      have hK_norm : eLpNorm (fun _ : Ω ↦ ENNReal.ofReal K_s) p π = ENNReal.ofReal K_s := by
        rw [eLpNorm_const (ENNReal.ofReal K_s) hp0 (IsProbabilityMeasure.ne_zero π),
          measure_univ, ENNReal.one_rpow, mul_one, eNorm_eq_self]
      have ht1 := @eLpNorm_add_le _ ℝ≥0∞ _ _ _ p π
        (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ + ENNReal.ofReal K_s + ENNReal.ofReal (H z))
        (fun z : Ω ↦ ENNReal.ofReal (B_bar z)) _ Fact.out
      have ht2 := @eLpNorm_add_le _ ℝ≥0∞ _ _ _ p π
        (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ + ENNReal.ofReal K_s)
        (fun z : Ω ↦ ENNReal.ofReal (H z)) _ Fact.out
      have ht3 := @eLpNorm_add_le _ ℝ≥0∞ _ _ _ p π
        (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ) (fun _ : Ω ↦ ENNReal.ofReal K_s) _ Fact.out
      calc eLpNorm (fun z : Ω ↦ edist (T₀ z.1 s.1) (T₀' z.2 s.1)) p π
          ≤ eLpNorm (fun z : Ω ↦ ENNReal.ofReal E₁ * (‖z.1.1 - z.2.1‖ₑ +
              ENNReal.ofReal K_s + ENNReal.ofReal (H z) + ENNReal.ofReal (B_bar z))) p π :=
            eLpNorm_mono_eNorm hmeas_diff fun z ↦ by simpa only [eNorm_eq_self] using hpoint z
        _ = ENNReal.ofReal E₁ * eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ +
              ENNReal.ofReal K_s + ENNReal.ofReal (H z) + ENNReal.ofReal (B_bar z)) p π :=
            eLpNorm_const_mul_enorm hp0 hp (by positivity) hae_sum
        _ ≤ ENNReal.ofReal E₁ * (eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ) p π +
              ENNReal.ofReal K_s + eLpNorm (fun z : Ω ↦ ENNReal.ofReal (H z)) p π +
              eLpNorm (fun z : Ω ↦ ENNReal.ofReal (B_bar z)) p π) := by
            refine mul_le_mul_of_nonneg_left ?_ zero_le
            calc eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ + ENNReal.ofReal K_s +
                    ENNReal.ofReal (H z) + ENNReal.ofReal (B_bar z)) p π
                ≤ eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ + ENNReal.ofReal K_s +
                    ENNReal.ofReal (H z)) p π +
                  eLpNorm (fun z : Ω ↦ ENNReal.ofReal (B_bar z)) p π := ht1
              _ ≤ eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ + ENNReal.ofReal K_s) p π +
                  eLpNorm (fun z : Ω ↦ ENNReal.ofReal (H z)) p π +
                  eLpNorm (fun z : Ω ↦ ENNReal.ofReal (B_bar z)) p π := add_le_add ht2 le_rfl
              _ ≤ eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ) p π +
                  eLpNorm (fun _ : Ω ↦ ENNReal.ofReal K_s) p π +
                  eLpNorm (fun z : Ω ↦ ENNReal.ofReal (H z)) p π +
                  eLpNorm (fun z : Ω ↦ ENNReal.ofReal (B_bar z)) p π :=
                  add_le_add (add_le_add ht3 le_rfl) le_rfl
              _ = _ := by rw [hK_norm]
    have hrhs_ne_top : ENNReal.ofReal E₁ * (eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ) p π +
          ENNReal.ofReal K_s + eLpNorm (fun z : Ω ↦ ENNReal.ofReal (H z)) p π +
          eLpNorm (fun z : Ω ↦ ENNReal.ofReal (B_bar z)) p π) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
          ⟨hfin_x0, ENNReal.ofReal_ne_top⟩, hfin_H⟩, hfin_B⟩)
    have hdist_le := dist_map_le_eLpNorm_coupling hπ
      ((continuous_evalAt s.1).measurable.comp hT₀_meas)
      ((continuous_evalAt s.1).measurable.comp hT₀'_meas)
      (hm_map s.1) (hm'_map s.1) (ne_top_of_le_ne_top hrhs_ne_top hdom)
    have htoReal : (ENNReal.ofReal E₁ * (eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ) p π +
          ENNReal.ofReal K_s + eLpNorm (fun z : Ω ↦ ENNReal.ofReal (H z)) p π +
          eLpNorm (fun z : Ω ↦ ENNReal.ofReal (B_bar z)) p π)).toReal =
        E₁ * ((eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ) p π).toReal + K_s +
          (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (H z)) p π).toReal +
          (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (B_bar z)) p π).toReal) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
          ⟨hfin_x0, ENNReal.ofReal_ne_top⟩, hfin_H⟩) hfin_B,
        ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin_x0, ENNReal.ofReal_ne_top⟩) hfin_H,
        ENNReal.toReal_add hfin_x0 ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hKs_nn]
    calc dist (m s.1) (m' s.1)
        ≤ (eLpNorm (fun z : Ω ↦ edist (T₀ z.1 s.1) (T₀' z.2 s.1)) p π).toReal := hdist_le
      _ ≤ (ENNReal.ofReal E₁ * (eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ) p π +
            ENNReal.ofReal K_s + eLpNorm (fun z : Ω ↦ ENNReal.ofReal (H z)) p π +
            eLpNorm (fun z : Ω ↦ ENNReal.ofReal (B_bar z)) p π)).toReal :=
          ENNReal.toReal_mono hrhs_ne_top hdom
      _ = E₁ * ((eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ) p π).toReal + 5 * T * df +
            (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (H z)) p π).toReal +
            (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (B_bar z)) p π).toReal +
            L * ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ)) := by
          rw [htoReal]; dsimp only [K_s]; ring
  -- Step 3: Major-agent trajectory bound on [0, t.1]
  have hy_diff_bound : ∀ s : subTimeInterval T t,
      ‖y s.1 - y' s.1‖ ≤ ‖y₀ - y₀'‖ + T * dg + A_tilde +
        L * ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ) := by
    intro s
    obtain ⟨_, hy_traj, _, _, _, _, _⟩ := hmot
    obtain ⟨_, hy'_traj, _, _, _, _, _⟩ := hmot'
    rw [hy_traj s.1, hy'_traj s.1]
    let J := ∫ q : TimeInterval T × V in {q | q.1.1 ≤ s.1.1},
      g.g q.1 (y q.1) (m q.1) q.2 ∂((ζ : FiniteMeasure (TimeInterval T × V)) : Measure _)
    let J_m1 := ∫ q : TimeInterval T × V in {q | q.1.1 ≤ s.1.1},
      g.g q.1 (y q.1) (m q.1) q.2 ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _)
    let J_m2 := ∫ q : TimeInterval T × V in {q | q.1.1 ≤ s.1.1},
      g.g q.1 (y' q.1) (m' q.1) q.2 ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _)
    let J' := ∫ q : TimeInterval T × V in {q | q.1.1 ≤ s.1.1},
      g'.g q.1 (y' q.1) (m' q.1) q.2 ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _)
    have hdecomp : (y₀ + J) - (y₀' + J') =
        (y₀ - y₀') + (J - J_m1) + (J_m1 - J_m2) + (J_m2 - J') := by abel
    rw [hdecomp]
    have h1 : ‖J - J_m1‖ ≤ A_tilde := by
      simpa only [tildeA_apply, psiMajor_apply] using hAtilde_le s
    have hcont_g_diff : Continuous (fun q : TimeInterval T × V ↦
        g.g q.1 (y q.1) (m q.1) q.2 - g.g q.1 (y' q.1) (m' q.1) q.2) :=
      (g.continuous_g.comp (continuous_fst.prodMk ((y.continuous.comp continuous_fst).prodMk
        ((m.continuous.comp continuous_fst).prodMk continuous_snd)))).sub
      (g.continuous_g.comp (continuous_fst.prodMk ((y'.continuous.comp continuous_fst).prodMk
        ((m'.continuous.comp continuous_fst).prodMk continuous_snd))))
    have hsub_J12 : J_m1 - J_m2 = ∫ q : TimeInterval T × V in {q | q.1.1 ≤ s.1.1},
        (g.g q.1 (y q.1) (m q.1) q.2 - g.g q.1 (y' q.1) (m' q.1) q.2)
        ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _) := by
      dsimp only [J_m1, J_m2]
      simp_rw [← RelaxedControl.measure_def]
      exact (integral_sub (integrable_of_continuous_relaxedControl ζ'
        (g.continuous_g.comp (continuous_fst.prodMk ((y.continuous.comp continuous_fst).prodMk
          ((m.continuous.comp continuous_fst).prodMk continuous_snd))))).integrableOn
        (integrable_of_continuous_relaxedControl ζ'
          (g.continuous_g.comp (continuous_fst.prodMk ((y'.continuous.comp continuous_fst).prodMk
            ((m'.continuous.comp continuous_fst).prodMk continuous_snd))))).integrableOn).symm
    have h2 : ‖J_m1 - J_m2‖ ≤ L * ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ) := by
      rw [hsub_J12]
      refine (norm_setIntegral_relaxedControl_le hT.le ζ' s.1 hcont_g_diff
        ((continuous_const (y := L)).mul hWy_cont) fun q ↦ ?_).trans ?_
      · calc ‖g.g q.1 (y q.1) (m q.1) q.2 - g.g q.1 (y' q.1) (m' q.1) q.2‖
            ≤ B' * (‖y q.1 - y' q.1‖ + dist (m q.1) (m' q.1)) :=
              hLip_g q.1 (y q.1) (y' q.1) (m q.1) (m' q.1) q.2
                (hy_ball q.1) (hy'_ball q.1) (hm_ball q.1) (hm'_ball q.1)
          _ ≤ L * Wy q.1 := by
              have hnn : 0 ≤ ‖y q.1 - y' q.1‖ + dist (m q.1) (m' q.1) :=
                add_nonneg (norm_nonneg _) dist_nonneg
              calc B' * (‖y q.1 - y' q.1‖ + dist (m q.1) (m' q.1))
                  ≤ L * (‖y q.1 - y' q.1‖ + dist (m q.1) (m' q.1)) :=
                    mul_le_mul_of_nonneg_right hB'_L hnn
                _ = L * Wy q.1 := by dsimp only [Wy]; ring
      · dsimp only [Pi.mul_apply]
        rw [intervalIntegral.integral_const_mul]
    have hcont_gg'_diff : Continuous (fun q : TimeInterval T × V ↦
        g.g q.1 (y' q.1) (m' q.1) q.2 - g'.g q.1 (y' q.1) (m' q.1) q.2) :=
      (g.continuous_g.comp (continuous_fst.prodMk ((y'.continuous.comp continuous_fst).prodMk
        ((m'.continuous.comp continuous_fst).prodMk continuous_snd)))).sub
      (g'.continuous_g.comp (continuous_fst.prodMk ((y'.continuous.comp continuous_fst).prodMk
        ((m'.continuous.comp continuous_fst).prodMk continuous_snd))))
    have hsub_J2' : J_m2 - J' = ∫ q : TimeInterval T × V in {q | q.1.1 ≤ s.1.1},
        (g.g q.1 (y' q.1) (m' q.1) q.2 - g'.g q.1 (y' q.1) (m' q.1) q.2)
        ∂((ζ' : FiniteMeasure (TimeInterval T × V)) : Measure _) := by
      dsimp only [J_m2, J']
      simp_rw [← RelaxedControl.measure_def]
      exact (integral_sub (integrable_of_continuous_relaxedControl ζ'
        (g.continuous_g.comp (continuous_fst.prodMk ((y'.continuous.comp continuous_fst).prodMk
          ((m'.continuous.comp continuous_fst).prodMk continuous_snd))))).integrableOn
        (integrable_of_continuous_relaxedControl ζ'
          (g'.continuous_g.comp (continuous_fst.prodMk ((y'.continuous.comp continuous_fst).prodMk
            ((m'.continuous.comp continuous_fst).prodMk continuous_snd))))).integrableOn).symm
    have h3 : ‖J_m2 - J'‖ ≤ T * dg := by
      rw [hsub_J2']
      refine (norm_setIntegral_relaxedControl_le hT.le ζ' s.1 hcont_gg'_diff
        (continuous_const (y := dg)) fun q ↦ ?_).trans ?_
      · have hle : ‖g.g q.1 (y' q.1) (m' q.1) q.2 - g'.g q.1 (y' q.1) (m' q.1) q.2‖ₑ ≤
            edistMajor c g g' := by
          change ‖g.g q.1 (y' q.1) (m' q.1) q.2 - g'.g q.1 (y' q.1) (m' q.1) q.2‖ₑ ≤
            ⨆ (t : TimeInterval T) (y : StateSpace d') (_ : y ∈ stateBall d' c)
              (m : WassSpace p d) (_ : m ∈ wassersteinBall p c) (v : V),
              ‖g.g t y m v - g'.g t y m v‖ₑ
          exact le_iSup_of_le q.1 (le_iSup_of_le (y' q.1)
            (le_iSup_of_le (mem_stateBall_iff.mpr (hy'_ball q.1))
              (le_iSup_of_le (m' q.1) (le_iSup_of_le (mem_wassersteinBall_iff.mpr (hm'_ball q.1))
                (le_iSup_of_le q.2 le_rfl)))))
        rw [← ofReal_norm] at hle
        exact (ENNReal.ofReal_le_iff_le_toReal hdist_g).mp hle
      · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        exact mul_le_mul_of_nonneg_right s.1.2.2 hdg_nn
    have hsum : ‖y₀ - y₀'‖ + ‖J - J_m1‖ + ‖J_m1 - J_m2‖ + ‖J_m2 - J'‖ ≤
        ‖y₀ - y₀'‖ + T * dg + A_tilde + L * ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ) := by
      have ha : ‖y₀ - y₀'‖ + ‖J - J_m1‖ ≤ ‖y₀ - y₀'‖ + A_tilde := add_le_add_right h1 _
      have hb : ‖y₀ - y₀'‖ + ‖J - J_m1‖ + ‖J_m1 - J_m2‖ ≤
          ‖y₀ - y₀'‖ + A_tilde + (L * ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ)) :=
        add_le_add ha h2
      have hc2 : ‖y₀ - y₀'‖ + ‖J - J_m1‖ + ‖J_m1 - J_m2‖ + ‖J_m2 - J'‖ ≤
          (‖y₀ - y₀'‖ + A_tilde + (L * ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ))) + T * dg :=
        add_le_add hb h3
      linarith
    calc ‖(y₀ - y₀') + (J - J_m1) + (J_m1 - J_m2) + (J_m2 - J')‖
        ≤ ‖y₀ - y₀'‖ + ‖J - J_m1‖ + ‖J_m1 - J_m2‖ + ‖J_m2 - J'‖ := by
          repeat first | refine (norm_add_le _ _).trans (add_le_add ?_ ?_) | exact le_rfl
      _ ≤ ‖y₀ - y₀'‖ + T * dg + A_tilde + L * ∫ τ in (0 : ℝ)..s.1.1, Wy (clampTime hT.le τ) :=
          hsum
  -- Step 4: Sum and apply Gronwall's inequality on [0, t.1]
  let w : ℝ → ℝ := fun τ ↦ Wy (clampTime hT.le τ)
  have hw_cont : Continuous w := hWy_cont.comp (continuous_clampTime hT.le)
  let C_tot : ℝ :=
    E₁ * ((eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ) p π).toReal + ‖y₀ - y₀'‖) +
    max (5 * T) T * E₁ * (df + dg) +
    E₁ * (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (H z)) p π).toReal +
    A_tilde +
    E₁ * (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (B_bar z)) p π).toReal
  have hw_gron : ∀ r ∈ Set.Icc (0 : ℝ) t.1,
      w r ≤ C_tot + (L * (E₁ + 1)) * ∫ τ in (0 : ℝ)..r, w τ := by
    intro r hr
    let r' : TimeInterval T := ⟨r, ⟨hr.1, hr.2.trans t.2.2⟩⟩
    let r_sub : subTimeInterval T t := ⟨r', hr.2⟩
    have hwr : w r = dist (m r') (m' r') + ‖y r' - y' r'‖ := by
      simp only [w, Wy, r', clampTime_of_mem hT.le r'.2]
    rw [hwr]
    have hm_r := hm_diff_bound r_sub
    have hy_r := hy_diff_bound r_sub
    have hE1_ge1 : 1 ≤ E₁ := Real.one_le_exp (mul_nonneg hL hT.le)
    have h1_y0 : ‖y₀ - y₀'‖ ≤ E₁ * ‖y₀ - y₀'‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hE1_ge1
    have h1_dg : T * dg ≤ max (5 * T) T * E₁ * dg := by
      have hT_le : T ≤ max (5 * T) T * E₁ :=
        (le_max_right (5 * T) T).trans (le_mul_of_one_le_right (by positivity) hE1_ge1)
      exact mul_le_mul_of_nonneg_right hT_le hdg_nn
    have h1_df : E₁ * (5 * T * df) ≤ max (5 * T) T * E₁ * df := by
      have h5_le : 5 * T ≤ max (5 * T) T := le_max_left _ _
      calc E₁ * (5 * T * df)
          = (5 * T) * E₁ * df := by ring
        _ ≤ max (5 * T) T * E₁ * df :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h5_le (by positivity)) hdf_nn
    have h_int_eq : E₁ * (L * ∫ τ in (0 : ℝ)..r, Wy (clampTime hT.le τ)) +
          L * ∫ τ in (0 : ℝ)..r, Wy (clampTime hT.le τ) =
        L * (E₁ + 1) * ∫ τ in (0 : ℝ)..r, w τ := by dsimp only [w]; ring
    dsimp only [C_tot]
    linarith
  have hgron_final := TauCeti.le_mul_exp_of_le_add_mul_integral
    hw_cont.continuousOn (by positivity) hw_gron t.1 ⟨t.2.1, le_rfl⟩
  have hwt : w t.1 = dist (m t) (m' t) + ‖y t - y' t‖ := by
    simp only [w, Wy, clampTime_of_mem hT.le t.2]
  rw [hwt, sub_zero] at hgron_final
  have hCtot_nn : 0 ≤ C_tot := by
    have : 0 ≤ (eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ) p π).toReal := ENNReal.toReal_nonneg
    have : 0 ≤ ‖y₀ - y₀'‖ := norm_nonneg _
    have : 0 ≤ (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (H z)) p π).toReal := ENNReal.toReal_nonneg
    have : 0 ≤ (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (B_bar z)) p π).toReal := ENNReal.toReal_nonneg
    positivity
  have hexp_le : Real.exp (L * (E₁ + 1) * t.1) ≤ E₂ :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 (by positivity))
  calc dist (m t) (m' t) + ‖y t - y' t‖
      ≤ C_tot * Real.exp (L * (E₁ + 1) * t.1) := hgron_final
    _ ≤ C_tot * E₂ := mul_le_mul_of_nonneg_left hexp_le hCtot_nn
    _ = E₁ * E₂ * ((eLpNorm (fun z : Ω ↦ ‖z.1.1 - z.2.1‖ₑ) p π).toReal + ‖y₀ - y₀'‖) +
          max (5 * T) T * E₁ * E₂ * (df + dg) +
          E₁ * E₂ * (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (H z)) p π).toReal +
          E₂ * A_tilde +
          E₁ * E₂ * (eLpNorm (fun z : Ω ↦ ENNReal.ofReal (B_bar z)) p π).toReal := by
        dsimp only [C_tot]; ring

/-- Specialization of `key_estimate_isMotion` when `f.fII` is independent of the minor state `x`,
recovering the exact averaged discrepancy `barA` `(33)` of Lemma 6.1. -/
theorem key_estimate_isMotion_indep_fII {T A c : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : p ≠ 0)
    (hp : p ≠ ∞) {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (hT : 0 < T) (hA : 0 ≤ A)
    {f f' : MinorDynamics T p d d' U V} {g g' : MajorDynamics T p d d' V}
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    (hf' : IsSLLL0 A f') (hg' : IsSLLL0Major A g')
    (hindep : ∀ t x₁ x₂ m y v, f.fII t x₁ m y v = f.fII t x₂ m y v)
    {m₀ m₀' : WassSpace p d} {y₀ y₀' : StateSpace d'}
    {α : MinorControlDist T p d U m₀} {α' : MinorControlDist T p d U m₀'}
    {ζ ζ' : RelaxedControl T V}
    {m m' : C(TimeInterval T, WassSpace p d)} {y y' : CurveSpace T d'}
    (hmot : IsMotion f g m₀ y₀ α ζ m y)
    (hmot' : IsMotion f' g' m₀' y₀' α' ζ' m' y')
    (hc : growthBound ‖y₀‖ (momentNorm p m₀) A T ≤ c)
    (hc' : growthBound ‖y₀'‖ (momentNorm p m₀') A T ≤ c)
    (hdist_f : edistMinor c f f' ≠ ∞) (hdist_g : edistMajor c g g' ≠ ∞) :
    ∃ C₀ C₁ C₂ C₃ C₄ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ ∧
      ∀ {T₀ T₀' : StateSpace d × RelaxedControl T U → CurveSpace T d},
        Measurable T₀ →
        (∀ q, IsMinorTraj f m y q.1 q.2 ζ (T₀ q)) →
        (∀ r : TimeInterval T,
          ((m r : ProbabilityMeasure (StateSpace d)) : Measure _) =
            (((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
              Measure _).map fun q ↦ T₀ q r)) →
        Measurable T₀' →
        (∀ q, IsMinorTraj f' m' y' q.1 q.2 ζ' (T₀' q)) →
        (∀ r : TimeInterval T,
          ((m' r : ProbabilityMeasure (StateSpace d)) : Measure _) =
            (((α' : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
              Measure _).map fun q ↦ T₀' q r)) →
        ∀ {π : Measure ((StateSpace d × RelaxedControl T U) ×
            (StateSpace d × RelaxedControl T U))},
          TauCeti.IsCoupling π
            ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _)
            ((α' : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _) →
          ∀ t : TimeInterval T,
            dist (m t) (m' t) + ‖y t - y' t‖ ≤
              C₀ * ((eLpNorm (fun z ↦ ‖z.1.1 - z.2.1‖ₑ) p π).toReal + ‖y₀ - y₀'‖) +
              C₁ * ((edistMinor c f f').toReal + (edistMajor c g g').toReal) +
              C₂ * (eLpNorm (fun z ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
                hatA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) p π).toReal +
              C₃ * (⨆ s : subTimeInterval T t, ‖tildeA g m y ζ ζ' s.1‖) +
              C₄ * (⨆ s : subTimeInterval T t,
                barA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) α ζ ζ' s.1) := by
  obtain ⟨C₀, C₁, C₂, C₃, C₄, h0, h1, h2, h3, h4, hmain⟩ :=
    key_estimate_isMotion hp0 hp hT hA hf hg hmot hc
  refine ⟨C₀, C₁, C₂, C₃, C₄, h0, h1, h2, h3, h4, ?_⟩
  intro T₀ T₀' hT₀_m hT₀_t hm_m hT₀'_m hT₀'_t hm'_m π hπ t
  have : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  obtain ⟨q₀⟩ := nonempty_of_isProbabilityMeasure
    (μ := (α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)).toMeasure)
  let A_bar : ℝ := ⨆ s : subTimeInterval T t, barA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) α ζ ζ' s.1
  have hB_eq : (fun z : (StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U) ↦
      ENNReal.ofReal (⨆ s : subTimeInterval T t,
        barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ ζ' s.1 z.1.1 z.1.2)) =
      fun _ ↦ ENNReal.ofReal A_bar := by
    funext z
    congr 1
    exact iSup_congr fun s ↦
      barAMinor_eq_barA_of_indep_x hindep m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) α ζ ζ' s.1 z.1.1 z.1.2
  have hB_norm : (eLpNorm (fun z : (StateSpace d × RelaxedControl T U) ×
      (StateSpace d × RelaxedControl T U) ↦
      ENNReal.ofReal (⨆ s : subTimeInterval T t,
        barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ ζ' s.1 z.1.1 z.1.2)) p π).toReal = A_bar := by
    rw [hB_eq, eLpNorm_const (ENNReal.ofReal A_bar) hp0 (IsProbabilityMeasure.ne_zero π),
      measure_univ, ENNReal.one_rpow, mul_one, eNorm_eq_self, ENNReal.toReal_ofReal]
    refine le_ciSup_of_le ?_ ⟨t, le_rfl⟩ (by rw [barA_apply]; exact norm_nonneg _)
    have hrew : (fun s : subTimeInterval T t ↦ barA f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) α ζ ζ' s.1) =
        fun s : subTimeInterval T t ↦
          barAMinor f m y (fun x₀ ξ ↦ T₀ (x₀, ξ)) ζ ζ' s.1 q₀.1 q₀.2 := by
      funext s
      exact (barAMinor_eq_barA_of_indep_x hindep m y (fun x₀ ξ ↦ T₀ (x₀, ξ))
        α ζ ζ' s.1 q₀.1 q₀.2).symm
    rw [hrew]
    simp_rw [barAMinor_apply]
    exact (isCompact_range ((continuous_norm_setIntegral_sub hT ζ ζ'
      (f.continuous_fII.comp (continuous_fst.prodMk
        (((T₀ q₀).continuous.comp continuous_fst).prodMk
          ((m.continuous.comp continuous_fst).prodMk
            ((y.continuous.comp continuous_fst).prodMk continuous_snd)))))).comp
      continuous_subtype_val)).bddAbove
  calc dist (m t) (m' t) + ‖y t - y' t‖
      ≤ _ := hmain hf' hg' hmot' hc' hdist_f hdist_g hT₀_m hT₀_t hm_m hT₀'_m hT₀'_t hm'_m hπ t
    _ = _ := by rw [hB_norm]

end KeyEstimate

section Uniqueness

/-- Theorem 4.1 (Uniqueness): for `f ∈ SLLL₀[A]` and `g ∈ SLLL⁰[A]` with
`0 < T` and `0 ≤ A`, any two motions `(m₁, y₁)` and `(m₂, y₂)` for the same initial data and
controls `(m₀, y₀, α, ζ)` coincide on `[0, T]`. -/
theorem isMotion_unique {T A : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp0 : p ≠ 0) (hp : p ≠ ∞)
    {d d' : ℕ} {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace V] [CompactSpace V] [MeasurableSpace V] [BorelSpace V]
    (hT : 0 < T) (hA : 0 ≤ A)
    {f : MinorDynamics T p d d' U V} {g : MajorDynamics T p d d' V}
    (hf : IsSLLL0 A f) (hg : IsSLLL0Major A g)
    {m₀ : WassSpace p d} {y₀ : StateSpace d'}
    {α : MinorControlDist T p d U m₀} {ζ : RelaxedControl T V}
    {m₁ m₂ : C(TimeInterval T, WassSpace p d)} {y₁ y₂ : CurveSpace T d'}
    (hmot₁ : IsMotion f g m₀ y₀ α ζ m₁ y₁)
    (hmot₂ : IsMotion f g m₀ y₀ α ζ m₂ y₂) :
    m₁ = m₂ ∧ y₁ = y₂ := by
  let c : ℝ := growthBound ‖y₀‖ (momentNorm p m₀) A T
  have hdist_f : edistMinor c f f = 0 := by
    change (⨆ (t : TimeInterval T) (x : StateSpace d)
      (m : WassSpace p d) (_ : m ∈ wassersteinBall p c)
      (y : StateSpace d') (_ : y ∈ stateBall d' c)
      (u : U) (v : V),
      ‖f.eval t x m y u v - f.eval t x m y u v‖ₑ) = 0
    simp
  have hdist_g : edistMajor c g g = 0 := by
    change (⨆ (t : TimeInterval T) (y : StateSpace d') (_ : y ∈ stateBall d' c)
      (m : WassSpace p d) (_ : m ∈ wassersteinBall p c) (v : V),
      ‖g.g t y m v - g.g t y m v‖ₑ) = 0
    simp
  obtain ⟨C₀, C₁, C₂, C₃, C₄, _, _, _, _, _, hkey⟩ :=
    key_estimate_isMotion hp0 hp hT hA hf hg hmot₁ le_rfl
  obtain ⟨χ₁, _, hm₁_eval, T₀₁, hT₀₁_m, hT₀₁_t, hχ₁_eq⟩ := hmot₁
  obtain ⟨χ₂, hmaj₂, hm₂_eval, T₀₂, hT₀₂_m, hT₀₂_t, hχ₂_eq⟩ := hmot₂
  have hm₁_map : ∀ r : TimeInterval T,
      ((m₁ r : ProbabilityMeasure (StateSpace d)) : Measure _) =
        (((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
          Measure _).map fun q ↦ T₀₁ q r) := fun r ↦ by
    rw [hm₁_eval r, hχ₁_eq, Measure.map_map (continuous_evalAt r).measurable hT₀₁_m]; rfl
  have hm₂_map : ∀ r : TimeInterval T,
      ((m₂ r : ProbabilityMeasure (StateSpace d)) : Measure _) =
        (((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) :
          Measure _).map fun q ↦ T₀₂ q r) := fun r ↦ by
    rw [hm₂_eval r, hχ₂_eq, Measure.map_map (continuous_evalAt r).measurable hT₀₂_m]; rfl
  let αM : Measure (StateSpace d × RelaxedControl T U) :=
    ((α : ProbabilityMeasure (StateSpace d × RelaxedControl T U)) : Measure _)
  let π : Measure ((StateSpace d × RelaxedControl T U) × (StateSpace d × RelaxedControl T U)) :=
    αM.map fun q ↦ (q, q)
  have hdiag_meas : Measurable (fun q : StateSpace d × RelaxedControl T U ↦ (q, q)) :=
    measurable_id.prodMk measurable_id
  have hπ : TauCeti.IsCoupling π αM αM :=
    ⟨by
      dsimp only [π]
      rw [Measure.fst, Measure.map_map measurable_fst hdiag_meas]
      exact Measure.map_id,
     by
      dsimp only [π]
      rw [Measure.snd, Measure.map_map measurable_snd hdiag_meas]
      exact Measure.map_id⟩
  have hpt : ∀ t : TimeInterval T, m₁ t = m₂ t ∧ y₁ t = y₂ t := by
    intro t
    have h_est := hkey hf hg ⟨χ₂, hmaj₂, hm₂_eval, T₀₂, hT₀₂_m, hT₀₂_t, hχ₂_eq⟩ le_rfl
      (by rw [hdist_f]; simp) (by rw [hdist_g]; simp)
      hT₀₁_m hT₀₁_t hm₁_map hT₀₂_m hT₀₂_t hm₂_map hπ t
    have hx0_zero : (eLpNorm (fun z ↦ ‖z.1.1 - z.2.1‖ₑ) p π).toReal = 0 := by
      have h1 : eLpNorm (fun z ↦ ‖z.1.1 - z.2.1‖ₑ) p π = 0 := by
        dsimp only [π]
        rw [eLpNorm_map_measure (by fun_prop) hdiag_meas.aemeasurable]
        have h0 : ((fun z : (StateSpace d × RelaxedControl T U) ×
            (StateSpace d × RelaxedControl T U) ↦ ‖z.1.1 - z.2.1‖ₑ) ∘ fun q ↦ (q, q)) = 0 := by
          funext q; simp
        rw [h0]; exact eLpNorm_zero
      rw [h1]; simp
    have hhat_zero : (eLpNorm (fun z ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
        hatA f m₁ y₁ (fun x₀ ξ ↦ T₀₁ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) p π).toReal = 0 := by
      have h1 : eLpNorm (fun z ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
          hatA f m₁ y₁ (fun x₀ ξ ↦ T₀₁ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) p π = 0 := by
        dsimp only [π]
        rw [eLpNorm_map_measure
          (aestronglyMeasurable_sup_hatA_pair hT f m₁ y₁ hT₀₁_m _ t) hdiag_meas.aemeasurable]
        have hzero : ∀ q : StateSpace d × RelaxedControl T U,
            ENNReal.ofReal (⨆ s : subTimeInterval T t,
              hatA f m₁ y₁ (fun x₀ ξ ↦ T₀₁ (x₀, ξ)) s.1 q.1 q.2 q.1 q.2) = 0 := by
          intro q
          have hsub : ∀ s : subTimeInterval T t,
              hatA f m₁ y₁ (fun x₀ ξ ↦ T₀₁ (x₀, ξ)) s.1 q.1 q.2 q.1 q.2 = 0 := by
            intro s; rw [hatA_apply]; simp
          simp only [hsub, ciSup_const, ENNReal.ofReal_zero]
        have hcomp : ((fun z : (StateSpace d × RelaxedControl T U) ×
            (StateSpace d × RelaxedControl T U) ↦
            ENNReal.ofReal (⨆ s : subTimeInterval T t,
              hatA f m₁ y₁ (fun x₀ ξ ↦ T₀₁ (x₀, ξ)) s.1 z.1.1 z.1.2 z.2.1 z.2.2)) ∘
            fun q ↦ (q, q)) = 0 := funext hzero
        rw [hcomp]; exact eLpNorm_zero
      rw [h1]; simp
    have htilde_zero : (⨆ s : subTimeInterval T t, ‖tildeA g m₁ y₁ ζ ζ s.1‖) = 0 := by
      have hsub : ∀ s : subTimeInterval T t, ‖tildeA g m₁ y₁ ζ ζ s.1‖ = 0 := by
        intro s; rw [tildeA_apply]; simp
      simp only [hsub, ciSup_const]
    have hbar_zero : (eLpNorm (fun z ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
        barAMinor f m₁ y₁ (fun x₀ ξ ↦ T₀₁ (x₀, ξ)) ζ ζ s.1 z.1.1 z.1.2)) p π).toReal = 0 := by
      have h1 : eLpNorm (fun z ↦ ENNReal.ofReal (⨆ s : subTimeInterval T t,
          barAMinor f m₁ y₁ (fun x₀ ξ ↦ T₀₁ (x₀, ξ)) ζ ζ s.1 z.1.1 z.1.2)) p π = 0 := by
        dsimp only [π]
        rw [eLpNorm_map_measure
          (aestronglyMeasurable_sup_barAMinor_pair hT f m₁ y₁ hT₀₁_m ζ ζ _ t)
          hdiag_meas.aemeasurable]
        have hzero : ∀ q : StateSpace d × RelaxedControl T U,
            ENNReal.ofReal (⨆ s : subTimeInterval T t,
              barAMinor f m₁ y₁ (fun x₀ ξ ↦ T₀₁ (x₀, ξ)) ζ ζ s.1 q.1 q.2) = 0 := by
          intro q
          have hsub : ∀ s : subTimeInterval T t,
              barAMinor f m₁ y₁ (fun x₀ ξ ↦ T₀₁ (x₀, ξ)) ζ ζ s.1 q.1 q.2 = 0 := by
            intro s; rw [barAMinor_apply]; simp
          simp only [hsub, ciSup_const, ENNReal.ofReal_zero]
        have hcomp : ((fun z : (StateSpace d × RelaxedControl T U) ×
            (StateSpace d × RelaxedControl T U) ↦
            ENNReal.ofReal (⨆ s : subTimeInterval T t,
              barAMinor f m₁ y₁ (fun x₀ ξ ↦ T₀₁ (x₀, ξ)) ζ ζ s.1 z.1.1 z.1.2)) ∘
            fun q ↦ (q, q)) = 0 := funext hzero
        rw [hcomp]; exact eLpNorm_zero
      rw [h1]; simp
    rw [hx0_zero, hhat_zero, htilde_zero, hbar_zero, hdist_f, hdist_g] at h_est
    simp only [sub_self, norm_zero, add_zero, ENNReal.toReal_zero, mul_zero] at h_est
    have hm_nn : 0 ≤ dist (m₁ t) (m₂ t) := dist_nonneg
    have hy_nn : 0 ≤ ‖y₁ t - y₂ t‖ := norm_nonneg _
    exact ⟨dist_eq_zero.mp (by linarith), sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))⟩
  exact ⟨ContinuousMap.ext fun t ↦ (hpt t).1, ContinuousMap.ext fun t ↦ (hpt t).2⟩

end Uniqueness

end Papers.arxiv_2212_05736
