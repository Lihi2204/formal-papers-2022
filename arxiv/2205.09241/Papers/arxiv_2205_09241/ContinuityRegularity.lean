module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthik Elamvazhuthi, Bahman Gharesifard,
   Andrea Bertozzi, Stanley Osher, "Neural ODE Control for Trajectory Approximation of
   Continuity Equation", arXiv:2205.09241 (v1), https://arxiv.org/abs/2205.09241. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_09241.CaratheodoryLinearGrowth

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import PaperLib.Analysis.ODE.Caratheodory
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.BenamouBrenier
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Continuity-Equation Time Regularity, Support Propagation, and Weak-$L^1$ Stability

This module establishes the $2$-Wasserstein time-Lipschitz bound (Lemma 4.3), the support
propagation theorem together with a sharp counterexample to the source's radius bound and its
repaired form (Proposition 4.4), and uniform-in-time $W_2$ stability under weak-$L^1$ convergence
of vector fields (Pogodaev 2016, Lemma 2.8) for Elamvazhuthi, Gharesifard, Bertozzi, and Osher
(`arXiv:2205.09241v1`).

## Main declarations

* `Papers.«arxiv-2205.09241».wassersteinDist_le_of_isContinuityEquation`: time-Lipschitz
  regularity of weak continuity-equation solutions (Lemma 4.3, `\label{thm:Lip}`).
* `Papers.«arxiv-2205.09241».prop_propsu_counterexample`,
  `Papers.«arxiv-2205.09241».existsUnique_isContinuityEquation_of_caratheodory`: counterexample
  to the un-repaired radius bound $T < (R + r)/C$ and sharp repaired support-propagation theorem
  under $T \le R/C$ (Proposition 4.4, `\label{prop:propsu}`).
* `Papers.«arxiv-2205.09241».tendsto_sup_norm_caratheodoryFlow_sub_of_tendsto_weak_l1`,
  `Papers.«arxiv-2205.09241».tendsto_sup_wassersteinDist_of_tendsto_weak_l1`: uniform-in-time
  flow and $W_2$ stability under weak-$L^1$ convergence of vector fields (Pogodaev 2016,
  Lemma 2.8, cited in Propositions 4.5 and 4.8).

## Source correspondence

* Section 4 (`\label{sec:ana}`): Lemma 4.3 (`\label{thm:Lip}`), Proposition 4.4
  (`\label{prop:propsu}`), and weak-$L^1$ flow stability cited in Propositions 4.5 and 4.8.

## Formalization notes

* Proposition 4.4 (`\label{prop:propsu}`) in `arXiv:2205.09241v1` assumes $\mathrm{supp}
  \mu_0 \subset B_r(0)$, $|V_t(x)| < C$ on $[0, T] \times B_{R+r}(0)$, and $T < (R + r)/C$, and
  concludes $\mathrm{supp} \mu_t \subset B_{R+r}(0)$. Starting from $|x_0| = r$, speed
  $< C$ over time $T$ can travel up to $r + C T$, which stays inside $B_{R+r}(0)$ iff
  $T \le R/C$ (`prop_propsu_counterexample` exhibits a counterexample on $\mathbb{R}$ with
  $r = R = C = 1$, $T = 3/2 < 2$, $\mu_0 = \delta_1$, $V \equiv 3/4$;
  `existsUnique_isContinuityEquation_of_caratheodory` proves the sharp bound under $T \le R/C$).
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2205_09241

private abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev VF (d : ℕ) := ℝ → Vec d → Vec d
private abbrev W2 (d : ℕ) := TauCeti.WassersteinSpace 2 (Vec d)
private abbrev Prob (d : ℕ) := ProbabilityMeasure (Vec d)
private abbrev Meas (d : ℕ) := Measure (Vec d)

private noncomputable def lipConst {d : ℕ} {V : VF d} {T : ℝ}
    (hV : IsCaratheodoryUniformLip V T) : ℝ≥0 := Classical.choose hV.2

private lemma lipConst_spec {d : ℕ} {V : VF d} {T : ℝ} (hV : IsCaratheodoryUniformLip V T) :
    ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith (lipConst hV) (V t) := Classical.choose_spec hV.2

/-! ### Section 1: Time-Lipschitz regularity in $W_2$ (Lemma 4.3) -/

section TimeLipschitz

/-- **Lemma 4.3 (`\label{thm:Lip}`):** if $\mu_t$ is a weak solution of the continuity equation
on $[0, T]$ and $\|V_t(x)\| \le C$ for a.e. $t \in (0, T)$ and $\mu_t$-a.e. $x \in \mathbb{R}^d$,
then $W_2(\mu_t, \mu_s) \le C |t - s|$ for all $s, t \in [0, T]$. -/
theorem wassersteinDist_le_of_isContinuityEquation {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    {μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    {μ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hμ : IsWeakContinuitySolution V T μ₀ μ) {C : ℝ} (hC0 : 0 ≤ C)
    (hCb : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T),
      ∀ᵐ x ∂((μ t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
        Measure (EuclideanSpace ℝ (Fin d))), ‖V t x‖ ≤ C)
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) T) (ht : t ∈ Icc (0 : ℝ) T) :
    dist (μ t) (μ s) ≤ C * |t - s| := by
  let ν : ℝ → FiniteMeasure (Vec d) := fun r ↦ (μ r : Prob d).toFiniteMeasure
  have hν_cont : ContinuousOn ν (Icc 0 T) := (ProbabilityMeasure.toFiniteMeasure_continuous.comp
    TauCeti.WassersteinSpace.continuous_toProbabilityMeasure).comp_continuousOn hμ.1
  have hν_app (r : ℝ) : (ν r : Meas d) = ((μ r : Prob d) : Meas d) :=
    ProbabilityMeasure.toMeasure_comp_toFiniteMeasure_eq_toMeasure _
  have haux {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) (hab : a ≤ b) :
      dist (μ b) (μ a) ≤ C * (b - a) := by
    have : IsProbabilityMeasure (ν a : Meas d) := by rw [hν_app a]; infer_instance
    have hben := TauCeti.IsContinuityEquation.wassersteinEDist_rpow_le (ν := ν)
      (by simpa only [hν_app] using hμ.2.1.mono ha.1 hb.2)
      (hν_cont.mono (Icc_subset_Icc ha.1 hb.2)) hab (p := 2) (by norm_num) ENNReal.coe_ne_top
    simp only [ENNReal.toReal_ofNat, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one] at hben
    have houter : (∫⁻ r in Ioo a b,
        ∫⁻ x, ‖if r ∈ Icc (0 : ℝ) T then V r x else 0‖ₑ ^ (2 : ℝ) ∂(ν r : Meas d)) ≤
        ENNReal.ofReal (b - a) * ENNReal.ofReal C ^ (2 : ℝ) := by
      refine (lintegral_mono_ae ?_).trans_eq (by rw [setLIntegral_const, Real.volume_Ioo, mul_comm])
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo ha.1 hb.2) hCb,
        ae_restrict_mem measurableSet_Ioo] with r hr hr_oo
      have hr_icc : r ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self (Ioo_subset_Ioo ha.1 hb.2 hr_oo)
      refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal C ^ (2 : ℝ)) ?_).trans_eq
        (by simp [hν_app r])
      rw [hν_app r]; filter_upwards [hr] with x hx
      simp only [hr_icc, ↓reduceIte]
      rw [← ofReal_norm]; exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) (by norm_num)
    have hed := ennreal_rpow2_le (a := edist (μ a) (μ b)) (b := ENNReal.ofReal (C * (b - a))) (by
      rw [TauCeti.WassersteinSpace.edist_def, ← hν_app a, ← hν_app b]
      refine (hben.trans (mul_le_mul_of_nonneg_left houter (by positivity))).trans_eq ?_
      simp only [ENNReal.rpow_two, ENNReal.ofReal_mul hC0]; ring)
    rw [dist_comm, dist_edist]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq
      (ENNReal.toReal_ofReal (mul_nonneg hC0 (sub_nonneg.2 hab)))
  rcases le_total s t with hst | hts
  · simpa [abs_of_nonneg (sub_nonneg.2 hst)] using haux hs ht hst
  · rw [dist_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hts)]; exact haux ht hs hts

end TimeLipschitz

/-! ### Section 2: Support propagation (Proposition 4.4 and source erratum) -/

section SupportPropagation

/-- **Source erratum counterexample for Proposition 4.4 (`\label{prop:propsu}`):** on $d = 1$ with
$r = 1$, $R = 1$, $C = 1$, $T = 3/2 < (R + r)/C = 2$, $\mu_0 = \delta_1$, and constant velocity
$V_t(x) \equiv 3/4$ (satisfying Assumption 3.1, uniform boundedness, and $|V_t(x)| < C$), the
unique weak solution $\mu_t = \delta_{1 + 3t/4}$ exits $\overline{B_{R+r}(0)} = [-2, 2]$ at
$t = T = 3/2$ since $1 + 9/8 = 17/8 > 2$. -/
theorem prop_propsu_counterexample :
    ∃ (r R C T : ℝ) (μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1)))
      (V : ℝ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (μ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 1))),
      0 < r ∧ 0 < R ∧ 0 < C ∧ 0 < T ∧ T < (R + r) / C ∧
      IsCaratheodoryUniformLip V T ∧ HasCompactSupportMeasure μ₀ ∧ IsUniformlyBoundedOn V T ∧
      ((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1))).support ⊆ closedBall 0 r ∧
      (∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall 0 (R + r), ‖V t x‖ < C) ∧
      IsWeakContinuitySolution V T μ₀ μ ∧
      ∃ y ∈ ((μ T : ProbabilityMeasure (EuclideanSpace ℝ (Fin 1))) :
        Measure (EuclideanSpace ℝ (Fin 1))).support, y ∉ closedBall 0 (R + r) := by
  let x₀ : Vec 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  let v₀ : Vec 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (3 / 4 : ℝ))
  have hdirac : ((diracProba x₀ : Prob 1) : Meas 1) = Measure.dirac x₀ := by ext s _; simp
    [diracProba]
  let μ₀ : W2 1 := TauCeti.WassersteinSpace.mk (diracProba x₀)
    (hdirac.symm ▸ TauCeti.hasFiniteMoment_dirac 2 x₀)
  have hμ₀ : ((μ₀ : Prob 1) : Meas 1) = Measure.dirac x₀ :=
    (congrArg (fun p : Prob 1 ↦ (p : Meas 1)) (TauCeti.WassersteinSpace.coe_mk _ _)).trans hdirac
  let V : VF 1 := fun _ _ ↦ v₀
  have hv₀ : ‖v₀‖ = 3 / 4 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    have h0 : ‖v₀.ofLp 0‖ = 3 / 4 := by change ‖(3 / 4 : ℝ)‖ = 3 / 4; norm_num
    rw [h0, Real.sqrt_sq (by norm_num)]
  have hV : IsCaratheodoryUniformLip V (3 / 2) :=
    ⟨fun _ ↦ measurable_const, ⟨0, fun _ _ ↦ LipschitzWith.const _⟩⟩
  have hC : IsUniformlyBoundedOn V (3 / 2) := ⟨3 / 4, by norm_num, fun _ _ _ ↦ hv₀.le⟩
  have hsupp₀ : HasCompactSupportMeasure μ₀ := by
    refine (isCompact_singleton (x := x₀)).of_isClosed_subset Measure.isClosed_support ?_
    rw [hμ₀, Measure.support_dirac, isClosed_singleton.closure_eq]
  refine ⟨1, 1, 1, 3 / 2, μ₀, V, caratheodoryMeasureCurve (by norm_num) hV hC μ₀,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hV, hsupp₀, hC, ?_,
    fun _ _ _ _ ↦ by dsimp only [V]; rw [hv₀]; norm_num,
    isWeakContinuitySolution_caratheodoryMeasureCurve _ hV hC μ₀, ?_⟩
  · rw [hμ₀, Measure.support_dirac, isClosed_singleton.closure_eq, singleton_subset_iff,
      mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [x₀]
  · let y := caratheodoryFlow (by norm_num : (0 : ℝ) ≤ 3 / 2) hV hC (3 / 2) x₀
    refine ⟨y, ?_, ?_⟩
    · rw [caratheodoryMeasureCurve_coe, hμ₀, Measure.map_dirac' (lipschitzWith_caratheodoryFlow _ hV
        hC (lipConst_spec hV) (3 / 2)).continuous.measurable, Measure.support_dirac,
        isClosed_singleton.closure_eq]
      exact mem_singleton y
    · have hy : y = x₀ + (3 / 2 : ℝ) • v₀ := by
        simpa [y, V, intervalIntegral.integral_const] using caratheodoryFlow_eq_add_intervalIntegral
          (by norm_num : (0 : ℝ) ≤ 3 / 2) hV hC x₀ (right_mem_Icc.2 (by norm_num))
      rw [mem_closedBall_zero_iff, not_le, hy, EuclideanSpace.norm_eq, Fin.sum_univ_one]
      have h0 : (x₀ + (3 / 2 : ℝ) • v₀).ofLp 0 = 17 / 8 := by
        change x₀.ofLp 0 + (3 / 2) * v₀.ofLp 0 = 17 / 8
        simp [x₀, v₀]
        norm_num
      rw [h0, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 17 / 8),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 8)]
      norm_num

/-- **Repaired Proposition 4.4 (`\label{prop:propsu}`):** if $V$ satisfies `IsCaratheodoryUniformLip
V T`, $\mathrm{supp}\,\mu_0 \subseteq \overline{B_r(0)}$, $\|V_t(x)\| < C$ on
$[0, T] \times \overline{B_{R+r}(0)}$, and $T \le R / C$ (so $r + C T \le R + r$), then there
exists a weak solution $\mu$ on $[0, T]$, every weak solution `μ'` is uniquely determined on
$[0, T]$ by the pushforward `(X t)_# μ₀` along a Carathéodory ODE flow `X` solving `X 0 x = x` and
`X t x = x + ∫ s in 0..t, V s (X s x)`, and $\mathrm{supp}\,\mu'_t \subseteq \overline{B_{R+r}(0)}$
for all $t \in [0, T]$. -/
theorem existsUnique_isContinuityEquation_of_caratheodory {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {r R C T : ℝ} (hr : 0 < r) (hR : 0 < R) (hC0 : 0 < C) (hT : 0 < T)
    (hV : IsCaratheodoryUniformLip V T)
    {μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))}
    (hsupp₀ : ((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
      Measure (EuclideanSpace ℝ (Fin d))).support ⊆ closedBall 0 r)
    (hC_ball : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall 0 (R + r), ‖V t x‖ < C) (hTRC : T ≤ R / C) :
    ∃ (μ : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)))
      (X : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
      Continuous (uncurry X) ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin d), X 0 x₀ = x₀ ∧
        ∀ t ∈ Icc (0 : ℝ) T, X t x₀ = x₀ + ∫ s in (0 : ℝ)..t, V s (X s x₀)) ∧
      IsWeakContinuitySolution V T μ₀ μ ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        ((μ t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))) =
        ((μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
          Measure (EuclideanSpace ℝ (Fin d))).map (X t)) ∧
      (∀ μ' : ℝ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d)),
        IsWeakContinuitySolution V T μ₀ μ' → ∀ t ∈ Icc (0 : ℝ) T,
          μ' t = μ t ∧
          ((μ' t : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))) :
            Measure (EuclideanSpace ℝ (Fin d))).support ⊆ closedBall 0 (R + r)) := by
  let L : ℝ≥0 := lipConst hV
  have hL := lipConst_spec hV
  have h0_mem : (0 : Vec d) ∈ closedBall (0 : Vec d) (R + r) := by
    rw [mem_closedBall_zero_iff, norm_zero]
    linarith [hr, hR]
  have hlin : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Vec d, ‖V t x‖ ≤ (L : ℝ) * ‖x‖ + C := by
    intro t ht x
    have h1 : ‖V t x - V t 0‖ ≤ (L : ℝ) * ‖x‖ := by
      simpa [dist_eq_norm] using (hL t ht).dist_le_mul x 0
    have h2 : ‖V t 0‖ ≤ C := (hC_ball t ht 0 h0_mem).le
    have htri : ‖V t x‖ ≤ ‖V t x - V t 0‖ + ‖V t 0‖ := by
      simpa [sub_add_cancel] using norm_add_le (V t x - V t 0) (V t 0)
    linarith [htri, h1, h2]
  let X := caratheodoryLinearGrowthFlow hT.le hV L.coe_nonneg hC0.le hlin
  let μ := caratheodoryLinearGrowthMeasureCurve hT.le hV L.coe_nonneg hC0.le hlin μ₀
  have hflow_ball : ∀ x₀ ∈ closedBall (0 : Vec d) r,
      ∀ t ∈ Icc (0 : ℝ) T, X t x₀ ∈ closedBall 0 (R + r) := by
    intro x₀ hx₀ t ht
    rw [mem_closedBall_zero_iff] at hx₀ ⊢
    by_contra hgt
    push Not at hgt
    let S : Set ℝ := {s ∈ Icc (0 : ℝ) t | R + r ≤ ‖X s x₀‖}
    have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
    let t₁ := sInf S
    have hcont : Continuous (fun s : ℝ ↦ X s x₀) :=
      (continuous_uncurry_caratheodoryLinearGrowthFlow hT.le hV L.coe_nonneg hC0.le hlin).comp
        (continuous_id.prodMk continuous_const)
    have ht₁_mem : t₁ ∈ S :=
      (isClosed_Icc.inter (isClosed_le continuous_const hcont.norm)).csInf_mem
        ⟨t, ⟨ht.1, le_rfl⟩, hgt.le⟩ hS_bdd
    have ht₁_pos : 0 < t₁ := ht₁_mem.1.1.lt_of_ne' fun h0 ↦ by
      have : ‖X t₁ x₀‖ ≤ r := by
        rw [h0]
        simpa [X] using hx₀
      linarith [ht₁_mem.2]
    have h_lt : ∀ s ∈ Ico (0 : ℝ) t₁, ‖X s x₀‖ < R + r := fun s hs ↦ by
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1, hs.2.le.trans ht₁_mem.1.2⟩, hge⟩) hs.2
    have h_in : ∀ s ∈ Icc (0 : ℝ) t₁, X s x₀ ∈ closedBall (0 : Vec d) (R + r) := by
      intro s hs
      rw [mem_closedBall_zero_iff]
      rcases hs.2.eq_or_lt with rfl | hlt
      · by_contra hgt1
        push Not at hgt1
        obtain ⟨u, _, hu⟩ :=
          Metric.continuous_iff.1 hcont.norm t₁ (‖X t₁ x₀‖ - (R + r)) (sub_pos.2 hgt1)
        let s' := max 0 (t₁ - u / 2)
        have hs'_lt : s' < t₁ := max_lt ht₁_pos (by linarith)
        have hdu := Real.dist_eq (‖X s' x₀‖) (‖X t₁ x₀‖) ▸ hu s' (by
          rw [Real.dist_eq, abs_of_neg (sub_neg.2 hs'_lt), neg_sub]
          linarith [le_max_right 0 (t₁ - u / 2)])
        linarith [(abs_lt.1 hdu).1, h_lt s' ⟨le_max_left _ _, hs'_lt⟩]
      · exact (h_lt s ⟨hs.1, hlt⟩).le
    have ht₁_T : t₁ ∈ Icc (0 : ℝ) T := ⟨ht₁_pos.le, ht₁_mem.1.2.trans ht.2⟩
    have hint_V : IntervalIntegrable (fun s ↦ ‖V s (X s x₀)‖) volume 0 t₁ := by
      have hint_raw : IntervalIntegrable (fun s ↦ V s (X s x₀)) volume 0 t₁ := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht₁_pos.le]
        have hv_ite := measurable_uncurry_ite_Icc_of_isCaratheodoryUniformLip hV
        have hmeas_ite : Measurable fun s ↦
            if s ∈ Icc (0 : ℝ) T then V s (X s x₀) else 0 :=
          hv_ite.comp (measurable_id.prodMk hcont.measurable)
        refine (IntegrableOn.of_bound (by simp) hmeas_ite.aestronglyMeasurable C ?_).congr_fun
          (fun s hs ↦ ite_eq_left_iff.mpr fun h ↦ absurd ⟨hs.1.le, hs.2.trans ht₁_T.2⟩ h)
          measurableSet_Ioc
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs_icc : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans ht₁_T.2⟩
        simp only [hs_icc, ↓reduceIte]
        exact (hC_ball s hs_icc (X s x₀) (h_in s ⟨hs.1.le, hs.2⟩)).le
      exact hint_raw.norm
    have hpos : 0 < ∫ s in (0 : ℝ)..t₁, (C - ‖V s (X s x₀)‖) := by
      rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' ((ae_restrict_iff'
        measurableSet_uIoc).2 (Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le ht₁_pos.le] at hs
          exact sub_nonneg.2 (hC_ball s ⟨hs.1.le, hs.2.trans ht₁_T.2⟩ (X s x₀)
            (h_in s ⟨hs.1.le, hs.2⟩)).le)) (intervalIntegrable_const.sub hint_V)]
      exact ⟨ht₁_pos, (by rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_pos]; exact ht₁_pos :
        (0 : ℝ≥0∞) < volume (Ioc (0 : ℝ) t₁)).trans_le (measure_mono fun s hs ↦
          ⟨by rw [Function.mem_support, ne_eq, sub_eq_zero]; exact (hC_ball s
            ⟨hs.1.le, hs.2.trans ht₁_T.2⟩ (X s x₀) (h_in s ⟨hs.1.le, hs.2⟩)).ne', hs⟩)⟩
    have hsub := intervalIntegral.integral_sub (intervalIntegrable_const (c := C)) hint_V
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hsub
    have hdisp : ‖X t₁ x₀ - x₀‖ < C * t₁ := by
      dsimp only [X]
      rw [caratheodoryLinearGrowthFlow_eq_add_intervalIntegral hT.le hV L.coe_nonneg hC0.le hlin
          x₀ ht₁_T,
        add_sub_cancel_left]
      exact (intervalIntegral.norm_integral_le_integral_norm ht₁_pos.le).trans_lt (by linarith)
    have hCT : C * t₁ ≤ R := (mul_le_mul_of_nonneg_left ht₁_T.2 hC0.le).trans ((le_div_iff₀' hC0).1
      hTRC)
    have htri : ‖X t₁ x₀‖ ≤ ‖x₀‖ + ‖X t₁ x₀ - x₀‖ := by
      simpa [sub_add_cancel] using norm_add_le x₀ (X t₁ x₀ - x₀)
    linarith [ht₁_mem.2]
  have hsupp : ∀ t ∈ Icc (0 : ℝ) T, ((μ t : Prob d) : Meas d).support ⊆ closedBall 0 (R + r) :=
    fun t ht ↦ by
      let μ₀M : Meas d := (μ₀ : Prob d)
      rw [caratheodoryLinearGrowthMeasureCurve_coe, Measure.support_map_eq_closure_image μ₀M
        (ae_iff.2 (Measure.measure_compl_support (μ := μ₀M)))
        (lipschitzWith_caratheodoryLinearGrowthFlow hT.le hV L.coe_nonneg hC0.le hlin hL
          t).continuous]
      exact closure_minimal (by rintro _ ⟨x₀, hx₀, rfl⟩; exact hflow_ball x₀ (hsupp₀ hx₀) t ht)
        Metric.isClosed_closedBall
  refine ⟨μ, X,
    continuous_uncurry_caratheodoryLinearGrowthFlow hT.le hV L.coe_nonneg hC0.le hlin,
    fun x₀ ↦ ⟨caratheodoryLinearGrowthFlow_zero hT.le hV L.coe_nonneg hC0.le hlin x₀,
      fun t ht ↦
        caratheodoryLinearGrowthFlow_eq_add_intervalIntegral hT.le hV L.coe_nonneg hC0.le hlin
          x₀ ht⟩,
    isWeakContinuitySolution_caratheodoryLinearGrowthMeasureCurve hT.le hV L.coe_nonneg hC0.le hlin
      μ₀,
    fun t _ ↦ caratheodoryLinearGrowthMeasureCurve_coe hT.le hV L.coe_nonneg hC0.le hlin μ₀ t,
    fun μ' hμ' t ht ↦ ?_⟩
  have heq := eq_caratheodoryLinearGrowthMeasureCurve_of_isWeakContinuitySolution
    hT hV L.coe_nonneg hC0.le hlin hμ' ht
  exact ⟨heq, heq ▸ hsupp t ht⟩

end SupportPropagation

/-! ### Section 3: Weak-$L^1$ flow and Wasserstein stability (Pogodaev 2016, Lemma 2.8) -/

section WeakL1Stability

private lemma tendsto_intervalIntegral_sub_of_weak_l1 {d : ℕ} {V : VF d} {V_N : ℕ → VF d} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (hV_N : ∀ N, IsCaratheodoryUniformLip (V_N N) T) (hC_N : ∀ N, IsUniformlyBoundedOn (V_N N) T)
    (hweak : ∀ (x : Vec d) (φ : ℝ → Vec d), Measurable φ →
      (∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ‖φ t‖ ≤ B) → Tendsto
        (fun N ↦ ∫ t in (0 : ℝ)..T, inner ℝ (φ t) (V_N N t x)) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, inner ℝ (φ t) (V t x))))
    (z : Vec d) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) T) :
    Tendsto (fun N ↦ ‖∫ τ in (0 : ℝ)..s, (V_N N τ z - V τ z)‖) atTop (𝓝 0) := by
  have hcoord (i : Fin d) :
      Tendsto (fun N ↦ (∫ τ in (0 : ℝ)..s, (V_N N τ z - V τ z)).ofLp i) atTop (𝓝 0) := by
    let ei : Vec d := WithLp.toLp 2 (Pi.single i (1 : ℝ))
    let φ : ℝ → Vec d := fun τ ↦ if τ ∈ Ioc (0 : ℝ) s then ei else 0
    have hint_c (W : VF d) (hW : IsCaratheodoryUniformLip W T) (hCW : IsUniformlyBoundedOn W T) :=
      intervalIntegrable_vecField_comp hT hW hCW (continuousOn_const (c := z))
        (left_mem_Icc.mpr hT) hs
    have heq_in (W : VF d) (hW : IsCaratheodoryUniformLip W T) (hCW : IsUniformlyBoundedOn W T) :
        (∫ τ in (0 : ℝ)..T, inner ℝ (φ τ) (W τ z)) = (∫ τ in (0 : ℝ)..s, W τ z).ofLp i := by
      have h1 : (∫ τ in (0 : ℝ)..T, inner ℝ (φ τ) (W τ z)) = ∫ τ in (0 : ℝ)..s, inner ℝ ei (W τ z)
        := by
        rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hs.1, ←
          integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
        refine integral_congr_ae (Eventually.of_forall fun τ ↦ ?_)
        by_cases hτ : τ ∈ Ioc (0 : ℝ) s
        · rw [Set.indicator_of_mem (Ioc_subset_Ioc_right hs.2 hτ), Set.indicator_of_mem hτ]
          dsimp only [φ]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hτ h]
        · rw [Set.indicator_of_notMem hτ]
          by_cases hτT : τ ∈ Ioc (0 : ℝ) T
          · rw [Set.indicator_of_mem hτT]
            dsimp only [φ]
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hτ, inner_zero_left]
          · rw [Set.indicator_of_notMem hτT]
      rw [h1, intervalIntegral.integral_of_le hs.1, integral_inner (hint_c W hW hCW).1 ei, ←
        intervalIntegral.integral_of_le hs.1, PiLp.inner_apply, Finset.sum_eq_single i]
      · simp [ei]
      · intro b _ hbi; simp [ei, hbi]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [← show ∀ N, (∫ τ in (0 : ℝ)..T, inner ℝ (φ τ) (V_N N τ z)) - (∫ τ in (0 : ℝ)..T, inner
      ℝ (φ τ) (V τ z)) = (∫ τ in (0 : ℝ)..s, (V_N N τ z - V τ z)).ofLp i from fun N ↦ by rw
      [intervalIntegral.integral_sub (hint_c (V_N N) (hV_N N) (hC_N N)) (hint_c V hV hC),
      PiLp.sub_apply, heq_in (V_N N) (hV_N N) (hC_N N), heq_in V hV hC]]
    simpa [sub_self] using (hweak z φ (measurable_const.ite measurableSet_Ioc measurable_const)
      ⟨‖ei‖, fun τ _ ↦ by dsimp only [φ]; split_ifs <;> simp⟩).sub
      (tendsto_const_nhds (x := ∫ τ in (0 : ℝ)..T, inner ℝ (φ τ) (V τ z)))
  have hnorm_le (w : Vec d) : ‖w‖ ≤ ∑ i : Fin d, |w.ofLp i| := by
    rw [EuclideanSpace.norm_eq]
    refine (Real.sqrt_le_sqrt ?_).trans_eq
      (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq, Real.norm_eq_abs]
      have hsS : 0 ≤ ∑ j ∈ S, |w.ofLp j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg (w.ofLp j)
      nlinarith [abs_nonneg (w.ofLp a)]
  have hsum_lim : Tendsto (fun N ↦ ∑ i : Fin d,
      |(∫ τ in (0 : ℝ)..s, (V_N N τ z - V τ z)).ofLp i|) atTop (𝓝 0) := by
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert a S ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hcoord a).abs.add ih
  exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ hnorm_le _) hsum_lim

private lemma norm_flow_sub_of_int_diff {d : ℕ} {V W : VF d} {T : ℝ}
    (hT : 0 ≤ T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (hW : IsCaratheodoryUniformLip W T) (hCW : IsUniformlyBoundedOn W T)
    {L : ℝ≥0} (hLW : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (W t)) (x : Vec d) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hD : ∀ s ∈ Icc (0 : ℝ) T, ‖∫ τ in (0 : ℝ)..s,
      (W τ (caratheodoryFlow hT hV hC τ x) - V τ (caratheodoryFlow hT hV hC τ x))‖ ≤ δ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ‖caratheodoryFlow hT hW hCW t x - caratheodoryFlow hT hV hC t x‖ ≤
      δ * Real.exp ((L : ℝ) * T) := by
  let X := caratheodoryFlow hT hV hC
  let XW := caratheodoryFlow hT hW hCW
  have hx_c := continuousOn_caratheodoryFlow_apply hT hV hC x
  have hxw_c := continuousOn_caratheodoryFlow_apply hT hW hCW x
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (u := fun s ↦ ‖XW s x - X s x‖) (k := fun _ ↦ (L : ℝ)) (a := 0) (b := T) (C := δ)
    (hxw_c.sub hx_c).norm (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (Eventually.of_forall fun _ ↦ L.coe_nonneg) fun s hs ↦ by
      have hi1 := intervalIntegrable_vecField_comp hT hW hCW hxw_c (left_mem_Icc.2 hT) hs
      have hi2 := intervalIntegrable_vecField_comp hT hW hCW hx_c (left_mem_Icc.2 hT) hs
      have hi3 := intervalIntegrable_vecField_comp hT hV hC hx_c (left_mem_Icc.2 hT) hs
      have hsplit_int :
          XW s x - X s x =
            (∫ τ in (0 : ℝ)..s, (W τ (XW τ x) - W τ (X τ x))) +
              ∫ τ in (0 : ℝ)..s, (W τ (X τ x) - V τ (X τ x)) := by
        dsimp only [XW, X]
        rw [caratheodoryFlow_eq_add_intervalIntegral hT hW hCW x hs,
          caratheodoryFlow_eq_add_intervalIntegral hT hV hC x hs, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub hi1 hi3,
          ← intervalIntegral.integral_add (hi1.sub hi2) (hi2.sub hi3)]
        exact intervalIntegral.integral_congr fun _ _ ↦ by abel
      rw [hsplit_int]
      have hlip_int := intervalIntegral.integral_mono_on hs.1 (hi1.sub hi2).norm
        (((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
          (((continuousOn_const (c := (L : ℝ))).mul (hxw_c.sub
            hx_c).norm).integrableOn_Icc)).mono_set
          (uIcc_subset_uIcc left_mem_uIcc ((uIcc_of_le hT).symm ▸ hs)))
        fun τ hτ ↦ by simpa [dist_eq_norm] using (hLW τ ⟨hτ.1, hτ.2.trans hs.2⟩).dist_le_mul _ _
      simp only [Pi.mul_apply, Pi.sub_apply] at hlip_int
      have hDs := hD s hs
      dsimp only [XW, X] at *
      linarith [norm_add_le (∫ τ in (0 : ℝ)..s, (W τ (XW τ x) - W τ (X τ x)))
        (∫ τ in (0 : ℝ)..s, (W τ (X τ x) - V τ (X τ x))),
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun τ ↦ W τ (XW τ x) - W τ (X τ x)) (μ := volume) hs.1]
  have hb := hgr t ht
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm t] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 L.coe_nonneg)) hδ0)

private lemma sup_Icc_eq_iSup_rat {T : ℝ} (hT : 0 ≤ T) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    BddAbove (g '' Icc 0 T) ∧ sSup (g '' Icc 0 T) = ⨆ q : ℚ, g (max 0 (min T q)) := by
  have hbdd := (isCompact_Icc.image_of_continuousOn hg).bddAbove
  let cl (q : ℚ) : ℝ := max 0 (min T (q : ℝ))
  have hbq : BddAbove (range fun q : ℚ ↦ g (cl q)) :=
    let ⟨M, hM⟩ := hbdd; ⟨M, by rintro _ ⟨q, rfl⟩; exact hM ⟨cl q, clamp_mem hT q, rfl⟩⟩
  refine ⟨hbdd, le_antisymm (csSup_le (Set.Nonempty.image _ ⟨0, left_mem_Icc.2 hT⟩) ?_)
    (ciSup_le fun q ↦ le_csSup hbdd ⟨cl q, clamp_mem hT q, rfl⟩)⟩
  rintro _ ⟨t, ht, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, _, hδ⟩ := Metric.continuousOn_iff.1 hg t ht ε hε
  obtain ⟨q, hq⟩ := exists_rat_btwn (show t - δ < t + δ by linarith)
  have hclose := hδ (cl q) (clamp_mem hT q) (by
    rw [Real.dist_eq, abs_lt]; dsimp only [cl]
    constructor <;> cases max_cases (0 : ℝ) (min T (q : ℝ)) <;> cases min_cases T (q : ℝ) <;>
      linarith [ht.1, ht.2, hq.1, hq.2])
  rw [Real.dist_eq] at hclose
  linarith [(abs_lt.1 hclose).1, le_ciSup hbq q]

/-- **Weak-$L^1$ ODE flow stability (Pogodaev 2016, Lemma 2.8):** if `V` and `V_N` share a common
spatial Lipschitz constant `L` and uniform bound `C` on `[0, T]`, and `V_N(·, x) → V(·, x)` weakly
in $L^1([0, T]; \mathbb{R}^d)$ for every $x \in \mathbb{R}^d$, then the Carathéodory flows
converge uniformly on $[0, T]$ for every $x \in \mathbb{R}^d$. -/
theorem tendsto_sup_norm_caratheodoryFlow_sub_of_tendsto_weak_l1 {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V_N : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 < T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (hV_N : ∀ N, IsCaratheodoryUniformLip (V_N N) T) (hC_N : ∀ N, IsUniformlyBoundedOn (V_N N) T)
    {L : ℝ≥0} (hL : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (V t))
    (hL_N : ∀ N, ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (V_N N t))
    {C : ℝ} (hC0 : 0 ≤ C) (hCb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖V t x‖ ≤ C)
    (hCb_N : ∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖V_N N t x‖ ≤ C)
    (hweak : ∀ (x : EuclideanSpace ℝ (Fin d)) (φ : ℝ → EuclideanSpace ℝ (Fin d)),
      Measurable φ → (∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ‖φ t‖ ≤ B) →
      Tendsto (fun N ↦ ∫ t in (0 : ℝ)..T, inner ℝ (φ t) (V_N N t x)) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, inner ℝ (φ t) (V t x))))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∀ ε > 0, ∀ᶠ N in atTop, ∀ t ∈ Icc (0 : ℝ) T,
      ‖caratheodoryFlow hT.le (hV_N N) (hC_N N) t x - caratheodoryFlow hT.le hV hC t x‖ < ε := by
  let X := caratheodoryFlow hT.le hV hC
  have hx_cont := continuousOn_caratheodoryFlow_apply hT.le hV hC x
  intro ε hε
  let δ : ℝ := ε / (2 * Real.exp ((L : ℝ) * T))
  have hδ : 0 < δ := by positivity
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hx_cont) (δ / (6 * ((L : ℝ) + 1) * T)) (by
      positivity)
  obtain ⟨M, hM⟩ := exists_nat_gt (T / min η (δ / (6 * (C + 1))))
  have hM_pos : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by
    have hpos : 0 < T / min η (δ / (6 * (C + 1))) := by positivity
    simp only [h0, Nat.cast_zero] at hM
    exact not_lt_of_gt hpos hM
  let Δ : ℝ := T / (M : ℝ)
  have hΔ_pos : 0 < Δ := by positivity
  have hΔ_min : Δ < min η (δ / (6 * (C + 1))) := by
    dsimp only [Δ]; rw [div_lt_iff₀ (by positivity)] at hM ⊢; nlinarith
  let tk (k : ℕ) : ℝ := (k : ℝ) * Δ
  have htk_M : tk M = T := mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hM_pos.ne')
  have htk_mem {k : ℕ} (hk : k ≤ M) : tk k ∈ Icc (0 : ℝ) T :=
    ⟨by positivity, htk_M ▸ mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk) hΔ_pos.le⟩
  refine (Filter.eventually_all.2 fun m : Fin (M + 1) ↦ Filter.eventually_all.2 fun j : Fin M ↦
    (Metric.tendsto_nhds.1 (tendsto_intervalIntegral_sub_of_weak_l1 hT.le hV hC hV_N hC_N hweak
      (X (tk j.1) x) (htk_mem (Nat.lt_succ_iff.1 m.2))) (δ / (6 * (M : ℝ))) (by positivity)).mono
        fun N hN ↦ by
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hN).mono fun N hN t ht ↦ ?_
  have hi (W : VF d) (hW : IsCaratheodoryUniformLip W T) (hCW : IsUniformlyBoundedOn W T)
      {y : ℝ → Vec d} (hy : ContinuousOn y (Icc (0 : ℝ) T)) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T)
      (hb : b ∈ Icc (0 : ℝ) T) := intervalIntegrable_vecField_comp hT.le hW hCW hy ha hb
  have hint_diff {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) :
      IntervalIntegrable (fun τ ↦ V_N N τ (X τ x) - V τ (X τ x)) volume a b :=
    (hi (V_N N) (hV_N N) (hC_N N) hx_cont ha hb).sub (hi V hV hC hx_cont ha hb)
  refine (norm_flow_sub_of_int_diff hT.le hV hC (hV_N N) (hC_N N) (hL_N N) x hδ.le (fun s hs ↦ ?_)
    ht).trans_lt (by
      dsimp only [δ]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (Real.exp_pos _).ne']
      exact half_lt_self hε)
  let m := min (M - 1) (Nat.floor (s / Δ))
  have hm_lt : m < M := min_lt_iff.2 (Or.inl (Nat.sub_lt hM_pos zero_lt_one))
  have hms1 : tk m ≤ s := by
    dsimp only [tk]; rw [← le_div_iff₀ hΔ_pos]
    exact (Nat.cast_le.2 (min_le_right _ _)).trans (Nat.floor_le (div_nonneg hs.1 hΔ_pos.le))
  have hms2 : s ≤ tk (m + 1) := by
    rcases min_cases (M - 1) (Nat.floor (s / Δ)) with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
    · dsimp only [m]; rw [hm_eq, Nat.sub_add_cancel (by omega), htk_M]; exact hs.2
    · dsimp only [m, tk]; rw [hm_eq]; push_cast; rw [← div_le_iff₀ hΔ_pos]
      exact (Nat.lt_floor_add_one _).le
  have hsum_j (k : ℕ) (hk : k ≤ M) : ‖∫ τ in (0 : ℝ)..(tk k), (V_N N τ (X τ x) - V τ (X τ x))‖ ≤
        (k : ℝ) * (2 * δ / (3 * (M : ℝ))) := by
    induction k with
    | zero => simp [tk]
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      have hk_lt := Nat.lt_of_succ_le hk
      have htk_le : tk k ≤ tk (k + 1) := by dsimp only [tk]; push_cast; nlinarith
      rw [(intervalIntegral.integral_add_adjacent_intervals (hint_diff (left_mem_Icc.2 hT.le)
        (htk_mem hk')) (hint_diff (htk_mem hk') (htk_mem hk))).symm]
      let zj := X (tk k) x
      have h_lip {W : VF d} (hWL : ∀ τ ∈ Icc (0 : ℝ) T, LipschitzWith L (W τ)) :
          ‖∫ τ in (tk k)..(tk (k + 1)), (W τ (X τ x) - W τ zj)‖ ≤ δ / (6 * (M : ℝ)) := by
        have hb := norm_intervalIntegral_le_of_le
          (C := (L : ℝ) * (δ / (6 * ((L : ℝ) + 1) * T))) htk_le fun τ hτ ↦ by
          rw [uIoc_of_le htk_le] at hτ
          have hτ_Icc : τ ∈ Icc (0 : ℝ) T := ⟨(htk_mem hk').1.trans hτ.1.le, hτ.2.trans (htk_mem
            hk).2⟩
          have hx_close := hη_uc τ hτ_Icc (tk k) (htk_mem hk') (by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hτ.1.le)]
            have : tk (k + 1) - tk k = Δ := by dsimp only [tk]; push_cast; ring
            linarith [hτ.2, lt_of_lt_of_le hΔ_min (min_le_left _ _)])
          rw [dist_eq_norm] at hx_close
          simpa [dist_eq_norm] using ((hWL τ hτ_Icc).dist_le_mul (X τ x) zj).trans
            (mul_le_mul_of_nonneg_left hx_close.le L.coe_nonneg)
        rw [show tk (k + 1) - tk k = T / (M : ℝ) by dsimp only [tk, Δ]; push_cast; ring] at hb
        refine hb.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (by linarith : (L : ℝ) ≤ (L : ℝ) + 1) (by positivity)) (by positivity)).trans_eq ?_)
        have hL1 : ((L : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hL1, hT.ne', (Nat.cast_ne_zero.2 hM_pos.ne')]
      have hi_a := hi (V_N N) (hV_N N) (hC_N N) hx_cont (htk_mem hk') (htk_mem hk)
      have hi_b := hi (V_N N) (hV_N N) (hC_N N) (continuousOn_const (c := zj)) (htk_mem hk')
        (htk_mem hk)
      have hi_c := hi V hV hC (continuousOn_const (c := zj)) (htk_mem hk') (htk_mem hk)
      have hi_d := hi V hV hC hx_cont (htk_mem hk') (htk_mem hk)
      have hpiece : (∫ τ in (tk k)..(tk (k + 1)), (V_N N τ (X τ x) - V τ (X τ x))) =
          (∫ τ in (tk k)..(tk (k + 1)), (V_N N τ (X τ x) - V_N N τ zj)) -
          (∫ τ in (tk k)..(tk (k + 1)), (V τ (X τ x) - V τ zj)) +
          ((∫ τ in (0 : ℝ)..(tk (k + 1)), (V_N N τ zj - V τ zj)) -
            ∫ τ in (0 : ℝ)..(tk k), (V_N N τ zj - V τ zj)) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals ((hi (V_N N) (hV_N N) (hC_N N)
          (continuousOn_const (c := zj)) (left_mem_Icc.2 hT.le) (htk_mem hk')).sub (hi V hV hC
          (continuousOn_const (c := zj)) (left_mem_Icc.2 hT.le) (htk_mem hk'))) (hi_b.sub hi_c),
          add_sub_cancel_left, ← intervalIntegral.integral_sub (hi_a.sub hi_b) (hi_d.sub hi_c), ←
          intervalIntegral.integral_add ((hi_a.sub hi_b).sub (hi_d.sub hi_c)) (hi_b.sub hi_c)]
        exact intervalIntegral.integral_congr fun _ _ ↦ by abel
      have hstep : ‖∫ τ in (tk k)..(tk (k + 1)), (V_N N τ (X τ x) - V τ (X τ x))‖ ≤
          2 * δ / (3 * (M : ℝ)) := by
        rw [hpiece]; refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) (norm_sub_le _
          _)).trans ?_)
        have : 4 * (δ / (6 * (M : ℝ))) = 2 * δ / (3 * (M : ℝ)) := by ring
        linarith [h_lip (hL_N N), h_lip hL, (hN ⟨k + 1, Nat.succ_lt_succ hk_lt⟩ ⟨k, hk_lt⟩).le, (hN
          ⟨k, hk_lt.trans (Nat.lt_succ_self M)⟩ ⟨k, hk_lt⟩).le]
      refine (norm_add_le _ _).trans ((add_le_add (ih hk') hstep).trans_eq ?_); push_cast; ring
  have hhead : ‖∫ τ in (0 : ℝ)..(tk m), (V_N N τ (X τ x) - V τ (X τ x))‖ ≤ 2 * δ / 3 :=
    (hsum_j m hm_lt.le).trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 hm_lt.le)
      (by positivity)).trans_eq (by field_simp [(Nat.cast_ne_zero.2 hM_pos.ne')]))
  have htail : ‖∫ τ in (tk m)..s, (V_N N τ (X τ x) - V τ (X τ x))‖ ≤ δ / 3 := by
    have h1 := norm_intervalIntegral_le_of_le (f := fun τ ↦ V_N N τ (X τ x) - V τ (X τ x))
      (C := 2 * C) hms1 fun τ hτ ↦ by
      rw [uIoc_of_le hms1] at hτ
      have hτ_Icc : τ ∈ Icc (0 : ℝ) T := ⟨(htk_mem hm_lt.le).1.trans hτ.1.le, hτ.2.trans hs.2⟩
      linarith [norm_sub_le (V_N N τ (X τ x)) (V τ (X τ x)), hCb_N N τ hτ_Icc (X τ x), hCb τ hτ_Icc
        (X τ x)]
    have hsm : s - tk m ≤ Δ := by
      have : tk (m + 1) - tk m = Δ := by dsimp only [tk]; push_cast; ring
      linarith
    have : Δ * (6 * (C + 1)) < δ := (lt_div_iff₀ (by positivity)).1 (lt_of_lt_of_le hΔ_min
      (min_le_right _ _))
    have := mul_le_mul_of_nonneg_left hsm (show 0 ≤ 2 * C by positivity)
    nlinarith
  rw [(intervalIntegral.integral_add_adjacent_intervals (hint_diff (left_mem_Icc.2 hT.le) (htk_mem
    hm_lt.le)) (hint_diff (htk_mem hm_lt.le) hs)).symm]
  exact (norm_add_le _ _).trans (by linarith)

/-- **Uniform-in-time $W_2$ stability under weak-$L^1$ convergence (Pogodaev 2016, Lemma 2.8):**
under the hypotheses of `tendsto_sup_norm_caratheodoryFlow_sub_of_tendsto_weak_l1`, the pushforward
curves $\mu_N(t) = (X_N(t, \cdot))_\# \mu_0$ converge to $\mu(t) = (X(t, \cdot))_\# \mu_0$
uniformly in $W_2$ over $t \in [0, T]$. -/
theorem tendsto_sup_wassersteinDist_of_tendsto_weak_l1 {d : ℕ}
    {V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V_N : ℕ → ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {T : ℝ}
    (hT : 0 < T) (hV : IsCaratheodoryUniformLip V T) (hC : IsUniformlyBoundedOn V T)
    (hV_N : ∀ N, IsCaratheodoryUniformLip (V_N N) T) (hC_N : ∀ N, IsUniformlyBoundedOn (V_N N) T)
    {L : ℝ≥0} (hL : ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (V t))
    (hL_N : ∀ N, ∀ t ∈ Icc (0 : ℝ) T, LipschitzWith L (V_N N t))
    {C : ℝ} (hC0 : 0 ≤ C) (hCb : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖V t x‖ ≤ C)
    (hCb_N : ∀ N, ∀ t ∈ Icc (0 : ℝ) T, ∀ x, ‖V_N N t x‖ ≤ C)
    (hweak : ∀ (x : EuclideanSpace ℝ (Fin d)) (φ : ℝ → EuclideanSpace ℝ (Fin d)),
      Measurable φ → (∃ B : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ‖φ t‖ ≤ B) →
      Tendsto (fun N ↦ ∫ t in (0 : ℝ)..T, inner ℝ (φ t) (V_N N t x)) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, inner ℝ (φ t) (V t x))))
    (μ₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin d))) :
    Tendsto (fun N ↦ sSup ((fun t ↦ dist (caratheodoryMeasureCurve hT.le (hV_N N) (hC_N N) μ₀ t)
          (caratheodoryMeasureCurve hT.le hV hC μ₀ t)) '' Icc 0 T)) atTop (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ N in atTop, ∀ t ∈ Icc (0 : ℝ) T,
        dist (caratheodoryMeasureCurve hT.le (hV_N N) (hC_N N) μ₀ t)
          (caratheodoryMeasureCurve hT.le hV hC μ₀ t) < ε := by
  let X := caratheodoryFlow hT.le hV hC
  let XN (N : ℕ) := caratheodoryFlow hT.le (hV_N N) (hC_N N)
  let μ := caratheodoryMeasureCurve hT.le hV hC μ₀
  let μN (N : ℕ) := caratheodoryMeasureCurve hT.le (hV_N N) (hC_N N) μ₀
  let μ₀M : Meas d := (μ₀ : Prob d)
  let F (N : ℕ) (x : Vec d) : ℝ := sSup ((fun t ↦ ‖XN N t x - X t x‖) '' Icc 0 T)
  have hsp (N : ℕ) (x : Vec d) := sup_Icc_eq_iSup_rat hT.le
    ((continuousOn_caratheodoryFlow_apply hT.le (hV_N N) (hC_N N) x).sub
      (continuousOn_caratheodoryFlow_apply hT.le hV hC x)).norm
  have hF_nn (N : ℕ) (x : Vec d) : 0 ≤ F N x :=
    (norm_nonneg _).trans (le_csSup (hsp N x).1 ⟨0, left_mem_Icc.2 hT.le, rfl⟩)
  have hF_bdd (N : ℕ) (x : Vec d) : F N x ≤ 2 * C * T :=
    csSup_le (Set.Nonempty.image _ ⟨0, left_mem_Icc.2 hT.le⟩) (by
      rintro _ ⟨t, ht, rfl⟩; have : ‖XN N t x - X t x‖ ≤ ‖XN N t x - x‖ + ‖X t x - x‖ := by
        rw [← norm_sub_rev x (X t x)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      nlinarith [ht.2, norm_caratheodoryFlow_sub_le hT.le (hV_N N) (hC_N N) (hCb_N N) x ht,
        norm_caratheodoryFlow_sub_le hT.le hV hC hCb x ht])
  have hF_meas (N : ℕ) : Measurable (F N) := by
    rw [show F N = fun x ↦ ⨆ q : ℚ, ‖XN N (max 0 (min T q)) x - X (max 0 (min T q)) x‖ from funext
      fun x ↦ (hsp N x).2]
    exact Measurable.iSup fun q ↦ ((lipschitzWith_caratheodoryFlow hT.le (hV_N N) (hC_N N)
      (hL_N N) (max 0 (min T q))).continuous.sub
      (lipschitzWith_caratheodoryFlow hT.le hV hC hL (max 0 (min T q))).continuous).norm.measurable
  have hF_dom (N : ℕ) (x : Vec d) : ‖F N x ^ 2‖ ≤ (2 * C * T) ^ 2 :=
    (Real.norm_of_nonneg (sq_nonneg _)).trans_le (pow_le_pow_left₀ (hF_nn N x) (hF_bdd N x) 2)
  have hint_lim : Tendsto (fun N ↦ ∫ x, F N x ^ 2 ∂μ₀M) atTop (𝓝 0) := by
    rw [← show (∫ _ : Vec d, (0 : ℝ) ∂μ₀M) = 0 by simp]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * C * T) ^ 2)
      (fun N ↦ ((hF_meas N).pow_const 2).aestronglyMeasurable) (integrable_const _)
      (fun N ↦ Eventually.of_forall (hF_dom N)) (Eventually.of_forall fun x ↦ ?_)
    have hF0 : Tendsto (fun N ↦ F N x) atTop (𝓝 0) := Metric.tendsto_nhds.2 fun ε hε ↦
      (tendsto_sup_norm_caratheodoryFlow_sub_of_tendsto_weak_l1 hT hV hC hV_N hC_N hL hL_N
        hC0 hCb hCb_N hweak x (ε / 2) (by positivity)).mono fun N hN ↦ by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (hF_nn N x)]
          exact (csSup_le (Set.Nonempty.image _ ⟨0, left_mem_Icc.2 hT.le⟩)
            (by rintro _ ⟨t, ht, rfl⟩; exact (hN t ht).le)).trans_lt (half_lt_self hε)
    simpa [Function.comp_def] using (continuous_pow 2).continuousAt.tendsto.comp hF0
  have hdist_bdd (N : ℕ) := (sup_Icc_eq_iSup_rat hT.le (continuous_dist.comp_continuousOn
    ((continuousOn_caratheodoryMeasureCurve hT.le (hV_N N) (hC_N N) μ₀).prodMk
      (continuousOn_caratheodoryMeasureCurve hT.le hV hC μ₀)))).1
  have hsup_nn (N : ℕ) : 0 ≤ sSup ((fun t ↦ dist (μN N t) (μ t)) '' Icc (0 : ℝ) T) :=
    (dist_nonneg (x := μN N 0) (y := μ 0)).trans (le_csSup (hdist_bdd N) ⟨0, left_mem_Icc.2 hT.le,
      rfl⟩)
  have hW_sup_le (N : ℕ) : sSup ((fun t ↦ dist (μN N t) (μ t)) '' Icc (0 : ℝ) T) ≤
      Real.sqrt (∫ x, F N x ^ 2 ∂μ₀M) := by
    refine csSup_le (Set.Nonempty.image _ ⟨0, left_mem_Icc.2 hT.le⟩) ?_
    rintro _ ⟨t, ht, rfl⟩
    have hft := lipschitzWith_caratheodoryFlow hT.le (hV_N N) (hC_N N) (hL_N N) t
    have hgt := lipschitzWith_caratheodoryFlow hT.le hV hC hL t
    have heLp : eLpNorm (fun x ↦ edist (XN N t x) (X t x)) 2 μ₀M ^ (2 : ℝ) =
        ∫⁻ x, edist (XN N t x) (X t x) ^ (2 : ℝ) ∂μ₀M := by
      rw [TauCeti.eLpNorm_eq_lintegral_rpow (μ := μ₀M) (p := 2) (by norm_num) ENNReal.coe_ne_top
        (hft.continuous.measurable.edist hgt.continuous.measurable).aemeasurable]
      simp only [ENNReal.toReal_ofNat, one_div]
      rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
    have hsq_ed : edist (μN N t) (μ t) ^ (2 : ℝ) ≤ ENNReal.ofReal (∫ x, F N x ^ 2 ∂μ₀M) := by
      rw [TauCeti.WassersteinSpace.edist_def, caratheodoryMeasureCurve_coe,
        caratheodoryMeasureCurve_coe]
      refine ((ENNReal.rpow_le_rpow (wassersteinEDist_map_map_le μ₀M hft.continuous.measurable
        hgt.continuous.measurable 2) (by norm_num)).trans_eq heLp).trans
        ((lintegral_mono fun x ↦ ?_).trans_eq
          (ofReal_integral_eq_lintegral_ofReal ((integrable_const ((2 * C * T) ^ 2)).mono'
            ((hF_meas N).pow_const 2).aestronglyMeasurable (Eventually.of_forall (hF_dom N)))
            (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm)
      rw [edist_dist, dist_eq_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
        (le_csSup (hsp N x).1 ⟨t, ht, rfl⟩) 2)
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsq_ed
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), ENNReal.rpow_two,
      ENNReal.toReal_pow, ← dist_edist] at h1
    exact Real.le_sqrt_of_sq_le h1
  have hsup_lim : Tendsto (fun N ↦ sSup ((fun t ↦ dist (μN N t) (μ t)) '' Icc (0 : ℝ) T)) atTop (𝓝
    0) :=
    squeeze_zero hsup_nn hW_sup_le
      (by simpa [Function.comp_def] using (Real.continuous_sqrt.continuousAt.tendsto.comp hint_lim))
  exact ⟨hsup_lim, fun ε hε ↦ (Metric.tendsto_nhds.1 hsup_lim ε hε).mono fun N hN t ht ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hsup_nn N)] at hN
    exact (le_csSup (hdist_bdd N) ⟨t, ht, rfl⟩).trans_lt hN⟩

end WeakL1Stability

end Papers.arxiv_2205_09241
