module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiří Benedikt, Petr Girg, Lukáš Kotrla,
   Peter Takáč, "On the strong comparison principle for degenerate elliptic problems with
   convection", arXiv:2202.00106 (v1), https://arxiv.org/abs/2202.00106, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126267. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00106.Regularity

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval

/-!
# The Weak Comparison Principle and Interior Strong Comparison Corollary

This module establishes the Gâteaux directional derivative of the convection-free Dirichlet
energy functional on $W_0^{1,p}(-1, 1)$, the general interval Weak Comparison Principle and its
specialization to $[-1, 1]$ under Hypothesis **(M)**, the source-shift reduction when the
reaction $\varphi(x, s) = \varphi_0(x)$ is independent of $s$, and the interior Strong Comparison
Principle dichotomy on $(-1, 1)$ when $\varphi \equiv 0$, all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2202.00106».hasDerivAt_dirichletEnergy`,
  `Papers.«arxiv-2202.00106».deriv_dirichletEnergy`,
  `Papers.«arxiv-2202.00106».isDirichletWeakSolution_zero_drift_iff_deriv_dirichletEnergy`:
  Gâteaux differentiability of $\mathcal{E}$ along directions in $W_0^{1,p}(-1, 1)$ and the
  Euler--Lagrange characterization of convection-free homogeneous Dirichlet weak solutions.
* `Papers.«arxiv-2202.00106».convection_posPart_ibp`,
  `Papers.«arxiv-2202.00106».reaction_sub_eq_intervalIntegral_mul`,
  `Papers.«arxiv-2202.00106».weak_comparison_on_interval`,
  `Papers.«arxiv-2202.00106».prop_weak_comparison`:
  convection integration-by-parts identity, reaction secant factorization, general compact-interval
  Weak Comparison Principle via $(u - v)^+ \in W_0^{1,p}(a, c)$, and its specialization on
  $[-1, 1]$.
* `Papers.«arxiv-2202.00106».isWeakSolutionOn_sub_source_iff`,
  `Papers.«arxiv-2202.00106».isWeakSolution_sub_source_iff`:
  equivalence shifting $u$-independent reactions $\varphi_0(x)$ into the right-hand source.
* `Papers.«arxiv-2202.00106».cor_interior_strong_comparison_shift`,
  `Papers.«arxiv-2202.00106».cor_interior_strong_comparison_a`,
  `Papers.«arxiv-2202.00106».cor_interior_strong_comparison_b`,
  `Papers.«arxiv-2202.00106».cor_interior_strong_comparison_dichotomy`:
  the interior uniform positive-gap comparison on compact subintervals $[a_{-1}, a_1] \subset
  (-1, 1)$, open-interval structure of $P_1 = \{x \in (-1, 1) \mid u(x) < v(x)\}$ when nonempty,
  characterization of $P_1 = \emptyset$, and full mutually exclusive dichotomy.

## Source correspondence

* Variational energy functional `\eqref{energy:ell_PDE}` in `arXiv:2202.00106v1` (§1.3,
  lines 1087–1110).
* Weak Comparison Principle `\label{prop-Weak_Comp}` and proof identities `\eqref{e:(u-v)^+}`,
  `\eqref{e:b(u'-v')(u-v)^+}`, `\eqref{e:(u'-v')}`, `\eqref{e:phi(u)-phi(v)}`, and
  `\eqref{ineq:(u-v)^+}` in `arXiv:2202.00106v1` (§2.1, lines 1266–1407).
* Reduction to $\varphi \equiv 0$ `\eqref{eq:WCP:varphi=0}` and interior Strong Comparison
  Principle `\label{cor-Int_Strong_Comp}` in `arXiv:2202.00106v1` (§2.1, lines 1418–1522).
-/

public section

namespace Papers.arxiv_2202_00106

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-! ### Variational energy directional derivative -/

private lemma hasDerivAt_one_div_mul_abs_rpow {p : ℝ} (hp : 1 < p) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (1 / p) * |r| ^ p) (pLaplaceFlux p s) s := by
  have hp0 : p ≠ 0 := by linarith
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have hd : HasDerivAt (fun r : ℝ ↦ r ^ p) (p * (-s) ^ (p - 1)) (-s) :=
      Real.hasDerivAt_rpow_const (Or.inl (neg_pos.mpr hs).ne')
    have hcomp := (hd.comp s (hasDerivAt_id s).neg).const_mul (1 / p)
    rw [show (1 / p) * (p * (-s) ^ (p - 1) * -1) = pLaplaceFlux p s by
      rw [pLaplaceFlux_of_nonpos hp hs.le]; field_simp] at hcomp
    exact hcomp.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hs) fun r hr ↦ by
        dsimp only [Function.comp_def]; rw [abs_of_neg hr])
  · rw [pLaplaceFlux_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Continuous fun r : ℝ ↦ (1 / p) * |r| ^ (p - 1) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
    have hlim : Tendsto (fun r : ℝ ↦ (1 / p) * |r| ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : p - 1 ≠ 0)] using
        (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with r (hr : r ≠ 0)
    have hr_pos : 0 < |r| := abs_pos.mpr hr
    rw [zero_add, abs_zero, Real.zero_rpow hp0, mul_zero, sub_zero, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv, abs_mul,
      abs_of_pos (one_div_pos.mpr (by linarith : 0 < p)),
      abs_of_pos (Real.rpow_pos_of_pos hr_pos p),
      show p = (p - 1) + 1 by ring, Real.rpow_add hr_pos, Real.rpow_one]
    exact le_of_eq (by field_simp; ring_nf)
  · have hd : HasDerivAt (fun r : ℝ ↦ r ^ p) (p * s ^ (p - 1)) s :=
      Real.hasDerivAt_rpow_const (Or.inl hs.ne')
    have hcomp := hd.const_mul (1 / p)
    rw [show (1 / p) * (p * s ^ (p - 1)) = pLaplaceFlux p s by
      rw [pLaplaceFlux_of_nonneg hp hs.le]; field_simp] at hcomp
    exact hcomp.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hs) fun r hr ↦ by
        dsimp only; rw [abs_of_pos hr])

/-- Pointwise derivative of the reaction primitive $\Phi(x, s) = \int_0^s \varphi(x, t)\,
\mathrm{d}t$ with respect to the state variable $s$. -/
theorem hasDerivAt_reactionPotential {φ : ℝ → ℝ → ℝ} {x : ℝ} (hφx : Continuous (φ x)) (s : ℝ) :
    HasDerivAt (reactionPotential φ x) (φ x s) s := by
  rw [funext (reactionPotential_apply φ x)]
  exact intervalIntegral.integral_hasDerivAt_right (hφx.intervalIntegrable 0 s)
    hφx.aestronglyMeasurable.stronglyMeasurableAtFilter hφx.continuousAt

private lemma exists_continuousOn_value_unit {p : ℝ}
    (u : TauCeti.W1p volume unitOpenInterval (sobolevExp p)) :
    ∃ u₀ : ℝ → ℝ, ContinuousOn u₀ (Set.Icc (-1) 1) ∧
      TauCeti.W1p.value u =ᵐ[volume.restrict (Set.Ioo (-1) 1)] u₀ := by
  have : IsFiniteMeasure (volume.restrict (unitOpenInterval : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo (-1) 1
  have hw : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (-1) 1, isOpen_Ioo⟩
      (TauCeti.W1p.value u) (TauCeti.W1p.gradient u) 1 := by
    simpa [unitOpenInterval_def, openInterval_def] using
      (TauCeti.W1p.hasWeakFDerivOn u).hasWeakLineDerivOn 1
  exact hw.exists_continuousOn_ae_eq
    ((Lp.memLp (TauCeti.W1p.gradient u)).integrable (one_le_sobolevExp p))

private lemma hasDerivAt_kineticEnergy {p : ℝ} (hp : 1 < p)
    (u η : TauCeti.W1p0 volume unitOpenInterval (sobolevExp p)) :
    HasDerivAt
      (fun t : ℝ ↦ (1 / p) * ∫ x in Set.Ioo (-1) 1,
        |TauCeti.W1p.gradient (u + t • η).1 x| ^ p)
      (∫ x in Set.Ioo (-1) 1,
        pLaplaceFlux p (TauCeti.W1p.gradient u.1 x) * TauCeti.W1p.gradient η.1 x) 0 := by
  have hp0 : 0 < p := by linarith
  set μ : Measure ℝ := volume.restrict (Set.Ioo (-1 : ℝ) 1)
  set gu : ℝ → ℝ := ⇑(TauCeti.W1p.gradient u.1)
  set gη : ℝ → ℝ := ⇑(TauCeti.W1p.gradient η.1)
  have hgu_lp : MemLp gu (ENNReal.ofReal p) μ := by
    simpa [gu, μ, sobolevExp_of_one_le hp.le] using Lp.memLp (TauCeti.W1p.gradient u.1)
  have hgη_lp : MemLp gη (ENNReal.ofReal p) μ := by
    simpa [gη, μ, sobolevExp_of_one_le hp.le] using Lp.memLp (TauCeti.W1p.gradient η.1)
  have hkin_eq : ∀ t : ℝ,
      (1 / p) * (∫ x in Set.Ioo (-1) 1, |TauCeti.W1p.gradient (u + t • η).1 x| ^ p) =
        ∫ x, (1 / p) * |gu x + t * gη x| ^ p ∂μ := fun t ↦ by
    have hg_add : TauCeti.W1p.gradient (u + t • η).1 =
        TauCeti.W1p.gradient u.1 + t • TauCeti.W1p.gradient η.1 := by
      change TauCeti.W1p.gradient (u.1 + t • η.1) = _
      rw [TauCeti.W1p.gradient_add, ← TauCeti.W1p.gradientL_apply (t • η.1), map_smul,
        TauCeti.W1p.gradientL_apply]
    have hae : TauCeti.W1p.gradient (u + t • η).1 =ᵐ[μ] fun x ↦ gu x + t * gη x := by
      rw [hg_add]
      filter_upwards [Lp.coeFn_add (TauCeti.W1p.gradient u.1) (t • TauCeti.W1p.gradient η.1),
        Lp.coeFn_smul t (TauCeti.W1p.gradient η.1)] with x hx1 hx2
      rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [funext hkin_eq]
  have hp_cont : Continuous fun s : ℝ ↦ (1 / p) * |s| ^ p :=
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le)
  have hG_lp : MemLp (fun x ↦ |gu x| + |gη x|) (ENNReal.ofReal p) μ :=
    (by simpa [Real.norm_eq_abs] using hgu_lp.norm : MemLp (fun x ↦ |gu x|) _ μ).add
      (by simpa [Real.norm_eq_abs] using hgη_lp.norm)
  have hbound_int : Integrable (fun x ↦ (|gu x| + |gη x|) ^ p) μ := by
    refine (hG_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal hp0.le, Real.norm_of_nonneg (by positivity)]
  have hF0_int : Integrable (fun x ↦ (1 / p) * |gu x + (0 : ℝ) * gη x| ^ p) μ := by
    refine ((hgu_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top).const_mul (1 / p)).congr (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal hp0.le, Real.norm_eq_abs, zero_mul, add_zero]
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ (1 / p) * |gu x + t * gη x| ^ p)
    (F' := fun t x ↦ pLaplaceFlux p (gu x + t * gη x) * gη x)
    (bound := fun x ↦ (|gu x| + |gη x|) ^ p)
    (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Filter.Eventually.of_forall fun t ↦ hp_cont.comp_aestronglyMeasurable
      (hgu_lp.aestronglyMeasurable.add (hgη_lp.aestronglyMeasurable.const_mul t)))
    hF0_int
    (((continuous_pLaplaceFlux hp).comp_aestronglyMeasurable
      (hgu_lp.aestronglyMeasurable.add (hgη_lp.aestronglyMeasurable.const_mul 0))).mul
      hgη_lp.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x t ht ↦ by
      have ht_le : |t| ≤ 1 := (mem_ball_zero_iff.mp ht).le
      rw [Real.norm_eq_abs, abs_mul, abs_pLaplaceFlux hp]
      set G := |gu x| + |gη x|
      have hG_nonneg : 0 ≤ G := by positivity
      have h1 : |gu x + t * gη x| ≤ G := by
        calc
          |gu x + t * gη x| ≤ |gu x| + |t * gη x| := abs_add_le _ _
          _ = |gu x| + |t| * |gη x| := by rw [abs_mul]
          _ ≤ |gu x| + 1 * |gη x| :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_right ht_le (abs_nonneg _))
          _ = G := by ring
      have h2 : |gη x| ≤ G := le_add_of_nonneg_left (abs_nonneg _)
      rcases hG_nonneg.eq_or_lt with hG0 | hG_pos
      · have hgη0 : |gη x| = 0 := le_antisymm (h2.trans_eq hG0.symm) (abs_nonneg _)
        rw [← hG0, hgη0, mul_zero, Real.zero_rpow hp0.ne']
      · calc
          |gu x + t * gη x| ^ (p - 1) * |gη x| ≤ G ^ (p - 1) * G :=
            mul_le_mul (Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)) h2 (abs_nonneg _)
              (Real.rpow_nonneg hG_nonneg _)
          _ = G ^ p := by
            rw [show p = (p - 1) + 1 by ring, Real.rpow_add hG_pos, Real.rpow_one]; ring_nf)
    hbound_int
    (Filter.Eventually.of_forall fun x t _ ↦ by
      have hc := (hasDerivAt_one_div_mul_abs_rpow hp (gu x + t * gη x)).comp t
        (((hasDerivAt_id t).mul_const (gη x)).const_add (gu x))
      rw [one_mul] at hc
      exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))).2
  simpa only [zero_mul, add_zero] using hd

private lemma hasDerivAt_potentialEnergy {p : ℝ} {φ : ℝ → ℝ → ℝ}
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc (-1) 1 ×ˢ Set.univ))
    (u η : TauCeti.W1p0 volume unitOpenInterval (sobolevExp p)) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ x in Set.Ioo (-1) 1,
        reactionPotential φ x (TauCeti.W1p.value (u + t • η).1 x))
      (∫ x in Set.Ioo (-1) 1,
        φ x (TauCeti.W1p.value u.1 x) * TauCeti.W1p.value η.1 x) 0 := by
  set μ : Measure ℝ := volume.restrict (Set.Ioo (-1 : ℝ) 1)
  have : IsFiniteMeasure μ := Real.isFiniteMeasure_restrict_Ioo (-1) 1
  obtain ⟨u₀, hu₀_cont, hu₀_ae⟩ := exists_continuousOn_value_unit u.1
  obtain ⟨η₀, hη₀_cont, hη₀_ae⟩ := exists_continuousOn_value_unit η.1
  have hpot_eq : ∀ t : ℝ,
      (∫ x in Set.Ioo (-1) 1, reactionPotential φ x (TauCeti.W1p.value (u + t • η).1 x)) =
        ∫ x, reactionPotential φ x (u₀ x + t * η₀ x) ∂μ := fun t ↦ by
    have hae : TauCeti.W1p.value (u + t • η).1 =ᵐ[μ] fun x ↦ u₀ x + t * η₀ x := by
      change TauCeti.W1p.value (u.1 + t • η.1) =ᵐ[μ] _
      filter_upwards [TauCeti.W1p.value_add_ae u.1 (t • η.1), TauCeti.W1p.value_smul_ae t η.1,
        hu₀_ae, hη₀_ae] with x hx1 hx2 hxu hxη
      rw [hx1, Pi.add_apply, hx2, Pi.smul_apply, smul_eq_mul, hxu, hxη]
    exact integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [funext hpot_eq]
  have h1 : (-1 : ℝ) ≤ 1 := by norm_num
  set φExt : ℝ → ℝ → ℝ := fun x s ↦ φ (Set.projIcc (-1) 1 h1 x) s
  have hproj_cont : Continuous fun q : ℝ × ℝ ↦ ((Set.projIcc (-1) 1 h1 q.1 : ℝ), q.2) :=
    ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk continuous_snd
  have hφExt_cont : Continuous (Function.uncurry φExt) :=
    hφ.comp_continuous hproj_cont fun q ↦ ⟨(Set.projIcc (-1) 1 h1 q.1).2, trivial⟩
  have hφx_cont : ∀ x ∈ Set.Icc (-1 : ℝ) 1, Continuous (φ x) := fun x hx ↦ by
    have hc : Continuous (φExt x) := hφExt_cont.comp (continuous_const.prodMk continuous_id)
    simpa only [φExt, Set.projIcc_of_mem h1 hx] using hc
  have hΦ_contOn : ContinuousOn (fun q : ℝ × ℝ ↦ reactionPotential φ q.1 q.2)
      (Set.Icc (-1) 1 ×ˢ Set.univ) := by
    have hΦExt_cont : Continuous fun q : ℝ × ℝ ↦
        (∫ θ in (0 : ℝ)..1, φExt q.1 (θ * q.2)) * q.2 :=
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (q : ℝ × ℝ) (θ : ℝ) ↦ φExt q.1 (θ * q.2))
        (hφExt_cont.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.mul (continuous_snd.comp continuous_fst)))) 0 1).mul continuous_snd
    refine hΦExt_cont.continuousOn.congr fun ⟨x, s⟩ ⟨hx, _⟩ ↦ ?_
    dsimp only
    have hftc := intervalIntegral.integral_unitInterval_deriv_eq_sub
      (𝕜 := ℝ) (E := ℝ) (f := reactionPotential φ x) (f' := φ x) (z₀ := 0) (z₁ := s)
      ((hφx_cont x hx).comp (continuous_const.add
        (continuous_id.mul continuous_const))).continuousOn
      (fun _ _ ↦ hasDerivAt_reactionPotential (hφx_cont x hx) _)
    rw [zero_add, reactionPotential_zero, sub_zero, smul_eq_mul] at hftc
    rw [← hftc, mul_comm]
    congr 1
    exact intervalIntegral.integral_congr fun θ _ ↦ by
      simp only [φExt, Set.projIcc_of_mem h1 hx, smul_eq_mul, zero_add]
  have hFt_cont : ∀ t : ℝ,
      ContinuousOn (fun x ↦ reactionPotential φ x (u₀ x + t * η₀ x)) (Set.Icc (-1) 1) :=
    fun t ↦ hΦ_contOn.comp (continuousOn_id.prodMk
      (hu₀_cont.add (continuousOn_const.mul hη₀_cont))) fun _ hx ↦ ⟨hx, trivial⟩
  obtain ⟨Mu, hMu⟩ := isCompact_Icc.exists_bound_of_continuousOn hu₀_cont
  obtain ⟨Mη, hMη⟩ := isCompact_Icc.exists_bound_of_continuousOn hη₀_cont
  set R := |Mu| + |Mη|
  obtain ⟨Mφ, hMφ⟩ :=
    (isCompact_Icc.prod (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn
      (hφ.mono (Set.prod_mono_right (Set.subset_univ _)))
  have hF'0_cont : ContinuousOn (fun x ↦ φ x (u₀ x + (0 : ℝ) * η₀ x) * η₀ x) (Set.Icc (-1) 1) :=
    (hφ.comp (continuousOn_id.prodMk (hu₀_cont.add (continuousOn_const.mul hη₀_cont)))
      fun _ hx ↦ ⟨hx, trivial⟩).mul hη₀_cont
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ reactionPotential φ x (u₀ x + t * η₀ x))
    (F' := fun t x ↦ φ x (u₀ x + t * η₀ x) * η₀ x)
    (bound := fun _ ↦ |Mφ| * |Mη|)
    (Metric.ball_mem_nhds (0 : ℝ) one_pos)
    (Filter.Eventually.of_forall fun t ↦
      ((hFt_cont t).mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    ((hFt_cont 0).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    ((hF'0_cont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    ((ae_restrict_mem measurableSet_Ioo).mono fun x hx t ht ↦ by
      have hx_Icc := Set.Ioo_subset_Icc_self hx
      have ht_le : |t| ≤ 1 := (mem_ball_zero_iff.mp ht).le
      have hu_le : |u₀ x| ≤ |Mu| := (Real.norm_eq_abs _ ▸ hMu x hx_Icc).trans (le_abs_self _)
      have hη_le : |η₀ x| ≤ |Mη| := (Real.norm_eq_abs _ ▸ hMη x hx_Icc).trans (le_abs_self _)
      have hs_le : |u₀ x + t * η₀ x| ≤ R := by
        calc
          |u₀ x + t * η₀ x| ≤ |u₀ x| + |t * η₀ x| := abs_add_le _ _
          _ = |u₀ x| + |t| * |η₀ x| := by rw [abs_mul]
          _ ≤ |Mu| + 1 * |Mη| :=
            add_le_add hu_le (mul_le_mul ht_le hη_le (abs_nonneg _) zero_le_one)
          _ = R := by ring
      have hmemK : (x, u₀ x + t * η₀ x) ∈ Set.Icc (-1) 1 ×ˢ Set.Icc (-R) R :=
        ⟨hx_Icc, abs_le.mp hs_le⟩
      rw [norm_mul]
      exact mul_le_mul ((hMφ _ hmemK).trans (le_abs_self _))
        ((hMη x hx_Icc).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _))
    (integrable_const (μ := μ) (|Mφ| * |Mη|))
    ((ae_restrict_mem (μ := volume) measurableSet_Ioo).mono fun x hx t _ ↦ by
      have hc := (hasDerivAt_reactionPotential (hφx_cont x (Set.Ioo_subset_Icc_self hx))
        (u₀ x + t * η₀ x)).comp t (((hasDerivAt_id t).mul_const (η₀ x)).const_add (u₀ x))
      rw [one_mul] at hc
      exact hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl))).2
  have htarget : (∫ x, φ x (u₀ x + (0 : ℝ) * η₀ x) * η₀ x ∂μ) =
      ∫ x in Set.Ioo (-1) 1, φ x (TauCeti.W1p.value u.1 x) * TauCeti.W1p.value η.1 x :=
    integral_congr_ae (by
      filter_upwards [hu₀_ae, hη₀_ae] with x hxu hxη
      rw [zero_mul, add_zero, hxu, hxη])
  rwa [htarget] at hd

/-- Gâteaux differentiability at $t = 0$ of the convection-free Dirichlet energy functional
$\mathcal{E}(u + t \eta)$ on $W_0^{1,p}(-1, 1)$ for $p > 1$ and continuous reaction $\varphi$. -/
theorem hasDerivAt_dirichletEnergy {p : ℝ} {φ : ℝ → ℝ → ℝ} (hp : 1 < p)
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc (-1) 1 ×ˢ Set.univ))
    (u η : TauCeti.W1p0 volume unitOpenInterval (sobolevExp p)) :
    HasDerivAt (fun t : ℝ ↦ dirichletEnergy p φ (u + t • η))
      ((∫ x in Set.Ioo (-1) 1,
          pLaplaceFlux p (TauCeti.W1p.gradient u.1 x) * TauCeti.W1p.gradient η.1 x) +
        ∫ x in Set.Ioo (-1) 1,
          φ x (TauCeti.W1p.value u.1 x) * TauCeti.W1p.value η.1 x) 0 := by
  have heq : (fun t : ℝ ↦ dirichletEnergy p φ (u + t • η)) = fun t : ℝ ↦
      (1 / p) * (∫ x in Set.Ioo (-1) 1, |TauCeti.W1p.gradient (u + t • η).1 x| ^ p) +
        ∫ x in Set.Ioo (-1) 1, reactionPotential φ x (TauCeti.W1p.value (u + t • η).1 x) :=
    funext fun t ↦ dirichletEnergy_apply p φ (u + t • η)
  rw [heq]
  exact (hasDerivAt_kineticEnergy hp u η).add (hasDerivAt_potentialEnergy hφ u η)

/-- Explicit formula for the Gâteaux derivative
$\left.\frac{\mathrm{d}}{\mathrm{d}t} \mathcal{E}(u + t \eta)\right|_{t = 0}$ on
$W_0^{1,p}(-1, 1)$. -/
theorem deriv_dirichletEnergy {p : ℝ} {φ : ℝ → ℝ → ℝ} (hp : 1 < p)
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc (-1) 1 ×ˢ Set.univ))
    (u η : TauCeti.W1p0 volume unitOpenInterval (sobolevExp p)) :
    deriv (fun t : ℝ ↦ dirichletEnergy p φ (u + t • η)) 0 =
      (∫ x in Set.Ioo (-1) 1,
          pLaplaceFlux p (TauCeti.W1p.gradient u.1 x) * TauCeti.W1p.gradient η.1 x) +
        ∫ x in Set.Ioo (-1) 1,
          φ x (TauCeti.W1p.value u.1 x) * TauCeti.W1p.value η.1 x :=
  (hasDerivAt_dirichletEnergy hp hφ u η).deriv

/-- Euler--Lagrange characterization in the convection-free case $b \equiv 0$: a continuous
function $u$ on $[-1, 1]$ with $u(\pm 1) = 0$ representing $U \in W_0^{1,p}(-1, 1)$ is a
homogeneous Dirichlet weak solution with source $f$ if and only if the Gâteaux derivative of
$\mathcal{E}$ at $U$ along every $\eta \in W_0^{1,p}(-1, 1)$ equals $\int_{-1}^1 f \eta$. -/
theorem isDirichletWeakSolution_zero_drift_iff_deriv_dirichletEnergy {p : ℝ} {φ : ℝ → ℝ → ℝ}
    {f u : ℝ → ℝ} (hp : 1 < p)
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc (-1) 1 ×ˢ Set.univ))
    (hu_cont : ContinuousOn u (Set.Icc (-1) 1)) (hleft : u (-1) = 0) (hright : u 1 = 0)
    (U : TauCeti.W1p0 volume unitOpenInterval (sobolevExp p))
    (hU : TauCeti.W1p.value U.1 =ᵐ[volume.restrict (Set.Ioo (-1) 1)] u) :
    IsDirichletWeakSolution p (fun _ ↦ 0) φ f u ↔
      ∀ η : TauCeti.W1p0 volume unitOpenInterval (sobolevExp p),
        deriv (fun t : ℝ ↦ dirichletEnergy p φ (U + t • η)) 0 =
          ∫ x in Set.Ioo (-1) 1, f x * TauCeti.W1p.value η.1 x := by
  rw [isDirichletWeakSolution_iff, isWeakSolutionOn_iff, ← unitOpenInterval_def]
  have hφ_eq : ∀ η : TauCeti.W1p0 volume unitOpenInterval (sobolevExp p),
      (∫ x in Set.Ioo (-1) 1, φ x (TauCeti.W1p.value U.1 x) * TauCeti.W1p.value η.1 x) =
        ∫ x in Set.Ioo (-1) 1, φ x (u x) * TauCeti.W1p.value η.1 x := fun η ↦
    integral_congr_ae (hU.mono fun x hx ↦ by dsimp only; rw [hx])
  refine ⟨fun ⟨⟨_, _, _, V, hV, hweak⟩, _, _⟩ η ↦ ?_, fun hcrit ↦ ?_⟩
  · have hUV : U.1 = V := TauCeti.W1p.ext_value (Lp.ext (hU.trans hV.symm))
    rw [deriv_dirichletEnergy hp hφ U η, hφ_eq η, hUV]
    have hw := hweak η
    have hz : (∫ x in Set.Ioo (-1) 1,
        (0 : ℝ) * TauCeti.W1p.gradient V x * TauCeti.W1p.value η.1 x) = 0 := by simp
    rw [hz, sub_zero] at hw
    exact hw
  · refine ⟨⟨by norm_num, hp, hu_cont, U.1, hU, fun η ↦ ?_⟩, hleft, hright⟩
    have hc := hcrit η
    rw [deriv_dirichletEnergy hp hφ U η, hφ_eq η] at hc
    have hz : (∫ x in Set.Ioo (-1) 1,
        (0 : ℝ) * TauCeti.W1p.gradient U.1 x * TauCeti.W1p.value η.1 x) = 0 := by simp
    rw [hz, sub_zero]
    exact hc

/-! ### Integration by parts, secant identities, and Weak Comparison Principle -/

private lemma hasDerivAt_max_zero_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ max s 0 ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [max_eq_right ht.le, mul_zero]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦ by
        dsimp only; rw [max_eq_right hs.le, zero_pow two_ne_zero])
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlim : Tendsto (fun s : ℝ ↦ |s|) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    rw [zero_add, max_self, zero_pow two_ne_zero, sub_zero, smul_eq_mul]
    rcases le_or_gt s 0 with hs0 | hs0
    · rw [max_eq_right hs0, zero_pow two_ne_zero, mul_zero, norm_zero]
      exact abs_nonneg s
    · rw [max_eq_left hs0.le, show s⁻¹ * s ^ 2 = s by field_simp, Real.norm_eq_abs]
  · rw [max_eq_left ht.le]
    have hd := hasDerivAt_pow 2 t
    rw [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at hd
    exact hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ by
        dsimp only; rw [max_eq_left hs.le])

/-- Integration-by-parts identity for the convection term tested against $w = \max(u - v, 0)$
when $u(a) \le v(a)$ and $u(c) \le v(c)$:
$\int_a^c b(x) (u'(x) - v'(x)) w(x)\,\mathrm{d}x = -\frac{1}{2} \int_a^c b'(x) w(x)^2\,
\mathrm{d}x$. -/
theorem convection_posPart_ibp {a c : ℝ} {b u v : ℝ → ℝ} (hac : a < c)
    (hb : ContDiffOn ℝ 1 b (Set.Icc a c)) (hu : ContDiffOn ℝ 1 u (Set.Icc a c))
    (hv : ContDiffOn ℝ 1 v (Set.Icc a c)) (hleft : u a ≤ v a) (hright : u c ≤ v c) :
    (∫ x in Set.Ioo a c, b x * (deriv u x - deriv v x) * max (u x - v x) 0) =
      -(1 / 2 : ℝ) * ∫ x in Set.Ioo a c, deriv b x * max (u x - v x) 0 ^ 2 := by
  set w : ℝ → ℝ := fun x ↦ max (u x - v x) 0
  have hw_cont : ContinuousOn w (Set.Icc a c) :=
    (hu.continuousOn.sub hv.continuousOn).sup continuousOn_const
  set F : ℝ → ℝ := fun x ↦ b x * w x ^ 2
  have hF_cont : ContinuousOn F (Set.Icc a c) := hb.continuousOn.mul (hw_cont.pow 2)
  have hFa : F a = 0 := by simp [F, w, max_eq_right (sub_nonpos.mpr hleft)]
  have hFc : F c = 0 := by simp [F, w, max_eq_right (sub_nonpos.mpr hright)]
  have hdb_cont := hb.continuousOn_derivWithin (uniqueDiffOn_Icc hac) le_rfl
  have hdu_cont := hu.continuousOn_derivWithin (uniqueDiffOn_Icc hac) le_rfl
  have hdv_cont := hv.continuousOn_derivWithin (uniqueDiffOn_Icc hac) le_rfl
  have h1_int : IntegrableOn (fun x ↦ deriv b x * w x ^ 2) (Set.Ioo a c) volume :=
    ((hdb_cont.mul (hw_cont.pow 2)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun x hx ↦ by
        simp only [Pi.mul_apply, Pi.pow_apply]
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]) measurableSet_Ioo
  have h2_int : IntegrableOn (fun x ↦ b x * (deriv u x - deriv v x) * w x)
      (Set.Ioo a c) volume :=
    (((hb.continuousOn.mul (hdu_cont.sub hdv_cont)).mul
      hw_cont).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun x hx ↦ by
        simp only [Pi.mul_apply, Pi.sub_apply]
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2),
          derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]) measurableSet_Ioo
  set G : ℝ → ℝ := fun x ↦ deriv b x * w x ^ 2 + 2 * (b x * (deriv u x - deriv v x) * w x)
  have hG_int : IntegrableOn G (Set.Ioo a c) volume := h1_int.add (h2_int.const_mul 2)
  have hF_deriv : ∀ x ∈ Set.Ioo a c, HasDerivAt F (G x) x := fun x hx ↦ by
    have hnhds : Set.Icc a c ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
    have hbd : HasDerivAt b (deriv b x) x :=
      ((hb.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt
    have hud : HasDerivAt u (deriv u x) x :=
      ((hu.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt
    have hvd : HasDerivAt v (deriv v x) x :=
      ((hv.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt
    have hwd : HasDerivAt (fun y ↦ w y ^ 2) (2 * w x * (deriv u x - deriv v x)) x :=
      ((hasDerivAt_max_zero_sq (u x - v x)).comp x (hud.sub hvd)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hprod := (hbd.mul hwd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [show deriv b x * w x ^ 2 + b x * (2 * w x * (deriv u x - deriv v x)) = G x by
      dsimp only [G]; ring] at hprod
    exact hprod
  have hftc := MeasureTheory.integral_eq_of_hasDerivAt_off_countable F G Set.countable_empty
    (by simpa [Set.uIcc_of_le hac.le] using hF_cont)
    (fun x hx ↦ hF_deriv x ⟨(le_min le_rfl hac.le).trans_lt hx.1.1,
      hx.1.2.trans_le (max_le hac.le le_rfl)⟩)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hac.le).mpr hG_int)
  rw [hFa, hFc, sub_zero, intervalIntegral.integral_of_le hac.le,
    integral_Ioc_eq_integral_Ioo] at hftc
  have hsplit : (∫ x in Set.Ioo a c, G x) =
      (∫ x in Set.Ioo a c, deriv b x * w x ^ 2) +
        2 * ∫ x in Set.Ioo a c, b x * (deriv u x - deriv v x) * w x := by
    dsimp only [G]
    rw [integral_add h1_int (h2_int.const_mul 2), integral_const_mul]
  linarith

/-- Mean-value secant factorization for the reaction function $\varphi(x, \cdot)$:
$\varphi(x, s_1) - \varphi(x, s_2) = \left(\int_0^1 \partial_u \varphi(x, (1 - \theta) s_1 +
\theta s_2)\,\mathrm{d}\theta\right) (s_1 - s_2)$. -/
theorem reaction_sub_eq_intervalIntegral_mul {a c : ℝ} {φ φ_u : ℝ → ℝ → ℝ}
    (hφu_cont : ContinuousOn (Function.uncurry φ_u) (Set.Icc a c ×ˢ Set.univ))
    (hφ_deriv : ∀ x ∈ Set.Icc a c, ∀ s : ℝ, HasDerivAt (φ x) (φ_u x s) s)
    {x : ℝ} (hx : x ∈ Set.Icc a c) (s₁ s₂ : ℝ) :
    φ x s₁ - φ x s₂ =
      (∫ θ in (0 : ℝ)..1, φ_u x ((1 - θ) * s₁ + θ * s₂)) * (s₁ - s₂) := by
  have hc : Continuous (φ_u x) :=
    continuousOn_univ.mp (hφu_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun _ _ ↦ ⟨hx, trivial⟩)
  have hftc := intervalIntegral.integral_unitInterval_deriv_eq_sub
    (𝕜 := ℝ) (E := ℝ) (f := φ x) (f' := φ_u x) (z₀ := s₁) (z₁ := s₂ - s₁)
    (hc.comp (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
    (fun _ _ ↦ hφ_deriv x hx _)
  rw [show s₁ + (s₂ - s₁) = s₂ by ring, smul_eq_mul] at hftc
  have hint : (∫ θ in (0 : ℝ)..1, φ_u x (s₁ + θ • (s₂ - s₁))) =
      ∫ θ in (0 : ℝ)..1, φ_u x ((1 - θ) * s₁ + θ * s₂) :=
    intervalIntegral.integral_congr fun θ _ ↦ by
      rw [show s₁ + θ • (s₂ - s₁) = (1 - θ) * s₁ + θ * s₂ by simp only [smul_eq_mul]; ring]
  rw [hint] at hftc
  linarith

/-- General compact-interval Weak Comparison Principle on $[a, c]$ ($a < c$, $p > 2$): if $b \in
C^1([a, c])$ and $\varphi, \partial_u \varphi \in C([a, c] \times \mathbb{R})$ satisfy
$\frac{1}{2} b'(x) + \partial_u \varphi(x, s) \ge 0$ on $(a, c) \times \mathbb{R}$, and weak
solutions $u, v$ for $f, g \in L^\infty(a, c)$ with $f \le g$ a.e. satisfy $u(a) \le v(a)$ and
$u(c) \le v(c)$, then $u(x) \le v(x)$ for every $x \in [a, c]$. -/
theorem weak_comparison_on_interval {a c p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f g u v : ℝ → ℝ}
    (hac : a < c) (hp : 2 < p)
    (hb : ContDiffOn ℝ 1 b (Set.Icc a c))
    (hφ : ContinuousOn (Function.uncurry φ) (Set.Icc a c ×ˢ Set.univ))
    (hφ_u : ∃ φ_u : ℝ → ℝ → ℝ,
      ContinuousOn (Function.uncurry φ_u) (Set.Icc a c ×ˢ Set.univ) ∧
      (∀ x ∈ Set.Icc a c, ∀ s : ℝ, HasDerivAt (φ x) (φ_u x s) s) ∧
      ∀ x ∈ Set.Ioo a c, ∀ s : ℝ, 0 ≤ (1 / 2 : ℝ) * deriv b x + φ_u x s)
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo a c)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo a c)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo a c)] g)
    (hu : IsWeakSolutionOn a c p b φ f u) (hv : IsWeakSolutionOn a c p b φ g v)
    (hleft : u a ≤ v a) (hright : u c ≤ v c) :
    ∀ x ∈ Set.Icc a c, u x ≤ v x := by
  obtain ⟨φ_u, hφu_cont, hφ_deriv, hmon⟩ := hφ_u
  have hp1 : 1 < p := by linarith
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a c)) := Real.isFiniteMeasure_restrict_Ioo a c
  have : IsFiniteMeasure (volume.restrict (openInterval a c : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo a c
  obtain ⟨_, _, hu_cont, U, hU_val, hweakU⟩ := isWeakSolutionOn_iff.mp hu
  obtain ⟨_, _, hv_cont, V, hV_val, hweakV⟩ := isWeakSolutionOn_iff.mp hv
  have hu_c1 : ContDiffOn ℝ 1 u (Set.Icc a c) := hu.contDiffOn hb.continuousOn hφ hf
  have hv_c1 : ContDiffOn ℝ 1 v (Set.Icc a c) := hv.contDiffOn hb.continuousOn hφ hg
  have hU_deriv : TauCeti.W1p.gradient U =ᵐ[volume.restrict (Set.Ioo a c)] deriv u := by
    filter_upwards [gradient_ae_eq_derivWithin_of_contDiffOn hac hu_c1 hU_val,
      ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    exact hx.trans (derivWithin_of_mem_nhds (Icc_mem_nhds hxIoo.1 hxIoo.2))
  have hV_deriv : TauCeti.W1p.gradient V =ᵐ[volume.restrict (Set.Ioo a c)] deriv v := by
    filter_upwards [gradient_ae_eq_derivWithin_of_contDiffOn hac hv_c1 hV_val,
      ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
    exact hx.trans (derivWithin_of_mem_nhds (Icc_mem_nhds hxIoo.1 hxIoo.2))
  set w : ℝ → ℝ := fun x ↦ max (u x - v x) 0
  set gw : ℝ → ℝ := fun x ↦ if 0 < u x - v x then deriv u x - deriv v x else 0
  have hw_cont : ContinuousOn w (Set.Icc a c) := (hu_cont.sub hv_cont).sup continuousOn_const
  have hwa : w a = 0 := max_eq_right (sub_nonpos.mpr hleft)
  have hwc : w c = 0 := max_eq_right (sub_nonpos.mpr hright)
  let W : TauCeti.W1p volume (openInterval a c) (sobolevExp p) :=
    TauCeti.W1p.posPart (sobolevExp_ne_top p) (U - V)
  have hW_val : TauCeti.W1p.value W =ᵐ[volume.restrict (Set.Ioo a c)] w := by
    dsimp only [W]
    rw [TauCeti.W1p.value_posPart]
    filter_upwards [Lp.coeFn_posPart (TauCeti.W1p.value (U - V)), TauCeti.W1p.value_sub_ae U V,
      hU_val, hV_val] with x hx1 hx2 hxu hxv
    dsimp only [w]
    rw [hx1, hx2, Pi.sub_apply, hxu, hxv]
  have hW_mem : W ∈ TauCeti.w1p0Submodule volume (openInterval a c) (sobolevExp p) :=
    mem_w1p0Submodule_of_continuousOn_zero_endpoints hac hw_cont hwa hwc hW_val
  let ηW : TauCeti.W1p0 volume (openInterval a c) (sobolevExp p) := ⟨W, hW_mem⟩
  have hW_grad : TauCeti.W1p.gradient W =ᵐ[volume.restrict (Set.Ioo a c)] gw := by
    have hsub_grad : ⇑(TauCeti.W1p.gradient (U - V)) =ᵐ[volume.restrict (Set.Ioo a c)]
        fun x ↦ deriv u x - deriv v x := by
      rw [TauCeti.W1p.gradient_sub]
      filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient U) (TauCeti.W1p.gradient V),
        hU_deriv, hV_deriv] with x hx hgu hgv
      rw [hx, Pi.sub_apply, hgu, hgv]
    filter_upwards [TauCeti.W1p.gradient_posPart_ae (sobolevExp_ne_top p) (U - V),
      TauCeti.W1p.value_sub_ae U V, hsub_grad, hU_val, hV_val] with x hg hv_sub hg_sub hxu hxv
    dsimp only [W, gw] at hg ⊢
    rw [hg, Set.indicator_apply]
    have hiff : x ∈ {y | 0 < TauCeti.W1p.value (U - V) y} ↔ 0 < u x - v x := by
      rw [Set.mem_ofPred_eq, hv_sub, Pi.sub_apply, hxu, hxv]
    by_cases hpos : 0 < u x - v x
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hpos) h,
        ite_eq_left_iff.mpr fun h ↦ absurd hpos h, hg_sub]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hpos,
        ite_eq_right_iff.mpr fun h ↦ absurd h hpos]
  have hgw_int : IntegrableOn gw (Set.Ioo a c) volume :=
    ((Lp.memLp (TauCeti.W1p.gradient W)).integrable (one_le_sobolevExp p)).congr hW_grad
  have hdu_cont := hu_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hac) le_rfl
  have hdv_cont := hv_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hac) le_rfl
  have mul_gw_int : ∀ {H : ℝ → ℝ}, ContinuousOn H (Set.Icc a c) →
      IntegrableOn (fun x ↦ H x * gw x) (Set.Ioo a c) volume := fun {H} hH ↦ by
    obtain ⟨MH, hMH⟩ := isCompact_Icc.exists_bound_of_continuousOn hH
    refine (hgw_int.norm.const_mul MH).mono'
      (((hH.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
        hgw_int.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hMH x (Set.Ioo_subset_Icc_self hx)) (norm_nonneg _)
  have mul_w_int : ∀ {H : ℝ → ℝ}, IntegrableOn H (Set.Ioo a c) volume →
      IntegrableOn (fun x ↦ H x * w x) (Set.Ioo a c) volume := fun {H} hH ↦ by
    obtain ⟨Mw, hMw⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
    refine (hH.norm.mul_const Mw).mono'
      (hH.aestronglyMeasurable.mul
        ((hw_cont.mono Set.Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hMw x (Set.Ioo_subset_Icc_self hx)) (norm_nonneg _)
  have hΦu_gw_int : IntegrableOn (fun x ↦ pLaplaceFlux p (deriv u x) * gw x)
      (Set.Ioo a c) volume :=
    (mul_gw_int ((continuous_pLaplaceFlux hp1).comp_continuousOn hdu_cont)).congr_fun
      (fun x hx ↦ by
        simp only [Function.comp_apply]
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]) measurableSet_Ioo
  have hΦv_gw_int : IntegrableOn (fun x ↦ pLaplaceFlux p (deriv v x) * gw x)
      (Set.Ioo a c) volume :=
    (mul_gw_int ((continuous_pLaplaceFlux hp1).comp_continuousOn hdv_cont)).congr_fun
      (fun x hx ↦ by
        simp only [Function.comp_apply]
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]) measurableSet_Ioo
  have hbu_w_int : IntegrableOn (fun x ↦ b x * deriv u x * w x) (Set.Ioo a c) volume :=
    (((hb.continuousOn.mul hdu_cont).mul hw_cont).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self).congr_fun
      (fun x hx ↦ by
        simp only [Pi.mul_apply]
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]) measurableSet_Ioo
  have hbv_w_int : IntegrableOn (fun x ↦ b x * deriv v x * w x) (Set.Ioo a c) volume :=
    (((hb.continuousOn.mul hdv_cont).mul hw_cont).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self).congr_fun
      (fun x hx ↦ by
        simp only [Pi.mul_apply]
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]) measurableSet_Ioo
  have hφu_w_int : IntegrableOn (fun x ↦ φ x (u x) * w x) (Set.Ioo a c) volume :=
    (((hφ.comp (continuousOn_id.prodMk hu_cont) fun _ hx ↦ ⟨hx, trivial⟩).mul
      hw_cont).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hφv_w_int : IntegrableOn (fun x ↦ φ x (v x) * w x) (Set.Ioo a c) volume :=
    (((hφ.comp (continuousOn_id.prodMk hv_cont) fun _ hx ↦ ⟨hx, trivial⟩).mul
      hw_cont).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hfw_int : IntegrableOn (fun x ↦ f x * w x) (Set.Ioo a c) volume :=
    mul_w_int (hf.integrable le_top)
  have hgw_src_int : IntegrableOn (fun x ↦ g x * w x) (Set.Ioo a c) volume :=
    mul_w_int (hg.integrable le_top)
  have heqU := hweakU ηW
  have heqV := hweakV ηW
  have hU1 : (∫ x in Set.Ioo a c, pLaplaceFlux p (TauCeti.W1p.gradient U x) *
        TauCeti.W1p.gradient ηW.1 x) =
      ∫ x in Set.Ioo a c, pLaplaceFlux p (deriv u x) * gw x :=
    integral_congr_ae (by
      filter_upwards [hU_deriv, hW_grad] with x h1 h2; dsimp only [ηW]; rw [h1, h2])
  have hV1 : (∫ x in Set.Ioo a c, pLaplaceFlux p (TauCeti.W1p.gradient V x) *
        TauCeti.W1p.gradient ηW.1 x) =
      ∫ x in Set.Ioo a c, pLaplaceFlux p (deriv v x) * gw x :=
    integral_congr_ae (by
      filter_upwards [hV_deriv, hW_grad] with x h1 h2; dsimp only [ηW]; rw [h1, h2])
  have hU2 : (∫ x in Set.Ioo a c, b x * TauCeti.W1p.gradient U x * TauCeti.W1p.value ηW.1 x) =
      ∫ x in Set.Ioo a c, b x * deriv u x * w x :=
    integral_congr_ae (by
      filter_upwards [hU_deriv, hW_val] with x h1 h2; dsimp only [ηW]; rw [h1, h2])
  have hV2 : (∫ x in Set.Ioo a c, b x * TauCeti.W1p.gradient V x * TauCeti.W1p.value ηW.1 x) =
      ∫ x in Set.Ioo a c, b x * deriv v x * w x :=
    integral_congr_ae (by
      filter_upwards [hV_deriv, hW_val] with x h1 h2; dsimp only [ηW]; rw [h1, h2])
  have val_rw : ∀ H : ℝ → ℝ,
      (∫ x in Set.Ioo a c, H x * TauCeti.W1p.value ηW.1 x) = ∫ x in Set.Ioo a c, H x * w x :=
    fun H ↦ integral_congr_ae (hW_val.mono fun x hx ↦ by dsimp only [ηW]; rw [hx])
  rw [hU1, hU2, val_rw (fun x ↦ φ x (u x)), val_rw f] at heqU
  rw [hV1, hV2, val_rw (fun x ↦ φ x (v x)), val_rw g] at heqV
  have hdiff_id :
      (∫ x in Set.Ioo a c, (pLaplaceFlux p (deriv u x) - pLaplaceFlux p (deriv v x)) * gw x) -
        (∫ x in Set.Ioo a c, b x * (deriv u x - deriv v x) * w x) +
        (∫ x in Set.Ioo a c, (φ x (u x) - φ x (v x)) * w x) =
      ∫ x in Set.Ioo a c, (f x - g x) * w x := by
    have hI1 : (∫ x in Set.Ioo a c,
          (pLaplaceFlux p (deriv u x) - pLaplaceFlux p (deriv v x)) * gw x) =
        (∫ x in Set.Ioo a c, pLaplaceFlux p (deriv u x) * gw x) -
          ∫ x in Set.Ioo a c, pLaplaceFlux p (deriv v x) * gw x := by
      rw [← integral_sub hΦu_gw_int hΦv_gw_int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
    have hI2 : (∫ x in Set.Ioo a c, b x * (deriv u x - deriv v x) * w x) =
        (∫ x in Set.Ioo a c, b x * deriv u x * w x) -
          ∫ x in Set.Ioo a c, b x * deriv v x * w x := by
      rw [← integral_sub hbu_w_int hbv_w_int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
    have hI3 : (∫ x in Set.Ioo a c, (φ x (u x) - φ x (v x)) * w x) =
        (∫ x in Set.Ioo a c, φ x (u x) * w x) -
          ∫ x in Set.Ioo a c, φ x (v x) * w x := by
      rw [← integral_sub hφu_w_int hφv_w_int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
    have hI4 : (∫ x in Set.Ioo a c, (f x - g x) * w x) =
        (∫ x in Set.Ioo a c, f x * w x) - ∫ x in Set.Ioo a c, g x * w x := by
      rw [← integral_sub hfw_int hgw_src_int]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
    linarith
  have hrhs_nonpos : (∫ x in Set.Ioo a c, (f x - g x) * w x) ≤ 0 :=
    integral_nonpos_of_ae (hfg.mono fun x hx ↦
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (le_max_right _ _))
  have hsec_flux :
      (∫ x in Set.Ioo a c, (pLaplaceFlux p (deriv u x) - pLaplaceFlux p (deriv v x)) * gw x) =
        ∫ x in Set.Ioo a c, secantDiffusion p (deriv u x) (deriv v x) * gw x ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only [gw]
      rw [pLaplaceFlux_sub_eq_secantDiffusion hp]
      by_cases hpos : 0 < u x - v x <;> simp [hpos, sq, mul_assoc])
  have hibp := convection_posPart_ibp hac hb hu_c1 hv_c1 hleft hright
  have hsec_reac :
      (∫ x in Set.Ioo a c, (φ x (u x) - φ x (v x)) * w x) =
        ∫ x in Set.Ioo a c,
          (∫ θ in (0 : ℝ)..1, φ_u x ((1 - θ) * u x + θ * v x)) * w x ^ 2 :=
    integral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun x hx ↦ by
      dsimp only [w]
      rw [reaction_sub_eq_intervalIntegral_mul hφu_cont hφ_deriv (Set.Ioo_subset_Icc_self hx)]
      rcases le_or_gt 0 (u x - v x) with h0 | h0
      · rw [max_eq_left h0, sq, mul_assoc]
      · rw [max_eq_right h0.le, mul_zero, zero_pow two_ne_zero, mul_zero])
  have hdb_w2_int : IntegrableOn (fun x ↦ deriv b x * w x ^ 2) (Set.Ioo a c) volume :=
    (((hb.continuousOn_derivWithin (uniqueDiffOn_Icc hac) le_rfl).mul
      (hw_cont.pow 2)).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).congr_fun
      (fun x hx ↦ by
        simp only [Pi.mul_apply, Pi.pow_apply]
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2)]) measurableSet_Ioo
  have hreac_w2_int : IntegrableOn
      (fun x ↦ (∫ θ in (0 : ℝ)..1, φ_u x ((1 - θ) * u x + θ * v x)) * w x ^ 2)
      (Set.Ioo a c) volume :=
    (hφu_w_int.sub hφv_w_int).congr_fun
      (fun x hx ↦ by
        dsimp only [Pi.sub_apply, w]
        rw [← sub_mul,
          reaction_sub_eq_intervalIntegral_mul hφu_cont hφ_deriv (Set.Ioo_subset_Icc_self hx)]
        rcases le_or_gt 0 (u x - v x) with h0 | h0
        · rw [max_eq_left h0, sq, mul_assoc]
        · rw [max_eq_right h0.le, mul_zero, zero_pow two_ne_zero, mul_zero]) measurableSet_Ioo
  have hlower_nonneg :
      0 ≤ -(∫ x in Set.Ioo a c, b x * (deriv u x - deriv v x) * w x) +
        ∫ x in Set.Ioo a c, (φ x (u x) - φ x (v x)) * w x := by
    rw [hibp, hsec_reac, show -(-(1 / 2 : ℝ) * ∫ x in Set.Ioo a c, deriv b x * w x ^ 2) =
      ∫ x in Set.Ioo a c, (1 / 2 : ℝ) * (deriv b x * w x ^ 2) by rw [integral_const_mul]; ring,
      ← integral_add (hdb_w2_int.const_mul (1 / 2 : ℝ)) hreac_w2_int]
    refine setIntegral_nonneg measurableSet_Ioo fun x hx ↦ ?_
    rw [show (1 / 2 : ℝ) * (deriv b x * w x ^ 2) +
        (∫ θ in (0 : ℝ)..1, φ_u x ((1 - θ) * u x + θ * v x)) * w x ^ 2 =
      ((1 / 2 : ℝ) * deriv b x + ∫ θ in (0 : ℝ)..1, φ_u x ((1 - θ) * u x + θ * v x)) *
        w x ^ 2 by ring]
    refine mul_nonneg ?_ (sq_nonneg _)
    have hc_φu : Continuous fun θ : ℝ ↦ φ_u x ((1 - θ) * u x + θ * v x) :=
      (continuousOn_univ.mp (hφu_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun _ _ ↦ ⟨Set.Ioo_subset_Icc_self hx, trivial⟩)).comp
        (((continuous_const.sub continuous_id).mul continuous_const).add
          (continuous_id.mul continuous_const))
    have hconst_int : (1 / 2 : ℝ) * deriv b x = ∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ) * deriv b x := by
      rw [intervalIntegral.integral_const, sub_zero, one_smul]
    rw [hconst_int, ← intervalIntegral.integral_add intervalIntegrable_const
      (hc_φu.intervalIntegrable 0 1)]
    exact intervalIntegral.integral_nonneg zero_le_one fun θ _ ↦ hmon x hx _
  have hdiff_nonpos :
      (∫ x in Set.Ioo a c, secantDiffusion p (deriv u x) (deriv v x) * gw x ^ 2) ≤ 0 := by
    rw [hsec_flux] at hdiff_id
    linarith
  have hsec_int : IntegrableOn
      (fun x ↦ secantDiffusion p (deriv u x) (deriv v x) * gw x ^ 2) (Set.Ioo a c) volume :=
    (hΦu_gw_int.sub hΦv_gw_int).congr_fun (fun x _ ↦ by
      dsimp only [Pi.sub_apply, gw]
      rw [← sub_mul, pLaplaceFlux_sub_eq_secantDiffusion hp]
      by_cases hpos : 0 < u x - v x <;> simp [hpos, sq, mul_assoc]) measurableSet_Ioo
  have hsec_zero :
      (∫ x in Set.Ioo a c, secantDiffusion p (deriv u x) (deriv v x) * gw x ^ 2) = 0 :=
    le_antisymm hdiff_nonpos (setIntegral_nonneg measurableSet_Ioo fun x _ ↦
      mul_nonneg (secantDiffusion_nonneg hp _ _) (sq_nonneg _))
  have hae_sec_zero :
      (fun x ↦ secantDiffusion p (deriv u x) (deriv v x) * gw x ^ 2) =ᵐ[volume.restrict
        (Set.Ioo a c)] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae
      (Filter.Eventually.of_forall fun x ↦
        mul_nonneg (secantDiffusion_nonneg hp _ _) (sq_nonneg _)) hsec_int).mp hsec_zero
  have hW_grad_zero : TauCeti.W1p.gradient W =ᵐ[volume.restrict (Set.Ioo a c)] (fun _ ↦ 0) := by
    filter_upwards [hW_grad, hae_sec_zero] with x hxg h0
    rw [hxg]
    by_contra hne
    have hduv : deriv u x ≠ 0 ∨ deriv v x ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hne
      dsimp only [gw]
      rw [hboth.1, hboth.2, sub_self, ite_self]
    have hpos_D := secantDiffusion_pos_of_ne_zero hp hduv
    have hpos_prod : 0 < secantDiffusion p (deriv u x) (deriv v x) * gw x ^ 2 :=
      mul_pos hpos_D (sq_pos_of_ne_zero hne)
    exact hpos_prod.ne' h0
  have hw_weak : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a c, isOpen_Ioo⟩
      (TauCeti.W1p.value W) (fun _ ↦ 0) 1 :=
    (by simpa [openInterval_def] using (TauCeti.W1p.hasWeakFDerivOn W).hasWeakLineDerivOn 1 :
      TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a c, isOpen_Ioo⟩
        (TauCeti.W1p.value W) (TauCeti.W1p.gradient W) 1).congr_ae_deriv hW_grad_zero
  intro x hx
  have hwx := hw_weak.integral_eq_sub integrableOn_zero hw_cont hW_val
    (Set.left_mem_Icc.mpr hac.le) hx
  rw [intervalIntegral.integral_zero, hwa, sub_zero] at hwx
  exact sub_nonpos.mp ((le_max_left (u x - v x) 0).trans_eq hwx.symm)

/-- Weak Comparison Principle on $[-1, 1]$ under Hypothesis **(M)** ($p > 2$): if $f, g \in
L^\infty(-1, 1)$ satisfy $f \le g$ a.e. in $(-1, 1)$ and weak solutions $u, v$ satisfy
$u(-1) \le v(-1)$ and $u(1) \le v(1)$, then $u(x) \le v(x)$ for every $x \in [-1, 1]$. -/
theorem prop_weak_comparison {p : ℝ} {b : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b φ)
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsWeakSolution p b φ f u) (hv : IsWeakSolution p b φ g v)
    (hleft : u (-1) ≤ v (-1)) (hright : u 1 ≤ v 1) :
    ∀ x ∈ Set.Icc (-1) 1, u x ≤ v x := by
  obtain ⟨hb, hφ, hφ_u⟩ := hypothesisM_iff.mp hM
  exact weak_comparison_on_interval (by norm_num) hp hb hφ hφ_u hf hg hfg
    (isWeakSolution_iff.mp hu) (isWeakSolution_iff.mp hv) hleft hright

/-! ### Source-shift reduction when $\varphi(x, s) = \varphi_0(x)$ is independent of $s$ -/

private lemma integrableOn_mul_value_of_integrableOn {a c p : ℝ} {K : ℝ → ℝ}
    (hK : IntegrableOn K (Set.Ioo a c) volume)
    (η : TauCeti.W1p volume (openInterval a c) (sobolevExp p)) :
    IntegrableOn (fun x ↦ K x * TauCeti.W1p.value η x) (Set.Ioo a c) volume := by
  have : IsFiniteMeasure (volume.restrict (openInterval a c : Set ℝ)) :=
    Real.isFiniteMeasure_restrict_Ioo a c
  have hw : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo a c, isOpen_Ioo⟩
      (TauCeti.W1p.value η) (TauCeti.W1p.gradient η) 1 := by
    simpa [openInterval_def] using (TauCeti.W1p.hasWeakFDerivOn η).hasWeakLineDerivOn 1
  obtain ⟨v, hv, hae⟩ := hw.exists_continuousOn_ae_eq
    ((Lp.memLp (TauCeti.W1p.gradient η)).integrable (one_le_sobolevExp p))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  refine (hK.norm.mul_const M).mono'
    (hK.aestronglyMeasurable.mul (Lp.memLp (TauCeti.W1p.value η)).aestronglyMeasurable) ?_
  filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  rw [norm_mul, hx]
  exact mul_le_mul_of_nonneg_left (hM x (Set.Ioo_subset_Icc_self hxIoo)) (norm_nonneg _)

/-- On any interval $(a, c)$ with $f \in L^1(a, c)$ and $\varphi_0 \in C([a, c])$, solving with a
state-independent reaction $(x, s) \mapsto \varphi_0(x)$ and source $f$ is equivalent to solving
with zero reaction and shifted source $f - \varphi_0$. -/
theorem isWeakSolutionOn_sub_source_iff_of_integrableOn {a c p : ℝ} {b φ₀ f u : ℝ → ℝ}
    (hφ₀ : ContinuousOn φ₀ (Set.Icc a c)) (hf : IntegrableOn f (Set.Ioo a c) volume) :
    IsWeakSolutionOn a c p b (fun x _ ↦ φ₀ x) f u ↔
      IsWeakSolutionOn a c p b (fun _ _ ↦ 0) (fun x ↦ f x - φ₀ x) u := by
  rw [isWeakSolutionOn_iff, isWeakSolutionOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    exists_congr fun U ↦ and_congr_right fun _ ↦ forall_congr' fun η ↦ ?_
  have hφ₀_int : IntegrableOn φ₀ (Set.Ioo a c) volume :=
    hφ₀.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hfη := integrableOn_mul_value_of_integrableOn hf η.1
  have hφη := integrableOn_mul_value_of_integrableOn hφ₀_int η.1
  have hsub : (∫ x in Set.Ioo a c, (f x - φ₀ x) * TauCeti.W1p.value η.1 x) =
      (∫ x in Set.Ioo a c, f x * TauCeti.W1p.value η.1 x) -
        ∫ x in Set.Ioo a c, φ₀ x * TauCeti.W1p.value η.1 x := by
    rw [← integral_sub hfη hφη]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by dsimp only; ring)
  have hzero : (∫ x in Set.Ioo a c, (0 : ℝ) * TauCeti.W1p.value η.1 x) = 0 := by simp
  rw [hsub, hzero, add_zero]
  constructor <;> intro h <;> linarith

/-- On any interval $(a, c)$ with $f \in L^\infty(a, c)$ and $\varphi_0 \in C([a, c])$, solving
with a state-independent reaction $(x, s) \mapsto \varphi_0(x)$ and source $f$ is equivalent to
solving with zero reaction and shifted source $f - \varphi_0$. -/
theorem isWeakSolutionOn_sub_source_iff {a c p : ℝ} {b φ₀ f u : ℝ → ℝ}
    (hφ₀ : ContinuousOn φ₀ (Set.Icc a c))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo a c))) :
    IsWeakSolutionOn a c p b (fun x _ ↦ φ₀ x) f u ↔
      IsWeakSolutionOn a c p b (fun _ _ ↦ 0) (fun x ↦ f x - φ₀ x) u := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo a c)) := Real.isFiniteMeasure_restrict_Ioo a c
  exact isWeakSolutionOn_sub_source_iff_of_integrableOn hφ₀ (hf.integrable le_top)

/-- On $(-1, 1)$ with $f \in L^\infty(-1, 1)$ and $\varphi_0 \in C([-1, 1])$, solving
`IsWeakSolution` with $(x, s) \mapsto \varphi_0(x)$ and source $f$ is equivalent to solving with
zero reaction and shifted source $f - \varphi_0$. -/
theorem isWeakSolution_sub_source_iff {p : ℝ} {b φ₀ f u : ℝ → ℝ}
    (hφ₀ : ContinuousOn φ₀ (Set.Icc (-1) 1))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1))) :
    IsWeakSolution p b (fun x _ ↦ φ₀ x) f u ↔
      IsWeakSolution p b (fun _ _ ↦ 0) (fun x ↦ f x - φ₀ x) u := by
  rw [isWeakSolution_iff, isWeakSolution_iff]
  exact isWeakSolutionOn_sub_source_iff hφ₀ hf

/-! ### Interior Strong Comparison Principle when $\varphi \equiv 0$ -/

/-- Uniform positive-gap comparison on compact interior subintervals $[a_{-1}, a_1] \subset
(-1, 1)$ when $\varphi \equiv 0$: if $u(a_{-1}) < v(a_{-1})$ and $u(a_1) < v(a_1)$, then for
$\eta = \min(v(a_{-1}) - u(a_{-1}), v(a_1) - u(a_1)) > 0$ we have $u(x) + \eta \le v(x)$ and
$u(x) < v(x)$ for every $x \in [a_{-1}, a_1]$. -/
theorem cor_interior_strong_comparison_shift {p : ℝ} {b f g u v : ℝ → ℝ} {a_neg a_pos : ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolution p b (fun _ _ ↦ 0) g v)
    (ha_neg : -1 < a_neg) (ha_lt : a_neg < a_pos) (ha_pos : a_pos < 1)
    (hu_neg : u a_neg < v a_neg) (hu_pos : u a_pos < v a_pos) :
    let η := min (v a_neg - u a_neg) (v a_pos - u a_pos)
    0 < η ∧ ∀ x ∈ Set.Icc a_neg a_pos, u x + η ≤ v x ∧ u x < v x := by
  dsimp only
  set η := min (v a_neg - u a_neg) (v a_pos - u a_pos)
  have hη_pos : 0 < η := lt_min (sub_pos.mpr hu_neg) (sub_pos.mpr hu_pos)
  obtain ⟨hb_c1, hb_mon⟩ := hypothesisM_zero_iff.mp hM
  have hIoo_sub : Set.Ioo a_neg a_pos ⊆ Set.Ioo (-1) 1 := Set.Ioo_subset_Ioo ha_neg.le ha_pos.le
  have hIcc_sub : Set.Icc a_neg a_pos ⊆ Set.Icc (-1) 1 := Set.Icc_subset_Icc ha_neg.le ha_pos.le
  have hu_shift : IsWeakSolutionOn a_neg a_pos p b (fun _ _ ↦ 0) f (fun x ↦ u x + η) :=
    ((isWeakSolution_iff.mp hu).mono_Icc ha_neg.le ha_lt ha_pos.le).add_const_zero_reaction η
  have hv_sub : IsWeakSolutionOn a_neg a_pos p b (fun _ _ ↦ 0) g v :=
    (isWeakSolution_iff.mp hv).mono_Icc ha_neg.le ha_lt ha_pos.le
  have hcmp := weak_comparison_on_interval ha_lt hp (hb_c1.mono hIcc_sub) continuousOn_const
    ⟨fun _ _ ↦ 0, continuousOn_const, fun _ _ s ↦ hasDerivAt_const s 0,
      fun x hx _ ↦ by linarith [hb_mon x (hIoo_sub hx)]⟩
    (hf.mono_measure (Measure.restrict_mono hIoo_sub le_rfl))
    (hg.mono_measure (Measure.restrict_mono hIoo_sub le_rfl))
    (ae_restrict_of_ae_restrict_of_subset hIoo_sub hfg)
    hu_shift hv_sub
    (by linarith [min_le_left (v a_neg - u a_neg) (v a_pos - u a_pos)])
    (by linarith [min_le_right (v a_neg - u a_neg) (v a_pos - u a_pos)])
  exact ⟨hη_pos, fun x hx ↦ ⟨hcmp x hx, by linarith [hcmp x hx]⟩⟩

/-- Interior Strong Comparison Principle, first alternative ($P_1 \ne \emptyset$) when
$\varphi \equiv 0$: there exist $-1 < a_{-1} < a_1 < 1$ with $u(a_{-1}) < v(a_{-1})$ and
$u(a_1) < v(a_1)$; for every such pair, $u + \eta \le v$ on $[a_{-1}, a_1]$ with
$\eta = \min(v(a_{-1}) - u(a_{-1}), v(a_1) - u(a_1)) > 0$; and $P_1 = \{x \in (-1, 1) \mid
u(x) < v(x)\}$ is a nonempty open subinterval $(c, d) \subseteq (-1, 1)$. -/
theorem cor_interior_strong_comparison_a {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolution p b (fun _ _ ↦ 0) g v)
    (hP1 : (strictComparisonSet u v).Nonempty) :
    (∃ a_neg a_pos : ℝ, -1 < a_neg ∧ a_neg < a_pos ∧ a_pos < 1 ∧
      u a_neg < v a_neg ∧ u a_pos < v a_pos) ∧
    (∀ a_neg a_pos : ℝ, -1 < a_neg → a_neg < a_pos → a_pos < 1 →
      u a_neg < v a_neg → u a_pos < v a_pos →
      let η := min (v a_neg - u a_neg) (v a_pos - u a_pos)
      0 < η ∧ ∀ x ∈ Set.Icc a_neg a_pos, u x + η ≤ v x) ∧
    IsOpen (strictComparisonSet u v) ∧
    Set.OrdConnected (strictComparisonSet u v) ∧
    ∃ c d : ℝ, -1 ≤ c ∧ c < d ∧ d ≤ 1 ∧ strictComparisonSet u v = Set.Ioo c d := by
  obtain ⟨_, _, hu_cont, _⟩ := isWeakSolutionOn_iff.mp (isWeakSolution_iff.mp hu)
  obtain ⟨_, _, hv_cont, _⟩ := isWeakSolutionOn_iff.mp (isWeakSolution_iff.mp hv)
  have hopen : IsOpen (strictComparisonSet u v) := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    rw [mem_strictComparisonSet_iff] at hx
    have hnhds : Set.Icc (-1) 1 ∈ 𝓝 x := Icc_mem_nhds hx.1.1 hx.1.2
    have hlt_nhds : {y : ℝ | u y < v y} ∈ 𝓝 x :=
      Filter.Tendsto.eventually_lt (hu_cont.continuousAt hnhds)
        (hv_cont.continuousAt hnhds) hx.2
    filter_upwards [Ioo_mem_nhds hx.1.1 hx.1.2, hlt_nhds] with y hy1 hy2
    exact mem_strictComparisonSet_iff.mpr ⟨hy1, hy2⟩
  have hex_pair : ∃ a_neg a_pos : ℝ, -1 < a_neg ∧ a_neg < a_pos ∧ a_pos < 1 ∧
      u a_neg < v a_neg ∧ u a_pos < v a_pos := by
    obtain ⟨x₀, hx₀⟩ := id hP1
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
    have hm : x₀ - r / 2 ∈ strictComparisonSet u v := hr_sub (by
      rw [Metric.mem_ball, Real.dist_eq, show x₀ - r / 2 - x₀ = -(r / 2) by ring, abs_neg,
        abs_of_pos (half_pos hr_pos)]
      linarith)
    have hp' : x₀ + r / 2 ∈ strictComparisonSet u v := hr_sub (by
      rw [Metric.mem_ball, Real.dist_eq, show x₀ + r / 2 - x₀ = r / 2 by ring,
        abs_of_pos (half_pos hr_pos)]
      linarith)
    rw [mem_strictComparisonSet_iff] at hm hp'
    exact ⟨x₀ - r / 2, x₀ + r / 2, hm.1.1, by linarith, hp'.1.2, hm.2, hp'.2⟩
  have hshift : ∀ a_neg a_pos : ℝ, -1 < a_neg → a_neg < a_pos → a_pos < 1 →
      u a_neg < v a_neg → u a_pos < v a_pos →
      let η := min (v a_neg - u a_neg) (v a_pos - u a_pos)
      0 < η ∧ ∀ x ∈ Set.Icc a_neg a_pos, u x + η ≤ v x := by
    intro a_neg a_pos ha_neg ha_lt ha_pos hu_neg hu_pos
    have hs := cor_interior_strong_comparison_shift hp hM hf hg hfg hu hv
      ha_neg ha_lt ha_pos hu_neg hu_pos
    exact ⟨hs.1, fun x hx ↦ (hs.2 x hx).1⟩
  have hord : Set.OrdConnected (strictComparisonSet u v) := by
    refine ⟨fun a_neg ha_neg a_pos ha_pos x hx ↦ ?_⟩
    rcases hx.1.eq_or_lt with rfl | hlt_ax
    · exact ha_neg
    · have ha_lt : a_neg < a_pos := hlt_ax.trans_le hx.2
      rw [mem_strictComparisonSet_iff] at ha_neg ha_pos ⊢
      have hs := cor_interior_strong_comparison_shift hp hM hf hg hfg hu hv
        ha_neg.1.1 ha_lt ha_pos.1.2 ha_neg.2 ha_pos.2
      exact ⟨⟨ha_neg.1.1.trans hlt_ax, hx.2.trans_lt ha_pos.1.2⟩, (hs.2 x hx).2⟩
  set c := sInf (strictComparisonSet u v)
  set d := sSup (strictComparisonSet u v)
  have hbdd_below : BddBelow (strictComparisonSet u v) :=
    ⟨-1, fun _ hy ↦ (mem_strictComparisonSet_iff.mp hy).1.1.le⟩
  have hbdd_above : BddAbove (strictComparisonSet u v) :=
    ⟨1, fun _ hy ↦ (mem_strictComparisonSet_iff.mp hy).1.2.le⟩
  have hc_ge : -1 ≤ c := le_csInf hP1 fun _ hy ↦ (mem_strictComparisonSet_iff.mp hy).1.1.le
  have hd_le : d ≤ 1 := csSup_le hP1 fun _ hy ↦ (mem_strictComparisonSet_iff.mp hy).1.2.le
  have hsub_Ioo : strictComparisonSet u v ⊆ Set.Ioo c d := fun x hx ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x hx
    have hm : x - r / 2 ∈ strictComparisonSet u v := hr_sub (by
      rw [Metric.mem_ball, Real.dist_eq, show x - r / 2 - x = -(r / 2) by ring, abs_neg,
        abs_of_pos (half_pos hr_pos)]
      linarith)
    have hp' : x + r / 2 ∈ strictComparisonSet u v := hr_sub (by
      rw [Metric.mem_ball, Real.dist_eq, show x + r / 2 - x = r / 2 by ring,
        abs_of_pos (half_pos hr_pos)]
      linarith)
    exact ⟨(csInf_le hbdd_below hm).trans_lt (by linarith),
      (by linarith : x < x + r / 2).trans_le (le_csSup hbdd_above hp')⟩
  obtain ⟨x₀, hx₀⟩ := id hP1
  have hcd_lt : c < d := (hsub_Ioo hx₀).1.trans (hsub_Ioo hx₀).2
  have hEq : strictComparisonSet u v = Set.Ioo c d := by
    refine Subset.antisymm hsub_Ioo fun x ⟨hcx, hxd⟩ ↦ ?_
    obtain ⟨y₁, hy₁, hy₁x⟩ := exists_lt_of_csInf_lt hP1 hcx
    obtain ⟨y₂, hy₂, hxy₂⟩ := exists_lt_of_lt_csSup hP1 hxd
    exact hord.out hy₁ hy₂ ⟨hy₁x.le, hxy₂.le⟩
  exact ⟨hex_pair, hshift, hopen, hord, c, d, hc_ge, hcd_lt, hd_le, hEq⟩

/-- Interior Strong Comparison Principle, second alternative ($P_1 = \emptyset$) when
$\varphi \equiv 0$: under the assumptions of the Weak Comparison Principle on $[-1, 1]$, the
strict comparison set $P_1 = \{x \in (-1, 1) \mid u(x) < v(x)\}$ is empty if and only if
$u(-1) = v(-1)$, $u(1) = v(1)$, and $f = g$ almost everywhere in $(-1, 1)$. -/
theorem cor_interior_strong_comparison_b {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolution p b (fun _ _ ↦ 0) g v)
    (hleft : u (-1) ≤ v (-1)) (hright : u 1 ≤ v 1) :
    strictComparisonSet u v = ∅ ↔
      u (-1) = v (-1) ∧ u 1 = v 1 ∧ f =ᵐ[volume.restrict (Set.Ioo (-1) 1)] g := by
  have hle : ∀ x ∈ Set.Icc (-1) 1, u x ≤ v x :=
    prop_weak_comparison hp hM hf hg hfg hu hv hleft hright
  refine ⟨fun hempty ↦ ?_, fun ⟨hm1, hp1, hfg_eq⟩ ↦ ?_⟩
  · have heq_Ioo : Set.EqOn u v (Set.Ioo (-1) 1) := fun x hx ↦ by
      rcases (hle x (Set.Ioo_subset_Icc_self hx)).eq_or_lt with heq | hlt
      · exact heq
      · exact False.elim (Set.eq_empty_iff_forall_notMem.mp hempty x
          (mem_strictComparisonSet_iff.mpr ⟨hx, hlt⟩))
    obtain ⟨_, _, hu_cont, _⟩ := isWeakSolutionOn_iff.mp (isWeakSolution_iff.mp hu)
    obtain ⟨_, _, hv_cont, _⟩ := isWeakSolutionOn_iff.mp (isWeakSolution_iff.mp hv)
    have heq_Icc : Set.EqOn u v (Set.Icc (-1) 1) :=
      heq_Ioo.of_subset_closure hu_cont hv_cont Set.Ioo_subset_Icc_self
        (by rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)])
    exact ⟨heq_Icc (Set.left_mem_Icc.mpr (by norm_num)),
      heq_Icc (Set.right_mem_Icc.mpr (by norm_num)),
      (isWeakSolution_iff.mp hu).source_ae_eq_of_eqOn (isWeakSolution_iff.mp hv) hf hg heq_Ioo⟩
  · have hge : ∀ x ∈ Set.Icc (-1) 1, v x ≤ u x :=
      prop_weak_comparison hp hM hg hf hfg_eq.symm.le hv hu hm1.symm.le hp1.symm.le
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
    rw [mem_strictComparisonSet_iff] at hx
    exact (hx.2.trans_le (hge x (Set.Ioo_subset_Icc_self hx.1))).false

/-- Full mutually exclusive dichotomy of the Interior Strong Comparison Principle on $(-1, 1)$
when $\varphi \equiv 0$, combining both alternatives for $P_1 = \{x \in (-1, 1) \mid
u(x) < v(x)\}$. -/
theorem cor_interior_strong_comparison_dichotomy {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolution p b (fun _ _ ↦ 0) g v)
    (hleft : u (-1) ≤ v (-1)) (hright : u 1 ≤ v 1) :
    (((strictComparisonSet u v).Nonempty ∧
        (∃ a_neg a_pos : ℝ, -1 < a_neg ∧ a_neg < a_pos ∧ a_pos < 1 ∧
          u a_neg < v a_neg ∧ u a_pos < v a_pos) ∧
        (∀ a_neg a_pos : ℝ, -1 < a_neg → a_neg < a_pos → a_pos < 1 →
          u a_neg < v a_neg → u a_pos < v a_pos →
          let η := min (v a_neg - u a_neg) (v a_pos - u a_pos)
          0 < η ∧ ∀ x ∈ Set.Icc a_neg a_pos, u x + η ≤ v x) ∧
        IsOpen (strictComparisonSet u v) ∧
        Set.OrdConnected (strictComparisonSet u v) ∧
        ∃ c d : ℝ, -1 ≤ c ∧ c < d ∧ d ≤ 1 ∧ strictComparisonSet u v = Set.Ioo c d) ∧
      ¬ (u (-1) = v (-1) ∧ u 1 = v 1 ∧ f =ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)) ∨
    (strictComparisonSet u v = ∅ ∧
      u (-1) = v (-1) ∧ u 1 = v 1 ∧ f =ᵐ[volume.restrict (Set.Ioo (-1) 1)] g) := by
  have hb_iff := cor_interior_strong_comparison_b hp hM hf hg hfg hu hv hleft hright
  rcases Set.eq_empty_or_nonempty (strictComparisonSet u v) with hempty | hne
  · exact Or.inr ⟨hempty, hb_iff.mp hempty⟩
  · exact Or.inl ⟨⟨hne, cor_interior_strong_comparison_a hp hM hf hg hfg hu hv hne⟩,
      fun heq ↦ hne.ne_empty (hb_iff.mpr heq)⟩

end Papers.arxiv_2202_00106
