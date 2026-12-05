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

public import Papers.arxiv_2202_00106.WeakComparison

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Interior Meeting Points, Regular Linear Hopf Lemmas, and Interval Strong Comparison

This module establishes the one-dimensional regular linear divergence-form Hopf boundary point
lemmas via an integrating factor, interior tangency on the coincidence set $P_0$, vanishing of
first derivatives at one-sided boundary points $x_0 \in P_0 \cap \overline{P}_1$, pointwise flux
derivative comparison and source equality at meeting points when $f, g$ are continuous at $x_0$,
the two-sided strict comparison remark, and the refined interval characterization of the Strong
Comparison Principle for $\varphi \equiv 0$, all under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2202.00106».secantDiffusion_derivWithin_pos_of_ne_zero`,
  `Papers.«arxiv-2202.00106».linear_hopf_right_endpoint`,
  `Papers.«arxiv-2202.00106».linear_hopf_left_endpoint`:
  one-dimensional regular linear divergence-form Hopf boundary point lemmas at right and left
  endpoints of $[c, d]$ whenever $D(u', v')(x) > 0$ on $[c, d]$.
* `Papers.«arxiv-2202.00106».deriv_eq_of_mem_coincidenceSet`:
  equality of first derivatives $u'(x_0) = v'(x_0)$ at every interior coincidence point
  $x_0 \in P_0$ when $u \le v$ on $[-1, 1]$.
* `Papers.«arxiv-2202.00106».lem_weak_comp_at_meeting_point`,
  `Papers.«arxiv-2202.00106».lem_weak_comp_at_meeting_point_dirichlet`:
  vanishing of derivatives $u'(x_0) = v'(x_0) = 0$ at any interior meeting point
  $x_0 \in P_0 \cap \overline{P}_1$ abutting an open strict-comparison interval on at least one
  side.
* `Papers.«arxiv-2202.00106».cor_wcp_flux_deriv_le_at_meeting_point`,
  `Papers.«arxiv-2202.00106».cor_vanishing_drift_flux_deriv_eq_at_meeting_point`:
  pointwise flux derivatives $(|u'|^{p-2} u')'(x_0) = -f(x_0) \ge -g(x_0) =
  (|v'|^{p-2} v')'(x_0)$ and equality $f(x_0) = g(x_0)$ at a meeting point $x_0$ where $f, g$ are
  continuous.
* `Papers.«arxiv-2202.00106».rem_two_sided_strict_comparison`:
  strict inequality $u(x_0) < v(x_0)$ and $x_0 \notin P_0$ whenever $P_1$ contains punctured
  intervals $(x_0 - \delta, x_0) \cup (x_0, x_0 + \delta)$ on both sides of $x_0$.
* `Papers.«arxiv-2202.00106».prop_interval_scp_empty`,
  `Papers.«arxiv-2202.00106».prop_interval_scp_empty_of_continuousOn`,
  `Papers.«arxiv-2202.00106».prop_interval_scp_nonempty`,
  `Papers.«arxiv-2202.00106».prop_interval_scp_nonempty_of_continuousOn`,
  `Papers.«arxiv-2202.00106».prop_interval_scp`:
  refined open-interval characterization of $P_1$ for $\varphi \equiv 0$, endpoint source and
  zero-derivative laws, and the three-possibility dichotomy.

## Source correspondence

* Linearized equation `\eqref{e:thm:lineariz}` and secant diffusion positivity
  `\eqref{e:D(u',v')}` in `arXiv:2202.00106v1` (§3.1, lines 1838–1885).
* Lemma `\label{lem-Weak_Comp:x_0}` and Hypothesis `\eqref{e:x_0+-delta}` in `arXiv:2202.00106v1`
  (§3.1, lines 1639–1661, 1811–1904).
* Corollary `\label{cor-WCP:f(x_0)<=g(x_0)}` and Corollary `\label{cor-WCP:f(x_0)=g(x_0)}` in
  `arXiv:2202.00106v1` (§3.1, lines 1671–1719, 1912–2020).
* Remark `\label{rem-Weak_Comp:x_0}` in `arXiv:2202.00106v1` (§3.1, lines 1742–1763).
* Proposition `\label{prop-Interval_SCP}` in `arXiv:2202.00106v1` (§3.1, lines 2036–2100).
-/

public section

namespace Papers.arxiv_2202_00106

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-! ### 1D regular linear divergence-form Hopf boundary point lemmas -/

/-- Strict positivity of the secant diffusion $D(u'(x), v'(x))$ on $[c, d]$ whenever $p > 2$ and
at least one one-sided derivative is nonzero at every point of $[c, d]$. -/
theorem secantDiffusion_derivWithin_pos_of_ne_zero {c d p : ℝ} {u v : ℝ → ℝ} (hp : 2 < p)
    (hne : ∀ x ∈ Set.Icc c d,
      derivWithin u (Set.Icc c d) x ≠ 0 ∨ derivWithin v (Set.Icc c d) x ≠ 0) :
    ∀ x ∈ Set.Icc c d,
      0 < secantDiffusion p (derivWithin u (Set.Icc c d) x) (derivWithin v (Set.Icc c d) x) :=
  fun x hx ↦ secantDiffusion_pos_of_ne_zero hp (hne x hx)

private lemma linear_hopf_integrating_factor_antitone {c d p : ℝ} {b f g u v : ℝ → ℝ}
    (hcd : c < d) (hp : 2 < p) (hb : ContinuousOn b (Set.Icc c d))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo c d)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo c d)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo c d)] g)
    (hu : IsWeakSolutionOn c d p b (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolutionOn c d p b (fun _ _ ↦ 0) g v)
    (hD : ∀ x ∈ Set.Icc c d,
      0 < secantDiffusion p (derivWithin u (Set.Icc c d) x) (derivWithin v (Set.Icc c d) x)) :
    ∃ E : ℝ → ℝ, (∀ x, 0 < E x) ∧
      ∀ s ∈ Set.Icc c d, ∀ t ∈ Set.Icc c d, s ≤ t →
        E t * (pLaplaceFlux p (derivWithin v (Set.Icc c d) t) -
          pLaplaceFlux p (derivWithin u (Set.Icc c d) t)) ≤
        E s * (pLaplaceFlux p (derivWithin v (Set.Icc c d) s) -
          pLaplaceFlux p (derivWithin u (Set.Icc c d) s)) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo c d)) := Real.isFiniteMeasure_restrict_Ioo c d
  set u' : ℝ → ℝ := derivWithin u (Set.Icc c d)
  set v' : ℝ → ℝ := derivWithin v (Set.Icc c d)
  set w' : ℝ → ℝ := fun x ↦ v' x - u' x
  set D : ℝ → ℝ := fun x ↦ secantDiffusion p (u' x) (v' x)
  set Φ_diff : ℝ → ℝ := fun x ↦ pLaplaceFlux p (v' x) - pLaplaceFlux p (u' x)
  have hu_c1 : ContDiffOn ℝ 1 u (Set.Icc c d) := hu.contDiffOn hb continuousOn_const hf
  have hv_c1 : ContDiffOn ℝ 1 v (Set.Icc c d) := hv.contDiffOn hb continuousOn_const hg
  have hu'_cont : ContinuousOn u' (Set.Icc c d) :=
    hu_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hcd) le_rfl
  have hv'_cont : ContinuousOn v' (Set.Icc c d) :=
    hv_c1.continuousOn_derivWithin (uniqueDiffOn_Icc hcd) le_rfl
  have hw'_cont : ContinuousOn w' (Set.Icc c d) := hv'_cont.sub hu'_cont
  have hD_cont : ContinuousOn D (Set.Icc c d) :=
    (continuous_secantDiffusion hp).comp_continuousOn (hu'_cont.prodMk hv'_cont)
  set q : ℝ → ℝ := fun x ↦ b x / D x
  have hq_cont : ContinuousOn q (Set.Icc c d) := hb.div hD_cont fun x hx ↦ (hD x hx).ne'
  set qExt : ℝ → ℝ := fun x ↦ q (Set.projIcc c d hcd.le x)
  have hqExt_cont : Continuous qExt :=
    hq_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      fun x ↦ (Set.projIcc c d hcd.le x).2
  set E : ℝ → ℝ := fun x ↦ Real.exp (∫ τ in c..x, qExt τ)
  have hE_pos : ∀ x, 0 < E x := fun _ ↦ Real.exp_pos _
  have hE_deriv : ∀ x, HasDerivAt E (E x * qExt x) x := fun x ↦
    (Real.hasDerivAt_exp _).comp x
      (intervalIntegral.integral_hasDerivAt_right (hqExt_cont.intervalIntegrable c x)
        hqExt_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hqExt_cont.continuousAt)
  have hE_c1 : ContDiff ℝ 1 E := contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hE_deriv x).differentiableAt,
      (funext fun x ↦ (hE_deriv x).deriv) ▸ (Real.continuous_exp.comp
        (intervalIntegral.continuous_primitive (fun a b ↦ hqExt_cont.intervalIntegrable a b)
          c)).mul hqExt_cont⟩
  have hE_ac : AbsolutelyContinuousOnInterval E c d :=
    hE_c1.contDiffOn.absolutelyContinuousOnInterval
  have hΦ_diff_ac : AbsolutelyContinuousOnInterval Φ_diff c d :=
    (hv.absolutelyContinuousOnInterval_flux hb continuousOn_const hg).sub
      (hu.absolutelyContinuousOnInterval_flux hb continuousOn_const hf)
  set J : ℝ → ℝ := fun x ↦ E x * Φ_diff x
  have hJ_ac : AbsolutelyContinuousOnInterval J c d := hE_ac.mul hΦ_diff_ac
  set R : ℝ → ℝ := fun x ↦ -b x * w' x - (g x - f x)
  have hR_int : IntegrableOn R (Set.Ioo c d) volume := by
    have h1 : IntegrableOn (fun x ↦ -b x * w' x) (Set.Ioo c d) volume :=
      (hb.neg.mul hw'_cont).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
    exact h1.sub ((hg.integrable le_top).sub (hf.integrable le_top))
  have hR_ii : IntervalIntegrable R volume c d :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mpr hR_int
  have hΦ_eq_int : ∀ x ∈ Set.Icc c d, Φ_diff x = Φ_diff c + ∫ τ in c..x, R τ := by
    intro x hx
    have hfu := hu.flux_sub_eq_intervalIntegral hb continuousOn_const hf
      (Set.left_mem_Icc.mpr hcd.le) hx
    have hfv := hv.flux_sub_eq_intervalIntegral hb continuousOn_const hg
      (Set.left_mem_Icc.mpr hcd.le) hx
    have hint_sub : (∫ τ in c..x, (-b τ * v' τ + 0 - g τ)) -
        (∫ τ in c..x, (-b τ * u' τ + 0 - f τ)) = ∫ τ in c..x, R τ := by
      have hsub_uIcc : Set.uIcc c x ⊆ Set.uIcc c d := by
        rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le hcd.le]
        exact Set.Icc_subset_Icc le_rfl hx.2
      have hiu : IntervalIntegrable (fun τ ↦ -b τ * u' τ + 0 - f τ) volume c x :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mpr
          (((hb.neg.mul hu'_cont).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).sub
            (hf.integrable le_top) |>.congr_fun
            (fun τ _ ↦ by simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]; ring)
            measurableSet_Ioo)).mono_set hsub_uIcc
      have hiv : IntervalIntegrable (fun τ ↦ -b τ * v' τ + 0 - g τ) volume c x :=
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hcd.le).mpr
          (((hb.neg.mul hv'_cont).integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self).sub
            (hg.integrable le_top) |>.congr_fun
            (fun τ _ ↦ by simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]; ring)
            measurableSet_Ioo)).mono_set hsub_uIcc
      rw [← intervalIntegral.integral_sub hiv hiu]
      exact intervalIntegral.integral_congr fun τ _ ↦ by dsimp only [R, w']; ring
    dsimp only [Φ_diff]
    linarith
  have hR_ae_deriv := IntervalIntegrable.ae_hasDerivAt_integral hR_ii
  have hJ_deriv_nonpos : ∀ᵐ x ∂volume.restrict (Set.Ioo c d), deriv J x ≤ 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hR_ae_deriv, (ae_restrict_iff' measurableSet_Ioo).mp hfg] with x hRx hfgx hxIoo
    have hxIcc : x ∈ Set.Icc c d := Set.Ioo_subset_Icc_self hxIoo
    have hxuIcc : x ∈ Set.uIcc c d := by rwa [Set.uIcc_of_le hcd.le]
    have hcuIcc : c ∈ Set.uIcc c d := by
      rw [Set.uIcc_of_le hcd.le]
      exact Set.left_mem_Icc.mpr hcd.le
    have hInt_d : HasDerivAt (fun t ↦ Φ_diff c + ∫ τ in c..t, R τ) (R x) x :=
      (hRx hxuIcc c hcuIcc).const_add (Φ_diff c)
    have hΦ_d : HasDerivAt Φ_diff (R x) x := hInt_d.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioo_mem_nhds hxIoo.1 hxIoo.2) fun t ht ↦
        hΦ_eq_int t (Set.Ioo_subset_Icc_self ht))
    have hJ_d : HasDerivAt J (E x * qExt x * Φ_diff x + E x * R x) x :=
      (hE_deriv x).mul hΦ_d
    rw [hJ_d.deriv]
    have hq_eq : qExt x = b x / D x := by
      dsimp only [qExt, q]
      rw [Set.projIcc_of_mem hcd.le hxIcc]
    have hΦ_fac : Φ_diff x = D x * w' x := by
      dsimp only [Φ_diff, D, w']
      rw [pLaplaceFlux_sub_eq_secantDiffusion hp (v' x) (u' x), secantDiffusion_comm]
    have hDx_ne : D x ≠ 0 := (hD x hxIcc).ne'
    have hsimp : E x * qExt x * Φ_diff x + E x * R x = -E x * (g x - f x) := by
      rw [hq_eq, hΦ_fac]
      dsimp only [R]
      field_simp
      ring
    rw [hsimp]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hE_pos x).le)
      (sub_nonneg.mpr (hfgx hxIoo))
  refine ⟨E, hE_pos, fun s hs t ht hst ↦ ?_⟩
  have hsub_uIcc : Set.uIcc s t ⊆ Set.uIcc c d := by
    rw [Set.uIcc_of_le hst, Set.uIcc_of_le hcd.le]
    exact Set.Icc_subset_Icc hs.1 ht.2
  have hftc := (hJ_ac.mono hsub_uIcc).integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo] at hftc
  have hint_nonpos : (∫ x in Set.Ioo s t, deriv J x) ≤ 0 :=
    integral_nonpos_of_ae (ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioo hs.1 ht.2) hJ_deriv_nonpos)
  dsimp only [J, Φ_diff] at hftc
  linarith

/-- Right-endpoint 1D regular linear divergence-form Hopf boundary point lemma: if $u, v$ solve
$-(|u'|^{p-2} u')' - b u' = f$ and $-(|v'|^{p-2} v')' - b v' = g$ on $(c, d)$ with $p > 2$,
$b \in C([c, d])$, $f \le g$ a.e., strictly positive secant diffusion $D(u', v') > 0$ on $[c, d]$,
$u(d) = v(d)$, and $u < v$ on $(c, d)$, then $v'(d) < u'(d)$ (one-sided derivatives on $[c, d]$). -/
theorem linear_hopf_right_endpoint {c d p : ℝ} {b f g u v : ℝ → ℝ}
    (hcd : c < d) (hp : 2 < p) (hb : ContinuousOn b (Set.Icc c d))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo c d)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo c d)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo c d)] g)
    (hu : IsWeakSolutionOn c d p b (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolutionOn c d p b (fun _ _ ↦ 0) g v)
    (hD : ∀ x ∈ Set.Icc c d,
      0 < secantDiffusion p (derivWithin u (Set.Icc c d) x) (derivWithin v (Set.Icc c d) x))
    (hud : u d = v d) (hlt : ∀ x ∈ Set.Ioo c d, u x < v x) :
    derivWithin v (Set.Icc c d) d < derivWithin u (Set.Icc c d) d := by
  obtain ⟨E, hE_pos, hJ_anti⟩ :=
    linear_hopf_integrating_factor_antitone hcd hp hb hf hg hfg hu hv hD
  set u' : ℝ → ℝ := derivWithin u (Set.Icc c d)
  set v' : ℝ → ℝ := derivWithin v (Set.Icc c d)
  set w : ℝ → ℝ := fun x ↦ v x - u x
  set w' : ℝ → ℝ := fun x ↦ v' x - u' x
  have hu_c1 : ContDiffOn ℝ 1 u (Set.Icc c d) := hu.contDiffOn hb continuousOn_const hf
  have hv_c1 : ContDiffOn ℝ 1 v (Set.Icc c d) := hv.contDiffOn hb continuousOn_const hg
  have hw_c1 : ContDiffOn ℝ 1 w (Set.Icc c d) := hv_c1.sub hu_c1
  have hd_mem : d ∈ Set.Icc c d := Set.right_mem_Icc.mpr hcd.le
  have hwd_has : HasDerivWithinAt w (w' d) (Set.Icc c d) d :=
    ((hv_c1.differentiableOn one_ne_zero d hd_mem).hasDerivWithinAt).sub
      ((hu_c1.differentiableOn one_ne_zero d hd_mem).hasDerivWithinAt)
  have hwd_nonpos : w' d ≤ 0 := by
    have htend := hasDerivWithinAt_iff_tendsto_slope.mp hwd_has
    have hle_nhds : 𝓝[<] d ≤ 𝓝[Set.Icc c d \ {d}] d :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hcd) fun x hx ↦
        ⟨Set.Ioo_subset_Icc_self hx, hx.2.ne⟩)
    refine le_of_tendsto (htend.mono_left hle_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT hcd] with x hx
    rw [slope_def_field]
    have hnum : 0 ≤ w x - w d := by
      dsimp only [w]
      linarith [hlt x hx, hud]
    exact div_nonpos_of_nonneg_of_nonpos hnum (sub_neg.mpr hx.2).le
  have hwd_ne : w' d ≠ 0 := by
    intro h0
    have hJd : E d * (pLaplaceFlux p (v' d) - pLaplaceFlux p (u' d)) = 0 := by
      rw [pLaplaceFlux_sub_eq_secantDiffusion hp, secantDiffusion_comm]
      change E d * (secantDiffusion p (u' d) (v' d) * w' d) = 0
      rw [h0, mul_zero, mul_zero]
    have hw'_nonneg : ∀ x ∈ Set.Icc c d, 0 ≤ w' x := fun x hx ↦ by
      have hJx := hJ_anti x hx d hd_mem hx.2
      rw [hJd, pLaplaceFlux_sub_eq_secantDiffusion hp, secantDiffusion_comm] at hJx
      change 0 ≤ E x * (secantDiffusion p (u' x) (v' x) * w' x) at hJx
      exact nonneg_of_mul_nonneg_right
        (nonneg_of_mul_nonneg_right hJx (hE_pos x)) (hD x hx)
    have hw_mono : MonotoneOn w (Set.Icc c d) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc c d) hw_c1.continuousOn
        ((hw_c1.differentiableOn one_ne_zero).mono interior_subset) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hwx_has : HasDerivWithinAt w (w' x) (Set.Icc c d) x :=
        ((hv_c1.differentiableOn one_ne_zero x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt).sub
          ((hu_c1.differentiableOn one_ne_zero x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt)
      rw [(hwx_has.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]
      exact hw'_nonneg x (Set.Ioo_subset_Icc_self hx)
    set x₀ : ℝ := (c + d) / 2
    have hx₀_Ioo : x₀ ∈ Set.Ioo c d := ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
    have hle_wd := hw_mono (Set.Ioo_subset_Icc_self hx₀_Ioo) hd_mem hx₀_Ioo.2.le
    have hw₀_pos : 0 < w x₀ := sub_pos.mpr (hlt x₀ hx₀_Ioo)
    have hwd_zero : w d = 0 := sub_eq_zero.mpr hud.symm
    linarith
  have hwd_lt : w' d < 0 := lt_of_le_of_ne hwd_nonpos hwd_ne
  exact sub_neg.mp hwd_lt

/-- Left-endpoint 1D regular linear divergence-form Hopf boundary point lemma: if $u, v$ solve
$-(|u'|^{p-2} u')' - b u' = f$ and $-(|v'|^{p-2} v')' - b v' = g$ on $(c, d)$ with $p > 2$,
$b \in C([c, d])$, $f \le g$ a.e., strictly positive secant diffusion $D(u', v') > 0$ on $[c, d]$,
$u(c) = v(c)$, and $u < v$ on $(c, d)$, then $u'(c) < v'(c)$ (one-sided derivatives on $[c, d]$). -/
theorem linear_hopf_left_endpoint {c d p : ℝ} {b f g u v : ℝ → ℝ}
    (hcd : c < d) (hp : 2 < p) (hb : ContinuousOn b (Set.Icc c d))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo c d)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo c d)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo c d)] g)
    (hu : IsWeakSolutionOn c d p b (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolutionOn c d p b (fun _ _ ↦ 0) g v)
    (hD : ∀ x ∈ Set.Icc c d,
      0 < secantDiffusion p (derivWithin u (Set.Icc c d) x) (derivWithin v (Set.Icc c d) x))
    (huc : u c = v c) (hlt : ∀ x ∈ Set.Ioo c d, u x < v x) :
    derivWithin u (Set.Icc c d) c < derivWithin v (Set.Icc c d) c := by
  obtain ⟨E, hE_pos, hJ_anti⟩ :=
    linear_hopf_integrating_factor_antitone hcd hp hb hf hg hfg hu hv hD
  set u' : ℝ → ℝ := derivWithin u (Set.Icc c d)
  set v' : ℝ → ℝ := derivWithin v (Set.Icc c d)
  set w : ℝ → ℝ := fun x ↦ v x - u x
  set w' : ℝ → ℝ := fun x ↦ v' x - u' x
  have hu_c1 : ContDiffOn ℝ 1 u (Set.Icc c d) := hu.contDiffOn hb continuousOn_const hf
  have hv_c1 : ContDiffOn ℝ 1 v (Set.Icc c d) := hv.contDiffOn hb continuousOn_const hg
  have hw_c1 : ContDiffOn ℝ 1 w (Set.Icc c d) := hv_c1.sub hu_c1
  have hc_mem : c ∈ Set.Icc c d := Set.left_mem_Icc.mpr hcd.le
  have hwc_has : HasDerivWithinAt w (w' c) (Set.Icc c d) c :=
    ((hv_c1.differentiableOn one_ne_zero c hc_mem).hasDerivWithinAt).sub
      ((hu_c1.differentiableOn one_ne_zero c hc_mem).hasDerivWithinAt)
  have hwc_nonneg : 0 ≤ w' c := by
    have htend := hasDerivWithinAt_iff_tendsto_slope.mp hwc_has
    have hle_nhds : 𝓝[>] c ≤ 𝓝[Set.Icc c d \ {c}] c :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hcd) fun x hx ↦
        ⟨Set.Ioo_subset_Icc_self hx, hx.1.ne'⟩)
    refine ge_of_tendsto (htend.mono_left hle_nhds) ?_
    filter_upwards [Ioo_mem_nhdsGT hcd] with x hx
    rw [slope_def_field]
    have hnum : 0 ≤ w x - w c := by
      dsimp only [w]
      linarith [hlt x hx, huc]
    exact div_nonneg hnum (sub_pos.mpr hx.1).le
  have hwc_ne : w' c ≠ 0 := by
    intro h0
    have hJc : E c * (pLaplaceFlux p (v' c) - pLaplaceFlux p (u' c)) = 0 := by
      rw [pLaplaceFlux_sub_eq_secantDiffusion hp, secantDiffusion_comm]
      change E c * (secantDiffusion p (u' c) (v' c) * w' c) = 0
      rw [h0, mul_zero, mul_zero]
    have hw'_nonpos : ∀ x ∈ Set.Icc c d, w' x ≤ 0 := fun x hx ↦ by
      have hJx := hJ_anti c hc_mem x hx hx.1
      rw [hJc, pLaplaceFlux_sub_eq_secantDiffusion hp, secantDiffusion_comm] at hJx
      change E x * (secantDiffusion p (u' x) (v' x) * w' x) ≤ 0 at hJx
      exact nonpos_of_mul_nonpos_right
        (nonpos_of_mul_nonpos_right hJx (hE_pos x)) (hD x hx)
    have hw_anti : AntitoneOn w (Set.Icc c d) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc c d) hw_c1.continuousOn
        ((hw_c1.differentiableOn one_ne_zero).mono interior_subset) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      have hwx_has : HasDerivWithinAt w (w' x) (Set.Icc c d) x :=
        ((hv_c1.differentiableOn one_ne_zero x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt).sub
          ((hu_c1.differentiableOn one_ne_zero x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt)
      rw [(hwx_has.hasDerivAt (Icc_mem_nhds hx.1 hx.2)).deriv]
      exact hw'_nonpos x (Set.Ioo_subset_Icc_self hx)
    set x₀ : ℝ := (c + d) / 2
    have hx₀_Ioo : x₀ ∈ Set.Ioo c d := ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
    have hle_wc := hw_anti hc_mem (Set.Ioo_subset_Icc_self hx₀_Ioo) hx₀_Ioo.1.le
    have hw₀_pos : 0 < w x₀ := sub_pos.mpr (hlt x₀ hx₀_Ioo)
    have hwc_zero : w c = 0 := sub_eq_zero.mpr huc.symm
    linarith
  have hwc_pos : 0 < w' c := lt_of_le_of_ne hwc_nonneg hwc_ne.symm
  exact sub_pos.mp hwc_pos

/-! ### Interior tangency and vanishing derivatives at one-sided meeting points -/

/-- Interior tangency on the coincidence set $P_0$: if $u \le v$ on $[-1, 1]$ and $u, v$ are
differentiable at $x_0 \in P_0 = \{x \in (-1, 1) \mid u(x) = v(x)\}$, then $u'(x_0) = v'(x_0)$. -/
theorem deriv_eq_of_mem_coincidenceSet {u v : ℝ → ℝ} {x₀ : ℝ}
    (hle : ∀ x ∈ Set.Icc (-1) 1, u x ≤ v x)
    (hdu : DifferentiableAt ℝ u x₀) (hdv : DifferentiableAt ℝ v x₀)
    (hx₀ : x₀ ∈ coincidenceSet u v) :
    deriv u x₀ = deriv v x₀ := by
  obtain ⟨hx₀_Ioo, heq⟩ := mem_coincidenceSet_iff.mp hx₀
  have hmin : IsLocalMin (fun x ↦ v x - u x) x₀ := by
    rw [IsLocalMin, IsMinFilter, Filter.Eventually]
    filter_upwards [Ioo_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2] with x hx
    linarith [hle x (Set.Ioo_subset_Icc_self hx)]
  have hd0 : deriv (v - u) x₀ = 0 := hmin.deriv_eq_zero
  rw [deriv_sub hdv hdu] at hd0
  exact (sub_eq_zero.mp hd0).symm

/-- Vanishing of derivatives at an interior meeting point: under the Weak Comparison Principle for
$\varphi \equiv 0$, at any point $x_0 \in P_0 \cap \overline{P}_1$ such that
$(x_0 - \delta, x_0) \subset P_1$ or $(x_0, x_0 + \delta) \subset P_1$ for some $\delta > 0$, we
have $u(x_0) = v(x_0)$ and $u'(x_0) = v'(x_0) = 0$. -/
theorem lem_weak_comp_at_meeting_point {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolution p b (fun _ _ ↦ 0) g v)
    (hleft : u (-1) ≤ v (-1)) (hright : u 1 ≤ v 1) {x₀ : ℝ}
    (hx₀ : x₀ ∈ coincidenceSet u v ∩ closure (strictComparisonSet u v))
    (hδ : ∃ δ > 0,
      Set.Ioo (x₀ - δ) x₀ ⊆ strictComparisonSet u v ∨
        Set.Ioo x₀ (x₀ + δ) ⊆ strictComparisonSet u v) :
    u x₀ = v x₀ ∧ deriv u x₀ = 0 ∧ deriv v x₀ = 0 := by
  have hle : ∀ x ∈ Set.Icc (-1) 1, u x ≤ v x :=
    prop_weak_comparison hp hM hf hg hfg hu hv hleft hright
  obtain ⟨hx₀_Ioo, huv_eq⟩ := mem_coincidenceSet_iff.mp hx₀.1
  obtain ⟨hb_c1, _⟩ := hypothesisM_zero_iff.mp hM
  have hb_cont : ContinuousOn b (Set.Icc (-1) 1) := hb_c1.continuousOn
  have hu_sol : IsWeakSolutionOn (-1) 1 p b (fun _ _ ↦ 0) f u := isWeakSolution_iff.mp hu
  have hv_sol : IsWeakSolutionOn (-1) 1 p b (fun _ _ ↦ 0) g v := isWeakSolution_iff.mp hv
  have hu_c1 : ContDiffOn ℝ 1 u (Set.Icc (-1) 1) := hu_sol.contDiffOn hb_cont continuousOn_const hf
  have hdu_at : DifferentiableAt ℝ u x₀ :=
    hu_sol.differentiableAt hb_cont continuousOn_const hf hx₀_Ioo
  have hdv_at : DifferentiableAt ℝ v x₀ :=
    hv_sol.differentiableAt hb_cont continuousOn_const hg hx₀_Ioo
  have hduv_eq : deriv u x₀ = deriv v x₀ :=
    deriv_eq_of_mem_coincidenceSet hle hdu_at hdv_at hx₀.1
  have hdu_zero : deriv u x₀ = 0 := by
    by_contra hdu_ne
    have hdu_cont_Icc := hu_c1.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) le_rfl
    have hdu_contAt : ContinuousAt (deriv u) x₀ := by
      have hev : derivWithin u (Set.Icc (-1) 1) =ᶠ[𝓝 x₀] deriv u :=
        Filter.eventually_of_mem (Ioo_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2) fun y hy ↦
          derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
      exact (hdu_cont_Icc.continuousAt (Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2)).congr_of_eventuallyEq
        hev.symm
    obtain ⟨r, hr_pos, hr_ne⟩ := Metric.eventually_nhds_iff.mp
      (hdu_contAt.eventually_ne hdu_ne)
    obtain ⟨δ, hδ_pos, hside⟩ := hδ
    set δ' : ℝ := min δ (min (r / 2) (min ((x₀ + 1) / 2) ((1 - x₀) / 2)))
    have hδ'_pos : 0 < δ' := lt_min hδ_pos (lt_min (half_pos hr_pos)
      (lt_min (by linarith [hx₀_Ioo.1]) (by linarith [hx₀_Ioo.2])))
    have hδ'_le_δ : δ' ≤ δ := min_le_left _ _
    have hδ'_lt_r : δ' < r :=
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hr_pos))
    have hm1_lt : -1 < x₀ - δ' := by
      have h1 : δ' ≤ (x₀ + 1) / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      linarith [hx₀_Ioo.1]
    have hlt_1 : x₀ + δ' < 1 := by
      have h1 : δ' ≤ (1 - x₀) / 2 :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      linarith [hx₀_Ioo.2]
    have hdu_ball : ∀ y ∈ Set.Icc (x₀ - δ') (x₀ + δ'), deriv u y ≠ 0 := fun y hy ↦ by
      apply hr_ne
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
    rcases hside with hleft_P1 | hright_P1
    · have hIcc_sub : Set.Icc (x₀ - δ') x₀ ⊆ Set.Icc (-1) 1 :=
        Set.Icc_subset_Icc hm1_lt.le hx₀_Ioo.2.le
      have hIoo_sub : Set.Ioo (x₀ - δ') x₀ ⊆ Set.Ioo (-1) 1 :=
        Set.Ioo_subset_Ioo hm1_lt.le hx₀_Ioo.2.le
      have hD_pos : ∀ y ∈ Set.Icc (x₀ - δ') x₀,
          0 < secantDiffusion p (derivWithin u (Set.Icc (x₀ - δ') x₀) y)
            (derivWithin v (Set.Icc (x₀ - δ') x₀) y) := by
        refine secantDiffusion_derivWithin_pos_of_ne_zero hp fun y hy ↦ Or.inl ?_
        have hy_Ioo : y ∈ Set.Ioo (-1) 1 := ⟨hm1_lt.trans_le hy.1, hy.2.trans_lt hx₀_Ioo.2⟩
        rw [(hu_sol.differentiableAt hb_cont continuousOn_const hf hy_Ioo).derivWithin
          (uniqueDiffOn_Icc (by linarith) y hy)]
        exact hdu_ball y ⟨hy.1, hy.2.trans (by linarith)⟩
      have hhopf := linear_hopf_right_endpoint (by linarith : x₀ - δ' < x₀) hp
        (hb_cont.mono hIcc_sub)
        (hf.mono_measure (Measure.restrict_mono hIoo_sub le_rfl))
        (hg.mono_measure (Measure.restrict_mono hIoo_sub le_rfl))
        (ae_restrict_of_ae_restrict_of_subset hIoo_sub hfg)
        (hu_sol.mono_Icc hm1_lt.le (by linarith) hx₀_Ioo.2.le)
        (hv_sol.mono_Icc hm1_lt.le (by linarith) hx₀_Ioo.2.le)
        hD_pos huv_eq fun y hy ↦
          (mem_strictComparisonSet_iff.mp (hleft_P1 ⟨by linarith [hy.1], hy.2⟩)).2
      rw [hdu_at.derivWithin (uniqueDiffOn_Icc (by linarith) x₀
          (Set.right_mem_Icc.mpr (by linarith))),
        hdv_at.derivWithin (uniqueDiffOn_Icc (by linarith) x₀
          (Set.right_mem_Icc.mpr (by linarith)))] at hhopf
      linarith
    · have hIcc_sub : Set.Icc x₀ (x₀ + δ') ⊆ Set.Icc (-1) 1 :=
        Set.Icc_subset_Icc hx₀_Ioo.1.le hlt_1.le
      have hIoo_sub : Set.Ioo x₀ (x₀ + δ') ⊆ Set.Ioo (-1) 1 :=
        Set.Ioo_subset_Ioo hx₀_Ioo.1.le hlt_1.le
      have hD_pos : ∀ y ∈ Set.Icc x₀ (x₀ + δ'),
          0 < secantDiffusion p (derivWithin u (Set.Icc x₀ (x₀ + δ')) y)
            (derivWithin v (Set.Icc x₀ (x₀ + δ')) y) := by
        refine secantDiffusion_derivWithin_pos_of_ne_zero hp fun y hy ↦ Or.inl ?_
        have hy_Ioo : y ∈ Set.Ioo (-1) 1 := ⟨hx₀_Ioo.1.trans_le hy.1, hy.2.trans_lt hlt_1⟩
        rw [(hu_sol.differentiableAt hb_cont continuousOn_const hf hy_Ioo).derivWithin
          (uniqueDiffOn_Icc (by linarith) y hy)]
        exact hdu_ball y ⟨(by linarith : x₀ - δ' ≤ x₀).trans hy.1, hy.2⟩
      have hhopf := linear_hopf_left_endpoint (by linarith : x₀ < x₀ + δ') hp
        (hb_cont.mono hIcc_sub)
        (hf.mono_measure (Measure.restrict_mono hIoo_sub le_rfl))
        (hg.mono_measure (Measure.restrict_mono hIoo_sub le_rfl))
        (ae_restrict_of_ae_restrict_of_subset hIoo_sub hfg)
        (hu_sol.mono_Icc hx₀_Ioo.1.le (by linarith) hlt_1.le)
        (hv_sol.mono_Icc hx₀_Ioo.1.le (by linarith) hlt_1.le)
        hD_pos huv_eq fun y hy ↦
          (mem_strictComparisonSet_iff.mp (hright_P1 ⟨hy.1, by linarith [hy.2]⟩)).2
      rw [hdu_at.derivWithin (uniqueDiffOn_Icc (by linarith) x₀
          (Set.left_mem_Icc.mpr (by linarith))),
        hdv_at.derivWithin (uniqueDiffOn_Icc (by linarith) x₀
          (Set.left_mem_Icc.mpr (by linarith)))] at hhopf
      linarith
  exact ⟨huv_eq, hdu_zero, hduv_eq.symm.trans hdu_zero⟩

/-- Specialization of `lem_weak_comp_at_meeting_point` to homogeneous Dirichlet weak solutions
with $u(\pm 1) = v(\pm 1) = 0$. -/
theorem lem_weak_comp_at_meeting_point_dirichlet {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsDirichletWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p b (fun _ _ ↦ 0) g v) {x₀ : ℝ}
    (hx₀ : x₀ ∈ coincidenceSet u v ∩ closure (strictComparisonSet u v))
    (hδ : ∃ δ > 0,
      Set.Ioo (x₀ - δ) x₀ ⊆ strictComparisonSet u v ∨
        Set.Ioo x₀ (x₀ + δ) ⊆ strictComparisonSet u v) :
    u x₀ = v x₀ ∧ deriv u x₀ = 0 ∧ deriv v x₀ = 0 := by
  obtain ⟨hu_w, hu_m1, hu_p1⟩ := isDirichletWeakSolution_iff.mp hu
  obtain ⟨hv_w, hv_m1, hv_p1⟩ := isDirichletWeakSolution_iff.mp hv
  exact lem_weak_comp_at_meeting_point hp hM hf hg hfg
    (isWeakSolution_iff.mpr hu_w) (isWeakSolution_iff.mpr hv_w)
    (by rw [hu_m1, hv_m1]) (by rw [hu_p1, hv_p1]) hx₀ hδ

/-! ### Pointwise flux derivatives and source equality at a meeting point -/

private lemma le_at_of_ae_le_Ioo {f g : ℝ → ℝ}
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-1) 1)
    (hfc : ContinuousAt f x₀) (hgc : ContinuousAt g x₀) : f x₀ ≤ g x₀ := by
  by_contra hlt
  push Not at hlt
  have hev : {x : ℝ | g x < f x} ∈ 𝓝 x₀ := hgc.eventually_lt hfc hlt
  have hmem : Set.Ioo (-1) 1 ∩ {x : ℝ | g x < f x} ∈ 𝓝 x₀ :=
    Filter.inter_mem (Ioo_mem_nhds hx₀.1 hx₀.2) hev
  have hpos : 0 < volume (Set.Ioo (-1) 1 ∩ {x : ℝ | g x < f x}) :=
    Measure.measure_pos_of_mem_nhds (μ := volume) hmem
  have hae0 : volume (Set.Ioo (-1) 1 ∩ {x : ℝ | g x < f x}) = 0 := by
    have h0 := (ae_restrict_iff' measurableSet_Ioo).mp hfg
    rw [ae_iff] at h0
    convert h0 using 2
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, not_imp, not_le]
  exact hpos.ne' hae0

/-- Pointwise flux derivative comparison at an interior meeting point: in the situation of
`lem_weak_comp_at_meeting_point`, if $f$ and $g$ are continuous at $x_0$, then
$(|u'|^{p-2} u')'(x_0) = -f(x_0) \ge -g(x_0) = (|v'|^{p-2} v')'(x_0)$. -/
theorem cor_wcp_flux_deriv_le_at_meeting_point {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolution p b (fun _ _ ↦ 0) g v)
    (hleft : u (-1) ≤ v (-1)) (hright : u 1 ≤ v 1) {x₀ : ℝ}
    (hx₀ : x₀ ∈ coincidenceSet u v ∩ closure (strictComparisonSet u v))
    (hδ : ∃ δ > 0,
      Set.Ioo (x₀ - δ) x₀ ⊆ strictComparisonSet u v ∨
        Set.Ioo x₀ (x₀ + δ) ⊆ strictComparisonSet u v)
    (hf_cont : ContinuousAt f x₀) (hg_cont : ContinuousAt g x₀) :
    HasDerivAt (fun x ↦ pLaplaceFlux p (deriv u x)) (-f x₀) x₀ ∧
      HasDerivAt (fun x ↦ pLaplaceFlux p (deriv v x)) (-g x₀) x₀ ∧
      deriv (fun x ↦ pLaplaceFlux p (deriv u x)) x₀ = -f x₀ ∧
      deriv (fun x ↦ pLaplaceFlux p (deriv v x)) x₀ = -g x₀ ∧
      -g x₀ ≤ -f x₀ ∧ f x₀ ≤ g x₀ := by
  obtain ⟨_, hdu0, hdv0⟩ :=
    lem_weak_comp_at_meeting_point hp hM hf hg hfg hu hv hleft hright hx₀ hδ
  obtain ⟨hb_c1, _⟩ := hypothesisM_zero_iff.mp hM
  have hx₀_Ioo : x₀ ∈ Set.Ioo (-1) 1 := (mem_coincidenceSet_iff.mp hx₀.1).1
  have hdu_flux : HasDerivAt (fun x ↦ pLaplaceFlux p (deriv u x)) (-f x₀) x₀ := by
    have h1 := (isWeakSolution_iff.mp hu).hasDerivAt_flux_of_continuousAt
      hb_c1.continuousOn continuousOn_const hf hx₀_Ioo hf_cont
    rwa [hdu0, mul_zero, zero_add, zero_sub] at h1
  have hdv_flux : HasDerivAt (fun x ↦ pLaplaceFlux p (deriv v x)) (-g x₀) x₀ := by
    have h1 := (isWeakSolution_iff.mp hv).hasDerivAt_flux_of_continuousAt
      hb_c1.continuousOn continuousOn_const hg hx₀_Ioo hg_cont
    rwa [hdv0, mul_zero, zero_add, zero_sub] at h1
  have hle_fg : f x₀ ≤ g x₀ := le_at_of_ae_le_Ioo hfg hx₀_Ioo hf_cont hg_cont
  exact ⟨hdu_flux, hdv_flux, hdu_flux.deriv, hdv_flux.deriv, neg_le_neg hle_fg, hle_fg⟩

/-- Vanishing convection/drift and source equality at a meeting point: in the situation of
`cor_wcp_flux_deriv_le_at_meeting_point`, we must have the equality
$-(|u'|^{p-2} u')'(x_0) = f(x_0) = g(x_0) = -(|v'|^{p-2} v')'(x_0)$. -/
theorem cor_vanishing_drift_flux_deriv_eq_at_meeting_point {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolution p b (fun _ _ ↦ 0) g v)
    (hleft : u (-1) ≤ v (-1)) (hright : u 1 ≤ v 1) {x₀ : ℝ}
    (hx₀ : x₀ ∈ coincidenceSet u v ∩ closure (strictComparisonSet u v))
    (hδ : ∃ δ > 0,
      Set.Ioo (x₀ - δ) x₀ ⊆ strictComparisonSet u v ∨
        Set.Ioo x₀ (x₀ + δ) ⊆ strictComparisonSet u v)
    (hf_cont : ContinuousAt f x₀) (hg_cont : ContinuousAt g x₀) :
    -deriv (fun x ↦ pLaplaceFlux p (deriv u x)) x₀ = f x₀ ∧
      f x₀ = g x₀ ∧
      g x₀ = -deriv (fun x ↦ pLaplaceFlux p (deriv v x)) x₀ := by
  have hle_wcp : ∀ x ∈ Set.Icc (-1) 1, u x ≤ v x :=
    prop_weak_comparison hp hM hf hg hfg hu hv hleft hright
  obtain ⟨huv_eq, hdu0, hdv0⟩ :=
    lem_weak_comp_at_meeting_point hp hM hf hg hfg hu hv hleft hright hx₀ hδ
  obtain ⟨_, _, hdu_flux_deriv, hdv_flux_deriv, _, hfg_le⟩ :=
    cor_wcp_flux_deriv_le_at_meeting_point hp hM hf hg hfg hu hv hleft hright hx₀ hδ
      hf_cont hg_cont
  have hfg_eq : f x₀ = g x₀ := by
    by_contra hne
    have hlt : f x₀ < g x₀ := lt_of_le_of_ne hfg_le hne
    set η : ℝ := (g x₀ - f x₀) / 2
    have hη_pos : 0 < η := half_pos (sub_pos.mpr hlt)
    obtain ⟨hx₀_Ioo, _⟩ := mem_coincidenceSet_iff.mp hx₀.1
    obtain ⟨hb_c1, _⟩ := hypothesisM_zero_iff.mp hM
    have hb_cont : ContinuousOn b (Set.Icc (-1) 1) := hb_c1.continuousOn
    have hu_sol : IsWeakSolutionOn (-1) 1 p b (fun _ _ ↦ 0) f u := isWeakSolution_iff.mp hu
    have hv_sol : IsWeakSolutionOn (-1) 1 p b (fun _ _ ↦ 0) g v := isWeakSolution_iff.mp hv
    have hu_c1 : ContDiffOn ℝ 1 u (Set.Icc (-1) 1) :=
      hu_sol.contDiffOn hb_cont continuousOn_const hf
    have hv_c1 : ContDiffOn ℝ 1 v (Set.Icc (-1) 1) :=
      hv_sol.contDiffOn hb_cont continuousOn_const hg
    have hIcc_nhds : Set.Icc (-1) 1 ∈ 𝓝 x₀ := Icc_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2
    have hdu_contAt : ContinuousAt (deriv u) x₀ := by
      have hev : derivWithin u (Set.Icc (-1) 1) =ᶠ[𝓝 x₀] deriv u :=
        Filter.eventually_of_mem (Ioo_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2) fun y hy ↦
          derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
      exact ((hu_c1.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num))
        le_rfl).continuousAt hIcc_nhds).congr_of_eventuallyEq hev.symm
    have hdv_contAt : ContinuousAt (deriv v) x₀ := by
      have hev : derivWithin v (Set.Icc (-1) 1) =ᶠ[𝓝 x₀] deriv v :=
        Filter.eventually_of_mem (Ioo_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2) fun y hy ↦
          derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)
      exact ((hv_c1.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num))
        le_rfl).continuousAt hIcc_nhds).congr_of_eventuallyEq hev.symm
    set H : ℝ → ℝ := fun x ↦ -b x * (deriv u x - deriv v x) - f x + g x
    have hH_contAt : ContinuousAt H x₀ :=
      ((((hb_cont.continuousAt hIcc_nhds).neg.mul (hdu_contAt.sub hdv_contAt)).sub
        hf_cont).add hg_cont)
    have hHx₀ : η < H x₀ := by
      dsimp only [H, η]
      rw [hdu0, hdv0]
      linarith
    obtain ⟨δ₁, hδ₁_pos, hδ₁_ball⟩ := Metric.eventually_nhds_iff.mp
      ((Filter.Tendsto.eventually_lt tendsto_const_nhds hH_contAt hHx₀).and
        (Ioo_mem_nhds hx₀_Ioo.1 hx₀_Ioo.2))
    set x₁ : ℝ := x₀ + δ₁ / 2
    have hx₁_ball : dist x₁ x₀ < δ₁ := by
      rw [Real.dist_eq, show x₁ - x₀ = δ₁ / 2 by ring, abs_of_pos (half_pos hδ₁_pos)]
      exact half_lt_self hδ₁_pos
    have hx₁_Ioo : x₁ ∈ Set.Ioo (-1) 1 := (hδ₁_ball hx₁_ball).2
    have hx₀_lt_x₁ : x₀ < x₁ := by dsimp only [x₁]; linarith
    have hH_ge : ∀ t ∈ Set.Icc x₀ x₁, η ≤ H t := fun t ht ↦ by
      have ht_ball : dist t x₀ < δ₁ := by
        rw [Real.dist_eq, abs_lt]
        have ht2 : t ≤ x₀ + δ₁ / 2 := ht.2
        exact ⟨by linarith [ht.1], by linarith [half_lt_self hδ₁_pos]⟩
      exact ((hδ₁_ball ht_ball).1).le
    have hdu_Icc_cont :=
      hu_c1.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) le_rfl
    have hdv_Icc_cont :=
      hv_c1.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) le_rfl
    have hH_Ioo_int : IntegrableOn
        (fun t ↦ -b t * (derivWithin u (Set.Icc (-1) 1) t -
          derivWithin v (Set.Icc (-1) 1) t) - f t + g t) (Set.Ioo (-1) 1) volume :=
      (((hb_cont.neg.mul (hdu_Icc_cont.sub hdv_Icc_cont)).integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self).sub (hf.integrable le_top)).add (hg.integrable le_top)
    have hflux_diff : ∀ x ∈ Set.Icc x₀ x₁,
        pLaplaceFlux p (deriv u x) - pLaplaceFlux p (deriv v x) = ∫ t in x₀..x, H t := by
      intro x hx
      have hx_Ioo : x ∈ Set.Ioo (-1) 1 :=
        ⟨hx₀_Ioo.1.trans_le hx.1, hx.2.trans_lt hx₁_Ioo.2⟩
      have hfu := hu_sol.flux_sub_eq_intervalIntegral hb_cont continuousOn_const hf
        (Set.Ioo_subset_Icc_self hx₀_Ioo) (Set.Ioo_subset_Icc_self hx_Ioo)
      have hfv := hv_sol.flux_sub_eq_intervalIntegral hb_cont continuousOn_const hg
        (Set.Ioo_subset_Icc_self hx₀_Ioo) (Set.Ioo_subset_Icc_self hx_Ioo)
      rw [derivWithin_of_mem_nhds hIcc_nhds, derivWithin_of_mem_nhds
        (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2), hdu0, pLaplaceFlux_zero, sub_zero] at hfu
      rw [derivWithin_of_mem_nhds hIcc_nhds, derivWithin_of_mem_nhds
        (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2), hdv0, pLaplaceFlux_zero, sub_zero] at hfv
      have hint_eq : (∫ t in x₀..x, (-b t * derivWithin u (Set.Icc (-1) 1) t + 0 - f t)) -
          (∫ t in x₀..x, (-b t * derivWithin v (Set.Icc (-1) 1) t + 0 - g t)) =
          ∫ t in x₀..x, H t := by
        have hsub_uIcc : Set.uIcc x₀ x ⊆ Set.uIcc (-1) 1 := by
          rw [Set.uIcc_of_le hx.1, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
          exact Set.Icc_subset_Icc hx₀_Ioo.1.le hx_Ioo.2.le
        have hiu : IntervalIntegrable
            (fun t ↦ -b t * derivWithin u (Set.Icc (-1) 1) t + 0 - f t) volume x₀ x :=
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
            (((hb_cont.neg.mul hdu_Icc_cont).integrableOn_Icc.mono_set
              Set.Ioo_subset_Icc_self).sub (hf.integrable le_top) |>.congr_fun
              (fun t _ ↦ by simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]; ring)
              measurableSet_Ioo)).mono_set hsub_uIcc
        have hiv : IntervalIntegrable
            (fun t ↦ -b t * derivWithin v (Set.Icc (-1) 1) t + 0 - g t) volume x₀ x :=
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
            (((hb_cont.neg.mul hdv_Icc_cont).integrableOn_Icc.mono_set
              Set.Ioo_subset_Icc_self).sub (hg.integrable le_top) |>.congr_fun
              (fun t _ ↦ by simp only [Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]; ring)
              measurableSet_Ioo)).mono_set hsub_uIcc
        rw [← intervalIntegral.integral_sub hiu hiv]
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hx.1] at ht
        have ht_Ioo : t ∈ Set.Ioo (-1) 1 :=
          ⟨hx₀_Ioo.1.trans_le ht.1, ht.2.trans_lt hx_Ioo.2⟩
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2),
          derivWithin_of_mem_nhds (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)]
        dsimp only [H]
        ring
      linarith
    have hduv_pos : ∀ x ∈ Set.Ioo x₀ x₁, 0 < deriv u x - deriv v x := by
      intro x hx
      have hH_ii : IntervalIntegrable H volume x₀ x := by
        have hsub_uIcc : Set.uIcc x₀ x ⊆ Set.uIcc (-1) 1 := by
          rw [Set.uIcc_of_le hx.1.le, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
          exact Set.Icc_subset_Icc hx₀_Ioo.1.le (hx.2.trans hx₁_Ioo.2).le
        have h1 : IntervalIntegrable
            (fun t ↦ -b t * (derivWithin u (Set.Icc (-1) 1) t -
              derivWithin v (Set.Icc (-1) 1) t) - f t + g t) volume x₀ x :=
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)).mpr
            hH_Ioo_int).mono_set hsub_uIcc
        refine h1.congr fun t ht ↦ ?_
        have ht_uIcc := Set.uIoc_subset_uIcc ht
        rw [Set.uIcc_of_le hx.1.le] at ht_uIcc
        have ht_Ioo : t ∈ Set.Ioo (-1) 1 :=
          ⟨hx₀_Ioo.1.trans_le ht_uIcc.1, ht_uIcc.2.trans_lt (hx.2.trans hx₁_Ioo.2)⟩
        dsimp only [H]
        rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2),
          derivWithin_of_mem_nhds (Icc_mem_nhds ht_Ioo.1 ht_Ioo.2)]
      have hint_ge := intervalIntegral.integral_mono_on hx.1.le intervalIntegrable_const hH_ii
        fun t ht ↦ hH_ge t ⟨ht.1, ht.2.trans hx.2.le⟩
      rw [intervalIntegral.integral_const, smul_eq_mul,
        ← hflux_diff x ⟨hx.1.le, hx.2.le⟩] at hint_ge
      have hflux_pos : pLaplaceFlux p (deriv v x) < pLaplaceFlux p (deriv u x) := by
        have hmul : 0 < (x - x₀) * η := mul_pos (sub_pos.mpr hx.1) hη_pos
        linarith
      by_contra hle_dv
      push Not at hle_dv
      exact hflux_pos.not_ge ((strictMono_pLaplaceFlux (by linarith : 1 < p)).monotone
        (by linarith))
    have hIcc_x₀_x₁ : Set.Icc x₀ x₁ ⊆ Set.Icc (-1) 1 :=
      Set.Icc_subset_Icc hx₀_Ioo.1.le hx₁_Ioo.2.le
    have hdiff_cont : ContinuousOn (fun x ↦ u x - v x) (Set.Icc x₀ x₁) :=
      (hu_c1.continuousOn.sub hv_c1.continuousOn).mono hIcc_x₀_x₁
    have hdiff_deriv : ∀ x ∈ Set.Ioo x₀ x₁,
        HasDerivAt (fun t ↦ u t - v t) (deriv u x - deriv v x) x := fun x hx ↦ by
      have hx_Ioo : x ∈ Set.Ioo (-1) 1 :=
        ⟨hx₀_Ioo.1.trans hx.1, hx.2.trans hx₁_Ioo.2⟩
      exact (hu_sol.differentiableAt hb_cont continuousOn_const hf hx_Ioo).hasDerivAt.sub
        (hv_sol.differentiableAt hb_cont continuousOn_const hg hx_Ioo).hasDerivAt
    obtain ⟨ξ, hξ_Ioo, hξ_mvt⟩ :=
      exists_hasDerivAt_eq_slope (fun x ↦ u x - v x) (fun x ↦ deriv u x - deriv v x)
        hx₀_lt_x₁ hdiff_cont hdiff_deriv
    have hslope_pos : 0 < ((u x₁ - v x₁) - (u x₀ - v x₀)) / (x₁ - x₀) :=
      hξ_mvt ▸ hduv_pos ξ hξ_Ioo
    have hux₁_gt : v x₁ < u x₁ := by
      have hnum_pos : 0 < (u x₁ - v x₁) - (u x₀ - v x₀) :=
        (div_pos_iff_of_pos_right (sub_pos.mpr hx₀_lt_x₁)).mp hslope_pos
      linarith
    exact hux₁_gt.not_ge (hle_wcp x₁ (Set.Ioo_subset_Icc_self hx₁_Ioo))
  exact ⟨by rw [hdu_flux_deriv, neg_neg], hfg_eq, by rw [hdv_flux_deriv, neg_neg]⟩

/-! ### Two-sided strict comparison -/

/-- Two-sided strict comparison: under the Weak Comparison Principle for $\varphi \equiv 0$, if
$P_1$ contains both $(x_0 - \delta, x_0)$ and $(x_0, x_0 + \delta)$ for some $\delta > 0$, then
$u(x_0) < v(x_0)$, $x_0 \notin P_0$, and $(x_0 - \delta, x_0 + \delta) \subseteq P_1$. -/
theorem rem_two_sided_strict_comparison {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolution p b (fun _ _ ↦ 0) g v)
    {x₀ δ : ℝ} (hδ : 0 < δ)
    (hsub : Set.Ioo (x₀ - δ) x₀ ∪ Set.Ioo x₀ (x₀ + δ) ⊆ strictComparisonSet u v) :
    u x₀ < v x₀ ∧ x₀ ∉ coincidenceSet u v ∧
      Set.Ioo (x₀ - δ) (x₀ + δ) ⊆ strictComparisonSet u v := by
  have hm_mem : x₀ - δ / 2 ∈ strictComparisonSet u v :=
    hsub (Or.inl ⟨by linarith, by linarith⟩)
  have hp_mem : x₀ + δ / 2 ∈ strictComparisonSet u v :=
    hsub (Or.inr ⟨by linarith, by linarith⟩)
  obtain ⟨hm_Ioo, hm_lt⟩ := mem_strictComparisonSet_iff.mp hm_mem
  obtain ⟨hp_Ioo, hp_lt⟩ := mem_strictComparisonSet_iff.mp hp_mem
  have hshift := cor_interior_strong_comparison_shift hp hM hf hg hfg hu hv
    hm_Ioo.1 (by linarith) hp_Ioo.2 hm_lt hp_lt
  have hx₀_lt : u x₀ < v x₀ :=
    (hshift.2 x₀ ⟨by linarith, by linarith⟩).2
  have hx₀_Ioo : x₀ ∈ Set.Ioo (-1) 1 := ⟨by linarith [hm_Ioo.1], by linarith [hp_Ioo.2]⟩
  have hx₀_P1 : x₀ ∈ strictComparisonSet u v :=
    mem_strictComparisonSet_iff.mpr ⟨hx₀_Ioo, hx₀_lt⟩
  have hx₀_not_P0 : x₀ ∉ coincidenceSet u v :=
    Set.disjoint_left.mp (disjoint_coincidenceSet_strictComparisonSet u v).symm hx₀_P1
  refine ⟨hx₀_lt, hx₀_not_P0, fun x hx ↦ ?_⟩
  rcases lt_trichotomy x x₀ with hlt | rfl | hgt
  · exact hsub (Or.inl ⟨hx.1, hlt⟩)
  · exact hx₀_P1
  · exact hsub (Or.inr ⟨hgt, hx.2⟩)

/-! ### Refined interval characterization of the Strong Comparison Principle -/

private lemma eqOn_of_ae_eq_Ioo {f g : ℝ → ℝ} {a c : ℝ}
    (hae : f =ᵐ[volume.restrict (Set.Ioo a c)] g)
    (hf : ContinuousOn f (Set.Ioo a c)) (hg : ContinuousOn g (Set.Ioo a c)) :
    Set.EqOn f g (Set.Ioo a c) := by
  intro x hx
  by_contra hne
  have hnhds := Ioo_mem_nhds hx.1 hx.2
  have hev : {y : ℝ | f y ≠ g y} ∈ 𝓝 x :=
    ((hf.continuousAt hnhds).ne_iff_eventually_ne (hg.continuousAt hnhds)).mp hne
  have hpos : 0 < volume (Set.Ioo a c ∩ {y : ℝ | f y ≠ g y}) :=
    Measure.measure_pos_of_mem_nhds (μ := volume) (Filter.inter_mem hnhds hev)
  have hae0 : volume (Set.Ioo a c ∩ {y : ℝ | f y ≠ g y}) = 0 := by
    have h0 := (ae_restrict_iff' measurableSet_Ioo).mp hae
    rw [ae_iff] at h0
    convert h0 using 2
    ext y
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ne_eq, not_imp]
  exact hpos.ne' hae0

/-- Empty-$P_1$ case of the interval Strong Comparison Principle: in the situation of the Weak
Comparison Principle for $\varphi \equiv 0$, if $P_1 = \emptyset$, then $P_0 = (-1, 1)$, $u = v$
on $[-1, 1]$, and $f = g$ almost everywhere on $(-1, 1)$. -/
theorem prop_interval_scp_empty {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolution p b (fun _ _ ↦ 0) g v)
    (hleft : u (-1) ≤ v (-1)) (hright : u 1 ≤ v 1)
    (hempty : strictComparisonSet u v = ∅) :
    coincidenceSet u v = Set.Ioo (-1) 1 ∧
      (∀ x ∈ Set.Icc (-1) 1, u x = v x) ∧
      f =ᵐ[volume.restrict (Set.Ioo (-1) 1)] g := by
  have hle : ∀ x ∈ Set.Icc (-1) 1, u x ≤ v x :=
    prop_weak_comparison hp hM hf hg hfg hu hv hleft hright
  have hP0 : coincidenceSet u v = Set.Ioo (-1) 1 := by
    have hunion := coincidenceSet_union_strictComparisonSet_of_le
      fun x hx ↦ hle x (Set.Ioo_subset_Icc_self hx)
    rwa [hempty, Set.union_empty] at hunion
  obtain ⟨hm1, hp1, hfg_ae⟩ :=
    (cor_interior_strong_comparison_b hp hM hf hg hfg hu hv hleft hright).mp hempty
  refine ⟨hP0, fun x hx ↦ ?_, hfg_ae⟩
  rcases hx.1.eq_or_lt with rfl | hgt
  · exact hm1
  · rcases hx.2.eq_or_lt with rfl | hlt
    · exact hp1
    · have hx_P0 : x ∈ coincidenceSet u v := hP0 ▸ ⟨hgt, hlt⟩
      exact (mem_coincidenceSet_iff.mp hx_P0).2

/-- Pointwise source equality in the empty-$P_1$ case of the interval Strong Comparison Principle
when $f$ and $g$ are continuous on $(-1, 1)$. -/
theorem prop_interval_scp_empty_of_continuousOn {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolution p b (fun _ _ ↦ 0) g v)
    (hleft : u (-1) ≤ v (-1)) (hright : u 1 ≤ v 1)
    (hempty : strictComparisonSet u v = ∅)
    (hf_cont : ContinuousOn f (Set.Ioo (-1) 1)) (hg_cont : ContinuousOn g (Set.Ioo (-1) 1)) :
    ∀ x ∈ Set.Ioo (-1) 1, f x = g x :=
  eqOn_of_ae_eq_Ioo
    (prop_interval_scp_empty hp hM hf hg hfg hu hv hleft hright hempty).2.2 hf_cont hg_cont

private lemma interval_scp_left_endpoint_law {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolution p b (fun _ _ ↦ 0) g v)
    (hleft : u (-1) ≤ v (-1)) (hright : u 1 ≤ v 1)
    {a_neg a_pos : ℝ} (ha_lt : a_neg < a_pos) (ha_pos : a_pos ≤ 1)
    (hP1_eq : strictComparisonSet u v = Set.Ioo a_neg a_pos)
    (ha_neg : -1 < a_neg) :
    (∀ x ∈ Set.Ioc (-1) a_neg, u x = v x) ∧
      f =ᵐ[volume.restrict (Set.Ioc (-1) a_neg)] g ∧
      deriv u a_neg = 0 ∧ deriv v a_neg = 0 := by
  have hle : ∀ x ∈ Set.Icc (-1) 1, u x ≤ v x :=
    prop_weak_comparison hp hM hf hg hfg hu hv hleft hright
  have ha_neg_Ioo : a_neg ∈ Set.Ioo (-1) 1 := ⟨ha_neg, ha_lt.trans_le ha_pos⟩
  have hnot_P1 : a_neg ∉ strictComparisonSet u v := by
    rw [hP1_eq]
    exact fun h ↦ h.1.false
  have hu_eq_v_aneg : u a_neg = v a_neg := by
    refine le_antisymm (hle a_neg (Set.Ioo_subset_Icc_self ha_neg_Ioo)) ?_
    by_contra hlt
    push Not at hlt
    exact hnot_P1 (mem_strictComparisonSet_iff.mpr ⟨ha_neg_Ioo, hlt⟩)
  have ha_neg_P0 : a_neg ∈ coincidenceSet u v :=
    mem_coincidenceSet_iff.mpr ⟨ha_neg_Ioo, hu_eq_v_aneg⟩
  have ha_neg_cl : a_neg ∈ closure (strictComparisonSet u v) := by
    rw [hP1_eq, closure_Ioo ha_lt.ne]
    exact Set.left_mem_Icc.mpr ha_lt.le
  have hδ : ∃ δ > 0,
      Set.Ioo (a_neg - δ) a_neg ⊆ strictComparisonSet u v ∨
        Set.Ioo a_neg (a_neg + δ) ⊆ strictComparisonSet u v :=
    ⟨a_pos - a_neg, sub_pos.mpr ha_lt, Or.inr (by
      rw [show a_neg + (a_pos - a_neg) = a_pos by ring, hP1_eq])⟩
  obtain ⟨_, hdu0, hdv0⟩ := lem_weak_comp_at_meeting_point hp hM hf hg hfg hu hv hleft hright
    ⟨ha_neg_P0, ha_neg_cl⟩ hδ
  have heq_Ioc : ∀ x ∈ Set.Ioc (-1) a_neg, u x = v x := fun x hx ↦ by
    have hx_Ioo : x ∈ Set.Ioo (-1) 1 := ⟨hx.1, hx.2.trans_lt (ha_lt.trans_le ha_pos)⟩
    have hx_not_P1 : x ∉ strictComparisonSet u v := by
      rw [hP1_eq]
      exact fun h ↦ (hx.2.trans_lt h.1).false
    refine le_antisymm (hle x (Set.Ioo_subset_Icc_self hx_Ioo)) ?_
    by_contra hlt
    push Not at hlt
    exact hx_not_P1 (mem_strictComparisonSet_iff.mpr ⟨hx_Ioo, hlt⟩)
  have hIoo_sub : Set.Ioo (-1) a_neg ⊆ Set.Ioo (-1) 1 :=
    Set.Ioo_subset_Ioo le_rfl (ha_lt.trans_le ha_pos).le
  have hae_Ioo : f =ᵐ[volume.restrict (Set.Ioo (-1) a_neg)] g :=
    ((isWeakSolution_iff.mp hu).mono_Icc le_rfl ha_neg
      (ha_lt.trans_le ha_pos).le).source_ae_eq_of_eqOn
      ((isWeakSolution_iff.mp hv).mono_Icc le_rfl ha_neg (ha_lt.trans_le ha_pos).le)
      (hf.mono_measure (Measure.restrict_mono hIoo_sub le_rfl))
      (hg.mono_measure (Measure.restrict_mono hIoo_sub le_rfl))
      fun x hx ↦ heq_Ioc x ⟨hx.1, hx.2.le⟩
  have hae_Ioc : f =ᵐ[volume.restrict (Set.Ioc (-1) a_neg)] g := by
    have hsplit : Set.Ioc (-1) a_neg = Set.Ioo (-1) a_neg ∪ {a_neg} :=
      (Set.Ioo_union_right ha_neg).symm
    rw [hsplit, Measure.restrict_union (Set.disjoint_singleton_right.mpr (by simp))
      (measurableSet_singleton a_neg), Measure.restrict_singleton, Real.volume_singleton,
      zero_smul, add_zero]
    exact hae_Ioo
  exact ⟨heq_Ioc, hae_Ioc, hdu0, hdv0⟩

private lemma interval_scp_right_endpoint_law {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolution p b (fun _ _ ↦ 0) g v)
    (hleft : u (-1) ≤ v (-1)) (hright : u 1 ≤ v 1)
    {a_neg a_pos : ℝ} (ha_neg : -1 ≤ a_neg) (ha_lt : a_neg < a_pos)
    (hP1_eq : strictComparisonSet u v = Set.Ioo a_neg a_pos)
    (ha_pos : a_pos < 1) :
    (∀ x ∈ Set.Ico a_pos 1, u x = v x) ∧
      f =ᵐ[volume.restrict (Set.Ico a_pos 1)] g ∧
      deriv u a_pos = 0 ∧ deriv v a_pos = 0 := by
  have hle : ∀ x ∈ Set.Icc (-1) 1, u x ≤ v x :=
    prop_weak_comparison hp hM hf hg hfg hu hv hleft hright
  have ha_pos_Ioo : a_pos ∈ Set.Ioo (-1) 1 := ⟨ha_neg.trans_lt ha_lt, ha_pos⟩
  have hnot_P1 : a_pos ∉ strictComparisonSet u v := by
    rw [hP1_eq]
    exact fun h ↦ h.2.false
  have hu_eq_v_apos : u a_pos = v a_pos := by
    refine le_antisymm (hle a_pos (Set.Ioo_subset_Icc_self ha_pos_Ioo)) ?_
    by_contra hlt
    push Not at hlt
    exact hnot_P1 (mem_strictComparisonSet_iff.mpr ⟨ha_pos_Ioo, hlt⟩)
  have ha_pos_P0 : a_pos ∈ coincidenceSet u v :=
    mem_coincidenceSet_iff.mpr ⟨ha_pos_Ioo, hu_eq_v_apos⟩
  have ha_pos_cl : a_pos ∈ closure (strictComparisonSet u v) := by
    rw [hP1_eq, closure_Ioo ha_lt.ne]
    exact Set.right_mem_Icc.mpr ha_lt.le
  have hδ : ∃ δ > 0,
      Set.Ioo (a_pos - δ) a_pos ⊆ strictComparisonSet u v ∨
        Set.Ioo a_pos (a_pos + δ) ⊆ strictComparisonSet u v :=
    ⟨a_pos - a_neg, sub_pos.mpr ha_lt, Or.inl (by
      rw [show a_pos - (a_pos - a_neg) = a_neg by ring, hP1_eq])⟩
  obtain ⟨_, hdu0, hdv0⟩ := lem_weak_comp_at_meeting_point hp hM hf hg hfg hu hv hleft hright
    ⟨ha_pos_P0, ha_pos_cl⟩ hδ
  have heq_Ico : ∀ x ∈ Set.Ico a_pos 1, u x = v x := fun x hx ↦ by
    have hx_Ioo : x ∈ Set.Ioo (-1) 1 := ⟨(ha_neg.trans_lt ha_lt).trans_le hx.1, hx.2⟩
    have hx_not_P1 : x ∉ strictComparisonSet u v := by
      rw [hP1_eq]
      exact fun h ↦ (h.2.trans_le hx.1).false
    refine le_antisymm (hle x (Set.Ioo_subset_Icc_self hx_Ioo)) ?_
    by_contra hlt
    push Not at hlt
    exact hx_not_P1 (mem_strictComparisonSet_iff.mpr ⟨hx_Ioo, hlt⟩)
  have hIoo_sub : Set.Ioo a_pos 1 ⊆ Set.Ioo (-1) 1 :=
    Set.Ioo_subset_Ioo (ha_neg.trans_lt ha_lt).le le_rfl
  have hae_Ioo : f =ᵐ[volume.restrict (Set.Ioo a_pos 1)] g :=
    ((isWeakSolution_iff.mp hu).mono_Icc (ha_neg.trans_lt ha_lt).le
      ha_pos le_rfl).source_ae_eq_of_eqOn
      ((isWeakSolution_iff.mp hv).mono_Icc (ha_neg.trans_lt ha_lt).le ha_pos le_rfl)
      (hf.mono_measure (Measure.restrict_mono hIoo_sub le_rfl))
      (hg.mono_measure (Measure.restrict_mono hIoo_sub le_rfl))
      fun x hx ↦ heq_Ico x ⟨hx.1.le, hx.2⟩
  have hae_Ico : f =ᵐ[volume.restrict (Set.Ico a_pos 1)] g := by
    have hsplit : Set.Ico a_pos 1 = {a_pos} ∪ Set.Ioo a_pos 1 :=
      (Set.Ioo_union_left ha_pos).symm.trans (Set.union_comm _ _)
    rw [hsplit, Measure.restrict_union (Set.disjoint_singleton_left.mpr (by simp))
      measurableSet_Ioo, Measure.restrict_singleton, Real.volume_singleton,
      zero_smul, zero_add]
    exact hae_Ioo
  exact ⟨heq_Ico, hae_Ico, hdu0, hdv0⟩

/-- Nonempty-$P_1$ case of the interval Strong Comparison Principle: in the situation of the Weak
Comparison Principle for $\varphi \equiv 0$, if $P_1 \ne \emptyset$, then $P_1 = (a_{-1}, a_1)$ for
unique endpoints $-1 \le a_{-1} < a_1 \le 1$, satisfying both sharp endpoint laws (when
$-1 < a_{-1}$ or $a_1 < 1$, $u = v$ and $f = g$ a.e. up to the boundary and $u' = v' = 0$ at that
endpoint) and the three-possibility disjunction. -/
theorem prop_interval_scp_nonempty {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolution p b (fun _ _ ↦ 0) g v)
    (hleft : u (-1) ≤ v (-1)) (hright : u 1 ≤ v 1)
    (hP1 : (strictComparisonSet u v).Nonempty) :
    ∃ a_neg a_pos : ℝ,
      -1 ≤ a_neg ∧ a_neg < a_pos ∧ a_pos ≤ 1 ∧
      strictComparisonSet u v = Set.Ioo a_neg a_pos ∧
      (∀ c d : ℝ, c < d → strictComparisonSet u v = Set.Ioo c d → c = a_neg ∧ d = a_pos) ∧
      (-1 < a_neg →
        (∀ x ∈ Set.Ioc (-1) a_neg, u x = v x) ∧
        f =ᵐ[volume.restrict (Set.Ioc (-1) a_neg)] g ∧
        deriv u a_neg = 0 ∧ deriv v a_neg = 0) ∧
      (a_pos < 1 →
        (∀ x ∈ Set.Ico a_pos 1, u x = v x) ∧
        f =ᵐ[volume.restrict (Set.Ico a_pos 1)] g ∧
        deriv u a_pos = 0 ∧ deriv v a_pos = 0) ∧
      ((strictComparisonSet u v = Set.Ioo (-1) 1 ∧ ∀ x ∈ Set.Ioo (-1) 1, u x < v x) ∨
        (-1 < a_neg ∧
          (∀ x ∈ Set.Ioc (-1) a_neg, u x = v x) ∧
          f =ᵐ[volume.restrict (Set.Ioc (-1) a_neg)] g ∧
          deriv u a_neg = 0 ∧ deriv v a_neg = 0) ∨
        (a_pos < 1 ∧
          (∀ x ∈ Set.Ico a_pos 1, u x = v x) ∧
          f =ᵐ[volume.restrict (Set.Ico a_pos 1)] g ∧
          deriv u a_pos = 0 ∧ deriv v a_pos = 0)) := by
  obtain ⟨_, _, _, _, a_neg, a_pos, ha_neg_ge, ha_lt, ha_pos_le, hP1_eq⟩ :=
    cor_interior_strong_comparison_a hp hM hf hg hfg hu hv hP1
  have huniq : ∀ c d : ℝ, c < d → strictComparisonSet u v = Set.Ioo c d →
      c = a_neg ∧ d = a_pos := by
    intro c d hcd hcd_eq
    rw [hP1_eq] at hcd_eq
    have hcl := congrArg closure hcd_eq
    rw [closure_Ioo ha_lt.ne, closure_Ioo hcd.ne] at hcl
    have hcl' := (Set.Icc_eq_Icc_iff ha_lt.le).mp hcl
    exact ⟨hcl'.1.symm, hcl'.2.symm⟩
  have hleft_law := interval_scp_left_endpoint_law hp hM hf hg hfg hu hv hleft hright
    ha_lt ha_pos_le hP1_eq
  have hright_law := interval_scp_right_endpoint_law hp hM hf hg hfg hu hv hleft hright
    ha_neg_ge ha_lt hP1_eq
  refine ⟨a_neg, a_pos, ha_neg_ge, ha_lt, ha_pos_le, hP1_eq, huniq, hleft_law, hright_law, ?_⟩
  rcases ha_neg_ge.eq_or_lt with rfl | ha_neg_gt
  · rcases ha_pos_le.eq_or_lt with rfl | ha_pos_lt
    · refine Or.inl ⟨hP1_eq, fun x hx ↦ ?_⟩
      have hx_P1 : x ∈ strictComparisonSet u v := hP1_eq ▸ hx
      exact (mem_strictComparisonSet_iff.mp hx_P1).2
    · exact Or.inr (Or.inr ⟨ha_pos_lt, hright_law ha_pos_lt⟩)
  · exact Or.inr (Or.inl ⟨ha_neg_gt, hleft_law ha_neg_gt⟩)

/-- Pointwise source equality on $(-1, a_{-1}]$ and $[a_1, 1)$ in the nonempty-$P_1$ case of the
interval Strong Comparison Principle when $f$ and $g$ are continuous on $(-1, 1)$, combining
almost-everywhere equality on the interior with `cor_vanishing_drift_flux_deriv_eq_at_meeting_point`
at the meeting points $a_{-1}, a_1$. -/
theorem prop_interval_scp_nonempty_of_continuousOn {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolution p b (fun _ _ ↦ 0) g v)
    (hleft : u (-1) ≤ v (-1)) (hright : u 1 ≤ v 1)
    {a_neg a_pos : ℝ} (ha_neg_ge : -1 ≤ a_neg) (ha_lt : a_neg < a_pos) (ha_pos_le : a_pos ≤ 1)
    (hP1_eq : strictComparisonSet u v = Set.Ioo a_neg a_pos)
    (hf_cont : ContinuousOn f (Set.Ioo (-1) 1)) (hg_cont : ContinuousOn g (Set.Ioo (-1) 1)) :
    (-1 < a_neg → ∀ x ∈ Set.Ioc (-1) a_neg, f x = g x) ∧
      (a_pos < 1 → ∀ x ∈ Set.Ico a_pos 1, f x = g x) := by
  have hle : ∀ x ∈ Set.Icc (-1) 1, u x ≤ v x :=
    prop_weak_comparison hp hM hf hg hfg hu hv hleft hright
  refine ⟨fun ha_neg x hx ↦ ?_, fun ha_pos x hx ↦ ?_⟩
  · obtain ⟨_, hae_Ioc, _, _⟩ := interval_scp_left_endpoint_law hp hM hf hg hfg hu hv hleft hright
      ha_lt ha_pos_le hP1_eq ha_neg
    rcases hx.2.eq_or_lt with hxa | hlt
    · rw [hxa]
      have hx_Ioo : a_neg ∈ Set.Ioo (-1) 1 := ⟨ha_neg, ha_lt.trans_le ha_pos_le⟩
      have hx_not_P1 : a_neg ∉ strictComparisonSet u v := by
        rw [hP1_eq]
        exact fun h ↦ h.1.false
      have hux_eq : u a_neg = v a_neg := by
        refine le_antisymm (hle a_neg (Set.Ioo_subset_Icc_self hx_Ioo)) ?_
        by_contra hlt'
        push Not at hlt'
        exact hx_not_P1 (mem_strictComparisonSet_iff.mpr ⟨hx_Ioo, hlt'⟩)
      have hx_cl : a_neg ∈ closure (strictComparisonSet u v) := by
        rw [hP1_eq, closure_Ioo ha_lt.ne]
        exact Set.left_mem_Icc.mpr ha_lt.le
      have hδ : ∃ δ > 0,
          Set.Ioo (a_neg - δ) a_neg ⊆ strictComparisonSet u v ∨
            Set.Ioo a_neg (a_neg + δ) ⊆ strictComparisonSet u v :=
        ⟨a_pos - a_neg, sub_pos.mpr ha_lt, Or.inr (by
          rw [show a_neg + (a_pos - a_neg) = a_pos by ring, hP1_eq])⟩
      exact (cor_vanishing_drift_flux_deriv_eq_at_meeting_point hp hM hf hg hfg hu hv hleft hright
        ⟨mem_coincidenceSet_iff.mpr ⟨hx_Ioo, hux_eq⟩, hx_cl⟩ hδ
        (hf_cont.continuousAt (Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2))
        (hg_cont.continuousAt (Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2))).2.1
    · have hsub_Ioo : Set.Ioo (-1) a_neg ⊆ Set.Ioo (-1) 1 :=
        Set.Ioo_subset_Ioo le_rfl (ha_lt.trans_le ha_pos_le).le
      have hae_Ioo : f =ᵐ[volume.restrict (Set.Ioo (-1) a_neg)] g :=
        ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hae_Ioc
      exact eqOn_of_ae_eq_Ioo hae_Ioo (hf_cont.mono hsub_Ioo) (hg_cont.mono hsub_Ioo) ⟨hx.1, hlt⟩
  · obtain ⟨_, hae_Ico, _, _⟩ := interval_scp_right_endpoint_law hp hM hf hg hfg hu hv hleft hright
      ha_neg_ge ha_lt hP1_eq ha_pos
    rcases hx.1.eq_or_lt with hxa | hgt
    · rw [← hxa]
      have hx_Ioo : a_pos ∈ Set.Ioo (-1) 1 := ⟨ha_neg_ge.trans_lt ha_lt, ha_pos⟩
      have hx_not_P1 : a_pos ∉ strictComparisonSet u v := by
        rw [hP1_eq]
        exact fun h ↦ h.2.false
      have hux_eq : u a_pos = v a_pos := by
        refine le_antisymm (hle a_pos (Set.Ioo_subset_Icc_self hx_Ioo)) ?_
        by_contra hlt'
        push Not at hlt'
        exact hx_not_P1 (mem_strictComparisonSet_iff.mpr ⟨hx_Ioo, hlt'⟩)
      have hx_cl : a_pos ∈ closure (strictComparisonSet u v) := by
        rw [hP1_eq, closure_Ioo ha_lt.ne]
        exact Set.right_mem_Icc.mpr ha_lt.le
      have hδ : ∃ δ > 0,
          Set.Ioo (a_pos - δ) a_pos ⊆ strictComparisonSet u v ∨
            Set.Ioo a_pos (a_pos + δ) ⊆ strictComparisonSet u v :=
        ⟨a_pos - a_neg, sub_pos.mpr ha_lt, Or.inl (by
          rw [show a_pos - (a_pos - a_neg) = a_neg by ring, hP1_eq])⟩
      exact (cor_vanishing_drift_flux_deriv_eq_at_meeting_point hp hM hf hg hfg hu hv hleft hright
        ⟨mem_coincidenceSet_iff.mpr ⟨hx_Ioo, hux_eq⟩, hx_cl⟩ hδ
        (hf_cont.continuousAt (Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2))
        (hg_cont.continuousAt (Ioo_mem_nhds hx_Ioo.1 hx_Ioo.2))).2.1
    · have hsub_Ioo : Set.Ioo a_pos 1 ⊆ Set.Ioo (-1) 1 :=
        Set.Ioo_subset_Ioo (ha_neg_ge.trans_lt ha_lt).le le_rfl
      have hae_Ioo : f =ᵐ[volume.restrict (Set.Ioo a_pos 1)] g :=
        ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ico_self hae_Ico
      exact eqOn_of_ae_eq_Ioo hae_Ioo (hf_cont.mono hsub_Ioo) (hg_cont.mono hsub_Ioo) ⟨hgt, hx.2⟩

/-- Refined interval characterization of the Strong Comparison Principle: in the situation of the
Weak Comparison Principle for $\varphi \equiv 0$, $P_1 = \{x \in (-1, 1) \mid u(x) < v(x)\}$ is an
open interval in $\mathbb{R}$; either $P_1 = \emptyset$ (so $P_0 = (-1, 1)$, $u = v$ on $[-1, 1]$,
and $f = g$ a.e. on $(-1, 1)$), or $P_1 = (a_{-1}, a_1)$ with $-1 \le a_{-1} < a_1 \le 1$,
satisfying the sharp endpoint coincidence and zero-drift laws and the three-possibility
classification. -/
theorem prop_interval_scp {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0))
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolution p b (fun _ _ ↦ 0) g v)
    (hleft : u (-1) ≤ v (-1)) (hright : u 1 ≤ v 1) :
    IsOpen (strictComparisonSet u v) ∧
      Set.OrdConnected (strictComparisonSet u v) ∧
      ((strictComparisonSet u v = ∅ ∧
          coincidenceSet u v = Set.Ioo (-1) 1 ∧
          (∀ x ∈ Set.Icc (-1) 1, u x = v x) ∧
          f =ᵐ[volume.restrict (Set.Ioo (-1) 1)] g) ∨
        ∃ a_neg a_pos : ℝ,
          -1 ≤ a_neg ∧ a_neg < a_pos ∧ a_pos ≤ 1 ∧
          strictComparisonSet u v = Set.Ioo a_neg a_pos ∧
          (-1 < a_neg →
            (∀ x ∈ Set.Ioc (-1) a_neg, u x = v x) ∧
            f =ᵐ[volume.restrict (Set.Ioc (-1) a_neg)] g ∧
            deriv u a_neg = 0 ∧ deriv v a_neg = 0) ∧
          (a_pos < 1 →
            (∀ x ∈ Set.Ico a_pos 1, u x = v x) ∧
            f =ᵐ[volume.restrict (Set.Ico a_pos 1)] g ∧
            deriv u a_pos = 0 ∧ deriv v a_pos = 0) ∧
          ((strictComparisonSet u v = Set.Ioo (-1) 1 ∧ ∀ x ∈ Set.Ioo (-1) 1, u x < v x) ∨
            (-1 < a_neg ∧
              (∀ x ∈ Set.Ioc (-1) a_neg, u x = v x) ∧
              f =ᵐ[volume.restrict (Set.Ioc (-1) a_neg)] g ∧
              deriv u a_neg = 0 ∧ deriv v a_neg = 0) ∨
            (a_pos < 1 ∧
              (∀ x ∈ Set.Ico a_pos 1, u x = v x) ∧
              f =ᵐ[volume.restrict (Set.Ico a_pos 1)] g ∧
              deriv u a_pos = 0 ∧ deriv v a_pos = 0))) := by
  rcases Set.eq_empty_or_nonempty (strictComparisonSet u v) with hempty | hP1
  · refine ⟨by simp [hempty], by rw [hempty]; exact Set.ordConnected_empty, Or.inl ⟨hempty, ?_⟩⟩
    exact prop_interval_scp_empty hp hM hf hg hfg hu hv hleft hright hempty
  · obtain ⟨_, _, hopen, hord, _⟩ :=
      cor_interior_strong_comparison_a hp hM hf hg hfg hu hv hP1
    obtain ⟨a_neg, a_pos, ha_neg, ha_lt, ha_pos, hP1_eq, _, hleft_law, hright_law, htri⟩ :=
      prop_interval_scp_nonempty hp hM hf hg hfg hu hv hleft hright hP1
    exact ⟨hopen, hord, Or.inr ⟨a_neg, a_pos, ha_neg, ha_lt, ha_pos, hP1_eq,
      hleft_law, hright_law, htri⟩⟩

end Papers.arxiv_2202_00106
