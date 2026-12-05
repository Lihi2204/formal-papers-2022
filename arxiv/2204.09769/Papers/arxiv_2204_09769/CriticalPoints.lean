module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongyang Deng, Tsung-wei Hu, Ming-Jun Lai,
   "The Harmonic GBC Function Map is a Bijection if the Target Domain is Convex",
   arXiv:2204.09769, https://arxiv.org/abs/2204.09769. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Papers.arxiv_2204_09769.BoundaryAndSurjectivity
public import TauCeti.Analysis.Complex.Conformal.SimplyConnected

import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import TauCeti.Analysis.Complex.LocalNormalForm
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-!
# Critical Sets, Level Curves, and Local Multi-Branch Structure

Definitions of the critical set `C(u)`, level set `Γ_u(a)`, and boundary local extremum sets
`Max_u` and `Min_u` of a planar function, together with repaired `Lemma \ref{isozero}`
(discreteness of `C(u)` in `Ω` and finiteness on every compact subset `K ⊆ Ω`) and
`Lemma \ref{Property2}` (local biholomorphic normal form `u(z) - u(a) = Re((e z)^n)` with `n ≥ 2`,
`2n` level rays meeting at angle `π / n`, and absence of closed Jordan loops in `Γ_u(a)` on simply
connected domains).

## Main declarations

* `Papers.«arxiv-2204.09769».criticalSet`, `Papers.«arxiv-2204.09769».levelSet`,
  `Papers.«arxiv-2204.09769».boundaryLocalMaxSet`,
  `Papers.«arxiv-2204.09769».boundaryLocalMinSet`: critical set, level set, and boundary local
  extremum sets of a planar function.
* `Papers.«arxiv-2204.09769».isDiscrete_criticalSet_of_harmonicOnNhd`,
  `Papers.«arxiv-2204.09769».finite_criticalSet_inter_of_isCompact`: repaired `Lemma \ref{isozero}`
  (discreteness in `Ω` and finiteness on every compact subset `K ⊆ Ω`).
* `Papers.«arxiv-2204.09769».exists_level_branches_of_mem_criticalSet`,
  `Papers.«arxiv-2204.09769».not_exists_isJordanCurve_subset_levelSet`: `Lemma \ref{Property2}`
  (`π / n` branch spacing at critical points and loop exclusion on simply connected domains).

## Source correspondence

* `DHLpaper.tex` (`arXiv:2204.09769v1`):
  - Definition 2.6 (`lines 439-444`): `criticalSet`.
  - Amended Lemma 2.7 (`lines 448-451`):
    `isDiscrete_criticalSet_of_harmonicOnNhd`, `finite_criticalSet_inter_of_isCompact`.
  - Level set definition (`line 474`): `levelSet`.
  - Lemma 2.8 (`lines 477-483`):
    `exists_level_branches_of_mem_criticalSet`, `not_exists_isJordanCurve_subset_levelSet`.
  - Definition 2.9 (`lines 503-512`): `boundaryLocalMaxSet`, `boundaryLocalMinSet`.

## Formalization notes

* Lemma 2.7 (`lines 448-451`) claims `C(u)` is empty or finite for an arbitrary non-constant
  harmonic function; even on a bounded convex Jordan domain with `u ∈ C⁰(cl Ω)` (such as
  `ball (0 : ℂ) 1`), `C(u)` can be countably infinite accumulating at `∂Ω`. Here it is amended to
  discreteness in `Ω` and finiteness on every compact subset `K ⊆ Ω`. See
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2204_09769

open Complex Filter InnerProductSpace Metric Real Set TauCeti Topology

section CriticalAndLevelSets

/-- The **critical set** `C(u) = {z ∈ Ω | ∇u(z) = 0}` of `u : ℂ → ℝ` on `Ω ⊆ ℂ`. -/
def criticalSet (u : ℂ → ℝ) (Ω : Set ℂ) : Set ℂ :=
  {z ∈ Ω | fderiv ℝ u z = 0}

/-- Definitional unfolding of `criticalSet`. -/
theorem criticalSet_def (u : ℂ → ℝ) (Ω : Set ℂ) :
    criticalSet u Ω = {z ∈ Ω | fderiv ℝ u z = 0} := by rfl

/-- Membership criterion for `criticalSet`. -/
@[simp]
theorem mem_criticalSet_iff {u : ℂ → ℝ} {Ω : Set ℂ} {z : ℂ} :
    z ∈ criticalSet u Ω ↔ z ∈ Ω ∧ fderiv ℝ u z = 0 := by rfl

@[simp]
theorem criticalSet_neg (u : ℂ → ℝ) (Ω : Set ℂ) :
    criticalSet (-u) Ω = criticalSet u Ω := by
  ext z
  simp [criticalSet_def, fderiv_neg]

/-- The **level set** `Γ_u(a) = {z ∈ Ω | u z = u a}` of `u : ℂ → ℝ` on `Ω ⊆ ℂ` at `a`. -/
def levelSet (u : ℂ → ℝ) (Ω : Set ℂ) (a : ℂ) : Set ℂ :=
  {z ∈ Ω | u z = u a}

/-- Definitional unfolding of `levelSet`. -/
theorem levelSet_def (u : ℂ → ℝ) (Ω : Set ℂ) (a : ℂ) :
    levelSet u Ω a = {z ∈ Ω | u z = u a} := by rfl

/-- Membership criterion for `levelSet`. -/
@[simp]
theorem mem_levelSet_iff {u : ℂ → ℝ} {Ω : Set ℂ} {a z : ℂ} :
    z ∈ levelSet u Ω a ↔ z ∈ Ω ∧ u z = u a := by rfl

/-- The **boundary local maximum set** `Max_u = {z ∈ ∂Ω | u has a local maximum at z in cl Ω}`. -/
def boundaryLocalMaxSet (u : ℂ → ℝ) (Ω : Set ℂ) : Set ℂ :=
  {z ∈ frontier Ω | IsLocalMaxOn u (closure Ω) z}

/-- Definitional unfolding of `boundaryLocalMaxSet`. -/
theorem boundaryLocalMaxSet_def (u : ℂ → ℝ) (Ω : Set ℂ) :
    boundaryLocalMaxSet u Ω = {z ∈ frontier Ω | IsLocalMaxOn u (closure Ω) z} := by rfl

/-- Membership criterion for `boundaryLocalMaxSet`. -/
@[simp]
theorem mem_boundaryLocalMaxSet_iff {u : ℂ → ℝ} {Ω : Set ℂ} {z : ℂ} :
    z ∈ boundaryLocalMaxSet u Ω ↔ z ∈ frontier Ω ∧ IsLocalMaxOn u (closure Ω) z := by rfl

/-- The **boundary local minimum set** `Min_u = {z ∈ ∂Ω | u has a local minimum at z in cl Ω}`. -/
def boundaryLocalMinSet (u : ℂ → ℝ) (Ω : Set ℂ) : Set ℂ :=
  {z ∈ frontier Ω | IsLocalMinOn u (closure Ω) z}

/-- Definitional unfolding of `boundaryLocalMinSet`. -/
theorem boundaryLocalMinSet_def (u : ℂ → ℝ) (Ω : Set ℂ) :
    boundaryLocalMinSet u Ω = {z ∈ frontier Ω | IsLocalMinOn u (closure Ω) z} := by rfl

/-- Membership criterion for `boundaryLocalMinSet`. -/
@[simp]
theorem mem_boundaryLocalMinSet_iff {u : ℂ → ℝ} {Ω : Set ℂ} {z : ℂ} :
    z ∈ boundaryLocalMinSet u Ω ↔ z ∈ frontier Ω ∧ IsLocalMinOn u (closure Ω) z := by rfl

/-- `boundaryLocalMinSet u Ω` coincides with `boundaryLocalMaxSet (-u) Ω`. -/
theorem boundaryLocalMinSet_eq_boundaryLocalMaxSet_neg (u : ℂ → ℝ) (Ω : Set ℂ) :
    boundaryLocalMinSet u Ω = boundaryLocalMaxSet (-u) Ω := by
  ext z
  simp [boundaryLocalMinSet_def, boundaryLocalMaxSet_def, IsLocalMinOn, IsLocalMaxOn,
    IsMinFilter, IsMaxFilter]

private lemma deriv_eq_zero_iff_fderiv_re_eq_zero {g : ℂ → ℂ} {u : ℂ → ℝ} {z : ℂ}
    (hg : DifferentiableAt ℂ g z) (hre : (fun w ↦ (g w).re) =ᶠ[𝓝 z] u) :
    deriv g z = 0 ↔ fderiv ℝ u z = 0 := by
  have h1 : fderiv ℝ u z 1 = (deriv g z).re := by
    have hdf : fderiv ℝ u z = fderiv ℝ (Complex.reCLM ∘ g) z := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      exact hre.symm
    rw [hdf, (Complex.reCLM.hasFDerivAt.comp z (hg.hasFDerivAt.restrictScalars ℝ)).fderiv]
    simp [ContinuousLinearMap.comp_apply]
  have hI : fderiv ℝ u z Complex.I = -(deriv g z).im := by
    have hdf : fderiv ℝ u z = fderiv ℝ (Complex.reCLM ∘ g) z := by
      refine Filter.EventuallyEq.fderiv_eq ?_
      exact hre.symm
    rw [hdf, (Complex.reCLM.hasFDerivAt.comp z (hg.hasFDerivAt.restrictScalars ℝ)).fderiv]
    simp [ContinuousLinearMap.comp_apply, smul_eq_mul]
  constructor
  · intro hd
    ext v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I :=
      Complex.ext (by simp [Complex.real_smul]) (by simp [Complex.real_smul])
    rw [hv, map_add, map_smul, map_smul, h1, hI, hd]
    simp
  · intro hf
    apply Complex.ext
    · rw [← h1, hf]; rfl
    · have h0 : -(deriv g z).im = 0 := by rw [← hI, hf]; rfl
      simp only [Complex.zero_im]
      linarith

private lemma deriv_ne_zero_somewhere_on_ball {u : ℂ → ℝ} {Ω : Set ℂ} {z₀ : ℂ} {r : ℝ}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hu : HarmonicOnNhd u Ω)
    (hnc : ¬ ∀ z ∈ Ω, ∀ w ∈ Ω, u z = u w) (hr : 0 < r) (hsub : ball z₀ r ⊆ Ω)
    {g : ℂ → ℂ} (hga : AnalyticOnNhd ℂ g (ball z₀ r))
    (hgre : (ball z₀ r).EqOn (fun w ↦ (g w).re) u) :
    ∃ w ∈ ball z₀ r, deriv g w ≠ 0 := by
  by_contra hall
  push Not at hall
  have hconst_g : ∀ w ∈ ball z₀ r, g w = g z₀ := fun w hw ↦
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z₀ r).isPreconnected
      hga.differentiableOn hall hw (mem_ball_self hr)
  have hconst_u : ∀ w ∈ ball z₀ r, u w = u z₀ := fun w hw ↦ by
    rw [← hgre hw, ← hgre (mem_ball_self hr)]
    exact congrArg Complex.re (hconst_g w hw)
  have hall_u := eqOn_const_of_harmonicOnNhd_of_eqOn_open hΩ hΩc hu isOpen_ball
    ⟨z₀, mem_ball_self hr⟩ hsub hconst_u
  exact hnc fun z hz w hw ↦ (hall_u z hz).trans (hall_u w hw).symm

/-- **Repaired Lemma (`isozero`), discreteness**: if `u` is non-constant and harmonic on a
connected open set `Ω ⊆ ℂ`, then `criticalSet u Ω` is discrete and has no accumulation point in
`Ω`. -/
theorem isDiscrete_criticalSet_of_harmonicOnNhd {u : ℂ → ℝ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hu : HarmonicOnNhd u Ω)
    (hnc : ¬ ∀ z ∈ Ω, ∀ w ∈ Ω, u z = u w) :
    IsDiscrete (criticalSet u Ω) ∧ ∀ z ∈ Ω, z ∉ closure (criticalSet u Ω \ {z}) := by
  have hno_acc : ∀ z ∈ Ω, ∃ U ∈ 𝓝 z, U ∩ criticalSet u Ω ⊆ {z} := by
    intro z hz
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ z hz
    obtain ⟨g, hga, hgre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (hu.mono hsub)
    obtain ⟨w₀, hw₀, hdw₀⟩ :=
      deriv_ne_zero_somewhere_on_ball hΩ hΩc hu hnc hr hsub hga hgre
    have hdg_ana : AnalyticOnNhd ℂ (deriv g) (ball z r) := hga.deriv
    have hnot_zero : ¬ ∀ᶠ w in 𝓝 z, deriv g w = 0 := by
      intro hev
      exact hdw₀ (hdg_ana.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball z r).isPreconnected (mem_ball_self hr) hev hw₀)
    rcases (hdg_ana z (mem_ball_self hr)).eventually_eq_zero_or_eventually_ne_zero with
      hev | hev
    · exact (hnot_zero hev).elim
    · rw [eventually_nhdsWithin_iff, Filter.eventually_iff_exists_mem] at hev
      obtain ⟨V, hVz, hV⟩ := hev
      refine ⟨V ∩ ball z r, Filter.inter_mem hVz (ball_mem_nhds z hr), fun w ⟨hwV, hwc⟩ ↦ ?_⟩
      by_contra hne
      have hdw_ne : deriv g w ≠ 0 := hV w hwV.1 hne
      have hre_nhd : (fun t ↦ (g t).re) =ᶠ[𝓝 w] u :=
        eventually_of_mem (isOpen_ball.mem_nhds hwV.2) fun t ht ↦ hgre ht
      have hdw_zero : deriv g w = 0 :=
        (deriv_eq_zero_iff_fderiv_re_eq_zero (hga w hwV.2).differentiableAt hre_nhd).mpr hwc.2
      exact hdw_ne hdw_zero
  refine ⟨isDiscrete_iff_forall_mem_exists_isOpen.mpr fun z hz ↦ ?_, fun z hz hcl ↦ ?_⟩
  · obtain ⟨U, hUz, hU⟩ := hno_acc z hz.1
    obtain ⟨V, hVU, hVo, hzV⟩ := _root_.mem_nhds_iff.mp hUz
    refine ⟨V, hVo, Subset.antisymm (fun w hw ↦ ?_) (singleton_subset_iff.mpr ⟨hzV, hz⟩)⟩
    exact mem_singleton_iff.mpr (hU ⟨hVU hw.1, hw.2⟩)
  · obtain ⟨U, hUz, hU⟩ := hno_acc z hz
    obtain ⟨w, hwU, hw_mem⟩ := mem_closure_iff_nhds.mp hcl U hUz
    exact hw_mem.2 (hU ⟨hwU, hw_mem.1⟩)

/-- **Repaired Lemma (`isozero`), compact finiteness**: under the assumptions of
`isDiscrete_criticalSet_of_harmonicOnNhd`, `criticalSet u Ω ∩ K` is finite for every compact
subset `K ⊆ Ω`. -/
theorem finite_criticalSet_inter_of_isCompact {u : ℂ → ℝ} {Ω K : Set ℂ}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hu : HarmonicOnNhd u Ω)
    (hnc : ¬ ∀ z ∈ Ω, ∀ w ∈ Ω, u z = u w) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    (criticalSet u Ω ∩ K).Finite := by
  have hdisc : IsDiscrete (criticalSet u Ω ∩ K) :=
    (isDiscrete_criticalSet_of_harmonicOnNhd hΩ hΩc hu hnc).1.mono inter_subset_left
  have hcont_fd : ContinuousOn (fderiv ℝ u) K := by
    have hcd : ContDiffOn ℝ 2 u Ω := fun z hz ↦
      (contDiffAt_top_of_harmonicAt (hu z hz)).of_le le_top |>.contDiffWithinAt
    exact (hcd.continuousOn_fderiv_of_isOpen hΩ (by norm_num)).mono hKΩ
  have hclosed_in_K : IsClosed (K ∩ (fderiv ℝ u) ⁻¹' {0}) :=
    hcont_fd.preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  have heq : criticalSet u Ω ∩ K = K ∩ (fderiv ℝ u) ⁻¹' {0} := by
    ext z
    simp only [mem_inter_iff, mem_criticalSet_iff, mem_preimage, mem_singleton_iff]
    exact ⟨fun ⟨⟨_, hfz⟩, hzK⟩ ↦ ⟨hzK, hfz⟩, fun ⟨hzK, hfz⟩ ↦ ⟨⟨hKΩ hzK, hfz⟩, hzK⟩⟩
  rw [heq]
  exact (hK.of_isClosed_subset hclosed_in_K inter_subset_left).finite (heq ▸ hdisc)

end CriticalAndLevelSets

section LevelCurvesAndLoopExclusion

private lemma exists_local_holomorphic_power {u : ℂ → ℝ} {Ω : Set ℂ} {a : ℂ}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hu : HarmonicOnNhd u Ω)
    (hnc : ¬ ∀ z ∈ Ω, ∀ w ∈ Ω, u z = u w) (ha : a ∈ criticalSet u Ω) :
    ∃ (n : ℕ) (_ : 2 ≤ n) (g : ℂ → ℂ) (r : ℝ),
      0 < r ∧ ball a r ⊆ Ω ∧ AnalyticOnNhd ℂ g (ball a r) ∧
      ((ball a r).EqOn (fun w ↦ (g w).re) u) ∧
      analyticOrderAt (fun z ↦ g z - g a) a = (n : ℕ∞) := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ a ha.1
  obtain ⟨g, hga, hgre⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (hu.mono hsub)
  obtain ⟨w₀, hw₀, hdw₀⟩ :=
    deriv_ne_zero_somewhere_on_ball hΩ hΩc hu hnc hr hsub hga hgre
  have ha_ball : a ∈ ball a r := mem_ball_self hr
  have hga_ana : AnalyticAt ℂ (fun z ↦ g z - g a) a := (hga a ha_ball).sub analyticAt_const
  have hnot_zero : ¬ ∀ᶠ z in 𝓝 a, g z - g a = 0 := by
    intro hev
    have hdg : ∀ᶠ z in 𝓝 a, deriv g z = 0 := by
      filter_upwards [hev.eventually_nhds] with z hz
      have h0 : deriv (fun t ↦ g t - g a) z = 0 :=
        ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq hz).deriv
      simpa using h0
    exact hdw₀ (hga.deriv.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball a r).isPreconnected ha_ball hdg hw₀)
  have hord_ne_top : analyticOrderAt (fun z ↦ g z - g a) a ≠ ⊤ :=
    mt analyticOrderAt_eq_top.mp hnot_zero
  obtain ⟨n, hn_eq⟩ := ENat.ne_top_iff_exists.mp hord_ne_top
  have hre_nhd : (fun w ↦ (g w).re) =ᶠ[𝓝 a] u :=
    eventually_of_mem (ball_mem_nhds a hr) fun w hw ↦ hgre hw
  have hdga : deriv g a = 0 :=
    (deriv_eq_zero_iff_fderiv_re_eq_zero (hga a ha_ball).differentiableAt hre_nhd).mpr ha.2
  have hn_pos : n ≠ 0 := by
    intro h0
    have hz := hga_ana.analyticOrderAt_eq_zero.mp (by rw [← hn_eq, h0]; rfl)
    exact hz (sub_self (g a))
  have hn_ne1 : n ≠ 1 := by
    intro h1
    have hord1 : analyticOrderAt (fun z ↦ g z - g a) a = 1 := by
      rw [← hn_eq, h1]; rfl
    obtain ⟨q, hq, hq0, hpow⟩ := hga_ana.analyticOrderAt_eq_natCast.mp hord1
    have hderiv_q : deriv (fun z ↦ g z - g a) a = q a := by
      have hpow' : (fun z ↦ g z - g a) =ᶠ[𝓝 a] ((fun x ↦ id x - a) * q) := by
        filter_upwards [hpow] with z hz
        simpa [pow_one, smul_eq_mul] using hz
      have hder := ((hasDerivAt_id a).sub_const a).mul hq.differentiableAt.hasDerivAt
      have heq : deriv (fun z ↦ g z - g a) a = deriv ((fun x ↦ id x - a) * q) a :=
        hpow'.deriv_eq
      rw [heq, hder.deriv]
      simp
    have hda : deriv (fun z ↦ g z - g a) a = 0 := by simpa using hdga
    exact hq0 (hda ▸ hderiv_q).symm
  have hn2 : 2 ≤ n := by omega
  exact ⟨n, hn2, g, r, hr, hsub, hga, hgre, hn_eq.symm⟩

/-- **Lemma (`Property2`), local branch structure**: at any critical point
`a ∈ criticalSet u Ω` of a non-constant harmonic function on a connected open domain `Ω ⊆ ℂ`, there
exist `n ≥ 2`, `r > 0`, and a biholomorphic coordinate chart `e : OpenPartialHomeomorph ℂ ℂ`
centered at `a` (`e a = 0`, `ball 0 r ⊆ e.target`, `e.source ⊆ Ω`) such that
`u z - u a = ((e z) ^ n).re` throughout `e.source`. Consequently, near `a`, `levelSet u Ω a`
consists of `n` analytic curves (`2 * n` rays) through `a` meeting at consecutive angle
`π / n`. -/
theorem exists_level_branches_of_mem_criticalSet {u : ℂ → ℝ} {Ω : Set ℂ} {a : ℂ}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hu : HarmonicOnNhd u Ω)
    (hnc : ¬ ∀ z ∈ Ω, ∀ w ∈ Ω, u z = u w) (ha : a ∈ criticalSet u Ω) :
    ∃ (n : ℕ) (_ : 2 ≤ n) (r : ℝ) (_ : 0 < r) (e : OpenPartialHomeomorph ℂ ℂ),
      a ∈ e.source ∧ e a = 0 ∧ e.source ⊆ Ω ∧ ball (0 : ℂ) r ⊆ e.target ∧
      AnalyticOnNhd ℂ e e.source ∧ AnalyticOnNhd ℂ e.symm e.target ∧
      (∀ z ∈ e.source, u z - u a = ((e z) ^ n).re) ∧
      (∀ w ∈ ball (0 : ℂ) r, w ≠ 0 →
        (e.symm w ∈ levelSet u Ω a ↔
          ∃ k : Fin (2 * n), ∃ t : ℝ, 0 < t ∧
            w = t • Complex.exp ((((2 * (k : ℝ) + 1) * Real.pi / (2 * n) : ℝ) : ℂ) * I))) ∧
      (∀ k : Fin (2 * n),
        ((2 * ((k : ℝ) + 1) + 1) * Real.pi / (2 * n)) -
          ((2 * (k : ℝ) + 1) * Real.pi / (2 * n)) = Real.pi / n) := by
  obtain ⟨n, hn2, g, R, hR, hsub, hga, hgre, hord⟩ :=
    exists_local_holomorphic_power hΩ hΩc hu hnc ha
  obtain ⟨e, hae, hea, hesub, hea_ana, hesymm_ana, hpow⟩ :=
    (hga a (mem_ball_self hR)).exists_openPartialHomeomorph_sub_eq_pow (m := n) (by omega) hord
      (ball_mem_nhds a hR)
  obtain ⟨r, hr, hball_t⟩ :=
    Metric.isOpen_iff.mp e.open_target 0 (hea ▸ e.map_source hae)
  refine ⟨n, hn2, r, hr, e, hae, hea, hesub.trans hsub, hball_t, hea_ana, hesymm_ana, ?_, ?_, ?_⟩
  · intro z hz
    have hzB : z ∈ ball a R := hesub hz
    have haB : a ∈ ball a R := mem_ball_self hR
    have heq := congrArg Complex.re (hpow z hz)
    simpa [hgre hzB, hgre haB] using heq
  · intro w hw hwn
    have hwt : w ∈ e.target := hball_t hw
    have hsw : e.symm w ∈ e.source := e.map_target hwt
    have he_sw : e (e.symm w) = w := e.right_inv hwt
    have hdiff : u (e.symm w) - u a = (w ^ n).re := by
      have hzB : e.symm w ∈ ball a R := hesub hsw
      have haB : a ∈ ball a R := mem_ball_self hR
      have heq := congrArg Complex.re (hpow (e.symm w) hsw)
      simpa [hgre hzB, hgre haB, he_sw] using heq
    have hiff : e.symm w ∈ levelSet u Ω a ↔ (w ^ n).re = 0 := by
      simp only [levelSet_def, mem_sep_iff]
      refine ⟨fun h ↦ by linarith [h.2], fun h ↦ ⟨(hesub.trans hsub) hsw, by linarith⟩⟩
    rw [hiff]
    constructor
    · intro hre0
      let θ₀ : ℝ := w.arg
      have hw_polar : (‖w‖ : ℂ) * Complex.exp ((θ₀ : ℂ) * I) = w :=
        Complex.norm_mul_exp_arg_mul_I w
      have hpow_polar : w ^ n = (‖w‖ ^ n : ℝ) * Complex.exp (((n * θ₀ : ℝ) : ℂ) * I) := by
        conv_lhs => rw [← hw_polar, mul_pow, ← Complex.exp_nat_mul]
        push_cast; ring_nf
      have hre_polar : (w ^ n).re = ‖w‖ ^ n * Real.cos (n * θ₀) := by
        rw [hpow_polar, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
      have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hwn
      have hn_pos : (0 : ℝ) < n := by positivity
      rw [hre_polar, mul_eq_zero, or_iff_right (pow_pos hnorm_pos n).ne',
        Real.cos_eq_zero_iff] at hre0
      obtain ⟨m, hm⟩ := hre0
      let r_int : ℤ := m % (2 * (n : ℤ))
      have hr_nn : 0 ≤ r_int := Int.emod_nonneg m (by positivity)
      have hr_lt : r_int < 2 * (n : ℤ) := Int.emod_lt_of_pos m (by positivity)
      let k : Fin (2 * n) := ⟨r_int.toNat, by omega⟩
      have hk_eq : (k : ℤ) = r_int := Int.toNat_of_nonneg hr_nn
      let q_int : ℤ := m / (2 * (n : ℤ))
      have hm_div : m = r_int + (2 * (n : ℤ)) * q_int :=
        (Int.emod_add_mul_ediv m (2 * (n : ℤ))).symm
      have hm_eq : (m : ℝ) = (k : ℝ) + 2 * (n : ℝ) * (q_int : ℝ) := by
        exact_mod_cast (by rw [hk_eq]; exact hm_div : (m : ℤ) = (k : ℤ) + 2 * (n : ℤ) * q_int)
      have hθ_eq :
          θ₀ = (2 * (k : ℝ) + 1) * Real.pi / (2 * n) + (q_int : ℝ) * (2 * Real.pi) := by
        have hmul : (n : ℝ) * θ₀ = (2 * (k : ℝ) + 1) * Real.pi / 2 + (n : ℝ) * (q_int : ℝ) *
            (2 * Real.pi) := by
          rw [hm, hm_eq]; ring
        have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
        field_simp at hmul ⊢
        linarith
      refine ⟨k, ‖w‖, hnorm_pos, ?_⟩
      conv_lhs => rw [← hw_polar]
      rw [hθ_eq, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.real_smul]
      have hexp1 : Complex.exp ((((q_int : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) = 1 := by
        rw [show ((((q_int : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) =
          (q_int : ℂ) * (2 * Real.pi * I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I q_int
      rw [hexp1, mul_one]
    · rintro ⟨k, t, _, hw_eq⟩
      rw [hw_eq, Complex.real_smul, mul_pow, ← Complex.exp_nat_mul]
      have harg : (n : ℂ) * ((((2 * (k : ℝ) + 1) * Real.pi / (2 * n) : ℝ) : ℂ) * I) =
          (((2 * (k : ℝ) + 1) * Real.pi / 2 : ℝ) : ℂ) * I := by
        have hne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp
      rw [harg, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re,
        Real.cos_eq_zero_iff.mpr ⟨((k : ℕ) : ℤ), by push_cast; ring⟩, mul_zero]
  · intro k
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- **Lemma (`Property2`), no closed level loops**: if `Ω ⊆ ℂ` is open and simply connected and
`u : ℂ → ℝ` is harmonic and non-constant on `Ω`, then no level set `levelSet u Ω a` contains a
Jordan curve. -/
theorem not_exists_isJordanCurve_subset_levelSet {u : ℂ → ℝ} {Ω : Set ℂ} {a : ℂ}
    (hΩ : IsOpen Ω) (hΩsc : IsSimplyConnected Ω) (hu : HarmonicOnNhd u Ω)
    (hnc : ¬ ∀ z ∈ Ω, ∀ w ∈ Ω, u z = u w) :
    ¬ ∃ C : Set ℂ, IsJordanCurve C ∧ C ⊆ levelSet u Ω a := by
  rintro ⟨C, hC, hsub⟩
  have hCΩ : C ⊆ Ω := hsub.trans fun _ h ↦ h.1
  have hfh_Ω : filledHull C ⊆ Ω :=
    (TauCeti.filledHull_mono hCΩ).trans (hΩsc.filledHull_subset hΩ)
  let D : Set ℂ := filledHull C \ C
  have hD : IsJordanDomain D := hC.isJordanDomain_filledHull_sdiff
  have hD_sub : D ⊆ Ω := sdiff_subset.trans hfh_Ω
  have hD_cl : closure D ⊆ Ω := hC.closure_filledHull_sdiff.symm ▸ hfh_Ω
  have hD_fr : frontier D = C := hC.frontier_filledHull_sdiff
  have hu_le : ∀ z ∈ D, u z ≤ u a := fun z hz ↦
    hu.subharmonicOn.mono hD_sub |>.le_of_le_frontier hD.isOpen hD.isBounded
      (hu.continuousOn.mono hD_cl) (harmonicOnNhd_const (u a)) continuousOn_const
      (fun x hx ↦ (hsub (hD_fr ▸ hx)).2.le) z (subset_closure hz)
  have hneg_le : ∀ z ∈ D, -u z ≤ -u a := fun z hz ↦
    hu.neg.subharmonicOn.mono hD_sub |>.le_of_le_frontier hD.isOpen hD.isBounded
      (hu.continuousOn.mono hD_cl).neg (harmonicOnNhd_const (-u a)) continuousOn_const
      (fun x hx ↦ by
        change -u x ≤ -u a
        linarith [(hsub (hD_fr ▸ hx)).2]) z (subset_closure hz)
  have hconst_D : ∀ z ∈ D, u z = u a := fun z hz ↦
    le_antisymm (hu_le z hz) (by linarith [hneg_le z hz])
  have hall := eqOn_const_of_harmonicOnNhd_of_eqOn_open hΩ
    hΩsc.isPathConnected.isConnected.isPreconnected hu hD.isOpen hD.nonempty hD_sub hconst_D
  exact hnc fun z hz w hw ↦ (hall z hz).trans (hall w hw).symm

end LevelCurvesAndLoopExclusion

end Papers.arxiv_2204_09769
