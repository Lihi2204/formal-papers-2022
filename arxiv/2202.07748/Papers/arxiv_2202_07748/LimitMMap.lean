module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koondanibha Mitra, Jack M. Hughes, Stefanie
   Sonner, Hermann J. Eberl, Jack D. Dockery, "Travelling waves in a PDE-ODE coupled system with
   nonlinear diffusion", arXiv:2202.07748, https://arxiv.org/abs/2202.07748. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07748.LowerBound

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The Limit Connecting $\mathfrak{M}$-Mapping: Monotone Limit and Local ODE

Construction of the limiting $\mathfrak{M}$-mapping
$\mathfrak{M}(s) = \lim_{\varepsilon \searrow 0} \mathfrak{M}^\varepsilon(s)$ on
$[s_{-\infty}, 1]$, uniform upper/lower barriers, left limit $\mathfrak{M}(1^-) = 0$, and local
integral identity, continuity, and differential equations `(3.10a)`--`(3.10b)` on positivity
intervals $(s_0, 1]$ in Mitra, Hughes, Sonner, Eberl, and Dockery (`arXiv:2202.07748`).

## Main declarations

* `Papers.arxiv_2202_07748.limitMMap`
* `Papers.arxiv_2202_07748.limitMMap_mem_Ico`
* `Papers.arxiv_2202_07748.limitMMap_le_epsMMap`
* `Papers.arxiv_2202_07748.limitMMap_one`
* `Papers.arxiv_2202_07748.tendsto_epsMMap_limitMMap`
* `Papers.arxiv_2202_07748.limitMMap_exists_uniform_upper_bound`
* `Papers.arxiv_2202_07748.limitMMap_lower_bound`
* `Papers.arxiv_2202_07748.limitMMap_tendsto_one`
* `Papers.arxiv_2202_07748.limitMMap_integral_eq_of_pos`
* `Papers.arxiv_2202_07748.limitMMap_continuousOn_of_pos_on_Ioo`
* `Papers.arxiv_2202_07748.limitMMap_phi_hasDerivAt_of_pos`
* `Papers.arxiv_2202_07748.limitMMap_hasDerivAt_of_pos`

## Source correspondence

- `ms.tex`:
  - Section 3.2 (, proof `ms.tex:754-773`): pointwise limit
    $\mathfrak{M} = \lim_{\varepsilon \searrow 0} \mathfrak{M}^\varepsilon$, uniform upper bound
    away from `m = 1`, lower barrier $\underline{\mathfrak{M}} \le \mathfrak{M}$ near `s = 1`,
    integral identity `(3.10b)`, and ODE `(3.10a)`--`(3.10b)` on positivity intervals.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2202_07748

/-! ## 1. Definition and Basic Monotone-Limit Properties of `limitMMap` -/

section LimitDef

/-- The limiting $\mathfrak{M}$-mapping defined as
$\mathfrak{M}(s) = \inf_{\varepsilon \in (0, 1)} \mathfrak{M}^\varepsilon(s)
= \lim_{\varepsilon \searrow 0} \mathfrak{M}^\varepsilon(s)$. -/
noncomputable def limitMMap (D f : ℝ → ℝ) (lam γ v s : ℝ) : ℝ :=
  sInf ((fun ε ↦ epsMMap D f lam γ v ε s) '' Ioo 0 1)

/-- Defining equality for `limitMMap`. -/
theorem limitMMap_def (D f : ℝ → ℝ) (lam γ v : ℝ) :
    limitMMap D f lam γ v = fun s ↦ sInf ((fun ε ↦ epsMMap D f lam γ v ε s) '' Ioo 0 1) := by
  rfl

@[simp]
theorem limitMMap_apply (D f : ℝ → ℝ) (lam γ v s : ℝ) :
    limitMMap D f lam γ v s = sInf ((fun ε ↦ epsMMap D f lam γ v ε s) '' Ioo 0 1) := by
  rfl

private lemma epsMMap_image_nonempty (D f : ℝ → ℝ) (lam γ v s : ℝ) :
    ((fun ε ↦ epsMMap D f lam γ v ε s) '' Ioo 0 1).Nonempty :=
  ⟨epsMMap D f lam γ v (1 / 2) s, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩

private lemma epsMMap_image_bddBelow (D f : ℝ → ℝ) (lam γ v s : ℝ) :
    BddBelow ((fun ε ↦ epsMMap D f lam γ v ε s) '' Ioo 0 1) :=
  ⟨0, by rintro _ ⟨ε, _, rfl⟩; exact epsMMap_mem_Ico.1⟩

/-- Upper bound `limitMMap ≤ epsMMap ε` for all `ε ∈ (0, 1)`. -/
theorem limitMMap_le_epsMMap {D f : ℝ → ℝ} {lam γ v ε s : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) :
    limitMMap D f lam γ v s ≤ epsMMap D f lam γ v ε s :=
  csInf_le (epsMMap_image_bddBelow D f lam γ v s) ⟨ε, hε, rfl⟩

/-- Value range $\mathfrak{M}(s) \in [0, 1)$ for all $s \in \mathbb{R}$. -/
theorem limitMMap_mem_Ico {D f : ℝ → ℝ} {lam γ v s : ℝ} :
    limitMMap D f lam γ v s ∈ Ico 0 1 :=
  ⟨le_csInf (epsMMap_image_nonempty D f lam γ v s) (by
      rintro _ ⟨_, _, rfl⟩; exact epsMMap_mem_Ico.1),
   (limitMMap_le_epsMMap (ε := 1 / 2) ⟨by norm_num, by norm_num⟩).trans_lt epsMMap_mem_Ico.2⟩

/-- Endpoint value $\mathfrak{M}(1) = 0$. -/
theorem limitMMap_one {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) : limitMMap D f lam γ v 1 = 0 := by
  refine le_antisymm ?_ limitMMap_mem_Ico.1
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε := min (1 / 2 : ℝ) δ
  have hε : ε ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (by norm_num) hδ, (min_le_left _ _).trans_lt (by norm_num)⟩
  calc limitMMap D f lam γ v 1 ≤ epsMMap D f lam γ v ε 1 := limitMMap_le_epsMMap hε
    _ = ε := epsMMap_one hD hf hreg hv hε
    _ ≤ 0 + δ := by dsimp [ε]; linarith [min_le_right (1 / 2 : ℝ) δ]

/-- Pointwise convergence $\mathfrak{M}^\varepsilon(s) \to \mathfrak{M}(s)$ as
$\varepsilon \searrow 0$ for all $s \in [s_{-\infty}, 1]$. -/
theorem tendsto_epsMMap_limitMMap {D f : ℝ → ℝ} {a b κ lam γ v s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs : s ∈ Icc (sMinusInf f lam) 1) :
    Tendsto (fun ε ↦ epsMMap D f lam γ v ε s) (𝓝[>] 0) (𝓝 (limitMMap D f lam γ v s)) := by
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · exact Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦
      ha.trans_le (limitMMap_le_epsMMap hε)
  · obtain ⟨_, ⟨ε₀, hε₀, rfl⟩, hlt⟩ :=
      (csInf_lt_iff (epsMMap_image_bddBelow D f lam γ v s)
        (epsMMap_image_nonempty D f lam γ v s)).mp hb
    exact Filter.mem_of_superset (Ioo_mem_nhdsGT hε₀.1) fun ε hε ↦
      (epsMMap_mono_eps hD hf hreg hv ⟨hε.1, lt_trans hε.2 hε₀.2⟩ hε₀
        (le_of_lt hε.2) hs).trans_lt hlt

/-- Uniform upper bound away from `m = 1` for `limitMMap` on `[s_{-∞}, 1]`. -/
theorem limitMMap_exists_uniform_upper_bound {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) :
    ∃ η ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (sMinusInf f lam) 1, limitMMap D f lam γ v s ≤ 1 - η := by
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨η, hη, hbd⟩ := epsMMap_exists_uniform_upper_bound hD hf hreg hv hhalf
  exact ⟨η, hη, fun s hs ↦ (limitMMap_le_epsMMap hhalf).trans
    (hbd (1 / 2) ⟨by norm_num, le_rfl⟩ s hs)⟩

/-- Uniform lower barrier near $s = 1$: $\ell(s) < \underline{\mathfrak{M}}(s) \le
\mathfrak{M}(s)$ for all $s \in [\underline{s}, 1)$. -/
theorem limitMMap_lower_bound {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) :
    ∃ s_lo ∈ Ioo (sMinusInf f lam) 1, ∀ s ∈ Ico s_lo 1,
      ell f lam γ s < lowerMMap D f a γ v s ∧
        lowerMMap D f a γ v s ≤ limitMMap D f lam γ v s := by
  obtain ⟨s_lo, hs_lo, hlb⟩ := lemma_lowerBound hD hf hreg hv
  refine ⟨s_lo, hs_lo, fun s hs ↦
    ⟨(hlb s hs).1, le_csInf (epsMMap_image_nonempty D f lam γ v s) ?_⟩⟩
  rintro _ ⟨ε, hε, rfl⟩
  exact ((hlb s hs).2 ε hε).le

/-- Left limit $\mathfrak{M}(s) \to 0$ as $s \nearrow 1$. -/
theorem limitMMap_tendsto_one {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) : Tendsto (limitMMap D f lam γ v) (𝓝[≤] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  let ε := min (1 / 2 : ℝ) (δ / 2)
  have hε : ε ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (half_pos hδ), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hcont :=
    (epsMMap_continuousOn hD hf hreg hv hε 1 ⟨hf.sMinusInf_mem_Ioo_one.2.le, le_rfl⟩).tendsto
  have hle : 𝓝[≤] (1 : ℝ) ≤ 𝓝[Icc (sMinusInf f lam) 1] 1 :=
    nhdsWithin_le_iff.mpr (Icc_mem_nhdsLE hf.sMinusInf_mem_Ioo_one.2)
  rw [epsMMap_one hD hf hreg hv hε] at hcont
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhdsWithin_iff.mp ((hcont.mono_left hle).eventually
    (Iio_mem_nhds (by dsimp [ε]; linarith [min_le_right (1 / 2 : ℝ) (δ / 2)])))
  refine ⟨r, hr_pos, fun s hs hs_ball ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg limitMMap_mem_Ico.1]
  exact (limitMMap_le_epsMMap hε).trans_lt (hr ⟨hs_ball, hs⟩)

end LimitDef

/-! ## 2. Integral Identity, Continuity, and ODE `(3.10)` on Positivity Intervals -/

section LocalLimitODE

private lemma ell_bound_on_Icc {f : ℝ → ℝ} {κ lam γ : ℝ} (hf : SourceAssump f κ lam)
    (hγ : 0 < γ) {ρ : ℝ} (hρ : ρ ∈ Icc (sMinusInf f lam) 1) :
    0 ≤ ell f lam γ ρ ∧ ell f lam γ ρ ≤ ell f lam γ (sM f lam) := by
  have hlo : 0 ≤ ell f lam γ ρ := by
    rcases eq_or_lt_of_le hρ.1 with rfl | hgt
    · rw [hf.ell_sMinusInf]
    · rcases eq_or_lt_of_le hρ.2 with rfl | hlt
      · rw [ell_one]
      · exact (hf.ell_pos_on_Ioo hγ ρ ⟨hgt, hlt⟩).le
  have hhi : ell f lam γ ρ ≤ ell f lam γ (sM f lam) := by
    have hsm := hf.sM_mem_Ioo
    have hρ_oc : ρ ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans_le hρ.1, hρ.2⟩
    rcases le_or_gt ρ (sM f lam) with hle | hgt
    · exact (hf.strictMonoOn_ell_left hγ).monotoneOn ⟨hρ_oc.1, hle⟩ ⟨hsm.1, le_rfl⟩ hle
    · exact (hf.strictAntiOn_ell_right hγ).antitoneOn ⟨le_rfl, hsm.2.le⟩ ⟨hgt.le, hρ_oc.2⟩ hgt.le
  exact ⟨hlo, hhi⟩

private lemma integrand_norm_le {f : ℝ → ℝ} {κ lam γ s ρ m : ℝ} (hf : SourceAssump f κ lam)
    (hγ : 0 < γ) (hs : s ∈ Icc (sMinusInf f lam) 1) (hρ : ρ ∈ Icc s 1) (hm : m ∈ Ico (0 : ℝ) 1) :
    ‖(m - ell f lam γ ρ) / f ρ‖ ≤ (1 + max 1 (ell f lam γ (sM f lam))) / f s := by
  have hs_oc : s ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans_le hs.1, hs.2⟩
  have hρ_mem : ρ ∈ Icc (sMinusInf f lam) 1 := ⟨hs.1.trans hρ.1, hρ.2⟩
  have hρ_oc : ρ ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans_le hρ_mem.1, hρ_mem.2⟩
  have hell := ell_bound_on_Icc hf hγ hρ_mem
  have hf_ge : f s ≤ f ρ := hf.base.monotoneOn ⟨hs_oc.1.le, hs_oc.2⟩ ⟨hρ_oc.1.le, hρ_oc.2⟩ hρ.1
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (hf.base.pos ρ hρ_oc)]
  refine div_le_div₀ (by positivity) ?_ (hf.base.pos s hs_oc) hf_ge
  rw [abs_le]
  exact ⟨by linarith [hm.1, le_max_right (1 : ℝ) (ell f lam γ (sM f lam))],
         by linarith [hm.2, le_max_left (1 : ℝ) (ell f lam γ (sM f lam)),
                      le_max_right (1 : ℝ) (ell f lam γ (sM f lam))]⟩

/-- Interval integrability of $\varrho \mapsto (\mathfrak{M}(\varrho) - \ell(\varrho)) /
f(\varrho)$ on $[s, 1]$ for all $s \in [s_{-\infty}, 1]$. -/
lemma limitMMap_intervalIntegrable_Icc {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) {s : ℝ} (hs : s ∈ Icc (sMinusInf f lam) 1) :
    IntervalIntegrable (fun ρ ↦ (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ) volume s 1 := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  have hε (n : ℕ) : ε n ∈ Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (by positivity),
     inv_lt_one_of_one_lt₀ (by linarith [show (0 : ℝ) ≤ n by positivity])⟩
  have hlim_n : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop),
     Eventually.of_forall fun n ↦ (hε n).1⟩
  have hsub : uIcc s 1 ⊆ Icc (sMinusInf f lam) 1 :=
    uIcc_of_le hs.2 ▸ fun _ hρ ↦ ⟨hs.1.trans hρ.1, hρ.2⟩
  have hsub_oc : uIcc s 1 ⊆ Ioc 0 1 := fun _ hρ ↦
    ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hsub hρ).1, (hsub hρ).2⟩
  let g_n : ℕ → ℝ → ℝ := fun n ρ ↦ (epsMMap D f lam γ v (ε n) ρ - ell f lam γ ρ) / f ρ
  have hg_cont (n : ℕ) : ContinuousOn (g_n n) (uIcc s 1) :=
    (((epsMMap_continuousOn hD hf hreg hv (hε n)).mono hsub).sub
      ((hf.base.continuousOn_ell lam γ).mono hsub_oc)).div
      (hf.base.continuousOn.mono (hsub_oc.trans Ioc_subset_Icc_self))
      fun ρ hρ ↦ (hf.base.pos ρ (hsub_oc hρ)).ne'
  have hmeas : AEStronglyMeasurable
      (fun ρ ↦ (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ) (volume.restrict (Ι s 1)) := by
    refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter ℕ)) (f := g_n)
      (fun n ↦ (hg_cont n |>.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (ae_restrict_of_forall_mem measurableSet_uIoc fun ρ hρ ↦ ?_)
    have hρ_cc : ρ ∈ Icc (sMinusInf f lam) 1 := hsub (uIoc_subset_uIcc hρ)
    exact (((tendsto_epsMMap_limitMMap hD hf hreg hv hρ_cc).comp hlim_n).sub
      tendsto_const_nhds).div_const (f ρ)
  let B : ℝ := (1 + max 1 (ell f lam γ (sM f lam))) / f s
  have hs_oc : s ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans_le hs.1, hs.2⟩
  refine (intervalIntegrable_const (c := B) : IntervalIntegrable (fun _ ↦ B) volume s 1).mono_fun
    hmeas (ae_restrict_of_forall_mem measurableSet_uIoc fun ρ hρ ↦ ?_)
  have hρ_s1 : ρ ∈ Icc s 1 := uIcc_of_le hs.2 ▸ uIoc_subset_uIcc hρ
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by positivity) (hf.base.pos s hs_oc).le)]
  exact integrand_norm_le hf hγ hs hρ_s1 limitMMap_mem_Ico

/-- Integral form of `(3.10b)` on `[s, 1]` whenever $\mathfrak{M} > 0$ on $(s, 1)$. -/
theorem limitMMap_integral_eq_of_pos {D f : ℝ → ℝ} {a b κ lam γ v s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs : s ∈ Icc (sMinusInf f lam) 1)
    (hpos : ∀ r ∈ Ioo s 1, 0 < limitMMap D f lam γ v r) :
    phiFunc D (limitMMap D f lam γ v s) =
      (v ^ 2 / γ) * ∫ ρ in s..1, (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
  have hε (n : ℕ) : ε n ∈ Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (by positivity),
     inv_lt_one_of_one_lt₀ (by linarith [show (0 : ℝ) ≤ n by positivity])⟩
  have hlim_n : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop),
     Eventually.of_forall fun n ↦ (hε n).1⟩
  have h_eq_n (n : ℕ) : phiFunc D (epsMMap D f lam γ v (ε n) s) =
      phiFunc D (ε n) + (v ^ 2 / γ) *
        ∫ ρ in s..1, (epsMMap D f lam γ v (ε n) ρ - ell f lam γ ρ) / f ρ :=
    epsMMap_integral_eq hD hf hreg hv (hε n) hs fun r hr ↦
      (hpos r hr).trans_le (limitMMap_le_epsMMap (hε n))
  have hLHS : Tendsto (fun n ↦ phiFunc D (epsMMap D f lam γ v (ε n) s)) atTop
      (𝓝 (phiFunc D (limitMMap D f lam γ v s))) :=
    (hD.continuousOn_phiFunc _ limitMMap_mem_Ico).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_epsMMap_limitMMap hD hf hreg hv hs).comp hlim_n)
        (Eventually.of_forall fun _ ↦ epsMMap_mem_Ico))
  have hΦ_ε : Tendsto (fun n ↦ phiFunc D (ε n)) atTop (𝓝 0) := by
    have hΦ0 := (hD.continuousOn_phiFunc 0 ⟨le_rfl, zero_lt_one⟩).tendsto
    rw [phiFunc_zero] at hΦ0
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ico 0 1] 0 := nhdsWithin_le_iff.mpr
      (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun _ hx ↦ ⟨hx.1.le, hx.2⟩)
    exact (hΦ0.mono_left hle).comp hlim_n
  let B : ℝ := (1 + max 1 (ell f lam γ (sM f lam))) / f s
  have hsub : uIcc s 1 ⊆ Icc (sMinusInf f lam) 1 :=
    uIcc_of_le hs.2 ▸ fun _ hρ ↦ ⟨hs.1.trans hρ.1, hρ.2⟩
  have hsub_oc : uIcc s 1 ⊆ Ioc 0 1 := fun _ hρ ↦
    ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hsub hρ).1, (hsub hρ).2⟩
  have hInt_lim : Tendsto (fun n ↦
      ∫ ρ in s..1, (epsMMap D f lam γ v (ε n) ρ - ell f lam γ ρ) / f ρ) atTop
      (𝓝 (∫ ρ in s..1, (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (l := (atTop : Filter ℕ)) (fun _ ↦ B) (Eventually.of_forall fun n ↦
        (((((epsMMap_continuousOn hD hf hreg hv (hε n)).mono hsub).sub
          ((hf.base.continuousOn_ell lam γ).mono hsub_oc)).div
          (hf.base.continuousOn.mono (hsub_oc.trans Ioc_subset_Icc_self))
          fun ρ hρ ↦ (hf.base.pos ρ (hsub_oc hρ)).ne').mono
            uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun ρ hρ ↦
        integrand_norm_le hf hγ hs (uIcc_of_le hs.2 ▸ uIoc_subset_uIcc hρ) epsMMap_mem_Ico)
      intervalIntegrable_const
      (Eventually.of_forall fun ρ hρ ↦ by
        have hρ_cc : ρ ∈ Icc (sMinusInf f lam) 1 := hsub (uIoc_subset_uIcc hρ)
        exact (((tendsto_epsMMap_limitMMap hD hf hreg hv hρ_cc).comp hlim_n).sub
          tendsto_const_nhds).div_const (f ρ))
  have hRHS := hΦ_ε.add ((tendsto_const_nhds (x := v ^ 2 / γ)).mul hInt_lim)
  rw [zero_add] at hRHS
  exact tendsto_nhds_unique hLHS (hRHS.congr (fun n ↦ (h_eq_n n).symm))

/-- Continuity of $\mathfrak{M}$ on $[s_0, 1]$ whenever $\mathfrak{M} > 0$ on $(s_0, 1)$. -/
theorem limitMMap_continuousOn_of_pos_on_Ioo {D f : ℝ → ℝ} {a b κ lam γ v s₀ : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs₀ : s₀ ∈ Icc (sMinusInf f lam) 1)
    (hpos : ∀ r ∈ Ioo s₀ 1, 0 < limitMMap D f lam γ v r) :
    ContinuousOn (limitMMap D f lam γ v) (Icc s₀ 1) := by
  let g : ℝ → ℝ := fun ρ ↦ (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ
  have hInt0 : IntervalIntegrable g volume s₀ 1 :=
    limitMMap_intervalIntegrable_Icc hD hf hreg hv hs₀
  have hJ_eq : ∀ s ∈ Icc s₀ 1, (v ^ 2 / γ) * ∫ ρ in s..1, g ρ =
      (v ^ 2 / γ) * ((∫ ρ in s₀..1, g ρ) - ∫ ρ in s₀..s, g ρ) := fun s hs ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (a := s₀) (b := s) (c := 1)
      (hInt0.mono_set (by
        rw [uIcc_of_le hs.1, uIcc_of_le hs₀.2]; exact Icc_subset_Icc_right hs.2))
      (hInt0.mono_set (by
        rw [uIcc_of_le hs.2, uIcc_of_le hs₀.2]; exact Icc_subset_Icc_left hs.1))
    rw [show ∫ ρ in s₀..1, g ρ = (∫ ρ in s₀..s, g ρ) + ∫ ρ in s..1, g ρ from hadj.symm]
    ring
  have hprim_cont : ContinuousOn (fun s ↦ ∫ ρ in s₀..s, g ρ) (Icc s₀ 1) :=
    uIcc_of_le hs₀.2 ▸ intervalIntegral.continuousOn_primitive_interval' hInt0 left_mem_uIcc
  have hJ_cont : ContinuousOn (fun s ↦ (v ^ 2 / γ) * ∫ ρ in s..1, g ρ) (Icc s₀ 1) :=
    (continuousOn_const.mul (continuousOn_const.sub hprim_cont)).congr fun s hs ↦ hJ_eq s hs
  have hJ_nn : ∀ s ∈ Icc s₀ 1, 0 ≤ (v ^ 2 / γ) * ∫ ρ in s..1, g ρ := fun s hs ↦ by
    rw [← limitMMap_integral_eq_of_pos hD hf hreg hv ⟨hs₀.1.trans hs.1, hs.2⟩
      fun r hr ↦ hpos r ⟨hs.1.trans_lt hr.1, hr.2⟩, ← phiFunc_zero D]
    exact hD.strictMonoOn_phiFunc.monotoneOn ⟨le_rfl, zero_lt_one⟩ limitMMap_mem_Ico
      limitMMap_mem_Ico.1
  exact (hD.continuousOn_phiInv.comp hJ_cont hJ_nn).congr fun s hs ↦ by
    have h_int := limitMMap_integral_eq_of_pos hD hf hreg hv ⟨hs₀.1.trans hs.1, hs.2⟩
      fun r hr ↦ hpos r ⟨hs.1.trans_lt hr.1, hr.2⟩
    dsimp only [Function.comp_apply]
    rw [← h_int, hD.phiInv_phiFunc limitMMap_mem_Ico]

/-- ODE `(3.10b)` for $\Phi(\mathfrak{M})$ on $(s_0, 1)$ whenever $\mathfrak{M} > 0$ on
$(s_0, 1)$. -/
theorem limitMMap_phi_hasDerivAt_of_pos {D f : ℝ → ℝ} {a b κ lam γ v s₀ s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs₀ : s₀ ∈ Icc (sMinusInf f lam) 1)
    (hpos : ∀ r ∈ Ioo s₀ 1, 0 < limitMMap D f lam γ v r) (hs : s ∈ Ioo s₀ 1) :
    HasDerivAt (fun r ↦ phiFunc D (limitMMap D f lam γ v r))
      ((v ^ 2 / (γ * f s)) * (ell f lam γ s - limitMMap D f lam γ v s)) s := by
  let g : ℝ → ℝ := fun ρ ↦ (limitMMap D f lam γ v ρ - ell f lam γ ρ) / f ρ
  have hm_cont := limitMMap_continuousOn_of_pos_on_Ioo hD hf hreg hv hs₀ hpos
  have hsub_oc : Icc s₀ 1 ⊆ Ioc 0 1 :=
    fun _ hρ ↦ ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hs₀.1.trans hρ.1), hρ.2⟩
  have hg_cont : ContinuousOn g (Icc s₀ 1) :=
    (hm_cont.sub ((hf.base.continuousOn_ell lam γ).mono hsub_oc)).div
      (hf.base.continuousOn.mono (hsub_oc.trans Ioc_subset_Icc_self))
      fun ρ hρ ↦ (hf.base.pos ρ (hsub_oc hρ)).ne'
  have hInt : IntervalIntegrable g volume s 1 :=
    (hg_cont.mono (uIcc_of_le hs.2.le ▸ fun _ hρ ↦ ⟨hs.1.le.trans hρ.1, hρ.2⟩)).intervalIntegrable
  have h_left := intervalIntegral.integral_hasDerivAt_left hInt
    ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (hg_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
  have h_der : HasDerivAt (fun r ↦ (v ^ 2 / γ) * ∫ ρ in r..1, g ρ)
      ((v ^ 2 / (γ * f s)) * (ell f lam γ s - limitMMap D f lam γ v s)) s := by
    refine (h_left.const_mul (v ^ 2 / γ)).congr_deriv ?_
    dsimp [g]; ring
  refine h_der.congr_of_eventuallyEq
    (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) fun r hr ↦ ?_)
  exact limitMMap_integral_eq_of_pos hD hf hreg hv ⟨hs₀.1.trans hr.1.le, hr.2.le⟩
    fun u hu ↦ hpos u ⟨hr.1.trans hu.1, hu.2⟩

/-- ODE `(3.10a)` for $\mathfrak{M}$ on $(s_0, 1)$ whenever $\mathfrak{M} > 0$ on
$(s_0, 1)$. -/
theorem limitMMap_hasDerivAt_of_pos {D f : ℝ → ℝ} {a b κ lam γ v s₀ s : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam) (hreg : ParameterRegime f lam γ)
    (hv : 0 < v) (hs₀ : s₀ ∈ Icc (sMinusInf f lam) 1)
    (hpos : ∀ r ∈ Ioo s₀ 1, 0 < limitMMap D f lam γ v r) (hs : s ∈ Ioo s₀ 1) :
    HasDerivAt (limitMMap D f lam γ v)
      ((v ^ 2 / γ) * (ell f lam γ s - limitMMap D f lam γ v s) /
        (f s * limitMMap D f lam γ v s * D (limitMMap D f lam γ v s))) s := by
  have hm_oo : limitMMap D f lam γ v s ∈ Ioo 0 1 := ⟨hpos s hs, limitMMap_mem_Ico.2⟩
  have hΦ_pos : 0 < phiFunc D (limitMMap D f lam γ v s) := by
    rw [← phiFunc_zero D]
    exact hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩ (Ioo_subset_Ico_self hm_oo) hm_oo.1
  have hcomp := (hD.hasDerivAt_phiInv hΦ_pos).comp s
    (limitMMap_phi_hasDerivAt_of_pos hD hf hreg hv hs₀ hpos hs)
  refine (hcomp.congr_of_eventuallyEq (Filter.eventually_of_mem (Ioo_mem_nhds hs.1 hs.2)
    fun r _ ↦ by
      dsimp only [Function.comp_apply]
      exact (hD.phiInv_phiFunc limitMMap_mem_Ico).symm)).congr_deriv ?_
  rw [hD.phiInv_phiFunc (Ioo_subset_Ico_self hm_oo)]
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  have hs_oc : s ∈ Ioc 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans_le (hs₀.1.trans hs.1.le), hs.2.le⟩
  field_simp [(hf.base.pos s hs_oc).ne', hm_oo.1.ne', (hD.pos _ hm_oo).ne', hγ.ne']

end LocalLimitODE

end Papers.arxiv_2202_07748
