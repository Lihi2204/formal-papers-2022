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

public import Papers.arxiv_2202_07748.MMap

import PaperLib.Analysis.PlanarHamiltonian.Quadrature
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Uniform Lower Barrier $\underline{\mathfrak{M}}$ near $s = 1$

Formalization of Section 3.2, Lemma 3.2, ODE `(3.11)`, and the uniform lower barrier
`(3.12)`--`(3.13)` for $\mathfrak{M}^\varepsilon$
near $s = 1$ in Mitra, Hughes, Sonner, Eberl, and Dockery (`arXiv:2202.07748`).

## Main declarations

* `Papers.arxiv_2202_07748.lowerH`
* `Papers.arxiv_2202_07748.lowerHInv`
* `Papers.arxiv_2202_07748.lowerMMap`
* `Papers.arxiv_2202_07748.lowerMMap_phi_hasDerivAt`
* `Papers.arxiv_2202_07748.lowerMMap_phi_integral_eq`
* `Papers.arxiv_2202_07748.lemma_lowerBound`

## Source correspondence

- `ms.tex`:
  - Section 3.2: `lowerH`, `lowerHInv`, `lowerMMap`, ODE `(3.11)`, asymptotic
    estimate `(3.13)`, and uniform lower bound `lemma_lowerBound`.

## Formalization Notes

None in this module; the asymptotic estimate `(3.13)` is proved directly via the near-zero
behavior $D(m) / m^a \to L_0$ and $F(s) \ge 1 - s$ without L'H\^opital's rule.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2202_07748

/-! ## 1. The Quadrature Function `lowerH` and Its Inverse `lowerHInv` -/

section LowerQuadrature

/-- Integrand $\varrho \mapsto D(\varrho) / \varrho^{a-1}$ extended by $0$ for $\varrho \le 0$. -/
noncomputable def lowerIntegrand (D : ℝ → ℝ) (a ρ : ℝ) : ℝ :=
  if ρ ≤ 0 then 0 else D ρ / ρ ^ (a - 1)

/-- Defining equality for `lowerIntegrand`. -/
theorem lowerIntegrand_def (D : ℝ → ℝ) (a : ℝ) :
    lowerIntegrand D a = fun ρ ↦ if ρ ≤ 0 then 0 else D ρ / ρ ^ (a - 1) := by
  rfl

@[simp]
theorem lowerIntegrand_of_le_zero (D : ℝ → ℝ) (a : ℝ) {ρ : ℝ} (hρ : ρ ≤ 0) :
    lowerIntegrand D a ρ = 0 := by
  rw [lowerIntegrand_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hρ h

@[simp]
theorem lowerIntegrand_of_pos (D : ℝ → ℝ) (a : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    lowerIntegrand D a ρ = D ρ / ρ ^ (a - 1) := by
  rw [lowerIntegrand_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd hρ (not_lt_of_ge h)

/-- The quadrature integral $\underline{H}(m) = \int_0^m \frac{D(\varrho)}{\varrho^{a-1}}\,
d\varrho$ on $[0, 1)$. -/
noncomputable def lowerH (D : ℝ → ℝ) (a m : ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..m, lowerIntegrand D a ρ

/-- Defining equality for `lowerH`. -/
theorem lowerH_def (D : ℝ → ℝ) (a : ℝ) :
    lowerH D a = fun m ↦ ∫ ρ in (0 : ℝ)..m, lowerIntegrand D a ρ := by
  rfl

@[simp]
theorem lowerH_apply (D : ℝ → ℝ) (a m : ℝ) :
    lowerH D a m = ∫ ρ in (0 : ℝ)..m, lowerIntegrand D a ρ := by
  rfl

/-- Right-inverse of $\underline{H}$ on $[0, \infty)$ taking values in $[0, 1)$. -/
noncomputable def lowerHInv (D : ℝ → ℝ) (a y : ℝ) : ℝ :=
  sSup {m ∈ Ico (0 : ℝ) 1 | lowerH D a m ≤ y}

/-- Defining equality for `lowerHInv`. -/
theorem lowerHInv_def (D : ℝ → ℝ) (a : ℝ) :
    lowerHInv D a = fun y ↦ sSup {m ∈ Ico (0 : ℝ) 1 | lowerH D a m ≤ y} := by
  rfl

/-- Base value $\underline{H}(0) = 0$. -/
theorem lowerH_zero (D : ℝ → ℝ) (a : ℝ) : lowerH D a 0 = 0 := by
  rw [lowerH_apply, intervalIntegral.integral_same]

private lemma DiffusionAssump.tendsto_lowerIntegrand_zero {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) : Tendsto (lowerIntegrand D a) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨L₀, _, hL₀⟩ := hD.tendsto_zero_ratio
  refine (mul_zero L₀ ▸ hL₀.mul (continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m (hm : 0 < m)
  rw [lowerIntegrand_of_pos D a hm, id_eq, Real.rpow_sub hm a 1, Real.rpow_one]
  field_simp [hm.ne', (Real.rpow_pos_of_pos hm a).ne']

/-- Continuity of `lowerIntegrand D a` on `[0, 1)`. -/
lemma DiffusionAssump.continuousOn_lowerIntegrand {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) : ContinuousOn (lowerIntegrand D a) (Ico 0 1) := by
  intro m hm
  rcases eq_or_lt_of_le hm.1 with rfl | hm_pos
  · rw [ContinuousWithinAt, lowerIntegrand_of_le_zero D a le_rfl, Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (hD.tendsto_lowerIntegrand_zero.eventually (Metric.ball_mem_nhds 0 hε))
    refine ⟨δ, hδ_pos, fun x hx hdist ↦ ?_⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · simpa [lowerIntegrand_of_le_zero D a le_rfl] using hε
    · exact hball ⟨hdist, hx_pos⟩
  · have hcont : ContinuousOn (fun ρ ↦ D ρ / ρ ^ (a - 1)) (Ioo 0 1) :=
      (hD.continuousOn.mono Ioo_subset_Ico_self).div
        (ContinuousOn.rpow_const continuousOn_id fun ρ (hρ : ρ ∈ Ioo 0 1) ↦ Or.inl hρ.1.ne')
        fun ρ (hρ : ρ ∈ Ioo 0 1) ↦ (Real.rpow_pos_of_pos hρ.1 (a - 1)).ne'
    have hev : lowerIntegrand D a =ᶠ[𝓝 m] fun ρ ↦ D ρ / ρ ^ (a - 1) :=
      eventually_of_mem (Ioo_mem_nhds hm_pos hm.2) fun ρ hρ ↦
        lowerIntegrand_of_pos D a hρ.1
    exact ((hcont.continuousAt (Ioo_mem_nhds hm_pos hm.2)).congr_of_eventuallyEq
      hev).continuousWithinAt

/-- Derivative of `lowerH` within `[0, 1)`. -/
theorem DiffusionAssump.hasDerivWithinAt_lowerH {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) {m : ℝ} (hm : m ∈ Ico 0 1) :
    HasDerivWithinAt (lowerH D a) (lowerIntegrand D a m) (Ico 0 1) m := by
  have hcont := hD.continuousOn_lowerIntegrand
  have hInt : IntervalIntegrable (lowerIntegrand D a) volume 0 m :=
    (hcont.mono (uIcc_of_le hm.1 ▸ fun _ hρ ↦ ⟨hρ.1, hρ.2.trans_lt hm.2⟩)).intervalIntegrable
  rcases eq_or_lt_of_le hm.1 with rfl | hm_pos
  · have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Ico 0 1] 0 := nhdsWithin_le_iff.mpr (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds zero_lt_one)) fun _ hx ↦ ⟨hx.1.le, hx.2⟩)
    exact (intervalIntegral.integral_hasDerivWithinAt_right hInt
      ((hcont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ico 0).filter_mono hle)
      ((hcont 0 hm).mono_left hle)).mono Ico_subset_Ici_self
  · exact (intervalIntegral.integral_hasDerivAt_right hInt
      ((hcont.mono Ioo_subset_Ico_self).stronglyMeasurableAtFilter isOpen_Ioo m ⟨hm_pos, hm.2⟩)
      (hcont.continuousAt (mem_of_superset (Ioo_mem_nhds hm_pos hm.2)
        Ioo_subset_Ico_self))).hasDerivWithinAt

/-- Interior derivative `HasDerivAt` of `lowerH` on `(0, 1)`. -/
lemma DiffusionAssump.hasDerivAt_lowerH {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) {m : ℝ} (hm : m ∈ Ioo 0 1) :
    HasDerivAt (lowerH D a) (D m / m ^ (a - 1)) m := by
  rw [← lowerIntegrand_of_pos D a hm.1]
  exact (hD.hasDerivWithinAt_lowerH (Ioo_subset_Ico_self hm)).hasDerivAt
    (mem_of_superset (Ioo_mem_nhds hm.1 hm.2) Ioo_subset_Ico_self)

lemma DiffusionAssump.continuousOn_lowerH {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) : ContinuousOn (lowerH D a) (Ico 0 1) := fun _ hm ↦
  (hD.hasDerivWithinAt_lowerH hm).continuousWithinAt

/-- Strict monotonicity of $\underline{H}$ on $[0, 1)$. -/
theorem DiffusionAssump.strictMonoOn_lowerH {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) : StrictMonoOn (lowerH D a) (Ico 0 1) :=
  strictMonoOn_of_deriv_pos (convex_Ico 0 1) hD.continuousOn_lowerH fun m hm ↦ by
    rw [interior_Ico] at hm
    rw [(hD.hasDerivAt_lowerH hm).deriv]
    exact div_pos (hD.pos m hm) (Real.rpow_pos_of_pos hm.1 (a - 1))

/-- Comparison $\Phi(m) \le \underline{H}(m)$ on $[0, 1)$ since $\varrho^a \le 1$ on $(0, 1)$. -/
theorem DiffusionAssump.phiFunc_le_lowerH {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) {m : ℝ} (hm : m ∈ Ico 0 1) :
    phiFunc D m ≤ lowerH D a m := by
  rw [phiFunc_apply, lowerH_apply]
  have hi1 : IntervalIntegrable (fun ρ ↦ ρ * D ρ) volume 0 m :=
    (continuousOn_id.mul (hD.continuousOn.mono (uIcc_of_le hm.1 ▸
      fun _ hρ ↦ ⟨hρ.1, hρ.2.trans_lt hm.2⟩))).intervalIntegrable
  have hi2 : IntervalIntegrable (lowerIntegrand D a) volume 0 m :=
    (hD.continuousOn_lowerIntegrand.mono (uIcc_of_le hm.1 ▸
      fun _ hρ ↦ ⟨hρ.1, hρ.2.trans_lt hm.2⟩)).intervalIntegrable
  refine intervalIntegral.integral_mono_on hm.1 hi1 hi2 fun ρ hρ ↦ ?_
  rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
  · simp
  · have hρ_lt : ρ < 1 := hρ.2.trans_lt hm.2
    rw [lowerIntegrand_of_pos D a hρ_pos, le_div_iff₀ (Real.rpow_pos_of_pos hρ_pos (a - 1))]
    have hrpow_le : ρ ^ a ≤ 1 :=
      Real.rpow_le_one hρ_pos.le hρ_lt.le (zero_le_one.trans hD.one_lt_a.le)
    calc
      ρ * D ρ * ρ ^ (a - 1) = D ρ * (ρ ^ (1 : ℝ) * ρ ^ (a - 1)) := by rw [Real.rpow_one]; ring
      _ = D ρ * ρ ^ a := by rw [← Real.rpow_add hρ_pos, add_sub_cancel]
      _ ≤ D ρ * 1 := mul_le_mul_of_nonneg_left hrpow_le (hD.nonneg ρ ⟨hρ_pos.le, hρ_lt⟩)
      _ = D ρ := mul_one _

/-- Blow-up $\lim_{m \nearrow 1} \underline{H}(m) = +\infty$. -/
theorem DiffusionAssump.tendsto_lowerH_one {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) : Tendsto (lowerH D a) (𝓝[<] 1) atTop := by
  refine tendsto_atTop_mono' _ ?_ hD.tendsto_phiFunc_one
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with m hm
  exact hD.phiFunc_le_lowerH ⟨hm.1.le, hm.2⟩

private lemma lowerHInv_spec {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b)
    {y : ℝ} (hy : 0 ≤ y) : lowerHInv D a y ∈ Ico 0 1 ∧ lowerH D a (lowerHInv D a y) = y := by
  obtain ⟨m₁, hm₁_gt, hm₁_pos, hm₁_lt⟩ := ((hD.tendsto_lowerH_one.eventually
    (Ioi_mem_atTop y)).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  obtain ⟨m₀, hm₀, hm₀_eq⟩ := intermediate_value_Icc hm₁_pos.le
    (hD.continuousOn_lowerH.mono (Icc_subset_Ico_right hm₁_lt))
    (by rw [lowerH_zero]; exact ⟨hy, hm₁_gt.le⟩)
  have hm₀_ico : m₀ ∈ Ico (0 : ℝ) 1 := ⟨hm₀.1, hm₀.2.trans_lt hm₁_lt⟩
  rw [lowerHInv_def]; dsimp only
  have hset : {m ∈ Ico (0 : ℝ) 1 | lowerH D a m ≤ y} = Icc 0 m₀ := by
    ext m; constructor
    · rintro ⟨hm, hle⟩
      exact ⟨hm.1, (hD.strictMonoOn_lowerH.le_iff_le hm hm₀_ico).mp (hm₀_eq.symm ▸ hle)⟩
    · rintro hm
      have hm_ico : m ∈ Ico (0 : ℝ) 1 := ⟨hm.1, hm.2.trans_lt hm₀_ico.2⟩
      exact ⟨hm_ico, hm₀_eq ▸ hD.strictMonoOn_lowerH.monotoneOn hm_ico hm₀_ico hm.2⟩
  rw [hset, csSup_Icc hm₀_ico.1]
  exact ⟨hm₀_ico, hm₀_eq⟩

/-- Range membership $\underline{H}^{-1}(y) \in [0, 1)$ for $y \ge 0$. -/
theorem DiffusionAssump.lowerHInv_mem_Ico {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b)
    {y : ℝ} (hy : 0 ≤ y) : lowerHInv D a y ∈ Ico 0 1 := (lowerHInv_spec hD hy).1

/-- Right inverse identity $\underline{H}(\underline{H}^{-1}(y)) = y$ for $y \ge 0$. -/
theorem DiffusionAssump.lowerH_lowerHInv {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b)
    {y : ℝ} (hy : 0 ≤ y) : lowerH D a (lowerHInv D a y) = y := (lowerHInv_spec hD hy).2

/-- Left inverse identity $\underline{H}^{-1}(\underline{H}(m)) = m$ for $m \in [0, 1)$. -/
theorem DiffusionAssump.lowerHInv_lowerH {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b)
    {m : ℝ} (hm : m ∈ Ico 0 1) : lowerHInv D a (lowerH D a m) = m :=
  have hy : 0 ≤ lowerH D a m :=
    lowerH_zero D a ▸ hD.strictMonoOn_lowerH.monotoneOn ⟨le_rfl, zero_lt_one⟩ hm hm.1
  hD.strictMonoOn_lowerH.injOn (hD.lowerHInv_mem_Ico hy) hm (hD.lowerH_lowerHInv hy)

/-- Interior range membership $\underline{H}^{-1}(y) \in (0, 1)$ for $y > 0$. -/
theorem DiffusionAssump.lowerHInv_mem_Ioo {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b)
    {y : ℝ} (hy : 0 < y) : lowerHInv D a y ∈ Ioo 0 1 :=
  have hm := hD.lowerHInv_mem_Ico hy.le
  ⟨lt_of_le_of_ne hm.1 fun h0 ↦
    by linarith [h0.symm ▸ hD.lowerH_lowerHInv hy.le, lowerH_zero D a], hm.2⟩

/-- Base value $\underline{H}^{-1}(0) = 0$. -/
theorem DiffusionAssump.lowerHInv_zero {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b) :
    lowerHInv D a 0 = 0 := by
  simpa only [lowerH_zero] using hD.lowerHInv_lowerH ⟨le_rfl, zero_lt_one⟩

/-- Strict monotonicity of $\underline{H}^{-1}$ on $[0, \infty)$. -/
theorem DiffusionAssump.strictMonoOn_lowerHInv {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b) :
    StrictMonoOn (lowerHInv D a) (Ici 0) := fun _ hy₁ _ hy₂ h₁₂ ↦
  lt_of_not_ge fun hle ↦ h₁₂.not_ge <| hD.lowerH_lowerHInv hy₂ ▸ hD.lowerH_lowerHInv hy₁ ▸
    hD.strictMonoOn_lowerH.monotoneOn (hD.lowerHInv_mem_Ico hy₂) (hD.lowerHInv_mem_Ico hy₁) hle

/-- Continuity of $\underline{H}^{-1}$ on $[0, \infty)$. -/
theorem DiffusionAssump.continuousOn_lowerHInv {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b) :
    ContinuousOn (lowerHInv D a) (Ici 0) :=
  ODE.strictMono_inv_continuousOn hD.strictMonoOn_lowerH (fun _ hy ↦ hD.lowerHInv_mem_Ico hy)
    (fun _ hy ↦ hD.lowerH_lowerHInv hy) (convex_Ico 0 1)

lemma DiffusionAssump.continuousAt_lowerHInv {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b)
    {y : ℝ} (hy : 0 < y) : ContinuousAt (lowerHInv D a) y :=
  hD.continuousOn_lowerHInv.continuousAt (Ici_mem_nhds hy)

/-- Derivative $(\underline{H}^{-1})'(y) = (\underline{H}^{-1}(y))^{a-1} /
D(\underline{H}^{-1}(y))$ for $y > 0$. -/
theorem DiffusionAssump.hasDerivAt_lowerHInv {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b)
    {y : ℝ} (hy : 0 < y) :
    HasDerivAt (lowerHInv D a) ((lowerHInv D a y) ^ (a - 1) / D (lowerHInv D a y)) y := by
  have hm := hD.lowerHInv_mem_Ioo hy
  have hinv := HasDerivAt.of_local_left_inverse (hD.continuousAt_lowerHInv hy)
    (hD.hasDerivAt_lowerH hm)
    (div_pos (hD.pos _ hm) (Real.rpow_pos_of_pos hm.1 (a - 1))).ne'
    (by filter_upwards [Ioi_mem_nhds hy] with z hz using hD.lowerH_lowerHInv hz.le)
  refine hinv.congr_deriv ?_
  rw [inv_div]

private lemma DiffusionAssump.lowerH_le_quadratic_near_zero {D : ℝ → ℝ} {a b : ℝ}
    (hD : DiffusionAssump D a b) :
    ∃ L₀ > (0 : ℝ), ∃ m₀ ∈ Ioo (0 : ℝ) 1, ∀ m ∈ Ico 0 m₀,
      lowerH D a m ≤ ((L₀ + 1) / 2) * m ^ 2 := by
  obtain ⟨L₀, hL₀, hlim⟩ := hD.tendsto_zero_ratio
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hlim.eventually (Iio_mem_nhds (lt_add_one L₀)))
  let m₀ := min (δ / 2) (1 / 2)
  have hm₀_mem : m₀ ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_min (half_pos hδ_pos) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
  refine ⟨L₀, hL₀, m₀, hm₀_mem, fun m hm ↦ ?_⟩
  have hm_lt1 : m < 1 := hm.2.trans hm₀_mem.2
  have hi1 : IntervalIntegrable (lowerIntegrand D a) volume 0 m :=
    (hD.continuousOn_lowerIntegrand.mono (uIcc_of_le hm.1 ▸
      fun _ hρ ↦ ⟨hρ.1, hρ.2.trans_lt hm_lt1⟩)).intervalIntegrable
  have hi2 : IntervalIntegrable (fun ρ : ℝ ↦ (L₀ + 1) * ρ) volume 0 m :=
    (continuousOn_const.mul continuousOn_id).intervalIntegrable
  have hle_int : lowerH D a m ≤ ∫ ρ in (0 : ℝ)..m, (L₀ + 1) * ρ := by
    refine intervalIntegral.integral_mono_on hm.1 hi1 hi2 fun ρ hρ ↦ ?_
    rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
    · simp
    · have hρ_ltδ : ρ < δ :=
        (hρ.2.trans_lt hm.2).trans_le ((min_le_left _ _).trans (half_lt_self hδ_pos).le)
      have hdiv_le : D ρ / ρ ^ a ≤ L₀ + 1 := (hball ⟨Metric.mem_ball.mpr <| by
        rw [Real.dist_eq, sub_zero, abs_of_pos hρ_pos]; exact hρ_ltδ, hρ_pos⟩).le
      rw [lowerIntegrand_of_pos D a hρ_pos, Real.rpow_sub hρ_pos a 1, Real.rpow_one]
      have h_eq : D ρ / (ρ ^ a / ρ) = (D ρ / ρ ^ a) * ρ := by
        field_simp [hρ_pos.ne', (Real.rpow_pos_of_pos hρ_pos a).ne']
      rw [h_eq]
      exact mul_le_mul_of_nonneg_right hdiv_le hρ_pos.le
  rw [intervalIntegral.integral_const_mul, integral_id] at hle_int
  linarith

end LowerQuadrature

/-! ## 2. The Lower Barrier $\underline{\mathfrak{M}}$ and Lemma 3.2 -/

section LowerBarrier

/-- The explicit lower barrier $\underline{\mathfrak{M}}(s)$ solving
$\int_0^{\underline{\mathfrak{M}}(s)} \frac{D(\varrho)}{\varrho^{a-1}}\, d\varrho =
\frac{v^2}{\gamma} F(s)$ for $s \in (0, 1]$. -/
noncomputable def lowerMMap (D f : ℝ → ℝ) (a γ v s : ℝ) : ℝ :=
  lowerHInv D a ((v ^ 2 / γ) * cumulRecip f s)

/-- Defining equality for `lowerMMap`. -/
theorem lowerMMap_def (D f : ℝ → ℝ) (a γ v : ℝ) :
    lowerMMap D f a γ v = fun s ↦ lowerHInv D a ((v ^ 2 / γ) * cumulRecip f s) := by
  rfl

@[simp]
theorem lowerMMap_apply (D f : ℝ → ℝ) (a γ v s : ℝ) :
    lowerMMap D f a γ v s = lowerHInv D a ((v ^ 2 / γ) * cumulRecip f s) := by
  rfl

/-- Endpoint value $\underline{\mathfrak{M}}(1) = 0$. -/
theorem lowerMMap_one {D : ℝ → ℝ} {a b : ℝ} (hD : DiffusionAssump D a b) (f : ℝ → ℝ) (γ v : ℝ) :
    lowerMMap D f a γ v 1 = 0 := by
  rw [lowerMMap_apply, cumulRecip_one, mul_zero, hD.lowerHInv_zero]

/-- Range membership $\underline{\mathfrak{M}}(s) \in [0, 1)$ for $s \in (0, 1]$. -/
theorem lowerMMap_mem_Ico {D f : ℝ → ℝ} {a b κ : ℝ} (hD : DiffusionAssump D a b)
    (hf : SourceBaseAssump f κ) {γ v s : ℝ} (hγ : 0 < γ) (hs : s ∈ Ioc 0 1) :
    lowerMMap D f a γ v s ∈ Ico 0 1 :=
  hD.lowerHInv_mem_Ico (mul_nonneg (div_nonneg (sq_nonneg v) hγ.le) (hf.cumulRecip_nonneg hs))

/-- Interior range membership $\underline{\mathfrak{M}}(s) \in (0, 1)$ for $s \in (0, 1)$. -/
theorem lowerMMap_mem_Ioo {D f : ℝ → ℝ} {a b κ : ℝ} (hD : DiffusionAssump D a b)
    (hf : SourceBaseAssump f κ) {γ v s : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hs : s ∈ Ioo 0 1) :
    lowerMMap D f a γ v s ∈ Ioo 0 1 :=
  hD.lowerHInv_mem_Ioo (mul_pos (div_pos (sq_pos_of_pos hv) hγ) (hf.cumulRecip_pos hs))

/-- Continuity of $\underline{\mathfrak{M}}$ on $(0, 1]$. -/
theorem lowerMMap_continuousOn {D f : ℝ → ℝ} {a b κ : ℝ} (hD : DiffusionAssump D a b)
    (hf : SourceBaseAssump f κ) {γ v : ℝ} (hγ : 0 < γ) :
    ContinuousOn (lowerMMap D f a γ v) (Ioc 0 1) :=
  hD.continuousOn_lowerHInv.comp (continuousOn_const.mul hf.continuousOn_cumulRecip)
    fun _ hs ↦ mul_nonneg (div_nonneg (sq_nonneg v) hγ.le) (hf.cumulRecip_nonneg hs)

/-- Derivative of $\underline{\mathfrak{M}}$ on $(0, 1)$. -/
theorem lowerMMap_hasDerivAt {D f : ℝ → ℝ} {a b κ : ℝ} (hD : DiffusionAssump D a b)
    (hf : SourceBaseAssump f κ) {γ v s : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hs : s ∈ Ioo 0 1) :
    HasDerivAt (lowerMMap D f a γ v)
      (-(v ^ 2 / γ) * (lowerMMap D f a γ v s) ^ (a - 1) / (f s * D (lowerMMap D f a γ v s))) s := by
  have hy_pos : 0 < (v ^ 2 / γ) * cumulRecip f s :=
    mul_pos (div_pos (sq_pos_of_pos hv) hγ) (hf.cumulRecip_pos hs)
  have hy_der : HasDerivAt (fun r ↦ (v ^ 2 / γ) * cumulRecip f r) (-(v ^ 2 / γ) / f s) s :=
    ((hf.hasDerivAt_cumulRecip hs).const_mul (v ^ 2 / γ)).congr_deriv (by ring)
  have hcomp := (hD.hasDerivAt_lowerHInv hy_pos).comp s hy_der
  refine hcomp.congr_deriv ?_
  rw [← lowerMMap_apply]
  ring

/-- ODE `(3.11)` for $\Phi(\underline{\mathfrak{M}})$ on $(0, 1)$:
$\frac{d}{ds} \Phi(\underline{\mathfrak{M}}(s)) = -\frac{v^2}{\gamma}
\frac{\underline{\mathfrak{M}}(s)^a}{f(s)}$. -/
theorem lowerMMap_phi_hasDerivAt {D f : ℝ → ℝ} {a b κ : ℝ} (hD : DiffusionAssump D a b)
    (hf : SourceBaseAssump f κ) {γ v s : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hs : s ∈ Ioo 0 1) :
    HasDerivAt (fun r ↦ phiFunc D (lowerMMap D f a γ v r))
      (-(v ^ 2 / γ) * ((lowerMMap D f a γ v s) ^ a / f s)) s := by
  have hm_oo := lowerMMap_mem_Ioo hD hf hγ hv hs
  have hcomp := (hD.hasDerivAt_phiFunc hm_oo).comp s (lowerMMap_hasDerivAt hD hf hγ hv hs)
  refine hcomp.congr_deriv ?_
  have hm_pos : 0 < lowerMMap D f a γ v s := hm_oo.1
  have hD_ne : D (lowerMMap D f a γ v s) ≠ 0 := (hD.pos _ hm_oo).ne'
  have hf_ne : f s ≠ 0 := (hf.pos s (Ioo_subset_Ioc_self hs)).ne'
  have hrpow : lowerMMap D f a γ v s * (lowerMMap D f a γ v s) ^ (a - 1) =
      (lowerMMap D f a γ v s) ^ a := by
    calc
      lowerMMap D f a γ v s * (lowerMMap D f a γ v s) ^ (a - 1) =
          (lowerMMap D f a γ v s) ^ (1 : ℝ) * (lowerMMap D f a γ v s) ^ (a - 1) := by
        rw [Real.rpow_one]
      _ = (lowerMMap D f a γ v s) ^ a := by
        rw [← Real.rpow_add hm_pos, add_sub_cancel]
  calc
    lowerMMap D f a γ v s * D (lowerMMap D f a γ v s) *
        (-(v ^ 2 / γ) * (lowerMMap D f a γ v s) ^ (a - 1) /
          (f s * D (lowerMMap D f a γ v s))) =
        -(v ^ 2 / γ) *
          ((lowerMMap D f a γ v s * (lowerMMap D f a γ v s) ^ (a - 1)) / f s) *
          (D (lowerMMap D f a γ v s) / D (lowerMMap D f a γ v s)) := by ring
    _ = -(v ^ 2 / γ) * ((lowerMMap D f a γ v s) ^ a / f s) := by
      rw [hrpow, div_self hD_ne, mul_one]

/-- Integral form of `(3.11)` on $[s, 1]$ for $s \in (0, 1]$:
$\Phi(\underline{\mathfrak{M}}(s)) = \frac{v^2}{\gamma} \int_s^1
\frac{\underline{\mathfrak{M}}(\varrho)^a}{f(\varrho)}\, d\varrho$. -/
theorem lowerMMap_phi_integral_eq {D f : ℝ → ℝ} {a b κ : ℝ} (hD : DiffusionAssump D a b)
    (hf : SourceBaseAssump f κ) {γ v s : ℝ} (hγ : 0 < γ) (hv : 0 < v) (hs : s ∈ Ioc 0 1) :
    phiFunc D (lowerMMap D f a γ v s) =
      (v ^ 2 / γ) * ∫ ρ in s..1, (lowerMMap D f a γ v ρ) ^ a / f ρ := by
  have hsub : Icc s 1 ⊆ Ioc 0 1 := fun _ hρ ↦ ⟨hs.1.trans_le hρ.1, hρ.2⟩
  have hm_cont : ContinuousOn (lowerMMap D f a γ v) (Icc s 1) :=
    (lowerMMap_continuousOn hD hf hγ).mono hsub
  have hΦ_cont : ContinuousOn (fun ρ ↦ phiFunc D (lowerMMap D f a γ v ρ)) (Icc s 1) :=
    hD.continuousOn_phiFunc.comp hm_cont fun ρ hρ ↦ lowerMMap_mem_Ico hD hf hγ (hsub hρ)
  have hrpow_cont : ContinuousOn (fun ρ ↦ (lowerMMap D f a γ v ρ) ^ a) (Icc s 1) :=
    ContinuousOn.rpow_const hm_cont fun ρ hρ ↦
      Or.inr (zero_le_one.trans hD.one_lt_a.le)
  have hint_cont : ContinuousOn (fun ρ ↦ -(v ^ 2 / γ) * ((lowerMMap D f a γ v ρ) ^ a / f ρ))
      (Icc s 1) :=
    continuousOn_const.mul (hrpow_cont.div (hf.continuousOn.mono (hsub.trans Ioc_subset_Icc_self))
      fun ρ hρ ↦ (hf.pos ρ (hsub hρ)).ne')
  have hInt : IntervalIntegrable (fun ρ ↦ -(v ^ 2 / γ) * ((lowerMMap D f a γ v ρ) ^ a / f ρ))
      volume s 1 := ((uIcc_of_le hs.2).symm ▸ hint_cont).intervalIntegrable
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 hΦ_cont
    (fun ρ hρ ↦ lowerMMap_phi_hasDerivAt hD hf hγ hv ⟨lt_trans hs.1 hρ.1, hρ.2⟩) hInt
  have hneg : ∫ ρ in s..1, -(v ^ 2 / γ) * ((lowerMMap D f a γ v ρ) ^ a / f ρ) =
      -((v ^ 2 / γ) * ∫ ρ in s..1, (lowerMMap D f a γ v ρ) ^ a / f ρ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
    ring
  rw [lowerMMap_one hD f γ v, phiFunc_zero, hneg] at hFTC
  linarith

/-- Left limit $\underline{\mathfrak{M}}(s) \to 0$ as $s \nearrow 1$. -/
theorem lowerMMap_tendsto_one {D f : ℝ → ℝ} {a b κ : ℝ} (hD : DiffusionAssump D a b)
    (hf : SourceBaseAssump f κ) {γ v : ℝ} (hγ : 0 < γ) :
    Tendsto (lowerMMap D f a γ v) (𝓝[≤] 1) (𝓝 0) := by
  have hle : 𝓝[≤] (1 : ℝ) ≤ 𝓝[Ioc 0 1] 1 := nhdsWithin_le_iff.mpr (Ioc_mem_nhdsLE zero_lt_one)
  simpa only [lowerMMap_one hD f γ v] using
    ((lowerMMap_continuousOn (v := v) hD hf hγ 1 ⟨zero_lt_one, le_rfl⟩).tendsto.mono_left hle)

private lemma cumulRecip_ge_one_sub {f : ℝ → ℝ} {κ : ℝ} (hf : SourceBaseAssump f κ)
    {s : ℝ} (hs : s ∈ Ioc 0 1) : 1 - s ≤ cumulRecip f s := by
  have hsub : uIcc s 1 ⊆ Ioc 0 1 := uIcc_of_le hs.2 ▸ fun _ hρ ↦ ⟨hs.1.trans_le hρ.1, hρ.2⟩
  have hmono := intervalIntegral.integral_mono_on hs.2
    (continuousOn_const.intervalIntegrable : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume s 1)
    (hf.intervalIntegrable_inv hs ⟨zero_lt_one, le_rfl⟩)
    fun ρ hρ ↦ (one_le_inv₀ (hf.pos ρ ⟨hs.1.trans_le hρ.1, hρ.2⟩)).mpr
      (hf.mem_Icc ρ ⟨(hs.1.trans_le hρ.1).le, hρ.2⟩).2
  simpa [cumulRecip_apply] using hmono

private lemma ell_le_inv_gamma_mul_one_sub {f : ℝ → ℝ} {κ lam γ : ℝ}
    (hf : SourceAssump f κ lam) (hγ : 0 < γ) {s : ℝ} (hs : s ∈ Ioc 0 1) :
    ell f lam γ s ≤ γ⁻¹ * (1 - s) := by
  rw [ell_apply]
  exact mul_le_mul_of_nonneg_left
    (sub_le_self _ (mul_nonneg hf.lam_pos.le (hf.base.cumulRecip_nonneg hs)))
    (inv_pos.mpr hγ).le

/-- Quantitative asymptotic threshold `(3.13)`: there exists $\underline{s} \in (s_{-\infty}, 1)$
independent of $\varepsilon$ such that on $[\underline{s}, 1)$,
$\ell(s) < \underline{\mathfrak{M}}(s)$
and $1 - \underline{\mathfrak{M}}(s)^{a-1} - \ell(s)/\underline{\mathfrak{M}}(s) \ge 0$. -/
theorem lowerMMap_asymptotic_nonneg {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hγ : 0 < γ) (hv : 0 < v) :
    ∃ s_lo ∈ Ioo (sMinusInf f lam) 1, ∀ s ∈ Ico s_lo 1,
      ell f lam γ s < lowerMMap D f a γ v s ∧
      0 ≤ 1 - (lowerMMap D f a γ v s) ^ (a - 1) -
        ell f lam γ s / lowerMMap D f a γ v s := by
  obtain ⟨L₀, hL₀, m₀, hm₀, hquad⟩ := hD.lowerH_le_quadratic_near_zero
  let C : ℝ := ((L₀ + 1) / 2) / v ^ 2
  have hC_pos : 0 < C := div_pos (div_pos (by linarith) (by norm_num)) (sq_pos_of_pos hv)
  have hlim : Tendsto (lowerMMap D f a γ v) (𝓝[≤] 1) (𝓝 0) :=
    lowerMMap_tendsto_one hD hf.base hγ
  have hpow_lim : Tendsto (fun s ↦ (lowerMMap D f a γ v s) ^ (a - 1)) (𝓝[≤] 1) (𝓝 0) := by
    have h0 : (0 : ℝ) ^ (a - 1) = 0 := Real.zero_rpow (sub_pos.mpr hD.one_lt_a).ne'
    exact h0 ▸ ((Real.continuousAt_rpow_const 0 (a - 1)
      (Or.inr (sub_pos.mpr hD.one_lt_a).le)).tendsto.comp hlim)
  have hbound_lim : Tendsto
      (fun s ↦ (lowerMMap D f a γ v s) ^ (a - 1) + C * lowerMMap D f a γ v s) (𝓝[≤] 1) (𝓝 0) := by
    simpa only [add_zero, mul_zero] using hpow_lim.add (tendsto_const_nhds.mul hlim)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhdsWithin_iff.mp
    ((hlim.eventually (Iio_mem_nhds hm₀.1)).and
      (hbound_lim.eventually (Iio_mem_nhds zero_lt_one)))
  let s_lo := max ((sMinusInf f lam + 1) / 2) (1 - δ / 2)
  have hs_lo_oo : s_lo ∈ Ioo (sMinusInf f lam) 1 :=
    ⟨lt_max_of_lt_left (by linarith [hf.sMinusInf_mem_Ioo_one.2]),
     max_lt (by linarith [hf.sMinusInf_mem_Ioo_one.2]) (by linarith)⟩
  refine ⟨s_lo, hs_lo_oo, fun s hs ↦ ?_⟩
  have hs_oo : s ∈ Ioo 0 1 := ⟨hf.sMinusInf_mem_Ioo.1.trans (hs_lo_oo.1.trans_le hs.1), hs.2⟩
  have hm_oo := lowerMMap_mem_Ioo hD hf.base hγ hv hs_oo
  have hball_s := hball ⟨Metric.mem_ball.mpr (by
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hs.2)]
    linarith [hs.1, le_max_right ((sMinusInf f lam + 1) / 2) (1 - δ / 2)]), hs.2.le⟩
  have hm_lt_m₀ : lowerMMap D f a γ v s < m₀ := hball_s.1
  have hsum_lt1 : (lowerMMap D f a γ v s) ^ (a - 1) + C * lowerMMap D f a γ v s < 1 := hball_s.2
  have h_one_sub : (v ^ 2 / γ) * (1 - s) ≤ ((L₀ + 1) / 2) * (lowerMMap D f a γ v s) ^ 2 := by
    have hF := cumulRecip_ge_one_sub hf.base (Ioo_subset_Ioc_self hs_oo)
    have hy_nn : 0 ≤ (v ^ 2 / γ) * cumulRecip f s :=
      mul_nonneg (div_nonneg (sq_nonneg v) hγ.le)
        (hf.base.cumulRecip_nonneg (Ioo_subset_Ioc_self hs_oo))
    calc
      (v ^ 2 / γ) * (1 - s) ≤ (v ^ 2 / γ) * cumulRecip f s :=
        mul_le_mul_of_nonneg_left hF (div_nonneg (sq_nonneg v) hγ.le)
      _ = lowerH D a (lowerMMap D f a γ v s) := (hD.lowerH_lowerHInv hy_nn).symm
      _ ≤ ((L₀ + 1) / 2) * (lowerMMap D f a γ v s) ^ 2 :=
        hquad _ ⟨hm_oo.1.le, hm_lt_m₀⟩
  have hell_le : ell f lam γ s ≤ C * (lowerMMap D f a γ v s) ^ 2 := by
    have h1s : γ⁻¹ * (1 - s) ≤ C * (lowerMMap D f a γ v s) ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right h_one_sub (sq_pos_of_pos hv).le
      calc
        γ⁻¹ * (1 - s) = (v ^ 2 / γ) * (1 - s) / v ^ 2 := by field_simp [hv.ne']
        _ ≤ ((L₀ + 1) / 2) * (lowerMMap D f a γ v s) ^ 2 / v ^ 2 := hdiv
        _ = C * (lowerMMap D f a γ v s) ^ 2 := by dsimp [C]; ring
    exact (ell_le_inv_gamma_mul_one_sub hf hγ (Ioo_subset_Ioc_self hs_oo)).trans h1s
  have hdiv_le : ell f lam γ s / lowerMMap D f a γ v s ≤ C * lowerMMap D f a γ v s := by
    rw [div_le_iff₀ hm_oo.1]
    calc
      ell f lam γ s ≤ C * (lowerMMap D f a γ v s) ^ 2 := hell_le
      _ = C * lowerMMap D f a γ v s * lowerMMap D f a γ v s := by ring
  have hpow_nn : 0 ≤ (lowerMMap D f a γ v s) ^ (a - 1) :=
    Real.rpow_nonneg hm_oo.1.le _
  have hratio_lt : ell f lam γ s / lowerMMap D f a γ v s < 1 := by linarith
  exact ⟨(div_lt_one hm_oo.1).mp hratio_lt, by linarith⟩

/-- Uniform lower barrier: there exists $\underline{s} \in (s_{-\infty}, 1)$
independent of $\varepsilon$ such that for all $s \in [\underline{s}, 1)$ and all
$\varepsilon \in (0, 1)$, $\ell(s) < \underline{\mathfrak{M}}(s) < \mathfrak{M}^\varepsilon(s)$. -/
theorem lemma_lowerBound {D f : ℝ → ℝ} {a b κ lam γ v : ℝ}
    (hD : DiffusionAssump D a b) (hf : SourceAssump f κ lam)
    (hreg : ParameterRegime f lam γ) (hv : 0 < v) :
    ∃ s_lo ∈ Ioo (sMinusInf f lam) 1, ∀ s ∈ Ico s_lo 1,
      ell f lam γ s < lowerMMap D f a γ v s ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1, lowerMMap D f a γ v s < epsMMap D f lam γ v ε s := by
  have hγ := (parameterRegime_iff.mp hreg).2.2.1
  obtain ⟨s_lo, hs_lo_oo, hasymp⟩ := lowerMMap_asymptotic_nonneg hD hf hγ hv
  refine ⟨s_lo, hs_lo_oo, fun s hs ↦ ⟨(hasymp s hs).1, fun ε hε ↦ ?_⟩⟩
  by_contra hle; push Not at hle
  have hsub_s : Icc s_lo 1 ⊆ Icc (sMinusInf f lam) 1 := fun _ hr ↦ ⟨hs_lo_oo.1.le.trans hr.1, hr.2⟩
  have hsub_01 : Icc s_lo 1 ⊆ Ioc 0 1 :=
    fun _ hr ↦ ⟨hf.sMinusInf_mem_Ioo.1.trans (hs_lo_oo.1.trans_le hr.1), hr.2⟩
  have hMε_cont : ContinuousOn (epsMMap D f lam γ v ε) (Icc s_lo 1) :=
    (epsMMap_continuousOn hD hf hreg hv hε).mono hsub_s
  have hML_cont : ContinuousOn (lowerMMap D f a γ v) (Icc s_lo 1) :=
    (lowerMMap_continuousOn hD hf.base hγ).mono hsub_01
  let Z : Set ℝ := {r ∈ Icc s_lo 1 | epsMMap D f lam γ v ε r ≤ lowerMMap D f a γ v r}
  have hZ_closed : IsClosed Z := by
    convert (hMε_cont.sub hML_cont).preimage_isClosed_of_isClosed isClosed_Icc
      (isClosed_Iic (a := (0 : ℝ))) using 1
    ext r; simp [Z]
  have hs_Z : s ∈ Z := ⟨⟨hs.1, hs.2.le⟩, hle⟩
  let s₁ : ℝ := sSup Z
  have hs₁_Z : s₁ ∈ Z := hZ_closed.csSup_mem ⟨s, hs_Z⟩ ⟨1, fun _ hr ↦ hr.1.2⟩
  have hs₁_lt1 : s₁ < 1 := lt_of_le_of_ne hs₁_Z.1.2 fun h1 ↦ by
    have := hs₁_Z.2
    rw [h1, epsMMap_one hD hf hreg hv hε, lowerMMap_one hD f γ v] at this
    linarith [hε.1]
  have hgt_on : ∀ r ∈ Ioc s₁ 1, lowerMMap D f a γ v r < epsMMap D f lam γ v ε r := fun r hr ↦ by
    by_contra hle_r; push Not at hle_r
    have hr_Z : r ∈ Z := ⟨⟨hs₁_Z.1.1.trans hr.1.le, hr.2⟩, hle_r⟩
    exact (le_csSup (⟨1, fun _ hq ↦ hq.1.2⟩ : BddAbove Z) hr_Z).not_gt hr.1
  have hm_eq : epsMMap D f lam γ v ε s₁ = lowerMMap D f a γ v s₁ := by
    refine le_antisymm hs₁_Z.2 ?_
    have hle_nhds : 𝓝[>] s₁ ≤ 𝓝[Icc s_lo 1] s₁ := nhdsWithin_le_iff.mpr (Filter.mem_of_superset
      (inter_mem_nhdsWithin (Ioi s₁) (Iio_mem_nhds hs₁_lt1))
      fun r hr ↦ ⟨hs₁_Z.1.1.trans hr.1.le, hr.2.le⟩)
    exact le_of_tendsto_of_tendsto
      ((hML_cont s₁ hs₁_Z.1).tendsto.mono_left hle_nhds)
      ((hMε_cont s₁ hs₁_Z.1).tendsto.mono_left hle_nhds)
      (Filter.mem_of_superset (inter_mem_nhdsWithin (Ioi s₁) (Iio_mem_nhds hs₁_lt1))
        fun r hr ↦ (hgt_on r ⟨hr.1, hr.2.le⟩).le)
  have hpos_on : ∀ r ∈ Ioo s₁ 1, 0 < epsMMap D f lam γ v ε r := fun r hr ↦
    (lowerMMap_mem_Ioo hD hf.base hγ hv
      ⟨hf.sMinusInf_mem_Ioo.1.trans (hs_lo_oo.1.trans (hs₁_Z.1.1.trans_lt hr.1)), hr.2⟩).1.trans
      (hgt_on r ⟨hr.1, hr.2.le⟩)
  have hIε := epsMMap_integral_eq hD hf hreg hv hε (hsub_s hs₁_Z.1) hpos_on
  have hIL := lowerMMap_phi_integral_eq hD hf.base hγ hv (hsub_01 hs₁_Z.1)
  have hsub_integrand :
      (∫ ρ in s₁..1, (epsMMap D f lam γ v ε ρ - ell f lam γ ρ) / f ρ) -
        (∫ ρ in s₁..1, (lowerMMap D f a γ v ρ) ^ a / f ρ) ≥ 0 := by
    have hsub_s₁ : Icc s₁ 1 ⊆ Ioc 0 1 :=
      fun _ hρ ↦ hsub_01 ⟨hs₁_Z.1.1.trans hρ.1, hρ.2⟩
    have hf_cont := hf.base.continuousOn.mono (hsub_s₁.trans Ioc_subset_Icc_self)
    have hf_ne : ∀ ρ ∈ Icc s₁ 1, f ρ ≠ 0 := fun ρ hρ ↦ (hf.base.pos ρ (hsub_s₁ hρ)).ne'
    have hsub_ic : Icc s₁ 1 ⊆ Icc s_lo 1 := fun _ hρ ↦ ⟨hs₁_Z.1.1.trans hρ.1, hρ.2⟩
    have hi1 : IntervalIntegrable
        (fun ρ ↦ (epsMMap D f lam γ v ε ρ - ell f lam γ ρ) / f ρ) volume s₁ 1 :=
      ((uIcc_of_le hs₁_lt1.le).symm ▸ (((hMε_cont.mono hsub_ic).sub
        ((hf.base.continuousOn_ell lam γ).mono hsub_s₁)).div hf_cont hf_ne)).intervalIntegrable
    have hi2 : IntervalIntegrable
        (fun ρ ↦ (lowerMMap D f a γ v ρ) ^ a / f ρ) volume s₁ 1 :=
      ((uIcc_of_le hs₁_lt1.le).symm ▸ ((ContinuousOn.rpow_const (hML_cont.mono hsub_ic)
        fun _ _ ↦ Or.inr (zero_le_one.trans hD.one_lt_a.le)).div
          hf_cont hf_ne)).intervalIntegrable
    rw [← intervalIntegral.integral_sub hi1 hi2]
    refine intervalIntegral.integral_nonneg hs₁_lt1.le fun ρ hρ ↦ ?_
    rcases eq_or_lt_of_le hρ.2 with rfl | hρ_lt1
    · rw [epsMMap_one hD hf hreg hv hε, lowerMMap_one hD f γ v, ell_one, sub_zero,
        Real.zero_rpow (zero_lt_one.trans hD.one_lt_a).ne', zero_div, sub_zero]
      exact div_nonneg hε.1.le (hf.base.pos 1 ⟨zero_lt_one, le_rfl⟩).le
    · have hρ_ico : ρ ∈ Ico s_lo 1 := ⟨hs₁_Z.1.1.trans hρ.1, hρ_lt1⟩
      have hρ_oo : ρ ∈ Ioo 0 1 :=
        ⟨hf.sMinusInf_mem_Ioo.1.trans (hs_lo_oo.1.trans_le hρ_ico.1), hρ_lt1⟩
      have hmL_oo := lowerMMap_mem_Ioo hD hf.base hγ hv hρ_oo
      have hM_ge : lowerMMap D f a γ v ρ ≤ epsMMap D f lam γ v ε ρ := by
        rcases eq_or_lt_of_le hρ.1 with rfl | hgt
        · exact hm_eq.symm.le
        · exact (hgt_on ρ ⟨hgt, hρ_lt1.le⟩).le
      have hasy := (hasymp ρ hρ_ico).2
      have hdiff_nn : 0 ≤ epsMMap D f lam γ v ε ρ - ell f lam γ ρ -
          (lowerMMap D f a γ v ρ) ^ a := by
        have hrpow : (lowerMMap D f a γ v ρ) ^ a =
            lowerMMap D f a γ v ρ * (lowerMMap D f a γ v ρ) ^ (a - 1) := by
          calc
            (lowerMMap D f a γ v ρ) ^ a =
                (lowerMMap D f a γ v ρ) ^ (1 : ℝ) * (lowerMMap D f a γ v ρ) ^ (a - 1) := by
              rw [← Real.rpow_add hmL_oo.1, add_sub_cancel]
            _ = lowerMMap D f a γ v ρ * (lowerMMap D f a γ v ρ) ^ (a - 1) := by
              rw [Real.rpow_one]
        have hmul := mul_nonneg hmL_oo.1.le hasy
        rw [mul_sub, mul_sub, mul_one, mul_div_cancel₀ _ hmL_oo.1.ne', ← hrpow] at hmul
        linarith
      have hsub_eq : (epsMMap D f lam γ v ε ρ - ell f lam γ ρ) / f ρ -
          (lowerMMap D f a γ v ρ) ^ a / f ρ =
          (epsMMap D f lam γ v ε ρ - ell f lam γ ρ - (lowerMMap D f a γ v ρ) ^ a) / f ρ := by
        ring
      rw [hsub_eq]
      exact div_nonneg hdiff_nn (hf.base.pos ρ (Ioo_subset_Ioc_self hρ_oo)).le
  have hΦ_pos : 0 < phiFunc D ε :=
    phiFunc_zero D ▸ hD.strictMonoOn_phiFunc ⟨le_rfl, zero_lt_one⟩ ⟨hε.1.le, hε.2⟩ hε.1
  have hΦ_eq : phiFunc D (epsMMap D f lam γ v ε s₁) = phiFunc D (lowerMMap D f a γ v s₁) := by
    rw [hm_eq]
  have hmul_nn : 0 ≤ (v ^ 2 / γ) *
      ((∫ ρ in s₁..1, (epsMMap D f lam γ v ε ρ - ell f lam γ ρ) / f ρ) -
        (∫ ρ in s₁..1, (lowerMMap D f a γ v ρ) ^ a / f ρ)) :=
    mul_nonneg (div_nonneg (sq_nonneg v) hγ.le) hsub_integrand
  linarith

end LowerBarrier

end Papers.arxiv_2202_07748
