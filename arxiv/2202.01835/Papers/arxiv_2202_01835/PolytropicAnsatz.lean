module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andreasson, Markus Kunze, "Static
   Solutions to the Spherically Symmetric Einstein–Vlasov System: A Particle Number–Casimir
   Approach", arXiv:2202.01835, https://arxiv.org/abs/2202.01835, DOI:
   https://doi.org/10.1137/22m1522887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Analysis.Convex.Conjugate

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Polytropic Casimir Ansatz and 1D Cutoff Legendre Transforms

This module formalizes the polytropic Casimir ansatz (`\phi(s) = s_+^\sigma`, its primitive
`\Phi`, and its extended-real Legendre--Fenchel transform `\hat{\Phi}`) together with the
one-dimensional Legendre--Fenchel duality for strictly convex `C^2` singular profiles `G` on
`(0, \infty)` vanishing on `[\alpha, \infty)` and blowing up at `0^+`, from Håkan Andréasson and
Markus Kunze, *Static solutions to the spherically symmetric Einstein-Vlasov system: a
particle-number-Casimir approach* (arXiv:2202.01835).

## Main declarations

- **Polytropic Casimir constants and profile**: `casimirKappa`, `polytropicPhi`,
  `polytropicPrimitive`, `polytropicLegendre`, `polytropicLegendreReal`.
- **Polytropic Legendre duality and Young equality**: `polytropicLegendre_of_nonneg`,
  `polytropicLegendre_of_neg`, `polytropicLegendre_eq_ite`,
  `neg_polytropicPrimitive_le_polytropicLegendreReal_sub`,
  `polytropicLegendreReal_sub_eq_neg_polytropicPrimitive_iff`,
  `fenchelConjugate_flip_polytropicLegendre`.
- **Cutoff singular convex profiles and Legendre transform**: `IsCutoffConvexProfile`,
  `modelCutoffProfile`, `isCutoffConvexProfile_modelCutoffProfile`,
  `not_isCutoffConvexProfile_zero`, `cutoffExt`, `cutoffLegendre`, `cutoffDerivInv`, `cutoffCalG`,
  `fenchelConjugate_flip_cutoffLegendre`, `derivWithin_cutoffCalG_Ici`,
  `cutoffCalG_sub_mul_derivWithin`, `deriv2_cutoffCalG`.

## Source correspondence

- Section 3 (, lines 310--319, 374): `casimirKappa`, `polytropicPhi`,
  `polytropicPrimitive`, and equation  (`polytropicLegendre_of_nonneg`,
  `polytropicLegendre_of_neg`, `polytropicLegendre_eq_ite`).
- Section 7.1 (, lines 2063--2073): reflected conjugate `cutoffCalG`, boundary
  values, sign, convexity, and `s → ∞` asymptotics (`cutoffCalG_zero`, `cutoffCalG_neg_of_pos`,
  `hasDerivWithinAt_cutoffCalG_zero`, `deriv2_cutoffCalG_pos`,
  `tendsto_deriv_cutoffCalG_atTop`, `tendsto_cutoffCalG_atTop`).
- Section 7.2 (, lines 2151--2199): `cutoffLegendre`, inverse slope
  `cutoffDerivInv`, equation  (`hasDerivAt_cutoffCalG`,
  `derivWithin_cutoffCalG_Ici`), biconjugate identity `\widehat{\widehat{G}} = G`
  (`fenchelConjugate_flip_cutoffLegendre`), equation
  (`cutoffCalG_sub_mul_derivWithin`, `cutoffCalG_sub_mul_deriv`), and equation
  (`deriv2_cutoffCalG`).

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2202_01835

/-! ### Part 1: Polytropic Casimir ansatz and Legendre transform -/

section Polytropic

/-- The reduced-Lagrangian coupling constant `\kappa = (\sigma + 1) / (16 \pi^2)`. -/
noncomputable def casimirKappa (σ : ℝ) : ℝ := (σ + 1) / (16 * Real.pi ^ 2)
theorem casimirKappa_def (σ : ℝ) : casimirKappa σ = (σ + 1) / (16 * Real.pi ^ 2) := (rfl)

/-- For `\sigma > -1`, the coupling constant `\kappa` is strictly positive. -/
theorem casimirKappa_pos {σ : ℝ} (hσ : -1 < σ) : 0 < casimirKappa σ :=
  div_pos (by linarith) (by positivity)

/-- Rescaling `\kappa` by `4 \pi` yields `(\sigma + 1) / (4 \pi)`. -/
theorem four_pi_mul_casimirKappa (σ : ℝ) :
    4 * Real.pi * casimirKappa σ = (σ + 1) / (4 * Real.pi) := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; rw [casimirKappa]; field_simp; ring

/-- Rescaling `\kappa` by `16 \pi^2` recovers `\sigma + 1`. -/
theorem sixteen_pi_sq_mul_casimirKappa (σ : ℝ) : 16 * Real.pi ^ 2 * casimirKappa σ = σ + 1 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; rw [casimirKappa]; field_simp

/-- The polytropic microscopic distribution profile `\phi(s) = \max(s, 0)^\sigma`. -/
noncomputable def polytropicPhi (σ s : ℝ) : ℝ := max s 0 ^ σ
theorem polytropicPhi_def (σ s : ℝ) : polytropicPhi σ s = max s 0 ^ σ := (rfl)

@[simp, grind =] theorem polytropicPhi_of_le_zero {σ s : ℝ} (hs : s ≤ 0) (hσ : 0 < σ) :
    polytropicPhi σ s = 0 := by rw [polytropicPhi, max_eq_right hs, Real.zero_rpow hσ.ne']

/-- On `[0, \infty)`, `\phi(s)` agrees with `s^\sigma`. -/
theorem polytropicPhi_of_nonneg {σ s : ℝ} (hs : 0 ≤ s) : polytropicPhi σ s = s ^ σ := by
  rw [polytropicPhi, max_eq_left hs]

/-- The polytropic profile `\phi(\sigma, s)` is nonnegative for all `\sigma, s \in \mathbb{R}`. -/
theorem polytropicPhi_nonneg (σ s : ℝ) : 0 ≤ polytropicPhi σ s :=
  Real.rpow_nonneg (le_max_right s 0) σ

/-- For `\sigma > 0`, `\phi(s) > 0` holds if and only if `s > 0`. -/
theorem polytropicPhi_pos_iff {σ s : ℝ} (hσ : 0 < σ) : 0 < polytropicPhi σ s ↔ 0 < s := by
  rcases lt_or_ge 0 s with hs | hs
  · rw [polytropicPhi_of_nonneg hs.le]; exact ⟨fun _ ↦ hs, fun _ ↦ Real.rpow_pos_of_pos hs σ⟩
  · rw [polytropicPhi_of_le_zero hs hσ]
    exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h (not_lt.2 hs)⟩

/-- For `\sigma \ge 0`, `\phi(\sigma, \cdot)` is monotone on `\mathbb{R}`. -/
theorem polytropicPhi_mono {σ : ℝ} (hσ : 0 ≤ σ) : Monotone (polytropicPhi σ) :=
  fun a _ hab ↦ Real.rpow_le_rpow (le_max_right a 0) (max_le_max_right 0 hab) hσ

/-- For `\sigma > 0`, `\phi(\sigma, \cdot)` is continuous on `\mathbb{R}`. -/
theorem continuous_polytropicPhi {σ : ℝ} (hσ : 0 < σ) : Continuous (polytropicPhi σ) :=
  (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hσ.le

/-- At `s > 0`, `\phi(\sigma, \cdot)` has derivative `\sigma s^{\sigma - 1}`. -/
theorem hasDerivAt_polytropicPhi_of_pos {σ s : ℝ} (hs : 0 < s) :
    HasDerivAt (polytropicPhi σ) (σ * s ^ (σ - 1)) s := by
  refine (Real.hasDerivAt_rpow_const (p := σ) (Or.inl hs.ne')).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with x hx using polytropicPhi_of_nonneg hx.le

/-- At `s < 0` with `\sigma > 0`, `\phi(\sigma, \cdot)` has derivative `0`. -/
theorem hasDerivAt_polytropicPhi_of_neg {σ s : ℝ} (hs : s < 0) (hσ : 0 < σ) :
    HasDerivAt (polytropicPhi σ) 0 s := by
  refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds hs] with x hx using polytropicPhi_of_le_zero hx.le hσ

/-- For `\sigma > 1`, `\phi` has derivative `\sigma \max(s, 0)^{\sigma - 1}` on `\mathbb{R}`. -/
theorem hasDerivAt_polytropicPhi_of_one_lt {σ : ℝ} (hσ : 1 < σ) (s : ℝ) :
    HasDerivAt (polytropicPhi σ) (σ * max s 0 ^ (σ - 1)) s := by
  have hσ0 : 0 < σ := by linarith
  have hσ1 : 0 < σ - 1 := by linarith
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [max_eq_right hs.le, Real.zero_rpow hσ1.ne', mul_zero]
    exact hasDerivAt_polytropicPhi_of_neg hs hσ0
  · rw [max_self, Real.zero_rpow hσ1.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hsl : (fun t : ℝ ↦ t⁻¹ • (polytropicPhi σ (0 + t) - polytropicPhi σ 0)) =
        polytropicPhi (σ - 1) := by
      ext t; rw [zero_add, polytropicPhi_of_le_zero le_rfl hσ0, sub_zero, smul_eq_mul]
      rcases lt_or_ge 0 t with ht | ht
      · rw [polytropicPhi_of_nonneg ht.le, polytropicPhi_of_nonneg ht.le,
          Real.rpow_sub ht, Real.rpow_one, inv_mul_eq_div]
      · rw [polytropicPhi_of_le_zero ht hσ0, polytropicPhi_of_le_zero ht hσ1, mul_zero]
    have hcont : Tendsto (polytropicPhi (σ - 1)) (𝓝 0) (𝓝 (polytropicPhi (σ - 1) 0)) :=
      (continuous_polytropicPhi hσ1).continuousAt.tendsto
    rw [hsl]; rw [polytropicPhi_of_le_zero le_rfl hσ1] at hcont
    exact hcont.mono_left nhdsWithin_le_nhds
  · rw [max_eq_left hs.le]; exact hasDerivAt_polytropicPhi_of_pos hs

/-- For `\sigma > 1`, `\phi(\sigma, \cdot)` is `C^1` on `\mathbb{R}`. -/
theorem contDiff_polytropicPhi {σ : ℝ} (hσ : 1 < σ) : ContDiff ℝ 1 (polytropicPhi σ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_polytropicPhi_of_one_lt hσ s).differentiableAt, ?_⟩
  rw [funext fun s ↦ (hasDerivAt_polytropicPhi_of_one_lt hσ s).deriv]
  exact continuous_const.mul (continuous_polytropicPhi (by linarith))

/-- The polytropic Casimir primitive `\Phi(s) = \frac{1}{\sigma + 1} \max(s, 0)^{\sigma + 1}`. -/
noncomputable def polytropicPrimitive (σ s : ℝ) : ℝ := (1 / (σ + 1)) * max s 0 ^ (σ + 1)
theorem polytropicPrimitive_def (σ s : ℝ) :
    polytropicPrimitive σ s = (1 / (σ + 1)) * max s 0 ^ (σ + 1) := (rfl)

@[simp, grind =] theorem polytropicPrimitive_of_le_zero {σ s : ℝ} (hs : s ≤ 0) (hσ : -1 < σ) :
    polytropicPrimitive σ s = 0 := by
  rw [polytropicPrimitive, max_eq_right hs, Real.zero_rpow (by linarith), mul_zero]

/-- On `[0, \infty)`, `\Phi(s)` agrees with `\frac{1}{\sigma + 1} s^{\sigma + 1}`. -/
theorem polytropicPrimitive_of_nonneg {σ s : ℝ} (hs : 0 ≤ s) :
    polytropicPrimitive σ s = (1 / (σ + 1)) * s ^ (σ + 1) := by
  rw [polytropicPrimitive, max_eq_left hs]

/-- For `\sigma > -1`, the primitive `\Phi(s)` is nonnegative everywhere. -/
theorem polytropicPrimitive_nonneg {σ : ℝ} (hσ : -1 < σ) (s : ℝ) : 0 ≤ polytropicPrimitive σ s :=
  mul_nonneg (one_div_nonneg.2 (by linarith)) (Real.rpow_nonneg (le_max_right s 0) _)

/-- For `\sigma > -1`, `\Phi(s) > 0` holds if and only if `s > 0`. -/
theorem polytropicPrimitive_pos_iff {σ s : ℝ} (hσ : -1 < σ) :
    0 < polytropicPrimitive σ s ↔ 0 < s := by
  have hc : 0 < 1 / (σ + 1) := one_div_pos.2 (by linarith)
  rw [polytropicPrimitive, ← polytropicPhi_def, mul_pos_iff_of_pos_left hc]
  exact polytropicPhi_pos_iff (by linarith)

/-- For `\sigma > 0`, `\Phi` is everywhere differentiable with derivative `\phi`. -/
theorem hasDerivAt_polytropicPrimitive {σ : ℝ} (hσ : 0 < σ) (s : ℝ) :
    HasDerivAt (polytropicPrimitive σ) (polytropicPhi σ s) s := by
  have hne : σ + 1 ≠ 0 := by linarith
  refine ((hasDerivAt_polytropicPhi_of_one_lt (by linarith) s).const_mul
    (1 / (σ + 1))).congr_deriv ?_
  rw [polytropicPhi_def, add_sub_cancel_right]; field_simp

/-- For `\sigma > 0`, `\Phi` is `C^1` on `\mathbb{R}`. -/
theorem contDiff_polytropicPrimitive {σ : ℝ} (hσ : 0 < σ) : ContDiff ℝ 1 (polytropicPrimitive σ) :=
  contDiff_const.mul (contDiff_polytropicPhi (by linarith))

/-- For `\sigma > 0`, `\Phi` is convex on `\mathbb{R}`. -/
theorem convexOn_polytropicPrimitive {σ : ℝ} (hσ : 0 < σ) :
    ConvexOn ℝ Set.univ (polytropicPrimitive σ) := by
  refine MonotoneOn.convexOn_of_deriv convex_univ
    (contDiff_polytropicPrimitive hσ).continuous.continuousOn
    (fun x _ ↦ (hasDerivAt_polytropicPrimitive hσ x).differentiableAt.differentiableWithinAt) ?_
  intro x _ y _ hxy
  rw [(hasDerivAt_polytropicPrimitive hσ x).deriv, (hasDerivAt_polytropicPrimitive hσ y).deriv]
  exact polytropicPhi_mono hσ.le hxy

/-- Extended-real Legendre--Fenchel conjugate `\hat{\Phi}` of `\Phi` on `\mathbb{R}`. -/
noncomputable def polytropicLegendre (σ : ℝ) : ℝ → EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun s ↦ (polytropicPrimitive σ s : EReal))
theorem polytropicLegendre_def (σ : ℝ) : polytropicLegendre σ =
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun s ↦ (polytropicPrimitive σ s : EReal)) :=
  (rfl)

/-- Finite real formula `\frac{\sigma}{\sigma + 1} u^{1 + 1 / \sigma}` for `\hat{\Phi}(u)`. -/
noncomputable def polytropicLegendreReal (σ u : ℝ) : ℝ := (σ / (σ + 1)) * u ^ (1 + 1 / σ)
theorem polytropicLegendreReal_def (σ u : ℝ) :
    polytropicLegendreReal σ u = (σ / (σ + 1)) * u ^ (1 + 1 / σ) := (rfl)
@[simp, grind =] theorem polytropicLegendreReal_zero {σ : ℝ} (hσ : 0 < σ) :
    polytropicLegendreReal σ 0 = 0 := by
  rw [polytropicLegendreReal, Real.zero_rpow (by positivity : 0 < 1 + 1 / σ).ne', mul_zero]

/-- For `\sigma > 0` and `u \ge 0`, `\frac{\sigma}{\sigma + 1} u^{1 + 1/\sigma} \ge 0`. -/
theorem polytropicLegendreReal_nonneg {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) :
    0 ≤ polytropicLegendreReal σ u :=
  mul_nonneg (div_nonneg hσ.le (by linarith)) (Real.rpow_nonneg hu _)

@[simp] theorem polytropicLegendreReal_polytropicPhi_sub {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    polytropicLegendreReal σ (polytropicPhi σ t) - t * polytropicPhi σ t =
      -polytropicPrimitive σ t := by
  have hσ1 : σ + 1 ≠ 0 := by linarith
  rcases le_or_gt t 0 with ht | ht
  · rw [polytropicPhi_of_le_zero ht hσ, polytropicLegendreReal_zero hσ,
      polytropicPrimitive_of_le_zero ht (by linarith)]; ring
  · rw [polytropicPhi_of_nonneg ht.le, polytropicPrimitive_of_nonneg ht.le,
      polytropicLegendreReal, ← Real.rpow_mul ht.le]
    rw [show σ * (1 + 1 / σ) = σ + 1 by field_simp, show t * t ^ σ = t ^ (σ + 1) by
      rw [← Real.rpow_one_add' ht.le (by linarith), add_comm]]
    field_simp; ring
private lemma polytropicPhi_rpow_inv {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) :
    polytropicPhi σ (u ^ (1 / σ)) = u := by
  rw [polytropicPhi_of_nonneg (Real.rpow_nonneg hu _), ← Real.rpow_mul hu,
    one_div_mul_cancel hσ.ne', Real.rpow_one]
private lemma strict_min_polytropicPrimitive {σ u t : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u)
    (hne : u ≠ polytropicPhi σ t) :
    -polytropicPrimitive σ t < polytropicLegendreReal σ u - t * u := by
  rcases le_or_gt t 0 with ht | ht
  · rw [polytropicPhi_of_le_zero ht hσ] at hne
    rw [polytropicPrimitive_of_le_zero ht (by linarith), neg_zero]
    have hpos : 0 < polytropicLegendreReal σ u :=
      mul_pos (div_pos hσ (by linarith)) (Real.rpow_pos_of_pos (lt_of_le_of_ne hu hne.symm) _)
    linarith [mul_nonpos_of_nonpos_of_nonneg ht hu]
  · set s₀ : ℝ := u ^ (1 / σ)
    have hs₀_nonneg : 0 ≤ s₀ := Real.rpow_nonneg hu _
    have hs₀_phi : polytropicPhi σ s₀ = u := polytropicPhi_rpow_inv hσ hu
    have hne_s : s₀ ≠ t := fun h ↦ hne (hs₀_phi.symm.trans (congrArg _ h))
    have hbase : polytropicLegendreReal σ u = s₀ * u - polytropicPrimitive σ s₀ := by
      have h := polytropicLegendreReal_polytropicPhi_sub hσ s₀; rw [hs₀_phi] at h; linarith
    have hf : ∀ s, HasDerivAt (fun x ↦ polytropicPrimitive σ x - x * u)
        (polytropicPhi σ s - u) s := fun s ↦ by
      have h := (hasDerivAt_polytropicPrimitive hσ s).sub ((hasDerivAt_id s).mul_const u)
      rwa [one_mul] at h
    rw [hbase]
    rcases lt_or_gt_of_ne hne_s with hlt | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun x ↦ polytropicPrimitive σ x - x * u) _ hlt
        (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ hf x)
      have hc_pos : 0 < c := lt_of_le_of_lt hs₀_nonneg hc.1
      have hphi_lt : u < polytropicPhi σ c := by
        rw [← hs₀_phi, polytropicPhi_of_nonneg hs₀_nonneg, polytropicPhi_of_nonneg hc_pos.le]
        exact Real.rpow_lt_rpow hs₀_nonneg hc.1 hσ
      rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hslope; nlinarith [sub_pos.2 hlt]
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
        (fun x ↦ polytropicPrimitive σ x - x * u) _ hgt
        (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ hf x)
      have hc_pos : 0 < c := lt_trans ht hc.1
      have hphi_lt : polytropicPhi σ c < u := by
        rw [← hs₀_phi, polytropicPhi_of_nonneg (lt_trans ht hgt).le,
          polytropicPhi_of_nonneg hc_pos.le]
        exact Real.rpow_lt_rpow hc_pos.le hc.2 hσ
      rw [eq_div_iff (sub_ne_zero.2 hgt.ne')] at hslope; nlinarith [sub_pos.2 hgt]

/-- Pointwise Young variational bound `-\Phi(t) \le \hat{\Phi}_{\mathbb{R}}(u) - t u` for
`\sigma > 0` and `u \ge 0`. -/
theorem neg_polytropicPrimitive_le_polytropicLegendreReal_sub {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u)
    (t : ℝ) : -polytropicPrimitive σ t ≤ polytropicLegendreReal σ u - t * u := by
  rcases eq_or_ne u (polytropicPhi σ t) with rfl | hne
  · exact (polytropicLegendreReal_polytropicPhi_sub hσ t).symm.le
  · exact (strict_min_polytropicPrimitive hσ hu hne).le

/-- Equality in `-\Phi(t) \le \hat{\Phi}_{\mathbb{R}}(u) - t u` holds iff `u = \phi(t)`. -/
theorem polytropicLegendreReal_sub_eq_neg_polytropicPrimitive_iff {σ u : ℝ} (hσ : 0 < σ)
    (hu : 0 ≤ u) (t : ℝ) :
    polytropicLegendreReal σ u - t * u = -polytropicPrimitive σ t ↔ u = polytropicPhi σ t :=
  ⟨fun heq ↦ by by_contra hne; linarith [strict_min_polytropicPrimitive hσ hu hne],
    fun h ↦ by rw [h, polytropicLegendreReal_polytropicPhi_sub hσ]⟩

/-- For `\sigma > 0` and `u \ge 0`, `\hat{\Phi}(u) = \frac{\sigma}{\sigma + 1} u^{1 + 1/\sigma}`. -/
theorem polytropicLegendre_of_nonneg {σ u : ℝ} (hσ : 0 < σ) (hu : 0 ≤ u) :
    polytropicLegendre σ u = (polytropicLegendreReal σ u : EReal) := by
  rw [polytropicLegendre]
  refine le_antisymm (TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun s ↦ ?_) ?_
  · rw [LinearMap.mul_apply', ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith [neg_polytropicPrimitive_le_polytropicLegendreReal_sub hσ hu s]
  · set s₀ : ℝ := u ^ (1 / σ)
    have hs₀ : polytropicLegendreReal σ u = s₀ * u - polytropicPrimitive σ s₀ := by
      have h := polytropicLegendreReal_polytropicPhi_sub hσ s₀
      rw [polytropicPhi_rpow_inv hσ hu] at h; linarith
    have hle := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun s ↦ (polytropicPrimitive σ s : EReal)) s₀ u
    rwa [LinearMap.mul_apply', ← EReal.coe_sub, ← hs₀] at hle

/-- For `\sigma > 0` and `u < 0`, `\hat{\Phi}(u) = \top`. -/
theorem polytropicLegendre_of_neg {σ u : ℝ} (hσ : 0 < σ) (hu : u < 0) :
    polytropicLegendre σ u = ⊤ := by
  rw [polytropicLegendre, eq_top_iff]; refine EReal.ge_of_forall_gt_iff_ge.1 fun r _ ↦ ?_
  set s : ℝ := min 0 (r / u - 1)
  have hsu : r < s * u := by
    have := mul_lt_mul_of_neg_right ((min_le_right 0 (r / u - 1)).trans_lt (sub_one_lt _)) hu
    rwa [div_mul_cancel₀ r hu.ne] at this
  have hle := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ)
    (fun t ↦ (polytropicPrimitive σ t : EReal)) s u
  rw [LinearMap.mul_apply', polytropicPrimitive_of_le_zero (min_le_left _ _) (by linarith),
    EReal.coe_zero, sub_zero] at hle
  exact (EReal.coe_lt_coe_iff.2 hsu).le.trans hle

/-- Piecewise formula for the Legendre transform `\hat{\Phi}(u)` for `\sigma > 0`. -/
theorem polytropicLegendre_eq_ite {σ : ℝ} (hσ : 0 < σ) (u : ℝ) :
    polytropicLegendre σ u = if 0 ≤ u then (polytropicLegendreReal σ u : EReal) else ⊤ := by
  split_ifs with hu
  · exact polytropicLegendre_of_nonneg hσ hu
  · exact polytropicLegendre_of_neg hσ (lt_of_not_ge hu)

/-- Biconjugate identity `\widehat{\widehat{\Phi}} = \Phi` for `\sigma > 0`. -/
theorem fenchelConjugate_flip_polytropicLegendre {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ).flip (polytropicLegendre σ) t =
      (polytropicPrimitive σ t : EReal) := by
  refine le_antisymm (TauCeti.fenchelConjugate_flip_fenchelConjugate_le (LinearMap.mul ℝ ℝ)
    (fun s ↦ (polytropicPrimitive σ s : EReal)) t) ?_
  have hle := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ).flip (polytropicLegendre σ)
    (polytropicPhi σ t) t
  rw [LinearMap.flip_apply, LinearMap.mul_apply',
    polytropicLegendre_of_nonneg hσ (polytropicPhi_nonneg σ t), ← EReal.coe_sub] at hle
  rwa [show t * polytropicPhi σ t - polytropicLegendreReal σ (polytropicPhi σ t) =
    polytropicPrimitive σ t by linarith [polytropicLegendreReal_polytropicPhi_sub hσ t]] at hle

end Polytropic

/-! ### Part 2: 1D Legendre transform on cutoff singular profiles -/

section CutoffProfile

/-- A `C^2` profile `G : \mathbb{R} \to \mathbb{R}` on `(0, \infty)` with cutoff `\alpha > 0` that
vanishes on `[\alpha, \infty)`, is strictly positive and strictly convex (`G'' > 0`) on
`(0, \alpha)`, and diverges (`G \to +\infty`, `G' \to -\infty`) as `\varepsilon \to 0^+`. -/
structure IsCutoffConvexProfile (α : ℝ) (G : ℝ → ℝ) : Prop where
  /-- Positivity of the energy cutoff `\alpha > 0`. -/
  alpha_pos : 0 < α
  /-- `C^2` smoothness of `G` on `(0, \infty)`. -/
  contDiffOn_Ioi : ContDiffOn ℝ 2 G (Set.Ioi 0)
  /-- Vanishing of `G` at and beyond the cutoff `\alpha`. -/
  eq_zero_of_ge : ∀ ⦃ε : ℝ⦄, α ≤ ε → G ε = 0
  /-- Strict positivity of `G` on `(0, \alpha)`. -/
  pos_of_mem_Ioo : ∀ ⦃ε : ℝ⦄, ε ∈ Set.Ioo 0 α → 0 < G ε
  /-- Strict positivity of `G''` on `(0, \alpha)`. -/
  deriv2_pos_of_mem_Ioo : ∀ ⦃ε : ℝ⦄, ε ∈ Set.Ioo 0 α → 0 < deriv (deriv G) ε
  /-- Divergence `G(\varepsilon) \to +\infty` as `\varepsilon \to 0^+`. -/
  tendsto_zero_right : Filter.Tendsto G (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop
  /-- Divergence `G'(\varepsilon) \to -\infty` as `\varepsilon \to 0^+`. -/
  tendsto_deriv_zero_right : Filter.Tendsto (deriv G) (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot

theorem isCutoffConvexProfile_iff {α : ℝ} {G : ℝ → ℝ} : IsCutoffConvexProfile α G ↔
    0 < α ∧ ContDiffOn ℝ 2 G (Set.Ioi 0) ∧ (∀ ⦃ε : ℝ⦄, α ≤ ε → G ε = 0) ∧
      (∀ ⦃ε : ℝ⦄, ε ∈ Set.Ioo 0 α → 0 < G ε) ∧
      (∀ ⦃ε : ℝ⦄, ε ∈ Set.Ioo 0 α → 0 < deriv (deriv G) ε) ∧
      Tendsto G (nhdsWithin 0 (Set.Ioi 0)) atTop ∧
      Tendsto (deriv G) (nhdsWithin 0 (Set.Ioi 0)) atBot :=
  ⟨fun h ↦ ⟨h.alpha_pos, h.contDiffOn_Ioi, h.eq_zero_of_ge, h.pos_of_mem_Ioo,
    h.deriv2_pos_of_mem_Ioo, h.tendsto_zero_right, h.tendsto_deriv_zero_right⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- Model cutoff profile equal to `\max(1 - \varepsilon, 0)^3 / \varepsilon` on `(0, \infty)`. -/
noncomputable def modelCutoffProfile (ε : ℝ) : ℝ := if 0 < ε then max (1 - ε) 0 ^ 3 / ε else 0
theorem modelCutoffProfile_def (ε : ℝ) :
    modelCutoffProfile ε = if 0 < ε then max (1 - ε) 0 ^ 3 / ε else 0 := (rfl)

private lemma contDiff_max_zero_cube : ContDiff ℝ 2 (fun s : ℝ ↦ max s 0 ^ 3) := by
  have hphi : (fun s : ℝ ↦ max s 0 ^ 3) = polytropicPhi (3 : ℝ) :=
    funext fun s ↦ (Real.rpow_natCast (max s 0) 3).symm
  rw [hphi, show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_polytropicPhi_of_one_lt (by norm_num) s).differentiableAt,
    by simp, ?_⟩
  have hd : deriv (polytropicPhi (3 : ℝ)) = fun s ↦ 3 * polytropicPhi 2 s := by
    ext s; have h := (hasDerivAt_polytropicPhi_of_one_lt (σ := 3) (by norm_num) s).deriv
    norm_num [polytropicPhi_def] at h ⊢; exact h
  rw [hd]; exact contDiff_const.mul (contDiff_polytropicPhi one_lt_two)
private lemma hasDerivAt_sq_real (ε : ℝ) : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * ε) ε :=
  (((hasDerivAt_id' ε).mul (hasDerivAt_id' ε)).congr_of_eventuallyEq
    (Eventually.of_forall fun x ↦ sq x)).congr_deriv (by ring)
private lemma modelCutoffProfile_eq_on_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    modelCutoffProfile ε = ε⁻¹ - 3 + 3 * ε - ε ^ 2 := by
  have hpos : 0 < ε := hε.1
  simp only [modelCutoffProfile, hpos, ↓reduceIte, max_eq_left (sub_nonneg.2 hε.2.le)]
  field_simp; ring
private lemma hasDerivAt_modelCutoffProfile_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    HasDerivAt modelCutoffProfile (-(ε ^ 2)⁻¹ + 3 - 2 * ε) ε := by
  refine (((((hasDerivAt_inv hε.1.ne').sub_const 3).add ((hasDerivAt_id' ε).const_mul 3)).sub
    (hasDerivAt_sq_real ε)).congr_deriv (by ring)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hε.1 hε.2] with x hx using modelCutoffProfile_eq_on_Ioo hx

/-- Positive `[Nontrivial ℝ]` witness: `modelCutoffProfile` satisfies `IsCutoffConvexProfile 1`. -/
theorem isCutoffConvexProfile_modelCutoffProfile : IsCutoffConvexProfile 1 modelCutoffProfile where
  alpha_pos := zero_lt_one
  contDiffOn_Ioi :=
    ((contDiff_max_zero_cube.comp (contDiff_const.sub contDiff_id)).contDiffOn.div contDiffOn_id
      fun _ hε ↦ ne_of_gt hε).congr fun ε (hε : 0 < ε) ↦ by
        simp only [modelCutoffProfile, hε, ↓reduceIte]; rfl
  eq_zero_of_ge ε hε := by
    have hpos : 0 < ε := lt_of_lt_of_le zero_lt_one hε
    simp only [modelCutoffProfile, hpos, ↓reduceIte, max_eq_right (sub_nonpos.2 hε)]; norm_num
  pos_of_mem_Ioo ε hε := by
    have hpos : 0 < ε := hε.1
    simp only [modelCutoffProfile, hpos, ↓reduceIte, max_eq_left (sub_nonneg.2 hε.2.le)]
    exact div_pos (pow_pos (sub_pos.2 hε.2) 3) hpos
  deriv2_pos_of_mem_Ioo ε hε := by
    have hderiv_eq : deriv modelCutoffProfile =ᶠ[𝓝 ε] fun x : ℝ ↦ -(x ^ 2)⁻¹ + 3 - 2 * x := by
      filter_upwards [Ioo_mem_nhds hε.1 hε.2] with x hx
        using (hasDerivAt_modelCutoffProfile_Ioo hx).deriv
    have hd2 : HasDerivAt (fun x : ℝ ↦ -(x ^ 2)⁻¹ + 3 - 2 * x) (2 * ε / (ε ^ 2) ^ 2 - 2) ε :=
      ((((hasDerivAt_sq_real ε).inv (pow_ne_zero 2 hε.1.ne')).neg.add_const 3).sub
        ((hasDerivAt_id' ε).const_mul 2)).congr_deriv (by ring)
    have hpos : 0 < ε := hε.1
    have hlt : ε ^ 3 < 1 := pow_lt_one₀ hpos.le hε.2 (by norm_num)
    rw [(hd2.congr_of_eventuallyEq hderiv_eq).deriv,
      show 2 * ε / (ε ^ 2) ^ 2 - 2 = 2 * (1 - ε ^ 3) / ε ^ 3 by field_simp]
    exact div_pos (by linarith) (pow_pos hpos 3)
  tendsto_zero_right := by
    have hev : (fun ε : ℝ ↦ ε⁻¹ + (-3 + 3 * ε - ε ^ 2)) =ᶠ[𝓝[>] 0] modelCutoffProfile := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        using (by ring : _ = ε⁻¹ - 3 + 3 * ε - ε ^ 2).trans (modelCutoffProfile_eq_on_Ioo hε).symm
    have hcont : ContinuousAt (fun ε : ℝ ↦ -3 + 3 * ε - ε ^ 2) 0 := by fun_prop
    exact (tendsto_inv_nhdsGT_zero.atTop_add
      (hcont.tendsto.mono_left nhdsWithin_le_nhds)).congr' hev
  tendsto_deriv_zero_right := by
    have hev : (fun ε : ℝ ↦ -(ε ^ 2)⁻¹ + (3 - 2 * ε)) =ᶠ[𝓝[>] 0] deriv modelCutoffProfile := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
        using ((hasDerivAt_modelCutoffProfile_Ioo hε).deriv.trans (by ring)).symm
    have hsq : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
          nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with ε hε using pow_pos hε 2⟩
    have hcont : ContinuousAt (fun ε : ℝ ↦ 3 - 2 * ε) 0 := by fun_prop
    exact ((tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp hsq)).atBot_add
      (hcont.tendsto.mono_left nhdsWithin_le_nhds)).congr' hev

/-- Negative `[Nontrivial ℝ]` witness: `fun _ ↦ 0` fails `IsCutoffConvexProfile 1`. -/
theorem not_isCutoffConvexProfile_zero : ¬ IsCutoffConvexProfile 1 (fun _ : ℝ ↦ (0 : ℝ)) :=
  fun h ↦ lt_irrefl 0 (h.pos_of_mem_Ioo (ε := 1 / 2) ⟨by norm_num, by norm_num⟩)

section Properties
private lemma contDiffOn_deriv_Ioi {α : ℝ} {G : ℝ → ℝ} (hG : IsCutoffConvexProfile α G) :
    ContDiffOn ℝ 1 (deriv G) (Set.Ioi 0) :=
  hG.contDiffOn_Ioi.deriv_of_isOpen isOpen_Ioi (by norm_num)
private lemma hasDerivAt_of_pos {α : ℝ} {G : ℝ → ℝ} (hG : IsCutoffConvexProfile α G) {ε : ℝ}
    (hε : 0 < ε) : HasDerivAt G (deriv G ε) ε :=
  ((hG.contDiffOn_Ioi.contDiffAt (Ioi_mem_nhds hε)).differentiableAt (by norm_num)).hasDerivAt
private lemma hasDerivAt_deriv_of_pos {α : ℝ} {G : ℝ → ℝ} (hG : IsCutoffConvexProfile α G) {ε : ℝ}
    (hε : 0 < ε) : HasDerivAt (deriv G) (deriv (deriv G) ε) ε :=
  (((contDiffOn_deriv_Ioi hG).contDiffAt
    (Ioi_mem_nhds hε)).differentiableAt one_ne_zero).hasDerivAt

/-- A cutoff convex profile is nonnegative everywhere on `(0, \infty)`. -/
theorem IsCutoffConvexProfile.nonneg_of_pos {α : ℝ} {G : ℝ → ℝ} (hG : IsCutoffConvexProfile α G)
    {ε : ℝ} (hε : 0 < ε) : 0 ≤ G ε := by
  rcases lt_or_ge ε α with hlt | hge
  · exact (hG.pos_of_mem_Ioo ⟨hε, hlt⟩).le
  · rw [hG.eq_zero_of_ge hge]

section WithAlpha
variable {α : ℝ} {G : ℝ → ℝ} (hG : IsCutoffConvexProfile α G)
include hG

/-- For `\varepsilon \ge \alpha`, `G'(\varepsilon) = 0`. -/
theorem IsCutoffConvexProfile.deriv_eq_zero_of_ge {ε : ℝ} (hε : α ≤ ε) : deriv G ε = 0 := by
  have hpos : 0 < ε := lt_of_lt_of_le hG.alpha_pos hε
  have hu : UniqueDiffWithinAt ℝ (Set.Ici α) ε := uniqueDiffOn_Ici α ε hε
  have hd2 : HasDerivWithinAt G 0 (Set.Ici α) ε :=
    (hasDerivWithinAt_const ε (Set.Ici α) (0 : ℝ)).congr
      (fun x hx ↦ hG.eq_zero_of_ge hx) (hG.eq_zero_of_ge hε)
  exact ((hasDerivAt_of_pos hG hpos).hasDerivWithinAt.derivWithin hu).symm.trans
    (hd2.derivWithin hu)

/-- On `(0, \alpha]`, the derivative `G'` is strictly increasing. -/
theorem IsCutoffConvexProfile.strictMonoOn_deriv : StrictMonoOn (deriv G) (Set.Ioc 0 α) := by
  intro a ha b hb hab
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (deriv G) _ hab
    ((contDiffOn_deriv_Ioi hG).continuousOn.mono fun x hx ↦ lt_of_lt_of_le ha.1 hx.1)
    (fun x hx ↦ hasDerivAt_deriv_of_pos hG (lt_trans ha.1 hx.1))
  have hc_pos : 0 < deriv (deriv G) c :=
    hG.deriv2_pos_of_mem_Ioo ⟨lt_trans ha.1 hc.1, lt_of_lt_of_le hc.2 hb.2⟩
  rw [eq_div_iff (sub_ne_zero.2 hab.ne')] at hslope; nlinarith [sub_pos.2 hab]

/-- On `(0, \alpha)`, `G'(\varepsilon) < 0`. -/
theorem IsCutoffConvexProfile.deriv_neg_of_mem_Ioo {ε : ℝ} (hε : ε ∈ Set.Ioo 0 α) :
    deriv G ε < 0 := by
  have hlt := hG.strictMonoOn_deriv ⟨hε.1, hε.2.le⟩ ⟨hG.alpha_pos, le_rfl⟩ hε.2
  rwa [hG.deriv_eq_zero_of_ge le_rfl] at hlt

/-- On `(0, \alpha]`, `G` is strictly convex. -/
theorem IsCutoffConvexProfile.strictConvexOn_Ioc : StrictConvexOn ℝ (Set.Ioc 0 α) G :=
  (hG.strictMonoOn_deriv.mono interior_subset).strictConvexOn_of_deriv
    (convex_Ioc 0 α) (hG.contDiffOn_Ioi.continuousOn.mono Ioc_subset_Ioi_self)
end WithAlpha
private lemma monotoneOn_deriv_Ioi {α : ℝ} {G : ℝ → ℝ} (hG : IsCutoffConvexProfile α G) :
    MonotoneOn (deriv G) (Set.Ioi 0) := by
  intro a ha b hb hab
  rcases le_or_gt b α with hbα | hbα
  · exact hG.strictMonoOn_deriv.monotoneOn ⟨ha, hab.trans hbα⟩ ⟨hb, hbα⟩ hab
  · rw [hG.deriv_eq_zero_of_ge hbα.le]
    rcases lt_or_ge a α with haα | haα
    · exact (hG.deriv_neg_of_mem_Ioo ⟨ha, haα⟩).le
    · rw [hG.deriv_eq_zero_of_ge haα]

/-- On `(0, \infty)`, `G` is convex. -/
theorem IsCutoffConvexProfile.convexOn_Ioi {α : ℝ} {G : ℝ → ℝ} (hG : IsCutoffConvexProfile α G) :
    ConvexOn ℝ (Set.Ioi 0) G :=
  ((monotoneOn_deriv_Ioi hG).mono interior_subset).convexOn_of_deriv (convex_Ioi 0)
    hG.contDiffOn_Ioi.continuousOn fun _ hx ↦
      (hasDerivAt_of_pos hG (interior_subset hx)).differentiableAt.differentiableWithinAt

/-- On `(0, \infty)`, `G` is antitone (nonincreasing). -/
theorem IsCutoffConvexProfile.antitoneOn_Ioi {α : ℝ} {G : ℝ → ℝ} (hG : IsCutoffConvexProfile α G) :
    AntitoneOn G (Set.Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0) hG.contDiffOn_Ioi.continuousOn
    (fun x hx ↦ (hasDerivAt_of_pos hG (interior_subset hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rcases lt_or_ge x α with hlt | hge
  · exact (hG.deriv_neg_of_mem_Ioo ⟨interior_subset hx, hlt⟩).le
  · rw [hG.deriv_eq_zero_of_ge hge]
end Properties

/-- Extended-real extension of `G : \mathbb{R} \to \mathbb{R}` equal to `G(\varepsilon)` for
`\varepsilon > 0` and `\top` for `\varepsilon \le 0`. -/
noncomputable def cutoffExt (G : ℝ → ℝ) (ε : ℝ) : EReal := if 0 < ε then (G ε : EReal) else ⊤
theorem cutoffExt_def (G : ℝ → ℝ) (ε : ℝ) :
    cutoffExt G ε = if 0 < ε then (G ε : EReal) else ⊤ := (rfl)
@[simp, grind =] theorem cutoffExt_of_pos {G : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε) :
    cutoffExt G ε = (G ε : EReal) := by simp only [cutoffExt, hε, ↓reduceIte]
@[simp, grind =] theorem cutoffExt_of_nonpos {G : ℝ → ℝ} {ε : ℝ} (hε : ε ≤ 0) :
    cutoffExt G ε = ⊤ := by simp only [cutoffExt, not_lt.2 hε, ↓reduceIte]

/-- Extended-real Legendre--Fenchel conjugate `\hat{G}` of `cutoffExt G` on `\mathbb{R}`. -/
noncomputable def cutoffLegendre (G : ℝ → ℝ) : ℝ → EReal :=
  TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (cutoffExt G)
theorem cutoffLegendre_def (G : ℝ → ℝ) :
    cutoffLegendre G = TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (cutoffExt G) := (rfl)

/-- Right-extended inverse `(G')^{-1}(u)` on `(-\infty, 0]`: for `u < 0`, the unique point in
`(0, \alpha)` with slope `u`, and `\alpha` for `u \ge 0`. -/
noncomputable def cutoffDerivInv (α : ℝ) (G : ℝ → ℝ) (u : ℝ) : ℝ :=
  if u < 0 then sInf {ε ∈ Set.Ioo 0 α | deriv G ε = u} else α
theorem cutoffDerivInv_def (α : ℝ) (G : ℝ → ℝ) (u : ℝ) :
    cutoffDerivInv α G u = if u < 0 then sInf {ε ∈ Set.Ioo 0 α | deriv G ε = u} else α := (rfl)

@[simp, grind =] theorem cutoffDerivInv_of_nonneg {α : ℝ} {G : ℝ → ℝ} {u : ℝ} (hu : 0 ≤ u) :
    cutoffDerivInv α G u = α := by simp only [cutoffDerivInv, not_lt.2 hu, ↓reduceIte]

section Inverse

variable {α : ℝ} {G : ℝ → ℝ} (hG : IsCutoffConvexProfile α G)
include hG

private lemma existsUnique_deriv_eq_of_neg {u : ℝ} (hu : u < 0) :
    ∃ ε₀, {ε ∈ Set.Ioo 0 α | deriv G ε = u} = {ε₀} ∧ ε₀ ∈ Set.Ioo 0 α ∧ deriv G ε₀ = u := by
  have hev : ∀ᶠ ε in 𝓝[>] 0, ε ∈ Set.Ioo 0 α ∧ deriv G ε < u :=
    (Filter.eventually_mem_set.2 (Ioo_mem_nhdsGT hG.alpha_pos)).and
      (hG.tendsto_deriv_zero_right.eventually (eventually_lt_atBot u))
  obtain ⟨ε₁, hε₁_mem, hε₁_lt⟩ := hev.exists
  have hcont : ContinuousOn (deriv G) (Set.Icc ε₁ α) :=
    (contDiffOn_deriv_Ioi hG).continuousOn.mono fun x hx ↦ lt_of_lt_of_le hε₁_mem.1 hx.1
  have hu_mem : u ∈ Set.Icc (deriv G ε₁) (deriv G α) := by
    rw [hG.deriv_eq_zero_of_ge le_rfl]; exact ⟨hε₁_lt.le, hu.le⟩
  obtain ⟨ε₀, hε₀_Icc, hε₀_eq⟩ := intermediate_value_Icc hε₁_mem.2.le hcont hu_mem
  have hne₁ : ε₀ ≠ ε₁ := fun h ↦ hε₁_lt.ne (h ▸ hε₀_eq)
  have hneα : ε₀ ≠ α := fun h ↦ hu.ne (by rw [← hε₀_eq, h, hG.deriv_eq_zero_of_ge le_rfl])
  have hε₀_Ioo : ε₀ ∈ Set.Ioo 0 α :=
    ⟨lt_trans hε₁_mem.1 (lt_of_le_of_ne hε₀_Icc.1 hne₁.symm), lt_of_le_of_ne hε₀_Icc.2 hneα⟩
  refine ⟨ε₀, Set.ext fun ε ↦ ⟨fun ⟨hmem, heq⟩ ↦ ?_, fun h ↦ h ▸ ⟨hε₀_Ioo, hε₀_eq⟩⟩,
    hε₀_Ioo, hε₀_eq⟩
  exact hG.strictMonoOn_deriv.injOn ⟨hmem.1, hmem.2.le⟩
    ⟨hε₀_Ioo.1, hε₀_Ioo.2.le⟩ (heq.trans hε₀_eq.symm)

/-- For `u < 0`, `(G')^{-1}(u)` lies strictly inside `(0, \alpha)`. -/
theorem cutoffDerivInv_mem_Ioo {u : ℝ} (hu : u < 0) : cutoffDerivInv α G u ∈ Set.Ioo 0 α := by
  obtain ⟨ε₀, hset, hmem, -⟩ := existsUnique_deriv_eq_of_neg hG hu
  simp only [cutoffDerivInv, hu, ↓reduceIte, hset, csInf_singleton]; exact hmem

/-- For `u \le 0`, `(G')^{-1}(u) \in (0, \alpha]`. -/
theorem cutoffDerivInv_mem_Ioc {u : ℝ} (hu : u ≤ 0) : cutoffDerivInv α G u ∈ Set.Ioc 0 α := by
  rcases lt_or_eq_of_le hu with hlt | rfl
  · exact Ioo_subset_Ioc_self (cutoffDerivInv_mem_Ioo hG hlt)
  · rw [cutoffDerivInv_of_nonneg (G := G) le_rfl]; exact ⟨hG.alpha_pos, le_rfl⟩

@[simp] theorem deriv_cutoffDerivInv_eq {u : ℝ} (hu : u ≤ 0) :
    deriv G (cutoffDerivInv α G u) = u := by
  rcases lt_or_eq_of_le hu with hlt | rfl
  · obtain ⟨ε₀, hset, -, heq⟩ := existsUnique_deriv_eq_of_neg hG hlt
    simp only [cutoffDerivInv, hlt, ↓reduceIte, hset, csInf_singleton]; exact heq
  · rw [cutoffDerivInv_of_nonneg (G := G) le_rfl, hG.deriv_eq_zero_of_ge le_rfl]
@[simp] theorem cutoffDerivInv_deriv_eq {ε : ℝ} (hε : ε ∈ Set.Ioc 0 α) :
    cutoffDerivInv α G (deriv G ε) = ε := by
  have hu : deriv G ε ≤ 0 := by
    rcases lt_or_eq_of_le hε.2 with hlt | rfl
    · exact (hG.deriv_neg_of_mem_Ioo ⟨hε.1, hlt⟩).le
    · rw [hG.deriv_eq_zero_of_ge le_rfl]
  exact hG.strictMonoOn_deriv.injOn (cutoffDerivInv_mem_Ioc hG hu) hε
    (deriv_cutoffDerivInv_eq hG hu)

/-- The inverse `(G')^{-1}` is strictly increasing on `(-\infty, 0]`. -/
theorem strictMonoOn_cutoffDerivInv : StrictMonoOn (cutoffDerivInv α G) (Set.Iic 0) := by
  intro u₁ hu₁ u₂ hu₂ hlt; by_contra! hle
  have hmono := hG.strictMonoOn_deriv.monotoneOn
    (cutoffDerivInv_mem_Ioc hG hu₂) (cutoffDerivInv_mem_Ioc hG hu₁) hle
  rw [deriv_cutoffDerivInv_eq hG hu₂, deriv_cutoffDerivInv_eq hG hu₁] at hmono; linarith

/-- The inverse `(G')^{-1}` is continuous on `(-\infty, 0]`. -/
theorem continuousOn_cutoffDerivInv : ContinuousOn (cutoffDerivInv α G) (Set.Iic 0) := by
  intro u₀ hu₀; rw [ContinuousWithinAt, tendsto_order]
  have hε₀ : cutoffDerivInv α G u₀ ∈ Set.Ioc 0 α := cutoffDerivInv_mem_Ioc hG hu₀
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rcases le_or_gt a 0 with ha0 | ha0
    · filter_upwards [self_mem_nhdsWithin] with u hu
        using lt_of_le_of_lt ha0 (cutoffDerivInv_mem_Ioc hG hu).1
    · have ha_mem : a ∈ Set.Ioc 0 α := ⟨ha0, ha.le.trans hε₀.2⟩
      have hda_lt : deriv G a < u₀ := by
        rw [← deriv_cutoffDerivInv_eq hG hu₀]
        exact hG.strictMonoOn_deriv ha_mem hε₀ ha
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hda_lt), self_mem_nhdsWithin]
        with u hgt hu using cutoffDerivInv_deriv_eq hG ha_mem ▸
          strictMonoOn_cutoffDerivInv hG (hda_lt.le.trans hu₀) hu hgt
  · rcases lt_or_ge α b with hbα | hbα
    · filter_upwards [self_mem_nhdsWithin] with u hu
        using (cutoffDerivInv_mem_Ioc hG hu).2.trans_lt hbα
    · have hb_mem : b ∈ Set.Ioc 0 α := ⟨hε₀.1.trans hb, hbα⟩
      have hdb_gt : u₀ < deriv G b := by
        rw [← deriv_cutoffDerivInv_eq hG hu₀]
        exact hG.strictMonoOn_deriv hε₀ hb_mem hb
      have hdb_le : deriv G b ≤ 0 := by
        rcases lt_or_eq_of_le hbα with hlt | rfl
        · exact (hG.deriv_neg_of_mem_Ioo ⟨hb_mem.1, hlt⟩).le
        · rw [hG.deriv_eq_zero_of_ge le_rfl]
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hdb_gt), self_mem_nhdsWithin]
        with u hlt hu using cutoffDerivInv_deriv_eq hG hb_mem ▸
          strictMonoOn_cutoffDerivInv hG hu hdb_le hlt

/-- As `u \to -\infty`, `(G')^{-1}(u) \to 0^+`. -/
theorem tendsto_cutoffDerivInv_atBot :
    Tendsto (cutoffDerivInv α G) atBot (nhdsWithin 0 (Set.Ioi 0)) := by
  have hα : 0 < α := hG.alpha_pos
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩, ?_⟩
  · filter_upwards [Iic_mem_atBot 0] with u hu using lt_trans ha (cutoffDerivInv_mem_Ioc hG hu).1
  · set δ : ℝ := min (b / 2) (α / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hb) (half_pos hα)
    have hδ_lt_α : δ < α := (min_le_right _ _).trans_lt (half_lt_self hα)
    have hdδ_neg : deriv G δ < 0 := hG.deriv_neg_of_mem_Ioo ⟨hδ_pos, hδ_lt_α⟩
    filter_upwards [Iic_mem_atBot (deriv G δ)] with u hu
    exact ((strictMonoOn_cutoffDerivInv hG).monotoneOn (hu.trans hdδ_neg.le) hdδ_neg.le
      hu).trans_lt (by
        rw [cutoffDerivInv_deriv_eq hG ⟨hδ_pos, hδ_lt_α.le⟩]
        exact (min_le_left _ _).trans_lt (half_lt_self hb))
  · filter_upwards [Iic_mem_atBot 0] with u hu using (cutoffDerivInv_mem_Ioc hG hu).1

/-- For `u < 0`, `(G')^{-1}` has derivative `(G''((G')^{-1}(u)))^{-1}`. -/
theorem hasDerivAt_cutoffDerivInv {u : ℝ} (hu : u < 0) :
    HasDerivAt (cutoffDerivInv α G) (deriv (deriv G) (cutoffDerivInv α G u))⁻¹ u := by
  have hmem : cutoffDerivInv α G u ∈ Set.Ioo 0 α := cutoffDerivInv_mem_Ioo hG hu
  refine (hasDerivAt_deriv_of_pos hG hmem.1).of_local_left_inverse
    ((continuousOn_cutoffDerivInv hG).continuousAt (Iic_mem_nhds hu))
    (hG.deriv2_pos_of_mem_Ioo hmem).ne' ?_
  filter_upwards [Iio_mem_nhds hu] with y hy using deriv_cutoffDerivInv_eq hG hy.le

/-- The inverse `(G')^{-1}` is `C^1` on `(-\infty, 0)`. -/
theorem contDiffOn_cutoffDerivInv : ContDiffOn ℝ 1 (cutoffDerivInv α G) (Set.Iio 0) := by
  rw [contDiffOn_one_iff_derivWithin isOpen_Iio.uniqueDiffOn]
  refine ⟨fun u hu ↦ (hasDerivAt_cutoffDerivInv hG hu).differentiableAt.differentiableWithinAt, ?_⟩
  have hcont_d2 : ContinuousOn (deriv (deriv G)) (Set.Ioi 0) :=
    (contDiffOn_deriv_Ioi hG).continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  refine ((hcont_d2.comp ((continuousOn_cutoffDerivInv hG).mono Iio_subset_Iic_self)
    fun _ hu ↦ (cutoffDerivInv_mem_Ioo hG hu).1).inv₀ fun _ hu ↦
    (hG.deriv2_pos_of_mem_Ioo (cutoffDerivInv_mem_Ioo hG hu)).ne').congr ?_
  intro u hu; rw [derivWithin_of_isOpen isOpen_Iio hu, (hasDerivAt_cutoffDerivInv hG hu).deriv]; rfl

private lemma strict_min_sub_mul_of_ne {u ε : ℝ} (hu : u < 0) (hε : 0 < ε)
    (hne : ε ≠ cutoffDerivInv α G u) :
    G (cutoffDerivInv α G u) - cutoffDerivInv α G u * u < G ε - ε * u := by
  set ε₀ : ℝ := cutoffDerivInv α G u
  have hε₀ : ε₀ ∈ Set.Ioo 0 α := cutoffDerivInv_mem_Ioo hG hu
  have hd_u : deriv G ε₀ = u := deriv_cutoffDerivInv_eq hG hu.le
  have hf : ∀ x > 0, HasDerivAt (fun t ↦ G t - t * u) (deriv G x - u) x := fun x hx ↦ by
    have h := (hasDerivAt_of_pos hG hx).sub ((hasDerivAt_id x).mul_const u)
    rwa [one_mul] at h
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ G t - t * u) _ hlt
      (fun x hx ↦ (hf x (lt_of_lt_of_le hε hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hf x (lt_trans hε hx.1))
    have hlt_d : deriv G c < u :=
      hd_u ▸ hG.strictMonoOn_deriv
        ⟨lt_trans hε hc.1, hc.2.le.trans hε₀.2.le⟩ ⟨hε₀.1, hε₀.2.le⟩ hc.2
    rw [eq_div_iff (sub_ne_zero.2 hlt.ne')] at hslope; nlinarith [sub_pos.2 hlt]
  · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ G t - t * u) _ hgt
      (fun x hx ↦ (hf x (lt_of_lt_of_le hε₀.1 hx.1)).continuousAt.continuousWithinAt)
      (fun x hx ↦ hf x (lt_trans hε₀.1 hx.1))
    have hgt_d : u < deriv G c := by
      rcases le_or_gt c α with hcα | hcα
      · exact hd_u ▸ hG.strictMonoOn_deriv ⟨hε₀.1, hε₀.2.le⟩ ⟨lt_trans hε₀.1 hc.1, hcα⟩ hc.1
      · rwa [hG.deriv_eq_zero_of_ge hcα.le]
    rw [eq_div_iff (sub_ne_zero.2 hgt.ne')] at hslope; nlinarith [sub_pos.2 hgt]

/-- Variational bound `\varepsilon u - G(\varepsilon) \le \varepsilon(u) u - G(\varepsilon(u))`. -/
theorem mul_sub_le_cutoffDerivInv_mul_sub {u ε : ℝ} (hu : u < 0) (hε : 0 < ε) :
    ε * u - G ε ≤ cutoffDerivInv α G u * u - G (cutoffDerivInv α G u) := by
  rcases eq_or_ne ε (cutoffDerivInv α G u) with rfl | hne
  · exact le_rfl
  · linarith [strict_min_sub_mul_of_ne hG hu hε hne]

/-- Unique attainment of `\sup_{\varepsilon > 0} (\varepsilon u - G(\varepsilon))` for `u < 0`. -/
theorem mul_sub_eq_cutoffDerivInv_mul_sub_iff {u ε : ℝ} (hu : u < 0) (hε : 0 < ε) :
    ε * u - G ε = cutoffDerivInv α G u * u - G (cutoffDerivInv α G u) ↔
      ε = cutoffDerivInv α G u :=
  ⟨fun _ ↦ by by_contra hne; linarith [strict_min_sub_mul_of_ne hG hu hε hne],
    fun h ↦ by rw [h]⟩

/-- For `u < 0`, `\hat{G}(u) = (G')^{-1}(u) u - G((G')^{-1}(u))`. -/
theorem cutoffLegendre_of_neg {u : ℝ} (hu : u < 0) :
    cutoffLegendre G u = ((cutoffDerivInv α G u * u - G (cutoffDerivInv α G u) : ℝ) : EReal) := by
  rw [cutoffLegendre]; refine le_antisymm
    (TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun ε ↦ ?_) ?_
  · rw [LinearMap.mul_apply']
    rcases lt_or_ge 0 ε with hε | hε
    · rw [cutoffExt_of_pos hε, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      exact mul_sub_le_cutoffDerivInv_mul_sub hG hu hε
    · rw [cutoffExt_of_nonpos hε, EReal.sub_top]; exact bot_le
  · have hle := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) (cutoffExt G)
      (cutoffDerivInv α G u) u
    rwa [LinearMap.mul_apply', cutoffExt_of_pos (cutoffDerivInv_mem_Ioo hG hu).1,
      ← EReal.coe_sub] at hle

end Inverse

section Conjugate

/-- For `u > 0`, `\hat{G}(u) = \top`. -/
theorem cutoffLegendre_of_pos {α : ℝ} {G : ℝ → ℝ} (hG : IsCutoffConvexProfile α G) {u : ℝ}
    (hu : 0 < u) : cutoffLegendre G u = ⊤ := by
  rw [cutoffLegendre, eq_top_iff]; refine EReal.ge_of_forall_gt_iff_ge.1 fun r _ ↦ ?_
  set ε : ℝ := max α ((r + 1) / u)
  have hεα : α ≤ ε := le_max_left _ _
  have hεu : r < ε * u := by
    have := mul_le_mul_of_nonneg_right (le_max_right α ((r + 1) / u)) hu.le
    rw [div_mul_cancel₀ _ hu.ne'] at this; linarith
  have hle := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) (cutoffExt G) ε u
  rw [LinearMap.mul_apply', cutoffExt_of_pos (lt_of_lt_of_le hG.alpha_pos hεα),
    hG.eq_zero_of_ge hεα, EReal.coe_zero, sub_zero] at hle
  exact (EReal.coe_lt_coe_iff.2 hεu).le.trans hle

/-- For a cutoff convex profile, `\hat{G}(0) = 0`. -/
theorem cutoffLegendre_zero {α : ℝ} {G : ℝ → ℝ} (hG : IsCutoffConvexProfile α G) :
    cutoffLegendre G 0 = 0 := by
  rw [cutoffLegendre]; refine le_antisymm
    (TauCeti.fenchelConjugate_le (LinearMap.mul ℝ ℝ) fun ε ↦ ?_) ?_
  · rw [LinearMap.mul_apply', mul_zero]
    rcases lt_or_ge 0 ε with hε | hε
    · rw [cutoffExt_of_pos hε, ← EReal.coe_zero, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith [hG.nonneg_of_pos hε]
    · rw [cutoffExt_of_nonpos hε, EReal.sub_top]; exact bot_le
  · have hle := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ) (cutoffExt G) α 0
    rwa [LinearMap.mul_apply', mul_zero, cutoffExt_of_pos hG.alpha_pos,
      hG.eq_zero_of_ge le_rfl, EReal.coe_zero, sub_zero] at hle

/-- Biconjugate identity `\widehat{\widehat{G}} = G` on `\mathbb{R}` for `cutoffExt G`. -/
theorem fenchelConjugate_flip_cutoffLegendre {α : ℝ} {G : ℝ → ℝ} (hG : IsCutoffConvexProfile α G) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ).flip (cutoffLegendre G) = cutoffExt G := by
  ext ε; refine le_antisymm
    (TauCeti.fenchelConjugate_flip_fenchelConjugate_le (LinearMap.mul ℝ ℝ) (cutoffExt G) ε) ?_
  rcases lt_or_ge 0 ε with hε | hε
  · rw [cutoffExt_of_pos hε]
    rcases lt_or_ge ε α with hlt | hge
    · set u : ℝ := deriv G ε
      have hu : u < 0 := hG.deriv_neg_of_mem_Ioo ⟨hε, hlt⟩
      have hle := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ).flip (cutoffLegendre G) u ε
      rwa [LinearMap.flip_apply, LinearMap.mul_apply', cutoffLegendre_of_neg hG hu,
        cutoffDerivInv_deriv_eq hG ⟨hε, hlt.le⟩, ← EReal.coe_sub,
        show ε * u - (ε * u - G ε) = G ε by ring] at hle
    · rw [hG.eq_zero_of_ge hge, EReal.coe_zero]
      have hle := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ).flip (cutoffLegendre G) 0 ε
      rwa [LinearMap.flip_apply, LinearMap.mul_apply', mul_zero, cutoffLegendre_zero hG,
        EReal.coe_zero, sub_zero] at hle
  · rw [cutoffExt_of_nonpos hε]; refine EReal.ge_of_forall_gt_iff_ge.1 fun r _ ↦ ?_
    obtain ⟨u, hu_neg, hu_gt⟩ := ((eventually_lt_atBot 0).and
      ((hG.tendsto_zero_right.comp
        (tendsto_cutoffDerivInv_atBot hG)).eventually (eventually_gt_atTop r))).exists
    have hle := TauCeti.sub_le_fenchelConjugate (LinearMap.mul ℝ ℝ).flip (cutoffLegendre G) u ε
    rw [LinearMap.flip_apply, LinearMap.mul_apply', cutoffLegendre_of_neg hG hu_neg,
      ← EReal.coe_sub] at hle
    have hpos_inv : 0 < cutoffDerivInv α G u := (cutoffDerivInv_mem_Ioo hG hu_neg).1
    have hprod : 0 ≤ (ε - cutoffDerivInv α G u) * u :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hu_neg.le
    dsimp only [Function.comp_apply] at hu_gt
    exact (EReal.coe_lt_coe_iff.2 (by linarith)).le.trans hle

end Conjugate

/-- Reflected real-valued conjugate `\mathcal{G}(s) = \hat{G}(-s)` on `[0, \infty)`. -/
noncomputable def cutoffCalG (α : ℝ) (G : ℝ → ℝ) (s : ℝ) : ℝ :=
  -cutoffDerivInv α G (-s) * max s 0 - G (cutoffDerivInv α G (-max s 0))
theorem cutoffCalG_def (α : ℝ) (G : ℝ → ℝ) (s : ℝ) : cutoffCalG α G s =
    -cutoffDerivInv α G (-s) * max s 0 - G (cutoffDerivInv α G (-max s 0)) := (rfl)
/-- On `[0, \infty)`, `\mathcal{G}(s) = -(G')^{-1}(-s) s - G((G')^{-1}(-s))`. -/
theorem cutoffCalG_of_nonneg {α : ℝ} {G : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s) :
    cutoffCalG α G s = -cutoffDerivInv α G (-s) * s - G (cutoffDerivInv α G (-s)) := by
  rw [cutoffCalG, max_eq_left hs]

section CalG
variable {α : ℝ} {G : ℝ → ℝ} (hG : IsCutoffConvexProfile α G)
include hG

/-- For `s \le 0`, `\mathcal{G}(s) = 0`. -/
theorem cutoffCalG_of_nonpos {s : ℝ} (hs : s ≤ 0) : cutoffCalG α G s = 0 := by
  rw [cutoffCalG, max_eq_right hs, mul_zero, neg_zero, cutoffDerivInv_of_nonneg (G := G) le_rfl,
    hG.eq_zero_of_ge le_rfl, sub_zero]
@[simp, grind =] theorem cutoffCalG_zero : cutoffCalG α G 0 = 0 := cutoffCalG_of_nonpos hG le_rfl

/-- For `s \ge 0`, the coercion of `\mathcal{G}(s)` to `EReal` equals `\hat{G}(-s)`. -/
theorem coe_cutoffCalG_of_nonneg {s : ℝ} (hs : 0 ≤ s) :
    (cutoffCalG α G s : EReal) = cutoffLegendre G (-s) := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · rw [cutoffCalG_zero hG, neg_zero, cutoffLegendre_zero hG, EReal.coe_zero]
  · rw [cutoffCalG_of_nonneg hpos.le, cutoffLegendre_of_neg hG (neg_lt_zero.2 hpos)]
    congr 1; ring

/-- For `s > 0`, `\mathcal{G}(s) < 0`. -/
theorem cutoffCalG_neg_of_pos {s : ℝ} (hs : 0 < s) : cutoffCalG α G s < 0 := by
  rw [cutoffCalG_of_nonneg hs.le]
  have hmem : cutoffDerivInv α G (-s) ∈ Set.Ioo 0 α := cutoffDerivInv_mem_Ioo hG (neg_lt_zero.2 hs)
  nlinarith [hmem.1, hG.pos_of_mem_Ioo hmem]

/-- For `s > 0`, `\mathcal{G}` is differentiable at `s` with derivative `-(G')^{-1}(-s)`. -/
theorem hasDerivAt_cutoffCalG {s : ℝ} (hs : 0 < s) :
    HasDerivAt (cutoffCalG α G) (-cutoffDerivInv α G (-s)) s := by
  have hneg : -s < 0 := neg_lt_zero.2 hs
  have hmem : cutoffDerivInv α G (-s) ∈ Set.Ioo 0 α := cutoffDerivInv_mem_Ioo hG hneg
  have hφ := (hasDerivAt_cutoffDerivInv hG hneg).comp s (hasDerivAt_id' s).neg
  have hGφ : HasDerivAt (fun t ↦ G (cutoffDerivInv α G (-t)))
      ((-s) * ((deriv (deriv G) (cutoffDerivInv α G (-s)))⁻¹ * -1)) s := by
    have hdG := hasDerivAt_of_pos hG hmem.1
    rw [deriv_cutoffDerivInv_eq hG hneg.le] at hdG; exact hdG.comp s hφ
  refine (((hφ.neg.mul (hasDerivAt_id' s)).sub hGφ).congr_deriv ?_).congr_of_eventuallyEq ?_
  · dsimp only [Function.comp_apply, Pi.neg_apply]; ring
  · filter_upwards [Ioi_mem_nhds hs] with t ht using cutoffCalG_of_nonneg ht.le

/-- For `s > 0`, `\mathcal{G}'(s) = -(G')^{-1}(-s)`. -/
theorem deriv_cutoffCalG {s : ℝ} (hs : 0 < s) :
    deriv (cutoffCalG α G) s = -cutoffDerivInv α G (-s) := (hasDerivAt_cutoffCalG hG hs).deriv

/-- For `s > 0`, `\mathcal{G}'(s) \in (-\alpha, 0)`. -/
theorem deriv_cutoffCalG_mem_Ioo {s : ℝ} (hs : 0 < s) :
    deriv (cutoffCalG α G) s ∈ Set.Ioo (-α) 0 := by
  have hmem := cutoffDerivInv_mem_Ioo hG (neg_lt_zero.2 hs)
  rw [deriv_cutoffCalG hG hs]; exact ⟨neg_lt_neg hmem.2, neg_lt_zero.2 hmem.1⟩

/-- Right derivative of `\mathcal{G}` at `0`: `\mathcal{G}'(0^+) = -\alpha`. -/
theorem hasDerivWithinAt_cutoffCalG_zero :
    HasDerivWithinAt (cutoffCalG α G) (-α) (Set.Ici 0) 0 := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi]
  have hinv_zero : Tendsto (fun s : ℝ ↦ cutoffDerivInv α G (-s)) (𝓝[>] 0) (𝓝 α) := by
    have hneg : Tendsto (fun s : ℝ ↦ -s) (𝓝[>] 0) (𝓝[≤] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨by
        have hc : Tendsto (fun s : ℝ ↦ -s) (𝓝 0) (𝓝 (-(0 : ℝ))) := continuous_neg.continuousAt
        rw [neg_zero] at hc; exact hc.mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with s hs using neg_nonpos.2 hs.le⟩
    have hcomp := ((continuousOn_cutoffDerivInv hG) 0 le_rfl).tendsto.comp hneg
    rwa [cutoffDerivInv_of_nonneg (G := G) le_rfl] at hcomp
  have hquot_zero : Tendsto (fun s : ℝ ↦ G (cutoffDerivInv α G (-s)) / s) (𝓝[>] 0) (𝓝 0) := by
    have htop : Tendsto (fun s : ℝ ↦ α - cutoffDerivInv α G (-s)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := α)).sub hinv_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs using div_nonneg
        (hG.nonneg_of_pos (cutoffDerivInv_mem_Ioo hG (neg_lt_zero.2 hs)).1) hs.le
    · filter_upwards [self_mem_nhdsWithin] with s hs
      set εs : ℝ := cutoffDerivInv α G (-s)
      have hεs : εs ∈ Set.Ioo 0 α := cutoffDerivInv_mem_Ioo hG (neg_lt_zero.2 hs)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope G _ hεs.2
        (hG.contDiffOn_Ioi.continuousOn.mono fun x hx ↦ lt_of_lt_of_le hεs.1 hx.1)
        (fun x hx ↦ hasDerivAt_of_pos hG (lt_trans hεs.1 hx.1))
      rw [hG.eq_zero_of_ge le_rfl, zero_sub, eq_div_iff (sub_ne_zero.2 hεs.2.ne')] at hslope
      have hdc : -s < deriv G c :=
        deriv_cutoffDerivInv_eq hG (u := -s) (neg_nonpos.2 hs.le) ▸
          hG.strictMonoOn_deriv ⟨hεs.1, hεs.2.le⟩ ⟨lt_trans hεs.1 hc.1, hc.2.le⟩ hc.1
      rw [div_le_iff₀ hs]; nlinarith [sub_pos.2 hεs.2]
  have hsl : (fun s : ℝ ↦ -cutoffDerivInv α G (-s) - G (cutoffDerivInv α G (-s)) / s) =ᶠ[𝓝[>] 0]
      slope (cutoffCalG α G) 0 := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hne : s ≠ 0 := hs.ne'
    rw [slope_def_field, cutoffCalG_zero hG, sub_zero, sub_zero, cutoffCalG_of_nonneg hs.le]
    field_simp
  exact (by simpa using hinv_zero.neg.sub hquot_zero : Tendsto _ _ _).congr' hsl

/-- On `[0, \infty)`, `\mathcal{G}` has within-set derivative `-(G')^{-1}(-s)` for `s \ge 0`. -/
theorem hasDerivWithinAt_cutoffCalG_Ici {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (cutoffCalG α G) (-cutoffDerivInv α G (-s)) (Set.Ici 0) s := by
  rcases eq_or_lt_of_le hs with rfl | hpos
  · simpa [cutoffDerivInv_of_nonneg (G := G) le_rfl] using hasDerivWithinAt_cutoffCalG_zero hG
  · exact (hasDerivAt_cutoffCalG hG hpos).hasDerivWithinAt

/-- Formula `\mathcal{G}'(s) = -(G')^{-1}(-s)` for `derivWithin` on `[0, \infty)`. -/
theorem derivWithin_cutoffCalG_Ici {s : ℝ} (hs : 0 ≤ s) :
    derivWithin (cutoffCalG α G) (Set.Ici 0) s = -cutoffDerivInv α G (-s) :=
  (hasDerivWithinAt_cutoffCalG_Ici hG hs).derivWithin (uniqueDiffOn_Ici 0 s hs)

/-- The reflected conjugate `\mathcal{G}` is `C^1` on `[0, \infty)`. -/
theorem contDiffOn_cutoffCalG_Ici : ContDiffOn ℝ 1 (cutoffCalG α G) (Set.Ici 0) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)]
  refine ⟨fun s hs ↦ (hasDerivWithinAt_cutoffCalG_Ici hG hs).differentiableWithinAt, ?_⟩
  exact (((continuousOn_cutoffDerivInv hG).comp continuous_neg.continuousOn
    fun _ hs ↦ neg_nonpos.2 hs).neg).congr fun s hs ↦ derivWithin_cutoffCalG_Ici hG hs

/-- Legendre reciprocity `\mathcal{G}(s) - s \mathcal{G}'(s) = -G(-\mathcal{G}'(s))` on
`[0, \infty)`. -/
theorem cutoffCalG_sub_mul_derivWithin {s : ℝ} (hs : 0 ≤ s) :
    cutoffCalG α G s - s * derivWithin (cutoffCalG α G) (Set.Ici 0) s =
      -G (-derivWithin (cutoffCalG α G) (Set.Ici 0) s) := by
  rw [derivWithin_cutoffCalG_Ici hG hs, cutoffCalG_of_nonneg hs, neg_neg]; ring

/-- Interior Legendre reciprocity `\mathcal{G}(s) - s \mathcal{G}'(s) = -G(-\mathcal{G}'(s))`. -/
theorem cutoffCalG_sub_mul_deriv {s : ℝ} (hs : 0 < s) :
    cutoffCalG α G s - s * deriv (cutoffCalG α G) s = -G (-deriv (cutoffCalG α G) s) := by
  rw [deriv_cutoffCalG hG hs, cutoffCalG_of_nonneg hs.le, neg_neg]; ring

/-- The reflected conjugate `\mathcal{G}` is `C^2` on `(0, \infty)`. -/
theorem contDiffOn_cutoffCalG_Ioi : ContDiffOn ℝ 2 (cutoffCalG α G) (Set.Ioi 0) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun s hs ↦ (hasDerivAt_cutoffCalG hG hs).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  exact (((contDiffOn_cutoffDerivInv hG).comp contDiff_neg.contDiffOn
    (fun _ hs ↦ neg_lt_zero.2 hs)).neg).congr fun s hs ↦ deriv_cutoffCalG hG hs

/-- Second-derivative reciprocity `\mathcal{G}''(s) = (G''((G')^{-1}(-s)))^{-1}` for `s > 0`. -/
theorem deriv2_cutoffCalG {s : ℝ} (hs : 0 < s) :
    deriv (deriv (cutoffCalG α G)) s = (deriv (deriv G) (cutoffDerivInv α G (-s)))⁻¹ := by
  refine (((((hasDerivAt_cutoffDerivInv hG (neg_lt_zero.2 hs)).comp s
    (hasDerivAt_id' s).neg).neg).congr_deriv (by ring)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hs] with t ht using deriv_cutoffCalG hG ht

/-- For `s > 0`, `\mathcal{G}''(s) > 0`. -/
theorem deriv2_cutoffCalG_pos {s : ℝ} (hs : 0 < s) : 0 < deriv (deriv (cutoffCalG α G)) s := by
  rw [deriv2_cutoffCalG hG hs]
  exact inv_pos.2 (hG.deriv2_pos_of_mem_Ioo (cutoffDerivInv_mem_Ioo hG (neg_lt_zero.2 hs)))

/-- The within-set derivative `\mathcal{G}'` is strictly increasing on `[0, \infty)`. -/
theorem strictMonoOn_derivWithin_cutoffCalG :
    StrictMonoOn (derivWithin (cutoffCalG α G) (Set.Ici 0)) (Set.Ici 0) :=
  fun _ hs₁ _ hs₂ hlt ↦ by
    rw [derivWithin_cutoffCalG_Ici hG hs₁, derivWithin_cutoffCalG_Ici hG hs₂]
    exact neg_lt_neg (strictMonoOn_cutoffDerivInv hG (neg_nonpos.2 hs₂) (neg_nonpos.2 hs₁)
      (neg_lt_neg hlt))

/-- The reflected conjugate `\mathcal{G}` is strictly convex on `[0, \infty)`. -/
theorem strictConvexOn_cutoffCalG : StrictConvexOn ℝ (Set.Ici 0) (cutoffCalG α G) :=
  strictConvexOn_of_deriv2_pos (convex_Ici 0) (contDiffOn_cutoffCalG_Ici hG).continuousOn
    fun _ hs ↦ by rw [interior_Ici] at hs; exact deriv2_cutoffCalG_pos hG hs

/-- As `s \to +\infty`, `\mathcal{G}'(s) \to 0`. -/
theorem tendsto_deriv_cutoffCalG_atTop : Tendsto (deriv (cutoffCalG α G)) atTop (𝓝 0) := by
  have hinv : Tendsto (fun s : ℝ ↦ -cutoffDerivInv α G (-s)) atTop (𝓝 0) := by
    simpa using ((tendsto_cutoffDerivInv_atBot hG).mono_right nhdsWithin_le_nhds
      |>.comp tendsto_neg_atTop_atBot).neg
  refine hinv.congr' ?_
  filter_upwards [Ioi_mem_atTop 0] with s hs using (deriv_cutoffCalG hG hs).symm

/-- As `s \to +\infty`, `\mathcal{G}(s) \to -\infty`. -/
theorem tendsto_cutoffCalG_atTop : Tendsto (cutoffCalG α G) atTop atBot := by
  refine tendsto_atBot_mono' atTop ?_ (tendsto_neg_atTop_atBot.comp
    (hG.tendsto_zero_right.comp
      ((tendsto_cutoffDerivInv_atBot hG).comp tendsto_neg_atTop_atBot)))
  filter_upwards [Ioi_mem_atTop 0] with s (hs : 0 < s)
  rw [cutoffCalG_of_nonneg hs.le]; dsimp only [Function.comp_apply]
  nlinarith [(cutoffDerivInv_mem_Ioo hG (neg_lt_zero.2 hs)).1]
end CalG
end CutoffProfile
end Papers.arxiv_2202_01835
