module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Chopin, Mathieu Gerber,
   "Higher-order stochastic integration through cubic stratification", arXiv:2210.01554 (v2),
   https://arxiv.org/abs/2210.01554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_01554.Basic
public import Papers.arxiv_2210_01554.Stratification

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Order.IntermediateValue

/-!
# Heavy-Tailed Student-Like Diffeomorphism and Change-of-Variables

Definitions, diffeomorphism properties, change-of-variables formula, and one-dimensional
iterated-derivative growth bounds for Appendix A (`paper.tex:1780-1852`) of Chopin & Gerber
(2022), *Higher-order stochastic integration through cubic stratification*
(`arXiv:2210.01554v2`), under standard Lean axioms:

- The one-dimensional and multivariate heavy-tailed Student-like transformations
  $\psi_1 : (0, 1) \to \mathbb{R}$ and $\psi_s : (0, 1)^s \to \mathbb{R}^s$ (`paper.tex:1809`),
  the Jacobian weight $\psi_1'(u)$ and product Jacobian $\prod_{i=1}^s \psi_1'(u_i)$
  (`eq:f_trans`, `paper.tex:1815-1816`, correcting the printed $(1 - u)$ typo to $(1 - u_i)$),
  the zero-extended transformed integrand $f_{g,\psi}$ on $[0, 1]^s$, and the explicit radial
  decay exponent $c_{r,s,\tau} = (s + r)(1 + 1/\tau)$ (`paper.tex:1855-1861`).
- Smoothness, strict monotonicity, boundary blow-up limits, surjectivity onto $\mathbb{R}^s$, and
  change-of-variables identity $\mathcal{I}(f_{g,\psi}) = \int_{\mathbb{R}^s} g(x)\,\mathrm{d}x$
  (`cubeIntegral_transIntegrand`).
- Univariate iterated-derivative growth bounds (`paper.tex:1848-1852`).

## Main declarations

- `Papers.«arxiv-2210.01554».studentMap1D`, `Papers.«arxiv-2210.01554».studentMap`,
  `Papers.«arxiv-2210.01554».studentJac1D`, `Papers.«arxiv-2210.01554».studentJac`,
  `Papers.«arxiv-2210.01554».transIntegrand`, `Papers.«arxiv-2210.01554».radialDecayExponent`.
- `Papers.«arxiv-2210.01554».contDiffOn_studentMap1D`,
  `Papers.«arxiv-2210.01554».hasDerivAt_studentMap1D`,
  `Papers.«arxiv-2210.01554».bijOn_studentMap`,
  `Papers.«arxiv-2210.01554».cubeIntegral_transIntegrand`.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Set
open scoped BigOperators Topology Nat

namespace Papers.arxiv_2210_01554

/-! ### Definitions: Student-Like Transformation, Jacobian Weight, and Transformed Integrand -/

section Definitions

/-- One-dimensional Student-like transformation
$\psi_1(u) := (2u - 1) / (u^\tau (1 - u)^\tau)$ (`paper.tex:1809`). -/
def studentMap1D (τ u : ℝ) : ℝ :=
  (2 * u - 1) / (u ^ τ * (1 - u) ^ τ)

@[simp, grind =]
theorem studentMap1D_apply (τ u : ℝ) :
    studentMap1D τ u = (2 * u - 1) / (u ^ τ * (1 - u) ^ τ) := by
  rw [studentMap1D]

theorem studentMap1D_def (τ : ℝ) :
    studentMap1D τ = fun u ↦ (2 * u - 1) / (u ^ τ * (1 - u) ^ τ) := by
  ext u
  exact studentMap1D_apply τ u

/-- Multivariate Student-like transformation $\psi_s : (0, 1)^s \to \mathbb{R}^s$
(`paper.tex:1809`). -/
def studentMap {s : ℕ} (τ : ℝ) (u : Fin s → ℝ) : Fin s → ℝ :=
  fun i ↦ studentMap1D τ (u i)

@[simp, grind =]
theorem studentMap_apply {s : ℕ} (τ : ℝ) (u : Fin s → ℝ) (i : Fin s) :
    studentMap τ u i = studentMap1D τ (u i) := by
  rw [studentMap]

theorem studentMap_def {s : ℕ} (τ : ℝ) :
    studentMap (s := s) τ = fun u i ↦ studentMap1D τ (u i) := by
  ext u i
  exact studentMap_apply τ u i

/-- One-dimensional Jacobian weight
$\psi_1'(u) = 2 / (u^\tau (1 - u)^\tau) + \tau (2u - 1)^2 / (u^{\tau + 1} (1 - u)^{\tau + 1})$
(`eq:f_trans`, `paper.tex:1815-1816`). -/
def studentJac1D (τ u : ℝ) : ℝ :=
  2 / (u ^ τ * (1 - u) ^ τ) + τ * (2 * u - 1) ^ 2 / (u ^ (τ + 1) * (1 - u) ^ (τ + 1))

@[simp, grind =]
theorem studentJac1D_apply (τ u : ℝ) :
    studentJac1D τ u =
      2 / (u ^ τ * (1 - u) ^ τ) + τ * (2 * u - 1) ^ 2 / (u ^ (τ + 1) * (1 - u) ^ (τ + 1)) := by
  rw [studentJac1D]

theorem studentJac1D_def (τ : ℝ) :
    studentJac1D τ = fun u ↦
      2 / (u ^ τ * (1 - u) ^ τ) + τ * (2 * u - 1) ^ 2 / (u ^ (τ + 1) * (1 - u) ^ (τ + 1)) := by
  ext u
  exact studentJac1D_apply τ u

/-- Product Jacobian weight $\prod_{i=1}^s \psi_1'(u_i)$ (`eq:f_trans`, `paper.tex:1815`). -/
def studentJac {s : ℕ} (τ : ℝ) (u : Fin s → ℝ) : ℝ :=
  ∏ i : Fin s, studentJac1D τ (u i)

@[simp, grind =]
theorem studentJac_apply {s : ℕ} (τ : ℝ) (u : Fin s → ℝ) :
    studentJac τ u = ∏ i : Fin s, studentJac1D τ (u i) := by
  rw [studentJac]

theorem studentJac_def {s : ℕ} (τ : ℝ) :
    studentJac (s := s) τ = fun u ↦ ∏ i : Fin s, studentJac1D τ (u i) := by
  ext u
  exact studentJac_apply τ u

/-- Transformed integrand $f_{g,\psi}$ on $[0, 1]^s$, extended by $0$ outside $(0, 1)^s$
(`eq:f_trans`, `paper.tex:1811-1817`). -/
def transIntegrand {s : ℕ} (τ : ℝ) (g : (Fin s → ℝ) → ℝ) (u : Fin s → ℝ) : ℝ := by
  classical
  exact if u ∈ interior (QMC.unitCube s) then g (studentMap τ u) * studentJac τ u else 0

@[simp, grind =]
theorem transIntegrand_of_mem_interior {s : ℕ} (τ : ℝ) (g : (Fin s → ℝ) → ℝ)
    {u : Fin s → ℝ} (hu : u ∈ interior (QMC.unitCube s)) :
    transIntegrand τ g u = g (studentMap τ u) * studentJac τ u := by
  classical
  rw [transIntegrand]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hu h

@[simp, grind =]
theorem transIntegrand_of_notMem_interior {s : ℕ} (τ : ℝ) (g : (Fin s → ℝ) → ℝ)
    {u : Fin s → ℝ} (hu : u ∉ interior (QMC.unitCube s)) :
    transIntegrand τ g u = 0 := by
  classical
  rw [transIntegrand]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hu

/-- Explicit finite decay exponent $c_{r,s,\tau} := (s + r)(1 + 1/\tau)$ sufficient for
Proposition `prop:Rs` under radial polynomial decay (`paper.tex:1855-1861`). -/
def radialDecayExponent (r s : ℕ) (τ : ℝ) : ℝ :=
  ((s : ℝ) + (r : ℝ)) * (1 + 1 / τ)

theorem radialDecayExponent_def (r s : ℕ) (τ : ℝ) :
    radialDecayExponent r s τ = ((s : ℝ) + (r : ℝ)) * (1 + 1 / τ) := by
  rw [radialDecayExponent]

theorem radialDecayExponent_pos {r s : ℕ} (hr : 1 ≤ r) {τ : ℝ} (hτ : 0 < τ) :
    0 < radialDecayExponent r s τ := by
  rw [radialDecayExponent]
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  positivity

/-- The threshold exponent $c_{r,s,\tau}$ strictly decreases with $\tau > 0$
(`paper.tex:1860`). -/
theorem radialDecayExponent_anti {r s : ℕ} (hr : 1 ≤ r) {τ₁ τ₂ : ℝ}
    (hτ₁ : 0 < τ₁) (hτ : τ₁ < τ₂) :
    radialDecayExponent r s τ₂ < radialDecayExponent r s τ₁ := by
  rw [radialDecayExponent, radialDecayExponent]
  have hsr : (0 : ℝ) < (s : ℝ) + (r : ℝ) := by
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
    linarith
  have hinv : 1 / τ₂ < 1 / τ₁ := one_div_lt_one_div_of_lt hτ₁ hτ
  nlinarith

end Definitions

/-! ### One-Dimensional Diffeomorphism Properties of `studentMap1D` -/

section OneDimDiffeo

private lemma studentMap1D_eq_mul_rpow {τ u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    studentMap1D τ u = (2 * u - 1) * (u ^ (-τ) * (1 - u) ^ (-τ)) := by
  have hu0 : 0 ≤ u := hu.1.le
  have h1u0 : 0 ≤ 1 - u := (sub_pos.mpr hu.2).le
  rw [studentMap1D_apply, Real.rpow_neg hu0, Real.rpow_neg h1u0, div_eq_mul_inv, mul_inv]

/-- `studentMap1D τ` is smooth (`C^⊤`) on `(0, 1)`. -/
theorem contDiffOn_studentMap1D (τ : ℝ) :
    ContDiffOn ℝ ⊤ (studentMap1D τ) (Ioo (0 : ℝ) 1) := by
  have h1 : ContDiffOn ℝ ⊤ (fun u : ℝ ↦ u ^ (-τ)) (Ioo (0 : ℝ) 1) :=
    contDiffOn_id.rpow_const_of_ne fun u hu ↦ hu.1.ne'
  have h2 : ContDiffOn ℝ ⊤ (fun u : ℝ ↦ (1 - u) ^ (-τ)) (Ioo (0 : ℝ) 1) :=
    (contDiff_const.sub contDiff_id).contDiffOn.rpow_const_of_ne fun u hu ↦
      (sub_pos.mpr hu.2).ne'
  have hlin : ContDiffOn ℝ ⊤ (fun u : ℝ ↦ 2 * u - 1) (Ioo (0 : ℝ) 1) :=
    ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffOn
  exact (hlin.mul (h1.mul h2)).congr fun _ hu ↦ studentMap1D_eq_mul_rpow hu

/-- Derivative of `studentMap1D τ` on `(0, 1)` equals `studentJac1D τ u`. -/
theorem hasDerivAt_studentMap1D (τ : ℝ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (studentMap1D τ) (studentJac1D τ u) u := by
  have hu_pos : 0 < u := hu.1
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
  have hd1 : HasDerivAt (fun x : ℝ ↦ x ^ (-τ)) (1 * (-τ) * u ^ (-τ - 1)) u :=
    (hasDerivAt_id u).rpow_const (Or.inl hu_pos.ne')
  have hd2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ (-τ)) ((-1) * (-τ) * (1 - u) ^ (-τ - 1)) u :=
    ((hasDerivAt_id u).const_sub 1).rpow_const (Or.inl h1u_pos.ne')
  have hd_lin : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul 2).sub_const 1
  have hd := hd_lin.mul (hd1.mul hd2)
  have hev : (fun x ↦ (2 * x - 1) * (x ^ (-τ) * (1 - x) ^ (-τ))) =ᶠ[𝓝 u] studentMap1D τ := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
    exact (studentMap1D_eq_mul_rpow hx).symm
  refine (hd.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  change 2 * (u ^ (-τ) * (1 - u) ^ (-τ)) +
      (2 * u - 1) * (1 * (-τ) * u ^ (-τ - 1) * (1 - u) ^ (-τ) +
        u ^ (-τ) * ((-1) * (-τ) * (1 - u) ^ (-τ - 1))) = studentJac1D τ u
  have hr1 : u ^ (-τ) = (u ^ τ)⁻¹ := Real.rpow_neg hu_pos.le τ
  have hr2 : (1 - u) ^ (-τ) = ((1 - u) ^ τ)⁻¹ := Real.rpow_neg h1u_pos.le τ
  have hr3 : u ^ (-τ - 1) = (u ^ (τ + 1))⁻¹ := by
    rw [show -τ - 1 = -(τ + 1) by ring, Real.rpow_neg hu_pos.le]
  have hr4 : (1 - u) ^ (-τ - 1) = ((1 - u) ^ (τ + 1))⁻¹ := by
    rw [show -τ - 1 = -(τ + 1) by ring, Real.rpow_neg h1u_pos.le]
  have hp1 : u ^ (τ + 1) = u ^ τ * u := by
    rw [Real.rpow_add hu_pos, Real.rpow_one]
  have hp2 : (1 - u) ^ (τ + 1) = (1 - u) ^ τ * (1 - u) := by
    rw [Real.rpow_add h1u_pos, Real.rpow_one]
  have hu_ne : u ≠ 0 := hu_pos.ne'
  have h1u_ne : 1 - u ≠ 0 := h1u_pos.ne'
  have hup_ne : u ^ τ ≠ 0 := (Real.rpow_pos_of_pos hu_pos τ).ne'
  have h1up_ne : (1 - u) ^ τ ≠ 0 := (Real.rpow_pos_of_pos h1u_pos τ).ne'
  rw [studentJac1D_apply, hr1, hr2, hr3, hr4, hp1, hp2]
  field_simp [hu_ne, h1u_ne, hup_ne, h1up_ne]
  ring

/-- `studentJac1D τ` is smooth (`C^⊤`) on `(0, 1)`. -/
theorem contDiffOn_studentJac1D (τ : ℝ) :
    ContDiffOn ℝ ⊤ (studentJac1D τ) (Ioo (0 : ℝ) 1) := by
  have hd : ContDiffOn ℝ ⊤ (derivWithin (studentMap1D τ) (Ioo (0 : ℝ) 1)) (Ioo (0 : ℝ) 1) :=
    (contDiffOn_studentMap1D τ).derivWithin (uniqueDiffOn_Ioo 0 1) (by simp)
  refine hd.congr fun u hu ↦ ?_
  exact ((hasDerivAt_studentMap1D τ hu).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Ioo 0 1 u hu)).symm

/-- `studentJac1D τ u > 0` for `τ > 0` and `u ∈ (0, 1)`. -/
theorem studentJac1D_pos {τ u : ℝ} (hτ : 0 < τ) (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < studentJac1D τ u := by
  have hu_pos : 0 < u := hu.1
  have h1u_pos : 0 < 1 - u := sub_pos.mpr hu.2
  rw [studentJac1D_apply]
  have h1 : 0 < 2 / (u ^ τ * (1 - u) ^ τ) := by positivity
  have h2 : 0 ≤ τ * (2 * u - 1) ^ 2 / (u ^ (τ + 1) * (1 - u) ^ (τ + 1)) := by positivity
  linarith

/-- `studentMap1D τ` is strictly increasing on `(0, 1)` when `τ > 0`. -/
theorem strictMonoOn_studentMap1D {τ : ℝ} (hτ : 0 < τ) :
    StrictMonoOn (studentMap1D τ) (Ioo (0 : ℝ) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) (contDiffOn_studentMap1D τ).continuousOn ?_
  intro u hu
  rw [interior_Ioo] at hu
  rw [(hasDerivAt_studentMap1D τ hu).deriv]
  exact studentJac1D_pos hτ hu

private lemma studentMap1D_one_sub (τ u : ℝ) :
    studentMap1D τ (1 - u) = -studentMap1D τ u := by
  simp only [studentMap1D_apply, sub_sub_cancel]
  have hnum : 2 * (1 - u) - 1 = -(2 * u - 1) := by ring
  rw [hnum, mul_comm ((1 - u) ^ τ) (u ^ τ), neg_div]

/-- `studentMap1D τ u → -∞` as `u → 0⁺` when `τ > 0`. -/
theorem tendsto_studentMap1D_nhdsGT_zero {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (studentMap1D τ) (𝓝[>] (0 : ℝ)) atBot := by
  have hpow : Tendsto (fun u : ℝ ↦ u ^ τ) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun u hu ↦ Real.rpow_pos_of_pos hu τ⟩
    have hcont : Tendsto (fun u : ℝ ↦ u ^ τ) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hτ.ne'] using (Real.continuous_rpow_const hτ.le).tendsto 0
    exact hcont.mono_left nhdsWithin_le_nhds
  have hinv : Tendsto (fun u : ℝ ↦ -(1 / 2 : ℝ) * (u ^ τ)⁻¹) (𝓝[>] (0 : ℝ)) atBot :=
    Tendsto.const_mul_atTop_of_neg (by norm_num) (tendsto_inv_nhdsGT_zero.comp hpow)
  refine tendsto_atBot_mono' (𝓝[>] (0 : ℝ)) ?_ hinv
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)] with u hu
  have hu_pos : 0 < u := hu.1
  have h1u_pos : 0 < 1 - u := by linarith [hu.2]
  have h1u_le : (1 - u) ^ τ ≤ 1 := Real.rpow_le_one h1u_pos.le (by linarith) hτ.le
  have hden_pos : 0 < u ^ τ * (1 - u) ^ τ := by positivity
  have hden_le : u ^ τ * (1 - u) ^ τ ≤ u ^ τ := by
    nlinarith [Real.rpow_pos_of_pos hu_pos τ]
  have hnum_le : 2 * u - 1 ≤ -(1 / 2 : ℝ) := by linarith [hu.2]
  rw [studentMap1D_apply]
  calc
    (2 * u - 1) / (u ^ τ * (1 - u) ^ τ)
      ≤ -(1 / 2 : ℝ) / (u ^ τ * (1 - u) ^ τ) :=
        div_le_div_of_nonneg_right hnum_le hden_pos.le
    _ ≤ -(1 / 2 : ℝ) / u ^ τ := by
        rw [neg_div, neg_div, neg_le_neg_iff]
        exact div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
    _ = -(1 / 2 : ℝ) * (u ^ τ)⁻¹ := div_eq_mul_inv _ _

/-- `studentMap1D τ u → +∞` as `u → 1⁻` when `τ > 0`. -/
theorem tendsto_studentMap1D_nhdsLT_one {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (studentMap1D τ) (𝓝[<] (1 : ℝ)) atTop := by
  have hsub : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝[<] (1 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun u hu ↦ sub_pos.mpr hu⟩
    have hcont : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝 (1 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ 1 - u) (𝓝 (1 : ℝ)) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto (1 : ℝ)
      rwa [sub_self] at h1
    exact hcont.mono_left nhdsWithin_le_nhds
  have hneg : Tendsto (fun u : ℝ ↦ -studentMap1D τ (1 - u)) (𝓝[<] (1 : ℝ)) atTop :=
    tendsto_neg_atBot_atTop.comp ((tendsto_studentMap1D_nhdsGT_zero hτ).comp hsub)
  refine hneg.congr fun u ↦ ?_
  rw [studentMap1D_one_sub, neg_neg]

/-- `studentMap1D τ` maps `(0, 1)` onto `ℝ` when `τ > 0`. -/
theorem image_studentMap1D_Ioo {τ : ℝ} (hτ : 0 < τ) :
    studentMap1D τ '' Ioo (0 : ℝ) 1 = Set.univ := by
  ext y
  simp only [mem_image, mem_univ, iff_true]
  have ha_ev : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo (0 : ℝ) 1 ∧ studentMap1D τ u < y :=
    Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one)
      ((tendsto_atBot.mp (tendsto_studentMap1D_nhdsGT_zero hτ) (y - 1)).mono fun _ hx ↦ by
        linarith)
  have hb_ev : ∀ᶠ u in 𝓝[<] (1 : ℝ), u ∈ Ioo (0 : ℝ) 1 ∧ y < studentMap1D τ u :=
    Filter.Eventually.and (Ioo_mem_nhdsLT zero_lt_one)
      ((tendsto_atTop.mp (tendsto_studentMap1D_nhdsLT_one hτ) (y + 1)).mono fun _ hx ↦ by
        linarith)
  obtain ⟨a, ha_mem, ha_lt⟩ := ha_ev.exists
  obtain ⟨b, hb_mem, hb_gt⟩ := hb_ev.exists
  have hab : a ≤ b := by
    by_contra hba
    push Not at hba
    have hlt := strictMonoOn_studentMap1D hτ hb_mem ha_mem hba
    linarith
  have hsub : Icc a b ⊆ Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨lt_of_lt_of_le ha_mem.1 hx.1,
    lt_of_le_of_lt hx.2 hb_mem.2⟩
  have hy_mem : y ∈ Icc (studentMap1D τ a) (studentMap1D τ b) := ⟨ha_lt.le, hb_gt.le⟩
  obtain ⟨u, hu_icc, hu_eq⟩ :=
    intermediate_value_Icc hab ((contDiffOn_studentMap1D τ).continuousOn.mono hsub) hy_mem
  exact ⟨u, hsub hu_icc, hu_eq⟩

end OneDimDiffeo

/-! ### Multivariate Diffeomorphism & Change-of-Variables Formula -/

section ChangeOfVariables

private lemma interior_unitCube_eq_pi (s : ℕ) :
    interior (QMC.unitCube s) = Set.pi Set.univ fun _ : Fin s ↦ Ioo (0 : ℝ) 1 := by
  rw [QMC.unitCube_def, interior_pi_set finite_univ]
  ext u
  simp [interior_Icc]

/-- Membership in `interior (QMC.unitCube s)` is coordinatewise membership in `(0, 1)`. -/
theorem mem_interior_unitCube_iff {s : ℕ} {u : Fin s → ℝ} :
    u ∈ interior (QMC.unitCube s) ↔ ∀ i : Fin s, u i ∈ Ioo (0 : ℝ) 1 := by
  rw [interior_unitCube_eq_pi, Set.mem_univ_pi]

/-- `studentMap τ` maps `(0, 1)^s` bijectively onto `ℝ^s` when `τ > 0`. -/
theorem bijOn_studentMap {s : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    BijOn (studentMap τ) (interior (QMC.unitCube s)) Set.univ := by
  refine ⟨mapsTo_univ _ _, ?_, ?_⟩
  · intro u hu v hv huv
    ext i
    exact (strictMonoOn_studentMap1D hτ).injOn
      (mem_interior_unitCube_iff.mp hu i) (mem_interior_unitCube_iff.mp hv i) (congrFun huv i)
  · intro x _
    have hcoord : ∀ i : Fin s, ∃ u_i ∈ Ioo (0 : ℝ) 1, studentMap1D τ u_i = x i := fun i ↦ by
      have : x i ∈ studentMap1D τ '' Ioo (0 : ℝ) 1 := by
        rw [image_studentMap1D_Ioo hτ]; exact mem_univ _
      exact this
    choose u hu_mem hu_eq using hcoord
    exact ⟨u, mem_interior_unitCube_iff.mpr hu_mem, funext hu_eq⟩

/-- `studentJac τ u > 0` for `τ > 0` and `u ∈ (0, 1)^s`. -/
theorem studentJac_pos {s : ℕ} {τ : ℝ} (hτ : 0 < τ) {u : Fin s → ℝ}
    (hu : u ∈ interior (QMC.unitCube s)) :
    0 < studentJac τ u :=
  Finset.prod_pos fun i _ ↦ studentJac1D_pos hτ (mem_interior_unitCube_iff.mp hu i)

private def diagCLM {s : ℕ} (d : Fin s → ℝ) : (Fin s → ℝ) →L[ℝ] (Fin s → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ d i • ContinuousLinearMap.proj i

private lemma det_diagCLM {s : ℕ} (d : Fin s → ℝ) :
    (diagCLM d).det = ∏ i : Fin s, d i := by
  have hlin : (diagCLM d : (Fin s → ℝ) →ₗ[ℝ] (Fin s → ℝ)) =
      Matrix.toLin (Pi.basisFun ℝ (Fin s)) (Pi.basisFun ℝ (Fin s)) (Matrix.diagonal d) := by
    refine (Pi.basisFun ℝ (Fin s)).ext fun v ↦ ?_
    ext i
    rw [Matrix.toLin_self]
    simp only [ContinuousLinearMap.coe_coe, diagCLM, ContinuousLinearMap.pi_apply,
      smul_apply, ContinuousLinearMap.proj_apply, Pi.basisFun_apply,
      Pi.single_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply, Matrix.diagonal_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp [eq_comm]
  change ((diagCLM d : (Fin s → ℝ) →ₗ[ℝ] (Fin s → ℝ))).det = _
  rw [hlin, LinearMap.det_toLin, Matrix.det_diagonal]

private lemma hasFDerivAt_studentMap {s : ℕ} (τ : ℝ) {u : Fin s → ℝ}
    (hu : u ∈ interior (QMC.unitCube s)) :
    HasFDerivAt (studentMap τ) (diagCLM fun i ↦ studentJac1D τ (u i)) u := by
  rw [studentMap_def, diagCLM, hasFDerivAt_pi]
  intro i
  let P : (Fin s → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  exact (hasDerivAt_studentMap1D τ (mem_interior_unitCube_iff.mp hu i)).comp_hasFDerivAt u
    P.hasFDerivAt

private lemma interior_unitCube_ae_eq (s : ℕ) :
    interior (QMC.unitCube s) =ᵐ[volume] QMC.unitCube s := by
  rw [interior_unitCube_eq_pi, QMC.unitCube_def, MeasureTheory.volume_pi]
  exact Measure.pi_Ioo_ae_eq_pi_Icc (μ := fun _ : Fin s ↦ (volume : Measure ℝ))
    (s := Set.univ) (f := fun _ ↦ (0 : ℝ)) (g := fun _ ↦ (1 : ℝ))

/-- **Change-of-variables identity on `[0, 1]^s`** (`paper.tex:1819`):
for $\tau > 0$ and $g \in L^1(\mathbb{R}^s)$, the transformed integrand $f_{g,\psi}$ is integrable
on $[0, 1]^s$ and $\mathcal{I}(f_{g,\psi}) = \int_{\mathbb{R}^s} g(x)\,\mathrm{d}x$. -/
theorem cubeIntegral_transIntegrand {s : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {g : (Fin s → ℝ) → ℝ} (hg : Integrable g volume) :
    IntegrableOn (transIntegrand τ g) (QMC.unitCube s) ∧
      cubeIntegral (transIntegrand τ g) = ∫ x, g x := by
  let Ω := interior (QMC.unitCube s)
  let f' : (Fin s → ℝ) → (Fin s → ℝ) →L[ℝ] (Fin s → ℝ) :=
    fun u ↦ diagCLM fun i ↦ studentJac1D τ (u i)
  have hf' : ∀ u ∈ Ω, HasFDerivWithinAt (studentMap τ) (f' u) Ω u := fun u hu ↦
    (hasFDerivAt_studentMap τ hu).hasFDerivWithinAt
  have hbij := bijOn_studentMap (s := s) hτ
  have hdet : ∀ u ∈ Ω, |(f' u).det| • g (studentMap τ u) = transIntegrand τ g u := by
    intro u hu
    rw [transIntegrand_of_mem_interior τ g hu, smul_eq_mul, mul_comm]
    congr 1
    have hpos : 0 < (f' u).det := by
      rw [det_diagCLM]; exact studentJac_pos hτ hu
    rw [abs_of_pos hpos, det_diagCLM, studentJac_apply]
  have hint_Ω : IntegrableOn (transIntegrand τ g) Ω := by
    have h1 : IntegrableOn g (studentMap τ '' Ω) := by
      rw [hbij.image_eq]; exact hg.integrableOn
    rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
      isOpen_interior.measurableSet hf' hbij.injOn g] at h1
    exact h1.congr_fun (fun u hu ↦ hdet u hu) isOpen_interior.measurableSet
  have hint_cube : IntegrableOn (transIntegrand τ g) (QMC.unitCube s) :=
    hint_Ω.congr_set_ae (interior_unitCube_ae_eq s).symm
  refine ⟨hint_cube, ?_⟩
  rw [cubeIntegral_def, setIntegral_congr_set (interior_unitCube_ae_eq s).symm]
  have hcongr : ∫ u in Ω, transIntegrand τ g u =
      ∫ u in Ω, |(f' u).det| • g (studentMap τ u) :=
    setIntegral_congr_fun isOpen_interior.measurableSet fun u hu ↦ (hdet u hu).symm
  rw [hcongr, ← integral_image_eq_integral_abs_det_fderiv_smul volume
    isOpen_interior.measurableSet hf' hbij.injOn g, hbij.image_eq, setIntegral_univ]

end ChangeOfVariables

/-! ### Derivative Growth Bounds for `studentMap1D` and `studentJac1D` (`paper.tex:1848-1852`) -/

section OneDimGrowth

private lemma exists_bound_iteratedDeriv_rpow_mul (a : ℕ) (p q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
      |iteratedDeriv a (fun x : ℝ ↦ x ^ p * (1 - x) ^ q) t| ≤
        C * t ^ (p - (a : ℝ)) * (1 - t) ^ (q - (a : ℝ)) := by
  induction a generalizing p q with
  | zero =>
    refine ⟨1, zero_le_one, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := ht.1
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    simp only [iteratedDeriv_zero, Nat.cast_zero, sub_zero, one_mul]
    rw [abs_of_pos (mul_pos (Real.rpow_pos_of_pos ht_pos p) (Real.rpow_pos_of_pos h1t_pos q))]
  | succ a ih =>
    obtain ⟨C₁, hC₁, hb₁⟩ := ih (p - 1) q
    obtain ⟨C₂, hC₂, hb₂⟩ := ih p (q - 1)
    refine ⟨|p| * C₁ + |q| * C₂, by positivity, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := ht.1
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have hderiv_eq : (deriv fun x : ℝ ↦ x ^ p * (1 - x) ^ q) =ᶠ[𝓝 t]
        fun x : ℝ ↦ p * (x ^ (p - 1) * (1 - x) ^ q) + (-q) * (x ^ p * (1 - x) ^ (q - 1)) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
      have hx_pos : 0 < x := hx.1
      have h1x_pos : 0 < 1 - x := sub_pos.mpr hx.2
      have hd1 : HasDerivAt (fun y : ℝ ↦ y ^ p) (1 * p * x ^ (p - 1)) x :=
        (hasDerivAt_id x).rpow_const (Or.inl hx_pos.ne')
      have hd2 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ q) ((-1) * q * (1 - x) ^ (q - 1)) x :=
        ((hasDerivAt_id x).const_sub 1).rpow_const (Or.inl h1x_pos.ne')
      exact (hd1.mul hd2).deriv.trans (by ring)
    have hcd1' : ContDiffAt ℝ a (fun x : ℝ ↦ x ^ (p - 1) * (1 - x) ^ q) t := by
      refine (ContDiffOn.mul ?_ ?_).contDiffAt (isOpen_Ioo.mem_nhds ht)
      · exact contDiffOn_id.rpow_const_of_ne fun x hx ↦ hx.1.ne'
      · exact (contDiff_const.sub contDiff_id).contDiffOn.rpow_const_of_ne fun x hx ↦
          (sub_pos.mpr hx.2).ne'
    have hcd2' : ContDiffAt ℝ a (fun x : ℝ ↦ x ^ p * (1 - x) ^ (q - 1)) t := by
      refine (ContDiffOn.mul ?_ ?_).contDiffAt (isOpen_Ioo.mem_nhds ht)
      · exact contDiffOn_id.rpow_const_of_ne fun x hx ↦ hx.1.ne'
      · exact (contDiff_const.sub contDiff_id).contDiffOn.rpow_const_of_ne fun x hx ↦
          (sub_pos.mpr hx.2).ne'
    have hcd1 : ContDiffAt ℝ a (fun x : ℝ ↦ p * (x ^ (p - 1) * (1 - x) ^ q)) t :=
      contDiffAt_const.mul hcd1'
    have hcd2 : ContDiffAt ℝ a (fun x : ℝ ↦ (-q) * (x ^ p * (1 - x) ^ (q - 1))) t :=
      contDiffAt_const.mul hcd2'
    rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq, iteratedDeriv_fun_add hcd1 hcd2,
      iteratedDeriv_const_mul (c := p) hcd1', iteratedDeriv_const_mul (c := -q) hcd2']
    have hle1 : |p * iteratedDeriv a (fun x : ℝ ↦ x ^ (p - 1) * (1 - x) ^ q) t| ≤
        |p| * C₁ * t ^ (p - ((a + 1 : ℕ) : ℝ)) * (1 - t) ^ (q - ((a + 1 : ℕ) : ℝ)) := by
      rw [abs_mul]
      have h1 := hb₁ t ht
      have hp_eq : p - 1 - (a : ℝ) = p - ((a + 1 : ℕ) : ℝ) := by push_cast; ring
      have h1t_le : (1 - t) ^ (q - (a : ℝ)) ≤ (1 - t) ^ (q - ((a + 1 : ℕ) : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_ge h1t_pos (by linarith)
        push_cast; linarith
      rw [hp_eq] at h1
      calc
        |p| * |iteratedDeriv a (fun x : ℝ ↦ x ^ (p - 1) * (1 - x) ^ q) t|
          ≤ |p| * (C₁ * t ^ (p - ((a + 1 : ℕ) : ℝ)) * (1 - t) ^ (q - (a : ℝ))) := by
              gcongr
        _ ≤ |p| * (C₁ * t ^ (p - ((a + 1 : ℕ) : ℝ)) * (1 - t) ^ (q - ((a + 1 : ℕ) : ℝ))) := by
              gcongr
        _ = |p| * C₁ * t ^ (p - ((a + 1 : ℕ) : ℝ)) * (1 - t) ^ (q - ((a + 1 : ℕ) : ℝ)) := by
              ring
    have hle2 : |(-q) * iteratedDeriv a (fun x : ℝ ↦ x ^ p * (1 - x) ^ (q - 1)) t| ≤
        |q| * C₂ * t ^ (p - ((a + 1 : ℕ) : ℝ)) * (1 - t) ^ (q - ((a + 1 : ℕ) : ℝ)) := by
      rw [abs_mul, abs_neg]
      have h2 := hb₂ t ht
      have hq_eq : q - 1 - (a : ℝ) = q - ((a + 1 : ℕ) : ℝ) := by push_cast; ring
      have ht_le : t ^ (p - (a : ℝ)) ≤ t ^ (p - ((a + 1 : ℕ) : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_ge ht_pos (by linarith)
        push_cast; linarith
      rw [hq_eq] at h2
      calc
        |q| * |iteratedDeriv a (fun x : ℝ ↦ x ^ p * (1 - x) ^ (q - 1)) t|
          ≤ |q| * (C₂ * t ^ (p - (a : ℝ)) * (1 - t) ^ (q - ((a + 1 : ℕ) : ℝ))) := by
              gcongr
        _ ≤ |q| * (C₂ * t ^ (p - ((a + 1 : ℕ) : ℝ)) * (1 - t) ^ (q - ((a + 1 : ℕ) : ℝ))) := by
              gcongr
        _ = |q| * C₂ * t ^ (p - ((a + 1 : ℕ) : ℝ)) * (1 - t) ^ (q - ((a + 1 : ℕ) : ℝ)) := by
              ring
    calc
      |p * iteratedDeriv a (fun x : ℝ ↦ x ^ (p - 1) * (1 - x) ^ q) t +
          (-q) * iteratedDeriv a (fun x : ℝ ↦ x ^ p * (1 - x) ^ (q - 1)) t|
        ≤ |p * iteratedDeriv a (fun x : ℝ ↦ x ^ (p - 1) * (1 - x) ^ q) t| +
            |(-q) * iteratedDeriv a (fun x : ℝ ↦ x ^ p * (1 - x) ^ (q - 1)) t| :=
          abs_add_le _ _
      _ ≤ |p| * C₁ * t ^ (p - ((a + 1 : ℕ) : ℝ)) * (1 - t) ^ (q - ((a + 1 : ℕ) : ℝ)) +
            |q| * C₂ * t ^ (p - ((a + 1 : ℕ) : ℝ)) * (1 - t) ^ (q - ((a + 1 : ℕ) : ℝ)) :=
          add_le_add hle1 hle2
      _ = (|p| * C₁ + |q| * C₂) *
            t ^ (p - ((a + 1 : ℕ) : ℝ)) * (1 - t) ^ (q - ((a + 1 : ℕ) : ℝ)) := by
          ring

/-- Univariate derivative growth bound `|d^a ψ_1 / du^a| ≤ C (u (1 - u))^{-(a + τ)}`
(`paper.tex:1848-1852`). -/
theorem exists_bound_iteratedDeriv_studentMap1D (τ : ℝ) (a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
      |iteratedDeriv a (studentMap1D τ) t| ≤ C * (t * (1 - t)) ^ (-((a : ℝ) + τ)) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := exists_bound_iteratedDeriv_rpow_mul a (1 - τ) (-τ)
  obtain ⟨C₂, hC₂, hb₂⟩ := exists_bound_iteratedDeriv_rpow_mul a (-τ) (-τ)
  refine ⟨2 * C₁ + C₂, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : 0 < t := ht.1
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
  have hev : studentMap1D τ =ᶠ[𝓝 t]
      fun x : ℝ ↦ 2 * (x ^ (1 - τ) * (1 - x) ^ (-τ)) - (x ^ (-τ) * (1 - x) ^ (-τ)) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    have hx_pos : 0 < x := hx.1
    rw [studentMap1D_eq_mul_rpow hx, sub_mul, one_mul, mul_assoc]
    congr 1
    have hx1 : x * x ^ (-τ) = x ^ (1 - τ) := by
      calc
        x * x ^ (-τ) = x ^ (1 : ℝ) * x ^ (-τ) := by rw [Real.rpow_one]
        _ = x ^ (1 + -τ) := (Real.rpow_add hx_pos 1 (-τ)).symm
        _ = x ^ (1 - τ) := by ring_nf
    calc
      2 * (x * (x ^ (-τ) * (1 - x) ^ (-τ)))
        = 2 * ((x * x ^ (-τ)) * (1 - x) ^ (-τ)) := by ring
      _ = 2 * (x ^ (1 - τ) * (1 - x) ^ (-τ)) := by rw [hx1]
  have hcd1' : ContDiffAt ℝ a (fun x : ℝ ↦ x ^ (1 - τ) * (1 - x) ^ (-τ)) t := by
    refine (ContDiffOn.mul ?_ ?_).contDiffAt (isOpen_Ioo.mem_nhds ht)
    · exact contDiffOn_id.rpow_const_of_ne fun x hx ↦ hx.1.ne'
    · exact (contDiff_const.sub contDiff_id).contDiffOn.rpow_const_of_ne fun x hx ↦
        (sub_pos.mpr hx.2).ne'
  have hcd1 : ContDiffAt ℝ a (fun x : ℝ ↦ 2 * (x ^ (1 - τ) * (1 - x) ^ (-τ))) t :=
    contDiffAt_const.mul hcd1'
  have hcd2 : ContDiffAt ℝ a (fun x : ℝ ↦ x ^ (-τ) * (1 - x) ^ (-τ)) t := by
    refine (ContDiffOn.mul ?_ ?_).contDiffAt (isOpen_Ioo.mem_nhds ht)
    · exact contDiffOn_id.rpow_const_of_ne fun x hx ↦ hx.1.ne'
    · exact (contDiff_const.sub contDiff_id).contDiffOn.rpow_const_of_ne fun x hx ↦
        (sub_pos.mpr hx.2).ne'
  rw [hev.iteratedDeriv_eq, iteratedDeriv_fun_sub hcd1 hcd2,
    iteratedDeriv_const_mul (c := 2) hcd1']
  have hsplit : (t * (1 - t)) ^ (-((a : ℝ) + τ)) =
      t ^ (-((a : ℝ) + τ)) * (1 - t) ^ (-((a : ℝ) + τ)) :=
    Real.mul_rpow ht_pos.le h1t_pos.le
  have ht_le : t ^ (1 - τ - (a : ℝ)) ≤ t ^ (-((a : ℝ) + τ)) := by
    apply Real.rpow_le_rpow_of_exponent_ge ht_pos (by linarith)
    linarith
  have hq_eq : -τ - (a : ℝ) = -((a : ℝ) + τ) := by ring
  have h1 := hb₁ t ht
  rw [hq_eq] at h1
  have h2 := hb₂ t ht
  rw [hq_eq] at h2
  rw [hsplit]
  calc
    |2 * iteratedDeriv a (fun x : ℝ ↦ x ^ (1 - τ) * (1 - x) ^ (-τ)) t -
        iteratedDeriv a (fun x : ℝ ↦ x ^ (-τ) * (1 - x) ^ (-τ)) t|
      ≤ |2 * iteratedDeriv a (fun x : ℝ ↦ x ^ (1 - τ) * (1 - x) ^ (-τ)) t| +
          |iteratedDeriv a (fun x : ℝ ↦ x ^ (-τ) * (1 - x) ^ (-τ)) t| :=
        abs_sub _ _
    _ = 2 * |iteratedDeriv a (fun x : ℝ ↦ x ^ (1 - τ) * (1 - x) ^ (-τ)) t| +
          |iteratedDeriv a (fun x : ℝ ↦ x ^ (-τ) * (1 - x) ^ (-τ)) t| := by
        rw [abs_mul, abs_of_pos two_pos]
    _ ≤ 2 * (C₁ * t ^ (1 - τ - (a : ℝ)) * (1 - t) ^ (-((a : ℝ) + τ))) +
          C₂ * t ^ (-((a : ℝ) + τ)) * (1 - t) ^ (-((a : ℝ) + τ)) := by
        gcongr
    _ ≤ 2 * (C₁ * t ^ (-((a : ℝ) + τ)) * (1 - t) ^ (-((a : ℝ) + τ))) +
          C₂ * t ^ (-((a : ℝ) + τ)) * (1 - t) ^ (-((a : ℝ) + τ)) := by
        gcongr
    _ = (2 * C₁ + C₂) * (t ^ (-((a : ℝ) + τ)) * (1 - t) ^ (-((a : ℝ) + τ))) := by
        ring

/-- Univariate derivative growth bound `|d^b ψ_1' / du^b| ≤ C (u (1 - u))^{-(b + 1 + τ)}`
(`paper.tex:1825-1827`, `1848-1852`). -/
theorem exists_bound_iteratedDeriv_studentJac1D (τ : ℝ) (b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioo (0 : ℝ) 1,
      |iteratedDeriv b (studentJac1D τ) t| ≤ C * (t * (1 - t)) ^ (-((b : ℝ) + 1 + τ)) := by
  obtain ⟨C, hC, hb⟩ := exists_bound_iteratedDeriv_studentMap1D τ (b + 1)
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have hev : studentJac1D τ =ᶠ[𝓝 t] deriv (studentMap1D τ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    exact (hasDerivAt_studentMap1D τ hx).deriv.symm
  rw [hev.iteratedDeriv_eq, ← iteratedDeriv_succ']
  have hcast : (((b + 1 : ℕ) : ℝ) + τ) = (b : ℝ) + 1 + τ := by push_cast; ring
  simpa only [hcast] using hb t ht

/-- Comparison of `(u_i (1 - u_i))⁻¹` against `(1 + ‖ψ_s(u)‖)^{1 / τ}` on `(0, 1)^s`. -/
theorem inv_mul_one_sub_le_rpow_studentMap {τ : ℝ} (hτ : 0 < τ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {s : ℕ} {u : Fin s → ℝ},
      u ∈ interior (QMC.unitCube s) → ∀ i : Fin s,
        (u i * (1 - u i))⁻¹ ≤ K * (1 + ‖studentMap τ u‖) ^ (1 / τ) := by
  refine ⟨max ((2 : ℝ) ^ (1 / τ)) 16, by positivity, fun {s} {u} hu i ↦ ?_⟩
  have hui : u i ∈ Ioo (0 : ℝ) 1 := mem_interior_unitCube_iff.mp hu i
  have hw_pos : 0 < u i * (1 - u i) := mul_pos hui.1 (sub_pos.mpr hui.2)
  have hnorm_nonneg : 0 ≤ ‖studentMap τ u‖ := norm_nonneg _
  have hbase_ge_one : 1 ≤ 1 + ‖studentMap τ u‖ := by linarith
  have hexp_nonneg : 0 ≤ 1 / τ := by positivity
  by_cases hmid : 1 / 4 < u i ∧ u i < 3 / 4
  · have hw_gt : (1 / 16 : ℝ) < u i * (1 - u i) := by nlinarith [hmid.1, hmid.2]
    have hinv_le : (u i * (1 - u i))⁻¹ ≤ 16 := by
      rw [inv_le_comm₀ hw_pos (by positivity)]
      linarith
    have hrpow_ge_one : 1 ≤ (1 + ‖studentMap τ u‖) ^ (1 / τ) :=
      Real.one_le_rpow hbase_ge_one hexp_nonneg
    calc
      (u i * (1 - u i))⁻¹ ≤ 16 := hinv_le
      _ ≤ max ((2 : ℝ) ^ (1 / τ)) 16 * 1 := by
          linarith [le_max_right ((2 : ℝ) ^ (1 / τ)) 16]
      _ ≤ max ((2 : ℝ) ^ (1 / τ)) 16 * (1 + ‖studentMap τ u‖) ^ (1 / τ) := by
          gcongr
  · have h2u_ge : (1 / 2 : ℝ) ≤ |2 * u i - 1| := by
      rw [not_and_or, not_lt, not_lt] at hmid
      rcases hmid with hlo | hhi
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)]; linarith
    have hψ_le : |studentMap1D τ (u i)| ≤ ‖studentMap τ u‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm (studentMap τ u) i
    have hden_eq : u i ^ τ * (1 - u i) ^ τ = (u i * (1 - u i)) ^ τ :=
      (Real.mul_rpow hui.1.le (sub_pos.mpr hui.2).le).symm
    have hψ_abs : |studentMap1D τ (u i)| = |2 * u i - 1| / (u i * (1 - u i)) ^ τ := by
      rw [studentMap1D_apply, abs_div, hden_eq,
        abs_of_pos (Real.rpow_pos_of_pos hw_pos τ)]
    have hpow_le : (u i * (1 - u i))⁻¹ ^ τ ≤ 2 * (1 + ‖studentMap τ u‖) := by
      rw [Real.inv_rpow hw_pos.le]
      have h1 : 1 ≤ 2 * (1 + ‖studentMap τ u‖) * (u i * (1 - u i)) ^ τ := by
        rw [hψ_abs, div_le_iff₀ (Real.rpow_pos_of_pos hw_pos τ)] at hψ_le
        nlinarith [Real.rpow_pos_of_pos hw_pos τ]
      rw [inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hw_pos τ)]
      linarith
    have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (inv_nonneg.mpr hw_pos.le) τ)
      hpow_le hexp_nonneg
    rw [← Real.rpow_mul (inv_nonneg.mpr hw_pos.le), mul_one_div_cancel hτ.ne',
      Real.rpow_one, Real.mul_rpow (by norm_num) (by linarith)] at hrpow
    calc
      (u i * (1 - u i))⁻¹
        ≤ (2 : ℝ) ^ (1 / τ) * (1 + ‖studentMap τ u‖) ^ (1 / τ) := hrpow
      _ ≤ max ((2 : ℝ) ^ (1 / τ)) 16 * (1 + ‖studentMap τ u‖) ^ (1 / τ) := by
          gcongr
          exact le_max_left _ _

/-- Radial-norm growth bound on `|d^a ψ_1 / du^a|` evaluated at coordinate `u idx`. -/
theorem exists_bound_iteratedDeriv_studentMap1D_norm {s : ℕ} {τ : ℝ}
    (hτ : 0 < τ) (a : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : Fin s → ℝ}, u ∈ interior (QMC.unitCube s) → ∀ idx : Fin s,
      |iteratedDeriv a (studentMap1D τ) (u idx)| ≤
        C * (1 + ‖studentMap τ u‖) ^ (((a : ℝ) + τ) / τ) := by
  obtain ⟨K₀, hK₀, hK₀_bound⟩ := inv_mul_one_sub_le_rpow_studentMap hτ
  obtain ⟨C, hC, hb⟩ := exists_bound_iteratedDeriv_studentMap1D τ a
  refine ⟨C * K₀ ^ ((a : ℝ) + τ), by positivity, fun {u} hu idx ↦ ?_⟩
  have hui := mem_interior_unitCube_iff.mp hu idx
  have hw_pos : 0 < u idx * (1 - u idx) := mul_pos hui.1 (sub_pos.mpr hui.2)
  have h1 : (u idx * (1 - u idx)) ^ (-((a : ℝ) + τ)) =
      ((u idx * (1 - u idx))⁻¹) ^ ((a : ℝ) + τ) := by
    rw [Real.inv_rpow hw_pos.le, ← Real.rpow_neg hw_pos.le]
  have h2 := Real.rpow_le_rpow (inv_nonneg.mpr hw_pos.le) (hK₀_bound hu idx)
    (by positivity : 0 ≤ (a : ℝ) + τ)
  have hexp1 : 1 / τ * ((a : ℝ) + τ) = ((a : ℝ) + τ) / τ := one_div_mul_eq_div _ _
  rw [Real.mul_rpow hK₀.le (Real.rpow_nonneg (by linarith [norm_nonneg (studentMap τ u)]) _),
    ← Real.rpow_mul (by linarith [norm_nonneg (studentMap τ u)]), hexp1] at h2
  calc
    |iteratedDeriv a (studentMap1D τ) (u idx)|
      ≤ C * (u idx * (1 - u idx)) ^ (-((a : ℝ) + τ)) := hb (u idx) hui
    _ = C * ((u idx * (1 - u idx))⁻¹) ^ ((a : ℝ) + τ) := by rw [h1]
    _ ≤ C * (K₀ ^ ((a : ℝ) + τ) * (1 + ‖studentMap τ u‖) ^ (((a : ℝ) + τ) / τ)) := by gcongr
    _ = C * K₀ ^ ((a : ℝ) + τ) * (1 + ‖studentMap τ u‖) ^ (((a : ℝ) + τ) / τ) := by ring

/-- Radial-norm growth bound on `|d^b ψ_1' / du^b|` evaluated at coordinate `u idx`. -/
theorem exists_bound_iteratedDeriv_studentJac1D_norm {s : ℕ} {τ : ℝ}
    (hτ : 0 < τ) (b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : Fin s → ℝ}, u ∈ interior (QMC.unitCube s) → ∀ idx : Fin s,
      |iteratedDeriv b (studentJac1D τ) (u idx)| ≤
        C * (1 + ‖studentMap τ u‖) ^ (((b : ℝ) + 1 + τ) / τ) := by
  obtain ⟨K₀, hK₀, hK₀_bound⟩ := inv_mul_one_sub_le_rpow_studentMap hτ
  obtain ⟨C, hC, hb⟩ := exists_bound_iteratedDeriv_studentJac1D τ b
  refine ⟨C * K₀ ^ ((b : ℝ) + 1 + τ), by positivity, fun {u} hu idx ↦ ?_⟩
  have hui := mem_interior_unitCube_iff.mp hu idx
  have hw_pos : 0 < u idx * (1 - u idx) := mul_pos hui.1 (sub_pos.mpr hui.2)
  have h1 : (u idx * (1 - u idx)) ^ (-((b : ℝ) + 1 + τ)) =
      ((u idx * (1 - u idx))⁻¹) ^ ((b : ℝ) + 1 + τ) := by
    rw [Real.inv_rpow hw_pos.le, ← Real.rpow_neg hw_pos.le]
  have h2 := Real.rpow_le_rpow (inv_nonneg.mpr hw_pos.le) (hK₀_bound hu idx)
    (by positivity : 0 ≤ (b : ℝ) + 1 + τ)
  have hexp2 : 1 / τ * ((b : ℝ) + 1 + τ) = ((b : ℝ) + 1 + τ) / τ := one_div_mul_eq_div _ _
  rw [Real.mul_rpow hK₀.le (Real.rpow_nonneg (by linarith [norm_nonneg (studentMap τ u)]) _),
    ← Real.rpow_mul (by linarith [norm_nonneg (studentMap τ u)]), hexp2] at h2
  calc
    |iteratedDeriv b (studentJac1D τ) (u idx)|
      ≤ C * (u idx * (1 - u idx)) ^ (-((b : ℝ) + 1 + τ)) := hb (u idx) hui
    _ = C * ((u idx * (1 - u idx))⁻¹) ^ ((b : ℝ) + 1 + τ) := by rw [h1]
    _ ≤ C * (K₀ ^ ((b : ℝ) + 1 + τ) *
          (1 + ‖studentMap τ u‖) ^ (((b : ℝ) + 1 + τ) / τ)) := by
        gcongr
    _ = C * K₀ ^ ((b : ℝ) + 1 + τ) *
          (1 + ‖studentMap τ u‖) ^ (((b : ℝ) + 1 + τ) / τ) := by
        ring

end OneDimGrowth

end Papers.arxiv_2210_01554
