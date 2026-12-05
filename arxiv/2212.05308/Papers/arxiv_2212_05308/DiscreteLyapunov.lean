/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Colonius, Alexandre Santana, Juliana
   Setti, "Controllability of periodic linear systems, the Poincare sphere, and quasi-affine
   systems", arXiv:2212.05308, https://arxiv.org/abs/2212.05308, DOI:
   https://doi.org/10.1007/s00498-023-00369-y. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2212_05308.ModulusProjections

import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Invertible Modulus Symmetries and Discrete Two-Sided Lyapunov Exponents

Develops inversion symmetry for modulus projections (`stableProjL_symm`, `unstableProjL_symm`,
`centerProjL_symm`), two-sided modulus-layer growth/decay estimates
(`exists_bounds_on_modulusSubspace_eq`), and the discrete two-sided Lyapunov exponent
characterization `tendsto_log_norm_zpow_div_iff` for invertible operators `e : E ≃L[ℝ] E`.

## Main declarations

- `Papers.arxiv_2212_05308.stableProjL_symm`, `Papers.arxiv_2212_05308.unstableProjL_symm`,
  `Papers.arxiv_2212_05308.centerProjL_symm`
- `Papers.arxiv_2212_05308.exists_norm_symm_pow_le_on_unstableSubspace`,
  `Papers.arxiv_2212_05308.exists_le_norm_pow_on_unstableSubspace`,
  `Papers.arxiv_2212_05308.exists_bounds_on_modulusSubspace_eq`
- `Papers.arxiv_2212_05308.activeModuli`, `Papers.arxiv_2212_05308.activeModuli_def`,
  `Papers.arxiv_2212_05308.mem_activeModuli_iff`,
  `Papers.arxiv_2212_05308.activeModuli_nonempty`,
  `Papers.arxiv_2212_05308.tendsto_log_norm_zpow_div_atTop_eq_log_max`,
  `Papers.arxiv_2212_05308.tendsto_log_norm_zpow_div_atBot_eq_log_min`,
  `Papers.arxiv_2212_05308.tendsto_log_norm_zpow_div_iff`

## Source correspondence

- `main.tex` (`arXiv:2212.05308v1`):
  - Section 3 (`lines 548–596`, , `\eqref{bundle1}`):
    `tendsto_log_norm_zpow_div_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_05308

open Filter Module Module.End Polynomial Set ContinuousLinearMap ContinuousLinearEquiv
open scoped NNReal Topology

/-! ### Invertible operators, two-sided growth bounds, and discrete Lyapunov exponents -/

section BasicHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma coe_pow_symm_pow_apply (e : E ≃L[ℝ] E) (n : ℕ) (x : E) :
    ((e.symm : E →L[ℝ] E) ^ n) (((e : E →L[ℝ] E) ^ n) x) = x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, comp_apply, pow_succ',
      ContinuousLinearMap.mul_def, comp_apply]
    change ((e.symm : E →L[ℝ] E) ^ n) (e.symm (e (((e : E →L[ℝ] E) ^ n) x))) = x
    rw [e.symm_apply_apply, ih]

private lemma coe_pow_coe_symm_pow_apply (e : E ≃L[ℝ] E) (n : ℕ) (x : E) :
    ((e : E →L[ℝ] E) ^ n) (((e.symm : E →L[ℝ] E) ^ n) x) = x := by
  simpa using coe_pow_symm_pow_apply e.symm n x

private lemma pow_mem_modulusSubspace {T : E →L[ℝ] E} {P : ℝ → Prop} {x : E}
    (hx : x ∈ modulusSubspace (T : End ℝ E) P) (n : ℕ) :
    (T ^ n) x ∈ modulusSubspace (T : End ℝ E) P := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, comp_apply]
    exact mapsTo_modulusSubspace (T : End ℝ E) P ih

private lemma modulusSubspace_eq_symm_inv (e : E ≃L[ℝ] E) {r : ℝ} (hr : 0 < r) :
    modulusSubspace (e : End ℝ E) (· = r) =
      modulusSubspace ((e.symm : E →L[ℝ] E) : End ℝ E) (· = r⁻¹) := by
  change modulusSubspace (e : End ℝ E) (· = r) =
    modulusSubspace (e.toLinearEquiv.symm : End ℝ E) (· = r⁻¹)
  rw [modulusSubspace_symm e.toLinearEquiv (· = r⁻¹)]
  congr 1; ext s
  exact ⟨fun h ↦ ⟨h ▸ hr, congrArg Inv.inv h⟩, fun ⟨_, hs⟩ ↦ inv_injective hs⟩

private lemma zpow_natCast_apply (e : E ≃L[ℝ] E) (n : ℕ) (x : E) :
    (e ^ (n : ℤ)) x = ((e : E →L[ℝ] E) ^ n) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, zpow_add_one, pow_succ]
    exact ih (e x)

private lemma zpow_neg_natCast_apply (e : E ≃L[ℝ] E) (n : ℕ) (x : E) :
    (e ^ (-(n : ℤ))) x = ((e.symm : E →L[ℝ] E) ^ n) x := by
  rw [zpow_neg, ← inv_zpow]
  exact zpow_natCast_apply e.symm n x

private lemma zpow_norm_pos (e : E ≃L[ℝ] E) {x : E} (hx : x ≠ 0) (k : ℤ) : 0 < ‖(e ^ k) x‖ := by
  rw [norm_pos_iff]
  intro h0
  exact hx (by simpa using congrArg (e ^ (-k)) h0)

private lemma opNorm_pos_of_apply_ne_zero {T : E →L[ℝ] E} {x : E} (hx : T x ≠ 0) : 0 < ‖T‖ := by
  by_contra h0
  exact hx (by simp [norm_le_zero_iff.mp (not_lt.mp h0)])

private lemma tendsto_log_norm_div_nat_of_bounds {r : ℝ} (hr : 0 < r) (f : ℕ → ℝ)
    (hf_pos : ∀ n : ℕ, 0 < f n)
    (hup : ∀ ε ∈ Set.Ioo 0 r, ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop, f n ≤ C * (r + ε) ^ n)
    (hdn : ∀ ε ∈ Set.Ioo 0 r, ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, c * (r - ε) ^ n ≤ f n) :
    Tendsto (fun n : ℕ ↦ Real.log (f n) / (n : ℝ)) atTop (𝓝 (Real.log r)) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    have hcont : Tendsto (fun ε : ℝ ↦ Real.log (r - ε)) (𝓝[>] 0) (𝓝 (Real.log r)) := by
      have hlog : ContinuousAt Real.log (r - 0) := Real.continuousAt_log (by simpa using hr.ne')
      have hc : ContinuousAt (fun ε : ℝ ↦ r - ε) 0 :=
        (continuous_const.sub continuous_id).continuousAt
      simpa only [Function.comp_def, sub_zero] using
        (hlog.comp hc).tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, haε, hε0, hεr⟩ :=
      (hcont.eventually (Ioi_mem_nhds ha) |>.and (Ioo_mem_nhdsGT hr)).exists
    obtain ⟨c, hc0, hfc⟩ := hdn ε ⟨hε0, hεr⟩
    have hrε : 0 < r - ε := sub_pos.mpr hεr
    have hgap : 0 < Real.log (r - ε) - a := sub_pos.mpr haε
    have hinv : Tendsto (fun n : ℕ ↦ Real.log c / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hfc, eventually_ge_atTop 1,
      hinv.eventually (Ioi_mem_nhds (neg_lt_zero.mpr hgap))] with n hn hn1 hnc
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hlog := Real.log_le_log (by positivity) hn
    rw [Real.log_mul hc0.ne' (pow_ne_zero _ hrε.ne'), Real.log_pow] at hlog
    have hdiv : Real.log c / (n : ℝ) + Real.log (r - ε) ≤ Real.log (f n) / (n : ℝ) := by
      rw [← mul_div_cancel_left₀ (Real.log (r - ε)) hn_pos.ne', ← add_div]
      exact div_le_div_of_nonneg_right hlog hn_pos.le
    linarith
  · intro b hb
    have hcont : Tendsto (fun ε : ℝ ↦ Real.log (r + ε)) (𝓝[>] 0) (𝓝 (Real.log r)) := by
      have hlog : ContinuousAt Real.log (r + 0) := Real.continuousAt_log (by simpa using hr.ne')
      have hc : ContinuousAt (fun ε : ℝ ↦ r + ε) 0 :=
        (continuous_const.add continuous_id).continuousAt
      simpa only [Function.comp_def, add_zero] using
        (hlog.comp hc).tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨ε, hbε, hε0, hεr⟩ :=
      (hcont.eventually (Iio_mem_nhds hb) |>.and (Ioo_mem_nhdsGT hr)).exists
    obtain ⟨C, hC0, hfC⟩ := hup ε ⟨hε0, hεr⟩
    have hrε : 0 < r + ε := by linarith
    have hgap : 0 < b - Real.log (r + ε) := sub_pos.mpr hbε
    have hinv : Tendsto (fun n : ℕ ↦ Real.log C / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    filter_upwards [hfC, eventually_ge_atTop 1,
      hinv.eventually (Iio_mem_nhds hgap)] with n hn hn1 hnC
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hlog := Real.log_le_log (hf_pos n) hn
    rw [Real.log_mul hC0.ne' (pow_ne_zero _ hrε.ne'), Real.log_pow] at hlog
    have hdiv : Real.log (f n) / (n : ℝ) ≤ Real.log C / (n : ℝ) + Real.log (r + ε) := by
      rw [← mul_div_cancel_left₀ (Real.log (r + ε)) hn_pos.ne', ← add_div]
      exact div_le_div_of_nonneg_right hlog hn_pos.le
    linarith

private lemma tendsto_log_norm_zpow_div_atTop_of_nat_bounds {r : ℝ} (hr : 0 < r) (e : E ≃L[ℝ] E)
    {x : E} (hx : x ≠ 0)
    (hup : ∀ ε ∈ Set.Ioo 0 r, ∃ C > (0 : ℝ), ∀ n : ℕ, ‖((e : E →L[ℝ] E) ^ n) x‖ ≤ C * (r + ε) ^ n)
    (hdn : ∀ ε ∈ Set.Ioo 0 r, ∃ c > (0 : ℝ), ∀ n : ℕ, c * (r - ε) ^ n ≤ ‖((e : E →L[ℝ] E) ^ n) x‖) :
    Tendsto (fun k : ℤ ↦ Real.log ‖(e ^ k) x‖ / (k : ℝ)) atTop (𝓝 (Real.log r)) := by
  have hpos : ∀ n : ℕ, 0 < ‖((e : E →L[ℝ] E) ^ n) x‖ := fun n ↦ by
    rw [← zpow_natCast_apply]; exact zpow_norm_pos e hx n
  have hnat := tendsto_log_norm_div_nat_of_bounds hr (fun n ↦ ‖((e : E →L[ℝ] E) ^ n) x‖) hpos
    (fun ε hε ↦ let ⟨C, hC, h⟩ := hup ε hε; ⟨C, hC, Eventually.of_forall h⟩)
    (fun ε hε ↦ let ⟨c, hc, h⟩ := hdn ε hε; ⟨c, hc, Eventually.of_forall h⟩)
  have htoNat : Tendsto Int.toNat atTop atTop :=
    tendsto_atTop_atTop.mpr fun n ↦ ⟨(n : ℤ), fun k hk ↦ by omega⟩
  refine (hnat.comp htoNat).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℤ)] with k hk
  have hkn : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
  have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hkn
  simp only [Function.comp_apply, ← zpow_natCast_apply, hkn, hcast]

private lemma tendsto_log_norm_zpow_div_atBot_of_nat_bounds {r : ℝ} (hr : 0 < r) (e : E ≃L[ℝ] E)
    {x : E} (hx : x ≠ 0)
    (hup : ∀ ε ∈ Set.Ioo 0 r, ∃ C > (0 : ℝ), ∀ n : ℕ,
      ‖((e.symm : E →L[ℝ] E) ^ n) x‖ ≤ C * (r - ε)⁻¹ ^ n)
    (hdn : ∀ ε ∈ Set.Ioo 0 r, ∃ c > (0 : ℝ), ∀ n : ℕ,
      c * (r + ε)⁻¹ ^ n ≤ ‖((e.symm : E →L[ℝ] E) ^ n) x‖) :
    Tendsto (fun k : ℤ ↦ Real.log ‖(e ^ k) x‖ / (k : ℝ)) atBot (𝓝 (Real.log r)) := by
  have hpos : ∀ n : ℕ, 0 < ‖((e.symm : E →L[ℝ] E) ^ n) x‖ := fun n ↦ by
    rw [← zpow_neg_natCast_apply]; exact zpow_norm_pos e hx (-n)
  have hnat : Tendsto (fun n : ℕ ↦ Real.log ‖((e.symm : E →L[ℝ] E) ^ n) x‖ / (n : ℝ))
      atTop (𝓝 (Real.log r⁻¹)) := by
    refine tendsto_log_norm_div_nat_of_bounds (inv_pos.mpr hr) _ hpos ?_ ?_
    · rintro δ ⟨hδ0, hδr⟩
      have hδ1 : (r⁻¹ + δ)⁻¹ < r := (inv_lt_comm₀ hr (by positivity)).mp (by linarith)
      let ε := min (r - (r⁻¹ + δ)⁻¹) (r / 2)
      have hε0 : 0 < ε := lt_min (sub_pos.mpr hδ1) (half_pos hr)
      have hεr : ε < r := (min_le_right _ _).trans_lt (half_lt_self hr)
      obtain ⟨C, hC, hbound⟩ := hup ε ⟨hε0, hεr⟩
      refine ⟨C, hC, Eventually.of_forall fun n ↦ (hbound n).trans ?_⟩
      gcongr
      have hrε : 0 < r - ε := sub_pos.mpr hεr
      have hle : (r⁻¹ + δ)⁻¹ ≤ r - ε := by linarith [min_le_left (r - (r⁻¹ + δ)⁻¹) (r / 2)]
      exact ((inv_le_inv₀ hrε (inv_pos.mpr (by positivity))).mpr hle).trans (by rw [inv_inv])
    · rintro δ ⟨hδ0, hδr⟩
      have hδ1 : 0 < r⁻¹ - δ := sub_pos.mpr hδr
      have hδ2 : r < (r⁻¹ - δ)⁻¹ := (lt_inv_comm₀ hδ1 hr).mp (by linarith)
      let ε := min ((r⁻¹ - δ)⁻¹ - r) (r / 2)
      have hε0 : 0 < ε := lt_min (sub_pos.mpr hδ2) (half_pos hr)
      have hεr : ε < r := (min_le_right _ _).trans_lt (half_lt_self hr)
      obtain ⟨c, hc, hbound⟩ := hdn ε ⟨hε0, hεr⟩
      refine ⟨c, hc, Eventually.of_forall fun n ↦ le_trans ?_ (hbound n)⟩
      gcongr
      have hle : r + ε ≤ (r⁻¹ - δ)⁻¹ := by linarith [min_le_left ((r⁻¹ - δ)⁻¹ - r) (r / 2)]
      calc r⁻¹ - δ = ((r⁻¹ - δ)⁻¹)⁻¹ := (inv_inv _).symm
        _ ≤ (r + ε)⁻¹ := (inv_le_inv₀ (inv_pos.mpr hδ1) (by linarith)).mpr hle
  have hneg : Tendsto (fun n : ℕ ↦ -(Real.log ‖((e.symm : E →L[ℝ] E) ^ n) x‖ / (n : ℝ)))
      atTop (𝓝 (Real.log r)) := by
    simpa [Real.log_inv] using hnat.neg
  have htoNat : Tendsto Int.toNat atTop atTop :=
    tendsto_atTop_atTop.mpr fun n ↦ ⟨(n : ℤ), fun k hk ↦ by omega⟩
  have hcomp : Tendsto (fun k : ℤ ↦ (-k).toNat) atBot atTop :=
    htoNat.comp tendsto_neg_atBot_atTop
  refine (hneg.comp hcomp).congr' ?_
  filter_upwards [eventually_le_atBot (-1 : ℤ)] with k hk
  have hkn : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
  have hcast : (((-k).toNat : ℕ) : ℝ) = -(k : ℝ) := by exact_mod_cast hkn
  have heq : (e ^ k) x = ((e.symm : E →L[ℝ] E) ^ (-k).toNat) x := by
    rw [← zpow_neg_natCast_apply, hkn, neg_neg]
  simp only [Function.comp_apply, heq, hcast, div_neg, neg_neg]

private lemma symm_pow_mem_modulusSubspace_eq (e : E ≃L[ℝ] E) {r : ℝ} (hr : 0 < r) {x : E}
    (hx_mem : x ∈ modulusSubspace (e : End ℝ E) (· = r)) (n : ℕ) :
    ((e.symm : E →L[ℝ] E) ^ n) x ∈ modulusSubspace (e : End ℝ E) (· = r) := by
  rw [modulusSubspace_eq_symm_inv e hr] at hx_mem ⊢
  exact pow_mem_modulusSubspace (T := (e.symm : E →L[ℝ] E)) hx_mem n

end BasicHelpers

section FinDimEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The stable projection of `e.symm` equals the unstable projection of `e`. -/
@[simp] theorem stableProjL_symm (e : E ≃L[ℝ] E) :
    stableProjL (e.symm : E →L[ℝ] E) = unstableProjL (e : E →L[ℝ] E) := by
  ext x
  have h1 : modulusSubspace ((e.symm : E →L[ℝ] E) : End ℝ E) (· < 1) =
      unstableSubspace (e : End ℝ E) := by
    change modulusSubspace (e.toLinearEquiv.symm : End ℝ E) (· < 1) = _
    rw [← stableSubspace_def, stableSubspace_symm]
  have h2 : modulusSubspace ((e.symm : E →L[ℝ] E) : End ℝ E) (fun r ↦ ¬ r < 1) =
      centerStableSubspace (e : End ℝ E) := by
    rw [show (fun r : ℝ ↦ ¬ r < 1) = (fun r : ℝ ↦ 1 ≤ r) by ext; exact not_lt]
    change modulusSubspace (e.toLinearEquiv.symm : End ℝ E) (1 ≤ ·) = _
    rw [← centerUnstableSubspace_def, centerUnstableSubspace_symm]
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp
    ((isCompl_centerStableSubspace_unstableSubspace (e : End ℝ E)).sup_eq_top ▸
      Submodule.mem_top : x ∈ centerStableSubspace (e : End ℝ E) ⊔ unstableSubspace (e : End ℝ E))
  have hu' : u ∈ modulusSubspace ((e.symm : E →L[ℝ] E) : End ℝ E) (fun r ↦ ¬ r < 1) := h2 ▸ hu
  have hv' : v ∈ modulusSubspace ((e.symm : E →L[ℝ] E) : End ℝ E) (· < 1) := h1 ▸ hv
  have hu'' : u ∈ modulusSubspace (e : End ℝ E) (fun r ↦ ¬ 1 < r) := by
    rw [centerStableSubspace_def] at hu
    exact modulusSubspace_mono _ (fun _ h ↦ not_lt.mpr h) hu
  have hv'' : v ∈ modulusSubspace (e : End ℝ E) (1 < ·) := by
    rw [unstableSubspace_def] at hv; exact hv
  rw [stableProjL_def, unstableProjL_def, _root_.map_add, _root_.map_add,
    (modulusProjL_apply_eq_zero_iff (e.symm : E →L[ℝ] E) (· < 1) u).mpr hu',
    modulusProjL_apply_of_mem (e.symm : E →L[ℝ] E) hv',
    (modulusProjL_apply_eq_zero_iff (e : E →L[ℝ] E) (1 < ·) u).mpr hu'',
    modulusProjL_apply_of_mem (e : E →L[ℝ] E) hv'']

/-- The unstable projection of `e.symm` equals the stable projection of `e`. -/
@[simp] theorem unstableProjL_symm (e : E ≃L[ℝ] E) :
    unstableProjL (e.symm : E →L[ℝ] E) = stableProjL (e : E →L[ℝ] E) := by
  simpa using (stableProjL_symm e.symm).symm

/-- The center projection of `e.symm` equals the center projection of `e`. -/
@[simp] theorem centerProjL_symm (e : E ≃L[ℝ] E) :
    centerProjL (e.symm : E →L[ℝ] E) = centerProjL (e : E →L[ℝ] E) := by
  ext x
  have h1 : modulusSubspace ((e.symm : E →L[ℝ] E) : End ℝ E) (· = 1) =
      modulusSubspace (e : End ℝ E) (· = 1) := by
    change modulusSubspace (e.toLinearEquiv.symm : End ℝ E) (· = 1) = _
    rw [← centerSubspace_def, centerSubspace_symm, centerSubspace_def]
  have h2 : modulusSubspace ((e.symm : E →L[ℝ] E) : End ℝ E) (· ≠ 1) =
      modulusSubspace (e : End ℝ E) (· ≠ 1) := by
    have hsplit (f : End ℝ E) :
        modulusSubspace f (· ≠ 1) = stableSubspace f ⊔ unstableSubspace f := by
      rw [stableSubspace_def, unstableSubspace_def, ← modulusSubspace_sup]
      congr 1; ext r; exact ne_iff_lt_or_gt
    change modulusSubspace (e.toLinearEquiv.symm : End ℝ E) (· ≠ 1) = _
    rw [hsplit, hsplit, stableSubspace_symm, unstableSubspace_symm, sup_comm]
  have hcomp := (modulusSubspace_isCompl_not ((e : E →L[ℝ] E) : End ℝ E) (· = 1)).sup_eq_top
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hcomp ▸ Submodule.mem_top : x ∈ _)
  simp only [centerProjL_def, _root_.map_add]
  rw [modulusProjL_apply_of_mem (e.symm : E →L[ℝ] E) (h1 ▸ hu),
    modulusProjL_apply_of_mem (e : E →L[ℝ] E) hu,
    (modulusProjL_apply_eq_zero_iff (e.symm : E →L[ℝ] E) (· = 1) v).mpr (h2 ▸ hv),
    (modulusProjL_apply_eq_zero_iff (e : E →L[ℝ] E) (· = 1) v).mpr hv]

/-- Backward exponential contraction bound for `e.symm` on the unstable subspace `E⁺(e)`. -/
theorem exists_norm_symm_pow_le_on_unstableSubspace (e : E ≃L[ℝ] E) :
    ∃ C ≥ (1 : ℝ), ∃ a ∈ Set.Ioo (0 : ℝ) 1, ∀ (n : ℕ) (x : E),
      x ∈ unstableSubspace (e : End ℝ E) →
      ‖((e.symm : E →L[ℝ] E) ^ n) x‖ ≤ C * a ^ n * ‖x‖ := by
  have heq : unstableSubspace (e : End ℝ E) = stableSubspace ((e.symm : E →L[ℝ] E) : End ℝ E) :=
    (stableSubspace_symm e.toLinearEquiv).symm
  rw [heq]
  exact exists_norm_pow_le_on_stableSubspace (e.symm : E →L[ℝ] E)

/-- Forward exponential expansion bound for `e` on the unstable subspace `E⁺(e)`. -/
theorem exists_le_norm_pow_on_unstableSubspace (e : E ≃L[ℝ] E) :
    ∃ c > (0 : ℝ), ∃ b > (1 : ℝ), ∀ (n : ℕ) (x : E),
      x ∈ unstableSubspace (e : End ℝ E) →
      c * b ^ n * ‖x‖ ≤ ‖((e : E →L[ℝ] E) ^ n) x‖ := by
  obtain ⟨C, hC, a, ⟨ha0, ha1⟩, hbound⟩ := exists_norm_symm_pow_le_on_unstableSubspace e
  refine ⟨C⁻¹, inv_pos.mpr (by linarith), a⁻¹, one_lt_inv₀ ha0 |>.mpr ha1, fun n x hx ↦ ?_⟩
  rw [unstableSubspace_def] at hx
  have hmem : ((e : E →L[ℝ] E) ^ n) x ∈ unstableSubspace (e : End ℝ E) := by
    rw [unstableSubspace_def]; exact pow_mem_modulusSubspace (T := (e : E →L[ℝ] E)) hx n
  have h1 := hbound n (((e : E →L[ℝ] E) ^ n) x) hmem
  rw [coe_pow_symm_pow_apply] at h1
  have hC0 : 0 < C := by linarith
  calc C⁻¹ * a⁻¹ ^ n * ‖x‖
      ≤ C⁻¹ * a⁻¹ ^ n * (C * a ^ n * ‖((e : E →L[ℝ] E) ^ n) x‖) := by gcongr
    _ = (C⁻¹ * C) * (a⁻¹ * a) ^ n * ‖((e : E →L[ℝ] E) ^ n) x‖ := by rw [mul_pow]; ring
    _ = ‖((e : E →L[ℝ] E) ^ n) x‖ := by
        rw [inv_mul_cancel₀ hC0.ne', inv_mul_cancel₀ ha0.ne', one_pow, one_mul, one_mul]

/-- Two-sided growth/decay bounds on a single modulus subspace `modulusSubspace e (· = r)` for
`0 < ε < r`. -/
theorem exists_bounds_on_modulusSubspace_eq (e : E ≃L[ℝ] E) {r ε : ℝ}
    (hr : 0 < r) (hε0 : 0 < ε) (hεr : ε < r) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ (n : ℕ) (x : E),
      x ∈ modulusSubspace (e : End ℝ E) (· = r) →
      c * (r - ε) ^ n * ‖x‖ ≤ ‖((e : E →L[ℝ] E) ^ n) x‖ ∧
      ‖((e : E →L[ℝ] E) ^ n) x‖ ≤ C * (r + ε) ^ n * ‖x‖ := by
  have hrε : 0 < r - ε := sub_pos.mpr hεr
  obtain ⟨C₁, hC₁, a₁, ⟨ha₁0, ha₁lt⟩, hup⟩ :=
    exists_norm_pow_le_on_modulusSubspace_lt (e : E →L[ℝ] E) (by linarith : 0 < r + ε)
  obtain ⟨C₂, hC₂, a₂, ⟨ha₂0, ha₂lt⟩, hdn⟩ :=
    exists_norm_pow_le_on_modulusSubspace_lt (e.symm : E →L[ℝ] E) (inv_pos.mpr hrε)
  refine ⟨C₂⁻¹, C₁, inv_pos.mpr (by linarith), hC₁, fun n x hx ↦ ⟨?_, ?_⟩⟩
  · have hmem_symm : ((e : E →L[ℝ] E) ^ n) x ∈
        modulusSubspace ((e.symm : E →L[ℝ] E) : End ℝ E) (· < (r - ε)⁻¹) := by
      have hn : ((e : E →L[ℝ] E) ^ n) x ∈ modulusSubspace (e : End ℝ E) (· = r) :=
        pow_mem_modulusSubspace (T := (e : E →L[ℝ] E)) hx n
      rw [modulusSubspace_eq_symm_inv e hr] at hn
      exact modulusSubspace_mono _ (fun s hs ↦ by
        rw [hs]; exact (inv_lt_inv₀ hr hrε).mpr (by linarith)) hn
    have h1 := hdn n (((e : E →L[ℝ] E) ^ n) x) hmem_symm
    rw [coe_pow_symm_pow_apply] at h1
    have h2 : a₂ ^ n ≤ ((r - ε)⁻¹) ^ n := pow_le_pow_left₀ ha₂0.le ha₂lt.le n
    have h3 : ‖x‖ ≤ C₂ * ((r - ε)⁻¹) ^ n * ‖((e : E →L[ℝ] E) ^ n) x‖ :=
      h1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (by linarith)) (norm_nonneg _))
    have hC₂0 : 0 < C₂ := by linarith
    calc C₂⁻¹ * (r - ε) ^ n * ‖x‖
        ≤ C₂⁻¹ * (r - ε) ^ n * (C₂ * ((r - ε)⁻¹) ^ n * ‖((e : E →L[ℝ] E) ^ n) x‖) := by gcongr
      _ = (C₂⁻¹ * C₂) * ((r - ε) * (r - ε)⁻¹) ^ n * ‖((e : E →L[ℝ] E) ^ n) x‖ := by
          rw [mul_pow]; ring
      _ = ‖((e : E →L[ℝ] E) ^ n) x‖ := by
          rw [inv_mul_cancel₀ hC₂0.ne', mul_inv_cancel₀ hrε.ne', one_pow, one_mul, one_mul]
  · have hmem : x ∈ modulusSubspace (e : End ℝ E) (· < r + ε) :=
      modulusSubspace_mono _ (fun s hs ↦ by linarith) hx
    have h1 := hup n x hmem
    have h2 : a₁ ^ n ≤ (r + ε) ^ n := pow_le_pow_left₀ ha₁0.le ha₁lt.le n
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h2 (by linarith)) (norm_nonneg x))

/-- For `0 < r` and nonzero `x ∈ modulusSubspace (e : End ℝ E) (· = r)`, the forward discrete
Lyapunov exponent `lim_{k → +∞} (1/k) log ‖(e ^ k) x‖` equals `Real.log r`. -/
theorem tendsto_log_norm_zpow_div_atTop_of_mem_modulusSubspace_eq (e : E ≃L[ℝ] E) {r : ℝ}
    (hr : 0 < r) {x : E} (hx : x ≠ 0) (hx_mem : x ∈ modulusSubspace (e : End ℝ E) (· = r)) :
    Tendsto (fun k : ℤ ↦ Real.log ‖(e ^ k) x‖ / (k : ℝ)) atTop (𝓝 (Real.log r)) := by
  refine tendsto_log_norm_zpow_div_atTop_of_nat_bounds hr e hx ?_ ?_
  · rintro ε ⟨hε0, hεr⟩
    obtain ⟨_, C, _, _, hb⟩ := exists_bounds_on_modulusSubspace_eq e hr hε0 hεr
    exact ⟨C * ‖x‖, by positivity, fun n ↦ by
      calc ‖((e : E →L[ℝ] E) ^ n) x‖ ≤ C * (r + ε) ^ n * ‖x‖ := (hb n x hx_mem).2
        _ = C * ‖x‖ * (r + ε) ^ n := by ring⟩
  · rintro ε ⟨hε0, hεr⟩
    obtain ⟨c, _, _, _, hb⟩ := exists_bounds_on_modulusSubspace_eq e hr hε0 hεr
    exact ⟨c * ‖x‖, by positivity, fun n ↦ by
      calc c * ‖x‖ * (r - ε) ^ n = c * (r - ε) ^ n * ‖x‖ := by ring
        _ ≤ ‖((e : E →L[ℝ] E) ^ n) x‖ := (hb n x hx_mem).1⟩

/-- For `0 < r` and nonzero `x ∈ modulusSubspace (e : End ℝ E) (· = r)`, the backward discrete
Lyapunov exponent `lim_{k → -∞} (1/k) log ‖(e ^ k) x‖` equals `Real.log r`. -/
theorem tendsto_log_norm_zpow_div_atBot_of_mem_modulusSubspace_eq (e : E ≃L[ℝ] E) {r : ℝ}
    (hr : 0 < r) {x : E} (hx : x ≠ 0) (hx_mem : x ∈ modulusSubspace (e : End ℝ E) (· = r)) :
    Tendsto (fun k : ℤ ↦ Real.log ‖(e ^ k) x‖ / (k : ℝ)) atBot (𝓝 (Real.log r)) := by
  refine tendsto_log_norm_zpow_div_atBot_of_nat_bounds hr e hx ?_ ?_
  · rintro ε ⟨hε0, hεr⟩
    obtain ⟨c, _, _, _, hb⟩ := exists_bounds_on_modulusSubspace_eq e hr hε0 hεr
    refine ⟨c⁻¹ * ‖x‖, by positivity, fun n ↦ ?_⟩
    have h1 := (hb n _ (symm_pow_mem_modulusSubspace_eq e hr hx_mem n)).1
    rw [coe_pow_coe_symm_pow_apply] at h1
    have hrε : 0 < r - ε := sub_pos.mpr hεr
    calc ‖((e.symm : E →L[ℝ] E) ^ n) x‖
        = c⁻¹ * (r - ε)⁻¹ ^ n * (c * (r - ε) ^ n * ‖((e.symm : E →L[ℝ] E) ^ n) x‖) := by
          rw [inv_pow]; field_simp
      _ ≤ c⁻¹ * (r - ε)⁻¹ ^ n * ‖x‖ := by gcongr
      _ = c⁻¹ * ‖x‖ * (r - ε)⁻¹ ^ n := by ring
  · rintro ε ⟨hε0, hεr⟩
    obtain ⟨_, C, _, hC1, hb⟩ := exists_bounds_on_modulusSubspace_eq e hr hε0 hεr
    refine ⟨C⁻¹ * ‖x‖, by positivity, fun n ↦ ?_⟩
    have h1 := (hb n _ (symm_pow_mem_modulusSubspace_eq e hr hx_mem n)).2
    rw [coe_pow_coe_symm_pow_apply] at h1
    have hC0 : 0 < C := by linarith
    have hrε : 0 < r + ε := by linarith
    calc C⁻¹ * ‖x‖ * (r + ε)⁻¹ ^ n
        ≤ C⁻¹ * (C * (r + ε) ^ n * ‖((e.symm : E →L[ℝ] E) ^ n) x‖) * (r + ε)⁻¹ ^ n := by gcongr
      _ = ‖((e.symm : E →L[ℝ] E) ^ n) x‖ := by rw [inv_pow]; field_simp

/-- The finite set of characteristic-polynomial root moduli on which the modulus-level
projection of `x` under `e` is nonzero. -/
noncomputable def activeModuli (e : E ≃L[ℝ] E) (x : E) : Finset ℝ :=
  @Finset.filter ℝ (fun r ↦ modulusProjL (e : E →L[ℝ] E) (· = r) x ≠ 0) (Classical.decPred _)
    (moduliSet (e : End ℝ E).charpoly)

theorem activeModuli_def (e : E ≃L[ℝ] E) (x : E) :
    activeModuli e x = @Finset.filter ℝ (fun r ↦ modulusProjL (e : E →L[ℝ] E) (· = r) x ≠ 0)
      (Classical.decPred _) (moduliSet (e : End ℝ E).charpoly) := by rfl

/-- Membership characterization for `activeModuli e x`. -/
@[simp]
theorem mem_activeModuli_iff {e : E ≃L[ℝ] E} {x : E} {r : ℝ} :
    r ∈ activeModuli e x ↔
      r ∈ moduliSet (e : End ℝ E).charpoly ∧ modulusProjL (e : E →L[ℝ] E) (· = r) x ≠ 0 := by
  simp [activeModuli]

private lemma sum_modulusProjL_eq_self (e : E ≃L[ℝ] E) (x : E) :
    ∑ r ∈ moduliSet (e : End ℝ E).charpoly, modulusProjL (e : E →L[ℝ] E) (· = r) x = x := by
  have h := DFunLike.congr_fun (sum_modulusProjL_moduliSet (e : E →L[ℝ] E)) x
  rw [sum_apply, id_apply] at h
  exact h

/-- Every nonzero vector `x` has nonempty `activeModuli e x`. -/
theorem activeModuli_nonempty (e : E ≃L[ℝ] E) {x : E} (hx : x ≠ 0) :
    (activeModuli e x).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h0 : ∑ r ∈ moduliSet (e : End ℝ E).charpoly,
      modulusProjL (e : E →L[ℝ] E) (· = r) x = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    by_contra hne
    have hmem : r ∈ activeModuli e x := mem_activeModuli_iff.mpr ⟨hr, hne⟩
    simp [h] at hmem
  exact hx ((sum_modulusProjL_eq_self e x).symm.trans h0)

private lemma mem_modulusSubspace_le_max_activeModuli (e : E ≃L[ℝ] E) {x : E} (hx : x ≠ 0) :
    x ∈ modulusSubspace (e : End ℝ E)
      (· ≤ (activeModuli e x).max' (activeModuli_nonempty e hx)) := by
  let rmax := (activeModuli e x).max' (activeModuli_nonempty e hx)
  have hsum_mem :
      (∑ r ∈ moduliSet (e : End ℝ E).charpoly, modulusProjL (e : E →L[ℝ] E) (· = r) x) ∈
        modulusSubspace (e : End ℝ E) (· ≤ rmax) := by
    refine Submodule.sum_mem _ fun r hr ↦ ?_
    by_cases h0 : modulusProjL (e : E →L[ℝ] E) (· = r) x = 0
    · rw [h0]; exact Submodule.zero_mem _
    · have hmem : r ∈ activeModuli e x := mem_activeModuli_iff.mpr ⟨hr, h0⟩
      have hle : r ≤ rmax := Finset.le_max' _ _ hmem
      exact modulusSubspace_mono _ (fun _ (hs : _ = r) ↦ hs ▸ hle)
        (modulusProjL_apply_mem (e : E →L[ℝ] E) (· = r) x)
  rwa [sum_modulusProjL_eq_self e x] at hsum_mem

private lemma mem_modulusSubspace_ge_min_activeModuli (e : E ≃L[ℝ] E) {x : E} (hx : x ≠ 0) :
    x ∈ modulusSubspace (e : End ℝ E)
      ((activeModuli e x).min' (activeModuli_nonempty e hx) ≤ ·) := by
  let rmin := (activeModuli e x).min' (activeModuli_nonempty e hx)
  have hsum_mem :
      (∑ r ∈ moduliSet (e : End ℝ E).charpoly, modulusProjL (e : E →L[ℝ] E) (· = r) x) ∈
        modulusSubspace (e : End ℝ E) (rmin ≤ ·) := by
    refine Submodule.sum_mem _ fun r hr ↦ ?_
    by_cases h0 : modulusProjL (e : E →L[ℝ] E) (· = r) x = 0
    · rw [h0]; exact Submodule.zero_mem _
    · have hmem : r ∈ activeModuli e x := mem_activeModuli_iff.mpr ⟨hr, h0⟩
      have hge : rmin ≤ r := Finset.min'_le _ _ hmem
      exact modulusSubspace_mono _ (fun _ (hs : _ = r) ↦ hs ▸ hge)
        (modulusProjL_apply_mem (e : E →L[ℝ] E) (· = r) x)
  rwa [sum_modulusProjL_eq_self e x] at hsum_mem

/-- For any nonzero vector `x`, the forward discrete Lyapunov exponent equals `Real.log` of the
largest active modulus of `x`. -/
theorem tendsto_log_norm_zpow_div_atTop_eq_log_max (e : E ≃L[ℝ] E) {x : E} (hx : x ≠ 0) :
    Tendsto (fun k : ℤ ↦ Real.log ‖(e ^ k) x‖ / (k : ℝ)) atTop
      (𝓝 (Real.log ((activeModuli e x).max' (activeModuli_nonempty e hx)))) := by
  set S := activeModuli e x
  have hS := activeModuli_nonempty e hx
  set rmax := S.max' hS
  have hrmax_mem := mem_activeModuli_iff.mp (Finset.max'_mem S hS)
  have hrmax_pos : 0 < rmax := pos_of_mem_charpoly_moduliSet e.toLinearEquiv hrmax_mem.1
  refine tendsto_log_norm_zpow_div_atTop_of_nat_bounds hrmax_pos e hx ?_ ?_
  · rintro ε ⟨hε0, hεr⟩
    obtain ⟨C, _, a, ⟨ha0, halt⟩, hb⟩ :=
      exists_norm_pow_le_on_modulusSubspace_lt (e : E →L[ℝ] E) (by linarith : 0 < rmax + ε)
    refine ⟨C * ‖x‖, by positivity, fun n ↦ ?_⟩
    have hmem : x ∈ modulusSubspace (e : End ℝ E) (· < rmax + ε) :=
      modulusSubspace_mono _ (fun s hs ↦ by linarith) (mem_modulusSubspace_le_max_activeModuli e hx)
    have h2 : a ^ n ≤ (rmax + ε) ^ n := pow_le_pow_left₀ ha0.le halt.le n
    calc ‖((e : E →L[ℝ] E) ^ n) x‖ ≤ C * a ^ n * ‖x‖ := hb n x hmem
      _ ≤ C * (rmax + ε) ^ n * ‖x‖ := by gcongr
      _ = C * ‖x‖ * (rmax + ε) ^ n := by ring
  · rintro ε ⟨hε0, hεr⟩
    let Pmax := modulusProjL (e : E →L[ℝ] E) (· = rmax)
    have hPmax_norm : 0 < ‖Pmax‖ := opNorm_pos_of_apply_ne_zero hrmax_mem.2
    have hPmax_x : 0 < ‖Pmax x‖ := norm_pos_iff.mpr hrmax_mem.2
    obtain ⟨c, _, hc0, _, hb⟩ := exists_bounds_on_modulusSubspace_eq e hrmax_pos hε0 hεr
    refine ⟨c * ‖Pmax x‖ / ‖Pmax‖, by positivity, fun n ↦ ?_⟩
    have hcomm : Pmax (((e : E →L[ℝ] E) ^ n) x) = ((e : E →L[ℝ] E) ^ n) (Pmax x) :=
      modulusProjL_pow_apply _ _ _ _
    have h1 := (hb n (Pmax x) (modulusProjL_apply_mem (e : E →L[ℝ] E) (· = rmax) x)).1
    have hle_proj : ‖((e : E →L[ℝ] E) ^ n) (Pmax x)‖ ≤ ‖Pmax‖ * ‖((e : E →L[ℝ] E) ^ n) x‖ := by
      rw [← hcomm]; exact le_opNorm _ _
    calc (c * ‖Pmax x‖ / ‖Pmax‖) * (rmax - ε) ^ n
        = (c * (rmax - ε) ^ n * ‖Pmax x‖) / ‖Pmax‖ := by ring
      _ ≤ ‖((e : E →L[ℝ] E) ^ n) (Pmax x)‖ / ‖Pmax‖ := by gcongr
      _ ≤ ‖((e : E →L[ℝ] E) ^ n) x‖ := by
          rw [div_le_iff₀ hPmax_norm, mul_comm]; exact hle_proj

/-- For any nonzero vector `x`, the backward discrete Lyapunov exponent equals `Real.log` of the
smallest active modulus of `x`. -/
theorem tendsto_log_norm_zpow_div_atBot_eq_log_min (e : E ≃L[ℝ] E) {x : E} (hx : x ≠ 0) :
    Tendsto (fun k : ℤ ↦ Real.log ‖(e ^ k) x‖ / (k : ℝ)) atBot
      (𝓝 (Real.log ((activeModuli e x).min' (activeModuli_nonempty e hx)))) := by
  set S := activeModuli e x
  have hS := activeModuli_nonempty e hx
  set rmin := S.min' hS
  have hrmin_mem := mem_activeModuli_iff.mp (Finset.min'_mem S hS)
  have hrmin_pos : 0 < rmin := pos_of_mem_charpoly_moduliSet e.toLinearEquiv hrmin_mem.1
  refine tendsto_log_norm_zpow_div_atBot_of_nat_bounds hrmin_pos e hx ?_ ?_
  · rintro ε ⟨hε0, hεr⟩
    have hrε : 0 < rmin - ε := sub_pos.mpr hεr
    obtain ⟨C, _, a, ⟨ha0, halt⟩, hb⟩ :=
      exists_norm_pow_le_on_modulusSubspace_lt (e.symm : E →L[ℝ] E) (inv_pos.mpr hrε)
    refine ⟨C * ‖x‖, by positivity, fun n ↦ ?_⟩
    have hmem : x ∈ modulusSubspace ((e.symm : E →L[ℝ] E) : End ℝ E) (· < (rmin - ε)⁻¹) := by
      change x ∈ modulusSubspace (e.toLinearEquiv.symm : End ℝ E) (· < (rmin - ε)⁻¹)
      rw [modulusSubspace_symm e.toLinearEquiv]
      refine modulusSubspace_mono _ (fun s hs ↦ ?_) (mem_modulusSubspace_ge_min_activeModuli e hx)
      have hs_pos : 0 < s := lt_of_lt_of_le hrmin_pos hs
      exact ⟨hs_pos, (inv_lt_inv₀ hs_pos hrε).mpr (by linarith)⟩
    have h2 : a ^ n ≤ (rmin - ε)⁻¹ ^ n := pow_le_pow_left₀ ha0.le halt.le n
    calc ‖((e.symm : E →L[ℝ] E) ^ n) x‖ ≤ C * a ^ n * ‖x‖ := hb n x hmem
      _ ≤ C * (rmin - ε)⁻¹ ^ n * ‖x‖ := by gcongr
      _ = C * ‖x‖ * (rmin - ε)⁻¹ ^ n := by ring
  · rintro ε ⟨hε0, hεr⟩
    let Pmin := modulusProjL (e : E →L[ℝ] E) (· = rmin)
    have hPmin_norm : 0 < ‖Pmin‖ := opNorm_pos_of_apply_ne_zero hrmin_mem.2
    have hPmin_x : 0 < ‖Pmin x‖ := norm_pos_iff.mpr hrmin_mem.2
    obtain ⟨_, C, _, hC1, hb⟩ := exists_bounds_on_modulusSubspace_eq e hrmin_pos hε0 hεr
    refine ⟨(C⁻¹ * ‖Pmin x‖) / ‖Pmin‖, by positivity, fun n ↦ ?_⟩
    have hmem_r : ((e.symm : E →L[ℝ] E) ^ n) (Pmin x) ∈ modulusSubspace (e : End ℝ E) (· = rmin) :=
      symm_pow_mem_modulusSubspace_eq e hrmin_pos
        (modulusProjL_apply_mem (e : E →L[ℝ] E) (· = rmin) x) n
    have h1 := (hb n _ hmem_r).2
    rw [coe_pow_coe_symm_pow_apply] at h1
    have hcomm : Pmin (((e.symm : E →L[ℝ] E) ^ n) x) = ((e.symm : E →L[ℝ] E) ^ n) (Pmin x) := by
      have hc : Commute (e.symm : E →L[ℝ] E) Pmin := by
        have := commute_modulusProjL (e : E →L[ℝ] E) (· = rmin)
        ext y
        have hy := DFunLike.congr_fun this.eq (e.symm y)
        change e (Pmin (e.symm y)) = Pmin (e (e.symm y)) at hy
        rw [e.apply_symm_apply] at hy
        change e.symm (Pmin y) = Pmin (e.symm y)
        rw [← hy, e.symm_apply_apply]
      exact DFunLike.congr_fun (hc.symm.pow_right n).eq x
    have hle_proj : ‖((e.symm : E →L[ℝ] E) ^ n) (Pmin x)‖ ≤
        ‖Pmin‖ * ‖((e.symm : E →L[ℝ] E) ^ n) x‖ := by
      rw [← hcomm]; exact le_opNorm _ _
    have hC0 : 0 < C := by linarith
    have hrε : 0 < rmin + ε := by linarith
    have h_low : C⁻¹ * ‖Pmin x‖ * (rmin + ε)⁻¹ ^ n ≤ ‖((e.symm : E →L[ℝ] E) ^ n) (Pmin x)‖ := by
      calc C⁻¹ * ‖Pmin x‖ * (rmin + ε)⁻¹ ^ n
          ≤ C⁻¹ * (C * (rmin + ε) ^ n * ‖((e.symm : E →L[ℝ] E) ^ n) (Pmin x)‖) *
              (rmin + ε)⁻¹ ^ n := by gcongr
        _ = ‖((e.symm : E →L[ℝ] E) ^ n) (Pmin x)‖ := by rw [inv_pow]; field_simp
    calc ((C⁻¹ * ‖Pmin x‖) / ‖Pmin‖) * (rmin + ε)⁻¹ ^ n
        = (C⁻¹ * ‖Pmin x‖ * (rmin + ε)⁻¹ ^ n) / ‖Pmin‖ := by ring
      _ ≤ ‖((e.symm : E →L[ℝ] E) ^ n) (Pmin x)‖ / ‖Pmin‖ := by gcongr
      _ ≤ ‖((e.symm : E →L[ℝ] E) ^ n) x‖ := by
          rw [div_le_iff₀ hPmin_norm, mul_comm]; exact hle_proj

/-- **Two-sided discrete Lyapunov exponent characterization**: for an invertible continuous linear
map `e : E ≃L[ℝ] E`, `0 < r`, and `x ≠ 0`, both the forward and backward limits of
`k ↦ Real.log ‖(e ^ k) x‖ / (k : ℝ)` equal `Real.log r` if and only if
`x ∈ modulusSubspace (e : End ℝ E) (· = r)`. -/
theorem tendsto_log_norm_zpow_div_iff (e : E ≃L[ℝ] E) {r : ℝ} (hr : 0 < r)
    {x : E} (hx : x ≠ 0) :
    (Tendsto (fun k : ℤ ↦ Real.log ‖(e ^ k) x‖ / (k : ℝ)) atTop (𝓝 (Real.log r)) ∧
      Tendsto (fun k : ℤ ↦ Real.log ‖(e ^ k) x‖ / (k : ℝ)) atBot (𝓝 (Real.log r))) ↔
      x ∈ modulusSubspace (e : End ℝ E) (· = r) := by
  constructor
  · rintro ⟨htop, hbot⟩
    have hmax := tendsto_nhds_unique (tendsto_log_norm_zpow_div_atTop_eq_log_max e hx) htop
    have hmin := tendsto_nhds_unique (tendsto_log_norm_zpow_div_atBot_eq_log_min e hx) hbot
    set S := activeModuli e x
    have hS := activeModuli_nonempty e hx
    have hmax_pos : 0 < S.max' hS := pos_of_mem_charpoly_moduliSet e.toLinearEquiv
      (mem_activeModuli_iff.mp (Finset.max'_mem S hS)).1
    have hmin_pos : 0 < S.min' hS := pos_of_mem_charpoly_moduliSet e.toLinearEquiv
      (mem_activeModuli_iff.mp (Finset.min'_mem S hS)).1
    have hrmax : S.max' hS = r := Real.log_injOn_pos hmax_pos hr hmax
    have hrmin : S.min' hS = r := Real.log_injOn_pos hmin_pos hr hmin
    have hzero : ∀ s ∈ moduliSet (e : End ℝ E).charpoly, s ≠ r →
        modulusProjL (e : E →L[ℝ] E) (· = s) x = 0 := by
      intro s hs hsr
      by_contra hne
      have hsS : s ∈ S := mem_activeModuli_iff.mpr ⟨hs, hne⟩
      have h1 : r ≤ s := hrmin ▸ Finset.min'_le S s hsS
      have h2 : s ≤ r := hrmax ▸ Finset.le_max' S s hsS
      exact hsr (le_antisymm h2 h1)
    by_cases hrM : r ∈ moduliSet (e : End ℝ E).charpoly
    · have hsum_eq :
          ∑ s ∈ moduliSet (e : End ℝ E).charpoly, modulusProjL (e : E →L[ℝ] E) (· = s) x =
            modulusProjL (e : E →L[ℝ] E) (· = r) x :=
        Finset.sum_eq_single r hzero (fun h ↦ absurd hrM h)
      rw [sum_modulusProjL_eq_self] at hsum_eq
      rw [hsum_eq]
      exact modulusProjL_apply_mem (e : E →L[ℝ] E) (· = r) x
    · have hx0 :
          ∑ s ∈ moduliSet (e : End ℝ E).charpoly, modulusProjL (e : E →L[ℝ] E) (· = s) x = 0 :=
        Finset.sum_eq_zero fun s hs ↦ hzero s hs (fun hsr ↦ hrM (hsr ▸ hs))
      rw [sum_modulusProjL_eq_self] at hx0
      exact absurd hx0 hx
  · intro hmem
    exact ⟨tendsto_log_norm_zpow_div_atTop_of_mem_modulusSubspace_eq e hr hx hmem,
      tendsto_log_norm_zpow_div_atBot_of_mem_modulusSubspace_eq e hr hx hmem⟩

end FinDimEquiv

end Papers.arxiv_2212_05308
