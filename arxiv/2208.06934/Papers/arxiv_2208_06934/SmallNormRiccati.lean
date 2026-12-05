module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Chuaqui, Rodrigo Hernández,
   "Families of Homomorphic Mappings in the Polydisk", arXiv:2208.06934,
   https://arxiv.org/abs/2208.06934. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2208_06934.MoebiusNormalization
public import Papers.arxiv_2208_06934.Preliminaries
public import Papers.arxiv_2208_06934.SchwarzianNorm

import all Papers.arxiv_2208_06934.Preliminaries
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2208_06934.SchwarzianBounds
import Papers.arxiv_2208_06934.SmallNormSliceBounds

/-!
# Section 3 Small-Norm Non-Vanishing and Logarithmic Gradient Bound (Theorem 3.8)

This module formalizes Theorem 3.8 of Martin Chuaqui and
Rodrigo Hernández, *Families of Homomorphic Mappings in the Polydisk* (`arXiv:2208.06934v1`),
establishing that for `2 ≤ n` and `n √n α ≤ 1 / 6.1`, every normalized solution `u(0) = 1`,
`∇u(0) = 0` of a canonical completely integrable Schwarzian PDE system with `‖P‖ ≤ α` is
zero-free on `polydisk n` and satisfies
`√n * |∇u(z) / u(z)| ≤ ‖z‖ / (1 - ‖z‖^2)` (and hence `|∇u(z) / u(z)| ≤ ‖z‖ / (1 - ‖z‖^2)`),
proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_06934.theorem38_pde_solution_ne_zero_and_sqrt_log_grad_le`: zero-freeness
  `u z ≠ 0` and strengthened Euclidean bound
  `Real.sqrt n * euclidNorm ((u z)⁻¹ • cGrad u z) ≤ ‖z‖ / (1 - ‖z‖ ^ 2)` for `2 ≤ n` and
  `n √n α ≤ 1 / 6.1`.
* `Papers.arxiv_2208_06934.theorem38_pde_solution_ne_zero_and_log_grad_le`: Theorem 3.8
  bound `u z ≠ 0 ∧ euclidNorm ((u z)⁻¹ • cGrad u z) ≤ ‖z‖ / (1 - ‖z‖ ^ 2)`.
* `Papers.arxiv_2208_06934.theorem38_normalizedPDESol_ne_zero_and_sqrt_log_grad_le`,
  `Papers.arxiv_2208_06934.theorem38_normalizedPDESol_ne_zero_and_log_grad_le`: specializations
  to `normalizedPDESol f u₀` for `f ∈ polydiskFamily n α`.

## Source correspondence

* Section 3, Theorem 3.8 (lines 744–776): `theorem38_pde_solution_ne_zero_and_sqrt_log_grad_le`,
  `theorem38_pde_solution_ne_zero_and_log_grad_le`,
  `theorem38_normalizedPDESol_ne_zero_and_log_grad_le`.

## Formalization Notes

* Theorem 3.8 requires `2 ≤ n` because for `n = 1` every canonical system has `P = 0` while `P^0`
  is unconstrained; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Matrix intervalIntegral

namespace Papers.arxiv_2208_06934

/-! ### 1. General Riccati Barrier Comparison (`a₀ + b₀ ≤ 1`) -/

private lemma riccati_barrier_comparison_integral {a₀ b₀ T : ℝ} (hT0 : 0 ≤ T) (hT1 : T < 1)
    (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (hab : a₀ + b₀ ≤ 1)
    {h : ℝ → ℝ} (hh_cont : ContinuousOn h (Icc 0 T)) (hh_nn : ∀ x ∈ Icc 0 T, 0 ≤ h x)
    (hinit : h 0 ≤ 0)
    (hh_sub : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
      h t₂ - h t₁ ≤
        ∫ x in t₁..t₂, (a₀ / (1 - x ^ 2) * h x + b₀ / (1 - x ^ 2) ^ 2 + (h x) ^ 2))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    h t ≤ t / (1 - t ^ 2) := by
  have h1T : 0 < 1 - T := sub_pos.mpr hT1
  have ht_lt1 : t < 1 := ht.2.trans_lt hT1
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht_lt1]
  have h_forall_delta : ∀ δ ∈ Ioo (0 : ℝ) (1 - T), h t ≤ (t + δ) / (1 - (t + δ) ^ 2) := by
    intro δ hδ
    let Y : ℝ → ℝ := fun x ↦ (x + δ) / (1 - (x + δ) ^ 2)
    have hY_den_pos : ∀ x ∈ Icc 0 T, 0 < 1 - (x + δ) ^ 2 := fun x hx ↦ by
      have hx1 : 0 < x + δ := by linarith [hx.1, hδ.1]
      have hx2 : x + δ < 1 := by linarith [hx.2, hδ.2]
      nlinarith
    have hY_cont : ContinuousOn Y (Icc 0 T) :=
      (continuousOn_id.add continuousOn_const).div
        (continuousOn_const.sub ((continuousOn_id.add continuousOn_const).pow 2))
        fun x hx ↦ (hY_den_pos x hx).ne'
    have hY0_pos : 0 < Y 0 := by
      dsimp only [Y]; rw [zero_add]
      exact div_pos hδ.1 (by simpa using hY_den_pos 0 ⟨le_rfl, hT0⟩)
    by_contra! hlt
    let Z : Set ℝ := Icc 0 T ∩ {x : ℝ | Y x ≤ h x}
    have hZ_ne : Z.Nonempty := ⟨t, ht, hlt.le⟩
    have hZ_eq : Z = Icc 0 T ∩ (fun x ↦ Y x - h x) ⁻¹' Iic 0 := by
      ext x; simp [Z]
    have hZ_closed : IsClosed Z := by
      rw [hZ_eq]
      exact (hY_cont.sub hh_cont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    have hZ_bdd : BddBelow Z := ⟨0, fun x hx ↦ hx.1.1⟩
    let tStar := sInf Z
    have htStar_mem : tStar ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
    have htStar_pos : 0 < tStar := by
      rcases lt_or_eq_of_le htStar_mem.1.1 with hpos | h0
      · exact hpos
      · have : Y 0 ≤ h 0 := h0 ▸ htStar_mem.2
        linarith
    have hle_on : ∀ x ∈ Icc 0 tStar, h x ≤ Y x := by
      have htStar_le : h tStar ≤ Y tStar := by
        have hlt_sub : ∀ u ∈ Ico 0 tStar, h u ≤ Y u := fun u hu ↦ by
          by_contra! hu_gt
          have hu_Z : u ∈ Z := ⟨⟨hu.1, hu.2.le.trans htStar_mem.1.2⟩, hu_gt.le⟩
          exact (not_le_of_gt hu.2) (csInf_le hZ_bdd hu_Z)
        have hsub_icc : Ico 0 tStar ⊆ Icc 0 T :=
          fun u hu ↦ ⟨hu.1, hu.2.le.trans htStar_mem.1.2⟩
        have hne : (𝓝[Ico 0 tStar] tStar).NeBot :=
          mem_closure_iff_nhdsWithin_neBot.mp
            (by rw [closure_Ico htStar_pos.ne]; exact right_mem_Icc.mpr htStar_pos.le)
        have h_cont_diff : ContinuousWithinAt (fun x ↦ Y x - h x) (Ico 0 tStar) tStar :=
          ((hY_cont.sub hh_cont) tStar htStar_mem.1).mono hsub_icc
        have hnn := ge_of_tendsto h_cont_diff
          (eventually_nhdsWithin_of_forall fun u hu ↦ sub_nonneg.mpr (hlt_sub u hu))
        linarith
      intro x hx
      rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
      · exact htStar_le
      · by_contra! hx_gt
        have hx_Z : x ∈ Z := ⟨⟨hx.1, hx_lt.le.trans htStar_mem.1.2⟩, hx_gt.le⟩
        exact (not_le_of_gt hx_lt) (csInf_le hZ_bdd hx_Z)
    have htStar_eq : h tStar = Y tStar :=
      le_antisymm (hle_on tStar ⟨htStar_pos.le, le_rfl⟩) htStar_mem.2
    have hY_deriv : ∀ x ∈ uIcc 0 tStar,
        HasDerivAt Y ((1 + (x + δ) ^ 2) / (1 - (x + δ) ^ 2) ^ 2) x := by
      intro x hx
      rw [uIcc_of_le htStar_pos.le] at hx
      have hxT : x ∈ Icc 0 T := ⟨hx.1, hx.2.trans htStar_mem.1.2⟩
      have hden_ne : 1 - (x + δ) ^ 2 ≠ 0 := (hY_den_pos x hxT).ne'
      have hd1 : HasDerivAt (fun s : ℝ ↦ s + δ) 1 x := (hasDerivAt_id x).add_const δ
      have hd2 : HasDerivAt (fun s : ℝ ↦ 1 - (s + δ) ^ 2) (-(2 * (x + δ))) x := by
        simpa using (hd1.pow 2).const_sub 1
      refine (hd1.div hd2 hden_ne).congr_deriv ?_
      ring
    have h1_sub_pos : ∀ x ∈ Icc 0 T, 0 < 1 - x ^ 2 := fun x hx ↦ by
      have hx1 : x < 1 := hx.2.trans_lt hT1
      nlinarith [hx.1, hx1]
    have hsub_uicc : uIcc 0 tStar ⊆ Icc 0 T := by
      rw [uIcc_of_le htStar_pos.le]
      exact Icc_subset_Icc_right htStar_mem.1.2
    have hi_lhs : IntervalIntegrable
        (fun x ↦ a₀ / (1 - x ^ 2) * h x + b₀ / (1 - x ^ 2) ^ 2 + (h x) ^ 2)
        volume 0 tStar := by
      refine ((((continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
        fun x hx ↦ (h1_sub_pos x hx).ne').mul hh_cont).add
          (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
            fun x hx ↦ pow_ne_zero 2 (h1_sub_pos x hx).ne')).add (hh_cont.pow 2)
          |>.mono hsub_uicc).intervalIntegrable
    have hY'_cont : ContinuousOn (fun x ↦ (1 + (x + δ) ^ 2) / (1 - (x + δ) ^ 2) ^ 2)
        (Icc 0 T) :=
      (continuousOn_const.add ((continuousOn_id.add continuousOn_const).pow 2)).div
        ((continuousOn_const.sub ((continuousOn_id.add continuousOn_const).pow 2)).pow 2)
        fun x hx ↦ pow_ne_zero 2 (hY_den_pos x hx).ne'
    have hi_rhs : IntervalIntegrable (fun x ↦ (1 + (x + δ) ^ 2) / (1 - (x + δ) ^ 2) ^ 2)
        volume 0 tStar := (hY'_cont.mono hsub_uicc).intervalIntegrable
    have hftc_Y : ∫ x in (0 : ℝ)..tStar, (1 + (x + δ) ^ 2) / (1 - (x + δ) ^ 2) ^ 2 =
        Y tStar - Y 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hY_deriv hi_rhs
    have hint_le :
        ∫ x in (0 : ℝ)..tStar, (a₀ / (1 - x ^ 2) * h x + b₀ / (1 - x ^ 2) ^ 2 + (h x) ^ 2) ≤
          Y tStar - Y 0 := by
      rw [← hftc_Y]
      refine intervalIntegral.integral_mono_on htStar_pos.le hi_lhs hi_rhs fun x hx ↦ ?_
      have hxT : x ∈ Icc 0 T := ⟨hx.1, hx.2.trans htStar_mem.1.2⟩
      have hdY_pos : 0 < 1 - (x + δ) ^ 2 := hY_den_pos x hxT
      have hdx_ge : 1 - (x + δ) ^ 2 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hδ.1]
      have hhx_nn : 0 ≤ h x := hh_nn x hxT
      have hhx_le : h x ≤ Y x := hle_on x hx
      have ht1 : a₀ / (1 - x ^ 2) * h x ≤ a₀ * (x + δ) / (1 - (x + δ) ^ 2) ^ 2 := by
        calc a₀ / (1 - x ^ 2) * h x
            ≤ a₀ / (1 - (x + δ) ^ 2) * Y x :=
              mul_le_mul (div_le_div_of_nonneg_left ha₀ hdY_pos hdx_ge) hhx_le hhx_nn
                (div_nonneg ha₀ hdY_pos.le)
          _ = a₀ * (x + δ) / (1 - (x + δ) ^ 2) ^ 2 := by
              dsimp only [Y]; field_simp [hdY_pos.ne']
      have ht2 : b₀ / (1 - x ^ 2) ^ 2 ≤ b₀ / (1 - (x + δ) ^ 2) ^ 2 :=
        div_le_div_of_nonneg_left hb₀ (sq_pos_of_pos hdY_pos)
          (pow_le_pow_left₀ hdY_pos.le hdx_ge 2)
      have ht3 : (h x) ^ 2 ≤ (x + δ) ^ 2 / (1 - (x + δ) ^ 2) ^ 2 := by
        calc (h x) ^ 2 ≤ (Y x) ^ 2 := pow_le_pow_left₀ hhx_nn hhx_le 2
          _ = (x + δ) ^ 2 / (1 - (x + δ) ^ 2) ^ 2 := by dsimp only [Y]; rw [div_pow]
      have hxd_lt1 : x + δ ≤ 1 := by linarith [hxT.2, hδ.2]
      have hnum : a₀ * (x + δ) + b₀ + (x + δ) ^ 2 ≤ 1 + (x + δ) ^ 2 := by nlinarith
      calc a₀ / (1 - x ^ 2) * h x + b₀ / (1 - x ^ 2) ^ 2 + (h x) ^ 2
          ≤ a₀ * (x + δ) / (1 - (x + δ) ^ 2) ^ 2 + b₀ / (1 - (x + δ) ^ 2) ^ 2 +
              (x + δ) ^ 2 / (1 - (x + δ) ^ 2) ^ 2 := add_le_add (add_le_add ht1 ht2) ht3
        _ = (a₀ * (x + δ) + b₀ + (x + δ) ^ 2) / (1 - (x + δ) ^ 2) ^ 2 := by ring
        _ ≤ (1 + (x + δ) ^ 2) / (1 - (x + δ) ^ 2) ^ 2 :=
            div_le_div_of_nonneg_right hnum (sq_nonneg _)
    have hsub0 := hh_sub le_rfl htStar_pos.le htStar_mem.1.2
    linarith
  have hne : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hcont_at : ContinuousAt (fun δ : ℝ ↦ (t + δ) / (1 - (t + δ) ^ 2)) 0 := by
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    simpa using h1t2.ne'
  have htend : Tendsto (fun δ : ℝ ↦ (t + δ) / (1 - (t + δ) ^ 2))
      (𝓝[>] 0) (𝓝 (t / (1 - t ^ 2))) := by
    simpa using hcont_at.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT h1T] with δ hδ
  exact h_forall_delta δ hδ

/-! ### 2. Radial Calculus and Non-Vanishing (Theorem 3.8) -/

private def toEuclidCLM' (n : ℕ) : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  { toFun := fun x ↦ (WithLp.toLp 2 x : EuclideanSpace ℂ (Fin n))
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl
    cont := (PiLp.lipschitzWith_toLp 2 (fun _ : Fin n ↦ ℂ)).continuous }

private lemma continuousOn_sum' {ι α E : Type*} [TopologicalSpace α] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] (s : Finset ι) {f : ι → α → E} {t : Set α}
    (hf : ∀ i ∈ s, ContinuousOn (f i) t) : ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self _ _)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma radial_mem_polydisk' {n : ℕ} {ζ : Fin n → ℂ} (hζ : ‖ζ‖ = 1) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : (t : ℂ) • ζ ∈ polydisk n := by
  rw [polydisk_def, mem_ball_zero_iff, norm_smul, Complex.norm_real, Real.norm_eq_abs, hζ, mul_one]
  exact abs_lt.mpr ht

private lemma norm_radial_eq' {n : ℕ} {ζ : Fin n → ℂ} (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t : ℂ) • ζ‖ = t := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht, hζ, mul_one]

private lemma hasDerivAt_comp_radial' {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {g : (Fin n → ℂ) → E} (hg : DifferentiableOn ℂ g (polydisk n)) {ζ : Fin n → ℂ}
    (hζ : ‖ζ‖ = 1) {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun s : ℝ ↦ g ((s : ℂ) • ζ)) (fderiv ℂ g ((t : ℂ) • ζ) ζ) t := by
  have hg_at : DifferentiableAt ℂ g ((t : ℂ) • ζ) :=
    hg.differentiableAt ((isOpen_polydisk n).mem_nhds (radial_mem_polydisk' hζ ht))
  have hsc : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id t)
  have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) • ζ) ζ t := by
    simpa using hsc.smul_const ζ
  simpa only [Function.comp_def, ContinuousLinearMap.coe_restrictScalars'] using
    (hg_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hline

/-- **Small-norm non-vanishing and strengthened logarithmic gradient bound** (Theorem 3.8):
for `2 ≤ n`, any completely integrable canonical Schwarzian PDE system `S` on `polydisk n` with
`‖P‖ ≤ α` and `n √n α ≤ 1 / 6.1`, and its normalized solution `u` satisfying `u(0) = 1` and
`∇u(0) = 0`, we have `u(z) ≠ 0` and
`√n * |∇u(z) / u(z)| ≤ ‖z‖ / (1 - ‖z‖^2)` at every `z ∈ polydisk n`. -/
theorem theorem38_pde_solution_ne_zero_and_sqrt_log_grad_le {n : ℕ} (hn : 2 ≤ n)
    {S : SchwarzianPDE n} {α : ℝ} (hS : polydiskPDEBounded S α)
    (hsmall : (n : ℝ) * Real.sqrt n * α ≤ 1 / 6.1)
    {u : (Fin n → ℂ) → ℂ} (hu : S.IsSolution (polydisk n) u)
    (hu0 : u 0 = 1) (hgrad0 : cGrad u 0 = 0)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    u z ≠ 0 ∧ Real.sqrt n * euclidNorm ((u z)⁻¹ • cGrad u z) ≤ ‖z‖ / (1 - ‖z‖ ^ 2) := by
  by_cases hz0 : z = 0
  · subst hz0
    simp [hu0, hgrad0]
  · obtain ⟨a₀, b₀, ha₀_nn, hb₀_nn, hab, hmat_bd, hvec_bd⟩ :=
      pde_slice_bounds_small hn hS hsmall
    have hS' := hS
    rw [polydiskPDEBounded_def] at hS'
    have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hr_lt : ‖z‖ < 1 := by simpa [polydisk_def, mem_ball_zero_iff] using hz
    let r : ℝ := ‖z‖
    let ζ : Fin n → ℂ := ((r⁻¹ : ℝ) : ℂ) • z
    have hζ_norm : ‖ζ‖ = 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr_pos),
        inv_mul_cancel₀ hr_pos.ne']
    have hrz_eq : (r : ℂ) • ζ = z := by
      dsimp only [ζ]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne', Complex.ofReal_one,
        one_smul]
    have hdu_diff : ∀ j : Fin n, DifferentiableOn ℂ (cPartial j u) (polydisk n) :=
      fun j ↦ differentiableOn_cPartial (isOpen_polydisk n) hu.1 j
    let v : ℝ → ℂ := fun t ↦ u ((t : ℂ) • ζ)
    let v' : ℝ → ℂ := fun t ↦ ∑ i, ζ i * cPartial i u ((t : ℂ) • ζ)
    have hv_deriv_ioo : ∀ t ∈ Ioo (-1 : ℝ) 1, HasDerivAt v (v' t) t := by
      intro t ht
      refine (hasDerivAt_comp_radial' hu.1 hζ_norm ht).congr_deriv ?_
      rw [fderiv_apply_eq_sum_cPartial]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [smul_eq_mul]
    have hv_cont_ioo : ContinuousOn v (Ioo (-1 : ℝ) 1) :=
      hu.1.continuousOn.comp
        ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const).continuousOn
        fun t ht ↦ radial_mem_polydisk' hζ_norm ht
    let φ : ℝ → Fin n → ℂ := fun t ↦ (v t)⁻¹ • cGrad u ((t : ℂ) • ζ)
    let h : ℝ → ℝ := fun t ↦ Real.sqrt n * euclidNorm (φ t)
    have h_bound_on_zero_free : ∀ {T : ℝ}, 0 ≤ T → T < 1 → (∀ t ∈ Icc 0 T, v t ≠ 0) →
        ∀ t ∈ Icc 0 T, h t ≤ t / (1 - t ^ 2) := by
      intro T hT0 hT1 hv_ne
      have hsub_ioo : Icc 0 T ⊆ Ioo (-1 : ℝ) 1 :=
        fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans_lt hT1⟩
      have hgrad_cont : ContinuousOn (fun t : ℝ ↦ cGrad u ((t : ℂ) • ζ)) (Icc 0 T) := by
        refine continuousOn_pi.mpr fun j ↦ ?_
        have hcomp := (hdu_diff j).continuousOn.comp
          ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const).continuousOn
          fun t ht ↦ radial_mem_polydisk' hζ_norm (hsub_ioo ht)
        exact hcomp.congr fun t _ ↦ cGrad_apply u ((t : ℂ) • ζ) j
      have hφ_cont : ContinuousOn φ (Icc 0 T) :=
        ((hv_cont_ioo.mono hsub_ioo).inv₀ hv_ne).smul hgrad_cont
      have hh_cont : ContinuousOn h (Icc 0 T) := by
        have heq : h = fun t ↦ Real.sqrt n * ‖toEuclidCLM' n (φ t)‖ := by
          ext t; exact congrArg (Real.sqrt n * ·) (euclidNorm_eq_norm_toLp (φ t))
        rw [heq]
        exact continuousOn_const.mul (((toEuclidCLM' n).continuous.comp_continuousOn hφ_cont).norm)
      have hh_nn : ∀ t ∈ Icc 0 T, 0 ≤ h t :=
        fun t _ ↦ mul_nonneg (Real.sqrt_nonneg _) (euclidNorm_nonneg _)
      have hh0 : h 0 ≤ 0 := by simp [h, φ, hgrad0]
      have hh_sub : ∀ ⦃t₁ t₂ : ℝ⦄, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ T →
          h t₂ - h t₁ ≤
            ∫ τ in t₁..t₂, (a₀ / (1 - τ ^ 2) * h τ + b₀ / (1 - τ ^ 2) ^ 2 + (h τ) ^ 2) := by
        intro t₁ t₂ ht₁ h12 ht₂
        have hsub12 : Icc t₁ t₂ ⊆ Icc 0 T := Icc_subset_Icc ht₁ ht₂
        let φ' : ℝ → Fin n → ℂ := fun τ ↦
          (pdeSliceMat S ζ ((τ : ℂ) • ζ))ᵀ *ᵥ φ τ +
            pdeSliceVec S ζ ((τ : ℂ) • ζ) -
            (∑ i, ζ i * φ τ i) • φ τ
        let w : ℝ → EuclideanSpace ℂ (Fin n) := fun τ ↦ toEuclidCLM' n (φ τ)
        let w' : ℝ → EuclideanSpace ℂ (Fin n) := fun τ ↦ toEuclidCLM' n (φ' τ)
        have hw_deriv : ∀ τ ∈ uIcc t₁ t₂, HasDerivAt w (w' τ) τ := by
          intro τ hτ
          rw [uIcc_of_le h12] at hτ
          have hτT : τ ∈ Icc 0 T := hsub12 hτ
          have hτ_ioo : τ ∈ Ioo (-1 : ℝ) 1 := hsub_ioo hτT
          have hτ_poly : (τ : ℂ) • ζ ∈ polydisk n := radial_mem_polydisk' hζ_norm hτ_ioo
          have hvτ_ne : v τ ≠ 0 := hv_ne τ hτT
          have hv_inv_d : HasDerivAt (fun s ↦ (v s)⁻¹) (-(v' τ / v τ ^ 2)) τ :=
            ((hv_deriv_ioo τ hτ_ioo).inv hvτ_ne).congr_deriv (by ring)
          have hφ_d : HasDerivAt φ (φ' τ) τ := by
            rw [hasDerivAt_pi]
            intro j
            have hgj := hasDerivAt_comp_radial' (hdu_diff j) hζ_norm hτ_ioo
            have hgj' : HasDerivAt (fun s : ℝ ↦ cPartial j u ((s : ℂ) • ζ))
                (((pdeSliceMat S ζ ((τ : ℂ) • ζ))ᵀ *ᵥ cGrad u ((τ : ℂ) • ζ)) j +
                  v τ * pdeSliceVec S ζ ((τ : ℂ) • ζ) j) τ := by
              refine hgj.congr_deriv ?_
              rw [fderiv_apply_eq_sum_cPartial (cPartial j u) ((τ : ℂ) • ζ) ζ]
              have hsum_pde : ∑ i, ζ i • cPartial i (cPartial j u) ((τ : ℂ) • ζ) =
                  ∑ i, ζ i * (∑ k, S.P k i j ((τ : ℂ) • ζ) * cPartial k u ((τ : ℂ) • ζ) +
                    S.P0 i j ((τ : ℂ) • ζ) * v τ) := by
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [smul_eq_mul, ← cPartial2_def, hu.2 ((τ : ℂ) • ζ) hτ_poly i j]
              rw [hsum_pde]
              simp only [mul_add, Finset.sum_add_distrib]
              congr 1
              · simp_rw [Finset.mul_sum]
                rw [Finset.sum_comm, Matrix.mulVec, dotProduct]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Matrix.transpose_apply, pdeSliceMat_apply, Finset.sum_mul, cGrad_apply]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
              · simp only [pdeSliceVec_apply]
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun i _ ↦ by ring
            have hmul := hv_inv_d.mul hgj'
            refine (hmul.congr_of_eventuallyEq
              (Eventually.of_forall fun s ↦ by simp [φ, smul_eq_mul])).congr_deriv ?_
            have hv'_div : v' τ / v τ = ∑ i, ζ i * φ τ i := by
              dsimp only [v', φ]
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              simp only [Pi.smul_apply, cGrad_apply, smul_eq_mul]
              field_simp [hvτ_ne]
            have hmat_smul : (v τ)⁻¹ *
                (((pdeSliceMat S ζ ((τ : ℂ) • ζ))ᵀ *ᵥ cGrad u ((τ : ℂ) • ζ)) j) =
                ((pdeSliceMat S ζ ((τ : ℂ) • ζ))ᵀ *ᵥ φ τ) j := by
              simp only [φ, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
            have hφ_j : v τ * φ τ j = cPartial j u ((τ : ℂ) • ζ) := by
              simp [φ, smul_eq_mul, mul_inv_cancel_left₀ hvτ_ne]
            dsimp only [φ']
            simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            rw [← hmat_smul, ← hv'_div]
            field_simp [hvτ_ne]
            linear_combination v' τ * hφ_j
          exact (toEuclidCLM' n).hasFDerivAt.comp_hasDerivAt τ hφ_d
        have hφ_cont12 : ContinuousOn φ (Icc t₁ t₂) := hφ_cont.mono hsub12
        have hw'_cont : ContinuousOn w' (Icc t₁ t₂) := by
          refine (toEuclidCLM' n).continuous.continuousOn.comp ?_ (mapsTo_univ _ _)
          rw [continuousOn_pi]
          intro j
          have hmat_j : ContinuousOn
              (fun τ : ℝ ↦ ((pdeSliceMat S ζ ((τ : ℂ) • ζ))ᵀ *ᵥ φ τ) j) (Icc t₁ t₂) := by
            simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, pdeSliceMat_apply]
            refine continuousOn_sum' Finset.univ fun k _ ↦ ?_
            have hrow : ContinuousOn (fun τ : ℝ ↦ ∑ i, ζ i * S.P k i j ((τ : ℂ) • ζ))
                (Icc t₁ t₂) :=
              continuousOn_sum' Finset.univ fun i _ ↦ continuousOn_const.mul
                ((hS'.1.2.1.1 k i j).continuousOn.comp
                  ((Complex.continuous_ofReal.comp continuous_id).smul
                    continuous_const).continuousOn
                  fun τ hτ ↦ radial_mem_polydisk' hζ_norm (hsub_ioo (hsub12 hτ)))
            exact hrow.mul ((continuous_apply k).continuousOn.comp hφ_cont12 (mapsTo_univ _ _))
          have hvec_j : ContinuousOn (fun τ : ℝ ↦ pdeSliceVec S ζ ((τ : ℂ) • ζ) j)
              (Icc t₁ t₂) := by
            simp only [pdeSliceVec_apply]
            refine continuousOn_sum' Finset.univ fun i _ ↦ continuousOn_const.mul ?_
            exact (hS'.1.2.1.2 i j).continuousOn.comp
              ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const).continuousOn
              fun τ hτ ↦ radial_mem_polydisk' hζ_norm (hsub_ioo (hsub12 hτ))
          have hquad_j : ContinuousOn (fun τ : ℝ ↦ (∑ i, ζ i * φ τ i) * φ τ j) (Icc t₁ t₂) := by
            refine (continuousOn_sum' Finset.univ fun i _ ↦ continuousOn_const.mul
              ((continuous_apply i).continuousOn.comp hφ_cont12 (mapsTo_univ _ _))).mul
              ((continuous_apply j).continuousOn.comp hφ_cont12 (mapsTo_univ _ _))
          exact (hmat_j.add hvec_j).sub hquad_j
        have hftc : w t₂ - w t₁ = ∫ τ in t₁..t₂, w' τ :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt hw_deriv
            ((hw'_cont.mono (by rw [uIcc_of_le h12])).intervalIntegrable)).symm
        have hnorm_sub : ‖w t₂‖ - ‖w t₁‖ ≤ ∫ τ in t₁..t₂, ‖w' τ‖ :=
          (norm_sub_norm_le (w t₂) (w t₁)).trans
            (hftc ▸ intervalIntegral.norm_integral_le_integral_norm h12)
        have h1_sub_pos : ∀ τ ∈ Icc t₁ t₂, 0 < 1 - τ ^ 2 := fun τ hτ ↦ by
          have hτT := hsub12 hτ
          have hτ1 : τ < 1 := hτT.2.trans_lt hT1
          nlinarith [hτT.1, hτ1]
        have hrhs_cont : ContinuousOn
            (fun τ ↦ a₀ / (1 - τ ^ 2) * h τ + b₀ / (1 - τ ^ 2) ^ 2 + (h τ) ^ 2) (Icc t₁ t₂) :=
          ((((continuousOn_const.div (continuousOn_const.sub (continuousOn_id.pow 2))
            fun τ hτ ↦ (h1_sub_pos τ hτ).ne').mul (hh_cont.mono hsub12)).add
              (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2)
                fun τ hτ ↦ pow_ne_zero 2 (h1_sub_pos τ hτ).ne')).add
              ((hh_cont.mono hsub12).pow 2))
        have hpt_le : ∀ τ ∈ Icc t₁ t₂, Real.sqrt n * ‖w' τ‖ ≤
            a₀ / (1 - τ ^ 2) * h τ + b₀ / (1 - τ ^ 2) ^ 2 + (h τ) ^ 2 := by
          intro τ hτ
          have hτT : τ ∈ Icc 0 T := hsub12 hτ
          have hτ_ioo : τ ∈ Ioo (-1 : ℝ) 1 := hsub_ioo hτT
          have hzτ_poly : (τ : ℂ) • ζ ∈ polydisk n := radial_mem_polydisk' hζ_norm hτ_ioo
          have hzτ_norm : ‖(τ : ℂ) • ζ‖ = τ := norm_radial_eq' hζ_norm hτT.1
          have hden_pos : 0 < 1 - τ ^ 2 := h1_sub_pos τ hτ
          let zτ := (τ : ℂ) • ζ
          have hw'_norm : ‖w' τ‖ ≤ euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ) +
              euclidNorm (pdeSliceVec S ζ zτ) + ‖∑ i, ζ i * φ τ i‖ * euclidNorm (φ τ) := by
            have heq : ‖w' τ‖ = euclidNorm (φ' τ) := by
              dsimp only [w', toEuclidCLM']
              exact (euclidNorm_eq_norm_toLp (φ' τ)).symm
            rw [heq]
            calc euclidNorm (φ' τ)
                = euclidNorm (((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ + pdeSliceVec S ζ zτ) +
                    (-(∑ i, ζ i * φ τ i) • φ τ)) := by
                  congr 1; ext j; simp [φ', zτ, sub_eq_add_neg]
              _ ≤ euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ + pdeSliceVec S ζ zτ) +
                    euclidNorm (-(∑ i, ζ i * φ τ i) • φ τ) := euclidNorm_add_le _ _
              _ ≤ euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ) + euclidNorm (pdeSliceVec S ζ zτ) +
                    ‖∑ i, ζ i * φ τ i‖ * euclidNorm (φ τ) := by
                  rw [euclidNorm_smul, norm_neg]
                  exact add_le_add (euclidNorm_add_le _ _) le_rfl
          have ht1_le : Real.sqrt n * euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ) ≤
              a₀ / (1 - τ ^ 2) * h τ := by
            have hm := hmat_bd zτ hzτ_poly ζ hζ_norm.le (φ τ)
            rw [hzτ_norm] at hm
            have hm' : euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ) ≤
                a₀ / (1 - τ ^ 2) * euclidNorm (φ τ) := by
              rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]; linarith
            calc Real.sqrt n * euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ)
                ≤ Real.sqrt n * (a₀ / (1 - τ ^ 2) * euclidNorm (φ τ)) :=
                  mul_le_mul_of_nonneg_left hm' (Real.sqrt_nonneg _)
              _ = a₀ / (1 - τ ^ 2) * h τ := by dsimp only [h]; ring
          have ht2_le : Real.sqrt n * euclidNorm (pdeSliceVec S ζ zτ) ≤
              b₀ / (1 - τ ^ 2) ^ 2 := by
            have hv_b := hvec_bd zτ hzτ_poly ζ hζ_norm.le
            rw [hzτ_norm] at hv_b
            rw [le_div_iff₀ (sq_pos_of_pos hden_pos)]
            linarith
          have ht3_le : Real.sqrt n * (‖∑ i, ζ i * φ τ i‖ * euclidNorm (φ τ)) ≤ (h τ) ^ 2 := by
            have hdot : ‖∑ i, ζ i * φ τ i‖ ≤ Real.sqrt n * euclidNorm (φ τ) := by
              have h1 := norm_dotProduct_le_euclidNorm ζ (φ τ)
              have h2 : euclidNorm ζ ≤ Real.sqrt n := by
                simpa [hζ_norm] using euclidNorm_le_sqrt_mul_norm ζ
              exact h1.trans (mul_le_mul_of_nonneg_right h2 (euclidNorm_nonneg _))
            calc Real.sqrt n * (‖∑ i, ζ i * φ τ i‖ * euclidNorm (φ τ))
                ≤ Real.sqrt n * ((Real.sqrt n * euclidNorm (φ τ)) * euclidNorm (φ τ)) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hdot (euclidNorm_nonneg _)) (Real.sqrt_nonneg _)
              _ = (h τ) ^ 2 := by dsimp only [h]; ring
          calc Real.sqrt n * ‖w' τ‖
              ≤ Real.sqrt n * (euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ) +
                  euclidNorm (pdeSliceVec S ζ zτ) + ‖∑ i, ζ i * φ τ i‖ * euclidNorm (φ τ)) :=
                mul_le_mul_of_nonneg_left hw'_norm (Real.sqrt_nonneg _)
            _ = Real.sqrt n * euclidNorm ((pdeSliceMat S ζ zτ)ᵀ *ᵥ φ τ) +
                  Real.sqrt n * euclidNorm (pdeSliceVec S ζ zτ) +
                  Real.sqrt n * (‖∑ i, ζ i * φ τ i‖ * euclidNorm (φ τ)) := by ring
            _ ≤ a₀ / (1 - τ ^ 2) * h τ + b₀ / (1 - τ ^ 2) ^ 2 + (h τ) ^ 2 :=
                add_le_add (add_le_add ht1_le ht2_le) ht3_le
        have hh_diff : h t₂ - h t₁ = Real.sqrt n * (‖w t₂‖ - ‖w t₁‖) := by
          have hw1 : ‖w t₁‖ = euclidNorm (φ t₁) := by
            dsimp only [w, toEuclidCLM']; exact (euclidNorm_eq_norm_toLp (φ t₁)).symm
          have hw2 : ‖w t₂‖ = euclidNorm (φ t₂) := by
            dsimp only [w, toEuclidCLM']; exact (euclidNorm_eq_norm_toLp (φ t₂)).symm
          rw [hw1, hw2]; dsimp only [h]; ring
        calc h t₂ - h t₁
            = Real.sqrt n * (‖w t₂‖ - ‖w t₁‖) := hh_diff
          _ ≤ Real.sqrt n * ∫ τ in t₁..t₂, ‖w' τ‖ :=
              mul_le_mul_of_nonneg_left hnorm_sub (Real.sqrt_nonneg _)
          _ = ∫ τ in t₁..t₂, Real.sqrt n * ‖w' τ‖ := (intervalIntegral.integral_const_mul _ _).symm
          _ ≤ ∫ τ in t₁..t₂, (a₀ / (1 - τ ^ 2) * h τ + b₀ / (1 - τ ^ 2) ^ 2 + (h τ) ^ 2) :=
              intervalIntegral.integral_mono_on h12
                ((hw'_cont.norm.const_mul (Real.sqrt n)).mono
                  (by rw [uIcc_of_le h12])).intervalIntegrable
                ((hrhs_cont.mono (by rw [uIcc_of_le h12])).intervalIntegrable) hpt_le
      exact fun t ht ↦ riccati_barrier_comparison_integral hT0 hT1 ha₀_nn hb₀_nn hab hh_cont
        hh_nn hh0 hh_sub ht
    have hv_zero_free : ∀ t ∈ Ico (0 : ℝ) 1, v t ≠ 0 := by
      by_contra! hbad
      obtain ⟨T_bad, hT_bad, hvT_bad⟩ := hbad
      have hsub_bad : Icc 0 T_bad ⊆ Ioo (-1 : ℝ) 1 :=
        fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans_lt hT_bad.2⟩
      let Z : Set ℝ := Icc 0 T_bad ∩ {t : ℝ | v t = 0}
      have hZ_ne : Z.Nonempty := ⟨T_bad, ⟨hT_bad.1, le_rfl⟩, hvT_bad⟩
      have hZ_closed : IsClosed Z :=
        (hv_cont_ioo.mono hsub_bad).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
      have hZ_bdd : BddBelow Z := ⟨0, fun t ht ↦ ht.1.1⟩
      let t₀ := sInf Z
      have ht₀_mem : t₀ ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bdd
      have hv0 : v 0 = 1 := by simp [v, hu0]
      have ht₀_pos : 0 < t₀ := by
        rcases lt_or_eq_of_le ht₀_mem.1.1 with hpos | h0
        · exact hpos
        · have : v 0 = 0 := h0 ▸ ht₀_mem.2
          exact absurd (hv0.symm.trans this) one_ne_zero
      have ht₀_lt1 : t₀ < 1 := ht₀_mem.1.2.trans_lt hT_bad.2
      have hv_ne_lt : ∀ t ∈ Ico 0 t₀, v t ≠ 0 := fun t ht hvt ↦
        (not_le_of_gt ht.2) (csInf_le hZ_bdd ⟨⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩, hvt⟩)
      let M : ℝ := t₀ / (1 - t₀ ^ 2)
      have h1t₀ : 0 < 1 - t₀ ^ 2 := by nlinarith [ht₀_pos, ht₀_lt1]
      have hM_nn : 0 ≤ M := div_nonneg ht₀_pos.le h1t₀.le
      have hlower_ioo : ∀ T ∈ Ioo 0 t₀, Real.exp (-2 * M * t₀) ≤ Complex.normSq (v T) := by
        intro T hT
        have hv_ne_T : ∀ t ∈ Icc 0 T, v t ≠ 0 :=
          fun t ht ↦ hv_ne_lt t ⟨ht.1, ht.2.trans_lt hT.2⟩
        have hh_le_T := h_bound_on_zero_free hT.1.le (hT.2.trans ht₀_lt1) hv_ne_T
        let L : ℝ → ℝ := fun t ↦ Real.log (Complex.normSq (v t))
        let L' : ℝ → ℝ := fun t ↦
          (2 * (v t).re * (v' t).re + 2 * (v t).im * (v' t).im) / Complex.normSq (v t)
        have hL_deriv : ∀ t ∈ uIcc 0 T, HasDerivAt L (L' t) t := by
          intro t ht
          rw [uIcc_of_le hT.1.le] at ht
          have ht_ioo : t ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], (ht.2.trans hT.2.le).trans_lt
            ht₀_lt1⟩
          have hvt_ne : v t ≠ 0 := hv_ne_T t ht
          have hnsq_pos : 0 < Complex.normSq (v t) := Complex.normSq_pos.mpr hvt_ne
          have hd_re : HasDerivAt (fun s ↦ (v s).re) (v' t).re t :=
            Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hv_deriv_ioo t ht_ioo)
          have hd_im : HasDerivAt (fun s ↦ (v s).im) (v' t).im t :=
            Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hv_deriv_ioo t ht_ioo)
          have hd_nsq : HasDerivAt (fun s ↦ Complex.normSq (v s))
              (2 * (v t).re * (v' t).re + 2 * (v t).im * (v' t).im) t := by
            have hsq := ((hd_re.pow 2).add (hd_im.pow 2))
            refine (hsq.congr_of_eventuallyEq
              (Eventually.of_forall fun s ↦ by simp [Complex.normSq_apply, sq])).congr_deriv ?_
            ring
          exact hd_nsq.log hnsq_pos.ne'
        have hsubT_ioo : Icc 0 T ⊆ Ioo (-1 : ℝ) 1 :=
          fun t ht ↦ ⟨by linarith [ht.1], (ht.2.trans hT.2.le).trans_lt ht₀_lt1⟩
        have hv'_cont_T : ContinuousOn v' (Icc 0 T) :=
          continuousOn_sum' Finset.univ fun i _ ↦ continuousOn_const.mul
            ((hdu_diff i).continuousOn.comp
              ((Complex.continuous_ofReal.comp continuous_id).smul continuous_const).continuousOn
              fun t ht ↦ radial_mem_polydisk' hζ_norm (hsubT_ioo ht))
        have hL'_cont : ContinuousOn L' (Icc 0 T) := by
          have hv_c : ContinuousOn v (Icc 0 T) := hv_cont_ioo.mono hsubT_ioo
          have hnum : ContinuousOn
              (fun t ↦ 2 * (v t).re * (v' t).re + 2 * (v t).im * (v' t).im) (Icc 0 T) :=
            ((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hv_c)).mul
              (Complex.continuous_re.comp_continuousOn hv'_cont_T)).add
            ((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hv_c)).mul
              (Complex.continuous_im.comp_continuousOn hv'_cont_T))
          exact hnum.div (Complex.continuous_normSq.comp_continuousOn hv_c)
            fun t ht ↦ (Complex.normSq_pos.mpr (hv_ne_T t ht)).ne'
        have hL_ftc : ∫ t in (0 : ℝ)..T, L' t = L T - L 0 :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt hL_deriv
            ((hL'_cont.mono (by rw [uIcc_of_le hT.1.le])).intervalIntegrable)
        have hL0 : L 0 = 0 := by simp [L, hv0]
        have hL'_ge : ∀ t ∈ Icc 0 T, -2 * M ≤ L' t := by
          intro t ht
          have hvt_ne : v t ≠ 0 := hv_ne_T t ht
          have hvt_pos : 0 < ‖v t‖ := norm_pos_iff.mpr hvt_ne
          have hre_eq : (v t).re * (v' t).re + (v t).im * (v' t).im =
              (starRingEnd ℂ (v t) * v' t).re := by simp [mul_re]
          have hv'_eq : v' t = v t * ∑ i, ζ i * φ t i := by
            dsimp only [v', φ]
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Pi.smul_apply, cGrad_apply, smul_eq_mul]
            field_simp [hvt_ne]
          have hdot_le : ‖∑ i, ζ i * φ t i‖ ≤ h t := by
            have h1 := norm_dotProduct_le_euclidNorm ζ (φ t)
            have h2 : euclidNorm ζ ≤ Real.sqrt n := by
              simpa [hζ_norm] using euclidNorm_le_sqrt_mul_norm ζ
            exact h1.trans (mul_le_mul_of_nonneg_right h2 (euclidNorm_nonneg _))
          have habs : |L' t| ≤ 2 * h t := by
            dsimp only [L']
            rw [show 2 * (v t).re * (v' t).re + 2 * (v t).im * (v' t).im =
              2 * ((v t).re * (v' t).re + (v t).im * (v' t).im) by ring,
              hre_eq, abs_div, abs_mul, abs_of_pos zero_lt_two,
              abs_of_pos (Complex.normSq_pos.mpr hvt_ne), Complex.normSq_eq_norm_sq]
            have hre_le : |(starRingEnd ℂ (v t) * v' t).re| ≤ ‖v t‖ ^ 2 * ‖∑ i, ζ i * φ t i‖ := by
              calc |(starRingEnd ℂ (v t) * v' t).re|
                  ≤ ‖starRingEnd ℂ (v t) * v' t‖ := Complex.abs_re_le_norm _
                _ = ‖v t‖ * ‖v' t‖ := by rw [norm_mul, RCLike.norm_conj]
                _ = ‖v t‖ ^ 2 * ‖∑ i, ζ i * φ t i‖ := by rw [hv'_eq, norm_mul]; ring
            calc 2 * |(starRingEnd ℂ (v t) * v' t).re| / ‖v t‖ ^ 2
                ≤ 2 * (‖v t‖ ^ 2 * ‖∑ i, ζ i * φ t i‖) / ‖v t‖ ^ 2 :=
                  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hre_le zero_le_two)
                    (sq_nonneg _)
              _ = 2 * ‖∑ i, ζ i * φ t i‖ := by field_simp [hvt_pos.ne']
              _ ≤ 2 * h t := mul_le_mul_of_nonneg_left hdot_le zero_le_two
          have hht_le_M : h t ≤ M := by
            have h1t : 1 - t₀ ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hT.2]
            calc h t ≤ t / (1 - t ^ 2) := hh_le_T t ht
              _ ≤ t₀ / (1 - t₀ ^ 2) := div_le_div₀ ht₀_pos.le (ht.2.trans hT.2.le) h1t₀ h1t
          linarith [(abs_le.mp habs).1]
        have hint_ge : -2 * M * T ≤ L T := by
          have hc_int : ∫ _t in (0 : ℝ)..T, (-2 * M) = -2 * M * T := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
          have hmono := intervalIntegral.integral_mono_on hT.1.le
            (intervalIntegrable_const (μ := volume))
            ((hL'_cont.mono (by rw [uIcc_of_le hT.1.le])).intervalIntegrable) hL'_ge
          linarith [hc_int, hL_ftc, hL0]
        have hLT_ge : -2 * M * t₀ ≤ L T := by nlinarith [hT.2, hM_nn]
        calc Real.exp (-2 * M * t₀)
            ≤ Real.exp (L T) := Real.exp_le_exp.mpr hLT_ge
          _ = Complex.normSq (v T) := Real.exp_log (Complex.normSq_pos.mpr (hv_ne_T T
              ⟨hT.1.le, le_rfl⟩))
      have hne_ioo : (𝓝[Ioo 0 t₀] t₀).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ioo ht₀_pos.ne]; exact right_mem_Icc.mpr ht₀_pos.le)
      have hcont_nsq : ContinuousWithinAt (fun t ↦ Complex.normSq (v t)) (Ioo 0 t₀) t₀ :=
        ((Complex.continuous_normSq.comp_continuousOn hv_cont_ioo) t₀
          ⟨by linarith, ht₀_lt1⟩).mono fun t ht ↦ ⟨by linarith [ht.1], ht.2.trans ht₀_lt1⟩
      have hlim_ge : Real.exp (-2 * M * t₀) ≤ Complex.normSq (v t₀) :=
        ge_of_tendsto hcont_nsq (eventually_nhdsWithin_of_forall hlower_ioo)
      rw [ht₀_mem.2, map_zero] at hlim_ge
      exact absurd hlim_ge (not_le_of_gt (Real.exp_pos _))
    have huz_ne : u z ≠ 0 := by
      rw [← hrz_eq]
      exact hv_zero_free r ⟨hr_pos.le, hr_lt⟩
    have hgrad_bd : Real.sqrt n * euclidNorm ((u z)⁻¹ • cGrad u z) ≤ ‖z‖ / (1 - ‖z‖ ^ 2) := by
      have hh_r := h_bound_on_zero_free hr_pos.le hr_lt
        (fun t ht ↦ hv_zero_free t ⟨ht.1, ht.2.trans_lt hr_lt⟩) r ⟨hr_pos.le, le_rfl⟩
      simpa only [h, φ, v, hrz_eq, r] using hh_r
    exact ⟨huz_ne, hgrad_bd⟩

/-- **Theorem 3.8**: if `2 ≤ n`, `S` is a completely
integrable canonical Schwarzian PDE system on `polydisk n` with `‖P‖ ≤ α` and
`n √n α ≤ 1 / 6.1`, and `u` solves `S` on `polydisk n` with `u(0) = 1` and `∇u(0) = 0`, then
`u` does not vanish on `polydisk n` and `|∇u(z) / u(z)| ≤ ‖z‖ / (1 - ‖z‖^2)`. -/
theorem theorem38_pde_solution_ne_zero_and_log_grad_le {n : ℕ} (hn : 2 ≤ n)
    {S : SchwarzianPDE n} {α : ℝ} (hS : polydiskPDEBounded S α)
    (hsmall : (n : ℝ) * Real.sqrt n * α ≤ 1 / 6.1)
    {u : (Fin n → ℂ) → ℂ} (hu : S.IsSolution (polydisk n) u)
    (hu0 : u 0 = 1) (hgrad0 : cGrad u 0 = 0)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    u z ≠ 0 ∧ euclidNorm ((u z)⁻¹ • cGrad u z) ≤ ‖z‖ / (1 - ‖z‖ ^ 2) := by
  obtain ⟨hne, hbd⟩ :=
    theorem38_pde_solution_ne_zero_and_sqrt_log_grad_le hn hS hsmall hu hu0 hgrad0 hz
  have h1_le_sqrt : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ n))
  refine ⟨hne, ?_⟩
  calc euclidNorm ((u z)⁻¹ • cGrad u z)
      = 1 * euclidNorm ((u z)⁻¹ • cGrad u z) := (one_mul _).symm
    _ ≤ Real.sqrt n * euclidNorm ((u z)⁻¹ • cGrad u z) :=
        mul_le_mul_of_nonneg_right h1_le_sqrt (euclidNorm_nonneg _)
    _ ≤ ‖z‖ / (1 - ‖z‖ ^ 2) := hbd

/-- Strengthened Theorem 3.8 specialized to the normalized PDE solution `normalizedPDESol f u₀`
associated to `f ∈ polydiskFamily n α` when `2 ≤ n` and `n √n α ≤ 1 / 6.1`. -/
theorem theorem38_normalizedPDESol_ne_zero_and_sqrt_log_grad_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hsmall : (n : ℝ) * Real.sqrt n * α ≤ 1 / 6.1)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : f ∈ polydiskFamily n α)
    {u₀ : (Fin n → ℂ) → ℂ} (hu₀ : DifferentiableOn ℂ u₀ (polydisk n)) (hu₀0 : u₀ 0 = 1)
    (hpow : ∀ w ∈ polydisk n, u₀ w ^ (n + 1) * complexJacobian f w = 1)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    normalizedPDESol f u₀ z ≠ 0 ∧
      Real.sqrt n *
          euclidNorm ((normalizedPDESol f u₀ z)⁻¹ • cGrad (normalizedPDESol f u₀) z) ≤
        ‖z‖ / (1 - ‖z‖ ^ 2) := by
  have hf' := mem_polydiskFamily_iff.mp hf
  have hbd : HasBoundedSchwarzian f α := by
    rw [hasBoundedSchwarzian_def]; exact ⟨hf'.2.2.2.1, hf'.2.2.2.2⟩
  have hS := polydiskPDEBounded_schwarzianSystem_of_hasBoundedSchwarzian hf'.1 hbd
  have hspec := normalizedPDESol_spec hf'.1 hf'.2.1 hf'.2.2.1 hu₀ hu₀0 hpow
  exact theorem38_pde_solution_ne_zero_and_sqrt_log_grad_le hn hS hsmall hspec.1 hspec.2.1
    hspec.2.2.1 hz

/-- **Theorem 3.8 for `normalizedPDESol`**: if `2 ≤ n`, `n √n α ≤ 1 / 6.1`,
`f ∈ polydiskFamily n α`, and `u₀` is the holomorphic `(n + 1)`-st root satisfying `u₀(0) = 1`
and `u₀(w)^(n + 1) * J_f(w) = 1` on `polydisk n`, then `normalizedPDESol f u₀` never vanishes on
`polydisk n` and satisfies `|∇u(z) / u(z)| ≤ ‖z‖ / (1 - ‖z‖^2)`. -/
theorem theorem38_normalizedPDESol_ne_zero_and_log_grad_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hsmall : (n : ℝ) * Real.sqrt n * α ≤ 1 / 6.1)
    {f : (Fin n → ℂ) → (Fin n → ℂ)} (hf : f ∈ polydiskFamily n α)
    {u₀ : (Fin n → ℂ) → ℂ} (hu₀ : DifferentiableOn ℂ u₀ (polydisk n)) (hu₀0 : u₀ 0 = 1)
    (hpow : ∀ w ∈ polydisk n, u₀ w ^ (n + 1) * complexJacobian f w = 1)
    {z : Fin n → ℂ} (hz : z ∈ polydisk n) :
    normalizedPDESol f u₀ z ≠ 0 ∧
      euclidNorm ((normalizedPDESol f u₀ z)⁻¹ • cGrad (normalizedPDESol f u₀) z) ≤
        ‖z‖ / (1 - ‖z‖ ^ 2) := by
  have hf' := mem_polydiskFamily_iff.mp hf
  have hbd : HasBoundedSchwarzian f α := by
    rw [hasBoundedSchwarzian_def]; exact ⟨hf'.2.2.2.1, hf'.2.2.2.2⟩
  have hS := polydiskPDEBounded_schwarzianSystem_of_hasBoundedSchwarzian hf'.1 hbd
  have hspec := normalizedPDESol_spec hf'.1 hf'.2.1 hf'.2.2.1 hu₀ hu₀0 hpow
  exact theorem38_pde_solution_ne_zero_and_log_grad_le hn hS hsmall hspec.1 hspec.2.1
    hspec.2.2.1 hz

end Papers.arxiv_2208_06934

end
