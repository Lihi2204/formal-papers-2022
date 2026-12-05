module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Korzyuk, J. V. Rudzko, "Curvilinear
   parallelogram identity and mean-value property for a semilinear hyperbolic equation of
   second-order", arXiv:2204.09408, https://arxiv.org/abs/2204.09408, DOI:
   https://doi.org/10.32523/2077-9879-2024-15-2-61-74. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_09408.DarbouxLinear
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Nonlinear Second Darboux Problem: Global Existence, `C²` Regularity, and Uniqueness

This module formalizes Section 5.2 (Eqs. (5.6)–(5.7), lines 419–475) of
`char_pal_gen.tex`: global existence, `C²` regularity, and
uniqueness of the classical solution to the nonlinear second Darboux problem
`∂_{x₁} ∂_{x₂} u + λ g(x, u) = f` on the characteristic sector `darbouxCone α β`
(`0 < α < 1 < β`) with `u(x₁, α x₁) = u(x₁, β x₁) = 0`, under `f ∈ C¹(darbouxCone α β)`,
`g ∈ C¹(darbouxCone α β × ℝ)`, and linear growth `|g(x, z)| ≤ L₁ + L₂ |z|`.

## Main declarations

* `IsDarbouxNonlinearSol`: classical `C²(darbouxCone α β)` solution predicate for Eq. (5.6).
* `darbouxNonlinear_intEq_unique`: uniqueness of continuous solutions to the integral equation
  (5.7) on `darbouxCone α β`.
* `darbouxNonlinear_unique`: uniqueness of classical solutions to Eq. (5.6) on `darbouxCone α β`.
* `darbouxNonlinear_exists_c2_solution`: global existence, `C²` regularity bootstrap, integral
  representation (5.7), PDE/boundary satisfaction (5.6), and uniqueness on `darbouxCone α β`.

## Source correspondence

* `char_pal_gen.tex`:
  - Section 5.2 (, , lines 419–475): `IsDarbouxNonlinearSol`,
    `darbouxNonlinear_intEq_unique`, `darbouxNonlinear_unique`,
    `darbouxNonlinear_exists_c2_solution`.

## Formalization Notes

None in Eqs. (5.6)–(5.7) (the typographical omission of `^(i)` in `M_i` at line 429 is recorded
in `DarbouxGeometry.lean` and `README.md#formalization-notes`).
-/

public section

noncomputable section

namespace Papers.arxiv_2204_09408

open Set Filter Topology MeasureTheory intervalIntegral Real

/-! ### Classical solution predicate for Eq. (5.6) -/

section ProblemPredicate

/-- Classical `C²(darbouxCone α β)` solution predicate for the nonlinear second Darboux problem
(Eq. (5.6)): `u` is `C²` on `darbouxCone α β`, solves `∂_{x₁} ∂_{x₂} u + λ g(x, u) = f` on
`openDarbouxCone α β`, and vanishes on both boundary rays `x₂ = α x₁` and `x₂ = β x₁`. -/
def IsDarbouxNonlinearSol (lam α β : ℝ) (f : ℝ × ℝ → ℝ) (g : (ℝ × ℝ) × ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u (darbouxCone α β) ∧
    (∀ x ∈ openDarbouxCone α β, partialX₁X₂ u x + lam * g (x, u x) = f x) ∧
    (∀ x₁ ≥ 0, u (x₁, α * x₁) = 0 ∧ u (x₁, β * x₁) = 0)

@[simp]
theorem isDarbouxNonlinearSol_iff (lam α β : ℝ) (f : ℝ × ℝ → ℝ) (g : (ℝ × ℝ) × ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) :
    IsDarbouxNonlinearSol lam α β f g u ↔
      ContDiffOn ℝ 2 u (darbouxCone α β) ∧
        (∀ x ∈ openDarbouxCone α β, partialX₁X₂ u x + lam * g (x, u x) = f x) ∧
        (∀ x₁ ≥ 0, u (x₁, α * x₁) = 0 ∧ u (x₁, β * x₁) = 0) := by
  rfl

end ProblemPredicate

/-! ### Bielecki weighted estimates for `darbouxOperator` and clamped Lipschitz bounds -/

section WeightedEstimates

private def clampSector (α β R : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  let x₁ := max 0 (min x.1 R)
  (x₁, max (α * x₁) (min x.2 (β * x₁)))

private lemma continuous_clampSector (α β R : ℝ) : Continuous (clampSector α β R) :=
  let hx₁ : Continuous (fun x : ℝ × ℝ ↦ max 0 (min x.1 R)) :=
    continuous_const.max (continuous_fst.min continuous_const)
  hx₁.prodMk ((continuous_const.mul hx₁).max (continuous_snd.min (continuous_const.mul hx₁)))

private lemma clampSector_mem {α β R : ℝ} (hαβ : α ≤ β) (hR : 0 ≤ R) (x : ℝ × ℝ) :
    clampSector α β R x ∈ darbouxCompact α β R := by
  dsimp only [clampSector]
  have h0 : 0 ≤ max 0 (min x.1 R) := le_max_left 0 _
  exact (mem_darbouxCompact_iff α β R _).mpr ⟨h0, max_le hR (min_le_right _ _), le_max_left _ _,
    max_le (mul_le_mul_of_nonneg_right hαβ h0) (min_le_right _ _)⟩

private lemma clampSector_eq_self {α β R : ℝ} {x : ℝ × ℝ} (hx : x ∈ darbouxCompact α β R) :
    clampSector α β R x = x := by
  have hx' := (mem_darbouxCompact_iff α β R x).mp hx
  have hx₁ : max 0 (min x.1 R) = x.1 := by rw [min_eq_left hx'.2.1, max_eq_right hx'.1]
  ext
  · exact hx₁
  · dsimp only [clampSector]; rw [hx₁, min_eq_left hx'.2.2.2, max_eq_right hx'.2.2.1]

private lemma darbouxCompact_nonempty {α β R : ℝ} (hR : 0 ≤ R) :
    (darbouxCompact α β R).Nonempty :=
  ⟨(0, 0), (mem_darbouxCompact_iff α β R _).mpr ⟨le_rfl, hR, by simp, by simp⟩⟩

private lemma darbouxCompact_abs_bound {α β R : ℝ} (hR : 0 ≤ R) {F : ℝ × ℝ → ℝ}
    (hF : ContinuousOn F (darbouxCompact α β R)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ darbouxCompact α β R, |F z| ≤ K := by
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_darbouxCompact α β R).exists_isMaxOn
    (darbouxCompact_nonempty hR) (continuous_norm.comp_continuousOn hF)
  exact ⟨‖F z₀‖, norm_nonneg _, fun z hz ↦ by simpa [Real.norm_eq_abs] using hz₀ hz⟩

private lemma darbouxOperator_eqOn_compact {F₁ F₂ : ℝ × ℝ → ℝ} {α β R : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hF : EqOn F₁ F₂ (darbouxCompact α β R)) :
    EqOn (darbouxOperator F₁ α β) (darbouxOperator F₂ α β) (darbouxCompact α β R) := by
  intro p hp
  simp only [darbouxOperator_apply]
  congr 1; ext i
  have hpc := darbouxCompact_subset_darbouxCone α β R hp
  have hle1 := darbouxP_succ_fst_le hα hβ hpc i
  have hle2 := darbouxP_succ_snd_le hα hβ hpc i
  have hrect := darboux_rect_subset_darbouxCompact hα hβ hp i
  congr 1
  simp only [darbouxRectTerm_apply]
  exact intervalIntegral.integral_congr fun z₁ hz₁ ↦ intervalIntegral.integral_congr fun z₂ hz₂ ↦
    hF (@hrect (z₁, z₂) ⟨uIcc_of_le hle1 ▸ hz₁, uIcc_of_le hle2 ▸ hz₂⟩)

private lemma continuousOn_darbouxOperator_compact {F : ℝ × ℝ → ℝ} {α β R : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β) (hR : 0 ≤ R)
    (hF : ContinuousOn F (darbouxCompact α β R)) :
    ContinuousOn (darbouxOperator F α β) (darbouxCompact α β R) := by
  have hβ : 0 < β := zero_lt_one.trans hβ1
  have hαβ : α ≤ β := (hα1.trans hβ1).le
  let Ftilde : ℝ × ℝ → ℝ := F ∘ clampSector α β R
  have hFt : Continuous Ftilde :=
    hF.comp_continuous (continuous_clampSector α β R) (clampSector_mem hαβ hR)
  have hcongr : EqOn (darbouxOperator Ftilde α β) (darbouxOperator F α β)
      (darbouxCompact α β R) :=
    darbouxOperator_eqOn_compact hα.le hβ fun x hx ↦ congrArg F (clampSector_eq_self hx)
  exact ((continuousOn_darbouxOperator hα hα1 hβ1 hFt.continuousOn).mono
    (darbouxCompact_subset_darbouxCone α β R)).congr hcongr.symm

private lemma darbouxOperator_sub_compact {F₁ F₂ : ℝ × ℝ → ℝ} {α β R : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    (hF₁ : ContinuousOn F₁ (darbouxCompact α β R))
    (hF₂ : ContinuousOn F₂ (darbouxCompact α β R))
    {p : ℝ × ℝ} (hp : p ∈ darbouxCompact α β R) :
    darbouxOperator F₁ α β p - darbouxOperator F₂ α β p =
      darbouxOperator (fun z ↦ F₁ z - F₂ z) α β p := by
  have hβ : 0 < β := zero_lt_one.trans hβ1
  have hαβ : α ≤ β := (hα1.trans hβ1).le
  have hp' := (mem_darbouxCompact_iff α β R p).mp hp
  have hR : 0 ≤ R := hp'.1.trans hp'.2.1
  let cl := clampSector α β R
  let G₁ := F₁ ∘ cl
  let G₂ := F₂ ∘ cl
  have hG₁ : ContinuousOn G₁ (darbouxCone α β) :=
    (hF₁.comp_continuous (continuous_clampSector α β R) (clampSector_mem hαβ hR)).continuousOn
  have hG₂ : ContinuousOn G₂ (darbouxCone α β) :=
    (hF₂.comp_continuous (continuous_clampSector α β R) (clampSector_mem hαβ hR)).continuousOn
  have hs₁ : Summable fun i : ℕ ↦ (-1 : ℝ) ^ i * darbouxRectTerm G₁ α β p i :=
    (darbouxOperator_summable hα hα1 hβ1 hG₁
      (darbouxCompact_subset_darbouxCone α β R hp)).of_norm
  have hs₂ : Summable fun i : ℕ ↦ (-1 : ℝ) ^ i * darbouxRectTerm G₂ α β p i :=
    (darbouxOperator_summable hα hα1 hβ1 hG₂
      (darbouxCompact_subset_darbouxCone α β R hp)).of_norm
  have heq₁ : darbouxOperator F₁ α β p = darbouxOperator G₁ α β p :=
    darbouxOperator_eqOn_compact hα.le hβ (fun z hz ↦ (congrArg F₁ (clampSector_eq_self hz)).symm)
      hp
  have heq₂ : darbouxOperator F₂ α β p = darbouxOperator G₂ α β p :=
    darbouxOperator_eqOn_compact hα.le hβ (fun z hz ↦ (congrArg F₂ (clampSector_eq_self hz)).symm)
      hp
  have heq₃ : darbouxOperator (fun z ↦ F₁ z - F₂ z) α β p =
      darbouxOperator (fun z ↦ G₁ z - G₂ z) α β p :=
    darbouxOperator_eqOn_compact hα.le hβ
      (fun z hz ↦ by dsimp only [G₁, G₂, cl, Function.comp_apply]; rw [clampSector_eq_self hz]) hp
  rw [heq₁, heq₂, heq₃, darbouxOperator_apply, darbouxOperator_apply, darbouxOperator_apply,
    ← Summable.tsum_sub hs₁ hs₂]
  congr 1; ext i
  have hpc := darbouxCompact_subset_darbouxCone α β R hp
  have hint_inner : ∀ z₁ : ℝ,
      IntervalIntegrable (fun z₂ ↦ G₁ (z₁, z₂)) volume (darbouxP α β p (i + 1)).2
        (darbouxP α β p i).2 ∧
      IntervalIntegrable (fun z₂ ↦ G₂ (z₁, z₂)) volume (darbouxP α β p (i + 1)).2
        (darbouxP α β p i).2 := fun z₁ ↦
    ⟨((hF₁.comp_continuous (continuous_clampSector α β R) (clampSector_mem hαβ hR)).comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _,
     ((hF₂.comp_continuous (continuous_clampSector α β R) (clampSector_mem hαβ hR)).comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable _ _⟩
  have hsub_inner : ∀ z₁ : ℝ,
      (∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2, G₁ (z₁, z₂)) -
        (∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2, G₂ (z₁, z₂)) =
        ∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
          (G₁ (z₁, z₂) - G₂ (z₁, z₂)) := fun z₁ ↦
    (intervalIntegral.integral_sub (hint_inner z₁).1 (hint_inner z₁).2).symm
  have hc_outer : ∀ (G : ℝ × ℝ → ℝ), Continuous G →
      IntervalIntegrable (fun z₁ ↦ ∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
        G (z₁, z₂)) volume (darbouxP α β p (i + 1)).1 (darbouxP α β p i).1 := fun G hG ↦ by
    have hcont : Continuous (fun z₁ ↦
        ∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2, G (z₁, z₂)) := by
      rw [← continuousOn_univ, ← contDiffOn_zero (𝕜 := ℝ)]
      exact contDiffOn_moving_integral convex_univ uniqueDiffOn_univ convex_univ
        (contDiffOn_zero.mpr continuousOn_const) (contDiffOn_zero.mpr continuousOn_const)
        (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _) (contDiffOn_zero.mpr hG.continuousOn)
    exact hcont.intervalIntegrable _ _
  have hsub_outer : darbouxRectTerm G₁ α β p i - darbouxRectTerm G₂ α β p i =
      darbouxRectTerm (fun z ↦ G₁ z - G₂ z) α β p i := by
    simp only [darbouxRectTerm_apply]
    rw [← intervalIntegral.integral_sub
      (hc_outer G₁ (hF₁.comp_continuous (continuous_clampSector α β R) (clampSector_mem hαβ hR)))
      (hc_outer G₂ (hF₂.comp_continuous (continuous_clampSector α β R) (clampSector_mem hαβ hR)))]
    exact intervalIntegral.integral_congr fun z₁ _ ↦ hsub_inner z₁
  rw [← mul_sub, hsub_outer]

private lemma sum_range_two_mul_pow_half (ρ : ℝ) (m : ℕ) :
    ∑ i ∈ Finset.range (2 * m), ρ ^ (i / 2) = 2 * ∑ n ∈ Finset.range m, ρ ^ n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      show (2 * m + 1) / 2 = m by omega, show (2 * m) / 2 = m by omega]
    ring

private lemma summable_pow_half {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) :
    Summable (fun i : ℕ ↦ ρ ^ (i / 2)) ∧ (∑' i : ℕ, ρ ^ (i / 2)) ≤ 2 * (1 - ρ)⁻¹ := by
  have hgeom : Summable (fun n : ℕ ↦ ρ ^ n) := summable_geometric_of_lt_one hρ₀ hρ₁
  have hbd : ∀ N : ℕ, ∑ i ∈ Finset.range N, ρ ^ (i / 2) ≤ 2 * (1 - ρ)⁻¹ := fun N ↦ by
    have hsub : Finset.range N ⊆ Finset.range (2 * N) := Finset.range_mono (by omega)
    have hle1 : ∑ i ∈ Finset.range N, ρ ^ (i / 2) ≤
        ∑ i ∈ Finset.range (2 * N), ρ ^ (i / 2) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ pow_nonneg hρ₀ _
    rw [sum_range_two_mul_pow_half] at hle1
    have hle2 : ∑ n ∈ Finset.range N, ρ ^ n ≤ ∑' n : ℕ, ρ ^ n :=
      hgeom.sum_le_tsum _ fun n _ ↦ pow_nonneg hρ₀ _
    rw [tsum_geometric_of_lt_one hρ₀ hρ₁] at hle2
    exact hle1.trans (mul_le_mul_of_nonneg_left hle2 (by norm_num))
  have hs : Summable (fun i : ℕ ↦ ρ ^ (i / 2)) :=
    summable_of_sum_range_le (fun _ ↦ pow_nonneg hρ₀ _) hbd
  exact ⟨hs, hs.tsum_le_of_sum_range_le hbd⟩

private lemma exp_integral_bound_ab {M a b : ℝ} (hM : 0 < M) (hab : a ≤ b) :
    (∫ t in a..b, Real.exp (M * t)) ≤ M⁻¹ * Real.exp (M * b) := by
  have hder : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s ↦ M⁻¹ * Real.exp (M * s)) (Real.exp (M * t)) t := fun t _ ↦
    (((hasDerivAt_id' t).const_mul M).exp.const_mul M⁻¹).congr_deriv
      (by simp only [mul_one]; rw [mul_left_comm, inv_mul_cancel₀ hM.ne', mul_one])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc hab)]
  linarith [mul_nonneg (inv_nonneg.mpr hM.le) (Real.exp_pos (M * a)).le]

private lemma darbouxOperator_weighted_le {F : ℝ × ℝ → ℝ} {α β R C₀ M : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β) (hC₀ : 0 ≤ C₀) (hM : 0 < M)
    (hF_cont : ContinuousOn F (darbouxCompact α β R))
    (hF_bd : ∀ z ∈ darbouxCompact α β R, |F z| ≤ C₀ * Real.exp (M * z.1))
    {p : ℝ × ℝ} (hp : p ∈ darbouxCompact α β R) :
    |darbouxOperator F α β p| ≤
      (2 * (1 - α * β⁻¹)⁻¹ * β * R * M⁻¹) * C₀ * Real.exp (M * p.1) := by
  have hβ : 0 < β := zero_lt_one.trans hβ1
  have hαβ : α ≤ β := (hα1.trans hβ1).le
  have hρ₀ : 0 ≤ α * β⁻¹ := mul_pos hα (inv_pos.mpr hβ) |>.le
  have hρ₁ : α * β⁻¹ < 1 := (div_lt_one hβ).mpr (hα1.trans hβ1)
  have hp' := (mem_darbouxCompact_iff α β R p).mp hp
  have hR : 0 ≤ R := hp'.1.trans hp'.2.1
  have hpc := darbouxCompact_subset_darbouxCone α β R hp
  obtain ⟨hsum_half, htsum_half⟩ := summable_pow_half hρ₀ hρ₁
  let K : ℝ := C₀ * (β * R * M⁻¹) * Real.exp (M * p.1)
  have hK : 0 ≤ K := by positivity
  have hterm : ∀ i : ℕ, ‖(-1 : ℝ) ^ i * darbouxRectTerm F α β p i‖ ≤ K * (α * β⁻¹) ^ (i / 2) := by
    intro i
    have hle1 := darbouxP_succ_fst_le hα.le hβ hpc i
    have hle2 := darbouxP_succ_snd_le hα.le hβ hpc i
    have hrect := darboux_rect_subset_darbouxCompact hα.le hβ hp i
    have hinner : ∀ z₁ ∈ uIoc (darbouxP α β p (i + 1)).1 (darbouxP α β p i).1,
        |∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2, F (z₁, z₂)| ≤
          C₀ * ((α * β⁻¹) ^ (i / 2) * (β * R)) * Real.exp (M * z₁) := by
      intro z₁ hz₁
      have hz₁_Icc : z₁ ∈ Icc (darbouxP α β p (i + 1)).1 (darbouxP α β p i).1 :=
        uIcc_of_le hle1 ▸ uIoc_subset_uIcc hz₁
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun z₂ ↦ F (z₁, z₂))
        (a := (darbouxP α β p (i + 1)).2) (b := (darbouxP α β p i).2)
        (C := C₀ * Real.exp (M * z₁)) fun z₂ hz₂ ↦ by
          rw [Real.norm_eq_abs]
          exact hF_bd (z₁, z₂) (hrect ⟨hz₁_Icc, uIcc_of_le hle2 ▸ uIoc_subset_uIcc hz₂⟩)
      rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle2)] at hb
      have hd_le : (darbouxP α β p i).2 - (darbouxP α β p (i + 1)).2 ≤
          (α * β⁻¹) ^ (i / 2) * (β * R) :=
        (darbouxP_snd_sub_succ_le hα.le hβ hαβ hpc i).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp'.2.1 hβ.le)
            (pow_nonneg hρ₀ _))
      exact hb.trans ((mul_le_mul_of_nonneg_left hd_le (by positivity)).trans_eq (by ring))
    have houter : |darbouxRectTerm F α β p i| ≤
        C₀ * ((α * β⁻¹) ^ (i / 2) * (β * R)) *
          ∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1, Real.exp (M * z₁) := by
      have hint_L : IntervalIntegrable
          (fun z₁ ↦ ∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2, F (z₁, z₂))
          volume (darbouxP α β p (i + 1)).1 (darbouxP α β p i).1 := by
        let Ftilde : ℝ × ℝ → ℝ := F ∘ clampSector α β R
        have hFt : Continuous Ftilde :=
          hF_cont.comp_continuous (continuous_clampSector α β R) (clampSector_mem hαβ hR)
        have hcont_r : Continuous
            (fun z₁ ↦ ∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2,
              Ftilde (z₁, z₂)) := by
          rw [← continuousOn_univ, ← contDiffOn_zero (𝕜 := ℝ)]
          exact contDiffOn_moving_integral convex_univ uniqueDiffOn_univ convex_univ
            (contDiffOn_zero.mpr continuousOn_const) (contDiffOn_zero.mpr continuousOn_const)
            (fun _ _ ↦ mem_univ _) (fun _ _ ↦ mem_univ _)
            (contDiffOn_zero.mpr hFt.continuousOn)
        have heq_r : EqOn
            (fun z₁ ↦ ∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2, Ftilde (z₁, z₂))
            (fun z₁ ↦ ∫ z₂ in (darbouxP α β p (i + 1)).2..(darbouxP α β p i).2, F (z₁, z₂))
            (Icc (darbouxP α β p (i + 1)).1 (darbouxP α β p i).1) := fun z₁ hz₁ ↦
          intervalIntegral.integral_congr fun z₂ hz₂ ↦ by
            have hm := @hrect (z₁, z₂) ⟨hz₁, uIcc_of_le hle2 ▸ hz₂⟩
            dsimp only [Ftilde, Function.comp_apply]
            rw [clampSector_eq_self hm]
        exact ((hcont_r.continuousOn).congr heq_r.symm).intervalIntegrable_of_Icc hle1
      have hint_R : IntervalIntegrable
          (fun z₁ ↦ C₀ * ((α * β⁻¹) ^ (i / 2) * (β * R)) * Real.exp (M * z₁))
          volume (darbouxP α β p (i + 1)).1 (darbouxP α β p i).1 :=
        (Continuous.continuousOn (by fun_prop)).intervalIntegrable_of_Icc hle1
      have hmono := intervalIntegral.integral_mono_on hle1 hint_L.norm hint_R fun z₁ hz₁ ↦ by
        rw [Real.norm_eq_abs]
        rcases eq_or_lt_of_le hz₁.1 with rfl | hgt
        · have hb := intervalIntegral.norm_integral_le_of_norm_le_const
            (f := fun z₂ ↦ F ((darbouxP α β p (i + 1)).1, z₂))
            (a := (darbouxP α β p (i + 1)).2) (b := (darbouxP α β p i).2)
            (C := C₀ * Real.exp (M * (darbouxP α β p (i + 1)).1)) fun z₂ hz₂ ↦ by
              rw [Real.norm_eq_abs]
              exact hF_bd _ (hrect ⟨hz₁, uIcc_of_le hle2 ▸ uIoc_subset_uIcc hz₂⟩)
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle2)] at hb
          have hd_le : (darbouxP α β p i).2 - (darbouxP α β p (i + 1)).2 ≤
              (α * β⁻¹) ^ (i / 2) * (β * R) :=
            (darbouxP_snd_sub_succ_le hα.le hβ hαβ hpc i).trans
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp'.2.1 hβ.le)
                (pow_nonneg hρ₀ _))
          exact hb.trans ((mul_le_mul_of_nonneg_left hd_le (by positivity)).trans_eq (by ring))
        · exact hinner z₁ (uIoc_of_le hle1 ▸ ⟨hgt, hz₁.2⟩)
      rw [intervalIntegral.integral_const_mul] at hmono
      rw [darbouxRectTerm_apply]
      exact (intervalIntegral.norm_integral_le_integral_norm hle1).trans hmono
    have hexp_le : (∫ z₁ in (darbouxP α β p (i + 1)).1..(darbouxP α β p i).1,
          Real.exp (M * z₁)) ≤ M⁻¹ * Real.exp (M * p.1) :=
      (exp_integral_bound_ab hM hle1).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (darbouxP_fst_le_fst hα.le hβ hpc i)
          hM.le)) (inv_nonneg.mpr hM.le))
    simpa [Real.norm_eq_abs, abs_mul, K] using
      (houter.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))).trans_eq (by ring)
  have hsum : Summable (fun i : ℕ ↦ (-1 : ℝ) ^ i * darbouxRectTerm F α β p i) :=
    Summable.of_norm_bounded (hsum_half.mul_left K) hterm
  have hts := (norm_tsum_le_tsum_norm hsum.norm).trans
    (Summable.tsum_le_tsum hterm hsum.norm (hsum_half.mul_left K))
  rw [tsum_mul_left] at hts
  rw [darbouxOperator_apply, ← Real.norm_eq_abs]
  exact hts.trans ((mul_le_mul_of_nonneg_left htsum_half hK).trans_eq (by dsimp only [K]; ring))

private lemma a_priori_growth_bound {lam α β R L₁ L₂ M_f : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β) (hR : 0 ≤ R)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hM_f : 0 ≤ M_f)
    {u F : ℝ × ℝ → ℝ} (hu_cont : ContinuousOn u (darbouxCompact α β R))
    (hF_cont : ContinuousOn F (darbouxCompact α β R))
    (hF_bd : ∀ z ∈ darbouxCompact α β R, |F z| ≤ M_f + |lam| * (L₁ + L₂ * |u z|))
    (hu_eq : ∀ p ∈ darbouxCompact α β R, u p = darbouxOperator F α β p) :
    ∀ p ∈ darbouxCompact α β R,
      |u p| ≤ (M_f + |lam| * L₁) * Real.exp
        (max 1 (2 * ((2 * (1 - α * β⁻¹)⁻¹ * β * R) * (|lam| * L₂ + 1) + 1)) * R) := by
  have hβ : 0 < β := zero_lt_one.trans hβ1
  have hρ₀ : 0 ≤ α * β⁻¹ := mul_nonneg hα.le (inv_nonneg.mpr hβ.le)
  have hρ₁ : α * β⁻¹ < 1 := (div_lt_one hβ).mpr (hα1.trans hβ1)
  have h1ρ : 0 < 1 - α * β⁻¹ := sub_pos.mpr hρ₁
  let S : ℝ := 2 * (1 - α * β⁻¹)⁻¹ * β
  have hS : 0 ≤ S := by positivity
  let M : ℝ := max 1 (2 * ((S * R) * (|lam| * L₂ + 1) + 1))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hSRM : S * R * M⁻¹ ≤ 1 / 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hM]
    have hM2 : 2 * (S * R * (|lam| * L₂ + 1) + 1) ≤ M := le_max_right _ _
    have hSR1 : S * R ≤ S * R * (|lam| * L₂ + 1) :=
      le_mul_of_one_le_right (mul_nonneg hS hR) (by linarith [mul_nonneg (abs_nonneg lam) hL₂])
    linarith
  have hSRMB : (S * R * M⁻¹) * (|lam| * L₂) ≤ 1 / 2 := by
    rw [mul_assoc, mul_comm M⁻¹, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hM]
    have hM2 : 2 * (S * R * (|lam| * L₂ + 1) + 1) ≤ M := le_max_right _ _
    have hle : S * R * (|lam| * L₂) ≤ S * R * (|lam| * L₂ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hS hR)
    linarith
  let w : ℝ × ℝ → ℝ := fun p ↦ |u p| * Real.exp (-M * p.1)
  have hw_cont : ContinuousOn w (darbouxCompact α β R) :=
    hu_cont.abs.mul (Continuous.continuousOn (by fun_prop))
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := (isCompact_darbouxCompact α β R).exists_isMaxOn
    (darbouxCompact_nonempty hR) hw_cont
  let W : ℝ := w p₀
  have hW_nn : 0 ≤ W := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hu_pt : ∀ z ∈ darbouxCompact α β R, |u z| ≤ W * Real.exp (M * z.1) := fun z hz ↦ by
    have hm := mul_le_mul_of_nonneg_right (hp₀_max hz) (Real.exp_pos (M * z.1)).le
    dsimp only [w] at hm
    rw [mul_assoc, ← Real.exp_add] at hm
    simpa [W, w, neg_mul] using hm
  let A₀ : ℝ := M_f + |lam| * L₁
  let C₀ : ℝ := A₀ + |lam| * L₂ * W
  have hA₀ : 0 ≤ A₀ := by positivity
  have hC₀ : 0 ≤ C₀ := by positivity
  have hF_weighted : ∀ z ∈ darbouxCompact α β R, |F z| ≤ C₀ * Real.exp (M * z.1) := by
    intro z hz
    have hz' := (mem_darbouxCompact_iff α β R z).mp hz
    have h1_exp : (1 : ℝ) ≤ Real.exp (M * z.1) := Real.one_le_exp (mul_nonneg hM.le hz'.1)
    have hle := hF_bd z hz
    have hle2 : M_f + |lam| * (L₁ + L₂ * |u z|) ≤ A₀ + |lam| * L₂ * (W * Real.exp (M * z.1)) := by
      have hmul := mul_le_mul_of_nonneg_left (hu_pt z hz) (mul_nonneg (abs_nonneg lam) hL₂)
      linarith
    calc |F z| ≤ A₀ * 1 + |lam| * L₂ * W * Real.exp (M * z.1) := by linarith
      _ ≤ A₀ * Real.exp (M * z.1) + |lam| * L₂ * W * Real.exp (M * z.1) :=
          add_le_add (mul_le_mul_of_nonneg_left h1_exp hA₀) le_rfl
      _ = C₀ * Real.exp (M * z.1) := by dsimp only [C₀]; ring
  have h_op := darbouxOperator_weighted_le hα hα1 hβ1 hC₀ hM hF_cont hF_weighted hp₀_mem
  rw [← hu_eq p₀ hp₀_mem] at h_op
  have hW_half : W ≤ (1 / 2) * A₀ + (1 / 2) * W := by
    have hm := mul_le_mul_of_nonneg_right h_op (Real.exp_pos (-M * p₀.1)).le
    rw [mul_assoc ((2 * (1 - α * β⁻¹)⁻¹ * β * R * M⁻¹) * C₀), ← Real.exp_add] at hm
    have heq1 : Real.exp (M * p₀.1 + -M * p₀.1) = 1 := by simp [neg_mul]
    rw [heq1, mul_one] at hm
    change W ≤ S * R * M⁻¹ * C₀ at hm
    have hsplit : (S * R * M⁻¹) * C₀ = (S * R * M⁻¹) * A₀ + (S * R * M⁻¹ * (|lam| * L₂)) * W := by
      dsimp only [C₀]; ring
    rw [hsplit] at hm
    exact hm.trans (add_le_add (mul_le_mul_of_nonneg_right hSRM hA₀)
      (mul_le_mul_of_nonneg_right hSRMB hW_nn))
  have hW_le : W ≤ A₀ := by linarith
  intro p hp
  have hp' := (mem_darbouxCompact_iff α β R p).mp hp
  exact (hu_pt p hp).trans (mul_le_mul hW_le
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp'.2.1 hM.le))
    (Real.exp_pos _).le hA₀)

private lemma darbouxCone_uniqueDiffOn {α β : ℝ} (hαβ : α < β) :
    UniqueDiffOn ℝ (darbouxCone α β ×ˢ (univ : Set ℝ)) := by
  have hne : (interior (darbouxCone α β)).Nonempty :=
    ⟨(1, (α + β) / 2), interior_maximal (openDarbouxCone_subset_darbouxCone α β)
      (isOpen_openDarbouxCone α β)
      ((mem_openDarbouxCone_iff α β _).mpr ⟨zero_lt_one, by linarith, by linarith⟩)⟩
  exact (uniqueDiffOn_convex (convex_darbouxCone α β) hne).prod uniqueDiffOn_univ

private lemma g_lipschitz_on_band {α β R B : ℝ} (hαβ : α < β) (hR : 0 ≤ R) (hB : 0 ≤ B)
    {g : (ℝ × ℝ) × ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (darbouxCone α β ×ˢ univ)) :
    ∃ M_g : ℝ, 0 ≤ M_g ∧ ∀ x ∈ darbouxCompact α β R, ∀ w₁ ∈ Icc (-B) B, ∀ w₂ ∈ Icc (-B) B,
      |g (x, w₁) - g (x, w₂)| ≤ M_g * |w₁ - w₂| := by
  let S : Set ((ℝ × ℝ) × ℝ) := darbouxCone α β ×ˢ univ
  let K : Set ((ℝ × ℝ) × ℝ) := darbouxCompact α β R ×ˢ Icc (-B) B
  let gz : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ fderivWithin ℝ g S p ((0, 0), 1)
  have hgz_cont : ContinuousOn gz S :=
    (hg.continuousOn_fderivWithin (darbouxCone_uniqueDiffOn hαβ) le_rfl).clm_apply
      continuousOn_const
  have hK_comp : IsCompact K := (isCompact_darbouxCompact α β R).prod isCompact_Icc
  have hK_sub : K ⊆ S := Set.prod_mono (darbouxCompact_subset_darbouxCone α β R) (subset_univ _)
  have hK_ne : K.Nonempty :=
    ⟨((0, 0), 0), ⟨(mem_darbouxCompact_iff α β R _).mpr ⟨le_rfl, hR, by simp, by simp⟩,
      ⟨by dsimp; linarith, by dsimp; linarith⟩⟩⟩
  obtain ⟨p₀, _, hp₀⟩ := hK_comp.exists_isMaxOn hK_ne (continuous_norm.comp_continuousOn
    (hgz_cont.mono hK_sub))
  refine ⟨‖gz p₀‖, norm_nonneg _, fun x hx w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  have hsub : uIcc w₂ w₁ ⊆ Icc (-B) B := (convex_Icc (-B) B).ordConnected.uIcc_subset hw₂ hw₁
  have hx_cone : x ∈ darbouxCone α β := darbouxCompact_subset_darbouxCone α β R hx
  have hderiv : ∀ s ∈ uIcc w₂ w₁,
      HasDerivWithinAt (fun t ↦ g (x, t)) (gz (x, s)) (uIcc w₂ w₁) s := fun s _ ↦
    ((hg.differentiableOn one_ne_zero (x, s)
        ⟨hx_cone, mem_univ _⟩).hasFDerivWithinAt.comp_hasDerivWithinAt
      s ((hasDerivWithinAt_const s (uIcc w₂ w₁) x).prodMk (hasDerivWithinAt_id s (uIcc w₂ w₁)))
      fun _ _ ↦ ⟨hx_cone, mem_univ _⟩)
  have hbd : ∀ s ∈ uIcc w₂ w₁, ‖gz (x, s)‖ ≤ ‖gz p₀‖ := fun s hs ↦
    hp₀ ⟨hx, hsub hs⟩
  simpa [Real.norm_eq_abs] using
    (convex_uIcc w₂ w₁).norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd
      left_mem_uIcc right_mem_uIcc

private lemma abs_clamp_le (B z : ℝ) (hB : 0 ≤ B) : |max (-B) (min z B)| ≤ |z| := by
  rcases le_total 0 z with hz | hz
  · rw [abs_of_nonneg hz]
    rcases le_total z B with hzB | hzB
    · rw [min_eq_left hzB, max_eq_right (by linarith), abs_of_nonneg hz]
    · rw [min_eq_right hzB, max_eq_right (by linarith), abs_of_nonneg hB]; exact hzB
  · rw [abs_of_nonpos hz]
    have hmin : min z B = z := min_eq_left (hz.trans hB)
    rw [hmin]
    rcases le_total (-B) z with hBz | hBz
    · rw [max_eq_right hBz, abs_of_nonpos hz]
    · rw [max_eq_left hBz, abs_neg, abs_of_nonneg hB]; linarith

private lemma clamp_mem_Icc (B z : ℝ) (hB : 0 ≤ B) : max (-B) (min z B) ∈ Icc (-B) B :=
  ⟨le_max_left _ _, max_le (neg_le_self hB) (min_le_right _ _)⟩

private lemma abs_clamp_sub_le (B z₁ z₂ : ℝ) (_hB : 0 ≤ B) :
    |max (-B) (min z₁ B) - max (-B) (min z₂ B)| ≤ |z₁ - z₂| := by
  have hmin : ∀ a b : ℝ, |min a B - min b B| ≤ |a - b| := fun a b ↦ by
    rcases le_total a B with ha | ha <;> rcases le_total b B with hb | hb
    · rw [min_eq_left ha, min_eq_left hb]
    · rw [min_eq_left ha, min_eq_right hb, abs_of_nonpos (sub_nonpos.mpr ha),
        abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]; linarith
    · rw [min_eq_right ha, min_eq_left hb, abs_of_nonneg (sub_nonneg.mpr hb),
        abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]; linarith
    · rw [min_eq_right ha, min_eq_right hb, sub_self, abs_zero]; exact abs_nonneg _
  have hmax : ∀ a b : ℝ, |max (-B) a - max (-B) b| ≤ |a - b| := fun a b ↦ by
    rcases le_total (-B) a with ha | ha <;> rcases le_total (-B) b with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]
    · rw [max_eq_right ha, max_eq_left hb, abs_of_nonneg (sub_nonneg.mpr ha),
        abs_of_nonneg (sub_nonneg.mpr (hb.trans ha))]; linarith
    · rw [max_eq_left ha, max_eq_right hb, abs_of_nonpos (sub_nonpos.mpr hb),
        abs_of_nonpos (sub_nonpos.mpr (ha.trans hb))]; linarith
    · rw [max_eq_left ha, max_eq_left hb, sub_self, abs_zero]; exact abs_nonneg _
  exact (hmax _ _).trans (hmin z₁ z₂)

end WeightedEstimates

/-! ### Uniqueness and local/global existence for Eqs. (5.6)–(5.7) -/

section ExistenceAndUniqueness

private lemma darbouxNonlinear_compact_unique {lam α β R : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β) (hR : 0 ≤ R)
    {f : ℝ × ℝ → ℝ} {g : (ℝ × ℝ) × ℝ → ℝ}
    (hf : ContinuousOn f (darbouxCompact α β R))
    (hg : ContDiffOn ℝ 1 g (darbouxCone α β ×ˢ univ))
    {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁ : ContinuousOn u₁ (darbouxCompact α β R))
    (hu₂ : ContinuousOn u₂ (darbouxCompact α β R))
    (heq₁ : ∀ p ∈ darbouxCompact α β R,
      u₁ p = darbouxOperator (fun z ↦ f z - lam * g (z, u₁ z)) α β p)
    (heq₂ : ∀ p ∈ darbouxCompact α β R,
      u₂ p = darbouxOperator (fun z ↦ f z - lam * g (z, u₂ z)) α β p) :
    ∀ p ∈ darbouxCompact α β R, u₁ p = u₂ p := by
  have hβ : 0 < β := zero_lt_one.trans hβ1
  have hαβ : α < β := hα1.trans hβ1
  have hρ₁ : α * β⁻¹ < 1 := (div_lt_one hβ).mpr hαβ
  have h1ρ : 0 < 1 - α * β⁻¹ := sub_pos.mpr hρ₁
  obtain ⟨B₁, hB₁, hu₁_bd⟩ := darbouxCompact_abs_bound hR hu₁
  obtain ⟨B₂, hB₂, hu₂_bd⟩ := darbouxCompact_abs_bound hR hu₂
  let B := max B₁ B₂
  have hB : 0 ≤ B := le_max_of_le_left hB₁
  obtain ⟨M_g, hMg, hg_lip⟩ := g_lipschitz_on_band hαβ hR hB hg
  let S : ℝ := 2 * (1 - α * β⁻¹)⁻¹ * β
  have hS : 0 ≤ S := by positivity
  let M : ℝ := max 1 (2 * ((S * R) * (|lam| * M_g + 1) + 1))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hSRMg : (S * R * M⁻¹) * (|lam| * M_g) ≤ 1 / 2 := by
    rw [mul_assoc, mul_comm M⁻¹, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hM]
    have hM2 : 2 * (S * R * (|lam| * M_g + 1) + 1) ≤ M := le_max_right _ _
    have hle : S * R * (|lam| * M_g) ≤ S * R * (|lam| * M_g + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hS hR)
    linarith
  let w : ℝ × ℝ → ℝ := fun p ↦ |u₁ p - u₂ p| * Real.exp (-M * p.1)
  have hw_cont : ContinuousOn w (darbouxCompact α β R) :=
    (hu₁.sub hu₂).abs.mul (Continuous.continuousOn (by fun_prop))
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ := (isCompact_darbouxCompact α β R).exists_isMaxOn
    (darbouxCompact_nonempty hR) hw_cont
  let W : ℝ := w p₀
  have hW_nn : 0 ≤ W := mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hdiff_pt : ∀ z ∈ darbouxCompact α β R, |u₁ z - u₂ z| ≤ W * Real.exp (M * z.1) := by
    intro z hz
    have hm := mul_le_mul_of_nonneg_right (hp₀_max hz) (Real.exp_pos (M * z.1)).le
    dsimp only [w] at hm
    rw [mul_assoc, ← Real.exp_add] at hm
    simpa [W, w, neg_mul] using hm
  let F₁ : ℝ × ℝ → ℝ := fun z ↦ f z - lam * g (z, u₁ z)
  let F₂ : ℝ × ℝ → ℝ := fun z ↦ f z - lam * g (z, u₂ z)
  have hF₁_cont : ContinuousOn F₁ (darbouxCompact α β R) :=
    hf.sub (continuousOn_const.mul (hg.continuousOn.comp (continuousOn_id.prodMk hu₁)
      fun z hz ↦ ⟨darbouxCompact_subset_darbouxCone α β R hz, mem_univ _⟩))
  have hF₂_cont : ContinuousOn F₂ (darbouxCompact α β R) :=
    hf.sub (continuousOn_const.mul (hg.continuousOn.comp (continuousOn_id.prodMk hu₂)
      fun z hz ↦ ⟨darbouxCompact_subset_darbouxCone α β R hz, mem_univ _⟩))
  have hF_bd : ∀ z ∈ darbouxCompact α β R,
      |F₁ z - F₂ z| ≤ (|lam| * M_g * W) * Real.exp (M * z.1) := by
    intro z hz
    have h1 : u₁ z ∈ Icc (-B) B :=
      abs_le.mp ((hu₁_bd z hz).trans (le_max_left _ _))
    have h2 : u₂ z ∈ Icc (-B) B :=
      abs_le.mp ((hu₂_bd z hz).trans (le_max_right _ _))
    have hlip := hg_lip z hz (u₁ z) h1 (u₂ z) h2
    have heq : F₁ z - F₂ z = -lam * (g (z, u₁ z) - g (z, u₂ z)) := by
      dsimp only [F₁, F₂]; ring
    rw [heq, abs_mul, abs_neg]
    calc |lam| * |g (z, u₁ z) - g (z, u₂ z)|
        ≤ |lam| * (M_g * |u₁ z - u₂ z|) := mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
      _ ≤ |lam| * (M_g * (W * Real.exp (M * z.1))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hdiff_pt z hz) hMg) (abs_nonneg _)
      _ = (|lam| * M_g * W) * Real.exp (M * z.1) := by ring
  have h_op := darbouxOperator_weighted_le hα hα1 hβ1 (by positivity) hM
    (hF₁_cont.sub hF₂_cont) hF_bd hp₀_mem
  change |darbouxOperator (fun z ↦ F₁ z - F₂ z) α β p₀| ≤ _ at h_op
  rw [← darbouxOperator_sub_compact hα hα1 hβ1 hF₁_cont hF₂_cont hp₀_mem,
    ← heq₁ p₀ hp₀_mem, ← heq₂ p₀ hp₀_mem] at h_op
  have hW_half : W ≤ (1 / 2) * W := by
    have hm := mul_le_mul_of_nonneg_right h_op (Real.exp_pos (-M * p₀.1)).le
    rw [mul_assoc, ← Real.exp_add] at hm
    have heq1 : Real.exp (M * p₀.1 + -M * p₀.1) = 1 := by simp [neg_mul]
    rw [heq1, mul_one] at hm
    change W ≤ S * R * M⁻¹ * (|lam| * M_g * W) at hm
    rw [← mul_assoc] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right hSRMg hW_nn)
  have hW0 : W = 0 := by linarith
  intro p hp
  have hdiff0 : |u₁ p - u₂ p| = 0 := by
    have := hdiff_pt p hp
    rw [hW0, zero_mul] at this
    exact le_antisymm this (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hdiff0)

/-- **Uniqueness for continuous solutions of the nonlinear Darboux integral equation (5.7)**:
any two functions `u₁, u₂` continuous on `darbouxCone α β` solving Eq. (5.7) coincide everywhere
on `darbouxCone α β`. -/
theorem darbouxNonlinear_intEq_unique {lam α β : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    {f : ℝ × ℝ → ℝ} {g : (ℝ × ℝ) × ℝ → ℝ}
    (hf : ContinuousOn f (darbouxCone α β))
    (hg : ContDiffOn ℝ 1 g (darbouxCone α β ×ˢ univ))
    {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁ : ContinuousOn u₁ (darbouxCone α β))
    (hu₂ : ContinuousOn u₂ (darbouxCone α β))
    (heq₁ : ∀ p ∈ darbouxCone α β,
      u₁ p = darbouxOperator (fun z ↦ f z - lam * g (z, u₁ z)) α β p)
    (heq₂ : ∀ p ∈ darbouxCone α β,
      u₂ p = darbouxOperator (fun z ↦ f z - lam * g (z, u₂ z)) α β p) :
    ∀ p ∈ darbouxCone α β, u₁ p = u₂ p := by
  intro p hp
  have hp' := (mem_darbouxCone_iff α β p).mp hp
  let R : ℝ := p.1 + 1
  have hR : 0 ≤ R := by linarith [hp'.1]
  have hsub := darbouxCompact_subset_darbouxCone α β R
  exact darbouxNonlinear_compact_unique hα hα1 hβ1 hR (hf.mono hsub) hg
    (hu₁.mono hsub) (hu₂.mono hsub) (fun q hq ↦ heq₁ q (hsub hq))
    (fun q hq ↦ heq₂ q (hsub hq)) p
    ((mem_darbouxCompact_iff α β R p).mpr ⟨hp'.1, by linarith, hp'.2.1, hp'.2.2⟩)

/-- **Uniqueness for classical solutions of the nonlinear Darboux problem (Eq. (5.6))**:
any two functions `u₁, u₂` continuous on `darbouxCone α β`, `C²` on `openDarbouxCone α β`,
solving `∂_{x₁} ∂_{x₂} u + λ g(x, u) = f` on `openDarbouxCone α β` and vanishing on both
characteristic rays `x₂ = α x₁` and `x₂ = β x₁` (`x₁ > 0`) coincide on `darbouxCone α β`. -/
theorem darbouxNonlinear_unique {lam α β : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β)
    {f : ℝ × ℝ → ℝ} {g : (ℝ × ℝ) × ℝ → ℝ}
    (hf : ContinuousOn f (darbouxCone α β))
    (hg : ContDiffOn ℝ 1 g (darbouxCone α β ×ˢ univ))
    {u₁ u₂ : ℝ × ℝ → ℝ}
    (hu₁_cont : ContinuousOn u₁ (darbouxCone α β))
    (hu₁_smooth : ContDiffOn ℝ 2 u₁ (openDarbouxCone α β))
    (hu₂_cont : ContinuousOn u₂ (darbouxCone α β))
    (hu₂_smooth : ContDiffOn ℝ 2 u₂ (openDarbouxCone α β))
    (hpde₁ : ∀ x ∈ openDarbouxCone α β, partialX₁X₂ u₁ x + lam * g (x, u₁ x) = f x)
    (hpde₂ : ∀ x ∈ openDarbouxCone α β, partialX₁X₂ u₂ x + lam * g (x, u₂ x) = f x)
    (hbc₁ : ∀ x₁ > 0, u₁ (x₁, α * x₁) = 0 ∧ u₁ (x₁, β * x₁) = 0)
    (hbc₂ : ∀ x₁ > 0, u₂ (x₁, α * x₁) = 0 ∧ u₂ (x₁, β * x₁) = 0) :
    ∀ x ∈ darbouxCone α β, u₁ x = u₂ x :=
  darbouxNonlinear_intEq_unique hα hα1 hβ1 hf hg hu₁_cont hu₂_cont
    (fun _ hp ↦ darboux_nonlinear_integral_representation hα hα1 hβ1 hu₁_cont hu₁_smooth hf
      hg.continuousOn hpde₁ hbc₁ hp)
    (fun _ hp ↦ darboux_nonlinear_integral_representation hα hα1 hβ1 hu₂_cont hu₂_smooth hf
      hg.continuousOn hpde₂ hbc₂ hp)

private lemma exists_darbouxNonlinear_compact {lam α β R L₁ L₂ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β) (hR : 0 ≤ R)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    {f : ℝ × ℝ → ℝ} {g : (ℝ × ℝ) × ℝ → ℝ}
    (hf : ContinuousOn f (darbouxCompact α β R))
    (hg : ContDiffOn ℝ 1 g (darbouxCone α β ×ˢ univ))
    (hg_bd : ∀ x ∈ darbouxCone α β, ∀ z : ℝ, |g (x, z)| ≤ L₁ + L₂ * |z|) :
    ∃ u : ℝ × ℝ → ℝ, ContinuousOn u (darbouxCompact α β R) ∧
      ∀ p ∈ darbouxCompact α β R,
        u p = darbouxOperator (fun z ↦ f z - lam * g (z, u z)) α β p := by
  have hβ : 0 < β := zero_lt_one.trans hβ1
  have hαβ : α < β := hα1.trans hβ1
  have hρ₁ : α * β⁻¹ < 1 := (div_lt_one hβ).mpr hαβ
  have h1ρ : 0 < 1 - α * β⁻¹ := sub_pos.mpr hρ₁
  obtain ⟨M_f, hM_f, hf_bd⟩ := darbouxCompact_abs_bound hR hf
  let S : ℝ := 2 * (1 - α * β⁻¹)⁻¹ * β
  have hS : 0 ≤ S := by positivity
  let M_ap : ℝ := max 1 (2 * ((S * R) * (|lam| * L₂ + 1) + 1))
  let B : ℝ := (M_f + |lam| * L₁) * Real.exp (M_ap * R) + 1
  have hB : 0 ≤ B := by positivity
  let clampZ : ℝ → ℝ := fun z ↦ max (-B) (min z B)
  let g_cl : (ℝ × ℝ) × ℝ → ℝ := fun p ↦ g (p.1, clampZ p.2)
  have hclampZ_cont : Continuous clampZ := continuous_const.max (continuous_id.min continuous_const)
  have hg_cl_cont : ContinuousOn g_cl (darbouxCompact α β R ×ˢ univ) :=
    hg.continuousOn.comp (continuousOn_fst.prodMk (hclampZ_cont.comp continuous_snd).continuousOn)
      fun p hp ↦ ⟨darbouxCompact_subset_darbouxCone α β R hp.1, mem_univ _⟩
  obtain ⟨M_g, hMg, hg_lip⟩ := g_lipschitz_on_band hαβ hR hB hg
  have hg_cl_lip : ∀ z ∈ darbouxCompact α β R, ∀ w₁ w₂ : ℝ,
      |g_cl (z, w₁) - g_cl (z, w₂)| ≤ M_g * |w₁ - w₂| := fun z hz w₁ w₂ ↦
    (hg_lip z hz (clampZ w₁) (clamp_mem_Icc B w₁ hB) (clampZ w₂) (clamp_mem_Icc B w₂ hB)).trans
      (mul_le_mul_of_nonneg_left (abs_clamp_sub_le B w₁ w₂ hB) hMg)
  let M : ℝ := max 1 (2 * ((S * R) * (|lam| * M_g + 1) + 1))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hSRMg : (S * R * M⁻¹) * (|lam| * M_g) ≤ 1 / 2 := by
    rw [mul_assoc, mul_comm M⁻¹, ← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hM]
    have hM2 : 2 * (S * R * (|lam| * M_g + 1) + 1) ≤ M := le_max_right _ _
    have hle : S * R * (|lam| * M_g) ≤ S * R * (|lam| * M_g + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hS hR)
    linarith
  let D := ↥(darbouxCompact α β R)
  have : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_darbouxCompact α β R)
  let X := C(D, ℝ)
  let pr : ℝ × ℝ → D := fun x ↦ ⟨clampSector α β R x, clampSector_mem hαβ.le hR x⟩
  have hpr_cont : Continuous pr :=
    (continuous_clampSector α β R).subtype_mk (clampSector_mem hαβ.le hR)
  let lift : X → ℝ × ℝ → ℝ := fun v y ↦ Real.exp (M * y.1) * v (pr y)
  have hlift_cont : ∀ v : X, Continuous (lift v) := fun v ↦
    (continuous_exp.comp (by fun_prop)).mul (v.continuous.comp hpr_cont)
  let F_cl : X → ℝ × ℝ → ℝ := fun v z ↦ f z - lam * g_cl (z, lift v z)
  have hF_cont : ∀ v : X, ContinuousOn (F_cl v) (darbouxCompact α β R) := fun v ↦
    hf.sub (continuousOn_const.mul (hg_cl_cont.comp (continuousOn_id.prodMk
      (hlift_cont v).continuousOn) fun z hz ↦ ⟨hz, mem_univ _⟩))
  let Φ : X → X := fun v ↦
    ⟨fun z ↦ Real.exp (-M * z.1.1) * darbouxOperator (F_cl v) α β z.1, by
      have hsub : Continuous (fun z : D ↦ darbouxOperator (F_cl v) α β z.1) :=
        (continuousOn_darbouxOperator_compact hα hα1 hβ1 hR (hF_cont v)).comp_continuous
          continuous_subtype_val fun z ↦ z.2
      exact (Continuous.comp continuous_exp (by fun_prop)).mul hsub⟩
  have hΦ_apply : ∀ v z, Φ v z = Real.exp (-M * z.1.1) * darbouxOperator (F_cl v) α β z.1 :=
    fun _ _ ↦ rfl
  have hLip : LipschitzWith (1 / 2 : NNReal) Φ := by
    refine LipschitzWith.of_dist_le_mul fun v₁ v₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le (Φ v₁ - Φ v₂) (by positivity)).mpr fun z ↦ ?_
    have hF_bd : ∀ y ∈ darbouxCompact α β R,
        |F_cl v₁ y - F_cl v₂ y| ≤ (|lam| * M_g * ‖v₁ - v₂‖) * Real.exp (M * y.1) := by
      intro y hy
      have heq : F_cl v₁ y - F_cl v₂ y =
          -lam * (g_cl (y, lift v₁ y) - g_cl (y, lift v₂ y)) := by
        dsimp only [F_cl]; ring
      have hvn : |v₁ (pr y) - v₂ (pr y)| ≤ ‖v₁ - v₂‖ := by
        rw [← ContinuousMap.sub_apply v₁ v₂, ← Real.norm_eq_abs]
        exact ContinuousMap.norm_coe_le_norm (v₁ - v₂) (pr y)
      have hln : |lift v₁ y - lift v₂ y| ≤ ‖v₁ - v₂‖ * Real.exp (M * y.1) := by
        have heq_l : lift v₁ y - lift v₂ y = Real.exp (M * y.1) * (v₁ (pr y) - v₂ (pr y)) := by
          dsimp only [lift]; ring
        rw [heq_l, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm (Real.exp (M * y.1))]
        exact mul_le_mul_of_nonneg_right hvn (Real.exp_pos _).le
      rw [heq, abs_mul, abs_neg]
      calc |lam| * |g_cl (y, lift v₁ y) - g_cl (y, lift v₂ y)|
          ≤ |lam| * (M_g * |lift v₁ y - lift v₂ y|) :=
              mul_le_mul_of_nonneg_left (hg_cl_lip y hy (lift v₁ y) (lift v₂ y)) (abs_nonneg _)
        _ ≤ |lam| * (M_g * (‖v₁ - v₂‖ * Real.exp (M * y.1))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hln hMg) (abs_nonneg _)
        _ = (|lam| * M_g * ‖v₁ - v₂‖) * Real.exp (M * y.1) := by ring
    have h_op := darbouxOperator_weighted_le hα hα1 hβ1 (by positivity) hM
      ((hF_cont v₁).sub (hF_cont v₂)) hF_bd z.2
    change |darbouxOperator (fun y ↦ F_cl v₁ y - F_cl v₂ y) α β ↑z| ≤ _ at h_op
    rw [← darbouxOperator_sub_compact hα hα1 hβ1 (hF_cont v₁) (hF_cont v₂) z.2] at h_op
    have hdiff : (Φ v₁ - Φ v₂) z = Real.exp (-M * z.1.1) *
        (darbouxOperator (F_cl v₁) α β z.1 - darbouxOperator (F_cl v₂) α β z.1) := by
      rw [ContinuousMap.sub_apply, hΦ_apply, hΦ_apply]; ring
    rw [Real.norm_eq_abs, hdiff, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hm := mul_le_mul_of_nonneg_left h_op (Real.exp_pos (-M * z.1.1)).le
    have heq_e : Real.exp (-M * z.1.1) * ((S * R * M⁻¹) * (|lam| * M_g * ‖v₁ - v₂‖) *
        Real.exp (M * z.1.1)) = ((S * R * M⁻¹) * (|lam| * M_g)) * ‖v₁ - v₂‖ := by
      rw [mul_comm (Real.exp (-M * z.1.1)), mul_assoc _ (Real.exp (M * z.1.1)),
        ← Real.exp_add]
      have hz0 : Real.exp (M * z.1.1 + -M * z.1.1) = 1 := by simp [neg_mul]
      rw [hz0, mul_one]; ring
    rw [heq_e] at hm
    exact hm.trans (mul_le_mul_of_nonneg_right hSRMg (norm_nonneg _))
  have hContr : ContractingWith (1 / 2 : NNReal) Φ := ⟨by norm_num, hLip⟩
  obtain ⟨v, hv_fp, _⟩ := hContr.exists_fixedPoint (0 : X) (edist_ne_top _ _)
  let u : ℝ × ℝ → ℝ := lift v
  have hu_cont : ContinuousOn u (darbouxCompact α β R) := (hlift_cont v).continuousOn
  have hu_cl_eq : ∀ p ∈ darbouxCompact α β R,
      u p = darbouxOperator (fun z ↦ f z - lam * g_cl (z, u z)) α β p := by
    intro p hp
    have hv_at : Φ v (pr p) = v (pr p) := DFunLike.congr_fun hv_fp (pr p)
    have hpr_eq : (pr p).1 = p := clampSector_eq_self hp
    dsimp only [u, lift]
    rw [← hv_at, hΦ_apply, hpr_eq, ← mul_assoc, ← Real.exp_add]
    rw [show M * p.1 + -M * p.1 = 0 by ring, Real.exp_zero, one_mul]
  have hu_ap_bd : ∀ z ∈ darbouxCompact α β R,
      |f z - lam * g_cl (z, u z)| ≤ M_f + |lam| * (L₁ + L₂ * |u z|) := fun z hz ↦ by
    have h1 : |f z| ≤ M_f := hf_bd z hz
    have h2 : |g_cl (z, u z)| ≤ L₁ + L₂ * |u z| := by
      have hraw := hg_bd z (darbouxCompact_subset_darbouxCone α β R hz) (clampZ (u z))
      exact hraw.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (abs_clamp_le B (u z) hB) hL₂))
    exact (abs_sub _ _).trans (add_le_add h1
      (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg lam)))
  have hF_cl_cont : ContinuousOn (fun z ↦ f z - lam * g_cl (z, u z)) (darbouxCompact α β R) :=
    hF_cont v
  have hbound_u := a_priori_growth_bound hα hα1 hβ1 hR hL₁ hL₂ hM_f hu_cont hF_cl_cont
    hu_ap_bd hu_cl_eq
  refine ⟨u, hu_cont, fun p hp ↦ ?_⟩
  rw [hu_cl_eq p hp]
  refine darbouxOperator_eqOn_compact hα.le hβ (fun z hz ↦ ?_) hp
  have hlt : |u z| ≤ B := (hbound_u z hz).trans (by dsimp only [B]; linarith)
  have hmem := abs_le.mp hlt
  have hcl_eq : clampZ (u z) = u z := by
    dsimp only [clampZ]
    rw [min_eq_left hmem.2, max_eq_right hmem.1]
  dsimp only [g_cl]
  rw [hcl_eq]

/-- **Global existence, `C²` regularity, integral representation, and uniqueness for the
nonlinear second Darboux problem (Eqs. (5.6)–(5.7))**:
given `λ : ℝ`, `0 < α < 1 < β`, `f ∈ C¹(darbouxCone α β)`, `g ∈ C¹(darbouxCone α β × ℝ)`, and
`|g(x, z)| ≤ L₁ + L₂ |z|` (`0 ≤ L₁, 0 ≤ L₂`), there exists a unique classical solution
`u ∈ C²(darbouxCone α β)` of Eq. (5.6) satisfying Eq. (5.7) everywhere on `darbouxCone α β`. -/
theorem darbouxNonlinear_exists_c2_solution {lam α β L₁ L₂ : ℝ}
    (hα : 0 < α) (hα1 : α < 1) (hβ1 : 1 < β) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    {f : ℝ × ℝ → ℝ} {g : (ℝ × ℝ) × ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (darbouxCone α β))
    (hg : ContDiffOn ℝ 1 g (darbouxCone α β ×ˢ univ))
    (hg_bd : ∀ x ∈ darbouxCone α β, ∀ z : ℝ, |g (x, z)| ≤ L₁ + L₂ * |z|) :
    ∃ u : ℝ × ℝ → ℝ,
      ContDiffOn ℝ 2 u (darbouxCone α β) ∧
      IsDarbouxNonlinearSol lam α β f g u ∧
      (∀ p ∈ darbouxCone α β,
        u p = darbouxOperator (fun z ↦ f z - lam * g (z, u z)) α β p) ∧
      (∀ x ∈ openDarbouxCone α β, partialX₁X₂ u x + lam * g (x, u x) = f x) ∧
      (∀ x₁ ≥ 0, u (x₁, α * x₁) = 0 ∧ u (x₁, β * x₁) = 0) ∧
      (∀ v, ContinuousOn v (darbouxCone α β) → ContDiffOn ℝ 2 v (openDarbouxCone α β) →
        (∀ x ∈ openDarbouxCone α β, partialX₁X₂ v x + lam * g (x, v x) = f x) →
        (∀ x₁ > 0, v (x₁, α * x₁) = 0 ∧ v (x₁, β * x₁) = 0) →
        ∀ x ∈ darbouxCone α β, v x = u x) := by
  have hβ : 0 < β := zero_lt_one.trans hβ1
  have hαβ : α < β := hα1.trans hβ1
  choose uₙ huₙ_cont huₙ_eq using fun n : ℕ ↦
    exists_darbouxNonlinear_compact (lam := lam) (R := (n : ℝ) + 1) hα hα1 hβ1
      (by positivity) hL₁ hL₂ (hf.continuousOn.mono (darbouxCompact_subset_darbouxCone α β _))
      hg hg_bd
  have hagree : ∀ {m n : ℕ}, m ≤ n → ∀ x ∈ darbouxCompact α β ((m : ℝ) + 1),
      uₙ m x = uₙ n x := fun {m n} hmn x hxm ↦ by
    have hsub : darbouxCompact α β ((m : ℝ) + 1) ⊆ darbouxCompact α β ((n : ℝ) + 1) :=
      fun _ hq ↦ by
        have hq' := (mem_darbouxCompact_iff α β ((m : ℝ) + 1) _).mp hq
        exact (mem_darbouxCompact_iff α β ((n : ℝ) + 1) _).mpr
          ⟨hq'.1, hq'.2.1.trans (by exact_mod_cast Nat.add_le_add_right hmn 1),
            hq'.2.2.1, hq'.2.2.2⟩
    have hsub_c := darbouxCompact_subset_darbouxCone α β ((m : ℝ) + 1)
    exact darbouxNonlinear_compact_unique hα hα1 hβ1 (by positivity)
      (hf.continuousOn.mono hsub_c) hg (huₙ_cont m) ((huₙ_cont n).mono hsub)
      (huₙ_eq m) (fun p hp ↦ huₙ_eq n p (hsub hp)) x hxm
  let idx : ℝ × ℝ → ℕ := fun x ↦ Nat.ceil (max 0 x.1) + 1
  let u : ℝ × ℝ → ℝ := fun x ↦ uₙ (idx x) x
  have h_local_eq : ∀ R ≥ (0 : ℝ), ∃ n : ℕ, R < (n : ℝ) + 1 ∧
      ∀ p ∈ darbouxCompact α β R, u p = uₙ n p := fun R _ ↦ by
    let N : ℕ := Nat.ceil (max 0 R) + 1
    have hRN : R < (N : ℝ) + 1 := by
      have hceil : max 0 R ≤ Nat.ceil (max 0 R) := Nat.le_ceil _
      have hlt : (Nat.ceil (max 0 R) : ℝ) < (N : ℝ) + 1 := by
        dsimp only [N]; push_cast; linarith
      exact (le_max_right 0 R).trans_lt (hceil.trans_lt hlt)
    refine ⟨N, hRN, fun p hp ↦ ?_⟩
    have hp' := (mem_darbouxCompact_iff α β R p).mp hp
    have hmax_le : max 0 p.1 ≤ max 0 R := max_le_max le_rfl hp'.2.1
    have hidx_le : idx p ≤ N :=
      Nat.add_le_add_right (Nat.ceil_mono hmax_le) 1
    have hp_mem : p ∈ darbouxCompact α β ((idx p : ℝ) + 1) := by
      have hceil : max 0 p.1 ≤ Nat.ceil (max 0 p.1) := Nat.le_ceil _
      exact (mem_darbouxCompact_iff α β ((idx p : ℝ) + 1) p).mpr
        ⟨hp'.1, (le_max_right 0 p.1).trans (hceil.trans (by
          dsimp only [idx]; push_cast; linarith)), hp'.2.2.1, hp'.2.2.2⟩
    exact hagree hidx_le p hp_mem
  have hu_cont : ContinuousOn u (darbouxCone α β) := by
    intro p hp
    have hp' := (mem_darbouxCone_iff α β p).mp hp
    obtain ⟨N, hpN, heqN⟩ := h_local_eq (p.1 + 1) (by linarith [hp'.1])
    have hp_mem : p ∈ darbouxCompact α β (p.1 + 1) :=
      (mem_darbouxCompact_iff α β (p.1 + 1) p).mpr ⟨hp'.1, by linarith, hp'.2.1, hp'.2.2⟩
    have hsub : darbouxCompact α β (p.1 + 1) ⊆ darbouxCompact α β ((N : ℝ) + 1) :=
      fun _ hq ↦ by
        have hq' := (mem_darbouxCompact_iff α β (p.1 + 1) _).mp hq
        exact (mem_darbouxCompact_iff α β ((N : ℝ) + 1) _).mpr
          ⟨hq'.1, hq'.2.1.trans hpN.le, hq'.2.2.1, hq'.2.2.2⟩
    have hc := ((huₙ_cont N).mono hsub p hp_mem).congr (fun q hq ↦ heqN q hq)
      (heqN p hp_mem)
    exact hc.mono_of_mem_nhdsWithin (darbouxCompact_mem_nhdsWithin (by linarith))
  have hu_int : ∀ p ∈ darbouxCone α β,
      u p = darbouxOperator (fun z ↦ f z - lam * g (z, u z)) α β p := by
    intro p hp
    have hp' := (mem_darbouxCone_iff α β p).mp hp
    obtain ⟨N, hpN, heqN⟩ := h_local_eq (p.1 + 1) (by linarith [hp'.1])
    have hp_mem : p ∈ darbouxCompact α β (p.1 + 1) :=
      (mem_darbouxCompact_iff α β (p.1 + 1) p).mpr ⟨hp'.1, by linarith, hp'.2.1, hp'.2.2⟩
    have hsub : darbouxCompact α β (p.1 + 1) ⊆ darbouxCompact α β ((N : ℝ) + 1) :=
      fun _ hq ↦ by
        have hq' := (mem_darbouxCompact_iff α β (p.1 + 1) _).mp hq
        exact (mem_darbouxCompact_iff α β ((N : ℝ) + 1) _).mpr
          ⟨hq'.1, hq'.2.1.trans hpN.le, hq'.2.2.1, hq'.2.2.2⟩
    rw [heqN p hp_mem, huₙ_eq N p (hsub hp_mem)]
    exact darbouxOperator_eqOn_compact hα.le hβ (fun z hz ↦ by rw [heqN z hz]) hp_mem
  let F : ℝ × ℝ → ℝ := fun z ↦ f z - lam * g (z, u z)
  have hF_cont : ContinuousOn F (darbouxCone α β) :=
    hf.continuousOn.sub (continuousOn_const.mul (hg.continuousOn.comp
      (continuousOn_id.prodMk hu_cont) fun _ hz ↦ ⟨hz, mem_univ _⟩))
  have hu_c1 : ContDiffOn ℝ 1 u (darbouxCone α β) :=
    (contDiffOn_one_darbouxOperator hα hα1 hβ1 hF_cont).congr hu_int
  have hF_c1 : ContDiffOn ℝ 1 F (darbouxCone α β) :=
    hf.sub (contDiffOn_const.mul (hg.comp (contDiffOn_id.prodMk hu_c1)
      fun _ hz ↦ ⟨hz, mem_univ _⟩))
  obtain ⟨hop_c2, hop_pde, hop_bc⟩ := darboux_linear_classical_solution hα hα1 hβ1 hF_c1
  have hu_c2 : ContDiffOn ℝ 2 u (darbouxCone α β) := hop_c2.congr hu_int
  have hu_pde : ∀ x ∈ openDarbouxCone α β, partialX₁X₂ u x + lam * g (x, u x) = f x := by
    intro x hx
    have hev : u =ᶠ[𝓝 x] darbouxOperator F α β :=
      Filter.eventually_of_mem ((isOpen_openDarbouxCone α β).mem_nhds hx) fun y hy ↦
        hu_int y (openDarbouxCone_subset_darbouxCone α β hy)
    rw [partialX₁X₂_congr_nhds hev, hop_pde x hx]
    dsimp only [F]; ring
  have hu_bc : ∀ x₁ ≥ 0, u (x₁, α * x₁) = 0 ∧ u (x₁, β * x₁) = 0 := by
    intro x₁ hx₁
    have hm₁ : (x₁, α * x₁) ∈ darbouxCone α β :=
      (mem_darbouxCone_iff α β _).mpr ⟨hx₁, le_rfl, mul_le_mul_of_nonneg_right hαβ.le hx₁⟩
    have hm₂ : (x₁, β * x₁) ∈ darbouxCone α β :=
      (mem_darbouxCone_iff α β _).mpr ⟨hx₁, mul_le_mul_of_nonneg_right hαβ.le hx₁, le_rfl⟩
    rw [hu_int _ hm₁, hu_int _ hm₂]
    exact hop_bc x₁ hx₁
  refine ⟨u, hu_c2, ⟨hu_c2, hu_pde, hu_bc⟩, hu_int, hu_pde, hu_bc, ?_⟩
  intro v hv_cont hv_smooth hv_pde hv_bc x hx
  exact darbouxNonlinear_unique hα hα1 hβ1 hf.continuousOn hg hv_cont hv_smooth hu_cont
    (hu_c2.mono (openDarbouxCone_subset_darbouxCone α β)) hv_pde hu_pde hv_bc
    (fun x₁ hx₁ ↦ hu_bc x₁ hx₁.le) x hx

end ExistenceAndUniqueness

end Papers.arxiv_2204_09408

end
