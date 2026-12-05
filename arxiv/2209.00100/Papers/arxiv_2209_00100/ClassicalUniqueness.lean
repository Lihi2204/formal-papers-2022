module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre-Emmanuel Jabin and Benoît Perthame,
   "Collective motion driven by nutrient consumption", arXiv:2209.00100 (staged 2022-08-31),
   https://arxiv.org/abs/2209.00100. Original paper copyright (c) 2022 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_00100.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.PDE.HeatKernel.CauchyPotential
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeLine

/-!
# Classical Positivity, Growth Bounds, and Uniqueness for the Coupled System

Exponential nutrient representation, parabolic maximum-principle bounds, strict positivity, and
global classical uniqueness (`Papers.arxiv_2209_00100.eq_of_isDiffSol`) for solutions of the
  coupled
parabolic-ODE reaction-diffusion system (`Papers.arxiv_2209_00100.IsDiffSol`) of Jabin and
  Perthame
(`arXiv:2209.00100`).

## Main declarations

- `Papers.arxiv_2209_00100.IsDiffSolOn`: closed-slab classical solution restriction to `[0, T] ×
  ℝ`.
- `Papers.arxiv_2209_00100.IsDiffSol.v_eq_mul_exp_neg_integral`,
  `Papers.arxiv_2209_00100.IsDiffSol.nonneg_u`,
  `Papers.arxiv_2209_00100.IsDiffSol.pos_u`, `Papers.arxiv_2209_00100.IsDiffSol.v_nonneg`,
  `Papers.arxiv_2209_00100.IsDiffSol.v_pos`, `Papers.arxiv_2209_00100.IsDiffSol.v_le_v_zero`,
  `Papers.arxiv_2209_00100.IsDiffSol.u_le_mul_exp`: exact exponential representation of `v`,
  nonnegativity
  and strict positivity, and sharp growth bounds.
- `Papers.arxiv_2209_00100.eq_of_isDiffSol`, `Papers.arxiv_2209_00100.eq_of_isDiffSolOn`:
  global and slab-level
  uniqueness of classical solutions via whole-line parabolic comparison and factorial iteration.

## Source correspondence

Reference: `NutrientConsume_dim1_29_8.tex` (`arXiv:2209.00100`).

- `eq:full` — `Papers.arxiv_2209_00100.IsDiffSolOn`,
  `Papers.arxiv_2209_00100.IsDiffSol.v_eq_mul_exp_neg_integral`,
  `Papers.arxiv_2209_00100.IsDiffSol.nonneg_u`, `Papers.arxiv_2209_00100.IsDiffSol.pos_u`,
  `Papers.arxiv_2209_00100.eq_of_isDiffSolOn`, `Papers.arxiv_2209_00100.eq_of_isDiffSol`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2209_00100

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti TauCeti.PDE
open scoped Convolution ENNReal Interval NNReal Topology

noncomputable section

/-! ### Exponential representation, comparison, and uniqueness -/

/-- Closed-slab restriction of `IsDiffSol` to `[0, T] × ℝ` with PDE/ODE on `(0, T) × ℝ`. -/
@[expose]
def IsDiffSolOn (T ε μ : ℝ) (u₀ v₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
  ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ) ∧
  (∀ x, u 0 x = u₀ x ∧ v 0 x = v₀ x) ∧
  (∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ M ∧ |v t x| ≤ M) ∧
  ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t ∧ ContDiffAt ℝ 2 (u t) x ∧
    DifferentiableAt ℝ (fun s ↦ v s x) t ∧ ContDiffAt ℝ 2 (v t) x ∧
    deriv (fun s ↦ u s x) t - ε * deriv (deriv (u t)) x = ε⁻¹ * u t x * (v t x - μ) ∧
    deriv (fun s ↦ v s x) t = -(u t x * v t x)

/-- Definitional unfolding of `Papers.arxiv_2209_00100.IsDiffSolOn`. -/
lemma isDiffSolOn_def (T ε μ : ℝ) (u₀ v₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) :
    IsDiffSolOn T ε μ u₀ v₀ u v =
      (ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
      ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ) ∧
      (∀ x, u 0 x = u₀ x ∧ v 0 x = v₀ x) ∧
      (∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ M ∧ |v t x| ≤ M) ∧
      ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t ∧ ContDiffAt ℝ 2 (u t) x ∧
        DifferentiableAt ℝ (fun s ↦ v s x) t ∧ ContDiffAt ℝ 2 (v t) x ∧
        deriv (fun s ↦ u s x) t - ε * deriv (deriv (u t)) x = ε⁻¹ * u t x * (v t x - μ) ∧
        deriv (fun s ↦ v s x) t = -(u t x * v t x)) := rfl

/-- Characterization of `IsDiffSolOn` by its slab continuity, initial-value, uniform bound, and
interior PDE/ODE conditions. -/
lemma isDiffSolOn_iff (T ε μ : ℝ) (u₀ v₀ : ℝ → ℝ) (u v : ℝ → ℝ → ℝ) :
    IsDiffSolOn T ε μ u₀ v₀ u v ↔
      ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) ∧
      ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ) ∧
      (∀ x, u 0 x = u₀ x ∧ v 0 x = v₀ x) ∧
      (∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ M ∧ |v t x| ≤ M) ∧
      ∀ t ∈ Ioo 0 T, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t ∧ ContDiffAt ℝ 2 (u t) x ∧
        DifferentiableAt ℝ (fun s ↦ v s x) t ∧ ContDiffAt ℝ 2 (v t) x ∧
        deriv (fun s ↦ u s x) t - ε * deriv (deriv (u t)) x = ε⁻¹ * u t x * (v t x - μ) ∧
        deriv (fun s ↦ v s x) t = -(u t x * v t x) := Iff.rfl

/-- Restricts a global classical solution `IsDiffSol` to the finite time slab `[0, T] × ℝ`. -/
lemma IsDiffSol.isDiffSolOn {T ε μ : ℝ} (hT : 0 < T) {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) : IsDiffSolOn T ε μ u₀ v₀ u v :=
  ⟨h.continuousOn_u.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
   h.continuousOn_v.mono (prod_mono Icc_subset_Ici_self Subset.rfl),
   fun x ↦ ⟨h.u_zero x, h.v_zero x⟩, h.exists_bound hT,
   fun _ ht x ↦ ⟨h.differentiableAt_u_t ht.1 x, h.contDiffAt_u_x ht.1 x,
     h.differentiableAt_v_t ht.1 x, h.contDiffAt_v_x ht.1 x, h.u_pde ht.1 x, h.v_ode ht.1 x⟩⟩

/-- Monotonicity of `IsDiffSolOn` under shrinking the final time horizon `T₁ ≤ T₂`. -/
lemma isDiffSolOn_mono {T₁ T₂ ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSolOn T₂ ε μ u₀ v₀ u v) (hT : T₁ ≤ T₂) : IsDiffSolOn T₁ ε μ u₀ v₀ u v :=
  ⟨h.1.mono (prod_mono (Icc_subset_Icc_right hT) Subset.rfl),
   h.2.1.mono (prod_mono (Icc_subset_Icc_right hT) Subset.rfl),
   h.2.2.1,
   let ⟨M, hM⟩ := h.2.2.2.1
   ⟨M, fun t ht x ↦ hM t ⟨ht.1, ht.2.trans hT⟩ x⟩,
   fun t ht x ↦ h.2.2.2.2 t ⟨ht.1, ht.2.trans_le hT⟩ x⟩

private lemma isDiffSolOn_v_eq_mul_exp_neg_integral {T ε μ : ℝ}
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSolOn T ε μ u₀ v₀ u v)
    {t : ℝ} (ht : t ∈ Icc 0 T) (x : ℝ) :
    v t x = v₀ x * Real.exp (-∫ s in (0 : ℝ)..t, u s x) := by
  have huc : ContinuousOn (fun s ↦ u s x) (Icc 0 T) :=
    h.1.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, mem_univ x⟩
  have hvc : ContinuousOn (fun s ↦ v s x) (Icc 0 T) :=
    h.2.1.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs ↦ ⟨hs, mem_univ x⟩
  have hui : IntervalIntegrable (fun s ↦ u s x) volume 0 T :=
    huc.intervalIntegrable_of_Icc (ht.1.trans ht.2)
  have hIc : ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, u r x) (Icc 0 T) := by
    have h' := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (a := (0 : ℝ)) hui
      (by rw [uIcc_of_le (ht.1.trans ht.2)]; exact ⟨le_rfl, ht.1.trans ht.2⟩)
    rwa [uIcc_of_le (ht.1.trans ht.2)] at h'
  let g : ℝ → ℝ := fun s ↦ v s x * Real.exp (∫ r in (0 : ℝ)..s, u r x)
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (hvc.mul (Real.continuous_exp.comp_continuousOn hIc)).mono (Icc_subset_Icc_right ht.2)
  have hg_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt g 0 s := fun s hs ↦ by
    have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_le ht.2⟩
    have hdv := (h.2.2.2.2 s hsT x).2.2.1.hasDerivAt
    rw [(h.2.2.2.2 s hsT x).2.2.2.2.2] at hdv
    have hu_at : ContinuousAt (fun r ↦ u r x) s := huc.continuousAt (Icc_mem_nhds hsT.1 hsT.2)
    have hI_at : HasDerivAt (fun r ↦ ∫ r' in (0 : ℝ)..r, u r' x) (u s x) s :=
      intervalIntegral.integral_hasDerivAt_right
        (hui.mono_set (by rw [uIcc_of_le hsT.1.le, uIcc_of_le (ht.1.trans ht.2)]
                          exact Icc_subset_Icc_right hsT.2.le))
        (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem
          ((huc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
          (Ioo_mem_nhds hsT.1 hsT.2)) hu_at
    refine (hdv.mul hI_at.exp).congr_deriv ?_
    ring
  have hconst : ∫ _ in (0 : ℝ)..t, (0 : ℝ) = g t - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hg_cont hg_deriv
      IntervalIntegrable.zero
  rw [intervalIntegral.integral_zero] at hconst
  have hg_eq : g t = g 0 := by linarith
  have hg0 : g 0 = v₀ x := by simp [g, (h.2.2.1 x).2]
  rw [hg0] at hg_eq
  calc v t x = g t * Real.exp (-∫ s in (0 : ℝ)..t, u s x) := by
        dsimp only [g]; rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = v₀ x * Real.exp (-∫ s in (0 : ℝ)..t, u s x) := by rw [hg_eq]

/-- Exponential representation of the nutrient concentration `v` for any classical solution
`IsDiffSol`: $v(t, x) = v_0(x) \exp(-\int_0^t u(s, x)\,ds)$ for all $t \ge 0$. -/
lemma IsDiffSol.v_eq_mul_exp_neg_integral {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    v t x = v₀ x * Real.exp (-∫ s in (0 : ℝ)..t, u s x) :=
  isDiffSolOn_v_eq_mul_exp_neg_integral (h.isDiffSolOn (by linarith : 0 < t + 1))
    ⟨ht, by linarith⟩ x

private lemma isDiffSolOn_nonneg_u {T ε μ : ℝ} (hε : 0 < ε)
    {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ} (h : IsDiffSolOn T ε μ u₀ v₀ u v)
    (hu₀ : ∀ x, 0 ≤ u₀ x) : ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, 0 ≤ u t x := by
  obtain ⟨M, hM⟩ := h.2.2.2.1
  set γ : ℝ := ε⁻¹ * (M + |μ|)
  refine le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
    (a := fun _ _ ↦ ε) (b := fun _ _ ↦ 0) (c := fun t x ↦ ε⁻¹ * (v t x - μ))
    (u := fun _ _ ↦ 0) (v := u) (T := T) (Lam := ε) (β := 0) (γ := γ)
    (fun _ _ _ ↦ hε.le) (fun _ _ x ↦ le_mul_of_one_le_right hε.le (by linarith [sq_nonneg x]))
    (fun _ _ _ ↦ by simp)
    (fun t ht x ↦ mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp (hM t (Ioo_subset_Icc_self ht) x).2).2, neg_abs_le μ])
      (inv_nonneg.mpr hε.le))
    continuousOn_const h.1
    ⟨M, by rintro _ ⟨⟨t, x⟩, ht, rfl⟩
           simp only [Function.uncurry_apply_pair, Pi.sub_apply, zero_sub]
           linarith [(abs_le.mp (hM t ht.1 x).1).1]⟩
    (fun _ _ _ ↦ contDiffAt_const) (fun t ht x ↦ (h.2.2.2.2 t ht x).2.1)
    (fun _ _ _ ↦ differentiableAt_const _) (fun t ht x ↦ (h.2.2.2.2 t ht x).1)
    (fun t ht x ↦ by
      simp only [deriv_const', deriv_const, mul_zero, add_zero, sub_self]
      have hpde := (h.2.2.2.2 t ht x).2.2.2.2.1
      linarith [show ε⁻¹ * u t x * (v t x - μ) = ε⁻¹ * (v t x - μ) * u t x by ring])
    (fun x ↦ by rw [(h.2.2.1 x).1]; exact hu₀ x)

/-- Nonnegativity of cell density `u` for any classical solution `IsDiffSol` with `0 < ε` and
nonnegative initial density `0 ≤ u₀`. -/
lemma IsDiffSol.nonneg_u {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) (hε : 0 < ε) (hu₀ : ∀ x, 0 ≤ u₀ x) :
    ∀ t ≥ 0, ∀ x, 0 ≤ u t x := fun t ht x ↦
  isDiffSolOn_nonneg_u hε (h.isDiffSolOn (by linarith : 0 < t + 1)) hu₀ ⟨ht, by linarith⟩ x

/-- Nonnegativity of nutrient `v` whenever `0 ≤ v₀`. -/
lemma IsDiffSol.v_nonneg {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) (hv₀ : ∀ x, 0 ≤ v₀ x) :
    ∀ t ≥ 0, ∀ x, 0 ≤ v t x := fun t ht x ↦ by
  rw [h.v_eq_mul_exp_neg_integral ht x]
  exact mul_nonneg (hv₀ x) (Real.exp_pos _).le

/-- Strict positivity of nutrient `v` whenever `0 < v₀`. -/
lemma IsDiffSol.v_pos {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) (hv₀ : ∀ x, 0 < v₀ x) :
    ∀ t ≥ 0, ∀ x, 0 < v t x := fun t ht x ↦ by
  rw [h.v_eq_mul_exp_neg_integral ht x]
  exact mul_pos (hv₀ x) (Real.exp_pos _)

/-- Monotonicity bound `v t x ≤ v₀ x` whenever `0 < ε`, `0 ≤ u₀`, and `0 ≤ v₀`. -/
lemma IsDiffSol.v_le_v_zero {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) (hε : 0 < ε) (hu₀ : ∀ x, 0 ≤ u₀ x) (hv₀ : ∀ x, 0 ≤ v₀ x) :
    ∀ t ≥ 0, ∀ x, v t x ≤ v₀ x := fun t ht x ↦ by
  rw [h.v_eq_mul_exp_neg_integral ht x]
  refine mul_le_of_le_one_right (hv₀ x) (Real.exp_le_one_iff.mpr ?_)
  exact neg_nonpos.mpr (intervalIntegral.integral_nonneg ht fun s hs ↦ h.nonneg_u hε hu₀ s hs.1 x)

private lemma integral_pow_div_factorial {L : ℝ} (hL : L ≠ 0) (k : ℕ) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, L * ((L * s) ^ k / (k.factorial : ℝ))) =
      (L * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hd : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r ↦ (L * r) ^ (k + 1) / ((k + 1).factorial : ℝ))
        (L * ((L * s) ^ k / (k.factorial : ℝ))) s := fun s _ ↦ by
    have h1 := (((hasDerivAt_id s).const_mul L).pow (k + 1)).div_const ((k + 1).factorial : ℝ)
    refine h1.congr_deriv ?_
    rw [Nat.factorial_succ, id_eq]
    push_cast
    field_simp
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 t)

private lemma abs_exp_sub_exp_le {C a b : ℝ} (ha : a ≤ C) (hb : b ≤ C) :
    |Real.exp a - Real.exp b| ≤ Real.exp C * |a - b| := by
  have h := convex_Iic C |>.norm_image_sub_le_of_norm_deriv_le (f := Real.exp)
    (fun _ _ ↦ Real.differentiableAt_exp)
    (fun ξ hξ ↦ by
      rw [Real.norm_eq_abs, Real.deriv_exp, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr hξ) hb ha
  simpa [Real.norm_eq_abs] using h

private lemma isDiffSolOn_diff_v_le {T ε μ M B L : ℝ} (hT : 0 < T) (hM0 : 0 ≤ M)
    (hLpos : 0 < L) {u₀ v₀ : ℝ → ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ → ℝ}
    (h₁ : IsDiffSolOn T ε μ u₀ v₀ u₁ v₁) (h₂ : IsDiffSolOn T ε μ u₀ v₀ u₂ v₂)
    (hbd : ∀ t ∈ Icc 0 T, ∀ x, |u₁ t x| ≤ M ∧ |v₁ t x| ≤ M ∧ |u₂ t x| ≤ M ∧ |v₂ t x| ≤ M)
    (k : ℕ) (hk : ∀ t ∈ Icc 0 T, ∀ x, |u₁ t x - u₂ t x| ≤ B * (L * t) ^ k / (k.factorial : ℝ)) :
    ∀ t ∈ Icc 0 T, ∀ x,
      |v₁ t x - v₂ t x| ≤ (M * Real.exp (M * T) * B / L) * (L * t) ^ (k + 1) /
        ((k + 1).factorial : ℝ) := by
  intro t ht x
  have hv1 := isDiffSolOn_v_eq_mul_exp_neg_integral h₁ ht x
  have hv2 := isDiffSolOn_v_eq_mul_exp_neg_integral h₂ ht x
  have hv0_bd : |v₀ x| ≤ M := by
    rw [← (h₁.2.2.1 x).2]
    exact (hbd 0 ⟨le_rfl, hT.le⟩ x).2.1
  have hu1c : ContinuousOn (fun s ↦ u₁ s x) (Icc 0 t) :=
    h₁.1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, mem_univ x⟩
  have hu2c : ContinuousOn (fun s ↦ u₂ s x) (Icc 0 t) :=
    h₂.1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs ↦ ⟨⟨hs.1, hs.2.trans ht.2⟩, mem_univ x⟩
  have hu1i : IntervalIntegrable (fun s ↦ u₁ s x) volume 0 t := hu1c.intervalIntegrable_of_Icc ht.1
  have hu2i : IntervalIntegrable (fun s ↦ u₂ s x) volume 0 t := hu2c.intervalIntegrable_of_Icc ht.1
  have hI_bd : ∀ (u : ℝ → ℝ → ℝ), (∀ s ∈ Icc 0 T, |u s x| ≤ M) →
      -(∫ s in (0 : ℝ)..t, u s x) ≤ M * T := fun u hu ↦ by
    have h1 : ‖∫ s in (0 : ℝ)..t, u s x‖ ≤ M * |t - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        exact hu s ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h1
    exact (neg_le_abs _).trans (h1.trans (mul_le_mul_of_nonneg_left ht.2 hM0))
  have hexp_diff := abs_exp_sub_exp_le
    (hI_bd u₁ (fun s hs ↦ (hbd s hs x).1)) (hI_bd u₂ (fun s hs ↦ (hbd s hs x).2.2.1))
  have hI_diff : |(∫ s in (0 : ℝ)..t, u₁ s x) - (∫ s in (0 : ℝ)..t, u₂ s x)| ≤
      (B / L) * (L * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    rw [← intervalIntegral.integral_sub hu1i hu2i, ← Real.norm_eq_abs]
    have hmono : (∫ s in (0 : ℝ)..t, ‖u₁ s x - u₂ s x‖) ≤
        ∫ s in (0 : ℝ)..t, B * (L * s) ^ k / (k.factorial : ℝ) := by
      refine intervalIntegral.integral_mono_on ht.1 (hu1i.sub hu2i).norm
        (Continuous.intervalIntegrable (by fun_prop) 0 t) fun s hs ↦ ?_
      simpa only [Real.norm_eq_abs] using hk s ⟨hs.1, hs.2.trans ht.2⟩ x
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans (hmono.trans_eq ?_)
    have hfac : ∀ s : ℝ, B * (L * s) ^ k / (k.factorial : ℝ) =
        (B / L) * (L * ((L * s) ^ k / (k.factorial : ℝ))) := fun s ↦ by
      field_simp [hLpos.ne']
    rw [intervalIntegral.integral_congr (fun s _ ↦ hfac s), intervalIntegral.integral_const_mul,
      integral_pow_div_factorial hLpos.ne' k t]
    ring
  rw [hv1, hv2, ← mul_sub, abs_mul]
  have hneg_sub : |-(∫ s in (0 : ℝ)..t, u₁ s x) - -(∫ s in (0 : ℝ)..t, u₂ s x)| =
      |(∫ s in (0 : ℝ)..t, u₁ s x) - (∫ s in (0 : ℝ)..t, u₂ s x)| := by
    rw [show -(∫ s in (0 : ℝ)..t, u₁ s x) - -(∫ s in (0 : ℝ)..t, u₂ s x) =
      -((∫ s in (0 : ℝ)..t, u₁ s x) - (∫ s in (0 : ℝ)..t, u₂ s x)) by ring, abs_neg]
  rw [hneg_sub] at hexp_diff
  calc |v₀ x| * |Real.exp (-∫ s in (0 : ℝ)..t, u₁ s x) -
          Real.exp (-∫ s in (0 : ℝ)..t, u₂ s x)|
      ≤ M * (Real.exp (M * T) *
          |(∫ s in (0 : ℝ)..t, u₁ s x) - (∫ s in (0 : ℝ)..t, u₂ s x)|) :=
        mul_le_mul hv0_bd hexp_diff (abs_nonneg _) hM0
    _ ≤ M * (Real.exp (M * T) * ((B / L) * (L * t) ^ (k + 1) / ((k + 1).factorial : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI_diff (Real.exp_pos _).le) hM0
    _ = (M * Real.exp (M * T) * B / L) * (L * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by ring

private lemma eq_of_isDiffSolOn_step {T ε μ M B L : ℝ} (hε : 0 < ε) (hM0 : 0 ≤ M) (hB0 : 0 ≤ B)
    (hLpos : 0 < L)
    (hL_sq : Real.exp (ε⁻¹ * (M + |μ|) * T) * ε⁻¹ * M * (M * Real.exp (M * T)) ≤ L ^ 2)
    {u₀ v₀ : ℝ → ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ → ℝ}
    (h₁ : IsDiffSolOn T ε μ u₀ v₀ u₁ v₁) (h₂ : IsDiffSolOn T ε μ u₀ v₀ u₂ v₂)
    (hbd : ∀ t ∈ Icc 0 T, ∀ x, |u₁ t x| ≤ M ∧ |v₁ t x| ≤ M ∧ |u₂ t x| ≤ M ∧ |v₂ t x| ≤ M)
    (n : ℕ)
    (hv_bd : ∀ t ∈ Icc 0 T, ∀ x, |v₁ t x - v₂ t x| ≤
      (M * Real.exp (M * T) * B / L) * (L * t) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) :
    ∀ t ∈ Icc 0 T, ∀ x, |u₁ t x - u₂ t x| ≤ B * (L * t) ^ (2 * (n + 1)) /
      ((2 * (n + 1)).factorial : ℝ) := by
  set Mv : ℝ := M * Real.exp (M * T)
  set γ : ℝ := ε⁻¹ * (M + |μ|)
  have hγ0 : 0 ≤ γ := by positivity
  set A : ℝ := ε⁻¹ * M * Mv * B / L ^ 2
  let Ψ : ℝ → ℝ → ℝ := fun t _ ↦
    Real.exp (γ * t) * (A * (L * t) ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ))
  have hΨ_cont : ContinuousOn (Function.uncurry Ψ) (Icc 0 T ×ˢ univ) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦
      Real.exp (γ * p.1) * (A * (L * p.1) ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ))) _
    exact (by fun_prop : Continuous _).continuousOn
  have hΨ_nonneg : ∀ t ∈ Icc 0 T, ∀ x, 0 ≤ Ψ t x := fun t ht _ ↦ by
    dsimp only [Ψ]
    have hlt : 0 ≤ L * t := mul_nonneg hLpos.le ht.1
    have hA0 : 0 ≤ A := by positivity
    positivity
  have hΨ_deriv : ∀ t ∈ Ioo 0 T, ∀ x,
      HasDerivAt (fun s ↦ Ψ s x)
        (γ * Ψ t x + Real.exp (γ * t) *
          (A * L * (L * t) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))) t := fun t _ x ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (γ * s)) (γ * Real.exp (γ * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul γ).exp
    have h2 : HasDerivAt
        (fun s : ℝ ↦ A * (L * s) ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ))
        (A * L * (L * t) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) t := by
      have hp := ((((hasDerivAt_id t).const_mul L).pow (2 * n + 2)).const_mul A).div_const
        ((2 * n + 2).factorial : ℝ)
      refine hp.congr_deriv ?_
      rw [show 2 * n + 2 = (2 * n + 1) + 1 by ring, Nat.factorial_succ, id_eq]
      push_cast
      field_simp
    refine (h1.mul h2).congr_deriv ?_
    dsimp only [Ψ]
    ring
  have hcmp_aux : ∀ sg : ℝ, sg = 1 ∨ sg = -1 →
      ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, sg * (u₁ t x - u₂ t x) ≤ Ψ t x := by
    intro sg hsg
    refine le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
      (a := fun _ _ ↦ ε) (b := fun _ _ ↦ 0) (c := fun t x ↦ ε⁻¹ * (v₁ t x - μ))
      (u := fun t x ↦ sg * (u₁ t x - u₂ t x)) (v := Ψ) (T := T) (Lam := ε) (β := 0) (γ := γ)
      (fun _ _ _ ↦ hε.le)
      (fun _ _ x ↦ le_mul_of_one_le_right hε.le (by linarith [sq_nonneg x]))
      (fun _ _ _ ↦ by simp)
      (fun t ht x ↦ mul_le_mul_of_nonneg_left
        (by linarith [(abs_le.mp (hbd t (Ioo_subset_Icc_self ht) x).2.1).2, neg_abs_le μ])
        (inv_nonneg.mpr hε.le))
      (continuousOn_const.mul (h₁.1.sub h₂.1)) hΨ_cont
      ⟨2 * M, by
        rintro _ ⟨⟨t, x⟩, ht, rfl⟩
        simp only [Function.uncurry_apply_pair, Pi.sub_apply]
        have h1 : sg * (u₁ t x - u₂ t x) ≤ |u₁ t x - u₂ t x| := by
          rcases hsg with rfl | rfl
          · rw [one_mul]; exact le_abs_self _
          · rw [neg_one_mul]; exact neg_le_abs _
        have h2 : |u₁ t x - u₂ t x| ≤ 2 * M :=
          (abs_sub _ _).trans (by linarith [(hbd t ht.1 x).1, (hbd t ht.1 x).2.2.1])
        linarith [hΨ_nonneg t ht.1 x]⟩
      (fun t ht x ↦ ((h₁.2.2.2.2 t ht x).2.1.sub (h₂.2.2.2.2 t ht x).2.1).const_smul sg)
      (fun _ _ _ ↦ contDiffAt_const)
      (fun t ht x ↦ ((h₁.2.2.2.2 t ht x).1.sub (h₂.2.2.2.2 t ht x).1).const_mul sg)
      (fun t ht x ↦ (hΨ_deriv t ht x).differentiableAt)
      (fun t ht x ↦ ?_)
      (fun x ↦ by simp [(h₁.2.2.1 x).1, (h₂.2.2.1 x).1, Ψ])
    have htcc : t ∈ Icc 0 T := Ioo_subset_Icc_self ht
    have hdt_w : deriv (fun s ↦ sg * (u₁ s x - u₂ s x)) t =
        sg * (deriv (fun s ↦ u₁ s x) t - deriv (fun s ↦ u₂ s x) t) :=
      (((h₁.2.2.2.2 t ht x).1.hasDerivAt.sub
        (h₂.2.2.2.2 t ht x).1.hasDerivAt).const_mul sg).deriv
    have hdx2_w : deriv (deriv (fun y ↦ sg * (u₁ t y - u₂ t y))) x =
        sg * (deriv (deriv (u₁ t)) x - deriv (deriv (u₂ t)) x) := by
      rw [← iteratedDeriv_one, ← iteratedDeriv_succ', ← laplacian_eq_iteratedDeriv_real]
      have hsub_cd : ContDiffAt ℝ 2 (u₁ t - u₂ t) x :=
        (h₁.2.2.2.2 t ht x).2.1.sub (h₂.2.2.2.2 t ht x).2.1
      change Δ (sg • (u₁ t - u₂ t)) x = _
      rw [laplacian_smul sg hsub_cd,
        (h₁.2.2.2.2 t ht x).2.1.laplacian_sub (h₂.2.2.2.2 t ht x).2.1]
      simp only [laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_zero,
        smul_eq_mul]
    have hΨ0 : deriv (fun s ↦ Ψ s x) t -
        (ε * deriv (deriv (Ψ t)) x + 0 * deriv (Ψ t) x + ε⁻¹ * (v₁ t x - μ) * Ψ t x) =
        (γ - ε⁻¹ * (v₁ t x - μ)) * Ψ t x + Real.exp (γ * t) *
          (A * L * (L * t) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) := by
      have hdz : deriv (Ψ t) x = 0 := by change deriv (fun _ : ℝ ↦ Ψ t x) x = 0; simp
      have hdzz : deriv (deriv (Ψ t)) x = 0 := by
        have hfun : deriv (Ψ t) = fun _ ↦ 0 := funext fun y ↦ by
          change deriv (fun _ : ℝ ↦ Ψ t y) y = 0; simp
        rw [hfun]; simp
      rw [(hΨ_deriv t ht x).deriv, hdz, hdzz]
      ring
    have hw_op : sg * (deriv (fun s ↦ u₁ s x) t - deriv (fun s ↦ u₂ s x) t) -
        (ε * (sg * (deriv (deriv (u₁ t)) x - deriv (deriv (u₂ t)) x)) +
          0 * deriv (fun y ↦ sg * (u₁ t y - u₂ t y)) x +
          ε⁻¹ * (v₁ t x - μ) * (sg * (u₁ t x - u₂ t x))) =
        sg * (ε⁻¹ * u₂ t x * (v₁ t x - v₂ t x)) := by
      have hpde1 := (h₁.2.2.2.2 t ht x).2.2.2.2.1
      have hpde2 := (h₂.2.2.2.2 t ht x).2.2.2.2.1
      linear_combination sg * hpde1 - sg * hpde2
    rw [hdt_w, hdx2_w]
    change sg * (deriv (fun s ↦ u₁ s x) t - deriv (fun s ↦ u₂ s x) t) -
        (ε * (sg * (deriv (deriv (u₁ t)) x - deriv (deriv (u₂ t)) x)) +
          0 * deriv (fun y ↦ sg * (u₁ t y - u₂ t y)) x +
          ε⁻¹ * (v₁ t x - μ) * (sg * (u₁ t x - u₂ t x))) ≤
        deriv (fun s ↦ Ψ s x) t -
          (ε * deriv (deriv (Ψ t)) x + 0 * deriv (Ψ t) x + ε⁻¹ * (v₁ t x - μ) * Ψ t x)
    rw [hΨ0, hw_op]
    have hc_le : ε⁻¹ * (v₁ t x - μ) ≤ γ := mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp (hbd t htcc x).2.1).2, neg_abs_le μ]) (inv_nonneg.mpr hε.le)
    have hΨ_nonneg' : 0 ≤ (γ - ε⁻¹ * (v₁ t x - μ)) * Ψ t x :=
      mul_nonneg (sub_nonneg.mpr hc_le) (hΨ_nonneg t htcc x)
    have hexp_ge : 1 ≤ Real.exp (γ * t) := Real.one_le_exp (mul_nonneg hγ0 htcc.1)
    have hrem_bd : sg * (ε⁻¹ * u₂ t x * (v₁ t x - v₂ t x)) ≤
        A * L * (L * t) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
      have h1 : sg * (ε⁻¹ * u₂ t x * (v₁ t x - v₂ t x)) ≤
          |ε⁻¹ * u₂ t x * (v₁ t x - v₂ t x)| := by
        rcases hsg with rfl | rfl
        · rw [one_mul]; exact le_abs_self _
        · rw [neg_one_mul]; exact neg_le_abs _
      refine h1.trans ?_
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε)]
      calc ε⁻¹ * |u₂ t x| * |v₁ t x - v₂ t x|
          ≤ ε⁻¹ * M * ((Mv * B / L) * (L * t) ^ (2 * n + 1) /
              ((2 * n + 1).factorial : ℝ)) := by
            gcongr
            · exact (hbd t htcc x).2.2.1
            · exact hv_bd t htcc x
        _ = A * L * (L * t) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
            dsimp only [A, Mv]; field_simp [hLpos.ne']
    have hA0 : 0 ≤ A := by positivity
    have hrhs_nn : 0 ≤ A * L * (L * t) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) := by
      have hlt : 0 ≤ L * t := mul_nonneg hLpos.le htcc.1
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hexp_ge hrhs_nn]
  intro t ht x
  have hpos_le := hcmp_aux 1 (Or.inl rfl) ht x
  have hneg_le := hcmp_aux (-1) (Or.inr rfl) ht x
  have h_abs : |u₁ t x - u₂ t x| ≤ Ψ t x := abs_le.mpr ⟨by linarith, by linarith⟩
  refine h_abs.trans ?_
  dsimp only [Ψ, A]
  have hexp_le : Real.exp (γ * t) ≤ Real.exp (γ * T) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hγ0)
  have hfac_le : Real.exp (γ * t) * (ε⁻¹ * M * Mv / L ^ 2) ≤ 1 := by
    rw [← div_le_one (by positivity : 0 < L ^ 2)] at hL_sq
    calc Real.exp (γ * t) * (ε⁻¹ * M * Mv / L ^ 2)
        ≤ Real.exp (γ * T) * (ε⁻¹ * M * Mv / L ^ 2) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = Real.exp (γ * T) * ε⁻¹ * M * Mv / L ^ 2 := by ring
      _ ≤ 1 := hL_sq
  have hpow_nn : 0 ≤ B * (L * t) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := by
    have hlt : 0 ≤ L * t := mul_nonneg hLpos.le ht.1
    positivity
  calc Real.exp (γ * t) * (ε⁻¹ * M * Mv * B / L ^ 2 *
          (L * t) ^ (2 * n + 2) / ((2 * n + 2).factorial : ℝ))
      = (Real.exp (γ * t) * (ε⁻¹ * M * Mv / L ^ 2)) *
          (B * (L * t) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)) := by
        rw [show 2 * (n + 1) = 2 * n + 2 by ring]; ring
    _ ≤ 1 * (B * (L * t) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right hfac_le hpow_nn
    _ = B * (L * t) ^ (2 * (n + 1)) / ((2 * (n + 1)).factorial : ℝ) := one_mul _

/-- Slab-level uniqueness: two `IsDiffSolOn` solutions with `0 < T`, `0 < ε`, and matching initial
data agree everywhere on `[0, T] × ℝ`. -/
theorem eq_of_isDiffSolOn {T ε μ : ℝ} (hT : 0 < T) (hε : 0 < ε)
    {u₀ v₀ : ℝ → ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ → ℝ}
    (h₁ : IsDiffSolOn T ε μ u₀ v₀ u₁ v₁) (h₂ : IsDiffSolOn T ε μ u₀ v₀ u₂ v₂) :
    ∀ t ∈ Icc 0 T, ∀ x, u₁ t x = u₂ t x ∧ v₁ t x = v₂ t x := by
  obtain ⟨M₁, hM₁⟩ := h₁.2.2.2.1
  obtain ⟨M₂, hM₂⟩ := h₂.2.2.2.1
  set M : ℝ := max (max M₁ M₂) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hbd : ∀ t ∈ Icc 0 T, ∀ x,
      |u₁ t x| ≤ M ∧ |v₁ t x| ≤ M ∧ |u₂ t x| ≤ M ∧ |v₂ t x| ≤ M := fun t ht x ↦
    ⟨(hM₁ t ht x).1.trans ((le_max_left _ _).trans (le_max_left _ _)),
     (hM₁ t ht x).2.trans ((le_max_left _ _).trans (le_max_left _ _)),
     (hM₂ t ht x).1.trans ((le_max_right _ _).trans (le_max_left _ _)),
     (hM₂ t ht x).2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  set B : ℝ := 2 * M
  have hB0 : 0 ≤ B := by positivity
  set L : ℝ := Real.sqrt (Real.exp (ε⁻¹ * (M + |μ|) * T) * ε⁻¹ * M * (M * Real.exp (M * T))) + 1
  have hLpos : 0 < L := by positivity
  have hL_sq : Real.exp (ε⁻¹ * (M + |μ|) * T) * ε⁻¹ * M * (M * Real.exp (M * T)) ≤ L ^ 2 := by
    have hr : 0 ≤ Real.exp (ε⁻¹ * (M + |μ|) * T) * ε⁻¹ * M * (M * Real.exp (M * T)) := by
      positivity
    nlinarith [Real.sq_sqrt hr,
      Real.sqrt_nonneg (Real.exp (ε⁻¹ * (M + |μ|) * T) * ε⁻¹ * M * (M * Real.exp (M * T)))]
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc 0 T, ∀ x,
      |u₁ t x - u₂ t x| ≤ B * (L * t) ^ (2 * n) / ((2 * n).factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t ht x
      simp only [mul_zero, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
      exact (abs_sub _ _).trans (by linarith [(hbd t ht x).1, (hbd t ht x).2.2.1])
    | succ n ih =>
      exact eq_of_isDiffSolOn_step hε hM0 hB0 hLpos hL_sq h₁ h₂ hbd n
        (isDiffSolOn_diff_v_le hT hM0 hLpos h₁ h₂ hbd (2 * n) ih)
  have h2mul : StrictMono (fun n : ℕ ↦ 2 * n) := fun a b hab ↦ by dsimp only; omega
  have hzero : ∀ s ∈ Icc 0 T, ∀ x, u₁ s x = u₂ s x := fun s hs x ↦ by
    have htend : Tendsto (fun n : ℕ ↦ B * (L * s) ^ (2 * n) / ((2 * n).factorial : ℝ))
        atTop (𝓝 0) := by
      have hbase := (Real.summable_pow_div_factorial (L * s)).tendsto_atTop_zero
      have hsub := (hbase.comp h2mul.tendsto_atTop).const_mul B
      simpa only [Function.comp_apply, mul_zero, mul_div_assoc] using hsub
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (ge_of_tendsto htend
      (Eventually.of_forall fun n ↦ hiter n s hs x)))
  intro t ht x
  refine ⟨hzero t ht x, ?_⟩
  rw [isDiffSolOn_v_eq_mul_exp_neg_integral h₁ ht x,
    isDiffSolOn_v_eq_mul_exp_neg_integral h₂ ht x]
  have hint_eq : (∫ s in (0 : ℝ)..t, u₁ s x) = ∫ s in (0 : ℝ)..t, u₂ s x :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le ht.1] at hs; exact hzero s ⟨hs.1, hs.2.trans ht.2⟩ x
  rw [hint_eq]

/-- **Global classical uniqueness (`eq_of_isDiffSol`)**: if `0 < ε` and `(u₁, v₁)` and `(u₂, v₂)`
are both `IsDiffSol ε μ u₀ v₀`, then `u₁ t x = u₂ t x` and `v₁ t x = v₂ t x` for all `t ≥ 0` and
all `x ∈ ℝ`. -/
theorem eq_of_isDiffSol {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u₁ v₁ u₂ v₂ : ℝ → ℝ → ℝ} (hε : 0 < ε)
    (h₁ : IsDiffSol ε μ u₀ v₀ u₁ v₁) (h₂ : IsDiffSol ε μ u₀ v₀ u₂ v₂) :
    ∀ t ≥ 0, ∀ x, u₁ t x = u₂ t x ∧ v₁ t x = v₂ t x := fun t ht x ↦
  eq_of_isDiffSolOn (by linarith : 0 < t + 1) hε
    (h₁.isDiffSolOn (by linarith : 0 < t + 1))
    (h₂.isDiffSolOn (by linarith : 0 < t + 1)) t ⟨ht, by linarith⟩ x

/-- Exponential upper bound `u t x ≤ Mu * exp (max (Mv - μ) 0 * t / ε)` for any classical
solution `IsDiffSol` with `0 < ε`, `0 ≤ u₀ ≤ Mu`, and `0 ≤ v₀ ≤ Mv`. -/
lemma IsDiffSol.u_le_mul_exp {ε μ Mu Mv : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) (hε : 0 < ε) (hu₀_nn : ∀ x, 0 ≤ u₀ x)
    (hu₀_le : ∀ x, u₀ x ≤ Mu) (hv₀_nn : ∀ x, 0 ≤ v₀ x) (hv₀_le : ∀ x, v₀ x ≤ Mv) :
    ∀ t ≥ 0, ∀ x, u t x ≤ Mu * Real.exp (max (Mv - μ) 0 * t / ε) := by
  intro t ht x
  set T : ℝ := t + 1
  have hT : 0 < T := by linarith
  have hMu0 : 0 ≤ Mu := (hu₀_nn 0).trans (hu₀_le 0)
  set γ : ℝ := max (Mv - μ) 0 / ε
  let W : ℝ → ℝ → ℝ := fun s _ ↦ Mu * Real.exp (γ * s)
  obtain ⟨M, hM⟩ := h.exists_bound hT
  have hW_deriv : ∀ s ∈ Ioo 0 T, ∀ y, HasDerivAt (fun r ↦ W r y) (γ * W s y) s := by
    intro s _ y
    have hd := (((hasDerivAt_id s).const_mul γ).exp).const_mul Mu
    refine hd.congr_deriv ?_
    dsimp only [W]; simp only [id_eq]; ring
  have hcmp := le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
    (a := fun _ _ ↦ ε) (b := fun _ _ ↦ 0) (c := fun _ _ ↦ γ)
    (u := u) (v := W) (T := T) (Lam := ε) (β := 0) (γ := γ)
    (fun _ _ _ ↦ hε.le)
    (fun _ _ y ↦ le_mul_of_one_le_right hε.le (by linarith [sq_nonneg y]))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ le_rfl)
    (h.continuousOn_u.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
    ((by fun_prop : Continuous fun p : ℝ × ℝ ↦ Mu * Real.exp (γ * p.1)).continuousOn)
    ⟨M, by
      rintro _ ⟨⟨s, y⟩, hs, rfl⟩
      simp only [Function.uncurry_apply_pair, Pi.sub_apply]
      have hW0 : 0 ≤ W s y := by dsimp only [W]; positivity
      linarith [(abs_le.mp (hM s hs.1 y).1).2]⟩
    (fun s hs y ↦ h.contDiffAt_u_x hs.1 y) (fun _ _ _ ↦ contDiffAt_const)
    (fun s hs y ↦ h.differentiableAt_u_t hs.1 y)
    (fun s hs y ↦ (hW_deriv s hs y).differentiableAt)
    (fun s hs y ↦ by
      have hpde := h.u_pde hs.1 y
      have hu_nn : 0 ≤ u s y := h.nonneg_u hε hu₀_nn s hs.1.le y
      have hv_le : v s y ≤ Mv := (h.v_le_v_zero hε hu₀_nn hv₀_nn s hs.1.le y).trans (hv₀_le y)
      have h_rhs : ε⁻¹ * u s y * (v s y - μ) ≤ γ * u s y := by
        have h1 : v s y - μ ≤ max (Mv - μ) 0 := (sub_le_sub_right hv_le μ).trans (le_max_left _ _)
        calc ε⁻¹ * u s y * (v s y - μ) = (v s y - μ) / ε * u s y := by ring
          _ ≤ max (Mv - μ) 0 / ε * u s y :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 hε.le) hu_nn
      have hdz : deriv (W s) y = 0 := by change deriv (fun _ : ℝ ↦ W s y) y = 0; simp
      have hdzz : deriv (deriv (W s)) y = 0 := by
        have hf : deriv (W s) = fun _ ↦ 0 := funext fun z ↦ by
          change deriv (fun _ : ℝ ↦ W s z) z = 0; simp
        rw [hf]; simp
      rw [(hW_deriv s hs y).deriv, hdz, hdzz]
      linarith)
    (fun y ↦ by simp only [W, mul_zero, Real.exp_zero, mul_one, h.u_zero y]; exact hu₀_le y)
  simpa [W, γ, mul_comm, mul_div_assoc] using hcmp ⟨ht, by linarith⟩ x

/-- Strict positivity of cell density `u` for any classical solution `IsDiffSol` with `0 < ε` and
strictly positive continuous initial density `0 < u₀`. -/
lemma IsDiffSol.pos_u {ε μ : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}
    (h : IsDiffSol ε μ u₀ v₀ u v) (hε : 0 < ε) (hu₀ : ∀ x, 0 < u₀ x) :
    ∀ t ≥ 0, ∀ x, 0 < u t x := by
  intro t ht x
  rcases ht.eq_or_lt with rfl | ht_pos
  · rw [h.u_zero x]; exact hu₀ x
  have hu₀_cont : Continuous u₀ := by
    have h0 : ContinuousOn (fun y : ℝ ↦ u 0 y) univ :=
      h.continuousOn_u.comp (f := fun y : ℝ ↦ ((0 : ℝ), y))
        (continuous_const.prodMk continuous_id).continuousOn fun y _ ↦ ⟨le_rfl, mem_univ y⟩
    rw [continuousOn_univ] at h0
    exact h0.congr fun y ↦ h.u_zero y
  obtain ⟨y₀, -, hy₀_min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (by linarith : x - 1 ≤ x + 1)) hu₀_cont.continuousOn
  set c₀ : ℝ := u₀ y₀
  have hc₀ : 0 < c₀ := hu₀ y₀
  let φ : ℝ → ℝ := fun y ↦ c₀ * max 0 (1 - |y - x|)
  have hφ_cont : Continuous φ := by dsimp only [φ]; fun_prop
  have hφ_nn : ∀ y, 0 ≤ φ y := fun y ↦ mul_nonneg hc₀.le (le_max_left _ _)
  have hφ_le_c0 : ∀ y, φ y ≤ c₀ := fun y ↦
    mul_le_of_le_one_right hc₀.le (max_le zero_le_one (by linarith [abs_nonneg (y - x)]))
  have hφ_bd : ∀ y, ‖φ y‖ ≤ c₀ := fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hφ_nn y)]; exact hφ_le_c0 y
  have hφ_le_u₀ : ∀ y, φ y ≤ u₀ y := fun y ↦ by
    by_cases hy : y ∈ Icc (x - 1) (x + 1)
    · exact (hφ_le_c0 y).trans (hy₀_min hy)
    · have h1 : 1 - |y - x| ≤ 0 := by
        rw [mem_Icc, not_and_or, not_le, not_le] at hy
        rcases hy with hy | hy
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith)]; linarith
      simp only [φ, max_eq_left h1, mul_zero]; exact (hu₀ y).le
  set T : ℝ := t + 1
  have hT : 0 < T := by linarith
  obtain ⟨M, hM⟩ := h.exists_bound hT
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 ⟨le_rfl, hT.le⟩ 0).1
  set γ : ℝ := ε⁻¹ * (M + |μ|)
  have hγ0 : 0 ≤ γ := by positivity
  let W : ℝ → ℝ → ℝ := fun s y ↦ Real.exp (-γ * s) * heatCauchyPotential φ (ε * s) y
  have hW_nn : ∀ s y, 0 ≤ W s y := fun s y ↦ mul_nonneg (Real.exp_pos _).le <| by
    rw [heatCauchyPotential_def]
    exact integral_nonneg fun z ↦ mul_nonneg (heatKernel_pos one_pos z).le (hφ_nn _)
  have hW_bd : ∀ s ∈ Icc 0 T, ∀ y, |W s y| ≤ c₀ := fun s hs y ↦ by
    rw [abs_of_nonneg (hW_nn s y)]
    have hc_le : heatCauchyPotential φ (ε * s) y ≤ c₀ := (le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using norm_heatCauchyPotential_le hφ_bd _ _)
    have hcp_nn : 0 ≤ heatCauchyPotential φ (ε * s) y := by
      rw [heatCauchyPotential_def]
      exact integral_nonneg fun z ↦ mul_nonneg (heatKernel_pos one_pos z).le (hφ_nn _)
    have hexp : Real.exp (-γ * s) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hγ0) hs.1)
    exact (mul_le_mul hexp hc_le hcp_nn zero_le_one).trans_eq (one_mul c₀)
  have hW_deriv : ∀ s ∈ Ioo 0 T, ∀ y,
      HasDerivAt (fun r ↦ W r y) (ε * deriv (deriv (W s)) y - γ * W s y) s := by
    intro s hs y
    have hεs : 0 < ε * s := mul_pos hε hs.1
    have hcp : HasDerivAt (fun r ↦ heatCauchyPotential φ (ε * r) y)
        (ε * Δ (heatCauchyPotential φ (ε * s)) y) s := by
      have hc := (hasDerivAt_heatCauchyPotential_of_ae_norm_le
        (ae_of_all _ hφ_bd) hεs y).comp s
        ((hasDerivAt_id s).const_mul ε)
      simpa [Function.comp_def, mul_comm, mul_one] using hc
    have hexp : HasDerivAt (fun r ↦ Real.exp (-γ * r)) (-γ * Real.exp (-γ * s)) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-γ)).exp
    have hcd_cp : ContDiffAt ℝ 2 (heatCauchyPotential φ (ε * s)) y := by
      rw [heatCauchyPotential_eq_convolution_fun φ hεs]
      exact ((contDiff_heatKernel_convolution hεs
        (ae_of_all _ hφ_bd)).of_le (by simp)).contDiffAt
    refine (hexp.mul hcp).congr_deriv ?_
    have hlap : Δ (W s) y = Real.exp (-γ * s) * Δ (heatCauchyPotential φ (ε * s)) y := by
      change Δ (Real.exp (-γ * s) • heatCauchyPotential φ (ε * s)) y = _
      rw [laplacian_smul (Real.exp (-γ * s)) hcd_cp]
      rfl
    rw [laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one,
      laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one] at hlap
    rw [hlap, laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_one]
    dsimp only [W]
    ring
  have hcmp := le_of_deriv_sub_mul_deriv_deriv_add_mul_deriv_add_mul_le_of_le_initial
    (a := fun _ _ ↦ ε) (b := fun _ _ ↦ 0) (c := fun _ _ ↦ -γ)
    (u := W) (v := u) (T := T) (Lam := ε) (β := 0) (γ := -γ)
    (fun _ _ _ ↦ hε.le)
    (fun _ _ y ↦ le_mul_of_one_le_right hε.le (by linarith [sq_nonneg y]))
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ le_rfl)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul
      ((continuous_heatCauchyPotential hφ_cont hφ_bd).comp
        ((continuous_const.mul continuous_fst).prodMk continuous_snd))).continuousOn)
    (h.continuousOn_u.mono (prod_mono Icc_subset_Ici_self Subset.rfl))
    ⟨c₀ + M, by
      rintro _ ⟨⟨s, y⟩, hs, rfl⟩
      simp only [Function.uncurry_apply_pair, Pi.sub_apply]
      linarith [(abs_le.mp (hW_bd s hs.1 y)).2, (abs_le.mp (hM s hs.1 y).1).1]⟩
    (fun s hs y ↦ by
      have hεs : 0 < ε * s := mul_pos hε hs.1
      rw [show W s = Real.exp (-γ * s) • heatCauchyPotential φ (ε * s) from rfl]
      refine contDiffAt_const.smul ?_
      rw [heatCauchyPotential_eq_convolution_fun φ hεs]
      exact ((contDiff_heatKernel_convolution hεs
        (ae_of_all _ hφ_bd)).of_le (by simp)).contDiffAt)
    (fun s hs y ↦ h.contDiffAt_u_x hs.1 y)
    (fun s hs y ↦ (hW_deriv s hs y).differentiableAt)
    (fun s hs y ↦ h.differentiableAt_u_t hs.1 y)
    (fun s hs y ↦ by
      rw [(hW_deriv s hs y).deriv]
      have hpde := h.u_pde hs.1 y
      have hu_nn : 0 ≤ u s y := h.nonneg_u hε (fun z ↦ (hu₀ z).le) s hs.1.le y
      have hv_ge : -γ ≤ ε⁻¹ * (v s y - μ) := by
        have h1 : -(M + |μ|) ≤ v s y - μ := by
          linarith [(abs_le.mp (hM s (Ioo_subset_Icc_self hs) y).2).1, le_abs_self μ]
        calc -γ = ε⁻¹ * -(M + |μ|) := by dsimp only [γ]; ring
          _ ≤ ε⁻¹ * (v s y - μ) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
      have h1 : -γ * u s y ≤ ε⁻¹ * u s y * (v s y - μ) := by
        calc -γ * u s y ≤ (ε⁻¹ * (v s y - μ)) * u s y := mul_le_mul_of_nonneg_right hv_ge hu_nn
          _ = ε⁻¹ * u s y * (v s y - μ) := by ring
      simp only [zero_mul, add_zero]
      linarith)
    (fun y ↦ by
      simp only [W, mul_zero, Real.exp_zero, one_mul, heatCauchyPotential_zero, h.u_zero y]
      exact hφ_le_u₀ y)
  have hW_pos : 0 < W t x := by
    refine mul_pos (Real.exp_pos _) ?_
    rw [heatCauchyPotential_def]
    have hint := integrable_heatKernel_one_smul_sub_smul_of_norm_le hφ_cont hφ_bd x (√(ε * t))
    simp only [smul_eq_mul] at hint ⊢
    rw [integral_pos_iff_support_of_nonneg
      (fun z ↦ mul_nonneg (heatKernel_pos one_pos z).le (hφ_nn _)) hint]
    have hcont_int : Continuous fun z : ℝ ↦ heatKernel 1 z * φ (x - √(ε * t) * z) :=
      (contDiff_heatKernel (E := ℝ) 1 (k := 0)).continuous.mul
        (hφ_cont.comp (continuous_const.sub (continuous_const.mul continuous_id)))
    have h0_mem : (0 : ℝ) ∈ Function.support fun z : ℝ ↦
        heatKernel 1 z * φ (x - √(ε * t) * z) := by
      simp only [Function.mem_support, mul_zero, sub_zero, ne_eq, mul_eq_zero, not_or]
      refine ⟨(heatKernel_pos one_pos 0).ne', ?_⟩
      simp only [φ, sub_self, abs_zero, sub_zero, max_eq_right zero_le_one, mul_one]
      exact hc₀.ne'
    exact IsOpen.measure_pos volume (hcont_int.isOpen_support) ⟨0, h0_mem⟩
  exact hW_pos.trans_le (hcmp ⟨ht, by linarith⟩ x)


end

end Papers.arxiv_2209_00100
