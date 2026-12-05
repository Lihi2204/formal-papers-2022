module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Dos Santos, C. A. Raposo, L. G. R.
   Miranda, B. Feng, "Exponential stability for a nonlinear porous-elastic system with delay",
   arXiv:2212.03585, https://arxiv.org/abs/2212.03585, DOI: https://doi.org/10.46298/cm.10439.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic

/-!
# Energy Space and Sobolev Embeddings for the Porous-Elastic Delay System

This module sets up the canonical Sobolev and Lebesgue function spaces on `(0, 1)` and
`(0, 1) × (0, 1)`, establishes the Poincaré inequality and 1D `L^∞` / `L^{2(θ+1)}` Sobolev
embeddings on `H¹₀(0, 1)`, proves the coupled elastic quadratic identities, and equips the
phase space `ℋ = H¹₀(0, 1) × L²(0, 1) × H¹₀(0, 1) × L²(0, 1) × L²((0, 1)²)` with the
energy inner product and complete Hilbert space structure.

## Main declarations

* `H10Space`, `L2Space`, `L2SquareSpace`: canonical Sobolev and Lebesgue spaces.
* `poincare_h10`, `poincare_h10_sq`: Poincaré inequality on `H¹₀(0, 1)` with constant `1`.
* `ae_abs_h10Val_le_norm_h10Deriv`, `integral_rpow_abs_h10Val_le`: 1D Sobolev embeddings.
* `coupled_quadratic_identity`, `ux_sq_le_coupled_and_phix_sq`: coupled elastic quadratic forms.
* `PhaseState`, `energyInner`, `energyNormSq`, `EnergySpace`: energy inner product and complete
  Hilbert space structure on `ℋ`.

## Source correspondence

* `CiM-476-dos_Santos_Raposo_Miranda_Feng.tex`, Section 2:
  `\eqref{3:3}` (`PhaseState`, `EnergySpace`), `\eqref{3:5}` (`energyInner`),
  `\eqref{3:6}` (`energyNormSq`), `\eqref{3:18}` (`coupled_quadratic_identity`),
  `\eqref{3:19}` (`ux_sq_le_coupled_and_phix_sq`).
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2212_03585

/-! ### Section 1: Canonical domains, measures, and Sobolev spaces on `(0, 1)` -/

/-- The open unit interval `(0, 1)` as an open subset of `ℝ`. -/
@[expose] def unitIntervalOpen : Opens ℝ := ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩

/-- Lebesgue measure restricted to `(0, 1)`. -/
@[expose] def unitIntervalMeasure : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)

theorem unitIntervalMeasure_def : unitIntervalMeasure = volume.restrict (Ioo (0 : ℝ) 1) := rfl

/-- Product Lebesgue measure on `(0, 1) × (0, 1)`. -/
@[expose] def unitSquareMeasure : Measure (ℝ × ℝ) := unitIntervalMeasure.prod unitIntervalMeasure

theorem unitSquareMeasure_def :
    unitSquareMeasure = unitIntervalMeasure.prod unitIntervalMeasure := rfl

/-- The Sobolev space `H¹₀(0, 1) = W^{1,2}_0(0, 1)`. -/
abbrev H10Space : Type := TauCeti.W1p0 volume unitIntervalOpen 2

/-- The Lebesgue space `L²(0, 1)`. -/
abbrev L2Space : Type := Lp ℝ 2 unitIntervalMeasure

/-- The product Lebesgue space `L²((0, 1) × (0, 1))`. -/
abbrev L2SquareSpace : Type := Lp ℝ 2 unitSquareMeasure

private instance instIsFiniteMeasureUnitInterval : IsFiniteMeasure unitIntervalMeasure := by
  rw [unitIntervalMeasure]
  exact Real.isFiniteMeasure_restrict_Ioo 0 1

/-- The `L²(0, 1)` value representative of an element of `H¹₀(0, 1)`. -/
@[expose] def h10Val (u : H10Space) : L2Space :=
  TauCeti.W1p.value (u : TauCeti.W1p volume unitIntervalOpen 2)

/-- The `L²(0, 1)` weak first derivative of an element of `H¹₀(0, 1)`. -/
@[expose] def h10Deriv (u : H10Space) : L2Space :=
  TauCeti.W1p.gradient (u : TauCeti.W1p volume unitIntervalOpen 2)

@[simp]
theorem h10Val_zero : h10Val 0 = 0 := by
  change TauCeti.W1p.value (0 : TauCeti.W1p volume unitIntervalOpen 2) = 0
  rw [← TauCeti.W1p.valueL_apply]
  exact map_zero _

@[simp]
theorem h10Deriv_zero : h10Deriv 0 = 0 := by
  change TauCeti.W1p.gradient (0 : TauCeti.W1p volume unitIntervalOpen 2) = 0
  rw [← TauCeti.W1p.gradientL_apply]
  exact map_zero _

@[simp]
theorem h10Val_add (u v : H10Space) : h10Val (u + v) = h10Val u + h10Val v := by
  change TauCeti.W1p.value
      ((u : TauCeti.W1p volume unitIntervalOpen 2) + (v : TauCeti.W1p volume unitIntervalOpen 2)) =
    TauCeti.W1p.value ↑u + TauCeti.W1p.value ↑v
  simp only [← TauCeti.W1p.valueL_apply, map_add]

@[simp]
theorem h10Val_sub (u v : H10Space) : h10Val (u - v) = h10Val u - h10Val v := by
  change TauCeti.W1p.value
      ((u : TauCeti.W1p volume unitIntervalOpen 2) - (v : TauCeti.W1p volume unitIntervalOpen 2)) =
    TauCeti.W1p.value ↑u - TauCeti.W1p.value ↑v
  simp only [← TauCeti.W1p.valueL_apply, map_sub]

@[simp]
theorem h10Val_smul (c : ℝ) (u : H10Space) : h10Val (c • u) = c • h10Val u := by
  change TauCeti.W1p.value (c • (u : TauCeti.W1p volume unitIntervalOpen 2)) =
    c • TauCeti.W1p.value ↑u
  simp only [← TauCeti.W1p.valueL_apply, map_smul]

@[simp]
theorem h10Deriv_add (u v : H10Space) : h10Deriv (u + v) = h10Deriv u + h10Deriv v := by
  change TauCeti.W1p.gradient
      ((u : TauCeti.W1p volume unitIntervalOpen 2) + (v : TauCeti.W1p volume unitIntervalOpen 2)) =
    TauCeti.W1p.gradient ↑u + TauCeti.W1p.gradient ↑v
  simp only [← TauCeti.W1p.gradientL_apply, map_add]

@[simp]
theorem h10Deriv_sub (u v : H10Space) : h10Deriv (u - v) = h10Deriv u - h10Deriv v := by
  change TauCeti.W1p.gradient
      ((u : TauCeti.W1p volume unitIntervalOpen 2) - (v : TauCeti.W1p volume unitIntervalOpen 2)) =
    TauCeti.W1p.gradient ↑u - TauCeti.W1p.gradient ↑v
  simp only [← TauCeti.W1p.gradientL_apply, map_sub]

@[simp]
theorem h10Deriv_smul (c : ℝ) (u : H10Space) : h10Deriv (c • u) = c • h10Deriv u := by
  change TauCeti.W1p.gradient (c • (u : TauCeti.W1p volume unitIntervalOpen 2)) =
    c • TauCeti.W1p.gradient ↑u
  simp only [← TauCeti.W1p.gradientL_apply, map_smul]

/-- Two elements of `H¹₀(0, 1)` with the same value and weak derivative are equal. -/
theorem h10_ext {u v : H10Space} (hv : h10Val u = h10Val v) (hd : h10Deriv u = h10Deriv v) :
    u = v :=
  Subtype.ext (TauCeti.W1p.ext hv hd)

/-- The squared `L²(0, 1)` norm equals the integral of the square over `(0, 1)`. -/
theorem l2_norm_sq_eq_integral (f : L2Space) :
    ‖f‖ ^ 2 = ∫ x in Ioo (0 : ℝ) 1, (f x) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The squared `L²((0, 1)²)` norm equals the double integral of the square. -/
theorem l2Square_norm_sq_eq_integral (z : L2SquareSpace) :
    ‖z‖ ^ 2 = ∫ p, (z p) ^ 2 ∂unitSquareMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]

/-- The squared `H¹₀(0, 1)` norm is the sum of the squared `L²` norms of value and derivative. -/
theorem h10_norm_sq_eq (u : H10Space) :
    ‖u‖ ^ 2 = ‖h10Val u‖ ^ 2 + ‖h10Deriv u‖ ^ 2 := by
  change ‖(u : TauCeti.W1p volume unitIntervalOpen 2)‖ ^ 2 = _
  exact TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _

/-! ### Section 2: Poincaré inequality and 1D Sobolev embeddings on `H¹₀(0, 1)` -/

/-- **1D Sobolev embedding `H¹₀(0, 1) ↪ L^∞(0, 1)`**: `|u(x)| ≤ ‖u_x‖_{L²(0, 1)}` a.e. on
`(0, 1)`. -/
theorem ae_abs_h10Val_le_norm_h10Deriv (u : H10Space) :
    ∀ᵐ x ∂unitIntervalMeasure, |h10Val u x| ≤ ‖h10Deriv u‖ := by
  have hftc := TauCeti.W1p.value_ae_eq_intervalIntegral_gradient_of_mem_w1p0Submodule u.2
  filter_upwards [hftc, ae_restrict_mem measurableSet_Ioo] with x hx hxIoo
  have hint : IntegrableOn (h10Deriv u) (Ioo (0 : ℝ) 1) :=
    (Lp.memLp (h10Deriv u)).integrable (by norm_num)
  have hsub : Ioc (0 : ℝ) x ⊆ Ioo (0 : ℝ) 1 := fun s hs => ⟨hs.1, hs.2.trans_lt hxIoo.2⟩
  calc |h10Val u x|
      = |∫ s in (0 : ℝ)..x, h10Deriv u s| := congrArg abs hx
    _ = |∫ s in Ioc (0 : ℝ) x, h10Deriv u s| := by
        rw [intervalIntegral.integral_of_le hxIoo.1.le]
    _ = ‖∫ s in Ioc (0 : ℝ) x, h10Deriv u s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in Ioc (0 : ℝ) x, ‖h10Deriv u s‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ s in Ioo (0 : ℝ) 1, ‖h10Deriv u s‖ :=
        setIntegral_mono_set (hint.norm) (ae_of_all _ fun _ => norm_nonneg _)
          (ae_of_all _ hsub)
    _ ≤ ‖h10Deriv u‖ := by
        let oneL2 : L2Space := (memLp_const (1 : ℝ)).toLp (fun _ => (1 : ℝ))
        let absDerL2 : L2Space := (Lp.memLp (h10Deriv u)).norm.toLp (fun s => ‖h10Deriv u s‖)
        have h1_norm : ‖oneL2‖ = 1 := by
          have hsq : ‖oneL2‖ ^ 2 = 1 := by
            rw [l2_norm_sq_eq_integral]
            have hae : (fun s => (oneL2 s) ^ 2) =ᵐ[unitIntervalMeasure] fun _ => (1 : ℝ) := by
              filter_upwards [MemLp.coeFn_toLp (memLp_const (1 : ℝ))] with s hs
              rw [hs]; norm_num
            change ∫ s, (oneL2 s) ^ 2 ∂unitIntervalMeasure = 1
            rw [integral_congr_ae hae, integral_const, Measure.real, unitIntervalMeasure,
              Measure.restrict_apply_univ, Real.volume_Ioo,
              sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one, one_smul]
          nlinarith [norm_nonneg oneL2]
        have habs_norm : ‖absDerL2‖ = ‖h10Deriv u‖ := by
          have hsq : ‖absDerL2‖ ^ 2 = ‖h10Deriv u‖ ^ 2 := by
            rw [l2_norm_sq_eq_integral, l2_norm_sq_eq_integral]
            refine integral_congr_ae ?_
            filter_upwards [(Lp.memLp (h10Deriv u)).norm.coeFn_toLp] with s hs
            rw [hs, Real.norm_eq_abs, sq_abs]
          nlinarith [norm_nonneg absDerL2, norm_nonneg (h10Deriv u)]
        have hinner : ⟪oneL2, absDerL2⟫_ℝ = ∫ s in Ioo (0 : ℝ) 1, ‖h10Deriv u s‖ := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [MemLp.coeFn_toLp (memLp_const (1 : ℝ)),
            (Lp.memLp (h10Deriv u)).norm.coeFn_toLp] with s h1 h2
          rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_one]
        calc ∫ s in Ioo (0 : ℝ) 1, ‖h10Deriv u s‖
            = ⟪oneL2, absDerL2⟫_ℝ := hinner.symm
          _ ≤ ‖oneL2‖ * ‖absDerL2‖ := real_inner_le_norm _ _
          _ = ‖h10Deriv u‖ := by rw [h1_norm, habs_norm, one_mul]

/-- **Poincaré inequality on `H¹₀(0, 1)`**: `‖u‖_{L²(0,1)} ≤ ‖u_x‖_{L²(0,1)}`. -/
theorem poincare_h10 (u : H10Space) : ‖h10Val u‖ ≤ ‖h10Deriv u‖ := by
  have hbnd : ∀ᵐ x ∂unitIntervalMeasure, ‖h10Val u x‖ ≤ ‖h10Deriv u‖ := by
    filter_upwards [ae_abs_h10Val_le_norm_h10Deriv u] with x hx
    rwa [Real.norm_eq_abs]
  have h := Lp.norm_le_of_ae_bound (norm_nonneg _) hbnd
  have hmu : (measureUnivNNReal unitIntervalMeasure : ℝ) = 1 := by
    simp [measureUnivNNReal, unitIntervalMeasure, Real.volume_Ioo]
  rw [hmu, Real.one_rpow, one_mul] at h
  exact h

/-- **Squared Poincaré inequality on `H¹₀(0, 1)`**: `∫₀¹ u² dx ≤ ∫₀¹ u_x² dx`. -/
theorem poincare_h10_sq (u : H10Space) :
    ∫ x in Ioo (0 : ℝ) 1, (h10Val u x) ^ 2 ≤ ∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2 := by
  rw [← l2_norm_sq_eq_integral, ← l2_norm_sq_eq_integral]
  exact pow_le_pow_left₀ (norm_nonneg _) (poincare_h10 u) 2

/-- **Sobolev embedding `H¹₀(0, 1) ↪ L^{2(θ+1)}(0, 1)`** for every `θ > 0`. -/
theorem integral_rpow_abs_h10Val_le (u : H10Space) {θ : ℝ} (hθ : 0 < θ) :
    ∫ x in Ioo (0 : ℝ) 1, |h10Val u x| ^ (2 * (θ + 1)) ≤ ‖h10Deriv u‖ ^ (2 * (θ + 1)) := by
  have hae := ae_abs_h10Val_le_norm_h10Deriv u
  have hbound : ∀ᵐ x ∂unitIntervalMeasure,
      |h10Val u x| ^ (2 * (θ + 1)) ≤ ‖h10Deriv u‖ ^ (2 * (θ + 1)) := by
    filter_upwards [hae] with x hx
    exact Real.rpow_le_rpow (abs_nonneg _) hx (by positivity)
  have hintConst : Integrable (fun _ : ℝ => ‖h10Deriv u‖ ^ (2 * (θ + 1))) unitIntervalMeasure :=
    integrable_const _
  have hintLHS : Integrable (fun x => |h10Val u x| ^ (2 * (θ + 1))) unitIntervalMeasure := by
    have hcont : Continuous (fun y : ℝ => |y| ^ (2 * (θ + 1))) :=
      continuous_abs.rpow_const fun _ => Or.inr (by positivity)
    refine hintConst.mono' (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (h10Val u))) ?_
    filter_upwards [hbound] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact hx
  calc ∫ x in Ioo (0 : ℝ) 1, |h10Val u x| ^ (2 * (θ + 1))
      ≤ ∫ _ in Ioo (0 : ℝ) 1, ‖h10Deriv u‖ ^ (2 * (θ + 1)) :=
        integral_mono_ae hintLHS hintConst hbound
    _ = ‖h10Deriv u‖ ^ (2 * (θ + 1)) := by
        rw [setIntegral_const, Real.volume_real_Ioo_of_le zero_le_one, sub_zero, one_smul]

/-- Nonlinear growth bound used in local Lipschitz continuity: for `u, v, w ∈ H¹₀(0, 1)` and
`θ > 0`, `∫₀¹ (|u|^θ + |v|^θ)² w² dx ≤ 2 (‖u_x‖^{2θ} + ‖v_x‖^{2θ}) ‖w_x‖²`. -/
theorem integral_rpow_abs_h10Val_mul_sq_le (u v w : H10Space) {θ : ℝ} (hθ : 0 < θ) :
    ∫ x in Ioo (0 : ℝ) 1, (|h10Val u x| ^ θ + |h10Val v x| ^ θ) ^ 2 * (h10Val w x) ^ 2 ≤
      2 * (‖h10Deriv u‖ ^ (2 * θ) + ‖h10Deriv v‖ ^ (2 * θ)) * ‖h10Deriv w‖ ^ 2 := by
  set C : ℝ := 2 * (‖h10Deriv u‖ ^ (2 * θ) + ‖h10Deriv v‖ ^ (2 * θ))
  have hC : 0 ≤ C := by positivity
  have hae : ∀ᵐ x ∂unitIntervalMeasure,
      (|h10Val u x| ^ θ + |h10Val v x| ^ θ) ^ 2 * (h10Val w x) ^ 2 ≤ C * (h10Val w x) ^ 2 := by
    filter_upwards [ae_abs_h10Val_le_norm_h10Deriv u, ae_abs_h10Val_le_norm_h10Deriv v] with x hu hv
    have huθ : |h10Val u x| ^ θ ≤ ‖h10Deriv u‖ ^ θ :=
      Real.rpow_le_rpow (abs_nonneg _) hu hθ.le
    have hvθ : |h10Val v x| ^ θ ≤ ‖h10Deriv v‖ ^ θ :=
      Real.rpow_le_rpow (abs_nonneg _) hv hθ.le
    have hsum : (|h10Val u x| ^ θ + |h10Val v x| ^ θ) ^ 2 ≤
        2 * ((‖h10Deriv u‖ ^ θ) ^ 2 + (‖h10Deriv v‖ ^ θ) ^ 2) := by
      have h1 : (|h10Val u x| ^ θ + |h10Val v x| ^ θ) ^ 2 ≤
          2 * ((|h10Val u x| ^ θ) ^ 2 + (|h10Val v x| ^ θ) ^ 2) := by
        nlinarith [sq_nonneg (|h10Val u x| ^ θ - |h10Val v x| ^ θ)]
      have h2 : (|h10Val u x| ^ θ) ^ 2 ≤ (‖h10Deriv u‖ ^ θ) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) huθ 2
      have h3 : (|h10Val v x| ^ θ) ^ 2 ≤ (‖h10Deriv v‖ ^ θ) ^ 2 :=
        pow_le_pow_left₀ (Real.rpow_nonneg (abs_nonneg _) _) hvθ 2
      linarith
    have hpowu : (‖h10Deriv u‖ ^ θ) ^ 2 = ‖h10Deriv u‖ ^ (2 * θ) := by
      rw [← Real.rpow_natCast (‖h10Deriv u‖ ^ θ) 2, ← Real.rpow_mul (norm_nonneg _), mul_comm]
      norm_num
    have hpowv : (‖h10Deriv v‖ ^ θ) ^ 2 = ‖h10Deriv v‖ ^ (2 * θ) := by
      rw [← Real.rpow_natCast (‖h10Deriv v‖ ^ θ) 2, ← Real.rpow_mul (norm_nonneg _), mul_comm]
      norm_num
    rw [hpowu, hpowv] at hsum
    exact mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
  have hintw : Integrable (fun x => (h10Val w x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Val w)).norm.integrable_sq
  have hintRHS : Integrable (fun x => C * (h10Val w x) ^ 2) unitIntervalMeasure :=
    hintw.const_mul C
  have hintLHS : Integrable
      (fun x => (|h10Val u x| ^ θ + |h10Val v x| ^ θ) ^ 2 * (h10Val w x) ^ 2)
      unitIntervalMeasure := by
    have hmeas : AEStronglyMeasurable
        (fun x => (|h10Val u x| ^ θ + |h10Val v x| ^ θ) ^ 2 * (h10Val w x) ^ 2)
        unitIntervalMeasure := by
      fun_prop
    refine hintRHS.mono' hmeas ?_
    filter_upwards [hae] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hx
  calc ∫ x in Ioo (0 : ℝ) 1, (|h10Val u x| ^ θ + |h10Val v x| ^ θ) ^ 2 * (h10Val w x) ^ 2
      ≤ ∫ x in Ioo (0 : ℝ) 1, C * (h10Val w x) ^ 2 := integral_mono_ae hintLHS hintRHS hae
    _ = C * ∫ x in Ioo (0 : ℝ) 1, (h10Val w x) ^ 2 := integral_const_mul C _
    _ ≤ C * ∫ x in Ioo (0 : ℝ) 1, (h10Deriv w x) ^ 2 :=
        mul_le_mul_of_nonneg_left (poincare_h10_sq w) hC
    _ = C * ‖h10Deriv w‖ ^ 2 := by rw [← l2_norm_sq_eq_integral]

/-! ### Section 3: Coupled elastic quadratic identities (`\eqref{3:18}` and `\eqref{3:19}`) -/

/-- **Complete-the-square identity `\eqref{3:18}`**:
`μ u_x² + 2 b u_x φ + ξ φ² = (b / √ξ · u_x + √ξ · φ)² + (μ - b² / ξ) u_x²`. -/
theorem coupled_quadratic_identity {μ ξ b : ℝ} (hξ : 0 < ξ) (ux phi : ℝ) :
    μ * ux ^ 2 + 2 * b * ux * phi + ξ * phi ^ 2 =
      (b / Real.sqrt ξ * ux + Real.sqrt ξ * phi) ^ 2 + (μ - b ^ 2 / ξ) * ux ^ 2 := by
  have hsq : Real.sqrt ξ ^ 2 = ξ := Real.sq_sqrt hξ.le
  have hne : Real.sqrt ξ ≠ 0 := (Real.sqrt_pos.mpr hξ).ne'
  symm
  calc (b / Real.sqrt ξ * ux + Real.sqrt ξ * phi) ^ 2 + (μ - b ^ 2 / ξ) * ux ^ 2
      = (b ^ 2 / Real.sqrt ξ ^ 2) * ux ^ 2 + 2 * (b * (Real.sqrt ξ / Real.sqrt ξ)) * ux * phi +
          Real.sqrt ξ ^ 2 * phi ^ 2 + μ * ux ^ 2 - (b ^ 2 / ξ) * ux ^ 2 := by ring
    _ = (b ^ 2 / ξ) * ux ^ 2 + 2 * b * ux * phi + ξ * phi ^ 2 + μ * ux ^ 2 -
          (b ^ 2 / ξ) * ux ^ 2 := by rw [hsq, div_self hne, mul_one]
    _ = μ * ux ^ 2 + 2 * b * ux * phi + ξ * phi ^ 2 := by ring

/-- Non-negativity of the coupled elastic potential energy whenever `0 < ξ` and `b² ≤ μ ξ`. -/
theorem coupled_quadratic_nonneg {μ ξ b : ℝ} (hξ : 0 < ξ) (hb : b ^ 2 ≤ μ * ξ) (ux phi : ℝ) :
    0 ≤ μ * ux ^ 2 + 2 * b * ux * phi + ξ * phi ^ 2 := by
  rw [coupled_quadratic_identity hξ]
  have h1 : 0 ≤ μ - b ^ 2 / ξ := sub_nonneg.mpr ((div_le_iff₀ hξ).mpr hb)
  positivity

/-- Pointwise bound for `u_x²` in terms of `(b / √ξ · u_x + √ξ · φ)²` and `φ²`. -/
theorem ux_sq_pointwise_le {ξ b : ℝ} (hξ : 0 < ξ) (hb : b ≠ 0) (ux phi : ℝ) :
    ux ^ 2 ≤ (3 * ξ / b ^ 2) * (b / Real.sqrt ξ * ux + Real.sqrt ξ * phi) ^ 2 +
      (2 * ξ ^ 2 / b ^ 2) * phi ^ 2 := by
  set S : ℝ := b / Real.sqrt ξ * ux + Real.sqrt ξ * phi
  have hsq : Real.sqrt ξ ^ 2 = ξ := Real.sq_sqrt hξ.le
  have hne : Real.sqrt ξ ≠ 0 := (Real.sqrt_pos.mpr hξ).ne'
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hrepr : b / Real.sqrt ξ * ux = S - Real.sqrt ξ * phi := by simp [S]
  have hS : (b / Real.sqrt ξ * ux) ^ 2 ≤ 3 * S ^ 2 + 2 * (Real.sqrt ξ * phi) ^ 2 := by
    rw [hrepr]
    nlinarith [sq_nonneg (S + 2 * (Real.sqrt ξ * phi)), sq_nonneg S]
  have hleft : (b / Real.sqrt ξ * ux) ^ 2 = (b ^ 2 / ξ) * ux ^ 2 := by
    calc (b / Real.sqrt ξ * ux) ^ 2 = (b ^ 2 / Real.sqrt ξ ^ 2) * ux ^ 2 := by ring
      _ = (b ^ 2 / ξ) * ux ^ 2 := by rw [hsq]
  have hright : (Real.sqrt ξ * phi) ^ 2 = ξ * phi ^ 2 := by
    calc (Real.sqrt ξ * phi) ^ 2 = Real.sqrt ξ ^ 2 * phi ^ 2 := by ring
      _ = ξ * phi ^ 2 := by rw [hsq]
  rw [hleft, hright] at hS
  have hmul := mul_le_mul_of_nonneg_left hS (show 0 ≤ ξ / b ^ 2 by positivity)
  have h1 : (ξ / b ^ 2) * ((b ^ 2 / ξ) * ux ^ 2) = ux ^ 2 := by
    field_simp [hξ.ne', hb2]
  have h2 : (ξ / b ^ 2) * (3 * S ^ 2 + 2 * (ξ * phi ^ 2)) =
      (3 * ξ / b ^ 2) * S ^ 2 + (2 * ξ ^ 2 / b ^ 2) * phi ^ 2 := by
    field_simp [hb2]
  linarith

/-- **Remark 2 (`\eqref{3:19}`)**: integral bound on `∫₀¹ u_x² dx` for `(u, φ) ∈ H¹₀(0, 1)²`. -/
theorem ux_sq_le_coupled_and_phix_sq {ξ b : ℝ} (hξ : 0 < ξ) (hb : b ≠ 0) (u phi : H10Space) :
    ∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2 ≤
      (3 * ξ / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1,
        (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val phi x) ^ 2) +
      (2 * ξ ^ 2 / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv phi x) ^ 2) := by
  have hintux : Integrable (fun x => (h10Deriv u x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Deriv u)).norm.integrable_sq
  have hintphi : Integrable (fun x => (h10Val phi x) ^ 2) unitIntervalMeasure := by
    simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp (h10Val phi)).norm.integrable_sq
  have hintS : Integrable
      (fun x => (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val phi x) ^ 2)
      unitIntervalMeasure := by
    have hlin : MemLp ((b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val phi) 2
        unitIntervalMeasure := Lp.memLp _
    have hae : (fun x => (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val phi x) ^ 2) =ᵐ[
        unitIntervalMeasure]
        fun x => ‖((b / Real.sqrt ξ) • h10Deriv u + Real.sqrt ξ • h10Val phi) x‖ ^ 2 := by
      filter_upwards [Lp.coeFn_add ((b / Real.sqrt ξ) • h10Deriv u) (Real.sqrt ξ • h10Val phi),
        Lp.coeFn_smul (b / Real.sqrt ξ) (h10Deriv u),
        Lp.coeFn_smul (Real.sqrt ξ) (h10Val phi)] with x hadd hsm1 hsm2
      rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        Real.norm_eq_abs, sq_abs]
    exact hlin.norm.integrable_sq.congr hae.symm
  have hpt : ∀ x, (h10Deriv u x) ^ 2 ≤
      (3 * ξ / b ^ 2) * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val phi x) ^ 2 +
      (2 * ξ ^ 2 / b ^ 2) * (h10Val phi x) ^ 2 :=
    fun x => ux_sq_pointwise_le hξ hb _ _
  have hintRHS : Integrable (fun x =>
      (3 * ξ / b ^ 2) * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val phi x) ^ 2 +
      (2 * ξ ^ 2 / b ^ 2) * (h10Val phi x) ^ 2) unitIntervalMeasure :=
    (hintS.const_mul _).add (hintphi.const_mul _)
  calc ∫ x in Ioo (0 : ℝ) 1, (h10Deriv u x) ^ 2
      ≤ ∫ x in Ioo (0 : ℝ) 1,
          ((3 * ξ / b ^ 2) * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val phi x) ^ 2 +
          (2 * ξ ^ 2 / b ^ 2) * (h10Val phi x) ^ 2) :=
        integral_mono hintux hintRHS hpt
    _ = (3 * ξ / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1,
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val phi x) ^ 2) +
        (2 * ξ ^ 2 / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Val phi x) ^ 2) := by
        change ∫ x,
          ((3 * ξ / b ^ 2) * (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val phi x) ^ 2 +
          (2 * ξ ^ 2 / b ^ 2) * (h10Val phi x) ^ 2) ∂unitIntervalMeasure =
          (3 * ξ / b ^ 2) * (∫ x,
            (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val phi x) ^ 2
            ∂unitIntervalMeasure) +
          (2 * ξ ^ 2 / b ^ 2) * (∫ x, (h10Val phi x) ^ 2 ∂unitIntervalMeasure)
        rw [integral_add (hintS.const_mul _) (hintphi.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ (3 * ξ / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1,
          (b / Real.sqrt ξ * h10Deriv u x + Real.sqrt ξ * h10Val phi x) ^ 2) +
        (2 * ξ ^ 2 / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv phi x) ^ 2) := by
        have hterm2 :
            (2 * ξ ^ 2 / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Val phi x) ^ 2) ≤
              (2 * ξ ^ 2 / b ^ 2) * (∫ x in Ioo (0 : ℝ) 1, (h10Deriv phi x) ^ 2) :=
          mul_le_mul_of_nonneg_left (poincare_h10_sq phi) (by positivity)
        exact add_le_add_right hterm2 _

/-! ### Section 4: Energy inner product `\eqref{3:5}` and complete Hilbert space `ℋ` -/

/-- Underlying product space `H¹₀(0, 1) × L²(0, 1) × H¹₀(0, 1) × L²(0, 1) × L²((0, 1)²)`. -/
abbrev PhaseState : Type :=
  H10Space × L2Space × H10Space × L2Space × L2SquareSpace

/-- The energy inner product `\langle U, V \rangle_{\mathcal{H}}` defined in `\eqref{3:5}`. -/
def energyInner (ρ μ J δ ξ b η : ℝ) (U V : PhaseState) : ℝ :=
  let (u, v, phi, psi, z) := U
  let (u', v', phi', psi', z') := V
  (∫ x in Ioo (0 : ℝ) 1,
    (ρ * v x * v' x + J * psi x * psi' x + δ * h10Deriv phi x * h10Deriv phi' x +
      μ * h10Deriv u x * h10Deriv u' x +
      b * (h10Deriv u x * h10Val phi' x + h10Deriv u' x * h10Val phi x) +
      ξ * h10Val phi x * h10Val phi' x)) +
  η * ∫ p, z p * z' p ∂unitSquareMeasure

/-- The squared energy norm `\|U\|_{\mathcal{H}}^2` defined in `\eqref{3:6}`. -/
def energyNormSq (ρ μ J δ ξ b η : ℝ) (U : PhaseState) : ℝ :=
  energyInner ρ μ J δ ξ b η U U

/-- Explicit integral formula for `energyNormSq`. -/
theorem energyNormSq_eq (ρ μ J δ ξ b η : ℝ) (u phi : H10Space) (v psi : L2Space)
    (z : L2SquareSpace) :
    energyNormSq ρ μ J δ ξ b η (u, v, phi, psi, z) =
      (∫ x in Ioo (0 : ℝ) 1,
        (ρ * (v x) ^ 2 + J * (psi x) ^ 2 + δ * (h10Deriv phi x) ^ 2 +
          μ * (h10Deriv u x) ^ 2 + 2 * b * h10Deriv u x * h10Val phi x +
          ξ * (h10Val phi x) ^ 2)) +
      η * ∫ p, (z p) ^ 2 ∂unitSquareMeasure := by
  simp only [energyNormSq, energyInner]
  congr 1
  · refine integral_congr_ae (ae_of_all _ fun x => by ring)
  · congr 1
    refine integral_congr_ae (ae_of_all _ fun p => by ring)

private lemma l2_inner_eq_integral (f g : L2Space) :
    ⟪f, g⟫_ℝ = ∫ x, f x * g x ∂unitIntervalMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [mul_comm]

private lemma l2Square_inner_eq_integral (z w : L2SquareSpace) :
    ⟪z, w⟫_ℝ = ∫ p, z p * w p ∂unitSquareMeasure := by
  rw [L2.inner_def]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp [mul_comm]

private lemma integrable_l2_mul (f g : L2Space) :
    Integrable (fun x => f x * g x) unitIntervalMeasure :=
  (Lp.memLp f).integrable_mul (Lp.memLp g)

/-- Representation of `energyInner` in terms of `L²` inner products. -/
theorem energyInner_eq_inner (ρ μ J δ ξ b η : ℝ) (U V : PhaseState) :
    energyInner ρ μ J δ ξ b η U V =
      ρ * ⟪U.2.1, V.2.1⟫_ℝ + J * ⟪U.2.2.2.1, V.2.2.2.1⟫_ℝ +
      δ * ⟪h10Deriv U.2.2.1, h10Deriv V.2.2.1⟫_ℝ +
      μ * ⟪h10Deriv U.1, h10Deriv V.1⟫_ℝ +
      b * (⟪h10Deriv U.1, h10Val V.2.2.1⟫_ℝ + ⟪h10Deriv V.1, h10Val U.2.2.1⟫_ℝ) +
      ξ * ⟪h10Val U.2.2.1, h10Val V.2.2.1⟫_ℝ +
      η * ⟪U.2.2.2.2, V.2.2.2.2⟫_ℝ := by
  have hv := (integrable_l2_mul U.2.1 V.2.1).const_mul ρ
  have hpsi := (integrable_l2_mul U.2.2.2.1 V.2.2.2.1).const_mul J
  have hdphi := (integrable_l2_mul (h10Deriv U.2.2.1) (h10Deriv V.2.2.1)).const_mul δ
  have hdu := (integrable_l2_mul (h10Deriv U.1) (h10Deriv V.1)).const_mul μ
  have hc1 := integrable_l2_mul (h10Deriv U.1) (h10Val V.2.2.1)
  have hc2 := integrable_l2_mul (h10Deriv V.1) (h10Val U.2.2.1)
  have hb : Integrable
      (fun x => b * (h10Deriv U.1 x * h10Val V.2.2.1 x + h10Deriv V.1 x * h10Val U.2.2.1 x))
      unitIntervalMeasure := (hc1.add hc2).const_mul b
  have hphi := (integrable_l2_mul (h10Val U.2.2.1) (h10Val V.2.2.1)).const_mul ξ
  have hi1 : Integrable
      (fun x => ρ * (U.2.1 x * V.2.1 x) + J * (U.2.2.2.1 x * V.2.2.2.1 x))
      unitIntervalMeasure := hv.add hpsi
  have hi2 : Integrable
      (fun x => ρ * (U.2.1 x * V.2.1 x) + J * (U.2.2.2.1 x * V.2.2.2.1 x) +
        δ * (h10Deriv U.2.2.1 x * h10Deriv V.2.2.1 x))
      unitIntervalMeasure := hi1.add hdphi
  have hi3 : Integrable
      (fun x => ρ * (U.2.1 x * V.2.1 x) + J * (U.2.2.2.1 x * V.2.2.2.1 x) +
        δ * (h10Deriv U.2.2.1 x * h10Deriv V.2.2.1 x) +
        μ * (h10Deriv U.1 x * h10Deriv V.1 x))
      unitIntervalMeasure := hi2.add hdu
  have hi4 : Integrable
      (fun x => ρ * (U.2.1 x * V.2.1 x) + J * (U.2.2.2.1 x * V.2.2.2.1 x) +
        δ * (h10Deriv U.2.2.1 x * h10Deriv V.2.2.1 x) +
        μ * (h10Deriv U.1 x * h10Deriv V.1 x) +
        b * (h10Deriv U.1 x * h10Val V.2.2.1 x + h10Deriv V.1 x * h10Val U.2.2.1 x))
      unitIntervalMeasure := hi3.add hb
  have heq : (fun x => ρ * U.2.1 x * V.2.1 x + J * U.2.2.2.1 x * V.2.2.2.1 x +
      δ * h10Deriv U.2.2.1 x * h10Deriv V.2.2.1 x +
      μ * h10Deriv U.1 x * h10Deriv V.1 x +
      b * (h10Deriv U.1 x * h10Val V.2.2.1 x + h10Deriv V.1 x * h10Val U.2.2.1 x) +
      ξ * h10Val U.2.2.1 x * h10Val V.2.2.1 x) =
      (fun x => ρ * (U.2.1 x * V.2.1 x) + J * (U.2.2.2.1 x * V.2.2.2.1 x) +
        δ * (h10Deriv U.2.2.1 x * h10Deriv V.2.2.1 x) +
        μ * (h10Deriv U.1 x * h10Deriv V.1 x) +
        b * (h10Deriv U.1 x * h10Val V.2.2.1 x + h10Deriv V.1 x * h10Val U.2.2.1 x) +
        ξ * (h10Val U.2.2.1 x * h10Val V.2.2.1 x)) := by ext x; ring
  change (∫ x, _ ∂unitIntervalMeasure) + _ = _
  rw [heq, integral_add hi4 hphi, integral_add hi3 hb, integral_add hi2 hdu,
    integral_add hi1 hdphi, integral_add hv hpsi,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_add hc1 hc2,
    ← l2_inner_eq_integral, ← l2_inner_eq_integral, ← l2_inner_eq_integral,
    ← l2_inner_eq_integral, ← l2_inner_eq_integral, ← l2_inner_eq_integral,
    ← l2_inner_eq_integral, ← l2Square_inner_eq_integral]

theorem energyInner_comm (ρ μ J δ ξ b η : ℝ) (U V : PhaseState) :
    energyInner ρ μ J δ ξ b η U V = energyInner ρ μ J δ ξ b η V U := by
  simp only [energyInner_eq_inner]
  rw [real_inner_comm U.2.1 V.2.1, real_inner_comm U.2.2.2.1 V.2.2.2.1,
    real_inner_comm (h10Deriv U.2.2.1) (h10Deriv V.2.2.1),
    real_inner_comm (h10Deriv U.1) (h10Deriv V.1),
    real_inner_comm (h10Val U.2.2.1) (h10Val V.2.2.1),
    real_inner_comm U.2.2.2.2 V.2.2.2.2]
  ring

theorem energyInner_add_left (ρ μ J δ ξ b η : ℝ) (U V W : PhaseState) :
    energyInner ρ μ J δ ξ b η (U + V) W =
      energyInner ρ μ J δ ξ b η U W + energyInner ρ μ J δ ξ b η V W := by
  simp only [energyInner_eq_inner, Prod.fst_add, Prod.snd_add, h10Deriv_add, h10Val_add,
    inner_add_left, inner_add_right]
  ring

theorem energyInner_smul_left (ρ μ J δ ξ b η c : ℝ) (U V : PhaseState) :
    energyInner ρ μ J δ ξ b η (c • U) V = c * energyInner ρ μ J δ ξ b η U V := by
  simp only [energyInner_eq_inner, Prod.smul_fst, Prod.smul_snd, h10Deriv_smul, h10Val_smul,
    real_inner_smul_left, real_inner_smul_right]
  ring

/-- `L²`-norm representation of `energyNormSq`. -/
theorem energyNormSq_eq_norm (ρ μ J δ ξ b η : ℝ) (U : PhaseState) :
    energyNormSq ρ μ J δ ξ b η U =
      ρ * ‖U.2.1‖ ^ 2 + J * ‖U.2.2.2.1‖ ^ 2 + δ * ‖h10Deriv U.2.2.1‖ ^ 2 +
      μ * ‖h10Deriv U.1‖ ^ 2 + 2 * b * ⟪h10Deriv U.1, h10Val U.2.2.1⟫_ℝ +
      ξ * ‖h10Val U.2.2.1‖ ^ 2 + η * ‖U.2.2.2.2‖ ^ 2 := by
  simp only [energyNormSq, energyInner_eq_inner, real_inner_self_eq_norm_sq]
  ring

private lemma l2_coupled_identity {μ ξ b : ℝ} (hξ : 0 < ξ) (f g : L2Space) :
    μ * ‖f‖ ^ 2 + 2 * b * ⟪f, g⟫_ℝ + ξ * ‖g‖ ^ 2 =
      ‖(b / Real.sqrt ξ) • f + Real.sqrt ξ • g‖ ^ 2 + (μ - b ^ 2 / ξ) * ‖f‖ ^ 2 := by
  have hsq : Real.sqrt ξ ^ 2 = ξ := Real.sq_sqrt hξ.le
  have hne : Real.sqrt ξ ≠ 0 := (Real.sqrt_pos.mpr hξ).ne'
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right]
  calc μ * ‖f‖ ^ 2 + 2 * b * ⟪f, g⟫_ℝ + ξ * ‖g‖ ^ 2
      = (b ^ 2 / Real.sqrt ξ ^ 2) * ‖f‖ ^ 2 +
          2 * (b / Real.sqrt ξ * (Real.sqrt ξ * ⟪f, g⟫_ℝ)) +
          Real.sqrt ξ ^ 2 * ‖g‖ ^ 2 + (μ - b ^ 2 / ξ) * ‖f‖ ^ 2 := by
        rw [hsq]
        have hc : b / Real.sqrt ξ * (Real.sqrt ξ * ⟪f, g⟫_ℝ) = b * ⟪f, g⟫_ℝ := by
          field_simp [hne]
        rw [hc]
        ring
    _ = (b / Real.sqrt ξ) ^ 2 * ‖f‖ ^ 2 +
          2 * (b / Real.sqrt ξ * (Real.sqrt ξ * ⟪f, g⟫_ℝ)) +
          Real.sqrt ξ ^ 2 * ‖g‖ ^ 2 + (μ - b ^ 2 / ξ) * ‖f‖ ^ 2 := by ring

private lemma l2_ux_sq_le {ξ b : ℝ} (hξ : 0 < ξ) (hb : b ≠ 0) (f g : L2Space) :
    ‖f‖ ^ 2 ≤ (3 * ξ / b ^ 2) * ‖(b / Real.sqrt ξ) • f + Real.sqrt ξ • g‖ ^ 2 +
      (2 * ξ ^ 2 / b ^ 2) * ‖g‖ ^ 2 := by
  set S : L2Space := (b / Real.sqrt ξ) • f + Real.sqrt ξ • g
  have hsq : Real.sqrt ξ ^ 2 = ξ := Real.sq_sqrt hξ.le
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have hrepr : (b / Real.sqrt ξ) • f = S - Real.sqrt ξ • g := by simp [S]
  have hnorm : ‖(b / Real.sqrt ξ) • f‖ ^ 2 ≤ 3 * ‖S‖ ^ 2 + 2 * ‖Real.sqrt ξ • g‖ ^ 2 := by
    rw [hrepr, norm_sub_sq_real]
    have hcs : -2 * ⟪S, Real.sqrt ξ • g⟫_ℝ ≤ 2 * ‖S‖ * ‖Real.sqrt ξ • g‖ := by
      have h1 : -⟪S, Real.sqrt ξ • g⟫_ℝ ≤ |⟪S, Real.sqrt ξ • g⟫_ℝ| := neg_le_abs _
      linarith [abs_real_inner_le_norm S (Real.sqrt ξ • g)]
    nlinarith [sq_nonneg (‖S‖ - ‖Real.sqrt ξ • g‖), sq_nonneg ‖S‖]
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow,
    sq_abs, sq_abs] at hnorm
  have hleft : (b / Real.sqrt ξ) ^ 2 * ‖f‖ ^ 2 = (b ^ 2 / ξ) * ‖f‖ ^ 2 := by
    calc (b / Real.sqrt ξ) ^ 2 * ‖f‖ ^ 2 = (b ^ 2 / Real.sqrt ξ ^ 2) * ‖f‖ ^ 2 := by ring
      _ = (b ^ 2 / ξ) * ‖f‖ ^ 2 := by rw [hsq]
  rw [hleft, hsq] at hnorm
  have hmul := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ ξ / b ^ 2 by positivity)
  have h1 : (ξ / b ^ 2) * ((b ^ 2 / ξ) * ‖f‖ ^ 2) = ‖f‖ ^ 2 := by field_simp [hξ.ne', hb2]
  have h2 : (ξ / b ^ 2) * (3 * ‖S‖ ^ 2 + 2 * (ξ * ‖g‖ ^ 2)) =
      (3 * ξ / b ^ 2) * ‖S‖ ^ 2 + (2 * ξ ^ 2 / b ^ 2) * ‖g‖ ^ 2 := by field_simp [hb2]
  linarith

/-- Coercivity and upper bound of `energyNormSq` with respect to the component norms. -/
theorem exists_energyNormSq_bounds {ρ μ J δ ξ b η : ℝ}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hJ : 0 < J) (hδ : 0 < δ) (hξ : 0 < ξ) (hη : 0 < η)
    (hb : b ≠ 0) (hb_bound : b ^ 2 ≤ μ * ξ) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ U : PhaseState,
      c₁ * (‖U.1‖ ^ 2 + ‖U.2.1‖ ^ 2 + ‖U.2.2.1‖ ^ 2 + ‖U.2.2.2.1‖ ^ 2 + ‖U.2.2.2.2‖ ^ 2) ≤
        energyNormSq ρ μ J δ ξ b η U ∧
      energyNormSq ρ μ J δ ξ b η U ≤
        c₂ * (‖U.1‖ ^ 2 + ‖U.2.1‖ ^ 2 + ‖U.2.2.1‖ ^ 2 + ‖U.2.2.2.1‖ ^ 2 + ‖U.2.2.2.2‖ ^ 2) := by
  set α : ℝ := b ^ 2 / (3 * ξ + 2 * ξ ^ 2)
  have hα : 0 < α := by positivity
  set w : ℝ := min 1 (δ / 2)
  have hw : 0 < w := lt_min zero_lt_one (by positivity)
  set c_el : ℝ := min (δ / 2) (w * α)
  have hcel : 0 < c_el := lt_min (by positivity) (by positivity)
  set c₁ : ℝ := min (c_el / 2) (min ρ (min J η))
  have hc₁ : 0 < c₁ := lt_min (by positivity) (lt_min hρ (lt_min hJ hη))
  set c₂ : ℝ := max (μ + |b|) (max (δ + |b| + ξ) (max ρ (max J η)))
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hρ
    (le_trans (le_max_left ρ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  refine ⟨c₁, c₂, hc₁, hc₂, fun U => ⟨?_, ?_⟩⟩
  · set S : L2Space := (b / Real.sqrt ξ) • h10Deriv U.1 + Real.sqrt ξ • h10Val U.2.2.1
    have hpot : δ * ‖h10Deriv U.2.2.1‖ ^ 2 + ‖S‖ ^ 2 ≤
        δ * ‖h10Deriv U.2.2.1‖ ^ 2 + μ * ‖h10Deriv U.1‖ ^ 2 +
        2 * b * ⟪h10Deriv U.1, h10Val U.2.2.1⟫_ℝ + ξ * ‖h10Val U.2.2.1‖ ^ 2 := by
      have hid := l2_coupled_identity (μ := μ) (b := b) hξ (h10Deriv U.1) (h10Val U.2.2.1)
      have hnonneg : 0 ≤ (μ - b ^ 2 / ξ) * ‖h10Deriv U.1‖ ^ 2 :=
        mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ hξ).mpr hb_bound)) (sq_nonneg _)
      linarith
    have hux := l2_ux_sq_le hξ hb (h10Deriv U.1) (h10Val U.2.2.1)
    have hpoin := pow_le_pow_left₀ (norm_nonneg _) (poincare_h10 U.2.2.1) 2
    have hsum_coeff : 3 * ξ / b ^ 2 + 2 * ξ ^ 2 / b ^ 2 = α⁻¹ := by
      simp only [α]; field_simp [hb, hξ.ne']
    have hdu_le : α * ‖h10Deriv U.1‖ ^ 2 ≤ ‖S‖ ^ 2 + ‖h10Deriv U.2.2.1‖ ^ 2 := by
      have hle1 : 3 * ξ / b ^ 2 ≤ α⁻¹ := by
        rw [← hsum_coeff]; exact le_add_of_nonneg_right (by positivity)
      have hle2 : 2 * ξ ^ 2 / b ^ 2 ≤ α⁻¹ := by
        rw [← hsum_coeff]; exact le_add_of_nonneg_left (by positivity)
      have hstep : ‖h10Deriv U.1‖ ^ 2 ≤ α⁻¹ * (‖S‖ ^ 2 + ‖h10Deriv U.2.2.1‖ ^ 2) := by
        nlinarith [sq_nonneg ‖S‖, sq_nonneg ‖h10Deriv U.2.2.1‖]
      have hmul := mul_le_mul_of_nonneg_left hstep hα.le
      rwa [← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul] at hmul
    have hpot_coercive : c_el * (‖h10Deriv U.1‖ ^ 2 + ‖h10Deriv U.2.2.1‖ ^ 2) ≤
        δ * ‖h10Deriv U.2.2.1‖ ^ 2 + ‖S‖ ^ 2 := by
      have h1 : c_el * ‖h10Deriv U.2.2.1‖ ^ 2 ≤ (δ / 2) * ‖h10Deriv U.2.2.1‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      have h2 : c_el * ‖h10Deriv U.1‖ ^ 2 ≤ w * (α * ‖h10Deriv U.1‖ ^ 2) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      have h3 : w * (α * ‖h10Deriv U.1‖ ^ 2) ≤ w * (‖S‖ ^ 2 + ‖h10Deriv U.2.2.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hdu_le hw.le
      have h4a : w * ‖S‖ ^ 2 ≤ 1 * ‖S‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      have h4b : w * ‖h10Deriv U.2.2.1‖ ^ 2 ≤ (δ / 2) * ‖h10Deriv U.2.2.1‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      simp only [mul_add] at h3 ⊢
      linarith
    have hu_h10 : ‖U.1‖ ^ 2 ≤ 2 * ‖h10Deriv U.1‖ ^ 2 := by
      have h : ‖U.1‖ ^ 2 = ‖h10Val U.1‖ ^ 2 + ‖h10Deriv U.1‖ ^ 2 :=
        TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) (poincare_h10 U.1) 2]
    have hphi_h10 : ‖U.2.2.1‖ ^ 2 ≤ 2 * ‖h10Deriv U.2.2.1‖ ^ 2 := by
      have h : ‖U.2.2.1‖ ^ 2 = ‖h10Val U.2.2.1‖ ^ 2 + ‖h10Deriv U.2.2.1‖ ^ 2 :=
        TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _
      nlinarith [hpoin]
    rw [energyNormSq_eq_norm]
    have ht1 : c₁ * ‖U.1‖ ^ 2 ≤ c_el * ‖h10Deriv U.1‖ ^ 2 := by
      calc c₁ * ‖U.1‖ ^ 2 ≤ (c_el / 2) * ‖U.1‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        _ ≤ (c_el / 2) * (2 * ‖h10Deriv U.1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hu_h10 (by positivity)
        _ = c_el * ‖h10Deriv U.1‖ ^ 2 := by ring
    have ht3 : c₁ * ‖U.2.2.1‖ ^ 2 ≤ c_el * ‖h10Deriv U.2.2.1‖ ^ 2 := by
      calc c₁ * ‖U.2.2.1‖ ^ 2 ≤ (c_el / 2) * ‖U.2.2.1‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        _ ≤ (c_el / 2) * (2 * ‖h10Deriv U.2.2.1‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hphi_h10 (by positivity)
        _ = c_el * ‖h10Deriv U.2.2.1‖ ^ 2 := by ring
    have ht2 : c₁ * ‖U.2.1‖ ^ 2 ≤ ρ * ‖U.2.1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (min_le_left _ _)) (sq_nonneg _)
    have ht4 : c₁ * ‖U.2.2.2.1‖ ^ 2 ≤ J * ‖U.2.2.2.1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))) (sq_nonneg _)
    have ht5 : c₁ * ‖U.2.2.2.2‖ ^ 2 ≤ η * ‖U.2.2.2.2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))) (sq_nonneg _)
    calc c₁ * (‖U.1‖ ^ 2 + ‖U.2.1‖ ^ 2 + ‖U.2.2.1‖ ^ 2 + ‖U.2.2.2.1‖ ^ 2 + ‖U.2.2.2.2‖ ^ 2)
        = (c₁ * ‖U.1‖ ^ 2 + c₁ * ‖U.2.2.1‖ ^ 2) +
            c₁ * ‖U.2.1‖ ^ 2 + c₁ * ‖U.2.2.2.1‖ ^ 2 + c₁ * ‖U.2.2.2.2‖ ^ 2 := by ring
      _ ≤ c_el * (‖h10Deriv U.1‖ ^ 2 + ‖h10Deriv U.2.2.1‖ ^ 2) +
            ρ * ‖U.2.1‖ ^ 2 + J * ‖U.2.2.2.1‖ ^ 2 + η * ‖U.2.2.2.2‖ ^ 2 := by
          have h13 : c₁ * ‖U.1‖ ^ 2 + c₁ * ‖U.2.2.1‖ ^ 2 ≤
              c_el * (‖h10Deriv U.1‖ ^ 2 + ‖h10Deriv U.2.2.1‖ ^ 2) := by
            rw [mul_add]; exact add_le_add ht1 ht3
          exact add_le_add (add_le_add (add_le_add h13 ht2) ht4) ht5
      _ ≤ (δ * ‖h10Deriv U.2.2.1‖ ^ 2 + ‖S‖ ^ 2) +
            ρ * ‖U.2.1‖ ^ 2 + J * ‖U.2.2.2.1‖ ^ 2 + η * ‖U.2.2.2.2‖ ^ 2 := by
          gcongr
      _ ≤ (δ * ‖h10Deriv U.2.2.1‖ ^ 2 + μ * ‖h10Deriv U.1‖ ^ 2 +
            2 * b * ⟪h10Deriv U.1, h10Val U.2.2.1⟫_ℝ + ξ * ‖h10Val U.2.2.1‖ ^ 2) +
            ρ * ‖U.2.1‖ ^ 2 + J * ‖U.2.2.2.1‖ ^ 2 + η * ‖U.2.2.2.2‖ ^ 2 := by
          gcongr
      _ = ρ * ‖U.2.1‖ ^ 2 + J * ‖U.2.2.2.1‖ ^ 2 + δ * ‖h10Deriv U.2.2.1‖ ^ 2 +
            μ * ‖h10Deriv U.1‖ ^ 2 + 2 * b * ⟪h10Deriv U.1, h10Val U.2.2.1⟫_ℝ +
            ξ * ‖h10Val U.2.2.1‖ ^ 2 + η * ‖U.2.2.2.2‖ ^ 2 := by ring
  · rw [energyNormSq_eq_norm]
    have hcross : 2 * b * ⟪h10Deriv U.1, h10Val U.2.2.1⟫_ℝ ≤
        |b| * ‖h10Deriv U.1‖ ^ 2 + |b| * ‖h10Val U.2.2.1‖ ^ 2 := by
      have hcs : b * ⟪h10Deriv U.1, h10Val U.2.2.1⟫_ℝ ≤
          |b| * (‖h10Deriv U.1‖ * ‖h10Val U.2.2.1‖) := by
        calc b * ⟪h10Deriv U.1, h10Val U.2.2.1⟫_ℝ
            ≤ |b * ⟪h10Deriv U.1, h10Val U.2.2.1⟫_ℝ| := le_abs_self _
          _ = |b| * |⟪h10Deriv U.1, h10Val U.2.2.1⟫_ℝ| := abs_mul _ _
          _ ≤ |b| * (‖h10Deriv U.1‖ * ‖h10Val U.2.2.1‖) :=
              mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg b)
      nlinarith [sq_nonneg (‖h10Deriv U.1‖ - ‖h10Val U.2.2.1‖), abs_nonneg b]
    have hpoin := pow_le_pow_left₀ (norm_nonneg _) (poincare_h10 U.2.2.1) 2
    have hu_le : ‖h10Deriv U.1‖ ^ 2 ≤ ‖U.1‖ ^ 2 := by
      have h : ‖U.1‖ ^ 2 = ‖h10Val U.1‖ ^ 2 + ‖h10Deriv U.1‖ ^ 2 :=
        TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _
      linarith [sq_nonneg ‖h10Val U.1‖]
    have hphi_le : ‖h10Deriv U.2.2.1‖ ^ 2 ≤ ‖U.2.2.1‖ ^ 2 := by
      have h : ‖U.2.2.1‖ ^ 2 = ‖h10Val U.2.2.1‖ ^ 2 + ‖h10Deriv U.2.2.1‖ ^ 2 :=
        TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq _
      linarith [sq_nonneg ‖h10Val U.2.2.1‖]
    have ht1 : (μ + |b|) * ‖h10Deriv U.1‖ ^ 2 ≤ c₂ * ‖U.1‖ ^ 2 := by
      calc (μ + |b|) * ‖h10Deriv U.1‖ ^ 2 ≤ (μ + |b|) * ‖U.1‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hu_le (by positivity)
        _ ≤ c₂ * ‖U.1‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have ht3 : (δ + |b| + ξ) * ‖h10Deriv U.2.2.1‖ ^ 2 ≤ c₂ * ‖U.2.2.1‖ ^ 2 := by
      calc (δ + |b| + ξ) * ‖h10Deriv U.2.2.1‖ ^ 2 ≤ (δ + |b| + ξ) * ‖U.2.2.1‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hphi_le (by positivity)
        _ ≤ c₂ * ‖U.2.2.1‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (le_trans (le_max_left _ _) (le_max_right _ _)) (sq_nonneg _)
    have ht2 : ρ * ‖U.2.1‖ ^ 2 ≤ c₂ * ‖U.2.1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (le_trans (le_max_left ρ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (sq_nonneg _)
    have ht4 : J * ‖U.2.2.2.1‖ ^ 2 ≤ c₂ * ‖U.2.2.2.1‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (le_trans (le_max_left _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
        (sq_nonneg _)
    have ht5 : η * ‖U.2.2.2.2‖ ^ 2 ≤ c₂ * ‖U.2.2.2.2‖ ^ 2 :=
      mul_le_mul_of_nonneg_right
        (le_trans (le_max_right _ _)
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
        (sq_nonneg _)
    have hphi_val : (|b| + ξ) * ‖h10Val U.2.2.1‖ ^ 2 ≤ (|b| + ξ) * ‖h10Deriv U.2.2.1‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hpoin (by positivity)
    calc ρ * ‖U.2.1‖ ^ 2 + J * ‖U.2.2.2.1‖ ^ 2 + δ * ‖h10Deriv U.2.2.1‖ ^ 2 +
          μ * ‖h10Deriv U.1‖ ^ 2 + 2 * b * ⟪h10Deriv U.1, h10Val U.2.2.1⟫_ℝ +
          ξ * ‖h10Val U.2.2.1‖ ^ 2 + η * ‖U.2.2.2.2‖ ^ 2
        ≤ ρ * ‖U.2.1‖ ^ 2 + J * ‖U.2.2.2.1‖ ^ 2 + δ * ‖h10Deriv U.2.2.1‖ ^ 2 +
            μ * ‖h10Deriv U.1‖ ^ 2 + (|b| * ‖h10Deriv U.1‖ ^ 2 + |b| * ‖h10Val U.2.2.1‖ ^ 2) +
            ξ * ‖h10Val U.2.2.1‖ ^ 2 + η * ‖U.2.2.2.2‖ ^ 2 := by
          gcongr
      _ = (μ + |b|) * ‖h10Deriv U.1‖ ^ 2 +
            (δ * ‖h10Deriv U.2.2.1‖ ^ 2 + (|b| + ξ) * ‖h10Val U.2.2.1‖ ^ 2) +
            ρ * ‖U.2.1‖ ^ 2 + J * ‖U.2.2.2.1‖ ^ 2 + η * ‖U.2.2.2.2‖ ^ 2 := by ring
      _ ≤ (μ + |b|) * ‖h10Deriv U.1‖ ^ 2 +
            (δ + |b| + ξ) * ‖h10Deriv U.2.2.1‖ ^ 2 +
            ρ * ‖U.2.1‖ ^ 2 + J * ‖U.2.2.2.1‖ ^ 2 + η * ‖U.2.2.2.2‖ ^ 2 := by
          have hmid : δ * ‖h10Deriv U.2.2.1‖ ^ 2 + (|b| + ξ) * ‖h10Val U.2.2.1‖ ^ 2 ≤
              (δ + |b| + ξ) * ‖h10Deriv U.2.2.1‖ ^ 2 := by
            have := add_le_add_left hphi_val (δ * ‖h10Deriv U.2.2.1‖ ^ 2)
            linarith [show δ * ‖h10Deriv U.2.2.1‖ ^ 2 + (|b| + ξ) * ‖h10Deriv U.2.2.1‖ ^ 2 =
              (δ + |b| + ξ) * ‖h10Deriv U.2.2.1‖ ^ 2 by ring]
          gcongr
      _ ≤ c₂ * ‖U.1‖ ^ 2 + c₂ * ‖U.2.2.1‖ ^ 2 +
            c₂ * ‖U.2.1‖ ^ 2 + c₂ * ‖U.2.2.2.1‖ ^ 2 + c₂ * ‖U.2.2.2.2‖ ^ 2 :=
          add_le_add (add_le_add (add_le_add (add_le_add ht1 ht3) ht2) ht4) ht5
      _ = c₂ * (‖U.1‖ ^ 2 + ‖U.2.1‖ ^ 2 + ‖U.2.2.1‖ ^ 2 + ‖U.2.2.2.1‖ ^ 2 + ‖U.2.2.2.2‖ ^ 2) := by
          ring

/-- The phase space `ℋ` equipped with the energy inner product `\eqref{3:5}`. -/
@[ext]
structure EnergySpace (ρ μ J δ ξ b η : ℝ) where
  /-- The underlying tuple `(u, v, φ, ψ, z)` in `H¹₀ × L² × H¹₀ × L² × L²`. -/
  toState : PhaseState

section EnergySpaceInstances

variable {ρ μ J δ ξ b η : ℝ}

instance : AddCommGroup (EnergySpace ρ μ J δ ξ b η) where
  add U V := ⟨U.toState + V.toState⟩
  add_assoc U V W := EnergySpace.ext (add_assoc _ _ _)
  zero := ⟨0⟩
  zero_add U := EnergySpace.ext (zero_add _)
  add_zero U := EnergySpace.ext (add_zero _)
  nsmul n U := ⟨n • U.toState⟩
  nsmul_zero U := EnergySpace.ext (zero_nsmul _)
  nsmul_succ n U := EnergySpace.ext (succ_nsmul _ _)
  neg U := ⟨-U.toState⟩
  zsmul n U := ⟨n • U.toState⟩
  zsmul_zero' U := EnergySpace.ext (zero_zsmul _)
  zsmul_succ' n U := EnergySpace.ext (SubNegMonoid.zsmul_succ' n U.toState)
  zsmul_neg' n U := EnergySpace.ext (SubNegMonoid.zsmul_neg' n U.toState)
  neg_add_cancel U := EnergySpace.ext (neg_add_cancel _)
  add_comm U V := EnergySpace.ext (add_comm _ _)

instance : Module ℝ (EnergySpace ρ μ J δ ξ b η) where
  smul c U := ⟨c • U.toState⟩
  one_smul _ := EnergySpace.ext (one_smul ℝ _)
  mul_smul c₁ c₂ _ := EnergySpace.ext (mul_smul c₁ c₂ _)
  smul_zero c := EnergySpace.ext (smul_zero c)
  smul_add c _ _ := EnergySpace.ext (smul_add c _ _)
  add_smul c₁ c₂ _ := EnergySpace.ext (add_smul c₁ c₂ _)
  zero_smul _ := EnergySpace.ext (zero_smul ℝ _)

@[simp]
theorem EnergySpace.toState_zero : (0 : EnergySpace ρ μ J δ ξ b η).toState = 0 := rfl

@[simp]
theorem EnergySpace.toState_add (U V : EnergySpace ρ μ J δ ξ b η) :
    (U + V).toState = U.toState + V.toState := rfl

@[simp]
theorem EnergySpace.toState_sub (U V : EnergySpace ρ μ J δ ξ b η) :
    (U - V).toState = U.toState - V.toState := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  rfl

@[simp]
theorem EnergySpace.toState_neg (U : EnergySpace ρ μ J δ ξ b η) :
    (-U).toState = -U.toState := rfl

@[simp]
theorem EnergySpace.toState_smul (c : ℝ) (U : EnergySpace ρ μ J δ ξ b η) :
    (c • U).toState = c • U.toState := rfl

/-- The `InnerProductSpace.Core` induced by the energy inner product `\eqref{3:5}`. -/
abbrev energySpaceCore
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)] :
    InnerProductSpace.Core ℝ (EnergySpace ρ μ J δ ξ b η) where
  inner U V := energyInner ρ μ J δ ξ b η U.toState V.toState
  conj_inner_symm U V := by
    simp only [starRingEnd_apply, star_trivial]
    exact energyInner_comm ρ μ J δ ξ b η V.toState U.toState
  re_inner_nonneg U := by
    simp only [RCLike.re_to_real]
    obtain ⟨c₁, _, hc₁, _, hbnd⟩ := exists_energyNormSq_bounds
      (Fact.out : 0 < ρ) (Fact.out : 0 < μ) (Fact.out : 0 < J) (Fact.out : 0 < δ)
      (Fact.out : 0 < ξ) (Fact.out : 0 < η) (Fact.out : b ≠ 0) (Fact.out : b ^ 2 ≤ μ * ξ)
    have h0 : 0 ≤ c₁ * (‖U.toState.1‖ ^ 2 + ‖U.toState.2.1‖ ^ 2 +
        ‖U.toState.2.2.1‖ ^ 2 + ‖U.toState.2.2.2.1‖ ^ 2 + ‖U.toState.2.2.2.2‖ ^ 2) := by
      positivity
    exact h0.trans (hbnd U.toState).1
  add_left U V W := energyInner_add_left ρ μ J δ ξ b η U.toState V.toState W.toState
  smul_left U V c := energyInner_smul_left ρ μ J δ ξ b η c U.toState V.toState
  definite U hU := by
    obtain ⟨c₁, _, hc₁, _, hbnd⟩ := exists_energyNormSq_bounds
      (Fact.out : 0 < ρ) (Fact.out : 0 < μ) (Fact.out : 0 < J) (Fact.out : 0 < δ)
      (Fact.out : 0 < ξ) (Fact.out : 0 < η) (Fact.out : b ≠ 0) (Fact.out : b ^ 2 ≤ μ * ξ)
    have hle := (hbnd U.toState).1
    change _ ≤ energyInner ρ μ J δ ξ b η U.toState U.toState at hle
    rw [hU] at hle
    have hsum_le : ‖U.toState.1‖ ^ 2 + ‖U.toState.2.1‖ ^ 2 +
        ‖U.toState.2.2.1‖ ^ 2 + ‖U.toState.2.2.2.1‖ ^ 2 + ‖U.toState.2.2.2.2‖ ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hle hc₁
    have h1 : ‖U.toState.1‖ = 0 := by
      nlinarith [sq_nonneg ‖U.toState.1‖, sq_nonneg ‖U.toState.2.1‖,
        sq_nonneg ‖U.toState.2.2.1‖, sq_nonneg ‖U.toState.2.2.2.1‖, sq_nonneg ‖U.toState.2.2.2.2‖]
    have h2 : ‖U.toState.2.1‖ = 0 := by
      nlinarith [sq_nonneg ‖U.toState.1‖, sq_nonneg ‖U.toState.2.1‖,
        sq_nonneg ‖U.toState.2.2.1‖, sq_nonneg ‖U.toState.2.2.2.1‖, sq_nonneg ‖U.toState.2.2.2.2‖]
    have h3 : ‖U.toState.2.2.1‖ = 0 := by
      nlinarith [sq_nonneg ‖U.toState.1‖, sq_nonneg ‖U.toState.2.1‖,
        sq_nonneg ‖U.toState.2.2.1‖, sq_nonneg ‖U.toState.2.2.2.1‖, sq_nonneg ‖U.toState.2.2.2.2‖]
    have h4 : ‖U.toState.2.2.2.1‖ = 0 := by
      nlinarith [sq_nonneg ‖U.toState.1‖, sq_nonneg ‖U.toState.2.1‖,
        sq_nonneg ‖U.toState.2.2.1‖, sq_nonneg ‖U.toState.2.2.2.1‖, sq_nonneg ‖U.toState.2.2.2.2‖]
    have h5 : ‖U.toState.2.2.2.2‖ = 0 := by
      nlinarith [sq_nonneg ‖U.toState.1‖, sq_nonneg ‖U.toState.2.1‖,
        sq_nonneg ‖U.toState.2.2.1‖, sq_nonneg ‖U.toState.2.2.2.1‖, sq_nonneg ‖U.toState.2.2.2.2‖]
    exact EnergySpace.ext (Prod.ext (norm_eq_zero.mp h1) (Prod.ext (norm_eq_zero.mp h2)
      (Prod.ext (norm_eq_zero.mp h3) (Prod.ext (norm_eq_zero.mp h4) (norm_eq_zero.mp h5)))))

noncomputable instance instNormedAddCommGroupEnergySpace
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)] :
    NormedAddCommGroup (EnergySpace ρ μ J δ ξ b η) :=
  InnerProductSpace.Core.toNormedAddCommGroup (cd := energySpaceCore)

noncomputable instance instInnerProductSpaceEnergySpace
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)] :
    InnerProductSpace ℝ (EnergySpace ρ μ J δ ξ b η) :=
  InnerProductSpace.ofCore energySpaceCore.toCore

@[simp]
theorem EnergySpace.inner_eq
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (U V : EnergySpace ρ μ J δ ξ b η) :
    ⟪U, V⟫_ℝ = energyInner ρ μ J δ ξ b η U.toState V.toState := rfl

@[simp]
theorem EnergySpace.norm_sq_eq
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)]
    (U : EnergySpace ρ μ J δ ξ b η) :
    ‖U‖ ^ 2 = energyNormSq ρ μ J δ ξ b η U.toState := by
  rw [← real_inner_self_eq_norm_sq, EnergySpace.inner_eq, energyNormSq]

/-- The energy space `ℋ` is complete (a real Hilbert space). -/
instance instCompleteSpaceEnergySpace
    [Fact (0 < ρ)] [Fact (0 < μ)] [Fact (0 < J)] [Fact (0 < δ)]
    [Fact (0 < ξ)] [Fact (0 < η)] [Fact (b ≠ 0)] [Fact (b ^ 2 ≤ μ * ξ)] :
    CompleteSpace (EnergySpace ρ μ J δ ξ b η) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbnd⟩ := exists_energyNormSq_bounds
    (Fact.out : 0 < ρ) (Fact.out : 0 < μ) (Fact.out : 0 < J) (Fact.out : 0 < δ)
    (Fact.out : 0 < ξ) (Fact.out : 0 < η) (Fact.out : b ≠ 0) (Fact.out : b ^ 2 ≤ μ * ξ)
  let e : EnergySpace ρ μ J δ ξ b η ≃ₗ[ℝ] PhaseState :=
    { toFun := EnergySpace.toState
      invFun := EnergySpace.mk
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hfwd_bound : ∀ U : EnergySpace ρ μ J δ ξ b η, ‖e U‖ ≤ Real.sqrt (5 / c₁) * ‖U‖ := by
    intro U
    have h1 := (hbnd U.toState).1
    rw [← EnergySpace.norm_sq_eq] at h1
    have hmax : ‖U.toState‖ ^ 2 ≤
        ‖U.toState.1‖ ^ 2 + ‖U.toState.2.1‖ ^ 2 + ‖U.toState.2.2.1‖ ^ 2 +
        ‖U.toState.2.2.2.1‖ ^ 2 + ‖U.toState.2.2.2.2‖ ^ 2 := by
      have hp1 : ‖U.toState‖ ≤
          max ‖U.toState.1‖ (max ‖U.toState.2.1‖ (max ‖U.toState.2.2.1‖
            (max ‖U.toState.2.2.2.1‖ ‖U.toState.2.2.2.2‖))) := by
        simp only [Prod.norm_def]
        exact le_rfl
      have hsq : ‖U.toState‖ ^ 2 ≤
          (max ‖U.toState.1‖ (max ‖U.toState.2.1‖ (max ‖U.toState.2.2.1‖
            (max ‖U.toState.2.2.2.1‖ ‖U.toState.2.2.2.2‖)))) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hp1 2
      have hcases : (max ‖U.toState.1‖ (max ‖U.toState.2.1‖ (max ‖U.toState.2.2.1‖
          (max ‖U.toState.2.2.2.1‖ ‖U.toState.2.2.2.2‖)))) ^ 2 ≤
          ‖U.toState.1‖ ^ 2 + ‖U.toState.2.1‖ ^ 2 + ‖U.toState.2.2.1‖ ^ 2 +
          ‖U.toState.2.2.2.1‖ ^ 2 + ‖U.toState.2.2.2.2‖ ^ 2 := by
        rcases le_total ‖U.toState.1‖ (max ‖U.toState.2.1‖ (max ‖U.toState.2.2.1‖
            (max ‖U.toState.2.2.2.1‖ ‖U.toState.2.2.2.2‖))) with h | h
        · rw [max_eq_right h]
          rcases le_total ‖U.toState.2.1‖ (max ‖U.toState.2.2.1‖
              (max ‖U.toState.2.2.2.1‖ ‖U.toState.2.2.2.2‖)) with h' | h'
          · rw [max_eq_right h']
            rcases le_total ‖U.toState.2.2.1‖
                (max ‖U.toState.2.2.2.1‖ ‖U.toState.2.2.2.2‖) with h'' | h''
            · rw [max_eq_right h'']
              rcases le_total ‖U.toState.2.2.2.1‖ ‖U.toState.2.2.2.2‖ with h''' | h'''
              · rw [max_eq_right h''']
                nlinarith [sq_nonneg ‖U.toState.1‖, sq_nonneg ‖U.toState.2.1‖,
                  sq_nonneg ‖U.toState.2.2.1‖, sq_nonneg ‖U.toState.2.2.2.1‖]
              · rw [max_eq_left h''']
                nlinarith [sq_nonneg ‖U.toState.1‖, sq_nonneg ‖U.toState.2.1‖,
                  sq_nonneg ‖U.toState.2.2.1‖, sq_nonneg ‖U.toState.2.2.2.2‖]
            · rw [max_eq_left h'']
              nlinarith [sq_nonneg ‖U.toState.1‖, sq_nonneg ‖U.toState.2.1‖,
                sq_nonneg ‖U.toState.2.2.2.1‖, sq_nonneg ‖U.toState.2.2.2.2‖]
          · rw [max_eq_left h']
            nlinarith [sq_nonneg ‖U.toState.1‖, sq_nonneg ‖U.toState.2.2.1‖,
              sq_nonneg ‖U.toState.2.2.2.1‖, sq_nonneg ‖U.toState.2.2.2.2‖]
        · rw [max_eq_left h]
          nlinarith [sq_nonneg ‖U.toState.2.1‖, sq_nonneg ‖U.toState.2.2.1‖,
            sq_nonneg ‖U.toState.2.2.2.1‖, sq_nonneg ‖U.toState.2.2.2.2‖]
      exact hsq.trans hcases
    have hsq' : ‖e U‖ ^ 2 ≤ (Real.sqrt (5 / c₁) * ‖U‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      have hmul : c₁ * ‖e U‖ ^ 2 ≤ ‖U‖ ^ 2 := (mul_le_mul_of_nonneg_left hmax hc₁.le).trans h1
      have hdiv : ‖e U‖ ^ 2 ≤ ‖U‖ ^ 2 / c₁ := (le_div_iff₀' hc₁).mpr hmul
      have hinv : 0 < c₁⁻¹ := inv_pos.mpr hc₁
      have h15 : ‖U‖ ^ 2 / c₁ ≤ 5 / c₁ * ‖U‖ ^ 2 := by
        rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm (‖U‖ ^ 2)]
        exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg ‖U‖)
      exact hdiv.trans h15
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq'
  have hinv_bound : ∀ X : PhaseState, ‖e.symm X‖ ≤ Real.sqrt (5 * c₂) * ‖X‖ := by
    intro X
    have h2 := (hbnd X).2
    have hsq_eq : ‖e.symm X‖ ^ 2 = energyNormSq ρ μ J δ ξ b η X := EnergySpace.norm_sq_eq _
    have hcomp : ‖X.1‖ ^ 2 + ‖X.2.1‖ ^ 2 + ‖X.2.2.1‖ ^ 2 + ‖X.2.2.2.1‖ ^ 2 + ‖X.2.2.2.2‖ ^ 2 ≤
        5 * ‖X‖ ^ 2 := by
      have c1 : ‖X.1‖ ^ 2 ≤ ‖X‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2
      have c2' : ‖X.2.1‖ ^ 2 ≤ ‖X‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (le_trans (le_max_left _ _) (le_max_right _ _)) 2
      have c3 : ‖X.2.2.1‖ ^ 2 ≤ ‖X‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) 2
      have c4 : ‖X.2.2.2.1‖ ^ 2 ≤ ‖X‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) 2
      have c5 : ‖X.2.2.2.2‖ ^ 2 ≤ ‖X‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _)
          (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) 2
      linarith
    have hsq' : ‖e.symm X‖ ^ 2 ≤ (Real.sqrt (5 * c₂) * ‖X‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), hsq_eq]
      have hmul : c₂ * (‖X.1‖ ^ 2 + ‖X.2.1‖ ^ 2 + ‖X.2.2.1‖ ^ 2 + ‖X.2.2.2.1‖ ^ 2 +
          ‖X.2.2.2.2‖ ^ 2) ≤ c₂ * (5 * ‖X‖ ^ 2) := mul_le_mul_of_nonneg_left hcomp hc₂.le
      calc energyNormSq ρ μ J δ ξ b η X
          ≤ c₂ * (‖X.1‖ ^ 2 + ‖X.2.1‖ ^ 2 + ‖X.2.2.1‖ ^ 2 + ‖X.2.2.2.1‖ ^ 2 +
              ‖X.2.2.2.2‖ ^ 2) := h2
        _ ≤ c₂ * (5 * ‖X‖ ^ 2) := hmul
        _ = 5 * c₂ * ‖X‖ ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq'
  let eU : EnergySpace ρ μ J δ ξ b η ≃ᵤ PhaseState :=
    { toEquiv := e.toEquiv
      uniformContinuous_toFun :=
        (e.toLinearMap.mkContinuous (Real.sqrt (5 / c₁)) hfwd_bound).uniformContinuous
      uniformContinuous_invFun :=
        (e.symm.toLinearMap.mkContinuous (Real.sqrt (5 * c₂)) hinv_bound).uniformContinuous }
  exact eU.completeSpace_iff.mpr inferInstance

end EnergySpaceInstances

end Papers.arxiv_2212_03585

end
