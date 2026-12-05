module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huimin Yu, Xiaomin Zhang, Jiawei Sun,
   "Time-periodic solution to nonhomogeneous isentropic compressible Euler equations with
   time-periodic boundary conditions", arXiv:2207.09116, https://arxiv.org/abs/2207.09116.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2207_09116.ClassicalSystems
public import Papers.arxiv_2207_09116.PeriodicSobolevBridge

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Perturbation PDE Right-Hand Side, Lemma 4.1, and $L^2$-Difference Pairing

Characteristic speeds `pertLambda1`/`pertLambda2`, spatial evolution right-hand side
`pertRhs1`/`pertRhs2` of `(4.1)`/`(4.3)`, Lemma 4.1 (`\label{t1}`, `(4.5)`) for general
period $P > 0$ and $P = 1$, and the two-sided periodic $L^2$-difference pairing bound
(`arXiv:2207.09116v1`).

## Main declarations

- `Papers.arxiv_2207_09116.pertLambda1`, `Papers.arxiv_2207_09116.pertLambda2`,
  `Papers.arxiv_2207_09116.pertRhs1`, `Papers.arxiv_2207_09116.pertRhs2`: characteristic
  speeds and spatial evolution right-hand side of the perturbation PDE.
- `Papers.arxiv_2207_09116.lemma4_1_lower_bounds`,
  `Papers.arxiv_2207_09116.lemma4_1_lower_bounds_period_one`: Lemma 4.1 (`\label{t1}`,
  `(4.5)`) for general $P > 0$ and $P = 1$.
- `Papers.arxiv_2207_09116.exists_periodicL2_diff_pairing_le`: two-sided periodic $L^2$
  difference pairing bound for $C^1$ $P$-periodic slices.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2207_09116

open CompressibleEuler Filter MeasureTheory Set TauCeti intervalIntegral
open scoped ContDiff Real Topology

section PerturbationRhsAndLemma41

/-- First characteristic speed evaluated on background plus perturbation `(f₁, f₂)`. -/
def pertLambda1 (a γ ρBar uBar : ℝ) (α f₁ f₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α t + f₁ t)
    (bgRiemannS a γ ρBar uBar α t + f₂ t)

theorem pertLambda1_def (a γ ρBar uBar : ℝ) (α f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    pertLambda1 a γ ρBar uBar α f₁ f₂ t =
      lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α t + f₁ t)
        (bgRiemannS a γ ρBar uBar α t + f₂ t) := rfl

/-- Second characteristic speed evaluated on background plus perturbation `(f₁, f₂)`. -/
def pertLambda2 (a γ ρBar uBar : ℝ) (α f₁ f₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  lambda2OfRiemann γ (bgRiemannR a γ ρBar uBar α t + f₁ t)
    (bgRiemannS a γ ρBar uBar α t + f₂ t)

theorem pertLambda2_def (a γ ρBar uBar : ℝ) (α f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    pertLambda2 a γ ρBar uBar α f₁ f₂ t =
      lambda2OfRiemann γ (bgRiemannR a γ ρBar uBar α t + f₁ t)
        (bgRiemannS a γ ρBar uBar α t + f₂ t) := rfl

/-- First component of the perturbation PDE right-hand side
`-(1 / λ₁) ∂_t f₁ + (α / 2) (1 / λ₁) (f₁ + f₂)`. -/
def pertRhs1 (a γ ρBar uBar : ℝ) (α f₁ f₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(1 / pertLambda1 a γ ρBar uBar α f₁ f₂ t) * deriv f₁ t +
    (α t / 2) * (1 / pertLambda1 a γ ρBar uBar α f₁ f₂ t) * (f₁ t + f₂ t)

theorem pertRhs1_def (a γ ρBar uBar : ℝ) (α f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    pertRhs1 a γ ρBar uBar α f₁ f₂ t =
      -(1 / pertLambda1 a γ ρBar uBar α f₁ f₂ t) * deriv f₁ t +
        (α t / 2) * (1 / pertLambda1 a γ ρBar uBar α f₁ f₂ t) * (f₁ t + f₂ t) := rfl

/-- Second component of the perturbation PDE right-hand side
`-(1 / λ₂) ∂_t f₂ + (α / 2) (1 / λ₂) (f₁ + f₂)`. -/
def pertRhs2 (a γ ρBar uBar : ℝ) (α f₁ f₂ : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(1 / pertLambda2 a γ ρBar uBar α f₁ f₂ t) * deriv f₂ t +
    (α t / 2) * (1 / pertLambda2 a γ ρBar uBar α f₁ f₂ t) * (f₁ t + f₂ t)

theorem pertRhs2_def (a γ ρBar uBar : ℝ) (α f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    pertRhs2 a γ ρBar uBar α f₁ f₂ t =
      -(1 / pertLambda2 a γ ρBar uBar α f₁ f₂ t) * deriv f₂ t +
        (α t / 2) * (1 / pertLambda2 a γ ρBar uBar α f₁ f₂ t) * (f₁ t + f₂ t) := rfl

theorem pertLambda1_eq {a γ ρBar uBar : ℝ} (hγ : γ ≠ 1) (α f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    pertLambda1 a γ ρBar uBar α f₁ f₂ t =
      bgVelocity uBar α t - isenSoundSpeed a γ ρBar +
        ((γ + 1) / 2) * f₁ t - ((γ - 3) / 2) * f₂ t := by
  rw [pertLambda1_def, lambda1OfRiemann_add, lambda1OfRiemann_bg_eq hγ, lambda1OfRiemann_def]
  ring

theorem pertLambda2_eq {a γ ρBar uBar : ℝ} (hγ : γ ≠ 1) (α f₁ f₂ : ℝ → ℝ) (t : ℝ) :
    pertLambda2 a γ ρBar uBar α f₁ f₂ t =
      bgVelocity uBar α t + isenSoundSpeed a γ ρBar +
        ((3 - γ) / 2) * f₁ t + ((γ + 1) / 2) * f₂ t := by
  rw [pertLambda2_def, lambda2OfRiemann_add, lambda2OfRiemann_bg_eq hγ, lambda2OfRiemann_def]
  ring

/-- Pointwise supersonic lower bounds on `pertLambda1` and `pertLambda2` whenever
`|f₁ t|, |f₂ t| ≤ r` with `(γ + 1 + |γ - 3|) * r ≤ (uBar - cBar) / 2`. -/
theorem pertLambda_ge_of_abs_le {a γ P ρBar uBar r : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hP : 0 < P) (hρBar : 0 < ρBar) (huBar : 0 < uBar)
    {α f₁ f₂ : ℝ → ℝ} (hα : IsAdmissibleForcing P α)
    (hr : (γ + 1 + |γ - 3|) * r ≤ (uBar - isenSoundSpeed a γ ρBar) / 2)
    {t : ℝ} (hf₁ : |f₁ t| ≤ r) (hf₂ : |f₂ t| ≤ r) :
    (uBar - isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda1 a γ ρBar uBar α f₁ f₂ t ∧
      (uBar + isenSoundSpeed a γ ρBar) / 2 ≤ pertLambda2 a γ ρBar uBar α f₁ f₂ t := by
  have hc_pos : 0 < isenSoundSpeed a γ ρBar := isenSoundSpeed_pos ha (by linarith) hρBar
  have hu_le : uBar ≤ bgVelocity uBar α t := uBar_le_bgVelocity hP huBar.le hα t
  have h1 : |((γ + 1) / 2) * f₁ t - ((γ - 3) / 2) * f₂ t| ≤
      (uBar - isenSoundSpeed a γ ρBar) / 2 := by
    have htr := abs_sub (((γ + 1) / 2) * f₁ t) (((γ - 3) / 2) * f₂ t)
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_two, abs_of_pos (by linarith : 0 < γ + 1)] at htr
    have hle : (γ + 1) / 2 * |f₁ t| + |γ - 3| / 2 * |f₂ t| ≤ ((γ + 1 + |γ - 3|) / 2) * r := by
      nlinarith [abs_nonneg (γ - 3)]
    have hdiv : ((γ + 1 + |γ - 3|) / 2) * r ≤ (uBar - isenSoundSpeed a γ ρBar) / 2 := by
      have hr0 : 0 ≤ r := (abs_nonneg (f₁ t)).trans hf₁
      have hpos : 0 ≤ γ + 1 + |γ - 3| := by positivity
      nlinarith [mul_nonneg hpos hr0]
    exact htr.trans (hle.trans hdiv)
  have h2 : |((3 - γ) / 2) * f₁ t + ((γ + 1) / 2) * f₂ t| ≤
      (uBar - isenSoundSpeed a γ ρBar) / 2 := by
    have htr := abs_add_le (((3 - γ) / 2) * f₁ t) (((γ + 1) / 2) * f₂ t)
    rw [abs_mul, abs_mul, abs_div, abs_div, abs_two, abs_of_pos (by linarith : 0 < γ + 1),
      abs_sub_comm] at htr
    have hle : |γ - 3| / 2 * |f₁ t| + (γ + 1) / 2 * |f₂ t| ≤ ((γ + 1 + |γ - 3|) / 2) * r := by
      nlinarith [abs_nonneg (γ - 3)]
    have hdiv : ((γ + 1 + |γ - 3|) / 2) * r ≤ (uBar - isenSoundSpeed a γ ρBar) / 2 := by
      have hr0 : 0 ≤ r := (abs_nonneg (f₁ t)).trans hf₁
      have hpos : 0 ≤ γ + 1 + |γ - 3| := by positivity
      nlinarith [mul_nonneg hpos hr0]
    exact htr.trans (hle.trans hdiv)
  rw [pertLambda1_eq hγ.ne', pertLambda2_eq hγ.ne']
  exact ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h2).1]⟩

/-- Characteristic lower bounds for general period $P > 0$: for sufficiently small $\delta > 0$,
any perturbation $m$ whose $H^2(T_0, T_0 + P)$ slice norm is bounded by $\delta$ on $[0, L]$
satisfies $\lambda_1(t, x) \ge \frac{1}{2}(\underline{u} - \underline{c})$ and
$\lambda_2(t, x) \ge \frac{1}{2}(\underline{u} + \underline{c})$ on
$[T_0, T_0 + P] \times [0, L]$. -/
theorem lemma4_1_lower_bounds {a γ L P T₀ ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hP : 0 < P) (hρBar : 0 < ρBar) (huBar : 0 < uBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) :
    ∃ δ > 0, ∀ (m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2))
      (w₁ w₂ : ℝ → TauCeti.Wkp volume (intervalOpens T₀ (T₀ + P)) 2 2),
      (∀ x ∈ Icc 0 L, ContinuousOn (fun t ↦ m (t, x)) (Icc T₀ (T₀ + P))) →
      (∀ x ∈ Icc 0 L, TauCeti.Wkp.value 2 (w₁ x) =ᵐ[volume.restrict (Ioo T₀ (T₀ + P))]
        fun t ↦ m (t, x) 0) →
      (∀ x ∈ Icc 0 L, TauCeti.Wkp.value 2 (w₂ x) =ᵐ[volume.restrict (Ioo T₀ (T₀ + P))]
        fun t ↦ m (t, x) 1) →
      (∀ x ∈ Icc 0 L, Real.sqrt (‖w₁ x‖ ^ 2 + ‖w₂ x‖ ^ 2) < δ) →
      ∀ t ∈ Icc T₀ (T₀ + P), ∀ x ∈ Icc 0 L,
        (uBar - isenSoundSpeed a γ ρBar) / 2 ≤
          lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α t + m (t, x) 0)
            (bgRiemannS a γ ρBar uBar α t + m (t, x) 1) ∧
        (uBar + isenSoundSpeed a γ ρBar) / 2 ≤
          lambda2OfRiemann γ (bgRiemannR a γ ρBar uBar α t + m (t, x) 0)
            (bgRiemannS a γ ρBar uBar α t + m (t, x) 1) := by
  let K := sobolevIntervalConst P
  have hK : 0 < K := sobolevIntervalConst_pos hP
  have hden : 0 < 2 * (γ + 1 + |γ - 3|) * K := by positivity
  let δ := (uBar - isenSoundSpeed a γ ρBar) / (2 * (γ + 1 + |γ - 3|) * K)
  refine ⟨δ, div_pos (sub_pos.mpr hsnc) hden, fun m w₁ w₂ hcont hw₁ hw₂ hsmall t ht x hx ↦ ?_⟩
  have hlt : T₀ < T₀ + P := lt_add_of_pos_right T₀ hP
  have hbound : ∀ (w : TauCeti.Wkp volume (intervalOpens T₀ (T₀ + P)) 2 2) (f : ℝ → ℝ),
      ContinuousOn f (Icc T₀ (T₀ + P)) →
      TauCeti.Wkp.value 2 w =ᵐ[volume.restrict (Ioo T₀ (T₀ + P))] f → |f t| ≤ K * ‖w‖ :=
    fun w f hf hw ↦ by
      let w' : TauCeti.Wkp volume ⟨Ioo T₀ (T₀ + P), isOpen_Ioo⟩ 2 2 := w
      let u1 : W1p volume ⟨Ioo T₀ (T₀ + P), isOpen_Ioo⟩ 2 := Wkp.lowerOrder 1 w'
      have hrep : W1p.intervalRepresentativeL hlt u1 =
          ⟨fun s : Icc T₀ (T₀ + P) ↦ f s, hf.domRestrict⟩ := by
        rw [W1p.intervalRepresentativeL_eq_iff,
          show W1p.value u1 = Wkp.value 2 w' from Wkp.value_lowerOrder_one w']
        filter_upwards [hw, ae_restrict_mem measurableSet_Ioo] with s hs hsI
        change Wkp.value 2 w s = f s at hs
        change Wkp.value 2 w s = f (projIcc T₀ (T₀ + P) hlt.le s)
        rw [hs, projIcc_of_mem hlt.le (Ioo_subset_Icc_self hsI)]
      have h1 := W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hlt u1 ⟨t, ht⟩
      rw [hrep, add_sub_cancel_left] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left (Wkp.norm_lowerOrder_le 1 w') hK.le)
  have hcont0 : ContinuousOn (fun s ↦ m (s, x) 0) (Icc T₀ (T₀ + P)) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.comp_continuousOn (hcont x hx)
  have hcont1 : ContinuousOn (fun s ↦ m (s, x) 1) (Icc T₀ (T₀ + P)) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.comp_continuousOn (hcont x hx)
  have h1_le : |m (t, x) 0| ≤ K * δ := by
    have hnw : ‖w₁ x‖ ≤ Real.sqrt (‖w₁ x‖ ^ 2 + ‖w₂ x‖ ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (w₁ x))]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    exact (hbound (w₁ x) _ hcont0 (hw₁ x hx)).trans
      (mul_le_mul_of_nonneg_left (hnw.trans (hsmall x hx).le) hK.le)
  have h2_le : |m (t, x) 1| ≤ K * δ := by
    have hnw : ‖w₂ x‖ ≤ Real.sqrt (‖w₁ x‖ ^ 2 + ‖w₂ x‖ ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg (w₂ x))]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
    exact (hbound (w₂ x) _ hcont1 (hw₂ x hx)).trans
      (mul_le_mul_of_nonneg_left (hnw.trans (hsmall x hx).le) hK.le)
  have hr : (γ + 1 + |γ - 3|) * (K * δ) ≤ (uBar - isenSoundSpeed a γ ρBar) / 2 := by
    dsimp only [δ]; field_simp [hK.ne', (show (0 : ℝ) < γ + 1 + |γ - 3| by positivity).ne']
    exact le_rfl
  exact pertLambda_ge_of_abs_le ha hγ hP hρBar huBar hα hr
    (f₁ := fun s ↦ m (s, x) 0) (f₂ := fun s ↦ m (s, x) 1) h1_le h2_le

/-- Characteristic lower bounds for unit period $P = 1$: specialization of
`lemma4_1_lower_bounds` to $P = 1$. -/
theorem lemma4_1_lower_bounds_period_one {a γ L T₀ ρBar uBar : ℝ}
    (ha : 0 < a) (hγ : 1 < γ) (hρBar : 0 < ρBar) (huBar : 0 < uBar)
    (hsnc : isenSoundSpeed a γ ρBar < uBar) {α : ℝ → ℝ} (hα : IsAdmissibleForcing 1 α) :
    ∃ δ > 0, ∀ (m : ℝ × ℝ → EuclideanSpace ℝ (Fin 2))
      (w₁ w₂ : ℝ → TauCeti.Wkp volume (intervalOpens T₀ (T₀ + 1)) 2 2),
      (∀ x ∈ Icc 0 L, ContinuousOn (fun t ↦ m (t, x)) (Icc T₀ (T₀ + 1))) →
      (∀ x ∈ Icc 0 L, TauCeti.Wkp.value 2 (w₁ x) =ᵐ[volume.restrict (Ioo T₀ (T₀ + 1))]
        fun t ↦ m (t, x) 0) →
      (∀ x ∈ Icc 0 L, TauCeti.Wkp.value 2 (w₂ x) =ᵐ[volume.restrict (Ioo T₀ (T₀ + 1))]
        fun t ↦ m (t, x) 1) →
      (∀ x ∈ Icc 0 L, Real.sqrt (‖w₁ x‖ ^ 2 + ‖w₂ x‖ ^ 2) < δ) →
      ∀ t ∈ Icc T₀ (T₀ + 1), ∀ x ∈ Icc 0 L,
        (uBar - isenSoundSpeed a γ ρBar) / 2 ≤
          lambda1OfRiemann γ (bgRiemannR a γ ρBar uBar α t + m (t, x) 0)
            (bgRiemannS a γ ρBar uBar α t + m (t, x) 1) ∧
        (uBar + isenSoundSpeed a γ ρBar) / 2 ≤
          lambda2OfRiemann γ (bgRiemannR a γ ρBar uBar α t + m (t, x) 0)
            (bgRiemannS a γ ρBar uBar α t + m (t, x) 1) :=
  lemma4_1_lower_bounds ha hγ one_pos hρBar huBar hsnc hα

end PerturbationRhsAndLemma41

/-! ### 2. Two-Sided Periodic $L^2$-Difference Pairing Bound -/

section PeriodicL2DiffPairing

/-- **Two-sided periodic $L^2$-difference pairing bound**: for any two $C^1$ $P$-periodic pairs
`(f₁, f₂)` and `(g₁, g₂)` satisfying uniform supersonic lower bounds and uniform $C^1$ bounds
`|f_i|, |g_i| ≤ M₀`, `|f_i'|, |g_i'| ≤ M₁`, the $L^2$ pairing of `(f - g)` with `(R(f) - R(g))` is
controlled by `C_diff * ∫ (f₁ - g₁)^2 + (f₂ - g₂)^2`. -/
theorem exists_periodicL2_diff_pairing_le {a γ P ρBar uBar lamMin M₀ M₁ : ℝ}
    (hγ : 1 < γ) (hP : 0 < P) (hlamMin : 0 < lamMin) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (huBar : 0 < uBar) {α : ℝ → ℝ} (hα : IsAdmissibleForcing P α) :
    ∃ C_diff > 0, ∀ (c : ℝ) (f₁ f₂ g₁ g₂ : ℝ → ℝ),
      ContDiff ℝ 1 f₁ → ContDiff ℝ 1 f₂ → ContDiff ℝ 1 g₁ → ContDiff ℝ 1 g₂ →
      Function.Periodic f₁ P → Function.Periodic f₂ P →
      Function.Periodic g₁ P → Function.Periodic g₂ P →
      (∀ t, lamMin ≤ pertLambda1 a γ ρBar uBar α f₁ f₂ t ∧
        lamMin ≤ pertLambda2 a γ ρBar uBar α f₁ f₂ t ∧
        lamMin ≤ pertLambda1 a γ ρBar uBar α g₁ g₂ t ∧
        lamMin ≤ pertLambda2 a γ ρBar uBar α g₁ g₂ t) →
      (∀ t, |f₁ t| ≤ M₀ ∧ |f₂ t| ≤ M₀ ∧ |g₁ t| ≤ M₀ ∧ |g₂ t| ≤ M₀) →
      (∀ t, |deriv f₁ t| ≤ M₁ ∧ |deriv f₂ t| ≤ M₁ ∧ |deriv g₁ t| ≤ M₁ ∧ |deriv g₂ t| ≤ M₁) →
      |∫ t in c..c + P,
          ((f₁ t - g₁ t) * (pertRhs1 a γ ρBar uBar α f₁ f₂ t - pertRhs1 a γ ρBar uBar α g₁ g₂ t) +
           (f₂ t - g₂ t) * (pertRhs2 a γ ρBar uBar α f₁ f₂ t - pertRhs2 a γ ρBar uBar α g₁ g₂ t))| ≤
        C_diff * ∫ t in c..c + P, ((f₁ t - g₁ t) ^ 2 + (f₂ t - g₂ t) ^ 2) := by
  obtain ⟨Mα, hMα_nn, hMα⟩ := exists_uniform_bound_of_isAdmissibleForcing hP hα
  let Mu : ℝ := Real.exp Mα * uBar
  let cγ : ℝ := (γ + 1 + |γ - 3|) / 2
  have hcγ : 0 < cγ := by dsimp only [cγ]; positivity
  let Mμ1 : ℝ := (Mα * Mu + cγ * M₁) / lamMin ^ 2
  let K₁ : ℝ := Mμ1 / 2 + Mα / lamMin + (cγ / lamMin ^ 2) * (M₁ + Mα * M₀) * 2
  refine ⟨2 * (K₁ + 1), by positivity, fun c f₁ f₂ g₁ g₂ hf₁ hf₂ hg₁ hg₂
      hf₁p hf₂p hg₁p hg₂p hlam hb0 hb1 ↦ ?_⟩
  let lf1 := pertLambda1 a γ ρBar uBar α f₁ f₂; let lf2 := pertLambda2 a γ ρBar uBar α f₁ f₂
  let lg1 := pertLambda1 a γ ρBar uBar α g₁ g₂; let lg2 := pertLambda2 a γ ρBar uBar α g₁ g₂
  let μ1 : ℝ → ℝ := fun t ↦ 1 / lf1 t; let μ2 : ℝ → ℝ := fun t ↦ 1 / lf2 t
  let w1 : ℝ → ℝ := fun t ↦ f₁ t - g₁ t; let w2 : ℝ → ℝ := fun t ↦ f₂ t - g₂ t
  have hu_cd := contDiff_one_bgVelocity hα.continuous uBar
  have hu_bd : ∀ t, |bgVelocity uBar α t| ≤ Mu := fun t ↦ by
    rw [bgVelocity_def, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos huBar]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hMα t).2.2.2) huBar.le
  have hlf1_cd : ContDiff ℝ 1 lf1 := by
    rw [show lf1 = fun t ↦ bgVelocity uBar α t - isenSoundSpeed a γ ρBar +
      ((γ + 1) / 2) * f₁ t - ((γ - 3) / 2) * f₂ t from funext (pertLambda1_eq hγ.ne' α f₁ f₂)]
    exact ((hu_cd.sub contDiff_const).add (contDiff_const.mul hf₁)).sub (contDiff_const.mul hf₂)
  have hlf2_cd : ContDiff ℝ 1 lf2 := by
    rw [show lf2 = fun t ↦ bgVelocity uBar α t + isenSoundSpeed a γ ρBar +
      ((3 - γ) / 2) * f₁ t + ((γ + 1) / 2) * f₂ t from funext (pertLambda2_eq hγ.ne' α f₁ f₂)]
    exact ((hu_cd.add contDiff_const).add (contDiff_const.mul hf₁)).add (contDiff_const.mul hf₂)
  have hlg1_c : Continuous lg1 := by
    rw [show lg1 = fun t ↦ bgVelocity uBar α t - isenSoundSpeed a γ ρBar +
      ((γ + 1) / 2) * g₁ t - ((γ - 3) / 2) * g₂ t from funext (pertLambda1_eq hγ.ne' α g₁ g₂)]
    exact ((hu_cd.continuous.sub continuous_const).add (continuous_const.mul hg₁.continuous)).sub
      (continuous_const.mul hg₂.continuous)
  have hlg2_c : Continuous lg2 := by
    rw [show lg2 = fun t ↦ bgVelocity uBar α t + isenSoundSpeed a γ ρBar +
      ((3 - γ) / 2) * g₁ t + ((γ + 1) / 2) * g₂ t from funext (pertLambda2_eq hγ.ne' α g₁ g₂)]
    exact ((hu_cd.continuous.add continuous_const).add (continuous_const.mul hg₁.continuous)).add
      (continuous_const.mul hg₂.continuous)
  have hμ1_cd : ContDiff ℝ 1 μ1 :=
    contDiff_const.div hlf1_cd fun t ↦ (hlamMin.trans_le (hlam t).1).ne'
  have hμ2_cd : ContDiff ℝ 1 μ2 :=
    contDiff_const.div hlf2_cd fun t ↦ (hlamMin.trans_le (hlam t).2.1).ne'
  have hw1_cd : ContDiff ℝ 1 w1 := hf₁.sub hg₁; have hw2_cd : ContDiff ℝ 1 w2 := hf₂.sub hg₂
  have hμ1_p : Function.Periodic μ1 P := fun t ↦ by
    simp [μ1, lf1, pertLambda1_eq hγ.ne', bgVelocity_periodic hα uBar t, hf₁p t, hf₂p t]
  have hμ2_p : Function.Periodic μ2 P := fun t ↦ by
    simp [μ2, lf2, pertLambda2_eq hγ.ne', bgVelocity_periodic hα uBar t, hf₁p t, hf₂p t]
  have hw1_p : Function.Periodic w1 P := fun t ↦ by simp [w1, hf₁p t, hg₁p t]
  have hw2_p : Function.Periodic w2 P := fun t ↦ by simp [w2, hf₂p t, hg₂p t]
  have hdμ_bd : ∀ t, |deriv μ1 t| ≤ Mμ1 ∧ |deriv μ2 t| ≤ Mμ1 := fun t ↦ by
    have hd1 : deriv lf1 t = α t * bgVelocity uBar α t + ((γ + 1) / 2) * deriv f₁ t -
        ((γ - 3) / 2) * deriv f₂ t := by
      rw [show lf1 = fun s ↦ bgVelocity uBar α s - isenSoundSpeed a γ ρBar +
        ((γ + 1) / 2) * f₁ s - ((γ - 3) / 2) * f₂ s from funext (pertLambda1_eq hγ.ne' α f₁ f₂)]
      exact (((hasDerivAt_bgVelocity hα.continuous uBar t).sub_const _).add
        ((hf₁.differentiable one_ne_zero t).hasDerivAt.const_mul _)).sub
        ((hf₂.differentiable one_ne_zero t).hasDerivAt.const_mul _) |>.deriv
    have hd2 : deriv lf2 t = α t * bgVelocity uBar α t + ((3 - γ) / 2) * deriv f₁ t +
        ((γ + 1) / 2) * deriv f₂ t := by
      rw [show lf2 = fun s ↦ bgVelocity uBar α s + isenSoundSpeed a γ ρBar +
        ((3 - γ) / 2) * f₁ s + ((γ + 1) / 2) * f₂ s from funext (pertLambda2_eq hγ.ne' α f₁ f₂)]
      exact (((hasDerivAt_bgVelocity hα.continuous uBar t).add_const _).add
        ((hf₁.differentiable one_ne_zero t).hasDerivAt.const_mul _)).add
        ((hf₂.differentiable one_ne_zero t).hasDerivAt.const_mul _) |>.deriv
    have hdl1 : |deriv lf1 t| ≤ Mα * Mu + cγ * M₁ := by
      rw [hd1, add_sub_assoc]
      refine (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul]; exact mul_le_mul (hMα t).1 (hu_bd t) (abs_nonneg _) hMα_nn) ?_)
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_div, abs_div, abs_two, abs_of_pos (by linarith : 0 < γ + 1)]
      dsimp only [cγ]; nlinarith [(hb1 t).1, (hb1 t).2.1, abs_nonneg (γ - 3)]
    have hdl2 : |deriv lf2 t| ≤ Mα * Mu + cγ * M₁ := by
      rw [hd2, add_assoc]
      refine (abs_add_le _ _).trans (add_le_add
        (by rw [abs_mul]; exact mul_le_mul (hMα t).1 (hu_bd t) (abs_nonneg _) hMα_nn) ?_)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_div, abs_div, abs_two, abs_of_pos (by linarith : 0 < γ + 1),
        abs_sub_comm]
      dsimp only [cγ]; nlinarith [(hb1 t).1, (hb1 t).2.1, abs_nonneg (γ - 3)]
    have hm1 : deriv μ1 t = -(deriv lf1 t / lf1 t ^ 2) := by
      have h := (hasDerivAt_const t (1 : ℝ)).div
        (hlf1_cd.differentiable one_ne_zero t).hasDerivAt (hlamMin.trans_le (hlam t).1).ne'
      change deriv ((fun _ ↦ (1 : ℝ)) / lf1) t = _
      rw [h.deriv]; ring
    have hm2 : deriv μ2 t = -(deriv lf2 t / lf2 t ^ 2) := by
      have h := (hasDerivAt_const t (1 : ℝ)).div
        (hlf2_cd.differentiable one_ne_zero t).hasDerivAt (hlamMin.trans_le (hlam t).2.1).ne'
      change deriv ((fun _ ↦ (1 : ℝ)) / lf2) t = _
      rw [h.deriv]; ring
    exact ⟨by rw [hm1, abs_neg, abs_div, abs_pow, abs_of_pos (hlamMin.trans_le (hlam t).1)]
              exact div_le_div₀ (by positivity) hdl1 (by positivity)
                (pow_le_pow_left₀ hlamMin.le (hlam t).1 2),
      by rw [hm2, abs_neg, abs_div, abs_pow, abs_of_pos (hlamMin.trans_le (hlam t).2.1)]
         exact div_le_div₀ (by positivity) hdl2 (by positivity)
           (pow_le_pow_left₀ hlamMin.le (hlam t).2.1 2)⟩
  have hibp : ∀ (μ w : ℝ → ℝ), ContDiff ℝ 1 μ → ContDiff ℝ 1 w →
      Function.Periodic μ P → Function.Periodic w P →
      ∫ t in c..c + P, w t * (-μ t * deriv w t) =
        ∫ t in c..c + P, (1 / 2) * deriv μ t * w t ^ 2 := fun μ w hμ hw hμp hwp ↦ by
    have h := integral_periodic_mul_deriv_self (P := P) c hμp hwp
      (hμ.continuous_deriv le_rfl) (hw.continuous_deriv le_rfl)
      (fun t ↦ (hμ.differentiable one_ne_zero t).hasDerivAt)
      (fun t ↦ (hw.differentiable one_ne_zero t).hasDerivAt)
    have h1 : ∫ t in c..c + P, w t * (-μ t * deriv w t) =
        -(∫ t in c..c + P, μ t * (deriv w t * w t)) := by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [h1, h, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  let D1 : ℝ → ℝ := fun t ↦ (1 / 2) * deriv μ1 t * w1 t ^ 2 +
    w1 t * (-(1 / lf1 t - 1 / lg1 t) * deriv g₁ t + (α t / 2) * (1 / lf1 t) * (w1 t + w2 t) +
      (α t / 2) * (1 / lf1 t - 1 / lg1 t) * (g₁ t + g₂ t))
  let D2 : ℝ → ℝ := fun t ↦ (1 / 2) * deriv μ2 t * w2 t ^ 2 +
    w2 t * (-(1 / lf2 t - 1 / lg2 t) * deriv g₂ t + (α t / 2) * (1 / lf2 t) * (w1 t + w2 t) +
      (α t / 2) * (1 / lf2 t - 1 / lg2 t) * (g₁ t + g₂ t))
  have hci : ∀ {q : ℝ → ℝ}, Continuous q → IntervalIntegrable q volume c (c + P) :=
    fun hq ↦ hq.intervalIntegrable c (c + P)
  have hα_c : Continuous α := hα.continuous
  have hf1_c : Continuous f₁ := hf₁.continuous
  have hf2_c : Continuous f₂ := hf₂.continuous
  have hdf1_c : Continuous (deriv f₁) := hf₁.continuous_deriv le_rfl
  have hdf2_c : Continuous (deriv f₂) := hf₂.continuous_deriv le_rfl
  have hg1_c : Continuous g₁ := hg₁.continuous
  have hg2_c : Continuous g₂ := hg₂.continuous
  have hdg1_c : Continuous (deriv g₁) := hg₁.continuous_deriv le_rfl
  have hdg2_c : Continuous (deriv g₂) := hg₂.continuous_deriv le_rfl
  have hw1_c : Continuous w1 := hw1_cd.continuous
  have hw2_c : Continuous w2 := hw2_cd.continuous
  have hdw1_c : Continuous (deriv w1) := hw1_cd.continuous_deriv le_rfl
  have hdw2_c : Continuous (deriv w2) := hw2_cd.continuous_deriv le_rfl
  have hμ1_c : Continuous μ1 := hμ1_cd.continuous
  have hμ2_c : Continuous μ2 := hμ2_cd.continuous
  have hdμ1_c : Continuous (deriv μ1) := hμ1_cd.continuous_deriv le_rfl
  have hdμ2_c : Continuous (deriv μ2) := hμ2_cd.continuous_deriv le_rfl
  have hlf1_c : Continuous lf1 := hlf1_cd.continuous
  have hlf2_c : Continuous lf2 := hlf2_cd.continuous
  have hlf1_ne : ∀ t, lf1 t ≠ 0 := fun t ↦ (hlamMin.trans_le (hlam t).1).ne'
  have hlf2_ne : ∀ t, lf2 t ≠ 0 := fun t ↦ (hlamMin.trans_le (hlam t).2.1).ne'
  have hlg1_ne : ∀ t, lg1 t ≠ 0 := fun t ↦ (hlamMin.trans_le (hlam t).2.2.1).ne'
  have hlg2_ne : ∀ t, lg2 t ≠ 0 := fun t ↦ (hlamMin.trans_le (hlam t).2.2.2).ne'
  have hR1d_c : Continuous fun t ↦ -(1 / lf1 t - 1 / lg1 t) * deriv g₁ t +
      (α t / 2) * (1 / lf1 t) * (w1 t + w2 t) +
      (α t / 2) * (1 / lf1 t - 1 / lg1 t) * (g₁ t + g₂ t) := by fun_prop (disch := assumption)
  have hR2d_c : Continuous fun t ↦ -(1 / lf2 t - 1 / lg2 t) * deriv g₂ t +
      (α t / 2) * (1 / lf2 t) * (w1 t + w2 t) +
      (α t / 2) * (1 / lf2 t - 1 / lg2 t) * (g₁ t + g₂ t) := by fun_prop (disch := assumption)
  have hdw1 : ∀ t, deriv w1 t = deriv f₁ t - deriv g₁ t := fun t ↦
    ((hf₁.differentiable one_ne_zero t).hasDerivAt.sub
      (hg₁.differentiable one_ne_zero t).hasDerivAt).deriv
  have hdw2 : ∀ t, deriv w2 t = deriv f₂ t - deriv g₂ t := fun t ↦
    ((hf₂.differentiable one_ne_zero t).hasDerivAt.sub
      (hg₂.differentiable one_ne_zero t).hasDerivAt).deriv
  have hD1c : Continuous D1 := by dsimp only [D1]; fun_prop (disch := assumption)
  have hD2c : Continuous D2 := by dsimp only [D2]; fun_prop (disch := assumption)
  have heq_int : ∫ t in c..c + P,
      ((f₁ t - g₁ t) * (pertRhs1 a γ ρBar uBar α f₁ f₂ t - pertRhs1 a γ ρBar uBar α g₁ g₂ t) +
       (f₂ t - g₂ t) * (pertRhs2 a γ ρBar uBar α f₁ f₂ t - pertRhs2 a γ ρBar uBar α g₁ g₂ t)) =
      ∫ t in c..c + P, (D1 t + D2 t) := by
    have h1 : ∫ t in c..c + P,
        (f₁ t - g₁ t) * (pertRhs1 a γ ρBar uBar α f₁ f₂ t - pertRhs1 a γ ρBar uBar α g₁ g₂ t) =
        ∫ t in c..c + P, D1 t := by
      have hsp : ∫ t in c..c + P,
          (f₁ t - g₁ t) * (pertRhs1 a γ ρBar uBar α f₁ f₂ t - pertRhs1 a γ ρBar uBar α g₁ g₂ t) =
          (∫ t in c..c + P, w1 t * (-μ1 t * deriv w1 t)) +
          ∫ t in c..c + P, w1 t * (-(1 / lf1 t - 1 / lg1 t) * deriv g₁ t +
            (α t / 2) * (1 / lf1 t) * (w1 t + w2 t) +
            (α t / 2) * (1 / lf1 t - 1 / lg1 t) * (g₁ t + g₂ t)) := by
        rw [← intervalIntegral.integral_add
          (hci (by fun_prop : Continuous fun t ↦ w1 t * (-μ1 t * deriv w1 t)))
          (hci (by fun_prop (disch := assumption)))]
        exact intervalIntegral.integral_congr fun t _ ↦ by
          rw [pertRhs1_def, pertRhs1_def, hdw1 t]; dsimp only [w1, w2, μ1, lf1, lg1]; ring
      rw [hsp, hibp μ1 w1 hμ1_cd hw1_cd hμ1_p hw1_p,
        ← intervalIntegral.integral_add
          (hci (by fun_prop : Continuous fun t ↦ (1 / 2) * deriv μ1 t * w1 t ^ 2))
          (hci (by fun_prop (disch := assumption)))]
    have h2 : ∫ t in c..c + P,
        (f₂ t - g₂ t) * (pertRhs2 a γ ρBar uBar α f₁ f₂ t - pertRhs2 a γ ρBar uBar α g₁ g₂ t) =
        ∫ t in c..c + P, D2 t := by
      have hsp : ∫ t in c..c + P,
          (f₂ t - g₂ t) * (pertRhs2 a γ ρBar uBar α f₁ f₂ t - pertRhs2 a γ ρBar uBar α g₁ g₂ t) =
          (∫ t in c..c + P, w2 t * (-μ2 t * deriv w2 t)) +
          ∫ t in c..c + P, w2 t * (-(1 / lf2 t - 1 / lg2 t) * deriv g₂ t +
            (α t / 2) * (1 / lf2 t) * (w1 t + w2 t) +
            (α t / 2) * (1 / lf2 t - 1 / lg2 t) * (g₁ t + g₂ t)) := by
        rw [← intervalIntegral.integral_add
          (hci (by fun_prop : Continuous fun t ↦ w2 t * (-μ2 t * deriv w2 t)))
          (hci (by fun_prop (disch := assumption)))]
        exact intervalIntegral.integral_congr fun t _ ↦ by
          rw [pertRhs2_def, pertRhs2_def, hdw2 t]; dsimp only [w1, w2, μ2, lf2, lg2]; ring
      rw [hsp, hibp μ2 w2 hμ2_cd hw2_cd hμ2_p hw2_p,
        ← intervalIntegral.integral_add
          (hci (by fun_prop : Continuous fun t ↦ (1 / 2) * deriv μ2 t * w2 t ^ 2))
          (hci (by fun_prop (disch := assumption)))]
    have hI1 : IntervalIntegrable (fun t ↦ (f₁ t - g₁ t) *
        (pertRhs1 a γ ρBar uBar α f₁ f₂ t - pertRhs1 a γ ρBar uBar α g₁ g₂ t))
        volume c (c + P) := by
      refine hci ?_
      change Continuous fun t ↦ (f₁ t - g₁ t) * ((-(1 / lf1 t) * deriv f₁ t +
        (α t / 2) * (1 / lf1 t) * (f₁ t + f₂ t)) -
        (-(1 / lg1 t) * deriv g₁ t + (α t / 2) * (1 / lg1 t) * (g₁ t + g₂ t)))
      fun_prop (disch := assumption)
    have hI2 : IntervalIntegrable (fun t ↦ (f₂ t - g₂ t) *
        (pertRhs2 a γ ρBar uBar α f₁ f₂ t - pertRhs2 a γ ρBar uBar α g₁ g₂ t))
        volume c (c + P) := by
      refine hci ?_
      change Continuous fun t ↦ (f₂ t - g₂ t) * ((-(1 / lf2 t) * deriv f₂ t +
        (α t / 2) * (1 / lf2 t) * (f₁ t + f₂ t)) -
        (-(1 / lg2 t) * deriv g₂ t + (α t / 2) * (1 / lg2 t) * (g₁ t + g₂ t)))
      fun_prop (disch := assumption)
    rw [intervalIntegral.integral_add hI1 hI2, h1, h2,
      ← intervalIntegral.integral_add (hci hD1c) (hci hD2c)]
  have hpt_D : ∀ t : ℝ, |D1 t + D2 t| ≤ 2 * (K₁ + 1) * (w1 t ^ 2 + w2 t ^ 2) := fun t ↦ by
    have hdiff1 : |1 / lf1 t - 1 / lg1 t| ≤ (cγ / lamMin ^ 2) * (|w1 t| + |w2 t|) := by
      have hf1p : 0 < lf1 t := hlamMin.trans_le (hlam t).1
      have hg1p : 0 < lg1 t := hlamMin.trans_le (hlam t).2.2.1
      rw [show 1 / lf1 t - 1 / lg1 t = (lg1 t - lf1 t) / (lf1 t * lg1 t) by
            field_simp [hf1p.ne', hg1p.ne'],
        abs_div, abs_mul, abs_of_pos hf1p, abs_of_pos hg1p]
      have hnum : |lg1 t - lf1 t| ≤ cγ * (|w1 t| + |w2 t|) := by
        rw [show lg1 t - lf1 t = -(((γ + 1) / 2) * w1 t - ((γ - 3) / 2) * w2 t) by
          dsimp only [lg1, lf1, w1, w2]; rw [pertLambda1_eq hγ.ne', pertLambda1_eq hγ.ne']; ring,
          abs_neg]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul, abs_mul, abs_div, abs_div, abs_two, abs_of_pos (by linarith : 0 < γ + 1)]
        dsimp only [cγ]; nlinarith [abs_nonneg (γ - 3), abs_nonneg (w1 t), abs_nonneg (w2 t)]
      exact (div_le_div₀ (by positivity) hnum (sq_pos_of_pos hlamMin)
        (by nlinarith [(hlam t).1, (hlam t).2.2.1])).trans_eq (by ring)
    have hdiff2 : |1 / lf2 t - 1 / lg2 t| ≤ (cγ / lamMin ^ 2) * (|w1 t| + |w2 t|) := by
      have hf2p : 0 < lf2 t := hlamMin.trans_le (hlam t).2.1
      have hg2p : 0 < lg2 t := hlamMin.trans_le (hlam t).2.2.2
      rw [show 1 / lf2 t - 1 / lg2 t = (lg2 t - lf2 t) / (lf2 t * lg2 t) by
            field_simp [hf2p.ne', hg2p.ne'],
        abs_div, abs_mul, abs_of_pos hf2p, abs_of_pos hg2p]
      have hnum : |lg2 t - lf2 t| ≤ cγ * (|w1 t| + |w2 t|) := by
        rw [show lg2 t - lf2 t = -(((3 - γ) / 2) * w1 t + ((γ + 1) / 2) * w2 t) by
          dsimp only [lg2, lf2, w1, w2]; rw [pertLambda2_eq hγ.ne', pertLambda2_eq hγ.ne']; ring,
          abs_neg]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_div, abs_div, abs_two, abs_of_pos (by linarith : 0 < γ + 1),
          abs_sub_comm]
        dsimp only [cγ]; nlinarith [abs_nonneg (γ - 3), abs_nonneg (w1 t), abs_nonneg (w2 t)]
      exact (div_le_div₀ (by positivity) hnum (sq_pos_of_pos hlamMin)
        (by nlinarith [(hlam t).2.1, (hlam t).2.2.2])).trans_eq (by ring)
    have hcomp' : ∀ (w μd lf dμ dg : ℝ), |μd| ≤ Mμ1 → lamMin ≤ lf →
        |dμ| ≤ (cγ / lamMin ^ 2) * (|w1 t| + |w2 t|) → |dg| ≤ M₁ →
        w ^ 2 ≤ w1 t ^ 2 + w2 t ^ 2 → |w| ≤ |w1 t| + |w2 t| →
        |(1 / 2) * μd * w ^ 2 + w * (-dμ * dg + (α t / 2) * (1 / lf) * (w1 t + w2 t) +
          (α t / 2) * dμ * (g₁ t + g₂ t))| ≤ K₁ * (w1 t ^ 2 + w2 t ^ 2) :=
      fun w μd lf dμ dg hμd hlf hdμ hdg hw_sq hw_le ↦ by
        have hlf_pos : 0 < lf := hlamMin.trans_le hlf
        have hsq_s : (|w1 t| + |w2 t|) ^ 2 ≤ 2 * (w1 t ^ 2 + w2 t ^ 2) := by
          nlinarith [sq_nonneg (|w1 t| - |w2 t|), sq_abs (w1 t), sq_abs (w2 t)]
        have h1 : |(1 / 2) * μd * w ^ 2| ≤ (Mμ1 / 2) * (w1 t ^ 2 + w2 t ^ 2) := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_sq]
          nlinarith [sq_nonneg w, show 0 ≤ Mμ1 by positivity]
        have h2 : |-dμ * dg| ≤ (cγ / lamMin ^ 2) * M₁ * (|w1 t| + |w2 t|) := by
          rw [abs_mul, abs_neg]
          exact (mul_le_mul hdμ hdg (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have h3 : |(α t / 2) * (1 / lf) * (w1 t + w2 t)| ≤
            (Mα / (2 * lamMin)) * (|w1 t| + |w2 t|) := by
          rw [abs_mul, abs_mul, abs_div, abs_two, abs_of_pos (one_div_pos.mpr hlf_pos)]
          exact (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right (hMα t).1 zero_le_two)
            (one_div_le_one_div_of_le hlamMin hlf) (by positivity) (by positivity))
            (abs_add_le _ _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have h4 : |(α t / 2) * dμ * (g₁ t + g₂ t)| ≤
            (cγ / lamMin ^ 2) * (Mα * M₀) * (|w1 t| + |w2 t|) := by
          rw [abs_mul, abs_mul, abs_div, abs_two]
          have hg_le : |g₁ t + g₂ t| ≤ 2 * M₀ :=
            (abs_add_le _ _).trans (by linarith [(hb0 t).2.2.1, (hb0 t).2.2.2])
          exact (mul_le_mul (mul_le_mul (div_le_div_of_nonneg_right (hMα t).1 zero_le_two) hdμ
            (abs_nonneg _) (by positivity)) hg_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have hbr : |-dμ * dg + (α t / 2) * (1 / lf) * (w1 t + w2 t) +
            (α t / 2) * dμ * (g₁ t + g₂ t)| ≤
            (Mα / (2 * lamMin) + (cγ / lamMin ^ 2) * (M₁ + Mα * M₀)) * (|w1 t| + |w2 t|) := by
          have := (abs_add_le (-dμ * dg + (α t / 2) * (1 / lf) * (w1 t + w2 t))
              ((α t / 2) * dμ * (g₁ t + g₂ t))).trans
            (add_le_add (abs_add_le (-dμ * dg) ((α t / 2) * (1 / lf) * (w1 t + w2 t)))
              (le_refl |(α t / 2) * dμ * (g₁ t + g₂ t)|))
          linarith
        have hprod : |w * (-dμ * dg + (α t / 2) * (1 / lf) * (w1 t + w2 t) +
            (α t / 2) * dμ * (g₁ t + g₂ t))| ≤
            (Mα / lamMin + (cγ / lamMin ^ 2) * (M₁ + Mα * M₀) * 2) * (w1 t ^ 2 + w2 t ^ 2) := by
          rw [abs_mul]
          calc |w| * _ ≤ (|w1 t| + |w2 t|) *
                  ((Mα / (2 * lamMin) + (cγ / lamMin ^ 2) * (M₁ + Mα * M₀)) *
                    (|w1 t| + |w2 t|)) :=
                mul_le_mul hw_le hbr (abs_nonneg _) (by positivity)
            _ = (Mα / (2 * lamMin) + (cγ / lamMin ^ 2) * (M₁ + Mα * M₀)) *
                  (|w1 t| + |w2 t|) ^ 2 := by ring
            _ ≤ (Mα / (2 * lamMin) + (cγ / lamMin ^ 2) * (M₁ + Mα * M₀)) *
                  (2 * (w1 t ^ 2 + w2 t ^ 2)) :=
                mul_le_mul_of_nonneg_left hsq_s (by positivity)
            _ = (Mα / lamMin + (cγ / lamMin ^ 2) * (M₁ + Mα * M₀) * 2) *
                  (w1 t ^ 2 + w2 t ^ 2) := by ring
        exact (abs_add_le _ _).trans (by dsimp only [K₁]; linarith)
    have hD1b := hcomp' (w1 t) (deriv μ1 t) (lf1 t) (1 / lf1 t - 1 / lg1 t) (deriv g₁ t)
      (hdμ_bd t).1 (hlam t).1 hdiff1 (hb1 t).2.2.1 (le_add_of_nonneg_right (sq_nonneg _))
      (le_add_of_nonneg_right (abs_nonneg _))
    have hD2b := hcomp' (w2 t) (deriv μ2 t) (lf2 t) (1 / lf2 t - 1 / lg2 t) (deriv g₂ t)
      (hdμ_bd t).2 (hlam t).2.1 hdiff2 (hb1 t).2.2.2 (le_add_of_nonneg_left (sq_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _))
    exact (abs_add_le _ _).trans (by nlinarith [sq_nonneg (w1 t), sq_nonneg (w2 t)])
  rw [heq_int]
  have hnorm := intervalIntegral.norm_integral_le_integral_norm (a := c) (b := c + P)
    (μ := volume) (f := fun t ↦ D1 t + D2 t) (le_add_of_nonneg_right hP.le)
  rw [Real.norm_eq_abs] at hnorm
  refine hnorm.trans ?_
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on (le_add_of_nonneg_right hP.le)
    (hci (hD1c.add hD2c).abs)
    (hci (continuous_const.mul (((hf1_c.sub hg1_c).pow 2).add ((hf2_c.sub hg2_c).pow 2))))
    fun t _ ↦ hpt_D t

end PeriodicL2DiffPairing

end Papers.arxiv_2207_09116

end
