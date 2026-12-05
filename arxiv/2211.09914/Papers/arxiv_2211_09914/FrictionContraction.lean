module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Mireles James, Francis Motta, Vincent
   Naudot, "State dependent delay maps: numerical algorithms and dynamics of projections",
   arXiv:2211.09914, https://arxiv.org/abs/2211.09914, DOI:
   https://doi.org/10.1080/10586458.2024.2337910. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting
public import Papers.arxiv_2211_09914.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Friction Contraction, Half-Stroboscopic Map, and Inductive Solutions

This module formalizes Section 3.2 (`\label{sec:friction}`, lines 983–1058) of Mireles James,
Motta, and Naudot (*State dependent delay maps: numerical algorithms and dynamics of projections*,
`arXiv:2211.09914`):
1. Local and global solution predicates `IsLocalFrictionStateDepDelaySol` and
   `IsGlobalFrictionStateDepDelaySol` for Eq. `\eqref{withfriction}`,
   $\dot x(t) = -a \tau x(t) + \tau F(x(t - 1 + \varepsilon x(t)))$, and the integrating-factor
   equivalence `hasDerivAt_friction_iff_integral` (`\eqref{wf}`).
2. The friction integral operator $\mathbb{J}_z$ (`opJFun`, `opJ`), mapping
   $\mathbf{C}^{0,\ell}_0([0, 1/2])$ into itself under $a \ge 0$, $\tau > 0$, $M \ge 0$, and the
   repaired Lipschitz threshold $\ell \ge \tau K_0 + a \tau K_2$ where $K_2 = M + \tau K_0 / 2$.
3. Repaired Proposition 2: `opJ_dist_le_of_lipschitz`,
   `opJ_contracting_of_lipschitz`, `proposition_2_friction_contraction_explicit`, and
   `proposition_2_friction_contraction` for all $|\varepsilon| \le \varepsilon_0$.
4. The friction Half-Stroboscopic fixed-point map `halfStroboscopicJ`, its fixed-point equation,
   uniqueness, and `HasDerivWithinAt` regularity on $[0, 1/2]$.
5. The inductive half-step history `halfStepHistoryJ` and local/global solutions of Eq.
   `\eqref{withfriction}` (`halfStepHistoryJ_solves`, `globalFrictionStateDepSol`,
   `isGlobalFrictionStateDepDelaySol_of_bounded`).

## Source correspondence

`vn_fm_jmj_arch.tex`, Section `\label{sec:friction}` (lines
983–1058): Eqs. `\eqref{withfriction}` and `\eqref{wf}`, Proposition `\ref{p2}`, the friction
Half-Stroboscopic map $\Psi_\varepsilon$, and inductive half-step solutions.

## Formalization Notes

Line 1010 states $\ell \ge \tau K_0 + a \tau M$, which is insufficient for
$|\mathbb{J}_z(w)'(t)| \le \ell$ because $|\mathbb{J}_z(w)(t)| \le K_2 = M + \tau K_0 / 2$ (see
`Papers.arxiv_2211_09914.erratum_prop2_friction_lipschitz_counterexample`).
We formalize the repaired threshold $\ell \ge \tau K_0 + a \tau K_2$ (for $a \ge 0$) and extend
Proposition 2 from $0 \le \varepsilon \le \varepsilon_0$ to $|\varepsilon| \le \varepsilon_0$.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2211_09914

/-! ### Solution predicates and integrating-factor equivalence (`\eqref{withfriction}`,
`\eqref{wf}`) -/

/-- A function `x : ℝ → ℝ` is a local solution on `[-3/2, T]` of the friction state-dependent
delay problem `\eqref{withfriction}` (`x'(t) = -a τ x(t) + τ F(x(t - 1 + ε x(t)))` on `[0, T]`
with initial history `x₀` on `[-3/2, 0]`). -/
def IsLocalFrictionStateDepDelaySol (F : ℝ → ℝ) (a τ ε : ℝ) (x₀ : ℝ → ℝ) (T : ℝ)
    (x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Icc (-3 / 2) T) ∧ Set.EqOn x x₀ (Set.Icc (-3 / 2) 0) ∧
    (0 < T → HasDerivWithinAt x (-a * τ * x₀ 0 + τ * F (x₀ (-1 + ε * x₀ 0))) (Set.Ici 0) 0) ∧
    ∀ t ∈ Set.Icc 0 T, 0 < T →
      HasDerivWithinAt x (-a * τ * x t + τ * F (x (t - 1 + ε * x t))) (Set.Icc 0 T) t

/-- Unfolding of `IsLocalFrictionStateDepDelaySol`. -/
theorem isLocalFrictionStateDepDelaySol_def (F : ℝ → ℝ) (a τ ε : ℝ) (x₀ : ℝ → ℝ) (T : ℝ)
    (x : ℝ → ℝ) :
    IsLocalFrictionStateDepDelaySol F a τ ε x₀ T x ↔
      ContinuousOn x (Set.Icc (-3 / 2) T) ∧ Set.EqOn x x₀ (Set.Icc (-3 / 2) 0) ∧
        (0 < T →
          HasDerivWithinAt x (-a * τ * x₀ 0 + τ * F (x₀ (-1 + ε * x₀ 0))) (Set.Ici 0) 0) ∧
        ∀ t ∈ Set.Icc 0 T, 0 < T →
          HasDerivWithinAt x (-a * τ * x t + τ * F (x (t - 1 + ε * x t))) (Set.Icc 0 T) t :=
  Iff.rfl

/-- At interior times `t ∈ (0, T)`, a local solution `IsLocalFrictionStateDepDelaySol` has a full
two-sided derivative `HasDerivAt x (-a * τ * x t + τ * F (x (t - 1 + ε * x t))) t`. -/
theorem hasDerivAt_of_isLocalFrictionStateDepDelaySol {F : ℝ → ℝ} {a τ ε : ℝ} {x₀ : ℝ → ℝ}
    {T : ℝ} {x : ℝ → ℝ} (hx : IsLocalFrictionStateDepDelaySol F a τ ε x₀ T x) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt x (-a * τ * x t + τ * F (x (t - 1 + ε * x t))) t :=
  ((hx.2.2.2 t ⟨ht.1.le, ht.2.le⟩ (lt_trans ht.1 ht.2))).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

/-- A function `x : ℝ → ℝ` is a global solution on `[-3/2, ∞)` of the friction state-dependent
delay Cauchy problem `\eqref{withfriction}`. -/
def IsGlobalFrictionStateDepDelaySol (F : ℝ → ℝ) (a τ ε : ℝ) (x₀ : ℝ → ℝ) (x : ℝ → ℝ) : Prop :=
  ContinuousOn x (Set.Ici (-3 / 2)) ∧ Set.EqOn x x₀ (Set.Icc (-3 / 2) 0) ∧
    HasDerivWithinAt x (-a * τ * x₀ 0 + τ * F (x₀ (-1 + ε * x₀ 0))) (Set.Ici 0) 0 ∧
    ∀ t : ℝ, 0 < t → HasDerivAt x (-a * τ * x t + τ * F (x (t - 1 + ε * x t))) t

/-- Unfolding of `IsGlobalFrictionStateDepDelaySol`. -/
theorem isGlobalFrictionStateDepDelaySol_def (F : ℝ → ℝ) (a τ ε : ℝ) (x₀ x : ℝ → ℝ) :
    IsGlobalFrictionStateDepDelaySol F a τ ε x₀ x ↔
      ContinuousOn x (Set.Ici (-3 / 2)) ∧ Set.EqOn x x₀ (Set.Icc (-3 / 2) 0) ∧
        HasDerivWithinAt x (-a * τ * x₀ 0 + τ * F (x₀ (-1 + ε * x₀ 0))) (Set.Ici 0) 0 ∧
        ∀ t : ℝ, 0 < t → HasDerivAt x (-a * τ * x t + τ * F (x (t - 1 + ε * x t))) t :=
  Iff.rfl

/-- **Integrating-factor equivalence** (Eq. `\eqref{wf}`, lines 995–1006): for continuous `g` on
`[0, T]` with `0 < T`, `x` is continuous on `[0, T]` with `x 0 = x₀` and
`HasDerivWithinAt x (-a * τ * x t + g t) (Set.Icc 0 T) t` for all `t ∈ [0, T]` if and only if
`x t = x₀ * exp (-a * τ * t) + ∫ s in 0..t, exp (a * τ * (s - t)) * g s` for all
`t ∈ [0, T]`. -/
theorem hasDerivAt_friction_iff_integral (a τ x₀ : ℝ) {T : ℝ} (hT : 0 < T) (g x : ℝ → ℝ)
    (hg : ContinuousOn g (Set.Icc 0 T)) :
    (ContinuousOn x (Set.Icc 0 T) ∧ x 0 = x₀ ∧
        ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt x (-a * τ * x t + g t) (Set.Icc 0 T) t) ↔
      ∀ t ∈ Set.Icc 0 T,
        x t = x₀ * Real.exp (-a * τ * t) +
          ∫ s in (0 : ℝ)..t, Real.exp (a * τ * (s - t)) * g s := by
  let ePos (s : ℝ) := Real.exp (a * τ * s)
  have hePos_cont : Continuous ePos := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hePos_deriv (u : ℝ) : HasDerivAt ePos (a * τ * ePos u) u :=
    (((hasDerivAt_id u).const_mul (a * τ)).exp).congr_deriv (by simp [ePos]; ring)
  have hexp_inv (u : ℝ) : Real.exp (a * τ * u) * Real.exp (-a * τ * u) = 1 := by
    rw [← Real.exp_add]; simp
  constructor
  · rintro ⟨hx_cont, hx0, hderiv⟩ t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · simp [hx0]
    · have hy_cont := (hx_cont.mono (Set.Icc_subset_Icc_right ht.2)).mul hePos_cont.continuousOn
      have hy_deriv : ∀ u ∈ Set.Ioo 0 t, HasDerivAt (fun s ↦ x s * ePos s) (ePos u * g u) u :=
        fun u hu ↦ (((hderiv u ⟨hu.1.le, hu.2.le.trans ht.2⟩).hasDerivAt
          (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2))).mul (hePos_deriv u)).congr_deriv (by ring)
      have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hy_cont hy_deriv
        ((hePos_cont.continuousOn.mul
          (hg.mono (Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1)
      change ∫ s in (0 : ℝ)..t, ePos s * g s = x t * ePos t - x 0 * ePos 0 at hint_eq
      simp only [ePos, mul_zero, Real.exp_zero, mul_one, hx0] at hint_eq
      have hmul := congrArg (· * Real.exp (-a * τ * t)) (by linarith [hint_eq] :
        x t * Real.exp (a * τ * t) = x₀ + ∫ s in (0 : ℝ)..t, Real.exp (a * τ * s) * g s)
      rw [mul_assoc, hexp_inv t, mul_one, add_mul, mul_comm (∫ s in (0 : ℝ)..t, _) _,
        ← intervalIntegral.integral_const_mul] at hmul
      rw [hmul]; congr 1
      exact intervalIntegral.integral_congr fun s _ ↦ by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  · intro hxeq
    let gExt (s : ℝ) := g (Set.projIcc 0 T hT.le s)
    have hgExt : Continuous gExt := hg.comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun s ↦ (Set.projIcc 0 T hT.le s).2
    let G (t : ℝ) := x₀ * Real.exp (-a * τ * t) +
      Real.exp (-a * τ * t) * ∫ s in (0 : ℝ)..t, ePos s * gExt s
    have hGx : Set.EqOn x G (Set.Icc 0 T) := fun t ht ↦ by
      rw [hxeq t ht]; dsimp [G, ePos]; congr 1; rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht.1] at hs; dsimp [gExt]
      rw [Set.projIcc_of_mem hT.le ⟨hs.1, hs.2.trans ht.2⟩, ← mul_assoc, ← Real.exp_add]
      congr 2; ring
    have hG_deriv (t : ℝ) : HasDerivAt G (-a * τ * G t + gExt t) t := by
      have heNeg : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * τ * u))
          (-a * τ * Real.exp (-a * τ * t)) t :=
        (((hasDerivAt_id t).const_mul (-a * τ)).exp).congr_deriv (by simp; ring)
      have hI := ((hePos_cont.mul hgExt).integral_hasStrictDerivAt 0 t).hasDerivAt
      refine ((heNeg.const_mul x₀).add (heNeg.mul hI)).congr_deriv ?_
      dsimp [G, ePos]
      rw [← mul_assoc (Real.exp (-a * τ * t)), mul_comm (Real.exp (-a * τ * t)), hexp_inv t,
        one_mul]
      ring
    have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun t ↦ (hG_deriv t).continuousAt
    refine ⟨hG_cont.continuousOn.congr hGx, by simpa [G] using hGx ⟨le_rfl, hT.le⟩, fun t ht ↦ ?_⟩
    have hrhs : -a * τ * G t + gExt t = -a * τ * x t + g t := by
      dsimp [gExt]; rw [Set.projIcc_of_mem hT.le ht, hGx ht]
    exact (hrhs ▸ (hG_deriv t).hasDerivWithinAt (s := Set.Icc 0 T)).congr hGx (hGx ht)

/-! ### Friction integral operator `J_z` -/

private lemma delayArg_mem_Icc {K₂ ε a b s val : ℝ} (hK₂ : 0 < K₂) (hε : |ε| ≤ 1 / (2 * K₂))
    (hs : s ∈ Set.Icc a b) (hval : |val| ≤ K₂) :
    s - 1 + ε * val ∈ Set.Icc (a - 3 / 2) (b - 1 / 2) := by
  have habs := abs_le.mp (show |ε * val| ≤ 1 / 2 by
    rw [abs_mul]; exact (mul_le_mul hε hval (abs_nonneg val) (by positivity)).trans_eq
      (by field_simp [hK₂.ne']))
  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma delayArg_mem_hist {K₂ ε : ℝ} (hK₂ : 0 < K₂) (hε : |ε| ≤ 1 / (2 * K₂))
    {s val : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) (hval : |val| ≤ K₂) :
    s - 1 + ε * val ∈ Set.Icc (-3 / 2 : ℝ) 0 := by
  have h := delayArg_mem_Icc hK₂ hε hs hval; exact ⟨by linarith [h.1], by linarith [h.2]⟩

private noncomputable def opJIntegrand (F : ℝ → ℝ) (ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) (s : ℝ) : ℝ :=
  F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
    (s - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) s))))

private lemma opJIntegrand_continuous {F : ℝ → ℝ} (hF : Continuous F) (ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    Continuous (opJIntegrand F ε zIcc w) :=
  hF.comp (zIcc.continuous.comp (continuous_projIcc.comp
    ((continuous_id.sub continuous_const).add
      (continuous_const.mul (w.continuous.comp continuous_projIcc)))))

private noncomputable def opJExt (F : ℝ → ℝ) (a τ ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) (u : ℝ) : ℝ :=
  zIcc ⟨0, by norm_num⟩ * Real.exp (-a * τ * u) +
    τ * ∫ s in (0 : ℝ)..u, Real.exp (a * τ * (s - u)) * opJIntegrand F ε zIcc w s

private lemma opJExt_eq_factored (F : ℝ → ℝ) (a τ ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) (u : ℝ) :
    opJExt F a τ ε zIcc w u = Real.exp (-a * τ * u) * (zIcc ⟨0, by norm_num⟩ +
      τ * ∫ s in (0 : ℝ)..u, Real.exp (a * τ * s) * opJIntegrand F ε zIcc w s) := by
  dsimp [opJExt]; rw [mul_add, mul_comm (Real.exp (-a * τ * u)) _, mul_left_comm]
  congr 2; rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s _ ↦ by
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma opJExt_hasDerivAt (F : ℝ → ℝ) (hF : Continuous F) (a τ ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) (t : ℝ) :
    HasDerivAt (opJExt F a τ ε zIcc w)
      (-a * τ * opJExt F a τ ε zIcc w t + τ * opJIntegrand F ε zIcc w t) t := by
  have hg : Continuous (fun s : ℝ ↦ Real.exp (a * τ * s) * opJIntegrand F ε zIcc w s) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (opJIntegrand_continuous hF ε zIcc w)
  have hI := (hg.integral_hasStrictDerivAt 0 t).hasDerivAt
  have heNeg : HasDerivAt (fun u : ℝ ↦ Real.exp (-a * τ * u))
      (-a * τ * Real.exp (-a * τ * t)) t :=
    (((hasDerivAt_id t).const_mul (-a * τ)).exp).congr_deriv (by simp; ring)
  have hfac := heNeg.mul ((hI.const_mul τ).const_add (zIcc ⟨0, by norm_num⟩))
  have hfn : ((fun u : ℝ ↦ Real.exp (-a * τ * u)) * fun x : ℝ ↦ zIcc ⟨0, by norm_num⟩ +
      τ * ∫ s in (0 : ℝ)..x, Real.exp (a * τ * s) * opJIntegrand F ε zIcc w s) =
      opJExt F a τ ε zIcc w := by ext u; exact (opJExt_eq_factored F a τ ε zIcc w u).symm
  rw [hfn] at hfac; refine hfac.congr_deriv ?_; rw [opJExt_eq_factored]
  have he1 : Real.exp (-a * τ * t) * Real.exp (a * τ * t) = 1 := by rw [← Real.exp_add]; simp
  rw [show Real.exp (-a * τ * t) * (τ * (Real.exp (a * τ * t) * opJIntegrand F ε zIcc w t)) =
    τ * ((Real.exp (-a * τ * t) * Real.exp (a * τ * t)) * opJIntegrand F ε zIcc w t) by ring,
    he1, one_mul]
  ring

/-- The friction integral operator $\mathbb{J}_z$ from Section 3.2 acting on `C([0, 1/2], ℝ)`:
`opJFun F hF a τ ε zIcc w t` equals
`z(0) exp(-a τ t) + τ ∫_0^t exp(a τ (s - t)) F(z(s - 1 + ε w(s))) ds`, clamped to `[-3/2, 0]`
for `z` and `[0, 1/2]` for `w`. -/
noncomputable def opJFun (F : ℝ → ℝ) (hF : Continuous F) (a τ ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    C(Set.Icc (0 : ℝ) (1 / 2), ℝ) where
  toFun t := opJExt F a τ ε zIcc w t.1
  continuous_toFun := (continuous_iff_continuousAt.mpr fun u ↦
    (opJExt_hasDerivAt F hF a τ ε zIcc w u).continuousAt).comp continuous_subtype_val

/-- Pointwise evaluation of `opJFun`. -/
@[simp, grind =]
theorem opJFun_apply (F : ℝ → ℝ) (hF : Continuous F) (a τ ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    opJFun F hF a τ ε zIcc w t =
      zIcc ⟨0, by norm_num⟩ * Real.exp (-a * τ * t.1) +
        τ * ∫ s in (0 : ℝ)..t.1, Real.exp (a * τ * (s - t.1)) *
          F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
            (s - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) s)))) := by rfl

/-- Unclamped derivative formula for `opJFun` on `ℝ`. -/
theorem opJFun_hasDerivAt (F : ℝ → ℝ) (hF : Continuous F) (a τ ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) (t : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ zIcc ⟨0, by norm_num⟩ * Real.exp (-a * τ * u) +
        τ * ∫ s in (0 : ℝ)..u, Real.exp (a * τ * (s - u)) *
          F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
            (s - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) s)))))
      (-a * τ * (zIcc ⟨0, by norm_num⟩ * Real.exp (-a * τ * t) +
        τ * ∫ s in (0 : ℝ)..t, Real.exp (a * τ * (s - t)) *
          F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
            (s - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) s))))) +
        τ * F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
          (t - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) t))))) t :=
  opJExt_hasDerivAt F hF a τ ε zIcc w t

private lemma opJFun_proj_hasDerivAt (F : ℝ → ℝ) (hF : Continuous F) (a τ ε : ℝ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt (fun u ↦ opJFun F hF a τ ε zIcc w (Set.projIcc 0 (1 / 2) (by norm_num) u))
      (-a * τ * opJFun F hF a τ ε zIcc w ⟨t, ht.1.le, ht.2.le⟩ +
        τ * F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
          (t - 1 + ε * w ⟨t, ht.1.le, ht.2.le⟩)))) t := by
  have hev : (fun u ↦ opJFun F hF a τ ε zIcc w (Set.projIcc 0 (1 / 2) (by norm_num) u)) =ᶠ[𝓝 t]
      opJExt F a τ ε zIcc w := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with u hu
    rw [opJFun_apply, Set.projIcc_of_mem (by norm_num) hu]; rfl
  have hwt := Set.projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) ⟨ht.1.le, ht.2.le⟩
  simpa [hwt, opJFun_apply] using (opJFun_hasDerivAt F hF a τ ε zIcc w t).congr_of_eventuallyEq hev

/-- Uniform supremum bound `|opJFun ... w t| ≤ M + τ * K₀ / 2 = K₂` when `0 ≤ a`, `0 < τ`,
`0 ≤ M`, and `|zIcc| ≤ M`. -/
theorem opJFun_abs_le {F : ℝ → ℝ} (hF : Continuous F) {a τ ε M : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hM : 0 ≤ M) (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ))
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    |opJFun F hF a τ ε zIcc w t| ≤ M + τ * supAbsOn M F / 2 := by
  let g := opJIntegrand F ε zIcc w
  let k (s : ℝ) := Real.exp (a * τ * (s - t.1))
  have hk : Continuous k :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hexp0 : Real.exp (-a * τ * t.1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := mul_nonneg (mul_nonneg ha hτ.le) t.2.1; linarith)
  have hterm1 : |zIcc ⟨0, by norm_num⟩ * Real.exp (-a * τ * t.1)| ≤ M := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_mul (hzM _) hexp0 (Real.exp_pos _).le hM).trans_eq (mul_one M)
  have hint_bd : |∫ s in (0 : ℝ)..t.1, k s * g s| ≤ supAbsOn M F * t.1 := by
    refine (intervalIntegral.abs_integral_le_integral_abs t.2.1).trans ?_
    have hmono := intervalIntegral.integral_mono_on t.2.1
      ((hk.mul (opJIntegrand_continuous hF ε zIcc w)).abs.intervalIntegrable 0 t.1)
      (intervalIntegrable_const (μ := MeasureTheory.volume)) fun s hs ↦ by
      dsimp only [Pi.mul_apply]; rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have hexps : k s ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hτ.le) (sub_nonpos.mpr hs.2))
      exact (mul_le_mul hexps (abs_le_supAbsOn hF (hzM _)) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    simpa [smul_eq_mul, mul_comm] using hmono
  have hK0_nn := supAbsOn_nonneg hM F
  have ht_le : τ * (supAbsOn M F * t.1) ≤ τ * supAbsOn M F / 2 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t.2.2 hK0_nn) hτ.le).trans_eq (by ring)
  rw [opJFun_apply]
  change |zIcc ⟨0, by norm_num⟩ * Real.exp (-a * τ * t.1) + τ * ∫ s in (0 : ℝ)..t.1, k s * g s| ≤ _
  refine (abs_add_le _ _).trans ((add_le_add hterm1 ?_).trans (add_le_add le_rfl ht_le))
  rw [abs_mul, abs_of_pos hτ]; exact mul_le_mul_of_nonneg_left hint_bd hτ.le

/-- Derivative-bounded Lipschitz membership `opJFun ... w ∈ C0LSet 0 (1/2) _ ℓ` under the repaired
threshold `τ * supAbsOn M F + a * τ * (M + τ * supAbsOn M F / 2) ≤ ℓ`. -/
theorem opJFun_mem_C0LSet {F : ℝ → ℝ} (hF : Continuous F) {a τ ε M ℓ : ℝ} (ha : 0 ≤ a)
    (hτ : 0 < τ) (hM : 0 ≤ M)
    (hℓ : τ * supAbsOn M F + a * τ * (M + τ * supAbsOn M F / 2) ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M) (w : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)) :
    opJFun F hF a τ ε zIcc w ∈ C0LSet 0 (1 / 2) (by norm_num) ℓ := by
  rw [mem_C0LSet_iff]; intro t ht
  have hd := opJFun_proj_hasDerivAt F hF a τ ε zIcc w ht
  refine ⟨hd.differentiableAt, ?_⟩; rw [hd.deriv]
  have hJbd := opJFun_abs_le hF ha hτ hM zIcc hzM w ⟨t, ht.1.le, ht.2.le⟩ (ε := ε)
  have hFbd := abs_le_supAbsOn hF (hzM (Set.projIcc (-3 / 2) 0 (by norm_num)
    (t - 1 + ε * w ⟨t, ht.1.le, ht.2.le⟩)))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_nonneg ha, abs_of_pos hτ]
  nlinarith [mul_nonneg ha hτ.le, hτ.le]

/-- The friction contraction operator $\mathbb{J}_z$ from Section 3.2 acting as a self-map on
$\mathbf{C}^{0,\ell}_0([0, 1/2])$ under `0 ≤ a`, `0 < τ`, `0 ≤ M`, and the repaired Lipschitz
threshold `τ * supAbsOn M F + a * τ * (M + τ * supAbsOn M F / 2) ≤ ℓ`. -/
noncomputable def opJ (F : ℝ → ℝ) (hF : Continuous F) (a τ ε : ℝ) {M ℓ : ℝ} (ha : 0 ≤ a)
    (hτ : 0 < τ) (hM : 0 ≤ M)
    (hℓ : τ * supAbsOn M F + a * τ * (M + τ * supAbsOn M F / 2) ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M) :
    C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ →
      C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ :=
  fun w ↦
    { toContinuousMap := opJFun F hF a τ ε zIcc w.toContinuousMap
      mem_C0L := opJFun_mem_C0LSet hF ha hτ hM hℓ zIcc hzM w.toContinuousMap
      map_zero' := by simp [opJFun_apply]
      abs_le' := opJFun_abs_le hF ha hτ hM zIcc hzM w.toContinuousMap }

/-- Pointwise evaluation of `opJ`. -/
@[simp, grind =]
theorem opJ_apply (F : ℝ → ℝ) (hF : Continuous F) (a τ ε : ℝ) {M ℓ : ℝ} (ha : 0 ≤ a)
    (hτ : 0 < τ) (hM : 0 ≤ M)
    (hℓ : τ * supAbsOn M F + a * τ * (M + τ * supAbsOn M F / 2) ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ)
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    opJ F hF a τ ε ha hτ hM hℓ zIcc hzM w t =
      zIcc ⟨0, by norm_num⟩ * Real.exp (-a * τ * t.1) +
        τ * ∫ s in (0 : ℝ)..t.1, Real.exp (a * τ * (s - t.1)) *
          F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
            (s - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) s)))) := by rfl

/-- Integral representation of `opJ` without clamping on `[-3/2, 0]` when
`|ε| ≤ 1 / (2 * (M + τ * supAbsOn M F / 2))`. -/
theorem opJ_apply_eq_integral (F : ℝ → ℝ) (hF : Continuous F) (a τ ε : ℝ) {M ℓ : ℝ} (ha : 0 ≤ a)
    (hτ : 0 < τ) (hM : 0 < M)
    (hℓ : τ * supAbsOn M F + a * τ * (M + τ * supAbsOn M F / 2) ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M) {z : ℝ → ℝ}
    (hz_eq : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, zIcc t = z t.1)
    (hε : |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F / 2)))
    (w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ)
    (t : Set.Icc (0 : ℝ) (1 / 2)) :
    opJ F hF a τ ε ha hτ hM.le hℓ zIcc hzM w t =
      z 0 * Real.exp (-a * τ * t.1) +
        τ * ∫ s in (0 : ℝ)..t.1, Real.exp (a * τ * (s - t.1)) *
          F (z (s - 1 + ε * w (Set.projIcc 0 (1 / 2) (by norm_num) s))) := by
  have hK₂ : 0 < M + τ * supAbsOn M F / 2 := by have := supAbsOn_nonneg hM.le F; positivity
  rw [opJ_apply, ← hz_eq ⟨0, by norm_num⟩]; congr 2
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le t.2.1] at hs
  have hs0 : s ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hs.1, hs.2.trans t.2.2⟩
  have hmem := delayArg_mem_hist hK₂ hε hs0 (w.abs_le ⟨s, hs0⟩)
  rw [Set.projIcc_of_mem (by norm_num) hs0, Set.projIcc_of_mem (by norm_num) hmem, hz_eq]

/-- Interior derivative of `opJ ... w` on `(0, 1/2)` (extended by projection outside `[0, 1/2]`).
-/
theorem hasDerivAt_opJ (F : ℝ → ℝ) (hF : Continuous F) (a τ ε : ℝ) {M ℓ : ℝ} (ha : 0 ≤ a)
    (hτ : 0 < τ) (hM : 0 ≤ M)
    (hℓ : τ * supAbsOn M F + a * τ * (M + τ * supAbsOn M F / 2) ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    HasDerivAt
      (fun u ↦ opJ F hF a τ ε ha hτ hM hℓ zIcc hzM w (Set.projIcc 0 (1 / 2) (by norm_num) u))
      (-a * τ * opJ F hF a τ ε ha hτ hM hℓ zIcc hzM w ⟨t, ht.1.le, ht.2.le⟩ +
        τ * F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
          (t - 1 + ε * w ⟨t, ht.1.le, ht.2.le⟩)))) t :=
  opJFun_proj_hasDerivAt F hF a τ ε zIcc w.toContinuousMap ht

/-! ### Repaired Proposition 2: contraction of `opJ` -/

private lemma abs_F_sub_F_le {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {M : ℝ}
    {ξ₁ ξ₂ : ℝ} (hξ₁ : |ξ₁| ≤ M) (hξ₂ : |ξ₂| ≤ M) :
    |F ξ₁ - F ξ₂| ≤ supAbsOn M (deriv F) * |ξ₁ - ξ₂| := by
  have hbd : ∀ ξ ∈ Set.Icc (-M) M, ‖deriv F ξ‖ ≤ supAbsOn M (deriv F) := fun ξ hξ ↦ by
    rw [Real.norm_eq_abs]; exact abs_le_supAbsOn hF.continuous_deriv_one (abs_le.mpr hξ)
  simpa [Real.norm_eq_abs] using (convex_Icc (-M) M).norm_image_sub_le_of_norm_deriv_le
    (fun ξ _ ↦ (hF.differentiable (by norm_num)) ξ) hbd (abs_le.mp hξ₂) (abs_le.mp hξ₁)

private lemma eps_le_inv_two_K2J {F : ℝ → ℝ} {a τ ε M ℓ : ℝ}
    (hε : |ε| ≤ if τ * (1 + a * τ / 2) * ℓ * supAbsOn M (deriv F) = 0 then
        1 / (2 * (M + τ * supAbsOn M F / 2))
      else min (1 / (2 * (M + τ * supAbsOn M F / 2)))
        (1 / (τ * (1 + a * τ / 2) * ℓ * supAbsOn M (deriv F)))) :
    |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F / 2)) := by
  split_ifs at hε; exacts [hε, hε.trans (min_le_left _ _)]

private lemma opJ_integrand_sub_le {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F) {τ ε M ℓ : ℝ}
    (hM : 0 < M) (hK₂ : 0 < M + τ * supAbsOn M F / 2) (hℓ_nn : 0 ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzLip : ∀ u v : Set.Icc (-3 / 2 : ℝ) 0, |zIcc u - zIcc v| ≤ ℓ * |u.1 - v.1|)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hε : |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F / 2)))
    (w₁ w₂ : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num) (s - 1 + ε * w₁ ⟨s, hs⟩))) -
        F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num) (s - 1 + ε * w₂ ⟨s, hs⟩)))| ≤
      (|ε| * ℓ * supAbsOn M (deriv F) / 2) * dist w₁ w₂ := by
  have hK₁_nn := supAbsOn_nonneg hM.le (deriv F)
  have hm₁ := delayArg_mem_hist hK₂ hε hs (w₁.abs_le ⟨s, hs⟩)
  have hm₂ := delayArg_mem_hist hK₂ hε hs (w₂.abs_le ⟨s, hs⟩)
  rw [Set.projIcc_of_mem (by norm_num) hm₁, Set.projIcc_of_mem (by norm_num) hm₂]
  have hdiff : |(s - 1 + ε * w₁ ⟨s, hs⟩) - (s - 1 + ε * w₂ ⟨s, hs⟩)| =
      |ε| * |w₁ ⟨s, hs⟩ - w₂ ⟨s, hs⟩| := by
    rw [show (s - 1 + ε * w₁ ⟨s, hs⟩) - (s - 1 + ε * w₂ ⟨s, hs⟩) =
      ε * (w₁ ⟨s, hs⟩ - w₂ ⟨s, hs⟩) by ring, abs_mul]
  have hlip : |zIcc ⟨_, hm₁⟩ - zIcc ⟨_, hm₂⟩| ≤ ℓ * (|ε| * ((1 / 2 : ℝ) * dist w₁ w₂)) :=
    (hzLip ⟨_, hm₁⟩ ⟨_, hm₂⟩).trans <| mul_le_mul_of_nonneg_left (by
      rw [hdiff]; exact mul_le_mul_of_nonneg_left (C0LZeroFun.abs_sub_le_half_dist w₁ w₂ ⟨s, hs⟩)
        (abs_nonneg _)) hℓ_nn
  exact (abs_F_sub_F_le hF (hzM _) (hzM _)).trans
    ((mul_le_mul_of_nonneg_left hlip hK₁_nn).trans_eq (by ring))

/-- Pointwise and derivative contraction estimate for `opJ` assuming `ℓ`-Lipschitz `zIcc`. -/
theorem opJ_dist_le_of_lipschitz (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (a τ ε : ℝ) {M ℓ : ℝ}
    (ha : 0 ≤ a) (hτ : 0 < τ) (hM : 0 < M)
    (hℓ : τ * supAbsOn M F + a * τ * (M + τ * supAbsOn M F / 2) ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzLip : ∀ u v : Set.Icc (-3 / 2 : ℝ) 0, |zIcc u - zIcc v| ≤ ℓ * |u.1 - v.1|)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hε₁ : |ε| ≤ 1 / (2 * (M + τ * supAbsOn M F / 2)))
    (w₁ w₂ : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ) :
    dist (opJ F hF.continuous a τ ε ha hτ hM.le hℓ zIcc hzM w₁)
        (opJ F hF.continuous a τ ε ha hτ hM.le hℓ zIcc hzM w₂) ≤
      (|ε| * τ * (1 + a * τ / 2) * ℓ * supAbsOn M (deriv F) / 2) * dist w₁ w₂ := by
  have hK₀_nn := supAbsOn_nonneg hM.le F; have hK₁_nn := supAbsOn_nonneg hM.le (deriv F)
  have hK₂ : 0 < M + τ * supAbsOn M F / 2 := by positivity
  have hℓ_nn : 0 ≤ ℓ := le_trans (by positivity) hℓ
  set C : ℝ := (|ε| * ℓ * supAbsOn M (deriv F) / 2) * dist w₁ w₂
  have hC_nn : 0 ≤ C := by positivity
  let e (w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ) (s : ℝ) : ℝ :=
    opJIntegrand F ε zIcc w.toContinuousMap s
  have he (w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ) :
      Continuous (e w) := opJIntegrand_continuous hF.continuous ε zIcc w.toContinuousMap
  have hpt (t : Set.Icc (0 : ℝ) (1 / 2)) :
      |opJ F hF.continuous a τ ε ha hτ hM.le hℓ zIcc hzM w₁ t -
        opJ F hF.continuous a τ ε ha hτ hM.le hℓ zIcc hzM w₂ t| ≤ (τ / 2) * C := by
    let k (s : ℝ) := Real.exp (a * τ * (s - t.1))
    have hk : Continuous k :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
    have hg (w) : IntervalIntegrable (fun s ↦ k s * e w s) MeasureTheory.volume 0 t.1 :=
      (hk.mul (he w)).intervalIntegrable 0 t.1
    have hdiff : opJ F hF.continuous a τ ε ha hτ hM.le hℓ zIcc hzM w₁ t -
        opJ F hF.continuous a τ ε ha hτ hM.le hℓ zIcc hzM w₂ t =
        τ * ∫ s in (0 : ℝ)..t.1, k s * (e w₁ s - e w₂ s) := by
      rw [opJ_apply, opJ_apply]
      change (_ + τ * ∫ s in (0 : ℝ)..t.1, k s * e w₁ s) -
        (_ + τ * ∫ s in (0 : ℝ)..t.1, k s * e w₂ s) = _
      rw [add_sub_add_left_eq_sub, ← mul_sub, ← intervalIntegral.integral_sub (hg w₁) (hg w₂)]
      congr 1; exact intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hdiff, abs_mul, abs_of_pos hτ]
    have hint : |∫ s in (0 : ℝ)..t.1, k s * (e w₁ s - e w₂ s)| ≤ C * t.1 := by
      refine (intervalIntegral.abs_integral_le_integral_abs t.2.1).trans ?_
      have hint_f : IntervalIntegrable (fun s ↦ |k s * (e w₁ s - e w₂ s)|)
          MeasureTheory.volume 0 t.1 :=
        (hk.mul ((he w₁).sub (he w₂))).abs.intervalIntegrable 0 t.1
      have hmono := intervalIntegral.integral_mono_on t.2.1 hint_f
        (intervalIntegrable_const (μ := MeasureTheory.volume)) fun s hs ↦ by
        have hs0 : s ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hs.1, hs.2.trans t.2.2⟩
        dsimp only [k, e, opJIntegrand]
        rw [abs_mul, abs_of_pos (Real.exp_pos _), Set.projIcc_of_mem (by norm_num) hs0]
        have hexps : Real.exp (a * τ * (s - t.1)) ≤ 1 := Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hτ.le) (sub_nonpos.mpr hs.2))
        exact (mul_le_mul hexps (opJ_integrand_sub_le hF hM hK₂ hℓ_nn zIcc hzLip hzM hε₁
          w₁ w₂ hs0) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hmono
      exact hmono
    exact (mul_le_mul_of_nonneg_left hint hτ.le).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left t.2.2 hC_nn) hτ.le).trans_eq (by ring))
  refine (C0LZeroFun.dist_le_iff _ _).mpr fun t ht ↦ ?_
  rw [C0LZeroFun.deriv_sub _ _ ht,
    (hasDerivAt_opJ F hF.continuous a τ ε ha hτ hM.le hℓ zIcc hzM w₁ ht).deriv,
    (hasDerivAt_opJ F hF.continuous a τ ε ha hτ hM.le hℓ zIcc hzM w₂ ht).deriv]
  let tIcc : Set.Icc (0 : ℝ) (1 / 2) := ⟨t, ht.1.le, ht.2.le⟩
  set J₁ := opJ F hF.continuous a τ ε ha hτ hM.le hℓ zIcc hzM w₁ tIcc
  set J₂ := opJ F hF.continuous a τ ε ha hτ hM.le hℓ zIcc hzM w₂ tIcc
  set F₁ := F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num) (t - 1 + ε * w₁ tIcc)))
  set F₂ := F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num) (t - 1 + ε * w₂ tIcc)))
  rw [show (-a * τ * J₁ + τ * F₁) - (-a * τ * J₂ + τ * F₂) =
    -(a * τ) * (J₁ - J₂) + τ * (F₁ - F₂) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg ha hτ.le), abs_of_pos hτ]
  calc a * τ * |J₁ - J₂| + τ * |F₁ - F₂|
      ≤ a * τ * ((τ / 2) * C) + τ * C :=
        add_le_add (mul_le_mul_of_nonneg_left (hpt tIcc) (mul_nonneg ha hτ.le))
          (mul_le_mul_of_nonneg_left
            (opJ_integrand_sub_le hF hM hK₂ hℓ_nn zIcc hzLip hzM hε₁ w₁ w₂ tIcc.2) hτ.le)
    _ = (|ε| * τ * (1 + a * τ / 2) * ℓ * supAbsOn M (deriv F) / 2) * dist w₁ w₂ := by
        dsimp [C]; ring

/-- `opJ` is a `1/2`-contraction on `C0LZeroFun (zIcc ⟨0, _⟩) (M + τ * supAbsOn M F / 2) ℓ`
assuming `zIcc` is `ℓ`-Lipschitz and `|ε| ≤ ε₀`. -/
theorem opJ_contracting_of_lipschitz (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (a τ ε : ℝ) {M ℓ : ℝ}
    (ha : 0 ≤ a) (hτ : 0 < τ) (hM : 0 < M)
    (hℓ : τ * supAbsOn M F + a * τ * (M + τ * supAbsOn M F / 2) ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzLip : ∀ u v : Set.Icc (-3 / 2 : ℝ) 0, |zIcc u - zIcc v| ≤ ℓ * |u.1 - v.1|)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
    (hε : |ε| ≤ if τ * (1 + a * τ / 2) * ℓ * supAbsOn M (deriv F) = 0 then
        1 / (2 * (M + τ * supAbsOn M F / 2))
      else min (1 / (2 * (M + τ * supAbsOn M F / 2)))
        (1 / (τ * (1 + a * τ / 2) * ℓ * supAbsOn M (deriv F)))) :
    ContractingWith (1 / 2 : ℝ≥0)
      (opJ F hF.continuous a τ ε ha hτ hM.le hℓ zIcc hzM) := by
  set K₀ := supAbsOn M F; set K₁ := supAbsOn M (deriv F)
  have hK₀_nn := supAbsOn_nonneg hM.le F; have hK₁_nn := supAbsOn_nonneg hM.le (deriv F)
  have hℓ_nn : 0 ≤ ℓ := le_trans (by positivity) hℓ
  have hε₁ := eps_le_inv_two_K2J hε
  have hfac : |ε| * τ * (1 + a * τ / 2) * ℓ * K₁ / 2 ≤ 1 / 2 := by
    split_ifs at hε with hzero
    · rw [show |ε| * τ * (1 + a * τ / 2) * ℓ * K₁ / 2 =
        |ε| * (τ * (1 + a * τ / 2) * ℓ * K₁) / 2 by ring, hzero]; norm_num
    · have hprod_pos : 0 < τ * (1 + a * τ / 2) * ℓ * K₁ :=
        lt_of_le_of_ne (by positivity) (Ne.symm hzero)
      have hε₂ := mul_le_mul_of_nonneg_right (hε.trans (min_le_right _ _)) hprod_pos.le
      rw [one_div_mul_cancel hprod_pos.ne'] at hε₂; linarith
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  exact (opJ_dist_le_of_lipschitz F hF a τ ε ha hτ hM hℓ zIcc hzLip hzM hε₁ w₁ w₂).trans
    (by simpa using mul_le_mul_of_nonneg_right hfac (dist_nonneg (x := w₁) (y := w₂)))

/-- Explicit threshold version of repaired **Proposition 2**: for `F` of class
`C^1`, `a ≥ 0`, `τ > 0`, `M > 1`, `ℓ ≥ τ K₀ + a τ (M + τ K₀ / 2)`, and `zIcc ∈ C0LSet (-3/2) 0 _ ℓ`
with `|zIcc| ≤ M`, there is an explicit `ε₀ > 0` such that `opJ` is a `1 / 2`-contraction for all
`|ε| ≤ ε₀`. -/
theorem proposition_2_friction_contraction_explicit (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F)
    {a τ M ℓ : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ) (hM : 1 < M)
    (hℓ : τ * supAbsOn M F + a * τ * (M + τ * supAbsOn M F / 2) ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzL : zIcc ∈ C0LSet (-3 / 2) 0 (by norm_num) ℓ)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M) :
    let K₀ := supAbsOn M F
    let K₁ := supAbsOn M (deriv F)
    let K₂ := M + τ * K₀ / 2
    let ε₀ := if τ * (1 + a * τ / 2) * ℓ * K₁ = 0 then 1 / (2 * K₂)
      else min (1 / (2 * K₂)) (1 / (τ * (1 + a * τ / 2) * ℓ * K₁))
    0 < ε₀ ∧ ∀ (ε : ℝ), |ε| ≤ ε₀ →
      ContractingWith (1 / 2 : ℝ≥0)
        (opJ F hF.continuous a τ ε ha hτ (by linarith) hℓ zIcc hzM) := by
  intro K₀ K₁ K₂ ε₀
  have hM0 : 0 < M := by linarith
  have hK₀_nn := supAbsOn_nonneg hM0.le F; have hK₁_nn := supAbsOn_nonneg hM0.le (deriv F)
  have hℓ_nn : 0 ≤ ℓ := le_trans (by positivity) hℓ
  refine ⟨?_, fun ε hε ↦ opJ_contracting_of_lipschitz F hF a τ ε ha hτ hM0 hℓ zIcc
    (lipschitz_of_mem_C0LSet hzL) hzM hε⟩
  dsimp [ε₀]; split_ifs with hzero
  · positivity
  · exact lt_min (by positivity)
      (one_div_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hzero)))

/-- Repaired **Proposition 2**: there exists `ε₀ > 0` such that for every `|ε| ≤ ε₀`,
`opJ` is a `1/2`-contraction on
`C0LZeroFun (zIcc ⟨0, _⟩) (M + τ * supAbsOn M F / 2) ℓ`. -/
theorem proposition_2_friction_contraction (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {a τ M ℓ : ℝ}
    (ha : 0 ≤ a) (hτ : 0 < τ) (hM : 1 < M)
    (hℓ : τ * supAbsOn M F + a * τ * (M + τ * supAbsOn M F / 2) ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ))
    (hzL : zIcc ∈ C0LSet (-3 / 2) 0 (by norm_num) ℓ)
    (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| ≤ ε₀ →
      ContractingWith (1 / 2 : ℝ≥0)
        (opJ F hF.continuous a τ ε ha hτ (by linarith) hℓ zIcc hzM) ∧
      ∀ w₁ w₂ : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ,
        dist (opJ F hF.continuous a τ ε ha hτ (by linarith) hℓ zIcc hzM w₁)
          (opJ F hF.continuous a τ ε ha hτ (by linarith) hℓ zIcc hzM w₂) ≤
            (1 / 2 : ℝ) * dist w₁ w₂ := by
  have hprop := proposition_2_friction_contraction_explicit F hF ha hτ hM hℓ zIcc hzL hzM
  exact ⟨_, hprop.1, fun ε hε ↦ ⟨hprop.2 ε hε, fun w₁ w₂ ↦
    by simpa using (hprop.2 ε hε).dist_le_mul w₁ w₂⟩⟩

/-! ### Friction Half-Stroboscopic map (lines 1042–1055) -/

private noncomputable def constC0LJ {F : ℝ → ℝ} {a τ M ℓ : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
    (hM : 0 ≤ M) (hℓ : τ * supAbsOn M F + a * τ * (M + τ * supAbsOn M F / 2) ≤ ℓ)
    (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M) :
    C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ :=
  have hK₀ := supAbsOn_nonneg hM F
  { toContinuousMap := ContinuousMap.const (Set.Icc (0 : ℝ) (1 / 2)) (zIcc ⟨0, by norm_num⟩)
    mem_C0L := const_mem_C0LSet (by norm_num) (le_trans (by positivity) hℓ) _
    map_zero' := rfl
    abs_le' := fun _ ↦ by
      simp only [ContinuousMap.const_apply]; nlinarith [hzM ⟨0, by norm_num⟩] }

section HalfStroboscopicJ

variable (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {a τ ε M ℓ : ℝ} (ha : 0 ≤ a) (hτ : 0 < τ)
  (hM : 1 < M) (hℓ : τ * supAbsOn M F + a * τ * (M + τ * supAbsOn M F / 2) ≤ ℓ)
  (zIcc : C(Set.Icc (-3 / 2 : ℝ) 0, ℝ)) (hzM : ∀ t : Set.Icc (-3 / 2 : ℝ) 0, |zIcc t| ≤ M)
  (hc : ContractingWith (1 / 2 : ℝ≥0)
    (opJ F hF.continuous a τ ε ha hτ (by linarith) hℓ zIcc hzM))

/-- The friction **Half-Stroboscopic map** $\Psi_\varepsilon(z) \in \mathbf{C}^{0,\ell}_0([0, 1/2])$
obtained as the unique Banach fixed point of `opJ` under `ContractingWith`. -/
noncomputable def halfStroboscopicJ :
    C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ :=
  let : Nonempty (C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ) :=
    ⟨constC0LJ ha hτ (by linarith) hℓ zIcc hzM⟩
  hc.fixedPoint _

/-- Fixed-point equation `opJ ... (halfStroboscopicJ ...) = halfStroboscopicJ ...`. -/
@[simp]
theorem halfStroboscopicJ_fixed :
    opJ F hF.continuous a τ ε ha hτ (by linarith) hℓ zIcc hzM
        (halfStroboscopicJ F hF ha hτ hM hℓ zIcc hzM hc) =
      halfStroboscopicJ F hF ha hτ hM hℓ zIcc hzM hc :=
  let : Nonempty (C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ) :=
    ⟨constC0LJ ha hτ (by linarith) hℓ zIcc hzM⟩
  hc.fixedPoint_isFixedPt

/-- Pointwise fixed-point integral equation satisfied by `halfStroboscopicJ`. -/
theorem halfStroboscopicJ_apply (t : Set.Icc (0 : ℝ) (1 / 2)) :
    halfStroboscopicJ F hF ha hτ hM hℓ zIcc hzM hc t =
      zIcc ⟨0, by norm_num⟩ * Real.exp (-a * τ * t.1) +
        τ * ∫ s in (0 : ℝ)..t.1, Real.exp (a * τ * (s - t.1)) *
          F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
            (s - 1 + ε * halfStroboscopicJ F hF ha hτ hM hℓ zIcc hzM hc
              (Set.projIcc 0 (1 / 2) (by norm_num) s)))) :=
  (congrArg (fun f ↦ f t) (halfStroboscopicJ_fixed F hF ha hτ hM hℓ zIcc hzM hc)).symm

/-- Uniqueness of the fixed point `halfStroboscopicJ`. -/
theorem halfStroboscopicJ_unique
    {w : C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ}
    (hw : opJ F hF.continuous a τ ε ha hτ (by linarith) hℓ zIcc hzM w = w) :
    w = halfStroboscopicJ F hF ha hτ hM hℓ zIcc hzM hc :=
  let : Nonempty (C0LZeroFun (zIcc ⟨0, by norm_num⟩) (M + τ * supAbsOn M F / 2) ℓ) :=
    ⟨constC0LJ ha hτ (by linarith) hℓ zIcc hzM⟩
  hc.fixedPoint_unique hw

/-- Boundary-inclusive `HasDerivWithinAt` on `[0, 1/2]` for `halfStroboscopicJ`. -/
theorem halfStroboscopicJ_hasDerivWithinAt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    HasDerivWithinAt
      (fun u ↦ halfStroboscopicJ F hF ha hτ hM hℓ zIcc hzM hc
        (Set.projIcc 0 (1 / 2) (by norm_num) u))
      (-a * τ * halfStroboscopicJ F hF ha hτ hM hℓ zIcc hzM hc ⟨t, ht⟩ +
        τ * F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
          (t - 1 + ε * halfStroboscopicJ F hF ha hτ hM hℓ zIcc hzM hc ⟨t, ht⟩))))
      (Set.Icc (0 : ℝ) (1 / 2)) t := by
  let ψ := halfStroboscopicJ F hF ha hτ hM hℓ zIcc hzM hc
  have hraw := opJFun_hasDerivAt F hF.continuous a τ ε zIcc ψ.toContinuousMap t
  have heq : Set.EqOn (fun u ↦ ψ (Set.projIcc 0 (1 / 2) (by norm_num) u))
      (fun u : ℝ ↦ zIcc ⟨0, by norm_num⟩ * Real.exp (-a * τ * u) +
        τ * ∫ s in (0 : ℝ)..u, Real.exp (a * τ * (s - u)) *
          F (zIcc (Set.projIcc (-3 / 2) 0 (by norm_num)
            (s - 1 + ε * ψ.toContinuousMap (Set.projIcc 0 (1 / 2) (by norm_num) s)))))
      (Set.Icc (0 : ℝ) (1 / 2)) := fun u hu ↦ by
    change ψ (Set.projIcc 0 (1 / 2) (by norm_num) u) = _
    rw [Set.projIcc_of_mem (by norm_num) hu]
    exact halfStroboscopicJ_apply F hF ha hτ hM hℓ zIcc hzM hc ⟨u, hu⟩
  have hwt := Set.projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1 / 2) ht
  have heq_t := (heq ht).symm; dsimp only at heq_t
  rw [hwt] at heq_t
  refine ((hraw.hasDerivWithinAt (s := Set.Icc (0 : ℝ) (1 / 2))).congr heq (heq ht)).congr_deriv ?_
  rw [heq_t]; change _ = -a * τ * ψ ⟨t, ht⟩ + _
  rw [show ψ.toContinuousMap (Set.projIcc 0 (1 / 2) (by norm_num) t) = ψ ⟨t, ht⟩ by
    dsimp [ψ]; rw [hwt]]

end HalfStroboscopicJ

/-! ### Inductive half-step history and local/global solutions of Eq. `\eqref{withfriction}` -/

/-- Restriction of a function continuous on `[-3/2, 0]` to `C(Set.Icc (-3/2 : ℝ) 0, ℝ)`. -/
noncomputable def histWindowJ (z : ℝ → ℝ) (hz : ContinuousOn z (Set.Icc (-3 / 2 : ℝ) 0)) :
    C(Set.Icc (-3 / 2 : ℝ) 0, ℝ) where
  toFun t := z t.1
  continuous_toFun := continuousOn_iff_continuous_domRestrict.mp hz

/-- Pointwise evaluation of `histWindowJ`. -/
@[simp, grind =]
theorem histWindowJ_apply (z : ℝ → ℝ) (hz : ContinuousOn z (Set.Icc (-3 / 2 : ℝ) 0))
    (t : Set.Icc (-3 / 2 : ℝ) 0) :
    histWindowJ z hz t = z t.1 := by rfl

private lemma stepGlue_continuousOnJ {prev : ℝ → ℝ} {ψ : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)}
    {a : ℝ} (hprev : ContinuousOn prev (Set.Icc (a + 1 / 2) 0))
    (hmatch : ψ ⟨0, by norm_num⟩ = prev 0) :
    ContinuousOn (fun t : ℝ ↦ if t ≤ -(1 / 2 : ℝ) then prev (t + 1 / 2) else
      ψ (Set.projIcc 0 (1 / 2) (by norm_num) (t + 1 / 2))) (Set.Icc a 0) := by
  refine ContinuousOn.if (fun t ht ↦ ?_)
    (hprev.comp (continuous_id.add continuous_const).continuousOn fun t ht ↦ by
      rw [show closure {s : ℝ | s ≤ -(1 / 2 : ℝ)} = Set.Iic (-(1 / 2 : ℝ)) from
        isClosed_Iic.closure_eq] at ht
      exact ⟨by linarith [ht.1.1], by linarith [show t ≤ -(1 / 2 : ℝ) from ht.2]⟩)
    (ψ.continuous.comp (continuous_projIcc.comp (continuous_id.add continuous_const))).continuousOn
  rw [show {u : ℝ | u ≤ -(1 / 2 : ℝ)} = Set.Iic (-(1 / 2 : ℝ)) from rfl, frontier_Iic] at ht
  rcases ht with ⟨_, rfl : t = -(1 / 2)⟩
  rw [show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
    Set.projIcc_of_mem (by norm_num) (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2))]
  exact hmatch.symm

private lemma stepGlue_lipschitzJ {prev : ℝ → ℝ} {ψ : C(Set.Icc (0 : ℝ) (1 / 2), ℝ)}
    {a ℓ : ℝ} (ha : a ≤ -(1 / 2 : ℝ))
    (hprev : ∀ u ∈ Set.Icc (a + 1 / 2) 0, ∀ v ∈ Set.Icc (a + 1 / 2) 0,
      |prev u - prev v| ≤ ℓ * |u - v|)
    (hψ : ψ ∈ C0LSet 0 (1 / 2) (by norm_num) ℓ) (hmatch : ψ ⟨0, by norm_num⟩ = prev 0) :
    let f : ℝ → ℝ := fun t ↦ if t ≤ -(1 / 2 : ℝ) then prev (t + 1 / 2) else
      ψ (Set.projIcc 0 (1 / 2) (by norm_num) (t + 1 / 2))
    ∀ u ∈ Set.Icc a 0, ∀ v ∈ Set.Icc a 0, |f u - f v| ≤ ℓ * |u - v| := by
  intro f u hu v hv
  have hψ_lip : ∀ s₁ ∈ Set.Icc (-(1 / 2 : ℝ)) 0, ∀ s₂ ∈ Set.Icc (-(1 / 2 : ℝ)) 0,
      |ψ (Set.projIcc 0 (1 / 2) (by norm_num) (s₁ + 1 / 2)) -
        ψ (Set.projIcc 0 (1 / 2) (by norm_num) (s₂ + 1 / 2))| ≤ ℓ * |s₁ - s₂| :=
    fun s₁ hs₁ s₂ hs₂ ↦ by
      have hs₁' : s₁ + 1 / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
      have hs₂' : s₂ + 1 / 2 ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
      rw [Set.projIcc_of_mem (by norm_num) hs₁', Set.projIcc_of_mem (by norm_num) hs₂']
      simpa [show (s₁ + 1 / 2) - (s₂ + 1 / 2) = s₁ - s₂ by ring] using
        lipschitz_of_mem_C0LSet hψ ⟨s₁ + 1 / 2, hs₁'⟩ ⟨s₂ + 1 / 2, hs₂'⟩
  have hprev_lip : ∀ s₁ ∈ Set.Icc a (-(1 / 2 : ℝ)), ∀ s₂ ∈ Set.Icc a (-(1 / 2 : ℝ)),
      |prev (s₁ + 1 / 2) - prev (s₂ + 1 / 2)| ≤ ℓ * |s₁ - s₂| := fun s₁ hs₁ s₂ hs₂ ↦ by
    simpa [show (s₁ + 1 / 2) - (s₂ + 1 / 2) = s₁ - s₂ by ring] using
      hprev (s₁ + 1 / 2) ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩
        (s₂ + 1 / 2) ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩
  have hcross : ∀ x ∈ Set.Icc a 0, ∀ y ∈ Set.Icc a 0,
      x ≤ -(1 / 2 : ℝ) → -(1 / 2 : ℝ) < y → |f x - f y| ≤ ℓ * |x - y| :=
    fun x hx y hy hx1 hy2 ↦ by
      have hx_le : |f x - f (-(1 / 2 : ℝ))| ≤ ℓ * (-(1 / 2 : ℝ) - x) := by
        dsimp [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd (le_rfl : -(1 / 2 : ℝ) ≤ -(1 / 2)) h]
        have h1 := hprev_lip x ⟨hx.1, hx1⟩ (-(1 / 2)) ⟨ha, le_rfl⟩
        rwa [abs_of_nonpos (by linarith : x - -(1 / 2) ≤ 0), neg_sub] at h1
      have hy_le : |f (-(1 / 2 : ℝ)) - f y| ≤ ℓ * (y - -(1 / 2 : ℝ)) := by
        dsimp [f]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_rfl : -(1 / 2 : ℝ) ≤ -(1 / 2)) h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hy2)]
        have h1 := hψ_lip (-(1 / 2)) ⟨le_rfl, by norm_num⟩ y ⟨hy2.le, hy.2⟩
        rw [show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Set.projIcc_of_mem (by norm_num)
          (by norm_num : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2)), hmatch] at h1
        rw [show -(1 / 2 : ℝ) + 1 / 2 = 0 by norm_num]
        rwa [abs_of_nonpos (by linarith : -(1 / 2 : ℝ) - y ≤ 0), neg_sub] at h1
      rw [abs_of_neg (by linarith : x - y < 0)]
      linarith [(abs_sub_le (f x) (f (-(1 / 2 : ℝ))) (f y)).trans (add_le_add hx_le hy_le)]
  rcases le_or_gt u (-(1 / 2 : ℝ)) with hu1 | hu2 <;>
  rcases le_or_gt v (-(1 / 2 : ℝ)) with hv1 | hv2
  · dsimp [f]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hu1 h, ite_eq_left_iff.mpr fun h ↦ absurd hv1 h]
    exact hprev_lip u ⟨hu.1, hu1⟩ v ⟨hv.1, hv1⟩
  · exact hcross u hu v hv hu1 hv2
  · rw [abs_sub_comm (f u), abs_sub_comm u]; exact hcross v hv u hu hv1 hu2
  · dsimp [f]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hu2),
      ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hv2)]
    exact hψ_lip u ⟨hu2.le, hu.2⟩ v ⟨hv2.le, hv.2⟩

section StepPsiJ

variable (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {a τ ε M ℓ : ℝ}
  (ha : 0 ≤ a) (hτ : 0 < τ) (hM : 1 < M)
  (hℓ : τ * supAbsOn M F + a * τ * (M + τ * supAbsOn M F / 2) ≤ ℓ)
  (hε : |ε| ≤ if τ * (1 + a * τ / 2) * ℓ * supAbsOn M (deriv F) = 0 then
      1 / (2 * (M + τ * supAbsOn M F / 2))
    else min (1 / (2 * (M + τ * supAbsOn M F / 2)))
      (1 / (τ * (1 + a * τ / 2) * ℓ * supAbsOn M (deriv F))))

private noncomputable def stepPsiJ (prev : ℝ → ℝ) : C(Set.Icc (0 : ℝ) (1 / 2), ℝ) :=
  @dite _ (ContinuousOn prev (Set.Icc (-3 / 2 : ℝ) 0) ∧
      (∀ u v : Set.Icc (-3 / 2 : ℝ) 0, |prev u.1 - prev v.1| ≤ ℓ * |u.1 - v.1|) ∧
      (∀ s : Set.Icc (-3 / 2 : ℝ) 0, |prev s.1| ≤ M))
    (Classical.propDecidable _)
    (fun hprev ↦
      let zIcc := histWindowJ prev hprev.1
      let hc := opJ_contracting_of_lipschitz F hF a τ ε ha hτ (by linarith) hℓ zIcc
        hprev.2.1 hprev.2.2 hε
      (halfStroboscopicJ F hF ha hτ hM hℓ zIcc hprev.2.2 hc).toContinuousMap)
    (fun _ ↦ ContinuousMap.const (Set.Icc (0 : ℝ) (1 / 2)) (prev 0))

private lemma stepPsiJ_zero (prev : ℝ → ℝ) :
    stepPsiJ F hF ha hτ hM hℓ hε prev ⟨0, by norm_num⟩ = prev 0 := by
  classical
  dsimp only [stepPsiJ]; split_ifs with hprev
  · exact (halfStroboscopicJ F hF ha hτ hM hℓ (histWindowJ prev hprev.1) hprev.2.2
      (opJ_contracting_of_lipschitz F hF a τ ε ha hτ (by linarith) hℓ
        (histWindowJ prev hprev.1) hprev.2.1 hprev.2.2 hε)).map_zero'
  · rfl

private lemma stepPsiJ_mem_C0LSet (prev : ℝ → ℝ) :
    stepPsiJ F hF ha hτ hM hℓ hε prev ∈ C0LSet 0 (1 / 2) (by norm_num) ℓ := by
  classical
  dsimp only [stepPsiJ]; split_ifs with hprev
  · exact (halfStroboscopicJ F hF ha hτ hM hℓ (histWindowJ prev hprev.1) hprev.2.2
      (opJ_contracting_of_lipschitz F hF a τ ε ha hτ (by linarith) hℓ
        (histWindowJ prev hprev.1) hprev.2.1 hprev.2.2 hε)).mem_C0L
  · have hK₀_nn := supAbsOn_nonneg (by linarith : 0 ≤ M) F
    exact const_mem_C0LSet (by norm_num) (le_trans (by positivity) hℓ) (prev 0)

private lemma stepPsiJ_eq_halfStroboscopicJ {prev : ℝ → ℝ}
    (hc0 : ContinuousOn prev (Set.Icc (-3 / 2 : ℝ) 0))
    (hlip : ∀ u v : Set.Icc (-3 / 2 : ℝ) 0, |prev u.1 - prev v.1| ≤ ℓ * |u.1 - v.1|)
    (hbd : ∀ s : Set.Icc (-3 / 2 : ℝ) 0, |prev s.1| ≤ M) :
    stepPsiJ F hF ha hτ hM hℓ hε prev =
      (halfStroboscopicJ F hF ha hτ hM hℓ (histWindowJ prev hc0) hbd
        (opJ_contracting_of_lipschitz F hF a τ ε ha hτ (by linarith) hℓ
          (histWindowJ prev hc0) hlip hbd hε)).toContinuousMap := by
  classical
  dsimp only [stepPsiJ]; split_ifs with h; exacts [rfl, absurd ⟨hc0, hlip, hbd⟩ h]

end StepPsiJ

/-- Inductive half-step history sequence $x_{m/2} : [-3/2 - m/2, 0] \to \mathbb{R}$ for Eq.
`\eqref{withfriction}` (Section 3.2, lines 1056–1057). -/
noncomputable def halfStepHistoryJ (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (a τ ε M ℓ : ℝ)
    (ha : 0 ≤ a) (hτ : 0 < τ) (hM : 1 < M)
    (hℓ : τ * supAbsOn M F + a * τ * (M + τ * supAbsOn M F / 2) ≤ ℓ)
    (x₀ : ℝ → ℝ) (hx₀_cont : ContinuousOn x₀ (Set.Icc (-3 / 2 : ℝ) 0))
    (hx₀_lip : histWindowJ x₀ hx₀_cont ∈ C0LSet (-3 / 2) 0 (by norm_num) ℓ)
    (hx₀_bd : ∀ t ∈ Set.Icc (-3 / 2 : ℝ) 0, |x₀ t| ≤ M)
    (hε : |ε| ≤ if τ * (1 + a * τ / 2) * ℓ * supAbsOn M (deriv F) = 0 then
        1 / (2 * (M + τ * supAbsOn M F / 2))
      else min (1 / (2 * (M + τ * supAbsOn M F / 2)))
        (1 / (τ * (1 + a * τ / 2) * ℓ * supAbsOn M (deriv F)))) :
    ℕ → ℝ → ℝ
  | 0 => x₀
  | m + 1 => fun t ↦
      let prev := halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m
      if t ≤ -(1 / 2 : ℝ) then prev (t + 1 / 2)
      else stepPsiJ F hF ha hτ hM hℓ hε prev (Set.projIcc 0 (1 / 2) (by norm_num) (t + 1 / 2))

/-- Global solution function on `[-3/2, ∞)` built from `x₀` on `(-∞, 0]` and the inductive
half-step histories `halfStepHistoryJ` on `(0, ∞)`. -/
noncomputable def globalFrictionStateDepSol (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) (a τ ε M ℓ : ℝ)
    (ha : 0 ≤ a) (hτ : 0 < τ) (hM : 1 < M)
    (hℓ : τ * supAbsOn M F + a * τ * (M + τ * supAbsOn M F / 2) ≤ ℓ)
    (x₀ : ℝ → ℝ) (hx₀_cont : ContinuousOn x₀ (Set.Icc (-3 / 2 : ℝ) 0))
    (hx₀_lip : histWindowJ x₀ hx₀_cont ∈ C0LSet (-3 / 2) 0 (by norm_num) ℓ)
    (hx₀_bd : ∀ t ∈ Set.Icc (-3 / 2 : ℝ) 0, |x₀ t| ≤ M)
    (hε : |ε| ≤ if τ * (1 + a * τ / 2) * ℓ * supAbsOn M (deriv F) = 0 then
        1 / (2 * (M + τ * supAbsOn M F / 2))
      else min (1 / (2 * (M + τ * supAbsOn M F / 2)))
        (1 / (τ * (1 + a * τ / 2) * ℓ * supAbsOn M (deriv F))))
    (t : ℝ) : ℝ :=
  if t ≤ 0 then x₀ t
  else
    let m : ℕ := Nat.floor (2 * t) + 1
    halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m
      (t - (m : ℝ) / 2)

section OrbitTheoremsJ

variable (F : ℝ → ℝ) (hF : ContDiff ℝ 1 F) {a τ ε M ℓ : ℝ}
  (ha : 0 ≤ a) (hτ : 0 < τ) (hM : 1 < M)
  (hℓ : τ * supAbsOn M F + a * τ * (M + τ * supAbsOn M F / 2) ≤ ℓ)
  (x₀ : ℝ → ℝ) (hx₀_cont : ContinuousOn x₀ (Set.Icc (-3 / 2 : ℝ) 0))
  (hx₀_lip : histWindowJ x₀ hx₀_cont ∈ C0LSet (-3 / 2) 0 (by norm_num) ℓ)
  (hx₀_bd : ∀ t ∈ Set.Icc (-3 / 2 : ℝ) 0, |x₀ t| ≤ M)
  (hε : |ε| ≤ if τ * (1 + a * τ / 2) * ℓ * supAbsOn M (deriv F) = 0 then
      1 / (2 * (M + τ * supAbsOn M F / 2))
    else min (1 / (2 * (M + τ * supAbsOn M F / 2)))
      (1 / (τ * (1 + a * τ / 2) * ℓ * supAbsOn M (deriv F))))

/-- Unfolding of `globalFrictionStateDepSol`. -/
theorem globalFrictionStateDepSol_def (t : ℝ) :
    globalFrictionStateDepSol F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε t =
      if t ≤ 0 then x₀ t
      else
        let m : ℕ := Nat.floor (2 * t) + 1
        halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m
          (t - (m : ℝ) / 2) := by rfl

/-- Base case `m = 0` of `halfStepHistoryJ`. -/
@[simp, grind =]
theorem halfStepHistoryJ_zero (t : ℝ) :
    halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε 0 t = x₀ t := by
  rfl

/-- Continuity of `halfStepHistoryJ ... m` on `[-3/2 - m/2, 0]` for every `m : ℕ`. -/
theorem halfStepHistoryJ_continuousOn :
    ∀ m : ℕ, ContinuousOn
      (halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m)
      (Set.Icc (-3 / 2 - (m : ℝ) / 2) 0)
  | 0 => by
      rw [show (-3 / 2 - ((0 : ℕ) : ℝ) / 2 : ℝ) = -3 / 2 by norm_num]
      exact hx₀_cont.congr fun t _ ↦
        halfStepHistoryJ_zero F hF ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε t
  | m + 1 => stepGlue_continuousOnJ
      (by rw [show (-3 / 2 - ((m + 1 : ℕ) : ℝ) / 2) + 1 / 2 = -3 / 2 - (m : ℝ) / 2 by
        push_cast; ring]; exact halfStepHistoryJ_continuousOn m)
      (stepPsiJ_zero F hF ha hτ hM hℓ hε _)

/-- `ℓ`-Lipschitz continuity of `halfStepHistoryJ ... m` on `[-3/2 - m/2, 0]` for every `m : ℕ`. -/
theorem halfStepHistoryJ_lipschitz :
    ∀ m : ℕ, ∀ u ∈ Set.Icc (-3 / 2 - (m : ℝ) / 2) 0, ∀ v ∈ Set.Icc (-3 / 2 - (m : ℝ) / 2) 0,
      |halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m u -
        halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m v| ≤
        ℓ * |u - v|
  | 0 => fun u hu v hv ↦ by
      simp only [Nat.cast_zero, zero_div, sub_zero] at hu hv
      simpa [halfStepHistoryJ_zero] using lipschitz_of_mem_C0LSet hx₀_lip ⟨u, hu⟩ ⟨v, hv⟩
  | m + 1 => stepGlue_lipschitzJ
      (by have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; push_cast; linarith)
      (by rw [show (-3 / 2 - ((m + 1 : ℕ) : ℝ) / 2) + 1 / 2 = -3 / 2 - (m : ℝ) / 2 by
        push_cast; ring]; exact halfStepHistoryJ_lipschitz m)
      (stepPsiJ_mem_C0LSet F hF ha hτ hM hℓ hε _) (stepPsiJ_zero F hF ha hτ hM hℓ hε _)

/-- One-step shift property of `halfStepHistoryJ`. -/
theorem halfStepHistoryJ_shift_eq (m : ℕ) {t : ℝ} (ht : t ≤ -(1 / 2 : ℝ)) :
    halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε (m + 1) t =
      halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m (t + 1 / 2) := by
  change (if t ≤ -(1 / 2 : ℝ) then _ else _) = _
  rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h]

private lemma halfStepHistoryJ_eq_of_le {m n : ℕ} (hmn : m ≤ n) {t : ℝ} (ht : t ≤ (m : ℝ) / 2) :
    halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε n
        (t - (n : ℝ) / 2) =
      halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m
        (t - (m : ℝ) / 2) := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.le_zero.mp hmn; rfl
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
      · rfl
      · have hmk := Nat.lt_succ_iff.mp hlt
        have ht_le : t - ((k + 1 : ℕ) : ℝ) / 2 ≤ -(1 / 2 : ℝ) := by
          have : (m : ℝ) ≤ k := Nat.cast_le.mpr hmk; push_cast; linarith
        rw [halfStepHistoryJ_shift_eq F hF ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε k ht_le,
          show t - ((k + 1 : ℕ) : ℝ) / 2 + 1 / 2 = t - (k : ℝ) / 2 by push_cast; ring]
        exact ih hmk

private lemma halfStepHistoryJ_abs_le_M (m : ℕ)
    (hbd : ∀ j ≤ m, ∀ s ∈ Set.Icc (-3 / 2 : ℝ) 0,
      |halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε j s| ≤ M)
    {t : ℝ} (ht : t ∈ Set.Icc (-3 / 2 : ℝ) ((m : ℝ) / 2)) :
    |halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m
      (t - (m : ℝ) / 2)| ≤ M := by
  induction m with
  | zero => simp only [Nat.cast_zero, zero_div, sub_zero] at ht ⊢; exact hx₀_bd t ht
  | succ n ih =>
      by_cases htn : t ≤ (n : ℝ) / 2
      · rw [halfStepHistoryJ_eq_of_le F hF ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε
          (Nat.le_succ n) htn]
        exact ih (fun k hk ↦ hbd k (Nat.le_trans hk (Nat.le_succ n))) ⟨ht.1, htn⟩
      · have : ((n + 1 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 / 2 := by push_cast; ring
        exact hbd (n + 1) le_rfl _ ⟨by linarith, by linarith [ht.2]⟩

/-- Every inductive half-step iterate satisfying the a priori bound `|x_{j/2}| ≤ M` on `[-3/2, 0]`
for `j < k` yields a local solution of Eq. `\eqref{withfriction}` on `[-3/2, k/2]`. -/
theorem halfStepHistoryJ_solves (k : ℕ)
    (hbd : ∀ j < k, ∀ s ∈ Set.Icc (-3 / 2 : ℝ) 0,
      |halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε j s| ≤ M) :
    IsLocalFrictionStateDepDelaySol F a τ ε x₀ ((k : ℝ) / 2)
      (fun t ↦ halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε k
        (t - (k : ℝ) / 2)) := by
  let H := halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε
  let x (m : ℕ) (t : ℝ) := H m (t - (m : ℝ) / 2)
  have hK₀_nn := supAbsOn_nonneg (by linarith : 0 ≤ M) F
  have hK₂ : 0 < M + τ * supAbsOn M F / 2 := by positivity
  have hM_le_K₂ : M ≤ M + τ * supAbsOn M F / 2 := le_add_of_nonneg_right (by positivity)
  have hε₁ := eps_le_inv_two_K2J hε
  have heq_of := @halfStepHistoryJ_eq_of_le F hF a τ ε M ℓ ha hτ hM hℓ
    x₀ hx₀_cont hx₀_lip hx₀_bd hε
  induction k with
  | zero =>
      rw [Nat.cast_zero, zero_div]
      refine ⟨hx₀_cont.congr fun t _ ↦ by simp [halfStepHistoryJ_zero],
        fun t _ ↦ by simp [halfStepHistoryJ_zero],
        fun h ↦ absurd h (lt_irrefl 0), fun _ _ h ↦ absurd h (lt_irrefl 0)⟩
  | succ n ih =>
      have ihn := ih (fun j hj ↦ hbd j (Nat.lt_succ_of_lt hj))
      have hx_cont : ContinuousOn (x (n + 1)) (Set.Icc (-3 / 2 : ℝ) (((n + 1 : ℕ) : ℝ) / 2)) :=
        (halfStepHistoryJ_continuousOn F hF ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε
          (n + 1)).comp (continuousOn_id.sub continuousOn_const) fun t ht ↦
          ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have hx_eq0 : Set.EqOn (x (n + 1)) x₀ (Set.Icc (-3 / 2 : ℝ) 0) := fun t ht ↦ by
        simpa [x, H, halfStepHistoryJ_zero] using heq_of (Nat.zero_le (n + 1)) (by simpa using ht.2)
      have hx_left_eq : Set.EqOn (x (n + 1)) (x n) (Set.Icc (-3 / 2 : ℝ) ((n : ℝ) / 2)) :=
        fun t ht ↦ heq_of (Nat.le_succ n) ht.2
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hprev_cont : ContinuousOn (H n) (Set.Icc (-3 / 2 : ℝ) 0) :=
        (halfStepHistoryJ_continuousOn F hF ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε n).mono
          fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
      have hprev_lip : ∀ u v : Set.Icc (-3 / 2 : ℝ) 0, |H n u.1 - H n v.1| ≤ ℓ * |u.1 - v.1| :=
        fun u v ↦ halfStepHistoryJ_lipschitz F hF ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε n
          u.1 ⟨by linarith [u.2.1], u.2.2⟩ v.1 ⟨by linarith [v.2.1], v.2.2⟩
      have hprev_bd : ∀ s : Set.Icc (-3 / 2 : ℝ) 0, |H n s.1| ≤ M :=
        fun s ↦ hbd n (Nat.lt_succ_self n) s.1 s.2
      let zIcc := histWindowJ (H n) hprev_cont
      let hc := opJ_contracting_of_lipschitz F hF a τ ε ha hτ (by linarith) hℓ zIcc
        hprev_lip hprev_bd hε
      let ψ := halfStroboscopicJ F hF ha hτ hM hℓ zIcc hprev_bd hc
      have hx_step_eq : Set.EqOn (x (n + 1))
          (fun t ↦ ψ (Set.projIcc 0 (1 / 2) (by norm_num) (t - (n : ℝ) / 2)))
          (Set.Icc ((n : ℝ) / 2) (((n + 1 : ℕ) : ℝ) / 2)) := fun t ht ↦ by
        rcases eq_or_lt_of_le ht.1 with rfl | hlt
        · rw [hx_left_eq ⟨by linarith, le_rfl⟩]; dsimp [x]; rw [sub_self]
          rw [Set.projIcc_of_mem (by norm_num) (by norm_num : (0 : ℝ) ∈ Set.Icc 0 (1 / 2))]
          exact ψ.map_zero'.symm
        · dsimp [x, H]
          change (if t - ((n + 1 : ℕ) : ℝ) / 2 ≤ -(1 / 2 : ℝ) then _ else
            stepPsiJ F hF ha hτ hM hℓ hε (H n)
              (Set.projIcc 0 (1 / 2) (by norm_num) (t - ((n + 1 : ℕ) : ℝ) / 2 + 1 / 2))) = _
          rw [ite_eq_right_iff.mpr fun h ↦ by push_cast at h; linarith,
            show t - ((n + 1 : ℕ) : ℝ) / 2 + 1 / 2 = t - (n : ℝ) / 2 by push_cast; ring,
            stepPsiJ_eq_halfStroboscopicJ F hF ha hτ hM hℓ hε hprev_cont hprev_lip hprev_bd]
      have hx_deriv_step : ∀ t ∈ Set.Icc ((n : ℝ) / 2) (((n + 1 : ℕ) : ℝ) / 2),
          HasDerivWithinAt (x (n + 1))
            (-a * τ * x (n + 1) t + τ * F (x (n + 1) (t - 1 + ε * x (n + 1) t)))
            (Set.Icc ((n : ℝ) / 2) (((n + 1 : ℕ) : ℝ) / 2)) t := fun t ht ↦ by
        let s : ℝ := t - (n : ℝ) / 2
        have hhalf : ((n + 1 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 / 2 := by push_cast; ring
        have hs : s ∈ Set.Icc (0 : ℝ) (1 / 2) :=
          ⟨by dsimp [s]; linarith [ht.1], by dsimp [s]; linarith [ht.2, hhalf]⟩
        have hd_sub : HasDerivWithinAt (fun u : ℝ ↦ u - (n : ℝ) / 2) 1
            (Set.Icc ((n : ℝ) / 2) (((n + 1 : ℕ) : ℝ) / 2)) t :=
          ((hasDerivAt_id t).sub_const ((n : ℝ) / 2)).hasDerivWithinAt
        have hmaps : Set.MapsTo (fun u : ℝ ↦ u - (n : ℝ) / 2)
            (Set.Icc ((n : ℝ) / 2) (((n + 1 : ℕ) : ℝ) / 2)) (Set.Icc (0 : ℝ) (1 / 2)) :=
          fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2, hhalf]⟩
        have hd_comp := (((halfStroboscopicJ_hasDerivWithinAt F hF ha hτ hM hℓ zIcc hprev_bd hc
            hs).comp t hd_sub hmaps).congr_deriv (mul_one _)).congr
            (fun u hu ↦ hx_step_eq hu) (hx_step_eq ht)
        have hx_t : ψ ⟨s, hs⟩ = x (n + 1) t :=
          Set.projIcc_of_mem (by norm_num) hs ▸ (hx_step_eq ht).symm
        have hm := delayArg_mem_hist hK₂ hε₁ hs (ψ.abs_le ⟨s, hs⟩)
        have harg_mem : t - 1 + ε * x (n + 1) t ∈ Set.Icc (-3 / 2 : ℝ) ((n : ℝ) / 2) := by
          rw [← hx_t]; dsimp [s] at hm; exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
        have hz_val : zIcc (Set.projIcc (-3 / 2) 0 (by norm_num) (s - 1 + ε * ψ ⟨s, hs⟩)) =
            x (n + 1) (t - 1 + ε * x (n + 1) t) := by
          rw [Set.projIcc_of_mem (by norm_num) hm, histWindowJ_apply]
          change H n (s - 1 + ε * ψ ⟨s, hs⟩) = _
          rw [show s - 1 + ε * ψ ⟨s, hs⟩ = (t - 1 + ε * x (n + 1) t) - (n : ℝ) / 2 by
            rw [hx_t]; dsimp [s]; ring]
          exact (hx_left_eq harg_mem).symm
        rwa [hz_val, hx_t] at hd_comp
      refine ⟨hx_cont, hx_eq0, ?_, ?_⟩
      · intro _
        cases n with
        | zero =>
            have hx0_mem : -1 + ε * x₀ 0 ∈ Set.Icc (-3 / 2 : ℝ) 0 := by
              simpa using delayArg_mem_hist hK₂ hε₁ (by norm_num : (0 : ℝ) ∈ Set.Icc 0 (1 / 2))
                ((hx₀_bd 0 (by norm_num)).trans hM_le_K₂)
            have hd0 := hx_deriv_step 0 (by simp)
            rw [hx_eq0 (by norm_num), show x 1 (0 - 1 + ε * x₀ 0) = x₀ (-1 + ε * x₀ 0) by
              rw [zero_sub]; exact hx_eq0 hx0_mem] at hd0
            exact hd0.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ⟨by norm_num, by norm_num⟩)
        | succ k =>
            have hn_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / 2 := by positivity
            exact (ihn.2.2.1 hn_pos).congr_of_eventuallyEq
              (Filter.eventually_of_mem (Icc_mem_nhdsGE_of_mem ⟨le_rfl, hn_pos⟩) fun s hs ↦
                hx_left_eq ⟨by linarith [hs.1], hs.2⟩) (hx_left_eq ⟨by norm_num, hn_pos.le⟩)
      · intro t ht _
        cases n with
        | zero =>
            have h := hx_deriv_step t (by simpa using ht); rwa [Nat.cast_zero, zero_div] at h
        | succ k =>
            let n' : ℕ := k + 1
            have hn_pos : (0 : ℝ) < (n' : ℝ) / 2 := by positivity
            have hx_deriv_left : ∀ s ∈ Set.Icc (0 : ℝ) ((n' : ℝ) / 2),
                HasDerivWithinAt (x (n' + 1))
                  (-a * τ * x (n' + 1) s + τ * F (x (n' + 1) (s - 1 + ε * x (n' + 1) s)))
                  (Set.Icc (0 : ℝ) ((n' : ℝ) / 2)) s := fun s hs ↦ by
              have hds := ihn.2.2.2 s hs hn_pos
              change HasDerivWithinAt (x n')
                (-a * τ * x n' s + τ * F (x n' (s - 1 + ε * x n' s)))
                (Set.Icc (0 : ℝ) ((n' : ℝ) / 2)) s at hds
              have hs_mem : s ∈ Set.Icc (-3 / 2 : ℝ) ((n' : ℝ) / 2) := ⟨by linarith [hs.1], hs.2⟩
              have hbd_s : |x n' s| ≤ M + τ * supAbsOn M F / 2 :=
                (halfStepHistoryJ_abs_le_M F hF ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε n'
                  (fun j hj ↦ hbd j (Nat.lt_succ_of_le hj)) hs_mem).trans hM_le_K₂
              have harg_raw := delayArg_mem_Icc hK₂ hε₁ hs hbd_s
              have harg_mem : s - 1 + ε * x n' s ∈ Set.Icc (-3 / 2 : ℝ) ((n' : ℝ) / 2) :=
                ⟨by linarith [harg_raw.1], by linarith [harg_raw.2]⟩
              rw [← hx_left_eq harg_mem, ← hx_left_eq hs_mem] at hds
              exact hds.congr (fun u hu ↦ hx_left_eq ⟨by linarith [hu.1], hu.2⟩)
                (hx_left_eq hs_mem)
            have hn_step : ((n' : ℝ) / 2) ≤ (((n' + 1 : ℕ) : ℝ) / 2) := by push_cast; linarith
            rcases lt_trichotomy t ((n' : ℝ) / 2) with hlt | rfl | hgt
            · exact (hx_deriv_left t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin <| mem_nhdsWithin.mpr
                ⟨Set.Iio ((n' : ℝ) / 2), isOpen_Iio, hlt, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2.1, hs1.le⟩⟩
            · have hU := (hx_deriv_left ((n' : ℝ) / 2) ⟨hn_pos.le, le_rfl⟩).union
                (hx_deriv_step ((n' : ℝ) / 2) ⟨le_rfl, hn_step⟩)
              rwa [Set.Icc_union_Icc_eq_Icc hn_pos.le hn_step] at hU
            · exact (hx_deriv_step t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin <| mem_nhdsWithin.mpr
                ⟨Set.Ioi ((n' : ℝ) / 2), isOpen_Ioi, hgt, fun s ⟨hs1, hs2⟩ ↦ ⟨hs1.le, hs2.2⟩⟩

private lemma globalFrictionStateDepSol_eqOn (k : ℕ) :
    Set.EqOn (globalFrictionStateDepSol F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε)
      (fun t ↦ halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε k
        (t - (k : ℝ) / 2))
      (Set.Icc (-3 / 2 : ℝ) ((k : ℝ) / 2)) := fun t ht ↦ by
  dsimp only [globalFrictionStateDepSol]; split_ifs with ht0
  · simpa [halfStepHistoryJ_zero] using (halfStepHistoryJ_eq_of_le F hF ha hτ hM hℓ
      x₀ hx₀_cont hx₀_lip hx₀_bd hε (Nat.zero_le k) (by simpa using ht0)).symm
  · have hlt : t < ((Nat.floor (2 * t) + 1 : ℕ) : ℝ) / 2 := by
      have := Nat.lt_floor_add_one (2 * t); push_cast; linarith
    rcases le_total (Nat.floor (2 * t) + 1) k with hmk | hkm
    · exact (halfStepHistoryJ_eq_of_le F hF ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε
        hmk hlt.le).symm
    · exact halfStepHistoryJ_eq_of_le F hF ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε hkm ht.2

/-- Under a uniform a priori bound `|x_{m/2}(s)| ≤ M` on `[-3/2, 0]` for all `m : ℕ`,
`globalFrictionStateDepSol` is a global solution of Eq. `\eqref{withfriction}` on `[-3/2, ∞)`. -/
theorem isGlobalFrictionStateDepDelaySol_of_bounded
    (hbd : ∀ m : ℕ, ∀ s ∈ Set.Icc (-3 / 2 : ℝ) 0,
      |halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε m s| ≤ M) :
    IsGlobalFrictionStateDepDelaySol F a τ ε x₀
      (globalFrictionStateDepSol F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε) := by
  let H := halfStepHistoryJ F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε
  let x := globalFrictionStateDepSol F hF a τ ε M ℓ ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε
  have hK₂ : 0 < M + τ * supAbsOn M F / 2 := by
    have := supAbsOn_nonneg (by linarith : 0 ≤ M) F; positivity
  have hM_le_K₂ : M ≤ M + τ * supAbsOn M F / 2 := by
    have := supAbsOn_nonneg (by linarith : 0 ≤ M) F; exact le_add_of_nonneg_right (by positivity)
  have hε₁ := eps_le_inv_two_K2J hε
  have hsol (k : ℕ) := halfStepHistoryJ_solves F hF ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε k
    fun j _ ↦ hbd j
  have heqOn := globalFrictionStateDepSol_eqOn F hF ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε
  refine ⟨?_, fun t ht ↦ ?_, ?_, ?_⟩
  · intro t ht
    let k : ℕ := Nat.floor (2 * max t 0) + 1
    have htk : t < (k : ℝ) / 2 := by
      have := Nat.lt_floor_add_one (2 * max t 0); push_cast [k]; linarith [le_max_left t 0]
    have hnhd : Set.Icc (-3 / 2 : ℝ) ((k : ℝ) / 2) ∈ 𝓝[Set.Ici (-3 / 2)] t :=
      mem_nhdsWithin.mpr ⟨Set.Iio ((k : ℝ) / 2), isOpen_Iio, htk, fun _ h ↦ ⟨h.2, h.1.le⟩⟩
    exact ((hsol k).1 t ⟨ht, htk.le⟩).mono_of_mem_nhdsWithin hnhd |>.congr_of_eventuallyEq
      (Filter.eventually_of_mem hnhd fun u hu ↦ heqOn k hu) (heqOn k ⟨ht, htk.le⟩)
  · rw [globalFrictionStateDepSol_def, ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h]
  · have hhalf : (0 : ℝ) < (1 : ℕ) / 2 := by norm_num
    exact ((hsol 1).2.2.1 (by norm_num)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Icc_mem_nhdsGE_of_mem ⟨le_rfl, hhalf⟩)
        fun u hu ↦ heqOn 1 ⟨by linarith [hu.1], hu.2⟩) (heqOn 1 ⟨by norm_num, by norm_num⟩)
  · intro t ht
    let k : ℕ := Nat.floor (2 * t) + 1
    have htk : t < (k : ℝ) / 2 := by
      have := Nat.lt_floor_add_one (2 * t); push_cast [k]; linarith
    have hd := hasDerivAt_of_isLocalFrictionStateDepDelaySol (hsol k) ⟨ht, htk⟩
    have hxt : H k (t - (k : ℝ) / 2) = x t := (heqOn k ⟨by linarith, htk.le⟩).symm
    have hbd_t : |x t| ≤ M + τ * supAbsOn M F / 2 := by
      rw [← hxt]
      exact (halfStepHistoryJ_abs_le_M F hF ha hτ hM hℓ x₀ hx₀_cont hx₀_lip hx₀_bd hε k
        (fun j _ ↦ hbd j) ⟨by linarith [ht], htk.le⟩).trans hM_le_K₂
    have harg := delayArg_mem_Icc hK₂ hε₁ ⟨ht.le, htk.le⟩ hbd_t
    have hdel_eq : H k (t - 1 + ε * x t - (k : ℝ) / 2) = x (t - 1 + ε * x t) :=
      (heqOn k ⟨by linarith [harg.1], by linarith [harg.2]⟩).symm
    dsimp only [H] at hxt hdel_eq; rw [hxt, hdel_eq] at hd
    exact hd.congr_of_eventuallyEq <|
      Filter.eventually_of_mem (Icc_mem_nhds (by linarith) htk) fun u hu ↦ heqOn k hu

end OrbitTheoremsJ

end Papers.arxiv_2211_09914

end
