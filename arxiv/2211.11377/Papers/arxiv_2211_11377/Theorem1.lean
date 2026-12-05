module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Nico Michele Schiavone,
   "Lifespan estimates for the compressible Euler equations with damping via Orlicz spaces
   techniques", arXiv:2211.11377v1, https://arxiv.org/abs/2211.11377, DOI:
   https://doi.org/10.1007/s00028-023-00918-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2211_11377.EulerSystem
public import Papers.arxiv_2211_11377.TestFunction
public import Papers.arxiv_2211_11377.WaveReformulation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2211_11377.FunctionalODE
import Papers.arxiv_2211_11377.LocalExistence
import Papers.arxiv_2211_11377.NonlinearEstimate

/-!
# Scattering-Range Damping Lifespan Estimates (`arXiv:2211.11377v1`)

Finite-time blow-up and sharp small-data lifespan upper bounds for classical
$C^1([0, T) \times \mathbb{R}^n)$ positive-density solutions to the damped isentropic compressible
Euler equations in the scattering damping regime $\lambda > 1$, $\mu \ge 0$, dimensions
$n \in \{1, 2, 3\}$, and every adiabatic exponent $\gamma > 1$, together with explicit dimension
specializations, the undamped case $\mu = 0$, general $(A, \overline{\rho}, R)$ scaling invariance,
and an intended-domain smooth compactly supported witness, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2211_11377.scatteringMultiplier`, `scatteringMultiplier_def`,
  `scatteringMultiplier_pos`, `scatteringMultiplier_zero`, `hasDerivAt_scatteringMultiplier`,
  `scatteringMultiplier_bounds`: integrating multiplier
  $m(t) = \exp(\mu (1 + t)^{1 - \lambda} / (1 - \lambda))$ solving $m'(t) = d(t) m(t)$ and
  satisfying $0 < m(0) \le m(t) \le 1$.
- `Papers.arxiv_2211_11377.thm1`, `thm1_dim1`, `thm1_dim2`, `thm1_dim3`: positive finite
  lifespan and sharp upper bounds $T_\varepsilon \le C \varepsilon^{-2 / (3 - n)}$ for
  $n \in \{1, 2\}$ and $T_\varepsilon \le \exp(C \varepsilon^{-1})$ for $n = 3$.
- `Papers.arxiv_2211_11377.thm1_undamped`: undamped ($\mu = 0$) specialization for arbitrary
  $\lambda \in \mathbb{R}$.
- `Papers.arxiv_2211_11377.isDampedEulerSolution_rescale_iff`, `eulerLifespan_rescale`,
  `thm1_general`: reduction of arbitrary pressure constant $A > 0$ and background density
  $\overline{\rho} > 0$ to normalized parameters $A = 1 / \gamma$, $\overline{\rho} = 1$.
- `Papers.arxiv_2211_11377.thm1_witness`: smooth compactly supported initial data satisfying all
  hypotheses of `thm1` for every $n \in \{1, 2, 3\}$.

## Source correspondence

Sections 1, 2, and Subsection 5.3 of N.-A. Lai and N. M. Schiavone, *Lifespan estimates for the
compressible Euler equations with damping via Orlicz spaces techniques* (`arXiv:2211.11377v1`,
`20221121_LaiSchiavone.tex`):
- Normalization to $A = 1 / \gamma$, $\overline{\rho} = 1$ (`line 1115`):
  `isDampedEulerSolution_rescale_iff`, `eulerLifespan_rescale`, `thm1_general`.
- `\label{thm1}` (`lines 1254–1277`): `thm1`, `thm1_dim1`, `thm1_dim2`, `thm1_dim3`.
- `\label{rmk:undamped_optimality}` (`lines 1304–1308`): `thm1_undamped`.
- `\label{def:m}`, `\label{eq:m-bound}` (`lines 2150–2161`):
  `scatteringMultiplier`, `hasDerivAt_scatteringMultiplier`, `scatteringMultiplier_bounds`.
- Auxiliary functional $\overline{F}$ and completion of proof (`lines 2162–2288`): `thm1`.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2211_11377

/-! ### 1. Scattering Integrating Multiplier $m(t)$ -/

section ScatteringMultiplier

/-- Scattering-regime integrating multiplier
$m(t) := \exp\left(\frac{\mu (1 + t)^{1 - \lambda}}{1 - \lambda}\right)$. -/
def scatteringMultiplier (μ lam t : ℝ) : ℝ :=
  Real.exp (μ * (1 + t) ^ (1 - lam) / (1 - lam))

/-- Definitional unfolding of `scatteringMultiplier`. -/
theorem scatteringMultiplier_def (μ lam t : ℝ) :
    scatteringMultiplier μ lam t = Real.exp (μ * (1 + t) ^ (1 - lam) / (1 - lam)) := rfl

/-- Strict positivity of `scatteringMultiplier`. -/
theorem scatteringMultiplier_pos (μ lam t : ℝ) : 0 < scatteringMultiplier μ lam t :=
  Real.exp_pos _

/-- Initial value of `scatteringMultiplier` at $t = 0$. -/
@[simp, grind =]
theorem scatteringMultiplier_zero (μ lam : ℝ) :
    scatteringMultiplier μ lam 0 = Real.exp (μ / (1 - lam)) := by
  simp [scatteringMultiplier_def]

/-- First-order ODE $m'(t) = \frac{\mu}{(1 + t)^\lambda} m(t)$ for $\lambda \ne 1$ and
$t > -1$. -/
theorem hasDerivAt_scatteringMultiplier {μ lam t : ℝ} (hlam : lam ≠ 1) (ht : -1 < t) :
    HasDerivAt (scatteringMultiplier μ lam)
      (eulerDampingCoeff μ lam t * scatteringMultiplier μ lam t) t := by
  have h1t : 0 < 1 + t := by linarith
  have h1lam : 1 - lam ≠ 0 := sub_ne_zero.mpr hlam.symm
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id t).const_add 1
  have hpow : HasDerivAt (fun s : ℝ ↦ (1 + s) ^ (1 - lam))
      ((1 - lam) * (1 + t) ^ (-lam)) t :=
    ((Real.hasDerivAt_rpow_const (p := 1 - lam) (Or.inl h1t.ne')).comp t hlin).congr_deriv <| by
      rw [show (1 - lam) - 1 = -lam by ring, mul_one]
  have hexp_arg : HasDerivAt (fun s : ℝ ↦ μ * (1 + s) ^ (1 - lam) / (1 - lam))
      (eulerDampingCoeff μ lam t) t := by
    refine ((hpow.const_mul μ).div_const (1 - lam)).congr_deriv ?_
    rw [eulerDampingCoeff_def, Real.rpow_neg h1t.le, div_eq_mul_inv]
    field_simp [h1lam]
  exact (hexp_arg.exp).congr_deriv (by rw [scatteringMultiplier_def, mul_comm])

/-- Two-sided uniform bounds $0 < m(0) \le m(t) \le 1$ whenever $\mu \ge 0$, $\lambda > 1$, and
$t \ge 0$. -/
theorem scatteringMultiplier_bounds {μ lam t : ℝ} (hμ : 0 ≤ μ) (hlam : 1 < lam) (ht : 0 ≤ t) :
    0 < scatteringMultiplier μ lam 0 ∧
    scatteringMultiplier μ lam 0 ≤ scatteringMultiplier μ lam t ∧
    scatteringMultiplier μ lam t ≤ 1 := by
  have h1lam : 1 - lam < 0 := sub_neg.mpr hlam
  have hpow_le : (1 + t) ^ (1 - lam) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) h1lam.le
  have hpow_nn : 0 ≤ (1 + t) ^ (1 - lam) := Real.rpow_nonneg (by linarith) _
  have harg_ge : μ / (1 - lam) ≤ μ * (1 + t) ^ (1 - lam) / (1 - lam) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonpos_right (mul_le_of_le_one_right hμ hpow_le) (inv_neg''.mpr h1lam).le
  have harg_le : μ * (1 + t) ^ (1 - lam) / (1 - lam) ≤ 0 :=
    div_nonpos_of_nonneg_of_nonpos (mul_nonneg hμ hpow_nn) h1lam.le
  refine ⟨scatteringMultiplier_pos μ lam 0, ?_, ?_⟩
  · rw [scatteringMultiplier_zero, scatteringMultiplier_def]
    exact Real.exp_le_exp.mpr harg_ge
  · rw [scatteringMultiplier_def]
    exact (Real.exp_le_exp.mpr harg_le).trans_eq Real.exp_zero

end ScatteringMultiplier

/-! ### 2. Auxiliary Double-Integral Functional $\overline{F}$ -/

section AuxiliaryFunctional

private lemma hasDerivWithinAt_integral_Ico_open {T t : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ico 0 T)) (ht : t ∈ Ico 0 T) :
    HasDerivWithinAt (fun s ↦ ∫ r in (0 : ℝ)..s, f r) (f t) (Ico 0 T) t := by
  set T₀ : ℝ := (t + T) / 2
  have hT₀ : t < T₀ ∧ T₀ < T := ⟨by dsimp only [T₀]; linarith [ht.2],
    by dsimp only [T₀]; linarith [ht.2]⟩
  have hsub : Icc 0 T₀ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hT₀.2⟩
  have hf₀ : ContinuousOn f (Icc 0 T₀) := hf.mono hsub
  have hae := hf₀.aestronglyMeasurable (μ := volume) measurableSet_Icc
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · have hmem : Icc 0 T₀ ∈ 𝓝[Ioi 0] 0 :=
      mem_of_superset (Ioo_mem_nhdsGT hT₀.1) Ioo_subset_Icc_self
    exact (intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := 0) (s := Ici 0)
      (t := Ioi 0) IntervalIntegrable.refl
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hae hmem)
      ((hf₀ 0 (left_mem_Icc.mpr hT₀.1.le)).mono_of_mem_nhdsWithin hmem)).mono Ico_subset_Ici_self
  · have hmem : Icc 0 T₀ ∈ 𝓝 t :=
      mem_of_superset (Ioo_mem_nhds ht_pos hT₀.1) Ioo_subset_Icc_self
    exact (intervalIntegral.integral_hasDerivAt_right
      ((hf₀.mono (Icc_subset_Icc_right hT₀.1.le)).intervalIntegrable_of_Icc ht_pos.le)
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hae hmem)
      (hf₀.continuousAt hmem)).hasDerivWithinAt

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t := by
  simpa [mul_comm] using (((hasDerivAt_id t).const_mul c).congr_deriv (mul_one c)).exp

private lemma auxiliary_double_integral_ode {T A₀ B₀ : ℝ} {q : ℝ → ℝ}
    (hq_cont : ContinuousOn q (Ico 0 T)) (hq_nn : ∀ t ∈ Ico 0 T, 0 ≤ q t) :
    let H : ℝ → ℝ := fun t ↦
      A₀ * Real.exp (-2 * t) + B₀ * ((1 - Real.exp (-2 * t)) / 2) +
        Real.exp (-2 * t) * ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * ∫ r in (0 : ℝ)..s, q r
    let H' : ℝ → ℝ := fun t ↦ B₀ - 2 * H t + ∫ r in (0 : ℝ)..t, q r
    let H'' : ℝ → ℝ := fun t ↦ q t - 2 * H' t
    H 0 = A₀ ∧ H' 0 = B₀ - 2 * A₀ ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt H (H' t) (Ico 0 T) t) ∧
    (∀ t ∈ Ico 0 T, HasDerivWithinAt H' (H'' t) (Ico 0 T) t) ∧
    (∀ t ∈ Ico 0 T, H'' t + 2 * H' t = q t) ∧
    (0 < A₀ → 0 ≤ B₀ → ∀ t ∈ Ico 0 T, 0 < H t) := by
  intro H H' H''
  let Q : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, q r
  let J : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * Q s
  have hQ' : ∀ t ∈ Ico 0 T, HasDerivWithinAt Q (q t) (Ico 0 T) t := fun t ht ↦
    hasDerivWithinAt_integral_Ico_open hq_cont ht
  have hQ_cont : ContinuousOn Q (Ico 0 T) := fun t ht ↦ (hQ' t ht).continuousWithinAt
  have hJ_cont : ContinuousOn (fun s ↦ Real.exp (2 * s) * Q s) (Ico 0 T) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hQ_cont
  have hJ' : ∀ t ∈ Ico 0 T, HasDerivWithinAt J (Real.exp (2 * t) * Q t) (Ico 0 T) t := fun t ht ↦
    hasDerivWithinAt_integral_Ico_open hJ_cont ht
  have hH0 : H 0 = A₀ := by simp [H]
  have hH'0 : H' 0 = B₀ - 2 * A₀ := by simp [H', hH0]
  have hH' : ∀ t ∈ Ico 0 T, HasDerivWithinAt H (H' t) (Ico 0 T) t := fun t ht ↦ by
    have he := (hasDerivAt_exp_mul (-2) t).hasDerivWithinAt (s := Ico 0 T)
    have h1 : HasDerivWithinAt (fun s ↦ A₀ * Real.exp (-2 * s))
        (A₀ * (-2 * Real.exp (-2 * t))) (Ico 0 T) t := he.const_mul A₀
    have h2 : HasDerivWithinAt (fun s ↦ B₀ * ((1 - Real.exp (-2 * s)) / 2))
        (B₀ * ((-(-2 * Real.exp (-2 * t))) / 2)) (Ico 0 T) t :=
      (((he.const_sub 1).div_const 2).const_mul B₀)
    have h3 : HasDerivWithinAt (fun s ↦ Real.exp (-2 * s) * J s)
        ((-2 * Real.exp (-2 * t)) * J t + Real.exp (-2 * t) * (Real.exp (2 * t) * Q t))
        (Ico 0 T) t := he.mul (hJ' t ht)
    refine ((h1.add h2).add h3).congr_deriv ?_
    have hexp_cancel : Real.exp (-2 * t) * Real.exp (2 * t) = 1 := by
      rw [← Real.exp_add]; simp
    dsimp only [H', H, J, Q] at *
    linear_combination Q t * hexp_cancel
  have hH'' : ∀ t ∈ Ico 0 T, HasDerivWithinAt H' (H'' t) (Ico 0 T) t := fun t ht ↦ by
    refine (((hasDerivWithinAt_const t (Ico 0 T) B₀).sub ((hH' t ht).const_mul 2)).add
      (hQ' t ht)).congr_deriv ?_
    dsimp only [H'']; ring
  refine ⟨hH0, hH'0, hH', hH'', fun t _ ↦ by dsimp only [H'']; ring, fun hA₀ hB₀ t ht ↦ ?_⟩
  have h1 : 0 < A₀ * Real.exp (-2 * t) := mul_pos hA₀ (Real.exp_pos _)
  have h2 : 0 ≤ B₀ * ((1 - Real.exp (-2 * t)) / 2) :=
    mul_nonneg hB₀ (div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [ht.1])))
      zero_le_two)
  have h3 : 0 ≤ Real.exp (-2 * t) * J t := mul_nonneg (Real.exp_pos _).le <|
    intervalIntegral.integral_nonneg ht.1 fun s hs ↦ mul_nonneg (Real.exp_pos _).le <|
      intervalIntegral.integral_nonneg hs.1 fun r hr ↦
        hq_nn r ⟨hr.1, (hr.2.trans hs.2).trans_lt ht.2⟩
  dsimp only [H, J, Q] at *; linarith

private lemma integral_exp_two_eq (t : ℝ) :
    Real.exp (-2 * t) * (∫ s in (0 : ℝ)..t, Real.exp (2 * s)) = (1 - Real.exp (-2 * t)) / 2 := by
  have hftc : ∫ s in (0 : ℝ)..t, Real.exp (2 * s) = (Real.exp (2 * t) - 1) / 2 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ ↦ Real.exp (2 * s) / 2) (f' := fun s : ℝ ↦ Real.exp (2 * s))
      (fun s _ ↦ ((hasDerivAt_exp_mul 2 s).div_const 2).congr_deriv (by ring))
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
    simpa [sub_div] using h
  rw [hftc, show Real.exp (-2 * t) * ((Real.exp (2 * t) - 1) / 2) =
    (Real.exp (-2 * t) * Real.exp (2 * t) - Real.exp (-2 * t)) / 2 by ring, ← Real.exp_add]
  simp

private lemma auxiliary_le_of_multiplier_bound {T μ lam A₀ B₀ : ℝ}
    (hμ : 0 ≤ μ) (hlam : 1 < lam)
    {F F' Rhs : ℝ → ℝ} (hF0 : 0 < F 0) (hF'2 : 0 ≤ F' 0 + 2 * F 0)
    (hRhs_cont : ContinuousOn Rhs (Ico 0 T)) (hRhs_nn : ∀ t ∈ Ico 0 T, 0 ≤ Rhs t)
    (hA₀ : A₀ = scatteringMultiplier μ lam 0 * F 0 / 2)
    (hB₀ : B₀ = scatteringMultiplier μ lam 0 * (F' 0 + 2 * F 0))
    (hF_lb : ∀ t ∈ Ico 0 T,
      F 0 * Real.exp (-2 * t) +
        scatteringMultiplier μ lam 0 * (F' 0 + 2 * F 0) * Real.exp (-2 * t) *
          (∫ s in (0 : ℝ)..t, Real.exp (2 * s) / scatteringMultiplier μ lam s) +
        Real.exp (-2 * t) *
          (∫ s in (0 : ℝ)..t, (Real.exp (2 * s) / scatteringMultiplier μ lam s) *
            (∫ r in (0 : ℝ)..s, scatteringMultiplier μ lam r * Rhs r)) ≤ F t) :
    ∀ t ∈ Ico 0 T,
      A₀ * Real.exp (-2 * t) + B₀ * ((1 - Real.exp (-2 * t)) / 2) +
        Real.exp (-2 * t) * ∫ s in (0 : ℝ)..t, Real.exp (2 * s) *
          ∫ r in (0 : ℝ)..s, scatteringMultiplier μ lam 0 * Rhs r ≤ F t := by
  let m : ℝ → ℝ := scatteringMultiplier μ lam
  set m0 : ℝ := m 0
  have hm0_pos : 0 < m0 := scatteringMultiplier_pos μ lam 0
  have hm0_le1 : m0 ≤ 1 := (scatteringMultiplier_bounds hμ hlam le_rfl).2.2
  have hm_c : ContinuousOn m (Ico 0 T) := fun t ht ↦
    (hasDerivAt_scatteringMultiplier hlam.ne'
      (by linarith [ht.1])).continuousAt.continuousWithinAt
  have hq_cont : ContinuousOn (fun r ↦ m0 * Rhs r) (Ico 0 T) := continuousOn_const.mul hRhs_cont
  intro t ht
  have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hterm1 : A₀ * Real.exp (-2 * t) ≤ F 0 * Real.exp (-2 * t) :=
    mul_le_mul_of_nonneg_right (by rw [hA₀]; nlinarith) (Real.exp_pos _).le
  have he2_c : ContinuousOn (fun s ↦ Real.exp (2 * s)) (Icc 0 t) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hexpm_c : ContinuousOn (fun s ↦ Real.exp (2 * s) / m s) (Icc 0 t) :=
    he2_c.div (hm_c.mono hsub) fun s _ ↦ (scatteringMultiplier_pos μ lam s).ne'
  have hterm2 : B₀ * ((1 - Real.exp (-2 * t)) / 2) ≤
      m 0 * (F' 0 + 2 * F 0) * Real.exp (-2 * t) *
        ∫ s in (0 : ℝ)..t, Real.exp (2 * s) / m s := by
    rw [hB₀, ← integral_exp_two_eq t, ← mul_assoc]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht.1
      (he2_c.intervalIntegrable_of_Icc ht.1) (hexpm_c.intervalIntegrable_of_Icc ht.1)
      fun s hs ↦ ?_) (mul_nonneg (mul_nonneg hm0_pos.le hF'2) (Real.exp_pos _).le)
    exact (le_div_iff₀ (scatteringMultiplier_pos μ lam s)).mpr <|
      mul_le_of_le_one_right (Real.exp_pos _).le (scatteringMultiplier_bounds hμ hlam hs.1).2.2
  have hprim_c : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 t) →
      ContinuousOn (fun s ↦ ∫ r in (0 : ℝ)..s, g r) (Icc 0 t) := fun hg ↦ by
    simpa [uIcc_of_le ht.1] using intervalIntegral.continuousOn_primitive_interval
      (a := (0 : ℝ)) (b := t) (by rw [uIcc_of_le ht.1]; exact hg.integrableOn_Icc)
  have hterm3 : Real.exp (-2 * t) *
        (∫ s in (0 : ℝ)..t, Real.exp (2 * s) * ∫ r in (0 : ℝ)..s, m0 * Rhs r) ≤
      Real.exp (-2 * t) *
        (∫ s in (0 : ℝ)..t, (Real.exp (2 * s) / m s) * ∫ r in (0 : ℝ)..s, m r * Rhs r) := by
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on ht.1
      ((he2_c.mul (hprim_c (hq_cont.mono hsub))).intervalIntegrable_of_Icc ht.1)
      ((hexpm_c.mul (hprim_c ((hm_c.mono hsub).mul
        (hRhs_cont.mono hsub)))).intervalIntegrable_of_Icc ht.1) fun s hs ↦ ?_)
      (Real.exp_pos _).le
    have hsub_s : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
    have hinner_nn : 0 ≤ ∫ r in (0 : ℝ)..s, m0 * Rhs r := intervalIntegral.integral_nonneg hs.1
      fun r hr ↦ mul_nonneg hm0_pos.le (hRhs_nn r (hsub (hsub_s hr)))
    have hinner_le : (∫ r in (0 : ℝ)..s, m0 * Rhs r) ≤ ∫ r in (0 : ℝ)..s, m r * Rhs r :=
      intervalIntegral.integral_mono_on hs.1
        ((hq_cont.mono (hsub_s.trans hsub)).intervalIntegrable_of_Icc hs.1)
        (((hm_c.mono (hsub_s.trans hsub)).mul
          (hRhs_cont.mono (hsub_s.trans hsub))).intervalIntegrable_of_Icc hs.1)
        fun r hr ↦ mul_le_mul_of_nonneg_right
          (scatteringMultiplier_bounds hμ hlam hr.1).2.1 (hRhs_nn r (hsub (hsub_s hr)))
    have hexp_le : Real.exp (2 * s) ≤ Real.exp (2 * s) / m s :=
      (le_div_iff₀ (scatteringMultiplier_pos μ lam s)).mpr <|
        mul_le_of_le_one_right (Real.exp_pos _).le (scatteringMultiplier_bounds hμ hlam hs.1).2.2
    exact mul_le_mul hexp_le hinner_le hinner_nn
      (div_nonneg (Real.exp_pos _).le (scatteringMultiplier_pos μ lam s).le)
  linarith [hF_lb t ht]

end AuxiliaryFunctional

/-! ### 3. Scattering-Damping Lifespan Theorem, Dimension Corollaries, and Undamped Case -/

section Theorem1Main

private lemma mem_dim123_props {n : ℕ} (hn : n ∈ ({1, 2, 3} : Set ℕ)) :
    0 < n ∧ (0 : ℝ) ≤ ((n : ℝ) - 1) / 2 ∧ ((n : ℝ) - 1) / 2 ≤ 1 ∧
    ((((n : ℝ) - 1) / 2 < 1) ↔ n ≠ 3) := by
  rcases hn with rfl | rfl | rfl <;> norm_num

/-- Finite-time blow-up and sharp small-data lifespan upper bounds for the damped isentropic
compressible Euler system with $A = 1 / \gamma$, $\overline{\rho} = 1$, $\gamma > 1$, scattering
damping $\lambda > 1$, $\mu \ge 0$, and $n \in \{1, 2, 3\}$. Under compact support in
$\{\|x\| \le R\}$ and weighted initial positivity against `yzTestPhi n`, there exist
$\varepsilon_0 > 0$ and $C > 0$ such that for every $\varepsilon \in (0, \varepsilon_0]$, the
lifespan is strictly positive and finite and satisfies
$T_\varepsilon \le C \varepsilon^{-2 / (3 - n)}$ for $n \in \{1, 2\}$ and
$T_\varepsilon \le \exp(C \varepsilon^{-1})$ for $n = 3$. -/
theorem thm1 {n : ℕ} (hn : n ∈ ({1, 2, 3} : Set ℕ)) {γ lam μ R : ℝ}
    (hγ : 1 < γ) (hlam : 1 < lam) (hμ : 0 ≤ μ) (hR : 0 < R)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hu₀ : ContDiff ℝ ∞ u₀)
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hρ₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), ρ₀ x * yzTestPhi n x)
    (hu₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
      u₀ x i * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1)) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀,
      (0 : WithTop ℝ) < eulerLifespan n γ (1 / γ) 1 μ lam ε ρ₀ u₀ ∧
      eulerLifespan n γ (1 / γ) 1 μ lam ε ρ₀ u₀ ≠ ⊤ ∧
      (∀ T > 0, ∀ ρ u, IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u →
        if n = 3 then T ≤ Real.exp (C * ε ^ (-1 : ℝ))
        else T ≤ C * ε ^ (-(2 / (3 - (n : ℝ))))) ∧
      eulerLifespan n γ (1 / γ) 1 μ lam ε ρ₀ u₀ ≤
        if n = 3 then (Real.exp (C * ε ^ (-1 : ℝ)) : WithTop ℝ)
        else ((C * ε ^ (-(2 / (3 - (n : ℝ)))) : ℝ) : WithTop ℝ) := by
  obtain ⟨hn_pos, hlamLZ₀, hlamLZ₁, hlamLZ_lt⟩ := mem_dim123_props hn
  obtain ⟨ε_loc, hε_loc, hloc⟩ :=
    exists_eps_dampedEuler_local_existence (lam := lam) hγ hμ hR hρ₀ hu₀ hsupp
  obtain ⟨ε_init, hε_init, hinit⟩ :=
    exists_eps_yzFunctional_init_pos hρ₀.continuous hu₀.continuous hsupp hρ₀_pos hu₀_pos
  obtain ⟨c_nl, hc_nl, hnl⟩ := integral_eulerPressureRem_yzTestPsi_ge hn_pos hγ hR
  set m0 : ℝ := scatteringMultiplier μ lam 0
  have hm0_pos : 0 < m0 := scatteringMultiplier_pos μ lam 0
  set I₀ : ℝ := ∫ x : EuclideanSpace ℝ (Fin n), ρ₀ x * yzTestPhi n x
  set k₀ : ℝ := m0 * I₀ / 2
  have hk₀_pos : 0 < k₀ := by positivity
  set lam_LZ : ℝ := ((n : ℝ) - 1) / 2
  obtain ⟨ε_LZ, hε_LZ, C_LZ, hC_LZ, hbound⟩ := liZhou_lifespan_le_of_damped_two
    hlamLZ₀ hlamLZ₁ (mul_pos hm0_pos hc_nl) (isTwoPowerGrowth_effectiveUpsilon hγ)
  set ε₀ : ℝ := min (ε_loc / 2) (min ε_init (ε_LZ / k₀))
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hε_loc) (lt_min hε_init (div_pos hε_LZ hk₀_pos))
  set C : ℝ := if n = 3 then C_LZ * k₀⁻¹ else C_LZ * k₀ ^ (-(2 / (3 - (n : ℝ))))
  have hC_pos : 0 < C := by
    dsimp only [C]; split_ifs
    · exact mul_pos hC_LZ (inv_pos.mpr hk₀_pos)
    · exact mul_pos hC_LZ (Real.rpow_pos_of_pos hk₀_pos _)
  refine ⟨ε₀, hε₀_pos, C, hC_pos, fun ε hε ↦ ?_⟩
  have hε_loc' : ε ∈ Ioo 0 ε_loc :=
    ⟨hε.1, hε.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε_loc))⟩
  have hε_init' : ε ∈ Ioc 0 ε_init :=
    ⟨hε.1, hε.2.trans ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hε_LZ' : k₀ * ε ∈ Ioc 0 ε_LZ :=
    ⟨mul_pos hk₀_pos hε.1, by
      have h1 : ε ≤ ε_LZ / k₀ := hε.2.trans ((min_le_right _ _).trans (min_le_right _ _))
      exact (mul_le_mul_of_nonneg_left h1 hk₀_pos.le).trans_eq (mul_div_cancel₀ _ hk₀_pos.ne')⟩
  obtain ⟨_, ⟨T_ex, hT_ex, ρ_ex, u_ex, hsol_ex⟩, hlife_pos⟩ := hloc ε hε_loc'
  obtain ⟨hF0_expr_pos, hF'0_expr_pos⟩ := hinit ε hε_init'
  have hT_bound : ∀ T > 0, ∀ ρ u, IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u →
      if n = 3 then T ≤ Real.exp (C * ε ^ (-1 : ℝ))
      else T ≤ C * ε ^ (-(2 / (3 - (n : ℝ)))) := fun T hT ρ u hsol ↦ by
    let F : ℝ → ℝ := yzFunctional n ρ
    let F' : ℝ → ℝ := yzFunctionalDeriv n ρ
    let d : ℝ → ℝ := eulerDampingCoeff μ lam
    let F'' : ℝ → ℝ := fun t ↦ yzNonlinRHS n γ ρ u t - 2 * F' t - d t * (F' t + F t)
    obtain ⟨hF', hF'', hF''_cont, hF_ode⟩ := yzFunctional_secondOrder_ode hγ hμ hR hsupp hsol
    have hFc : ContinuousOn F (Ico 0 T) := fun t ht ↦ (hF' t ht).continuousWithinAt
    have hF0_eq : F 0 = ε * I₀ := yzFunctional_zero hsol
    have hF0_pos : 0 < F 0 := hF0_eq ▸ hF0_expr_pos
    have hF'add_pos : 0 < F' 0 + F 0 :=
      (yzFunctional_init_deriv_add_eq hsupp hsol).symm ▸ hF'0_expr_pos
    have hF'2_nn : 0 ≤ F' 0 + 2 * F 0 := by linarith
    let Rhs : ℝ → ℝ := fun t ↦
      c_nl * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) * effectiveUpsilon γ (F t)
    have hRhs_cont : ContinuousOn Rhs (Ico 0 T) :=
      (continuousOn_const.mul ((continuous_const.add (continuous_id.pow 2)).rpow_const
        fun s ↦ Or.inl (by dsimp; positivity)).continuousOn).mul
        ((isNFunction_orliczUpsilon (lt_min hγ one_lt_two)).continuous.comp_continuousOn hFc)
    have hRhs_nn : ∀ t ∈ Ico 0 T, 0 ≤ Rhs t := fun t _ ↦
      mul_nonneg (mul_nonneg hc_nl.le (Real.rpow_pos_of_pos (by positivity) _).le)
        (effectiveUpsilon_nonneg hγ _)
    have hRhs_le : ∀ t ∈ Ico 0 T, Rhs t ≤ F'' t + 2 * F' t + d t * (F' t + F t) := fun t ht ↦ by
      rw [hF_ode t ht]
      have hρt_cont : Continuous (ρ t) := continuousOn_univ.mp <|
        (hsol.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x _ ↦ ⟨ht, mem_univ x⟩)
      have hfsp := dampedEuler_finite_speed_of_propagation hγ hμ hR hsupp hsol t ht
      exact (hnl t ht.1 (ρ t) hρt_cont (fun x ↦ (hsol.2.2.2.1 t ht x).le)
        fun x hx ↦ (hfsp x hx).1).trans (integral_eulerPressureRem_le_yzNonlinRHS hsol ht)
    have hd_cont : ContinuousOn d (Ico 0 T) := fun t ht ↦
      (hasDerivAt_eulerDampingCoeff μ lam (by linarith [ht.1])).continuousAt.continuousWithinAt
    obtain ⟨hF_pos, hF_lb⟩ := multiplier_integral_lower_bound_and_pos hT hF' hF'' hF''_cont
      hd_cont (fun t ht ↦ eulerDampingCoeff_nonneg hμ (by linarith [ht.1]))
      (fun t _ ↦ scatteringMultiplier_pos μ lam t)
      (fun t ht ↦ (hasDerivAt_scatteringMultiplier hlam.ne' (by linarith [ht.1])).hasDerivWithinAt)
      hRhs_cont hRhs_nn hRhs_le hF0_pos hF'2_nn
    set A₀ : ℝ := m0 * F 0 / 2
    set B₀ : ℝ := m0 * (F' 0 + 2 * F 0)
    let q : ℝ → ℝ := fun r ↦ m0 * Rhs r
    let H : ℝ → ℝ := fun t ↦
      A₀ * Real.exp (-2 * t) + B₀ * ((1 - Real.exp (-2 * t)) / 2) +
        Real.exp (-2 * t) * ∫ s in (0 : ℝ)..t, Real.exp (2 * s) * ∫ r in (0 : ℝ)..s, q r
    let H' : ℝ → ℝ := fun t ↦ B₀ - 2 * H t + ∫ r in (0 : ℝ)..t, q r
    let H'' : ℝ → ℝ := fun t ↦ q t - 2 * H' t
    obtain ⟨hH0, hH'0, hH', hH'', hH_ode, hH_pos_fn⟩ :=
      auxiliary_double_integral_ode (A₀ := A₀) (B₀ := B₀) (q := q)
        (continuousOn_const.mul hRhs_cont) fun t ht ↦ mul_nonneg hm0_pos.le (hRhs_nn t ht)
    have hH_pos : ∀ t ∈ Ico 0 T, 0 < H t :=
      hH_pos_fn (by positivity) (mul_nonneg hm0_pos.le hF'2_nn)
    have hH_le_F : ∀ t ∈ Ico 0 T, H t ≤ F t := auxiliary_le_of_multiplier_bound hμ hlam
      hF0_pos hF'2_nn hRhs_cont hRhs_nn rfl rfl hF_lb
    have hH_ineq : ∀ t ∈ Ico 0 T, (m0 * c_nl) * (1 + t ^ 2) ^ (-(lam_LZ / 2)) *
        effectiveUpsilon γ (H t) ≤ H'' t + 2 * H' t := fun t ht ↦ by
      rw [show H'' t + 2 * H' t = q t from hH_ode t ht]
      have hmono := (strictMonoOn_effectiveUpsilon hγ).monotoneOn
        (hH_pos t ht).le (hF_pos t ht).le (hH_le_F t ht)
      rw [show -(lam_LZ / 2) = -((n - 1 : ℝ) / 4) by dsimp only [lam_LZ]; ring]
      calc (m0 * c_nl) * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) * effectiveUpsilon γ (H t)
          ≤ (m0 * c_nl) * (1 + t ^ 2) ^ (-((n - 1 : ℝ) / 4)) * effectiveUpsilon γ (F t) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ = q t := by dsimp only [q, Rhs]; ring
    have hH0_val : H 0 = k₀ * ε :=
      hH0.trans (by dsimp only [A₀, k₀]; rw [hF0_eq]; ring)
    have hH'0_nn : 0 ≤ H' 0 := by
      rw [show H' 0 = B₀ - 2 * A₀ from hH'0]; dsimp only [A₀, B₀]
      have : m0 * (F' 0 + 2 * F 0) - 2 * (m0 * F 0 / 2) = m0 * (F' 0 + F 0) := by ring
      rw [this]; exact mul_nonneg hm0_pos.le hF'add_pos.le
    have hT_raw := hbound (k₀ * ε) hε_LZ' T hT H H' H'' hH' hH'' hH_ineq hH0_val hH'0_nn
    by_cases hn3 : n = 3
    · have hnot : ¬ lam_LZ < 1 := mt hlamLZ_lt.mp (not_not.mpr hn3)
      simp only [hnot, ↓reduceIte] at hT_raw
      simp only [hn3, ↓reduceIte, C]
      refine hT_raw.trans_eq ?_
      rw [Real.mul_rpow hk₀_pos.le hε.1.le, Real.rpow_neg_one, ← mul_assoc]
    · have hlt : lam_LZ < 1 := hlamLZ_lt.mpr hn3
      simp only [hlt, ↓reduceIte] at hT_raw
      simp only [hn3, ↓reduceIte, C]
      have hexp_eq : -(1 / (1 - lam_LZ)) = -(2 / (3 - (n : ℝ))) := by
        dsimp only [lam_LZ]
        rcases hn with rfl | rfl | rfl
        · norm_num
        · norm_num
        · exact absurd rfl hn3
      rw [hexp_eq] at hT_raw
      refine hT_raw.trans_eq ?_
      rw [Real.mul_rpow hk₀_pos.le hε.1.le, ← mul_assoc]
  set B : ℝ := if n = 3 then Real.exp (C * ε ^ (-1 : ℝ)) else C * ε ^ (-(2 / (3 - (n : ℝ))))
  have hlife_le : eulerLifespan n γ (1 / γ) 1 μ lam ε ρ₀ u₀ ≤ (B : WithTop ℝ) := by
    rw [eulerLifespan_def]
    refine csSup_le ⟨(T_ex : WithTop ℝ), T_ex, ⟨hT_ex, ρ_ex, u_ex, hsol_ex⟩, rfl⟩ ?_
    rintro _ ⟨T, ⟨hT, ρ, u, hsol⟩, rfl⟩
    exact WithTop.coe_le_coe.mpr <| by
      dsimp only [B]; split_ifs with h3 <;> simpa [h3] using hT_bound T hT ρ u hsol
  have hB_eq : (B : WithTop ℝ) =
      if n = 3 then (Real.exp (C * ε ^ (-1 : ℝ)) : WithTop ℝ)
      else ((C * ε ^ (-(2 / (3 - (n : ℝ)))) : ℝ) : WithTop ℝ) := by
    dsimp only [B]; split_ifs <;> rfl
  exact ⟨hlife_pos, ne_top_of_le_ne_top WithTop.coe_ne_top hlife_le, hT_bound, hB_eq ▸ hlife_le⟩

/-- One-dimensional specialization of `thm1`: $T_\varepsilon \le C \varepsilon^{-1}$. -/
theorem thm1_dim1 {γ lam μ R : ℝ} (hγ : 1 < γ) (hlam : 1 < lam) (hμ : 0 ≤ μ) (hR : 0 < R)
    {ρ₀ : EuclideanSpace ℝ (Fin 1) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hu₀ : ContDiff ℝ ∞ u₀)
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hρ₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 1), ρ₀ x * yzTestPhi 1 x)
    (hu₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 1), ∑ i : Fin 1,
      u₀ x i * fderiv ℝ (yzTestPhi 1) x (EuclideanSpace.single i 1)) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀,
      (0 : WithTop ℝ) < eulerLifespan 1 γ (1 / γ) 1 μ lam ε ρ₀ u₀ ∧
      eulerLifespan 1 γ (1 / γ) 1 μ lam ε ρ₀ u₀ ≠ ⊤ ∧
      (∀ T > 0, ∀ ρ u, IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u →
        T ≤ C * ε ^ (-1 : ℝ)) ∧
      eulerLifespan 1 γ (1 / γ) 1 μ lam ε ρ₀ u₀ ≤ ((C * ε ^ (-1 : ℝ) : ℝ) : WithTop ℝ) := by
  obtain ⟨ε₀, hε₀, C, hC, h⟩ := thm1 (n := 1) (by simp) hγ hlam hμ hR hρ₀ hu₀ hsupp hρ₀_pos hu₀_pos
  have hexp : -(2 / (3 - ((1 : ℕ) : ℝ))) = (-1 : ℝ) := by norm_num
  refine ⟨ε₀, hε₀, C, hC, fun ε hε ↦ ?_⟩
  obtain ⟨hpos, hne, hT, hle⟩ := h ε hε
  refine ⟨hpos, hne, fun T hTp ρ u hsol ↦ ?_, ?_⟩
  · simpa only [show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, hexp] using hT T hTp ρ u hsol
  · simpa only [show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, hexp] using hle

/-- Two-dimensional specialization of `thm1`: $T_\varepsilon \le C \varepsilon^{-2}$. -/
theorem thm1_dim2 {γ lam μ R : ℝ} (hγ : 1 < γ) (hlam : 1 < lam) (hμ : 0 ≤ μ) (hR : 0 < R)
    {ρ₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hu₀ : ContDiff ℝ ∞ u₀)
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hρ₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), ρ₀ x * yzTestPhi 2 x)
    (hu₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 2), ∑ i : Fin 2,
      u₀ x i * fderiv ℝ (yzTestPhi 2) x (EuclideanSpace.single i 1)) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀,
      (0 : WithTop ℝ) < eulerLifespan 2 γ (1 / γ) 1 μ lam ε ρ₀ u₀ ∧
      eulerLifespan 2 γ (1 / γ) 1 μ lam ε ρ₀ u₀ ≠ ⊤ ∧
      (∀ T > 0, ∀ ρ u, IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u →
        T ≤ C * ε ^ (-2 : ℝ)) ∧
      eulerLifespan 2 γ (1 / γ) 1 μ lam ε ρ₀ u₀ ≤ ((C * ε ^ (-2 : ℝ) : ℝ) : WithTop ℝ) := by
  obtain ⟨ε₀, hε₀, C, hC, h⟩ := thm1 (n := 2) (by simp) hγ hlam hμ hR hρ₀ hu₀ hsupp hρ₀_pos hu₀_pos
  have hexp : -(2 / (3 - ((2 : ℕ) : ℝ))) = (-2 : ℝ) := by norm_num
  refine ⟨ε₀, hε₀, C, hC, fun ε hε ↦ ?_⟩
  obtain ⟨hpos, hne, hT, hle⟩ := h ε hε
  refine ⟨hpos, hne, fun T hTp ρ u hsol ↦ ?_, ?_⟩
  · simpa only [show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, hexp] using hT T hTp ρ u hsol
  · simpa only [show (2 : ℕ) ≠ 3 by decide, ↓reduceIte, hexp] using hle

/-- Three-dimensional specialization of `thm1`:
$T_\varepsilon \le \exp(C \varepsilon^{-1})$. -/
theorem thm1_dim3 {γ lam μ R : ℝ} (hγ : 1 < γ) (hlam : 1 < lam) (hμ : 0 ≤ μ) (hR : 0 < R)
    {ρ₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hu₀ : ContDiff ℝ ∞ u₀)
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hρ₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 3), ρ₀ x * yzTestPhi 3 x)
    (hu₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin 3), ∑ i : Fin 3,
      u₀ x i * fderiv ℝ (yzTestPhi 3) x (EuclideanSpace.single i 1)) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀,
      (0 : WithTop ℝ) < eulerLifespan 3 γ (1 / γ) 1 μ lam ε ρ₀ u₀ ∧
      eulerLifespan 3 γ (1 / γ) 1 μ lam ε ρ₀ u₀ ≠ ⊤ ∧
      (∀ T > 0, ∀ ρ u, IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T ρ₀ u₀ ρ u →
        T ≤ Real.exp (C * ε ^ (-1 : ℝ))) ∧
      eulerLifespan 3 γ (1 / γ) 1 μ lam ε ρ₀ u₀ ≤
        (Real.exp (C * ε ^ (-1 : ℝ)) : WithTop ℝ) := by
  obtain ⟨ε₀, hε₀, C, hC, h⟩ := thm1 (n := 3) (by simp) hγ hlam hμ hR hρ₀ hu₀ hsupp hρ₀_pos hu₀_pos
  refine ⟨ε₀, hε₀, C, hC, fun ε hε ↦ ?_⟩
  simpa using h ε hε

/-- Undamped specialization ($\mu = 0$): because zero damping is independent of $\lambda$, the
lifespan upper bounds of `thm1` hold for arbitrary $\lambda \in \mathbb{R}$ and every
$\gamma > 1$. -/
theorem thm1_undamped {n : ℕ} (hn : n ∈ ({1, 2, 3} : Set ℕ)) {γ lam R : ℝ}
    (hγ : 1 < γ) (hR : 0 < R)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hu₀ : ContDiff ℝ ∞ u₀)
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hρ₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), ρ₀ x * yzTestPhi n x)
    (hu₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
      u₀ x i * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1)) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀,
      (0 : WithTop ℝ) < eulerLifespan n γ (1 / γ) 1 0 lam ε ρ₀ u₀ ∧
      eulerLifespan n γ (1 / γ) 1 0 lam ε ρ₀ u₀ ≠ ⊤ ∧
      (∀ T > 0, ∀ ρ u, IsDampedEulerSolution γ (1 / γ) 1 0 lam ε T ρ₀ u₀ ρ u →
        if n = 3 then T ≤ Real.exp (C * ε ^ (-1 : ℝ))
        else T ≤ C * ε ^ (-(2 / (3 - (n : ℝ))))) ∧
      eulerLifespan n γ (1 / γ) 1 0 lam ε ρ₀ u₀ ≤
        if n = 3 then (Real.exp (C * ε ^ (-1 : ℝ)) : WithTop ℝ)
        else ((C * ε ^ (-(2 / (3 - (n : ℝ)))) : ℝ) : WithTop ℝ) := by
  have hsol_iff : ∀ ε T ρ u, IsDampedEulerSolution γ (1 / γ) 1 0 lam ε T ρ₀ u₀ ρ u ↔
      IsDampedEulerSolution γ (1 / γ) 1 0 2 ε T ρ₀ u₀ ρ u := fun ε T ρ u ↦ by
    simp [isDampedEulerSolution_iff]
  have hlife_eq : ∀ ε, eulerLifespan n γ (1 / γ) 1 0 lam ε ρ₀ u₀ =
      eulerLifespan n γ (1 / γ) 1 0 2 ε ρ₀ u₀ := fun ε ↦ by
    simp only [eulerLifespan_def, hsol_iff]
  obtain ⟨ε₀, hε₀, C, hC, h⟩ :=
    thm1 hn hγ (by norm_num : (1 : ℝ) < 2) le_rfl hR hρ₀ hu₀ hsupp hρ₀_pos hu₀_pos
  refine ⟨ε₀, hε₀, C, hC, fun ε hε ↦ ?_⟩
  obtain ⟨hpos, hne, hT, hle⟩ := h ε hε
  rw [hlife_eq]
  exact ⟨hpos, hne, fun T hTp ρ u hsol ↦ hT T hTp ρ u ((hsol_iff ε T ρ u).mp hsol), hle⟩

end Theorem1Main

/-! ### 4. Scaling Reduction for General $(A, \overline{\rho}, R)$ -/

section ScalingInvariance

private lemma fderiv_const_mul_comp_smul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {c b : ℝ} {y v : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f (b • y)) :
    fderiv ℝ (fun z ↦ c * f (b • z)) y v = c * b * fderiv ℝ f (b • y) v := by
  have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ c * f (b • z))
      (c • ((fderiv ℝ f (b • y)).comp (b • ContinuousLinearMap.id ℝ _))) y :=
    (hf.hasFDerivAt.comp y ((hasFDerivAt_id y).const_smul b)).const_mul c
  rw [hcomp.fderiv]; simp [smul_eq_mul, mul_assoc]

private lemma isDampedEulerSolution_scale {n : ℕ} {γ A rhoBar μ lam ε T a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsol : IsDampedEulerSolution γ A rhoBar μ lam ε T ρ₀ u₀ ρ u) :
    IsDampedEulerSolution γ (A * (b ^ 2)⁻¹ * a ^ (1 - γ)) (a * rhoBar) μ lam ε T
      (fun y ↦ a * ρ₀ (b • y)) (fun y ↦ b⁻¹ • u₀ (b • y))
      (fun t y ↦ a * ρ t (b • y)) (fun t y ↦ b⁻¹ • u t (b • y)) := by
  obtain ⟨hT, hρc, huc, hρpos, hbdd, hmass, hmom, hinit⟩ := isDampedEulerSolution_iff.mp hsol
  let φ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ × EuclideanSpace ℝ (Fin n) := fun p ↦ (p.1, b • p.2)
  have hφ_cd : ContDiff ℝ 1 φ := contDiff_fst.prodMk ((contDiff_const (c := b)).smul contDiff_snd)
  have hφ_maps : MapsTo φ (Ico 0 T ×ˢ univ) (Ico 0 T ×ˢ univ) := fun p hp ↦ ⟨hp.1, mem_univ _⟩
  have hρc' : ContDiffOn ℝ 1 (Function.uncurry fun t y ↦ a * ρ t (b • y)) (Ico 0 T ×ˢ univ) :=
    contDiffOn_const.mul (hρc.comp hφ_cd.contDiffOn hφ_maps)
  have huc' : ContDiffOn ℝ 1 (Function.uncurry fun t y ↦ b⁻¹ • u t (b • y)) (Ico 0 T ×ˢ univ) :=
    (contDiffOn_const (c := b⁻¹)).smul (huc.comp hφ_cd.contDiffOn hφ_maps)
  have hslice_ρ : ∀ t ∈ Ico 0 T, ContDiff ℝ 1 (ρ t) := fun t ht ↦ contDiffOn_univ.mp <|
    hρc.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z _ ↦ ⟨ht, mem_univ z⟩
  have hslice_ui : ∀ t ∈ Ico 0 T, ∀ i : Fin n, ContDiff ℝ 1 (fun z ↦ u t z i) := fun t ht i ↦
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin n ↦ ℝ) i).contDiff.comp <|
      contDiffOn_univ.mp <| huc.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun z _ ↦ ⟨ht, mem_univ z⟩
  refine isDampedEulerSolution_iff.mpr ⟨hT, hρc', huc', fun t ht y ↦ mul_pos ha (hρpos t ht _),
    fun T₀ hT₀ ↦ ?_, fun t ht y ↦ ?_, fun t ht y i ↦ ?_, fun y ↦ ?_⟩
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp (hbdd T₀ hT₀)
    refine isBounded_iff_forall_norm_le.mpr ⟨max a b⁻¹ * max M 0, ?_⟩
    rintro _ ⟨⟨t, y⟩, ⟨ht, _⟩, rfl⟩
    have hnorm := (hM (ρ t (b • y), u t (b • y)) ⟨(t, b • y), ⟨ht, mem_univ _⟩, rfl⟩).trans
      (le_max_left M 0)
    rw [Prod.norm_def] at hnorm ⊢
    have h1 : ‖a * ρ t (b • y)‖ ≤ max a b⁻¹ * max M 0 := by
      rw [norm_mul, Real.norm_of_nonneg ha.le]
      exact mul_le_mul (le_max_left _ _) ((le_max_left _ _).trans hnorm) (norm_nonneg _)
        (ha.le.trans (le_max_left _ _))
    have h2 : ‖b⁻¹ • u t (b • y)‖ ≤ max a b⁻¹ * max M 0 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hb).le]
      exact mul_le_mul (le_max_right _ _) ((le_max_right _ _).trans hnorm) (norm_nonneg _)
        (ha.le.trans (le_max_left _ _))
    exact max_le h1 h2
  · have htIco : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
    have hdt : deriv (fun s ↦ a * ρ s (b • y)) t = a * deriv (fun s ↦ ρ s (b • y)) t :=
      deriv_const_mul_field a
    have hfx : ∀ i : Fin n,
        fderiv ℝ (fun z ↦ a * ρ t (b • z) * (b⁻¹ • u t (b • z)) i) y (EuclideanSpace.single i 1) =
          a * fderiv ℝ (fun z ↦ ρ t z * u t z i) (b • y) (EuclideanSpace.single i 1) := fun i ↦ by
      have heq : (fun z ↦ a * ρ t (b • z) * (b⁻¹ • u t (b • z)) i) =
          fun z ↦ (a * b⁻¹) * (ρ t (b • z) * u t (b • z) i) := funext fun z ↦ by
        simp [PiLp.smul_apply, smul_eq_mul]; ring
      rw [heq, fderiv_const_mul_comp_smul (((hslice_ρ t htIco).mul
        (hslice_ui t htIco i)).differentiable one_ne_zero (b • y))]
      field_simp [hb.ne']
    rw [hdt, Finset.sum_congr rfl fun i _ ↦ hfx i, ← Finset.mul_sum, ← mul_add,
      hmass t ht (b • y), mul_zero]
  · have htIco : t ∈ Ico 0 T := Ioo_subset_Ico_self ht
    have hdt : deriv (fun s ↦ a * ρ s (b • y) * (b⁻¹ • u s (b • y)) i) t =
        (a * b⁻¹) * deriv (fun s ↦ ρ s (b • y) * u s (b • y) i) t := by
      have heq : (fun s ↦ a * ρ s (b • y) * (b⁻¹ • u s (b • y)) i) =
          fun s ↦ (a * b⁻¹) * (ρ s (b • y) * u s (b • y) i) := funext fun s ↦ by
        simp [PiLp.smul_apply, smul_eq_mul]; ring
      rw [heq, deriv_const_mul_field]
    have hfl : ∀ j : Fin n,
        fderiv ℝ (fun z ↦ a * ρ t (b • z) * (b⁻¹ • u t (b • z)) i * (b⁻¹ • u t (b • z)) j) y
          (EuclideanSpace.single j 1) =
        (a * b⁻¹) * fderiv ℝ (fun z ↦ ρ t z * u t z i * u t z j) (b • y)
          (EuclideanSpace.single j 1) := fun j ↦ by
      have heq : (fun z ↦ a * ρ t (b • z) * (b⁻¹ • u t (b • z)) i * (b⁻¹ • u t (b • z)) j) =
          fun z ↦ (a * b⁻¹ * b⁻¹) * (ρ t (b • z) * u t (b • z) i * u t (b • z) j) :=
        funext fun z ↦ by simp [PiLp.smul_apply, smul_eq_mul]; ring
      rw [heq, fderiv_const_mul_comp_smul ((((hslice_ρ t htIco).mul
        (hslice_ui t htIco i)).mul (hslice_ui t htIco j)).differentiable one_ne_zero (b • y))]
      field_simp [hb.ne']
    have hpr : fderiv ℝ (fun z ↦ A * (b ^ 2)⁻¹ * a ^ (1 - γ) * (a * ρ t (b • z)) ^ γ) y
        (EuclideanSpace.single i 1) =
        (a * b⁻¹) * fderiv ℝ (fun z ↦ A * (ρ t z) ^ γ) (b • y) (EuclideanSpace.single i 1) := by
      have ha_pow : a ^ (1 - γ) * a ^ γ = a := by
        rw [← Real.rpow_add ha]; simp
      have heq : (fun z ↦ A * (b ^ 2)⁻¹ * a ^ (1 - γ) * (a * ρ t (b • z)) ^ γ) =
          fun z ↦ (a * (b ^ 2)⁻¹) * (A * (ρ t (b • z)) ^ γ) := funext fun z ↦ by
        rw [Real.mul_rpow ha.le (hρpos t htIco (b • z)).le]
        linear_combination (A * (b ^ 2)⁻¹ * (ρ t (b • z)) ^ γ) * ha_pow
      have hdiff_p : DifferentiableAt ℝ (fun z ↦ A * (ρ t z) ^ γ) (b • y) :=
        (((Real.hasDerivAt_rpow_const (p := γ)
          (Or.inl (hρpos t htIco (b • y)).ne')).comp_hasFDerivAt (b • y)
          ((hslice_ρ t htIco).differentiable one_ne_zero (b • y)).hasFDerivAt).const_mul
          A).differentiableAt
      rw [heq, fderiv_const_mul_comp_smul hdiff_p]; field_simp [hb.ne']
    have hdamp : (μ / (1 + t) ^ lam) * (a * ρ t (b • y) * (b⁻¹ • u t (b • y)) i) =
        (a * b⁻¹) * ((μ / (1 + t) ^ lam) * (ρ t (b • y) * u t (b • y) i)) := by
      simp [PiLp.smul_apply, smul_eq_mul]; ring
    rw [hdt, Finset.sum_congr rfl fun j _ ↦ hfl j, ← Finset.mul_sum, hpr, hdamp,
      ← mul_add, ← mul_add, ← mul_add, hmom t ht (b • y) i, mul_zero]
  · refine ⟨?_, ?_⟩
    · rw [(hinit (b • y)).1, smul_comm]
    · rw [(hinit (b • y)).2]; ring

/-- Parameter scaling equivalence: for $\gamma > 1$, $A > 0$, $\overline{\rho} > 0$, and equilibrium
sound speed $c_0 = \sqrt{A \gamma \overline{\rho}^{\gamma - 1}}$, rescaling density by
$\overline{\rho}^{-1}$, velocity by $c_0^{-1}$, and space by $x = c_0 y$ maps
`IsDampedEulerSolution γ A rhoBar` equivalently onto normalized parameters $A = 1 / \gamma$,
$\overline{\rho} = 1$. -/
theorem isDampedEulerSolution_rescale_iff {n : ℕ} {γ A rhoBar μ lam ε T : ℝ}
    (hγ : 1 < γ) (hA : 0 < A) (hrhoBar : 0 < rhoBar)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsDampedEulerSolution γ A rhoBar μ lam ε T ρ₀ u₀ ρ u ↔
      IsDampedEulerSolution γ (1 / γ) 1 μ lam ε T
        (fun y ↦ rhoBar⁻¹ * ρ₀ (Real.sqrt (A * γ * rhoBar ^ (γ - 1)) • y))
        (fun y ↦ (Real.sqrt (A * γ * rhoBar ^ (γ - 1)))⁻¹ •
          u₀ (Real.sqrt (A * γ * rhoBar ^ (γ - 1)) • y))
        (fun t y ↦ rhoBar⁻¹ * ρ t (Real.sqrt (A * γ * rhoBar ^ (γ - 1)) • y))
        (fun t y ↦ (Real.sqrt (A * γ * rhoBar ^ (γ - 1)))⁻¹ •
          u t (Real.sqrt (A * γ * rhoBar ^ (γ - 1)) • y)) := by
  set c₀ : ℝ := Real.sqrt (A * γ * rhoBar ^ (γ - 1))
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hc₀_sq : c₀ ^ 2 = A * γ * rhoBar ^ (γ - 1) := Real.sq_sqrt (by positivity)
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  have hA_fwd : A * (c₀ ^ 2)⁻¹ * (rhoBar⁻¹) ^ (1 - γ) = 1 / γ := by
    rw [hc₀_sq, Real.inv_rpow hrhoBar.le, ← Real.rpow_neg hrhoBar.le, neg_sub]
    field_simp [hA.ne', hγ0.ne', (Real.rpow_pos_of_pos hrhoBar (γ - 1)).ne']
  have hA_bwd : (1 / γ) * ((c₀⁻¹) ^ 2)⁻¹ * rhoBar ^ (1 - γ) = A := by
    rw [inv_pow, inv_inv, hc₀_sq, show (1 / γ) * (A * γ * rhoBar ^ (γ - 1)) * rhoBar ^ (1 - γ) =
      (1 / γ * γ) * A * (rhoBar ^ (γ - 1) * rhoBar ^ (1 - γ)) by ring,
      one_div_mul_cancel hγ0.ne', one_mul, ← Real.rpow_add hrhoBar]
    simp
  constructor
  · intro hsol
    simpa only [hA_fwd, inv_mul_cancel₀ hrhoBar.ne'] using
      isDampedEulerSolution_scale (inv_pos.mpr hrhoBar) hc₀ hsol
  · intro hsol
    have hback := isDampedEulerSolution_scale hrhoBar (inv_pos.mpr hc₀) hsol
    simpa only [hA_bwd, mul_one, inv_inv, mul_inv_cancel_left₀ hrhoBar.ne',
      smul_inv_smul₀ hc₀.ne', smul_smul, mul_inv_cancel₀ hc₀.ne', one_smul] using hback

/-- Exact invariance of `eulerLifespan` under the $(A, \overline{\rho}) \mapsto (1 / \gamma, 1)$
rescaling with sound speed $c_0 = \sqrt{A \gamma \overline{\rho}^{\gamma - 1}}$. -/
theorem eulerLifespan_rescale {n : ℕ} {γ A rhoBar μ lam ε : ℝ}
    (hγ : 1 < γ) (hA : 0 < A) (hrhoBar : 0 < rhoBar)
    (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    eulerLifespan n γ A rhoBar μ lam ε ρ₀ u₀ =
      eulerLifespan n γ (1 / γ) 1 μ lam ε
        (fun y ↦ rhoBar⁻¹ * ρ₀ (Real.sqrt (A * γ * rhoBar ^ (γ - 1)) • y))
        (fun y ↦ (Real.sqrt (A * γ * rhoBar ^ (γ - 1)))⁻¹ •
          u₀ (Real.sqrt (A * γ * rhoBar ^ (γ - 1)) • y)) := by
  set c₀ : ℝ := Real.sqrt (A * γ * rhoBar ^ (γ - 1)) with hc₀_def
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  simp only [eulerLifespan_def]
  congr 1; ext T; simp only [mem_image, mem_ofPred_eq]
  refine exists_congr fun s ↦ and_congr_left fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨ρ, u, hsol⟩
    exact ⟨_, _, (isDampedEulerSolution_rescale_iff hγ hA hrhoBar).mp hsol⟩
  · rintro ⟨ρ', u', hsol⟩
    refine ⟨fun t x ↦ rhoBar * ρ' t (c₀⁻¹ • x), fun t x ↦ c₀ • u' t (c₀⁻¹ • x), ?_⟩
    rw [isDampedEulerSolution_rescale_iff hγ hA hrhoBar]
    simpa only [← hc₀_def, inv_mul_cancel_left₀ hrhoBar.ne', inv_smul_smul₀ hc₀.ne'] using hsol

/-- General-parameter scattering-damping lifespan upper bounds for arbitrary pressure constant
$A > 0$, background density $\overline{\rho} > 0$, and initial support radius $R > 0$, with
positivity tested against the sound-speed-rescaled eigenfunction $x \mapsto \phi(c_0^{-1} x)$
where $c_0 = \sqrt{A \gamma \overline{\rho}^{\gamma - 1}}$. -/
theorem thm1_general {n : ℕ} (hn : n ∈ ({1, 2, 3} : Set ℕ)) {γ A rhoBar lam μ R : ℝ}
    (hγ : 1 < γ) (hA : 0 < A) (hrhoBar : 0 < rhoBar) (hlam : 1 < lam) (hμ : 0 ≤ μ) (hR : 0 < R)
    {ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hρ₀ : ContDiff ℝ ∞ ρ₀) (hu₀ : ContDiff ℝ ∞ u₀)
    (hsupp : ∀ x, R < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0)
    (hρ₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n),
      ρ₀ x * yzTestPhi n ((Real.sqrt (A * γ * rhoBar ^ (γ - 1)))⁻¹ • x))
    (hu₀_pos : 0 < ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
      u₀ x i * fderiv ℝ (fun z ↦ yzTestPhi n ((Real.sqrt (A * γ * rhoBar ^ (γ - 1)))⁻¹ • z)) x
        (EuclideanSpace.single i 1)) :
    ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀,
      (0 : WithTop ℝ) < eulerLifespan n γ A rhoBar μ lam ε ρ₀ u₀ ∧
      eulerLifespan n γ A rhoBar μ lam ε ρ₀ u₀ ≠ ⊤ ∧
      (∀ T > 0, ∀ ρ u, IsDampedEulerSolution γ A rhoBar μ lam ε T ρ₀ u₀ ρ u →
        if n = 3 then T ≤ Real.exp (C * ε ^ (-1 : ℝ))
        else T ≤ C * ε ^ (-(2 / (3 - (n : ℝ))))) ∧
      eulerLifespan n γ A rhoBar μ lam ε ρ₀ u₀ ≤
        if n = 3 then (Real.exp (C * ε ^ (-1 : ℝ)) : WithTop ℝ)
        else ((C * ε ^ (-(2 / (3 - (n : ℝ)))) : ℝ) : WithTop ℝ) := by
  set c₀ : ℝ := Real.sqrt (A * γ * rhoBar ^ (γ - 1))
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hc₀ : 0 < c₀ := Real.sqrt_pos.mpr (by positivity)
  let ρ₀' : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ rhoBar⁻¹ * ρ₀ (c₀ • y)
  let u₀' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y ↦ c₀⁻¹ • u₀ (c₀ • y)
  have hρ₀' : ContDiff ℝ ∞ ρ₀' :=
    contDiff_const.mul (hρ₀.comp ((contDiff_const (c := c₀)).smul contDiff_id))
  have hu₀' : ContDiff ℝ ∞ u₀' :=
    (contDiff_const (c := c₀⁻¹)).smul (hu₀.comp ((contDiff_const (c := c₀)).smul contDiff_id))
  have hsupp' : ∀ y, R / c₀ < ‖y‖ → ρ₀' y = 0 ∧ u₀' y = 0 := fun y hy ↦ by
    have hcy : R < ‖c₀ • y‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc₀.le]; exact (div_lt_iff₀' hc₀).mp hy
    obtain ⟨h1, h2⟩ := hsupp (c₀ • y) hcy
    exact ⟨by simp [ρ₀', h1], by simp [u₀', h2]⟩
  have hρ₀'_pos : 0 < ∫ y : EuclideanSpace ℝ (Fin n), ρ₀' y * yzTestPhi n y := by
    have heq : (∫ y : EuclideanSpace ℝ (Fin n), ρ₀' y * yzTestPhi n y) =
        rhoBar⁻¹ * (c₀ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹ *
          ∫ x : EuclideanSpace ℝ (Fin n), ρ₀ x * yzTestPhi n (c₀⁻¹ • x) := by
      have h1 : (fun y : EuclideanSpace ℝ (Fin n) ↦ ρ₀' y * yzTestPhi n y) =
          fun y ↦ rhoBar⁻¹ * (ρ₀ (c₀ • y) * yzTestPhi n (c₀⁻¹ • (c₀ • y))) := funext fun y ↦ by
        simp [ρ₀', inv_smul_smul₀ hc₀.ne', mul_assoc]
      rw [h1, integral_const_mul,
        Measure.integral_comp_smul_of_nonneg (μ := volume)
          (f := fun x ↦ ρ₀ x * yzTestPhi n (c₀⁻¹ • x)) (R := c₀) (hR := hc₀.le),
        smul_eq_mul, mul_assoc]
    rw [heq]; exact mul_pos (by positivity) hρ₀_pos
  have hu₀'_pos : 0 < ∫ y : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
      u₀' y i * fderiv ℝ (yzTestPhi n) y (EuclideanSpace.single i 1) := by
    have hfd_phi : ∀ (y : EuclideanSpace ℝ (Fin n)) (i : Fin n),
        fderiv ℝ (fun z ↦ yzTestPhi n (c₀⁻¹ • z)) (c₀ • y) (EuclideanSpace.single i 1) =
          c₀⁻¹ * fderiv ℝ (yzTestPhi n) y (EuclideanSpace.single i 1) := fun y i ↦ by
      have h1 := fderiv_const_mul_comp_smul (c := (1 : ℝ)) (b := c₀⁻¹) (y := c₀ • y)
        (v := EuclideanSpace.single i 1) (f := yzTestPhi n)
        (by rw [inv_smul_smul₀ hc₀.ne']
            exact ((contDiff_yzTestPhi n).of_le le_top).differentiable one_ne_zero y)
      simpa [inv_smul_smul₀ hc₀.ne'] using h1
    have heq : (∫ y : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
          u₀' y i * fderiv ℝ (yzTestPhi n) y (EuclideanSpace.single i 1)) =
        (c₀ ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)))⁻¹ *
          ∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
            u₀ x i * fderiv ℝ (fun z ↦ yzTestPhi n (c₀⁻¹ • z)) x (EuclideanSpace.single i 1) := by
      have h1 : (fun y : EuclideanSpace ℝ (Fin n) ↦ ∑ i : Fin n,
            u₀' y i * fderiv ℝ (yzTestPhi n) y (EuclideanSpace.single i 1)) =
          fun y ↦ ∑ i : Fin n, u₀ (c₀ • y) i *
            fderiv ℝ (fun z ↦ yzTestPhi n (c₀⁻¹ • z)) (c₀ • y) (EuclideanSpace.single i 1) :=
        funext fun y ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [hfd_phi y i]; simp [u₀', PiLp.smul_apply, smul_eq_mul]; ring
      rw [h1, Measure.integral_comp_smul_of_nonneg (μ := volume)
        (f := fun x ↦ ∑ i : Fin n,
          u₀ x i * fderiv ℝ (fun z ↦ yzTestPhi n (c₀⁻¹ • z)) x (EuclideanSpace.single i 1))
        (R := c₀) (hR := hc₀.le), smul_eq_mul]
    rw [heq]; exact mul_pos (by positivity) hu₀_pos
  obtain ⟨ε₀, hε₀, C, hC, h⟩ :=
    thm1 hn hγ hlam hμ (div_pos hR hc₀) hρ₀' hu₀' hsupp' hρ₀'_pos hu₀'_pos
  refine ⟨ε₀, hε₀, C, hC, fun ε hε ↦ ?_⟩
  obtain ⟨hpos, hne, hT, hle⟩ := h ε hε
  rw [eulerLifespan_rescale hγ hA hrhoBar]
  exact ⟨hpos, hne, fun T hTp ρ u hsol ↦
    hT T hTp _ _ ((isDampedEulerSolution_rescale_iff hγ hA hrhoBar).mp hsol), hle⟩

end ScalingInvariance

/-! ### 5. Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Non-degenerate intended-domain witness for `thm1`: for every $n \in \{1, 2, 3\}$, there exist
smooth compactly supported initial perturbations $\rho_0, u_0 \in C_c^\infty(\mathbb{R}^n)$
supported in $\{\|x\| \le 1\}$ satisfying all hypotheses of `thm1` at $\gamma = 5 / 3$,
$\lambda = 2$, $\mu = 1$, $R = 1$, with strictly positive finite lifespan obeying the sharp
scattering-damping upper bound. -/
theorem thm1_witness {n : ℕ} (hn : n ∈ ({1, 2, 3} : Set ℕ)) :
    ∃ (ρ₀ : EuclideanSpace ℝ (Fin n) → ℝ)
      (u₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      ContDiff ℝ ∞ ρ₀ ∧ ContDiff ℝ ∞ u₀ ∧
      (∀ x, (1 : ℝ) < ‖x‖ → ρ₀ x = 0 ∧ u₀ x = 0) ∧
      0 < (∫ x : EuclideanSpace ℝ (Fin n), ρ₀ x * yzTestPhi n x) ∧
      0 < (∫ x : EuclideanSpace ℝ (Fin n), ∑ i : Fin n,
        u₀ x i * fderiv ℝ (yzTestPhi n) x (EuclideanSpace.single i 1)) ∧
      ∃ ε₀ > 0, ∃ C > 0, ∀ ε ∈ Ioc 0 ε₀,
        (0 : WithTop ℝ) < eulerLifespan n (5 / 3) (1 / (5 / 3)) 1 1 2 ε ρ₀ u₀ ∧
        eulerLifespan n (5 / 3) (1 / (5 / 3)) 1 1 2 ε ρ₀ u₀ ≠ ⊤ ∧
        (∀ T > 0, ∀ ρ u,
          IsDampedEulerSolution (5 / 3) (1 / (5 / 3)) 1 1 2 ε T ρ₀ u₀ ρ u →
            if n = 3 then T ≤ Real.exp (C * ε ^ (-1 : ℝ))
            else T ≤ C * ε ^ (-(2 / (3 - (n : ℝ))))) ∧
        eulerLifespan n (5 / 3) (1 / (5 / 3)) 1 1 2 ε ρ₀ u₀ ≤
          if n = 3 then (Real.exp (C * ε ^ (-1 : ℝ)) : WithTop ℝ)
          else ((C * ε ^ (-(2 / (3 - (n : ℝ)))) : ℝ) : WithTop ℝ) := by
  obtain ⟨hn_pos, _, _, _⟩ := mem_dim123_props hn
  obtain ⟨ρ₀, u₀, hρ₀, hu₀, hsupp, hρ₀_pos, hu₀_pos⟩ := exists_datapositivity_bump hn_pos one_pos
  exact ⟨ρ₀, u₀, hρ₀, hu₀, hsupp, hρ₀_pos, hu₀_pos,
    thm1 hn (by norm_num) (by norm_num) zero_le_one one_pos hρ₀ hu₀ hsupp hρ₀_pos hu₀_pos⟩

end Witness

end Papers.arxiv_2211_11377

end
