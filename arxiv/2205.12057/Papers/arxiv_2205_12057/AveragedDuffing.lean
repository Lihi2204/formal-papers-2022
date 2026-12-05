module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Polekhin, "Asymptotically Stable
   Non-Falling Solutions of the Kapitza-Whitney Pendulum", arXiv:2205.12057 (v1),
   https://arxiv.org/abs/2205.12057. Original paper copyright (c) 2022 Ivan Polekhin, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12057.EquationsOfMotion
public import PaperLib.Analysis.ODE.PeriodicStability.DuffingStability
public import PaperLib.Analysis.ODE.PeriodicStability.Sobolev

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Repaired Damped Duffing Bridge, Repaired Proposition 3, and Explicit Witness (`arXiv:2205.12057`)

Formalization of the damped Duffing stability bridge (Section 3.1, Theorem 2) and its application
to the averaged Kapitza--Whitney pendulum equation `\eqref{eq3}` (Section 3.1, Proposition 3),
together with an explicit unconditional real-analytic witness for `a = 3 / 2`, `μ = 1`,
`F(t) = (1 / 200) * cos t`.

## Main declarations

* `Papers.arxiv_2205_12057.repaired_theorem_two_duffing`: repaired Torres damped Duffing
  periodic-orbit existence and orbital asymptotic stability bridge.
* `Papers.arxiv_2205_12057.duffingKapitzaRestoring`: Duffing restoring force
  `g(t, φ) = -Φ(φ) - F(t) cos φ` for the averaged Kapitza--Whitney equation `\eqref{eq3}`.
* `Papers.arxiv_2205_12057.repaired_proposition_three_averaged_duffing`: repaired Proposition 3
  yielding a `2π`-periodic strictly non-falling orbit in `(phiMaxTwo a, phiMinTwo a)` with
  strict Schur--Cohn monodromy and local asymptotic stability.
* `Papers.arxiv_2205_12057.proposition_three_explicit_analytic_witness`: unconditional explicit
  real-analytic witness (`a = 3 / 2`, `μ = 1`, `F(t) = (1 / 200) cos t`) on `[π - 1/10, π + 1/10]`
  satisfying every literal Proposition 3 hypothesis and admitting an asymptotically stable
  `2π`-periodic strictly non-falling solution without any extra non-degeneracy assumption.

## Source correspondence

- `main.tex`: Section 3.1, Theorem 2 (lines 236--261) and
  Proposition 3 (lines 282--300).

## Formalization Notes

- Section 3.1 (Theorem 2, lines 256--260): uses the repaired boundary signs `0 < g(t, α)` and
  `g(t, β) < 0` (`β < α`) together with the variational non-degeneracy disjunction; see
  `README.md#formalization-notes`.
- Section 3.1 (Proposition 3, lines 282--300): replaces the invalid `cos φ + (a^2/2) cos(2φ) ≤ 0`
  and `|F(t)| ≤ 2/π` proof bound with an explicit `L^k` upper slope envelope in
  `ODE.MemDampedTorresSet k μ` and variational non-degeneracy; see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2205_12057

open Filter MeasureTheory Set Topology
open scoped ContDiff ENNReal Matrix.Norms.Operator

section TheoremTwoDuffing

/-- **Repaired Theorem 2 (Torres's damped Duffing theorem, Section 3.1)**: for `c > 0`, `β < α`,
open `U ⊇ [β, α]`, `2π`-periodic `C¹` restoring force `g(t, x)` satisfying the repaired boundary
signs `0 < g(t, α)` and `g(t, β) < 0`, a one-sided `L^k` slope upper bound
`∂_x g(t, x) ≤ f(t)` with `f ∈ ODE.MemDampedTorresSet k c`, and variational non-degeneracy on
`2π`-periodic `C²` solutions in `(β, α)`, there exists a `2π`-periodic `C²` solution `u` inside
`(β, α)` with strict Schur--Cohn monodromy and local asymptotic stability of `(u, u')` on
`Set.Ici t₀` for every `t₀ : ℝ`. -/
theorem repaired_theorem_two_duffing {k : ℝ≥0∞} {c α β : ℝ} (hc : 0 < c) (hβα : β < α)
    {U : Set ℝ} (hU : IsOpen U) (hIccU : Icc β α ⊆ U) {g : ℝ → ℝ → ℝ}
    (hg_c1 : ContDiffOn ℝ 1 (Function.uncurry g) (univ ×ˢ U))
    (hg_per : ∀ t x, g (t + 2 * Real.pi) x = g t x)
    (hg_alpha : ∀ t, 0 < g t α) (hg_beta : ∀ t, g t β < 0)
    {f : ℝ → ℝ} (hf_mem : ODE.MemDampedTorresSet k c f)
    (hg_le : ∀ᵐ t ∂Measure.restrict volume (Ioo 0 (2 * Real.pi)),
      ∀ x ∈ Icc β α, deriv (fun y ↦ g t y) x ≤ f t)
    (hnondeg : ∀ u : ℝ → ℝ, ContDiff ℝ 2 u → Function.Periodic u (2 * Real.pi) →
      (∀ t, u t ∈ Ioo β α) → (∀ t, deriv (deriv u) t + c * deriv u t + g t (u t) = 0) →
      let q : ℝ → ℝ := fun t ↦ deriv (fun y ↦ g t y) (u t)
      let M := TauCeti.monodromyOp (ODE.dampedHillCompanion q c) (2 * Real.pi) 0
      (1 - M).det ≠ 0 ∨ ((∀ t, 0 ≤ q t) ∧ ODE.IsPosPeriodicAE (2 * Real.pi) q)) :
    ∃ u : ℝ → ℝ, ContDiff ℝ 2 u ∧ Function.Periodic u (2 * Real.pi) ∧ (∀ t, u t ∈ Ioo β α) ∧
      (∀ t, deriv (deriv u) t + c * deriv u t + g t (u t) = 0) ∧
      (let M := TauCeti.monodromyOp (ODE.dampedHillCompanion
        (fun t ↦ deriv (fun y ↦ g t y) (u t)) c) (2 * Real.pi) 0
      |M.det| < 1 ∧ |M.trace| < 1 + M.det) ∧
      ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn
        (fun t (z : ℝ × ℝ) ↦ (z.2, -c * z.2 - g t z.1)) (fun t ↦ (u t, deriv u t)) t₀ :=
  ODE.exists_asymptoticallyStable_periodic_sol_of_duffingTorres hc hβα hU hIccU hg_c1 hg_per
    hg_alpha hg_beta hf_mem hg_le hnondeg

end TheoremTwoDuffing

section RepairedPropositionThree

/-- Duffing restoring force `g(t, φ) = -Φ(φ) - F(t) * cos φ` rewriting the averaged
Kapitza--Whitney equation `\eqref{eq3}` into `φ'' + μ φ' + g(t, φ) = 0`. -/
noncomputable def duffingKapitzaRestoring (a : ℝ) (F : ℝ → ℝ) (t φ : ℝ) : ℝ :=
  -kapitzaEffectiveForce a φ - F t * Real.cos φ

/-- Definitional formula for `duffingKapitzaRestoring`. -/
theorem duffingKapitzaRestoring_def (a : ℝ) (F : ℝ → ℝ) :
    duffingKapitzaRestoring a F = fun t φ ↦ -kapitzaEffectiveForce a φ - F t * Real.cos φ := by
  rfl

/-- Pointwise evaluation formula for `duffingKapitzaRestoring`. -/
@[simp, grind =]
theorem duffingKapitzaRestoring_apply (a : ℝ) (F : ℝ → ℝ) (t φ : ℝ) :
    duffingKapitzaRestoring a F t φ = -kapitzaEffectiveForce a φ - F t * Real.cos φ := by
  rfl

/-- Trigonometric expansion
`duffingKapitzaRestoring a F t φ = sin φ + (a ^ 2 / 4) sin (2 φ) - F t * cos φ`. -/
theorem duffingKapitzaRestoring_eq_sin (a : ℝ) (F : ℝ → ℝ) (t φ : ℝ) :
    duffingKapitzaRestoring a F t φ =
      Real.sin φ + (a ^ 2 / 4) * Real.sin (2 * φ) - F t * Real.cos φ := by
  rw [duffingKapitzaRestoring_apply, kapitzaEffectiveForce_apply]
  ring

/-- The Duffing vector field `(z.2, -μ * z.2 - duffingKapitzaRestoring a F t z.1)` coincides
with `averagedField a μ F`. -/
theorem duffingField_duffingKapitzaRestoring_eq_averagedField (a μ : ℝ) (F : ℝ → ℝ) :
    (fun t (z : ℝ × ℝ) ↦ (z.2, -μ * z.2 - duffingKapitzaRestoring a F t z.1)) =
      averagedField a μ F := by
  ext t z <;> simp only [averagedField_apply, duffingKapitzaRestoring_eq_sin]
  ring

/-- Spatial derivative `HasDerivAt` of `duffingKapitzaRestoring a F t`. -/
theorem hasDerivAt_duffingKapitzaRestoring (a : ℝ) (F : ℝ → ℝ) (t φ : ℝ) :
    HasDerivAt (fun y ↦ duffingKapitzaRestoring a F t y)
      (Real.cos φ + (a ^ 2 / 2) * Real.cos (2 * φ) + F t * Real.sin φ) φ := by
  have h1 := (hasDerivAt_kapitzaEffectiveForce a φ).neg
  have h2 := (Real.hasDerivAt_cos φ).const_mul (F t)
  rw [duffingKapitzaRestoring_def]
  exact (h1.sub h2).congr_deriv (by ring)

/-- Exact spatial derivative of `duffingKapitzaRestoring a F t`. -/
theorem deriv_duffingKapitzaRestoring (a : ℝ) (F : ℝ → ℝ) (t φ : ℝ) :
    deriv (fun y ↦ duffingKapitzaRestoring a F t y) φ =
      Real.cos φ + (a ^ 2 / 2) * Real.cos (2 * φ) + F t * Real.sin φ :=
  (hasDerivAt_duffingKapitzaRestoring a F t φ).deriv

private lemma contDiffOn_duffingKapitzaRestoring {a : ℝ} {F : ℝ → ℝ} (hF_c1 : ContDiff ℝ 1 F) :
    ContDiffOn ℝ 1 (Function.uncurry (duffingKapitzaRestoring a F)) (univ ×ˢ univ) := by
  have heq : Function.uncurry (duffingKapitzaRestoring a F) =
      fun p : ℝ × ℝ ↦ Real.sin p.2 + (a ^ 2 / 4) * Real.sin (2 * p.2) - F p.1 * Real.cos p.2 := by
    ext p
    exact duffingKapitzaRestoring_eq_sin a F p.1 p.2
  rw [heq]
  have hsin : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ Real.sin p.2) :=
    (Real.contDiff_sin.of_le le_top).comp contDiff_snd
  have hsin2 : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (a ^ 2 / 4) * Real.sin (2 * p.2)) :=
    contDiff_const.mul ((Real.contDiff_sin.of_le le_top).comp (contDiff_const.mul contDiff_snd))
  have hFcos : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ F p.1 * Real.cos p.2) :=
    (hF_c1.comp contDiff_fst).mul ((Real.contDiff_cos.of_le le_top).comp contDiff_snd)
  exact ((hsin.add hsin2).sub hFcos).contDiffOn

/-- **Repaired Proposition 3 (Section 3.1)**: for `2 < a ^ 2`, `0 < μ`, and a `2π`-periodic `C¹`
horizontal forcing `F` satisfying Proposition 3's boundary inequalities at `phiMaxTwo a` and
`phiMinTwo a`, a one-sided `L^k` upper slope bound `∂_φ g(t, φ) ≤ f(t)` with
`f ∈ ODE.MemDampedTorresSet k μ` on `[phiMaxTwo a, phiMinTwo a]`, and variational non-degeneracy,
the averaged Kapitza--Whitney system `\eqref{eq3}` has a `2π`-periodic strictly non-falling
solution `z(t) = (φ(t), φ'(t))` with `φ(t) ∈ (phiMaxTwo a, phiMinTwo a)`, strict Schur--Cohn
monodromy, and local asymptotic stability on `Set.Ici t₀` for every `t₀ : ℝ`. -/
theorem repaired_proposition_three_averaged_duffing {k : ℝ≥0∞} {a μ : ℝ} (ha : 2 < a ^ 2)
    (hμ : 0 < μ) {F : ℝ → ℝ} (hF_c1 : ContDiff ℝ 1 F) (hF_per : Function.Periodic F (2 * Real.pi))
    (hF_max : ∀ t, -F t * Real.cos (phiMaxTwo a) < kapitzaEffectiveForce a (phiMaxTwo a))
    (hF_min : ∀ t, kapitzaEffectiveForce a (phiMinTwo a) < -F t * Real.cos (phiMinTwo a))
    {f : ℝ → ℝ} (hf_mem : ODE.MemDampedTorresSet k μ f)
    (hf_le : ∀ᵐ t ∂Measure.restrict volume (Ioo 0 (2 * Real.pi)),
      ∀ φ ∈ Icc (phiMaxTwo a) (phiMinTwo a),
        Real.cos φ + (a ^ 2 / 2) * Real.cos (2 * φ) + F t * Real.sin φ ≤ f t)
    (hnondeg : ∀ φ : ℝ → ℝ, ContDiff ℝ 2 φ → Function.Periodic φ (2 * Real.pi) →
      (∀ t, φ t ∈ Ioo (phiMaxTwo a) (phiMinTwo a)) →
      (∀ t, deriv (deriv φ) t + μ * deriv φ t +
        Real.sin (φ t) + (a ^ 2 / 4) * Real.sin (2 * φ t) - F t * Real.cos (φ t) = 0) →
      let q : ℝ → ℝ := fun t ↦
        Real.cos (φ t) + (a ^ 2 / 2) * Real.cos (2 * φ t) + F t * Real.sin (φ t)
      let M := TauCeti.monodromyOp (ODE.dampedHillCompanion q μ) (2 * Real.pi) 0
      (1 - M).det ≠ 0 ∨ ((∀ t, 0 ≤ q t) ∧ ODE.IsPosPeriodicAE (2 * Real.pi) q)) :
    ∃ z : ℝ → ℝ × ℝ,
      ODE.IsNonautPeriodicODESol (2 * Real.pi) (averagedField a μ F) z ∧
      IsStrictNonFalling (fun t ↦ (z t).1) ∧
      IsNonFalling (fun t ↦ (z t).1) ∧
      (∀ t, (z t).1 ∈ Ioo (phiMaxTwo a) (phiMinTwo a)) ∧
      (let M := TauCeti.monodromyOp (ODE.dampedHillCompanion
        (fun t ↦ Real.cos (z t).1 + (a ^ 2 / 2) * Real.cos (2 * (z t).1) +
          F t * Real.sin (z t).1) μ) (2 * Real.pi) 0
      |M.det| < 1 ∧ |M.trace| < 1 + M.det) ∧
      ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn (averagedField a μ F) z t₀ := by
  have hmax_mem := phiMaxTwo_mem_Ioo ha
  have hmin_mem := phiMinTwo_mem_Ioo ha
  have hβα : phiMaxTwo a < phiMinTwo a := lt_trans hmax_mem.2 hmin_mem.1
  have hg_per : ∀ t x,
      duffingKapitzaRestoring a F (t + 2 * Real.pi) x = duffingKapitzaRestoring a F t x :=
    fun t x ↦ by simp only [duffingKapitzaRestoring_apply, hF_per t]
  have hg_alpha : ∀ t, 0 < duffingKapitzaRestoring a F t (phiMinTwo a) := fun t ↦ by
    rw [duffingKapitzaRestoring_apply]; linarith [hF_min t]
  have hg_beta : ∀ t, duffingKapitzaRestoring a F t (phiMaxTwo a) < 0 := fun t ↦ by
    rw [duffingKapitzaRestoring_apply]; linarith [hF_max t]
  have hg_le : ∀ᵐ t ∂Measure.restrict volume (Ioo 0 (2 * Real.pi)),
      ∀ x ∈ Icc (phiMaxTwo a) (phiMinTwo a),
        deriv (fun y ↦ duffingKapitzaRestoring a F t y) x ≤ f t := by
    filter_upwards [hf_le] with t ht x hx
    rw [deriv_duffingKapitzaRestoring]
    exact ht x hx
  have hg_nondeg : ∀ u : ℝ → ℝ, ContDiff ℝ 2 u → Function.Periodic u (2 * Real.pi) →
      (∀ t, u t ∈ Ioo (phiMaxTwo a) (phiMinTwo a)) →
      (∀ t, deriv (deriv u) t + μ * deriv u t + duffingKapitzaRestoring a F t (u t) = 0) →
      let q : ℝ → ℝ := fun t ↦ deriv (fun y ↦ duffingKapitzaRestoring a F t y) (u t)
      let M := TauCeti.monodromyOp (ODE.dampedHillCompanion q μ) (2 * Real.pi) 0
      (1 - M).det ≠ 0 ∨ ((∀ t, 0 ≤ q t) ∧ ODE.IsPosPeriodicAE (2 * Real.pi) q) := by
    intro u hu_c2 hu_per hu_mem hu_ode
    have hu_ode' : ∀ t, deriv (deriv u) t + μ * deriv u t +
        Real.sin (u t) + (a ^ 2 / 4) * Real.sin (2 * u t) - F t * Real.cos (u t) = 0 := by
      intro t
      have ht := hu_ode t
      rw [duffingKapitzaRestoring_eq_sin] at ht
      linarith
    dsimp only
    simp only [deriv_duffingKapitzaRestoring]
    exact hnondeg u hu_c2 hu_per hu_mem hu_ode'
  obtain ⟨u, hu_c2, hu_per, hu_mem, hu_ode, hSC, hstab⟩ :=
    repaired_theorem_two_duffing hμ hβα isOpen_univ (subset_univ _)
      (contDiffOn_duffingKapitzaRestoring hF_c1) hg_per hg_alpha hg_beta hf_mem hg_le hg_nondeg
  let z : ℝ → ℝ × ℝ := fun t ↦ (u t, deriv u t)
  have hz_sol : ODE.IsNonautPeriodicODESol (2 * Real.pi) (averagedField a μ F) z := by
    rw [ODE.isNonautPeriodicODESol_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · dsimp only [z]
      rw [hu_per t, hu_per.deriv t]
    · have hd1 : HasDerivAt u (deriv u t) t :=
        (hu_c2.differentiable (by norm_num) t).hasDerivAt
      have hdu_c1 : ContDiff ℝ 1 (deriv u) :=
        (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) u from hu_c2)).2.2
      have hd2 : HasDerivAt (deriv u) (-μ * deriv u t - duffingKapitzaRestoring a F t (u t)) t :=
        (hdu_c1.differentiable one_ne_zero t).hasDerivAt.congr_deriv
          (by linarith [hu_ode t])
      have hfield : (deriv u t, -μ * deriv u t - duffingKapitzaRestoring a F t (u t)) =
          averagedField a μ F t (z t) := by
        have heq := duffingField_duffingKapitzaRestoring_eq_averagedField a μ F
        simpa only [z] using congrFun (congrFun heq t) (z t)
      exact hfield ▸ hd1.prodMk hd2
  have hz_snf : IsStrictNonFalling (fun t ↦ (z t).1) := fun t ↦
    ⟨lt_trans hmax_mem.1 (hu_mem t).1, lt_trans (hu_mem t).2 hmin_mem.2⟩
  have hq_eq : (fun t ↦ deriv (fun y ↦ duffingKapitzaRestoring a F t y) (u t)) =
      fun t ↦ Real.cos (z t).1 + (a ^ 2 / 2) * Real.cos (2 * (z t).1) +
        F t * Real.sin (z t).1 :=
    funext fun t ↦ deriv_duffingKapitzaRestoring a F t (u t)
  rw [hq_eq] at hSC
  refine ⟨z, hz_sol, hz_snf, hz_snf.isNonFalling, hu_mem, hSC, fun t₀ ↦ ?_⟩
  simpa only [duffingField_duffingKapitzaRestoring_eq_averagedField] using hstab t₀

end RepairedPropositionThree

section ExplicitWitness

private lemma explicit_witness_lambda_bounds :
    -(44 / 45 : ℝ) < kapitzaLambdaTwo (3 / 2) ∧ kapitzaLambdaTwo (3 / 2) < -(26 / 27 : ℝ) := by
  have hrad_eq : 1 + 2 * ((3 / 2 : ℝ) ^ 4) = 89 / 8 := by norm_num
  have hden_eq : 2 * ((3 / 2 : ℝ) ^ 2) = 9 / 2 := by norm_num
  have hsqrt_gt : (10 / 3 : ℝ) < Real.sqrt (89 / 8) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 / 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt (89 / 8) < 17 / 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [kapitzaLambdaTwo_def, hrad_eq, hden_eq]
  constructor <;> linarith

private lemma explicit_witness_phiMaxTwo_bound :
    1 / 200 < kapitzaEffectiveForce (3 / 2) (phiMaxTwo (3 / 2)) := by
  have ha : (2 : ℝ) < (3 / 2 : ℝ) ^ 2 := by norm_num
  have hmax_mem := phiMaxTwo_mem_Ioo ha
  have hlam_mem := kapitzaLambdaTwo_mem_Ioo ha
  obtain ⟨hlam_gt, hlam_lt⟩ := explicit_witness_lambda_bounds
  have hcos : Real.cos (phiMaxTwo (3 / 2)) = kapitzaLambdaTwo (3 / 2) := by
    rw [phiMaxTwo_def, Real.cos_arccos hlam_mem.1.le (by linarith [hlam_mem.2])]
  have hsin_pos : 0 < Real.sin (phiMaxTwo (3 / 2)) :=
    Real.sin_pos_of_mem_Ioo ⟨by linarith [hmax_mem.1, Real.pi_pos], hmax_mem.2⟩
  have hlam_sq : kapitzaLambdaTwo (3 / 2) ^ 2 < 24 / 25 := by
    have h1 : |kapitzaLambdaTwo (3 / 2)| < 44 / 45 := abs_lt.mpr ⟨hlam_gt, by linarith⟩
    have h2 : kapitzaLambdaTwo (3 / 2) ^ 2 < (44 / 45 : ℝ) ^ 2 := by
      rw [← sq_abs (kapitzaLambdaTwo (3 / 2))]
      exact pow_lt_pow_left₀ h1 (abs_nonneg _) (by norm_num)
    linarith
  have hsin_gt : (1 / 5 : ℝ) < Real.sin (phiMaxTwo (3 / 2)) := by
    have hsq_gt : (1 / 5 : ℝ) ^ 2 < Real.sin (phiMaxTwo (3 / 2)) ^ 2 := by
      have hid := Real.sin_sq_add_cos_sq (phiMaxTwo (3 / 2))
      rw [hcos] at hid
      linarith
    by_contra hle
    push Not at hle
    have hsq_le : Real.sin (phiMaxTwo (3 / 2)) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
      pow_le_pow_left₀ hsin_pos.le hle 2
    linarith
  have hfac_gt : (1 / 12 : ℝ) < -1 - ((3 / 2 : ℝ) ^ 2 / 2) * Real.cos (phiMaxTwo (3 / 2)) := by
    rw [hcos]; linarith
  have hforce : kapitzaEffectiveForce (3 / 2) (phiMaxTwo (3 / 2)) =
      Real.sin (phiMaxTwo (3 / 2)) *
        (-1 - ((3 / 2 : ℝ) ^ 2 / 2) * Real.cos (phiMaxTwo (3 / 2))) := by
    rw [kapitzaEffectiveForce_apply, Real.sin_two_mul]
    ring
  rw [hforce]
  nlinarith

private lemma explicit_witness_subinterval_subset :
    Icc (Real.pi - 1 / 10) (Real.pi + 1 / 10) ⊆ Ioo (phiMaxTwo (3 / 2)) (phiMinTwo (3 / 2)) := by
  have ha : (2 : ℝ) < (3 / 2 : ℝ) ^ 2 := by norm_num
  have hmax_mem := phiMaxTwo_mem_Ioo ha
  have hlam_mem := kapitzaLambdaTwo_mem_Ioo ha
  obtain ⟨hlam_gt, _⟩ := explicit_witness_lambda_bounds
  have hcos_max : Real.cos (phiMaxTwo (3 / 2)) = kapitzaLambdaTwo (3 / 2) := by
    rw [phiMaxTwo_def, Real.cos_arccos hlam_mem.1.le (by linarith [hlam_mem.2])]
  have hcos_left : Real.cos (Real.pi - 1 / 10) ≤ -(199 / 200 : ℝ) := by
    rw [Real.cos_pi_sub]
    have hlb := Real.one_sub_sq_div_two_le_cos (x := (1 / 10 : ℝ))
    linarith
  have hcos_lt : Real.cos (Real.pi - 1 / 10) < Real.cos (phiMaxTwo (3 / 2)) := by
    rw [hcos_max]; linarith
  have hlt_left : phiMaxTwo (3 / 2) < Real.pi - 1 / 10 := by
    by_contra hle
    push Not at hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [heq] at hcos_lt; exact lt_irrefl _ hcos_lt
    · have hle_pi : Real.pi - 1 / 10 ≤ Real.pi := by norm_num
      have hge0 : 0 ≤ Real.pi - 1 / 10 := by linarith [Real.pi_gt_three]
      have hge0' : 0 ≤ phiMaxTwo (3 / 2) := by linarith [hmax_mem.1, Real.pi_pos]
      have := Real.strictAntiOn_cos ⟨hge0, hle_pi⟩ ⟨hge0', hmax_mem.2.le⟩ hlt
      linarith
  have hlt_right : Real.pi + 1 / 10 < phiMinTwo (3 / 2) := by
    rw [phiMinTwo_eq_two_pi_sub_phiMaxTwo]
    linarith
  intro φ hφ
  exact ⟨lt_of_lt_of_le hlt_left hφ.1, lt_of_le_of_lt hφ.2 hlt_right⟩

private lemma explicit_witness_boundary_signs (t : ℝ) :
    0 < duffingKapitzaRestoring (3 / 2) (fun s ↦ (1 / 200 : ℝ) * Real.cos s) t
        (Real.pi + 1 / 10) ∧
      duffingKapitzaRestoring (3 / 2) (fun s ↦ (1 / 200 : ℝ) * Real.cos s) t
        (Real.pi - 1 / 10) < 0 := by
  have hsin1_lt : Real.sin (1 / 10 : ℝ) < 1 / 10 := Real.sin_lt (by norm_num)
  have hsin2_gt : (149 / 750 : ℝ) < Real.sin (2 / 10 : ℝ) := by
    have h := Real.sin_gt_sub_cube (x := (2 / 10 : ℝ)) (by norm_num)
    linarith
  have hphi_neg : kapitzaEffectiveForce (3 / 2) (Real.pi + 1 / 10) < -(47 / 4000 : ℝ) := by
    rw [kapitzaEffectiveForce_apply, add_comm Real.pi (1 / 10), Real.sin_add_pi]
    have hsin2 : Real.sin (2 * (1 / 10 + Real.pi)) = Real.sin (2 / 10) := by
      rw [show 2 * (1 / 10 + Real.pi) = (2 / 10 : ℝ) + 2 * Real.pi by ring,
        Real.sin_add_two_pi]
    rw [hsin2]
    linarith
  have hF_bd : ∀ φ : ℝ, |((1 / 200 : ℝ) * Real.cos t) * Real.cos φ| ≤ 1 / 200 := fun φ ↦ by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 200)]
    have h1 : |Real.cos t| * |Real.cos φ| ≤ 1 * 1 :=
      mul_le_mul (Real.abs_cos_le_one t) (Real.abs_cos_le_one φ) (abs_nonneg _) zero_le_one
    linarith
  constructor
  · rw [duffingKapitzaRestoring_apply]
    linarith [(abs_le.mp (hF_bd (Real.pi + 1 / 10))).2]
  · rw [duffingKapitzaRestoring_apply]
    have hsym : Real.pi - 1 / 10 = 2 * Real.pi - (Real.pi + 1 / 10) := by ring
    have hphi_pos : (47 / 4000 : ℝ) < kapitzaEffectiveForce (3 / 2) (Real.pi - 1 / 10) := by
      rw [hsym, kapitzaEffectiveForce_two_pi_sub]
      linarith
    linarith [(abs_le.mp (hF_bd (Real.pi - 1 / 10))).1]

private lemma explicit_witness_deriv_bounds (t : ℝ) {φ : ℝ}
    (hφ : φ ∈ Icc (Real.pi - 1 / 10) (Real.pi + 1 / 10)) :
    0 < deriv (fun y ↦ duffingKapitzaRestoring (3 / 2)
        (fun s ↦ (1 / 200 : ℝ) * Real.cos s) t y) φ ∧
      deriv (fun y ↦ duffingKapitzaRestoring (3 / 2)
        (fun s ↦ (1 / 200 : ℝ) * Real.cos s) t y) φ ≤ 1 / 4 := by
  let δ : ℝ := φ - Real.pi
  have hδ_abs : |δ| ≤ 1 / 10 := abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  have hδ_sq : δ ^ 2 ≤ (1 / 10 : ℝ) ^ 2 := by
    rw [← sq_abs δ]
    exact (pow_le_pow_left₀ (abs_nonneg _) hδ_abs 2).trans_eq (by norm_num)
  have hφ_eq : φ = Real.pi + δ := by dsimp only [δ]; ring
  have hcos1 : Real.cos φ = -Real.cos δ := by
    rw [hφ_eq, add_comm Real.pi δ, Real.cos_add_pi]
  have hcos2 : Real.cos (2 * φ) = Real.cos (2 * δ) := by
    rw [hφ_eq, show 2 * (Real.pi + δ) = 2 * δ + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hcosδ_ge : (199 / 200 : ℝ) ≤ Real.cos δ := by
    have h := Real.one_sub_sq_div_two_le_cos (x := δ)
    linarith
  have hcos2δ_ge : (49 / 50 : ℝ) ≤ Real.cos (2 * δ) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := 2 * δ)
    linarith
  have hF_bd : |((1 / 200 : ℝ) * Real.cos t) * Real.sin φ| ≤ 1 / 200 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 200)]
    have h1 : |Real.cos t| * |Real.sin φ| ≤ 1 * 1 :=
      mul_le_mul (Real.abs_cos_le_one t) (Real.abs_sin_le_one φ) (abs_nonneg _) zero_le_one
    linarith
  rw [deriv_duffingKapitzaRestoring, hcos1, hcos2]
  have hcosδ_le : Real.cos δ ≤ 1 := Real.cos_le_one δ
  have hcos2δ_le : Real.cos (2 * δ) ≤ 1 := Real.cos_le_one (2 * δ)
  constructor <;> linarith [(abs_le.mp hF_bd).1, (abs_le.mp hF_bd).2]

/-- **Explicit unconditional analytic witness (Section 3.1, Proposition 3)**: for `a = 3 / 2`,
`μ = 1`, and `F(t) = (1 / 200) cos t`, `F` is real analytic on `univ`, `2π`-periodic, satisfies
`|F(t)| ≤ 2 / π` and Proposition 3's literal boundary inequalities at `phiMaxTwo (3 / 2)` and
`phiMinTwo (3 / 2)`, while on `[π - 1 / 10, π + 1 / 10] ⊂ (phiMaxTwo (3 / 2), phiMinTwo (3 / 2))`
the restoring force `duffingKapitzaRestoring (3 / 2) F` has boundary signs
`g(t, π + 1 / 10) > 0`, `g(t, π - 1 / 10) < 0` and strictly positive slope bounded below
`ODE.dampedTorresBound ⊤ 1 = 1 / 2`. Applying `repaired_theorem_two_duffing` unconditionally
yields an asymptotically stable `2π`-periodic strictly non-falling orbit in
`(π - 1 / 10, π + 1 / 10)`. -/
theorem proposition_three_explicit_analytic_witness :
    let a : ℝ := 3 / 2
    let μ : ℝ := 1
    let F : ℝ → ℝ := fun t ↦ (1 / 200 : ℝ) * Real.cos t
    AnalyticOnNhd ℝ F univ ∧
    Function.Periodic F (2 * Real.pi) ∧
    (∀ t, |F t| ≤ 2 / Real.pi) ∧
    (∀ t, -F t * Real.cos (phiMaxTwo a) < kapitzaEffectiveForce a (phiMaxTwo a)) ∧
    (∀ t, kapitzaEffectiveForce a (phiMinTwo a) < -F t * Real.cos (phiMinTwo a)) ∧
    (∀ t, 0 < duffingKapitzaRestoring a F t (Real.pi + 1 / 10) ∧
      duffingKapitzaRestoring a F t (Real.pi - 1 / 10) < 0) ∧
    (∀ t, ∀ φ ∈ Icc (Real.pi - 1 / 10) (Real.pi + 1 / 10),
      0 < deriv (fun y ↦ duffingKapitzaRestoring a F t y) φ ∧
      deriv (fun y ↦ duffingKapitzaRestoring a F t y) φ < ODE.dampedTorresBound ⊤ μ) ∧
    ∃ z : ℝ → ℝ × ℝ,
      ODE.IsNonautPeriodicODESol (2 * Real.pi) (averagedField a μ F) z ∧
      IsStrictNonFalling (fun t ↦ (z t).1) ∧
      IsNonFalling (fun t ↦ (z t).1) ∧
      (∀ t, (z t).1 ∈ Ioo (Real.pi - 1 / 10) (Real.pi + 1 / 10)) ∧
      (∀ t, (z t).1 ∈ Ioo (phiMaxTwo a) (phiMinTwo a)) ∧
      (let M := TauCeti.monodromyOp (ODE.dampedHillCompanion
        (fun t ↦ Real.cos (z t).1 + (a ^ 2 / 2) * Real.cos (2 * (z t).1) +
          F t * Real.sin (z t).1) μ) (2 * Real.pi) 0
      |M.det| < 1 ∧ |M.trace| < 1 + M.det) ∧
      ∀ t₀ : ℝ, ODE.IsNonautAsymptoticallyStableOn (averagedField a μ F) z t₀ := by
  intro a μ F
  have hF_an : AnalyticOnNhd ℝ F univ :=
    analyticOnNhd_const.mul Real.analyticOnNhd_cos
  have hF_c1 : ContDiff ℝ 1 F := (hF_an.contDiff).of_le le_top
  have hF_per : Function.Periodic F (2 * Real.pi) := fun t ↦ by
    dsimp only [F]; rw [Real.cos_add_two_pi]
  have hF_abs : ∀ t, |F t| ≤ 1 / 200 := fun t ↦ by
    dsimp only [F]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 200)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one t)
  have hF_pi : ∀ t, |F t| ≤ 2 / Real.pi := fun t ↦ by
    have h2pi : (1 / 2 : ℝ) < 2 / Real.pi := by
      rw [lt_div_iff₀ Real.pi_pos]
      linarith [Real.pi_lt_four]
    linarith [hF_abs t]
  have hPhi_max := explicit_witness_phiMaxTwo_bound
  have hF_max : ∀ t, -F t * Real.cos (phiMaxTwo a) < kapitzaEffectiveForce a (phiMaxTwo a) :=
    fun t ↦ by
      have h1 : |-F t * Real.cos (phiMaxTwo a)| ≤ 1 / 200 := by
        rw [abs_mul, abs_neg]
        exact (mul_le_mul (hF_abs t) (Real.abs_cos_le_one _) (abs_nonneg _)
          (by norm_num)).trans (by norm_num)
      linarith [(abs_le.mp h1).2, hPhi_max]
  have hF_min : ∀ t, kapitzaEffectiveForce a (phiMinTwo a) < -F t * Real.cos (phiMinTwo a) :=
    fun t ↦ by
      have h1 : |-F t * Real.cos (phiMinTwo a)| ≤ 1 / 200 := by
        rw [abs_mul, abs_neg]
        exact (mul_le_mul (hF_abs t) (Real.abs_cos_le_one _) (abs_nonneg _)
          (by norm_num)).trans (by norm_num)
      have hPhi_min : kapitzaEffectiveForce a (phiMinTwo a) =
          -kapitzaEffectiveForce a (phiMaxTwo a) :=
        kapitzaEffectiveForce_phiMinTwo_eq_neg a
      linarith [(abs_le.mp h1).1, hPhi_max, hPhi_min]
  have hbd_signs := explicit_witness_boundary_signs
  have hderiv_bd := explicit_witness_deriv_bounds
  have hderiv_torres : ∀ t, ∀ φ ∈ Icc (Real.pi - 1 / 10) (Real.pi + 1 / 10),
      0 < deriv (fun y ↦ duffingKapitzaRestoring a F t y) φ ∧
      deriv (fun y ↦ duffingKapitzaRestoring a F t y) φ < ODE.dampedTorresBound ⊤ μ := by
    intro t φ hφ
    have hdb := hderiv_bd t hφ
    refine ⟨hdb.1, ?_⟩
    rw [ODE.dampedTorresBound_top]
    dsimp only [μ]
    linarith [hdb.2]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set μ_m : Measure ℝ := Measure.restrict volume (Ioo 0 (2 * Real.pi))
  have hμ_ne : μ_m ≠ 0 := by
    intro h0
    have h1 : μ_m univ = 0 := by simp [h0]
    rw [Measure.restrict_apply_univ, Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h1
    linarith
  let f : ℝ → ℝ := fun _ ↦ 1 / 4
  have hf_mem : ODE.MemDampedTorresSet ⊤ μ f := by
    refine ⟨le_top, ODE.IsPosPeriodicAE.of_pos_on_Ioo h2pi (fun _ _ ↦ by norm_num),
      memLp_const (1 / 4 : ℝ), ?_⟩
    rw [eLpNorm_exponent_top aestronglyMeasurable_const, eLpNormEssSup_const (1 / 4 : ℝ) hμ_ne]
    simp [ODE.dampedTorresBound_top, μ]
    norm_num
  have hg_per : ∀ t x,
      duffingKapitzaRestoring a F (t + 2 * Real.pi) x = duffingKapitzaRestoring a F t x :=
    fun t x ↦ by simp only [duffingKapitzaRestoring_apply, hF_per t]
  have hg_le : ∀ᵐ t ∂Measure.restrict volume (Ioo 0 (2 * Real.pi)),
      ∀ x ∈ Icc (Real.pi - 1 / 10) (Real.pi + 1 / 10),
        deriv (fun y ↦ duffingKapitzaRestoring a F t y) x ≤ f t :=
    Eventually.of_forall fun t x hx ↦ (hderiv_bd t hx).2
  have hg_nondeg : ∀ u : ℝ → ℝ, ContDiff ℝ 2 u → Function.Periodic u (2 * Real.pi) →
      (∀ t, u t ∈ Ioo (Real.pi - 1 / 10) (Real.pi + 1 / 10)) →
      (∀ t, deriv (deriv u) t + μ * deriv u t + duffingKapitzaRestoring a F t (u t) = 0) →
      let q : ℝ → ℝ := fun t ↦ deriv (fun y ↦ duffingKapitzaRestoring a F t y) (u t)
      let M := TauCeti.monodromyOp (ODE.dampedHillCompanion q μ) (2 * Real.pi) 0
      (1 - M).det ≠ 0 ∨ ((∀ t, 0 ≤ q t) ∧ ODE.IsPosPeriodicAE (2 * Real.pi) q) := by
    intro u _ _ hu_mem _
    refine Or.inr ⟨fun t ↦ (hderiv_bd t (Ioo_subset_Icc_self (hu_mem t))).1.le, ?_⟩
    exact ODE.IsPosPeriodicAE.of_pos_on_Ioo h2pi fun t _ ↦
      (hderiv_bd t (Ioo_subset_Icc_self (hu_mem t))).1
  obtain ⟨u, hu_c2, hu_per, hu_mem, hu_ode, hSC, hstab⟩ :=
    repaired_theorem_two_duffing (by norm_num : (0 : ℝ) < μ)
      (by linarith : Real.pi - 1 / 10 < Real.pi + 1 / 10)
      isOpen_univ (subset_univ _) (contDiffOn_duffingKapitzaRestoring hF_c1) hg_per
      (fun t ↦ (hbd_signs t).1) (fun t ↦ (hbd_signs t).2) hf_mem hg_le hg_nondeg
  let z : ℝ → ℝ × ℝ := fun t ↦ (u t, deriv u t)
  have hz_sol : ODE.IsNonautPeriodicODESol (2 * Real.pi) (averagedField a μ F) z := by
    rw [ODE.isNonautPeriodicODESol_iff]
    refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
    · dsimp only [z]
      rw [hu_per t, hu_per.deriv t]
    · have hd1 : HasDerivAt u (deriv u t) t :=
        (hu_c2.differentiable (by norm_num) t).hasDerivAt
      have hdu_c1 : ContDiff ℝ 1 (deriv u) :=
        (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) u from hu_c2)).2.2
      have hd2 : HasDerivAt (deriv u) (-μ * deriv u t - duffingKapitzaRestoring a F t (u t)) t :=
        (hdu_c1.differentiable one_ne_zero t).hasDerivAt.congr_deriv
          (by linarith [hu_ode t])
      have hfield : (deriv u t, -μ * deriv u t - duffingKapitzaRestoring a F t (u t)) =
          averagedField a μ F t (z t) := by
        have heq := duffingField_duffingKapitzaRestoring_eq_averagedField a μ F
        simpa only [z] using congrFun (congrFun heq t) (z t)
      exact hfield ▸ hd1.prodMk hd2
  have ha2 : (2 : ℝ) < a ^ 2 := by dsimp only [a]; norm_num
  have hsub := explicit_witness_subinterval_subset
  have hz_crit : ∀ t, (z t).1 ∈ Ioo (phiMaxTwo a) (phiMinTwo a) := fun t ↦
    hsub (Ioo_subset_Icc_self (hu_mem t))
  have hz_snf : IsStrictNonFalling (fun t ↦ (z t).1) := fun t ↦ by
    have hmax := phiMaxTwo_mem_Ioo ha2
    have hmin := phiMinTwo_mem_Ioo ha2
    exact ⟨lt_trans hmax.1 (hz_crit t).1, lt_trans (hz_crit t).2 hmin.2⟩
  have hq_eq : (fun t ↦ deriv (fun y ↦ duffingKapitzaRestoring a F t y) (u t)) =
      fun t ↦ Real.cos (z t).1 + (a ^ 2 / 2) * Real.cos (2 * (z t).1) +
        F t * Real.sin (z t).1 :=
    funext fun t ↦ deriv_duffingKapitzaRestoring a F t (u t)
  rw [hq_eq] at hSC
  refine ⟨hF_an, hF_per, hF_pi, hF_max, hF_min, hbd_signs, hderiv_torres, z, hz_sol, hz_snf,
    hz_snf.isNonFalling, hu_mem, hz_crit, hSC, fun t₀ ↦ ?_⟩
  simpa only [duffingField_duffingKapitzaRestoring_eq_averagedField] using hstab t₀

end ExplicitWitness

end Papers.arxiv_2205_12057
