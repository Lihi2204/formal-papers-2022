module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luana L. Silva Ribeiro, Alagacone Sri
   Ranga, Yen Chi Lun, "Complementary Romanovski-Routh polynomials and their zeros",
   arXiv:2212.02260, https://arxiv.org/abs/2212.02260. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Sturm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2212_02260.Defs
public import Papers.arxiv_2212_02260.ZerosAndSturm

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.FieldTheory.Separable

/-!
# Sturm Comparison, Convexity Theorem, and Dimitrov–Nikolov Inequality

This module formalizes the foundational comparison, zero-spacing convexity, and polynomial root
inequality results used in Section 2 of Ribeiro, Sri Ranga, and Lun (`arXiv:2212.02260`):

1. **Sturm Comparison Theorem (counterexample and repaired version)**:
   - `sturmCounterexampleF`, `sturmCounterexampleY`, and `sturmComparison_counterexample`: explicit
     counterexample on `(-1, 7)` showing that global non-identity `f ≢ F` on `(r, s)` with
     `f ≡ F` on `[x₁, x₂]` does not force a zero or sign variation of `Y` in `(x₁, x₂)`.
   - `sturmComparison_repaired` and `sturmComparison_repaired_of_not_eqOn`: adding the local
     non-identity condition `∃ x₀ ∈ Set.Ioo x₁ x₂, f x₀ < F x₀` (equivalently
     `¬ Set.EqOn f F (Set.Ioo x₁ x₂)` given `f ≤ F`) forces both an interior zero of `Y` in
     `(x₁, x₂)` and a sign variation `Y u < 0 < Y v` in `(x₁, x₂)`.
2. **Convexity Theorem**:
   - Local three-zero spacing lemmas (`convexity_triple_antitone`, `convexity_triple_strictAnti`,
     `convexity_triple_monotone`, `convexity_triple_strictMono`) and full `n`-zero versions
     (`convexityTheorem_antitone`, `convexityTheorem_strictAnti`, `convexityTheorem_monotone`,
     `convexityTheorem_strictMono`) for monotone/antitone potentials on `(r, s)`.
3. **Dimitrov–Nikolov Inequality**:
   - `dimitrovNikolov_ineq`: for any real-splitting polynomial `f` of degree `n ≥ 4` and any zero
     `ζ` of `f`, `3 (n - 2) f''(ζ)^2 - 4 (n - 1) f'(ζ) f'''(ζ) ≥ 0`.
   - `dimitrovNikolov_strict_ineq` and `crrPoly_dimitrovNikolov_strict_ineq`: strict inequality
     when `f` has simple roots (`f.roots.Nodup`), and specialization to `crrPoly`.

## Main declarations

* `sturmCounterexampleF`, `sturmCounterexampleY`, `sturmComparison_counterexample`.
* `sturmComparison_repaired`, `sturmComparison_repaired_of_not_eqOn`.
* `convexity_triple_antitone`, `convexity_triple_strictAnti`, `convexity_triple_monotone`,
  `convexity_triple_strictMono`.
* `convexityTheorem_antitone`, `convexityTheorem_strictAnti`, `convexityTheorem_monotone`,
  `convexityTheorem_strictMono`.
* `dimitrovNikolov_ineq`, `dimitrovNikolov_strict_ineq`, `crrPoly_dimitrovNikolov_strict_ineq`.

## Source correspondence

* `OnZerosOfRomanovski_correcao_DEPOIS.tex` (`arXiv:2212.02260v3`):
  - Section 2, Theorem 2.1: `sturmComparison_counterexample`,
    `sturmComparison_repaired`, `sturmComparison_repaired_of_not_eqOn`.
  - Section 2, Theorem 2.2: `convexityTheorem_antitone`,
    `convexityTheorem_strictAnti`, `convexityTheorem_monotone`, `convexityTheorem_strictMono`.
  - Section 2, Lemma 2.1: `dimitrovNikolov_ineq`,
    `dimitrovNikolov_strict_ineq`, `crrPoly_dimitrovNikolov_strict_ineq`.

## Formalization Notes

* In `arXiv:2212.02260v3` (Section 2, Theorem 2.1), the global
  non-identity condition $f \not\equiv F$ on $(r, s)$ is insufficient when $f \equiv F$ on
  $[x_1, x_2]$; see `sturmComparison_counterexample` for a counterexample on $(-1, 7)$ with
  `x₁ = 0`, `x₂ = π`, and `sturmComparison_repaired` for the repaired statement requiring
  $f \not\equiv F$ on $(x_1, x_2)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2212_02260

open Filter Finset Polynomial Set
open scoped Topology

/-! ### 1. Sturm Comparison Theorem: Counterexample and Repaired Version -/

section SturmComparison

/-- Potential `F` on `(-1, 7)` equal to `1` on `(-1, 2π]` and strictly greater than `1` on
`(2π, 7)`, serving as a counterexample to the global non-identity form of Sturm comparison. -/
def sturmCounterexampleF (x : ℝ) : ℝ :=
  if x ≤ 2 * Real.pi then 1
  else 1 + (6 * (x - 2 * Real.pi) ^ 2 * Real.cos (x - 2 * Real.pi) +
    6 * (x - 2 * Real.pi) * Real.sin (x - 2 * Real.pi)) /
    (10 * Real.sin (x - 2 * Real.pi) * (1 - (x - 2 * Real.pi) ^ 3 / 10))

/-- Solution `Y` of `Y'' + F Y = 0` on `(-1, 7)` equal to `sin x` on `(-1, 2π]` and
`sin x * (1 - (x - 2π)^3 / 10)` on `(2π, 7)`. -/
def sturmCounterexampleY (x : ℝ) : ℝ :=
  if x ≤ 2 * Real.pi then Real.sin x
  else Real.sin x * (1 - (x - 2 * Real.pi) ^ 3 / 10)

private def rightBranchY (x : ℝ) : ℝ :=
  Real.sin (x - 2 * Real.pi) * (1 - (x - 2 * Real.pi) ^ 3 / 10)

private def rightBranchYDeriv (x : ℝ) : ℝ :=
  Real.cos (x - 2 * Real.pi) * (1 - (x - 2 * Real.pi) ^ 3 / 10) -
    3 / 10 * (x - 2 * Real.pi) ^ 2 * Real.sin (x - 2 * Real.pi)

private lemma sturmCounterexampleY_eq_rightBranchY {x : ℝ} (hx : 2 * Real.pi ≤ x) :
    sturmCounterexampleY x = rightBranchY x := by
  rw [sturmCounterexampleY]
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp [rightBranchY]
  · rw [ite_eq_right (not_le.mpr hlt), rightBranchY, Real.sin_sub_two_pi]

private lemma rightBranch_pos_bounds {x : ℝ} (hx : x ∈ Set.Ioo (2 * Real.pi) 7) :
    0 < x - 2 * Real.pi ∧ x - 2 * Real.pi < Real.pi / 2 ∧
      0 < Real.sin (x - 2 * Real.pi) ∧ 0 < Real.cos (x - 2 * Real.pi) ∧
      0 < 1 - (x - 2 * Real.pi) ^ 3 / 10 := by
  have hpi1 : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi2 : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  set t : ℝ := x - 2 * Real.pi
  have ht0 : 0 < t := sub_pos.mpr hx.1
  have ht1 : t < 1 := by linarith [hx.2]
  have ht_pi : t < Real.pi / 2 := by linarith
  have hsin : 0 < Real.sin t :=
    Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos])
  have hcos : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ht_pi⟩
  have hcube : t ^ 3 < 1 := pow_lt_one₀ ht0.le ht1 (by norm_num)
  have hden : 0 < 1 - t ^ 3 / 10 := by linarith
  exact ⟨ht0, ht_pi, hsin, hcos, hden⟩

private lemma hasDerivAt_rightBranchY (x : ℝ) :
    HasDerivAt rightBranchY (rightBranchYDeriv x) x := by
  have hsub : HasDerivAt (fun z : ℝ ↦ z - 2 * Real.pi) 1 x :=
    (hasDerivAt_id x).sub_const (2 * Real.pi)
  have hsin : HasDerivAt (fun z : ℝ ↦ Real.sin (z - 2 * Real.pi))
      (Real.cos (x - 2 * Real.pi)) x := by
    have hs : HasDerivAt (Real.sin ∘ fun z : ℝ ↦ z - 2 * Real.pi)
        (Real.cos (x - 2 * Real.pi) * 1) x :=
      HasDerivAt.comp x (Real.hasDerivAt_sin (x - 2 * Real.pi)) hsub
    simpa only [Function.comp_def, mul_one] using hs
  have hpow : HasDerivAt (fun z : ℝ ↦ 1 - (z - 2 * Real.pi) ^ 3 / 10)
      (-(3 * (x - 2 * Real.pi) ^ 2 / 10)) x := by
    refine ((hasDerivAt_const x (1 : ℝ)).fun_sub
      ((hsub.fun_pow 3).div_const (10 : ℝ))).congr_deriv ?_
    ring
  refine (hsin.fun_mul hpow).congr_deriv ?_
  rw [rightBranchYDeriv]; ring

private lemma hasDerivAt_rightBranchYDeriv (x : ℝ) :
    HasDerivAt rightBranchYDeriv
      (-Real.sin (x - 2 * Real.pi) * (1 - (x - 2 * Real.pi) ^ 3 / 10) -
        (6 / 10 * (x - 2 * Real.pi) ^ 2 * Real.cos (x - 2 * Real.pi) +
          6 / 10 * (x - 2 * Real.pi) * Real.sin (x - 2 * Real.pi))) x := by
  have hsub : HasDerivAt (fun z : ℝ ↦ z - 2 * Real.pi) 1 x :=
    (hasDerivAt_id x).sub_const (2 * Real.pi)
  have hsin : HasDerivAt (fun z : ℝ ↦ Real.sin (z - 2 * Real.pi))
      (Real.cos (x - 2 * Real.pi)) x := by
    have hs : HasDerivAt (Real.sin ∘ fun z : ℝ ↦ z - 2 * Real.pi)
        (Real.cos (x - 2 * Real.pi) * 1) x :=
      HasDerivAt.comp x (Real.hasDerivAt_sin (x - 2 * Real.pi)) hsub
    simpa only [Function.comp_def, mul_one] using hs
  have hcos : HasDerivAt (fun z : ℝ ↦ Real.cos (z - 2 * Real.pi))
      (-Real.sin (x - 2 * Real.pi)) x := by
    have hc : HasDerivAt (Real.cos ∘ fun z : ℝ ↦ z - 2 * Real.pi)
        (-Real.sin (x - 2 * Real.pi) * 1) x :=
      HasDerivAt.comp x (Real.hasDerivAt_cos (x - 2 * Real.pi)) hsub
    simpa only [Function.comp_def, mul_one] using hc
  have hfac : HasDerivAt (fun z : ℝ ↦ 1 - (z - 2 * Real.pi) ^ 3 / 10)
      (-(3 * (x - 2 * Real.pi) ^ 2 / 10)) x := by
    refine ((hasDerivAt_const x (1 : ℝ)).fun_sub
      ((hsub.fun_pow 3).div_const (10 : ℝ))).congr_deriv ?_
    ring
  have hsq : HasDerivAt (fun z : ℝ ↦ 3 / 10 * (z - 2 * Real.pi) ^ 2)
      (3 / 10 * (2 * (x - 2 * Real.pi))) x := by
    refine ((hsub.fun_pow 2).const_mul (3 / 10 : ℝ)).congr_deriv ?_
    ring
  refine ((hcos.fun_mul hfac).fun_sub (hsq.fun_mul hsin)).congr_deriv ?_
  ring

private lemma continuousAt_sturmCounterexampleF {x : ℝ} (hx : x ∈ Set.Ioo (-1) 7) :
    ContinuousAt sturmCounterexampleF x := by
  rcases lt_trichotomy x (2 * Real.pi) with hlt | rfl | hgt
  · have hev : sturmCounterexampleF =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun z hz ↦
        ite_eq_left (le_of_lt hz)
    exact continuousAt_const.congr_of_eventuallyEq hev
  · have hleft : ContinuousWithinAt sturmCounterexampleF (Set.Iic (2 * Real.pi))
        (2 * Real.pi) := by
      have hev : sturmCounterexampleF =ᶠ[𝓝[Set.Iic (2 * Real.pi)] (2 * Real.pi)]
          fun _ ↦ (1 : ℝ) :=
        Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun z hz ↦ ite_eq_left hz
      exact continuousWithinAt_const.congr_of_eventuallyEq hev (ite_eq_left le_rfl)
    have hright : ContinuousWithinAt sturmCounterexampleF (Set.Ici (2 * Real.pi))
        (2 * Real.pi) := by
      rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
      have hval : sturmCounterexampleF (2 * Real.pi) = 1 := ite_eq_left le_rfl
      rw [hval]
      have hsub_tend : Tendsto (fun z : ℝ ↦ z - 2 * Real.pi) (𝓝[>] (2 * Real.pi)) (𝓝[≠] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (((continuous_id.sub continuous_const).tendsto (2 * Real.pi)).mono_left
            nhdsWithin_le_nhds |>.trans_eq (by simp)) ?_
        filter_upwards [self_mem_nhdsWithin] with z hz
        exact sub_ne_zero.mpr (ne_of_gt hz)
      have hsinc : Tendsto (fun t : ℝ ↦ Real.sin t / t) (𝓝[≠] 0) (𝓝 1) := by
        have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
        simp only [zero_add, Real.sin_zero, sub_zero, Real.cos_zero, smul_eq_mul,
          inv_mul_eq_div] at hd
        exact hd
      have hsinc_inv : Tendsto (fun t : ℝ ↦ (Real.sin t / t)⁻¹) (𝓝[≠] 0) (𝓝 1) := by
        simpa only [inv_one] using hsinc.inv₀ one_ne_zero
      let g : ℝ → ℝ := fun t ↦
        1 + (6 * t * Real.cos t / (10 * (1 - t ^ 3 / 10))) * (Real.sin t / t)⁻¹ +
          6 * t / (10 * (1 - t ^ 3 / 10))
      have hg_tend : Tendsto g (𝓝[≠] 0) (𝓝 1) := by
        have hden0 : (10 * (1 - (0 : ℝ) ^ 3 / 10) : ℝ) ≠ 0 := by norm_num
        have hp1 : Tendsto (fun t : ℝ ↦ 6 * t * Real.cos t / (10 * (1 - t ^ 3 / 10)))
            (𝓝[≠] 0) (𝓝 0) := by
          have hc : ContinuousAt
              (fun t : ℝ ↦ 6 * t * Real.cos t / (10 * (1 - t ^ 3 / 10))) 0 :=
            ContinuousAt.div (by fun_prop) (by fun_prop) hden0
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hp2 : Tendsto (fun t : ℝ ↦ 6 * t / (10 * (1 - t ^ 3 / 10))) (𝓝[≠] 0) (𝓝 0) := by
          have hc : ContinuousAt (fun t : ℝ ↦ 6 * t / (10 * (1 - t ^ 3 / 10))) 0 :=
            ContinuousAt.div (by fun_prop) (by fun_prop) hden0
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hsum := ((tendsto_const_nhds (x := (1 : ℝ))).add (hp1.mul hsinc_inv)).add hp2
        simpa [g] using hsum
      have hev : sturmCounterexampleF =ᶠ[𝓝[>] (2 * Real.pi)]
          fun z ↦ g (z - 2 * Real.pi) := by
        have hmem : Set.Ioo (2 * Real.pi) 7 ∈ 𝓝[>] (2 * Real.pi) :=
          inter_mem_nhdsWithin (Set.Ioi (2 * Real.pi)) (Iio_mem_nhds hx.2)
        filter_upwards [hmem] with z hz
        obtain ⟨ht0, _, hsin, _, hden⟩ := rightBranch_pos_bounds hz
        rw [sturmCounterexampleF, ite_eq_right (not_le.mpr hz.1)]
        dsimp only [g]
        field_simp [ht0.ne', hsin.ne', hden.ne']
        ring
      exact (hg_tend.comp hsub_tend).congr' hev.symm
    have hunion : ContinuousWithinAt sturmCounterexampleF
        (Set.Iic (2 * Real.pi) ∪ Set.Ici (2 * Real.pi)) (2 * Real.pi) :=
      hleft.union hright
    rwa [Set.Iic_union_Ici, continuousWithinAt_univ] at hunion
  · have hmem : Set.Ioo (2 * Real.pi) 7 ∈ 𝓝 x := Ioo_mem_nhds hgt hx.2
    obtain ⟨_, _, hsin, _, hden⟩ := rightBranch_pos_bounds ⟨hgt, hx.2⟩
    have hden_ne : 10 * Real.sin (x - 2 * Real.pi) * (1 - (x - 2 * Real.pi) ^ 3 / 10) ≠ 0 := by
      positivity
    have hc : ContinuousAt (fun z : ℝ ↦
        1 + (6 * (z - 2 * Real.pi) ^ 2 * Real.cos (z - 2 * Real.pi) +
          6 * (z - 2 * Real.pi) * Real.sin (z - 2 * Real.pi)) /
          (10 * Real.sin (z - 2 * Real.pi) * (1 - (z - 2 * Real.pi) ^ 3 / 10))) x :=
      continuousAt_const.add (ContinuousAt.div (by fun_prop) (by fun_prop) hden_ne)
    have hev : sturmCounterexampleF =ᶠ[𝓝 x] _ :=
      Filter.eventuallyEq_of_mem hmem fun z hz ↦
        ite_eq_right (not_le.mpr hz.1)
    exact hc.congr_of_eventuallyEq hev

private lemma hasDerivAt_sturmCounterexampleY (x : ℝ) :
    HasDerivAt sturmCounterexampleY
      (if x ≤ 2 * Real.pi then Real.cos x else rightBranchYDeriv x) x := by
  rcases lt_trichotomy x (2 * Real.pi) with hlt | rfl | hgt
  · have hev : sturmCounterexampleY =ᶠ[𝓝 x] Real.sin :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun z hz ↦ ite_eq_left (le_of_lt hz)
    rw [ite_eq_left (le_of_lt hlt)]
    exact (Real.hasDerivAt_sin x).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt sturmCounterexampleY 1 (Set.Iic (2 * Real.pi))
        (2 * Real.pi) := by
      have hev : sturmCounterexampleY =ᶠ[𝓝[Set.Iic (2 * Real.pi)] (2 * Real.pi)] Real.sin :=
        Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun z hz ↦ ite_eq_left hz
      have hd : HasDerivWithinAt Real.sin 1 (Set.Iic (2 * Real.pi)) (2 * Real.pi) := by
        simpa only [Real.cos_two_pi] using
          (Real.hasDerivAt_sin (2 * Real.pi)).hasDerivWithinAt
      exact hd.congr_of_eventuallyEq hev (by simp [sturmCounterexampleY])
    have hright : HasDerivWithinAt sturmCounterexampleY 1 (Set.Ici (2 * Real.pi))
        (2 * Real.pi) := by
      have hev : sturmCounterexampleY =ᶠ[𝓝[Set.Ici (2 * Real.pi)] (2 * Real.pi)] rightBranchY :=
        Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun z hz ↦
          sturmCounterexampleY_eq_rightBranchY hz
      have hd : HasDerivWithinAt rightBranchY 1 (Set.Ici (2 * Real.pi)) (2 * Real.pi) := by
        simpa only [rightBranchYDeriv, sub_self, Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_div, sub_zero, mul_one, mul_zero, Real.sin_zero]
          using (hasDerivAt_rightBranchY (2 * Real.pi)).hasDerivWithinAt
      exact hd.congr_of_eventuallyEq hev (by simp [sturmCounterexampleY, rightBranchY])
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    simpa only [ite_eq_left le_rfl, Real.cos_two_pi] using hunion
  · have hev : sturmCounterexampleY =ᶠ[𝓝 x] rightBranchY :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds hgt) fun z hz ↦
        sturmCounterexampleY_eq_rightBranchY (le_of_lt hz)
    rw [ite_eq_right (not_le.mpr hgt)]
    exact (hasDerivAt_rightBranchY x).congr_of_eventuallyEq hev

private lemma deriv_sturmCounterexampleY_eq (x : ℝ) :
    deriv sturmCounterexampleY x =
      if x ≤ 2 * Real.pi then Real.cos x else rightBranchYDeriv x :=
  (hasDerivAt_sturmCounterexampleY x).deriv

private lemma hasDerivAt_deriv_sturmCounterexampleY {x : ℝ} (hx : x ∈ Set.Ioo (-1) 7) :
    HasDerivAt (deriv sturmCounterexampleY)
      (-(sturmCounterexampleF x * sturmCounterexampleY x)) x := by
  rcases lt_trichotomy x (2 * Real.pi) with hlt | rfl | hgt
  · have hev : deriv sturmCounterexampleY =ᶠ[𝓝 x] Real.cos :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun z hz ↦ by
        rw [deriv_sturmCounterexampleY_eq, ite_eq_left (le_of_lt hz)]
    have hval : -(sturmCounterexampleF x * sturmCounterexampleY x) = -Real.sin x := by
      rw [sturmCounterexampleF, sturmCounterexampleY, ite_eq_left (le_of_lt hlt),
        ite_eq_left (le_of_lt hlt), one_mul]
    rw [hval]
    exact (Real.hasDerivAt_cos x).congr_of_eventuallyEq hev
  · have hleft : HasDerivWithinAt (deriv sturmCounterexampleY) 0
        (Set.Iic (2 * Real.pi)) (2 * Real.pi) := by
      have hev : deriv sturmCounterexampleY =ᶠ[𝓝[Set.Iic (2 * Real.pi)] (2 * Real.pi)]
          Real.cos :=
        Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun z hz ↦ by
          rw [deriv_sturmCounterexampleY_eq]
          exact ite_eq_left hz
      have hd : HasDerivWithinAt Real.cos 0 (Set.Iic (2 * Real.pi)) (2 * Real.pi) := by
        simpa only [Real.sin_two_pi, neg_zero] using
          (Real.hasDerivAt_cos (2 * Real.pi)).hasDerivWithinAt
      exact hd.congr_of_eventuallyEq hev (by
        rw [deriv_sturmCounterexampleY_eq, ite_eq_left le_rfl])
    have hright : HasDerivWithinAt (deriv sturmCounterexampleY) 0
        (Set.Ici (2 * Real.pi)) (2 * Real.pi) := by
      have hev : deriv sturmCounterexampleY =ᶠ[𝓝[Set.Ici (2 * Real.pi)] (2 * Real.pi)]
          rightBranchYDeriv :=
        Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun z hz ↦ by
          rw [deriv_sturmCounterexampleY_eq]
          rcases eq_or_lt_of_le hz with rfl | hlt
          · simp [rightBranchYDeriv]
          · rw [ite_eq_right (not_le.mpr hlt)]
      have hd : HasDerivWithinAt rightBranchYDeriv 0
          (Set.Ici (2 * Real.pi)) (2 * Real.pi) := by
        simpa only [sub_self, Real.sin_zero, neg_zero, zero_mul, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_div, sub_zero, Real.cos_zero, mul_one, mul_zero,
          add_zero] using (hasDerivAt_rightBranchYDeriv (2 * Real.pi)).hasDerivWithinAt
      exact hd.congr_of_eventuallyEq hev (by
        rw [deriv_sturmCounterexampleY_eq, ite_eq_left le_rfl]
        simp [rightBranchYDeriv])
    have hunion := hleft.union hright
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    simpa only [sturmCounterexampleF, sturmCounterexampleY, ite_eq_left le_rfl,
      Real.sin_two_pi, mul_zero, neg_zero] using hunion
  · have hmem : Set.Ioo (2 * Real.pi) 7 ∈ 𝓝 x := Ioo_mem_nhds hgt hx.2
    obtain ⟨_, _, hsin, _, hden⟩ := rightBranch_pos_bounds ⟨hgt, hx.2⟩
    have hev : deriv sturmCounterexampleY =ᶠ[𝓝 x] rightBranchYDeriv :=
      Filter.eventuallyEq_of_mem hmem fun z hz ↦ by
        rw [deriv_sturmCounterexampleY_eq, ite_eq_right (not_le.mpr hz.1)]
    refine (hasDerivAt_rightBranchYDeriv x).congr_of_eventuallyEq hev |>.congr_deriv ?_
    rw [sturmCounterexampleF, sturmCounterexampleY, ite_eq_right (not_le.mpr hgt),
      ite_eq_right (not_le.mpr hgt)]
    have hsin_eq : Real.sin x = Real.sin (x - 2 * Real.pi) := (Real.sin_sub_two_pi x).symm
    rw [hsin_eq]
    have hden10 : (10 : ℝ) - (x - 2 * Real.pi) ^ 3 ≠ 0 := by linarith
    generalize Real.sin (x - 2 * Real.pi) = u at hsin ⊢
    generalize Real.cos (x - 2 * Real.pi) = v
    generalize x - 2 * Real.pi = t at hden hden10 ⊢
    field_simp [hsin.ne', hden.ne', hden10]
    ring

private lemma isSturmLiouvilleSolOn_sin (S : Set ℝ) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun _ ↦ 1) Real.sin (deriv Real.sin) S := by
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro t _
  have hev : deriv Real.sin = Real.cos := funext fun z ↦ (Real.hasDerivAt_sin z).deriv
  refine ⟨zero_lt_one, ?_, ?_⟩
  · rw [hev, div_one]
    exact (Real.hasDerivAt_sin t).hasDerivWithinAt
  · rw [hev]
    simpa only [one_mul] using (Real.hasDerivAt_cos t).hasDerivWithinAt

/-- **Counterexample to the unlocalized Sturm Comparison Theorem** (`arXiv:2212.02260v3`,
Theorem 2.1): on `(r, s) = (-1, 7)` with consecutive zeros `x₁ = 0` and `x₂ = π` of
`y(x) = sin x`, `f(x) = 1` and `F = sturmCounterexampleF` satisfy `f ≤ F` and `f ≢ F` on
`(-1, 7)`, yet `Y = sturmCounterexampleY` satisfies `0 < Y x` on `(0, π)` and therefore has no
zero and no sign variation in `(0, π)`. -/
theorem sturmComparison_counterexample :
    ∃ (f F y Y : ℝ → ℝ),
      ContinuousOn f (Set.Ioo (-1) 7) ∧
      ContinuousOn F (Set.Ioo (-1) 7) ∧
      (∀ x ∈ Set.Ioo (-1) 7, f x ≤ F x) ∧
      (∃ x ∈ Set.Ioo (-1) 7, f x ≠ F x) ∧
      (∀ a b : ℝ, Set.Icc a b ⊆ Set.Ioo (-1) 7 →
        ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) f y (deriv y) (Set.Icc a b) ∧
        ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) F Y (deriv Y) (Set.Icc a b)) ∧
      (∃ x ∈ Set.Ioo (-1) 7, y x ≠ 0) ∧
      (∃ x ∈ Set.Ioo (-1) 7, Y x ≠ 0) ∧
      (-1 : ℝ) < 0 ∧ (0 : ℝ) < Real.pi ∧ Real.pi < 7 ∧
      y 0 = 0 ∧ y Real.pi = 0 ∧ (∀ x ∈ Set.Ioo 0 Real.pi, y x ≠ 0) ∧
      (∀ x ∈ Set.Ioo 0 Real.pi, 0 < Y x) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  refine ⟨fun _ ↦ 1, sturmCounterexampleF, Real.sin, sturmCounterexampleY,
    continuousOn_const, fun x hx ↦ (continuousAt_sturmCounterexampleF hx).continuousWithinAt,
    ?_, ?_, ?_, ?_, ?_, ?_, hpi_pos, ?_, Real.sin_zero, Real.sin_pi, ?_, ?_⟩
  · intro x hx
    rw [sturmCounterexampleF]
    split_ifs with hle
    · exact le_rfl
    · obtain ⟨ht0, _, hsin, hcos, hden⟩ := rightBranch_pos_bounds ⟨lt_of_not_ge hle, hx.2⟩
      have hnonneg : 0 ≤ (6 * (x - 2 * Real.pi) ^ 2 * Real.cos (x - 2 * Real.pi) +
          6 * (x - 2 * Real.pi) * Real.sin (x - 2 * Real.pi)) /
          (10 * Real.sin (x - 2 * Real.pi) * (1 - (x - 2 * Real.pi) ^ 3 / 10)) := by
        positivity
      linarith
  · refine ⟨2 * Real.pi + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have hmem : 2 * Real.pi + 1 / 2 ∈ Set.Ioo (2 * Real.pi) 7 := ⟨by linarith, by linarith⟩
    obtain ⟨ht0, _, hsin, hcos, hden⟩ := rightBranch_pos_bounds hmem
    rw [sturmCounterexampleF, ite_eq_right (by linarith)]
    have hpos : 0 < (6 * (2 * Real.pi + 1 / 2 - 2 * Real.pi) ^ 2 *
        Real.cos (2 * Real.pi + 1 / 2 - 2 * Real.pi) +
        6 * (2 * Real.pi + 1 / 2 - 2 * Real.pi) *
        Real.sin (2 * Real.pi + 1 / 2 - 2 * Real.pi)) /
        (10 * Real.sin (2 * Real.pi + 1 / 2 - 2 * Real.pi) *
        (1 - (2 * Real.pi + 1 / 2 - 2 * Real.pi) ^ 3 / 10)) := by positivity
    linarith
  · intro a b hab
    refine ⟨isSturmLiouvilleSolOn_sin (Set.Icc a b), ?_⟩
    rw [ODE.isSturmLiouvilleSolOn_iff]
    intro t ht
    have hmem : t ∈ Set.Ioo (-1) 7 := hab ht
    refine ⟨zero_lt_one, ?_, ?_⟩
    · simpa only [div_one] using
        (hasDerivAt_sturmCounterexampleY t).differentiableAt.hasDerivAt.hasDerivWithinAt
    · simpa only [neg_mul] using
        (hasDerivAt_deriv_sturmCounterexampleY hmem).hasDerivWithinAt
  · refine ⟨Real.pi / 2, ⟨by linarith, by linarith⟩, by simp⟩
  · refine ⟨Real.pi / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [sturmCounterexampleY, ite_eq_left (by linarith)]
    simp
  · norm_num
  · linarith
  · intro x hx
    exact (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  · intro x hx
    rw [sturmCounterexampleY, ite_eq_left (by linarith [hx.2])]
    exact Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2

/-- Direct open-interval `Set.Ioo (-1) 7` form of `sturmComparison_counterexample`, matching
the exact `ODE.IsSturmLiouvilleSolOn ... (Set.Ioo r s)` hypothesis type of
`sturmComparison_repaired`. -/
theorem sturmComparison_counterexample_Ioo :
    ∃ (f F y Y : ℝ → ℝ),
      ContinuousOn f (Set.Ioo (-1) 7) ∧
      ContinuousOn F (Set.Ioo (-1) 7) ∧
      (∀ x ∈ Set.Ioo (-1) 7, f x ≤ F x) ∧
      (∃ x ∈ Set.Ioo (-1) 7, f x ≠ F x) ∧
      ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) f y (deriv y) (Set.Ioo (-1) 7) ∧
      ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) F Y (deriv Y) (Set.Ioo (-1) 7) ∧
      (∃ x ∈ Set.Ioo (-1) 7, y x ≠ 0) ∧
      (∃ x ∈ Set.Ioo (-1) 7, Y x ≠ 0) ∧
      (-1 : ℝ) < 0 ∧ (0 : ℝ) < Real.pi ∧ Real.pi < 7 ∧
      y 0 = 0 ∧ y Real.pi = 0 ∧ (∀ x ∈ Set.Ioo 0 Real.pi, y x ≠ 0) ∧
      (∀ x ∈ Set.Ioo 0 Real.pi, 0 < Y x) := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_lt : Real.pi < 3.15 := Real.pi_lt_d2
  refine ⟨fun _ ↦ 1, sturmCounterexampleF, Real.sin, sturmCounterexampleY,
    continuousOn_const, fun x hx ↦ (continuousAt_sturmCounterexampleF hx).continuousWithinAt,
    ?_, ?_, isSturmLiouvilleSolOn_sin (Set.Ioo (-1) 7), ?_, ?_, ?_, ?_, hpi_pos, ?_,
    Real.sin_zero, Real.sin_pi, ?_, ?_⟩
  · intro x hx
    rw [sturmCounterexampleF]
    split_ifs with hle
    · exact le_rfl
    · obtain ⟨_, _, hsin, hcos, hden⟩ := rightBranch_pos_bounds ⟨lt_of_not_ge hle, hx.2⟩
      have hnonneg : 0 ≤ (6 * (x - 2 * Real.pi) ^ 2 * Real.cos (x - 2 * Real.pi) +
          6 * (x - 2 * Real.pi) * Real.sin (x - 2 * Real.pi)) /
          (10 * Real.sin (x - 2 * Real.pi) * (1 - (x - 2 * Real.pi) ^ 3 / 10)) := by
        positivity
      linarith
  · refine ⟨2 * Real.pi + 1 / 2, ⟨by linarith, by linarith⟩, ?_⟩
    have hmem : 2 * Real.pi + 1 / 2 ∈ Set.Ioo (2 * Real.pi) 7 := ⟨by linarith, by linarith⟩
    obtain ⟨_, _, hsin, hcos, hden⟩ := rightBranch_pos_bounds hmem
    rw [sturmCounterexampleF, ite_eq_right (by linarith)]
    have hpos : 0 < (6 * (2 * Real.pi + 1 / 2 - 2 * Real.pi) ^ 2 *
        Real.cos (2 * Real.pi + 1 / 2 - 2 * Real.pi) +
        6 * (2 * Real.pi + 1 / 2 - 2 * Real.pi) *
        Real.sin (2 * Real.pi + 1 / 2 - 2 * Real.pi)) /
        (10 * Real.sin (2 * Real.pi + 1 / 2 - 2 * Real.pi) *
        (1 - (2 * Real.pi + 1 / 2 - 2 * Real.pi) ^ 3 / 10)) := by positivity
    linarith
  · rw [ODE.isSturmLiouvilleSolOn_iff]
    intro t ht
    refine ⟨zero_lt_one, ?_, ?_⟩
    · simpa only [div_one] using
        (hasDerivAt_sturmCounterexampleY t).differentiableAt.hasDerivAt.hasDerivWithinAt
    · simpa only [neg_mul] using
        (hasDerivAt_deriv_sturmCounterexampleY ht).hasDerivWithinAt
  · refine ⟨Real.pi / 2, ⟨by linarith, by linarith⟩, by simp⟩
  · refine ⟨Real.pi / 2, ⟨by linarith, by linarith⟩, ?_⟩
    rw [sturmCounterexampleY, ite_eq_left (by linarith)]
    simp
  · norm_num
  · linarith
  · intro x hx
    exact (Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  · intro x hx
    rw [sturmCounterexampleY, ite_eq_left (by linarith [hx.2])]
    exact Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2

/-- **Repaired Sturm Comparison Theorem** (`arXiv:2212.02260`, Theorem 2.1): if `f, F` are
continuous on `(r, s)` with `f ≤ F` on `(r, s)` and `f x₀ < F x₀` at some point `x₀` in the open
interval `(x₁, x₂)` between two consecutive zeros `r < x₁ < x₂ < s` of a solution `y'' + f y = 0`,
then any nontrivial solution `Y'' + F Y = 0` on `(r, s)` both vanishes at some `t ∈ (x₁, x₂)` and
changes sign (`Y u < 0 < Y v`) in `(x₁, x₂)`. -/
theorem sturmComparison_repaired {r s x₁ x₂ : ℝ} {f F y Y : ℝ → ℝ}
    (hrx₁ : r < x₁) (hx₁₂ : x₁ < x₂) (hx₂s : x₂ < s)
    (hf : ContinuousOn f (Set.Ioo r s)) (hF : ContinuousOn F (Set.Ioo r s))
    (hle : ∀ x ∈ Set.Ioo r s, f x ≤ F x)
    (hlt : ∃ x₀ ∈ Set.Ioo x₁ x₂, f x₀ < F x₀)
    (hy : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) f y (deriv y) (Set.Ioo r s))
    (hY : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) F Y (deriv Y) (Set.Ioo r s))
    (hY_ne : ∃ x ∈ Set.Ioo r s, Y x ≠ 0)
    (hx₁ : y x₁ = 0) (hx₂ : y x₂ = 0)
    (hy_ioo : ∀ x ∈ Set.Ioo x₁ x₂, y x ≠ 0) :
    (∃ t ∈ Set.Ioo x₁ x₂, Y t = 0) ∧
      (∃ u ∈ Set.Ioo x₁ x₂, ∃ v ∈ Set.Ioo x₁ x₂, Y u < 0 ∧ 0 < Y v) := by
  have hsub₁₂ : Set.Icc x₁ x₂ ⊆ Set.Ioo r s := Set.Icc_subset_Ioo hrx₁ hx₂s
  obtain ⟨x₀, hx₀, hlt₀⟩ := hlt
  obtain ⟨t, ht, hYt⟩ := ODE.exists_mem_Ioo_eq_zero_of_lt_q hx₁₂
    continuousOn_const (hf.mono hsub₁₂) continuousOn_const (hF.mono hsub₁₂)
    (fun _ _ ↦ le_rfl) (fun x hx ↦ hle x (hsub₁₂ hx))
    (hy.mono hsub₁₂) (hY.mono hsub₁₂) hx₁ hx₂
    ⟨x₀, Set.Ioo_subset_Icc_self hx₀, hlt₀, hy_ioo x₀ hx₀⟩
  refine ⟨⟨t, ht, hYt⟩, ?_⟩
  obtain ⟨w, hw, hYw⟩ := hY_ne
  set a : ℝ := min w x₁
  set b : ℝ := max w x₂
  have hsub_ab : Set.Icc a b ⊆ Set.Ioo r s :=
    Set.Icc_subset_Ioo (lt_min hw.1 hrx₁) (max_lt hw.2 hx₂s)
  have hw_ab : w ∈ Set.Icc a b := ⟨min_le_left w x₁, le_max_left w x₂⟩
  have ht_ab : t ∈ Set.Icc a b :=
    ⟨(min_le_right w x₁).trans ht.1.le, ht.2.le.trans (le_max_right w x₂)⟩
  have hY'_ne : deriv Y t ≠ 0 := ODE.quasiDeriv_ne_zero_of_eq_zero
    continuousOn_const (hF.mono hsub_ab) (hY.mono hsub_ab) ⟨w, hw_ab, hYw⟩ ht_ab hYt
  have ht_rs : t ∈ Set.Ioo r s := hsub₁₂ (Set.Ioo_subset_Icc_self ht)
  have hYd : HasDerivAt Y (deriv Y t) t := by
    have hd := (hY.hasDerivWithinAt_left ht_rs).hasDerivAt (isOpen_Ioo.mem_nhds ht_rs)
    simpa only [div_one] using hd
  have hslope : Tendsto (fun z : ℝ ↦ Y z / (z - t)) (𝓝[≠] t) (𝓝 (deriv Y t)) := by
    have hs := hYd.tendsto_slope
    have heq : (fun z : ℝ ↦ Y z / (z - t)) = slope Y t := by
      ext z
      rw [slope_def_field, hYt, sub_zero]
    rwa [heq]
  have hlt_mem : ∀ᶠ z in 𝓝[<] t, z ∈ Set.Ioo x₁ t :=
    Filter.eventually_iff_exists_mem.mpr
      ⟨Set.Ioo x₁ t, Ioo_mem_nhdsLT ht.1, fun _ hz ↦ hz⟩
  have hgt_mem : ∀ᶠ z in 𝓝[>] t, z ∈ Set.Ioo t x₂ :=
    Filter.eventually_iff_exists_mem.mpr
      ⟨Set.Ioo t x₂, Ioo_mem_nhdsGT ht.2, fun _ hz ↦ hz⟩
  have hIoi_le : 𝓝[>] t ≤ 𝓝[≠] t := nhdsWithin_mono t (fun _ hz ↦ ne_of_gt hz)
  have hIio_le : 𝓝[<] t ≤ 𝓝[≠] t := nhdsWithin_mono t (fun _ hz ↦ ne_of_lt hz)
  rcases lt_or_gt_of_ne hY'_ne with hneg | hpos
  · have hev_gt : ∀ᶠ z in 𝓝[>] t, Y z / (z - t) < 0 :=
      (hslope.mono_left hIoi_le).eventually (gt_mem_nhds hneg)
    obtain ⟨u, hu_gt, hu_slope⟩ := (hgt_mem.and hev_gt).exists
    have hu_pos : 0 < u - t := sub_pos.mpr hu_gt.1
    have hu_neg : Y u < 0 := by
      by_contra hge
      exact absurd (div_nonneg (not_lt.mp hge) hu_pos.le) (not_le_of_gt hu_slope)
    have hev_lt : ∀ᶠ z in 𝓝[<] t, Y z / (z - t) < 0 :=
      (hslope.mono_left hIio_le).eventually (gt_mem_nhds hneg)
    obtain ⟨v, hv_lt, hv_slope⟩ := (hlt_mem.and hev_lt).exists
    have hv_neg : v - t < 0 := sub_neg.mpr hv_lt.2
    have hv_pos : 0 < Y v := by
      by_contra hle
      exact absurd (div_nonneg_of_nonpos (not_lt.mp hle) hv_neg.le) (not_le_of_gt hv_slope)
    exact ⟨u, ⟨ht.1.trans hu_gt.1, hu_gt.2⟩, v, ⟨hv_lt.1, hv_lt.2.trans ht.2⟩, hu_neg, hv_pos⟩
  · have hev_lt : ∀ᶠ z in 𝓝[<] t, 0 < Y z / (z - t) :=
      (hslope.mono_left hIio_le).eventually (lt_mem_nhds hpos)
    obtain ⟨u, hu_lt, hu_slope⟩ := (hlt_mem.and hev_lt).exists
    have hu_neg_sub : u - t < 0 := sub_neg.mpr hu_lt.2
    have hu_neg : Y u < 0 := by
      by_contra hge
      exact absurd (div_nonpos_of_nonneg_of_nonpos (not_lt.mp hge) hu_neg_sub.le)
        (not_le_of_gt hu_slope)
    have hev_gt : ∀ᶠ z in 𝓝[>] t, 0 < Y z / (z - t) :=
      (hslope.mono_left hIoi_le).eventually (lt_mem_nhds hpos)
    obtain ⟨v, hv_gt, hv_slope⟩ := (hgt_mem.and hev_gt).exists
    have hv_pos_sub : 0 < v - t := sub_pos.mpr hv_gt.1
    have hv_pos : 0 < Y v := by
      by_contra hle
      exact absurd (div_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) hv_pos_sub.le)
        (not_le_of_gt hv_slope)
    exact ⟨u, ⟨hu_lt.1, hu_lt.2.trans ht.2⟩, v, ⟨ht.1.trans hv_gt.1, hv_gt.2⟩, hu_neg, hv_pos⟩

/-- Equivalent formulation of `sturmComparison_repaired` using `¬ Set.EqOn f F (Set.Ioo x₁ x₂)`
in place of `∃ x₀ ∈ Set.Ioo x₁ x₂, f x₀ < F x₀`. -/
theorem sturmComparison_repaired_of_not_eqOn {r s x₁ x₂ : ℝ} {f F y Y : ℝ → ℝ}
    (hrx₁ : r < x₁) (hx₁₂ : x₁ < x₂) (hx₂s : x₂ < s)
    (hf : ContinuousOn f (Set.Ioo r s)) (hF : ContinuousOn F (Set.Ioo r s))
    (hle : ∀ x ∈ Set.Ioo r s, f x ≤ F x)
    (hne : ¬ Set.EqOn f F (Set.Ioo x₁ x₂))
    (hy : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) f y (deriv y) (Set.Ioo r s))
    (hY : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) F Y (deriv Y) (Set.Ioo r s))
    (hY_ne : ∃ x ∈ Set.Ioo r s, Y x ≠ 0)
    (hx₁ : y x₁ = 0) (hx₂ : y x₂ = 0)
    (hy_ioo : ∀ x ∈ Set.Ioo x₁ x₂, y x ≠ 0) :
    (∃ t ∈ Set.Ioo x₁ x₂, Y t = 0) ∧
      (∃ u ∈ Set.Ioo x₁ x₂, ∃ v ∈ Set.Ioo x₁ x₂, Y u < 0 ∧ 0 < Y v) := by
  have hlt : ∃ x₀ ∈ Set.Ioo x₁ x₂, f x₀ < F x₀ := by
    by_contra hnot
    push Not at hnot
    exact hne fun x hx ↦ le_antisymm (hle x (Set.Ioo_subset_Ioo hrx₁.le hx₂s.le hx)) (hnot x hx)
  exact sturmComparison_repaired hrx₁ hx₁₂ hx₂s hf hF hle hlt hy hY hY_ne hx₁ hx₂ hy_ioo

end SturmComparison

/-! ### 2. Convexity Theorem -/

section ConvexityTheorem

private lemma isSturmLiouvilleSolOn_shift {r s a b h : ℝ} {f y : ℝ → ℝ}
    (hy : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) f y (deriv y) (Set.Ioo r s))
    (hsub : Set.Icc (a - h) (b - h) ⊆ Set.Ioo r s) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ f (t - h))
      (fun t ↦ y (t - h)) (deriv (fun t ↦ y (t - h))) (Set.Icc a b) := by
  have hy_deriv : ∀ z ∈ Set.Ioo r s,
      HasDerivAt y (deriv y z) z ∧ HasDerivAt (deriv y) (-(f z * y z)) z := by
    intro z hz
    have hd1 : HasDerivAt y (deriv y z) z := by
      simpa only [div_one] using (hy.hasDerivWithinAt_left hz).hasDerivAt (isOpen_Ioo.mem_nhds hz)
    have hd2 : HasDerivAt (deriv y) (-(f z * y z)) z :=
      (hy.hasDerivWithinAt_right hz).hasDerivAt (isOpen_Ioo.mem_nhds hz)
    exact ⟨hd1, hd2⟩
  have hshift_deriv : ∀ t : ℝ, t - h ∈ Set.Ioo r s →
      HasDerivAt (fun z : ℝ ↦ y (z - h)) (deriv y (t - h)) t := by
    intro t ht
    have hsub_d : HasDerivAt (fun z : ℝ ↦ z - h) 1 t := (hasDerivAt_id t).sub_const h
    have hs : HasDerivAt (y ∘ fun z : ℝ ↦ z - h) (deriv y (t - h) * 1) t :=
      HasDerivAt.comp t (hy_deriv (t - h) ht).1 hsub_d
    simpa only [Function.comp_def, mul_one] using hs
  rw [ODE.isSturmLiouvilleSolOn_iff]
  intro t ht
  have hth : t - h ∈ Set.Ioo r s := hsub ⟨sub_le_sub_right ht.1 h, sub_le_sub_right ht.2 h⟩
  refine ⟨zero_lt_one, ?_, ?_⟩
  · simpa only [div_one, (hshift_deriv t hth).deriv] using (hshift_deriv t hth).hasDerivWithinAt
  · have hopen : IsOpen {z : ℝ | z - h ∈ Set.Ioo r s} :=
      isOpen_Ioo.preimage (continuous_id.sub continuous_const)
    have hev : deriv (fun z : ℝ ↦ y (z - h)) =ᶠ[𝓝 t] fun z : ℝ ↦ deriv y (z - h) :=
      Filter.eventuallyEq_of_mem (hopen.mem_nhds hth) fun z hz ↦ (hshift_deriv z hz).deriv
    have hsub_d : HasDerivAt (fun z : ℝ ↦ z - h) 1 t := (hasDerivAt_id t).sub_const h
    have hd2 : HasDerivAt (fun z : ℝ ↦ deriv y (z - h)) (-(f (t - h) * y (t - h))) t := by
      have hs : HasDerivAt (deriv y ∘ fun z : ℝ ↦ z - h) (-(f (t - h) * y (t - h)) * 1) t :=
        HasDerivAt.comp t (hy_deriv (t - h) hth).2 hsub_d
      simpa only [Function.comp_def, mul_one] using hs
    simpa only [neg_mul] using (hd2.congr_of_eventuallyEq hev).hasDerivWithinAt

/-- Local three-zero spacing lemma for decreasing potentials: if `f` is antitone on `(r, s)` and
`r < a < b < c < s` are three consecutive zeros of `y'' + f y = 0`, then `b - a ≤ c - b`. -/
theorem convexity_triple_antitone {r s a b c : ℝ} {f y : ℝ → ℝ}
    (hra : r < a) (hab : a < b) (hbc : b < c) (hcs : c < s)
    (hf_cont : ContinuousOn f (Set.Ioo r s))
    (hf_anti : AntitoneOn f (Set.Ioo r s))
    (hy : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) f y (deriv y) (Set.Ioo r s))
    (_hya : y a = 0) (hyb : y b = 0) (hyc : y c = 0)
    (hy_ab : ∀ t ∈ Set.Ioo a b, y t ≠ 0)
    (hy_bc : ∀ t ∈ Set.Ioo b c, y t ≠ 0) :
    b - a ≤ c - b := by
  by_contra hlt
  push Not at hlt
  set h : ℝ := b - a
  have hh_pos : 0 < h := sub_pos.mpr hab
  have hsub_bc : Set.Icc b c ⊆ Set.Ioo r s := Set.Icc_subset_Ioo (hra.trans hab) hcs
  have hsub_shift : Set.Icc (b - h) (c - h) ⊆ Set.Ioo r s :=
    Set.Icc_subset_Ioo (by linarith) (by linarith)
  let Y : ℝ → ℝ := fun t ↦ y (t - h)
  let F : ℝ → ℝ := fun t ↦ f (t - h)
  have hY := isSturmLiouvilleSolOn_shift hy hsub_shift
  have hF_cont : ContinuousOn F (Set.Icc b c) :=
    hf_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ hsub_shift ⟨sub_le_sub_right ht.1 h, sub_le_sub_right ht.2 h⟩
  have hle_bc : ∀ t ∈ Set.Icc b c, f t ≤ F t := by
    intro t ht
    have hth : t - h ∈ Set.Ioo r s :=
      hsub_shift ⟨sub_le_sub_right ht.1 h, sub_le_sub_right ht.2 h⟩
    exact hf_anti hth (hsub_bc ht) (by linarith)
  have hYc : Y c ≠ 0 := by
    dsimp only [Y]
    exact hy_ab (c - h) ⟨by linarith, by linarith⟩
  have hmid : (b + c) / 2 ∈ Set.Ioo b c := ⟨by linarith, by linarith⟩
  obtain ⟨t₀, ht₀, hYt₀⟩ := ODE.exists_mem_Ioo_eq_zero_of_ne_zero_endpoint hbc
    continuousOn_const (hf_cont.mono hsub_bc) continuousOn_const hF_cont
    (fun _ _ ↦ le_rfl) hle_bc (hy.mono hsub_bc) hY hyb hyc
    ⟨(b + c) / 2, Set.Ioo_subset_Icc_self hmid, hy_bc _ hmid⟩ (Or.inr hYc)
  exact hy_ab (t₀ - h) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ hYt₀

/-- Local three-zero spacing lemma for strictly decreasing potentials: if `f` is strictly antitone
on `(r, s)` and `r < a < b < c < s` are three consecutive zeros of `y'' + f y = 0`, then
`b - a < c - b`. -/
theorem convexity_triple_strictAnti {r s a b c : ℝ} {f y : ℝ → ℝ}
    (hra : r < a) (hab : a < b) (hbc : b < c) (hcs : c < s)
    (hf_cont : ContinuousOn f (Set.Ioo r s))
    (hf_anti : StrictAntiOn f (Set.Ioo r s))
    (hy : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) f y (deriv y) (Set.Ioo r s))
    (hya : y a = 0) (hyb : y b = 0) (hyc : y c = 0)
    (hy_ab : ∀ t ∈ Set.Ioo a b, y t ≠ 0)
    (hy_bc : ∀ t ∈ Set.Ioo b c, y t ≠ 0) :
    b - a < c - b := by
  have hle : b - a ≤ c - b := convexity_triple_antitone hra hab hbc hcs hf_cont
    hf_anti.antitoneOn hy hya hyb hyc hy_ab hy_bc
  by_contra hnot
  have heq : b - a = c - b := le_antisymm hle (le_of_not_gt hnot)
  set h : ℝ := b - a
  have hh_pos : 0 < h := sub_pos.mpr hab
  have hsub_bc : Set.Icc b c ⊆ Set.Ioo r s := Set.Icc_subset_Ioo (hra.trans hab) hcs
  have hsub_shift : Set.Icc (b - h) (c - h) ⊆ Set.Ioo r s :=
    Set.Icc_subset_Ioo (by linarith) (by linarith)
  let Y : ℝ → ℝ := fun t ↦ y (t - h)
  let F : ℝ → ℝ := fun t ↦ f (t - h)
  have hY := isSturmLiouvilleSolOn_shift hy hsub_shift
  have hF_cont : ContinuousOn F (Set.Icc b c) :=
    hf_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ hsub_shift ⟨sub_le_sub_right ht.1 h, sub_le_sub_right ht.2 h⟩
  have hlt_bc : ∀ t ∈ Set.Icc b c, f t < F t := by
    intro t ht
    have hth : t - h ∈ Set.Ioo r s :=
      hsub_shift ⟨sub_le_sub_right ht.1 h, sub_le_sub_right ht.2 h⟩
    exact hf_anti hth (hsub_bc ht) (by linarith)
  have hmid : (b + c) / 2 ∈ Set.Ioo b c := ⟨by linarith, by linarith⟩
  obtain ⟨t₀, ht₀, hYt₀⟩ := ODE.exists_mem_Ioo_eq_zero_of_lt_q hbc
    continuousOn_const (hf_cont.mono hsub_bc) continuousOn_const hF_cont
    (fun _ _ ↦ le_rfl) (fun t ht ↦ (hlt_bc t ht).le) (hy.mono hsub_bc) hY hyb hyc
    ⟨(b + c) / 2, Set.Ioo_subset_Icc_self hmid,
      hlt_bc _ (Set.Ioo_subset_Icc_self hmid), hy_bc _ hmid⟩
  exact hy_ab (t₀ - h) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ hYt₀

/-- Local three-zero spacing lemma for increasing potentials: if `f` is monotone on `(r, s)` and
`r < a < b < c < s` are three consecutive zeros of `y'' + f y = 0`, then `c - b ≤ b - a`. -/
theorem convexity_triple_monotone {r s a b c : ℝ} {f y : ℝ → ℝ}
    (hra : r < a) (hab : a < b) (hbc : b < c) (hcs : c < s)
    (hf_cont : ContinuousOn f (Set.Ioo r s))
    (hf_mono : MonotoneOn f (Set.Ioo r s))
    (hy : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) f y (deriv y) (Set.Ioo r s))
    (hya : y a = 0) (hyb : y b = 0) (_hyc : y c = 0)
    (hy_ab : ∀ t ∈ Set.Ioo a b, y t ≠ 0)
    (hy_bc : ∀ t ∈ Set.Ioo b c, y t ≠ 0) :
    c - b ≤ b - a := by
  by_contra hlt
  push Not at hlt
  set k : ℝ := c - b
  have hk_pos : 0 < k := sub_pos.mpr hbc
  have hsub_ab : Set.Icc a b ⊆ Set.Ioo r s := Set.Icc_subset_Ioo hra (hbc.trans hcs)
  have hsub_shift : Set.Icc (a - (-k)) (b - (-k)) ⊆ Set.Ioo r s :=
    Set.Icc_subset_Ioo (by linarith) (by linarith)
  let Z : ℝ → ℝ := fun t ↦ y (t - (-k))
  let G : ℝ → ℝ := fun t ↦ f (t - (-k))
  have hZ := isSturmLiouvilleSolOn_shift hy hsub_shift
  have hG_cont : ContinuousOn G (Set.Icc a b) :=
    hf_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ hsub_shift ⟨sub_le_sub_right ht.1 (-k), sub_le_sub_right ht.2 (-k)⟩
  have hle_ab : ∀ t ∈ Set.Icc a b, f t ≤ G t := by
    intro t ht
    have htk : t - (-k) ∈ Set.Ioo r s :=
      hsub_shift ⟨sub_le_sub_right ht.1 (-k), sub_le_sub_right ht.2 (-k)⟩
    exact hf_mono (hsub_ab ht) htk (by linarith)
  have hZa : Z a ≠ 0 := by
    dsimp only [Z]
    exact hy_bc (a - (-k)) ⟨by linarith, by linarith⟩
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨t₀, ht₀, hZt₀⟩ := ODE.exists_mem_Ioo_eq_zero_of_ne_zero_endpoint hab
    continuousOn_const (hf_cont.mono hsub_ab) continuousOn_const hG_cont
    (fun _ _ ↦ le_rfl) hle_ab (hy.mono hsub_ab) hZ hya hyb
    ⟨(a + b) / 2, Set.Ioo_subset_Icc_self hmid, hy_ab _ hmid⟩ (Or.inl hZa)
  exact hy_bc (t₀ - (-k)) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ hZt₀

/-- Local three-zero spacing lemma for strictly increasing potentials: if `f` is strictly monotone
on `(r, s)` and `r < a < b < c < s` are three consecutive zeros of `y'' + f y = 0`, then
`c - b < b - a`. -/
theorem convexity_triple_strictMono {r s a b c : ℝ} {f y : ℝ → ℝ}
    (hra : r < a) (hab : a < b) (hbc : b < c) (hcs : c < s)
    (hf_cont : ContinuousOn f (Set.Ioo r s))
    (hf_mono : StrictMonoOn f (Set.Ioo r s))
    (hy : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) f y (deriv y) (Set.Ioo r s))
    (hya : y a = 0) (hyb : y b = 0) (hyc : y c = 0)
    (hy_ab : ∀ t ∈ Set.Ioo a b, y t ≠ 0)
    (hy_bc : ∀ t ∈ Set.Ioo b c, y t ≠ 0) :
    c - b < b - a := by
  have hle : c - b ≤ b - a := convexity_triple_monotone hra hab hbc hcs hf_cont
    hf_mono.monotoneOn hy hya hyb hyc hy_ab hy_bc
  by_contra hnot
  have heq : c - b = b - a := le_antisymm hle (le_of_not_gt hnot)
  set k : ℝ := c - b
  have hk_pos : 0 < k := sub_pos.mpr hbc
  have hsub_ab : Set.Icc a b ⊆ Set.Ioo r s := Set.Icc_subset_Ioo hra (hbc.trans hcs)
  have hsub_shift : Set.Icc (a - (-k)) (b - (-k)) ⊆ Set.Ioo r s :=
    Set.Icc_subset_Ioo (by linarith) (by linarith)
  let Z : ℝ → ℝ := fun t ↦ y (t - (-k))
  let G : ℝ → ℝ := fun t ↦ f (t - (-k))
  have hZ := isSturmLiouvilleSolOn_shift hy hsub_shift
  have hG_cont : ContinuousOn G (Set.Icc a b) :=
    hf_cont.comp (continuous_id.sub continuous_const).continuousOn
      fun t ht ↦ hsub_shift ⟨sub_le_sub_right ht.1 (-k), sub_le_sub_right ht.2 (-k)⟩
  have hlt_ab : ∀ t ∈ Set.Icc a b, f t < G t := by
    intro t ht
    have htk : t - (-k) ∈ Set.Ioo r s :=
      hsub_shift ⟨sub_le_sub_right ht.1 (-k), sub_le_sub_right ht.2 (-k)⟩
    exact hf_mono (hsub_ab ht) htk (by linarith)
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨t₀, ht₀, hZt₀⟩ := ODE.exists_mem_Ioo_eq_zero_of_lt_q hab
    continuousOn_const (hf_cont.mono hsub_ab) continuousOn_const hG_cont
    (fun _ _ ↦ le_rfl) (fun t ht ↦ (hlt_ab t ht).le) (hy.mono hsub_ab) hZ hya hyb
    ⟨(a + b) / 2, Set.Ioo_subset_Icc_self hmid,
      hlt_ab _ (Set.Ioo_subset_Icc_self hmid), hy_ab _ hmid⟩
  exact hy_bc (t₀ - (-k)) ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩ hZt₀

private lemma consecutive_zeros_ne_zero {r s : ℝ} {y : ℝ → ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hx_mem : ∀ j : Fin n, x j ∈ Set.Ioo r s) (hx_mono : StrictMono x)
    (hx_zero : ∀ t ∈ Set.Ioo r s, y t = 0 ↔ ∃ j : Fin n, t = x j)
    {i j : Fin n} (hij : i.val + 1 = j.val) :
    ∀ t ∈ Set.Ioo (x i) (x j), y t ≠ 0 := by
  intro t ht hyt
  obtain ⟨m, rfl⟩ := (hx_zero t (Set.Ioo_subset_Ioo (hx_mem i).1.le (hx_mem j).2.le ht)).mp hyt
  rcases le_or_gt m.val i.val with hm | hm
  · exact absurd (hx_mono.monotone (Fin.le_def.mpr hm)) (not_le_of_gt ht.1)
  · have hjm : j ≤ m := Fin.le_def.mpr (by omega)
    exact absurd (hx_mono.monotone hjm) (not_le_of_gt ht.2)

private lemma convexity_triple_of_zeros {r s : ℝ} {y : ℝ → ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hx_mem : ∀ j : Fin n, x j ∈ Set.Ioo r s) (hx_mono : StrictMono x)
    (hx_zero : ∀ t ∈ Set.Ioo r s, y t = 0 ↔ ∃ j : Fin n, t = x j)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k + 1 < n) :
    let a := x ⟨k - 1, by omega⟩
    let b := x ⟨k, by omega⟩
    let c := x ⟨k + 1, hkn⟩
    r < a ∧ a < b ∧ b < c ∧ c < s ∧ y a = 0 ∧ y b = 0 ∧ y c = 0 ∧
      (∀ t ∈ Set.Ioo a b, y t ≠ 0) ∧ (∀ t ∈ Set.Ioo b c, y t ≠ 0) := by
  let i₀ : Fin n := ⟨k - 1, by omega⟩
  let i₁ : Fin n := ⟨k, by omega⟩
  let i₂ : Fin n := ⟨k + 1, hkn⟩
  have hi01 : i₀ < i₁ := Fin.lt_def.mpr (by dsimp [i₀, i₁]; omega)
  have hi12 : i₁ < i₂ := Fin.lt_def.mpr (by dsimp [i₁, i₂]; omega)
  exact ⟨(hx_mem i₀).1, hx_mono hi01, hx_mono hi12, (hx_mem i₂).2,
    (hx_zero _ (hx_mem i₀)).mpr ⟨i₀, rfl⟩,
    (hx_zero _ (hx_mem i₁)).mpr ⟨i₁, rfl⟩,
    (hx_zero _ (hx_mem i₂)).mpr ⟨i₂, rfl⟩,
    consecutive_zeros_ne_zero hx_mem hx_mono hx_zero
      (show i₀.val + 1 = i₁.val from Nat.sub_add_cancel hk1),
    consecutive_zeros_ne_zero hx_mem hx_mono hx_zero (by rfl)⟩

/-- **Convexity Theorem (Part I, weak form)** (`arXiv:2212.02260`, Theorem 2.2): if `f` is
antitone on `(r, s)` and `x 0 < x 1 < ... < x (n - 1)` are the zeros of `y'' + f y = 0` in
`(r, s)`, then `x k - x (k - 1) ≤ x (k + 1) - x k` for all `1 ≤ k`, `k + 1 < n`. -/
theorem convexityTheorem_antitone {r s : ℝ} {f y : ℝ → ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioo r s)) (hf_anti : AntitoneOn f (Set.Ioo r s))
    (hy : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) f y (deriv y) (Set.Ioo r s))
    (hx_mem : ∀ j : Fin n, x j ∈ Set.Ioo r s) (hx_mono : StrictMono x)
    (hx_zero : ∀ t ∈ Set.Ioo r s, y t = 0 ↔ ∃ j : Fin n, t = x j)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k + 1 < n) :
    x ⟨k, by omega⟩ - x ⟨k - 1, by omega⟩ ≤ x ⟨k + 1, hkn⟩ - x ⟨k, by omega⟩ := by
  obtain ⟨hra, hab, hbc, hcs, hya, hyb, hyc, hy_ab, hy_bc⟩ :=
    convexity_triple_of_zeros hx_mem hx_mono hx_zero k hk1 hkn
  exact convexity_triple_antitone hra hab hbc hcs hf_cont hf_anti hy hya hyb hyc hy_ab hy_bc

/-- **Convexity Theorem (Part I, strict form)** (`arXiv:2212.02260`, Theorem 2.2): if `f` is
strictly antitone on `(r, s)` and `x 0 < x 1 < ... < x (n - 1)` are the zeros of `y'' + f y = 0` in
`(r, s)`, then `x k - x (k - 1) < x (k + 1) - x k` for all `1 ≤ k`, `k + 1 < n`. -/
theorem convexityTheorem_strictAnti {r s : ℝ} {f y : ℝ → ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioo r s)) (hf_anti : StrictAntiOn f (Set.Ioo r s))
    (hy : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) f y (deriv y) (Set.Ioo r s))
    (hx_mem : ∀ j : Fin n, x j ∈ Set.Ioo r s) (hx_mono : StrictMono x)
    (hx_zero : ∀ t ∈ Set.Ioo r s, y t = 0 ↔ ∃ j : Fin n, t = x j)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k + 1 < n) :
    x ⟨k, by omega⟩ - x ⟨k - 1, by omega⟩ < x ⟨k + 1, hkn⟩ - x ⟨k, by omega⟩ := by
  obtain ⟨hra, hab, hbc, hcs, hya, hyb, hyc, hy_ab, hy_bc⟩ :=
    convexity_triple_of_zeros hx_mem hx_mono hx_zero k hk1 hkn
  exact convexity_triple_strictAnti hra hab hbc hcs hf_cont hf_anti hy hya hyb hyc hy_ab hy_bc

/-- **Convexity Theorem (Part II, weak form)** (`arXiv:2212.02260`, Theorem 2.2): if `f` is
monotone on `(r, s)` and `x 0 < x 1 < ... < x (n - 1)` are the zeros of `y'' + f y = 0` in
`(r, s)`, then `x (k + 1) - x k ≤ x k - x (k - 1)` for all `1 ≤ k`, `k + 1 < n`. -/
theorem convexityTheorem_monotone {r s : ℝ} {f y : ℝ → ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioo r s)) (hf_mono : MonotoneOn f (Set.Ioo r s))
    (hy : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) f y (deriv y) (Set.Ioo r s))
    (hx_mem : ∀ j : Fin n, x j ∈ Set.Ioo r s) (hx_mono : StrictMono x)
    (hx_zero : ∀ t ∈ Set.Ioo r s, y t = 0 ↔ ∃ j : Fin n, t = x j)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k + 1 < n) :
    x ⟨k + 1, hkn⟩ - x ⟨k, by omega⟩ ≤ x ⟨k, by omega⟩ - x ⟨k - 1, by omega⟩ := by
  obtain ⟨hra, hab, hbc, hcs, hya, hyb, hyc, hy_ab, hy_bc⟩ :=
    convexity_triple_of_zeros hx_mem hx_mono hx_zero k hk1 hkn
  exact convexity_triple_monotone hra hab hbc hcs hf_cont hf_mono hy hya hyb hyc hy_ab hy_bc

/-- **Convexity Theorem (Part II, strict form)** (`arXiv:2212.02260`, Theorem 2.2): if `f` is
strictly monotone on `(r, s)` and `x 0 < x 1 < ... < x (n - 1)` are the zeros of `y'' + f y = 0` in
`(r, s)`, then `x (k + 1) - x k < x k - x (k - 1)` for all `1 ≤ k`, `k + 1 < n`. -/
theorem convexityTheorem_strictMono {r s : ℝ} {f y : ℝ → ℝ} {n : ℕ} {x : Fin n → ℝ}
    (hf_cont : ContinuousOn f (Set.Ioo r s)) (hf_mono : StrictMonoOn f (Set.Ioo r s))
    (hy : ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) f y (deriv y) (Set.Ioo r s))
    (hx_mem : ∀ j : Fin n, x j ∈ Set.Ioo r s) (hx_mono : StrictMono x)
    (hx_zero : ∀ t ∈ Set.Ioo r s, y t = 0 ↔ ∃ j : Fin n, t = x j)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k + 1 < n) :
    x ⟨k + 1, hkn⟩ - x ⟨k, by omega⟩ < x ⟨k, by omega⟩ - x ⟨k - 1, by omega⟩ := by
  obtain ⟨hra, hab, hbc, hcs, hya, hyb, hyc, hy_ab, hy_bc⟩ :=
    convexity_triple_of_zeros hx_mem hx_mono hx_zero k hk1 hkn
  exact convexity_triple_strictMono hra hab hbc hcs hf_cont hf_mono hy hya hyb hyc hy_ab hy_bc

end ConvexityTheorem

/-! ### 3. Dimitrov–Nikolov Inequality -/

section DimitrovNikolov

private lemma linear_mul_deriv_eval (a ζ : ℝ) (Q : ℝ[X]) :
    ((X - C a) * Q).eval ζ = (ζ - a) * Q.eval ζ ∧
    ((X - C a) * Q).derivative.eval ζ = Q.eval ζ + (ζ - a) * Q.derivative.eval ζ ∧
    ((X - C a) * Q).derivative.derivative.eval ζ =
      2 * Q.derivative.eval ζ + (ζ - a) * Q.derivative.derivative.eval ζ := by
  have hd1 : ((X - C a) * Q).derivative = Q + (X - C a) * Q.derivative := by
    rw [derivative_mul, derivative_X_sub_C, one_mul]
  have hd2 : ((X - C a) * Q).derivative.derivative =
      2 * Q.derivative + (X - C a) * Q.derivative.derivative := by
    rw [hd1, derivative_add, derivative_mul, derivative_X_sub_C, one_mul]; ring
  refine ⟨by simp, ?_, ?_⟩
  · rw [hd1]; simp
  · rw [hd2]; simp

private lemma prod_linear_deriv_quotients {m : ℕ} (α : Fin m → ℝ) (ζ : ℝ)
    (s : Finset (Fin m)) (hs : ∀ j ∈ s, ζ - α j ≠ 0) :
    let P : ℝ[X] := ∏ j ∈ s, (X - C (α j))
    let S₁ : ℝ := ∑ j ∈ s, (ζ - α j)⁻¹
    let S₂ : ℝ := ∑ j ∈ s, (ζ - α j)⁻¹ ^ 2
    P.eval ζ ≠ 0 ∧ P.derivative.eval ζ = P.eval ζ * S₁ ∧
      P.derivative.derivative.eval ζ = P.eval ζ * (S₁ ^ 2 - S₂) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    have hs' : ∀ i ∈ s, ζ - α i ≠ 0 := fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
    obtain ⟨hP_ne, hP1, hP2⟩ := ih hs'
    have hj_ne : ζ - α j ≠ 0 := hs j (Finset.mem_insert_self j s)
    set P : ℝ[X] := ∏ i ∈ s, (X - C (α i))
    set S₁ : ℝ := ∑ i ∈ s, (ζ - α i)⁻¹
    set S₂ : ℝ := ∑ i ∈ s, (ζ - α i)⁻¹ ^ 2
    have hprod : ∏ i ∈ insert j s, (X - C (α i)) = (X - C (α j)) * P :=
      Finset.prod_insert hj
    have hs1 : ∑ i ∈ insert j s, (ζ - α i)⁻¹ = (ζ - α j)⁻¹ + S₁ := Finset.sum_insert hj
    have hs2 : ∑ i ∈ insert j s, (ζ - α i)⁻¹ ^ 2 = (ζ - α j)⁻¹ ^ 2 + S₂ := Finset.sum_insert hj
    obtain ⟨he0, he1, he2⟩ := linear_mul_deriv_eval (α j) ζ P
    dsimp only
    rw [hprod, hs1, hs2, he0, he1, he2, hP1, hP2]
    refine ⟨mul_ne_zero hj_ne hP_ne, ?_, ?_⟩
    · field_simp [hj_ne]
    · field_simp [hj_ne]; ring

private lemma sum_sq_diff_eq {m : ℕ} (u : Fin m → ℝ) :
    ∑ i : Fin m, ∑ j : Fin m, (u i - u j) ^ 2 =
      2 * ((m : ℝ) * ∑ i : Fin m, u i ^ 2 - (∑ i : Fin m, u i) ^ 2) := by
  have h1 : ∀ i j : Fin m, (u i - u j) ^ 2 = u i ^ 2 + u j ^ 2 - 2 * u i * u j :=
    fun i j ↦ by ring
  have hsum_i : ∑ i : Fin m, ∑ _j : Fin m, u i ^ 2 = (m : ℝ) * ∑ i : Fin m, u i ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
  have hsum_j : ∑ _i : Fin m, ∑ j : Fin m, u j ^ 2 = (m : ℝ) * ∑ j : Fin m, u j ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcross : ∑ i : Fin m, ∑ j : Fin m, 2 * u i * u j = 2 * (∑ i : Fin m, u i) ^ 2 := by
    calc
      ∑ i : Fin m, ∑ j : Fin m, 2 * u i * u j
        = ∑ i : Fin m, (2 * u i) * ∑ j : Fin m, u j := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.mul_sum]
      _ = (∑ i : Fin m, 2 * u i) * ∑ j : Fin m, u j := (Finset.sum_mul _ _ _).symm
      _ = 2 * (∑ i : Fin m, u i) ^ 2 := by
            rw [← Finset.mul_sum]; ring
  simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsum_i, hsum_j, hcross]
  ring

private lemma dimitrovNikolov_core {f : ℝ[X]} (hf_splits : f.Splits)
    (hdeg : 4 ≤ f.natDegree) {ζ : ℝ} (hζ : f.eval ζ = 0) :
    (0 ≤ 3 * ((f.natDegree : ℝ) - 2) * (f.derivative.derivative.eval ζ) ^ 2 -
      4 * ((f.natDegree : ℝ) - 1) * f.derivative.eval ζ *
        f.derivative.derivative.derivative.eval ζ ∧ ¬ f.roots.Nodup) ∨
    (f.derivative.eval ζ ≠ 0 ∧ ∃ (m : ℕ) (u : Fin m → ℝ),
      m = f.natDegree - 1 ∧
      (f.roots.Nodup → Function.Injective u) ∧
      3 * ((f.natDegree : ℝ) - 2) * (f.derivative.derivative.eval ζ) ^ 2 -
        4 * ((f.natDegree : ℝ) - 1) * f.derivative.eval ζ *
          f.derivative.derivative.derivative.eval ζ =
        12 * (f.derivative.eval ζ) ^ 2 *
          ((m : ℝ) * ∑ j : Fin m, u j ^ 2 - (∑ j : Fin m, u j) ^ 2)) := by
  have hf_ne : f ≠ 0 := fun h ↦ by simp [h] at hdeg
  by_cases hf' : f.derivative.eval ζ = 0
  · left
    refine ⟨?_, fun hnd ↦ ?_⟩
    · rw [hf', mul_zero, zero_mul, sub_zero]
      have hn2 : (0 : ℝ) ≤ (f.natDegree : ℝ) - 2 := by
        have : (2 : ℝ) ≤ f.natDegree := by exact_mod_cast (by omega : 2 ≤ f.natDegree)
        linarith
      exact mul_nonneg (mul_nonneg (by norm_num) hn2) (sq_nonneg _)
    · have hsep : f.Separable := (nodup_roots_iff_of_splits hf_ne hf_splits).mp hnd
      exact hsep.eval₂_derivative_ne_zero (RingHom.id ℝ) hζ (by simpa using hf')
  right
  obtain ⟨g, hg_eq⟩ := dvd_iff_isRoot.mpr hζ
  have hg_ne : g ≠ 0 := fun h ↦ hf_ne (by rw [hg_eq, h, mul_zero])
  have hg_splits : g.Splits := hf_splits.of_dvd hf_ne ⟨X - C ζ, by rw [mul_comm]; exact hg_eq⟩
  have hg_deg : g.natDegree = f.natDegree - 1 := by
    have hmul := congrArg Polynomial.natDegree hg_eq
    rw [natDegree_mul (X_sub_C_ne_zero ζ) hg_ne, natDegree_X_sub_C] at hmul
    omega
  obtain ⟨_, he1, he2⟩ := linear_mul_deriv_eval ζ ζ g
  have hf1_eq : f.derivative.eval ζ = g.eval ζ := by rw [hg_eq, he1]; ring
  have hf2_eq : f.derivative.derivative.eval ζ = 2 * g.derivative.eval ζ := by
    rw [hg_eq, he2]; ring
  have hf3_eq : f.derivative.derivative.derivative.eval ζ =
      3 * g.derivative.derivative.eval ζ := by
    have hd1 : ((X - C ζ) * g).derivative = g + (X - C ζ) * g.derivative := by
      rw [derivative_mul, derivative_X_sub_C, one_mul]
    have hd2 : ((X - C ζ) * g).derivative.derivative =
        C 2 * g.derivative + (X - C ζ) * g.derivative.derivative := by
      rw [hd1, derivative_add, derivative_mul, derivative_X_sub_C, one_mul, map_ofNat]
      ring
    have hd3 : ((X - C ζ) * g).derivative.derivative.derivative =
        C 3 * g.derivative.derivative + (X - C ζ) * g.derivative.derivative.derivative := by
      rw [hd2, derivative_add, derivative_C_mul, derivative_mul, derivative_X_sub_C, one_mul]
      apply Polynomial.funext; intro t
      simp only [eval_add, eval_mul, eval_C]
      ring
    rw [hg_eq, hd3]; simp
  set m : ℕ := g.natDegree
  have hm_len : g.roots.toList.length = m := by
    rw [Multiset.length_toList, splits_iff_card_roots.mp hg_splits]
  let α : Fin m → ℝ := fun j ↦ g.roots.toList[j.val]'(hm_len.symm ▸ j.isLt)
  have hlist_eq : g.roots.toList = List.ofFn α :=
    List.ext_getElem (by simp [hm_len]) fun i hi1 hi2 ↦ by simp [α]
  have hg_prod : g = C g.leadingCoeff * ∏ j : Fin m, (X - C (α j)) := by
    conv_lhs => rw [hg_splits.eq_prod_roots]
    rw [← Multiset.coe_toList g.roots, hlist_eq, Multiset.map_coe, Multiset.prod_coe,
      List.map_ofFn, List.prod_ofFn]
    rfl
  have hg_eval_ne : g.eval ζ ≠ 0 := hf1_eq ▸ hf'
  have hα_ne : ∀ j : Fin m, ζ - α j ≠ 0 := by
    intro j hj
    have hj_root : α j ∈ g.roots := Multiset.mem_toList.mp (List.getElem_mem _)
    have hj_eval : g.eval (α j) = 0 := (mem_roots hg_ne).mp hj_root
    exact hg_eval_ne ((sub_eq_zero.mp hj) ▸ hj_eval)
  obtain ⟨_, hP1, hP2⟩ := prod_linear_deriv_quotients α ζ Finset.univ (fun j _ ↦ hα_ne j)
  set P : ℝ[X] := ∏ j : Fin m, (X - C (α j))
  set S₁ : ℝ := ∑ j : Fin m, (ζ - α j)⁻¹
  set S₂ : ℝ := ∑ j : Fin m, (ζ - α j)⁻¹ ^ 2
  have hg0 : g.eval ζ = g.leadingCoeff * P.eval ζ := by
    conv_lhs => rw [hg_prod]
    simp [P]
  have hg1 : g.derivative.eval ζ = g.eval ζ * S₁ := by
    conv_lhs => rw [hg_prod, derivative_C_mul]
    simp only [eval_mul, eval_C]
    rw [hP1, hg0]; ring
  have hg2 : g.derivative.derivative.eval ζ = g.eval ζ * (S₁ ^ 2 - S₂) := by
    conv_lhs => rw [hg_prod, derivative_C_mul, derivative_C_mul]
    simp only [eval_mul, eval_C]
    rw [hP2, hg0]; ring
  let u : Fin m → ℝ := fun j ↦ (ζ - α j)⁻¹
  refine ⟨hf', m, u, hg_deg, ?_, ?_⟩
  · intro hf_nd i j hij
    have hmul_ne : (X - C ζ) * g ≠ 0 := hg_eq ▸ hf_ne
    have hroots_f : f.roots = ζ ::ₘ g.roots := by
      rw [hg_eq, roots_mul hmul_ne, roots_X_sub_C, Multiset.singleton_add]
    have hg_nd : g.roots.Nodup := (Multiset.nodup_cons.mp (hroots_f ▸ hf_nd)).2
    have hlist_nd : g.roots.toList.Nodup :=
      Multiset.coe_nodup.mp (by simpa only [Multiset.coe_toList] using hg_nd)
    have hinv : (u i)⁻¹ = (u j)⁻¹ := congrArg Inv.inv hij
    dsimp only [u] at hinv
    rw [inv_inv, inv_inv] at hinv
    have hα_eq : α i = α j := by linarith
    exact Fin.ext (hlist_nd.getElem_inj_iff.mp hα_eq)
  · have hn_sub2 : (f.natDegree : ℝ) - 2 = (m : ℝ) - 1 := by
      have h1 : 1 ≤ f.natDegree := by omega
      rw [hg_deg, Nat.cast_sub h1]; ring
    have hn_sub1 : (f.natDegree : ℝ) - 1 = (m : ℝ) := by
      have h1 : 1 ≤ f.natDegree := by omega
      rw [hg_deg, Nat.cast_sub h1]; simp
    have hS1 : S₁ = ∑ j : Fin m, u j := rfl
    have hS2 : S₂ = ∑ j : Fin m, u j ^ 2 := rfl
    rw [hn_sub2, hn_sub1, hf1_eq, hf2_eq, hf3_eq, hg1, hg2, hS1, hS2]
    ring

/-- **Dimitrov–Nikolov inequality** (`arXiv:2212.02260`, Lemma 2.1): for any polynomial `f : ℝ[X]`
that splits over `ℝ` with `4 ≤ f.natDegree` and any root `ζ` of `f`,
`0 ≤ 3 * (n - 2) * f''(ζ)^2 - 4 * (n - 1) * f'(ζ) * f'''(ζ)`. -/
theorem dimitrovNikolov_ineq {f : ℝ[X]} (hf_splits : f.Splits) (hdeg : 4 ≤ f.natDegree)
    {ζ : ℝ} (hζ : f.eval ζ = 0) :
    0 ≤ 3 * ((f.natDegree : ℝ) - 2) * (f.derivative.derivative.eval ζ) ^ 2 -
      4 * ((f.natDegree : ℝ) - 1) * f.derivative.eval ζ *
        f.derivative.derivative.derivative.eval ζ := by
  rcases dimitrovNikolov_core hf_splits hdeg hζ with ⟨h0, _⟩ | ⟨_, m, u, _, _, heq⟩
  · exact h0
  · rw [heq]
    have hcs : (∑ j : Fin m, u j) ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, u j ^ 2 := by
      simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
        sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m))) (f := u)
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sub_nonneg.mpr hcs)

/-- **Strict Dimitrov–Nikolov inequality** (`arXiv:2212.02260`, Lemma 2.1 for simple roots):
when `f : ℝ[X]` splits over `ℝ`, has `4 ≤ f.natDegree`, and has all simple roots
(`f.roots.Nodup`), the Dimitrov–Nikolov inequality is strict at every root `ζ` of `f`. -/
theorem dimitrovNikolov_strict_ineq {f : ℝ[X]} (hf_splits : f.Splits)
    (hf_nodup : f.roots.Nodup) (hdeg : 4 ≤ f.natDegree) {ζ : ℝ} (hζ : f.eval ζ = 0) :
    0 < 3 * ((f.natDegree : ℝ) - 2) * (f.derivative.derivative.eval ζ) ^ 2 -
      4 * ((f.natDegree : ℝ) - 1) * f.derivative.eval ζ *
        f.derivative.derivative.derivative.eval ζ := by
  rcases dimitrovNikolov_core hf_splits hdeg hζ with ⟨_, hnot⟩ | ⟨hf', m, u, hm, hinj, heq⟩
  · exact absurd hf_nodup hnot
  · rw [heq]
    have hu_inj : Function.Injective u := hinj hf_nodup
    have hm2 : 2 ≤ m := by omega
    let i₀ : Fin m := ⟨0, by omega⟩
    let i₁ : Fin m := ⟨1, by omega⟩
    have hi01 : i₀ ≠ i₁ := fun h ↦ by have h' := congrArg Fin.val h; simp [i₀, i₁] at h'
    have hu_ne : u i₀ - u i₁ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hi01 (hu_inj h))
    have hterm_pos : 0 < (u i₀ - u i₁) ^ 2 := sq_pos_of_ne_zero hu_ne
    have hinner_le : (u i₀ - u i₁) ^ 2 ≤ ∑ j : Fin m, (u i₀ - u j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (u i₀ - u j)) (Finset.mem_univ i₁)
    have houter_le : ∑ j : Fin m, (u i₀ - u j) ^ 2 ≤
        ∑ i : Fin m, ∑ j : Fin m, (u i - u j) ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (u i - u j))
        (Finset.mem_univ i₀)
    have hdiff_pos : 0 < (m : ℝ) * ∑ j : Fin m, u j ^ 2 - (∑ j : Fin m, u j) ^ 2 := by
      have h2 := sum_sq_diff_eq u
      linarith
    exact mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hf')) hdiff_pos

/-- Strict Dimitrov–Nikolov inequality specialized to complementary Romanovski–Routh polynomials
`crrPoly lam eta n` for `0 < lam` and `4 ≤ n`. -/
theorem crrPoly_dimitrovNikolov_strict_ineq {lam : ℝ} (hlam : 0 < lam) (eta : ℝ)
    {n : ℕ} (hn : 4 ≤ n) {ζ : ℝ} (hζ : (crrPoly lam eta n).eval ζ = 0) :
    0 < 3 * ((n : ℝ) - 2) * ((crrPoly lam eta n).derivative.derivative.eval ζ) ^ 2 -
      4 * ((n : ℝ) - 1) * (crrPoly lam eta n).derivative.eval ζ *
        (crrPoly lam eta n).derivative.derivative.derivative.eval ζ := by
  have hdeg : (crrPoly lam eta n).natDegree = n := natDegree_crrPoly hlam eta n
  have h := dimitrovNikolov_strict_ineq
    (splits_assocCrrPoly 0 hlam eta n) (nodup_roots_assocCrrPoly 0 hlam eta n)
    (by rw [crrPoly_def] at hdeg; omega) hζ
  rwa [← crrPoly_def, hdeg] at h

end DimitrovNikolov

end Papers.arxiv_2212_02260

end

