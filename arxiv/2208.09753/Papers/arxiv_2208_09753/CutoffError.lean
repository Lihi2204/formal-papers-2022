module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Senbao Jiang, Xiaofan Li, "A Modified Trapezoidal Rule for a Class of Weakly Singular Integrals
in n Dimensions", arXiv:2208.09753 (v1), https://arxiv.org/abs/2208.09753. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Papers.arxiv_2208_09753.Defs

import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Auxiliary Analytic Estimates for Modified Trapezoidal Quadrature Errors

This module provides the foundational analytic infrastructure for the asymptotic quadrature error
analysis of the modified trapezoidal rule on `ℝⁿ`:

* Canonical selection of the coordinate `maxCoord k` attaining `max_l |k_l|` for `k : Fin n → ℤ`.
* Radial `L¹` integral estimates on balls, annuli, and exterior domains of `ℝⁿ` via
  `MeasureTheory.integral_fun_norm_addHaar`.
* Uniform polynomial decay of derivatives (`HasPolyDecayDeriv`) for both compactly supported `C^N`
  functions and Schwartz functions, together with Taylor remainder estimates when derivatives of
  orders `1` through `p` vanish at the origin.
* Integrability of `g · s · x^ξ` and its radial-cutoff pieces, summability and `h ≥ 1` boundedness
  of the punctured trapezoidal rule, and the cutoff-ball integral estimate for `c₁(ξ)`.

## Main declarations

* `maxCoord`, `maxCoordAbs`: canonical coordinate index attaining `max_l |k_l|` and its positive
  magnitude.
* `sphereAreaConst`, `integrableOn_closedBall_norm_rpow`,
  `integrableOn_exterior_norm_rpow`,
  `setIntegral_exterior_norm_rpow`,
  `setIntegral_annulus_norm_rpow_le`: radial `L¹` norm-power estimates on `ℝⁿ`.
* `HasPolyDecayDeriv`: rapid polynomial decay regularity shared by compactly
  supported `C^N` and Schwartz test functions, with Taylor remainder bounds.
* `integrable_mul_kernel_monomial_compact`,
  `integrable_mul_kernel_monomial_schwartz`,
  `summable_puncturedTrapezoidal_compact`,
  `summable_puncturedTrapezoidal_schwartz`: integrability and punctured-grid
  summability for compactly supported `C^N` and Schwartz test functions.
* `quadratureConst1`: the cutoff-ball constant `c₁(ξ)` and its `h`-asymptotic
  error estimate.

## Source correspondence

Corresponds to Section 3 (`theorem:Second Main Thm`, `TechnicalLemma`, equations (258)–(269),
(328)–(331), (367)) of Senbao Jiang and Xiaofan Li, *A Modified Trapezoidal Rule for a Class of
Weakly Singular Integrals in $n$ Dimensions* (`arXiv:2208.09753v1`): `maxCoord`, `maxCoordAbs`,
`quadratureConst1`, `HasPolyDecayDeriv.exists_taylor_bound_partialDerivPow`, and
`HasPolyDecayDeriv.exists_cutoff_ball_estimate`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_09753

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Real RealInnerProductSpace SchwartzMap

section MaxCoord

variable {n : ℕ}

/-- Canonical coordinate index `j : Fin n` attaining `max_l |k_l|` for `k : Fin n → ℤ` when
`0 < n`, choosing the smallest index achieving the maximum absolute value. -/
def maxCoord (k : Fin n → ℤ) (hn : 0 < n) : Fin n :=
  let M : ℕ := Finset.univ.sup fun i : Fin n ↦ (k i).natAbs
  have hex : ∃ i : Fin n, (k i).natAbs = M := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun l : Fin n ↦ (k l).natAbs)
    exact ⟨i, hi.symm⟩
  (Finset.univ.filter fun i : Fin n ↦ (k i).natAbs = M).min'
    (by
      obtain ⟨i, hi⟩ := hex
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩⟩)

theorem maxCoord_def (k : Fin n → ℤ) (hn : 0 < n) :
    maxCoord k hn =
      (Finset.univ.filter fun i : Fin n ↦
          (k i).natAbs = Finset.univ.sup fun l : Fin n ↦ (k l).natAbs).min'
        (by
          have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
          obtain ⟨i, _, hi⟩ :=
            Finset.exists_mem_eq_sup Finset.univ hne (fun l : Fin n ↦ (k l).natAbs)
          exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi.symm⟩⟩) := by
  rfl

/-- Positive supremum coordinate magnitude `max_l |k_l|` for `k : Fin n → ℤ` when `0 < n`. -/
def maxCoordAbs (k : Fin n → ℤ) (hn : 0 < n) : ℕ :=
  (k (maxCoord k hn)).natAbs

theorem maxCoordAbs_def (k : Fin n → ℤ) (hn : 0 < n) :
    maxCoordAbs k hn = (k (maxCoord k hn)).natAbs := by
  rfl

/-- The coordinate selected by `maxCoord k hn` attains the supremum of `|k l|` over all `l`. -/
theorem natAbs_maxCoord (k : Fin n → ℤ) (hn : 0 < n) :
    (k (maxCoord k hn)).natAbs = Finset.univ.sup fun l : Fin n ↦ (k l).natAbs := by
  have hmem := Finset.min'_mem
    (Finset.univ.filter fun i : Fin n ↦
      (k i).natAbs = Finset.univ.sup fun l : Fin n ↦ (k l).natAbs)
    (by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      obtain ⟨i, _, hi⟩ :=
        Finset.exists_mem_eq_sup Finset.univ hne (fun l : Fin n ↦ (k l).natAbs)
      exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hi.symm⟩⟩)
  exact (Finset.mem_filter.1 hmem).2

/-- `maxCoordAbs k hn` equals the supremum `Finset.univ.sup (fun l ↦ (k l).natAbs)`. -/
theorem maxCoordAbs_eq_sup (k : Fin n → ℤ) (hn : 0 < n) :
    maxCoordAbs k hn = Finset.univ.sup fun l : Fin n ↦ (k l).natAbs :=
  natAbs_maxCoord k hn

/-- Real cast of `maxCoordAbs k hn` equals `|(k (maxCoord k hn) : ℝ)|`. -/
@[simp]
theorem cast_maxCoordAbs (k : Fin n → ℤ) (hn : 0 < n) :
    (maxCoordAbs k hn : ℝ) = |(k (maxCoord k hn) : ℝ)| := by
  rw [maxCoordAbs_def, ← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- Every coordinate satisfies `|k l| ≤ |k (maxCoord k hn)|`. -/
theorem abs_le_abs_maxCoord (k : Fin n → ℤ) (hn : 0 < n) (l : Fin n) :
    |(k l : ℝ)| ≤ |(k (maxCoord k hn) : ℝ)| := by
  have hle : (k l).natAbs ≤ (k (maxCoord k hn)).natAbs := by
    rw [natAbs_maxCoord]
    exact Finset.le_sup (f := fun i : Fin n ↦ (k i).natAbs) (Finset.mem_univ l)
  rw [← Int.cast_abs, ← Int.cast_abs, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
  exact_mod_cast hle

/-- Negating `k` preserves the canonical maximizing coordinate `maxCoord`. -/
@[simp]
theorem maxCoord_neg (k : Fin n → ℤ) (hn : 0 < n) :
    maxCoord (-k) hn = maxCoord k hn := by
  simp only [maxCoord_def, Pi.neg_apply, Int.natAbs_neg]

/-- If `k ≠ 0`, then the maximizing coordinate `k (maxCoord k hn)` is nonzero. -/
theorem maxCoord_apply_ne_zero {k : Fin n → ℤ} (hk : k ≠ 0) (hn : 0 < n) :
    k (maxCoord k hn) ≠ 0 := by
  have ⟨l, hl⟩ : ∃ l : Fin n, k l ≠ 0 := by
    by_contra h
    push Not at h
    exact hk (funext h)
  have hpos : 0 < (k (maxCoord k hn)).natAbs := by
    rw [natAbs_maxCoord]
    exact lt_of_lt_of_le (Int.natAbs_pos.2 hl)
      (Finset.le_sup (f := fun i : Fin n ↦ (k i).natAbs) (Finset.mem_univ l))
  exact Int.natAbs_pos.1 hpos

/-- If `k ≠ 0`, then `0 < maxCoordAbs k hn`. -/
theorem maxCoordAbs_pos {k : Fin n → ℤ} (hk : k ≠ 0) (hn : 0 < n) :
    0 < maxCoordAbs k hn :=
  Int.natAbs_pos.2 (maxCoord_apply_ne_zero hk hn)

/-- For `k ≠ 0`, `1 ≤ |k (maxCoord k hn)|` in `ℝ`. -/
theorem one_le_abs_maxCoord {k : Fin n → ℤ} (hk : k ≠ 0) (hn : 0 < n) :
    (1 : ℝ) ≤ |(k (maxCoord k hn) : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |k (maxCoord k hn)| := Int.one_le_abs (maxCoord_apply_ne_zero hk hn)
  exact_mod_cast h1

/-- Euclidean norm bound `‖EuclideanSpace.intPoint k‖ ≤ √n * |k (maxCoord k hn)|`. -/
theorem norm_intPoint_le_sqrt_mul_abs_maxCoord (k : Fin n → ℤ) (hn : 0 < n) :
    ‖EuclideanSpace.intPoint k‖ ≤ Real.sqrt n * |(k (maxCoord k hn) : ℝ)| := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin n, ‖EuclideanSpace.intPoint k i‖ ^ 2 ≤
      (n : ℝ) * |(k (maxCoord k hn) : ℝ)| ^ 2 := by
    calc ∑ i : Fin n, ‖EuclideanSpace.intPoint k i‖ ^ 2
        ≤ ∑ _i : Fin n, |(k (maxCoord k hn) : ℝ)| ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          simpa [EuclideanSpace.intPoint_apply, Real.norm_eq_abs] using
            pow_le_pow_left₀ (abs_nonneg _) (abs_le_abs_maxCoord k hn i) 2
      _ = (n : ℝ) * |(k (maxCoord k hn) : ℝ)| ^ 2 := by simp
  calc √(∑ i : Fin n, ‖EuclideanSpace.intPoint k i‖ ^ 2)
      ≤ √((n : ℝ) * |(k (maxCoord k hn) : ℝ)| ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt n * |(k (maxCoord k hn) : ℝ)| := by
      rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (abs_nonneg _)]

end MaxCoord

section RadialIntegrals

variable {n : ℕ}

private lemma nontrivial_euclideanSpace_of_pos (hn : 0 < n) :
    Nontrivial (EuclideanSpace ℝ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (R := ℝ) (by simpa [finrank_euclideanSpace_fin] using hn)

/-- Spherical-coordinate volume constant `n * vol(B(0, 1))` on `ℝⁿ`. -/
def sphereAreaConst (n : ℕ) : ℝ :=
  (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)

theorem sphereAreaConst_def (n : ℕ) :
    sphereAreaConst n = (n : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1) := by
  rfl

theorem sphereAreaConst_nonneg (n : ℕ) : 0 ≤ sphereAreaConst n := by
  rw [sphereAreaConst_def]
  positivity

/-- Radial integrability of `‖x‖ ^ α` over the closed unit ball `{‖x‖ ≤ 1}` when `-n < α`. -/
theorem integrableOn_closedBall_norm_rpow (hn : 0 < n) {α : ℝ} (hα : -(n : ℝ) < α) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α) (Metric.closedBall 0 1) volume := by
  have hd : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    exact hn
  have hα' : -α < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [finrank_euclideanSpace_fin]
    linarith
  have hball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α)
      (Metric.ball 0 2) volume := by
    refine MeasureTheory.integrableOn_ball_of_norm_le_rpow (C := (1 : ℝ)) hd hα' ?_ ?_
    · refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg x) _), one_mul, neg_neg]
    · exact (continuous_norm.aemeasurable.pow_const α).aestronglyMeasurable
  exact hball.mono_set (Metric.closedBall_subset_ball (by norm_num))

/-- Radial integrability of `‖x‖ ^ α` on `{x | c < ‖x‖}` for `c > 0` and `α < -n`. -/
theorem integrableOn_exterior_norm_rpow (hn : 0 < n) {c α : ℝ} (hc : 0 < c) (hα : α < -(n : ℝ)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ α)
      {x : EuclideanSpace ℝ (Fin n) | c < ‖x‖} volume := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | c < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [← integrable_indicator_iff hmeas]
  have hind : ({y : EuclideanSpace ℝ (Fin n) | c < ‖y‖}).indicator (fun y ↦ ‖y‖ ^ α) =
      fun x ↦ (Set.Ioi c).indicator (fun r : ℝ ↦ r ^ α) ‖x‖ := by
    funext x
    by_cases hx : c < ‖x‖ <;> simp [Set.indicator, hx]
  rw [hind, MeasureTheory.integrable_fun_norm_addHaar (μ := volume)]
  have hcongr : IntegrableOn (fun r : ℝ ↦ (Set.Ioi c).indicator (fun t ↦ t ^ (α + (n : ℝ) - 1)) r)
      (Set.Ioi 0) volume := by
    have hint := integrableOn_Ioi_rpow_of_lt (by linarith : α + (n : ℝ) - 1 < -1) hc
    rw [← integrable_indicator_iff measurableSet_Ioi] at hint
    exact hint.integrableOn
  refine hcongr.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  have hrpos : 0 < r := hr
  by_cases hrc : c < r
  · simp only [Set.mem_Ioi, hrc, Set.indicator_of_mem, smul_eq_mul, finrank_euclideanSpace_fin]
    rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add hrpos, Nat.cast_sub hn]
    congr 1
    push_cast
    ring
  · simp [Set.mem_Ioi, hrc]

/-- Explicit value of `∫_{c < ‖x‖} ‖x‖ ^ α dx` for `c > 0` and `α < -n`. -/
theorem setIntegral_exterior_norm_rpow (hn : 0 < n) {c α : ℝ} (hc : 0 < c) (hα : α < -(n : ℝ)) :
    ∫ x in {x : EuclideanSpace ℝ (Fin n) | c < ‖x‖}, ‖x‖ ^ α =
      sphereAreaConst n * (c ^ (α + n) / (-(α + n))) := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos hn
  have hmeas : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | c < ‖x‖} :=
    (isOpen_lt continuous_const continuous_norm).measurableSet
  rw [← integral_indicator hmeas]
  have hind : ({y : EuclideanSpace ℝ (Fin n) | c < ‖y‖}).indicator (fun y ↦ ‖y‖ ^ α) =
      fun x ↦ (Set.Ioi c).indicator (fun r : ℝ ↦ r ^ α) ‖x‖ := by
    funext x
    by_cases hx : c < ‖x‖ <;> simp [Set.indicator, hx]
  rw [hind, MeasureTheory.integral_fun_norm_addHaar (μ := volume)]
  simp only [finrank_euclideanSpace_fin, nsmul_eq_mul, smul_eq_mul]
  rw [← mul_assoc, ← sphereAreaConst_def]
  congr 1
  have hcongr :
      ∫ y in Set.Ioi (0 : ℝ), y ^ (n - 1) * (Set.Ioi c).indicator (fun r : ℝ ↦ r ^ α) y =
        ∫ y in Set.Ioi (0 : ℝ),
          (Set.Ioi c).indicator (fun r : ℝ ↦ r ^ (α + (n : ℝ) - 1)) y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hrpos : 0 < r := hr
    by_cases hrc : c < r
    · simp only [Set.mem_Ioi, hrc, Set.indicator_of_mem]
      rw [← Real.rpow_natCast r (n - 1), ← Real.rpow_add hrpos, Nat.cast_sub hn]
      congr 1
      push_cast
      ring
    · simp [Set.mem_Ioi, hrc]
  rw [hcongr, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.2 (Set.Ioi_subset_Ioi hc.le), integral_Ioi_rpow_of_lt (by linarith) hc]
  have heq : α + (n : ℝ) - 1 + 1 = α + n := by ring
  rw [heq, neg_div, div_neg]

/-- Upper bound for `∫_{a < ‖x‖ ≤ b} ‖x‖ ^ α dx` when `0 < a` and `α < -n`. -/
theorem setIntegral_annulus_norm_rpow_le (hn : 0 < n) {a b α : ℝ} (ha : 0 < a)
    (hα : α < -(n : ℝ)) :
    ∫ x in {x : EuclideanSpace ℝ (Fin n) | a < ‖x‖ ∧ ‖x‖ ≤ b}, ‖x‖ ^ α ≤
      sphereAreaConst n * (a ^ (α + n) / (-(α + n))) := by
  have hsub : {x : EuclideanSpace ℝ (Fin n) | a < ‖x‖ ∧ ‖x‖ ≤ b} ⊆
      {x : EuclideanSpace ℝ (Fin n) | a < ‖x‖} := fun _ hx ↦ hx.1
  have hint := integrableOn_exterior_norm_rpow hn ha hα
  calc ∫ x in {x : EuclideanSpace ℝ (Fin n) | a < ‖x‖ ∧ ‖x‖ ≤ b}, ‖x‖ ^ α
      ≤ ∫ x in {x : EuclideanSpace ℝ (Fin n) | a < ‖x‖}, ‖x‖ ^ α :=
        setIntegral_mono_set hint (ae_of_all _ fun x ↦ Real.rpow_nonneg (norm_nonneg x) α)
          hsub.eventuallySubset
    _ = sphereAreaConst n * (a ^ (α + n) / (-(α + n))) :=
        setIntegral_exterior_norm_rpow hn ha hα

end RadialIntegrals

section DecayAndTaylor

variable {n : ℕ}

/-- Unified decay-and-regularity condition for test functions `g : ℝⁿ → ℝ`: `g` is `C^N` and
every derivative `D^m g` (`m ≤ N`) has rapid polynomial decay `(1 + ‖x‖)^k ‖D^m g(x)‖ ≤ B`.
This holds for both compactly supported `C^N` functions and Schwartz functions `𝓢(ℝⁿ, ℝ)`. -/
structure HasPolyDecayDeriv (N : ℕ) (g : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  /-- `g` is `N`-times continuously differentiable on `ℝⁿ`. -/
  contDiff : ContDiff ℝ N g
  /-- Every Fréchet derivative of order `m ≤ N` decays faster than every polynomial. -/
  decay : ∀ (k m : ℕ), m ≤ N →
    ∃ B > 0, ∀ x : EuclideanSpace ℝ (Fin n), (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ m g x‖ ≤ B

/-- Compactly supported `C^N` functions satisfy `HasPolyDecayDeriv N`. -/
theorem HasPolyDecayDeriv.of_contDiff_hasCompactSupport {N : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cd : ContDiff ℝ N g)
    (hg_supp : HasCompactSupport g) : HasPolyDecayDeriv N g where
  contDiff := hg_cd
  decay k m hm := by
    obtain ⟨R₀, hR₀⟩ := hg_supp.isCompact.isBounded.subset_closedBall 0
    set R := max R₀ 0
    have hK : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
      isCompact_closedBall 0 R
    have hcont : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ m g x‖ :=
      ((continuous_const.add continuous_norm).pow k).mul
        (hg_cd.continuous_iteratedFDeriv (by exact_mod_cast hm)).norm
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0 + 1, by positivity, fun x ↦ ?_⟩
    by_cases hx : x ∈ tsupport g
    · have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R :=
        Metric.closedBall_subset_closedBall (le_max_left R₀ 0) (hR₀ hx)
      have h1 : (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ m g x‖ ≤ M := by
        have := hM x hmem
        rwa [Real.norm_of_nonneg (by positivity)] at this
      linarith [le_max_left M 0]
    · have hzero : iteratedFDeriv ℝ m g x = 0 :=
        Function.notMem_support.1 fun h ↦ hx (support_iteratedFDeriv_subset m h)
      rw [hzero, norm_zero, mul_zero]
      positivity

/-- Every Schwartz function `g : 𝓢(ℝⁿ, ℝ)` satisfies `HasPolyDecayDeriv N` for every `N : ℕ`. -/
theorem HasPolyDecayDeriv.of_schwartz (N : ℕ) (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) :
    HasPolyDecayDeriv N g where
  contDiff := g.smooth N
  decay k m _ := by
    have h := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, m)) le_rfl le_rfl g
    set C := (2 : ℝ) ^ k * ((Finset.Iic (k, m)).sup fun p ↦ SchwartzMap.seminorm ℝ p.1 p.2) g
    refine ⟨max C 0 + 1, by positivity, fun x ↦ ?_⟩
    have hx : (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ m g x‖ ≤ C := h x
    linarith [le_max_left C 0]

/-- Pointwise bound `|∂_j^m f(x)| ≤ ‖D^m f(x)‖` for a `C^m` function. -/
theorem abs_partialDerivPow_le_norm_iteratedFDeriv {m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ m f) (j : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    |partialDerivPow j m f x| ≤ ‖iteratedFDeriv ℝ m f x‖ := by
  have h1 := TauCeti.norm_coordinateDeriv_le (List.replicate m j) (by simpa using hf) x
  have hlen : (List.replicate m j).length = m := List.length_replicate
  rw [hlen] at h1
  simpa [partialDerivPow_def, Real.norm_eq_abs] using h1

/-- Rapid polynomial decay of coordinate partial derivatives `∂_j^m g` for `m ≤ N`. -/
theorem HasPolyDecayDeriv.exists_bound_partialDerivPow {N : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasPolyDecayDeriv N g) (j : Fin n) {m : ℕ}
    (hm : m ≤ N) (k : ℕ) :
    ∃ B > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      (1 + ‖x‖) ^ k * |partialDerivPow j m g x| ≤ B := by
  obtain ⟨B, hB, hbd⟩ := hg.decay k m hm
  refine ⟨B, hB, fun x ↦ ?_⟩
  have hle := abs_partialDerivPow_le_norm_iteratedFDeriv
    (hg.contDiff.of_le (by exact_mod_cast hm)) j x
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans (hbd x)

/-- Uniform bound on `|partialDerivPow j m g x|` for `m ≤ N`. -/
theorem HasPolyDecayDeriv.exists_uniform_bound_partialDerivPow {N : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasPolyDecayDeriv N g) (j : Fin n) {m : ℕ}
    (hm : m ≤ N) :
    ∃ B > 0, ∀ x : EuclideanSpace ℝ (Fin n), |partialDerivPow j m g x| ≤ B := by
  obtain ⟨B, hB, hbd⟩ := hg.exists_bound_partialDerivPow j hm 0
  refine ⟨B, hB, fun x ↦ by simpa using hbd x⟩

/-- Uniform bound on `‖iteratedFDeriv ℝ m g x‖` for `m ≤ N`. -/
theorem HasPolyDecayDeriv.exists_uniform_bound_iteratedFDeriv {N : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasPolyDecayDeriv N g) {m : ℕ} (hm : m ≤ N) :
    ∃ B > 0, ∀ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ m g x‖ ≤ B := by
  obtain ⟨B, hB, hbd⟩ := hg.decay 0 m hm
  refine ⟨B, hB, fun x ↦ by simpa using hbd x⟩

/-- If `g` is `C^{p+1}` and all multi-index partial derivatives of `g` of orders `1 ≤ |α|₁ ≤ p`
vanish at `0`, then `|g x - g 0| ≤ M * ‖x‖ ^ (p + 1)` whenever `‖D^{p+1} g‖ ≤ M`. -/
theorem abs_sub_zero_le_of_vanish {p : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cd : ContDiff ℝ (p + 1 : ℕ) g)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0)
    {M : ℝ} (hM : ∀ x, ‖iteratedFDeriv ℝ (p + 1) g x‖ ≤ M) (x : EuclideanSpace ℝ (Fin n)) :
    |g x - g 0| ≤ M * ‖x‖ ^ (p + 1) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (f := g) (x := 0) (y := x) (n := p)
    (fun _ _ ↦ hg_cd.contDiffAt)
  simp only [zero_add] at htaylor
  have hsum_zero :
      ∑ k ∈ Finset.range (p + 1),
        (k.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ k g 0 (fun _ ↦ x) = g 0 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k hk hk0
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hkp : k ≤ p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hkle : (k : WithTop ℕ∞) ≤ (p + 1 : ℕ) := by exact_mod_cast (hkp.trans (Nat.le_succ p))
      have hzero : iteratedFDeriv ℝ k g 0 = 0 :=
        (iteratedFDeriv_eq_zero_iff_multiPartialDeriv hkle hg_cd).1 fun α hα ↦
          hg_vanish α (hα ▸ hk1) (hα ▸ hkp)
      simp [hzero]
    · intro h0
      exact absurd (Finset.mem_range.2 (Nat.zero_lt_succ p)) h0
  rw [hsum_zero] at htaylor
  have hsub : g x - g 0 =
      (p.factorial : ℝ)⁻¹ * ∫ t in (0 : ℝ)..1,
        (1 - t) ^ p * iteratedFDeriv ℝ (p + 1) g (t • x) (fun _ ↦ x) := by
    rw [htaylor]
    simp only [smul_eq_mul, add_sub_cancel_left]
  rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
  have hint_le :
      |∫ t in (0 : ℝ)..1, (1 - t) ^ p * iteratedFDeriv ℝ (p + 1) g (t • x) (fun _ ↦ x)| ≤
        M * ‖x‖ ^ (p + 1) := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t : ℝ ↦ (1 - t) ^ p * iteratedFDeriv ℝ (p + 1) g (t • x) (fun _ ↦ x))
      (C := M * ‖x‖ ^ (p + 1)) fun t ht ↦ by
        rw [Set.uIoc_of_le zero_le_one] at ht
        have ht0 : 0 ≤ 1 - t := by linarith [ht.2]
        have ht1 : 1 - t ≤ 1 := by linarith [ht.1]
        have hpow : (1 - t) ^ p ≤ 1 := pow_le_one₀ ht0 ht1
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg ht0 p)]
        have hmult : |iteratedFDeriv ℝ (p + 1) g (t • x) (fun _ ↦ x)| ≤ M * ‖x‖ ^ (p + 1) := by
          rw [← Real.norm_eq_abs]
          refine ((iteratedFDeriv ℝ (p + 1) g (t • x)).le_opNorm _).trans ?_
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_right (hM (t • x)) (pow_nonneg (norm_nonneg x) _)
        calc (1 - t) ^ p * |iteratedFDeriv ℝ (p + 1) g (t • x) (fun _ ↦ x)|
            ≤ 1 * (M * ‖x‖ ^ (p + 1)) :=
              mul_le_mul hpow hmult (abs_nonneg _) zero_le_one
          _ = M * ‖x‖ ^ (p + 1) := one_mul _
    simpa [Real.norm_eq_abs] using hnorm
  have hfac : (p.factorial : ℝ)⁻¹ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (p.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos p
    exact inv_le_one_of_one_le₀ h1
  calc (p.factorial : ℝ)⁻¹ *
          |∫ t in (0 : ℝ)..1, (1 - t) ^ p * iteratedFDeriv ℝ (p + 1) g (t • x) (fun _ ↦ x)|
      ≤ 1 * (M * ‖x‖ ^ (p + 1)) := mul_le_mul hfac hint_le (abs_nonneg _) zero_le_one
    _ = M * ‖x‖ ^ (p + 1) := one_mul _

private lemma multiPartialDeriv_partialDerivPow_eq_zero {p l : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cd : ContDiff ℝ (p + 1 : ℕ) g)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0)
    (j : Fin n) (hl1 : 1 ≤ l) (hlp : l ≤ p) (β : Fin n → ℕ) (hβ : ∑ i, β i ≤ p - l) :
    multiPartialDeriv β (partialDerivPow j l g) 0 = 0 := by
  let w : List (Fin n) := multiIndexWord β ++ List.replicate l j
  let α : Fin n → ℕ := fun i ↦ w.count i
  have hperm : w.Perm (multiIndexWord α) := by
    rw [List.perm_iff_count]
    intro i
    have hcount : (multiIndexWord α).count i = α i := by
      have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
      have hmem : i ∈ List.finRange n := List.mem_finRange i
      rw [multiIndexWord_def]
      generalize List.finRange n = lst at hnodup hmem
      induction lst with
      | nil => cases hmem
      | cons a t ih =>
        rw [List.nodup_cons] at hnodup
        rw [List.flatMap_cons, List.count_append, List.count_replicate]
        rcases List.mem_cons.1 hmem with rfl | ht
        · have hzero : (t.flatMap fun b ↦ List.replicate (α b) b).count i = 0 := by
            rw [List.count_eq_zero]
            intro hma
            rw [List.mem_flatMap] at hma
            obtain ⟨b, hb, hab⟩ := hma
            rw [List.mem_replicate] at hab
            exact hnodup.1 (hab.2 ▸ hb)
          simp [hzero]
        · have hne : a ≠ i := fun h ↦ hnodup.1 (h ▸ ht)
          simp [hne, ih hnodup.2 ht]
    rw [hcount]
  have hwlen : w.length = (∑ i, β i) + l := by simp [w, length_multiIndexWord]
  have hαsum : ∑ i, α i = (∑ i, β i) + l := by
    rw [← length_multiIndexWord α, ← hperm.length_eq, hwlen]
  have hαle : w.length ≤ p + 1 := by omega
  have hcomm : multiPartialDeriv β (partialDerivPow j l g) 0 = multiPartialDeriv α g 0 := by
    rw [multiPartialDeriv_def, partialDerivPow_def, ← TauCeti.coordinateDeriv_append,
      multiPartialDeriv_def, TauCeti.coordinateDeriv_eq_iteratedFDerivAlong,
      TauCeti.coordinateDeriv_eq_iteratedFDerivAlong]
    exact congrFun ((hperm.map _).iteratedFDerivAlong_eq hg_cd (by
      simp only [List.length_map]
      exact_mod_cast hαle)) 0
  rw [hcomm]
  exact hg_vanish α (by omega) (by omega)

/-- Combined Taylor bound: for all `0 ≤ m ≤ N`,
`|∂_j^m g(x) - δ_{0, m} g(0)| ≤ C * ‖x‖ ^ (p + 1 - m)`. -/
theorem HasPolyDecayDeriv.exists_taylor_bound_partialDerivPow {N p : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasPolyDecayDeriv N g) (hpN : p + 1 ≤ N)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0)
    (j : Fin n) {m : ℕ} (hm : m ≤ N) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin n),
      |partialDerivPow j m g x - if m = 0 then g 0 else 0| ≤ C * ‖x‖ ^ (p + 1 - m) := by
  by_cases hm0 : m = 0
  · subst hm0
    obtain ⟨M, hMpos, hM⟩ := hg.exists_uniform_bound_iteratedFDeriv hpN
    refine ⟨M, hMpos, fun x ↦ ?_⟩
    simpa [partialDerivPow_zero] using
      abs_sub_zero_le_of_vanish (hg.contDiff.of_le (by exact_mod_cast hpN)) hg_vanish hM x
  · by_cases hmp : m ≤ p
    · let gm : EuclideanSpace ℝ (Fin n) → ℝ := partialDerivPow j m g
      have hgm_cd : ContDiff ℝ ((p - m) + 1 : ℕ) gm := by
        refine contDiff_partialDerivPow hg.contDiff j m ?_
        have hsum : (p - m) + 1 + m ≤ N := by omega
        exact_mod_cast hsum
      have hgm0 : gm 0 = 0 := by
        have h0 := multiPartialDeriv_partialDerivPow_eq_zero
          (hg.contDiff.of_le (by exact_mod_cast hpN)) hg_vanish j (Nat.pos_of_ne_zero hm0) hmp
          0 (by simp)
        simpa [gm] using h0
      have hgm_vanish : ∀ β : Fin n → ℕ, 1 ≤ ∑ i, β i → ∑ i, β i ≤ p - m →
          multiPartialDeriv β gm 0 = 0 := fun β _ hβ ↦
        multiPartialDeriv_partialDerivPow_eq_zero
          (hg.contDiff.of_le (by exact_mod_cast hpN)) hg_vanish j (Nat.pos_of_ne_zero hm0) hmp β hβ
      obtain ⟨M, hMpos, hM⟩ := hg.exists_uniform_bound_iteratedFDeriv hpN
      set C := (Fintype.card (Fin ((p - m) + 1) → Fin n) : ℝ) * M + 1
      have hM_gm : ∀ x : EuclideanSpace ℝ (Fin n), ‖iteratedFDeriv ℝ ((p - m) + 1) gm x‖ ≤ C := by
        intro x
        refine (TauCeti.norm_iteratedFDeriv_le_sum_coordinateDeriv hgm_cd x).trans ?_
        have hterm : ∀ r : Fin ((p - m) + 1) → Fin n,
            ‖TauCeti.coordinateDeriv (List.ofFn r) gm x‖ ≤ M := fun r ↦ by
          have hlen : (List.ofFn r ++ List.replicate m j).length = p + 1 := by
            simp only [List.length_append, List.length_ofFn, List.length_replicate]
            omega
          have hcd : ContDiff ℝ (List.ofFn r ++ List.replicate m j).length g := by
            rw [hlen]
            exact hg.contDiff.of_le (by exact_mod_cast hpN)
          have heq : TauCeti.coordinateDeriv (List.ofFn r) gm x =
              TauCeti.coordinateDeriv (List.ofFn r ++ List.replicate m j) g x := by
            rw [TauCeti.coordinateDeriv_append, ← partialDerivPow_def]
          rw [heq]
          refine (TauCeti.norm_coordinateDeriv_le _ hcd x).trans ?_
          rw [hlen]
          exact hM x
        calc ∑ r : Fin ((p - m) + 1) → Fin n, ‖TauCeti.coordinateDeriv (List.ofFn r) gm x‖
            ≤ ∑ _r : Fin ((p - m) + 1) → Fin n, M := Finset.sum_le_sum fun r _ ↦ hterm r
          _ = (Fintype.card (Fin ((p - m) + 1) → Fin n) : ℝ) * M := by simp
          _ ≤ C := by linarith
      refine ⟨C, by positivity, fun x ↦ ?_⟩
      have hbound := abs_sub_zero_le_of_vanish hgm_cd hgm_vanish hM_gm x
      have hexp : (p - m) + 1 = p + 1 - m := by omega
      simpa [gm, hm0, hgm0, hexp] using hbound
    · obtain ⟨B, hBpos, hB⟩ := hg.exists_uniform_bound_partialDerivPow j hm
      refine ⟨B, hBpos, fun x ↦ ?_⟩
      have hexp : p + 1 - m = 0 := by omega
      simpa [hm0, hexp] using hB x

end DecayAndTaylor

section IntegrabilityAndCutoff

variable {n : ℕ}

/-- Pointwise rapid decay bound for `g · s · x^ξ` on `ℝⁿ \ {0}`:
`|g(x) s(x) x^ξ| ≤ C * ‖x‖ ^ (s.δ - (2 * n + 1))`. -/
private lemma exists_decay_mul_kernel_monomial {N : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : HasPolyDecayDeriv N g) (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 →
      |g x * s x * monomial ξ x| ≤ C * ‖x‖ ^ (s.δ - (2 * (n : ℝ) + 1)) := by
  let d : ℕ := (∑ i : Fin n, ξ i) + n + 1
  obtain ⟨B, hBpos, hB⟩ := hg.decay d 0 (Nat.zero_le N)
  obtain ⟨Ms, hMs0, hMs⟩ := s.exists_norm_le
  refine ⟨B * Ms + 1, by positivity, fun x hx0 ↦ ?_⟩
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hgx : |g x| ≤ B * ‖x‖ ^ (-(d : ℝ)) := by
    have h1 : (1 + ‖x‖) ^ d * |g x| ≤ B := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hB x
    have h2 : ‖x‖ ^ d ≤ (1 + ‖x‖) ^ d := pow_le_pow_left₀ (norm_nonneg x) (by linarith) d
    have hpos : 0 < ‖x‖ ^ d := pow_pos hnx d
    rw [Real.rpow_neg hnx.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ hpos]
    calc |g x| * ‖x‖ ^ d = ‖x‖ ^ d * |g x| := mul_comm _ _
      _ ≤ (1 + ‖x‖) ^ d * |g x| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ ≤ B := h1
  rw [abs_mul, abs_mul]
  calc |g x| * |s x| * |monomial ξ x|
      ≤ (B * ‖x‖ ^ (-(d : ℝ))) * (Ms * ‖x‖ ^ (s.δ - n)) * ‖x‖ ^ (∑ i : Fin n, ξ i) := by
        gcongr
        · exact hMs x hx0
        · exact abs_monomial_le ξ x
    _ = (B * Ms) * ‖x‖ ^ (s.δ - (2 * (n : ℝ) + 1)) := by
        rw [← Real.rpow_natCast ‖x‖ (∑ i : Fin n, ξ i)]
        calc (B * ‖x‖ ^ (-(d : ℝ))) * (Ms * ‖x‖ ^ (s.δ - n)) *
              ‖x‖ ^ ((∑ i : Fin n, ξ i : ℕ) : ℝ)
            = (B * Ms) * (‖x‖ ^ (-(d : ℝ)) * ‖x‖ ^ (s.δ - n) *
                ‖x‖ ^ ((∑ i : Fin n, ξ i : ℕ) : ℝ)) := by ring
          _ = (B * Ms) * ‖x‖ ^ (s.δ - (2 * (n : ℝ) + 1)) := by
              rw [← Real.rpow_add hnx, ← Real.rpow_add hnx]
              congr 2
              simp only [d, Nat.cast_add, Nat.cast_one]
              ring
    _ ≤ (B * Ms + 1) * ‖x‖ ^ (s.δ - (2 * (n : ℝ) + 1)) := by
        gcongr
        linarith

/-- A weakly singular kernel times a monomial times a rapidly decaying `C^N` function is integrable
on `ℝⁿ`. -/
theorem HasPolyDecayDeriv.integrable_mul_kernel_monomial {N : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasPolyDecayDeriv N g)
    (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) :
    Integrable (fun x ↦ g x * s x * monomial ξ x) volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ g x * s x * monomial ξ x) volume :=
    (hg.contDiff.continuous.aestronglyMeasurable.mul s.aestronglyMeasurable).mul
      (contDiff_monomial ξ).continuous.aestronglyMeasurable
  obtain ⟨M₀, _, hM₀⟩ := hg.exists_uniform_bound_partialDerivPow ⟨0, s.n_pos⟩ (Nat.zero_le N)
  have hball : IntegrableOn (fun x ↦ g x * s x * monomial ξ x) (Metric.ball 0 2) volume := by
    refine ((s.integrableOn_ball_mul_monomial ξ 2).norm.const_mul M₀).mono' hmeas.restrict ?_
    refine ae_of_all _ fun x ↦ ?_
    rw [show g x * s x * monomial ξ x = g x * (s x * monomial ξ x) by ring, norm_mul,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by simpa [partialDerivPow_zero] using hM₀ x) (norm_nonneg _)
  obtain ⟨C, _, hC⟩ := exists_decay_mul_kernel_monomial hg s ξ
  have hext : IntegrableOn (fun x ↦ g x * s x * monomial ξ x)
      {x : EuclideanSpace ℝ (Fin n) | 1 < ‖x‖} volume := by
    have hdom := (integrableOn_exterior_norm_rpow s.n_pos zero_lt_one
      (α := s.δ - (2 * (n : ℝ) + 1)) (by linarith [s.hδ_lt])).const_mul C
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem (isOpen_lt continuous_const continuous_norm).measurableSet] with
      x hx
    rw [Real.norm_eq_abs]
    exact hC x (norm_pos_iff.1 (zero_lt_one.trans hx))
  have hunion : (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 2) ∪
      {x : EuclideanSpace ℝ (Fin n) | 1 < ‖x‖} = Set.univ := by
    ext x
    simp only [Set.mem_union, Metric.mem_ball, dist_zero_right, Set.mem_ofPred_eq, Set.mem_univ,
      iff_true]
    by_cases h : ‖x‖ < 2
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rw [← integrableOn_univ, ← hunion]
  exact hball.union hext

/-- Integrability of `g · s · x^ξ` for compactly supported `C^N` functions `g`. -/
theorem integrable_mul_kernel_monomial_compact {N : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cd : ContDiff ℝ N g) (hg_supp : HasCompactSupport g)
    (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) :
    Integrable (fun x ↦ g x * s x * monomial ξ x) volume :=
  (HasPolyDecayDeriv.of_contDiff_hasCompactSupport hg_cd hg_supp).integrable_mul_kernel_monomial s ξ

/-- Integrability of `g · s · x^ξ` for Schwartz functions `g ∈ 𝓢(ℝⁿ, ℝ)`. -/
theorem integrable_mul_kernel_monomial_schwartz (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) :
    Integrable (fun x ↦ g x * s x * monomial ξ x) volume :=
  (HasPolyDecayDeriv.of_schwartz 0 g).integrable_mul_kernel_monomial s ξ

/-- Integrability of the cutoff pieces `g · s · x^ξ · Ψ(·/h)` and `g · s · x^ξ · (1 - Ψ(·/h))`. -/
theorem HasPolyDecayDeriv.integrable_mul_cutoff_pieces {N : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasPolyDecayDeriv N g)
    (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) {h : ℝ} :
    Integrable (fun x ↦ g x * s x * monomial ξ x * radialCutoff n (h⁻¹ • x)) volume ∧
    Integrable (fun x ↦ g x * s x * monomial ξ x * (1 - radialCutoff n (h⁻¹ • x))) volume := by
  have hbase := hg.integrable_mul_kernel_monomial s ξ
  have hcontΨ : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ radialCutoff n (h⁻¹ • x) :=
    (contDiff_radialCutoff n).continuous.comp (continuous_const_smul h⁻¹)
  constructor
  · refine hbase.norm.mono'
      (hbase.aestronglyMeasurable.mul hcontΨ.aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    have hmem := radialCutoff_mem_Icc (h⁻¹ • x)
    rw [norm_mul, Real.norm_of_nonneg hmem.1]
    exact mul_le_of_le_one_right (norm_nonneg _) hmem.2
  · refine hbase.norm.mono'
      (hbase.aestronglyMeasurable.mul (continuous_const.sub hcontΨ).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    have hmem := radialCutoff_mem_Icc (h⁻¹ • x)
    rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.2 hmem.2)]
    exact mul_le_of_le_one_right (norm_nonneg _) (by linarith [hmem.1])

/-- Summability of the punctured trapezoidal series for rapidly decaying `g`. -/
theorem HasPolyDecayDeriv.summable_puncturedTrapezoidal {N : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasPolyDecayDeriv N g)
    (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) {h : ℝ} (hh : 0 < h) :
    Summable fun β : {β : Fin n → ℤ // β ≠ 0} ↦
      g (h • EuclideanSpace.intPoint β.1) * s (h • EuclideanSpace.intPoint β.1) *
        monomial ξ (h • EuclideanSpace.intPoint β.1) := by
  obtain ⟨C, _, hC⟩ := exists_decay_mul_kernel_monomial hg s ξ
  have hlat := EuclideanSpace.summable_norm_rpow_neg_compl_zero n
    (ν := (n : ℝ) + 1 - s.δ) (by linarith [s.hδ_lt])
  refine Summable.of_norm_bounded (hlat.mul_left (C * h ^ (s.δ - (2 * (n : ℝ) + 1)))) fun β ↦ ?_
  have hβ0 : h • EuclideanSpace.intPoint β.1 ≠ 0 := smul_ne_zero hh.ne' (by simp [β.2])
  rw [Real.norm_eq_abs]
  refine (hC _ hβ0).trans_eq ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh, Real.mul_rpow hh.le (norm_nonneg _)]
  have hexp : s.δ - (2 * (n : ℝ) + 1) = -((n : ℝ) + ((n : ℝ) + 1 - s.δ)) := by ring
  rw [hexp]
  ring

/-- Summability of the punctured trapezoidal series for compactly supported `C^N` functions. -/
theorem summable_puncturedTrapezoidal_compact {N : ℕ} {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_cd : ContDiff ℝ N g) (hg_supp : HasCompactSupport g)
    (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) {h : ℝ} (hh : 0 < h) :
    Summable fun β : {β : Fin n → ℤ // β ≠ 0} ↦
      g (h • EuclideanSpace.intPoint β.1) * s (h • EuclideanSpace.intPoint β.1) *
        monomial ξ (h • EuclideanSpace.intPoint β.1) :=
  (HasPolyDecayDeriv.of_contDiff_hasCompactSupport hg_cd hg_supp).summable_puncturedTrapezoidal
    s ξ hh

/-- Summability of the punctured trapezoidal series for Schwartz functions `g ∈ 𝓢(ℝⁿ, ℝ)`. -/
theorem summable_puncturedTrapezoidal_schwartz (g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) {h : ℝ} (hh : 0 < h) :
    Summable fun β : {β : Fin n → ℤ // β ≠ 0} ↦
      g (h • EuclideanSpace.intPoint β.1) * s (h • EuclideanSpace.intPoint β.1) *
        monomial ξ (h • EuclideanSpace.intPoint β.1) :=
  (HasPolyDecayDeriv.of_schwartz 0 g).summable_puncturedTrapezoidal s ξ hh

/-- Uniform bound on `|T_h^0[g · s · x^ξ]|` for `h ≥ 1`. -/
theorem HasPolyDecayDeriv.exists_bound_puncturedTrapezoidal_ge_one {N : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasPolyDecayDeriv N g)
    (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) :
    ∃ C > 0, ∀ h : ℝ, 1 ≤ h →
      |puncturedTrapezoidal h (fun x ↦ g x * s x * monomial ξ x)| ≤ C := by
  obtain ⟨C₀, hC₀pos, hC₀⟩ := exists_decay_mul_kernel_monomial hg s ξ
  have hlat := EuclideanSpace.summable_norm_rpow_neg_compl_zero n
    (ν := (n : ℝ) + 1 - s.δ) (by linarith [s.hδ_lt])
  set S : ℝ := ∑' β : {β : Fin n → ℤ // β ≠ 0},
    ‖EuclideanSpace.intPoint β.1‖ ^ (-((n : ℝ) + ((n : ℝ) + 1 - s.δ)))
  have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  refine ⟨C₀ * S + 1, by positivity, fun h hh1 ↦ ?_⟩
  have hh : 0 < h := lt_of_lt_of_le zero_lt_one hh1
  rw [puncturedTrapezoidal_def, abs_mul, abs_of_nonneg (pow_nonneg hh.le n)]
  have hbd : ∀ β : {β : Fin n → ℤ // β ≠ 0},
      ‖g (h • EuclideanSpace.intPoint β.1) * s (h • EuclideanSpace.intPoint β.1) *
          monomial ξ (h • EuclideanSpace.intPoint β.1)‖ ≤
        C₀ * h ^ (s.δ - (2 * (n : ℝ) + 1)) *
          ‖EuclideanSpace.intPoint β.1‖ ^ (-((n : ℝ) + ((n : ℝ) + 1 - s.δ))) := fun β ↦ by
    have hβ0 : h • EuclideanSpace.intPoint β.1 ≠ 0 := smul_ne_zero hh.ne' (by simp [β.2])
    rw [Real.norm_eq_abs]
    refine (hC₀ _ hβ0).trans_eq ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh, Real.mul_rpow hh.le (norm_nonneg _)]
    have hexp : s.δ - (2 * (n : ℝ) + 1) = -((n : ℝ) + ((n : ℝ) + 1 - s.δ)) := by ring
    rw [hexp]
    ring
  have hmaj := hlat.mul_left (C₀ * h ^ (s.δ - (2 * (n : ℝ) + 1)))
  have hnorm_sum : Summable fun β : {β : Fin n → ℤ // β ≠ 0} ↦
      ‖g (h • EuclideanSpace.intPoint β.1) * s (h • EuclideanSpace.intPoint β.1) *
          monomial ξ (h • EuclideanSpace.intPoint β.1)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hmaj
  have hsum_norm :
      |∑' β : {β : Fin n → ℤ // β ≠ 0},
          g (h • EuclideanSpace.intPoint β.1) * s (h • EuclideanSpace.intPoint β.1) *
            monomial ξ (h • EuclideanSpace.intPoint β.1)| ≤
        C₀ * h ^ (s.δ - (2 * (n : ℝ) + 1)) * S := by
    calc |∑' β : {β : Fin n → ℤ // β ≠ 0},
            g (h • EuclideanSpace.intPoint β.1) * s (h • EuclideanSpace.intPoint β.1) *
              monomial ξ (h • EuclideanSpace.intPoint β.1)|
        = ‖∑' β : {β : Fin n → ℤ // β ≠ 0},
            g (h • EuclideanSpace.intPoint β.1) * s (h • EuclideanSpace.intPoint β.1) *
              monomial ξ (h • EuclideanSpace.intPoint β.1)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∑' β : {β : Fin n → ℤ // β ≠ 0},
            ‖g (h • EuclideanSpace.intPoint β.1) * s (h • EuclideanSpace.intPoint β.1) *
                monomial ξ (h • EuclideanSpace.intPoint β.1)‖ :=
          norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' β : {β : Fin n → ℤ // β ≠ 0},
            C₀ * h ^ (s.δ - (2 * (n : ℝ) + 1)) *
              ‖EuclideanSpace.intPoint β.1‖ ^ (-((n : ℝ) + ((n : ℝ) + 1 - s.δ))) :=
          hnorm_sum.tsum_le_tsum hbd hmaj
      _ = C₀ * h ^ (s.δ - (2 * (n : ℝ) + 1)) * S := tsum_mul_left
  have hpow : h ^ n * h ^ (s.δ - (2 * (n : ℝ) + 1)) ≤ 1 := by
    rw [← Real.rpow_natCast h n, ← Real.rpow_add hh]
    exact Real.rpow_le_one_of_one_le_of_nonpos hh1 (by linarith [s.hδ_lt])
  calc h ^ n * |∑' β : {β : Fin n → ℤ // β ≠ 0},
          g (h • EuclideanSpace.intPoint β.1) * s (h • EuclideanSpace.intPoint β.1) *
            monomial ξ (h • EuclideanSpace.intPoint β.1)|
      ≤ h ^ n * (C₀ * h ^ (s.δ - (2 * (n : ℝ) + 1)) * S) :=
        mul_le_mul_of_nonneg_left hsum_norm (pow_nonneg hh.le n)
    _ = C₀ * (h ^ n * h ^ (s.δ - (2 * (n : ℝ) + 1))) * S := by ring
    _ ≤ C₀ * 1 * S := by gcongr
    _ ≤ C₀ * S + 1 := by linarith

/-- First quadrature limit constant `c₁(ξ) = ∫_{‖x‖ ≤ 1} s(x) * x^ξ * (1 - Ψ(x)) dx`. -/
def quadratureConst1 (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) : ℝ :=
  ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
    s x * monomial ξ x * (1 - radialCutoff n x)

theorem quadratureConst1_def (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) :
    quadratureConst1 s ξ =
      ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        s x * monomial ξ x * (1 - radialCutoff n x) := by
  rfl

/-- First-part cutoff-ball integral estimate:
`|∫ g(x) s_ξ(x) (1 - Ψ(x/h)) dx - g(0) h^(|ξ|₁ + δ) c₁(ξ)| ≤ C * h^(p + 1 + δ + |ξ|₁)` for all
`h > 0`. -/
theorem HasPolyDecayDeriv.exists_cutoff_ball_estimate {N p : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : HasPolyDecayDeriv N g) (hpN : p + 1 ≤ N)
    (hg_vanish : ∀ α : Fin n → ℕ, 1 ≤ ∑ i, α i → ∑ i, α i ≤ p → multiPartialDeriv α g 0 = 0)
    (s : WeaklySingularKernel n) (ξ : Fin n → ℕ) :
    ∃ C > 0, ∀ h : ℝ, 0 < h →
      |(∫ x, g x * s x * monomial ξ x * (1 - radialCutoff n (h⁻¹ • x))) -
          g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * quadratureConst1 s ξ| ≤
        C * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := by
  obtain ⟨M, hMpos, hM⟩ := hg.exists_uniform_bound_iteratedFDeriv hpN
  obtain ⟨Ms, hMs0, hMs⟩ := s.exists_norm_le
  have hp_nonneg : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have hξ_nonneg : (0 : ℝ) ≤ ((∑ i : Fin n, ξ i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hint_ball : IntegrableOn (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x‖ ^ ((p : ℝ) + 1 + (∑ i : Fin n, ξ i : ℕ) + s.δ - n)) (Metric.closedBall 0 1) volume :=
    integrableOn_closedBall_norm_rpow s.n_pos (by linarith [s.hδ_pos, hp_nonneg, hξ_nonneg])
  set I₀ : ℝ := ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
    ‖x‖ ^ ((p : ℝ) + 1 + (∑ i : Fin n, ξ i : ℕ) + s.δ - n)
  have hI₀ : 0 ≤ I₀ := setIntegral_nonneg measurableSet_closedBall fun x _ ↦
    Real.rpow_nonneg (norm_nonneg x) _
  refine ⟨M * Ms * I₀ + 1, by positivity, fun h hh ↦ ?_⟩
  have hcov :
      (∫ x, g x * s x * monomial ξ x * (1 - radialCutoff n (h⁻¹ • x))) =
        h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) *
          ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
            g (h • y) * s y * monomial ξ y * (1 - radialCutoff n y) := by
    have hsmul := Measure.integral_comp_smul_of_nonneg
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (fun x ↦ g x * s x * monomial ξ x * (1 - radialCutoff n (h⁻¹ • x))) h (hR := hh.le)
    rw [finrank_euclideanSpace_fin, smul_eq_mul] at hsmul
    have h1 :
        (∫ x, g x * s x * monomial ξ x * (1 - radialCutoff n (h⁻¹ • x))) =
          h ^ n * ∫ y, g (h • y) * s (h • y) * monomial ξ (h • y) *
            (1 - radialCutoff n (h⁻¹ • (h • y))) := by
      have hne : h ^ n ≠ 0 := pow_ne_zero n hh.ne'
      field_simp [hne] at hsmul ⊢
      linarith
    rw [h1]
    have h0 : volume ({0} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
      have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos s.n_pos
      exact MeasureTheory.measure_singleton 0
    have hae : (fun y : EuclideanSpace ℝ (Fin n) ↦
          g (h • y) * s (h • y) * monomial ξ (h • y) *
            (1 - radialCutoff n (h⁻¹ • (h • y)))) =ᵐ[volume]
        fun y ↦ h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ - n) *
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).indicator
            (fun z ↦ g (h • z) * s z * monomial ξ z * (1 - radialCutoff n z)) y := by
      filter_upwards [compl_mem_ae_iff.2 h0] with y hy
      have hy0 : y ≠ 0 := Set.mem_compl_singleton_iff.1 hy
      rw [smul_smul, inv_mul_cancel₀ hh.ne', one_smul, s.dilation hy0 hh, monomial_smul]
      by_cases hymem : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1
      · rw [Set.indicator_of_mem hymem, ← Real.rpow_natCast h (∑ i : Fin n, ξ i)]
        have hexp : h ^ (s.δ - n) * h ^ ((∑ i : Fin n, ξ i : ℕ) : ℝ) =
            h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ - n) := by
          rw [← Real.rpow_add hh]
          congr 1
          ring
        calc g (h • y) * (h ^ (s.δ - n) * s y) *
              (h ^ ((∑ i : Fin n, ξ i : ℕ) : ℝ) * monomial ξ y) * (1 - radialCutoff n y)
            = (h ^ (s.δ - n) * h ^ ((∑ i : Fin n, ξ i : ℕ) : ℝ)) *
                (g (h • y) * s y * monomial ξ y * (1 - radialCutoff n y)) := by ring
          _ = h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ - n) *
                (g (h • y) * s y * monomial ξ y * (1 - radialCutoff n y)) := by rw [hexp]
      · rw [Set.indicator_of_notMem hymem, mul_zero]
        have hgt : 1 ≤ ‖y‖ := by
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at hymem
          exact hymem.le
        rw [radialCutoff_eq_one_of_one_le_norm hgt, sub_self, mul_zero]
    rw [integral_congr_ae hae, integral_const_mul, integral_indicator measurableSet_closedBall,
      ← mul_assoc]
    congr 1
    rw [← Real.rpow_natCast h n, ← Real.rpow_add hh]
    congr 1
    ring
  rw [hcov, quadratureConst1_def]
  have hint1 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      g (h • y) * s y * monomial ξ y * (1 - radialCutoff n y)) (Metric.closedBall 0 1) volume := by
    obtain ⟨B0, hB0_pos, hB0⟩ :=
      hg.exists_uniform_bound_partialDerivPow ⟨0, s.n_pos⟩ (Nat.zero_le N)
    refine (((s.integrableOn_ball_mul_monomial ξ 2).mono_set
      (Metric.closedBall_subset_ball (by norm_num))).norm.const_mul B0).mono' ?_ ?_
    · exact (((hg.contDiff.continuous.comp (continuous_const_smul h)).aestronglyMeasurable.mul
        s.aestronglyMeasurable).mul (contDiff_monomial ξ).continuous.aestronglyMeasurable).mul
        (continuous_const.sub (contDiff_radialCutoff n).continuous).aestronglyMeasurable |>.restrict
    · refine ae_of_all _ fun y ↦ ?_
      have hmem := radialCutoff_mem_Icc y
      have hgy : |g (h • y)| ≤ B0 := by simpa [partialDerivPow_zero] using hB0 (h • y)
      have hcut_nn : 0 ≤ 1 - radialCutoff n y := sub_nonneg.2 hmem.2
      have hcut_le : 1 - radialCutoff n y ≤ 1 := by linarith [hmem.1]
      rw [show g (h • y) * s y * monomial ξ y * (1 - radialCutoff n y) =
          g (h • y) * (s y * monomial ξ y) * (1 - radialCutoff n y) by ring, norm_mul, norm_mul,
        Real.norm_eq_abs, Real.norm_of_nonneg hcut_nn]
      calc |g (h • y)| * ‖s y * monomial ξ y‖ * (1 - radialCutoff n y)
          ≤ B0 * ‖s y * monomial ξ y‖ * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right hgy (norm_nonneg _)) hcut_le hcut_nn
              (mul_nonneg hB0_pos.le (norm_nonneg _))
        _ = B0 * ‖s y * monomial ξ y‖ := mul_one _
  have hint2 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
      g 0 * (s y * monomial ξ y * (1 - radialCutoff n y))) (Metric.closedBall 0 1) volume := by
    refine (((s.integrableOn_ball_mul_monomial ξ 2).mono_set
      (Metric.closedBall_subset_ball (by norm_num))).norm.const_mul |g 0|).mono' ?_ ?_
    · exact (aestronglyMeasurable_const.mul
        ((s.aestronglyMeasurable.mul (contDiff_monomial ξ).continuous.aestronglyMeasurable).mul
          (continuous_const.sub
            (contDiff_radialCutoff n).continuous).aestronglyMeasurable)).restrict
    · refine ae_of_all _ fun y ↦ ?_
      have hmem := radialCutoff_mem_Icc y
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.2 hmem.2)]
      calc |g 0| * (‖s y * monomial ξ y‖ * (1 - radialCutoff n y))
          ≤ |g 0| * (‖s y * monomial ξ y‖ * 1) := by
            gcongr
            linarith [hmem.1]
        _ = |g 0| * ‖s y * monomial ξ y‖ := by ring
  have hdiff :
      h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) *
          (∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
            g (h • y) * s y * monomial ξ y * (1 - radialCutoff n y)) -
        g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) *
          (∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
            s y * monomial ξ y * (1 - radialCutoff n y)) =
      h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) *
        ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          (g (h • y) - g 0) * s y * monomial ξ y * (1 - radialCutoff n y) := by
    have hmul : g 0 * (∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
        s y * monomial ξ y * (1 - radialCutoff n y)) =
        ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          g 0 * (s y * monomial ξ y * (1 - radialCutoff n y)) :=
      (integral_const_mul _ _).symm
    calc h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) *
            (∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
              g (h • y) * s y * monomial ξ y * (1 - radialCutoff n y)) -
          g 0 * h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) *
            (∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
              s y * monomial ξ y * (1 - radialCutoff n y))
        = h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) *
            ((∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
              g (h • y) * s y * monomial ξ y * (1 - radialCutoff n y)) -
            (∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
              g 0 * (s y * monomial ξ y * (1 - radialCutoff n y)))) := by
          rw [← hmul]; ring
      _ = h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) *
            ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
              (g (h • y) - g 0) * s y * monomial ξ y * (1 - radialCutoff n y) := by
          rw [← integral_sub hint1 hint2]
          congr 2 with y
          ring
  rw [hdiff, abs_mul, abs_of_nonneg (Real.rpow_nonneg hh.le _)]
  have hint_bound :
      |∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
          (g (h • y) - g 0) * s y * monomial ξ y * (1 - radialCutoff n y)| ≤
        M * Ms * h ^ (p + 1) * I₀ := by
    have hdom : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦
        (M * Ms * h ^ (p + 1)) * ‖y‖ ^ ((p : ℝ) + 1 + (∑ i : Fin n, ξ i : ℕ) + s.δ - n))
        (Metric.closedBall 0 1) volume := hint_ball.const_mul _
    have h0 : volume ({0} : Set (EuclideanSpace ℝ (Fin n))) = 0 := by
      have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace_of_pos s.n_pos
      exact MeasureTheory.measure_singleton 0
    have hpw : ∀ᵐ y ∂volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1),
        ‖(g (h • y) - g 0) * s y * monomial ξ y * (1 - radialCutoff n y)‖ ≤
          (M * Ms * h ^ (p + 1)) * ‖y‖ ^ ((p : ℝ) + 1 + (∑ i : Fin n, ξ i : ℕ) + s.δ - n) := by
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 h0)] with y hy
      have hy0 : y ≠ 0 := Set.mem_compl_singleton_iff.1 hy
      have hny : 0 < ‖y‖ := norm_pos_iff.2 hy0
      have hmem := radialCutoff_mem_Icc y
      have hcut_nn : 0 ≤ 1 - radialCutoff n y := sub_nonneg.2 hmem.2
      have hcut_le : 1 - radialCutoff n y ≤ 1 := by linarith [hmem.1]
      have htay := abs_sub_zero_le_of_vanish (hg.contDiff.of_le (by exact_mod_cast hpN))
        hg_vanish hM (h • y)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh, mul_pow] at htay
      have hsy := hMs y hy0
      have hmon := abs_monomial_le ξ y
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hcut_nn]
      have hstep1 : |g (h • y) - g 0| * |s y| ≤
          (M * (h ^ (p + 1) * ‖y‖ ^ (p + 1))) * (Ms * ‖y‖ ^ (s.δ - n)) :=
        mul_le_mul htay hsy (abs_nonneg _) (by positivity)
      have hstep2 : |g (h • y) - g 0| * |s y| * |monomial ξ y| ≤
          (M * (h ^ (p + 1) * ‖y‖ ^ (p + 1))) * (Ms * ‖y‖ ^ (s.δ - n)) * ‖y‖ ^ (∑ i : Fin n, ξ i) :=
        mul_le_mul hstep1 hmon (abs_nonneg _) (by positivity)
      calc |g (h • y) - g 0| * |s y| * |monomial ξ y| * (1 - radialCutoff n y)
          ≤ ((M * (h ^ (p + 1) * ‖y‖ ^ (p + 1))) * (Ms * ‖y‖ ^ (s.δ - n)) *
              ‖y‖ ^ (∑ i : Fin n, ξ i)) * 1 :=
            mul_le_mul hstep2 hcut_le hcut_nn (by positivity)
        _ = (M * Ms * h ^ (p + 1)) *
              (‖y‖ ^ ((p + 1 : ℕ) : ℝ) * ‖y‖ ^ (s.δ - n) * ‖y‖ ^ ((∑ i : Fin n, ξ i : ℕ) : ℝ)) := by
            rw [Real.rpow_natCast, Real.rpow_natCast]
            ring
        _ = (M * Ms * h ^ (p + 1)) *
              ‖y‖ ^ ((p : ℝ) + 1 + (∑ i : Fin n, ξ i : ℕ) + s.δ - n) := by
            rw [← Real.rpow_add hny, ← Real.rpow_add hny]
            congr 2
            push_cast
            ring
    have hnorm := MeasureTheory.norm_integral_le_of_norm_le hdom hpw
    rw [Real.norm_eq_abs, integral_const_mul] at hnorm
    exact hnorm
  calc h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) *
          |∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1,
            (g (h • y) - g 0) * s y * monomial ξ y * (1 - radialCutoff n y)|
      ≤ h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * (M * Ms * h ^ (p + 1) * I₀) :=
        mul_le_mul_of_nonneg_left hint_bound (Real.rpow_nonneg hh.le _)
    _ = (M * Ms * I₀) * (h ^ ((∑ i : Fin n, ξ i : ℕ) + s.δ) * h ^ ((p + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast]
        ring
    _ = (M * Ms * I₀) * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := by
        rw [← Real.rpow_add hh]
        congr 2
        push_cast
        ring
    _ ≤ (M * Ms * I₀ + 1) * h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) := by
        have hpow : 0 ≤ h ^ ((p : ℝ) + 1 + s.δ + (∑ i : Fin n, ξ i : ℕ)) :=
          Real.rpow_nonneg hh.le _
        nlinarith

end IntegrabilityAndCutoff

end Papers.arxiv_2208_09753

end
