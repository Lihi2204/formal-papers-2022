/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Obmann, Markus Haltmeier,
   "Convergence analysis of critical point regularization with non-convex regularizers",
   arXiv:2207.14480 (v2), https://arxiv.org/abs/2207.14480, DOI:
   https://doi.org/10.1088/1361-6420/acdd8d. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Papers.arxiv_2207_14480.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Relative Subdifferentials, Basic Calculus, and Subgradient Descent (`arxiv-2207.14480`)

Formalization of Section 2 of Obmann–Haltmeier, *Convergence analysis of
critical point regularization with non-convex regularizers* (`arXiv:2207.14480`):

1. Monotonicity and constant-shift invariance of `relSubdiff` and `IsRelSubdiff`, together with
   differentiable sufficient conditions and Fermat-type critical point inclusion.
2. Concrete examples and counterexamples: quartic nonconvex potentials admitting global relative
   subgradient bounds, and `cos t + |t|` failing relative subdifferentiability of its derivative.
3. Structural properties of `relSubdiff` and `IsRelCritPoint`: finite sums, positive scaling,
   inclusion of the convex subdifferential `TauCeti.subdifferential`, convexity, weak*-closedness
   and norm-closedness, global minimizer optimality, `EReal` and `BddBelow` infimum
   characterizations, Lipschitz boundedness and weak*-compactness via Banach–Alaoglu, and
   sequential closure under weak and weak*/norm convergence.
4. Norm-boundedness of `relCritPoints` under coercivity and convergence bounds for Hilbert-space
   relative subgradient descent with square-summable, non-summable step sizes.

## Main declarations

* `Papers.arxiv_2207_14480.relSubdiff_add_const`,
  `Papers.arxiv_2207_14480.isRelSubdiff_add_const`,
  `Papers.arxiv_2207_14480.relSubdiff_mono`, `Papers.arxiv_2207_14480.isRelSubdiff_mono`.
* `Papers.arxiv_2207_14480.hasFDerivAt_mem_relSubdiff`,
  `Papers.arxiv_2207_14480.fderiv_mem_relSubdiff`,
  `Papers.arxiv_2207_14480.isRelCritPoint_of_fderiv_eq_zero`.
* `Papers.arxiv_2207_14480.exists_bound_fderiv_mem_relSubdiff_quartic`,
  `Papers.arxiv_2207_14480.not_convexOn_quartic_of_ne`,
  `Papers.arxiv_2207_14480.not_exists_bound_cos_add_abs`.
* `Papers.arxiv_2207_14480.sum_mem_relSubdiff`, `Papers.arxiv_2207_14480.add_mem_relSubdiff`,
  `Papers.arxiv_2207_14480.smul_relSubdiff_eq`,
  `Papers.arxiv_2207_14480.relSubdiff_zero_subset`,
  `Papers.arxiv_2207_14480.mem_relSubdiff_zero_iff_tauCeti_subdifferential`,
  `Papers.arxiv_2207_14480.convex_relSubdiff`,
  `Papers.arxiv_2207_14480.isClosed_preimage_toStrongDual_relSubdiff`,
  `Papers.arxiv_2207_14480.isClosed_relSubdiff`,
  `Papers.arxiv_2207_14480.isRelCritPoint_of_isMinOn`,
  `Papers.arxiv_2207_14480.isRelCritPoint_iff_le_iInf_ereal`,
  `Papers.arxiv_2207_14480.isRelCritPoint_iff_le_sInf_of_bddBelow`,
  `Papers.arxiv_2207_14480.isBounded_relSubdiff_of_lipschitzWith`,
  `Papers.arxiv_2207_14480.isBounded_biUnion_relSubdiff_of_lipschitzWith`,
  `Papers.arxiv_2207_14480.isCompact_preimage_toStrongDual_relSubdiff`,
  `Papers.arxiv_2207_14480.mem_relSubdiff_of_tendsto_toWeakSpace`,
  `Papers.arxiv_2207_14480.mem_relSubdiff_of_tendsto_weakDual`,
  `Papers.arxiv_2207_14480.mem_relSubdiff_of_tendsto_toWeakSpace_dual`.
* `Papers.arxiv_2207_14480.isBounded_relCritPoints_of_isNormCoercive`.
* `Papers.arxiv_2207_14480.relSubgradientDescent_eval_bound_scaled`,
  `Papers.arxiv_2207_14480.relSubgradientDescent_eval_bound`,
  `Papers.arxiv_2207_14480.relSubgradientDescent_tendsto_bound_zero`,
  `Papers.arxiv_2207_14480.exists_relSubgradientDescent_le_add`,
  `Papers.arxiv_2207_14480.add_smul_mem_relSubdiff_of_nonneg`.

## Source correspondence

* `main.tex`, Section 2: Remark 2.2, Lemma 2.6 (1)–(8) (`main.tex:377-389`), coercivity
  sublevel bound (`main.tex:439`), and repaired Theorem 2.7 (`main.tex:464-483`).

## Formalization Notes

See `README.md#formalization-notes`. In particular, Theorem 2.7 (`main.tex:464-483`) is repaired
in two respects: (1) using 0-based `Finset.range N` (`0 ≤ i < N`) matching Algorithm 1 rather than
1-based `i = 1..N`, and (2) retaining the rescaling weights `lam n`
(`toDual ℝ X (g n) = lam n • gStar n`) in the denominator `2 * ∑ j ∈ Finset.range N, η j * lam j` of
`relSubgradientDescent_eval_bound_scaled` (while `relSubgradientDescent_eval_bound` specializes to
`lam ≡ 1`).
-/

public section

namespace Papers.arxiv_2207_14480

open Filter Set VariationalAnalysis
open scoped InnerProductSpace NNReal Pointwise Topology

/-! ### Monotonicity, shifts, and differentiable relative subgradients -/

section BasicRemarks

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Monotonicity of `relSubdiff` in the bound `φ`: if `φ₁ u ≤ φ₂ u` everywhere, then
`relSubdiff F φ₁ x ⊆ relSubdiff F φ₂ x`. -/
theorem relSubdiff_mono {F φ₁ φ₂ : X → ℝ} (hφ : ∀ u : X, φ₁ u ≤ φ₂ u) (x : X) :
    relSubdiff F φ₁ x ⊆ relSubdiff F φ₂ x := fun _ hr ↦
  mem_relSubdiff_iff.mpr fun u ↦ (mem_relSubdiff_iff.mp hr u).trans (add_le_add le_rfl (hφ u))

/-- Monotonicity of `IsRelSubdiff` in the bound `φ`. -/
theorem isRelSubdiff_mono {F φ₁ φ₂ : X → ℝ} (hφ : ∀ u : X, φ₁ u ≤ φ₂ u)
    (hF : IsRelSubdiff F φ₁) : IsRelSubdiff F φ₂ :=
  isRelSubdiff_iff.mpr fun x ↦ (isRelSubdiff_iff.mp hF x).mono (relSubdiff_mono hφ x)

/-- Shifting a relative bound `φ` by a nonnegative constant `c` enlarges `relSubdiff F φ x`. -/
theorem relSubdiff_add_const {F φ : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (x : X) :
    relSubdiff F φ x ⊆ relSubdiff F (fun u ↦ φ u + c) x :=
  relSubdiff_mono (fun _ ↦ le_add_of_nonneg_right hc) x

/-- Shifting a relative bound `φ` by a nonnegative constant `c` preserves `IsRelSubdiff`. -/
theorem isRelSubdiff_add_const {F φ : X → ℝ} {c : ℝ} (hc : 0 ≤ c) (hF : IsRelSubdiff F φ) :
    IsRelSubdiff F (fun u ↦ φ u + c) :=
  isRelSubdiff_mono (fun _ ↦ le_add_of_nonneg_right hc) hF

/-- If `F` has Fréchet derivative `F'` at `x` satisfying `F x + F' (u - x) ≤ F u + φ u` for all
`u`, then `fderiv ℝ F x ∈ relSubdiff F φ x`. -/
theorem hasFDerivAt_mem_relSubdiff {F φ : X → ℝ} {F' : StrongDual ℝ X} {x : X}
    (hF : HasFDerivAt F F' x) (hle : ∀ u : X, F x + F' (u - x) ≤ F u + φ u) :
    fderiv ℝ F x ∈ relSubdiff F φ x := by
  rw [hF.fderiv]
  exact mem_relSubdiff_iff.mpr hle

/-- If `fderiv ℝ F x` satisfies `F x + fderiv ℝ F x (u - x) ≤ F u + φ u` for all `u`, then
`fderiv ℝ F x ∈ relSubdiff F φ x`. -/
theorem fderiv_mem_relSubdiff {F φ : X → ℝ} {x : X}
    (hle : ∀ u : X, F x + fderiv ℝ F x (u - x) ≤ F u + φ u) :
    fderiv ℝ F x ∈ relSubdiff F φ x :=
  mem_relSubdiff_iff.mpr hle

/-- If `fderiv ℝ F x ∈ relSubdiff F φ x` and `fderiv ℝ F x = 0`, then `x` is a `φ`-critical point
of `F`. -/
theorem isRelCritPoint_of_fderiv_eq_zero {F φ : X → ℝ} {x : X}
    (hmem : fderiv ℝ F x ∈ relSubdiff F φ x) (hzero : fderiv ℝ F x = 0) :
    IsRelCritPoint F φ x := by
  rw [isRelCritPoint_iff_zero_mem, ← hzero]
  exact hmem

end BasicRemarks

/-! ### Quartic witness and trigonometric counterexample -/

section Examples

/-- For any `a b c : ℝ` with `0 ≤ c`, the nonconvex quartic-plus-quadratic potential
`g t = (t + a)^2 * (t + b)^2 + c * t^2` admits a nonnegative bound `φ : ℝ → ℝ` such that its
derivative belongs to `relSubdiff g φ t` at every `t : ℝ`. -/
theorem exists_bound_fderiv_mem_relSubdiff_quartic (a b c : ℝ) (hc : 0 ≤ c) :
    ∃ φ : ℝ → ℝ, (∀ s : ℝ, 0 ≤ φ s) ∧
      ∀ t : ℝ,
        (deriv (fun u : ℝ ↦ (u + a) ^ 2 * (u + b) ^ 2 + c * u ^ 2) t) •
          ContinuousLinearMap.id ℝ ℝ ∈
          relSubdiff (fun u : ℝ ↦ (u + a) ^ 2 * (u + b) ^ 2 + c * u ^ 2) φ t := by
  let F : ℝ → ℝ := fun u ↦ (u + a) ^ 2 * (u + b) ^ 2
  let F' : ℝ → ℝ := fun t ↦ 2 * (t + a) * (t + b) ^ 2 + (t + a) ^ 2 * (2 * (t + b))
  let g : ℝ → ℝ := fun u ↦ F u + c * u ^ 2
  let α : ℝ → ℝ := fun s ↦ 4 * s - 4 * (a + b)
  let β : ℝ → ℝ := fun s ↦ 6 * (a + b) * s - (a ^ 2 + 4 * a * b + b ^ 2)
  let γ : ℝ → ℝ := fun s ↦ 2 * (a ^ 2 + 4 * a * b + b ^ 2) * s
  let δ : ℝ → ℝ := fun s ↦ a ^ 2 * b ^ 2 + 2 * a * b * (a + b) * s
  let bound : ℝ → ℝ := fun s ↦
    (β s + α s ^ 2 / 4 + 1) ^ 2 / 8 + γ s ^ 2 / 4 + δ s
  refine ⟨fun s ↦ max 0 (bound s), fun s ↦ le_max_left 0 (bound s), fun t ↦ ?_⟩
  have hF_deriv (u : ℝ) : HasDerivAt F (F' u) u := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (x + a) ^ 2) (2 * (u + a) ^ 1 * 1) u :=
      ((hasDerivAt_id u).add_const a).pow 2
    have h2 : HasDerivAt (fun x : ℝ ↦ (x + b) ^ 2) (2 * (u + b) ^ 1 * 1) u :=
      ((hasDerivAt_id u).add_const b).pow 2
    convert h1.mul h2 using 1
    dsimp [F']
    ring
  have hg_deriv : HasDerivAt g (F' t + 2 * c * t) t := by
    have hq : HasDerivAt (fun x : ℝ ↦ c * x ^ 2) (c * (2 * t ^ (2 - 1) * 1)) t :=
      ((hasDerivAt_id t).pow 2).const_mul c
    convert (hF_deriv t).add hq using 1
    ring
  rw [hg_deriv.deriv, mem_relSubdiff_iff]
  intro s
  change g t + (F' t + 2 * c * t) * (s - t) ≤ g s + max 0 (bound s)
  have hpoly : F t + F' t * (s - t) =
      -3 * t ^ 4 + α s * t ^ 3 + β s * t ^ 2 + γ s * t + δ s := by
    dsimp [F, F', α, β, γ, δ]
    ring
  have hsos : bound s - (F t + F' t * (s - t)) =
      2 * (t ^ 2 - (β s + α s ^ 2 / 4 + 1) / 4) ^ 2 + (t - γ s / 2) ^ 2 +
        (t ^ 2 - α s / 2 * t) ^ 2 := by
    rw [hpoly]
    dsimp [bound]
    ring
  have hF_le : F t + F' t * (s - t) ≤ bound s := by
    have hnn : 0 ≤ 2 * (t ^ 2 - (β s + α s ^ 2 / 4 + 1) / 4) ^ 2 + (t - γ s / 2) ^ 2 +
        (t ^ 2 - α s / 2 * t) ^ 2 := by positivity
    linarith [hsos]
  have hc_le : c * t ^ 2 + 2 * c * t * (s - t) ≤ c * s ^ 2 := by
    have hnn : 0 ≤ c * (s - t) ^ 2 := mul_nonneg hc (sq_nonneg _)
    linarith
  have hFs_nn : 0 ≤ F s := by dsimp [F]; positivity
  dsimp [g]
  linarith [le_max_right 0 (bound s)]

/-- When `a ≠ b`, the quartic potential `t ↦ (t + a)^2 * (t + b)^2` is not convex on `ℝ`. -/
theorem not_convexOn_quartic_of_ne {a b : ℝ} (hab : a ≠ b) :
    ¬ ConvexOn ℝ Set.univ (fun t : ℝ ↦ (t + a) ^ 2 * (t + b) ^ 2) := by
  intro hconv
  have hmid := hconv.2 (mem_univ (-a)) (mem_univ (-b)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hzero : (-a + a) ^ 2 * (-a + b) ^ 2 = 0 := by ring
  have hzero' : (-b + a) ^ 2 * (-b + b) ^ 2 = 0 := by ring
  have hval : ((1 / 2 : ℝ) • (-a) + (1 / 2 : ℝ) • (-b) + a) ^ 2 *
      ((1 / 2 : ℝ) • (-a) + (1 / 2 : ℝ) • (-b) + b) ^ 2 = (a - b) ^ 4 / 16 := by
    simp only [smul_eq_mul]
    ring
  dsimp only at hmid
  rw [hval, hzero, hzero'] at hmid
  simp only [smul_eq_mul, mul_zero, add_zero] at hmid
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hpos : 0 < (a - b) ^ 4 / 16 := by positivity
  linarith

/-- No function `φ : ℝ → ℝ` can serve as a relative subgradient bound for the classical derivative
of `s ↦ Real.cos s + |s|` on `(0, ∞)`. -/
theorem not_exists_bound_cos_add_abs :
    ¬ ∃ φ : ℝ → ℝ, ∀ t > (0 : ℝ), ∀ u : ℝ,
      (Real.cos t + |t|) + deriv (fun s ↦ Real.cos s + |s|) t * (u - t) ≤
        Real.cos u + |u| + φ u := by
  rintro ⟨φ, hφ⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (1 + φ 0)
  let t : ℝ := Real.pi / 2 + (n : ℝ) * (2 * Real.pi)
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_gt : 1 + φ 0 < t := by
    have hle : (n : ℝ) ≤ (n : ℝ) * (2 * Real.pi) :=
      le_mul_of_one_le_right (Nat.cast_nonneg n) (by linarith [Real.two_le_pi])
    dsimp [t]
    linarith [Real.pi_pos]
  have hderiv_eq : HasDerivAt (fun s : ℝ ↦ Real.cos s + |s|) (-Real.sin t + 1) t := by
    have hcos_id : HasDerivAt (fun s : ℝ ↦ Real.cos s + s) (-Real.sin t + 1) t :=
      (Real.hasDerivAt_cos t).add (hasDerivAt_id t)
    refine hcos_id.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with s hs
    rw [abs_of_pos hs]
  have hsin_t : Real.sin t = 1 := by
    dsimp [t]
    rw [Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  have hcos_t : Real.cos t = 0 := by
    dsimp [t]
    rw [Real.cos_add_nat_mul_two_pi, Real.cos_pi_div_two]
  have hderiv_zero : deriv (fun s : ℝ ↦ Real.cos s + |s|) t = 0 := by
    rw [hderiv_eq.deriv, hsin_t]
    ring
  have hineq := hφ t ht_pos 0
  rw [hcos_t, abs_of_pos ht_pos, hderiv_zero, Real.cos_zero, abs_zero] at hineq
  linarith

end Examples

/-! ### Basic properties of relative subdifferentials and critical points -/

section BasicProperties

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- Finite additivity of relative subdifferentials: if `r i ∈ relSubdiff (F i) (φ i) x` for all
`i ∈ s`, then `∑ i ∈ s, r i ∈ relSubdiff (fun u ↦ ∑ i ∈ s, F i u) (fun u ↦ ∑ i ∈ s, φ i u) x`. -/
theorem sum_mem_relSubdiff {ι : Type*} {s : Finset ι} {F φ : ι → X → ℝ}
    {r : ι → StrongDual ℝ X} {x : X}
    (hr : ∀ i ∈ s, r i ∈ relSubdiff (F i) (φ i) x) :
    (∑ i ∈ s, r i) ∈ relSubdiff (fun u ↦ ∑ i ∈ s, F i u) (fun u ↦ ∑ i ∈ s, φ i u) x := by
  rw [mem_relSubdiff_iff]
  intro u
  rw [sum_apply, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi ↦ mem_relSubdiff_iff.mp (hr i hi) u

/-- Binary additivity of relative subdifferentials. -/
theorem add_mem_relSubdiff {F₁ F₂ φ₁ φ₂ : X → ℝ} {r₁ r₂ : StrongDual ℝ X} {x : X}
    (h₁ : r₁ ∈ relSubdiff F₁ φ₁ x) (h₂ : r₂ ∈ relSubdiff F₂ φ₂ x) :
    r₁ + r₂ ∈ relSubdiff (fun u ↦ F₁ u + F₂ u) (fun u ↦ φ₁ u + φ₂ u) x := by
  rw [mem_relSubdiff_iff]
  intro u
  change F₁ x + F₂ x + (r₁ (u - x) + r₂ (u - x)) ≤ F₁ u + F₂ u + (φ₁ u + φ₂ u)
  linarith [mem_relSubdiff_iff.mp h₁ u, mem_relSubdiff_iff.mp h₂ u]

/-- Positive scalar multiplication scales the relative subdifferential: for `w > 0`,
`w • relSubdiff F φ x = relSubdiff (fun u ↦ w * F u) (fun u ↦ w * φ u) x`. -/
theorem smul_relSubdiff_eq (F φ : X → ℝ) {w : ℝ} (hw : 0 < w) (x : X) :
    w • relSubdiff F φ x = relSubdiff (fun u ↦ w * F u) (fun u ↦ w * φ u) x := by
  ext r
  rw [Set.mem_smul_set, mem_relSubdiff_iff]
  constructor
  · rintro ⟨q, hq, rfl⟩ u
    have hqu := mem_relSubdiff_iff.mp hq u
    have hmul := mul_le_mul_of_nonneg_left hqu hw.le
    change w * F x + w * q (u - x) ≤ w * F u + w * φ u
    linarith
  · intro hr
    refine ⟨w⁻¹ • r, mem_relSubdiff_iff.mpr fun u ↦ ?_, ?_⟩
    · have hru : w * (F x + (w⁻¹ • r) (u - x)) ≤ w * (F u + φ u) := by
        have hstep : w * (w⁻¹ * r (u - x)) = r (u - x) := by
          rw [← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]
        change w * (F x + w⁻¹ * r (u - x)) ≤ w * (F u + φ u)
        linarith [hr u]
      exact le_of_mul_le_mul_left hru hw
    · rw [smul_smul, mul_inv_cancel₀ hw.ne', one_smul]

/-- For every nonnegative bound `φ`, the `0`-relative subdifferential is contained in
`relSubdiff F φ x`. -/
theorem relSubdiff_zero_subset {F φ : X → ℝ} (hφ : ∀ u : X, 0 ≤ φ u) (x : X) :
    relSubdiff F 0 x ⊆ relSubdiff F φ x :=
  relSubdiff_mono hφ x

/-- Identification of the `0`-relative subdifferential with `TauCeti.subdifferential` for the
canonical evaluation pairing `evalPairing X`. -/
theorem mem_relSubdiff_zero_iff_tauCeti_subdifferential {F : X → ℝ} {x : X}
    {r : StrongDual ℝ X} :
    r ∈ relSubdiff F 0 x ↔
      r ∈ TauCeti.subdifferential (evalPairing X) (fun z ↦ (F z : EReal)) x := by
  rw [mem_relSubdiff_iff, TauCeti.mem_subdifferential_coe_iff]
  exact forall_congr' fun u ↦ by simp [evalPairing_apply]

/-- At every point `x : X`, `relSubdiff F φ x` is convex. -/
theorem convex_relSubdiff (F φ : X → ℝ) (x : X) : Convex ℝ (relSubdiff F φ x) := by
  intro r₁ hr₁ r₂ hr₂ a b ha hb hab
  rw [mem_relSubdiff_iff]
  intro u
  have h₁ := mul_le_mul_of_nonneg_left (mem_relSubdiff_iff.mp hr₁ u) ha
  have h₂ := mul_le_mul_of_nonneg_left (mem_relSubdiff_iff.mp hr₂ u) hb
  have hF : (a + b) * F x = F x := by rw [hab, one_mul]
  have hR : (a + b) * (F u + φ u) = F u + φ u := by rw [hab, one_mul]
  change F x + (a * r₁ (u - x) + b * r₂ (u - x)) ≤ F u + φ u
  linarith

/-- At every point `x : X`, the preimage of `relSubdiff F φ x` in `WeakDual ℝ X` is weak*-closed. -/
theorem isClosed_preimage_toStrongDual_relSubdiff (F φ : X → ℝ) (x : X) :
    IsClosed (WeakDual.toStrongDual ⁻¹' relSubdiff F φ x) := by
  have heq : WeakDual.toStrongDual ⁻¹' relSubdiff F φ x =
      ⋂ u : X, {r : WeakDual ℝ X | F x + r (u - x) ≤ F u + φ u} := by
    ext r
    simp only [Set.mem_preimage, mem_relSubdiff_iff, Set.mem_iInter, Set.mem_ofPred_eq,
      WeakDual.toStrongDual_apply]
  rw [heq]
  exact isClosed_iInter fun u ↦
    isClosed_Iic.preimage (continuous_const.add (WeakDual.eval_continuous (u - x)))

/-- At every point `x : X`, `relSubdiff F φ x` is norm-closed in `StrongDual ℝ X`. -/
theorem isClosed_relSubdiff (F φ : X → ℝ) (x : X) :
    IsClosed (relSubdiff F φ x) := by
  have heq : relSubdiff F φ x =
      ⋂ u : X, {r : StrongDual ℝ X | F x + r (u - x) ≤ F u + φ u} := by
    ext r
    simp only [mem_relSubdiff_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [heq]
  exact isClosed_iInter fun u ↦
    isClosed_Iic.preimage (continuous_const.add (ContinuousLinearMap.apply ℝ ℝ (u - x)).continuous)

/-- Every global minimizer of `F` is a `φ`-critical point whenever `0 ≤ φ` everywhere. -/
theorem isRelCritPoint_of_isMinOn {F φ : X → ℝ} {x₀ : X}
    (hφ : ∀ u : X, 0 ≤ φ u) (hmin : IsMinOn F Set.univ x₀) :
    IsRelCritPoint F φ x₀ :=
  isRelCritPoint_iff.mpr fun u ↦ (isMinOn_univ_iff.mp hmin u).trans (le_add_of_nonneg_right (hφ u))

/-- Extended-real infimum characterization of `φ`-critical points. -/
theorem isRelCritPoint_iff_le_iInf_ereal {F φ : X → ℝ} {x : X} :
    IsRelCritPoint F φ x ↔ (F x : EReal) ≤ ⨅ u : X, ((F u + φ u : ℝ) : EReal) := by
  rw [isRelCritPoint_iff, le_iInf_iff]
  exact forall_congr' fun u ↦ EReal.coe_le_coe_iff.symm

/-- Real `sInf` characterization of `φ`-critical points under `BddBelow (Set.range (F + φ))`. -/
theorem isRelCritPoint_iff_le_sInf_of_bddBelow {F φ : X → ℝ} {x : X}
    (hbdd : BddBelow (Set.range fun u : X ↦ F u + φ u)) :
    IsRelCritPoint F φ x ↔ F x ≤ sInf (Set.range fun u : X ↦ F u + φ u) := by
  rw [isRelCritPoint_iff]
  exact ⟨fun h ↦ le_csInf (Set.range_nonempty _) fun _ ⟨u, hu⟩ ↦ hu ▸ h u,
    fun h u ↦ h.trans (csInf_le hbdd (Set.mem_range_self u))⟩

/-- If `F` is `LipschitzWith L` and `φ` is bounded on bounded sets, then the union of
`relSubdiff F φ x` over any bounded set `S` is norm-bounded in `StrongDual ℝ X`. -/
theorem isBounded_biUnion_relSubdiff_of_lipschitzWith {F φ : X → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F)
    (hφ : ∀ B : Set X, Bornology.IsBounded B → Bornology.IsBounded (φ '' B))
    {S : Set X} (hS : Bornology.IsBounded S) :
    Bornology.IsBounded (⋃ x ∈ S, relSubdiff F φ x) := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hS
  let R₀ : ℝ := max R 0
  have hB : Bornology.IsBounded (φ '' Metric.closedBall (0 : X) (R₀ + 1)) :=
    hφ _ Metric.isBounded_closedBall
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hB
  let C : ℝ := (L : ℝ) + max M 0
  have hC : 0 ≤ C := by positivity
  refine isBounded_iff_forall_norm_le.mpr ⟨C, fun r hr ↦ ?_⟩
  simp only [Set.mem_iUnion, exists_prop] at hr
  obtain ⟨x, hxS, hrx⟩ := hr
  have hx_norm : ‖x‖ ≤ R₀ := (hR x hxS).trans (le_max_left R 0)
  have hunit (v : X) (hv : ‖v‖ ≤ 1) : r v ≤ C := by
    have hxv_mem : x + v ∈ Metric.closedBall (0 : X) (R₀ + 1) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_add_le x v).trans (add_le_add hx_norm hv)
    have hφ_le : φ (x + v) ≤ max M 0 := by
      have hmn := hM (φ (x + v)) (Set.mem_image_of_mem φ hxv_mem)
      rw [Real.norm_eq_abs] at hmn
      exact (le_abs_self _).trans (hmn.trans (le_max_left M 0))
    have hF_le : F (x + v) - F x ≤ (L : ℝ) := by
      have hd := hF.dist_le_mul (x + v) x
      rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hd
      exact (le_abs_self _).trans (hd.trans (mul_le_of_le_one_right L.coe_nonneg hv))
    have hsub := mem_relSubdiff_iff.mp hrx (x + v)
    rw [add_sub_cancel_left] at hsub
    dsimp [C]
    linarith
  refine ContinuousLinearMap.opNorm_le_bound r hC fun v ↦ ?_
  by_cases hv0 : ‖v‖ = 0
  · have hrv : ‖r v‖ ≤ 0 := (r.le_opNorm v).trans (by rw [hv0, mul_zero])
    exact hrv.trans (by rw [hv0, mul_zero])
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
    let w : X := ‖v‖⁻¹ • v
    have hw_norm : ‖w‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
    have hneg_norm : ‖-w‖ ≤ 1 := by simpa only [norm_neg] using hw_norm
    have hrw : |r w| ≤ C :=
      abs_le.mpr ⟨by linarith [hunit (-w) hneg_norm, r.map_neg w], hunit w hw_norm⟩
    have hv_eq : r v = ‖v‖ * r w := by
      rw [← smul_eq_mul, ← r.map_smul, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    rw [Real.norm_eq_abs, hv_eq, abs_mul, abs_of_nonneg hv_pos.le, mul_comm]
    exact mul_le_mul_of_nonneg_right hrw hv_pos.le

/-- If `F` is `LipschitzWith L` and `φ` is bounded on bounded sets, then `relSubdiff F φ x` is
norm-bounded in `StrongDual ℝ X`. -/
theorem isBounded_relSubdiff_of_lipschitzWith {F φ : X → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F)
    (hφ : ∀ B : Set X, Bornology.IsBounded B → Bornology.IsBounded (φ '' B)) (x : X) :
    Bornology.IsBounded (relSubdiff F φ x) := by
  simpa only [Set.biUnion_singleton] using
    isBounded_biUnion_relSubdiff_of_lipschitzWith hF hφ (Bornology.isBounded_singleton (x := x))

/-- Under Lipschitz continuity of `F` and boundedness of `φ` on bounded sets, the weak* image
of `relSubdiff F φ x` in `WeakDual ℝ X` is compact (Banach–Alaoglu). -/
theorem isCompact_preimage_toStrongDual_relSubdiff {F φ : X → ℝ} {L : ℝ≥0}
    (hF : LipschitzWith L F)
    (hφ : ∀ B : Set X, Bornology.IsBounded B → Bornology.IsBounded (φ '' B)) (x : X) :
    IsCompact (WeakDual.toStrongDual ⁻¹' relSubdiff F φ x) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : StrongDual ℝ X)).mp
    (isBounded_relSubdiff_of_lipschitzWith hF hφ x)
  exact (WeakDual.isCompact_closedBall 0 R).of_isClosed_subset
    (isClosed_preimage_toStrongDual_relSubdiff F φ x) fun _ hr ↦ hR hr

private lemma mem_relSubdiff_of_tendsto_eval {F φ : X → ℝ} {x : ℕ → X} {x₀ : X}
    {g : ℕ → StrongDual ℝ X} {g₀ : StrongDual ℝ X}
    (hg_mem : ∀ k : ℕ, g k ∈ relSubdiff F φ (x k))
    (hx : Tendsto x atTop (𝓝 x₀))
    (hg_bdd : ∃ C : ℝ, ∀ k : ℕ, ‖g k‖ ≤ C)
    (hg_eval : ∀ v : X, Tendsto (fun k ↦ g k v) atTop (𝓝 (g₀ v)))
    (hF : LowerSemicontinuous F) :
    g₀ ∈ relSubdiff F φ x₀ := by
  rw [mem_relSubdiff_iff]
  intro u
  obtain ⟨C, hC⟩ := hg_bdd
  have hx_norm : Tendsto (fun k ↦ C * ‖x₀ - x k‖) atTop (𝓝 0) := by
    have hx_sub : Tendsto (fun k ↦ ‖x₀ - x k‖) atTop (𝓝 0) := by
      simpa only [sub_self, norm_zero] using ((tendsto_const_nhds (x := x₀)).sub hx).norm
    simpa only [mul_zero] using tendsto_const_nhds.mul hx_sub
  have hg_diff : Tendsto (fun k ↦ g k (x₀ - x k)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (g k).le_opNorm (x₀ - x k) |>.trans
        (mul_le_mul_of_nonneg_right (hC k) (norm_nonneg _))) hx_norm)
  have hg_lim : Tendsto (fun k ↦ g k (u - x k)) atTop (𝓝 (g₀ (u - x₀))) := by
    have hsplit (k : ℕ) : g k (u - x k) = g k (x₀ - x k) + g k (u - x₀) := by
      rw [← (g k).map_add, add_comm, sub_add_sub_cancel]
    simp_rw [hsplit]
    simpa only [zero_add] using hg_diff.add (hg_eval (u - x₀))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  have hev_F : ∀ᶠ k in atTop, F x₀ - ε / 2 < F (x k) :=
    hx.eventually (hF x₀ (F x₀ - ε / 2) (sub_lt_self _ hε2))
  have hev_g : ∀ᶠ k in atTop, g₀ (u - x₀) - ε / 2 < g k (u - x k) :=
    hg_lim.eventually (Ioi_mem_nhds (sub_lt_self _ hε2))
  obtain ⟨k, hkF, hkg⟩ := (hev_F.and hev_g).exists
  have hmem := mem_relSubdiff_iff.mp (hg_mem k) u
  linarith

/-- Sequential closure of `relSubdiff` under weak convergence `x_k ⇀ x₀`, strong dual convergence
`g_k → g₀` with asymptotically vanishing perturbation `p_k = g_k + z_k`, and weak sequential lower
semicontinuity of `F`. -/
theorem mem_relSubdiff_of_tendsto_toWeakSpace {F φ : X → ℝ} {x : ℕ → X} {x₀ : X}
    {p g z : ℕ → StrongDual ℝ X} {ε : ℕ → ℝ} {g₀ : StrongDual ℝ X}
    (hp : ∀ k : ℕ, p k = g k + z k)
    (hg_mem : ∀ k : ℕ, g k ∈ relSubdiff F φ (x k))
    (hz : ∀ k : ℕ, ‖z k‖ ≤ ε k)
    (hε : Tendsto ε atTop (𝓝 0))
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ X (x k)) atTop (𝓝 (toWeakSpace ℝ X x₀)))
    (hg : Tendsto g atTop (𝓝 g₀))
    (hF : TauCeti.IsWeakSeqLowerSemicontinuous (fun y ↦ (F y : EReal))) :
    g₀ ∈ relSubdiff F φ x₀ := by
  rw [mem_relSubdiff_iff]
  intro u
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx.isBounded_range_of_toWeakSpace
  let M₀ : ℝ := ‖u‖ + max M 0
  have hu_bdd (k : ℕ) : ‖u - x k‖ ≤ M₀ := by
    have hxk : ‖x k‖ ≤ max M 0 := (hM (x k) (mem_range_self k)).trans (le_max_left M 0)
    exact (norm_sub_le u (x k)).trans (add_le_add le_rfl hxk)
  have hz_zero : Tendsto z atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _) hz hε)
  have hp_lim : Tendsto p atTop (𝓝 g₀) := by
    have hp_eq : p = fun k ↦ g k + z k := funext hp
    rw [hp_eq]
    simpa only [add_zero] using hg.add hz_zero
  have hp_diff : Tendsto (fun k ↦ (p k - g₀) (u - x k)) atTop (𝓝 0) := by
    have hnorm : Tendsto (fun k ↦ ‖p k - g₀‖ * M₀) atTop (𝓝 0) := by
      have hp0 : Tendsto (fun k ↦ ‖p k - g₀‖) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hp_lim)
      simpa only [zero_mul] using hp0.mul tendsto_const_nhds
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ ((p k - g₀).le_opNorm (u - x k)).trans
        (mul_le_mul_of_nonneg_left (hu_bdd k) (norm_nonneg _))) hnorm)
  have hg₀_eval : Tendsto (fun k ↦ g₀ (u - x k)) atTop (𝓝 (g₀ (u - x₀))) := by
    have hx_eval := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx g₀
    have heq (k : ℕ) : g₀ (u - x k) = g₀ u - g₀ (x k) := g₀.map_sub u (x k)
    simp_rw [heq, g₀.map_sub]
    exact tendsto_const_nhds.sub hx_eval
  have hp_eval : Tendsto (fun k ↦ p k (u - x k)) atTop (𝓝 (g₀ (u - x₀))) := by
    have hsplit (k : ℕ) : p k (u - x k) = (p k - g₀) (u - x k) + g₀ (u - x k) := by
      change p k (u - x k) = p k (u - x k) - g₀ (u - x k) + g₀ (u - x k)
      ring
    simp_rw [hsplit]
    simpa only [zero_add] using hp_diff.add hg₀_eval
  have hF_le : (F x₀ : EReal) ≤ liminf (fun k ↦ (F (x k) : EReal)) atTop :=
    TauCeti.isWeakSeqLowerSemicontinuous_iff.mp hF hx
  have hp_ereal : (g₀ (u - x₀) : EReal) = liminf (fun k ↦ (p k (u - x k) : EReal)) atTop :=
    ((continuous_coe_real_ereal.tendsto (g₀ (u - x₀))).comp hp_eval).liminf_eq.symm
  have hleft : ((F x₀ + g₀ (u - x₀) : ℝ) : EReal) ≤
      liminf (fun k ↦ ((F (x k) + p k (u - x k) : ℝ) : EReal)) atTop := by
    rw [EReal.coe_add]
    simp_rw [EReal.coe_add]
    exact (add_le_add hF_le hp_ereal.le).trans EReal.le_liminf_add
  have hstep (k : ℕ) : ((F (x k) + p k (u - x k) : ℝ) : EReal) ≤
      ((F u + φ u + ε k * ‖u - x k‖ : ℝ) : EReal) := by
    rw [EReal.coe_le_coe_iff]
    have hpk : p k (u - x k) = g k (u - x k) + z k (u - x k) := by
      rw [hp k, add_apply]
    have hzk : z k (u - x k) ≤ ε k * ‖u - x k‖ :=
      (le_abs_self _).trans (((z k).le_opNorm (u - x k)).trans
        (mul_le_mul_of_nonneg_right (hz k) (norm_nonneg _)))
    linarith [mem_relSubdiff_iff.mp (hg_mem k) u]
  have hright_lim : Tendsto (fun k ↦ ((F u + φ u + ε k * ‖u - x k‖ : ℝ) : EReal)) atTop
      (𝓝 ((F u + φ u : ℝ) : EReal)) := by
    have hεx : Tendsto (fun k ↦ ε k * ‖u - x k‖) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ mul_nonneg ((norm_nonneg (z k)).trans (hz k)) (norm_nonneg _))
        (fun k ↦ mul_le_mul_of_nonneg_left (hu_bdd k) ((norm_nonneg (z k)).trans (hz k)))
        (by simpa only [zero_mul] using hε.mul tendsto_const_nhds)
    have hsum : Tendsto (fun k ↦ F u + φ u + ε k * ‖u - x k‖) atTop (𝓝 (F u + φ u)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hεx
    exact (continuous_coe_real_ereal.tendsto (F u + φ u)).comp hsum
  exact EReal.coe_le_coe_iff.mp
    ((hleft.trans (liminf_le_liminf (Eventually.of_forall hstep))).trans_eq hright_lim.liminf_eq)

/-- Sequential closure of `relSubdiff` under strong convergence `x_k → x₀`, weak* convergence of
`g_k` in `WeakDual ℝ X` (with `[CompleteSpace X]` for Banach–Steinhaus), and lower
semicontinuity of `F`. -/
theorem mem_relSubdiff_of_tendsto_weakDual [CompleteSpace X] {F φ : X → ℝ} {x : ℕ → X} {x₀ : X}
    {g : ℕ → StrongDual ℝ X} {g₀ : StrongDual ℝ X}
    (hg_mem : ∀ k : ℕ, g k ∈ relSubdiff F φ (x k))
    (hx : Tendsto x atTop (𝓝 x₀))
    (hg : Tendsto (fun k ↦ StrongDual.toWeakDual (g k)) atTop (𝓝 (StrongDual.toWeakDual g₀)))
    (hF : LowerSemicontinuous F) :
    g₀ ∈ relSubdiff F φ x₀ := by
  have hg_eval (v : X) : Tendsto (fun k ↦ g k v) atTop (𝓝 (g₀ v)) :=
    (WeakDual.eval_continuous (𝕜 := ℝ) (E := X) v).continuousAt.tendsto.comp hg
  have hg_ptwise (v : X) : ∃ C : ℝ, ∀ k : ℕ, ‖g k v‖ ≤ C :=
    isBounded_iff_forall_norm_le.mp (Metric.isBounded_range_of_tendsto _ (hg_eval v)) |>.imp
      fun C hC k ↦ hC _ (mem_range_self k)
  exact mem_relSubdiff_of_tendsto_eval hg_mem hx (banach_steinhaus hg_ptwise) hg_eval hF

/-- Sequential closure of `relSubdiff` under strong convergence `x_k → x₀`, weak convergence of
`g_k` in `WeakSpace ℝ (StrongDual ℝ X)` (without `[CompleteSpace X]`), and lower semicontinuity
of `F`. -/
theorem mem_relSubdiff_of_tendsto_toWeakSpace_dual {F φ : X → ℝ} {x : ℕ → X} {x₀ : X}
    {g : ℕ → StrongDual ℝ X} {g₀ : StrongDual ℝ X}
    (hg_mem : ∀ k : ℕ, g k ∈ relSubdiff F φ (x k))
    (hx : Tendsto x atTop (𝓝 x₀))
    (hg : Tendsto (fun k ↦ toWeakSpace ℝ (StrongDual ℝ X) (g k)) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ X) g₀)))
    (hF : LowerSemicontinuous F) :
    g₀ ∈ relSubdiff F φ x₀ := by
  have hg_bdd : ∃ C : ℝ, ∀ k : ℕ, ‖g k‖ ≤ C :=
    isBounded_iff_forall_norm_le.mp hg.isBounded_range_of_toWeakSpace |>.imp
      fun C hC k ↦ hC _ (mem_range_self k)
  have hg_eval (v : X) : Tendsto (fun k ↦ g k v) atTop (𝓝 (g₀ v)) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hg
      (NormedSpace.inclusionInDoubleDual ℝ X v)
  exact mem_relSubdiff_of_tendsto_eval hg_mem hx hg_bdd hg_eval hF

/-- Under norm coercivity of `F`, the set `relCritPoints F φ` is norm-bounded. -/
theorem isBounded_relCritPoints_of_isNormCoercive {F φ : X → ℝ}
    (hF : TauCeti.IsNormCoercive (fun x ↦ (F x : EReal))) :
    Bornology.IsBounded (relCritPoints F φ) :=
  (TauCeti.isNormCoercive_iff.mp hF (F 0 + φ 0)).subset fun _ hx ↦ EReal.coe_le_coe_iff.mpr
    (isRelCritPoint_iff.mp (mem_relCritPoints_iff.mp hx) 0)

end BasicProperties

/-! ### Relative subgradient descent and sum rule -/

section Descent

/-- Repaired evaluation bound for relative subgradient descent in a Hilbert space with `0`-based
iteration (`0 ≤ i < N`) and rescaled directions `toDual ℝ X (g n) = lam n • gStar n`. -/
theorem relSubgradientDescent_eval_bound_scaled {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {F φ : X → ℝ} {x g : ℕ → X}
    {gStar : ℕ → StrongDual ℝ X} {η lam : ℕ → ℝ} {C : ℝ} {N : ℕ}
    (hdesc : IsRelSubgradientDescent x g η)
    (hgStar : ∀ n : ℕ, gStar n ∈ relSubdiff F φ (x n))
    (hdual : ∀ n : ℕ, InnerProductSpace.toDual ℝ X (g n) = lam n • gStar n)
    (hη : ∀ n : ℕ, 0 < η n) (hlam : ∀ n : ℕ, 0 < lam n)
    (hC : ∀ n : ℕ, ‖g n‖ ≤ C) (hN : 0 < N) (u : X) :
    ((Finset.range N).image (fun i ↦ F (x i))).min'
        (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr hN⟩) ≤
      F u + φ u + (‖x 0 - u‖ ^ 2 + C ^ 2 * ∑ j ∈ Finset.range N, η j ^ 2) /
        (2 * ∑ j ∈ Finset.range N, η j * lam j) := by
  have hstep (n : ℕ) :
      2 * (η n * lam n) * (F (x n) - (F u + φ u)) ≤
        (‖x n - u‖ ^ 2 - ‖x (n + 1) - u‖ ^ 2) + C ^ 2 * η n ^ 2 := by
    have hsub : x (n + 1) - u = (x n - u) - η n • g n := by
      rw [isRelSubgradientDescent_iff.mp hdesc n, sub_right_comm]
    have hsq : ‖x (n + 1) - u‖ ^ 2 =
        ‖x n - u‖ ^ 2 - 2 * η n * ⟪g n, x n - u⟫_ℝ + η n ^ 2 * ‖g n‖ ^ 2 := by
      rw [hsub, norm_sub_sq_real, inner_smul_right, real_inner_comm (x n - u) (g n), norm_smul,
        mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    have hinner : ⟪g n, u - x n⟫_ℝ = lam n * gStar n (u - x n) := by
      rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), hdual n]
      rfl
    have hinner_neg : -⟪g n, x n - u⟫_ℝ = ⟪g n, u - x n⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    have hrel : F (x n) + gStar n (u - x n) ≤ F u + φ u :=
      mem_relSubdiff_iff.mp (hgStar n) u
    have hmul : lam n * (F (x n) - (F u + φ u)) ≤ ⟪g n, x n - u⟫_ℝ := by
      have hm := mul_le_mul_of_nonneg_left hrel (hlam n).le
      linarith [hinner, hinner_neg]
    have hgn_sq : ‖g n‖ ^ 2 ≤ C ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg (g n)) (hC n) 2
    nlinarith [hη n, sq_nonneg (η n)]
  have hsum : 2 * ∑ j ∈ Finset.range N, (η j * lam j) * (F (x j) - (F u + φ u)) ≤
      ‖x 0 - u‖ ^ 2 + C ^ 2 * ∑ j ∈ Finset.range N, η j ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.range N) ↦ hstep j
    rw [Finset.sum_add_distrib, Finset.sum_range_sub' (fun k ↦ ‖x k - u‖ ^ 2) N] at hle
    have hxN : 0 ≤ ‖x N - u‖ ^ 2 := sq_nonneg _
    have hmul_eq : ∑ j ∈ Finset.range N, 2 * ((η j * lam j) * (F (x j) - (F u + φ u))) =
        ∑ j ∈ Finset.range N, 2 * (η j * lam j) * (F (x j) - (F u + φ u)) :=
      Finset.sum_congr rfl fun j _ ↦ by ring
    have hC_eq : ∑ j ∈ Finset.range N, C ^ 2 * η j ^ 2 =
        C ^ 2 * ∑ j ∈ Finset.range N, η j ^ 2 := by rw [← Finset.mul_sum]
    linarith [hle, hmul_eq, hC_eq]
  set m := ((Finset.range N).image (fun i ↦ F (x i))).min'
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr hN⟩)
  have hm_sum : (∑ j ∈ Finset.range N, η j * lam j) * (m - (F u + φ u)) ≤
      ∑ j ∈ Finset.range N, (η j * lam j) * (F (x j) - (F u + φ u)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hm_le : m ≤ F (x j) := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hj)
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right hm_le _) (mul_pos (hη j) (hlam j)).le
  have hS_pos : 0 < ∑ j ∈ Finset.range N, η j * lam j :=
    Finset.sum_pos (fun j _ ↦ mul_pos (hη j) (hlam j)) ⟨0, Finset.mem_range.mpr hN⟩
  have hdiv : m - (F u + φ u) ≤
      (‖x 0 - u‖ ^ 2 + C ^ 2 * ∑ j ∈ Finset.range N, η j ^ 2) /
        (2 * ∑ j ∈ Finset.range N, η j * lam j) := by
    rw [le_div_iff₀ (mul_pos two_pos hS_pos)]
    linarith
  linarith

/-- Evaluation bound for unscaled relative subgradient descent (`lam ≡ 1`) in a Hilbert space. -/
theorem relSubgradientDescent_eval_bound {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {F φ : X → ℝ} {x g : ℕ → X} {η : ℕ → ℝ}
    {C : ℝ} {N : ℕ} (hdesc : IsRelSubgradientDescent x g η)
    (hg : ∀ n : ℕ, InnerProductSpace.toDual ℝ X (g n) ∈ relSubdiff F φ (x n))
    (hη : ∀ n : ℕ, 0 < η n) (hC : ∀ n : ℕ, ‖g n‖ ≤ C) (hN : 0 < N) (u : X) :
    ((Finset.range N).image (fun i ↦ F (x i))).min'
        (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr hN⟩) ≤
      F u + φ u + (‖x 0 - u‖ ^ 2 + C ^ 2 * ∑ j ∈ Finset.range N, η j ^ 2) /
        (2 * ∑ j ∈ Finset.range N, η j) := by
  simpa only [mul_one] using relSubgradientDescent_eval_bound_scaled hdesc hg
    (fun n ↦ (one_smul ℝ (InnerProductSpace.toDual ℝ X (g n))).symm)
    hη (fun _ ↦ zero_lt_one) hC hN u

/-- Under square-summable, non-summable nonnegative step sizes, the descent error ratio vanishes as
`N → ∞`. -/
theorem relSubgradientDescent_tendsto_bound_zero {η : ℕ → ℝ} (hη_nn : ∀ n : ℕ, 0 ≤ η n)
    (hη_sq : Summable (fun n : ℕ ↦ η n ^ 2)) (hη_nsum : ¬ Summable η) (a b : ℝ) :
    Tendsto (fun N : ℕ ↦ (a + b * ∑ j ∈ Finset.range N, η j ^ 2) /
      (2 * ∑ j ∈ Finset.range N, η j)) atTop (𝓝 0) := by
  have hnum : Tendsto (fun N : ℕ ↦ a + b * ∑ j ∈ Finset.range N, η j ^ 2) atTop
      (𝓝 (a + b * ∑' j : ℕ, η j ^ 2)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hη_sq.hasSum.tendsto_sum_nat)
  have hden : Tendsto (fun N : ℕ ↦ 2 * ∑ j ∈ Finset.range N, η j) atTop atTop :=
    tendsto_const_nhds.pos_mul_atTop zero_lt_two
      ((not_summable_iff_tendsto_nat_atTop_of_nonneg hη_nn).mp hη_nsum)
  exact hnum.div_atTop hden

/-- Asymptotic step-size corollary: when `(η n)` is positive, square-summable, and non-summable,
for every `u : X` and `ε > 0` some iterate satisfies `F (x n) ≤ F u + φ u + ε`. -/
theorem exists_relSubgradientDescent_le_add {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] {F φ : X → ℝ} {x g : ℕ → X} {η : ℕ → ℝ}
    {C : ℝ} (hdesc : IsRelSubgradientDescent x g η)
    (hg : ∀ n : ℕ, InnerProductSpace.toDual ℝ X (g n) ∈ relSubdiff F φ (x n))
    (hη : ∀ n : ℕ, 0 < η n) (hη_sq : Summable (fun n : ℕ ↦ η n ^ 2))
    (hη_nsum : ¬ Summable η) (hC : ∀ n : ℕ, ‖g n‖ ≤ C)
    (u : X) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, F (x n) ≤ F u + φ u + ε := by
  have hlim := relSubgradientDescent_tendsto_bound_zero (fun n ↦ (hη n).le) hη_sq hη_nsum
    (‖x 0 - u‖ ^ 2) (C ^ 2)
  obtain ⟨N, hN_pos, hN_le⟩ :=
    ((eventually_gt_atTop 0).and (hlim.eventually (Iic_mem_nhds hε))).exists
  have hmin := relSubgradientDescent_eval_bound hdesc hg hη hC hN_pos u
  obtain ⟨n, -, hn⟩ := Finset.mem_image.mp (Finset.min'_mem
    ((Finset.range N).image (fun i ↦ F (x i)))
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr hN_pos⟩))
  refine ⟨n, ?_⟩
  rw [hn]
  linarith [hmin, mem_Iic.mp hN_le]

/-- Combined sum-and-nonnegative-scaling rule: if `0 ≤ α`, `s ∈ relSubdiff S φS x`, and
`r ∈ relSubdiff R φR x`, then
`s + α • r ∈ relSubdiff (fun u ↦ S u + α * R u) (fun u ↦ φS u + α * φR u) x`. -/
theorem add_smul_mem_relSubdiff_of_nonneg {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {S R φS φR : X → ℝ} {α : ℝ} (hα : 0 ≤ α) {x : X}
    {s r : StrongDual ℝ X} (hs : s ∈ relSubdiff S φS x) (hr : r ∈ relSubdiff R φR x) :
    s + α • r ∈ relSubdiff (fun u ↦ S u + α * R u) (fun u ↦ φS u + α * φR u) x := by
  rw [mem_relSubdiff_iff]
  intro u
  have hs_u := mem_relSubdiff_iff.mp hs u
  have hr_u := mul_le_mul_of_nonneg_left (mem_relSubdiff_iff.mp hr u) hα
  change S x + α * R x + (s (u - x) + α * r (u - x)) ≤ S u + α * R u + (φS u + α * φR u)
  linarith

end Descent

end Papers.arxiv_2207_14480

end
