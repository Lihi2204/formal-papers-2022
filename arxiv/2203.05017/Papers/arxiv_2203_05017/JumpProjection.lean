module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kyzioł and Andrzej Okniński,
   "Asymmetric Duffing oscillator: jump manifold and border set", arXiv:2203.05017 (v1),
   https://arxiv.org/abs/2203.05017. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_05017.JumpManifold

import Mathlib.Analysis.Polynomial.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Jump Manifold, Parameter Projection, and Global No-Jump Threshold

This module formalizes the geometric jump-manifold definitions `(Jm)` and `(Jm_projected)` of
Section 4.1 and the large-`F₀` no-jump regime of Jan Kyzioł and Andrzej Okniński, *Asymmetric
Duffing oscillator: jump manifold and border set* (`arXiv:2203.05017v1`,
`Duffing1-2-3-v6b.tex`).

We define the 5D jump manifold `𝒥` (`jumpManifold`, `(Jm)`) and its 4D parameter projection `𝒥_⊥`
(`jumpManifoldProjected`, `(Jm_projected)`), prove the necessity half (`all jumps project to 𝒥_⊥`),
show that because `J(A₀)` has odd degree `21` every parameter tuple with `γ > 0, ζ ≠ 0, F₀ > 0`
belongs to `𝒥_⊥` via a negative root `A₀ < 0`, prove a general algebraic large-`F₀` no-jump
threshold (`no_jumpPoint_of_large_F0`) as well as the specific `F₀ = 8` no-jump theorem
(`no_jumpPoint_benchmark_F0_8`), commit the compiling counterexample refuting the sufficiency claim
on lines 312–315 (`erratum_jumpManifoldProjected_counterexample`), and prove the sharp repaired
projection characterization (`jumpManifoldProjectedPhysical`,
`mem_jumpManifoldProjectedPhysical_iff_exists_physicalJumpPoint`).

## Main declarations

* `Papers.arxiv_2203_05017.jumpManifold`, `Papers.arxiv_2203_05017.jumpManifoldProjected`:
  sets `𝒥` `(Jm)` and `𝒥_⊥` `(Jm_projected)`, necessity theorem
  `Papers.arxiv_2203_05017.mem_jumpManifoldProjected_of_isPhysicalJumpPoint`, and odd-degree
  membership theorem `Papers.arxiv_2203_05017.mem_jumpManifoldProjected_of_pos`.
* `Papers.arxiv_2203_05017.jumpManifoldProjectedPhysical`,
  `Papers.arxiv_2203_05017.mem_jumpManifoldProjectedPhysical_iff_exists_physicalJumpPoint`:
  sharp repaired parameter-projection locus imposing `jumpFreqDen ≠ 0` and `0 < jumpFreqSq`
  (equivalently `0 ≤ jumpFreqSq` when `ζ ≠ 0`).
* `Papers.arxiv_2203_05017.no_jumpPoint_of_large_F0`,
  `Papers.arxiv_2203_05017.no_jumpPoint_benchmark_F0_8`:
  global absence of real jump points for sufficiently large `F₀` and at `F₀ = 8`.
* `Papers.arxiv_2203_05017.erratum_jumpManifoldProjected_counterexample`:
  refutation of the sufficiency claim on lines 312–315 at `(0.0783, 0.025, 0.1, 8)`.

## Source correspondence

* `Duffing1-2-3-v6b.tex` (`arXiv:2203.05017v1`):
  - Section 4.1, ,  (lines 298–315):
    `Papers.arxiv_2203_05017.jumpManifold`, `Papers.arxiv_2203_05017.jumpManifoldProjected`,
    `Papers.arxiv_2203_05017.mem_jumpManifoldProjected_of_isJumpPoint`,
    `Papers.arxiv_2203_05017.mem_jumpManifoldProjected_of_pos`,
    `Papers.arxiv_2203_05017.jumpManifoldProjectedPhysical`,
    `Papers.arxiv_2203_05017.mem_jumpManifoldProjectedPhysical_iff_exists_physicalJumpPoint`.
  - Subsection 4.1.1, line 341 (`no vertical tangencies for F₀ > F₀^(4)`):
    `Papers.arxiv_2203_05017.no_jumpPoint_of_large_F0`,
    `Papers.arxiv_2203_05017.no_jumpPoint_benchmark_F0_8`.

## Formalization Notes

* Section 4.1, lines 312–315: states that every parameter tuple in `𝒥_⊥` exhibits a jump in
  system `(1)`. Because `J(A₀)` has odd degree `21`, every `(γ, ζ, F, F₀)` with
  `γ > 0, ζ ≠ 0, F₀ > 0` belongs to `𝒥_⊥` via a root `A₀ < 0` where `Ω^2 < 0` and `A₁^2 < 0`.
  At `(γ, ζ, F, F₀) = (0.0783, 0.025, 0.1, 8)`, `(γ, ζ, F, F₀) ∈ 𝒥_⊥` yet zero real jump points
  exist (`Papers.arxiv_2203_05017.erratum_jumpManifoldProjected_counterexample`). The sharp
  repaired locus is `Papers.arxiv_2203_05017.jumpManifoldProjectedPhysical`.
-/

public section

namespace Papers.arxiv_2203_05017

open Polynomial

/-! ### 1. Jump Manifold `𝒥` `(Jm)`, Parameter Projection `𝒥_⊥`, and Sharp Repair -/

/-- The 5D jump manifold `𝒥` from Eq. `(Jm)`. -/
def jumpManifold : Set (ℝ × ℝ × ℝ × ℝ × ℝ) :=
  {p | jumpFn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = 0}

/-- Definitional expansion of `Papers.arxiv_2203_05017.jumpManifold`. -/
theorem jumpManifold_def :
    jumpManifold =
      {p : ℝ × ℝ × ℝ × ℝ × ℝ | jumpFn p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2 = 0} := by
  rfl

@[simp, grind =]
theorem mem_jumpManifold_iff (A₀ γ ζ F F₀ : ℝ) :
    (A₀, γ, ζ, F, F₀) ∈ jumpManifold ↔ jumpFn A₀ γ ζ F F₀ = 0 := by
  rfl

/-- Projection `𝒥_⊥` of the jump manifold onto the 4D parameter space `(γ, ζ, F, F₀)` from
Eq. `(Jm_projected)`. -/
def jumpManifoldProjected : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q | ∃ A₀ : ℝ, (A₀, q) ∈ jumpManifold}

/-- Definitional expansion of `Papers.arxiv_2203_05017.jumpManifoldProjected`. -/
theorem jumpManifoldProjected_def :
    jumpManifoldProjected = {q : ℝ × ℝ × ℝ × ℝ | ∃ A₀ : ℝ, (A₀, q) ∈ jumpManifold} := by
  rfl

@[simp, grind =]
theorem mem_jumpManifoldProjected_iff (γ ζ F F₀ : ℝ) :
    (γ, ζ, F, F₀) ∈ jumpManifoldProjected ↔ ∃ A₀ : ℝ, jumpFn A₀ γ ζ F F₀ = 0 := by
  simp [jumpManifoldProjected, mem_jumpManifold_iff]

/-- Repaired physical parameter projection `𝒥_{⊥,phys}` requiring a real root `A₀` of `J` at which
Eq. `(Sol2)` defines a nondegenerate nonnegative squared frequency `0 ≤ jumpFreqSq A₀ γ F F₀`. -/
def jumpManifoldProjectedPhysical : Set (ℝ × ℝ × ℝ × ℝ) :=
  {q | ∃ A₀ : ℝ, jumpFn A₀ q.1 q.2.1 q.2.2.1 q.2.2.2 = 0 ∧
    jumpFreqDen A₀ q.1 q.2.2.2 ≠ 0 ∧
    0 ≤ jumpFreqSq A₀ q.1 q.2.2.1 q.2.2.2}

/-- Definitional expansion of `Papers.arxiv_2203_05017.jumpManifoldProjectedPhysical`. -/
theorem jumpManifoldProjectedPhysical_def :
    jumpManifoldProjectedPhysical =
      {q : ℝ × ℝ × ℝ × ℝ | ∃ A₀ : ℝ, jumpFn A₀ q.1 q.2.1 q.2.2.1 q.2.2.2 = 0 ∧
        jumpFreqDen A₀ q.1 q.2.2.2 ≠ 0 ∧
        0 ≤ jumpFreqSq A₀ q.1 q.2.2.1 q.2.2.2} := by
  rfl

@[simp, grind =]
theorem mem_jumpManifoldProjectedPhysical_iff (γ ζ F F₀ : ℝ) :
    (γ, ζ, F, F₀) ∈ jumpManifoldProjectedPhysical ↔
      ∃ A₀ : ℝ, jumpFn A₀ γ ζ F F₀ = 0 ∧
        jumpFreqDen A₀ γ F₀ ≠ 0 ∧ 0 ≤ jumpFreqSq A₀ γ F F₀ := by
  rfl

/-- Inclusion of `jumpManifoldProjectedPhysical` into `jumpManifoldProjected`. -/
theorem jumpManifoldProjectedPhysical_subset :
    jumpManifoldProjectedPhysical ⊆ jumpManifoldProjected := by
  rintro ⟨γ, ζ, F, F₀⟩ h
  rw [mem_jumpManifoldProjectedPhysical_iff] at h
  rcases h with ⟨A₀, hJ, -, -⟩
  exact mem_jumpManifoldProjected_iff .. |>.mpr ⟨A₀, hJ⟩

/-- Sharp repaired characterization of vertical-tangency jumps: for `γ ≠ 0, F ≠ 0, F₀ ≠ 0`, a real
jump point `(Ω, A₀)` exists if and only if `(γ, ζ, F, F₀) ∈ jumpManifoldProjectedPhysical`. -/
theorem mem_jumpManifoldProjectedPhysical_iff_exists_isJumpPoint {γ ζ F F₀ : ℝ}
    (hγ : γ ≠ 0) (hF : F ≠ 0) (hF0 : F₀ ≠ 0) :
    (γ, ζ, F, F₀) ∈ jumpManifoldProjectedPhysical ↔
      ∃ Ω A₀ : ℝ, IsJumpPoint Ω A₀ γ ζ F F₀ := by
  rw [mem_jumpManifoldProjectedPhysical_iff]
  constructor
  · rintro ⟨A₀, hJ, hden, hnn⟩
    refine ⟨√(jumpFreqSq A₀ γ F F₀), A₀, ?_⟩
    exact (isJumpPoint_iff_jumpFn_and_sol2 hγ hF hF0).mpr ⟨hJ, hden, Real.sq_sqrt hnn⟩
  · rintro ⟨Ω, A₀, hj⟩
    obtain ⟨hJ, hden, hsol2⟩ := (isJumpPoint_iff_jumpFn_and_sol2 hγ hF hF0).mp hj
    exact ⟨A₀, hJ, hden, hsol2 ▸ sq_nonneg Ω⟩

/-- Sharp repaired characterization of physical steady-state jumps: for `γ > 0, F ≠ 0, F₀ > 0`,
`(γ, ζ, F, F₀) ∈ jumpManifoldProjectedPhysical` holds if and only if there exist `Ω > 0`, `A₀ > 0`,
and `A₁ > 0` satisfying `IsPhysicalJumpPoint Ω A₀ A₁ γ ζ F F₀`. -/
theorem mem_jumpManifoldProjectedPhysical_iff_exists_physicalJumpPoint {γ ζ F F₀ : ℝ}
    (hγ : 0 < γ) (hF : F ≠ 0) (hF0 : 0 < F₀) :
    (γ, ζ, F, F₀) ∈ jumpManifoldProjectedPhysical ↔
      ∃ Ω > 0, ∃ A₀ > 0, ∃ A₁ > 0, IsPhysicalJumpPoint Ω A₀ A₁ γ ζ F F₀ := by
  rw [mem_jumpManifoldProjectedPhysical_iff_exists_isJumpPoint hγ.ne' hF hF0.ne']
  constructor
  · rintro ⟨Ω, A₀, hj⟩
    have hj' := hj
    rw [isJumpPoint_iff] at hj'
    have hΩ_ne : Ω ≠ 0 :=
      (steadyFn_and_deriv_A0_degenerate_impossible hγ.ne' hF hF0.ne' hj'.1 hj'.2).2.2
    have hA0_pos : 0 < A₀ := pos_of_steadyFn_eq_zero hγ hF hF0 hj'.1
    have hj_abs : IsJumpPoint |Ω| A₀ γ ζ F F₀ := by
      obtain ⟨hJ, hden, hsol2⟩ := (isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0.ne').mp hj
      exact (isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0.ne').mpr
        ⟨hJ, hden, by rw [sq_abs, hsol2]⟩
    obtain ⟨A₁, hA1_pos, hphys⟩ :=
      (exists_pos_isPhysicalJumpPoint_iff_isJumpPoint hγ hF hF0).mpr hj_abs
    exact ⟨|Ω|, abs_pos.mpr hΩ_ne, A₀, hA0_pos, A₁, hA1_pos, hphys⟩
  · rintro ⟨Ω, -, A₀, -, A₁, -, hphys⟩
    exact ⟨Ω, A₀, hphys.isJumpPoint⟩

/-- Because `J(A₀)` has odd degree `21` with positive leading coefficient `4000 γ^7 ζ^2 > 0`
and positive constant term `8 ζ^2 F₀^7 > 0`, **every** parameter tuple `(γ, ζ, F, F₀)` with
`γ > 0, ζ ≠ 0, F₀ > 0` belongs to `𝒥_⊥` via a negative root `A₀ < 0`. -/
theorem mem_jumpManifoldProjected_of_pos {γ ζ F F₀ : ℝ}
    (hγ : 0 < γ) (hζ : ζ ≠ 0) (hF0 : 0 < F₀) :
    (γ, ζ, F, F₀) ∈ jumpManifoldProjected := by
  rw [mem_jumpManifoldProjected_iff]
  set P := jumpPolyA0 γ ζ F F₀
  have hlc : 0 ≤ P.leadingCoeff := by
    rw [show P = jumpPolyA0 γ ζ F F₀ from rfl, leadingCoeff_jumpPolyA0 hγ.ne' hζ]
    positivity
  have hdeg : P.natDegree = 21 := natDegree_jumpPolyA0 hγ.ne' hζ
  have hev0 : 0 < P.eval 0 := by
    rw [show P = jumpPolyA0 γ ζ F F₀ from rfl, ← jumpFn_def, jumpFn_eq_factored]
    have hz : 0 < ζ ^ 2 := sq_pos_of_ne_zero hζ
    have hf0 : 0 < F₀ ^ 7 := pow_pos hF0 7
    nlinarith [show 8 * ζ ^ 2 * (γ * 0 ^ 3 - F₀) ^ 4 * (10 * γ * 0 ^ 3 - F₀) ^ 2 *
        (5 * γ * 0 ^ 3 + F₀) + 6 * F ^ 2 * γ * 0 ^ 2 * (γ * 0 ^ 3 - F₀) ^ 3 *
        (10 * γ * 0 ^ 3 - F₀) ^ 2 - 24 * F ^ 2 * γ * ζ ^ 2 * 0 ^ 3 * (γ * 0 ^ 3 - F₀) ^ 2 *
        (10 * γ * 0 ^ 3 - F₀) * (2 * γ * 0 ^ 3 + F₀) + 9 * F ^ 4 * γ ^ 2 * 0 ^ 5 *
        (2 * γ * 0 ^ 3 + F₀) ^ 2 = 8 * ζ ^ 2 * F₀ ^ 7 by ring]
  by_contra hno
  push Not at hno
  have hvac : ∀ y : ℝ, P.IsRoot y → 0 < y := fun y hy ↦
    False.elim (hno y (by rwa [jumpFn_def]))
  have hneg := Polynomial.zero_lt_negOnePow_mul_eval_of_lt_roots_of_leadingCoeff_nonneg hvac hlc
  rw [hdeg] at hneg
  have hpow : (↑(21 : ℕ) : ℤ).negOnePow = -1 := by decide
  rw [hpow, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hneg
  linarith

/-- Necessity half of the parameter-projection claim: when `γ ≠ 0, F ≠ 0, F₀ ≠ 0`, every
vertical-tangency jump point `(Ω, A₀)` projects into `jumpManifoldProjected`. -/
theorem mem_jumpManifoldProjected_of_isJumpPoint {Ω A₀ γ ζ F F₀ : ℝ}
    (hγ : γ ≠ 0) (hF : F ≠ 0) (hF0 : F₀ ≠ 0) (hj : IsJumpPoint Ω A₀ γ ζ F F₀) :
    (γ, ζ, F, F₀) ∈ jumpManifoldProjected :=
  mem_jumpManifoldProjected_iff .. |>.mpr
    ⟨A₀, ((isJumpPoint_iff_jumpFn_and_sol2 hγ hF hF0).mp hj).1⟩

/-- Every physical jump point `(Ω, A₀, A₁)` with `γ ≠ 0, F ≠ 0, F₀ ≠ 0` projects into
`jumpManifoldProjected`. -/
theorem mem_jumpManifoldProjected_of_isPhysicalJumpPoint {Ω A₀ A₁ γ ζ F F₀ : ℝ}
    (hγ : γ ≠ 0) (hF : F ≠ 0) (hF0 : F₀ ≠ 0) (hj : IsPhysicalJumpPoint Ω A₀ A₁ γ ζ F F₀) :
    (γ, ζ, F, F₀) ∈ jumpManifoldProjected :=
  mem_jumpManifoldProjected_of_isJumpPoint hγ hF hF0 hj.isJumpPoint

/-! ### 2. Global No-Jump Threshold for Large `F₀` and Refutation of `𝒥_⊥` Sufficiency -/

private lemma quartic_young_identity (α β δ : ℝ) :
    256 * α ^ 3 * (α * δ ^ 4 - β * δ ^ 3) + 27 * β ^ 4 =
      (4 * α * δ - 3 * β) ^ 2 * (16 * α ^ 2 * δ ^ 2 + 8 * α * β * δ + 3 * β ^ 2) := by
  ring

private lemma quartic_young_pos {α β δ C₀ : ℝ}
    (hα : 0 < α) (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hgap : 27 * β ^ 4 < 256 * α ^ 3 * C₀) :
    0 < α * δ ^ 4 - β * δ ^ 3 + C₀ := by
  have hid := quartic_young_identity α β δ
  have hrhs : 0 ≤ (4 * α * δ - 3 * β) ^ 2 * (16 * α ^ 2 * δ ^ 2 + 8 * α * β * δ + 3 * β ^ 2) := by
    positivity
  have h1 : 0 < 256 * α ^ 3 * (α * δ ^ 4 - β * δ ^ 3 + C₀) := by linarith
  have ha3 : 0 < 256 * α ^ 3 := by positivity
  exact (mul_pos_iff_of_pos_left ha3).mp h1

private lemma jumpFn_ge_reduced {A₀ γ ζ F F₀ : ℝ} (hA0 : 0 ≤ A₀) :
    (8 * ζ ^ 2 * (5 * γ * A₀ ^ 3 + F₀) - 144 * ζ ^ 4 * A₀) *
          (γ * A₀ ^ 3 - F₀) ^ 4 * (10 * γ * A₀ ^ 3 - F₀) ^ 2 +
        6 * F ^ 2 * γ * A₀ ^ 2 * (γ * A₀ ^ 3 - F₀) ^ 3 * (10 * γ * A₀ ^ 3 - F₀) ^ 2 +
        8 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (2 * γ * A₀ ^ 3 + F₀) ^ 2 ≤
      jumpFn A₀ γ ζ F F₀ := by
  rw [jumpFn_eq_factored]
  have hsq : 0 ≤ A₀ * (F ^ 2 * γ * A₀ ^ 2 * (2 * γ * A₀ ^ 3 + F₀) -
      12 * ζ ^ 2 * (γ * A₀ ^ 3 - F₀) ^ 2 * (10 * γ * A₀ ^ 3 - F₀)) ^ 2 := by
    positivity
  linarith

private lemma damping_cube_lb {A₀ γ ζ F₀ : ℝ}
    (hA0 : 0 ≤ A₀) (hγ : 0 < γ) (hF0 : 0 < F₀)
    (hF0_damp : 6912 / 5 * ζ ^ 6 / γ ≤ F₀ ^ 2) :
    36 * ζ ^ 2 * A₀ ≤ 5 * γ * A₀ ^ 3 + F₀ := by
  set s := √(12 * ζ ^ 2 / (5 * γ))
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 12 * ζ ^ 2 / (5 * γ) := by
    rw [Real.sq_sqrt]
    positivity
  have hs_3z : 15 * γ * s ^ 2 = 36 * ζ ^ 2 := by
    rw [hs_sq]
    field_simp [hγ.ne']
    ring
  have h10s_sq : (10 * γ * s ^ 3) ^ 2 ≤ F₀ ^ 2 := by
    have h6 : s ^ 6 = (s ^ 2) ^ 3 := by ring
    calc
      (10 * γ * s ^ 3) ^ 2 = 100 * γ ^ 2 * s ^ 6 := by ring
      _ = 100 * γ ^ 2 * (12 * ζ ^ 2 / (5 * γ)) ^ 3 := by rw [h6, hs_sq]
      _ = 6912 / 5 * ζ ^ 6 / γ := by field_simp [hγ.ne']; ring
      _ ≤ F₀ ^ 2 := hF0_damp
  have h10s_le : 10 * γ * s ^ 3 ≤ F₀ := by
    nlinarith [sq_nonneg s]
  have hid : 5 * γ * A₀ ^ 3 + F₀ - 36 * ζ ^ 2 * A₀ =
      5 * γ * (A₀ - s) ^ 2 * (A₀ + 2 * s) + (F₀ - 10 * γ * s ^ 3) := by
    linear_combination A₀ * hs_3z
  have hpos1 : 0 ≤ 5 * γ * (A₀ - s) ^ 2 * (A₀ + 2 * s) := by positivity
  linarith

/-- General large-`F₀` no-jump threshold: for any `γ > 0, ζ ≠ 0, F ≠ 0`, whenever `F₀ > 0`
satisfies `F₀^2 ≥ (6912 / 5) * ζ^6 / γ` and `F₀^2 > (54675 / 2048) * γ * F^4 / ζ^6` (ensuring
`144 ζ^4 A₀ ≤ 4 ζ^2 (5 γ A₀^3 + F₀)` globally on `A₀ ≥ 0` and the quartic Young positivity
condition on `0 < γ A₀^3 < F₀`), `J(A₀) > 0` for all `A₀ ≥ 0` and **no real jump point exists**. -/
theorem no_jumpPoint_of_large_F0 {γ ζ F F₀ : ℝ}
    (hγ : 0 < γ) (hζ : ζ ≠ 0) (hF : F ≠ 0) (hF0 : 0 < F₀)
    (hF0_damp : 6912 / 5 * ζ ^ 6 / γ ≤ F₀ ^ 2)
    (hF0_force : 54675 / 2048 * γ * F ^ 4 / ζ ^ 6 < F₀ ^ 2) :
    (∀ A₀ : ℝ, 0 ≤ A₀ → 0 < jumpFn A₀ γ ζ F F₀) ∧
      (∀ Ω A₀ : ℝ, ¬ IsJumpPoint Ω A₀ γ ζ F F₀) := by
  have hJpos : ∀ A₀ : ℝ, 0 ≤ A₀ → 0 < jumpFn A₀ γ ζ F F₀ := by
    intro A₀ hA0
    rcases hA0.eq_or_lt with rfl | hA0_pos
    · rw [jumpFn_eq_factored]
      have hz : 0 < ζ ^ 2 := sq_pos_of_ne_zero hζ
      have hf0 : 0 < F₀ ^ 7 := pow_pos hF0 7
      have hval : 8 * ζ ^ 2 * (γ * 0 ^ 3 - F₀) ^ 4 * (10 * γ * 0 ^ 3 - F₀) ^ 2 *
          (5 * γ * 0 ^ 3 + F₀) + 6 * F ^ 2 * γ * 0 ^ 2 * (γ * 0 ^ 3 - F₀) ^ 3 *
          (10 * γ * 0 ^ 3 - F₀) ^ 2 - 24 * F ^ 2 * γ * ζ ^ 2 * 0 ^ 3 *
          (γ * 0 ^ 3 - F₀) ^ 2 * (10 * γ * 0 ^ 3 - F₀) * (2 * γ * 0 ^ 3 + F₀) +
          9 * F ^ 4 * γ ^ 2 * 0 ^ 5 * (2 * γ * 0 ^ 3 + F₀) ^ 2 = 8 * ζ ^ 2 * F₀ ^ 7 := by ring
      rw [hval]
      positivity
    · have hcube := damping_cube_lb hA0 hγ hF0 hF0_damp
      have hz2 : 0 < ζ ^ 2 := sq_pos_of_ne_zero hζ
      set u := γ * A₀ ^ 3
      have hu_pos : 0 < u := by positivity
      have hcube_u : 36 * ζ ^ 2 * A₀ ≤ 5 * u + F₀ := by
        dsimp [u]; linarith
      have hcore_lb : 4 * ζ ^ 2 * (5 * u + F₀) ≤
          8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀ := by
        have hmul : 144 * ζ ^ 4 * A₀ ≤ 4 * ζ ^ 2 * (5 * u + F₀) := by
          have : 144 * ζ ^ 4 * A₀ = 4 * ζ ^ 2 * (36 * ζ ^ 2 * A₀) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hcube_u (by positivity)
        linarith
      have hdamp_pos : 0 < 8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀ := by
        have h1 : 0 < 4 * ζ ^ 2 * (5 * u + F₀) := by positivity
        linarith
      have hred : (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) *
            (u - F₀) ^ 4 * (10 * u - F₀) ^ 2 +
          6 * F ^ 2 * γ * A₀ ^ 2 * (u - F₀) ^ 3 * (10 * u - F₀) ^ 2 +
          8 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (2 * u + F₀) ^ 2 ≤ jumpFn A₀ γ ζ F F₀ := by
        have h0 := jumpFn_ge_reduced (γ := γ) (ζ := ζ) (F := F) (F₀ := F₀) hA0
        have hid_lhs :
            (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) *
                (u - F₀) ^ 4 * (10 * u - F₀) ^ 2 +
              6 * F ^ 2 * γ * A₀ ^ 2 * (u - F₀) ^ 3 * (10 * u - F₀) ^ 2 +
              8 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (2 * u + F₀) ^ 2 =
            (8 * ζ ^ 2 * (5 * γ * A₀ ^ 3 + F₀) - 144 * ζ ^ 4 * A₀) *
                (γ * A₀ ^ 3 - F₀) ^ 4 * (10 * γ * A₀ ^ 3 - F₀) ^ 2 +
              6 * F ^ 2 * γ * A₀ ^ 2 * (γ * A₀ ^ 3 - F₀) ^ 3 * (10 * γ * A₀ ^ 3 - F₀) ^ 2 +
              8 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (2 * γ * A₀ ^ 3 + F₀) ^ 2 := by
          dsimp [u]; ring
        rw [hid_lhs]
        exact h0
      by_cases hu : F₀ ≤ u
      · have h1 : 0 ≤ (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) *
            (u - F₀) ^ 4 * (10 * u - F₀) ^ 2 := by
          have := hdamp_pos.le
          positivity
        have h2 : 0 ≤ 6 * F ^ 2 * γ * A₀ ^ 2 * (u - F₀) ^ 3 * (10 * u - F₀) ^ 2 := by
          have : 0 ≤ u - F₀ := sub_nonneg.mpr hu
          positivity
        have h4 : 0 < 8 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (2 * u + F₀) ^ 2 := by positivity
        linarith
      · push Not at hu
        have hδ : 0 < F₀ - u := sub_pos.mpr hu
        by_cases h10 : 10 * u - F₀ = 0
        · have h4 : 0 < 8 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (2 * u + F₀) ^ 2 := by positivity
          have hzero1 : (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) *
              (u - F₀) ^ 4 * (10 * u - F₀) ^ 2 = 0 := by rw [h10]; ring
          have hzero2 : 6 * F ^ 2 * γ * A₀ ^ 2 * (u - F₀) ^ 3 * (10 * u - F₀) ^ 2 = 0 := by
            rw [h10]; ring
          linarith
        · have h10_sq : 0 < (10 * u - F₀) ^ 2 := sq_pos_of_ne_zero h10
          set α := (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) * (10 * u - F₀) ^ 2
          set β := 6 * F ^ 2 * γ * A₀ ^ 2 * (10 * u - F₀) ^ 2
          set C₀ := 8 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (2 * u + F₀) ^ 2
          have hα_lb : 4 * ζ ^ 2 * (5 * u + F₀) * (10 * u - F₀) ^ 2 ≤ α :=
            mul_le_mul_of_nonneg_right hcore_lb h10_sq.le
          have hα_pos : 0 < α := by
            have : 0 < 4 * ζ ^ 2 * (5 * u + F₀) * (10 * u - F₀) ^ 2 := by positivity
            linarith
          have hβ_nn : 0 ≤ β := by positivity
          have h10_le : (10 * u - F₀) ^ 2 ≤ 100 * F₀ ^ 2 := by
            have h1 : -(10 * F₀) ≤ 10 * u - F₀ := by linarith
            have h2 : 10 * u - F₀ ≤ 10 * F₀ := by linarith
            nlinarith
          have hF0_force' : 54675 / 2048 * γ * F ^ 4 < F₀ ^ 2 * ζ ^ 6 := by
            have hz6 : 0 < ζ ^ 6 := by positivity
            have := mul_lt_mul_of_pos_right hF0_force hz6
            rwa [div_mul_cancel₀ _ hz6.ne'] at this
          have hcoef : 3499200 * (γ * F ^ 4) < 131072 * (F₀ ^ 2 * ζ ^ 6) := by linarith
          have hgap : 27 * β ^ 4 < 256 * α ^ 3 * C₀ := by
            have hα_pow : (4 * ζ ^ 2 * F₀ * (10 * u - F₀) ^ 2) ^ 3 ≤ α ^ 3 := by
              have h5 : F₀ ≤ 5 * u + F₀ := by linarith
              have hle : 4 * ζ ^ 2 * F₀ * (10 * u - F₀) ^ 2 ≤
                  4 * ζ ^ 2 * (5 * u + F₀) * (10 * u - F₀) ^ 2 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (by positivity))
                  h10_sq.le
              exact pow_le_pow_left₀ (by positivity) (hle.trans hα_lb) 3
            have hC0_lb : 8 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * F₀ ^ 2 ≤ C₀ := by
              have h2u : F₀ ≤ 2 * u + F₀ := by linarith
              have hsq2 : F₀ ^ 2 ≤ (2 * u + F₀) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_left hsq2 (by positivity)
            have hrhs_lb :
                131072 * ζ ^ 6 * F₀ ^ 5 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (10 * u - F₀) ^ 6 ≤
                  256 * α ^ 3 * C₀ := by
              have hlhs_id :
                  131072 * ζ ^ 6 * F₀ ^ 5 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (10 * u - F₀) ^ 6 =
                    256 * (4 * ζ ^ 2 * F₀ * (10 * u - F₀) ^ 2) ^ 3 *
                      (8 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * F₀ ^ 2) := by
                ring
              rw [hlhs_id]
              exact mul_le_mul (mul_le_mul_of_nonneg_left hα_pow (by norm_num))
                hC0_lb (by positivity) (by positivity)
            have hlhs_ub :
                27 * β ^ 4 ≤
                  3499200 * F ^ 8 * γ ^ 3 * A₀ ^ 5 * F₀ ^ 3 * (10 * u - F₀) ^ 6 := by
              have hid : 27 * β ^ 4 =
                  (34992 * F ^ 8 * γ ^ 3 * A₀ ^ 5) * (u * (10 * u - F₀) ^ 2) *
                    (10 * u - F₀) ^ 6 := by
                simp only [β, u]
                ring
              have hc_nn : 0 ≤ 34992 * F ^ 8 * γ ^ 3 * A₀ ^ 5 := by positivity
              have hp6_nn : 0 ≤ (10 * u - F₀) ^ 6 := by positivity
              have hmul1 : u * (10 * u - F₀) ^ 2 ≤ F₀ * (100 * F₀ ^ 2) :=
                mul_le_mul hu.le h10_le (sq_nonneg _) hF0.le
              have hcomm :
                  (34992 * F ^ 8 * γ ^ 3 * A₀ ^ 5) * (u * (10 * u - F₀) ^ 2) *
                      (10 * u - F₀) ^ 6 ≤
                    (34992 * F ^ 8 * γ ^ 3 * A₀ ^ 5) * (F₀ * (100 * F₀ ^ 2)) *
                      (10 * u - F₀) ^ 6 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmul1 hc_nn) hp6_nn
              rw [hid]
              linarith [show (34992 * F ^ 8 * γ ^ 3 * A₀ ^ 5) * (F₀ * (100 * F₀ ^ 2)) *
                  (10 * u - F₀) ^ 6 =
                3499200 * F ^ 8 * γ ^ 3 * A₀ ^ 5 * F₀ ^ 3 * (10 * u - F₀) ^ 6 by ring]
            have hfac_pos : 0 < F ^ 4 * γ ^ 2 * A₀ ^ 5 * F₀ ^ 3 * (10 * u - F₀) ^ 6 := by
              have hF4 : 0 < F ^ 4 := by positivity
              have hp6 : 0 < (10 * u - F₀) ^ 6 := by positivity
              positivity
            have hstrict :
                3499200 * F ^ 8 * γ ^ 3 * A₀ ^ 5 * F₀ ^ 3 * (10 * u - F₀) ^ 6 <
                  131072 * ζ ^ 6 * F₀ ^ 5 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (10 * u - F₀) ^ 6 := by
              have hlhs_f :
                  3499200 * F ^ 8 * γ ^ 3 * A₀ ^ 5 * F₀ ^ 3 * (10 * u - F₀) ^ 6 =
                    (3499200 * (γ * F ^ 4)) *
                      (F ^ 4 * γ ^ 2 * A₀ ^ 5 * F₀ ^ 3 * (10 * u - F₀) ^ 6) := by ring
              have hrhs_f :
                  131072 * ζ ^ 6 * F₀ ^ 5 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (10 * u - F₀) ^ 6 =
                    (131072 * (F₀ ^ 2 * ζ ^ 6)) *
                      (F ^ 4 * γ ^ 2 * A₀ ^ 5 * F₀ ^ 3 * (10 * u - F₀) ^ 6) := by ring
              rw [hlhs_f, hrhs_f]
              exact mul_lt_mul_of_pos_right hcoef hfac_pos
            linarith
          have hq := quartic_young_pos hα_pos hβ_nn hδ.le hgap
          have hform : α * (F₀ - u) ^ 4 - β * (F₀ - u) ^ 3 + C₀ =
              (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) *
                (u - F₀) ^ 4 * (10 * u - F₀) ^ 2 +
              6 * F ^ 2 * γ * A₀ ^ 2 * (u - F₀) ^ 3 * (10 * u - F₀) ^ 2 + C₀ := by
            simp only [α, β, C₀]
            ring
          linarith
  refine ⟨hJpos, ?_⟩
  intro Ω A₀ hj
  have hj' := hj
  rw [isJumpPoint_iff] at hj'
  have hposA0 : 0 < A₀ := pos_of_steadyFn_eq_zero hγ hF hF0 hj'.1
  have hJ0 : jumpFn A₀ γ ζ F F₀ = 0 :=
    ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0.ne').mp hj).1
  have hJpos_A0 := hJpos A₀ hposA0.le
  linarith

private lemma benchmark_u_bound {u : ℝ} (hu_pos : 0 < u) :
    (34992 : ℝ) * (1 / 10000) * (783 / 10000) * u * (10 * u - 8) ^ 2 <
      2048 * (1 / 200 * (5 * u + 7)) ^ 3 * (2 * u + 8) ^ 2 := by
  have hid :
      (2048 : ℝ) * (1 / 200 * (5 * u + 7)) ^ 3 * (2 * u + 8) ^ 2 -
          (34992 : ℝ) * (1 / 10000) * (783 / 10000) * u * (10 * u - 8) ^ 2 =
        (3 / 2 * u ^ 2 - 15 / 2 * u + 1 / 4) ^ 2 +
          u * (3 / 10 * u ^ 2 - 5 / 4 * u) ^ 2 +
          1389303 / 250000 +
          1667039 / 1562500 * u +
          141557 / 78125 * u ^ 2 +
          160051 / 250000 * u ^ 3 +
          77 / 1250 * u ^ 4 +
          19 / 500 * u ^ 5 := by
    ring
  have hpos :
      0 < (3 / 2 * u ^ 2 - 15 / 2 * u + 1 / 4) ^ 2 +
          u * (3 / 10 * u ^ 2 - 5 / 4 * u) ^ 2 +
          1389303 / 250000 +
          1667039 / 1562500 * u +
          141557 / 78125 * u ^ 2 +
          160051 / 250000 * u ^ 3 +
          77 / 1250 * u ^ 4 +
          19 / 500 * u ^ 5 := by
    positivity
  linarith

/-- Benchmark cubic stiffness parameter `783 / 10000` (`0.0783`). -/
noncomputable def benchmarkGamma : ℝ := 783 / 10000

/-- Definitional expansion of `Papers.arxiv_2203_05017.benchmarkGamma`. -/
theorem benchmarkGamma_def : benchmarkGamma = 783 / 10000 := by rfl

/-- Benchmark linear damping parameter `25 / 1000` (`0.025`). -/
noncomputable def benchmarkZeta : ℝ := 25 / 1000

/-- Definitional expansion of `Papers.arxiv_2203_05017.benchmarkZeta`. -/
theorem benchmarkZeta_def : benchmarkZeta = 25 / 1000 := by rfl

/-- Benchmark periodic forcing amplitude `1 / 10` (`0.1`). -/
noncomputable def benchmarkF : ℝ := 1 / 10

/-- Definitional expansion of `Papers.arxiv_2203_05017.benchmarkF`. -/
theorem benchmarkF_def : benchmarkF = 1 / 10 := by rfl

/-- Concrete no-jump verification at the benchmark `F₀ = 8` (`γ = 0.0783`, `ζ = 0.025`,
`F = 0.1`): `0 < jumpFn A₀` for all `A₀ ≥ 0` and no real jump points exist. -/
theorem no_jumpPoint_benchmark_F0_8 :
    let γ : ℝ := 783 / 10000
    let ζ : ℝ := 25 / 1000
    let F : ℝ := 1 / 10
    let F₀ : ℝ := 8
    (∀ A₀ : ℝ, 0 ≤ A₀ → 0 < jumpFn A₀ γ ζ F F₀) ∧
      (∀ Ω A₀ : ℝ, ¬ IsJumpPoint Ω A₀ γ ζ F F₀) := by
  intro γ ζ F F₀
  have hγ : 0 < γ := by norm_num [γ]
  have hζ : ζ ≠ 0 := by norm_num [ζ]
  have hF : F ≠ 0 := by norm_num [F]
  have hF0 : 0 < F₀ := by norm_num [F₀]
  have hdamp : 6912 / 5 * ζ ^ 6 / γ ≤ F₀ ^ 2 := by norm_num [γ, ζ, F₀]
  have hJpos : ∀ A₀ : ℝ, 0 ≤ A₀ → 0 < jumpFn A₀ γ ζ F F₀ := by
    intro A₀ hA0
    rcases hA0.eq_or_lt with rfl | hA0_pos
    · rw [jumpFn_eq_factored]
      norm_num [γ, ζ, F, F₀]
    · have hcube := damping_cube_lb hA0 hγ hF0 hdamp
      set u := γ * A₀ ^ 3
      have hu_pos : 0 < u := by positivity
      have hcube_u : 36 * ζ ^ 2 * A₀ ≤ 5 * u + F₀ := by dsimp [u]; linarith
      have hcore_lb : 4 * ζ ^ 2 * (5 * u + F₀) ≤
          8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀ := by
        have hmul : 144 * ζ ^ 4 * A₀ ≤ 4 * ζ ^ 2 * (5 * u + F₀) := by
          have : 144 * ζ ^ 4 * A₀ = 4 * ζ ^ 2 * (36 * ζ ^ 2 * A₀) := by ring
          rw [this]
          exact mul_le_mul_of_nonneg_left hcube_u (by positivity)
        linarith
      have hdamp_pos : 0 < 8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀ := by
        have h1 : 0 < 4 * ζ ^ 2 * (5 * u + F₀) := by positivity
        linarith
      have hred : (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) *
            (u - F₀) ^ 4 * (10 * u - F₀) ^ 2 +
          6 * F ^ 2 * γ * A₀ ^ 2 * (u - F₀) ^ 3 * (10 * u - F₀) ^ 2 +
          8 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (2 * u + F₀) ^ 2 ≤ jumpFn A₀ γ ζ F F₀ := by
        have h0 := jumpFn_ge_reduced (γ := γ) (ζ := ζ) (F := F) (F₀ := F₀) hA0
        have hid_lhs :
            (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) *
                (u - F₀) ^ 4 * (10 * u - F₀) ^ 2 +
              6 * F ^ 2 * γ * A₀ ^ 2 * (u - F₀) ^ 3 * (10 * u - F₀) ^ 2 +
              8 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (2 * u + F₀) ^ 2 =
            (8 * ζ ^ 2 * (5 * γ * A₀ ^ 3 + F₀) - 144 * ζ ^ 4 * A₀) *
                (γ * A₀ ^ 3 - F₀) ^ 4 * (10 * γ * A₀ ^ 3 - F₀) ^ 2 +
              6 * F ^ 2 * γ * A₀ ^ 2 * (γ * A₀ ^ 3 - F₀) ^ 3 * (10 * γ * A₀ ^ 3 - F₀) ^ 2 +
              8 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (2 * γ * A₀ ^ 3 + F₀) ^ 2 := by
          dsimp [u]; ring
        rw [hid_lhs]
        exact h0
      by_cases hu : F₀ ≤ u
      · have h1 : 0 ≤ (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) *
            (u - F₀) ^ 4 * (10 * u - F₀) ^ 2 := by
          have := hdamp_pos.le
          positivity
        have h2 : 0 ≤ 6 * F ^ 2 * γ * A₀ ^ 2 * (u - F₀) ^ 3 * (10 * u - F₀) ^ 2 := by
          have : 0 ≤ u - F₀ := sub_nonneg.mpr hu
          positivity
        have h4 : 0 < 8 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (2 * u + F₀) ^ 2 := by positivity
        linarith
      · push Not at hu
        have hδ : 0 < F₀ - u := sub_pos.mpr hu
        have hA0_lt5 : A₀ < 5 := by
          by_contra! h5
          have : F₀ < u := by
            have : (5 : ℝ) ^ 3 ≤ A₀ ^ 3 := pow_le_pow_left₀ (by norm_num) h5 3
            dsimp [u, γ, F₀] at *
            linarith
          linarith
        have h144 : 144 * ζ ^ 4 * A₀ < 1 / 1000 := by
          dsimp [ζ]
          linarith
        by_cases h10 : 10 * u - F₀ = 0
        · have h4 : 0 < 8 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (2 * u + F₀) ^ 2 := by positivity
          have hzero1 : (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) *
              (u - F₀) ^ 4 * (10 * u - F₀) ^ 2 = 0 := by rw [h10]; ring
          have hzero2 : 6 * F ^ 2 * γ * A₀ ^ 2 * (u - F₀) ^ 3 * (10 * u - F₀) ^ 2 = 0 := by
            rw [h10]; ring
          linarith
        · have h10_sq : 0 < (10 * u - F₀) ^ 2 := sq_pos_of_ne_zero h10
          set α := (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) * (10 * u - F₀) ^ 2
          set β := 6 * F ^ 2 * γ * A₀ ^ 2 * (10 * u - F₀) ^ 2
          set C₀ := 8 * F ^ 4 * γ ^ 2 * A₀ ^ 5 * (2 * u + F₀) ^ 2
          have hα_lb : 4 * ζ ^ 2 * (5 * u + F₀) * (10 * u - F₀) ^ 2 ≤ α :=
            mul_le_mul_of_nonneg_right hcore_lb h10_sq.le
          have hα_pos : 0 < α := by
            have : 0 < 4 * ζ ^ 2 * (5 * u + F₀) * (10 * u - F₀) ^ 2 := by positivity
            linarith
          have hβ_nn : 0 ≤ β := by positivity
          have hcoef_core : (1 / 200) * (5 * u + 7) <
              8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀ := by
            have hz2 : 8 * ζ ^ 2 = 1 / 200 := by simp only [ζ]; norm_num
            rw [hz2]
            dsimp [F₀]
            linarith
          have hsub_lb : (1 / 200 * (5 * u + 7)) ^ 3 * (2 * u + 8) ^ 2 <
              (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) ^ 3 * (2 * u + F₀) ^ 2 := by
            have h0 : 0 < 1 / 200 * (5 * u + 7) := by positivity
            have hp3 : (1 / 200 * (5 * u + 7)) ^ 3 <
                (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) ^ 3 :=
              pow_lt_pow_left₀ hcoef_core h0.le (by norm_num)
            have h2u : (2 * u + 8) ^ 2 = (2 * u + F₀) ^ 2 := by dsimp [F₀]
            rw [h2u]
            exact mul_lt_mul_of_pos_right hp3 (by positivity)
          have hu_bound := benchmark_u_bound hu_pos
          have hgap_u :
              34992 * F ^ 4 * γ * u * (10 * u - F₀) ^ 2 <
                2048 * (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) ^ 3 * (2 * u + F₀) ^ 2 := by
            have hstep : (2048 : ℝ) * (1 / 200 * (5 * u + 7)) ^ 3 * (2 * u + 8) ^ 2 <
                2048 * (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) ^ 3 * (2 * u + F₀) ^ 2 := by
              linarith [hsub_lb]
            have hid_l : 34992 * F ^ 4 * γ * u * (10 * u - F₀) ^ 2 =
                (34992 : ℝ) * (1 / 10000) * (783 / 10000) * u * (10 * u - 8) ^ 2 := by
              dsimp [F, γ, F₀]; ring
            rw [hid_l]
            exact lt_trans hu_bound hstep
          have hfac_pos : 0 < F ^ 4 * γ ^ 2 * A₀ ^ 5 * (10 * u - F₀) ^ 6 := by
            have hF4 : 0 < F ^ 4 := by positivity
            have hγ2 : 0 < γ ^ 2 := by positivity
            have hp6 : 0 < (10 * u - F₀) ^ 6 := by positivity
            positivity
          have hgap : 27 * β ^ 4 < 256 * α ^ 3 * C₀ := by
            have hlhs_id : 27 * β ^ 4 =
                (34992 * F ^ 4 * γ * u * (10 * u - F₀) ^ 2) *
                  (F ^ 4 * γ ^ 2 * A₀ ^ 5 * (10 * u - F₀) ^ 6) := by
              simp only [β, u]
              ring
            have hrhs_id : 256 * α ^ 3 * C₀ =
                (2048 * (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) ^ 3 * (2 * u + F₀) ^ 2) *
                  (F ^ 4 * γ ^ 2 * A₀ ^ 5 * (10 * u - F₀) ^ 6) := by
              simp only [α, C₀]
              ring
            rw [hlhs_id, hrhs_id]
            exact mul_lt_mul_of_pos_right hgap_u hfac_pos
          have hq := quartic_young_pos hα_pos hβ_nn hδ.le hgap
          have hform : α * (F₀ - u) ^ 4 - β * (F₀ - u) ^ 3 + C₀ =
              (8 * ζ ^ 2 * (5 * u + F₀) - 144 * ζ ^ 4 * A₀) *
                (u - F₀) ^ 4 * (10 * u - F₀) ^ 2 +
              6 * F ^ 2 * γ * A₀ ^ 2 * (u - F₀) ^ 3 * (10 * u - F₀) ^ 2 + C₀ := by
            simp only [α, β, C₀]
            ring
          linarith
  refine ⟨hJpos, ?_⟩
  intro Ω A₀ hj
  have hj' := hj
  rw [isJumpPoint_iff] at hj'
  have hposA0 : 0 < A₀ := pos_of_steadyFn_eq_zero hγ hF hF0 hj'.1
  have hJ0 : jumpFn A₀ γ ζ F F₀ = 0 :=
    ((isJumpPoint_iff_jumpFn_and_sol2 hγ.ne' hF hF0.ne').mp hj).1
  have hJpos_A0 := hJpos A₀ hposA0.le
  linarith

/-- Erratum witness for the sufficiency claim on `𝒥_⊥` (`Duffing1-2-3-v6b.tex`, lines 312–315):
the parameter tuple `(γ, ζ, F, F₀) = (0.0783, 0.025, 0.1, 8)` belongs to `jumpManifoldProjected`
(since `J` has a negative real root `A₀ < 0`), yet it does not belong to
`jumpManifoldProjectedPhysical` and no real or physical jump point exists. -/
theorem erratum_jumpManifoldProjected_counterexample :
    ((783 / 10000 : ℝ), (25 / 1000 : ℝ), (1 / 10 : ℝ), (8 : ℝ)) ∈ jumpManifoldProjected ∧
      ((783 / 10000 : ℝ), (25 / 1000 : ℝ), (1 / 10 : ℝ), (8 : ℝ)) ∉
        jumpManifoldProjectedPhysical ∧
      (∀ Ω A₀ : ℝ, ¬ IsJumpPoint Ω A₀ (783 / 10000) (25 / 1000) (1 / 10) 8) ∧
      (∀ Ω A₀ A₁ : ℝ, ¬ IsPhysicalJumpPoint Ω A₀ A₁ (783 / 10000) (25 / 1000) (1 / 10) 8) := by
  have hmem : ((783 / 10000 : ℝ), (25 / 1000 : ℝ), (1 / 10 : ℝ), (8 : ℝ)) ∈
      jumpManifoldProjected :=
    mem_jumpManifoldProjected_of_pos (by norm_num) (by norm_num) (by norm_num)
  have hno := no_jumpPoint_benchmark_F0_8.2
  have hnmem : ((783 / 10000 : ℝ), (25 / 1000 : ℝ), (1 / 10 : ℝ), (8 : ℝ)) ∉
      jumpManifoldProjectedPhysical := by
    rw [mem_jumpManifoldProjectedPhysical_iff_exists_isJumpPoint
      (by norm_num) (by norm_num) (by norm_num)]
    rintro ⟨Ω, A₀, hj⟩
    exact hno Ω A₀ hj
  refine ⟨hmem, hnmem, hno, ?_⟩
  intro Ω A₀ A₁ hphys
  exact hno Ω A₀ hphys.isJumpPoint

end Papers.arxiv_2203_05017
