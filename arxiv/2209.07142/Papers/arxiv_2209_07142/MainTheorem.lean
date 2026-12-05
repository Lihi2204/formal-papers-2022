module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhishek Das, "Explicit structure of the vanishing viscosity limits with initial data consisting
of delta-distributions starting from two point sources", arXiv:2209.07142 (v1),
https://arxiv.org/abs/2209.07142. Original paper copyright (c) 2022 Abhishek Das, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_07142.ViscousInitialTrace
public import Papers.arxiv_2209_07142.Case1Limit
public import Papers.arxiv_2209_07142.Case2Limit
public import Papers.arxiv_2209_07142.Case2Errata
public import Papers.arxiv_2209_07142.Case3Limit
public import Papers.arxiv_2209_07142.Case4Limit
public import Papers.arxiv_2209_07142.Case5Limit
public import Papers.arxiv_2209_07142.Case6Limit

/-!
# Unified Six-Case Vanishing Viscosity Theorem for Two-Delta Zero-Pressure Gas Dynamics

This module unifies the six parameter regimes of the main theorem in Abhishek Das's paper
`arXiv:2209.07142v1` for the modified adhesion approximation to one-dimensional zero-pressure gas
dynamics with two-point-source initial data
`u|_{t=0} = u_a δ_{x=a} + u_b δ_{x=b}`, `ρ|_{t=0} = ρ_c δ_{x=c} + ρ_d δ_{x=d}` (`a < c < b < d`,
`u_a ≠ 0`, `u_b ≠ 0`):

* `twoDeltaVelocity`: unified piecewise limit velocity `u(x, t)` across Cases 1–6.
* `twoDeltaDensityPairingUnified`, `twoDeltaDensityDistUnified`: unified spacetime Dirac-measure
  limit density `ρ = ρ_c δ_{x = γ_c(t)} + ρ_d δ_{x = γ_d(t)}` across Cases 1–6 (incorporating
  the repaired switching times in Case 2).
* `vanishing_viscosity_two_delta`: main theorem establishing exact viscous Burgers and continuity
  PDEs (`viscousVelocity_pde`, `viscousDensity_pde`), distributional initial traces as `t → 0⁺`
  (`tendsto_viscousVelocity_integral_nhdsGT_zero`, `tendsto_viscousDensity_integral_nhdsGT_zero`),
  global Lebesgue a.e. velocity convergence at every `t > 0`, and spacetime distributional density
  convergence against both compactly supported `C¹` test functions and Mathlib test functions
  `𝓓(upperHalfPlane, ℝ)`.
* Joint non-vacuity checks (`case1_nonvacuous`, `case2_sub1_nonvacuous`, `case2_sub2_nonvacuous`,
  `case2_sub3_nonvacuous`, `case3_sub1_nonvacuous`, `case3_sub2_nonvacuous`,
  `case3_sub3_nonvacuous`, `case4_sub1_nonvacuous`, `case4_sub2_nonvacuous`,
  `case4_sub3_nonvacuous`, `case5_sub1_nonvacuous`, `case5_sub2_nonvacuous`,
  `case5_sub3_nonvacuous`, `case6_nonvacuous`) instantiating `vanishing_viscosity_two_delta` and
  the case/subcase curves on explicit non-degenerate parameters `a < c < b < d`, `u_a ≠ 0`,
  `u_b ≠ 0`.

## Main declarations

* `Papers.arxiv_2209_07142.twoDeltaVelocity`: unified limit velocity profile across Cases 1–6.
* `Papers.arxiv_2209_07142.twoDeltaDensityPairingUnified`,
  `Papers.arxiv_2209_07142.twoDeltaDensityDistUnified`: unified limit two-delta density
  pairings and distributions across Cases 1–6.
* `Papers.arxiv_2209_07142.vanishing_viscosity_two_delta`: main six-case vanishing-viscosity
  theorem.

## Source correspondence

* `Interaction_between_two_delta_waves.tex`
  (`arXiv:2209.07142v1`): Section 2, main theorem (lines 296–801).

## Formalization Notes

In Case 2 (`arXiv:2209.07142v1`, lines 358–391 and 431–435), `t_{a,2}` and `t_{c,3}` carry
`(d - a)^2` instead of `(b - a)^2` (`t*`), and Subcase 3 `t_d` carries `(d - b)^2 / (2 u_b)`
instead of `(d - a)^2 / (2 (u_a + u_b))`. `twoDeltaDensityPairingUnified` and
`twoDeltaDensityDistUnified` use the repaired curves `case2GammaC` and `case2GammaD`; see
`Case2Errata.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Distributions Topology

namespace Papers.arxiv_2209_07142

/-! ### 1. Unified Limit Velocity and Two-Delta Density Across Cases 1–6 -/

section UnifiedDefinitions

/-- Unified vanishing-viscosity limit velocity `u(x, t)` across Cases 1–6:
* Case 1 (`u_a < 0`, `u_b > 0`): `case1Velocity`;
* Case 2 (`u_a > 0`, `u_b > 0`): `case2Velocity`;
* Case 3 (`u_a > 0`, `u_b < 0`, `u_a + u_b > 0`): `case3Velocity`;
* Case 4 (`u_a > 0`, `u_b < 0`, `u_a + u_b < 0`): `case4Velocity`;
* Case 5 (`u_a > 0`, `u_b < 0`, `u_a + u_b = 0`): `case5Velocity`;
* Case 6 (`u_a < 0`, `u_b < 0`): `case6Velocity`. -/
def twoDeltaVelocity (a b u_a u_b x t : ℝ) : ℝ :=
  if u_a < 0 ∧ 0 < u_b then case1Velocity a b u_a u_b x t
  else if 0 < u_a ∧ 0 < u_b then case2Velocity a b u_a u_b x t
  else if 0 < u_a ∧ u_b < 0 ∧ 0 < u_a + u_b then case3Velocity a b u_a u_b x t
  else if 0 < u_a ∧ u_b < 0 ∧ u_a + u_b < 0 then case4Velocity a b u_a u_b x t
  else if 0 < u_a ∧ u_b < 0 ∧ u_a + u_b = 0 then case5Velocity a b u_a u_b x t
  else case6Velocity a b u_a u_b x t

/-- Unfolding lemma for `twoDeltaVelocity`. -/
theorem twoDeltaVelocity_def (a b u_a u_b x t : ℝ) :
    twoDeltaVelocity a b u_a u_b x t =
      if u_a < 0 ∧ 0 < u_b then case1Velocity a b u_a u_b x t
      else if 0 < u_a ∧ 0 < u_b then case2Velocity a b u_a u_b x t
      else if 0 < u_a ∧ u_b < 0 ∧ 0 < u_a + u_b then case3Velocity a b u_a u_b x t
      else if 0 < u_a ∧ u_b < 0 ∧ u_a + u_b < 0 then case4Velocity a b u_a u_b x t
      else if 0 < u_a ∧ u_b < 0 ∧ u_a + u_b = 0 then case5Velocity a b u_a u_b x t
      else case6Velocity a b u_a u_b x t := by
  rfl

/-- Unified spacetime distributional pairing `⟨ρ_c δ_{x = γ_c(t)} + ρ_d δ_{x = γ_d(t)}, φ⟩`
across Cases 1–6. -/
def twoDeltaDensityPairingUnified (a c b d u_a u_b ρ_c ρ_d : ℝ) (φ : ℝ → ℝ → ℝ) : ℝ :=
  if u_a < 0 ∧ 0 < u_b then
    twoDeltaDensityPairing ρ_c ρ_d (case1GammaC c) (case1GammaD b d u_b) φ
  else if 0 < u_a ∧ 0 < u_b then
    twoDeltaDensityPairing ρ_c ρ_d (case2GammaC a c b u_a u_b) (case2GammaD a b d u_a u_b) φ
  else if 0 < u_a ∧ u_b < 0 ∧ 0 < u_a + u_b then
    twoDeltaDensityPairing ρ_c ρ_d (case3GammaC a c b u_a u_b) (case3GammaD a d u_a u_b) φ
  else if 0 < u_a ∧ u_b < 0 ∧ u_a + u_b < 0 then
    twoDeltaDensityPairing ρ_c ρ_d (case4GammaC a c b u_a u_b) (case4GammaD d) φ
  else if 0 < u_a ∧ u_b < 0 ∧ u_a + u_b = 0 then
    twoDeltaDensityPairing ρ_c ρ_d (case5GammaC a c b u_a u_b) (case5GammaD d) φ
  else
    twoDeltaDensityPairing ρ_c ρ_d (case6GammaC a c b u_a u_b) (case6GammaD d) φ

/-- Unfolding lemma for `twoDeltaDensityPairingUnified`. -/
theorem twoDeltaDensityPairingUnified_def (a c b d u_a u_b ρ_c ρ_d : ℝ) (φ : ℝ → ℝ → ℝ) :
    twoDeltaDensityPairingUnified a c b d u_a u_b ρ_c ρ_d φ =
      if u_a < 0 ∧ 0 < u_b then
        twoDeltaDensityPairing ρ_c ρ_d (case1GammaC c) (case1GammaD b d u_b) φ
      else if 0 < u_a ∧ 0 < u_b then
        twoDeltaDensityPairing ρ_c ρ_d (case2GammaC a c b u_a u_b) (case2GammaD a b d u_a u_b) φ
      else if 0 < u_a ∧ u_b < 0 ∧ 0 < u_a + u_b then
        twoDeltaDensityPairing ρ_c ρ_d (case3GammaC a c b u_a u_b) (case3GammaD a d u_a u_b) φ
      else if 0 < u_a ∧ u_b < 0 ∧ u_a + u_b < 0 then
        twoDeltaDensityPairing ρ_c ρ_d (case4GammaC a c b u_a u_b) (case4GammaD d) φ
      else if 0 < u_a ∧ u_b < 0 ∧ u_a + u_b = 0 then
        twoDeltaDensityPairing ρ_c ρ_d (case5GammaC a c b u_a u_b) (case5GammaD d) φ
      else
        twoDeltaDensityPairing ρ_c ρ_d (case6GammaC a c b u_a u_b) (case6GammaD d) φ := by
  rfl

/-- Unified limit density distribution `ρ_c • δ_{x = γ_c(t)} + ρ_d • δ_{x = γ_d(t)}` in
`𝓓'(upperHalfPlane, ℝ)` across Cases 1–6. -/
def twoDeltaDensityDistUnified (a c b d u_a u_b ρ_c ρ_d : ℝ) : 𝓓'(upperHalfPlane, ℝ) :=
  if u_a < 0 ∧ 0 < u_b then
    twoDeltaDensityDist ρ_c ρ_d (case1GammaC c) (case1GammaD b d u_b)
      (measurable_case1GammaC c) (measurable_case1GammaD b d u_b)
  else if 0 < u_a ∧ 0 < u_b then
    twoDeltaDensityDist ρ_c ρ_d (case2GammaC a c b u_a u_b) (case2GammaD a b d u_a u_b)
      (measurable_case2GammaC a c b u_a u_b) (measurable_case2GammaD a b d u_a u_b)
  else if 0 < u_a ∧ u_b < 0 ∧ 0 < u_a + u_b then
    twoDeltaDensityDist ρ_c ρ_d (case3GammaC a c b u_a u_b) (case3GammaD a d u_a u_b)
      (measurable_case3GammaC a c b u_a u_b) (measurable_case3GammaD a d u_a u_b)
  else if 0 < u_a ∧ u_b < 0 ∧ u_a + u_b < 0 then
    twoDeltaDensityDist ρ_c ρ_d (case4GammaC a c b u_a u_b) (case4GammaD d)
      (measurable_case4GammaC a c b u_a u_b) (measurable_case4GammaD d)
  else if 0 < u_a ∧ u_b < 0 ∧ u_a + u_b = 0 then
    twoDeltaDensityDist ρ_c ρ_d (case5GammaC a c b u_a u_b) (case5GammaD d)
      (measurable_case5GammaC a c b u_a u_b) (measurable_case5GammaD d)
  else
    twoDeltaDensityDist ρ_c ρ_d (case6GammaC a c b u_a u_b) (case6GammaD d)
      (measurable_case6GammaC a c b u_a u_b) (measurable_case6GammaD d)

/-- Unfolding lemma for `twoDeltaDensityDistUnified`. -/
theorem twoDeltaDensityDistUnified_def (a c b d u_a u_b ρ_c ρ_d : ℝ) :
    twoDeltaDensityDistUnified a c b d u_a u_b ρ_c ρ_d =
      if u_a < 0 ∧ 0 < u_b then
        twoDeltaDensityDist ρ_c ρ_d (case1GammaC c) (case1GammaD b d u_b)
          (measurable_case1GammaC c) (measurable_case1GammaD b d u_b)
      else if 0 < u_a ∧ 0 < u_b then
        twoDeltaDensityDist ρ_c ρ_d (case2GammaC a c b u_a u_b) (case2GammaD a b d u_a u_b)
          (measurable_case2GammaC a c b u_a u_b) (measurable_case2GammaD a b d u_a u_b)
      else if 0 < u_a ∧ u_b < 0 ∧ 0 < u_a + u_b then
        twoDeltaDensityDist ρ_c ρ_d (case3GammaC a c b u_a u_b) (case3GammaD a d u_a u_b)
          (measurable_case3GammaC a c b u_a u_b) (measurable_case3GammaD a d u_a u_b)
      else if 0 < u_a ∧ u_b < 0 ∧ u_a + u_b < 0 then
        twoDeltaDensityDist ρ_c ρ_d (case4GammaC a c b u_a u_b) (case4GammaD d)
          (measurable_case4GammaC a c b u_a u_b) (measurable_case4GammaD d)
      else if 0 < u_a ∧ u_b < 0 ∧ u_a + u_b = 0 then
        twoDeltaDensityDist ρ_c ρ_d (case5GammaC a c b u_a u_b) (case5GammaD d)
          (measurable_case5GammaC a c b u_a u_b) (measurable_case5GammaD d)
      else
        twoDeltaDensityDist ρ_c ρ_d (case6GammaC a c b u_a u_b) (case6GammaD d)
          (measurable_case6GammaC a c b u_a u_b) (measurable_case6GammaD d) := by
  rfl

end UnifiedDefinitions

/-! ### 2. Main Six-Case Vanishing Viscosity Theorem -/

section MainTheorem

private lemma twoDeltaVelocity_case1 {u_a u_b : ℝ} (h1 : u_a < 0) (h2 : 0 < u_b) (a b x t : ℝ) :
    twoDeltaVelocity a b u_a u_b x t = case1Velocity a b u_a u_b x t := by
  rw [twoDeltaVelocity_def]; split_ifs <;> grind

private lemma twoDeltaVelocity_case2 {u_a u_b : ℝ} (h1 : 0 < u_a) (h2 : 0 < u_b) (a b x t : ℝ) :
    twoDeltaVelocity a b u_a u_b x t = case2Velocity a b u_a u_b x t := by
  rw [twoDeltaVelocity_def]; split_ifs <;> grind

private lemma twoDeltaVelocity_case3 {u_a u_b : ℝ} (h1 : 0 < u_a) (h2 : u_b < 0)
    (h3 : 0 < u_a + u_b) (a b x t : ℝ) :
    twoDeltaVelocity a b u_a u_b x t = case3Velocity a b u_a u_b x t := by
  rw [twoDeltaVelocity_def]; split_ifs <;> grind

private lemma twoDeltaVelocity_case4 {u_a u_b : ℝ} (h1 : 0 < u_a) (h2 : u_b < 0)
    (h3 : u_a + u_b < 0) (a b x t : ℝ) :
    twoDeltaVelocity a b u_a u_b x t = case4Velocity a b u_a u_b x t := by
  rw [twoDeltaVelocity_def]; split_ifs <;> grind

private lemma twoDeltaVelocity_case5 {u_a u_b : ℝ} (h1 : 0 < u_a) (h2 : u_b < 0)
    (h3 : u_a + u_b = 0) (a b x t : ℝ) :
    twoDeltaVelocity a b u_a u_b x t = case5Velocity a b u_a u_b x t := by
  rw [twoDeltaVelocity_def]; split_ifs <;> grind

private lemma twoDeltaVelocity_case6 {u_a u_b : ℝ} (h1 : u_a < 0) (h2 : u_b < 0) (a b x t : ℝ) :
    twoDeltaVelocity a b u_a u_b x t = case6Velocity a b u_a u_b x t := by
  rw [twoDeltaVelocity_def]; split_ifs <;> grind

private lemma twoDeltaDensityPairingUnified_case1 {u_a u_b : ℝ} (h1 : u_a < 0) (h2 : 0 < u_b)
    (a c b d ρ_c ρ_d : ℝ) (φ : ℝ → ℝ → ℝ) :
    twoDeltaDensityPairingUnified a c b d u_a u_b ρ_c ρ_d φ =
      twoDeltaDensityPairing ρ_c ρ_d (case1GammaC c) (case1GammaD b d u_b) φ := by
  rw [twoDeltaDensityPairingUnified_def]; split_ifs <;> grind

private lemma twoDeltaDensityPairingUnified_case2 {u_a u_b : ℝ} (h1 : 0 < u_a) (h2 : 0 < u_b)
    (a c b d ρ_c ρ_d : ℝ) (φ : ℝ → ℝ → ℝ) :
    twoDeltaDensityPairingUnified a c b d u_a u_b ρ_c ρ_d φ =
      twoDeltaDensityPairing ρ_c ρ_d (case2GammaC a c b u_a u_b) (case2GammaD a b d u_a u_b) φ := by
  rw [twoDeltaDensityPairingUnified_def]; split_ifs <;> grind

private lemma twoDeltaDensityPairingUnified_case3 {u_a u_b : ℝ} (h1 : 0 < u_a) (h2 : u_b < 0)
    (h3 : 0 < u_a + u_b) (a c b d ρ_c ρ_d : ℝ) (φ : ℝ → ℝ → ℝ) :
    twoDeltaDensityPairingUnified a c b d u_a u_b ρ_c ρ_d φ =
      twoDeltaDensityPairing ρ_c ρ_d (case3GammaC a c b u_a u_b) (case3GammaD a d u_a u_b) φ := by
  rw [twoDeltaDensityPairingUnified_def]; split_ifs <;> grind

private lemma twoDeltaDensityPairingUnified_case4 {u_a u_b : ℝ} (h1 : 0 < u_a) (h2 : u_b < 0)
    (h3 : u_a + u_b < 0) (a c b d ρ_c ρ_d : ℝ) (φ : ℝ → ℝ → ℝ) :
    twoDeltaDensityPairingUnified a c b d u_a u_b ρ_c ρ_d φ =
      twoDeltaDensityPairing ρ_c ρ_d (case4GammaC a c b u_a u_b) (case4GammaD d) φ := by
  rw [twoDeltaDensityPairingUnified_def]; split_ifs <;> grind

private lemma twoDeltaDensityPairingUnified_case5 {u_a u_b : ℝ} (h1 : 0 < u_a) (h2 : u_b < 0)
    (h3 : u_a + u_b = 0) (a c b d ρ_c ρ_d : ℝ) (φ : ℝ → ℝ → ℝ) :
    twoDeltaDensityPairingUnified a c b d u_a u_b ρ_c ρ_d φ =
      twoDeltaDensityPairing ρ_c ρ_d (case5GammaC a c b u_a u_b) (case5GammaD d) φ := by
  rw [twoDeltaDensityPairingUnified_def]; split_ifs <;> grind

private lemma twoDeltaDensityPairingUnified_case6 {u_a u_b : ℝ} (h1 : u_a < 0) (h2 : u_b < 0)
    (a c b d ρ_c ρ_d : ℝ) (φ : ℝ → ℝ → ℝ) :
    twoDeltaDensityPairingUnified a c b d u_a u_b ρ_c ρ_d φ =
      twoDeltaDensityPairing ρ_c ρ_d (case6GammaC a c b u_a u_b) (case6GammaD d) φ := by
  rw [twoDeltaDensityPairingUnified_def]; split_ifs <;> grind

private lemma twoDeltaDensityDistUnified_case1 {u_a u_b : ℝ} (h1 : u_a < 0) (h2 : 0 < u_b)
    (a c b d ρ_c ρ_d : ℝ) :
    twoDeltaDensityDistUnified a c b d u_a u_b ρ_c ρ_d =
      twoDeltaDensityDist ρ_c ρ_d (case1GammaC c) (case1GammaD b d u_b)
        (measurable_case1GammaC c) (measurable_case1GammaD b d u_b) := by
  rw [twoDeltaDensityDistUnified_def]; split_ifs <;> grind

private lemma twoDeltaDensityDistUnified_case2 {u_a u_b : ℝ} (h1 : 0 < u_a) (h2 : 0 < u_b)
    (a c b d ρ_c ρ_d : ℝ) :
    twoDeltaDensityDistUnified a c b d u_a u_b ρ_c ρ_d =
      twoDeltaDensityDist ρ_c ρ_d (case2GammaC a c b u_a u_b) (case2GammaD a b d u_a u_b)
        (measurable_case2GammaC a c b u_a u_b) (measurable_case2GammaD a b d u_a u_b) := by
  rw [twoDeltaDensityDistUnified_def]; split_ifs <;> grind

private lemma twoDeltaDensityDistUnified_case3 {u_a u_b : ℝ} (h1 : 0 < u_a) (h2 : u_b < 0)
    (h3 : 0 < u_a + u_b) (a c b d ρ_c ρ_d : ℝ) :
    twoDeltaDensityDistUnified a c b d u_a u_b ρ_c ρ_d =
      twoDeltaDensityDist ρ_c ρ_d (case3GammaC a c b u_a u_b) (case3GammaD a d u_a u_b)
        (measurable_case3GammaC a c b u_a u_b) (measurable_case3GammaD a d u_a u_b) := by
  rw [twoDeltaDensityDistUnified_def]; split_ifs <;> grind

private lemma twoDeltaDensityDistUnified_case4 {u_a u_b : ℝ} (h1 : 0 < u_a) (h2 : u_b < 0)
    (h3 : u_a + u_b < 0) (a c b d ρ_c ρ_d : ℝ) :
    twoDeltaDensityDistUnified a c b d u_a u_b ρ_c ρ_d =
      twoDeltaDensityDist ρ_c ρ_d (case4GammaC a c b u_a u_b) (case4GammaD d)
        (measurable_case4GammaC a c b u_a u_b) (measurable_case4GammaD d) := by
  rw [twoDeltaDensityDistUnified_def]; split_ifs <;> grind

private lemma twoDeltaDensityDistUnified_case5 {u_a u_b : ℝ} (h1 : 0 < u_a) (h2 : u_b < 0)
    (h3 : u_a + u_b = 0) (a c b d ρ_c ρ_d : ℝ) :
    twoDeltaDensityDistUnified a c b d u_a u_b ρ_c ρ_d =
      twoDeltaDensityDist ρ_c ρ_d (case5GammaC a c b u_a u_b) (case5GammaD d)
        (measurable_case5GammaC a c b u_a u_b) (measurable_case5GammaD d) := by
  rw [twoDeltaDensityDistUnified_def]; split_ifs <;> grind

private lemma twoDeltaDensityDistUnified_case6 {u_a u_b : ℝ} (h1 : u_a < 0) (h2 : u_b < 0)
    (a c b d ρ_c ρ_d : ℝ) :
    twoDeltaDensityDistUnified a c b d u_a u_b ρ_c ρ_d =
      twoDeltaDensityDist ρ_c ρ_d (case6GammaC a c b u_a u_b) (case6GammaD d)
        (measurable_case6GammaC a c b u_a u_b) (measurable_case6GammaD d) := by
  rw [twoDeltaDensityDistUnified_def]; split_ifs <;> grind

/-- Unified six-case vanishing-viscosity theorem for two-point-source zero-pressure gas dynamics:
for `a < c < b < d` and real constants `u_a ≠ 0`, `u_b ≠ 0`, `ρ_c`, `ρ_d`, the explicit viscous
solutions `(u^ε, ρ^ε)` (`viscousVelocity`, `viscousDensity`) satisfy:
1. the exact viscous modified adhesion PDEs for all `ε > 0`, `t > 0`, `x ∈ ℝ`;
2. the distributional initial traces `u^ε(·, t) → u_a δ_{x=a} + u_b δ_{x=b}` and
   `ρ^ε(·, t) → ρ_c δ_{x=c} + ρ_d δ_{x=d}` as `t → 0⁺` for every `ε > 0`;
3. global Lebesgue almost-everywhere convergence `u^ε(x, t) → twoDeltaVelocity a b u_a u_b x t`
   as `ε → 0⁺` for every `t > 0`; and
4. spacetime distributional density convergence `ρ^ε → ρ_c δ_{x = γ_c(t)} + ρ_d δ_{x = γ_d(t)}`
   as `ε → 0⁺` across all six velocity-sign cases, both against compactly supported `C¹` test
   functions and in Mathlib's distribution space `𝓓'(upperHalfPlane, ℝ)`. -/
theorem vanishing_viscosity_two_delta {a c b d u_a u_b ρ_c ρ_d : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : u_a ≠ 0) (hub : u_b ≠ 0) :
    (∀ ε > 0, ∀ t > 0, ∀ x : ℝ,
      deriv (fun s ↦ viscousVelocity a b u_a u_b ε x s) t +
          deriv (fun y ↦ (viscousVelocity a b u_a u_b ε y t) ^ 2 / 2) x =
        (ε / 2) * deriv (deriv (fun y ↦ viscousVelocity a b u_a u_b ε y t)) x ∧
      deriv (fun s ↦ viscousDensity a c b d u_a u_b ρ_c ρ_d ε x s) t +
          deriv (fun y ↦ viscousDensity a c b d u_a u_b ρ_c ρ_d ε y t *
            viscousVelocity a b u_a u_b ε y t) x =
        (ε / 2) * deriv (deriv (fun y ↦ viscousDensity a c b d u_a u_b ρ_c ρ_d ε y t)) x) ∧
    (∀ ε > 0, ∀ ψ : ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
      Tendsto (fun t ↦ ∫ x : ℝ, viscousVelocity a b u_a u_b ε x t * ψ x) (𝓝[>] 0)
        (𝓝 (u_a * ψ a + u_b * ψ b)) ∧
      Tendsto (fun t ↦ ∫ x : ℝ, viscousDensity a c b d u_a u_b ρ_c ρ_d ε x t * ψ x) (𝓝[>] 0)
        (𝓝 (ρ_c * ψ c + ρ_d * ψ d))) ∧
    (∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0)
        (𝓝 (twoDeltaVelocity a b u_a u_b x t))) ∧
    (∀ φ : ℝ → ℝ → ℝ, ContDiff ℝ 1 (Function.uncurry φ) →
      HasCompactSupport (Function.uncurry φ) →
      Tendsto (fun ε ↦ ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
          viscousDensity a c b d u_a u_b ρ_c ρ_d ε x t * φ x t)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityPairingUnified a c b d u_a u_b ρ_c ρ_d φ))) ∧
    (∀ φ : 𝓓(upperHalfPlane, ℝ),
      Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDistUnified a c b d u_a u_b ρ_c ρ_d φ))) := by
  have hab : a < b := hac.trans hcb
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ε hε t ht x
    exact ⟨viscousVelocity_pde hab.le hε ht, viscousDensity_pde hab.le hε ht⟩
  · intro ε hε ψ hψ_cd hψ_supp
    exact ⟨tendsto_viscousVelocity_integral_nhdsGT_zero hab.le hε hψ_cd hψ_supp,
      tendsto_viscousDensity_integral_nhdsGT_zero hac.le hcb.le hbd.le hε hψ_cd hψ_supp⟩
  · rcases lt_or_gt_of_ne hua with hua_neg | hua_pos
    · rcases lt_or_gt_of_ne hub with hub_neg | hub_pos
      · simp only [twoDeltaVelocity_case6 hua_neg hub_neg]
        exact case6_tendsto_velocity_ae hab hua_neg hub_neg
      · simp only [twoDeltaVelocity_case1 hua_neg hub_pos]
        exact case1_tendsto_velocity_ae hab hua_neg hub_pos
    · rcases lt_or_gt_of_ne hub with hub_neg | hub_pos
      · rcases lt_trichotomy (u_a + u_b) 0 with hsum_neg | hsum_zero | hsum_pos
        · simp only [twoDeltaVelocity_case4 hua_pos hub_neg hsum_neg]
          exact case4_tendsto_velocity_ae hab hua_pos hub_neg hsum_neg
        · simp only [twoDeltaVelocity_case5 hua_pos hub_neg hsum_zero]
          exact case5_tendsto_velocity_ae hab hua_pos hub_neg hsum_zero
        · simp only [twoDeltaVelocity_case3 hua_pos hub_neg hsum_pos]
          exact case3_tendsto_velocity_ae hab hua_pos hub_neg hsum_pos
      · simp only [twoDeltaVelocity_case2 hua_pos hub_pos]
        exact case2_tendsto_velocity_ae hab hua_pos hub_pos
  · intro φ hφ_cd hφ_supp
    rcases lt_or_gt_of_ne hua with hua_neg | hua_pos
    · rcases lt_or_gt_of_ne hub with hub_neg | hub_pos
      · rw [twoDeltaDensityPairingUnified_case6 hua_neg hub_neg]
        exact case6_tendsto_twoDeltaDensityPairing hac hcb hbd hua_neg hub_neg hφ_cd hφ_supp
      · rw [twoDeltaDensityPairingUnified_case1 hua_neg hub_pos]
        exact case1_tendsto_twoDeltaDensityPairing hac hcb hbd hua_neg hub_pos hφ_cd hφ_supp
    · rcases lt_or_gt_of_ne hub with hub_neg | hub_pos
      · rcases lt_trichotomy (u_a + u_b) 0 with hsum_neg | hsum_zero | hsum_pos
        · rw [twoDeltaDensityPairingUnified_case4 hua_pos hub_neg hsum_neg]
          exact case4_tendsto_twoDeltaDensityPairing hac hcb hbd hua_pos hub_neg hsum_neg
            hφ_cd hφ_supp
        · rw [twoDeltaDensityPairingUnified_case5 hua_pos hub_neg hsum_zero]
          exact case5_tendsto_twoDeltaDensityPairing hac hcb hbd hua_pos hub_neg hsum_zero
            hφ_cd hφ_supp
        · rw [twoDeltaDensityPairingUnified_case3 hua_pos hub_neg hsum_pos]
          exact case3_tendsto_twoDeltaDensityPairing hac hcb hbd hua_pos hub_neg hsum_pos
            hφ_cd hφ_supp
      · rw [twoDeltaDensityPairingUnified_case2 hua_pos hub_pos]
        exact case2_tendsto_twoDeltaDensityPairing hac hcb hbd hua_pos hub_pos hφ_cd hφ_supp
  · intro φ
    rcases lt_or_gt_of_ne hua with hua_neg | hua_pos
    · rcases lt_or_gt_of_ne hub with hub_neg | hub_pos
      · rw [twoDeltaDensityDistUnified_case6 hua_neg hub_neg]
        exact case6_tendsto_twoDeltaDensityDist hac hcb hbd hua_neg hub_neg φ
      · rw [twoDeltaDensityDistUnified_case1 hua_neg hub_pos]
        exact case1_tendsto_twoDeltaDensityDist hac hcb hbd hua_neg hub_pos φ
    · rcases lt_or_gt_of_ne hub with hub_neg | hub_pos
      · rcases lt_trichotomy (u_a + u_b) 0 with hsum_neg | hsum_zero | hsum_pos
        · rw [twoDeltaDensityDistUnified_case4 hua_pos hub_neg hsum_neg]
          exact case4_tendsto_twoDeltaDensityDist hac hcb hbd hua_pos hub_neg hsum_neg φ
        · rw [twoDeltaDensityDistUnified_case5 hua_pos hub_neg hsum_zero]
          exact case5_tendsto_twoDeltaDensityDist hac hcb hbd hua_pos hub_neg hsum_zero φ
        · rw [twoDeltaDensityDistUnified_case3 hua_pos hub_neg hsum_pos]
          exact case3_tendsto_twoDeltaDensityDist hac hcb hbd hua_pos hub_neg hsum_pos φ
      · rw [twoDeltaDensityDistUnified_case2 hua_pos hub_pos]
        exact case2_tendsto_twoDeltaDensityDist hac hcb hbd hua_pos hub_pos φ

end MainTheorem

/-! ### 3. Joint Intended-Domain Non-Vacuity Witnesses Across All Cases and Subcases -/

section NonVacuity

private lemma nonvacuous_limits {a c b d u_a u_b : ℝ}
    (hac : a < c) (hcb : c < b) (hbd : b < d) (hua : u_a ≠ 0) (hub : u_b ≠ 0) :
    (∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity a b u_a u_b ε x t) (𝓝[>] 0)
        (𝓝 (twoDeltaVelocity a b u_a u_b x t))) ∧
    (∀ φ : 𝓓(upperHalfPlane, ℝ),
      Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR a c b d u_a u_b 1 2 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDistUnified a c b d u_a u_b 1 2 φ))) := by
  have h := vanishing_viscosity_two_delta (ρ_c := 1) (ρ_d := 2) hac hcb hbd hua hub
  exact ⟨h.2.2.1, h.2.2.2.2⟩

private lemma case2_xStar_zero_one : case2XStar 0 1 1 1 = 1 + 1 / (Real.sqrt 2 - 1) := by
  rw [case2XStar_def, Real.sqrt_one]; norm_num

private lemma case34_xStar_zero_four : case34XStar 0 4 4 (-1) = 8 / 3 := by
  rw [case34XStar_def, show -(-1 : ℝ) = 1 by norm_num, Real.sqrt_one,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  norm_num

private lemma case34_xStar_zero_three : case34XStar 0 3 1 (-4) = 1 := by
  rw [case34XStar_def, Real.sqrt_one, show -(-4 : ℝ) = 2 ^ 2 by norm_num,
    Real.sqrt_sq zero_le_two]
  norm_num

/-- Non-vacuity witness for Case 1 (`(a, c, b, d, u_a, u_b, ρ_c, ρ_d) = (0, 1, 2, 3, -1, 1, 1, 2)`).
-/
theorem case1_nonvacuous :
    twoDeltaVelocity 0 2 (-1) 1 = case1Velocity 0 2 (-1) 1 ∧
    (∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity 0 2 (-1) 1 ε x t) (𝓝[>] 0)
        (𝓝 (twoDeltaVelocity 0 2 (-1) 1 x t))) ∧
    (∀ φ : 𝓓(upperHalfPlane, ℝ),
      Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR 0 1 2 3 (-1) 1 1 2 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDistUnified 0 1 2 3 (-1) 1 1 2 φ))) :=
  ⟨funext₂ (twoDeltaVelocity_case1 (by norm_num) (by norm_num) 0 2),
    nonvacuous_limits (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness for Case 2 Subcase 1 (`d = 2 < x*` on `(0, 1/2, 1, 2, 1, 1, 1, 2)`). -/
theorem case2_sub1_nonvacuous :
    (2 : ℝ) < case2XStar 0 1 1 1 ∧
    case2GammaD 0 1 2 1 1 = case2GammaDSub1 0 1 2 1 1 ∧
    (∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity 0 1 1 1 ε x t) (𝓝[>] 0)
        (𝓝 (twoDeltaVelocity 0 1 1 1 x t))) ∧
    (∀ φ : 𝓓(upperHalfPlane, ℝ),
      Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR 0 (1 / 2) 1 2 1 1 1 2 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDistUnified 0 (1 / 2) 1 2 1 1 1 2 φ))) := by
  have hd : (2 : ℝ) < case2XStar 0 1 1 1 := by
    rw [case2_xStar_zero_one]
    have hs2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hs2_pos : 0 < Real.sqrt 2 - 1 := by
      linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (1 : ℝ) ^ 2 < 2)]
    linarith [(one_lt_div hs2_pos).mpr (by linarith : Real.sqrt 2 - 1 < 1)]
  exact ⟨hd, funext (case2GammaD_of_lt hd),
    nonvacuous_limits (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness for Case 2 Subcase 2 (`d = x*` on `(0, 1/2, 1, x*, 1, 1, 1, 2)`). -/
theorem case2_sub2_nonvacuous :
    let d := case2XStar 0 1 1 1
    (1 : ℝ) < d ∧ case2GammaD 0 1 d 1 1 = case2GammaDSub2 0 1 d 1 1 ∧
    (∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity 0 1 1 1 ε x t) (𝓝[>] 0)
        (𝓝 (twoDeltaVelocity 0 1 1 1 x t))) ∧
    (∀ φ : 𝓓(upperHalfPlane, ℝ),
      Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR 0 (1 / 2) 1 d 1 1 1 2 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDistUnified 0 (1 / 2) 1 d 1 1 1 2 φ))) := by
  intro d
  have hbd : (1 : ℝ) < d := b_lt_case2XStar zero_lt_one zero_lt_one zero_lt_one
  exact ⟨hbd, funext (case2GammaD_of_eq rfl),
    nonvacuous_limits (by norm_num) (by norm_num) hbd (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness for Case 2 Subcase 3 (`d = 10 > x*` on `(0, 1/2, 1, 10, 1, 1, 1, 2)`). -/
theorem case2_sub3_nonvacuous :
    case2XStar 0 1 1 1 < 10 ∧
    case2GammaD 0 1 10 1 1 = case2GammaDSub3 0 10 1 1 ∧
    (∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity 0 1 1 1 ε x t) (𝓝[>] 0)
        (𝓝 (twoDeltaVelocity 0 1 1 1 x t))) ∧
    (∀ φ : 𝓓(upperHalfPlane, ℝ),
      Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR 0 (1 / 2) 1 10 1 1 1 2 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDistUnified 0 (1 / 2) 1 10 1 1 1 2 φ))) := by
  have hd := case2_errata_data_valid.2.2.2.2
  exact ⟨hd, funext (case2GammaD_of_gt hd),
    nonvacuous_limits (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness for Case 3 Subcase 1 (`c = 1 < x*` on `(0, 1, 4, 5, 4, -1, 1, 2)`). -/
theorem case3_sub1_nonvacuous :
    (1 : ℝ) < case34XStar 0 4 4 (-1) ∧
    case3GammaC 0 1 4 4 (-1) = case3GammaCSub1 0 1 4 4 (-1) ∧
    (∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity 0 4 4 (-1) ε x t) (𝓝[>] 0)
        (𝓝 (twoDeltaVelocity 0 4 4 (-1) x t))) ∧
    (∀ φ : 𝓓(upperHalfPlane, ℝ),
      Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR 0 1 4 5 4 (-1) 1 2 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDistUnified 0 1 4 5 4 (-1) 1 2 φ))) := by
  have hc : (1 : ℝ) < case34XStar 0 4 4 (-1) := by rw [case34_xStar_zero_four]; norm_num
  exact ⟨hc, funext (case3GammaC_of_lt hc),
    nonvacuous_limits (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness for Case 3 Subcase 2 (`c = 8/3 = x*` on `(0, 8/3, 4, 5, 4, -1, 1, 2)`). -/
theorem case3_sub2_nonvacuous :
    (8 / 3 : ℝ) = case34XStar 0 4 4 (-1) ∧
    case3GammaC 0 (8 / 3) 4 4 (-1) = case3GammaCSub2 0 (8 / 3) 4 4 (-1) ∧
    (∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity 0 4 4 (-1) ε x t) (𝓝[>] 0)
        (𝓝 (twoDeltaVelocity 0 4 4 (-1) x t))) ∧
    (∀ φ : 𝓓(upperHalfPlane, ℝ),
      Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR 0 (8 / 3) 4 5 4 (-1) 1 2 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDistUnified 0 (8 / 3) 4 5 4 (-1) 1 2 φ))) := by
  have hc : (8 / 3 : ℝ) = case34XStar 0 4 4 (-1) := case34_xStar_zero_four.symm
  exact ⟨hc, funext (case3GammaC_of_eq hc),
    nonvacuous_limits (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness for Case 3 Subcase 3 (`c = 3 > x*` on `(0, 3, 4, 5, 4, -1, 1, 2)`). -/
theorem case3_sub3_nonvacuous :
    case34XStar 0 4 4 (-1) < 3 ∧
    case3GammaC 0 3 4 4 (-1) = case3GammaCSub3 0 3 4 4 (-1) ∧
    (∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity 0 4 4 (-1) ε x t) (𝓝[>] 0)
        (𝓝 (twoDeltaVelocity 0 4 4 (-1) x t))) ∧
    (∀ φ : 𝓓(upperHalfPlane, ℝ),
      Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR 0 3 4 5 4 (-1) 1 2 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDistUnified 0 3 4 5 4 (-1) 1 2 φ))) := by
  have hc : case34XStar 0 4 4 (-1) < 3 := by rw [case34_xStar_zero_four]; norm_num
  exact ⟨hc, funext (case3GammaC_of_gt hc),
    nonvacuous_limits (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness for Case 4 Subcase 1 (`c = 1/2 < x*` on `(0, 1/2, 3, 4, 1, -4, 1, 2)`). -/
theorem case4_sub1_nonvacuous :
    (1 / 2 : ℝ) < case34XStar 0 3 1 (-4) ∧
    case4GammaC 0 (1 / 2) 3 1 (-4) = case4GammaCSub1 0 (1 / 2) 3 1 (-4) ∧
    (∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity 0 3 1 (-4) ε x t) (𝓝[>] 0)
        (𝓝 (twoDeltaVelocity 0 3 1 (-4) x t))) ∧
    (∀ φ : 𝓓(upperHalfPlane, ℝ),
      Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR 0 (1 / 2) 3 4 1 (-4) 1 2 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDistUnified 0 (1 / 2) 3 4 1 (-4) 1 2 φ))) := by
  have hc : (1 / 2 : ℝ) < case34XStar 0 3 1 (-4) := by rw [case34_xStar_zero_three]; norm_num
  exact ⟨hc, funext (case4GammaC_of_lt hc),
    nonvacuous_limits (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness for Case 4 Subcase 2 (`c = 1 = x*` on `(0, 1, 3, 4, 1, -4, 1, 2)`). -/
theorem case4_sub2_nonvacuous :
    (1 : ℝ) = case34XStar 0 3 1 (-4) ∧
    case4GammaC 0 1 3 1 (-4) = case4GammaCSub2 0 1 3 1 (-4) ∧
    (∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity 0 3 1 (-4) ε x t) (𝓝[>] 0)
        (𝓝 (twoDeltaVelocity 0 3 1 (-4) x t))) ∧
    (∀ φ : 𝓓(upperHalfPlane, ℝ),
      Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR 0 1 3 4 1 (-4) 1 2 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDistUnified 0 1 3 4 1 (-4) 1 2 φ))) := by
  have hc : (1 : ℝ) = case34XStar 0 3 1 (-4) := case34_xStar_zero_three.symm
  exact ⟨hc, funext (case4GammaC_of_eq hc),
    nonvacuous_limits (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness for Case 4 Subcase 3 (`c = 2 > x*` on `(0, 2, 3, 4, 1, -4, 1, 2)`). -/
theorem case4_sub3_nonvacuous :
    case34XStar 0 3 1 (-4) < 2 ∧
    case4GammaC 0 2 3 1 (-4) = case4GammaCSub3 0 2 3 1 (-4) ∧
    (∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity 0 3 1 (-4) ε x t) (𝓝[>] 0)
        (𝓝 (twoDeltaVelocity 0 3 1 (-4) x t))) ∧
    (∀ φ : 𝓓(upperHalfPlane, ℝ),
      Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR 0 2 3 4 1 (-4) 1 2 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDistUnified 0 2 3 4 1 (-4) 1 2 φ))) := by
  have hc : case34XStar 0 3 1 (-4) < 2 := by rw [case34_xStar_zero_three]; norm_num
  exact ⟨hc, funext (case4GammaC_of_gt hc),
    nonvacuous_limits (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness for Case 5 Subcase 1 (`c = 1 < (a + b) / 2` on `(0, 1, 4, 5, 1, -1, 1, 2)`).
-/
theorem case5_sub1_nonvacuous :
    case5GammaC 0 1 4 1 (-1) = case5GammaCSub1 0 1 4 1 (-1) ∧
    (∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity 0 4 1 (-1) ε x t) (𝓝[>] 0)
        (𝓝 (twoDeltaVelocity 0 4 1 (-1) x t))) ∧
    (∀ φ : 𝓓(upperHalfPlane, ℝ),
      Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR 0 1 4 5 1 (-1) 1 2 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDistUnified 0 1 4 5 1 (-1) 1 2 φ))) :=
  ⟨funext (case5GammaC_of_lt (by norm_num)),
    nonvacuous_limits (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness for Case 5 Subcase 2 (`c = 2 = (a + b) / 2` on `(0, 2, 4, 5, 1, -1, 1, 2)`).
-/
theorem case5_sub2_nonvacuous :
    case5GammaC 0 2 4 1 (-1) = case5GammaCSub2 0 4 ∧
    (∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity 0 4 1 (-1) ε x t) (𝓝[>] 0)
        (𝓝 (twoDeltaVelocity 0 4 1 (-1) x t))) ∧
    (∀ φ : 𝓓(upperHalfPlane, ℝ),
      Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR 0 2 4 5 1 (-1) 1 2 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDistUnified 0 2 4 5 1 (-1) 1 2 φ))) :=
  ⟨funext (case5GammaC_of_eq (by norm_num)),
    nonvacuous_limits (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness for Case 5 Subcase 3 (`c = 3 > (a + b) / 2` on `(0, 3, 4, 5, 1, -1, 1, 2)`).
-/
theorem case5_sub3_nonvacuous :
    case5GammaC 0 3 4 1 (-1) = case5GammaCSub3 0 3 4 1 (-1) ∧
    (∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity 0 4 1 (-1) ε x t) (𝓝[>] 0)
        (𝓝 (twoDeltaVelocity 0 4 1 (-1) x t))) ∧
    (∀ φ : 𝓓(upperHalfPlane, ℝ),
      Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR 0 3 4 5 1 (-1) 1 2 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDistUnified 0 3 4 5 1 (-1) 1 2 φ))) :=
  ⟨funext (case5GammaC_of_gt (by norm_num)),
    nonvacuous_limits (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- Non-vacuity witness for Case 6 on
`(a, c, b, d, u_a, u_b, ρ_c, ρ_d) = (0, 1, 2, 3, -1, -1, 1, 2)`. -/
theorem case6_nonvacuous :
    twoDeltaVelocity 0 2 (-1) (-1) = case6Velocity 0 2 (-1) (-1) ∧
    (∀ t > 0, ∀ᵐ x : ℝ,
      Tendsto (fun ε ↦ viscousVelocity 0 2 (-1) (-1) ε x t) (𝓝[>] 0)
        (𝓝 (twoDeltaVelocity 0 2 (-1) (-1) x t))) ∧
    (∀ φ : 𝓓(upperHalfPlane, ℝ),
      Tendsto (fun ε ↦ Distribution.lineDerivCLM ((1 : ℝ), (0 : ℝ))
          (Distribution.ofFun upperHalfPlane
            (Function.uncurry (viscousPotentialR 0 1 2 3 (-1) (-1) 1 2 ε)) volume ⊤) φ)
        (𝓝[>] 0) (𝓝 (twoDeltaDensityDistUnified 0 1 2 3 (-1) (-1) 1 2 φ))) :=
  ⟨funext₂ (twoDeltaVelocity_case6 (by norm_num) (by norm_num) 0 2),
    nonvacuous_limits (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end NonVacuity

end Papers.arxiv_2209_07142

end
