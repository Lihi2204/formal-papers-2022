module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, Allan Stauffer, "A Double
   Chebyshev Series: Derivation And Evaluation", arXiv:2210.15485 (v1),
   https://arxiv.org/abs/2210.15485. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_15485.ContourIntegrals
public import Papers.arxiv_2210_15485.PartialFractions

/-!
# Generating Functions, Contour Integrals, Partial Fractions, and Theorem 5.1

Bridge module for `arXiv:2210.15485v1` (*A Double Chebyshev Series: Derivation And Evaluation*, by
Robert Reynolds and Allan Stauffer), re-exporting
`Papers.«arxiv-2210.15485».ContourIntegrals` and `Papers.«arxiv-2210.15485».PartialFractions`
and proving the Section 4 contour-to-incomplete-gamma decomposition and Section 5 Theorem 5.1
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2210.15485».chebyshev_antidiagonal_binet_identity` — exact Binet-type antidiagonal
  sum identity for `chebyshevDoubleProd`.
* `Papers.«arxiv-2210.15485».chebyContour_eq_rhsIGFTerm_sum` — evaluation of the Section 1–2
  contour integral at `k = N + 1` and `a = exp(b π)` as the 12-term incomplete-gamma sum
  `rhsIGFTerm1 + ... + rhsIGFTerm12` (`eq:rhs1`–`eq:rhs12`).
* `Papers.«arxiv-2210.15485».theorem_5_1_chebyClosedFormReduced` — Theorem 5.1 (`eq:cheby`) in
  4-term reduced form at `k = N + 1` for all `a ≠ 0` and `α ≠ β`.
* `Papers.«arxiv-2210.15485».theorem_5_1_chebyClosedForm` — Theorem 5.1 (`eq:cheby`,
  `main.tex:325-370`) in full 16-term incomplete-gamma closed form at `k = N + 1`.
-/

public section

noncomputable section

open Complex Finset Filter MeasureTheory
open scoped Topology BigOperators Nat Real

namespace Papers.arxiv_2210_15485

private lemma cpow_half_sq (z : ℂ) : (z ^ ((1 : ℂ) / 2)) ^ 2 = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [sq, ← Complex.cpow_add _ _ hz]; norm_num

private lemma two_root_setup (α : ℂ) :
    let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
    let u₁ : ℂ := α + Complex.I * sa
    let u₂ : ℂ := α - Complex.I * sa
    u₁ + u₂ = 2 * α ∧ u₁ * u₂ = 1 := by
  intro sa u₁ u₂
  have hsa2 : sa ^ 2 = 1 - α ^ 2 := cpow_half_sq (1 - α ^ 2)
  refine ⟨by dsimp [u₁, u₂]; ring, ?_⟩
  calc
    u₁ * u₂ = α ^ 2 - Complex.I ^ 2 * sa ^ 2 := by dsimp [u₁, u₂]; ring
    _ = 1 := by rw [Complex.I_sq, hsa2]; ring

/-! ### Section 4 Contour-to-Incomplete-Gamma Decomposition (`eq:rhs1`–`eq:rhs12`) -/

private lemma circleIntegrable_pole_term (M : ℕ) (y c w0 : ℂ) {R : ℝ}
    (hR : 0 < R) (hRw0 : R < ‖w0‖) :
    CircleIntegrable
      (fun w : ℂ ↦ Complex.exp (w * y) * (c * w ^ (-(M : ℂ) - 1) / (w - w0))) 0 R := by
  have hcont : ContinuousOn
      (fun w : ℂ ↦ Complex.exp (w * y) * (c * (w ^ (M + 1))⁻¹ / (w - w0)))
      (Metric.sphere 0 R) := by
    refine (Complex.continuous_exp.comp (continuous_id.mul continuous_const)).continuousOn.mul ?_
    refine (continuousOn_const.mul ((continuousOn_id.pow (M + 1)).inv₀ fun w hw ↦ ?_)).div
      (continuousOn_id.sub continuousOn_const) fun w hw hsub ↦ ?_
    · rw [Metric.mem_sphere, dist_zero_right] at hw
      exact pow_ne_zero _ fun h0 ↦ by change w = 0 at h0; rw [h0, norm_zero] at hw; linarith
    · rw [Metric.mem_sphere, dist_zero_right] at hw
      have heq : w = w0 := sub_eq_zero.mp hsub
      rw [heq] at hw; linarith
  refine (hcont.circleIntegrable hR.le).congr fun θ _ ↦ ?_
  have hexp : -(M : ℂ) - 1 = -(((M + 1 : ℕ)) : ℂ) := by push_cast; ring
  dsimp only
  rw [hexp, Complex.cpow_neg, Complex.cpow_natCast]

private lemma circleIntegral_pole_term (M : ℕ) (y c w0 : ℂ) {R : ℝ}
    (hR : 0 < R) (hRw0 : R < ‖w0‖) :
    (2 * Real.pi * Complex.I)⁻¹ *
      (∮ w in C(0, R), Complex.exp (w * y) * (c * w ^ (-(M : ℂ) - 1) / (w - w0))) =
    -(c * Complex.exp (y * w0) * w0 ^ (-(M : ℂ) - 1) *
        Complex.incompleteGamma ((M : ℂ) + 1) (y * w0)) /
      Complex.Gamma ((M : ℂ) + 1) := by
  have hneg : R < ‖-w0‖ := by simpa using hRw0
  have hfun :
      (fun w : ℂ ↦ Complex.exp (w * y) * (c * w ^ (-(M : ℂ) - 1) / (w - w0))) =
      fun w : ℂ ↦ c * (Complex.exp (w * y) * w ^ (-(M : ℂ) - 1) / (w + (-w0))) := by
    ext w; rw [← sub_eq_add_neg]; ring
  rw [hfun, circleIntegral.integral_const_mul,
    show (2 * Real.pi * Complex.I)⁻¹ * (c * ∮ w in C(0, R),
        Complex.exp (w * y) * w ^ (-(M : ℂ) - 1) / (w + (-w0))) =
      (-c) * (-(2 * Real.pi * Complex.I)⁻¹ * ∮ w in C(0, R),
        Complex.exp (w * y) * w ^ (-(M : ℂ) - 1) / (w + (-w0))) by ring,
    cauchy_incompleteGamma_circleIntegral M y (-w0) hR hneg, neg_neg, mul_comm w0 y]
  ring

/-- Evaluation of the rational contour integral at `k = N + 1` and `a = exp(b π)` as the sum of
the 12 incomplete-gamma terms `rhsIGFTerm1` .. `rhsIGFTerm12` (`eq:rhs1`–`eq:rhs12`,
`main.tex:188-319`), provided `C(0, R)` lies strictly inside the four root radii `‖w_j‖`. -/
theorem chebyContour_eq_rhsIGFTerm_sum (b : ℂ) (N : ℕ) {α β : ℂ} {R : ℝ} (hR : 0 < R)
    (hlog : Complex.log (Complex.exp (b * (Real.pi : ℂ))) = b * (Real.pi : ℂ))
    (hαβ : α ≠ β) (hα1 : α ^ 2 ≠ 1) (hβ1 : β ^ 2 ≠ 1)
    (hw1 : R < ‖α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖)
    (hw2 : R < ‖α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖)
    (hw3 : R < ‖β + Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)‖)
    (hw4 : R < ‖β - Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)‖) :
    (2 * Real.pi * Complex.I)⁻¹ *
      (∮ w in C(0, R),
        (Complex.exp (w * (b * (Real.pi : ℂ))) * w ^ (-((N : ℂ) + 1) - 1) *
            (1 - α * w) * (1 - β * w)) /
          ((w ^ 2 - 2 * α * w + 1) * (w ^ 2 - 2 * β * w + 1))) =
      rhsIGFTerm1 (Complex.exp (b * (Real.pi : ℂ))) ((N : ℂ) + 1) α β +
        rhsIGFTerm2 (Complex.exp (b * (Real.pi : ℂ))) ((N : ℂ) + 1) α β +
        rhsIGFTerm3 (Complex.exp (b * (Real.pi : ℂ))) ((N : ℂ) + 1) α β +
        rhsIGFTerm4 (Complex.exp (b * (Real.pi : ℂ))) ((N : ℂ) + 1) α β +
        rhsIGFTerm5 (Complex.exp (b * (Real.pi : ℂ))) ((N : ℂ) + 1) α β +
        rhsIGFTerm6 (Complex.exp (b * (Real.pi : ℂ))) ((N : ℂ) + 1) α β +
        rhsIGFTerm7 (Complex.exp (b * (Real.pi : ℂ))) ((N : ℂ) + 1) α β +
        rhsIGFTerm8 (Complex.exp (b * (Real.pi : ℂ))) ((N : ℂ) + 1) α β +
        rhsIGFTerm9 (Complex.exp (b * (Real.pi : ℂ))) ((N : ℂ) + 1) α β +
        rhsIGFTerm10 (Complex.exp (b * (Real.pi : ℂ))) ((N : ℂ) + 1) α β +
        rhsIGFTerm11 (Complex.exp (b * (Real.pi : ℂ))) ((N : ℂ) + 1) α β +
        rhsIGFTerm12 (Complex.exp (b * (Real.pi : ℂ))) ((N : ℂ) + 1) α β := by
  set y : ℂ := b * (Real.pi : ℂ)
  set a : ℂ := Complex.exp y
  set sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  set sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  set w1 : ℂ := α + Complex.I * sa
  set w2 : ℂ := α - Complex.I * sa
  set w3 : ℂ := β + Complex.I * sb
  set w4 : ℂ := β - Complex.I * sb
  let t1 : ℂ → ℂ := fun w ↦
    Complex.exp (w * y) * ((-Complex.I / (4 * sa * (α - β))) * w ^ (-((N + 2 : ℕ) : ℂ) - 1) /
      (w - w1))
  let t2 : ℂ → ℂ := fun w ↦
    Complex.exp (w * y) * ((Complex.I * (α + β) / (4 * sa * (α - β))) *
      w ^ (-((N + 1 : ℕ) : ℂ) - 1) / (w - w1))
  let t3 : ℂ → ℂ := fun w ↦
    Complex.exp (w * y) * ((Complex.I / (4 * sa * (α - β))) * w ^ (-((N + 2 : ℕ) : ℂ) - 1) /
      (w - w2))
  let t4 : ℂ → ℂ := fun w ↦
    Complex.exp (w * y) * ((-(Complex.I * (α + β)) / (4 * sa * (α - β))) *
      w ^ (-((N + 1 : ℕ) : ℂ) - 1) / (w - w2))
  let t5 : ℂ → ℂ := fun w ↦
    Complex.exp (w * y) * ((-(Complex.I * α * β) / (4 * sa * (α - β))) *
      w ^ (-(N : ℂ) - 1) / (w - w1))
  let t6 : ℂ → ℂ := fun w ↦
    Complex.exp (w * y) * (((Complex.I * α * β) / (4 * sa * (α - β))) *
      w ^ (-(N : ℂ) - 1) / (w - w2))
  let t7 : ℂ → ℂ := fun w ↦
    Complex.exp (w * y) * ((Complex.I / (4 * sb * (α - β))) * w ^ (-((N + 2 : ℕ) : ℂ) - 1) /
      (w - w3))
  let t8 : ℂ → ℂ := fun w ↦
    Complex.exp (w * y) * ((-(Complex.I * (α + β)) / (4 * sb * (α - β))) *
      w ^ (-((N + 1 : ℕ) : ℂ) - 1) / (w - w3))
  let t9 : ℂ → ℂ := fun w ↦
    Complex.exp (w * y) * (((Complex.I * α * β) / (4 * sb * (α - β))) *
      w ^ (-(N : ℂ) - 1) / (w - w3))
  let t10 : ℂ → ℂ := fun w ↦
    Complex.exp (w * y) * ((-Complex.I / (4 * sb * (α - β))) * w ^ (-((N + 2 : ℕ) : ℂ) - 1) /
      (w - w4))
  let t11 : ℂ → ℂ := fun w ↦
    Complex.exp (w * y) * ((Complex.I * (α + β) / (4 * sb * (α - β))) *
      w ^ (-((N + 1 : ℕ) : ℂ) - 1) / (w - w4))
  let t12 : ℂ → ℂ := fun w ↦
    Complex.exp (w * y) * ((-(Complex.I * α * β) / (4 * sb * (α - β))) *
      w ^ (-(N : ℂ) - 1) / (w - w4))
  have hi1 : CircleIntegrable t1 0 R := circleIntegrable_pole_term (N + 2) y _ w1 hR hw1
  have hi2 : CircleIntegrable t2 0 R := circleIntegrable_pole_term (N + 1) y _ w1 hR hw1
  have hi3 : CircleIntegrable t3 0 R := circleIntegrable_pole_term (N + 2) y _ w2 hR hw2
  have hi4 : CircleIntegrable t4 0 R := circleIntegrable_pole_term (N + 1) y _ w2 hR hw2
  have hi5 : CircleIntegrable t5 0 R := circleIntegrable_pole_term N y _ w1 hR hw1
  have hi6 : CircleIntegrable t6 0 R := circleIntegrable_pole_term N y _ w2 hR hw2
  have hi7 : CircleIntegrable t7 0 R := circleIntegrable_pole_term (N + 2) y _ w3 hR hw3
  have hi8 : CircleIntegrable t8 0 R := circleIntegrable_pole_term (N + 1) y _ w3 hR hw3
  have hi9 : CircleIntegrable t9 0 R := circleIntegrable_pole_term N y _ w3 hR hw3
  have hi10 : CircleIntegrable t10 0 R := circleIntegrable_pole_term (N + 2) y _ w4 hR hw4
  have hi11 : CircleIntegrable t11 0 R := circleIntegrable_pole_term (N + 1) y _ w4 hR hw4
  have hi12 : CircleIntegrable t12 0 R := circleIntegrable_pole_term N y _ w4 hR hw4
  have hcongr :
      (∮ w in C(0, R),
        (Complex.exp (w * y) * w ^ (-((N : ℂ) + 1) - 1) * (1 - α * w) * (1 - β * w)) /
          ((w ^ 2 - 2 * α * w + 1) * (w ^ 2 - 2 * β * w + 1))) =
      ∮ w in C(0, R),
        (t1 w + t2 w + t3 w + t4 w + t5 w + t6 w +
          t7 w + t8 w + t9 w + t10 w + t11 w + t12 w) := by
    refine circleIntegral.integral_congr hR.le fun w hw ↦ ?_
    rw [Metric.mem_sphere, dist_zero_right] at hw
    have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw; linarith
    have hne1 : w ≠ w1 := fun heq ↦ by rw [heq] at hw; linarith
    have hne2 : w ≠ w2 := fun heq ↦ by rw [heq] at hw; linarith
    have hne3 : w ≠ w3 := fun heq ↦ by rw [heq] at hw; linarith
    have hne4 : w ≠ w4 := fun heq ↦ by rw [heq] at hw; linarith
    have hpf := rhsPartialFraction_sum_eq (k := (N : ℂ) + 1) hw0 hαβ hα1 hβ1 hne1 hne2 hne3 hne4
    have hpf' :
        (w ^ (-((N : ℂ) + 1) - 1) * (1 - α * w) * (1 - β * w)) /
          ((w ^ 2 - 2 * α * w + 1) * (w ^ 2 - 2 * β * w + 1)) =
        -rhsPartialFraction1 ((N : ℂ) + 1) α β w + rhsPartialFraction2 ((N : ℂ) + 1) α β w +
          rhsPartialFraction3 ((N : ℂ) + 1) α β w - rhsPartialFraction4 ((N : ℂ) + 1) α β w -
          rhsPartialFraction5 ((N : ℂ) + 1) α β w + rhsPartialFraction6 ((N : ℂ) + 1) α β w +
          rhsPartialFraction7 ((N : ℂ) + 1) α β w - rhsPartialFraction8 ((N : ℂ) + 1) α β w +
          rhsPartialFraction9 ((N : ℂ) + 1) α β w - rhsPartialFraction10 ((N : ℂ) + 1) α β w +
          rhsPartialFraction11 ((N : ℂ) + 1) α β w - rhsPartialFraction12 ((N : ℂ) + 1) α β w :=
      hpf.symm
    have hrew :
        (Complex.exp (w * y) * w ^ (-((N : ℂ) + 1) - 1) * (1 - α * w) * (1 - β * w)) /
          ((w ^ 2 - 2 * α * w + 1) * (w ^ 2 - 2 * β * w + 1)) =
        Complex.exp (w * y) *
          ((w ^ (-((N : ℂ) + 1) - 1) * (1 - α * w) * (1 - β * w)) /
            ((w ^ 2 - 2 * α * w + 1) * (w ^ 2 - 2 * β * w + 1))) := by ring
    rw [hrew, hpf']
    rw [rhsPartialFraction1_def, rhsPartialFraction2_def, rhsPartialFraction3_def,
      rhsPartialFraction4_def, rhsPartialFraction5_def, rhsPartialFraction6_def,
      rhsPartialFraction7_def, rhsPartialFraction8_def, rhsPartialFraction9_def,
      rhsPartialFraction10_def, rhsPartialFraction11_def, rhsPartialFraction12_def]
    dsimp only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, sa, sb, w1, w2, w3, w4]
    have he2 : -((N + 2 : ℕ) : ℂ) - 1 = -((N : ℂ) + 1) - 2 := by push_cast; ring
    have he1 : -((N + 1 : ℕ) : ℂ) - 1 = -((N : ℂ) + 1) - 1 := by push_cast; ring
    have he0 : -(N : ℂ) - 1 = -((N : ℂ) + 1) := by ring
    rw [he2, he1, he0]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hcongr]
  have hi1_2 : CircleIntegrable (fun w ↦ t1 w + t2 w) 0 R := hi1.add hi2
  have hi1_3 : CircleIntegrable (fun w ↦ t1 w + t2 w + t3 w) 0 R := hi1_2.add hi3
  have hi1_4 : CircleIntegrable (fun w ↦ t1 w + t2 w + t3 w + t4 w) 0 R := hi1_3.add hi4
  have hi1_5 : CircleIntegrable (fun w ↦ t1 w + t2 w + t3 w + t4 w + t5 w) 0 R := hi1_4.add hi5
  have hi1_6 : CircleIntegrable (fun w ↦ t1 w + t2 w + t3 w + t4 w + t5 w + t6 w) 0 R :=
    hi1_5.add hi6
  have hi1_7 : CircleIntegrable (fun w ↦ t1 w + t2 w + t3 w + t4 w + t5 w + t6 w + t7 w) 0 R :=
    hi1_6.add hi7
  have hi1_8 :
      CircleIntegrable (fun w ↦ t1 w + t2 w + t3 w + t4 w + t5 w + t6 w + t7 w + t8 w) 0 R :=
    hi1_7.add hi8
  have hi1_9 :
      CircleIntegrable
        (fun w ↦ t1 w + t2 w + t3 w + t4 w + t5 w + t6 w + t7 w + t8 w + t9 w) 0 R :=
    hi1_8.add hi9
  have hi1_10 :
      CircleIntegrable
        (fun w ↦ t1 w + t2 w + t3 w + t4 w + t5 w + t6 w + t7 w + t8 w + t9 w + t10 w) 0 R :=
    hi1_9.add hi10
  have hi1_11 :
      CircleIntegrable
        (fun w ↦
          t1 w + t2 w + t3 w + t4 w + t5 w + t6 w + t7 w + t8 w + t9 w + t10 w + t11 w) 0 R :=
    hi1_10.add hi11
  rw [circleIntegral.integral_add hi1_11 hi12, circleIntegral.integral_add hi1_10 hi11,
    circleIntegral.integral_add hi1_9 hi10, circleIntegral.integral_add hi1_8 hi9,
    circleIntegral.integral_add hi1_7 hi8, circleIntegral.integral_add hi1_6 hi7,
    circleIntegral.integral_add hi1_5 hi6, circleIntegral.integral_add hi1_4 hi5,
    circleIntegral.integral_add hi1_3 hi4, circleIntegral.integral_add hi1_2 hi3,
    circleIntegral.integral_add hi1 hi2]
  simp only [mul_add]
  dsimp only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12]
  rw [circleIntegral_pole_term (N + 2) y _ w1 hR hw1,
    circleIntegral_pole_term (N + 1) y _ w1 hR hw1,
    circleIntegral_pole_term (N + 2) y _ w2 hR hw2,
    circleIntegral_pole_term (N + 1) y _ w2 hR hw2,
    circleIntegral_pole_term N y _ w1 hR hw1,
    circleIntegral_pole_term N y _ w2 hR hw2,
    circleIntegral_pole_term (N + 2) y _ w3 hR hw3,
    circleIntegral_pole_term (N + 1) y _ w3 hR hw3,
    circleIntegral_pole_term N y _ w3 hR hw3,
    circleIntegral_pole_term (N + 2) y _ w4 hR hw4,
    circleIntegral_pole_term (N + 1) y _ w4 hR hw4,
    circleIntegral_pole_term N y _ w4 hR hw4]
  rw [rhsIGFTerm1_def, rhsIGFTerm2_def, rhsIGFTerm3_def, rhsIGFTerm4_def,
    rhsIGFTerm5_def, rhsIGFTerm6_def, rhsIGFTerm7_def, rhsIGFTerm8_def,
    rhsIGFTerm9_def, rhsIGFTerm10_def, rhsIGFTerm11_def, rhsIGFTerm12_def]
  dsimp only
  have hcpow_exp : ∀ w : ℂ, a ^ w = Complex.exp (y * w) := fun w ↦ by
    dsimp only [a]; rw [Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero y), hlog]
  have harg_exp : ∀ w : ℂ, -((-w) * Complex.log a) = y * w := fun w ↦ by
    dsimp only [a]; rw [hlog]; ring
  have he2 : -((N + 2 : ℕ) : ℂ) - 1 = -((N : ℂ) + 1) - 2 := by push_cast; ring
  have he1 : -((N + 1 : ℕ) : ℂ) - 1 = -((N : ℂ) + 1) - 1 := by push_cast; ring
  have he0 : -(N : ℂ) - 1 = -((N : ℂ) + 1) := by ring
  have hg2 : ((N + 2 : ℕ) : ℂ) + 1 = ((N : ℂ) + 1) + 2 := by push_cast; ring
  have hg1 : ((N + 1 : ℕ) : ℂ) + 1 = ((N : ℂ) + 1) + 1 := by push_cast; ring
  simp only [hcpow_exp, harg_exp, he2, he1, he0, hg2, hg1]
  dsimp only [sa, sb, w1, w2, w3, w4]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-! ### Section 5: Theorem 5.1 (`eq:cheby`) -/

/-- Exact Binet-type antidiagonal sum identity for products of Chebyshev polynomials:
`(T_{r+1}(α) - β T_r(α)) - (T_{r+1}(β) - α T_r(β)) = 2 (α - β) ∑_{n+p=r} T_n(α) T_p(β)`. -/
theorem chebyshev_antidiagonal_binet_identity (α β : ℂ) (r : ℕ) :
    ((Polynomial.Chebyshev.T ℂ (r + 1)).eval α - β * (Polynomial.Chebyshev.T ℂ r).eval α) -
      ((Polynomial.Chebyshev.T ℂ (r + 1)).eval β - α * (Polynomial.Chebyshev.T ℂ r).eval β) =
      2 * (α - β) * ∑ p ∈ Finset.antidiagonal r, chebyshevDoubleProd α β p.1 p.2 := by
  simp only [chebyshevDoubleProd_def]
  exact Polynomial.Chebyshev.sum_antidiagonal_T_mul_T α β r

private lemma antidiagonal_chebyshevDoubleProd_eq {α β : ℂ} (hαβ : α ≠ β) (r : ℕ) :
    let sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
    let sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
    let w1 : ℂ := α + Complex.I * sa
    let w2 : ℂ := α - Complex.I * sa
    let w3 : ℂ := β + Complex.I * sb
    let w4 : ℂ := β - Complex.I * sb
    ∑ p ∈ Finset.antidiagonal r, chebyshevDoubleProd α β p.1 p.2 =
      (((1 - β * w1) / w1) * w2 ^ r + ((1 - β * w2) / w2) * w1 ^ r -
        ((1 - α * w3) / w3) * w4 ^ r - ((1 - α * w4) / w4) * w3 ^ r) /
        (4 * (α - β)) := by
  intro sa sb w1 w2 w3 w4
  obtain ⟨hsum12, hw12⟩ := two_root_setup α
  obtain ⟨hsum34, hw34⟩ := two_root_setup β
  have hw1 : w1 ≠ 0 := left_ne_zero_of_mul_eq_one hw12
  have hw2 : w2 ≠ 0 := right_ne_zero_of_mul_eq_one hw12
  have hw3 : w3 ≠ 0 := left_ne_zero_of_mul_eq_one hw34
  have hw4 : w4 ≠ 0 := right_ne_zero_of_mul_eq_one hw34
  have hbin_id := chebyshev_antidiagonal_binet_identity α β r
  have hTa_r := Polynomial.Chebyshev.two_mul_eval_T_of_mul_eq_one hsum12 hw12 r
  have hTa_r1 := Polynomial.Chebyshev.two_mul_eval_T_of_mul_eq_one hsum12 hw12 (r + 1)
  have hTb_r := Polynomial.Chebyshev.two_mul_eval_T_of_mul_eq_one hsum34 hw34 r
  have hTb_r1 := Polynomial.Chebyshev.two_mul_eval_T_of_mul_eq_one hsum34 hw34 (r + 1)
  have hw1_rel : (1 - β * w1) / w1 = w2 - β := by
    rw [div_eq_iff hw1]; calc 1 - β * w1 = w1 * w2 - β * w1 := by rw [hw12]
      _ = (w2 - β) * w1 := by ring
  have hw2_rel : (1 - β * w2) / w2 = w1 - β := by
    rw [div_eq_iff hw2]; calc 1 - β * w2 = w1 * w2 - β * w2 := by rw [hw12]
      _ = (w1 - β) * w2 := by ring
  have hw3_rel : (1 - α * w3) / w3 = w4 - α := by
    rw [div_eq_iff hw3]; calc 1 - α * w3 = w3 * w4 - α * w3 := by rw [hw34]
      _ = (w4 - α) * w3 := by ring
  have hw4_rel : (1 - α * w4) / w4 = w3 - α := by
    rw [div_eq_iff hw4]; calc 1 - α * w4 = w3 * w4 - α * w4 := by rw [hw34]
      _ = (w3 - α) * w4 := by ring
  have h4ab : (4 : ℂ) * (α - β) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hαβ)
  rw [hw1_rel, hw2_rel, hw3_rel, hw4_rel, eq_div_iff h4ab]
  have h2 :
      2 * (((Polynomial.Chebyshev.T ℂ (r + 1)).eval α -
            β * (Polynomial.Chebyshev.T ℂ r).eval α) -
          ((Polynomial.Chebyshev.T ℂ (r + 1)).eval β -
            α * (Polynomial.Chebyshev.T ℂ r).eval β)) =
        ((w2 - β) * w2 ^ r + (w1 - β) * w1 ^ r -
          (w4 - α) * w4 ^ r - (w3 - α) * w3 ^ r) := by
    rw [show (r : ℤ) + 1 = ((r + 1 : ℕ) : ℤ) by omega]
    calc
      2 * (((Polynomial.Chebyshev.T ℂ ((r + 1 : ℕ) : ℤ)).eval α -
              β * (Polynomial.Chebyshev.T ℂ (r : ℤ)).eval α) -
            ((Polynomial.Chebyshev.T ℂ ((r + 1 : ℕ) : ℤ)).eval β -
              α * (Polynomial.Chebyshev.T ℂ (r : ℤ)).eval β))
          = (2 * (Polynomial.Chebyshev.T ℂ ((r + 1 : ℕ) : ℤ)).eval α -
              β * (2 * (Polynomial.Chebyshev.T ℂ (r : ℤ)).eval α)) -
            (2 * (Polynomial.Chebyshev.T ℂ ((r + 1 : ℕ) : ℤ)).eval β -
              α * (2 * (Polynomial.Chebyshev.T ℂ (r : ℤ)).eval β)) := by ring
      _ = ((w1 ^ (r + 1) + w2 ^ (r + 1)) - β * (w1 ^ r + w2 ^ r)) -
            ((w3 ^ (r + 1) + w4 ^ (r + 1)) - α * (w3 ^ r + w4 ^ r)) := by
            rw [hTa_r1, hTa_r, hTb_r1, hTb_r]
      _ = (w2 - β) * w2 ^ r + (w1 - β) * w1 ^ r -
            (w4 - α) * w4 ^ r - (w3 - α) * w3 ^ r := by ring
  linear_combination -2 * hbin_id + h2

private lemma exp_upperGamma_nat_succ_sum (N : ℕ) {ap w winv : ℂ}
    (hw0 : w ≠ 0) (hww : w * winv = 1) :
    Complex.exp (ap * w) * w ^ (-((N : ℂ) + 1)) *
      Complex.incompleteGamma ((N : ℂ) + 1) (ap * w) =
    (N.factorial : ℂ) *
      ∑ r ∈ Finset.Icc 1 (N + 1),
        (ap ^ (N + 1 - r) / ((N + 1 - r).factorial : ℂ)) * winv ^ r := by
  rw [Complex.incompleteGamma_nat_add_one N (ap * w)]
  have hexp_inv : Complex.exp (ap * w) * Complex.exp (-(ap * w)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  rw [Finset.mul_sum, Finset.mul_sum]
  have hbij_sum :
      (∑ j ∈ Finset.range (N + 1),
        Complex.exp (ap * w) * w ^ (-((N : ℂ) + 1)) *
          ((N.factorial : ℂ) * Complex.exp (-(ap * w)) *
            ((ap * w) ^ j / (j.factorial : ℂ)))) =
      ∑ r ∈ Finset.Icc 1 (N + 1),
        (N.factorial : ℂ) * ((ap ^ (N + 1 - r) / ((N + 1 - r).factorial : ℂ)) * winv ^ r) := by
    refine Finset.sum_bij (fun j _ ↦ N + 1 - j)
      (fun j hj ↦ by
        have hj_lt : j < N + 1 := Finset.mem_range.mp hj
        rw [Finset.mem_Icc]; omega)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by
        have h1 : j₁ < N + 1 := Finset.mem_range.mp hj₁
        have h2 : j₂ < N + 1 := Finset.mem_range.mp hj₂
        omega)
      (fun r hr ↦ by
        rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
        exact ⟨N + 1 - r, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun j hj ↦ ?_)
    have hj_le : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [show N + 1 - (N + 1 - j) = j by omega]
    have hw_pow : w ^ (-((N : ℂ) + 1)) * w ^ j = winv ^ (N + 1 - j) := by
      have hsub : -((N : ℂ) + 1) = -(((N + 1 : ℕ)) : ℂ) := by push_cast; ring
      conv_lhs =>
        rw [hsub, Complex.cpow_neg, Complex.cpow_natCast,
          show N + 1 = (N + 1 - j) + j by omega, pow_add, mul_inv]
      have hinv_j : (w ^ j)⁻¹ * w ^ j = 1 := inv_mul_cancel₀ (pow_ne_zero j hw0)
      have hinv_r : (w ^ (N + 1 - j))⁻¹ = winv ^ (N + 1 - j) := by
        rw [← inv_pow, inv_eq_of_mul_eq_one_right hww]
      calc ((w ^ (N + 1 - j))⁻¹ * (w ^ j)⁻¹) * w ^ j
          = (w ^ (N + 1 - j))⁻¹ * ((w ^ j)⁻¹ * w ^ j) := by ring
        _ = winv ^ (N + 1 - j) := by rw [hinv_j, mul_one, hinv_r]
    calc
      Complex.exp (ap * w) * w ^ (-((N : ℂ) + 1)) *
          ((N.factorial : ℂ) * Complex.exp (-(ap * w)) * ((ap * w) ^ j / (j.factorial : ℂ)))
          = (N.factorial : ℂ) * (Complex.exp (ap * w) * Complex.exp (-(ap * w))) *
              (ap ^ j / (j.factorial : ℂ)) * (w ^ (-((N : ℂ) + 1)) * w ^ j) := by
              rw [mul_pow, div_eq_mul_inv]; ring
      _ = (N.factorial : ℂ) * ((ap ^ j / (j.factorial : ℂ)) * winv ^ (N + 1 - j)) := by
              rw [hexp_inv, mul_one, hw_pow]; ring
  exact hbij_sum.trans (Finset.mul_sum (Finset.Icc 1 (N + 1)) _ (N.factorial : ℂ)).symm

/-- **Theorem 5.1 (4-term reduced form)**: exact evaluation of `chebyDoubleSeries` at `k = N + 1`
for all `N : ℕ` and `a, α, β : ℂ` with `a ≠ 0` and `α ≠ β` (including `α = ±1` or `β = ±1`). -/
theorem theorem_5_1_chebyClosedFormReduced (N : ℕ) {a α β : ℂ}
    (ha : a ≠ 0) (hαβ : α ≠ β) :
    chebyDoubleSeries a ((N : ℂ) + 1) α β =
      chebyClosedFormReduced a ((N : ℂ) + 1) α β := by
  rw [chebyDoubleSeries_nat_succ_eq_sum, chebyClosedFormReduced_def]; dsimp only
  obtain ⟨_, hw12⟩ := two_root_setup α
  obtain ⟨_, hw34⟩ := two_root_setup β
  set sa : ℂ := (1 - α ^ 2) ^ ((1 : ℂ) / 2)
  set sb : ℂ := (1 - β ^ 2) ^ ((1 : ℂ) / 2)
  set w1 : ℂ := α + Complex.I * sa
  set w2 : ℂ := α - Complex.I * sa
  set w3 : ℂ := β + Complex.I * sb
  set w4 : ℂ := β - Complex.I * sb
  set ap : ℂ := a * (Real.pi : ℂ)
  have hw1 : w1 ≠ 0 := left_ne_zero_of_mul_eq_one hw12
  have hw2 : w2 ≠ 0 := right_ne_zero_of_mul_eq_one hw12
  have hw3 : w3 ≠ 0 := left_ne_zero_of_mul_eq_one hw34
  have hw4 : w4 ≠ 0 := right_ne_zero_of_mul_eq_one hw34
  have hab : α - β ≠ 0 := sub_ne_zero.mpr hαβ
  have hap : ap ≠ 0 := mul_ne_zero ha (by exact_mod_cast Real.pi_ne_zero)
  have hNfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hassoc : ∀ c x y z : ℂ, c * x * y * z = c * (x * y * z) := fun _ _ _ _ ↦ by ring
  rw [hassoc ((1 - β * w1) / w1), hassoc ((1 - β * w2) / w2),
    hassoc ((1 - α * w3) / w3), hassoc ((1 - α * w4) / w4),
    exp_upperGamma_nat_succ_sum N hw1 hw12,
    exp_upperGamma_nat_succ_sum N hw2 (by rw [mul_comm]; exact hw12),
    exp_upperGamma_nat_succ_sum N hw3 hw34,
    exp_upperGamma_nat_succ_sum N hw4 (by rw [mul_comm]; exact hw34)]
  have hsplit0 : (Finset.range (N + 2)) = insert 0 (Finset.Icc 1 (N + 1)) := by
    ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit0, Finset.sum_insert (by simp)]
  have hr0 :
      (((N.factorial : ℂ) / ((N + 1 - 0).factorial : ℂ)) / ap ^ 0) *
        ∑ p ∈ Finset.antidiagonal 0, chebyshevDoubleProd α β p.1 p.2 =
      1 / ((N : ℂ) + 1) := by
    simp only [Nat.sub_zero, pow_zero, div_one, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      chebyshevDoubleProd_zero_zero, mul_one, Nat.factorial_succ, Nat.cast_mul]
    field_simp [hNfac]; push_cast; ring
  rw [hr0]; congr 1; simp_rw [antidiagonal_chebyshevDoubleProd_eq hαβ]
  have hfactor : ∀ c : ℂ, ∀ f : ℕ → ℂ,
      c * ((N.factorial : ℂ) * ∑ r ∈ Finset.Icc 1 (N + 1), f r) =
        ∑ r ∈ Finset.Icc 1 (N + 1), (N.factorial : ℂ) * (c * f r) := fun c f ↦ by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ by ring
  rw [hfactor ((1 - β * w1) / w1), hfactor ((1 - β * w2) / w2),
    hfactor ((1 - α * w3) / w3), hfactor ((1 - α * w4) / w4),
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hr_le : r ≤ N + 1 := (Finset.mem_Icc.mp hr).2
  have hap_pow : ap ^ ((N : ℂ) + 1) = ap ^ (N + 1 - r) * ap ^ r := by
    have hcast : (N : ℂ) + 1 = (((N + 1 : ℕ)) : ℂ) := by push_cast; ring
    rw [hcast, Complex.cpow_natCast, ← pow_add, Nat.sub_add_cancel hr_le]
  have hrfac : (((N + 1 - r).factorial : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hap_pow]
  dsimp only [w1, w2, w3, w4, sa, sb] at hw1 hw2 hw3 hw4 ⊢
  field_simp [hap, hab, hrfac, hw1, hw2, hw3, hw4]

/-- **Theorem 5.1 (`eq:cheby` in `arXiv:2210.15485v1`)**: exact 16-term incomplete-gamma closed
form of the double Chebyshev series at `k = N + 1` for all `N : ℕ` and `a, α, β : ℂ` with
`a ≠ 0`, `α ≠ β`, `α^2 ≠ 1`, `β^2 ≠ 1`. -/
theorem theorem_5_1_chebyClosedForm (N : ℕ) {a α β : ℂ}
    (ha : a ≠ 0) (hαβ : α ≠ β) (hα1 : α ^ 2 ≠ 1) (hβ1 : β ^ 2 ≠ 1) :
    chebyDoubleSeries a ((N : ℂ) + 1) α β =
      chebyClosedForm a ((N : ℂ) + 1) α β := by
  rw [theorem_5_1_chebyClosedFormReduced N ha hαβ]
  refine (chebyClosedForm_eq_reduced ha
    (by exact_mod_cast Nat.succ_ne_zero N)
    (by exact_mod_cast Nat.succ_ne_zero (N + 1)) hαβ hα1 hβ1 ?_).symm
  dsimp only
  have hpow_nat : ∀ z w : ℂ, (z * w) ^ ((N : ℂ) + 1) = z ^ ((N : ℂ) + 1) * w ^ ((N : ℂ) + 1) := by
    intro z w
    have hcast : (N : ℂ) + 1 = (((N + 1 : ℕ)) : ℂ) := by push_cast; ring
    rw [hcast, Complex.cpow_natCast, Complex.cpow_natCast, Complex.cpow_natCast, mul_pow]
  exact ⟨hpow_nat _ _, hpow_nat _ _, hpow_nat _ _, hpow_nat _ _⟩

/-- Contour-integral derivation of the double Chebyshev closed-form identity at positive integer
order `N + 1` and `a = b`, chaining the termwise contour expansion, partial-fraction
incomplete-gamma decomposition, and prefactor cancellation inside the joint convergence annulus. -/
theorem theorem_5_1_via_contour (N : ℕ) {b α β : ℂ} {R : ℝ} (hR : 0 < R) (hb : b ≠ 0)
    (hlog : Complex.log (Complex.exp (b * (Real.pi : ℂ))) = b * (Real.pi : ℂ))
    (hαβ : α ≠ β) (hα1 : α ^ 2 ≠ 1) (hβ1 : β ^ 2 ≠ 1)
    (hw1_in : ‖α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1)
    (hw2_in : ‖α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1)
    (hw3_in : ‖β + Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1)
    (hw4_in : ‖β - Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1)
    (hw1_out : R < ‖α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖)
    (hw2_out : R < ‖α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖)
    (hw3_out : R < ‖β + Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)‖)
    (hw4_out : R < ‖β - Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)‖) :
    chebyDoubleSeries b ((N : ℂ) + 1) α β = chebyClosedForm b ((N : ℂ) + 1) α β := by
  set bp : ℂ := b * (Real.pi : ℂ)
  set a : ℂ := Complex.exp bp
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hbp : bp ≠ 0 := mul_ne_zero hb hpi
  have ha : a ≠ 0 := Complex.exp_ne_zero bp
  have hN1 : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have hN2 : ((N : ℂ) + 1) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (N + 1)
  have hGN : Complex.Gamma ((N : ℂ) + 1) = (N.factorial : ℂ) :=
    Complex.Gamma_nat_eq_factorial N
  have hGN_ne : Complex.Gamma ((N : ℂ) + 1) ≠ 0 := by
    rw [hGN]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hpref : bp ^ ((N : ℂ) + 1) / Complex.Gamma ((N : ℂ) + 1) ≠ 0 := by
    refine div_ne_zero ?_ hGN_ne
    rw [Complex.cpow_def_of_ne_zero hbp]
    exact Complex.exp_ne_zero _
  obtain ⟨h12, h23, h34⟩ :=
    chebyLeftHandContour_four_eq ha N hR hw1_in hw2_in hw3_in hw4_in
  have hcontour :
      (∑' p : ℕ × ℕ,
        (chebyshevDoubleProd α β p.1 p.2 *
          (Complex.log a) ^ (((N : ℂ) + 1) - (p.1 : ℂ) - (p.2 : ℂ))) /
          Complex.Gamma (((N : ℂ) + 1) - (p.1 : ℂ) - (p.2 : ℂ) + 1)) =
      (bp ^ ((N : ℂ) + 1) / Complex.Gamma ((N : ℂ) + 1)) *
        chebyClosedForm b ((N : ℂ) + 1) α β := by
    have haw : ∀ w : ℂ, a ^ w = Complex.exp (w * bp) := fun w ↦ by
      dsimp only [a]
      rw [Complex.cpow_def_of_ne_zero ha, hlog, mul_comm]
    calc
      (∑' p : ℕ × ℕ,
          (chebyshevDoubleProd α β p.1 p.2 *
            (Complex.log a) ^ (((N : ℂ) + 1) - (p.1 : ℂ) - (p.2 : ℂ))) /
            Complex.Gamma (((N : ℂ) + 1) - (p.1 : ℂ) - (p.2 : ℂ) + 1))
          = (2 * Real.pi * Complex.I)⁻¹ *
              ∮ w in C(0, R),
                (a ^ w * w ^ (-((N : ℂ) + 1) - 1) * (1 - α * w) * (1 - β * w)) /
                  ((w ^ 2 - 2 * α * w + 1) * (w ^ 2 - 2 * β * w + 1)) :=
            h12.trans (h23.trans h34)
      _ = (2 * Real.pi * Complex.I)⁻¹ *
              ∮ w in C(0, R),
                (Complex.exp (w * bp) * w ^ (-((N : ℂ) + 1) - 1) *
                    (1 - α * w) * (1 - β * w)) /
                  ((w ^ 2 - 2 * α * w + 1) * (w ^ 2 - 2 * β * w + 1)) := by
            simp only [haw]
      _ = rhsIGFTerm1 a ((N : ℂ) + 1) α β + rhsIGFTerm2 a ((N : ℂ) + 1) α β +
            rhsIGFTerm3 a ((N : ℂ) + 1) α β + rhsIGFTerm4 a ((N : ℂ) + 1) α β +
            rhsIGFTerm5 a ((N : ℂ) + 1) α β + rhsIGFTerm6 a ((N : ℂ) + 1) α β +
            rhsIGFTerm7 a ((N : ℂ) + 1) α β + rhsIGFTerm8 a ((N : ℂ) + 1) α β +
            rhsIGFTerm9 a ((N : ℂ) + 1) α β + rhsIGFTerm10 a ((N : ℂ) + 1) α β +
            rhsIGFTerm11 a ((N : ℂ) + 1) α β + rhsIGFTerm12 a ((N : ℂ) + 1) α β :=
            chebyContour_eq_rhsIGFTerm_sum b N hR hlog hαβ hα1 hβ1
              hw1_out hw2_out hw3_out hw4_out
      _ = (bp ^ ((N : ℂ) + 1) / Complex.Gamma ((N : ℂ) + 1)) *
            chebyClosedForm b ((N : ℂ) + 1) α β :=
            rhsIGFTerm_sum_eq_chebyClosedForm hlog hb hN1 hN2 hGN_ne hαβ hα1 hβ1
  have hlhs :
      (∑' p : ℕ × ℕ,
        (chebyshevDoubleProd α β p.1 p.2 *
          (Complex.log a) ^ (((N : ℂ) + 1) - (p.1 : ℂ) - (p.2 : ℂ))) /
          Complex.Gamma (((N : ℂ) + 1) - (p.1 : ℂ) - (p.2 : ℂ) + 1)) =
      (bp ^ ((N : ℂ) + 1) / Complex.Gamma ((N : ℂ) + 1)) *
        chebyDoubleSeries b ((N : ℂ) + 1) α β := by
    have hloga : Complex.log a = bp := hlog
    rw [hloga, chebyDoubleSeries_def,
      ← (summable_chebyDoubleSeriesTerm_nat_succ b α β N).tsum_mul_left]
    refine tsum_congr fun p ↦ ?_
    by_cases hp : N + 2 ≤ p.1 + p.2
    · have hzero := chebyDoubleSeriesTerm_nat_succ_eq_zero b α β N p hp
      let r : ℕ := p.1 + p.2 - (N + 2)
      have harg : ((N : ℂ) + 1) - (p.1 : ℂ) - (p.2 : ℂ) + 1 = -(r : ℂ) := by
        dsimp [r]; rw [Nat.cast_sub hp]; push_cast; ring
      rw [hzero, mul_zero, harg, Complex.Gamma_neg_nat_eq_zero, div_zero]
    · push Not at hp
      have hm_le : p.1 + p.2 ≤ N + 1 := by omega
      have harg_pow :
          ((N : ℂ) + 1) - (p.1 : ℂ) - (p.2 : ℂ) = ((N + 1 - (p.1 + p.2) : ℕ) : ℂ) := by
        rw [Nat.cast_sub hm_le]; push_cast; ring
      have harg_gamma :
          ((N : ℂ) + 1) - (p.1 : ℂ) - (p.2 : ℂ) + 1 =
            ((N + 1 - (p.1 + p.2) : ℕ) : ℂ) + 1 := by
        rw [harg_pow]
      have hN_pow :
          bp ^ ((N : ℂ) + 1) = bp ^ (N + 1 - (p.1 + p.2)) * bp ^ (p.1 + p.2) := by
        have hcast : (N : ℂ) + 1 = (((N + 1 : ℕ)) : ℂ) := by push_cast; ring
        rw [hcast, Complex.cpow_natCast, ← pow_add, Nat.sub_add_cancel hm_le]
      have hrfac : (((N + 1 - (p.1 + p.2)).factorial : ℂ)) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hNfac : (N.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
      have hpoch :
          1 / Hypergeometric.bilateralPochhammer ((N : ℂ) + 1) (1 - ((p.1 + p.2 : ℕ) : ℤ)) =
            (N.factorial : ℂ) / ((N + 1 - (p.1 + p.2)).factorial : ℂ) :=
        one_div_bilateralPochhammer_nat_succ_of_le N (p.1 + p.2) hm_le
      rw [harg_gamma, harg_pow, Complex.cpow_natCast, Complex.Gamma_nat_eq_factorial,
        chebyDoubleSeriesTerm_def, hGN, hN_pow, div_eq_mul_inv (chebyshevDoubleProd _ _ _ _),
        mul_inv, ← one_div (Hypergeometric.bilateralPochhammer _ _), hpoch]
      have hbp_pow : bp ^ (p.1 + p.2) ≠ 0 := pow_ne_zero _ hbp
      field_simp [hbp_pow, hNfac, hrfac]
      rfl
  exact mul_left_cancel₀ hpref (hlhs.symm.trans hcontour)

/-- Joint non-vacuity witness showing that all hypotheses of `theorem_5_1_via_contour` hold
simultaneously on a genuine non-degenerate configuration. -/
theorem contour_hypotheses_nonvacuous :
    ∃ (_N : ℕ) (b α β : ℂ) (R : ℝ),
      0 < R ∧ b ≠ 0 ∧
      Complex.log (Complex.exp (b * (Real.pi : ℂ))) = b * (Real.pi : ℂ) ∧
      α ≠ β ∧ α ^ 2 ≠ 1 ∧ β ^ 2 ≠ 1 ∧
      ‖α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1 ∧
      ‖α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1 ∧
      ‖β + Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1 ∧
      ‖β - Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)‖ * R < 1 ∧
      R < ‖α + Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖ ∧
      R < ‖α - Complex.I * (1 - α ^ 2) ^ ((1 : ℂ) / 2)‖ ∧
      R < ‖β + Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)‖ ∧
      R < ‖β - Complex.I * (1 - β ^ 2) ^ ((1 : ℂ) / 2)‖ := by
  refine ⟨1, 1, 0, 1 / 2, 1 / 2, by norm_num, one_ne_zero, ?_, by norm_num,
    by norm_num, by norm_num, ?_⟩
  · refine Complex.log_exp ?_ ?_ <;> simp [Real.pi_pos, Real.pi_nonneg]
  · have hα_cpow : (1 - (0 : ℂ) ^ 2) ^ ((1 : ℂ) / 2) = 1 := by norm_num
    have hsb_eq :
        (1 - ((1 / 2 : ℂ) ^ 2)) ^ ((1 : ℂ) / 2) = ((Real.sqrt (3 / 4) : ℝ) : ℂ) := by
      have h34 : (1 : ℂ) - (1 / 2 : ℂ) ^ 2 = (((3 / 4 : ℝ) : ℂ)) := by norm_num
      have hhalf : ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℂ)) := by norm_num
      rw [h34, hhalf, ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3 / 4), ← Real.sqrt_eq_rpow]
    have hw3_norm :
        ‖(1 / 2 : ℂ) + Complex.I * ((Real.sqrt (3 / 4) : ℝ) : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have hre : ((1 / 2 : ℂ) + Complex.I * ((Real.sqrt (3 / 4) : ℝ) : ℂ)).re = 1 / 2 := by
        simp
      have him : ((1 / 2 : ℂ) + Complex.I * ((Real.sqrt (3 / 4) : ℝ) : ℂ)).im =
          Real.sqrt (3 / 4) := by
        simp
      rw [hre, him, Real.mul_self_sqrt (by norm_num)]
      norm_num
    have hw4_norm :
        ‖(1 / 2 : ℂ) - Complex.I * ((Real.sqrt (3 / 4) : ℝ) : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      have hre : ((1 / 2 : ℂ) - Complex.I * ((Real.sqrt (3 / 4) : ℝ) : ℂ)).re = 1 / 2 := by
        simp
      have him : ((1 / 2 : ℂ) - Complex.I * ((Real.sqrt (3 / 4) : ℝ) : ℂ)).im =
          -Real.sqrt (3 / 4) := by
        simp
      rw [hre, him, neg_mul_neg, Real.mul_self_sqrt (by norm_num)]
      norm_num
    simp only [hα_cpow, hsb_eq, hw3_norm, hw4_norm]
    norm_num [Complex.norm_I]

end Papers.arxiv_2210_15485

end
