module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalfa Douak, Pascal Maroni, "On a new
   class of 2-orthogonal polynomials, II_The integral representations", arXiv:2212.11949,
   https://arxiv.org/abs/2212.11949. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2212_11949.IntegralReduction
public import Papers.arxiv_2212_11949.TricomiHelpers

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Parabolic-Tricomi Counterexamples in Subcases IV.1 and V.1

Formalizes the parabolic-Tricomi ODE-residual, origin derivative-jump, and distributional
System `(S₁)`/`(S₂)` counterexamples for Subcases IV.1 and V.1 of Douak–Maroni
(`arXiv:2212.11949`) under standard Lean axioms.

## Main declarations

* Parabolic-Tricomi weight, ODE residual, and Subcase IV.1 counterexamples:
  `Papers.«arxiv-2212.11949».caseIV1PaperW0`,
  `Papers.«arxiv-2212.11949».caseIV1PaperW0_ode_residual`,
  `Papers.«arxiv-2212.11949».caseIV1_c0_erratum`,
  `Papers.«arxiv-2212.11949».tendsto_deriv_caseIV1PaperW0_zero`, and
  `Papers.«arxiv-2212.11949».caseIV1PaperW0_jump_and_system1_erratum`.
* Subcase V.1 ODE and System `(S₂)` counterexamples:
  `Papers.«arxiv-2212.11949».caseV1_ode_erratum` and
  `Papers.«arxiv-2212.11949».caseV1PaperW0_system2_erratum`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_11949

open Filter MeasureTheory Polynomial Real Set
open scoped Topology

/-! ### 1. Shared Analytic Helpers -/

section SharedHelpers

private lemma integrable_of_Iio_of_Ioi {f : ℝ → ℝ} (hl : IntegrableOn f (Iio 0))
    (hr : IntegrableOn f (Ioi 0)) : Integrable f :=
  integrableOn_univ.mp ((Iic_union_Ioi (a := (0 : ℝ)) ▸ integrableOn_union).mpr
    ⟨by rwa [integrableOn_Iic_iff_integrableOn_Iio], hr⟩)

private lemma integrableOn_Iio_of_neg {f : ℝ → ℝ}
    (h : IntegrableOn (fun x ↦ f (-x)) (Ioi 0)) : IntegrableOn f (Iio 0) := by
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (Homeomorph.neg ℝ).measurableEmbedding]
  simpa [Function.comp_def] using h

private lemma tendsto_const_mul_zero_congr {α : Type*} {l : Filter α} {f g : α → ℝ} (c : ℝ)
    (hf : Tendsto f l (𝓝 0)) (heq : ∀ᶠ x in l, c * f x = g x) : Tendsto g l (𝓝 0) := by
  simpa only [mul_zero] using (hf.const_mul c).congr' heq

private lemma tendsto_nhdsLT_of_symm {f g : ℝ → ℝ} {L : ℝ} (hg : Tendsto g (𝓝[>] 0) (𝓝 L))
    (heq : ∀ x < 0, g (-x) = f x) : Tendsto f (𝓝[<] 0) (𝓝 L) :=
  (hg.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    (Eventually.mono self_mem_nhdsWithin fun _ hx ↦ neg_pos.mpr hx))).congr'
    (Eventually.mono self_mem_nhdsWithin fun x hx ↦ heq x hx)

private lemma tendsto_atBot_of_symm {f g : ℝ → ℝ} (c : ℝ) (hg : Tendsto g atTop (𝓝 0))
    (heq : ∀ x < 0, c * g (-x) = f x) : Tendsto f atBot (𝓝 0) :=
  tendsto_const_mul_zero_congr c (hg.comp tendsto_neg_atBot_atTop)
    (Eventually.mono (eventually_lt_atBot 0) heq)

private lemma realKummerU_antiOn_Ioi {a : ℝ} (ha : 0 < a) (c : ℝ) :
    AntitoneOn (realKummerU a c) (Ioi 0) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioi (0 : ℝ)) (continuousOn_realKummerU_Ioi ha c)
    (fun x hx ↦ ?_) fun x hx ↦ ?_
  · rw [interior_Ioi] at hx
    exact (hasDerivAt_realKummerU ha c hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at hx
    rw [deriv_realKummerU ha c hx]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le)
      (realKummerU_pos (by linarith) hx).le

private lemma tendsto_sum_zero {α : Type*} {l : Filter α} {s : Finset ℕ} {f : ℕ → α → ℝ}
    (hf : ∀ k ∈ s, Tendsto (f k) l (𝓝 0)) : Tendsto (fun x ↦ ∑ k ∈ s, f k x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert k s hk ih =>
    simpa [Finset.sum_insert hk] using (hf k (Finset.mem_insert_self k s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma pow_mul_exp_neg_sq_props {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2)) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2)) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2)) atBot (𝓝 0) := by
  have hIoi : IntegrableOn (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq ha (s := (n : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) n])).congr_fun
      (fun _ _ ↦ by dsimp only; rw [rpow_natCast]) measurableSet_Ioi
  have hint : Integrable (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2)) :=
    integrable_of_Iio_of_Ioi (integrableOn_Iio_of_neg
      (IntegrableOn.congr_fun (hIoi.const_mul ((-1 : ℝ) ^ n))
        (fun _ _ ↦ by rw [neg_sq, ← mul_assoc, ← mul_pow, neg_one_mul])
        measurableSet_Ioi)) hIoi
  have htop : Tendsto (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2)) atTop (𝓝 0) := by
    have h0 := (rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg ha (n : ℝ)).tendsto_zero_of_tendsto
      (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)))
    exact h0.congr' (Eventually.mono (eventually_gt_atTop 0) fun _ _ ↦ by
      change _ ^ (n : ℝ) * _ = _ ^ n * _; rw [rpow_natCast, neg_mul])
  exact ⟨hint, htop, tendsto_atBot_of_symm ((-1 : ℝ) ^ n) htop fun _ _ ↦ by
    rw [neg_sq, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg]⟩

private lemma pow_mul_exp_neg_quad_props {a : ℝ} (ha : 0 < a) (b : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2 + b * x)) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2 + b * x)) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * exp (-a * x ^ 2 + b * x)) atBot (𝓝 0) := by
  let c : ℝ := b / (2 * a)
  let K : ℝ := exp (b ^ 2 / (4 * a))
  have hpow (x : ℝ) : (x + c) ^ n =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * c ^ (n - k) * x ^ k := by
    rw [add_pow]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsq (x : ℝ) : -a * (x + c) ^ 2 + b * (x + c) = -a * x ^ 2 + b ^ 2 / (4 * a) := by
    dsimp [c]; field_simp [ha.ne']; ring
  have hshift (x : ℝ) : x ^ n * exp (-a * x ^ 2 + b * x) =
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * c ^ (n - k) * K *
        ((x - c) ^ k * exp (-a * (x - c) ^ 2)) := by
    have h1 := hpow (x - c); have h2 := hsq (x - c); rw [sub_add_cancel] at h1 h2
    rw [h1, h2, exp_add, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ by dsimp [K]; ring
  have hint_s : Integrable (fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * c ^ (n - k) * K * ((x - c) ^ k * exp (-a * (x - c) ^ 2))) :=
    integrable_finsetSum _ fun k _ ↦
      ((pow_mul_exp_neg_sq_props ha k).1.comp_sub_right c).const_mul _
  have hlim_s : ∀ {l : Filter ℝ},
      (∀ k : ℕ, Tendsto (fun x : ℝ ↦ x ^ k * exp (-a * x ^ 2)) l (𝓝 0)) →
      Tendsto (fun x : ℝ ↦ x - c) l l →
      Tendsto (fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * c ^ (n - k) * K *
        ((x - c) ^ k * exp (-a * (x - c) ^ 2))) l (𝓝 0) := fun hk hl ↦
    tendsto_sum_zero fun k _ ↦ by
      simpa using ((hk k).comp hl).const_mul ((n.choose k : ℝ) * c ^ (n - k) * K)
  exact ⟨hint_s.congr (Eventually.of_forall fun x ↦ (hshift x).symm),
    (hlim_s (fun k ↦ (pow_mul_exp_neg_sq_props ha k).2.1)
      (tendsto_atTop_add_const_right atTop (-c) tendsto_id)).congr (fun x ↦ (hshift x).symm),
    (hlim_s (fun k ↦ (pow_mul_exp_neg_sq_props ha k).2.2)
      (tendsto_atBot_add_const_right atBot (-c) tendsto_id)).congr (fun x ↦ (hshift x).symm)⟩

end SharedHelpers

/-! ### 2. Parabolic-Tricomi Counterexamples and Smooth `erfc` Representations -/

section CaseIV1AndV1

/-- Unnormalized parabolic Tricomi candidate weight on `ℝ`. -/
def caseIV1PaperW0 (r α x : ℝ) : ℝ :=
  exp (-r * x ^ 2 + x / (2 * r)) * realKummerU α (1 / 2) (r * x ^ 2)

/-- Definitional unfolding of `caseIV1PaperW0`. -/
theorem caseIV1PaperW0_def (r α x : ℝ) :
    caseIV1PaperW0 r α x =
      exp (-r * x ^ 2 + x / (2 * r)) * realKummerU α (1 / 2) (r * x ^ 2) := by rfl

/-- Pointwise evaluation of `caseIV1PaperW0`. -/
@[simp]
theorem caseIV1PaperW0_apply (r α x : ℝ) :
    caseIV1PaperW0 r α x =
      exp (-r * x ^ 2 + x / (2 * r)) * realKummerU α (1 / 2) (r * x ^ 2) := by rfl

private def caseIV1PaperDeriv (r α x : ℝ) : ℝ :=
  exp (-r * x ^ 2 + x / (2 * r)) *
    ((1 / (2 * r) - 2 * r * x) * realKummerU α (1 / 2) (r * x ^ 2) -
      2 * α * r * x * realKummerU (α + 1) (3 / 2) (r * x ^ 2))

private def caseIV1PaperDeriv2 (r α x : ℝ) : ℝ :=
  exp (-r * x ^ 2 + x / (2 * r)) *
    (((1 / (2 * r) - 2 * r * x) ^ 2 - 2 * r) * realKummerU α (1 / 2) (r * x ^ 2) -
      2 * α * r * (1 + (1 / r - 4 * r * x) * x) * realKummerU (α + 1) (3 / 2) (r * x ^ 2) +
      4 * α * (α + 1) * r ^ 2 * x ^ 2 * realKummerU (α + 2) (5 / 2) (r * x ^ 2))

private lemma hasDerivAt_quad_exp (r x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ exp (-r * t ^ 2 + t / (2 * r)))
      ((-r * (2 * x) + 1 / (2 * r)) * exp (-r * x ^ 2 + x / (2 * r))) x := by
  simpa [div_eq_mul_inv, mul_comm] using
    (((hasDerivAt_pow 2 x).const_mul (-r)).add ((hasDerivAt_id x).mul_const (2 * r)⁻¹)).exp

private lemma hasDerivAt_realKummerU_sq {a c r x : ℝ} (ha : 0 < a) (hr : 0 < r) (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ realKummerU a c (r * t ^ 2))
      ((-a * realKummerU (a + 1) (c + 1) (r * x ^ 2)) * (2 * r * x)) x := by
  have hd : HasDerivAt (fun t : ℝ ↦ r * t ^ 2) (2 * r * x) x :=
    ((hasDerivAt_pow 2 x).const_mul r).congr_deriv (by rw [Nat.cast_ofNat, pow_one]; ring)
  exact (hasDerivAt_realKummerU ha c (mul_pos hr (sq_pos_of_ne_zero hx))).comp x hd

private lemma hasDerivAt_caseIV1PaperW0 {r α x : ℝ} (hr : 0 < r) (hα : 0 < α) (hx : x ≠ 0) :
    HasDerivAt (caseIV1PaperW0 r α) (caseIV1PaperDeriv r α x) x := by
  have hU := hasDerivAt_realKummerU_sq (c := 1 / 2) hα hr hx
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hU
  refine ((hasDerivAt_quad_exp r x).mul hU).congr_deriv ?_
  dsimp only [caseIV1PaperDeriv]; ring

private lemma hasDerivAt_caseIV1PaperDeriv {r α x : ℝ} (hr : 0 < r) (hα : 0 < α) (hx : x ≠ 0) :
    HasDerivAt (caseIV1PaperDeriv r α) (caseIV1PaperDeriv2 r α x) x := by
  have hU1_r := hasDerivAt_realKummerU_sq (c := 1 / 2) hα hr hx
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hU1_r
  have hU2_r := hasDerivAt_realKummerU_sq (a := α + 1) (c := 3 / 2) (by linarith) hr hx
  rw [show α + 1 + 1 = α + 2 by ring, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num] at hU2_r
  have hl1 : HasDerivAt (fun t : ℝ ↦ 1 / (2 * r) - 2 * r * t) (-2 * r) x := by
    simpa using ((hasDerivAt_id x).const_mul (2 * r)).const_sub (1 / (2 * r))
  have hl2 : HasDerivAt (fun t : ℝ ↦ 2 * α * r * t) (2 * α * r) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * α * r)
  refine ((hasDerivAt_quad_exp r x).mul ((hl1.mul hU1_r).sub (hl2.mul hU2_r))).congr_deriv ?_
  dsimp only [caseIV1PaperDeriv2, Pi.sub_apply, Pi.mul_apply]; ring

/-- Exact second-order ODE residual of `caseIV1PaperW0 r α` on `ℝ \ {0}` under standard Lean
axioms, isolating the linear shift obstruction `1 / r - α₁ - 2 * r * β₀`. -/
theorem caseIV1PaperW0_ode_residual {r α β₀ α₁ x : ℝ} (hr : 0 < r) (hα : 0 < α) (hx : x ≠ 0) :
    deriv (deriv (caseIV1PaperW0 r α)) x +
        (2 * r * x - 2 * r * β₀ - α₁) * deriv (caseIV1PaperW0 r α) x +
        (-x + β₀ + 2 * r) * caseIV1PaperW0 r α x =
      exp (-r * x ^ 2 + x / (2 * r)) *
        ((1 / r - α₁ - 2 * r * β₀) * (-2 * r * x * realKummerU α (3 / 2) (r * x ^ 2)) +
          4 * r * (α - (2 * r * α₁ - 1) / (16 * r ^ 3)) * realKummerU α (1 / 2) (r * x ^ 2)) := by
  have hrx2 : 0 < r * x ^ 2 := mul_pos hr (sq_pos_of_ne_zero hx)
  have hd_ev : deriv (caseIV1PaperW0 r α) =ᶠ[𝓝 x] caseIV1PaperDeriv r α :=
    eventually_of_mem (isOpen_ne.mem_nhds hx) fun _ hy ↦ (hasDerivAt_caseIV1PaperW0 hr hα hy).deriv
  rw [hd_ev.deriv_eq, (hasDerivAt_caseIV1PaperDeriv hr hα hx).deriv,
    (hasDerivAt_caseIV1PaperW0 hr hα hx).deriv, caseIV1PaperW0_apply]
  have hdU_ev : deriv (realKummerU α (1 / 2)) =ᶠ[𝓝 (r * x ^ 2)]
      fun z ↦ -α * realKummerU (α + 1) (3 / 2) z :=
    eventually_of_mem (isOpen_Ioi.mem_nhds hrx2) fun z hz ↦ by
      have h := deriv_realKummerU hα (1 / 2) hz
      rwa [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at h
  have hdU2 : deriv (deriv (realKummerU α (1 / 2))) (r * x ^ 2) =
      α * (α + 1) * realKummerU (α + 2) (5 / 2) (r * x ^ 2) := by
    rw [hdU_ev.deriv_eq, ((hasDerivAt_realKummerU (by linarith) (3 / 2) hrx2).const_mul (-α)).deriv,
      show α + 1 + 1 = α + 2 by ring, show (3 / 2 : ℝ) + 1 = 5 / 2 by norm_num]; ring
  have hode := realKummerU_ode hα (1 / 2) hrx2
  have hdU1 := deriv_realKummerU hα (1 / 2) hrx2
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hdU1
  rw [hdU2, hdU1] at hode
  have hcontig := realKummerU_add_one_second hα (1 / 2) hrx2
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num] at hcontig
  dsimp only [caseIV1PaperDeriv2, caseIV1PaperDeriv]
  rw [hcontig]
  have hcore : (((1 / (2 * r) - 2 * r * x) ^ 2 - 2 * r) * realKummerU α (1 / 2) (r * x ^ 2) -
        2 * α * r * (1 + (1 / r - 4 * r * x) * x) * realKummerU (α + 1) (3 / 2) (r * x ^ 2) +
        4 * α * (α + 1) * r ^ 2 * x ^ 2 * realKummerU (α + 2) (5 / 2) (r * x ^ 2)) +
      (2 * r * x - 2 * r * β₀ - α₁) *
        ((1 / (2 * r) - 2 * r * x) * realKummerU α (1 / 2) (r * x ^ 2) -
          2 * α * r * x * realKummerU (α + 1) (3 / 2) (r * x ^ 2)) +
      (-x + β₀ + 2 * r) * realKummerU α (1 / 2) (r * x ^ 2) =
      (1 / r - α₁ - 2 * r * β₀) * (-2 * r * x * (realKummerU α (1 / 2) (r * x ^ 2) +
        α * realKummerU (α + 1) (3 / 2) (r * x ^ 2))) +
        4 * r * (α - (2 * r * α₁ - 1) / (16 * r ^ 3)) * realKummerU α (1 / 2) (r * x ^ 2) := by
    calc _ = (1 / r - α₁ - 2 * r * β₀) * (-2 * r * x * (realKummerU α (1 / 2) (r * x ^ 2) +
          α * realKummerU (α + 1) (3 / 2) (r * x ^ 2))) +
        4 * r * (α - (2 * r * α₁ - 1) / (16 * r ^ 3)) * realKummerU α (1 / 2) (r * x ^ 2) +
        4 * r * (r * x ^ 2 * (α * (α + 1) * realKummerU (α + 2) (5 / 2) (r * x ^ 2)) +
          (1 / 2 - r * x ^ 2) * (-α * realKummerU (α + 1) (3 / 2) (r * x ^ 2)) -
          α * realKummerU α (1 / 2) (r * x ^ 2)) := by
          field_simp [hr.ne']; ring
      _ = _ := by rw [hode, mul_zero, add_zero]
  linear_combination exp (-r * x ^ 2 + x / (2 * r)) * hcore

/-- Nonvanishing ODE residual when `α = (2 * r * α₁ - 1) / (16 * r ^ 3) > 0` and
`1 / r - α₁ - 2 * r * β₀ ≠ 0`, together with concrete parameter witnesses under standard Lean
axioms. -/
theorem caseIV1_c0_erratum :
    (∀ {r β₀ α₁ x : ℝ}, 0 < r → 0 < (2 * r * α₁ - 1) / (16 * r ^ 3) →
      1 / r - α₁ - 2 * r * β₀ ≠ 0 → 0 < x →
      let α := (2 * r * α₁ - 1) / (16 * r ^ 3)
      deriv (deriv (caseIV1PaperW0 r α)) x +
        (2 * r * x - 2 * r * β₀ - α₁) * deriv (caseIV1PaperW0 r α) x +
        (-x + β₀ + 2 * r) * caseIV1PaperW0 r α x ≠ 0) ∧
    (let r : ℝ := 1; let β₀ : ℝ := 0; let α₁ : ℝ := 2; let α : ℝ := (2 * r * α₁ - 1) / (16 * r ^ 3)
      0 < r ∧ 0 < α ∧ 1 / r - α₁ - 2 * r * β₀ ≠ 0 ∧
        ∀ x > 0, deriv (deriv (caseIV1PaperW0 r α)) x +
          (2 * r * x - 2 * r * β₀ - α₁) * deriv (caseIV1PaperW0 r α) x +
          (-x + β₀ + 2 * r) * caseIV1PaperW0 r α x ≠ 0) ∧
    (let r : ℝ := 1; let β₀ : ℝ := 1 / 2; let α₁ : ℝ := 1
      let α : ℝ := (2 * r * α₁ - 1) / (16 * r ^ 3)
      0 < r ∧ α = 1 / 16 ∧ 1 / r - α₁ - 2 * r * β₀ = -1 ∧
        ∀ x > 0, deriv (deriv (caseIV1PaperW0 r α)) x +
          (2 * r * x - 2 * r * β₀ - α₁) * deriv (caseIV1PaperW0 r α) x +
          (-x + β₀ + 2 * r) * caseIV1PaperW0 r α x ≠ 0) := by
  have hmain : ∀ {r β₀ α₁ x : ℝ}, 0 < r → 0 < (2 * r * α₁ - 1) / (16 * r ^ 3) →
      1 / r - α₁ - 2 * r * β₀ ≠ 0 → 0 < x →
      let α := (2 * r * α₁ - 1) / (16 * r ^ 3)
      deriv (deriv (caseIV1PaperW0 r α)) x +
        (2 * r * x - 2 * r * β₀ - α₁) * deriv (caseIV1PaperW0 r α) x +
        (-x + β₀ + 2 * r) * caseIV1PaperW0 r α x ≠ 0 := by
    intro r β₀ α₁ x hr hα hc₀ hx α
    rw [caseIV1PaperW0_ode_residual hr hα hx.ne', show α - (2 * r * α₁ - 1) / (16 * r ^ 3) = 0
      from sub_self _, mul_zero, zero_mul, add_zero]
    exact mul_ne_zero (exp_pos _).ne' (mul_ne_zero hc₀ (mul_ne_zero
      (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) hr.ne') hx.ne')
      (realKummerU_pos hα (mul_pos hr (sq_pos_of_pos hx))).ne'))
  refine ⟨hmain, ⟨by norm_num, by norm_num, by norm_num,
    fun x hx ↦ hmain (by norm_num) (by norm_num) (by norm_num) hx⟩,
    ⟨by norm_num, by norm_num, by norm_num,
      fun x hx ↦ hmain (by norm_num) (by norm_num) (by norm_num) hx⟩⟩

private lemma tendsto_rx2_nhdsGT {r : ℝ} (hr : 0 < r) (s : Set ℝ) (hs : ∀ x ∈ s, x ≠ 0) :
    Tendsto (fun x : ℝ ↦ r * x ^ 2) (𝓝[s] 0) (𝓝[>] 0) := by
  have hc : Continuous (fun x : ℝ ↦ r * x ^ 2) := by fun_prop
  exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    (Eventually.mono self_mem_nhdsWithin fun x hx ↦ mul_pos hr (sq_pos_of_ne_zero (hs x hx)))

private lemma tendsto_caseIV1PaperW0_zero {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    Tendsto (caseIV1PaperW0 r α) (𝓝[>] 0) (𝓝 (Gamma (1 / 2) / Gamma (α + 1 / 2))) ∧
      Tendsto (caseIV1PaperW0 r α) (𝓝[<] 0) (𝓝 (Gamma (1 / 2) / Gamma (α + 1 / 2))) := by
  have hlim (s : Set ℝ) (hs : ∀ x ∈ s, x ≠ 0) :
      Tendsto (caseIV1PaperW0 r α) (𝓝[s] 0) (𝓝 (Gamma (1 / 2) / Gamma (α + 1 / 2))) := by
    have hc_exp : Continuous (fun x : ℝ ↦ exp (-r * x ^ 2 + x / (2 * r))) := by fun_prop
    have hexp : Tendsto (fun x : ℝ ↦ exp (-r * x ^ 2 + x / (2 * r))) (𝓝[s] 0) (𝓝 1) := by
      simpa using (hc_exp.tendsto 0).mono_left nhdsWithin_le_nhds
    have hU : Tendsto (fun x : ℝ ↦ realKummerU α (1 / 2) (r * x ^ 2)) (𝓝[s] 0)
        (𝓝 (Gamma (1 / 2) / Gamma (α + 1 / 2))) := by
      have h0 := (tendsto_realKummerU_nhdsGT_of_lt_one hα (by norm_num : (1 / 2 : ℝ) < 1)).comp
        (tendsto_rx2_nhdsGT hr s hs)
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        show 1 + α - 1 / 2 = α + 1 / 2 by ring] at h0
      exact h0
    have hprod := hexp.mul hU
    rw [one_mul] at hprod
    exact hprod
  exact ⟨hlim (Ioi 0) fun _ hx ↦ hx.ne', hlim (Iio 0) fun _ hx ↦ hx.ne⟩

/-- Distinct one-sided derivative limits of `caseIV1PaperW0 r α` at `0⁺` and `0⁻` for `0 < r` and
`0 < α` under standard Lean axioms. -/
theorem tendsto_deriv_caseIV1PaperW0_zero {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    Tendsto (deriv (caseIV1PaperW0 r α)) (𝓝[>] 0)
        (𝓝 (Gamma (1 / 2) / (2 * r * Gamma (α + 1 / 2)) - 2 * sqrt (π * r) / Gamma α)) ∧
      Tendsto (deriv (caseIV1PaperW0 r α)) (𝓝[<] 0)
        (𝓝 (Gamma (1 / 2) / (2 * r * Gamma (α + 1 / 2)) + 2 * sqrt (π * r) / Gamma α)) := by
  have hexp (s : Set ℝ) : Tendsto (fun x : ℝ ↦ exp (-r * x ^ 2 + x / (2 * r))) (𝓝[s] 0) (𝓝 1) := by
    have hc : Continuous (fun x : ℝ ↦ exp (-r * x ^ 2 + x / (2 * r))) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlin (s : Set ℝ) : Tendsto (fun x : ℝ ↦ 1 / (2 * r) - 2 * r * x) (𝓝[s] 0)
      (𝓝 (1 / (2 * r))) := by
    have hc : Continuous (fun x : ℝ ↦ 1 / (2 * r) - 2 * r * x) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hU1 (s : Set ℝ) (hs : ∀ x ∈ s, x ≠ 0) :
      Tendsto (fun x : ℝ ↦ realKummerU α (1 / 2) (r * x ^ 2)) (𝓝[s] 0)
        (𝓝 (Gamma (1 / 2) / Gamma (α + 1 / 2))) := by
    have h0 := (tendsto_realKummerU_nhdsGT_of_lt_one hα (by norm_num : (1 / 2 : ℝ) < 1)).comp
      (tendsto_rx2_nhdsGT hr s hs)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      show 1 + α - 1 / 2 = α + 1 / 2 by ring] at h0
    exact h0
  have hU2_gt : Tendsto (fun x : ℝ ↦ 2 * α * r * x * realKummerU (α + 1) (3 / 2) (r * x ^ 2))
      (𝓝[>] 0) (𝓝 (2 * sqrt (π * r) / Gamma α)) := by
    have h0 := ((tendsto_rpow_mul_realKummerU_nhdsGT (a := α + 1) (c := 3 / 2) (by linarith)
      (by norm_num)).comp (tendsto_rx2_nhdsGT hr (Ioi 0) fun _ hx ↦ hx.ne')).const_mul
      (2 * α * sqrt r)
    have hlim : 2 * α * sqrt r * (Gamma (3 / 2 - 1) / Gamma (α + 1)) =
        2 * sqrt (π * r) / Gamma α := by
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, Gamma_one_half_eq, Gamma_add_one hα.ne',
        sqrt_mul pi_pos.le]
      field_simp [hα.ne', (Gamma_pos_of_pos hα).ne']
    rw [← hlim]
    refine h0.congr' (Eventually.mono self_mem_nhdsWithin fun x (hx : 0 < x) ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, mul_rpow hr.le (sq_nonneg x),
      ← sqrt_eq_rpow, ← sqrt_eq_rpow, sqrt_sq hx.le,
      show 2 * α * sqrt r * ((sqrt r * x) * realKummerU (α + 1) (3 / 2) (r * x ^ 2)) =
        2 * α * (sqrt r * sqrt r) * x * realKummerU (α + 1) (3 / 2) (r * x ^ 2) by ring,
      mul_self_sqrt hr.le]
  have hU2_lt : Tendsto (fun x : ℝ ↦ 2 * α * r * x * realKummerU (α + 1) (3 / 2) (r * x ^ 2))
      (𝓝[<] 0) (𝓝 (-(2 * sqrt (π * r) / Gamma α))) := by
    refine tendsto_nhdsLT_of_symm hU2_gt.neg fun x hx ↦ ?_
    rw [neg_sq]; ring
  have hmain_gt : Tendsto (caseIV1PaperDeriv r α) (𝓝[>] 0)
      (𝓝 (Gamma (1 / 2) / (2 * r * Gamma (α + 1 / 2)) - 2 * sqrt (π * r) / Gamma α)) :=
    ((hexp (Ioi 0)).mul (((hlin (Ioi 0)).mul (hU1 (Ioi 0) fun _ hx ↦ hx.ne')).sub
      hU2_gt)).trans_eq (by congr 1; ring)
  have hmain_lt : Tendsto (caseIV1PaperDeriv r α) (𝓝[<] 0)
      (𝓝 (Gamma (1 / 2) / (2 * r * Gamma (α + 1 / 2)) + 2 * sqrt (π * r) / Gamma α)) :=
    ((hexp (Iio 0)).mul (((hlin (Iio 0)).mul (hU1 (Iio 0) fun _ hx ↦ hx.ne)).sub
      hU2_lt)).trans_eq (by congr 1; ring)
  exact ⟨hmain_gt.congr' (Eventually.mono self_mem_nhdsWithin fun x (hx : 0 < x) ↦
      (hasDerivAt_caseIV1PaperW0 hr hα hx.ne').deriv.symm),
    hmain_lt.congr' (Eventually.mono self_mem_nhdsWithin fun x (hx : x < 0) ↦
      (hasDerivAt_caseIV1PaperW0 hr hα hx.ne).deriv.symm)⟩

private lemma caseIV1PaperW0_moment_props {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * caseIV1PaperW0 r α x) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * caseIV1PaperW0 r α x) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ x ^ n * caseIV1PaperW0 r α x) atBot (𝓝 0) := by
  let C : ℝ := Gamma (1 / 2) / Gamma (α + 1 / 2)
  have hC : 0 < C := div_pos (Gamma_pos_of_pos (by norm_num)) (Gamma_pos_of_pos (by linarith))
  have hbd : ∀ x ≠ 0, ‖x ^ n * caseIV1PaperW0 r α x‖ ≤
      C * (|x| ^ n * exp (-r * x ^ 2 + 1 / (2 * r) * x)) := fun x hx ↦ by
    have hrx2 : 0 < r * x ^ 2 := mul_pos hr (sq_pos_of_ne_zero hx)
    have hUpos : 0 < realKummerU α (1 / 2) (r * x ^ 2) := realKummerU_pos hα hrx2
    have hUle : realKummerU α (1 / 2) (r * x ^ 2) ≤ C := by
      have h0 := realKummerU_le_of_lt_one hα (by norm_num : (1 / 2 : ℝ) < 1) hrx2
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        show 1 + α - 1 / 2 = α + 1 / 2 by ring] at h0
      exact h0
    rw [norm_mul, norm_pow, Real.norm_eq_abs, caseIV1PaperW0_apply,
      norm_of_nonneg (mul_nonneg (exp_pos _).le hUpos.le), show x / (2 * r) = 1 / (2 * r) * x
      by ring, show C * (|x| ^ n * exp (-r * x ^ 2 + 1 / (2 * r) * x)) =
        |x| ^ n * (exp (-r * x ^ 2 + 1 / (2 * r) * x) * C) by ring]
    gcongr
  have hq := pow_mul_exp_neg_quad_props hr (1 / (2 * r)) n
  have hdom : Integrable (fun x : ℝ ↦ C * (|x| ^ n * exp (-r * x ^ 2 + 1 / (2 * r) * x))) := by
    have h1 : Integrable (fun x : ℝ ↦ |x ^ n * exp (-r * x ^ 2 + 1 / (2 * r) * x)|) := hq.1.abs
    exact (h1.const_mul C).congr (Eventually.of_forall fun x ↦ by
      simp only [abs_mul, abs_pow, abs_of_pos (exp_pos _)])
  have hmeas : Measurable (fun x : ℝ ↦ x ^ n * caseIV1PaperW0 r α x) := by
    refine (measurable_id.pow_const n).mul ((Measurable.exp (by fun_prop)).mul ?_)
    have hcont : ContinuousOn (fun x : ℝ ↦ realKummerU α (1 / 2) (r * x ^ 2)) {x | x ≠ 0} :=
      (continuousOn_realKummerU_Ioi hα (1 / 2)).comp
        (continuous_const.mul (continuous_pow 2)).continuousOn
        fun _ (hx : _ ≠ 0) ↦ mul_pos hr (sq_pos_of_ne_zero hx)
    exact measurable_of_measurable_on_compl_singleton 0
      (continuousOn_iff_continuous_domRestrict.mp hcont).measurable
  have hint : Integrable (fun x : ℝ ↦ x ^ n * caseIV1PaperW0 r α x) :=
    hdom.mono' hmeas.aestronglyMeasurable
      (Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))) hbd)
  have htop : Tendsto (fun x : ℝ ↦ x ^ n * caseIV1PaperW0 r α x) atTop (𝓝 0) :=
    squeeze_zero_norm'
      (a := fun x : ℝ ↦ C * (x ^ n * exp (-r * x ^ 2 + 1 / (2 * r) * x)))
      (Eventually.mono (eventually_gt_atTop 0) fun x hx ↦
        (hbd x hx.ne').trans_eq (by rw [abs_of_pos hx]))
      (by simpa only [mul_zero] using hq.2.1.const_mul C)
  have hbot : Tendsto (fun x : ℝ ↦ x ^ n * caseIV1PaperW0 r α x) atBot (𝓝 0) :=
    squeeze_zero_norm'
      (a := fun x : ℝ ↦ C * ((-1 : ℝ) ^ n * (x ^ n * exp (-r * x ^ 2 + 1 / (2 * r) * x))))
      (Eventually.mono (eventually_lt_atBot 0) fun x hx ↦
        (hbd x hx.ne).trans_eq (by rw [abs_of_neg hx, neg_eq_neg_one_mul x, mul_pow]; ring))
      (by simpa only [mul_zero] using (hq.2.2.const_mul ((-1 : ℝ) ^ n)).const_mul C)
  exact ⟨hint, htop, hbot⟩

/-- Polynomial-moment integrability of `k * caseIV1PaperW0 r α x` on `ℝ` for `0 < r` and
`0 < α`. -/
theorem integrable_pow_mul_const_mul_caseIV1PaperW0 {r α : ℝ} (hr : 0 < r) (hα : 0 < α) (k : ℝ)
    (n : ℕ) : Integrable (fun x : ℝ ↦ x ^ n * (k * caseIV1PaperW0 r α x)) :=
  ((caseIV1PaperW0_moment_props hr hα n).1.const_mul k).congr
    (Eventually.of_forall fun _ ↦ by ring)

private lemma tendsto_caseIV1PaperDeriv_infty {r α : ℝ} (hr : 0 < r) (hα : 0 < α) :
    Tendsto (caseIV1PaperDeriv r α) atTop (𝓝 0) ∧
      Tendsto (caseIV1PaperDeriv r α) atBot (𝓝 0) := by
  let M : ℝ := 2 * α * r * realKummerU (α + 1) (3 / 2) r
  have h2_bd : ∀ x : ℝ, 1 ≤ |x| →
      ‖exp (-r * x ^ 2 + x / (2 * r)) *
          (2 * α * r * x * realKummerU (α + 1) (3 / 2) (r * x ^ 2))‖ ≤
        M * (|x| * exp (-r * x ^ 2 + 1 / (2 * r) * x)) := fun x hx ↦ by
    have hx2 : 1 ≤ x ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ zero_le_one hx 2
    have hrx2 : r ≤ r * x ^ 2 := le_mul_of_one_le_right hr.le hx2
    have hUle : realKummerU (α + 1) (3 / 2) (r * x ^ 2) ≤ realKummerU (α + 1) (3 / 2) r :=
      realKummerU_antiOn_Ioi (by linarith) (3 / 2) hr (lt_of_lt_of_le hr hrx2) hrx2
    have hUpos : 0 < realKummerU (α + 1) (3 / 2) (r * x ^ 2) :=
      realKummerU_pos (by linarith) (lt_of_lt_of_le hr hrx2)
    simp only [norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _),
      abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos hα, abs_of_pos hr, abs_of_pos hUpos]
    rw [show x / (2 * r) = 1 / (2 * r) * x by ring,
      show exp (-r * x ^ 2 + 1 / (2 * r) * x) *
          (2 * α * r * |x| * realKummerU (α + 1) (3 / 2) (r * x ^ 2)) =
        2 * α * r * realKummerU (α + 1) (3 / 2) (r * x ^ 2) *
          (|x| * exp (-r * x ^ 2 + 1 / (2 * r) * x)) by ring]
    exact mul_le_mul_of_nonneg_right (by dsimp [M]; gcongr) (by positivity)
  have hq1 := pow_mul_exp_neg_quad_props hr (1 / (2 * r)) 1
  have ht2_top : Tendsto (fun x : ℝ ↦ exp (-r * x ^ 2 + x / (2 * r)) *
      (2 * α * r * x * realKummerU (α + 1) (3 / 2) (r * x ^ 2))) atTop (𝓝 0) :=
    squeeze_zero_norm'
      (a := fun x : ℝ ↦ M * (x ^ 1 * exp (-r * x ^ 2 + 1 / (2 * r) * x)))
      (Eventually.mono (eventually_ge_atTop 1) fun x hx ↦
        (h2_bd x (by rw [abs_of_nonneg (by linarith)]; exact hx)).trans_eq
          (by rw [abs_of_nonneg (by linarith)]; ring))
      (by simpa only [mul_zero] using hq1.2.1.const_mul M)
  have ht2_bot : Tendsto (fun x : ℝ ↦ exp (-r * x ^ 2 + x / (2 * r)) *
      (2 * α * r * x * realKummerU (α + 1) (3 / 2) (r * x ^ 2))) atBot (𝓝 0) :=
    squeeze_zero_norm'
      (a := fun x : ℝ ↦ (-M) * (x ^ 1 * exp (-r * x ^ 2 + 1 / (2 * r) * x)))
      (Eventually.mono (eventually_le_atBot (-1)) fun x hx ↦
        (h2_bd x (by rw [abs_of_neg (by linarith)]; linarith)).trans_eq
          (by rw [abs_of_neg (by linarith)]; ring))
      (by simpa only [mul_zero] using hq1.2.2.const_mul (-M))
  have hm0 := caseIV1PaperW0_moment_props hr hα 0
  have hm1 := caseIV1PaperW0_moment_props hr hα 1
  have ht1 (l : Filter ℝ) (h0 : Tendsto (fun x : ℝ ↦ x ^ 0 * caseIV1PaperW0 r α x) l (𝓝 0))
      (h1 : Tendsto (fun x : ℝ ↦ x ^ 1 * caseIV1PaperW0 r α x) l (𝓝 0))
      (ht2 : Tendsto (fun x : ℝ ↦ exp (-r * x ^ 2 + x / (2 * r)) *
        (2 * α * r * x * realKummerU (α + 1) (3 / 2) (r * x ^ 2))) l (𝓝 0)) :
      Tendsto (caseIV1PaperDeriv r α) l (𝓝 0) := by
    have ha := ((h0.const_mul (1 / (2 * r))).sub (h1.const_mul (2 * r))).sub ht2
    simpa only [sub_zero, mul_zero] using ha.congr fun x ↦ by
      dsimp only [caseIV1PaperDeriv]; rw [caseIV1PaperW0_apply, pow_zero, pow_one]; ring
  exact ⟨ht1 atTop hm0.2.1 hm1.2.1 ht2_top, ht1 atBot hm0.2.2 hm1.2.2 ht2_bot⟩

private lemma caseIV1PaperW1_eq_deriv {r α β₀ α₁ k x : ℝ} (hr : 0 < r) (hα : 0 < α)
    (hη : 2 * r * α₁ - 1 ≠ 0) (hx : x ≠ 0) :
    (-k / (2 * r * α₁ - 1)) * exp (-r * x ^ 2 + x / (2 * r)) *
        (2 * α * r * x * realKummerU (α + 1) (3 / 2) (r * x ^ 2) +
          (2 * r * β₀ - 1 / (2 * r)) * realKummerU α (1 / 2) (r * x ^ 2)) =
      (2 * r * α₁ - 1)⁻¹ *
        (k * deriv (caseIV1PaperW0 r α) x + 2 * r * (x - β₀) * (k * caseIV1PaperW0 r α x)) := by
  rw [(hasDerivAt_caseIV1PaperW0 hr hα hx).deriv, caseIV1PaperDeriv, caseIV1PaperW0_apply]
  field_simp [hη]; ring

/-- Corner-jump and distributional System `(S₁)` failure for `k * caseIV1PaperW0 r α` whenever
`0 < r`, `0 < α = (2 * r * α₁ - 1) / (16 * r ^ 3)`, `α₁ = 1 / r - 2 * r * β₀`, and `k ≠ 0` under
standard Lean axioms. -/
theorem caseIV1PaperW0_jump_and_system1_erratum {r β₀ α₁ k : ℝ} (hr : 0 < r)
    (hc₀ : α₁ = 1 / r - 2 * r * β₀) (hα : 0 < (2 * r * α₁ - 1) / (16 * r ^ 3)) (hk : k ≠ 0) :
    let α := (2 * r * α₁ - 1) / (16 * r ^ 3)
    let w₀ : ℝ → ℝ := fun x ↦ k * caseIV1PaperW0 r α x
    let w₁ : ℝ → ℝ := fun x ↦ (-k / (2 * r * α₁ - 1)) * exp (-r * x ^ 2 + x / (2 * r)) *
      (2 * α * r * x * realKummerU (α + 1) (3 / 2) (r * x ^ 2) +
        (2 * r * β₀ - 1 / (2 * r)) * realKummerU α (1 / 2) (r * x ^ 2))
    let u₀ := weightFunctional univ w₀
      fun n ↦ (integrable_pow_mul_const_mul_caseIV1PaperW0 hr hα k n).integrableOn
    (∃ L_gt L_lt : ℝ, Tendsto (deriv w₀) (𝓝[>] 0) (𝓝 L_gt) ∧
      Tendsto (deriv w₀) (𝓝[<] 0) (𝓝 L_lt) ∧ L_gt - L_lt = -4 * k * sqrt (π * r) / Gamma α ∧
      L_gt ≠ L_lt) ∧
    ¬ ContinuousAt w₁ 0 ∧
    (distributionalDeriv (distributionalDeriv (leftMulFunctional (phiPoly r r β₀ α₁ 1) u₀)) +
      distributionalDeriv (leftMulFunctional (varthetaPoly r β₀ α₁) u₀) +
      leftMulFunctional (chiPoly β₀) u₀) 1 = -4 * k * sqrt (π * r) / Gamma α ∧
    (distributionalDeriv (distributionalDeriv (leftMulFunctional (phiPoly r r β₀ α₁ 1) u₀)) +
      distributionalDeriv (leftMulFunctional (varthetaPoly r β₀ α₁) u₀) +
      leftMulFunctional (chiPoly β₀) u₀) ≠ 0 := by
  intro α w₀ w₁ u₀
  have hη : 0 < 2 * r * α₁ - 1 := by
    have h16 : 0 < 16 * r ^ 3 := by positivity
    exact (div_pos_iff_of_pos_right h16).mp hα
  have hjump_ne : -4 * k * sqrt (π * r) / Gamma α ≠ 0 :=
    div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk)
      (sqrt_pos.mpr (mul_pos pi_pos hr)).ne') (Gamma_pos_of_pos hα).ne'
  have hd_lim := tendsto_deriv_caseIV1PaperW0_zero hr hα
  let L₀ : ℝ := Gamma (1 / 2) / (2 * r * Gamma (α + 1 / 2))
  let D₀ : ℝ := 2 * sqrt (π * r) / Gamma α
  have hd_w0_ev (x : ℝ) (hx : x ≠ 0) : deriv w₀ x = k * deriv (caseIV1PaperW0 r α) x :=
    (((hasDerivAt_caseIV1PaperW0 hr hα hx).const_mul k).deriv).trans
      (congrArg (k * ·) (hasDerivAt_caseIV1PaperW0 hr hα hx).deriv.symm)
  have hL_gt : Tendsto (deriv w₀) (𝓝[>] 0) (𝓝 (k * (L₀ - D₀))) :=
    (hd_lim.1.const_mul k).congr' (Eventually.mono self_mem_nhdsWithin fun x (hx : 0 < x) ↦
      (hd_w0_ev x hx.ne').symm)
  have hL_lt : Tendsto (deriv w₀) (𝓝[<] 0) (𝓝 (k * (L₀ + D₀))) :=
    (hd_lim.2.const_mul k).congr' (Eventually.mono self_mem_nhdsWithin fun x (hx : x < 0) ↦
      (hd_w0_ev x hx.ne).symm)
  have hdiff_L : k * (L₀ - D₀) - k * (L₀ + D₀) = -4 * k * sqrt (π * r) / Gamma α := by
    dsimp [L₀, D₀]; ring
  have hw₁_eq : ∀ x ≠ 0, w₁ x = (2 * r * α₁ - 1)⁻¹ *
      (deriv w₀ x + 2 * r * (x - β₀) * w₀ x) := fun x hx ↦ by
    dsimp only [w₁, w₀]
    rw [hd_w0_ev x hx]
    exact caseIV1PaperW1_eq_deriv hr hα hη.ne' hx
  have hw₀_lim := tendsto_caseIV1PaperW0_zero hr hα
  have hw₁_not_cont : ¬ ContinuousAt w₁ 0 := fun hcont ↦ by
    have hgt : Tendsto w₁ (𝓝[>] 0)
        (𝓝 ((2 * r * α₁ - 1)⁻¹ * (k * (L₀ - D₀) + 2 * r * (0 - β₀) *
          (k * (Gamma (1 / 2) / Gamma (α + 1 / 2)))))) :=
      ((hL_gt.add ((((continuous_id.sub continuous_const).const_mul (2 * r)).tendsto 0 |>.mono_left
        nhdsWithin_le_nhds).mul (hw₀_lim.1.const_mul k))).const_mul (2 * r * α₁ - 1)⁻¹).congr'
        (Eventually.mono self_mem_nhdsWithin fun x (hx : 0 < x) ↦ (hw₁_eq x hx.ne').symm)
    have hlt : Tendsto w₁ (𝓝[<] 0)
        (𝓝 ((2 * r * α₁ - 1)⁻¹ * (k * (L₀ + D₀) + 2 * r * (0 - β₀) *
          (k * (Gamma (1 / 2) / Gamma (α + 1 / 2)))))) :=
      ((hL_lt.add ((((continuous_id.sub continuous_const).const_mul (2 * r)).tendsto 0 |>.mono_left
        nhdsWithin_le_nhds).mul (hw₀_lim.2.const_mul k))).const_mul (2 * r * α₁ - 1)⁻¹).congr'
        (Eventually.mono self_mem_nhdsWithin fun x (hx : x < 0) ↦ (hw₁_eq x hx.ne).symm)
    have heq := tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hgt |>.symm.trans
      (tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlt)
    have h1 : k * (L₀ - D₀) - k * (L₀ + D₀) = 0 := by
      field_simp [hη.ne'] at heq
      have hdiff0 : L₀ - D₀ = L₀ + D₀ := by linarith
      rw [hdiff0, sub_self]
    exact hjump_ne (hdiff_L ▸ h1)
  have hsys_eval : (distributionalDeriv (distributionalDeriv
        (leftMulFunctional (phiPoly r r β₀ α₁ 1) u₀)) +
      distributionalDeriv (leftMulFunctional (varthetaPoly r β₀ α₁) u₀) +
      leftMulFunctional (chiPoly β₀) u₀) 1 = -4 * k * sqrt (π * r) / Gamma α := by
    rw [system1_diff_eq_eval]
    simp only [u₀, weightFunctional_apply, setIntegral_univ, FPoly_def, derivative_one,
      derivative_zero, mul_zero, sub_zero, zero_add, mul_one, chiPoly_def, eval_add, eval_neg,
      eval_X, eval_C]
    let g : ℝ → ℝ := fun x ↦ -(deriv w₀ x + (2 * r * x - 2 * r * β₀ - α₁) * w₀ x)
    have hg_deriv : ∀ x ≠ 0, HasDerivAt g ((-x + β₀) * w₀ x) x := fun x hx ↦ by
      have h1 : HasDerivAt (deriv w₀) (k * caseIV1PaperDeriv2 r α x) x :=
        ((hasDerivAt_caseIV1PaperDeriv hr hα hx).const_mul k).congr_of_eventuallyEq
          (eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy ↦ by
            rw [hd_w0_ev y hy, (hasDerivAt_caseIV1PaperW0 hr hα hy).deriv])
      have h2 : HasDerivAt (fun t ↦ (2 * r * t - 2 * r * β₀ - α₁) * w₀ t)
          ((2 * r) * w₀ x + (2 * r * x - 2 * r * β₀ - α₁) * deriv w₀ x) x := by
        have hl : HasDerivAt (fun t : ℝ ↦ 2 * r * t - 2 * r * β₀ - α₁) (2 * r) x := by
          simpa using (((hasDerivAt_id x).const_mul (2 * r)).sub_const (2 * r * β₀)).sub_const α₁
        have hrw : HasDerivAt w₀ (deriv w₀ x) x := by
          rw [hd_w0_ev x hx, (hasDerivAt_caseIV1PaperW0 hr hα hx).deriv]
          exact (hasDerivAt_caseIV1PaperW0 hr hα hx).const_mul k
        exact hl.mul hrw
      refine (h1.add h2).neg.congr_deriv ?_
      have hres := caseIV1PaperW0_ode_residual (β₀ := β₀) (α₁ := α₁) hr hα hx
      have hd2_eq : deriv (deriv (caseIV1PaperW0 r α)) x = caseIV1PaperDeriv2 r α x := by
        have h_ev : deriv (caseIV1PaperW0 r α) =ᶠ[𝓝 x] caseIV1PaperDeriv r α :=
          eventually_of_mem (isOpen_ne.mem_nhds hx) fun _ hy ↦
            (hasDerivAt_caseIV1PaperW0 hr hα hy).deriv
        rw [h_ev.deriv_eq, (hasDerivAt_caseIV1PaperDeriv hr hα hx).deriv]
      rw [hd2_eq, show 1 / r - α₁ - 2 * r * β₀ = 0 by linarith [hc₀],
        show α - (2 * r * α₁ - 1) / (16 * r ^ 3) = 0 from sub_self _, zero_mul, mul_zero,
        zero_mul, add_zero, mul_zero] at hres
      dsimp only [w₀]
      rw [hd_w0_ev x hx]
      linear_combination -k * hres
    have hlin_c : Continuous (fun x : ℝ ↦ 2 * r * x - 2 * r * β₀ - α₁) := by fun_prop
    have hg_lt : Tendsto g (𝓝[<] 0)
        (𝓝 (-(k * (L₀ + D₀) + (2 * r * 0 - 2 * r * β₀ - α₁) *
          (k * (Gamma (1 / 2) / Gamma (α + 1 / 2)))))) :=
      (hL_lt.add (((hlin_c.tendsto 0).mono_left nhdsWithin_le_nhds).mul
        (hw₀_lim.2.const_mul k))).neg
    have hg_gt : Tendsto g (𝓝[>] 0)
        (𝓝 (-(k * (L₀ - D₀) + (2 * r * 0 - 2 * r * β₀ - α₁) *
          (k * (Gamma (1 / 2) / Gamma (α + 1 / 2)))))) :=
      (hL_gt.add (((hlin_c.tendsto 0).mono_left nhdsWithin_le_nhds).mul
        (hw₀_lim.1.const_mul k))).neg
    have h_inf := tendsto_caseIV1PaperDeriv_infty hr hα
    have hm0 := caseIV1PaperW0_moment_props hr hα 0
    have hm1 := caseIV1PaperW0_moment_props hr hα 1
    have hg_bot : Tendsto g atBot (𝓝 0) := by
      have h1 : Tendsto (deriv w₀) atBot (𝓝 0) :=
        tendsto_const_mul_zero_congr k h_inf.2
          (Eventually.mono (eventually_lt_atBot 0) fun x hx ↦ by
            rw [hd_w0_ev x hx.ne, (hasDerivAt_caseIV1PaperW0 hr hα hx.ne).deriv])
      have h2 : Tendsto (fun x ↦ (2 * r * x - 2 * r * β₀ - α₁) * w₀ x) atBot (𝓝 0) := by
        have h' := ((hm1.2.2.const_mul (2 * r * k)).sub
          (hm0.2.2.const_mul (2 * r * β₀ * k))).sub (hm0.2.2.const_mul (α₁ * k))
        simp only [mul_zero, sub_zero] at h'
        exact h'.congr fun x ↦ by dsimp only [w₀]; rw [pow_zero, pow_one]; ring
      have hneg := (h1.add h2).neg
      rw [add_zero, neg_zero] at hneg
      exact hneg
    have hg_top : Tendsto g atTop (𝓝 0) := by
      have h1 : Tendsto (deriv w₀) atTop (𝓝 0) :=
        tendsto_const_mul_zero_congr k h_inf.1
          (Eventually.mono (eventually_gt_atTop 0) fun x hx ↦ by
            rw [hd_w0_ev x hx.ne', (hasDerivAt_caseIV1PaperW0 hr hα hx.ne').deriv])
      have h2 : Tendsto (fun x ↦ (2 * r * x - 2 * r * β₀ - α₁) * w₀ x) atTop (𝓝 0) := by
        have h' := ((hm1.2.1.const_mul (2 * r * k)).sub
          (hm0.2.1.const_mul (2 * r * β₀ * k))).sub (hm0.2.1.const_mul (α₁ * k))
        simp only [mul_zero, sub_zero] at h'
        exact h'.congr fun x ↦ by dsimp only [w₀]; rw [pow_zero, pow_one]; ring
      have hneg := (h1.add h2).neg
      rw [add_zero, neg_zero] at hneg
      exact hneg
    have hint_chi : Integrable (fun x : ℝ ↦ (-x + β₀) * w₀ x) := by
      have h := integrable_eval_mul
        (integrable_pow_mul_const_mul_caseIV1PaperW0 hr hα k) (chiPoly β₀)
      exact h.congr (Eventually.of_forall fun x ↦ by
        simp only [chiPoly_def, eval_add, eval_neg, eval_X, eval_C]; rfl)
    have hI := integral_univ_split_zero_of_hasDerivAt
      (fun x (hx : x < 0) ↦ hg_deriv x hx.ne) (fun x (hx : 0 < x) ↦ hg_deriv x hx.ne')
      hint_chi hg_lt hg_gt hg_bot hg_top
    rw [hI]; linarith [hdiff_L]
  refine ⟨⟨k * (L₀ - D₀), k * (L₀ + D₀), hL_gt, hL_lt, hdiff_L, fun heq ↦ hjump_ne
    (by linarith [hdiff_L, heq])⟩, hw₁_not_cont, hsys_eval, fun hzero ↦ ?_⟩
  have h1 := DFunLike.congr_fun hzero 1
  rw [LinearMap.zero_apply, hsys_eval] at h1
  exact hjump_ne h1

/-- ODE failure in Subcase V.1 (`(4.71)` with `α = 1 / (16 * s ^ 3)`): unless both
`1 / s - α₁ - 2 * s * β₀ = 0` and `s * α₁ = 1` (i.e. `β₀ = 0` and `α₁ = 1 / s`), `caseIV1PaperW0`
cannot satisfy `(4.71)` at both `x = 1` and `x = -1`, witnessed for both failure directions under
standard Lean axioms. -/
theorem caseV1_ode_erratum :
    (∀ {s β₀ α₁ : ℝ}, 0 < s → (1 / s - α₁ - 2 * s * β₀ ≠ 0 ∨ s * α₁ ≠ 1) →
      let α : ℝ := 1 / (16 * s ^ 3)
      ∃ x ∈ ({-1, 1} : Set ℝ), x ≠ 0 ∧
        deriv (deriv (caseIV1PaperW0 s α)) x +
          (2 * s * x - 2 * s * β₀ - α₁) * deriv (caseIV1PaperW0 s α) x +
          (-x + β₀ + 2 * s) * caseIV1PaperW0 s α x ≠ 0) ∧
    (let s : ℝ := 1; let β₀ : ℝ := 1; let α₁ : ℝ := -1; let α : ℝ := 1 / (16 * s ^ 3)
      0 < s ∧ 1 / s - α₁ - 2 * s * β₀ = 0 ∧ s * α₁ ≠ 1 ∧
        ∃ x ∈ ({-1, 1} : Set ℝ), x ≠ 0 ∧
          deriv (deriv (caseIV1PaperW0 s α)) x +
            (2 * s * x - 2 * s * β₀ - α₁) * deriv (caseIV1PaperW0 s α) x +
            (-x + β₀ + 2 * s) * caseIV1PaperW0 s α x ≠ 0) ∧
    (let s : ℝ := 1; let β₀ : ℝ := 1; let α₁ : ℝ := 1; let α : ℝ := 1 / (16 * s ^ 3)
      0 < s ∧ s * α₁ = 1 ∧ 1 / s - α₁ - 2 * s * β₀ ≠ 0 ∧
        ∃ x ∈ ({-1, 1} : Set ℝ), x ≠ 0 ∧
          deriv (deriv (caseIV1PaperW0 s α)) x +
            (2 * s * x - 2 * s * β₀ - α₁) * deriv (caseIV1PaperW0 s α) x +
            (-x + β₀ + 2 * s) * caseIV1PaperW0 s α x ≠ 0) := by
  have hmain : ∀ {s β₀ α₁ : ℝ}, 0 < s → (1 / s - α₁ - 2 * s * β₀ ≠ 0 ∨ s * α₁ ≠ 1) →
      let α : ℝ := 1 / (16 * s ^ 3)
      ∃ x ∈ ({-1, 1} : Set ℝ), x ≠ 0 ∧
        deriv (deriv (caseIV1PaperW0 s α)) x +
          (2 * s * x - 2 * s * β₀ - α₁) * deriv (caseIV1PaperW0 s α) x +
          (-x + β₀ + 2 * s) * caseIV1PaperW0 s α x ≠ 0 := by
    intro s β₀ α₁ hs hbad α
    by_contra hall; push Not at hall
    have hα : 0 < α := by dsimp [α]; positivity
    have hp := hall 1 (Or.inr rfl) one_ne_zero
    have hm := hall (-1) (Or.inl rfl) (by norm_num)
    rw [caseIV1PaperW0_ode_residual hs hα one_ne_zero] at hp
    rw [caseIV1PaperW0_ode_residual hs hα (by norm_num : (-1 : ℝ) ≠ 0)] at hm
    simp only [one_pow, neg_one_sq, mul_one] at hp hm
    have hpos1 : realKummerU α (3 / 2) s > 0 := realKummerU_pos hα hs
    have hpos2 : realKummerU α (1 / 2) s > 0 := realKummerU_pos hα hs
    have he1 := eq_zero_of_ne_zero_of_mul_left_eq_zero (exp_pos _).ne' hp
    have he2 := eq_zero_of_ne_zero_of_mul_left_eq_zero (exp_pos _).ne' hm
    have hsub : (1 / s - α₁ - 2 * s * β₀) * (-4 * s * realKummerU α (3 / 2) s) = 0 := by
      linear_combination he1 - he2
    rcases mul_eq_zero.mp hsub with hc0 | hnz
    · have hadd : 8 * s * (α - (2 * s * α₁ - 1) / (16 * s ^ 3)) * realKummerU α (1 / 2) s = 0 := by
        linear_combination he1 + he2
      have hα_eq : α - (2 * s * α₁ - 1) / (16 * s ^ 3) = 0 := by
        rcases mul_eq_zero.mp hadd with h1 | h2
        · exact (mul_eq_zero.mp h1).resolve_left (by positivity)
        · exact absurd h2 hpos2.ne'
      have hsα : s * α₁ = 1 := by
        dsimp [α] at hα_eq
        field_simp [hs.ne'] at hα_eq
        linarith
      rcases hbad with hc0_ne | hsα_ne
      · exact hc0_ne hc0
      · exact hsα_ne hsα
    · exact absurd hnz (mul_ne_zero (mul_ne_zero (by norm_num) hs.ne') hpos1.ne')
  refine ⟨hmain,
    ⟨by norm_num, by norm_num, by norm_num, hmain (by norm_num) (Or.inr (by norm_num))⟩,
    ⟨by norm_num, by norm_num, by norm_num, hmain (by norm_num) (Or.inl (by norm_num))⟩⟩

/-- Distributional System `(S₂)` failure for `k * caseIV1PaperW0 s (1 / (16 * s ^ 3))` under the
unique ODE-compatible parameter choice `β₀ = 0`, `α₁ = 1 / s`, `etaParam (-s) α₁ γ = -1` (e.g.
`γ = -1`) whenever `0 < s` and `k ≠ 0`, under standard Lean axioms. -/
theorem caseV1PaperW0_system2_erratum {s β₀ α₁ γ k : ℝ} (hs : 0 < s)
    (hβ₀ : β₀ = 0) (hα₁ : α₁ = 1 / s) (hη : etaParam (-s) α₁ γ = -1) (hk : k ≠ 0) :
    let α : ℝ := 1 / (16 * s ^ 3)
    have hα : 0 < α := by positivity
    let w₀ : ℝ → ℝ := fun x ↦ k * caseIV1PaperW0 s α x
    let u₀ := weightFunctional univ w₀
      fun n ↦ (integrable_pow_mul_const_mul_caseIV1PaperW0 hs hα k n).integrableOn
    0 < α ∧
      (∀ x ≠ 0, deriv (deriv w₀) x + (2 * s * x - 2 * s * β₀ - α₁) * deriv w₀ x +
        (-x + β₀ + 2 * s) * w₀ x = 0) ∧
      ¬ ContinuousAt (-deriv w₀) 0 ∧
      (etaParam (-s) α₁ γ • distributionalDeriv (distributionalDeriv u₀) -
          distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) u₀) -
          leftMulFunctional (chiPoly β₀) u₀) 1 = 4 * k * sqrt (π * s) / Gamma α ∧
      (etaParam (-s) α₁ γ • distributionalDeriv (distributionalDeriv u₀) -
          distributionalDeriv (leftMulFunctional (varthetaPoly s β₀ α₁) u₀) -
          leftMulFunctional (chiPoly β₀) u₀) ≠ 0 := by
  intro α hα w₀ u₀
  subst hβ₀ hα₁
  have hα_eq : (2 * s * (1 / s) - 1) / (16 * s ^ 3) = α := by
    dsimp [α]; field_simp [hs.ne']; ring
  have hα_pos' : 0 < (2 * s * (1 / s) - 1) / (16 * s ^ 3) := hα_eq ▸ hα
  have hsys1 := caseIV1PaperW0_jump_and_system1_erratum (r := s) (β₀ := 0) (α₁ := 1 / s)
    (k := k) hs (by ring) hα_pos' hk
  have hode_pt : ∀ x ≠ 0, deriv (deriv w₀) x + (2 * s * x - 2 * s * 0 - 1 / s) * deriv w₀ x +
      (-x + 0 + 2 * s) * w₀ x = 0 := fun x hx ↦ by
    have hd1 : deriv w₀ =ᶠ[𝓝 x] fun y ↦ k * caseIV1PaperDeriv s α y :=
      eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy ↦
        (((hasDerivAt_caseIV1PaperW0 hs hα hy).const_mul k).deriv)
    have hd2 : deriv (deriv w₀) x = k * deriv (deriv (caseIV1PaperW0 s α)) x := by
      have h' : deriv (caseIV1PaperW0 s α) =ᶠ[𝓝 x] caseIV1PaperDeriv s α :=
        eventually_of_mem (isOpen_ne.mem_nhds hx) fun y hy ↦
          (hasDerivAt_caseIV1PaperW0 hs hα hy).deriv
      rw [hd1.deriv_eq, deriv_const_mul_field, h'.deriv_eq]
    have hdw : deriv w₀ x = k * deriv (caseIV1PaperW0 s α) x :=
      ((hasDerivAt_caseIV1PaperW0 hs hα hx).const_mul k).deriv.trans
        (congrArg (k * ·) (hasDerivAt_caseIV1PaperW0 hs hα hx).deriv.symm)
    have hres := caseIV1PaperW0_ode_residual (β₀ := 0) (α₁ := 1 / s) hs hα hx
    have hres0 : deriv (deriv (caseIV1PaperW0 s α)) x +
        (2 * s * x - 2 * s * 0 - 1 / s) * deriv (caseIV1PaperW0 s α) x +
        (-x + 0 + 2 * s) * caseIV1PaperW0 s α x = 0 := by
      rw [hres, show 1 / s - 1 / s - 2 * s * 0 = 0 by ring, hα_eq, sub_self]
      ring
    dsimp only [w₀]; rw [hd2, hdw]; linear_combination k * hres0
  have hnot_cont : ¬ ContinuousAt (-deriv w₀) 0 := fun hcont ↦ by
    rcases hsys1.1 with ⟨L_gt, L_lt, hgt, hlt, _, hne⟩
    have hgt' : Tendsto (deriv w₀) (𝓝[>] 0) (𝓝 L_gt) := by
      convert hgt using 1
      · ext x; simp only [w₀]; rw [hα_eq]
    have hlt' : Tendsto (deriv w₀) (𝓝[<] 0) (𝓝 L_lt) := by
      convert hlt using 1
      · ext x; simp only [w₀]; rw [hα_eq]
    have heq := tendsto_nhds_unique (hcont.neg.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      (by simpa using hgt') |>.symm.trans
      (tendsto_nhds_unique (hcont.neg.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio 0)))
        (by simpa using hlt'))
    exact hne heq
  have heval1 : (etaParam (-s) (1 / s) γ • distributionalDeriv (distributionalDeriv u₀) -
      distributionalDeriv (leftMulFunctional (varthetaPoly s 0 (1 / s)) u₀) -
      leftMulFunctional (chiPoly 0) u₀) 1 = 4 * k * sqrt (π * s) / Gamma α := by
    rw [system2_diff_eq_eval]
    simp only [u₀, weightFunctional_apply, setIntegral_univ, FPoly₂_def, derivative_one,
      derivative_zero, mul_zero, add_zero, zero_sub, mul_one, eval_neg, chiPoly_def]
    have h1 := hsys1.2.2.1
    rw [system1_diff_eq_eval] at h1
    simp only [weightFunctional_apply, setIntegral_univ, FPoly_def, derivative_one,
      derivative_zero, mul_zero, sub_zero, zero_add, mul_one, chiPoly_def] at h1
    have heq_int : ∫ x : ℝ, eval x (-X + C (0 : ℝ)) * w₀ x =
        -4 * k * sqrt (π * s) / Gamma α := by
      convert h1 using 1
      · congr 1 with x
        simp only [w₀]; rw [hα_eq]
      · rw [hα_eq]
    rw [show (fun x : ℝ ↦ -eval x (-X + C (0 : ℝ)) * w₀ x) =
        fun x : ℝ ↦ -(eval x (-X + C (0 : ℝ)) * w₀ x) from funext fun _ ↦ neg_mul _ _,
      integral_neg, heq_int]
    ring
  have hne0 : (etaParam (-s) (1 / s) γ • distributionalDeriv (distributionalDeriv u₀) -
      distributionalDeriv (leftMulFunctional (varthetaPoly s 0 (1 / s)) u₀) -
      leftMulFunctional (chiPoly 0) u₀) ≠ 0 := fun hzero ↦ by
    have h1 := DFunLike.congr_fun hzero 1
    rw [LinearMap.zero_apply, heval1] at h1
    have hpos : 4 * k * sqrt (π * s) / Gamma α ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk)
        (sqrt_pos.mpr (mul_pos pi_pos hs)).ne') (Gamma_pos_of_pos hα).ne'
    exact hpos h1
  exact ⟨hα, hode_pt, hnot_cont, heval1, hne0⟩

end CaseIV1AndV1

end Papers.arxiv_2212_11949

end
