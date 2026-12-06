module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan-Henrik Metsch, Jonathan Neuhauser,
   Jerome Jouffroy, Taous-Meriem Laleg-Kirati, Johann Reger, "Accelerating Extremum Seeking
   Convergence by Richardson Extrapolation Methods", arXiv:2203.11696 (v1),
   https://arxiv.org/abs/2203.11696. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Equilibrium Boundary Case $y_0 = 0$: Expansion and Remainder Lemmas

This module defines the asymptotic expansion terms $u_1, u_2, u_3, u_4$ and `zeroApprox`
around the equilibrium $x = L$ at the boundary initial condition $y_0 = 0$ for the noiseless
basic quadratic extremum seeking Riccati ODE (Eq. (7), ) in Proposition III.1 of Metsch,
Neuhauser, Jouffroy, Laleg-Kirati, and Reger
(`arXiv:2203.11696v1`), proved under standard Lean axioms. Existence and uniqueness of the
Riccati solution are proved downstream in `Papers.arxiv_2203_11696.BasicZeroBoundary`, and
$\mathcal{O}(\epsilon^2)$ extraction asymptotics live in
`Papers.arxiv_2203_11696.BasicZeroBoundaryExtraction`.

## Main declarations
- `Papers.arxiv_2203_11696.zeroU1`, `zeroU2`, `zeroU3`, `zeroU4`, `zeroApprox`: perturbation
  expansion terms around the equilibrium $x = L$ at $y_0 = 0$, together with unfolding lemmas
  (`zeroU1_def`–`zeroU4_def`, `zeroApprox_def`), continuity (`continuous_zeroU1`–
  `continuous_zeroU4`, `continuous_zeroApprox`), and period-difference identities
  (`zeroU1_add_period`, `zeroU2_add_period`, `zeroU3_second_diff`, `zeroU4_third_diff`).
- `Papers.arxiv_2203_11696.zeroRemE6`, `zeroRemE6_def`, `continuous_zeroRemE6`,
  `hasDerivAt_zeroApprox`, `zeroRemE6_bound`: the $\mathcal{O}(\epsilon^6)$ ODE residual of
  `zeroApprox` and its uniform bound on $[0, T_{\max}]$.

## Formalization notes
- None.
-/

public section

namespace Papers.arxiv_2203_11696

/-! ### Common Helpers -/

private theorem cos_two_mul_eq (u : ℝ) : Real.cos (2 * u) = 1 - 2 * Real.sin u ^ 2 := by
  rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq u]

private theorem abs_mul_le {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

private theorem abs_pow_mul_le_of_le_one {ε c M : ℝ} (k : ℕ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hc : |c| ≤ M) : |ε ^ k * c| ≤ M := by
  rw [abs_mul, abs_pow, abs_of_nonneg hε0]
  exact (mul_le_mul (pow_le_one₀ hε0 hε1) hc (abs_nonneg _) zero_le_one).trans (one_mul M).le

private theorem abs_add4_le {a b c d A B C D : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hc : |c| ≤ C) (hd : |d| ≤ D) : |a + b + c + d| ≤ A + B + C + D :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ha hb)) hc)) hd)

/-! ### Perturbation Expansion Terms and Period Identities at $y_0 = 0$ -/

/-- First-order equilibrium expansion term $u_1(s)$ at $y_0 = 0$. -/
noncomputable def zeroU1 (b ω s : ℝ) : ℝ :=
  -(b / ω) * (2 / 3 - Real.cos (ω * s) + Real.cos (ω * s) ^ 3 / 3)

/-- Second-order equilibrium expansion term $u_2(s)$ at $y_0 = 0$. -/
noncomputable def zeroU2 (b ω s : ℝ) : ℝ :=
  (b ^ 2 / ω ^ 2) * (2 / 3 * (ω * s) - Real.sin (2 * ω * s) / 3 -
    4 / 9 * Real.sin (ω * s) ^ 3 - 2 / 15 * Real.sin (ω * s) ^ 5)

/-- Third-order equilibrium expansion term $u_3(s)$ at $y_0 = 0$. -/
noncomputable def zeroU3 (b ω s : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..s,
    (-2 * b * Real.sin (ω * τ) ^ 2 * zeroU2 b ω τ - b * Real.sin (ω * τ) * zeroU1 b ω τ ^ 2)

/-- Fourth-order equilibrium expansion term $u_4(s)$ at $y_0 = 0$. -/
noncomputable def zeroU4 (b ω s : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..s,
    (-2 * b * Real.sin (ω * τ) ^ 2 * zeroU3 b ω τ -
      2 * b * Real.sin (ω * τ) * zeroU1 b ω τ * zeroU2 b ω τ)

/-- Unfolding lemma for `zeroU1`. -/
theorem zeroU1_def (b ω s : ℝ) :
    zeroU1 b ω s = -(b / ω) * (2 / 3 - Real.cos (ω * s) + Real.cos (ω * s) ^ 3 / 3) := by
  rfl

/-- Unfolding lemma for `zeroU2`. -/
theorem zeroU2_def (b ω s : ℝ) :
    zeroU2 b ω s =
      (b ^ 2 / ω ^ 2) * (2 / 3 * (ω * s) - Real.sin (2 * ω * s) / 3 -
        4 / 9 * Real.sin (ω * s) ^ 3 - 2 / 15 * Real.sin (ω * s) ^ 5) := by
  rfl

/-- Unfolding lemma for `zeroU3`. -/
theorem zeroU3_def (b ω s : ℝ) :
    zeroU3 b ω s =
      ∫ τ in (0 : ℝ)..s,
        (-2 * b * Real.sin (ω * τ) ^ 2 * zeroU2 b ω τ -
          b * Real.sin (ω * τ) * zeroU1 b ω τ ^ 2) := by
  rfl

/-- Unfolding lemma for `zeroU4`. -/
theorem zeroU4_def (b ω s : ℝ) :
    zeroU4 b ω s =
      ∫ τ in (0 : ℝ)..s,
        (-2 * b * Real.sin (ω * τ) ^ 2 * zeroU3 b ω τ -
          2 * b * Real.sin (ω * τ) * zeroU1 b ω τ * zeroU2 b ω τ) := by
  rfl

@[simp] private theorem zeroU1_zero (b ω : ℝ) : zeroU1 b ω 0 = 0 := by
  rw [zeroU1_def, mul_zero, Real.cos_zero]; norm_num

@[simp] private theorem zeroU2_zero (b ω : ℝ) : zeroU2 b ω 0 = 0 := by
  rw [zeroU2_def]; simp

@[simp] private theorem zeroU3_zero (b ω : ℝ) : zeroU3 b ω 0 = 0 := by
  rw [zeroU3_def, intervalIntegral.integral_same]

@[simp] private theorem zeroU4_zero (b ω : ℝ) : zeroU4 b ω 0 = 0 := by
  rw [zeroU4_def, intervalIntegral.integral_same]

private theorem hasDerivAt_zeroU1 (b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (s : ℝ) :
    HasDerivAt (zeroU1 b ω) (-b * Real.sin (ω * s) ^ 3) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ ω * u) ω s := by simpa using (hasDerivAt_id s).const_mul ω
  have hcos := (Real.hasDerivAt_cos (ω * s)).comp s h1
  have hcomb := (((hasDerivAt_const s (2 / 3 : ℝ)).sub hcos).add
    ((hcos.pow 3).div_const 3)).const_mul (-(b / ω))
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · dsimp [Function.comp_def]; rw [zeroU1_def]
  · simp only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub]
    have hcos2 : Real.cos (ω * s) ^ 2 = 1 - Real.sin (ω * s) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (ω * s)]
    field_simp; rw [hcos2]; ring

/-- Continuity of `zeroU1 b ω`. -/
theorem continuous_zeroU1 (b ω : ℝ) : Continuous (zeroU1 b ω) := by
  rw [funext (zeroU1_def b ω)]; fun_prop

/-- Periodicity of `zeroU1` over one dither period $T = 2\pi / \omega$. -/
theorem zeroU1_add_period (b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (s : ℝ) :
    zeroU1 b ω (s + 2 * Real.pi / ω) = zeroU1 b ω s := by
  rw [zeroU1_def, zeroU1_def]
  rw [show ω * (s + 2 * Real.pi / ω) = ω * s + 2 * Real.pi by field_simp, Real.cos_add_two_pi]

private theorem hasDerivAt_zeroU2 (b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (s : ℝ) :
    HasDerivAt (zeroU2 b ω) (-2 * b * Real.sin (ω * s) ^ 2 * zeroU1 b ω s) s := by
  have h1 : HasDerivAt (fun u : ℝ ↦ ω * u) ω s := by simpa using (hasDerivAt_id s).const_mul ω
  have h2 : HasDerivAt (fun u : ℝ ↦ 2 * ω * u) (2 * ω) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * ω)
  have hsin1 := (Real.hasDerivAt_sin (ω * s)).comp s h1
  have hsin2 := (Real.hasDerivAt_sin (2 * ω * s)).comp s h2
  have hcomb := ((((h1.const_mul (2 / 3 : ℝ)).sub (hsin2.div_const 3)).sub
    ((hsin1.pow 3).const_mul (4 / 9 : ℝ))).sub ((hsin1.pow 5).const_mul (2 / 15 : ℝ))).const_mul
    (b ^ 2 / ω ^ 2)
  refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · dsimp [Function.comp_def]; rw [zeroU2_def]
  · simp only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub]
    have hcos : Real.cos (2 * ω * s) = 1 - 2 * Real.sin (ω * s) ^ 2 := by
      rw [show 2 * ω * s = 2 * (ω * s) by ring, cos_two_mul_eq]
    have hsin2' : Real.sin (ω * s) ^ 2 = 1 - Real.cos (ω * s) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (ω * s)]
    have hsin4 : Real.sin (ω * s) ^ 4 = (Real.sin (ω * s) ^ 2) ^ 2 := by ring
    rw [zeroU1_def, hcos]; field_simp; rw [hsin4, hsin2']; ring

/-- Continuity of `zeroU2 b ω`. -/
theorem continuous_zeroU2 (b ω : ℝ) : Continuous (zeroU2 b ω) := by
  rw [funext (zeroU2_def b ω)]; fun_prop

/-- Constant one-period increment of `zeroU2` over $T = 2\pi / \omega$. -/
theorem zeroU2_add_period (b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (s : ℝ) :
    zeroU2 b ω (s + 2 * Real.pi / ω) - zeroU2 b ω s = 2 * b ^ 2 * (2 * Real.pi / ω) / (3 * ω) := by
  have h1 : ω * (s + 2 * Real.pi / ω) = ω * s + 2 * Real.pi := by field_simp
  have h2 : 2 * ω * (s + 2 * Real.pi / ω) = (2 * ω * s + 2 * Real.pi) + 2 * Real.pi := by
    field_simp; ring
  rw [zeroU2_def, zeroU2_def]
  rw [h2, Real.sin_add_two_pi, Real.sin_add_two_pi, h1, Real.sin_add_two_pi]; field_simp; ring

private theorem hasDerivAt_zeroU3 (b ω s : ℝ) :
    HasDerivAt (zeroU3 b ω)
      (-2 * b * Real.sin (ω * s) ^ 2 * zeroU2 b ω s - b * Real.sin (ω * s) * zeroU1 b ω s ^ 2)
      s := by
  have hf_cont : Continuous (fun τ ↦ -2 * b * Real.sin (ω * τ) ^ 2 * zeroU2 b ω τ -
      b * Real.sin (ω * τ) * zeroU1 b ω τ ^ 2) := by
    have := continuous_zeroU1 b ω; have := continuous_zeroU2 b ω; fun_prop
  rw [funext (zeroU3_def b ω)]
  exact intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 s)
    (hf_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s)) hf_cont.continuousAt

/-- Continuity of `zeroU3 b ω`. -/
theorem continuous_zeroU3 (b ω : ℝ) : Continuous (zeroU3 b ω) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_zeroU3 b ω s).continuousAt

private theorem hasDerivAt_zeroU4 (b ω s : ℝ) :
    HasDerivAt (zeroU4 b ω)
      (-2 * b * Real.sin (ω * s) ^ 2 * zeroU3 b ω s -
        2 * b * Real.sin (ω * s) * zeroU1 b ω s * zeroU2 b ω s) s := by
  have hf_cont : Continuous (fun τ ↦ -2 * b * Real.sin (ω * τ) ^ 2 * zeroU3 b ω τ -
      2 * b * Real.sin (ω * τ) * zeroU1 b ω τ * zeroU2 b ω τ) := by
    have := continuous_zeroU1 b ω; have := continuous_zeroU2 b ω
    have := continuous_zeroU3 b ω; fun_prop
  rw [funext (zeroU4_def b ω)]
  exact intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 s)
    (hf_cont.stronglyMeasurableAtFilter MeasureTheory.volume (nhds s)) hf_cont.continuousAt

/-- Continuity of `zeroU4 b ω`. -/
theorem continuous_zeroU4 (b ω : ℝ) : Continuous (zeroU4 b ω) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_zeroU4 b ω s).continuousAt

private theorem sin_sq_period_integral (A : ℝ) {ω : ℝ} (hω : ω ≠ 0) (s : ℝ)
    (g : ℝ → ℝ) (hg : ∀ u : ℝ, HasDerivAt g (A * Real.sin (ω * u) ^ 2) u) :
    g (s + 2 * Real.pi / ω) - g s = A * (2 * Real.pi / ω) / 2 := by
  let T : ℝ := 2 * Real.pi / ω
  let φ : ℝ → ℝ := fun u ↦ A * Real.sin (ω * u) ^ 2
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  let H : ℝ → ℝ := fun u ↦ (A / 2) * (u - Real.sin (2 * ω * u) / (2 * ω))
  have hH_deriv : ∀ u : ℝ, HasDerivAt H (φ u) u := fun u ↦ by
    have h2 := (Real.hasDerivAt_sin (2 * ω * u)).comp u
      (by simpa using (hasDerivAt_id u).const_mul (2 * ω))
    have hcomb := ((hasDerivAt_id u).sub (h2.div_const (2 * ω))).const_mul (A / 2)
    refine (hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
    · dsimp [H, Function.comp_def]
    · dsimp [φ, Function.comp_def]; rw [show 2 * ω * u = 2 * (ω * u) by ring, cos_two_mul_eq]
      field_simp; ring
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hg u)
    (hφ_cont.intervalIntegrable s (s + T))
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hH_deriv u)
    (hφ_cont.intervalIntegrable s (s + T))
  have hsin : Real.sin (2 * ω * (s + T)) = Real.sin (2 * ω * s) := by
    rw [show 2 * ω * (s + T) = (2 * ω * s + 2 * Real.pi) + 2 * Real.pi by
      dsimp [T]; field_simp; ring, Real.sin_add_two_pi, Real.sin_add_two_pi]
  dsimp [H, T] at h2; rw [hsin] at h2; rw [← h1, h2]; ring

/-- Constant second-order period difference of `zeroU3` over $T = 2\pi / \omega$. -/
theorem zeroU3_second_diff (b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (s : ℝ) :
    let T : ℝ := 2 * Real.pi / ω
    let C₂ : ℝ := 2 * b ^ 2 * T / (3 * ω)
    zeroU3 b ω (s + 2 * T) - 2 * zeroU3 b ω (s + T) + zeroU3 b ω s = -b * T * C₂ := by
  intro T C₂
  let g : ℝ → ℝ := fun u ↦ zeroU3 b ω (u + T) - zeroU3 b ω u
  have hg_d : ∀ u : ℝ, HasDerivAt g ((-2 * b * C₂) * Real.sin (ω * u) ^ 2) u := fun u ↦ by
    have h1 : HasDerivAt (fun t ↦ zeroU3 b ω (t + T))
        (-2 * b * Real.sin (ω * (u + T)) ^ 2 * zeroU2 b ω (u + T) -
          b * Real.sin (ω * (u + T)) * zeroU1 b ω (u + T) ^ 2) u := by
      simpa [Function.comp_def] using
        (hasDerivAt_zeroU3 b ω (u + T)).comp u ((hasDerivAt_id u).add_const T)
    convert h1.sub (hasDerivAt_zeroU3 b ω u) using 1
    have hsin : Real.sin (ω * (u + T)) = Real.sin (ω * u) := by
      rw [show ω * (u + T) = ω * u + 2 * Real.pi by dsimp [T]; field_simp, Real.sin_add_two_pi]
    have hu2 : zeroU2 b ω (u + T) = zeroU2 b ω u + C₂ := by
      have := zeroU2_add_period b hω u; change zeroU2 b ω (u + T) - zeroU2 b ω u = C₂ at this
      linarith
    rw [hsin, zeroU1_add_period b hω u, hu2]; ring
  have hper := sin_sq_period_integral (-2 * b * C₂) hω s g hg_d
  have hgeq : g (s + T) - g s =
      zeroU3 b ω (s + 2 * T) - 2 * zeroU3 b ω (s + T) + zeroU3 b ω s := by
    dsimp [g]; rw [show s + T + T = s + 2 * T by ring]; ring
  rw [← hgeq, hper]; dsimp [T]; ring

/-- Constant third-order period difference of `zeroU4` over $T = 2\pi / \omega$. -/
theorem zeroU4_third_diff (b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (s : ℝ) :
    let T : ℝ := 2 * Real.pi / ω
    let C₂ : ℝ := 2 * b ^ 2 * T / (3 * ω)
    (zeroU4 b ω (s + 3 * T) - zeroU4 b ω (s + 2 * T)) -
      2 * (zeroU4 b ω (s + 2 * T) - zeroU4 b ω (s + T)) +
      (zeroU4 b ω (s + T) - zeroU4 b ω s) = (b * T) ^ 2 * C₂ := by
  intro T C₂
  let g : ℝ → ℝ := fun u ↦ zeroU4 b ω (u + 2 * T) - 2 * zeroU4 b ω (u + T) + zeroU4 b ω u
  have hg_d : ∀ u : ℝ, HasDerivAt g ((2 * b ^ 2 * T * C₂) * Real.sin (ω * u) ^ 2) u := fun u ↦ by
    have h2 : HasDerivAt (fun t ↦ zeroU4 b ω (t + 2 * T))
        (-2 * b * Real.sin (ω * (u + 2 * T)) ^ 2 * zeroU3 b ω (u + 2 * T) -
          2 * b * Real.sin (ω * (u + 2 * T)) * zeroU1 b ω (u + 2 * T) * zeroU2 b ω (u + 2 * T)) u :=
      by simpa [Function.comp_def] using
        (hasDerivAt_zeroU4 b ω (u + 2 * T)).comp u ((hasDerivAt_id u).add_const (2 * T))
    have h1 : HasDerivAt (fun t ↦ 2 * zeroU4 b ω (t + T))
        (2 * (-2 * b * Real.sin (ω * (u + T)) ^ 2 * zeroU3 b ω (u + T) -
          2 * b * Real.sin (ω * (u + T)) * zeroU1 b ω (u + T) * zeroU2 b ω (u + T))) u := by
      simpa [Function.comp_def] using
        ((hasDerivAt_zeroU4 b ω (u + T)).comp u ((hasDerivAt_id u).add_const T)).const_mul 2
    convert (h2.sub h1).add (hasDerivAt_zeroU4 b ω u) using 1
    have hsin1 : Real.sin (ω * (u + T)) = Real.sin (ω * u) := by
      rw [show ω * (u + T) = ω * u + 2 * Real.pi by dsimp [T]; field_simp, Real.sin_add_two_pi]
    have hsin2 : Real.sin (ω * (u + 2 * T)) = Real.sin (ω * u) := by
      rw [show u + 2 * T = (u + T) + T by ring,
        show ω * (u + T + T) = ω * (u + T) + 2 * Real.pi by dsimp [T]; field_simp,
        Real.sin_add_two_pi, hsin1]
    have hu1_1 := zeroU1_add_period b hω u
    have hu1_2 : zeroU1 b ω (u + 2 * T) = zeroU1 b ω u := by
      rw [show u + 2 * T = (u + T) + T by ring, zeroU1_add_period b hω, zeroU1_add_period b hω]
    have hu2_1 : zeroU2 b ω (u + T) = zeroU2 b ω u + C₂ := by
      have := zeroU2_add_period b hω u; change zeroU2 b ω (u + T) - zeroU2 b ω u = C₂ at this
      linarith
    have hu2_2 : zeroU2 b ω (u + 2 * T) = zeroU2 b ω u + 2 * C₂ := by
      have := zeroU2_add_period b hω (u + T)
      rw [show u + T + 2 * Real.pi / ω = u + 2 * T by dsimp [T]; ring] at this
      change zeroU2 b ω (u + 2 * T) - zeroU2 b ω (u + T) = C₂ at this; linarith
    have hu3_eq : zeroU3 b ω (u + 2 * T) =
        2 * zeroU3 b ω (u + T) - zeroU3 b ω u - b * T * C₂ := by
      have := zeroU3_second_diff b hω u
      change zeroU3 b ω (u + 2 * T) - 2 * zeroU3 b ω (u + T) + zeroU3 b ω u = -b * T * C₂ at this
      linarith
    rw [hsin1, hsin2, hu1_1, hu1_2, hu2_1, hu2_2, hu3_eq]; ring
  have hper := sin_sq_period_integral (2 * b ^ 2 * T * C₂) hω s g hg_d
  have hgeq : g (s + T) - g s =
      (zeroU4 b ω (s + 3 * T) - zeroU4 b ω (s + 2 * T)) -
        2 * (zeroU4 b ω (s + 2 * T) - zeroU4 b ω (s + T)) +
        (zeroU4 b ω (s + T) - zeroU4 b ω s) := by
    dsimp [g]; rw [show s + T + 2 * T = s + 3 * T by ring, show s + T + T = s + 2 * T by ring]
    ring
  rw [← hgeq, hper]; dsimp [T]; ring

/-- Fifth-order asymptotic expansion $\sum_{k=1}^4 \epsilon^{k+1} u_k(s)$ at $y_0 = 0$. -/
noncomputable def zeroApprox (ε b ω s : ℝ) : ℝ :=
  ε ^ 2 * zeroU1 b ω s + ε ^ 3 * zeroU2 b ω s + ε ^ 4 * zeroU3 b ω s + ε ^ 5 * zeroU4 b ω s

/-- Unfolding lemma for `zeroApprox`. -/
theorem zeroApprox_def (ε b ω s : ℝ) :
    zeroApprox ε b ω s =
      ε ^ 2 * zeroU1 b ω s + ε ^ 3 * zeroU2 b ω s +
        ε ^ 4 * zeroU3 b ω s + ε ^ 5 * zeroU4 b ω s := by
  rfl

/-- Continuity of `zeroApprox ε b ω`. -/
theorem continuous_zeroApprox (ε b ω : ℝ) : Continuous (zeroApprox ε b ω) := by
  have := continuous_zeroU1 b ω; have := continuous_zeroU2 b ω
  have := continuous_zeroU3 b ω; have := continuous_zeroU4 b ω
  rw [funext (zeroApprox_def ε b ω)]; fun_prop

/-- $\mathcal{O}(\epsilon^6)$ ODE residual generated by substituting `zeroApprox` into the
noiseless basic Riccati equation at $y_0 = 0$. -/
noncomputable def zeroRemE6 (ε b ω s : ℝ) : ℝ :=
  2 * ε ^ 6 * b * Real.sin (ω * s) ^ 2 * zeroU4 b ω s +
    b * Real.sin (ω * s) *
      (ε ^ 6 * (2 * zeroU1 b ω s * zeroU3 b ω s + zeroU2 b ω s ^ 2) +
        2 * ε ^ 7 * (zeroU1 b ω s * zeroU4 b ω s + zeroU2 b ω s * zeroU3 b ω s) +
        ε ^ 8 * (2 * zeroU2 b ω s * zeroU4 b ω s + zeroU3 b ω s ^ 2) +
        2 * ε ^ 9 * zeroU3 b ω s * zeroU4 b ω s +
        ε ^ 10 * zeroU4 b ω s ^ 2)

/-- Unfolding lemma for `zeroRemE6`. -/
theorem zeroRemE6_def (ε b ω s : ℝ) :
    zeroRemE6 ε b ω s =
      2 * ε ^ 6 * b * Real.sin (ω * s) ^ 2 * zeroU4 b ω s +
        b * Real.sin (ω * s) *
          (ε ^ 6 * (2 * zeroU1 b ω s * zeroU3 b ω s + zeroU2 b ω s ^ 2) +
            2 * ε ^ 7 * (zeroU1 b ω s * zeroU4 b ω s + zeroU2 b ω s * zeroU3 b ω s) +
            ε ^ 8 * (2 * zeroU2 b ω s * zeroU4 b ω s + zeroU3 b ω s ^ 2) +
            2 * ε ^ 9 * zeroU3 b ω s * zeroU4 b ω s +
            ε ^ 10 * zeroU4 b ω s ^ 2) := by
  rfl

/-- Continuity of `zeroRemE6 ε b ω`. -/
theorem continuous_zeroRemE6 (ε b ω : ℝ) : Continuous (zeroRemE6 ε b ω) := by
  have := continuous_zeroU1 b ω; have := continuous_zeroU2 b ω
  have := continuous_zeroU3 b ω; have := continuous_zeroU4 b ω
  rw [funext (zeroRemE6_def ε b ω)]; fun_prop

/-- Derivative identity for `zeroApprox`, showing it satisfies the noiseless basic Riccati
perturbation ODE up to the $\mathcal{O}(\epsilon^6)$ residual `zeroRemE6`. -/
theorem hasDerivAt_zeroApprox (ε b : ℝ) {ω : ℝ} (hω : ω ≠ 0) (s : ℝ) :
    HasDerivAt (zeroApprox ε b ω)
      (-(b * (zeroApprox ε b ω s + ε * Real.sin (ω * s)) ^ 2 * Real.sin (ω * s)) +
        zeroRemE6 ε b ω s) s := by
  have h1 := ((hasDerivAt_zeroU1 b hω s).const_mul (ε ^ 2)).add
    ((hasDerivAt_zeroU2 b hω s).const_mul (ε ^ 3))
  have h2 := (h1.add ((hasDerivAt_zeroU3 b ω s).const_mul (ε ^ 4))).add
    ((hasDerivAt_zeroU4 b ω s).const_mul (ε ^ 5))
  refine (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)).congr_deriv ?_
  · rw [zeroApprox_def]; rfl
  · rw [zeroApprox_def, zeroRemE6_def]; ring

/-- Uniform $\mathcal{O}(\epsilon^6)$ remainder bound on $[0, T_{\max}]$ for `zeroRemE6` given
uniform bounds on $u_1, u_2, u_3, u_4$. -/
theorem zeroRemE6_bound {b ω Tmax M1 M2 M3 M4 : ℝ} (hb : 0 < b)
    (h1 : ∀ s ∈ Set.Icc 0 Tmax, |zeroU1 b ω s| ≤ M1)
    (h2 : ∀ s ∈ Set.Icc 0 Tmax, |zeroU2 b ω s| ≤ M2)
    (h3 : ∀ s ∈ Set.Icc 0 Tmax, |zeroU3 b ω s| ≤ M3)
    (h4 : ∀ s ∈ Set.Icc 0 Tmax, |zeroU4 b ω s| ≤ M4)
    {ε s : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hs : s ∈ Set.Icc 0 Tmax) :
    |zeroRemE6 ε b ω s| ≤
      (2 * b * M4 + b * ((2 * M1 * M3 + M2 ^ 2) + 2 * (M1 * M4 + M2 * M3) +
        (2 * M2 * M4 + M3 ^ 2) + 2 * M3 * M4 + M4 ^ 2)) * ε ^ 6 := by
  have hu1 := h1 s hs; have hu2 := h2 s hs; have hu3 := h3 s hs; have hu4 := h4 s hs
  have hsin := Real.abs_sin_le_one (ω * s)
  have hsin2 : |Real.sin (ω * s) ^ 2| ≤ 1 := by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hsin
  have hfact : zeroRemE6 ε b ω s = ε ^ 6 * (2 * b * Real.sin (ω * s) ^ 2 * zeroU4 b ω s +
      b * Real.sin (ω * s) * ((2 * zeroU1 b ω s * zeroU3 b ω s + zeroU2 b ω s ^ 2) +
        2 * ε * (zeroU1 b ω s * zeroU4 b ω s + zeroU2 b ω s * zeroU3 b ω s) +
        ε ^ 2 * (2 * zeroU2 b ω s * zeroU4 b ω s + zeroU3 b ω s ^ 2) +
        2 * ε ^ 3 * zeroU3 b ω s * zeroU4 b ω s + ε ^ 4 * zeroU4 b ω s ^ 2)) := by
    rw [zeroRemE6_def]; ring
  rw [hfact, abs_mul, abs_of_pos (pow_pos hε0 6), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (pow_pos hε0 6).le
  have h2b : |2 * b| ≤ 2 * b := by rw [abs_mul, abs_two, abs_of_pos hb]
  have ht1 : |2 * b * Real.sin (ω * s) ^ 2 * zeroU4 b ω s| ≤ 2 * b * M4 :=
    (abs_mul_le (abs_mul_le h2b hsin2) hu4).trans_eq (by ring)
  have h2u1 : |2 * zeroU1 b ω s| ≤ 2 * M1 := by
    rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left hu1 zero_le_two
  have h2u2 : |2 * zeroU2 b ω s| ≤ 2 * M2 := by
    rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left hu2 zero_le_two
  have h2u3 : |2 * zeroU3 b ω s| ≤ 2 * M3 := by
    rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left hu3 zero_le_two
  have h6 : |2 * zeroU1 b ω s * zeroU3 b ω s + zeroU2 b ω s ^ 2| ≤ 2 * M1 * M3 + M2 ^ 2 :=
    (abs_add_le _ _).trans (add_le_add (abs_mul_le h2u1 hu3)
      (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu2 2))
  have h7' : |2 * (zeroU1 b ω s * zeroU4 b ω s + zeroU2 b ω s * zeroU3 b ω s)| ≤
      2 * (M1 * M4 + M2 * M3) := by
    rw [abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (abs_mul_le hu1 hu4) (abs_mul_le hu2 hu3))) zero_le_two
  have h7 : |2 * ε * (zeroU1 b ω s * zeroU4 b ω s + zeroU2 b ω s * zeroU3 b ω s)| ≤
      2 * (M1 * M4 + M2 * M3) := by
    rw [show 2 * ε * (zeroU1 b ω s * zeroU4 b ω s + zeroU2 b ω s * zeroU3 b ω s) =
      ε * (2 * (zeroU1 b ω s * zeroU4 b ω s + zeroU2 b ω s * zeroU3 b ω s)) by ring]
    simpa only [pow_one] using abs_pow_mul_le_of_le_one 1 hε0.le hε1 h7'
  have h8 : |ε ^ 2 * (2 * zeroU2 b ω s * zeroU4 b ω s + zeroU3 b ω s ^ 2)| ≤
      2 * M2 * M4 + M3 ^ 2 :=
    abs_pow_mul_le_of_le_one 2 hε0.le hε1 ((abs_add_le _ _).trans
      (add_le_add (abs_mul_le h2u2 hu4)
        (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu3 2)))
  have h9 : |2 * ε ^ 3 * zeroU3 b ω s * zeroU4 b ω s| ≤ 2 * M3 * M4 := by
    rw [show 2 * ε ^ 3 * zeroU3 b ω s * zeroU4 b ω s =
      ε ^ 3 * (2 * zeroU3 b ω s * zeroU4 b ω s) by ring]
    exact abs_pow_mul_le_of_le_one 3 hε0.le hε1 (abs_mul_le h2u3 hu4)
  have h10 : |ε ^ 4 * zeroU4 b ω s ^ 2| ≤ M4 ^ 2 :=
    abs_pow_mul_le_of_le_one 4 hε0.le hε1
      (by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hu4 2)
  have hpoly := (abs_add_le _ _).trans (add_le_add (abs_add4_le h6 h7 h8 h9) h10)
  have hbsin : |b * Real.sin (ω * s)| ≤ b := by
    rw [abs_mul, abs_of_pos hb]; exact mul_le_of_le_one_right hb.le hsin
  exact (abs_add_le _ _).trans (add_le_add ht1 ((abs_mul_le hbsin hpoly).trans_eq (by ring)))

end Papers.arxiv_2203_11696
