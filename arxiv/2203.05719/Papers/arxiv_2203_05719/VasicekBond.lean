module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyong Chol O, Dae Song Choe, Gyong-Dok Rim,
   "Analytical Pricing of 2 Factor Structural PDE model for a Puttable Bond with Credit Risk",
   arXiv:2203.05719 (v1), https://arxiv.org/abs/2203.05719. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Default-Free Zero-Coupon Bond Pricing in the Vasicek Short-Rate Model

This module formalizes the Vasicek short-rate terminal-value problem and its closed-form affine
solution from Section 2.1 of Hyong-Chol O, Dae-Song Choe, and Gyong-Dok Rim, *Analytical Pricing
of 2 Factor Structural PDE model for a Puttable Bond with Credit Risk* (`arXiv:2203.05719v1`).

Under the Vasicek short-rate dynamics `dr_t = θ (μ - r_t) dt + s_r dW_1(t)`, the default-free
zero-coupon bond price `Z(r, t; T)` solves the backward parabolic PDE
`Z_t + (1 / 2) s_r^2 Z_rr + θ (μ - r) Z_r - r Z = 0` with terminal condition `Z(r, T; T) = 1`,
and admits the closed-form affine representation `Z(r, t; T) = exp (Ā(t, T) - B̄(t, T) r)`.

## Main declarations

* `Papers.«arxiv-2203.05719».vasicekB`: the Vasicek duration factor `B̄(t, T)`.
* `Papers.«arxiv-2203.05719».vasicekA`: the Vasicek convexity/drift factor `Ā(t, T)`.
* `Papers.«arxiv-2203.05719».vasicekBondPrice`: the default-free zero-coupon bond price
  `Z(r, t; T) = exp (Ā(t, T) - B̄(t, T) r)`.
* `Papers.«arxiv-2203.05719».vasicekPDE`: the Vasicek terminal-value PDE operator.
* `Papers.«arxiv-2203.05719».vasicekA_eq_neg_integral`: equivalence between the closed-form and
  integral expressions for `Ā(t, T)`.
* `Papers.«arxiv-2203.05719».vasicekBondPrice_solves_pde`: proof that `vasicekBondPrice` solves
  the Vasicek PDE for all `θ ≠ 0`.

## Source correspondence

* Assumption 1, equations `(2.1)`–`(2.4)` (`main.tex`, lines
  109–123): `vasicekB`, `vasicekA`, `vasicekBondPrice`, `vasicekPDE`, `vasicekA_eq_neg_integral`,
  and `vasicekBondPrice_solves_pde`.
-/

@[expose] public section

namespace Papers.arxiv_2203_05719

open Real MeasureTheory intervalIntegral

/-- The Vasicek duration coefficient `B̄(t, T) = (1 - exp (-θ (T - t))) / θ` from equation `(2.4)`
of `arXiv:2203.05719v1`. -/
noncomputable def vasicekB (θ t T : ℝ) : ℝ :=
  (1 - exp (-θ * (T - t))) / θ

/-- Definitional equation for `vasicekB`. -/
theorem vasicekB_def (θ t T : ℝ) :
    vasicekB θ t T = (1 - exp (-θ * (T - t))) / θ :=
  rfl

/-- At maturity `t = T`, `vasicekB θ T T = 0`. -/
@[simp]
theorem vasicekB_self (θ T : ℝ) : vasicekB θ T T = 0 := by
  simp [vasicekB_def]

/-- For `θ > 0` and `t < T`, `vasicekB θ t T > 0`. -/
theorem vasicekB_pos {θ t T : ℝ} (hθ : 0 < θ) (ht : t < T) :
    0 < vasicekB θ t T := by
  rw [vasicekB_def]
  apply div_pos _ hθ
  have h1 : -θ * (T - t) < 0 := by nlinarith
  linarith [exp_lt_one_iff.mpr h1]

/-- For `θ > 0` and `t ≤ T`, `0 ≤ vasicekB θ t T`. -/
theorem vasicekB_nonneg {θ t T : ℝ} (hθ : 0 < θ) (ht : t ≤ T) :
    0 ≤ vasicekB θ t T := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · exact (vasicekB_pos hθ hlt).le

/-- Smoothness of `t ↦ vasicekB θ t T`. -/
theorem contDiff_vasicekB (θ T : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t ↦ vasicekB θ t T) := by
  unfold vasicekB
  fun_prop

/-- Time derivative `∂_t B̄(t, T) = θ B̄(t, T) - 1` for `θ ≠ 0`. -/
theorem hasDerivAt_vasicekB {θ : ℝ} (hθ : θ ≠ 0) (t T : ℝ) :
    HasDerivAt (fun u ↦ vasicekB θ u T) (θ * vasicekB θ t T - 1) t := by
  have h1 : HasDerivAt (fun u ↦ -θ * (T - u)) θ t := by
    simpa using ((hasDerivAt_id t).const_sub T).const_mul (-θ)
  have h2 : HasDerivAt (fun u ↦ (1 - exp (-θ * (T - u))) / θ)
      ((0 - exp (-θ * (T - t)) * θ) / θ) t :=
    ((hasDerivAt_const t (1 : ℝ)).fun_sub (h1.exp)).div_const θ
  have hd : (0 - exp (-θ * (T - t)) * θ) / θ = θ * vasicekB θ t T - 1 := by
    rw [vasicekB_def]
    field_simp [hθ]
    ring
  exact hd ▸ h2

/-- The Vasicek affine drift/convexity coefficient
`Ā(t, T) = (B̄(t, T) - T + t) * (μ - s_r ^ 2 / (2 * θ ^ 2)) - (s_r ^ 2 / (4 * θ)) * B̄(t, T) ^ 2`
from equation `(2.4)` of `arXiv:2203.05719v1`. -/
noncomputable def vasicekA (θ μ s_r t T : ℝ) : ℝ :=
  (vasicekB θ t T - T + t) * (μ - s_r ^ 2 / (2 * θ ^ 2)) -
    (s_r ^ 2 / (4 * θ)) * vasicekB θ t T ^ 2

/-- Definitional equation for `vasicekA`. -/
theorem vasicekA_def (θ μ s_r t T : ℝ) :
    vasicekA θ μ s_r t T =
      (vasicekB θ t T - T + t) * (μ - s_r ^ 2 / (2 * θ ^ 2)) -
        (s_r ^ 2 / (4 * θ)) * vasicekB θ t T ^ 2 :=
  rfl

/-- At maturity `t = T`, `vasicekA θ μ s_r T T = 0`. -/
@[simp]
theorem vasicekA_self (θ μ s_r T : ℝ) : vasicekA θ μ s_r T T = 0 := by
  simp [vasicekA_def]

/-- Smoothness of `t ↦ vasicekA θ μ s_r t T`. -/
theorem contDiff_vasicekA (θ μ s_r T : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t ↦ vasicekA θ μ s_r t T) := by
  unfold vasicekA
  have hB : ContDiff ℝ n (fun t ↦ vasicekB θ t T) := contDiff_vasicekB θ T
  fun_prop

/-- Time derivative `∂_t Ā(t, T) = θ μ B̄(t, T) - (1 / 2) s_r ^ 2 B̄(t, T) ^ 2` for `θ ≠ 0`. -/
theorem hasDerivAt_vasicekA {θ : ℝ} (hθ : θ ≠ 0) (μ s_r t T : ℝ) :
    HasDerivAt (fun u ↦ vasicekA θ μ s_r u T)
      (θ * μ * vasicekB θ t T - 1 / 2 * s_r ^ 2 * vasicekB θ t T ^ 2) t := by
  have hB := hasDerivAt_vasicekB hθ t T
  have h1 : HasDerivAt (fun u ↦ (vasicekB θ u T - T + u) * (μ - s_r ^ 2 / (2 * θ ^ 2)) -
      (s_r ^ 2 / (4 * θ)) * vasicekB θ u T ^ 2)
      (((θ * vasicekB θ t T - 1 + 1) * (μ - s_r ^ 2 / (2 * θ ^ 2))) -
        (s_r ^ 2 / (4 * θ)) * (2 * vasicekB θ t T ^ 1 * (θ * vasicekB θ t T - 1))) t := by
    refine (((hB.sub_const T).fun_add (hasDerivAt_id t)).mul_const _).fun_sub ?_
    exact (hB.pow 2).const_mul (s_r ^ 2 / (4 * θ))
  have hd : ((θ * vasicekB θ t T - 1 + 1) * (μ - s_r ^ 2 / (2 * θ ^ 2))) -
      (s_r ^ 2 / (4 * θ)) * (2 * vasicekB θ t T ^ 1 * (θ * vasicekB θ t T - 1)) =
      θ * μ * vasicekB θ t T - 1 / 2 * s_r ^ 2 * vasicekB θ t T ^ 2 := by
    field_simp [hθ]
    ring
  exact hd ▸ h1

/-- Equivalence between the integral formula and the closed-form expression for `Ā(t, T)` in
equation `(2.4)` of `arXiv:2203.05719v1`. -/
theorem vasicekA_eq_neg_integral {θ : ℝ} (hθ : θ ≠ 0) (μ s_r t T : ℝ) :
    vasicekA θ μ s_r t T =
      -∫ u in t..T, (θ * μ * vasicekB θ u T - 1 / 2 * s_r ^ 2 * vasicekB θ u T ^ 2) := by
  have hcont : Continuous (fun u ↦
      θ * μ * vasicekB θ u T - 1 / 2 * s_r ^ 2 * vasicekB θ u T ^ 2) := by
    have hB : Continuous (fun u ↦ vasicekB θ u T) := (contDiff_vasicekB θ T (n := 0)).continuous
    fun_prop
  have hftc := integral_eq_sub_of_hasDerivAt
    (f := fun u ↦ vasicekA θ μ s_r u T)
    (f' := fun u ↦ θ * μ * vasicekB θ u T - 1 / 2 * s_r ^ 2 * vasicekB θ u T ^ 2)
    (fun u _ ↦ hasDerivAt_vasicekA hθ μ s_r u T)
    (hcont.intervalIntegrable t T)
  rw [hftc, vasicekA_self]
  ring

/-- Default-free zero-coupon bond price `Z(r, t; T) = exp (Ā(t, T) - B̄(t, T) r)` in the Vasicek
model from equation `(2.3)` of `arXiv:2203.05719v1`. -/
noncomputable def vasicekBondPrice (θ μ s_r r t T : ℝ) : ℝ :=
  exp (vasicekA θ μ s_r t T - vasicekB θ t T * r)

/-- Definitional equation for `vasicekBondPrice`. -/
theorem vasicekBondPrice_def (θ μ s_r r t T : ℝ) :
    vasicekBondPrice θ μ s_r r t T = exp (vasicekA θ μ s_r t T - vasicekB θ t T * r) :=
  rfl

/-- Terminal value `Z(r, T; T) = 1` from equation `(2.2)` of `arXiv:2203.05719v1`. -/
@[simp]
theorem vasicekBondPrice_self (θ μ s_r r T : ℝ) :
    vasicekBondPrice θ μ s_r r T T = 1 := by
  simp [vasicekBondPrice_def]

/-- Positivity `Z(r, t; T) > 0` for all parameter values. -/
theorem vasicekBondPrice_pos (θ μ s_r r t T : ℝ) :
    0 < vasicekBondPrice θ μ s_r r t T :=
  exp_pos _

/-- Non-vanishing `Z(r, t; T) ≠ 0` for all parameter values. -/
theorem vasicekBondPrice_ne_zero (θ μ s_r r t T : ℝ) :
    vasicekBondPrice θ μ s_r r t T ≠ 0 :=
  (vasicekBondPrice_pos θ μ s_r r t T).ne'

/-- When interest-rate volatility vanishes (`s_r = 0`) and `μ = r`, the Vasicek zero-coupon
bond reduces to deterministic continuous discounting `exp (-r * (T - t))`. -/
theorem vasicekBondPrice_zero_vol {θ : ℝ} (hθ : θ ≠ 0) (r t T : ℝ) :
    vasicekBondPrice θ r 0 r t T = exp (-r * (T - t)) := by
  rw [vasicekBondPrice_def, vasicekA_def]
  congr 1
  field_simp [hθ]
  ring

/-- Smoothness of `r ↦ vasicekBondPrice θ μ s_r r t T`. -/
theorem contDiff_vasicekBondPrice_rate (θ μ s_r t T : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun r ↦ vasicekBondPrice θ μ s_r r t T) := by
  unfold vasicekBondPrice
  fun_prop

/-- Smoothness of `t ↦ vasicekBondPrice θ μ s_r r t T`. -/
theorem contDiff_vasicekBondPrice_time (θ μ s_r r T : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun t ↦ vasicekBondPrice θ μ s_r r t T) := by
  unfold vasicekBondPrice
  have hA : ContDiff ℝ n (fun t ↦ vasicekA θ μ s_r t T) := contDiff_vasicekA θ μ s_r T
  have hB : ContDiff ℝ n (fun t ↦ vasicekB θ t T) := contDiff_vasicekB θ T
  fun_prop

/-- Joint continuity of `(r, t) ↦ vasicekBondPrice θ μ s_r r t T`. -/
theorem continuous_vasicekBondPrice (θ μ s_r T : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ vasicekBondPrice θ μ s_r p.1 p.2 T) := by
  unfold vasicekBondPrice
  have hA : Continuous (fun t ↦ vasicekA θ μ s_r t T) :=
    (contDiff_vasicekA θ μ s_r T (n := 0)).continuous
  have hB : Continuous (fun t ↦ vasicekB θ t T) :=
    (contDiff_vasicekB θ T (n := 0)).continuous
  fun_prop

/-- First short-rate derivative `∂_r Z(r, t; T) = -B̄(t, T) Z(r, t; T)`. -/
theorem hasDerivAt_vasicekBondPrice_rate (θ μ s_r r t T : ℝ) :
    HasDerivAt (fun x ↦ vasicekBondPrice θ μ s_r x t T)
      (-vasicekB θ t T * vasicekBondPrice θ μ s_r r t T) r := by
  have h1 : HasDerivAt (fun x ↦ vasicekA θ μ s_r t T - vasicekB θ t T * x)
      (-vasicekB θ t T) r := by
    simpa using (hasDerivAt_const r (vasicekA θ μ s_r t T)).fun_sub
      ((hasDerivAt_id r).const_mul (vasicekB θ t T))
  simpa [vasicekBondPrice_def, mul_comm] using h1.exp

/-- First short-rate derivative via `deriv`. -/
theorem deriv_vasicekBondPrice_rate (θ μ s_r r t T : ℝ) :
    deriv (fun x ↦ vasicekBondPrice θ μ s_r x t T) r =
      -vasicekB θ t T * vasicekBondPrice θ μ s_r r t T :=
  (hasDerivAt_vasicekBondPrice_rate θ μ s_r r t T).deriv

/-- Second short-rate derivative `∂_r^2 Z(r, t; T) = B̄(t, T)^2 Z(r, t; T)`. -/
theorem deriv_deriv_vasicekBondPrice_rate (θ μ s_r r t T : ℝ) :
    deriv (deriv (fun x ↦ vasicekBondPrice θ μ s_r x t T)) r =
      vasicekB θ t T ^ 2 * vasicekBondPrice θ μ s_r r t T := by
  have hfn : (deriv (fun x ↦ vasicekBondPrice θ μ s_r x t T)) =
      fun x ↦ -vasicekB θ t T * vasicekBondPrice θ μ s_r x t T := by
    ext x
    exact deriv_vasicekBondPrice_rate θ μ s_r x t T
  rw [hfn]
  have hd := (hasDerivAt_vasicekBondPrice_rate θ μ s_r r t T).const_mul (-vasicekB θ t T)
  rw [hd.deriv]
  ring

/-- Time derivative `∂_t Z(r, t; T) = (∂_t Ā(t, T) - r ∂_t B̄(t, T)) Z(r, t; T)` for `θ ≠ 0`. -/
theorem hasDerivAt_vasicekBondPrice_time {θ : ℝ} (hθ : θ ≠ 0) (μ s_r r t T : ℝ) :
    HasDerivAt (fun u ↦ vasicekBondPrice θ μ s_r r u T)
      (((θ * μ * vasicekB θ t T - 1 / 2 * s_r ^ 2 * vasicekB θ t T ^ 2) -
        (θ * vasicekB θ t T - 1) * r) * vasicekBondPrice θ μ s_r r t T) t := by
  have hA := hasDerivAt_vasicekA hθ μ s_r t T
  have hB := hasDerivAt_vasicekB hθ t T
  have h1 := hA.sub (hB.mul_const r)
  simpa [vasicekBondPrice_def, mul_comm] using h1.exp

/-- Time derivative via `deriv`. -/
theorem deriv_vasicekBondPrice_time {θ : ℝ} (hθ : θ ≠ 0) (μ s_r r t T : ℝ) :
    deriv (fun u ↦ vasicekBondPrice θ μ s_r r u T) t =
      ((θ * μ * vasicekB θ t T - 1 / 2 * s_r ^ 2 * vasicekB θ t T ^ 2) -
        (θ * vasicekB θ t T - 1) * r) * vasicekBondPrice θ μ s_r r t T :=
  (hasDerivAt_vasicekBondPrice_time hθ μ s_r r t T).deriv

/-- The Vasicek backward parabolic PDE operator from equation `(2.2)` of `arXiv:2203.05719v1`:
`Z_t + (1 / 2) s_r ^ 2 Z_rr + θ (μ - r) Z_r - r Z`. -/
noncomputable def vasicekPDE (θ μ s_r : ℝ) (Z : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun u ↦ Z r u) t +
    1 / 2 * s_r ^ 2 * deriv (deriv (fun x ↦ Z x t)) r +
    θ * (μ - r) * deriv (fun x ↦ Z x t) r -
    r * Z r t

/-- Definitional equation for `vasicekPDE`. -/
theorem vasicekPDE_def (θ μ s_r : ℝ) (Z : ℝ → ℝ → ℝ) (r t : ℝ) :
    vasicekPDE θ μ s_r Z r t =
      deriv (fun u ↦ Z r u) t +
        1 / 2 * s_r ^ 2 * deriv (deriv (fun x ↦ Z x t)) r +
        θ * (μ - r) * deriv (fun x ↦ Z x t) r -
        r * Z r t :=
  rfl

/-- **Vasicek Bond PDE (`arXiv:2203.05719v1`, eq. `(2.2)`)**: for every `θ ≠ 0`, the closed-form
bond price `Z(r, t; T) = vasicekBondPrice θ μ s_r r t T` satisfies `vasicekPDE θ μ s_r Z r t = 0`
identically on `ℝ × ℝ`. -/
theorem vasicekBondPrice_solves_pde {θ : ℝ} (hθ : θ ≠ 0) (μ s_r r t T : ℝ) :
    vasicekPDE θ μ s_r (fun x u ↦ vasicekBondPrice θ μ s_r x u T) r t = 0 := by
  rw [vasicekPDE_def, deriv_vasicekBondPrice_time hθ, deriv_deriv_vasicekBondPrice_rate,
    deriv_vasicekBondPrice_rate]
  ring

end Papers.arxiv_2203_05719
