module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhongyu Wang, Tiejun Lv, Jie Zeng, Wei Ni,
   "Placement and Resource Allocation of Wireless-Powered Multiantenna UAV for Energy-Efficient
   Multiuser NOMA", arXiv:2204.09350 (v1), https://arxiv.org/abs/2204.09350. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Univariate Logarithmic-Fractional Concavity, Tangent Minorizers, and Dual Fixed Points

Real-analytic calculus, elementary polynomial-logarithmic bounds, second-order concavity
thresholds, first-order logarithmic tangent minorizers, and projected dual fixed-point
equivalences supporting Theorem 1 (Appendix A), Section III-B SCA minorization, and Section III-C
projected dual updates (`arXiv:2204.09350v1`).

## Main declarations

* `Papers.arxiv_2204_09350.one_add_mul_log_one_add_le`,
  `Papers.arxiv_2204_09350.two_mul_one_add_sq_log_sub_le`: sharp polynomial upper bounds for
  $(1 + t) \log(1 + t)$ and $2 (1 + t)^2 \log(1 + t) - t (3 t + 2)$ on $0 \le t$.
* `Papers.arxiv_2204_09350.neg_log_one_add_ge`,
  `Papers.arxiv_2204_09350.neg_log_one_add_eq_iff`,
  `Papers.arxiv_2204_09350.neg_log2_one_add_ge`,
  `Papers.arxiv_2204_09350.neg_log2_one_add_eq_iff`: first-order tangent minorization for
  $-\log(1 + u)$ and $-\log_2(1 + u)$ on $u > -1$ with exact equality characterization.
* `Papers.arxiv_2204_09350.max_zero_sub_eq_self_iff`: projected dual gradient fixed-point
  equivalence $\max(0, \gamma - \psi s) = \gamma \iff 0 \le s \land \gamma s = 0$ for $\psi > 0$
  and $\gamma \ge 0$.
* `Papers.arxiv_2204_09350.logDivSubExp`, `Papers.arxiv_2204_09350.hasDerivAt_logDivSubExp`,
  `Papers.arxiv_2204_09350.hasDerivAt_deriv_logDivSubExp`,
  `Papers.arxiv_2204_09350.deriv2_logDivSubExp_eq`: penalized logarithmic-fractional utility
  $\log_2(1 + a x) / (x + c) - d e^{\kappa x}$ and exact first and second derivatives.
* `Papers.arxiv_2204_09350.deriv2_logDivSubExp_neg_of_cube_le`,
  `Papers.arxiv_2204_09350.strictConcaveOn_Icc_logDivSubExp`,
  `Papers.arxiv_2204_09350.logDivSubExp_sharpness_witness`,
  `Papers.arxiv_2204_09350.exists_not_concaveOn_logDivSubExp`: strict concavity on $[0, b]$
  under $a b^3 \le c^2$ and concrete sharpness counterexample when $a b^3 > c^2$.

## Source correspondence

* `IEEE_TWC_Final.tex` (`arXiv:2204.09350v1`):
  * Section III-A Theorem 1 & Appendix A (`ll. 512–533`, `ll. 1100–1118`, eqs. (24), (39)–(40)):
    `logDivSubExp`, `hasDerivAt_logDivSubExp`, `deriv2_logDivSubExp_eq`,
    `strictConcaveOn_Icc_logDivSubExp`, `logDivSubExp_sharpness_witness`.
  * Section III-B (`ll. 672–680`, eq. (30)): `neg_log_one_add_ge`, `neg_log2_one_add_ge`,
    `neg_log2_one_add_eq_iff`.
  * Section III-C (`ll. 797–803`, `multi1`–`multi4`): `max_zero_sub_eq_self_iff`.

## Formalization Notes

* **Theorem 1 (`l. 528`) & Appendix A (`ll. 1106–1110`)**: `logDivSubExp_sharpness_witness` shows
  that $\log_2(1 + a x) / (x + c) - e^{\kappa x}$ fails concavity on $[0, b]$ when the
  cubic-quadratic threshold $a b^3 \le c^2$ is violated.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2204_09350

private lemma hasDerivAt_linear (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
  simpa using ((hasDerivAt_id x).const_mul a).add_const b

private lemma hasDerivAt_log_linear {a b x : ℝ} (h : a * x + b ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ Real.log (a * t + b)) (a / (a * x + b)) x := by
  simpa [div_eq_mul_inv] using (hasDerivAt_linear a b x).log h

private lemma hasDerivAt_sq_linear (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (a * t + b) ^ 2) (2 * a * (a * x + b)) x := by
  have h : ∀ t : ℝ, (a * t + b) ^ 2 = (a * t + b) * (a * t + b) := fun t ↦ sq (a * t + b)
  simp_rw [h]
  exact ((hasDerivAt_linear a b x).mul (hasDerivAt_linear a b x)).congr_deriv (by ring)

private lemma hasDerivAt_const_mul_exp (d κ x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ d * Real.exp (κ * t)) (d * κ * Real.exp (κ * x)) x := by
  have h : HasDerivAt (fun t : ℝ ↦ κ * t) κ x := by simpa using hasDerivAt_linear κ 0 x
  exact (h.exp.const_mul d).congr_deriv (by ring)

section ElementaryInequalities

/-- Elementary logarithmic-quadratic upper bound `(1 + t) * log (1 + t) ≤ t + t ^ 2 / 2`
for `0 ≤ t`. -/
theorem one_add_mul_log_one_add_le {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) * Real.log (1 + t) ≤ t + t ^ 2 / 2 := by
  let φ : ℝ → ℝ := fun u ↦ u + u ^ 2 / 2 - (1 + u) * Real.log (1 + u)
  have hderiv : ∀ u ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt φ (u - Real.log (1 + u)) (interior (Set.Ici 0)) u := by
    intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    have hu1 : 1 + u ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x : ℝ ↦ x + x ^ 2 / 2) (1 + u) u :=
      ((hasDerivAt_id u).add ((hasDerivAt_pow 2 u).div_const 2)).congr_deriv (by simp)
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 u := by
      simpa [add_comm] using hasDerivAt_linear 1 1 u
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa [add_comm] using hasDerivAt_log_linear (by linarith : 1 * u + 1 ≠ 0)
    have h2 : HasDerivAt (fun x : ℝ ↦ (1 + x) * Real.log (1 + x)) (Real.log (1 + u) + 1) u := by
      refine (hlin.mul hlog).congr_deriv ?_
      field_simp
    exact (h1.sub h2).congr_deriv (by ring) |>.hasDerivWithinAt
  have hcont : ContinuousOn φ (Set.Ici 0) :=
    ContinuousOn.sub (by fun_prop)
      (ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) fun u hu ↦ by
        linarith [mem_Ici.mp hu]))
  have hnonneg : ∀ u ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ u - Real.log (1 + u) := by
    intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u)]
  have h0t : φ 0 ≤ φ t :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont hderiv hnonneg
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hφ0 : φ 0 = 0 := by simp [φ]
  dsimp only [φ] at h0t hφ0
  linarith

/-- Elementary logarithmic-cubic upper bound
`2 * (1 + t) ^ 2 * log (1 + t) - t * (3 * t + 2) ≤ t ^ 3` for `0 ≤ t`. -/
theorem two_mul_one_add_sq_log_sub_le {t : ℝ} (ht : 0 ≤ t) :
    2 * (1 + t) ^ 2 * Real.log (1 + t) - t * (3 * t + 2) ≤ t ^ 3 := by
  let ψ : ℝ → ℝ := fun u ↦ u ^ 3 + u * (3 * u + 2) - 2 * (1 + u) ^ 2 * Real.log (1 + u)
  have hderiv : ∀ u ∈ interior (Set.Ici (0 : ℝ)),
      HasDerivWithinAt ψ (3 * u ^ 2 + 4 * u - 4 * ((1 + u) * Real.log (1 + u)))
        (interior (Set.Ici 0)) u := by
    intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    have hu1 : 1 + u ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 3 + x * (3 * x + 2)) (3 * u ^ 2 + 6 * u + 2) u :=
      ((hasDerivAt_pow 3 u).add ((hasDerivAt_id u).mul (hasDerivAt_linear 3 2 u))).congr_deriv
        (by simp; ring)
    have hsq : HasDerivAt (fun x : ℝ ↦ 2 * (1 + x) ^ 2) (4 * (1 + u)) u := by
      have h := (hasDerivAt_sq_linear 1 1 u).const_mul 2
      exact (h.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by ring)).congr_deriv (by ring)
    have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa [add_comm] using hasDerivAt_log_linear (by linarith : 1 * u + 1 ≠ 0)
    refine (h1.sub (hsq.mul hlog)).congr_deriv ?_ |>.hasDerivWithinAt
    field_simp
    ring
  have hcont : ContinuousOn ψ (Set.Ici 0) :=
    ContinuousOn.sub (by fun_prop)
      (ContinuousOn.mul (by fun_prop) (ContinuousOn.log (by fun_prop) fun u hu ↦ by
        linarith [mem_Ici.mp hu]))
  have hnonneg : ∀ u ∈ interior (Set.Ici (0 : ℝ)),
      0 ≤ 3 * u ^ 2 + 4 * u - 4 * ((1 + u) * Real.log (1 + u)) := by
    intro u hu
    rw [interior_Ici, mem_Ioi] at hu
    nlinarith [one_add_mul_log_one_add_le hu.le, sq_nonneg u]
  have h0t : ψ 0 ≤ ψ t :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont hderiv hnonneg
      (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  dsimp only [ψ] at h0t hψ0
  linarith

private lemma log_one_add_sub_eq {u u₀ : ℝ} (hu : -1 < u) (hu₀ : -1 < u₀) :
    Real.log (1 + u) - Real.log (1 + u₀) = Real.log ((1 + u) / (1 + u₀)) ∧
      (1 + u) / (1 + u₀) - 1 = (u - u₀) / (1 + u₀) ∧ 0 < (1 + u) / (1 + u₀) := by
  have hu1 : 0 < 1 + u := by linarith
  have hu₀1 : 0 < 1 + u₀ := by linarith
  have hne : 1 + u₀ ≠ 0 := hu₀1.ne'
  exact ⟨(Real.log_div hu1.ne' hne).symm, by field_simp; ring, div_pos hu1 hu₀1⟩

/-- First-order tangent minorization for `-log (1 + u)` around `u₀`: for `-1 < u` and `-1 < u₀`,
`-Real.log (1 + u) ≥ -Real.log (1 + u₀) - (u - u₀) / (1 + u₀)`. -/
theorem neg_log_one_add_ge {u u₀ : ℝ} (hu : -1 < u) (hu₀ : -1 < u₀) :
    -Real.log (1 + u) ≥ -Real.log (1 + u₀) - (u - u₀) / (1 + u₀) := by
  obtain ⟨hlog, hdiv, hpos⟩ := log_one_add_sub_eq hu hu₀
  linarith [Real.log_le_sub_one_of_pos hpos]

/-- Equality holds in `Papers.arxiv_2204_09350.neg_log_one_add_ge` if and only if `u = u₀`. -/
theorem neg_log_one_add_eq_iff {u u₀ : ℝ} (hu : -1 < u) (hu₀ : -1 < u₀) :
    -Real.log (1 + u) = -Real.log (1 + u₀) - (u - u₀) / (1 + u₀) ↔ u = u₀ := by
  constructor
  · intro heq
    by_contra hne
    have hqne : (1 + u) / (1 + u₀) ≠ 1 := fun h1 ↦
      hne (by linarith [(div_eq_one_iff_eq (by linarith : 1 + u₀ ≠ 0)).mp h1])
    obtain ⟨hlog, hdiv, hpos⟩ := log_one_add_sub_eq hu hu₀
    linarith [Real.log_lt_sub_one_of_pos hpos hqne]
  · rintro rfl
    simp

/-- Base-2 logarithmic tangent minorization: for `-1 < u` and `-1 < u₀`,
`-Real.log (1 + u) / Real.log 2 ≥
  -Real.log (1 + u₀) / Real.log 2 - (u - u₀) / (Real.log 2 * (1 + u₀))`. -/
theorem neg_log2_one_add_ge {u u₀ : ℝ} (hu : -1 < u) (hu₀ : -1 < u₀) :
    -Real.log (1 + u) / Real.log 2 ≥
      -Real.log (1 + u₀) / Real.log 2 - (u - u₀) / (Real.log 2 * (1 + u₀)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h := div_le_div_of_nonneg_right (neg_log_one_add_ge hu hu₀) hlog2.le
  have hu₀1 : 1 + u₀ ≠ 0 := by linarith
  have hlog2ne : Real.log 2 ≠ 0 := hlog2.ne'
  rwa [show (-Real.log (1 + u₀) - (u - u₀) / (1 + u₀)) / Real.log 2 =
    -Real.log (1 + u₀) / Real.log 2 - (u - u₀) / (Real.log 2 * (1 + u₀)) by field_simp] at h

/-- Equality holds in `Papers.arxiv_2204_09350.neg_log2_one_add_ge` if and only if `u = u₀`. -/
theorem neg_log2_one_add_eq_iff {u u₀ : ℝ} (hu : -1 < u) (hu₀ : -1 < u₀) :
    -Real.log (1 + u) / Real.log 2 =
      -Real.log (1 + u₀) / Real.log 2 - (u - u₀) / (Real.log 2 * (1 + u₀)) ↔ u = u₀ := by
  have hlog2ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hu₀1 : 1 + u₀ ≠ 0 := by linarith
  rw [show -Real.log (1 + u₀) / Real.log 2 - (u - u₀) / (Real.log 2 * (1 + u₀)) =
    (-Real.log (1 + u₀) - (u - u₀) / (1 + u₀)) / Real.log 2 by field_simp,
    div_left_inj₀ hlog2ne, neg_log_one_add_eq_iff hu hu₀]

/-- Projected dual gradient fixed-point equivalence: for step size `ψ > 0` and multiplier
`γ ≥ 0`, `max 0 (γ - ψ * s) = γ` holds if and only if `0 ≤ s` and `γ * s = 0`. -/
theorem max_zero_sub_eq_self_iff {ψ γ s : ℝ} (hψ : 0 < ψ) (hγ : 0 ≤ γ) :
    max 0 (γ - ψ * s) = γ ↔ 0 ≤ s ∧ γ * s = 0 := by
  constructor
  · intro h
    have hle : γ - ψ * s ≤ γ := (le_max_right 0 (γ - ψ * s)).trans_eq h
    refine ⟨nonneg_of_mul_nonneg_right (by linarith) hψ, ?_⟩
    rcases le_total (γ - ψ * s) 0 with hneg | hpos
    · rw [max_eq_left hneg] at h
      simp [← h]
    · rw [max_eq_right hpos] at h
      rcases mul_eq_zero.mp (by linarith : ψ * s = 0) with hψ0 | hs0
      · exact absurd hψ0 hψ.ne'
      · simp [hs0]
  · rintro ⟨hs, hgs⟩
    rcases mul_eq_zero.mp hgs with rfl | rfl
    · simp [mul_nonneg hψ.le hs]
    · simp [hγ]

end ElementaryInequalities

section UnivariateLogFractional

/-- One-variable logarithmic-fractional utility penalized by an exponential term,
`log (1 + a * x) / (log 2 * (x + c)) - d * exp (κ * x)`. -/
noncomputable def logDivSubExp (a c d κ x : ℝ) : ℝ :=
  Real.log (1 + a * x) / (Real.log 2 * (x + c)) - d * Real.exp (κ * x)

/-- Definitional equation for `Papers.arxiv_2204_09350.logDivSubExp`. -/
theorem logDivSubExp_def (a c d κ x : ℝ) :
    logDivSubExp a c d κ x =
      Real.log (1 + a * x) / (Real.log 2 * (x + c)) - d * Real.exp (κ * x) :=
  rfl

@[simp, grind =]
theorem logDivSubExp_apply (a c d κ x : ℝ) :
    logDivSubExp a c d κ x =
      Real.log (1 + a * x) / (Real.log 2 * (x + c)) - d * Real.exp (κ * x) :=
  rfl

private lemma hasDerivAt_logDivSubExp_of_pos {a c d κ x : ℝ}
    (ha1 : 0 < 1 + a * x) (hc1 : x + c ≠ 0) :
    HasDerivAt (logDivSubExp a c d κ)
      ((a * (x + c) - (1 + a * x) * Real.log (1 + a * x)) /
        (Real.log 2 * (1 + a * x) * (x + c) ^ 2) - d * κ * Real.exp (κ * x)) x := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + a * t)) (a / (1 + a * x)) x := by
    simpa [add_comm] using hasDerivAt_log_linear (by linarith : a * x + 1 ≠ 0)
  have hden : HasDerivAt (fun t : ℝ ↦ Real.log 2 * (t + c)) (Real.log 2) x := by
    simpa [mul_add] using hasDerivAt_linear (Real.log 2) (Real.log 2 * c) x
  have hfrac : HasDerivAt (fun t : ℝ ↦ Real.log (1 + a * t) / (Real.log 2 * (t + c)))
      ((a * (x + c) - (1 + a * x) * Real.log (1 + a * x)) /
        (Real.log 2 * (1 + a * x) * (x + c) ^ 2)) x := by
    refine (hlog.div hden (mul_ne_zero hlog2 hc1)).congr_deriv ?_
    have ha1' : 1 + a * x ≠ 0 := ha1.ne'
    field_simp
  exact hfrac.sub (hasDerivAt_const_mul_exp d κ x)

/-- Exact first derivative of `logDivSubExp a c d κ` at `x ≥ 0` for `a > 0` and `c > 0`. -/
theorem hasDerivAt_logDivSubExp {a c : ℝ} (d κ : ℝ) {x : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hx : 0 ≤ x) :
    HasDerivAt (logDivSubExp a c d κ)
      ((a * (x + c) - (1 + a * x) * Real.log (1 + a * x)) /
        (Real.log 2 * (1 + a * x) * (x + c) ^ 2) - d * κ * Real.exp (κ * x)) x :=
  hasDerivAt_logDivSubExp_of_pos (by positivity) (by positivity)

/-- Exact second derivative (`HasDerivAt (deriv (logDivSubExp a c d κ))`) at `x ≥ 0` for `a > 0`
and `c > 0`. -/
theorem hasDerivAt_deriv_logDivSubExp {a c : ℝ} (d κ : ℝ) {x : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hx : 0 ≤ x) :
    HasDerivAt (deriv (logDivSubExp a c d κ))
      ((2 * (1 + a * x) ^ 2 * Real.log (1 + a * x) -
        a ^ 2 * (x + c) ^ 2 - 2 * a * (1 + a * x) * (x + c)) /
        (Real.log 2 * (1 + a * x) ^ 2 * (x + c) ^ 3) - d * κ ^ 2 * Real.exp (κ * x)) x := by
  let g : ℝ → ℝ := fun t ↦
    (a * (t + c) - (1 + a * t) * Real.log (1 + a * t)) /
      (Real.log 2 * (1 + a * t) * (t + c) ^ 2) - d * κ * Real.exp (κ * t)
  have hU_open : IsOpen {t : ℝ | 0 < 1 + a * t ∧ 0 < t + c} :=
    (isOpen_lt (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)) (by fun_prop)).inter
      (isOpen_lt (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ)) (by fun_prop))
  have hev : deriv (logDivSubExp a c d κ) =ᶠ[nhds x] g := by
    refine Filter.eventuallyEq_of_mem (hU_open.mem_nhds ⟨by positivity, by positivity⟩)
      fun t ht ↦ (hasDerivAt_logDivSubExp_of_pos ht.1 ht.2.ne').deriv
  have ha1 : 0 < 1 + a * x := by positivity
  have hc1 : 0 < x + c := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hN : HasDerivAt (fun t : ℝ ↦ a * (t + c) - (1 + a * t) * Real.log (1 + a * t))
      (-a * Real.log (1 + a * x)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ a * (t + c)) a x := by
      simpa [mul_add] using hasDerivAt_linear a (a * c) x
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 + a * t) a x := by
      simpa [add_comm] using hasDerivAt_linear a 1 x
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + a * t)) (a / (1 + a * x)) x := by
      simpa [add_comm] using hasDerivAt_log_linear (by linarith : a * x + 1 ≠ 0)
    refine (h1.sub (hlin.mul hlog)).congr_deriv ?_
    have ha1' : 1 + a * x ≠ 0 := ha1.ne'
    field_simp
    ring
  have hD : HasDerivAt (fun t : ℝ ↦ Real.log 2 * (1 + a * t) * (t + c) ^ 2)
      (Real.log 2 * (a * (x + c) ^ 2 + (1 + a * x) * (2 * (x + c)))) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.log 2 * (1 + a * t)) (Real.log 2 * a) x :=
      (hasDerivAt_linear (Real.log 2 * a) (Real.log 2) x).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ (t + c) ^ 2) (2 * (x + c)) x :=
      ((hasDerivAt_sq_linear 1 c x).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ by ring)).congr_deriv (by ring)
    exact (h1.mul h2).congr_deriv (by ring)
  have hD_ne : Real.log 2 * (1 + a * x) * (x + c) ^ 2 ≠ 0 := by positivity
  have hexp : HasDerivAt (fun t : ℝ ↦ d * κ * Real.exp (κ * t))
      (d * κ ^ 2 * Real.exp (κ * x)) x :=
    (hasDerivAt_const_mul_exp (d * κ) κ x).congr_deriv (by ring)
  refine ((hN.div hD hD_ne).sub hexp).congr_deriv ?_ |>.congr_of_eventuallyEq hev
  have ha1' : 1 + a * x ≠ 0 := ha1.ne'
  have hc1' : x + c ≠ 0 := hc1.ne'
  have hlog2' : Real.log 2 ≠ 0 := hlog2.ne'
  field_simp
  ring

/-- Closed-form expression for the second derivative `deriv^[2] (logDivSubExp a c d κ) x` for
`a > 0`, `c > 0`, and `x ≥ 0`. -/
theorem deriv2_logDivSubExp_eq {a c : ℝ} (d κ : ℝ) {x : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hx : 0 ≤ x) :
    deriv^[2] (logDivSubExp a c d κ) x =
      (2 * (1 + a * x) ^ 2 * Real.log (1 + a * x) -
        a ^ 2 * (x + c) ^ 2 - 2 * a * (1 + a * x) * (x + c)) /
        (Real.log 2 * (1 + a * x) ^ 2 * (x + c) ^ 3) - d * κ ^ 2 * Real.exp (κ * x) :=
  (hasDerivAt_deriv_logDivSubExp d κ ha hc hx).deriv

private lemma cube_le_of_mul_cube_le {a b c : ℝ} (ha : 0 < a)
    (hcube : (a * b) ^ 3 ≤ (a * c) ^ 2) : a * b ^ 3 ≤ c ^ 2 := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  nlinarith [show (a * b) ^ 3 = a ^ 2 * (a * b ^ 3) by ring,
    show (a * c) ^ 2 = a ^ 2 * c ^ 2 by ring]

/-- Second-derivative negativity for `logDivSubExp` on `[0, b]` under the sharp
cubic-quadratic condition `a * b ^ 3 ≤ c ^ 2`. -/
theorem deriv2_logDivSubExp_neg_of_cube_le {a c d κ b x : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 ≤ d)
    (hcube : a * b ^ 3 ≤ c ^ 2) (hx : x ∈ Set.Icc 0 b) :
    deriv^[2] (logDivSubExp a c d κ) x < 0 := by
  have hx0 : 0 ≤ x := hx.1
  have hxb : x ≤ b := hx.2
  rw [deriv2_logDivSubExp_eq d κ ha hc hx0]
  have hpoly : 2 * (1 + a * x) ^ 2 * Real.log (1 + a * x) - (a * x) * (3 * (a * x) + 2) ≤
      (a * x) ^ 3 :=
    two_mul_one_add_sq_log_sub_le (mul_nonneg ha.le hx0)
  have hcube_x : (a * x) ^ 3 ≤ a ^ 2 * c ^ 2 := by
    calc (a * x) ^ 3 = a ^ 2 * (a * x ^ 3) := by ring
      _ ≤ a ^ 2 * (a * b ^ 3) := by gcongr
      _ ≤ a ^ 2 * c ^ 2 := by gcongr
  have hid : 2 * (1 + a * x) ^ 2 * Real.log (1 + a * x) -
      a ^ 2 * (x + c) ^ 2 - 2 * a * (1 + a * x) * (x + c) =
      (2 * (1 + a * x) ^ 2 * Real.log (1 + a * x) - (a * x) * (3 * (a * x) + 2)) -
        a ^ 2 * c ^ 2 - 2 * a * c * (2 * (a * x) + 1) := by
    ring
  have hnum_neg : 2 * (1 + a * x) ^ 2 * Real.log (1 + a * x) -
      a ^ 2 * (x + c) ^ 2 - 2 * a * (1 + a * x) * (x + c) < 0 := by
    have hpos : 0 < 2 * a * c * (2 * (a * x) + 1) := by positivity
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hden_pos : 0 < Real.log 2 * (1 + a * x) ^ 2 * (x + c) ^ 3 := by positivity
  have hexp_nonneg : 0 ≤ d * κ ^ 2 * Real.exp (κ * x) := by positivity
  linarith [div_neg_of_neg_of_pos hnum_neg hden_pos]

/-- Second-derivative negativity for `logDivSubExp` on `[0, b]` under
`(a * b) ^ 3 ≤ (a * c) ^ 2`. -/
theorem deriv2_logDivSubExp_neg_of_mul_cube_le {a c d κ b x : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 ≤ d)
    (hcube : (a * b) ^ 3 ≤ (a * c) ^ 2) (hx : x ∈ Set.Icc 0 b) :
    deriv^[2] (logDivSubExp a c d κ) x < 0 :=
  deriv2_logDivSubExp_neg_of_cube_le ha hc hd (cube_le_of_mul_cube_le ha hcube) hx

/-- Strict concavity of `logDivSubExp a c d κ` on `Set.Icc 0 b` for `a > 0`, `c > 0`, `d ≥ 0`
under the sharp cubic-quadratic condition `a * b ^ 3 ≤ c ^ 2`. -/
theorem strictConcaveOn_Icc_logDivSubExp {a c d κ b : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 ≤ d)
    (hcube : a * b ^ 3 ≤ c ^ 2) :
    StrictConcaveOn ℝ (Set.Icc 0 b) (logDivSubExp a c d κ) :=
  strictConcaveOn_of_deriv2_neg' (convex_Icc 0 b)
    (fun x hx ↦ (hasDerivAt_logDivSubExp d κ ha hc (x := x) hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ deriv2_logDivSubExp_neg_of_cube_le ha hc hd hcube (x := x) hx)

/-- Strict concavity of `logDivSubExp a c d κ` on `Set.Icc 0 b` under
`(a * b) ^ 3 ≤ (a * c) ^ 2`. -/
theorem strictConcaveOn_Icc_logDivSubExp_of_mul_cube_le {a c d κ b : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hd : 0 ≤ d)
    (hcube : (a * b) ^ 3 ≤ (a * c) ^ 2) :
    StrictConcaveOn ℝ (Set.Icc 0 b) (logDivSubExp a c d κ) :=
  strictConcaveOn_Icc_logDivSubExp ha hc hd (cube_le_of_mul_cube_le ha hcube)

end UnivariateLogFractional

section SharpnessWitnesses

/-- Positive strict concavity witness: `logDivSubExp 2 2 1 (1 / 2)` satisfies the cubic-quadratic
condition `2 * 1 ^ 3 ≤ 2 ^ 2` and is strictly concave on `[0, 1]`. -/
theorem strictConcaveOn_Icc_logDivSubExp_witness :
    StrictConcaveOn ℝ (Set.Icc 0 1) (logDivSubExp 2 2 1 (1 / 2)) :=
  strictConcaveOn_Icc_logDivSubExp (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma mul_log_two_lt_log {n k : ℕ} (h : 2 ^ n < k) :
    (n : ℝ) * Real.log 2 < Real.log k := by
  rw [← Real.log_pow]
  exact Real.log_lt_log (by positivity) (by exact_mod_cast h)

private lemma exp_div_40_le (m : ℝ) (hm1 : m < 40) :
    Real.exp (m / 40) ≤ 40 / (40 - m) := by
  have h1 : (40 - m) / 40 ≤ (Real.exp (m / 40))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(m / 40))]
  have h2 := inv_anti₀ (by linarith : (0 : ℝ) < (40 - m) / 40) h1
  rw [inv_inv] at h2
  have h3 : ((40 - m) / 40)⁻¹ = 40 / (40 - m) := by
    have hne : 40 - m ≠ 0 := by linarith
    field_simp
  linarith

/-- Concrete sharpness witness at `(a, c, d, κ) = (100, 1 / 5, 1, 1 / 20)` on `[0, 2]`:
the cubic-quadratic condition `a * b ^ 3 ≤ c ^ 2` fails (`100 * 2 ^ 3 > (1 / 5) ^ 2`), the
second derivative at `x = 1` is strictly positive, midpoint concavity fails on `[0, 2]` at
`x₁ = 1 / 2` and `x₂ = 3 / 2`, and `logDivSubExp 100 (1 / 5) 1 (1 / 20)` is not concave on
`[0, 2]`. -/
theorem logDivSubExp_sharpness_witness :
    0 < deriv^[2] (logDivSubExp 100 (1 / 5) 1 (1 / 20)) 1 ∧
      logDivSubExp 100 (1 / 5) 1 (1 / 20) 1 <
        (1 / 2 : ℝ) * logDivSubExp 100 (1 / 5) 1 (1 / 20) (1 / 2) +
          (1 / 2 : ℝ) * logDivSubExp 100 (1 / 5) 1 (1 / 20) (3 / 2) ∧
      ¬ ConcaveOn ℝ (Set.Icc 0 2) (logDivSubExp 100 (1 / 5) 1 (1 / 20)) := by
  let f := logDivSubExp 100 (1 / 5) 1 (1 / 20)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have hexp1_lt : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hd2_pos : 0 < deriv^[2] f 1 := by
    rw [show f = logDivSubExp 100 (1 / 5) 1 (1 / 20) from rfl,
      deriv2_logDivSubExp_eq (1 : ℝ) (1 / 20) (by norm_num) (by norm_num) zero_le_one]
    have hlog101 : 4 < Real.log 101 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by
      calc Real.exp 4 = (Real.exp 1) ^ 4 := by simpa using Real.exp_nat_mul 1 4
        _ < 3 ^ 4 := pow_lt_pow_left₀ hexp1_lt (Real.exp_pos 1).le (by norm_num)
        _ < 101 := by norm_num)
    rw [show (1 : ℝ) + 100 * 1 = 101 by norm_num]
    have hden_pos : 0 < Real.log 2 * 101 ^ 2 * (1 + 1 / 5) ^ 3 := by positivity
    have hfrac : (42968 : ℝ) / 18000 < (2 * 101 ^ 2 * Real.log 101 -
        100 ^ 2 * (1 + 1 / 5) ^ 2 - 2 * 100 * 101 * (1 + 1 / 5)) /
        (Real.log 2 * 101 ^ 2 * (1 + 1 / 5) ^ 3) :=
      lt_trans (div_lt_div_of_pos_left (by norm_num) hden_pos (by linarith))
        (div_lt_div_of_pos_right (by linarith) hden_pos)
    linarith [Real.exp_le_exp.mpr (by norm_num : (1 / 20 : ℝ) * 1 ≤ 1)]
  have hmid : f 1 < (1 / 2 : ℝ) * f (1 / 2) + (1 / 2 : ℝ) * f (3 / 2) := by
    simp only [f, logDivSubExp_apply]
    have hlog51 : 5 * Real.log 2 < Real.log 51 := by
      simpa using mul_log_two_lt_log (by decide : 2 ^ 5 < 51)
    have hlog151 : 7 * Real.log 2 < Real.log 151 := by
      simpa using mul_log_two_lt_log (by decide : 2 ^ 7 < 151)
    have hlog101 : 3 * Real.log 101 < 20 * Real.log 2 := by
      rw [show (3 : ℝ) * Real.log 101 = Real.log ((101 : ℝ) ^ 3) by rw [Real.log_pow]; norm_num,
        show (20 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 20) by rw [Real.log_pow]; norm_num]
      exact Real.log_lt_log (by positivity) (by norm_num)
    have hq1 : (50 : ℝ) / 7 < Real.log 51 / (Real.log 2 * (7 / 10)) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have hq2 : (70 : ℝ) / 17 < Real.log 151 / (Real.log 2 * (17 / 10)) := by
      rw [lt_div_iff₀ (by positivity)]; linarith
    have hq3 : Real.log 101 / (Real.log 2 * (6 / 5)) < 50 / 9 := by
      rw [div_lt_iff₀ (by positivity)]; linarith
    have hexp1 : (21 : ℝ) / 20 ≤ Real.exp (1 / 20) := by
      linarith [Real.add_one_le_exp (1 / 20 : ℝ)]
    have hexp2 : Real.exp (1 / 40) ≤ 40 / 39 := by
      simpa [show (40 : ℝ) - 1 = 39 by norm_num] using exp_div_40_le 1 (by norm_num)
    have hexp3 : Real.exp (3 / 40) ≤ 40 / 37 := by
      simpa [show (40 : ℝ) - 3 = 37 by norm_num] using exp_div_40_le 3 (by norm_num)
    norm_num at *
    linarith
  refine ⟨hd2_pos, hmid, fun hconc ↦ ?_⟩
  have hmem1 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hmem2 : (3 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  have hineq := hconc.2 hmem1 hmem2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul] at hineq
  rw [show (1 / 2 : ℝ) * (1 / 2) + (1 / 2 : ℝ) * (3 / 2) = 1 by norm_num] at hineq
  linarith

/-- Existence of positive parameters violating `a * b ^ 3 ≤ c ^ 2` for which
`logDivSubExp a c d κ` has strictly positive second derivative at `x = 1`, violates midpoint
concavity on `[0, b]`, and fails to be concave on `[0, b]`. -/
theorem exists_not_concaveOn_logDivSubExp :
    ∃ (a c d κ b : ℝ), 0 < a ∧ 0 < c ∧ 0 ≤ d ∧ 0 ≤ κ ∧ 0 < b ∧
      0 < deriv^[2] (logDivSubExp a c d κ) 1 ∧
      (∃ x₁ ∈ Set.Icc 0 b, ∃ x₂ ∈ Set.Icc 0 b,
        logDivSubExp a c d κ ((1 / 2 : ℝ) * x₁ + (1 / 2 : ℝ) * x₂) <
          (1 / 2 : ℝ) * logDivSubExp a c d κ x₁ +
            (1 / 2 : ℝ) * logDivSubExp a c d κ x₂) ∧
      ¬ ConcaveOn ℝ (Set.Icc 0 b) (logDivSubExp a c d κ) := by
  obtain ⟨hd2, hmid, hnot⟩ := logDivSubExp_sharpness_witness
  refine ⟨100, 1 / 5, 1, 1 / 20, 2, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hd2, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 3 / 2, ⟨by norm_num, by norm_num⟩,
      by rwa [show (1 / 2 : ℝ) * (1 / 2) + (1 / 2 : ℝ) * (3 / 2) = 1 by norm_num]⟩, hnot⟩

end SharpnessWitnesses

end Papers.arxiv_2204_09350

end
