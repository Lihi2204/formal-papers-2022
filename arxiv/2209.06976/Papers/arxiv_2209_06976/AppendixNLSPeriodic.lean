module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Avinash Khare, Avadh Saxena, "Nonlocal
   Superposed Solutions II: Coupled Nonlinear Equations", arXiv:2209.06976 (v1),
   https://arxiv.org/abs/2209.06976. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_06976.Defs
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.QuarterPeriod
public import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.ImaginaryTransformExt

import Papers.arxiv_2209_06976.EllipticCalculus
import Papers.arxiv_2209_06976.AppendixNLSBreathers
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Degeneration

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: Complex PT-Invariant and Superposed Periodic Solutions V–XIV

Formalizes Solutions V–XIV (`(3.8)`–`(3.29)`) of Appendix A of Khare–Saxena
(`arXiv:2209.06976v1`, `main.tex`, `m = k ^ 2`) under standard Lean axioms:
uncoupled solutions, proportional lifts `v = α u`, `k → 1⁻` hyperbolic limits
(V, VI → VII and VIII, IX → X), `QuarterPeriod` real-shift superpositions, pointwise
complex-shift superposition identities at `Δ = K(k) + i K'(k) / 2` for `(3.19)` and
`(3.23)`, and real non-vacuity witnesses.

## Formalization Notes

* Eqs. `(3.9)`, `(3.11)`, `(3.13)` (V–X): print `A = β / (2 g)` instead of `2 g A² = β²`.
* Eqs. `(3.18)`, `(3.22)` (XI–XII): omit factor `2` in `|g| A²` (`4` vs `8`).
* Eqs. `(3.19)`, `(3.23)`: print `m / (2 |g|)` and `m / |g|` instead of `2 m / |g|` under the
  square root; `appendixASolutionXI_complexShift_superposition` and
  `appendixASolutionXII_complexShift_superposition` prove the exact pointwise identities on
  `JacobiElliptic.complexSn` at `Δ = K(k) + i K'(k) / 2` and `B = k / (1 - k)`, while
  `appendixASolution{XI,XII}_superposition` prove the general real-shift `Real.jacobiShiftParam`
  identities.
* Eq. `(3.25)` (XIII): omits `|g|` on the LHS and prints `2` vs `8`
  (`|g| A² = 8 (1 - √(1 - m))² β² / √(1 - m)`); `(3.28)` (XIV) omits `g` on the LHS and
  factor `2` (`g A² = 8 β² / √(1 - m)`); `(3.26)` prints `√(1 / (2 |g|))` vs `√(2 / |g|)`,
  and `(3.29)` omits factor `2` under `√(...)`.
-/

public section

namespace Papers.arxiv_2209_06976

open Real Filter Topology TauCeti.Real

/-! ### Complex PT-invariant helper and Solutions V–X (`(3.8)`–`(3.16)`) -/

private lemma hasDerivAt_cexp_i_mul (ω t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)))
      (Complex.I * (ω : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ Complex.I * (ω : ℂ) * (τ : ℂ)) (Complex.I * (ω : ℂ) * 1) t :=
    (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (ω : ℂ))
  simpa [mul_comm, mul_left_comm, mul_assoc] using h1.cexp

private lemma cexp_i_mul_star (ω t : ℝ) :
    Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
      starRingEnd ℂ (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) = 1 := by
  rw [← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
  have hz : Complex.I * (ω : ℂ) * (t : ℂ) + -Complex.I * (ω : ℂ) * (t : ℂ) = 0 := by ring
  rw [hz, Complex.exp_zero]

private lemma ofReal_add_I_mul_deriv {f h : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hh : Differentiable ℝ h) :
    Differentiable ℝ (fun ξ : ℝ ↦ (f ξ : ℂ) + Complex.I * (h ξ : ℂ)) ∧
      deriv (fun ξ : ℝ ↦ (f ξ : ℂ) + Complex.I * (h ξ : ℂ)) =
        fun ξ : ℝ ↦ ((deriv f ξ : ℝ) : ℂ) + Complex.I * ((deriv h ξ : ℝ) : ℂ) :=
  ⟨fun ξ ↦ (Complex.ofRealCLM.differentiableAt.comp ξ (hf ξ)).add
      ((Complex.ofRealCLM.differentiableAt.comp ξ (hh ξ)).const_mul Complex.I),
    funext fun ξ ↦ (((hf ξ).hasDerivAt.ofReal_comp).add
      (((hh ξ).hasDerivAt.ofReal_comp).const_mul Complex.I)).deriv⟩

private lemma pt_standing_differentiable {f h : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf1 : Differentiable ℝ (deriv f))
    (hh : Differentiable ℝ h) (hh1 : Differentiable ℝ (deriv h)) (ω : ℝ) :
    let u : ℝ → ℝ → ℂ := fun x t ↦
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * ((f x : ℂ) + Complex.I * (h x : ℂ))
    (∀ x : ℝ, Differentiable ℝ (u x)) ∧ (∀ t : ℝ, Differentiable ℝ (fun ξ ↦ u ξ t)) ∧
      (∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ u ξ t))) := by
  dsimp only; obtain ⟨hw, hdw⟩ := ofReal_add_I_mul_deriv hf hh
  refine ⟨fun x t ↦ ((hasDerivAt_cexp_i_mul ω t).mul_const _).differentiableAt,
    fun t x ↦ (hw x).const_mul _, fun t ↦ ?_⟩
  rw [show deriv (fun ξ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
      ((f ξ : ℂ) + Complex.I * (h ξ : ℂ))) = fun ξ ↦
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((deriv f ξ : ℝ) : ℂ) + Complex.I * ((deriv h ξ : ℝ) : ℂ)) from
    funext fun ξ ↦ by rw [deriv_const_mul _ (hw ξ), hdw]]
  exact fun x ↦ ((ofReal_add_I_mul_deriv hf1 hh1).1 x).const_mul _

private lemma isUncoupledNonlocalNLS_of_pt_standing {g ω : ℝ} {f h : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf1 : Differentiable ℝ (deriv f))
    (hh : Differentiable ℝ h) (hh1 : Differentiable ℝ (deriv h))
    (hf_even : ∀ x : ℝ, f (-x) = f x) (hh_odd : ∀ x : ℝ, h (-x) = -h x)
    (hode_f : ∀ x : ℝ, deriv (deriv f) x = ω * f x - g * (f x ^ 3 - 3 * f x * h x ^ 2))
    (hode_h : ∀ x : ℝ, deriv (deriv h) x = ω * h x - g * (3 * f x ^ 2 * h x - h x ^ 3)) :
    IsUncoupledNonlocalNLS g
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((f x : ℂ) + Complex.I * (h x : ℂ))) where
  u_diff_t := (pt_standing_differentiable hf hf1 hh hh1 ω).1
  u_diff_x := (pt_standing_differentiable hf hf1 hh hh1 ω).2.1
  u_diff_xx := (pt_standing_differentiable hf hf1 hh hh1 ω).2.2
  pde := by
    intro x t
    set e : ℂ := Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
    set w : ℂ := (f x : ℂ) + Complex.I * (h x : ℂ)
    obtain ⟨hw_diff, hdw⟩ := ofReal_add_I_mul_deriv hf hh
    obtain ⟨hdw2, hdw2_deriv⟩ := ofReal_add_I_mul_deriv hf1 hh1
    have ht : deriv (fun τ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * w) t =
        Complex.I * (ω : ℂ) * e * w := ((hasDerivAt_cexp_i_mul ω t).mul_const w).deriv
    have hxx : deriv (deriv (fun ξ ↦ e * ((f ξ : ℂ) + Complex.I * (h ξ : ℂ)))) x =
        e * (((deriv (deriv f) x : ℝ) : ℂ) + Complex.I * ((deriv (deriv h) x : ℝ) : ℂ)) := by
      rw [show deriv (fun ξ ↦ e * ((f ξ : ℂ) + Complex.I * (h ξ : ℂ))) =
          fun ξ ↦ e * (((deriv f ξ : ℝ) : ℂ) + Complex.I * ((deriv h ξ : ℝ) : ℂ)) from
        funext fun ξ ↦ by rw [deriv_const_mul e (hw_diff ξ), hdw]]
      rw [deriv_const_mul e (hdw2 x), congrFun hdw2_deriv x]
    have he : e * starRingEnd ℂ e = 1 := cexp_i_mul_star ω t
    have hpt : star ((f (-x) : ℂ) + Complex.I * (h (-x) : ℂ)) = w := by
      rw [hf_even x, hh_odd x]; simp only [w, Complex.star_def, map_add, map_mul, map_neg,
        Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
    rw [ht, hxx, congrArg (fun r : ℝ ↦ (r : ℂ)) (hode_f x),
      congrArg (fun r : ℝ ↦ (r : ℂ)) (hode_h x)]
    simp only [star_mul, hpt, w, Complex.star_def, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    have hI : Complex.I * (Complex.I * (ω : ℂ) * e * w) = -(ω : ℂ) * e * w := by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, Complex.I_mul_I]; ring
    have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
    rw [hI]; linear_combination ((g : ℂ) * e * w ^ 3) * he +
      ((g : ℂ) * e * (3 * (f x : ℂ) * (h x : ℂ) ^ 2)) * Complex.I_sq +
      ((g : ℂ) * e * (h x : ℂ) ^ 3) * hI3

private lemma isUncoupledNonlocalNLS_const_mul_unit {g : ℝ} {c : ℂ} (hc : c * star c = 1)
    {w : ℝ → ℝ → ℂ} (hw_t : ∀ x : ℝ, Differentiable ℝ (w x))
    (hw_x : ∀ t : ℝ, Differentiable ℝ (fun ξ ↦ w ξ t))
    (hw_xx : ∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ w ξ t)))
    (hw : IsUncoupledNonlocalNLS g w) : IsUncoupledNonlocalNLS g (fun x t ↦ c * w x t) where
  u_diff_t := fun x ↦ (hw_t x).const_mul c
  u_diff_x := fun t ↦ (hw_x t).const_mul c
  u_diff_xx := fun t ↦ by
    rw [show deriv (fun ξ ↦ c * w ξ t) = fun ξ ↦ c * deriv (fun y ↦ w y t) ξ from
      funext fun ξ ↦ deriv_const_mul c (hw_x t ξ)]
    exact (hw_xx t).const_mul c
  pde := by
    intro x t
    have hwp := hw.pde x t
    have ht : deriv (fun τ ↦ c * w x τ) t = c * deriv (fun τ ↦ w x τ) t :=
      deriv_const_mul c (hw_t x t)
    have hxx : deriv (deriv (fun ξ ↦ c * w ξ t)) x = c * deriv (deriv (fun ξ ↦ w ξ t)) x := by
      rw [show deriv (fun ξ ↦ c * w ξ t) = fun ξ ↦ c * deriv (fun y ↦ w y t) ξ from
        funext fun ξ ↦ deriv_const_mul c (hw_x t ξ), deriv_const_mul c (hw_xx t x)]
    rw [ht, hxx]; simp only [star_mul]
    linear_combination c * hwp + ((g : ℂ) * c * w x t ^ 2 * star (w (-x) t)) * hc

private lemma rot_params {g A B s β : ℝ} (hs : s ^ 2 = 1) (hgA : 2 * g * A ^ 2 = β ^ 2)
    (hB : B = s * A) : (2 * g * B ^ 2 = β ^ 2) ∧ (-A = (-s) * B) ∧ ((-s) ^ 2 = 1) :=
  ⟨by rw [hB]; linear_combination hgA + (2 * g * A ^ 2) * hs,
    by rw [hB]; linear_combination A * hs, by linear_combination hs⟩

private lemma isUncoupledNonlocalNLS_pt_swap {g ω β c₁ c₂ : ℝ} {φ ψ : ℝ → ℝ}
    (hφ0 : Differentiable ℝ φ) (hφ1 : Differentiable ℝ (deriv φ))
    (hψ0 : Differentiable ℝ ψ) (hψ1 : Differentiable ℝ (deriv ψ))
    (hrot : IsUncoupledNonlocalNLS g
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((c₂ * φ (β * x) : ℝ) : ℂ) + Complex.I * (((-c₁) * ψ (β * x) : ℝ) : ℂ)))) :
    IsUncoupledNonlocalNLS g
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((c₁ * ψ (β * x) : ℝ) : ℂ) + Complex.I * ((c₂ * φ (β * x) : ℝ) : ℂ))) := by
  obtain ⟨hf0, hf1⟩ := scaled_real_differentiable hφ0 hφ1 c₂ β
  obtain ⟨hh0, hh1⟩ := scaled_real_differentiable hψ0 hψ1 (-c₁) β
  obtain ⟨h1, h2, h3⟩ := pt_standing_differentiable hf0 hf1 hh0 hh1 ω
  convert isUncoupledNonlocalNLS_const_mul_unit (c := Complex.I) (by simp) h1 h2 h3 hrot using 3
    with x t
  simp only [Complex.ofReal_neg, Complex.ofReal_mul]; ring_nf; simp only [Complex.I_sq]; ring

private lemma isCoupledNonlocalNLS_of_pt_scaled_lift
    {g₁₁ g₁₂ g₂₁ g₂₂ α ω β c₁ c₂ : ℝ} {Φ₁ Φ₂ : ℝ → ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂)
    (hΦ₁0 : Differentiable ℝ Φ₁) (hΦ₁1 : Differentiable ℝ (deriv Φ₁))
    (hΦ₂0 : Differentiable ℝ Φ₂) (hΦ₂1 : Differentiable ℝ (deriv Φ₂))
    (hunc : IsUncoupledNonlocalNLS (g₁₁ + α ^ 2 * g₁₂)
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((c₁ * Φ₁ (β * x) : ℝ) : ℂ) + Complex.I * ((c₂ * Φ₂ (β * x) : ℝ) : ℂ)))) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((c₁ * Φ₁ (β * x) : ℝ) : ℂ) + Complex.I * ((c₂ * Φ₂ (β * x) : ℝ) : ℂ)))
      (fun x t ↦ (α : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((c₁ * Φ₁ (β * x) : ℝ) : ℂ) + Complex.I * ((c₂ * Φ₂ (β * x) : ℝ) : ℂ)))) := by
  obtain ⟨hf0, hf1⟩ := scaled_real_differentiable hΦ₁0 hΦ₁1 c₁ β
  obtain ⟨hh0, hh1⟩ := scaled_real_differentiable hΦ₂0 hΦ₂1 c₂ β
  obtain ⟨h1, h2, h3⟩ := pt_standing_differentiable hf0 hf1 hh0 hh1 ω
  exact appendixA_proportional_lift hcompat h1 h2 h3 hunc

/-- **Solution V** (Appendix A, Eqs. `(3.8)`–`(3.9)` with corrected `2 * g * A ^ 2 = β ^ 2`). -/
theorem solutionV_isUncoupledNonlocalNLS {k β g A B s ω : ℝ}
    (hk : k ^ 2 < 1) (hs : s ^ 2 = 1)
    (hgA : 2 * g * A ^ 2 = β ^ 2) (hB : B = s * A) (hω : ω = -(2 * k ^ 2 - 1) / 2 * β ^ 2) :
    IsUncoupledNonlocalNLS g
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((A * jacobiDn k (β * x) : ℝ) : ℂ) +
          Complex.I * ((B * k * jacobiSn k (β * x) : ℝ) : ℂ))) := by
  have hd0 := differentiable_jacobiDn hk; have hd1 := differentiable_deriv_jacobiDn hk
  have hs0 := differentiable_jacobiSn hk; have hs1 := differentiable_deriv_jacobiSn hk
  obtain ⟨hf0, hf1⟩ := scaled_real_differentiable hd0 hd1 A β
  obtain ⟨hh0, hh1⟩ := scaled_real_differentiable hs0 hs1 (B * k) β
  refine isUncoupledNonlocalNLS_of_pt_standing hf0 hf1 hh0 hh1
    (fun x ↦ by simp [jacobiDn_neg]) (fun x ↦ by simp [jacobiSn_neg]) (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [scaled_real_deriv2 hd0 hd1 A β x, deriv2_jacobiDn hk (β * x), hB, hω]
    have hdn_sn := jacobiDn_sq hk.le (β * x); have hsn_cn := jacobiSn_sq_add_jacobiCn_sq k (β * x)
    set d := jacobiDn k (β * x); set sn := jacobiSn k (β * x)
    linear_combination (A * d * (d ^ 2 - 3 * s ^ 2 * k ^ 2 * sn ^ 2) / 2) * hgA +
      (A * β ^ 2 * d / 2) * hdn_sn - (2 * A * β ^ 2 * d * k ^ 2) * hsn_cn -
      (3 * A * β ^ 2 * k ^ 2 * sn ^ 2 * d / 2) * hs
  · rw [show (fun x ↦ B * k * jacobiSn k (β * x)) = fun x ↦ (B * k) * jacobiSn k (β * x) from rfl,
      scaled_real_deriv2 hs0 hs1 (B * k) β x, deriv2_jacobiSn hk (β * x), hB, hω]
    have hdn_sn := jacobiDn_sq hk.le (β * x); have hsn_cn := jacobiSn_sq_add_jacobiCn_sq k (β * x)
    set d := jacobiDn k (β * x); set sn := jacobiSn k (β * x)
    linear_combination (s * A * k * sn * (3 * d ^ 2 - s ^ 2 * k ^ 2 * sn ^ 2) / 2) * hgA +
      (3 * s * A * β ^ 2 * k * sn / 2) * hdn_sn - (2 * s * A * k ^ 3 * β ^ 2 * sn) * hsn_cn -
      (s * A * β ^ 2 * k ^ 3 * sn ^ 3 / 2) * hs

/-- Proportional lift of **Solution V** to `IsCoupledNonlocalNLS` via `v(x,t) = α u(x,t)`. -/
theorem solutionV_isCoupledNonlocalNLS {g₁₁ g₁₂ g₂₁ g₂₂ α k β A B s ω : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂) (hk : k ^ 2 < 1) (hs : s ^ 2 = 1)
    (hgA : 2 * (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = β ^ 2) (hB : B = s * A)
    (hω : ω = -(2 * k ^ 2 - 1) / 2 * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((A * jacobiDn k (β * x) : ℝ) : ℂ) +
          Complex.I * ((B * k * jacobiSn k (β * x) : ℝ) : ℂ)))
      (fun x t ↦ (α : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((A * jacobiDn k (β * x) : ℝ) : ℂ) +
          Complex.I * ((B * k * jacobiSn k (β * x) : ℝ) : ℂ)))) :=
  isCoupledNonlocalNLS_of_pt_scaled_lift hcompat (differentiable_jacobiDn hk)
    (differentiable_deriv_jacobiDn hk) (differentiable_jacobiSn hk)
    (differentiable_deriv_jacobiSn hk) (solutionV_isUncoupledNonlocalNLS hk hs hgA hB hω)

/-- **Solution VI** (Appendix A, Eqs. `(3.10)`–`(3.11)` with corrected `2 * g * A ^ 2 = β ^ 2`). -/
theorem solutionVI_isUncoupledNonlocalNLS {k β g A B s ω : ℝ}
    (hk : k ^ 2 < 1) (hs : s ^ 2 = 1)
    (hgA : 2 * g * A ^ 2 = β ^ 2) (hB : B = s * A) (hω : ω = -(2 - k ^ 2) / 2 * β ^ 2) :
    IsUncoupledNonlocalNLS g
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((A * k * jacobiCn k (β * x) : ℝ) : ℂ) +
          Complex.I * ((B * k * jacobiSn k (β * x) : ℝ) : ℂ))) := by
  have hc0 := differentiable_jacobiCn hk; have hc1 := differentiable_deriv_jacobiCn hk
  have hs0 := differentiable_jacobiSn hk; have hs1 := differentiable_deriv_jacobiSn hk
  obtain ⟨hf0, hf1⟩ := scaled_real_differentiable hc0 hc1 (A * k) β
  obtain ⟨hh0, hh1⟩ := scaled_real_differentiable hs0 hs1 (B * k) β
  refine isUncoupledNonlocalNLS_of_pt_standing hf0 hf1 hh0 hh1
    (fun x ↦ by simp [jacobiCn_neg]) (fun x ↦ by simp [jacobiSn_neg]) (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [show (fun x ↦ A * k * jacobiCn k (β * x)) = fun x ↦ (A * k) * jacobiCn k (β * x) from rfl,
      scaled_real_deriv2 hc0 hc1 (A * k) β x, deriv2_jacobiCn hk (β * x), hB, hω]
    have hsn_cn := jacobiSn_sq_add_jacobiCn_sq k (β * x)
    set c := jacobiCn k (β * x); set sn := jacobiSn k (β * x)
    linear_combination (A * k ^ 3 * c * (c ^ 2 - 3 * s ^ 2 * sn ^ 2) / 2) * hgA -
      (3 * A * β ^ 2 * k ^ 3 * s ^ 2 * c / 2) * hsn_cn -
      (3 * A * β ^ 2 * k ^ 3 * c * (1 - c ^ 2) / 2) * hs
  · rw [show (fun x ↦ B * k * jacobiSn k (β * x)) = fun x ↦ (B * k) * jacobiSn k (β * x) from rfl,
      scaled_real_deriv2 hs0 hs1 (B * k) β x, deriv2_jacobiSn hk (β * x), hB, hω]
    have hsn_cn := jacobiSn_sq_add_jacobiCn_sq k (β * x)
    set c := jacobiCn k (β * x); set sn := jacobiSn k (β * x)
    linear_combination (s * A * k ^ 3 * sn * (3 * c ^ 2 - s ^ 2 * sn ^ 2) / 2) * hgA -
      (s ^ 3 * A * β ^ 2 * k ^ 3 * sn / 2) * hsn_cn -
      (s * A * β ^ 2 * k ^ 3 * sn * (1 - c ^ 2) / 2) * hs

/-- Proportional lift of **Solution VI** to `IsCoupledNonlocalNLS` via `v(x,t) = α u(x,t)`. -/
theorem solutionVI_isCoupledNonlocalNLS {g₁₁ g₁₂ g₂₁ g₂₂ α k β A B s ω : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂) (hk : k ^ 2 < 1) (hs : s ^ 2 = 1)
    (hgA : 2 * (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = β ^ 2) (hB : B = s * A)
    (hω : ω = -(2 - k ^ 2) / 2 * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((A * k * jacobiCn k (β * x) : ℝ) : ℂ) +
          Complex.I * ((B * k * jacobiSn k (β * x) : ℝ) : ℂ)))
      (fun x t ↦ (α : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((A * k * jacobiCn k (β * x) : ℝ) : ℂ) +
          Complex.I * ((B * k * jacobiSn k (β * x) : ℝ) : ℂ)))) :=
  isCoupledNonlocalNLS_of_pt_scaled_lift hcompat (differentiable_jacobiCn hk)
    (differentiable_deriv_jacobiCn hk) (differentiable_jacobiSn hk)
    (differentiable_deriv_jacobiSn hk) (solutionVI_isUncoupledNonlocalNLS hk hs hgA hB hω)

private lemma inv_cosh_deriv_props :
    Differentiable ℝ (fun y : ℝ ↦ (cosh y)⁻¹) ∧
      Differentiable ℝ (deriv (fun y : ℝ ↦ (cosh y)⁻¹)) ∧
      ∀ y : ℝ, deriv (deriv (fun z : ℝ ↦ (cosh z)⁻¹)) y = (cosh y)⁻¹ - 2 * (cosh y)⁻¹ ^ 3 := by
  have hd1 : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ (cosh z)⁻¹) (-sinh y / cosh y ^ 2) y :=
    fun y ↦ (hasDerivAt_cosh y).inv (cosh_pos y).ne'
  have hd2 : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ -sinh z / cosh z ^ 2)
      ((cosh y)⁻¹ - 2 * (cosh y)⁻¹ ^ 3) y := fun y ↦ by
    have hc := (cosh_pos y).ne'
    convert ((hasDerivAt_sinh y).neg).div ((hasDerivAt_cosh y).pow 2) (pow_ne_zero 2 hc) using 1
    simp only [Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    field_simp [hc]; linear_combination 2 * cosh_sq_sub_sinh_sq y
  have hfn : deriv (fun y : ℝ ↦ (cosh y)⁻¹) = fun y : ℝ ↦ -sinh y / cosh y ^ 2 :=
    funext fun y ↦ (hd1 y).deriv
  exact ⟨fun y ↦ (hd1 y).differentiableAt, by rw [hfn]; exact fun y ↦ (hd2 y).differentiableAt,
    fun y ↦ by rw [hfn]; exact (hd2 y).deriv⟩

private lemma tanh_deriv_props :
    Differentiable ℝ tanh ∧ Differentiable ℝ (deriv tanh) ∧
      ∀ y : ℝ, deriv (deriv tanh) y = -2 * tanh y * (cosh y)⁻¹ ^ 2 := by
  have hd1 : ∀ y : ℝ, HasDerivAt tanh ((cosh y)⁻¹ ^ 2) y := fun y ↦ by
    have hc := (cosh_pos y).ne'; rw [funext tanh_eq_sinh_div_cosh]
    convert (hasDerivAt_sinh y).div (hasDerivAt_cosh y) hc using 1
    field_simp [hc]; exact (cosh_sq_sub_sinh_sq y).symm
  have hd2 : ∀ y : ℝ, HasDerivAt (fun z : ℝ ↦ (cosh z)⁻¹ ^ 2)
      (-2 * tanh y * (cosh y)⁻¹ ^ 2) y := fun y ↦ by
    have hc := (cosh_pos y).ne'
    have hinv : HasDerivAt (fun z : ℝ ↦ (cosh z)⁻¹) (-sinh y / cosh y ^ 2) y :=
      (hasDerivAt_cosh y).inv hc
    convert hinv.pow 2 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, tanh_eq_sinh_div_cosh]; field_simp [hc]
  have hfn : deriv tanh = fun y : ℝ ↦ (cosh y)⁻¹ ^ 2 := funext fun y ↦ (hd1 y).deriv
  exact ⟨fun y ↦ (hd1 y).differentiableAt, by rw [hfn]; exact fun y ↦ (hd2 y).differentiableAt,
    fun y ↦ by rw [hfn]; exact (hd2 y).deriv⟩

/-- **Solution VII** (Appendix A, Eqs. `(3.12)`–`(3.13)` with corrected `2 * g * A ^ 2 = β ^ 2`). -/
theorem solutionVII_isUncoupledNonlocalNLS {β g A B s ω : ℝ}
    (hs : s ^ 2 = 1) (hgA : 2 * g * A ^ 2 = β ^ 2) (hB : B = s * A) (hω : ω = -β ^ 2 / 2) :
    IsUncoupledNonlocalNLS g
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((A * (cosh (β * x))⁻¹ : ℝ) : ℂ) + Complex.I * ((B * tanh (β * x) : ℝ) : ℂ))) := by
  obtain ⟨hc0, hc1, hc2⟩ := inv_cosh_deriv_props; obtain ⟨ht0, ht1, ht2⟩ := tanh_deriv_props
  obtain ⟨hf0, hf1⟩ := scaled_real_differentiable hc0 hc1 A β
  obtain ⟨hh0, hh1⟩ := scaled_real_differentiable ht0 ht1 B β
  have hth_se : ∀ x : ℝ, tanh (β * x) ^ 2 + (cosh (β * x))⁻¹ ^ 2 = 1 := fun x ↦ by
    have hc : cosh (β * x) ≠ 0 := (cosh_pos (β * x)).ne'
    rw [tanh_eq_sinh_div_cosh]; field_simp [hc]; linear_combination -cosh_sq_sub_sinh_sq (β * x)
  refine isUncoupledNonlocalNLS_of_pt_standing hf0 hf1 hh0 hh1
    (fun x ↦ by simp [cosh_neg]) (fun x ↦ by simp [tanh_neg]) (fun x ↦ ?_) (fun x ↦ ?_)
  · rw [scaled_real_deriv2 hc0 hc1 A β x, hc2 (β * x), hB, hω]
    have h2 := hth_se x; set se := (cosh (β * x))⁻¹; set th := tanh (β * x)
    linear_combination (A * se * (se ^ 2 - 3 * s ^ 2 * th ^ 2) / 2) * hgA -
      (3 * A * β ^ 2 * s ^ 2 * se / 2) * h2 - (3 * A * β ^ 2 * se * (1 - se ^ 2) / 2) * hs
  · rw [scaled_real_deriv2 ht0 ht1 B β x, ht2 (β * x), hB, hω]
    have h2 := hth_se x; set se := (cosh (β * x))⁻¹; set th := tanh (β * x)
    linear_combination (s * A * th * (3 * se ^ 2 - s ^ 2 * th ^ 2) / 2) * hgA -
      (s ^ 3 * A * β ^ 2 * th / 2) * h2 - (s * A * β ^ 2 * th * (1 - se ^ 2) / 2) * hs

/-- Proportional lift of **Solution VII** to `IsCoupledNonlocalNLS` via `v(x,t) = α u(x,t)`. -/
theorem solutionVII_isCoupledNonlocalNLS {g₁₁ g₁₂ g₂₁ g₂₂ α β A B s ω : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂) (hs : s ^ 2 = 1)
    (hgA : 2 * (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = β ^ 2) (hB : B = s * A) (hω : ω = -β ^ 2 / 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((A * (cosh (β * x))⁻¹ : ℝ) : ℂ) + Complex.I * ((B * tanh (β * x) : ℝ) : ℂ)))
      (fun x t ↦ (α : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((A * (cosh (β * x))⁻¹ : ℝ) : ℂ) + Complex.I * ((B * tanh (β * x) : ℝ) : ℂ)))) :=
  isCoupledNonlocalNLS_of_pt_scaled_lift hcompat inv_cosh_deriv_props.1
    inv_cosh_deriv_props.2.1 tanh_deriv_props.1 tanh_deriv_props.2.1
    (solutionVII_isUncoupledNonlocalNLS hs hgA hB hω)

/-- **Solution VIII** (Appendix A, Eq. `(3.14)`): `u(x,t) = exp(i ω t)(A k sn + i B dn)`. -/
theorem solutionVIII_isUncoupledNonlocalNLS {k β g A B s ω : ℝ}
    (hk : k ^ 2 < 1) (hs : s ^ 2 = 1)
    (hgA : 2 * g * A ^ 2 = β ^ 2) (hB : B = s * A) (hω : ω = -(2 * k ^ 2 - 1) / 2 * β ^ 2) :
    IsUncoupledNonlocalNLS g
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((A * k * jacobiSn k (β * x) : ℝ) : ℂ) +
          Complex.I * ((B * jacobiDn k (β * x) : ℝ) : ℂ))) := by
  obtain ⟨hB2, hA_eq, hs'⟩ := rot_params hs hgA hB
  exact isUncoupledNonlocalNLS_pt_swap (differentiable_jacobiDn hk)
    (differentiable_deriv_jacobiDn hk) (differentiable_jacobiSn hk)
    (differentiable_deriv_jacobiSn hk) (by
      convert solutionV_isUncoupledNonlocalNLS hk hs' hB2 hA_eq hω using 3 with x t
      push_cast; ring)

/-- Proportional lift of **Solution VIII** to `IsCoupledNonlocalNLS` via `v(x,t) = α u(x,t)`. -/
theorem appendixASolutionVIII_isCoupledNonlocalNLS {g₁₁ g₁₂ g₂₁ g₂₂ α k β A B s ω : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂) (hk : k ^ 2 < 1) (hs : s ^ 2 = 1)
    (hgA : 2 * (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = β ^ 2) (hB : B = s * A)
    (hω : ω = -(2 * k ^ 2 - 1) / 2 * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((A * k * jacobiSn k (β * x) : ℝ) : ℂ) +
          Complex.I * ((B * jacobiDn k (β * x) : ℝ) : ℂ)))
      (fun x t ↦ (α : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((A * k * jacobiSn k (β * x) : ℝ) : ℂ) +
          Complex.I * ((B * jacobiDn k (β * x) : ℝ) : ℂ)))) :=
  isCoupledNonlocalNLS_of_pt_scaled_lift hcompat (differentiable_jacobiSn hk)
    (differentiable_deriv_jacobiSn hk) (differentiable_jacobiDn hk)
    (differentiable_deriv_jacobiDn hk) (solutionVIII_isUncoupledNonlocalNLS hk hs hgA hB hω)

/-- **Solution IX** (Appendix A, Eq. `(3.15)`): `u(x,t) = exp(i ω t)(A k sn + i B k cn)`. -/
theorem solutionIX_isUncoupledNonlocalNLS {k β g A B s ω : ℝ}
    (hk : k ^ 2 < 1) (hs : s ^ 2 = 1)
    (hgA : 2 * g * A ^ 2 = β ^ 2) (hB : B = s * A) (hω : ω = -(2 - k ^ 2) / 2 * β ^ 2) :
    IsUncoupledNonlocalNLS g
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((A * k * jacobiSn k (β * x) : ℝ) : ℂ) +
          Complex.I * ((B * k * jacobiCn k (β * x) : ℝ) : ℂ))) := by
  obtain ⟨hB2, hA_eq, hs'⟩ := rot_params hs hgA hB
  exact isUncoupledNonlocalNLS_pt_swap (differentiable_jacobiCn hk)
    (differentiable_deriv_jacobiCn hk) (differentiable_jacobiSn hk)
    (differentiable_deriv_jacobiSn hk) (by
      convert solutionVI_isUncoupledNonlocalNLS hk hs' hB2 hA_eq hω using 3 with x t
      push_cast; ring)

/-- Proportional lift of **Solution IX** to `IsCoupledNonlocalNLS` via `v(x,t) = α u(x,t)`. -/
theorem appendixASolutionIX_isCoupledNonlocalNLS {g₁₁ g₁₂ g₂₁ g₂₂ α k β A B s ω : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂) (hk : k ^ 2 < 1) (hs : s ^ 2 = 1)
    (hgA : 2 * (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = β ^ 2) (hB : B = s * A)
    (hω : ω = -(2 - k ^ 2) / 2 * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((A * k * jacobiSn k (β * x) : ℝ) : ℂ) +
          Complex.I * ((B * k * jacobiCn k (β * x) : ℝ) : ℂ)))
      (fun x t ↦ (α : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((A * k * jacobiSn k (β * x) : ℝ) : ℂ) +
          Complex.I * ((B * k * jacobiCn k (β * x) : ℝ) : ℂ)))) :=
  isCoupledNonlocalNLS_of_pt_scaled_lift hcompat (differentiable_jacobiSn hk)
    (differentiable_deriv_jacobiSn hk) (differentiable_jacobiCn hk)
    (differentiable_deriv_jacobiCn hk) (solutionIX_isUncoupledNonlocalNLS hk hs hgA hB hω)

/-- **Solution X** (Appendix A, Eq. `(3.16)`): `u(x,t) = exp(i ω t)(A tanh + i B sech)`. -/
theorem solutionX_isUncoupledNonlocalNLS {β g A B s ω : ℝ}
    (hs : s ^ 2 = 1) (hgA : 2 * g * A ^ 2 = β ^ 2) (hB : B = s * A) (hω : ω = -β ^ 2 / 2) :
    IsUncoupledNonlocalNLS g
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((A * tanh (β * x) : ℝ) : ℂ) + Complex.I * ((B * (cosh (β * x))⁻¹ : ℝ) : ℂ))) := by
  obtain ⟨hB2, hA_eq, hs'⟩ := rot_params hs hgA hB
  exact isUncoupledNonlocalNLS_pt_swap inv_cosh_deriv_props.1 inv_cosh_deriv_props.2.1
    tanh_deriv_props.1 tanh_deriv_props.2.1 (solutionVII_isUncoupledNonlocalNLS hs' hB2 hA_eq hω)

/-- Proportional lift of **Solution X** to `IsCoupledNonlocalNLS` via `v(x,t) = α u(x,t)`. -/
theorem appendixASolutionX_isCoupledNonlocalNLS {g₁₁ g₁₂ g₂₁ g₂₂ α β A B s ω : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂) (hs : s ^ 2 = 1)
    (hgA : 2 * (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = β ^ 2) (hB : B = s * A) (hω : ω = -β ^ 2 / 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((A * tanh (β * x) : ℝ) : ℂ) + Complex.I * ((B * (cosh (β * x))⁻¹ : ℝ) : ℂ)))
      (fun x t ↦ (α : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((A * tanh (β * x) : ℝ) : ℂ) + Complex.I * ((B * (cosh (β * x))⁻¹ : ℝ) : ℂ)))) :=
  isCoupledNonlocalNLS_of_pt_scaled_lift hcompat tanh_deriv_props.1 tanh_deriv_props.2.1
    inv_cosh_deriv_props.1 inv_cosh_deriv_props.2.1 (solutionX_isUncoupledNonlocalNLS hs hgA hB hω)

/-- Non-vacuity witnesses for **Solutions V–X** at `k = 1 / 2`, `β = 2`, `g = 1`, `A = B = √2`. -/
theorem solutionsV_to_X_witness :
    ∃ k β g A B ωV ωVI ωVII : ℝ,
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ β ≠ 0 ∧ 0 < g ∧ 0 < A ∧ B ≠ 0 ∧
      IsUncoupledNonlocalNLS g (fun x t ↦ Complex.exp (Complex.I * (ωV : ℂ) * (t : ℂ)) *
          (((A * jacobiDn k (β * x) : ℝ) : ℂ) +
            Complex.I * ((B * k * jacobiSn k (β * x) : ℝ) : ℂ))) ∧
      IsUncoupledNonlocalNLS g (fun x t ↦ Complex.exp (Complex.I * (ωVI : ℂ) * (t : ℂ)) *
          (((A * k * jacobiCn k (β * x) : ℝ) : ℂ) +
            Complex.I * ((B * k * jacobiSn k (β * x) : ℝ) : ℂ))) ∧
      IsUncoupledNonlocalNLS g (fun x t ↦ Complex.exp (Complex.I * (ωVII : ℂ) * (t : ℂ)) *
          (((A * (cosh (β * x))⁻¹ : ℝ) : ℂ) + Complex.I * ((B * tanh (β * x) : ℝ) : ℂ))) ∧
      IsUncoupledNonlocalNLS g (fun x t ↦ Complex.exp (Complex.I * (ωV : ℂ) * (t : ℂ)) *
          (((A * k * jacobiSn k (β * x) : ℝ) : ℂ) +
            Complex.I * ((B * jacobiDn k (β * x) : ℝ) : ℂ))) ∧
      IsUncoupledNonlocalNLS g (fun x t ↦ Complex.exp (Complex.I * (ωVI : ℂ) * (t : ℂ)) *
          (((A * k * jacobiSn k (β * x) : ℝ) : ℂ) +
            Complex.I * ((B * k * jacobiCn k (β * x) : ℝ) : ℂ))) ∧
      IsUncoupledNonlocalNLS g (fun x t ↦ Complex.exp (Complex.I * (ωVII : ℂ) * (t : ℂ)) *
          (((A * tanh (β * x) : ℝ) : ℂ) +
            Complex.I * ((B * (cosh (β * x))⁻¹ : ℝ) : ℂ))) := by
  have hA : 0 < √2 := sqrt_pos.mpr (by norm_num)
  have hgA : 2 * (1 : ℝ) * √2 ^ 2 = (2 : ℝ) ^ 2 := by rw [sq_sqrt (by norm_num)]; norm_num
  exact ⟨1 / 2, 2, 1, √2, √2, 1, -7 / 2, -2, by norm_num, by norm_num, by norm_num,
    zero_lt_one, hA, hA.ne',
    solutionV_isUncoupledNonlocalNLS (s := 1) (by norm_num) (by norm_num) hgA (by ring)
      (by norm_num),
    solutionVI_isUncoupledNonlocalNLS (s := 1) (by norm_num) (by norm_num) hgA (by ring)
      (by norm_num),
    solutionVII_isUncoupledNonlocalNLS (s := 1) (by norm_num) hgA (by ring) (by norm_num),
    solutionVIII_isUncoupledNonlocalNLS (s := 1) (by norm_num) (by norm_num) hgA (by ring)
      (by norm_num),
    solutionIX_isUncoupledNonlocalNLS (s := 1) (by norm_num) (by norm_num) hgA (by ring)
      (by norm_num),
    solutionX_isUncoupledNonlocalNLS (s := 1) (by norm_num) hgA (by ring) (by norm_num)⟩

/-! ### Hyperbolic limits `k → 1⁻` for Solutions V–X (`(3.12)`–`(3.13)`, `(3.16)`) -/

private lemma tendsto_pt_standing {ωf f h : ℝ → ℝ} {ω₀ f₀ h₀ : ℝ}
    (hω : Tendsto ωf (𝓝[<] 1) (𝓝 ω₀)) (hf : Tendsto f (𝓝[<] 1) (𝓝 f₀))
    (hh : Tendsto h (𝓝[<] 1) (𝓝 h₀)) (t : ℝ) :
    Tendsto (fun k ↦ Complex.exp (Complex.I * (ωf k : ℂ) * (t : ℂ)) *
        ((f k : ℂ) + Complex.I * (h k : ℂ))) (𝓝[<] 1)
      (𝓝 (Complex.exp (Complex.I * (ω₀ : ℂ) * (t : ℂ)) *
        ((f₀ : ℂ) + Complex.I * (h₀ : ℂ)))) :=
  (Complex.continuous_exp.continuousAt.tendsto.comp ((tendsto_const_nhds.mul
    (Complex.continuous_ofReal.continuousAt.tendsto.comp hω)).mul tendsto_const_nhds)).mul
    ((Complex.continuous_ofReal.continuousAt.tendsto.comp hf).add
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hh)))

private lemma tendsto_id_lt1 : Tendsto (fun k : ℝ ↦ k) (𝓝[<] 1) (𝓝 1) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id

private lemma tendsto_omegaV (β : ℝ) :
    Tendsto (fun k : ℝ ↦ -(2 * k ^ 2 - 1) / 2 * β ^ 2) (𝓝[<] 1) (𝓝 (-β ^ 2 / 2)) := by
  convert (((((tendsto_id_lt1.pow 2).const_mul 2).sub_const 1).neg).div_const 2).mul_const
    (β ^ 2) using 2
  ring

private lemma tendsto_omegaVI (β : ℝ) :
    Tendsto (fun k : ℝ ↦ -(2 - k ^ 2) / 2 * β ^ 2) (𝓝[<] 1) (𝓝 (-β ^ 2 / 2)) := by
  convert ((((tendsto_const_nhds (x := (2 : ℝ))).sub (tendsto_id_lt1.pow 2)).neg).div_const
    2).mul_const (β ^ 2) using 2
  ring

private lemma tendsto_dn_sech (c y : ℝ) :
    Tendsto (fun k ↦ c * jacobiDn k y) (𝓝[<] 1) (𝓝 (c * (cosh y)⁻¹)) := by
  simpa [one_div] using tendsto_const_nhds.mul (tendsto_jacobiDn_nhdsLT_one y)

private lemma tendsto_kcn_sech (c y : ℝ) :
    Tendsto (fun k ↦ c * k * jacobiCn k y) (𝓝[<] 1) (𝓝 (c * (cosh y)⁻¹)) := by
  simpa [one_div] using (tendsto_const_nhds.mul tendsto_id_lt1).mul (tendsto_jacobiCn_nhdsLT_one y)

private lemma tendsto_ksn_tanh (c y : ℝ) :
    Tendsto (fun k ↦ c * k * jacobiSn k y) (𝓝[<] 1) (𝓝 (c * tanh y)) := by
  simpa using (tendsto_const_nhds.mul tendsto_id_lt1).mul (tendsto_jacobiSn_nhdsLT_one y)

/-- Hyperbolic limit `k → 1⁻` of **Solutions V and VI** (`(3.8)`–`(3.11)`) to **Solution VII**
(`(3.12)`–`(3.13)`), together with the frequency collapse at `m = k² = 1`. -/
theorem solutionV_VI_tendsto_VII (β A B x t : ℝ) :
    Tendsto (fun k ↦ Complex.exp (Complex.I * ((-(2 * k ^ 2 - 1) / 2 * β ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
          (((A * jacobiDn k (β * x) : ℝ) : ℂ) +
            Complex.I * ((B * k * jacobiSn k (β * x) : ℝ) : ℂ))) (𝓝[<] 1)
        (𝓝 (Complex.exp (Complex.I * ((-β ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ)) *
          (((A * (cosh (β * x))⁻¹ : ℝ) : ℂ) + Complex.I * ((B * tanh (β * x) : ℝ) : ℂ)))) ∧
      Tendsto (fun k ↦ Complex.exp (Complex.I * ((-(2 - k ^ 2) / 2 * β ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
          (((A * k * jacobiCn k (β * x) : ℝ) : ℂ) +
            Complex.I * ((B * k * jacobiSn k (β * x) : ℝ) : ℂ))) (𝓝[<] 1)
        (𝓝 (Complex.exp (Complex.I * ((-β ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ)) *
          (((A * (cosh (β * x))⁻¹ : ℝ) : ℂ) + Complex.I * ((B * tanh (β * x) : ℝ) : ℂ)))) ∧
      -(2 * (1 : ℝ) - 1) / 2 * β ^ 2 = -β ^ 2 / 2 ∧ -(2 - (1 : ℝ)) / 2 * β ^ 2 = -β ^ 2 / 2 :=
  ⟨tendsto_pt_standing (tendsto_omegaV β) (tendsto_dn_sech A (β * x))
      (tendsto_ksn_tanh B (β * x)) t,
    tendsto_pt_standing (tendsto_omegaVI β) (tendsto_kcn_sech A (β * x))
      (tendsto_ksn_tanh B (β * x)) t, by ring, by ring⟩

/-- Hyperbolic limit `k → 1⁻` of **Solutions VIII and IX** (`(3.14)`–`(3.15)`) to **Solution X**
(`(3.16)`), together with the frequency collapse at `m = k² = 1`. -/
theorem solutionVIII_IX_tendsto_X (β A B x t : ℝ) :
    Tendsto (fun k ↦ Complex.exp (Complex.I * ((-(2 * k ^ 2 - 1) / 2 * β ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
          (((A * k * jacobiSn k (β * x) : ℝ) : ℂ) +
            Complex.I * ((B * jacobiDn k (β * x) : ℝ) : ℂ))) (𝓝[<] 1)
        (𝓝 (Complex.exp (Complex.I * ((-β ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ)) *
          (((A * tanh (β * x) : ℝ) : ℂ) + Complex.I * ((B * (cosh (β * x))⁻¹ : ℝ) : ℂ)))) ∧
      Tendsto (fun k ↦ Complex.exp (Complex.I * ((-(2 - k ^ 2) / 2 * β ^ 2 : ℝ) : ℂ) * (t : ℂ)) *
          (((A * k * jacobiSn k (β * x) : ℝ) : ℂ) +
            Complex.I * ((B * k * jacobiCn k (β * x) : ℝ) : ℂ))) (𝓝[<] 1)
        (𝓝 (Complex.exp (Complex.I * ((-β ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ)) *
          (((A * tanh (β * x) : ℝ) : ℂ) + Complex.I * ((B * (cosh (β * x))⁻¹ : ℝ) : ℂ)))) ∧
      -(2 * (1 : ℝ) - 1) / 2 * β ^ 2 = -β ^ 2 / 2 ∧ -(2 - (1 : ℝ)) / 2 * β ^ 2 = -β ^ 2 / 2 :=
  ⟨tendsto_pt_standing (tendsto_omegaV β) (tendsto_ksn_tanh A (β * x))
      (tendsto_dn_sech B (β * x)) t,
    tendsto_pt_standing (tendsto_omegaVI β) (tendsto_ksn_tanh A (β * x))
      (tendsto_kcn_sech B (β * x)) t, by ring, by ring⟩

/-! ### Solutions XI–XIV (`(3.17)`–`(3.29)`): Superposed Periodic Kink/Antikink/Pulse Solutions -/

private lemma rat_denom_ne_zero {B : ℝ} (hB : 0 < B) (k ξ : ℝ) : 1 + B * jacobiCn k ξ ^ 2 ≠ 0 := by
  have hc : 0 ≤ jacobiCn k ξ ^ 2 := sq_nonneg _; positivity

private lemma jacobiDn_sq_eq {k : ℝ} (hk : k ^ 2 ≤ 1) (ξ : ℝ) :
    jacobiDn k ξ ^ 2 = 1 - k ^ 2 + k ^ 2 * jacobiCn k ξ ^ 2 := by
  linear_combination jacobiDn_sq hk ξ - k ^ 2 * jacobiSn_sq_add_jacobiCn_sq k ξ

private lemma jacobiSn_sq_eq (k ξ : ℝ) : jacobiSn k ξ ^ 2 = 1 - jacobiCn k ξ ^ 2 := by
  linear_combination jacobiSn_sq_add_jacobiCn_sq k ξ

private lemma one_sub_sqrt_one_sub_sq_pos {k : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) :
    0 < 1 - √(1 - k ^ 2) := by
  have hlt : √(1 - k ^ 2) < 1 :=
    (sqrt_lt_sqrt (sub_nonneg.mpr hk1.le) (by linarith)).trans_eq Real.sqrt_one
  linarith

private lemma jacobiShiftParam_legendreK_div_two {k : ℝ} (hk : k ^ 2 < 1) :
    Real.jacobiShiftParam k (legendreK k / 2) = (1 - √(1 - k ^ 2)) / √(1 - k ^ 2) := by
  have hr := sqrt_pos.mpr (sub_pos.mpr hk)
  have h1r : 1 + √(1 - k ^ 2) ≠ 0 := by positivity
  rw [Real.jacobiShiftParam_def, Real.jacobiSn_legendreK_div_two_sq hk,
    Real.jacobiDn_legendreK_div_two hk, sq_sqrt hr.le]
  field_simp [hr.ne', h1r]; linear_combination sq_sqrt (sub_nonneg.mpr hk.le)

private lemma halfQuarterShift_pos {k B : ℝ} (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hB : B = (1 - √(1 - k ^ 2)) / √(1 - k ^ 2)) : 0 < B := by
  rw [hB]; exact div_pos (one_sub_sqrt_one_sub_sq_pos hk0 hk1) (sqrt_pos.mpr (sub_pos.mpr hk1))

private lemma isCoupledNonlocalNLS_of_real_scaled_lift
    {g₁₁ g₁₂ g₂₁ g₂₂ α ω β A : ℝ} {Φ f : ℝ → ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂)
    (hΦ0 : Differentiable ℝ Φ) (hΦ1 : Differentiable ℝ (deriv Φ))
    (hf_eq : f = fun x ↦ A * Φ (β * x))
    (hunc : IsUncoupledNonlocalNLS (g₁₁ + α ^ 2 * g₁₂)
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f x : ℂ))) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f x : ℂ))
      (fun x t ↦ (α : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f x : ℂ))) := by
  obtain ⟨hf0, hf1⟩ := scaled_real_differentiable hΦ0 hΦ1 A β; rw [← hf_eq] at hf0 hf1
  obtain ⟨h1, h2, h3⟩ := real_standing_differentiable hf0 hf1 ω
  exact appendixA_proportional_lift hcompat h1 h2 h3 hunc

/-- **Solution XI** (Appendix A, Eqs. `(3.17)`–`(3.18)` with corrected
`|g| * A ^ 2 = 8 * k * β ^ 2 / (1 - k) ^ 2`). -/
theorem solutionXI_isUncoupledNonlocalNLS {k B β g A ω : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hg : g < 0)
    (hB : B = k / (1 - k)) (hω : ω = -(1 + k ^ 2 + 6 * k) * β ^ 2)
    (hgA : |g| * A ^ 2 = 8 * k * β ^ 2 / (1 - k) ^ 2) :
    IsUncoupledNonlocalNLS g
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k (β * x) * jacobiCn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) := by
  have h1k := sub_ne_zero.mpr hk1.ne'; have hk_sq : k ^ 2 < 1 := by nlinarith
  have hBpos : 0 < B := by rw [hB]; exact div_pos hk0 (sub_pos.mpr hk1)
  have hΦ0 := differentiable_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk_sq hBpos
  have hΦ1 := differentiable_deriv_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk_sq hBpos
  obtain ⟨hf0, hf1⟩ := scaled_real_differentiable hΦ0 hΦ1 A β
  have hmain := isUncoupledNonlocalNLS_of_real_standing (g := g) (ω := ω) (ε := 1) hf0 hf1
    (fun x ↦ by simp only [mul_neg, jacobiCn_neg, jacobiDn_neg, one_mul]) fun x ↦ by
    have hden := rat_denom_ne_zero hBpos k (β * x); have hdn_sq := jacobiDn_sq_eq hk_sq.le (β * x)
    have hgA' : -g * A ^ 2 * (1 - k) ^ 2 = 8 * k * β ^ 2 := by
      rw [abs_of_neg hg] at hgA; exact (eq_div_iff (pow_ne_zero 2 h1k)).mp hgA
    rw [scaled_real_deriv2 hΦ0 hΦ1 A β x,
      deriv2_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk_sq hBpos (β * x),
      add_comm (B * jacobiCn k (β * x) ^ 2) 1]
    field_simp [hden]; refine mul_left_cancel₀ (pow_ne_zero 2 h1k) ?_
    set c := jacobiCn k (β * x); set d := jacobiDn k (β * x)
    have hB1 : B * (1 - k) = k := by rw [hB]; exact div_mul_cancel₀ k h1k
    have hB2 : B ^ 2 * (1 - k) ^ 2 = k ^ 2 := by linear_combination (B * (1 - k) + k) * hB1
    rw [hω]; linear_combination (-A * c * d * c ^ 2 * (1 - k ^ 2 + k ^ 2 * c ^ 2)) * hgA' +
      (A ^ 3 * d * g * (1 - k) ^ 2 * c ^ 3) * hdn_sq +
      (A * c * d * β ^ 2 * (1 - k) *
        (2 * c ^ 4 * k ^ 2 - 10 * c ^ 2 * k ^ 2 + 6 * c ^ 2 + 6 * k ^ 2 - 6)) * hB1 +
      (A * c * d * β ^ 2 * (c ^ 4 * k ^ 2 - c ^ 4 - 2 * c ^ 2 * k ^ 2 + 2 * c ^ 2)) * hB2 +
      (A * c * d * (1 + k ^ 2 + 6 * k) * β ^ 2 * c ^ 4) * hB2 +
      (2 * A * c * d * (1 + k ^ 2 + 6 * k) * β ^ 2 * (1 - k) * c ^ 2) * hB1
  convert hmain using 3 with x t; ring

/-- Proportional lift of **Solution XI** to `IsCoupledNonlocalNLS` via `v(x,t) = α u(x,t)`. -/
theorem appendixASolutionXI_isCoupledNonlocalNLS {g₁₁ g₁₂ g₂₁ g₂₂ α k B β A ω : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂) (hk0 : 0 < k) (hk1 : k < 1)
    (hg : g₁₁ + α ^ 2 * g₁₂ < 0) (hB : B = k / (1 - k))
    (hω : ω = -(1 + k ^ 2 + 6 * k) * β ^ 2)
    (hgA : |g₁₁ + α ^ 2 * g₁₂| * A ^ 2 = 8 * k * β ^ 2 / (1 - k) ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k (β * x) * jacobiCn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
      (fun x t ↦ (α : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k (β * x) * jacobiCn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))) :=
  let hk_sq : k ^ 2 < 1 := by nlinarith
  let hBpos : 0 < B := by rw [hB]; exact div_pos hk0 (sub_pos.mpr hk1)
  isCoupledNonlocalNLS_of_real_scaled_lift hcompat
    (differentiable_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk_sq hBpos)
    (differentiable_deriv_jacobiCn_mul_jacobiDn_div_one_add_mul_jacobiCn_sq hk_sq hBpos)
    (by ext x; ring) (solutionXI_isUncoupledNonlocalNLS hk0 hk1 hg hB hω hgA)

private lemma eq_sqrt_div_mul_of_sq_eq {g A β r : ℝ} (hg : g < 0) (hr : 0 ≤ r)
    (hsq : |g| * A ^ 2 = r * β ^ 2) (hsign : 0 ≤ A * β) :
    A = √(r / |g|) * β := by
  have hg_pos : 0 < |g| := abs_pos.mpr hg.ne
  by_cases hβ : β = 0
  · subst hβ; simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0)] at hsq
    have hA0 : A = 0 := by
      rcases mul_eq_zero.mp hsq with h | h
      · exact absurd h hg_pos.ne'
      · exact sq_eq_zero_iff.mp h
    simp [hA0]
  · have hA2 : A ^ 2 = (√(r / |g|) * β) ^ 2 := by
      rw [mul_pow, sq_sqrt (div_nonneg hr hg_pos.le)]
      field_simp [hg_pos.ne']
      linarith
    have hprod : (A - √(r / |g|) * β) * (A + √(r / |g|) * β) = 0 := by
      linear_combination hA2
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · have hneg : A = -(√(r / |g|) * β) := by linarith
      by_cases hsq0 : √(r / |g|) = 0
      · simp [hneg, hsq0]
      · have hsq_pos : 0 < √(r / |g|) := lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm hsq0)
        have hbad : A * β < 0 := by rw [hneg]; nlinarith [sq_pos_iff.mpr hβ]
        linarith

/-- Real-shift `Real.jacobiShiftParam` kink–antikink superposition rewrite for **Solution XI**
(for the complex-shift identity at `B = k / (1 - k)`, see
`appendixASolutionXI_complexShift_superposition`). -/
theorem appendixASolutionXI_superposition {k B β A ω Δ : ℝ}
    (hk : k ^ 2 < 1) (hB : B = Real.jacobiShiftParam k Δ) (hsn : jacobiSn k Δ ≠ 0) (x t : ℝ) :
    Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k (β * x) * jacobiCn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k Δ ^ 2 / (2 * jacobiSn k Δ) *
          (jacobiSn k (β * x + Δ) - jacobiSn k (β * x - Δ)) : ℝ) : ℂ) := by
  have hdn := (jacobiDn_pos hk Δ).ne'
  have hden := (Real.one_add_jacobiShiftParam_mul_jacobiCn_sq_pos hk (β * x) Δ).ne'
  congr 1; refine congrArg ((↑) : ℝ → ℂ) ?_
  rw [hB, Real.jacobiSn_sub_jacobiSn_sub hk (β * x) Δ]; field_simp [hdn, hsn, hden]

/-- Pointwise complex-shift kink–antikink superposition identity for **Solution XI** (repaired
Eq. `(3.19)` at `B = k / (1 - k)` and `|g| A² = 8 k β² / (1 - k)²`): for
`Δ = K(k) + i K'(k) / 2` (satisfying `sn(Δ, k) = 1 / √k`, `complexSn_quarterHalfShift`),
`u(x, t) = exp(i ω t) √(2 m / |g|) β [sn(β x + Δ, m) - sn(β x - Δ, m)]` for all `x, t : ℝ`. -/
theorem appendixASolutionXI_complexShift_superposition {k B β g A ω : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hg : g < 0) (hB : B = k / (1 - k))
    (hgA : |g| * A ^ 2 = 8 * k * β ^ 2 / (1 - k) ^ 2) (hsign : 0 ≤ A * β) (x t : ℝ) :
    let Δ : ℂ := (legendreK k : ℂ) + (legendreK √(1 - k ^ 2) / 2 : ℂ) * Complex.I
    Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k (β * x) * jacobiCn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((√(2 * k ^ 2 / |g|) * β : ℝ) : ℂ) *
        (JacobiElliptic.complexSn k ((β * x : ℂ) + Δ) -
          JacobiElliptic.complexSn k ((β * x : ℂ) - Δ)) := by
  intro Δ
  have h1k : 0 < 1 - k := sub_pos.mpr hk1
  have hg_pos : 0 < |g| := abs_pos.mpr hg.ne
  have hA : A = √(8 * k / (1 - k) ^ 2 / |g|) * β := by
    refine eq_sqrt_div_mul_of_sq_eq hg (by positivity) ?_ hsign
    rw [hgA]; ring
  have hcoeff : √(8 * k / (1 - k) ^ 2 / |g|) = √(2 * k ^ 2 / |g|) * (2 / (√k * (1 - k))) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, div_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
      sq_sqrt hk0.le]
    field_simp [hk0.ne', h1k.ne', hg_pos.ne']
    ring
  have hdiff := complexSn_add_sub_sub_quarterHalfShift hk0 hk1 (β * x)
  rw [Complex.ofReal_mul] at hdiff
  have hreal :
      ((A * jacobiDn k (β * x) * jacobiCn k (β * x) /
        (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
        ((√(2 * k ^ 2 / |g|) * β : ℝ) : ℂ) *
          ((2 / (√k * (1 - k)) * (jacobiDn k (β * x) * jacobiCn k (β * x) /
            (1 + k / (1 - k) * jacobiCn k (β * x) ^ 2)) : ℝ) : ℂ) := by
    exact_mod_cast (by rw [hB, hA, hcoeff]; ring :
      A * jacobiDn k (β * x) * jacobiCn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) =
        (√(2 * k ^ 2 / |g|) * β) *
          (2 / (√k * (1 - k)) * (jacobiDn k (β * x) * jacobiCn k (β * x) /
            (1 + k / (1 - k) * jacobiCn k (β * x) ^ 2))))
  rw [hdiff, hreal]
  ring

/-- Non-vacuity witness for **Solution XI** at `k = 1 / 2`, `β = 1`, `g = -1`, `B = 1`, `A = 4`,
`ω = -17 / 4`. -/
theorem solutionXI_witness :
    ∃ k B β g A ω : ℝ, 0 < k ∧ k < 1 ∧ β ≠ 0 ∧ g < 0 ∧ 0 < B ∧ A ≠ 0 ∧
      IsUncoupledNonlocalNLS g (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((A * jacobiDn k (β * x) * jacobiCn k (β * x) /
            (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, 1, -1, 4, -17 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, solutionXI_isUncoupledNonlocalNLS (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩

/-- **Solution XII** (Appendix A, Eqs. `(3.21)`–`(3.22)` with corrected
`|g| * A ^ 2 = 8 * k * β ^ 2`). -/
theorem solutionXII_isUncoupledNonlocalNLS {k B β g A ω : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hg : g < 0)
    (hB : B = k / (1 - k)) (hω : ω = (6 * k - (1 + k ^ 2)) * β ^ 2)
    (hgA : |g| * A ^ 2 = 8 * k * β ^ 2) :
    IsUncoupledNonlocalNLS g
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) := by
  have h1k := sub_ne_zero.mpr hk1.ne'; have hk_sq : k ^ 2 < 1 := by nlinarith
  have hBpos : 0 < B := by rw [hB]; exact div_pos hk0 (sub_pos.mpr hk1)
  have hΦ0 := differentiable_jacobiSn_div_one_add_mul_jacobiCn_sq hk_sq hBpos
  have hΦ1 := differentiable_deriv_jacobiSn_div_one_add_mul_jacobiCn_sq hk_sq hBpos
  obtain ⟨hf0, hf1⟩ := scaled_real_differentiable hΦ0 hΦ1 A β
  have hmain := isUncoupledNonlocalNLS_of_real_standing (g := g) (ω := ω) (ε := -1) hf0 hf1
    (fun x ↦ by simp only [mul_neg, jacobiSn_neg, jacobiCn_neg]; ring) fun x ↦ by
    have hden := rat_denom_ne_zero hBpos k (β * x); have hsn_sq := jacobiSn_sq_eq k (β * x)
    have hgA' : -g * A ^ 2 = 8 * k * β ^ 2 := by rwa [abs_of_neg hg] at hgA
    rw [scaled_real_deriv2 hΦ0 hΦ1 A β x,
      deriv2_jacobiSn_div_one_add_mul_jacobiCn_sq hk_sq hBpos (β * x),
      add_comm (B * jacobiCn k (β * x) ^ 2) 1]
    field_simp [hden]; refine mul_left_cancel₀ (pow_ne_zero 2 h1k) ?_
    set c := jacobiCn k (β * x); set sn := jacobiSn k (β * x)
    have hsn3 : sn ^ 3 = sn * (1 - c ^ 2) := by linear_combination sn * hsn_sq
    have hB1 : B * (1 - k) = k := by rw [hB]; exact div_mul_cancel₀ k h1k
    have hB2 : B ^ 2 * (1 - k) ^ 2 = k ^ 2 := by linear_combination (B * (1 - k) + k) * hB1
    rw [hω]; linear_combination (A * sn * (1 - c ^ 2) * (1 - k) ^ 2) * hgA' -
      (A * A ^ 2 * g * (1 - k) ^ 2) * hsn3 +
      (A * sn * β ^ 2 * (1 - k) *
        (6 * c ^ 4 * k ^ 2 - 10 * c ^ 2 * k ^ 2 + 6 * c ^ 2 + 2 * k ^ 2 - 2)) * hB1 +
      (A * sn * β ^ 2 * (5 * c ^ 4 * k ^ 2 - c ^ 4 - 6 * c ^ 2 * k ^ 2 + 6 * c ^ 2)) * hB2 -
      (A * sn * (6 * k - (1 + k ^ 2)) * β ^ 2 * c ^ 4) * hB2 -
      (2 * A * sn * (6 * k - (1 + k ^ 2)) * β ^ 2 * (1 - k) * c ^ 2) * hB1
  convert hmain using 3 with x t; ring

/-- Proportional lift of **Solution XII** to `IsCoupledNonlocalNLS` via `v(x,t) = α u(x,t)`. -/
theorem appendixASolutionXII_isCoupledNonlocalNLS {g₁₁ g₁₂ g₂₁ g₂₂ α k B β A ω : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂) (hk0 : 0 < k) (hk1 : k < 1)
    (hg : g₁₁ + α ^ 2 * g₁₂ < 0) (hB : B = k / (1 - k))
    (hω : ω = (6 * k - (1 + k ^ 2)) * β ^ 2)
    (hgA : |g₁₁ + α ^ 2 * g₁₂| * A ^ 2 = 8 * k * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
      (fun x t ↦ (α : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))) :=
  let hk_sq : k ^ 2 < 1 := by nlinarith
  let hBpos : 0 < B := by rw [hB]; exact div_pos hk0 (sub_pos.mpr hk1)
  isCoupledNonlocalNLS_of_real_scaled_lift hcompat
    (differentiable_jacobiSn_div_one_add_mul_jacobiCn_sq hk_sq hBpos)
    (differentiable_deriv_jacobiSn_div_one_add_mul_jacobiCn_sq hk_sq hBpos)
    (by ext x; ring) (solutionXII_isUncoupledNonlocalNLS hk0 hk1 hg hB hω hgA)

/-- Real-shift `Real.jacobiShiftParam` two-kink superposition rewrite for **Solution XII**
(for the complex-shift identity at `B = k / (1 - k)`, see
`appendixASolutionXII_complexShift_superposition`). -/
theorem appendixASolutionXII_superposition {k B β A ω Δ : ℝ}
    (hk : k ^ 2 < 1) (hB : B = Real.jacobiShiftParam k Δ) (hcn : jacobiCn k Δ ≠ 0) (x t : ℝ) :
    Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k Δ / (2 * jacobiCn k Δ) *
          (jacobiSn k (β * x + Δ) + jacobiSn k (β * x - Δ)) : ℝ) : ℂ) := by
  have hdn := (jacobiDn_pos hk Δ).ne'
  have hden := (Real.one_add_jacobiShiftParam_mul_jacobiCn_sq_pos hk (β * x) Δ).ne'
  congr 1; refine congrArg ((↑) : ℝ → ℂ) ?_
  rw [hB, Real.jacobiSn_add_jacobiSn_sub hk (β * x) Δ]; field_simp [hdn, hcn, hden]

/-- Pointwise complex-shift two-kink superposition identity for **Solution XII** (repaired
Eq. `(3.23)` at `B = k / (1 - k)` and `|g| A² = 8 k β²`): for `Δ = K(k) + i K'(k) / 2`
(satisfying `sn(Δ, k) = 1 / √k`, `complexSn_quarterHalfShift`),
`u(x, t) = i exp(i ω t) √(2 m / |g|) β [sn(β x + Δ, m) + sn(β x - Δ, m)]` for all `x, t : ℝ`.
-/
theorem appendixASolutionXII_complexShift_superposition {k B β g A ω : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hg : g < 0) (hB : B = k / (1 - k))
    (hgA : |g| * A ^ 2 = 8 * k * β ^ 2) (hsign : 0 ≤ A * β) (x t : ℝ) :
    let Δ : ℂ := (legendreK k : ℂ) + (legendreK √(1 - k ^ 2) / 2 : ℂ) * Complex.I
    Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.I * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((√(2 * k ^ 2 / |g|) * β : ℝ) : ℂ) *
        (JacobiElliptic.complexSn k ((β * x : ℂ) + Δ) +
          JacobiElliptic.complexSn k ((β * x : ℂ) - Δ)) := by
  intro Δ
  have hg_pos : 0 < |g| := abs_pos.mpr hg.ne
  have hA : A = √(8 * k / |g|) * β :=
    eq_sqrt_div_mul_of_sq_eq hg (by positivity) hgA hsign
  have hcoeff : √(8 * k / |g|) = √(2 * k ^ 2 / |g|) * (2 / √k) := by
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity), sq_sqrt hk0.le]
    field_simp [hk0.ne', hg_pos.ne']
    ring
  have hsum := complexSn_add_add_sub_quarterHalfShift hk0 hk1 (β * x)
  rw [Complex.ofReal_mul] at hsum
  rw [hsum]
  have hreal :
      ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
        ((√(2 * k ^ 2 / |g|) * β : ℝ) : ℂ) *
          ((2 / √k * (jacobiSn k (β * x) /
            (1 + k / (1 - k) * jacobiCn k (β * x) ^ 2)) : ℝ) : ℂ) := by
    exact_mod_cast (by rw [hB, hA, hcoeff]; ring :
      A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) =
        (√(2 * k ^ 2 / |g|) * β) *
          (2 / √k * (jacobiSn k (β * x) / (1 + k / (1 - k) * jacobiCn k (β * x) ^ 2))))
  rw [hreal]
  calc
    Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        (((√(2 * k ^ 2 / |g|) * β : ℝ) : ℂ) *
          ((2 / √k * (jacobiSn k (β * x) /
            (1 + k / (1 - k) * jacobiCn k (β * x) ^ 2)) : ℝ) : ℂ))
      = -(Complex.I * Complex.I) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((√(2 * k ^ 2 / |g|) * β : ℝ) : ℂ) *
          ((2 / √k * (jacobiSn k (β * x) /
            (1 + k / (1 - k) * jacobiCn k (β * x) ^ 2)) : ℝ) : ℂ)) := by
          rw [Complex.I_mul_I]; ring
    _ = Complex.I * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((√(2 * k ^ 2 / |g|) * β : ℝ) : ℂ) *
          (-Complex.I * ((2 / √k * (jacobiSn k (β * x) /
            (1 + k / (1 - k) * jacobiCn k (β * x) ^ 2)) : ℝ) : ℂ)) := by ring

/-- Non-vacuity witness for **Solution XII** at `k = 1 / 2`, `β = 1`, `g = -1`, `B = 1`, `A = 2`,
`ω = 7 / 4`. -/
theorem solutionXII_witness :
    ∃ k B β g A ω : ℝ, 0 < k ∧ k < 1 ∧ β ≠ 0 ∧ g < 0 ∧ 0 < B ∧ A ≠ 0 ∧
      IsUncoupledNonlocalNLS g (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((A * jacobiSn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, 1, -1, 2, 7 / 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, solutionXII_isUncoupledNonlocalNLS (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)⟩

/-- Complex-shift prefactor square verification for **Solutions XI and XII** (Eqs. `(3.19)` and
`(3.23)`): for `B = k / (1 - k)` (`0 < k < 1`), solving `k² sn² / (1 - k² sn²) = B` gives
`sn² = 1 / k`, `cn² = -(1 - k) / k`, and `dn² = 1 - k`; with the corrected amplitudes `(3.18)` and
`(3.22)`, the squared superposition prefactor equals `2 k² β² / |g|` (`= 2 m β² / |g|`) in both
`(3.19)` and `(3.23)`, rather than the printed `m / (2 |g|)` and `m / |g|`. -/
theorem solutionXI_XII_complexShift_prefactor_sq {k B s2 c2 d2 A₁ A₂ β g : ℝ}
    (hk0 : 0 < k) (hk1 : k < 1) (hg : g < 0)
    (hB : B = k / (1 - k)) (hs2 : s2 = 1 / k) (hc2 : c2 = -(1 - k) / k) (hd2 : d2 = 1 - k)
    (hA₁ : |g| * A₁ ^ 2 = 8 * k * β ^ 2 / (1 - k) ^ 2) (hA₂ : |g| * A₂ ^ 2 = 8 * k * β ^ 2) :
    k ^ 2 * s2 / (1 - k ^ 2 * s2) = B ∧ c2 = 1 - s2 ∧ d2 = 1 - k ^ 2 * s2 ∧
      A₁ ^ 2 * d2 ^ 2 / (4 * s2) = 2 * k ^ 2 * β ^ 2 / |g| ∧
      -(A₂ ^ 2 * d2 / (4 * c2)) = 2 * k ^ 2 * β ^ 2 / |g| := by
  have h1k := (sub_pos.mpr hk1).ne'; have hg_abs := (abs_pos_of_neg hg).ne'
  have hden : 1 - k ^ 2 * (1 / k) ≠ 0 := by
    rw [show 1 - k ^ 2 * (1 / k) = 1 - k by field_simp [hk0.ne']]; exact h1k
  rw [hB, hs2, hc2, hd2]
  refine ⟨by field_simp [hk0.ne', h1k, hden], by field_simp [hk0.ne']; ring,
    by field_simp [hk0.ne'], ?_, ?_⟩
  · rw [show A₁ ^ 2 * (1 - k) ^ 2 / (4 * (1 / k)) =
        (|g| * A₁ ^ 2) * (k * (1 - k) ^ 2 / (4 * |g|)) by field_simp [hk0.ne', hg_abs], hA₁]
    field_simp [hk0.ne', h1k, hg_abs]; ring
  · rw [show -(A₂ ^ 2 * (1 - k) / (4 * (-(1 - k) / k))) =
        (|g| * A₂ ^ 2) * (k / (4 * |g|)) by field_simp [hk0.ne', h1k, hg_abs], hA₂]
    field_simp [hk0.ne', hg_abs]; ring

/-- **Solution XIII** (Appendix A, Eqs. `(3.24)`–`(3.25)`; printed `(3.25)` omits `|g|` on the
LHS and prints factor `2` instead of `8`, exact is
`|g| * A ^ 2 = 8 * (1 - √(1 - k ^ 2)) ^ 2 * β ^ 2 / √(1 - k ^ 2)`). -/
theorem solutionXIII_isUncoupledNonlocalNLS {k B β g A ω : ℝ}
    (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (hg : g < 0)
    (hB : B = (1 - √(1 - k ^ 2)) / √(1 - k ^ 2))
    (hω : ω = (2 - k ^ 2 - 6 * √(1 - k ^ 2)) * β ^ 2)
    (hgA : |g| * A ^ 2 = 8 * (1 - √(1 - k ^ 2)) ^ 2 * β ^ 2 / √(1 - k ^ 2)) :
    IsUncoupledNonlocalNLS g
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) * jacobiCn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) := by
  have hBpos := halfQuarterShift_pos hk0 hk1 hB
  have hΦ0 := differentiable_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk1 hBpos
  have hΦ1 := differentiable_deriv_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk1 hBpos
  obtain ⟨hf0, hf1⟩ := scaled_real_differentiable hΦ0 hΦ1 A β
  have hmain := isUncoupledNonlocalNLS_of_real_standing (g := g) (ω := ω) (ε := -1) hf0 hf1
    (fun x ↦ by simp only [mul_neg, jacobiSn_neg, jacobiCn_neg]; ring) fun x ↦ by
    have hr := sqrt_pos.mpr (sub_pos.mpr hk1); have hr_sq := sq_sqrt (sub_nonneg.mpr hk1.le)
    have hden := rat_denom_ne_zero hBpos k (β * x); have hsn_sq := jacobiSn_sq_eq k (β * x)
    have hgA' : -g * A ^ 2 * √(1 - k ^ 2) = 8 * (1 - √(1 - k ^ 2)) ^ 2 * β ^ 2 := by
      rw [abs_of_neg hg] at hgA; exact (eq_div_iff hr.ne').mp hgA
    rw [scaled_real_deriv2 hΦ0 hΦ1 A β x,
      deriv2_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk1 hBpos (β * x),
      add_comm (B * jacobiCn k (β * x) ^ 2) 1]
    field_simp [hden]; refine mul_left_cancel₀ (pow_ne_zero 2 hr.ne') ?_
    set c := jacobiCn k (β * x); set sn := jacobiSn k (β * x); set r := √(1 - k ^ 2)
    have hr3 : r ^ 3 = r * (1 - k ^ 2) := by linear_combination r * hr_sq
    have hB1 : B * r = 1 - r := by rw [hB]; exact div_mul_cancel₀ (1 - r) hr.ne'
    have hB2 : B ^ 2 * r ^ 2 = (1 - r) ^ 2 := by linear_combination (B * r + (1 - r)) * hB1
    rw [hω]; linear_combination (A * c * sn * (1 - c ^ 2) * c ^ 2 * r) * hgA' -
      (A ^ 3 * c ^ 3 * sn * g * r ^ 2) * hsn_sq +
      (A * c * sn * β ^ 2 * r *
        (2 * c ^ 4 * k ^ 2 - 10 * c ^ 2 * k ^ 2 + 4 * c ^ 2 + 6 * k ^ 2 - 6)) * hB1 +
      (A * c * sn * β ^ 2 * (c ^ 4 * k ^ 2 - 2 * c ^ 2 * k ^ 2 + 2 * c ^ 2)) * hB2 -
      (A * c * sn * (2 - k ^ 2 - 6 * r) * β ^ 2 * c ^ 4) * hB2 -
      (2 * A * c * sn * (2 - k ^ 2 - 6 * r) * β ^ 2 * r * c ^ 2) * hB1 +
      (A * c * sn * β ^ 2 * (c ^ 4 - 2 * c ^ 2 - 5)) * hr_sq +
      (A * β ^ 2 * c * sn * (6 - 4 * c ^ 2 - 2 * c ^ 4)) * hr3 +
      (A * β ^ 2 * c * sn * (5 + c ^ 4)) * hr_sq
  convert hmain using 3 with x t; ring

/-- Proportional lift of **Solution XIII** to `IsCoupledNonlocalNLS` via `v(x,t) = α u(x,t)`. -/
theorem appendixASolutionXIII_isCoupledNonlocalNLS {g₁₁ g₁₂ g₂₁ g₂₂ α k B β A ω : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂)
    (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (hg : g₁₁ + α ^ 2 * g₁₂ < 0)
    (hB : B = (1 - √(1 - k ^ 2)) / √(1 - k ^ 2))
    (hω : ω = (2 - k ^ 2 - 6 * √(1 - k ^ 2)) * β ^ 2)
    (hgA : |g₁₁ + α ^ 2 * g₁₂| * A ^ 2 = 8 * (1 - √(1 - k ^ 2)) ^ 2 * β ^ 2 / √(1 - k ^ 2)) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) * jacobiCn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
      (fun x t ↦ (α : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) * jacobiCn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))) :=
  let hBpos := halfQuarterShift_pos hk0 hk1 hB
  isCoupledNonlocalNLS_of_real_scaled_lift hcompat
    (differentiable_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk1 hBpos)
    (differentiable_deriv_jacobiSn_mul_jacobiCn_div_one_add_mul_jacobiCn_sq hk1 hBpos)
    (by ext x; ring) (solutionXIII_isUncoupledNonlocalNLS hk0 hk1 hg hB hω hgA)

/-- Half-quarter-period two-pulse superposition rewrite for **Solution XIII** (Eq. `(3.26)` with
corrected amplitude `√(2 / |g|) * β`). -/
theorem appendixASolutionXIII_superposition {k B β g A ω : ℝ}
    (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1) (hg : g < 0) (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hB : B = (1 - √(1 - k ^ 2)) / √(1 - k ^ 2))
    (hgA : |g| * A ^ 2 = 8 * (1 - √(1 - k ^ 2)) ^ 2 * β ^ 2 / √(1 - k ^ 2)) (x t : ℝ) :
    Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiSn k (β * x) * jacobiCn k (β * x) /
          (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((√(2 / |g|) * β *
          (jacobiDn k (β * x - legendreK k / 2) -
            jacobiDn k (β * x + legendreK k / 2)) : ℝ) : ℂ) := by
  set Δ := legendreK k / 2
  have hk_ne := sq_pos_iff.mp hk0; have hr := sqrt_pos.mpr (sub_pos.mpr hk1)
  have h1r : 0 < 1 + √(1 - k ^ 2) := by positivity
  have h1mr := one_sub_sqrt_one_sub_sq_pos hk0 hk1
  have hB' : B = Real.jacobiShiftParam k Δ := hB.trans (jacobiShiftParam_legendreK_div_two hk1).symm
  have hdn := (jacobiDn_pos hk1 Δ).ne'
  have hden := (Real.one_add_jacobiShiftParam_mul_jacobiCn_sq_pos hk1 (β * x) Δ).ne'
  have hsn : 0 < jacobiSn k Δ := by rw [Real.jacobiSn_legendreK_div_two hk1]; positivity
  have hcn : 0 < jacobiCn k Δ := by
    rw [Real.jacobiCn_legendreK_div_two hk1]; exact sqrt_pos.mpr (div_pos hr h1r)
  congr 1; refine congrArg ((↑) : ℝ → ℂ) ?_
  rw [hB', Real.jacobiDn_sub_sub_jacobiDn_add hk1 (β * x) Δ]
  rw [show A * jacobiSn k (β * x) * jacobiCn k (β * x) /
      (1 + Real.jacobiShiftParam k Δ * jacobiCn k (β * x) ^ 2) =
      (A * jacobiDn k Δ ^ 2 / (2 * k ^ 2 * jacobiCn k Δ * jacobiSn k Δ)) *
      (2 * k ^ 2 * jacobiSn k (β * x) * jacobiCn k (β * x) * jacobiSn k Δ * jacobiCn k Δ /
        (jacobiDn k Δ ^ 2 * (1 + Real.jacobiShiftParam k Δ * jacobiCn k (β * x) ^ 2))) by
    field_simp [hk_ne, hdn, hsn.ne', hcn.ne', hden]]
  congr 1
  rw [← sqrt_sq (by positivity : 0 ≤ A * jacobiDn k Δ ^ 2 /
      (2 * k ^ 2 * jacobiCn k Δ * jacobiSn k Δ)), ← sqrt_sq (by positivity : 0 ≤ √(2 / |g|) * β)]
  refine congrArg Real.sqrt ?_
  rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow (√(2 / |g|)) β 2,
    sq_sqrt (div_nonneg (by norm_num) (abs_nonneg g)), Real.jacobiDn_legendreK_div_two hk1,
    sq_sqrt hr.le, Real.jacobiSn_legendreK_div_two_sq hk1, Real.jacobiCn_legendreK_div_two_sq hk1,
    sq_sqrt (sub_nonneg.mpr hk1.le)]
  have hgA' := (eq_div_iff hr.ne').mp hgA
  field_simp [abs_ne_zero.mpr hg.ne, hr.ne', h1r.ne', hk0.ne', h1mr.ne']
  have hr_sq := sq_sqrt (sub_nonneg.mpr hk1.le); set r := √(1 - k ^ 2)
  linear_combination (r * (1 + r) ^ 2) * hgA' -
    (8 * β ^ 2 * r * (1 - r ^ 2 + k ^ 2) + A ^ 2 * |g| * (1 + r) ^ 2) * hr_sq

/-- Non-vacuity witness for **Solution XIII** at `k = 1 / 2`, `β = 1`, `g = -1`. -/
theorem solutionXIII_witness :
    ∃ k B β g A ω : ℝ, 0 < k ^ 2 ∧ k ^ 2 < 1 ∧ β ≠ 0 ∧ g < 0 ∧ 0 < B ∧ A ≠ 0 ∧
      IsUncoupledNonlocalNLS g (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((A * jacobiSn k (β * x) * jacobiCn k (β * x) /
            (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) := by
  set k : ℝ := 1 / 2
  have hk0 : 0 < k ^ 2 := by norm_num [k]
  have hk1 : k ^ 2 < 1 := by norm_num [k]
  have hr := sqrt_pos.mpr (sub_pos.mpr hk1); have h1mr := one_sub_sqrt_one_sub_sq_pos hk0 hk1
  set B : ℝ := (1 - √(1 - k ^ 2)) / √(1 - k ^ 2)
  set A : ℝ := √(8 * (1 - √(1 - k ^ 2)) ^ 2 / √(1 - k ^ 2))
  have hgA : |(-1 : ℝ)| * A ^ 2 = 8 * (1 - √(1 - k ^ 2)) ^ 2 * 1 ^ 2 / √(1 - k ^ 2) := by
    simp only [abs_neg, abs_one, one_mul, one_pow, mul_one, A]
    exact sq_sqrt (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hr.le)
  exact ⟨k, B, 1, -1, A, (2 - k ^ 2 - 6 * √(1 - k ^ 2)) * 1 ^ 2, hk0, hk1, one_ne_zero,
    by norm_num, div_pos h1mr hr,
    (sqrt_pos.mpr (div_pos (mul_pos (by norm_num) (sq_pos_of_pos h1mr)) hr)).ne',
    solutionXIII_isUncoupledNonlocalNLS hk0 hk1 (by norm_num) rfl rfl hgA⟩

/-- **Solution XIV** (Appendix A, Eqs. `(3.27)`–`(3.28)`; printed `(3.28)` omits `g` on the LHS
and omits factor `2`, exact is `g * A ^ 2 = 8 * β ^ 2 / √(1 - k ^ 2)`). -/
theorem solutionXIV_isUncoupledNonlocalNLS {k B β g A ω : ℝ}
    (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hB : B = (1 - √(1 - k ^ 2)) / √(1 - k ^ 2))
    (hω : ω = (2 - k ^ 2 + 6 * √(1 - k ^ 2)) * β ^ 2)
    (hgA : g * A ^ 2 = 8 * β ^ 2 / √(1 - k ^ 2)) :
    IsUncoupledNonlocalNLS g
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) := by
  have hBpos := halfQuarterShift_pos hk0 hk1 hB
  have hΦ0 := differentiable_jacobiDn_div_one_add_mul_jacobiCn_sq hk1 hBpos
  have hΦ1 := differentiable_deriv_jacobiDn_div_one_add_mul_jacobiCn_sq hk1 hBpos
  obtain ⟨hf0, hf1⟩ := scaled_real_differentiable hΦ0 hΦ1 A β
  have hmain := isUncoupledNonlocalNLS_of_real_standing (g := g) (ω := ω) (ε := 1) hf0 hf1
    (fun x ↦ by simp only [mul_neg, jacobiDn_neg, jacobiCn_neg, one_mul]) fun x ↦ by
    have hr := sqrt_pos.mpr (sub_pos.mpr hk1); have hr_sq := sq_sqrt (sub_nonneg.mpr hk1.le)
    have hden := rat_denom_ne_zero hBpos k (β * x); have hdn_sq := jacobiDn_sq_eq hk1.le (β * x)
    have hgA' : g * A ^ 2 * √(1 - k ^ 2) = 8 * β ^ 2 := (eq_div_iff hr.ne').mp hgA
    rw [scaled_real_deriv2 hΦ0 hΦ1 A β x,
      deriv2_jacobiDn_div_one_add_mul_jacobiCn_sq hk1 hBpos (β * x),
      add_comm (B * jacobiCn k (β * x) ^ 2) 1]
    field_simp [hden]; refine mul_left_cancel₀ (pow_ne_zero 2 hr.ne') ?_
    set c := jacobiCn k (β * x); set d := jacobiDn k (β * x); set r := √(1 - k ^ 2)
    have hr3 : r ^ 3 = r * (1 - k ^ 2) := by linear_combination r * hr_sq
    have hB1 : B * r = 1 - r := by rw [hB]; exact div_mul_cancel₀ (1 - r) hr.ne'
    have hB2 : B ^ 2 * r ^ 2 = (1 - r) ^ 2 := by linear_combination (B * r + (1 - r)) * hB1
    rw [hω]; linear_combination (A * d * (1 - k ^ 2 + k ^ 2 * c ^ 2) * r) * hgA' +
      (A ^ 3 * d * g * r ^ 2) * hdn_sq +
      (A * d * β ^ 2 * r *
        (6 * c ^ 4 * k ^ 2 - 10 * c ^ 2 * k ^ 2 + 4 * c ^ 2 + 2 * k ^ 2 - 2)) * hB1 +
      (A * d * β ^ 2 * (5 * c ^ 4 * k ^ 2 - 4 * c ^ 4 - 6 * c ^ 2 * k ^ 2 + 6 * c ^ 2)) * hB2 -
      (A * d * (2 - k ^ 2 + 6 * r) * β ^ 2 * c ^ 4) * hB2 -
      (2 * A * d * (2 - k ^ 2 + 6 * r) * β ^ 2 * r * c ^ 2) * hB1 +
      (A * d * β ^ 2 * (5 * c ^ 4 - 6 * c ^ 2 + 1)) * hr_sq +
      (A * β ^ 2 * d * (-6 + 12 * c ^ 2 - 6 * c ^ 4)) * hr3 +
      (A * β ^ 2 * d * (-1 + c ^ 4)) * hr_sq
  convert hmain using 3 with x t; ring

/-- Proportional lift of **Solution XIV** to `IsCoupledNonlocalNLS` via `v(x,t) = α u(x,t)`. -/
theorem appendixASolutionXIV_isCoupledNonlocalNLS {g₁₁ g₁₂ g₂₁ g₂₂ α k B β A ω : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂) (hk0 : 0 < k ^ 2) (hk1 : k ^ 2 < 1)
    (hB : B = (1 - √(1 - k ^ 2)) / √(1 - k ^ 2))
    (hω : ω = (2 - k ^ 2 + 6 * √(1 - k ^ 2)) * β ^ 2)
    (hgA : (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = 8 * β ^ 2 / √(1 - k ^ 2)) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))
      (fun x t ↦ (α : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ))) :=
  let hBpos := halfQuarterShift_pos hk0 hk1 hB
  isCoupledNonlocalNLS_of_real_scaled_lift hcompat
    (differentiable_jacobiDn_div_one_add_mul_jacobiCn_sq hk1 hBpos)
    (differentiable_deriv_jacobiDn_div_one_add_mul_jacobiCn_sq hk1 hBpos)
    (by ext x; ring) (solutionXIV_isUncoupledNonlocalNLS hk0 hk1 hB hω hgA)

/-- Half-quarter-period two-pulse superposition rewrite for **Solution XIV** (Eq. `(3.29)` with
corrected amplitude `√(2 / g) * β`). -/
theorem appendixASolutionXIV_superposition {k B β g A ω : ℝ}
    (hk1 : k ^ 2 < 1) (hg : 0 < g) (hA : 0 ≤ A) (hβ : 0 ≤ β)
    (hB : B = (1 - √(1 - k ^ 2)) / √(1 - k ^ 2))
    (hgA : g * A ^ 2 = 8 * β ^ 2 / √(1 - k ^ 2)) (x t : ℝ) :
    Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((√(2 / g) * β *
          (jacobiDn k (β * x + legendreK k / 2) +
            jacobiDn k (β * x - legendreK k / 2)) : ℝ) : ℂ) := by
  set Δ := legendreK k / 2; have hr := sqrt_pos.mpr (sub_pos.mpr hk1)
  have hB' : B = Real.jacobiShiftParam k Δ := hB.trans (jacobiShiftParam_legendreK_div_two hk1).symm
  have hdn := jacobiDn_pos hk1 Δ
  have hden := (Real.one_add_jacobiShiftParam_mul_jacobiCn_sq_pos hk1 (β * x) Δ).ne'
  congr 1; refine congrArg ((↑) : ℝ → ℂ) ?_
  rw [hB', Real.jacobiDn_add_jacobiDn_sub hk1 (β * x) Δ]
  rw [show A * jacobiDn k (β * x) / (1 + Real.jacobiShiftParam k Δ * jacobiCn k (β * x) ^ 2) =
      (A * jacobiDn k Δ / 2) * (2 * jacobiDn k (β * x) / (jacobiDn k Δ *
        (1 + Real.jacobiShiftParam k Δ * jacobiCn k (β * x) ^ 2))) by field_simp [hdn.ne', hden]]
  congr 1
  rw [← sqrt_sq (by positivity : 0 ≤ A * jacobiDn k Δ / 2),
    ← sqrt_sq (by positivity : 0 ≤ √(2 / g) * β)]
  refine congrArg Real.sqrt ?_
  rw [div_pow, mul_pow, mul_pow, sq_sqrt (div_nonneg (by norm_num) hg.le),
    Real.jacobiDn_legendreK_div_two hk1, sq_sqrt hr.le]
  have hgA' := (eq_div_iff hr.ne').mp hgA
  field_simp [hg.ne']; linear_combination hgA'

/-- Non-vacuity witness for **Solution XIV** at `k = 1 / 2`, `β = 1`, `g = 1`. -/
theorem solutionXIV_witness :
    ∃ k B β g A ω : ℝ, 0 < k ^ 2 ∧ k ^ 2 < 1 ∧ β ≠ 0 ∧ 0 < g ∧ 0 < B ∧ A ≠ 0 ∧
      IsUncoupledNonlocalNLS g (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((A * jacobiDn k (β * x) / (1 + B * jacobiCn k (β * x) ^ 2) : ℝ) : ℂ)) := by
  set k : ℝ := 1 / 2
  have hk0 : 0 < k ^ 2 := by norm_num [k]
  have hk1 : k ^ 2 < 1 := by norm_num [k]
  have hr := sqrt_pos.mpr (sub_pos.mpr hk1); have h1mr := one_sub_sqrt_one_sub_sq_pos hk0 hk1
  set B : ℝ := (1 - √(1 - k ^ 2)) / √(1 - k ^ 2); set A : ℝ := √(8 / √(1 - k ^ 2))
  have hgA : (1 : ℝ) * A ^ 2 = 8 * 1 ^ 2 / √(1 - k ^ 2) := by
    simp only [one_mul, one_pow, mul_one, A]; exact sq_sqrt (div_nonneg (by norm_num) hr.le)
  exact ⟨k, B, 1, 1, A, (2 - k ^ 2 + 6 * √(1 - k ^ 2)) * 1 ^ 2, hk0, hk1, one_ne_zero,
    zero_lt_one, div_pos h1mr hr, (sqrt_pos.mpr (div_pos (by norm_num) hr)).ne',
    solutionXIV_isUncoupledNonlocalNLS hk0 hk1 rfl rfl hgA⟩

end Papers.arxiv_2209_06976
