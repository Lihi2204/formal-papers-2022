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

import Papers.arxiv_2209_06976.EllipticCalculus
import PaperLib.Analysis.SpecialFunctions.JacobiElliptic.QuarterPeriod

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix A: Proportional Reduction and Solutions I–IV (Breathers and Solitons)

Formalizes the proportionality reduction (Eqs. `(3.1)`–`(3.2)`) and Solutions I–IV
(Eqs. `(3.3)`–`(3.7)`) of Appendix A ("Solutions of a Coupled Ablowitz-Musslimani nonlocal NLS
Model when `v(x,t) ∝ u(x,t)`") in Khare–Saxena (`arXiv:2209.06976v1`) under standard Lean axioms,
together with shared standing-wave helpers used by `AppendixNLSPeriodic`.

## Main declarations

* `Papers.arxiv_2209_06976.appendixA_proportional_lift`:
  proportionality reduction lifting `IsUncoupledNonlocalNLS` to `IsCoupledNonlocalNLS`.
* `Papers.arxiv_2209_06976.solutionI_isUncoupledNonlocalNLS`, `solutionI_isCoupledNonlocalNLS`,
  `solutionI_quarterPeriod_superposition`, `solutionI_witness`: Solution I (`(3.3)`–`(3.4)`).
* `Papers.arxiv_2209_06976.solutionII_isUncoupledNonlocalNLS`, `solutionII_isCoupledNonlocalNLS`,
  `solutionII_witness`: Solution II, Peregrine soliton (`(3.5)`).
* `Papers.arxiv_2209_06976.solutionIII_isUncoupledNonlocalNLS`,
  `solutionIII_isCoupledNonlocalNLS`, `solutionIII_witness`: Solution III, Akhmediev breather
  (`(3.6)`).
* `Papers.arxiv_2209_06976.solutionIV_isUncoupledNonlocalNLS`, `solutionIV_isCoupledNonlocalNLS`,
  `solutionIV_witness`: Solution IV, Kuznetsov–Ma soliton (`(3.7)`).

## Source correspondence

* `main.tex` (v1), Appendix A (`m = k ^ 2`):
  - Eqs. `(3.1)`–`(3.2)`: `appendixA_proportional_lift`.
  - Eqs. `(3.3)`–`(3.7)`: Solutions I–IV.

## Formalization Notes

* Eq. `(3.4)` (Solution I): prints `g A^2 = \beta^2`; exact is `g A^2 = 2 \beta^2`.
* Eqs. `(3.5)`–`(3.7)` (Solutions II–IV): print prefactor `1 / \sqrt{2g}` instead of
  `1 / \sqrt{g}`, and Eq. `(3.6)` omits `1 - \sqrt{2}[\dots\sinh\theta]`.
-/

public section

namespace Papers.arxiv_2209_06976

open Real TauCeti.Real

/-! ### Proportionality reduction and shared standing-wave helpers -/

/-- Proportionality reduction (Appendix A, Eqs. `(3.1)`–`(3.2)`): when `v(x,t) = α u(x,t)` and
`g₁₁ + α² g₁₂ = g₂₁ + α² g₂₂`, any twice-differentiable solution `u` of `IsUncoupledNonlocalNLS`
lifts to a solution `(u, α u)` of `IsCoupledNonlocalNLS`. -/
theorem appendixA_proportional_lift {g₁₁ g₁₂ g₂₁ g₂₂ α : ℝ} {u : ℝ → ℝ → ℂ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂)
    (hu_t : ∀ x : ℝ, Differentiable ℝ (u x))
    (hu_x : ∀ t : ℝ, Differentiable ℝ (fun ξ ↦ u ξ t))
    (hu_xx : ∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ u ξ t)))
    (hunc : IsUncoupledNonlocalNLS (g₁₁ + α ^ 2 * g₁₂) u) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂ u (fun x t ↦ (α : ℂ) * u x t) :=
  isCoupledNonlocalNLS_proportional hcompat hu_t hu_x hu_xx hunc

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

private lemma deriv_const_mul_ofReal {f : ℝ → ℝ} (hf : Differentiable ℝ f) (c : ℂ) (x : ℝ) :
    deriv (fun ξ : ℝ ↦ c * (f ξ : ℂ)) x = c * ((deriv f x : ℝ) : ℂ) :=
  (((hf x).hasDerivAt.ofReal_comp).const_mul c).deriv

/-- Differentiability obligations for a real standing-wave ansatz `exp(i ω t) f(x)`. -/
theorem real_standing_differentiable {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf1 : Differentiable ℝ (deriv f)) (ω : ℝ) :
    (∀ x : ℝ, Differentiable ℝ
        (fun t : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f x : ℂ))) ∧
      (∀ t : ℝ, Differentiable ℝ
        (fun x : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f x : ℂ))) ∧
      (∀ t : ℝ, Differentiable ℝ
        (deriv (fun x : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f x : ℂ)))) := by
  refine ⟨fun x t ↦ ((hasDerivAt_cexp_i_mul ω t).mul_const (f x : ℂ)).differentiableAt,
    fun t x ↦ (Complex.ofRealCLM.differentiableAt.comp x (hf x)).const_mul _, fun t ↦ ?_⟩
  rw [funext (deriv_const_mul_ofReal hf _)]
  exact fun x ↦ (Complex.ofRealCLM.differentiableAt.comp x (hf1 x)).const_mul _

/-- Real standing-wave reduction for `IsUncoupledNonlocalNLS`. -/
theorem isUncoupledNonlocalNLS_of_real_standing {g ω ε : ℝ} {f : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf1 : Differentiable ℝ (deriv f))
    (hpar : ∀ x : ℝ, f (-x) = ε * f x)
    (hode : ∀ x : ℝ, deriv (deriv f) x = ω * f x - g * ε * f x ^ 3) :
    IsUncoupledNonlocalNLS g
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f x : ℂ)) where
  u_diff_t := (real_standing_differentiable hf hf1 ω).1
  u_diff_x := (real_standing_differentiable hf hf1 ω).2.1
  u_diff_xx := (real_standing_differentiable hf hf1 ω).2.2
  pde := by
    intro x t
    set e : ℂ := Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
    have ht : deriv (fun τ : ℝ ↦ Complex.exp (Complex.I * (ω : ℂ) * (τ : ℂ)) * (f x : ℂ)) t =
        Complex.I * (ω : ℂ) * e * (f x : ℂ) :=
      ((hasDerivAt_cexp_i_mul ω t).mul_const (f x : ℂ)).deriv
    have hxx : deriv (deriv (fun ξ : ℝ ↦ e * (f ξ : ℂ))) x =
        e * ((deriv (deriv f) x : ℝ) : ℂ) := by
      rw [funext (deriv_const_mul_ofReal hf e), deriv_const_mul_ofReal hf1 e x]
    have he : e * starRingEnd ℂ e = 1 := cexp_i_mul_star ω t
    rw [ht, hxx, congrArg (fun r : ℝ ↦ (r : ℂ)) (hode x)]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, hpar x,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow]
    have hI : Complex.I * (Complex.I * (ω : ℂ) * e * (f x : ℂ)) = -(ω : ℂ) * e * (f x : ℂ) := by
      calc Complex.I * (Complex.I * (ω : ℂ) * e * (f x : ℂ))
          = (Complex.I * Complex.I) * (ω : ℂ) * e * (f x : ℂ) := by ring
        _ = -(ω : ℂ) * e * (f x : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hI]; linear_combination ((g : ℂ) * (ε : ℂ) * (f x : ℂ) ^ 3 * e) * he

/-- Proportional lift of a real standing wave to `IsCoupledNonlocalNLS`. -/
theorem isCoupledNonlocalNLS_of_real_standing_proportional
    {g₁₁ g₁₂ g₂₁ g₂₂ α ω ε : ℝ} {f : ℝ → ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂)
    (hf : Differentiable ℝ f) (hf1 : Differentiable ℝ (deriv f))
    (hpar : ∀ x : ℝ, f (-x) = ε * f x)
    (hode : ∀ x : ℝ, deriv (deriv f) x = ω * f x - (g₁₁ + α ^ 2 * g₁₂) * ε * f x ^ 3) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f x : ℂ))
      (fun x t ↦ (α : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * (f x : ℂ))) := by
  obtain ⟨h1, h2, h3⟩ := real_standing_differentiable hf hf1 ω
  exact appendixA_proportional_lift hcompat h1 h2 h3
    (isUncoupledNonlocalNLS_of_real_standing hf hf1 hpar hode)

/-- Twice-differentiability of `x ↦ A * Φ (β * x)`. -/
theorem scaled_real_differentiable {Φ : ℝ → ℝ} (hΦ0 : Differentiable ℝ Φ)
    (hΦ1 : Differentiable ℝ (deriv Φ)) (A β : ℝ) :
    Differentiable ℝ (fun x ↦ A * Φ (β * x)) ∧
      Differentiable ℝ (deriv (fun x ↦ A * Φ (β * x))) := by
  refine ⟨(differentiable_const A).mul (hΦ0.comp (differentiable_id.const_mul β)), ?_⟩
  have hd : deriv (fun x ↦ A * Φ (β * x)) = fun x ↦ A * β * deriv Φ (β * x) := by
    ext x
    have hlin : HasDerivAt (fun y : ℝ ↦ β * y) (β * 1) x := (hasDerivAt_id x).const_mul β
    simpa [Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using
      (((hΦ0 (β * x)).hasDerivAt.comp x hlin).const_mul A).deriv
  rw [hd]; exact (differentiable_const (A * β)).mul (hΦ1.comp (differentiable_id.const_mul β))

/-- Second derivative scaling rule for `ξ ↦ A * Φ (β * ξ)`. -/
theorem scaled_real_deriv2 {Φ : ℝ → ℝ} (hΦ0 : Differentiable ℝ Φ)
    (hΦ1 : Differentiable ℝ (deriv Φ)) (A β x : ℝ) :
    deriv (deriv (fun ξ ↦ A * Φ (β * ξ))) x = A * β ^ 2 * deriv (deriv Φ) (β * x) := by
  have hd1 : deriv (fun ξ ↦ A * Φ (β * ξ)) = fun ξ ↦ A * deriv (fun y ↦ Φ (β * y)) ξ :=
    funext fun ξ ↦ deriv_const_mul A ((hΦ0.comp (differentiable_id.const_mul β)) ξ)
  have hd_diff : Differentiable ℝ (deriv (fun y ↦ Φ (β * y))) := by
    have hfn : deriv (fun y ↦ Φ (β * y)) = fun y ↦ β * deriv Φ (β * y) := by
      ext y
      have hlin : HasDerivAt (fun z : ℝ ↦ β * z) (β * 1) y := (hasDerivAt_id y).const_mul β
      simpa [Function.comp_def, mul_comm] using ((hΦ0 (β * y)).hasDerivAt.comp y hlin).deriv
    rw [hfn]; exact (differentiable_const β).mul (hΦ1.comp (differentiable_id.const_mul β))
  rw [hd1, deriv_const_mul A (hd_diff x), deriv2_comp_mul Φ hΦ0 hΦ1 β x]; ring

private lemma hasDerivAt_const_add_mul_div {N D : ℝ → ℂ} {N' D' : ℂ} {s : ℝ}
    (a b : ℂ) (hN : HasDerivAt N N' s) (hD : HasDerivAt D D' s) (hDs : D s ≠ 0) :
    HasDerivAt (fun y ↦ a + b * (N y / D y)) (b * ((N' * D s - N s * D') / D s ^ 2)) s :=
  ((hN.div hD hDs).const_mul b).const_add a

private lemma hasDerivAt_mul_div_sq {N D : ℝ → ℂ} {N' D' : ℂ} {s : ℝ}
    (b : ℂ) (hN : HasDerivAt N N' s) (hD : HasDerivAt D D' s) (hDs : D s ≠ 0) :
    HasDerivAt (fun y ↦ b * (N y / D y ^ 2))
      (b * ((N' * D s ^ 2 - N s * (2 * D s * D')) / D s ^ 4)) s := by
  have hD2 : HasDerivAt (fun y ↦ D y ^ 2) (2 * D s * D') s := by
    convert hD.pow 2 using 1; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  convert (hN.div hD2 (pow_ne_zero 2 hDs)).const_mul b using 2; ring

/-! ### Solution I (`(3.3)`–`(3.4)`) -/

private noncomputable abbrev solIProfile (k β A B x : ℝ) : ℝ :=
  A * jacobiDn k (β * x) + (B * √(1 - k ^ 2)) * (1 / jacobiDn k (β * x))

private lemma solIProfile_differentiable {k : ℝ} (hk : k ^ 2 < 1) (β A B : ℝ) :
    Differentiable ℝ (solIProfile k β A B) ∧ Differentiable ℝ (deriv (solIProfile k β A B)) := by
  obtain ⟨h10, h11⟩ := scaled_real_differentiable
    (differentiable_jacobiDn hk) (differentiable_deriv_jacobiDn hk) A β
  obtain ⟨h20, h21⟩ := scaled_real_differentiable
    (differentiable_inv_jacobiDn hk) (differentiable_deriv_inv_jacobiDn hk) (B * √(1 - k ^ 2)) β
  refine ⟨h10.add h20, ?_⟩
  have hd : deriv (solIProfile k β A B) =
      fun x ↦ deriv (fun ξ ↦ A * jacobiDn k (β * ξ)) x +
        deriv (fun ξ ↦ (B * √(1 - k ^ 2)) * (1 / jacobiDn k (β * ξ))) x :=
    funext fun x ↦ deriv_fun_add (h10 x) (h20 x)
  rw [hd]; exact h11.add h21

private lemma solIProfile_ode {k β g A B s ω : ℝ} (hk : k ^ 2 < 1) (hs : s ^ 2 = 1)
    (hgA : g * A ^ 2 = 2 * β ^ 2) (hB : B = s * A)
    (hω : ω = (2 - k ^ 2 + 6 * s * √(1 - k ^ 2)) * β ^ 2) (x : ℝ) :
    deriv (deriv (solIProfile k β A B)) x =
      ω * solIProfile k β A B x - g * 1 * solIProfile k β A B x ^ 3 := by
  have hdn : jacobiDn k (β * x) ≠ 0 := (jacobiDn_pos hk (β * x)).ne'
  have hr_sq : √(1 - k ^ 2) ^ 2 = 1 - k ^ 2 := sq_sqrt (sub_nonneg.mpr hk.le)
  have hc_sq : k ^ 2 * jacobiCn k (β * x) ^ 2 = jacobiDn k (β * x) ^ 2 - (1 - k ^ 2) := by
    have hs_eq : jacobiSn k (β * x) ^ 2 = 1 - jacobiCn k (β * x) ^ 2 := by
      linear_combination jacobiSn_sq_add_jacobiCn_sq k (β * x)
    linear_combination -jacobiDn_sq hk.le (β * x) + k ^ 2 * hs_eq
  obtain ⟨h10, h11⟩ := scaled_real_differentiable
    (differentiable_jacobiDn hk) (differentiable_deriv_jacobiDn hk) A β
  obtain ⟨h20, h21⟩ := scaled_real_differentiable
    (differentiable_inv_jacobiDn hk) (differentiable_deriv_inv_jacobiDn hk) (B * √(1 - k ^ 2)) β
  have hd1 : deriv (solIProfile k β A B) =
      fun ξ ↦ deriv (fun y ↦ A * jacobiDn k (β * y)) ξ +
        deriv (fun y ↦ (B * √(1 - k ^ 2)) * (1 / jacobiDn k (β * y))) ξ :=
    funext fun ξ ↦ deriv_fun_add (h10 ξ) (h20 ξ)
  rw [hd1, deriv_fun_add (h11 x) (h21 x),
    scaled_real_deriv2 (differentiable_jacobiDn hk) (differentiable_deriv_jacobiDn hk) A β x,
    scaled_real_deriv2 (differentiable_inv_jacobiDn hk)
      (differentiable_deriv_inv_jacobiDn hk) (B * √(1 - k ^ 2)) β x,
    deriv2_jacobiDn hk (β * x), deriv2_inv_jacobiDn hk (β * x)]
  field_simp [hdn]
  set d := jacobiDn k (β * x); set r := √(1 - k ^ 2)
  have hr3 : r ^ 3 = r * (1 - k ^ 2) := by linear_combination r * hr_sq
  have hs3 : s ^ 3 = s := by linear_combination s * hs
  rw [hB, hω]
  linear_combination (A * (d ^ 2 + s * r) ^ 3) * hgA +
    (-2 * A * β ^ 2 * d ^ 4 + s * r * A * β ^ 2 * (2 - k ^ 2)) * hc_sq +
    (2 * A * β ^ 2 * s ^ 3) * hr3 + (2 * A * β ^ 2 * (1 - k ^ 2) * r) * hs3

/-- **Solution I** (Appendix A, Eqs. `(3.3)`–`(3.4)` with corrected `g * A ^ 2 = 2 * β ^ 2`). -/
theorem solutionI_isUncoupledNonlocalNLS {k β g A B s ω : ℝ}
    (hk : k ^ 2 < 1) (hs : s ^ 2 = 1)
    (hgA : g * A ^ 2 = 2 * β ^ 2) (hB : B = s * A)
    (hω : ω = (2 - k ^ 2 + 6 * s * √(1 - k ^ 2)) * β ^ 2) :
    IsUncoupledNonlocalNLS g
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k (β * x) + B * √(1 - k ^ 2) / jacobiDn k (β * x) : ℝ) : ℂ)) := by
  obtain ⟨hf0, hf1⟩ := solIProfile_differentiable hk β A B
  have hmain := isUncoupledNonlocalNLS_of_real_standing (ε := 1) hf0 hf1
    (fun x ↦ by dsimp only [solIProfile]; simp [jacobiDn_neg]) (solIProfile_ode hk hs hgA hB hω)
  convert hmain using 3 with x t; ring

/-- Proportional lift of **Solution I** to `IsCoupledNonlocalNLS` via `v(x,t) = α u(x,t)`. -/
theorem solutionI_isCoupledNonlocalNLS {g₁₁ g₁₂ g₂₁ g₂₂ α k β A B s ω : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂)
    (hk : k ^ 2 < 1) (hs : s ^ 2 = 1)
    (hgA : (g₁₁ + α ^ 2 * g₁₂) * A ^ 2 = 2 * β ^ 2) (hB : B = s * A)
    (hω : ω = (2 - k ^ 2 + 6 * s * √(1 - k ^ 2)) * β ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k (β * x) + B * √(1 - k ^ 2) / jacobiDn k (β * x) : ℝ) : ℂ))
      (fun x t ↦ (α : ℂ) * (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k (β * x) + B * √(1 - k ^ 2) / jacobiDn k (β * x) : ℝ) : ℂ))) := by
  obtain ⟨hf0, hf1⟩ := solIProfile_differentiable hk β A B
  have hmain := isCoupledNonlocalNLS_of_real_standing_proportional (ε := 1) hcompat hf0 hf1
    (fun x ↦ by dsimp only [solIProfile]; simp [jacobiDn_neg]) (solIProfile_ode hk hs hgA hB hω)
  dsimp only [solIProfile] at hmain
  convert hmain using 3 with x t
  all_goals ring

/-- Quarter-period superposition rewrite for **Solution I** using `Real.jacobiDn_add_legendreK`. -/
theorem solutionI_quarterPeriod_superposition {k β A B s ω : ℝ}
    (hk : k ^ 2 < 1) (hB : B = s * A) (x t : ℝ) :
    Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * jacobiDn k (β * x) + B * √(1 - k ^ 2) / jacobiDn k (β * x) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
        ((A * (jacobiDn k (β * x) + s * jacobiDn k (β * x + legendreK k)) : ℝ) : ℂ) := by
  congr 1; refine congrArg ((↑) : ℝ → ℂ) ?_
  rw [hB, Real.jacobiDn_add_legendreK' hk (β * x)]; ring

/-- Non-vacuity witness for **Solution I** at `k = 1 / 2`, `β = 1`, `g = 2`, `A = 1`, `B = 1`. -/
theorem solutionI_witness :
    ∃ k β g A B ω : ℝ,
      0 < k ^ 2 ∧ k ^ 2 < 1 ∧ β ≠ 0 ∧ 0 < g ∧ A ≠ 0 ∧ B ≠ 0 ∧
      IsUncoupledNonlocalNLS g
        (fun x t ↦ Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) *
          ((A * jacobiDn k (β * x) + B * √(1 - k ^ 2) / jacobiDn k (β * x) : ℝ) : ℂ)) :=
  ⟨1 / 2, 1, 2, 1, 1, (2 - (1 / 2 : ℝ) ^ 2 + 6 * 1 * √(1 - (1 / 2 : ℝ) ^ 2)) * 1 ^ 2,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    solutionI_isUncoupledNonlocalNLS (s := 1) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) rfl⟩

/-! ### Rescaled breather helper and Solutions II–IV (`(3.5)`–`(3.7)`) -/

private lemma hasDerivAt_real_mul (c X : ℝ) : HasDerivAt (fun ξ : ℝ ↦ c * ξ) c X := by
  simpa using (hasDerivAt_id X).const_mul c

private lemma cosh_sq_ofReal_complex (u : ℝ) :
    ((cosh u : ℝ) : ℂ) ^ 2 = 1 + ((sinh u : ℝ) : ℂ) ^ 2 := by
  have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (cosh_sq_sub_sinh_sq u)
  simp only [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one] at h; linear_combination h

private lemma sin_sq_ofReal_complex (u : ℝ) :
    ((sin u : ℝ) : ℂ) ^ 2 = 1 - ((cos u : ℝ) : ℂ) ^ 2 := by
  have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (sin_sq_add_cos_sq u)
  simp only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] at h; linear_combination h

private lemma hasDerivAt_cexp_i_mul_sq (c a t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ (c : ℂ) * Complex.exp (Complex.I * ((a ^ 2 * τ : ℝ) : ℂ)))
      ((c : ℂ) * (Complex.exp (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) *
        (Complex.I * ((a ^ 2 : ℝ) : ℂ)))) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ Complex.I * ((a ^ 2 * τ : ℝ) : ℂ))
      (Complex.I * ((a ^ 2 : ℝ) : ℂ)) t := by
    convert (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
      (Complex.I * ((a ^ 2 : ℝ) : ℂ)) using 1
    · ext τ; simp only [Complex.ofReal_mul, Complex.ofRealCLM_apply]; ring
    · simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one]
  exact h1.cexp.const_mul (c : ℂ)

private lemma rescaled_breather_differentiable {Q Qx : ℝ → ℝ → ℂ}
    (hQ_t : ∀ X T : ℝ, DifferentiableAt ℝ (fun τ ↦ Q X τ) T)
    (hQ_x : ∀ X T : ℝ, HasDerivAt (fun ξ ↦ Q ξ T) (Qx X T) X)
    (hQ_xx : ∀ X T : ℝ, DifferentiableAt ℝ (fun ξ ↦ Qx ξ T) X) (c a : ℝ) :
    let u : ℝ → ℝ → ℂ := fun x t ↦
      (c : ℂ) * Complex.exp (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) * Q (a * x) (a ^ 2 * t)
    (∀ x : ℝ, Differentiable ℝ (u x)) ∧ (∀ t : ℝ, Differentiable ℝ (fun ξ ↦ u ξ t)) ∧
      (∀ t : ℝ, Differentiable ℝ (deriv (fun ξ ↦ u ξ t))) := by
  dsimp only
  refine ⟨fun x t ↦ (hasDerivAt_cexp_i_mul_sq c a t).differentiableAt.mul
      ((hQ_t (a * x) (a ^ 2 * t)).comp t (hasDerivAt_real_mul (a ^ 2) t).differentiableAt),
    fun t x ↦ ((hQ_x (a * x) (a ^ 2 * t)).differentiableAt.comp x
      (hasDerivAt_real_mul a x).differentiableAt).const_mul _, fun t ↦ ?_⟩
  set pref : ℂ := (c : ℂ) * Complex.exp (Complex.I * ((a ^ 2 * t : ℝ) : ℂ))
  have hd : deriv (fun ξ : ℝ ↦ pref * Q (a * ξ) (a ^ 2 * t)) =
      fun ξ : ℝ ↦ pref * (Qx (a * ξ) (a ^ 2 * t) * a) := by
    ext ξ
    have h1 : HasDerivAt (fun y : ℝ ↦ pref * Q (a * y) (a ^ 2 * t))
        (pref * ((a * 1) • Qx (a * ξ) (a ^ 2 * t))) ξ :=
      ((hQ_x (a * ξ) (a ^ 2 * t)).scomp ξ ((hasDerivAt_id ξ).const_mul a)).const_mul pref
    rw [h1.deriv, Complex.real_smul]; ring
  rw [hd]; exact fun x ↦ (((hQ_xx (a * x) (a ^ 2 * t)).comp x
    (hasDerivAt_real_mul a x).differentiableAt).mul_const (a : ℂ)).const_mul pref

private lemma isUncoupledNonlocalNLS_of_rescaled_breather {Q Qt Qx Qxx : ℝ → ℝ → ℂ}
    (hQ_t : ∀ X T : ℝ, HasDerivAt (fun τ ↦ Q X τ) (Qt X T) T)
    (hQ_x : ∀ X T : ℝ, HasDerivAt (fun ξ ↦ Q ξ T) (Qx X T) X)
    (hQ_xx : ∀ X T : ℝ, HasDerivAt (fun ξ ↦ Qx ξ T) (Qxx X T) X)
    (hQ_even : ∀ X T : ℝ, Q (-X) T = Q X T)
    (hQ_unit : ∀ X T : ℝ, Complex.I * Qt X T - Q X T + Qxx X T + Q X T ^ 2 * star (Q X T) = 0)
    {g c a : ℝ} (hc : (g : ℂ) * (c : ℂ) ^ 3 = (a : ℂ) ^ 2 * (c : ℂ)) :
    IsUncoupledNonlocalNLS g
      (fun x t ↦ (c : ℂ) * Complex.exp (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) *
        Q (a * x) (a ^ 2 * t)) where
  u_diff_t := (rescaled_breather_differentiable (fun X T ↦ (hQ_t X T).differentiableAt)
    hQ_x (fun X T ↦ (hQ_xx X T).differentiableAt) c a).1
  u_diff_x := (rescaled_breather_differentiable (fun X T ↦ (hQ_t X T).differentiableAt)
    hQ_x (fun X T ↦ (hQ_xx X T).differentiableAt) c a).2.1
  u_diff_xx := (rescaled_breather_differentiable (fun X T ↦ (hQ_t X T).differentiableAt)
    hQ_x (fun X T ↦ (hQ_xx X T).differentiableAt) c a).2.2
  pde := by
    intro x t
    let X : ℝ := a * x; let T : ℝ := a ^ 2 * t
    let e : ℂ := Complex.exp (Complex.I * ((T : ℝ) : ℂ))
    have he_star : e * starRingEnd ℂ e = 1 := by simpa [e, T] using cexp_i_mul_star 1 T
    have hqt_comp : HasDerivAt (fun τ : ℝ ↦ Q X (a ^ 2 * τ)) ((a ^ 2 * 1) • Qt X T) t :=
      (hQ_t X T).scomp t ((hasDerivAt_id t).const_mul (a ^ 2))
    have ht : deriv (fun τ : ℝ ↦ (c : ℂ) * Complex.exp (Complex.I * ((a ^ 2 * τ : ℝ) : ℂ)) *
        Q X (a ^ 2 * τ)) t = (c : ℂ) * e * ((a : ℂ) ^ 2) * (Complex.I * Q X T + Qt X T) := by
      convert ((hasDerivAt_cexp_i_mul_sq c a t).mul hqt_comp).deriv using 1
      rw [Complex.real_smul]; dsimp only [e, T]; push_cast; ring
    have hx_fn : deriv (fun ξ : ℝ ↦ (c : ℂ) * e * Q (a * ξ) T) =
        fun ξ : ℝ ↦ (c : ℂ) * e * (Qx (a * ξ) T * a) := by
      ext ξ
      have h1 : HasDerivAt (fun y : ℝ ↦ (c : ℂ) * e * Q (a * y) T)
          ((c : ℂ) * e * ((a * 1) • Qx (a * ξ) T)) ξ :=
        ((hQ_x (a * ξ) T).scomp ξ ((hasDerivAt_id ξ).const_mul a)).const_mul ((c : ℂ) * e)
      rw [h1.deriv, Complex.real_smul]; ring
    have hxx : deriv (deriv (fun ξ : ℝ ↦ (c : ℂ) * e * Q (a * ξ) T)) x =
        (c : ℂ) * e * ((a : ℂ) ^ 2) * Qxx X T := by
      rw [hx_fn]
      have h1 : HasDerivAt (fun y : ℝ ↦ (c : ℂ) * e * (Qx (a * y) T * (a : ℂ)))
          ((c : ℂ) * e * ((a * 1) • Qxx X T * (a : ℂ))) x :=
        (((hQ_xx X T).scomp x ((hasDerivAt_id x).const_mul a)).mul_const
          (a : ℂ)).const_mul ((c : ℂ) * e)
      rw [h1.deriv, Complex.real_smul]; ring
    have hneg : Q (a * (-x)) T = Q X T := by
      have hax : a * (-x) = -X := by simp only [X]; ring
      rw [hax, hQ_even X T]
    have hQu := hQ_unit X T; simp only [Complex.star_def] at hQu
    change Complex.I * deriv (fun τ : ℝ ↦ (c : ℂ) *
          Complex.exp (Complex.I * ((a ^ 2 * τ : ℝ) : ℂ)) * Q X (a ^ 2 * τ)) t +
        deriv (deriv (fun ξ : ℝ ↦ (c : ℂ) * e * Q (a * ξ) T)) x +
      (g : ℂ) * ((c : ℂ) * e * Q X T) ^ 2 * star ((c : ℂ) * e * Q (a * (-x)) T) = 0
    rw [ht, hxx, hneg]; simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    have hI : Complex.I * ((c : ℂ) * e * (a : ℂ) ^ 2 * (Complex.I * Q X T + Qt X T)) =
        (c : ℂ) * e * (a : ℂ) ^ 2 * (Complex.I * Qt X T - Q X T) := by
      calc Complex.I * ((c : ℂ) * e * (a : ℂ) ^ 2 * (Complex.I * Q X T + Qt X T))
          = (c : ℂ) * e * (a : ℂ) ^ 2 *
              ((Complex.I * Complex.I) * Q X T + Complex.I * Qt X T) := by ring
        _ = (c : ℂ) * e * (a : ℂ) ^ 2 * (Complex.I * Qt X T - Q X T) := by
            rw [Complex.I_mul_I]; ring
    rw [hI]; linear_combination ((c : ℂ) * e * (a : ℂ) ^ 2) * hQu +
      (e * Q X T ^ 2 * starRingEnd ℂ (Q X T)) * hc +
      ((g : ℂ) * (c : ℂ) ^ 3 * e * Q X T ^ 2 * starRingEnd ℂ (Q X T)) * he_star

private lemma rescaled_breather_proportional {Q Qt Qx : ℝ → ℝ → ℂ}
    (hQ_t : ∀ X T : ℝ, HasDerivAt (fun τ ↦ Q X τ) (Qt X T) T)
    (hQ_x : ∀ X T : ℝ, HasDerivAt (fun ξ ↦ Q ξ T) (Qx X T) X)
    (hQ_xx : ∀ X T : ℝ, DifferentiableAt ℝ (fun ξ ↦ Qx ξ T) X)
    {g₁₁ g₁₂ g₂₁ g₂₂ α c a : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂)
    (hunc : IsUncoupledNonlocalNLS (g₁₁ + α ^ 2 * g₁₂)
      (fun x t ↦ (c : ℂ) * Complex.exp (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) *
        Q (a * x) (a ^ 2 * t))) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ (c : ℂ) * Complex.exp (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) *
        Q (a * x) (a ^ 2 * t))
      (fun x t ↦ (α : ℂ) * ((c : ℂ) * Complex.exp (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) *
        Q (a * x) (a ^ 2 * t))) := by
  obtain ⟨h1, h2, h3⟩ := rescaled_breather_differentiable
    (fun X T ↦ (hQ_t X T).differentiableAt) hQ_x hQ_xx c a
  exact appendixA_proportional_lift hcompat h1 h2 h3 hunc

/-! #### Solution II (`(3.5)`): Peregrine Soliton -/

private noncomputable abbrev peregrineDenom (x t : ℝ) : ℂ := ((1 + 2 * x ^ 2 + 4 * t ^ 2 : ℝ) : ℂ)

private lemma peregrineDenom_ne_zero (x t : ℝ) : peregrineDenom x t ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr; positivity

private noncomputable abbrev peregrineProfile (x t : ℝ) : ℂ :=
  1 + (-4 : ℂ) * ((1 + 2 * Complex.I * (t : ℂ)) / peregrineDenom x t)

private noncomputable abbrev peregrineDt (x t : ℝ) : ℂ :=
  (-4 : ℂ) * ((2 * Complex.I * peregrineDenom x t -
    (1 + 2 * Complex.I * (t : ℂ)) * ((8 * t : ℝ) : ℂ)) / peregrineDenom x t ^ 2)

private noncomputable abbrev peregrineDx (x t : ℝ) : ℂ :=
  (4 * (1 + 2 * Complex.I * (t : ℂ))) * ((4 * (x : ℂ)) / peregrineDenom x t ^ 2)

private noncomputable abbrev peregrineDxx (x t : ℝ) : ℂ :=
  (4 * (1 + 2 * Complex.I * (t : ℂ))) *
    ((4 * peregrineDenom x t ^ 2 - (4 * (x : ℂ)) * (2 * peregrineDenom x t * ((4 * x : ℝ) : ℂ))) /
      peregrineDenom x t ^ 4)

private lemma hasDerivAt_peregrineDenom_t (x t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ peregrineDenom x τ) ((8 * t : ℝ) : ℂ) t := by
  have h1 : HasDerivAt (fun τ : ℝ ↦ 1 + 2 * x ^ 2 + 4 * τ ^ 2) (8 * t) t := by
    convert ((hasDerivAt_pow 2 t).const_mul (4 : ℝ)).const_add (1 + 2 * x ^ 2) using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  exact h1.ofReal_comp

private lemma hasDerivAt_peregrineDenom_x (x t : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ peregrineDenom ξ t) ((4 * x : ℝ) : ℂ) x := by
  have h1 : HasDerivAt (fun ξ : ℝ ↦ 1 + 2 * ξ ^ 2 + 4 * t ^ 2) (4 * x) x := by
    convert (((hasDerivAt_pow 2 x).const_mul (2 : ℝ)).const_add (1 : ℝ)).add_const (4 * t ^ 2)
      using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  exact h1.ofReal_comp

private lemma hasDerivAt_peregrineProfile_t (x t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ peregrineProfile x τ) (peregrineDt x t) t := by
  have hnum : HasDerivAt (fun τ : ℝ ↦ (1 : ℂ) + 2 * Complex.I * (τ : ℂ)) (2 * Complex.I) t := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (2 * Complex.I)).const_add 1
  exact hasDerivAt_const_add_mul_div 1 (-4) hnum (hasDerivAt_peregrineDenom_t x t)
    (peregrineDenom_ne_zero x t)

private lemma hasDerivAt_peregrineProfile_x (x t : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ peregrineProfile ξ t) (peregrineDx x t) x := by
  have h1 := hasDerivAt_const_add_mul_div 1 (-4) (hasDerivAt_const x (1 + 2 * Complex.I * (t : ℂ)))
    (hasDerivAt_peregrineDenom_x x t) (peregrineDenom_ne_zero x t)
  convert h1 using 1; simp only [Complex.ofReal_mul, Complex.ofReal_ofNat]; ring

private lemma hasDerivAt_peregrineProfile_xx (x t : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ peregrineDx ξ t) (peregrineDxx x t) x := by
  have hnum : HasDerivAt (fun ξ : ℝ ↦ (4 : ℂ) * (ξ : ℂ)) 4 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (4 : ℂ)
  exact hasDerivAt_mul_div_sq (4 * (1 + 2 * Complex.I * (t : ℂ))) hnum
    (hasDerivAt_peregrineDenom_x x t) (peregrineDenom_ne_zero x t)

private lemma peregrine_unit_pde (x t : ℝ) :
    Complex.I * peregrineDt x t - peregrineProfile x t + peregrineDxx x t +
      peregrineProfile x t ^ 2 * star (peregrineProfile x t) = 0 := by
  have hD := peregrineDenom_ne_zero x t
  dsimp only [peregrineProfile, peregrineDt, peregrineDx, peregrineDxx, peregrineDenom] at *
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  simp only [Complex.star_def, map_add, map_one, map_div₀, map_mul, map_neg,
    Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
  field_simp [hD]
  simp only [Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_pow]
  ring_nf; simp only [Complex.I_sq, hI3]; ring

private lemma peregrine_hc {g : ℝ} (hg : 0 < g) :
    (g : ℂ) * ((1 / √g : ℝ) : ℂ) ^ 3 = (1 : ℂ) ^ 2 * ((1 / √g : ℝ) : ℂ) := by
  norm_cast; have hsq : √g ^ 2 = g := sq_sqrt hg.le
  have hdiv : g * (1 / √g) ^ 3 - 1 ^ 2 * (1 / √g) = 0 := by
    field_simp [hg.ne', (sqrt_pos.mpr hg).ne']; linear_combination -hsq
  linarith

private lemma peregrine_fun_eq (c x t : ℝ) :
    (c : ℂ) * Complex.exp (Complex.I * ((1 ^ 2 * t : ℝ) : ℂ)) *
        peregrineProfile (1 * x) (1 ^ 2 * t) =
      (c : ℂ) *
        (1 - 4 * (1 + 2 * Complex.I * (t : ℂ)) / ((1 + 2 * x ^ 2 + 4 * t ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ)) := by
  dsimp only [peregrineProfile, peregrineDenom]; simp only [one_mul, one_pow]; ring

/-- **Solution II: Peregrine Soliton** (Appendix A, Eq. `(3.5)` with corrected `1 / √g`). -/
theorem solutionII_isUncoupledNonlocalNLS {g : ℝ} (hg : 0 < g) :
    IsUncoupledNonlocalNLS g
      (fun x t ↦ ((1 / √g : ℝ) : ℂ) *
        (1 - 4 * (1 + 2 * Complex.I * (t : ℂ)) / ((1 + 2 * x ^ 2 + 4 * t ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ))) := by
  have hmain := isUncoupledNonlocalNLS_of_rescaled_breather (a := 1)
    hasDerivAt_peregrineProfile_t hasDerivAt_peregrineProfile_x hasDerivAt_peregrineProfile_xx
    (fun X T ↦ by dsimp only [peregrineProfile, peregrineDenom]; simp only [neg_sq])
    peregrine_unit_pde (peregrine_hc hg)
  simpa only [peregrine_fun_eq] using hmain

/-- Proportional lift of **Solution II** (Peregrine soliton) to `IsCoupledNonlocalNLS`. -/
theorem solutionII_isCoupledNonlocalNLS {g₁₁ g₁₂ g₂₁ g₂₂ α : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂)
    (hg : 0 < g₁₁ + α ^ 2 * g₁₂) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ ((1 / √(g₁₁ + α ^ 2 * g₁₂) : ℝ) : ℂ) *
        (1 - 4 * (1 + 2 * Complex.I * (t : ℂ)) / ((1 + 2 * x ^ 2 + 4 * t ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ)))
      (fun x t ↦ (α : ℂ) * (((1 / √(g₁₁ + α ^ 2 * g₁₂) : ℝ) : ℂ) *
        (1 - 4 * (1 + 2 * Complex.I * (t : ℂ)) / ((1 + 2 * x ^ 2 + 4 * t ^ 2 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ)))) := by
  have hunc := solutionII_isUncoupledNonlocalNLS hg
  simp only [← peregrine_fun_eq] at hunc
  have hmain := rescaled_breather_proportional (a := 1) (c := 1 / √(g₁₁ + α ^ 2 * g₁₂))
    hasDerivAt_peregrineProfile_t hasDerivAt_peregrineProfile_x
    (fun X T ↦ (hasDerivAt_peregrineProfile_xx X T).differentiableAt) hcompat hunc
  simpa only [peregrine_fun_eq] using hmain

/-- Non-vacuity witness for **Solution II** (Peregrine soliton) at `g = 1`. -/
theorem solutionII_witness :
    ∃ g : ℝ, 0 < g ∧
      IsUncoupledNonlocalNLS g
        (fun x t ↦ ((1 / √g : ℝ) : ℂ) *
          (1 - 4 * (1 + 2 * Complex.I * (t : ℂ)) / ((1 + 2 * x ^ 2 + 4 * t ^ 2 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ))) :=
  ⟨1, zero_lt_one, solutionII_isUncoupledNonlocalNLS zero_lt_one⟩

/-! #### Solution III (`(3.6)`): Akhmediev–Eleonskii–Kulagin Breather -/

private noncomputable abbrev akhmedievDenomR (b X T : ℝ) : ℂ :=
  ((√2 * cosh (b * √(2 - b ^ 2) * T) - √(2 - b ^ 2) * cos (b * X) : ℝ) : ℂ)

private lemma akhmedievDenomR_ne_zero {b : ℝ} (hb0 : 0 < b ^ 2) (hb2 : b ^ 2 < 2) (X T : ℝ) :
    akhmedievDenomR b X T ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  have hr_lt : √(2 - b ^ 2) < √2 := sqrt_lt_sqrt (sub_nonneg.mpr hb2.le) (by linarith)
  have h1 : √2 ≤ √2 * cosh (b * √(2 - b ^ 2) * T) :=
    le_mul_of_one_le_right (sqrt_nonneg 2) (one_le_cosh _)
  have h2 : √(2 - b ^ 2) * cos (b * X) ≤ √(2 - b ^ 2) :=
    mul_le_of_le_one_right (sqrt_nonneg _) (cos_le_one _)
  linarith

private noncomputable abbrev akhmedievNumR (b T : ℝ) : ℂ :=
  ((b ^ 2 * cosh (b * √(2 - b ^ 2) * T) : ℝ) : ℂ) +
    Complex.I * ((b * √(2 - b ^ 2) * sinh (b * √(2 - b ^ 2) * T) : ℝ) : ℂ)

private noncomputable abbrev akhmedievProfile (b X T : ℝ) : ℂ :=
  1 + (-(√2 : ℂ)) * (akhmedievNumR b T / akhmedievDenomR b X T)

private noncomputable abbrev akhmedievQt (b X T : ℝ) : ℂ :=
  (-(√2 : ℂ)) *
    (((((b ^ 2 * (b * √(2 - b ^ 2) * sinh (b * √(2 - b ^ 2) * T)) : ℝ) : ℂ) +
        Complex.I * ((b * √(2 - b ^ 2) *
          (b * √(2 - b ^ 2) * cosh (b * √(2 - b ^ 2) * T)) : ℝ) : ℂ)) *
      akhmedievDenomR b X T -
      akhmedievNumR b T * ((√2 * (b * √(2 - b ^ 2) * sinh (b * √(2 - b ^ 2) * T)) : ℝ) : ℂ)) /
      akhmedievDenomR b X T ^ 2)

private noncomputable abbrev akhmedievQx (b X T : ℝ) : ℂ :=
  ((√2 : ℂ) * akhmedievNumR b T * ((√(2 - b ^ 2) * b : ℝ) : ℂ)) *
    (((sin (b * X) : ℝ) : ℂ) / akhmedievDenomR b X T ^ 2)

private noncomputable abbrev akhmedievQxx (b X T : ℝ) : ℂ :=
  ((√2 : ℂ) * akhmedievNumR b T * ((√(2 - b ^ 2) * b : ℝ) : ℂ)) *
    ((((b * cos (b * X) : ℝ) : ℂ) * akhmedievDenomR b X T ^ 2 -
        ((sin (b * X) : ℝ) : ℂ) * (2 * akhmedievDenomR b X T *
          ((√(2 - b ^ 2) * (b * sin (b * X)) : ℝ) : ℂ))) /
      akhmedievDenomR b X T ^ 4)

private lemma hasDerivAt_akhmedievDenomR_x (b X T : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ akhmedievDenomR b ξ T)
      ((√(2 - b ^ 2) * (b * sin (b * X)) : ℝ) : ℂ) X := by
  have hcos : HasDerivAt (fun ξ : ℝ ↦ cos (b * ξ)) (-b * sin (b * X)) X := by
    simpa [Function.comp_def, mul_comm, mul_left_comm] using
      (hasDerivAt_cos (b * X)).comp X (hasDerivAt_real_mul b X)
  have h1 : HasDerivAt (fun ξ : ℝ ↦ √2 * cosh (b * √(2 - b ^ 2) * T) - √(2 - b ^ 2) * cos (b * ξ))
      (√(2 - b ^ 2) * (b * sin (b * X))) X := by
    convert (hasDerivAt_const X (√2 * cosh (b * √(2 - b ^ 2) * T))).sub
      (hcos.const_mul √(2 - b ^ 2)) using 1; ring
  exact h1.ofReal_comp

private lemma hasDerivAt_akhmediev_t {b : ℝ} (hb0 : 0 < b ^ 2) (hb2 : b ^ 2 < 2) (X T : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ akhmedievProfile b X τ) (akhmedievQt b X T) T := by
  set p : ℝ := b * √(2 - b ^ 2)
  have hcosh : HasDerivAt (fun τ : ℝ ↦ cosh (p * τ)) (p * sinh (p * T)) T := by
    simpa [Function.comp_def, mul_comm] using
      (hasDerivAt_cosh (p * T)).comp T (hasDerivAt_real_mul p T)
  have hsinh : HasDerivAt (fun τ : ℝ ↦ sinh (p * τ)) (p * cosh (p * T)) T := by
    simpa [Function.comp_def, mul_comm] using
      (hasDerivAt_sinh (p * T)).comp T (hasDerivAt_real_mul p T)
  have hnum : HasDerivAt (fun τ : ℝ ↦ akhmedievNumR b τ)
      (((b ^ 2 * (p * sinh (p * T)) : ℝ) : ℂ) +
        Complex.I * ((p * (p * cosh (p * T)) : ℝ) : ℂ)) T :=
    (hcosh.const_mul (b ^ 2)).ofReal_comp.add ((hsinh.const_mul p).ofReal_comp.const_mul Complex.I)
  have hden : HasDerivAt (fun τ : ℝ ↦ akhmedievDenomR b X τ)
      ((√2 * (p * sinh (p * T)) : ℝ) : ℂ) T :=
    ((hcosh.const_mul √2).sub_const (√(2 - b ^ 2) * cos (b * X))).ofReal_comp
  exact hasDerivAt_const_add_mul_div 1 (-(√2 : ℂ)) hnum hden (akhmedievDenomR_ne_zero hb0 hb2 X T)

private lemma hasDerivAt_akhmediev_x {b : ℝ} (hb0 : 0 < b ^ 2) (hb2 : b ^ 2 < 2) (X T : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ akhmedievProfile b ξ T) (akhmedievQx b X T) X := by
  have h1 := hasDerivAt_const_add_mul_div 1 (-(√2 : ℂ)) (hasDerivAt_const X (akhmedievNumR b T))
    (hasDerivAt_akhmedievDenomR_x b X T) (akhmedievDenomR_ne_zero hb0 hb2 X T)
  convert h1 using 1; simp only [akhmedievQx, Complex.ofReal_mul]; ring

private lemma hasDerivAt_akhmediev_xx {b : ℝ} (hb0 : 0 < b ^ 2) (hb2 : b ^ 2 < 2) (X T : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ akhmedievQx b ξ T) (akhmedievQxx b X T) X := by
  have hsin : HasDerivAt (fun ξ : ℝ ↦ ((sin (b * ξ) : ℝ) : ℂ)) ((b * cos (b * X) : ℝ) : ℂ) X := by
    have h1 : HasDerivAt (fun ξ : ℝ ↦ sin (b * ξ)) (b * cos (b * X)) X := by
      simpa [Function.comp_def, mul_comm] using
        (hasDerivAt_sin (b * X)).comp X (hasDerivAt_real_mul b X)
    exact h1.ofReal_comp
  exact hasDerivAt_mul_div_sq ((√2 : ℂ) * akhmedievNumR b T * ((√(2 - b ^ 2) * b : ℝ) : ℂ))
    hsin (hasDerivAt_akhmedievDenomR_x b X T) (akhmedievDenomR_ne_zero hb0 hb2 X T)

private lemma akhmediev_unit_pde {b : ℝ} (hb0 : 0 < b ^ 2) (hb2 : b ^ 2 < 2) (X T : ℝ) :
    Complex.I * akhmedievQt b X T - akhmedievProfile b X T + akhmedievQxx b X T +
      akhmedievProfile b X T ^ 2 * star (akhmedievProfile b X T) = 0 := by
  have hD := akhmedievDenomR_ne_zero hb0 hb2 X T
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  simp only [Complex.star_def, map_add, map_one, map_div₀, map_mul, map_neg,
    Complex.conj_ofReal, Complex.conj_I]
  dsimp only [akhmedievProfile, akhmedievQt, akhmedievQx, akhmedievQxx,
    akhmedievNumR, akhmedievDenomR] at *
  simp only [Complex.ofReal_sub, Complex.ofReal_mul] at hD
  have hD' : ((cosh (b * √(2 - b ^ 2) * T) : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) -
      ((√(2 - b ^ 2) : ℝ) : ℂ) * ((cos (b * X) : ℝ) : ℂ) ≠ 0 := by convert hD using 2; ring
  simp only [Complex.ofReal_sub, Complex.ofReal_mul]
  field_simp [hD']
  simp only [Complex.ofReal_pow]
  have hs2_raw : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hr2_raw : ((√(2 - b ^ 2) : ℝ) : ℂ) ^ 2 = 2 - (b : ℂ) ^ 2 := by
    exact_mod_cast sq_sqrt (sub_nonneg.mpr hb2.le)
  set s2 : ℂ := ((√2 : ℝ) : ℂ); set r2 : ℂ := ((√(2 - b ^ 2) : ℝ) : ℂ)
  set ch : ℂ := ((cosh (b * √(2 - b ^ 2) * T) : ℝ) : ℂ)
  set sh : ℂ := ((sinh (b * √(2 - b ^ 2) * T) : ℝ) : ℂ)
  set cs : ℂ := ((cos (b * X) : ℝ) : ℂ); set sn : ℂ := ((sin (b * X) : ℝ) : ℂ)
  have hs2 : s2 ^ 2 = 2 := hs2_raw
  have hs3 : s2 ^ 3 = 2 * s2 := by linear_combination s2 * hs2
  have hr2 : r2 ^ 2 = 2 - (b : ℂ) ^ 2 := hr2_raw
  have hr3 : r2 ^ 3 = (2 - (b : ℂ) ^ 2) * r2 := by linear_combination r2 * hr2
  have hr4 : r2 ^ 4 = (2 - (b : ℂ) ^ 2) ^ 2 := by
    linear_combination (r2 ^ 2 + (2 - (b : ℂ) ^ 2)) * hr2
  have hch : ch ^ 2 = 1 + sh ^ 2 := cosh_sq_ofReal_complex (b * √(2 - b ^ 2) * T)
  have hch3 : ch ^ 3 = (1 + sh ^ 2) * ch := by linear_combination ch * hch
  have hsin2 : sn ^ 2 = 1 - cs ^ 2 := sin_sq_ofReal_complex (b * X)
  ring_nf; simp only [Complex.I_sq, hI3, hs2, hs3, hr2, hr3, hr4, hch, hch3, hsin2]; ring

private lemma akhmediev_hc {g a : ℝ} (hg : 0 < g) :
    (g : ℂ) * ((√(a ^ 2 / g) : ℝ) : ℂ) ^ 3 = (a : ℂ) ^ 2 * ((√(a ^ 2 / g) : ℝ) : ℂ) := by
  norm_cast; have hsq : √(a ^ 2 / g) ^ 2 = a ^ 2 / g := sq_sqrt (div_nonneg (sq_nonneg a) hg.le)
  calc g * √(a ^ 2 / g) ^ 3 = (g * √(a ^ 2 / g) ^ 2) * √(a ^ 2 / g) := by ring
    _ = a ^ 2 * √(a ^ 2 / g) := by rw [hsq]; field_simp [hg.ne']

private lemma akhmediev_rescaled_eq (a b x t : ℝ) :
    (1 - (√2 : ℂ) *
      (((b ^ 2 * cosh (a ^ 2 * b * √(2 - b ^ 2) * t) : ℝ) : ℂ) +
        Complex.I * ((b * √(2 - b ^ 2) *
          sinh (a ^ 2 * b * √(2 - b ^ 2) * t) : ℝ) : ℂ)) /
      ((√2 * cosh (a ^ 2 * b * √(2 - b ^ 2) * t) -
        √(2 - b ^ 2) * cos (a * b * x) : ℝ) : ℂ)) =
    akhmedievProfile b (a * x) (a ^ 2 * t) := by
  dsimp only [akhmedievProfile, akhmedievNumR, akhmedievDenomR]
  have h1 : b * √(2 - b ^ 2) * (a ^ 2 * t) = a ^ 2 * b * √(2 - b ^ 2) * t := by ring
  have h2 : b * (a * x) = a * b * x := by ring
  rw [h1, h2]; ring

/-- **Solution III: Akhmediev–Eleonskii–Kulagin Breather** (Appendix A, Eq. `(3.6)` with
corrected `√(a² / g)` prefactor and breather numerator). -/
theorem solutionIII_isUncoupledNonlocalNLS {g a b : ℝ} (hg : 0 < g) (hb0 : 0 < b ^ 2)
    (hb2 : b ^ 2 < 2) :
    IsUncoupledNonlocalNLS g
      (fun x t ↦ ((√(a ^ 2 / g) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) *
        (1 - (√2 : ℂ) *
          (((b ^ 2 * cosh (a ^ 2 * b * √(2 - b ^ 2) * t) : ℝ) : ℂ) +
            Complex.I * ((b * √(2 - b ^ 2) *
              sinh (a ^ 2 * b * √(2 - b ^ 2) * t) : ℝ) : ℂ)) /
          ((√2 * cosh (a ^ 2 * b * √(2 - b ^ 2) * t) -
            √(2 - b ^ 2) * cos (a * b * x) : ℝ) : ℂ))) := by
  have hmain := isUncoupledNonlocalNLS_of_rescaled_breather (a := a)
    (hasDerivAt_akhmediev_t hb0 hb2) (hasDerivAt_akhmediev_x hb0 hb2)
    (hasDerivAt_akhmediev_xx hb0 hb2)
    (fun X T ↦ by dsimp only [akhmedievProfile, akhmedievDenomR]; simp only [mul_neg, cos_neg])
    (akhmediev_unit_pde hb0 hb2) (akhmediev_hc hg)
  simpa only [akhmediev_rescaled_eq] using hmain

/-- Proportional lift of **Solution III** (Akhmediev breather) to `IsCoupledNonlocalNLS`. -/
theorem solutionIII_isCoupledNonlocalNLS {g₁₁ g₁₂ g₂₁ g₂₂ α a b : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂)
    (hg : 0 < g₁₁ + α ^ 2 * g₁₂) (hb0 : 0 < b ^ 2) (hb2 : b ^ 2 < 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ ((√(a ^ 2 / (g₁₁ + α ^ 2 * g₁₂)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) *
        (1 - (√2 : ℂ) *
          (((b ^ 2 * cosh (a ^ 2 * b * √(2 - b ^ 2) * t) : ℝ) : ℂ) +
            Complex.I * ((b * √(2 - b ^ 2) *
              sinh (a ^ 2 * b * √(2 - b ^ 2) * t) : ℝ) : ℂ)) /
          ((√2 * cosh (a ^ 2 * b * √(2 - b ^ 2) * t) -
            √(2 - b ^ 2) * cos (a * b * x) : ℝ) : ℂ)))
      (fun x t ↦ (α : ℂ) * (((√(a ^ 2 / (g₁₁ + α ^ 2 * g₁₂)) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) *
        (1 - (√2 : ℂ) *
          (((b ^ 2 * cosh (a ^ 2 * b * √(2 - b ^ 2) * t) : ℝ) : ℂ) +
            Complex.I * ((b * √(2 - b ^ 2) *
              sinh (a ^ 2 * b * √(2 - b ^ 2) * t) : ℝ) : ℂ)) /
          ((√2 * cosh (a ^ 2 * b * √(2 - b ^ 2) * t) -
            √(2 - b ^ 2) * cos (a * b * x) : ℝ) : ℂ)))) := by
  have hmain := rescaled_breather_proportional (a := a) (c := √(a ^ 2 / (g₁₁ + α ^ 2 * g₁₂)))
    (hasDerivAt_akhmediev_t hb0 hb2) (hasDerivAt_akhmediev_x hb0 hb2)
    (fun X T ↦ (hasDerivAt_akhmediev_xx hb0 hb2 X T).differentiableAt) hcompat
    (by simpa only [akhmediev_rescaled_eq] using solutionIII_isUncoupledNonlocalNLS hg hb0 hb2)
  simpa only [akhmediev_rescaled_eq] using hmain

/-- Non-vacuity witness for **Solution III** (Akhmediev breather) at `g = 1`, `a = 1`, `b = 1`. -/
theorem solutionIII_witness :
    ∃ g a b : ℝ, 0 < g ∧ 0 < b ^ 2 ∧ b ^ 2 < 2 ∧ a ≠ 0 ∧
      IsUncoupledNonlocalNLS g
        (fun x t ↦ ((√(a ^ 2 / g) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) *
          (1 - (√2 : ℂ) *
            (((b ^ 2 * cosh (a ^ 2 * b * √(2 - b ^ 2) * t) : ℝ) : ℂ) +
              Complex.I * ((b * √(2 - b ^ 2) *
                sinh (a ^ 2 * b * √(2 - b ^ 2) * t) : ℝ) : ℂ)) /
            ((√2 * cosh (a ^ 2 * b * √(2 - b ^ 2) * t) -
              √(2 - b ^ 2) * cos (a * b * x) : ℝ) : ℂ))) :=
  ⟨1, 1, 1, zero_lt_one, by norm_num, by norm_num, one_ne_zero,
    solutionIII_isUncoupledNonlocalNLS zero_lt_one (by norm_num) (by norm_num)⟩

/-! #### Solution IV (`(3.7)`): Kuznetsov–Ma Soliton -/

private noncomputable abbrev kuznetsovDenom (m n X T : ℝ) : ℂ :=
  ((n * cosh (√2 * m * X) + cos (2 * m * n * T) : ℝ) : ℂ)

private lemma kuznetsovDenom_ne_zero {m n : ℝ} (hm : 0 < m ^ 2) (hn : 0 < n)
    (hnm : n ^ 2 = 1 + m ^ 2) (X T : ℝ) : kuznetsovDenom m n X T ≠ 0 := by
  apply Complex.ofReal_ne_zero.mpr
  have hn1 : 1 < n := by nlinarith
  have hcosh : n ≤ n * cosh (√2 * m * X) := le_mul_of_one_le_right hn.le (one_le_cosh _)
  have hcos : -1 ≤ cos (2 * m * n * T) := neg_one_le_cos _
  linarith

private noncomputable abbrev kuznetsovNum (m n T : ℝ) : ℂ :=
  ((m * cos (2 * m * n * T) : ℝ) : ℂ) + Complex.I * ((n * sin (2 * m * n * T) : ℝ) : ℂ)

private noncomputable abbrev kuznetsovProfile (m n X T : ℝ) : ℂ :=
  1 + (2 * (m : ℂ)) * (kuznetsovNum m n T / kuznetsovDenom m n X T)

private noncomputable abbrev kuznetsovQt (m n X T : ℝ) : ℂ :=
  (2 * (m : ℂ)) *
    (((((m * (-2 * m * n * sin (2 * m * n * T)) : ℝ) : ℂ) +
        Complex.I * ((n * (2 * m * n * cos (2 * m * n * T)) : ℝ) : ℂ)) *
      kuznetsovDenom m n X T -
      kuznetsovNum m n T * ((-2 * m * n * sin (2 * m * n * T) : ℝ) : ℂ)) /
      kuznetsovDenom m n X T ^ 2)

private noncomputable abbrev kuznetsovQx (m n X T : ℝ) : ℂ :=
  (-2 * (m : ℂ) * kuznetsovNum m n T * ((n * (√2 * m) : ℝ) : ℂ)) *
    (((sinh (√2 * m * X) : ℝ) : ℂ) / kuznetsovDenom m n X T ^ 2)

private noncomputable abbrev kuznetsovQxx (m n X T : ℝ) : ℂ :=
  (-2 * (m : ℂ) * kuznetsovNum m n T * ((n * (√2 * m) : ℝ) : ℂ)) *
    ((((√2 * m * cosh (√2 * m * X) : ℝ) : ℂ) * kuznetsovDenom m n X T ^ 2 -
        ((sinh (√2 * m * X) : ℝ) : ℂ) * (2 * kuznetsovDenom m n X T *
          ((n * (√2 * m * sinh (√2 * m * X)) : ℝ) : ℂ))) /
      kuznetsovDenom m n X T ^ 4)

private lemma hasDerivAt_kuznetsovDenom_x (m n X T : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ kuznetsovDenom m n ξ T)
      ((n * (√2 * m * sinh (√2 * m * X)) : ℝ) : ℂ) X := by
  have hcosh : HasDerivAt (fun ξ : ℝ ↦ cosh (√2 * m * ξ)) (√2 * m * sinh (√2 * m * X)) X := by
    simpa [Function.comp_def, mul_comm] using
      (hasDerivAt_cosh (√2 * m * X)).comp X (hasDerivAt_real_mul (√2 * m) X)
  exact ((hcosh.const_mul n).add_const (cos (2 * m * n * T))).ofReal_comp

private lemma hasDerivAt_kuznetsov_t {m n : ℝ} (hm : 0 < m ^ 2) (hn : 0 < n)
    (hnm : n ^ 2 = 1 + m ^ 2) (X T : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ kuznetsovProfile m n X τ) (kuznetsovQt m n X T) T := by
  set p : ℝ := 2 * m * n
  have hcos : HasDerivAt (fun τ : ℝ ↦ cos (p * τ)) (-p * sin (p * T)) T := by
    simpa [Function.comp_def, mul_comm, mul_left_comm] using
      (hasDerivAt_cos (p * T)).comp T (hasDerivAt_real_mul p T)
  have hsin : HasDerivAt (fun τ : ℝ ↦ sin (p * τ)) (p * cos (p * T)) T := by
    simpa [Function.comp_def, mul_comm] using
      (hasDerivAt_sin (p * T)).comp T (hasDerivAt_real_mul p T)
  have hnum : HasDerivAt (fun τ : ℝ ↦ kuznetsovNum m n τ)
      (((m * (-p * sin (p * T)) : ℝ) : ℂ) + Complex.I * ((n * (p * cos (p * T)) : ℝ) : ℂ)) T :=
    (hcos.const_mul m).ofReal_comp.add ((hsin.const_mul n).ofReal_comp.const_mul Complex.I)
  have hden : HasDerivAt (fun τ : ℝ ↦ kuznetsovDenom m n X τ) ((-p * sin (p * T) : ℝ) : ℂ) T :=
    (hcos.const_add (n * cosh (√2 * m * X))).ofReal_comp
  convert hasDerivAt_const_add_mul_div 1 (2 * (m : ℂ)) hnum hden
    (kuznetsovDenom_ne_zero hm hn hnm X T) using 1
  dsimp only [kuznetsovQt, p]; ring

private lemma hasDerivAt_kuznetsov_x {m n : ℝ} (hm : 0 < m ^ 2) (hn : 0 < n)
    (hnm : n ^ 2 = 1 + m ^ 2) (X T : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ kuznetsovProfile m n ξ T) (kuznetsovQx m n X T) X := by
  have h1 := hasDerivAt_const_add_mul_div 1 (2 * (m : ℂ)) (hasDerivAt_const X (kuznetsovNum m n T))
    (hasDerivAt_kuznetsovDenom_x m n X T) (kuznetsovDenom_ne_zero hm hn hnm X T)
  convert h1 using 1; simp only [kuznetsovQx, Complex.ofReal_mul]; ring

private lemma hasDerivAt_kuznetsov_xx {m n : ℝ} (hm : 0 < m ^ 2) (hn : 0 < n)
    (hnm : n ^ 2 = 1 + m ^ 2) (X T : ℝ) :
    HasDerivAt (fun ξ : ℝ ↦ kuznetsovQx m n ξ T) (kuznetsovQxx m n X T) X := by
  have hsinh : HasDerivAt (fun ξ : ℝ ↦ ((sinh (√2 * m * ξ) : ℝ) : ℂ))
      ((√2 * m * cosh (√2 * m * X) : ℝ) : ℂ) X := by
    have h1 : HasDerivAt (fun ξ : ℝ ↦ sinh (√2 * m * ξ)) (√2 * m * cosh (√2 * m * X)) X := by
      simpa [Function.comp_def, mul_comm] using
        (hasDerivAt_sinh (√2 * m * X)).comp X (hasDerivAt_real_mul (√2 * m) X)
    exact h1.ofReal_comp
  exact hasDerivAt_mul_div_sq (-2 * (m : ℂ) * kuznetsovNum m n T * ((n * (√2 * m) : ℝ) : ℂ))
    hsinh (hasDerivAt_kuznetsovDenom_x m n X T) (kuznetsovDenom_ne_zero hm hn hnm X T)

private lemma kuznetsov_unit_pde {m n : ℝ} (hm : 0 < m ^ 2) (hn : 0 < n) (hnm : n ^ 2 = 1 + m ^ 2)
    (X T : ℝ) :
    Complex.I * kuznetsovQt m n X T - kuznetsovProfile m n X T + kuznetsovQxx m n X T +
      kuznetsovProfile m n X T ^ 2 * star (kuznetsovProfile m n X T) = 0 := by
  have hD := kuznetsovDenom_ne_zero hm hn hnm X T
  have hI3 : Complex.I ^ 3 = -Complex.I := by linear_combination Complex.I * Complex.I_sq
  have hs2_raw : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hn2 : (n : ℂ) ^ 2 = 1 + (m : ℂ) ^ 2 := by exact_mod_cast hnm
  simp only [Complex.star_def, map_add, map_one, map_div₀, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
  dsimp only [kuznetsovProfile, kuznetsovQt, kuznetsovQx, kuznetsovQxx,
    kuznetsovNum, kuznetsovDenom] at *
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat] at hD ⊢
  set s2 : ℂ := ((√2 : ℝ) : ℂ); set ch : ℂ := ((cosh (√2 * m * X) : ℝ) : ℂ)
  set sh : ℂ := ((sinh (√2 * m * X) : ℝ) : ℂ); set cs : ℂ := ((cos (2 * m * n * T) : ℝ) : ℂ)
  set sn : ℂ := ((sin (2 * m * n * T) : ℝ) : ℂ)
  field_simp [hD]
  have hs2 : s2 ^ 2 = 2 := hs2_raw
  have hn3 : (n : ℂ) ^ 3 = (1 + (m : ℂ) ^ 2) * n := by linear_combination (n : ℂ) * hn2
  have hn4 : (n : ℂ) ^ 4 = (1 + (m : ℂ) ^ 2) ^ 2 := by
    linear_combination ((n : ℂ) ^ 2 + (1 + (m : ℂ) ^ 2)) * hn2
  have hsh : sh ^ 2 = ch ^ 2 - 1 := by
    have h := cosh_sq_ofReal_complex (√2 * m * X); linear_combination -h
  have hsin2 : sn ^ 2 = 1 - cs ^ 2 := sin_sq_ofReal_complex (2 * m * n * T)
  have hsin3 : sn ^ 3 = (1 - cs ^ 2) * sn := by linear_combination sn * hsin2
  ring_nf; simp only [Complex.I_sq, hI3, hs2, hn2, hn3, hn4, hsh, hsin2, hsin3]; ring

private lemma kuznetsov_hc {g a : ℝ} (hg : 0 < g) :
    (g : ℂ) * ((a / √g : ℝ) : ℂ) ^ 3 = (a : ℂ) ^ 2 * ((a / √g : ℝ) : ℂ) := by
  norm_cast; have hsq : √g ^ 2 = g := sq_sqrt hg.le
  have hdiv : g * (a / √g) ^ 3 - a ^ 2 * (a / √g) = 0 := by
    field_simp [hg.ne', (sqrt_pos.mpr hg).ne']; linear_combination -a ^ 3 * hsq
  linarith

private lemma kuznetsov_rescaled_eq (a m n x t : ℝ) :
    (1 + 2 * (m : ℂ) *
      (((m * cos (2 * m * n * a ^ 2 * t) : ℝ) : ℂ) +
        Complex.I * ((n * sin (2 * m * n * a ^ 2 * t) : ℝ) : ℂ)) /
      ((n * cosh (√2 * m * a * x) + cos (2 * m * n * a ^ 2 * t) : ℝ) : ℂ)) =
    kuznetsovProfile m n (a * x) (a ^ 2 * t) := by
  dsimp only [kuznetsovProfile, kuznetsovNum, kuznetsovDenom]
  have h1 : 2 * m * n * (a ^ 2 * t) = 2 * m * n * a ^ 2 * t := by ring
  have h2 : √2 * m * (a * x) = √2 * m * a * x := by ring
  rw [h1, h2]; ring

/-- **Solution IV: Kuznetsov–Ma Soliton** (Appendix A, Eq. `(3.7)` with corrected `a / √g`,
non-degeneracy `0 < m ^ 2`, and positive branch `0 < n`, so `n = √(1 + m ^ 2) > 1` ensures
`n cosh(√2 m a x) + cos(2 m n a ^ 2 t) > 0` globally). -/
theorem solutionIV_isUncoupledNonlocalNLS {g a m n : ℝ} (hg : 0 < g) (hm : 0 < m ^ 2)
    (hn : 0 < n) (hnm : n ^ 2 = 1 + m ^ 2) :
    IsUncoupledNonlocalNLS g
      (fun x t ↦ ((a / √g : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) *
        (1 + 2 * (m : ℂ) *
          (((m * cos (2 * m * n * a ^ 2 * t) : ℝ) : ℂ) +
            Complex.I * ((n * sin (2 * m * n * a ^ 2 * t) : ℝ) : ℂ)) /
          ((n * cosh (√2 * m * a * x) + cos (2 * m * n * a ^ 2 * t) : ℝ) : ℂ))) := by
  have hmain := isUncoupledNonlocalNLS_of_rescaled_breather (a := a)
    (hasDerivAt_kuznetsov_t hm hn hnm) (hasDerivAt_kuznetsov_x hm hn hnm)
    (hasDerivAt_kuznetsov_xx hm hn hnm)
    (fun X T ↦ by dsimp only [kuznetsovProfile, kuznetsovDenom]; simp only [mul_neg, cosh_neg])
    (kuznetsov_unit_pde hm hn hnm) (kuznetsov_hc hg)
  simpa only [kuznetsov_rescaled_eq] using hmain

/-- Proportional lift of **Solution IV** (Kuznetsov–Ma soliton) to `IsCoupledNonlocalNLS`. -/
theorem solutionIV_isCoupledNonlocalNLS {g₁₁ g₁₂ g₂₁ g₂₂ α a m n : ℝ}
    (hcompat : g₁₁ + α ^ 2 * g₁₂ = g₂₁ + α ^ 2 * g₂₂)
    (hg : 0 < g₁₁ + α ^ 2 * g₁₂) (hm : 0 < m ^ 2) (hn : 0 < n) (hnm : n ^ 2 = 1 + m ^ 2) :
    IsCoupledNonlocalNLS g₁₁ g₁₂ g₂₁ g₂₂
      (fun x t ↦ ((a / √(g₁₁ + α ^ 2 * g₁₂) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) *
        (1 + 2 * (m : ℂ) *
          (((m * cos (2 * m * n * a ^ 2 * t) : ℝ) : ℂ) +
            Complex.I * ((n * sin (2 * m * n * a ^ 2 * t) : ℝ) : ℂ)) /
          ((n * cosh (√2 * m * a * x) + cos (2 * m * n * a ^ 2 * t) : ℝ) : ℂ)))
      (fun x t ↦ (α : ℂ) * (((a / √(g₁₁ + α ^ 2 * g₁₂) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) *
        (1 + 2 * (m : ℂ) *
          (((m * cos (2 * m * n * a ^ 2 * t) : ℝ) : ℂ) +
            Complex.I * ((n * sin (2 * m * n * a ^ 2 * t) : ℝ) : ℂ)) /
          ((n * cosh (√2 * m * a * x) + cos (2 * m * n * a ^ 2 * t) : ℝ) : ℂ)))) := by
  have hmain := rescaled_breather_proportional (a := a) (c := a / √(g₁₁ + α ^ 2 * g₁₂))
    (hasDerivAt_kuznetsov_t hm hn hnm) (hasDerivAt_kuznetsov_x hm hn hnm)
    (fun X T ↦ (hasDerivAt_kuznetsov_xx hm hn hnm X T).differentiableAt) hcompat
    (by simpa only [kuznetsov_rescaled_eq] using solutionIV_isUncoupledNonlocalNLS hg hm hn hnm)
  simpa only [kuznetsov_rescaled_eq] using hmain

/-- Non-vacuity witness for **Solution IV** (Kuznetsov–Ma soliton) at `g = 1`, `a = 1`, `m = 1`,
`n = √2`. -/
theorem solutionIV_witness :
    ∃ g a m n : ℝ, 0 < g ∧ 0 < m ^ 2 ∧ 0 < n ∧ n ^ 2 = 1 + m ^ 2 ∧ a ≠ 0 ∧
      IsUncoupledNonlocalNLS g
        (fun x t ↦ ((a / √g : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((a ^ 2 * t : ℝ) : ℂ)) *
          (1 + 2 * (m : ℂ) *
            (((m * cos (2 * m * n * a ^ 2 * t) : ℝ) : ℂ) +
              Complex.I * ((n * sin (2 * m * n * a ^ 2 * t) : ℝ) : ℂ)) /
            ((n * cosh (√2 * m * a * x) + cos (2 * m * n * a ^ 2 * t) : ℝ) : ℂ))) :=
  ⟨1, 1, 1, √2, zero_lt_one, by norm_num, sqrt_pos.mpr (by norm_num),
    by rw [sq_sqrt (by norm_num)]; norm_num, one_ne_zero,
    solutionIV_isUncoupledNonlocalNLS zero_lt_one (by norm_num)
      (sqrt_pos.mpr (by norm_num)) (by rw [sq_sqrt (by norm_num)]; norm_num)⟩

end Papers.arxiv_2209_06976
