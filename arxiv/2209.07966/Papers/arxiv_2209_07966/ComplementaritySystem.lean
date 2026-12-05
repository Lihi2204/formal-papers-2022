module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: A. Dutta and A. K. Das,
"Solution of oligopoly market equilibrium problem using modified newton method",
arXiv:2209.07966 (2022-09-16), https://arxiv.org/abs/2209.07966.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.SymmetricDeriv.Convexity
public import PaperLib.Optimization.Complementarity.PositivelyBounded
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Nonlinear Complementarity Systems via Signed-Square Transformations (`arXiv:2209.07966`, Sec. 2–3)

Formalization of Sections 2 and 3 of A. Dutta and A. K. Das (`arXiv:2209.07966`), reducing the
nonlinear complementarity problem `Complementarity.IsNCPSolution` to an equivalent system of
nonlinear equations `ncpSystemMap` and its $C^3$-smooth cubic specialization `cubicNCPSysMap`,
together with exact Fréchet differentiability and Jacobian formulas and nonsingularity at strictly
positive complementarity solutions.

## Main declarations

- `signedSq_of_nonneg`, `signedSq_of_nonpos`, `hasDerivAt_signedSq`,
  `not_differentiableAt_two_mul_abs_zero`, `two_mul_abs_eq_two_mul_mul_sign`,
  `hasDerivAt_signedSq_sign`, `contDiff_signedSq_cubic`:
  properties of the canonical signed-square function `Real.signedSq` ($x \mapsto x |x|$ from
  `PaperLib.Analysis.Calculus.SymmetricDeriv.Convexity`), including its everywhere-defined
  derivative $2 |x|$ (non-differentiable at $0$, motivating the cubic smoothing) and
  $2 x \,\mathrm{sign}(x)$, and $C^3$ regularity of $x \mapsto (\mathrm{signedSq}(x))^3$.
- `ncpSystemMap`, `ncpSystemMap_def`, `ncpSystemMap_apply`,
  `IsNCPSolution.ncpSystemMap_eq_zero`, `isNCPSolution_iff_forall_ncpSystemMap_eq_zero`,
  `isNCPSolution_iff_ncpSystemMap_eq_zero`, `isNCPSolution_iff_ncpSystemMap_eq_zero_of_strictAnti`,
  `not_isNCPSolution_of_monotone_ncpSystemMap`: the general NCP-to-nonlinear-system map
  $\varphi((f_i(z)-z_i)^2) - \varphi(f_i(z)|f_i(z)|) - \varphi(z_i|z_i|)$, equivalence with
  `Complementarity.IsNCPSolution` for strictly monotone (increasing or decreasing) $\varphi$
  vanishing at $0$, and a `Fin 2` counterexample showing weak monotonicity is insufficient.
- `cubicNCPSysMap`, `cubicNCPSysMap_def`, `cubicNCPSysMap_apply`,
  `isNCPSolution_iff_cubicNCPSysMap_eq_zero`: cubic specialization $\varphi(x) = x^3$ and its NCP
  equivalence.
- `hasFDerivAt_ncpSystemMap`, `jacobianMatrix_ncpSystemMap`, `jacobianMatrix_cubicNCPSysMap`,
  `contDiffAt_cubicNCPSysMap`, `contDiffOn_cubicNCPSysMap`,
  `jacobianMatrix_cubicNCPSysMap_at_pos_sol`, `isUnit_jacobianMatrix_cubicNCPSysMap_of_pos_sol`,
  `exists_cubicNCPSysMap_pos_sol_fin_two`:
  Fréchet differentiability and explicit coordinate Jacobian entries of `ncpSystemMap` and
  `cubicNCPSysMap`, local and setwise $C^k$ regularity ($k \le 3$) of `cubicNCPSysMap`,
  factorization of the Jacobian at a strictly positive NCP solution as
  $\mathrm{diag}(-6 (z^*_i)^5) J_f(z^*)$, unit preservation, and a `Fin 2` non-vacuity witness.

## Source correspondence

- `main.tex` (Sections 2–3, `arXiv:2209.07966`, lines 175–221):
  - Section 2 (Preliminaries, lines 175–177): nonlinear complementarity problem formalized via
    `Complementarity.IsNCPSolution`.
  - `\label{ma}` (lines 180–205): `ncpSystemMap`, `IsNCPSolution.ncpSystemMap_eq_zero`,
    `isNCPSolution_iff_forall_ncpSystemMap_eq_zero`, `isNCPSolution_iff_ncpSystemMap_eq_zero`,
    `isNCPSolution_iff_ncpSystemMap_eq_zero_of_strictAnti`, and
    `not_isNCPSolution_of_monotone_ncpSystemMap`.
  - `\label{ne}` (lines 207–210): `cubicNCPSysMap`, `isNCPSolution_iff_cubicNCPSysMap_eq_zero`,
    `not_differentiableAt_two_mul_abs_zero`, `contDiff_signedSq_cubic`, `contDiffAt_cubicNCPSysMap`,
    `contDiffOn_cubicNCPSysMap`.
  - Partial derivatives and Jacobian structure (lines 211–219): `Real.signedSq`,
    `hasDerivAt_signedSq`, `two_mul_abs_eq_two_mul_mul_sign`, `hasDerivAt_signedSq_sign`,
    `hasFDerivAt_ncpSystemMap`, `jacobianMatrix_ncpSystemMap`, `jacobianMatrix_cubicNCPSysMap`,
    `jacobianMatrix_cubicNCPSysMap_at_pos_sol`, `isUnit_jacobianMatrix_cubicNCPSysMap_of_pos_sol`,
    `exists_cubicNCPSysMap_pos_sol_fin_two`.

## Formalization notes

- **Monotonicity hypothesis in `\label{ma}` (`arXiv:2209.07966`, line 180)**: the source text
  asks for $\phi : \mathbb{R} \to \mathbb{R}$ to be "increasing" with $\phi(0) = 0$. However, the
  sufficiency argument relies on strict monotonicity (`StrictMono φ`) to deduce $x < 0$ from
  $\phi(x) < \phi(0)$. Weak monotonicity (`Monotone φ`) does not suffice:
  `not_isNCPSolution_of_monotone_ncpSystemMap` constructs `φ x := max 0 (x - 1)` with
  `f _ _ := 1` and `z _ := 1`, satisfying `Monotone φ`, `φ 0 = 0`, and `ncpSystemMap φ f z = 0`,
  while `¬ IsNCPSolution f z`.
- **Sign function at zero (`arXiv:2209.07966`, lines 214–218)**: the piecewise definition of
  $\mathrm{sgn}(x)$ in the source specifies only $x > 0$ and $x < 0$. Because the left and right
  derivatives of $x \mapsto x |x|$ both vanish at $0$, the formula $2 x \,\mathrm{sign}(x)$ agrees
  with $2 |x|$ everywhere on $\mathbb{R}$ regardless of $\mathrm{sgn}(0)$, matching Mathlib's
  totalized `Real.sign` (`Real.sign 0 = 0`).
-/

@[expose] public section

namespace Papers.arxiv_2209_07966

open Complementarity Matrix PaperLib
open scoped Topology

/-! ### Signed-square map and cubic $C^3$ regularity -/

section SignedSquare

/-- On `[0, ∞)`, `Real.signedSq x` equals `x ^ 2`. -/
theorem signedSq_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.signedSq x = x ^ 2 := by
  rw [Real.signedSq_apply, abs_of_nonneg hx, sq]

/-- On `(-∞, 0]`, `Real.signedSq x` equals `-(x ^ 2)`. -/
theorem signedSq_of_nonpos {x : ℝ} (hx : x ≤ 0) : Real.signedSq x = -(x ^ 2) := by
  rw [Real.signedSq_apply, abs_of_nonpos hx, mul_neg, sq]

/-- `Real.signedSq` is differentiable everywhere with derivative `2 * |x|`. -/
theorem hasDerivAt_signedSq (x : ℝ) : HasDerivAt Real.signedSq (2 * |x|) x := by
  rw [← Real.deriv_signedSq x]
  exact (Real.contDiff_one_signedSq.differentiable (by norm_num) x).hasDerivAt

/-- The derivative `x ↦ 2 * |x|` of `Real.signedSq` is not differentiable at `0` (so
`Real.signedSq` is not `C^2`, motivating the cubic outer function `φ x = x ^ 3` in
`\label{ne}`). -/
theorem not_differentiableAt_two_mul_abs_zero :
    ¬ DifferentiableAt ℝ (fun x : ℝ ↦ 2 * |x|) 0 := by
  simpa [funext Real.deriv_signedSq] using not_differentiableAt_deriv_signedSq_zero

/-- Identity `2 * |x| = 2 * x * Real.sign x` everywhere on `ℝ`. -/
theorem two_mul_abs_eq_two_mul_mul_sign (x : ℝ) : 2 * |x| = 2 * x * Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [abs_of_neg hx, Real.sign_of_neg hx]
    ring
  · simp
  · rw [abs_of_pos hx, Real.sign_of_pos hx]
    ring

/-- Derivative of `Real.signedSq` expressed via `Real.sign`. -/
theorem hasDerivAt_signedSq_sign (x : ℝ) :
    HasDerivAt Real.signedSq (2 * x * Real.sign x) x :=
  two_mul_abs_eq_two_mul_mul_sign x ▸ hasDerivAt_signedSq x

private lemma contDiff_succ_of_hasDerivAt {n : ℕ} {f f' : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : ContDiff ℝ n f') :
    ContDiff ℝ (n + 1 : ℕ) f := by
  rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : WithTop ℕ∞) + 1 from by norm_cast,
    contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hf x).differentiableAt, fun hn ↦ absurd hn (by simp), ?_⟩
  rwa [show deriv f = f' from funext fun x ↦ (hf x).deriv]

/-- The cubic signed-square map `x ↦ (Real.signedSq x) ^ 3` is `C^3` on `ℝ`. -/
theorem contDiff_signedSq_cubic : ContDiff ℝ 3 (fun x : ℝ ↦ (Real.signedSq x) ^ 3) := by
  let g₁ : ℝ → ℝ := fun x ↦ 6 * x ^ 4 * |x|
  let g₂ : ℝ → ℝ := fun x ↦ 30 * x ^ 3 * |x|
  let g₃ : ℝ → ℝ := fun x ↦ 120 * x ^ 2 * |x|
  have hg₃_cont : Continuous g₃ :=
    (continuous_const.mul (continuous_pow 2)).mul continuous_abs
  have hg₂_deriv : ∀ x : ℝ, HasDerivAt g₂ (g₃ x) x := fun x ↦ by
    have hfun : (fun y : ℝ ↦ 30 * (y ^ 2 * Real.signedSq y)) = g₂ := by
      ext y
      simp only [g₂, Real.signedSq_apply]
      ring
    have hmul : HasDerivAt (fun y : ℝ ↦ y ^ 2 * Real.signedSq y)
        (2 * x * Real.signedSq x + x ^ 2 * (2 * |x|)) x := by
      convert! (hasDerivAt_pow 2 x).fun_mul (hasDerivAt_signedSq x) using 1
      simp
    have hcmul : HasDerivAt (fun y : ℝ ↦ 30 * (y ^ 2 * Real.signedSq y))
        (30 * (2 * x * Real.signedSq x + x ^ 2 * (2 * |x|))) x := by
      convert! hmul.const_mul (30 : ℝ) using 1
    have hval : 30 * (2 * x * Real.signedSq x + x ^ 2 * (2 * |x|)) = g₃ x := by
      simp only [g₃, Real.signedSq_apply]
      ring
    rw [hfun] at hcmul
    exact hval ▸ hcmul
  have hg₁_deriv : ∀ x : ℝ, HasDerivAt g₁ (g₂ x) x := fun x ↦ by
    have hfun : (fun y : ℝ ↦ 6 * (y ^ 3 * Real.signedSq y)) = g₁ := by
      ext y
      simp only [g₁, Real.signedSq_apply]
      ring
    have hmul : HasDerivAt (fun y : ℝ ↦ y ^ 3 * Real.signedSq y)
        (3 * x ^ 2 * Real.signedSq x + x ^ 3 * (2 * |x|)) x := by
      convert! (hasDerivAt_pow 3 x).fun_mul (hasDerivAt_signedSq x) using 1
    have hcmul : HasDerivAt (fun y : ℝ ↦ 6 * (y ^ 3 * Real.signedSq y))
        (6 * (3 * x ^ 2 * Real.signedSq x + x ^ 3 * (2 * |x|))) x := by
      convert! hmul.const_mul (6 : ℝ) using 1
    have hval : 6 * (3 * x ^ 2 * Real.signedSq x + x ^ 3 * (2 * |x|)) = g₂ x := by
      simp only [g₂, Real.signedSq_apply]
      ring
    rw [hfun] at hcmul
    exact hval ▸ hcmul
  have hg_deriv :
      ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ (Real.signedSq y) ^ 3) (g₁ x) x := fun x ↦ by
    have hpow : HasDerivAt (fun y : ℝ ↦ (Real.signedSq y) ^ 3)
        (3 * (Real.signedSq x) ^ 2 * (2 * |x|)) x := by
      convert! (hasDerivAt_signedSq x).fun_pow 3 using 1
    have hval : 3 * (Real.signedSq x) ^ 2 * (2 * |x|) = g₁ x := by
      simp only [g₁, Real.signedSq_apply]
      calc 3 * (x * |x|) ^ 2 * (2 * |x|)
          = 6 * x ^ 2 * |x| ^ 2 * |x| := by ring
        _ = 6 * x ^ 2 * x ^ 2 * |x| := by rw [sq_abs]
        _ = 6 * x ^ 4 * |x| := by ring
    exact hval ▸ hpow
  have hc₀ : ContDiff ℝ (0 : ℕ) g₃ := contDiff_zero.mpr hg₃_cont
  have hc₁ : ContDiff ℝ (1 : ℕ) g₂ := contDiff_succ_of_hasDerivAt hg₂_deriv hc₀
  have hc₂ : ContDiff ℝ (2 : ℕ) g₁ := contDiff_succ_of_hasDerivAt hg₁_deriv hc₁
  exact contDiff_succ_of_hasDerivAt hg_deriv hc₂

end SignedSquare

/-! ### General NCP-to-nonlinear-equation transformation -/

section GeneralSystem

variable {ι : Type*}

/-- The nonlinear system map associated to `φ : ℝ → ℝ` and `f : (ι → ℝ) → (ι → ℝ)`:
`(ncpSystemMap φ f z) i` equals
`φ ((f z i - z i) ^ 2) - φ (Real.signedSq (f z i)) - φ (Real.signedSq (z i))`. -/
noncomputable def ncpSystemMap (φ : ℝ → ℝ) (f : (ι → ℝ) → (ι → ℝ)) (z : ι → ℝ) (i : ι) : ℝ :=
  φ ((f z i - z i) ^ 2) - φ (Real.signedSq (f z i)) - φ (Real.signedSq (z i))

/-- Definitional expansion of `ncpSystemMap`. -/
theorem ncpSystemMap_def (φ : ℝ → ℝ) (f : (ι → ℝ) → (ι → ℝ)) (z : ι → ℝ) :
    ncpSystemMap φ f z =
      fun i ↦ φ ((f z i - z i) ^ 2) - φ (Real.signedSq (f z i)) - φ (Real.signedSq (z i)) :=
  rfl

/-- Coordinatewise evaluation of `ncpSystemMap`. -/
@[simp, grind =]
theorem ncpSystemMap_apply (φ : ℝ → ℝ) (f : (ι → ℝ) → (ι → ℝ)) (z : ι → ℝ) (i : ι) :
    ncpSystemMap φ f z i =
      φ ((f z i - z i) ^ 2) - φ (Real.signedSq (f z i)) - φ (Real.signedSq (z i)) :=
  rfl

/-- Every solution to `NCP(f)` is a root of `ncpSystemMap φ f` whenever `φ 0 = 0`. -/
theorem IsNCPSolution.ncpSystemMap_eq_zero {φ : ℝ → ℝ} {f : (ι → ℝ) → (ι → ℝ)} {z : ι → ℝ}
    (hz : IsNCPSolution f z) (hφ0 : φ 0 = 0) : ncpSystemMap φ f z = 0 := by
  ext i
  rw [Pi.zero_apply, ncpSystemMap_apply]
  rcases _root_.mul_eq_zero.mp (hz.mul_eq_zero i) with hz0 | hf0
  · rw [hz0, sub_zero, Real.signedSq_zero, hφ0, sub_zero,
      signedSq_of_nonneg (hz.map_nonneg i), sub_self]
  · rw [hf0, zero_sub, neg_sq, Real.signedSq_zero, hφ0, sub_zero,
      signedSq_of_nonneg (hz.nonneg i), sub_self]

private lemma nonneg_left_of_ncpScalar_eq_zero {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (hφ0 : φ 0 = 0) {a b : ℝ}
    (h : φ ((a - b) ^ 2) - φ (Real.signedSq a) - φ (Real.signedSq b) = 0) :
    0 ≤ a := by
  by_contra ha
  push Not at ha
  have ha_sq_pos : 0 < a ^ 2 := sq_pos_of_neg ha
  have hsa_neg : Real.signedSq a < 0 := by
    rw [signedSq_of_nonpos ha.le]
    exact neg_lt_zero.mpr ha_sq_pos
  have hφ_sa_neg : φ (Real.signedSq a) < 0 := hφ0 ▸ hφ hsa_neg
  have hφ_diff_nonneg : 0 ≤ φ ((a - b) ^ 2) := hφ0 ▸ hφ.monotone (sq_nonneg _)
  have heq : φ ((a - b) ^ 2) = φ (Real.signedSq a) + φ (Real.signedSq b) := by linarith
  have hlt : φ ((a - b) ^ 2) < φ (Real.signedSq b) := by linarith
  have hφ_sb_pos : 0 < φ (Real.signedSq b) := lt_of_le_of_lt hφ_diff_nonneg hlt
  have hsb_pos : 0 < Real.signedSq b := by
    rw [← hφ0] at hφ_sb_pos
    exact hφ.lt_iff_lt.mp hφ_sb_pos
  have hb_pos : 0 < b := by
    by_contra hb
    have hsb_nonpos : Real.signedSq b ≤ 0 := by
      rw [signedSq_of_nonpos (not_lt.mp hb)]
      exact neg_nonpos.mpr (sq_nonneg b)
    exact not_lt_of_ge hsb_nonpos hsb_pos
  have hdiff_lt_sb : (a - b) ^ 2 < Real.signedSq b := hφ.lt_iff_lt.mp hlt
  rw [signedSq_of_nonneg hb_pos.le] at hdiff_lt_sb
  have hsq_b : b ^ 2 < (b - a) ^ 2 := sq_lt_sq' (by linarith) (by linarith)
  linarith [hsq_b, show (b - a) ^ 2 = (a - b) ^ 2 from by ring]

private lemma complementarity_of_ncpScalar_eq_zero {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (hφ0 : φ 0 = 0) {a b : ℝ}
    (h : φ ((a - b) ^ 2) - φ (Real.signedSq a) - φ (Real.signedSq b) = 0) :
    0 ≤ a ∧ 0 ≤ b ∧ b * a = 0 := by
  have ha : 0 ≤ a := nonneg_left_of_ncpScalar_eq_zero hφ hφ0 h
  have hswap : φ ((b - a) ^ 2) - φ (Real.signedSq b) - φ (Real.signedSq a) = 0 := by
    have hsq : (b - a) ^ 2 = (a - b) ^ 2 := by ring
    rw [hsq]
    linarith
  have hb : 0 ≤ b := nonneg_left_of_ncpScalar_eq_zero hφ hφ0 hswap
  refine ⟨ha, hb, ?_⟩
  by_contra hmul
  rcases mul_ne_zero_iff.mp hmul with ⟨hb_ne, ha_ne⟩
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha_ne)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb_ne)
  have hφ_a2 : 0 < φ (a ^ 2) := hφ0 ▸ hφ (sq_pos_of_pos ha_pos)
  have hφ_b2 : 0 < φ (b ^ 2) := hφ0 ▸ hφ (sq_pos_of_pos hb_pos)
  have heq : φ ((a - b) ^ 2) = φ (a ^ 2) + φ (b ^ 2) := by
    rw [signedSq_of_nonneg ha, signedSq_of_nonneg hb] at h
    linarith
  rcases le_total b a with hba | hab
  · have hdiff_lt : (a - b) ^ 2 < a ^ 2 := sq_lt_sq' (by linarith) (by linarith)
    have hφ_lt : φ ((a - b) ^ 2) < φ (a ^ 2) := hφ hdiff_lt
    linarith
  · have hdiff_lt : (a - b) ^ 2 < b ^ 2 := sq_lt_sq' (by linarith) (by linarith)
    have hφ_lt : φ ((a - b) ^ 2) < φ (b ^ 2) := hφ hdiff_lt
    linarith

/-- Pointwise equivalence between `Complementarity.IsNCPSolution` and vanishing of
`ncpSystemMap` when `φ` is strictly increasing and `φ 0 = 0`. -/
theorem isNCPSolution_iff_forall_ncpSystemMap_eq_zero {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (hφ0 : φ 0 = 0) {f : (ι → ℝ) → (ι → ℝ)} {z : ι → ℝ} :
    IsNCPSolution f z ↔ ∀ i, ncpSystemMap φ f z i = 0 := by
  refine ⟨fun hz i ↦ congrFun (IsNCPSolution.ncpSystemMap_eq_zero hz hφ0) i, fun h ↦ ?_⟩
  rw [isNCPSolution_iff]
  have hcoord : ∀ i, 0 ≤ f z i ∧ 0 ≤ z i ∧ z i * f z i = 0 := fun i ↦
    complementarity_of_ncpScalar_eq_zero hφ hφ0 (by simpa [ncpSystemMap_apply] using h i)
  exact ⟨fun i ↦ (hcoord i).2.1, fun i ↦ (hcoord i).1, fun i ↦ (hcoord i).2.2⟩

/-- Equivalence between `Complementarity.IsNCPSolution` and `ncpSystemMap φ f z = 0` when `φ` is
strictly increasing and `φ 0 = 0`. -/
theorem isNCPSolution_iff_ncpSystemMap_eq_zero {φ : ℝ → ℝ} (hφ : StrictMono φ)
    (hφ0 : φ 0 = 0) {f : (ι → ℝ) → (ι → ℝ)} {z : ι → ℝ} :
    IsNCPSolution f z ↔ ncpSystemMap φ f z = 0 := by
  rw [isNCPSolution_iff_forall_ncpSystemMap_eq_zero hφ hφ0, funext_iff]
  rfl

/-- Equivalence between `Complementarity.IsNCPSolution` and `ncpSystemMap φ f z = 0` when `φ` is
strictly decreasing and `φ 0 = 0`. -/
theorem isNCPSolution_iff_ncpSystemMap_eq_zero_of_strictAnti {φ : ℝ → ℝ} (hφ : StrictAnti φ)
    (hφ0 : φ 0 = 0) {f : (ι → ℝ) → (ι → ℝ)} {z : ι → ℝ} :
    IsNCPSolution f z ↔ ncpSystemMap φ f z = 0 := by
  rw [isNCPSolution_iff_ncpSystemMap_eq_zero hφ.neg (by simp [hφ0]), funext_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  simp only [Pi.zero_apply, ncpSystemMap_apply]
  constructor <;> intro h <;> linarith

/-- Sharpness counterexample for `\label{ma}`: if `StrictMono φ` is weakened to `Monotone φ`
(with `φ 0 = 0`), then `ncpSystemMap φ f z = 0` no longer implies `IsNCPSolution f z`. -/
theorem not_isNCPSolution_of_monotone_ncpSystemMap :
    let φ : ℝ → ℝ := fun x ↦ max 0 (x - 1)
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun _ _ ↦ 1
    let z : Fin 2 → ℝ := fun _ ↦ 1
    Monotone φ ∧ φ 0 = 0 ∧ ncpSystemMap φ f z = 0 ∧ ¬ IsNCPSolution f z := by
  intro φ f z
  refine ⟨fun _ _ h ↦ max_le_max le_rfl (sub_le_sub_right h 1), by norm_num [φ], ?_, ?_⟩
  · ext i
    simp [ncpSystemMap_apply, φ, f, z]
  · intro hsol
    have h0 := hsol.mul_eq_zero 0
    norm_num [f, z] at h0

end GeneralSystem

/-! ### Cubic NCP nonlinear system specialization -/

section CubicSystem

variable {ι : Type*}

/-- The cubic nonlinear system map associated to an NCP `f`, specializing `ncpSystemMap` to
`φ x = x ^ 3`. -/
noncomputable def cubicNCPSysMap (f : (ι → ℝ) → (ι → ℝ)) : (ι → ℝ) → (ι → ℝ) :=
  ncpSystemMap (fun x ↦ x ^ 3) f

/-- Definitional expansion of `cubicNCPSysMap`. -/
theorem cubicNCPSysMap_def (f : (ι → ℝ) → (ι → ℝ)) :
    cubicNCPSysMap f = ncpSystemMap (fun x ↦ x ^ 3) f :=
  rfl

/-- Coordinatewise evaluation of `cubicNCPSysMap`. -/
@[simp, grind =]
theorem cubicNCPSysMap_apply (f : (ι → ℝ) → (ι → ℝ)) (z : ι → ℝ) (i : ι) :
    cubicNCPSysMap f z i =
      ((f z i - z i) ^ 2) ^ 3 - (Real.signedSq (f z i)) ^ 3 - (Real.signedSq (z i)) ^ 3 :=
  rfl

/-- Equivalence between `Complementarity.IsNCPSolution` and `cubicNCPSysMap f z = 0`. -/
theorem isNCPSolution_iff_cubicNCPSysMap_eq_zero {f : (ι → ℝ) → (ι → ℝ)} {z : ι → ℝ} :
    IsNCPSolution f z ↔ cubicNCPSysMap f z = 0 :=
  isNCPSolution_iff_ncpSystemMap_eq_zero (Odd.strictMono_pow (by decide : Odd 3)) (by norm_num)

end CubicSystem

/-! ### Fréchet differentiability and Jacobian structure (`lines 211–219`) -/

section JacobianStructure

variable {ι : Type*}

/-- Fréchet differentiability of `ncpSystemMap` at `z` with explicit coordinate linear map
formula when `f` has Fréchet derivative `L` at `z` and `φ` is differentiable at the three scalar
arguments of each coordinate. -/
theorem hasFDerivAt_ncpSystemMap [Finite ι] {φ : ℝ → ℝ} {f : (ι → ℝ) → (ι → ℝ)}
    {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {z : ι → ℝ} {φ'_diff φ'_f φ'_z : ι → ℝ}
    (hf : HasFDerivAt f L z)
    (hφ_diff : ∀ i, HasDerivAt φ (φ'_diff i) ((f z i - z i) ^ 2))
    (hφ_f : ∀ i, HasDerivAt φ (φ'_f i) (Real.signedSq (f z i)))
    (hφ_z : ∀ i, HasDerivAt φ (φ'_z i) (Real.signedSq (z i))) :
    HasFDerivAt (ncpSystemMap φ f)
      (ContinuousLinearMap.pi fun i ↦
        (φ'_diff i * (2 * (f z i - z i))) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp L -
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) -
          (φ'_f i * (2 * f z i * Real.sign (f z i))) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp L) -
          (φ'_z i * (2 * z i * Real.sign (z i))) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i)
      z := by
  let _ := Fintype.ofFinite ι
  rw [hasFDerivAt_pi]
  intro i
  let pI : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i
  have hpI : HasFDerivAt (fun w : ι → ℝ ↦ w i) pI z := pI.hasFDerivAt
  have hfi : HasFDerivAt (fun w : ι → ℝ ↦ f w i) (pI.comp L) z := pI.hasFDerivAt.comp z hf
  have hdiff : HasFDerivAt (fun w : ι → ℝ ↦ φ ((f w i - w i) ^ 2))
      ((φ'_diff i * (2 * (f z i - z i))) • (pI.comp L - pI)) z := by
    have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2) (2 * (f z i - z i)) (f z i - z i) := by
      convert! hasDerivAt_pow 2 (f z i - z i) using 1
      simp
    have hcomp : HasDerivAt (fun u : ℝ ↦ φ (u ^ 2))
        (φ'_diff i * (2 * (f z i - z i))) (f z i - z i) :=
      (hφ_diff i).comp (h := fun u : ℝ ↦ u ^ 2) (f z i - z i) hsq
    convert! hcomp.comp_hasFDerivAt z (hfi.fun_sub hpI) using 1
  have hsf : HasFDerivAt (fun w : ι → ℝ ↦ φ (Real.signedSq (f w i)))
      ((φ'_f i * (2 * f z i * Real.sign (f z i))) • (pI.comp L)) z := by
    have hcomp : HasDerivAt (fun u : ℝ ↦ φ (Real.signedSq u))
        (φ'_f i * (2 * f z i * Real.sign (f z i))) (f z i) :=
      (hφ_f i).comp (h := Real.signedSq) (f z i) (hasDerivAt_signedSq_sign (f z i))
    convert! hcomp.comp_hasFDerivAt z hfi using 1
  have hsz : HasFDerivAt (fun w : ι → ℝ ↦ φ (Real.signedSq (w i)))
      ((φ'_z i * (2 * z i * Real.sign (z i))) • pI) z := by
    have hcomp : HasDerivAt (fun u : ℝ ↦ φ (Real.signedSq u))
        (φ'_z i * (2 * z i * Real.sign (z i))) (z i) :=
      (hφ_z i).comp (h := Real.signedSq) (z i) (hasDerivAt_signedSq_sign (z i))
    convert! hcomp.comp_hasFDerivAt z hpI using 1
  convert! (hdiff.fun_sub hsf).fun_sub hsz using 1

/-- Explicit `(i, j)`-entry formula for the Jacobian matrix of `ncpSystemMap`. -/
theorem jacobianMatrix_ncpSystemMap [Finite ι] [DecidableEq ι] {φ : ℝ → ℝ}
    {f : (ι → ℝ) → (ι → ℝ)} {L : (ι → ℝ) →L[ℝ] (ι → ℝ)} {z : ι → ℝ}
    {φ'_diff φ'_f φ'_z : ι → ℝ} (hf : HasFDerivAt f L z)
    (hφ_diff : ∀ i, HasDerivAt φ (φ'_diff i) ((f z i - z i) ^ 2))
    (hφ_f : ∀ i, HasDerivAt φ (φ'_f i) (Real.signedSq (f z i)))
    (hφ_z : ∀ i, HasDerivAt φ (φ'_z i) (Real.signedSq (z i))) (i j : ι) :
    jacobianMatrix (ncpSystemMap φ f) z i j =
      φ'_diff i * (2 * (f z i - z i) * (L (Pi.single j 1) i - (if i = j then 1 else 0))) -
        φ'_f i * (2 * f z i * Real.sign (f z i) * L (Pi.single j 1) i) -
        φ'_z i * (2 * z i * Real.sign (z i) * (if i = j then 1 else 0)) := by
  rw [jacobianMatrix_of_hasFDerivAt (hasFDerivAt_ncpSystemMap hf hφ_diff hφ_f hφ_z)]
  simp [Matrix.of_apply, Pi.single_apply, eq_comm]
  ring

/-- Explicit `(i, j)`-entry formula for the Jacobian matrix of `cubicNCPSysMap`, specializing
`jacobianMatrix_ncpSystemMap` to `φ x = x ^ 3`. -/
theorem jacobianMatrix_cubicNCPSysMap [Finite ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {z : ι → ℝ} (hf : DifferentiableAt ℝ f z) (i j : ι) :
    jacobianMatrix (cubicNCPSysMap f) z i j =
      3 * ((f z i - z i) ^ 2) ^ 2 *
        (2 * (f z i - z i) * (jacobianMatrix f z i j - (if i = j then 1 else 0))) -
      3 * (Real.signedSq (f z i)) ^ 2 *
        (2 * f z i * Real.sign (f z i) * jacobianMatrix f z i j) -
      3 * (Real.signedSq (z i)) ^ 2 *
        (2 * z i * Real.sign (z i) * (if i = j then 1 else 0)) := by
  have hφ_diff : ∀ k, HasDerivAt (fun x : ℝ ↦ x ^ 3)
      (3 * ((f z k - z k) ^ 2) ^ 2) ((f z k - z k) ^ 2) := fun k ↦ by
    simpa using hasDerivAt_pow 3 ((f z k - z k) ^ 2)
  have hφ_f : ∀ k, HasDerivAt (fun x : ℝ ↦ x ^ 3)
      (3 * (Real.signedSq (f z k)) ^ 2) (Real.signedSq (f z k)) := fun k ↦ by
    simpa using hasDerivAt_pow 3 (Real.signedSq (f z k))
  have hφ_z : ∀ k, HasDerivAt (fun x : ℝ ↦ x ^ 3)
      (3 * (Real.signedSq (z k)) ^ 2) (Real.signedSq (z k)) := fun k ↦ by
    simpa using hasDerivAt_pow 3 (Real.signedSq (z k))
  rw [cubicNCPSysMap_def,
    jacobianMatrix_ncpSystemMap hf.hasFDerivAt hφ_diff hφ_f hφ_z i j,
    jacobianMatrix_apply]

/-- Local `C^k` regularity of `cubicNCPSysMap f` at `z` whenever `f` is `C^k` at `z` and
`k ≤ 3`. -/
theorem contDiffAt_cubicNCPSysMap [Fintype ι] {k : WithTop ℕ∞} {f : (ι → ℝ) → (ι → ℝ)}
    {z : ι → ℝ} (hf : ContDiffAt ℝ k f z) (hk : k ≤ 3) :
    ContDiffAt ℝ k (cubicNCPSysMap f) z := by
  refine contDiffAt_pi' fun i ↦ ?_
  have hfi : ContDiffAt ℝ k (fun w : ι → ℝ ↦ f w i) z := contDiffAt_pi.mp hf i
  have hzi : ContDiffAt ℝ k (fun w : ι → ℝ ↦ w i) z := contDiffAt_apply ℝ (fun _ : ι ↦ ℝ) i z
  have hdiff : ContDiffAt ℝ k (fun w : ι → ℝ ↦ ((f w i - w i) ^ 2) ^ 3) z :=
    ((hfi.sub hzi).pow 2).pow 3
  have hcubic : ContDiff ℝ k (fun x : ℝ ↦ (Real.signedSq x) ^ 3) :=
    contDiff_signedSq_cubic.of_le hk
  have hsf : ContDiffAt ℝ k (fun w : ι → ℝ ↦ (Real.signedSq (f w i)) ^ 3) z :=
    hcubic.contDiffAt.comp z hfi
  have hsz : ContDiffAt ℝ k (fun w : ι → ℝ ↦ (Real.signedSq (w i)) ^ 3) z :=
    hcubic.contDiffAt.comp z hzi
  simpa [cubicNCPSysMap_apply] using (hdiff.sub hsf).sub hsz

/-- Setwise `C^k` regularity of `cubicNCPSysMap f` on `s` whenever `f` is `C^k` on `s` and
`k ≤ 3`. -/
theorem contDiffOn_cubicNCPSysMap [Fintype ι] {k : WithTop ℕ∞} {f : (ι → ℝ) → (ι → ℝ)}
    {s : Set (ι → ℝ)} (hf : ContDiffOn ℝ k f s) (hk : k ≤ 3) :
    ContDiffOn ℝ k (cubicNCPSysMap f) s := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  have hfi : ContDiffOn ℝ k (fun w : ι → ℝ ↦ f w i) s := contDiffOn_pi.mp hf i
  have hzi : ContDiffOn ℝ k (fun w : ι → ℝ ↦ w i) s :=
    (contDiff_apply ℝ (fun _ : ι ↦ ℝ) i).contDiffOn
  have hdiff : ContDiffOn ℝ k (fun w : ι → ℝ ↦ ((f w i - w i) ^ 2) ^ 3) s :=
    ((hfi.sub hzi).pow 2).pow 3
  have hcubic : ContDiffOn ℝ k (fun x : ℝ ↦ (Real.signedSq x) ^ 3) Set.univ :=
    (contDiff_signedSq_cubic.of_le hk).contDiffOn
  have hsf : ContDiffOn ℝ k (fun w : ι → ℝ ↦ (Real.signedSq (f w i)) ^ 3) s :=
    hcubic.comp hfi (Set.mapsTo_univ _ _)
  have hsz : ContDiffOn ℝ k (fun w : ι → ℝ ↦ (Real.signedSq (w i)) ^ 3) s :=
    hcubic.comp hzi (Set.mapsTo_univ _ _)
  simpa [cubicNCPSysMap_apply] using (hdiff.sub hsf).sub hsz

/-- At a strictly positive NCP solution `zStar` of a differentiable map `f`, the Jacobian matrix
of `cubicNCPSysMap f` factors as `Matrix.diagonal (fun i ↦ -(6 * (zStar i) ^ 5)) *
jacobianMatrix f zStar`. -/
theorem jacobianMatrix_cubicNCPSysMap_at_pos_sol [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {zStar : ι → ℝ} (hf : DifferentiableAt ℝ f zStar)
    (hzStar : IsNCPSolution f zStar) (hzStar_pos : ∀ i, 0 < zStar i) :
    jacobianMatrix (cubicNCPSysMap f) zStar =
      Matrix.diagonal (fun i ↦ -(6 * (zStar i) ^ 5)) * jacobianMatrix f zStar := by
  have hf_zero : ∀ i, f zStar i = 0 := fun i ↦
    (mul_eq_zero.mp (hzStar.mul_eq_zero i)).resolve_left (hzStar_pos i).ne'
  have hφ_diff : ∀ i, HasDerivAt (fun x : ℝ ↦ x ^ 3)
      (3 * ((f zStar i - zStar i) ^ 2) ^ 2) ((f zStar i - zStar i) ^ 2) := fun i ↦ by
    simpa using hasDerivAt_pow 3 ((f zStar i - zStar i) ^ 2)
  have hφ_f : ∀ i, HasDerivAt (fun x : ℝ ↦ x ^ 3)
      (3 * (Real.signedSq (f zStar i)) ^ 2) (Real.signedSq (f zStar i)) := fun i ↦ by
    simpa using hasDerivAt_pow 3 (Real.signedSq (f zStar i))
  have hφ_z : ∀ i, HasDerivAt (fun x : ℝ ↦ x ^ 3)
      (3 * (Real.signedSq (zStar i)) ^ 2) (Real.signedSq (zStar i)) := fun i ↦ by
    simpa using hasDerivAt_pow 3 (Real.signedSq (zStar i))
  ext i j
  rw [cubicNCPSysMap_def,
    jacobianMatrix_ncpSystemMap hf.hasFDerivAt hφ_diff hφ_f hφ_z i j,
    Matrix.diagonal_mul, jacobianMatrix_apply, hf_zero i, zero_sub, neg_sq,
    signedSq_of_nonneg (hzStar_pos i).le, Real.sign_of_pos (hzStar_pos i)]
  simp only [Real.signedSq_zero, mul_zero, zero_mul, sub_zero, mul_one]
  ring

/-- If `f` is differentiable at a strictly positive NCP solution `zStar` and its Jacobian matrix
`jacobianMatrix f zStar` is a unit, then `jacobianMatrix (cubicNCPSysMap f) zStar` is also a
unit. -/
theorem isUnit_jacobianMatrix_cubicNCPSysMap_of_pos_sol [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → (ι → ℝ)} {zStar : ι → ℝ} (hf : DifferentiableAt ℝ f zStar)
    (hzStar : IsNCPSolution f zStar) (hzStar_pos : ∀ i, 0 < zStar i)
    (hJ : IsUnit (jacobianMatrix f zStar)) :
    IsUnit (jacobianMatrix (cubicNCPSysMap f) zStar) := by
  rw [jacobianMatrix_cubicNCPSysMap_at_pos_sol hf hzStar hzStar_pos]
  have hdiag : IsUnit (Matrix.diagonal fun i ↦ -(6 * (zStar i) ^ 5)) := by
    rw [Matrix.isUnit_diagonal, Pi.isUnit_iff]
    intro i
    exact Ne.isUnit (neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero 5 (hzStar_pos i).ne')))
  exact hdiag.mul hJ

/-- Non-vacuity witness on `Fin 2 → ℝ`: `f z := z - ![1, 2]` has strictly positive NCP
solution `zStar := ![1, 2]` at which `f` is `C^3`, `cubicNCPSysMap f zStar = 0`, and both
Jacobian matrices are units. -/
theorem exists_cubicNCPSysMap_pos_sol_fin_two :
    ∃ (f : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (zStar : Fin 2 → ℝ),
      ContDiff ℝ 3 f ∧ (∀ i, 0 < zStar i) ∧ IsNCPSolution f zStar ∧
        cubicNCPSysMap f zStar = 0 ∧ IsUnit (jacobianMatrix f zStar) ∧
        IsUnit (jacobianMatrix (cubicNCPSysMap f) zStar) := by
  let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦ z - ![1, 2]
  let zStar : Fin 2 → ℝ := ![1, 2]
  have hf_c3 : ContDiff ℝ 3 f := contDiff_id.sub contDiff_const
  have hz_pos : ∀ i, 0 < zStar i := fun i ↦ by fin_cases i <;> norm_num [zStar]
  have hsol : IsNCPSolution f zStar := by
    rw [isNCPSolution_iff]
    refine ⟨fun i ↦ (hz_pos i).le, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> simp [f, zStar]
    · fin_cases i <;> simp [f, zStar]
  have hsys : cubicNCPSysMap f zStar = 0 := isNCPSolution_iff_cubicNCPSysMap_eq_zero.mp hsol
  have hf_deriv : HasFDerivAt f (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) zStar := by
    have hsub :=
      (hasFDerivAt_id (𝕜 := ℝ) zStar).sub (hasFDerivAt_const (![1, 2] : Fin 2 → ℝ) zStar)
    rwa [sub_zero] at hsub
  have hJ_unit : IsUnit (jacobianMatrix f zStar) := by
    have hJ_eq : jacobianMatrix f zStar = 1 := by
      rw [jacobianMatrix_of_hasFDerivAt hf_deriv]
      ext i j
      simp [Matrix.one_apply, Pi.single_apply]
    rw [hJ_eq]
    exact isUnit_one
  exact ⟨f, zStar, hf_c3, hz_pos, hsol, hsys, hJ_unit,
    isUnit_jacobianMatrix_cubicNCPSysMap_of_pos_sol
      hf_deriv.differentiableAt hsol hz_pos hJ_unit⟩

end JacobianStructure

end Papers.arxiv_2209_07966

end
