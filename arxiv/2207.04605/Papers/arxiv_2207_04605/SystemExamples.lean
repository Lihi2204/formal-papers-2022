module

/- Source paper attribution (adapted work):
   Adapted from: Kyung Soo Rim, "Analytic Implicit Functions", arXiv:2207.04605 (v1),
   https://arxiv.org/abs/2207.04605.
   Copyright (c) 2022 Kyung Soo Rim, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original author or licensors is implied.
   See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2207_04605.AnalyticSystem
public import Papers.arxiv_2207_04605.Defs
public import Papers.arxiv_2207_04605.IntegralRepresentation
public import Papers.arxiv_2207_04605.PolynomialImplicit
public import Papers.arxiv_2207_04605.VandermondeTensor

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# Examples of Systems of Analytic Implicit Functions

Formalization of Examples 5.1–5.4 in Section 5 of Kyung Soo Rim's *Analytic Implicit Functions*
(`arXiv:2207.04605v1`), illustrating variable-order selection, derivative replacement for
even-multiplicity factors, nondegenerate triangular elimination with exact polynomial coefficient
recovery, and degenerate-origin branch separation.

## Main declarations

* Example 5.1 (lines 1402–1422): `ex51F`, `ex51F_def`, `ex51_signY_const_nondependent`,
  `ex51_not_hasSingleJumpOn_nondependent`, `ex51F_hasEliminationJumps`, and
  `ex51F_unique_solution` (`f₁(x, y, z) = y - 1`, `f₂(x, y, z) = x` at `(0, 1, 1)`).
* Example 5.2 (lines 1424–1440): `ex52F`, `ex52F_def`, `ex52FDeriv`, `ex52FDeriv_def`,
  `ex52F_signY_const`, `ex52F_not_hasSingleJumpOn`, `ex52F_not_hasOrientedUniqueRootOn`,
  `ex52FDeriv_hasEliminationJumps`, and `ex52F_zero_iff_ex52FDeriv_zero`
  (`f₁(x, y, z) = y - 1`, `f₂(x, y, z) = (z - 1)^2` at `(0, 1, 1)`).
* Example 5.3 (`\label{nondege}`, lines 1738–1902): `ex53F`, `ex53F_def`, `ex53F_base_and_jacobian`,
  `ex53F_corollary_ift2assumption3`, `ex53F2_hasSingleJumpOn`, `ex53F1_hasSingleJumpOn`,
  `ex53H2Coeff`, `ex53H2_polyCoeffTensor`, `ex53F1Reduced`, and `ex53F1Reduced_hasSingleJumpOn`
  (`f₁(x, y, z) = x + y^2 + z^3 - 6`, `f₂(x, y, z) = x^3 y - z - 1` at `(1, 2, 1)`).
* Example 5.4 (`\label{dege}`, lines 1910–2160): `ex54F1`, `ex54F2`, `ex54F`, `ex54Z1`, `ex54Z2`,
  `ex54_degenerate_at_origin`, `ex54_hasOrientedUniqueRootOn`, `ex54_not_hasSingleJumpOn_origin`,
  `ex54_hasSingleJumpOn_pos`, and `ex54_difference_root`
  (`f₁(x, y, z) = x^2 + y^2 + (x - 1) z^2`, `f₂(x, y, z) = x^2 + 2 y^2 + (y - 1) z^2` at
  `(0, 0, 0)`).

## Source correspondence

* `Implicit_function_theorem2022-v12_final.tex` (`arXiv:2207.04605v1`), Section 5:
  - Example 5.1 (lines 1402–1422),
  - Example 5.2 (lines 1424–1440),
  - Example 5.3 (`\label{nondege}`, lines 1738–1902),
  - Example 5.4 (`\label{dege}`, lines 1910–2160).
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace Papers.arxiv_2207_04605

/-! ### Shared Elementary Sign-Constancy and Vector Helpers -/

private theorem snocVec1_zero (v : Fin 1 → ℝ) (t : ℝ) : snocVec v t 0 = v 0 :=
  snocVec_castSucc v t 0
private theorem snocVec1_one (v : Fin 1 → ℝ) (t : ℝ) : snocVec v t 1 = t := snocVec_last v t
private theorem snocVec0_zero (v : Fin 0 → ℝ) (t : ℝ) : snocVec v t 0 = t := snocVec_last v t
private theorem lastEqFun_eval {n m : ℕ}
    (f : (Fin n → ℝ) × (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)) (i : Fin (m + 1))
    (p : ((Fin n → ℝ) × (Fin m → ℝ)) × ℝ) : lastEqFun f i p = f (p.1.1, snocVec p.1.2 p.2) i := rfl

private theorem not_hasSingleJumpOn_of_const_signY {X : Type*} {f : X × ℝ → ℝ}
    {R : Set X} {c d : ℝ} {x : X} (hx : x ∈ R) {v : ℝ}
    (hconst : ∀ y ∈ Icc c d, signY f x y = v) : ¬ HasSingleJumpOn f R c d := fun hj ↦ by
  obtain ⟨y₀, hy₀, _, hcross⟩ := ((hasSingleJumpOn_def f R c d).mp hj).2 x hx
  exact hcross.not_continuousWithinAt_signY hy₀
    ((continuousOn_const.congr fun y hy ↦ hconst y hy) y₀ (Ioo_subset_Icc_self hy₀))

private theorem not_hasOrientedUniqueRootOn_of_pos_off {X : Type*} {f : X × ℝ → ℝ}
    {R : Set X} {c d : ℝ} {x : X} (hx : x ∈ R) {y₀ : ℝ} (hy₀ : y₀ ∈ Ioo c d)
    (hpos : ∀ y ∈ Icc c d, y ≠ y₀ → 0 < f (x, y)) : ¬ HasOrientedUniqueRootOn f R c d := fun hr ↦ by
  obtain ⟨y₁, hy₁, s, hc⟩ := ((hasOrientedUniqueRootOn_def f R c d).mp hr).2 x hx
  have hc' := (isOrientedCrossAt_def f c d x s y₁).mp hc
  have hy_eq : y₁ = y₀ := by_contra fun hne ↦ (hpos y₁ hy₁ hne).ne' hc'.2.2.1
  subst hy_eq
  have hleft := hc'.2.1 c ⟨le_rfl, hy₀.1⟩
  have hright := hc'.2.2.2 d ⟨hy₀.2, le_rfl⟩
  have hfc := hpos c ⟨le_rfl, (lt_trans hy₀.1 hy₀.2).le⟩ hy₀.1.ne
  have hfd := hpos d ⟨(lt_trans hy₀.1 hy₀.2).le, le_rfl⟩ hy₀.2.ne'
  rcases hc'.1 with rfl | rfl <;> nlinarith

/-! ### Example 5.1: Variable Ordering and Elimination Permutation -/

section Example51

/-- Example 5.1 system with `z` as independent variable (`Fin 1 → ℝ`) and `(x, y)` as dependent
variables (`Fin 2 → ℝ`): `f₁(z, x, y) = y - 1`, `f₂(z, x, y) = x`. -/
def ex51F (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ := ![p.2 1 - 1, p.2 0]

theorem ex51F_def (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : ex51F p = ![p.2 1 - 1, p.2 0] := rfl

/-- Constant-in-vertical-variable signum identities for `f₁(x, y, z) = y - 1` and
`f₂(x, y, z) = x`: treating `z` as dependent in `f₁` or `f₂`, `x` as dependent in `f₁`, or `y` as
dependent in `f₂` produces a vertical signum independent of the vertical coordinate. -/
theorem ex51_signY_const_nondependent (x y z : ℝ) :
    (∀ t : ℝ, signY (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2 - 1) (x, y) t = if 0 ≤ y - 1 then 1 else -1) ∧
    (∀ t : ℝ, signY (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) (x, y) t = if 0 ≤ x then 1 else -1) ∧
    (∀ t : ℝ, signY (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 - 1) (y, z) t = if 0 ≤ y - 1 then 1 else -1) ∧
    (∀ t : ℝ, signY (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) (x, z) t = if 0 ≤ x then 1 else -1) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> simp [signY_def]

/-- None of the four non-dependent variable pairings `(f₁, z)`, `(f₂, z)`, `(f₁, x)`, `(f₂, y)`
satisfies `HasSingleJumpOn` on any rectangle containing the corresponding base projection and any
vertical interval `[c, d]`. -/
theorem ex51_not_hasSingleJumpOn_nondependent {Rxy Ryz Rxz : Set (ℝ × ℝ)} {c d : ℝ}
    (hxy : (0, 1) ∈ Rxy) (hyz : (1, 1) ∈ Ryz) (hxz : (0, 1) ∈ Rxz) :
    ¬ HasSingleJumpOn (fun p : (ℝ × ℝ) × ℝ ↦ p.1.2 - 1) Rxy c d ∧
    ¬ HasSingleJumpOn (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) Rxy c d ∧
    ¬ HasSingleJumpOn (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 - 1) Ryz c d ∧
    ¬ HasSingleJumpOn (fun p : (ℝ × ℝ) × ℝ ↦ p.1.1) Rxz c d :=
  ⟨not_hasSingleJumpOn_of_const_signY hxy fun t _ ↦ (ex51_signY_const_nondependent 0 1 1).1 t,
   not_hasSingleJumpOn_of_const_signY hxy fun t _ ↦ (ex51_signY_const_nondependent 0 1 1).2.1 t,
   not_hasSingleJumpOn_of_const_signY hyz fun t _ ↦ (ex51_signY_const_nondependent 0 1 1).2.2.1 t,
   not_hasSingleJumpOn_of_const_signY hxz fun t _ ↦ (ex51_signY_const_nondependent 0 1 1).2.2.2 t⟩

/-- With `z` as independent variable and `(x, y)` as dependent variables, `ex51F` vanishes at
`(![1], ![0, 1])` and satisfies `HasEliminationJumps` on `[0, 2] × [-1, 1] × [0, 2]` with the
swapping permutation `φ = Equiv.swap 0 1` (`φ(0) = 1`, `φ(1) = 0`). -/
theorem ex51F_hasEliminationJumps :
    ex51F (![1], ![0, 1]) = 0 ∧
      HasEliminationJumps ex51F (Equiv.swap 0 1) ![0] ![2] ![-1, 0] ![1, 2] := by
  refine ⟨by ext j; fin_cases j <;> simp [ex51F_def], ?_, ?_, trivial⟩
  · have hφ : (Equiv.swap (0 : Fin 2) 1) (Fin.last 1) = 0 := by decide
    rw [hasSingleJumpOn_def, show lastCoord (![-1, 0] : Fin 2 → ℝ) = 0 from rfl,
      show lastCoord (![1, 2] : Fin 2 → ℝ) = 2 from rfl]
    refine ⟨by norm_num, fun p _ ↦ ⟨1, ⟨by norm_num, by norm_num⟩, 1,
      (isOrientedCrossAt_def _ _ _ _ _ _).mpr ⟨Or.inl rfl, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩⟩⟩
    · rw [lastEqFun_eval, hφ, ex51F_def]; simp only [Matrix.cons_val_zero, snocVec1_one]
      linarith [ht.2]
    · rw [lastEqFun_eval, hφ, ex51F_def]; simp [snocVec1_one]
    · rw [lastEqFun_eval, hφ, ex51F_def]; simp only [Matrix.cons_val_zero, snocVec1_one]
      linarith [ht.1]
  · have hφ : (Equiv.swap (0 : Fin 2) 1) (Fin.last 1) = 0 := by decide
    have hrem : (removePerm (Equiv.swap (0 : Fin 2) 1)) (Fin.last 0) = 0 := Subsingleton.elim _ _
    have hsucc : ((Equiv.swap (0 : Fin 2) 1) (Fin.last 1)).succAbove 0 = 1 := by rw [hφ]; rfl
    rw [hasSingleJumpOn_def, show lastCoord (initVec (![-1, 0] : Fin 2 → ℝ)) = -1 from rfl,
      show lastCoord (initVec (![1, 2] : Fin 2 → ℝ)) = 1 from rfl]
    refine ⟨by norm_num, fun p _ ↦ ⟨0, ⟨by norm_num, by norm_num⟩, 1,
      (isOrientedCrossAt_def _ _ _ _ _ _).mpr ⟨Or.inl rfl, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩⟩⟩
    · rw [lastEqFun_eval, elimStepFun_apply, hrem, hsucc, ex51F_def]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, snocVec1_zero, snocVec0_zero]
      linarith [ht.2]
    · rw [lastEqFun_eval, elimStepFun_apply, hrem, hsucc, ex51F_def]
      simp [snocVec1_zero, snocVec0_zero]
    · rw [lastEqFun_eval, elimStepFun_apply, hrem, hsucc, ex51F_def]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, snocVec1_zero, snocVec0_zero]
      linarith [ht.1]

/-- On `[0, 2] × [-1, 1] × [0, 2]`, the unique implicit solution of `ex51F (z, y) = 0` given by
Lemma 5.1 is the constant map `z ↦ ![0, 1]`. -/
theorem ex51F_unique_solution :
    ∀ z ∈ boxRect (![0] : Fin 1 → ℝ) ![2],
      solveElim (elimFamilyOf ex51F (Equiv.swap 0 1) ![-1, 0] ![1, 2]) z = ![0, 1] ∧
      ∀ y ∈ boxRect (![-1, 0] : Fin 2 → ℝ) ![1, 2], ex51F (z, y) = 0 ↔ y = ![0, 1] := by
  have hcont : ContinuousOn ex51F
      (boxRect (![0] : Fin 1 → ℝ) ![2] ×ˢ boxRect (![-1, 0] : Fin 2 → ℝ) ![1, 2]) :=
    Continuous.continuousOn <| continuous_pi fun j ↦ by
      fin_cases j
      · change Continuous fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ p.2 1 - 1; fun_prop
      · change Continuous fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ p.2 0; fun_prop
  obtain ⟨_, _, huniq⟩ := lemma_system_elimination_of_hasEliminationJumps
    (fun k ↦ by fin_cases k; norm_num) hcont ex51F_hasEliminationJumps.2
  intro z hz
  have hmem01 : (![0, 1] : Fin 2 → ℝ) ∈ boxRect ![-1, 0] ![1, 2] :=
    mem_boxRect.mpr fun j ↦ by fin_cases j <;> norm_num
  have hzero01 : ex51F (z, ![0, 1]) = 0 := by ext j; fin_cases j <;> simp [ex51F_def]
  have hsol : solveElim (elimFamilyOf ex51F (Equiv.swap 0 1) ![-1, 0] ![1, 2]) z = ![0, 1] :=
    (huniq z hz ![0, 1] hmem01 hzero01).symm
  exact ⟨hsol, fun y hy ↦ ⟨fun hfy ↦ (huniq z hz y hy hfy).trans hsol, fun h ↦ h ▸ hzero01⟩⟩

end Example51

/-! ### Example 5.2: Repeated Factor and Partial-Derivative Replacement -/

section Example52

/-- Example 5.2 system `f₁(x, y, z) = y - 1`, `f₂(x, y, z) = (z - 1)^2` with independent variable
`x` (`Fin 1 → ℝ`) and dependent variables `(y, z)` (`Fin 2 → ℝ`). -/
def ex52F (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ := ![p.2 0 - 1, (p.2 1 - 1) ^ 2]

theorem ex52F_def (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : ex52F p = ![p.2 0 - 1, (p.2 1 - 1) ^ 2] := rfl

/-- Derivative-replaced system `(f₁, ∂_z f₂) = (y - 1, 2 (z - 1))` for Example 5.2. -/
def ex52FDeriv (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ := ![p.2 0 - 1, 2 * (p.2 1 - 1)]

theorem ex52FDeriv_def (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    ex52FDeriv p = ![p.2 0 - 1, 2 * (p.2 1 - 1)] := rfl

/-- Component `1` of `ex52F` is nonnegative everywhere, so `signY (lastEqFun ex52F 1)` is
identically `1` for every `(x, y)` and `z`. -/
theorem ex52F_signY_const (p : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (z : ℝ) :
    0 ≤ lastEqFun ex52F 1 (p, z) ∧ signY (lastEqFun ex52F 1) p z = 1 := by
  have hnn : 0 ≤ lastEqFun ex52F 1 (p, z) := by
    rw [lastEqFun_eval, ex52F_def]; simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact sq_nonneg _
  exact ⟨hnn, signY_of_nonneg hnn⟩

/-- Because `signY (lastEqFun ex52F 1)` is identically `1`, `lastEqFun ex52F 1` fails
`HasSingleJumpOn` on every rectangle containing `(![0], ![1])` and every `[c, d]`. -/
theorem ex52F_not_hasSingleJumpOn {R : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ))} {c d : ℝ}
    (hmem : (![0], ![1]) ∈ R) : ¬ HasSingleJumpOn (lastEqFun ex52F 1) R c d :=
  not_hasSingleJumpOn_of_const_signY hmem fun z _ ↦ (ex52F_signY_const (![0], ![1]) z).2

/-- On any vertical interval `[c, d]` with `c < 1 < d` and any rectangle containing `(![0], ![1])`,
`lastEqFun ex52F 1` also fails the boundary-inclusive condition `HasOrientedUniqueRootOn`. -/
theorem ex52F_not_hasOrientedUniqueRootOn {R : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ))} {c d : ℝ}
    (hmem : (![0], ![1]) ∈ R) (hc : c < 1) (hd : 1 < d) :
    ¬ HasOrientedUniqueRootOn (lastEqFun ex52F 1) R c d := by
  refine not_hasOrientedUniqueRootOn_of_pos_off hmem ⟨hc, hd⟩ fun z _ hne ↦ ?_
  rw [lastEqFun_eval, ex52F_def]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, snocVec1_one]
  exact sq_pos_of_ne_zero (sub_ne_zero.mpr hne)

/-- Replacing `f₂` by `∂_z f₂` recovers `HasEliminationJumps` on `[-1, 1] × [-1, 2] × [-1, 2]`
with `φ = Equiv.refl (Fin 2)`. -/
theorem ex52FDeriv_hasEliminationJumps :
    ex52FDeriv (![0], ![1, 1]) = 0 ∧
      HasEliminationJumps ex52FDeriv (Equiv.refl (Fin 2)) ![-1] ![1] ![-1, -1] ![2, 2] := by
  refine ⟨by ext j; fin_cases j <;> simp [ex52FDeriv_def], ?_, ?_, trivial⟩
  · have hφ : (Equiv.refl (Fin 2)) (Fin.last 1) = 1 := rfl
    rw [hasSingleJumpOn_def, show lastCoord (![-1, -1] : Fin 2 → ℝ) = -1 from rfl,
      show lastCoord (![2, 2] : Fin 2 → ℝ) = 2 from rfl]
    refine ⟨by norm_num, fun p _ ↦ ⟨1, ⟨by norm_num, by norm_num⟩, 1,
      (isOrientedCrossAt_def _ _ _ _ _ _).mpr ⟨Or.inl rfl, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩⟩⟩
    · rw [lastEqFun_eval, hφ, ex52FDeriv_def]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, snocVec1_one]; linarith [ht.2]
    · rw [lastEqFun_eval, hφ, ex52FDeriv_def]; simp [snocVec1_one]
    · rw [lastEqFun_eval, hφ, ex52FDeriv_def]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, snocVec1_one]; linarith [ht.1]
  · have hrem : (removePerm (Equiv.refl (Fin 2))) (Fin.last 0) = 0 := Subsingleton.elim _ _
    have hsucc : ((Equiv.refl (Fin 2)) (Fin.last 1)).succAbove 0 = 0 := rfl
    rw [hasSingleJumpOn_def, show lastCoord (initVec (![-1, -1] : Fin 2 → ℝ)) = -1 from rfl,
      show lastCoord (initVec (![2, 2] : Fin 2 → ℝ)) = 2 from rfl]
    refine ⟨by norm_num, fun p _ ↦ ⟨1, ⟨by norm_num, by norm_num⟩, 1,
      (isOrientedCrossAt_def _ _ _ _ _ _).mpr ⟨Or.inl rfl, fun t ht ↦ ?_, ?_, fun t ht ↦ ?_⟩⟩⟩
    · rw [lastEqFun_eval, elimStepFun_apply, hrem, hsucc, ex52FDeriv_def]
      simp only [Matrix.cons_val_zero, snocVec1_zero, snocVec0_zero]; linarith [ht.2]
    · rw [lastEqFun_eval, elimStepFun_apply, hrem, hsucc, ex52FDeriv_def]
      simp [snocVec1_zero, snocVec0_zero]
    · rw [lastEqFun_eval, elimStepFun_apply, hrem, hsucc, ex52FDeriv_def]
      simp only [Matrix.cons_val_zero, snocVec1_zero, snocVec0_zero]; linarith [ht.1]

/-- Both `ex52F` and `ex52FDeriv` have the exact same implicit solution `y = ![1, 1]`. -/
theorem ex52F_zero_iff_ex52FDeriv_zero (x : Fin 1 → ℝ) (y : Fin 2 → ℝ) :
    (ex52F (x, y) = 0 ↔ ex52FDeriv (x, y) = 0) ∧
      (ex52FDeriv (x, y) = 0 ↔ y = ![1, 1]) := by
  have h1 : ex52F (x, y) = 0 ↔ y = ![1, 1] :=
    ⟨fun h ↦ by
      have h0 : y 0 - 1 = 0 := congrFun h 0
      have h1 : (y 1 - 1) ^ 2 = 0 := congrFun h 1
      ext j; fin_cases j <;> simp [sub_eq_zero.mp h0, sub_eq_zero.mp (sq_eq_zero_iff.mp h1)],
     by rintro rfl; ext j; fin_cases j <;> simp [ex52F_def]⟩
  have h2 : ex52FDeriv (x, y) = 0 ↔ y = ![1, 1] :=
    ⟨fun h ↦ by
      have h0 : y 0 - 1 = 0 := congrFun h 0
      have h1 : 2 * (y 1 - 1) = 0 := congrFun h 1
      ext j; fin_cases j <;> simp [show y 0 = 1 by linarith, show y 1 = 1 by linarith],
     by rintro rfl; ext j; fin_cases j <;> simp [ex52FDeriv_def]⟩
  exact ⟨h1.trans h2.symm, h2⟩

end Example52

/-! ### Example 5.3: Nondegenerate Analytic System (`\label{nondege}`) -/

section Example53

/-- Example 5.3 system `f₁(x, y, z) = x + y^2 + z^3 - 6`, `f₂(x, y, z) = x^3 y - z - 1`. -/
def ex53F (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
  ![p.1 0 + (p.2 0) ^ 2 + (p.2 1) ^ 3 - 6, (p.1 0) ^ 3 * p.2 0 - p.2 1 - 1]

theorem ex53F_def (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    ex53F p = ![p.1 0 + (p.2 0) ^ 2 + (p.2 1) ^ 3 - 6, (p.1 0) ^ 3 * p.2 0 - p.2 1 - 1] :=
  rfl

/-- Base-point verification for Example 5.3: `ex53F (![1], ![2, 1]) = 0`, `ex53F` is real-analytic
at `(![1], ![2, 1])`, and `(jacobianY ex53F ![1] ![2, 1]).det = -7 ≠ 0`. -/
theorem ex53F_base_and_jacobian :
    ex53F (![1], ![2, 1]) = 0 ∧
      AnalyticAt ℝ ex53F (![1], ![2, 1]) ∧
      (jacobianY ex53F ![1] ![2, 1]).det = -7 := by
  have hzero : ex53F (![1], ![2, 1]) = 0 := by
    ext j; fin_cases j <;> simp [ex53F_def] <;> norm_num
  have han : AnalyticAt ℝ ex53F (![1], ![2, 1]) := by
    let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0
    let p2 (j : Fin 2) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j
    have hx : ContDiffAt ℝ ω (fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ p.1 0) (![1], ![2, 1]) :=
      p1.contDiff.contDiffAt.comp _ contDiffAt_fst
    have hy : ContDiffAt ℝ ω (fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ p.2 0) (![1], ![2, 1]) :=
      (p2 0).contDiff.contDiffAt.comp _ contDiffAt_snd
    have hz : ContDiffAt ℝ ω (fun p : (Fin 1 → ℝ) × (Fin 2 → ℝ) ↦ p.2 1) (![1], ![2, 1]) :=
      (p2 1).contDiff.contDiffAt.comp _ contDiffAt_snd
    exact (contDiffAt_pi.mpr fun j ↦ by
      fin_cases j
      · exact ((hx.add (hy.pow 2)).add (hz.pow 3)).sub contDiffAt_const
      · exact (((hx.pow 3).mul hy).sub hz).sub contDiffAt_const).analyticAt
  have h00 : jacobianY ex53F ![1] ![2, 1] 0 0 = 4 := by
    rw [jacobianY_apply, show (![2, 1] : Fin 2 → ℝ) 0 = 2 from rfl,
      show (fun t : ℝ ↦ ex53F (![1], Function.update ![2, 1] 0 t) 0) =
        fun t : ℝ ↦ 1 + t ^ 2 + 1 ^ 3 - 6 from funext fun t ↦ by simp [ex53F_def]]
    exact (show HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + t ^ 2 + 1 ^ 3 - 6) 4 2 by
      convert (((hasDerivAt_const (2 : ℝ) (1 : ℝ)).add (hasDerivAt_pow 2 (2 : ℝ))).add
        (hasDerivAt_const (2 : ℝ) ((1 : ℝ) ^ 3))).sub_const 6 using 1; norm_num).deriv
  have h01 : jacobianY ex53F ![1] ![2, 1] 0 1 = 3 := by
    rw [jacobianY_apply, show (![2, 1] : Fin 2 → ℝ) 1 = 1 from rfl,
      show (fun t : ℝ ↦ ex53F (![1], Function.update ![2, 1] 1 t) 0) =
        fun t : ℝ ↦ 1 + 2 ^ 2 + t ^ 3 - 6 from funext fun t ↦ by simp [ex53F_def]]
    exact (show HasDerivAt (fun t : ℝ ↦ (1 : ℝ) + 2 ^ 2 + t ^ 3 - 6) 3 1 by
      convert ((hasDerivAt_const (1 : ℝ) ((1 : ℝ) + 2 ^ 2)).add
        (hasDerivAt_pow 3 (1 : ℝ))).sub_const 6 using 1; norm_num).deriv
  have h10 : jacobianY ex53F ![1] ![2, 1] 1 0 = 1 := by
    rw [jacobianY_apply, show (![2, 1] : Fin 2 → ℝ) 0 = 2 from rfl,
      show (fun t : ℝ ↦ ex53F (![1], Function.update ![2, 1] 0 t) 1) =
        fun t : ℝ ↦ t - 2 from funext fun t ↦ by simp [ex53F_def]; ring]
    exact ((hasDerivAt_id' (2 : ℝ)).sub_const 2).deriv
  have h11 : jacobianY ex53F ![1] ![2, 1] 1 1 = -1 := by
    rw [jacobianY_apply, show (![2, 1] : Fin 2 → ℝ) 1 = 1 from rfl,
      show (fun t : ℝ ↦ ex53F (![1], Function.update ![2, 1] 1 t) 1) =
        fun t : ℝ ↦ 1 - t from funext fun t ↦ by simp [ex53F_def]; ring]
    exact (show HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1) 1 by
      convert (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id' (1 : ℝ)) using 1
      norm_num).deriv
  exact ⟨hzero, han, by rw [Matrix.det_fin_two, h00, h01, h10, h11]; norm_num⟩

/-- Concrete non-vacuity witness for Corollary 5.2.1 (`corollary_ift2assumption3`) applied to
Example 5.3 at `(![1], ![2, 1])`. -/
theorem ex53F_corollary_ift2assumption3 :
    AnalyticSystemSolution ex53F ![1] ![2, 1] (fun _ g p ↦ AnalyticAt ℝ g p)
      (fun s x ↦ AnalyticAt ℝ s x) :=
  corollary_ift2assumption3 ex53F_base_and_jacobian.2.1 ex53F_base_and_jacobian.1
    (by rw [ex53F_base_and_jacobian.2.2]; norm_num)

/-- Lower corner `(1/2, 3/2)` of the `(x, y)`-rectangle in Example 5.3. -/
noncomputable def ex53Xi : Fin 2 → ℝ := ![1 / 2, 3 / 2]
/-- Upper corner `(3/2, 5/2)` of the `(x, y)`-rectangle in Example 5.3. -/
noncomputable def ex53Eta : Fin 2 → ℝ := ![3 / 2, 5 / 2]
/-- Expansion center `(1, 2)` of Example 5.3. -/
noncomputable def ex53Center : Fin 2 → ℝ := ![1, 2]
/-- Grid partition sizes `(4, 4)` used in Example 5.3 for `h₂(x, y) = x^3 y - 1`. -/
def ex53N : Fin 2 → ℕ := ![4, 4]

/-- Exact `4 × 4` shifted Taylor coefficient matrix of `h₂(x, y) = x^3 y - 1` around `(1, 2)`
(lines 1788–1791 of `Implicit_function_theorem2022-v12_final.tex`):
`[[1, 1, 0, 0], [6, 3, 0, 0], [6, 3, 0, 0], [2, 1, 0, 0]]`. -/
noncomputable def ex53H2Coeff (α : ∀ k : Fin 2, Fin (ex53N k)) : ℝ :=
  match (α 0).1, (α 1).1 with
  | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => 6 | 1, 1 => 3
  | 2, 0 => 6 | 2, 1 => 3 | 3, 0 => 2 | 3, 1 => 1 | _, _ => 0

private theorem ex53H2_mem_Ioo {x y : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) (3 / 2))
    (hy : y ∈ Icc (3 / 2 : ℝ) (5 / 2)) : x ^ 3 * y - 1 ∈ Ioo (-2 : ℝ) 8 := by
  have hx3_pos : 0 < x ^ 3 := by positivity [show (0 : ℝ) < x by linarith [hx.1]]
  have hx3_le : x ^ 3 ≤ 27 / 8 := by nlinarith [hx.1, hx.2, sq_nonneg x]
  exact ⟨by nlinarith [hy.1], by nlinarith [hy.1, hy.2]⟩

/-- On `[1/2, 3/2] × [3/2, 5/2] × [-2, 8]`, `lastEqFun ex53F 1` (`f₂`) satisfies `HasSingleJumpOn`
with orientation `n_z(f₂) = -1` and unique root `h₂(x, y) = x^3 y - 1 ∈ (-2, 8)`. -/
theorem ex53F2_hasSingleJumpOn :
    HasSingleJumpOn (lastEqFun ex53F 1)
      (boxRect (![1 / 2] : Fin 1 → ℝ) ![3 / 2] ×ˢ boxRect (![3 / 2] : Fin 1 → ℝ) ![5 / 2]) (-2) 8 ∧
    pointwiseJumpSign (lastEqFun ex53F 1) (-2) 8 (![1 / 2], ![3 / 2]) = -1 := by
  have hcross : ∀ p ∈ boxRect (![1 / 2] : Fin 1 → ℝ) ![3 / 2] ×ˢ
      boxRect (![3 / 2] : Fin 1 → ℝ) ![5 / 2],
      (p.1 0) ^ 3 * p.2 0 - 1 ∈ Ioo (-2 : ℝ) 8 ∧
      IsOrientedCrossAt (lastEqFun ex53F 1) (-2) 8 p (-1) ((p.1 0) ^ 3 * p.2 0 - 1) := by
    intro p hp
    have hx := (mem_boxRect.mp hp.1) 0; have hy := (mem_boxRect.mp hp.2) 0
    simp only [Matrix.cons_val_zero] at hx hy
    refine ⟨ex53H2_mem_Ioo hx hy, (isOrientedCrossAt_def _ _ _ _ _ _).mpr
      ⟨Or.inr rfl, fun z hz ↦ ?_, ?_, fun z hz ↦ ?_⟩⟩
    · rw [lastEqFun_eval, ex53F_def]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, snocVec1_zero, snocVec1_one]
      linarith [hz.2]
    · rw [lastEqFun_eval, ex53F_def]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, snocVec1_zero, snocVec1_one]; ring
    · rw [lastEqFun_eval, ex53F_def]
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, snocVec1_zero, snocVec1_one]
      linarith [hz.1]
  have hcorner : ((![1 / 2] : Fin 1 → ℝ), (![3 / 2] : Fin 1 → ℝ)) ∈
      boxRect (![1 / 2] : Fin 1 → ℝ) ![3 / 2] ×ˢ boxRect (![3 / 2] : Fin 1 → ℝ) ![5 / 2] :=
    ⟨left_mem_boxRect fun k ↦ by fin_cases k; norm_num,
     left_mem_boxRect fun k ↦ by fin_cases k; norm_num⟩
  exact ⟨⟨by norm_num, fun p hp ↦ ⟨_, (hcross p hp).1, -1, (hcross p hp).2⟩⟩,
    pointwiseJumpSign_eq_of_isOrientedCrossAt (by norm_num)
      (Ioo_subset_Icc_self (hcross _ hcorner).1) (hcross _ hcorner).2⟩

private noncomputable def realCubeRoot (a : ℝ) : ℝ :=
  if 0 ≤ a then a ^ ((1 : ℝ) / 3) else -((-a) ^ ((1 : ℝ) / 3))

private theorem realCubeRoot_cube (a : ℝ) : (realCubeRoot a) ^ 3 = a := by
  unfold realCubeRoot
  split_ifs with ha
  · rw [← Real.rpow_natCast (a ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul ha]; norm_num
  · have hpow : ((-a) ^ ((1 : ℝ) / 3)) ^ 3 = -a := by
      rw [← Real.rpow_natCast ((-a) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul (by linarith)]; norm_num
    linarith [show (-((-a) ^ ((1 : ℝ) / 3))) ^ 3 = -(((-a) ^ ((1 : ℝ) / 3)) ^ 3) by ring]

private theorem cube_strictMono {a b : ℝ} (h : a < b) : a ^ 3 < b ^ 3 := by
  have hdiff : b ^ 3 - a ^ 3 = (b - a) * ((b + a / 2) ^ 2 + 3 / 4 * a ^ 2) := by ring
  have hquad : 0 < (b + a / 2) ^ 2 + 3 / 4 * a ^ 2 := by
    by_cases ha : a = 0
    · subst ha; positivity
    · nlinarith [sq_pos_of_ne_zero ha, sq_nonneg (b + a / 2)]
  nlinarith

/-- On `[1/2, 3/2] × [3/2, 5/2] × [-2, 8]`, `lastEqFun ex53F 0` (`f₁`) also satisfies
`HasSingleJumpOn` with orientation `n_z(f₁) = 1` and unique root `(6 - x - y^2)^(1/3) ∈ (-2, 8)`. -/
theorem ex53F1_hasSingleJumpOn :
    HasSingleJumpOn (lastEqFun ex53F 0)
      (boxRect (![1 / 2] : Fin 1 → ℝ) ![3 / 2] ×ˢ boxRect (![3 / 2] : Fin 1 → ℝ) ![5 / 2]) (-2) 8 ∧
    pointwiseJumpSign (lastEqFun ex53F 0) (-2) 8 (![1 / 2], ![3 / 2]) = 1 := by
  have hcross : ∀ p ∈ boxRect (![1 / 2] : Fin 1 → ℝ) ![3 / 2] ×ˢ
      boxRect (![3 / 2] : Fin 1 → ℝ) ![5 / 2],
      realCubeRoot (6 - p.1 0 - (p.2 0) ^ 2) ∈ Ioo (-2 : ℝ) 8 ∧
      IsOrientedCrossAt (lastEqFun ex53F 0) (-2) 8 p 1
        (realCubeRoot (6 - p.1 0 - (p.2 0) ^ 2)) := by
    intro p hp
    have hx := (mem_boxRect.mp hp.1) 0; have hy := (mem_boxRect.mp hp.2) 0
    simp only [Matrix.cons_val_zero] at hx hy
    set c := 6 - p.1 0 - (p.2 0) ^ 2; set r := realCubeRoot c
    have hr3 : r ^ 3 = c := realCubeRoot_cube c
    have hc_gt : (-2 : ℝ) ^ 3 < c := by nlinarith [hx.2, hy.1, hy.2]
    have hc_lt : c < (8 : ℝ) ^ 3 := by nlinarith [hx.1, hy.1, sq_nonneg (p.2 0)]
    have hr_gt : -2 < r := by_contra fun hle ↦ by
      rcases eq_or_lt_of_le (not_lt.mp hle) with heq | hlt
      · rw [heq] at hr3; linarith
      · exact not_lt_of_gt hc_gt (hr3 ▸ cube_strictMono hlt)
    have hr_lt : r < 8 := by_contra fun hge ↦ by
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
      · rw [← heq] at hr3; linarith
      · exact not_lt_of_gt hc_lt (hr3 ▸ cube_strictMono hgt)
    refine ⟨⟨hr_gt, hr_lt⟩, (isOrientedCrossAt_def _ _ _ _ _ _).mpr
      ⟨Or.inl rfl, fun z hz ↦ ?_, ?_, fun z hz ↦ ?_⟩⟩
    · rw [lastEqFun_eval, ex53F_def]
      simp only [Matrix.cons_val_zero, snocVec1_zero, snocVec1_one, one_mul]
      linarith [cube_strictMono hz.2]
    · rw [lastEqFun_eval, ex53F_def]
      simp only [Matrix.cons_val_zero, snocVec1_zero, snocVec1_one]; linarith
    · rw [lastEqFun_eval, ex53F_def]
      simp only [Matrix.cons_val_zero, snocVec1_zero, snocVec1_one, one_mul]
      linarith [cube_strictMono hz.1]
  have hcorner : ((![1 / 2] : Fin 1 → ℝ), (![3 / 2] : Fin 1 → ℝ)) ∈
      boxRect (![1 / 2] : Fin 1 → ℝ) ![3 / 2] ×ˢ boxRect (![3 / 2] : Fin 1 → ℝ) ![5 / 2] :=
    ⟨left_mem_boxRect fun k ↦ by fin_cases k; norm_num,
     left_mem_boxRect fun k ↦ by fin_cases k; norm_num⟩
  exact ⟨⟨by norm_num, fun p hp ↦ ⟨_, (hcross p hp).1, 1, (hcross p hp).2⟩⟩,
    pointwiseJumpSign_eq_of_isOrientedCrossAt (by norm_num)
      (Ioo_subset_Icc_self (hcross _ hcorner).1) (hcross _ hcorner).2⟩

private noncomputable def ex53H2Poly : MvPolynomial (Fin 2) ℝ :=
  (MvPolynomial.X 0) ^ 3 * MvPolynomial.X 1 - MvPolynomial.C 1

private theorem degreeOf_ex53H2Poly_lt (k : Fin 2) : ex53H2Poly.degreeOf k < ex53N k := by
  classical
  have hX0 := MvPolynomial.degreeOf_X (R := ℝ) k 0
  have hX1 := MvPolynomial.degreeOf_X (R := ℝ) k 1
  have hle : ex53H2Poly.degreeOf k ≤ 3 := by
    rw [ex53H2Poly]
    refine (MvPolynomial.degreeOf_sub_le k _ _).trans
      (max_le ?_ (by rw [MvPolynomial.degreeOf_C]; omega))
    have h := (MvPolynomial.degreeOf_mul_le k _ _).trans
      (add_le_add ((MvPolynomial.degreeOf_pow_le k _ 3).trans
        (Nat.mul_le_mul_left 3 hX0.le)) hX1.le)
    fin_cases k <;> simp at h ⊢ <;> omega
  have hN4 : ex53N k = 4 := by fin_cases k <;> rfl
  omega

private theorem evalGridPoly_ex53H2Coeff (q : Fin 2 → ℝ) :
    evalGridPoly ex53N ex53H2Coeff ex53Center q = (q 0) ^ 3 * q 1 - 1 := by
  let e : (∀ k : Fin 2, Fin (ex53N k)) ≃ Fin 4 × Fin 4 :=
    { toFun := fun α ↦ (⟨(α 0).1, (α 0).isLt⟩, ⟨(α 1).1, (α 1).isLt⟩)
      invFun := fun p k ↦ match k with
        | 0 => ⟨p.1.1, p.1.isLt⟩ | 1 => ⟨p.2.1, p.2.isLt⟩
      left_inv := fun α ↦ by ext k; fin_cases k <;> rfl
      right_inv := fun _ ↦ Prod.ext (Fin.ext rfl) (Fin.ext rfl) }
  rw [evalGridPoly_def, ← Fintype.sum_equiv e.symm
    (fun p : Fin 4 × Fin 4 ↦
      ex53H2Coeff (e.symm p) * ∏ k : Fin 2, (q k - ex53Center k) ^ ((e.symm p k : ℕ)))
    (fun α : (∀ k : Fin 2, Fin (ex53N k)) ↦
      ex53H2Coeff α * ∏ k : Fin 2, (q k - ex53Center k) ^ (α k : ℕ)) (fun _ ↦ rfl),
    Fintype.sum_prod_type]
  simp only [Fin.sum_univ_four, Fin.prod_univ_two]; simp [e, ex53H2Coeff, ex53Center]; ring

/-- Applying `theorem_polynomial_solution_of_hasSingleJumpOn` to `f₂(x, y, z) = x^3 y - z - 1`
on `[1/2, 3/2] × [3/2, 5/2] × [-2, 8]` centered at `(1, 2)` with `N = ![4, 4]` recovers the exact
`4 × 4` coefficient matrix `ex53H2Coeff` from lines 1788–1791 of the paper. -/
theorem ex53H2_polyCoeffTensor :
    polyCoeffTensor (fun p : (Fin 2 → ℝ) × ℝ ↦ ex53F (![p.1 0], ![p.1 1, p.2]) 1)
      ex53Xi ex53Eta ex53Center (-2) 8 ex53N = ex53H2Coeff := by
  let f2 : (Fin 2 → ℝ) × ℝ → ℝ := fun p ↦ ex53F (![p.1 0], ![p.1 1, p.2]) 1
  let g2 : (Fin 2 → ℝ) → ℝ := fun q ↦ (q 0) ^ 3 * q 1 - 1
  have hξη : ∀ k, ex53Xi k < ex53Eta k := fun k ↦ by
    fin_cases k <;> simp [ex53Xi, ex53Eta] <;> norm_num
  have hN : ∀ k, 0 < ex53N k := fun k ↦ by fin_cases k <;> simp [ex53N]
  have hcont : ContinuousOn f2 (boxRect ex53Xi ex53Eta ×ˢ Icc (-2) 8) :=
    Continuous.continuousOn <| by
      rw [show f2 = fun p : (Fin 2 → ℝ) × ℝ ↦ (p.1 0) ^ 3 * p.1 1 - p.2 - 1 from
        funext fun ⟨q, z⟩ ↦ by simp [f2, ex53F_def]]; fun_prop
  have hjump : HasSingleJumpOn f2 (boxRect ex53Xi ex53Eta) (-2) 8 := by
    refine (hasSingleJumpOn_def _ _ _ _).mpr ⟨by norm_num, fun q hq ↦ ?_⟩
    have hx := (mem_boxRect.mp hq) 0; have hy := (mem_boxRect.mp hq) 1
    simp only [ex53Xi, ex53Eta, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      at hx hy
    refine ⟨g2 q, ex53H2_mem_Ioo hx hy, -1, (isOrientedCrossAt_def _ _ _ _ _ _).mpr
      ⟨Or.inr rfl, fun z hz ↦ ?_, ?_, fun z hz ↦ ?_⟩⟩
    · simp only [f2, g2, ex53F_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hz ⊢; linarith [hz.2]
    · simp only [f2, g2, ex53F_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring
    · simp only [f2, g2, ex53F_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hz ⊢; linarith [hz.1]
  have hsol := theorem_polynomial_solution_of_hasSingleJumpOn (a := ex53Center) (g := g2)
    (p := ex53H2Poly) hξη degreeOf_ex53H2Poly_lt hcont hjump fun r hr ↦ by
      have hrx := (mem_boxRect.mp hr) 0; have hry := (mem_boxRect.mp hr) 1
      simp only [ex53Xi, ex53Eta, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one] at hrx hry
      refine ⟨by simp [ex53H2Poly, g2], Ioo_subset_Icc_self (ex53H2_mem_Ioo hrx hry), ?_⟩
      simp only [f2, g2, ex53F_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]; ring
  exact eq_of_eqOn_boxRect_evalGridPoly hξη hN fun q hq ↦ by
    rw [evalGridPoly_ex53H2Coeff]; exact (hsol q hq).symm

/-- Reduced equation `f₁^{[1]}(x, y) = f₁(x, y, x^3 y - 1) = x + y^2 + (x^3 y - 1)^3 - 6` in
Example 5.3. -/
def ex53F1Reduced (p : (Fin 1 → ℝ) × ℝ) : ℝ :=
  p.1 0 + p.2 ^ 2 + ((p.1 0) ^ 3 * p.2 - 1) ^ 3 - 6

theorem ex53F1Reduced_def (p : (Fin 1 → ℝ) × ℝ) :
    ex53F1Reduced p = p.1 0 + p.2 ^ 2 + ((p.1 0) ^ 3 * p.2 - 1) ^ 3 - 6 := rfl

/-- On `[1/2, 3/2] × [0, 5]`, the reduced equation `ex53F1Reduced` satisfies `HasSingleJumpOn`
with orientation `n_y(f₁^{[1]}) = 1`; moreover `f₁^{[1]}(3/2, 3/2) > 0`, explaining why the
vertical interval must widen below `3/2` (such as `[0, 5]` on line 1809 of the paper). -/
theorem ex53F1Reduced_hasSingleJumpOn :
    HasSingleJumpOn ex53F1Reduced (boxRect (![1 / 2] : Fin 1 → ℝ) ![3 / 2]) 0 5 ∧
      jumpOrientation ex53F1Reduced ![1 / 2] ![3 / 2] 0 5 = 1 ∧
      0 < ex53F1Reduced (![3 / 2], 3 / 2) := by
  have hstrict : ∀ x ∈ boxRect (![1 / 2] : Fin 1 → ℝ) ![3 / 2],
      StrictMonoOn (fun y : ℝ ↦ ex53F1Reduced (x, y)) (Icc 0 5) := by
    intro x hx y₁ hy₁ y₂ hy₂ hlt
    have hx0 := (mem_boxRect.mp hx) 0; simp only [Matrix.cons_val_zero] at hx0
    have hx3_pos : 0 < (x 0) ^ 3 := by positivity [show (0 : ℝ) < x 0 by linarith [hx0.1]]
    have hcu := cube_strictMono (show (x 0) ^ 3 * y₁ - 1 < (x 0) ^ 3 * y₂ - 1 by nlinarith)
    simp only [ex53F1Reduced_def]; nlinarith [hy₁.1]
  have hcross : ∀ x ∈ boxRect (![1 / 2] : Fin 1 → ℝ) ![3 / 2],
      ∃ y₀ ∈ Ioo (0 : ℝ) 5, IsOrientedCrossAt ex53F1Reduced 0 5 x 1 y₀ := by
    intro x hx
    have hx0 := (mem_boxRect.mp hx) 0; simp only [Matrix.cons_val_zero] at hx0
    have hneg0 : ex53F1Reduced (x, 0) < 0 := by simp only [ex53F1Reduced_def]; linarith [hx0.2]
    have hpos5 : 0 < ex53F1Reduced (x, 5) := by
      simp only [ex53F1Reduced_def]
      have hx3_ge : (1 / 8 : ℝ) ≤ (x 0) ^ 3 := by nlinarith [hx0.1, sq_nonneg (x 0)]
      have hcube : (-1 : ℝ) ^ 3 < ((x 0) ^ 3 * 5 - 1) ^ 3 := cube_strictMono (by linarith)
      linarith [hx0.1]
    have hcont : ContinuousOn (fun y : ℝ ↦ ex53F1Reduced (x, y)) (Icc 0 5) :=
      Continuous.continuousOn <| by simp only [ex53F1Reduced_def]; fun_prop
    obtain ⟨y₀, hy₀, hy₀z⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 5) hcont
      ⟨hneg0.le, hpos5.le⟩
    refine ⟨y₀, ⟨lt_of_le_of_ne hy₀.1 fun h ↦ hneg0.ne (h ▸ hy₀z),
      lt_of_le_of_ne hy₀.2 fun h ↦ hpos5.ne' (h ▸ hy₀z)⟩,
      (isOrientedCrossAt_def _ _ _ _ _ _).mpr ⟨Or.inl rfl, fun y hy ↦ ?_, hy₀z, fun y hy ↦ ?_⟩⟩
    · rw [one_mul, ← hy₀z]; exact hstrict x hx ⟨hy.1, le_trans hy.2.le hy₀.2⟩ hy₀ hy.2
    · rw [one_mul, ← hy₀z]; exact hstrict x hx hy₀ ⟨le_trans hy₀.1 hy.1.le, hy.2⟩ hy.1
  have hξ : (![1 / 2] : Fin 1 → ℝ) ∈ boxRect ![1 / 2] ![3 / 2] :=
    left_mem_boxRect fun k ↦ by fin_cases k; norm_num
  obtain ⟨yξ, hyξ, hcξ⟩ := hcross ![1 / 2] hξ
  exact ⟨⟨by norm_num, fun x hx ↦ let ⟨y₀, hy₀, hc⟩ := hcross x hx; ⟨y₀, hy₀, 1, hc⟩⟩,
    pointwiseJumpSign_eq_of_isOrientedCrossAt (by norm_num) (Ioo_subset_Icc_self hyξ) hcξ,
    by simp only [ex53F1Reduced_def, Matrix.cons_val_zero]; norm_num⟩

end Example53

/-! ### Example 5.4: Degenerate System at the Origin (`\label{dege}`) -/

section Example54

/-- First equation of Example 5.4: `f₁(x, y, z) = x^2 + y^2 + (x - 1) z^2`. -/
def ex54F1 (p : (Fin 2 → ℝ) × ℝ) : ℝ := (p.1 0) ^ 2 + (p.1 1) ^ 2 + (p.1 0 - 1) * p.2 ^ 2

theorem ex54F1_def (p : (Fin 2 → ℝ) × ℝ) :
    ex54F1 p = (p.1 0) ^ 2 + (p.1 1) ^ 2 + (p.1 0 - 1) * p.2 ^ 2 := rfl

/-- Second equation of Example 5.4: `f₂(x, y, z) = x^2 + 2 y^2 + (y - 1) z^2`. -/
def ex54F2 (p : (Fin 2 → ℝ) × ℝ) : ℝ := (p.1 0) ^ 2 + 2 * (p.1 1) ^ 2 + (p.1 1 - 1) * p.2 ^ 2

theorem ex54F2_def (p : (Fin 2 → ℝ) × ℝ) :
    ex54F2 p = (p.1 0) ^ 2 + 2 * (p.1 1) ^ 2 + (p.1 1 - 1) * p.2 ^ 2 := rfl

/-- Combined Example 5.4 system `f(x, y, z) = (f₁(x, y, z), f₂(x, y, z))`. -/
def ex54F (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) : Fin 2 → ℝ :=
  ![ex54F1 (![p.1 0, p.2 0], p.2 1), ex54F2 (![p.1 0, p.2 0], p.2 1)]

theorem ex54F_def (p : (Fin 1 → ℝ) × (Fin 2 → ℝ)) :
    ex54F p = ![ex54F1 (![p.1 0, p.2 0], p.2 1), ex54F2 (![p.1 0, p.2 0], p.2 1)] := rfl

/-- Nonnegative `z`-branch of `f₁(x, y, z) = 0`: `z₁(x, y) = √((x^2 + y^2)/(1 - x))`. -/
noncomputable def ex54Z1 (x y : ℝ) : ℝ := Real.sqrt ((x ^ 2 + y ^ 2) / (1 - x))
/-- Nonnegative `z`-branch of `f₂(x, y, z) = 0`: `z₂(x, y) = √((x^2 + 2 y^2)/(1 - y))`. -/
noncomputable def ex54Z2 (x y : ℝ) : ℝ := Real.sqrt ((x ^ 2 + 2 * y ^ 2) / (1 - y))
theorem ex54Z1_def (x y : ℝ) : ex54Z1 x y = Real.sqrt ((x ^ 2 + y ^ 2) / (1 - x)) := rfl
theorem ex54Z2_def (x y : ℝ) : ex54Z2 x y = Real.sqrt ((x ^ 2 + 2 * y ^ 2) / (1 - y)) := rfl

/-- At `(0, 0, 0)`, `ex54F` vanishes and its vertical Jacobian matrix `jacobianY ex54F 0 0` is
identically zero (rank 0, determinant 0). -/
theorem ex54_degenerate_at_origin :
    ex54F (0, 0) = 0 ∧ jacobianY ex54F 0 0 = 0 ∧ (jacobianY ex54F 0 0).det = 0 := by
  have hzero : ex54F (0, 0) = 0 := by
    ext j; fin_cases j <;> simp [ex54F_def, ex54F1_def, ex54F2_def]
  have hJ : jacobianY ex54F 0 0 = 0 := by
    ext i j; rw [jacobianY_apply, Matrix.zero_apply]; fin_cases i <;> fin_cases j
    · change deriv (fun t : ℝ ↦ ex54F (0, Function.update 0 0 t) 0) 0 = 0
      rw [show (fun t : ℝ ↦ ex54F (0, Function.update 0 0 t) 0) = fun t : ℝ ↦ t ^ 2 from
        funext fun t ↦ by simp [ex54F_def, ex54F1_def], (hasDerivAt_pow 2 (0 : ℝ)).deriv]; norm_num
    · change deriv (fun t : ℝ ↦ ex54F (0, Function.update 0 1 t) 0) 0 = 0
      rw [show (fun t : ℝ ↦ ex54F (0, Function.update 0 1 t) 0) = -(fun t : ℝ ↦ t ^ 2) from
        funext fun t ↦ by simp [ex54F_def, ex54F1_def], (hasDerivAt_pow 2 (0 : ℝ)).neg.deriv]
      norm_num
    · change deriv (fun t : ℝ ↦ ex54F (0, Function.update 0 0 t) 1) 0 = 0
      rw [show (fun t : ℝ ↦ ex54F (0, Function.update 0 0 t) 1) = fun t : ℝ ↦ 2 * t ^ 2 from
        funext fun t ↦ by simp [ex54F_def, ex54F2_def],
        ((hasDerivAt_pow 2 (0 : ℝ)).const_mul 2).deriv]; norm_num
    · change deriv (fun t : ℝ ↦ ex54F (0, Function.update 0 1 t) 1) 0 = 0
      rw [show (fun t : ℝ ↦ ex54F (0, Function.update 0 1 t) 1) = -(fun t : ℝ ↦ t ^ 2) from
        funext fun t ↦ by simp [ex54F_def, ex54F2_def], (hasDerivAt_pow 2 (0 : ℝ)).neg.deriv]
      norm_num
  exact ⟨hzero, hJ, by rw [hJ]; exact Matrix.det_zero⟩

private theorem ex54_quad_cross {f : (Fin 2 → ℝ) × ℝ → ℝ} {q : Fin 2 → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 < B) (hAB : A < 9 * B) (hf : ∀ z : ℝ, f (q, z) = A - B * z ^ 2) :
    Real.sqrt (A / B) ∈ Ico (0 : ℝ) 3 ∧ IsOrientedCrossAt f 0 3 q (-1) (Real.sqrt (A / B)) := by
  set r := Real.sqrt (A / B); have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = A / B := Real.sq_sqrt (div_nonneg hA hB.le)
  refine ⟨⟨hr_nn, by nlinarith [(div_lt_iff₀ hB).mpr hAB]⟩,
    (isOrientedCrossAt_def _ _ _ _ _ _).mpr ⟨Or.inr rfl, fun z hz ↦ ?_, ?_, fun z hz ↦ ?_⟩⟩
  · have h1 := mul_lt_mul_of_pos_left (show z ^ 2 < r ^ 2 from
      sq_lt_sq.mpr (by rw [abs_of_nonneg hz.1, abs_of_nonneg hr_nn]; exact hz.2)) hB
    rw [hr_sq, mul_div_cancel₀ _ hB.ne'] at h1; rw [hf z]; linarith
  · rw [hf r, hr_sq, mul_div_cancel₀ _ hB.ne']; ring
  · have h1 := mul_lt_mul_of_pos_left (show r ^ 2 < z ^ 2 from sq_lt_sq.mpr
      (by rw [abs_of_nonneg hr_nn, abs_of_nonneg (le_trans hr_nn hz.1.le)]; exact hz.1)) hB
    rw [hr_sq, mul_div_cancel₀ _ hB.ne'] at h1; rw [hf z]; linarith

private theorem ex54F1_cross_on {q : Fin 2 → ℝ}
    (hq : q ∈ boxRect (![0, 0] : Fin 2 → ℝ) ![1 / 2, 1 / 2]) :
    ex54Z1 (q 0) (q 1) ∈ Ico (0 : ℝ) 3 ∧
      IsOrientedCrossAt ex54F1 0 3 q (-1) (ex54Z1 (q 0) (q 1)) := by
  have hx := (mem_boxRect.mp hq) 0; have hy := (mem_boxRect.mp hq) 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx hy
  exact ex54_quad_cross (by positivity) (by linarith [hx.2])
    (by nlinarith [hx.1, hx.2, hy.1, hy.2]) fun z ↦ by rw [ex54F1_def]; ring

private theorem ex54F2_cross_on {q : Fin 2 → ℝ}
    (hq : q ∈ boxRect (![0, 0] : Fin 2 → ℝ) ![1 / 2, 1 / 2]) :
    ex54Z2 (q 0) (q 1) ∈ Ico (0 : ℝ) 3 ∧
      IsOrientedCrossAt ex54F2 0 3 q (-1) (ex54Z2 (q 0) (q 1)) := by
  have hx := (mem_boxRect.mp hq) 0; have hy := (mem_boxRect.mp hq) 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx hy
  exact ex54_quad_cross (by positivity) (by linarith [hy.2])
    (by nlinarith [hx.1, hx.2, hy.1, hy.2]) fun z ↦ by rw [ex54F2_def]; ring

/-- On `[0, 1/2]^2 × [0, 3]`, both `ex54F1` and `ex54F2` satisfy the boundary-inclusive condition
`HasOrientedUniqueRootOn` with `jumpOrientation = -1` and unique roots `ex54Z1`, `ex54Z2 ∈ [0, 3)`.
-/
theorem ex54_hasOrientedUniqueRootOn :
    HasOrientedUniqueRootOn ex54F1 (boxRect (![0, 0] : Fin 2 → ℝ) ![1 / 2, 1 / 2]) 0 3 ∧
    jumpOrientation ex54F1 ![0, 0] ![1 / 2, 1 / 2] 0 3 = -1 ∧
    HasOrientedUniqueRootOn ex54F2 (boxRect (![0, 0] : Fin 2 → ℝ) ![1 / 2, 1 / 2]) 0 3 ∧
    jumpOrientation ex54F2 ![0, 0] ![1 / 2, 1 / 2] 0 3 = -1 ∧
    ∀ q ∈ boxRect (![0, 0] : Fin 2 → ℝ) ![1 / 2, 1 / 2],
      (ex54Z1 (q 0) (q 1) ∈ Ico 0 3 ∧ ex54F1 (q, ex54Z1 (q 0) (q 1)) = 0) ∧
      (ex54Z2 (q 0) (q 1) ∈ Ico 0 3 ∧ ex54F2 (q, ex54Z2 (q 0) (q 1)) = 0) := by
  have h0 : (![0, 0] : Fin 2 → ℝ) ∈ boxRect ![0, 0] ![1 / 2, 1 / 2] :=
    left_mem_boxRect fun k ↦ by fin_cases k <;> norm_num
  refine ⟨⟨by norm_num, fun q hq ↦ ⟨_, Ico_subset_Icc_self (ex54F1_cross_on hq).1, -1,
      (ex54F1_cross_on hq).2⟩⟩,
    pointwiseJumpSign_eq_of_isOrientedCrossAt (by norm_num)
      (Ico_subset_Icc_self (ex54F1_cross_on h0).1) (ex54F1_cross_on h0).2,
    ⟨by norm_num, fun q hq ↦ ⟨_, Ico_subset_Icc_self (ex54F2_cross_on hq).1, -1,
      (ex54F2_cross_on hq).2⟩⟩,
    pointwiseJumpSign_eq_of_isOrientedCrossAt (by norm_num)
      (Ico_subset_Icc_self (ex54F2_cross_on h0).1) (ex54F2_cross_on h0).2,
    fun q hq ↦ ⟨⟨(ex54F1_cross_on hq).1, ((isOrientedCrossAt_def _ _ _ _ _ _).mp
        (ex54F1_cross_on hq).2).2.2.1⟩,
      ⟨(ex54F2_cross_on hq).1, ((isOrientedCrossAt_def _ _ _ _ _ _).mp
        (ex54F2_cross_on hq).2).2.2.1⟩⟩⟩

/-- At the origin corner `(0, 0) ∈ [0, 1/2]^2`, `ex54F1 (![0, 0], z) = ex54F2 (![0, 0], z) = -z^2`,
whose unique root `z = 0` lies on the boundary of `[0, 3]`, so interior `HasSingleJumpOn` fails on
`[0, 1/2]^2 × [0, 3]` for both equations. -/
theorem ex54_not_hasSingleJumpOn_origin :
    ¬ HasSingleJumpOn ex54F1 (boxRect (![0, 0] : Fin 2 → ℝ) ![1 / 2, 1 / 2]) 0 3 ∧
      ¬ HasSingleJumpOn ex54F2 (boxRect (![0, 0] : Fin 2 → ℝ) ![1 / 2, 1 / 2]) 0 3 := by
  have h0 : (![0, 0] : Fin 2 → ℝ) ∈ boxRect ![0, 0] ![1 / 2, 1 / 2] :=
    left_mem_boxRect fun k ↦ by fin_cases k <;> norm_num
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · obtain ⟨y₀, hy₀, _, hc⟩ := ((hasSingleJumpOn_def _ _ _ _).mp hj).2 ![0, 0] h0
    have hz := ((isOrientedCrossAt_def _ _ _ _ _ _).mp hc).2.2.1
    simp only [ex54F1_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hz
    nlinarith [hy₀.1]
  · obtain ⟨y₀, hy₀, _, hc⟩ := ((hasSingleJumpOn_def _ _ _ _).mp hj).2 ![0, 0] h0
    have hz := ((isOrientedCrossAt_def _ _ _ _ _ _).mp hc).2.2.1
    simp only [ex54F2_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hz
    nlinarith [hy₀.1]

/-- On every positive subrectangle `[a, 1/2]^2 × [0, 3]` (`0 < a ≤ 1/2`), both `ex54F1` and
`ex54F2` satisfy the interior single-jump condition `HasSingleJumpOn` with orientation `-1`. -/
theorem ex54_hasSingleJumpOn_pos {a : ℝ} (ha : 0 < a) (ha_le : a ≤ 1 / 2) :
    HasSingleJumpOn ex54F1 (boxRect (![a, a] : Fin 2 → ℝ) ![1 / 2, 1 / 2]) 0 3 ∧
    jumpOrientation ex54F1 ![a, a] ![1 / 2, 1 / 2] 0 3 = -1 ∧
    HasSingleJumpOn ex54F2 (boxRect (![a, a] : Fin 2 → ℝ) ![1 / 2, 1 / 2]) 0 3 ∧
    jumpOrientation ex54F2 ![a, a] ![1 / 2, 1 / 2] 0 3 = -1 := by
  have hsub : boxRect (![a, a] : Fin 2 → ℝ) ![1 / 2, 1 / 2] ⊆
      boxRect (![0, 0] : Fin 2 → ℝ) ![1 / 2, 1 / 2] := fun q hq ↦ mem_boxRect.mpr fun k ↦ by
    have hk := mem_boxRect.mp hq k; fin_cases k
    · change (0 : ℝ) ≤ q 0 ∧ q 0 ≤ 1 / 2; exact ⟨le_trans ha.le hk.1, hk.2⟩
    · change (0 : ℝ) ≤ q 1 ∧ q 1 ≤ 1 / 2; exact ⟨le_trans ha.le hk.1, hk.2⟩
  have hcorner : (![a, a] : Fin 2 → ℝ) ∈ boxRect ![a, a] ![1 / 2, 1 / 2] :=
    left_mem_boxRect fun k ↦ by fin_cases k <;> simpa using ha_le
  refine ⟨⟨by norm_num, fun q hq ↦ ?_⟩,
    pointwiseJumpSign_eq_of_isOrientedCrossAt (by norm_num)
      (Ico_subset_Icc_self (ex54F1_cross_on (hsub hcorner)).1) (ex54F1_cross_on (hsub hcorner)).2,
    ⟨by norm_num, fun q hq ↦ ?_⟩,
    pointwiseJumpSign_eq_of_isOrientedCrossAt (by norm_num)
      (Ico_subset_Icc_self (ex54F2_cross_on (hsub hcorner)).1) (ex54F2_cross_on (hsub hcorner)).2⟩
  · have hx := (mem_boxRect.mp hq) 0; simp only [Matrix.cons_val_zero] at hx
    exact ⟨ex54Z1 (q 0) (q 1), ⟨Real.sqrt_pos.mpr
      (div_pos (by nlinarith [hx.1, sq_nonneg (q 1)]) (by linarith [hx.2])),
      (ex54F1_cross_on (hsub hq)).1.2⟩, -1, (ex54F1_cross_on (hsub hq)).2⟩
  · have hx := (mem_boxRect.mp hq) 0; have hy := (mem_boxRect.mp hq) 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hx hy
    exact ⟨ex54Z2 (q 0) (q 1), ⟨Real.sqrt_pos.mpr
      (div_pos (by nlinarith [hx.1, sq_nonneg (q 1)]) (by linarith [hy.2])),
      (ex54F2_cross_on (hsub hq)).1.2⟩, -1, (ex54F2_cross_on (hsub hq)).2⟩

/-- For every `x ∈ (0, 1/2]`, the difference `h(x, y) := ex54Z1 x y - ex54Z2 x y` is strictly
decreasing in `y` on `[0, 1/2]`, satisfies `h(x, 0) > 0 > h(x, x)`, and has a unique root
`y ∈ (0, x)` yielding an exact positive solution `(y, z) = (y, ex54Z2 x y)` of
`ex54F (![x], ![y, z]) = 0`. -/
theorem ex54_difference_root {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    0 < ex54Z1 x 0 - ex54Z2 x 0 ∧
      ex54Z1 x x - ex54Z2 x x < 0 ∧
      ∃! y : ℝ, y ∈ Icc (0 : ℝ) (1 / 2) ∧ ex54Z1 x y - ex54Z2 x y = 0 ∧
        y ∈ Ioo 0 x ∧ ex54F (![x], ![y, ex54Z2 x y]) = 0 := by
  have hx_lt1 : 0 < 1 - x := by linarith
  have hsq_diff : ∀ y ∈ Icc (0 : ℝ) (1 / 2), (ex54Z1 x y) ^ 2 - (ex54Z2 x y) ^ 2 =
      (x ^ 2 * (x - y) - y ^ 2 * (1 - 2 * x + y)) / ((1 - x) * (1 - y)) := fun y hy ↦ by
    have hy_lt1 : 0 < 1 - y := by linarith [hy.2]
    rw [ex54Z1_def, ex54Z2_def, Real.sq_sqrt (div_nonneg (by positivity) hx_lt1.le),
      Real.sq_sqrt (div_nonneg (by positivity) hy_lt1.le)]
    field_simp [hx_lt1.ne', hy_lt1.ne']; ring
  have hpos0 : 0 < ex54Z1 x 0 - ex54Z2 x 0 := by
    have hdiff : 0 < (ex54Z1 x 0) ^ 2 - (ex54Z2 x 0) ^ 2 := by
      rw [hsq_diff 0 ⟨le_rfl, by norm_num⟩]
      exact div_pos (by nlinarith [sq_pos_of_pos hx0]) (by linarith)
    nlinarith [Real.sqrt_nonneg ((x ^ 2 + 0 ^ 2) / (1 - x)),
      Real.sqrt_nonneg ((x ^ 2 + 2 * 0 ^ 2) / (1 - 0)), ex54Z1_def x 0, ex54Z2_def x 0]
  have hnegx : ex54Z1 x x - ex54Z2 x x < 0 := by
    have hdiff : (ex54Z1 x x) ^ 2 - (ex54Z2 x x) ^ 2 < 0 := by
      rw [hsq_diff x ⟨hx0.le, hx1⟩]
      exact div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos hx0]) (mul_pos hx_lt1 hx_lt1)
    nlinarith [Real.sqrt_nonneg ((x ^ 2 + x ^ 2) / (1 - x)),
      Real.sqrt_nonneg ((x ^ 2 + 2 * x ^ 2) / (1 - x)), ex54Z1_def x x, ex54Z2_def x x]
  have hnum_anti : StrictAntiOn (fun y : ℝ ↦ x ^ 2 * (x - y) - y ^ 2 * (1 - 2 * x + y))
      (Icc 0 (1 / 2)) := fun y₁ hy₁ y₂ hy₂ hlt ↦ by
    have hfac : (x ^ 2 * (x - y₁) - y₁ ^ 2 * (1 - 2 * x + y₁)) -
        (x ^ 2 * (x - y₂) - y₂ ^ 2 * (1 - 2 * x + y₂)) =
        (y₂ - y₁) * (x ^ 2 + (1 - 2 * x) * (y₁ + y₂) + (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2)) := by ring
    have hpos : 0 < x ^ 2 + (1 - 2 * x) * (y₁ + y₂) + (y₁ ^ 2 + y₁ * y₂ + y₂ ^ 2) := by
      nlinarith [sq_pos_of_pos hx0, hy₁.1, hy₂.1, mul_nonneg hy₁.1 hy₂.1,
        sq_nonneg y₁, sq_nonneg y₂]
    linarith [mul_pos (sub_pos.mpr hlt) hpos]
  have hcont : ContinuousOn (fun y : ℝ ↦ ex54Z1 x y - ex54Z2 x y) (Icc 0 x) :=
    ContinuousOn.sub
      (show ContinuousOn (fun y : ℝ ↦ Real.sqrt ((x ^ 2 + y ^ 2) / (1 - x))) (Icc 0 x) from
        Real.continuous_sqrt.comp_continuousOn <|
          (continuousOn_const.add (continuousOn_id.pow 2)).div_const (1 - x))
      (show ContinuousOn (fun y : ℝ ↦ Real.sqrt ((x ^ 2 + 2 * y ^ 2) / (1 - y))) (Icc 0 x) from
        Real.continuous_sqrt.comp_continuousOn <|
          (continuousOn_const.add (continuousOn_const.mul (continuousOn_id.pow 2))).div
            (continuousOn_const.sub continuousOn_id) fun y hy ↦ by linarith [hy.2])
  obtain ⟨y₀, hy₀_Icc, hy₀_eq⟩ := intermediate_value_Icc' hx0.le hcont ⟨hnegx.le, hpos0.le⟩
  have hy₀_half : y₀ ∈ Icc (0 : ℝ) (1 / 2) := ⟨hy₀_Icc.1, le_trans hy₀_Icc.2 hx1⟩
  have hnum_zero : ∀ y ∈ Icc (0 : ℝ) (1 / 2),
      ex54Z1 x y - ex54Z2 x y = 0 ↔ x ^ 2 * (x - y) - y ^ 2 * (1 - 2 * x + y) = 0 := fun y hy ↦ by
    have hden_pos : 0 < (1 - x) * (1 - y) := mul_pos hx_lt1 (by linarith [hy.2])
    have hsq_eq : (ex54Z1 x y) ^ 2 - (ex54Z2 x y) ^ 2 = 0 ↔ ex54Z1 x y - ex54Z2 x y = 0 :=
      ⟨fun h ↦ by
        have hz1_pos : 0 < ex54Z1 x y := Real.sqrt_pos.mpr
          (div_pos (by nlinarith [sq_pos_of_pos hx0, sq_nonneg y]) hx_lt1)
        have hz2_nn : 0 ≤ ex54Z2 x y := Real.sqrt_nonneg _; nlinarith,
       fun h ↦ by rw [sub_eq_zero.mp h, sub_self]⟩
    rw [← hsq_eq, hsq_diff y hy, div_eq_zero_iff]
    exact ⟨fun h ↦ h.resolve_right hden_pos.ne', Or.inl⟩
  have hsol : ex54F (![x], ![y₀, ex54Z2 x y₀]) = 0 := by
    have hq_mem : (![x, y₀] : Fin 2 → ℝ) ∈ boxRect ![0, 0] ![1 / 2, 1 / 2] :=
      mem_boxRect.mpr fun k ↦ by
        fin_cases k
        · exact ⟨hx0.le, hx1⟩
        · exact hy₀_half
    have hz_eq : ex54Z2 x y₀ = ex54Z1 x y₀ := by linarith [hy₀_eq]
    ext j; fin_cases j
    · simp only [ex54F_def, Matrix.cons_val_zero, Pi.zero_apply, hz_eq]
      exact (ex54_hasOrientedUniqueRootOn.2.2.2.2 ![x, y₀] hq_mem).1.2
    · simp only [ex54F_def, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply]
      exact (ex54_hasOrientedUniqueRootOn.2.2.2.2 ![x, y₀] hq_mem).2.2
  refine ⟨hpos0, hnegx, y₀, ⟨hy₀_half, hy₀_eq,
    ⟨lt_of_le_of_ne hy₀_Icc.1 fun h ↦ hpos0.ne' (h ▸ hy₀_eq),
     lt_of_le_of_ne hy₀_Icc.2 fun h ↦ hnegx.ne (h ▸ hy₀_eq)⟩, hsol⟩, ?_⟩
  rintro y ⟨hy_half, hy_eq, -, -⟩
  exact hnum_anti.injOn hy_half hy₀_half <|
    ((hnum_zero y hy_half).mp hy_eq).trans ((hnum_zero y₀ hy₀_half).mp hy₀_eq).symm

end Example54

end Papers.arxiv_2207_04605
