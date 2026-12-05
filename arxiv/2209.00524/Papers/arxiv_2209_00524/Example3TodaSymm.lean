module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Louis Brady, Pavlos Xenitidis, "Systems of difference equations, symmetries and integrability
conditions", arXiv:2209.00524 (v1), https://arxiv.org/abs/2209.00524. Original paper copyright
(c) 2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2209_00524.Example3Toda
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Example 3: Symmetries and Conservation Laws for the Discrete Toda System

This module formalizes Section 3.2.2 (, lines 646–676) and Remark 3 (line 679)
for the discrete Toda quad system `todaQuad` from Louis Brady and Pavlos Xenitidis,
*"Systems of difference equations, symmetries and integrability conditions"* (`arXiv:2209.00524v1`),
under standard Lean axioms.

## Main declarations

- `IsTodaRegularNLine`, `todaPosSol`, `todaSampleSol_isTodaRegularNLine`: horizontal regularity
  and positive regular solution witness.
- `todaSym1`, `todaSym1_isSymmetry`, `todaRho1`, `todaSigma1`, `toda_conlaw_1`: first-order
  rational symmetry (eq. (47)) and logarithmic conservation law.
- `todaSym2`, `todaVarrho`, `todaVarsigma`, `toda_conlaw_varrho`: polynomial first-order symmetry
  (eq. (48)) and logarithmic conservation law $(\varrho, \varsigma)$.
- `todaSym3`, `todaSym3_isSymmetry`, `todaRho2`, `todaSigma2`, `toda_conlaw_2`: second-order
  rational symmetry (eqs. (49a)–(49b)) and rational conservation law $(\rho_2, \sigma_2)$.
- `todaSym4`, `todaSym4_isSymmetry`: second-order polynomial symmetry (eqs. (50a)–(50b)).
- `todaSym1M`, `todaSym3M`, `todaSym4M`, `IsTodaRegularMLine`, `todaSym1M_isSymmetry`,
  `todaSym3M_isSymmetry`, `todaSym4M_isSymmetry`: induced $m$-direction symmetries (Remark 3).

## Source correspondence

- `main.tex` (`arXiv:2209.00524v1`): Section 3.2.2
  (, eqs. `\eqref{eq:sym3}`–`\eqref{eq:sym3c}`, lines 646–676) and Section 3,
  Remark 3 (line 679).

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2209_00524

section RegularityAndElimination

private lemma fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) (i : Fin 2) : P i := by
  rcases i with ⟨_ | _ | i, hi⟩
  · exact h0
  · exact h1
  · omega

/-- Horizontal-line regularity condition for the discrete Toda symmetries and conservation laws
(eqs. (47), (49), and $(\rho_1, \sigma_1), (\rho_2, \sigma_2)$): for all $(n, m) \in \mathbb{Z}^2$,
$u_{n-1,m} \neq v_{n+1,m}$. Together with `todaRegDomain`, this ensures all denominators in eqs.
(47)–(50) and $(\rho_2, \sigma_2)$ are non-zero. -/
def IsTodaRegularNLine (u : ℤ × ℤ → Fin 2 → ℝ) : Prop :=
  ∀ n m : ℤ, u (n - 1, m) 0 - u (n + 1, m) 1 ≠ 0

theorem todaSampleSol_isTodaRegularNLine : IsTodaRegularNLine todaSampleSol := by
  intro n m
  simp only [todaSampleSol_zero, todaSampleSol_one, Int.cast_sub, Int.cast_add, Int.cast_one]
  intro h
  linarith

/-- Negated sample solution `-todaSampleSol` is a regular solution of `todaQuad` whose edge
differences $v_{1,0} - u_{0,0}$, $v_{0,1} - u_{0,0}$, $v_{0,0} - u_{-1,0}$, and
$u_{-1,0} - u_{-2,0}$ are all strictly positive, witnessing non-vacuity of the logarithmic
conservation laws. -/
def todaPosSol (nm : ℤ × ℤ) : Fin 2 → ℝ := -todaSampleSol nm

@[simp, grind =]
theorem todaPosSol_zero (n m : ℤ) :
    todaPosSol (n, m) 0 = -((n : ℝ) + 2 * (m : ℝ)) := rfl

@[simp, grind =]
theorem todaPosSol_one (n m : ℤ) :
    todaPosSol (n, m) 1 = -((n : ℝ) + 2 * (m : ℝ) - 3) := rfl

theorem todaPosSol_mem_regDomain (n m : ℤ) :
    quadSlice todaPosSol n m ∈ todaRegDomain := by
  simp only [mem_todaRegDomain_iff, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, add_zero, todaPosSol_zero, todaPosSol_one, Int.cast_add, Int.cast_one, ne_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> linarith

theorem todaPosSol_isQuadSolution : IsQuadSolution todaQuad todaPosSol := by
  intro n m
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, todaQuad_zero, quadSlice_apply, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, Nat.cast_one, add_zero, todaPosSol_zero, todaPosSol_one, Int.cast_add,
      Int.cast_one, Pi.zero_apply]
    ring
  · simp only [Fin.mk_one, todaQuad_one, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
      Nat.cast_one, add_zero, todaPosSol_zero, todaPosSol_one, Int.cast_add, Int.cast_one,
      Pi.zero_apply]
    ring

theorem todaPosSol_isTodaRegularNLine : IsTodaRegularNLine todaPosSol := by
  intro n m
  simp only [todaPosSol_zero, todaPosSol_one, Int.cast_sub, Int.cast_add, Int.cast_one]
  intro h
  linarith

/-- One-step upward elimination along a horizontal row: from `hu : IsQuadSolution todaQuad u` and
`hD : ∀ n m, quadSlice u n m ∈ todaRegDomain`, express $v_{k, m+1}$ and $u_{k, m+1}$ explicitly in
terms of row $m$ variables at $k - 1, k, k + 1$. -/
private lemma toda_row_step {u : ℤ × ℤ → Fin 2 → ℝ}
    (hD : ∀ n m : ℤ, quadSlice u n m ∈ todaRegDomain) (hu : IsQuadSolution todaQuad u)
    (k m : ℤ) :
    u (k, m + 1) 1 = u (k - 1, m) 0 ∧
      u (k, m + 1) 0 = u (k, m) 0 +
        (u (k + 1, m) 0 - u (k, m) 0) * (u (k + 1, m) 1 - u (k, m) 0) /
          (u (k - 1, m) 0 - u (k, m) 0) := by
  have hqm1_0 := congrFun (hu (k - 1) m) 0
  have hq0_1 := congrFun (hu k m) 1
  simp only [todaQuad_zero, todaQuad_one, quadSlice_apply, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, add_zero, sub_add_cancel, Pi.zero_apply] at hqm1_0 hq0_1
  have hv : u (k, m + 1) 1 = u (k - 1, m) 0 := by linarith
  have hden : u (k - 1, m) 0 - u (k, m) 0 ≠ 0 := by
    have h := (hD (k - 1) m).1
    simp only [quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      add_zero, sub_add_cancel] at h
    exact sub_ne_zero.mpr h.symm
  refine ⟨hv, ?_⟩
  rw [hv] at hq0_1
  field_simp [hden]
  linarith

private lemma toda_row_diff_ne_zero {u : ℤ × ℤ → Fin 2 → ℝ}
    (hD : ∀ n m : ℤ, quadSlice u n m ∈ todaRegDomain) (k m : ℤ) :
    u (k - 1, m) 0 - u (k, m) 0 ≠ 0 ∧ u (k + 1, m) 0 - u (k, m) 0 ≠ 0 ∧
      u (k + 1, m) 1 - u (k, m) 0 ≠ 0 ∧ u (k, m + 1) 0 - u (k, m) 0 ≠ 0 ∧
      u (k, m + 1) 1 - u (k, m) 0 ≠ 0 := by
  have d0 := hD k m
  have dm1 := hD (k - 1) m
  simp only [mem_todaRegDomain_iff, quadSlice_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, add_zero, sub_add_cancel] at d0 dm1
  exact ⟨sub_ne_zero.mpr dm1.1.symm, sub_ne_zero.mpr d0.1, sub_ne_zero.mpr d0.2.1,
    sub_ne_zero.mpr d0.2.2.1, sub_ne_zero.mpr d0.2.2.2⟩

end RegularityAndElimination

section Symmetries

/-- First-order rational symmetry generator (eq. `\eqref{eq:sym3}`, line 648):
$\partial_{t_1} u_{0,0} = (u_{0,0} - v_{1,0})/(u_{-1,0} - v_{1,0})$,
$\partial_{t_1} v_{0,0} = (u_{-1,0} - v_{0,0})/(u_{-1,0} - v_{1,0})$. -/
noncomputable def todaSym1 : JetFn 2 (Fin 2 → ℝ) where
  stencil := {(-1, 0), (0, 0), (1, 0)}
  toFun _ J
    | 0 => (J (0, 0) 0 - J (1, 0) 1) / (J (-1, 0) 0 - J (1, 0) 1)
    | 1 => (J (-1, 0) 0 - J (0, 0) 1) / (J (-1, 0) 0 - J (1, 0) 1)
  local_eq _ J₁ J₂ h := by
    ext i
    fin_cases i <;> simp [h (-1, 0) (by simp), h (0, 0) (by simp), h (1, 0) (by simp)]

@[simp]
theorem todaSym1_stencil : todaSym1.stencil = {(-1, 0), (0, 0), (1, 0)} := rfl

@[simp]
theorem todaSym1_toFun_zero (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin 2 → ℝ) :
    todaSym1.toFun nm J 0 = (J (0, 0) 0 - J (1, 0) 1) / (J (-1, 0) 0 - J (1, 0) 1) := rfl

@[simp]
theorem todaSym1_toFun_one (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin 2 → ℝ) :
    todaSym1.toFun nm J 1 = (J (-1, 0) 0 - J (0, 0) 1) / (J (-1, 0) 0 - J (1, 0) 1) := rfl

@[simp, grind =]
theorem todaSym1_eval_zero (u : ℤ × ℤ → Fin 2 → ℝ) (n m : ℤ) :
    todaSym1.eval u (n, m) 0 =
      (u (n, m) 0 - u (n + 1, m) 1) / (u (n - 1, m) 0 - u (n + 1, m) 1) := by
  simp [JetFn.eval_def, todaSym1, sub_eq_add_neg]

@[simp, grind =]
theorem todaSym1_eval_one (u : ℤ × ℤ → Fin 2 → ℝ) (n m : ℤ) :
    todaSym1.eval u (n, m) 1 =
      (u (n - 1, m) 0 - u (n, m) 1) / (u (n - 1, m) 0 - u (n + 1, m) 1) := by
  simp [JetFn.eval_def, todaSym1, sub_eq_add_neg]

theorem todaSym1_isFirstOrderInN : IsFirstOrderInN todaSym1 := by
  intro p hp
  simp only [todaSym1, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
  rcases hp with rfl | rfl | rfl <;> simp

/-- Second first-order symmetry generator (eq. `\eqref{eq:sym3a}`, line 654), equal to
`todaSym3a`. -/
abbrev todaSym2 : JetFn 2 (Fin 2 → ℝ) := todaSym3a

/-- Second-order rational symmetry generator (eqs. `\eqref{eq:sym3b}`, lines 660–663). -/
noncomputable def todaSym3 : JetFn 2 (Fin 2 → ℝ) where
  stencil := {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)}
  toFun _ J
    | 0 => ((J (0, 0) 0 - J (1, 0) 1) / (J (-1, 0) 0 - J (1, 0) 1) ^ 2) *
        ((J (0, 0) 0 - J (-1, 0) 0) / (J (2, 0) 1 - J (0, 0) 0) +
          (J (-1, 0) 0 - J (0, 0) 1) / (J (0, 0) 1 - J (-2, 0) 0) + 1)
    | 1 => ((J (-1, 0) 0 - J (0, 0) 1) / (J (-1, 0) 0 - J (1, 0) 1) ^ 2) *
        ((J (0, 0) 0 - J (1, 0) 1) / (J (2, 0) 1 - J (0, 0) 0) +
          (J (1, 0) 1 - J (0, 0) 1) / (J (0, 0) 1 - J (-2, 0) 0) + 1)
  local_eq _ J₁ J₂ h := by
    ext i
    fin_cases i <;>
      simp [h (-2, 0) (by simp), h (-1, 0) (by simp), h (0, 0) (by simp),
        h (1, 0) (by simp), h (2, 0) (by simp)]

@[simp]
theorem todaSym3_stencil : todaSym3.stencil = {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)} := rfl

@[simp]
theorem todaSym3_toFun_zero (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin 2 → ℝ) :
    todaSym3.toFun nm J 0 =
      ((J (0, 0) 0 - J (1, 0) 1) / (J (-1, 0) 0 - J (1, 0) 1) ^ 2) *
        ((J (0, 0) 0 - J (-1, 0) 0) / (J (2, 0) 1 - J (0, 0) 0) +
          (J (-1, 0) 0 - J (0, 0) 1) / (J (0, 0) 1 - J (-2, 0) 0) + 1) := rfl

@[simp]
theorem todaSym3_toFun_one (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin 2 → ℝ) :
    todaSym3.toFun nm J 1 =
      ((J (-1, 0) 0 - J (0, 0) 1) / (J (-1, 0) 0 - J (1, 0) 1) ^ 2) *
        ((J (0, 0) 0 - J (1, 0) 1) / (J (2, 0) 1 - J (0, 0) 0) +
          (J (1, 0) 1 - J (0, 0) 1) / (J (0, 0) 1 - J (-2, 0) 0) + 1) := rfl

@[simp, grind =]
theorem todaSym3_eval_zero (u : ℤ × ℤ → Fin 2 → ℝ) (n m : ℤ) :
    todaSym3.eval u (n, m) 0 =
      ((u (n, m) 0 - u (n + 1, m) 1) / (u (n - 1, m) 0 - u (n + 1, m) 1) ^ 2) *
        ((u (n, m) 0 - u (n - 1, m) 0) / (u (n + 2, m) 1 - u (n, m) 0) +
          (u (n - 1, m) 0 - u (n, m) 1) / (u (n, m) 1 - u (n - 2, m) 0) + 1) := by
  simp [JetFn.eval_def, todaSym3, sub_eq_add_neg]

@[simp, grind =]
theorem todaSym3_eval_one (u : ℤ × ℤ → Fin 2 → ℝ) (n m : ℤ) :
    todaSym3.eval u (n, m) 1 =
      ((u (n - 1, m) 0 - u (n, m) 1) / (u (n - 1, m) 0 - u (n + 1, m) 1) ^ 2) *
        ((u (n, m) 0 - u (n + 1, m) 1) / (u (n + 2, m) 1 - u (n, m) 0) +
          (u (n + 1, m) 1 - u (n, m) 1) / (u (n, m) 1 - u (n - 2, m) 0) + 1) := by
  simp [JetFn.eval_def, todaSym3, sub_eq_add_neg]

/-- Second-order polynomial symmetry generator (eqs. `\eqref{eq:sym3c}`, lines 672–674). -/
def todaSym4 : JetFn 2 (Fin 2 → ℝ) where
  stencil := {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)}
  toFun _ J
    | 0 => (J (0, 0) 0 - J (1, 0) 1) *
        (J (2, 0) 0 * J (2, 0) 1 - (J (2, 0) 0 + J (2, 0) 1 - J (0, 0) 1) * J (1, 0) 0 +
          (J (1, 0) 0 - J (0, 0) 1) * J (0, 0) 0)
    | 1 => (J (-1, 0) 0 - J (0, 0) 1) *
        (J (-2, 0) 0 * J (-2, 0) 1 - (J (-2, 0) 0 + J (-2, 0) 1 - J (0, 0) 0) * J (-1, 0) 1 +
          (J (-1, 0) 1 - J (0, 0) 0) * J (0, 0) 1)
  local_eq _ J₁ J₂ h := by
    ext i
    fin_cases i <;>
      simp [h (-2, 0) (by simp), h (-1, 0) (by simp), h (0, 0) (by simp),
        h (1, 0) (by simp), h (2, 0) (by simp)]

@[simp]
theorem todaSym4_stencil : todaSym4.stencil = {(-2, 0), (-1, 0), (0, 0), (1, 0), (2, 0)} := rfl

@[simp]
theorem todaSym4_toFun_zero (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin 2 → ℝ) :
    todaSym4.toFun nm J 0 =
      (J (0, 0) 0 - J (1, 0) 1) *
        (J (2, 0) 0 * J (2, 0) 1 - (J (2, 0) 0 + J (2, 0) 1 - J (0, 0) 1) * J (1, 0) 0 +
          (J (1, 0) 0 - J (0, 0) 1) * J (0, 0) 0) := rfl

@[simp]
theorem todaSym4_toFun_one (nm : ℤ × ℤ) (J : ℤ × ℤ → Fin 2 → ℝ) :
    todaSym4.toFun nm J 1 =
      (J (-1, 0) 0 - J (0, 0) 1) *
        (J (-2, 0) 0 * J (-2, 0) 1 - (J (-2, 0) 0 + J (-2, 0) 1 - J (0, 0) 0) * J (-1, 0) 1 +
          (J (-1, 0) 1 - J (0, 0) 0) * J (0, 0) 1) := rfl

@[simp, grind =]
theorem todaSym4_eval_zero (u : ℤ × ℤ → Fin 2 → ℝ) (n m : ℤ) :
    todaSym4.eval u (n, m) 0 =
      (u (n, m) 0 - u (n + 1, m) 1) *
        (u (n + 2, m) 0 * u (n + 2, m) 1 -
          (u (n + 2, m) 0 + u (n + 2, m) 1 - u (n, m) 1) * u (n + 1, m) 0 +
          (u (n + 1, m) 0 - u (n, m) 1) * u (n, m) 0) := by
  simp [JetFn.eval_def, todaSym4]

@[simp, grind =]
theorem todaSym4_eval_one (u : ℤ × ℤ → Fin 2 → ℝ) (n m : ℤ) :
    todaSym4.eval u (n, m) 1 =
      (u (n - 1, m) 0 - u (n, m) 1) *
        (u (n - 2, m) 0 * u (n - 2, m) 1 -
          (u (n - 2, m) 0 + u (n - 2, m) 1 - u (n, m) 0) * u (n - 1, m) 1 +
          (u (n - 1, m) 1 - u (n, m) 0) * u (n, m) 1) := by
  simp [JetFn.eval_def, todaSym4, ← sub_eq_add_neg]

/-- `todaSym1` (eq. (47)) satisfies the linearized determining equation on every regular solution
of `todaQuad`. -/
theorem todaSym1_isSymmetry {u : ℤ × ℤ → Fin 2 → ℝ}
    (hD : ∀ n m : ℤ, quadSlice u n m ∈ todaRegDomain) (hu : IsQuadSolution todaQuad u)
    (hreg : IsTodaRegularNLine u) (n m : ℤ) :
    (∑ p : Fin 2, ∑ q : Fin 2,
      (quadJacobian todaQuad (quadSlice u n m) p q).mulVec
        ((todaSym1.shift p.1 q.1).eval u (n, m))) = 0 := by
  have rm1 := toda_row_step hD hu (n - 1) m
  have r0 := toda_row_step hD hu n m
  have r1 := toda_row_step hD hu (n + 1) m
  have r2 := toda_row_step hD hu (n + 2) m
  have dm1 := toda_row_diff_ne_zero hD (n - 1) m
  have d0 := toda_row_diff_ne_zero hD n m
  have d1 := toda_row_diff_ne_zero hD (n + 1) m
  have reg0 := hreg n m
  have reg1 := hreg (n + 1) m
  have hm1_1 : n - 1 - 1 = n - 2 := by ring
  have hm1 : n - 1 + 1 = n := by ring
  have ha1 : n + 1 - 1 = n := by ring
  have ha2 : n + 1 + 1 = n + 2 := by ring
  have ha2m1 : n + 2 - 1 = n + 1 := by ring
  rw [hm1_1, hm1] at rm1 dm1
  rw [ha1, ha2] at r1 d1 reg1
  rw [ha2m1] at r2
  have hd01 : u (n, m + 1) 0 - u (n + 2, m + 1) 1 ≠ 0 := by
    have hdiff : u (n, m + 1) 0 - u (n + 2, m + 1) 1 =
        (u (n + 1, m) 0 - u (n, m) 0) * (u (n + 1, m) 1 - u (n - 1, m) 0) /
          (u (n - 1, m) 0 - u (n, m) 0) := by
      rw [r0.2, r2.1]
      field_simp [d0.1]
      ring
    rw [hdiff]
    have hne : u (n + 1, m) 1 - u (n - 1, m) 0 ≠ 0 := fun h ↦ reg0 (by linarith)
    exact div_ne_zero (mul_ne_zero d0.2.1 hne) d0.1
  have hd0_1 := d0.1
  have hd0_2 := d0.2.1
  have hd1_1 := d1.1
  have hd1_2 := d1.2.1
  have hdm1_1 := dm1.1
  ext i
  simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.add_apply, Pi.zero_apply]
  rw [todaQuad_jacobian_00, todaQuad_jacobian_10, todaQuad_jacobian_01, todaQuad_jacobian_11]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, JetFn.shift_zero]
  simp only [JetFn.eval_shift, add_zero]
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      ↓reduceIte, one_ne_zero, todaSym1_eval_zero, todaSym1_eval_one]
    rw [ha1, ha2, r1.1, r0.2, r2.1]
    clear hD hu hreg rm1 r0 r1 r2 dm1 d0 d1 reg1 hd1_1 hd1_2 hdm1_1 hm1_1 hm1 ha1 ha2 ha2m1
    generalize u (n, m) 0 = u00 at *
    generalize u (n + 1, m) 0 = u10 at *
    generalize u (n + 1, m) 1 = v10 at *
    generalize u (n - 1, m) 0 = um10 at *
    have reg0' : v10 - um10 ≠ 0 := fun h ↦ reg0 (by linarith)
    have hf1 : u00 + (u10 - u00) * (v10 - u00) / (um10 - u00) - u10 =
        (u10 - u00) * (v10 - um10) / (um10 - u00) := by field_simp [hd0_1]; ring
    rw [hf1]
    field_simp [reg0, reg0', hd0_1, hd0_2]
    ring1
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      ↓reduceIte, one_ne_zero, zero_mul, add_zero, todaF00_apply, quadSlice_apply, Fin.val_zero,
      Fin.val_one, Nat.cast_zero, Nat.cast_one, todaSym1_eval_zero, todaSym1_eval_one]
    have reg_m1 := hreg (n - 1) m
    rw [hm1_1, hm1] at reg_m1
    rw [ha1, ha2, r0.2, rm1.2, r0.1, r1.1]
    clear hD hu hreg rm1 r0 r1 r2 dm1 d0 d1 hm1_1 hm1 ha1 ha2 ha2m1
    generalize u (n, m) 0 = u00 at *; generalize u (n, m) 1 = v00 at *
    generalize u (n + 1, m) 0 = u10 at *; generalize u (n + 1, m) 1 = v10 at *
    generalize u (n - 1, m) 0 = um10 at *; generalize u (n - 2, m) 0 = um20 at *
    generalize u (n + 2, m) 1 = v20 at *
    have reg_m1' : v00 - um20 ≠ 0 := fun h ↦ reg_m1 (by linarith)
    have hd_u0_um1 : u00 - um10 ≠ 0 := fun h ↦ hd0_1 (by linarith)
    have hdm1_1' : um10 - um20 ≠ 0 := fun h ↦ hdm1_1 (by linarith)
    have hf0 : um10 + (u00 - um10) * (v00 - um10) / (um20 - um10) - u00 =
        (u00 - um10) * (v00 - um20) / (um20 - um10) := by field_simp [hdm1_1]; ring
    have hX01_0 :
        (u00 + (u10 - u00) * (v10 - u00) / (um10 - u00) - u00) /
          (um10 + (u00 - um10) * (v00 - um10) / (um20 - um10) - u00) =
        (u10 - u00) * (v10 - u00) * (um20 - um10) /
          ((um10 - u00) * (u00 - um10) * (v00 - um20)) := by
      rw [hf0]
      field_simp [hd0_1, hdm1_1, hdm1_1', hd_u0_um1, reg_m1, reg_m1']
      ring
    have hX01_1 :
        (um10 + (u00 - um10) * (v00 - um10) / (um20 - um10) - um10) /
          (um10 + (u00 - um10) * (v00 - um10) / (um20 - um10) - u00) =
        (v00 - um10) / (v00 - um20) := by
      rw [hf0]
      field_simp [hdm1_1, hdm1_1', hd_u0_um1, reg_m1, reg_m1']
      ring
    have hf1 : u00 + (u10 - u00) * (v10 - u00) / (um10 - u00) + um10 - u10 - v10 =
        (v10 - um10) * (u10 - um10) / (um10 - u00) := by field_simp [hd0_1]; ring
    rw [hX01_0, hX01_1, hf1]
    field_simp [reg0, reg1, reg_m1, reg_m1', hd0_1, hd_u0_um1, hd0_2, hd1_1, hd1_2]
    ring1

/-- `todaSym3` (eqs. (49a)–(49b)) satisfies the linearized determining equation on every regular
solution of `todaQuad`. -/
theorem todaSym3_isSymmetry {u : ℤ × ℤ → Fin 2 → ℝ}
    (hD : ∀ n m : ℤ, quadSlice u n m ∈ todaRegDomain) (hu : IsQuadSolution todaQuad u)
    (hreg : IsTodaRegularNLine u) (n m : ℤ) :
    (∑ p : Fin 2, ∑ q : Fin 2,
      (quadJacobian todaQuad (quadSlice u n m) p q).mulVec
        ((todaSym3.shift p.1 q.1).eval u (n, m))) = 0 := by
  have rm2 := toda_row_step hD hu (n - 2) m
  have rm1 := toda_row_step hD hu (n - 1) m
  have r0 := toda_row_step hD hu n m
  have r1 := toda_row_step hD hu (n + 1) m
  have r2 := toda_row_step hD hu (n + 2) m
  have r3 := toda_row_step hD hu (n + 3) m
  have dm2 := toda_row_diff_ne_zero hD (n - 2) m
  have dm1 := toda_row_diff_ne_zero hD (n - 1) m
  have d0 := toda_row_diff_ne_zero hD n m
  have d1 := toda_row_diff_ne_zero hD (n + 1) m
  have reg_m2 := hreg (n - 2) m
  have reg_m1 := hreg (n - 1) m
  have reg0 := hreg n m
  have reg1 := hreg (n + 1) m
  have reg2 := hreg (n + 2) m
  have e_m2_1 : n - 2 - 1 = n - 3 := by ring
  have e_m2_2 : n - 2 + 1 = n - 1 := by ring
  have e_m1_1 : n - 1 - 1 = n - 2 := by ring
  have e_m1_2 : n - 1 + 1 = n := by ring
  have e_1_1 : n + 1 - 1 = n := by ring
  have e_1_2 : n + 1 + 1 = n + 2 := by ring
  have e_2_1 : n + 2 - 1 = n + 1 := by ring
  have e_2_2 : n + 2 + 1 = n + 3 := by ring
  have e_3_1 : n + 3 - 1 = n + 2 := by ring
  have e_1_m2 : n + 1 - 2 = n - 1 := by ring
  have e_1_p2 : n + 1 + 2 = n + 3 := by ring
  rw [e_m2_1, e_m2_2] at rm2 dm2 reg_m2
  rw [e_m1_1, e_m1_2] at rm1 dm1 reg_m1
  rw [e_1_1, e_1_2] at r1 d1 reg1
  rw [e_2_1, e_2_2] at r2 reg2
  rw [e_3_1] at r3
  have hden_v20_u00 : u (n + 2, m) 1 - u (n, m) 0 ≠ 0 := fun h ↦ reg1 (by linarith)
  have hden_v00_um20 : u (n, m) 1 - u (n - 2, m) 0 ≠ 0 := fun h ↦ reg_m1 (by linarith)
  have hden_v30_u10 : u (n + 3, m) 1 - u (n + 1, m) 0 ≠ 0 := fun h ↦ reg2 (by linarith)
  have hden_v10_um10 : u (n + 1, m) 1 - u (n - 1, m) 0 ≠ 0 := fun h ↦ reg0 (by linarith)
  have hden_01 : u (n - 1, m + 1) 0 - u (n + 1, m + 1) 1 ≠ 0 := by
    have hdiff : u (n - 1, m + 1) 0 - u (n + 1, m + 1) 1 =
        (u (n, m) 0 - u (n - 1, m) 0) * (u (n, m) 1 - u (n - 2, m) 0) /
          (u (n - 2, m) 0 - u (n - 1, m) 0) := by
      rw [rm1.2, r1.1]; field_simp [dm1.1]; ring
    rw [hdiff]
    exact div_ne_zero (mul_ne_zero (fun h ↦ d0.1 (by linarith)) hden_v00_um20) dm1.1
  have hden_11 : u (n, m + 1) 0 - u (n + 2, m + 1) 1 ≠ 0 := by
    have hdiff : u (n, m + 1) 0 - u (n + 2, m + 1) 1 =
        (u (n + 1, m) 0 - u (n, m) 0) * (u (n + 1, m) 1 - u (n - 1, m) 0) /
          (u (n - 1, m) 0 - u (n, m) 0) := by
      rw [r0.2, r2.1]; field_simp [d0.1]; ring
    rw [hdiff]
    exact div_ne_zero (mul_ne_zero d0.2.1 hden_v10_um10) d0.1
  have hden_v21_u01 : u (n + 2, m + 1) 1 - u (n, m + 1) 0 ≠ 0 := fun h ↦ hden_11 (by linarith)
  have hden_v01_um21 : u (n, m + 1) 1 - u (n - 2, m + 1) 0 ≠ 0 := by
    have hdiff : u (n, m + 1) 1 - u (n - 2, m + 1) 0 =
        (u (n - 1, m) 0 - u (n - 2, m) 0) * (u (n - 1, m) 1 - u (n - 3, m) 0) /
          (u (n - 2, m) 0 - u (n - 3, m) 0) := by
      rw [r0.1, rm2.2]
      have hd := dm2.1
      generalize u (n - 3, m) 0 = x3 at hd ⊢; generalize u (n - 2, m) 0 = x2 at hd ⊢
      generalize u (n - 1, m) 0 = x1 at hd ⊢; generalize u (n - 1, m) 1 = y1 at hd ⊢
      have hd' : x2 - x3 ≠ 0 := fun h ↦ hd (by linarith)
      field_simp [hd, hd']; ring
    rw [hdiff]
    exact div_ne_zero (mul_ne_zero dm2.2.1 (fun h ↦ reg_m2 (by linarith)))
      (fun h ↦ dm2.1 (by linarith))
  have hden_v31_u11 : u (n + 3, m + 1) 1 - u (n + 1, m + 1) 0 ≠ 0 := by
    have hdiff : u (n + 3, m + 1) 1 - u (n + 1, m + 1) 0 =
        (u (n + 2, m) 0 - u (n + 1, m) 0) * (u (n, m) 0 - u (n + 2, m) 1) /
          (u (n, m) 0 - u (n + 1, m) 0) := by
      rw [r3.1, r1.2]; field_simp [d1.1]; ring
    rw [hdiff]
    exact div_ne_zero (mul_ne_zero d1.2.1 (fun h ↦ hden_v20_u00 (by linarith))) d1.1
  have hden_v11_um11 : u (n + 1, m + 1) 1 - u (n - 1, m + 1) 0 ≠ 0 := fun h ↦ hden_01 (by linarith)
  have hd0_1 := d0.1
  have hd1_1 := d1.1
  have hd1_2 := d1.2.1
  have hdm1_1 := dm1.1
  have hdm2_1 := dm2.1
  ext i
  simp only [Finset.sum_apply, Fin.sum_univ_two, Pi.add_apply, Pi.zero_apply]
  rw [todaQuad_jacobian_00, todaQuad_jacobian_10, todaQuad_jacobian_01, todaQuad_jacobian_11]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, JetFn.shift_zero]
  simp only [JetFn.eval_shift, add_zero]
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      ↓reduceIte, one_ne_zero, one_mul, zero_mul, add_zero, zero_add, neg_mul,
      todaSym3_eval_zero, todaSym3_eval_one]
    rw [e_1_1, e_1_2, e_1_m2, e_1_p2]
    rw [r1.1, r3.1, rm1.2, r0.2, r1.2, r2.1]
    clear hD hu hreg rm2 rm1 r0 r1 r2 r3 dm2 dm1 d0 d1 reg_m2 reg_m1 reg2
      e_m2_1 e_m2_2 e_m1_1 e_m1_2 e_1_1 e_1_2 e_2_1 e_2_2 e_3_1 e_1_m2 e_1_p2
      hden_v30_u10 hden_v10_um10 hden_01 hden_11 hden_v21_u01 hden_v01_um21
      hden_v31_u11 hden_v11_um11
    generalize u (n, m) 0 = u00 at *; generalize u (n, m) 1 = v00 at *
    generalize u (n + 1, m) 0 = u10 at *; generalize u (n + 1, m) 1 = v10 at *
    generalize u (n - 1, m) 0 = um10 at *; generalize u (n + 2, m) 0 = u20 at *
    generalize u (n + 2, m) 1 = v20 at *; generalize u (n - 2, m) 0 = um20 at *
    generalize u (n + 3, m) 1 = v30 at *
    have hf0 : u00 + (u10 - u00) * (v10 - u00) / (um10 - u00) - u00 =
        (u10 - u00) * (v10 - u00) / (um10 - u00) := by ring
    have hf4 : u00 - (um10 + (u00 - um10) * (v00 - um10) / (um20 - um10)) =
        (u00 - um10) * (v00 - um20) / (um10 - um20) := by
      have hd' : um10 - um20 ≠ 0 := fun h ↦ hdm1_1 (by linarith)
      field_simp [hdm1_1, hd']; ring
    have hf5 : u20 - (u10 + (u20 - u10) * (v20 - u10) / (u00 - u10)) =
        (u20 - u10) * (u00 - v20) / (u00 - u10) := by field_simp [hd1_1]; ring
    have hd1_1' : u10 - u00 ≠ 0 := fun h ↦ hd1_1 (by linarith)
    have reg0' : v10 - um10 ≠ 0 := fun h ↦ reg0 (by linarith)
    have hd_u0_um1 : u00 - um10 ≠ 0 := fun h ↦ hd0_1 (by linarith)
    have hd_um1_um2 : um10 - um20 ≠ 0 := fun h ↦ hdm1_1 (by linarith)
    rw [hf0, hf4, hf5]
    have hT1 :
        ((u10 - u00) * (v10 - u00) / (um10 - u00)) /
            (u00 + (u10 - u00) * (v10 - u00) / (um10 - u00) - u10) ^ 2 *
          ((u10 + (u20 - u10) * (v20 - u10) / (u00 - u10) - u10) /
                ((u20 - u10) * (u00 - v20) / (u00 - u10)) +
              (u10 - u00) / ((u00 - um10) * (v00 - um20) / (um10 - um20)) + 1) =
        (u00 - v10) / (um10 - v10) ^ 2 *
          ((u00 - um10) / (v20 - u00) + (um10 - um20) / (v00 - um20)) := by
      have hf1' : u00 + (u10 - u00) * (v10 - u00) / (um10 - u00) - u10 =
          (u10 - u00) * (v10 - um10) / (um10 - u00) := by field_simp [hd0_1]; ring
      have hf6 : u10 + (u20 - u10) * (v20 - u10) / (u00 - u10) - u10 =
          (u20 - u10) * (v20 - u10) / (u00 - u10) := by ring
      rw [hf1', hf6]
      generalize hnum5 : (u20 - u10) * (v20 - u10) / (u00 - u10) = num5
      generalize hden5 : (u20 - u10) * (u00 - v20) / (u00 - u10) = den5
      have hratio : num5 / den5 = (v20 - u10) / (u00 - v20) := by
        rw [← hnum5, ← hden5]
        field_simp [hd1_1, hd1_2, reg1]
      rw [hratio]
      field_simp [reg0, reg0', hden_v20_u00, hden_v00_um20, hd0_1, hd1_1, hd1_1',
        hd_u0_um1, hd_um1_um2]
      ring
    rw [hT1]
    field_simp [reg0, hden_v20_u00, hden_v00_um20]
    ring1
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      ↓reduceIte, one_ne_zero, zero_mul, add_zero, todaF00_apply, quadSlice_apply, Fin.val_zero,
      Fin.val_one, Nat.cast_zero, Nat.cast_one, todaSym3_eval_zero, todaSym3_eval_one]
    rw [e_1_1, e_1_2, e_1_m2, e_1_p2]
    rw [r0.1, r1.1, r2.1, rm2.2, rm1.2, r0.2]
    clear hD hu hreg rm2 rm1 r0 r1 r2 r3 dm2 dm1 d0 d1 reg_m2 reg_m1 reg2
      e_m2_1 e_m2_2 e_m1_1 e_m1_2 e_1_1 e_1_2 e_2_1 e_2_2 e_3_1 e_1_m2 e_1_p2
      hden_01 hden_11 hden_v21_u01 hden_v01_um21 hden_v31_u11 hden_v11_um11
    generalize u (n, m) 0 = u00 at *; generalize u (n, m) 1 = v00 at *
    generalize u (n + 1, m) 0 = u10 at *; generalize u (n + 1, m) 1 = v10 at *
    generalize u (n - 1, m) 0 = um10 at *; generalize u (n - 1, m) 1 = vm10 at *
    generalize u (n + 2, m) 0 = u20 at *; generalize u (n + 2, m) 1 = v20 at *
    generalize u (n - 2, m) 0 = um20 at *; generalize u (n - 3, m) 0 = um30 at *
    generalize u (n + 3, m) 1 = v30 at *; generalize u (n + 3, m) 0 = u30 at *
    have hd_um1_um2 : um10 - um20 ≠ 0 := fun h ↦ hdm1_1 (by linarith)
    have hd_um2_um3 : um20 - um30 ≠ 0 := fun h ↦ hdm2_1 (by linarith)
    have hd_u0_um1 : u00 - um10 ≠ 0 := fun h ↦ hd0_1 (by linarith)
    have hd_u1_u0 : u10 - u00 ≠ 0 := fun h ↦ hd1_1 (by linarith)
    have hf0 : um10 + (u00 - um10) * (v00 - um10) / (um20 - um10) - u00 =
        (u00 - um10) * (v00 - um20) / (um20 - um10) := by field_simp [hdm1_1]; ring
    have hf2 : u10 - (u00 + (u10 - u00) * (v10 - u00) / (um10 - u00)) =
        (u10 - u00) * (um10 - v10) / (um10 - u00) := by field_simp [hd0_1]; ring
    have hf3 : um10 - (um20 + (um10 - um20) * (vm10 - um20) / (um30 - um20)) =
        (um10 - um20) * (vm10 - um30) / (um20 - um30) := by
      field_simp [hdm2_1, hd_um2_um3]; ring
    rw [hf0, hf2, hf3]
    have hS0 :
        (u00 + (u10 - u00) * (v10 - u00) / (um10 - u00) + um10 - u10 - v10) *
          ((u00 - v10) / (um10 - v10) ^ 2 *
            ((u00 - um10) / (v20 - u00) + (um10 - v00) / (v00 - um20) + 1)) =
        -(u10 - um10) * (u00 - v10) *
            ((u00 - um10) * (v00 - um20) + (um10 - v00) * (v20 - u00) +
              (v20 - u00) * (v00 - um20)) /
          ((um10 - u00) * (um10 - v10) * (v20 - u00) * (v00 - um20)) := by
      field_simp [hd0_1, reg0, hden_v20_u00, hden_v00_um20]; ring
    have hS1 :
        ((u00 - um10) *
            ((u00 + (u10 - u00) * (v10 - u00) / (um10 - u00) - u00) /
                ((u00 - um10) * (v00 - um20) / (um20 - um10)) ^ 2 *
              ((u00 + (u10 - u00) * (v10 - u00) / (um10 - u00) -
                    (um10 + (u00 - um10) * (v00 - um10) / (um20 - um10))) /
                  ((u10 - u00) * (um10 - v10) / (um10 - u00)) +
                (um10 + (u00 - um10) * (v00 - um10) / (um20 - um10) - um10) /
                  ((um10 - um20) * (vm10 - um30) / (um20 - um30)) + 1)) +
          (u00 - (u00 + (u10 - u00) * (v10 - u00) / (um10 - u00))) *
            ((um10 + (u00 - um10) * (v00 - um10) / (um20 - um10) - um10) /
                ((u00 - um10) * (v00 - um20) / (um20 - um10)) ^ 2 *
              ((u00 + (u10 - u00) * (v10 - u00) / (um10 - u00) - u00) /
                  ((u10 - u00) * (um10 - v10) / (um10 - u00)) +
                (u00 - um10) / ((um10 - um20) * (vm10 - um30) / (um20 - um30)) + 1))) =
        (u10 - um10) * (u00 - v10) * (um10 - um20) /
          ((um10 - u00) * (um10 - v10) * (v00 - um20)) := by
      generalize (um10 - um20) * (vm10 - um30) / (um20 - um30) = d3
      field_simp [hd0_1, hdm1_1, hd_um1_um2, hd_u0_um1, hd_u1_u0, reg0, hden_v00_um20]
      ring
    have hS2 :
        ((v10 - u00) *
            ((u10 - v20) / (u00 - v20) ^ 2 *
              ((u10 - u00) / (v30 - u10) + (u00 - v10) / (v10 - um10) + 1)) +
          (u10 - u00) *
            ((u00 - v10) / (u00 - v20) ^ 2 *
              ((u10 - v20) / (v30 - u10) + (v20 - v10) / (v10 - um10) + 1))) =
        -(u10 - um10) * (u00 - v10) / ((v20 - u00) * (um10 - v10)) := by
      generalize v30 - u10 = d4
      field_simp [reg1, hden_v20_u00, reg0, hden_v10_um10]
      ring
    rw [hS0, hS1, hS2]
    field_simp [hd0_1, reg0, hden_v20_u00, hden_v00_um20]
    ring

/-- `todaSym4` (eqs. (50a)–(50b)) satisfies the linearized determining equation on every regular
solution of `todaQuad`. -/
theorem todaSym4_isSymmetry : IsSymmetry todaQuad todaRegDomain todaSym4 := by
  rw [isSymmetry_iff_four_terms]
  intro u hD hu n m
  have rm2 := toda_row_step hD hu (n - 2) m
  have rm1 := toda_row_step hD hu (n - 1) m
  have r0 := toda_row_step hD hu n m
  have r1 := toda_row_step hD hu (n + 1) m
  have r2 := toda_row_step hD hu (n + 2) m
  have r3 := toda_row_step hD hu (n + 3) m
  have dm2 := toda_row_diff_ne_zero hD (n - 2) m
  have dm1 := toda_row_diff_ne_zero hD (n - 1) m
  have d0 := toda_row_diff_ne_zero hD n m
  have d1 := toda_row_diff_ne_zero hD (n + 1) m
  have d2 := toda_row_diff_ne_zero hD (n + 2) m
  have hm2_1 : n - 2 - 1 = n - 3 := by ring
  have hm2 : n - 2 + 1 = n - 1 := by ring
  have hm1_1 : n - 1 - 1 = n - 2 := by ring
  have hm1 : n - 1 + 1 = n := by ring
  have ha1 : n + 1 - 1 = n := by ring
  have ha2 : n + 1 + 1 = n + 2 := by ring
  have hp2 : n + 2 - 1 = n + 1 := by ring
  have hp2_2 : n + 2 + 1 = n + 3 := by ring
  have hp3 : n + 3 - 1 = n + 2 := by ring
  have hn1m2 : n + 1 - 2 = n - 1 := by ring
  have hn1p2 : n + 1 + 2 = n + 3 := by ring
  rw [hm2_1, hm2] at rm2 dm2
  rw [hm1_1, hm1] at rm1 dm1
  rw [ha1, ha2] at r1 d1
  rw [hp2, hp2_2] at r2 d2
  rw [hp3] at r3
  have hdm2_1 := dm2.1
  have hdm1_1 := dm1.1
  have hd0_1 := d0.1
  have hd1_1 := d1.1
  have hd2_1 := d2.1
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  simp only [JetFn.eval_shift, add_zero]
  rw [todaQuad_jacobian_00, todaQuad_jacobian_10, todaQuad_jacobian_01, todaQuad_jacobian_11]
  fin_cases i
  · simp only [Fin.zero_eta, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      ↓reduceIte, one_ne_zero, one_mul, zero_mul, add_zero, zero_add, neg_mul,
      todaSym4_eval_zero, todaSym4_eval_one]
    rw [ha1, hn1m2]
    rw [rm1.1, r0.1, r1.1, rm1.2, r0.2, r1.2]
    clear hD hu rm2 rm1 r0 r1 r2 r3 dm2 dm1 d0 d1 d2 hdm2_1 hd2_1
      hm2_1 hm2 hm1_1 hm1 ha1 ha2 hp2 hp2_2 hp3 hn1m2 hn1p2
    generalize u (n, m) 0 = u00 at *; generalize u (n, m) 1 = v00 at *
    generalize u (n + 1, m) 0 = u10 at *; generalize u (n + 1, m) 1 = v10 at *
    generalize u (n - 1, m) 0 = um10 at *
    generalize u (n + 2, m) 0 = u20 at *; generalize u (n + 2, m) 1 = v20 at *
    generalize u (n - 2, m) 0 = um20 at *
    field_simp [hdm1_1, hd0_1, hd1_1]
    ring1
  · simp only [Fin.mk_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      ↓reduceIte, one_ne_zero, zero_mul, add_zero, todaF00_apply, quadSlice_apply, Fin.val_zero,
      Fin.val_one, Nat.cast_zero, Nat.cast_one, todaSym4_eval_zero, todaSym4_eval_one]
    rw [ha1, ha2, hn1m2, hn1p2]
    rw [rm2.1, rm1.1, r0.1, r1.1, r2.1, rm2.2, rm1.2, r1.2, r2.2]
    have hr0 := r0.2
    clear hD hu rm2 rm1 r0 r1 r2 r3 dm2 dm1 d0 d1 d2
      hm2_1 hm2 hm1_1 hm1 ha1 ha2 hp2 hp2_2 hp3 hn1m2 hn1p2
    generalize u (n, m) 0 = u00 at *; generalize u (n, m) 1 = v00 at *
    generalize u (n + 1, m) 0 = u10 at *; generalize u (n + 1, m) 1 = v10 at *
    generalize u (n - 1, m) 0 = um10 at *; generalize u (n - 1, m) 1 = vm10 at *
    generalize u (n + 2, m) 0 = u20 at *; generalize u (n + 2, m) 1 = v20 at *
    generalize u (n - 2, m) 0 = um20 at *; generalize u (n - 3, m) 0 = um30 at *
    generalize u (n + 3, m) 0 = u30 at *; generalize u (n + 3, m) 1 = v30 at *
    generalize u (n, m + 1) 0 = u01 at *
    have hT2 :
        (u01 - u00) *
          ((u20 + (u30 - u20) * (v30 - u20) / (u10 - u20)) * u10 -
            ((u20 + (u30 - u20) * (v30 - u20) / (u10 - u20)) + u10 - um10) *
              (u10 + (u20 - u10) * (v20 - u10) / (u00 - u10)) +
            ((u10 + (u20 - u10) * (v20 - u10) / (u00 - u10)) - um10) * u01) =
        ((u01 - u00) *
          ((u20 * (u10 - u20) + (u30 - u20) * (v30 - u20)) * (v20 - u10) -
            (u10 - um10) * (u10 * (u00 - u10) + (u20 - u10) * (v20 - u10)) +
            (u10 * (u00 - u10) + (u20 - u10) * (v20 - u10) - um10 * (u00 - u10)) * u01)) /
          (u00 - u10) := by
      clear vm10 hr0
      field_simp [hd1_1, hd2_1]
      ring
    have hT3 :
        (u00 - u01) *
          ((um10 + (u00 - um10) * (v00 - um10) / (um20 - um10) - um10) *
            ((um20 + (um10 - um20) * (vm10 - um20) / (um30 - um20)) * um30 -
              ((um20 + (um10 - um20) * (vm10 - um20) / (um30 - um20)) + um30 - u01) * um20 +
              (um20 - u01) * um10)) =
        -(u00 - u01) * (u00 - um10) * (v00 - um10) * (vm10 - u01) := by
      clear v10 hr0
      field_simp [hdm2_1, hdm1_1]
      ring
    rw [hT2, hT3, hr0]
    field_simp [hd1_1, hd0_1]
    ring1

end Symmetries

section ConservationLaws

/-- Argument of $\rho_1$ in line 651 written as a positive ratio when $v_{0,0} - u_{-1,0} > 0$:
$P_1 = (v_{0,0} - u_{-1,0}) / (v_{1,0} - u_{-1,0})^2$. -/
noncomputable def todaRho1Arg : JetFn 2 ℝ where
  stencil := {(-1, 0), (0, 0), (1, 0)}
  toFun _ J := (J (0, 0) 1 - J (-1, 0) 0) / (J (1, 0) 1 - J (-1, 0) 0) ^ 2
  local_eq _ J₁ J₂ h := by
    rw [h (-1, 0) (by simp), h (0, 0) (by simp), h (1, 0) (by simp)]

/-- Argument of $\sigma_1$ in line 651:
$G_1 = (u_{-2,0} - v_{0,0})^2 / (u_{-2,0} - u_{-1,0})$. -/
noncomputable def todaSigma1Arg : JetFn 2 ℝ where
  stencil := {(-2, 0), (-1, 0), (0, 0)}
  toFun _ J := (J (-2, 0) 0 - J (0, 0) 1) ^ 2 / (J (-2, 0) 0 - J (-1, 0) 0)
  local_eq _ J₁ J₂ h := by
    rw [h (-2, 0) (by simp), h (-1, 0) (by simp), h (0, 0) (by simp)]

/-- Conserved density $\rho_1 = \ln \frac{v_{0,0} - u_{-1,0}}{(v_{1,0} - u_{-1,0})^2}$
(Section 3.2.2, line 651). -/
noncomputable def todaRho1 : JetFn 2 ℝ where
  stencil := todaRho1Arg.stencil
  toFun nm J := Real.log (todaRho1Arg.toFun nm J)
  local_eq nm J₁ J₂ h := congrArg Real.log (todaRho1Arg.local_eq nm J₁ J₂ h)

/-- Conserved flux $\sigma_1 = \ln \frac{(u_{-2,0} - v_{0,0})^2}{u_{-2,0} - u_{-1,0}}$
(Section 3.2.2, line 651). -/
noncomputable def todaSigma1 : JetFn 2 ℝ where
  stencil := todaSigma1Arg.stencil
  toFun nm J := Real.log (todaSigma1Arg.toFun nm J)
  local_eq nm J₁ J₂ h := congrArg Real.log (todaSigma1Arg.local_eq nm J₁ J₂ h)

/-- Multiplicative identity $\mathcal{T}(P_1) \cdot G_1 = \mathcal{S}(G_1) \cdot P_1$ for
$(\rho_1, \sigma_1)$ on regular solutions of `todaQuad`. -/
theorem todaRho1Arg_mul_identity {u : ℤ × ℤ → Fin 2 → ℝ}
    (hD : ∀ n m : ℤ, quadSlice u n m ∈ todaRegDomain) (hu : IsQuadSolution todaQuad u)
    (hreg : IsTodaRegularNLine u) (n m : ℤ) :
    (todaRho1Arg.shift 0 1).eval u (n, m) * todaSigma1Arg.eval u (n, m) =
      (todaSigma1Arg.shift 1 0).eval u (n, m) * todaRho1Arg.eval u (n, m) := by
  have r0 := toda_row_step hD hu n m
  have r1 := toda_row_step hD hu (n + 1) m
  have rm1 := toda_row_step hD hu (n - 1) m
  have d_m2 := toda_row_diff_ne_zero hD (n - 2) m
  have d_m1 := toda_row_diff_ne_zero hD (n - 1) m
  have d0 := toda_row_diff_ne_zero hD n m
  have hm2 : n - 2 + 1 = n - 1 := by ring
  have hm1 : n - 1 + 1 = n := by ring
  have ha1 : n + 1 - 1 = n := by ring
  have ha2 : n + 1 + 1 = n + 2 := by ring
  have ha3 : n + 1 - 2 = n - 1 := by ring
  rw [hm2] at d_m2
  rw [hm1] at rm1 d_m1
  rw [ha1, ha2] at r1
  have reg0 := hreg n m
  have reg_m1 := hreg (n - 1) m
  have hm1_1 : n - 1 - 1 = n - 2 := by ring
  rw [hm1_1, hm1] at reg_m1
  rw [hm1_1] at rm1 d_m1
  have hden0 : u (n, m) 1 - u (n - 2, m) 0 ≠ 0 := fun h ↦ reg_m1 (by linarith)
  have hden1 : u (n + 1, m) 1 - u (n - 1, m) 0 ≠ 0 := fun h ↦ reg0 (by linarith)
  have hdiff : u (n + 1, m + 1) 1 - u (n - 1, m + 1) 0 =
      (u (n, m) 0 - u (n - 1, m) 0) * (u (n - 2, m) 0 - u (n, m) 1) /
        (u (n - 2, m) 0 - u (n - 1, m) 0) := by
    rw [r1.1, rm1.2]
    have hd := d_m2.2.1
    generalize u (n - 2, m) 0 = x2 at hd ⊢; generalize u (n - 1, m) 0 = x1 at hd ⊢
    generalize u (n, m) 0 = x0 at hd ⊢; generalize u (n, m) 1 = y0 at hd ⊢
    have hd' : x2 - x1 ≠ 0 := fun h ↦ hd (by linarith)
    field_simp [hd, hd']; ring
  have hne : u (n - 2, m) 0 - u (n, m) 1 ≠ 0 := fun h ↦ hden0 (by grind)
  have hden' : u (n - 2, m) 0 - u (n - 1, m) 0 ≠ 0 := fun h ↦ d_m2.2.1 (by linarith)
  have hden_01 : u (n + 1, m + 1) 1 - u (n - 1, m + 1) 0 ≠ 0 := by
    rw [hdiff]
    exact div_ne_zero (mul_ne_zero d_m1.2.1 hne) hden'
  have hdm1_1 := d_m1.1
  have hd0_1 := d0.1
  have hdm2_1 := d_m2.1
  rw [JetFn.eval_shift, JetFn.eval_shift]
  simp only [add_zero, JetFn.eval_def, todaRho1Arg, todaSigma1Arg, JetFn.jetOf_apply]
  have k1 : n + 1 + -1 = n := by ring
  have k2 : n + 1 + -2 = n - 1 := by ring
  have k3 : n + -1 = n - 1 := by ring
  have k4 : n + -2 = n - 2 := by ring
  rw [k1, k2, k3, k4, hdiff, r0.1, rm1.2]
  clear hD hu hreg r0 r1 rm1 d_m2 d_m1 d0 hm2 hm1 ha1 ha2 ha3 reg0 reg_m1 hm1_1 k1 k2 k3 k4 hdiff
  generalize u (n, m) 0 = u00 at *; generalize u (n, m) 1 = v00 at *
  generalize u (n + 1, m) 1 = v10 at *
  generalize u (n - 1, m) 0 = um10 at *; generalize u (n - 1, m) 1 = vm10 at *
  generalize u (n - 2, m) 0 = um20 at *
  have hd0_1' : u00 - um10 ≠ 0 := fun h ↦ hd0_1 (by linarith)
  field_simp [hdm1_1, hd0_1, hd0_1', hdm2_1, hden0, hden1, hne, hden']
  ring

/-- Conservation law $(\mathcal{T} - 1)(\rho_1) = (\mathcal{S} - 1)(\sigma_1)$
(Section 3.2.2, line 651) on regular solutions of `todaQuad` where
$v_{0,0} - u_{-1,0} > 0$, $u_{-2,0} - u_{-1,0} > 0$, $v_{1,0} \neq u_{-1,0}$, and
$v_{0,0} \neq u_{-2,0}$. -/
theorem toda_conlaw_1 {u : ℤ × ℤ → Fin 2 → ℝ}
    (hD : ∀ n m : ℤ, quadSlice u n m ∈ todaRegDomain) (hu : IsQuadSolution todaQuad u)
    (hreg : IsTodaRegularNLine u)
    (hP : ∀ n m : ℤ, 0 < u (n, m) 1 - u (n - 1, m) 0)
    (hG : ∀ n m : ℤ, 0 < u (n - 2, m) 0 - u (n - 1, m) 0) (n m : ℤ) :
    (todaRho1.shift 0 1).eval u (n, m) - todaRho1.eval u (n, m) =
      (todaSigma1.shift 1 0).eval u (n, m) - todaSigma1.eval u (n, m) := by
  have hPpos : ∀ a b : ℤ, 0 < todaRho1Arg.eval u (a, b) := fun a b ↦ by
    simp only [JetFn.eval_def, todaRho1Arg, JetFn.jetOf_apply, add_zero]
    have ha : a + -1 = a - 1 := by ring
    rw [ha]
    have hreg_a := hreg a b
    have hne : u (a + 1, b) 1 - u (a - 1, b) 0 ≠ 0 := fun h ↦ hreg_a (by linarith)
    exact div_pos (hP a b) (sq_pos_of_ne_zero hne)
  have hGpos : ∀ a b : ℤ, 0 < todaSigma1Arg.eval u (a, b) := fun a b ↦ by
    simp only [JetFn.eval_def, todaSigma1Arg, JetFn.jetOf_apply, add_zero]
    have ha1 : a + -1 = a - 1 := by ring
    have ha2 : a + -2 = a - 2 := by ring
    rw [ha1, ha2]
    have hreg_am1 := hreg (a - 1) b
    have h1 : a - 1 - 1 = a - 2 := by ring
    have h2 : a - 1 + 1 = a := by ring
    rw [h1, h2] at hreg_am1
    have hne : u (a - 2, b) 0 - u (a, b) 1 ≠ 0 := fun h ↦ hreg_am1 (by linarith)
    exact div_pos (sq_pos_of_ne_zero hne) (hG a b)
  have hmul := todaRho1Arg_mul_identity hD hu hreg n m
  simp only [JetFn.eval_shift, add_zero] at hmul
  have hP0 := hPpos n m
  have hP1 := hPpos n (m + 1)
  have hG0 := hGpos n m
  have hG1 := hGpos (n + 1) m
  have hlog : Real.log (todaRho1Arg.eval u (n, m + 1) * todaSigma1Arg.eval u (n, m)) =
      Real.log (todaSigma1Arg.eval u (n + 1, m) * todaRho1Arg.eval u (n, m)) :=
    congrArg Real.log hmul
  rw [Real.log_mul hP1.ne' hG0.ne', Real.log_mul hG1.ne' hP0.ne'] at hlog
  rw [JetFn.eval_shift, JetFn.eval_shift]
  simp only [add_zero, JetFn.eval_def, todaRho1, todaSigma1] at hlog ⊢
  linarith

/-- Non-vacuity witness for `toda_conlaw_1`: on `todaPosSol`, both positivity conditions hold
everywhere. -/
theorem todaPosSol_conlaw1_pos (n m : ℤ) :
    0 < todaPosSol (n, m) 1 - todaPosSol (n - 1, m) 0 ∧
      0 < todaPosSol (n - 2, m) 0 - todaPosSol (n - 1, m) 0 := by
  simp only [todaPosSol_zero, todaPosSol_one, Int.cast_sub, Int.cast_one, Int.cast_ofNat]
  constructor <;> linarith

/-- Argument of $\varrho$: $P_\varrho = v_{1,0} - u_{0,0}$ (line 656). -/
def todaVarrhoArg : JetFn 2 ℝ where
  stencil := {(0, 0), (1, 0)}
  toFun _ J := J (1, 0) 1 - J (0, 0) 0
  local_eq _ J₁ J₂ h := by rw [h (1, 0) (by simp), h (0, 0) (by simp)]

/-- Argument of $\varsigma$: $G_\varsigma = v_{0,1} - u_{0,0}$ (line 656). -/
def todaVarsigmaArg : JetFn 2 ℝ where
  stencil := {(0, 0), (0, 1)}
  toFun _ J := J (0, 1) 1 - J (0, 0) 0
  local_eq _ J₁ J₂ h := by rw [h (0, 1) (by simp), h (0, 0) (by simp)]

/-- Conserved density $\varrho = \ln(v_{1,0} - u_{0,0})$ (Section 3.2.2, line 656). -/
noncomputable def todaVarrho : JetFn 2 ℝ where
  stencil := todaVarrhoArg.stencil
  toFun nm J := Real.log (todaVarrhoArg.toFun nm J)
  local_eq nm J₁ J₂ h := congrArg Real.log (todaVarrhoArg.local_eq nm J₁ J₂ h)

/-- Conserved flux $\varsigma = \ln(v_{0,1} - u_{0,0})$ (Section 3.2.2, line 656). -/
noncomputable def todaVarsigma : JetFn 2 ℝ where
  stencil := todaVarsigmaArg.stencil
  toFun nm J := Real.log (todaVarsigmaArg.toFun nm J)
  local_eq nm J₁ J₂ h := congrArg Real.log (todaVarsigmaArg.local_eq nm J₁ J₂ h)

/-- Multiplicative conservation identity $\mathcal{T}(v_{1,0} - u_{0,0})(v_{0,1} - u_{0,0}) =
\mathcal{S}(v_{0,1} - u_{0,0})(v_{1,0} - u_{0,0})$ (line 656). -/
theorem todaVarrhoArg_mul_identity {u : ℤ × ℤ → Fin 2 → ℝ}
    (hD : ∀ n m : ℤ, quadSlice u n m ∈ todaRegDomain) (hu : IsQuadSolution todaQuad u)
    (n m : ℤ) :
    (todaVarrhoArg.shift 0 1).eval u (n, m) * todaVarsigmaArg.eval u (n, m) =
      (todaVarsigmaArg.shift 1 0).eval u (n, m) * todaVarrhoArg.eval u (n, m) := by
  have r0 := toda_row_step hD hu n m
  have r1 := toda_row_step hD hu (n + 1) m
  have d0 := toda_row_diff_ne_zero hD n m
  have ha1 : n + 1 - 1 = n := by ring
  rw [ha1] at r1
  rw [JetFn.eval_shift, JetFn.eval_shift]
  simp only [add_zero, JetFn.eval_def, todaVarrhoArg, todaVarsigmaArg, JetFn.jetOf_apply]
  rw [r1.1, r0.1, r0.2]
  field_simp [d0.1]
  ring

/-- Logarithmic conservation law $(\mathcal{T} - 1)(\varrho) = (\mathcal{S} - 1)(\varsigma)$
for $\varrho = \ln(v_{1,0} - u_{0,0})$ and $\varsigma = \ln(v_{0,1} - u_{0,0})$ (line 656). -/
theorem toda_conlaw_varrho {u : ℤ × ℤ → Fin 2 → ℝ}
    (hD : ∀ n m : ℤ, quadSlice u n m ∈ todaRegDomain) (hu : IsQuadSolution todaQuad u)
    (hP : ∀ n m : ℤ, 0 < u (n + 1, m) 1 - u (n, m) 0)
    (hG : ∀ n m : ℤ, 0 < u (n, m + 1) 1 - u (n, m) 0) (n m : ℤ) :
    (todaVarrho.shift 0 1).eval u (n, m) - todaVarrho.eval u (n, m) =
      (todaVarsigma.shift 1 0).eval u (n, m) - todaVarsigma.eval u (n, m) := by
  have hPpos : ∀ a b : ℤ, 0 < todaVarrhoArg.eval u (a, b) := fun a b ↦ by
    simpa [JetFn.eval_def, todaVarrhoArg] using hP a b
  have hGpos : ∀ a b : ℤ, 0 < todaVarsigmaArg.eval u (a, b) := fun a b ↦ by
    simpa [JetFn.eval_def, todaVarsigmaArg] using hG a b
  have hmul := todaVarrhoArg_mul_identity hD hu n m
  simp only [JetFn.eval_shift, add_zero] at hmul
  have hP0 := hPpos n m
  have hP1 := hPpos n (m + 1)
  have hG0 := hGpos n m
  have hG1 := hGpos (n + 1) m
  have hlog : Real.log (todaVarrhoArg.eval u (n, m + 1) * todaVarsigmaArg.eval u (n, m)) =
      Real.log (todaVarsigmaArg.eval u (n + 1, m) * todaVarrhoArg.eval u (n, m)) :=
    congrArg Real.log hmul
  rw [Real.log_mul hP1.ne' hG0.ne', Real.log_mul hG1.ne' hP0.ne'] at hlog
  rw [JetFn.eval_shift, JetFn.eval_shift]
  simp only [add_zero, JetFn.eval_def, todaVarrho, todaVarsigma] at hlog ⊢
  linarith

/-- Non-vacuity witness for `toda_conlaw_varrho`: on `todaPosSol`, both arguments are positive
everywhere. -/
theorem todaPosSol_conlaw_varrho_pos (n m : ℤ) :
    0 < todaPosSol (n + 1, m) 1 - todaPosSol (n, m) 0 ∧
      0 < todaPosSol (n, m + 1) 1 - todaPosSol (n, m) 0 := by
  simp only [todaPosSol_zero, todaPosSol_one, Int.cast_add, Int.cast_one]
  constructor <;> linarith

/-- Second-order conserved density $\rho_2$ (Section 3.2.2, line 666):
$\rho_2 = (v_{1,0} - v_{0,0} + u_{-1,0} - u_{-2,0}) / ((v_{0,0} - u_{-2,0})(v_{1,0} - u_{-1,0}))$.
-/
noncomputable def todaRho2 : JetFn 2 ℝ where
  stencil := {(-2, 0), (-1, 0), (0, 0), (1, 0)}
  toFun _ J :=
    (J (1, 0) 1 - J (0, 0) 1 + J (-1, 0) 0 - J (-2, 0) 0) /
      ((J (0, 0) 1 - J (-2, 0) 0) * (J (1, 0) 1 - J (-1, 0) 0))
  local_eq _ J₁ J₂ h := by
    rw [h (-2, 0) (by simp), h (-1, 0) (by simp), h (0, 0) (by simp), h (1, 0) (by simp)]

/-- Second-order conserved flux $\sigma_2$ (Section 3.2.2, line 666):
$\sigma_2 = \frac{1}{v_{-1,0} - u_{-3,0}} \left( \frac{u_{-2,0} - u_{-3,0}}{u_{-1,0} - u_{-2,0}} +
\frac{v_{-1,0} - 2 u_{-2,0} + u_{-3,0}}{v_{0,0} - u_{-2,0}} \right)$. -/
noncomputable def todaSigma2 : JetFn 2 ℝ where
  stencil := {(-3, 0), (-2, 0), (-1, 0), (0, 0)}
  toFun _ J :=
    (1 / (J (-1, 0) 1 - J (-3, 0) 0)) *
      ((J (-2, 0) 0 - J (-3, 0) 0) / (J (-1, 0) 0 - J (-2, 0) 0) +
        (J (-1, 0) 1 - 2 * J (-2, 0) 0 + J (-3, 0) 0) / (J (0, 0) 1 - J (-2, 0) 0))
  local_eq _ J₁ J₂ h := by
    rw [h (-3, 0) (by simp), h (-2, 0) (by simp), h (-1, 0) (by simp), h (0, 0) (by simp)]

/-- Second-order rational conservation law $(\mathcal{T} - 1)(\rho_2) = (\mathcal{S} - 1)(\sigma_2)$
(Section 3.2.2, line 666) on regular solutions of `todaQuad`. -/
theorem toda_conlaw_2 {u : ℤ × ℤ → Fin 2 → ℝ}
    (hD : ∀ n m : ℤ, quadSlice u n m ∈ todaRegDomain) (hu : IsQuadSolution todaQuad u)
    (hreg : IsTodaRegularNLine u) (n m : ℤ) :
    (todaRho2.shift 0 1).eval u (n, m) - todaRho2.eval u (n, m) =
      (todaSigma2.shift 1 0).eval u (n, m) - todaSigma2.eval u (n, m) := by
  have rm2 := toda_row_step hD hu (n - 2) m
  have rm1 := toda_row_step hD hu (n - 1) m
  have r0 := toda_row_step hD hu n m
  have r1 := toda_row_step hD hu (n + 1) m
  have d_m3 := toda_row_diff_ne_zero hD (n - 3) m
  have d_m2 := toda_row_diff_ne_zero hD (n - 2) m
  have d_m1 := toda_row_diff_ne_zero hD (n - 1) m
  have d0 := toda_row_diff_ne_zero hD n m
  have hm3 : n - 3 + 1 = n - 2 := by ring
  have hm2 : n - 2 + 1 = n - 1 := by ring
  have hm1 : n - 1 + 1 = n := by ring
  have ha1 : n + 1 - 1 = n := by ring
  rw [hm3] at d_m3
  rw [hm2] at rm2 d_m2
  rw [hm1] at rm1 d_m1
  rw [ha1] at r1
  have reg0 := hreg n m
  have reg_m1 := hreg (n - 1) m
  have reg_m2 := hreg (n - 2) m
  have q1 : n - 1 - 1 = n - 2 := by ring
  have q2 : n - 1 + 1 = n := by ring
  have q3 : n - 2 - 1 = n - 3 := by ring
  have q4 : n - 2 + 1 = n - 1 := by ring
  rw [q1, q2] at reg_m1
  rw [q3, q4] at reg_m2
  have hden0 : u (n, m) 1 - u (n - 2, m) 0 ≠ 0 := fun h ↦ reg_m1 (by linarith)
  have hden1 : u (n + 1, m) 1 - u (n - 1, m) 0 ≠ 0 := fun h ↦ reg0 (by linarith)
  have hden_m1 : u (n - 1, m) 1 - u (n - 3, m) 0 ≠ 0 := fun h ↦ reg_m2 (by linarith)
  have hu_m1_m2 : u (n - 1, m) 0 - u (n - 2, m) 0 ≠ 0 := d_m2.2.1
  have hu_0_m1 : u (n, m) 0 - u (n - 1, m) 0 ≠ 0 := d_m1.2.1
  have hdm3_1 := d_m3.1
  have hdm2_1 : u (n - 3, m) 0 - u (n - 2, m) 0 ≠ 0 := by simpa [q3] using d_m2.1
  have hdm1_1 : u (n - 2, m) 0 - u (n - 1, m) 0 ≠ 0 := by simpa [q1] using d_m1.1
  have hv0_m1 := d_m1.2.2.1
  rw [JetFn.eval_shift, JetFn.eval_shift]
  simp only [add_zero, JetFn.eval_def, todaRho2, todaSigma2, JetFn.jetOf_apply]
  have s1 : n + 1 + -1 = n := by ring
  have s2 : n + 1 + -2 = n - 1 := by ring
  have s3 : n + 1 + -3 = n - 2 := by ring
  have s4 : n + -1 = n - 1 := by ring
  have s5 : n + -2 = n - 2 := by ring
  have s6 : n + -3 = n - 3 := by ring
  rw [s1, s2, s3, s4, s5, s6, r1.1, r0.1, rm1.2, rm2.2, q1, q3]
  clear hD hu hreg rm2 rm1 r0 r1 d_m3 d_m2 d_m1 d0 hm3 hm2 hm1 ha1
    reg0 reg_m1 reg_m2 q1 q2 q3 q4 s1 s2 s3 s4 s5 s6
  generalize u (n, m) 0 = u00 at *; generalize u (n, m) 1 = v00 at *
  generalize u (n + 1, m) 1 = v10 at *
  generalize u (n - 1, m) 0 = um10 at *; generalize u (n - 1, m) 1 = vm10 at *
  generalize u (n - 2, m) 0 = um20 at *; generalize u (n - 3, m) 0 = um30 at *
  have hdm2_1' : um20 - um30 ≠ 0 := fun h ↦ hdm2_1 (by linarith)
  have hsub1 : um10 - (um20 + (um10 - um20) * (vm10 - um20) / (um30 - um20)) =
      (um10 - um20) * (vm10 - um30) / (um20 - um30) := by
    field_simp [hdm2_1, hdm2_1']; ring
  have hsub2 : u00 - (um10 + (u00 - um10) * (v00 - um10) / (um20 - um10)) =
      (u00 - um10) * (v00 - um20) / (um10 - um20) := by
    field_simp [hdm1_1, hu_m1_m2]; ring
  have hT_rho :
      (u00 - um10 + (um10 + (u00 - um10) * (v00 - um10) / (um20 - um10)) -
          (um20 + (um10 - um20) * (vm10 - um20) / (um30 - um20))) /
        ((um10 - (um20 + (um10 - um20) * (vm10 - um20) / (um30 - um20))) *
          (u00 - (um10 + (u00 - um10) * (v00 - um10) / (um20 - um10)))) =
      (um10 - um20) / ((u00 - um10) * (v00 - um20)) -
        (um20 - um30) * (v00 - 2 * um10 + um20) /
          ((um10 - um20) * (vm10 - um30) * (v00 - um20)) := by
    rw [hsub1, hsub2]
    field_simp [hdm3_1, hdm2_1, hdm1_1, hu_m1_m2, hu_0_m1, hden0, hden_m1]
    ring
  rw [hT_rho]
  field_simp [hu_m1_m2, hu_0_m1, hden0, hden1, hden_m1]
  ring

end ConservationLaws

section TransposeSymmetries

/-- Induced $m$-direction symmetry `transposeJet todaSym1` (Remark 3). -/
noncomputable def todaSym1M : JetFn 2 (Fin 2 → ℝ) := transposeJet todaSym1

/-- Induced $m$-direction second-order symmetry `transposeJet todaSym3` (Remark 3). -/
noncomputable def todaSym3M : JetFn 2 (Fin 2 → ℝ) := transposeJet todaSym3

/-- Induced $m$-direction second-order polynomial symmetry `transposeJet todaSym4` (Remark 3). -/
def todaSym4M : JetFn 2 (Fin 2 → ℝ) := transposeJet todaSym4

/-- Vertical-line regularity condition $u_{n, m-1} \neq v_{n, m+1}$ for `todaSym1M` and
`todaSym3M`. -/
def IsTodaRegularMLine (u : ℤ × ℤ → Fin 2 → ℝ) : Prop :=
  ∀ n m : ℤ, u (n, m - 1) 0 - u (n, m + 1) 1 ≠ 0

/-- Non-degenerate witness for `IsTodaRegularMLine` on `todaSampleSol`. -/
theorem todaSampleSol_isTodaRegularMLine : IsTodaRegularMLine todaSampleSol := fun n m ↦ by
  simp only [todaSampleSol_zero, todaSampleSol_one, Int.cast_add, Int.cast_sub, Int.cast_one]
  linarith

theorem todaSym4M_isSymmetry : IsSymmetry todaQuad todaRegDomain todaSym4M :=
  isSymmetry_transposeJet_todaQuad todaSym4 todaSym4_isSymmetry

theorem todaSym1M_isSymmetry {u : ℤ × ℤ → Fin 2 → ℝ}
    (hD : ∀ n m : ℤ, quadSlice u n m ∈ todaRegDomain) (hu : IsQuadSolution todaQuad u)
    (hreg_m : IsTodaRegularMLine u) (n m : ℤ) :
    (∑ p : Fin 2, ∑ q : Fin 2,
      (quadJacobian todaQuad (quadSlice u n m) p q).mulVec
        ((todaSym1M.shift p.1 q.1).eval u (n, m))) = 0 := by
  have hu_tr : IsQuadSolution todaQuad (transposeGrid u) := fun a b ↦ by
    have hq := (transposeQuad_todaQuad_eq_zero_iff (quadSlice u b a)).mpr (hu b a)
    ext i
    rw [quadSlice_transposeGrid, ← transposeQuad_apply todaQuad (quadSlice u b a) i, hq,
      Pi.zero_apply]
  have hD_tr : ∀ a b : ℤ, quadSlice (transposeGrid u) a b ∈ todaRegDomain := fun a b ↦ by
    have hmem : quadSlice u b a ∈ {U : QuadJet 2 | (fun p ↦ U (p.2, p.1)) ∈ todaRegDomain} := by
      rw [transpose_todaRegDomain]; exact hD b a
    exact hmem
  have hreg_tr : IsTodaRegularNLine (transposeGrid u) := fun a b ↦ hreg_m b a
  exact isSymmetry_transposeJet_todaQuad_at todaSym1 n m
    (todaSym1_isSymmetry hD_tr hu_tr hreg_tr m n)

theorem todaSym3M_isSymmetry {u : ℤ × ℤ → Fin 2 → ℝ}
    (hD : ∀ n m : ℤ, quadSlice u n m ∈ todaRegDomain) (hu : IsQuadSolution todaQuad u)
    (hreg_m : IsTodaRegularMLine u) (n m : ℤ) :
    (∑ p : Fin 2, ∑ q : Fin 2,
      (quadJacobian todaQuad (quadSlice u n m) p q).mulVec
        ((todaSym3M.shift p.1 q.1).eval u (n, m))) = 0 := by
  have hu_tr : IsQuadSolution todaQuad (transposeGrid u) := fun a b ↦ by
    have hq := (transposeQuad_todaQuad_eq_zero_iff (quadSlice u b a)).mpr (hu b a)
    ext i
    rw [quadSlice_transposeGrid, ← transposeQuad_apply todaQuad (quadSlice u b a) i, hq,
      Pi.zero_apply]
  have hD_tr : ∀ a b : ℤ, quadSlice (transposeGrid u) a b ∈ todaRegDomain := fun a b ↦ by
    have hmem : quadSlice u b a ∈ {U : QuadJet 2 | (fun p ↦ U (p.2, p.1)) ∈ todaRegDomain} := by
      rw [transpose_todaRegDomain]; exact hD b a
    exact hmem
  have hreg_tr : IsTodaRegularNLine (transposeGrid u) := fun a b ↦ hreg_m b a
  exact isSymmetry_transposeJet_todaQuad_at todaSym3 n m
    (todaSym3_isSymmetry hD_tr hu_tr hreg_tr m n)

end TransposeSymmetries

end Papers.arxiv_2209_00524
