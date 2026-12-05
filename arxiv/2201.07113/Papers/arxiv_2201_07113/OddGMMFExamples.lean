module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rumi Melih Pelen, "Three Weight Ternary
   Linear Codes from Non-Weakly Regular Bent Functions", arXiv:2201.07113 (v1),
   https://arxiv.org/abs/2201.07113. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_07113.GMMFExamples

/-!
# Odd-Dimension GMMF Bent Functions and Three-Weight Ternary Codes

This module formalizes all four odd-dimension Generalized Maiorana–McFarland (GMMF) examples and
their three-weight ternary linear codes from Sections 3 and 4 (`main.tex:821-855, 1061-1087`) of
Rumi Melih Pelen, *Three Weight Ternary Linear Codes from Non-Weakly Regular Bent Functions*
(`arXiv:2201.07113v1`):

- Example 3 ($m = 5, s = 1, n = 7, j_0 = 0, r = 6$): `[270, 6, 162]_3` code on `C_2(F)`.
- Example 4 ($m = 3, s = 2, n = 7, j_0 = 2, r = 6$): diagonal index set
  `W^+(F) = {(0,0), (1,1), (2,2)}` and `[270, 6, 162]_3` code on `C_1(F)`.
- Example 6 ($m = 3, s = 1, n = 5, j_0 = 0, r = 4$): `ConditionOddNeg` and `[36, 4, 18]_3` code
  on `D_1(F)`.
- Example 7 ($m = 5, s = 1, n = 7, j_0 = 2, r = 6$): `ConditionOddNegGen` and `[270, 6, 162]_3`
  code on `D_0(F)`.

## Main declarations

- `ex3Fibers`, `ex3Bent`, `ex3Fibers_and_polynomials`, `ex3Bent_and_code`: $n = 7, s = 1, j_0 = 0$
  GMMF bent function on $B_+(F)$ and $[270, 6, 162]_3$ code.
- `ex4Fibers`, `ex4Bent`, `ex4DiagSubmodule`, `ex4Fibers_and_polynomials`, `ex4Bent_and_code`,
  `ex4Bent_dual_printed_formula_ne`: $n = 7, s = 2, j_0 = 2$ GMMF bent function on $B_+(F)$ and
  $[270, 6, 162]_3$ code.
- `ex6Fibers`, `ex6Bent`, `ex6Fibers_and_polynomials`, `ex6Bent_and_code`: $n = 5, j_0 = 0$ GMMF
  bent function on $B_-(F)$ and $[36, 4, 18]_3$ code.
- `ex7Fibers`, `ex7Bent`, `ex7Fibers_and_polynomials`, `ex7Bent_and_code`,
  `ex7Bent_dual_printed_formula_ne`: $n = 7, j_0 = 2$ GMMF bent function on $B_-(F)$ and
  $[270, 6, 162]_3$ code.

## Source correspondence

- Example 3 (`\label{ex12}`, `main.tex:821-834`): `ex3Fibers`, `ex3Bent`,
  `ex3Fibers_and_polynomials`, `ex3Bent_and_code`.
- Example 4 (`\label{ex13}`, `main.tex:837-855`): `ex4Fibers`, `ex4Bent`, `ex4DiagSubmodule`,
  `ex4Fibers_and_polynomials`, `ex4Bent_and_code`, `ex4Bent_dual_printed_formula_ne`.
- Example 6 (`\label{ex5}`, `main.tex:1061-1073`): `ex6Fibers`, `ex6Bent`,
  `ex6Fibers_and_polynomials`, `ex6Bent_and_code`.
- Example 7 (`\label{ex6}`, `main.tex:1074-1087`): `ex7Fibers`, `ex7Bent`,
  `ex7Fibers_and_polynomials`, `ex7Bent_and_code`, `ex7Bent_dual_printed_formula_ne`.

## Formalization notes

1. In Example 4 (`\label{ex13}`, `main.tex:839, 842-843`), the prose writes
   $\mathbb{F}_3^5 \times \cdots \times \mathbb{F}_3$ for $\mathbb{F}_3^3 \times \cdots \times
   \mathbb{F}_3^2$ ($m = 3, s = 2$), and in the interpolated polynomial for $F^*$ (`main.tex:843`)
   the coefficient of $x_2^2 x_4 x_5$ ($x_1^2 y_0 y_1$ in $0$-indexed notation) is $+ 1$ rather
   than $+ 2$ (`ex4Fibers_and_polynomials`, `ex4Bent_dual_printed_formula_ne`).
2. In Example 7 (`\label{ex6}`, `main.tex:1076-1077, 1082`), $f^{(0)}$ carries the constant term
   $+ 2$ matching $j_0 = F(0) = 2$ and the interpolated polynomial $F$ (`main.tex:1077`); in the
   interpolated dual $F^*$ (`main.tex:1077`), $(f^{(0)})^*$ also has constant term $+ 2$, so
   $2(1 - x_6^2) = x_6^2 + 2$ yields $+ x_6^2 + 2$ (`+ y 0 ^ 2 + 2`) rather than $+ 2x_6^2 + 2$
   (`ex7Fibers_and_polynomials`, `ex7Bent_dual_printed_formula_ne`).
-/

public section

namespace Papers.arxiv_2201_07113

open Finset BooleanFunction InformationTheory
open scoped BigOperators

section OddSharedHelpers

private abbrev SevenVarPosCodeSummary {m s : ℕ}
    (F : ((Fin m → ZMod 3) × (Fin s → ZMod 3) × (Fin s → ZMod 3)) → ZMod 3) (k : ZMod 3) :
    Prop :=
  let B := gmmfDotBilin m s
  let S := bentPosPreimage B F k
  let C := genericEvalCode B S
  Fintype.card (nonzeroSubset S) = 270 ∧ Module.finrank (ZMod 3) C = 6 ∧
    Set.hammingMinDist (C : Set (nonzeroSubset S → ZMod 3)) = 162 ∧ IsTWeightCode C 3 ∧
    ∀ w : ℕ, Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w =
      if w = 0 then 1 else if w = 162 then 80 else if w = 180 then 558
      else if w = 198 then 90 else 0

private lemma sevenVarPosCode_of_subspace {m s : ℕ}
    (F : ((Fin m → ZMod 3) × (Fin s → ZMod 3) × (Fin s → ZMod 3)) → ZMod 3)
    (hdim_eq : m + 2 * s = 7) (j₀ k : ZMod 3) (hk : k = j₀ + 2)
    (W : Submodule (ZMod 3) ((Fin m → ZMod 3) × (Fin s → ZMod 3) × (Fin s → ZMod 3)))
    (hnwr : IsNonWeaklyRegularBent (gmmfDotBilin m s) F)
    (hdual : IsPAryDualBent (gmmfDotBilin m s) F)
    (hev : ∀ v, F v = F (-v)) (hF0 : F 0 = j₀)
    (hW_set : (W : Set _) = paryBentPosSet (gmmfDotBilin m s) F)
    (hW_nd : IsNonDegenerateSubspace (gmmfDotBilin m s) W)
    (hW_dim : Module.finrank (ZMod 3) W = 6) :
    SevenVarPosCodeSummary F k := by
  classical
  obtain ⟨hB_symm, hB_nd, hdimV⟩ := gmmf_space_props m s
  rw [hdim_eq] at hdimV
  have hn_odd : Odd (Module.finrank (ZMod 3)
      ((Fin m → ZMod 3) × (Fin s → ZMod 3) × (Fin s → ZMod 3))) := by rw [hdimV]; decide
  have hr_ge : (Module.finrank (ZMod 3)
      ((Fin m → ZMod 3) × (Fin s → ZMod 3) × (Fin s → ZMod 3)) + 1) / 2 ≤
      Module.finrank (ZMod 3) W := by rw [hdimV, hW_dim]; decide
  have hr_strict : (Module.finrank (ZMod 3)
      ((Fin m → ZMod 3) × (Fin s → ZMod 3) × (Fin s → ZMod 3)) + 3) / 2 ≤
      Module.finrank (ZMod 3) W := by rw [hdimV, hW_dim]; decide
  have hwd := posSubspaceCode_odd_weights_and_distribution hB_symm hB_nd hn_odd hnwr hdual hev
    W hW_set hW_nd hr_ge
  have htw := posSubspaceCode_odd_threeWeight hB_symm hB_nd hn_odd hnwr hdual hev
    W hW_set hW_nd hr_strict
  dsimp only at hwd htw ⊢; rw [hF0, ← hk] at hwd htw; rw [hdimV] at hwd; rw [hW_dim] at hwd htw
  obtain ⟨hlen, _, hdimC, _, hw_dist⟩ := hwd; obtain ⟨htwt, hmindist⟩ := htw
  rw [show 3 ^ (6 - 1) + 3 ^ ((7 - 1) / 2) = 270 by norm_num] at hlen
  rw [show 2 * 3 ^ (6 - 2) = 162 by norm_num] at hmindist
  refine ⟨hlen, hdimC, hmindist, htwt, fun w ↦ ?_⟩
  have hw := hw_dist w
  have hw' :
      (genericEvalCode (gmmfDotBilin m s) (bentPosPreimage (gmmfDotBilin m s) F k) :
        Set (nonzeroSubset (bentPosPreimage (gmmfDotBilin m s) F k) → ZMod 3)).weightDistribution
        w =
      if w = 0 then 1 else if w = 162 then 80 else if w = 180 then 558
      else if w = 198 then 90 else 0 := by
    convert hw using 2
  exact hw'

end OddSharedHelpers

/-! ### Seven-Variable GMMF Bent Functions on $B_+(F)$ ($n = 7, r = 6$) -/

section OddSevenVarPosExamples

/-- Fiber family $f^{(z)} : \mathbb{F}_3^5 \to \mathbb{F}_3$ ($z \in \mathbb{F}_3^1$) with
$f^{(0)}(x) = 2x_0^2 + x_1^2 + 2x_2^2 + x_3^2 + x_4^2$ and
$f^{(1)}(x) = f^{(2)}(x) = x_0^2 + x_1^2 + x_2^2 + x_3^2 + 2x_4^2$. -/
def ex3Fibers (z : Fin 1 → ZMod 3) (x : Fin 5 → ZMod 3) : ZMod 3 :=
  if z = 0 then 2 * x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2
  else x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + 2 * x 4 ^ 2

/-- Seven-variable ternary GMMF bent function $F(x, y, z) = f^{(z)}(x) + z \cdot y$ built from
`ex3Fibers` ($m = 5, s = 1, j_0 = 0$). -/
def ex3Bent : ((Fin 5 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) → ZMod 3 :=
  pelenGMMF (dotBilin3 1) ex3Fibers

private lemma ex3Fibers_eq_quadForm :
    (∀ z x, ex3Fibers z x =
      if z = 0 then quadForm ![2, 1, 2, 1, 1] x + 0 else quadForm ![1, 1, 1, 1, 2] x) ∧
    ex3Fibers 0 = (fun x ↦ quadForm ![2, 1, 2, 1, 1] x + 0) ∧
    ∀ z : Fin 1 → ZMod 3, z ≠ 0 → ex3Fibers z = quadForm ![1, 1, 1, 1, 2] :=
  ⟨fun z x ↦ by split_ifs <;> simp [ex3Fibers, quadForm_def, Fin.sum_univ_five, *],
   funext fun x ↦ by simp [ex3Fibers, quadForm_def, Fin.sum_univ_five],
   fun z hz ↦ funext fun x ↦ by simp [ex3Fibers, hz, quadForm_def, Fin.sum_univ_five]⟩

/-- Fiber weak regularity, KSW types and duals, Lagrange interpolation, and closed-form polynomial
identities for `ex3Bent` and its KSW dual. -/
theorem ex3Fibers_and_polynomials :
    let B₁ := dotBilin3 5
    let B := gmmfDotBilin 5 1
    (IsWeaklyRegularBent B₁ (ex3Fibers 0) ∧ IsBentTypePlus B₁ (ex3Fibers 0) ∧
      ∀ x, paryBentDual B₁ (ex3Fibers 0) x =
        x 0 ^ 2 + 2 * x 1 ^ 2 + x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * x 4 ^ 2) ∧
    (∀ z, z ≠ 0 → IsWeaklyRegularBent B₁ (ex3Fibers z) ∧ IsBentTypeMinus B₁ (ex3Fibers z) ∧
      ∀ x, paryBentDual B₁ (ex3Fibers z) x =
        2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + x 4 ^ 2) ∧
    (∀ x y z, ex3Bent (x, y, z) =
      -(ex3Fibers 0 x * (z 0 - 1) * (z 0 - 2) +
        (ex3Fibers ![1] x + y 0) * z 0 * (z 0 - 2) +
        (ex3Fibers ![2] x + 2 * y 0) * z 0 * (z 0 - 1))) ∧
    (∀ x y z, ex3Bent (x, y, z) =
      2 * x 0 ^ 2 * z 0 ^ 2 + 2 * x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 * z 0 ^ 2 + 2 * x 2 ^ 2 +
        x 3 ^ 2 + x 4 ^ 2 * z 0 ^ 2 + x 4 ^ 2 + y 0 * z 0) ∧
    (∀ x y z, paryBentDual B ex3Bent (x, y, z) =
      x 0 ^ 2 * y 0 ^ 2 + x 0 ^ 2 + 2 * x 1 ^ 2 + x 2 ^ 2 * y 0 ^ 2 + x 2 ^ 2 + 2 * x 3 ^ 2 +
        2 * x 4 ^ 2 * y 0 ^ 2 + 2 * x 4 ^ 2 + 2 * y 0 * z 0) := by
  obtain ⟨hdef, hf₀, hf₁⟩ := ex3Fibers_eq_quadForm
  obtain ⟨⟨hwr0, hp0, hdu0⟩, hfib1, _, _, _, _, _, _, _, _, _, hdualF⟩ :=
    twoBranch_gmmf_props (by decide) (by decide) 0 true (by decide) (by decide) hf₀ hf₁
  have hdu0' (x : Fin 5 → ZMod 3) :
      paryBentDual (dotBilin3 5) (ex3Fibers 0) x =
        x 0 ^ 2 + 2 * x 1 ^ 2 + x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * x 4 ^ 2 := by
    rw [hdu0 x, quadForm_def, Fin.sum_univ_five]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, Matrix.cons_val_one, Matrix.cons_val, one_mul, add_zero]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
  have hdu1' (z : Fin 1 → ZMod 3) (hz : z ≠ 0) (x : Fin 5 → ZMod 3) :
      paryBentDual (dotBilin3 5) (ex3Fibers z) x =
        2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + x 4 ^ 2 := by
    rw [(hfib1 z hz).2.2 x, quadForm_def, Fin.sum_univ_five]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, one_mul, Matrix.cons_val_one, Matrix.cons_val]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
  refine ⟨⟨hwr0, hp0, hdu0'⟩, fun z hz ↦ ⟨(hfib1 z hz).1, (hfib1 z hz).2.1, hdu1' z hz⟩,
    twoBranch_lagrange ex3Fibers, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [ex3Bent, twoBranch_poly_eval _ _ 0 hdef, quadForm_def, quadForm_def, Fin.sum_univ_five,
      Fin.sum_univ_five]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, one_mul, add_zero, add_left_inj]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
  · rw [ex3Bent, twoBranch_dual_eval _ _ 0 hdu0 (fun z hz ↦ (hfib1 z hz).2.2) hdualF,
      quadForm_def, quadForm_def, Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, Matrix.cons_val_one, Matrix.cons_val, one_mul, add_zero,
      add_left_inj]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]

/-- Non-weak regularity, dual-bentness, $6$-dimensional non-degenerate sign-set subspace
$B_+(\text{`ex3Bent`}) = \mathbb{F}_3^5 \times \{0\} \times \mathbb{F}_3$, and $[270, 6, 162]_3$
three-weight code parameters and weight distribution of $\mathcal{C}_{C_2(\text{`ex3Bent`})}$. -/
theorem ex3Bent_and_code :
    let B₁ := dotBilin3 5
    let B := gmmfDotBilin 5 1
    let S := bentPosPreimage B ex3Bent 2
    let C := genericEvalCode B S
    IsNonWeaklyRegularBent B ex3Bent ∧ IsPAryDualBent B ex3Bent ∧ IsBentTypePlus B ex3Bent ∧
      (∀ v, ex3Bent v = ex3Bent (-v)) ∧ ex3Bent 0 = 0 ∧ gmmfPosIndexSet B₁ ex3Fibers = {0} ∧
      (∃ W : Submodule (ZMod 3) ((Fin 5 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)),
        (W : Set _) = paryBentPosSet B ex3Bent ∧ IsNonDegenerateSubspace B W ∧
        Module.finrank (ZMod 3) W = 6) ∧
      Fintype.card (nonzeroSubset S) = 270 ∧ Module.finrank (ZMod 3) C = 6 ∧
      Set.hammingMinDist (C : Set (nonzeroSubset S → ZMod 3)) = 162 ∧ IsTWeightCode C 3 ∧
      ∀ w : ℕ, Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w =
        if w = 0 then 1 else if w = 162 then 80 else if w = 180 then 558
        else if w = 198 then 90 else 0 := by
  classical
  obtain ⟨_, hf₀, hf₁⟩ := ex3Fibers_eq_quadForm
  obtain ⟨_, _, hnwr, hdual, hplus, hev, hF0, hidx, hW_set, hW_nd, hW_dim, _⟩ :=
    twoBranch_gmmf_props (by decide) (by decide) 0 true (by decide) (by decide) hf₀ hf₁
  exact ⟨hnwr, hdual, hplus, hev, hF0, hidx, ⟨gmmfBotSubmodule 5, hW_set, hW_nd, hW_dim⟩,
    sevenVarPosCode_of_subspace ex3Bent rfl 0 2 (by decide) (gmmfBotSubmodule 5) hnwr hdual hev
      hF0 hW_set hW_nd hW_dim⟩

/-- Bivariate fiber family $f^{(z_0, z_1)} : \mathbb{F}_3^3 \to \mathbb{F}_3$ ($z \in
\mathbb{F}_3^2$) of type $(+)$ on the diagonal $\{(0, 0), (1, 1), (2, 2)\}$ and of type $(-)$ off
the diagonal. -/
def ex4Fibers (z : Fin 2 → ZMod 3) (x : Fin 3 → ZMod 3) : ZMod 3 :=
  if z 0 = 0 then
    if z 1 = 0 then 2 * x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + 2 else x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
  else if z 1 = 0 then 2 * x 0 ^ 2 + 2 * x 1 ^ 2 + x 2 ^ 2
  else if z 0 = z 1 then x 0 ^ 2 + 2 * x 1 ^ 2 + x 2 ^ 2 else 2 * x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2

/-- Seven-variable ternary GMMF bent function $F(x, y, z) = f^{(z)}(x) + z \cdot y$ built from
`ex4Fibers` ($m = 3, s = 2, j_0 = 2$). -/
def ex4Bent : ((Fin 3 → ZMod 3) × (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3)) → ZMod 3 :=
  pelenGMMF (dotBilin3 2) ex4Fibers

/-- One-dimensional diagonal subspace $\{y \in \mathbb{F}_3^2 \mid y_0 = y_1\} =
\{(0, 0), (1, 1), (2, 2)\}$ realizing $W^+(\text{`ex4Bent`})$. -/
def ex4DiagSubmodule : Submodule (ZMod 3) (Fin 2 → ZMod 3) where
  carrier := {y : Fin 2 → ZMod 3 | y 0 = y 1}
  add_mem' := fun {a b} ha hb ↦ by change a 0 + b 0 = a 1 + b 1; rw [ha, hb]
  zero_mem' := rfl
  smul_mem' := fun c {a} ha ↦ by change c * a 0 = c * a 1; rw [ha]

private def ex4Coeffs (z : Fin 2 → ZMod 3) : Fin 3 → ZMod 3 :=
  if z 0 = 0 then if z 1 = 0 then ![2, 1, 1] else ![1, 1, 1]
  else if z 1 = 0 then ![2, 2, 1] else if z 0 = z 1 then ![1, 2, 1] else ![2, 1, 2]

private def ex4Const (z : Fin 2 → ZMod 3) : ZMod 3 :=
  if z 0 = 0 ∧ z 1 = 0 then 2 else 0

private lemma ex4Fibers_eq_quadForm (z : Fin 2 → ZMod 3) :
    ex4Fibers z = (fun x ↦ quadForm (ex4Coeffs z) x + ex4Const z) ∧
      (∀ i, ex4Coeffs z i ≠ 0) ∧
      ternaryQuadSign (ex4Coeffs z) = if z 0 = z 1 then 1 else -1 := by
  have ht0 := zmod3_cases (z 0); have ht1 := zmod3_cases (z 1)
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  rcases ht0 with h0 | h0 | h0 <;> rcases ht1 with h1 | h1 | h1
  all_goals
    refine ⟨funext fun x ↦ ?_, ?_, ?_⟩
    · simp [ex4Fibers, ex4Coeffs, ex4Const, h0, h1, h10, h20, h12, h21, quadForm_def,
        Fin.sum_univ_three]
    · simp only [ex4Coeffs, h0, h1, h10, h20, h12, h21, ↓reduceIte]; decide
    · simp only [ex4Coeffs, h0, h1, h10, h20, h12, h21, ↓reduceIte]; decide

private lemma ex4DiagSubmodule_props :
    (ex4DiagSubmodule : Set (Fin 2 → ZMod 3)) = {![0, 0], ![1, 1], ![2, 2]} ∧
      IsNonDegenerateSubspace (dotBilin3 2) ex4DiagSubmodule ∧
      Module.finrank (ZMod 3) ex4DiagSubmodule = 1 := by
  have hsymm : (dotBilin3 2).IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
  refine ⟨?_, ?_, ?_⟩
  · ext y; constructor
    · intro hy; change y 0 = y 1 at hy
      rcases zmod3_cases (y 0) with h0 | h1 | h2
      · exact Or.inl (funext fun i ↦ by fin_cases i <;> [exact h0; exact hy.symm.trans h0])
      · exact Or.inr (Or.inl (funext fun i ↦ by fin_cases i <;> [exact h1; exact hy.symm.trans h1]))
      · exact Or.inr (Or.inr (funext fun i ↦ by fin_cases i <;> [exact h2; exact hy.symm.trans h2]))
    · rintro (rfl | rfl | rfl) <;> rfl
  · rw [isNonDegenerateSubspace_iff hsymm.isRefl]
    intro y hy hortho; change y 0 = y 1 at hy
    have hdot := hortho ![1, 1] rfl
    simp only [dotBilin3_apply, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, ← hy] at hdot
    have hy0 : y 0 = 0 := by
      rcases zmod3_cases (y 0) with h | h | h
      · exact h
      · rw [h] at hdot; exact absurd hdot (by decide)
      · rw [h] at hdot; exact absurd hdot (by decide)
    exact funext fun i ↦ by fin_cases i <;> [exact hy0; exact hy.symm.trans hy0]
  · let e : ZMod 3 ≃ₗ[ZMod 3] ex4DiagSubmodule :=
      { toFun := fun t ↦ ⟨fun _ ↦ t, rfl⟩, invFun := fun y ↦ y.1 0,
        left_inv := fun _ ↦ rfl,
        right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (funext fun i ↦ by
          fin_cases i
          · rfl
          · exact hy),
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [← e.finrank_eq, Module.finrank_self]

private lemma ex4_poly_coeffs (a b : ZMod 3) :
    (2 * a ^ 2 * b ^ 2 + a * b + 2 * b ^ 2 + 2 =
        if a = 0 ∧ b = 0 then 2 else if a = 0 then 1 else if b = 0 then 2
        else if a = b then 1 else 2) ∧
      (a ^ 2 * b ^ 2 + a ^ 2 + 2 * a * b + 1 =
        if a = 0 ∧ b = 0 then 1 else if a = 0 then 1 else if b = 0 then 2
        else if a = b then 2 else 1) ∧
      (2 * a ^ 2 * b ^ 2 + a * b + 1 =
        if a = 0 ∧ b = 0 then 1 else if a = 0 then 1 else if b = 0 then 1
        else if a = b then 1 else 2) ∧
      (2 * a ^ 2 * b ^ 2 + a ^ 2 + b ^ 2 + 2 = if a = 0 ∧ b = 0 then 2 else 0) := by
  fin_cases a <;> fin_cases b <;> decide

private lemma ex4_dual_coeffs (a b : ZMod 3) :
    (a ^ 2 * b ^ 2 + 2 * a * b + b ^ 2 + 1 =
        if a = 0 ∧ b = 0 then 1 else if a = 0 then 2 else if b = 0 then 1
        else if a = b then 2 else 1) ∧
      (2 * a ^ 2 * b ^ 2 + 2 * a ^ 2 + a * b + 2 =
        if a = 0 ∧ b = 0 then 2 else if a = 0 then 2 else if b = 0 then 1
        else if a = b then 1 else 2) ∧
      (a ^ 2 * b ^ 2 + 2 * a * b + 2 =
        if a = 0 ∧ b = 0 then 2 else if a = 0 then 2 else if b = 0 then 2
        else if a = b then 2 else 1) := by
  fin_cases a <;> fin_cases b <;> decide

/-- Fiber weak regularity, KSW types on and off the diagonal, closed-form polynomial identity for
`ex4Bent`, and repaired closed-form polynomial identity (`+ x 1 ^ 2 * y 0 * y 1`) for its dual. -/
theorem ex4Fibers_and_polynomials :
    let B₁ := dotBilin3 3
    let B := gmmfDotBilin 3 2
    (∀ z : Fin 2 → ZMod 3, IsWeaklyRegularBent B₁ (ex4Fibers z) ∧
      (z 0 = z 1 → IsBentTypePlus B₁ (ex4Fibers z)) ∧
      (z 0 ≠ z 1 → IsBentTypeMinus B₁ (ex4Fibers z))) ∧
    (∀ x y z, ex4Bent (x, y, z) =
      2 * x 0 ^ 2 * z 0 ^ 2 * z 1 ^ 2 + x 0 ^ 2 * z 0 * z 1 + 2 * x 0 ^ 2 * z 1 ^ 2 +
        2 * x 0 ^ 2 + x 1 ^ 2 * z 0 ^ 2 * z 1 ^ 2 + x 1 ^ 2 * z 0 ^ 2 +
        2 * x 1 ^ 2 * z 0 * z 1 + x 1 ^ 2 + 2 * x 2 ^ 2 * z 0 ^ 2 * z 1 ^ 2 +
        x 2 ^ 2 * z 0 * z 1 + x 2 ^ 2 + 2 * z 0 ^ 2 * z 1 ^ 2 + z 0 ^ 2 + z 1 ^ 2 +
        y 0 * z 0 + y 1 * z 1 + 2) ∧
    (∀ x y z, paryBentDual B ex4Bent (x, y, z) =
      x 0 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 0 ^ 2 * y 0 * y 1 + x 0 ^ 2 * y 1 ^ 2 + x 0 ^ 2 +
        2 * x 1 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 1 ^ 2 * y 0 ^ 2 + x 1 ^ 2 * y 0 * y 1 +
        2 * x 1 ^ 2 + x 2 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 2 ^ 2 * y 0 * y 1 +
        2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 2 ^ 2 + y 0 ^ 2 + 2 * y 0 * z 0 + y 1 ^ 2 +
        2 * y 1 * z 1 + 2) := by
  let B₁ := dotBilin3 3
  let B₂ := dotBilin3 2
  have hB₂_symm : B₂.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
  have hB₂_nd : B₂.Nondegenerate := nondegenerate_dotProductBilin 3 (Fin 2)
  have hfib (z : Fin 2 → ZMod 3) :
      IsWeaklyRegularBent B₁ (ex4Fibers z) ∧
        (∀ x, paryBentDual B₁ (ex4Fibers z) x = quadForm (-ex4Coeffs z) x + ex4Const z) ∧
        (z 0 = z 1 → IsBentTypePlus B₁ (ex4Fibers z)) ∧
        (z 0 ≠ z 1 → IsBentTypeMinus B₁ (ex4Fibers z)) := by
    obtain ⟨heq, hd, hsgn⟩ := ex4Fibers_eq_quadForm z
    obtain ⟨hwr, _, hdu, hp, hm⟩ := ternary_shifted_quadForm_props hd (ex4Const z)
    rw [heq]; exact ⟨hwr, hdu, fun h ↦ hp (by simpa [h] using hsgn),
      fun h ↦ hm (by simpa [h] using hsgn)⟩
  obtain ⟨_, _, hdualF⟩ :=
    pelenGMMF_bent_and_dual (B₁ := B₁) (B₂ := B₂) (by decide) hB₂_symm hB₂_nd
      (fun z ↦ (hfib z).1.1)
  refine ⟨fun z ↦ ⟨(hfib z).1, (hfib z).2.2.1, (hfib z).2.2.2⟩, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · change ex4Fibers z x + dotBilin3 2 z y = _
    simp only [dotBilin3_apply, dotProduct, Fin.sum_univ_two]
    obtain ⟨hc0, hc1, hc2, hc3⟩ := ex4_poly_coeffs (z 0) (z 1)
    have hpoly :
        2 * x 0 ^ 2 * z 0 ^ 2 * z 1 ^ 2 + x 0 ^ 2 * z 0 * z 1 + 2 * x 0 ^ 2 * z 1 ^ 2 +
            2 * x 0 ^ 2 + x 1 ^ 2 * z 0 ^ 2 * z 1 ^ 2 + x 1 ^ 2 * z 0 ^ 2 +
            2 * x 1 ^ 2 * z 0 * z 1 + x 1 ^ 2 + 2 * x 2 ^ 2 * z 0 ^ 2 * z 1 ^ 2 +
            x 2 ^ 2 * z 0 * z 1 + x 2 ^ 2 + 2 * z 0 ^ 2 * z 1 ^ 2 + z 0 ^ 2 + z 1 ^ 2 +
            y 0 * z 0 + y 1 * z 1 + 2 =
          (2 * z 0 ^ 2 * z 1 ^ 2 + z 0 * z 1 + 2 * z 1 ^ 2 + 2) * x 0 ^ 2 +
            (z 0 ^ 2 * z 1 ^ 2 + z 0 ^ 2 + 2 * z 0 * z 1 + 1) * x 1 ^ 2 +
            (2 * z 0 ^ 2 * z 1 ^ 2 + z 0 * z 1 + 1) * x 2 ^ 2 +
            (2 * z 0 ^ 2 * z 1 ^ 2 + z 0 ^ 2 + z 1 ^ 2 + 2) + (z 0 * y 0 + z 1 * y 1) := by
      ring
    rw [hpoly, hc0, hc1, hc2, hc3, ex4Fibers]
    by_cases hz0 : z 0 = 0
    · by_cases hz1 : z 1 = 0
      · simp [hz0, hz1]
      · simp [hz0, hz1]
    · by_cases hz1 : z 1 = 0
      · simp [hz0, hz1]
      · by_cases hz01 : z 0 = z 1 <;> simp [hz0, hz1, hz01]
  · change paryBentDual (gmmfDotBilin 3 2) (pelenGMMF B₂ ex4Fibers) (x, y, z) = _
    rw [hdualF x y z, (hfib y).2.1 x]
    simp only [B₂, dotBilin3_apply, dotProduct, Fin.sum_univ_two, quadForm_def, Fin.sum_univ_three,
      Pi.neg_apply, ex4Coeffs, ex4Const]
    obtain ⟨hc0, hc1, hc2⟩ := ex4_dual_coeffs (y 0) (y 1)
    obtain ⟨_, _, _, hc3⟩ := ex4_poly_coeffs (y 0) (y 1)
    have hpoly :
        x 0 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 0 ^ 2 * y 0 * y 1 + x 0 ^ 2 * y 1 ^ 2 + x 0 ^ 2 +
            2 * x 1 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 1 ^ 2 * y 0 ^ 2 + x 1 ^ 2 * y 0 * y 1 +
            2 * x 1 ^ 2 + x 2 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 2 ^ 2 * y 0 * y 1 +
            2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 2 ^ 2 + y 0 ^ 2 + 2 * y 0 * z 0 + y 1 ^ 2 +
            2 * y 1 * z 1 + 2 =
          (y 0 ^ 2 * y 1 ^ 2 + 2 * y 0 * y 1 + y 1 ^ 2 + 1) * x 0 ^ 2 +
            (2 * y 0 ^ 2 * y 1 ^ 2 + 2 * y 0 ^ 2 + y 0 * y 1 + 2) * x 1 ^ 2 +
            (y 0 ^ 2 * y 1 ^ 2 + 2 * y 0 * y 1 + 2) * x 2 ^ 2 +
            (2 * y 0 ^ 2 * y 1 ^ 2 + y 0 ^ 2 + y 1 ^ 2 + 2) - (y 0 * z 0 + y 1 * z 1) := by
      apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
    rw [hpoly, hc0, hc1, hc2, hc3]
    have hneg1 : (-1 : ZMod 3) = 2 := by decide
    have hneg2 : (-2 : ZMod 3) = 1 := by decide
    by_cases hy0 : y 0 = 0
    · by_cases hy1 : y 1 = 0
      · simp [hy0, hy1, hneg1, hneg2]
      · simp [hy0, hy1, hneg1]
    · by_cases hy1 : y 1 = 0
      · simp [hy0, hy1, hneg1, hneg2]
      · by_cases hy01 : y 0 = y 1 <;> simp [hy0, hy1, hy01, hneg1, hneg2]

/-- Explicit point witness showing that replacing $+ x_1^2 y_0 y_1$ by $+ 2 x_1^2 y_0 y_1$ in the
polynomial for `paryBentDual B ex4Bent` yields $2 \ne 1$ at $(x, y, z) = ((0, 1, 0), (1, 1), 0)$. -/
theorem ex4Bent_dual_printed_formula_ne :
    let B := gmmfDotBilin 3 2
    let x : Fin 3 → ZMod 3 := ![0, 1, 0]
    let y : Fin 2 → ZMod 3 := ![1, 1]
    let z : Fin 2 → ZMod 3 := 0
    paryBentDual B ex4Bent (x, y, z) = 1 ∧
      x 0 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 0 ^ 2 * y 0 * y 1 + x 0 ^ 2 * y 1 ^ 2 + x 0 ^ 2 +
        2 * x 1 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 1 ^ 2 * y 0 ^ 2 + 2 * x 1 ^ 2 * y 0 * y 1 +
        2 * x 1 ^ 2 + x 2 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 2 ^ 2 * y 0 * y 1 +
        2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 2 ^ 2 + y 0 ^ 2 + 2 * y 0 * z 0 + y 1 ^ 2 +
        2 * y 1 * z 1 + 2 = 2 ∧
      paryBentDual B ex4Bent (x, y, z) ≠
        x 0 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 0 ^ 2 * y 0 * y 1 + x 0 ^ 2 * y 1 ^ 2 + x 0 ^ 2 +
          2 * x 1 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 1 ^ 2 * y 0 ^ 2 + 2 * x 1 ^ 2 * y 0 * y 1 +
          2 * x 1 ^ 2 + x 2 ^ 2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 2 ^ 2 * y 0 * y 1 +
          2 * y 0 ^ 2 * y 1 ^ 2 + 2 * x 2 ^ 2 + y 0 ^ 2 + 2 * y 0 * z 0 + y 1 ^ 2 +
          2 * y 1 * z 1 + 2 := by
  dsimp only
  have hval : paryBentDual (gmmfDotBilin 3 2) ex4Bent (![0, 1, 0], ![1, 1], 0) = 1 := by
    rw [ex4Fibers_and_polynomials.2.2]; decide
  exact ⟨hval, by decide, by rw [hval]; decide⟩

/-- Non-weak regularity, dual-bentness, diagonal index set $W^+(\text{`ex4Bent`}) =
\{(0, 0), (1, 1), (2, 2)\}$, $6$-dimensional sign-set subspace $B_+(\text{`ex4Bent`})$,
and $[270, 6, 162]_3$ three-weight code parameters and weight distribution of
$\mathcal{C}_{C_1(\text{`ex4Bent`})}$. -/
theorem ex4Bent_and_code :
    let B₁ := dotBilin3 3
    let B := gmmfDotBilin 3 2
    let W : Submodule (ZMod 3) ((Fin 3 → ZMod 3) × (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3)) :=
      (⊤ : Submodule (ZMod 3) (Fin 3 → ZMod 3)).prod
        (ex4DiagSubmodule.prod (⊤ : Submodule (ZMod 3) (Fin 2 → ZMod 3)))
    let S := bentPosPreimage B ex4Bent 1
    let C := genericEvalCode B S
    IsNonWeaklyRegularBent B ex4Bent ∧ IsPAryDualBent B ex4Bent ∧ IsBentTypePlus B ex4Bent ∧
      (∀ v, ex4Bent v = ex4Bent (-v)) ∧ ex4Bent 0 = 2 ∧
      gmmfPosIndexSet B₁ ex4Fibers = {![0, 0], ![1, 1], ![2, 2]} ∧
      (W : Set _) = paryBentPosSet B ex4Bent ∧ IsNonDegenerateSubspace B W ∧
      Module.finrank (ZMod 3) W = 6 ∧
      Fintype.card (nonzeroSubset S) = 270 ∧ Module.finrank (ZMod 3) C = 6 ∧
      Set.hammingMinDist (C : Set (nonzeroSubset S → ZMod 3)) = 162 ∧ IsTWeightCode C 3 ∧
      ∀ w : ℕ, Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w =
        if w = 0 then 1 else if w = 162 then 80 else if w = 180 then 558
        else if w = 198 then 90 else 0 := by
  classical
  let B₁ := dotBilin3 3
  let B₂ := dotBilin3 2
  let W : Submodule (ZMod 3) ((Fin 3 → ZMod 3) × (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3)) :=
    (⊤ : Submodule (ZMod 3) (Fin 3 → ZMod 3)).prod
      (ex4DiagSubmodule.prod (⊤ : Submodule (ZMod 3) (Fin 2 → ZMod 3)))
  have hB₁_symm : B₁.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
  have hB₁_nd : B₁.Nondegenerate := nondegenerate_dotProductBilin 3 (Fin 3)
  have hB₂_symm : B₂.IsSymm := ⟨fun x y ↦ dotProduct_comm x y⟩
  have hB₂_nd : B₂.Nondegenerate := nondegenerate_dotProductBilin 3 (Fin 2)
  obtain ⟨hfib, _, _⟩ := ex4Fibers_and_polynomials
  obtain ⟨hdiag_set, hdiag_nd, hdiag_dim⟩ := ex4DiagSubmodule_props
  obtain ⟨hbentF, hsignF, _⟩ :=
    pelenGMMF_bent_and_dual (B₁ := B₁) (B₂ := B₂) (by decide) hB₂_symm hB₂_nd
      (fun z ↦ (hfib z).1.1)
  have hnwr : IsNonWeaklyRegularBent (gmmfDotBilin 3 2) ex4Bent := by
    rw [ex4Bent, gmmfDotBilin_def, pelenGMMF_nonWeaklyRegular_iff (B₁ := B₁) (B₂ := B₂) (by decide)
      hB₂_symm hB₂_nd (fun z ↦ (hfib z).1.1)]
    refine Or.inr ⟨![0, 0], ![0, 1], 0, 0, ?_⟩
    rw [((hfib ![0, 0]).2.1 rfl).2, ((hfib ![0, 1]).2.2 (by decide)).2]; decide
  have hdual := pelenGMMF_dualBent_of_weaklyRegular (B₁ := B₁) (B₂ := B₂) (by decide)
    hB₁_symm hB₁_nd hB₂_symm hB₂_nd (fun z ↦ (hfib z).1)
  have hplus : IsBentTypePlus (gmmfDotBilin 3 2) ex4Bent :=
    ⟨hbentF, (hsignF 0 0 0).trans ((hfib 0).2.1 rfl).2⟩
  have hev : ∀ v, ex4Bent v = ex4Bent (-v) := by
    refine (pelenGMMF_weaklyRegular_type_and_even (B₁ := B₁) (B₂ := B₂) (by decide) hB₂_symm
      hB₂_nd (fun z ↦ (hfib z).1)).2.2 (fun z x ↦ ?_) (fun z ↦ funext fun x ↦ ?_)
    · obtain ⟨heq, _, _⟩ := ex4Fibers_eq_quadForm z; rw [heq]; simp [quadForm_neg_arg]
    · simp only [ex4Fibers, Pi.neg_apply, neg_eq_zero, neg_inj]
  have hF0 : ex4Bent 0 = 2 := by
    change pelenGMMF B₂ ex4Fibers (0, 0, 0) = 2; simp [pelenGMMF_def, ex4Fibers]
  have hU_eq : (ex4DiagSubmodule : Set (Fin 2 → ZMod 3)) = gmmfPosIndexSet B₁ ex4Fibers := by
    ext z; rw [SetLike.mem_coe, mem_gmmfPosIndexSet_iff]
    change z 0 = z 1 ↔ IsBentTypePlus B₁ (ex4Fibers z)
    by_cases hz : z 0 = z 1
    · exact iff_of_true hz ((hfib z).2.1 hz)
    · refine iff_of_false hz fun hp ↦ ?_
      have hm := ((hfib z).2.2 hz).2; rw [hp.2] at hm; exact Bool.false_ne_true hm.symm
  obtain ⟨hW_set, hW_nd, hW_dim_raw⟩ :=
    pelenGMMF_posSet_submodule (B₁ := B₁) (B₂ := B₂) (by decide) hB₁_symm hB₁_nd hB₂_symm hB₂_nd
      (fun z ↦ (hfib z).1) hU_eq hdiag_nd
  have hW_dim : Module.finrank (ZMod 3) W = 6 := by
    rw [hW_dim_raw, Module.finrank_pi, Fintype.card_fin, hdiag_dim, Module.finrank_pi,
      Fintype.card_fin]
  exact ⟨hnwr, hdual, hplus, hev, hF0, hU_eq.symm.trans hdiag_set, hW_set, hW_nd, hW_dim,
    sevenVarPosCode_of_subspace ex4Bent rfl 2 1 (by decide) W hnwr hdual hev hF0 hW_set hW_nd
      hW_dim⟩

end OddSevenVarPosExamples

/-! ### Five- and Seven-Variable Odd-Dimension GMMF Bent Functions on $B_-(F)$ -/

section OddNegExamples

/-- Fiber family $f^{(z)} : \mathbb{F}_3^3 \to \mathbb{F}_3$ ($z \in \mathbb{F}_3^1$) with
$f^{(0)}(x) = x_0^2 + x_1^2 + x_2^2$ and $f^{(1)}(x) = f^{(2)}(x) = x_0^2 + 2x_1^2 + x_2^2$. -/
def ex6Fibers (z : Fin 1 → ZMod 3) (x : Fin 3 → ZMod 3) : ZMod 3 :=
  if z = 0 then x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 else x 0 ^ 2 + 2 * x 1 ^ 2 + x 2 ^ 2

/-- Five-variable ternary GMMF bent function $F(x, y, z) = f^{(z)}(x) + z \cdot y$ built from
`ex6Fibers` ($m = 3, s = 1, j_0 = 0$). -/
def ex6Bent : ((Fin 3 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) → ZMod 3 :=
  pelenGMMF (dotBilin3 1) ex6Fibers

private lemma ex6Fibers_eq_quadForm :
    (∀ z x, ex6Fibers z x =
      if z = 0 then quadForm ![1, 1, 1] x + 0 else quadForm ![1, 2, 1] x) ∧
    ex6Fibers 0 = (fun x ↦ quadForm ![1, 1, 1] x + 0) ∧
    ∀ z : Fin 1 → ZMod 3, z ≠ 0 → ex6Fibers z = quadForm ![1, 2, 1] :=
  ⟨fun z x ↦ by split_ifs <;> simp [ex6Fibers, quadForm_def, Fin.sum_univ_three, *],
   funext fun x ↦ by simp [ex6Fibers, quadForm_def, Fin.sum_univ_three],
   fun z hz ↦ funext fun x ↦ by simp [ex6Fibers, hz, quadForm_def, Fin.sum_univ_three]⟩

/-- Fiber weak regularity, KSW types and duals, Lagrange interpolation, and closed-form polynomial
identities for `ex6Bent` and its KSW dual. -/
theorem ex6Fibers_and_polynomials :
    let B₁ := dotBilin3 3
    let B := gmmfDotBilin 3 1
    (IsWeaklyRegularBent B₁ (ex6Fibers 0) ∧ IsBentTypeMinus B₁ (ex6Fibers 0) ∧
      ∀ x, paryBentDual B₁ (ex6Fibers 0) x = 2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2) ∧
    (∀ z, z ≠ 0 → IsWeaklyRegularBent B₁ (ex6Fibers z) ∧ IsBentTypePlus B₁ (ex6Fibers z) ∧
      ∀ x, paryBentDual B₁ (ex6Fibers z) x = 2 * x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2) ∧
    (∀ x y z, ex6Bent (x, y, z) =
      -(ex6Fibers 0 x * (z 0 - 1) * (z 0 - 2) +
        (ex6Fibers ![1] x + y 0) * z 0 * (z 0 - 2) +
        (ex6Fibers ![2] x + 2 * y 0) * z 0 * (z 0 - 1))) ∧
    (∀ x y z, ex6Bent (x, y, z) = x 1 ^ 2 * z 0 ^ 2 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + y 0 * z 0) ∧
    (∀ x y z, paryBentDual B ex6Bent (x, y, z) =
      2 * x 1 ^ 2 * y 0 ^ 2 + 2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * y 0 * z 0) := by
  obtain ⟨hdef, hf₀, hf₁⟩ := ex6Fibers_eq_quadForm
  obtain ⟨⟨hwr0, hm0, hdu0⟩, hfib1, _, _, _, _, _, _, _, _, _, hdualF⟩ :=
    twoBranch_gmmf_props (by decide) (by decide) 0 false (by decide) (by decide) hf₀ hf₁
  have hdu0' (x : Fin 3 → ZMod 3) :
      paryBentDual (dotBilin3 3) (ex6Fibers 0) x = 2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 := by
    rw [hdu0 x, quadForm_def, Fin.sum_univ_three]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, one_mul, Matrix.cons_val_one, Matrix.cons_val, add_zero]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
  have hdu1' (z : Fin 1 → ZMod 3) (hz : z ≠ 0) (x : Fin 3 → ZMod 3) :
      paryBentDual (dotBilin3 3) (ex6Fibers z) x = 2 * x 0 ^ 2 + x 1 ^ 2 + 2 * x 2 ^ 2 := by
    rw [(hfib1 z hz).2.2 x, quadForm_def, Fin.sum_univ_three]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, one_mul, Matrix.cons_val_one, Matrix.cons_val]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
  refine ⟨⟨hwr0, hm0, hdu0'⟩, fun z hz ↦ ⟨(hfib1 z hz).1, (hfib1 z hz).2.1, hdu1' z hz⟩,
    twoBranch_lagrange ex6Fibers, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [ex6Bent, twoBranch_poly_eval _ _ 0 hdef, quadForm_def, quadForm_def, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
      one_mul, Matrix.cons_val_one, Matrix.cons_val, add_zero]
    apply zmod3_poly_eq; ring_nf
  · rw [ex6Bent, twoBranch_dual_eval _ _ 0 hdu0 (fun z hz ↦ (hfib1 z hz).2.2) hdualF,
      quadForm_def, quadForm_def, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, one_mul, Matrix.cons_val_one, Matrix.cons_val, add_zero]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]

/-- Verification of `ConditionOddNeg` ($j_0 = 0, r = 4$) and $[36, 4, 18]_3$ three-weight code
parameters and weight distribution of $\mathcal{C}_{D_1(\text{`ex6Bent`})}$. -/
theorem ex6Bent_and_code :
    let B₁ := dotBilin3 3
    let B := gmmfDotBilin 3 1
    let S := bentNegPreimage B ex6Bent 1
    let C := genericEvalCode B S
    IsBentTypeMinus B ex6Bent ∧ gmmfNegIndexSet B₁ ex6Fibers = {0} ∧
      (∃ W : Submodule (ZMod 3) ((Fin 3 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)),
        ConditionOddNeg B ex6Bent W ∧ Module.finrank (ZMod 3) W = 4) ∧
      Fintype.card (nonzeroSubset S) = 36 ∧ Module.finrank (ZMod 3) C = 4 ∧
      Set.hammingMinDist (C : Set (nonzeroSubset S → ZMod 3)) = 18 ∧ IsTWeightCode C 3 ∧
      ∀ w : ℕ, Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w =
        if w = 0 then 1 else if w = 18 then 8 else if w = 24 then 60
        else if w = 30 then 12 else 0 := by
  classical
  obtain ⟨_, hf₀, hf₁⟩ := ex6Fibers_eq_quadForm
  obtain ⟨_, _, hnwr, hdual, hminus, hev, hF0, hidx, hW_set, hW_nd, hW_dim, _⟩ :=
    twoBranch_gmmf_props (by decide) (by decide) 0 false (by decide) (by decide) hf₀ hf₁
  obtain ⟨hB_symm, hB_nd, hdimV⟩ := gmmf_space_props 3 1
  have hn_odd : Odd (Module.finrank (ZMod 3)
      ((Fin 3 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3))) := by rw [hdimV]; decide
  change ex6Bent 0 = 0 at hF0
  have hcond : ConditionOddNeg (gmmfDotBilin 3 1) ex6Bent (gmmfBotSubmodule 3) :=
    ⟨hn_odd, hnwr, hdual, hF0, hev, hW_set, hW_nd, by rw [hdimV, hW_dim]; decide⟩
  have hr_strict : (Module.finrank (ZMod 3)
      ((Fin 3 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) + 3) / 2 ≤
      Module.finrank (ZMod 3) (gmmfBotSubmodule 3) := by rw [hdimV, hW_dim]
  have hwd := negSubspaceCode_odd_weights_and_distribution hB_symm hB_nd hcond
  have htw := negSubspaceCode_odd_threeWeight_zero hB_symm hB_nd hcond hr_strict
  dsimp only at hwd htw ⊢; rw [zero_add, hdimV] at hwd; rw [hW_dim] at hwd htw
  obtain ⟨hlen, hdimC, _, _, _, hE0, hEw1, hEw2, hEw3, hother⟩ := hwd
  obtain ⟨htwt, hmindist⟩ := htw
  rw [show 3 ^ (3 + 1 - 1) + 3 ^ ((3 + 2 * 1 - 1) / 2) = 36 by norm_num] at hlen
  rw [show 2 * 3 ^ (3 + 1 - 2) = 18 by norm_num] at hmindist
  rw [show 3 ^ (2 * (3 + 1) - (3 + 2 * 1) - 1) - 1 = 8 by norm_num,
    show 2 * 3 ^ (3 + 1 - 2) = 18 by norm_num] at hEw1
  rw [show 3 ^ (3 + 1) - 2 * 3 ^ (2 * (3 + 1) - (3 + 2 * 1) - 1) -
      3 ^ (3 + 1 - (3 + 2 * 1 + 1) / 2) = 60 by norm_num,
    show 2 * (3 ^ (3 + 1 - 2) + 3 ^ ((3 + 2 * 1 - 3) / 2)) = 24 by norm_num] at hEw2
  rw [show 3 ^ (2 * (3 + 1) - (3 + 2 * 1) - 1) + 3 ^ (3 + 1 - (3 + 2 * 1 + 1) / 2) = 12 by
      norm_num,
    show 2 * (3 ^ (3 + 1 - 2) + 2 * 3 ^ ((3 + 2 * 1 - 3) / 2)) = 30 by norm_num] at hEw3
  rw [show 2 * 3 ^ (3 + 1 - 2) = 18 by norm_num,
    show 2 * (3 ^ (3 + 1 - 2) + 3 ^ ((3 + 2 * 1 - 3) / 2)) = 24 by norm_num,
    show 2 * (3 ^ (3 + 1 - 2) + 2 * 3 ^ ((3 + 2 * 1 - 3) / 2)) = 30 by norm_num] at hother
  refine ⟨hminus, hidx, ⟨gmmfBotSubmodule 3, hcond, hW_dim⟩, hlen, hdimC, hmindist, htwt,
    fun w ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | h0
  · exact hE0
  · rcases eq_or_ne w 18 with rfl | h18
    · exact hEw1
    · rcases eq_or_ne w 24 with rfl | h24
      · exact hEw2
      · rcases eq_or_ne w 30 with rfl | h30
        · exact hEw3
        · simp only [h0, ↓reduceIte, h18, h24, h30]
          exact hother w h0 h18 h24 h30

/-- Fiber family $f^{(z)} : \mathbb{F}_3^5 \to \mathbb{F}_3$ ($z \in \mathbb{F}_3^1$) with
$f^{(0)}(x) = 2x_0^2 + x_1^2 + x_2^2 + x_3^2 + x_4^2 + 2$ and
$f^{(1)}(x) = f^{(2)}(x) = x_0^2 + x_1^2 + x_2^2 + x_3^2 + x_4^2$. -/
def ex7Fibers (z : Fin 1 → ZMod 3) (x : Fin 5 → ZMod 3) : ZMod 3 :=
  if z = 0 then 2 * x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + 2
  else x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2

/-- Seven-variable ternary GMMF bent function $F(x, y, z) = f^{(z)}(x) + z \cdot y$ built from
`ex7Fibers` ($m = 5, s = 1, j_0 = 2$). -/
def ex7Bent : ((Fin 5 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) → ZMod 3 :=
  pelenGMMF (dotBilin3 1) ex7Fibers

private lemma ex7Fibers_eq_quadForm :
    (∀ z x, ex7Fibers z x =
      if z = 0 then quadForm ![2, 1, 1, 1, 1] x + 2 else quadForm ![1, 1, 1, 1, 1] x) ∧
    ex7Fibers 0 = (fun x ↦ quadForm ![2, 1, 1, 1, 1] x + 2) ∧
    ∀ z : Fin 1 → ZMod 3, z ≠ 0 → ex7Fibers z = quadForm ![1, 1, 1, 1, 1] :=
  ⟨fun z x ↦ by split_ifs <;> simp [ex7Fibers, quadForm_def, Fin.sum_univ_five, *],
   funext fun x ↦ by simp [ex7Fibers, quadForm_def, Fin.sum_univ_five],
   fun z hz ↦ funext fun x ↦ by simp [ex7Fibers, hz, quadForm_def, Fin.sum_univ_five]⟩

/-- Fiber weak regularity, KSW types and duals, Lagrange interpolation, closed-form polynomial
identity for `ex7Bent`, and repaired closed-form polynomial identity (`+ y 0 ^ 2 + 2`) for its KSW
dual. -/
theorem ex7Fibers_and_polynomials :
    let B₁ := dotBilin3 5
    let B := gmmfDotBilin 5 1
    (IsWeaklyRegularBent B₁ (ex7Fibers 0) ∧ IsBentTypeMinus B₁ (ex7Fibers 0) ∧
      ∀ x, paryBentDual B₁ (ex7Fibers 0) x =
        x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * x 4 ^ 2 + 2) ∧
    (∀ z, z ≠ 0 → IsWeaklyRegularBent B₁ (ex7Fibers z) ∧ IsBentTypePlus B₁ (ex7Fibers z) ∧
      ∀ x, paryBentDual B₁ (ex7Fibers z) x =
        2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * x 4 ^ 2) ∧
    (∀ x y z, ex7Bent (x, y, z) =
      -(ex7Fibers 0 x * (z 0 - 1) * (z 0 - 2) +
        (ex7Fibers ![1] x + y 0) * z 0 * (z 0 - 2) +
        (ex7Fibers ![2] x + 2 * y 0) * z 0 * (z 0 - 1))) ∧
    (∀ x y z, ex7Bent (x, y, z) =
      2 * x 0 ^ 2 * z 0 ^ 2 + 2 * x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + z 0 ^ 2 +
        x 4 ^ 2 + y 0 * z 0 + 2) ∧
    (∀ x y z, paryBentDual B ex7Bent (x, y, z) =
      x 0 ^ 2 * y 0 ^ 2 + x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + y 0 ^ 2 +
        2 * x 4 ^ 2 + 2 * y 0 * z 0 + 2) := by
  obtain ⟨hdef, hf₀, hf₁⟩ := ex7Fibers_eq_quadForm
  obtain ⟨⟨hwr0, hm0, hdu0⟩, hfib1, _, _, _, _, _, _, _, _, _, hdualF⟩ :=
    twoBranch_gmmf_props (by decide) (by decide) 2 false (by decide) (by decide) hf₀ hf₁
  have hdu0' (x : Fin 5 → ZMod 3) :
      paryBentDual (dotBilin3 5) (ex7Fibers 0) x =
        x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * x 4 ^ 2 + 2 := by
    rw [hdu0 x, quadForm_def, Fin.sum_univ_five]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, Matrix.cons_val_one, one_mul, Matrix.cons_val, add_left_inj]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
  have hdu1' (z : Fin 1 → ZMod 3) (hz : z ≠ 0) (x : Fin 5 → ZMod 3) :
      paryBentDual (dotBilin3 5) (ex7Fibers z) x =
        2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * x 4 ^ 2 := by
    rw [(hfib1 z hz).2.2 x, quadForm_def, Fin.sum_univ_five]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, one_mul, Matrix.cons_val_one, Matrix.cons_val]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
  refine ⟨⟨hwr0, hm0, hdu0'⟩, fun z hz ↦ ⟨(hfib1 z hz).1, (hfib1 z hz).2.1, hdu1' z hz⟩,
    twoBranch_lagrange ex7Fibers, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [ex7Bent, twoBranch_poly_eval _ _ 2 hdef, quadForm_def, quadForm_def, Fin.sum_univ_five,
      Fin.sum_univ_five]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, one_mul, Matrix.cons_val]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]
  · rw [ex7Bent, twoBranch_dual_eval _ _ 2 hdu0 (fun z hz ↦ (hfib1 z hz).2.2) hdualF,
      quadForm_def, quadForm_def, Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Pi.neg_apply,
      Matrix.cons_val_zero, neg_mul, Matrix.cons_val_one, one_mul, Matrix.cons_val]
    apply zmod3_poly_eq; ring_nf; simp [show (3 : ZMod 3) = 0 by decide]

/-- Explicit point witness showing that replacing $+ y_0^2 + 2$ by $+ 2 y_0^2 + 2$ in the
polynomial for `paryBentDual B ex7Bent` yields $1 \ne 0$ at $(x, y, z) = (0, (1), 0)$. -/
theorem ex7Bent_dual_printed_formula_ne :
    let B := gmmfDotBilin 5 1
    let x : Fin 5 → ZMod 3 := 0
    let y : Fin 1 → ZMod 3 := ![1]
    let z : Fin 1 → ZMod 3 := 0
    paryBentDual B ex7Bent (x, y, z) = 0 ∧
      x 0 ^ 2 * y 0 ^ 2 + x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * y 0 ^ 2 +
        2 * x 4 ^ 2 + 2 * y 0 * z 0 + 2 = 1 ∧
      paryBentDual B ex7Bent (x, y, z) ≠
        x 0 ^ 2 * y 0 ^ 2 + x 0 ^ 2 + 2 * x 1 ^ 2 + 2 * x 2 ^ 2 + 2 * x 3 ^ 2 + 2 * y 0 ^ 2 +
          2 * x 4 ^ 2 + 2 * y 0 * z 0 + 2 := by
  dsimp only
  have hval : paryBentDual (gmmfDotBilin 5 1) ex7Bent (0, ![1], 0) = 0 := by
    rw [ex7Fibers_and_polynomials.2.2.2.2]; decide
  exact ⟨hval, by decide, by rw [hval]; decide⟩

/-- Verification of `ConditionOddNegGen` with $j_0 = 2, r = 6$ and $[270, 6, 162]_3$ three-weight
code parameters and weight distribution of $\mathcal{C}_{D_0(\text{`ex7Bent`})}$. -/
theorem ex7Bent_and_code :
    let B₁ := dotBilin3 5
    let B := gmmfDotBilin 5 1
    let S := bentNegPreimage B ex7Bent 0
    let C := genericEvalCode B S
    IsBentTypeMinus B ex7Bent ∧ gmmfNegIndexSet B₁ ex7Fibers = {0} ∧
      (∃ W : Submodule (ZMod 3) ((Fin 5 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)),
        ConditionOddNegGen B ex7Bent W 2 ∧ Module.finrank (ZMod 3) W = 6) ∧
      Fintype.card (nonzeroSubset S) = 270 ∧ Module.finrank (ZMod 3) C = 6 ∧
      Set.hammingMinDist (C : Set (nonzeroSubset S → ZMod 3)) = 162 ∧ IsTWeightCode C 3 ∧
      ∀ w : ℕ,
        Set.weightDistribution (C : Set (nonzeroSubset S → ZMod 3)) w =
          if w = 0 then 1 else if w = 162 then 80 else if w = 180 then 558
          else if w = 198 then 90 else 0 := by
  classical
  obtain ⟨_, hf₀, hf₁⟩ := ex7Fibers_eq_quadForm
  obtain ⟨_, _, hnwr, hdual, hminus, hev, hF0, hidx, hW_set, hW_nd, hW_dim, _⟩ :=
    twoBranch_gmmf_props (by decide) (by decide) 2 false (by decide) (by decide) hf₀ hf₁
  obtain ⟨hB_symm, hB_nd, hdimV⟩ := gmmf_space_props 5 1
  have hn_odd : Odd (Module.finrank (ZMod 3)
      ((Fin 5 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3))) := by rw [hdimV]; decide
  change ex7Bent 0 = 2 at hF0
  have hcond : ConditionOddNegGen (gmmfDotBilin 5 1) ex7Bent (gmmfBotSubmodule 5) 2 :=
    ⟨hn_odd, hnwr, hdual, hF0, hev, hW_set, hW_nd, by rw [hdimV, hW_dim]; decide⟩
  have hr_strict : (Module.finrank (ZMod 3)
      ((Fin 5 → ZMod 3) × (Fin 1 → ZMod 3) × (Fin 1 → ZMod 3)) + 3) / 2 ≤
      Module.finrank (ZMod 3) (gmmfBotSubmodule 5) := by rw [hdimV]; rw [hW_dim]; decide
  have hwd := negSubspaceCode_odd_weights_and_distribution hB_symm hB_nd hcond
  have htw := negSubspaceCode_odd_threeWeight hB_symm hB_nd hcond hr_strict
  dsimp only at hwd htw ⊢
  rw [show (2 : ZMod 3) + 1 = 0 by decide, hdimV] at hwd
  rw [show (2 : ZMod 3) + 1 = 0 by decide] at htw
  rw [hW_dim] at hwd htw
  obtain ⟨hlen, hdimC, _, _, _, hE0, hEw1, hEw2, hEw3, hother⟩ := hwd
  obtain ⟨htwt, hmindist⟩ := htw
  rw [show 3 ^ (5 + 1 - 1) + 3 ^ ((5 + 2 * 1 - 1) / 2) = 270 by norm_num] at hlen
  rw [show 2 * 3 ^ (5 + 1 - 2) = 162 by norm_num] at hmindist
  rw [show 3 ^ (2 * (5 + 1) - (5 + 2 * 1) - 1) - 1 = 80 by norm_num,
    show 2 * 3 ^ (5 + 1 - 2) = 162 by norm_num] at hEw1
  rw [show 3 ^ (5 + 1) - 2 * 3 ^ (2 * (5 + 1) - (5 + 2 * 1) - 1) -
      3 ^ (5 + 1 - (5 + 2 * 1 + 1) / 2) = 558 by norm_num,
    show 2 * (3 ^ (5 + 1 - 2) + 3 ^ ((5 + 2 * 1 - 3) / 2)) = 180 by norm_num] at hEw2
  rw [show 3 ^ (2 * (5 + 1) - (5 + 2 * 1) - 1) + 3 ^ (5 + 1 - (5 + 2 * 1 + 1) / 2) = 90 by
      norm_num,
    show 2 * (3 ^ (5 + 1 - 2) + 2 * 3 ^ ((5 + 2 * 1 - 3) / 2)) = 198 by norm_num] at hEw3
  rw [show 2 * 3 ^ (5 + 1 - 2) = 162 by norm_num,
    show 2 * (3 ^ (5 + 1 - 2) + 3 ^ ((5 + 2 * 1 - 3) / 2)) = 180 by norm_num,
    show 2 * (3 ^ (5 + 1 - 2) + 2 * 3 ^ ((5 + 2 * 1 - 3) / 2)) = 198 by norm_num] at hother
  refine ⟨hminus, hidx, ⟨gmmfBotSubmodule 5, hcond, hW_dim⟩, hlen, hdimC, hmindist, htwt,
    fun w ↦ ?_⟩
  rcases eq_or_ne w 0 with rfl | h0
  · exact hE0
  · rcases eq_or_ne w 162 with rfl | h162
    · exact hEw1
    · rcases eq_or_ne w 180 with rfl | h180
      · exact hEw2
      · rcases eq_or_ne w 198 with rfl | h198
        · exact hEw3
        · simp only [h0, ↓reduceIte, h162, h180, h198]
          exact hother w h0 h162 h180 h198

end OddNegExamples

end Papers.arxiv_2201_07113
