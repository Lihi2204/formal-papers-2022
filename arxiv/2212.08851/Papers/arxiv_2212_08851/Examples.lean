module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Cabada, Nikolay D. Dimitrov, and
   Jagan Mohan Jonnalagadda, "Green's Functions and Existence of Solutions of Nonlinear Fractional
   Implicit Difference Equations with Dirichlet Boundary Conditions", arXiv:2212.08851 (v1),
   https://arxiv.org/abs/2212.08851. Original paper copyright (c) 2022 Alberto Cabada, Nikolay D.
   Dimitrov, and Jagan Mohan Jonnalagadda, licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_08851.NonlinearDirichlet
public import Papers.arxiv_2212_08851.KernelRecurrence

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Worked Nonlinear Dirichlet Examples (Section 4)

This module formalizes Section 4 of Cabada, Dimitrov, and Jonnalagadda (`arXiv:2212.08851v1`,
`main.tex`) under standard Lean axioms, establishing exact discrete
Mittag-Leffler evaluations, Green's function nonnegativity and row-sum norm constants, and
existence of nontrivial solutions for both nonlinear Dirichlet examples at `a = 0`, `b = 5`,
`υ = 3 / 2`, `μ = 1 / 2`, and `α = 1 / 2`:

1. **Exact kernel evaluations**: values of `e_{1, 3 / 2}(1 / 2, n)` for `n < 8` (in particular
   `e_{1, 3 / 2}(1 / 2, 7) = 370345 / 1024 ≠ 0`), pointwise nonnegativity of `G(t, s)` on
   `[-1 / 2, 15 / 2]_{ℕ_{-1 / 2}} × [1 / 2, 13 / 2]_{ℕ_{1 / 2}}`, exact threshold constant
   `d = 2370208 / 9820953` (`1 / 6 < d` and `0.241341 < d < 0.241342`), and weighted row sum
   `M₂ = 78289167 / 4740416`.
2. **Example 1 (`exists_example1_nontrivial_sol`)**: application of Theorem `\ref{KZ 1}`
   (`exists_nonlinearImplicitDirichletSol_of_tendsto_div`) with asymptotic slope `m = 1 / 6`.
3. **Example 2 (`exists_example2_nontrivial_sol`, `exists_example2_nontrivial_sol_norm_le`)**:
   existence of a nontrivial solution via Corollary `\ref{Cor-1}`
   (`exists_nonlinearImplicitDirichletSol_of_tendsto_div_atTop`) together with the explicit
   Theorem `\ref{LS 1}` a priori bound `‖y‖ ≤ 74395.4` (`743954 / 10`).

## Main declarations

* `example1NonlinearRHS`, `example1NonlinearRHS_def`, `example2NonlinearRHS`,
  `example2NonlinearRHS_def`: the nonlinearities from Section 4 Examples 1 and 2.
* `discreteDeltaML_example_denom_ne_zero`, `implicitDirichletGreen_example_nonneg`,
  `implicitDirichletBoundConst_example_eq`, `implicitDirichletBoundConst_example_bounds`,
  `example2_weightedRowSum_eq`: exact kernel and norm evaluations on the Section 4 grid.
* `exists_example1_nontrivial_sol`: Section 4 Example 1.
* `exists_example2_nontrivial_sol`, `exists_example2_nontrivial_sol_norm_le`: Section 4 Example 2
  and its a priori norm estimate.

## Source correspondence

* `main.tex` (`arXiv:2212.08851v1`):
  - Section 4, Example 1 (`\eqref{Greens}`): `example1NonlinearRHS`, `example1NonlinearRHS_def`,
    `discreteDeltaML_example_denom_ne_zero`, `implicitDirichletGreen_example_nonneg`,
    `implicitDirichletBoundConst_example_eq`, `implicitDirichletBoundConst_example_bounds`,
    `exists_example1_nontrivial_sol`.
  - Section 4, Example 2: `example2NonlinearRHS`, `example2NonlinearRHS_def`,
    `example2_weightedRowSum_eq`, `exists_example2_nontrivial_sol`,
    `exists_example2_nontrivial_sol_norm_le`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2212_08851

open DiscreteFractional

section WorkedExamples

open Filter Topology

/-- Asymptotically linear test nonlinearity
`f₁(s, r) = r / (3π) |arctan(s² (r + 1)³)| + exp(s²) √|r + 1|`. -/
noncomputable def example1NonlinearRHS (s r : ℝ) : ℝ :=
  r / (3 * Real.pi) * |Real.arctan (s ^ 2 * (r + 1) ^ 3)| + Real.exp (s ^ 2) * √|r + 1|

/-- Pointwise evaluation identity for `example1NonlinearRHS`. -/
theorem example1NonlinearRHS_def (s r : ℝ) :
    example1NonlinearRHS s r =
      r / (3 * Real.pi) * |Real.arctan (s ^ 2 * (r + 1) ^ 3)| + Real.exp (s ^ 2) * √|r + 1| := by
  rfl

/-- Sublinear fractional-power test nonlinearity `f₂(s, r) = s (|r|³ + s)^{1 / 4}`. -/
noncomputable def example2NonlinearRHS (s r : ℝ) : ℝ :=
  s * (|r| ^ 3 + s) ^ ((1 : ℝ) / 4)

/-- Pointwise evaluation identity for `example2NonlinearRHS`. -/
theorem example2NonlinearRHS_def (s r : ℝ) :
    example2NonlinearRHS s r = s * (|r| ^ 3 + s) ^ ((1 : ℝ) / 4) := by
  rfl

private def mcRat (x : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => mcRat x k * (x + (k : ℚ)) / ((k + 1 : ℕ) : ℚ)

private def sumRange {α : Type*} [Zero α] [Add α] : ℕ → (ℕ → α) → α
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

private def mlExVal : ℕ → ℚ
  | 0 => 2
  | 1 => 5
  | 2 => 43 / 4
  | 3 => 177 / 8
  | 4 => 2867 / 64
  | 5 => 11531 / 128
  | 6 => 92479 / 512
  | 7 => 370345 / 1024
  | _ => 0

private def eInt : ℕ → ℤ
  | 0 => 2048
  | 1 => 5120
  | 2 => 11008
  | 3 => 22656
  | 4 => 45872
  | 5 => 92248
  | 6 => 184958
  | 7 => 370345
  | _ => 0

private def gInt (i j : ℕ) : ℤ :=
  if i = 0 then 0
  else if j + 1 ≤ i then
    eInt (i - 1) * eInt (6 - j) - (if j + 2 ≤ i then 370345 * eInt (i - j - 2) else 0)
  else
    eInt (i - 1) * eInt (6 - j)

private lemma sumRange_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    sumRange n f = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp [sumRange]
  | succ k ih => rw [sumRange, Finset.sum_range_succ, ih]

private lemma multichoose_ratCast (x : ℚ) (k : ℕ) :
    Ring.multichoose (x : ℝ) k = (mcRat x k : ℝ) := by
  induction k with
  | zero => simp [mcRat]
  | succ m ih =>
    have h0 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (x : ℝ) m
    have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (x : ℝ) (m + 1)
    rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h0 h1
    rw [ascPochhammer_succ_eval, ← h0, Nat.factorial_succ, Nat.cast_mul] at h1
    have hfac : (m.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos m)).ne'
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmul : ((m + 1 : ℕ) : ℝ) * Ring.multichoose (x : ℝ) (m + 1) =
        Ring.multichoose (x : ℝ) m * ((x : ℝ) + (m : ℝ)) := by
      apply mul_left_cancel₀ hfac
      linear_combination h1
    have hstep : Ring.multichoose (x : ℝ) (m + 1) =
        Ring.multichoose (x : ℝ) m * ((x : ℝ) + (m : ℝ)) / ((m + 1 : ℕ) : ℝ) :=
      eq_div_of_mul_eq hm1 (by linarith)
    rw [hstep, ih, mcRat]
    push_cast
    rfl

private lemma mlExVal_rec : ∀ n : Fin 7,
    mlExVal (n.1 + 1) = -2 * sumRange (n.1 + 1) fun j ↦
      (mcRat (-3 / 2) (j + 1) - (1 / 2 : ℚ) * mcRat (-1 / 2) (j + 1)) * mlExVal (n.1 - j) := by
  intro n
  fin_cases n <;> norm_num [mlExVal, mcRat, sumRange]

private lemma mlExVal_eq_eInt : ∀ n : Fin 8, mlExVal n.1 = (eInt n.1 : ℚ) / 1024 := by
  intro n
  fin_cases n <;> norm_num [mlExVal, eInt]

private lemma gInt_nonneg : ∀ (i : Fin 9) (j : Fin 7), 0 ≤ gInt i.1 j.1 := by decide

private lemma gInt_row1_le : ∀ i : Fin 9,
    sumRange 7 (fun j ↦ gInt i.1 j) ≤ sumRange 7 (fun j ↦ gInt 5 j) := by
  decide

private lemma gInt_row2_le : ∀ i : Fin 9,
    sumRange 7 (fun j ↦ (1 + 2 * (j : ℤ)) * gInt i.1 j) ≤
      sumRange 7 (fun j ↦ (1 + 2 * (j : ℤ)) * gInt 6 j) := by
  decide

private lemma discreteDeltaML_example_lt_eight :
    ∀ n : ℕ, n < 8 →
      Real.discreteDeltaML (3 / 2 - 1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 2 : ℝ) (n : ℝ) =
        (mlExVal n : ℝ) := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero =>
      rw [Nat.cast_zero, Real.discreteDeltaML_at_zero (by norm_num) (by norm_num) (by norm_num),
        mlExVal]
      norm_num
    | succ k =>
      have hrec := discreteDeltaML_succ_eq (υ := (3 / 2 : ℝ)) (μ := (1 / 2 : ℝ))
        (lam := (1 / 2 : ℝ)) (by norm_num) (by norm_num) (by norm_num) k
      have hsum : (∑ j ∈ Finset.range (k + 1),
          (Ring.multichoose (-(3 / 2 : ℝ)) (j + 1) -
              (1 / 2 : ℝ) * Ring.multichoose (-(1 / 2 : ℝ)) (j + 1)) *
            Real.discreteDeltaML (3 / 2 - 1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 2 : ℝ)
              ((k - j : ℕ) : ℝ)) =
          ((sumRange (k + 1) fun j ↦
            (mcRat (-3 / 2) (j + 1) - (1 / 2 : ℚ) * mcRat (-1 / 2) (j + 1)) *
              mlExVal (k - j) : ℚ) : ℝ) := by
        rw [sumRange_eq_sum_range, Rat.cast_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjlt : j < k + 1 := Finset.mem_range.mp hj
        rw [ih (k - j) (by omega) (by omega),
          show -(3 / 2 : ℝ) = ((-3 / 2 : ℚ) : ℝ) by norm_num,
          show -(1 / 2 : ℝ) = ((-1 / 2 : ℚ) : ℝ) by norm_num,
          multichoose_ratCast, multichoose_ratCast]
        push_cast
        rfl
      rw [hrec, hsum, show -(1 - (1 / 2 : ℝ))⁻¹ = ((-2 : ℚ) : ℝ) by norm_num, ← Rat.cast_mul,
        ← mlExVal_rec ⟨k, by omega⟩]

private lemma discreteDeltaML_example_rat_eInt {n : ℕ} (hn : n < 8) :
    Real.discreteDeltaML (3 / 2 - 1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 2 : ℝ) (n : ℝ) =
      (eInt n : ℝ) / 1024 := by
  rw [discreteDeltaML_example_lt_eight n hn, mlExVal_eq_eInt ⟨n, hn⟩]
  push_cast
  rfl

/-- Exact denominator value `e_{1, 3 / 2}(1 / 2, 7) = 370345 / 1024` and nonvanishing at
`υ = 3 / 2`, `μ = 1 / 2`, `α = 1 / 2`, and `b = 5`. -/
theorem discreteDeltaML_example_denom_ne_zero :
    Real.discreteDeltaML (3 / 2 - 1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 2 : ℝ) ((5 + 2 : ℕ) : ℝ) =
        370345 / 1024 ∧
      Real.discreteDeltaML (3 / 2 - 1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 2 : ℝ) ((5 + 2 : ℕ) : ℝ) ≠ 0 := by
  have hval : Real.discreteDeltaML (3 / 2 - 1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 2 : ℝ) ((5 + 2 : ℕ) : ℝ) =
      370345 / 1024 := by
    rw [show (5 + 2 : ℕ) = 7 by rfl, discreteDeltaML_example_rat_eInt (by omega), eInt]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

private lemma implicitDirichletGreen_example_eq_rat (i : Fin 9) (j : Fin 7) :
    implicitDirichletGreen (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5
        (-(1 / 2 : ℝ) + (i.1 : ℝ)) ((1 / 2 : ℝ) + (j.1 : ℝ)) =
      (gInt i.1 j.1 : ℝ) / 379233280 := by
  have ht : -(1 / 2 : ℝ) + (i.1 : ℝ) ∈ dirichletDomain (3 / 2 : ℝ) 5 :=
    mem_dirichletDomain_iff.mpr ⟨i.1, i.2, by ring⟩
  have hs : (1 / 2 : ℝ) + (j.1 : ℝ) ∈ interiorGrid (3 / 2 : ℝ) 5 :=
    mem_interiorGrid_iff.mpr ⟨j.1, j.2, by ring⟩
  by_cases hi0 : i.1 = 0
  · have ht_left : -(1 / 2 : ℝ) + (i.1 : ℝ) = (3 / 2 : ℝ) - 2 := by rw [hi0]; norm_num
    rw [ht_left, implicitDirichletGreen_left_boundary (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5 hs,
      gInt, ite_eq_left_iff.mpr (fun h ↦ absurd hi0 h), Int.cast_zero, zero_div]
  · have hi_pos : 1 ≤ i.1 := Nat.pos_of_ne_zero hi0
    have hj_le6 : j.1 ≤ 6 := Nat.lt_succ_iff.mp j.2
    have harg1 : -(1 / 2 : ℝ) + (i.1 : ℝ) - 3 / 2 + 1 = ((i.1 - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hi_pos]
      push_cast
      ring
    have harg2 : (3 / 2 : ℝ) + (5 : ℕ) - ((1 / 2 : ℝ) + (j.1 : ℝ)) = ((6 - j.1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hj_le6]
      push_cast
      ring
    have he1 := discreteDeltaML_example_rat_eInt (n := i.1 - 1) (by omega)
    have he2 := discreteDeltaML_example_rat_eInt (n := 6 - j.1) (by omega)
    have he7 := discreteDeltaML_example_rat_eInt (n := 7) (by omega)
    have h7eq : ((5 + 2 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) := by norm_num
    by_cases hlo_idx : j.1 + 1 ≤ i.1
    · have hlo : (-(1 / 2 : ℝ) + (i.1 : ℝ), (1 / 2 : ℝ) + (j.1 : ℝ)) ∈
          greenLowerTri (3 / 2 : ℝ) 5 := by
        refine mem_greenLowerTri_iff.mpr ⟨ht, hs, ?_⟩
        have hle : (j.1 : ℝ) + 1 ≤ (i.1 : ℝ) := by exact_mod_cast hlo_idx
        linarith
      rw [implicitDirichletGreen_of_mem_greenLowerTri hlo, harg1, h7eq, harg2, he1, he2, he7]
      have hg_branch : gInt i.1 j.1 = eInt (i.1 - 1) * eInt (6 - j.1) -
          (if j.1 + 2 ≤ i.1 then 370345 * eInt (i.1 - j.1 - 2) else 0) := by
        rw [gInt, ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
          ite_eq_left_iff.mpr (fun h ↦ absurd hlo_idx h)]
      rw [hg_branch]
      by_cases hsub2 : j.1 + 2 ≤ i.1
      · have harg3 : -(1 / 2 : ℝ) + (i.1 : ℝ) - ((1 / 2 : ℝ) + (j.1 : ℝ)) - 1 =
            ((i.1 - j.1 - 2 : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega : 2 ≤ i.1 - j.1), Nat.cast_sub (by omega : j.1 ≤ i.1)]
          push_cast
          ring
        have he3 := discreteDeltaML_example_rat_eInt (n := i.1 - j.1 - 2) (by omega)
        rw [harg3, he3, ite_eq_left_iff.mpr (fun h ↦ absurd hsub2 h)]
        push_cast [eInt]
        ring
      · have harg3 : -(1 / 2 : ℝ) + (i.1 : ℝ) - ((1 / 2 : ℝ) + (j.1 : ℝ)) - 1 = -1 := by
          have heq : i.1 = j.1 + 1 := by omega
          rw [heq]
          push_cast
          ring
        rw [harg3, Real.discreteDeltaML_at_neg_one, ite_eq_right_iff.mpr (fun h ↦ absurd h hsub2)]
        push_cast [eInt]
        ring
    · have hup : (-(1 / 2 : ℝ) + (i.1 : ℝ), (1 / 2 : ℝ) + (j.1 : ℝ)) ∈
          greenUpperTri (3 / 2 : ℝ) 5 := by
        refine mem_greenUpperTri_iff.mpr ⟨ht, hs, ?_⟩
        have hle : (i.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast (by omega : i.1 ≤ j.1)
        linarith
      rw [implicitDirichletGreen_of_mem_greenUpperTri hup, harg1, h7eq, harg2, he1, he2, he7, gInt,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi0),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hlo_idx)]
      push_cast [eInt]
      ring

/-- Pointwise nonnegativity `0 ≤ G(t, s)` of `implicitDirichletGreen (3 / 2) (1 / 2) (1 / 2) 5`
for all `t ∈ dirichletDomain (3 / 2) 5` and `s ∈ interiorGrid (3 / 2) 5`. -/
theorem implicitDirichletGreen_example_nonneg :
    ∀ t ∈ dirichletDomain (3 / 2 : ℝ) 5, ∀ s ∈ interiorGrid (3 / 2 : ℝ) 5,
      0 ≤ implicitDirichletGreen (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5 t s := by
  intro t ht s hs
  obtain ⟨i, hi, rfl⟩ := mem_dirichletDomain_iff.mp ht
  obtain ⟨j, hj, rfl⟩ := mem_interiorGrid_iff.mp hs
  rw [show (3 / 2 : ℝ) - 2 + (i : ℝ) = -(1 / 2 : ℝ) + (i : ℝ) by ring,
    show (3 / 2 : ℝ) - 1 + (j : ℝ) = (1 / 2 : ℝ) + (j : ℝ) by ring,
    implicitDirichletGreen_example_eq_rat ⟨i, hi⟩ ⟨j, hj⟩]
  have hg : (0 : ℝ) ≤ (gInt i j : ℝ) := by exact_mod_cast gInt_nonneg ⟨i, hi⟩ ⟨j, hj⟩
  positivity

private lemma sum_interiorGrid_example_eq_sumRange (f : ℝ → ℝ) :
    ∑ s ∈ interiorGrid (3 / 2 : ℝ) 5, f s =
      sumRange 7 (fun j ↦ f ((1 / 2 : ℝ) + (j : ℝ))) := by
  rw [interiorGrid_def, show (5 + 2 : ℕ) = 7 by rfl, Finset.sum_image]
  · rw [sumRange_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring_nf
  · intro j₁ _ j₂ _ heq
    exact_mod_cast (by linarith : (j₁ : ℝ) = j₂)

private lemma implicitDirichletMaxRowSum_example_eq :
    implicitDirichletMaxRowSum (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5 = 9820953 / 2370208 := by
  have hrow : ∀ i : Fin 9,
      implicitDirichletGreenSum (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5
          (-(1 / 2 : ℝ) + (i.1 : ℝ)) =
        ((sumRange 7 (fun j ↦ gInt i.1 j) : ℤ) : ℝ) / 379233280 := by
    intro i
    rw [implicitDirichletGreenSum_def, sum_interiorGrid_example_eq_sumRange]
    have hcongr : sumRange 7 (fun j ↦
          |implicitDirichletGreen (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5
            (-(1 / 2 : ℝ) + (i.1 : ℝ)) ((1 / 2 : ℝ) + (j : ℝ))|) =
        sumRange 7 (fun j ↦ (gInt i.1 j : ℝ) / 379233280) := by
      rw [sumRange_eq_sum_range, sumRange_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj7 : j < 7 := Finset.mem_range.mp hj
      rw [implicitDirichletGreen_example_eq_rat i ⟨j, hj7⟩]
      have hg : (0 : ℝ) ≤ (gInt i.1 j : ℝ) := by exact_mod_cast gInt_nonneg i ⟨j, hj7⟩
      exact abs_of_nonneg (by positivity)
    rw [hcongr, sumRange_eq_sum_range, ← Finset.sum_div, sumRange_eq_sum_range, Int.cast_sum]
  have hmax5 : ((sumRange 7 (fun j ↦ gInt 5 j) : ℤ) : ℝ) / 379233280 = 9820953 / 2370208 := by
    norm_num [sumRange, gInt, eInt]
  rw [implicitDirichletMaxRowSum_def]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_dirichletDomain_iff.mp ht
    rw [show (3 / 2 : ℝ) - 2 + (i : ℝ) = -(1 / 2 : ℝ) + (i : ℝ) by ring, hrow ⟨i, hi⟩, ← hmax5]
    have hle : sumRange 7 (fun j ↦ gInt i j) ≤ sumRange 7 (fun j ↦ gInt 5 j) :=
      gInt_row1_le ⟨i, hi⟩
    have hleR : ((sumRange 7 (fun j ↦ gInt i j) : ℤ) : ℝ) ≤
        ((sumRange 7 (fun j ↦ gInt 5 j) : ℤ) : ℝ) := by exact_mod_cast hle
    exact div_le_div_of_nonneg_right hleR (by norm_num)
  · have ht5 : -(1 / 2 : ℝ) + ((5 : ℕ) : ℝ) ∈ dirichletDomain (3 / 2 : ℝ) 5 :=
      mem_dirichletDomain_iff.mpr ⟨5, by omega, by ring⟩
    calc (9820953 / 2370208 : ℝ)
        = ((sumRange 7 (fun j ↦ gInt 5 j) : ℤ) : ℝ) / 379233280 := hmax5.symm
      _ = implicitDirichletGreenSum (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5
            (-(1 / 2 : ℝ) + ((5 : ℕ) : ℝ)) := (hrow ⟨5, by omega⟩).symm
      _ ≤ (dirichletDomain (3 / 2 : ℝ) 5).sup' (nonempty_dirichletDomain (3 / 2 : ℝ) 5)
            (implicitDirichletGreenSum (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5) :=
          Finset.le_sup' (implicitDirichletGreenSum (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5) ht5

/-- Exact reciprocal row-sum threshold
`implicitDirichletBoundConst (3 / 2) (1 / 2) (1 / 2) 5 = 2370208 / 9820953`. -/
theorem implicitDirichletBoundConst_example_eq :
    implicitDirichletBoundConst (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5 = 2370208 / 9820953 := by
  rw [implicitDirichletBoundConst_def, implicitDirichletMaxRowSum_example_eq]
  norm_num

/-- Strict rational enclosures `1 / 6 < d` and `241341 / 1000000 < d < 241342 / 1000000` for
`d = implicitDirichletBoundConst (3 / 2) (1 / 2) (1 / 2) 5`. -/
theorem implicitDirichletBoundConst_example_bounds :
    (1 / 6 : ℝ) < implicitDirichletBoundConst (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5 ∧
      (241341 / 1000000 : ℝ) < implicitDirichletBoundConst (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5 ∧
      implicitDirichletBoundConst (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5 <
        (241342 / 1000000 : ℝ) := by
  rw [implicitDirichletBoundConst_example_eq]
  exact ⟨by norm_num, by norm_num, by norm_num⟩

private lemma abs_arctan_eq_arctan_abs (x : ℝ) : |Real.arctan x| = Real.arctan |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (Real.arctan_nonneg.mpr hx)]
  · have hle : Real.arctan x ≤ 0 := by
      have hnonneg : 0 ≤ Real.arctan (-x) := Real.arctan_nonneg.mpr (neg_nonneg.mpr hx)
      rw [Real.arctan_neg] at hnonneg
      linarith
    rw [abs_of_nonpos hle, abs_of_nonpos hx, Real.arctan_neg]

private lemma tendsto_abs_arctan_shift_cube {s : ℝ} (hs : 0 < s) :
    Filter.Tendsto (fun r : ℝ ↦ |Real.arctan (s ^ 2 * (r + 1) ^ 3)|)
      (Bornology.cobounded ℝ) (𝓝 (Real.pi / 2)) := by
  have harg : Filter.Tendsto (fun r : ℝ ↦ s ^ 2 * |r + 1| ^ 3)
      (Bornology.cobounded ℝ) Filter.atTop := by
    rw [(Filter.hasBasis_cobounded_norm.tendsto_iff Filter.atTop_basis)]
    intro M _
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hs
    refine ⟨max (max M 0 / s ^ 2 + 2) 2, trivial, fun r hr ↦ ?_⟩
    change max (max M 0 / s ^ 2 + 2) 2 ≤ ‖r‖ at hr
    rw [Real.norm_eq_abs] at hr
    have hr2 : 2 ≤ |r| := (le_max_right _ 2).trans hr
    have hrm1 : max M 0 / s ^ 2 + 1 ≤ |r| - 1 := by
      have hrM := (le_max_left (max M 0 / s ^ 2 + 2) 2).trans hr
      linarith
    have habs_add : |r| - 1 ≤ |r + 1| := by
      have htri : |r| = |(r + 1) + (-1)| := by ring_nf
      have hle := abs_add_le (r + 1) (-1)
      rw [abs_neg, abs_one] at hle
      linarith
    have h1_le : 1 ≤ |r + 1| := by linarith
    have hpow : |r + 1| ≤ |r + 1| ^ 3 := le_self_pow₀ h1_le (by norm_num)
    have hM_le : max M 0 ≤ s ^ 2 * |r + 1| := by
      have hdiv : max M 0 / s ^ 2 ≤ |r + 1| := by linarith
      calc max M 0 = s ^ 2 * (max M 0 / s ^ 2) := by field_simp [hs2.ne']
        _ ≤ s ^ 2 * |r + 1| := mul_le_mul_of_nonneg_left hdiv hs2.le
    calc M ≤ max M 0 := le_max_left M 0
      _ ≤ s ^ 2 * |r + 1| := hM_le
      _ ≤ s ^ 2 * |r + 1| ^ 3 := mul_le_mul_of_nonneg_left hpow hs2.le
  have hcomp := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp harg
  refine hcomp.congr fun r ↦ ?_
  dsimp only [Function.comp_apply]
  rw [abs_arctan_eq_arctan_abs, abs_mul, abs_of_nonneg (sq_nonneg s), abs_pow]

private lemma tendsto_sqrt_abs_add_one_div :
    Filter.Tendsto (fun r : ℝ ↦ √|r + 1| / r) (Bornology.cobounded ℝ) (𝓝 (0 : ℝ)) := by
  rw [(Filter.hasBasis_cobounded_norm.tendsto_iff Metric.nhds_basis_ball)]
  intro ε hε
  refine ⟨max (2 / ε ^ 2 + 1) 2, trivial, fun r hr ↦ ?_⟩
  change max (2 / ε ^ 2 + 1) 2 ≤ ‖r‖ at hr
  rw [Real.norm_eq_abs] at hr
  have hr2 : 2 ≤ |r| := (le_max_right _ 2).trans hr
  have hr_pos : 0 < |r| := by linarith
  have hgt : 2 / ε ^ 2 < |r| := by
    have h := (le_max_left (2 / ε ^ 2 + 1) 2).trans hr
    linarith
  have hmul : 2 < ε ^ 2 * |r| := (div_lt_iff₀' (sq_pos_of_pos hε)).mp hgt
  have hsq : |r + 1| < (ε * |r|) ^ 2 := by
    have h1 : |r + 1| ≤ |r| + 1 := abs_add_le r 1 |>.trans_eq (by rw [abs_one])
    have h2 : |r| + 1 ≤ 2 * |r| := by linarith
    have h3 : 2 * |r| < (ε ^ 2 * |r|) * |r| := mul_lt_mul_of_pos_right hmul hr_pos
    calc |r + 1| ≤ 2 * |r| := h1.trans h2
      _ < (ε ^ 2 * |r|) * |r| := h3
      _ = (ε * |r|) ^ 2 := by ring
  have hsqrt : √|r + 1| < ε * |r| := (Real.sqrt_lt' (mul_pos hε hr_pos)).mpr hsq
  have hdiv : |√|r + 1| / r| < ε := by
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_lt_iff₀ hr_pos]
    exact hsqrt
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hdiv

/-- At `υ = 3 / 2`, `μ = 1 / 2`, `α = 1 / 2`, and `b = 5`, the nonlinear implicit fractional
Dirichlet problem with right-hand side `example1NonlinearRHS` admits at least one solution that
does not vanish identically on `dirichletDomain (3 / 2) 5`. -/
theorem exists_example1_nontrivial_sol :
    ∃ y : ImplicitDirichletSpace (3 / 2 : ℝ) 5,
      IsNonlinearImplicitDirichletSol (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5
          example1NonlinearRHS (extendByZero (3 / 2 : ℝ) 5 y) ∧
        ¬ ∀ t ∈ dirichletDomain (3 / 2 : ℝ) 5, extendByZero (3 / 2 : ℝ) 5 y t = 0 := by
  have hdenom := discreteDeltaML_example_denom_ne_zero.2
  have hf_cont : ∀ s ∈ interiorGrid (3 / 2 : ℝ) 5, Continuous (example1NonlinearRHS s) := by
    intro s _
    have h1 : Continuous (fun r : ℝ ↦
        r / (3 * Real.pi) * |Real.arctan (s ^ 2 * (r + 1) ^ 3)|) := by
      refine (continuous_id.div_const (3 * Real.pi)).mul ?_
      exact (Real.continuous_arctan.comp
        (continuous_const.mul ((continuous_id.add continuous_const).pow 3))).abs
    have h2 : Continuous (fun r : ℝ ↦ Real.exp (s ^ 2) * √|r + 1|) :=
      continuous_const.mul (Real.continuous_sqrt.comp (continuous_id.add continuous_const).abs)
    exact h1.add h2
  have hf_lim : ∀ t ∈ Finset.range (5 + 2),
      Filter.Tendsto (fun r : ℝ ↦ example1NonlinearRHS ((t : ℝ) + 3 / 2 - 1) r / r)
        (Bornology.cobounded ℝ) (𝓝 (1 / 6 : ℝ)) := by
    intro t _
    set s : ℝ := (t : ℝ) + 3 / 2 - 1
    have hs : 0 < s := by
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      dsimp only [s]
      linarith
    have ht1 : Filter.Tendsto (fun r : ℝ ↦ |Real.arctan (s ^ 2 * (r + 1) ^ 3)| / (3 * Real.pi))
        (Bornology.cobounded ℝ) (𝓝 (1 / 6 : ℝ)) := by
      have hlim := (tendsto_abs_arctan_shift_cube hs).div_const (3 * Real.pi)
      have hpi : (Real.pi / 2) / (3 * Real.pi) = 1 / 6 := by
        field_simp [Real.pi_pos.ne']
        ring
      rwa [hpi] at hlim
    have ht2 : Filter.Tendsto (fun r : ℝ ↦ Real.exp (s ^ 2) * (√|r + 1| / r))
        (Bornology.cobounded ℝ) (𝓝 (0 : ℝ)) := by
      have h := (tendsto_const_nhds (x := Real.exp (s ^ 2))).mul tendsto_sqrt_abs_add_one_div
      simpa only [mul_zero] using h
    have hsum := ht1.add ht2
    rw [add_zero] at hsum
    have hev : ∀ᶠ r : ℝ in Bornology.cobounded ℝ,
        |Real.arctan (s ^ 2 * (r + 1) ^ 3)| / (3 * Real.pi) +
          Real.exp (s ^ 2) * (√|r + 1| / r) =
        example1NonlinearRHS s r / r := by
      rw [Filter.hasBasis_cobounded_norm.eventually_iff]
      refine ⟨1, trivial, fun r hr ↦ ?_⟩
      change 1 ≤ ‖r‖ at hr
      rw [Real.norm_eq_abs] at hr
      have hr0 : r ≠ 0 := abs_pos.mp (by linarith)
      rw [example1NonlinearRHS_def]
      field_simp [hr0]
    exact hsum.congr' hev
  have hm :
      |(1 / 6 : ℝ)| < implicitDirichletBoundConst (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5 := by
    rw [abs_of_pos (by norm_num)]
    exact implicitDirichletBoundConst_example_bounds.1
  obtain ⟨y, hy_sol, hy_nz⟩ := exists_nonlinearImplicitDirichletSol_of_tendsto_div
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hdenom hf_cont hf_lim hm
  refine ⟨y, hy_sol, hy_nz ⟨0, by norm_num, ?_⟩⟩
  rw [example1NonlinearRHS_def]
  simp only [Nat.cast_zero, zero_add, zero_div, zero_mul, abs_one, Real.sqrt_one, mul_one]
  exact (Real.exp_pos _).ne'

/-- Exact maximum weighted Green's row sum
`sup_t ∑_s max(s, 0) |G(t, s)| = 78289167 / 4740416` at `υ = 3 / 2`, `μ = 1 / 2`, `α = 1 / 2`, and
`b = 5`. -/
theorem example2_weightedRowSum_eq :
    (dirichletDomain (3 / 2 : ℝ) 5).sup' (nonempty_dirichletDomain (3 / 2 : ℝ) 5)
        (fun t ↦ ∑ s ∈ interiorGrid (3 / 2 : ℝ) 5,
          max s 0 * |implicitDirichletGreen (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5 t s|) =
      78289167 / 4740416 := by
  have hrow : ∀ i : Fin 9,
      (∑ s ∈ interiorGrid (3 / 2 : ℝ) 5,
          max s 0 * |implicitDirichletGreen (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5
            (-(1 / 2 : ℝ) + (i.1 : ℝ)) s|) =
        ((sumRange 7 (fun j ↦ (1 + 2 * (j : ℤ)) * gInt i.1 j) : ℤ) : ℝ) / 758466560 := by
    intro i
    rw [sum_interiorGrid_example_eq_sumRange]
    have hcongr : sumRange 7 (fun j ↦
          max ((1 / 2 : ℝ) + (j : ℝ)) 0 *
            |implicitDirichletGreen (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5
              (-(1 / 2 : ℝ) + (i.1 : ℝ)) ((1 / 2 : ℝ) + (j : ℝ))|) =
        sumRange 7 (fun j ↦ ((1 + 2 * (j : ℤ)) * gInt i.1 j : ℝ) / 758466560) := by
      rw [sumRange_eq_sum_range, sumRange_eq_sum_range]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj7 : j < 7 := Finset.mem_range.mp hj
      have hj_pos : 0 ≤ (1 / 2 : ℝ) + (j : ℝ) := by positivity
      have hg : (0 : ℝ) ≤ (gInt i.1 j : ℝ) := by exact_mod_cast gInt_nonneg i ⟨j, hj7⟩
      rw [max_eq_left hj_pos, implicitDirichletGreen_example_eq_rat i ⟨j, hj7⟩,
        abs_of_nonneg (by positivity)]
      push_cast
      ring
    rw [hcongr, sumRange_eq_sum_range, ← Finset.sum_div, sumRange_eq_sum_range, Int.cast_sum]
    push_cast
    rfl
  have hmax6 : ((sumRange 7 (fun j ↦ (1 + 2 * (j : ℤ)) * gInt 6 j) : ℤ) : ℝ) / 758466560 =
      78289167 / 4740416 := by
    norm_num [sumRange, gInt, eInt]
  apply le_antisymm
  · rw [Finset.sup'_le_iff]
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_dirichletDomain_iff.mp ht
    rw [show (3 / 2 : ℝ) - 2 + (i : ℝ) = -(1 / 2 : ℝ) + (i : ℝ) by ring, hrow ⟨i, hi⟩, ← hmax6]
    have hle := gInt_row2_le ⟨i, hi⟩
    have hleR : ((sumRange 7 (fun j ↦ (1 + 2 * (j : ℤ)) * gInt i j) : ℤ) : ℝ) ≤
        ((sumRange 7 (fun j ↦ (1 + 2 * (j : ℤ)) * gInt 6 j) : ℤ) : ℝ) := by exact_mod_cast hle
    exact div_le_div_of_nonneg_right hleR (by norm_num)
  · have ht6 : -(1 / 2 : ℝ) + ((6 : ℕ) : ℝ) ∈ dirichletDomain (3 / 2 : ℝ) 5 :=
      mem_dirichletDomain_iff.mpr ⟨6, by omega, by ring⟩
    calc (78289167 / 4740416 : ℝ)
        = ((sumRange 7 (fun j ↦ (1 + 2 * (j : ℤ)) * gInt 6 j) : ℤ) : ℝ) / 758466560 :=
          hmax6.symm
      _ = ∑ s ∈ interiorGrid (3 / 2 : ℝ) 5, max s 0 *
            |implicitDirichletGreen (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5
              (-(1 / 2 : ℝ) + ((6 : ℕ) : ℝ)) s| := (hrow ⟨6, by omega⟩).symm
      _ ≤ (dirichletDomain (3 / 2 : ℝ) 5).sup' (nonempty_dirichletDomain (3 / 2 : ℝ) 5)
            (fun t ↦ ∑ s ∈ interiorGrid (3 / 2 : ℝ) 5,
              max s 0 * |implicitDirichletGreen (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5 t s|) :=
          Finset.le_sup' (fun t ↦ ∑ s ∈ interiorGrid (3 / 2 : ℝ) 5,
            max s 0 * |implicitDirichletGreen (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5 t s|) ht6

private lemma example2_growth_hypotheses :
    let ψ : ℝ → ℝ := fun r ↦ (r ^ 3 + 13 / 2) ^ ((1 : ℝ) / 4)
    let g : ℝ → ℝ := fun s ↦ max s 0
    (∀ s ∈ interiorGrid (3 / 2 : ℝ) 5, Continuous (example2NonlinearRHS s)) ∧
      (∀ r : ℝ, 0 ≤ r → 0 ≤ ψ r) ∧
      MonotoneOn ψ (Set.Ici (0 : ℝ)) ∧
      (∀ s ∈ dirichletDomain (3 / 2 : ℝ) 5, 0 ≤ g s) ∧
      (∀ t ∈ Finset.range (5 + 2), ∀ r : ℝ,
        |example2NonlinearRHS ((t : ℝ) + 3 / 2 - 1) r| ≤ g ((t : ℝ) + 3 / 2 - 1) * ψ |r|) ∧
      (∃ t ∈ Finset.range (5 + 2), example2NonlinearRHS ((t : ℝ) + 3 / 2 - 1) 0 ≠ 0) := by
  intro ψ g
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s _
    refine continuous_const.mul ?_
    exact ((continuous_id.abs.pow 3).add continuous_const).rpow_const (fun _ ↦ Or.inr (by norm_num))
  · intro r hr
    exact Real.rpow_nonneg (by positivity) _
  · intro x hx y hy hxy
    have hx' : (0 : ℝ) ≤ x := hx
    have hpow : x ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hx' hxy 3
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  · intro s _
    exact le_max_right s 0
  · intro t ht r
    have ht_lt : t < 7 := Finset.mem_range.mp ht
    have ht_le : (t : ℝ) ≤ 6 := by exact_mod_cast (Nat.lt_succ_iff.mp ht_lt)
    set s : ℝ := (t : ℝ) + 3 / 2 - 1
    have hs_pos : 0 < s := by
      have ht0 : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
      dsimp only [s]
      linarith
    have hs_le : s ≤ 13 / 2 := by dsimp only [s]; linarith
    have hrhs_nn : 0 ≤ example2NonlinearRHS s r := by
      rw [example2NonlinearRHS_def]
      exact mul_nonneg hs_pos.le (Real.rpow_nonneg (by positivity) _)
    rw [abs_of_nonneg hrhs_nn, example2NonlinearRHS_def]
    dsimp only [g, ψ]
    rw [max_eq_left hs_pos.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)) hs_pos.le
  · refine ⟨0, by norm_num, ?_⟩
    rw [example2NonlinearRHS_def]
    simp only [Nat.cast_zero, zero_add, abs_zero]
    have hpow : (0 : ℝ) < (0 ^ 3 + (3 / 2 - 1 : ℝ)) ^ ((1 : ℝ) / 4) :=
      Real.rpow_pos_of_pos (by norm_num) _
    exact mul_ne_zero (by norm_num) hpow.ne'

/-- At `υ = 3 / 2`, `μ = 1 / 2`, `α = 1 / 2`, and `b = 5`, the nonlinear implicit fractional
Dirichlet problem with right-hand side `example2NonlinearRHS` admits a nontrivial solution
satisfying the explicit a priori sup-norm estimate `‖y‖ ≤ 743954 / 10`. -/
theorem exists_example2_nontrivial_sol_norm_le :
    ∃ y : ImplicitDirichletSpace (3 / 2 : ℝ) 5,
      ‖y‖ ≤ (743954 / 10 : ℝ) ∧
        IsNonlinearImplicitDirichletSol (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5
            example2NonlinearRHS (extendByZero (3 / 2 : ℝ) 5 y) ∧
          ¬ ∀ t ∈ dirichletDomain (3 / 2 : ℝ) 5, extendByZero (3 / 2 : ℝ) 5 y t = 0 := by
  let ψ : ℝ → ℝ := fun r ↦ (r ^ 3 + 13 / 2) ^ ((1 : ℝ) / 4)
  let g : ℝ → ℝ := fun s ↦ max s 0
  let L : ℝ := 743954 / 10
  let M₂ : ℝ := (dirichletDomain (3 / 2 : ℝ) 5).sup' (nonempty_dirichletDomain (3 / 2 : ℝ) 5)
    (fun t ↦ ∑ s ∈ interiorGrid (3 / 2 : ℝ) 5,
      g s * |implicitDirichletGreen (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5 t s|)
  obtain ⟨hf_cont, hpsi_nonneg, hpsi_mono, hg_nonneg, hA1, hf0⟩ := example2_growth_hypotheses
  have hM₂ : M₂ = 78289167 / 4740416 := example2_weightedRowSum_eq
  have hL : 0 < L := by norm_num [L]
  have hψL_pos : 0 < ψ L := Real.rpow_pos_of_pos (by positivity) _
  have hM₂_pos : 0 < M₂ := by rw [hM₂]; norm_num
  have hprod_pos : 0 < ψ L * M₂ := mul_pos hψL_pos hM₂_pos
  have hpow4_ψ : (ψ L) ^ 4 = L ^ 3 + 13 / 2 := by
    dsimp only [ψ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hpow4_lt : (ψ L * M₂) ^ 4 < L ^ 4 := by
    rw [mul_pow, hpow4_ψ, hM₂]
    norm_num [L]
  have hprod_lt : ψ L * M₂ < L := lt_of_pow_lt_pow_left₀ 4 hL.le hpow4_lt
  have hA2 : 1 < L / (ψ L * M₂) := (one_lt_div hprod_pos).mpr hprod_lt
  obtain ⟨y, hy_norm, hy_sol, hy_nz⟩ := exists_nonlinearImplicitDirichletSol_norm_le_of_bound_const
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    discreteDeltaML_example_denom_ne_zero.2 hf_cont hpsi_nonneg hpsi_mono hg_nonneg hA1 hL hA2
  exact ⟨y, hy_norm, hy_sol, hy_nz hf0⟩

/-- At `υ = 3 / 2`, `μ = 1 / 2`, `α = 1 / 2`, and `b = 5`, the nonlinear implicit fractional
Dirichlet problem with right-hand side `example2NonlinearRHS` admits at least one solution that
does not vanish identically on `dirichletDomain (3 / 2) 5`. -/
theorem exists_example2_nontrivial_sol :
    ∃ y : ImplicitDirichletSpace (3 / 2 : ℝ) 5,
      IsNonlinearImplicitDirichletSol (3 / 2 : ℝ) (1 / 2 : ℝ) (1 / 2 : ℝ) 5
          example2NonlinearRHS (extendByZero (3 / 2 : ℝ) 5 y) ∧
        ¬ ∀ t ∈ dirichletDomain (3 / 2 : ℝ) 5, extendByZero (3 / 2 : ℝ) 5 y t = 0 := by
  let ψ : ℝ → ℝ := fun r ↦ (r ^ 3 + 13 / 2) ^ ((1 : ℝ) / 4)
  let g : ℝ → ℝ := fun s ↦ max s 0
  obtain ⟨hf_cont, hpsi_nonneg, hpsi_mono, hg_nonneg, hA1, hf0⟩ := example2_growth_hypotheses
  have hpsi_tendsto : Filter.Tendsto (fun L : ℝ ↦ L / ψ L) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro C
    let C' : ℝ := max C 1
    have hC' : 1 ≤ C' := le_max_right C 1
    refine ⟨max (2 * C' ^ 4) 2, fun L hL ↦ ?_⟩
    have hL2 : 2 ≤ L := (le_max_right _ 2).trans hL
    have hL_pos : 0 < L := by linarith
    have hLC : 2 * C' ^ 4 ≤ L := (le_max_left (2 * C' ^ 4) 2).trans hL
    have hψL_pos : 0 < ψ L := Real.rpow_pos_of_pos (by positivity) _
    have hpow4_ψ : (ψ L) ^ 4 = L ^ 3 + 13 / 2 := by
      dsimp only [ψ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hcube : 13 / 2 ≤ L ^ 3 := by
      have h4 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
      have h8 : (8 : ℝ) ≤ L ^ 3 := by nlinarith
      linarith
    have hpow4_le : (C' * ψ L) ^ 4 ≤ L ^ 4 := by
      calc (C' * ψ L) ^ 4 = C' ^ 4 * (L ^ 3 + 13 / 2) := by rw [mul_pow, hpow4_ψ]
        _ ≤ C' ^ 4 * (2 * L ^ 3) := by
          refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (2 * C' ^ 4) * L ^ 3 := by ring
        _ ≤ L * L ^ 3 := mul_le_mul_of_nonneg_right hLC (by positivity)
        _ = L ^ 4 := by ring
    have hprod_le : C' * ψ L ≤ L := le_of_pow_le_pow_left₀ (by omega) hL_pos.le hpow4_le
    exact (le_max_left C 1).trans ((le_div_iff₀ hψL_pos).mpr hprod_le)
  obtain ⟨y, hy_sol, hy_nz⟩ := exists_nonlinearImplicitDirichletSol_of_tendsto_div_atTop
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    discreteDeltaML_example_denom_ne_zero.2 hf_cont hpsi_nonneg hpsi_mono hg_nonneg hA1
    hpsi_tendsto
  exact ⟨y, hy_sol, hy_nz hf0⟩

end WorkedExamples

end Papers.arxiv_2212_08851
